import Conjectures.Goldbach.AlreadSumProduct.SizeArithmetic

set_option maxHeartbeats 2000000 in
section

/-
原证明由 Levent Alpöge、匿名合作者与 Claude 完成。
原版 Copyright 2026 Levent Alpöge
可读版 Copyright 2026 Andrew V. Sutherland
SPDX-License-Identifier: Apache-2.0
来源 https://github.com/AndrewVSutherland/alpoge-anon-claude
原始项目 Arithmetic/project-03/src，节首 P.M 编号对应 P 目录内的原文件。
本版按证明依赖合并文件，重命名并适配 4.36.0，补充中文说明。
完整许可与声明见 AlreadSumProduct.lean。
https://www.apache.org/licenses/LICENSE-2.0
https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/main/NOTICE
-/

/-! 比较函数芽的深度与表示所需的规模。 -/

/- P.M48751 -/
section
noncomputable section
namespace Arithmetic.V.SharpForm
open MvPolynomial Matrix
open Arithmetic.submoduleMatrix.NumberFieldSide (MatDer MvPolyMaxCond supportCoeff)
open Fintype (card)
/-- 证明 size L ≤ size L'。 -/ theorem sizeBound_2 {L L' : ℕ} (h : L ≤ L') : size L ≤ size L' :=
  Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) h)
/-- 证明 size L 为正。 -/ theorem sizePos (L : ℕ) : 0 < size L := by unfold size; positivity
/-- 证明 2 ≤ size L。 -/ theorem sizeBound_4P2377 (L : ℕ) : 2 ≤ size L := by
  unfold size
  calc 2 = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ 2 ^ L := Nat.pow_le_pow_right (by norm_num) Nat.one_le_two_pow
/-- 证明 2 ^ 2 ^ a ≤ size L。 -/ theorem powLeSize_6 {a L : ℕ} (h : a ≤ L) : 2 ^ 2 ^ a ≤ size L := sizeBound_2 h
/-- 证明 n ≤ 2 ^ a。 -/ theorem nLePow_2 {n a : ℕ} (h : n ≤ a) : n ≤ 2 ^ a := h.trans Nat.lt_two_pow_self.le
/-- 证明 L ≤ size L。 -/ theorem szBd3 (L : ℕ) : L ≤ size L :=
  (nLePow_2 le_rfl).trans (nLePow_2 le_rfl)
/-- 证明 dimA a 0 = 1。 -/ @[simp] theorem dimEqOne (a : ℕ) : dimA a 0 = 1 := by simp [dimA]
/-- 证明 dimA a (k + 1) = 1000 * (a + 1) * dimA a k。 -/ theorem dimEq_5 (a k : ℕ) : dimA a (k + 1) = 1000 * (a + 1) * dimA a k := by
  simp only [dimA, pow_succ]; ring
/-- 证明 dimA a (k + k') = dimA a k * dimA a k'。 -/ theorem dimEq_6 (a k k' : ℕ) : dimA a (k + k') = dimA a k * dimA a k' := by
  simp only [dimA, pow_add]
/-- 证明 dimA a k 为正。 -/ theorem dimPos (a k : ℕ) : 0 < dimA a k := by unfold dimA; positivity
/-- 证明 dimA a k ≤ dimA a k'。 -/ theorem dimBound_2 (a : ℕ) {k k' : ℕ} (h : k ≤ k') : dimA a k ≤ dimA a k' :=
  Nat.pow_le_pow_right (by omega) h
/-- 证明 dimA a k ≤ dimA a' k。 -/ theorem dimBound_10 {a a' : ℕ} (k : ℕ) (h : a ≤ a') : dimA a k ≤ dimA a' k :=
  Nat.pow_le_pow_left (by omega) k
/-- 证明 dimA a k ≤ dimA a' k'。 -/ theorem dimBound_8 {a a' k k' : ℕ} (ha : a ≤ a') (hk : k ≤ k') : dimA a k ≤ dimA a' k' :=
  (dimBound_10 k ha).trans (dimBound_2 a' hk)
/-- 证明 a < dimA a 1。 -/ theorem aLtDim_2 (a : ℕ) : a < dimA a 1 := by simp [dimA]; omega
/-- 证明 a < dimA a k。 -/ theorem aLtDim {a k : ℕ} (hk : 0 < k) : a < dimA a k :=
  (aLtDim_2 a).trans_le (dimBound_2 a hk)
/-- 证明 2 * dimA a k ≤ dimA a (k + 1)。 -/ theorem dimBound_6 (a k : ℕ) : 2 * dimA a k ≤ dimA a (k + 1) := by
  rw [dimEq_5]; exact Nat.mul_le_mul_right _ (by omega)
/-- 证明条件 MatDer X' b' P。 -/ theorem sizeAux_2 {X X' b b' : ℕ} {σ : Type} {P : MvPolynomial σ ℤ} (hX : 1 ≤ X) (ec2 : X ≤ X')
    (hb : b ≤ b') (h : MatDer X b P) : MatDer X' b' P :=
  ⟨h.1.trans hb, h.2.trans ((Nat.pow_le_pow_right hX hb).trans (Nat.pow_le_pow_left ec2 _))⟩
/-- 证明所给表示的规模界。 -/ theorem sizedAux {X X' L L' : ℕ} {σ K : Type} [CommRing K] {y : σ → K} {f : K} (hX : 1 ≤ X)
    (ec2 : X ≤ X') (hL : L ≤ L') (h : Sized X L y f) : Sized X' L' y f := by
  obtain ⟨P, hP, hs, he⟩ := h
  exact ⟨P, hP, sizeAux_2 hX ec2 (sizeBound_2 hL) hs, he⟩
/-- 证明多项式的次数及系数界。 -/ theorem mvPolyAux_245 {σ : Type} {N : ℕ} (hN : 1 ≤ N) (i : σ) :
    MatDer N 1 (MvPolynomial.X i : MvPolynomial σ ℤ) := by
  refine ⟨by simp [totalDegree_X], ?_⟩
  rw [show (MvPolynomial.X i : MvPolynomial σ ℤ) = monomial (Finsupp.single i 1) 1 from rfl,
    Arithmetic.submoduleMatrix.NumberFieldSide.SupportTsubTsubApplyTheory.supportCoeffLeNatAbs]
  simpa using hN
/-- 证明多项式的次数及系数界。 -/ theorem mvPolyAux_249 {σ : Type} {N b : ℕ} (hb : 1 ≤ b) (n : ℤ) (hn : n.natAbs ≤ N) :
    MatDer N b (C n : MvPolynomial σ ℤ) := by
  refine ⟨by rw [totalDegree_C]; exact Nat.zero_le _, ?_⟩
  rw [show (C n : MvPolynomial σ ℤ) = monomial 0 n from rfl,
    Arithmetic.submoduleMatrix.NumberFieldSide.SupportTsubTsubApplyTheory.supportCoeffLeNatAbs]
  exact hn.trans (by simpa using Nat.le_self_pow (by omega) N)
section Point
variable {K F : Type} [Field K] [Field F] (z : Arithmetic.V.PtA K F)
/-- 证明 z.val y = z.φ y。 -/ theorem eval13 (y : z.A) : z.val y = z.φ y := by
  unfold Arithmetic.V.PtA.val; simp [y.2]
/-- 证明 z.val (x + y) = z.val x + z.val y。 -/ theorem addNeRat {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) : z.val (x + y) = z.val x + z.val y := by
  have := eval13 z (⟨x, hx⟩ + ⟨y, hy⟩)
  rw [map_add, ← eval13 z ⟨x, hx⟩, ← eval13 z ⟨y, hy⟩] at this
  exact this
/-- 证明 z.val (x * y) = z.val x * z.val y。 -/ theorem algMap2 {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) : z.val (x * y) = z.val x * z.val y := by
  have := eval13 z (⟨x, hx⟩ * ⟨y, hy⟩)
  rw [map_mul, ← eval13 z ⟨x, hx⟩, ← eval13 z ⟨y, hy⟩] at this
  exact this
/-- 证明 z.val (-x) = -z.val x。 -/ theorem mapNegNegMemEq {x : K} (hx : x ∈ z.A) : z.val (-x) = -z.val x := by
  have := eval13 z (-⟨x, hx⟩)
  rw [map_neg, ← eval13 z ⟨x, hx⟩] at this
  exact this
/-- 证明 z.val (x - y) = z.val x - z.val y。 -/ theorem valuationBound_11 {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) : z.val (x - y) = z.val x - z.val y := by
  rw [sub_eq_add_neg, addNeRat z hx (z.A.neg_mem hy), mapNegNegMemEq z hy, sub_eq_add_neg]
/-- 证明 z.val (n : K) = n。 -/ theorem padicValIntEq (n : ℤ) : z.val (n : K) = n := by
  have := eval13 z (n : z.A)
  rw [map_intCast] at this
  exact this
/-- 证明 z.val (n : K) = n。 -/ theorem padicValNatEq (n : ℕ) : z.val (n : K) = n := by exact_mod_cast padicValIntEq z n
/-- 证明 z.val (1 : K) = 1。 -/ theorem valEqOne : z.val (1 : K) = 1 := by exact_mod_cast padicValNatEq z 1
/-- 证明 z.val (0 : K) = 0。 -/ theorem valEqZero2 : z.val (0 : K) = 0 := by exact_mod_cast padicValNatEq z 0
/-- 归纳得所列各项有限和条件。 -/ theorem algebraMapEqSum {ι : Type} (s : Finset ι) (g : ι → K) (h : ∀ i ∈ s, g i ∈ z.A) :
    (∑ i ∈ s, g i) ∈ z.A ∧ z.val (∑ i ∈ s, g i) = ∑ i ∈ s, z.val (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using valEqZero2 z
  | insert i s hi ih =>
    have hg : g i ∈ z.A := h i (Finset.mem_insert_self i s)
    obtain ⟨h1, h2⟩ := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi, Finset.sum_insert hi, addNeRat z hg h1, h2]
    exact ⟨z.A.add_mem hg h1, rfl⟩
/-- 归纳得所列各项有限积条件。 -/ theorem prodEq_4 {ι : Type} (s : Finset ι) (g : ι → K) (h : ∀ i ∈ s, g i ∈ z.A) :
    (∏ i ∈ s, g i) ∈ z.A ∧ z.val (∏ i ∈ s, g i) = ∏ i ∈ s, z.val (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using valEqOne z
  | insert i s hi ih =>
    have hg : g i ∈ z.A := h i (Finset.mem_insert_self i s)
    obtain ⟨h1, h2⟩ := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    rw [Finset.prod_insert hi, Finset.prod_insert hi, algMap2 z hg h1, h2]
    exact ⟨z.A.mul_mem hg h1, rfl⟩
/-- 证明 aeval y P ∈ z.A 等条件。 -/ theorem mvPolyEq_3 {ι : Type} (y : ι → K) (hy : ∀ i, y i ∈ z.A) (P : MvPolynomial ι ℤ) :
    aeval y P ∈ z.A ∧ z.val (aeval y P) = aeval (z.val ∘ y) P := by
  have e1 : aeval y P = ((aeval (fun i => (⟨y i, hy i⟩ : z.A)) P : z.A) : K) := by
    exact (MvPolynomial.comp_aeval_apply (fun i => (⟨y i, hy i⟩ : z.A))
      z.A.subtype.toIntAlgHom P).symm
  have e2 : z.val ∘ y = z.φ ∘ fun i => (⟨y i, hy i⟩ : z.A) := by
    funext i; exact eval13 z ⟨y i, hy i⟩
  refine ⟨e1 ▸ Subtype.coe_prop _, ?_⟩
  rw [e1, eval13, e2]
  exact MvPolynomial.comp_aeval_apply _ z.φ.toIntAlgHom P
/-- 证明 M.det ∈ z.A 等条件。 -/ theorem detEqMatrix {μ : Type} [Fintype μ] [DecidableEq μ] (M : Matrix μ μ K) (h : ∀ i j, M i j ∈ z.A) :
    M.det ∈ z.A ∧ z.val M.det = (M.map z.val).det := by
  have e1 : M.det = ((Matrix.of fun i j => (⟨M i j, h i j⟩ : z.A)).det : K) := by
    exact ((RingHom.map_det z.A.subtype (Matrix.of fun i j => (⟨M i j, h i j⟩ : z.A))).trans
      (congrArg Matrix.det (Matrix.ext fun i j => rfl))).symm
  refine ⟨e1 ▸ Subtype.coe_prop _, ?_⟩
  rw [e1, eval13, RingHom.map_det]
  congr 1
  ext i j
  exact (eval13 z ⟨M i j, h i j⟩).symm
end Point
namespace Germ
variable {F : Type} [Field F] (𝒢 : Germ F)
/-- 证明函数属于指定子环且规模受控。 -/ theorem sizedAux_2 {X X' L L' : ℕ} {f : 𝒢.K} (hX : 1 ≤ X) (ec2 : X ≤ X') (hL : L ≤ L')
    (h : 𝒢.CoeffEvalH X L f) : 𝒢.CoeffEvalH X' L' f :=
  ⟨h.1, sizedAux hX ec2 hL h.2⟩
/-- 证明条件 𝒢.LeadInlCarrier X' L' v。 -/ theorem sizedAux_5 {X X' L L' : ℕ} {κ : Type} {v : κ → Derivation ℚ 𝒢.K 𝒢.K} (hX : 1 ≤ X)
    (ec2 : X ≤ X') (hL : L ≤ L') (h : 𝒢.LeadInlCarrier X L v) : 𝒢.LeadInlCarrier X' L' v :=
  ⟨h.1, fun a i => 𝒢.sizedAux_2 hX ec2 hL (h.2 a i)⟩
/-- 证明条件 𝒢.Eval2 X' L' v u。 -/ theorem sizedAux_27 {X X' L L' : ℕ} {κ β : Type} [Fintype κ] [Fintype β]
    {v : κ → Derivation ℚ 𝒢.K 𝒢.K} {u : β → Derivation ℚ 𝒢.K 𝒢.K} (hX : 1 ≤ X) (ec2 : X ≤ X')
    (hL : L ≤ L') (h : 𝒢.Eval2 X L v u) : 𝒢.Eval2 X' L' v u :=
  ⟨𝒢.sizedAux_5 hX ec2 hL h.1, h.2⟩
/-- 证明条件 𝒢.NormalizedUnitProximity a' X' L' f。 -/ theorem lenAux_2 {a a' X X' L L' : ℕ} {ι : Type} [Fintype ι] {f : ι → 𝒢.K} (ha : a ≤ a')
    (hX : 1 ≤ X) (ec2 : X ≤ X') (hL : L ≤ L') (h : 𝒢.NormalizedUnitProximity a X L f) : 𝒢.NormalizedUnitProximity a' X' L' f :=
  ⟨h.1.trans ha, fun l => ⟨𝒢.sizedAux_2 hX ec2 hL (h.2 l).1, (h.2 l).2⟩⟩
/-- 证明条件 𝒢.MidMask a X L k'。 -/ theorem sizeDim {a X L k k' : ℕ} (hk : k' ≤ k) (h : 𝒢.MidMask a X L k) : 𝒢.MidMask a X L k' := by
  refine ⟨h.1, h.2.1, h.2.2.1, fun H hH hs => h.2.2.2 H hH ?_⟩
  exact sizeAux_2 (by have := h.2.2.1; omega) le_rfl
    (sizeBound_2 (Nat.add_le_add_left (dimBound_2 a hk) L)) hs
/-- 化简左端为 P.map 𝒢.z.val * 𝒢.mvPIffEval v f。 -/ theorem sumEqMul_12 {κ μ ι : Type} [Fintype μ] (P : Matrix κ μ 𝒢.K)
    (v : μ → Derivation ℚ 𝒢.K 𝒢.K) (f : ι → 𝒢.K) (hP : ∀ a b, P a b ∈ 𝒢.z.A)
    (hvAux : ∀ b l, v b (f l) ∈ 𝒢.z.A) :
    𝒢.mvPIffEval (fun a => ∑ b, P a b • v b) f = P.map 𝒢.z.val * 𝒢.mvPIffEval v f := by
  ext a l
  simp only [mvPIffEval, Matrix.of_apply, Matrix.mul_apply, Matrix.map_apply]
  rw [show (∑ b, P a b • v b) (f l) = ∑ b, P a b * v b (f l) by simp,
    (algebraMapEqSum 𝒢.z _ _ fun b _ => 𝒢.z.A.mul_mem (hP a b) (hvAux b l)).2]
  exact Finset.sum_congr rfl fun b _ => algMap2 𝒢.z (hP a b) (hvAux b l)
end Germ
/-- 证明条件 𝒢.GenElim a' X' L' J f。 -/ theorem Germ.monotoneGtPow_3 (𝒢 : Germ ℚ) {a a' X X' L L' : ℕ} {J : ℝ} {ι : Type} [Fintype ι]
    {f : ι → 𝒢.K} (ha : a ≤ a') (hX : 1 ≤ X) (ec2 : X ≤ X') (hL : L ≤ L') (hJA : 0 ≤ J)
    (h : 𝒢.GenElim a X L J f) : 𝒢.GenElim a' X' L' J f :=
  ⟨𝒢.lenAux_2 ha hX ec2 hL h.1, h.2.trans (by gcongr)⟩
/-- 证明多项式的次数及系数界。 -/ theorem sizeAux_10 {σ : Type} {N L : ℕ} (hN : 1 ≤ N) (P : MvPolynomial σ ℤ)
    (hP : MatDer N 2 P) : MatDer N (size L) P :=
  sizeAux_2 hN le_rfl (sizeBound_4P2377 L) hP
section cardinalAux_3
variable {F : Type} [Field F] (𝒢 : Germ F) {a X L : ℕ}
  (aevalEqEvalEval : ∀ (ι : Type) [Fintype ι] (y : ι → 𝒢.K) (P : MvPolynomial ι ℤ), 𝒢.s ≤ a → a ≤ L → 2 ≤ X →
    card ι ≤ 2 ^ a → (∀ l, 𝒢.CoeffEvalH X L (y l)) → MatDer X (size L) P →
      𝒢.CoeffEvalH X (L + dimA a 1) (aeval y P))
include aevalEqEvalEval
/-- 证明函数属于指定子环且规模受控。 -/ theorem dimAux_7 (hs : 𝒢.s ≤ a) (ha : 0 < a) (hALeL : a ≤ L) (hX : 2 ≤ X) {f g : 𝒢.K}
    (hf : 𝒢.CoeffEvalH X L f) (hg : 𝒢.CoeffEvalH X L g) : 𝒢.CoeffEvalH X (L + dimA a 1) (f + g) := by
  have hS := Arithmetic.submoduleMatrix.NumberFieldSide.powLePowRightTotalDegreeNeg_2
  have h := aevalEqEvalEval (Fin 2) ![f, g] (MvPolynomial.X 0 + MvPolynomial.X 1) hs hALeL hX
    (by rw [Fintype.card_fin]; simpa using Nat.pow_le_pow_right (show 0 < 2 by norm_num) ha)
    (fun l => by fin_cases l <;> simpa) (sizeAux_10 (by omega) _
      ((hS (Fin 2) X 1 1 _ _ hX).2.2.1 (mvPolyAux_245 (by omega) 0) (mvPolyAux_245 (by omega) 1)))
  simpa using h
/-- 证明函数属于指定子环且规模受控。 -/ theorem polynomialEq_5 (hs : 𝒢.s ≤ a) (ha : 0 < a) (hALeL : a ≤ L) (hX : 2 ≤ X) {f g : 𝒢.K}
    (hf : 𝒢.CoeffEvalH X L f) (hg : 𝒢.CoeffEvalH X L g) : 𝒢.CoeffEvalH X (L + dimA a 1) (f * g) := by
  have hS := Arithmetic.submoduleMatrix.NumberFieldSide.powLePowRightTotalDegreeNeg_2
  have h := aevalEqEvalEval (Fin 2) ![f, g] (MvPolynomial.X 0 * MvPolynomial.X 1) hs hALeL hX
    (by rw [Fintype.card_fin]; simpa using Nat.pow_le_pow_right (show 0 < 2 by norm_num) ha)
    (fun l => by fin_cases l <;> simpa) (sizeAux_10 (by omega) _
      ((hS (Fin 2) X 1 1 _ _ hX).2.2.2.1 (mvPolyAux_245 (by omega) 0) (mvPolyAux_245 (by omega) 1)))
  simpa using h
/-- 证明函数属于指定子环且规模受控。 -/ theorem dimAux_27 (hs : 𝒢.s ≤ a) (hALeL : a ≤ L) (hX : 2 ≤ X) {f : 𝒢.K} (hf : 𝒢.CoeffEvalH X L f) :
    𝒢.CoeffEvalH X (L + dimA a 1) (-f) := by
  have hS := Arithmetic.submoduleMatrix.NumberFieldSide.powLePowRightTotalDegreeNeg_2
  have h := aevalEqEvalEval (Fin 1) ![f] (-MvPolynomial.X 0) hs hALeL hX
    (by rw [Fintype.card_fin]; exact Nat.one_le_two_pow)
    (fun l => by fin_cases l; simpa)
    (sizeAux_2 (by omega) le_rfl (by have := sizeBound_4P2377 L; omega)
      ((hS (Fin 1) X 1 1 (MvPolynomial.X 0) 0 hX).2.1 (mvPolyAux_245 (by omega) 0)))
  simpa using h
/-- 证明函数属于指定子环且规模受控。 -/ theorem dimAux_12 (hs : 𝒢.s ≤ a) (ha : 0 < a) (hALeL : a ≤ L) (hX : 2 ≤ X) {f g : 𝒢.K}
    (hf : 𝒢.CoeffEvalH X L f) (hg : 𝒢.CoeffEvalH X L g) : 𝒢.CoeffEvalH X (L + dimA a 1) (f - g) := by
  have hS := Arithmetic.submoduleMatrix.NumberFieldSide.powLePowRightTotalDegreeNeg_2
  have h := aevalEqEvalEval (Fin 2) ![f, g] (MvPolynomial.X 0 + -MvPolynomial.X 1) hs hALeL hX
    (by rw [Fintype.card_fin]; simpa using Nat.pow_le_pow_right (show 0 < 2 by norm_num) ha)
    (fun l => by fin_cases l <;> simpa) (sizeAux_10 (by omega) _
      ((hS (Fin 2) X 1 1 _ _ hX).2.2.1 (mvPolyAux_245 (by omega) 0)
        ((hS (Fin 2) X 1 1 (MvPolynomial.X 1) 0 hX).2.1 (mvPolyAux_245 (by omega) 1))))
  simpa [sub_eq_add_neg] using h
end cardinalAux_3
end Arithmetic.V.SharpForm
end
end

/- P.M83787 -/
section
noncomputable section
namespace Arithmetic.V.SharpForm.TowerCondTowerCond
open MvPolynomial Arithmetic.V.EffectiveForm
open Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCond (subst)
/-- 给出 d (aeval x q) 的等价表达式。 -/ theorem mvPolyEq_9 {L ι : Type} [Field L] [CharZero L] [Fintype ι] [DecidableEq ι]
    (d : Derivation ℚ L L) (x : ι → L) (q : MvPolynomial ι ℤ) :
    d (aeval x q) = ∑ l, aeval x (pderiv l q) * d (x l) := by
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq, Finset.sum_add_distrib, add_mul]
  | mul_X p i hp =>
    simp only [map_mul, aeval_X, Derivation.leibniz, hp, pderiv_X, map_add,
      (add_mul), Finset.sum_add_distrib, smul_eq_mul, Finset.mul_sum]
    simp [Pi.single_apply, mul_comm, mul_left_comm]
/-- 给出 z.val (D (aeval c q)) 的等价表达式。 -/ theorem aevalEq_385 {K F ι : Type} [Field K] [CharZero K] [Field F] [Fintype ι]
    [DecidableEq ι] (z : Arithmetic.V.PtA K F) (D : Derivation ℚ K K) (c : ι → K) (hc : ∀ l, c l ∈ z.A)
    (hD : ∀ l, D (c l) ∈ z.A) (q : MvPolynomial ι ℤ) :
    z.val (D (aeval c q)) = ∑ l, z.val (D (c l)) * aeval (z.val ∘ c) (pderiv l q) := by
  have hp : ∀ l, aeval c (pderiv l q) ∈ z.A := fun l => (mvPolyEq_3 z c hc _).1
  rw [mvPolyEq_9, (algebraMapEqSum z _ _ fun l _ => z.A.mul_mem (hp l) (hD l)).2]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [algMap2 z (hp l) (hD l), (mvPolyEq_3 z c hc _).2, mul_comm]
/-- 证明 w = v s。 -/ theorem wEq_25 {σ ν F : Type} [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν]
    [Field F] {ρ : ν → MvPolynomial (σ ⊕ ν) ℤ} {x : σ ⊕ ν → F} {v : σ → σ ⊕ ν → F}
    (h : Tangent ρ x v) (s : σ) (w : σ ⊕ ν → F) (hw : ∀ t, w (.inl t) = if s = t then 1 else 0)
    (hρ : ∀ i, ∑ l, w l * aeval x (pderiv l (ρ i)) = 0) : w = v s := by
  obtain ⟨-, hdetAux, hvAux, shiftAux_7⟩ := h
  have hu : Matrix.mulVec (Matrix.of fun i j => aeval x (pderiv (.inr j) (ρ i)))
      (fun j => w (.inr j) - v s (.inr j)) = 0 := by
    funext i
    have e1 := hρ i
    have e2 := shiftAux_7 s i
    rw [Fintype.sum_sum_type] at e1 e2
    have e3A : ∑ t, w (.inl t) * aeval x (pderiv (.inl t) (ρ i)) =
        ∑ t, v s (.inl t) * aeval x (pderiv (.inl t) (ρ i)) :=
      Finset.sum_congr rfl fun t _ => by rw [hw, hvAux]
    have e4 : ∑ j, aeval x (pderiv (.inr j) (ρ i)) * (w (.inr j) - v s (.inr j)) =
        ∑ j, w (.inr j) * aeval x (pderiv (.inr j) (ρ i)) -
          ∑ j, v s (.inr j) * aeval x (pderiv (.inr j) (ρ i)) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
    rw [e4]
    linear_combination e1 - e2 - e3A
  have h0 := Matrix.eq_zero_of_mulVec_eq_zero hdetAux hu
  funext l
  cases l with
  | inl t => rw [hw, hvAux]
  | inr j => exact sub_eq_zero.mp (congrFun h0 j)
/-- 用多元多项式定义 equations。 -/ def equations {π σ ν : Type} (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (i : σ ⊕ ν) :
    MvPolynomial (π ⊕ (σ ⊕ ν)) ℤ :=
  i.elim (fun _ => 0) fun l => rename Sum.inr (ρ l)
/-- 给出 subst p (rename Sum.inr q) 的等价表达式。 -/ theorem renameEqAlgebraMap {π ι F : Type} [CommRing F] (p : π → F) (q : MvPolynomial ι ℤ) :
    subst p (rename Sum.inr q) = map (algebraMap ℤ F) q := by
  unfold subst
  rw [aeval_rename, Sum.elim_comp_inr]
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]
/-- 证明条件 AevalPderivCond。 -/ theorem univGtEquations {π σ ν F : Type} [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν]
    [Field F] {ρ : ν → MvPolynomial (σ ⊕ ν) ℤ} {x : σ ⊕ ν → F} {v : σ → σ ⊕ ν → F}
    (h : Tangent ρ x v) (p : π → F) :
    AevalPderivCond (Finset.univ.image Sum.inl) (fun i => subst p (equations ρ i)) x := by
  obtain ⟨hz, hdetAux, -, -⟩ := h
  have hmem : ∀ t : σ, (Sum.inl t : σ ⊕ ν) ∈ Finset.univ.image Sum.inl := fun t =>
    Finset.mem_image_of_mem _ (Finset.mem_univ t)
  have hU : ∀ i, i ∉ Finset.univ.image (Sum.inl : σ → σ ⊕ ν) → ∃ l, i = .inr l := by
    rintro (t | l) hi
    · exact absurd (hmem t) hi
    · exact ⟨l, rfl⟩
  have he : ∀ l, subst p (equations (π := π) ρ (.inr l)) = map (algebraMap ℤ F) (ρ l) := fun l =>
    renameEqAlgebraMap p (ρ l)
  refine ⟨fun i hi => ?_, fun w hw hLe_83 => ?_⟩
  · obtain ⟨l, rfl⟩ := hU i hi
    show aeval x (subst p (equations ρ (.inr l))) = 0
    rw [he, aeval_map_algebraMap]
    exact hz l
  · have hu : Matrix.mulVec (Matrix.of fun i j => aeval x (pderiv (.inr j) (ρ i))) (fun j => w (.inr j)) = 0 := by
      funext l
      have e1 := hLe_83 (.inr l) (by simp)
      simp only [he, pderiv_map, aeval_map_algebraMap] at e1
      rw [Fintype.sum_sum_type] at e1
      have e2 : ∑ t, w (.inl t) * aeval x (pderiv (.inl t) (ρ l)) = 0 :=
        Finset.sum_eq_zero fun t _ => by rw [hw _ (hmem t), zero_mul]
      rw [e2, zero_add] at e1
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
      rw [← e1]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    have h0 := Matrix.eq_zero_of_mulVec_eq_zero hdetAux hu
    funext k
    cases k with
    | inl t => exact hw _ (hmem t)
    | inr j => exact congrFun h0 j
/-- 证明单射性。 -/ theorem injectiveGtElim {σ ν : Type} (l : ν) :
    Function.Injective fun o : Option σ => o.elim (Sum.inr l : σ ⊕ ν) Sum.inl := by
  rintro (_ | a) (_ | b) h <;> simp_all
/-- 给出 pderiv (.inr l) (dualNum3 R l) 的等价表达式。 -/ theorem pderivEqRename_3 {σ ν : Type} [DecidableEq σ] [DecidableEq ν]
    (R : ν → MvPolynomial (Option σ) ℤ) (l : ν) :
    pderiv (.inr l) (dualNum3 R l) = rename (fun o : Option σ => o.elim (.inr l) .inl) (pderiv none (R l)) :=
  pderiv_rename (injectiveGtElim l) none (R l)
/-- 证明 pderiv (.inr k) (dualNum3 R l) = 0。 -/ theorem pderivEqZero_19 {σ ν : Type} [DecidableEq σ] [DecidableEq ν]
    (R : ν → MvPolynomial (Option σ) ℤ) {l k : ν} (h : k ≠ l) : pderiv (.inr k) (dualNum3 R l) = 0 := by
  apply pderiv_eq_zero_of_notMem_vars
  intro hk
  obtain ⟨o, -, ho⟩ := Finset.mem_image.mp (vars_rename _ _ hk)
  cases o <;> simp_all
/-- 证明条件 Tangent (dualNum3 R) x v。 -/ theorem tangentDualNumber {σ ν F : Type} [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν]
    [Field F] (R : ν → MvPolynomial (Option σ) ℤ) (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F)
    (hz : ∀ l, aeval x (dualNum3 R l) = 0)
    (hAevalGtElim_2 : ∀ l, aeval (x ∘ fun o : Option σ => o.elim (.inr l) .inl) (pderiv none (R l)) ≠ 0)
    (hvAux : ∀ s t, v s (.inl t) = if s = t then 1 else 0)
    (aevalPderiv_4 : ∀ s l, ∑ k, v s k * aeval x (pderiv k (dualNum3 R l)) = 0) : Tangent (dualNum3 R) x v := by
  refine ⟨hz, ?_, hvAux, aevalPderiv_4⟩
  have hM : (Matrix.of fun l k => aeval x (pderiv (.inr k) (dualNum3 R l))) =
      Matrix.diagonal fun l => aeval (x ∘ fun o : Option σ => o.elim (.inr l) .inl) (pderiv none (R l)) := by
    ext l k
    rw [Matrix.of_apply]
    by_cases h : l = k
    · subst h
      rw [Matrix.diagonal_apply_eq, pderivEqRename_3, aeval_rename]
    · rw [Matrix.diagonal_apply_ne _ h, pderivEqZero_19 R (Ne.symm h), map_zero]
  rw [hM, Matrix.det_diagonal]
  exact Finset.prod_ne_zero_iff.mpr fun l _ => hAevalGtElim_2 l
end Arithmetic.V.SharpForm.TowerCondTowerCond
end
end

/- P.M80986 -/
section
namespace Arithmetic.V.SharpForm.TowerCondTowerCond
open AbcStatement (tower)
/-- 归纳得 tower (h + k) x = tower h (tower k x)。 -/ theorem towerEq (h k x : ℕ) : tower (h + k) x = tower h (tower k x) := by
  induction h with
  | zero => simp [AbcStatement.tower]
  | succ h ih => rw [Nat.add_right_comm, AbcStatement.tower, ih, AbcStatement.tower]
/-- 归纳得 (tower h) 单调。 -/ theorem monotoneTower (h : ℕ) : Monotone (tower h) := by
  induction h with
  | zero => exact fun _ _ hab => hab
  | succ h ih => exact fun _ _ hab => Nat.pow_le_pow_right (by norm_num) (ih hab)
/-- 归纳得 x ≤ tower h x。 -/ theorem yLeTower (h x : ℕ) : x ≤ tower h x := by
  induction h with
  | zero => exact le_rfl
  | succ h ih => exact ih.trans Nat.lt_two_pow_self.le
/-- 取值为 g + 1 + dimA (g + 1) 1 + dimA (g + 1) 2。 -/ def factorialAux_23 (g : ℕ) : ℕ := g + 1 + dimA (g + 1) 1 + dimA (g + 1) 2
/-- 以 10 ^ 8 * (g + 1) ^ 3 作为左端的上界。 -/ theorem logBound_6 {g d : ℕ} (hd : d ≤ g) :
    10 ^ 4 * (g + d + 1) ^ 3 + 4 * (factorialAux_23 g + 1) ≤ 10 ^ 8 * (g + 1) ^ 3 := by
  have h1 : (g + d + 1) ^ 3 ≤ 8 * (g + 1) ^ 3 := by
    calc (g + d + 1) ^ 3 ≤ (2 * (g + 1)) ^ 3 := Nat.pow_le_pow_left (by omega) 3
      _ = 8 * (g + 1) ^ 3 := by ring
  have h2 : 1 ≤ g + 1 := by omega
  have h6Aux : (g + 1) ^ 2 ≤ (g + 1) ^ 3 := Nat.pow_le_pow_right h2 (by norm_num)
  have h7 : g + 1 ≤ (g + 1) ^ 3 := Nat.le_self_pow (by norm_num) _
  have h3 : (g + 2) ^ 2 ≤ 4 * (g + 1) ^ 3 := by nlinarith
  have h4 : g + 2 ≤ 2 * (g + 1) ^ 3 := by linarith
  have h5 : 1 ≤ (g + 1) ^ 3 := Nat.one_le_pow _ _ h2
  simp only [factorialAux_23, dimA, pow_one]
  nlinarith
/-- 以 towerAux_2 g 作为左端的上界。 -/ theorem towerBoundAux_11 {g d : ℕ} (hd : d ≤ g) : towerAux (g + d) (2 ^ factorialAux_23 g) ≤ towerAux_2 g := by
  have he := logBound_6 hd
  unfold towerAux towerAux_2
  rw [show (5 : ℕ) = 4 + 1 from rfl, towerEq]
  refine monotoneTower 4 ?_
  have hb : (2 ^ factorialAux_23 g + 1) ^ 4 ≤ 2 ^ (4 * (factorialAux_23 g + 1)) := by
    rw [pow_mul']
    exact Nat.pow_le_pow_left (by rw [pow_succ]; have := Nat.one_le_two_pow (n := factorialAux_23 g); omega) 4
  calc 2 ^ (10 ^ 4 * (g + d + 1) ^ 3) * (2 ^ factorialAux_23 g + 1)
      ≤ 2 ^ (10 ^ 4 * (g + d + 1) ^ 3) * 2 ^ (4 * (factorialAux_23 g + 1)) :=
        Nat.mul_le_mul_left _ ((Nat.le_self_pow (by norm_num) _).trans hb)
    _ = 2 ^ (10 ^ 4 * (g + d + 1) ^ 3 + 4 * (factorialAux_23 g + 1)) := (pow_add _ _ _).symm
    _ ≤ 2 ^ (10 ^ 8 * (g + 1) ^ 3) := Nat.pow_le_pow_right (by norm_num) he
    _ = tower 1 (10 ^ 8 * (g + 1) ^ 3) := rfl
/-- 证明 size (factorialAux_23 g) ≤ towerAux_2 g。 -/ theorem sizeLeTower_3 (g : ℕ) : size (factorialAux_23 g) ≤ towerAux_2 g := by
  have he := logBound_6 (le_refl g)
  unfold towerAux_2
  rw [show (5 : ℕ) = 2 + 3 from rfl, towerEq]
  refine monotoneTower 2 ?_
  exact (show factorialAux_23 g ≤ 10 ^ 8 * (g + 1) ^ 3 by omega).trans (yLeTower 3 _)
/-- 证明 g < size (factorialAux_23 g)。 -/ theorem lLtSize (g : ℕ) : g < size (factorialAux_23 g) :=
  (show g < factorialAux_23 g by unfold factorialAux_23; omega).trans_le (szBd3 _)
end Arithmetic.V.SharpForm.TowerCondTowerCond
end

/- P.M21329 -/
section
noncomputable section
namespace Arithmetic.V.SharpForm
open NumberField Module Height Arithmetic.V.SubIffFam Arithmetic.V.EffectiveForm Arithmetic.V.SchemeSetting Arithmetic.IsComplete Variety
open AbcStatement (tower)
open Fintype (card)
/-- 取值为 (N * factorial (2 ^ S)) ^ S。 -/ def logA (N : ℕ+) (S : ℕ) : ℕ+ := (N * factorial (2 ^ S)) ^ S
section
variable {K : Type} [Field K] [CharZero K] {n s : ℕ} (D : Fin n → Derivation ℚ K K)
/-- 用有限和定义 derivationAux_14。 -/ def derivationAux_14 (y : Fin n → K) (l : Fin n) : Derivation ℚ K K := ∑ j, (Matrix.of fun a i => D a (y i))⁻¹ l j • D j
/-- 用导子定义 rangeDerivation。 -/ def rangeDerivation (t : Fin s → K) (h : K) : Set K := Set.range t ∪
  {u | ∃ (I : Fin n → Fin s) (L : List (Fin n)), L.length < n ∧ u = foldrAux_2 (derivationAux_14 D (t ∘ I)) L h}
/-- 要求存在满足所列约束的 u。 -/ def ValSubringValCond_17 (Φ : Set K) (t : Fin s → K) (b : K) : Prop :=
  ∀ O : ValuationSubring K, ArithCond_2 O t → ∃ u : Fin n → K, (∀ i, u i ∈ Φ) ∧ 1 ≤ O.valuation (b * matrixDet_2 D u)
end
/-- 要求存在满足所列约束的 u。 -/ def Germ.LogNormCond {F : Type} [Field F] [NumberField F] (𝒢 : Germ F) (Φ : Set 𝒢.K) (N : ℕ+) (w : PlaceA F) (ℓ : ℝ) : Prop :=
  ∃ u : Fin 𝒢.s → 𝒢.K, (∀ i, u i ∈ Φ) ∧ matrixDet_2 𝒢.D u ≠ 0 ∧
    ℓ ≤ Real.log (w.norm (𝒢.z.val (matrixDet_2 𝒢.D u))) - normNormFinrank w (𝒢.z.val ∘ u) + Real.log (w.bound N)
/-- 规定所列情形至少成立一种。 -/ def NumFieldGermCond_3 (e : ℕ → ℕ → ℕ → ℕ) (err : ℕ → ℕ → ℕ → ℝ → ℝ) : Prop := ∀ (F : Type) [Field F] [NumberField F]
  (𝒢 : Germ F) (n a L β : ℕ) (Φ : Finset 𝒢.K), 𝒢.s ≤ n → 𝒢.MidMask a 2 L 3 → 2 ^ (L + dimA a 2) ≤ β → Φ.card ≤ 2 ^ β →
  (∀ u ∈ Φ, 𝒢.CoeffEvalH 2 L u) → Exceptional (e n β (finrank ℚ F)) (𝒢.z.val ∘ 𝒢.T) ∨ ∀ (N : ℕ+) (ℓ : PlaceA F → ℝ),
    ℓ.support.Finite → (∀ w, 𝒢.LogNormCond Φ N w (ℓ w)) → ∑ᶠ w, ℓ w ≤ (1 / 2 ^ β : ℝ) * ∑ i, logHeight₁ (𝒢.z.val (𝒢.T i)) +
      err n β (finrank ℚ F) (Real.log |(discr F : ℝ)|) + 2 * finrank ℚ F * Real.log (N : ℕ)
/-- 规定函数属于指定子环且规模受控。 -/ def CharZeroGermCond_5 : Prop := ∀ (F ι : Type) [Field F] [CharZero F] [Finite ι] (𝒢 : Germ F) (a X L : ℕ) (t : ι → 𝒢.K),
  𝒢.MidMask a X L 3 → (∀ l, 𝒢.CoeffEvalH X L (t l)) → IntermediateField.adjoin ℚ (Set.range t) = ⊤ →
    ∀ f, Sized X L 𝒢.T f → 𝒢.CoeffEvalH X L f
/-- 规定 {f | AlgOfSize g T f}.Finite 等条件。 -/ def CharZeroAlgIndependent : Prop := ∀ (K : Type) [Field K] [CharZero K] (n g : ℕ) (T : Fin n → K), n ≤ g → AlgebraicIndependent ℚ T →
  {f | AlgOfSize g T f}.Finite ∧ {f | AlgOfSize g T f}.ncard ≤ size (dimA g 2)
/-- 规定所列各项系数条件。 -/ def CharZeroGermCond_11 : Prop := ∀ (F : Type) [Field F] [CharZero F] (𝒢 : Germ F) (a X L s : ℕ) (t : Fin s → 𝒢.K) (h : 𝒢.K),
  𝒢.MidMask a X L 4 → s ≤ a → (∀ j, 𝒢.CoeffEvalH X L (t j)) → 𝒢.CoeffEvalH X L h → (rangeDerivation 𝒢.D t h).Finite ∧
    (rangeDerivation 𝒢.D t h).ncard ≤ (a + 1) ^ (2 * a + 1) ∧ ∀ u ∈ rangeDerivation 𝒢.D t h, 𝒢.CoeffEvalH X (L + dimA a 4) u
/-- 要求存在 j 使 b j ≠ 0。 -/ def NumFieldGermCond : Prop := ∀ (F α β : Type) [Field F] [NumberField F] [Fintype α] [Fintype β] (𝒢 : Germ F) (a L : ℕ)
  (y : α → 𝒢.K) (b : β → 𝒢.K), 𝒢.MidMask a 2 L 0 → card α + card β ≤ a → (∀ i, 𝒢.CoeffEvalH 2 L (y i)) → (∀ j, 𝒢.CoeffEvalH 2 L (b j)) →
  (∀ O : ValuationSubring 𝒢.K, ArithCond_2 O y → ∃ j, 1 ≤ O.valuation (b j)) → ∀ (w : PlaceA F) (N : ℕ+),
    (∀ i, w.norm (𝒢.z.val (y i)) ≤ w.bound N) →
      ∃ j, b j ≠ 0 ∧ 1 ≤ w.bound (logA N (size (L + dimA a 4))) * w.norm (𝒢.z.val (b j))
/-- 要求存在满足所列约束的 i。 -/ def NumFieldGermCond_7 : Prop := ∀ (F : Type) [Field F] [NumberField F] (𝒢 : Germ F) (a L q s : ℕ) (t : Fin q → Fin s → 𝒢.K),
  𝒢.MidMask a 2 L 1 → q ≤ a → (∀ i j, t i j ≠ 0 ∧ 𝒢.CoeffEvalH 2 L (t i j)) →
  (∀ O : ValuationSubring 𝒢.K, (∀ c : ℚ, (c : 𝒢.K) ∈ O) → ∃ i, ArithCond_2 O (t i)) →
    ∀ w : PlaceA F, ∃ i, ∀ j, w.norm (𝒢.z.val (t i j)) ≤ w.bound (logA 1 (size (L + dimA a 5)))
/-- 规定符合约束的对象存在。 -/ def NumFieldGermCond_4 : Prop := ∀ (F : Type) [Field F] [NumberField F] (𝒢 : Germ F) (a L s : ℕ) (t : Fin s → 𝒢.K) (b : 𝒢.K)
  (w : PlaceA F) (N : ℕ+), 𝒢.MidMask a 2 L 3 → (∀ j, 𝒢.CoeffEvalH 2 L (t j)) → 𝒢.CoeffEvalH 2 L b →
  (∀ j, w.norm (𝒢.z.val (t j)) ≤ w.bound N) → let N' := N ^ (𝒢.s + 1) * logA N (size (L + dimA a 5))
    (∀ Φ : Set 𝒢.K, Φ.Finite → s + Φ.ncard ^ 𝒢.s ≤ a → (∀ u ∈ Φ, 𝒢.CoeffEvalH 2 L u) → ValSubringValCond_17 𝒢.D Φ t b →
      𝒢.LogNormCond Φ N' w (-Real.log (w.norm (𝒢.z.val b)) - w.logNorm)) ∧ (s + s ^ 𝒢.s ≤ a →
    (∀ O : ValuationSubring 𝒢.K, ArithCond_2 O t → ∃ I : Fin 𝒢.s → Fin s, 1 ≤ O.valuation (b * arithmeticEqMvPoly 𝒢.D (t ∘ I))) →
      𝒢.LogNormCond (Set.range t ∪ Set.range fun j => 1 + t j) N' w (-Real.log (w.norm (𝒢.z.val b))))
/-- 估计有限和的上界。 -/ def NumFieldGermCond_2 : Prop := ∀ (F : Type) [Field F] [NumberField F] (𝒢 : Germ F) (a L q s m : ℕ) (t : Fin q → Fin s → 𝒢.K)
  (f : Fin q → 𝒢.K) (σ : Fin (𝒢.s + 1) → 𝒢.K), 𝒢.MidMask a 2 L 3 → s < a → 0 < m → m ≤ a → (∀ i j, 𝒢.CoeffEvalH 2 L (t i j)) →
  (∀ i, f i ≠ 0 ∧ 𝒢.CoeffEvalH 2 L (f i)) → (∀ l, 𝒢.CoeffEvalH 2 L (σ l)) → σ 0 ≠ 0 →
  (AlgebraicIndependent ℚ fun l : Fin 𝒢.s => σ l.succ / σ 0) →
  (∀ i (O : ValuationSubring 𝒢.K), ArithCond_2 O (t i) → ∀ l, σ l * f i ^ m ∈ O) → ∀ (c : PlaceA F → Fin q) (N : ℕ+),
    (∀ (w : PlaceA F) j, w.norm (𝒢.z.val (t (c w) j)) ≤ w.bound N) → ∑ i, logHeight₁ (𝒢.z.val (𝒢.T i)) ≤
      size (L + dimA a 3) * ((∑ᶠ w : PlaceA F, -Real.log (w.norm (𝒢.z.val (f (c w))))) +
        finrank ℚ F * (1 + 2 * Real.log (logA N (size (L + dimA a 5)) : ℕ)))
/-- 要求存在 z 使 z.val = P.valueAux。 -/ def NumFieldPointCond_3 : Prop := ∀ (k : Type) [Field k] [NumberField k] (V : Variety k) (F : Type) [Field F] [Algebra k F]
  (P : V.PtA F), ∃ z : Arithmetic.V.PtA V.K F, z.val = P.valueAux ∧ (∀ f, f ∈ z.A ↔ RegAt P.pt f) ∧ EffectiveLogDerivatives.SubmonoidEtaleCoordinatesIsOpenData z ∧
    Subfield.closure (z.A : Set V.K) = ⊤
/-- 规定所列各项赋值条件。 -/ def NumFieldBasisCond_10 : Prop := ∀ (k : Type) [Field k] [NumberField k] (V : Variety k) (q s : ℕ) (𝒜 : V.Atlas q s)
  (evalEqPoly : Basis (Fin V.dim) V.K (Derivation ℚ V.K V.K)), (∀ a b, evalEqPoly b (𝒜.τ a) = if a = b then 1 else 0) →
  (∀ O : ValuationSubring V.K, (∀ c : ℚ, (c : V.K) ∈ O) → ∃ i, ArithCond_2 O (𝒜.t i)) ∧ ∀ i, (∃ x, x ∈ (𝒜.U i).1) →
    (∀ (K : V.Divisor) (φ κ : V.K), K.RegAtEqnCond (φ • dim4 𝒜.τ) → K.EqnCond_3 (𝒜.U i) κ →
      (∀ O : ValuationSubring V.K, ArithCond_2 O (𝒜.t i) →
        ∃ I : Fin V.dim → Fin s, 1 ≤ O.valuation (κ / φ * arithmeticEqMvPoly evalEqPoly (𝒜.t i ∘ I))) ∧
      ∀ (D : V.Divisor) (h : V.K), D.IsClosedPresheafCond → D.EqnCond_3 (𝒜.U i) h →
        ValSubringValCond_17 evalEqPoly (rangeDerivation evalEqPoly (𝒜.t i) h) (𝒜.t i) (κ / φ * h)) ∧
    ∀ (A : V.Divisor) (m : ℕ) (f σ : V.K), A.EqnCond_3 (𝒜.U i) f → A.WittVectorMvPolyCond m σ →
      ∀ O : ValuationSubring V.K, ArithCond_2 O (𝒜.t i) → σ * f ^ m ∈ O
/-- 取值为 2 ^ dimA g 5 + (Nat.log 2 (j + 1) + 1)。 -/ def dimLog (g j : ℕ) : ℕ := 2 ^ dimA g 5 + (Nat.log 2 (j + 1) + 1)
/-- 规定 NumFieldDimCond_2 的适用条件。 -/ def ErrDimLogCond : Prop := ∀ e err, MvPolyCardCond_34 e err →
  NumFieldDimCond_2 (fun g j d => e g (dimLog g j) d + tower 3 (dimA g 3))
    fun g j d L => err g (dimLog g j) d L + (d * tower 4 (dimA g 4) : ℕ)
/-- 规定条件 NumFieldGermCond_3 e err。 -/ def ErrCond_4 : Prop := NumFieldPlaceCond → CharZeroGermCond → PrimeCharPCond_4 → InrInlCarrier → ∀ e err, MvPolyCardCond_34 e err → NumFieldGermCond_3 e err
/-- 规定条件 CharZeroGermCond_5。 -/ def LangCondCond_3 : Prop := CharZeroGermCond → InrInlCarrier → CharZeroGermCond_5
/-- 规定条件 CharZeroGermCond_11。 -/ def LangCond_18 : Prop := CharZeroGermCond → PrimeCharPCond_4 → CharZeroGermCond_11
/-- 规定条件 NumFieldGermCond。 -/ def LangCond_2 : Prop := NumFieldPlaceCond → CharZeroGermCond → CharZeroIsTranscendenceBasis_3 → NumFieldGermCond
/-- 规定条件 NumFieldGermCond_7。 -/ def LangCond_14 : Prop := NumFieldPlaceCond → CharZeroGermCond → NumFieldGermCond → NumFieldGermCond_7
/-- 规定条件 NumFieldGermCond_4。 -/ def LangCond_3 : Prop := NumFieldPlaceCond → CharZeroGermCond → PrimeCharPCond_4 → NumFieldGermCond → NumFieldGermCond_4
/-- 规定条件 NumFieldGermCond_2。 -/ def LangErrCond : Prop := NumFieldPlaceCond → MonotoneCondCond → MvPolyBddDegreeCond → IntermediateFieldSubmodMatrixData Lang.NumFieldPolyCond → CharZeroGermCond → InrInlCarrier →
  NumFieldGermCond → NumFieldGermCond_2
/-- 规定条件 NumFieldBasisCond_10。 -/ def ErrCond_5 : Prop := ValSubringAlgebraMapCond_7 → RankDimCond → NumFieldCharZeroCond → NumFieldAffineOpensCond_2 → NumFieldAffineOpensCond_3 →
  NumFieldBasisCond_10
/-- 规定条件 ErrDimLogCond。 -/ def ErrCond_2 : Prop := NumFieldPlaceCond → NumFieldDimCond → CharZeroGermCond → NumFieldPointCond_3 → NumFieldBasisCond_10 → CharZeroGermCond_5 → CharZeroAlgIndependent →
  CharZeroGermCond_11 → NumFieldGermCond_7 → NumFieldGermCond_4 → NumFieldGermCond_2 → (∀ e err, MvPolyCardCond_34 e err → NumFieldGermCond_3 e err) →
  ErrDimLogCond
/-- 规定条件 NumFieldPointCond fiveExponentials。 -/ def TowerCondArithCond : Prop := NumFieldPlaceCond → NumFieldDimCond → NumFieldPointCond_3 → NumFieldBasisCond_10 → NumFieldGermCond_7 → NumFieldPointCond fiveExponentials
/-- 规定 ArithCond_32 ∧ ArithCond_137。 -/ def TowerCondArithCond_2 : Prop := ErrDimLogCond → TowerCond_5 → NumFieldPointCond fiveExponentials → ArithCond_32 ∧ ArithCond_137
/-- 规定 MvPolyCardCond_7 的适用条件。 -/ def TowerCondTowerCond : Prop := CharZeroGermCond → GermSizeCond → CharZeroGermCond_4 → InrInlCarrier → TowerCond_5 →
  EffectiveLogDerivatives.MvPolyCardCond_7 towerAux_2 towerAux_2
/-- 规定 NumFieldFinrankCond_79 的适用条件。 -/ def TowerCondTowerCond_2 : Prop := MvPolyBddDegreeCond → TowerCond_5 → EffectiveLogDerivatives.NumFieldFinrankCond_79 towerAux_2 towerAux_2
end Arithmetic.V.SharpForm
end
end

/- P.M54375 -/
section
namespace Arithmetic.V.SharpForm
open MvPolynomial NumberField Module Height Arithmetic.V.EffectiveForm TowerCondTowerCond
open Fintype (card)
open Arithmetic.submoduleMatrix.NumberFieldSide (MatDer)
namespace TowerCondTowerCond
/-- 证明 (rename f P) 满足规模界 b。 -/ theorem boundedDegreeRename {σ τ : Type} {f : σ → τ} (hf : Function.Injective f) {b : ℕ}
    {P : MvPolynomial σ ℤ} (h : BddDegA b P) : BddDegA b (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans h.1, ?_⟩
  rw [support_rename_of_injective hf,
    Finset.sum_image fun _ _ _ _ h => Finsupp.mapDomain_injective hf h]
  simpa only [coeff_rename_mapDomain f hf] using h.2
/-- 证明 P 满足规模界 b'。 -/ theorem boundedDegree {σ : Type} {b b' : ℕ} {P : MvPolynomial σ ℤ} (h : b ≤ b') (hP : BddDegA b P) :
    BddDegA b' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩
/-- 证明有界非零多项式关系的存在性。 -/ theorem exceptionalAux {σ F : Type} [CommRing F] {b b' : ℕ} {t : σ → F} (h : b ≤ b')
    (ht : Exceptional b t) : Exceptional b' t :=
  let ⟨H, h0, hb, hz⟩ := ht
  ⟨H, h0, boundedDegree h hb, hz⟩
end TowerCondTowerCond
/-- 证明条件 TowerCondTowerCond。 -/ theorem logHcard : TowerCondTowerCond := by
  intro hreg fIdentity isAbovePlace_4 hDepPos_3 hdiag g σ ν _ _ _ _ ρ hcard hρ F _ _ hdegAux x v htan
  by_cases hex : Exceptional (towerAux_2 g) (x ∘ .inl)
  · exact .inl hex
  right
  have hσ : card σ ≤ g := (Nat.le_add_right _ _).trans (Fintype.card_sum (α := σ) (β := ν) ▸ hcard)
  have hν : card ν ≤ g := (Nat.le_add_left _ _).trans (Fintype.card_sum (α := σ) (β := ν) ▸ hcard)
  obtain ⟨germ17, hs₀, -⟩ := fIdentity.2
  have : IsEmpty (Fin germ17.s) := by rw [hs₀]; infer_instance
  have finsuppSingle_53 : ∀ i, MatDer 2 (size (g + 1)) (equations (π := Empty) ρ i) := by
    rintro (t | l)
    · exact ⟨by simp [equations], by simp [equations, Arithmetic.submoduleMatrix.NumberFieldSide.supportCoeff]⟩
    · exact sizeAux_2 (by norm_num) le_rfl ((Nat.le_succ g).trans (szBd3 _))
        (boundedDegreeRename Sum.inr_injective (hρ l))
  obtain ⟨𝒢, ε, c, e, hc, -, hT, hCBound_4⟩ := isAbovePlace_4 ℚ F germ17 (g + 1) 2 (g + 1) Empty (σ ⊕ ν) Empty.elim
    (Finset.univ.image Sum.inl) (equations ρ) x (by omega) le_rfl le_rfl
    (by rw [Fintype.card_empty, zero_add]; exact hcard.trans (Nat.le_succ g |>.trans Nat.lt_two_pow_self.le))
    (fun k => k.elim) finsuppSingle_53 (univGtEquations htan _)
  let ψ : σ → Fin 𝒢.s := fun s => e (.inr ⟨.inl s, Finset.mem_image_of_mem _ (Finset.mem_univ s)⟩)
  have hψ : Function.Bijective ψ := by
    refine ⟨fun s t h => ?_, fun b => ?_⟩
    · simpa using e.injective h
    · rcases hb : e.symm b with k | ⟨i, hi⟩
      · exact isEmptyElim k
      · obtain ⟨s, -, rfl⟩ := Finset.mem_image.mp hi
        exact ⟨s, by rw [← e.apply_symm_apply b, hb]⟩
  let φ : Fin 𝒢.s → σ := (Equiv.ofBijective ψ hψ).symm
  have hψφ : ∀ b, ψ (φ b) = b := (Equiv.ofBijective ψ hψ).apply_symm_apply
  have hAlgebraMapEq_140 : ∀ b, 𝒢.T b = c (.inl (φ b)) := fun b =>
    (congrArg 𝒢.T (hψφ b).symm).trans (hT _)
  have hφ : Function.Injective φ := (Equiv.ofBijective ψ hψ).symm.injective
  have hs : 𝒢.s ≤ g + 1 := by
    have := Fintype.card_congr (Equiv.ofBijective ψ hψ)
    rw [Fintype.card_fin] at this
    omega
  have hCNotMemAdjoin : ∀ l, c l ∈ 𝒢.z.A := fun l => (hc l).1.1
  have hx : x = 𝒢.z.val ∘ c := funext fun l => (hc l).2.symm
  have hxq : ∀ q, aeval x q = 𝒢.z.val (aeval c q) := fun q => by
    rw [hx, (mvPolyEq_3 𝒢.z c hCNotMemAdjoin q).2]
  have pNat_3 : 𝒢.MidMask (g + 1) 2 (g + 1 + dimA (g + 1) 1) 2 := by
    refine ⟨hs, by omega, le_rfl, fun H hH hHAux hzeroA => hex ⟨rename φ H, fun h0 => hH ?_, ?_, ?_⟩⟩
    · exact rename_injective φ hφ (h0.trans (map_zero _).symm)
    · exact boundedDegree (sizeLeTower_3 g) (boundedDegreeRename hφ (b := size (factorialAux_23 g)) hHAux)
    · have hfunAux : (x ∘ Sum.inl) ∘ φ = 𝒢.z.val ∘ 𝒢.T := funext fun b => by simp [hAlgebraMapEq_140, hx]
      rw [aeval_rename, hfunAux]
      exact hzeroA
  have hR := hreg F 𝒢 (g + 1) 2 (g + 1 + dimA (g + 1) 1)
  have transcendentalAlgebraMap_9 := hR.2.1 le_rfl
  have hDrestrict : ∀ b l, 𝒢.D b (c l) ∈ 𝒢.z.A := fun b l =>
    (hR.2.2.2.2.2.1 (c l) (𝒢.D b) pNat_3 (hc l).1 fun i => transcendentalAlgebraMap_9.1.2 b i).1
  have hrel : ∀ l : ν, ∃ P : MvPolynomial (Option (Fin 𝒢.s)) ℤ, MatDer 2 (size (factorialAux_23 g)) P ∧
      aeval (fun o => o.elim (c (.inr l)) 𝒢.T) P = 0 ∧
      aeval (fun o => 𝒢.z.val (o.elim (c (.inr l)) 𝒢.T)) (pderiv none P) ≠ 0 := fun l =>
    (hDepPos_3 F 𝒢 (Fin 𝒢.s) 𝒢.T).2 (g + 1) 2 (g + 1 + dimA (g + 1) 1) (c (.inr l)) pNat_3 𝒢.basis.1
      transcendentalAlgebraMap_9.2 (hc _).1 fun d hd => by rw [hR.2.2.1 d]; simp [hd]
  choose P hchainAux_3 hAevalAevalEq_3 hchainAux_2 using hrel
  let R : ν → MvPolynomial (Option σ) ℤ := fun l => rename (Option.map φ) (P l)
  have hmapAux : Function.Injective (Option.map φ) := Option.map_injective hφ
  have hcR : ∀ l, aeval c (dualNum3 R l) = 0 := fun l => by
    have hf : c ∘ ((fun o : Option σ => o.elim (Sum.inr l : σ ⊕ ν) Sum.inl) ∘ Option.map φ) =
        fun o => o.elim (c (.inr l)) 𝒢.T := by
      funext o
      cases o with
      | none => rfl
      | some b => simp [hAlgebraMapEq_140]
    simp only [dualNum3, R, rename_rename, aeval_rename, hf]
    exact hAevalAevalEq_3 l
  have hz : ∀ l, aeval x (dualNum3 R l) = 0 := fun l => by rw [hxq, hcR, valEqZero2]
  have hAevalGtElim_2 : ∀ l, aeval (x ∘ fun o : Option σ => o.elim (.inr l) .inl) (pderiv none (R l)) ≠ 0 := by
    intro l
    have e1 : pderiv none (R l) = rename (Option.map φ) (pderiv none (P l)) := pderiv_rename hmapAux none (P l)
    have hf : (x ∘ fun o : Option σ => o.elim (Sum.inr l : σ ⊕ ν) Sum.inl) ∘ Option.map φ =
        fun o => 𝒢.z.val (o.elim (c (.inr l)) 𝒢.T) := by
      funext o
      cases o with
      | none => simp [hx]
      | some b => simp [hAlgebraMapEq_140, hx]
    rw [e1, aeval_rename, hf]
    exact hchainAux_2 l
  have aevalPderiv_4 : ∀ s l, ∑ k, v s k * aeval x (pderiv k (dualNum3 R l)) = 0 := by
    intro s l
    have hAevalEqAlgebraMap_3 : ∀ q : MvPolynomial (σ ⊕ ν) ℤ, aeval c q = 0 →
        ∑ k, 𝒢.z.val (𝒢.D (ψ s) (c k)) * aeval x (pderiv k q) = 0 := fun q hq => by
      have h := aevalEq_385 𝒢.z (𝒢.D (ψ s)) c hCNotMemAdjoin (fun k => hDrestrict _ k) q
      rw [hq, map_zero, valEqZero2, ← hx] at h
      exact h.symm
    have hw : (fun k => 𝒢.z.val (𝒢.D (ψ s) (c k))) = v s := by
      refine wEq_25 htan s _ (fun t => ?_) (fun j => hAevalEqAlgebraMap_3 _ ?_)
      · have h1 : c (.inl t) = 𝒢.T (ψ t) :=
          (hT ⟨.inl t, Finset.mem_image_of_mem _ (Finset.mem_univ t)⟩).symm
        simp only [h1, 𝒢.dual, hψ.1.eq_iff]
        split_ifs <;> simp [valEqOne, valEqZero2]
      · have h := hCBound_4 (.inr j) (by simp)
        simpa [equations, aeval_rename] using h
    have h := hAevalEqAlgebraMap_3 _ (hcR l)
    simpa only [congrFun hw] using h
  have hTangentEq : Tangent (dualNum3 R) x v := tangentDualNumber R x v hz hAevalGtElim_2 htan.2.2.1 aevalPderiv_4
  have hRb : ∀ l, BddDegA (2 ^ 2 ^ factorialAux_23 g) (R l) := fun l => boundedDegreeRename hmapAux (hchainAux_3 l)
  have hν' : card ν ≤ 2 ^ 2 ^ factorialAux_23 g := hν.trans (lLtSize g).le
  rcases hdiag g (2 ^ factorialAux_23 g) σ ν R hσ hν' hRb F x v hTangentEq with hexc | hbound
  · exact absurd (exceptionalAux (towerBoundAux_11 hdegAux) hexc) hex
  intro a b ha hb
  have h := hbound a b ha hb
  dsimp only at h
  have hβ : (g : ℝ) + 1 ≤ 2 ^ 2 ^ factorialAux_23 g := by
    have h' : g + 1 ≤ 2 ^ 2 ^ factorialAux_23 g := lLtSize g
    exact_mod_cast h'
  have hinv : (1 / 2 ^ 2 ^ factorialAux_23 g : ℝ) ≤ 1 / ((g : ℝ) + 1) :=
    one_div_le_one_div_of_le (Nat.cast_add_one_pos g) hβ
  have hValueNonneg_75 : 0 ≤ ∑ i, logHeight₁ (x (.inl i)) := Finset.sum_nonneg fun _ _ => zero_le_logHeight₁ _
  have hLogHeightEqSumNonneg : 0 ≤ ∑ j, logHeight₁ (x (.inr j)) := Finset.sum_nonneg fun _ _ => zero_le_logHeight₁ _
  have h1 : (1 / 2 ^ 2 ^ factorialAux_23 g : ℝ) * ∑ i, logHeight₁ (x (.inl i)) ≤
      1 / ((g : ℝ) + 1) * ∑ l, logHeight₁ (x l) := by
    rw [Fintype.sum_sum_type]
    calc (1 / 2 ^ 2 ^ factorialAux_23 g : ℝ) * ∑ i, logHeight₁ (x (.inl i))
        ≤ 1 / ((g : ℝ) + 1) * ∑ i, logHeight₁ (x (.inl i)) := mul_le_mul_of_nonneg_right hinv hValueNonneg_75
      _ ≤ 1 / ((g : ℝ) + 1) * (∑ i, logHeight₁ (x (.inl i)) + ∑ j, logHeight₁ (x (.inr j))) :=
        mul_le_mul_of_nonneg_left (by linarith) (one_div_pos.mpr (Nat.cast_add_one_pos g)).le
  have h2 : (towerAux (g + finrank ℚ F) (2 ^ factorialAux_23 g) : ℝ) ≤ towerAux_2 g := by
    exact_mod_cast towerBoundAux_11 hdegAux
  linarith
end Arithmetic.V.SharpForm
end

/- P.M22208 -/
section
noncomputable section
namespace Arithmetic.V.SharpForm.ErrCond_2
open NumberField Module Height MvPolynomial Arithmetic.V.EffectiveForm Arithmetic.IsComplete Variety
open AbcStatement (tower)
open Arithmetic.submoduleMatrix.NumberFieldSide (MatDer)
/-- 证明 P 满足规模界 b。 -/ private theorem boundedDegree_22 {σ : Type} {b : ℕ} {P : MvPolynomial σ ℤ} (h : MatDer 2 b P) : BddDegA b P :=
  ⟨h.1, h.2⟩
/-- 证明条件 MatDer 2 b P。 -/ private theorem totalDegreeEqDerivation {σ : Type} {g b : ℕ} {P : MvPolynomial σ ℤ} (hg : g ≤ b) (h : BddDegA g P) :
    MatDer 2 b P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right two_pos hg)⟩
/-- 证明有界非零多项式关系的存在性。 -/ private theorem exceptionalAux {e e' : ℕ} (h : e ≤ e') {σ F : Type} [CommRing F] {t : σ → F}
    (ht : Exceptional e t) : Exceptional e' t := by
  obtain ⟨H, hH, ⟨hd, hs⟩, hvAux⟩ := ht
  exact ⟨H, hH, ⟨hd.trans h, hs.trans (Nat.pow_le_pow_right (by norm_num) h)⟩, hvAux⟩
/-- 证明条件 IsTranscendenceBasis ℚ τ。 -/ private theorem isTranscendenceBasisAux_3 {K : Type} [Field K] [CharZero K] {n : ℕ} {τ : Fin n → K}
    (hτ : AlgebraicIndependent ℚ τ) (h : ∀ f, ∃ g, AlgOfSize g τ f) : IsTranscendenceBasis ℚ τ := by
  rw [hτ.isTranscendenceBasis_iff_isAlgebraic]
  refine ⟨fun f => ?_⟩
  by_contra hf
  obtain ⟨g, H, hH, -, hzeroA⟩ := h f
  have hind := (hτ.option_iff_transcendental f).2 hf
  apply hH
  have h1 : aeval (fun o : Option (Fin n) => o.elim f τ) (MvPolynomial.map (algebraMap ℤ ℚ) H) = 0 := by
    rw [MvPolynomial.aeval_map_algebraMap]
    exact hzeroA
  have h2 : MvPolynomial.map (algebraMap ℤ ℚ) H = 0 := by
    rw [algebraicIndependent_iff_injective_aeval] at hind
    exact hind (h1.trans (map_zero _).symm)
  exact MvPolynomial.map_injective _ (algebraMap ℤ ℚ).injective_int (h2.trans (map_zero _).symm)
/-- 证明 f 非零。 -/ private theorem fNeZero {k : Type} [Field k] {V : Variety k} {D : V.Divisor}
    {U : V.X.affineOpens} {f : V.K} (hU : ∃ x, x ∈ U.1) (hf : D.EqnCond_3 U f) : f ≠ 0 := by
  obtain ⟨x, hx⟩ := hU
  rintro rfl
  exact (hf x hx).1 (zero_div _)
/-- 证明条件 𝒢.LogNormCond Ψ N w ℓ。 -/ private theorem arithmeticErrCond {F : Type} [Field F] [NumberField F] {𝒢 : Germ F} {Φ Ψ : Set 𝒢.K} (h : Φ ⊆ Ψ)
    {N : ℕ+} {w : PlaceA F} {ℓ : ℝ} (hΦ : 𝒢.LogNormCond Φ N w ℓ) : 𝒢.LogNormCond Ψ N w ℓ := by
  obtain ⟨u, hu, hJA, hle⟩ := hΦ
  exact ⟨u, fun i => h (hu i), hJA, hle⟩
/-- 用函数芽定义 germAux_6。 -/ def germAux_6 {k : Type} [Field k] [NumberField k] {V : Variety k} {q s : ℕ} (𝒜 : V.Atlas q s)
    (evalEqPoly : Basis (Fin V.dim) V.K (Derivation ℚ V.K V.K))
    (hderAux : ∀ a b, evalEqPoly b (𝒜.τ a) = if a = b then 1 else 0) (hτ : IsTranscendenceBasis ℚ 𝒜.τ)
    {F : Type} [Field F] (z : Arithmetic.V.PtA V.K F) (hloc : Arithmetic.V.EffectiveLogDerivatives.SubmonoidEtaleCoordinatesIsOpenData z)
    (hValEq : Subfield.closure (z.A : Set V.K) = ⊤) (hmem : ∀ i, 𝒜.τ i ∈ z.A) : Germ F where
  K := V.K
  s := V.dim
  T := 𝒜.τ
  basis := hτ
  D := ⇑evalEqPoly
  dual i j := by
    rw [hderAux j i]
    by_cases hij : i = j
    · simp [hij]
    · simp [hij, Ne.symm hij]
  z := z
  isLocal := hloc
  mvPolyEqEval := hValEq
  mem := hmem
variable {F : Type} [Field F] [NumberField F]
open Classical in
/-- 用范数对数定义 logElim。 -/ def logElim {ι : Type} (κ : ι → F) (φ : F) (c : PlaceA F → ι) (T : Finset (PlaceA F)) (h : T → F)
    (w : PlaceA F) : ℝ :=
  -Real.log (w.norm (κ (c w) / φ * if hw : w ∈ T then h ⟨w, hw⟩ else 1)) - if w ∈ T then w.logNorm else 0
/-- 证明所列各项范数对数条件。 -/ private theorem logElimEqPlace (hPL : NumFieldPlaceCond) {ι : Type} [Finite ι] (κ : ι → F) (hκ : ∀ i, κ i ≠ 0) (φ : F)
    (hφ : φ ≠ 0) (c : PlaceA F → ι) (T : Finset (PlaceA F)) (h : T → F) (hh : ∀ w, h w ≠ 0) :
    (logElim κ φ c T h).support.Finite ∧ ∑ᶠ w, logElim κ φ c T h w =
      (∑ᶠ w : PlaceA F, -Real.log (w.norm (κ (c w)))) + ∑ w : T, (-Real.log (w.1.norm (h w)) - w.1.logNorm) := by
  classical
  obtain ⟨hm, -, hp, -, -⟩ := hPL F
  have hpos : ∀ (w : PlaceA F) (x : F), x ≠ 0 → 0 < w.norm x := fun w x hx =>
    lt_of_le_of_ne (hm w x x).2.2.1 (Ne.symm fun h0 => hx ((hm w x x).2.2.2.1.mp h0))
  set A : PlaceA F → ℝ := fun w => Real.log (w.norm (κ (c w))) with hA
  set B : PlaceA F → ℝ := fun w => Real.log (w.norm φ) with hB
  set C : PlaceA F → ℝ :=
    fun w => if hw : w ∈ T then Real.log (w.norm (h ⟨w, hw⟩)) + w.logNorm else 0 with hC
  have hptAux : ∀ w, logElim κ φ c T h w = -A w + B w - C w := by
    intro w
    have hk := hpos w _ (hκ (c w))
    have hf := hpos w _ hφ
    have hmul : ∀ x y : F, w.norm (x * y) = w.norm x * w.norm y := fun x y => (hm w x y).1
    have hinv : ∀ x : F, w.norm x⁻¹ = (w.norm x)⁻¹ := fun x => (hm w x x).2.1
    by_cases hw : w ∈ T
    · have hx := hpos w _ (hh ⟨w, hw⟩)
      simp only [logElim, hA, hB, hC, hw, ↓reduceDIte, ↓reduceIte, hmul, div_eq_mul_inv, hinv]
      rw [Real.log_mul (by positivity) hx.ne', Real.log_mul hk.ne' (inv_pos.mpr hf).ne', Real.log_inv]
      ring
    · simp only [logElim, hA, hB, hC, hw, ↓reduceDIte, ↓reduceIte, hmul, div_eq_mul_inv, hinv]
      have h1 : w.norm 1 = 1 := by
        have h0 : w.norm 1 ≠ 0 := fun h0 => one_ne_zero ((hm w 1 1).2.2.2.1.mp h0)
        have h2 := (hm w 1 1).1
        rw [mul_one] at h2
        exact mul_left_cancel₀ h0 (h2.symm.trans (mul_one _).symm)
      rw [h1, mul_one, Real.log_mul hk.ne' (inv_pos.mpr hf).ne', Real.log_inv]
      ring
  have hReduceDIteEq : ∀ w, w ∉ T → C w = 0 := fun w hw => by simp only [hC, hw, ↓reduceDIte]
  have argAux_12 : (Function.support A).Finite := by
    refine (Set.finite_iUnion fun i => (hp (κ i) (hκ i)).1).subset fun w hw => ?_
    refine Set.mem_iUnion.mpr ⟨c w, fun h1 => hw ?_⟩
    simp only [hA, h1, Real.log_one]
  have hBf : (Function.support B).Finite :=
    (hp φ hφ).1.subset fun w hw h1 => hw (by simp only [hB, h1, Real.log_one])
  have hCf : (Function.support C).Finite := T.finite_toSet.subset fun w hw => by
    by_contra hT
    exact hw (hReduceDIteEq w (Finset.mem_coe.not.mp hT))
  have hSupportEq_8 : (Function.support fun w => -A w).Finite :=
    argAux_12.subset fun w hw h0 => hw (show -A w = 0 by rw [h0, neg_zero])
  have hAB : (Function.support fun w => -A w + B w).Finite :=
    (hSupportEq_8.union hBf).subset (Function.support_add _ _)
  have heq : logElim κ φ c T h = fun w => -A w + B w - C w := funext hptAux
  refine ⟨heq ▸ (hAB.union hCf).subset (Function.support_sub _ _), ?_⟩
  rw [heq, finsum_sub_distrib hAB hCf, finsum_add_distrib hSupportEq_8 hBf]
  have hsB : ∑ᶠ w, B w = 0 := (hp φ hφ).2
  have hsC : ∑ᶠ w, C w = ∑ w : T, (Real.log (w.1.norm (h w)) + w.1.logNorm) := by
    rw [finsum_eq_sum_of_support_subset C (s := T) fun w hw => by
      by_contra hT
      exact hw (hReduceDIteEq w (Finset.mem_coe.not.mp hT)), ← Finset.sum_coe_sort T C]
    refine Finset.sum_congr rfl fun w _ => ?_
    simp only [hC, w.2, ↓reduceDIte]
  have hsTImpl : ∑ w : T, (-Real.log (w.1.norm (h w)) - w.1.logNorm) =
      -∑ w : T, (Real.log (w.1.norm (h w)) + w.1.logNorm) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun w _ => by ring
  rw [hsB, hsC, hsTImpl]
  ring
/-- 估计 sqrtBoundFrame 的上界。 -/ private theorem sqrtBound_3 {sqrtBoundFrame frameA H Y S B E d lamE C1 SiegelSetBounds g : ℝ} (hsum : frameA = sqrtBoundFrame) (hkeyAux : frameA ≤ 1 / B * H + E + 2 * d * lamE)
    (hH : H ≤ S * (Y + d * C1)) (hH0 : 0 ≤ H) (hS : 0 < S) (hSB : (g + 1) * S ≤ B) (hg : 0 ≤ g) (hd : 0 ≤ d)
    (hC : 2 * lamE + C1 ≤ SiegelSetBounds) (hcomapA : 0 ≤ C1) : sqrtBoundFrame ≤ 1 / (g + 1) * Y + (E + d * SiegelSetBounds) := by
  have hB : 0 < B := lt_of_lt_of_le (by positivity) hSB
  have hClosedBallMembership_2 : 0 ≤ Y + d * C1 := by
    by_contra hneg
    rw [not_le] at hneg
    nlinarith
  have h1 : 1 / B * H ≤ 1 / (g + 1) * (Y + d * C1) := by
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hB]
    calc H ≤ S * (Y + d * C1) := hH
      _ = 1 / (g + 1) * (Y + d * C1) * ((g + 1) * S) := by field_simp
      _ ≤ 1 / (g + 1) * (Y + d * C1) * B := by
        apply mul_le_mul_of_nonneg_left hSB
        positivity
  have h2 : 1 / (g + 1) * (d * C1) ≤ d * C1 := by
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg hd hcomapA]
  have h3 : d * (2 * lamE + C1) ≤ d * SiegelSetBounds := mul_le_mul_of_nonneg_left hC hd
  rw [← hsum]
  nlinarith
/-- 汇集 chartA、rank 等数据。 -/ structure NumHt (g j β Z C a L : ℕ) (N : ℕ+) : Prop where
  chartA : logA 1 (size (g + 1 + dimA (g + 1) 5)) = N
  rank : g + 1 ≤ a
  level : L = a + (g + 1 + dimA (g + 1) 4)
  size_le : size (L + dimA a 3) ≤ Z
  count : ∀ q s, q + s ≤ g → (q + 1) * (s + s + size (dimA g 2) * (g + 2) ^ (2 * g + 3)) ≤ 2 ^ β
  frame : 2 ^ (g + 1 + dimA (g + 1) 4 + dimA (g + 1) 2) ≤ β
  family : ∀ s n x, s ≤ g → n ≤ g → x ≤ (g + 2) ^ (2 * g + 3) → s + x ^ n ≤ a ∧ s + s ^ n ≤ a
  slope : (j + 1) * size (g + 1 + dimA (g + 1) 3) ≤ 2 ^ β
  logBd7 : ∀ n ≤ g, 2 * Real.log ((N ^ (n + 1) * logA N (size (L + dimA a 5)) : ℕ+) : ℕ) +
    (1 + 2 * Real.log (logA N (size (g + 1 + dimA (g + 1) 5)) : ℕ)) ≤ C
/-- 证明条件 NumFieldDimCond_2。 -/ theorem addGtErr (hPL : NumFieldPlaceCond) (hbal : NumFieldDimCond) (injectiveAlgebraMap_25 : CharZeroGermCond) (hLP : NumFieldPointCond_3) (hstrictImpl : NumFieldBasisCond_10)
    (hSR : CharZeroGermCond_5) (hCe : CharZeroAlgIndependent) (independentAux_5 : CharZeroGermCond_11) (hBC : NumFieldGermCond_7) (independentAux_4 : NumFieldGermCond_4)
    (independentAux_2 : NumFieldGermCond_2) {e : ℕ → ℕ → ℕ → ℕ} {err : ℕ → ℕ → ℕ → ℝ → ℝ} (err15 : NumFieldGermCond_3 e err) (β : ℕ → ℕ → ℕ)
    (Z B : ℕ → ℕ) (hN : ∀ g j, ∃ a L N, NumHt g j (β g j) (Z g) (B g) a L N) :
    NumFieldDimCond_2 (fun g j d => e g (β g j) d + Z g) fun g j d L => err g (β g j) d L + (d * B g : ℕ) := by
  intro g j₀ k _ _ V q s 𝒜 K A φ κ a m σ h𝒜 hK hφ hκ hA hm hσ ha F _ _ _ P hP
  classical
  beta_reduce
  obtain ⟨a₂, L₂, N₁, hn⟩ := hN g j₀
  generalize β g j₀ = β₀ at hn ⊢
  generalize Z g = Z₀ at hn ⊢
  generalize B g = B₀ at hn ⊢
  obtain ⟨L₁, hL1Aux⟩ : ∃ L₁, L₁ = g + 1 + dimA (g + 1) 4 := ⟨_, rfl⟩
  by_cases hx : Exceptional (e g β₀ (finrank ℚ F) + Z₀) (P.valueAux ∘ 𝒜.τ)
  · exact Or.inl hx
  right
  intro c T D h hc hD
  have hqs : q + s ≤ g := h𝒜.1
  have hdim : V.dim ≤ s := by
    simpa using Fintype.card_le_of_injective _ 𝒜.independent.injective.of_comp
  have c1 := dimPos (g + 1) 1
  have hAddCommEq : 2 * dimA (g + 1) 1 ≤ dimA (g + 1) 2 := dimBound_6 (g + 1) 1
  have hProdsEqCardImageLe : 2 * dimA (g + 1) 2 ≤ dimA (g + 1) 3 := dimBound_6 (g + 1) 2
  have hDimEqAdd_2 : 2 * dimA (g + 1) 3 ≤ dimA (g + 1) 4 := dimBound_6 (g + 1) 3
  have hrank := hn.rank
  have hDimBoundEq_2 := dimBound_10 3 hrank
  have hL2 := hn.level
  have hSizeEqLeSucc : g ≤ size (g + 1) := (Nat.le_succ g).trans (szBd3 _)
  obtain ⟨hHsizeEq, evalEqPoly, hderAux⟩ := hbal k V 𝒜.τ 𝒜.independent
  have hτ := isTranscendenceBasisAux_3 𝒜.independent hHsizeEq
  obtain ⟨z, hzvImpl, hzAImpl, hIndependent_3, hIndependent_2⟩ := hLP k V F P
  have hIndependent : ∀ i j, 𝒜.t i j ∈ z.A := fun i j =>
    (hzAImpl _).2 (((𝒜.coordinates i) _).2 (Algebra.subset_adjoin ⟨j, rfl⟩) P.pt (hP i))
  let 𝒢 : Germ F := germAux_6 𝒜 evalEqPoly hderAux hτ z hIndependent_3 hIndependent_2 fun i => hIndependent 0 (𝒜.base i)
  have hvalAux : z.val ∘ 𝒢.T = P.valueAux ∘ 𝒜.τ := by
    rw [hzvImpl]
    rfl
  have hExceptionalEq_2 : ¬ Exceptional Z₀ (z.val ∘ 𝒢.T) := fun h' =>
    hx (exceptionalAux (by omega) (hvalAux ▸ h'))
  have hExceptionalEq_3 : ¬ Exceptional (e g β₀ (finrank ℚ F)) (z.val ∘ 𝒢.T) := fun h' =>
    hx (exceptionalAux (by omega) (hvalAux ▸ h'))
  have pNat_3 : ∀ a' L k', V.dim ≤ a' → a' ≤ L → L + dimA a' k' ≤ L₂ + dimA a₂ 3 → 𝒢.MidMask a' 2 L k' := by
    intro a' L k' h1 h2 h3
    exact ⟨h1, h2, le_rfl, fun H hH hs h0 => hExceptionalEq_2 ⟨H, hH,
      ⟨(boundedDegree_22 hs).1.trans ((sizeBound_2 h3).trans hn.size_le), (boundedDegree_22 hs).2.trans
        (Nat.pow_le_pow_right two_pos ((sizeBound_2 h3).trans hn.size_le))⟩, h0⟩⟩
  have hR0Aux : ∀ k', k' ≤ 4 → 𝒢.MidMask (g + 1) 2 (g + 1) k' := fun k' hk' =>
    pNat_3 _ _ _ (by omega) le_rfl (by have := dimBound_2 (g + 1) hk'; omega)
  have hR1 : 𝒢.MidMask (g + 1) 2 L₁ 3 := pNat_3 _ _ _ (by omega) (by omega) (by omega)
  have hR2Impl : 𝒢.MidMask a₂ 2 L₂ 3 :=
    pNat_3 _ _ _ (by omega) (by omega) (by omega)
  have htLeRk : ∀ f, AlgOfSize g 𝒜.τ f → Sized 2 (g + 1) 𝒢.T f := by
    rintro f ⟨H, hH, hb, h0⟩
    exact ⟨H, hH, totalDegreeEqDerivation hSizeEqLeSucc hb, h0⟩
  have hAddEq_153 : ∀ i j, 𝒢.CoeffEvalH 2 (g + 1) (𝒜.t i j) := fun i j => ⟨hIndependent i j, htLeRk _ (h𝒜.2 i j)⟩
  have hreg : ∀ f, AlgOfSize g 𝒜.τ f → 𝒢.CoeffEvalH 2 (g + 1) f := fun f hf =>
    hSR F (Fin s) 𝒢 (g + 1) 2 (g + 1) (𝒜.t 0) (hR0Aux 3 (by norm_num)) (hAddEq_153 0) 𝒜.generates f (htLeRk f hf)
  have aevalEqEvalEval := fun L => (injectiveAlgebraMap_25 F 𝒢 (g + 1) 2 L).2.2.2.1
  have hs1 : 𝒢.s ≤ g + 1 := show V.dim ≤ g + 1 by omega
  have hdivAux : ∀ x y : V.K, 𝒢.CoeffEvalH 2 (g + 1) x → 𝒢.CoeffEvalH 2 (g + 1) y → y ≠ 0 →
      𝒢.CoeffEvalH 2 (g + 2 + dimA (g + 1) 1) (x / y) ∧ z.val (x / y) = z.val x / z.val y ∧ z.val y ≠ 0 := by
    intro x y hx' hy hy0
    obtain ⟨hNeA, hyi⟩ := (injectiveAlgebraMap_25 F 𝒢 (g + 1) 2 (g + 1)).2.2.2.2.1 y (hR0Aux 0 (by norm_num)) hy
    have hx2 : 𝒢.CoeffEvalH 2 (g + 2) x := 𝒢.sizedAux_2 (by norm_num) le_rfl (by omega) hx'
    have hmul := polynomialEq_5 𝒢 (aevalEqEvalEval (g + 2)) (by omega) (by omega) (by omega) le_rfl hx2 hyi
    have e2 : (y * y⁻¹ : V.K) = 1 := mul_inv_cancel₀ hy0
    have hv1 : z.val y * z.val y⁻¹ = 1 :=
      calc z.val y * z.val y⁻¹ = z.val (y * y⁻¹) := (algMap2 z hy.1 hyi.1).symm
        _ = z.val 1 := by rw [e2]
        _ = 1 := valEqOne z
    refine ⟨by rw [div_eq_mul_inv]; exact hmul, ?_, hNeA hy0⟩
    calc z.val (x / y) = z.val (x * y⁻¹) := by rw [div_eq_mul_inv]
      _ = z.val x * z.val y⁻¹ := algMap2 z hx2.1 hyi.1
      _ = z.val x / z.val y := by rw [div_eq_mul_inv, inv_eq_of_mul_eq_one_right hv1]
  have hWithTopEq_3 : ∀ x y : V.K, 𝒢.CoeffEvalH 2 (g + 2 + dimA (g + 1) 1) x → 𝒢.CoeffEvalH 2 (g + 1) y →
      𝒢.CoeffEvalH 2 (g + 2 + dimA (g + 1) 1 + dimA (g + 1) 1) (x * y) ∧ z.val (x * y) = z.val x * z.val y := by
    intro x y hx' hy
    have hy2 : 𝒢.CoeffEvalH 2 (g + 2 + dimA (g + 1) 1) y := 𝒢.sizedAux_2 (by norm_num) le_rfl (by omega) hy
    exact ⟨polynomialEq_5 𝒢 (aevalEqEvalEval _) (by omega) (by omega) (by omega) le_rfl hx' hy2, algMap2 z hx'.1 hy.1⟩
  have honeA : ∀ i j, 𝒢.CoeffEvalH 2 L₁ (1 + 𝒜.t i j : V.K) := by
    intro i j
    have hS := Arithmetic.submoduleMatrix.NumberFieldSide.powLePowRightTotalDegreeNeg_2
    have h1 := (aevalEqEvalEval (g + 1)) (Fin 1) ![𝒜.t i j] (C 1 + X 0) hs1 (by omega) le_rfl
      (by rw [Fintype.card_fin]; exact Nat.one_le_two_pow) (fun l => by fin_cases l; exact hAddEq_153 i j)
      (sizeAux_10 (by norm_num) _ ((hS (Fin 1) 2 1 1 _ _ le_rfl).2.2.1
        (mvPolyAux_249 le_rfl 1 (by norm_num)) (mvPolyAux_245 (by norm_num) 0)))
    simp only [map_add, map_one, aeval_X] at h1
    exact 𝒢.sizedAux_2 (by norm_num) le_rfl (by omega) h1
  have hHstrictEq_2 := hstrictImpl k V q s 𝒜 evalEqPoly hderAux
  have hbc := hBC F 𝒢 (g + 1) (g + 1) (q + 1) s 𝒜.t (hR0Aux 1 (by norm_num)) (by omega)
    (fun i j => ⟨𝒜.ne_zero i j, hAddEq_153 i j⟩) hHstrictEq_2.1
  rw [hn.chartA] at hbc
  have hb1 : ∀ (w : PlaceA F) (N : ℕ+), 1 ≤ w.bound N := fun w N => ((hPL F).2.1 w N 1).1
  have hbest : ∀ (w : PlaceA F) j, w.norm (z.val (𝒜.t (c w) j)) ≤ w.bound N₁ := by
    intro w j
    obtain ⟨i, hi⟩ := hbc w
    have hi' : ∀ j, w.norm (P.valueAux (𝒜.t i j)) ≤ w.bound N₁ := by
      intro j
      rw [← hzvImpl]
      exact hi j
    rw [hzvImpl]
    exact (hc w).2 i (hP i) _ (hb1 w _) hi' j
  have hAlgIndependentEq_12 : AlgebraicIndependent ℚ fun l : Fin V.dim => σ l.succ / σ 0 :=
    hA.2.2.2.restrictScalars (algebraMap ℚ k).injective
  have coneAux_47 := independentAux_2 F 𝒢 (g + 1) (g + 1) (q + 1) s m 𝒜.t a σ (hR0Aux 3 (by norm_num)) (by omega) hA.1 (by omega)
    (fun i j => hAddEq_153 i j) (fun i => ⟨fNeZero ⟨P.pt, hP i⟩ (ha i).1, hreg _ (ha i).2⟩)
    (fun l => hreg _ (hσ l)) hA.2.1 hAlgIndependentEq_12
    (fun i O hO l => (hHstrictEq_2.2 i ⟨P.pt, hP i⟩).2 A m (a i) (σ l) (ha i).1 (hA.2.2.1 l) O hO) c N₁ hbest
  have hcen := hCe V.K V.dim g 𝒜.τ (by omega) 𝒜.independent
  have hfsImpl : ∀ i f, AlgOfSize g 𝒜.τ f → (rangeDerivation (⇑evalEqPoly) (𝒜.t i) f).Finite ∧
      (rangeDerivation (⇑evalEqPoly) (𝒜.t i) f).ncard ≤ (g + 2) ^ (2 * g + 3) ∧
      ∀ u ∈ rangeDerivation (⇑evalEqPoly) (𝒜.t i) f, 𝒢.CoeffEvalH 2 L₁ u := fun i f hf =>
    hL1Aux ▸ independentAux_5 F 𝒢 (g + 1) 2 (g + 1) s (𝒜.t i) f (hR0Aux 4 le_rfl) (by omega) (hAddEq_153 i) (hreg f hf)
  let fs : Fin (q + 1) → V.K → Finset V.K := fun i f =>
    if hf : (rangeDerivation (⇑evalEqPoly) (𝒜.t i) f).Finite then hf.toFinset else ∅
  let Φ : Finset V.K := Finset.univ.biUnion fun i =>
    (Finset.univ.image (𝒜.t i) ∪ Finset.univ.image fun j => 1 + 𝒜.t i j) ∪ hcen.1.toFinset.biUnion (fs i)
  have hByEq_538 : ∀ i f, AlgOfSize g 𝒜.τ f → ∀ u ∈ rangeDerivation (⇑evalEqPoly) (𝒜.t i) f, u ∈ Φ := by
    intro i f hf u hu
    refine Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, Finset.mem_union_right _
      (Finset.mem_biUnion.2 ⟨f, hcen.1.mem_toFinset.2 hf, ?_⟩)⟩
    simp only [fs, (hfsImpl i f hf).1, ↓reduceDIte, Set.Finite.mem_toFinset]
    exact hu
  have hInrIff_2 : ∀ i j, 𝒜.t i j ∈ Φ := fun i j => Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _,
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))⟩
  have hmem1Impl : ∀ i j, 1 + 𝒜.t i j ∈ Φ := fun i j => Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _,
    Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem (fun j => 1 + 𝒜.t i j) (Finset.mem_univ j)))⟩
  have hByEq_146 : ∀ u ∈ Φ, 𝒢.CoeffEvalH 2 L₁ u := by
    intro u hu
    obtain ⟨i, -, hu⟩ := Finset.mem_biUnion.1 hu
    rcases Finset.mem_union.1 hu with hu | hu
    · rcases Finset.mem_union.1 hu with hu | hu
      · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hu
        exact 𝒢.sizedAux_2 (by norm_num) le_rfl (by omega) (hAddEq_153 i j)
      · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hu
        exact honeA i j
    · obtain ⟨f, hf, hu⟩ := Finset.mem_biUnion.1 hu
      have hf' : AlgOfSize g 𝒜.τ f := hcen.1.mem_toFinset.1 hf
      simp only [fs, (hfsImpl i f hf').1, ↓reduceDIte, Set.Finite.mem_toFinset] at hu
      exact (hfsImpl i f hf').2.2 u hu
  have hCardEqBy_67 : Φ.card ≤ 2 ^ β₀ := by
    refine le_trans ?_ (hn.count q s hqs)
    refine Finset.card_biUnion_le.trans ?_
    have nonnegativeLeMax : ∀ i ∈ (Finset.univ : Finset (Fin (q + 1))),
        ((Finset.univ.image (𝒜.t i) ∪ Finset.univ.image fun j => 1 + 𝒜.t i j) ∪
          hcen.1.toFinset.biUnion (fs i)).card ≤ s + s + size (dimA g 2) * (g + 2) ^ (2 * g + 3) := by
      intro i _
      refine (Finset.card_union_le _ _).trans
        (add_le_add ((Finset.card_union_le _ _).trans (add_le_add ?_ ?_)) ?_)
      · exact Finset.card_image_le.trans (by simp)
      · exact Finset.card_image_le.trans (by simp)
      · refine Finset.card_biUnion_le.trans ?_
        refine (Finset.sum_le_card_nsmul _ _ ((g + 2) ^ (2 * g + 3)) fun f hf => ?_).trans ?_
        · have hf' : AlgOfSize g 𝒜.τ f := hcen.1.mem_toFinset.1 hf
          simp only [fs, (hfsImpl i f hf').1, ↓reduceDIte]
          rw [← Set.ncard_eq_toFinset_card _ (hfsImpl i f hf').1]
          exact (hfsImpl i f hf').2.1
        · rw [smul_eq_mul, ← Set.ncard_eq_toFinset_card _ hcen.1]
          exact Nat.mul_le_mul_right _ hcen.2
    refine (Finset.sum_le_card_nsmul _ _ _ nonnegativeLeMax).trans ?_
    rw [Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  rcases err15 F 𝒢 g (g + 1) L₁ β₀ Φ (show V.dim ≤ g by omega) hR1
      (by rw [hL1Aux]; exact hn.frame) hCardEqBy_67 hByEq_146 with hex | hgf
  · exact absurd hex hExceptionalEq_3
  rw [← hzvImpl]
  have hConstEqZero : φ ≠ 0 := by
    rintro rfl
    exact hK.1 (zero_smul _ _)
  have hValueNonneg_22 : ∀ i, κ i ≠ 0 := fun i => fNeZero ⟨P.pt, hP i⟩ (hκ i).1
  have listHeightLog : ∀ w : T, h w ≠ 0 := fun w => fNeZero ⟨P.pt, hP _⟩ (hD w).2.1
  have hvne : ∀ f : V.K, AlgOfSize g 𝒜.τ f → f ≠ 0 → z.val f ≠ 0 := fun f hf rEqZero =>
    ((injectiveAlgebraMap_25 F 𝒢 (g + 1) 2 (g + 1)).2.2.2.2.1 f (hR0Aux 0 (by norm_num)) (hreg f hf)).1 rEqZero
  obtain ⟨hfin, hSupportEq⟩ := logElimEqPlace hPL (fun i => z.val (κ i)) (fun i => hvne _ (hκ i).2 (hValueNonneg_22 i))
    (z.val φ) (hvne _ hφ hConstEqZero) c T (fun w => z.val (h w)) (fun w => hvne _ (hD w).2.2 (listHeightLog w))
  have hfam := fun (n' : ℕ) (hn' : n' ≤ (g + 2) ^ (2 * g + 3)) =>
    hn.family s V.dim n' (show s ≤ g by omega) (show V.dim ≤ g by omega) hn'
  have key := hgf (N₁ ^ (𝒢.s + 1) * logA N₁ (size (L₂ + dimA a₂ 5)))
    (logElim (fun i => z.val (κ i)) (z.val φ) c T fun w => z.val (h w))
    hfin (fun w => by
      obtain ⟨hq, hqv, -⟩ := hdivAux (κ (c w)) φ (hreg _ (hκ _).2) (hreg _ hφ) hConstEqZero
      by_cases hw : w ∈ T
      · obtain ⟨hb, hbv⟩ := hWithTopEq_3 _ (h ⟨w, hw⟩) hq (hreg _ (hD ⟨w, hw⟩).2.2)
        have hfr := ((hHstrictEq_2.2 (c w) ⟨P.pt, hP _⟩).1 K φ (κ (c w)) hK (hκ _).1).2 (D ⟨w, hw⟩) (h ⟨w, hw⟩)
          (hD ⟨w, hw⟩).1 (hD ⟨w, hw⟩).2.1
        have hF := hfsImpl (c w) (h ⟨w, hw⟩) (hD ⟨w, hw⟩).2.2
        have hfaAux := (independentAux_4 F 𝒢 a₂ L₂ s (𝒜.t (c w)) (κ (c w) / φ * h ⟨w, hw⟩ : V.K) w
          N₁ hR2Impl (fun j => 𝒢.sizedAux_2 (by norm_num) le_rfl (by omega) (hAddEq_153 _ j))
          (𝒢.sizedAux_2 (by norm_num) le_rfl (by omega) hb) (hbest w)).1 _ hF.1 (hfam _ hF.2.1).1
          (fun u hu => 𝒢.sizedAux_2 (by norm_num) le_rfl (by omega) (hF.2.2 u hu)) hfr
        have htermA : logElim (fun i => z.val (κ i)) (z.val φ) c T (fun w => z.val (h w)) w =
            -Real.log (w.norm (z.val (κ (c w) / φ * h ⟨w, hw⟩))) - w.logNorm := by
          simp only [logElim, hw, ↓reduceDIte, ↓reduceIte, hbv, hqv]
        rw [htermA]
        exact arithmeticErrCond (fun u hu => hByEq_538 _ _ (hD ⟨w, hw⟩).2.2 u hu) hfaAux
      · have hfaAux := (independentAux_4 F 𝒢 a₂ L₂ s (𝒜.t (c w)) (κ (c w) / φ : V.K) w
          N₁ hR2Impl (fun j => 𝒢.sizedAux_2 (by norm_num) le_rfl (by omega) (hAddEq_153 _ j))
          (𝒢.sizedAux_2 (by norm_num) le_rfl (by omega) hq) (hbest w)).2 (hfam 0 (Nat.zero_le _)).2
          ((hHstrictEq_2.2 (c w) ⟨P.pt, hP _⟩).1 K φ (κ (c w)) hK (hκ _).1).1
        have htermA : logElim (fun i => z.val (κ i)) (z.val φ) c T (fun w => z.val (h w)) w =
            -Real.log (w.norm (z.val (κ (c w) / φ))) := by
          simp only [logElim, hw, ↓reduceDIte, ↓reduceIte, hqv, mul_one, sub_zero]
        rw [htermA]
        refine arithmeticErrCond (fun u hu => ?_) hfaAux
        rcases hu with ⟨j, rfl⟩ | ⟨j, rfl⟩
        · exact hInrIff_2 _ j
        · exact hmem1Impl _ j)
  have hH0 : 0 ≤ ∑ i, logHeight₁ (z.val (𝒢.T i)) := Finset.sum_nonneg fun i _ => zero_le_logHeight₁ _
  have hC := hn.logBd7 𝒢.s (show V.dim ≤ g by omega)
  have hS := sizePos (g + 1 + dimA (g + 1) 3)
  have hSB := hn.slope
  generalize size (g + 1 + dimA (g + 1) 3) = S at coneAux_47 hS hSB
  generalize logA N₁ (size (g + 1 + dimA (g + 1) 5)) = N₃ at coneAux_47 hC
  generalize N₁ ^ (𝒢.s + 1) * logA N₁ (size (L₂ + dimA a₂ 5)) = N₂ at key hC
  have hcomapA : 0 ≤ 1 + 2 * Real.log ((N₃ : ℕ) : ℝ) := by positivity
  rw [Nat.cast_mul]
  exact sqrtBound_3 hSupportEq key coneAux_47 hH0 (by exact_mod_cast hS) (by exact_mod_cast hSB) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    hC hcomapA
end Arithmetic.V.SharpForm.ErrCond_2
end
end

/- P.M05988 -/
section
noncomputable section
namespace Arithmetic.V.SharpForm
open Polynomial
open Arithmetic.V.EffectiveLogDerivatives (SubmonoidEtaleCoordinatesIsOpenData)
/-- 证明左端属于 Algebra.adjoin A {x}。 -/ private theorem mvPolyMemAdjoin_2 {A E L : Type*} [CommRing A] [IsDomain A]
    [IsIntegrallyClosed A] [Field E] [Field L] [Algebra A E] [IsFractionRing A E] [Algebra E L]
    [Algebra A L] [IsScalarTower A E L] [FiniteDimensional E L] [Algebra.IsSeparable E L] {x : L}
    (hx : Algebra.adjoin E {x} = ⊤) (hAx : IsIntegral A x) {y : L} (hy : IsIntegral A y) :
    aeval x (derivative (minpoly A x)) * y ∈ Algebra.adjoin A {x} := by
  have hminAux : aeval x (derivative (minpoly E x)) = aeval x (derivative (minpoly A x)) := by
    rw [minpoly.isIntegrallyClosed_eq_field_fractions' E hAx, derivative_map, aeval_map_algebraMap]
  rw [← hminAux]
  have key := traceForm_dualSubmodule_adjoin A E hx hAx
  have hmem : y ∈ (Algebra.traceForm E L).dualSubmodule
      (Subalgebra.toSubmodule (Algebra.adjoin A {x})) := by
    rw [LinearMap.BilinForm.mem_dualSubmodule]
    intro a ha
    rw [Submodule.mem_one]
    have hai : IsIntegral A a := adjoin_le_integralClosure hAx ha
    have := Algebra.isIntegral_trace (R := A) (L := E) (hy.mul hai)
    obtain ⟨r, hr⟩ := IsIntegrallyClosed.isIntegral_iff.mp this
    exact ⟨r, by simpa [Algebra.traceForm_apply] using hr⟩
  rw [key] at hmem
  obtain ⟨a, ha, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hmem
  have hu : aeval x (derivative (minpoly E x)) ≠ 0 :=
    (Algebra.IsSeparable.isSeparable E x).aeval_derivative_ne_zero (minpoly.aeval E x)
  simpa [smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hu] using ha
open scoped IntermediateField.algebraAdjoinAdjoin in
/-- 证明 y ∈ Algebra.adjoin ℚ (Set.range T)。 -/ private theorem yMemAdjoin_2 {K : Type} [Field K] [CharZero K] {s : ℕ}
    {T : Fin s → K} (hT : AlgebraicIndependent ℚ T) {y : K}
    (hy : y ∈ IntermediateField.adjoin ℚ (Set.range T))
    (hint : IsIntegral (Algebra.adjoin ℚ (Set.range T)) y) :
    y ∈ Algebra.adjoin ℚ (Set.range T) := by
  classical
  let R := Algebra.adjoin ℚ (Set.range T)
  have hUniqueFactorMonoidEq_2 : UniqueFactorizationMonoid R :=
    hT.aevalEquiv.toMulEquiv.uniqueFactorizationMonoid inferInstance
  have : IsIntegrallyClosed R := inferInstance
  let E₀ := IntermediateField.adjoin ℚ (Set.range T)
  let f : E₀ →ₐ[R] K := IsScalarTower.toAlgHom R E₀ K
  have hint' : IsIntegral R (⟨y, hy⟩ : E₀) :=
    (isIntegral_algHom_iff f (FaithfulSMul.algebraMap_injective E₀ K)).mp hint
  obtain ⟨r, hr⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint'
  have : (r : K) = y := congrArg Subtype.val hr
  exact this ▸ r.2
/-- 证明 y ∈ z.A。 -/ private theorem yMembership_37 {K F : Type} [Field K] [CharZero K] [Field F]
    (z : PtA K F) (hz : SubmonoidEtaleCoordinatesIsOpenData z) (R : Subalgebra ℚ K) [Algebra.IsAlgebraic R K]
    (E : IntermediateField ℚ K) (hRE : R ≤ E.toSubalgebra)
    (hE : ∀ y ∈ E, IsIntegral R y → y ∈ z.A) {x : K} (hx : x ∈ z.A) {M : R[X]} (hM : M.Monic)
    (hAevalEqZero : aeval x M = 0) (hM' : z.val (aeval x (derivative M)) ≠ 0) :
    ∀ y ∈ (IntermediateField.adjoin E {x}).restrictScalars ℚ, IsIntegral R y → y ∈ z.A := by
  intro y hy hIsIntegralEq_2
  let : Algebra R E := RingHom.toAlgebra
    { toFun := fun r ↦ ⟨(r : K), hRE r.2⟩
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  have : IsScalarTower R E K := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : Algebra.IsAlgebraic R E := ⟨fun e ↦ (isAlgebraic_algHom_iff
    (IsScalarTower.toAlgHom R E K) (algebraMap E K).injective).mp
      (Algebra.IsAlgebraic.isAlgebraic _)⟩
  set A := integralClosure R E
  have : IsFractionRing A E := integralClosure.isFractionRing_of_algebraic fun r hr ↦ by
    apply Subtype.ext
    have : ((algebraMap R E r : E) : K) = 0 := by rw [hr]; rfl
    exact this
  have : IsIntegrallyClosed A := (isIntegrallyClosed_iff E).mpr fun {w} hw ↦
    ⟨⟨w, isIntegral_trans w hw⟩, rfl⟩
  have hxR : IsIntegral R x := ⟨M, hM, hAevalEqZero⟩
  have hxE : IsIntegral E x := hxR.tower_top
  set L := IntermediateField.adjoin E {x}
  have : FiniteDimensional E L := IntermediateField.adjoin.finiteDimensional hxE
  have : Algebra.IsSeparable E L := Algebra.IsSeparable.of_integral E L
  set g := IntermediateField.AdjoinSimple.gen E x
  have hgen : Algebra.adjoin E {g} = ⊤ :=
    (IntermediateField.adjoin.powerBasis hxE).adjoin_gen_eq_top
  have hcoe : ((RingHom.comp (algebraMap L K) (algebraMap A L)).comp (algebraMap R A)) =
      algebraMap R K := by ext; rfl
  have hRingHomEq_22 : (RingHom.comp (algebraMap L K) (algebraMap A L)) =
      (algebraMap E K).comp (algebraMap A E) := by ext; rfl
  have hint : ∀ w : L, ∀ q : R[X], q.Monic → aeval (w : K) q = 0 → IsIntegral A w := by
    intro w q hq hqw
    refine ⟨q.map (algebraMap R A), hq.map _, ?_⟩
    apply (algebraMap L K).injective
    rw [map_zero, Polynomial.hom_eval₂, Polynomial.eval₂_map, hcoe]
    simpa [aeval_def] using hqw
  have hyL : y ∈ L := hy
  have hFactorialBound : IsIntegral A g := hint g M hM hAevalEqZero
  obtain ⟨q, hq, hqyImpl⟩ := hIsIntegralEq_2
  have hAy : IsIntegral A (⟨y, hyL⟩ : L) := hint _ q hq hqyImpl
  have key := mvPolyMemAdjoin_2 hgen hFactorialBound hAy
  have hadj : ∀ w ∈ Algebra.adjoin A {g}, (w : K) ∈ z.A := by
    intro w hw
    induction hw using Algebra.adjoin_induction with
    | mem w hw =>
      rw [Set.mem_singleton_iff.mp hw]
      exact hx
    | algebraMap a =>
      have ha : IsIntegral R ((a : E) : K) :=
        a.2.map (IsScalarTower.toAlgHom R E K)
      exact hE _ (a : E).2 ha
    | add w₁ w₂ _ _ h₁ h₂ => exact z.A.add_mem h₁ h₂
    | mul w₁ w₂ _ _ h₁ h₂ => exact z.A.mul_mem h₁ h₂
  set u := aeval g (derivative (minpoly A g))
  have hu : (u : K) ∈ z.A := hadj _ (Polynomial.aeval_mem_adjoin_singleton A g)
  have hCoeffEqMulPos : aeval g (M.map (algebraMap R A)) = 0 := by
    apply (algebraMap L K).injective
    rw [map_zero, aeval_def, Polynomial.hom_eval₂, Polynomial.eval₂_map, hcoe]
    exact hAevalEqZero
  have : Module.IsTorsionFree A L := by
    rw [Module.isTorsionFree_iff_algebraMap_injective]
    intro a b hab
    exact Subtype.ext (Subtype.ext (congrArg (fun w : L ↦ (w : K)) hab))
  obtain ⟨h, hh⟩ := minpoly.isIntegrallyClosed_dvd hFactorialBound hCoeffEqMulPos
  have hderAux : aeval g (derivative (M.map (algebraMap R A))) = u * aeval g h := by
    have h1 : eval₂ (algebraMap A L) g (minpoly A g) = 0 := minpoly.aeval A g
    rw [hh, derivative_mul, aeval_def, eval₂_add, eval₂_mul, eval₂_mul, h1, zero_mul, add_zero]
    rfl
  have hAevalEq_135 : ((aeval g (derivative (M.map (algebraMap R A))) : L) : K) =
      aeval x (derivative M) := by
    rw [derivative_map, aeval_def]
    change algebraMap L K (eval₂ _ g _) = _
    rw [Polynomial.hom_eval₂, Polynomial.eval₂_map, hcoe]
    rfl
  have hh' : ((aeval g h : L) : K) ∈ z.A := hadj _ (Polynomial.aeval_mem_adjoin_singleton A g)
  have hvalAux : z.val (u : K) ≠ 0 := by
    intro h0
    apply hM'
    rw [← hAevalEq_135, hderAux, IntermediateField.coe_mul, algMap2 z hu hh', h0, zero_mul]
  have hyA : ((u * ⟨y, hyL⟩ : L) : K) ∈ z.A := hadj _ key
  rw [IntermediateField.coe_mul] at hyA
  have hu0 : (u : K) ≠ 0 := by
    intro h0
    rw [h0, valEqZero2] at hvalAux
    exact hvalAux rfl
  have := z.A.mul_mem (hz _ hu hvalAux) hyA
  rwa [← mul_assoc, inv_mul_cancel₀ hu0, one_mul] at this
/-- 证明所列各项结构映射条件。 -/ private theorem aevalEqAlgebraMap_58 {R K : Type*} [CommRing R] [Field K] [CharZero K]
    [Algebra R K] {p : R[X]} (hp : 1 ≤ p.natDegree) (t : K) :
    aeval (algebraMap R K p.leadingCoeff * t) p.integralNormalization =
        algebraMap R K p.leadingCoeff ^ (p.natDegree - 1) * aeval t p ∧
      algebraMap R K p.leadingCoeff *
          aeval (algebraMap R K p.leadingCoeff * t) (derivative p.integralNormalization) =
        algebraMap R K p.leadingCoeff ^ (p.natDegree - 1) * aeval t (derivative p) := by
  set c := algebraMap R K p.leadingCoeff
  have key : ∀ y : K,
      aeval (c * y) p.integralNormalization = c ^ (p.natDegree - 1) * aeval y p := by
    intro y
    rw [aeval_def, aeval_def]
    exact integralNormalization_eval₂_leadingCoeff_mul hp (algebraMap R K) y
  refine ⟨key t, ?_⟩
  have aevalEqEvalEval : (p.integralNormalization.map (algebraMap R K)).comp (C c * X) =
      C (c ^ (p.natDegree - 1)) * p.map (algebraMap R K) := by
    apply Polynomial.funext
    intro y
    simp only [eval_comp, eval_mul, eval_C, eval_X, eval_map]
    rw [← aeval_def, ← aeval_def]
    exact key y
  have hd := congrArg (fun q ↦ eval t (derivative q)) aevalEqEvalEval
  simp only [derivative_comp, derivative_mul, derivative_C, derivative_X, zero_mul, zero_add,
    mul_one, eval_mul, eval_C, eval_comp, eval_X, derivative_map, eval_map] at hd
  rw [aeval_def, aeval_def]
  exact hd
/-- 用多项式取值定义 aevalEq_20。 -/ private def aevalEq_20 {K : Type} [Field K] [CharZero K] {s : ℕ} (T : Fin s → K)
    (P : MvPolynomial (Option (Fin s)) ℤ) : (Algebra.adjoin ℚ (Set.range T))[X] :=
  (MvPolynomial.optionEquivLeft ℤ (Fin s) P).map
    (MvPolynomial.aeval fun i ↦ (⟨T i, Algebra.subset_adjoin ⟨i, rfl⟩⟩ :
      Algebra.adjoin ℚ (Set.range T))).toRingHom
/-- 给出 aeval g (aevalEq_20 T P) 的等价表达式。 -/ private theorem aevalEqMvPoly_3 {K : Type} [Field K] [CharZero K] {s : ℕ} (T : Fin s → K)
    (P : MvPolynomial (Option (Fin s)) ℤ) (g : K) :
    aeval g (aevalEq_20 T P) = MvPolynomial.aeval (fun o : Option (Fin s) ↦ o.elim g T) P := by
  induction P using MvPolynomial.induction_on with
  | C n => simp [aevalEq_20]
  | add p q hp hq =>
    simp only [aevalEq_20, map_add, Polynomial.map_add] at hp hq ⊢
    rw [hp, hq]
  | mul_X p o hp =>
    simp only [aevalEq_20, map_mul, Polynomial.map_mul] at hp ⊢
    rw [hp]
    cases o with
    | none => simp
    | some i => simp
/-- 给出 derivative (aevalEq_20 T P) 的等价表达式。 -/ private theorem derivativeEqAevalEq {K : Type} [Field K] [CharZero K] {s : ℕ} (T : Fin s → K)
    (P : MvPolynomial (Option (Fin s)) ℤ) :
    derivative (aevalEq_20 T P) = aevalEq_20 T (MvPolynomial.pderiv none P) := by
  simp only [aevalEq_20, Polynomial.derivative_map]
  congr 1
  induction P using MvPolynomial.induction_on with
  | C n => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p o hp =>
    rw [map_mul, Polynomial.derivative_mul, hp, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
      map_add, map_mul, map_mul]
    cases o with
    | none => simp; ring
    | some i => simp; ring
/-- 证明所列各项多项式取值条件。 -/ private theorem aevalEqEqMvPoly_7 {K : Type} [Field K] [CharZero K] {s : ℕ} {T : Fin s → K}
    (hT : AlgebraicIndependent ℚ T) (P : MvPolynomial (Option (Fin s)) ℤ) :
    (aevalEq_20 T P).natDegree = (MvPolynomial.optionEquivLeft ℤ (Fin s) P).natDegree ∧
      ((aevalEq_20 T P).leadingCoeff : K) =
        MvPolynomial.aeval T (MvPolynomial.optionEquivLeft ℤ (Fin s) P).leadingCoeff := by
  set ψ := (MvPolynomial.aeval (R := ℤ) fun i ↦ (⟨T i, Algebra.subset_adjoin ⟨i, rfl⟩⟩ :
      Algebra.adjoin ℚ (Set.range T))).toRingHom with hψ
  have hcoe : ∀ q : MvPolynomial (Fin s) ℤ, ((ψ q : Algebra.adjoin ℚ (Set.range T)) : K) =
      MvPolynomial.aeval T q := by
    intro q
    rw [hψ, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    exact MvPolynomial.comp_aeval_apply _ ((Algebra.adjoin ℚ (Set.range T)).val.restrictScalars ℤ) q
  have hZImpl : AlgebraicIndependent ℤ T := hT.restrictScalars (Int.cast_injective (α := ℚ))
  have hinj : Function.Injective ψ := by
    intro p q hpq
    apply hZImpl
    rw [← hcoe, ← hcoe, hpq]
  refine ⟨Polynomial.natDegree_map_eq_of_injective hinj _, ?_⟩
  simp only [aevalEq_20]
  rw [← hψ, Polynomial.leadingCoeff_map_of_injective hinj, hcoe]
/-- 证明多项式的次数及系数界。 -/ private theorem submodMatrixMvPoly {X b : ℕ} {σ : Type} {P : MvPolynomial (Option σ) ℤ}
    (hP : submoduleMatrix.NumberFieldSide.MatDer X b P) (k : ℕ) :
    submoduleMatrix.NumberFieldSide.MatDer X b ((MvPolynomial.optionEquivLeft ℤ σ P).coeff k) := by
  classical
  refine ⟨(MvPolynomial.totalDegree_coeff_optionEquivLeft_le (R := ℤ) (S₁ := σ) P k).trans hP.1,
    le_trans ?_ hP.2⟩
  unfold submoduleMatrix.NumberFieldSide.supportCoeff
  set Q := (MvPolynomial.optionEquivLeft ℤ σ P).coeff k with hQ
  have hinj : Set.InjOn (fun d : σ →₀ ℕ ↦ d.optionElim k) ↑Q.support := by
    intro d₁ _ d₂ _ h
    ext i
    simpa using congrArg (fun e ↦ e (some i)) h
  calc ∑ d ∈ Q.support, (Q.coeff d).natAbs
      = ∑ d ∈ Q.support, (P.coeff (d.optionElim k)).natAbs := by
        refine Finset.sum_congr rfl fun d _ ↦ ?_
        rw [hQ, MvPolynomial.optionEquivLeft_coeff_coeff]
    _ = ∑ e ∈ Q.support.image (fun d ↦ d.optionElim k), (P.coeff e).natAbs :=
        (Finset.sum_image (f := fun e ↦ (P.coeff e).natAbs) hinj).symm
    _ ≤ ∑ e ∈ P.support, (P.coeff e).natAbs := by
        refine Finset.sum_le_sum_of_subset ?_
        intro e he
        obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp he
        exact (MvPolynomial.mem_support_coeff_optionEquivLeft (R := ℤ)).mp hd
/-- 证明 r ∈ 𝒢.z.A。 -/ private theorem rMembership_20 {F : Type} [Field F] [CharZero F] (𝒢 : Germ F) :
    ∀ r ∈ Algebra.adjoin ℚ (Set.range 𝒢.T), r ∈ 𝒢.z.A := by
  intro r hr
  induction hr using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact 𝒢.mem i
  | algebraMap q =>
    have hnum : ((q.num : ℤ) : 𝒢.K) ∈ 𝒢.z.A := intCast_mem _ _
    have hden : ((q.den : ℕ) : 𝒢.K) ∈ 𝒢.z.A := natCast_mem _ _
    have hvAux : 𝒢.z.val ((q.den : ℕ) : 𝒢.K) ≠ 0 := by
      rw [padicValNatEq]
      exact_mod_cast q.den_nz
    have hinv := 𝒢.isLocal _ hden hvAux
    rw [show algebraMap ℚ 𝒢.K q = ((q.num : ℤ) : 𝒢.K) * ((q.den : ℕ) : 𝒢.K)⁻¹ by
      rw [eq_ratCast, Rat.cast_def, div_eq_mul_inv]]
    exact Subring.mul_mem _ hnum hinv
  | add x y _ _ hx hy => exact Subring.add_mem _ hx hy
  | mul x y _ _ hx hy => exact Subring.mul_mem _ hx hy
/-- 证明 aeval g p ∈ 𝒢.z.A。 -/ private theorem evalAdj {F : Type} [Field F] [CharZero F] (𝒢 : Germ F) {g : 𝒢.K}
    (hg : g ∈ 𝒢.z.A) (p : (Algebra.adjoin ℚ (Set.range 𝒢.T))[X]) : aeval g p ∈ 𝒢.z.A := by
  rw [aeval_eq_sum_range]
  refine Subring.sum_mem _ fun i _ ↦ ?_
  rw [Algebra.smul_def]
  exact Subring.mul_mem _ (rMembership_20 𝒢 _ (p.coeff i).2) (Subring.pow_mem _ hg _)
/-- 选取 p 使 1 ≤ p.natDegree。 -/ private theorem valuationEqOne_21 {F : Type} [Field F] [CharZero F] (𝒢 : Germ F) (updateAux_19 : CharZeroGermCond)
    (integralNormalizationAux : InrInlCarrier) {a X L : ℕ} (hr : 𝒢.MidMask a X L 3) {g : 𝒢.K} (hg : 𝒢.CoeffEvalH X L g) :
    ∃ p : (Algebra.adjoin ℚ (Set.range 𝒢.T))[X], 1 ≤ p.natDegree ∧
      𝒢.z.val (p.leadingCoeff : 𝒢.K) ≠ 0 ∧ aeval g p = 0 ∧
        𝒢.z.val (aeval g (derivative p)) ≠ 0 := by
  have hX : 2 ≤ X := hr.2.2.1
  have hframesAux := updateAux_19 F 𝒢 a X L
  have hT : ∀ b, 𝒢.CoeffEvalH X L (𝒢.T b) := ((hframesAux.2.1 hX).2)
  have hd : ∀ d : Derivation ℚ 𝒢.K 𝒢.K, (∀ b, d (𝒢.T b) = 0) → d g = 0 := by
    intro d hdT
    rw [hframesAux.2.2.1 d]
    simp [hdT]
  obtain ⟨P, hPs, hP0, hP'⟩ := (integralNormalizationAux F 𝒢 (Fin 𝒢.s) 𝒢.T).2 a X L g (𝒢.sizeDim (by norm_num) hr)
    𝒢.basis.1 hT hg hd
  have hmem : ∀ o : Option (Fin 𝒢.s), o.elim g 𝒢.T ∈ 𝒢.z.A := by
    intro o
    cases o with
    | none => exact hg.1
    | some i => exact 𝒢.mem i
  set p := aevalEq_20 𝒢.T P with hp
  have hderAux : 𝒢.z.val (aeval g (derivative p)) ≠ 0 := by
    rw [hp, derivativeEqAevalEq, aevalEqMvPoly_3, (mvPolyEq_3 𝒢.z _ hmem _).2]
    exact hP'
  have hdegAux : 1 ≤ p.natDegree := by
    by_contra h
    have h0 : derivative p = 0 := derivative_of_natDegree_zero (by omega)
    rw [h0, map_zero, valEqZero2] at hderAux
    exact hderAux rfl
  have hQ : MvPolynomial.optionEquivLeft ℤ (Fin 𝒢.s) P ≠ 0 := by
    intro h
    have : p = 0 := by rw [hp, aevalEq_20, h, Polynomial.map_zero]
    rw [this, natDegree_zero] at hdegAux
    omega
  refine ⟨p, hdegAux, ?_, by rw [hp, aevalEqMvPoly_3]; exact hP0, hderAux⟩
  rw [(aevalEqEqMvPoly_7 𝒢.basis.1 P).2, (mvPolyEq_3 𝒢.z _ 𝒢.mem _).2]
  refine hr.2.2.2 _ (leadingCoeff_ne_zero.mpr hQ) ?_
  exact sizeAux_2 (by omega) le_rfl (sizeBound_2 (by
      have := dimBound_2 a (show 2 ≤ 3 by norm_num); omega))
    (submodMatrixMvPoly hPs _)
/-- 选取满足所列不等条件的 p。 -/ private theorem sEq_4 {F : Type} [Field F] (𝒢 : Germ F) {a X L : ℕ}
    (hr : 𝒢.MidMask a X L 3) {f : 𝒢.K} (hf : Sized X L 𝒢.T f) :
    ∃ p : (Algebra.adjoin ℚ (Set.range 𝒢.T))[X], 𝒢.z.val (p.leadingCoeff : 𝒢.K) ≠ 0 ∧
      aeval f p = 0 := by
  obtain ⟨P, hP, hPs, hP0⟩ := hf
  have hX : 2 ≤ X := hr.2.2.1
  have hQ : MvPolynomial.optionEquivLeft ℤ (Fin 𝒢.s) P ≠ 0 := by
    intro h
    exact hP ((MvPolynomial.optionEquivLeft ℤ (Fin 𝒢.s)).injective (h.trans (map_zero _).symm))
  refine ⟨aevalEq_20 𝒢.T P, ?_, by rw [aevalEqMvPoly_3]; exact hP0⟩
  rw [(aevalEqEqMvPoly_7 𝒢.basis.1 P).2, (mvPolyEq_3 𝒢.z _ 𝒢.mem _).2]
  refine hr.2.2.2 _ (leadingCoeff_ne_zero.mpr hQ) ?_
  exact sizeAux_2 (by omega) le_rfl (sizeBound_2 (by omega)) (submodMatrixMvPoly hPs _)
/-- 证明给定的并集界。 -/ private theorem intermediateFieldBound_15 {K : Type} [Field K] [CharZero K] {R : Subalgebra ℚ K}
    {E : IntermediateField ℚ K} (hRE : R ≤ E.toSubalgebra) {c : R} (hc : (c : K) ≠ 0) (w : K)
    {S : Set K} (hS : S ⊆ E) :
    IntermediateField.adjoin ℚ (S ∪ {w}) ≤
      (IntermediateField.adjoin E {(c : K) * w}).restrictScalars ℚ := by
  rw [IntermediateField.adjoin_le_iff]
  have hsub : ∀ v ∈ E, v ∈ (IntermediateField.adjoin E {(c : K) * w}).restrictScalars ℚ :=
    fun v hvAux ↦ (IntermediateField.adjoin E {(c : K) * w}).algebraMap_mem ⟨v, hvAux⟩
  rintro v (hvAux | hvAux)
  · exact hsub v (hS hvAux)
  · rw [Set.mem_singleton_iff] at hvAux
    subst hvAux
    have hcmImpl := hsub _ (hRE c.2)
    have hxm : (c : K) * v ∈ (IntermediateField.adjoin E {(c : K) * v}).restrictScalars ℚ :=
      (IntermediateField.mem_restrictScalars _).mpr (IntermediateField.mem_adjoin_simple_self _ _)
    have heq : v = ((c : K) * v) / (c : K) := by field_simp
    have hdivAux := div_mem hxm hcmImpl
    rw [← heq] at hdivAux
    exact hdivAux
/-- 证明 y ∈ z.A。 -/ private theorem yMembership_23 {K F ι : Type} [Field K] [CharZero K] [Field F]
    [Finite ι] (z : PtA K F) (hz : SubmonoidEtaleCoordinatesIsOpenData z) (R : Subalgebra ℚ K) [Algebra.IsAlgebraic R K]
    (E₀ : IntermediateField ℚ K) (hRE : R ≤ E₀.toSubalgebra)
    (h₀ : ∀ y ∈ E₀, IsIntegral R y → y ∈ z.A) (t : ι → K)
    (htop : IntermediateField.adjoin ℚ (Set.range t) = ⊤) (c : ι → R) (hc : ∀ l, (c l : K) ≠ 0)
    (hx : ∀ l, (c l : K) * t l ∈ z.A) (M : ι → R[X]) (hM : ∀ l, (M l).Monic)
    (hAevalEqZero : ∀ l, aeval ((c l : K) * t l) (M l) = 0)
    (hM' : ∀ l, z.val (aeval ((c l : K) * t l) (derivative (M l))) ≠ 0) :
    ∀ y : K, IsIntegral R y → y ∈ z.A := by
  classical
  have := Fintype.ofFinite ι
  have dist12 : ∀ S : Set K, E₀ ≤ IntermediateField.adjoin ℚ ((E₀ : Set K) ∪ S) :=
    fun S y hy ↦ IntermediateField.subset_adjoin ℚ _ (Or.inl hy)
  have key : ∀ S : Finset ι, ∀ y ∈ IntermediateField.adjoin ℚ ((E₀ : Set K) ∪ t '' S),
      IsIntegral R y → y ∈ z.A := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro y hy hint
      refine h₀ y ?_ hint
      have hle : IntermediateField.adjoin ℚ ((E₀ : Set K) ∪ t '' (∅ : Finset ι)) ≤ E₀ := by
        rw [IntermediateField.adjoin_le_iff]
        simp
      exact hle hy
    | insert l S hl ih =>
      intro y hy hint
      have hRS : R ≤ (IntermediateField.adjoin ℚ ((E₀ : Set K) ∪ t '' S)).toSubalgebra :=
        hRE.trans (dist12 _)
      refine yMembership_37 z hz R _ hRS ih (hx l) (hM l) (hAevalEqZero l) (hM' l) y ?_ hint
      have hsetAux : (E₀ : Set K) ∪ t '' ↑(insert l S) = ((E₀ : Set K) ∪ t '' S) ∪ {t l} := by
        rw [Finset.coe_insert, Set.image_insert_eq]
        ext v
        simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
        tauto
      rw [hsetAux] at hy
      exact intermediateFieldBound_15 hRS (hc l) (t l)
        (IntermediateField.subset_adjoin ℚ _) hy
  intro y hint
  refine key Finset.univ y ?_ hint
  have hle : IntermediateField.adjoin ℚ (Set.range t) ≤
      IntermediateField.adjoin ℚ ((E₀ : Set K) ∪ t '' (Finset.univ : Finset ι)) := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨j, rfl⟩
    exact IntermediateField.subset_adjoin ℚ _ (Or.inr ⟨j, by simp, rfl⟩)
  rw [htop] at hle
  exact hle trivial
/-- 证明条件 LangCondCond_3。 -/ theorem adjoinRange_3 : LangCondCond_3 := by
  intro updateAux_19 integralNormalizationAux F ι _ _ _ 𝒢 a X L t hr ht htop f hf
  refine ⟨?_, hf⟩
  set R := Algebra.adjoin ℚ (Set.range 𝒢.T) with hSmEqMaxSm
  have : Algebra.IsAlgebraic R 𝒢.K := 𝒢.basis.isAlgebraic
  have hDetDistinct : 𝒢.z.val (0 : 𝒢.K) = 0 := valEqZero2 𝒢.z
  have hPowEq_219 : ∀ (y : 𝒢.K) (hy : y ∈ 𝒢.z.A) (n : ℕ), 𝒢.z.val (y ^ n) = 𝒢.z.val y ^ n := by
    intro y hy n
    have h1 := eval13 𝒢.z (⟨y, hy⟩ ^ n)
    rw [SubmonoidClass.coe_pow] at h1
    rw [h1, map_pow, ← eval13]
  choose p hpdeg hLeadingCoeffEq hpdegAux_2 hpdegAux_3 using fun l ↦ valuationEqOne_21 𝒢 updateAux_19 integralNormalizationAux hr (ht l)
  have hCNotMemAdjoin : ∀ l, ((p l).leadingCoeff : 𝒢.K) ∈ 𝒢.z.A :=
    fun l ↦ rMembership_20 𝒢 _ (p l).leadingCoeff.2
  have hc : ∀ l, ((p l).leadingCoeff : 𝒢.K) ≠ 0 := fun l h ↦ hLeadingCoeffEq l (by rw [h, hDetDistinct])
  have hx : ∀ l, ((p l).leadingCoeff : 𝒢.K) * t l ∈ 𝒢.z.A := fun l ↦ mul_mem (hCNotMemAdjoin l) (ht l).1
  have hp0 : ∀ l, p l ≠ 0 := fun l h ↦ by
    have := hpdeg l
    rw [h, natDegree_zero] at this
    omega
  have hnorm : ∀ l, aeval (((p l).leadingCoeff : 𝒢.K) * t l) (p l).integralNormalization =
        ((p l).leadingCoeff : 𝒢.K) ^ ((p l).natDegree - 1) * aeval (t l) (p l) ∧
      ((p l).leadingCoeff : 𝒢.K) *
          aeval (((p l).leadingCoeff : 𝒢.K) * t l) (derivative (p l).integralNormalization) =
        ((p l).leadingCoeff : 𝒢.K) ^ ((p l).natDegree - 1) * aeval (t l) (derivative (p l)) :=
    fun l ↦ aevalEqAlgebraMap_58 (hpdeg l) (t l)
  have hint : ∀ y : 𝒢.K, IsIntegral R y → y ∈ 𝒢.z.A := by
    refine yMembership_23 𝒢.z 𝒢.isLocal R (IntermediateField.adjoin ℚ (Set.range 𝒢.T))
      (IntermediateField.algebra_adjoin_le_adjoin ℚ _) ?_ t htop (fun l ↦ (p l).leadingCoeff) hc hx
      (fun l ↦ (p l).integralNormalization) (fun l ↦ monic_integralNormalization (hp0 l)) ?_ ?_
    · intro y hy hyi
      exact rMembership_20 𝒢 _ (yMemAdjoin_2 𝒢.basis.1 hy hyi)
    · intro l
      have := (hnorm l).1
      simp only [hpdegAux_2 l, mul_zero] at this
      exact this
    · intro l hzeroA
      have h2 := (hnorm l).2
      have hmAImpl : aeval (((p l).leadingCoeff : 𝒢.K) * t l) (derivative (p l).integralNormalization)
          ∈ 𝒢.z.A := evalAdj 𝒢 (hx l) _
      have hqA : aeval (t l) (derivative (p l)) ∈ 𝒢.z.A := evalAdj 𝒢 (ht l).1 _
      have h3 := congrArg 𝒢.z.val h2
      rw [algMap2 𝒢.z (hCNotMemAdjoin l) hmAImpl, hzeroA, mul_zero,
        algMap2 𝒢.z (pow_mem (hCNotMemAdjoin l) _) hqA, hPowEq_219 _ (hCNotMemAdjoin l)] at h3
      exact mul_ne_zero (pow_ne_zero _ (hLeadingCoeffEq l)) (hpdegAux_3 l) h3.symm
  obtain ⟨q, hSEq_6, hqf⟩ := sEq_4 𝒢 hr hf
  have hqA : (q.leadingCoeff : 𝒢.K) ∈ 𝒢.z.A := rMembership_20 𝒢 _ q.leadingCoeff.2
  have hq0Aux : (q.leadingCoeff : 𝒢.K) ≠ 0 := fun h ↦ hSEq_6 (by rw [h, hDetDistinct])
  have hmul : (q.leadingCoeff : 𝒢.K) * f ∈ 𝒢.z.A := by
    have := hint _ (isIntegral_leadingCoeff_smul q f hqf)
    rwa [Subalgebra.smul_def] at this
  have hinv := 𝒢.isLocal _ hqA hSEq_6
  have : f = (q.leadingCoeff : 𝒢.K)⁻¹ * ((q.leadingCoeff : 𝒢.K) * f) := by
    rw [← mul_assoc, inv_mul_cancel₀ hq0Aux, one_mul]
  rw [this]
  exact mul_mem hinv hmul
end Arithmetic.V.SharpForm
end
end

/- P.M42714 -/
section
noncomputable section
namespace Arithmetic.V.SharpForm
open NumberField Arithmetic.IsComplete
namespace LangCond_14
/-- 证明条件 𝒢.MidMask a X L' k'。 -/ private theorem sizeBoundPowLePowRight {F : Type} [Field F] (𝒢 : Germ F) {a X L k L' k' : ℕ}
    (h : 𝒢.MidMask a X L k) (hL : L ≤ L') (hc : L' + dimA a k' ≤ L + dimA a k) :
    𝒢.MidMask a X L' k' :=
  ⟨h.1, h.2.1.trans hL, h.2.2.1, fun H hH hs =>
    h.2.2.2 H hH (sizeAux_2 (by have := h.2.2.1; omega) le_rfl (sizeBound_2 hc) hs)⟩
/-- 证明 z.val y⁻¹ = (z.val y)⁻¹。 -/ private theorem eqOrNeInvZeroEq {K F : Type} [Field K] [Field F] (z : PtA K F) {y : K} (hy : y ∈ z.A)
    (hy' : y⁻¹ ∈ z.A) (h₀ : y ≠ 0) : z.val y⁻¹ = (z.val y)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  have h : (⟨y⁻¹, hy'⟩ : z.A) * ⟨y, hy⟩ = 1 := Subtype.ext (inv_mul_cancel₀ h₀)
  simp only [PtA.val, hy, hy', dite_true]
  rw [← map_mul, h, map_one]
/-- 证明 w.bound N ≤ w.bound M。 -/ private theorem boundBound_8 (hL : NumFieldPlaceCond) {F : Type} [Field F] [NumberField F]
    (w : PlaceA F) {N M : ℕ+} (h : (N : ℕ) ∣ (M : ℕ)) : w.bound N ≤ w.bound M := by
  obtain ⟨c, hc⟩ := h
  have hc₀ : 0 < c := Nat.pos_of_ne_zero fun h₀ => M.ne_zero (by rw [hc, h₀, mul_zero])
  have hM : M = N * ⟨c, hc₀⟩ := PNat.eq hc
  obtain ⟨h₁, h₂, -⟩ := (hL F).2.1 w N ⟨c, hc₀⟩
  obtain ⟨h₃, -⟩ := (hL F).2.1 w ⟨c, hc₀⟩ 1
  rw [hM, h₂]
  exact le_mul_of_one_le_right (zero_le_one.trans h₁) h₃
/-- 证明左端整除 (logA 1 S' : ℕ)。 -/ private theorem logDivisibility {S S' : ℕ} (h : S ≤ S') : ((logA 1 S : ℕ+) : ℕ) ∣ (logA 1 S' : ℕ) := by
  change (1 * (2 ^ S).factorial) ^ S ∣ (1 * (2 ^ S').factorial) ^ S'
  rw [one_mul, one_mul]
  exact (pow_dvd_pow_of_dvd (Nat.factorial_dvd_factorial
    (Nat.pow_le_pow_right (n := 2) two_pos h)) S).trans (pow_dvd_pow _ h)
/-- 证明 L + 1 + dimA a 4 ≤ L + dimA a 5。 -/ private theorem dimBound_40 (a L : ℕ) : L + 1 + dimA a 4 ≤ L + dimA a 5 := by
  have hc : 1000 ≤ 1000 * (a + 1) := by omega
  have h₁ : 1 ≤ (1000 * (a + 1)) ^ 4 := Nat.one_le_pow _ _ (by omega)
  have h₂ : (1000 * (a + 1)) ^ 4 * 2 ≤ (1000 * (a + 1)) ^ 5 := by
    rw [pow_succ]; exact Nat.mul_le_mul_left _ (by omega)
  simp only [dimA]
  omega
end LangCond_14
open LangCond_14 in
/-- 证明条件 LangCond_14。 -/ theorem langCond_6 : LangCond_14 := by
  intro hL hR hT F _ _ 𝒢 a L q s t pNat_3 hq ht hO w
  obtain ⟨i₁, -⟩ := hO ⊤ fun c => ValuationSubring.mem_top _
  rcases isEmpty_or_nonempty (Fin s) with hs | hs
  · exact ⟨i₁, fun j => isEmptyElim j⟩
  choose φ hφ using fun i => Finite.exists_max fun j => w.norm (𝒢.z.val (t i j))
  have h₀ : 𝒢.MidMask a 2 L 0 :=
    sizeBoundPowLePowRight 𝒢 pNat_3 le_rfl (by simp only [dimA, pow_zero, pow_one]; omega)
  have h₁ : 𝒢.MidMask a 2 (L + 1) 0 :=
    sizeBoundPowLePowRight 𝒢 pNat_3 (by omega) (by simp only [dimA, pow_zero, pow_one]; omega)
  have hPowEqMatrix := fun i => (hR F 𝒢 a 2 L).2.2.2.2.1 (t i (φ i)) h₀ (ht i (φ i)).2
  obtain ⟨i₀, -, hi₀⟩ := hT F Empty (Fin q) 𝒢 a (L + 1) Empty.elim (fun i => (t i (φ i))⁻¹) h₁
    (by simpa using hq) (fun l => l.elim) (fun i => (hPowEqMatrix i).2)
    (fun O hO' => by
      obtain ⟨i, hi⟩ := hO O hO'.1
      refine ⟨i, ?_⟩
      have hle : O.valuation (t i (φ i)) ≤ 1 := (O.valuation_le_one_iff _).2 (hi.2 _)
      calc (1 : _) = O.valuation (t i (φ i) * (t i (φ i))⁻¹) := by
            rw [mul_inv_cancel₀ (ht i (φ i)).1, map_one]
        _ = O.valuation (t i (φ i)) * O.valuation (t i (φ i))⁻¹ := map_mul _ _ _
        _ ≤ 1 * O.valuation (t i (φ i))⁻¹ := by gcongr
        _ = _ := one_mul _)
    w 1 (fun l => l.elim)
  have hNeA : 𝒢.z.val (t i₀ (φ i₀)) ≠ 0 := (hPowEqMatrix i₀).1 (ht i₀ (φ i₀)).1
  have hvalAux : 𝒢.z.val (t i₀ (φ i₀))⁻¹ = (𝒢.z.val (t i₀ (φ i₀)))⁻¹ :=
    eqOrNeInvZeroEq 𝒢.z (ht i₀ (φ i₀)).2.1 (hPowEqMatrix i₀).2.1 (ht i₀ (φ i₀)).1
  obtain ⟨-, hNormEq_10, houseNonneg, hzeroA, -⟩ := (hL F).1 w (𝒢.z.val (t i₀ (φ i₀))) 0
  have hpos : 0 < w.norm (𝒢.z.val (t i₀ (φ i₀))) :=
    lt_of_le_of_ne houseNonneg fun h => hNeA (hzeroA.1 h.symm)
  rw [hvalAux, hNormEq_10, ← div_eq_mul_inv, one_le_div hpos] at hi₀
  refine ⟨i₀, fun j => (hφ i₀ j).trans (hi₀.trans ?_)⟩
  exact boundBound_8 hL w (logDivisibility (sizeBound_2 (dimBound_40 a L)))
end Arithmetic.V.SharpForm
end
end

/- P.M28483 -/
section
noncomputable section
namespace Arithmetic.V.SharpForm
open Arithmetic.IsComplete Arithmetic.submoduleMatrix.NumberFieldSide
namespace LangCond_18
/-- 证明多项式的次数及系数界。 -/ private lemma sizeAux_2 {X b b' : ℕ} {σ : Type} {P : MvPolynomial σ ℤ} (hX : 1 ≤ X) (h : b ≤ b')
    (hP : MatDer X b P) : MatDer X b' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right hX h)⟩
/-- 证明条件 𝒢.MidMask a X L' k'。 -/ private lemma sizeDim {F : Type} [Field F] {𝒢 : Germ F} {a X L L' k k' : ℕ}
    (h : 𝒢.MidMask a X L k) (hL : L ≤ L') (hle : L' + dimA a k' ≤ L + dimA a k) :
    𝒢.MidMask a X L' k' := by
  obtain ⟨hs, hALeL, hX, hH⟩ := h
  refine ⟨hs, hALeL.trans hL, hX, fun H hH0 hsmImpl => hH H hH0 (sizeAux_2 (by omega) ?_ hsmImpl)⟩
  exact Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) hle)
/-- 证明 dimA a 4 = dimA a 2 * dimA a 2。 -/ private lemma dimEq_31 (a : ℕ) : dimA a 4 = dimA a 2 * dimA a 2 := by
  unfold dimA; ring
/-- 证明 a + 2 ≤ dimA a 2。 -/ private lemma addLeDim (a : ℕ) : a + 2 ≤ dimA a 2 := by
  unfold dimA
  calc a + 2 ≤ 1000 * (a + 1) := by omega
    _ ≤ (1000 * (a + 1)) ^ 2 := Nat.le_self_pow (by norm_num) _
/-- 归纳得函数属于指定子环且规模受控。 -/ private lemma dimAux_21 {F : Type} [Field F] [CharZero F] {𝒢 : Germ F} (hR : CharZeroGermCond)
    {a X L : ℕ} (hX : 2 ≤ X) (hr : 𝒢.MidMask a X L 4) {ι : Type} (v : ι → Derivation ℚ 𝒢.K 𝒢.K)
    (hvAux : ∀ l i, 𝒢.CoeffEvalH X (L + 2 * dimA a 2) (v l (𝒢.T i))) {h : 𝒢.K} (hh : 𝒢.CoeffEvalH X L h)
    (Λ : List ι) (hΛ : Λ.length < a) :
    𝒢.CoeffEvalH X (L + (Λ.length + 2) * dimA a 2) (foldrAux_2 v Λ h) := by
  induction Λ with
  | nil =>
    exact (hR F 𝒢 a X L).1 _ _ _ (by omega) le_rfl (by simp) hh
  | cons l Λ ih =>
    simp only [List.length_cons] at hΛ ⊢
    have hc := addLeDim a
    set c := dimA a 2 with hCEqAdd
    have hk : Λ.length + 3 ≤ c := by omega
    have pNat_3 : 𝒢.MidMask a X (L + (Λ.length + 2) * c) 2 := by
      refine sizeDim hr (by omega) ?_
      rw [dimEq_31, ← hCEqAdd]
      have : (Λ.length + 3) * c ≤ c * c := Nat.mul_le_mul_right c hk
      nlinarith
    have hvl : ∀ i, 𝒢.CoeffEvalH X (L + (Λ.length + 2) * c) (v l (𝒢.T i)) := fun i =>
      (hR F 𝒢 a X (L + 2 * c)).1 _ _ _ (by omega) le_rfl
        (by nlinarith) (hvAux l i)
    have := (hR F 𝒢 a X (L + (Λ.length + 2) * c)).2.2.2.2.2.1 _ (v l) pNat_3
      (ih (by omega)) hvl
    have heq : L + (Λ.length + 2) * c + c = L + (Λ.length + 1 + 2) * c := by ring
    rw [heq] at this
    exact this
/-- 证明函数属于指定子环且规模受控。 -/ private lemma dimDerivation {F : Type} [Field F] [CharZero F] {𝒢 : Germ F} (hR : CharZeroGermCond)
    (hgateAux : PrimeCharPCond_4) {a X L s : ℕ} (hX : 2 ≤ X) (hr : 𝒢.MidMask a X L 4) {t : Fin s → 𝒢.K}
    (ht : ∀ j, 𝒢.CoeffEvalH X L (t j)) (I : Fin 𝒢.s → Fin s) (l i : Fin 𝒢.s) :
    𝒢.CoeffEvalH X (L + 2 * dimA a 2) (derivationAux_14 𝒢.D (t ∘ I) l (𝒢.T i)) := by
  have hc := addLeDim a
  have hr2Aux : 𝒢.MidMask a X L 2 := sizeDim hr le_rfl (by
    rw [dimEq_31]; nlinarith)
  have hDimEqSizeDim : 𝒢.MidMask a X (L + dimA a 2) 2 := sizeDim hr (by omega) (by
    rw [dimEq_31]; nlinarith)
  have hD := ((hR F 𝒢 a X L).2.1 hX).1.2
  set M : Matrix (Fin 𝒢.s) (Fin 𝒢.s) 𝒢.K := Matrix.of fun b k => 𝒢.D b ((t ∘ I) k) with hM
  have hNormLeX : ∀ b k, 𝒢.CoeffEvalH X (L + dimA a 2) (M b k) := fun b k =>
    (hR F 𝒢 a X L).2.2.2.2.2.1 _ (𝒢.D b) hr2Aux (ht (I k)) fun i => hD b i
  have hinv := ((hgateAux F 𝒢 a X (L + dimA a 2) hDimEqSizeDim).2.1 (Fin 𝒢.s) M
    (by rw [Fintype.card_fin]; exact hr.1) hNormLeX).2.1 l i
  have hvalAux : derivationAux_14 𝒢.D (t ∘ I) l (𝒢.T i) = M⁻¹ l i := by
    rw [derivationAux_14, ← Derivation.coeFn_coe, Derivation.coe_sum_linearMap, LinearMap.sum_apply]
    simp only [Derivation.coeFn_coe, Derivation.smul_apply, smul_eq_mul, 𝒢.dual, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, hM]
  rw [hvalAux, show L + 2 * dimA a 2 = L + dimA a 2 + dimA a 2 by ring]
  exact hinv
/-- 估计 a + a * (a + 1) ^ (2 * a) 的上界。 -/ private lemma finsuppLeCard (a : ℕ) : a + a * (a + 1) ^ (2 * a) ≤ (a + 1) ^ (2 * a + 1) := by
  have h : a ≤ (a + 1) ^ (2 * a) := by
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · simp
    · exact (Nat.le_succ a).trans (Nat.le_self_pow (by omega) _)
  rw [pow_succ]
  nlinarith
end LangCond_18
open LangCond_18 in
/-- 证明条件 LangCond_18。 -/ theorem langCond_9 : LangCond_18 := by
  intro hR hgateAux F _ _ 𝒢 a X L s t h hr hs ht hh
  classical
  have hX : 2 ≤ X := hr.2.2.1
  have hna : 𝒢.s ≤ a := hr.1
  let g : (Σ k : Fin 𝒢.s, (Fin 𝒢.s → Fin s) × (Fin k → Fin 𝒢.s)) → 𝒢.K :=
    fun p => foldrAux_2 (derivationAux_14 𝒢.D (t ∘ p.2.1)) (List.ofFn p.2.2) h
  have hsub : rangeDerivation 𝒢.D t h ⊆
      ↑(Finset.univ.image t ∪ Finset.univ.image g) := by
    rintro u (⟨j, rfl⟩ | ⟨I, Λ, hΛ, rfl⟩)
    · simp
    · refine Finset.mem_coe.2 (Finset.mem_union_right _ (Finset.mem_image.2
        ⟨⟨⟨Λ.length, hΛ⟩, I, Λ.get⟩, Finset.mem_univ _, ?_⟩))
      simp only [g, List.ofFn_get]
  refine ⟨(Finset.finite_toSet _).subset hsub, ?_, ?_⟩
  · refine (Set.ncard_le_ncard hsub (Finset.finite_toSet _)).trans ?_
    rw [Set.ncard_coe_finset]
    refine (Finset.card_union_le _ _).trans ?_
    refine (add_le_add Finset.card_image_le Finset.card_image_le).trans ?_
    rw [Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_sigma]
    refine le_trans (add_le_add hs (Finset.sum_le_card_nsmul _ _ ((a + 1) ^ (2 * a)) ?_))
      ?_
    · intro k _
      simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
      rw [two_mul, pow_add]
      exact Nat.mul_le_mul
        ((Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) hna))
        ((Nat.pow_le_pow_left (by omega) _).trans
          (Nat.pow_le_pow_right (by omega) (by have := k.isLt; omega)))
    · rw [Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      exact (add_le_add le_rfl (Nat.mul_le_mul_right _ hna)).trans (finsuppLeCard a)
  · have hc := addLeDim a
    rintro u (⟨j, rfl⟩ | ⟨I, Λ, hΛ, rfl⟩)
    · exact (hR F 𝒢 a X L).1 _ _ _ (by omega) le_rfl (by omega) (ht j)
    · have := dimAux_21 hR hX hr _ (dimDerivation hR hgateAux hX hr ht I) hh Λ (by omega)
      refine (hR F 𝒢 a X _).1 _ _ _ (by omega) le_rfl ?_ this
      rw [dimEq_31]
      have : (Λ.length + 2) * dimA a 2 ≤ dimA a 2 * dimA a 2 :=
        Nat.mul_le_mul_right _ (by omega)
      omega
end Arithmetic.V.SharpForm
end
end

end
