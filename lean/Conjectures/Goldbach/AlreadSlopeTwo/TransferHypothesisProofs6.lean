import Conjectures.Goldbach.AlreadSlopeTwo.ImageDefectEstimates4

/-
原证明由 Levent Alpöge、匿名合作者及 Claude 完成。Andrew V. Sutherland 整理可读版。
原始证明 Copyright 2026 Levent Alpöge
可读版 Copyright 2026 Andrew V. Sutherland
SPDX-License-Identifier: Apache-2.0
本移植版重新组织第二项目的依赖，适配 4.36.0 并增补中文说明。
来源 https://github.com/AndrewVSutherland/alpoge-anon-claude
许可全文 https://www.apache.org/licenses/LICENSE-2.0
署名声明 https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/main/NOTICE
原件与可读版按原样提供，不附任何明示或暗示的担保。Mathlib 另按 Apache 2.0 授权。
-/

/-! 跟踪坐标变化时的高度和相依关系，验证从剩余域向数域转移估计所需的条件。 从相依矩阵的一层提升到下一层，核对移位和坐标扩张所需的界。 -/

section -- P.M74986
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
open APF APF.Ultralimits
open APF.ResGeo (PFC)
section WittVan
variable {σ : Type} [Fintype σ] [DecidableEq σ] {R : Type*} [CommRing R]
/-- 要求 g i j = (1 : Matrix σ σ R) i j。 -/ private def MatrixCond_33 (s : Finset σ) (g : Matrix σ σ R) : Prop :=
  ∀ i ∉ s, ∀ j, g i j = (1 : Matrix σ σ R) i j
/-- 要求 o i ≤ o j。 -/ private def ArithAllDegreesFormCond_86 (o : σ → ℕ) (g : Matrix σ σ R) : Prop := ∀ i j, g i j ≠ 0 → o i ≤ o j
/-- 改写后证明 Q g。 -/ private lemma matrixMulAssoc {o : σ → ℕ} {Q : Matrix σ σ R → Prop}
    (hT : ∀ a b (x : R), a ≠ b → o a ≤ o b → Q (Matrix.transvection a b x))
    (hmul : ∀ g h, Q g → Q h → Q (g * h)) {a b : σ} (hab : a ≠ b) (aMemB : o a ≤ o b) (c : R)
    {g : Matrix σ σ R} (h : Q (Matrix.transvection a b c * g)) : Q g := by
  have := hmul _ _ (hT a b (-c) hab aMemB) h
  rwa [← Matrix.mul_assoc, Matrix.transvection_mul_transvection_same _ _ hab, neg_add_cancel, Matrix.transvection_zero, Matrix.one_mul] at this
/-- 改写后证明 Q g。 -/ private lemma matrixMulAssoc_3 {o : σ → ℕ} {Q : Matrix σ σ R → Prop}
    (hT : ∀ a b (x : R), a ≠ b → o a ≤ o b → Q (Matrix.transvection a b x))
    (hmul : ∀ g h, Q g → Q h → Q (g * h)) {a b : σ} (hab : a ≠ b) (aMemB : o a ≤ o b) (c : R)
    {g : Matrix σ σ R} (h : Q (g * Matrix.transvection a b c)) : Q g := by
  have := hmul _ _ h (hT a b (-c) hab aMemB)
  rwa [Matrix.mul_assoc, Matrix.transvection_mul_transvection_same _ _ hab, add_neg_cancel, Matrix.transvection_zero, Matrix.mul_one] at this
/-- 改写后证明关于矩阵的断言。 -/ private lemma matrixCondMatrix_3 {s : Finset σ} {g : Matrix σ σ R} (hg : MatrixCond_33 s g) {a : σ}
    (ha : a ∈ s) (b : σ) (c : R) : MatrixCond_33 s (Matrix.transvection a b c * g) := by
  intro i hi j
  rw [Matrix.transvection_mul_apply_of_ne _ _ _ _ (by rintro rfl; exact hi ha)]
  exact hg i hi j
/-- 分情况证明关于矩阵的断言。 -/ private lemma matrixTransvection_5 {o : σ → ℕ} {g : Matrix σ σ R} (hg : ArithAllDegreesFormCond_86 o g)
    {a b : σ} (hab : o a ≤ o b) (c : R) : ArithAllDegreesFormCond_86 o (Matrix.transvection a b c * g) := by
  intro i j h
  by_cases hi : i = a
  · subst hi
    rw [Matrix.transvection_mul_apply_same] at h
    by_cases h0 : g i j = 0
    · rw [h0, zero_add] at h
      exact hab.trans (hg b j (right_ne_zero_of_mul h))
    · exact hg i j h0
  · rw [Matrix.transvection_mul_apply_of_ne _ _ _ _ hi] at h
    exact hg i j h
/-- 分情况证明关于矩阵的断言。 -/ private lemma matrixTransvection_7 {o : σ → ℕ} {g : Matrix σ σ R} (hg : ArithAllDegreesFormCond_86 o g)
    {a b : σ} (hab : o a ≤ o b) (c : R) : ArithAllDegreesFormCond_86 o (g * Matrix.transvection a b c) := by
  intro i j h
  by_cases hj : j = b
  · subst hj
    rw [Matrix.mul_transvection_apply_same] at h
    by_cases h0 : g i j = 0
    · rw [h0, zero_add] at h
      exact (hg i a (right_ne_zero_of_mul h)).trans hab
    · exact hg i j h0
  · rw [Matrix.mul_transvection_apply_of_ne _ _ _ _ hj] at h
    exact hg i j h
/-- 化简后得到 (Matrix.transvection a b c * g).det = g.det。 -/ private lemma matrixEqDet_2 {a b : σ} (hab : a ≠ b) (c : R) (g : Matrix σ σ R) :
    (Matrix.transvection a b c * g).det = g.det := by
  simp [Matrix.det_mul, hab]
/-- 化简后得到 (g * Matrix.transvection a b c).det = g.det。 -/ private lemma matrixEqDet {a b : σ} (hab : a ≠ b) (c : R) (g : Matrix σ σ R) :
    (g * Matrix.transvection a b c).det = g.det := by
  simp [Matrix.det_mul, hab]
variable {K : Type*} [Field K]
/-- 用反证法证明 Q g。 -/ private lemma pushNotAux_4 {o : σ → ℕ} {Q : Matrix σ σ R → Prop}
    (hT : ∀ a b (x : R), a ≠ b → o a ≤ o b → Q (Matrix.transvection a b x))
    (hmul : ∀ g h, Q g → Q h → Q (g * h)) (φ : R →+* K) (hφ : ∀ x, φ x ≠ 0 → IsUnit x) {k : σ}
    {s : Finset σ} (hk : k ∈ s) (hminAux : ∀ i ∈ s, o k ≤ o i)
    (H : ∀ g : Matrix σ σ R, MatrixCond_33 s g → IsUnit g.det → ArithAllDegreesFormCond_86 o g → IsUnit (g k k) → Q g)
    (g : Matrix σ σ R) (hg : MatrixCond_33 s g) (hd : IsUnit g.det) (ho : ArithAllDegreesFormCond_86 o g) : Q g := by
  obtain ⟨i, hi⟩ : ∃ i, φ (g i k) ≠ 0 := by
    by_contra h
    push Not at h
    have h1 := RingHom.map_det φ g
    rw [Matrix.det_eq_zero_of_column_eq_zero (A := φ.mapMatrix g) k fun i => by simpa using h i]
      at h1
    exact (hd.map φ).ne_zero h1
  by_cases hkkImpl : φ (g k k) = 0
  · have hik : i ≠ k := fun h => hi (h ▸ hkkImpl)
    have hmem : i ∈ s := by
      by_contra hn
      exact hi (by rw [hg i hn k, Matrix.one_apply_ne hik, map_zero])
    have aMemB : o k ≤ o i := hminAux i hmem
    apply matrixMulAssoc hT hmul (Ne.symm hik) aMemB 1
    refine H _ (matrixCondMatrix_3 hg hk _ _)
      (by rw [matrixEqDet_2 (Ne.symm hik)]; exact hd)
      (matrixTransvection_5 ho aMemB _) (hφ _ ?_)
    rw [Matrix.transvection_mul_apply_same, map_add, hkkImpl, one_mul, zero_add]
    exact hi
  · exact H g hg hd ho (hφ _ hkkImpl)
omit [Field K] in
/-- 在给定条件下推出 Q g。 -/ private lemma matrixMatrixCond {o : σ → ℕ} {Q : Matrix σ σ R → Prop}
    (hT : ∀ a b (x : R), a ≠ b → o a ≤ o b → Q (Matrix.transvection a b x))
    (hmul : ∀ g h, Q g → Q h → Q (g * h)) {k : σ} {s : Finset σ} (hk : k ∈ s) {u : R}
    (hu : IsUnit u)
    (H : ∀ g : Matrix σ σ R, MatrixCond_33 s g → IsUnit g.det → ArithAllDegreesFormCond_86 o g → g k k = u → (∀ j, j ≠ k → g k j = 0) → Q g)
    (t : Finset σ) : ∀ g : Matrix σ σ R, MatrixCond_33 s g → IsUnit g.det → ArithAllDegreesFormCond_86 o g → g k k = u → (∀ j, j ≠ k → j ∉ t → g k j = 0) → Q g := by
  -- 对 t 作归纳，分别处理初始情形与归纳步骤。
  induction t using Finset.induction_on with
  | empty =>
    exact fun g hg hd ho hkkImpl h0 => H g hg hd ho hkkImpl fun j hj => h0 j hj (Finset.notMem_empty j)
  | insert j t hjtAux ih =>
    intro g hg hd ho hkkImpl h0
    by_cases hz : j = k ∨ g k j = 0
    · refine ih g hg hd ho hkkImpl fun l hl hlt => ?_
      by_cases hlj : l = j
      · subst hlj; exact hz.resolve_left hl
      · exact h0 l hl (by simp [hlj, hlt])
    push Not at hz
    have aMemB : o k ≤ o j := ho k j hz.2
    apply matrixMulAssoc_3 hT hmul (Ne.symm hz.1) aMemB (-(Ring.inverse u * g k j))
    have hcol : ∀ i b, b ≠ j → (g * Matrix.transvection k j (-(Ring.inverse u * g k j))) i b = g i b := fun i b hb => Matrix.mul_transvection_apply_of_ne _ _ _ _ hb _ _
    refine ih _ ?_ (by rw [matrixEqDet (Ne.symm hz.1)]; exact hd)
      (matrixTransvection_7 ho aMemB _) (by rw [hcol _ _ (Ne.symm hz.1), hkkImpl]) ?_
    · intro i hi b
      have hik : i ≠ k := fun h => hi (h ▸ hk)
      by_cases hb : b = j
      · subst hb
        rw [Matrix.mul_transvection_apply_same, hg i hi k, Matrix.one_apply_ne hik, mul_zero, (add_zero)]
        exact hg i hi _
      · rw [hcol _ _ hb]; exact hg i hi b
    · intro l hl hlt
      by_cases hlj : l = j
      · subst hlj
        rw [Matrix.mul_transvection_apply_same, hkkImpl, neg_mul, mul_right_comm, Ring.inverse_mul_cancel _ hu, one_mul, add_neg_cancel]
      · rw [hcol _ _ hlj]; exact h0 l hl (by simp [hlj, hlt])
omit [Field K] in
/-- 分情况证明 Q g。 -/ private lemma updateInverse {o : σ → ℕ} {Q : Matrix σ σ R → Prop}
    (hD : ∀ d : σ → R, (∀ i, IsUnit (d i)) → Q (Matrix.diagonal d))
    (hmul : ∀ g h, Q g → Q h → Q (g * h)) {k : σ} {s : Finset σ}
    (H : ∀ g : Matrix σ σ R, MatrixCond_33 (s.erase k) g → IsUnit g.det → ArithAllDegreesFormCond_86 o g → Q g)
    (g : Matrix σ σ R) (hg : MatrixCond_33 s g) (hd : IsUnit g.det) (ho : ArithAllDegreesFormCond_86 o g)
    (hu : IsUnit (g k k)) (hr : ∀ j, j ≠ k → g k j = 0) : Q g := by
  set d : σ → R := Function.update 1 k (g k k) with hSubEqD
  set e : σ → R := Function.update 1 k (Ring.inverse (g k k)) with measurableEquivPiFinSuccAbove
  have hdU : ∀ i, IsUnit (d i) := fun i => by
    by_cases hi : i = k
    · subst hi; simpa [d] using hu
    · simp [d, hi]
  have heU : ∀ i, IsUnit (e i) := fun i => by
    by_cases hi : i = k
    · subst hi; simpa [e] using hu.ringInverse
    · simp [e, hi]
  have hde : (fun i => d i * e i) = fun _ => 1 := by
    funext i
    by_cases hi : i = k
    · subst hi; simp [d, e, Ring.mul_inverse_cancel _ hu]
    · simp [d, e, hi]
  have hrows : MatrixCond_33 (s.erase k) (Matrix.diagonal e * g) := by
    intro i hi j
    rw [Matrix.diagonal_mul]
    by_cases hik : i = k
    · subst hik
      by_cases hj : j = i
      · subst hj; simp [e, Ring.inverse_mul_cancel _ hu]
      · simp [hr j hj, Matrix.one_apply_ne (Ne.symm hj)]
    · have his : i ∉ s := fun h => hi (Finset.mem_erase.2 ⟨hik, h⟩)
      simp [e, hik, hg i his j]
  have hdetAux : IsUnit (Matrix.diagonal e * g).det := by
    rw [Matrix.det_mul, Matrix.det_diagonal]
    exact (IsUnit.prod_univ_iff.2 heU).mul hd
  have hresp : ArithAllDegreesFormCond_86 o (Matrix.diagonal e * g) := by
    intro i j h
    rw [Matrix.diagonal_mul] at h
    exact ho i j (right_ne_zero_of_mul h)
  have := hmul _ _ (hD d hdU) (H _ hrows hdetAux hresp)
  rwa [← Matrix.mul_assoc, Matrix.diagonal_mul_diagonal, hde, Matrix.diagonal_one, Matrix.one_mul]
    at this
/-- 用归纳法证明 Q g。 -/ private theorem matrixMatrixCond_3 {o : σ → ℕ} {Q : Matrix σ σ R → Prop}
    (hT : ∀ a b (x : R), a ≠ b → o a ≤ o b → Q (Matrix.transvection a b x))
    (hD : ∀ d : σ → R, (∀ i, IsUnit (d i)) → Q (Matrix.diagonal d))
    (hmul : ∀ g h, Q g → Q h → Q (g * h)) (φ : R →+* K) (hφ : ∀ x, φ x ≠ 0 → IsUnit x)
    (g : Matrix σ σ R) (hd : IsUnit g.det) (ho : ArithAllDegreesFormCond_86 o g) : Q g := by
  suffices ∀ s : Finset σ, ∀ g : Matrix σ σ R, MatrixCond_33 s g → IsUnit g.det → ArithAllDegreesFormCond_86 o g → Q g from
    this Finset.univ g (fun i hi => absurd (Finset.mem_univ i) hi) hd ho
  intro s
  induction s using Finset.strongInduction with
  | H s ih =>
    intro g hg hd ho
    rcases s.eq_empty_or_nonempty with rfl | hNeA
    · have : g = 1 := Matrix.ext fun i j => hg i (Finset.notMem_empty i) j
      subst this
      simpa using hD 1 fun _ => isUnit_one
    obtain ⟨k, hk, hminAux⟩ := s.exists_min_image o hNeA
    refine pushNotAux_4 hT hmul φ hφ hk hminAux (fun g hg hd ho hu => ?_) g hg hd ho
    refine matrixMatrixCond hT hmul hk hu (fun g hg hd ho hkkImpl hr => ?_) Finset.univ g hg hd ho rfl
      fun _ _ h => absurd (Finset.mem_univ _) h
    exact updateInverse hD hmul (ih _ (Finset.erase_ssubset hk)) g hg hd ho (hkkImpl ▸ hu) hr
end WittVan
section Witt
variable {p : ℕ} [Fact p.Prime] [NeZero p]
omit [NeZero p] in
/-- 逐点验证 IsFrame (G * M)。 -/ private lemma wittVectorConstantCoeff_2 {B σ : Type} [Fintype σ] [DecidableEq σ] {G : Matrix σ σ (WittVectorSubfieldCarrier p)}
    (hG : IsUnit G.det) {M : Matrix σ B (WittVectorSubfieldCarrier p)} (hM : IsFrame M) : IsFrame (G * M) := by
  let φ : WittVectorSubfieldCarrier p →+* PFC p := WittVector.constantCoeff
  have hc : ∀ x : WittVectorSubfieldCarrier p, x.coeff 0 = φ x := fun _ => rfl
  have hIsUnitEqBy_4 : IsUnit (G.map φ) := by
    rw [Matrix.isUnit_iff_isUnit_det, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact hG.map φ
  have hLinearIndependentEqHM : LinearIndependent (PFC p) (M.map φ).row := hM
  have hinj : LinearMap.ker (Matrix.vecMulLinear (M.map φ)) = ⊥ := LinearMap.ker_eq_bot.2 (Matrix.vecMul_injective_iff.2 hLinearIndependentEqHM)
  have h := (Matrix.linearIndependent_rows_of_isUnit hIsUnitEqBy_4).map' _ hinj
  unfold IsFrame
  convert h using 1
  funext α l
  simp only [hc, Matrix.mul_apply, map_sum, map_mul]
  rfl
/-- 分情况证明 ξ Z (G * M) a = ξ Z M a。 -/ private theorem mulEq_139 {W : ResGeo.ResGG p} {n : ℕ} {ζ : BotCases W n} {ξ : SubmodZModCarrier W n} {κ : ℝ}
    (hξ : BaseSubmodZModBotData ζ ξ κ) {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ]
    (Z : 𝒜 → MSS → ZMod (p ^ n)) (hZImpl : LocU fun ω α => Z α ω) (a : σ × Fin n → ℝ≥0) (o : σ → ℕ)
    (hlev : ∀ α γ, o α ≤ o γ → ∀ m, subMemL (fun j => a (α, j)) m ≤ subMemL (fun j => a (γ, j)) m)
    (G : Matrix σ σ (WittVectorSubfieldCarrier p)) (hG : IsUnit G.det) (ho : ∀ α β, G α β ≠ 0 → o α ≤ o β)
    (M : Matrix σ 𝒜 (WittVectorSubfieldCarrier p)) (hM : IsFrame M) : ξ Z (G * M) a = ξ Z M a := by
  let Q : Matrix σ σ (WittVectorSubfieldCarrier p) → Prop := fun G =>
    IsUnit G.det ∧ ∀ M : Matrix σ 𝒜 (WittVectorSubfieldCarrier p), IsFrame M → ξ Z (G * M) a = ξ Z M a
  have hT : ∀ b c (x : WittVectorSubfieldCarrier p), b ≠ c → o b ≤ o c → Q (Matrix.transvection b c x) := by
    intro b c x hbc aMemB
    refine ⟨by rw [Matrix.det_transvection_of_ne _ _ hbc]; exact isUnit_one, fun M hM => ?_⟩
    have hM' : Matrix.transvection b c x * M = M.updateRow b (M b + ((p : WittVectorSubfieldCarrier p) ^ 0 * x) • M c) := by
      ext i l
      by_cases hi : i = b
      · subst hi; simp [Matrix.transvection_mul_apply_same]
      · simp [Matrix.transvection_mul_apply_of_ne _ _ _ _ hi, hi]
    rw [hM']
    exact hξ.mvPDvdEval Z M a b c 0 x hbc hZImpl hM fun m => hlev b c aMemB m
  have hD : ∀ d : σ → WittVectorSubfieldCarrier p, (∀ i, IsUnit (d i)) → Q (Matrix.diagonal d) := by
    intro d hd
    refine ⟨by rw [Matrix.det_diagonal]; exact IsUnit.prod_univ_iff.2 hd, fun M hM => ?_⟩
    have hM' : Matrix.diagonal d * M = Matrix.of fun α l => d α * M α l := by
      ext i l
      simp [Matrix.diagonal_mul]
    rw [hM']
    exact hξ.unit Z M a d hZImpl hM hd
  have hmul : ∀ g h, Q g → Q h → Q (g * h) := fun g h hg hh =>
    ⟨by rw [Matrix.det_mul]; exact hg.1.mul hh.1, fun M hM => by
      rw [Matrix.mul_assoc, hg.2 _ (wittVectorConstantCoeff_2 hh.1 hM), hh.2 M hM]⟩
  exact (matrixMatrixCond_3 hT hD hmul WittVector.constantCoeff
    (fun x hx => WittVector.isUnit_of_coeff_zero_ne_zero x hx) G hG ho).2 M hM
end Witt
/-- 分情况证明条件 TypCondCond_2。 -/ theorem matrixMulApply_4 : TypCondCond_2 := by
  intro hAdjoinEqBy_2 A n S P 𝒜 σ _ _ _ _ w E o g hP hw hE ho hdetAux hg
  have hmapAux : (Matrix.of fun α l => P.2 ((g * Matrix.of w) α l)) = g.map P.2 * Matrix.of fun α l => P.2 (w α l) := by
    ext α l
    simp [Matrix.mul_apply, map_sum]
  have hG : IsUnit (g.map P.2).det := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact hdetAux
  have hMapRingHomEq : ∀ α β, g.map P.2 α β ≠ 0 → o α ≤ o β := fun α β h =>
    hg α β fun h0 => h (by simp [h0])
  have hlev : ∀ α γ, o α ≤ o γ → ∀ m, subMemL (fun j : Fin n => cardIffValEq o (α, j)) m ≤ subMemL (fun j : Fin n => cardIffValEq o (γ, j)) m := by
    intro α γ hαγ m
    rw [(hAdjoinEqBy_2 S o ho).2.2.1 α m, (hAdjoinEqBy_2 S o ho).2.2.1 γ m]
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (lt_of_lt_of_le h1 hαγ) h2
    · exact zero_le
    · exact le_rfl
  refine ⟨?_, ?_⟩
  · unfold MatrixCond_2
    rw [hmapAux]
    exact wittVectorConstantCoeff_2 hG hw
  · unfold SubRead.mvPEqEval
    rw [hmapAux]
    exact mulEq_139 (S.cont P hP).matNeZero E hE (cardIffValEq o) o hlev _ hG hMapRingHomEq _ hw
end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
end
end

section -- P.M09111
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
open APF APF.Ultralimits RMA NumberField modularCard
open Arithmetic.E (sm16 LocMes saMvP submodAux_21 ZMod2)
open Arithmetic.E.UFRep (eNNRealId)
variable {A : SmMask} {n : ℕ}
/-- 逐步推得 101 ≤ L.J。 -/ private theorem sizeOneLePowLe {L : LiftData A n} (hL : L.FieldEqSubmatrixCond) : 101 ≤ L.J := by
  have hU : (100 : ℝ) ≤ L.U := by exact_mod_cast hL.arithmeticAllDegreesFormLe.1
  have hx : (100 : ℝ) ≤ L.x := hU.trans hL.size.2.2.2
  have hH : (1 : ℝ) ≤ L.H := hL.size.2.2.1
  have hpowA : (1 : ℝ) ≤ (L.U : ℝ) ^ 36 := one_le_pow₀ (by linarith)
  have := mul_le_mul hpowA (le_refl (L.H + L.x)) (by linarith) (by linarith)
  linarith [hL.size.1]
/-- 用线性估计证明 L.h 非负。 -/ private theorem valueNonneg_58 {L : LiftData A n} (hL : L.FieldEqSubmatrixCond) : 0 ≤ L.h := by
  have := sizeOneLePowLe hL
  unfold LiftData.h
  exact div_nonneg (mul_nonneg (by positivity) (by linarith)) (by positivity)
/-- 清除分母后证明 L.logA = (L.U : ℝ) ^ 2 * L.h。 -/ private theorem logEq_70 {L : LiftData A n} (hL : L.FieldEqSubmatrixCond) : L.logA = (L.U : ℝ) ^ 2 * L.h := by
  have hU : (0 : ℝ) < L.U := by exact_mod_cast (by have := hL.arithmeticAllDegreesFormLe.1; omega : 0 < L.U)
  unfold LiftData.logA LiftData.h
  field_simp
/-- 改写后证明 L.logA 非负。 -/ private theorem logNonneg_7 {L : LiftData A n} (hL : L.FieldEqSubmatrixCond) : 0 ≤ L.logA := by
  rw [logEq_70 hL]
  exact mul_nonneg (by positivity) (valueNonneg_58 hL)
/-- 证明 L.ε 非负。 -/ private theorem valueNonneg_78 (L : LiftData A n) : 0 ≤ L.ε := by
  unfold LiftData.ε
  positivity
/-- 逐步推得 L.μ₁ 非负。 -/ private theorem valueNonneg_10 {L : LiftData A n} (hL : L.FieldEqSubmatrixCond) : 0 ≤ L.μ₁ :=
  (by positivity : (0 : ℝ) ≤ (L.U : ℝ) ^ 15 * L.J ^ 2).trans hL.lamBinEntropy_2.2.2.1
/-- 用多项式估计证明 2 * L.J ≤ L.μ₁。 -/ private theorem mulBoundAux_192 {L : LiftData A n} (hL : L.FieldEqSubmatrixCond) : 2 * L.J ≤ L.μ₁ := by
  have hJA := sizeOneLePowLe hL
  have hU : (100 : ℝ) ≤ L.U := by exact_mod_cast hL.arithmeticAllDegreesFormLe.1
  have hpowA : (1 : ℝ) ≤ (L.U : ℝ) ^ 15 := one_le_pow₀ (by linarith)
  have h1 : 2 * L.J ≤ L.J ^ 2 := by nlinarith
  have h2 : L.J ^ 2 ≤ (L.U : ℝ) ^ 15 * L.J ^ 2 := le_mul_of_one_le_left (by positivity) hpowA
  linarith [hL.lamBinEntropy_2.2.2.1]
/-- 逐步推得 S.SmBd Z w a y e' p' m'。 -/ private theorem unfoldMulLeMulOfNonnegRight (S : SubRead A n) {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ]
    {Z : 𝒜 → sm16} {w : σ → 𝒜 → A.psIdl} {a : σ × Fin n → ℝ≥0} {y : A.M.F} {e e' p p' m m' : ℝ}
    (h : S.SmBd Z w a y e p m) (he : e ≤ e') (hp : p' ≤ p) (hm : m ≤ m') : S.SmBd Z w a y e' p' m' := by
  unfold SubRead.SmBd SubRead.EvalGtNcard SubRead.MatrixCondZModCond at *
  obtain ⟨B, hB, hq⟩ := h
  refine ⟨B, hB.trans (mul_le_mul_of_nonneg_right hm (zero_le_one.trans A.one_le_dim)), fun P hP logHt8 => ⟨(hq P hP logHt8).1, fun E hE => ((hq P hP logHt8).2 E ?_).trans he⟩⟩
  unfold ZMod2 at *
  exact ⟨hE.1, hE.2.trans hp⟩
/-- 逐步推得 L.S.FamA Z L.π。 -/ private theorem levelAux_3 (hb : SubmodFamCond) {L : LiftData A n} (hL : L.FieldEqSubmatrixCond) {𝒜 : Type}
    [Fintype 𝒜] [DecidableEq 𝒜] {Z : 𝒜 → sm16} {z : 𝒜 → ℝ} (hZImpl : LocMes Z z 0)
    (hz : ∀ α, L.x ≤ z α) (hN : Fintype.card 𝒜 ≤ L.N) : L.S.FamA Z L.π := by
  have hU : (100 : ℝ) ≤ L.U := by exact_mod_cast hL.arithmeticAllDegreesFormLe.1
  have hpowA : (2 : ℝ) ≤ (L.U : ℝ) ^ 20 := by
    have : (L.U : ℝ) ≤ (L.U : ℝ) ^ 20 := le_self_pow₀ (by linarith) (by norm_num)
    linarith
  have hcard : (Fintype.card 𝒜 : ℝ) ≤ L.N := by exact_mod_cast hN
  have inlInr : (0 : ℝ) ≤ L.N := Nat.cast_nonneg _
  have h2 : 2 * (Fintype.card 𝒜 : ℝ) ≤ (L.U : ℝ) ^ 20 * L.N := by nlinarith
  have hle : 2 * (Fintype.card 𝒜 : ℝ) * Real.exp (n * L.S.real18 - L.x) ≤ L.π := (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le).trans hL.arithmeticOrder.2.2.1
  intro P hP
  obtain ⟨E, hE⟩ := (hb Z z L.x hZImpl).1 L.S hz P hP
  unfold ZMod2 at *
  exact ⟨E, hE.1, hE.2.trans hle⟩
/-- 逐点验证inlInr_5的等式。 -/ private theorem elimAux_119 {σ σ' : Type} (o : σ → ℕ) (o' : σ' → ℕ) :
    inlInr_5 (cardIffValEq (n := n) o) (cardIffValEq o') = cardIffValEq (Sum.elim o o') := by
  funext q
  rcases q with ⟨α | α, j⟩ <;> rfl
variable {L : LiftData A n} {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] {z : 𝒜 → ℝ} {w : σ → 𝒜 → A.psIdl} {o : σ → ℕ} {D : ℝ} {c : ℕ}
/-- 逐点验证 L.CosDist z w 0 0 0。 -/ private theorem unfoldAux_17 (hlb : BaseLiftCond) (hL : L.FieldEqSubmatrixCond) (hw : ∀ P, MatrixCond_2 P w) :
    L.CosDist z w 0 0 0 := by
  classical
  have h0 : cardIffValEq (n := n) (0 : σ → ℕ) = 0 := by
    funext q
    simp [cardIffValEq]
  unfold LiftData.CosDist
  rw [h0]
  simpa using ((hlb L hL).2 z w).1 hw
/-- 用线性估计证明 L.CosDist z w o D' c'。 -/ private theorem unfoldHc (hlb : BaseLiftCond) (hL : L.FieldEqSubmatrixCond) (h : L.CosDist z w o D c) {D' : ℝ}
    {c' : ℕ} (hD : D ≤ D') (hc : c ≤ c') : L.CosDist z w o D' c' := by
  classical
  unfold LiftData.CosDist at *
  refine (((hlb L hL).2 z w).2 _ _ _ h).1 _ _ ?_ hc
  have hc' : (c : ℝ) ≤ c' := by exact_mod_cast hc
  have h1 := mul_le_mul_of_nonneg_left hD L.S.hValueNonneg_3
  have h2 := mul_le_mul_of_nonneg_right hc' (logNonneg_7 hL)
  have h3 := mul_le_mul_of_nonneg_right hc' (valueNonneg_58 hL)
  linarith
/-- 用线性估计证明关于乘方的断言。 -/ private theorem unfoldLeSucc (hlb : BaseLiftCond) (hL : L.FieldEqSubmatrixCond) (h : L.CosDist z w o D c) :
    L.CosDist z w o (D - (L.U : ℝ) ^ 30 * L.x) (c + 1) := by
  classical
  unfold LiftData.CosDist at *
  refine (((hlb L hL).2 z w).2 _ _ _ h).1 _ _ ?_ (Nat.le_succ c)
  have hU : (100 : ℝ) ≤ L.U := by exact_mod_cast hL.arithmeticAllDegreesFormLe.1
  have hx : (0 : ℝ) ≤ L.x := by linarith [hL.size.2.2.2]
  have hH : (0 : ℝ) ≤ L.H := by linarith [hL.size.2.2.1]
  have hpowA : (L.U : ℝ) ^ 31 ≤ (L.U : ℝ) ^ 36 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hJx : (L.U : ℝ) ^ 30 * L.x * L.U ≤ L.J := by
    have e : (L.U : ℝ) ^ 30 * L.x * L.U = (L.U : ℝ) ^ 31 * L.x := by ring
    have h1 := mul_le_mul_of_nonneg_right hpowA hx
    have h2 : (L.U : ℝ) ^ 36 * L.x ≤ (L.U : ℝ) ^ 36 * (L.H + L.x) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith [hL.size.1]
  have hκ : L.S.κ ≤ (L.S.lam : ℝ) ^ 2 := by
    have : (0 : ℝ) ≤ (L.S.lam : ℝ) ^ 2 := by positivity
    linarith [hL.lam.2.2]
  have hInfinitePlaceEq_2 : (0 : ℝ) < L.U := by linarith
  have key : L.S.κ * ((L.U : ℝ) ^ 30 * L.x) ≤ L.logA := by
    unfold LiftData.logA
    rw [le_div_iff₀ hInfinitePlaceEq_2]
    have := mul_le_mul hκ hJx (by positivity) (by positivity)
    linarith
  have e : L.S.κ * (D - (L.U : ℝ) ^ 30 * L.x) = L.S.κ * D - L.S.κ * ((L.U : ℝ) ^ 30 * L.x) := by
    ring
  push_cast
  rw [e]
  linarith [valueNonneg_58 hL]
/-- 化简后得到 L.CosDist z (w ∘ f) (o ∘ f) D c。 -/ private theorem unfoldAux_15 (hlb : BaseLiftCond) (hL : L.FieldEqSubmatrixCond) (h : L.CosDist z w o D c) {τ : Type}
    [Fintype τ] (f : τ → σ) (hf : Function.Injective f)
    (ho : ∀ α, α ∉ Set.range f → o α = 0) : L.CosDist z (w ∘ f) (o ∘ f) D c := by
  classical
  unfold LiftData.CosDist at *
  refine (((hlb L hL).2 z w).2 _ _ _ h).2.1 f hf fun q hq => ?_
  simp [cardIffValEq, ho q.1 hq]
/-- 逐步推得关于矩阵的断言。 -/ private theorem matrixAux_570 [DecidableEq σ] (hmkAux : NumFieldCond_3) (hb : SubmodFamCond) (sumBound : MatrixMatrixCondCond)
    (hL : L.FieldEqSubmatrixCond) (h : L.CosDist z w o D c) (g : Matrix σ σ A.psIdl) (ho : ∀ α, o α ≤ n)
    (hdetAux : g.det ≠ 0) (diffExp : logNorm g.det ≤ L.J) (hg : ∀ α β, g α β ≠ 0 → o α ≤ o β) (hz : ∀ α, L.x ≤ z α)
    (hN : Fintype.card 𝒜 ≤ L.N) : L.CosDist z (g * Matrix.of w) o D (c + 1) := by
  unfold LiftData.CosDist LiftData.Lift SubRead.SmBd SubRead.MatrixCondZModCond at *
  intro Z hZImpl
  obtain ⟨y, ⟨xEqZero, isIntegralZMod, valueEqZero_14⟩, hr⟩ := h Z hZImpl
  have hfam := levelAux_3 hb hL hZImpl hz hN
  refine ⟨y, ⟨xEqZero, isIntegralZMod, ?_⟩, ?_⟩
  · push_cast
    linarith [logNonneg_7 hL, valueNonneg_58 hL]
  · have hunit := (hmkAux L.S).unit g.det L.J hdetAux diffExp
    refine (hmkAux L.S).mono ((hmkAux L.S).and hr hunit) ?_ ?_
    · push_cast
      linarith [mulBoundAux_192 hL]
    · intro P hP hq
      obtain ⟨⟨hfr, hrep⟩, hu⟩ := hq
      obtain ⟨E₀, dist12⟩ := hfam P hP
      refine ⟨(sumBound L.S P w E₀ o g hP hfr dist12.1 ho hu hg).1, fun E hE => ?_⟩
      rw [(sumBound L.S P w E o g hP hfr hE.1 ho hu hg).2]
      refine (hrep E hE).trans ?_
      push_cast
      linarith [valueNonneg_78 L]
/-- 逐点验证 L.CosDist (z ∘ f) w' o D (c + 1)。 -/
private theorem arithmeticUnfold_2 (hb : SubmodFamCond) (hf : SubmodSubgroupEquivCond) (algebraMapAdjoinRoot : RankInjOnCond) (hL : L.FieldEqSubmatrixCond)
    (h : L.CosDist z w o D c) {𝒜' : Type} [Fintype 𝒜'] [DecidableEq 𝒜'] (f : 𝒜' → 𝒜)
    (w' : σ → 𝒜' → A.psIdl) (hf' : Function.Injective f) (hw : ∀ α v, natDeg w α v = natDeg w' α (v ∘ f))
    (hz : ∀ α, L.x ≤ z α) (hN : Fintype.card 𝒜 ≤ L.N) (ho : ∀ α, o α ≤ n)
    (hs : ∑ α, o α ≤ L.U) : L.CosDist (z ∘ f) w' o D (c + 1) := by
  classical
  obtain ⟨unfoldMeasure, -, -, -, -, -, -, boxMeasureEq, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, hZLoc⟩ := Arithmetic.E.arithmeticElimInr
  unfold LiftData.CosDist LiftData.Lift at *
  intro Z' hZ'
  obtain ⟨V, I, -, hV⟩ := boxMeasureEq ∅ z
  have hV0 : LocMes V z 0 := ⟨fun b => ⟨I, hV.1 b⟩, le_of_eq (by rw [hV.2, valEqZero39])⟩
  have hVfImpl : LocMes (V ∘ f) (z ∘ f) 0 := unfoldMeasure V z 0 hV0 ⟨f, hf'⟩
  obtain ⟨g, hg⟩ := hZLoc (V ∘ f) Z' (z ∘ f) 0 0 hVfImpl hZ'
  obtain ⟨y, ⟨xEqZero, -, valueEqZero_14⟩, hr⟩ := h V hV0
  have hD : A.D y ≤ ((1 : ℝ≥0) : ℝ) * (L.S.κ * D + ((c + 1 : ℕ) : ℝ) * L.logA + ((c + 1 : ℕ) : ℝ) * L.h) := by
    rw [NNReal.coe_one, one_mul]
    push_cast
    linarith [logNonneg_7 hL, valueNonneg_58 hL]
  have hrep : L.S.SmBd V w ((1 : ℝ≥0) • cardIffValEq o) y (((1 : ℝ≥0) : ℝ) * (c * L.ε)) (90 * L.π)
      (c * L.μ₁) := by
    rw [one_smul, NNReal.coe_one, one_mul]
    exact unfoldMulLeMulOfNonnegRight _ hr le_rfl (by linarith [hL.arithmeticOrder.1]) le_rfl
  have hoff : saMvP (submodAux_21 g (eNNRealId (fun v : 𝒜 → ℤ => v ∘ f) V)) Z' L.π := by
    unfold saMvP at hg ⊢
    exact hg.trans (by linarith [hL.arithmeticOrder.1])
  have hHf_2 : TopBotCond (fun v : 𝒜 → ℤ => v ∘ f) w' w := ⟨⟨fun _ _ => rfl, fun u => ⟨Function.extend f u 0, funext fun α => hf'.extend_apply u 0 α⟩⟩, hw⟩
  have hcard : Fintype.card 𝒜' ≤ L.N := (Fintype.card_le_of_injective f hf').trans hN
  have hsum : ∑ q, (cardIffValEq o q : ℝ) ≤ L.U := (algebraMapAdjoinRoot L.S o ho).2.1.trans (by exact_mod_cast hs)
  obtain ⟨y', hy', hr'⟩ := hf L hL V Z' (fun v => v ∘ f) w w' (cardIffValEq o) y g 1 _ _ _ one_pos xEqZero hD
    hrep (levelAux_3 hb hL hV0 hz hN) (fun α => hV0.1 α) hoff hHf_2 hcard hsum
  refine ⟨y', hy', unfoldMulLeMulOfNonnegRight _ hr' ?_ le_rfl ?_⟩
  · push_cast
    linarith [valueNonneg_78 L]
  · push_cast
    linarith [valueNonneg_10 hL]
/-- 用多项式估计证明关于和的断言。 -/ private theorem elimAux_100 (hlb : BaseLiftCond) (hls : BddDeg) (hL : L.FieldEqSubmatrixCond) (h : L.CosDist z w o D c)
    {𝒜' σ' : Type} [Fintype 𝒜'] [DecidableEq 𝒜'] [Fintype σ'] {z' : 𝒜' → ℝ}
    {w' : σ' → 𝒜' → A.psIdl} {o' : σ' → ℕ} {D' : ℝ} {c' : ℕ} (h' : L.CosDist z' w' o' D' c')
    (hok : L.SrLam (Sum.elim z z') (cardIffValEq (Sum.elim o o'))
      (L.S.κ * (D + D') + (c + c' + 1 : ℕ) * L.logA) (c + c')) : L.CosDist (Sum.elim z z') (inlInr_4 w w') (Sum.elim o o') (D + D') (c + c' + 2) := by
  classical
  obtain ⟨unfoldMeasure, -⟩ := Arithmetic.E.arithmeticElimInr
  have hU : (2 : ℝ) ≤ L.U := by exact_mod_cast (by have := hL.arithmeticAllDegreesFormLe.1; omega : 2 ≤ L.U)
  have h0 := valueNonneg_58 hL
  have mulReal : ∀ k : ℕ, k ≤ L.U → (k : ℝ) * L.h ≤ L.logA / 2 := by
    intro k hk
    have hk' : (k : ℝ) ≤ L.U := by exact_mod_cast hk
    rw [logEq_70 hL]
    have h1 := mul_le_mul_of_nonneg_right hk' h0
    have h3 : 0 ≤ (L.U : ℝ) * ((L.U : ℝ) - 2) * L.h := mul_nonneg (mul_nonneg (by linarith) (by linarith)) h0
    have h2 : (L.U : ℝ) * L.h ≤ (L.U : ℝ) ^ 2 * L.h / 2 := by nlinarith
    linarith
  have hc : c ≤ L.U := le_trans (Nat.le_add_right c c') hok.logLeRk
  have hc' : c' ≤ L.U := le_trans (Nat.le_add_left c' c) hok.logLeRk
  unfold LiftData.CosDist at *
  intro Z hZImpl
  have locAux_66 : LocMes (Z ∘ Sum.inl) z 0 := unfoldMeasure Z (Sum.elim z z') 0 hZImpl Function.Embedding.inl
  have hInrEqElim : LocMes (Z ∘ Sum.inr) z' 0 := unfoldMeasure Z (Sum.elim z z') 0 hZImpl Function.Embedding.inr
  obtain ⟨y₁, ⟨hHf_6, -, hShort⟩, -⟩ := h _ locAux_66
  obtain ⟨y₂, ⟨hHf_7, -, hShort_2⟩, -⟩ := h' _ hInrEqElim
  have n₁ := A.valNonneg4 hHf_6
  have n₂ := A.valNonneg4 hHf_7
  have hl₁ : L.Lift z w (cardIffValEq o) (L.S.κ * D + c * L.logA + L.logA / 2) c := (((hlb L hL).2 z w).2 _ _ _ h).1 _ _ (by linarith [logNonneg_7 hL]) le_rfl
  have hl₂ : L.Lift z' w' (cardIffValEq o') (L.S.κ * D' + c' * L.logA + L.logA / 2) c' := (((hlb L hL).2 z' w').2 _ _ _ h').1 _ _ (by linarith [logNonneg_7 hL]) le_rfl
  have e : L.S.κ * D + c * L.logA + L.logA / 2 + (L.S.κ * D' + c' * L.logA + L.logA / 2) = L.S.κ * (D + D') + ((c + c' + 1 : ℕ) : ℝ) * L.logA := by
    push_cast
    ring
  have hok' := hok
  rw [← e, ← elimAux_119 o o'] at hok'
  have hsum := hls L hL z z' w w' _ _ _ _ c c' (by linarith [mulReal c hc])
    (by linarith [mulReal c' hc']) hok' hl₁ hl₂
  rw [e, elimAux_119 o o'] at hsum
  refine (((hlb L hL).2 _ _).2 _ _ _ hsum).1 _ _ ?_ (by omega) Z hZImpl
  push_cast
  linarith [logNonneg_7 hL]
/-- 由 hmkAux 推出 CardCondCond_12。 -/ theorem sumBoundUnfold : CardCondCond_12 := by
  intro hmkAux _ hb hf hlb hls algebraMapAdjoinRoot sumBound A n L hL 𝒜 σ _ _ _ _ z w o D c
  exact ⟨unfoldAux_17 hlb hL, fun h => ⟨fun _ _ hD hc => unfoldHc hlb hL h hD hc, unfoldLeSucc hlb hL h,
    fun g ho hdetAux diffExp hg hz hN => matrixAux_570 hmkAux hb sumBound hL h g ho hdetAux diffExp hg hz hN, fun f hf' ho => unfoldAux_15 hlb hL h f hf' ho,
    fun f w' hf' hw hz hN ho hs => arithmeticUnfold_2 hb hf algebraMapAdjoinRoot hL h f w' hf' hw hz hN ho hs, fun _ _ _ _ _ hok h' => elimAux_100 hlb hls hL h h' hok⟩⟩
end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
end
end

section -- P.M93118
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
open APF NumberField
variable {A : SmMask} {n : ℕ} {L : LiftData A n}
/-- 用线性估计证明 0 ≤ L.κ₁ 等条件。 -/ private theorem lamNonneg_4 (hN : L.FieldEqSubmatrixCond) : 0 ≤ L.κ₁ ∧ L.κ₁ ≤ (L.S.lam : ℝ) ^ 2 / 2 := by
  have hU : (100 : ℝ) ≤ L.U := by exact_mod_cast hN.arithmeticAllDegreesFormLe.1
  have hl : 0 ≤ (L.S.lam : ℝ) ^ 2 := by positivity
  have hk := hN.lam.2.2
  have h1 : (L.S.lam : ℝ) ^ 2 / L.U ≤ (L.S.lam : ℝ) ^ 2 / 100 := div_le_div_of_nonneg_left hl (by norm_num) hU
  unfold LiftData.κ₁
  exact ⟨add_nonneg L.S.hValueNonneg_3 (by positivity), by linarith⟩
/-- 利用单调性证明 0 ≤ L.h 等条件。 -/ private theorem topNonneg (hN : L.FieldEqSubmatrixCond) :
    0 ≤ L.h ∧ n * L.κ₁ * (3 * L.x + 1) ≤ L.h ∧ 2 * (n * L.κ₁ * (2 * L.J) + L.h) ≤ L.top := by
  obtain ⟨hk0Aux, hk1Aux⟩ := lamNonneg_4 hN
  have hU : (100 : ℝ) ≤ L.U := by exact_mod_cast hN.arithmeticAllDegreesFormLe.1
  have hn : (10 : ℝ) * n ≤ L.U := by exact_mod_cast hN.arithmeticAllDegreesFormLe.2.2
  have hx : (L.U : ℝ) ≤ L.x := hN.size.2.2.2
  have hH : 1 ≤ L.H := hN.size.2.2.1
  have extAux : (1 : ℝ) ≤ L.U := by linarith
  have hl : 0 ≤ (L.S.lam : ℝ) ^ 2 := by positivity
  have hNormLeExp : (0 : ℝ) < (L.U : ℝ) ^ 3 := by positivity
  have hxJ : (L.U : ℝ) ^ 4 * L.x ≤ L.J :=
    calc (L.U : ℝ) ^ 4 * L.x ≤ (L.U : ℝ) ^ 36 * (L.H + L.x) := mul_le_mul (pow_le_pow_right₀ extAux (by norm_num)) (by linarith) (by linarith)
            (by positivity)
      _ ≤ L.J := hN.size.1
  have hJA : 0 ≤ L.J := le_trans (mul_nonneg (by positivity) (by linarith)) hxJ
  have hx0 : 0 ≤ L.x := by linarith
  have listHeightLog : 0 ≤ L.h := by
    unfold LiftData.h
    exact div_nonneg (mul_nonneg hl hJA) (by positivity)
  refine ⟨listHeightLog, ?_, ?_⟩
  · unfold LiftData.h
    rw [le_div_iff₀ hNormLeExp]
    calc n * L.κ₁ * (3 * L.x + 1) * (L.U : ℝ) ^ 3
        ≤ (L.U / 10) * ((L.S.lam : ℝ) ^ 2 / 2) * (4 * L.x) * (L.U : ℝ) ^ 3 := by
          gcongr <;> linarith
      _ = (L.S.lam : ℝ) ^ 2 * ((L.U : ℝ) ^ 4 * L.x) / 5 := by ring
      _ ≤ (L.S.lam : ℝ) ^ 2 * ((L.U : ℝ) ^ 4 * L.x) := div_le_self (mul_nonneg hl (mul_nonneg (by positivity) hx0)) (by norm_num)
      _ ≤ (L.S.lam : ℝ) ^ 2 * L.J := mul_le_mul_of_nonneg_left hxJ hl
  · have hh1Impl : L.h ≤ (L.S.lam : ℝ) ^ 2 * L.J := by
      unfold LiftData.h
      exact div_le_self (by positivity) (one_le_pow₀ extAux)
    have h2 : n * L.κ₁ * (2 * L.J) ≤ L.U * (L.S.lam : ℝ) ^ 2 * L.J / 10 :=
      calc n * L.κ₁ * (2 * L.J) ≤ (L.U / 10) * ((L.S.lam : ℝ) ^ 2 / 2) * (2 * L.J) := by
            gcongr
            linarith
        _ = L.U * (L.S.lam : ℝ) ^ 2 * L.J / 10 := by ring
    have h3 : 0 ≤ (L.S.lam : ℝ) ^ 2 * L.J * (4 / 5 * L.U - 2) := mul_nonneg (mul_nonneg hl hJA) (by linarith)
    unfold LiftData.top
    nlinarith
/-- 逐步推得 1 ≤ LiftData.finInf z 等条件。 -/ private theorem oneLeFinInf {z : ℝ} (hz : 0 ≤ z) :
    1 ≤ LiftData.finInf z ∧ Real.log (LiftData.finInf z) ≤ z / 2 ∧ z / 2 ≤ Real.log (LiftData.finInf z) + 1 ∧ 0 ≤ Real.log (LiftData.finInf z) ∧ (LiftData.finInf z : ℝ) ≤ Real.exp (z / 2) := by
  have hy : (1 : ℝ) ≤ Real.exp (z / 2) := Real.one_le_exp (by linarith)
  have hu : 1 ≤ LiftData.finInf z := Nat.le_floor (by simpa using hy)
  have hu' : (1 : ℝ) ≤ LiftData.finInf z := by exact_mod_cast hu
  have hle : (LiftData.finInf z : ℝ) ≤ Real.exp (z / 2) := Nat.floor_le (Real.exp_pos _).le
  have hlt : Real.exp (z / 2) < LiftData.finInf z + 1 := Nat.lt_floor_add_one _
  refine ⟨hu, ?_, ?_, Real.log_nonneg hu', hle⟩
  · calc Real.log (LiftData.finInf z) ≤ Real.log (Real.exp (z / 2)) := Real.log_le_log (by linarith) hle
      _ = z / 2 := Real.log_exp _
  · have h2 : Real.exp (z / 2) ≤ 2 * LiftData.finInf z := by linarith
    have h3 := Real.log_le_log (Real.exp_pos _) h2
    rw [Real.log_exp, Real.log_mul (by norm_num) (by positivity)] at h3
    linarith [Real.log_two_lt_d9]
/-- 改写后证明矩阵的等式。 -/ private theorem unfoldLinearIndependentUniqueIffGtForHeight2 (P : A.PrA) : MatrixCond_2 P (fun _ _ : Unit => (1 : A.psIdl)) := by
  unfold MatrixCond_2 IsFrame
  rw [linearIndependent_unique_iff]
  intro h
  have := congrFun h ()
  simp at this
/-- 利用单调性证明 L.SrLam z a D c。 -/ private theorem logAux_31ForHeight1 (hN : L.FieldEqSubmatrixCond) {𝒜 σ : Type} [Fintype 𝒜] [Fintype σ]
    (z : 𝒜 → ℝ) (a : σ × Fin n → ℝ≥0) (D : ℝ) (c : ℕ) (hcard : Fintype.card 𝒜 ≤ L.N)
    (hbig : ∀ α, L.x ≤ z α) (ha : ∀ q, a q ≤ 1) (hσ : Fintype.card σ ≤ 2) (hD : 2 * D ≤ L.top)
    (hc : c ≤ L.U) : L.SrLam z a D c := by
  have hn : (10 : ℝ) * n ≤ L.U := by exact_mod_cast hN.arithmeticAllDegreesFormLe.2.2
  have hσ' : (Fintype.card σ : ℝ) ≤ 2 := by exact_mod_cast hσ
  refine ⟨hcard, hbig, ?_, hD, hc⟩
  calc ∑ q, (a q : ℝ) ≤ ∑ _q : σ × Fin n, (1 : ℝ) := Finset.sum_le_sum fun q _ => by exact_mod_cast ha q
    _ = Fintype.card σ * n := by simp [Fintype.card_prod]
    _ ≤ 2 * n := by gcongr
    _ ≤ L.U := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
/-- 分情况证明 arithmeticAllDegreesForm_4 j q ≤ 1。 -/ private theorem oneBound_200 {j : Fin n} (q : Bool × Fin n) : arithmeticAllDegreesForm_4 j q ≤ 1 := by
  unfold arithmeticAllDegreesForm_4
  split_ifs <;> simp
/-- 用多项式估计证明商的比较关系。 -/ private theorem addLeTop_2 {κ x z l h N top J j : ℝ} (hk : 0 ≤ κ) (hj : 0 ≤ j) (hAddLeN : j + 1 ≤ N)
    (hx : 0 ≤ x) (hl₁ : l ≤ z / 2) (hl₂ : z / 2 ≤ l + 1) (hz : 0 ≤ z) (hzJ : z ≤ 2 * J)
    (hh : N * κ * (3 * x + 1) ≤ h) (htop : 2 * (N * κ * (2 * J) + h) ≤ top) : (j + 1) * κ * (z / 2 + 3 * x) + j * κ * (z - l) + κ * l ≤ (j + 1) * κ * z + h ∧
      2 * ((j + 1) * κ * (z / 2 + 3 * x) + j * κ * (z - l) + κ * l) ≤ top := by
  have ht : -j ≤ (1 - j) * (z / 2 - l) := by
    nlinarith [mul_nonneg hj (show 0 ≤ 1 - (z / 2 - l) by linarith)]
  have h4 : κ * ((j + 1) * (3 * x + 1)) ≤ N * κ * (3 * x + 1) := by
    have := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hAddLeN (by linarith : (0 : ℝ) ≤ 3 * x + 1)) hk
    linarith
  have h5 := mul_le_mul_of_nonneg_left (show -j - 3 * x * (j + 1) ≤ (1 - j) * (z / 2 - l) - 3 * x * (j + 1) by linarith) hk
  have h6Aux : (j + 1) * κ * z ≤ N * κ * (2 * J) := by
    have := mul_le_mul hAddLeN hzJ hz (by linarith)
    nlinarith
  constructor <;> nlinarith
/-- 逐点验证和的等式。 -/ private theorem liftGtCond (cardFinset_3 : BaseLiftCond) (hclosedAux : BddDeg) (hN : L.FieldEqSubmatrixCond) {𝒜 : Type}
    [Fintype 𝒜] [DecidableEq 𝒜] (realAux_2 hLeSupOfLeLeftEq : 𝒜 → ℝ) (w : 𝒜 → A.psIdl) (j : Fin n) (D D' : ℝ) (c c' : ℕ)
    (hD : 0 ≤ D) (hD' : 0 ≤ D') (hok : L.SrLam (Sum.elim realAux_2 hLeSupOfLeLeftEq) (inlInr_5 (Pi.single ((), j) 1)
      fun q : Unit × Fin n => if (q.2 : ℕ) + 1 = j then 1 else 0) (D + D') (c + c'))
    (hX : L.Lift realAux_2 (fun _ : Unit => w) (Pi.single ((), j) 1) D c)
    (hY : L.Lift hLeSupOfLeLeftEq (fun _ : Unit => w) (fun q => if (q.2 : ℕ) + 1 = j then 1 else 0) D' c') :
    L.Lift (Sum.elim realAux_2 hLeSupOfLeLeftEq) (fun b => cond b (Sum.elim 0 w) (Sum.elim w 0)) (arithmeticAllDegreesForm_4 j)
      (D + D') (c + c' + 1) := by
  have hS := hclosedAux L hN realAux_2 hLeSupOfLeLeftEq (fun _ : Unit => w) (fun _ : Unit => w) _ _ D D' c c' hD hD' hok hX hY
  have h1 := (((cardFinset_3 L hN).2 (Sum.elim realAux_2 hLeSupOfLeLeftEq) _).2 _ _ _ hS).2.1
    (fun b : Bool => cond b (Sum.inr ()) (Sum.inl ()))
    (by intro a b h; cases a <;> cases b <;> simp_all)
    (by rintro ⟨(⟨⟩ | ⟨⟩), k⟩ h; exacts [(h ⟨false, rfl⟩).elim, (h ⟨true, rfl⟩).elim])
  convert h1 using 1
  · funext b l
    cases b <;> cases l <;> rfl
  · funext ⟨b, k⟩
    cases b <;> simp [inlInr_5, arithmeticAllDegreesForm_4, Pi.single_apply]
/-- 分情况证明和的等式。 -/ private theorem liftGtElim (cardFinset_3 : BaseLiftCond) (cardCond_66 : CardCond_9) (hN : L.FieldEqSubmatrixCond)
    {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] (realAux_2 hLeSupOfLeLeftEq : 𝒜 → ℝ) (w : 𝒜 → A.psIdl) (i₀ : 𝒜)
    (hw : w i₀ = 1) (j : Fin n) (u : ℕ) (D : ℝ) (c : ℕ) (hok : L.SrLam (Sum.elim realAux_2 hLeSupOfLeLeftEq)
      (fun q : (Unit ⊕ Unit) × Fin n =>
        arithmeticAllDegreesForm_4 j (Sum.elim (fun _ => false) (fun _ => true) q.1, q.2)) D c)
    (hX : (u : ℝ) * Real.exp (3 * L.x) ≤ Real.exp (realAux_2 i₀))
    (hY : Real.exp (3 * L.x) ≤ Real.exp (hLeSupOfLeLeftEq i₀))
    (h : L.Lift (Sum.elim realAux_2 hLeSupOfLeLeftEq)
      (fun b => cond b (Sum.elim 0 w) (Sum.elim w fun l => (u : A.psIdl) * w l)) (arithmeticAllDegreesForm_4 j) D c) :
    L.Lift (Sum.elim realAux_2 hLeSupOfLeLeftEq) (fun _ : Unit => Sum.elim w fun l => (u : A.psIdl) * w l)
      (fun q => arithmeticAllDegreesForm_4 j (false, q.2)) D (c + 1) := by
  have h1 := (((cardFinset_3 L hN).2 (Sum.elim realAux_2 hLeSupOfLeLeftEq) _).2 _ _ _ h).2.1
    (Sum.elim (fun _ => false) (fun _ => true) : Unit ⊕ Unit → Bool)
    (by rintro (⟨⟩ | ⟨⟩) (⟨⟩ | ⟨⟩) h <;> simp_all)
    (by rintro ⟨b, k⟩ h; cases b; exacts [(h ⟨.inl (), rfl⟩).elim, (h ⟨.inr (), rfl⟩).elim])
  have e1 : ((fun b => cond b (Sum.elim (0 : 𝒜 → A.psIdl) w) (Sum.elim w fun l => (u : A.psIdl) * w l)) ∘ (Sum.elim (fun _ => false) (fun _ => true) : Unit ⊕ Unit → Bool)) =
      Sum.elim (fun _ : Unit => Sum.elim w fun l => (u : A.psIdl) * w l)
        (fun _ : Unit => Sum.elim (0 : 𝒜 → A.psIdl) w) := by
    funext q
    rcases q with ⟨⟩ | ⟨⟩ <;> rfl
  rw [e1] at h1
  have hdetAux : (Matrix.of fun β β' : Unit => natDeg (fun _ : Unit => Sum.elim (0 : 𝒜 → A.psIdl) w) β
      (Sum.elim (Pi.single i₀ (-(u : ℤ))) (Pi.single i₀ 1))).det = 1 := by
    rw [Matrix.det_unique]
    simp [natDeg, Fintype.sum_sum_type, Pi.single_apply, hw]
  refine cardCond_66 L hN (Sum.elim realAux_2 hLeSupOfLeLeftEq) (fun _ : Unit => Sum.elim w fun l => (u : A.psIdl) * w l)
    (fun _ : Unit => Sum.elim 0 w) (fun q : (Unit ⊕ Unit) × Fin n =>
      arithmeticAllDegreesForm_4 j (Sum.elim (fun _ => false) (fun _ => true) q.1, q.2))
    (fun _ => Sum.elim (Pi.single i₀ (-(u : ℤ))) (Pi.single i₀ 1))
    D c hok ?_ ?_ (by rw [hdetAux]; exact one_ne_zero) ?_ ?_ h1
  · simpa using le_trans (by norm_num) hN.arithmeticAllDegreesFormLe.1
  · intro α β
    simp [natDeg, Fintype.sum_sum_type, Pi.single_apply, hw]
  · rw [hdetAux]
    simp only [logNorm, intHt, map_one, Int.cast_one, abs_one, max_self, Real.log_one, zero_div]
    positivity
  · rintro - (l | l) <;> by_cases hl : l = i₀
    · subst hl
      simpa using hX
    · simp [hl, (Real.exp_pos _).le]
    · subst hl
      simpa using hY
    · simp [hl, (Real.exp_pos _).le]
/-- 分情况证明条件 CardCondCond_9。 -/ theorem leTransSize : CardCondCond_9 := by
  intro cardFinset_3 hclosedAux coreAux_99 cardCond_66 lamAux_120 A n L hN z j c c' hN2 hz hzJ hcc hX hY
  have hx : (100 : ℝ) ≤ L.x := le_trans (by exact_mod_cast hN.arithmeticAllDegreesFormLe.1) hN.size.2.2.2
  have hz0Aux : 0 ≤ z := by linarith
  obtain ⟨hu1, hLam_19, hLam_26, hValueNonneg_92, maxAux_112⟩ := oneLeFinInf hz0Aux
  -- 用 u 代表上式，随后只需处理这个新变量。
  generalize LiftData.finInf z = u at hY hu1 hLam_19 hLam_26 hValueNonneg_92 maxAux_112
  obtain ⟨hk0Aux, -⟩ := lamNonneg_4 hN
  obtain ⟨listHeightLog, hh1Impl, hh2Impl⟩ := topNonneg hN
  have hcard : Fintype.card (Unit ⊕ Unit) ≤ L.N := by simpa using hN2
  have hjn : ((j : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast j.isLt
  have hj0 : (0 : ℝ) ≤ (j : ℕ) := Nat.cast_nonneg _
  obtain ⟨hmainA, htop⟩ := addLeTop_2 hk0Aux hj0 hjn (by linarith) hLam_19 hLam_26 hz0Aux hzJ hh1Impl hh2Impl
  have hD0 : 0 ≤ (((j : ℕ) : ℝ) + 1) * L.κ₁ * (z / 2 + 3 * L.x) := by positivity
  have hValueNonneg_52 : 0 ≤ ((j : ℕ) : ℝ) * L.κ₁ * (z - Real.log u) := mul_nonneg (mul_nonneg hj0 hk0Aux) (by linarith)
  have hlk : 0 ≤ L.κ₁ * Real.log u := mul_nonneg hk0Aux hValueNonneg_92
  have log161 : L.Lift (fun _ : Unit => z - Real.log u) (fun _ _ : Unit => (1 : A.psIdl))
      (fun q => if (q.2 : ℕ) + 1 = j then 1 else 0) (((j : ℕ) : ℝ) * L.κ₁ * (z - Real.log u))
      c' := by
    rcases Nat.eq_zero_or_pos (j : ℕ) with hj | hj
    · have h0 := ((cardFinset_3 L hN).2 (fun _ : Unit => z - Real.log u)
        (fun _ _ : Unit => (1 : A.psIdl))).1 unfoldLinearIndependentUniqueIffGtForHeight2
      have ha : (fun q : Unit × Fin n => if (q.2 : ℕ) + 1 = j then (1 : ℝ≥0) else 0) = 0 := by
        funext q
        simp [hj]
      rw [ha]
      refine (((cardFinset_3 L hN).2 _ _).2 0 0 0 h0).1 _ c' ?_ (Nat.zero_le _)
      simp only [hj]
      push_cast
      nlinarith
    · obtain ⟨i, hi⟩ : ∃ i : Fin n, (i : ℕ) + 1 = j := ⟨⟨j - 1, by omega⟩, by simp; omega⟩
      have h1 := hY i hi
      convert h1 using 1
      · funext ⟨_, k⟩
        rw [← hi]
        simp [Pi.single_apply, Fin.ext_iff]
      · rw [← hi]
        push_cast
        ring
  have hbig : ∀ α, L.x ≤ Sum.elim (fun _ : Unit => z / 2 + 3 * L.x)
      (fun _ : Unit => z - Real.log u) α := by
    rintro (_ | _) <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> linarith
  have hB := liftGtCond cardFinset_3 hclosedAux hN _ _ (fun _ : Unit => (1 : A.psIdl)) j _ _ c c' hD0 hValueNonneg_52
    (logAux_31ForHeight1 hN _ _ _ _ hcard hbig (by
      rintro ⟨(_ | _), k⟩ <;> simp only [inlInr_5, Pi.single_apply] <;> split_ifs <;> simp)
      (by simp) (by linarith) (by omega)) hX log161
  have depAux_133 := coreAux_99 L hN _ _ (fun _ : Unit => (1 : A.psIdl)) j u _ (c + c' + 1)
    (logAux_31ForHeight1 hN _ _ _ _ hcard hbig oneBound_200 (by simp) (by linarith) (by omega))
    (fun _ => by linarith) (by omega) (by linarith) hB
  have isLtAux_6 := liftGtElim cardFinset_3 cardCond_66 hN _ _ (fun _ : Unit => (1 : A.psIdl)) () rfl j u _
    (c + c' + 1 + 1) (logAux_31ForHeight1 hN _ _ _ _ hcard hbig (fun q => oneBound_200 _) (by simp)
      (by linarith) (by omega))
    (calc (u : ℝ) * Real.exp (3 * L.x) ≤ Real.exp (z / 2) * Real.exp (3 * L.x) := by gcongr
      _ = Real.exp (z / 2 + 3 * L.x) := (Real.exp_add _ _).symm)
    (Real.exp_le_exp.2 (by linarith)) depAux_133
  have hAsIdealIff := lamAux_120 L hN (fun _ : Unit => z) _ (fun _ : Unit => (1 : A.psIdl)) _ u _
    (c + c' + 1 + 1 + 1)
    (logAux_31ForHeight1 hN _ _ _ _ hcard hbig (fun q => oneBound_200 _) (by simp) (by linarith) (by omega))
    (by omega) (fun _ => ⟨by linarith, by linarith⟩) isLtAux_6
  have hfin := (((cardFinset_3 L hN).2 _ _).2 _ _ _ hAsIdealIff).1 (((j : ℕ) + 1) * L.κ₁ * z) (c + c' + 5)
    (by push_cast; linarith) (by omega)
  convert hfin using 1
  funext ⟨_, k⟩
  simp [arithmeticAllDegreesForm_4, Pi.single_apply]
end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
end
end

section -- P.M15781
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
open APF APF.Ultralimits NumberField modularCard
open Arithmetic.E (sm16 LocMes)
variable {A : SmMask} {n : ℕ}
/-- 化简后得到 S.SmBd Z w a y e' p' m'。 -/ private theorem monoAux_23 (parAux_21 : NumFieldCond_3) (lamAux_85 : SubmodDecCond) (S : SubRead A n) {𝒜 σ : Type}
    [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] {Z : 𝒜 → sm16} {w : σ → 𝒜 → A.psIdl}
    {a : σ × Fin n → ℝ≥0} {y : A.M.F} {e p m e' p' m' : ℝ} (h : S.SmBd Z w a y e p m)
    (he : e ≤ e') (hp : p' ≤ p) (hm : m ≤ m') : S.SmBd Z w a y e' p' m' := by
  classical
  exact (parAux_21 S).mono h hm fun P hP hR =>
    (lamAux_85 S P Z w a y e p hP hR).opTgt y e' p' (by simpa using he) hp
/-- 逐步推得 A.FamInter R D' y。 -/ private theorem arithmeticAllDegreesForm_63 {R : ℕ} {D D' : ℝ} {y : A.M.F} (h : A.FamInter R D y) (hD : D ≤ D') :
    A.FamInter R D' y := ⟨h.1, h.2.1, h.2.2.trans hD⟩
/-- 清除分母后证明 c * (l / u ^ 5) ≤ l / q ^ 90。 -/ private theorem powBoundAux_555 {q u l c : ℝ} (hq : 1 ≤ q) (hu : q ^ 100 ≤ u) (hl : 0 ≤ l)
    (hc : c ≤ u) : c * (l / u ^ 5) ≤ l / q ^ 90 := by
  have hu1 : 1 ≤ u := (one_le_pow₀ hq).trans hu
  have hu0 : 0 < u := one_pos.trans_le hu1
  have hLogBound_46 : q ^ 90 ≤ u ^ 4 := ((pow_le_pow_right₀ hq (by norm_num)).trans hu).trans (le_self_pow₀ hu1 (by norm_num))
  calc c * (l / u ^ 5) ≤ u * (l / u ^ 5) := mul_le_mul_of_nonneg_right hc (by positivity)
    _ = l / u ^ 4 := by field_simp
    _ ≤ l / q ^ 90 := div_le_div_of_nonneg_left hl (by positivity) hLogBound_46
/-- 利用单调性证明 c * J ^ (11 / 2 : ℝ) ≤ J ^ 6 / q ^ 20。 -/ private theorem powBoundAux_875 {q u J c : ℝ} (hq : 1 ≤ q) (hu : q ^ 100 ≤ u) (hJA : u ^ 36 ≤ J)
    (hc : c ≤ u) : c * J ^ (11 / 2 : ℝ) ≤ J ^ 6 / q ^ 20 := by
  have hu1 : 1 ≤ u := (one_le_pow₀ hq).trans hu
  have hJ0Aux : 0 < J := (one_le_pow₀ hu1).trans_lt' one_pos |>.trans_le hJA
  have hs : u * q ^ 20 ≤ J ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    calc u * q ^ 20 ≤ u * u := mul_le_mul_of_nonneg_left ((pow_le_pow_right₀ hq (by norm_num)).trans hu) (by linarith)
      _ ≤ √J := by
          refine Real.le_sqrt_of_sq_le ?_
          calc (u * u) ^ 2 = u ^ 4 := by ring
            _ ≤ u ^ 36 := pow_le_pow_right₀ hu1 (by norm_num)
            _ ≤ J := hJA
  rw [le_div_iff₀ (by positivity)]
  calc c * J ^ (11 / 2 : ℝ) * q ^ 20 ≤ u * J ^ (11 / 2 : ℝ) * q ^ 20 := by gcongr
    _ = u * q ^ 20 * J ^ (11 / 2 : ℝ) := by ring
    _ ≤ J ^ (1 / 2 : ℝ) * J ^ (11 / 2 : ℝ) := by gcongr
    _ = J ^ 6 := by
      rw [← Real.rpow_add hJ0Aux, show (1 / 2 : ℝ) + 11 / 2 = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
/-- 用反证法证明 t ^ 49 ≤ J。 -/ private theorem powLeJ {u t l J : ℝ} (hu : 1 ≤ u) (ht : u ^ 60 ≤ t) (hl : t ^ 20 ≤ l)
    (hJA : l * t ^ 29 ≤ J ^ (1 / 10 : ℝ)) (hJ0Aux : 0 ≤ J) : t ^ 49 ≤ J := by
  have ht1Aux : 1 ≤ t := (one_le_pow₀ hu).trans ht
  have hPowEqPowBound_2 : t ^ 49 ≤ J ^ (1 / 10 : ℝ) :=
    calc t ^ 49 = t ^ 20 * t ^ 29 := by ring
      _ ≤ l * t ^ 29 := by gcongr
      _ ≤ J ^ (1 / 10 : ℝ) := hJA
  have hJ1 : 1 ≤ J := by
    by_contra hlt
    have : J ^ (1 / 10 : ℝ) < 1 := Real.rpow_lt_one hJ0Aux (not_le.1 hlt) (by norm_num)
    linarith [one_le_pow₀ (n := 49) ht1Aux]
  calc t ^ 49 ≤ J ^ (1 / 10 : ℝ) := hPowEqPowBound_2
    _ ≤ J ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hJ1 (by norm_num)
    _ = J := Real.rpow_one J
/-- 以 U 为上界。 -/ private theorem powLeU_2 {Q V U n p r j : ℕ} (hq : 100 ≤ Q) (hj : j + 1 ≤ n) (hn : n ≤ Q)
    (hU : Q ^ 100 * V * ((p + 1) ^ n * (r + 1) ^ n) ≤ U) : (j + 1) * (35 * n * (6 * n * (p + 1) ^ n + 1) * (r + 1) ^ n) * V * Q ^ 95 ≤ U := by
  have hP1 : 1 ≤ (p + 1) ^ n := Nat.one_le_pow _ _ (by omega)
  have hn1 : 1 ≤ n := by omega
  have h7 : 6 * n * (p + 1) ^ n + 1 ≤ 7 * n * (p + 1) ^ n := by
    nlinarith [Nat.mul_le_mul hn1 hP1]
  have hQ : 245 * Q ^ 3 * Q ^ 95 ≤ Q ^ 100 :=
    calc 245 * Q ^ 3 * Q ^ 95 = 245 * Q ^ 98 := by ring
      _ ≤ Q ^ 2 * Q ^ 98 := by gcongr; nlinarith
      _ = Q ^ 100 := by ring
  calc (j + 1) * (35 * n * (6 * n * (p + 1) ^ n + 1) * (r + 1) ^ n) * V * Q ^ 95
      ≤ n * (35 * n * (7 * n * (p + 1) ^ n) * (r + 1) ^ n) * V * Q ^ 95 := by gcongr
    _ = 245 * n ^ 3 * Q ^ 95 * (V * ((p + 1) ^ n * (r + 1) ^ n)) := by ring
    _ ≤ 245 * Q ^ 3 * Q ^ 95 * (V * ((p + 1) ^ n * (r + 1) ^ n)) := by gcongr
    _ ≤ Q ^ 100 * (V * ((p + 1) ^ n * (r + 1) ^ n)) := by gcongr
    _ = Q ^ 100 * V * ((p + 1) ^ n * (r + 1) ^ n) := by ring
    _ ≤ U := hU
/-- 以 a * κ * z + l / q ^ 90 * l * J 为上界。 -/ private theorem powBoundAux_694 {q u v l J κ c X a z : ℝ} (hq : 100 ≤ q) (hu : 1 ≤ u)
    (hc : c * v * q ^ 95 ≤ u) (hc0 : 0 ≤ c) (hvAux : 0 ≤ v) (hJA : 0 ≤ J) (hValueNonneg_22 : 0 ≤ κ)
    (hκ : κ ≤ 2 / 5 * l ^ 2) (ha0 : 0 ≤ a) (ha : a ≤ q) (hX : X * q ^ 95 ≤ 3 * J) : κ * (a * (z + X)) + c * (l ^ 2 * (v * J) / u) + c * (l ^ 2 * (v * J) / u ^ 3) ≤ a * κ * z + l / q ^ 90 * l * J := by
  have hq0Aux : 0 < q := by linarith
  have hu0 : 0 < u := by linarith
  have hw : 0 ≤ l ^ 2 * J := by positivity
  have eqnsAux_3 : X ≤ 3 * J / q ^ 95 := by rw [le_div_iff₀ (by positivity)]; exact hX
  have h1 : κ * (a * X) ≤ 2 / 5 * l ^ 2 * (q * (3 * J / q ^ 95)) :=
    calc κ * (a * X) ≤ κ * (a * (3 * J / q ^ 95)) := by gcongr
      _ ≤ 2 / 5 * l ^ 2 * (q * (3 * J / q ^ 95)) := by gcongr
  have h3 : c * (l ^ 2 * (v * J) / u ^ 3) ≤ c * (l ^ 2 * (v * J) / u) := by
    gcongr
    exact le_self_pow₀ hu (by norm_num)
  have h2 : c * (l ^ 2 * (v * J) / u) ≤ l ^ 2 * J / q ^ 95 := by
    rw [mul_div_assoc', div_le_div_iff₀ hu0 (by positivity)]
    calc c * (l ^ 2 * (v * J)) * q ^ 95 = c * v * q ^ 95 * (l ^ 2 * J) := by ring
      _ ≤ u * (l ^ 2 * J) := mul_le_mul_of_nonneg_right hc hw
      _ = l ^ 2 * J * u := by ring
  have hPowEqLeSelfPow_4 : 6 / 5 * q + 2 ≤ q ^ 5 := by
    have : q ^ 2 ≤ q ^ 5 := pow_le_pow_right₀ (by linarith) (by norm_num)
    nlinarith
  have e1 : 2 / 5 * l ^ 2 * (q * (3 * J / q ^ 95)) + 2 * (l ^ 2 * J / q ^ 95) = l ^ 2 * J * (6 / 5 * q + 2) / q ^ 95 := by field_simp; ring
  have e2 : l / q ^ 90 * l * J = l ^ 2 * J * q ^ 5 / q ^ 95 := by field_simp
  have h4 : 2 / 5 * l ^ 2 * (q * (3 * J / q ^ 95)) + 2 * (l ^ 2 * J / q ^ 95) ≤ l / q ^ 90 * l * J := by
    rw [e1, e2]; gcongr
  nlinarith
/-- 逐点验证和的比较关系。 -/ private theorem singleSingleApply (j : Fin n) :
    (cardIffValEq (n := n) (fun _ : Unit => (j : ℕ) + 1) : Unit × Fin n → ℝ≥0) = Pi.single ((), j) 1 := by
  funext q
  obtain ⟨⟨⟩, i⟩ := q
  simp [cardIffValEq, Pi.single_apply, Fin.ext_iff]
set_option maxRecDepth 8192 in
/-- 分情况证明条件 ArithAllDegreesFormCond_46。 -/ theorem parAux_8 : ArithAllDegreesFormCond_46 := by
  intro parAux_21 cardFinset_4 lamAux_85 wittVector_117 logHt8 finrankAux_26 hScEqBy A n _ S _ _ Q V U p j₀ J t G Ω hP
  classical
  have hL := finrankAux_26 hP
  have hF := hScEqBy hP
  have hpb := logHt8 hP
  have hParEq_2 : 100 ≤ Q := hP.par.hLe_4.1
  have hNLeQ : n ≤ Q := hP.par.hLe_4.2.2.1
  have hParEq : 8 ≤ V := hP.par.hLe_4.2.2.2.1
  have hQV : Q ^ 100 * V ≤ U := hpb.2.2.2.1.1
  have hOneLeMul_4 : G.r + 1 ≤ U := hpb.2.2.2.1.2.1
  have hFinrankEq_8 : Ω.r ≤ U := hpb.2.2.2.1.2.2
  have hq : (100 : ℝ) ≤ Q := by exact_mod_cast hParEq_2
  have hq1Aux : (1 : ℝ) ≤ Q := by linarith
  have hV : (8 : ℝ) ≤ V := by exact_mod_cast hParEq
  have hU : (Q : ℝ) ^ 100 ≤ U := by
    have : Q ^ 100 ≤ U := le_trans (Nat.le_mul_of_pos_right _ (by omega)) hQV
    exact_mod_cast this
  have extAux : (1 : ℝ) ≤ U := (one_le_pow₀ hq1Aux).trans hU
  have hfg : 0 ≤ indicatorEq_3 A.F n := by unfold indicatorEq_3; positivity
  have hsum : (Q : ℝ) ^ 100 * indicatorEq_3 A.F n ≤ J := hP.par.size.2.2.2.2
  have hJ0Aux : 0 ≤ J := le_trans (mul_nonneg (by positivity) hfg) hsum
  have hPowEq_229 : t ^ 49 ≤ J := powLeJ extAux hP.par.hLe_4.2.2.2.2 hpb.1 hpb.2.1 hJ0Aux
  have hLeTransEq_19 : (100 : ℝ) ≤ t := (hq.trans ((le_self_pow₀ hq1Aux (by norm_num)).trans hU)).trans
      ((le_self_pow₀ extAux (by norm_num)).trans hP.par.hLe_4.2.2.2.2)
  have ht1Aux : (1 : ℝ) ≤ t := by linarith
  have hPowEq_237 : (U : ℝ) ^ 36 ≤ J :=
    calc (U : ℝ) ^ 36 ≤ (U : ℝ) ^ 60 := pow_le_pow_right₀ extAux (by norm_num)
      _ ≤ t := hP.par.hLe_4.2.2.2.2
      _ ≤ t ^ 49 := le_self_pow₀ ht1Aux (by norm_num)
      _ ≤ J := hPowEq_229
  have ht2Aux : 100 * t ^ 2 ≤ J :=
    calc 100 * t ^ 2 ≤ t * t ^ 2 := by gcongr
      _ = t ^ 3 := by ring
      _ ≤ t ^ 49 := pow_le_pow_right₀ ht1Aux (by norm_num)
      _ ≤ J := hPowEq_229
  have hValueNonneg_22 : 0 ≤ S.κ := le_trans (by positivity) hL.lam.2.1
  have hx0 : 0 ≤ Ω.x := (Real.log_nonneg (le_max_left _ _)).trans (Ω.le.1 ∅)
  have hIdealEqBy : 0 < J := lt_of_lt_of_le (by positivity) hPowEq_229
  refine ⟨fun b z j W hsize elimAux_171 => ?_, fun y z hy hz hx => ?_⟩
  · have hj : (j : ℕ) + 1 ≤ n := j.isLt
    have ha0 : (0 : ℝ) ≤ ((j : ℕ) : ℝ) + 1 := by positivity
    have fixAux_2 : ((j : ℕ) : ℝ) + 1 ≤ Q := by exact_mod_cast hj.trans hNLeQ
    have hz : t ^ 2 ≤ z ∧ z ≤ 2 * J ∧ (b = false → t ^ 2 + Ω.x ≤ z) := by
      obtain ⟨rfl, rfl⟩ | ⟨i, hi, hr, rfl⟩ : (b = true ∧ z = t ^ 2) ∨ ∃ i : ℕ, i ≤ Q ^ 13 + 1 ∧
          (b = false → ⌈2 * Ω.x / (J / (Q : ℝ) ^ 13)⌉₊ ≤ i) ∧ z = J / (Q : ℝ) ^ 12 + 3 * t ^ 2 + i * (J / (Q : ℝ) ^ 13) := hsize
      · exact ⟨le_rfl, by linarith, fun h => absurd h (by decide)⟩
      have hi' : (i : ℝ) ≤ (Q : ℝ) ^ 13 + 1 := by exact_mod_cast hi
      have hPowEqDivNonneg : J / (Q : ℝ) ^ 12 ≤ J / 100 := div_le_div_of_nonneg_left hJ0Aux (by norm_num) (hq.trans (le_self_pow₀ hq1Aux (by norm_num)))
      have hPowEq_257 : J / (Q : ℝ) ^ 13 ≤ J / 100 := div_le_div_of_nonneg_left hJ0Aux (by norm_num) (hq.trans (le_self_pow₀ hq1Aux (by norm_num)))
      have hIMemRange : (i : ℝ) * (J / (Q : ℝ) ^ 13) ≤ J + J / (Q : ℝ) ^ 13 :=
        calc (i : ℝ) * (J / (Q : ℝ) ^ 13) ≤ ((Q : ℝ) ^ 13 + 1) * (J / (Q : ℝ) ^ 13) := by gcongr
          _ = J + J / (Q : ℝ) ^ 13 := by field_simp
      have hi0Aux : 0 ≤ (i : ℝ) * (J / (Q : ℝ) ^ 13) := by positivity
      have h12 : 0 ≤ J / (Q : ℝ) ^ 12 := by positivity
      have ht0Aux := sq_nonneg t
      refine ⟨by linarith, by linarith, fun h => ?_⟩
      linarith [(div_le_iff₀ (by positivity)).1 (Nat.ceil_le.1 (hr h))]
    have hint : ∀ N : ℤ, |(N : ℝ)| ≤ 1 → varLocalHeight (N : 𝓞 A.F) ≤ 0 := fun N h =>
      (cardFinset_4 (F := A.F) 0 0).2.2.2.2.2.2.1 N 0 le_rfl (by rwa [Real.exp_zero])
    have honeA : varLocalHeight (1 : 𝓞 A.F) ≤ 0 := by simpa using hint 1 (by simp)
    have hzeroA : varLocalHeight (0 : 𝓞 A.F) ≤ 0 := by simpa using hint 0 (by simp)
    have mulLeAdd : ∀ I : Finset (Fin Ω.r), RedBaseCond n ((insertRangeSubmod S Q V U j₀ J t Ω).row b I) ∧
        max (t ^ 2) (z - if I = ∅ then 0 else Ω.x) + varLocalHeight ((insertRangeSubmod S Q V U j₀ J t Ω).row b I) ≤ z := by
      intro I
      by_cases hI : I = ∅
      · have e : (insertRangeSubmod S Q V U j₀ J t Ω).row b I = 1 := by
          subst hI
          cases b
          exacts [Ω.one, if_pos rfl]
        rw [e, if_pos hI, sub_zero, max_eq_right hz.1]
        exact ⟨Ω.one ▸ Ω.flat ∅, by linarith⟩
      rw [if_neg hI]
      cases b
      · have := max_le (le_sub_iff_add_le.2 (hz.2.2 rfl)) (le_refl (z - Ω.x))
        exact ⟨Ω.flat I, (add_le_add this (Ω.le.1 I)).trans_eq (sub_add_cancel _ _)⟩
      · have e : (insertRangeSubmod S Q V U j₀ J t Ω).row true I = 0 := if_neg hI
        rw [e]
        exact ⟨fun _ _ _ => ⟨0, by simp⟩, by linarith [max_le hz.1 (sub_le_self z hx0)]⟩
    have hcard : 2 ^ G.r + Fintype.card (Finset (Fin Ω.r)) + 2 ≤ (expLogFinrank S V U J t).N := by
      show _ ≤ 2 ^ (U + 2)
      have h1 : 2 ^ G.r ≤ 2 ^ U := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2 : 2 ^ Ω.r ≤ 2 ^ U := Nat.pow_le_pow_right (by norm_num) hFinrankEq_8
      have h3 : 2 ≤ 2 ^ U := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega : 1 ≤ U))
      rw [Fintype.card_finset, Fintype.card_fin, pow_add]
      omega
    set c : ℕ := ((j : ℕ) + 1) * (35 * n * (6 * n * (p + 1) ^ n + 1) * (G.r + 1) ^ n) with hCEqAdd
    have hS := wittVector_117 (expLogFinrank S V U J t) hL G _ hF ((insertRangeSubmod S Q V U j₀ J t Ω).row b)
      (fun I => max (t ^ 2) (z - if I = ∅ then 0 else Ω.x)) z ⟨∅, by cases b; exacts [Ω.one, if_pos rfl]⟩
      (fun I => (mulLeAdd I).1) (fun I => ⟨le_max_left _ _, (mulLeAdd I).2⟩) hcard
      (show _ ≤ (V : ℝ) * J by nlinarith [hz.2.1]) ((j : ℕ) + 1) hj
    unfold LiftData.CosDist at hS
    rw [singleSingleApply] at hS
    obtain ⟨y, hy1, hy2⟩ := hS W elimAux_171
    have cardAux_126 : c * V * Q ^ 95 ≤ U := powLeU_2 hParEq_2 hj hNLeQ (hP.par.count G.r G.r_le)
    have hcR : (c : ℝ) * V * (Q : ℝ) ^ 95 ≤ U := by exact_mod_cast cardAux_126
    have hcU : (c : ℝ) ≤ U := by
      have h1 : (1 : ℝ) ≤ V * (Q : ℝ) ^ 95 := one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ hq1Aux)
      have : (c : ℝ) ≤ c * V * (Q : ℝ) ^ 95 := by
        rw [mul_assoc]; exact le_mul_of_one_le_right (Nat.cast_nonneg _) h1
      linarith
    have hX : indicatorEq_3 A.F n * (Q : ℝ) ^ 95 ≤ 3 * J := by
      linarith [mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hq1Aux (show 95 ≤ 100 by norm_num)) hfg]
    refine ⟨y, arithmeticAllDegreesForm_63 hy1 ?_, monoAux_23 parAux_21 lamAux_85 S hy2 (powBoundAux_555 hq1Aux hU (NNReal.coe_nonneg _) hcU)
      le_rfl (powBoundAux_875 hq1Aux hU hPowEq_237 hcU)⟩
    have key := powBoundAux_694 (q := Q) (u := U) (v := V) (l := (S.lam : ℝ)) (J := J) (κ := S.κ) (c := c)
      (a := ((j : ℕ) : ℝ) + 1) (z := z) hq extAux hcR (Nat.cast_nonneg _) (Nat.cast_nonneg _) hJ0Aux hValueNonneg_22 hL.lam.2.2 ha0 fixAux_2 hX
    rw [Nat.cast_succ]
    exact key
  · obtain ⟨c, h1, h2, h3⟩ := Ω.hCEq y z hy hz hx
    refine ⟨c, h1, h2, fun I => (h3 I).trans (Real.exp_le_exp.2 ?_)⟩
    have h : logFinrank_5 A.F ≤ J / (Q : ℝ) ^ 13 := by
      have elimAux_170 : (Q : ℝ) ^ 13 ≤ t := ((pow_le_pow_right₀ hq1Aux (by norm_num)).trans hU).trans
        ((le_self_pow₀ extAux (by norm_num)).trans hP.par.hLe_4.2.2.2.2)
      rw [le_div_iff₀ (by positivity)]
      nlinarith [mul_le_mul hP.par.degree.2 elimAux_170 (by positivity) (by linarith)]
    exact sub_le_sub_right (add_le_add le_rfl h) _
end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
end
end

section -- P.M24753
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
open APF APF.Ultralimits RMA NumberField
/-- 给出 Ultralimits.eNNRealLeMetric n κ a 的上界。 -/ private theorem sumBound_57 {n : ℕ} {κ : ℝ} (hκ : 0 ≤ κ) (a : Fin n → ℝ≥0) :
    Ultralimits.eNNRealLeMetric n κ a ≤ n * κ * ∑ j, (a j : ℝ) := by
  unfold Ultralimits.eNNRealLeMetric
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have hj : ((j : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast j.isLt
  have ha : (0 : ℝ) ≤ a j := (a j).2
  nlinarith [mul_nonneg (mul_nonneg ha hκ) (sub_nonneg.2 hj)]
/-- 给出 ((W.filter fun P => P.1 ∈ B).card : ℝ) 的上界。 -/ private theorem filterLeCard_3 (sigma5 : NumFieldPrimesCond) {A : SmMask} (W : Finset A.PrA)
    (B : Finset Nat.Primes) : ((W.filter fun P => P.1 ∈ B).card : ℝ) ≤ B.card * A.dim := by
  classical
  have key : (W.filter fun P => P.1 ∈ B).card ≤ B.card * Module.finrank ℚ A.F := by
    have hmaps : ((W.filter fun P => P.1 ∈ B : Finset A.PrA) : Set A.PrA).MapsTo Sigma.fst B := fun P hP => (Finset.mem_filter.1 (Finset.mem_coe.1 hP)).2
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    calc ∑ q ∈ B, ((W.filter fun P => P.1 ∈ B).filter fun P => P.1 = q).card
        ≤ ∑ _q ∈ B, Module.finrank ℚ A.F := Finset.sum_le_sum fun q _ => ?_
      _ = B.card * Module.finrank ℚ A.F := by rw [Finset.sum_const, smul_eq_mul]
    have hinj : Function.Injective (Sigma.mk q : _ → A.PrA) := sigma_mk_injective
    refine le_trans (Finset.card_le_card (t := (W.preimage (Sigma.mk q)
      (hinj.injOn)).map ⟨Sigma.mk q, hinj⟩) ?_) ?_
    · rintro ⟨q', τ⟩ hx
      simp only [Finset.mem_filter] at hx
      obtain ⟨⟨hW, -⟩, rfl⟩ := hx
      exact Finset.mem_map_of_mem _ (Finset.mem_preimage.2 hW)
    · rw [Finset.card_map]
      exact (sigma5 A.F).1 q _
  unfold SmMask.dim
  exact_mod_cast key
/-- 给出 100 * Real.exp (-10 * t) 的上界。 -/ private theorem expLePow_11 {t J : ℝ} (hJA : 100 ≤ J) (hexpAux : Real.exp (-t) ≤ J⁻¹) :
    100 * Real.exp (-10 * t) ≤ J ^ (-1 / 3 : ℝ) := by
  have hIdealEqBy : 0 < J := by linarith
  have hInvNonnegEq_5 : 0 ≤ J⁻¹ := inv_nonneg.2 hIdealEqBy.le
  have hJi : J⁻¹ ≤ 1 / 100 := by
    rw [inv_eq_one_div]
    exact div_le_div_of_nonneg_left zero_le_one (by norm_num) hJA
  have e1 : Real.exp (-10 * t) = Real.exp (-t) ^ 10 := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have e2 : Real.exp (-t) ^ 10 ≤ J⁻¹ ^ 10 := pow_le_pow_left₀ (Real.exp_pos _).le hexpAux 10
  have e3A : 100 * J⁻¹ ^ 10 ≤ J⁻¹ :=
    calc 100 * J⁻¹ ^ 10 = 100 * (J⁻¹ * J⁻¹ ^ 9) := by ring
      _ ≤ 100 * (J⁻¹ * (1 / 100) ^ 9) := by gcongr
      _ ≤ J⁻¹ := by linarith
  have e4 : J⁻¹ ≤ J ^ (-1 / 3 : ℝ) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  rw [e1]
  linarith
/-- 用多项式估计证明 J ^ 5 ≤ J ^ (11 / 2 : ℝ) / 2。 -/ private theorem powBoundAux_120 {J : ℝ} (hJA : 4 ≤ J) : J ^ 5 ≤ J ^ (11 / 2 : ℝ) / 2 := by
  have hIdealEqBy : 0 < J := by linarith
  have hsJImpl : 2 ≤ √J := (Real.le_sqrt (by norm_num) hIdealEqBy.le).2 (by linarith)
  have e : J ^ (11 / 2 : ℝ) = J ^ 5 * √J := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_add hIdealEqBy]
    congr 1
    norm_num
  rw [e]
  nlinarith [pow_pos hIdealEqBy 5]
/-- 给出 4 / t ^ 3 + 2 / t ^ 4 + √(2 * n) / t ^ 2 的上界。 -/ private theorem numNonneg {t U n : ℝ} (hU : 100 ≤ U) (hMulLeU_2 : 10 * n ≤ U) (hUt : U ^ 60 ≤ t) :
    4 / t ^ 3 + 2 / t ^ 4 + √(2 * n) / t ^ 2 ≤ 1 / (2 * U ^ 5) := by
  have hInfinitePlaceEq_2 : 0 < U := by linarith
  have extAux : 1 ≤ U := by linarith
  have ht1Aux : 1 ≤ t := (one_le_pow₀ extAux).trans hUt
  have htposA : 0 < t := by linarith
  have hsq : √(2 * n) ≤ U := Real.sqrt_le_iff.2
      ⟨hInfinitePlaceEq_2.le, (show 2 * n ≤ U by linarith).trans (le_self_pow₀ extAux (by norm_num))⟩
  have e1 : 4 / t ^ 3 ≤ 4 / t := div_le_div_of_nonneg_left (by norm_num) htposA (le_self_pow₀ ht1Aux (by norm_num))
  have e2 : 2 / t ^ 4 ≤ 2 / t := div_le_div_of_nonneg_left (by norm_num) htposA (le_self_pow₀ ht1Aux (by norm_num))
  have e3A : √(2 * n) / t ^ 2 ≤ U / t := div_le_div₀ hInfinitePlaceEq_2.le hsq htposA (le_self_pow₀ ht1Aux (by norm_num))
  have hPowEqLeSelfPow_43 : (4 : ℝ) ≤ U ^ 54 := by linarith [le_self_pow₀ extAux (by norm_num : 54 ≠ 0)]
  have h5 : 0 < U ^ 5 := pow_pos hInfinitePlaceEq_2 5
  have f1 : (6 + U) * (2 * U ^ 5) ≤ 4 * U ^ 6 := by
    have e : U ^ 6 = U * U ^ 5 := by ring
    rw [e]
    nlinarith
  have f2 : 4 * U ^ 6 ≤ U ^ 60 :=
    calc 4 * U ^ 6 ≤ U ^ 54 * U ^ 6 := mul_le_mul_of_nonneg_right hPowEqLeSelfPow_43 (by positivity)
      _ = U ^ 60 := by ring
  have e4 : (6 + U) / t ≤ 1 / (2 * U ^ 5) := by
    rw [div_le_div_iff₀ htposA (by positivity)]
    linarith
  have e5 : 4 / t + 2 / t + U / t = (6 + U) / t := by ring
  linarith
/-- 给出 (1 + 3 / √t) * M + l ^ 2 * J / t ^ 13 的上界。 -/ private theorem exceptionalLeHt {t U n κ l J V z M : ℝ} (hU : 100 ≤ U) (hMulLeU_2 : 10 * n ≤ U) (hUt : U ≤ t)
    (hValueNonneg_22 : 0 ≤ κ) (hκ : κ ≤ 2 / 5 * l ^ 2) (hJA : 0 ≤ J) (hV : 1 ≤ V) (hz0Aux : 0 ≤ z)
    (hzUImpl : z ≤ V * J / U ^ 4) (hM : M ≤ n * κ * z) : (1 + 3 / √t) * M + l ^ 2 * J / t ^ 13 ≤ l ^ 2 * (V * J) / U ^ 3 / 2 := by
  have hInfinitePlaceEq_2 : 0 < U := by linarith
  have ht1Aux : 1 ≤ t := by linarith
  have htposA : 0 < t := by linarith
  have hVJ : l ^ 2 * J / t ^ 13 ≤ l ^ 2 * (V * J) / t ^ 13 := by
    gcongr
    nlinarith
  suffices h : (1 + 3 / √t) * M + l ^ 2 * (V * J) / t ^ 13 ≤ l ^ 2 * (V * J) / U ^ 3 / 2 by linarith
  have hJA : 0 ≤ V * J := by positivity
  set X : ℝ := l ^ 2 * (V * J) with hX
  have hClBallMem : 0 ≤ X := by positivity
  have hY0Aux : 0 ≤ X / U ^ 3 := by positivity
  have hNNRealEqBy : 3 ≤ √t := (Real.le_sqrt (by norm_num) htposA.le).2 (by linarith)
  have hLogEq_29 : 0 ≤ 1 + 3 / √t := by positivity
  have hfac : 1 + 3 / √t ≤ 2 := by
    have : 3 / √t ≤ 1 := (div_le_one (by linarith)).2 hNNRealEqBy
    linarith
  have hCoefBound : n * κ * z ≤ 1 / 25 * (X / U ^ 3) :=
    calc n * κ * z ≤ (U / 10 * (2 / 5 * l ^ 2)) * (V * J / U ^ 4) := mul_le_mul (mul_le_mul (by linarith) hκ hValueNonneg_22 (by positivity)) hzUImpl hz0Aux (by positivity)
      _ = 1 / 25 * (X / U ^ 3) := by rw [hX]; field_simp; ring
  have hLamEqZeroLe : 50 * U ^ 3 ≤ t ^ 13 :=
    calc 50 * U ^ 3 ≤ U * U ^ 3 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = U ^ 4 := by ring
      _ ≤ t ^ 4 := pow_le_pow_left₀ hInfinitePlaceEq_2.le hUt 4
      _ ≤ t ^ 13 := pow_le_pow_right₀ ht1Aux (by norm_num)
  have hMonomEq_2 : X / t ^ 13 ≤ 1 / 50 * (X / U ^ 3) :=
    calc X / t ^ 13 ≤ X / (50 * U ^ 3) := div_le_div_of_nonneg_left hClBallMem (by positivity) hLamEqZeroLe
      _ = 1 / 50 * (X / U ^ 3) := by ring
  have h1 : (1 + 3 / √t) * M ≤ (1 + 3 / √t) * (1 / 25 * (X / U ^ 3)) := mul_le_mul_of_nonneg_left (hM.trans hCoefBound) hLogEq_29
  have h2 : (1 + 3 / √t) * (1 / 25 * (X / U ^ 3)) ≤ 2 * (1 / 25 * (X / U ^ 3)) := mul_le_mul_of_nonneg_right hfac (by positivity)
  linarith
/-- 利用外延性证明条件 ArithAllDegreesFormCond_51。 -/ theorem dsimpPar : ArithAllDegreesFormCond_51 := by
  classical
  intro sigma5 realAux_89 logNonneg_4 A n S₀ S b C Q V U p j₀ J t G Ω hpre z hz j Z hZImpl
  dsimp only [expLogFinrank, LiftData.h, LiftData.ε]
  obtain ⟨-, -, hexpAux, ⟨hLogNonneg_6, -, -⟩, -, -, -, -, -, -, -, -⟩ := logNonneg_4 hpre
  obtain ⟨hzt, -, hzUImpl⟩ := (realAux_89 A.F n Q V U p j₀ J t G hpre.par).1 z hz
  obtain ⟨hParEq_2, -, hNLeQ, hParEq, hUt⟩ := hpre.par.hLe_4
  have mvPowerSeriesPderiv_2 : Q ^ 100 ≤ U := (Nat.le_mul_of_pos_right _ (by omega)).trans hLogNonneg_6
  have hMulLeU_2 : 10 * n ≤ U :=
    calc 10 * n ≤ Q * Q := Nat.mul_le_mul (by omega) hNLeQ
      _ = Q ^ 2 := (sq Q).symm
      _ ≤ Q ^ 100 := Nat.pow_le_pow_right (by omega) (by norm_num)
      _ ≤ U := mvPowerSeriesPderiv_2
  have hleA : Q ≤ Q ^ 100 := Nat.le_self_pow (by norm_num) Q
  have hSigma : (100 : ℝ) ≤ U := by exact_mod_cast (show 100 ≤ U by omega)
  have extAux : (1 : ℝ) ≤ U := by linarith
  have hMulEq_199 : 10 * (n : ℝ) ≤ U := by exact_mod_cast hMulLeU_2
  have hLeSelfPowEq_12 : (U : ℝ) ≤ t := (le_self_pow₀ extAux (by norm_num)).trans hUt
  have ht1Aux : (1 : ℝ) ≤ t := by linarith
  have hKW : E.WidthExpThry.max5 n * 530 ≠ 0 := by unfold E.WidthExpThry.max5; omega
  have htJ : t ≤ J := (le_self_pow₀ ht1Aux hKW).trans hpre.par.level.2.1
  have hSigma_2 : (100 : ℝ) ≤ J := by linarith
  have hIdealEqBy : (0 : ℝ) < J := by linarith
  set a : Unit × Fin n → ℝ≥0 := Pi.single ((), j) 1 with ha
  have hsum : ∑ x, (a x : ℝ) = 1 := by
    rw [← NNReal.coe_sum, ha, Finset.sum_pi_single']
    simp
  have hcnAux : (Fintype.card Unit : ℝ) * n ≤ t ^ 7 := by
    rw [Fintype.card_unit, Nat.cast_one, one_mul]
    exact (show (n : ℝ) ≤ t by linarith).trans (le_self_pow₀ ht1Aux (by norm_num))
  have hst : ∑ x, (a x : ℝ) ≤ t ^ 3 := by rw [hsum]; exact one_le_pow₀ ht1Aux
  have hSizesEq : z ∈ S₀.sizes := by rw [hpre.sizes]; exact hz
  obtain ⟨y₀, onePtD, cAux_3, -, hD, hunitAux_4⟩ := E.InlH.arithmeticArithFilter.2 S₀ b C J t Z (fun _ => z) 0 a hpre.num
    hpre.facBd (fun _ => ⟨hSizesEq, E.arithmeticElimInr.2.1 Z _ 0 hZImpl ()⟩) (Real.rpow_nonneg hIdealEqBy.le _) hcnAux hst
  obtain ⟨hHDBGt_2, hHDBGt, hD'⟩ := S.bGt.box.ext y₀ _ onePtD cAux_3
  have hlam : S.lam = S₀.lam := hpre.above.eq.2.2.2.1
  refine ⟨A.B.derivationAux_8 y₀, _, ⟨hHDBGt_2, hHDBGt, hD'.trans ?_⟩, ?_⟩
  · rw [hlam]
    have hz0Aux : 0 ≤ z := (sq_nonneg t).trans hzt
    have hENNRealGt : ∑ α : Unit, Ultralimits.eNNRealLeMetric n S₀.κ (fun j' => a (α, j')) * z ≤ n * S₀.κ * z := by
      rw [Fintype.sum_unique]
      have h1 : ∑ j', (a ((default : Unit), j') : ℝ) = 1 := by
        rw [← hsum, Fintype.sum_prod_type, Fintype.sum_unique fun x : Unit => ∑ y, (a (x, y) : ℝ)]
      have h2 := sumBound_57 S₀.hValueNonneg_3 (fun j' => a ((default : Unit), j'))
      rw [h1, mul_one] at h2
      exact mul_le_mul_of_nonneg_right h2 hz0Aux
    have hV1 : (1 : ℝ) ≤ V := by exact_mod_cast (show 1 ≤ V by omega)
    exact hD.trans (exceptionalLeHt hSigma hMulEq_199 hLeSelfPowEq_12 S₀.hValueNonneg_3
      (hpre.num.zilberHeights.2.1.trans hpre.num.zilberHeights.2.2.2) hIdealEqBy.le hV1 hz0Aux hzUImpl hENNRealGt)
  · obtain ⟨B, hBcard, hB⟩ := hunitAux_4
    refine ⟨S.W.filter fun P => P.1 ∈ B, ?_, fun P hP logHt8 => ⟨?_, fun H hH => ?_⟩⟩
    · have hdim : (0 : ℝ) ≤ A.dim := zero_le_one.trans A.one_le_dim
      calc ((S.W.filter fun P => P.1 ∈ B).card : ℝ) ≤ B.card * A.dim := filterLeCard_3 sigma5 S.W B
        _ ≤ J ^ 5 * A.dim := mul_le_mul_of_nonneg_right hBcard hdim
        _ ≤ J ^ (11 / 2 : ℝ) / 2 * A.dim := mul_le_mul_of_nonneg_right (powBoundAux_120 (by linarith)) hdim
    · unfold MatrixCond_2 IsFrame
      rw [linearIndependent_unique_iff]
      intro h
      have h1 := congrFun h ()
      simp at h1
    · have hP₀ : P.1 ∈ S₀.W := hpre.above.mem P hP
      have hMemInsertOfMemEq : P.1 ∉ B := fun h => logHt8 (Finset.mem_filter.2 ⟨hP, h⟩)
      have hZModCondEq : E.ZMod2 ((P.1 : ℕ) ^ n) Z H (J ^ (-1 / 3 : ℝ)) := ⟨hH.1, hH.2.trans (expLePow_11 hSigma_2 hexpAux)⟩
      have h1 : dist (A.A₀.reduceFil P.1 y₀) (S₀.ζ P.1 H a) ≤ S₀.lam * (4 * ∑ x, (a x : ℝ) / t ^ 3 + (1 + ∑ x, (a x : ℝ)) / t ^ 4) := hB P.1 hP₀ hMemInsertOfMemEq H hZModCondEq
      have h2 : dist (S₀.ζ' P.1 H a) (S₀.ζ P.1 H a) ≤ S₀.eXA * ∑ x, (a x : ℝ) := S₀.opTgt P.1 hP₀ H a hH.1
      have hptAux : S.mvPEqEval (fun _ _ => (1 : A.psIdl)) a P H = S₀.ζ' P.1 H a := by
        have hmat : (Matrix.of fun (_ : Unit) (_ : Unit) => P.2 (1 : A.psIdl)) = 1 := by
          ext
          simp
        rw [SubRead.mvPEqEval, hmat, (S.cont P hP).matNeZero.base H a hH.1, hpre.above.zeta]
      rw [SmMask.resEq_27, hptAux, hlam]
      have h1Impl : dist (A.A₀.reduceFil P.1 y₀) (S₀.ζ P.1 H a) ≤ S₀.lam * (4 / t ^ 3 + 2 / t ^ 4) := h1.trans_eq (by rw [← Finset.sum_div, hsum]; ring)
      rw [hsum, mul_one] at h2
      have hX : S₀.eXA ≤ √(2 * n) * S₀.lam / t ^ 2 := hpre.num.eXA.2
      have hL0Aux : (0 : ℝ) ≤ S₀.lam := S₀.lam.2
      have key := mul_le_mul_of_nonneg_left (numNonneg hSigma hMulEq_199 hUt) hL0Aux
      have e : (S₀.lam : ℝ) * (4 / t ^ 3 + 2 / t ^ 4 + √(2 * (n : ℝ)) / t ^ 2) = S₀.lam * (4 / t ^ 3 + 2 / t ^ 4) + √(2 * n) * S₀.lam / t ^ 2 := by ring
      have e' : (S₀.lam : ℝ) * (1 / (2 * (U : ℝ) ^ 5)) = S₀.lam / (U : ℝ) ^ 5 / 2 := by ring
      have h3 := dist_triangle (A.A₀.reduceFil P.1 y₀) (S₀.ζ P.1 H a) (S₀.ζ' P.1 H a)
      rw [dist_comm (S₀.ζ P.1 H a)] at h3
      linarith only [h1Impl, h2, hX, key, e, e', h3]
end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
end
end

section -- P.M87039
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
variable {A : SmMask} {n : ℕ} {L : LiftData A n}
/-- 用线性估计证明 L.x 为正。 -/ private theorem completionEqPos (hU : L.FieldEqSubmatrixCond) : 0 < L.x := by
  have h1 : (100 : ℝ) ≤ L.U := by exact_mod_cast hU.arithmeticAllDegreesFormLe.1
  linarith [hU.size.2.2.2]
/-- 用多项式估计证明 1 ≤ L.J。 -/ private theorem oneLeLam_4 (hU : L.FieldEqSubmatrixCond) : 1 ≤ L.J := by
  have h1 : (1 : ℝ) ≤ L.U := by exact_mod_cast le_trans (by norm_num) hU.arithmeticAllDegreesFormLe.1
  have h2 : (1 : ℝ) ≤ (L.U : ℝ) ^ 36 := one_le_pow₀ h1
  have h3 := hU.size.1
  have h4 := hU.size.2.2.1
  have h5 := completionEqPos hU
  nlinarith [mul_le_mul_of_nonneg_right h2 (by linarith : (0 : ℝ) ≤ L.H + L.x)]
/-- 用线性估计证明 L.logA 非负。 -/ private theorem logNonneg_7ForLogarithm2 (hU : L.FieldEqSubmatrixCond) : 0 ≤ L.logA := by
  unfold LiftData.logA
  exact div_nonneg (mul_nonneg (sq_nonneg _) (by linarith [oneLeLam_4 hU])) (Nat.cast_nonneg _)
/-- 逐步推得 L.SrLam z a (L.S.κ * D + k' * L.logA) k。 -/ private theorem logAux_31 (hU : L.FieldEqSubmatrixCond) {𝒜 σ : Type} [Fintype 𝒜] [Fintype σ] (z : 𝒜 → ℝ)
    (a : σ × Fin n → ℝ≥0) (D : ℝ) (k k' : ℕ) (hcard : Fintype.card 𝒜 ≤ L.N)
    (hbig : ∀ l, L.x ≤ z l) (ha : ∑ q, (a q : ℝ) ≤ L.U) (hD : 4 * D ≤ L.U * L.J) (hk : k ≤ L.U)
    (hk' : k' ≤ L.U) : L.SrLam z a (L.S.κ * D + k' * L.logA) k := by
  refine ⟨hcard, hbig, ha, ?_, hk⟩
  have hSigma : (100 : ℝ) ≤ L.U := by exact_mod_cast hU.arithmeticAllDegreesFormLe.1
  have hJA := oneLeLam_4 hU
  have hValueNonneg_22 : 0 ≤ L.S.κ := le_trans (by positivity) hU.lam.2.1
  have hκ := hU.lam.2.2
  have hLeRflEq : (k' : ℝ) ≤ L.U := by exact_mod_cast hk'
  have hl : (0 : ℝ) ≤ (L.S.lam : ℝ) ^ 2 * L.J := mul_nonneg (sq_nonneg _) (by linarith)
  have h1 : L.S.κ * D ≤ (L.S.lam : ℝ) ^ 2 * L.J * L.U / 10 := by
    rcases le_total D 0 with h | h
    · have h' : L.S.κ * D ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hValueNonneg_22 h
      have h'' : 0 ≤ (L.S.lam : ℝ) ^ 2 * L.J * L.U / 10 := by
        have := mul_nonneg hl (by linarith : (0 : ℝ) ≤ L.U)
        linarith
      linarith
    · have e1 : L.S.κ * D ≤ 2 / 5 * (L.S.lam : ℝ) ^ 2 * D := mul_le_mul_of_nonneg_right hκ h
      have e2 : (L.S.lam : ℝ) ^ 2 * (4 * D) ≤ (L.S.lam : ℝ) ^ 2 * (L.U * L.J) := mul_le_mul_of_nonneg_left hD (sq_nonneg _)
      nlinarith
  have h2 : k' * L.logA ≤ (L.S.lam : ℝ) ^ 2 * L.J := by
    unfold LiftData.logA
    have hInfinitePlaceEq_2 : (0 : ℝ) < L.U := by linarith
    calc (k' : ℝ) * ((L.S.lam : ℝ) ^ 2 * L.J / L.U)
        = (L.S.lam : ℝ) ^ 2 * L.J * (k' / L.U) := by ring
      _ ≤ (L.S.lam : ℝ) ^ 2 * L.J * 1 := mul_le_mul_of_nonneg_left (div_le_one_of_le₀ hLeRflEq hInfinitePlaceEq_2.le) hl
      _ = (L.S.lam : ℝ) ^ 2 * L.J := mul_one _
  unfold LiftData.top
  nlinarith [mul_le_mul_of_nonneg_left hSigma hl]
/-- 逐步推得和式的比较关系。 -/ private theorem cardLePow_24 (order : RankInjOnCond) {σ : Type} [Fintype σ] (o : σ → ℕ)
    (ho : ∀ α, o α ≤ n) (hs : ∑ α, o α ≤ L.U) : ∑ q, (cardIffValEq (n := n) o q : ℝ) ≤ L.U := by
  classical
  exact (order L.S o ho).2.1.trans (by exact_mod_cast hs)
/-- 改写后证明矩阵的等式。 -/ private theorem unfoldLinearIndependentUniqueIffGtForLogarithm1 (P : A.PrA) : MatrixCond_2 P (fun _ _ : Unit => (1 : A.psIdl)) := by
  unfold MatrixCond_2 IsFrame
  rw [linearIndependent_unique_iff]
  intro h
  have h1 := congrFun h ()
  simp at h1
/-- 分情况证明和的等式。 -/ private theorem singleAux_25 (j : Fin n) :
    cardIffValEq (n := n) (fun _ : Unit => (j : ℕ) + 1) = Pi.single ((), j) 1 := by
  funext q
  obtain ⟨u, i⟩ := q
  by_cases h : i = j
  · subst h
    simp [cardIffValEq]
  · have h' : (i : ℕ) ≠ j := fun e => h (Fin.ext e)
    simp [cardIffValEq, h', h]
/-- 用线性估计证明积的等式。 -/ private theorem mulGt_69 (basic : BaseLiftCond) (basicAux_2 : MatrixCondCond_2) (hU : L.FieldEqSubmatrixCond)
    (hB : L.Base (3 * L.x)) (m : ℕ) (hm : m ≤ n) : L.CosDist (fun _ : Unit => 3 * L.x) (fun _ _ : Unit => (1 : A.psIdl)) (fun _ => m) 0 1 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · have h0 := (basicAux_2 L hU (fun _ : Unit => 3 * L.x) (fun _ _ : Unit => (1 : A.psIdl)) (fun _ => 0) 0 0).1
        unfoldLinearIndependentUniqueIffGtForLogarithm1
    exact ((basicAux_2 L hU _ _ (fun _ => 0) 0 0).2 h0).1 0 1 le_rfl zero_le_one
  · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    have hx := completionEqPos hU
    have hl := (basic L hU).1 (3 * L.x) (by linarith) hB ⟨k, by omega⟩
    rw [← singleAux_25] at hl
    unfold LiftData.CosDist
    refine (((basic L hU).2 _ _).2 _ _ _ hl).1 _ _ ?_ le_rfl
    have := logNonneg_7ForLogarithm2 hU
    push_cast
    linarith
/-- 逐点验证积的等式。 -/ private theorem mulGt_47 (basic : BaseLiftCond) (basicAux_2 : MatrixCondCond_2) (hU : L.FieldEqSubmatrixCond)
    (hB : L.Base (3 * L.x)) (hN : 1 ≤ L.N) (m : ℕ) (hm : m ≤ n) (δ : A.psIdl) (hδ : δ ≠ 0)
    (diffExp : logNorm δ ≤ L.J) : L.CosDist (fun _ : Unit => 3 * L.x) (fun _ _ : Unit => δ) (fun _ => m) 0 2 := by
  have h := mulGt_69 basic basicAux_2 hU hB m hm
  have hx := completionEqPos hU
  have hdetAux : (Matrix.of fun _ _ : Unit => δ).det = δ := by simp [Matrix.det_unique]
  have h2 := ((basicAux_2 L hU _ _ _ 0 1).2 h).2.2.1 (Matrix.of fun _ _ => δ) (fun _ => hm)
    (by rw [hdetAux]; exact hδ) (by rw [hdetAux]; exact diffExp)
    (fun _ _ _ => le_rfl) (fun _ => by linarith) (by simpa using hN)
  have he : (Matrix.of (fun _ _ : Unit => δ) * Matrix.of fun _ _ : Unit => (1 : A.psIdl)) = fun _ _ => δ := by
    funext a b
    simp [Matrix.mul_apply]
  rwa [he] at h2
/-- 逐点验证条件 CardCondCond_13。 -/ theorem houseBasic : CardCondCond_13 := by
  intro house basic differentiableEq order atTopAlgebraMap mvP4 basicAux_2 A n L hU hB 𝒜 σ _ _ _ _ z w o α δ Y D c hR
    hcard hsum hα hδ hlh hHahnSeriesEq hOneEq_12 hF hS
  obtain ⟨m, hm⟩ : ∃ m, m = o α - 1 := ⟨_, rfl⟩
  rw [← hm]
  have hm1 : m + 1 = o α := by omega
  have ho := hR.order
  have hmn : m ≤ n := by have := ho α; omega
  have hx := completionEqPos hU
  have hJA := oneLeLam_4 hU
  have hY0Aux : 0 ≤ Y := le_trans (mul_nonneg (by positivity) hx.le) hHahnSeriesEq
  have diffExp : logNorm δ ≤ L.J := (house δ δ).2.1.trans hlh
  have hcnt := hR.logLeRk
  have hW := mulGt_47 basic basicAux_2 hU hB (by omega) m hmn δ hδ diffExp
  have hbig : ∀ l, L.x ≤ Sum.elim z (fun _ : Unit => 3 * L.x) l := by
    rintro (l | l)
    · exact hR.facBd l
    · change L.x ≤ 3 * L.x
      linarith
  have hCardEqFinrank : Fintype.card (𝒜 ⊕ Unit) + 1 ≤ L.N := by
    simp only [Fintype.card_sum, Fintype.card_unit]
    omega
  have hLeTransEq_29 : ∀ β, Sum.elim o (fun _ : Unit => m) β ≤ n := by
    rintro (β | β)
    exacts [ho β, hmn]
  have hInfinitePlaceEqFinrank : ∑ β, Sum.elim o (fun _ : Unit => m) β + n ≤ L.U := by
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, Finset.univ_unique, Finset.sum_singleton]
    omega
  have hok : L.SrLam (Sum.elim z fun _ : Unit => 3 * L.x) (cardIffValEq (Sum.elim o fun _ : Unit => m))
      (L.S.κ * (D + 0) + ((c + 2 + 1 : ℕ) : ℝ) * L.logA) (c + 2) := logAux_31 hU _ _ _ _ _ (by omega) hbig (cardLePow_24 order _ hLeTransEq_29 (by omega))
      (by linarith [le_abs_self D, hR.ht]) (by omega) (by omega)
  have hFinitePlaceEqLog := ((basicAux_2 L hU z w o D c).2 hS).2.2.2.2.2 (fun _ : Unit => 3 * L.x)
    (fun _ _ : Unit => δ) (fun _ => m) 0 2 hok hW
  have algMap147 : L.MatAlg (Sum.elim z fun _ : Unit => 3 * L.x) (inlInr_4 w fun _ _ : Unit => δ)
      (fun _ : Unit => Sum.inl α) (fun _ => Sum.inr ()) Y := by
    refine atTopAlgebraMap L hU z (fun _ : Unit => 3 * L.x) w (fun _ _ : Unit => δ) (fun _ : Unit => α)
      (fun _ : Unit => ()) Y (by simp only [Fintype.card_unit]; omega) ?_
    intro N hN b
    obtain ⟨F, hF1Aux, hMap_2⟩ := hF N hN
    refine ⟨F, fun l => ?_, fun β => ?_⟩
    · have e : 3 * L.x + 2 * L.x = 5 * L.x := by ring
      change |(F l : ℝ)| * Real.exp (3 * L.x + 2 * L.x) ≤ Real.exp (z l)
      rw [e]
      exact hF1Aux l
    · rw [hMap_2 β]
      simp
  have hAddLeFoldl : L.ParTest (Sum.elim z fun _ : Unit => 3 * L.x) (Sum.elim o fun _ : Unit => m) (D + 0)
      (c + 2 + 2 - 5) := ⟨hCardEqFinrank, hbig, hLeTransEq_29, hInfinitePlaceEqFinrank, by rw [add_zero]; exact hR.ht, by omega⟩
  have hg := mvP4 L hU (Sum.elim z fun _ : Unit => 3 * L.x) (inlInr_4 w fun _ _ : Unit => δ)
    (Sum.elim o fun _ : Unit => m) (Sum.inl α) (Sum.inr ()) Y (D + 0) (c + 2 + 2) hAddLeFoldl hm1 algMap147
    hHahnSeriesEq hOneEq_12 hFinitePlaceEqLog
  have hrows : (inlInr_4 w fun _ _ : Unit => δ) = Sum.elim (fun β => inlInr_4 w (fun _ _ : Unit => δ) (Sum.inl β))
        (fun b => inlInr_4 w (fun _ _ : Unit => δ) (Sum.inr b)) := by
    funext x
    cases x <;> rfl
  unfold LiftData.CosDist at hg
  rw [hrows] at hg
  have hdetAux : (Matrix.of fun b b' : Unit => natDeg (fun b => inlInr_4 w (fun _ _ : Unit => δ)
      (Sum.inr b)) b ((fun _ : Unit => (Pi.single (Sum.inr ()) 1 : 𝒜 ⊕ Unit → ℤ)) b')).det = δ := by
    simp [Matrix.det_unique, natDeg, Fintype.sum_sum_type, inlInr_4]
  have hMulMemAdjoin : ∑ β, (Sum.elim o (fun _ : Unit => m) ∘ Equiv.swap (Sum.inl α) (Sum.inr ())) β ≤ L.U := by
    calc _ = ∑ β, Sum.elim o (fun _ : Unit => m) β := Equiv.sum_comp _ _
      _ ≤ L.U := by omega
  have hLogEq_166 := logAux_31 hU (Sum.elim z fun _ : Unit => 3 * L.x)
    (cardIffValEq (n := n) (Sum.elim o (fun _ : Unit => m) ∘ Equiv.swap (Sum.inl α) (Sum.inr ())))
    (D + 0 - Y) (c + 2 + 2 + 1) (c + 2 + 2 + 1) (by omega) hbig
    (cardLePow_24 order _ (fun β => hLeTransEq_29 _) hMulMemAdjoin) (by linarith [le_abs_self D, hR.ht]) (by omega)
    (by omega)
  have hr := differentiableEq L hU (Sum.elim z fun _ : Unit => 3 * L.x)
    (fun β => inlInr_4 w (fun _ _ : Unit => δ) (Sum.inl β))
    (fun b : Unit => inlInr_4 w (fun _ _ : Unit => δ) (Sum.inr b))
    (cardIffValEq (Sum.elim o (fun _ : Unit => m) ∘ Equiv.swap (Sum.inl α) (Sum.inr ())))
    (fun _ => Pi.single (Sum.inr ()) 1) _ _ hLogEq_166 (by simp only [Fintype.card_unit]; omega)
    (fun β b => by simp [natDeg, Fintype.sum_sum_type, inlInr_4])
    (by rw [hdetAux]; exact hδ)
    (by rw [hdetAux]; nlinarith)
    (by
      rintro b (l | l)
      · simp only [Pi.single_apply, reduceCtorEq, ↓reduceIte, Int.cast_zero, abs_zero, zero_mul]
        positivity
      · simp)
    hg
  have hwt : (fun q : σ × Fin n =>
      cardIffValEq (Sum.elim o (fun _ : Unit => m) ∘ Equiv.swap (Sum.inl α) (Sum.inr ()))
        (Sum.inl q.1, q.2)) = cardIffValEq (Function.update o α m) := by
    funext q
    obtain ⟨β, j⟩ := q
    rcases eq_or_ne β α with rfl | h
    · simp [cardIffValEq]
    · simp [cardIffValEq, Equiv.swap_apply_of_ne_of_ne, h]
  rw [hwt] at hr
  have hr' : L.CosDist (Sum.elim z fun _ : Unit => 3 * L.x)
      (fun β => inlInr_4 w (fun _ _ : Unit => δ) (Sum.inl β)) (Function.update o α m) (D + 0 - Y)
      (c + 2 + 2 + 1 + 1) := by
    unfold LiftData.CosDist
    refine (((basic L hU).2 _ _).2 _ _ _ hr).1 _ _ ?_ le_rfl
    have := logNonneg_7ForLogarithm2 hU
    push_cast
    linarith
  have hupd : ∀ β, Function.update o α m β ≤ n := by
    intro β
    rcases eq_or_ne β α with rfl | h
    · simpa using hmn
    · simpa [Function.update_of_ne h] using ho β
  have hUpdateEqBy : ∑ β, Function.update o α m β ≤ ∑ β, o β := by
    refine Finset.sum_le_sum fun β _ => ?_
    rcases eq_or_ne β α with rfl | h
    · simp
      omega
    · simp [Function.update_of_ne h]
  have hfin := ((basicAux_2 L hU _ _ _ _ _).2 hr').2.2.2.2.1 Sum.inl w Sum.inl_injective
    (fun β v => by simp [natDeg, Fintype.sum_sum_type, inlInr_4]) hbig (by omega) hupd
    (by omega)
  have hz : (Sum.elim z fun _ : Unit => 3 * L.x) ∘ Sum.inl = z := Sum.elim_comp_inl _ _
  have e1 : D + 0 - Y = D - Y := by ring
  have e2 : c + 2 + 2 + 1 + 1 + 1 = c + 7 := by omega
  rw [hz, e1, e2] at hfin
  exact hfin
end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
end
end

section -- P.M71276
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
open APF APF.Ultralimits RMA CAT0
namespace ExplicitInequalitiesCond
variable {A : SmMask} {q : Nat.Primes}
/-- 逐步推得半径的比较关系。 -/ theorem mulBoundAux_265 (midpoint : PlaceMatrixCond) {c : ℝ} (domDeg : PrimesSubgroupEquivPolyData A c) {U T : A.M.F} {h : sgEquiv} {R N : ℕ} {μ : ℝ≥0}
    {B θ η ε : ℝ} (fin : A.IsFinGenerated U) (lab : BinFm.IntStep U R) (hθ : 0 < θ) (hθ₁ : θ ≤ 1) (hN : (N : ℝ) * θ ^ 4 = 1)
    (hB : μ * radius U.negShift ≤ B) (hη : μ * η ≤ B ^ 2 * θ ^ 4 / 2) (c₁ : A.B.scalarIm q ((N : ℝ≥0) • U) (h • U) ≤ η)
    (c₂ : A.B.scalarIm q ((N : ℝ≥0) • h • U) U ≤ η) (hT : dist T (h • T) ≤ ε) : (A.natNeEval2 q).b T ((A.natNeEval2 q).isUnitIffEval (μ • U)) - ε * B - 2 * θ * B * radius T.negShift ≤
      (A.natNeEval2 q).b T ((A.natNeEval2 q).isUnitIffEval ((2⁻¹ * μ) • (APF.RMA.box U (h • U)))) := by
  have inlInr_2 : 0 < N := Nat.pos_of_ne_zero fun e => by simp [e] at hN
  have s0 : 0 ≤ μ * radius U.negShift := mul_nonneg μ.2 (valNN _)
  have constZeroA : 0 ≤ B := s0.trans hB
  have exMatFull : ∀ y z : A.M.F, (A.natNeEval2 q).isUnitIffEval (h • y) = h • (A.natNeEval2 q).isUnitIffEval y ∧
      (A.natNeEval2 q).b (h • z) (h • (A.natNeEval2 q).isUnitIffEval y) = (A.natNeEval2 q).b z ((A.natNeEval2 q).isUnitIffEval y) := fun y z => A.placeEq q h y z _
  have norm : radius (h • U).negShift = radius U.negShift := by
    rw [← (A.natNeEval2 q).dist5, ← (A.natNeEval2 q).dist5, (exMatFull U U).1, ← dist_smul h ((A.natNeEval2 q).isUnitIffEval U), (A.intE3 q h L2Pt.o).2]
  have cross : ∀ w Θ : A.M.F, A.IsFinGenerated w → A.IsFinGenerated Θ → BinFm.IntStep w R → BinFm.IntStep Θ R → radius Θ.negShift = radius U.negShift →
      A.B.scalarIm q ((N : ℝ≥0) • w) Θ ≤ η → A.B.matrixSupportMonom q (μ • Θ) (μ • w) ≤ B ^ 2 * θ ^ 4 := fun w Θ f f' l l' e hc => by
    refine (domDeg.cross q w Θ R N μ f f' l l' inlInr_2).trans ?_
    have inv : (2 * N : ℝ)⁻¹ = θ ^ 4 / 2 := inv_eq_of_mul_eq_one_right (by linarith)
    have h₁ := mul_le_mul_of_nonneg_left hc μ.coe_nonneg
    have h₂ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ s0 hB 2) (pow_pos hθ 4).le
    rw [e, div_eq_mul_inv, inv]
    linarith
  have main := midpoint (A.natNeEval2 q) (μ • U) (μ • h • U) T _
    (cross U (h • U) fin (fin.valStrictBd h) lab (TransIsLtOne.mapTopBot lab h) norm c₁)
    (cross (h • U) U (fin.valStrictBd h) fin (TransIsLtOne.mapTopBot lab h) lab rfl c₂)
  have err : √(2 * (B ^ 2 * θ ^ 4) + radius (μ • U).negShift * √(B ^ 2 * θ ^ 4)) ≤ 2 * θ * B := by
    rw [show B ^ 2 * θ ^ 4 = (B * θ ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity), L2F.eqNeSimpEq, val3]
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have h₁ := mul_le_mul_of_nonneg_right hB (show 0 ≤ B * θ ^ 2 by positivity)
    have h₂ := mul_le_mul_of_nonneg_left (pow_le_one₀ hθ.le hθ₁ (n := 2)) (show 0 ≤ (θ * B) ^ 2 by positivity)
    nlinarith [sq_nonneg (θ * B)]
  have swap : (μ • h • U : A.M.F) = h • μ • U := (A.toGsGeo.sgAbsEq h μ U).symm
  have evalBd := (abs_le.1 (((A.natNeEval2 q).intgIdL T (h • T)).2.2.2.2 ((A.natNeEval2 q).isUnitIffEval (μ • h • U)) L2Pt.o
    ((A.natNeEval2 q).intgIdL _ T).2.1 (A.natNeEval2 q).intEqZero)).1
  rw [(A.natNeEval2 q).valEqZero16, (A.natNeEval2 q).valEqZero16, (A.natNeEval2 q).dist5, L2F.eqNeSimpEq, val3, norm] at evalBd
  have statement_eq_proof_type : (A.natNeEval2 q).b (h • T) ((A.natNeEval2 q).isUnitIffEval (μ • h • U)) = (A.natNeEval2 q).b T ((A.natNeEval2 q).isUnitIffEval (μ • U)) := by
    rw [swap, (exMatFull (μ • U) T).1, (exMatFull (μ • U) T).2]
  have prod := mul_le_mul ((L2F.distBd2 (L := A.M.Sub Unit) A.eNNRealLeMetric T (h • T)).trans hT) hB s0 (dist_nonneg.trans hT)
  have e0 := mul_nonneg (dist_nonneg.trans hT) constZeroA
  have := mul_le_mul_of_nonneg_left err (valNN T.negShift)
  rw [mul_smul, boxE μ]
  linarith
end ExplicitInequalitiesCond
set_option maxRecDepth 8192 in
/-- 用归纳法证明条件 DepCondCond_28。 -/ theorem midpointGram : DepCondCond_28 := by
  intro midpoint gram A n ι _ _ K dep τ hN hS R q m hG T ε ε0 hT
  obtain ⟨u₀, succ, isRelBind⟩ := R.exMatDiagonal
  have all := (gram K dep τ hN hS).all
  have g0A : 0 ≤ valLtOne K.S (aevalEqCoeff K dep τ) 0 := Real.sqrt_nonneg _
  -- 用 g 代表上式，随后只需处理这个新变量。
  generalize valLtOne K.S (aevalEqCoeff K dep τ) 0 = g at isRelBind all g0A
  have LatticeSubmoduleCondition := hN.starPos
  have valueNeZero_21 := hN.lamStrictBd
  have hValuePosEq_7 := hN.valPos4 60
  have m1 : (1 : ℝ) ≤ m := by exact_mod_cast hG.pos
  have hg : g ≤ (K.Q : ℝ) ^ 21 * K.lam / 2 := by
    refine le_of_mul_le_mul_left (all.trans_eq ?_) hN.valuePos_8
    rw [← hN.powEq_14]
    ring
  have torsionPoints_2 : 100 * K.erA 60 ≤ K.lam := (hN.mulBoundAux_6 (by norm_num)).trans_eq RealDep.LamLowDepData.lamEq_3
  have hLamEqLeMulOfOneLeLeft : K.lam ≤ (K.Q : ℝ) ^ 21 * K.lam := le_mul_of_one_le_left valueNeZero_21.le (hN.oneLeLam 21)
  have root : ∀ l : ℕ, (1 : ℝ) ≤ √2 ^ l ∧ √2 ^ l * √2 ^ l = 2 ^ l := fun l =>
    ⟨one_le_pow₀ (Real.one_le_sqrt.2 one_le_two), by rw [← mul_pow, Real.mul_self_sqrt zero_le_two]⟩
  have size : ∀ l ≤ K.j₀, ((2⁻¹ ^ l * m : ℝ≥0) : ℝ) * radius (R.U l).negShift ≤ m * (g / √2 ^ l + 2 * K.erA 60) := fun l hl => by
    have s0 := one_pos.trans_le (root l).1
    refine (mul_le_mul_of_nonneg_left (isRelBind l hl).2 (NNReal.coe_nonneg _)).trans_eq ?_
    push_cast
    rw [inv_pow, ← (root l).2]
    field_simp
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = m * ((K.Q : ℝ) ^ 21 * K.lam) := ⟨_, rfl⟩
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = 1 / (K.Q : ℝ) ^ 25 := ⟨_, rfl⟩
  have valueNeZero_6 : 0 < θ := hθ ▸ by positivity
  have eta : ∀ l : ℕ, ((2⁻¹ ^ l * m : ℝ≥0) : ℝ) * K.S.η ≤ B ^ 2 * θ ^ 4 / 2 := fun l => by
    have h₁ : ((2⁻¹ ^ l * m : ℝ≥0) : ℝ) ≤ m := by
      push_cast
      exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
    have h₂ : B ^ 2 * θ ^ 4 = (m * K.erA 29) ^ 2 := by
      rw [hB, hθ, RealDep.LamLowDepData.lamEq_4]
      field_simp
    have h₃ : 100 ≤ K.erA 29 := le_trans (by linarith [hN.oneBound_7 (i := 30) (by norm_num)])
      (hN.mulBoundAux_6 (i := 29) (j := 30) (by norm_num))
    have h₄ := pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left h₃ (zero_le_one.trans m1)) 2
    have h₅ := mul_le_mul h₁ hN.levelLeOne K.S.hValuePos_2.le (zero_le_one.trans m1)
    rw [h₂]
    nlinarith
  have steps : ∀ l ≤ K.j₀, (A.natNeEval2 q).b T (R.mvPEqEval q m) - l * (ε * B + 2 * θ * B * radius T.negShift) ≤
      (A.natNeEval2 q).b T ((A.natNeEval2 q).isUnitIffEval ((2⁻¹ ^ l * m : ℝ≥0) • R.U l)) := fun l hl => by
    induction l with
    | zero => simp [u₀, DepSmDep.mvPEqEval]
    | succ l ih =>
      have lt : l < K.j₀ := hl
      have bound : ((2⁻¹ ^ l * m : ℝ≥0) : ℝ) * radius (R.U l).negShift ≤ B := by
        refine (size l lt.le).trans (hB ▸ mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans m1))
        linarith [div_le_self g0A (root l).1]
      have step := ExplicitInequalitiesCond.mulBoundAux_265 midpoint K.S.bGt.twist (isRelBind l lt.le).1.1 (isRelBind l lt.le).1.2.1 valueNeZero_6
        (hθ ▸ (div_le_one (hN.powBd2 25)).2 (hN.oneLeLam 25)) (N := K.Q ^ 100)
        (by rw [hθ]; push_cast; field_simp) bound (eta l) (hG.merge l lt).1 (hG.merge l lt).2 (hT l lt)
      rw [succ, pow_succ', mul_assoc (2⁻¹ : ℝ≥0), Nat.cast_succ]
      linarith [ih lt.le]
  have last := (abs_le.1 ((A.natNeEval2 q).distBd13 T ((A.natNeEval2 q).isUnitIffEval ((2⁻¹ ^ K.j₀ * m : ℝ≥0) • R.U K.j₀)))).2
  rw [(A.natNeEval2 q).dist5, L2F.eqNeSimpEq, val3] at last
  have deep : (K.Q : ℝ) ^ 21 ≤ √2 ^ K.j₀ := by
    refine (mul_self_le_mul_self_iff (by positivity) (by positivity)).2 ?_
    rw [(root _).2, ← pow_add]
    exact_mod_cast hN.depth.1
  have small : g / √2 ^ K.j₀ + 2 * K.erA 60 ≤ K.lam := by
    have : g / √2 ^ K.j₀ ≤ K.lam / 2 := by
      rw [div_le_iff₀ (one_pos.trans_le (root _).1)]
      nlinarith
    linarith
  have pSL := valNN T.negShift
  have j0A : (K.j₀ : ℝ) ≤ (K.Q : ℝ) ^ 2 := by exact_mod_cast hN.depth.2.2
  have constZeroA : 0 ≤ B := hB ▸ by positivity
  have tot : (A.natNeEval2 q).b T (R.mvPEqEval q m) ≤ m * ((K.lam + 2 * K.erA 2) * radius T.negShift + (K.Q : ℝ) ^ 23 * K.lam * ε) := by
    have h₁ := mul_le_mul_of_nonneg_left ((size _ le_rfl).trans (mul_le_mul_of_nonneg_left small (zero_le_one.trans m1))) pSL
    have h₂ := mul_le_mul_of_nonneg_right j0A (show 0 ≤ ε * B + 2 * θ * B * radius T.negShift by positivity)
    have h₃ : (K.Q : ℝ) ^ 2 * (ε * B + 2 * θ * B * radius T.negShift) = m * (2 * K.erA 2 * radius T.negShift + (K.Q : ℝ) ^ 23 * K.lam * ε) := by
      rw [hB, hθ, RealDep.LamLowDepData.lamEq_4]
      field_simp
      ring
    linarith [steps _ le_rfl]
  have matE5 : m * Real.log (q : ℕ) ≤ K.L := by linarith [hG.hi, hN.logDetEqMax.1]
  have hValuePosEq_6 := hN.valPos4 2
  have fst : K.L * (K.lam + 2 * K.erA 2) ≤ K.erA 11 * K.J := by
    have h₁ : K.L * K.lam = K.erA 13 * K.J := by rw [← RealDep.LamLowDepData.lamEq_3, RealDep.LamLowDepData.mulEqAdd_2]
    have h₂ : K.L * K.erA 2 = K.erA 15 * K.J := RealDep.LamLowDepData.mulEqAdd_2 2
    have h₃ := mul_le_mul_of_nonneg_right (hN.mulBoundAux_6 (i := 11) (j := 13) (by norm_num)) hN.valuePos_3.le
    have h₄ := mul_le_mul_of_nonneg_right (hN.mulBoundAux_6 (i := 11) (j := 15) (by norm_num)) hN.valuePos_3.le
    have h₅ := mul_pos (hN.valPos4 11) hN.valuePos_3
    linarith
  calc _ ≤ Real.log (q : ℕ) * (m * ((K.lam + 2 * K.erA 2) * radius T.negShift + (K.Q : ℝ) ^ 23 * K.lam * ε)) := mul_le_mul_of_nonneg_left tot (Real.log_natCast_nonneg _)
    _ ≤ K.L * ((K.lam + 2 * K.erA 2) * radius T.negShift + (K.Q : ℝ) ^ 23 * K.lam * ε) := by
        rw [← mul_assoc, mul_comm _ (m : ℝ)]
        exact mul_le_mul_of_nonneg_right matE5 (by positivity)
    _ = K.L * (K.lam + 2 * K.erA 2) * radius T.negShift + (K.Q : ℝ) ^ 10 * K.lam * K.J * ε := by
        rw [← hN.powEq_14]
        ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right fst pSL) le_rfl
end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
end
end

section -- P.M25536
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
variable {A : SmMask} {n : ℕ} (L : LiftData A n)
/-- 证明 L.x 非负。 -/ private theorem valueNonneg_247 (hU : L.FieldEqSubmatrixCond) : 0 ≤ L.x :=
  le_trans (Nat.cast_nonneg _) hU.size.2.2.2
/-- 用线性估计证明 L.J 非负。 -/ private theorem valueNonneg_113 (hU : L.FieldEqSubmatrixCond) : 0 ≤ L.J := by
  have hx := valueNonneg_247 L hU
  have hH := hU.size.2.2.1
  have hpos : (0 : ℝ) ≤ (L.U : ℝ) ^ 36 := by positivity
  have := mul_nonneg hpos (by linarith : (0 : ℝ) ≤ L.H + L.x)
  linarith [hU.size.1]
/-- 用线性估计证明 3 * L.x ≤ L.J。 -/ private theorem mulBoundAux_145 (hU : L.FieldEqSubmatrixCond) : 3 * L.x ≤ L.J := by
  have hx := valueNonneg_247 L hU
  have hH := hU.size.2.2.1
  have hmarkedImpl : (100 : ℝ) ≤ L.U := by exact_mod_cast hU.arithmeticAllDegreesFormLe.1
  have h3 : (3 : ℝ) ≤ (L.U : ℝ) ^ 36 := le_trans (by linarith) (le_self_pow₀ (by linarith) (by norm_num))
  have := mul_le_mul_of_nonneg_right h3 (by linarith : (0 : ℝ) ≤ L.H + L.x)
  linarith [hU.size.1]
/-- 用线性估计证明 L.κ₁ 非负。 -/ private theorem valueNonneg_225 (hU : L.FieldEqSubmatrixCond) : 0 ≤ L.κ₁ := by
  have h := hU.lam.2.1
  have h3 : 0 ≤ (L.S.lam : ℝ) ^ 2 / 3 := by positivity
  have : 0 ≤ (L.S.lam : ℝ) ^ 2 / L.U := by positivity
  unfold LiftData.κ₁
  linarith
/-- 证明 L.logA 非负。 -/ private theorem logNonneg_7ForLogarithm1 (hU : L.FieldEqSubmatrixCond) : 0 ≤ L.logA := by
  have := valueNonneg_113 L hU
  unfold LiftData.logA
  positivity
/-- 用线性估计证明L.Lift的等式。 -/ private theorem monotoneLift (hB : BaseLiftCond) (hU : L.FieldEqSubmatrixCond) {z : ℝ} {a : Unit × Fin n → NNReal}
    {D D' : ℝ} {c c' : ℕ} (hD : D ≤ D') (hc : c ≤ c')
    (h : L.Lift (fun _ : Unit => z) (fun _ _ : Unit => (1 : A.psIdl)) a D c) : L.Lift (fun _ : Unit => z) (fun _ _ : Unit => (1 : A.psIdl)) a D' c' := by
  have hh : 0 ≤ L.h := by
    have := valueNonneg_113 L hU
    unfold LiftData.h
    positivity
  have hcast : (c : ℝ) * L.h ≤ (c' : ℝ) * L.h := mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hh
  exact (((hB L hU).2 _ _).2 _ _ _ h).1 D' c' (by linarith) hc
/-- 改写后证明矩阵的等式。 -/ private theorem unfoldLinearIndependentUniqueIffGt (P : A.PrA) : MatrixCond_2 P fun _ _ : Unit => (1 : A.psIdl) := by
  unfold MatrixCond_2 IsFrame
  rw [linearIndependent_unique_iff]
  intro h
  have := congrFun h ()
  simp at this
/-- 借助整数运算证明 K * a - 5 + (K * b - 5) + 5 ≤ K * a' - 5。 -/ private theorem addLeMul_10 (K a b a' : ℕ) (hK : 5 ≤ K) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (h : a + b ≤ a') : K * a - 5 + (K * b - 5) + 5 ≤ K * a' - 5 := by
  have h1 : K * a + K * b ≤ K * a' := by rw [← mul_add]; exact Nat.mul_le_mul_left _ h
  have h2 : 5 ≤ K * b := le_trans hK (Nat.le_mul_of_pos_right _ hb)
  have h3 : 5 ≤ K * a := le_trans hK (Nat.le_mul_of_pos_right _ ha)
  omega
/-- 给出 (p + 1) ^ (j + 1) + (p + 1) ^ j 的上界。 -/ private theorem powBd35 (p j : ℕ) :
    (p + 1) ^ (j + 1) + (p + 1) ^ j ≤ (p + 1 + 1) ^ (j + 1) := by
  have : (p + 1) ^ j ≤ (p + 1 + 1) ^ j := Nat.pow_le_pow_left (by omega) _
  calc (p + 1) ^ (j + 1) + (p + 1) ^ j = (p + 1 + 1) * (p + 1) ^ j := by ring
    _ ≤ (p + 1 + 1) * (p + 1 + 1) ^ j := Nat.mul_le_mul_left _ this
    _ = (p + 1 + 1) ^ (j + 1) := by ring
/-- 给出 6 * (p + 1) ^ ((j : ℕ) + 1) - 5 的上界。 -/ private theorem finsuppLeCard (p : ℕ) (j : Fin n) :
    6 * (p + 1) ^ ((j : ℕ) + 1) - 5 ≤ 6 * n * (p + 1) ^ n := by
  have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le _) j.isLt
  have hj : (p + 1) ^ ((j : ℕ) + 1) ≤ (p + 1) ^ n := Nat.pow_le_pow_right (by omega) j.isLt
  calc 6 * (p + 1) ^ ((j : ℕ) + 1) - 5 ≤ 6 * (p + 1) ^ ((j : ℕ) + 1) := Nat.sub_le _ _
    _ ≤ 6 * (p + 1) ^ n := Nat.mul_le_mul_left _ hj
    _ ≤ 6 * (n * (p + 1) ^ n) := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hn)
    _ = 6 * n * (p + 1) ^ n := by ring
/-- 用归纳法证明乘方的比较关系。 -/ private theorem cardMembershipGtSingle (hB : BaseLiftCond) (hD : LiftSingleCond) (hU : L.FieldEqSubmatrixCond) (hN : 2 ≤ L.N)
    (p : ℕ) : 6 * n * (p + 1) ^ n ≤ L.U → ∀ (z : ℝ) (j : Fin n), 2 ^ p * (10 * L.x) ≤ z → z ≤ 2 * L.J → (∀ z' ∈ LiftData.cardMembership L.x p z, L.Base z') →
    L.Lift (fun _ : Unit => z) (fun _ _ : Unit => (1 : A.psIdl)) (Pi.single ((), j) 1)
      (((j : ℕ) + 1) * L.κ₁ * z) (6 * (p + 1) ^ ((j : ℕ) + 1) - 5) := by
  have hx := valueNonneg_247 L hU
  have hκ := valueNonneg_225 L hU
  -- 对 p 作归纳，分别处理初始情形与归纳步骤。
  induction p with
  | zero =>
    intro _ z j hz _ coreAux_95
    have hz' : 10 * L.x ≤ z := by simpa using hz
    have hmem : z ∈ LiftData.cardMembership L.x 0 z := by simp [LiftData.cardMembership]
    have hb := (hB L hU).1 z (by linarith) (coreAux_95 z hmem) j
    rw [show 6 * (0 + 1) ^ ((j : ℕ) + 1) - 5 = 1 by simp]
    exact monotoneLift L hB hU (mul_nonneg (mul_nonneg (by positivity) hκ) (by linarith)) le_rfl hb
  | succ p ih =>
    intro hp z j hz hzJ coreAux_95
    have hp' : 6 * n * (p + 1) ^ n ≤ L.U := le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)) hp
    have hValEqBy_5 := mulBoundAux_145 L hU
    have hpowA : (1 : ℝ) ≤ 2 ^ p := one_le_pow₀ (by norm_num)
    have hq : 10 * L.x ≤ 2 ^ p * (10 * L.x) := le_mul_of_one_le_left (by linarith) hpowA
    have hz2 : 2 ^ p * (10 * L.x) ≤ z / 2 := by rw [pow_succ] at hz; linarith
    have hm : ((LiftData.finInf z : ℕ) : ℝ) ≤ Real.exp (z / 2) := Nat.floor_le (Real.exp_pos _).le
    have diffExp : Real.log (LiftData.finInf z) ≤ z / 2 := by
      rcases Nat.eq_zero_or_pos (LiftData.finInf z) with h | h
      · rw [h, Nat.cast_zero, Real.log_zero]; linarith
      · calc Real.log (LiftData.finInf z) ≤ Real.log (Real.exp (z / 2)) := Real.log_le_log (by exact_mod_cast h) hm
          _ = z / 2 := Real.log_exp _
    have hLogNonneg : 0 ≤ Real.log (LiftData.finInf z) := Real.log_natCast_nonneg _
    have ih₁ := ih hp' (z / 2 + 3 * L.x) j (by linarith) (by linarith) fun z' hz' =>
      coreAux_95 z' (by simp only [LiftData.cardMembership, Finset.mem_union]; exact Or.inl hz')
    have ih₂ : ∀ i : Fin n, (i : ℕ) + 1 = j → L.Lift (fun _ : Unit => z - Real.log (LiftData.finInf z)) (fun _ _ : Unit => (1 : A.psIdl))
          (Pi.single ((), i) 1) (((i : ℕ) + 1) * L.κ₁ * (z - Real.log (LiftData.finInf z)))
          (6 * (p + 1) ^ (j : ℕ) - 5) := by
      intro i hi
      have := ih hp' (z - Real.log (LiftData.finInf z)) i (by linarith) (by linarith)
        fun z' hz' =>
          coreAux_95 z' (by simp only [LiftData.cardMembership, Finset.mem_union]; exact Or.inr hz')
      rwa [hi] at this
    have hstepA := addLeMul_10 6 _ _ _ (by omega)
      (Nat.one_le_pow _ _ (by omega)) (Nat.one_le_pow _ _ (by omega)) (powBd35 p j)
    have hUc := le_trans (finsuppLeCard (p + 1) j) hp
    have hd := hD L hU z j _ _ hN (by linarith) hzJ (le_trans hstepA hUc) ih₁ ih₂
    exact monotoneLift L hB hU le_rfl hstepA hd
/-- 逐点验证cardIffValEq的等式。 -/ private theorem arithmeticAllDegreesForm_65 : cardIffValEq (n := n) (fun _ : Unit => (0 : ℕ)) = 0 := by
  funext q
  simp [cardIffValEq]
/-- 逐点验证和的等式。 -/ private theorem singleSingleApplyForLogarithm1 (k : ℕ) (hk : k < n) :
    cardIffValEq (n := n) (fun _ : Unit => k + 1) = Pi.single ((), (⟨k, hk⟩ : Fin n)) 1 := by
  funext q
  rcases q with ⟨u, i⟩
  simp [cardIffValEq, Pi.single_apply, Fin.ext_iff]
/-- 逐步推得条件 CardCondHeightTransferCond_3。 -/ theorem valueNonnegLeTrans : CardCondHeightTransferCond_3 := by
  intro hB hD A n L hU p z hN hp hz hzJ coreAux_95 j hj
  have hx := valueNonneg_247 L hU
  have hJA := valueNonneg_113 L hU
  have hz0Aux : 0 ≤ z := le_trans (by positivity) hz
  have hPowLeJ_5 := logNonneg_7ForLogarithm1 L hU
  unfold LiftData.CosDist
  rcases Nat.eq_zero_or_pos j with rfl | hjposImpl
  · rw [arithmeticAllDegreesForm_65]
    have h0 := ((hB L hU).2 (fun _ : Unit => z) (fun _ _ : Unit => (1 : A.psIdl))).1
      fun P => unfoldLinearIndependentUniqueIffGt P
    refine monotoneLift L hB hU ?_ (Nat.zero_le _) h0
    push_cast
    have : (0 : ℝ) ≤ ((6 * n * (p + 1) ^ n : ℕ) : ℝ) * L.logA := by positivity
    push_cast at this
    linarith
  · obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    have hk : k < n := by omega
    rw [singleSingleApplyForLogarithm1 k hk]
    have h := cardMembershipGtSingle L hB hD hU hN p hp z ⟨k, hk⟩ hz hzJ coreAux_95
    refine monotoneLift L hB hU ?_ (finsuppLeCard p ⟨k, hk⟩) h
    have hknAux : (k : ℝ) + 1 ≤ n := by exact_mod_cast hk
    have short3 : 2 * n ≤ 6 * n * (p + 1) ^ n :=
      calc 2 * n ≤ 6 * n * 1 := by omega
        _ ≤ 6 * n * (p + 1) ^ n := Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ (by omega))
    have hC : (2 * n : ℝ) ≤ ((6 * n * (p + 1) ^ n : ℕ) : ℝ) := by exact_mod_cast short3
    have key : ((k : ℝ) + 1) * z ≤ ((6 * n * (p + 1) ^ n : ℕ) : ℝ) * L.J :=
      calc ((k : ℝ) + 1) * z ≤ n * (2 * L.J) := mul_le_mul hknAux hzJ hz0Aux (Nat.cast_nonneg _)
        _ = (2 * n) * L.J := by ring
        _ ≤ ((6 * n * (p + 1) ^ n : ℕ) : ℝ) * L.J := mul_le_mul_of_nonneg_right hC hJA
    have hl : 0 ≤ (L.S.lam : ℝ) ^ 2 / L.U := by positivity
    have keyA := mul_le_mul_of_nonneg_right key hl
    have e1 : (((⟨k, hk⟩ : Fin n) : ℕ) + 1 : ℝ) * L.κ₁ * z = L.S.κ * (((k + 1 : ℕ) : ℝ) * z) + ((k : ℝ) + 1) * z * ((L.S.lam : ℝ) ^ 2 / L.U) := by
      unfold LiftData.κ₁
      push_cast
      ring
    have e2 : ((6 * n * (p + 1) ^ n : ℕ) : ℝ) * L.logA = ((6 * n * (p + 1) ^ n : ℕ) : ℝ) * L.J * ((L.S.lam : ℝ) ^ 2 / L.U) := by
      unfold LiftData.logA
      ring
    rw [e1, e2]
    linarith
end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
end

section -- P.M40435
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
open APF APF.Ultralimits RMA NumberField modularCard
open Arithmetic.E (sm16 LocMes)
open Arithmetic.G (InrD mat2)
section
variable {A : SmMask} {n : ℕ} {K : RealDep A n}
set_option maxRecDepth 4096 in
/-- 以 N * ((K.erA 9 - 2 * K.erA 10) * K.lam * K.J) 为上界。 -/ private theorem addLeLam (h : K.LamLowDepData) {ℓ N X₀ dstAux : ℝ} (hN : 1 ≤ N) (hℓ : 0 ≤ ℓ)
    (hLe_97 : ℓ ≤ K.L) (hValEq_3 : 0 ≤ X₀) (hMulBound_39 : K.L * X₀ ≤ (K.Q : ℝ) ^ 8 * K.lam * K.J / 2)
    (hValueNonneg_97 : 0 ≤ dstAux) (hLamBound_9 : dstAux ≤ N * (K.Q * K.lam)) : ℓ * (N * K.erA 50 * X₀ + K.erA 60 * (dstAux + 2 * (N * K.erA 50)) + 1) ≤
      N * ((K.erA 9 - 2 * K.erA 10) * K.lam * K.J) := by
  have hJA := h.valuePos_3
  have hlam := h.lamStrictBd
  have hQ := h.starPos
  have hL := h.valuePos_8
  have inlInr : 0 ≤ N := zero_le_one.trans hN
  have hP : 0 ≤ N * (K.lam * K.J) := mul_nonneg inlInr (mul_nonneg hlam.le hJA.le)
  have hPowEqPowEq_2 : (K.Q : ℝ) ^ 8 * K.erA 50 = K.erA 42 := h.powEq_4 (a := 8) (i := 42) (j := 50) (by norm_num)
  have hPowEqPowEq : (K.Q : ℝ) ^ 31 * K.erA 73 = K.erA 42 := h.powEq_4 (a := 31) (i := 42) (j := 73) (by norm_num)
  have eL : K.L * K.erA 60 = K.erA 73 * K.J := RealDep.LamLowDepData.mulEqAdd_2 60
  have b₁ : ℓ * (N * K.erA 50 * X₀) ≤ K.erA 42 * (N * (K.lam * K.J)) / 2 := by
    have hX : ℓ * X₀ ≤ (K.Q : ℝ) ^ 8 * K.lam * K.J / 2 := (mul_le_mul_of_nonneg_right hLe_97 hValEq_3).trans hMulBound_39
    calc ℓ * (N * K.erA 50 * X₀) = (N * K.erA 50) * (ℓ * X₀) := by ring
      _ ≤ (N * K.erA 50) * ((K.Q : ℝ) ^ 8 * K.lam * K.J / 2) := mul_le_mul_of_nonneg_left hX (mul_nonneg inlInr (h.valPos4 50).le)
      _ = K.erA 42 * (N * (K.lam * K.J)) / 2 := by rw [← hPowEqPowEq_2]; ring
  have b₂ : ℓ * (K.erA 60 * (dstAux + 2 * (N * K.erA 50))) ≤ K.erA 42 * (N * (K.lam * K.J)) := by
    have hLamEqZeroLe : K.erA 50 ≤ K.lam := (h.powLeLeOneInvPosLe (Nat.zero_le 50)).trans_eq RealDep.LamLowDepData.lamEq_3
    have hinAux : dstAux + 2 * (N * K.erA 50) ≤ N * (K.Q * K.lam) + 2 * (N * K.lam) := by
      have := mul_le_mul_of_nonneg_left hLamEqZeroLe inlInr
      linarith
    have hQ2Aux : (K.Q : ℝ) + 2 ≤ (K.Q : ℝ) ^ 31 := by
      have h1 := h.powLeF (i := 1) (j := 31) (by norm_num)
      rw [pow_one] at h1
      linarith [h.leTransOnePosLe_2]
    have relIndexAux_2 := (h.valPos4 60).le
    have hLamEq_6 := (h.valPos4 73).le
    calc ℓ * (K.erA 60 * (dstAux + 2 * (N * K.erA 50)))
        ≤ K.L * (K.erA 60 * (N * (K.Q * K.lam) + 2 * (N * K.lam))) := mul_le_mul hLe_97 (mul_le_mul_of_nonneg_left hinAux relIndexAux_2)
            (mul_nonneg relIndexAux_2 (add_nonneg hValueNonneg_97
              (mul_nonneg zero_le_two (mul_nonneg inlInr (h.valPos4 50).le)))) hL.le
      _ = (K.erA 73 * ((K.Q : ℝ) + 2)) * (N * (K.lam * K.J)) := by
          rw [show K.L * (K.erA 60 * (N * (K.Q * K.lam) + 2 * (N * K.lam))) = (K.L * K.erA 60) * ((K.Q : ℝ) + 2) * (N * K.lam) by ring, eL]; ring
      _ ≤ (K.erA 73 * (K.Q : ℝ) ^ 31) * (N * (K.lam * K.J)) := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hQ2Aux hLamEq_6) hP
      _ = K.erA 42 * (N * (K.lam * K.J)) := by rw [← hPowEqPowEq]; ring
  have b₃ : ℓ ≤ K.erA 42 * (N * (K.lam * K.J)) := by
    have fieldRangeAux_3 : K.L ≤ K.J := div_le_self hJA.le (h.oneLeLam 13)
    have h1 : 1 ≤ K.erA 42 * N * K.lam := one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (h.oneBound_7 (by norm_num)) hN) h.lamBound_3
    calc ℓ ≤ K.J := hLe_97.trans fieldRangeAux_3
      _ ≤ (K.erA 42 * N * K.lam) * K.J := le_mul_of_one_le_left hJA.le h1
      _ = K.erA 42 * (N * (K.lam * K.J)) := by ring
  have hm : 2 * K.erA 10 + 3 * K.erA 42 ≤ K.erA 9 := by
    have c₁ := h.mulBoundAux_6 (i := 9) (j := 10) (by norm_num)
    have c₂ := h.mulBoundAux_6 (i := 41) (j := 42) (by norm_num)
    have c₃ := h.powLeLeOneInvPosLe (i := 9) (j := 41) (by norm_num)
    linarith [h.valPos4 9, h.valPos4 10, h.valPos4 42]
  have hMStrictBound_2 := mul_le_mul_of_nonneg_right hm hP
  have hLamEqMulNonneg : 0 ≤ K.erA 42 * (N * (K.lam * K.J)) := mul_nonneg (h.valPos4 42).le hP
  have hsplit : ℓ * (N * K.erA 50 * X₀ + K.erA 60 * (dstAux + 2 * (N * K.erA 50)) + 1) = ℓ * (N * K.erA 50 * X₀) + ℓ * (K.erA 60 * (dstAux + 2 * (N * K.erA 50))) + ℓ := by ring
  have hgoal : N * ((K.erA 9 - 2 * K.erA 10) * K.lam * K.J) = K.erA 9 * (N * (K.lam * K.J)) - 2 * (K.erA 10 * (N * (K.lam * K.J))) := by ring
  have hResEq_2 : 2 * (K.erA 10 * (N * (K.lam * K.J))) + 3 * (K.erA 42 * (N * (K.lam * K.J))) ≤ K.erA 9 * (N * (K.lam * K.J)) := by
    have : (2 * K.erA 10 + 3 * K.erA 42) * (N * (K.lam * K.J)) = 2 * (K.erA 10 * (N * (K.lam * K.J))) + 3 * (K.erA 42 * (N * (K.lam * K.J))) := by ring
    linarith
  rw [hsplit, hgoal]
  linarith
end
/-- 逐步推得条件 DepCondCond_7。 -/ theorem depOneLt : DepCondCond_7 := by
  intro liouvilleAux liouvilleAux_4 liouvilleAux_12 liouvilleAux_26 liouvilleAux_5 liouvilleAux_3 A n ι _ _ K dep τ h hs R q m hg N s t y
    hN hst hy
  have ratFuncEqTop := liouvilleAux K dep τ h hs
  have sub11 := liouvilleAux_4 K dep τ h hs
  have hq : (1 : ℝ) ≤ ((q : ℕ) : ℝ) := by exact_mod_cast q.2.one_lt.le
  have diffExp : 0 ≤ Real.log ((q : ℕ) : ℝ) := Real.log_nonneg hq
  have hValueNonneg_25 : 0 ≤ (m : ℝ) * Real.log ((q : ℕ) : ℝ) := mul_nonneg (Nat.cast_nonneg _) diffExp
  have hLe_97 : (m : ℝ) * Real.log ((q : ℕ) : ℝ) ≤ K.L := hg.hi.trans (by linarith [h.logDetEqMax.1])
  obtain ⟨a, hDst_5, hDst_2, hDst_4, hDst_3⟩ :=
    liouvilleAux_12 K dep τ h hs N s t ((m : ℝ) * Real.log ((q : ℕ) : ℝ)) hst hg.lo
  have hDepEq_9 : K.ssrMvP R.Z (K.mvPIffEval (toLexA K dep)) a y (N * K.erA 50) 10 (K.Q ^ 10) :=
    liouvilleAux_26 K h (algMap K dep τ) R.Z a ((N : ℝ≥0) • G.wt dep s t) y _ _ _ R.hElimGt.1 ratFuncEqTop.injectiveAux_2 ratFuncEqTop.kind.2
      hDst_5 hDst_2 hy
  have evalEqZero_3 : K.S.FamA R.Z ((10 : ℕ) * K.π) := ((liouvilleAux_5 K h).2 R.Z (logLeRk2 K dep τ) R.hElimGt ratFuncEqTop.card.1).1 (fun α => (ratFuncEqTop.size α).2) 10 (by norm_num)
  have hc : K.Q ^ 10 + 1 ≤ K.Q ^ 59 := by
    have h1 := h.powBoundAux_13 (i := 10) (j := 59) (by norm_num)
    have h2 := h.oneLePow 10
    omega
  have dst := (liouvilleAux_3 K h R.Z (K.mvPIffEval (toLexA K dep)) a (aevalEqCoeff K dep τ) y R.y₀ (N * K.erA 50) (K.erA 60)
    10 100 (K.Q ^ 10) 1 evalEqZero_3 hDepEq_9 R.depAux_9 le_rfl (by norm_num) hc).2.1
  have limTop := ((A.natNeEval2 q).matEqDist y ((m : ℝ≥0) • R.y₀)).1
  rw [L2F.eqNeSimpEq, RMA.matE2, NNReal.coe_natCast] at limTop
  have hb : Real.log ((q : ℕ) : ℝ) * ((m : ℝ) * cPair y.negShift R.y₀.negShift) ≤ Real.log ((q : ℕ) : ℝ) * (A.natNeEval2 q).b y (R.mvPEqEval q m) := mul_le_mul_of_nonneg_left limTop diffExp
  have hValEq_3 : 0 ≤ valLtOne K.S (aevalEqCoeff K dep τ) 0 := by unfold valLtOne; exact Real.sqrt_nonneg _
  have hValueNonneg_97 : 0 ≤ valLtOne K.S a 0 := by unfold valLtOne; exact Real.sqrt_nonneg _
  have hI : (m : ℝ) * Real.log ((q : ℕ) : ℝ) * (singleLe K.S (fun x => (a x : ℝ))
      (fun x => (aevalEqCoeff K dep τ x : ℝ)) - (N * K.erA 50 * valLtOne K.S (aevalEqCoeff K dep τ) 0 + K.erA 60 * (valLtOne K.S a 0 + 2 * (N * K.erA 50)) + 1)) ≤
      (m : ℝ) * Real.log ((q : ℕ) : ℝ) * cPair y.negShift R.y₀.negShift := mul_le_mul_of_nonneg_left (by linarith [(abs_le.1 dst).1]) hValueNonneg_25
  have hErrBd := addLeLam h (N := N) (Nat.one_le_cast.2 hN) hValueNonneg_25 hLe_97 hValEq_3 sub11.all hValueNonneg_97 hDst_4
  linarith [hDst_3, hI, hb, hErrBd]
end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
end
end
