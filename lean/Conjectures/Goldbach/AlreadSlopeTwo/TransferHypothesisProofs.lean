import Conjectures.Goldbach.AlreadSlopeTwo.FibreDistances
import Conjectures.Goldbach.AlreadSlopeTwo.HeightTransfer2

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

/-! 跟踪坐标变化时的高度和相依关系，验证从剩余域向数域转移估计所需的条件。 在维特坐标的幺幂变换下比较纤维内的距离、内积与相对指数。 -/

section -- P.M18477
section
open MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.TypCond_2
open APF APF.Ultralimits RMA
open Arithmetic.E.UFRep (SmLiftH)
/-- 改写后证明 y.mom1 = 0。 -/ theorem valEqZero158 {L : Type} [CRL L] {y : L2F L} (h : PPM.SubEqCases y) : y.mom1 = 0 := by
  rw [L2F.mom1, h]
  exact integral_id_gaussianReal
/-- 用多项式估计证明 max (|t| - A) 0 ^ 2 ≤ t ^ 4 / A ^ 2。 -/ theorem maxLePow_4 {A : ℝ} (hA : 0 < A) (t : ℝ) : max (|t| - A) 0 ^ 2 ≤ t ^ 4 / A ^ 2 := by
  rw [le_div_iff₀ (by positivity)]
  have e : t ^ 4 = |t| ^ 2 * |t| ^ 2 := by rw [sq_abs]; ring
  rcases le_total (|t| - A) 0 with h | h
  · rw [max_eq_right h]
    have : (0 : ℝ) ≤ t ^ 4 := by positivity
    nlinarith
  · rw [max_eq_left h, e]
    have h₁ : (|t| - A) ^ 2 ≤ |t| ^ 2 := pow_le_pow_left₀ h (by linarith) 2
    have h₂ : A ^ 2 ≤ |t| ^ 2 := pow_le_pow_left₀ hA.le (by linarith) 2
    exact mul_le_mul h₁ h₂ (by positivity) (by positivity)
/-- 给出 dist (y.truncate A) y 的上界。 -/ theorem distBound_41 {L : Type} [CRL L] {y : L2F L} (h : PPM.SubEqCases y) {A : ℝ≥0}
    (hA : 0 < A) : dist (y.truncate A) y ≤ 2 * radius y ^ 2 / A := by
  have hA' : (0 : ℝ) < A := hA
  have sq := L2F.distEqMax A y
  rw [show y.rankMes = _ from h, PPM.valAuxL.gsRealId2 (radius y), integral_map (by fun_prop) (by fun_prop)] at sq
  have bound : ∫ z, max (|radius y * z| - A) 0 ^ 2 ∂gaussianReal 0 1 ≤ ∫ z, radius y ^ 4 / A ^ 2 * z ^ 4 ∂gaussianReal 0 1 :=
    integral_mono_of_nonneg (Filter.Eventually.of_forall fun z => by positivity)
      ((intgGtReal2 4).const_mul _) (Filter.Eventually.of_forall fun z => by
        have := maxLePow_4 hA' (radius y * z)
        calc _ ≤ _ := this
          _ = _ := by ring)
  have four : ∫ z, z ^ 4 ∂gaussianReal 0 1 = 3 := by
    have := gsEqFac 2
    norm_num [Nat.doubleFactorial] at this
    exact this
  rw [integral_const_mul, four] at bound
  rw [dist_comm]
  refine (pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).1 ?_
  rw [sq]
  calc _ ≤ radius y ^ 4 / A ^ 2 * 3 := bound
    _ ≤ 4 * radius y ^ 4 / A ^ 2 := by
      have : 0 ≤ radius y ^ 4 := by positivity
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    _ = (2 * radius y ^ 2 / A) ^ 2 := by ring
/-- 分情况证明 K (Function.update v i (v i + c • v j)) 的线性无关性。 -/ theorem linearIndependentUpdate {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Fintype ι]
    [DecidableEq ι] {v : ι → V} (hvAux : LinearIndependent K v) {i j : ι} (hij : i ≠ j) (c : K) : LinearIndependent K (Function.update v i (v i + c • v j)) := by
  rw [Fintype.linearIndependent_iff] at hvAux ⊢
  intro g hg
  have sum : ∀ u : ι → K, ∑ k, u k • Function.update v i (v i + c • v j) k = ∑ k, u k • v k + (u i * c) • v j := by
    intro u
    have : ∀ k, u k • Function.update v i (v i + c • v j) k = u k • v k + if k = i then (u i * c) • v j else 0 := by
      intro k
      by_cases hk : k = i
      · subst hk
        simp [smul_add, mul_smul]
      · simp [hk]
    simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [sum] at hg
  have hg' : ∑ k, ((g + Pi.single j (g i * c) : ι → K)) k • v k = 0 := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, Pi.single_apply, ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    exact hg
  have hi := hvAux _ hg' i
  simp only [Pi.add_apply, Pi.single_apply, hij, ite_false, add_zero] at hi
  intro k
  have hk := hvAux _ hg' k
  by_cases hkj : k = j
  · subst hkj
    simpa [hi] using hk
  · simpa [Pi.single_apply, hkj] using hk
/-- 分情况证明 IsFrame (M.updateRow α (M α + χ • M γ))。 -/ theorem updateRowAux {p : ℕ} [Fact p.Prime] {𝒜 σ : Type} [Fintype σ] [DecidableEq σ]
    {M : Matrix σ 𝒜 (WittVectorSubfieldCarrier p)} (h : IsFrame M) {α γ : σ} (hNeA : α ≠ γ) (χ : WittVectorSubfieldCarrier p) :
    IsFrame (M.updateRow α (M α + χ • M γ)) := by
  unfold IsFrame at h ⊢
  have e : (fun a l => ((M.updateRow α (M α + χ • M γ)) a l).coeff 0) = Function.update (fun a l => (M a l).coeff 0) α
        ((fun l => (M α l).coeff 0) + χ.coeff 0 • fun l => (M γ l).coeff 0) := by
    funext a l
    by_cases ha : a = α
    · subst ha
      simp [Matrix.updateRow_apply, WittVector.add_coeff_zero, WittVector.mul_coeff_zero]
    · simp [Matrix.updateRow_apply, ha]
  rw [e]
  exact linearIndependentUpdate h hNeA _
/-- 逐点验证 matrixAux_31 top bot c w (bot b) = w (bot b)。 -/ theorem topEqBot {R 𝒜 σ B : Type} [CommRing R] [Fintype B] [DecidableEq σ] {top bot : B → σ}
    (hs : SmLiftH top bot)
    (c : B → R) (w : σ → 𝒜 → R) (b : B) : matrixAux_31 top bot c w (bot b) = w (bot b) := by
  funext l
  simp [matrixAux_31, hs.2]
/-- 分情况证明和的归属条件。 -/ theorem topEqUpdate {R 𝒜 σ B : Type} [CommRing R] [Fintype B] [DecidableEq σ] [DecidableEq B]
    {top bot : B → σ} (hs : SmLiftH top bot) (c : B → R) (w : σ → 𝒜 → R) {b : B} {s : Finset B}
    (hb : b ∉ s) : matrixAux_31 top bot (fun β => if β ∈ insert b s then c β else 0) w =
      Function.update (matrixAux_31 top bot (fun β => if β ∈ s then c β else 0) w) (top b)
        (matrixAux_31 top bot (fun β => if β ∈ s then c β else 0) w (top b) + c b • w (bot b)) := by
  funext α l
  by_cases hα : α = top b
  · subst hα
    simp [matrixAux_31, hs.1.eq_iff, hb]
  · rw [Function.update_of_ne hα]
    simp only [matrixAux_31]
    congr 1
    refine Finset.sum_congr rfl fun β _ => ?_
    by_cases hβ : top β = α
    · have : β ≠ b := fun e => hα (e ▸ hβ.symm)
      simp [hβ, this]
    · simp [hβ]
section EqSelfIffTrueSqrtEqZeroTheory
variable {A : SmMask} {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]
/-- 分情况证明 singleLe S a b = singleLe S b a。 -/ theorem unfoldSumCommEq (S : SubRead A n) (a b : σ × Fin n → ℝ) : singleLe S a b = singleLe S b a := by
  unfold singleLe
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  have : cardEqT σ n S.κ y x = cardEqT σ n S.κ x y := by
    unfold cardEqT
    by_cases h : y.1 = x.1
    · simp [h, min_comm]
    · simp [h, Ne.symm h]
  rw [this]
  ring
/-- 改写后证明和的等式。 -/ theorem subEqAdd (S : SubRead A n) (a b : σ × Fin n → ℝ) :
    singleLe S (fun x => a x - b x) (fun x => a x - b x) = singleLe S a a + singleLe S b b - 2 * singleLe S a b := by
  have h : singleLe S (fun x => a x - b x) (fun x => a x - b x) = singleLe S a a - singleLe S a b - singleLe S b a + singleLe S b b := by
    simp only [singleLe, sub_mul, mul_sub, Finset.sum_sub_distrib]
    ring
  rw [h, unfoldSumCommEq S b a]
  ring
end EqSelfIffTrueSqrtEqZeroTheory
end Arithmetic.AllDegreesForm.GaussianGeometryMethod.TypCond_2
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod
open TypCond_2 APF APF.Ultralimits RMA
/-- 用归纳法证明条件 HeightTransferCond_8。 -/ theorem contMatrix : HeightTransferCond_8 := by
  intro A n S P 𝒜 σ _ _ _ _ w E hP hw hU
  have C := (S.cont P hP).matNeZero
  have hip : ∀ a b, cPair (S.mvPEqEval w a P E) (S.mvPEqEval w b P E) = singleLe S (fun x => (a x : ℝ)) fun x =>
      (b x : ℝ) := fun a b => C.gram E _ a b hU hw
  have hn : ∀ a, radius (S.mvPEqEval w a P E) = valLtOne S a 0 := by
    intro a
    have h0 : (fun x => (a x : ℝ) - ((0 : σ × Fin n → ℝ≥0) x : ℝ)) = fun x => (a x : ℝ) := by
      funext x
      simp
    rw [valLtOne, h0, ← hip, matEqPow, Real.sqrt_sq (valNN _)]
  have hnormal : ∀ a, PPM.SubEqCases (S.mvPEqEval w a P E) := fun a => C.normal E _ a hU hw
  refine ⟨fun a b => ⟨?_, hn a, valEqZero158 (hnormal a), hip a b⟩, ?_, ?_, ?_, ?_⟩
  · rw [valLtOne, subEqAdd, ← hip, ← hip, ← hip, matEqPow, matEqPow, ← intIoi, Real.sqrt_sq dist_nonneg]
  · intro a h hh
    rw [SubRead.mvPEqEval, C.zMod_5 E _ a h hU hw]
    congr 1
    funext α
    exact hh α
  · intro τ _ f a b hf hab hzeroA
    refine ⟨hw.comp f hf, ?_⟩
    have e := C.sub E _ ⟨f, hf⟩ a hU hw hzeroA
    rw [SubRead.mvPEqEval, SubRead.mvPEqEval, e]
    congr 1
    funext q
    exact hab q.1 q.2
  · intro B _ top bot c hs
    classical
    have key : ∀ s : Finset B, MatrixCond_2 P (matrixAux_31 top bot (fun β => if β ∈ s then c β else 0) w) ∧
        ∀ a : σ × Fin n → ℝ≥0, (∀ β, c β = 0 ∨ ∀ l, subMemL (fun j => a (top β, j)) l ≤ subMemL (fun j => a (bot β, j)) l) →
          S.mvPEqEval (matrixAux_31 top bot (fun β => if β ∈ s then c β else 0) w) a P E = S.mvPEqEval w a P E := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        have e : matrixAux_31 top bot (fun β => if β ∈ (∅ : Finset B) then c β else 0) w = w := by
          funext α l
          simp [matrixAux_31]
        rw [e]
        exact ⟨hw, fun _ _ => rfl⟩
      | insert b s hb ih =>
        obtain ⟨frame, pts⟩ := ih
        set w₀ := matrixAux_31 top bot (fun β => if β ∈ s then c β else 0) w with hw₀
        have hNeA : top b ≠ bot b := hs.2 b b
        have mat : (Matrix.of fun α l =>
            P.2 (matrixAux_31 top bot (fun β => if β ∈ insert b s then c β else 0) w α l)) = (Matrix.of fun α l => P.2 (w₀ α l)).updateRow (top b)
              ((Matrix.of fun α l => P.2 (w₀ α l)) (top b) + (((P.1 : ℕ) : WittVectorSubfieldCarrier P.1) ^ 0 * P.2 (c b)) • (Matrix.of fun α l => P.2 (w₀ α l))
                    (bot b)) := by
          rw [topEqUpdate hs c w hb]
          ext α l
          by_cases hα : α = top b
          · subst hα
            simp [Matrix.updateRow_apply, hw₀, topEqBot hs]
          · simp [Matrix.updateRow_apply, hα, hw₀]
        refine ⟨?_, fun a cond => ?_⟩
        · unfold MatrixCond_2
          rw [mat]
          exact updateRowAux frame hNeA _
        · rw [← pts a cond, SubRead.mvPEqEval, SubRead.mvPEqEval, mat]
          rcases cond b with h0 | hl
          · simp [h0]
          · exact C.mvPDvdEval E _ a (top b) (bot b) 0 _ hNeA hU frame fun m => by simpa using hl m
    have e : matrixAux_31 top bot (fun β => if β ∈ (Finset.univ : Finset B) then c β else 0) w = matrixAux_31 top bot c w := by
      simp
    rw [← e]
    exact key Finset.univ
  · intro a x hx
    rw [← hn a]
    exact distBound_41 (hnormal a) hx
end Arithmetic.AllDegreesForm.GaussianGeometryMethod
end
end
end

section -- P.M33155
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization.SaturatedFil
open APF APF.Ultralimits RMA Arithmetic.AllDegreesForm
namespace PrimeNeZeroCond_69
section Weights
variable {n : ℕ} {σ : Type} [DecidableEq σ]
/-- 以 fun x => if x = q then 1 else 0 定义此量。 -/ def extIffAux_3 (q : σ × Fin n) : σ × Fin n → ℝ≥0 := fun x => if x = q then 1 else 0
/-- 用和式定义 extIffAux_2。 -/ def extIffAux_2 [Fintype σ] (κ : ℝ) (a b : σ × Fin n → ℝ≥0) : ℝ :=
  ∑ x, ∑ y, (a x : ℝ) * cardEqT σ n κ x y * b y
/-- 用和式定义 minAux_9。 -/ def minAux_9 (r : σ × Fin n → ℝ≥0) (ρ : σ) (k : ℕ) : ℝ :=
  ∑ i : Fin n, (r (ρ, i) : ℝ) * (((min (i : ℕ) k : ℕ) : ℝ) + 1)
/-- 求出 extIffAux_2 κ a (b + b') 的等价表达式。 -/ theorem addEq_223 [Fintype σ] (κ : ℝ) (a b b' : σ × Fin n → ℝ≥0) :
    extIffAux_2 κ a (b + b') = extIffAux_2 κ a b + extIffAux_2 κ a b' := by
  simp only [extIffAux_2, Pi.add_apply, NNReal.coe_add, mul_add, Finset.sum_add_distrib]
/-- 求出 extIffAux_2 κ (θ • b + r) e 的等价表达式。 -/ theorem addEq_605 [Fintype σ] (κ : ℝ) (θ : ℝ≥0) (b r e : σ × Fin n → ℝ≥0) :
    extIffAux_2 κ (θ • b + r) e = θ * extIffAux_2 κ b e + extIffAux_2 κ r e := by
  simp only [extIffAux_2, Pi.add_apply, Pi.smul_apply, smul_eq_mul, NNReal.coe_add, NNReal.coe_mul, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
/-- 求出 extIffAux_2 κ r (extIffAux_3 q) 的等价表达式。 -/ theorem applyIteNNRealEq [Fintype σ] (κ : ℝ) (r : σ × Fin n → ℝ≥0) (q : σ × Fin n) :
    extIffAux_2 κ r (extIffAux_3 q) = κ * minAux_9 r q.1 q.2 := by
  simp only [extIffAux_2, extIffAux_3, apply_ite NNReal.toReal, NNReal.coe_one, NNReal.coe_zero, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single q.1]
  · simp only [minAux_9, Ultralimits.cardEqT, ite_true, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  · intro ρ _ hρ
    exact Finset.sum_eq_zero fun i _ => by simp [Ultralimits.cardEqT, hρ]
  · simp
omit [DecidableEq σ] in
/-- 求出 minAux_9 r ρ 0 的等价表达式。 -/ theorem minEqSubMembership (r : σ × Fin n → ℝ≥0) (ρ : σ) :
    minAux_9 r ρ 0 = (subMemL (fun i => r (ρ, i)) 0 : ℝ) := by
  simp [minAux_9, subMemL]
omit [DecidableEq σ] in
/-- 求出 minAux_9 r ρ (k + 1) 的等价表达式。 -/ theorem minEq_6 (r : σ × Fin n → ℝ≥0) (ρ : σ) (k : ℕ) :
    minAux_9 r ρ (k + 1) = minAux_9 r ρ k + (subMemL (fun i => r (ρ, i)) (k + 1) : ℝ) := by
  simp only [minAux_9, subMemL, NNReal.coe_sum, apply_ite NNReal.toReal, NNReal.coe_zero, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : k + 1 ≤ (i : ℕ)
  · rw [ite_eq_left h, min_eq_right h, min_eq_right (by omega : k ≤ (i : ℕ))]
    push_cast
    ring
  · rw [ite_eq_right h, min_eq_left (by omega : (i : ℕ) ≤ k + 1), min_eq_left (by omega : (i : ℕ) ≤ k)]
    ring
/-- 逐点验证左端表达式等于 extIffAux_3 (α, ⟨0, h⟩)。 -/ theorem extIffEq_2 (α γ : σ) (h : 0 < n) :
    arithmeticAllDegreesForm_8 α γ (⟨0, h⟩ : Fin n) = extIffAux_3 (α, ⟨0, h⟩) := by
  funext ⟨l, i⟩
  simp [arithmeticAllDegreesForm_8, extIffAux_3, Fin.ext_iff]
/-- 分情况证明和的等式。 -/ theorem addEq_402 {α γ : σ} (hαγ : α ≠ γ) {k : ℕ} (h : k + 1 < n) :
    arithmeticAllDegreesForm_8 α γ (⟨k + 1, h⟩ : Fin n) = extIffAux_3 (α, ⟨k + 1, h⟩) + extIffAux_3 (γ, ⟨k, by omega⟩) := by
  funext ⟨l, i⟩
  by_cases hl : l = α
  · subst hl
    simp [arithmeticAllDegreesForm_8, extIffAux_3, Fin.ext_iff, hαγ]
  · by_cases hl' : l = γ
    · subst hl'
      simp [arithmeticAllDegreesForm_8, extIffAux_3, Fin.ext_iff, hl]
    · simp [arithmeticAllDegreesForm_8, extIffAux_3, hl, hl']
/-- 改写后证明extIffAux_2的等式。 -/ theorem nNRealToRealEq [Fintype σ] (κ : ℝ) (r : σ × Fin n → ℝ≥0) {α γ : σ} (hαγ : α ≠ γ) (j : Fin n)
    (hj : subMemL (fun i => r (α, i)) j = subMemL (fun i => r (γ, i)) j) :
    extIffAux_2 κ r (arithmeticAllDegreesForm_8 α γ j) = extIffAux_2 κ r (arithmeticAllDegreesForm_8 γ α j) := by
  obtain ⟨k, hk⟩ := j
  cases k with
  | zero =>
    rw [extIffEq_2, extIffEq_2, applyIteNNRealEq, applyIteNNRealEq]
    simp only [minEqSubMembership]
    exact congrArg _ (congrArg NNReal.toReal hj)
  | succ k =>
    rw [addEq_402 hαγ, addEq_402 hαγ.symm, addEq_223, addEq_223, applyIteNNRealEq, applyIteNNRealEq, applyIteNNRealEq, applyIteNNRealEq]
    simp only [minEq_6]
    have h := congrArg NNReal.toReal hj
    simp only at h
    rw [h]
    ring
/-- 改写后证明subMemL的比较关系。 -/ theorem subMembershipEq_34 {α γ : σ} (hαγ : α ≠ γ) (j : Fin n) (m : ℕ) :
    subMemL (fun i => arithmeticAllDegreesForm_8 α γ j (α, i)) m = if m ≤ (j : ℕ) then 1 else 0 := by
  unfold subMemL
  rw [Finset.sum_eq_single j (fun i _ hi => by simp [arithmeticAllDegreesForm_8, hαγ, hi]) (by simp)]
  simp [arithmeticAllDegreesForm_8]
/-- 借助整数运算证明和的比较关系。 -/ theorem subMembershipEqAdd_4 {α γ : σ} (hαγ : α ≠ γ) (j : Fin n) (m : ℕ) :
    subMemL (fun i => arithmeticAllDegreesForm_8 α γ j (γ, i)) m = if m + 1 ≤ (j : ℕ) then 1 else 0 := by
  obtain ⟨k, hk⟩ := j
  unfold subMemL
  cases k with
  | zero => simp [arithmeticAllDegreesForm_8, hαγ.symm]
  | succ k =>
    rw [Finset.sum_eq_single ⟨k, by omega⟩ (fun i _ hi => by
      simp only [Ne, Fin.ext_iff] at hi
      simp [arithmeticAllDegreesForm_8, hαγ.symm]
      omega) (by simp)]
    simp [arithmeticAllDegreesForm_8, hαγ.symm]
/-- 求出 subMemL (fun i => θ * f i + g i) m 的等价表达式。 -/ theorem subMembershipEq_22 (θ : ℝ≥0) (f g : Fin n → ℝ≥0) (m : ℕ) :
    subMemL (fun i => θ * f i + g i) m = θ * subMemL f m + subMemL g m := by
  simp only [subMemL, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
/-- 求出 subMemL f i 的等价表达式。 -/ theorem subMembershipEq_13 (f : Fin n → ℝ≥0) (i : Fin n) : subMemL f i = f i + subMemL f ((i : ℕ) + 1) := by
  have h : ∀ j : Fin n, (if (i : ℕ) ≤ j then f j else 0) = (if i = j then f j else 0) + if (i : ℕ) + 1 ≤ j then f j else 0 := by
    intro j
    by_cases hij : i = j
    · subst hij
      simp
    · have hvAux : (i : ℕ) ≠ j := fun h => hij (Fin.ext h)
      by_cases hle : (i : ℕ) ≤ j
      · rw [ite_eq_left hle, ite_eq_right hij, ite_eq_left (by omega), zero_add]
      · rw [ite_eq_right hle, ite_eq_right hij, ite_eq_right (by omega), zero_add]
  simp only [subMemL, h, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
/-- 选取 θ 使 θ ≤ 1。 -/ theorem subMembershipEq_21 {n : ℕ} {σ : Type} [DecidableEq σ] {X Y : σ} (hXY : X ≠ Y) {a : σ × Fin n → ℝ≥0}
    (hI : SubMem (fun i => a (X, i)) fun i => a (Y, i)) (j : Fin n) : ∃ (θ : ℝ≥0) (r : σ × Fin n → ℝ≥0), θ ≤ 1 ∧ a = θ • arithmeticAllDegreesForm_8 X Y j + r ∧
      (∀ m, subMemL (fun i => r (Y, i)) m ≤ subMemL (fun i => r (X, i)) m) ∧ subMemL (fun i => r (X, i)) j = subMemL (fun i => r (Y, i)) j := by
  set e := arithmeticAllDegreesForm_8 X Y j with he
  set θ : ℝ≥0 := subMemL (fun i => a (X, i)) j - subMemL (fun i => a (Y, i)) j with hθ
  have hToNNRealEqNNReal : (θ : ℝ) = subMemL (fun i => a (X, i)) j - subMemL (fun i => a (Y, i)) j := NNReal.coe_sub (hI j).1
  have hle : ∀ x, θ * e x ≤ a x := by
    rintro ⟨l, i⟩
    simp only [he, arithmeticAllDegreesForm_8]
    split_ifs with h1 h2
    · obtain ⟨rfl, rfl⟩ := h1
      have h3 := subMembershipEq_13 (fun i => a (l, i)) i
      have h4 := (hI i).2.2
      rw [← NNReal.coe_le_coe]
      have h5 := congrArg NNReal.toReal h3
      have h6Aux := NNReal.coe_le_coe.2 h4
      push_cast at h5 h6Aux ⊢
      linarith
    · obtain ⟨rfl, hi⟩ := h2
      have h3 := subMembershipEq_13 (fun i => a (l, i)) i
      have h4 := (hI i).2.2
      rw [hi] at h3 h4
      rw [← NNReal.coe_le_coe]
      have h5 := congrArg NNReal.toReal h3
      have h6Aux := NNReal.coe_le_coe.2 h4
      push_cast at h5 h6Aux ⊢
      linarith
    · simp
  set r : σ × Fin n → ℝ≥0 := fun x => a x - θ * e x with hr
  have hsplit : a = θ • e + r := by
    funext x
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hr]
    exact (add_tsub_cancel_of_le (hle x)).symm
  have hlev : ∀ ρ m, (subMemL (fun i => a (ρ, i)) m : ℝ) = θ * subMemL (fun i => e (ρ, i)) m + subMemL (fun i => r (ρ, i)) m := by
    intro ρ m
    have h := subMembershipEq_22 θ (fun i => e (ρ, i)) (fun i => r (ρ, i)) m
    have h' : (fun i => a (ρ, i)) = fun i => θ * e (ρ, i) + r (ρ, i) := funext fun i => congrFun hsplit (ρ, i)
    rw [h', h]
    push_cast
    ring
  refine ⟨θ, r, tsub_le_iff_left.2 (hI j).2.1, hsplit, fun m => ?_, ?_⟩
  · rw [← NNReal.coe_le_coe]
    have h1 := hlev X m
    have h2 := hlev Y m
    rw [he, subMembershipEq_34 hXY] at h1
    rw [he, subMembershipEqAdd_4 hXY] at h2
    have h3 := NNReal.coe_le_coe.2 (hI m).1
    have h4 := NNReal.coe_le_coe.2 (hI j).1
    by_cases hm : m + 1 ≤ (j : ℕ)
    · rw [ite_eq_left hm] at h2
      rw [ite_eq_left (by omega : m ≤ (j : ℕ))] at h1
      push_cast at h1 h2
      linarith
    · rw [ite_eq_right hm] at h2
      by_cases hmjAux : m ≤ (j : ℕ)
      · have sideAux_8 : m = j := by omega
        rw [ite_eq_left hmjAux] at h1
        subst sideAux_8
        push_cast at h1 h2
        linarith
      · rw [ite_eq_right hmjAux] at h1
        push_cast at h1 h2
        linarith
  · rw [← NNReal.coe_inj]
    have h1 := hlev X j
    have h2 := hlev Y j
    rw [he, subMembershipEq_34 hXY, ite_eq_left le_rfl] at h1
    rw [he, subMembershipEqAdd_4 hXY, ite_eq_right (by omega)] at h2
    push_cast at h1 h2
    linarith
end Weights
section Frames
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResGeo.ResGG p} {n : ℕ} {ζ : BotCases W n} {ξ : SubmodZModCarrier W n}
  {κ : ℝ} {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] {Z : A → MSS → ZMod (p ^ n)}
omit [NeZero p] [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] in
/-- 逐点验证矩阵的等式。 -/
theorem matrixGtMul {M : Matrix σ A (WittVectorSubfieldCarrier p)} (hM : IsFrame M) (v : σ → WittVectorSubfieldCarrier p) (hvAux : ∀ α, IsUnit (v α)) :
    IsFrame (Matrix.of fun α l => v α * M α l) := by
  have hc : ∀ α, IsUnit ((v α).coeff 0) := fun α => by
    obtain ⟨y, hy⟩ := (hvAux α).exists_right_inv
    exact IsUnit.of_mul_eq_one (y.coeff 0) (by rw [← WittVector.mul_coeff_zero, hy, WittVector.one_coeff_zero])
  have h := hM.units_smul fun α => (hc α).unit
  unfold IsFrame
  convert h using 1
  funext α l
  simp [WittVector.mul_coeff_zero]
omit [NeZero p] [Fintype A] [DecidableEq A] [Fintype σ] in
/-- 求出 M.updateRow Y (d • M Y + M X) 的等价表达式。 -/
theorem updateRowEqMatrix {M : Matrix σ A (WittVectorSubfieldCarrier p)} {X Y : σ} (hXY : X ≠ Y) (d : WittVectorSubfieldCarrier p) :
    M.updateRow Y (d • M Y + M X) = (Matrix.of fun α l => Function.update (fun _ => (1 : WittVectorSubfieldCarrier p)) Y d α * M α l).updateRow Y
        ((Matrix.of fun α l => Function.update (fun _ => (1 : WittVectorSubfieldCarrier p)) Y d α * M α l) Y +
          ((p : WittVectorSubfieldCarrier p) ^ 0 * 1) • (Matrix.of fun α l => Function.update (fun _ => (1 : WittVectorSubfieldCarrier p)) Y d α * M α l) X) := by
  ext α l
  by_cases h : α = Y
  · subst h
    simp [Matrix.updateRow_apply, hXY]
  · simp [Matrix.updateRow_apply, h]
omit [NeZero p] [Fintype σ] in
/-- 分情况证明维特向量的等式。 -/ theorem isUnitGt {Y : σ} {d : WittVectorSubfieldCarrier p} (hd : IsUnit d) :
    ∀ α, IsUnit (Function.update (fun _ => (1 : WittVectorSubfieldCarrier p)) Y d α) := by
  intro α
  by_cases h : α = Y
  · subst h
    simpa using hd
  · simp [h]
omit [NeZero p] [Fintype A] [DecidableEq A] in
/-- 改写后证明 IsFrame (M.updateRow Y (d • M Y + M X))。 -/
theorem updateRowAux {M : Matrix σ A (WittVectorSubfieldCarrier p)} (hM : IsFrame M) {X Y : σ} (hXY : X ≠ Y) {d : WittVectorSubfieldCarrier p}
    (hd : IsUnit d) : IsFrame (M.updateRow Y (d • M Y + M X)) := by
  rw [updateRowEqMatrix hXY d]
  exact GaussianGeometryMethod.TypCond_2.updateRowAux (matrixGtMul hM _ (isUnitGt hd)) (Ne.symm hXY) _
/-- 求出 ξ Z (M.updateRow Y (d • M Y + M X)) b 的等价表达式。 -/
theorem updateRowEq (hr : BaseSubmodZModBotData ζ ξ κ) (hZImpl : LocU (fun ω α => Z α ω)) {M : Matrix σ A (WittVectorSubfieldCarrier p)}
    (hM : IsFrame M) {X Y : σ} (hXY : X ≠ Y) {d : WittVectorSubfieldCarrier p} (hd : IsUnit d) {b : σ × Fin n → ℝ≥0}
    (hb : ∀ m, subMemL (fun i => b (Y, i)) m ≤ subMemL (fun i => b (X, i)) m) : ξ Z (M.updateRow Y (d • M Y + M X)) b = ξ Z M b := by
  rw [updateRowEqMatrix hXY d, hr.mvPDvdEval Z _ b Y X 0 1 (Ne.symm hXY) hZImpl (matrixGtMul hM _ (isUnitGt hd))
    (fun m => by simpa using hb m)]
  exact hr.unit Z M b _ hZImpl hM (isUnitGt hd)
/-- 分情况证明和的等式。 -/ theorem updateRowEq_3 (hr : BaseSubmodZModBotData ζ ξ κ) (hZImpl : LocU (fun ω α => Z α ω)) {M : Matrix σ A (WittVectorSubfieldCarrier p)}
    (hM : IsFrame M) {X Y : σ} (hXY : X ≠ Y) {d : WittVectorSubfieldCarrier p} (hd : IsUnit d) {b : σ × Fin n → ℝ≥0}
    (hb : ∀ m, subMemL (fun i => b (Y, i)) m ≤ subMemL (fun i => b (X, i)) m) :
    ξ Z (matrixAux_163 X Y d M) b = ξ Z (M.updateRow Y (d • M Y + M X)) fun q => b (Equiv.swap X Y q.1, q.2) := by
  have hH : IsFrame (matrixAux_163 X Y d M) := GaussianGeometryMethod.SubmodTopCond.matrixTop (PrimeNeZeroCond_51.injectiveGt_8 hXY) d hM
  rw [← updateRowEq hr hZImpl hH hXY hd.neg hb,
    hr.sub Z _ (Equiv.swap X Y).toEmbedding _ hZImpl (updateRowAux hM hXY hd) fun q hq => absurd ⟨Equiv.swap X Y q.1, by simp⟩ hq]
  congr 1
  · ext α l
    by_cases h1 : α = Y
    · subst h1
      simp [Matrix.updateRow_apply, matrixAux_163, matrixAux_83, hXY]
    · by_cases h2 : α = X
      · subst h2
        simp [Matrix.updateRow_apply, matrixAux_163, matrixAux_83, hXY]
        rw [add_comm]
      · simp [Matrix.updateRow_apply, matrixAux_163, matrixAux_83, h1, Equiv.swap_apply_of_ne_of_ne h2 h1, Ne.symm h2]
  · funext q
    simp
/-- 分情况证明极化配对的等式。 -/ theorem matrixEq_851 (hr : BaseSubmodZModBotData ζ ξ κ) (hZImpl : LocU (fun ω α => Z α ω)) {M : Matrix σ A (WittVectorSubfieldCarrier p)}
    (hM : IsFrame M) {X Y : σ} (hXY : X ≠ Y) {d : WittVectorSubfieldCarrier p} (hd : IsUnit d) {r : σ × Fin n → ℝ≥0}
    (hr₁ : ∀ m, subMemL (fun i => r (Y, i)) m ≤ subMemL (fun i => r (X, i)) m) (j : Fin n)
    (hr₂ : subMemL (fun i => r (X, i)) j = subMemL (fun i => r (Y, i)) j) :
    cPair (ξ Z M r) (ξ Z (matrixAux_163 X Y d M) (arithmeticAllDegreesForm_8 X Y j)) = extIffAux_2 κ r (arithmeticAllDegreesForm_8 X Y j) := by
  have he : ∀ m, subMemL (fun i => arithmeticAllDegreesForm_8 X Y j (Y, i)) m ≤ subMemL (fun i => arithmeticAllDegreesForm_8 X Y j (X, i)) m := by
    intro m
    rw [subMembershipEq_34 hXY, subMembershipEqAdd_4 hXY]
    split_ifs <;> first | exact le_rfl | exact zero_le_one | (exfalso; omega)
  have hswap : (fun q : σ × Fin n => arithmeticAllDegreesForm_8 X Y j (Equiv.swap X Y q.1, q.2)) = arithmeticAllDegreesForm_8 Y X j := by
    funext ⟨l, i⟩
    by_cases h1 : l = X
    · subst h1
      simp [arithmeticAllDegreesForm_8, hXY, Ne.symm hXY]
    · by_cases h2 : l = Y
      · subst h2
        simp [arithmeticAllDegreesForm_8, hXY, Ne.symm hXY]
      · simp [arithmeticAllDegreesForm_8, Equiv.swap_apply_of_ne_of_ne h1 h2, h1, h2]
  rw [updateRowEq_3 hr hZImpl hM hXY hd he, hswap, ← updateRowEq hr hZImpl hM hXY hd hr₁, hr.gram Z _ r _ hZImpl (updateRowAux hM hXY hd)]
  exact (nNRealToRealEq κ r hXY j hr₂).symm
end Frames
end PrimeNeZeroCond_69
open Classical in
/-- 用归纳法证明条件 PrimeNeZeroCond_69。 -/ theorem topBot_10 : PrimeNeZeroCond_69 := by
  intro p _ _ W n ξ κ ζ hr A σ B _ _ _ _ _ Z w top bot k N s a β j θ c hZImpl hw hinj hI hP
  obtain ⟨B₀, uniformPoints_4, hB⟩ := hP.fib
  have hsep : ∀ β₁ β₂, top β₁ ≠ bot β₂ := fun β₁ β₂ h => Sum.inl_ne_inr (@hinj (.inl β₁) (.inr β₂) h)
  have hXY : top β ≠ bot β := hsep β β
  have hframe : ∀ t, IsFrame (matrixAux_83 top bot t w) := fun t => GaussianGeometryMethod.SubmodTopCond.matrixTop hinj t hw
  have hTopEq_14 : ∀ (t : WittVectorSubfieldCarrier p) {M : Matrix σ A (WittVectorSubfieldCarrier p)}, IsFrame M → IsFrame (matrixAux_163 (top β) (bot β) t M) :=
    fun t _ hM => GaussianGeometryMethod.SubmodTopCond.matrixTop (PrimeNeZeroCond_51.injectiveGt_8 hXY) t hM
  set S : σ → Prop := fun α => α = top β ∨ α = bot β with hS
  set e := arithmeticAllDegreesForm_8 (top β) (bot β) j with he
  have he0 : ∀ x : σ × Fin n, ¬ S x.1 → e x = 0 := fun x hx => by
    simp only [he, arithmeticAllDegreesForm_8]
    rw [ite_eq_right (fun h => hx (Or.inl h.1)), ite_eq_right (fun h => hx (Or.inr h.1))]
  have onePoint_33 : ∀ t, ξ Z (matrixAux_83 top bot t w) e = ξ Z (matrixAux_163 (top β) (bot β) t w) e := fun t =>
    PrimeNeZeroCond_51.rangeEmbeddingEq hr hZImpl S (hframe t) (hTopEq_14 t hw) (PrimeNeZeroCond_51.matrixEqTop_2 hinj β t w) he0
  have hsB : s.coeff 0 ∉ B₀ := fun h => Finset.disjoint_left.1 uniformPoints_4 h (Finset.mem_insert_self _ _)
  have hsmulA : ∀ t, ξ Z (matrixAux_83 top bot t w) (θ • e) = θ • ξ Z (matrixAux_83 top bot t w) e := fun t =>
    hr.smul Z _ θ e hZImpl (hframe t)
  refine ⟨hP.fin.smul θ, ?_, ?_, ?_⟩
  · rw [BinFm.monEnd.matMatIdEq, hsmulA]
    exact congrArg (θ • ·) ((hB _ hsB s rfl).1.trans (onePoint_33 s).symm)
  · refine Filter.eventually_cofinite.2 (B₀.finite_toSet.subset fun t ht => ?_)
    by_contra htBImpl
    apply ht
    rw [BinFm.monEnd.matMatIdEq, hsmulA]
    exact congrArg (θ • ·) ((hB t htBImpl _ (WittVector.teichmuller_coeff_zero p t)).1.trans (onePoint_33 _).symm)
  have torsionPoints : (θ • c).rHEqSupp ≤ θ * (eNNRealLeMetric n κ (fun i => e (top β, i)) - eNNRealLeMetric n κ fun i => e (bot β, i)) := by
    have h : (θ • c).rHEqSupp = θ * c.rHEqSupp := by
      simp [BinFm.monEnd.rHEqSupp, BinFm.monEnd.mat64, ENNReal.toReal_mul]
    rw [h]
    exact mul_le_mul_of_nonneg_left hP.dg θ.coe_nonneg
  have hpmAux : topBot_3 κ top bot (θ • e) = θ * (eNNRealLeMetric n κ (fun i => e (top β, i)) - eNNRealLeMetric n κ fun i => e (bot β, i)) := by
    unfold topBot_3
    rw [Finset.sum_eq_single β]
    · simp only [Ultralimits.eNNRealLeMetric, Pi.smul_apply, smul_eq_mul, NNReal.coe_mul, Finset.mul_sum, mul_sub]
      congr 1 <;> exact Finset.sum_congr rfl fun _ _ => by ring
    · intro β' _ hNeA
      have h1 : ∀ i, e (top β', i) = 0 := fun i => he0 _ (by
        rintro (h | h)
        · exact hNeA (Sum.inl_injective (@hinj (.inl β') (.inl β) h))
        · exact hsep β' β h)
      have h2 : ∀ i, e (bot β', i) = 0 := fun i => he0 _ (by
        rintro (h | h)
        · exact hsep β β' h.symm
        · exact hNeA (Sum.inr_injective (@hinj (.inr β') (.inr β) h)))
      simp [Ultralimits.eNNRealLeMetric, h1, h2]
    · simp
  have hvAux : ∀ v, cPair (ξ Z (matrixAux_83 top bot (N v : WittVectorSubfieldCarrier p) w) a) (ξ Z (matrixAux_83 top bot (N v : WittVectorSubfieldCarrier p) w) e) ≤
      c.intSubr (oneCl (N v : ZMod p)) (ξ Z (matrixAux_83 top bot (N v : WittVectorSubfieldCarrier p) w) a) := by
    intro v
    set u : WittVectorSubfieldCarrier p := (N v : WittVectorSubfieldCarrier p) with hu
    set M := matrixAux_83 top bot u w with hM
    obtain ⟨realA3, r, hθ₁, hsplit, hr₁, hr₂⟩ := PrimeNeZeroCond_69.subMembershipEq_21 hXY (hI β) j
    have hptAux : oneCl (N v : ZMod p) = ((u.coeff 0 : ResGeo.PFC p) : OnePoint (ResGeo.PFC p)) := by
      simp only [oneCl, hu, ← WittVector.constantCoeff_apply, map_intCast]
    have huB : u.coeff 0 ∉ B₀ := fun h =>
      Finset.disjoint_left.1 uniformPoints_4 h (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ v)))
    have hSLeUniv := hB _ huB u rfl
    have sqrtLog_7 : radius (ξ Z M e) ^ 2 = PrimeNeZeroCond_69.extIffAux_2 κ e e := by
      rw [← matEqPow]
      exact hr.gram Z M e e hZImpl (hframe u)
    have hLamEqAbsLeOfSqLeSq : radius (ξ Z w e) ^ 2 = PrimeNeZeroCond_69.extIffAux_2 κ e e := by
      rw [← matEqPow]
      exact hr.gram Z w e e hZImpl hw
    have hHframe : radius c = radius (ξ Z M e) := by
      rw [← BinFm.monEnd.matMatEq c ((u.coeff 0 : ResGeo.PFC p) : OnePoint (ResGeo.PFC p)), hSLeUniv.1, hM, onePoint_33]
    have hcon : PrimeNeZeroCond_69.extIffAux_2 κ e e ≤ c.intSubr (oneCl (N v : ZMod p)) (ξ Z M e) := by
      rw [← hLamEqAbsLeOfSqLeSq, hptAux, hM, onePoint_33]
      exact hSLeUniv.2
    have hlip := BinFm.monEnd.subLeDist c (oneCl (N v : ZMod p)) (ξ Z M e) (realA3 • ξ Z M e)
    have hdist : dist (ξ Z M e) (realA3 • ξ Z M e) = (1 - realA3) * radius (ξ Z M e) := by
      have h1 : (0 : ℝ) ≤ 1 - realA3 := by
        have := NNReal.coe_le_coe.2 hθ₁
        push_cast at this
        linarith
      have h2 : dist (ξ Z M e) (realA3 • ξ Z M e) ^ 2 = ((1 - realA3) * radius (ξ Z M e)) ^ 2 := by
        rw [intIoi, val3, matE2, matEqPow]
        ring
      exact (pow_left_inj₀ dist_nonneg (mul_nonneg h1 (valNN _)) two_ne_zero).1 h2
    have hcst : cPair (BinFm.monEnd.coeffEqSupp (BinFm.Frobenius.ofPerfectRing (ResGeo.PFC p) p) (ξ Z M r)) c = PrimeNeZeroCond_69.extIffAux_2 κ r e := by
      refine tendsto_nhds_unique (BinFm.monEnd.tendstoGtMat _ c) (tendsto_const_nhds.congr' ?_)
      refine Filter.eventually_cofinite.2 ((Set.Finite.insert OnePoint.infty ((insert (u.coeff 0) B₀).finite_toSet.image
        fun t : ResGeo.PFC p => (t : OnePoint (ResGeo.PFC p)))).subset ?_)
      intro x hx
      induction x using OnePoint.rec
      · exact Set.mem_insert _ _
      · rename_i t
        refine Set.mem_insert_of_mem _ ⟨t, ?_, rfl⟩
        by_contra htBImpl
        apply hx
        have hMemInsertOfMemEq_2 : t ∉ B₀ := fun h => htBImpl (Finset.mem_insert_of_mem h)
        have htu : t ≠ u.coeff 0 := fun h => htBImpl (h ▸ Finset.mem_insert_self _ _)
        set t' := WittVector.teichmuller p t
        have hd : IsUnit (t' - u) := by
          refine WittVector.isUnit_of_coeff_zero_ne_zero _ ?_
          rw [← WittVector.constantCoeff_apply, map_sub, WittVector.constantCoeff_apply, WittVector.constantCoeff_apply, WittVector.teichmuller_coeff_zero]
          exact sub_ne_zero.2 htu
        have h2 := PrimeNeZeroCond_51.rangeEmbeddingEq hr hZImpl S (hTopEq_14 (t' - u) (hframe u)) (hTopEq_14 t' hw)
          (PrimeNeZeroCond_51.topEq_22 hinj β t' u w) he0
        beta_reduce
        rw [BinFm.monEnd.zId3, (hB t hMemInsertOfMemEq_2 t' (WittVector.teichmuller_coeff_zero p t)).1, ← h2]
        exact (PrimeNeZeroCond_69.matrixEq_851 hr hZImpl (hframe u) hXY hd hr₁ j hr₂).symm
    have hza : ξ Z M a = (APF.RMA.box (realA3 • ξ Z M e) (ξ Z M r)) := by
      conv_lhs => rw [hsplit]
      rw [hr.add Z _ _ r hZImpl (hframe u), hr.smul Z _ realA3 e hZImpl (hframe u)]
    have prodMulDistribHprod := BinFm.monEnd.addBd8 c (oneCl (N v : ZMod p)) (realA3 • ξ Z M e) (ξ Z M r)
    rw [hcst, ← hza] at prodMulDistribHprod
    have hip : cPair (ξ Z M a) (ξ Z M e) = realA3 * PrimeNeZeroCond_69.extIffAux_2 κ e e + PrimeNeZeroCond_69.extIffAux_2 κ r e := by
      rw [hr.gram Z M a e hZImpl (hframe u)]
      conv_lhs => rw [hsplit]
      exact PrimeNeZeroCond_69.addEq_605 κ realA3 e r e
    have hsq : (1 - (realA3 : ℝ)) * radius (ξ Z M e) * radius (ξ Z M e) = (1 - realA3) * PrimeNeZeroCond_69.extIffAux_2 κ e e := by
      rw [mul_assoc, ← sq, sqrtLog_7]
    rw [hdist, hHframe, hsq] at hlip
    rw [hip]
    linarith
  have hv' : ∀ v, cPair (ξ Z (matrixAux_83 top bot (N v : WittVectorSubfieldCarrier p) w) a) (ξ Z (matrixAux_83 top bot (N v : WittVectorSubfieldCarrier p) w) (θ • e)) ≤
      (θ • c).intSubr (oneCl (N v : ZMod p)) (ξ Z (matrixAux_83 top bot (N v : WittVectorSubfieldCarrier p) w) a) := by
    intro v
    rw [hsmulA, matE2, BinFm.monEnd.mul37]
    exact mul_le_mul_of_nonneg_left (hvAux v) θ.coe_nonneg
  have hsum := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => hv' v
  linarith
end Arithmetic.AllDegreesForm.ModuleRealization.SaturatedFil
end
end

section -- P.M64135
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization.SaturatedFil
open APF APF.Ultralimits RMA Arithmetic.AllDegreesForm
namespace PrimeNeZeroCond_36
variable {p : ℕ} [Fact p.Prime]
/-- 证明模整数环的等式。 -/ theorem injGtMod {k : ℕ} {N : Fin k → ℤ} (hN : Function.Injective fun v => (N v : ZMod p)) :
    Function.Injective fun v => oneCl (N v : ZMod p) := by
  intro v v' h
  refine hN ?_
  have h' : algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) (N v) = algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) (N v') := Option.some_injective _ h
  exact (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective h'
/-- 以 ∑ v, dist (u v) (z v) 为上界。 -/ theorem distBound_196 {W : ResGeo.ResGG p} {k : ℕ} {N : Fin k → ℤ}
    (hN : Function.Injective fun v => (N v : ZMod p)) (u z : Fin k → W.M.F) (s : OnePoint (ResGeo.PFC p)) :
    dist (evalE7 p (fun v => oneCl (N v : ZMod p)) u s) (evalE7 p (fun v => oneCl (N v : ZMod p)) z s) ≤ ∑ v, dist (u v) (z v) := by
  classical
  have hi := injGtMod hN
  refine (ResGeo.distBd8 p _ _ _ s).trans_eq ?_
  rw [Finset.sum_image hi.injOn]
  simp only [hi.extend_apply]
/-- 改写后证明 radius (ξ Z w a) = radius (ξ Z w' a)。 -/ theorem amEqSupp [NeZero p] {W : ResGeo.ResGG p} {n : ℕ} {ζ : BotCases W n} {ξ : SubmodZModCarrier W n} {κ : ℝ}
    (hR : BaseSubmodZModBotData ζ ξ κ) {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ]
    (Z : A → MSS → ZMod (p ^ n)) {w w' : Matrix σ A (WittVectorSubfieldCarrier p)} (a : σ × Fin n → ℝ≥0) (hZImpl : LocU (fun ω α => Z α ω))
    (hw : IsFrame w) (hw' : IsFrame w') : radius (ξ Z w a) = radius (ξ Z w' a) := by
  have h := hR.gram Z w a a hZImpl hw
  have h' := hR.gram Z w' a a hZImpl hw'
  rw [ZeroSpace.matEqPow] at h h'
  rw [← h'] at h
  exact (pow_left_inj₀ (ZeroSpace.valNN _) (ZeroSpace.valNN _) two_ne_zero).1 h
end PrimeNeZeroCond_36
open PrimeNeZeroCond_36 in
/-- 用线性估计证明条件 PrimeNeZeroCond_36。 -/ theorem topBot_12 : PrimeNeZeroCond_36 := by
  intro p _ _ W n ξ κ ζ hR hE A σ B _ _ _ _ _ Z w a top bot k N u s hZImpl hw hinj hI hN hs
  set z : WittVectorSubfieldCarrier p → W.M.F := fun t => ξ Z (matrixAux_83 top bot t w) a
  set X := radius (ξ Z w a)
  have hX : 0 ≤ X := ZeroSpace.valNN _
  have hzs : radius (z s) = X := amEqSupp hR Z a hZImpl (GaussianGeometryMethod.SubmodTopCond.matrixTop hinj s hw) hw
  have hex := hE Z w a top bot k N s hZImpl hw hinj hI hN hs
  have hd := distBound_196 hN u (fun v => z (N v : WittVectorSubfieldCarrier p)) (onePointSubfield_2 s)
  have hip := matLeDist (z s) (evalE7 p (fun v => oneCl (N v : ZMod p)) (fun v => z (N v : WittVectorSubfieldCarrier p)) (onePointSubfield_2 s))
    (evalE7 p (fun v => oneCl (N v : ZMod p)) u (onePointSubfield_2 s))
  rw [matE (z s), matE (z s), hzs, dist_comm] at hip
  have hsum : ∑ v, X * (X - dist (u v) (z (N v : WittVectorSubfieldCarrier p))) = k * X ^ 2 - X * ∑ v, dist (u v) (z (N v : WittVectorSubfieldCarrier p)) := by
    simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.mul_sum]
    ring
  change ∑ v, X * (X - dist (u v) (z (N v : WittVectorSubfieldCarrier p))) - topBot_3 κ top bot a ≤ _
  rw [hsum]
  have := mul_le_mul_of_nonneg_left hd hX
  unfold topBot_3 at hex ⊢
  linarith
end Arithmetic.AllDegreesForm.ModuleRealization.SaturatedFil
end
end

section -- P.M93519
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization.SaturatedFil
open APF APF.Ultralimits RMA Arithmetic.AllDegreesForm
namespace PrimeNeZeroCond_44
/-- 求出 cPair (ξ Z w' a) (ξ Z w' a) 的等价表达式。 -/ theorem matrixEqPow_23 {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResGeo.ResGG p} {n : ℕ} {ζ : BotCases W n}
    {ξ : SubmodZModCarrier W n} {κ : ℝ} (hR : BaseSubmodZModBotData ζ ξ κ) {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ]
    [DecidableEq σ] {Z : A → MSS → ZMod (p ^ n)} (hZImpl : LocU (fun ω α => Z α ω)) {w w' : Matrix σ A (WittVectorSubfieldCarrier p)}
    (hw : IsFrame w) (hw' : IsFrame w') (a : σ × Fin n → ℝ≥0) : cPair (ξ Z w' a) (ξ Z w' a) = radius (ξ Z w a) ^ 2 := by
  rw [← matEqPow, hR.gram Z w' a a hZImpl hw', hR.gram Z w a a hZImpl hw]
/-- 给出 ∑ v, c.intSubr (N v) (u v) - c.rHEqSupp 的上界。 -/ theorem sumLeMatrix_3 {p : ℕ} [Fact p.Prime] (W : ResGeo.ResGG p) {k : ℕ}
    {N : Fin k → OnePoint (ResGeo.PFC p)} (hN : Function.Injective N) (u : Fin k → W.M.F)
    (c : BinFm.monEnd (BinFm.Frobenius.ofPerfectRing (ResGeo.PFC p) p) W.M) (hc : c.MatEnd) (s : OnePoint (ResGeo.PFC p)) :
    ∑ v, c.intSubr (N v) (u v) - c.rHEqSupp ≤ cPair (evalE7 p N u s) (c.rHBd s) := by
  classical
  have hle := (ResGeo.sm52 p (Finset.univ.image N) (Function.extend N u 0)).le c hc
  rw [BinFm.monEnd.TotalTop, Finset.sum_image hN.injOn] at hle
  simp only [hN.extend_apply] at hle
  have hSLeUniv := BinFm.monEnd.matBd5 c (ResGeo.sm34 p (Finset.univ.image N) (Function.extend N u 0)) s
  rw [ResGeo.smId2] at hSLeUniv
  unfold evalE7
  rw [matE]
  linarith
end PrimeNeZeroCond_44
open PrimeNeZeroCond_44 in
/-- 用线性估计证明条件 PrimeNeZeroCond_44。 -/ theorem topBot_16 : PrimeNeZeroCond_44 := by
  intro p _ _ W n ξ κ ζ hR hW A σ B _ _ _ _ _ Z w a top bot k N s hZImpl hw hinj hI hN hs
  obtain ⟨c, hc⟩ := hW Z w a top bot k N s hZImpl hw hinj hI hN hs
  have hK : Function.Injective (fun v => oneCl (N v : ZMod p)) := fun v v' h =>
    hN ((algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective (OnePoint.coe_injective h))
  have key := sumLeMatrix_3 W hK (fun v => ξ Z (matrixAux_83 top bot (N v : WittVectorSubfieldCarrier p) w) a) c hc.fin (onePointSubfield_2 s)
  rw [hc.fib] at key
  have hdegAux := hc.deg
  simp only [matrixEqPow_23 hR hZImpl hw (GaussianGeometryMethod.SubmodTopCond.matrixTop hinj _ hw), Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hdegAux
  linarith
end Arithmetic.AllDegreesForm.ModuleRealization.SaturatedFil
end
end

section -- P.M43215
namespace Arithmetic.AllDegreesForm
/-- 由 topBot_15 推出 PrimeNeZeroCond_28。 -/ theorem topBotLimRule : PrimeNeZeroCond_28 :=
  ModuleRealization.SaturatedFil.topBot_15 ModuleRealization.SaturatedFil.topBot_12 ModuleRealization.SaturatedFil.topBot_16
    ModuleRealization.SaturatedFil.topBot_14 ModuleRealization.SaturatedFil.topBot_13 ModuleRealization.SaturatedFil.topBot_10 ModuleRealization.SaturatedFil.limRule_4
    ModuleRealization.SaturatedFil.limAux_2 ModuleRealization.huToFinset
end Arithmetic.AllDegreesForm
end

section -- P.M83384
open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod
open APF NumberField
section Count
variable {F : Type} [Field F] [NumberField F]
/-- 给出 detLogIff 的逐点定义。 -/ private def detLogIff (B : Finset (Pair F)) (P : Nat.Primes) : Finset (𝓞 F →+* WittVectorSubfieldCarrier P) :=
  B.preimage (fun τ : 𝓞 F →+* WittVectorSubfieldCarrier P => (⟨P, τ⟩ : Pair F)) fun _ _ _ _ h => by simpa using h
omit [NumberField F] in
/-- 证明τ的等价条件。 -/ private theorem pairIff {B : Finset (Pair F)} {P : Nat.Primes} {τ : 𝓞 F →+* WittVectorSubfieldCarrier P} :
    τ ∈ detLogIff B P ↔ (⟨P, τ⟩ : Pair F) ∈ B := Finset.mem_preimage
omit [NumberField F] in
/-- 求出 (detLogIff B P).card 的等价表达式。 -/ private theorem cardEqFilter (B : Finset (Pair F)) (P : Nat.Primes) :
    (detLogIff B P).card = (B.filter fun x => x.1 = P).card := by
  classical
  refine (Finset.card_preimage _ _ _).trans
    (congrArg Finset.card (Finset.filter_congr fun x _ => ?_))
  constructor
  · rintro ⟨τ, rfl⟩
    rfl
  · obtain ⟨Q, τ⟩ := x
    rintro (rfl : Q = P)
    exact ⟨τ, rfl⟩
omit [NumberField F] in
/-- 给出 (B.card : ℝ) * (1 / 2) 的上界。 -/ private theorem cardLeImage (B : Finset (Pair F)) (w : Nat.Primes → ℝ)
    (hw : ∀ P, ((detLogIff B P).card : ℝ) ≤ w P) : (B.card : ℝ) * (1 / 2) ≤ ∑ P ∈ B.image Sigma.fst, w P * Real.log (P : ℕ) := by
  classical
  rw [Finset.card_eq_sum_card_image Sigma.fst B, Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun P _ => ?_
  rw [← cardEqFilter]
  have diffExp := APF.Ultralimits.PrimesCard2.logBd26 P.2
  calc ((detLogIff B P).card : ℝ) * (1 / 2) ≤ (detLogIff B P).card * Real.log (P : ℕ) := mul_le_mul_of_nonneg_left diffExp (Nat.cast_nonneg _)
    _ ≤ w P * Real.log (P : ℕ) := mul_le_mul_of_nonneg_right (hw P) (by linarith)
/-- 求出 Arithmetic.intHt m 的等价表达式。 -/ private theorem logEq_17 {m : ℤ} (hm : m ≠ 0) : Arithmetic.intHt m = Real.log (m.natAbs : ℝ) := by
  rw [Arithmetic.intHt, Nat.cast_natAbs, Int.cast_abs, max_eq_right]
  exact_mod_cast Int.one_le_abs hm
/-- 求出 Arithmetic.intHt (m ^ G) 的等价表达式。 -/ private theorem powEqMul_7 {m : ℤ} (hm : m ≠ 0) (G : ℕ) : Arithmetic.intHt (m ^ G) = G * Arithmetic.intHt m := by
  rw [logEq_17 (pow_ne_zero G hm), logEq_17 hm, Int.natAbs_pow, Nat.cast_pow, Real.log_pow]
/-- 化简后得到 padicValInt P (m ^ G) = G * padicValInt P m。 -/ private theorem padicInt2 (P : Nat.Primes) (m : ℤ) (G : ℕ) :
    padicValInt P (m ^ G) = G * padicValInt P m := by
  have := Fact.mk P.2
  simp only [padicValInt, Int.natAbs_pow, Nat.multiplicity_pow]
/-- 给出 primesAux_16 的逐点定义。 -/ private def primesAux_16 : Nat.Primes ↪ ℕ := ⟨fun P => (P : ℕ), Subtype.coe_injective⟩
/-- 以 Arithmetic.intHt m 为上界。 -/ private theorem padicValIntLeLog {m : ℤ} (hm : m ≠ 0) (s : Finset Nat.Primes) :
    ∑ P ∈ s, (padicValInt P m : ℝ) * Real.log (P : ℕ) ≤ Arithmetic.intHt m := by
  classical
  set h : ℕ → ℝ := fun p => (m.natAbs.factorization p : ℝ) * Real.log p with h_def
  have hnn : ∀ p, 0 ≤ h p := fun p => mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg p)
  rw [logEq_17 hm]
  calc ∑ P ∈ s, (padicValInt P m : ℝ) * Real.log (P : ℕ)
        = ∑ p ∈ s.map primesAux_16, h p := by
        rw [Finset.sum_map]
        refine Finset.sum_congr rfl fun P _ => ?_
        change _ = (m.natAbs.factorization (P : ℕ) : ℝ) * Real.log ((P : ℕ) : ℝ)
        rw [Nat.factorization_def _ P.2]
        rfl
    _ = ∑ p ∈ (s.map primesAux_16).filter (· ∈ m.natAbs.primeFactors), h p := by
        refine (Finset.sum_filter_of_ne fun p _ hp => ?_).symm
        rw [← Nat.support_factorization, Finsupp.mem_support_iff]
        intro h0
        exact hp (by simp [h_def, h0])
    _ ≤ ∑ p ∈ m.natAbs.primeFactors, h p := Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => (Finset.mem_filter.1 hp).2)
          fun p _ _ => hnn p
    _ = Real.log (m.natAbs : ℝ) := by
        rw [Real.log_nat_eq_sum_factorization, Finsupp.sum, Nat.support_factorization]
/-- 逐步推得素进赋值的等式。 -/ private theorem padicValIntGt (a : 𝓞 F) (ha : a ≠ 0) :
    PrimePadicValNatCond (fun P => (padicValInt P (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ F) (logNorm a) := by
  refine ⟨fun P => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), fun s => ?_⟩
  have hN : Algebra.norm ℤ a ≠ 0 := Algebra.norm_ne_zero_iff.2 ha
  calc ∑ P ∈ s, (padicValInt P (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ F * Real.log (P : ℕ)
        = (∑ P ∈ s, (padicValInt P (Algebra.norm ℤ a) : ℝ) * Real.log (P : ℕ)) / Module.finrank ℚ F := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun _ _ => div_mul_eq_mul_div _ _ _
    _ ≤ Arithmetic.intHt (Algebra.norm ℤ a) / Module.finrank ℚ F := div_le_div_of_nonneg_right (padicValIntLeLog hN s) (Nat.cast_nonneg _)
    _ = logNorm a := rfl
end Count
section Window
variable {A : SmMask} {n : ℕ} (S : SubRead A n)
/-- 证明 A.dim 为正。 -/ private theorem dimPos_2 (A : SmMask) : 0 < A.dim := zero_lt_one.trans_le A.one_le_dim
/-- 用多项式估计证明 (B.card : ℝ) ≤ 2 * X * A.dim。 -/ private theorem cardLeDim_2 (B : Finset A.PrA) (w : Nat.Primes → ℝ) {X : ℝ} (hX : PrimePadicValNatCond w X)
    (hw : ∀ P, ((detLogIff B P).card : ℝ) ≤ A.dim * w P) : (B.card : ℝ) ≤ 2 * X * A.dim := by
  have h := cardLeImage B (fun P => A.dim * w P) hw
  have hs := hX.2 (B.image Sigma.fst)
  have e : ∑ P ∈ B.image Sigma.fst, A.dim * w P * Real.log (P : ℕ) = A.dim * ∑ P ∈ B.image Sigma.fst, w P * Real.log (P : ℕ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _
  nlinarith [mul_le_mul_of_nonneg_left hs (dimPos_2 A).le]
/-- 逐步推得 S.EvalGtNcard m' q'。 -/ private theorem mulLeMulOfNonnegRightDimPos {m m' : ℝ} {q q' : A.PrA → Prop} (h : S.EvalGtNcard m q) (hm : m ≤ m')
    (hq : ∀ P ∈ S.W, q P → q' P) : S.EvalGtNcard m' q' := by
  obtain ⟨B, hB, coeffAux_55⟩ := h
  exact ⟨B, hB.trans (mul_le_mul_of_nonneg_right hm (dimPos_2 A).le), fun P hP logHt8 => hq P hP (coeffAux_55 P hP logHt8)⟩
/-- 逐步推得商的比较关系。 -/ private theorem mulGt_41 {f : A.PrA → ℝ} {g : Nat.Primes → ℝ} {X ε : ℝ} (hf : A.BelowA f g)
    (hg : PrimePadicValNatCond g X) (hε : 0 < ε) : S.EvalGtNcard (2 * X / ε) fun P => f P ≤ ε := by
  classical
  refine ⟨S.W.filter fun P => ε < f P, ?_, fun P hP logHt8 => not_lt.1 fun h => logHt8 (Finset.mem_filter.2 ⟨hP, h⟩)⟩
  have hX : PrimePadicValNatCond (fun P => g P / ε) (X / ε) := by
    refine ⟨fun P => div_nonneg (hg.1 P) hε.le, fun s => ?_⟩
    calc ∑ P ∈ s, g P / ε * Real.log (P : ℕ) = (∑ P ∈ s, g P * Real.log (P : ℕ)) / ε := by
          rw [Finset.sum_div]
          exact Finset.sum_congr rfl fun _ _ => div_mul_eq_mul_div _ _ _
      _ ≤ X / ε := div_le_div_of_nonneg_right (hg.2 s) hε.le
  have hw : ∀ P, ((detLogIff (S.W.filter fun P => ε < f P) P).card : ℝ) ≤ A.dim * (g P / ε) := by
    intro P
    rw [mul_div_assoc', le_div_iff₀ hε]
    calc _ = (detLogIff (S.W.filter fun P => ε < f P) P).card • ε := (nsmul_eq_mul _ _).symm
      _ ≤ ∑ τ ∈ detLogIff (S.W.filter fun P => ε < f P) P, f ⟨P, τ⟩ := Finset.card_nsmul_le_sum _ _ _ fun τ hτ => (Finset.mem_filter.1 (pairIff.1 hτ)).2.le
      _ ≤ A.dim * g P := hf.2 P _
  exact (cardLeDim_2 _ _ hX hw).trans_eq (by ring)
/-- 改写后证明商的比较关系。 -/ private theorem mulGt_58 (pc : NumFieldPrimesCond) {g : Nat.Primes → ℝ} {X ε : ℝ} (hg : PrimePadicValNatCond g X)
    (hε : 0 < ε) : S.EvalGtNcard (2 * X / ε) fun P => g P.1 ≤ ε := by
  refine mulGt_41 S (f := fun P => g P.1) ⟨fun P => hg.1 P.1, fun P s => ?_⟩ hg hε
  change ∑ sumLeSum ∈ s, g P ≤ A.dim * g P
  rw [Finset.sum_const, nsmul_eq_mul]
  have hs : (s.card : ℝ) ≤ A.dim := by
    unfold SmMask.dim
    exact_mod_cast (pc A.F).1 P s
  exact mul_le_mul_of_nonneg_right hs (hg.1 P)
end Window
/-- 清除分母后证明条件 HeightTransferCond_16。 -/ theorem monoAnd : HeightTransferCond_16 := by
  intro pc A n S
  classical
  refine
    { mono := fun h hm hq => mulLeMulOfNonnegRightDimPos S h hm hq
      and := fun {m m' q q'} h h' => ?_
      all := fun {ι} s m r h => ?_
      cardAux_4 := fun {m q} h hm => ?_
      of_forall := fun {q} h => ⟨∅, by simp, fun P hP _ => h P hP⟩
      hMulGt := fun hf hg hε => mulGt_41 S hf hg hε
      of_prime := fun hg hε => mulGt_58 S pc hg hε
      unit := fun u X hu hX => ?_
      ne := fun q => ?_
      depth := fun M X hM hX => ?_ }
  · obtain ⟨B, hB, hq⟩ := h
    obtain ⟨B', hB', hq'⟩ := h'
    refine ⟨B ∪ B', ?_, fun P hP logHt8 => ?_⟩
    · have h1 : ((B ∪ B').card : ℝ) ≤ (B.card : ℝ) + B'.card := by
        exact_mod_cast Finset.card_union_le B B'
      linarith
    · rw [Finset.mem_union, not_or] at logHt8
      exact ⟨hq P hP logHt8.1, hq' P hP logHt8.2⟩
  · have h' : ∀ i ∈ s, ∃ B : Finset A.PrA, (B.card : ℝ) ≤ m * A.dim ∧ ∀ P ∈ S.W, P ∉ B → r i P := h
    choose! B hB hr using h'
    refine ⟨s.biUnion B, ?_, fun P hP logHt8 i hi =>
      hr i hi P hP fun hPi => logHt8 (Finset.mem_biUnion.2 ⟨i, hi, hPi⟩)⟩
    calc ((s.biUnion B).card : ℝ) ≤ ((∑ i ∈ s, (B i).card : ℕ) : ℝ) := by
          exact_mod_cast Finset.card_biUnion_le
      _ = ∑ i ∈ s, ((B i).card : ℝ) := by push_cast; rfl
      _ ≤ ∑ _i ∈ s, m * A.dim := Finset.sum_le_sum hB
      _ = s.card * m * A.dim := by rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
  · obtain ⟨B, hB, hq⟩ := h
    have hm' : m * A.dim < S.W.card := by
      have h1 := hm
      unfold SubRead.card at h1
      rwa [lt_div_iff₀ (dimPos_2 A)] at h1
    have hlt : B.card < S.W.card := by exact_mod_cast hB.trans_lt hm'
    obtain ⟨P, hPW, logHt8⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    exact ⟨P, hPW, hq P hPW logHt8⟩
  · refine ⟨S.W.filter fun P => ¬ IsUnit (P.2 u), ?_, fun P hP logHt8 => not_not.1 fun h => logHt8 (Finset.mem_filter.2 ⟨hP, h⟩)⟩
    have hw : ∀ P, ((detLogIff (S.W.filter fun P => ¬ IsUnit (P.2 u)) P).card : ℝ) ≤ A.dim * ((padicValInt P (Algebra.norm ℤ u) : ℝ) / Module.finrank ℚ A.F) := by
      intro P
      have hc : ((detLogIff (S.W.filter fun P => ¬ IsUnit (P.2 u)) P).card : ℝ) ≤ (padicValInt P (Algebra.norm ℤ u) : ℝ) := by
        exact_mod_cast (pc A.F).2.2 P u _ hu fun τ hτ => (Finset.mem_filter.1 (pairIff.1 hτ)).2
      refine hc.trans_eq ?_
      have hd : (Module.finrank ℚ A.F : ℝ) ≠ 0 := (dimPos_2 A).ne'
      unfold SmMask.dim
      field_simp
    have hL := padicValIntGt u hu
    exact cardLeDim_2 _ _ ⟨hL.1, fun s => (hL.2 s).trans hX⟩ hw
  · have hc : ((S.W.filter fun P => P.1 = q).card : ℝ) ≤ A.dim := by
      have e := cardEqFilter (S.W.filter fun P => P.1 = q) q
      rw [Finset.filter_true_of_mem fun x hx => (Finset.mem_filter.1 hx).2] at e
      rw [← e]
      unfold SmMask.dim
      exact_mod_cast (pc A.F).1 q _
    exact ⟨S.W.filter fun P => P.1 = q, by rwa [one_mul], fun P hP logHt8 h => logHt8 (Finset.mem_filter.2 ⟨hP, h⟩)⟩
  · have hL := padicValIntGt M hM
    have hNM : Algebra.norm ℤ M ≠ 0 := Algebra.norm_ne_zero_iff.2 hM
    refine mulLeMulOfNonnegRightDimPos S (mulGt_58 S pc hL one_pos) (by rw [div_one]; linarith)
      fun P hP hg u G hu => ?_
    have := Fact.mk P.1.2
    have hu0 : u ≠ 0 := by
      rintro rfl
      exact hM (zero_dvd_iff.1 hu)
    have hNu : Algebra.norm ℤ u ≠ 0 := Algebra.norm_ne_zero_iff.2 hu0
    have hpowA : logNorm (u ^ G) = G * logNorm u := by
      simp only [logNorm, map_pow, powEqMul_7 hNu]
      ring
    refine ⟨hpowA, ?_⟩
    have hvAux : padicValInt P.1 (Algebra.norm ℤ u) ≤ padicValInt P.1 (Algebra.norm ℤ M) := ((padicValInt_dvd_iff _ _).1
        ((padicValInt_dvd _).trans (map_dvd (Algebra.norm ℤ) hu))).resolve_left hNM
    have hd : (0 : ℝ) < Module.finrank ℚ A.F := dimPos_2 A
    have hle : (padicValInt P.1 (Algebra.norm ℤ u) : ℝ) / Module.finrank ℚ A.F ≤ 1 := (div_le_div_of_nonneg_right (by exact_mod_cast hvAux) hd.le).trans hg
    have diffExp : Real.log (P.1 : ℕ) ≤ S.real18 := (S.hP P hP).2
    have hLogNonneg : 0 ≤ Real.log (P.1 : ℕ) := Real.log_natCast_nonneg _
    have key : (padicValInt P.1 (Algebra.norm ℤ u) : ℝ) / Module.finrank ℚ A.F * Real.log (P.1 : ℕ) ≤ S.real18 :=
      (mul_le_of_le_one_left hLogNonneg hle).trans diffExp
    rw [normFinrankPadicValInt, hpowA, map_pow, padicInt2]
    push_cast
    have hG : (0 : ℝ) ≤ G := Nat.cast_nonneg G
    have e : (G : ℝ) * (padicValInt P.1 (Algebra.norm ℤ u) : ℝ) / Module.finrank ℚ A.F *
        Real.log (P.1 : ℕ) = G * ((padicValInt P.1 (Algebra.norm ℤ u) : ℝ) / Module.finrank ℚ A.F * Real.log (P.1 : ℕ)) := by ring
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_left key hG]
end Arithmetic.AllDegreesForm.GaussianGeometryMethod
end
end

section -- P.M07612
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod
open APF APF.Ultralimits RMA NumberField modularCard
open Arithmetic.E (sm16 saMvP submodAux_21 ZMod2)
open Arithmetic.E.UFRep (eNNRealId)
/-- 选取 L 使 L * R = 1。 -/ private theorem mulEqMulVec {α β : Type} [Fintype α] [DecidableEq β]
    {φ : (α → ℤ) → β → ℤ} (h : ValFinty φ) : ∃ (L : Matrix β α ℤ) (R : Matrix α β ℤ), L * R = 1 ∧ ∀ v, φ v = L.mulVec v := by
  classical
  let f : (α → ℤ) →+ (β → ℤ) := AddMonoidHom.mk' φ h.1
  have hf : ∀ v, φ v = (Matrix.of fun b a => φ (Pi.single a 1) b).mulVec v := by
    intro v
    have hvAux : v = ∑ a, v a • Pi.single a (1 : ℤ) := by
      ext b
      simp [Finset.sum_apply, Pi.single_apply]
    have hs : φ v = ∑ a, v a • φ (Pi.single a 1) := by
      conv_lhs => rw [hvAux]
      change f _ = _
      rw [map_sum]
      exact Finset.sum_congr rfl fun a _ => map_zsmul f (v a) (Pi.single a 1)
    rw [hs]
    ext b
    simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
  choose u hu using fun b : β => h.2 (Pi.single b 1)
  refine ⟨Matrix.of fun b a => φ (Pi.single a 1) b, Matrix.of fun a b => u b a, ?_, hf⟩
  ext b b'
  have hb := congrFun ((hf (u b')).symm.trans (hu b')) b
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply] at hb
  simp only [Matrix.mul_apply, Matrix.of_apply, hb, Matrix.one_apply, Pi.single_apply]
/-- 化简后得到 w' α l' = ∑ l, w α l * (L l l' : R)。 -/ private theorem matrixCons_3 {R 𝒜 𝒜' σ : Type} [CommRing R] [Fintype 𝒜] [Fintype 𝒜']
    {φ : (𝒜' → ℤ) → 𝒜 → ℤ} {w : σ → 𝒜 → R} {w' : σ → 𝒜' → R}
    (h : TopBotCond φ w w') {L : Matrix 𝒜 𝒜' ℤ} (hL : ∀ v, φ v = L.mulVec v) (α : σ) (l' : 𝒜') : w' α l' = ∑ l, w α l * (L l l' : R) := by
  classical
  have hα := h.2 α (Pi.single l' 1)
  simp only [natDeg, hL] at hα
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using hα
/-- 利用外延性证明 IsFrame M。 -/ private theorem keyCoeff {p : ℕ} [Fact p.Prime] {σ 𝒜 𝒜' : Type} [Fintype 𝒜]
    (M : Matrix σ 𝒜 (WittVectorSubfieldCarrier p)) (N : Matrix 𝒜 𝒜' (WittVectorSubfieldCarrier p)) (h : IsFrame (M * N)) : IsFrame M := by
  have key : (fun α l' => ((M * N) α l').coeff 0) = (Matrix.vecMulLinear (N.map WittVector.constantCoeff)) ∘ fun α l => (M α l).coeff 0 := by
    ext α l'
    simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, ← WittVector.constantCoeff_apply, map_sum]
  unfold IsFrame at h ⊢
  rw [key] at h
  exact h.of_comp _
/-- 改写后证明积的等式。 -/ private theorem oneEq_86 {R' : Type} [Ring R'] {α β : Type} [Fintype α] [DecidableEq β]
    {L : Matrix β α ℤ} {R : Matrix α β ℤ} (h : L * R = 1) : L.map (Int.cast : ℤ → R') * R.map (Int.cast : ℤ → R') = 1 := by
  have hmapAux := Matrix.map_mul (L := L) (M := R) (f := Int.castRingHom R')
  rw [Int.coe_castRingHom] at hmapAux
  rw [← hmapAux, h]
  simp
/-- 用模整数环定义 isLocalFld。 -/ private def isLocalFld (q : ℕ) {α β : Type} [Fintype α] (L : Matrix β α ℤ) :
    (α → ZMod q) →+ (β → ZMod q) := (L.map (Int.cast : ℤ → ZMod q)).mulVecLin.toAddMonoidHom
/-- 改写后证明 (isLocalFld q L) 的满射性。 -/ private theorem surjectiveAux_15 (q : ℕ) {α β : Type} [Fintype α] [Finite β] [DecidableEq β]
    {L : Matrix β α ℤ} {R : Matrix α β ℤ} (h : L * R = 1) : Function.Surjective (isLocalFld q L) := by
  have := Fintype.ofFinite β
  intro y
  refine ⟨(R.map (Int.cast : ℤ → ZMod q)).mulVec y, ?_⟩
  change (L.map (Int.cast : ℤ → ZMod q)).mulVec ((R.map (Int.cast : ℤ → ZMod q)).mulVec y) = y
  rw [Matrix.mulVec_mulVec, oneEq_86 h, Matrix.one_mulVec]
/-- 利用外延性证明模整数环的等式。 -/ private theorem zModEqMulVec (q : ℕ) {α β : Type} [Fintype α] (L : Matrix β α ℤ) (x : α → ℤ) :
    isLocalFld q L (fun a => (x a : ZMod q)) = fun b => (L.mulVec x b : ZMod q) := by
  ext b
  simp [isLocalFld, Matrix.mulVec, dotProduct]
/-- 求出 isLocalFld q L x b 的等价表达式。 -/ private theorem zModEq_122 (q : ℕ) {α β : Type} [Fintype α] (L : Matrix β α ℤ) (x : α → ZMod q)
    (b : β) : isLocalFld q L x b = ∑ a, (L b a : ZMod q) * x a := by
  simp [isLocalFld, Matrix.mulVec, dotProduct]
/-- 求出 (Matrix.of fun α l' => P.2 (w' α l')) 的等价表达式。 -/ private theorem matrixCast_12 {A : SmMask} (P : A.PrA) {𝒜 𝒜' σ : Type} [Fintype 𝒜] [Fintype 𝒜']
    {φ : (𝒜' → ℤ) → 𝒜 → ℤ} {w : σ → 𝒜 → A.psIdl} {w' : σ → 𝒜' → A.psIdl} (h : TopBotCond φ w w')
    {L : Matrix 𝒜 𝒜' ℤ} (hL : ∀ v, φ v = L.mulVec v) : (Matrix.of fun α l' => P.2 (w' α l')) =
      (Matrix.of fun α l => P.2 (w α l)) * L.map (Int.cast : ℤ → WittVectorSubfieldCarrier P.1) := by
  ext α l'
  simp [Matrix.mul_apply, matrixCons_3 h hL α l', map_sum]
/-- 逐点验证条件 HeightTransferCond_11。 -/ theorem arithmeticCont : HeightTransferCond_11 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hPAux_14, -, -, -, -, -, -, oneInfty2, hZAux, hconstAux, -, -, hPAux_6,
    liftCond_216, -, primesCond_5, -, -, -, -⟩ := Arithmetic.E.arithmeticElimInr
  intro A n S P 𝒜 σ _ _ _ _ Z w a y e p hP hR
  obtain ⟨hF, hR⟩ := hR
  have hc := S.cont P hP
  have hred : ∀ (g : sgEquiv) (x : A.M.F), A.reduceFil P (g • x) = g • A.reduceFil P x := fun g x => SmMask.res5 P g x
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro y' e' p' he hp'
    refine ⟨hF, fun E hE => ?_⟩
    have h1 := hR E (primesCond_5 _ Z E p' p hE hp')
    have h2 : dist (A.reduceFil P y') (A.reduceFil P y) ≤ dist y' y := by
      simpa using (SmMask.distBd3 P).dist_le_mul y' y
    linarith [dist_triangle (A.reduceFil P y') (A.reduceFil P y) (S.mvPEqEval w a P E)]
  · intro x
    refine ⟨hF, fun E hE => ?_⟩
    have h1 : dist (A.reduceFil P y) (S.ξ P.1 E _ a) ≤ e := hR E hE
    change dist (A.reduceFil P (x • y)) (S.ξ P.1 E _ (x • a)) ≤ x * e
    rw [SmMask.resE, hc.matNeZero.smul _ _ _ _ hE.1 hF, RMA.distE]
    exact mul_le_mul_of_nonneg_left h1 x.coe_nonneg
  · intro b y' e' t hb ht
    refine ⟨hF, fun E hE => ?_⟩
    have h1 : dist (A.reduceFil P y) (S.ξ P.1 E _ a) ≤ e := hR E hE
    have h2 : dist (A.reduceFil P y') (S.ξ P.1 E _ b) ≤ e' := hb.2 E hE
    change dist (A.reduceFil P (APF.RMA.box y y')) (S.ξ P.1 E _ (a + b)) ≤ e + e' + t
    rw [hc.matNeZero.add _ _ _ _ hE.1 hF]
    set u := S.ξ P.1 E (Matrix.of fun α l => P.2 (w α l)) a
    set v := S.ξ P.1 E (Matrix.of fun α l => P.2 (w α l)) b
    have h3 := distBd (A.reduceFil P y) (A.reduceFil P y') u v
    linarith [dist_triangle (A.reduceFil P (APF.RMA.box y y')) (APF.RMA.box (A.reduceFil P y) (A.reduceFil P y')) (APF.RMA.box u v)]
  · intro 𝒜' _ _ Z' φ w' g p' hZImpl hoff hpullImpl
    obtain ⟨L, R, indepAux_39, hL⟩ := mulEqMulVec hpullImpl.1
    have hW := matrixCast_12 P hpullImpl hL
    have hF' : MatrixCond_2 P w' := by
      refine keyCoeff _ (R.map (Int.cast : ℤ → WittVectorSubfieldCarrier P.1)) ?_
      rw [hW, Matrix.mul_assoc, oneEq_86 indepAux_39, Matrix.mul_one]
      exact hF
    refine ⟨hF', fun E' hEImpl => ?_⟩
    have hq : ∀ ω, isLocalFld _ L (fun l => (Z' l ω : ZMod ((P.1 : ℕ) ^ n))) = fun β => (eNNRealId φ Z' β ω : ZMod ((P.1 : ℕ) ^ n)) := by
      intro ω
      rw [zModEqMulVec]
      ext β
      simp [eNNRealId, hL]
    have h1 := hconstAux _ Z' E' (p - p') (eNNRealId φ Z') (isLocalFld _ L) hEImpl (surjectiveAux_15 _ indepAux_39) hq
    have h2 := oneInfty2 _ _ _ _ _ _ h1 (liftCond_216 _ _ _ hoff)
    rw [sub_add_cancel] at h2
    have h3 := hZAux _ _ _ _ h2 (fun α => (hZImpl α).locA g) g⁻¹
    have hZZ : submodAux_21 g⁻¹ (submodAux_21 g Z) = Z := by
      rw [← hPAux_14, inv_mul_cancel]
      rfl
    rw [hZZ] at h3
    have h4 : dist (A.reduceFil P y) (S.ξ P.1 _ (Matrix.of fun α l => P.2 (w α l)) a) ≤ e := hR _ h3
    have hΦ : (fun α ω => isLocalFld _ L (fun l => E' l ω) α) = fun α ω => ∑ β, (L α β : ZMod ((P.1 : ℕ) ^ n)) * E' β ω := by
      funext α ω
      exact zModEq_122 _ L _ α
    have hback : (fun α => ResGeo.moveVar g (ResGeo.moveVar g⁻¹
        (fun ω => isLocalFld ((P.1 : ℕ) ^ n) L (fun l => E' l ω) α))) = fun α ω => isLocalFld _ L (fun l => E' l ω) α := by
      funext α
      exact funext fun ω => congrArg (fun ω => isLocalFld ((P.1 : ℕ) ^ n) L (fun l => E' l ω) α)
        (g.1.apply_symm_apply ω)
    have hU : ResGeo.LocU fun ω α => ∑ β, (L α β : ZMod ((P.1 : ℕ) ^ n)) * E' β ω := by
      simpa only [zModEq_122] using h1.1
    change dist (A.reduceFil P (g • y)) (S.ξ P.1 E' _ a) ≤ e
    rw [hW, ← hc.matNeZero.pull E' L _ a hEImpl.1 hU hF, ← hΦ, ← hback, ← hc.matNeZero.zMod_5 _ _ a g h3.1 hF, hred, dist_smul]
    exact h4
  · intro 𝒜' _ _ Z' φ w' g p' p'' hZImpl ⟨E₀, dist12⟩ hoff hpullImpl hs
    obtain ⟨L, R, indepAux_39, hL⟩ := mulEqMulVec hpullImpl.1
    have hW := matrixCast_12 P hpullImpl hL
    have hF' : MatrixCond_2 P w' := keyCoeff _ (L.map (Int.cast : ℤ → WittVectorSubfieldCarrier P.1)) (hW ▸ hF)
    refine ⟨hF', fun E' hEImpl => ?_⟩
    have hq : ∀ ω, isLocalFld _ L (fun l => (Z l ω : ZMod ((P.1 : ℕ) ^ n))) = fun β => (eNNRealId φ Z β ω : ZMod ((P.1 : ℕ) ^ n)) := by
      intro ω
      rw [zModEqMulVec]
      ext β
      simp [eNNRealId, hL]
    have h1 := hconstAux _ Z E₀ p (eNNRealId φ Z) (isLocalFld _ L) dist12 (surjectiveAux_15 _ indepAux_39) hq
    have h2 := hZAux _ _ _ _ h1 (fun β => (ResGeo.Loc.prodSubms hZImpl).comp fun v => φ v β) g
    have h3 := oneInfty2 _ _ _ _ _ _ h2 hoff
    have hΦ : (fun α ω => isLocalFld _ L (fun l => E₀ l ω) α) = fun α ω => ∑ β, (L α β : ZMod ((P.1 : ℕ) ^ n)) * E₀ β ω := by
      funext α ω
      exact zModEq_122 _ L _ α
    have hU : ResGeo.LocU fun ω α => ∑ β, (L α β : ZMod ((P.1 : ℕ) ^ n)) * E₀ β ω := by
      simpa only [zModEq_122] using h1.1
    have hOneBd24 : dist (A.reduceFil P (g • y))
        (S.ξ P.1 (fun α => ResGeo.moveVar g fun ω => isLocalFld _ L (fun l => E₀ l ω) α)
          (Matrix.of fun α l => P.2 (w' α l)) a) ≤ e := by
      rw [← hc.matNeZero.zMod_5 _ _ a g h1.1 hF', hΦ, hc.matNeZero.pull E₀ L _ a dist12.1 hU hF', ← hW, hred, dist_smul]
      exact hR E₀ dist12
    have hmodAux := hc.mod _ _ (Matrix.of fun α l => P.2 (w' α l)) a h3.1 hEImpl.1 hF'
    have hp : 0 ≤ p + p' := le_trans MeasureTheory.measureReal_nonneg h3.2
    have hp'' : 0 ≤ p'' := le_trans MeasureTheory.measureReal_nonneg hEImpl.2
    have diffExp : Real.log (((P.1 : ℕ) ^ n : ℕ) : ℝ) ≤ n * S.real18 := by
      rw [Nat.cast_pow, Real.log_pow]
      exact mul_le_mul_of_nonneg_left (S.hP P hP).2 (Nat.cast_nonneg n)
    have hH : ∀ α, √(ResGeo.H fun ω =>
        ResGeo.moveVar g (fun ω => isLocalFld _ L (fun l => E₀ l ω) α) ω - E' α ω) ≤ √(Real.binEntropy (p + p' + p'') + (p + p' + p'') * (n * S.real18)) := by
      intro α
      refine Real.sqrt_le_sqrt ?_
      have h5 := hPAux_6 _ Z' _ E' (p + p') p'' h3 hEImpl hs α
      have h6Aux := mul_le_mul_of_nonneg_left diffExp (add_nonneg hp hp'')
      linarith
    have hsum := Finset.sum_le_sum fun α (_ : α ∈ Finset.univ) => hH α
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
    have hpos : 0 ≤ 4 * ((S.lam : ℝ) * n * ∑ x, (a x : ℝ)) := by positivity
    have hOneBound_31 := hmodAux.trans (mul_le_mul_of_nonneg_left hsum hpos)
    change dist (A.reduceFil P (g • y)) (S.ξ P.1 E' _ a) ≤ _
    calc _ ≤ _ := dist_triangle _ _ _
      _ ≤ _ := add_le_add hOneBd24 hOneBound_31
      _ = _ := by
        rw [SubRead.binBd]
        ring
end Arithmetic.AllDegreesForm.GaussianGeometryMethod
end
end

section -- P.M16320
open MeasureTheory ProbabilityTheory
open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod
open APF APF.Ultralimits
open Arithmetic.E (castGtNeSec)
open Arithmetic.E.UFRep (eNNRealId)
namespace SubmodElimCond
/-- 用线性估计证明 Real.exp a / Real.exp b ≤ Real.exp (-x)。 -/ private theorem expBound_125 {a b x : ℝ} (h : a + x ≤ b) :
    Real.exp a / Real.exp b ≤ Real.exp (-x) := by
  rw [← Real.exp_sub]
  exact Real.exp_le_exp.2 (by linarith)
/-- 利用外延性证明指数函数的比较关系。 -/ private theorem measureEqZero_4 (z₁ : ℝ) :
    (mes4 z₁).real {v : ℤ | Real.exp z₁ < |(v : ℝ)|} = 0 := by
  rw [mes4, unifEqNcard (Set.finite_Icc _ _)]
  have e : Set.Icc (-⌊Real.exp z₁⌋) ⌊Real.exp z₁⌋ ∩ {v : ℤ | Real.exp z₁ < |(v : ℝ)|} = ∅ := by
    ext v
    simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_lt]
    rintro ⟨h1, h2⟩
    have h3 : |v| ≤ ⌊Real.exp z₁⌋ := abs_le.2 ⟨h1, h2⟩
    have h4 : ((|v| : ℤ) : ℝ) ≤ (⌊Real.exp z₁⌋ : ℝ) := by exact_mod_cast h3
    rw [Int.cast_abs] at h4
    exact h4.trans (Int.floor_le _)
  rw [e, Set.ncard_empty, Nat.cast_zero, zero_div]
/-- 给出 (u : ℝ) * |((v / (u : ℤ) : ℤ) : ℝ)| 的上界。 -/ private theorem mulLeAdd_28 (v : ℤ) {u : ℕ} (hu : 0 < u) :
    (u : ℝ) * |((v / (u : ℤ) : ℤ) : ℝ)| ≤ |(v : ℝ)| + u := by
  have hu' : (0 : ℤ) < u := by exact_mod_cast hu
  have e := Int.mul_ediv_add_emod v u
  have tendstoGtAtTop := Int.emod_nonneg v hu'.ne'
  have r1 := Int.emod_lt_of_pos v hu'
  have e' : (u : ℝ) * ((v / (u : ℤ) : ℤ) : ℝ) = v - ((v % (u : ℤ) : ℤ) : ℝ) := by
    have : ((u : ℤ) * (v / (u : ℤ)) : ℤ) = v - v % (u : ℤ) := by omega
    exact_mod_cast this
  have submodSubsetSpan : (0 : ℝ) ≤ ((v % (u : ℤ) : ℤ) : ℝ) := by exact_mod_cast tendstoGtAtTop
  have hOfRealEqDet : ((v % (u : ℤ) : ℤ) : ℝ) < u := by exact_mod_cast r1
  rw [← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) u), ← abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) u), e']
  calc |(v : ℝ) - ((v % (u : ℤ) : ℤ) : ℝ)| ≤ |(v : ℝ)| + |((v % (u : ℤ) : ℤ) : ℝ)| := abs_sub _ _
    _ ≤ |(v : ℝ)| + u := by rw [abs_of_nonneg submodSubsetSpan]; linarith
/-- 以 8 * Real.exp (-x) 为上界。 -/ theorem measureLeExp_11 (z z₁ x : ℝ) {u : ℕ} (hu : 0 < u) (hx : 0 ≤ x) (h₁ : Real.log u + x ≤ z₁)
    (h₂ : z₁ + x ≤ z) : fderivEqAdd (((mes4 z₁).prod (mes4 (z - Real.log u))).map fun c => c.1 + (u : ℤ) * c.2) (mes4 z) ≤ 8 * Real.exp (-x) := by
  set p := mes4 (z - Real.log u)
  set q := mes4 z₁ with hq
  have hu1 : 1 ≤ u := hu
  have hSpecEqFromSpec : (0 : ℝ) < u := by exact_mod_cast hu
  have hres := isProbMeasMeas (u := u) (by exact_mod_cast hu1)
  set sh : ℤ × ℤ → ℤ × ℤ := fun c => (c.1 + c.2 / (u : ℤ), c.2) with hsh
  set fractionMap : ℤ × ℤ → ℤ × ℤ := fun c => (c.1, c.2 % (u : ℤ)) with hrd
  set cbA : ℤ × ℤ → ℤ := fun c => (u : ℤ) * c.1 + c.2 with hcb
  have hcomp : ((fun c : ℤ × ℤ => c.1 + (u : ℤ) * c.2) ∘ Prod.swap) = cbA ∘ fractionMap ∘ sh := by
    funext c
    simp only [Function.comp, Prod.fst_swap, Prod.snd_swap, hcb, hrd, hsh]
    have := Int.mul_ediv_add_emod c.2 u
    linear_combination (-1 : ℤ) * this
  have hswap : (q.prod p).map (fun c => c.1 + (u : ℤ) * c.2) = ((p.prod q).map (fractionMap ∘ sh)).map cbA := by
    rw [← Measure.prod_swap, Measure.map_map Measurable.of_discrete measurable_swap, hcomp, Measure.map_map Measurable.of_discrete Measurable.of_discrete]
  have hu_le : (u : ℝ) ≤ Real.exp z₁ := by
    rw [← Real.exp_log hSpecEqFromSpec]
    exact Real.exp_le_exp.2 (by linarith)
  have hE1 : Real.exp z₁ / Real.exp z ≤ Real.exp (-x) := expBound_125 h₂
  have hE2Aux : (u : ℝ) / Real.exp z₁ ≤ Real.exp (-x) := by
    rw [← Real.exp_log hSpecEqFromSpec]
    exact expBound_125 h₁
  have hMap_3 : (u : ℝ) / Real.exp z ≤ Real.exp (-x) := (div_le_div_of_nonneg_right hu_le (Real.exp_pos z).le).trans hE1
  have hexpAux : Real.exp (z - Real.log u) = Real.exp z / u := by
    rw [Real.exp_sub, Real.exp_log hSpecEqFromSpec]
  have hA : fderivEqAdd ((p.prod q).map sh) (p.prod q) ≤ 4 * Real.exp (-x) := by
    have h := prodLeReal p p q (fun v y => y + v / (u : ℤ)) {v : ℤ | Real.exp z₁ < |(v : ℝ)|}
      (ε := 4 * Real.exp (-x)) (by positivity) fun v hvAux => ?_
    · rw [hq, measureEqZero_4, add_zero] at h
      exact h
    · simp only [Set.mem_ofPred_eq, not_lt] at hvAux
      refine (mesLeExp2 _ _).trans ?_
      rw [hexpAux, div_div_eq_mul_div, mul_assoc, mul_comm (|_|) (u : ℝ)]
      have hm := mulLeAdd_28 v hu
      calc 2 * ((u : ℝ) * |((v / (u : ℤ) : ℤ) : ℝ)|) / Real.exp z ≤ 2 * (Real.exp z₁ + Real.exp z₁) / Real.exp z := by
            gcongr
            linarith
        _ = 4 * (Real.exp z₁ / Real.exp z) := by ring
        _ ≤ 4 * Real.exp (-x) := by gcongr
  have hProdEq_9 : (p.prod q).map fractionMap = p.prod (q.map fun y => y % (u : ℤ)) := by
    have e := Measure.map_prod_map p q measurable_id
      (Measurable.of_discrete (f := fun y : ℤ => y % (u : ℤ)))
    rw [Measure.map_id] at e
    rw [e]
    rfl
  have hB : fderivEqAdd ((p.prod q).map (fractionMap ∘ sh)) (p.prod (q.map fun y => y % (u : ℤ))) ≤ 4 * Real.exp (-x) := by
    rw [← Measure.map_map Measurable.of_discrete Measurable.of_discrete, ← hProdEq_9]
    exact (ciSupLeApplyLe _ _ fractionMap).trans hA
  have := isProbabilityMeasureMeasure_2 z hu1
  have hC : fderivEqAdd (p.prod (q.map fun y => y % (u : ℤ))) (mesAux10 z u) ≤ 2 * Real.exp (-x) := by
    refine (prodLeAdd _ _ _ _).trans ?_
    rw [valEqZero39, zero_add]
    refine (mesLeExp z₁ hu1).trans ?_
    rw [mul_div_assoc]
    gcongr
  have hD : fderivEqAdd ((mesAux10 z u).map cbA) (mes4 z) ≤ 2 * Real.exp (-x) := by
    refine (recombinedLawBound z hu1).trans ?_
    rw [mul_div_assoc]
    gcongr
  rw [hswap]
  have hBC := (ciSupLeApplyLe _ _ cbA).trans ((addBd17 _ _ _).trans (add_le_add hB hC))
  have := addBd17 (((p.prod q).map (fractionMap ∘ sh)).map cbA) ((mesAux10 z u).map cbA) (mes4 z)
  linarith
/-- 逐点验证对数的等式。 -/ theorem measureEq_39 {𝒜 : Type} [Fintype 𝒜] (z z₁ : 𝒜 → ℝ) (u : ℕ) :
    (Measure.pi fun i => mes4 (Sum.elim z₁ (fun α => z α - Real.log u) i)).map
        (fun v α => v (.inl α) + (u : ℤ) * v (.inr α)) = Measure.pi fun α => ((mes4 (z₁ α)).prod (mes4 (z α - Real.log u))).map
        fun c => c.1 + (u : ℤ) * c.2 := by
  have e1 : (Measure.pi fun i => mes4 (Sum.elim z₁ (fun α => z α - Real.log u) i)) = ((Measure.pi fun α => mes4 (z₁ α)).prod
        (Measure.pi fun α => mes4 (z α - Real.log u))).map fun c => Sum.elim c.1 c.2 := by
    rw [ArHeights6.mesId15]
    congr 1
    funext i
    cases i <;> rfl
  have e2 := (measurePreserving_arrowProdEquivProdArrow ℤ ℤ 𝒜 (fun α => mes4 (z₁ α))
    (fun α => mes4 (z α - Real.log u))).map_eq
  have e3A := Measure.pi_map_pi (μ := fun α => (mes4 (z₁ α)).prod (mes4 (z α - Real.log u)))
    (f := fun _ (c : ℤ × ℤ) => c.1 + (u : ℤ) * c.2) fun _ => Measurable.of_discrete.aemeasurable
  rw [e1, ← e2, Measure.map_map Measurable.of_discrete (MeasurableEquiv.measurable _), Measure.map_map Measurable.of_discrete
      (Measurable.of_discrete.comp (MeasurableEquiv.measurable _)), ← e3A]
  rfl
end SubmodElimCond
open SubmodElimCond in
/-- 逐步推得条件 HeightTransferCond_15。 -/ theorem isProbabilityMeasureUnfold : HeightTransferCond_15 := by
  intro 𝒜 _ _ Z z z₁ u x hu hx hc hz
  have : IsProbabilityMeasure (castGtNeSec Z) := by
    unfold castGtNeSec
    infer_instance
  refine ⟨fun α => ((hc.1 (.inl α)).evalEqZero (hc.1 (.inr α))).comp fun c => c.1 + (u : ℤ) * c.2, ?_⟩
  have hPowEqMatrix : castGtNeSec (eNNRealId (fun v α => v (.inl α) + (u : ℤ) * v (.inr α)) Z) =
      (castGtNeSec Z).map fun v α => v (.inl α) + (u : ℤ) * v (.inr α) := by
    unfold castGtNeSec
    rw [Measure.map_map Measurable.of_discrete (msGt2 hc.1)]
    rfl
  have h0 := (ciSupLeApplyLe _ _ fun (v : 𝒜 ⊕ 𝒜 → ℤ) α => v (.inl α) + (u : ℤ) * v (.inr α)).trans hc.2
  have h1 := (mesLeSum _ (fun α => mes4 (z α))).trans
    (Finset.sum_le_sum fun α _ => measureLeExp_11 (z α) (z₁ α) x hu hx (hz α).1 (hz α).2)
  rw [← measureEq_39] at h1
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h1
  rw [hPowEqMatrix]
  have h2 := addBd17 ((castGtNeSec Z).map fun v α => v (.inl α) + (u : ℤ) * v (.inr α))
    ((Measure.pi fun i => mes4 (Sum.elim z₁ (fun α => z α - Real.log u) i)).map
      fun v α => v (.inl α) + (u : ℤ) * v (.inr α)) (Measure.pi fun α => mes4 (z α))
  have h3 : (0 : ℝ) ≤ Fintype.card 𝒜 * Real.exp (-x) := by positivity
  nlinarith
end Arithmetic.AllDegreesForm.GaussianGeometryMethod
end
end

section -- P.M73164
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod
open scoped NumberField BigOperators
open NumberField Arithmetic.modularCard
namespace NumFieldExpCond_2
variable {F : Type} [Field F] [NumberField F]
/-- 证明 Real.log (max 1 t) 非负。 -/ theorem logNonneg_56 (t : ℝ) : 0 ≤ Real.log (max 1 t) :=
  Real.log_nonneg (le_max_left _ _)
/-- 证明 max 1 t 为正。 -/ theorem maxPos_4 (t : ℝ) : 0 < max 1 t :=
  zero_lt_one.trans_le (le_max_left _ _)
/-- 证明对数的等价条件。 -/ theorem logIffMax (t X : ℝ) : Real.log (max 1 t) ≤ X ↔ max 1 t ≤ Real.exp X :=
  Real.log_le_iff_le_exp (maxPos_4 t)
/-- 证明 varLocalHeight x 非负。 -/ theorem valueNonneg_7 (x : 𝓞 F) : 0 ≤ varLocalHeight x := logNonneg_56 _
/-- 证明 max 1 (a * b) ≤ max 1 a * max 1 b。 -/ theorem maxBound_14 {a b : ℝ} (hb : 0 ≤ b) : max 1 (a * b) ≤ max 1 a * max 1 b :=
  max_le (one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _))
    (mul_le_mul (le_max_right _ _) (le_max_right _ _) hb (maxPos_4 a).le)
/-- 给出 varLocalHeight (x * y) 的上界。 -/ theorem mulLeAdd_4 (x y : 𝓞 F) : varLocalHeight (x * y) ≤ varLocalHeight x + varLocalHeight y := by
  unfold varLocalHeight
  rw [← Real.log_mul (maxPos_4 _).ne' (maxPos_4 _).ne']
  refine Real.log_le_log (maxPos_4 _) ?_
  push_cast
  exact (max_le_max le_rfl (house_mul_le _ _)).trans (maxBound_14 (house_nonneg _))
/-- 给出 varLocalHeight (x + y) 的上界。 -/ theorem addLeMax_9 (x y : 𝓞 F) : varLocalHeight (x + y) ≤ varLocalHeight x + varLocalHeight y + 1 := by
  unfold varLocalHeight
  have hA := le_max_left 1 (house (x : F))
  have hB := le_max_left 1 (house (y : F))
  have ha := le_max_right 1 (house (x : F))
  have hb := le_max_right 1 (house (y : F))
  have hle : max 1 (house ((x + y : 𝓞 F) : F)) ≤ 2 * (max 1 (house (x : F)) * max 1 (house (y : F))) := by
    push_cast
    refine max_le (by nlinarith) ((house_add_le _ _).trans (by nlinarith))
  have h2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (zero_lt_two : (0 : ℝ) < 2)
    linarith
  calc Real.log (max 1 (house ((x + y : 𝓞 F) : F)))
      ≤ Real.log (2 * (max 1 (house (x : F)) * max 1 (house (y : F)))) := Real.log_le_log (maxPos_4 _) hle
    _ = Real.log 2 + (Real.log (max 1 (house (x : F))) + Real.log (max 1 (house (y : F)))) := by
        rw [Real.log_mul two_ne_zero (mul_pos (maxPos_4 _) (maxPos_4 _)).ne', Real.log_mul (maxPos_4 _).ne' (maxPos_4 _).ne']
    _ ≤ _ := by linarith
/-- 化简后得到 varLocalHeight (-x) = varLocalHeight x。 -/ theorem houseCanonicalEmbeddingEq (x : 𝓞 F) : varLocalHeight (-x) = varLocalHeight x := by
  unfold varLocalHeight
  push_cast
  simp only [house, map_neg, norm_neg]
/-- 给出 |Algebra.norm ℚ x| 的上界。 -/ theorem normHouse (x : F) :
    |Algebra.norm ℚ x| ≤ house x ^ Module.finrank ℚ F := by
  rw [← InfinitePlace.sum_mult_eq, ← Finset.prod_pow_eq_pow_sum, ← InfinitePlace.prod_eq_abs_norm x]
  gcongr with w
  rw [← InfinitePlace.norm_embedding_eq]
  exact norm_embedding_le_house _ _
/-- 证明 logNorm x 非负。 -/ theorem logNonneg_3 (x : 𝓞 F) : 0 ≤ logNorm x :=
  div_nonneg (logNonneg_56 _) (Nat.cast_nonneg _)
/-- 逐步推得 logNorm x ≤ varLocalHeight x。 -/ theorem finrankFinrankPosLe (x : 𝓞 F) : logNorm x ≤ varLocalHeight x := by
  have hd : (0 : ℝ) < Module.finrank ℚ F := Nat.cast_pos.2 Module.finrank_pos
  unfold logNorm Arithmetic.intHt varLocalHeight
  rw [div_le_iff₀ hd, mul_comm, ← Real.log_pow]
  refine Real.log_le_log (maxPos_4 _) (max_le (one_le_pow₀ (le_max_left _ _)) ?_)
  have hn : |((Algebra.norm ℤ x : ℤ) : ℝ)| = ((|Algebra.norm ℚ (x : F)| : ℚ) : ℝ) := by
    rw [← Algebra.coe_norm_int]
    push_cast
    rfl
  rw [hn]
  exact (normHouse (x : F)).trans
    (pow_le_pow_left₀ (house_nonneg _) (le_max_right _ _) _)
/-- 改写后证明 logNorm x ≤ logNorm y。 -/ theorem arithmeticLeMax {x y : 𝓞 F} (hy : y ≠ 0) (hxy : x ∣ y) : logNorm x ≤ logNorm y := by
  obtain ⟨z, rfl⟩ := hxy
  have hz : z ≠ 0 := right_ne_zero_of_mul hy
  have hN : Algebra.norm ℤ z ≠ 0 := Algebra.norm_ne_zero_iff.2 hz
  have h1 : (1 : ℝ) ≤ |((Algebra.norm ℤ z : ℤ) : ℝ)| := by
    exact_mod_cast Int.one_le_abs hN
  unfold logNorm Arithmetic.intHt
  refine div_le_div_of_nonneg_right (Real.log_le_log (maxPos_4 _) (max_le_max le_rfl ?_))
    (Nat.cast_nonneg _)
  rw [map_mul, Int.cast_mul, abs_mul]
  exact le_mul_of_one_le_right (abs_nonneg _) h1
/-- 改写后证明 varLocalHeight (N : 𝓞 F) ≤ X。 -/ theorem mulBoundAux_99 (N : ℤ) {X : ℝ} (hX : 0 ≤ X) (hN : |(N : ℝ)| ≤ Real.exp X) :
    varLocalHeight (N : 𝓞 F) ≤ X := by
  have hc : ((N : 𝓞 F) : F) = (N : F) := map_intCast (algebraMap (𝓞 F) F) N
  unfold varLocalHeight
  rw [logIffMax, hc, house_intCast]
  exact max_le (Real.one_le_exp hX) (by exact_mod_cast hN)
/-- 证明 logFinrank_2 F 非负。 -/ theorem logFinrankNonneg : 0 ≤ logFinrank_2 F := by
  have hD : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  unfold logFinrank_2 logRootDiscr
  exact add_nonneg (by positivity) (div_nonneg (Real.log_nonneg hD) (Nat.cast_nonneg _))
/-- 给出 varLocalHeight (∑ i, f i) 的上界。 -/ theorem sumLeLog {ι : Type} [Fintype ι] (f : ι → 𝓞 F) {X : ℝ} (hX : 0 ≤ X)
    (hf : ∀ i, varLocalHeight (f i) ≤ X) : varLocalHeight (∑ i, f i) ≤ X + Real.log (Fintype.card ι + 1) := by
  have hi : ∀ i, house (f i : F) ≤ Real.exp X := fun i =>
    (le_max_right _ _).trans ((logIffMax _ _).1 (hf i))
  have hs : house ((∑ i, f i : 𝓞 F) : F) ≤ Fintype.card ι * Real.exp X := by
    push_cast
    refine (house_sum_le_sum_house _ _).trans ?_
    simpa using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hi i
  have he := Real.one_le_exp hX
  have hc : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  unfold varLocalHeight
  calc Real.log (max 1 (house ((∑ i, f i : 𝓞 F) : F)))
      ≤ Real.log ((Fintype.card ι + 1) * Real.exp X) := Real.log_le_log (maxPos_4 _) (max_le (by nlinarith) (by nlinarith))
    _ = X + Real.log (Fintype.card ι + 1) := by
        rw [Real.log_mul (by positivity) (Real.exp_pos X).ne', Real.log_exp, add_comm]
/-- 给出 varLocalHeight (∏ i, f i) 的上界。 -/ theorem prodLeCard {ι : Type} [Fintype ι] (f : ι → 𝓞 F) {X : ℝ}
    (hf : ∀ i, varLocalHeight (f i) ≤ X) : varLocalHeight (∏ i, f i) ≤ Fintype.card ι * X := by
  classical
  have key : ∀ s : Finset ι, varLocalHeight (∏ i ∈ s, f i) ≤ s.card * X := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have h1 := mulBoundAux_99 (F := F) 1 le_rfl (by simp)
      rw [Int.cast_one] at h1
      simpa only [Finset.prod_empty, Finset.card_empty, Nat.cast_zero, zero_mul] using h1
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
      push_cast
      linarith [mulLeAdd_4 (f a) (∏ i ∈ s, f i), hf a]
  simpa using key Finset.univ
end NumFieldExpCond_2
open NumFieldExpCond_2 in
/-- 由 F 推出 HeightTransferCond_22。 -/ theorem logNonnegMulBound : HeightTransferCond_22 := by
  intro F _ _ x y
  exact ⟨logNonneg_3 x, finrankFinrankPosLe x, mulLeAdd_4 x y, addLeMax_9 x y, houseCanonicalEmbeddingEq x,
    fun hy hxy => arithmeticLeMax hy hxy, fun N X hX hN => mulBoundAux_99 N hX hN, logFinrankNonneg, fun f X hX hf => ⟨sumLeLog f hX hf, prodLeCard f hf⟩⟩
end Arithmetic.AllDegreesForm.GaussianGeometryMethod
end
end

section -- P.M52811
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod
open APF APF.Ultralimits RMA NumberField modularCard
open Arithmetic.E (sm16 saMvP submodAux_21 ZMod2)
open Arithmetic.E.UFRep (eNNRealId)
/-- 求出 radius (W.actFil g z).negShift 的等价表达式。 -/ private theorem isoEqEq3 {K : Type} [Field K] (W : GsGeo K) (g : sgEquiv) (z : W.M.F) :
    radius (W.actFil g z).negShift = radius z.negShift := by
  have e : (W.actFil g z).negShift = W.actFil g z.negShift := by rw [L2F.negShift, W.sgMatEq]; rfl
  rw [e, RMA.radius, RMA.radius, ← (W.isoAux2 g).dist_eq z.negShift 0, W.exFilter]
/-- 给出 dist z (W.actFil g z) 的上界。 -/ private theorem distLeMul_52 {K : Type} [Field K] (W : GsGeo K) (g : sgEquiv) (z : W.M.F) :
    dist z (W.actFil g z) ≤ 2 * radius z.negShift := by
  have e : dist z (W.actFil g z) = dist z.negShift (W.actFil g z.negShift) := by
    rw [← L2F.dist17 z (W.actFil g z) (-z.mom1)]
    rfl
  have e0 : dist 0 (W.actFil g z.negShift) = radius z.negShift := by
    rw [← W.exFilter g, (W.isoAux2 g).dist_eq, dist_comm]
    rfl
  rw [e]
  calc dist z.negShift (W.actFil g z.negShift) ≤ dist z.negShift 0 + dist 0 (W.actFil g z.negShift) := dist_triangle _ _ _
    _ = 2 * radius z.negShift := by rw [e0, two_mul]; rfl
/-- 求出 radius (A.reduceFil P y).negShift 的等价表达式。 -/ private theorem resEq_32 {A : SmMask} (P : A.PrA) (y : A.M.F) :
    radius (A.reduceFil P y).negShift = radius y.negShift := by
  change radius ((A.reduceFil P y).shift (-(A.reduceFil P y).mom1)) = radius (y.shift (-y.mom1))
  rw [SmMask.resE2, ← SmMask.res9, SmMask.res3]
/-- 用模整数环定义 zMod_39。 -/ private def zMod_39 {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] (q : ℕ) (ψ : (𝒜 → ℤ) → 𝒜 → ℤ) :
    (𝒜 → ZMod q) →+ (𝒜 → ZMod q) where
  toFun u β := ∑ α, u α * (ψ (Pi.single α 1) β : ZMod q)
  map_zero' := by
    funext β
    simp
  map_add' u u' := by
    funext β
    simp [add_mul, Finset.sum_add_distrib]
/-- 分情况证明模整数环的等式。 -/ private theorem zModEq_169 {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] (q : ℕ)
    {ψ : (𝒜 → ℤ) → 𝒜 → ℤ} (hψ : ∀ v v', ψ (v + v') = ψ v + ψ v') (v : 𝒜 → ℤ) : zMod_39 q ψ (fun α => (v α : ZMod q)) = fun β => (ψ v β : ZMod q) := by
  let f : (𝒜 → ℤ) →+ (𝒜 → ℤ) := AddMonoidHom.mk' ψ hψ
  have hvAux : ψ v = ∑ α, v α • ψ (Pi.single α 1) := by
    change f v = ∑ α, v α • f (Pi.single α 1)
    conv_lhs => rw [← Finset.univ_sum_single v]
    rw [map_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [← map_zsmul]
    congr 1
    funext β
    by_cases hb : β = α <;> simp [hb]
  funext β
  rw [hvAux]
  simp [zMod_39, Finset.sum_apply]
/-- 逐点验证 (zMod_39 q ψ) 的满射性。 -/ private theorem surjectiveZMod {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] (q : ℕ)
    {ψ : (𝒜 → ℤ) → 𝒜 → ℤ} (hψ : ValFinty ψ) : Function.Surjective (zMod_39 q ψ) := by
  intro u
  choose k hk using fun α => ZMod.intCast_surjective (n := q) (u α)
  obtain ⟨v, hvAux⟩ := hψ.2 k
  refine ⟨fun α => (v α : ZMod q), ?_⟩
  rw [zModEq_169 q hψ.1, hvAux]
  exact funext hk
/-- 逐点验证条件 HeightTransferCond_10。 -/ theorem arithmeticRep : HeightTransferCond_10 := by
  intro hM hT hEvalGtElim A n S 𝒜 _ _ F
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, resAux_22, hVarArithVar, hVarArithVar_2, -⟩ :=
    Arithmetic.E.arithmeticElimInr
  refine ⟨?rep, ?mono, ?box, ?comp, ?move, ?sym⟩
  case rep =>
    intro σ _ _ w a y e p m h
    obtain ⟨B, hB, hw⟩ := h
    refine ⟨B, hB, fun P hP logHt8 E hE => ?_⟩
    obtain ⟨hfr, hd⟩ := hw P hP logHt8
    exact ⟨S.mvPEqEval w a P E, fun g hg => (hEvalGtElim S P w E hP hfr hE.1).fix a g hg, hd E hE⟩
  case mono =>
    intro y e p m e' p' m' h he hp hm
    exact (hM S).mono h hm fun P _ hq E hE => by
      obtain ⟨x, hx, hd⟩ := hq E ⟨hE.1, hE.2.trans hp⟩
      exact ⟨x, hx, hd.trans he⟩
  case box =>
    intro y y' e e' p m m' h h' hy hy'
    obtain ⟨-, -, hC⟩ := hT S y y' hy hy'
    refine (hM S).mono ((hM S).and ((hM S).and h h') hC) le_rfl fun P _ hq E hE => ?_
    obtain ⟨⟨hq, hq'⟩, -, ht, -⟩ := hq
    obtain ⟨u, hu, d1⟩ := hq E hE
    obtain ⟨u', hu', d2⟩ := hq' E hE
    refine ⟨(APF.RMA.box u u'), fun g hg => ?_, ?_⟩
    · change (A.rkBd P).actFil g (APF.RMA.box u u') = (APF.RMA.box u u')
      rw [GsGeo.sgAbsEq2]
      exact congrArg₂ (APF.RMA.box · ·) (hu g hg) (hu' g hg)
    · have powInj := RMA.distBd (A.reduceFil P y) (A.reduceFil P y') u u'
      have triA := dist_triangle (A.reduceFil P (APF.RMA.box y y')) (APF.RMA.box (A.reduceFil P y) (A.reduceFil P y')) (APF.RMA.box u u')
      linarith
  case comp =>
    intro y e p m φ hφ hL h
    refine (hM S).mono h le_rfl fun P _ hq E hE => ?_
    obtain ⟨u, hu, d1⟩ := hq E hE
    refine ⟨L2F.comp φ hφ u, fun g hg => ?_, ?_⟩
    · have e0 := Arithmetic.E.UnivFilterH.ExpBd.MatAlg.pushNegEq
        (⟨((A.rkBd P).act.hom g).app Unit, OrderHomClass.mono _⟩ : (A.rkBd P).M.Sub Unit →o (A.rkBd P).M.Sub Unit) ((A.rkBd P).rank_act g Unit)
        (((A.rkBd P).act.hom g).app Unit).map_top' hφ hL.continuous u
      exact e0.trans (congrArg (L2F.comp φ hφ) (hu g hg))
    · have e1 : A.reduceFil P (L2F.comp φ hφ y) = L2F.comp φ hφ (A.reduceFil P y) :=
        Arithmetic.E.UnivFilterH.ExpBd.MatAlg.pushNegEq (A.polyE P) (A.finrankBoundPolynomialIdentity P) (A.redEqTop2 P) hφ
          hL.continuous y
      rw [e1]
      refine ((L2F.lipschitzWith4 hφ hL).dist_le_mul _ _).trans ?_
      rw [NNReal.coe_one, one_mul]
      exact d1
  case move =>
    intro φ ψ g y e p p' m hloc hoff hψ hψφ h
    refine (hM S).mono h le_rfl fun P _ hq E hE => ?_
    have hgEImpl := resAux_22 _ (submodAux_21 g F) (eNNRealId φ F) _ p p' (hVarArithVar _ F E p hE hloc g) hoff
    have hEImpl := hVarArithVar_2 _ (eNNRealId φ F) (fun α => moveVar g (E α)) (p + p') F (zMod_39 _ ψ) hgEImpl
      (surjectiveZMod _ hψ) fun ω => by
        rw [zModEq_169 _ hψ.1]
        exact funext fun β => by
          rw [show (fun α => eNNRealId φ F α ω) = φ fun α => F α ω from rfl, hψφ]
    obtain ⟨x, hx, hd⟩ := hq _ hEImpl
    refine ⟨g⁻¹ • x, fun h hh => ?_, ?_⟩
    · have hk : (g * h * g⁻¹) • x = x := by
        refine hx _ fun β => ?_
        funext ω
        change zMod_39 _ ψ (fun α => moveVar g (E α) ((g * h * g⁻¹).1.symm ω)) β = zMod_39 _ ψ (fun α => moveVar g (E α) ω) β
        refine congrArg (fun v => zMod_39 _ ψ v β) (funext fun α => ?_)
        exact congrFun ((Arithmetic.E.UFRep.locEq_19 g h (E α)).trans (congrArg (moveVar g) (hh α))) ω
      rw [← mul_smul, show h * g⁻¹ = g⁻¹ * (g * h * g⁻¹) by group, mul_smul, hk]
    · rw [show A.reduceFil P (g⁻¹ • y) = g⁻¹ • A.reduceFil P y from SmMask.res5 P g⁻¹ y, dist_smul]
      exact hd
  case sym =>
    intro I g y e p m m' h hf
    refine (hM S).mono ((hM S).and h hf) le_rfl fun P _ ⟨hq, E, hE, hI⟩ => ?_
    obtain ⟨u, hu, hd⟩ := hq E hE
    have hr : A.reduceFil P (g • y) = g • A.reduceFil P y := SmMask.res5 P g y
    have hd' : dist (g • A.reduceFil P y) (g • u) ≤ e := by rwa [dist_smul]
    refine ⟨_, fun ω α => moveVar g (E α) ω, g • u, hI, fun h hh => ?_, fun g' _ => ?_, hr ▸ hd'⟩
    · have hk : ∀ α, moveVar (g⁻¹ * h * g) (E α) = E α := fun α => by
        funext ω
        have e1 := congrFun (congrFun hh (g.1 ω)) α
        have hω : (g⁻¹ * h * g).1.symm ω = g.1.symm (h.1.symm (g.1 ω)) := by
          rw [Equiv.symm_apply_eq]
          simp [Equiv.Perm.mul_apply, Equiv.Perm.inv_def]
        change E α ((g⁻¹ * h * g).1.symm ω) = E α ω
        rw [hω]
        simpa [moveVar] using e1
      rw [← mul_smul, show h * g = g * (g⁻¹ * h * g) by group, mul_smul, hu _ hk]
    · have hz := distLeMul_52 (A.rkBd P) g' (g • A.reduceFil P y)
      rw [show (A.rkBd P).actFil g' (g • A.reduceFil P y) = g' • g • A.reduceFil P y from rfl] at hz
      have hc : radius (g • A.reduceFil P y).negShift = radius y.negShift := (isoEqEq3 (A.rkBd P) g (A.reduceFil P y)).trans (resEq_32 P y)
      have h1 := dist_triangle4 (g • u) (g • A.reduceFil P y) (g' • g • A.reduceFil P y) (g' • g • u)
      have h2 : dist (g' • g • A.reduceFil P y) (g' • g • u) ≤ e := by rwa [dist_smul]
      rw [dist_comm] at hd'
      linarith
end Arithmetic.AllDegreesForm.GaussianGeometryMethod
end
end

section -- P.M46325
open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod
open APF APF.Ultralimits
open Arithmetic.E (sm16 LocMes saMvP submodAux_21 ZMod2 MesEquiv SubmodExpCond NeZeroSubmodCond_6 SubmodDependsOnCond_2 SubmodSubgroupEquivCond_5)
open Arithmetic.E.UFRep (eNNRealId)
namespace SubmodFamCond
variable {𝒜 : Type}
/-- 根据条件分段定义 submodAux_364。 -/ def submodAux_364 [DecidableEq 𝒜] (f : (𝒜 → ℤ) → 𝒜 → ℤ) (Z : 𝒜 → sm16) (t : Finset 𝒜) : 𝒜 → sm16 :=
  fun α ω => Z α ω + if α ∈ t then f (fun β => Z β ω) α else 0
/-- 逐点验证 submodAux_364 f Z ∅ = Z。 -/ theorem submodEqZ_5 [DecidableEq 𝒜] (f : (𝒜 → ℤ) → 𝒜 → ℤ) (Z : 𝒜 → sm16) : submodAux_364 f Z ∅ = Z := by
  funext α ω
  simp [submodAux_364]
/-- 求出 submodAux_364 f Z Finset.univ 的等价表达式。 -/ theorem submodEqAdd_6 [Fintype 𝒜] [DecidableEq 𝒜] (f : (𝒜 → ℤ) → 𝒜 → ℤ) (Z : 𝒜 → sm16) :
    submodAux_364 f Z Finset.univ = eNNRealId (fun v => v + f v) Z := by
  funext α ω
  simp [submodAux_364, eNNRealId]
/-- 化简后得到 submodAux_364 f Z t β ω = Z β ω。 -/ theorem submodEq_179 [DecidableEq 𝒜] {s : Set 𝒜} {f : (𝒜 → ℤ) → 𝒜 → ℤ}
    (rEqZero : ∀ v, ∀ α ∉ s, f v α = 0)
    (Z : 𝒜 → sm16) (t : Finset 𝒜) (ω : MSS) {β : 𝒜} (hβ : β ∉ s) : submodAux_364 f Z t β ω = Z β ω := by
  simp [submodAux_364, rEqZero _ β hβ]
/-- 求出 submodAux_364 f Z (insert a t) 的等价表达式。 -/ theorem submodEqUpdate [DecidableEq 𝒜] {s : Set 𝒜} {f : (𝒜 → ℤ) → 𝒜 → ℤ}
    (hfsImpl : ∀ α, DependsOn (fun v => f v α) sᶜ) (rEqZero : ∀ v, ∀ α ∉ s, f v α = 0)
    (Z : 𝒜 → sm16) {a : 𝒜} {t : Finset 𝒜} (ha : a ∉ t) : submodAux_364 f Z (insert a t) = Function.update (submodAux_364 f Z t) a
      (fun ω => submodAux_364 f Z t a ω + f (fun β => submodAux_364 f Z t β ω) a) := by
  funext α ω
  have key : f (fun β => submodAux_364 f Z t β ω) a = f (fun β => Z β ω) a := hfsImpl a fun β hβ => submodEq_179 rEqZero Z t ω hβ
  by_cases h : α = a
  · subst h
    simp only [Function.update_self]
    rw [key]
    simp [submodAux_364, ha]
  · simp [submodAux_364, h]
/-- 分情况证明DependsOn的等式。 -/ theorem dependsOnGt_2 {s : Set 𝒜} {f : (𝒜 → ℤ) → 𝒜 → ℤ}
    (hfsImpl : ∀ α, DependsOn (fun v => f v α) sᶜ) (rEqZero : ∀ v, ∀ α ∉ s, f v α = 0) (a : 𝒜) : DependsOn (fun v => f v a) ({a}ᶜ : Set 𝒜) := by
  by_cases ha : a ∈ s
  · refine (hfsImpl a).mono fun β hβ => ?_
    rintro rfl
    exact hβ ha
  · intro v w _
    simp only [rEqZero v a ha, rEqZero w a ha]
/-- 用归纳法证明关于指数函数的断言。 -/ theorem submodCard_13 [Fintype 𝒜] [DecidableEq 𝒜] (hAdd : SubmodDependsOnCond_2) {Z : 𝒜 → sm16} {z : 𝒜 → ℝ} {x : ℝ}
    (hZImpl : LocMes Z z 0)
    {s : Set 𝒜} {f : (𝒜 → ℤ) → 𝒜 → ℤ}
    (hfsImpl : ∀ α, DependsOn (fun v => f v α) sᶜ) (rEqZero : ∀ v, ∀ α ∉ s, f v α = 0)
    (prodMulDistribHprod : ∀ v : 𝒜 → ℤ, (∀ β, |(v β : ℝ)| ≤ Real.exp (z β)) → ∀ α, |(f v α : ℝ)| ≤ Real.exp (z α - x))
    (t : Finset 𝒜) : LocMes (submodAux_364 f Z t) z (t.card * (2 * Real.exp (-x))) := by
  induction t using Finset.induction_on with
  | empty => simpa [submodEqZ_5] using hZImpl
  | insert a t ha ih =>
    have h := hAdd (submodAux_364 f Z t) z _ ih a (fun v => f v a)
      (dependsOnGt_2 hfsImpl rEqZero a) (Real.exp (z a - x)) fun v hvAux => prodMulDistribHprod v hvAux a
    rw [← submodEqUpdate hfsImpl rEqZero Z ha] at h
    have e : 2 * Real.exp (z a - x) / Real.exp (z a) = 2 * Real.exp (-x) := by
      rw [mul_div_assoc, ← Real.exp_sub]
      congr 2
      ring
    refine ⟨h.1, h.2.trans (le_of_eq ?_)⟩
    rw [e, Finset.card_insert_of_notMem ha]
    push_cast
    ring
/-- 给出 ((p ^ n : ℕ) : ℝ) 的上界。 -/ theorem powLeExp2 {p : ℕ} (hp : 0 < p) {real18 : ℝ} (h : Real.log p ≤ real18) (n : ℕ) :
    ((p ^ n : ℕ) : ℝ) ≤ Real.exp (n * real18) := by
  have h1 : (p : ℝ) ≤ Real.exp real18 := (Real.log_le_iff_le_exp (by exact_mod_cast hp)).1 h
  rw [Real.exp_nat_mul]
  push_cast
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) h1 n
/-- 以 2 * Fintype.card 𝒜 * Real.exp (L - x) 为上界。 -/ theorem expLeCard_4 [Fintype 𝒜] {z : 𝒜 → ℝ} {x L : ℝ} (hx : ∀ α, x ≤ z α) {q : ℕ}
    (hq : (q : ℝ) ≤ Real.exp L) : ∑ α : 𝒜, (if q = 1 then 0 else 2 * (q : ℝ) / Real.exp (z α)) ≤ 2 * Fintype.card 𝒜 * Real.exp (L - x) := by
  have term : ∀ α : 𝒜, (if q = 1 then 0 else 2 * (q : ℝ) / Real.exp (z α)) ≤ 2 * Real.exp (L - x) := by
    intro α
    split_ifs
    · positivity
    · calc 2 * (q : ℝ) / Real.exp (z α) ≤ 2 * (q : ℝ) / Real.exp x := div_le_div_of_nonneg_left (by positivity) (Real.exp_pos x)
              (Real.exp_le_exp.2 (hx α))
        _ ≤ 2 * Real.exp L / Real.exp x := by gcongr
        _ = 2 * Real.exp (L - x) := by rw [Real.exp_sub]; ring
  calc ∑ α : 𝒜, (if q = 1 then 0 else 2 * (q : ℝ) / Real.exp (z α))
      ≤ ∑ _α : 𝒜, 2 * Real.exp (L - x) := Finset.sum_le_sum fun α _ => term α
    _ = 2 * Fintype.card 𝒜 * Real.exp (L - x) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring
end SubmodFamCond
open SubmodFamCond in
/-- 逐步推得条件 HeightTransferCond_14。 -/ theorem arithmeticPos_3 : HeightTransferCond_14 := by
  obtain ⟨-, -, -, -, -, -, hAdd, -, -, -, -, -, -, -, hclosedAux_4, hHasDerivAtEqDifferentiableAt_2, -, -, -, -, -, -, -, -, -, -, -,
    -, -, arithmeticAux_375⟩ := Arithmetic.E.arithmeticElimInr
  intro 𝒜 _ _ Z z x hZImpl
  refine ⟨fun {A} {n} S hx => ?_, fun s f hfsImpl rEqZero prodMulDistribHprod => ?_⟩
  · intro P hP
    have hp : 0 < (P.1 : ℕ) := P.1.2.pos
    have hR := hclosedAux_4 Z z 0 hZImpl (fun _ => (P.1 : ℕ) ^ n) fun _ => Nat.one_le_pow _ _ hp
    have hR' : MesEquiv Z (fun _ => (P.1 : ℕ) ^ n) (2 * Fintype.card 𝒜 * Real.exp (n * S.real18 - x)) := by
      unfold MesEquiv at hR ⊢
      refine hR.trans ?_
      rw [zero_add]
      exact expLeCard_4 hx (powLeExp2 hp (S.hP P hP).2 n)
    exact hHasDerivAtEqDifferentiableAt_2 _ Z _ hZImpl.1 hR'
  · obtain ⟨g, hg⟩ := arithmeticAux_375 Z _ z 0 _ hZImpl (submodCard_13 hAdd hZImpl hfsImpl rEqZero prodMulDistribHprod Finset.univ)
    refine ⟨g, ?_⟩
    rw [submodEqAdd_6] at hg
    unfold saMvP at hg ⊢
    refine hg.trans (le_of_eq ?_)
    rw [Finset.card_univ]
    ring
end Arithmetic.AllDegreesForm.GaussianGeometryMethod
end
end

section -- P.M72817
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod
open APF APF.Ultralimits RMA CAT0
namespace PlaceMatrixCond
/-- 求出 (APF.RMA.box u w).negShift 的等价表达式。 -/
theorem addEqNegAddRevEq {L : Type*} [CRL L] (u w : L2F L) : (APF.RMA.box u w).negShift = (APF.RMA.box u.negShift w.negShift) := by
  symm
  rw [L2F.negShift, L2F.negShift, L2F.negShift, L2F.natAbsE2, RMA.boxMidEqL, L2F.natAbsE2, RMA.boxMidEqL, L2F.natAbsE, L2F.addE, neg_add_rev]
/-- 用多项式估计证明 s ^ 2 - 2 * e ≤ D ^ 2。 -/ theorem powBoundAux_539 {s D e : ℝ} (h : s ^ 2 - e ≤ s * D) : s ^ 2 - 2 * e ≤ D ^ 2 := by nlinarith [sq_nonneg (D - s)]
variable {𝔏 : Type} [CRL 𝔏] (v : GeoPlace 𝔏)
/-- 逐步推得半径的比较关系。 -/ theorem distBound_248 {x x' : L2F 𝔏} {c : ℝ} (h : v.b x' (v.isUnitIffEval x) - cPair x.negShift x'.negShift ≤ c)
    (h' : v.b x (v.isUnitIffEval x') - cPair x'.negShift x.negShift ≤ c) :
    dist x.negShift x'.negShift ^ 2 - 6 * c - 4 * (radius x.negShift * √c) ≤ dist (v.isUnitIffEval x) (v.isUnitIffEval x') ^ 2 := by
  have short : ∀ y z, dist (v.isUnitIffEval y) (v.isUnitIffEval z) ≤ dist y.negShift z.negShift := fun y z => (v.intgIdL y z).1
  have two : (APF.RMA.box x ((2 : ℝ≥0) • x')).negShift = (APF.RMA.box x.negShift ((2 : ℝ≥0) • x'.negShift)) := by rw [addEqNegAddRevEq, L2F.eqNeSimpEq]
  have hMatrixEqBy_27 : cPair x.negShift x'.negShift + 2 * radius x'.negShift ^ 2 ≤ cPair x'.negShift (APF.RMA.box x.negShift ((2 : ℝ≥0) • x'.negShift)) := by
    have := matBd x'.negShift x.negShift ((2 : ℝ≥0) • x'.negShift)
    rwa [matE2, matEqPow, matE, NNReal.coe_ofNat] at this
  have d₀₁ : dist (v.isUnitIffEval (APF.RMA.box x x')) (v.isUnitIffEval x) ≤ radius x'.negShift := E.ValMvP.distBound_93 v x x'
  have d₁₂ : dist (v.isUnitIffEval (APF.RMA.box x x')) (v.isUnitIffEval (APF.RMA.box x ((2 : ℝ≥0) • x'))) ≤ radius x'.negShift := by
    refine (short _ _).trans ?_
    have e : (2 : ℝ≥0) • x'.negShift = (APF.RMA.box x'.negShift x'.negShift) := by
      simpa only [one_smul, one_add_one_eq_two] using (add5 1 1 x'.negShift).symm
    rw [two, addEqNegAddRevEq, e]
    simpa only [dist_self, zero_add, dist4] using distBd x.negShift x'.negShift x.negShift (APF.RMA.box x'.negShift x'.negShift)
  have hDistEqBy_21 : radius x'.negShift ^ 2 - 2 * (c / 2) ≤ (dist (v.isUnitIffEval x) (v.isUnitIffEval (APF.RMA.box x ((2 : ℝ≥0) • x'))) / 2) ^ 2 := by
    refine powBoundAux_539 ?_
    have evalBd := (abs_le.1 (E.ValMvP.subLeDist_10 v x' (v.isUnitIffEval x) (v.isUnitIffEval (APF.RMA.box x ((2 : ℝ≥0) • x'))))).1
    have low := (v.matEqDist x' (APF.RMA.box x ((2 : ℝ≥0) • x'))).1
    rw [two] at low
    linarith
  have opTgt : dist (v.isUnitIffEval (APF.RMA.box x x')) (mid (v.isUnitIffEval x) (v.isUnitIffEval (APF.RMA.box x ((2 : ℝ≥0) • x')))) ≤ √c := by
    refine Real.le_sqrt_of_sq_le ((distBd20 _ _ _).trans ?_)
    have h₁ := pow_le_pow_left₀ dist_nonneg d₀₁ 2
    have h₂ := pow_le_pow_left₀ dist_nonneg d₁₂ 2
    linarith
  have signE : radius x.negShift ^ 2 - 2 * (c + radius x.negShift * √c) ≤
      dist (v.isUnitIffEval x') (mid (v.isUnitIffEval x) (v.isUnitIffEval (APF.RMA.box x ((2 : ℝ≥0) • x')))) ^ 2 := by
    refine powBoundAux_539 ?_
    have evalBd := (abs_le.1 (E.ValMvP.subLeDist_10 v x (v.isUnitIffEval x') (v.isUnitIffEval (APF.RMA.box x x')))).1
    have low := (v.matEqDist x (APF.RMA.box x x')).1
    have sup := matBd x.negShift x.negShift x'.negShift
    have triA := mul_le_mul_of_nonneg_left ((dist_triangle_right (v.isUnitIffEval x') (v.isUnitIffEval (APF.RMA.box x x')) _).trans
      (add_le_add le_rfl opTgt)) (valNN x.negShift)
    rw [addEqNegAddRevEq] at low
    rw [matEqPow] at sup
    rw [matE] at h'
    linarith
  have side : dist (v.isUnitIffEval x') (v.isUnitIffEval (APF.RMA.box x ((2 : ℝ≥0) • x'))) ^ 2 ≤ radius x.negShift ^ 2 + radius x'.negShift ^ 2 + 2 * cPair x.negShift x'.negShift := by
    refine (pow_le_pow_left₀ dist_nonneg (short _ _) 2).trans ?_
    rw [two, intIoi, powEqMat, val3, matE2, NNReal.coe_ofNat]
    linarith
  have cn := distBd20 (v.isUnitIffEval x) (v.isUnitIffEval (APF.RMA.box x ((2 : ℝ≥0) • x'))) (v.isUnitIffEval x')
  rw [intIoi, dist_comm]
  linarith
end PlaceMatrixCond
/-- 逐步推得条件 HeightTransferCond_18。 -/ theorem leTransSubNonneg : HeightTransferCond_18 := by
  intro 𝔏 _ v x x' T c h h'
  have c0 : 0 ≤ c := le_trans (sub_nonneg.2 (v.matEqDist x x').1) (matE x.negShift x'.negShift ▸ h')
  have mean : ((2 : ℝ≥0)⁻¹ • (APF.RMA.box x x')).negShift = mid x.negShift x'.negShift := by
    rw [L2F.eqNeSimpEq, PlaceMatrixCond.addEqNegAddRevEq, midId, one_div]
  have mulReal : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  have d₁ : dist (v.isUnitIffEval ((2 : ℝ≥0)⁻¹ • (APF.RMA.box x x'))) (v.isUnitIffEval x) ≤ 1 / 2 * dist x.negShift x'.negShift := by
    refine (v.intgIdL _ _).1.trans_eq ?_
    rw [mean, dist_comm, mid, dist13 _ _ mulReal]
  have d₂ : dist (v.isUnitIffEval ((2 : ℝ≥0)⁻¹ • (APF.RMA.box x x'))) (v.isUnitIffEval x') ≤ (1 - 1 / 2) * dist x.negShift x'.negShift := by
    refine (v.intgIdL _ _).1.trans_eq ?_
    rw [mean, mid, dist16 _ _ mulReal]
  have opTgt : dist (v.isUnitIffEval ((2 : ℝ≥0)⁻¹ • (APF.RMA.box x x'))) (mid (v.isUnitIffEval x) (v.isUnitIffEval x')) ≤ √(2 * c + radius x.negShift * √c) := by
    refine Real.le_sqrt_of_sq_le ((distBd20 _ _ _).trans ?_)
    have h₁ := pow_le_pow_left₀ dist_nonneg d₁ 2
    have h₂ := pow_le_pow_left₀ dist_nonneg d₂ 2
    have h₃ := PlaceMatrixCond.distBound_248 v h h'
    linarith
  have mat170 := v.distZero T (v.isUnitIffEval x) (v.isUnitIffEval x') _ mulReal
  have evalBd := (abs_le.1 (E.ValMvP.subLeDist_10 v T (v.isUnitIffEval ((2 : ℝ≥0)⁻¹ • (APF.RMA.box x x'))) (mid (v.isUnitIffEval x) (v.isUnitIffEval x')))).1
  have := mul_le_mul_of_nonneg_left opTgt (valNN T.negShift)
  rw [mid] at evalBd this
  linarith
end Arithmetic.AllDegreesForm.GaussianGeometryMethod
end
end

section -- P.M76069
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod
open APF APF.Ultralimits RMA NumberField modularCard
/-- 给出 varLocalHeight (s - (N : 𝓞 F)) 的上界。 -/ private theorem subLeAdd_11 (hF : NumFieldExpCond_2) {F : Type} [Field F] [NumberField F]
    (s : 𝓞 F) {N : ℤ} {H : ℕ} (hN : |N| ≤ H) : varLocalHeight (s - (N : 𝓞 F)) ≤ varLocalHeight s + H + 1 := by
  obtain ⟨-, -, -, -, hneg, -, hint, -⟩ := hF (N : 𝓞 F) s
  obtain ⟨-, -, -, haddAux, -⟩ := hF s (-(N : 𝓞 F))
  have real33 : |(N : ℝ)| ≤ (H : ℝ) := by exact_mod_cast hN
  have hexpAux : (H : ℝ) ≤ Real.exp H := by linarith [Real.add_one_le_exp (H : ℝ)]
  have hN' := hint N H (Nat.cast_nonneg H) (real33.trans hexpAux)
  rw [sub_eq_add_neg]
  linarith
/-- 借助整数运算证明 a = b。 -/ private theorem aEqB_48 {p H : ℕ} {a b : ℤ} (hp : 2 * H < p) (ha : |a| ≤ H)
    (hb : |b| ≤ H) (e : (a : ZMod p) = (b : ZMod p)) : a = b := by
  have hd : (p : ℤ) ∣ b - a := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 e
  obtain ⟨a1, a2⟩ := abs_le.1 ha
  obtain ⟨b1A, b2A⟩ := abs_le.1 hb
  have hlt : |b - a| < (p : ℤ) := abs_lt.2 ⟨by omega, by omega⟩
  exact (Int.eq_of_sub_eq_zero (Int.eq_zero_of_abs_lt_dvd hd hlt)).symm
/-- 逐步推得条件 HeightTransferCond_12。 -/ theorem bGtRed : HeightTransferCond_12 := by
  intro hM hF A n S k R H N z C s X T hs hH hX hT
  have L := hM S
  obtain ⟨f, g, hfg, hg, hred⟩ := S.bGt.evalEqMap.red C
  have hValueEqZero_15 : (0 : ℝ) ≤ 2 * (k * R) := by positivity
  have hg' : PrimePadicValNatCond g (2 * (k * R) * X) := ⟨hg.1, fun t => (hg.2 t).trans (mul_le_mul_of_nonneg_left hX hValueEqZero_15)⟩
  have m1 := L.hMulGt hfg hg' S.hValuePos_2
  have diffExp : ∀ v, logNorm (s - (N v : A.psIdl)) ≤ T := fun v =>
    (hF (s - (N v : A.psIdl)) 0).2.1.trans ((subLeAdd_11 hF s (C.le v)).trans hT)
  have prodEqMul := L.all Finset.univ (2 * T) (fun v P => IsUnit (P.2 (s - (N v : A.psIdl))))
    fun v _ => L.unit _ T (sub_ne_zero.2 (hs v)) (diffExp v)
  have maxLeMaxRightMap : S.EvalGtNcard 0 fun P : A.PrA => Function.Injective fun v => (N v : ZMod P.1) := L.of_forall fun P hP v w e =>
      C.inj (aEqB_48 (hH.trans_le (S.hP P hP).1) (C.le v) (C.le w) e)
  refine L.mono (L.and (L.and maxLeMaxRightMap prodEqMul) m1) ?_ ?_
  · simp only [Finset.card_univ, Fintype.card_fin]
    exact le_of_eq (by ring)
  · rintro P hP ⟨⟨hinj, hunit⟩, hfP⟩
    have hu : ∀ v, IsUnit (P.2 s - (N v : WittVectorSubfieldCarrier P.1)) := fun v => by
      simpa only [map_sub, map_intCast] using hunit v (Finset.mem_univ v)
    refine ⟨hinj, hu, Real.le_sqrt_of_sq_le ?_⟩
    calc _ ≤ 4 * (k * R) * f P := hred P s (hH.trans_le (S.hP P hP).1) hu
      _ ≤ 4 * (k * R) * S.η := mul_le_mul_of_nonneg_left hfP (by positivity)
end Arithmetic.AllDegreesForm.GaussianGeometryMethod
end
end
