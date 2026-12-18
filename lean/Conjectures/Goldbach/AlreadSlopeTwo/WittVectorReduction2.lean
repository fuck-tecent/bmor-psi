import Conjectures.Goldbach.AlreadSlopeTwo.SlopeTwoReduction3
import Conjectures.Goldbach.AlreadSlopeTwo.WittVectorReduction
import Conjectures.Goldbach.AlreadSlopeTwo.SlopeTwoReduction4
import Conjectures.Goldbach.AlreadSlopeTwo.FieldInequality4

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

/-! 逐层约化维特向量，比较模素数幂的线性作用与剩余域上的作用。 把直线上的剩余类模型延拓到维特向量上，检验矩阵作用和坐标的相容性。 将 x 写成 a/(a+b)，按有限位的赋值和无穷位的绝对值选择辅助整数，再对加权齐次多项式应用消失估计。 -/

section -- P.M60178
open scoped BigOperators
open Classical
noncomputable section
namespace Arithmetic.Flat.SlopeTwoReduction
open MvPolynomial NumberField modularCard Arithmetic.AllDegreesForm Module IsDedekindDomain
namespace FactorialOrderCond
variable {F : Type} [Field F] [NumberField F]
section Choice
variable {r : ℕ} (hcc : ModelNumFieldCond) (hr : 2 ≤ r)
/-- 用重数定义 idlInc。 -/ def idlInc (a b : 𝓞 F) (v : HeightOneSpectrum (𝓞 F)) : FrameTopSideSideData r :=
  (hcc r (intCoeff a b v) (multiplicityAsIdeal v) (top a b v) hr).choose
/-- 用重数定义 eisensteinSeriesUpperHalfPlane。 -/ def eisensteinSeriesUpperHalfPlane (a b : 𝓞 F) (v : HeightOneSpectrum (𝓞 F)) : ℕ :=
  (hcc r (intCoeff a b v) (multiplicityAsIdeal v) (top a b v) hr).choose_spec.choose
/-- 证明 (idlInc hcc hr a b v).fldE = top a b v 等条件。 -/ theorem matrixEq_209 (a b : 𝓞 F) (v : HeightOneSpectrum (𝓞 F)) :
    (idlInc hcc hr a b v).fldE = top a b v ∧ SignVec (idlInc hcc hr a b v) (intCoeff a b v) (multiplicityAsIdeal v) (eisensteinSeriesUpperHalfPlane hcc hr a b v) ∧
      r * logA (idlInc hcc hr a b v) (intCoeff a b v) (multiplicityAsIdeal v) (eisensteinSeriesUpperHalfPlane hcc hr a b v) ≤
        r * min (intCoeff a b v) 1 + (r + 2) * multiplicityAsIdeal v + intCoeff a b v :=
  (hcc r (intCoeff a b v) (multiplicityAsIdeal v) (top a b v) hr).choose_spec.choose_spec
/-- 用重数定义 logIdealInclusion。 -/ def logIdealInclusion (a b : 𝓞 F) (v : HeightOneSpectrum (𝓞 F)) : ℕ :=
  logA (idlInc hcc hr a b v) (intCoeff a b v) (multiplicityAsIdeal v) (eisensteinSeriesUpperHalfPlane hcc hr a b v)
/-- 要求 ExpBoundCond f θ a b t 等条件。 -/ def ValH (θ : ℝ) (a b : 𝓞 F) (S : Finset (HeightOneSpectrum (𝓞 F))) (f : FrameTopSideSideData r) (t : Fin 5 → 𝓞 F) : Prop :=
  ExpBoundCond f θ a b t ∧ (∀ v ∈ S, idlInc hcc hr a b v = f →
    f.LeastShiftRelSymbolData (valuationEqAeval f a b t v) (valuationEqAeval f a b t v 0 + valuationEqAeval f a b t v 1 - logIdealInclusion hcc hr a b v) ∧
    ∑ s, valuationEqAeval f a b t v s ≤ 6 * valIdL v (a * b * (a + b)) + 3 * logIdealInclusion hcc hr a b v) ∧ ∀ v : InfinitePlace F, f = .inr (low a b v) →
    f.LeastShiftRelSymbolData (inlLog_2 f θ a b t v)
      (inlLog_2 f θ a b t v 0 + inlLog_2 f θ a b t v 1 - (inlLog_2 f θ a b t v 0 / r + 6 * r)) ∧ ∑ s, inlLog_2 f θ a b t v s ≤ 3 * inlLog_2 f θ a b t v 0 + 20 * r
/-- 选取 t 使 ValH hcc hr θ a b S f t。 -/
theorem jLeRk (hfin : NumFieldHeightOneSpectrum_44) (hinf : NumFieldInfinitePlaceCond_18) {x : F} {θ : ℝ} {a b : 𝓞 F} (hb : ElimInrH x θ a b)
    (hθ : 4 * r ≤ θ) (S : Finset (HeightOneSpectrum (𝓞 F))) (hS : ∀ v, v ∈ S ↔ a * b * (a + b) ∈ v.asIdeal)
    (f : FrameTopSideSideData r) : ∃ t, ValH hcc hr θ a b S f t := by
  rcases f with pairIdentity | j
  · obtain ⟨t, hF, ht⟩ := hfin F x θ a b r (.inl pairIdentity) (S.filter fun v => idlInc hcc hr a b v = .inl pairIdentity) (intCoeff a b)
      (eisensteinSeriesUpperHalfPlane hcc hr a b) hb (by simp) (by
        intro v hvAux
        obtain ⟨hvAux, hc⟩ := Finset.mem_filter.1 hvAux
        obtain ⟨hfr, hElimEq_2, -⟩ := matrixEq_209 hcc hr a b v
        rw [hc] at hfr hElimEq_2
        refine ⟨(hS v).1 hvAux, ?_, hElimEq_2⟩
        rw [hfr]
        exact valuationEqEq_34 a b v)
    refine ⟨t, hF, fun v hvAux hc => ?_, fun v h => absurd h (by simp)⟩
    unfold logIdealInclusion
    rw [hc]
    exact ht v (Finset.mem_filter.2 ⟨hvAux, hc⟩)
  · obtain ⟨t, hF, ht⟩ := hinf F x θ a b r j hr hθ hb
    refine ⟨t, hF, fun v _ hc => ?_, fun v h => ?_⟩
    · have := (matrixEq_209 hcc hr a b v).2.1.1
      rw [hc] at this
      simp at this
    · obtain rfl : j = low a b v := Sum.inr_injective h
      have := ht v (lowBd a b v)
      exact ⟨this.1, this.2.2⟩
end Choice
section Cover
variable {r : ℕ} (hcc : ModelNumFieldCond) (hr : 2 ≤ r) (θ : ℝ) (a b : 𝓞 F) (S : Finset (HeightOneSpectrum (𝓞 F))) (t : FrameTopSideSideData r → Fin 5 → 𝓞 F)
/-- 以 Sum.elim ![a, b] fun x => t x.1 x.2 定义此量。 -/ def val4 : IhCases r → 𝓞 F := Sum.elim ![a, b] fun x => t x.1 x.2
/-- 求出 aeval (val4 a b t) g 的等价表达式。 -/ theorem aevalEqAlgebraMap_13 (f : FrameTopSideSideData r) {g : MvPolynomial (IhCases r) ℤ} (hg : rename (gEqInl f) g = g) :
    aeval (val4 a b t) g = aeval (elimValueValue a b (t f)) g := by
  have : elimValueValue a b (t f) = val4 a b t ∘ gEqInl f := by
    funext l; rcases l with i | ⟨g, i⟩ <;> rfl
  rw [this, ← aeval_rename, hg]
/-- 分情况证明代入值的不等关系。 -/ theorem aevalNeZero_35 {f : FrameTopSideSideData r} (hF : ExpBoundCond f θ a b (t f)) : aeval (elimValueValue a b (t f)) f.mvPE ≠ 0 := by
  unfold FrameTopSideSideData.mvPE
  split_ifs with hs
  · intro h0
    have hn := (hF.form 5).1
    have hL := (hF.form 2).1
    have := hF.rel
    simp only [FrameTopSideSideData.factorizationRelation, FrameTopSideSideData.mvPE, if_pos hs, map_sub, map_mul, map_pow] at this
    rw [h0, zero_mul, mul_zero, zero_pow (valNeZero3 f), mul_zero, sub_zero] at this
    exact pow_ne_zero _ (mul_ne_zero hn hL) this
  · simp
/-- 改写后证明 aeval (val4 a b t) f.lead 非零。 -/ theorem coeffNeZero_4 {f : FrameTopSideSideData r} (hF : ExpBoundCond f θ a b (t f)) : aeval (val4 a b t) f.lead ≠ 0 := by
  rw [aevalEqAlgebraMap_13 a b t f (renameEqLead f)]
  simp only [FrameTopSideSideData.lead, map_mul, map_pow]
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (aevalNeZero_35 θ a b t hF)) (pow_ne_zero _ (hF.form 5).1))
    (pow_ne_zero _ (hF.form 2).1)
/-- 给出 varLocalHeight (aeval (val4 a b t) f.lead) 的上界。 -/ theorem aevalLeMul_2 {f : FrameTopSideSideData r} (hF : ExpBoundCond f θ a b (t f)) (hθ : 0 ≤ θ) :
    varLocalHeight (aeval (val4 a b t) f.lead) ≤ f.shiftExpBound * θ := by
  rw [aevalEqAlgebraMap_13 a b t f (renameEqLead f)]
  simp only [FrameTopSideSideData.lead, map_mul, map_pow]
  have hu : varLocalHeight (aeval (elimValueValue a b (t f)) f.mvPE) ≤ (if f.shift then 7 else 0) * θ := by
    unfold FrameTopSideSideData.mvPE
    split_ifs with hs
    · have := (hF.flat.2 3).2
      have h7 : f.expBd 3 = 7 := by rcases f with f | f <;> rfl
      simpa [FrameTopSideSideData.szZMod, elimValueValue, h7] using this
    · simp [endAux_5]
  have hn := (hF.form 5).2
  have hL := (hF.form 2).2
  have h1 := mulLeAdd_4 (aeval (elimValueValue a b (t f)) f.mvPE ^ 2 * aeval (elimValueValue a b (t f)) (f.szZMod 2) ^ f.e)
    (aeval (elimValueValue a b (t f)) f.top ^ (f.e - 1))
  have h2 := mulLeAdd_4 (aeval (elimValueValue a b (t f)) f.mvPE ^ 2) (aeval (elimValueValue a b (t f)) (f.szZMod 2) ^ f.e)
  have h3 := powEqMul_9 (aeval (elimValueValue a b (t f)) f.mvPE) 2
  have h4 := powEqMul_9 (aeval (elimValueValue a b (t f)) (f.szZMod 2)) f.e
  have h5 := powEqMul_9 (aeval (elimValueValue a b (t f)) f.top) (f.e - 1)
  have e5 : f.natDeg 5 = f.szZMod 2 := rfl
  have e2 : f.natDeg 2 = f.top := rfl
  have hValEqMax : f.inlAux_13 5 = f.expBd 2 := rfl
  rw [e5, hValEqMax] at hn
  rw [e2] at hL
  have valuationAux_86 : (f.shiftExpBound : ℝ) = (if f.shift then 14 else 0) + f.e * f.expBd 2 + ((f.e - 1 : ℕ) : ℝ) * f.inlAux_13 2 := by
    unfold FrameTopSideSideData.shiftExpBound; split_ifs <;> push_cast <;> ring
  rw [valuationAux_86]
  have : ((if f.shift then 7 else 0 : ℝ)) * 2 = (if f.shift then 14 else 0) := by split_ifs <;> norm_num
  have hn' : (f.e : ℝ) * varLocalHeight (aeval (elimValueValue a b (t f)) (f.szZMod 2)) ≤ f.e * (f.expBd 2 * θ) := mul_le_mul_of_nonneg_left hn (by positivity)
  have hL' : ((f.e - 1 : ℕ) : ℝ) * varLocalHeight (aeval (elimValueValue a b (t f)) f.top) ≤ ((f.e - 1 : ℕ) : ℝ) * (f.inlAux_13 2 * θ) :=
    mul_le_mul_of_nonneg_left hL (by positivity)
  push_cast at h3
  nlinarith
variable (F) in
/-- 用HeightOneSpectrum定义 PlaceA。 -/ abbrev PlaceA : Type := HeightOneSpectrum (𝓞 F) ⊕ InfinitePlace F
/-- 用赋值定义 updateBound。 -/ def updateBound (f : FrameTopSideSideData r) : PlaceA F → Fin 6 → ℝ := Sum.elim (valuationEqAeval f a b (t f)) (inlLog_2 f θ a b (t f))
/-- 用PlaceA定义 mvP4。 -/ def mvP4 (f : FrameTopSideSideData r) : PlaceA F → ℝ
  | .inl v => updateBound θ a b t f (.inl v) 0 + updateBound θ a b t f (.inl v) 1 - logIdealInclusion hcc hr a b v
  | .inr v => updateBound θ a b t f (.inr v) 0 + updateBound θ a b t f (.inr v) 1 - (updateBound θ a b t f (.inr v) 0 / r + 6 * r)
/-- 用PlaceA定义 placeAux_11。 -/ def placeAux_11 (f : FrameTopSideSideData r) : PlaceA F → Prop
  | .inl v => v ∈ S ∧ idlInc hcc hr a b v = f
  | .inr v => f = .inr (low a b v)
/-- 用和式定义 updateBoundMvPoly_2。 -/ def updateBoundMvPoly_2 (f : FrameTopSideSideData r) (w : PlaceA F) : ℝ :=
  exSubalgAlgIndep r * (f.leastShift (updateBound θ a b t f w) + mvP4 hcc hr θ a b t f w +
    (1 / 2 - 1 / (2 * exSubalgAlgIndep r)) * updateBound θ a b t f w 1) - ∑ s, updateBound θ a b t f w s
/-- 给出 use 的逐点定义。 -/ def use (f : FrameTopSideSideData r) : Finset (Fin 6 → Fin (exSubalgAlgIndep r * symbolAux r + 1)) :=
  Finset.univ.filter fun ψ => ∀ w, placeAux_11 hcc hr a b S f w → updateBoundMvPoly_2 hcc hr θ a b t f w ≤ ∑ s, (ψ s : ℕ) * updateBound θ a b t f w s
/-- 用updateBoundMvPoly_2定义 up。 -/ def up (v : HeightOneSpectrum (𝓞 F)) : ℕ := ⌈updateBoundMvPoly_2 hcc hr θ a b t (idlInc hcc hr a b v) (.inl v)⌉₊
/-- 用积定义 evalNeTop。 -/ def evalNeTop (v : InfinitePlace F) : ℝ :=
  updateBoundMvPoly_2 hcc hr θ a b t (.inr (low a b v)) (.inr v) -
    exSubalgAlgIndep r * FrameTopSideSideData.leastShift (Sum.inr (low a b v) : FrameTopSideSideData r) (updateBound θ a b t (.inr (low a b v)) (.inr v))
/-- 化简后得到左端表达式等于 ![a, b, a + b] f.fldE。 -/
theorem aevalEqFieldEq_2 (f : FrameTopSideSideData r) : aeval (elimValueValue a b (t f)) f.computableGt = ![a, b, a + b] f.fldE := by
  unfold FrameTopSideSideData.computableGt; generalize f.fldE = j; fin_cases j <;> simp [elimValueValue]
/-- 求出 aeval (elimValueValue a b (t f)) f.snd 的等价表达式。 -/
theorem aevalEqFieldEq (f : FrameTopSideSideData r) : aeval (elimValueValue a b (t f)) f.snd = ![b, a, a] f.fldE := by
  unfold FrameTopSideSideData.snd; generalize f.fldE = j; fin_cases j <;> simp [elimValueValue]
/-- 分情况证明代入值的等式。 -/ theorem valuationEqEqZero_8 {f : FrameTopSideSideData r} (hF : ExpBoundCond f θ a b (t f)) (v : HeightOneSpectrum (𝓞 F)) {G : ℝ}
    (hG : f.LeastShiftRelSymbolData (valuationEqAeval f a b (t f) v) G) : valIdL v (aeval (elimValueValue a b (t f)) f.mvPE) = 0 := by
  have hu := aevalNeZero_35 θ a b t hF
  unfold FrameTopSideSideData.mvPE at hu ⊢
  split_ifs with hs
  · rw [if_pos hs] at hu
    have hNeA : ∀ s, aeval (elimValueValue a b (t f)) (f.natDeg s) ≠ 0 := fun s => (hF.form s).1
    have hrel := hF.rel
    simp only [FrameTopSideSideData.factorizationRelation, FrameTopSideSideData.mvPE, if_pos hs, map_sub, map_mul, map_pow, sub_eq_zero] at hrel
    have h5 : aeval (elimValueValue a b (t f)) (f.szZMod 2) ≠ 0 := hNeA 5
    have h2 : aeval (elimValueValue a b (t f)) f.top ≠ 0 := hNeA 2
    have h3 : aeval (elimValueValue a b (t f)) (f.szZMod 0) ≠ 0 := hNeA 3
    have h4 : aeval (elimValueValue a b (t f)) (f.szZMod 1) ≠ 0 := hNeA 4
    have h1 : aeval (elimValueValue a b (t f)) f.snd ≠ 0 := hNeA 1
    have := congrArg (valIdL v) hrel
    rw [orderEq_3 v (mul_ne_zero h5 h2), orderEq_2 v h5 h2, orderEq_2 v (pow_ne_zero _ h3) (pow_ne_zero _ (mul_ne_zero h4 (mul_ne_zero hu h1))), orderEq_3 v h3,
      orderEq_3 v (mul_ne_zero h4 (mul_ne_zero hu h1)), orderEq_2 v h4 (mul_ne_zero hu h1), orderEq_2 v hu h1] at this
    have hr := hG.rel
    have e : (f.e : ℝ) * valIdL v (aeval (elimValueValue a b (t f)) (f.szZMod 3)) = 0 := by
      have := congrArg (fun n : ℕ => (n : ℝ)) this
      simp only [Nat.cast_add, Nat.cast_mul] at this
      simp only [valuationEqAeval] at hr
      have e5 : f.natDeg 5 = f.szZMod 2 := rfl
      have e2 : f.natDeg 2 = f.top := rfl
      have e3A : f.natDeg 3 = f.szZMod 0 := rfl
      have e4 : f.natDeg 4 = f.szZMod 1 := rfl
      have e1 : f.natDeg 1 = f.snd := rfl
      rw [e5, e2, e3A, e4, e1] at hr
      linear_combination hr - this
    have he : (f.e : ℝ) ≠ 0 := by exact_mod_cast valNeZero3 f
    exact_mod_cast (mul_eq_zero.1 e).resolve_left he
  · simp [valuationEqIffExp]
/-- 改写后证明赋值的等式。 -/ theorem valuationEqEqMul_4 {f : FrameTopSideSideData r} (hF : ExpBoundCond f θ a b (t f)) (v : HeightOneSpectrum (𝓞 F)) {G : ℝ}
    (hG : f.LeastShiftRelSymbolData (valuationEqAeval f a b (t f) v) G) :
    (valIdL v (aeval (val4 a b t) (f.lead ^ exSubalgAlgIndep r)) : ℝ) = exSubalgAlgIndep r * f.leastShift (valuationEqAeval f a b (t f) v) := by
  have hu := aevalNeZero_35 θ a b t hF
  have h5 : aeval (elimValueValue a b (t f)) (f.szZMod 2) ≠ 0 := (hF.form 5).1
  have h2 : aeval (elimValueValue a b (t f)) f.top ≠ 0 := (hF.form 2).1
  rw [map_pow, aevalEqAlgebraMap_13 a b t f (renameEqLead f)]
  simp only [FrameTopSideSideData.lead, map_mul, map_pow]
  rw [orderEq_3 v (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hu) (pow_ne_zero _ h5)) (pow_ne_zero _ h2)),
    orderEq_2 v (mul_ne_zero (pow_ne_zero _ hu) (pow_ne_zero _ h5)) (pow_ne_zero _ h2),
    orderEq_2 v (pow_ne_zero _ hu) (pow_ne_zero _ h5), orderEq_3 v hu, orderEq_3 v h5, orderEq_3 v h2, valuationEqEqZero_8 θ a b t hF v hG]
  simp only [FrameTopSideSideData.leastShift, valuationEqAeval]
  have e5 : f.natDeg 5 = f.szZMod 2 := rfl
  have e2 : f.natDeg 2 = f.top := rfl
  rw [e5, e2]
  push_cast [Nat.cast_sub (Nat.one_le_iff_ne_zero.2 (valNeZero3 f))]
  ring
/-- 清除分母后证明代入值的比较关系。 -/ theorem valuationEqBound_6 (ht : ∀ f, ValH hcc hr θ a b S f (t f)) (v : HeightOneSpectrum (𝓞 F)) (hvAux : v ∈ S) :
    exSubalgAlgIndep r * intCoeff a b v + (5 * exSubalgAlgIndep r / 2 - 1 / 2) * valIdL v (![b, a, a] (top a b v)) -
      (exSubalgAlgIndep r + 3) * logIdealInclusion hcc hr a b v - 6 * valIdL v (a * b * (a + b)) ≤
    (up hcc hr θ a b t v : ℝ) - valIdL v (aeval (val4 a b t) ((idlInc hcc hr a b v).lead ^ exSubalgAlgIndep r)) := by
  have hfr := (matrixEq_209 hcc hr a b v).1
  have hupAux : updateBoundMvPoly_2 hcc hr θ a b t (idlInc hcc hr a b v) (.inl v) ≤ up hcc hr θ a b t v := Nat.le_ceil _
  generalize hf : idlInc hcc hr a b v = f at hfr hupAux ⊢
  obtain ⟨hG, hsum⟩ := (ht f).2.1 v hvAux hf
  rw [valuationEqEqMul_4 θ a b t (ht f).1 v hG]
  have hT : (0 : ℝ) < exSubalgAlgIndep r := by exact_mod_cast valuePos_73 r (by omega)
  have h0 : valuationEqAeval f a b (t f) v 0 = valIdL v (![b, a, a] (top a b v)) + intCoeff a b v := by
    show (valIdL v (aeval (elimValueValue a b (t f)) f.computableGt) : ℝ) = _
    rw [aevalEqFieldEq_2, hfr, valuationEqEq_34]; push_cast; ring
  have h1 : valuationEqAeval f a b (t f) v 1 = valIdL v (![b, a, a] (top a b v)) := by
    show (valIdL v (aeval (elimValueValue a b (t f)) f.snd) : ℝ) = _
    rw [aevalEqFieldEq, hfr]
  have hg : mvP4 hcc hr θ a b t f (.inl v) = valuationEqAeval f a b (t f) v 0 + valuationEqAeval f a b (t f) v 1 - logIdealInclusion hcc hr a b v := rfl
  have hn : updateBoundMvPoly_2 hcc hr θ a b t f (.inl v) = exSubalgAlgIndep r * (f.leastShift (valuationEqAeval f a b (t f) v) +
      mvP4 hcc hr θ a b t f (.inl v) + (1 / 2 - 1 / (2 * exSubalgAlgIndep r)) * valuationEqAeval f a b (t f) v 1) - ∑ s, valuationEqAeval f a b (t f) v s := rfl
  rw [hn, hg, h0, h1] at hupAux
  have e : (exSubalgAlgIndep r : ℝ) * (1 / (2 * exSubalgAlgIndep r)) = 1 / 2 := by field_simp
  nlinarith [e, hsum, hupAux]
/-- 借助整数运算证明 f.e ≤ r ^ 2。 -/ theorem powBoundAux_1494 (hr1 : 1 ≤ r) (f : FrameTopSideSideData r) : f.e ≤ r ^ 2 := by
  rcases f with ⟨_, _, i, _⟩ | j
  · simp only [FrameTopSideSideData.e, Sum.elim_inl]; exact i.isLt
  · simp only [FrameTopSideSideData.e, Sum.elim_inr]; exact Nat.one_le_pow _ _ (by omega)
/-- 改写后证明 1 ≤ valIdL v x。 -/ theorem oneLeValEq_2 (v : HeightOneSpectrum (𝓞 F)) {x : 𝓞 F} (hx : x ≠ 0) (hvAux : x ∈ v.asIdeal) : 1 ≤ valIdL v x := by
  unfold valIdL
  refine (FiniteMultiplicity.of_not_isUnit ?_ ?_).le_multiplicity_of_pow_dvd ?_
  · rw [Ideal.isUnit_iff]; exact v.isPrime.ne_top
  · rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]; exact hx
  · rw [pow_one, Ideal.dvd_span_singleton]; exact hvAux
/-- 给出 (up hcc hr θ a b t v : ℝ) 的上界。 -/ theorem powBd196 (ht : ∀ f, ValH hcc hr θ a b S f (t f)) (v : HeightOneSpectrum (𝓞 F)) (hvAux : v ∈ S)
    (hN : 1 ≤ valIdL v (a * b * (a + b))) (hex : intCoeff a b v ≤ valIdL v (a * b * (a + b))) :
    (up hcc hr θ a b t v : ℝ) ≤ 16 * exSubalgAlgIndep r * (r ^ 2 + 2) * ((valIdL v (a * b * (a + b)) : ℝ) + multiplicityAsIdeal v) := by
  have hN1 : (1 : ℝ) ≤ valIdL v (a * b * (a + b)) := by exact_mod_cast hN
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hLr : (logIdealInclusion hcc hr a b v : ℝ) ≤ 3 * valIdL v (a * b * (a + b)) + 2 * multiplicityAsIdeal v := by
    have h1 : (r : ℝ) * logIdealInclusion hcc hr a b v ≤ r * ((min (intCoeff a b v) 1 : ℕ) : ℝ) + (r + 2) * multiplicityAsIdeal v + intCoeff a b v := by
      exact_mod_cast (matrixEq_209 hcc hr a b v).2.2
    have hminAux : ((min (intCoeff a b v) 1 : ℕ) : ℝ) ≤ 1 := by exact_mod_cast min_le_right _ _
    have hM : (intCoeff a b v : ℝ) ≤ valIdL v (a * b * (a + b)) := by exact_mod_cast hex
    have hδ : (0 : ℝ) ≤ multiplicityAsIdeal v := by positivity
    have k1A : (r : ℝ) * ((min (intCoeff a b v) 1 : ℕ) : ℝ) ≤ r := by nlinarith
    have k2A : (r + 2 : ℝ) * multiplicityAsIdeal v ≤ 2 * r * multiplicityAsIdeal v := by nlinarith
    have k3 : (intCoeff a b v : ℝ) ≤ r * valIdL v (a * b * (a + b)) := by nlinarith
    by_contra hc
    push_neg at hc
    nlinarith [mul_lt_mul_of_pos_left hc (by linarith : (0 : ℝ) < r)]
  have hfr := (matrixEq_209 hcc hr a b v).1
  have hc : (up hcc hr θ a b t v : ℝ) ≤ max (updateBoundMvPoly_2 hcc hr θ a b t (idlInc hcc hr a b v) (.inl v)) 0 + 1 := by
    unfold up
    rcases le_or_gt (updateBoundMvPoly_2 hcc hr θ a b t (idlInc hcc hr a b v) (.inl v)) 0 with h | h
    · have h0 := le_max_right (updateBoundMvPoly_2 hcc hr θ a b t (idlInc hcc hr a b v) (.inl v)) 0
      rw [Nat.ceil_eq_zero.2 h]
      push_cast
      linarith
    · have := Nat.ceil_lt_add_one h.le; rw [max_eq_left h.le]; linarith
  obtain ⟨f, hf⟩ : ∃ f, idlInc hcc hr a b v = f := ⟨_, rfl⟩
  rw [hf] at hfr hc
  obtain ⟨hG, hsum⟩ := (ht f).2.1 v hvAux hf
  have hn : updateBoundMvPoly_2 hcc hr θ a b t f (.inl v) = exSubalgAlgIndep r * (f.leastShift (valuationEqAeval f a b (t f) v) +
      (valuationEqAeval f a b (t f) v 0 + valuationEqAeval f a b (t f) v 1 - logIdealInclusion hcc hr a b v) +
      (1 / 2 - 1 / (2 * exSubalgAlgIndep r)) * valuationEqAeval f a b (t f) v 1) - ∑ s, valuationEqAeval f a b (t f) v s := rfl
  rw [hn] at hc
  have ho := hG.nonneg
  have hT : (1 : ℝ) ≤ exSubalgAlgIndep r := by
    have h1 : 1 ≤ r := by omega
    have := valuePos_73 r h1
    exact_mod_cast this
  have he : (f.e : ℝ) ≤ r ^ 2 := by
    have h1 : 1 ≤ r := by omega
    exact_mod_cast powBoundAux_1494 h1 f
  have he1 : (1 : ℝ) ≤ f.e := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (valNeZero3 f)
  have hSumUnivSixEq := Fin.sum_univ_six (valuationEqAeval f a b (t f) v)
  have hL0Aux : (0 : ℝ) ≤ logIdealInclusion hcc hr a b v := by positivity
  have hlo : f.leastShift (valuationEqAeval f a b (t f) v) ≤ r ^ 2 * ∑ s, valuationEqAeval f a b (t f) v s := by
    unfold FrameTopSideSideData.leastShift
    rw [hSumUnivSixEq]
    nlinarith [ho 0, ho 1, ho 2, ho 3, ho 4, ho 5]
  have hq : (0 : ℝ) ≤ 1 / (2 * exSubalgAlgIndep r) := by positivity
  have hinAux : f.leastShift (valuationEqAeval f a b (t f) v) + (valuationEqAeval f a b (t f) v 0 + valuationEqAeval f a b (t f) v 1 - logIdealInclusion hcc hr a b v) +
      (1 / 2 - 1 / (2 * exSubalgAlgIndep r)) * valuationEqAeval f a b (t f) v 1 ≤ (r ^ 2 + 2) * ∑ s, valuationEqAeval f a b (t f) v s := by
    rw [hSumUnivSixEq] at hlo ⊢
    nlinarith [ho 0, ho 1, ho 2, ho 3, ho 4, ho 5]
  have hsigAux : ∑ s, valuationEqAeval f a b (t f) v s ≤ 15 * valIdL v (a * b * (a + b)) + 6 * multiplicityAsIdeal v := by
    linarith
  have hSumEqSumNonneg_4 : 0 ≤ ∑ s, valuationEqAeval f a b (t f) v s := Finset.sum_nonneg fun s _ => ho s
  have hA : (1 : ℝ) ≤ exSubalgAlgIndep r * (r ^ 2 + 2) := by nlinarith
  have hδ : (0 : ℝ) ≤ multiplicityAsIdeal v := by positivity
  have k1A : (exSubalgAlgIndep r : ℝ) * (f.leastShift (valuationEqAeval f a b (t f) v) +
      (valuationEqAeval f a b (t f) v 0 + valuationEqAeval f a b (t f) v 1 - logIdealInclusion hcc hr a b v) +
      (1 / 2 - 1 / (2 * exSubalgAlgIndep r)) * valuationEqAeval f a b (t f) v 1) ≤ exSubalgAlgIndep r * ((r ^ 2 + 2) * ∑ s, valuationEqAeval f a b (t f) v s) :=
    mul_le_mul_of_nonneg_left hinAux (by linarith)
  have k2A : (exSubalgAlgIndep r : ℝ) * ((r ^ 2 + 2) * ∑ s, valuationEqAeval f a b (t f) v s) ≤
      exSubalgAlgIndep r * (r ^ 2 + 2) * (15 * valIdL v (a * b * (a + b)) + 6 * multiplicityAsIdeal v) := by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left hsigAux (by linarith)
  have k3 : (1 : ℝ) ≤ exSubalgAlgIndep r * (r ^ 2 + 2) * valIdL v (a * b * (a + b)) := by nlinarith
  have k4 : (0 : ℝ) ≤ exSubalgAlgIndep r * (r ^ 2 + 2) * multiplicityAsIdeal v := by positivity
  have hmax : max (exSubalgAlgIndep r * (f.leastShift (valuationEqAeval f a b (t f) v) +
      (valuationEqAeval f a b (t f) v 0 + valuationEqAeval f a b (t f) v 1 - logIdealInclusion hcc hr a b v) +
      (1 / 2 - 1 / (2 * exSubalgAlgIndep r)) * valuationEqAeval f a b (t f) v 1) - ∑ s, valuationEqAeval f a b (t f) v s) 0 ≤
      exSubalgAlgIndep r * (r ^ 2 + 2) * (15 * valIdL v (a * b * (a + b)) + 6 * multiplicityAsIdeal v) := max_le (by linarith) (by positivity)
  have hfin : (up hcc hr θ a b t v : ℝ) ≤ exSubalgAlgIndep r * (r ^ 2 + 2) * (15 * valIdL v (a * b * (a + b)) + 6 * multiplicityAsIdeal v) + 1 := by
    linarith
  linarith
/-- 以 evalNeTop hcc hr θ a b t v 为上界。 -/ theorem logBound_267 (ht : ∀ f, ValH hcc hr θ a b S f (t f)) (v : InfinitePlace F) :
    (100000 * r - 100003 : ℝ) * (θ - Real.log (v ((![a, b, a + b] (low a b v) : 𝓞 F) : F))) - (600000 * r ^ 2 + 20 * r) ≤ evalNeTop hcc hr θ a b t v := by
  unfold evalNeTop
  -- 用 j 代表上式，随后只需处理这个新变量。
  generalize hj : low a b v = j
  have hG := (ht (.inr j)).2.2 v (by rw [hj])
  obtain ⟨hG, hsum⟩ := hG
  have hT : (exSubalgAlgIndep r : ℝ) = 100000 * r := by unfold exSubalgAlgIndep; push_cast; ring
  have hr0 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have h0 : inlLog_2 (Sum.inr j : FrameTopSideSideData r) θ a b (t (.inr j)) v 0 = θ - Real.log (v ((![a, b, a + b] j : 𝓞 F) : F)) := by
    show (1 : ℕ) * θ - Real.log (v ((aeval (elimValueValue a b (t (.inr j))) (FrameTopSideSideData.computableGt (Sum.inr j : FrameTopSideSideData r)) : 𝓞 F) : F)) = _
    rw [aevalEqFieldEq_2]; simp [FrameTopSideSideData.fldE]
  have hlo : FrameTopSideSideData.leastShift (Sum.inr j : FrameTopSideSideData r) (updateBound θ a b t (.inr j) (.inr v)) = updateBound θ a b t (.inr j) (.inr v) 5 := by
    simp [FrameTopSideSideData.leastShift, FrameTopSideSideData.e]
  unfold updateBoundMvPoly_2
  rw [hlo]
  show (100000 * r - 100003 : ℝ) * _ - _ ≤ exSubalgAlgIndep r * (inlLog_2 _ θ a b (t (.inr j)) v 5 +
    (inlLog_2 _ θ a b (t (.inr j)) v 0 + inlLog_2 _ θ a b (t (.inr j)) v 1 -
      (inlLog_2 _ θ a b (t (.inr j)) v 0 / r + 6 * r)) + (1 / 2 - 1 / (2 * exSubalgAlgIndep r)) * inlLog_2 _ θ a b (t (.inr j)) v 1) -
    ∑ s, inlLog_2 _ θ a b (t (.inr j)) v s - exSubalgAlgIndep r * inlLog_2 _ θ a b (t (.inr j)) v 5
  rw [← h0]
  have hPrimrecSuccEq := hG.nonneg 1
  have hONonneg_2 := hG.nonneg 0
  have hTne : (exSubalgAlgIndep r : ℝ) ≠ 0 := ne_of_gt (by rw [hT]; linarith)
  have hFinrankNeNe : (r : ℝ) ≠ 0 := ne_of_gt (by linarith)
  have e : (exSubalgAlgIndep r : ℝ) * (1 / (2 * exSubalgAlgIndep r)) = 1 / 2 := by field_simp
  have e2 : (exSubalgAlgIndep r : ℝ) * (inlLog_2 (Sum.inr j : FrameTopSideSideData r) θ a b (t (.inr j)) v 0 / r) =
      100000 * inlLog_2 (Sum.inr j : FrameTopSideSideData r) θ a b (t (.inr j)) v 0 := by
    rw [hT]; field_simp
  have hInlLogEq : 0 ≤ (exSubalgAlgIndep r : ℝ) * inlLog_2 (Sum.inr j : FrameTopSideSideData r) θ a b (t (.inr j)) v 1 := by positivity
  rw [hT] at hInlLogEq e e2 ⊢
  nlinarith [e, e2, hsum, hInlLogEq, hPrimrecSuccEq, hONonneg_2]
/-- 改写后证明对数的比较关系。 -/ theorem logNonneg_44 (ht : ∀ f, ValH hcc hr θ a b S f (t f)) (v : InfinitePlace F) :
    0 ≤ θ - Real.log (v ((![a, b, a + b] (low a b v) : 𝓞 F) : F)) := by
  generalize hj : low a b v = j
  have hG := ((ht (.inr j)).2.2 v (by rw [hj])).1.nonneg 0
  have h0 : inlLog_2 (Sum.inr j : FrameTopSideSideData r) θ a b (t (.inr j)) v 0 = θ - Real.log (v ((![a, b, a + b] j : 𝓞 F) : F)) := by
    show (1 : ℕ) * θ - Real.log (v ((aeval (elimValueValue a b (t (.inr j))) (FrameTopSideSideData.computableGt (Sum.inr j : FrameTopSideSideData r)) : 𝓞 F) : F)) = _
    rw [aevalEqFieldEq_2]; simp [FrameTopSideSideData.fldE]
  rw [h0] at hG; exact hG
/-- 给出 |evalNeTop hcc hr θ a b t v| 的上界。 -/ theorem logLow (ht : ∀ f, ValH hcc hr θ a b S f (t f)) (v : InfinitePlace F) :
    |evalNeTop hcc hr θ a b t v| ≤ (8 * exSubalgAlgIndep r + 3) * (θ - Real.log (v ((![a, b, a + b] (low a b v) : 𝓞 F) : F))) +
      (46 * exSubalgAlgIndep r + 20) * r := by
  unfold evalNeTop
  -- 用 j 代表上式，随后只需处理这个新变量。
  generalize hj : low a b v = j
  obtain ⟨hG, hsum⟩ := (ht (.inr j)).2.2 v (by rw [hj])
  have h0 : inlLog_2 (Sum.inr j : FrameTopSideSideData r) θ a b (t (.inr j)) v 0 = θ - Real.log (v ((![a, b, a + b] j : 𝓞 F) : F)) := by
    show (1 : ℕ) * θ - Real.log (v ((aeval (elimValueValue a b (t (.inr j))) (FrameTopSideSideData.computableGt (Sum.inr j : FrameTopSideSideData r)) : 𝓞 F) : F)) = _
    rw [aevalEqFieldEq_2]; simp [FrameTopSideSideData.fldE]
  have hlo : FrameTopSideSideData.leastShift (Sum.inr j : FrameTopSideSideData r) (updateBound θ a b t (.inr j) (.inr v)) = updateBound θ a b t (.inr j) (.inr v) 5 := by
    simp [FrameTopSideSideData.leastShift, FrameTopSideSideData.e]
  unfold updateBoundMvPoly_2
  rw [hlo]
  show |exSubalgAlgIndep r * (inlLog_2 _ θ a b (t (.inr j)) v 5 + (inlLog_2 _ θ a b (t (.inr j)) v 0 + inlLog_2 _ θ a b (t (.inr j)) v 1 -
      (inlLog_2 _ θ a b (t (.inr j)) v 0 / r + 6 * r)) + (1 / 2 - 1 / (2 * exSubalgAlgIndep r)) * inlLog_2 _ θ a b (t (.inr j)) v 1) -
    ∑ s, inlLog_2 _ θ a b (t (.inr j)) v s - exSubalgAlgIndep r * inlLog_2 _ θ a b (t (.inr j)) v 5| ≤ _
  rw [← h0]
  have ho := hG.nonneg
  have hSumUnivSixEq := Fin.sum_univ_six (inlLog_2 (Sum.inr j : FrameTopSideSideData r) θ a b (t (.inr j)) v)
  have hT : (1 : ℝ) ≤ exSubalgAlgIndep r := by
    have h1 : 1 ≤ r := by omega
    have := valuePos_73 r h1
    exact_mod_cast this
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast (by omega : 1 ≤ r)
  set o := inlLog_2 (Sum.inr j : FrameTopSideSideData r) θ a b (t (.inr j)) v with inlLogInr
  have e2 : (exSubalgAlgIndep r : ℝ) * ((1 / 2 - 1 / (2 * exSubalgAlgIndep r)) * o 1) = exSubalgAlgIndep r * o 1 / 2 - o 1 / 2 := by
    field_simp
  have p1 : 0 ≤ (exSubalgAlgIndep r : ℝ) * (o 0 - o 0 / r) := mul_nonneg (by linarith) (sub_nonneg.2 (div_le_self (ho 0) hr1))
  have hAddEqBy_199 : o 1 ≤ 3 * o 0 + 20 * r := by
    rw [hSumUnivSixEq] at hsum; linarith [ho 0, ho 2, ho 3, ho 4, ho 5]
  have p2 : (exSubalgAlgIndep r : ℝ) * o 1 ≤ exSubalgAlgIndep r * (3 * o 0 + 20 * r) := mul_le_mul_of_nonneg_left hAddEqBy_199 (by linarith)
  have p3A : 0 ≤ (exSubalgAlgIndep r : ℝ) * o 1 := mul_nonneg (by linarith) (ho 1)
  have primrecGtPair : 0 ≤ (exSubalgAlgIndep r : ℝ) * (o 0 / r) := mul_nonneg (by linarith) (div_nonneg (ho 0) (by linarith))
  have primrecGt : 0 ≤ (exSubalgAlgIndep r : ℝ) * o 0 := mul_nonneg (by linarith) (ho 0)
  have mulVecAddMulVecSmul : 0 ≤ (exSubalgAlgIndep r : ℝ) * r := by nlinarith
  have hSumEqSumNonneg_4 : 0 ≤ ∑ s, o s := Finset.sum_nonneg fun s _ => ho s
  rw [abs_le]
  constructor <;> nlinarith [e2, p1, p2, p3A, primrecGtPair, primrecGt, mulVecAddMulVecSmul, hsum, hSumEqSumNonneg_4, ho 0, ho 1]
/-- 证明关于LeastShiftRelSymbolData的断言。 -/
theorem updateBoundMvPoly (ht : ∀ f, ValH hcc hr θ a b S f (t f)) (f : FrameTopSideSideData r) (w : PlaceA F) (hw : placeAux_11 hcc hr a b S f w) :
    f.LeastShiftRelSymbolData (updateBound θ a b t f w) (mvP4 hcc hr θ a b t f w) := by
  rcases w with v | v
  · exact ((ht f).2.1 v hw.1 hw.2).1
  · exact ((ht f).2.2 v hw).1
end Cover
end FactorialOrderCond
end Arithmetic.Flat.SlopeTwoReduction
end
end

section -- P.M20011
open scoped BigOperators
open Classical
noncomputable section
namespace Arithmetic.Flat.SlopeTwoReduction
open MvPolynomial NumberField modularCard Arithmetic.AllDegreesForm Module IsDedekindDomain
open FactorialOrderCond APF APF.PPM.WCP in
/-- 在有限位选最大重数，在无穷位选最小绝对值。把局部条件同时编码为加权齐次多项式，并用求和界验证整体消失所需的不等式。 -/ theorem hordBoundHsize : FactorialOrderCond := by
  intro h2 hloc hcc hfin hinf hsum idealSpan_48 hstepA hmono F _ _ x θ a b r hr hb hθ hRkE hineq
  have hr2Aux : 2 ≤ r := by omega
  have habc : a * b * (a + b) ≠ 0 := hb.eq.2
  have hS : ∀ v, v ∈ idealNeZero a b habc ↔ a * b * (a + b) ∈ v.asIdeal := asIdealIff a b habc
  have hordBound := hsum F x θ a b (idealNeZero a b habc) (top a b) (intCoeff a b) (low a b) hb hS
    (fun v _ => ⟨coeffLeTop a b v, valuationEqEq_34 a b v⟩) (lowBd a b)
  dsimp only at hordBound
  obtain ⟨A1, A2, BallEncardCondition, BallSigCondition, BallDifferentiableOnCondition⟩ := hordBound
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hENNRealGt : ∀ v : HeightOneSpectrum (𝓞 F), 0 ≤ eNNRealLeMetric v := fun v => Real.log_nonneg (by
    have : Ideal.absNorm v.asIdeal ≠ 0 := by rw [Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot
    exact_mod_cast Nat.one_le_iff_ne_zero.2 this)
  have ha0 : a ≠ 0 := fun h => habc (by rw [h]; ring)
  have hb0Aux : b ≠ 0 := fun h => habc (by rw [h]; ring)
  have hAlgebraMapNeHv : a + b ≠ 0 := fun h => habc (by rw [h]; ring)
  have hordAux : ∀ v, ∀ i, valIdL v (![a, b, a + b] i) ≤ valIdL v (a * b * (a + b)) := by
    intro v i
    rw [orderEq_2 v (mul_ne_zero ha0 hb0Aux) hAlgebraMapNeHv, orderEq_2 v ha0 hb0Aux]
    fin_cases i <;> simp <;> omega
  have hex : ∀ v, intCoeff a b v ≤ valIdL v (a * b * (a + b)) := fun v => (Nat.sub_le _ _).trans (hordAux v _)
  have hSumEq_84 : 0 ≤ ∑ v ∈ idealNeZero a b habc, (intCoeff a b v : ℝ) * eNNRealLeMetric v := Finset.sum_nonneg fun v _ => mul_nonneg (by positivity) (hENNRealGt v)
  have hr' : (10 : ℝ) ≤ r := by exact_mod_cast hr
  have h4 : (4 * r : ℝ) ≤ θ := by
    have hSumBound_8 : ∑ v ∈ idealNeZero a b habc, (intCoeff a b v : ℝ) * eNNRealLeMetric v ≤
        ∑ v ∈ idealNeZero a b habc, (valIdL v (a * b * (a + b)) : ℝ) * eNNRealLeMetric v :=
      Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_right (by exact_mod_cast hex v) (hENNRealGt v)
    have h1 : (finrank ℚ F : ℝ) * (3 * AbcStatement.ht x - 8) ≤ finrank ℚ F * (3 * θ) := by linarith
    have := le_of_mul_le_mul_left h1 hd
    nlinarith
  have hT := valuePos_73 r (by omega)
  have hk := expIff r (by omega)
  have hValuePos_26 : 0 ≤ θ := le_trans (valueNonneg_7 a) hb.le.1
  choose t ht using jLeRk hcc hr2Aux hfin hinf hb h4 (idealNeZero a b habc) hS
  refine ⟨⟨θ, expBd r, val4 a b t, (fun f => f.factorizationRelation), (fun f => f.lead ^ exSubalgAlgIndep r),
      (fun f => exSubalgAlgIndep r * f.shiftExpBound), (fun f ψ => ∏ s, f.natDeg s ^ (ψ s : ℕ)),
      (fun f ψ => ∑ s, (ψ s : ℕ) * f.inlAux_13 s), use hcc hr2Aux θ a b (idealNeZero a b habc) t,
      idealNeZero a b habc, idlInc hcc hr2Aux a b, up hcc hr2Aux θ a b t, (fun v => .inr (low a b v)),
      evalNeTop hcc hr2Aux θ a b t, 250000 * r + 1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, rfl, fun i => ?_, ?_⟩
  · refine ⟨hb.le.2.2.2, topLePow r (by omega), fun l => ?_⟩
    obtain ⟨hw0, hwk⟩ := (idealSpan_48 r (exSubalgAlgIndep r) (numberFieldAbcStatement r) (.inr 0) hT hk).1 l
    refine ⟨hw0, hwk, ?_⟩
    rcases l with i | ⟨f, i⟩
    · fin_cases i
      · exact ⟨idealAbsNorm_9 h2 hloc hb.mem.1, by simpa [val4, expBd] using hb.le.1⟩
      · exact ⟨idealAbsNorm_9 h2 hloc hb.mem.2, by simpa [val4, expBd] using hb.le.2.1⟩
    · exact ⟨((ht f).1.flat.2 i).1, by simpa [val4, expBd] using ((ht f).1.flat.2 i).2⟩
  · intro f
    refine ⟨(idealSpan_48 r (exSubalgAlgIndep r) (numberFieldAbcStatement r) f hT hk).2.1, ?_⟩
    rw [aevalEqAlgebraMap_13 a b t f (renameEq_20 f)]
    exact (ht f).1.rel
  · intro f
    refine ⟨(idealSpan_48 r (exSubalgAlgIndep r) (numberFieldAbcStatement r) f hT hk).2.2.1, ?_, ?_⟩
    · rw [map_pow]; exact pow_ne_zero _ (coeffNeZero_4 θ a b t (ht f).1)
    · rw [map_pow]
      calc varLocalHeight (aeval (val4 a b t) f.lead ^ exSubalgAlgIndep r) ≤ exSubalgAlgIndep r * varLocalHeight (aeval (val4 a b t) f.lead) := powEqMul_9 _ _
        _ ≤ exSubalgAlgIndep r * (f.shiftExpBound * θ) := by gcongr; exact aevalLeMul_2 θ a b t (ht f).1 hValuePos_26
        _ = _ := by push_cast; ring
  · intro f ψ _
    refine ⟨(idealSpan_48 r (exSubalgAlgIndep r) (numberFieldAbcStatement r) f hT hk).2.2.2.2 ψ, ?_⟩
    rw [map_prod]
    refine (prodEqSum_9 _ _).trans ?_
    push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun s _ => ?_
    rw [map_pow, aevalEqAlgebraMap_13 a b t f (renameEq_17 f s)]
    refine (powEqMul_9 _ _).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left ((ht f).1.form s).2 (by positivity)
  · intro v hvAux ψ hψ
    show _ ∈ v.asIdeal ^ ⌈updateBoundMvPoly_2 hcc hr2Aux θ a b t (idlInc hcc hr2Aux a b v) (.inl v)⌉₊
    generalize hf : idlInc hcc hr2Aux a b v = f at hψ ⊢
    have hmem := (Finset.mem_filter.1 hψ).2 (.inl v) ⟨hvAux, hf⟩
    have hNeA : ∀ s, aeval (elimValueValue a b (t f)) (f.natDeg s) ≠ 0 := fun s => ((ht f).1.form s).1
    apply xMemAsIdeal
    have heq : aeval (val4 a b t) (∏ s, f.natDeg s ^ (ψ s : ℕ)) = ∏ s, aeval (elimValueValue a b (t f)) (f.natDeg s) ^ (ψ s : ℕ) := by
      rw [map_prod]; exact Finset.prod_congr rfl fun s _ => by rw [map_pow, aevalEqAlgebraMap_13 a b t f (renameEq_17 f s)]
    rw [heq, cardGt_6 v _ _ (fun s => pow_ne_zero _ (hNeA s))]
    simp only [orderEq_3 v (hNeA _)]
    rw [Nat.ceil_le]
    push_cast
    exact hmem
  · intro v ψ hψ
    show v _ * Real.exp (evalNeTop hcc hr2Aux θ a b t v + _) ≤ _
    unfold evalNeTop
    have hmem := (Finset.mem_filter.1 hψ).2 (.inr v) rfl
    generalize hj : low a b v = j at hψ hmem ⊢
    have hNeA : ∀ s, ((aeval (elimValueValue a b (t (.inr j))) (FrameTopSideSideData.natDeg (Sum.inr j : FrameTopSideSideData r) s) : 𝓞 F) : F) ≠ 0 := fun s h =>
      ((ht (.inr j)).1.form s).1 (by exact_mod_cast h)
    have hpos : ∀ s, 0 < v ((aeval (elimValueValue a b (t (.inr j))) (FrameTopSideSideData.natDeg (Sum.inr j : FrameTopSideSideData r) s) : 𝓞 F) : F) := fun s =>
      (InfinitePlace.pos_iff).2 (hNeA s)
    have heq : aeval (val4 a b t) (∏ s, FrameTopSideSideData.natDeg (Sum.inr j : FrameTopSideSideData r) s ^ (ψ s : ℕ)) =
        ∏ s, aeval (elimValueValue a b (t (.inr j))) (FrameTopSideSideData.natDeg (Sum.inr j : FrameTopSideSideData r) s) ^ (ψ s : ℕ) := by
      rw [map_prod]
      exact Finset.prod_congr rfl fun s _ => by rw [map_pow, aevalEqAlgebraMap_13 a b t _ (renameEq_17 _ s)]
    have hlead : FrameTopSideSideData.lead (Sum.inr j : FrameTopSideSideData r) = FrameTopSideSideData.natDeg (Sum.inr j : FrameTopSideSideData r) 5 := by
      simp [FrameTopSideSideData.lead, FrameTopSideSideData.mvPE, FrameTopSideSideData.shift, FrameTopSideSideData.e, FrameTopSideSideData.natDeg]
    have heq' : aeval (val4 a b t) (FrameTopSideSideData.lead (Sum.inr j : FrameTopSideSideData r) ^ exSubalgAlgIndep r) =
        aeval (elimValueValue a b (t (.inr j))) (FrameTopSideSideData.natDeg (Sum.inr j : FrameTopSideSideData r) 5) ^ exSubalgAlgIndep r := by
      rw [map_pow, aevalEqAlgebraMap_13 a b t _ (renameEqLead _), hlead]
    rw [heq, heq']
    push_cast
    rw [map_prod, map_pow]
    simp only [map_pow]
    have hA : 0 < ∏ s, v ((aeval (elimValueValue a b (t (.inr j))) (FrameTopSideSideData.natDeg (Sum.inr j : FrameTopSideSideData r) s) : 𝓞 F) : F) ^ (ψ s : ℕ) :=
      Finset.prod_pos fun s _ => pow_pos (hpos s) _
    rw [← Real.exp_log hA, ← Real.exp_log (pow_pos (hpos 5) _), ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp,
      Real.log_prod fun s _ => (pow_pos (hpos s) _).ne', Real.log_pow]
    simp only [Real.log_pow]
    have diffExp : ∀ s, Real.log (v ((aeval (elimValueValue a b (t (.inr j))) (FrameTopSideSideData.natDeg (Sum.inr j : FrameTopSideSideData r) s) : 𝓞 F) : F)) =
        FrameTopSideSideData.inlAux_13 (Sum.inr j : FrameTopSideSideData r) s * θ - updateBound θ a b t (.inr j) (.inr v) s := fun s => by
      show _ = _ - (_ - _); ring
    simp only [diffExp]
    have hlo : FrameTopSideSideData.leastShift (Sum.inr j : FrameTopSideSideData r) (updateBound θ a b t (.inr j) (.inr v)) = updateBound θ a b t (.inr j) (.inr v) 5 := by
      simp [FrameTopSideSideData.leastShift, FrameTopSideSideData.e]
    have valuationAux_86 : (FrameTopSideSideData.shiftExpBound (Sum.inr j : FrameTopSideSideData r) : ℝ) = FrameTopSideSideData.inlAux_13 (Sum.inr j : FrameTopSideSideData r) 5 := by
      simp [FrameTopSideSideData.shiftExpBound, FrameTopSideSideData.shift, FrameTopSideSideData.e, FrameTopSideSideData.inlAux_13, FrameTopSideSideData.expBd]
    rw [hlo]
    push_cast
    rw [valuationAux_86]
    have h2 : ∑ s, (ψ s : ℝ) * (FrameTopSideSideData.inlAux_13 (Sum.inr j : FrameTopSideSideData r) s * θ - updateBound θ a b t (.inr j) (.inr v) s) =
        (∑ s, (ψ s : ℝ) * FrameTopSideSideData.inlAux_13 (Sum.inr j : FrameTopSideSideData r) s) * θ - ∑ s, (ψ s : ℝ) * updateBound θ a b t (.inr j) (.inr v) s := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun s _ => by ring
    rw [h2]
    push_cast at hmem
    nlinarith [hmem]
  · have hR : logRootDiscr F ≤ θ := by
      have h := hb.le.2.2.2
      unfold logFinrank_4 at h
      push_cast at h
      nlinarith [sq_nonneg (1 + Real.log (finrank ℚ F))]
    exact massLeMul _ hENNRealGt (fun v => by positivity) (logNonneg_44 hcc hr2Aux θ a b _ t ht)
      (fun v hvAux => powBd196 hcc hr2Aux θ a b _ t ht v hvAux (oneLeValEq_2 v habc ((hS v).1 hvAux)) (hex v))
      (logLow hcc hr2Aux θ a b _ t ht) (by exact_mod_cast InfinitePlace.sum_mult_eq) BallEncardCondition BallDifferentiableOnCondition hR h4
      (by exact_mod_cast valuePos_73 r (by omega)) (by positivity) hd.le (powBoundAux_643 r (by omega))
  · have hP : 0 ≤ ∑ v : InfinitePlace F, (v.mult : ℝ) * (θ - Real.log (v ((![a, b, a + b] (low a b v) : 𝓞 F) : F))) :=
      Finset.sum_nonneg fun v _ => mul_nonneg (by positivity) (logNonneg_44 hcc hr2Aux θ a b _ t ht v)
    have hT' : (exSubalgAlgIndep r : ℝ) = 100000 * r := by unfold exSubalgAlgIndep; push_cast; ring
    have hF := Finset.sum_le_sum fun v hvAux => mul_le_mul_of_nonneg_right
      (valuationEqBound_6 hcc hr2Aux θ a b (idealNeZero a b habc) t ht v hvAux) (hENNRealGt v)
    have hI := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => mul_le_mul_of_nonneg_left
      (logBound_267 hcc hr2Aux θ a b (idealNeZero a b habc) t ht v) (by positivity : (0 : ℝ) ≤ v.mult)
    have hm : (∑ v : InfinitePlace F, (v.mult : ℝ)) = finrank ℚ F := by exact_mod_cast InfinitePlace.sum_mult_eq
    have hL : (r : ℝ) * ∑ v ∈ idealNeZero a b habc, (logIdealInclusion hcc hr2Aux a b v : ℝ) * eNNRealLeMetric v ≤
        r * ∑ v ∈ idealNeZero a b habc, ((min (intCoeff a b v) 1 : ℕ) : ℝ) * eNNRealLeMetric v +
        (r + 2) * ∑ v ∈ idealNeZero a b habc, (multiplicityAsIdeal v : ℝ) * eNNRealLeMetric v + ∑ v ∈ idealNeZero a b habc, (intCoeff a b v : ℝ) * eNNRealLeMetric v := by
      have := Finset.sum_le_sum fun v (_ : v ∈ idealNeZero a b habc) => mul_le_mul_of_nonneg_right
        (by exact_mod_cast (matrixEq_209 hcc hr2Aux a b v).2.2 : (r : ℝ) * (logIdealInclusion hcc hr2Aux a b v : ℝ) ≤
          r * ((min (intCoeff a b v) 1 : ℕ) : ℝ) + (r + 2) * (multiplicityAsIdeal v : ℝ) + (intCoeff a b v : ℝ)) (hENNRealGt v)
      simp only [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum] at this
      linarith [this]
    simp only [add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum] at hF
    simp only [← mul_assoc a b (a + b)] at hF
    have hI' : ∀ v : InfinitePlace F, (v.mult : ℝ) * ((100000 * r - 100003 : ℝ) *
        (θ - Real.log (v ((![a, b, a + b] (low a b v) : 𝓞 F) : F))) - (600000 * r ^ 2 + 20 * r)) =
        (100000 * r - 100003 : ℝ) * ((v.mult : ℝ) * (θ - Real.log (v ((![a, b, a + b] (low a b v) : 𝓞 F) : F)))) -
        (600000 * r ^ 2 + 20 * r) * (v.mult : ℝ) := fun v => by ring
    simp only [hI', Finset.sum_sub_distrib, ← Finset.mul_sum, hm] at hI
    set MatrixCond_3 := ∑ v ∈ idealNeZero a b habc, (intCoeff a b v : ℝ) * eNNRealLeMetric v with matrixCond_103
    set OfAssociativeAlgebraOfAssociativeTheory_2 := ∑ v ∈ idealNeZero a b habc, (valIdL v (![b, a, a] (top a b v)) : ℝ) * eNNRealLeMetric v with valuationEqTop_2
    set SL := ∑ v ∈ idealNeZero a b habc, (logIdealInclusion hcc hr2Aux a b v : ℝ) * eNNRealLeMetric v with leadAux_17
    set valuationEq_254 := ∑ v ∈ idealNeZero a b habc, (valIdL v (a * b * (a + b)) : ℝ) * eNNRealLeMetric v with valuationEq_255
    set PP := ∑ v : InfinitePlace F, (v.mult : ℝ) * (θ - Real.log (v ((![a, b, a + b] (low a b v) : 𝓞 F) : F))) with infinitePlaceMult_14
    have G := addLeMatrixCond r (finrank ℚ F) (AbcStatement.ht x) θ (AbcStatement.logarithmicRadical x) (logRootDiscr F) _ _ _ _ _ _ _ hr' hd hθ hRkE hineq
      hSumEq_84 hP hL BallSigCondition BallDifferentiableOnCondition A1 A2 BallEncardCondition
    rw [hT'] at hF
    beta_reduce
    push_cast
    simp only [add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
    refine le_trans (le_of_eq ?_) (le_trans G (le_trans (le_of_eq ?_) (add_le_add hF hI)))
    · clear * -; ring
    · clear_value MatrixCond_3 OfAssociativeAlgebraOfAssociativeTheory_2 SL valuationEq_254 PP
      clear * -
      ring
  · exact ⟨rfl, rfl⟩
  · intro p _ hp B A P hExpBd9 hP
    have hk3 := coeffLeCard r (by omega)
    have hPowEqPoly : exSubalgAlgIndep r * symbolAux r < p := by have := addBound_105 r (by omega); omega
    have hp2 : p ≠ 2 := by have := addBound_105 r (by omega); unfold exSubalgAlgIndep at this hPowEqPoly; omega
    have hNatDegreeLeN : P ∈ smDep p _ (APF.ResGeo.PFC p) 1 3 := by
      have h3 := (hstepA p r (.inr 0) Empty (fun e => e.elim) (fun e => e.elim) (B 0) (A 0) hp2
        (by have := addLeLog r (by omega) (.inr 0 : FrameTopSideSideData r); omega) (hExpBd9 0) (fun e => e.elim)).1
      rw [← hP (.inr 0)]; exact h3
    refine ⟨?_, fun f => ?_⟩
    · have := powDep hNatDegreeLeN (exSubalgAlgIndep r)
      rw [depIffSupp] at this ⊢
      intro m hm
      refine (this m hm).trans ?_
      have : (exSubalgAlgIndep r : ℝ) * 3 ≤ numberFieldAbcStatement r := by exact_mod_cast (by
          have h8Aux : 3 ≤ symbolAux r := by unfold symbolAux; nlinarith [Nat.one_le_pow 3 (r + 1) (by omega)]
          have := addBound_105 r (by omega)
          have := Nat.mul_le_mul_left (exSubalgAlgIndep r) h8Aux
          omega : exSubalgAlgIndep r * 3 ≤ numberFieldAbcStatement r)
      exact_mod_cast this
    · have hO := hstepA p r f {w : PlaceA F // placeAux_11 hcc hr2Aux a b (idealNeZero a b habc) f w}
        (fun w => updateBound θ a b t f w.1) (fun w => mvP4 hcc hr2Aux θ a b t f w.1) (B f.fldE) (A f.fldE) hp2
        (by have := addLeLog r (by omega) f; omega) (hExpBd9 _) (fun w => updateBoundMvPoly hcc hr2Aux θ a b _ t ht f w.1 w.2)
      rw [hP f] at hO
      have hmem := Submodule.mem_inf.1 hO.2
      refine hmono p (IhCases r) (FrameTopSideSideData r) {w : PlaceA F // placeAux_11 hcc hr2Aux a b (idealNeZero a b habc) f w} (expBd r)
        (fun f => f.factorizationRelation) f.natDeg f.inlAux_13 (fun w => updateBound θ a b t f w.1) (symbolAux r) (exSubalgAlgIndep r) (numberFieldAbcStatement r)
        (250000 * r + 1 + exSubalgAlgIndep r * f.shiftExpBound) (f.shiftExpBound + 5 / 2 + 1 / (2 * p))
        (fun w => f.leastShift (updateBound θ a b t f w.1) + mvP4 hcc hr2Aux θ a b t f w.1 +
          (1 / 2 - 1 / (2 * p)) * updateBound θ a b t f w.1 1) f.lead P (use hcc hr2Aux θ a b (idealNeZero a b habc) t f)
        (fun w s => (updateBoundMvPoly hcc hr2Aux θ a b _ t ht f w.1 w.2).nonneg s)
        (fun s => (idealSpan_48 r (exSubalgAlgIndep r) (numberFieldAbcStatement r) f hT hk).2.2.2.1 s) hmem.1 hmem.2 ?_ hk3 ?_
      · have hp' : (exSubalgAlgIndep r : ℝ) < p := by exact_mod_cast hPowEqPoly.trans_le' (Nat.le_mul_of_pos_right _ (by unfold symbolAux; positivity))
        have h1 : (exSubalgAlgIndep r : ℝ) * (1 / (2 * p)) ≤ 1 := by
          rw [mul_one_div, div_le_one (by linarith [(by positivity : (0 : ℝ) ≤ exSubalgAlgIndep r)])]; linarith
        have hT' : (exSubalgAlgIndep r : ℝ) = 100000 * r := by unfold exSubalgAlgIndep; push_cast; ring
        have e1 : (exSubalgAlgIndep r : ℝ) * (f.shiftExpBound + 5 / 2 + 1 / (2 * p)) =
            exSubalgAlgIndep r * f.shiftExpBound + 250000    * r + exSubalgAlgIndep r * (1 / (2 * p)) := by
          linear_combination (5 / 2 : ℝ) * hT'
        refine le_trans (le_of_eq e1) ?_
        push_cast
        linarith
      · intro ψ hψ
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun w hw => ?_⟩
        have h := hψ ⟨w, hw⟩
        have hPrimrecSuccEq := (updateBoundMvPoly hcc hr2Aux θ a b _ t ht f w hw).nonneg 1
        have hp' : (exSubalgAlgIndep r : ℝ) ≤ p := by
          exact_mod_cast (hPowEqPoly.trans_le' (Nat.le_mul_of_pos_right _ (by unfold symbolAux; positivity))).le
        have hLtOfLtOfLeE : (0 : ℝ) < exSubalgAlgIndep r := by exact_mod_cast hT
        have hq : 1 / (2 * (p : ℝ)) ≤ 1 / (2 * exSubalgAlgIndep r) := one_div_le_one_div_of_le (by linarith) (by linarith)
        have key : (exSubalgAlgIndep r : ℝ) * ((1 / 2 - 1 / (2 * exSubalgAlgIndep r)) * updateBound θ a b t f w 1) ≤
            exSubalgAlgIndep r * ((1 / 2 - 1 / (2 * p)) * updateBound θ a b t f w 1) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) hPrimrecSuccEq) hLtOfLtOfLeE.le
        unfold updateBoundMvPoly_2
        simp only at h
        nlinarith [key, h]
end Arithmetic.Flat.SlopeTwoReduction
end
end

section -- P.M41233
namespace Arithmetic.Flat.SlopeTwoReduction
open Arithmetic.AllDegreesForm
/-- 汇集有限位与无穷位的构造、根基与判别式求和以及维特坐标中的反证步骤。 -/ theorem localToGlobalData : BirationalData where
  two := letIMvPoly
  loc := kaehlerDifferentialIdeal
  second := coeffEqAevalEq
  mulReal := outPrime_18
  classesTable := sizeValue
  mono := useMulPow
  step := hnextHdown
  fmA := oneLePowSuccPos
  base := arithmeticAllDegreesForm_17
  choice := powLePowRightMax
  finrankCastPos := hfinCompIdeal
  finite := hLdefSubmodZMod
  infinite := hrFinrankExp
  sumsA := hjDsimp
  cover := hordBoundHsize
  slope := hbaseHcert
end Arithmetic.Flat.SlopeTwoReduction
end

section -- P.M33844
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization
open Arithmetic.AllDegreesForm APF APF.Ultralimits RMA APF.PPM
open APF.ResGeo (PFC VecPow stabPow bVec ResGG DigMod Core)
/-- 规定和所需满足的全称条件。 -/ def PrimeNeZeroCond_4 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResGG p) [W.IsDense] (D : DigMod W) (S : PrSys D)
  (U : Set ℝ) (lam : ℝ≥0) (m : ℕ) (ι : ℕ ↪ ℕ) (l : ℕ), IsOpen U → U ⊆ windowRange p → SrLam p (gam U) lam → S.wittLow (gam U) lam ι (hyp (1 : stabPow p m) l) =
        (APF.RMA.box (S.co (gam U) lam (m + 1) (isHomE ι (bVec l : VecPow p m))) (lam • ResGeo.negFil W {elimBind p m ι l})) ∧
      ResGeo.RenamingDisjoint {elimBind p m ι l} (S.wittLow (gam U) lam ι (hyp (1 : stabPow p m) l))
/-- 规定维特向量所需满足的全称条件。 -/ def PrimeNeZeroCond_7 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResGG p) (n : ℕ) (ζ : BotCases W n)
  (ξ : SubmodZModCarrier W n) {A : Type} [Fintype A] [DecidableEq A] (Z : A → MSS → ZMod (p ^ n)) (l : A) (N : MatMod W.M) (h : sgEquiv),
    LocU (fun ω α => Z α ω) → (∀ a, h • ζ Z a = ζ (fun α => moveVar h (Z α)) a) → (∀ {σ : Type} [Fintype σ] (w : Matrix σ A (WittVectorSubfieldCarrier p)) a, IsFrame w →
      h • ξ Z w a = ξ (fun α => moveVar h (Z α)) w a) → MatrixSubfieldCond ζ ξ Z l N → MatrixSubfieldCond ζ ξ (fun α => moveVar h (Z α)) l (MatMod.map (W.rank_act h) N)
end Arithmetic.AllDegreesForm.ModuleRealization
end
end

section -- P.M98300
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization
open Arithmetic.AllDegreesForm APF APF.Ultralimits RMA APF.PPM
open APF.ResGeo (PFC VecPow stabPow bVec ResGG DigMod Core)
namespace PrimeNeZeroCond_4
open ResGeo IioEqUniv SuppIsDns
variable {p m : ℕ}
/-- 利用外延性证明左端表达式等于 APF.PPM.low p m l。 -/ theorem subgroupZModEqLow (l : ℕ) : (hyp (1 : stabPow p m) l ⊓ APF.PPM.low p m (l + 1) : sr5 p m) = APF.PPM.low p m l := by
  ext v
  simp only [Submodule.mem_inf, SupportedFrange.sgModIff2, APF.PPM.low, Finsupp.mem_supported', Set.mem_Iio, not_lt]
  constructor
  · rintro ⟨h₁, h₂⟩ x hx
    rcases hx.eq_or_lt with rfl | hx
    · exact h₁
    · exact h₂ x hx
  · intro h
    exact ⟨h l le_rfl, fun x hx => h x (Nat.le_of_succ_le hx)⟩
/-- 借助整数运算证明左端元素属于 hyp (1 : stabPow p m) l。 -/ theorem smSr2 {l k : ℕ} (hk : l + 1 ≤ k) : (bVec k : VecPow p m) ∈ hyp (1 : stabPow p m) l := by
  rw [SupportedFrange.sgModIff2]
  simp [Finsupp.single_apply]
  omega
end PrimeNeZeroCond_4
open ResGeo IioEqUniv SuppIsDns PrimeNeZeroCond_4 in
/-- 改写后证明条件 PrimeNeZeroCond_4。 -/ theorem lamSubmodSubfield : PrimeNeZeroCond_4 := by
  intro p _ _ W _ D S U lam m ι l _ _ ok
  set E := isHomE ι (bVec l : VecPow p m)
  set I₀ := coordIndices (p ^ (m + 1)) ι l
  set B := boxSum (Finset.range l) fun k => S.co (gam U) lam (m + 1) (isHomE ι (bVec k : VecPow p m))
  have hConeLamEq := coneLam S ok.pf (smSF (ι := ι) (m := m) l) lam
  have hSmEqSmul : DependsOn E ({elimBind p m ι l} : Finset MAI) := dependsSF (Finset.mem_singleton_self _)
  have addBound_13 := matSpan2 (fun k => coneLam S ok.pf (smSF (ι := ι) (m := m) k) lam) l
  have hValEqStep := smMatSz (ι := ι) S ok.pf (le_refl (APF.PPM.low p m l))
  have union : coordIndices (p ^ (m + 1)) ι (l + 1) = {elimBind p m ι l} ∪ I₀ := by
    rw [rangeImE, Finset.union_comm]
    simp [imInj]
    rfl
  have disjointSpan : Disjoint ({elimBind p m ι l} : Finset MAI) I₀ := by
    simpa [imInj] using (disjointIm (ι := ι) (p ^ (m + 1)) l).symm
  have hUnionEqCoeSubset : I₀ ⊆ coordIndices (p ^ (m + 1)) ι (l + 1) := union ▸ Finset.subset_union_right
  have hInfLeRight := (hValEqStep.renamingZ (dependsSz _)).mono hUnionEqCoeSubset
  have hAddBoundEq_2 := (addBound_13.2.renamingZ (dependsSz _)).mono hUnionEqCoeSubset
  have hLtSuccSelfEq := (smMatSz2 (Nat.lt_succ_self l) hConeLamEq.2).renamingZ (dependsSz _)
  have hSubmodMatrixEq_8 := (smMat3 (W := W) ⟨_, dependsSz I₀⟩).renamingZ (dependsSz I₀) |>.mono hUnionEqCoeSubset
  have swap := (dist2 (indepSF (ι := ι) (m := m) l) matH3 hConeLamEq.1 (by rw [xIdL]; exact hConeLamEq.1)
    ((smMatCl _).1.zero) hConeLamEq.2 hValEqStep addBound_13.2).2.2
  rw [xIdL, xIdL] at swap
  have range : (Finset.range (l + 1)).erase l = Finset.range l := by
    rw [Finset.range_add_one, Finset.erase_insert Finset.notMem_range_self]
  have eq : S.wittLow (gam U) lam ι (hyp (1 : stabPow p m) l) = (APF.RMA.box (S.co (gam U) lam (m + 1) E) (lam • negFil W {elimBind p m ι l})) := by
    rw [S.lamEqVec2 ok (d := l + 1) fun k hk => smSr2 hk, subgroupZModEqLow, PrSys.spanRange6, S.spanEqLam ok (Nat.lt_succ_self l), range,
      elimStepEq hInfLeRight ((clA _).1.box _ hLtSuccSelfEq _ hAddBoundEq_2), swap, wittEqLam S ok.pf ok.le l,
      ← elimStepEq hLtSuccSelfEq ((clA _).1.smul lam _ hSubmodMatrixEq_8), ← boxE, unionE disjointSpan, ← union]
  refine ⟨eq, ?_⟩
  rw [eq]
  exact (clA _).1.box _ (hConeLamEq.2.renamingZ hSmEqSmul) _ ((clA _).1.smul lam _ (UnionSdiff.leTopMat _))
end Arithmetic.AllDegreesForm.ModuleRealization
end
end

section -- P.M59630
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization
open Arithmetic.AllDegreesForm APF APF.Ultralimits RMA APF.PPM
open APF.ResGeo (PFC VecPow stabPow bVec ResGG DigMod Core)
/-- 分情况证明 IsFrame (matrixAux_90 l t w)。 -/ private theorem subfieldToFun {p : ℕ} [Fact p.Prime] [NeZero p] {A σ : Type} [DecidableEq A] (l : A)
    (t : (PFC p)ˣ) {w : Matrix σ A (WittVectorSubfieldCarrier p)} (hw : IsFrame w) : IsFrame (matrixAux_90 l t w) := by
  let f : (A → PFC p) →ₗ[PFC p] (A → PFC p) :=
    { toFun := fun v k => if k = l then (t : PFC p) * v k else v k
      map_add' := fun v v' => funext fun k => by simp only [Pi.add_apply]; split_ifs <;> ring
      map_smul' := fun c v => funext fun k => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring }
  have ker : LinearMap.ker f = ⊥ := LinearMap.ker_eq_bot.2 fun v v' e => funext fun k => by
    have algMap6 := congrFun e k
    by_cases hk : k = l
    · subst hk
      simpa [f] using algMap6
    · simpa [f, hk] using algMap6
  have mvPIffEval : (fun α k => (matrixAux_90 l t w α k).coeff 0) = f ∘ fun α k => (w α k).coeff 0 := by
    funext α k
    by_cases hk : k = l
    · subst hk
      simp [f, matrixAux_90, WittVector.mul_coeff_zero, WittVector.teichmuller_coeff_zero]
    · simp [f, matrixAux_90, hk]
  unfold IsFrame
  rw [mvPIffEval]
  exact hw.map' f ker
/-- 改写后证明关于SuccH的断言。 -/ private theorem torAux_3 {p : ℕ} [Fact p.Prime] [NeZero p] (W : ResGG p) (h : sgEquiv) (N : MatMod W.M) (D : ℕ)
    (t : (PFC p)ˣ) {x y : W.M.F} {c : ℝ} (hxy : SuccH (sgSub (N.tor p D t) • x) y c) : SuccH (sgSub ((MatMod.map (W.rank_act h) N).tor p D t) • (h • x)) (h • y) c := by
  have hk : FMS.SubAppH (W.act.hom h) := W.rank_act h
  change SuccH (sgSub ((MatMod.map hk N).tor p D t) • isHomA hk x) (isHomA hk y) c
  rw [← MatMod.unitsEqTor N hk, ← isHomEqSgSub hk, isHomIff hk]
  exact hxy
/-- 改写后证明条件 PrimeNeZeroCond_7。 -/ theorem comapBoundTor : PrimeNeZeroCond_7 := by
  intro p _ _ W n ζ ξ A _ _ Z l N h _ hζ hξ ⟨comapBdL, tor⟩
  refine ⟨fun a => ?_, fun w a t hw => ?_⟩
  · have hk : FMS.SubAppH (W.act.hom h) := W.rank_act h
    show (MatMod.map hk N).DifferentiableIcc (ζ (fun α => moveVar h (Z α)) a)
    rw [← hζ a]
    exact FMS.cone4 _ (hk Unit) N.topA (comapBdL a)
  · obtain ⟨c, hc⟩ := tor w a t hw
    refine ⟨c, hc.mono fun D hD => ?_⟩
    have exMatFull := torAux_3 W h N D (adjoinRoot D t) hD
    rw [hξ w a hw, hξ (matrixAux_90 l t w) a (subfieldToFun l t hw)] at exMatFull
    exact exMatFull
end Arithmetic.AllDegreesForm.ModuleRealization
end
end

section -- P.M98472
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization.IsAlgZero
open APF APF.Ultralimits RMA APF.PPM Arithmetic.AllDegreesForm
open APF.ResGeo (PFC VecPow stabPow bVec ResGG DigMod Core)
/-- 要求 X.Over {N | RkH 1 i N} (Λ.line v j) 等条件。 -/
def PrimeSubfieldCond_16 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (Ω : FMS.{0} (PFC p)) (κ : ℝ) (X : SFModules m Ω κ) (Λ : LineRealZMODCondIntRuleData X) (s : stabPow p m) (i : ℕ)
  (v : IsUnitRealZMODCondCarrier p) (j : ℕ), EquivSwapCond s i → v 0 = 0 → v i = 0 → v.IsUnitRealZMODCondCond → j ≤ m + 1 → X.Over {N | RkH 1 i N} (Λ.line v j) ∧
    (APF.RMA.box (APF.RMA.box (Λ.line v j) (X.ζ (isHomMap (bVec i) (m + 1 - j)))) (X.ζ (eval2 (bVec i)))) =
      (APF.RMA.box (X.a s • Λ.pt ((p : WittVectorSubfieldCarrier p) ^ (m + 1 - j) • v)) (X.ζ (eval2 (bVec i))))
/-- 要求存在 s 使 EquivSwapCond s i。 -/ def PrimeSubgroupZModCond_3 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m i : ℕ), ∃ s : stabPow p m, EquivSwapCond s i
/-- 要求 (sumMvPoly g v) 0 = 0 等条件。 -/
def PrimeSubgroupZModCond_2 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (g : stabPow p m) (v : IsUnitRealZMODCondCarrier p) (i : ℕ), v 0 = 0 →
  g.1 (bVec 0) = bVec 0 → valStrictBd g (hyp 1 0) = hyp 1 0 → v.IsUnitRealZMODCondCond →
  (sumMvPoly g v) 0 = 0 ∧ (sumMvPoly g v).IsUnitRealZMODCondCond ∧ ((∀ l, v l ≠ 0 → g.1 (bVec l) i = 0) → (sumMvPoly g v) i = 0) ∧
    ∀ c : WittVectorSubfieldCarrier p, sumMvPoly g (c • v) = c • sumMvPoly g v
/-- 用存在条件刻画与h有关的性质。 -/ def PrimeNeZeroCond_16 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResGG p) (m : ℕ) (ι : ℕ ↪ ℕ) (h : sgEquiv) (L : Finset ℕ),
  ∃ i ∉ L, moveVar h (isHomE ι (bVec i : VecPow p m)) = isHomE ι (bVec i) ∧ ∀ x : W.M.F, ResGeo.RenamingDisjoint {elimBind p m ι i} x → h • x = x
/-- 规定和所需满足的全称条件。 -/ def PrimeNeZeroCond_17 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResGG p) [W.IsDense] (D : DigMod W) (S : PrSys D) (U : Set ℝ) (lam : ℝ≥0)
  (m : ℕ), IsOpen U → U ⊆ windowRange p → SrLam p (gam U) lam → ∀ (ι : ℕ ↪ ℕ) (i k : ℕ), k ≤ m + 1 →
    ResGeo.RenamingDisjoint {elimBind p m ι i} (S.wittLow (gam U) lam ι (isHomMap (bVec i : VecPow p m) k)) ∧
      ResGeo.RenamingDisjoint {elimBind p m ι i} (S.wittLow (gam U) lam ι (eval2 (bVec i : VecPow p m)))
/-- 要求左端表达式等于 S.wittLow (gam U) lam ι (isHomMap a' j)。 -/
def PrimeNeZeroCond_45 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResGG p) [W.IsDense] (D : DigMod W) (S : PrSys D) (U : Set ℝ) (lam : ℝ≥0)
  (m : ℕ), IsOpen U → U ⊆ windowRange p → SrLam p (gam U) lam →
  ∀ (ι : ℕ ↪ ℕ) (h : sgEquiv) (a a' : VecPow p m) (j : ℕ), SgRk a → SgRk a' → j ≤ m + 1 → moveVar h (isHomE ι a) = isHomE ι a' →
    h • S.wittLow (gam U) lam ι (isHomMap a j) = S.wittLow (gam U) lam ι (isHomMap a' j)
/-- 要求存在满足模整数环条件的 u。 -/ def PrimeSubmodSubfieldCond_3 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (w : IsUnitRealZMODCondCarrier p),
  ∃ u : List (VecPow p m × PFC p), (∀ l ∈ u, ∃ k, w k ≠ 0 ∧ ∃ c : ℕ, l.1 = (p : ZMod (p ^ (m + 1))) ^ c • bVec k) ∧ (wittVectorTeichmuller u).RealZMODCond (m + 1) w
/-- 要求满足 PrimeSubmodSubfieldCond_3。 -/ def ArithAllDegreesFormCond_44 : Prop := PrimeSubfieldCond_4 → PrimeSubmodSubfieldCond_3
/-- 规定 h • isHomA hφ (X.a s • X.rkEqSm E u) 的等价表达式。 -/
def PrimeNeZeroCond_30 : Prop := PrimeNeZeroCond_4 → PrimeNeZeroCond_45 → ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResGG p) [W.IsDense] (D : DigMod W) (S : PrSys D) (U : Set ℝ) (lam : ℝ≥0)
  (m : ℕ), IsOpen U → U ⊆ windowRange p → SrLam p (gam U) lam → ∀ (ι : ℕ ↪ ℕ) (Ω : FMS.{0} (PFC p)) (κ : ℝ) (X : SFModules m Ω κ)
  (φ : Ω.toSMS.Hom W.M.toSMS) (hφ : FMS.SubAppH φ), (∀ N, ModulesH N → isHomA hφ (X.ζ N) = S.wittLow (gam U) lam ι N) →
  ∀ (h : sgEquiv) (g s : stabPow p m) (i E : ℕ) (u : List (VecPow p m × PFC p)), EquivSwapCond s i → i ≠ 0 →
    (∀ l ∈ u, l.1 0 = 0 ∧ l.1 i = 0 ∧ g.1 l.1 0 = 0 ∧ g.1 l.1 i = 0 ∧ moveVar h (isHomE ι l.1) = isHomE ι (g.1 l.1)) →
    moveVar h (isHomE ι (bVec i : VecPow p m)) = isHomE ι (bVec i) → (∀ x : W.M.F, ResGeo.RenamingDisjoint {elimBind p m ι i} x → h • x = x) →
    h • isHomA hφ (X.a s • X.rkEqSm E u) = isHomA hφ (X.a s • X.rkEqSm E (u.map fun l => (g.1 l.1, l.2)))
/-- 规定 h • isHomA hφ (X.a s • O.pt w) 的等价表达式。 -/
def PrimeNeZeroCond_21 : Prop := PrimeSubfieldCond_2 → PrimeSubmodSubfieldCond_3 → PrimeNeZeroCond_30 → PrimeNeZeroCond_4 → PrimeNeZeroCond_45 → ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResGG p) [W.IsDense] (D : DigMod W) (S : PrSys D) (U : Set ℝ) (lam : ℝ≥0)
  (m : ℕ), IsOpen U → U ⊆ windowRange p → SrLam p (gam U) lam → ∀ (ι : ℕ ↪ ℕ) (Ω : FMS.{0} (PFC p)) (κ : ℝ) (X : SFModules m Ω κ)
  (φ : Ω.toSMS.Hom W.M.toSMS) (hφ : FMS.SubAppH φ), (∀ N, ModulesH N → isHomA hφ (X.ζ N) = S.wittLow (gam U) lam ι N) →
  ∀ (O : WordSubmodSubfieldSubfieldRule X) (h : sgEquiv) (g s : stabPow p m) (i : ℕ) (w : IsUnitRealZMODCondCarrier p), EquivSwapCond s i → i ≠ 0 → w 0 = 0 → w i = 0 →
    g.1 (bVec 0) = bVec 0 → valStrictBd g (hyp 1 0) = hyp 1 0 →
    (∀ l, w l ≠ 0 → g.1 (bVec l) i = 0 ∧ moveVar h (isHomE ι (bVec l : VecPow p m)) = isHomE ι (g.1 (bVec l))) →
    moveVar h (isHomE ι (bVec i : VecPow p m)) = isHomE ι (bVec i) → (∀ x : W.M.F, ResGeo.RenamingDisjoint {elimBind p m ι i} x → h • x = x) →
    h • isHomA hφ (X.a s • O.pt w) = isHomA hφ (X.a s • O.pt (sumMvPoly g w))
/-- 要求满足 n.DifferentiableIcc (isHomA hφ y)。 -/
def PrimeNeZeroCond_18 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResGG p) [W.IsDense] (D : DigMod W) (S : PrSys D) (U : Set ℝ) (lam : ℝ≥0)
  (m : ℕ), IsOpen U → U ⊆ windowRange p → SrLam p (gam U) lam → ∀ (ι : ℕ ↪ ℕ) (Ω : FMS.{0} (PFC p)) (κ : ℝ) (X : SFModules m Ω κ)
  (φ : Ω.toSMS.Hom W.M.toSMS) (hφ : FMS.SubAppH φ), (∀ N, ModulesH N → isHomA hφ (X.ζ N) = S.wittLow (gam U) lam ι N) →
  ∀ (i : ℕ) (y : Ω.F) (n : MatMod W.M), X.Over {N | RkH 1 i N} y → ResGeo.RenamingDisjoint {elimBind p m ι i} n.up →
    ResGeo.RenamingDisjoint {elimBind p m ι i} n.degEv → n.DifferentiableIcc (isHomA hφ y)
/-- 规定n.DifferentiableIcc所需满足的全称条件。 -/ def PrimeNeZeroCond_29 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResGG p) (h : sgEquiv),
  (∀ x y : W.M.F, h • (APF.RMA.box x y) = (APF.RMA.box (h • x) (h • y))) ∧
    ∀ (n : MatMod W.M) (x : W.M.F), h • n.up = n.up → h • n.degEv = n.degEv → n.DifferentiableIcc x → n.DifferentiableIcc (h • x)
/-- 要求 x = y。 -/ def PrimeNeZeroCond_27 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResGG p) [W.IsDense] (D : DigMod W) (S : PrSys D) (U : Set ℝ) (lam : ℝ≥0)
  (m : ℕ), IsOpen U → U ⊆ windowRange p → SrLam p (gam U) lam → ∀ (ι : ℕ ↪ ℕ) (i k : ℕ) (x y : W.M.F), k ≤ m + 1 →
    (∀ n : MatMod W.M, ResGeo.RenamingDisjoint {elimBind p m ι i} n.up → ResGeo.RenamingDisjoint {elimBind p m ι i} n.degEv →
      n.DifferentiableIcc x ∧ n.DifferentiableIcc y) →
    (APF.RMA.box (APF.RMA.box x (S.wittLow (gam U) lam ι (isHomMap (bVec i : VecPow p m) k))) (S.wittLow (gam U) lam ι (eval2 (bVec i : VecPow p m)))) =
      (APF.RMA.box (APF.RMA.box y (S.wittLow (gam U) lam ι (isHomMap (bVec i : VecPow p m) k))) (S.wittLow (gam U) lam ι (eval2 (bVec i : VecPow p m)))) → x = y
end Arithmetic.AllDegreesForm.ModuleRealization.IsAlgZero
end
end

section -- P.M41582
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization.IsAlgZero
open APF APF.Ultralimits RMA APF.PPM Arithmetic.AllDegreesForm
open APF.ResGeo (PFC VecPow stabPow bVec ResGG DigMod Core)
namespace PrimeNeZeroCond_30
variable {p m : ℕ} [Fact p.Prime]
open Classical in
/-- 用VecPow定义 rootSharpMordellConjecture_3。 -/
def rootSharpMordellConjecture_3 {M : FMS.{0} (PFC p)} (L : VecPow p m → MatMod M) (D : ℕ) : VecPow p m → List (VecPow p m × PFC p) → (mvMat M)ˣ
  | _, [] => 1
  | v, l :: u => if h : l.2 = 0 then rootSharpMordellConjecture_3 L D v u else
      ((L v).tor p D (Units.mk0 _ h))⁻¹ * (L (v + l.1)).tor p D (Units.mk0 _ h) * rootSharpMordellConjecture_3 L D (v + l.1) u
variable {Ω : FMS.{0} (PFC p)} {κ : ℝ} (X : SFModules m Ω κ)
/-- 求出 X.maxLeRange D v u 的等价表达式。 -/
theorem indicatorEq_9 (D : ℕ) (v : VecPow p m) (u : List (VecPow p m × PFC p)) : X.maxLeRange D v u = rootSharpMordellConjecture_3 X.mvP3 D v u := by
  induction u generalizing v with
  | nil => rfl
  | cons l u ih => simp only [SFModules.maxLeRange, rootSharpMordellConjecture_3, ih]
/-- 用归纳法证明Units.map的等式。 -/ theorem unitsEq_7 {M M' : FMS.{0} (PFC p)} {Φ : M.toSMS.Hom M'.toSMS} (hΦ : FMS.SubAppH Φ) (L : VecPow p m → MatMod M)
    (D : ℕ) (v : VecPow p m) (u : List (VecPow p m × PFC p)) :
    Units.map (appIdSub Φ).toMonoidHom (rootSharpMordellConjecture_3 L D v u) = rootSharpMordellConjecture_3 (fun w => MatMod.map hΦ (L w)) D v u := by
  induction u generalizing v with
  | nil => exact map_one _
  | cons l u ih =>
    simp only [rootSharpMordellConjecture_3]
    split_ifs
    · exact ih v
    · rw [map_mul, map_mul, map_inv, MatMod.unitsEqTor, MatMod.unitsEqTor, ih]
/-- 求出 rootSharpMordellConjecture_3 L D v u 的等价表达式。 -/
theorem nilConsMem {M : FMS.{0} (PFC p)} (L L' : VecPow p m → MatMod M) (g : stabPow p m) (P : AddSubmonoid (VecPow p m))
    (hL : ∀ w ∈ P, L w = L' (g.1 w)) (D : ℕ) (u : List (VecPow p m × PFC p)) (hu : ∀ l ∈ u, l.1 ∈ P) :
    ∀ v ∈ P, rootSharpMordellConjecture_3 L D v u = rootSharpMordellConjecture_3 L' D (g.1 v) (u.map fun l => (g.1 l.1, l.2)) := by
  induction u with
  | nil => intro v _; rfl
  | cons l u ih =>
    intro v hvAux
    have ih := ih fun l hl => hu l (List.mem_cons_of_mem _ hl)
    have hl := add_mem hvAux (hu l List.mem_cons_self)
    simp only [List.map_cons, rootSharpMordellConjecture_3]
    split_ifs
    · exact ih v hvAux
    · rw [hL v hvAux, hL _ hl, ih _ hl, map_add]
/-- 求出 suppLeUniv (u.map fun l => (g.1 l.1, l.2)) 的等价表达式。 -/
theorem mapListSumMapMapGt (g : stabPow p m) (u : List (VecPow p m × PFC p)) : suppLeUniv (u.map fun l => (g.1 l.1, l.2)) = g.1 (suppLeUniv u) := by
  rw [suppLeUniv, suppLeUniv, map_list_sum, List.map_map, List.map_map]
  refine congrArg _ (List.map_congr_left fun l _ => ?_)
  by_cases h : l.2 = 0 <;> simp [h]
/-- 分情况证明 suppLeUniv u ∈ P。 -/ theorem pMem4 {P : AddSubmonoid (VecPow p m)} {u : List (VecPow p m × PFC p)} (h : ∀ l ∈ u, l.1 ∈ P) : suppLeUniv u ∈ P := by
  refine list_sum_mem fun x hx => ?_
  obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hx
  split_ifs
  exacts [zero_mem _, h l hl]
/-- 求出 X.rkEqSm D u 的等价表达式。 -/ theorem mvP48 (D : ℕ) (u : List (VecPow p m × PFC p)) : X.rkEqSm D u = sgSub (X.maxLeRange D 0 u) • (X.mvP3 (suppLeUniv u)).up := by
  have h := X.smEqSgSub D 0 u
  rwa [smEqZ, map_one, one_smul, zero_add] at h
/-- 求出 isHomA hΦ (X.rkEqSm D u) 的等价表达式。 -/ theorem isHomogEqMvPoly {M : FMS.{0} (PFC p)} {Φ : Ω.toSMS.Hom M.toSMS} (hΦ : FMS.SubAppH Φ) (D : ℕ)
    (u : List (VecPow p m × PFC p)) :
    isHomA hΦ (X.rkEqSm D u) = sgSub (rootSharpMordellConjecture_3 (fun w => MatMod.map hΦ (X.mvP3 w)) D 0 u) • (MatMod.map hΦ (X.mvP3 (suppLeUniv u))).up := by
  rw [mvP48, isHomEqSgSub, indicatorEq_9, unitsEq_7]
  rfl
/-- 求出 isHomA hΦ (X.a g • x) 的等价表达式。 -/ theorem actEq_4 {M : FMS.{0} (PFC p)} {Φ : Ω.toSMS.Hom M.toSMS} (hΦ : FMS.SubAppH Φ) (g : stabPow p m) (x : Ω.F) :
    isHomA hΦ (X.a g • x) = isHomA ((X.act.coneStep g).comp hΦ) x := L2F.ext (funext fun _ => rfl)
/-- 求出 isHomA (hΦ.comp hΨ) x 的等价表达式。 -/ theorem isHomogEq_2 {M M' M'' : FMS.{0} (PFC p)} {Φ : M.toSMS.Hom M'.toSMS} {Ψ : M'.toSMS.Hom M''.toSMS}
    (hΦ : FMS.SubAppH Φ) (hΨ : FMS.SubAppH Ψ) (x : M.F) : isHomA (hΦ.comp hΨ) x = isHomA hΨ (isHomA hΦ x) := L2F.ext (funext fun _ => rfl)
omit [Fact p.Prime] in
/-- 改写后证明 s.1 w = w。 -/ theorem wEq_18 {s : stabPow p m} {i : ℕ} (hs : EquivSwapCond s i) {w : VecPow p m} (h0 : w 0 = 0) (hi : w i = 0) :
    s.1 w = w := by
  conv_lhs => rw [← Finsupp.sum_single w]
  conv_rhs => rw [← Finsupp.sum_single w]
  simp only [Finsupp.sum, map_sum]
  refine Finset.sum_congr rfl fun l hl => ?_
  have hw := Finsupp.mem_support_iff.1 hl
  have hAlgNeZero : l ≠ 0 := by rintro rfl; exact hw h0
  have hli : l ≠ i := by rintro rfl; exact hw hi
  have e := hs l
  rw [Equiv.swap_apply_of_ne_of_ne hAlgNeZero hli] at e
  rw [← Finsupp.smul_single_one, map_smul]
  exact congrArg _ e
/-- 利用外延性证明 valStrictBd s (hyp 1 0) = hyp 1 i。 -/ theorem mulEqMulOneEq {s : stabPow p m} {i : ℕ} (hs : EquivSwapCond s i) : valStrictBd s (hyp 1 0) = hyp 1 i := by
  rw [mul72, mul_one, hyp, hyp]
  congr 1
  ext v
  constructor
  · rintro ⟨l, hl, rfl⟩
    refine ⟨Equiv.swap 0 i l, fun e => hl ?_, (hs l).symm⟩
    exact (Equiv.swap_apply_eq_iff.1 e).trans (Equiv.swap_apply_right 0 i)
  · rintro ⟨l, hl, rfl⟩
    refine ⟨Equiv.swap 0 i l, fun e => hl ?_, ?_⟩
    · exact (Equiv.swap_apply_eq_iff.1 e).trans (Equiv.swap_apply_left 0 i)
    · change s.1 (bVec _) = bVec l
      rw [hs, Equiv.swap_apply_self]
/-- 改写后证明和的等式。 -/ theorem isHomogEqAevalEq {M : FMS.{0} (PFC p)} {φ : Ω.toSMS.Hom M.toSMS} (hφ : FMS.SubAppH φ) (z : sr5 p m → M.F)
    (hz : ∀ N, ModulesH N → isHomA hφ (X.ζ N) = z N) {s : stabPow p m} {i : ℕ} (hs : EquivSwapCond s i) {w : VecPow p m}
    (h0 : w 0 = 0) (hi : w i = 0) : isHomA ((X.act.coneStep s).comp hφ) (X.mvP3 w).up = z (eval2 (bVec i + w)) ∧
      isHomA ((X.act.coneStep s).comp hφ) (X.mvP3 w).degEv = z (hyp 1 i) := by
  constructor
  · change isHomA _ (X.ζ (eval2 (bVec 0 + w.erase 0))) = _
    rw [← actEq_4, X.zModSubfldEq s (.inl (Submodule.fg_span_singleton _)), span21, Set.image_singleton, map_add,
      Finsupp.erase_of_notMem_support (by simpa using h0), wEq_18 hs h0 hi, hs, Equiv.swap_apply_left]
    exact hz _ (.inl (Submodule.fg_span_singleton _))
  · change isHomA _ (X.ζ (hyp 1 0)) = _
    rw [← actEq_4, X.zModSubfldEq s (.inr (SupportedFrange.sgZMod11 0)), mulEqMulOneEq hs]
    exact hz _ (.inr (SupportedFrange.sgZMod11 i))
omit [Fact p.Prime] in
/-- 求出 isHomE ι (a + b) 的等价表达式。 -/ theorem addEq_300 (ι : ℕ ↪ ℕ) (a b : VecPow p m) : isHomE ι (a + b) = isHomE ι a + isHomE ι b := by
  funext ω
  simp [isHomE, ResGeo.linearForm, Finsupp.sum_add_index', add_mul]
/-- 用carrier定义 addSubmonoidSubmodSubfield。 -/ def addSubmonoidSubmodSubfield (h : sgEquiv) (g : stabPow p m) (ι : ℕ ↪ ℕ) (i : ℕ) : AddSubmonoid (VecPow p m) :=
  { carrier := {w | w 0 = 0 ∧ w i = 0 ∧ g.1 w 0 = 0 ∧ g.1 w i = 0 ∧ moveVar h (isHomE ι w) = isHomE ι (g.1 w)}
  , add_mem' := by
      rintro a b ⟨a0, algebraicIndependentElim, swapApplyEqIff_4, swapApplyEqIff_3, ha⟩ ⟨b0A, bi, swapApplyEqIff_2, swapApplyEqIff_5, hb⟩
      refine ⟨by simp [a0, b0A], by simp [algebraicIndependentElim, bi], by simp [swapApplyEqIff_4, swapApplyEqIff_2], by simp [swapApplyEqIff_3, swapApplyEqIff_5], ?_⟩
      rw [map_add, addEq_300, addEq_300, ← ha, ← hb]
      rfl
    zero_mem' := by
      refine ⟨rfl, rfl, by simp, by simp, ?_⟩
      simp only [map_zero]
      funext ω
      simp [isHomE, ResGeo.linearForm] }
end PrimeNeZeroCond_30
open PrimeNeZeroCond_30 in
/-- 逐点验证条件 PrimeNeZeroCond_30。 -/ theorem lamAct : PrimeNeZeroCond_30 := by
  intro hHZ lamAux_118 p _ _ W _ D S U lam m hU hUI ep3 ι Ω κ X φ hφ zetaAux_5 h g s i E u hs hi0Aux hu heiImpl hfix
  let K := (X.act.coneStep s).comp hφ
  have hu' : ∀ l ∈ u, l.1 ∈ addSubmonoidSubmodSubfield h g ι i := hu
  have hL : ∀ w ∈ addSubmonoidSubmodSubfield h g ι i, MatMod.map (K.comp (W.rank_act h)) (X.mvP3 w) = MatMod.map K (X.mvP3 (g.1 w)) := by
    rintro w ⟨h0, hi, hg0, hgi, hvAux⟩
    obtain ⟨up, degEv⟩ := isHomogEqAevalEq X hφ _ zetaAux_5 hs h0 hi
    obtain ⟨up', hAddEqCastLe⟩ := isHomogEqAevalEq X hφ _ zetaAux_5 hs hg0 hgi
    refine MatMod.ext ?_ ?_
    · change isHomA (K.comp (W.rank_act h)) (X.mvP3 w).up = isHomA K (X.mvP3 (g.1 w)).up
      rw [isHomogEq_2 K (W.rank_act h), up, up']
      have e := lamAux_118 p W D S U lam m hU hUI ep3 ι h (bVec i + w) (bVec i + g.1 w) (m + 1)
        (isUnitOneLike (l := i) (by simp [hi])) (isUnitOneLike (l := i) (by simp [hgi])) le_rfl
        (by rw [addEq_300, addEq_300, ← hvAux]; exact congrArg (· + moveVar h (isHomE ι w)) heiImpl)
      rwa [addEqSpan, addEqSpan] at e
    · change isHomA (K.comp (W.rank_act h)) (X.mvP3 w).degEv = isHomA K (X.mvP3 (g.1 w)).degEv
      rw [isHomogEq_2 K (W.rank_act h), degEv, hAddEqCastLe]
      exact hfix _ (hHZ p W D S U lam m ι i hU hUI ep3).2
  rw [actEq_4, actEq_4, show h • isHomA K (X.rkEqSm E u) = isHomA (K.comp (W.rank_act h)) (X.rkEqSm E u) from
    L2F.ext (funext fun _ => rfl), isHomogEqMvPoly, isHomogEqMvPoly, nilConsMem _ (fun w => MatMod.map K (X.mvP3 w)) g _ hL E u hu' 0
    (zero_mem _), map_zero, mapListSumMapMapGt, hL _ (pMem4 hu')]
end Arithmetic.AllDegreesForm.ModuleRealization.IsAlgZero
end
end

section -- P.M50402
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization.IsAlgZero
open APF APF.PPM APF.ResGeo
namespace PrimeNeZeroCond_16
/-- 选取 i 使 elimBind p m ι i ∉ I。 -/ theorem atTopE (p m : ℕ) (ι : ℕ ↪ ℕ) (L : Finset ℕ) (I : Finset MAI) :
    ∃ i ∉ L, elimBind p m ι i ∉ I := by
  have fin : ((L : Set ℕ) ∪ (fun l => elimBind p m ι l) ⁻¹' (I : Set MAI)).Finite :=
    L.finite_toSet.union (I.finite_toSet.preimage fun a _ b _ e => ι.injective (RenamingSubset.iffBoth.1 e))
  obtain ⟨i, hi⟩ := fin.infinite_compl.nonempty
  simp only [Set.mem_compl_iff, Set.mem_union, Finset.mem_coe, Set.mem_preimage, not_or] at hi
  exact ⟨i, hi.1, hi.2⟩
/-- 逐点验证 moveVar h Z = Z。 -/ theorem locEqZ_3 {Γ : Type} {h : MixRen} {I J : Finset MAI} (hI : Renaming h.1 I) (hd : Disjoint J I)
    {Z : MSS → Γ} (hZImpl : DependsOn Z (J : Set MAI)) : moveVar h Z = Z := by
  have symm := (ILeSqLe.iffRenaming.1 (RenamingMemIm.renaming2 hI)).1
  refine funext fun ω => hZImpl fun n hn => symm ω n ?_
  exact Finset.disjoint_left.1 hd hn
end PrimeNeZeroCond_16
open PrimeNeZeroCond_16 in
/-- 由 p 推出 PrimeNeZeroCond_16。 -/ theorem disjointElimBind_2 : PrimeNeZeroCond_16 := by
  intro p _ _ W m ι h L
  obtain ⟨I, hI⟩ := h.2
  obtain ⟨i, hiL, hRangeEqMemInsertOfMem⟩ := atTopE p m ι L I
  have hd : Disjoint {elimBind p m ι i} I := Finset.disjoint_singleton_left.2 hRangeEqMemInsertOfMem
  refine ⟨i, hiL, locEqZ_3 hI hd (dependsSF (Finset.mem_singleton_self _)), fun x hx => ?_⟩
  exact hx h I hI hd
end Arithmetic.AllDegreesForm.ModuleRealization.IsAlgZero
end
end

section -- P.M61824
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization.IsAlgZero
open APF APF.Ultralimits RMA APF.PPM Arithmetic.AllDegreesForm
open APF.ResGeo (PFC VecPow stabPow bVec ResGG DigMod Core)
namespace PrimeNeZeroCond_17
variable {p : ℕ} [Fact p.Prime] {W : ResGG p} [W.IsDense] {D : DigMod W} (S : PrSys D) {U : Set ℝ} {lam : ℝ≥0}
/-- 改写后证明和的等式。 -/ theorem gamEq_27 (ok : SrLam p (gam U) lam) {m : ℕ} (ι : ℕ ↪ ℕ) (i : ℕ) {k : ℕ} (hk : k ≤ m + 1) :
    S.wittLow (gam U) lam ι (isHomMap (bVec i : VecPow p m) k) = S.G (gam U) (m + 1) k (isHomE ι (bVec i : VecPow p m)) := by
  rw [S.lamEqVec (smSingleton _ k), S.wittEqAdd ok.pf smSF7 hk]
/-- 改写后证明关于ResGeo.RenamingDisjoint的断言。 -/ theorem elimBindGam (ok : SrLam p (gam U) lam) {m : ℕ} (ι : ℕ ↪ ℕ) (i : ℕ) {k : ℕ} (hk : k ≤ m + 1) :
    ResGeo.RenamingDisjoint {elimBind p m ι i} (S.wittLow (gam U) lam ι (isHomMap (bVec i : VecPow p m) k)) := by
  rw [gamEq_27 S ok ι i hk]
  exact ((S.eqvReflMat ok.pf hk).eqv.evalEqU smSF).renamingZ (dependsSF (Finset.mem_singleton_self _))
end PrimeNeZeroCond_17
/-- 改写后证明条件 PrimeNeZeroCond_17。 -/ theorem lamAevalEq : PrimeNeZeroCond_17 := by
  intro p _ _ W _ D S U lam m _ _ ok ι i k hk
  refine ⟨PrimeNeZeroCond_17.elimBindGam S ok ι i hk, ?_⟩
  rw [eval2, ← addEqSpan]
  exact PrimeNeZeroCond_17.elimBindGam S ok ι i le_rfl
end Arithmetic.AllDegreesForm.ModuleRealization.IsAlgZero
end
end

section -- P.M83641
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization.IsAlgZero
open APF Arithmetic.AllDegreesForm
open APF.ResGeo (PFC VecPow stabPow bVec)
namespace PrimeSubgroupZModCond_2
variable {p : ℕ} [Fact p.Prime] {m : ℕ}
/-- 求出 sumMvPoly g v 的等价表达式。 -/ theorem finsuppEq_41 (g : stabPow p m) (v : IsUnitRealZMODCondCarrier p) :
    sumMvPoly g v = Finsupp.linearCombination (WittVectorSubfieldCarrier p) (fun l => mvPolyAux_30 (g.1 (bVec l))) v := (Finsupp.linearCombination_apply _ _).symm
/-- 改写后证明 sumMvPoly g v i = 0。 -/ theorem valueEqZero_385 (g : stabPow p m) (v : IsUnitRealZMODCondCarrier p) (i : ℕ)
    (h : ∀ l, v l ≠ 0 → g.1 (bVec l) i = 0) : sumMvPoly g v i = 0 := by
  unfold sumMvPoly
  rw [Finsupp.sum_apply]
  refine Finset.sum_eq_zero fun l hl => ?_
  simp [mvPolyAux_30, h l (Finsupp.mem_support_iff.1 hl)]
omit [Fact p.Prime] in
/-- 改写后证明 a 0 = 0。 -/ theorem valueEqZero_338 {a : VecPow p m} (ha : a ∈ PPM.hyp (1 : stabPow p m) 0) : a 0 = 0 := by
  have hle : PPM.hyp (1 : stabPow p m) 0 ≤ LinearMap.ker (Finsupp.lapply 0) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨k, hk, rfl⟩
    change (Finsupp.single k (1 : ZMod (p ^ (m + 1)))) 0 = 0
    rw [Finsupp.single_apply]
    exact ite_eq_right_iff.2 fun h => absurd h (Set.mem_compl_singleton_iff.1 hk)
  simpa using hle ha
/-- 用模整数环定义 zModSubfield。 -/ def zModSubfield (p m : ℕ) [Fact p.Prime] : ZMod (p ^ (m + 1)) →+* PFC p :=
  ZMod.castHom (dvd_pow_self p m.succ_ne_zero) (PFC p)
/-- 用维特向量定义 existsPresheafStalk。 -/ def existsPresheafStalk : IsUnitRealZMODCondCarrier p →+ (ℕ →₀ PFC p) :=
  Finsupp.mapRange.addMonoidHom (WittVector.constantCoeff (p := p) (R := PFC p)).toAddMonoidHom
/-- 给出 reduce 的逐点定义。 -/ def reduce (g : stabPow p m) : (ℕ →₀ PFC p) →ₗ[PFC p] (ℕ →₀ PFC p) :=
  Finsupp.linearCombination (PFC p) fun l => (g.1 (bVec l)).mapRange (zModSubfield p m) (map_zero _)
/-- 改写后证明左端表达式等于 zModSubfield p m x。 -/ theorem wittVectorEq_73 (x : ZMod (p ^ (m + 1))) :
    WittVector.constantCoeff ((x.val : WittVectorSubfieldCarrier p)) = zModSubfield p m x := by
  rw [map_natCast, zModSubfield, ZMod.castHom_apply, ZMod.natCast_val]
/-- 求出 existsPresheafStalk (x • mvPolyAux_30 a) 的等价表达式。 -/ theorem mvPolyEqWittVector_3 (x : WittVectorSubfieldCarrier p) (a : VecPow p m) :
    existsPresheafStalk (x • mvPolyAux_30 a) = WittVector.constantCoeff x • a.mapRange (zModSubfield p m) (map_zero _) := by
  ext i
  show WittVector.constantCoeff (x * ((a i).val : WittVectorSubfieldCarrier p)) = WittVector.constantCoeff x * zModSubfield p m (a i)
  rw [map_mul, wittVectorEq_73]
/-- 求出 existsPresheafStalk (sumMvPoly g v) 的等价表达式。 -/
theorem reduceEq_2 (g : stabPow p m) (v : IsUnitRealZMODCondCarrier p) : existsPresheafStalk (sumMvPoly g v) = reduce g (existsPresheafStalk v) := by
  induction v using Finsupp.induction_linear with
  | zero => simp [finsuppEq_41]
  | add v w hvAux hw =>
    rw [finsuppEq_41, map_add, ← finsuppEq_41, ← finsuppEq_41, map_add, hvAux, hw, map_add, map_add]
  | single l x =>
    rw [sumMvPoly, Finsupp.sum_single_index (by rw [zero_smul]), mvPolyEqWittVector_3]
    simp [existsPresheafStalk, reduce, Finsupp.linearCombination_single]
/-- 用归纳法证明子域的等式。 -/ theorem reduceEqMapRange (g : stabPow p m) (a : VecPow p m) :
    reduce g (a.mapRange (zModSubfield p m) (map_zero _)) = (g.1 a).mapRange (zModSubfield p m) (map_zero _) := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [Finsupp.mapRange_add (map_add _), map_add, ha, hb]
  | single l r =>
    have hsingle : (Finsupp.single l r : VecPow p m) = r • bVec l := by simp
    rw [Finsupp.mapRange_single, reduce, Finsupp.linearCombination_single, hsingle, map_smul]
    ext i
    simp
/-- 改写后证明 (reduce g) 的单射性。 -/ theorem injectiveReduce (g : stabPow p m) : Function.Injective (reduce g) := by
  have hinv : (reduce g⁻¹).comp (reduce g) = LinearMap.id := by
    refine Finsupp.lhom_ext fun l b => ?_
    have hback : (g⁻¹).1 (g.1 (bVec l)) = bVec l := by
      rw [← LinearEquiv.mul_apply, ← Subgroup.coe_mul, inv_mul_cancel]
      rfl
    have hsingle : reduce g (Finsupp.single l b) = b • (g.1 (bVec l)).mapRange (zModSubfield p m) (map_zero _) := Finsupp.linearCombination_single _ _ _
    rw [LinearMap.comp_apply, hsingle, map_smul, reduceEqMapRange, hback, Finsupp.mapRange_single, map_one, Finsupp.smul_single_one, LinearMap.id_apply]
  exact Function.LeftInverse.injective (g := reduce g⁻¹) fun w => LinearMap.congr_fun hinv w
/-- 化简后得到维特向量的等价条件。 -/ theorem isUnitIffWittVector (x : WittVectorSubfieldCarrier p) : IsUnit x ↔ WittVector.constantCoeff x ≠ 0 :=
  ⟨fun h => (h.map _).ne_zero, fun h => WittVector.isUnit_of_coeff_zero_ne_zero x (by simpa using h)⟩
/-- 逐步推得 (sumMvPoly g v).IsUnitRealZMODCondCond。 -/
theorem dFunLikeCongrFun (g : stabPow p m) {v : IsUnitRealZMODCondCarrier p} (hvAux : v.IsUnitRealZMODCondCond) : (sumMvPoly g v).IsUnitRealZMODCondCond := by
  obtain ⟨l, hl⟩ := hvAux
  have hNeA : existsPresheafStalk v ≠ 0 := fun h =>
    (isUnitIffWittVector _).1 hl (by simpa [existsPresheafStalk] using DFunLike.congr_fun h l)
  have hne' : existsPresheafStalk (sumMvPoly g v) ≠ 0 := by
    rw [reduceEq_2]
    exact fun h => hNeA (injectiveReduce g (h.trans (map_zero _).symm))
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 hne'
  exact ⟨i, (isUnitIffWittVector _).2 (by simpa [existsPresheafStalk] using hi)⟩
end PrimeSubgroupZModCond_2
open PrimeSubgroupZModCond_2 in
/-- 改写后证明条件 PrimeSubgroupZModCond_2。 -/ theorem submodSubfieldSubgroupZMod : PrimeSubgroupZModCond_2 := by
  intro p _ m g v i hv0Aux _ algMap147 hvAux
  refine ⟨valueEqZero_385 g v 0 fun l hl => ?_, dFunLikeCongrFun g hvAux, valueEqZero_385 g v i, fun c => ?_⟩
  · have hAlgNeZero : l ≠ 0 := by
      rintro rfl
      exact hl hv0Aux
    have hmem : bVec l ∈ PPM.hyp (1 : stabPow p m) 0 := Submodule.subset_span ⟨l, hAlgNeZero, rfl⟩
    refine valueEqZero_338 ?_
    rw [← algMap147]
    exact Submodule.mem_map_of_mem hmem
  · simp only [finsuppEq_41, map_smul]
end Arithmetic.AllDegreesForm.ModuleRealization.IsAlgZero
end
end

section -- P.M61002
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization.IsAlgZero
open APF APF.Ultralimits RMA APF.PPM Arithmetic.AllDegreesForm
open APF.ResGeo (PFC VecPow stabPow bVec ResGG DigMod Core)
/-- 改写后证明 (c • v) l = 0。 -/
private theorem valueEqZero_428 {p : ℕ} [Fact p.Prime] {v : IsUnitRealZMODCondCarrier p} {l : ℕ} (c : WittVectorSubfieldCarrier p) (h : v l = 0) : (c • v) l = 0 := by
  rw [Finsupp.smul_apply, h, smul_zero]
/-- 证明 v l 非零。 -/ private theorem valueNeZero_173 {p : ℕ} [Fact p.Prime] {v : IsUnitRealZMODCondCarrier p} {l : ℕ} {c : WittVectorSubfieldCarrier p} (h : (c • v) l ≠ 0) :
    v l ≠ 0 := fun e => h (valueEqZero_428 c e)
/-- 用反证法证明条件 LamSubfieldCond。 -/
theorem limLam (signE : PrimeSubfieldCond_16) (linkAux_10 : PrimeSubgroupZModCond_3) (linkAux_8 : PrimeSubgroupZModCond_2) (fname : PrimeNeZeroCond_16)
    (linkAux_9 : PrimeNeZeroCond_17) (linkAux_6 : PrimeNeZeroCond_45) (unifEqRoot : PrimeSubmodSubfieldCond_3) (linkAux_5 : PrimeNeZeroCond_30) (linkAux_11 : PrimeNeZeroCond_21)
    (hz : PrimeNeZeroCond_4) (linkAux_7 : PrimeNeZeroCond_18) (linkAux_13 : PrimeNeZeroCond_29) (linkAux_12 : PrimeNeZeroCond_27) : LamSubfieldCond := by
  intro lim p _ _ W _ D S U lam m hU hI ok ι Ω κ X φ hφ Λ h g v j link h0 hu hj hg0 hgh algMap147
  obtain ⟨i, hiL, hvar, hfix⟩ := fname p W m ι h
    (insert 0 (v.support ∪ v.support.biUnion fun l => (g.1 (bVec l)).support))
  have hi0Aux : i ≠ 0 := fun e => hiL (e ▸ Finset.mem_insert_self _ _)
  have hviImpl : v i = 0 := by
    by_contra hNeA
    exact hiL (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finsupp.mem_support_iff.2 hNeA)))
  have hgi : ∀ l, v l ≠ 0 → g.1 (bVec l) i = 0 := fun l hl => by
    by_contra hNeA
    exact hiL (Finset.mem_insert_of_mem (Finset.mem_union_right _
      (Finset.mem_biUnion.2 ⟨l, Finsupp.mem_support_iff.2 hl, Finsupp.mem_support_iff.2 hNeA⟩)))
  obtain ⟨s, hs⟩ := linkAux_10 p m i
  obtain ⟨h0Aux, hu', hi', hsmulA⟩ := linkAux_8 p m g v i h0 hg0 hgh hu
  obtain ⟨pMemIdeal, e1⟩ := signE p m Ω κ X Λ s i v j hs h0 hviImpl hu hj
  obtain ⟨hOverEq, e2⟩ := signE p m Ω κ X Λ s i (sumMvPoly g v) j hs h0Aux (hi' hgi) hu' hj
  have fixedFieldMemIcc := linkAux_11 lim unifEqRoot linkAux_5 hz linkAux_6 p W D S U lam m hU hI ok ι Ω κ X φ hφ link Λ.toWordSubmodSubfieldSubfieldRule h g s i
    ((p : WittVectorSubfieldCarrier p) ^ (m + 1 - j) • v) hs hi0Aux (valueEqZero_428 _ h0) (valueEqZero_428 _ hviImpl) hg0 hgh
    (fun l hl => ⟨hgi l (valueNeZero_173 hl), algMap147 l (valueNeZero_173 hl)⟩) hvar hfix
  rw [hsmulA] at fixedFieldMemIcc
  have hSubmodSubfieldEqInl : ModulesH (isHomMap (bVec i : VecPow p m) (m + 1 - j)) := .inl (smSingleton _ _)
  have hAevalEqEqInl : ModulesH (eval2 (bVec i : VecPow p m)) := .inl (Submodule.fg_span_singleton _)
  have on := linkAux_9 p W D S U lam m hU hI ok ι i (m + 1 - j) (Nat.sub_le _ _)
  replace e1 := congrArg (isHomA hφ) e1
  replace e2 := congrArg (isHomA hφ) e2
  simp only [isHomA, FMS.coneE] at e1 e2
  rw [← isHomA, ← isHomA, ← isHomA, ← isHomA, link _ hSubmodSubfieldEqInl, link _ hAevalEqEqInl] at e1 e2
  replace e1 := congrArg (h • ·) e1
  simp only [(linkAux_13 p W h).1, hfix _ on.1, hfix _ on.2] at e1
  rw [fixedFieldMemIcc] at e1
  refine linkAux_12 p W D S U lam m hU hI ok ι i (m + 1 - j) _ _ (Nat.sub_le _ _) (fun n hupAux hdn => ⟨?_, ?_⟩)
    (e1.trans e2.symm)
  · exact (linkAux_13 p W h).2 n _ (hfix _ hupAux) (hfix _ hdn)
      (linkAux_7 p W D S U lam m hU hI ok ι Ω κ X φ hφ link i _ n pMemIdeal hupAux hdn)
  · exact linkAux_7 p W D S U lam m hU hI ok ι Ω κ X φ hφ link i _ n hOverEq hupAux hdn
end Arithmetic.AllDegreesForm.ModuleRealization.IsAlgZero
end
end

section -- P.M02933
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization.IsAlgZero
open APF APF.Ultralimits RMA APF.PPM Arithmetic.AllDegreesForm
open APF.ResGeo (PFC VecPow stabPow bVec)
namespace PrimeSubfieldCond_16
variable {p : ℕ} {m : ℕ} {s : stabPow p m} {i : ℕ}
/-- 求出 ResGeo.column s l 的等价表达式。 -/ theorem equivEq_20 (hs : EquivSwapCond s i) (l : ℕ) : ResGeo.column s l = ResGeo.column 1 (Equiv.swap 0 i l) := by
  simp only [ResGeo.column, hs l]
  rfl
/-- 改写后证明 s.1 (bVec 0) = bVec i。 -/ theorem equivSwapApplyLeftEq (hs : EquivSwapCond s i) : s.1 (bVec 0) = bVec i := by
  rw [hs 0, Equiv.swap_apply_left]
/-- 利用外延性证明 hyp s 0 = hyp 1 i。 -/ theorem unfoldEquivEq_2 (hs : EquivSwapCond s i) : hyp s 0 = hyp 1 i := by
  unfold hyp
  congr 1
  ext x
  constructor
  · rintro ⟨l, hl, rfl⟩
    refine ⟨Equiv.swap 0 i l, fun h => hl ?_, (equivEq_20 hs l).symm⟩
    rw [Set.mem_singleton_iff] at h ⊢
    exact (Equiv.swap 0 i).injective (h.trans (Equiv.swap_apply_left 0 i).symm)
  · rintro ⟨l, hl, rfl⟩
    refine ⟨Equiv.swap 0 i l, fun h => hl ?_, ?_⟩
    · rw [Set.mem_singleton_iff] at h ⊢
      exact (Equiv.swap 0 i).injective (h.trans (Equiv.swap_apply_right 0 i).symm)
    · rw [equivEq_20 hs, Equiv.swap_apply_self]
/-- 改写后证明 RkH 1 i (valStrictBd s N)。 -/ theorem mulOneUnfold [Fact p.Prime] (hs : EquivSwapCond s i) {N : sr5 p m} (h : RkH 1 0 N) : RkH 1 i (valStrictBd s N) := by
  have exMatFull := h.valStrictBd s
  rw [mul_one] at exMatFull
  unfold RkH at exMatFull ⊢
  rw [unfoldEquivEq_2 hs, equivEq_20 hs, Equiv.swap_apply_left] at exMatFull
  exact exMatFull
variable [Fact p.Prime] {Ω : FMS.{0} (PFC p)} {κ : ℝ} {X : SFModules m Ω κ}
/-- 求出 isHomA h (X.a g • x) 的等价表达式。 -/ theorem actEq_4 (g : stabPow p m) {M : FMS.{0} (PFC p)} {Φ : Ω.toSMS.Hom M.toSMS} (h : FMS.SubAppH Φ) (x : Ω.F) :
    isHomA h (X.a g • x) = isHomA ((X.act.coneStep g).comp h) x := L2F.ext (funext fun _ => rfl)
/-- 改写后证明 X.Over {N | RkH 1 i N} (X.a s • y)。 -/ theorem overAux_12 (hs : EquivSwapCond s i) {y : Ω.F} (hy : X.Over {N | RkH 1 0 N} y) :
    X.Over {N | RkH 1 i N} (X.a s • y) := fun M Φ h n hn => by
  rw [actEq_4]
  refine hy M _ _ n fun N hN => ?_
  rw [← actEq_4, X.zModSubfldEq s (RkH.inlInr11 hN)]
  exact hn _ (mulOneUnfold hs hN)
end PrimeSubfieldCond_16
open PrimeSubfieldCond_16 in
/-- 改写后证明条件 PrimeSubfieldCond_16。 -/ theorem fixLine : PrimeSubfieldCond_16 := by
  intro p _ m Ω κ X Λ s i v j hs hv0Aux hviImpl hvAux hj
  have fix : X.a s • Λ.line v j = Λ.line v j := Λ.swap s i v j hv0Aux hviImpl hvAux hj hs
  refine ⟨fix ▸ overAux_12 hs (Λ.overLine v j hv0Aux hvAux hj), ?_⟩
  have law := congrArg (X.a s • ·) (Λ.cNePow v j hv0Aux hvAux hj)
  simp only [sg17.boxE] at law
  rwa [fix, X.zModSubfldEq s (.inl (smSingleton (bVec 0) (m + 1 - j))),
    X.zModSubfldEq s (.inl (Submodule.fg_span_singleton (bVec 0 : VecPow p m))), spanSingletonEq, span21, Set.image_singleton, equivSwapApplyLeftEq hs] at law
end Arithmetic.AllDegreesForm.ModuleRealization.IsAlgZero
end
end

section -- P.M17835
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization.IsAlgZero
open APF APF.Ultralimits RMA APF.PPM Arithmetic.AllDegreesForm
open APF.ResGeo (PFC VecPow stabPow bVec ResGG DigMod)
namespace PrimeNeZeroCond_27
/-- 逐点验证 x = y。 -/ theorem xEqY_2 {L : Type} [CRL L] {x y : L2F L} (h : SuccH x y 0) : x = y := by
  refine L2F.ext (funext fun a => ?_)
  have h₁ := h.1 a
  have h₂ := h.2 a
  rw [sub_zero] at h₁ h₂
  exact le_antisymm h₁ h₂
end PrimeNeZeroCond_27
/-- 逐步推得条件 PrimeNeZeroCond_27。 -/ theorem lamComapBound : PrimeNeZeroCond_27 := by
  intro p _ _ W _ D S U lam m _ _ ok ι i k x y hk comapBdL h
  obtain ⟨o₁, hValueEqZero_2, -, hBoxE, hLeRefl⟩ := S.submSubfldBd (ι := ι) ok i (le_refl (m + 1))
  obtain ⟨o₂, stepA3, -, hLam9, -⟩ := S.submSubfldBd (ι := ι) ok i hk
  have line : ∀ j ≤ m + 1, S.wittLow (gam U) lam ι (isHomMap (bVec i : VecPow p m) j) = S.G (gam U) (m + 1) j (isHomE ι (bVec i : VecPow p m)) :=
    fun j hj => (S.lamEqVec (smSingleton _ _)).trans (S.wittEqAdd ok.pf smSF7 hj)
  have hEqvRefl : ∀ j ≤ m + 1, ResGeo.RenamingDisjoint {elimBind p m ι i} (S.G (gam U) (m + 1) j (isHomE ι (bVec i : VecPow p m))) := by
    intro j hj
    have := ((S.eqvReflMat ok.pf hj).eqv.evalEqU (smSF (ι := ι) (l := i))).on elimSF.ge
    simpa [ResGeo.InrD.sr3, ResGeo.InrD.cardLeMul] using this
  have top : S.wittLow (gam U) lam ι (eval2 (bVec i : VecPow p m)) = S.G (gam U) (m + 1) (m + 1) (isHomE ι (bVec i : VecPow p m)) :=
    (congrArg _ (addEqSpan _).symm).trans (line _ le_rfl)
  rw [top, line k hk] at h
  let n₁ : MatMod W.M := ⟨_, o₁, hValueEqZero_2⟩
  let n₂ : MatMod W.M := ⟨_, o₂, stepA3⟩
  obtain ⟨x₁, y₁⟩ := comapBdL n₁ (hEqvRefl _ le_rfl) hBoxE
  obtain ⟨x₂, y₂⟩ := comapBdL n₂ (hEqvRefl _ hk) hLam9
  have base : SuccH (APF.RMA.box (APF.RMA.box x (S.G (gam U) (m + 1) k (isHomE ι (bVec i : VecPow p m)))) (S.G (gam U) (m + 1) (m + 1) (isHomE ι (bVec i))))
      (APF.RMA.box (APF.RMA.box y (S.G (gam U) (m + 1) k (isHomE ι (bVec i : VecPow p m)))) (S.G (gam U) (m + 1) (m + 1) (isHomE ι (bVec i)))) 0 := by
    rw [h]
    exact SuccH.reflA _ le_rfl
  have liftBd := SuccH.equivEqZero hValueEqZero_2 (hValueEqZero_2.stepA x₁ (hLeRefl k hk)) (hValueEqZero_2.stepA y₁ (hLeRefl k hk)) base
  exact PrimeNeZeroCond_27.xEqY_2 (liftBd.equivEqZero stepA3 x₂ y₂)
end Arithmetic.AllDegreesForm.ModuleRealization.IsAlgZero
end
end

section -- P.M90006
open scoped NNReal
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization.IsAlgZero
open APF APF.Ultralimits RMA APF.PPM Arithmetic.AllDegreesForm
open APF.ResGeo (PFC VecPow stabPow bVec ResGG DigMod Core)
namespace PrimeNeZeroCond_18
open ResGeo
variable {K : Type} [Field K] {W : GsGeo K} [W.IsDense]
/-- 改写后证明 L2F.PairingsAt x x' U。 -/ private theorem prodEqStep {I : Finset MAI} {x x' : W.M.F} (h : L2F.IsOpp x x') (hx : RenamingDisjoint I x)
    (hx' : RenamingDisjoint I x') {U : W.M.Sub Unit} (hU : U ∈ sub66 W I) : L2F.PairingsAt x x' U := by
  obtain ⟨I', hd, hU⟩ := hU
  have indep : ∀ {y : W.M.F}, RenamingDisjoint I y → ∀ a, FMS.rank (U ⊓ y.step a) = FMS.rank U * FMS.rank (y.step a) := fun hy a => by
    have := stepWord hU (hy.exMvPEval hd.symm a)
    rwa [SMS.Sub.nId, inf_comm, mul_comm] at this
  rw [L2F.PairingsAt, matEqMul18 (indep hx), matEqMul18 (indep hx'), h.eNNRealLeBall]
  ring
/-- 用线性估计证明 L2F.PairingsAt x x' S。 -/ private theorem smSz5 {I : Finset MAI} {x x' : W.M.F} (h : L2F.IsOpp x x') (hx : RenamingDisjoint I x)
    (hx' : RenamingDisjoint I x') {S : W.M.Sub Unit} (hS : StepIntg2 W I S) : L2F.PairingsAt x x' S := by
  have shift : ∀ {U : W.M.Sub Unit}, L2F.PairingsAt x x' U ↔ L2F.PairingsAt (x.shift (-x.mom1)) (x'.shift (-(-x.mom1))) U := fun {U} => by
    rw [L2F.PairingsAt, L2F.PairingsAt, L2F.matE26, L2F.matE26]
    constructor <;> intro e <;> linarith
  have mass : totalRank (W.M.Sub Unit) = 1 := W.mass
  refine shift.2 (FMS.subIffSubset (h.natAbsA _) ?_ (fun U hU => shift.1 (prodEqStep h hx hx' hU)) hS)
  rw [L2F.natAbsEqAdd, mass]
  ring
end PrimeNeZeroCond_18
/-- 改写后证明条件 PrimeNeZeroCond_18。 -/ theorem lamInlInr : PrimeNeZeroCond_18 := by
  intro p _ _ W _ D S U lam m _ _ ok ι Ω κ X φ hφ hζ i y n hy up degEv
  refine hy W.M φ hφ n fun N hN => ?_
  rw [hζ N hN.inlInr11]
  obtain ⟨d, on⟩ := S.exElimInrLam ok hN
  exact fun t => PrimeNeZeroCond_18.smSz5 n.topA up degEv (on.exMvPEval disjointBind t)
end Arithmetic.AllDegreesForm.ModuleRealization.IsAlgZero
end
end

section -- P.M47621
open Filter
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization.IsAlgZero
open APF APF.ResGeo
namespace PrimeSubgroupZModCond_3
/-- 以 Finsupp.domLCongr (Equiv.swap 0 i) 定义此量。 -/ def submodSubfieldZMod_5 (p m i : ℕ) : VecPow p m ≃ₗ[ZMod (p ^ (m + 1))] VecPow p m :=
  Finsupp.domLCongr (Equiv.swap 0 i)
/-- 求出 submodSubfieldZMod_5 p m i (bVec l) 的等价表达式。 -/ theorem equivEq_19 (p m i l : ℕ) : submodSubfieldZMod_5 p m i (bVec l) = bVec (Equiv.swap 0 i l) := by
  simp [submodSubfieldZMod_5, bVec]
/-- 借助整数运算证明 submodSubfieldZMod_5 p m i ∈ stabPow p m。 -/ theorem subgroupZModMembership_2 (p m i : ℕ) : submodSubfieldZMod_5 p m i ∈ stabPow p m := by
  show ∀ᶠ n in atTop, submodSubfieldZMod_5 p m i (Finsupp.single n 1) = Finsupp.single n 1
  filter_upwards [eventually_gt_atTop (max 0 i)] with n hn
  have h0 : n ≠ 0 := by omega
  have hi : n ≠ i := by omega
  have := equivEq_19 p m i n
  simpa [bVec, Equiv.swap_apply_of_ne_of_ne h0 hi] using this
end PrimeSubgroupZModCond_3
open PrimeSubgroupZModCond_3 in
/-- 由 p 推出 PrimeSubgroupZModCond_3。 -/ theorem equivEq_8 : PrimeSubgroupZModCond_3 := fun p _ m i =>
  ⟨⟨submodSubfieldZMod_5 p m i, subgroupZModMembership_2 p m i⟩, fun l => equivEq_19 p m i l⟩
end Arithmetic.AllDegreesForm.ModuleRealization.IsAlgZero
end
end

section -- P.M31096
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization.IsAlgZero
open APF APF.Ultralimits RMA APF.PPM Arithmetic.AllDegreesForm
open APF.ResGeo (PFC VecPow stabPow bVec ResGG DigMod Core)
/-- 改写后证明和的等式。 -/ private theorem gamEq_26 {p : ℕ} [Fact p.Prime] {W : ResGG p} [W.IsDense] {D : DigMod W} (S : PrSys D)
    {U : Set ℝ} {lam : ℝ≥0} {m : ℕ} (ok : SrLam p (gam U) lam) (ι : ℕ ↪ ℕ) (h : sgEquiv) {a : VecPow p m} (ha : SgRk a)
    {j : ℕ} (hj : j ≤ m + 1) : h • S.wittLow (gam U) lam ι (isHomMap a j) = S.G (gam U) (m + 1) j (moveVar h (isHomE ι a)) := by
  rw [S.lamEqVec (smSingleton a j), S.wittEqAdd ok.pf ha hj, (S.eqvReflMat ok.pf hj).eqv h _ (lowDepends ha)]
/-- 逐步推得条件 PrimeNeZeroCond_45。 -/ theorem lamHa : PrimeNeZeroCond_45 := by
  intro p _ _ W _ D S U lam m _ _ ok ι h a a' j ha ha' hj hvAux
  rw [gamEq_26 S ok ι h ha hj, hvAux]
  exact ((one_smul _ _).symm.trans (gamEq_26 S ok ι 1 ha' hj)).symm
end Arithmetic.AllDegreesForm.ModuleRealization.IsAlgZero
end
end

section -- P.M27336
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization.IsAlgZero
open APF APF.Ultralimits RMA APF.PPM Arithmetic.AllDegreesForm
open APF.ResGeo (ResGG)
/-- 改写后证明条件 PrimeNeZeroCond_29。 -/ theorem topAux_14 : PrimeNeZeroCond_29 := by
  intro p _ _ W h
  refine ⟨fun x y => GsGeo.sgAbsEq2 _ h x y, fun n x hu hd hx => ?_⟩
  have comapBd := FMS.cone4 _ (W.rank_act h Unit) n.topA hx
  change L2F.stepCan (h • n.up) (h • n.degEv) (h • x) at comapBd
  rwa [hu, hd] at comapBd
end Arithmetic.AllDegreesForm.ModuleRealization.IsAlgZero
end
end

section -- P.M08135
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization
open APF APF.Ultralimits RMA APF.PPM Arithmetic.AllDegreesForm
open APF.ResGeo (PFC VecPow stabPow bVec ResGG DigMod Core)
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResGG p} {n : ℕ}
/-- 根据条件分段定义 matrixFinrank。 -/
def matrixFinrank (y : WittVectorSubfieldCarrier p) : Matrix Unit Bool (WittVectorSubfieldCarrier p) := Matrix.of fun _ b => if b then y else 1
/-- 根据条件分段定义 submodZMod_20。 -/ def submodZMod_20 (Z X : MSS → ZMod (p ^ n)) (z : ZMod (p ^ n)) : Bool → MSS → ZMod (p ^ n) :=
  fun b ω => if b then X ω else Z ω + z * X ω
/-- 规定维特向量所需满足的全称条件。 -/ def ZModTorCond (ξ : SubmodZModCarrier W n) (V : Bool → MSS → ZMod (p ^ n)) (L : ZMod (p ^ n) → MatMod W.M) : Prop :=
  ∀ (z : ZMod (p ^ n)) (t : (PFC p)ˣ) (y : WittVectorSubfieldCarrier p) (a : Unit × Fin n → ℝ≥0),
    AtTopCond_2 p (fun D => sgSub ((L z).tor p D (adjoinRoot D t)) • ξ V (matrixFinrank y) a)
      (ξ V (matrixFinrank ((z.val : WittVectorSubfieldCarrier p) + WittVector.teichmuller p ((t⁻¹ : (PFC p)ˣ) : PFC p) * (y - (z.val : WittVectorSubfieldCarrier p)))) a)
/-- 规定维特向量所需满足的全称条件。 -/ def ZModMatrixFinrankCond (ξ : SubmodZModCarrier W n) (V : Bool → MSS → ZMod (p ^ n)) (L : ZMod (p ^ n) → MatMod W.M) : Prop :=
  ∀ (w : ZMod (p ^ n)) (t : PFC p) (y : WittVectorSubfieldCarrier p) (a : Unit × Fin n → ℝ≥0),
    AtTopCond_2 p (fun D => sgSub (torUnits L D w (subfieldAux_7 D t)) • ξ V (matrixFinrank y) a)
      (ξ V (matrixFinrank (y + WittVector.teichmuller p t * (w.val : WittVectorSubfieldCarrier p))) a)
/-- 要求存在满足乘方条件的 c。 -/ def GamLamCond {D : DigMod W} (S : PrSys D) (U : Set ℝ) (lam : ℝ≥0) : Prop :=
  ∀ (o : ℕ) (ξ : SubmodZModCarrier W (o + 1)) (ι : ℕ ↪ ℕ) (Ω : FMS.{0} (PFC p)) (X : SFModules o Ω (wtInner p (gam U) (gam U)))
    (φ : Ω.toSMS.Hom W.M.toSMS) (hφ : FMS.SubAppH φ), LamGamCond S U lam o ξ →
    (∀ N, ModulesH N → FMS.mapF φ (hφ Unit) (X.ζ N) = S.wittLow (gam U) lam ι N) → ∀ z : WittVectorSubfieldCarrier p, ∃ c : ℝ, ∀ᶠ D in atTop,
      ∀ x : WittVectorSubfieldCarrier p, (WittVector.frobenius)^[D + o] x = z →
        SuccH (sgSub (ofFnUnits (fun y => (X.finsuppEqAdd y).map hφ) D x) • ((X.finsuppEqAdd 0).map hφ).up)
          (ξ (submodZMod_20 (isHomE ι (bVec 0 : VecPow p o)) (isHomE ι (bVec 1 : VecPow p o)) 0) (matrixFinrank z) (Pi.single ((), Fin.last o) 1))
          (c / (p : ℝ) ^ D)
end Arithmetic.AllDegreesForm.ModuleRealization
end
end

section -- P.M82881
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization
open APF APF.Ultralimits RMA APF.PPM Arithmetic.AllDegreesForm
open APF.ResGeo (PFC VecPow stabPow bVec ResGG DigMod Core)
/-- 要求满足 ZModTorCond ξ (submodZMod_20 Z X 0) L。 -/ def PrimeNeZeroCond_66 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResGG p) (n : ℕ) (ζ : BotCases W n) (ξ : SubmodZModCarrier W n) (κ : ℝ)
    (Z X : MSS → ZMod (p ^ n)) (L : ZMod (p ^ n) → MatMod W.M), BaseSubmodZModBotData ζ ξ κ → BaseSubmodZModRuleData ζ ξ →
    LocU (fun ω b => submodZMod_20 Z X 0 b ω) → (∀ z, MatrixSubfieldCond ζ ξ (submodZMod_20 Z X z) false (L z)) → ZModTorCond ξ (submodZMod_20 Z X 0) L
/-- 要求满足 ZModMatrixFinrankCond ξ V L。 -/ def PrimeNeZeroCond_64 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResGG p) (n : ℕ) (ζ : BotCases W n) (ξ : SubmodZModCarrier W n)
    (V : Bool → MSS → ZMod (p ^ n)) (L : ZMod (p ^ n) → MatMod W.M), p ≠ 2 → BaseSubmodZModRuleData ζ ξ →
    LocU (fun ω b => V b ω) → ZModTorCond ξ V L → ZModMatrixFinrankCond ξ V L
/-- 要求存在满足乘方条件的 c。 -/ def PrimeNeZeroCond_60 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResGG p) (m : ℕ) (ζ : BotCases W (m + 1)) (ξ : SubmodZModCarrier W (m + 1))
    (V : Bool → MSS → ZMod (p ^ (m + 1))) (L : ZMod (p ^ (m + 1)) → MatMod W.M), BaseSubmodZModRuleData ζ ξ →
    LocU (fun ω b => V b ω) → ZModMatrixFinrankCond ξ V L → ∀ (z y : WittVectorSubfieldCarrier p) (a : Unit × Fin (m + 1) → ℝ≥0),
      ∃ c : ℝ, ∀ᶠ D in atTop, ∀ x : WittVectorSubfieldCarrier p, (WittVector.frobenius)^[D + m] x = z →
        SuccH (sgSub (ofFnUnits L D x) • ξ V (matrixFinrank y) a) (ξ V (matrixFinrank (y + z)) a) (c / (p : ℝ) ^ D)
/-- 规定矩阵所需满足的全称条件。 -/ def LamSubfieldCond_2 : Prop := PrimeNeZeroCond_3 fun {p} _ _ {W} _ S U lam o =>
  ∀ (ξ : SubmodZModCarrier W (o + 1)) (ι : ℕ ↪ ℕ) (Ω : FMS.{0} (PFC p)) (X : SFModules o Ω (wtInner p (gam U) (gam U)))
    (φ : Ω.toSMS.Hom W.M.toSMS) (hφ : FMS.SubAppH φ), LamGamCond S U lam o ξ → (∀ N, ModulesH N → FMS.mapF φ (hφ Unit) (X.ζ N) = S.wittLow (gam U) lam ι N) →
    LocU (fun ω b => submodZMod_20 (isHomE ι (bVec 0 : VecPow p o)) (isHomE ι (bVec 1 : VecPow p o)) 0 b ω) ∧
    ∀ z, MatrixSubfieldCond (S.gramEqDet (gam U) (o + 1)) ξ (submodZMod_20 (isHomE ι (bVec 0 : VecPow p o)) (isHomE ι (bVec 1 : VecPow p o)) z) false
      ((X.finsuppEqAdd z).map hφ)
/-- 规定 ((X.finsuppEqAdd 0).map hφ).up 的等价表达式。 -/ def LamSubfieldCond_3 : Prop := PrimeNeZeroCond_3 fun {p} _ _ {W} _ S U lam o =>
  ∀ (ξ : SubmodZModCarrier W (o + 1)) (ι : ℕ ↪ ℕ) (Ω : FMS.{0} (PFC p)) (X : SFModules o Ω (wtInner p (gam U) (gam U)))
    (φ : Ω.toSMS.Hom W.M.toSMS) (hφ : FMS.SubAppH φ), LamGamCond S U lam o ξ → (∀ N, ModulesH N → FMS.mapF φ (hφ Unit) (X.ζ N) = S.wittLow (gam U) lam ι N) →
    ((X.finsuppEqAdd 0).map hφ).up =
      ξ (submodZMod_20 (isHomE ι (bVec 0 : VecPow p o)) (isHomE ι (bVec 1 : VecPow p o)) 0) (matrixFinrank 0) (Pi.single ((), Fin.last o) 1)
/-- 用存在条件刻画与和有关的性质。 -/ def LamGamCond_5 : Prop := PrimeNeZeroCond_3 fun {p} _ _ _ _ S U lam m =>
  (∀ o, ∃ finIdx, LamGamCond S U lam o finIdx) → (LamSubmodCond_2 S U lam m fun _ => True) → GamLamCond S U lam →
    ∀ ξ, LamGamCond S U lam m ξ → SubmodZModCond_8 (S.gramEqDet (gam U) (m + 1)) ξ (wtInner p (gam U) (gam U))
end Arithmetic.AllDegreesForm.ModuleRealization
end
end

section -- P.M24025
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization
open APF APF.Ultralimits RMA APF.PPM Arithmetic.AllDegreesForm
open APF.ResGeo (PFC VecPow stabPow bVec ResGG DigMod Core)
section Blocks
open APF.ResGeo
variable {p : ℕ} [Fact p.Prime] {W : ResGG p} {Dg : DigMod W} [W.IsDense] (S : PrSys Dg) {U : Set ℝ} {lam : ℝ≥0} (ok : SrLam p (gam U) lam)
include ok
/-- 改写后证明和的等式。 -/ private theorem gam5 {m : ℕ} (ι : ℕ ↪ ℕ) (g : ResGeo.MixRen) {a : VecPow p m} (ha : SgRk a) {i : ℕ}
    (hi : i ≤ m + 1) : g • S.wittLow (gam U) lam ι (isHomMap a i) = S.G (gam U) (m + 1) i (moveVar g (isHomE ι a)) := by
  rw [S.lamEqVec (smSingleton a i), S.wittEqAdd ok.pf ha hi, (S.eqvReflMat ok.pf hi).eqv g _ (lowDepends ha)]
/-- 证明极化配对的等式。 -/ private theorem matEqZero51 {m m' : ℕ} {ι ι' : ℕ ↪ ℕ} (h : ∀ l l', ι l ≠ ι' l') {N : sr5 p m} {N' : sr5 p m'}
    (hN : ModulesH N) (hN' : ModulesH N') : cPair (S.wittLow (gam U) lam ι N) (S.wittLow (gam U) lam ι' N') = 0 := let ⟨_, _, on⟩ := S.lamIm ok hN
  let ⟨_, _, hcovA⟩ := S.lamIm ok hN'
  ResGeo.matEqZero6 (disjointA h _ _ _ _) (S.lamIm ok hN).1 on hcovA
variable [NeZero p]
/-- 改写后证明和的等式。 -/ private theorem gam16 {m n : ℕ} (hm : m < n) {L : MSS → ZMod (p ^ n)} (hL : LocU fun ω (_ : Unit) => L ω)
    {i : Fin n} (hi : (i : ℕ) ≤ m) : S.G (gam U) (m + 1) (i + 1) (ResGeo.lowDigits p (m + 1) ∘ L) = S.gramEqDet (gam U) n (fun _ : Unit => L) (Pi.single ((), i) 1) := by
  rw [S.finsupp3 ok.pf hL, ← S.addFilterEq (Nat.succ_le_succ hi) hm]
/-- 给出 gam_10 的逐点定义。 -/ private def gam_10 {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ] {j : σ → ℕ} {E : σ × Bool → MSS → ZMod (p ^ n)}
    (hj : ∀ β, j β < n) (hE : LocU fun ω α => E α ω) (ι : σ → ℕ ↪ ℕ) (g : ResGeo.MixRen)
    (sep : ∀ β β' l l', ι β l = ι β' l' → β = β')
    (hg : ∀ β b, moveVar g (ResGeo.coordVar (p ^ (j β + 1)) (ι β (Bool.toNat b))) = ResGeo.lowDigits p (j β + 1) ∘ E (β, b))
    (Ω : σ → FMS.{0} (PFC p)) (X : ∀ β, SFModules (j β) (Ω β) (wtInner p (gam U) (gam U)))
    (φ : ∀ β, (Ω β).toSMS.Hom W.M.toSMS) (hφ : ∀ β, FMS.SubAppH (φ β))
    (e : ∀ β N, ModulesH N → FMS.mapF (φ β) (hφ β Unit) ((X β).ζ N) = S.wittLow (gam U) lam (ι β) N) :
    SmModules (S.gramEqDet (gam U) n) (wtInner p (gam U) (gam U)) j E :=
  have val : ∀ β N, ModulesH N → FMS.mapF ((W.act.hom g).comp (φ β)) (((hφ β).comp (W.rank_act g)) Unit) ((X β).ζ N) =
      g • S.wittLow (gam U) lam (ι β) N := fun β N hN => by
    rw [← e β N hN]
    rfl
  { Ω := Ω, X := X, φ := fun β => (W.act.hom g).comp (φ β), logAbs := fun β => (hφ β).comp (W.rank_act g)
    suppE := fun β β' N N' ne hN hN' => by
      rw [val β N hN, val β' N' hN', mat11]
      exact matEqZero51 S ok (fun l l' e => ne (sep _ _ _ _ e)) hN hN'
    zMod_27 := fun β y i hi => by
      rw [val β _ (.inl (smSingleton _ _)), gam5 S ok _ g (smSF16 _) (Nat.succ_le_succ hi), ← gam16 S ok (hj β) (addGt26 hE β y) hi]
      congr 1
      funext ω
      have Z := congrFun (hg β false) ω
      have X := congrFun (hg β true) ω
      simp only [Function.comp_apply, Bool.toNat_false, Bool.toNat_true] at Z X
      simp only [isHomE, fmEqSym, mulEqMvP, finsuppEqCoord, Function.comp_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        ResGeo.polyId2L (hj β), ResGeo.polyIdL (hj β), Z, X]
    pairA := fun β i hi => by
      rw [val β _ (.inl (smSingleton _ _)), gam5 S ok _ g smSF19 (Nat.succ_le_succ hi),
        ← gam16 S ok (hj β) (amHomGt hE β) hi, isHomE, finsuppEqCoord, ← hg β true, Bool.toNat_true] }
end Blocks
section Action
variable {p : ℕ} [Fact p.Prime]
/-- 化简后得到 IsFrame (matrixFinrank z)。 -/ private theorem matrixFinrank_2 (z : WittVectorSubfieldCarrier p) : IsFrame (matrixFinrank z) := by
  refine linearIndependent_unique_iff.2 fun h => ?_
  have := congrFun h false
  simp [matrixFinrank] at this
/-- 化简后得到 IsFrame (matrixAux_177 β z)。 -/ private theorem linearIndependentUniqueIff {σ : Type} [Fintype σ] [DecidableEq σ] (β : σ) (z : WittVectorSubfieldCarrier p) :
    IsFrame (matrixAux_177 β z) := by
  refine linearIndependent_unique_iff.2 fun h => ?_
  have := congrFun h (β, false)
  simp [matrixAux_177] at this
/-- 根据条件分段定义 comapEqVal。 -/ private def comapEqVal {σ : Type} [DecidableEq σ] (β : σ) : Matrix Bool (σ × Bool) ℤ :=
  fun b α => if α = (β, b) then 1 else 0
/-- 分情况证明左端表达式等于 matrixAux_177 β z。 -/ private theorem matrixFinrankCast {σ : Type} [Fintype σ] [DecidableEq σ] (β : σ) (z : WittVectorSubfieldCarrier p) :
    matrixFinrank z * (comapEqVal β).map (Int.cast : ℤ → WittVectorSubfieldCarrier p) = matrixAux_177 β z := by
  refine Matrix.ext fun u ⟨γ, b⟩ => ?_
  by_cases h : γ = β <;> cases b <;> simp [Matrix.mul_apply, matrixFinrank, matrixAux_177, comapEqVal, h]
/-- 化简后得到左端表达式等于 Z (β, b) ω。 -/ private theorem zMod52 {σ : Type} [Fintype σ] [DecidableEq σ] {q : ℕ} (β : σ) (Z : σ × Bool → MSS → ZMod q)
    (b : Bool) (ω : MSS) : ∑ α, ((comapEqVal β b α : ℤ) : ZMod q) * Z α ω = Z (β, b) ω := by
  simp [comapEqVal]
end Action
/-- 逐点验证条件 LamGamCond_5。 -/ theorem lamFull : LamGamCond_5 := by
  intro p _ _ W _ Dg S U lam m hU hI ok full agree ackGt_2 ξ hξ σ _ _ j hj E hE
  obtain ⟨ι, g, sep, hg⟩ := pairwiseGtDisjoint hj hE
  choose Ω X φ hφ e using fun β => S.gam4 hU hI ok (j β) (ι β)
  refine ⟨gam_10 S ok hj hE ι g sep hg Ω X φ hφ e, fun β z => ?_⟩
  obtain ⟨finIdx, hAevalIffEval⟩ := full (j β)
  obtain ⟨c, hc⟩ := ackGt_2 (j β) finIdx (ι β) (Ω β) (X β) (φ β) (hφ β) hAevalIffEval (e β) z
  have hZImpl : LocU fun ω α => ResGeo.lowDigits p (j β + 1) (E α ω) := polyIdGt hE fun _ => hj β
  have pair27 : LocU fun ω b => ResGeo.lowDigits p (j β + 1) (E (β, b) ω) := hZImpl.comp (ResGeo.cardEqSubtype (AddMonoidHom.pi fun b : Bool =>
      Pi.evalAddMonoidHom (fun _ : σ × Bool => ZMod (p ^ (j β + 1))) (β, b)) fun c =>
        ⟨fun α => if α.1 = β then c α.2 else 0, funext fun b => by simp⟩)
  have hnAux : ∀ b ω, submodZMod_20 (isHomE (ι β) (bVec 0 : VecPow p (j β))) (isHomE (ι β) (bVec 1 : VecPow p (j β))) 0 b (g.1.symm ω) =
      ResGeo.lowDigits p (j β + 1) (E (β, b) ω) := fun b ω => by
    have := congrFun (hg β b) ω
    cases b <;> simpa [submodZMod_20, isHomE, ResGeo.finsuppEqCoord] using this
  have hV0 : LocU fun ω b => submodZMod_20 (isHomE (ι β) (bVec 0 : VecPow p (j β))) (isHomE (ι β) (bVec 1 : VecPow p (j β))) 0 b ω := by
    convert pair27.locA g⁻¹ using 1
    funext ω b
    simp [← hnAux, Equiv.Perm.inv_def]
  have rhs : ξ E (matrixAux_177 β z) (Pi.single ((), ⟨j β, hj β⟩) 1) =
      g • finIdx (submodZMod_20 (isHomE (ι β) (bVec 0 : VecPow p (j β))) (isHomE (ι β) (bVec 1 : VecPow p (j β))) 0) (matrixFinrank z)
        (Pi.single ((), Fin.last (j β)) 1) := by
    calc ξ E (matrixAux_177 β z) (Pi.single ((), ⟨j β, hj β⟩) 1)
        = finIdx (fun α ω => ResGeo.lowDigits p (j β + 1) (E α ω)) (matrixAux_177 β z) (Pi.single ((), Fin.last (j β)) 1) :=
          (agree (j β) (hj β) ξ finIdx hξ hAevalIffEval E (matrixAux_177 β z) hE (linearIndependentUniqueIff β z) trivial).symm
      _ = finIdx (fun α ω => ResGeo.lowDigits p (j β + 1) (E α ω)) (matrixFinrank z * (comapEqVal β).map (Int.cast : ℤ → WittVectorSubfieldCarrier p))
          (Pi.single ((), Fin.last (j β)) 1) := by rw [matrixFinrankCast]
      _ = finIdx (fun b ω => ∑ α, ((comapEqVal β b α : ℤ) : ZMod (p ^ (j β + 1))) * ResGeo.lowDigits p (j β + 1) (E α ω))
          (matrixFinrank z) (Pi.single ((), Fin.last (j β)) 1) :=
          (hAevalIffEval.2.pull _ _ _ _ hZImpl (by convert pair27 using 1; funext ω b; exact zMod52 β (fun α ω => ResGeo.lowDigits p (j β + 1) (E α ω)) b ω) (matrixFinrank_2 z)).symm
      _ = finIdx (fun b => moveVar g (submodZMod_20 (isHomE (ι β) (bVec 0 : VecPow p (j β))) (isHomE (ι β) (bVec 1 : VecPow p (j β))) 0 b))
          (matrixFinrank z) (Pi.single ((), Fin.last (j β)) 1) := by
          congr 1
          funext b ω
          exact (zMod52 β (fun α ω => ResGeo.lowDigits p (j β + 1) (E α ω)) b ω).trans (hnAux b ω).symm
      _ = _ := (hAevalIffEval.2.zMod_5 _ _ _ g hV0 (matrixFinrank_2 z)).symm
  refine ⟨c, hc.mono fun D hD x hx => ?_⟩
  have opTgt := (isHomIff (W.rank_act g)).2 (hD x hx)
  rw [isHomEqSgSub (W.rank_act g), unitsE _ _ (W.rank_act g)] at opTgt
  beta_reduce
  rw [rhs]
  exact opTgt
end Arithmetic.AllDegreesForm.ModuleRealization
end
end

section -- P.M54008
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization
open APF APF.Ultralimits RMA APF.PPM Arithmetic.AllDegreesForm
open APF.ResGeo (PFC)
namespace PrimeNeZeroCond_60
variable {p : ℕ} [Fact p.Prime]
/-- 用归纳法证明乘方的等式。 -/ theorem frobeniusEquivEqS (j : ℕ) (s : PFC p) : (frobeniusEquiv (PFC p) p).symm^[j] (s ^ p ^ j) = s := by
  induction j generalizing s with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', pow_succ', pow_mul, ih, ← frobenius_def, frobeniusEquiv_symm_apply_frobenius]
/-- 用归纳法证明左端表达式等于 x.coeff j ^ p ^ k。 -/ theorem wittEqCoeff13 (k j : ℕ) (x : WittVectorSubfieldCarrier p) :
    ((WittVector.frobenius : WittVectorSubfieldCarrier p →+* WittVectorSubfieldCarrier p)^[k] x).coeff j = x.coeff j ^ p ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', WittVector.coeff_frobenius_charP, ih, ← pow_mul, ← pow_succ]
/-- 借助整数运算证明左端表达式等于 x.coeff j ^ p ^ (m - j)。 -/ theorem frobeniusEquivEqCoeff {m D j : ℕ} (hj : j ≤ m) {x z : WittVectorSubfieldCarrier p}
    (hx : (WittVector.frobenius : WittVectorSubfieldCarrier p →+* WittVectorSubfieldCarrier p)^[D + m] x = z) :
    subfieldAux_7 D ((frobeniusEquiv (PFC p) p).symm^[j] (z.coeff j)) = x.coeff j ^ p ^ (m - j) := by
  rw [subfieldAux_7, RingEquiv.symm_apply_eq, iterateFrobeniusEquiv_apply, iterateFrobenius_def, ← hx, wittEqCoeff13, ← pow_mul, ← pow_add,
    show D + m = m - j + D + j by omega, pow_add, pow_mul, frobeniusEquivEqS]
/-- 改写后证明左端表达式等于 (p : WittVectorSubfieldCarrier p) ^ j。 -/
theorem zModEqPow_10 {n j : ℕ} (hj : j < n) : (((p : ZMod (p ^ n)) ^ j).val : WittVectorSubfieldCarrier p) = (p : WittVectorSubfieldCarrier p) ^ j := by
  rw [← Nat.cast_pow, ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (Fact.out : p.Prime).one_lt hj), Nat.cast_pow]
/-- 化简后得到 IsFrame (matrixFinrank y)。 -/ theorem matrixFinrank_2 [NeZero p] (y : WittVectorSubfieldCarrier p) : IsFrame (matrixFinrank y) := by
  refine linearIndependent_unique_iff.2 fun h => ?_
  have h0 := congrFun h false
  simp [matrixFinrank] at h0
variable [NeZero p] {W : ResGeo.ResGG p} {n : ℕ} {ξ : SubmodZModCarrier W n} {V : Bool → MSS → ZMod (p ^ n)} {L : ZMod (p ^ n) → MatMod W.M}
/-- 构造满足维特向量条件的 c。 -/
theorem atTopGtProd (hU : ZModMatrixFinrankCond ξ V L) (a : Unit × Fin n → ℝ≥0) (l : List (ZMod (p ^ n) × PFC p)) (y : WittVectorSubfieldCarrier p) :
    ∃ c : ℝ, ∀ᶠ D in atTop, SuccH (sgSub (l.map fun q => torUnits L D q.1 (subfieldAux_7 D q.2)).prod • ξ V (matrixFinrank y) a)
      (ξ V (matrixFinrank (y + (l.map fun q => WittVector.teichmuller p q.2 * (q.1.val : WittVectorSubfieldCarrier p)).sum)) a) (c / (p : ℝ) ^ D) := by
  induction l generalizing y with
  | nil => exact ⟨0, .of_forall fun D => by simpa using SuccH.reflA _ le_rfl⟩
  | cons q l ih =>
    obtain ⟨c₁, h₁⟩ := ih y
    obtain ⟨c₂, h₂⟩ := hU q.1 q.2 (y + (l.map fun q => WittVector.teichmuller p q.2 * (q.1.val : WittVectorSubfieldCarrier p)).sum) a
    refine ⟨c₁ + c₂, ?_⟩
    filter_upwards [h₁, h₂] with D hPowBd73 hPowBd75
    rw [List.map_cons, List.prod_cons, map_mul, mul_smul, List.map_cons, List.sum_cons, add_div,
      show ∀ u v : WittVectorSubfieldCarrier p, y + (u + v) = y + v + u from fun u v => by ring]
    exact (hPowBd73.smul _).trans hPowBd75
end PrimeNeZeroCond_60
open PrimeNeZeroCond_60 in
/-- 逐点验证条件 PrimeNeZeroCond_60。 -/ theorem subfieldFrobeniusEquiv : PrimeNeZeroCond_60 := by
  intro p _ _ W m ζ ξ V L hT hV hU z y a
  set t : ℕ → PFC p := fun j => (frobeniusEquiv (PFC p) p).symm^[j] (z.coeff j) with ht
  obtain ⟨c, hc⟩ := atTopGtProd hU a (List.ofFn fun j : Fin (m + 1) => ((p : ZMod (p ^ (m + 1))) ^ (j : ℕ), t j)) y
  have sum_eq : ((List.ofFn fun j : Fin (m + 1) => ((p : ZMod (p ^ (m + 1))) ^ (j : ℕ), t j)).map
      fun q => WittVector.teichmuller p q.2 * (q.1.val : WittVectorSubfieldCarrier p)).sum =
      ∑ i ≤ m, WittVector.teichmuller p (t i) * (p : WittVectorSubfieldCarrier p) ^ i := by
    rw [List.map_ofFn, List.sum_ofFn]
    simp only [Function.comp_def]
    rw [Finset.sum_congr rfl fun (j : Fin (m + 1)) _ => by rw [zModEqPow_10 j.2],
      Fin.sum_univ_eq_sum_range (fun i => WittVector.teichmuller p (t i) * (p : WittVectorSubfieldCarrier p) ^ i)]
    exact Finset.sum_congr (by ext i; simp) fun _ _ => rfl
  have sumEqMatrix_2 : ξ V (matrixFinrank (y + z)) a = ξ V (matrixFinrank (y + ∑ i ≤ m, WittVector.teichmuller p (t i) * (p : WittVectorSubfieldCarrier p) ^ i)) a := by
    refine hT.congr V _ _ a hV (matrixFinrank_2 _) fun _ b => ?_
    cases b
    · simp [matrixFinrank]
    · simpa [matrixFinrank, ht] using WittVector.dvd_sub_sum_teichmuller_iterateFrobeniusEquiv_coeff z m
  refine ⟨c, hc.mono fun D hD x hx => ?_⟩
  rw [sumEqMatrix_2, ← sum_eq]
  convert hD using 3
  rw [ofFnUnits, List.map_ofFn]
  congr 2
  funext j
  simp only [Function.comp_apply, ht, frobeniusEquivEqCoeff (Nat.lt_succ_iff.1 j.2) hx, Nat.add_sub_cancel]
end Arithmetic.AllDegreesForm.ModuleRealization
end
end

section -- P.M81403
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization
open APF APF.Ultralimits RMA APF.PPM Arithmetic.AllDegreesForm
open APF.ResGeo (PFC ResGG)
namespace PrimeNeZeroCond_64
/-- 逐步推得AtTopCond_2的等式。 -/ theorem hcFilterUpwardsGt {p : ℕ} {L : Type} [CRL L] {e f : ℕ → sg17 L} {x : ℕ → L2F L} {y z : L2F L}
    (h : AtTopCond_2 p (fun D => e D • x D) y) (h' : AtTopCond_2 p (fun D => f D • y) z) : AtTopCond_2 p (fun D => f D • e D • x D) z := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨c', hc'⟩ := h'
  refine ⟨c + c', ?_⟩
  filter_upwards [hc, hc'] with D hD hD'
  exact add_div c c' _ ▸ (hD.smul (f D)).trans hD'
variable {p : ℕ} [Fact p.Prime]
/-- 改写后证明 WittVector.teichmuller p (-1 : PFC p) = -1。 -/ theorem wittVec42 (hp : p ≠ 2) : WittVector.teichmuller p (-1 : PFC p) = -1 := by
  have sq : WittVector.teichmuller p (-1 : PFC p) * WittVector.teichmuller p (-1 : PFC p) = 1 := by
    rw [← map_mul, neg_one_mul, neg_neg, map_one]
  refine (mul_self_eq_one_iff.1 sq).resolve_left fun h => ?_
  have h0 := congrArg (fun x : WittVectorSubfieldCarrier p => x.coeff 0) h
  simp only [WittVector.teichmuller_coeff_zero, WittVector.one_coeff_zero] at h0
  have two : ((2 : ℕ) : PFC p) = 0 := by push_cast; linear_combination -h0
  have dvd : p ∣ 2 := (CharP.cast_eq_zero_iff (PFC p) p 2).1 two
  exact hp ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).1 dvd)
/-- 利用外延性证明 adjoinRoot D (-1 : (PFC p)ˣ) = -1。 -/ theorem adjoinRootEq_3 (D : ℕ) : adjoinRoot D (-1 : (PFC p)ˣ) = -1 :=
  Units.ext (by simp [adjoinRoot])
variable {W : ResGG p} {n : ℕ}
/-- 利用外延性证明积的等式。 -/ theorem torEqTor (L : ZMod (p ^ n) → MatMod W.M) (D : ℕ) (w : ZMod (p ^ n)) (u : (PFC p)ˣ) :
    sgSub (torUnits L D w (subfieldAux_7 D (u : PFC p))) = sgSub ((L 0).tor p D (adjoinRoot D u⁻¹)) * sgSub ((L (w * 2⁻¹)).tor p D (adjoinRoot D (-1))) *
        sgSub ((L 0).tor p D (adjoinRoot D (-1))) * sgSub ((L 0).tor p D (adjoinRoot D u)) := by
  have h : subfieldAux_7 D (u : PFC p) ≠ 0 := (adjoinRoot D u).ne_zero
  have hu : Units.mk0 (subfieldAux_7 D (u : PFC p)) h = adjoinRoot D u := Units.ext rfl
  have hi : adjoinRoot D u⁻¹ = (adjoinRoot D u)⁻¹ := map_inv (Units.map _) u
  unfold torUnits
  simp only [h, ↓reduceDIte]
  rw [hu, torZMod, hi, adjoinRootEq_3]
  simp only [map_mul, map_inv, mul_assoc]
end PrimeNeZeroCond_64
open PrimeNeZeroCond_64 in
/-- 分情况证明条件 PrimeNeZeroCond_64。 -/ theorem hruleOfForall : PrimeNeZeroCond_64 := by
  intro p _ _ W n ζ ξ V L hp hrule hU hT w t y a
  -- 按条件 ht 是否成立分支。
  by_cases ht : t = 0
  · subst ht
    refine ⟨0, .of_forall fun D => ?_⟩
    have root : subfieldAux_7 D (0 : PFC p) = 0 := map_zero _
    beta_reduce
    simp only [root, torEqOne, map_one, one_smul, zero_div, WittVector.teichmuller_zero, zero_mul, add_zero]
    exact SuccH.reflA _ le_rfl
  · set u := Units.mk0 t ht
    have step := hcFilterUpwardsGt (hcFilterUpwardsGt (hcFilterUpwardsGt (hT 0 u y a) (hT 0 (-1) _ a))
      (hT (w * 2⁻¹) (-1) _ a)) (hT 0 u⁻¹ _ a)
    convert step using 1
    · funext D
      rw [show t = (u : PFC p) from rfl, torEqTor, mul_smul, mul_smul, mul_smul]
    · have hframe : IsFrame (matrixFinrank (y + WittVector.teichmuller p t * (w.val : WittVectorSubfieldCarrier p))) := by
        refine linearIndependent_unique_iff.2 fun h => ?_
        have h1 := congrFun h false
        simp [matrixFinrank] at h1
      refine hrule.congr V _ _ a hU hframe fun _ l => ?_
      cases l
      · simp [matrixFinrank]
      · simp only [matrixFinrank, Matrix.of_apply, ite_true, ZMod.val_zero, Nat.cast_zero, sub_zero, zero_add, inv_inv,
          Units.val_inv_eq_inv_val, Units.val_neg, Units.val_one, inv_neg, inv_one, wittVec42 hp]
        rw [show (u : PFC p) = t from rfl]
        have hTT : WittVector.teichmuller p t * WittVector.teichmuller p t⁻¹ = 1 := by
          rw [← map_mul, mul_inv_cancel₀ ht, map_one]
        have hw : (p : WittVectorSubfieldCarrier p) ^ n ∣ (w.val : WittVectorSubfieldCarrier p) - 2 * ((w * 2⁻¹).val : WittVectorSubfieldCarrier p) := by
          have hcop : Nat.Coprime 2 (p ^ n) := ((Nat.coprime_primes Nat.prime_two Fact.out).2 (Ne.symm hp)).pow_right n
          have h2 : (2 : ZMod (p ^ n)) * 2⁻¹ = 1 := by exact_mod_cast ZMod.coe_mul_inv_eq_one 2 hcop
          have hz : (((w.val : ℤ) - 2 * ((w * 2⁻¹).val : ℤ) : ℤ) : ZMod (p ^ n)) = 0 := by
            push_cast
            simp only [ZMod.natCast_val, ZMod.cast_id', id]
            rw [mul_left_comm, h2, mul_one, sub_self]
          have hd := map_dvd (Int.castRingHom (WittVectorSubfieldCarrier p)) ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 hz)
          rw [Int.coe_castRingHom] at hd
          push_cast at hd
          exact hd
        convert hw.mul_left (WittVector.teichmuller p t) using 1
        linear_combination (-y) * hTT
end Arithmetic.AllDegreesForm.ModuleRealization
end
end

section -- P.M07228
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization
open APF APF.Ultralimits RMA APF.PPM Arithmetic.AllDegreesForm
open APF.ResGeo (PFC VecPow stabPow bVec ResGG DigMod Core)
/-- 借助整数运算证明PrimeNeZeroCond_3的等式。 -/ theorem lamGt_19 (faceAux : PrimeNeZeroCond_66) (zMod_57 : PrimeNeZeroCond_64)
    (product : PrimeNeZeroCond_60) (levels : LamSubfieldCond_2) (base : LamSubfieldCond_3) : PrimeNeZeroCond_3 fun S U lam _ => GamLamCond S U lam := by
  intro p _ _ W _ Dg S U lam _ hU hI ok o ξ ι Ω X φ hφ hξ e z
  have odd : p ≠ 2 := by have := S.seven_le; omega
  obtain ⟨valE2, subMemL⟩ := levels p W Dg S U lam o hU hI ok ξ ι Ω X φ hφ hξ e
  have T := faceAux p W (o + 1) _ ξ _ (isHomE ι (bVec 0 : VecPow p o)) (isHomE ι (bVec 1 : VecPow p o)) (fun y => (X.finsuppEqAdd y).map hφ)
    hξ.2 hξ.1.1 valE2 subMemL
  have subfieldAux_2 := zMod_57 p W (o + 1) _ ξ _ _ odd hξ.1.1 valE2 T
  obtain ⟨c, hc⟩ := product p W o _ ξ _ _ hξ.1.1 valE2 subfieldAux_2 z 0 (Pi.single ((), Fin.last o) 1)
  refine ⟨c, hc.mono fun M hM x hx => ?_⟩
  rw [base p W Dg S U lam o hU hI ok ξ ι Ω X φ hφ hξ e]
  simpa using hM x hx
/-- 由 p 推出 LamGamCond_2。 -/ theorem lamFull_3 (faceAux : PrimeNeZeroCond_66) (zMod_57 : PrimeNeZeroCond_64)
    (product : PrimeNeZeroCond_60) (levels : LamSubfieldCond_2) (base : LamSubfieldCond_3) (ackGt_2 : LamGamCond_5) : LamGamCond_2 := by
  intro p _ _ W _ Dg S U lam m hU hI ok full agree ξ hξ
  exact ackGt_2 p W Dg S U lam m hU hI ok full agree
    (lamGt_19 faceAux zMod_57 product levels base p W Dg S U lam m hU hI ok) ξ hξ
end Arithmetic.AllDegreesForm.ModuleRealization
end
end
