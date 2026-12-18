import Conjectures.Goldbach.AlreadSlopeTwo.WittLinearExtensions
import Conjectures.Goldbach.AlreadSlopeTwo.ImageEstimates2
import Conjectures.Goldbach.AlreadSlopeTwo.ImageDefectEstimates
import Conjectures.Goldbach.AlreadSlopeTwo.GeneralPosition2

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

/-! 在维特坐标的幺幂变换下比较纤维内的距离、内积与相对指数。 把直线上的剩余类模型延拓到维特向量上，检验矩阵作用和坐标的相容性。 逐层提升数域上的相依关系，以坐标和系数的大小控制高度转移的误差。 -/

section -- P.M59134
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization.SaturatedFil
open APF APF.Ultralimits RMA Arithmetic.AllDegreesForm
namespace PrimeNeZeroCond_22
variable {p : ℕ} [Fact p.Prime]
/-- 逐点验证 IsFrame (matrixAux_83 top bot s M)。 -/ theorem matrixTop {A σ B : Type} [Fintype σ] [DecidableEq σ] [Fintype B] {top bot : B → σ}
    (hinj : Function.Injective (Sum.elim top bot)) (s : WittVectorSubfieldCarrier p) {M : Matrix σ A (WittVectorSubfieldCarrier p)} (hM : IsFrame M) :
    IsFrame (matrixAux_83 top bot s M) := by
  have hsep : ∀ β β', bot β' ≠ top β := fun β β' h => Sum.inl_ne_inr (hinj h.symm)
  unfold IsFrame at hM ⊢
  rw [Fintype.linearIndependent_iff] at hM ⊢
  intro g hg
  set s₀ := s.coeff 0
  set g' : σ → ResGeo.PFC p := fun γ => g γ + ∑ β, if bot β = γ then g (top β) * s₀ else 0 with hg'
  have key : ∑ γ, g' γ • (fun l => (M γ l).coeff 0) = 0 := by
    rw [← hg]
    funext l
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, matrixAux_83, hg']
    simp only [← WittVector.constantCoeff_apply, map_add, map_sum, apply_ite WittVector.constantCoeff, map_mul, map_zero]
    simp only [WittVector.constantCoeff_apply, add_mul, mul_add, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum, mul_ite, ite_mul, mul_zero, zero_mul]
    congr 1
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    refine Finset.sum_congr rfl fun β _ => ?_
    simp only [s₀]
    ring
  have h0 := hM g' key
  have htop : ∀ β, g (top β) = 0 := fun β => by
    have := h0 (top β)
    simpa [hg', hsep β] using this
  intro γ
  have := h0 γ
  simpa [hg', htop] using this
/-- 根据条件分段定义 matrixAux_539。 -/
def matrixAux_539 {A σ B : Type} [DecidableEq σ] (top bot : B → σ) (t : WittVectorSubfieldCarrier p) (w : Matrix σ A (WittVectorSubfieldCarrier p))
    (S : Finset B) : Matrix σ A (WittVectorSubfieldCarrier p) := fun α l => w α l + ∑ β ∈ S, if top β = α then t * w (bot β) l else 0
/-- 求出 matrixAux_539 top bot t w S 的等价表达式。 -/
theorem matrixEq_530 {A σ B : Type} [DecidableEq σ] (top bot : B → σ) (t : WittVectorSubfieldCarrier p) (w : Matrix σ A (WittVectorSubfieldCarrier p))
    (S : Finset B) : matrixAux_539 top bot t w S = matrixAux_83 (fun β : S => top β) (fun β : S => bot β) t w := by
  ext α l
  simp only [matrixAux_539, matrixAux_83]
  rw [Finset.sum_coe_sort S (fun β => if top β = α then t * w (bot β) l else 0)]
/-- 逐点验证 IsFrame (matrixAux_539 top bot t w S)。 -/ theorem matrixTop_2 {A σ B : Type} [Fintype σ] [DecidableEq σ] {top bot : B → σ}
    (hinj : Function.Injective (Sum.elim top bot)) (t : WittVectorSubfieldCarrier p) {w : Matrix σ A (WittVectorSubfieldCarrier p)} (hw : IsFrame w)
    (S : Finset B) : IsFrame (matrixAux_539 top bot t w S) := by
  rw [matrixEq_530]
  refine matrixTop ?_ t hw
  have h : (Sum.elim (fun β : S => top β) fun β : S => bot β) = Sum.elim top bot ∘ Sum.map Subtype.val Subtype.val := by
    funext x
    rcases x with x | x <;> rfl
  rw [h]
  exact hinj.comp (Function.Injective.sumMap Subtype.val_injective Subtype.val_injective)
/-- 求出 matrixAux_539 top bot t w (insert β S) 的等价表达式。 -/ theorem matrixEq_618 {A σ B : Type} [DecidableEq σ] [DecidableEq B] {top bot : B → σ}
    (hinj : Function.Injective (Sum.elim top bot)) (t : WittVectorSubfieldCarrier p) (w : Matrix σ A (WittVectorSubfieldCarrier p)) {S : Finset B} {β : B}
    (hβ : β ∉ S) : matrixAux_539 top bot t w (insert β S) = (matrixAux_539 top bot t w S).updateRow (top β)
        (matrixAux_539 top bot t w S (top β) + ((p : WittVectorSubfieldCarrier p) ^ 0 * t) • matrixAux_539 top bot t w S (bot β)) := by
  have hsep : ∀ β', top β' ≠ bot β := fun β' h => Sum.inl_ne_inr (hinj h)
  funext α l
  simp only [matrixAux_539, Matrix.updateRow_apply, Finset.sum_insert hβ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, pow_zero, one_mul]
  by_cases hα : α = top β
  · subst hα
    simp only [↓reduceIte, hsep, Finset.sum_const_zero, add_zero]
    ring
  · simp only [hα, (Ne.symm hα : top β ≠ α), ↓reduceIte, zero_add]
/-- 用归纳法证明 ξ Z (matrixAux_83 top bot t w) b = ξ Z w b。 -/ theorem matrixEq_535 [NeZero p] {W : ResGeo.ResGG p} {n : ℕ} {ξ : SubmodZModCarrier W n}
    {κ : ℝ} {ζ : BotCases W n} (hR : BaseSubmodZModBotData ζ ξ κ) {A σ B : Type} [Fintype A] [DecidableEq A] [Fintype σ]
    [DecidableEq σ] [Fintype B] (Z : A → MSS → ZMod (p ^ n)) (w : Matrix σ A (WittVectorSubfieldCarrier p)) (top bot : B → σ) (t : WittVectorSubfieldCarrier p)
    (b : σ × Fin n → ℝ≥0) (hZImpl : LocU (fun ω α => Z α ω)) (hw : IsFrame w)
    (hinj : Function.Injective (Sum.elim top bot)) (hb : ∀ β j, b (top β, j) = b (bot β, j)) : ξ Z (matrixAux_83 top bot t w) b = ξ Z w b := by
  classical
  have key : ∀ S : Finset B, ξ Z (matrixAux_539 top bot t w S) b = ξ Z w b := by
    intro S
    induction S using Finset.induction_on with
    | empty => congr 1; ext α l; simp [matrixAux_539]
    | insert β S hβ ih =>
      have hNeA : top β ≠ bot β := fun h => Sum.inl_ne_inr (hinj h)
      rw [matrixEq_618 hinj t w hβ, hR.mvPDvdEval Z _ b (top β) (bot β) 0 t hNeA hZImpl (matrixTop_2 hinj t hw S)
        (fun m => by simp only [add_zero, hb]; exact le_rfl), ih]
  have hu : matrixAux_83 top bot t w = matrixAux_539 top bot t w Finset.univ := by
    ext α l
    simp only [matrixAux_83, matrixAux_539]
  rw [hu]
  exact key _
end PrimeNeZeroCond_22
/-- 改写后证明条件 PrimeNeZeroCond_22。 -/ theorem topBot_13 : PrimeNeZeroCond_22 := by
  intro p _ _ W n ξ κ ζ hR A σ B _ _ _ _ _ Z w top bot k N s a b hZImpl hw hinj hb
  have hsh : ∀ t, ξ Z (matrixAux_83 top bot t w) b = ξ Z w b := fun t =>
    PrimeNeZeroCond_22.matrixEq_535 hR Z w top bot t b hZImpl hw hinj hb
  have hm : topBot_3 κ top bot b = 0 := by
    unfold topBot_3
    refine Finset.sum_eq_zero fun β _ => ?_
    simp only [hb, sub_self]
  refine ⟨ResGeo.CosDist.sMonEndBd _, ?_, ?_, ?_⟩
  · rw [BinFm.monEnd.zId3, hsh]
  · exact Eventually.of_forall fun t => by rw [BinFm.monEnd.zId3, hsh]
  · simp only [hsh, hm, BinFm.monEnd.mat50, BinFm.monEnd.rHEqSupp, BinFm.monEnd.matEqZero9, ENNReal.toReal_zero, sub_zero, le_refl]
end Arithmetic.AllDegreesForm.ModuleRealization.SaturatedFil
end
end

section -- P.M88169
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization.SaturatedFil
open APF APF.Ultralimits RMA Arithmetic.AllDegreesForm
namespace PrimeNeZeroCond_54
variable {p : ℕ} [Fact p.Prime] [NeZero p]
/-- 求出 topBot_3 κ top bot (a + b) 的等价表达式。 -/ theorem topEq_47 {n : ℕ} (κ : ℝ) {σ B : Type} [Fintype B] (top bot : B → σ) (a b : σ × Fin n → ℝ≥0) :
    topBot_3 κ top bot (a + b) = topBot_3 κ top bot a + topBot_3 κ top bot b := by
  unfold topBot_3
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun β _ => ?_
  simp only [Ultralimits.eNNRealLeMetric, Pi.add_apply, NNReal.coe_add, add_mul, Finset.sum_add_distrib]
  ring
/-- 求出 cPair (ξ Z w a) (ξ Z w (b₁ + b₂)) 的等价表达式。 -/ theorem mat173 {W : ResGeo.ResGG p} {n : ℕ} {ξ : SubmodZModCarrier W n} {κ : ℝ} {ζ : BotCases W n}
    (hR : BaseSubmodZModBotData ζ ξ κ) {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ]
    {Z : A → MSS → ZMod (p ^ n)} {w : Matrix σ A (WittVectorSubfieldCarrier p)} (hZImpl : LocU (fun ω α => Z α ω)) (hw : IsFrame w)
    (a b₁ b₂ : σ × Fin n → ℝ≥0) : cPair (ξ Z w a) (ξ Z w (b₁ + b₂)) = cPair (ξ Z w a) (ξ Z w b₁) + cPair (ξ Z w a) (ξ Z w b₂) := by
  rw [hR.gram Z w a _ hZImpl hw, hR.gram Z w a _ hZImpl hw, hR.gram Z w a _ hZImpl hw, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [Pi.add_apply, NNReal.coe_add]
  ring
/-- 求出 cPair c₁ c₂ 的等价表达式。 -/ theorem lowE {W : ResGeo.ResGG p} {n : ℕ} {ξ : SubmodZModCarrier W n} {κ : ℝ} {ζ : BotCases W n}
    (hR : BaseSubmodZModBotData ζ ξ κ) {A σ B : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] [Fintype B]
    {Z : A → MSS → ZMod (p ^ n)} {w : Matrix σ A (WittVectorSubfieldCarrier p)} {top bot : B → σ} {k : ℕ} {N : Fin k → ℤ} {s : WittVectorSubfieldCarrier p}
    {a b₁ b₂ : σ × Fin n → ℝ≥0} {c₁ c₂ : BinFm.monEnd (BinFm.Frobenius.ofPerfectRing (ResGeo.PFC p) p) W.M}
    (hZImpl : LocU (fun ω α => Z α ω)) (hw : IsFrame w) (hinj : Function.Injective (Sum.elim top bot))
    (h₁ : SubmodZModMatrixBotData ξ κ Z w top bot N s a b₁ c₁) (h₂ : SubmodZModMatrixBotData ξ κ Z w top bot N s a b₂ c₂) :
    cPair c₁ c₂ = ∑ x, ∑ y, (b₁ x : ℝ) * Ultralimits.cardEqT σ n κ x y * b₂ y := by
  have hlim := (BinFm.monEnd.tendstoGtMat c₁ c₂).comp
    (OnePoint.coe_injective (X := ResGeo.PFC p)).tendsto_cofinite
  refine tendsto_nhds_unique hlim (tendsto_const_nhds.congr' ?_)
  filter_upwards [h₁.specIdentity, h₂.specIdentity] with t e₁ e₂
  simp only [Function.comp_apply, e₁, e₂]
  exact (hR.gram _ _ _ _ hZImpl (PrimeNeZeroCond_22.matrixTop hinj _ hw)).symm
end PrimeNeZeroCond_54
/-- 用线性估计证明条件 PrimeNeZeroCond_54。 -/ theorem topBot_14 : PrimeNeZeroCond_54 := by
  intro p _ _ W n ξ κ ζ hR A σ B _ _ _ _ _ Z w top bot k N s a b₁ b₂ c₁ c₂ hZImpl hw hinj hN h₁ h₂
  have hfr : ∀ x, IsFrame (matrixAux_83 top bot x w) := fun x => PrimeNeZeroCond_22.matrixTop hinj x hw
  have hip := PrimeNeZeroCond_54.lowE hR hZImpl hw hinj h₁ h₂
  have prodMulDistribHprod : ∀ t x, c₁.rHBd t = ξ Z (matrixAux_83 top bot x w) b₁ → c₂.rHBd t = ξ Z (matrixAux_83 top bot x w) b₂ →
      (APF.RMA.box c₁ c₂).rHBd t = ξ Z (matrixAux_83 top bot x w) (b₁ + b₂) := by
    intro t x e₁ e₂
    rw [BinFm.monEnd.antisymmBdEq2 c₁ c₂ t (le_of_eq (by rw [e₁, e₂, hip, hR.gram _ _ _ _ hZImpl (hfr x)])), e₁, e₂, hR.add _ _ _ _ hZImpl (hfr x)]
  refine ⟨h₁.fin.box h₂.fin, prodMulDistribHprod _ _ h₁.fib h₂.fib, ?_, ?_⟩
  · filter_upwards [h₁.specIdentity, h₂.specIdentity] with t e₁ e₂ using prodMulDistribHprod _ _ e₁ e₂
  · have hptAux : Function.Injective fun v => oneCl (N v : ZMod p) := fun u v h =>
      hN (RingHom.injective _ (OnePoint.coe_injective h))
    have hD : ∀ c : BinFm.monEnd (BinFm.Frobenius.ofPerfectRing (ResGeo.PFC p) p) W.M, BinFm.monEnd.TotalTop (Finset.univ.map ⟨_, hptAux⟩)
          (Function.extend (fun v => oneCl (N v : ZMod p))
            (fun v => ξ Z (matrixAux_83 top bot (N v : WittVectorSubfieldCarrier p) w) a) fun _ => 0) c =
        ∑ v, c.intSubr (oneCl (N v : ZMod p)) (ξ Z (matrixAux_83 top bot (N v : WittVectorSubfieldCarrier p) w) a) - c.rHEqSupp := by
      intro c
      rw [BinFm.monEnd.TotalTop, Finset.sum_map]
      refine congrArg (· - c.rHEqSupp) (Finset.sum_congr rfl fun v _ => ?_)
      exact congrArg (fun y => BinFm.monEnd.intSubr _ y c) (hptAux.extend_apply _ (fun _ => 0) v)
    have hsup := BinFm.monEnd.addBd18 (Finset.univ.map ⟨_, hptAux⟩)
      (Function.extend (fun v => oneCl (N v : ZMod p))
        (fun v => ξ Z (matrixAux_83 top bot (N v : WittVectorSubfieldCarrier p) w) a) fun _ => 0) h₁.fin h₂.fin
    rw [hD, hD, hD] at hsup
    have e₁ := h₁.deg
    have e₂ := h₂.deg
    rw [PrimeNeZeroCond_54.topEq_47, Finset.sum_congr rfl fun v _ => PrimeNeZeroCond_54.mat173 hR hZImpl (hfr _) a b₁ b₂, Finset.sum_add_distrib]
    linarith
end Arithmetic.AllDegreesForm.ModuleRealization.SaturatedFil
end
end

section -- P.M14212
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization
open APF APF.Ultralimits RMA APF.PPM Arithmetic.AllDegreesForm
open APF.ResGeo (PFC VecPow stabPow bVec ResGG DigMod Core)
namespace PrimeNeZeroCond_66
variable {p : ℕ} [Fact p.Prime] [NeZero p] {n : ℕ}
/-- 根据条件分段定义 matrixAux_259。 -/ def matrixAux_259 (r : ℤ) : Matrix Bool Bool ℤ :=
  Matrix.of fun α β => if α then (if β then 1 else 0) else (if β then r else 1)
omit [Fact p.Prime] in
/-- 逐点验证模整数环的等式。 -/ theorem submodZModEqMatrix_2 (Z X : MSS → ZMod (p ^ n)) (z : ZMod (p ^ n)) :
    submodZMod_20 Z X z = fun α ω => ∑ β, ((matrixAux_259 (z.val : ℤ) α β : ℤ) : ZMod (p ^ n)) * submodZMod_20 Z X 0 β ω := by
  funext α ω
  cases α <;> simp [submodZMod_20, matrixAux_259]
  ring
omit [Fact p.Prime] in
/-- 改写后证明 LocU fun ω b => submodZMod_20 Z X z b ω。 -/
theorem submodZModGt_6 {Z X : MSS → ZMod (p ^ n)} (h : LocU fun ω b => submodZMod_20 Z X 0 b ω) (z : ZMod (p ^ n)) : LocU fun ω b => submodZMod_20 Z X z b ω :=
  h.surjRightInverse fun ω ω' => by
    simp only [funext_iff, Bool.forall_bool, submodZMod_20, zero_mul, add_zero, Bool.false_eq_true, ite_false, ite_true]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨by rw [h1, h2], h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by rw [h2] at h1; exact add_right_cancel h1, h2⟩
omit [NeZero p] in
/-- 化简后得到 IsFrame w。 -/ theorem coeffBasisFun {w : Matrix Unit Bool (WittVectorSubfieldCarrier p)} (h : (w () false).coeff 0 ≠ 0) : IsFrame w := by
  refine linearIndependent_unique_iff.2 fun h0 => h ?_
  simpa using congrFun h0 false
omit [NeZero p] in
/-- 化简后得到 IsFrame (matrixFinrank y)。 -/ theorem matrixFinrank_2 (y : WittVectorSubfieldCarrier p) : IsFrame (matrixFinrank y) :=
  coeffBasisFun (by simp [matrixFinrank])
omit [NeZero p] in
/-- 利用外延性证明维特向量的等式。 -/ theorem matrixFinrankEq_3 (r : ℤ) (s : WittVectorSubfieldCarrier p) :
    matrixFinrank s * (matrixAux_259 r).map (Int.cast : ℤ → WittVectorSubfieldCarrier p) = matrixFinrank ((r : WittVectorSubfieldCarrier p) + s) := by
  refine Matrix.ext fun α β => ?_
  cases β <;> simp [Matrix.mul_apply, matrixFinrank, matrixAux_259]
  ring
end PrimeNeZeroCond_66
open PrimeNeZeroCond_66 in
/-- 利用外延性证明条件 PrimeNeZeroCond_66。 -/ theorem pullSubmodZMod : PrimeNeZeroCond_66 := by
  intro p _ _ W n ζ ξ κ Z X L hF _ hU hL z t y a
  have mvPolyEval_44 := submodZModGt_6 hU z
  have pull : ∀ s, ξ (submodZMod_20 Z X z) (matrixFinrank s) a = ξ (submodZMod_20 Z X 0) (matrixFinrank ((z.val : WittVectorSubfieldCarrier p) + s)) a := by
    intro s
    have e := hF.pull (submodZMod_20 Z X 0) (matrixAux_259 (z.val : ℤ)) (matrixFinrank s) a hU
      (by rw [submodZModEqMatrix_2 Z X z] at mvPolyEval_44; exact mvPolyEval_44) (matrixFinrank_2 s)
    rw [← submodZModEqMatrix_2, matrixFinrankEq_3] at e
    simpa using e
  have hframe : IsFrame (matrixAux_90 false t (matrixFinrank (y - (z.val : WittVectorSubfieldCarrier p)))) :=
    coeffBasisFun (by simp [matrixAux_90, matrixFinrank])
  have e1 : ξ (submodZMod_20 Z X 0) (matrixFinrank y) a = ξ (submodZMod_20 Z X z) (matrixFinrank (y - (z.val : WittVectorSubfieldCarrier p))) a := by
    rw [pull, add_sub_cancel]
  have e2 : ξ (submodZMod_20 Z X 0) (matrixFinrank ((z.val : WittVectorSubfieldCarrier p) + WittVector.teichmuller p ((t⁻¹ : (PFC p)ˣ) : PFC p) *
      (y - (z.val : WittVectorSubfieldCarrier p)))) a = ξ (submodZMod_20 Z X z) (matrixAux_90 false t (matrixFinrank (y - (z.val : WittVectorSubfieldCarrier p)))) a := by
    rw [← pull, ← hF.unit (submodZMod_20 Z X z) _ a (fun _ => WittVector.teichmuller p ((t⁻¹ : (PFC p)ˣ) : PFC p)) mvPolyEval_44 hframe
      fun _ => (Units.isUnit _).map (WittVector.teichmuller p)]
    congr 1
    ext α β
    cases β
    · simp [matrixAux_90, matrixFinrank, ← mul_assoc, ← map_mul]
    · simp [matrixAux_90, matrixFinrank]
  have h := (hL z).2 _ a t (matrixFinrank_2 (y - (z.val : WittVectorSubfieldCarrier p)))
  beta_reduce at h ⊢
  rw [← e1, ← e2] at h
  exact h
end Arithmetic.AllDegreesForm.ModuleRealization
end
end

section -- P.M36140
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization
open APF APF.Ultralimits RMA APF.PPM Arithmetic.AllDegreesForm
open APF.ResGeo (PFC VecPow stabPow bVec ResGG DigMod Core)
/-- 逐点验证LocU的等式。 -/ private theorem submodZModGt_12 {p o : ℕ} [Fact p.Prime] (ι : ℕ ↪ ℕ) :
    LocU (fun ω b => submodZMod_20 (isHomE ι (bVec 0 : VecPow p o)) (isHomE ι (bVec 1 : VecPow p o)) 0 b ω) := by
  have h := ResGeo.LocU.comp (matModGt (ι := ι) (1 : stabPow p o) 2)
    (ResGeo.uniqueSymmApply (Equiv.arrowCongr finTwoEquiv (Equiv.refl (ZMod (p ^ (o + 1))))))
  convert h using 1
  funext ω b
  cases b <;> simp [submodZMod_20, Equiv.arrowCongr, ResGeo.column] <;> rfl
/-- 逐点验证条件 LamSubfieldCond_3。 -/ theorem lamGam : LamSubfieldCond_3 := by
  intro p _ _ W _ D S U lam o hU hI ok ξ ι Ω X φ hφ hξ hX
  have hupAux : ((X.finsuppEqAdd 0).map hφ).up = S.G (gam U) (o + 1) (o + 1) (isHomE ι (bVec 0 : VecPow p o)) := by
    show isHomA hφ (X.finsuppEqAdd 0).up = _
    rw [X.algEqRk, zero_smul, add_zero]
    refine (hX _ (.inl (smSingleton _ _))).trans ?_
    rw [S.lamEqVec (smSingleton _ _), S.wittEqAdd ok.pf smSF7 le_rfl]
  rw [hupAux]
  have hE : LocU fun ω (_ : Unit) => isHomE ι (bVec 0 : VecPow p o) ω :=
    ResGeo.LocU.comp (lowDepends smSF7) (ResGeo.uniqueSymmApply (Equiv.funUnique Unit _).symm)
  have hvar : (fun (α : Unit) ω => ∑ β, (((Matrix.of fun (_ : Unit) (b : Bool) => if b then (0 : ℤ) else 1) α β :
      ℤ) : ZMod (p ^ (o + 1))) * submodZMod_20 (isHomE ι (bVec 0 : VecPow p o)) (isHomE ι (bVec 1 : VecPow p o)) 0 β ω) =
      fun _ => isHomE ι (bVec 0 : VecPow p o) := by
    funext α ω
    simp [submodZMod_20]
  have hframe : IsFrame (1 : Matrix Unit Unit (WittVectorSubfieldCarrier p)) := by
    refine linearIndependent_unique_iff.2 fun h => ?_
    simpa using congrFun h ()
  have hpullImpl := hξ.2.pull (A := Unit) (σ := Unit)
    (submodZMod_20 (isHomE ι (bVec 0 : VecPow p o)) (isHomE ι (bVec 1 : VecPow p o)) 0)
    (Matrix.of fun _ b => if b then 0 else 1) 1 (Pi.single ((), Fin.last o) 1) (submodZModGt_12 ι)
    (by rw [funext fun ω => funext fun α => congrFun (congrFun hvar α) ω]; exact hE) hframe
  have mulLeAdd : (1 : Matrix Unit Unit (WittVectorSubfieldCarrier p)) * (Matrix.of fun (_ : Unit) (b : Bool) => if b then (0 : ℤ) else 1).map
      (Int.cast : ℤ → WittVectorSubfieldCarrier p) = matrixFinrank 0 := by
    ext _ b
    cases b <;> simp [matrixFinrank]
  have hbase : ξ (fun _ : Unit => isHomE ι (bVec 0 : VecPow p o)) (1 : Matrix Unit Unit (WittVectorSubfieldCarrier p)) (Pi.single ((), Fin.last o) 1) =
      S.G (gam U) (o + 1) (o + 1) (isHomE ι (bVec 0 : VecPow p o)) := by
    refine (hξ.2.base _ _ hE).trans ?_
    rw [S.finsupp3 ok.pf hE, Fin.val_last]
  refine hbase.symm.trans ((congrArg (fun Z : Unit → MSS → ZMod (p ^ (o + 1)) =>
    ξ Z (1 : Matrix Unit Unit (WittVectorSubfieldCarrier p)) (Pi.single ((), Fin.last o) 1)) hvar.symm).trans (hpullImpl.trans ?_))
  exact congrArg (fun w : Matrix Unit Bool (WittVectorSubfieldCarrier p) =>
    ξ (submodZMod_20 (isHomE ι (bVec 0 : VecPow p o)) (isHomE ι (bVec 1 : VecPow p o)) 0) w (Pi.single ((), Fin.last o) 1)) mulLeAdd
end Arithmetic.AllDegreesForm.ModuleRealization
end
end

section -- P.M26610
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization
open APF APF.Ultralimits RMA APF.PPM Arithmetic.AllDegreesForm
open APF.ResGeo (PFC VecPow stabPow bVec ResGG DigMod Core)
variable {p o : ℕ}
/-- 逐点验证LocU的等式。 -/ private theorem submodZModGt_6 [Fact p.Prime] (ι : ℕ ↪ ℕ) :
    LocU (fun ω b => submodZMod_20 (isHomE ι (bVec 0 : VecPow p o)) (isHomE ι (bVec 1 : VecPow p o)) 0 b ω) := by
  have h := (matModGt (ι := ι) (1 : stabPow p o) 2).comp
    (ResGeo.uniqueSymmApply (Equiv.arrowCongr finTwoEquiv (Equiv.refl (ZMod (p ^ (o + 1))))))
  convert h using 1
  funext ω b
  cases b <;> simp [submodZMod_20, ResGeo.column, Equiv.arrowCongr, finTwoEquiv]
/-- 逐点验证和式的等式。 -/ private theorem updateFalseWithShear (ι : ℕ ↪ ℕ) (z : ZMod (p ^ (o + 1))) :
    Function.update (fun k : Bool => isHomE ι (bVec k.toNat : VecPow p o)) false
      (isHomE ι (∑ k : Bool, (if k then z else 1) • bVec k.toNat : VecPow p o)) =
      submodZMod_20 (isHomE ι (bVec 0 : VecPow p o)) (isHomE ι (bVec 1 : VecPow p o)) z := by
  funext b ω
  simp only [Fintype.sum_bool, isHomE, ResGeo.fmEqSym, ResGeo.mulEqMvP]
  cases b <;> simp [submodZMod_20, add_comm]
/-- 化简后得到和式的等式。 -/ private theorem smEqEval (z : ZMod (p ^ (o + 1))) :
    isHomMap (bVec 0 + z • bVec 1 : VecPow p o) (o + 1) = eval2 (∑ k : Bool, (if k then z else 1) • bVec k.toNat : VecPow p o) := by
  simp [isHomMap, eval2, add_comm]
/-- 利用外延性证明条件 LamSubfieldCond_2。 -/ theorem lamToNat : LamSubfieldCond_2 := by
  intro p _ _ W _ D S U lam o hU hI ok ξ ι Ω X φ hφ hξ val
  refine ⟨submodZModGt_6 ι, fun z => ?_⟩
  let i : Bool ↪ ℕ := ⟨Bool.toNat, fun a b h => by cases a <;> cases b <;> simp_all⟩
  obtain ⟨N, hN, up, degEv⟩ := hξ.1.2 ι i false (fun k => if k then z else 1) rfl
  have hNX : N = (X.finsuppEqAdd z).map hφ := by
    refine MatMod.ext ?_ ?_
    · rw [up]
      change _ = isHomA hφ (X.finsuppEqAdd z).up
      rw [SFModules.algEqRk, isHomA, val _ (.inl (smSingleton _ _)), smEqEval]
      rfl
    · rw [degEv]
      change _ = isHomA hφ (X.finsuppEqAdd z).degEv
      rw [SFModules.stabEq2, isHomA, val _ (.inr (filterNeTop _ _))]
      rfl
  rw [← hNX, ← updateFalseWithShear ι z]
  exact hN
end Arithmetic.AllDegreesForm.ModuleRealization
end
end

section -- P.M16292
namespace Arithmetic.AllDegreesForm.ModuleRealization
open Arithmetic.AllDegreesForm
/-- 由 lamFull_3 推出 LamGamCond_2。 -/ theorem lamFull_2 : LamGamCond_2 :=
  lamFull_3 pullSubmodZMod hruleOfForall subfieldFrobeniusEquiv lamToNat lamGam
    lamFull
end Arithmetic.AllDegreesForm.ModuleRealization
end

section -- P.M67678
open Filter
open scoped NNReal BigOperators OnePoint
noncomputable section
open APF APF.Ultralimits RMA APF.PPM APF.ResGeo
namespace Arithmetic.AllDegreesForm.ModuleRealization.SaturatedFil.OmegaSpanSingletonSmulEqTheory
section Omega
variable {p m : ℕ} [Fact p.Prime] {Ω : FMS.{0} (PFC p)} {κ : ℝ} (X : SFModules m Ω κ)
/-- 用sm34定义 evalEqMap。 -/ abbrev evalEqMap : ResGeo.MonotoneZero p Ω :=
  sm34 p (oneMod3 p) (oneMod8 (X.nlA 0).up (ValNegSingleton.poly2 X 0 1 1) (X.nlA 0).degEv)
/-- 求出 (evalEqMap X).rHBd s 的等价表达式。 -/ theorem star7 (s : OnePoint (PFC p)) : (evalEqMap X).rHBd s = ValNegSingleton.wfDvdComap X 0 1 s := smId2 p _ _ s
/-- 化简后得到 (oneMod3 p).card = 3。 -/ private theorem cardEq_85 : (oneMod3 p).card = 3 := by
  classical
  simp [oneMod3]
/-- 求出 ∑ v ∈ oneMod3 p, f v 的等价表达式。 -/ private theorem sumEqInc (f : OnePoint (PFC p) → ℝ) :
    ∑ v ∈ oneMod3 p, f v = f ((0 : PFC p) : OnePoint (PFC p)) + f ((1 : PFC p) : OnePoint (PFC p)) + f ∞ := by
  classical
  simp [oneMod3, Finset.sum_insert, add_assoc]
/-- 给出 radius (evalEqMap X) ^ 2 的上界。 -/ theorem powLeSubfield (t : PFC p) (ht0Aux : t ≠ 0) (ht1Aux : t ≠ 1) :
    radius (evalEqMap X) ^ 2 ≤ (evalEqMap X).intSubr (t : PFC p) ((evalEqMap X).rHBd (t : PFC p)) := by
  have hs : ((t : PFC p) : OnePoint (PFC p)) ∉ oneMod3 p := by simp [oneMod3, ht0Aux, ht1Aux]
  have := matBd19 p (oneMod3 p) (oneMod8 (X.nlA 0).up (ValNegSingleton.poly2 X 0 1 1) (X.nlA 0).degEv) (by rw [cardEq_85]; norm_num)
    hs 1 (by rw [cardEq_85]; norm_num) one_ne_zero (evalEqMap X)
  rw [matEqPow, NNReal.coe_one, div_one, inv_one, one_smul, ← smId2] at this
  exact this
/-- 改写后证明左端表达式等于 radius (evalEqMap X) ^ 2。 -/ private theorem subfieldEqPow :
    (evalEqMap X).intSubr ((0 : PFC p) : OnePoint (PFC p)) (X.nlA 0).up + (evalEqMap X).intSubr ((1 : PFC p) : OnePoint (PFC p))
        (ValNegSingleton.poly2 X 0 1 1) + (evalEqMap X).intSubr ∞ (X.nlA 0).degEv - (evalEqMap X).rHEqSupp = radius (evalEqMap X) ^ 2 := by
  have H := (sm52 p (oneMod3 p) (oneMod8 (X.nlA 0).up (ValNegSingleton.poly2 X 0 1 1) (X.nlA 0).degEv)).eq
  rw [BinFm.monEnd.TotalTop, sumEqInc, ValNegSingleton.sfEqA, ValNegSingleton.sfEqB, ValNegSingleton.oneEqC] at H
  exact H
/-- 以 radius (evalEqMap X) ^ 2 为上界。 -/ private theorem subfieldLePow :
    (evalEqMap X).intSubr ((1 : PFC p) : OnePoint (PFC p)) (ValNegSingleton.poly2 X 0 1 1) ≤ radius (evalEqMap X) ^ 2 := by
  have h := BinFm.monEnd.matBd3 (evalEqMap X) ((1 : PFC p) : OnePoint (PFC p)) (ValNegSingleton.poly2 X 0 1 1)
  have fib : (evalEqMap X).rHBd ((1 : PFC p) : OnePoint (PFC p)) = ValNegSingleton.poly2 X 0 1 1 := by
    rw [star7]; exact ValNegSingleton.poly27 X zero_ne_one
  have n := BinFm.monEnd.matMatEq (evalEqMap X) ((1 : PFC p) : OnePoint (PFC p))
  rw [fib] at h n
  rwa [matEqPow, n] at h
/-- 用线性估计证明 (evalEqMap X).rHEqSupp ≤ κ。 -/
theorem supportMonomMatrixBoundLe (hsum : cPair (X.nlA 0).up (ValNegSingleton.wfDvdComap X 0 1 ((0 : PFC p) : OnePoint (PFC p))) +
      cPair (X.nlA 0).degEv (ValNegSingleton.wfDvdComap X 0 1 ∞) ≤ κ) : (evalEqMap X).rHEqSupp ≤ κ := by
  have e := subfieldEqPow X
  have h0 := BinFm.monEnd.matBd3 (evalEqMap X) ((0 : PFC p) : OnePoint (PFC p)) (X.nlA 0).up
  have hinf := BinFm.monEnd.matBd3 (evalEqMap X) ∞ (X.nlA 0).degEv
  rw [star7] at h0 hinf
  linarith [subfieldLePow X]
/-- 用线性估计证明 κ ≤ (evalEqMap X).rHEqSupp。 -/ theorem finPolyLe (hgen : ∃ a b : PFC p, a ≠ b ∧ a ≠ 0 ∧ a ≠ 1 ∧ b ≠ 0 ∧ b ≠ 1 ∧
      κ ≤ radius (evalEqMap X) ^ 2 - cPair (ValNegSingleton.wfDvdComap X 0 1 (a : PFC p)) (ValNegSingleton.wfDvdComap X 0 1 (b : PFC p))) :
    κ ≤ (evalEqMap X).rHEqSupp := by
  obtain ⟨a, b, hab, ha0, ha1Aux, hb0Aux, hb1, hk⟩ := hgen
  have fin : (evalEqMap X).MatEnd := (sm52 p (oneMod3 p) (oneMod8 (X.nlA 0).up (ValNegSingleton.poly2 X 0 1 1) (X.nlA 0).degEv)).fin
  rw [← star7, ← star7] at hk
  have mat26 := addLeMat p (a := ((a : PFC p) : OnePoint (PFC p))) (b := ((b : PFC p) : OnePoint (PFC p)))
    (by simpa using hab) ((evalEqMap X).rHBd (a : PFC p)) ((evalEqMap X).rHBd (b : PFC p)) fin
  have caA := powLeSubfield X a ha0 ha1Aux
  have cbA := powLeSubfield X b hb0Aux hb1
  have box := BinFm.monEnd.addBd8 (evalEqMap X) ((a : PFC p) : OnePoint (PFC p)) 0
    (APF.RMA.box ((evalEqMap X).rHBd (a : PFC p)) ((evalEqMap X).rHBd (b : PFC p)))
  rw [BinFm.monEnd.valEqZero29, zero_add, boxMidEqL 0, boxEqTop] at box
  have hSupportMonomEq_12 := BinFm.monEnd.matBd3 (evalEqMap X) ((a : PFC p) : OnePoint (PFC p))
    (APF.RMA.box ((evalEqMap X).rHBd (a : PFC p)) ((evalEqMap X).rHBd (b : PFC p)))
  have self := ZeroSpace.mat31 ((evalEqMap X).rHBd (a : PFC p)) ((evalEqMap X).rHBd (b : PFC p))
  have casesZero : radius ((evalEqMap X).rHBd (a : PFC p)) = radius (evalEqMap X) := BinFm.monEnd.matMatEq _ _
  have c1 := matE (evalEqMap X) (BinFm.monEnd.coeffEqSupp (BinFm.Frobenius.ofPerfectRing (PFC p) p)
    (APF.RMA.box ((evalEqMap X).rHBd (a : PFC p)) ((evalEqMap X).rHBd (b : PFC p))))
  have c2 := matE (APF.RMA.box ((evalEqMap X).rHBd (a : PFC p)) ((evalEqMap X).rHBd (b : PFC p))) ((evalEqMap X).rHBd (a : PFC p))
  have hDivNeZeroDistinct_4 : radius ((evalEqMap X).rHBd (a : PFC p)) ^ 2 = radius (evalEqMap X) ^ 2 := by rw [casesZero]
  linarith
/-- 给出 radius (evalEqMap X) ^ 2 的上界。 -/ theorem powLeSubfield_2 (hsum : cPair (X.nlA 0).up (ValNegSingleton.wfDvdComap X 0 1 ((0 : PFC p) : OnePoint (PFC p))) +
      cPair (X.nlA 0).degEv (ValNegSingleton.wfDvdComap X 0 1 ∞) ≤ κ) (torsionPoints : κ ≤ (evalEqMap X).rHEqSupp) : radius (evalEqMap X) ^ 2 ≤
      (evalEqMap X).intSubr ((1 : PFC p) : OnePoint (PFC p)) ((evalEqMap X).rHBd ((1 : PFC p) : OnePoint (PFC p))) := by
  have e := subfieldEqPow X
  have h0 := BinFm.monEnd.matBd3 (evalEqMap X) ((0 : PFC p) : OnePoint (PFC p)) (X.nlA 0).up
  have hinf := BinFm.monEnd.matBd3 (evalEqMap X) ∞ (X.nlA 0).degEv
  rw [star7] at h0 hinf
  rw [star7, ValNegSingleton.poly27 X zero_ne_one]
  linarith
open Classical in
/-- 用矩阵定义 matGroup。 -/ private def matGroup : GL (Fin 2) (PFC p) := Matrix.GeneralLinearGroup.mkOfDetNeZero !![-1, 1; 0, 1] (by simp)
open Classical in
/-- 化简后得到左端表达式等于 ((1 - t : PFC p) : OnePoint (PFC p))。 -/
private theorem oneEqMod2 (t : PFC p) : (matGroup : GL (Fin 2) (PFC p)) • ((t : PFC p) : OnePoint (PFC p)) = ((1 - t : PFC p) : OnePoint (PFC p)) := by
  simp [matGroup, OnePoint.smul_some_eq_ite, neg_add_eq_sub]
open Classical in
/-- 化简后得到matGroup的等式。 -/ private theorem onePtEqMod : (matGroup : GL (Fin 2) (PFC p)) • (∞ : OnePoint (PFC p)) = ∞ := by
  simp [matGroup, OnePoint.smul_infty_eq_ite]
open Classical in
/-- 求出 (evalEqMap X).algMap7 matGroup 的等价表达式。 -/ private theorem algebraMapEqAct
    (hinf : X.a (ValNegSingleton.sgZMod26 p m 0 1) • ValNegSingleton.wfDvdComap X 0 1 ∞ = ValNegSingleton.wfDvdComap X 0 1 ∞) : (evalEqMap X).algMap7 matGroup =
      (evalEqMap X).hom (X.act.hom (ValNegSingleton.sgZMod26 p m 0 1)) (X.act.logAbs (ValNegSingleton.sgZMod26 p m 0 1) Unit) := by
  refine BinFm.monEnd.sMonStepEq _ _ fun s => ?_
  induction s using OnePoint.rec with
  | infty => rw [BinFm.monEnd.algEqAdd, onePtEqMod, BinFm.monEnd.app5, star7]; exact hinf.symm
  | coe t =>
    rw [BinFm.monEnd.algEqAdd, oneEqMod2, BinFm.monEnd.app5, star7, star7]
    exact (ValNegSingleton.sub77 X zero_ne_one t).symm
open Classical in
/-- 逐步推得evalEqMap的等式。 -/ private theorem subfieldEq_33
    (hinf : X.a (ValNegSingleton.sgZMod26 p m 0 1) • ValNegSingleton.wfDvdComap X 0 1 ∞ = ValNegSingleton.wfDvdComap X 0 1 ∞) :
    (evalEqMap X).intSubr ((0 : PFC p) : OnePoint (PFC p)) ((evalEqMap X).rHBd ((0 : PFC p) : OnePoint (PFC p))) =
      (evalEqMap X).intSubr ((1 : PFC p) : OnePoint (PFC p)) ((evalEqMap X).rHBd ((1 : PFC p) : OnePoint (PFC p))) := by
  have e := algebraMapEqAct X hinf
  have pairIdentity : (matGroup (p := p)) • ((0 : PFC p) : OnePoint (PFC p)) = ((1 : PFC p) : OnePoint (PFC p)) := by
    rw [oneEqMod2, sub_zero]
  have ms := (BinFm.monEnd.matE137 (evalEqMap X) (evalEqMap X) ((0 : PFC p) : OnePoint (PFC p))
    ((evalEqMap X).rHBd ((1 : PFC p) : OnePoint (PFC p))) (matGroup (p := p))).2.2
  have fib : (evalEqMap X).rHBd ((1 : PFC p) : OnePoint (PFC p)) =
      FMS.mapF (X.act.hom (ValNegSingleton.sgZMod26 p m 0 1)) (X.act.logAbs (ValNegSingleton.sgZMod26 p m 0 1) Unit)
        ((evalEqMap X).rHBd ((0 : PFC p) : OnePoint (PFC p))) := by
    rw [← BinFm.monEnd.app5, ← e, BinFm.monEnd.algEqAdd, pairIdentity]
  rw [pairIdentity, e] at ms
  have key : BinFm.monEnd.intSubr ((0 : PFC p) : OnePoint (PFC p))
      (FMS.mapF (X.act.hom (ValNegSingleton.sgZMod26 p m 0 1)) (X.act.logAbs (ValNegSingleton.sgZMod26 p m 0 1) Unit)
        ((evalEqMap X).rHBd ((0 : PFC p) : OnePoint (PFC p))))
      ((evalEqMap X).hom (X.act.hom (ValNegSingleton.sgZMod26 p m 0 1)) (X.act.logAbs (ValNegSingleton.sgZMod26 p m 0 1) Unit)) =
      (evalEqMap X).intSubr ((0 : PFC p) : OnePoint (PFC p)) ((evalEqMap X).rHBd ((0 : PFC p) : OnePoint (PFC p))) := BinFm.monEnd.monotoneZeroLeOneEq _ _ _ _ _
  rw [← fib] at key
  exact key.symm.trans ms
omit [Fact p.Prime] in
/-- 化简后得到模整数环的等式。 -/ private theorem aevalEqEqBot_3 : eval2 (bVec 1 : VecPow p m) ⊓ eval2 ((p : ZMod (p ^ (m + 1))) • bVec 0) = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun x hx => ?_
  obtain ⟨⟨c, rfl⟩, ⟨d, hd⟩⟩ := And.intro (Submodule.mem_span_singleton.1 (Submodule.mem_inf.1 hx).1)
    (Submodule.mem_span_singleton.1 (Submodule.mem_inf.1 hx).2)
  have h1 := congrArg (fun v : VecPow p m => v 1) hd
  simp at h1
  simp [← h1]
omit [Fact p.Prime] in
/-- 改写后证明模整数环的等式。 -/ private theorem aevalEqEqBot_4 : eval2 (bVec 1 : VecPow p m) ⊓ eval2 ((p : ZMod (p ^ (m + 1))) • (bVec 0 + bVec 1)) = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun x hx => ?_
  obtain ⟨⟨c, rfl⟩, ⟨d, hd⟩⟩ := And.intro (Submodule.mem_span_singleton.1 (Submodule.mem_inf.1 hx).1)
    (Submodule.mem_span_singleton.1 (Submodule.mem_inf.1 hx).2)
  have h0 := congrArg (fun v : VecPow p m => v 0) hd
  simp at h0
  rw [← hd, smul_smul, h0, zero_smul]
omit [Fact p.Prime] in
/-- 由双向不等式得到模整数环的等式。 -/ private theorem aevalEqEq_72 : eval2 (bVec 1 : VecPow p m) ⊔ eval2 ((p : ZMod (p ^ (m + 1))) • (bVec 0 + bVec 1)) =
    eval2 (bVec 1 : VecPow p m) ⊔ eval2 ((p : ZMod (p ^ (m + 1))) • bVec 0) := by
  refine le_antisymm (sup_le le_sup_left ?_) (sup_le le_sup_left ?_) <;>
    refine (Submodule.span_singleton_le_iff_mem _ _).2 (Submodule.mem_sup.2 ?_)
  · exact ⟨(p : ZMod (p ^ (m + 1))) • bVec 1, Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _),
      (p : ZMod (p ^ (m + 1))) • bVec 0, Submodule.mem_span_singleton_self _, by rw [smul_add, add_comm]⟩
  · exact ⟨-((p : ZMod (p ^ (m + 1))) • bVec 1), Submodule.neg_mem _ (Submodule.smul_mem _ _
      (Submodule.mem_span_singleton_self _)), (p : ZMod (p ^ (m + 1))) • (bVec 0 + bVec 1), Submodule.mem_span_singleton_self _, by rw [smul_add]; abel⟩
/-- 改写后证明左端表达式等于 ValNegSingleton.wfDvdComap X 0 1 ∞。 -/ theorem submodSubfieldInlEq
    (hinf : ValNegSingleton.wfDvdComap X 0 1 ∞ = (APF.RMA.box (X.ζ (eval2 (bVec 1))) (X.ζ (eval2 ((p : ZMod (p ^ (m + 1))) • bVec 0))))) :
    X.a (ValNegSingleton.sgZMod26 p m 0 1) • ValNegSingleton.wfDvdComap X 0 1 ∞ = ValNegSingleton.wfDvdComap X 0 1 ∞ := by
  have fg := fun v : VecPow p m => (Or.inl (Submodule.fg_span_singleton v) : ModulesH (eval2 v))
  rw [hinf, sg17.boxE, X.zModSubfldEq _ (fg _), X.zModSubfldEq _ (fg _), aevalId3L, aevalId3L, map_smul,
    ValNegSingleton.sgEqSF2 zero_ne_one, ValNegSingleton.sgEqSF zero_ne_one]
  have neg : eval2 (-bVec 1 : VecPow p m) = eval2 (bVec 1) := by
    rw [← neg_one_smul (ZMod (p ^ (m + 1))) (bVec 1 : VecPow p m)]
    exact Submodule.span_singleton_smul_eq isUnit_one.neg _
  rw [neg, X.bGt.mod _ _ (fg _) (fg _), X.bGt.mod _ _ (fg _) (fg _), aevalEqEqBot_3, aevalEqEqBot_4, aevalEqEq_72]
/-- 分情况证明 (evalEqMap X).MatEnd 等条件。 -/ theorem subfieldBound
    (hinf : ValNegSingleton.wfDvdComap X 0 1 ∞ = (APF.RMA.box (X.ζ (eval2 (bVec 1))) (X.ζ (eval2 ((p : ZMod (p ^ (m + 1))) • bVec 0)))))
    (hsum : cPair (X.nlA 0).up (ValNegSingleton.wfDvdComap X 0 1 ((0 : PFC p) : OnePoint (PFC p))) +
      cPair (X.nlA 0).degEv (ValNegSingleton.wfDvdComap X 0 1 ∞) ≤ κ)
    (hgen : ∃ a b : PFC p, a ≠ b ∧ a ≠ 0 ∧ a ≠ 1 ∧ b ≠ 0 ∧ b ≠ 1 ∧
      κ ≤ radius (evalEqMap X) ^ 2 - cPair (ValNegSingleton.wfDvdComap X 0 1 (a : PFC p)) (ValNegSingleton.wfDvdComap X 0 1 (b : PFC p))) :
    (evalEqMap X).MatEnd ∧ (evalEqMap X).rHEqSupp ≤ κ ∧
      ∀ t : PFC p, radius (evalEqMap X) ^ 2 ≤ (evalEqMap X).intSubr (t : PFC p) ((evalEqMap X).rHBd (t : PFC p)) := by
  have torsionPoints := finPolyLe X hgen
  refine ⟨(sm52 p (oneMod3 p) (oneMod8 (X.nlA 0).up (ValNegSingleton.poly2 X 0 1 1) (X.nlA 0).degEv)).fin, supportMonomMatrixBoundLe X hsum, fun t => ?_⟩
  by_cases h0 : t = 0
  · subst h0
    rw [subfieldEq_33 X (submodSubfieldInlEq X hinf)]
    exact powLeSubfield_2 X hsum torsionPoints
  by_cases h1 : t = 1
  · subst h1
    exact powLeSubfield_2 X hsum torsionPoints
  exact powLeSubfield X t h0 h1
end Omega
end Arithmetic.AllDegreesForm.ModuleRealization.SaturatedFil.OmegaSpanSingletonSmulEqTheory
end
end

section -- P.M02738
open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization.SaturatedFil
open APF APF.Ultralimits RMA Arithmetic.AllDegreesForm
namespace SubmodZModCond_24
variable {p : ℕ} [Fact p.Prime]
/-- 改写后证明 Countable (ResGeo.PFC p)。 -/ theorem countableAux_15 : Countable (ResGeo.PFC p) := by
  have h := Algebra.IsAlgebraic.cardinalMk_le_max (ZMod p) (ResGeo.PFC p)
  rw [max_eq_right Cardinal.mk_le_aleph0] at h
  exact Cardinal.mk_le_aleph0_iff.1 h
/-- 改写后证明关于维特向量的断言。 -/ theorem matrixAux_136 {σ : Type} [Fintype σ] [DecidableEq σ] : IsFrame (1 : Matrix σ σ (WittVectorSubfieldCarrier p)) := by
  rw [IsFrame, Fintype.linearIndependent_iff]
  intro g hg i
  have h := congrFun hg i
  simpa [Matrix.one_apply, apply_ite (fun x : WittVectorSubfieldCarrier p => x.coeff 0), Finset.sum_apply] using h
/-- 分情况证明 IsFrame (matrixAux_163 α γ t w)。 -/
theorem matrixAux_409 {A σ : Type} [Fintype σ] [DecidableEq σ] {w : Matrix σ A (WittVectorSubfieldCarrier p)} {α γ : σ} (hαγ : α ≠ γ)
    (t : WittVectorSubfieldCarrier p) (hw : IsFrame w) : IsFrame (matrixAux_163 α γ t w) := by
  rw [IsFrame, Fintype.linearIndependent_iff] at hw ⊢
  intro g hg
  have row : ∀ x l, (matrixAux_163 α γ t w x l).coeff 0 = (w x l).coeff 0 + if x = α then t.coeff 0 * (w γ l).coeff 0 else 0 := fun x l => by
    simp [matrixAux_163, matrixAux_83, WittVector.add_coeff_zero, apply_ite (fun x : WittVectorSubfieldCarrier p => x.coeff 0),
      WittVector.mul_coeff_zero, eq_comm]
  have key := hw (g + Pi.single γ (g α * t.coeff 0)) (by
    rw [← hg]
    funext l
    simp only [row, Finset.sum_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, add_mul, mul_add,
      Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Pi.single_apply, ite_mul, zero_mul]
    ring)
  have hα : g α = 0 := by simpa [Pi.single_apply, hαγ] using key α
  intro x
  by_cases hx : x = γ
  · subst hx; simpa [hα] using key x
  · simpa [Pi.single_apply, hx] using key x
/-- 利用外延性证明左端表达式等于 matrixAux_163 α γ t w。 -/
theorem matrixEq_811 {A σ : Type} [Fintype σ] [DecidableEq σ] (w : Matrix σ A (WittVectorSubfieldCarrier p)) (α γ : σ) (t : WittVectorSubfieldCarrier p) :
    matrixAux_163 α γ t (1 : Matrix σ σ (WittVectorSubfieldCarrier p)) * w = matrixAux_163 α γ t w := by
  ext x l
  simp [matrixAux_163, matrixAux_83, Matrix.mul_apply, add_mul, Finset.sum_add_distrib, Matrix.one_apply, ite_mul]
/-- 证明 (c.hom φ hφ).mat16 ≤ c.mat16。 -/ theorem actBound {K : Type} [Field K] [Infinite K] {Λ : BinFm.Frobenius K} {M N : FMS.{0} K} (φ : M.toSMS.Hom N.toSMS)
    (hφ : ∀ A : M.Sub Unit, FMS.rank (M := N) (φ.app Unit A) = FMS.rank A) (c : BinFm.monEnd Λ M) : (c.hom φ hφ).mat16 ≤ c.mat16 :=
  MeasureTheory.lintegral_mono fun a => BinFm.monEnd2.genSubmonoidEndLe φ hφ (c.step a)
/-- 以 v.elim 0 y 定义此量。 -/ def elimAux_94 {X : Type} [Zero X] (y : ResGeo.PFC p → X) (v : OnePoint (ResGeo.PFC p)) : X := v.elim 0 y
/-- 以 2 * δ + 2 * D / T.card 为上界。 -/ theorem oneLeCard {M : FMS.{0} (ResGeo.PFC p)} (T : Finset (ResGeo.PFC p)) (hT : T.Nonempty)
    (y : ResGeo.PFC p → M.F) {r δ D : ℝ} (hr : 0 ≤ r) (hy : ∀ t ∈ T, radius (y t) = r)
    {c : BinFm.monEnd (BinFm.Frobenius.ofPerfectRing (ResGeo.PFC p) p) M} (hc : c.MatEnd) (torsionPoints : c.rHEqSupp ≤ D) (hn : radius c = r)
    (hcon : ∀ t ∈ T, r ^ 2 - δ ≤ BinFm.monEnd.intSubr (t : OnePoint (ResGeo.PFC p)) (y t) c) :
    dist c (((T.card : ℝ≥0)⁻¹) • ResGeo.sm34 p (T.map ⟨((↑) : ResGeo.PFC p → OnePoint (ResGeo.PFC p)),
      OnePoint.coe_injective⟩) (elimAux_94 y)) ^ 2 ≤ 2 * δ + 2 * D / T.card := by
  set N := T.map ⟨((↑) : ResGeo.PFC p → OnePoint (ResGeo.PFC p)), OnePoint.coe_injective⟩
  set h := ResGeo.sm34 p N (elimAux_94 y)
  have H := ResGeo.sm52 p N (elimAux_94 y)
  have hm : (0 : ℝ) < T.card := by exact_mod_cast hT.card_pos
  have hsum : ∀ ξ : BinFm.monEnd (BinFm.Frobenius.ofPerfectRing (ResGeo.PFC p) p) M,
      BinFm.monEnd.TotalTop N (elimAux_94 y) ξ = ∑ t ∈ T, BinFm.monEnd.intSubr (t : OnePoint (ResGeo.PFC p)) (y t) ξ - ξ.rHEqSupp := fun ξ => by
    simp only [BinFm.monEnd.TotalTop, N, Finset.sum_map]
    rfl
  have low : T.card * (r ^ 2 - δ) - D ≤ cPair c h := by
    have le := H.le c hc
    rw [hsum] at le
    have s := Finset.sum_le_sum hcon
    rw [Finset.sum_const, nsmul_eq_mul] at s
    linarith
  have up : radius h ≤ T.card * r := by
    have e := H.eq
    rw [hsum] at e
    have powNeZero : ∀ t ∈ T, BinFm.monEnd.intSubr (t : OnePoint (ResGeo.PFC p)) (y t) h ≤ r * radius h := fun t ht => by
      have l := BinFm.monEnd.subLeDist h (t : OnePoint (ResGeo.PFC p)) (y t) 0
      rw [BinFm.monEnd.valEqZero29, show dist (y t) 0 = radius (y t) from rfl, hy t ht] at l
      linarith
    have s := Finset.sum_le_sum powNeZero
    rw [Finset.sum_const, nsmul_eq_mul] at s
    have uniformPoints_18 : 0 ≤ h.rHEqSupp := ENNReal.toReal_nonneg
    have n0 := valNN h
    nlinarith [mul_nonneg hm.le hr]
  set u := ((T.card : ℝ≥0)⁻¹) • h
  have nu : radius u ≤ r := by
    rw [val3, NNReal.coe_inv, NNReal.coe_natCast, inv_mul_le_iff₀ hm]
    exact up
  have valuationEqOne_8 : cPair c u = (T.card : ℝ)⁻¹ * cPair c h := by
    rw [matE, mat4, NNReal.coe_inv, NNReal.coe_natCast, matE]
  have hCardEqBy_91 : r ^ 2 - δ - D / T.card ≤ cPair c u := by
    rw [valuationEqOne_8, le_inv_mul_iff₀ hm]
    have : (T.card : ℝ) * (r ^ 2 - δ - D / T.card) = T.card * (r ^ 2 - δ) - D := by field_simp
    linarith
  rw [intIoi, hn]
  have := pow_le_pow_left₀ (valNN u) nu 2
  have two : 2 * D / T.card = 2 * (D / T.card) := by ring
  linarith
section Rule
variable [NeZero p] {W : ResGeo.ResGG p} {n : ℕ} {ζ : BotCases W n} {ξ : SubmodZModCarrier W n} {κ : ℝ}
/-- 要求存在满足维特向量条件的 c。 -/ def SubmodZModCond_31 (ξ : SubmodZModCarrier W n) (κ : ℝ) : Prop :=
  ∀ {A : Type} [Fintype A] [DecidableEq A] (Z : A → MSS → ZMod (p ^ n)) (α γ : A) (j : Fin n)
    (F : Finset (ResGeo.PFC p)), α ≠ γ → LocU (fun ω α => Z α ω) →
    ∃ c, IsUnitRelativeInequalityAtCond ξ κ Z (1 : Matrix A A (WittVectorSubfieldCarrier p)) α γ (arithmeticAllDegreesForm_8 α γ j) F c
/-- 逐步推得 radius (ξ Z w a) = radius (ξ Z' w' a)。 -/
theorem amEqSupp (hR : BaseSubmodZModBotData ζ ξ κ) {A A' σ : Type} [Fintype A] [DecidableEq A] [Fintype A'] [DecidableEq A']
    [Fintype σ] [DecidableEq σ] (Z : A → MSS → ZMod (p ^ n)) (Z' : A' → MSS → ZMod (p ^ n)) (w : Matrix σ A (WittVectorSubfieldCarrier p))
    (w' : Matrix σ A' (WittVectorSubfieldCarrier p)) (a : σ × Fin n → ℝ≥0) (hZImpl : LocU (fun ω α => Z α ω)) (hZ' : LocU (fun ω α => Z' α ω))
    (hw : IsFrame w) (hw' : IsFrame w') : radius (ξ Z w a) = radius (ξ Z' w' a) := by
  have e := (hR.gram Z w a a hZImpl hw).trans (hR.gram Z' w' a a hZ' hw').symm
  rw [matEqPow, matEqPow] at e
  exact (pow_left_inj₀ (valNN _) (valNN _) two_ne_zero).1 e
omit [NeZero p] in
/-- 证明 dist x y ≤ ε。 -/ theorem distBd35 (lim : PrimeSubfieldCond_2) {x y : W.M.F} {ε : ℝ} (hε : 0 ≤ ε) (h : PPM.SuccH x y ε) :
    dist x y ≤ ε := (lim p W.M fun _ => x).2.2 x y ε W.mass hε h
/-- 逐步推得维特向量的等式。 -/
theorem wittVectorEq_108 (lim : PrimeSubfieldCond_2) (htrAux : SubmodZModCond_4 ξ) (hasFDerivAtEq : SubmodZModCond_31 ξ κ) {A σ : Type} [Fintype A]
    [DecidableEq A] [Fintype σ] [DecidableEq σ] (Z : A → MSS → ZMod (p ^ n)) (w : Matrix σ A (WittVectorSubfieldCarrier p)) {α γ : σ}
    (j : Fin n) (hαγ : α ≠ γ) (hZImpl : LocU (fun ω α => Z α ω)) (hw : IsFrame w) (t : ResGeo.PFC p) (t' : WittVectorSubfieldCarrier p)
    (ht : t'.coeff 0 = t) : ξ Z (matrixAux_163 α γ t' w) (arithmeticAllDegreesForm_8 α γ j) =
      ξ Z (matrixAux_163 α γ (WittVector.teichmuller p t) w) (arithmeticAllDegreesForm_8 α γ j) := by
  obtain ⟨E, hE, opTgt⟩ := htrAux (I := Bool) (τ := fun _ => σ) Z w
    (fun b => matrixAux_163 α γ (if b then t' else WittVector.teichmuller p t) 1) (fun _ => arithmeticAllDegreesForm_8 α γ j) hZImpl hw
    (fun _ => matrixAux_409 hαγ _ matrixAux_136)
  obtain ⟨c, -, -, B, hB, fib⟩ := hasFDerivAtEq E α γ j {t} hαγ hE
  have htBImpl : t ∉ B := Finset.disjoint_singleton_right.1 hB
  have statement_eq_proof_type : ξ E (matrixAux_163 α γ t' 1) (arithmeticAllDegreesForm_8 α γ j) =
      ξ E (matrixAux_163 α γ (WittVector.teichmuller p t) 1) (arithmeticAllDegreesForm_8 α γ j) :=
    (fib t htBImpl t' ht).1.symm.trans (fib t htBImpl _ (WittVector.teichmuller_coeff_zero p t)).1
  refine eq_of_forall_dist_le fun ε hε => ?_
  obtain ⟨Φ, -, hΦ, -, -, h⟩ := opTgt (ε / 2) (half_pos hε)
  have h₁ := distBd35 lim (half_pos hε).le (h true)
  have h₂ := distBd35 lim (half_pos hε).le (h false)
  simp only [ite_true, ite_false, Bool.false_eq_true, matrixEq_811, statement_eq_proof_type] at h₁ h₂
  linarith [dist_triangle_left (ξ Z (matrixAux_163 α γ t' w) (arithmeticAllDegreesForm_8 α γ j))
    (ξ Z (matrixAux_163 α γ (WittVector.teichmuller p t) w) (arithmeticAllDegreesForm_8 α γ j))
    (PPM.isHomA hΦ (ξ E (matrixAux_163 α γ (WittVector.teichmuller p t) 1) (arithmeticAllDegreesForm_8 α γ j)))]
/-- 选取 c 使 c.MatEnd。 -/
theorem tendstoE (lim : PrimeSubfieldCond_2) (htrAux : SubmodZModCond_4 ξ) (hR : BaseSubmodZModBotData ζ ξ κ) (hasFDerivAtEq : SubmodZModCond_31 ξ κ)
    {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] (Z : A → MSS → ZMod (p ^ n))
    (w : Matrix σ A (WittVectorSubfieldCarrier p)) {α γ : σ} (j : Fin n) (hαγ : α ≠ γ) (hZImpl : LocU (fun ω α => Z α ω)) (hw : IsFrame w)
    (T : Finset (ResGeo.PFC p)) {ε : ℝ} (hε : 0 < ε) : ∃ c : BinFm.monEnd (BinFm.Frobenius.ofPerfectRing (ResGeo.PFC p) p) W.M, c.MatEnd ∧
      c.rHEqSupp ≤ eNNRealLeMetric n κ (fun i => arithmeticAllDegreesForm_8 α γ j (α, i)) - eNNRealLeMetric n κ (fun i => arithmeticAllDegreesForm_8 α γ j (γ, i)) ∧
      radius c = radius (ξ Z w (arithmeticAllDegreesForm_8 α γ j)) ∧ ∀ t ∈ T,
        dist (c.rHBd t) (ξ Z (matrixAux_163 α γ (WittVector.teichmuller p t) w) (arithmeticAllDegreesForm_8 α γ j)) ≤ ε ∧
        radius (ξ Z w (arithmeticAllDegreesForm_8 α γ j)) ^ 2 ≤ c.intSubr t (c.rHBd t) := by
  obtain ⟨E, hE, opTgt⟩ := htrAux (I := T) (τ := fun _ => σ) Z w
    (fun t => matrixAux_163 α γ (WittVector.teichmuller p t.1) 1) (fun _ => arithmeticAllDegreesForm_8 α γ j) hZImpl hw
    (fun _ => matrixAux_409 hαγ _ matrixAux_136)
  obtain ⟨c, fin, dg, B, hB, fib⟩ := hasFDerivAtEq E α γ j T hαγ hE
  obtain ⟨Φ, -, hΦ, -, -, h⟩ := opTgt ε hε
  have matrixEqEval_2 : ∀ t ∉ B, c.rHBd t = ξ E (matrixAux_163 α γ (WittVector.teichmuller p t) 1) (arithmeticAllDegreesForm_8 α γ j) ∧
      radius (ξ E 1 (arithmeticAllDegreesForm_8 α γ j)) ^ 2 ≤
        c.intSubr t (ξ E (matrixAux_163 α γ (WittVector.teichmuller p t) 1) (arithmeticAllDegreesForm_8 α γ j)) :=
    fun t ht => fib t ht _ (WittVector.teichmuller_coeff_zero p t)
  have hMvPolyEq_56 : radius (ξ E 1 (arithmeticAllDegreesForm_8 α γ j)) = radius (ξ Z w (arithmeticAllDegreesForm_8 α γ j)) :=
    amEqSupp hR E Z 1 w _ hE hZImpl matrixAux_136 hw
  have Dg := actBound Φ (hΦ Unit) c
  refine ⟨c.hom Φ (hΦ Unit), ne_top_of_le_ne_top fin Dg, (ENNReal.toReal_mono fin Dg).trans dg, ?_, fun t ht => ⟨?_, ?_⟩⟩
  · obtain ⟨t₀, ht₀⟩ := Infinite.exists_notMem_finset B
    have iso : ∀ x : W.M.F, radius (FMS.mapF Φ (hΦ Unit) x) = radius x := fun x => by
      have d := (FMS.isoCone Φ (hΦ Unit)).dist_eq x 0
      rw [FMS.coneEqZero] at d
      exact d
    rw [← BinFm.monEnd.matMatEq _ (t₀ : OnePoint (ResGeo.PFC p)), BinFm.monEnd.app5, iso, (matrixEqEval_2 t₀ ht₀).1]
    exact amEqSupp hR E Z _ w _ hE hZImpl (matrixAux_409 hαγ _ matrixAux_136) hw
  · have d := distBd35 lim hε.le (h ⟨t, ht⟩)
    rw [BinFm.monEnd.app5, (matrixEqEval_2 t (Finset.disjoint_right.1 hB ht)).1]
    simpa only [matrixEq_811] using d
  · rw [BinFm.monEnd.app5, BinFm.monEnd.monotoneZeroLeOneEq, ← hMvPolyEq_56]
    have f := matrixEqEval_2 t (Finset.disjoint_right.1 hB ht)
    rw [f.1]
    exact f.2
/-- 化简后得到极限的等式。 -/ theorem tendstoGtAtTop_73 (C : ℝ) : Tendsto (fun k : ℕ => C / ((k : ℝ) + 1)) atTop (𝓝 0) := by
  have h := (tendsto_add_atTop_iff_nat 1).2 (tendsto_const_div_atTop_nhds_zero_nat C)
  simpa only [Nat.cast_add, Nat.cast_one] using h
/-- 逐步推得与c有关的存在性结论。 -/
theorem admEqRange (lim : PrimeSubfieldCond_2) (htrAux : SubmodZModCond_4 ξ) (hR : BaseSubmodZModBotData ζ ξ κ) (hasFDerivAtEq : SubmodZModCond_31 ξ κ)
    {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] (Z : A → MSS → ZMod (p ^ n))
    (w : Matrix σ A (WittVectorSubfieldCarrier p)) {α γ : σ} (j : Fin n) (F : Finset (ResGeo.PFC p)) (hαγ : α ≠ γ)
    (hZImpl : LocU (fun ω α => Z α ω)) (hw : IsFrame w) : ∃ c, IsUnitRelativeInequalityAtCond ξ κ Z w α γ (arithmeticAllDegreesForm_8 α γ j) F c := by
  have := countableAux_15 (p := p)
  have : Denumerable (ResGeo.PFC p) := (nonempty_denumerable _).some
  have := L2F.completeSpace (L := BinFm.monEnd2 (BinFm.Frobenius.ofPerfectRing (ResGeo.PFC p) p) W.M)
  set q : ℕ ≃ ResGeo.PFC p := (Denumerable.eqv (ResGeo.PFC p)).symm
  set e := arithmeticAllDegreesForm_8 α γ j
  set D := eNNRealLeMetric n κ (fun i => e (α, i)) - eNNRealLeMetric n κ (fun i => e (γ, i))
  set r := radius (ξ Z w e)
  set z : ResGeo.PFC p → W.M.F := fun t => ξ Z (matrixAux_163 α γ (WittVector.teichmuller p t) w) e
  set T : ℕ → Finset (ResGeo.PFC p) := fun k => (Finset.range (k + 1)).map q.toEmbedding
  have hr : 0 ≤ r := valNN _
  have hz : ∀ t, radius (z t) = r := fun t => amEqSupp hR Z Z _ w e hZImpl hZImpl (matrixAux_409 hαγ _ hw) hw
  have yMemT : ∀ t k, q.symm t ≤ k → t ∈ T k := fun t k h =>
    Finset.mem_map.2 ⟨q.symm t, Finset.mem_range.2 (by omega), q.apply_symm_apply t⟩
  choose c fin dg norm opTgt using fun k : ℕ =>
    tendstoE lim htrAux hR hasFDerivAtEq Z w j hαγ hZImpl hw (T k) (ε := 1 / ((k : ℝ) + 1)) (by positivity)
  have con : ∀ k, ∀ t ∈ T k, r ^ 2 - r / ((k : ℝ) + 1) ≤ (c k).intSubr t (z t) := fun k t ht => by
    have l := BinFm.monEnd.subLeDist (c k) (t : OnePoint (ResGeo.PFC p)) ((c k).rHBd t) (z t)
    have d := mul_le_mul_of_nonneg_right (opTgt k t ht).1 (valNN (c k))
    rw [norm k] at d l
    have : 1 / ((k : ℝ) + 1) * r = r / ((k : ℝ) + 1) := by ring
    linarith [(opTgt k t ht).2]
  have hD : 0 ≤ D := ENNReal.toReal_nonneg.trans (dg 0)
  have rangeBd2 : CauchySeq c := by
    refine cauchySeq_of_le_tendsto_0 (fun N => 2 * √((2 * r + 2 * D) / ((N : ℝ) + 1))) (fun k l N hk hl => ?_) ?_
    · have card : ((T N).card : ℝ) = (N : ℝ) + 1 := by simp [T]
      have bound : ∀ m, N ≤ m → dist (c m) (((T N).card : ℝ≥0)⁻¹ • ResGeo.sm34 p ((T N).map
          ⟨((↑) : ResGeo.PFC p → OnePoint (ResGeo.PFC p)), OnePoint.coe_injective⟩) (elimAux_94 z)) ≤ √((2 * r + 2 * D) / ((N : ℝ) + 1)) := fun m hm => by
        refine Real.le_sqrt_of_sq_le ?_
        have le := oneLeCard (T N) ⟨q 0, yMemT _ N (by simp)⟩ z hr (fun t _ => hz t) (fin m) (dg m) (norm m)
          (δ := r / ((N : ℝ) + 1)) fun t ht => by
            have mono : r / ((m : ℝ) + 1) ≤ r / ((N : ℝ) + 1) := div_le_div_of_nonneg_left hr (by positivity) (by exact_mod_cast Nat.add_le_add_right hm 1)
            have sub : T N ⊆ T m := Finset.map_subset_map.2 fun x hx => by
              simp only [Finset.mem_range] at hx ⊢; omega
            linarith [con m t (sub ht)]
        rw [card] at le
        have : 2 * (r / ((N : ℝ) + 1)) + 2 * D / ((N : ℝ) + 1) = (2 * r + 2 * D) / ((N : ℝ) + 1) := by ring
        linarith
      linarith [dist_triangle_right (c k) (c l) (((T N).card : ℝ≥0)⁻¹ • ResGeo.sm34 p ((T N).map
          ⟨((↑) : ResGeo.PFC p → OnePoint (ResGeo.PFC p)), OnePoint.coe_injective⟩) (elimAux_94 z)), bound k hk, bound l hl]
    · have h := ((Real.continuous_sqrt.tendsto 0).comp (tendstoGtAtTop_73 (2 * r + 2 * D))).const_mul 2
      simpa only [Function.comp_def, Real.sqrt_zero, mul_zero] using h
  obtain ⟨c', lim'⟩ := cauchySeq_tendsto_of_complete rangeBd2
  have Dg : c'.mat16 ≤ ENNReal.ofReal D := by
    refine (BinFm.monEnd.matLeLiminf c' c lim').trans (Filter.liminf_le_of_frequently_le' (Frequently.of_forall fun k => ?_))
    rw [← ENNReal.ofReal_toReal (fin k)]
    exact ENNReal.ofReal_le_ofReal (dg k)
  have powLeAck : c'.MatEnd := ne_top_of_le_ne_top ENNReal.ofReal_ne_top Dg
  have hTendstoIffDistTendstoZeroEq := tendsto_iff_dist_tendsto_zero.1 lim'
  have hTendstoEq_13 : ∀ s : OnePoint (ResGeo.PFC p), Tendsto (fun k => (c k).rHBd s) atTop (𝓝 (c'.rHBd s)) := fun s =>
    tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun k => BinFm.monEnd.distBd21 _ _ s) hTendstoIffDistTendstoZeroEq)
  have hSubfield : ∀ t : ResGeo.PFC p, c'.rHBd t = z t := fun t => by
    refine dist_le_zero.1 (le_of_tendsto_of_tendsto ((hTendstoEq_13 t).dist tendsto_const_nhds) (tendstoGtAtTop_73 1)
      (eventually_atTop.2 ⟨q.symm t, fun k hk => (opTgt k t (yMemT t k hk)).1⟩))
  have hPowEq_266 : ∀ t : ResGeo.PFC p, r ^ 2 ≤ c'.intSubr t (z t) := fun t => by
    have addBound_87 : Tendsto (fun k : ℕ => r ^ 2 - r / ((k : ℝ) + 1) - r * dist (c k) c') atTop (𝓝 (r ^ 2 - 0 - r * 0)) :=
      (tendsto_const_nhds.sub (tendstoGtAtTop_73 r)).sub (hTendstoIffDistTendstoZeroEq.const_mul r)
    rw [sub_zero, mul_zero, sub_zero] at addBound_87
    refine le_of_tendsto addBound_87 (eventually_atTop.2 ⟨q.symm t, fun k hk => ?_⟩)
    have l := BinFm.monEnd.subLeDist5 (c k) c' (t : OnePoint (ResGeo.PFC p)) (z t)
    rw [hz] at l
    linarith [con k t (yMemT t k hk)]
  refine ⟨c', powLeAck, ENNReal.toReal_le_of_le_ofReal hD Dg, ∅, Finset.disjoint_empty_left F, fun t _ t' ht => ?_⟩
  rw [wittVectorEq_108 lim htrAux hasFDerivAtEq Z w j hαγ hZImpl hw t t' ht]
  exact ⟨hSubfield t, hPowEq_266 t⟩
end Rule
end SubmodZModCond_24
/-- 由 lim 推出 SubmodZModCond_24。 -/ theorem limAux_2 : SubmodZModCond_24 := by
  intro lim p _ _ W n ζ ξ κ _ _ _ _ htrAux hR hasFDerivAtEq A σ _ _ _ _ Z w α γ j F hαγ hZImpl hw
  exact SubmodZModCond_24.admEqRange lim htrAux hR hasFDerivAtEq Z w j F hαγ hZImpl hw
end Arithmetic.AllDegreesForm.ModuleRealization.SaturatedFil
end
end

section -- P.M98823
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization.SaturatedFil
open APF APF.Ultralimits RMA Arithmetic.AllDegreesForm
namespace ArithAllDegreesFormCond_67
variable {n : ℕ} {σ B : Type}
/-- 求出 subMemL a i 的等价表达式。 -/ theorem subMembershipEq_13 (a : Fin n → ℝ≥0) (i : Fin n) : subMemL a i = a i + subMemL a ((i : ℕ) + 1) := by
  have h : ∀ j : Fin n, (if (i : ℕ) ≤ j then a j else 0) = (if i = j then a j else 0) + if (i : ℕ) + 1 ≤ j then a j else 0 := by
    intro j
    by_cases hij : i = j
    · subst hij
      simp
    · have hvAux : (i : ℕ) ≠ j := fun h => hij (Fin.ext h)
      by_cases hle : (i : ℕ) ≤ j
      · rw [ite_eq_left hle, ite_eq_right hij, ite_eq_left (by omega), zero_add]
      · rw [ite_eq_right hle, ite_eq_right hij, ite_eq_right (by omega), zero_add]
  simp only [subMemL, h, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
/-- 借助整数运算证明 subMemL a l = 0。 -/ theorem subMemEqZero2 (a : Fin n → ℝ≥0) {l : ℕ} (h : n ≤ l) : subMemL a l = 0 :=
  Finset.sum_eq_zero fun j _ => ite_eq_right (by omega)
/-- 给出 subMembershipTop 的逐点定义。 -/ def subMembershipTop (top bot : B → σ) (a : σ × Fin n → ℝ≥0) (β : B) (l : ℕ) : ℝ≥0 :=
  subMemL (fun j => a (top β, j)) l - subMemL (fun j => a (bot β, j)) l
/-- 用和式定义 addEqMin。 -/ def addEqMin [DecidableEq σ] [Fintype B] (top bot : B → σ) (a : σ × Fin n → ℝ≥0) : σ × Fin n → ℝ≥0 :=
  ∑ x : B × Fin n, subMembershipTop top bot a x.1 x.2 • arithmeticAllDegreesForm_8 (top x.1) (bot x.1) x.2
variable [DecidableEq σ] [Fintype B]
/-- 求出 addEqMin top bot a (top β, i) 的等价表达式。 -/ theorem topEq_44 (top bot : B → σ) (hinj : Function.Injective (Sum.elim top bot)) (a : σ × Fin n → ℝ≥0) (β : B)
    (i : Fin n) : addEqMin top bot a (top β, i) = subMembershipTop top bot a β i := by
  simp only [addEqMin, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single (β, i)]
  · simp [arithmeticAllDegreesForm_8]
  · rintro ⟨β', j⟩ _ hNeA
    simp only [arithmeticAllDegreesForm_8]
    rw [ite_eq_right, ite_eq_right, mul_zero]
    · rintro ⟨h, _⟩
      exact Sum.inl_ne_inr (@hinj (.inl β) (.inr β') h)
    · rintro ⟨h, hj⟩
      have hb : β = β' := Sum.inl_injective (@hinj (.inl β) (.inl β') h)
      exact hNeA (by rw [← hb, ← hj])
  · intro h
    exact absurd (Finset.mem_univ _) h
/-- 求出 addEqMin top bot a (bot β, i) 的等价表达式。 -/ theorem topEq_53 (top bot : B → σ) (hinj : Function.Injective (Sum.elim top bot)) (a : σ × Fin n → ℝ≥0) (β : B)
    (i : Fin n) : addEqMin top bot a (bot β, i) = subMembershipTop top bot a β ((i : ℕ) + 1) := by
  classical
  simp only [addEqMin, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have htermA : ∀ x : B × Fin n, subMembershipTop top bot a x.1 x.2 * arithmeticAllDegreesForm_8 (top x.1) (bot x.1) x.2 (bot β, i) =
      if x.1 = β ∧ (i : ℕ) + 1 = x.2 then subMembershipTop top bot a β ((i : ℕ) + 1) else 0 := by
    rintro ⟨β', j⟩
    simp only [arithmeticAllDegreesForm_8]
    rw [ite_eq_right (fun h => Sum.inl_ne_inr (@hinj (.inl β') (.inr β) h.1.symm))]
    by_cases h : β' = β ∧ (i : ℕ) + 1 = j
    · obtain ⟨rfl, hj⟩ := h
      simp [hj]
    · rw [ite_eq_right h, ite_eq_right, mul_zero]
      rintro ⟨hb, hj⟩
      exact h ⟨Sum.inr_injective (@hinj (.inr β') (.inr β) hb.symm), hj⟩
  simp only [htermA]
  -- 按条件 hn 是否成立分支。
  by_cases hn : (i : ℕ) + 1 < n
  · rw [Finset.sum_eq_single (β, ⟨(i : ℕ) + 1, hn⟩)]
    · simp
    · rintro ⟨β', j⟩ _ hNeA
      rw [ite_eq_right]
      rintro ⟨rfl, hj⟩
      exact hNeA (by rw [Prod.mk.injEq]; exact ⟨rfl, Fin.ext hj.symm⟩)
    · intro h
      exact absurd (Finset.mem_univ _) h
  · rw [Finset.sum_eq_zero, subMembershipTop, subMemEqZero2 _ (by omega), subMemEqZero2 _ (by omega), tsub_zero]
    rintro ⟨β', j⟩ _
    rw [ite_eq_right]
    rintro ⟨_, hj⟩
    have := j.isLt
    omega
/-- 改写后证明 addEqMin top bot a (r, i) = 0。 -/ theorem topEqZero_6 (top bot : B → σ) (a : σ × Fin n → ℝ≥0) (r : σ) (hr : ∀ β, r ≠ top β ∧ r ≠ bot β)
    (i : Fin n) : addEqMin top bot a (r, i) = 0 := by
  simp only [addEqMin, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_eq_zero fun x _ => ?_
  simp only [arithmeticAllDegreesForm_8]
  rw [ite_eq_right (fun h => (hr x.1).1 h.1), ite_eq_right (fun h => (hr x.1).2 h.1), mul_zero]
/-- 用线性估计证明 subMemL x i - subMemL y i ≤ x i 等条件。 -/ theorem completionEqLeSize {x y : Fin n → ℝ≥0} (hI : SubMem x y) (i : Fin n) :
    subMemL x i - subMemL y i ≤ x i ∧ x i - (subMemL x i - subMemL y i) = subMemL y i - subMemL x ((i : ℕ) + 1) ∧
    subMemL x ((i : ℕ) + 1) - subMemL y ((i : ℕ) + 1) ≤ y i ∧
    y i - (subMemL x ((i : ℕ) + 1) - subMemL y ((i : ℕ) + 1)) = subMemL y i - subMemL x ((i : ℕ) + 1) := by
  obtain ⟨h1, -, h3⟩ := hI i
  obtain ⟨h1Impl, -, -⟩ := hI ((i : ℕ) + 1)
  have hx := subMembershipEq_13 x i
  have hy := subMembershipEq_13 y i
  have r1 : ((subMemL x i - subMemL y i : ℝ≥0) : ℝ) = subMemL x i - subMemL y i := NNReal.coe_sub h1
  have r2 : ((subMemL x ((i : ℕ) + 1) - subMemL y ((i : ℕ) + 1) : ℝ≥0) : ℝ) = subMemL x ((i : ℕ) + 1) - subMemL y ((i : ℕ) + 1) := NNReal.coe_sub h1Impl
  have addBound : ((subMemL y i - subMemL x ((i : ℕ) + 1) : ℝ≥0) : ℝ) = subMemL y i - subMemL x ((i : ℕ) + 1) := NNReal.coe_sub h3
  have hx' : (subMemL x i : ℝ) = x i + subMemL x ((i : ℕ) + 1) := by rw [hx, NNReal.coe_add]
  have hy' : (subMemL y i : ℝ) = y i + subMemL y ((i : ℕ) + 1) := by rw [hy, NNReal.coe_add]
  have h3Aux : (subMemL x ((i : ℕ) + 1) : ℝ) ≤ subMemL y i := NNReal.coe_le_coe.mpr h3
  have hSubMembershipEqNNReal : (subMemL y ((i : ℕ) + 1) : ℝ) ≤ subMemL x ((i : ℕ) + 1) := NNReal.coe_le_coe.mpr h1Impl
  have l1 : subMemL x i - subMemL y i ≤ x i := by
    rw [← NNReal.coe_le_coe, r1]; linarith
  have expLeNorm : subMemL x ((i : ℕ) + 1) - subMemL y ((i : ℕ) + 1) ≤ y i := by
    rw [← NNReal.coe_le_coe, r2]; linarith
  refine ⟨l1, ?_, expLeNorm, ?_⟩
  · apply NNReal.eq
    rw [NNReal.coe_sub l1, r1, addBound]; linarith
  · apply NNReal.eq
    rw [NNReal.coe_sub expLeNorm, r2, addBound]; linarith
/-- 分情况证明 addEqMin top bot a ≤ a。 -/ theorem topLeA (top bot : B → σ) (hinj : Function.Injective (Sum.elim top bot)) (a : σ × Fin n → ℝ≥0)
    (hI : ∀ β, SubMem (fun i => a (top β, i)) fun i => a (bot β, i)) : addEqMin top bot a ≤ a := by
  rintro ⟨r, i⟩
  by_cases h : ∃ β, r = top β ∨ r = bot β
  · obtain ⟨β, rfl | rfl⟩ := h
    · rw [topEq_44 top bot hinj]
      exact (completionEqLeSize (hI β) i).1
    · rw [topEq_53 top bot hinj]
      exact (completionEqLeSize (hI β) i).2.2.1
  · push Not at h
    rw [topEqZero_6 top bot a r h]
    simp
/-- 求出 (a - addEqMin top bot a) (top β, i) 的等价表达式。 -/ theorem topEq_45 (top bot : B → σ) (hinj : Function.Injective (Sum.elim top bot)) (a : σ × Fin n → ℝ≥0)
    (hI : ∀ β, SubMem (fun i => a (top β, i)) fun i => a (bot β, i)) (β : B) (i : Fin n) :
    (a - addEqMin top bot a) (top β, i) = (a - addEqMin top bot a) (bot β, i) := by
  rw [Pi.sub_apply, Pi.sub_apply, topEq_44 top bot hinj, topEq_53 top bot hinj]
  exact (completionEqLeSize (hI β) i).2.1.trans (completionEqLeSize (hI β) i).2.2.2.symm
end ArithAllDegreesFormCond_67
open ArithAllDegreesFormCond_67
/-- 用归纳法证明条件 ArithAllDegreesFormCond_67。 -/ theorem topBot_15 : ArithAllDegreesFormCond_67 := by
  intro botAux_4 hFW shift6 iSupConstZero_3 hOW aevalSubalgebraCoe_3 dvdTrans_2 hCoeffAux_12 hNlt p _ _ W n ζ ξ κ hn hp2 hEx htraceAux hTr hSubMemIdeal hAMembership
  refine botAux_4 p W n ξ κ ζ hSubMemIdeal (hFW p W n ξ κ ζ hSubMemIdeal ?_)
  intro A σ B _ _ _ _ _ Z w a top bot k N s hU hF hinj hI hN hs
  classical
  have honeA : ∀ x : B × Fin n, ∃ c, SubmodZModMatrixBotData ξ κ Z w top bot N s a
      (subMembershipTop top bot a x.1 x.2 • arithmeticAllDegreesForm_8 (top x.1) (bot x.1) x.2) c := by
    rintro ⟨β, j⟩
    have hNeA : top β ≠ bot β := fun h => Sum.inl_ne_inr (@hinj (.inl β) (.inr β) h)
    obtain ⟨c, hc⟩ := dvdTrans_2 hNlt p W n ζ ξ κ hn hp2 hEx htraceAux hTr hSubMemIdeal
      (aevalSubalgebraCoe_3 hNlt hCoeffAux_12 p W n ζ ξ κ hn hp2 hEx htraceAux hTr hSubMemIdeal hAMembership) Z w (top β) (bot β) j
      (insert ((s.coeff 0 : ResGeo.PFC p)) (Finset.univ.image fun v => ((N v : WittVectorSubfieldCarrier p).coeff 0 : ResGeo.PFC p)))
      hNeA hU hF
    exact ⟨_, hOW p W n ξ κ ζ hSubMemIdeal Z w top bot k N s a β j _ c hU hF hinj hI hc⟩
  choose c hc using honeA
  have hsum : ∀ S : Finset (B × Fin n), ∃ d, SubmodZModMatrixBotData ξ κ Z w top bot N s a
      (∑ x ∈ S, subMembershipTop top bot a x.1 x.2 • arithmeticAllDegreesForm_8 (top x.1) (bot x.1) x.2 + (a - addEqMin top bot a)) d := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty, zero_add]
      exact ⟨_, iSupConstZero_3 p W n ξ κ ζ hSubMemIdeal Z w top bot k N s a _ hU hF hinj (topEq_45 top bot hinj a hI)⟩
    | insert x S hx ih =>
      obtain ⟨d, hd⟩ := ih
      rw [Finset.sum_insert hx, add_assoc]
      exact ⟨_, shift6 p W n ξ κ ζ hSubMemIdeal Z w top bot k N s a _ _ _ _ hU hF hinj hN (hc x) hd⟩
  obtain ⟨d, hd⟩ := hsum Finset.univ
  rw [← addEqMin, add_tsub_cancel_of_le (topLeA top bot hinj a hI)] at hd
  exact ⟨d, hd⟩
end Arithmetic.AllDegreesForm.ModuleRealization.SaturatedFil
end
end

section -- P.M81831
open Filter
open scoped NNReal BigOperators OnePoint
noncomputable section
open APF APF.Ultralimits RMA APF.PPM APF.ResGeo
open APF APF.Ultralimits RMA APF.PPM APF.ResGeo
namespace Arithmetic.AllDegreesForm.ModuleRealization.SaturatedFil.AndCongrRightIffToNatFalseTheory
section truncSum
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResGeo.ResGG p} {n : ℕ} {ζ : BotCases W n} {ξ : SubmodZModCarrier W n}
  {κ : ℝ} {A : Type} [Fintype A] [DecidableEq A] (Z : A → MSS → ZMod (p ^ n)) (α γ : A) (j : Fin n)
/-- 以 fun x => if x.2 then Z γ else Z α 定义此量。 -/ def submodZMod_81 : Unit × Bool → MSS → ZMod (p ^ n) := fun x => if x.2 then Z γ else Z α
variable {Z α γ j}
omit [Fact p.Prime] in
/-- 逐点验证LocU的等式。 -/ theorem submodZModGt_10 (hZImpl : LocU (fun ω α => Z α ω)) (h : α ≠ γ) :
    LocU (fun ω x => submodZMod_81 Z α γ x ω) := by
  let f : (A → ZMod (p ^ n)) →+ (Unit × Bool → ZMod (p ^ n)) := AddMonoidHom.pi fun x => Pi.evalAddMonoidHom (fun _ : A => ZMod (p ^ n)) (if x.2 then γ else α)
  have hf : Function.Surjective f := fun c =>
    ⟨fun a => if a = α then c ((), false) else c ((), true), by
      funext x
      rcases x with ⟨⟨⟩, b⟩
      cases b <;> simp [f, Ne.symm h]⟩
  convert hZImpl.comp (cardEqSubtype f hf) using 1
  funext ω x
  rcases x with ⟨⟨⟩, b⟩
  cases b <;> simp [f, submodZMod_81]
omit [NeZero p] in
/-- 分情况证明关于维特向量的断言。 -/
theorem matrixAux_409 (h : α ≠ γ) (z : WittVectorSubfieldCarrier p) : IsFrame (matrixAux_163 α γ z (1 : Matrix A A (WittVectorSubfieldCarrier p))) := by
  have e : (fun a l => ((matrixAux_163 α γ z (1 : Matrix A A (WittVectorSubfieldCarrier p))) a l).coeff 0) = Matrix.transvection α γ (z.coeff 0) := by
    funext a l
    simp only [matrixAux_163, matrixAux_83, Matrix.transvection, Finset.univ_unique, Finset.sum_singleton]
    rw [← WittVector.constantCoeff_apply]
    simp only [Matrix.one_apply, Matrix.single_apply, Matrix.add_apply]
    rw [map_add]
    split_ifs <;> simp_all [WittVector.constantCoeff_apply]
  unfold IsFrame
  rw [e]
  apply Matrix.linearIndependent_rows_of_det_ne_zero
  change (Matrix.transvection α γ (z.coeff 0)).det ≠ 0
  rw [Matrix.det_transvection_of_ne _ _ h]
  exact one_ne_zero
/-- 根据条件分段定义 arithmeticAllDegreesForm_47。 -/
def arithmeticAllDegreesForm_47 (γ : A) (j : Fin n) : A × Fin n → ℝ≥0 := fun x => if x.1 = γ ∧ (x.2 : ℕ) + 1 = j then 1 else 0
omit [NeZero p] in
/-- 分情况证明关于维特向量的断言。 -/ theorem matrixAux_136 : IsFrame (1 : Matrix A A (WittVectorSubfieldCarrier p)) := by
  have e : (fun a l => ((1 : Matrix A A (WittVectorSubfieldCarrier p)) a l).coeff 0) = (1 : Matrix A A (PFC p)) := by
    funext a l
    simp only [Matrix.one_apply]
    split_ifs <;> simp
  unfold IsFrame
  rw [e]
  exact Matrix.linearIndependent_rows_of_det_ne_zero (by rw [Matrix.det_one]; exact one_ne_zero)
omit [NeZero p] in
/-- 改写后证明 IsFrame (matrixAux_177 () z)。 -/ theorem linearIndependentUniqueIff (z : WittVectorSubfieldCarrier p) : IsFrame (matrixAux_177 () z) := by
  unfold IsFrame
  rw [linearIndependent_unique_iff]
  intro e
  have := congrFun e ((), false)
  simp [matrixAux_177] at this
omit [Fintype A] in
/-- 求出 arithmeticAllDegreesForm_8 α γ j 的等价表达式。 -/
theorem singleEq_80 : arithmeticAllDegreesForm_8 α γ j = Pi.single (α, j) 1 + arithmeticAllDegreesForm_47 γ j := by
  funext x
  rcases x with ⟨a, i⟩
  simp only [arithmeticAllDegreesForm_8, arithmeticAllDegreesForm_47, Pi.add_apply, Pi.single_apply, Prod.mk.injEq]
  by_cases h1 : a = α ∧ i = j
  · obtain ⟨rfl, rfl⟩ := h1
    simp
  · simp only [h1, ↓reduceIte, zero_add]
/-- 分情况证明ξ的等式。 -/ theorem submodZModEq_13 (fr : BaseSubmodZModBotData ζ ξ κ) (hZImpl : LocU (fun ω α => Z α ω)) (h : α ≠ γ) (z : WittVectorSubfieldCarrier p) :
    ξ Z (matrixAux_163 α γ z 1) (arithmeticAllDegreesForm_8 α γ j) =
      (APF.RMA.box (ξ (submodZMod_81 Z α γ) (matrixAux_177 () z) (Pi.single ((), j) 1)) (ξ Z 1 (arithmeticAllDegreesForm_47 γ j))) := by
  have hw := matrixAux_409 h z
  rw [singleEq_80, fr.add _ _ _ _ hZImpl hw]
  let hInjectiveEq_3 : Unit ↪ A := ⟨fun _ => α, fun _ _ _ => rfl⟩
  let rootChainTop : Unit ↪ A := ⟨fun _ => γ, fun _ _ _ => rfl⟩
  have hConstantCoeffApply_2 : ∀ u, hInjectiveEq_3 u = α := fun _ => rfl
  have hMemFilterEq_8 : ∀ u, rootChainTop u = γ := fun _ => rfl
  have s1 := fr.sub Z (matrixAux_163 α γ z 1) hInjectiveEq_3 (Pi.single (α, j) 1) hZImpl hw fun q hq => by
    simp only [Pi.single_apply]
    exact ite_eq_right_iff.2 fun e => absurd ⟨(), by rw [e]; rfl⟩ hq
  have s2 := fr.sub Z (matrixAux_163 α γ z 1) rootChainTop (arithmeticAllDegreesForm_47 γ j) hZImpl hw fun q hq => by
    simp only [arithmeticAllDegreesForm_47]
    exact ite_eq_right_iff.2 fun e => absurd ⟨(), e.1.symm⟩ hq
  have s3A := fr.sub Z 1 rootChainTop (arithmeticAllDegreesForm_47 γ j) hZImpl matrixAux_136 fun q hq => by
    simp only [arithmeticAllDegreesForm_47]
    exact ite_eq_right_iff.2 fun e => absurd ⟨(), e.1.symm⟩ hq
  let L : Matrix (Unit × Bool) A ℤ := fun x a => if a = (if x.2 then γ else α) then 1 else 0
  have hL : submodZMod_81 Z α γ = fun x ω => ∑ β, (L x β : ZMod (p ^ n)) * Z β ω := by
    funext x ω
    rcases x with ⟨_, b⟩
    cases b <;> simp [L, submodZMod_81]
  have pl := fr.pull Z L (matrixAux_177 () z) (Pi.single ((), j) 1) hZImpl (by
    convert submodZModGt_10 hZImpl h using 3 with ω x
    exact (congrFun (congrFun hL x) ω).symm) (linearIndependentUniqueIff z)
  rw [← hL] at pl
  rw [s1, s2, s3A, pl]
  congr 1
  · congr 1
    · funext u l
      simp [hConstantCoeffApply_2, matrixAux_163, matrixAux_83, matrixAux_177, Matrix.mul_apply, L, Fintype.sum_prod_type, Matrix.one_apply, Matrix.map]
      by_cases hl : l = α
      · simp [hl, h, Ne.symm h]
      · by_cases hg : l = γ
        · simp [hg, h, Ne.symm h]
        · simp [hl, hg, Ne.symm hl, Ne.symm hg]
    · funext q
      rcases q with ⟨⟨⟩, i⟩
      simp [hConstantCoeffApply_2, Pi.single_apply]
  · congr 1
    funext u l
    simp [hMemFilterEq_8, matrixAux_163, matrixAux_83, Matrix.one_apply, h]
omit [Fintype A] in
/-- 分情况证明和的比较关系。 -/ theorem subMembershipBound_10 (h : α ≠ γ) (m : ℕ) :
    Ultralimits.subMemL (fun i => arithmeticAllDegreesForm_8 α γ j (α, i)) (m + 1) ≤ Ultralimits.subMemL (fun i => arithmeticAllDegreesForm_8 α γ j (γ, i)) m := by
  have hα : ∀ i, arithmeticAllDegreesForm_8 α γ j (α, i) = if i = j then 1 else 0 := fun i => by simp [arithmeticAllDegreesForm_8, h]
  have hγ : ∀ i, arithmeticAllDegreesForm_8 α γ j (γ, i) = if (i : ℕ) + 1 = j then 1 else 0 := fun i => by
    simp [arithmeticAllDegreesForm_8, Ne.symm h]
  unfold Ultralimits.subMemL
  simp only [hα, hγ]
  by_cases hm : m + 1 ≤ (j : ℕ)
  · rw [Finset.sum_eq_single j (fun i _ hi => by simp [hi]) (by simp)]
    simp only [hm, ↓reduceIte]
    have hj : (j : ℕ) - 1 < n := by omega
    refine le_trans ?_ (Finset.single_le_sum (f := fun i : Fin n => if m ≤ (i : ℕ) then
      (if (i : ℕ) + 1 = j then (1 : ℝ≥0) else 0) else 0) (fun _ _ => zero_le) (Finset.mem_univ ⟨(j : ℕ) - 1, hj⟩))
    simp only
    simp only [show m ≤ (j : ℕ) - 1 by omega, show (j : ℕ) - 1 + 1 = j by omega, ↓reduceIte, le_refl]
  · rw [Finset.sum_eq_zero fun i _ => ?_]
    · exact zero_le
    by_cases hi : i = j
    · subst hi
      simp [hm]
    · simp [hi]
/-- 分情况证明维特向量的等式。 -/ theorem wittVectorEq_47 (fr : BaseSubmodZModBotData ζ ξ κ) (hZImpl : LocU (fun ω α => Z α ω)) (h : α ≠ γ) (z : WittVectorSubfieldCarrier p) :
    ξ Z (matrixAux_163 α γ z 1) (arithmeticAllDegreesForm_8 α γ j) =
      ξ Z (matrixAux_163 α γ (WittVector.teichmuller p (z.coeff 0)) 1) (arithmeticAllDegreesForm_8 α γ j) := by
  set t := WittVector.teichmuller p (z.coeff 0)
  have hkerAux : z - t ∈ RingHom.ker (WittVector.constantCoeff (p := p) (R := PFC p)) := by
    rw [RingHom.mem_ker, map_sub, WittVector.constantCoeff_apply, WittVector.constantCoeff_apply]
    simp [t]
  rw [WittVector.ker_constantCoeff, Ideal.mem_span_singleton'] at hkerAux
  obtain ⟨χ, hχ⟩ := hkerAux
  have e : matrixAux_163 α γ z (1 : Matrix A A (WittVectorSubfieldCarrier p)) = (matrixAux_163 α γ t (1 : Matrix A A (WittVectorSubfieldCarrier p))).updateRow α
      (matrixAux_163 α γ t (1 : Matrix A A (WittVectorSubfieldCarrier p)) α + ((p : WittVectorSubfieldCarrier p) ^ 1 * χ) • matrixAux_163 α γ t 1 γ) := by
    funext a l
    by_cases ha : a = α
    · subst ha
      simp [matrixAux_163, matrixAux_83, Matrix.updateRow_self, Matrix.one_apply, h]
      have hz : z = t + (p : WittVectorSubfieldCarrier p) * χ := by linear_combination (-1 : WittVectorSubfieldCarrier p) * hχ
      rw [hz]
      split_ifs <;> ring
    · simp [matrixAux_163, matrixAux_83, Matrix.updateRow_ne ha, Ne.symm ha]
  rw [e, fr.mvPDvdEval Z _ _ α γ 1 χ h hZImpl (matrixAux_409 h t) (subMembershipBound_10 h)]
/-- 逐点验证左端表达式等于 ξ Z 1 (Pi.single (a, i) 1)。 -/ theorem single23 (fr : BaseSubmodZModBotData ζ ξ κ) (hZImpl : LocU (fun ω α => Z α ω)) (a : A) (i : Fin n) :
    ζ (fun _ : Unit => Z a) (Pi.single ((), i) 1) = ξ Z 1 (Pi.single (a, i) 1) := by
  have hu : LocU (fun ω (_ : Unit) => Z a ω) := hZImpl.comp (cardEqSubtype (AddMonoidHom.pi fun _ : Unit => Pi.evalAddMonoidHom (fun _ : A => ZMod (p ^ n)) a)
      fun c => ⟨fun _ => c (), rfl⟩)
  let L : Matrix Unit A ℤ := fun _ l => if l = a then 1 else 0
  have hL : (fun (_ : Unit) ω => Z a ω) = fun u ω => ∑ β, (L u β : ZMod (p ^ n)) * Z β ω := by
    funext u ω
    simp [L]
  let ia : Unit ↪ A := ⟨fun _ => a, fun _ _ _ => rfl⟩
  have hia : ∀ u, ia u = a := fun _ => rfl
  have constantCoeffEqAdd := fr.sub Z 1 ia (Pi.single (a, i) 1) hZImpl matrixAux_136 fun q hq => by
    simp only [Pi.single_apply]
    exact ite_eq_right_iff.2 fun e => absurd ⟨(), by rw [e]; rfl⟩ hq
  have pl := fr.pull Z L 1 (Pi.single ((), i) 1) hZImpl (by
    convert hu using 3 with ω x
    exact (congrFun (congrFun hL x) ω).symm) matrixAux_136
  rw [← hL] at pl
  rw [← fr.base _ _ hu, pl, constantCoeffEqAdd]
  congr 1
  · funext u l
    simp [hia, Matrix.one_apply, L, Matrix.map, eq_comm]
  · funext q
    rcases q with ⟨⟨⟩, k⟩
    simp [hia, Pi.single_apply]
/-- 以 arithmeticAllDegreesForm_8 γ α j 定义此量。 -/ def arithmeticAllDegreesForm_57 (α γ : A) (j : Fin n) : A × Fin n → ℝ≥0 := arithmeticAllDegreesForm_8 γ α j
omit [Fintype A] in
/-- 逐点验证 arithmeticAllDegreesForm_47 a j = 0。 -/ theorem valueEqZero_788 (a : A) (hj : (j : ℕ) = 0) : arithmeticAllDegreesForm_47 a j = 0 := by
  funext x
  simp [arithmeticAllDegreesForm_47, hj]
omit [Fintype A] in
/-- 求出 arithmeticAllDegreesForm_47 a j 的等价表达式。 -/ theorem singleEq_74 (a : A) {k : ℕ} (hk : (j : ℕ) = k + 1) :
    arithmeticAllDegreesForm_47 a j = Pi.single (a, ⟨k, by omega⟩) 1 := by
  funext x
  rcases x with ⟨l, i⟩
  simp only [arithmeticAllDegreesForm_47, Pi.single_apply, Prod.mk.injEq, Fin.ext_iff, hk]
  congr 1
  simp only [eq_iff_iff, and_congr_right_iff]
  intro
  omega
/-- 改写后证明 ξ Z 1 (0 : A × Fin n → ℝ≥0) = 0。 -/
theorem valueEqZero_726 (fr : BaseSubmodZModBotData ζ ξ κ) (hZImpl : LocU (fun ω α => Z α ω)) : ξ Z 1 (0 : A × Fin n → ℝ≥0) = 0 := by
  have := fr.smul Z 1 0 (0 : A × Fin n → ℝ≥0) hZImpl matrixAux_136
  rwa [zero_smul, RMA.valEqZero3] at this
/-- 用和式定义 arithmeticAllDegreesForm_53。 -/ def arithmeticAllDegreesForm_53 (κ : ℝ) (a b : A × Fin n → ℝ≥0) : ℝ := ∑ x, ∑ y, (a x : ℝ) * cardEqT A n κ x y * b y
/-- 求出 arithmeticAllDegreesForm_53 κ (a + a') c 的等价表达式。 -/
theorem addEq_510 (a a' c : A × Fin n → ℝ≥0) : arithmeticAllDegreesForm_53 κ (a + a') c = arithmeticAllDegreesForm_53 κ a c + arithmeticAllDegreesForm_53 κ a' c := by
  simp only [arithmeticAllDegreesForm_53, Pi.add_apply, NNReal.coe_add, add_mul, Finset.sum_add_distrib]
/-- 求出 arithmeticAllDegreesForm_53 κ a (c + c') 的等价表达式。 -/
theorem addEq_478 (a c c' : A × Fin n → ℝ≥0) : arithmeticAllDegreesForm_53 κ a (c + c') = arithmeticAllDegreesForm_53 κ a c + arithmeticAllDegreesForm_53 κ a c' := by
  simp only [arithmeticAllDegreesForm_53, Pi.add_apply, NNReal.coe_add, mul_add, Finset.sum_add_distrib]
/-- 化简后得到 arithmeticAllDegreesForm_53 κ 0 c = 0。 -/
theorem valueEqZero_717 (c : A × Fin n → ℝ≥0) : arithmeticAllDegreesForm_53 κ 0 c = 0 := by simp [arithmeticAllDegreesForm_53]
/-- 化简后得到 arithmeticAllDegreesForm_53 κ a 0 = 0。 -/
theorem valueEqZero_531 (a : A × Fin n → ℝ≥0) : arithmeticAllDegreesForm_53 κ a 0 = 0 := by simp [arithmeticAllDegreesForm_53]
/-- 化简后得到左端表达式等于 cardEqT A n κ x y。 -/
theorem singleEq_100 (x y : A × Fin n) : arithmeticAllDegreesForm_53 κ (Pi.single x 1) (Pi.single y 1) = cardEqT A n κ x y := by
  simp only [arithmeticAllDegreesForm_53, Pi.single_apply, apply_ite NNReal.toReal, NNReal.coe_one, NNReal.coe_zero, ite_mul, one_mul,
    zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
/-- 分情况证明半径的等式。 -/ theorem matrixEq_266 (fr : BaseSubmodZModBotData ζ ξ κ) (hZImpl : LocU (fun ω α => Z α ω)) (h : α ≠ γ) :
    cPair (ξ Z 1 (Pi.single (α, j) 1)) (ξ Z 1 (arithmeticAllDegreesForm_8 α γ j)) = ((j : ℕ) + 1) * κ ∧
    cPair (ξ Z 1 (Pi.single (α, j) 1)) (ξ Z 1 (arithmeticAllDegreesForm_57 α γ j)) = (j : ℕ) * κ ∧
    radius (ξ Z 1 (arithmeticAllDegreesForm_8 α γ j)) ^ 2 = (2 * (j : ℕ) + 1) * κ := by
  rw [← matEqPow, fr.gram _ _ _ _ hZImpl matrixAux_136, fr.gram _ _ _ _ hZImpl matrixAux_136, fr.gram _ _ _ _ hZImpl matrixAux_136]
  change arithmeticAllDegreesForm_53 κ _ _ = _ ∧ arithmeticAllDegreesForm_53 κ _ _ = _ ∧ arithmeticAllDegreesForm_53 κ _ _ = _
  rw [arithmeticAllDegreesForm_57, singleEq_80, singleEq_80]
  simp only [addEq_510, addEq_478, singleEq_100]
  by_cases hj : (j : ℕ) = 0
  · simp only [valueEqZero_788 _ hj, valueEqZero_717, valueEqZero_531, cardEqT, hj]
    simp [h]
  · obtain ⟨k, hk⟩ : ∃ k, (j : ℕ) = k + 1 := ⟨(j : ℕ) - 1, by omega⟩
    simp only [singleEq_74 _ hk, singleEq_100, cardEqT, hk]
    simp [h, Ne.symm h]
    ring
/-- 根据条件分段定义 matrixAux_560。 -/
def matrixAux_560 (α γ : A) : Matrix Bool A (WittVectorSubfieldCarrier p) := fun b l => (1 : Matrix A A (WittVectorSubfieldCarrier p)) (if b then γ else α) l
/-- 根据条件分段定义 simpAllAux。 -/ def simpAllAux (h : α ≠ γ) : Bool ↪ A :=
  ⟨fun b => if b then γ else α, fun b b' e => by cases b <;> cases b' <;> simp_all [Ne.symm h]⟩
omit [Fintype A] [DecidableEq A] in
/-- 由定义直接得到 simpAllAux h b = if b then γ else α。 -/ theorem simpAllEq (h : α ≠ γ) (b : Bool) : simpAllAux h b = if b then γ else α := rfl
omit [NeZero p] [Fintype A] in
/-- 求出 matrixAux_190 z (matrixAux_560 α γ) 的等价表达式。 -/ theorem matrixEq_737 (h : α ≠ γ) (z : WittVectorSubfieldCarrier p) :
    matrixAux_190 z (matrixAux_560 α γ) = (matrixAux_163 α γ z (1 : Matrix A A (WittVectorSubfieldCarrier p))).submatrix (simpAllAux h) id := by
  funext b l
  cases b <;> simp [matrixAux_190, matrixAux_163, matrixAux_83, matrixAux_560, simpAllEq, Matrix.one_apply, h]
omit [NeZero p] in
/-- 改写后证明关于IsFrame的断言。 -/ theorem matrixAux_297 (h : α ≠ γ) (z : WittVectorSubfieldCarrier p) : IsFrame (matrixAux_190 z (matrixAux_560 α γ)) := by
  rw [matrixEq_737 h]
  exact (matrixAux_409 h z).comp _ (simpAllAux h).injective
/-- 逐点验证ξ的等式。 -/ theorem matrixEq_616 (fr : BaseSubmodZModBotData ζ ξ κ) (hZImpl : LocU (fun ω α => Z α ω)) (h : α ≠ γ) (z : WittVectorSubfieldCarrier p) :
    ξ Z (matrixAux_163 α γ z 1) (arithmeticAllDegreesForm_8 α γ j) = ξ Z (matrixAux_190 z (matrixAux_560 α γ)) (arithmeticAllDegreesForm_4 j) := by
  rw [fr.sub Z _ (simpAllAux h) _ hZImpl (matrixAux_409 h z) fun q hq => ?_, matrixEq_737 h]
  · congr 1
    funext q
    rcases q with ⟨b, i⟩
    cases b <;> simp [arithmeticAllDegreesForm_8, arithmeticAllDegreesForm_4, simpAllEq, h, Ne.symm h]
  · have hα : q.1 ≠ α := fun e => hq ⟨false, by simp [simpAllEq, e]⟩
    have hγ : q.1 ≠ γ := fun e => hq ⟨true, by simp [simpAllEq, e]⟩
    simp [arithmeticAllDegreesForm_8, hα, hγ]
/-- 用线性估计证明左端表达式等于 2 * (j : ℕ) * κ。 -/
theorem matrixEqMul_33 (fr : BaseSubmodZModBotData ζ ξ κ) (hZImpl : LocU (fun ω α => Z α ω)) (h : α ≠ γ) {a b : PFC p} (hab : a ≠ b) :
    cPair (ξ Z (matrixAux_163 α γ (WittVector.teichmuller p a) 1) (arithmeticAllDegreesForm_8 α γ j))
      (ξ Z (matrixAux_163 α γ (WittVector.teichmuller p b) 1) (arithmeticAllDegreesForm_8 α γ j)) = 2 * (j : ℕ) * κ := by
  rw [matrixEq_616 fr hZImpl h, matrixEq_616 fr hZImpl h]
  set ta := WittVector.teichmuller p a
  set tb := WittVector.teichmuller p b
  have hu : IsUnit (ta - tb) := by
    refine WittVector.isUnit_of_coeff_zero_ne_zero _ ?_
    rw [← WittVector.constantCoeff_apply, map_sub, WittVector.constantCoeff_apply, WittVector.constantCoeff_apply]
    simpa [ta, tb, sub_eq_zero] using hab
  have hw : IsFrame (matrixAux_560 α γ : Matrix Bool A (WittVectorSubfieldCarrier p)) := matrixAux_136.comp _ (simpAllAux h).injective
  have P := isUnitNeg p W n ζ ξ κ fr Z (matrixAux_560 α γ) j ta tb ta hZImpl hw hu
  obtain ⟨G₁, G₂, -⟩ := keyMatrix p W n ζ ξ κ fr Z (matrixAux_190 ta (matrixAux_560 α γ)) j hZImpl (matrixAux_297 h ta)
  have box := ZeroSpace.mat31 (ξ Z (matrixAux_190 ta (matrixAux_560 α γ)) (arithmeticAllDegreesForm_4 j))
    (ξ Z (matrixAux_190 tb (matrixAux_560 α γ)) (arithmeticAllDegreesForm_4 j))
  rw [P, G₂, G₁] at box
  linarith
omit [Fintype A] in
/-- 分情况证明差的等式。 -/ theorem subEq_57 (h : α ≠ γ) :
    eNNRealLeMetric n κ (fun i => arithmeticAllDegreesForm_8 α γ j (α, i)) - eNNRealLeMetric n κ (fun i => arithmeticAllDegreesForm_8 α γ j (γ, i)) = κ := by
  have hα : ∀ i, arithmeticAllDegreesForm_8 α γ j (α, i) = if i = j then 1 else 0 := fun i => by simp [arithmeticAllDegreesForm_8, h]
  have hγ : ∀ i, arithmeticAllDegreesForm_8 α γ j (γ, i) = if (i : ℕ) + 1 = j then 1 else 0 := fun i => by
    simp [arithmeticAllDegreesForm_8, Ne.symm h]
  simp only [Ultralimits.eNNRealLeMetric, hα, hγ]
  rw [Finset.sum_eq_single j (fun i _ hi => by simp [hi]) (by simp)]
  by_cases hj : (j : ℕ) = 0
  · rw [Finset.sum_eq_zero fun i _ => by simp; omega]
    simp [hj]
  · have hj' : (j : ℕ) - 1 < n := by omega
    rw [Finset.sum_eq_single ⟨(j : ℕ) - 1, hj'⟩ (fun i _ hi => by
      have hNeA : ¬((i : ℕ) + 1 = j) := fun e => hi (Fin.ext (by simp; omega))
      simp [hNeA]) (by simp)]
    have e1 : (((⟨(j : ℕ) - 1, hj'⟩ : Fin n) : ℕ) + 1 = (j : ℕ)) := by simp only; omega
    simp only [e1, ↓reduceIte]
    have e2 : ((((⟨(j : ℕ) - 1, hj'⟩ : Fin n) : ℕ) : ℝ) + 1) = (j : ℕ) := by exact_mod_cast e1
    rw [e2]
    simp
    ring
variable (b : SmModules ζ κ (fun _ : Unit => (j : ℕ)) (submodZMod_81 Z α γ))
/-- 分情况证明模整数环的等式。 -/ theorem isHomogEqSide (fr : BaseSubmodZModBotData ζ ξ κ) (hZImpl : LocU (fun ω α => Z α ω)) (side : Bool) :
    isHomA (b.logAbs ()) ((b.X ()).ζ (eval2 ((p : ZMod (p ^ ((j : ℕ) + 1))) • bVec side.toNat))) =
      ξ Z 1 (arithmeticAllDegreesForm_47 (if side then γ else α) j) := by
  by_cases hj : (j : ℕ) = 0
  · have hp0 : (p : ZMod (p ^ ((j : ℕ) + 1))) = 0 := by
      rw [hj, zero_add, pow_one]
      exact ZMod.natCast_self p
    rw [hp0, zero_smul, show eval2 (0 : VecPow p _) = ⊥ from Submodule.span_singleton_eq_bot.2 rfl, (b.X ()).bGt.bot, valueEqZero_788 _ hj,
      valueEqZero_726 fr hZImpl]
    exact FMS.coneEqZero _ _
  · obtain ⟨k, hk⟩ : ∃ k, (j : ℕ) = k + 1 := ⟨(j : ℕ) - 1, by omega⟩
    have hknAux : k < n := by omega
    have hln : ∀ a : VecPow p (j : ℕ), eval2 ((p : ZMod (p ^ ((j : ℕ) + 1))) • a) = isHomMap a ((⟨k, hknAux⟩ : Fin n) + 1) := by
      intro a
      simp only [PPM.isHomMap, eval2]
      congr 2
      rw [show (j : ℕ) + 1 - ((k : ℕ) + 1) = 1 by omega, pow_one]
    rw [hln, singleEq_74 _ hk]
    cases side
    · have e := b.zMod_27 () 0 ⟨k, hknAux⟩ (by simp; omega)
      simp only [lowDigits, ZMod.val_zero, Nat.cast_zero, zero_smul, add_zero] at e
      refine e.trans ?_
      exact single23 fr hZImpl α _
    · have e := b.pairA () ⟨k, hknAux⟩ (by simp; omega)
      refine e.trans ?_
      exact single23 fr hZImpl γ _
/-- 证明左端表达式等于 ξ Z 1 (arithmeticAllDegreesForm_47 γ j)。 -/ theorem isHomogEq_5 (fr : BaseSubmodZModBotData ζ ξ κ) (hZImpl : LocU (fun ω α => Z α ω)) :
    isHomA (b.logAbs ()) ((b.X ()).ζ (eval2 ((p : ZMod (p ^ ((j : ℕ) + 1))) • bVec 1))) = ξ Z 1 (arithmeticAllDegreesForm_47 γ j) :=
  isHomogEqSide b fr hZImpl true
/-- 逐步推得左端表达式等于 ξ Z 1 (Pi.single (α, j) 1)。 -/ theorem isHomogEqSingle (fr : BaseSubmodZModBotData ζ ξ κ) (hZImpl : LocU (fun ω α => Z α ω)) :
    isHomA (b.logAbs ()) ((b.X ()).ζ (eval2 (bVec 0))) = ξ Z 1 (Pi.single (α, j) 1) := by
  have e := b.zMod_27 () 0 j le_rfl
  simp only [lowDigits, ZMod.val_zero, Nat.cast_zero, zero_smul, add_zero] at e
  have hln : eval2 (bVec 0 : VecPow p (j : ℕ)) = PPM.isHomMap (bVec 0) ((j : ℕ) + 1) := by
    simp [PPM.isHomMap, eval2]
  rw [hln]
  exact e.trans (single23 fr hZImpl α j)
/-- 改写后证明左端表达式等于 ξ Z 1 (arithmeticAllDegreesForm_57 α γ j)。 -/ theorem isHomogEq_6 (fr : BaseSubmodZModBotData ζ ξ κ) (hZImpl : LocU (fun ω α => Z α ω)) :
    isHomA (b.logAbs ()) (APF.RMA.box ((b.X ()).ζ (eval2 (bVec 1))) ((b.X ()).ζ (eval2 ((p : ZMod (p ^ ((j : ℕ) + 1))) • bVec 0)))) =
      ξ Z 1 (arithmeticAllDegreesForm_57 α γ j) := by
  rw [isHomA, FMS.coneE]
  have e := b.pairA () j le_rfl
  have hln : eval2 (bVec 1 : VecPow p (j : ℕ)) = PPM.isHomMap (bVec 1) ((j : ℕ) + 1) := by
    simp [PPM.isHomMap, eval2]
  rw [hln, e, show ζ (fun _ : Unit => submodZMod_81 Z α γ ((), true)) (Pi.single ((), j) 1) = ξ Z 1 (Pi.single (γ, j) 1)
    from single23 fr hZImpl γ j]
  have low := isHomogEqSide b fr hZImpl false
  simp only [Bool.toNat_false, Bool.false_eq_true, ite_false] at low
  rw [isHomA] at low
  rw [low, arithmeticAllDegreesForm_57, singleEq_80, fr.add _ _ _ _ hZImpl matrixAux_136]
end truncSum
end Arithmetic.AllDegreesForm.ModuleRealization.SaturatedFil.AndCongrRightIffToNatFalseTheory
end
end

section -- P.M39458
open Filter
open scoped NNReal BigOperators OnePoint
noncomputable section
open APF APF.Ultralimits RMA APF.PPM APF.ResGeo
namespace Arithmetic.AllDegreesForm.ModuleRealization.SaturatedFil.SubmodZModCond_23
variable {p : ℕ} [Fact p.Prime]
/-- 化简后得到 (c.hom φ (hφ Unit)).mat16 ≤ c.mat16。 -/
theorem actBound {M M' : FMS.{0} (PFC p)} {Λ : BinFm.Frobenius (PFC p)} (φ : M.toSMS.Hom M'.toSMS) (hφ : FMS.SubAppH φ)
    (c : BinFm.monEnd Λ M) : (c.hom φ (hφ Unit)).mat16 ≤ c.mat16 := MeasureTheory.lintegral_mono fun a => by
    simp only [BinFm.monEnd.hom, L2F.stepE2]
    exact BinFm.monEnd2.genSubmonoidEndLe _ _ _
/-- 用归纳法证明左端表达式等于 WittVector.teichmuller p (u ^ p ^ k)。 -/ theorem wittVectorEq_94 (k : ℕ) (u : PFC p) :
    (WittVector.frobenius)^[k] (WittVector.teichmuller p u) = WittVector.teichmuller p (u ^ p ^ k) := by
  induction k generalizing u with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    ext i
    rw [WittVector.coeff_frobenius_charP]
    rcases i with _ | i
    · rw [WittVector.teichmuller_coeff_zero, WittVector.teichmuller_coeff_zero, ← pow_mul, ← pow_succ]
    · rw [WittVector.teichmuller_coeff_pos _ _ _ i.succ_pos, WittVector.teichmuller_coeff_pos _ _ _ i.succ_pos, zero_pow (Fact.out : p.Prime).ne_zero]
/-- 改写后证明左端表达式等于 WittVector.teichmuller p t。 -/ theorem wittVectorEq_92 (k : ℕ) (t : PFC p) :
    (WittVector.frobenius)^[k] (WittVector.teichmuller p (subfieldAux_7 k t)) = WittVector.teichmuller p t := by
  rw [wittVectorEq_94, subfieldAux_7, ← iterateFrobenius_def, ← iterateFrobeniusEquiv_apply, RingEquiv.apply_symm_apply]
/-- 化简后得到 x = y。 -/ theorem yEq_6 (lim : PrimeSubfieldCond_2) {M : FMS.{0} (PFC p)} {x y : M.F} (h : AtTopCond_2 p (fun _ => x) y) :
    x = y := (lim p M fun _ => x).2.1 x y ⟨0, Eventually.of_forall fun _ => by simpa using SuccH.reflA x le_rfl⟩ h
end Arithmetic.AllDegreesForm.ModuleRealization.SaturatedFil.SubmodZModCond_23
namespace Arithmetic.AllDegreesForm.ModuleRealization.SaturatedFil
open SubmodZModCond_23 OmegaMulInvOfUnitTheory OmegaSpanSingletonSmulEqTheory AndCongrRightIffToNatFalseTheory
open Classical in
/-- 分情况证明条件 SubmodZModCond_23。 -/ theorem limRule_4 : SubmodZModCond_23 := by
  intro lim fixedFieldMemIcc p _ _ W n ζ ξ κ hn hp ex rule tr fr act A _ _ Z α γ j F hαγ hZImpl
  obtain ⟨b, hb⟩ := act (fun _ : Unit => (j : ℕ)) (fun _ => j.2) (submodZMod_81 Z α γ) (submodZModGt_10 hZImpl hαγ)
  set X := b.X ()
  have hX : SubmodSubfieldSubfieldCond_2 X := fixedFieldMemIcc p _ _ _ X hp
  have cardLeMinpoly : ((X.finsuppEqAdd 0).map (b.logAbs ())).up = isHomA (b.logAbs ()) (X.ζ (eval2 (bVec 0))) := by
    simp [MatMod.map, SFModules.algEqRk, PPM.isHomMap]
  have fibre : ∀ t : PFC p, isHomA (b.logAbs ()) (ValNegSingleton.wfDvdComap X 0 1 (t : OnePoint (PFC p))) =
      ξ Z (matrixAux_163 α γ (WittVector.teichmuller p t) 1) (arithmeticAllDegreesForm_8 α γ j) := by
    intro t
    rw [submodZModEq_13 fr hZImpl hαγ, ← isHomogEq_5 b fr hZImpl]
    obtain ⟨c₂, hc₂⟩ := hb () (WittVector.teichmuller p t)
    by_cases ht : t = 0
    · subst ht
      have h0 : isHomA (b.logAbs ()) (X.ζ (eval2 (bVec 0))) = ξ (submodZMod_81 Z α γ) (matrixAux_177 () (WittVector.teichmuller p 0)) (Pi.single ((), j) 1) := by
        refine yEq_6 lim ⟨c₂, hc₂.mono fun D hD => ?_⟩
        have := hD 0 (by rw [WittVector.teichmuller_zero]; exact Function.iterate_fixed (map_zero _) _)
        rwa [one35, map_one, one_smul, cardLeMinpoly] at this
      rw [subfieldEqAevalEq, isHomA, FMS.coneE, ← isHomA, ← isHomA, h0]
    · obtain ⟨c₁, hc₁⟩ := wittVectorGt_4 X hp hX (Units.mk0 t ht)
      refine (yEq_6 lim ⟨c₂ + c₁, (hc₂.and hc₁).mono fun D ⟨h₂, h₁⟩ => ?_⟩).symm
      have e₂ := (h₂ _ (wittVectorEq_92 (D + j) t)).symm.box (SuccH.reflA (isHomA (b.logAbs ())
        ((b.X ()).ζ (eval2 ((p : ZMod (p ^ ((j : ℕ) + 1))) • bVec 1)))) le_rfl)
      have e₁ := (isHomIff (b.logAbs ())).2 h₁
      rw [isHomA, FMS.coneE, ← isHomA, ← isHomA, isHomogEq_4, ← cardLeMinpoly] at e₁
      refine (e₂.trans e₁).mono (le_of_eq ?_)
      ring
  have submodEqZero_3 : matrixAux_163 α γ (WittVector.teichmuller p (0 : PFC p)) (1 : Matrix A A (WittVectorSubfieldCarrier p)) = 1 := by
    ext x l
    simp [matrixAux_163, matrixAux_83, WittVector.teichmuller_zero]
  have coeffEqEval : isHomA (b.logAbs ()) (ValNegSingleton.wfDvdComap X 0 1 ((0 : PFC p) : OnePoint (PFC p))) = ξ Z 1 (arithmeticAllDegreesForm_8 α γ j) := by
    rw [fibre, submodEqZero_3]
  have existsToHomUnitsRange : radius (OmegaSpanSingletonSmulEqTheory.evalEqMap X) = radius (ξ Z 1 (arithmeticAllDegreesForm_8 α γ j)) := by
    rw [← coeffEqEval, isHomA, distEqEq, ← OmegaSpanSingletonSmulEqTheory.star7, BinFm.monEnd.matMatEq]
  have hMatrixEq_32 : ∀ x y : (b.Ω ()).F, cPair x y = cPair (isHomA (b.logAbs ()) x) (isHomA (b.logAbs ()) y) := fun x y =>
    (FMS.mat43 _ _ x y).symm
  obtain ⟨g₁, g₂, g₃⟩ := matrixEq_266 (j := j) fr hZImpl hαγ
  have hsum : cPair (X.nlA 0).up (ValNegSingleton.wfDvdComap X 0 1 ((0 : PFC p) : OnePoint (PFC p))) +
      cPair (X.nlA 0).degEv (ValNegSingleton.wfDvdComap X 0 1 ∞) ≤ κ := by
    have topA : cPair (ValNegSingleton.wfDvdComap X 0 1 ∞) (X.nlA 0).up + cPair (ValNegSingleton.wfDvdComap X 0 1 ∞) (X.nlA 0).degEv ≤ 0 := by
      have := matBd (ValNegSingleton.wfDvdComap X 0 1 ∞) (X.nlA 0).up (X.nlA 0).degEv
      rwa [(X.nlA 0).topA, matEqZero] at this
    rw [matE (X.nlA 0).degEv, hMatrixEq_32, SFModules.aevalId2L, isHomogEqSingle b fr hZImpl, coeffEqEval, g₁]
    rw [matE, hMatrixEq_32 (X.nlA 0).up, SFModules.aevalId2L, isHomogEqSingle b fr hZImpl, aevalEqEq_35, isHomogEq_6 b fr hZImpl, g₂] at topA
    rw [aevalEqEq_35]
    linarith
  have hgen : ∃ a c : PFC p, a ≠ c ∧ a ≠ 0 ∧ a ≠ 1 ∧ c ≠ 0 ∧ c ≠ 1 ∧
      κ ≤ radius (OmegaSpanSingletonSmulEqTheory.evalEqMap X) ^ 2 - cPair (ValNegSingleton.wfDvdComap X 0 1 (a : PFC p)) (ValNegSingleton.wfDvdComap X 0 1 (c : PFC p)) := by
    obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset (PFC p))
    obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset ({0, 1, a} : Finset (PFC p))
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha hc
    refine ⟨a, c, Ne.symm hc.2.2, ha.1, ha.2, hc.1, hc.2.1, ?_⟩
    rw [hMatrixEq_32, fibre, fibre, matrixEqMul_33 fr hZImpl hαγ (Ne.symm hc.2.2), existsToHomUnitsRange, g₃]
    linarith
  obtain ⟨fin, dg, con⟩ := OmegaSpanSingletonSmulEqTheory.subfieldBound X (aevalEqEq_35 X) hsum hgen
  have hCastSuccEq := actBound (b.φ ()) (b.logAbs ()) (OmegaSpanSingletonSmulEqTheory.evalEqMap X)
  refine ⟨(OmegaSpanSingletonSmulEqTheory.evalEqMap X).hom (b.φ ()) (b.logAbs () Unit), ne_top_of_le_ne_top fin hCastSuccEq, ?_, ∅, Finset.disjoint_empty_left F,
    fun t _ t' ht' => ?_⟩
  · rw [subEq_57 hαγ]
    exact (ENNReal.toReal_mono fin hCastSuccEq).trans dg
  · have hf : ((OmegaSpanSingletonSmulEqTheory.evalEqMap X).hom (b.φ ()) (b.logAbs () Unit)).rHBd (t : OnePoint (PFC p)) =
        ξ Z (matrixAux_163 α γ t' 1) (arithmeticAllDegreesForm_8 α γ j) := by
      rw [BinFm.monEnd.app5, OmegaSpanSingletonSmulEqTheory.star7, ← isHomA, fibre, wittVectorEq_47 fr hZImpl hαγ t', ht']
    refine ⟨hf, ?_⟩
    have key : radius (OmegaSpanSingletonSmulEqTheory.evalEqMap X) ^ 2 ≤
        ((OmegaSpanSingletonSmulEqTheory.evalEqMap X).hom (b.φ ()) (b.logAbs () Unit)).intSubr t (((OmegaSpanSingletonSmulEqTheory.evalEqMap X).hom (b.φ ()) (b.logAbs () Unit)).rHBd t) := by
      rw [BinFm.monEnd.app5, BinFm.monEnd.monotoneZeroLeOneEq]
      exact con t
    rw [hf, existsToHomUnitsRange] at key
    exact key
end Arithmetic.AllDegreesForm.ModuleRealization.SaturatedFil
end
end

section -- P.M04329
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization
open APF APF.Ultralimits RMA APF.PPM Arithmetic.AllDegreesForm
open APF.ResGeo (PFC VecPow stabPow bVec ResGG DigMod Core)
/-- 用存在条件刻画与矩阵有关的性质。 -/ def LamSubmodCond_14 : Prop := PrimeNeZeroCond_3 fun {p} _ _ {W} _ S U lam m =>
  ∀ (o : ℕ), o < m + 1 → ∀ (ξ : SubmodZModCarrier W (m + 1)) (finIdx : SubmodZModCarrier W (o + 1)) (ι : ℕ ↪ ℕ)
    (Za : MSS → ZMod (p ^ (m + 1))), LamGamCond S U lam m ξ → LamGamCond S U lam o finIdx →
    (fun ω => ResGeo.lowDigits p (o + 1) (Za ω)) = isHomE ι (bVec 0 : VecPow p o) → (∃ I : Finset MAI, elimBind p m ι 1 ∉ I ∧ DependsOn Za (I : Set MAI)) →
    LocU (fun ω b => submodZMod_20 Za (isHomE ι (bVec 1 : VecPow p m)) 0 b ω) →
    (∃ N : MatMod W.M, MatrixSubfieldCond (S.gramEqDet (gam U) (m + 1)) ξ (submodZMod_20 Za (isHomE ι (bVec 1 : VecPow p m)) 0) true N ∧
      N.up = S.wittLow (gam U) lam ι (eval2 (bVec 1 : VecPow p m)) ∧ N.degEv = S.wittLow (gam U) lam ι (hyp (1 : stabPow p m) 1)) ∧
    ∃ N' : MatMod W.M, MatrixSubfieldCond (S.gramEqDet (gam U) (o + 1)) finIdx
        (fun b ω => ResGeo.lowDigits p (o + 1) (submodZMod_20 Za (isHomE ι (bVec 1 : VecPow p m)) 0 b ω)) false N' ∧
      N'.up = S.wittLow (gam U) lam ι (eval2 (bVec 0 : VecPow p o)) ∧ N'.degEv = S.wittLow (gam U) lam ι (hyp (1 : stabPow p o) 0)
/-- 要求满足 LamSubmodCond_14。 -/ def ArithAllDegreesFormCond_53 : Prop := PrimeNeZeroCond_7 → PrimeNeZeroCond_4 → LamSubmodCond_14
/-- 用存在条件刻画与维特向量有关的性质。 -/ def LamSubmodCond_13 : Prop := PrimeNeZeroCond_3 fun {p} _ _ {W} _ S U lam m =>
  ∀ (o : ℕ) (ho : o < m + 1) (ξ : SubmodZModCarrier W (m + 1)) (finIdx : SubmodZModCarrier W (o + 1)) (ι : ℕ ↪ ℕ)
    (Za : MSS → ZMod (p ^ (m + 1))) (c : ℕ) (t : PFC p), LamGamCond S U lam m ξ → LamGamCond S U lam o finIdx →
    (fun ω => ResGeo.lowDigits p (o + 1) (Za ω)) = isHomE ι (bVec 0 : VecPow p o) → (∃ I : Finset MAI, elimBind p m ι 1 ∉ I ∧ DependsOn Za (I : Set MAI)) →
    LocU (fun ω b => submodZMod_20 Za (isHomE ι (bVec 1 : VecPow p m)) 0 b ω) →
    finIdx (fun b ω => ResGeo.lowDigits p (o + 1) (submodZMod_20 Za (isHomE ι (bVec 1 : VecPow p m)) 0 b ω))
             (matrixFinrank ((p : WittVectorSubfieldCarrier p) ^ c * WittVector.teichmuller p t)) (Pi.single ((), Fin.last o) 1) =
      ξ (submodZMod_20 Za (isHomE ι (bVec 1 : VecPow p m)) 0) (matrixFinrank ((p : WittVectorSubfieldCarrier p) ^ c * WittVector.teichmuller p t))
        (Pi.single ((), ⟨o, ho⟩) 1)
/-- 要求满足 LamSubmodCond_13。 -/
def ArithAllDegreesFormCond_58 : Prop := PrimeSubfieldCond_2 → LamSubmodCond_9 → LamSubmodCond_14 → LamSubfieldCond_4 → LamSubmodCond_13
/-- 记录与矩阵有关的约束。 -/ def LamCond_12 : Prop := LamSubmodCond_13 → PrimeNeZeroCond_3 fun S U lam m => LamSubmodCond_2 S U lam m DerivationMatrixPosValData
end Arithmetic.AllDegreesForm.ModuleRealization
end
end

section -- P.M98892
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization
open APF APF.Ultralimits RMA APF.PPM Arithmetic.AllDegreesForm
open APF.ResGeo (PFC VecPow stabPow bVec ResGG DigMod Core)
namespace LamCond_12
variable {p : ℕ} [Fact p.Prime] [NeZero p]
/-- 根据条件分段定义 matrixAux_544。 -/ def matrixAux_544 {A : Type} [DecidableEq A] (a b : A) : Matrix Bool A ℤ :=
  Matrix.of fun β k => if k = (bif β then b else a) then 1 else 0
omit [Fact p.Prime] [NeZero p] in
/-- 逐点验证左端表达式等于 submodZMod_20 (Z a) (Z b) 0。 -/ theorem matrixEqSubmodZMod {A : Type} [Fintype A] [DecidableEq A] {n : ℕ} (Z : A → MSS → ZMod (p ^ n)) (a b : A) :
    (fun β ω => ∑ k, ((matrixAux_544 a b β k : ℤ) : ZMod (p ^ n)) * Z k ω) = submodZMod_20 (Z a) (Z b) 0 := by
  funext β ω
  cases β <;> simp [matrixAux_544, submodZMod_20]
omit [NeZero p] in
/-- 分情况证明维特向量的等式。 -/ theorem wEq_37 {A : Type} [Fintype A] [DecidableEq A] {a b : A} (hab : a ≠ b) (y : WittVectorSubfieldCarrier p)
    (w : Matrix Unit A (WittVectorSubfieldCarrier p)) (ha : w () a = 1) (hb : w () b = y) (h0 : ∀ k, k ≠ a → k ≠ b → w () k = 0) :
    matrixFinrank y * (matrixAux_544 a b).map (Int.cast : ℤ → WittVectorSubfieldCarrier p) = w := by
  ext u k
  obtain rfl : u = () := rfl
  by_cases hka : k = a
  · subst hka
    simp [Matrix.mul_apply, matrixFinrank, matrixAux_544, hab, ha]
  · by_cases hkbAux : k = b
    · subst hkbAux
      simp [Matrix.mul_apply, matrixFinrank, matrixAux_544, hka, hb]
    · simp [Matrix.mul_apply, matrixFinrank, matrixAux_544, hka, hkbAux, h0 k hka hkbAux]
omit [NeZero p] in
/-- 化简后得到 IsFrame (matrixFinrank y)。 -/ theorem matrixFinrank_2 (y : WittVectorSubfieldCarrier p) : IsFrame (matrixFinrank y) := by
  refine linearIndependent_unique_iff.2 fun h0 => ?_
  simpa [matrixFinrank] using congrFun h0 false
omit [Fact p.Prime] in
/-- 逐点验证LocU的等式。 -/ theorem submodZModGt_16 {A : Type} [Fintype A] [DecidableEq A] {n : ℕ} {Z : A → MSS → ZMod (p ^ n)}
    (hZImpl : LocU fun ω α => Z α ω) {a b : A} (hab : a ≠ b) : LocU fun ω β => submodZMod_20 (Z a) (Z b) 0 β ω := by
  have h := hZImpl.comp (ResGeo.cardEqSubtype (AddMonoidHom.pi fun β : Bool =>
    Pi.evalAddMonoidHom (fun _ : A => ZMod (p ^ n)) (bif β then b else a)) fun c =>
      ⟨fun k => if k = b then c true else if k = a then c false else 0, by
        funext β
        cases β <;> simp [hab]⟩)
  convert h using 1
  funext ω β
  cases β <;> simp [submodZMod_20]
/-- 用模整数环定义 zMod_45。 -/ def zMod_45 (o m : ℕ) (x : ZMod (p ^ (o + 1))) (v : ZMod (p ^ (m - o))) : ZMod (p ^ (m + 1)) :=
  ((x.val + p ^ (o + 1) * v.val : ℕ) : ZMod (p ^ (m + 1)))
omit [Fact p.Prime] in
/-- 逐步推得 x.val + p ^ (o + 1) * v.val < p ^ (m + 1)。 -/ theorem powStrictBound_33 {o m : ℕ} (h : o ≤ m) (x : ZMod (p ^ (o + 1))) (v : ZMod (p ^ (m - o))) :
    x.val + p ^ (o + 1) * v.val < p ^ (m + 1) := by
  have hx := ZMod.val_lt x
  have hvAux : v.val + 1 ≤ p ^ (m - o) := ZMod.val_lt v
  calc x.val + p ^ (o + 1) * v.val < p ^ (o + 1) * (v.val + 1) := by rw [mul_add, mul_one]; omega
    _ ≤ p ^ (o + 1) * p ^ (m - o) := Nat.mul_le_mul_left _ hvAux
    _ = p ^ (m + 1) := by rw [← pow_add]; congr 1; omega
omit [Fact p.Prime] in
/-- 求出 (zMod_45 o m x v).val 的等价表达式。 -/ theorem zModEqPow_7 {o m : ℕ} (h : o ≤ m) (x : ZMod (p ^ (o + 1))) (v : ZMod (p ^ (m - o))) :
    (zMod_45 o m x v).val = x.val + p ^ (o + 1) * v.val := by
  rw [zMod_45, ZMod.val_natCast, Nat.mod_eq_of_lt (powStrictBound_33 h x v)]
/-- 利用外延性证明模整数环的等式。 -/ theorem bijectiveGtZMod_6 {o m : ℕ} (h : o ≤ m) :
    Function.Bijective fun nodeA : ZMod (p ^ (o + 1)) × ZMod (p ^ (m - o)) => zMod_45 o m nodeA.1 nodeA.2 := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun a b e => ?_, ?_⟩
  · have e' := congrArg ZMod.val e
    simp only [zModEqPow_7 h] at e'
    have pos : 0 < p ^ (o + 1) := pow_pos (Fact.out : p.Prime).pos _
    have h1 : a.1.val = b.1.val := by
      have := congrArg (· % p ^ (o + 1)) e'
      simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ZMod.val_lt _)] using this
    have h2 : a.2.val = b.2.val := by
      rw [h1] at e'
      exact Nat.eq_of_mul_eq_mul_left pos (by omega)
    exact Prod.ext (ZMod.val_injective _ h1) (ZMod.val_injective _ h2)
  · rw [Fintype.card_prod, ZMod.card, ZMod.card, ZMod.card, ← pow_add]
    congr 1
    omega
omit [NeZero p] in
/-- 求出 ResGeo.lowDigits p (o + 1) (zMod_45 o m x v) 的等价表达式。 -/ theorem polynomialEqEqX_2 {o m : ℕ} (h : o ≤ m) (x : ZMod (p ^ (o + 1))) (v : ZMod (p ^ (m - o))) :
    ResGeo.lowDigits p (o + 1) (zMod_45 o m x v) = x := by
  rw [ResGeo.lowDigits, zModEqPow_7 h, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero, ZMod.natCast_zmod_val]
/-- 给出 submodZMod_97 的逐点定义。 -/ def submodZMod_97 (p o m : ℕ) : MSS → ZMod (p ^ (m + 1)) := fun ω =>
  zMod_45 o m (ResGeo.coordVar (p ^ (o + 1)) 0 ω)
    (ZMod.castHom (pow_dvd_pow p (by omega : m - o ≤ m + 1)) (ZMod (p ^ (m - o))) (ResGeo.coordVar (p ^ (m + 1)) 2 ω))
omit [Fact p.Prime] [NeZero p] in
/-- 改写后证明关于乘方的断言。 -/ theorem dependsOnSubmodZMod_3 (o m : ℕ) :
    DependsOn (submodZMod_97 p o m) (({ResGeo.coordIdx (p ^ (o + 1)) 0, ResGeo.coordIdx (p ^ (m + 1)) 2} : Finset MAI) : Set MAI) := fun x y e => by
    simp only [submodZMod_97, ResGeo.coordVar]
    rw [e _ (by simp), e _ (by simp)]
/-- 改写后证明关于DependsOn的断言。 -/ theorem dependsCoord2 (q l : ℕ) :
    DependsOn (ResGeo.coordVar q l) (({ResGeo.coordIdx q l} : Finset MAI) : Set MAI) := fun x y e => by
    simp only [ResGeo.coordVar]
    rw [e _ (by simp)]
/-- 证明关于Disjoint的断言。 -/ theorem disjoint4 {q q' l l' : ℕ} (h : l ≠ l') :
    Disjoint ({ResGeo.coordIdx q l} : Finset MAI) {ResGeo.coordIdx q' l'} := Finset.disjoint_singleton.2 fun e => h (congrArg Prod.snd e)
/-- 逐点验证乘方的等式。 -/ theorem submodZModGt_13 {o m : ℕ} (h : o ≤ m) :
    LocU fun ω b => submodZMod_20 (submodZMod_97 p o m) (ResGeo.coordVar (p ^ (m + 1)) 1) 0 b ω := by
  have two : ∀ k, 2 ≤ p ^ (k + 1) := fun k =>
    (Fact.out : p.Prime).two_le.trans (Nat.le_self_pow (Nat.succ_ne_zero k) p)
  have submodAux_54 : ∀ k l : ℕ, LocU (ResGeo.coordVar (p ^ (k + 1)) l) := fun k l =>
    (ResGeo.iffIndep.1 (ResGeo.coordGt (two k) (σ := Unit) ⟨fun _ => l, fun _ _ _ => rfl⟩)).1 ()
  have hAddSubgroupBound : LocU (ResGeo.pairV (ResGeo.coordVar (p ^ (o + 1)) 0) (ResGeo.coordVar (p ^ (m + 1)) 2)) :=
    ResGeo.indepIff.2 ⟨submodAux_54 o 0, submodAux_54 m 2, ResGeo.indepA (dependsCoord2 _ _) (dependsCoord2 _ _) (disjoint4 (by decide))⟩
  have hallAux : LocU (ResGeo.pairV (ResGeo.pairV (ResGeo.coordVar (p ^ (o + 1)) 0) (ResGeo.coordVar (p ^ (m + 1)) 2))
      (ResGeo.coordVar (p ^ (m + 1)) 1)) := ResGeo.indepIff.2 ⟨hAddSubgroupBound, submodAux_54 m 1, ResGeo.indepA
      (ResGeo.ExpDep.dependsOnA (dependsCoord2 _ _) (dependsCoord2 _ _)) (dependsCoord2 _ _)
      (Finset.disjoint_union_left.2 ⟨disjoint4 (by decide), disjoint4 (by decide)⟩)⟩
  have hd : p ^ (m - o) ∣ p ^ (m + 1) := pow_dvd_pow p (by omega)
  let φ : (ZMod (p ^ (o + 1)) × ZMod (p ^ (m + 1))) × ZMod (p ^ (m + 1)) →+
      (ZMod (p ^ (o + 1)) × ZMod (p ^ (m - o))) × ZMod (p ^ (m + 1)) :=
    ((AddMonoidHom.id _).prodMap (ZMod.castHom hd (ZMod (p ^ (m - o)))).toAddMonoidHom).prodMap (AddMonoidHom.id _)
  have hφ : Function.Surjective φ := by
    rintro ⟨⟨x, v⟩, w⟩
    obtain ⟨u, rfl⟩ := ZMod.castHom_surjective hd v
    exact ⟨((x, u), w), rfl⟩
  let e : (ZMod (p ^ (o + 1)) × ZMod (p ^ (m - o))) × ZMod (p ^ (m + 1)) ≃ (Bool → ZMod (p ^ (m + 1))) :=
    ((Equiv.ofBijective _ (bijectiveGtZMod_6 h)).prodCongr (Equiv.refl _)).trans (Equiv.boolArrowEquivProd _).symm
  have hu := (hallAux.comp (ResGeo.cardEqSubtype φ hφ)).comp (ResGeo.uniqueSymmApply e)
  convert hu using 1
  funext ω b
  cases b <;> simp [submodZMod_20, submodZMod_97, φ, e]
end LamCond_12
open LamCond_12 in
/-- 逐点验证条件 LamCond_12。 -/ theorem lamCond_3 : LamCond_12 := by
  intro hS p _ _ W _ D S U lam m hU hI ok o ho ξ finIdx hξ hAevalIffEval A _ _ Z w hZImpl _ coreAux_95
  obtain ⟨a, b, c, t, hab, ha, hb, h0⟩ := coreAux_95
  set y := (p : WittVectorSubfieldCarrier p) ^ c * WittVector.teichmuller p t
  have hm : o + 1 ≤ m + 1 := ho
  have hom : o ≤ m := Nat.lt_succ_iff.mp ho
  have hInrE := wEq_37 hab y w ha hb h0
  have hV : LocU fun ω β => submodZMod_20 (Z a) (Z b) 0 β ω := submodZModGt_16 hZImpl hab
  have hInrEqElim : LocU fun ω α => ResGeo.lowDigits p (o + 1) (Z α ω) := polyIdGt hZImpl (k := fun _ => o + 1) fun _ => hm
  have hVr : LocU fun ω β => ResGeo.lowDigits p (o + 1) (submodZMod_20 (Z a) (Z b) 0 β ω) := polyIdGt hV (k := fun _ => o + 1) fun _ => hm
  have e1 : ξ Z w (Pi.single ((), ⟨o, ho⟩) 1) = ξ (submodZMod_20 (Z a) (Z b) 0) (matrixFinrank y) (Pi.single ((), ⟨o, ho⟩) 1) := by
    have e := hξ.2.pull Z (matrixAux_544 a b) (matrixFinrank y) (Pi.single ((), ⟨o, ho⟩) 1) hZImpl
      (by convert hV using 1; funext ω β; exact congrFun (congrFun (matrixEqSubmodZMod Z a b) β) ω) (matrixFinrank_2 y)
    rw [matrixEqSubmodZMod, hInrE] at e
    exact e.symm
  have e2 : finIdx (fun α ω => ResGeo.lowDigits p (o + 1) (Z α ω)) w (Pi.single ((), Fin.last o) 1) =
      finIdx (fun β ω => ResGeo.lowDigits p (o + 1) (submodZMod_20 (Z a) (Z b) 0 β ω)) (matrixFinrank y)
        (Pi.single ((), Fin.last o) 1) := by
    have hr : submodZMod_20 (fun ω => ResGeo.lowDigits p (o + 1) (Z a ω)) (fun ω => ResGeo.lowDigits p (o + 1) (Z b ω)) 0 =
        fun β ω => ResGeo.lowDigits p (o + 1) (submodZMod_20 (Z a) (Z b) 0 β ω) := by
      funext β ω
      cases β <;> simp [submodZMod_20]
    have e := hAevalIffEval.2.pull (fun α ω => ResGeo.lowDigits p (o + 1) (Z α ω)) (matrixAux_544 a b) (matrixFinrank y)
      (Pi.single ((), Fin.last o) 1) hInrEqElim
      (by
        convert hVr using 1
        funext ω β
        exact (congrFun (congrFun (matrixEqSubmodZMod (fun α ω => ResGeo.lowDigits p (o + 1) (Z α ω)) a b) β) ω).trans
          (congrFun (congrFun hr β) ω))
      (matrixFinrank_2 y)
    rw [matrixEqSubmodZMod, hInrE, hr] at e
    exact e.symm
  rw [e1, e2]
  let ι : ℕ ↪ ℕ := Function.Embedding.refl ℕ
  have pairIdentity : isHomE ι (bVec 0 : VecPow p o) = ResGeo.coordVar (p ^ (o + 1)) 0 := ResGeo.finsuppEqCoord ι 0
  have f1 : isHomE ι (bVec 1 : VecPow p m) = ResGeo.coordVar (p ^ (m + 1)) 1 := ResGeo.finsuppEqCoord ι 1
  have H2 : LocU fun ω β => submodZMod_20 (submodZMod_97 p o m) (isHomE ι (bVec 1 : VecPow p m)) 0 β ω := by
    rw [f1]
    exact submodZModGt_13 hom
  obtain ⟨g, hg⟩ := ResGeo.conj' H2.1 hV.1 (ResGeo.ExpDep.bothA H2 hV)
  have back : ∀ β ω, submodZMod_20 (submodZMod_97 p o m) (isHomE ι (bVec 1 : VecPow p m)) 0 β (g.1.symm ω) = submodZMod_20 (Z a) (Z b) 0 β ω :=
    fun β ω => congrFun (congrFun hg ω) β
  have H1 : (fun ω => ResGeo.lowDigits p (o + 1) (submodZMod_97 p o m ω)) = isHomE ι (bVec 0 : VecPow p o) := by
    funext ω
    rw [pairIdentity]
    exact polynomialEqEqX_2 hom _ _
  have hElimBindEq : ∃ I : Finset MAI, elimBind p m ι 1 ∉ I ∧ DependsOn (submodZMod_97 p o m) (I : Set MAI) := by
    refine ⟨_, fun hmem => ?_, dependsOnSubmodZMod_3 o m⟩
    rcases Finset.mem_insert.1 hmem with e | e
    · have e' : (1 : ℕ) = 0 := congrArg Prod.snd e
      omega
    · have e' : (1 : ℕ) = 2 := congrArg Prod.snd (Finset.mem_singleton.1 e)
      omega
  have hPolyEqEq_12 : LocU fun ω β => ResGeo.lowDigits p (o + 1) (submodZMod_20 (submodZMod_97 p o m) (isHomE ι (bVec 1 : VecPow p m)) 0 β ω) :=
    polyIdGt H2 (k := fun _ => o + 1) fun _ => hm
  have q1A := hξ.2.zMod_5 (submodZMod_20 (submodZMod_97 p o m) (isHomE ι (bVec 1 : VecPow p m)) 0) (matrixFinrank y) (Pi.single ((), ⟨o, ho⟩) 1) g H2
    (matrixFinrank_2 y)
  have q2A := hAevalIffEval.2.zMod_5 (fun β ω => ResGeo.lowDigits p (o + 1) (submodZMod_20 (submodZMod_97 p o m) (isHomE ι (bVec 1 : VecPow p m)) 0 β ω))
    (matrixFinrank y) (Pi.single ((), Fin.last o) 1) g hPolyEqEq_12 (matrixFinrank_2 y)
  have v1 : (fun β => moveVar g (submodZMod_20 (submodZMod_97 p o m) (isHomE ι (bVec 1 : VecPow p m)) 0 β)) = submodZMod_20 (Z a) (Z b) 0 := by
    funext β ω
    exact back β ω
  have v2 : (fun β => moveVar g fun ω => ResGeo.lowDigits p (o + 1) (submodZMod_20 (submodZMod_97 p o m) (isHomE ι (bVec 1 : VecPow p m)) 0 β ω)) =
      fun β ω => ResGeo.lowDigits p (o + 1) (submodZMod_20 (Z a) (Z b) 0 β ω) := by
    funext β ω
    exact congrArg (ResGeo.lowDigits p (o + 1)) (back β ω)
  rw [v1] at q1A
  rw [v2] at q2A
  refine (q2A.symm.trans ?_).trans q1A
  exact congrArg (g • ·) (hS p W D S U lam m hU hI ok o ho ξ finIdx ι (submodZMod_97 p o m) c t hξ hAevalIffEval H1 hElimBindEq H2)
end Arithmetic.AllDegreesForm.ModuleRealization
end
end

section -- P.M45805
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization
open APF APF.Ultralimits RMA APF.PPM Arithmetic.AllDegreesForm
open APF.ResGeo (PFC VecPow stabPow bVec ResGG DigMod Core)
namespace ArithAllDegreesFormCond_53
variable {p : ℕ}
/-- 给出 toNatSimpAll 的逐点定义。 -/ def toNatSimpAll : Bool ↪ ℕ := ⟨Bool.toNat, fun a b h => by cases a <;> cases b <;> simp_all⟩
/-- 由定义直接得到 toNatSimpAll false = 0。 -/ @[simp] theorem valueEqZero_630 : toNatSimpAll false = 0 := rfl
/-- 由定义直接得到 toNatSimpAll true = 1。 -/ @[simp] theorem oneEq_147 : toNatSimpAll true = 1 := rfl
/-- 化简后得到左端表达式等于 bVec (toNatSimpAll l)。 -/ theorem finsupp7 {m : ℕ} (l : Bool) :
    (∑ k : Bool, (if k = l then 1 else 0 : ZMod (p ^ (m + 1))) • bVec (toNatSimpAll k) : VecPow p m) = bVec (toNatSimpAll l) := by
  cases l <;> simp
/-- 逐点验证模整数环的等式。 -/ theorem updateEqSubmodZMod {m : ℕ} (ι : ℕ ↪ ℕ) (l : Bool) :
    Function.update (fun k : Bool => isHomE ι (bVec (toNatSimpAll k) : VecPow p m)) l
      (isHomE ι (∑ k : Bool, (if k = l then 1 else 0 : ZMod (p ^ (m + 1))) • bVec (toNatSimpAll k) : VecPow p m)) =
      submodZMod_20 (isHomE ι (bVec 0 : VecPow p m)) (isHomE ι (bVec 1 : VecPow p m)) 0 := by
  funext b ω
  cases l <;> cases b <;> simp [submodZMod_20, Function.update]
/-- 逐点验证LocU的等式。 -/ theorem submodZModGt_6 [Fact p.Prime] {m : ℕ} (ι : ℕ ↪ ℕ) :
    LocU (fun ω b => submodZMod_20 (isHomE ι (bVec 0 : VecPow p m)) (isHomE ι (bVec 1 : VecPow p m)) 0 b ω) := by
  have h := (matModGt (ι := ι) (1 : stabPow p m) 2).comp
    (ResGeo.uniqueSymmApply (Equiv.arrowCongr finTwoEquiv (Equiv.refl (ZMod (p ^ (m + 1))))))
  convert h using 1
  funext ω b
  cases b <;> simp [submodZMod_20, ResGeo.column, Equiv.arrowCongr, finTwoEquiv]
variable [Fact p.Prime] {W : ResGG p} [W.IsDense] {D : DigMod W}
/-- 求出 S.wittLow γ lam ι (eval2 u) 的等价表达式。 -/ theorem lamEqAdd (S : PrSys D) {γ : ℝ → ℝ≥0} (hγ : WinWt p γ) (lam : ℝ≥0) {m : ℕ} (ι : ℕ ↪ ℕ) {u : VecPow p m}
    (hu : SgRk u) : S.wittLow γ lam ι (eval2 u) = S.G γ (m + 1) (m + 1) (isHomE ι u) := by
  rw [show eval2 u = isHomMap u (m + 1) from (addEqSpan u).symm, S.lamEqVec (smSingleton _ _), S.wittEqAdd hγ hu le_rfl]
end ArithAllDegreesFormCond_53
open ArithAllDegreesFormCond_53 in
/-- 逐点验证条件 ArithAllDegreesFormCond_53。 -/ theorem lamHunif : ArithAllDegreesFormCond_53 := by
  intro lamHunif_4 hz p _ _ W _ D S U lam m hU hI ok o ho ξ finIdx ι Za hξ hAevalIffEval hred hDepPos_3 hunif
  classical
  have hNeA : ∀ a b, elimBind p a ι 1 ≠ elimBind p b ι 0 := fun a b e => by
    have := ι.injective (congrArg Prod.snd e)
    simp at this
  set X := isHomE ι (bVec 1 : VecPow p m)
  have hAlgebraMapEqBy : ResGeo.LocU Za := by
    have := (ResGeo.iffIndep.1 hunif).1 false
    convert this using 1
    funext ω
    simp [submodZMod_20]
  obtain ⟨I, hI1, hFinTwoEquiv⟩ := hDepPos_3
  obtain ⟨h, hEval4, hh⟩ := ResGeo.conj (Z := isHomE ι (bVec 0 : VecPow p m)) (Z' := Za) (I := insert (elimBind p m ι 0) I)
    (dependsSF (Finset.mem_insert_self _ _)) (hFinTwoEquiv.mono (Finset.coe_subset.2 (Finset.subset_insert _ _)))
    (ResGeo.ExpDep.bothA (lowDepends smSF7) hAlgebraMapEqBy)
  have hd1Aux : Disjoint ({elimBind p m ι 1} : Finset MAI) (insert (elimBind p m ι 0) I) := by
    simp [hI1, hNeA]
  have hX : ResGeo.moveVar h X = X := ResGeo.Renaming.zId2 hEval4 hd1Aux.symm (dependsSF (Finset.mem_singleton_self _))
  obtain ⟨N, hN, hupAux, hdn⟩ := hξ.1.2 ι toNatSimpAll true (fun k => if k = true then 1 else 0) (by simp)
  rw [updateEqSubmodZMod] at hN
  have hM := lamHunif_4 p W (m + 1) (S.gramEqDet (gam U) (m + 1)) ξ _ true N h (submodZModGt_6 ι)
    (fun a => (S.lam3 ok.pf ok.le).zMod_5 _ a h (submodZModGt_6 ι)) (fun w a hw => hξ.2.zMod_5 _ w a h (submodZModGt_6 ι) hw) hN
  have heq : (fun α => ResGeo.moveVar h (submodZMod_20 (isHomE ι (bVec 0 : VecPow p m)) X 0 α)) = submodZMod_20 Za X 0 := by
    funext b ω
    cases b
    · simpa [submodZMod_20] using congrFun hh ω
    · simpa [submodZMod_20] using congrFun hX ω
  rw [heq] at hM
  refine ⟨⟨MatMod.map (W.rank_act h) N, hM, ?_, ?_⟩, ?_⟩
  · change h • N.up = _
    rw [hupAux, finsupp7, oneEq_147, lamEqAdd S ok.pf lam ι smSF7, (S.eqvReflMat ok.pf le_rfl).eqv h _ (lowDepends smSF7)]
    exact congrArg _ hX
  · change h • N.degEv = _
    rw [hdn]
    exact (hz p W D S U lam m ι 1 hU hI ok).2 h _ hEval4 hd1Aux
  have hredX : ResGeo.LocU fun ω => ResGeo.lowDigits p (o + 1) (X ω) := by
    have := (ResGeo.iffIndep.1 (polyIdGt hunif (k := fun _ => o + 1) fun _ => by omega)).1 true
    simpa [submodZMod_20] using this
  obtain ⟨h', hHhConj, hh'⟩ := ResGeo.conj (Z := isHomE ι (bVec 1 : VecPow p o)) (Z' := fun ω => ResGeo.lowDigits p (o + 1) (X ω))
    (I := {elimBind p o ι 1, elimBind p m ι 1}) (dependsSF (by simp))
    (fun x y hxy => congrArg (ResGeo.lowDigits p (o + 1)) (dependsSF (I := {elimBind p o ι 1, elimBind p m ι 1}) (by simp) hxy))
    (ResGeo.ExpDep.bothA (lowDepends smSF7) hredX)
  have hd2Impl : Disjoint ({elimBind p o ι 0} : Finset MAI) {elimBind p o ι 1, elimBind p m ι 1} := by
    simp [fun a b => (hNeA a b).symm]
  have hE0 : ResGeo.moveVar h' (isHomE ι (bVec 0 : VecPow p o)) = isHomE ι (bVec 0 : VecPow p o) :=
    ResGeo.Renaming.zId2 hHhConj hd2Impl.symm (dependsSF (Finset.mem_singleton_self _))
  obtain ⟨N', hN', hNormE, hDistEqBy_17⟩ := hAevalIffEval.1.2 ι toNatSimpAll false (fun k => if k = false then 1 else 0) (by simp)
  rw [updateEqSubmodZMod] at hN'
  have hM' := lamHunif_4 p W (o + 1) (S.gramEqDet (gam U) (o + 1)) finIdx _ false N' h' (submodZModGt_6 ι)
    (fun a => (S.lam3 ok.pf ok.le).zMod_5 _ a h' (submodZModGt_6 ι))
    (fun w a hw => hAevalIffEval.2.zMod_5 _ w a h' (submodZModGt_6 ι) hw) hN'
  have heq' : (fun α => ResGeo.moveVar h' (submodZMod_20 (isHomE ι (bVec 0 : VecPow p o)) (isHomE ι (bVec 1 : VecPow p o)) 0 α)) =
      fun b ω => ResGeo.lowDigits p (o + 1) (submodZMod_20 Za X 0 b ω) := by
    funext b ω
    cases b
    · simpa [submodZMod_20] using (congrFun hE0 ω).trans (congrFun hred ω).symm
    · simpa [submodZMod_20] using congrFun hh' ω
  rw [heq'] at hM'
  refine ⟨MatMod.map (W.rank_act h') N', hM', ?_, ?_⟩
  · change h' • N'.up = _
    rw [hNormE, finsupp7, valueEqZero_630, lamEqAdd S ok.pf lam ι smSF7, (S.eqvReflMat ok.pf le_rfl).eqv h' _ (lowDepends smSF7), hE0]
  · change h' • N'.degEv = _
    rw [hDistEqBy_17]
    exact (hz p W D S U lam o ι 0 hU hI ok).2 h' _ hHhConj hd2Impl
end Arithmetic.AllDegreesForm.ModuleRealization
end
end

section -- P.M79249
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization
open Arithmetic.AllDegreesForm APF APF.Ultralimits RMA APF.PPM
open APF.ResGeo (PFC VecPow stabPow bVec ResGG DigMod Core)
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResGG p} {D : DigMod W}
/-- 用MatMod.map定义 factorialMatrixMatrix。 -/
def factorialMatrixMatrix {S : PrSys D} {U : Set ℝ} {lam : ℝ≥0} {m : ℕ} (R : LamSubfieldGamLamData S U lam m) (h : sgEquiv) (g : stabPow p m) (a : ℕ) :
    MatMod W.M := MatMod.map (R.hφ.comp (W.rank_act h)) (MatMod.map (R.X.act.coneStep g) (R.X.nlA a))
/-- 规定矩阵所需满足的全称条件。 -/ def LamSubmodCond_6 : Prop := PrimeNeZeroCond_3 fun {p} _ _ {_} _ S U lam m => ∀ R : LamSubfieldGamLamData S U lam m,
  ∀ {A : Type} [Fintype A] [DecidableEq A] (Z : A → MSS → ZMod (p ^ (m + 1))) (h : sgEquiv) (g : stabPow p m) (l : A),
    LocU (fun ω α => Z α ω) → g.1 (bVec 0) = bVec 0 → valStrictBd g (hyp 1 0) = hyp 1 0 →
    (∀ k, moveVar h (isHomE (Function.Embedding.refl ℕ) (g.1 (bVec (matA57 A k)))) = Z k) →
    ∀ a, (factorialMatrixMatrix R h g (matA57 A l)).DifferentiableIcc (S.gramEqDet (gam U) (m + 1) Z a)
/-- 规定维特向量所需满足的全称条件。 -/
def LamSubmodCond_4 : Prop := PrimeNeZeroCond_11 → LamSubgroupEquivCond → PrimeNeZeroCond_3 fun {p} _ _ {_} _ S U lam m => ∀ R : LamSubfieldGamLamData S U lam m,
  ∀ {A : Type} [Fintype A] [DecidableEq A] (Z : A → MSS → ZMod (p ^ (m + 1))) (h : sgEquiv) (g : stabPow p m) (l : A),
    LocU (fun ω α => Z α ω) → g.1 (bVec 0) = bVec 0 → valStrictBd g (hyp 1 0) = hyp 1 0 →
    (∀ k, moveVar h (isHomE (Function.Embedding.refl ℕ) (g.1 (bVec (matA57 A k)))) = Z k) →
    ∀ {σ : Type} [Fintype σ] (w : Matrix σ A (WittVectorSubfieldCarrier p)) a (t : (PFC p)ˣ), IsFrame w →
      AtTopCond_2 p (fun D => sgSub ((factorialMatrixMatrix R h g (matA57 A l)).tor p D (adjoinRoot D t)) • actSpan R Z w a)
        (actSpan R Z (matrixAux_90 l t w) a)
/-- 用存在条件刻画与矩阵有关的性质。 -/
def LamSubmodCond_5 : Prop := PrimeNeZeroCond_11 → LamSubgroupEquivCond → LamSubmodCond_6 → LamSubmodCond_4 → PrimeNeZeroCond_4 → PrimeNeZeroCond_7 →
  PrimeNeZeroCond_3 fun {p} _ _ {_} _ S U lam m => ∀ R : LamSubfieldGamLamData S U lam m,
  ∀ {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] (Z Z' : A → MSS → ZMod (p ^ (m + 1))),
    LocU (fun ω α => Z α ω) → LocU (fun ω α => Z' α ω) → ∃ V : B → MSS → ZMod (p ^ (m + 1)),
      LocU (fun ω α => Sum.elim Z V α ω) ∧ LocU (fun ω α => Sum.elim Z' V α ω) ∧
      ∀ b, ∃ N, MatrixSubfieldCond (S.gramEqDet (gam U) (m + 1)) (actSpan R) (Sum.elim Z V) (.inr b) N ∧
        MatrixSubfieldCond (S.gramEqDet (gam U) (m + 1)) (actSpan R) (Sum.elim Z' V) (.inr b) N
/-- 要求存在满足矩阵条件的 N。 -/
def LamZModCond : Prop := PrimeNeZeroCond_11 → LamSubgroupEquivCond → LamSubmodCond_6 → LamSubmodCond_4 → PrimeNeZeroCond_4 → PrimeNeZeroCond_7 →
  PrimeNeZeroCond_3 fun {p} _ _ {_} _ S U lam m => ∀ R : LamSubfieldGamLamData S U lam m,
  ∀ (ι : ℕ ↪ ℕ) {A : Type} [Fintype A] [DecidableEq A] (i : A ↪ ℕ) (l : A) (c : A → ZMod (p ^ (m + 1))), c l = 1 →
    ∃ N, MatrixSubfieldCond (S.gramEqDet (gam U) (m + 1)) (actSpan R)
        (Function.update (fun k => isHomE ι (bVec (i k) : VecPow p m)) l (isHomE ι (∑ k, c k • bVec (i k) : VecPow p m))) l N ∧
      N.up = S.wittLow (gam U) lam ι (eval2 (∑ k, c k • bVec (i k) : VecPow p m)) ∧ N.degEv = S.wittLow (gam U) lam ι (hyp (1 : stabPow p m) (i l))
end Arithmetic.AllDegreesForm.ModuleRealization
end
end

section -- P.M65696
namespace Arithmetic.E.UFRep
/-- 由 var 推出 VarRepInlCondLiouvilleData。 -/ theorem varArith : VarRepInlCondLiouvilleData where
  var := arithmeticElimInr
  leAddRightGood := arithmeticAux_83
  rep := InlH.arithmeticFilter_2
  arithmeticArithFilter := InlH.arithmeticArithFilter
  fib := PminBigOperatorsTheory.offDataArith
  arithmeticAux_71 := PminBigOperatorsTheory.arithmeticAux_71
  steps := let ⟨e1, e2, i1A, w1A, mk, isHomogEqSum, prodEqMul, r1, r2, _, sumSm2⟩ := BdH.hUSupAtomDeg
    ⟨e1, e2, i1A, w1A, mk, isHomogEqSum, prodEqMul, r1, r2, sumSm2⟩
  cardBd := UnivFilterH.indepTop arithmeticElimInr arithmeticAux_83 InlH.arithmeticFilter_2
  exact := ValMvP.bGt
  unifEqRoot := AtomRulesTh.WinWt.rulesForAllData AtomRulesTh.cardDep AtomRulesTh.relativeInequalityAtDistCond AtomRulesTh.hokRelativeInequalityAt AtomRulesTh.ruleUnfold AtomRulesTh.WinWt.ruleForAllData
end Arithmetic.E.UFRep
end
