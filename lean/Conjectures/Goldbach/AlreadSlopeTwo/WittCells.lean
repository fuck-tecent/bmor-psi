import Conjectures.Goldbach.AlreadSlopeTwo.ConvexGeometry
import Conjectures.Goldbach.AlreadSlopeTwo.WittPolynomials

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

/-! 在剩余域代数闭包上的子模系中按坐标分块，以测度计算各块的秩。 沿指定滤子选取尺度，使估计中所需的不等式最终同时成立。 在维特矩阵的正交标架上检验线性、格拉姆关系和行变换不变性。 -/

section -- P.M21712
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
universe u
namespace CSys
namespace Action
variable {T : CSys} {Γ : Type} [Group Γ] (a : T.Action Γ) {ι κ : Type} [Fintype ι] [Fintype κ] {S S' : T.Sub ι}
/-- 求出 * (T.X ≃ᵢ T.X), ∀ g n, mv g n 的等价表达式。 -/ theorem existsToFunInvFun : ∃ mv : Γ →* (T.X ≃ᵢ T.X), ∀ g n, mv g n = a.shiftBdSubty g n := by
  let e : Γ → (T.X ≃ᵢ T.X) := fun g =>
    { toFun := a.shiftBdSubty g
      invFun := a.shiftBdSubty g⁻¹
      left_inv := fun n => by rw [← mul475, inv_mul_cancel, nE21]
      right_inv := fun n => by rw [← mul475, mul_inv_cancel, nE21]
      isometry_toFun := a.iso3 g }
  exact ⟨MonoidHom.mk' e fun g h => IsometryEquiv.ext (a.mul475 g h), fun _ _ => rfl⟩
end Action
end CSys
end APF
end
end

section -- P.M88228
open Filter Topology
open scoped ENNReal
noncomputable section
namespace APF.DepCondL
open SMS SMS.Sub
universe u
variable {R : Type} [CommRing R] {ι κ κ' : Type} [Fintype ι] [Fintype κ] [Fintype κ']
section PP
variable {M : SMS.{u} R}
/-- 化简后得到矩阵的等式。 -/ theorem matEqInl (v : Matrix ι κ R) (v' : Matrix ι κ' R) (U : κ ⊕ κ' → M.Sub Unit) :
    isUnitGtElim (Matrix.fromCols v v') U = isUnitGtElim v (fun i => U (.inl i)) ⊔ isUnitGtElim v' fun i => U (.inr i) := by
  classical
  simp only [isUnitGtElim, ← Finset.univ_disjSum_univ, Finset.sup_disjSum]
  rfl
end PP
variable {N : LatSys.{u} R}
end APF.DepCondL
end
end

section -- P.M17746
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
universe u
namespace CSys
variable {C : CSys} {ι : Type} [Fintype ι] {S S' : C.Sub ι}
/-- 求出 C.scale φ (C.o.pow ι) 的等价表达式。 -/ private theorem app8 (φ : ℝ) : C.scale φ (C.o.pow ι) = C.toLatSys.sub45 φ ι := C.scale_eq_shift_neg φ ⟨_, C.pow_mem ι⟩
/-- 由双向不等式得到 S = S'。 -/ private theorem sE16 (hS : S ∈ C.C ι) (hS' : S' ∈ C.C ι) (h : ∀ φ : ℕ, C.subA φ S = C.subA φ S') : S = S' :=
  le_antisymm (sBd hS hS' fun φ => h φ ▸ le_sup_left) (sBd hS' hS fun φ => h φ ▸ le_sup_left)
/-- 求出 C.subA φ (C.scale t S) 的等价表达式。 -/ private theorem sub22 (t φ : ℝ) (hS : S ∈ C.C ι) : C.subA φ (C.scale t S) = C.scale t (C.subA (φ - t) S) :=
  C.scale_sup_scale t φ S hS
/-- 改写后证明 C.subA φ C.o = C.o。 -/ private theorem appEqSupEqLeftEq {φ : ℝ} (h : 0 ≤ φ) : C.subA φ C.o = C.o := by
  rw [subA, app8, sup_eq_left]
  simpa only [DepCondL.negZeroEq, SMS.Sub.nId] using DepCondL.antitoneGt (N := C.toLatSys) (ι := Unit) h
end CSys
namespace PreShift
variable {T : Type} [Preorder T] (τ : PreShift T)
namespace Real
variable {τ} (R : τ.Real)
/-- 由双向不等式得到 R.U l = R.U l'。 -/ private theorem leAntisymmMonoEq_2 {l l' : T} (h : AntisymmRel (· ≤ ·) l l') : R.U l = R.U l' :=
  le_antisymm (R.mono h.1) (R.mono h.2)
/-- 化简后得到矩阵的等式。 -/ private theorem submodSystemEq_29 {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (l : κ → T) (φ : κ → ℝ)
    (l' : κ ⊕ κ → T) (h₁ : ∀ i, R.U (l' (.inl i)) = R.U (l i)) (h₂ : ∀ i, R.U (l' (.inr i)) = R.C.scale (φ i) R.C.o) :
    (SMS.Sub.isUnitGtElim v fun i => R.C.subA (φ i) (R.U (l i))) = SMS.Sub.isUnitGtElim (Matrix.fromCols v v) fun i => R.U (l' i) := by
  simp only [DepCondL.matEqInl, h₁, h₂, CSys.subA, DepCondL.unfoldUniv, SMS.Sub.nId]
/-- 改写后证明R.C.toLatSys.logIdx的等式。 -/ private theorem int7 {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) {l l' : κ → T}
    (hl : (SMS.Sub.isUnitGtElim v fun i => R.U (l i)) ∈ R.C.L ρ) (hl' : (SMS.Sub.isUnitGtElim v fun i => R.U (l' i)) ∈ R.C.L ρ)
    (h : ∀ φ, τ.r φ v l = τ.r φ v l') :
    R.C.toLatSys.logIdx (SMS.Sub.isUnitGtElim v fun i => R.U (l i)) = R.C.toLatSys.logIdx (SMS.Sub.isUnitGtElim v fun i => R.U (l' i)) :=
  tendsto_nhds_unique (CSys.tendstoGtInt hl)
    ((CSys.tendstoGtInt hl').congr fun φ => by rw [R.value, R.value, h])
end Real
/-- 选取 a 使 a.app g (R.U l) = R.U (ψ g l)。 -/ theorem Real.subEqApp {τ : PreShift T} (R : τ.Real) {Γ : Type} [Group Γ] (ψ : Γ → T → T)
    (one : ∀ l, AntisymmRel (· ≤ ·) (ψ 1 l) l)
    (mul : ∀ g h l, AntisymmRel (· ≤ ·) (ψ (g * h) l) (ψ g (ψ h l)))
    (base : ∀ g, AntisymmRel (· ≤ ·) (ψ g τ.o) τ.o)
    (shift : ∀ g ϑ l, AntisymmRel (· ≤ ·) (ψ g (τ.sh ϑ l)) (τ.sh ϑ (ψ g l)))
    (val : ∀ g φ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (l : κ → T), τ.r φ v (fun i => ψ g (l i)) = τ.r φ v l) :
    ∃ a : R.C.Action Γ, ∀ g l, a.app g (R.U l) = R.U (ψ g l) := by
  have hsh : ∀ g t l, R.U (ψ g (τ.sh (-t) l)) = R.C.scale t (R.U (ψ g l)) := fun g t l => by
    rw [R.leAntisymmMonoEq_2 (shift g _ l), R.hEq6, neg_neg]
  have hIcoInclusion : ∀ t φ l, R.C.subA (φ + t) (R.C.scale t (R.U l)) = R.C.scale t (R.C.subA φ (R.U l)) := fun t φ l => by
    rw [CSys.sub22 _ _ (R.mem l), add_sub_cancel_right]
  obtain ⟨a, ha⟩ := R.C.subEqApp (fun p : T × ℝ => R.C.subA p.2 (R.U p.1)) R.gen (fun g p => (ψ g p.1, p.2))
    (fun p => by simp only [R.leAntisymmMonoEq_2 (one p.1)]) (fun g h p => by simp only [R.leAntisymmMonoEq_2 (mul g h p.1)])
    (fun g ρ κ _ _ v α hvAux => by
      let l : κ ⊕ κ → T := Sum.elim (fun i => (α i).1) fun i => τ.sh (-(α i).2) τ.o
      have e₁ := R.submodSystemEq_29 v (fun i => (α i).1) (fun i => (α i).2) l (fun _ => rfl)
        fun i => by simp only [l, Sum.elim_inr, R.hEq6, neg_neg, R.unitA]
      have e₂ := R.submodSystemEq_29 v (fun i => ψ g (α i).1) (fun i => (α i).2) (fun i => ψ g (l i)) (fun _ => rfl)
        fun i => by simp only [l, Sum.elim_inr, hsh, R.leAntisymmMonoEq_2 (base g), R.unitA]
      rw [e₁, e₂]
      exact R.int7 _ (e₂ ▸ R.C.toLatSys.smsMem hvAux fun i => R.gen.1 (_, _))
        (e₁ ▸ R.C.toLatSys.smsMem hvAux fun i => R.gen.1 (_, _)) fun φ => val g φ _ l)
    ⟨(τ.o, 0), by rw [R.unitA, CSys.appEqSupEqLeftEq le_rfl], fun g => by
      simp only [R.leAntisymmMonoEq_2 (base g), R.unitA, CSys.appEqSupEqLeftEq le_rfl]⟩
    fun t p => ⟨(τ.sh (-t) p.1, p.2 + t), by simp only [R.hEq6, neg_neg, hIcoInclusion], fun g => by simp only [hsh, hIcoInclusion]⟩
  refine ⟨a, fun g l => CSys.sE16 (a.mem g _ (R.mem l)) (R.mem _) fun φ => ?_⟩
  rw [← ha g (l, φ), CSys.subA, CSys.subA, a.sup g _ (R.mem l) _ (R.C.scaleC _ _ CSys.hSSIdMem), a.scale g _ _ CSys.hSSIdMem, a.o]
end PreShift
end APF
end
end

section -- P.M87291
open scoped BigOperators
noncomputable section
namespace APF.PPM.WittGeo.EvalQ
open FMS SMS Matrix
variable {K : Type} [Field K] {ι : Type} [Fintype ι]
/-- 将 left_inv、wMembership_3 等组织成一组数据。 -/ structure IsFrame (b : Submodule K (ι → K)) {r : ℕ} (t : Matrix ι (Fin r) K) (s : Matrix (Fin r) ι K) : Prop where
  left_inv : s * t = 1
  wMembership_3 : ∀ j, (fun i => t i j) ∈ b
  fix : ∀ v ∈ b, t *ᵥ s *ᵥ v = v
/-- 选取 t 使 IsFrame b t s。 -/ theorem existsMatrixFinrank_2 (b : Submodule K (ι → K)) :
    ∃ (t : Matrix ι (Fin (Module.finrank K b)) K) (s : Matrix (Fin (Module.finrank K b)) ι K), IsFrame b t s := by
  classical
  let e := (Module.finBasis K b).equivFun.symm
  let T : (Fin (Module.finrank K b) → K) →ₗ[K] (ι → K) := b.subtype ∘ₗ e.toLinearMap
  obtain ⟨S, hS⟩ := T.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (b.subtype_injective.comp e.injective))
  refine ⟨LinearMap.toMatrix' T, LinearMap.toMatrix' S, ?_, fun j => ?_, fun v hvAux => ?_⟩
  · rw [← LinearMap.toMatrix'_comp, hS, LinearMap.toMatrix'_id]
  · exact (e (Pi.single j 1)).2
  · obtain ⟨c, rfl⟩ : ∃ c, T c = v := ⟨e.symm ⟨v, hvAux⟩, congrArg Subtype.val (e.apply_symm_apply _)⟩
    rw [LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec, ← LinearMap.comp_apply S, hS, LinearMap.id_apply]
section Action
variable {W : Type} [AddCommGroup W] [Module K W] {κ : Type}
/-- 逐点验证arAct的等式。 -/ theorem arithmeticActionEq_27 (t : Matrix κ ι K) (v : ι → K) (w : W) : arAct W t (fun i => v i • w) = fun k => (t *ᵥ v) k • w := by
  funext k
  simp [arEqSum, mulVec, dotProduct, Finset.sum_smul, mul_smul]
/-- 逐点验证 arAct W t y = ∑ j, fun k => t k j • y j。 -/
theorem arithmeticActionEqSum_5 (t : Matrix κ ι K) (y : ι → W) : arAct W t y = ∑ j, fun k => t k j • y j := by
  funext k
  simp [arEqSum]
/-- 逐点验证k的等式。 -/ theorem arithmeticActionEq_85 (l : Module.Dual K W) (t : Matrix κ ι K) (x : ι → W) :
    (fun k => l (arAct W t x k)) = t *ᵥ fun i => l (x i) := by
  funext k
  simp [arEqSum, mulVec, dotProduct]
end Action
variable {M : FMS.{0} K} {b : Submodule K (ι → K)} {r : ℕ} {t : Matrix ι (Fin r) K} {s : Matrix (Fin r) ι K}
/-- 给出 submodPowerSeries 的逐点定义。 -/ abbrev submodPowerSeries (b : Submodule K (ι → K)) (U : M.Sub Unit) : Submodule K (ι → M.toSMS.W) :=
  Submodule.span K {x | ∃ v ∈ b, ∃ w : M.toSMS.W, (fun _ : Unit => w) ∈ U.1 ∧ x = fun i => v i • w}
/-- 证明 (fun i => v i • w) ∈ (U.pow κ).1。 -/ theorem subSmulMemMem {κ : Type} [Fintype κ] {U : M.Sub Unit} (v : κ → K) {w : M.toSMS.W}
    (hw : (fun _ : Unit => w) ∈ U.1) : (fun i => v i • w) ∈ (U.pow κ).1 := Sub.evalSm3.2 fun i => U.1.smul_mem (v i) hw
/-- 求出 ((U.pow (Fin r)).map t).1 的等价表达式。 -/
theorem IsFrame.leAntisymmSubmodEq (h : IsFrame b t s) (U : M.Sub Unit) : ((U.pow (Fin r)).map t).1 = submodPowerSeries b U := by
  refine le_antisymm ?_ (Submodule.span_le.2 ?_)
  · rintro _ ⟨y, hy, rfl⟩
    rw [arithmeticActionEqSum_5]
    exact Submodule.sum_mem _ fun j _ => Submodule.subset_span ⟨_, h.wMembership_3 j, y j, Sub.evalSm3.1 hy j, rfl⟩
  · rintro _ ⟨v, hvAux, w, hw, rfl⟩
    exact ⟨_, subSmulMemMem (s *ᵥ v) hw, by rw [arithmeticActionEq_27, h.fix v hvAux]⟩
/-- 求出 rank ((U.pow (Fin r)).map t : M.Sub ι) 的等价表达式。 -/
theorem IsFrame.subEqMul_2 (h : IsFrame b t s) (U : M.Sub Unit) : rank ((U.pow (Fin r)).map t : M.Sub ι) = r * rank U := by
  have ker : (Sub.comap t ⊥ : M.Sub (Fin r)) = ⊥ := bot_unique fun y hy => by
    have e : arAct M.toSMS.W t y = 0 := hy
    have := congrArg (arAct M.toSMS.W s) e
    rwa [arAct4, h.left_inv, arEqEval, map_zero] at this
  have := rankMapKer t (U.pow (Fin r))
  rw [ker, inf_bot_eq, FMS.rank_bot, add_zero, subEqCard2, Fintype.card_fin] at this
  exact this.symm
/-- 逐点验证x的等价条件。 -/ theorem dualIff_2 {U : M.Sub Unit} {x : ι → M.toSMS.W} :
    x ∈ submodPowerSeries b U ↔ x ∈ (U.pow ι).1 ∧ ∀ l : Module.Dual K M.toSMS.W, (fun i => l (x i)) ∈ b := by
  obtain ⟨t, s, h⟩ := existsMatrixFinrank_2 b
  rw [← h.leAntisymmSubmodEq]
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨Sub.arMemLe t U ⟨y, hy, rfl⟩, fun l => ?_⟩
    have e : (t *ᵥ fun j => l (y j)) = ∑ j, l (y j) • fun i => t i j := by
      funext i
      simp [mulVec, dotProduct, mul_comm]
    rw [arithmeticActionEq_85, e]
    exact b.sum_mem fun j _ => b.smul_mem _ (h.wMembership_3 j)
  · rintro ⟨hx, hl⟩
    refine ⟨arAct _ s x, Sub.arMemLe s U ⟨x, hx, rfl⟩, funext fun i => ?_⟩
    refine Module.eval_apply_injective K (LinearMap.ext fun l => ?_)
    have e := arithmeticActionEq_85 l t (arAct _ s x)
    rw [arithmeticActionEq_85 l s, h.fix _ (hl l)] at e
    exact congrFun e i
end APF.PPM.WittGeo.EvalQ
end
end

section -- P.M32817
open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.PPM.WittGeo
open FMS SMS
variable {K : Type} [Field K] {M : FMS.{0} K}
namespace SASupp
variable {ι : Type} (G : SASupp M ι)
/-- 改写后证明 G.midFldGt Set.univ = ⊤。 -/ theorem univEqTop : G.midFldGt Set.univ = ⊤ := by rw [midFldGt, univEqOne2, Sub.aId4]
end SASupp
section monotoneL
variable {ι : Type} [Fintype ι]
/-- 构造满足子模条件的 S。 -/ theorem subEqEval (b : Submodule K (ι → K)) (U : M.Sub Unit) : ∃ S : M.Sub ι,
    S.1 = Submodule.span K {x | ∃ v ∈ b, ∃ w : M.toSMS.W, (fun _ : Unit => w) ∈ U.1 ∧ x = fun i => v i • w} := let ⟨_, _, h⟩ := EvalQ.existsMatrixFinrank_2 b
  ⟨_, h.leAntisymmSubmodEq U⟩
/-- 以 (subEqEval b U).choose 定义此量。 -/ def single2 (b : Submodule K (ι → K)) (U : M.Sub Unit) : M.Sub ι := (subEqEval b U).choose
/-- 求出 (single2 b U).1 的等价表达式。 -/ private theorem singleEqEq_11 (b : Submodule K (ι → K)) (U : M.Sub Unit) : (single2 b U).1 = EvalQ.submodPowerSeries b U :=
  (subEqEval b U).choose_spec
/-- 改写后证明single2的等价条件。 -/ theorem singleEqIffScalarColumnImage {b : Submodule K (ι → K)} {U : M.Sub Unit} {S : M.Sub ι} :
    single2 b U ≤ S ↔ ∀ v ∈ b, U.colImage v ≤ S := by
  rw [Sub.iffIffConst, singleEqEq_11, Submodule.span_le]
  exact ⟨fun h v hvAux x hx => h ⟨v, hvAux, Sub.scalarImIff.1 hx⟩, fun h x ⟨v, hvAux, hx⟩ => h v hvAux (Sub.scalarImIff.2 hx)⟩
/-- 求出 single2 (b ⊔ b') U 的等价表达式。 -/ theorem singleEqEq_5 (b b' : Submodule K (ι → K)) (U : M.Sub Unit) : single2 (b ⊔ b') U = single2 b U ⊔ single2 b' U := by
  refine le_antisymm (singleEqIffScalarColumnImage.2 fun v hvAux x hx => ?_) (sup_le
    (singleEqIffScalarColumnImage.2 fun v hvAux => singleEqIffScalarColumnImage.1 le_rfl v (Submodule.mem_sup_left hvAux))
    (singleEqIffScalarColumnImage.2 fun v hvAux => singleEqIffScalarColumnImage.1 le_rfl v (Submodule.mem_sup_right hvAux)))
  obtain ⟨c, hc, c', hc', rfl⟩ := Submodule.mem_sup.1 hvAux
  obtain ⟨w, hw, rfl⟩ := Sub.scalarImIff.1 hx
  exact Submodule.mem_sup.2 ⟨_, singleEqIffScalarColumnImage.1 le_rfl c hc (Sub.scalarImIff.2 ⟨w, hw, rfl⟩),
    _, singleEqIffScalarColumnImage.1 le_rfl c' hc' (Sub.scalarImIff.2 ⟨w, hw, rfl⟩), funext fun i => (add_smul _ _ _).symm⟩
/-- 求出 single2 (b ⊓ b') U 的等价表达式。 -/ theorem singleEqEq_3 (b b' : Submodule K (ι → K)) (U : M.Sub Unit) : single2 (b ⊓ b') U = single2 b U ⊓ single2 b' U :=
  Sub.ext fun x => by
    simp only [Sub.subMatEq, Submodule.mem_inf, singleEqEq_11, EvalQ.dualIff_2, forall_and]
    exact and_and_left
/-- 求出 rank (single2 b U) 的等价表达式。 -/ theorem singleEqRk (b : Submodule K (ι → K)) (U : M.Sub Unit) : rank (single2 b U) = Module.finrank K b * rank U := by
  obtain ⟨t, s, h⟩ := EvalQ.existsMatrixFinrank_2 b
  rw [← h.subEqMul_2 U]
  exact congrArg rank (Subtype.ext ((singleEqEq_11 b U).trans (h.leAntisymmSubmodEq U).symm))
end monotoneL
section Matrix2g
variable {κ : Type} [Fintype κ] {A B : M.Sub κ}
end Matrix2g
end APF.PPM.WittGeo
end
end

section -- P.M31764
open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.PPM.WittGeo
open FMS SMS
section CoeffH
variable {B : Type} [Fintype B]
namespace BindD
variable (P : BindD)
/-- 给出 subringAux_55 的逐点定义。 -/ def subringAux_55 (G : Set (B → ℝ)) : Set (srA B) := P.sr49 ∩ {ω | (fun β => (ω β).2) ∈ G}
/-- 以 P.sr49 ∩ {ω | P.y ω ∈ G} 定义此量。 -/ def subringAux_124 (G : Set (B → ℝ)) : Set (srA B) := P.sr49 ∩ {ω | P.y ω ∈ G}
/-- 将 ε_pos、cardDepLe 等组织成一组数据。 -/ structure SrLam (j : B → ℕ) (κ : ℝ) : Prop where
  ε_pos : 0 < P.ε
  cardDepLe : 100 * (Fintype.card B + 1) * P.ε ≤ 1
  variableChangeEq : P.Δ = P.ε * P.N
  facBd : 8 ≤ P.ε * P.Δ
  cartanMatrixPosDef : 0 < P.A
  hMulBound_2 : 5 * P.N ≤ P.R
  r_pos : 0 < P.r
  hMulBound_9 : ∀ G : Set (B → ℝ), MeasurableSet G → (∀ x ∈ G, ∀ β, 0 ≤ x β ∧ x β ≤ 4 * P.N) →
    |(exCastSubmat j κ).real (P.subringAux_55 G) - P.r * volume.real G| ≤ 10 * Fintype.card B * P.ε * (P.r * volume.real G)
  hMulBound_18 : ∀ G : Set (B → ℝ), MeasurableSet G → (∀ x ∈ G, ∀ β, 0 ≤ x β ∧ x β ≤ 4 * P.N) →
    |(exCastSubmat j κ).real (P.subringAux_124 G) - P.r * volume.real G| ≤ 10 * Fintype.card B * P.ε * (P.r * volume.real G)
  tail : (exCastSubmat j κ).real {ω | ∃ β, P.R ≤ (ω β).2} ≤ P.ε ^ 2 * (P.r * P.Δ ^ Fintype.card B)
  hValueNonneg_16 : 0 ≤ P.s
  completionE : ∀ β, P.s ≤ (P.A + P.Δ) / (j β + 1) - 5 * P.N - 15
  small : Real.exp (-P.s ^ 2 / (4 * κ)) * (3 * P.N) ^ Fintype.card B ≤ P.ε ^ 2 * P.Δ ^ Fintype.card B
end BindD
/-- 用和式定义 CoeffEvalH。 -/ def CoeffEvalH (τ : B → ℝ) (c N : ℝ) : Set (B → ℝ) := {x | (∀ β, 0 ≤ x β) ∧ ∑ β, x β < N ∧ ∑ β, τ β * x β ≤ c}
/-- 以 CoeffEvalH 0 0 N 定义此量。 -/ def coeffCond (B : Type) [Fintype B] (N : ℝ) : Set (B → ℝ) := CoeffEvalH 0 0 N
end CoeffH
section Geometry
variable {B : Type} [Fintype B] [DecidableEq B] (p : ℕ) [Fact p.Prime]
variable {p} {j : B → ℕ}
namespace MatZeroLocus
variable {Ω : FMS.{0} (midCl p)} {κ : ℝ} (X : MatZeroLocus p Ω j κ)
/-- 以 RLat.rel (X.M P) (X.psIdl P) 定义此量。 -/ def analyticAtA (P : BindD) : ℝ := RLat.rel (X.M P) (X.psIdl P)
end MatZeroLocus
/-- 将 N、a 等组织成一组数据。 -/ structure LiftSubLiftInfCellData {M : FMS.{0} (midCl p)} {c : ℕ} (w : SubRead M j c) (s : ℕ) (η : ℝ) where
  N : FMS.{0} (midCl p)
  a : SAEndCell N j
  lift : M.Sub Unit → N.Sub Unit
  lift_inf : ∀ S S', lift (S ⊓ S') = lift S ⊓ lift S'
  lift_top : lift ⊤ = ⊤
  hLiftBound : ∀ S, rank S ≤ rank (lift S)
  logLePow : ∀ S, rank (lift S) ≤ (1 + η) * rank S
  liftBd : ∀ d, a.G.midFldGt {d} ≤ lift (w.G.midFldGt {h | ∀ β, h β * p ^ j β ≤ d β ∧ d β ≤ h β * p ^ j β + s})
  liftLePow : ∀ H : Set (B → ℕ), lift (w.G.midFldGt H) ≤ a.G.midFldGt {d | ∃ h ∈ H, ∀ β, h β * p ^ j β ≤ d β ∧ d β ≤ h β * p ^ j β + s}
  move : ∀ ε d, (a.G.midFldGt {d}).sub3 (idealSpan a.T ε) ≤ lift ((w.G.midFldGt {h | ∀ β, h β * p ^ j β ≤ d β + c * p ^ j β}).sub3 (w.U ε).1)
/-- 将 N、a 等组织成一组数据。 -/ structure distLeAdd {Ω : FMS.{0} (midCl p)} {κ : ℝ} (X : MatZeroLocus p Ω j κ) (P : BindD) (D : ℕ) where
  N : FMS.{0} (midCl p)
  a : SAEndCell N j
  lift : Ω.Sub Unit → N.Sub Unit
  mono : Monotone lift
  lift_inf : ∀ S S', X.smMat5 P ≤ S' → lift (S ⊓ S') = lift S ⊓ lift S'
  hLiftEq : ∀ S, lift (S ⊓ X.M P ⊔ X.smMat5 P) = lift S
  lift_top : lift ⊤ = ⊤
  hLiftBound : ∀ S, rank (S ⊓ X.M P) - rank (S ⊓ X.smMat5 P) ≤ rank (lift S)
  logLePow : ∀ S, rank (lift S) ≤ rank (S ⊓ X.M P) - rank (S ⊓ X.smMat5 P) + P.ε ^ 2 * (P.r * P.Δ ^ Fintype.card B)
  top : ∀ d, a.G.π d ≠ 0 → ∀ β, comapA p j D d β ≤ P.R + P.Δ + 2
  liftBound_2 : ∀ d, a.G.midFldGt {d} ≤ lift (X.C.cell (P.srCl ∩ {ω | ∀ β, |P.y ω β - comapA p j D d β| ≤ 2}))
  liftLeComap : ∀ E, MeasurableSet E → lift (X.C.cell E) ≤ a.G.midFldGt {d | ∃ ω ∈ E ∩ P.srCl, ∀ β, |P.y ω β - comapA p j D d β| ≤ 2}
  move : ∀ (z : B → ℤ) (T : Finset B) d (c : ℝ), c ≤ ∑ β ∈ T, (P.A + P.Δ - 3 - comapA p j D d β) →
    (a.G.midFldGt {d}).sub3 (idealSpan a.T (WCP.wittVec2 p (midCl p) z)) ≤ lift (X.Y z (eval3 T) 0 c)
end Geometry
end APF.PPM.WittGeo
end
end

section -- P.M89446
open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.PPM.WittGeo
open FMS SMS
variable {B : Type} [Fintype B]
/-- 改写后证明 (CoeffEvalH τ c N) 的集合的可测性。 -/ theorem measurableSetAux_3 (τ : B → ℝ) (c N : ℝ) : MeasurableSet (CoeffEvalH τ c N) := by
  have h₁ : MeasurableSet {x : B → ℝ | ∀ β, 0 ≤ x β} := by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun β => measurableSet_le measurable_const (measurable_pi_apply β)
  have h₂ : MeasurableSet {x : B → ℝ | ∑ β, x β < N} := measurableSet_lt (by fun_prop) measurable_const
  have h₃ : MeasurableSet {x : B → ℝ | ∑ β, τ β * x β ≤ c} := measurableSet_le (by fun_prop) measurable_const
  exact h₁.inter (h₂.inter h₃)
/-- 逐步推得 0 ≤ x β 等条件。 -/ theorem singleLeSumMemUnivMem (τ : B → ℝ) (c N : ℝ) : ∀ x ∈ CoeffEvalH τ c N, ∀ β, 0 ≤ x β ∧ x β ≤ N := fun _ hx β =>
  ⟨hx.1 β, (Finset.single_le_sum (fun β _ => hx.1 β) (Finset.mem_univ β)).trans hx.2.1.le⟩
/-- 证明 volume (CoeffEvalH τ c N) ≠ ⊤。 -/ theorem volumeNeTop (τ : B → ℝ) (c N : ℝ) : volume (CoeffEvalH τ c N) ≠ ⊤ := by
  have h : CoeffEvalH τ c N ⊆ Set.Icc 0 fun _ => N := fun x hx =>
    ⟨fun β => (singleLeSumMemUnivMem τ c N x hx β).1, fun β => (singleLeSumMemUnivMem τ c N x hx β).2⟩
  exact ne_top_of_le_ne_top isCompact_Icc.measure_ne_top (measure_mono h)
/-- 给出 volume.real (CoeffEvalH τ c N) 的上界。 -/ theorem volumeBound {τ : B → ℝ} {c c' N N' : ℝ} (hc : c ≤ c') (hN : N ≤ N') :
    volume.real (CoeffEvalH τ c N) ≤ volume.real (CoeffEvalH τ c' N') :=
  measureReal_mono (fun _ hx => ⟨hx.1, hx.2.1.trans_le hN, hx.2.2.trans hc⟩) (volumeNeTop τ c' N')
/-- 给出 (N / Fintype.card B) ^ Fintype.card B 的上界。 -/
theorem cardLeVolume {N : ℝ} (hN : 0 < N) : (N / Fintype.card B) ^ Fintype.card B ≤ volume.real (coeffCond B N) := by
  have prodMulDistribHprod : volume.real (Set.univ.pi fun _ : B => Set.Ico (0 : ℝ) (N / Fintype.card B)) = (N / Fintype.card B) ^ Fintype.card B := by
    rw [measureReal_def, Real.volume_pi_Ico_toReal (a := fun _ => 0) fun _ => by positivity]
    simp only [sub_zero, Finset.prod_const, Finset.card_univ]
  rw [← prodMulDistribHprod]
  refine measureReal_mono (fun x hx => ⟨fun β => (hx β trivial).1, ?_, by simp⟩) (volumeNeTop _ _ _)
  rcases isEmpty_or_nonempty B with hB | hB
  · simpa using hN
  · have hb : (Fintype.card B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    calc ∑ β, x β < ∑ _β : B, N / Fintype.card B := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun β _ => (hx β trivial).2
      _ = N := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          field_simp
/-- 化简后得到 volume.real (coeffCond B N) 为正。 -/ theorem volumePos {N : ℝ} (hN : 0 < N) : 0 < volume.real (coeffCond B N) := by
  refine lt_of_lt_of_le ?_ (cardLeVolume hN)
  rcases Nat.eq_zero_or_pos (Fintype.card B) with h | h
  · simp [h]
  · positivity
/-- 给出 volume.real (CoeffEvalH τ c' N') 的上界。 -/ private theorem volumeBound_5 {τ : B → ℝ} {c c' N N' t : ℝ} (β : B) (ht : 0 ≤ t) (hN₀ : 0 ≤ N')
    (hc : c' ≤ c + τ β * t) (hN : N' ≤ N + t) : volume.real (CoeffEvalH τ c' N') ≤ volume.real (CoeffEvalH τ c N) + t * N' ^ (Fintype.card B - 1) := by
  classical
  let e : B → ℝ := Pi.single β (-t)
  let signE : Set (B → ℝ) := (fun x => x + e) ⁻¹' CoeffEvalH τ c N
  let thin : Set (B → ℝ) := Set.Icc 0 (Function.update (fun _ => N') β t)
  have hfarAux : volume signE = volume (CoeffEvalH τ c N) := measure_preimage_add_right _ _ _
  have consValFinOne : volume.real thin = t * N' ^ (Fintype.card B - 1) := by
    have hle : (0 : B → ℝ) ≤ Function.update (fun _ => N') β t := le_update_iff.mpr ⟨ht, fun _ _ => hN₀⟩
    rw [measureReal_def, Real.volume_Icc_pi_toReal hle]
    simp [Finset.prod_update_of_mem (Finset.mem_univ β), Finset.card_sdiff]
  have hsub : CoeffEvalH τ c' N' ⊆ signE ∪ thin := by
    intro x hx
    rcases le_total (x β) t with h | h
    · exact Or.inr ⟨hx.1, le_update_iff.mpr ⟨h, fun γ _ => (singleLeSumMemUnivMem τ c' N' x hx γ).2⟩⟩
    · refine Or.inl ⟨fun γ => ?_, ?_, ?_⟩
      · by_cases hγ : γ = β
        · subst hγ
          simpa [e] using h
        · simpa [e, hγ] using hx.1 γ
      · have h₁ : ∑ γ, (x + e) γ = ∑ γ, x γ - t := by
          simp [e, Finset.sum_add_distrib, sub_eq_add_neg]
        have := hx.2.1
        rw [h₁]
        linarith
      · have h₁ : ∑ γ, τ γ * (x + e) γ = ∑ γ, τ γ * x γ - τ β * t := by
          simp [e, mul_add, Finset.sum_add_distrib, sub_eq_add_neg, Pi.single_apply]
        have := hx.2.2
        rw [h₁]
        linarith
  have hfin : volume (signE ∪ thin) ≠ ⊤ := measure_union_ne_top (hfarAux ▸ volumeNeTop τ c N) isCompact_Icc.measure_ne_top
  -- 把所需的比较拆成以下逐项可验证的关系。
  calc volume.real (CoeffEvalH τ c' N') ≤ volume.real (signE ∪ thin) := measureReal_mono hsub hfin
    _ ≤ volume.real signE + volume.real thin := measureReal_union_le _ _
    _ = _ := by rw [consValFinOne, measureReal_def, hfarAux, measureReal_def]
/-- 给出 2 * s * (N + s) ^ (Fintype.card B - 1) 的上界。 -/ private theorem cardBound_179 [Nonempty B] {N s : ℝ} (hN : 0 < N) (hs : 0 ≤ s) (hsN : s ≤ N) :
    2 * s * (N + s) ^ (Fintype.card B - 1) ≤ (2 * Fintype.card B) ^ Fintype.card B * (s / N) * volume.real (coeffCond B N) := by
  obtain ⟨b, hb⟩ : ∃ b, Fintype.card B = b + 1 := Nat.exists_eq_succ_of_ne_zero Fintype.card_ne_zero
  have hvAux := cardLeVolume (B := B) hN
  have hb₀ : (Fintype.card B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  calc 2 * s * (N + s) ^ (Fintype.card B - 1) ≤ 2 * s * (2 * N) ^ (Fintype.card B - 1) := by
        gcongr
        linarith
    _ = s / N * (2 * N) ^ Fintype.card B := by
        rw [hb, Nat.add_sub_cancel, pow_succ]
        field_simp
    _ = (2 * Fintype.card B) ^ Fintype.card B * (s / N) * (N / Fintype.card B) ^ Fintype.card B := by
        rw [mul_right_comm, ← mul_pow, mul_comm (s / N)]
        congr 2
        field_simp
    _ ≤ _ := by gcongr
/-- 选取 C 使 0 ≤ C。 -/ theorem volumeBound_2 (B : Type) [Fintype B] : ∃ C : ℝ, 0 ≤ C ∧ ∀ N s : ℝ, 0 < N → 0 ≤ s → s ≤ N →
    volume.real (coeffCond B (N + s)) ≤ (1 + C * (s / N)) * volume.real (coeffCond B N) ∧ ∀ (τ : B → ℝ) (c : ℝ), (∀ β, 0 ≤ τ β ∧ τ β ≤ 1) → (∃ β, 1 / 2 ≤ τ β) →
      volume.real (CoeffEvalH τ (c + s) (N + s)) ≤ volume.real (CoeffEvalH τ c N) + C * (s / N) * volume.real (coeffCond B N) := by
  refine ⟨(2 * Fintype.card B) ^ Fintype.card B, by positivity, fun N s hN hs hsN => ⟨?_, ?_⟩⟩
  · rw [add_mul, one_mul]
    rcases isEmpty_or_nonempty B with hB | hB
    · have h : coeffCond B (N + s) ⊆ coeffCond B N := fun x hx => ⟨hx.1, by simpa using hN, hx.2.2⟩
      exact (measureReal_mono h (volumeNeTop _ _ _)).trans (le_add_of_nonneg_right (by positivity))
    · have h := volumeBound_5 (τ := 0) (c := 0) (c' := 0) (N := N) (N' := N + s) (t := 2 * s) hB.some
        (by positivity) (by positivity) (by simp) (by linarith)
      exact h.trans (add_le_add le_rfl (cardBound_179 hN hs hsN))
  · rintro τ c - ⟨β, hβ⟩
    have : Nonempty B := ⟨β⟩
    have h := volumeBound_5 (τ := τ) (c := c) (c' := c + s) (N := N) (N' := N + s) (t := 2 * s) β
      (by positivity) (by positivity) (by nlinarith) (by linarith)
    exact h.trans (add_le_add le_rfl (cardBound_179 hN hs hsN))
/-- 证明 {a : σ →₀ ℕ | ∀ v, a v ≤ n}.Finite。 -/ private theorem ncardLeCard2 {σ : Type} [Fintype σ] (n : ℕ) : {a : σ →₀ ℕ | ∀ v, a v ≤ n}.Finite := by
  have h : {f : σ → ℕ | ∀ v, f v ≤ n}.Finite := Set.Finite.pi' fun _ => Set.finite_Iic n
  exact h.preimage DFunLike.coe_injective.injOn
/-- 给出 pts 的逐点定义。 -/ def pts (w τ : B → ℝ) (c N : ℝ) : Set (B →₀ ℕ) := {a | (fun β => a β / w β) ∈ CoeffEvalH τ c N}
/-- 逐步推得 (pts w τ c N).Finite。 -/ theorem pts_2 {w : B → ℝ} (hw : ∀ β, 1 ≤ w β) (τ : B → ℝ) (c N : ℝ) : (pts w τ c N).Finite := by
  obtain ⟨n, hn⟩ := Finite.exists_le fun β => ⌈N * w β⌉₊
  refine (ncardLeCard2 n).subset fun a ha β => le_trans ?_ (hn β)
  have h : (a β : ℝ) / w β ≤ N := (singleLeSumMemUnivMem τ c N _ ha β).2
  rw [div_le_iff₀ (one_pos.trans_le (hw β))] at h
  exact_mod_cast h.trans (Nat.le_ceil _)
/-- 给出 box 的逐点定义。 -/ private def box (w : B → ℝ) (a : B →₀ ℕ) : Set (B → ℝ) :=
  Set.univ.pi fun β => Set.Ico (a β / w β) ((a β + 1) / w β)
omit [Fintype B] in
/-- 逐步推得和的等价条件。 -/ private theorem piGtIcc {w : B → ℝ} (hw : ∀ β, 1 ≤ w β) {a : B →₀ ℕ} {x : B → ℝ} :
    x ∈ box w a ↔ ∀ β, (a β : ℝ) ≤ x β * w β ∧ x β * w β < a β + 1 := by
  refine Set.mem_univ_pi.trans (forall_congr' fun β => ?_)
  rw [Set.mem_Ico, div_le_iff₀ (one_pos.trans_le (hw β)), lt_div_iff₀ (one_pos.trans_le (hw β))]
/-- 清除分母后证明 (∏ β, w β) * volume.real (box w a) = 1。 -/
private theorem volumeEqOne_2 {w : B → ℝ} (hw : ∀ β, 1 ≤ w β) (a : B →₀ ℕ) : (∏ β, w β) * volume.real (box w a) = 1 := by
  have hw₀ : ∀ β, 0 < w β := fun β => one_pos.trans_le (hw β)
  have hle : (fun β => (a β : ℝ) / w β) ≤ fun β => (a β + 1) / w β := fun β =>
    div_le_div_of_nonneg_right (by linarith) (hw₀ β).le
  rw [measureReal_def, box, Real.volume_pi_Ico_toReal hle, ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun β _ => ?_
  have := (hw₀ β).ne'
  field_simp
  ring
/-- 改写后证明 volume (box w a) ≠ ⊤。 -/ private theorem volumeNeTop_2 (w : B → ℝ) (a : B →₀ ℕ) : volume (box w a) ≠ ⊤ := by
  rw [box, Real.volume_pi_Ico]
  exact ENNReal.prod_ne_top fun _ _ => ENNReal.ofReal_ne_top
/-- 利用外延性证明左端表达式等于 S.card。 -/ private theorem volumeEqCard {w : B → ℝ} (hw : ∀ β, 1 ≤ w β) (S : Finset (B →₀ ℕ)) :
    (∏ β, w β) * volume.real (⋃ a ∈ S, box w a) = S.card := by
  have hdisj : (S : Set (B →₀ ℕ)).PairwiseDisjoint (box w) := by
    intro a _ a' _ hNeA
    refine Set.disjoint_left.mpr fun x hx hx' => hNeA (Finsupp.ext fun β => ?_)
    obtain ⟨h₁, h₂⟩ := (piGtIcc hw).mp hx β
    obtain ⟨h₃, h₄⟩ := (piGtIcc hw).mp hx' β
    have h₅ : a β < a' β + 1 := by exact_mod_cast h₁.trans_lt h₄
    have h₆ : a' β < a β + 1 := by exact_mod_cast h₃.trans_lt h₂
    omega
  rw [measureReal_biUnion_finset hdisj (fun a _ => MeasurableSet.univ_pi fun _ => measurableSet_Ico)
    fun a _ => volumeNeTop_2 w a, Finset.mul_sum, Finset.sum_congr rfl fun a _ => volumeEqOne_2 hw a]
  simp
/-- 以 (pts w τ c N).ncard 为上界。 -/ theorem volumeLePts {w τ : B → ℝ} (hw : ∀ β, 1 ≤ w β) (hτ : ∀ β, 0 ≤ τ β) (c N : ℝ) :
    (∏ β, w β) * volume.real (CoeffEvalH τ c N) ≤ (pts w τ c N).ncard := by
  have hw₀ : ∀ β, 0 < w β := fun β => one_pos.trans_le (hw β)
  have hfin := pts_2 hw τ c N
  rw [Set.ncard_eq_toFinset_card _ hfin, ← volumeEqCard hw]
  refine mul_le_mul_of_nonneg_left (measureReal_mono (fun x hx => ?_) ?_) (Finset.prod_nonneg fun β _ => (hw₀ β).le)
  · let a : B →₀ ℕ := Finsupp.equivFunOnFinite.symm fun β => ⌊x β * w β⌋₊
    have ha : ∀ β, (a β : ℝ) ≤ x β * w β ∧ x β * w β < a β + 1 := fun β =>
      ⟨Nat.floor_le (mul_nonneg (hx.1 β) (hw₀ β).le), Nat.lt_floor_add_one _⟩
    have hle : ∀ β, (a β : ℝ) / w β ≤ x β := fun β => (div_le_iff₀ (hw₀ β)).mpr (ha β).1
    have hmem : a ∈ pts w τ c N := ⟨fun β => div_nonneg (Nat.cast_nonneg _) (hw₀ β).le, (Finset.sum_le_sum fun β _ => hle β).trans_lt hx.2.1,
        (Finset.sum_le_sum fun β _ => mul_le_mul_of_nonneg_left (hle β) (hτ β)).trans hx.2.2⟩
    exact Set.mem_biUnion (hfin.mem_toFinset.mpr hmem) ((piGtIcc hw).mpr ha)
  · exact (measure_biUnion_lt_top (Finset.finite_toSet _) fun a _ => (volumeNeTop_2 w a).lt_top).ne
/-- 给出 ((pts w τ c N).ncard : ℝ) 的上界。 -/ theorem ptsLeVolume {w τ : B → ℝ} (hw : ∀ β, 1 ≤ w β) (hτ : ∀ β, 0 ≤ τ β ∧ τ β ≤ 1) (c N : ℝ) :
    ((pts w τ c N).ncard : ℝ) ≤ (∏ β, w β) * volume.real (CoeffEvalH τ (c + Fintype.card B) (N + Fintype.card B)) := by
  have hw₀ : ∀ β, 0 < w β := fun β => one_pos.trans_le (hw β)
  have hfin := pts_2 hw τ c N
  rw [Set.ncard_eq_toFinset_card _ hfin, ← volumeEqCard hw]
  refine mul_le_mul_of_nonneg_left (measureReal_mono ?_ (volumeNeTop _ _ _))
    (Finset.prod_nonneg fun β _ => (hw₀ β).le)
  refine Set.iUnion₂_subset fun a ha x hx => ?_
  have hmem : a ∈ pts w τ c N := hfin.mem_toFinset.mp ha
  have hle : ∀ β, x β ≤ a β / w β + 1 := fun β => by
    have h₁ : x β < (a β + 1) / w β := (hx β trivial).2
    have h₂ : 1 / w β ≤ 1 := (div_le_one (hw₀ β)).mpr (hw β)
    rw [add_div] at h₁
    linarith
  refine ⟨fun β => (hmem.1 β).trans (hx β trivial).1, ?_, ?_⟩
  · calc ∑ β, x β ≤ ∑ β, (a β / w β + 1) := Finset.sum_le_sum fun β _ => hle β
      _ = ∑ β, a β / w β + Fintype.card B := by simp [Finset.sum_add_distrib]
      _ < N + Fintype.card B := add_lt_add_of_lt_of_le hmem.2.1 le_rfl
  · calc ∑ β, τ β * x β ≤ ∑ β, (τ β * (a β / w β) + 1) := Finset.sum_le_sum fun β _ => by
          have h₁ := mul_le_mul_of_nonneg_left (hle β) (hτ β).1
          have h₂ := (hτ β).2
          linarith
      _ = ∑ β, τ β * (a β / w β) + Fintype.card B := by simp [Finset.sum_add_distrib]
      _ ≤ c + Fintype.card B := add_le_add hmem.2.2 le_rfl
end APF.PPM.WittGeo
end
end

section -- P.M32309
open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.PPM.WittGeo.IntgGeLe
/-- 改写后证明连乘积的等式。 -/ theorem measureEq_40 {ι : Type} [Fintype ι] {E : Type} [MeasurableSpace E] (μ : Measure E) [SigmaFinite μ]
    (f : ι → E → ℝ) (h₀ : ∀ i x, 0 ≤ f i x) (hf : ∀ i, Integrable (f i) μ) : (Measure.pi fun i => μ.withDensity fun x => ENNReal.ofReal (f i x)) =
      (Measure.pi fun _ : ι => μ).withDensity fun ω => ENNReal.ofReal (∏ i, f i (ω i)) := by
  have : ∀ i, IsFiniteMeasure (μ.withDensity fun x => ENNReal.ofReal (f i x)) := fun i =>
    isFiniteMeasure_withDensity_ofReal (hf i).2
  refine Measure.pi_eq fun s hs => ?_
  have hint : Integrable (fun ω : ι → E => ∏ i, f i (ω i)) (Measure.pi fun i => μ.restrict (s i)) := Integrable.fintype_prod fun i => (hf i).restrict
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), Measure.restrict_pi_pi,
    ← ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun ω => Finset.prod_nonneg fun i _ => h₀ i _),
    integral_fintype_prod_eq_prod, ENNReal.ofReal_prod_of_nonneg fun i _ => integral_nonneg (h₀ i)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [withDensity_apply _ (hs i), ofReal_integral_eq_lintegral_ofReal (hf i).restrict (.of_forall (h₀ i))]
variable {B : Type} [Fintype B]
/-- 用和定义 gaussianPDFRealToNNReal。 -/ def gaussianPDFRealToNNReal (i : ℕ) (κ : ℝ) (u : ℝ × ℝ) : ℝ :=
  gaussianPDFReal 0 ((i + 1) * κ).toNNReal u.1 * gaussianPDFReal 0 ((i + 1) * κ).toNNReal u.2
/-- 用连乘积定义 charpolyE。 -/ def charpolyE (j : B → ℕ) (κ : ℝ) (ω : srA B) : ℝ := ∏ β, gaussianPDFRealToNNReal (j β) κ (ω β)
/-- 逐点验证特征多项式的等式。 -/ theorem volumeEq_2 (j : B → ℕ) {κ : ℝ} (hκ : 0 < κ) :
    exCastSubmat j κ = (volume : Measure (srA B)).withDensity fun ω => ENNReal.ofReal (charpolyE j κ ω) := by
  have hNeA : ∀ i : ℕ, ((i + 1) * κ).toNNReal ≠ 0 := fun i => (Real.toNNReal_pos.2 (addPos9 i hκ)).ne'
  have h₁ : ∀ i : ℕ, (gaussianReal 0 ((i + 1) * κ).toNNReal).prod (gaussianReal 0 ((i + 1) * κ).toNNReal) =
      (volume : Measure (ℝ × ℝ)).withDensity fun u => ENNReal.ofReal (gaussianPDFRealToNNReal i κ u) := fun i => by
    rw [gaussianReal_of_var_ne_zero _ (hNeA i), prod_withDensity (measurable_gaussianPDF _ _) (measurable_gaussianPDF _ _), Measure.volume_eq_prod]
    congr 1
    funext u
    rw [gaussianPDFRealToNNReal, ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
    rfl
  unfold exCastSubmat
  simp only [h₁]
  refine measureEq_40 volume (fun β => gaussianPDFRealToNNReal (j β) κ)
    (fun β u => mul_nonneg (gaussianPDFReal_nonneg _ _ _) (gaussianPDFReal_nonneg _ _ _)) fun β => ?_
  exact (integrable_gaussianPDFReal _ _).mul_prod (integrable_gaussianPDFReal _ _)
/-- 求出 gaussianPDFRealToNNReal i κ u 的等价表达式。 -/ theorem expEq_67 (i : ℕ) {κ : ℝ} (hκ : 0 < κ) (u : ℝ × ℝ) :
    gaussianPDFRealToNNReal i κ u = (2 * Real.pi * ((i + 1) * κ))⁻¹ * Real.exp (-(u.1 ^ 2 + u.2 ^ 2) / (2 * ((i + 1) * κ))) := by
  have hvAux := addPos9 i hκ
  have hpos : 0 ≤ 2 * Real.pi * ((i + 1) * κ) := by positivity
  simp only [gaussianPDFRealToNNReal, gaussianPDFReal, Real.coe_toNNReal _ hvAux.le, sub_zero]
  rw [mul_mul_mul_comm, ← mul_inv, Real.mul_self_sqrt hpos, ← Real.exp_add]
  congr 2
  ring
/-- 改写后证明 gaussianPDFRealToNNReal i κ u 为正。 -/ theorem valuePos_56 (i : ℕ) {κ : ℝ} (hκ : 0 < κ) (u : ℝ × ℝ) : 0 < gaussianPDFRealToNNReal i κ u := by
  rw [expEq_67 i hκ]
  positivity
/-- 清除分母后证明左端表达式等于 gaussianPDFRealToNNReal i 1 (A, 0) / σ ^ 2。 -/ theorem powEq_89 (i : ℕ) {σ : ℝ} (hσ : 0 < σ) (A : ℝ) :
    gaussianPDFRealToNNReal i (σ ^ 2) (A * σ, 0) = gaussianPDFRealToNNReal i 1 (A, 0) / σ ^ 2 := by
  rw [expEq_67 i (by positivity), expEq_67 i one_pos]
  have h : -((A * σ) ^ 2 + (0 : ℝ) ^ 2) / (2 * ((i + 1) * σ ^ 2)) = -(A ^ 2 + (0 : ℝ) ^ 2) / (2 * ((i + 1) * 1)) := by
    field_simp
    ring
  simp only [h]
  field_simp
/-- 选取 t 使 |t| ≤ 5 * ε。 -/ theorem mulEqExp_2 (i : ℕ) {κ ε A N : ℝ} (hκ : 0 < κ) (hε : 0 < ε) (hε' : ε ≤ 1 / 100) (hA : 0 ≤ A)
    (hAN : A * N = ε * κ) (hN : N ^ 2 ≤ ε ^ 2 * κ) {u : ℝ × ℝ} (h₁ : |u.1 - A| ≤ 4 * N) (h₂ : |u.2| ≤ 4 * N) :
    ∃ t, |t| ≤ 5 * ε ∧ gaussianPDFRealToNNReal i κ u = gaussianPDFRealToNNReal i κ (A, 0) * Real.exp t := by
  have hvAux := addPos9 i hκ
  refine ⟨-(u.1 ^ 2 - A ^ 2 + u.2 ^ 2) / (2 * ((i + 1) * κ)), ?_, ?_⟩
  · have hN₀ : 0 ≤ 4 * N := (abs_nonneg _).trans h₁
    have e₁ : (u.1 - A) ^ 2 ≤ (4 * N) ^ 2 := sq_le_sq' (abs_le.1 h₁).1 (abs_le.1 h₁).2
    have e₂ : u.2 ^ 2 ≤ (4 * N) ^ 2 := sq_le_sq' (abs_le.1 h₂).1 (abs_le.1 h₂).2
    have e₃ : A * (u.1 - A) ≤ A * (4 * N) := mul_le_mul_of_nonneg_left (abs_le.1 h₁).2 hA
    have e₄ : A * -(4 * N) ≤ A * (u.1 - A) := mul_le_mul_of_nonneg_left (abs_le.1 h₁).1 hA
    have e₅ : ε ^ 2 * κ ≤ 1 / 100 * (ε * κ) := by
      rw [sq, mul_assoc]
      exact mul_le_mul_of_nonneg_right hε' (by positivity)
    have e₆ : ε * κ ≤ ε * ((i + 1) * κ) := mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hκ.le (by simp)) hε.le
    have e₇ : 0 < ε * κ := by positivity
    rw [abs_div, abs_neg, abs_of_pos (mul_pos two_pos hvAux), div_le_iff₀ (mul_pos two_pos hvAux), abs_le]
    constructor
    · nlinarith [sq_nonneg (u.1 - A), sq_nonneg u.2]
    · nlinarith
  · rw [expEq_67 i hκ, expEq_67 i hκ, mul_assoc _ _ (Real.exp _), ← Real.exp_add]
    congr 2
    simp only
    ring
/-- 逐步推得特征多项式的比较关系。 -/ theorem charpolyEqCard (j : B → ℕ) {κ ε A N : ℝ} (hκ : 0 < κ) (hε : 0 < ε)
    (hε' : 100 * (Fintype.card B + 1) * ε ≤ 1) (hA : 0 ≤ A) (hAN : A * N = ε * κ) (hN : N ^ 2 ≤ ε ^ 2 * κ)
    {ω : srA B} (h : ∀ β, |(ω β).1 - A| ≤ 4 * N ∧ |(ω β).2| ≤ 4 * N) :
    |charpolyE j κ ω - charpolyE j κ fun _ => (A, 0)| ≤ 10 * Fintype.card B * ε * charpolyE j κ fun _ => (A, 0) := by
  have hb : (0 : ℝ) ≤ Fintype.card B * ε := by positivity
  choose t ht hd using fun β => mulEqExp_2 (j β) hκ hε (by nlinarith) hA hAN hN (h β).1 (h β).2
  have hsum : |∑ β, t β| ≤ Fintype.card B * (5 * ε) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    simpa using Finset.sum_le_card_nsmul Finset.univ _ _ fun β _ => ht β
  have hpos : 0 < charpolyE j κ fun _ => (A, 0) := Finset.prod_pos fun β _ => valuePos_56 _ hκ _
  have heq : charpolyE j κ ω = (charpolyE j κ fun _ => (A, 0)) * Real.exp (∑ β, t β) := by
    simp only [charpolyE, hd, Finset.prod_mul_distrib, Real.exp_sum]
  have hexpAux := Real.abs_exp_sub_one_le (x := ∑ β, t β) (by nlinarith)
  rw [heq, ← mul_sub_one, abs_mul, abs_of_pos hpos, mul_comm]
  exact mul_le_mul_of_nonneg_right (by linarith) hpos.le
/-- 以 η * volume.real S 为上界。 -/ theorem depLeCard (j : B → ℕ) {κ ϱ η : ℝ} (hκ : 0 < κ) {S : Set (srA B)} (hS : MeasurableSet S)
    (hfin : volume S ≠ ⊤) (h : ∀ ω ∈ S, |charpolyE j κ ω - ϱ| ≤ η) :
    |(exCastSubmat j κ).real S - ϱ * volume.real S| ≤ η * volume.real S := by
  have hmeas : Measurable (charpolyE j κ) := by
    unfold charpolyE gaussianPDFRealToNNReal
    fun_prop
  have h₀ : ∀ ω, 0 ≤ charpolyE j κ ω := fun ω => Finset.prod_nonneg fun β _ => (valuePos_56 _ hκ _).le
  have hc : ∀ c : ℝ, IntegrableOn (fun _ => c) S volume := fun c => integrableOn_const hfin
  have hint : IntegrableOn (charpolyE j κ) S volume := Measure.integrableOn_of_bounded (M := η + |ϱ|) hfin hmeas.aestronglyMeasurable
      ((ae_restrict_iff' hS).2 (.of_forall fun ω hω => by
        have := abs_sub_abs_le_abs_sub (charpolyE j κ ω) ϱ
        have := h ω hω
        rw [Real.norm_eq_abs]
        linarith))
  have hRealEqTrue : (exCastSubmat j κ).real S = ∫ ω in S, charpolyE j κ ω := by
    rw [volumeEq_2 j hκ, Measure.real, withDensity_apply _ hS,
      ← ofReal_integral_eq_lintegral_ofReal hint (.of_forall h₀), ENNReal.toReal_ofReal (integral_nonneg h₀)]
  have hsub : ∫ ω in S, (charpolyE j κ ω - ϱ) = (exCastSubmat j κ).real S - ϱ * volume.real S := by
    rw [integral_sub hint (hc ϱ), hRealEqTrue, setIntegral_const, smul_eq_mul, mul_comm]
  rw [← hsub]
  exact norm_setIntegral_le_of_norm_le_const (f := fun ω => charpolyE j κ ω - ϱ) hfin.lt_top h
end APF.PPM.WittGeo.IntgGeLe
end
end

section -- P.M21864
open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.PPM.WittGeo
open FMS SMS
variable {B : Type} [Fintype B] [DecidableEq B] {p : ℕ} [Fact p.Prime]
/-- 求出 Fintype.card (sm39 p j s) 的等价表达式。 -/ private theorem cardEqNcard (j s : B → ℕ) :
    Fintype.card (sm39 p j s) = {I : WCP.ProjH (elimInrDep j) | ∀ β, WCP.domDeg p I β ≤ s β}.ncard :=
  Nat.card_eq_fintype_card.symm.trans (Nat.card_coe_set_eq {I : WCP.ProjH (elimInrDep j) | ∀ β, WCP.domDeg p I β ≤ s β})
/-- 化简后得到 Fintype.card (sm39 p j s) 为正。 -/ private theorem cardPos_11 (j s : B → ℕ) : 0 < Fintype.card (sm39 p j s) :=
  Fintype.card_pos_iff.2 ⟨⟨0, fun β => by simp [WCP.domDeg]⟩⟩
/-- 选取 s 使 Nonempty (LiftSubLiftInfCellData w s η)。 -/ theorem existsOutPrime_2 (j : B → ℕ) (c : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ s : ℕ, ∀ (M : FMS.{0} (midCl p)) (w : SubRead M j c), Nonempty (LiftSubLiftInfCellData w s η) := by
  obtain ⟨s, castNonnegDivNonneg⟩ := ncardBd4 p (Fact.out : p.Prime).pos j (fun β => c * p ^ j β) hη
  rw [← cardEqNcard j s, ← cardEqNcard j fun β => s β + c * p ^ j β] at castNonnegDivNonneg
  refine ⟨Finset.univ.sup fun β => s β + c * p ^ j β, fun M w => ?_⟩
  have bound : ∀ β, s β + c * p ^ j β ≤ Finset.univ.sup fun β => s β + c * p ^ j β := fun β =>
    Finset.le_sup (f := fun β => s β + c * p ^ j β) (Finset.mem_univ β)
  have pos : (0 : ℝ) < Fintype.card (sm39 p j s) := Nat.cast_pos.2 (cardPos_11 j s)
  obtain ⟨C⟩ := algNumsEqConj w s
  obtain ⟨Z⟩ : Nonempty (ProbabilityRepMem.FldZeroZero C.𝕄 (Fintype.card (sm39 p j s) : ℝ)⁻¹) :=
    ProbabilityRepMem.tendstoNeRep C.𝕄 (Fintype.card (sm39 p j s) : ℝ≥0)⁻¹ (inv_ne_zero (Nat.cast_ne_zero.2 (cardPos_11 j s).ne'))
  obtain ⟨a, ha⟩ := ProbabilityRepMem.exRepSm C Z
  refine ⟨{ N := Z.N, a := a, lift := Z.lift, lift_inf := Z.infEqRk, lift_top := Z.liftEqCastSucc
            hLiftBound S := ?_, logLePow S := ?_, liftBd := ha.liftBd bound, liftLePow := ha.liftLePow bound, move := ha.move }⟩
  ·
    let incl : sm39 p j s → sm39 p j fun β => s β + c * p ^ j β := fun I => ⟨I.1, fun β => (I.2 β).trans le_self_add⟩
    have inj : Function.Injective incl := fun _ _ e => Subtype.ext (Subtype.mk.inj e)
    have low := Z.depLeLift (inv_pos.2 pos).le inj
      (fun x hx => C.base x fun I hI => hx I fun ⟨I', e⟩ => hI (e ▸ I'.2)) S
    rwa [inv_mul_cancel_left₀ pos.ne'] at low
  ·
    have nonneg : 0 ≤ rank S := ENNReal.toReal_nonneg
    refine (Z.liftLeDep (inv_pos.2 pos).le S).trans ?_
    rw [← mul_assoc, inv_mul_eq_div]
    exact mul_le_mul_of_nonneg_right ((div_le_iff₀ pos).2 castNonnegDivNonneg) nonneg
end APF.PPM.WittGeo
end
end

section -- P.M59107
open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.PPM.WittGeo
open FMS SMS
variable {B : Type} [Fintype B]
namespace BindD
variable (P : BindD)
/-- 证明 (P.subringAux_55 G) 的集合的可测性。 -/ theorem measurableSetSubring_6 {G : Set (B → ℝ)} (h : MeasurableSet G) : MeasurableSet (P.subringAux_55 G) :=
  P.msSetSr4.inter ((by fun_prop : Measurable fun (ω : srA B) β => (ω β).2) h)
/-- 证明 (P.subringAux_124 G) 的集合的可测性。 -/ theorem measurableSetSubring_5 {G : Set (B → ℝ)} (h : MeasurableSet G) : MeasurableSet (P.subringAux_124 G) :=
  P.msSetSr4.inter (P.msSr h)
/-- 利用外延性证明有限类型的基数的归属条件。 -/ private theorem volumeEqENNReal_10 (hΔ : 0 ≤ P.Δ) {g : ℝ × ℝ → ℝ}
    (hg : MeasurePreserving (fun u : ℝ × ℝ => (u.1 + u.2, g u)) volume volume)
    {G : Set (B → ℝ)} (h : MeasurableSet G) : volume (P.sr49 ∩ {ω : srA B | (fun β => g (ω β)) ∈ G}) = ENNReal.ofReal (P.Δ ^ Fintype.card B) * volume G := by
  have hmp := (volume_measurePreserving_arrowProdEquivProdArrow ℝ ℝ B).comp
    (measurePreserving_pi (fun _ : B => volume) (fun _ : B => volume) fun _ => hg)
  have prodMulDistribHprod : MeasurableSet (Set.univ.pi fun _ : B => Set.Ico P.A (P.A + P.Δ)) := MeasurableSet.univ_pi fun _ => measurableSet_Ico
  have hvol := hmp.measure_preimage (prodMulDistribHprod.prod h).nullMeasurableSet
  rw [Measure.volume_eq_prod (B → ℝ), Measure.prod_prod, Real.volume_pi_Ico] at hvol
  simp only [add_sub_cancel_left, Finset.prod_const, Finset.card_univ, ← ENNReal.ofReal_pow hΔ] at hvol
  rw [← hvol]
  congr 1
  ext ω
  simp [sr49, morGt, MeasurableEquiv.arrowProdEquivProdArrow, Equiv.arrowProdEquivProdArrow]
/-- 求出 volume (P.subringAux_55 G) 的等价表达式。 -/ theorem volumeEqENNReal_2 (hΔ : 0 ≤ P.Δ) {G : Set (B → ℝ)} (h : MeasurableSet G) :
    volume (P.subringAux_55 G) = ENNReal.ofReal (P.Δ ^ Fintype.card B) * volume G :=
  P.volumeEqENNReal_10 hΔ (g := Prod.snd) (measurePreserving_add_prod volume volume) h
/-- 求出 volume (P.subringAux_124 G) 的等价表达式。 -/ theorem volumeEqENNReal_5 (hΔ : 0 ≤ P.Δ) {G : Set (B → ℝ)} (h : MeasurableSet G) :
    volume (P.subringAux_124 G) = ENNReal.ofReal (P.Δ ^ Fintype.card B) * volume G := by
  refine P.volumeEqENNReal_10 hΔ (g := fun u => P.A + P.Δ - u.1) ?_ h
  have h₁ : MeasurePreserving (fun u : ℝ × ℝ => (u.1, u.1 + u.2)) volume volume := measurePreserving_prod_add volume volume
  have h₂ : MeasurePreserving (Prod.map (id : ℝ → ℝ) fun t : ℝ => P.A + P.Δ - t) volume volume :=
    (MeasurePreserving.id volume).prod (Measure.measurePreserving_sub_left volume _)
  exact h₂.comp ((Measure.measurePreserving_swap).comp h₁)
/-- 改写后证明有限类型的基数的比较关系。 -/ private theorem flat (j : B → ℕ) {κ : ℝ} (hκ : 0 < κ) (hε : 0 < P.ε)
    (hε' : 100 * (Fintype.card B + 1) * P.ε ≤ 1) (hA : 0 ≤ P.A) (hΔ : 0 ≤ P.Δ) (hAN : P.A * P.N = P.ε * κ)
    (hN : P.N ^ 2 ≤ P.ε ^ 2 * κ) (hr : P.r = (IntgGeLe.charpolyE j κ fun _ => (P.A, 0)) * P.Δ ^ Fintype.card B)
    {G : Set (B → ℝ)} (hG : ∀ x ∈ G, ∀ β, 0 ≤ x β ∧ x β ≤ 4 * P.N) {S : Set (srA B)} (hS : MeasurableSet S)
    (hvol : volume S = ENNReal.ofReal (P.Δ ^ Fintype.card B) * volume G)
    (prodMulDistribHprod : ∀ ω ∈ S, ∀ β, |(ω β).1 - P.A| ≤ 4 * P.N ∧ |(ω β).2| ≤ 4 * P.N) :
    |(exCastSubmat j κ).real S - P.r * volume.real G| ≤ 10 * Fintype.card B * P.ε * (P.r * volume.real G) := by
  have hFiniteRangeEq : volume G ≠ ⊤ := ne_top_of_le_ne_top (isCompact_Icc (a := 0) (b := fun _ => 4 * P.N)).measure_ne_top
      (measure_mono fun x hx => ⟨fun β => (hG x hx β).1, fun β => (hG x hx β).2⟩)
  have hfin : volume S ≠ ⊤ := hvol ▸ ENNReal.mul_ne_top ENNReal.ofReal_ne_top hFiniteRangeEq
  have hRealEqTrue : volume.real S = P.Δ ^ Fintype.card B * volume.real G := by
    rw [Measure.real, hvol, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hΔ _), Measure.real]
  have h := IntgGeLe.depLeCard j hκ hS hfin fun ω hω => IntgGeLe.charpolyEqCard j hκ hε hε' hA hAN hN (prodMulDistribHprod ω hω)
  rw [hRealEqTrue] at h
  simpa only [hr, mul_assoc] using h
end BindD
/-- 选取 A 使 1 ≤ A。 -/ private theorem oneLeExp_6 (b : ℕ) {n ε : ℝ} (hn : 0 < n) (hε : 0 < ε) :
    ∃ A : ℝ, 1 ≤ A ∧ 20 * n ≤ A ∧ Real.exp (-(A / (4 * n)) ^ 2) * 3 ^ b ≤ ε ^ 2 * ε ^ b := by
  have h₁ : Tendsto (fun A : ℝ => (A / (4 * n)) ^ 2) atTop atTop := (tendsto_pow_atTop two_ne_zero).comp (tendsto_id.atTop_div_const (by positivity))
  have h₂ : Tendsto (fun A : ℝ => Real.exp (-(A / (4 * n)) ^ 2) * 3 ^ b) atTop (𝓝 (0 * 3 ^ b)) := (Real.tendsto_exp_neg_atTop_nhds_zero.comp h₁).mul_const _
  rw [zero_mul] at h₂
  exact ((eventually_ge_atTop 1).and ((eventually_ge_atTop (20 * n)).and
    (h₂.eventually (eventually_le_nhds (by positivity))))).exists
/-- 选取 ρ 使 0 < ρ。 -/ private theorem powPos_11 (m a : ℝ) {c : ℝ} (hc : 0 < c) : ∃ ρ : ℝ, 0 < ρ ∧ a ≤ ρ ∧ m / ρ ^ 2 ≤ c := by
  have h : Tendsto (fun ρ : ℝ => m / ρ ^ 2) atTop (𝓝 0) := tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero)
  exact ((eventually_gt_atTop 0).and ((eventually_ge_atTop a).and (h.eventually (eventually_le_nhds hc)))).exists
/-- 清除分母后证明特征多项式的等式。 -/ private theorem charpolyEqEq (j : B → ℕ) (A d : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    (IntgGeLe.charpolyE j (σ ^ 2) fun _ => (A * σ, 0)) * (d * σ) ^ Fintype.card B * σ ^ Fintype.card B =
      (IntgGeLe.charpolyE j 1 fun _ => (A, 0)) * d ^ Fintype.card B := by
  simp only [IntgGeLe.charpolyE, IntgGeLe.powEq_89 _ hσ, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, mul_pow]
  field_simp
  ring
/-- 构造满足乘方条件的 A、ρ、v₀、σ₀。 -/ theorem volumeEq (j : B → ℕ) {ε : ℝ} (hε : 0 < ε) (hε' : 100 * (Fintype.card B + 1) * ε ≤ 1) :
    ∃ A ρ v₀ σ₀ : ℝ, 0 < A ∧ 0 < v₀ ∧ ∀ σ, σ₀ ≤ σ → ∃ P : BindD, P.A = A * σ ∧ P.N = ε / A * σ ∧ P.R = ρ * σ ∧
      P.ε = ε ∧ P.SrLam j (σ ^ 2) ∧ v₀ ≤ P.r * volume.real (coeffCond B P.N) := by
  set b := Fintype.card B with hb
  have hε₁ : ε ≤ 1 := by nlinarith [mul_nonneg (Nat.cast_nonneg b : (0 : ℝ) ≤ b) hε.le]
  obtain ⟨n, hn, hjn⟩ : ∃ n : ℝ, 0 < n ∧ ∀ β, (j β : ℝ) + 1 ≤ n :=
    ⟨(Finset.univ.sup j : ℕ) + 1, by positivity, fun β =>
      (add_le_add_left) (Nat.cast_le.2 (Finset.le_sup (Finset.mem_univ β))) 1⟩
  obtain ⟨A, hA₁, hAn, finsuppSingle_53⟩ := oneLeExp_6 b hn hε
  have hA : 0 < A := one_pos.trans_le hA₁
  set ν := ε / A with hν
  have hDivPos3 : 0 < ν := by positivity
  have hDivLeSelfEq_2 : ν ≤ ε := div_le_self hε.le hA₁
  have hMulEqMulDivCancel : A * ν = ε := by rw [hν]; field_simp
  set c := (IntgGeLe.charpolyE j 1 fun _ => (A, 0)) * (ε * ν) ^ b with hc
  have hc₀ : 0 < c := mul_pos (Finset.prod_pos fun β _ => IntgGeLe.valuePos_56 _ one_pos _) (by positivity)
  obtain ⟨ρ, hρ, htailAux_3, htail⟩ := powPos_11 (∑ β, ((j β : ℝ) + 1)) (5 * ν)
    (c := ε ^ 2 * (c * (ε * ν) ^ b)) (by positivity)
  have hv₀ : 0 < (ν / b) ^ b := by
    rcases Nat.eq_zero_or_pos b with h | h
    · simp [h]
    · positivity
  refine ⟨A, ρ, c * (ν / b) ^ b, max 3 (8 / (ε * (ε * ν))), hA, mul_pos hc₀ hv₀, fun σ hValGt => ?_⟩
  have hLeMaxLeftEq_16 : 3 ≤ σ := (le_max_left _ _).trans hValGt
  have hσ : 0 < σ := by linarith
  have hbig : 8 ≤ σ * (ε * (ε * ν)) := (div_le_iff₀ (by positivity)).1 ((le_max_right _ _).trans hValGt)
  let P : BindD :=
    { A := A * σ, N := ν * σ, Δ := ε * (ν * σ), R := ρ * σ, ε := ε, s := A * σ / (2 * n)
      r := (IntgGeLe.charpolyE j (σ ^ 2) fun _ => (A * σ, 0)) * (ε * (ν * σ)) ^ b }
  have hr : P.r * σ ^ b = c := by simpa only [P, hc, hb, mul_assoc] using charpolyEqEq j A (ε * ν) hσ
  have hr₀ : 0 < P.r := (mul_pos_iff_of_pos_right (pow_pos hσ b)).1 (hr ▸ hc₀)
  have hN : 0 < P.N := mul_pos hDivPos3 hσ
  have hΔ : 0 < P.Δ := mul_pos hε hN
  have hNBound_11 : P.Δ ≤ P.N := mul_le_of_le_one_left hN.le hε₁
  have hflatA := @P.flat B _ j (σ ^ 2) (by positivity) hε hε' (mul_pos hA hσ).le hΔ.le
    (show A * σ * (ν * σ) = ε * σ ^ 2 by rw [← hMulEqMulDivCancel]; ring)
    (show (ν * σ) ^ 2 ≤ ε ^ 2 * σ ^ 2 by rw [mul_pow]; gcongr) rfl
  refine ⟨P, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · refine
      { ε_pos := hε, cardDepLe := hε', variableChangeEq := rfl, cartanMatrixPosDef := mul_pos hA hσ
        facBd := show 8 ≤ ε * (ε * (ν * σ)) by linarith
        hMulBound_2 := show 5 * (ν * σ) ≤ ρ * σ by nlinarith
        r_pos := hr₀
        hMulBound_9 := fun G hG hG' => hflatA hG' (P.measurableSetSubring_6 hG) (P.volumeEqENNReal_2 hΔ.le hG) ?_
        hMulBound_18 := fun G hG hG' => hflatA hG' (P.measurableSetSubring_5 hG) (P.volumeEqENNReal_5 hΔ.le hG) ?_
        tail := ?_
        hValueNonneg_16 := show 0 ≤ A * σ / (2 * n) by positivity
        completionE := fun β => ?_
        small := ?_ }
    · rintro ω ⟨hvAux, hx⟩ β
      have h₁ := hvAux β
      have h₂ := hG' _ hx β
      simp only [morGt, abs_le] at h₁ h₂ ⊢
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]
    · rintro ω ⟨hvAux, hx⟩ β
      have h₁ := hvAux β
      have h₂ := hG' _ hx β
      simp only [morGt, BindD.y, abs_le] at h₁ h₂ ⊢
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]
    · refine (IntgGeLe.realLeSum j (by positivity) (mul_pos hρ hσ)).trans ?_
      have h₁ : P.r * P.Δ ^ b = c * (ε * ν) ^ b := by
        rw [← hr]
        simp only [P, mul_pow]
        ring
      rw [h₁, mul_pow, mul_div_mul_right _ _ (by positivity)]
      exact htail
    ·
      have hq : 5 * σ ≤ A * σ / (4 * n) := by
        rw [le_div_iff₀ (by positivity)]
        nlinarith
      have h₁ : A * σ / n ≤ (P.A + P.Δ) / (j β + 1) := div_le_div₀ (add_pos (mul_pos hA hσ) hΔ).le (le_add_of_nonneg_right hΔ.le) (by positivity) (hjn β)
      have h₂ : P.N ≤ σ := mul_le_of_le_one_left hσ.le (hDivLeSelfEq_2.trans hε₁)
      have h₃ : A * σ / n = 4 * (A * σ / (4 * n)) := by field_simp
      have h₄ : P.s = 2 * (A * σ / (4 * n)) := by
        simp only [P]
        field_simp
        norm_num
      linarith
    · have h₁ : -P.s ^ 2 / (4 * σ ^ 2) = -(A / (4 * n)) ^ 2 := by
        simp only [P]
        field_simp
        norm_num
      rw [h₁, show P.Δ = ε * P.N from rfl, mul_pow 3, mul_pow ε, ← mul_assoc, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right finsuppSingle_53 (pow_nonneg hN.le _)
  · have h₁ : c * (ν / b) ^ b = P.r * (P.N / b) ^ b := by
      rw [← hr, mul_assoc, ← mul_pow]
      congr 2
      simp only [P]
      ring
    rw [h₁]
    exact mul_le_mul_of_nonneg_left (cardLeVolume hN) hr₀.le
end APF.PPM.WittGeo
end
end

section -- P.M17319
open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.PPM.WittGeo
open FMS SMS
variable {B : Type} [Fintype B] [DecidableEq B] {p : ℕ} [Fact p.Prime] {j : B → ℕ} {Ω : FMS.{0} (midCl p)} {κ : ℝ}
namespace MatZeroLocus
variable (X : MatZeroLocus p Ω j κ)
/-- 证明 X.C.cell E ≤ X.C.cell F。 -/ private theorem expLeRange {E F : Set (srA B)} (hE : MeasurableSet E) (hF : MeasurableSet F) (h : E ⊆ F) :
    X.C.cell E ≤ X.C.cell F := X.C.cellBd hE hF h.eventuallySubset
omit [Fintype B] [DecidableEq B] in
/-- 证明 Measurable fun ω : srA B => (ω β).1。 -/ private theorem msGt24 (β : B) : Measurable fun ω : srA B => (ω β).1 := (measurable_pi_apply β).fst
/-- 给出 X.algIndepEqZero P (X.C.cell E) 的上界。 -/ private theorem cellBd2 (P : BindD) {E F : Set (srA B)} (hE : MeasurableSet E) (hF : MeasurableSet F)
    (h : E ∩ P.srCl ⊆ F) : X.algIndepEqZero P (X.C.cell E) ≤ X.algIndepEqZero P (X.C.cell F) := by
  have hM : MeasurableSet (P.sr28 : Set (srA B)) := P.msSetSr
  have hK := hM.diff P.msSetSr2
  rw [SumPoly.rkBdIff, M, smMat5, ← X.C.hCellE _ _ hE hM, ← X.C.hCellE _ _ hF hM, ← X.C.hCell2 _ _ (hF.inter hM) hK]
  refine X.expLeRange (hE.inter hM) ((hF.inter hM).union hK) fun ω hω => ?_
  by_cases hR : ω ∈ P.srCl
  exacts [Or.inl ⟨h ⟨hω.1, hR⟩, hω.2⟩, Or.inr ⟨hω.2, hR⟩]
variable (p) in
/-- 用ω定义 rHBd。 -/ private def rHBd (P : BindD) (D : ℕ) (H : Set (B → ℕ)) : Set (srA B) := {ω | ∃ h ∈ H, ∀ β, mvPEqZero (p := p) P D ω β = h β}
omit [DecidableEq B] [Fact p.Prime] in
/-- 证明 (rHBd p P D H) 的集合的可测性。 -/ private theorem msSet20 (P : BindD) (D : ℕ) (H : Set (B → ℕ)) : MeasurableSet (rHBd p P D H) := by
  have m : Measurable (mvPEqZero (p := p) P D : srA B → B → ℤ) := Measurable.of_eval fun β => ((msGt24 β).mul_const _).floor.const_sub _
  exact m (MeasurableSet.of_discrete (s := {k | ∃ h ∈ H, ∀ β, k β = (h β : ℤ)}))
variable (p B) in
/-- 给出 box 的逐点定义。 -/ private def box (P : BindD) (D : ℕ) : Finset (B → ℕ) := Fintype.piFinset fun _ =>
  Finset.range ((⌊(P.A + P.Δ) * (p : ℝ) ^ D⌋ - ⌊(P.A - P.R) * (p : ℝ) ^ D⌋).toNat + 1)
omit [Fact p.Prime] in
/-- 用线性估计证明 ω ∈ rHBd p P D (box B p P D)。 -/ private theorem boxMem4 (P : BindD) (D : ℕ) {ω : srA B} (hω : ω ∈ P.srCl) : ω ∈ rHBd p P D (box B p P D) := by
  have hq : (0 : ℝ) ≤ (p : ℝ) ^ D := by positivity
  have normLeEval : ∀ β, ⌊(P.A - P.R) * (p : ℝ) ^ D⌋ ≤ ⌊(ω β).1 * (p : ℝ) ^ D⌋ ∧ ⌊(ω β).1 * (p : ℝ) ^ D⌋ ≤ ⌊(P.A + P.Δ) * (p : ℝ) ^ D⌋ := fun β => by
    have hvAux := hω.1 β
    have hx := hω.2 β
    simp only [morGt] at hvAux
    exact ⟨Int.floor_mono (mul_le_mul_of_nonneg_right (by linarith [hvAux.1, hx.2]) hq),
      Int.floor_mono (mul_le_mul_of_nonneg_right (by linarith [hvAux.2, hx.1]) hq)⟩
  refine ⟨fun β => (mvPEqZero (p := p) P D ω β).toNat, Finset.mem_coe.2 (Fintype.mem_piFinset.2 fun β => ?_), fun β => ?_⟩
  · have := normLeEval β
    rw [Finset.mem_range, mvPEqZero]
    omega
  · have := normLeEval β
    simp only [mvPEqZero]
    omega
end MatZeroLocus
namespace SACell
variable {X : MatZeroLocus p Ω j κ} {D c : ℕ} (u : SACell X D c) (P : BindD)
end SACell
omit [Fintype B] [DecidableEq B] [Fact p.Prime] in
/-- 用线性估计证明 |P.y ω β * (p : ℝ) ^ D - h| < 1。 -/
private theorem castSubCastNatCast (P : BindD) (D : ℕ) {ω : srA B} {β : B} {h : ℕ} (e : MatZeroLocus.mvPEqZero (p := p) P D ω β = h) :
    |P.y ω β * (p : ℝ) ^ D - h| < 1 := by
  have e' : ((⌊(P.A + P.Δ) * (p : ℝ) ^ D⌋ : ℝ) - ⌊(ω β).1 * (p : ℝ) ^ D⌋) = h := by
    simpa only [MatZeroLocus.mvPEqZero, Int.cast_sub, Int.cast_natCast] using congrArg ((↑) : ℤ → ℝ) e
  rw [← e', BindD.y, sub_mul, abs_lt]
  constructor <;> linarith [Int.floor_le ((P.A + P.Δ) * (p : ℝ) ^ D), Int.lt_floor_add_one ((P.A + P.Δ) * (p : ℝ) ^ D),
    Int.floor_le ((ω β).1 * (p : ℝ) ^ D), Int.lt_floor_add_one ((ω β).1 * (p : ℝ) ^ D)]
omit [Fintype B] [DecidableEq B] in
/-- 给出 (h : ℝ) 的上界。 -/ private theorem powBoundAux_448 (D : ℕ) {d : B → ℕ} {β : B} {h c : ℕ} (l : h * p ^ j β ≤ d β + c * p ^ j β) :
    (h : ℝ) ≤ comapA p j D d β * (p : ℝ) ^ D + c := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have e : (comapA p j D d β * (p : ℝ) ^ D + c) * (p : ℝ) ^ j β = d β + c * (p : ℝ) ^ j β := by
    rw [comapA, pow_add]
    field_simp
  refine le_of_mul_le_mul_right ?_ (pow_pos hp (j β))
  rw [e]
  exact_mod_cast l
omit [Fintype B] [DecidableEq B] in
/-- 清除分母后证明 |P.y ω β - comapA p j D d β| ≤ 2。 -/ private theorem oneLeCastOut (P : BindD) {D s : ℕ} (hs : s ≤ p ^ D) {ω : srA B} {β : B} {h : ℕ} {d : B → ℕ}
    (e : MatZeroLocus.mvPEqZero (p := p) P D ω β = h) (l : h * p ^ j β ≤ d β ∧ d β ≤ h * p ^ j β + s) :
    |P.y ω β - comapA p j D d β| ≤ 2 := by
  have hp : (1 : ℝ) ≤ p := Nat.one_le_cast.2 (Fact.out : p.Prime).pos
  have hq : (1 : ℝ) ≤ (p : ℝ) ^ D := one_le_pow₀ hp
  have hj : (0 : ℝ) < (p : ℝ) ^ j β := by positivity
  have low : (h : ℝ) ≤ comapA p j D d β * (p : ℝ) ^ D := by
    simpa using powBoundAux_448 (j := j) (c := 0) D (l.1.trans (Nat.le_add_right _ _))
  have high : comapA p j D d β * (p : ℝ) ^ D ≤ h + (p : ℝ) ^ D := by
    have e : comapA p j D d β * (p : ℝ) ^ D * (p : ℝ) ^ j β = d β := by
      rw [comapA, pow_add]
      field_simp
    refine le_of_mul_le_mul_right ?_ hj
    rw [e]
    have : d β ≤ (h + p ^ D) * p ^ j β := l.2.trans (add_mul h _ _ ▸ Nat.add_le_add_left
        (hs.trans (Nat.le_mul_of_pos_right _ (pow_pos (Fact.out : p.Prime).pos _))) _)
    exact_mod_cast this
  have := abs_lt.1 (castSubCastNatCast P D e)
  rw [abs_le]
  constructor <;> refine le_of_mul_le_mul_right ?_ (zero_lt_one.trans_le hq) <;> nlinarith [this.1, this.2]
namespace LiftSubLiftInfCellData
variable {M : FMS.{0} (midCl p)} {c s : ℕ} {w : SubRead M j c} {η : ℝ} (g : LiftSubLiftInfCellData w s η)
omit [Fintype B] in
/-- 改写后证明 g.lift 的单调性。 -/ private theorem mono : Monotone g.lift := fun S S' h => by
  rw [← inf_eq_left, ← g.lift_inf, inf_eq_left.2 h]
omit [Fintype B] in
/-- 改写后证明 g.lift ⊥ = ⊥。 -/ private theorem liftEqSucc : g.lift ⊥ = ⊥ :=
  CRL.aEqBot (L := g.N.Sub Unit) ((g.logLePow ⊥).trans_eq (by rw [FMS.rank_bot, mul_zero]))
end LiftSubLiftInfCellData
/-- 用线性估计证明 rank (X.algIndepEqZero P S) ≤ 1。 -/
private theorem MatZeroLocus.oneBound_117 (X : MatZeroLocus p Ω j κ) (P : BindD) (S : Ω.Sub Unit) : rank (X.algIndepEqZero P S) ≤ 1 := by
  have top : rank (⊤ : Ω.Sub Unit) = 1 := by
    rw [← X.C.hCellEqTop, ← subCardEq, X.C.hCellEqReal _ .univ, X.law, probReal_univ]
  have h₁ : rank (S ⊓ X.M P) ≤ rank (⊤ : Ω.Sub Unit) := strictrank.monotone le_top
  have h₂ : 0 ≤ rank (S ⊓ X.smMat5 P) := ENNReal.toReal_nonneg
  rw [SumPoly.rkBdE]
  linarith
/-- 求出 degNeEval (eval3 T) 0 ω 的等价表达式。 -/ private theorem sumEq_180 (T : Finset B) (ω : srA B) : degNeEval (eval3 T) 0 ω = ∑ β ∈ T, (ω β).1 := by
  simp [degNeEval, eval3, apply_ite ((↑) : ℝ≥0 → ℝ), ite_mul]
section Mod
variable {X : MatZeroLocus p Ω j κ} {P : BindD} {D c s : ℕ} {η : ℝ} {w : SubRead (X.FlipH P) j (c + 1)} (g : LiftSubLiftInfCellData w s η)
  (hw : ∀ H : Set (B → ℕ), w.G.midFldGt H = X.algIndepEqZero P (X.C.cell {ω | ∃ h ∈ H, ∀ β, MatZeroLocus.mvPEqZero (p := p) P D ω β = h β}))
omit [DecidableEq B] [Fact p.Prime] in
/-- 改写后证明差的比较关系。 -/ private theorem measurableSetBound (d : B → ℕ) :
    MeasurableSet (P.srCl ∩ {ω : srA B | ∀ β, |P.y ω β - comapA p j D d β| ≤ 2}) := by
  refine P.msSetSr2.inter ?_
  rw [Set.ofPred_forall]
  exact .iInter fun β =>
    measurableSet_le (((measurable_pi_apply β).comp P.msSr).sub_const _).abs measurable_const
include hw
/-- 给出 w.G.midFldGt H 的上界。 -/ private theorem cellBound_4 {H : Set (B → ℕ)} {F : Set (srA B)} (hF : MeasurableSet F)
    (h : MatZeroLocus.rHBd p P D H ∩ P.srCl ⊆ F) : w.G.midFldGt H ≤ X.algIndepEqZero P (X.C.cell F) :=
  (hw H).trans_le (X.cellBd2 P (MatZeroLocus.msSet20 P D H) hF h)
/-- 给出 g.a.G.midFldGt {d} 的上界。 -/ private theorem liftBound_2 (hs : s ≤ p ^ D) (d : B → ℕ) :
    g.a.G.midFldGt {d} ≤ g.lift (X.algIndepEqZero P (X.C.cell (P.srCl ∩ {ω | ∀ β, |P.y ω β - comapA p j D d β| ≤ 2}))) := by
  refine (g.liftBd d).trans (g.mono (cellBound_4 hw (measurableSetBound d) ?_))
  rintro ω ⟨⟨h, hh, e⟩, hω⟩
  exact ⟨hω, fun β => oneLeCastOut P hs (e β) (hh β)⟩
/-- 给出 g.lift (X.algIndepEqZero P (X.C.cell E)) 的上界。 -/
private theorem liftLeComap (hs : s ≤ p ^ D) (E : Set (srA B)) (hE : MeasurableSet E) : g.lift (X.algIndepEqZero P (X.C.cell E)) ≤
    g.a.G.midFldGt {d | ∃ ω ∈ E ∩ P.srCl, ∀ β, |P.y ω β - comapA p j D d β| ≤ 2} := by
  have cover : X.algIndepEqZero P (X.C.cell E) ≤ w.G.midFldGt {h | ∃ ω ∈ E ∩ P.srCl, ∀ β, MatZeroLocus.mvPEqZero (p := p) P D ω β = h β} := by
    rw [hw]
    refine X.cellBd2 P hE (MatZeroLocus.msSet20 (B := B) P D _) fun ω hω => ?_
    obtain ⟨h, -, e⟩ := MatZeroLocus.boxMem4 (p := p) P D hω.2
    exact ⟨h, ⟨ω, hω, e⟩, e⟩
  refine (g.mono cover).trans ((g.liftLePow _).trans (g.a.G.sSubLe ?_))
  rintro d ⟨h, ⟨ω, hω, e⟩, hd⟩ -
  exact ⟨ω, hω, fun β => oneLeCastOut P hs (e β) (hd β)⟩
/-- 用反证法证明 comapA p j D d β ≤ P.R + P.Δ + 2。 -/
private theorem top (hs : s ≤ p ^ D) (d : B → ℕ) (hd : g.a.G.π d ≠ 0) (β : B) : comapA p j D d β ≤ P.R + P.Δ + 2 := by
  by_contra! hβ
  have empty : P.srCl ∩ {ω : srA B | ∀ β, |P.y ω β - comapA p j D d β| ≤ 2} = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun ω ⟨hω, opTgt⟩ => ?_
    have h₁ := (abs_le.1 (opTgt β)).1
    have h₂ := (hω.1 β).1
    simp only [BindD.y, morGt] at h₁ h₂
    linarith [(hω.2 β).2]
  have := liftBound_2 g hw hs d
  rw [empty, X.C.cellEqBot, MatZeroLocus.algIndepEqZero, bot5, g.liftEqSucc, le_bot_iff, SASupp.midFldGt, SASupp.inlEqSingleEq, ComplUnion.subIff8] at this
  exact hd this
/-- 逐步推得g.a.G.midFldGt的比较关系。 -/ private theorem move (u : SACell X D c) (hc : c + 2 ≤ p ^ D)
    (hU : ∀ ξ S, S ≤ X.M P → (X.algIndepEqZero P S).sub3 (w.U ξ).1 = X.algIndepEqZero P (S.sub3 (u.U ξ).1))
    (z : B → ℤ) (T : Finset B) (d : B → ℕ) (a : ℝ) (ha : a ≤ ∑ β ∈ T, (P.A + P.Δ - 3 - comapA p j D d β)) :
    (g.a.G.midFldGt {d}).sub3 (idealSpan g.a.T (WCP.wittVec2 p (midCl p) z)) ≤ g.lift (X.algIndepEqZero P (X.Y z (eval3 T) 0 a)) := by
  have hq : (0 : ℝ) < (p : ℝ) ^ D := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) D
  have hc' : (c : ℝ) + 2 ≤ (p : ℝ) ^ D := by exact_mod_cast hc
  rcases T.eq_empty_or_nonempty with rfl | hT
  · have : X.Y z (eval3 ∅) 0 a = ⊤ := by
      rw [X.fix z _ _ a fun β => by simp [eval3], X.one7, ← X.C.hCellEqTop]
      exact congrArg _ (Set.eq_univ_of_forall fun ω => by simpa [sumEq_180] using ha)
    rw [this, MatZeroLocus.algIndepEqZero, top6, g.lift_top]
    exact le_top
  have hM : MeasurableSet (P.sr28 : Set (srA B)) := P.msSetSr
  have hL : MeasurableSet {ω : srA B | a + c / (p : ℝ) ^ D ≤ degNeEval (eval3 T) 0 ω} := measurableSet_le measurable_const (ms4 _ _)
  have cover : w.G.midFldGt {h | ∀ β, h β * p ^ j β ≤ d β + (c + 1) * p ^ j β} ≤ X.algIndepEqZero P (X.M P ⊓ X.Y 0 (eval3 T) 0 (a + c / (p : ℝ) ^ D)) := by
    have cut : X.M P ⊓ X.Y 0 (eval3 T) 0 (a + c / (p : ℝ) ^ D) = X.C.cell (P.sr28 ∩ {ω | a + c / (p : ℝ) ^ D ≤ degNeEval (eval3 T) 0 ω}) := by
      rw [X.one7]
      exact (X.C.hCellE _ _ hM hL).symm
    rw [cut]
    refine cellBound_4 hw (hM.inter hL) ?_
    rintro ω ⟨⟨h, hh, e⟩, hω⟩
    refine ⟨fun β => ⟨(hω.1 β).1, (hω.2 β).1⟩, ?_⟩
    have hz : ∀ β, P.A + P.Δ - 3 - comapA p j D d β + 1 ≤ (ω β).1 := fun β => by
      have h₁ := (abs_lt.1 (castSubCastNatCast P D (e β))).2
      have h₂ := powBoundAux_448 (j := j) D (hh β)
      have h₃ : P.y ω β ≤ comapA p j D d β + 1 := le_of_mul_le_mul_right (by push_cast at h₂; nlinarith) hq
      simp only [BindD.y] at h₃
      linarith
    have sum := Finset.sum_le_sum fun β (_ : β ∈ T) => hz β
    have card : (1 : ℝ) ≤ T.card := Nat.one_le_cast.2 hT.card_pos
    have small : (c : ℝ) / (p : ℝ) ^ D ≤ 1 := (div_le_one hq).2 (by linarith)
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one] at sum
    rw [Set.mem_ofPred_eq, sumEq_180]
    linarith
  refine (g.move _ d).trans (g.mono ((ComplUnion.monotoneLLe _ cover).trans ?_))
  rw [hU _ _ inf_le_left]
  refine (sub31 _ Unit).mono ((ComplUnion.monotoneLLe _ inf_le_right).trans ((u.pt z T _).trans_eq ?_))
  rw [add_sub_cancel_right]
end Mod
/-- 逐步推得 (distLeAdd X P D) 的非空性。 -/ theorem atTopAux_4 (X : MatZeroLocus p Ω j κ) {P : BindD} (hP : P.SrLam j κ) (c : ℕ) :
    ∀ᶠ D in atTop, Nonempty (SACell X D c) → Nonempty (distLeAdd X P D) := by
  have hΔ : 0 < P.Δ := (mul_pos_iff_of_pos_left hP.ε_pos).1 (by linarith [hP.facBd])
  have hη : 0 < P.ε ^ 2 * (P.r * P.Δ ^ Fintype.card B) := by
    have := hP.ε_pos
    have := hP.r_pos
    positivity
  obtain ⟨s, hs⟩ := existsOutPrime_2 (p := p) j (c + 1) hη
  filter_upwards [eventually_ge_atTop s, eventually_ge_atTop (c + 2)] with D boundedDegree_140 hComputableGt ⟨u⟩
  have pow : D ≤ p ^ D := (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le
  obtain ⟨w, hw, hU⟩ := prLeIcc u P
  obtain ⟨g⟩ := hs _ w
  exact ⟨{
    N := g.N
    a := g.a
    lift S := g.lift (X.algIndepEqZero P S)
    mono := g.mono.comp (sub31 (X.diffSubsetLe P) Unit).mono
    lift_inf S S' h := by rw [← g.lift_inf, MatZeroLocus.algIndepEqZero, leInfSubmSysEq _ ((Sub.nId _).trans_le h)]
    hLiftEq S := congrArg g.lift (SumPoly.leInfLeLeftEq _ S)
    lift_top := by rw [MatZeroLocus.algIndepEqZero, top6, g.lift_top]
    hLiftBound S := (SumPoly.rkBdE _ S).ge.trans (g.hLiftBound _)
    logLePow S := by
      rw [← SumPoly.rkBdE (X.diffSubsetLe P)]
      refine (g.logLePow _).trans ?_
      nlinarith [X.oneBound_117 P S]
    top := top g hw (boundedDegree_140.trans pow)
    liftBound_2 := liftBound_2 g hw (boundedDegree_140.trans pow)
    liftLeComap := liftLeComap g hw (boundedDegree_140.trans pow)
    move := move g hw u (hComputableGt.trans pow) hU }⟩
end APF.PPM.WittGeo
end
end

section -- P.M24403
open scoped BigOperators
noncomputable section
namespace Arithmetic.E.ConstantFamily
/-- 以 (2 * (b : ℝ)) ^ b 定义此量。 -/ def cVImpl (b : ℕ) : ℝ := (2 * (b : ℝ)) ^ b
/-- 以 5 * (13 * (b : ℝ) + 1) 定义此量。 -/ def coeffEqF (b : ℕ) : ℝ := 5 * (13 * (b : ℝ) + 1)
/-- 以 cVImpl b * b 定义此量。 -/ def isAdicIdeal2 (b : ℕ) : ℝ := cVImpl b * b
/-- 以 cVImpl b * (8 * b) 定义此量。 -/ def maxAux_40 (b : ℕ) : ℝ := cVImpl b * (8 * b)
/-- 以 8 * b * cVImpl b 定义此量。 -/ def maxAux_26 (b : ℕ) : ℝ := 8 * b * cVImpl b
/-- 用和定义 maxAux_35。 -/ def maxAux_35 (b : ℕ) (C₀ : ℝ) : ℝ := maxAux_26 b + |C₀| * (2 + maxAux_26 b)
/-- 用和定义 maxAux_30。 -/ def maxAux_30 (b : ℕ) (C₀ : ℝ) : ℝ := 2 * (isAdicIdeal2 b + (1 + isAdicIdeal2 b) * |C₀| + 10 * b)
/-- 用和定义 maxAux_45。 -/ def maxAux_45 (b : ℕ) (C₀ : ℝ) : ℝ := 2 * (maxAux_40 b + 2 * |C₀| + 10 * b) + 2
/-- 以 maxAux_30 b C₀ + maxAux_45 b C₀ + 2 定义此量。 -/ def maxAux_28 (b : ℕ) (C₀ : ℝ) : ℝ := maxAux_30 b C₀ + maxAux_45 b C₀ + 2
/-- 用和定义 maxAux_22。 -/ def maxAux_22 (b : ℕ) (C₀ : ℝ) : ℝ := maxAux_28 b C₀ + 20 * b + maxAux_26 b + maxAux_35 b C₀ + 4 * |C₀|
/-- 用和定义 maxAux_37。 -/ def maxAux_37 (b : ℕ) (C₀ : ℝ) : ℝ := maxAux_28 b C₀ + 20 * b + maxAux_30 b C₀ + maxAux_35 b C₀
/-- 用最大值定义 maxAux_15。 -/ def maxAux_15 (b : ℕ) : ℝ :=
  6 * max (max (max (maxAux_22 b (coeffEqF b)) (maxAux_37 b (coeffEqF b))) (maxAux_28 b (coeffEqF b))) (maxAux_30 b (coeffEqF b))
/-- 用最小值定义 minMax_2。 -/ def minMax_2 (b k : ℕ) : ℝ := min 1 (min (1 / (100 * ((b : ℝ) + 1))) ((1 / (k : ℝ)) / (maxAux_15 b * k + 1)))
/-- 用平方根定义 maxSqrt。 -/ def maxSqrt (b n : ℕ) (ε : ℝ) : ℝ :=
  4 * n * max 5 (Real.sqrt ((b + 2) * Real.log (1 / ε) + b * Real.log 3))
/-- 以 ε / maxSqrt b n ε 定义此量。 -/ def maxSqrtExp (b n : ℕ) (ε : ℝ) : ℝ := ε / maxSqrt b n ε
/-- 用指数函数定义 expMaxSqrt。 -/ def expMaxSqrt (b n : ℕ) (ε : ℝ) : ℝ :=
  (Real.exp (-(maxSqrt b n ε) ^ 2 / 2) / (2 * Real.pi * n)) ^ b * (ε * maxSqrtExp b n ε) ^ b
/-- 用平方根定义 maxSqrt_2。 -/ def maxSqrt_2 (b n : ℕ) (ε : ℝ) : ℝ :=
  max (5 * maxSqrtExp b n ε) (Real.sqrt ((b * n : ℝ) / (ε ^ 2 * (expMaxSqrt b n ε * (ε * maxSqrtExp b n ε) ^ b))))
/-- 用乘方定义 maxMaxSqrt。 -/ def maxMaxSqrt (b n : ℕ) (ε : ℝ) : ℝ := expMaxSqrt b n ε * (maxSqrtExp b n ε / b) ^ b
/-- 用商定义 maxMaxSqrt_2。 -/ def maxMaxSqrt_2 (b n : ℕ) (ε : ℝ) : ℝ := max 3 (8 / (ε * (ε * maxSqrtExp b n ε)))
/-- 用商定义 maxMaxSqrt_3。 -/ def maxMaxSqrt_3 (b n : ℕ) (ε : ℝ) : ℝ := max 2 (|maxSqrt_2 b n ε + ε * (ε / maxSqrt b n ε)| + 2)
/-- 用乘方定义 comparisonConstant。 -/ def comparisonConstant (b n k : ℕ) : ℕ :=
  let E := 100 * (b + 1) * k * (10 ^ 4 * b ^ 2 * (2 * b) ^ b * k + 1)
  let Ab := 4 * n * (5 + (b + 2) * E + 2 * b)
  let H := (3 ^ (25 + b) * E ^ (b + 2)) ^ (8 * n ^ 2)
  let Y := 7 * n * H * b * E ^ 3 * Ab ^ 2
  100 * b * n * E ^ 3 * Ab * Y ^ (2 * b) + 100
/-- 以 comparisonConstant (k ^ 2) k k 定义此量。 -/ def comparisonConstantDiagonal (k : ℕ) : ℕ := comparisonConstant (k ^ 2) k k
end Arithmetic.E.ConstantFamily
end
end

section -- P.M83421
noncomputable section
namespace APF.PPM.WittGeo.RestrictRight
open FMS SMS
variable {K : Type} [Field K] {M : FMS.{0} K} {ι : Type} (G : SASupp M ι)
section shift
variable {f : M.toSMS.saEnd} {φ : ι → ι} (h : ∀ i, f * G.π i = G.π (φ i) * f) {s s' : Set ι}
include h
end shift
/-- 用积定义 sm89。 -/ def sm89 (e' e : M.toSMS.saEnd) : Submodule K M.toSMS.saEnd :=
  { carrier := {f | e' * f * e = 0}
  , add_mem' {f g} (hf : _ = _) (hg : _ = _) := show _ = _ by rw [mul_add, add_mul, hf, hg, add_zero]
    zero_mem' := show _ = _ by rw [mul_zero, zero_mul]
    smul_mem' c f (hf : _ = _) := show _ = _ by rw [mul_smul_comm, smul_mul_assoc, hf, smul_zero] }
/-- 证明 f ∈ sm89 e' e ↔ e' * f * e = 0。 -/ theorem submodIffMul_2 {e' e f : M.toSMS.saEnd} : f ∈ sm89 e' e ↔ e' * f * e = 0 := .rfl
end APF.PPM.WittGeo.RestrictRight
end
end

section -- P.M27881
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
namespace APF.Ultralimits
/-- 将 box、matA 等组织成一组数据。 -/ class MetricCone (X : Type*) extends MetricSpace X, Zero X, MulAction ℝ≥0 X where
  box : X → X → X
  matA : X → X → ℝ
  matE : ∀ x y, matA x y = matA y x
  distEqSm : ∀ x y, dist x y ^ 2 = matA x x + matA y y - 2 * matA x y
  zero_smul' : ∀ x : X, (0 : ℝ≥0) • x = 0
  mat9 : ∀ (t : ℝ≥0) x y, matA (t • x) y = t * matA x y
  hMatrixBound_8 : ∀ z x y, matA z x + matA z y ≤ matA z (box x y)
  boxMidEqL : ∀ x y, box x y = box y x
  boxEqTop : ∀ x, box x 0 = x
  boxE : ∀ (t : ℝ≥0) x y, t • box x y = box (t • x) (t • y)
  addEqOneSmulGe : ∀ (s t : ℝ≥0) (x : X), box (s • x) (t • x) = (s + t) • x
  hMatrixEq : ∀ x y, matA (box x y) (box x y) = matA x x + matA y y + 2 * matA x y
  hDistBound_8 : ∀ x y y', dist (box x y) (box x y') ≤ dist y y'
export MetricCone (matA)
/-- 以 dist x 0 定义此量。 -/ noncomputable abbrev idealEqLog {X : Type*} [MetricCone X] (x : X) : ℝ := dist x 0
section PtsBijOnCond
variable {Y : Type*} [MetricSpace Y] [RMA Y] [CAT0 Y]
/-- 证明 RMA.cPair x y = RMA.cPair y x。 -/ theorem matrixEq_484 (x y : Y) : RMA.cPair x y = RMA.cPair y x := RMA.matE x y
/-- 求出 dist x y ^ 2 的等价表达式。 -/ theorem distEqMatrix (x y : Y) : dist x y ^ 2 = RMA.cPair x x + RMA.cPair y y - 2 * RMA.cPair x y := by
  rw [RMA.matEqPow, RMA.matEqPow, RMA.intIoi]
/-- 证明 RMA.cPair (t • x) y = t * RMA.cPair x y。 -/ theorem matrixEq_543 (t : ℝ≥0) (x y : Y) : RMA.cPair (t • x) y = t * RMA.cPair x y := RMA.mat4 t x y
/-- 证明 RMA.box x y = RMA.box y x。 -/ theorem boxEq_11 (x y : Y) : RMA.box x y = RMA.box y x := RMA.boxMidEqL x y
/-- 证明 RMA.box x 0 = x。 -/ theorem boxEqX (x : Y) : RMA.box x 0 = x := RMA.boxEqTop x
/-- 求出 t • RMA.box x y 的等价表达式。 -/ theorem boxEq_7 (t : ℝ≥0) (x y : Y) : t • RMA.box x y = RMA.box (t • x) (t • y) :=
  RMA.boxE t x y
/-- 证明 RMA.box (s • x) (t • x) = (s + t) • x。 -/ theorem boxEqAdd (s t : ℝ≥0) (x : Y) : RMA.box (s • x) (t • x) = (s + t) • x :=
  RMA.add5 s t x
/-- 求出 RMA.cPair (RMA.box x y) (RMA.box x y) 的等价表达式。 -/ theorem matrixEq_774 (x y : Y) : RMA.cPair (RMA.box x y) (RMA.box x y) =
    RMA.cPair x x + RMA.cPair y y + 2 * RMA.cPair x y := by
  rw [RMA.matEqPow, RMA.matEqPow, RMA.matEqPow, RMA.powEqMat]
/-- 给出 dist (RMA.box x y) (RMA.box x y') 的上界。 -/ theorem distBound_182 (x y y' : Y) : dist (RMA.box x y) (RMA.box x y') ≤ dist y y' := by
  simpa only [dist_self, zero_add] using RMA.distBd x y x y'
end PtsBijOnCond
/-- 用极化配对定义 toMetricSpaceSubtype。 -/ noncomputable abbrev MetricCone.toMetricSpaceSubtype {Y : Type*} [MetricSpace Y] [RMA Y] [CAT0 Y] (S : Set Y)
    (h0 : (0 : Y) ∈ S) (hs : ∀ (t : ℝ≥0), ∀ x ∈ S, t • x ∈ S) (hb : ∀ x ∈ S, ∀ y ∈ S, RMA.box x y ∈ S) : MetricCone S where
  toMetricSpace := Subtype.metricSpace
  zero := ⟨0, h0⟩
  smul t x := ⟨t • x.1, hs t x.1 x.2⟩
  one_smul x := Subtype.ext (one_smul ℝ≥0 x.1)
  mul_smul s t x := Subtype.ext (mul_smul s t x.1)
  box x y := ⟨RMA.box x.1 y.1, hb _ x.2 _ y.2⟩
  matA x y := RMA.cPair x.1 y.1
  matE x y := matrixEq_484 x.1 y.1
  distEqSm x y := distEqMatrix x.1 y.1
  zero_smul' x := Subtype.ext (RMA.zero_smul' x.1)
  mat9 t x y := matrixEq_543 t x.1 y.1
  hMatrixBound_8 z x y := RMA.matBd z.1 x.1 y.1
  boxMidEqL x y := Subtype.ext (boxEq_11 x.1 y.1)
  boxEqTop x := Subtype.ext (boxEqX x.1)
  boxE t x y := Subtype.ext (boxEq_7 t x.1 y.1)
  addEqOneSmulGe s t x := Subtype.ext (boxEqAdd s t x.1)
  hMatrixEq x y := matrixEq_774 x.1 y.1
  hDistBound_8 x y y' := distBound_182 x.1 y.1 y'.1
namespace MetricCone
variable {X : Type*} [MetricCone X]
/-- 改写后证明 matA 0 x = 0。 -/ @[simp] theorem matrixEqZero_100 (x : X) : matA 0 x = 0 := by
  rw [← zero_smul' x, mat9, NNReal.coe_zero, zero_mul]
/-- 改写后证明 matA x 0 = 0。 -/ @[simp] theorem matrixEqZero_37 (x : X) : matA x 0 = 0 := by rw [matE, matrixEqZero_100]
/-- 改写后证明 idealEqLog x ^ 2 = matA x x。 -/ theorem powEqRk (x : X) : idealEqLog x ^ 2 = matA x x := by
  rw [distEqSm, matrixEqZero_37, matrixEqZero_37, mul_zero, add_zero, sub_zero]
/-- 改写后证明 t • (0 : X) = 0。 -/ @[simp] theorem valueEqZero_655 (t : ℝ≥0) : t • (0 : X) = 0 := by
  rw [← zero_smul' (0 : X), ← mul_smul, mul_zero]
/-- 改写后证明 matA x (t • y) = t * matA x y。 -/ theorem matrixEq_90 (t : ℝ≥0) (x y : X) : matA x (t • y) = t * matA x y := by rw [matE, mat9, matE]
/-- 求出 matA x y 的等价表达式。 -/ theorem lowE (x y : X) : matA x y = (idealEqLog x ^ 2 + idealEqLog y ^ 2 - dist x y ^ 2) / 2 := by
  rw [powEqRk, powEqRk, distEqSm]
  ring
/-- 用线性估计证明 |matA x y| ≤ idealEqLog x * idealEqLog y。 -/ theorem matLeMul (x y : X) : |matA x y| ≤ idealEqLog x * idealEqLog y := by
  have h₁ : dist x y ≤ idealEqLog x + idealEqLog y := dist_triangle_right x y 0
  have h₂ : |idealEqLog x - idealEqLog y| ≤ dist x y := abs_dist_sub_le x y 0
  have h₃ := pow_le_pow_left₀ dist_nonneg h₁ 2
  have h₄ := pow_le_pow_left₀ (abs_nonneg _) h₂ 2
  rw [sq_abs] at h₄
  rw [lowE, abs_le]
  constructor <;> linarith
/-- 改写后证明 dist (t • x) (t • y) = t * dist x y。 -/ theorem distE (t : ℝ≥0) (x y : X) : dist (t • x) (t • y) = t * dist x y := by
  rw [← sq_eq_sq₀ dist_nonneg (by positivity), mul_pow, distEqSm, distEqSm]
  simp only [mat9, matrixEq_90]
  ring
/-- 改写后证明 idealEqLog (t • x) = t * idealEqLog x。 -/ theorem val3 (t : ℝ≥0) (x : X) : idealEqLog (t • x) = t * idealEqLog x := by
  rw [idealEqLog, idealEqLog, ← distE, valueEqZero_655]
/-- 求出 dist (s • x) (t • x) 的等价表达式。 -/ theorem distEq_41 (s t : ℝ≥0) (x : X) : dist (s • x) (t • x) = |(s : ℝ) - t| * idealEqLog x := by
  rw [← sq_eq_sq₀ dist_nonneg (by positivity), mul_pow, sq_abs, distEqSm, powEqRk]
  simp only [mat9, matrixEq_90]
  ring
/-- 给出 matA x y - matA x y' 的上界。 -/ theorem matrixLeDist_5 (x y y' : X) : matA x y - matA x y' ≤ idealEqLog x * dist y y' := by
  have signE : ∀ t : ℝ≥0, t * (2 * (matA x y - matA x y' - idealEqLog x * dist y y')) ≤ matA y y + 2 * idealEqLog y * dist y y' + dist y y' ^ 2 := fun t => by
    have h₁ := pow_le_pow_left₀ dist_nonneg (dist_triangle (t • x) y y') 2
    have h₂ : dist (t • x) y ≤ t * idealEqLog x + idealEqLog y := val3 t x ▸ dist_triangle_right (t • x) y 0
    have h₃ := mul_le_mul_of_nonneg_right h₂ (dist_nonneg (x := y) (y := y'))
    have h₄ : 0 ≤ matA y' y' := powEqRk y' ▸ sq_nonneg _
    rw [add_sq, distEqSm (t • x) y, distEqSm (t • x) y', mat9 t x y, mat9 t x y'] at h₁
    linarith
  by_contra h
  have hpos : 0 < 2 * (matA x y - matA x y' - idealEqLog x * dist y y') := by linarith
  obtain ⟨t, ht⟩ := exists_nat_gt
    ((matA y y + 2 * idealEqLog y * dist y y' + dist y y' ^ 2) / (2 * (matA x y - matA x y' - idealEqLog x * dist y y')))
  rw [div_lt_iff₀ hpos] at ht
  exact absurd (signE t) (not_le.2 ht)
/-- 以 dist x x' + dist y y' 为上界。 -/
theorem distBound_201 (x x' y y' : X) : dist (APF.Ultralimits.MetricCone.box x y) (APF.Ultralimits.MetricCone.box x' y') ≤ dist x x' + dist y y' := by
  refine (dist_triangle _ (APF.Ultralimits.MetricCone.box x' y) _).trans (add_le_add ?_ (hDistBound_8 x' y y'))
  rw [boxMidEqL x y, boxMidEqL x' y]
  exact hDistBound_8 y x x'
/-- 给出 dist x (APF.Ultralimits.MetricCone.box x y) 的上界。 -/ theorem distBound_71 (x y : X) : dist x (APF.Ultralimits.MetricCone.box x y) ≤ idealEqLog y := by
  simpa only [boxEqTop, dist_comm (0 : X) y] using hDistBound_8 x 0 y
/-- 用线性估计证明距离的比较关系。 -/ theorem distBd5 (z x y : X) : dist z ((1 / 2 : ℝ≥0) • (APF.Ultralimits.MetricCone.box x y)) ^ 2 ≤
    (dist z x ^ 2 + dist z y ^ 2) / 2 - dist x y ^ 2 / 4 := by
  have h := hMatrixBound_8 z x y
  simp only [distEqSm, mat9, matrixEq_90, hMatrixEq]
  push_cast
  linarith
/-- 化简后得到 Continuous fun p : X × X => matA p.1 p.2。 -/ theorem contGtMat : Continuous fun p : X × X => matA p.1 p.2 := by
  simp only [lowE]
  fun_prop
/-- 化简后得到Continuous的等式。 -/ theorem contGt : Continuous fun p : X × X => (APF.Ultralimits.MetricCone.box p.1 p.2) := by
  refine continuous_iff_continuousAt.2 fun p => tendsto_iff_dist_tendsto_zero.2 ?_
  refine squeeze_zero (fun _ => dist_nonneg) (fun q => distBound_201 q.1 p.1 q.2 p.2) ?_
  exact (by fun_prop : Continuous fun q : X × X => dist q.1 p.1 + dist q.2 p.2).tendsto' p 0 (by simp)
/-- 化简后得到 Continuous fun p : ℝ≥0 × X => p.1 • p.2。 -/ theorem continuousGe_3 : Continuous fun p : ℝ≥0 × X => p.1 • p.2 := by
  refine continuous_iff_continuousAt.2 fun p => tendsto_iff_dist_tendsto_zero.2 ?_
  refine squeeze_zero (fun _ => dist_nonneg) (fun q => dist_triangle _ (q.1 • p.2) _) ?_
  simp only [distE, distEq_41]
  exact (by fun_prop : Continuous fun q : ℝ≥0 × X =>
    q.1 * dist q.2 p.2 + |(q.1 : ℝ) - p.1| * idealEqLog p.2).tendsto' p 0 (by simp)
end MetricCone
/-- 将 comb、add7 等组织成一组数据。 -/ structure CombAddEqMatrixCombData (X : Type*) [MetricCone X] (ι : Type*) [Fintype ι] (Γ : ι → ι → ℝ) where
  comb : (ι → ℝ≥0) → X
  add7 : ∀ a b, comb (a + b) = (APF.Ultralimits.MetricCone.box (comb a) (comb b))
  spanEq : ∀ (t : ℝ≥0) a, comb (t • a) = t • comb a
  matE95 : ∀ a b, matA (comb a) (comb b) = ∑ i, ∑ j, (a i : ℝ) * Γ i j * b j
namespace CombAddEqMatrixCombData
variable {X : Type*} [MetricCone X] {ι : Type*} [Fintype ι] {Γ : ι → ι → ℝ} (c : CombAddEqMatrixCombData X ι Γ)
/-- 改写后证明 c.comb 0 = 0。 -/ theorem combEqZero : c.comb 0 = 0 := by
  rw [← MetricCone.zero_smul' (c.comb 0), ← c.spanEq, smul_zero]
/-- 求出 dist (c.comb a) (c.comb b) ^ 2 的等价表达式。 -/ theorem distEqSum (a b : ι → ℝ≥0) :
    dist (c.comb a) (c.comb b) ^ 2 = ∑ i, ∑ j, ((a i : ℝ) - b i) * Γ i j * (a j - b j) := by
  rw [MetricCone.distEqSm, two_mul]
  nth_rw 2 [MetricCone.matE (c.comb a) (c.comb b)]
  simp only [c.matE95, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
/-- 逐点验证 c.comb 的连续性。 -/ theorem continuousComb : Continuous c.comb := by
  refine continuous_iff_continuousAt.2 fun b => tendsto_iff_dist_tendsto_zero.2 ?_
  have h : (fun a => dist (c.comb a) (c.comb b)) = fun a => √(∑ i, ∑ j, ((a i : ℝ) - b i) * Γ i j * (a j - b j)) := by
    funext a
    rw [← c.distEqSum, Real.sqrt_sq dist_nonneg]
  rw [h]
  exact (by fun_prop : Continuous fun a : ι → ℝ≥0 =>
    √(∑ i, ∑ j, ((a i : ℝ) - b i) * Γ i j * (a j - b j))).tendsto' b 0 (by simp)
/-- 逐步推得左端表达式等于 ∑ k, b k * matA (c.comb (e k)) (c.comb a)。 -/ theorem matrixEq_293 {κ : Type*} [Fintype κ] (b : κ → ℝ≥0) (e : κ → ι → ℝ≥0) (a : ι → ℝ≥0) :
    matA (c.comb (∑ k, b k • e k)) (c.comb a) = ∑ k, b k * matA (c.comb (e k)) (c.comb a) := by
  simp only [c.matE95, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, NNReal.coe_sum, NNReal.coe_mul, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact (Finset.sum_congr rfl fun i _ => Finset.sum_comm).trans Finset.sum_comm
/-- 构造满足和式条件的 c'。 -/ theorem combEq {κ : Type*} [Fintype κ] [DecidableEq κ] (e : κ → ι → ℝ≥0) :
    ∃ c' : CombAddEqMatrixCombData X κ fun k l => matA (c.comb (e k)) (c.comb (e l)),
      (∀ b, c'.comb b = c.comb (∑ k, b k • e k)) ∧ ∀ k, c'.comb (Pi.single k 1) = c.comb (e k) := by
  refine ⟨⟨fun b => c.comb (∑ k, b k • e k), fun a b => ?_, fun t a => ?_, fun a b => ?_⟩, fun _ => rfl, fun k => ?_⟩
  · simp only [← c.add7, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  · simp only [← c.spanEq, Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]
  · rw [c.matrixEq_293]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [MetricCone.matE, c.matrixEq_293, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [MetricCone.matE]
    ring
  · simp [Pi.single_apply]
end CombAddEqMatrixCombData
end APF.Ultralimits
end

section -- P.M69968
open scoped NNReal BigOperators
namespace APF.Ultralimits.SumRangeAddCombTheory
/-- 以 e 为上界。 -/ theorem distLeD {E E' B : Type*} [AddCommMonoid E] [Module ℝ≥0 E] [AddCommMonoid E'] [Module ℝ≥0 E']
    [MetricSpace B] [CAT0 B] {f : E → B} {f' : E' → B}
    (hf : ∀ a b, f ((1 / 2 : ℝ≥0) • (a + b)) = CAT0.mid (f a) (f b))
    (hf' : ∀ a b, f' ((1 / 2 : ℝ≥0) • (a + b)) = CAT0.mid (f' a) (f' b)) {e : ℝ} (j : ℕ) (w : ℕ → E)
    (w' : ℕ → E') (h : ∀ l < 2 ^ j, dist (f (w l)) (f' (w' l)) ≤ e) : dist (f ((1 / 2 : ℝ≥0) ^ j • ∑ l ∈ Finset.range (2 ^ j), w l))
      (f' ((1 / 2 : ℝ≥0) ^ j • ∑ l ∈ Finset.range (2 ^ j), w' l)) ≤ e := by
  induction j generalizing w w' with
  | zero => simpa using h 0 Nat.one_pos
  | succ j ih =>
    have low := ih w w' fun l hl => h l (by omega)
    have high := ih (fun l => w (2 ^ j + l)) (fun l => w' (2 ^ j + l)) fun l hl => h _ (by omega)
    rw [show 2 ^ (j + 1) = 2 ^ j + 2 ^ j by omega, Finset.sum_range_add, Finset.sum_range_add, pow_succ', mul_smul,
      mul_smul, smul_add ((1 / 2 : ℝ≥0) ^ j), smul_add ((1 / 2 : ℝ≥0) ^ j), hf, hf']
    refine (CAT0.distgeodesicle _ _ _ _ (by norm_num)).trans ?_
    linarith
/-- 以 e 为上界。 -/ theorem distLeE_4 {E E' B : Type*} [AddCommMonoid E] [Module ℝ≥0 E] [AddCommMonoid E'] [Module ℝ≥0 E']
    [MetricSpace B] [CAT0 B] {f : E → B} {f' : E' → B}
    (hf : ∀ a b, f ((1 / 2 : ℝ≥0) • (a + b)) = CAT0.mid (f a) (f b))
    (hf' : ∀ a b, f' ((1 / 2 : ℝ≥0) • (a + b)) = CAT0.mid (f' a) (f' b)) {e : ℝ} (j : ℕ) (w : Fin (2 ^ j) → E)
    (w' : Fin (2 ^ j) → E') (h : ∀ l, dist (f (w l)) (f' (w' l)) ≤ e) : dist (f ((1 / 2 : ℝ≥0) ^ j • ∑ l, w l)) (f' ((1 / 2 : ℝ≥0) ^ j • ∑ l, w' l)) ≤ e := by
  have main := distLeD hf hf' j (fun l => if hl : l < 2 ^ j then w ⟨l, hl⟩ else 0)
    (fun l => if hl : l < 2 ^ j then w' ⟨l, hl⟩ else 0) fun l hl => by simpa only [dite_eq_left hl] using h ⟨l, hl⟩
  simpa only [Finset.sum_range, Fin.is_lt, dite_eq_left, Fin.eta] using main
variable {X : Type*} [MetricCone X] {ι : Type*} [Fintype ι] {Γ : ι → ι → ℝ} (c : CombAddEqMatrixCombData X ι Γ)
/-- 求出 idealEqLog (c.comb (∑ k, b k)) ^ 2 的等价表达式。 -/ theorem combEq_9 {κ : Type*} [Fintype κ] (b : κ → ι → ℝ≥0)
    (suppE : Pairwise fun k l => matA (c.comb (b k)) (c.comb (b l)) = 0) : idealEqLog (c.comb (∑ k, b k)) ^ 2 = ∑ k, idealEqLog (c.comb (b k)) ^ 2 := by
  have lin : ∀ a, matA (c.comb (∑ k, b k)) (c.comb a) = ∑ k, matA (c.comb (b k)) (c.comb a) := fun a => by
    simpa using c.matrixEq_293 1 b a
  rw [MetricCone.powEqRk, lin]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [MetricCone.matE, lin, MetricCone.powEqRk]
  exact Finset.sum_eq_single k (fun l _ hl => suppE hl) fun hk => absurd (Finset.mem_univ k) hk
/-- 以 √((1 / 2) ^ j * N ^ 2) 为上界。 -/ theorem distLePow_18 (j : ℕ) (a : ι → ℝ≥0) (b : Fin (2 ^ j) → ι → ℝ≥0) {N : ℝ}
    (hN : ∀ l, idealEqLog (c.comb (b l)) ≤ N) (suppE : Pairwise fun k l => matA (c.comb (b k)) (c.comb (b l)) = 0) :
    dist (c.comb a) (c.comb ((1 / 2 : ℝ≥0) ^ j • ∑ l, (a + b l))) ≤ √((1 / 2) ^ j * N ^ 2) := by
  have one : (1 / 2 : ℝ≥0) ^ j * ((2 ^ j : ℕ) : ℝ≥0) = 1 := by
    rw [Nat.cast_pow, ← mul_pow]
    norm_num
  have split : (1 / 2 : ℝ≥0) ^ j • ∑ l, (a + b l) = a + (1 / 2 : ℝ≥0) ^ j • ∑ l, b l := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_add, ← Nat.cast_smul_eq_nsmul ℝ≥0, ← mul_smul, one, one_smul]
  have sum : idealEqLog (c.comb (∑ l, b l)) ^ 2 ≤ 2 ^ j * N ^ 2 := by
    rw [combEq_9 c b suppE]
    refine (Finset.sum_le_sum fun l _ => pow_le_pow_left₀ dist_nonneg (hN l) 2).trans_eq ?_
    simp
  rw [split, c.add7, c.spanEq]
  refine (MetricCone.distBound_71 _ _).trans (Real.le_sqrt_of_sq_le ?_)
  rw [MetricCone.val3, mul_pow]
  refine (mul_le_mul_of_nonneg_left sum (sq_nonneg _)).trans_eq ?_
  push_cast
  rw [one_div, inv_pow]
  field_simp
end APF.Ultralimits.SumRangeAddCombTheory
end

section -- P.M62159
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA
namespace Sc
/-- 以 Real.log s.J 定义此量。 -/ def t (s : Sc) : ℝ := Real.log s.J
/-- 以 (Real.log s.J)⁻¹ ^ 2 定义此量。 -/ def srMem (s : Sc) : ℝ := (Real.log s.J)⁻¹ ^ 2
/-- 以 s.t⁻¹ ^ a 定义此量。 -/ def erA (s : Sc) (a : ℕ) : ℝ := s.t⁻¹ ^ a
/-- 要求 (C : ℝ) ≤ s.t 等条件。 -/ def IntLog (C : ℕ) (s : Sc) : Prop := (C : ℝ) ≤ s.t ∧ s.t ^ C ≤ s.lam ∧ s.lam ^ C ≤ s.J
end Sc
/-- 以 ⨅ C : ℕ, 𝓟 {s | s.IntLog C} 定义此量。 -/ def subIff2 : Filter Sc := ⨅ C : ℕ, 𝓟 {s | s.IntLog C}
/-- 逐步推得 s.IntLog C'。 -/ theorem Sc.IntLog.mono {C C' : ℕ} {s : Sc} (h : s.IntLog C) (hC : C' ≤ C) : s.IntLog C' := by
  rcases Nat.eq_zero_or_pos C with rfl | hpos
  · rwa [Nat.le_zero.1 hC]
  obtain ⟨h1, h2, h3⟩ := h
  have ht : 1 ≤ s.t := le_trans (by exact_mod_cast hpos) h1
  have hl : 1 ≤ s.lam := (one_le_pow₀ ht).trans h2
  exact ⟨le_trans (by exact_mod_cast hC) h1, (pow_le_pow_right₀ ht hC).trans h2, (pow_le_pow_right₀ hl hC).trans h3⟩
/-- 给出 (∀ᶠ s in subIff2, p s) 的充要条件。 -/ theorem iffIffSr {p : Sc → Prop} : (∀ᶠ s in subIff2, p s) ↔ ∃ C, ∀ s : Sc, s.IntLog C → p s := by
  have hanti : Antitone fun C : ℕ => {s : Sc | s.IntLog C} := fun _ _ hC _ hs => Sc.IntLog.mono hs hC
  simpa [subIff2] using (HasAntitoneBasis.iInf_principal hanti).1.eventually_iff (q := p)
/-- 在给定条件下推出 s.IntLog C。 -/ theorem subIff_20 (C : ℕ) : ∀ᶠ s : Sc in subIff2, s.IntLog C := iffIffSr.2 ⟨C, fun _ h => h⟩
/-- 逐步推得 c ≤ s.t。 -/ theorem evalEqDep (c : ℝ) : ∀ᶠ s : Sc in subIff2, c ≤ s.t :=
  (subIff_20 ⌈c⌉₊).mono fun _ h => (Nat.le_ceil c).trans h.1
/-- 利用单调性证明 c * s.t ^ a ≤ s.lam。 -/ theorem evalE9 (c : ℝ) (a : ℕ) : ∀ᶠ s : Sc in subIff2, c * s.t ^ a ≤ s.lam := by
  filter_upwards [evalEqDep c, evalEqDep 0, subIff_20 (a + 1)] with s hc h0 h
  calc c * s.t ^ a ≤ s.t * s.t ^ a := by gcongr
    _ = s.t ^ (a + 1) := by ring
    _ ≤ s.lam := h.2.1
/-- 化简后得到 c ≤ s.lam。 -/ theorem cLeLam (c : ℝ) : ∀ᶠ s : Sc in subIff2, c ≤ s.lam := by simpa using evalE9 c 0
/-- 利用单调性证明 c * s.lam ^ a ≤ s.J。 -/ theorem lamBd (c : ℝ) (a : ℕ) : ∀ᶠ s : Sc in subIff2, c * s.lam ^ a ≤ s.J := by
  filter_upwards [cLeLam c, cLeLam 0, subIff_20 (a + 1)] with s hc h0 h
  calc c * s.lam ^ a ≤ s.lam * s.lam ^ a := by gcongr
    _ = s.lam ^ (a + 1) := by ring
    _ ≤ s.J := h.2.2
/-- 化简后得到 c ≤ s.J。 -/ theorem cBd (c : ℝ) : ∀ᶠ s : Sc in subIff2, c ≤ s.J := by simpa using lamBd c 0
/-- 化简后得到 2 ≤ s.t 等条件。 -/ theorem lamBd2 : ∀ᶠ s : Sc in subIff2, 2 ≤ s.t ∧ s.t ≤ s.lam ∧ s.lam ≤ s.J := by
  filter_upwards [evalEqDep 2, subIff_20 1] with s h2 h
  exact ⟨h2, by simpa using h.2.1, by simpa using h.2.2⟩
/-- 给出 c * x ^ b * x⁻¹ ^ (a + b + 1) 的上界。 -/ private theorem powBd160 {c x : ℝ} (hx : 0 < x) (hc : c ≤ x) (b a : ℕ) :
    c * x ^ b * x⁻¹ ^ (a + b + 1) ≤ x⁻¹ ^ a :=
  calc c * x ^ b * x⁻¹ ^ (a + b + 1) ≤ x * x ^ b * x⁻¹ ^ (a + b + 1) := by gcongr
    _ = (x * x⁻¹) ^ (b + 1) * x⁻¹ ^ a := by ring
    _ = x⁻¹ ^ a := by rw [mul_inv_cancel₀ hx.ne', one_pow, one_mul]
/-- 证明 c * s.t ^ b * s.erA (a + b + 1) ≤ s.erA a。 -/ theorem powBdA19 (c : ℝ) (b a : ℕ) : ∀ᶠ s : Sc in subIff2, c * s.t ^ b * s.erA (a + b + 1) ≤ s.erA a := by
  filter_upwards [evalEqDep c, evalEqDep 1] with s hc h1
  exact powBd160 (one_pos.trans_le h1) hc b a
/-- 给出 c * s.lam ^ b * s.tiA (a + b + 1) 的上界。 -/ theorem lamBd4 (c : ℝ) (b a : ℕ) : ∀ᶠ s : Sc in subIff2, c * s.lam ^ b * s.tiA (a + b + 1) ≤ s.tiA a := by
  filter_upwards [cLeLam c, cLeLam 1] with s hc h1
  exact powBd160 (one_pos.trans_le h1) hc b a
/-- 改写后证明 c * s.tiA 1 ≤ s.erA a。 -/ theorem mulBd7 (c : ℝ) (a : ℕ) : ∀ᶠ s : Sc in subIff2, c * s.tiA 1 ≤ s.erA a := by
  filter_upwards [evalE9 c a, evalEqDep 1, cLeLam 1] with s hc ht hl
  have addBoundCls : 0 < s.t ^ a := by positivity
  rw [Sc.tiA, Sc.erA, pow_one, inv_pow, ← div_eq_mul_inv, ← one_div, div_le_div_iff₀ (by positivity) addBoundCls, one_mul]
  exact hc
/-- 改写后证明 1 ≤ s.erA a * s.lam。 -/ theorem oneLeLam_2 (a : ℕ) : ∀ᶠ s : Sc in subIff2, 1 ≤ s.erA a * s.lam := by
  filter_upwards [evalE9 1 a, evalEqDep 1] with s hc ht
  rw [Sc.erA, inv_pow, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
  exact hc
/-- 证明 (∀ a, 0 < s.erA a) 等条件。 -/ theorem antitoneBd : ∀ᶠ s : Sc in subIff2, (∀ a, 0 < s.erA a) ∧ Antitone s.erA ∧ (∀ a, 0 < s.tiA a) ∧ Antitone s.tiA := by
  filter_upwards [evalEqDep 1, cLeLam 1] with s ht hl
  refine ⟨fun a => by unfold Sc.erA; positivity, fun a b hab => ?_, fun a => by unfold Sc.tiA; positivity, fun a b hab => ?_⟩
  · exact pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ ht) hab
  · exact pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hl) hab
/-- 利用单调性证明 20 * s.t ≤ s.logSubIff n C₀ 等条件。 -/ theorem mulLePow2 (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀) : ∀ᶠ s : Sc in subIff2, 20 * s.t ≤ s.logSubIff n C₀ ∧
    s.logSubIff n C₀ ≤ ((n + 4) * C₀ + 21) * s.t ∧ (2 * s.J ^ C₀) ^ (n + 3) * s.J ^ 20 ≤ s.algMap n C₀ := by
  filter_upwards [cBd 2, cBd (2 ^ (n + 3)), evalEqDep 0] with s h2 hn ht
  set N := (n + 4) * C₀ + 20 with hN
  have hJA : 0 < s.J := by linarith
  have hJEqVolume : 1 ≤ s.J ^ N := one_le_pow₀ (by linarith)
  have hlowAux : s.J ^ N ≤ s.algMap n C₀ := Nat.le_ceil _
  have hupAux : (s.algMap n C₀ : ℝ) ≤ s.J ^ (N + 1) :=
    calc (s.algMap n C₀ : ℝ) ≤ s.J ^ N + 1 := (Nat.ceil_lt_add_one (by positivity)).le
      _ ≤ s.J ^ N * 2 := by linarith
      _ ≤ s.J ^ N * s.J := by gcongr
      _ = s.J ^ (N + 1) := (pow_succ _ _).symm
  refine ⟨?_, ?_, le_trans ?_ hlowAux⟩
  · calc 20 * s.t ≤ (N : ℝ) * s.t := by gcongr; exact_mod_cast Nat.le_add_left _ _
      _ = Real.log (s.J ^ N) := (Real.log_pow _ _).symm
      _ ≤ s.logSubIff n C₀ := Real.log_le_log (by positivity) hlowAux
  · calc s.logSubIff n C₀ ≤ Real.log (s.J ^ (N + 1)) := Real.log_le_log (by linarith) hupAux
      _ = ((n + 4) * C₀ + 21) * s.t := by rw [Real.log_pow, hN, Sc.t]; push_cast; ring
  · have hC : (2 : ℝ) ^ (n + 3) ≤ s.J ^ C₀ := hn.trans (le_self_pow₀ (by linarith) (by omega))
    calc (2 * s.J ^ C₀) ^ (n + 3) * s.J ^ 20 = 2 ^ (n + 3) * ((s.J ^ C₀) ^ (n + 3) * s.J ^ 20) := by ring
      _ ≤ s.J ^ C₀ * ((s.J ^ C₀) ^ (n + 3) * s.J ^ 20) := by gcongr
      _ = s.J ^ N := by rw [hN]; ring
/-- 利用单调性证明与对数有关的存在性结论。 -/ theorem existsAtTopLog {p : Sc → Prop} (h : ∀ᶠ s in subIff2, p s) : ∃ b₀ : ℕ, ∀ b ≥ b₀, ∀ᶠ J : ℝ in atTop,
    ∀ l : ℝ, Real.log J ^ b / 2 ≤ l → l ≤ Real.log J ^ b → p ⟨J, l⟩ := by
  obtain ⟨C, hC⟩ := iffIffSr.1 h
  refine ⟨C + 1, fun b hb => ?_⟩
  have finsuppSingle_53 : ∀ᶠ J : ℝ in atTop, Real.log J ^ (b * C) ≤ J := by
    filter_upwards [(Real.isLittleO_pow_log_id_atTop (n := b * C)).eventuallyLE, eventually_ge_atTop 0] with J hJA h0
    simpa [abs_of_nonneg h0] using (le_abs_self _).trans hJA
  filter_upwards [finsuppSingle_53, Real.tendsto_log_atTop.eventually_ge_atTop (C : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop 2] with J hJA hMulEqMulLeMulOfNonnegRight h2 l hl hl'
  have hpowA : Real.log J ^ C ≤ l :=
    calc Real.log J ^ C = Real.log J ^ C * 2 / 2 := by ring
      _ ≤ Real.log J ^ C * Real.log J / 2 := by gcongr
      _ ≤ Real.log J ^ b / 2 := by rw [← pow_succ]; gcongr; linarith
      _ ≤ l := hl
  refine hC _ ⟨hMulEqMulLeMulOfNonnegRight, hpowA, ?_⟩
  calc l ^ C ≤ (Real.log J ^ b) ^ C := pow_le_pow_left₀ (le_trans (by positivity) hpowA) hl' C
    _ ≤ J := by rwa [← pow_mul]
namespace EvalGtNcard
variable {C₀ : ℕ} {J ε ε' : ℝ} {Q Q' : sm12 C₀ J → Prop}
end EvalGtNcard
/-- 逐步推得 s.J ^ 9 ≤ instProperSpaceMat C₀ s.J。 -/ theorem powBd30 {C₀ : ℕ} (h : 10 ≤ C₀) : ∀ᶠ s : Sc in subIff2, s.J ^ 9 ≤ instProperSpaceMat C₀ s.J := by
  filter_upwards [cBd (361 ^ 2)] with s hJA
  have h1 : 1 ≤ s.J := le_trans (by norm_num) hJA
  have hx : 1 ≤ s.J ^ C₀ := one_le_pow₀ h1
  set m := ⌊s.J ^ C₀⌋₊
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast Nat.le_floor (by exact_mod_cast hx)
  have hlt : s.J ^ C₀ < m + 1 := Nat.lt_floor_add_one _
  have hle : (m : ℝ) ≤ s.J ^ C₀ := Nat.floor_le (by positivity)
  have hsub : UFRep.iocFilter m ⊆ (Finset.Icc ⌈s.J ^ C₀⌉₊ ⌊2 * s.J ^ C₀⌋₊).filter Nat.Prime := by
    refine Finset.filter_subset_filter _ fun q hq => ?_
    obtain ⟨hq1Aux, hq2Aux⟩ := Finset.mem_Ioc.1 hq
    refine Finset.mem_Icc.2 ⟨Nat.ceil_le.2 (hlt.le.trans (by exact_mod_cast hq1Aux)), Nat.le_floor ?_⟩
    have : (q : ℝ) ≤ 2 * m := by exact_mod_cast hq2Aux
    linarith
  have hTendstoEqBy : s.J ^ 10 ≤ 2 * m := by linarith [pow_le_pow_right₀ h1 h]
  exact (UFRep.powLeFilter hJA hTendstoEqBy).trans (by exact_mod_cast Finset.card_le_card hsub)
/-- 证明 instProperSpaceMat C₀ s.J 为正。 -/ theorem valPos13 {C₀ : ℕ} (h : 10 ≤ C₀) : ∀ᶠ s : Sc in subIff2, 0 < instProperSpaceMat C₀ s.J := by
  filter_upwards [powBd30 h, cBd 1] with s hs h1
  exact_mod_cast (one_pos.trans_le (one_le_pow₀ h1)).trans_le hs
end APF.ResGeo
end
end

section -- P.M50171
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.Reg
open APF APF.ResGeo
/-- 用乘方定义 stabRenaming。 -/ def stabRenaming [srA] (s : Sc) (r : ℕ) : ℝ≥0 := ((Arithmetic.Reg.sumEv s) ^ r).toNNReal
/-- 以 ⌈(Arithmetic.Reg.sumEv s) ^ κ⌉₊ 定义此量。 -/ def kkA [srA] (s : Sc) (κ : ℕ) : ℕ := ⌈(Arithmetic.Reg.sumEv s) ^ κ⌉₊
variable [K : srA]
section Sites
variable (x : ℝ) [hx : Bd x]
/-- 用线性估计证明 4 * x ≤ srA.T。 -/ theorem mulLeSubring_5 : 4 * x ≤ srA.T := xLeSr3 (by linarith [hx.le, addBd30 (K := K)])
/-- 用线性估计证明 3 * x + 1 ≤ srA.T。 -/ theorem addLeSubring_9 : 3 * x + 1 ≤ srA.T := xLeSr3 (by linarith [hx.le, addBd30 (K := K)])
end Sites
section Nat
variable (n : ℕ) [hn : Bd (n : ℝ)]
/-- 用线性估计证明 1600 * ((n : ℝ) + 1) ≤ srA.T。 -/ theorem addLeSubring_10 : 1600 * ((n : ℝ) + 1) ≤ srA.T := xLeSr3 (by linarith [hn.le, addBd30 (K := K)])
/-- 用线性估计证明 (928 * √(n : ℝ)) ^ 2 ≤ srA.T。 -/ theorem powLeSubring : (928 * √(n : ℝ)) ^ 2 ≤ srA.T := by
  rw [mul_pow, Real.sq_sqrt n.cast_nonneg]
  exact xLeSr3 (by linarith [hn.le, addBd30 (K := K)])
/-- 用多项式估计证明 2 * √((n : ℝ) + 1) ≤ srA.T。 -/ theorem addLeSubring_12 : 2 * √((n : ℝ) + 1) ≤ srA.T := by
  have h0 : (0 : ℝ) ≤ n := n.cast_nonneg
  have : √((n : ℝ) + 1) ≤ n + 1 := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
  exact xLeSr3 (by linarith [hn.le, addBd30 (K := K)])
/-- 用多项式估计证明 768 * √(n : ℝ) ≤ srA.T。 -/ theorem mulLeSubring_6 : 768 * √(n : ℝ) ≤ srA.T := by
  have h0 : (0 : ℝ) ≤ n := n.cast_nonneg
  have : √(n : ℝ) ≤ n + 1 := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
  exact xLeSr3 (by linarith [hn.le, addBd30 (K := K)])
/-- 逐步推得 4 * n * x ≤ srA.T。 -/ theorem mulLeSubring_4 (x : ℝ) [hx : Bd x] : 4 * n * x ≤ srA.T := by
  have h0 : (0 : ℝ) ≤ n := n.cast_nonneg
  have hm : (0 : ℝ) ≤ K.m := K.m.cast_nonneg
  have h₁ : (n : ℝ) * x ≤ K.m * K.m := (mul_le_mul_of_nonneg_left hx.le h0).trans (mul_le_mul_of_nonneg_right hn.le hm)
  unfold srA.T
  nlinarith [mul_nonneg hm hm, mul_nonneg hm (mul_nonneg hm hm)]
variable (C₀ : ℕ) [hC : Bd (C₀ : ℝ)]
/-- 以 srA.T 为上界。 -/ theorem addLeSubring_8 {m : ℕ} (hm : m ≤ 2 * n + 51) : 400 * (((m : ℝ) + 1) * ((n + 4) * C₀ + 21)) ≤ srA.T := by
  have : (m : ℝ) ≤ 2 * n + 51 := by exact_mod_cast hm
  rw [← mul_assoc]
  exact mulLeSr3 n C₀ (by linarith) (by positivity) (by linarith)
/-- 以 srA.T 为上界。 -/ theorem addLeSubring_11 {k : ℕ} (hm : k ≤ 2 * n + 51) : 100 * ((k : ℝ) * ((n + 4) * C₀ + 21) + 2) ≤ srA.T := by
  refine le_trans ?_ (addLeSubring_8 n C₀ hm)
  have h₁ : (0 : ℝ) ≤ ((n : ℝ) + 4) * C₀ := by positivity
  have h₂ : (0 : ℝ) ≤ (k : ℝ) * ((n + 4) * C₀ + 21) := by positivity
  nlinarith
end Nat
/-- 改写后证明 1 ≤ (Arithmetic.Reg.erA s) a * s.lam。 -/
theorem oneLeLam_2 (a : ℕ) (ha : a + 1 ≤ K.al) : ∀ᶠ s : Sc in subIff2, 1 ≤ (Arithmetic.Reg.erA s) a * s.lam := by
  filter_upwards [evalE9 1 a (Arithmetic.Reg.xLeSr (by norm_num)) ha, evalEqDep 1 (Arithmetic.Reg.xLeSr (by norm_num))] with s hc ht
  rw [Arithmetic.Reg.erA, inv_pow, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
  exact hc
end Arithmetic.Reg
end
end

section -- P.M06503
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AbsCast
open APF APF.ResGeo
/-- 将 m、al 等组织成一组数据。 -/ class srA where
  m : ℕ
  al : ℕ
  be : ℕ
  hAddLeAl : m + 4 ≤ al
  hBeBound : 530 ≤ be
/-- 以 10 ^ 6 * ((K.m : ℝ) + 1) ^ 3 定义此量。 -/ def srA.T [K : srA] : ℝ := 10 ^ 6 * ((K.m : ℝ) + 1) ^ 3
/-- 要求 srA.T ≤ s.t 等条件。 -/ def srA.SrLam [K : srA] (s : Sc) : Prop := srA.T ≤ s.t ∧ s.t ^ K.al ≤ s.lam ∧ s.lam ^ K.be ≤ s.J
/-- 以 𝓟 {s | srA.SrLam s} 定义此量。 -/ def subIff2 [srA] : Filter Sc := 𝓟 {s | srA.SrLam s}
/-- 将 le组织成一组数据。 -/ class Bd [K : srA] (x : ℝ) : Prop where
  le : x ≤ K.m
variable [K : srA]
/-- 给出 (∀ᶠ s in subIff2, p s) 的充要条件。 -/ theorem iffIffSr {p : Sc → Prop} : (∀ᶠ s in subIff2, p s) ↔ ∀ s : Sc, srA.SrLam s → p s := eventually_principal
/-- 证明 (1 : ℝ) ≤ (K.m : ℝ) + 1。 -/ theorem addBd30 : (1 : ℝ) ≤ (K.m : ℝ) + 1 := le_add_of_nonneg_left K.m.cast_nonneg
/-- 逐步推得 x ≤ srA.T。 -/ theorem xLeSr3 {x : ℝ} (h : x ≤ 10 ^ 6 * ((K.m : ℝ) + 1)) : x ≤ srA.T :=
  h.trans (mul_le_mul_of_nonneg_left (le_self_pow₀ addBd30 (by norm_num)) (by norm_num))
/-- 用线性估计证明 x ≤ srA.T。 -/ theorem xLeSr {x : ℝ} (h : x ≤ 10 ^ 6) : x ≤ srA.T := xLeSr3 (by linarith [addBd30 (K := K)])
/-- 由 h 推出 p。 -/ theorem mvP3 {p : Prop} (h : K.m + 4 ≤ K.al → 530 ≤ K.be → p) : p := h K.hAddLeAl K.hBeBound
section Sites
variable (x : ℝ) [hx : Bd x]
/-- 用线性估计证明 x ≤ srA.T。 -/ theorem xLeSr2 : x ≤ srA.T := xLeSr3 (by linarith [hx.le, addBd30 (K := K)])
/-- 用线性估计证明 2 * x ≤ srA.T。 -/ theorem mulLeSr2 : 2 * x ≤ srA.T := xLeSr3 (by linarith [hx.le, addBd30 (K := K)])
/-- 用线性估计证明 4 * x ≤ srA.T。 -/ theorem mulLeSubring_5 : 4 * x ≤ srA.T := xLeSr3 (by linarith [hx.le, addBd30 (K := K)])
/-- 用线性估计证明 8 * x ≤ srA.T。 -/ theorem mulLeSr : 8 * x ≤ srA.T := xLeSr3 (by linarith [hx.le, addBd30 (K := K)])
/-- 用线性估计证明 6 + 6 * x ≤ srA.T。 -/ theorem addLeSr5 : 6 + 6 * x ≤ srA.T := xLeSr3 (by linarith [hx.le, addBd30 (K := K)])
/-- 用线性估计证明 3 * x + 1 ≤ srA.T。 -/ theorem addLeSubring_9 : 3 * x + 1 ≤ srA.T := xLeSr3 (by linarith [hx.le, addBd30 (K := K)])
/-- 用线性估计证明 2 * x + 2 ≤ srA.T。 -/ theorem addLeSr6 : 2 * x + 2 ≤ srA.T := xLeSr3 (by linarith [hx.le, addBd30 (K := K)])
end Sites
section Nat
variable (n : ℕ) [hn : Bd (n : ℝ)]
/-- 用线性估计证明 (n : ℝ) + 1 ≤ srA.T。 -/ theorem addLeSr : (n : ℝ) + 1 ≤ srA.T := xLeSr3 (by linarith [hn.le, addBd30 (K := K)])
/-- 用线性估计证明 1600 * ((n : ℝ) + 1) ≤ srA.T。 -/ theorem addLeSubring_10 : 1600 * ((n : ℝ) + 1) ≤ srA.T := xLeSr3 (by linarith [hn.le, addBd30 (K := K)])
/-- 用线性估计证明 (928 * √(n : ℝ)) ^ 2 ≤ srA.T。 -/ theorem powLeSubring : (928 * √(n : ℝ)) ^ 2 ≤ srA.T := by
  rw [mul_pow, Real.sq_sqrt n.cast_nonneg]
  exact xLeSr3 (by linarith [hn.le, addBd30 (K := K)])
/-- 用多项式估计证明 2 * √((n : ℝ) + 1) ≤ srA.T。 -/ theorem addLeSubring_12 : 2 * √((n : ℝ) + 1) ≤ srA.T := by
  have h0 : (0 : ℝ) ≤ n := n.cast_nonneg
  have : √((n : ℝ) + 1) ≤ n + 1 := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
  exact xLeSr3 (by linarith [hn.le, addBd30 (K := K)])
/-- 用多项式估计证明 768 * √(n : ℝ) ≤ srA.T。 -/ theorem mulLeSubring_6 : 768 * √(n : ℝ) ≤ srA.T := by
  have h0 : (0 : ℝ) ≤ n := n.cast_nonneg
  have : √(n : ℝ) ≤ n + 1 := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
  exact xLeSr3 (by linarith [hn.le, addBd30 (K := K)])
/-- 逐步推得 4 * n * x ≤ srA.T。 -/ theorem mulLeSubring_4 (x : ℝ) [hx : Bd x] : 4 * n * x ≤ srA.T := by
  have h0 : (0 : ℝ) ≤ n := n.cast_nonneg
  have hm : (0 : ℝ) ≤ K.m := K.m.cast_nonneg
  have h₁ : (n : ℝ) * x ≤ K.m * K.m := (mul_le_mul_of_nonneg_left hx.le h0).trans (mul_le_mul_of_nonneg_right hn.le hm)
  unfold srA.T
  nlinarith [mul_nonneg hm hm, mul_nonneg hm (mul_nonneg hm hm)]
variable (C₀ : ℕ) [hC : Bd (C₀ : ℝ)]
/-- 逐步推得 x * y ≤ srA.T。 -/ theorem mulLeSr3 {x y : ℝ} (hx : x ≤ 400 * (2 * n + 52)) (hy₀ : 0 ≤ y) (hy : y ≤ (n + 4) * C₀ + 23) : x * y ≤ srA.T := by
  have hm : (0 : ℝ) ≤ K.m := K.m.cast_nonneg
  have h₁ : x ≤ 20800 * ((K.m : ℝ) + 1) := by linarith [hn.le]
  have h₂ : ((n : ℝ) + 4) * C₀ ≤ (K.m + 4) * K.m := mul_le_mul (by linarith [hn.le]) hC.le C₀.cast_nonneg (by linarith)
  have h₃ : y ≤ 23 * ((K.m : ℝ) + 1) ^ 2 := by nlinarith [mul_nonneg hm hm]
  calc x * y ≤ 20800 * ((K.m : ℝ) + 1) * (23 * ((K.m : ℝ) + 1) ^ 2) := mul_le_mul h₁ h₃ hy₀ (by positivity)
    _ = 478400 * ((K.m : ℝ) + 1) ^ 3 := by ring
    _ ≤ srA.T := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
/-- 以 srA.T 为上界。 -/ theorem addLeSubring_8 {m : ℕ} (hm : m ≤ 2 * n + 51) : 400 * (((m : ℝ) + 1) * ((n + 4) * C₀ + 21)) ≤ srA.T := by
  have : (m : ℝ) ≤ 2 * n + 51 := by exact_mod_cast hm
  rw [← mul_assoc]
  exact mulLeSr3 n C₀ (by linarith) (by positivity) (by linarith)
/-- 以 srA.T 为上界。 -/ theorem addLeSubring_11 {k : ℕ} (hm : k ≤ 2 * n + 51) : 100 * ((k : ℝ) * ((n + 4) * C₀ + 21) + 2) ≤ srA.T := by
  refine le_trans ?_ (addLeSubring_8 n C₀ hm)
  have h₁ : (0 : ℝ) ≤ ((n : ℝ) + 4) * C₀ := by positivity
  have h₂ : (0 : ℝ) ≤ (k : ℝ) * ((n + 4) * C₀ + 21) := by positivity
  nlinarith
/-- 用多项式估计证明 (n : ℝ) * (C₀ + 1) ≤ srA.T。 -/ theorem addLeSr2 : (n : ℝ) * (C₀ + 1) ≤ srA.T :=
  mulLeSr3 n C₀ (by linarith [n.cast_nonneg (α := ℝ)]) (by positivity)
    (by nlinarith [n.cast_nonneg (α := ℝ), C₀.cast_nonneg (α := ℝ)])
/-- 用线性估计证明 ((n : ℝ) + 4) * C₀ + 21 ≤ srA.T。 -/ theorem addLeSr7 : ((n : ℝ) + 4) * C₀ + 21 ≤ srA.T :=
  (one_mul _).symm.trans_le (mulLeSr3 n C₀ (by linarith [n.cast_nonneg (α := ℝ)]) (by positivity) (by linarith))
/-- 给出 (2 * (n : ℝ) + 52) * ((n + 4) * C₀ + 21) 的上界。 -/ theorem addLeSr4 : (2 * (n : ℝ) + 52) * ((n + 4) * C₀ + 21) ≤ srA.T :=
  mulLeSr3 n C₀ (by linarith [n.cast_nonneg (α := ℝ)]) (by positivity) (by linarith)
/-- 用线性估计证明 (n : ℝ) * ((n + 4) * C₀ + 22) ≤ srA.T。 -/ theorem addLeSr3 : (n : ℝ) * ((n + 4) * C₀ + 22) ≤ srA.T :=
  mulLeSr3 n C₀ (by linarith [n.cast_nonneg (α := ℝ)]) (by positivity) (by linarith)
end Nat
/-- 逐步推得 s.t ^ a ≤ s.lam。 -/ theorem srA.SrLam.powLeLam {s : Sc} (h : srA.SrLam s) {a : ℕ} (ha : a ≤ K.al) : s.t ^ a ≤ s.lam :=
  (pow_le_pow_right₀ ((xLeSr (by norm_num)).trans h.1) ha).trans h.2.1
/-- 逐步推得 s.lam ^ a ≤ s.J。 -/ theorem srA.SrLam.lamBd13 {s : Sc} (h : srA.SrLam s) {a : ℕ} (ha : a ≤ K.be) : s.lam ^ a ≤ s.J :=
  (pow_le_pow_right₀ (by simpa using h.powLeLam (Nat.zero_le _)) ha).trans h.2.2
/-- 在给定条件下推出 srA.SrLam s。 -/ theorem subIffSr : ∀ᶠ s : Sc in subIff2, srA.SrLam s := iffIffSr.2 fun _ h => h
/-- 逐步推得 c ≤ s.t。 -/ theorem evalEqDep (c : ℝ) (hc : c ≤ srA.T) : ∀ᶠ s : Sc in subIff2, c ≤ s.t := subIffSr.mono fun _ h => hc.trans h.1
/-- 利用单调性证明 c * s.t ^ a ≤ s.lam。 -/ theorem evalE9 (c : ℝ) (a : ℕ) (hT : c ≤ srA.T) (ha : a + 1 ≤ K.al) : ∀ᶠ s : Sc in subIff2, c * s.t ^ a ≤ s.lam := by
  filter_upwards [evalEqDep c hT, evalEqDep 0 (Arithmetic.AbsCast.xLeSr (by norm_num)), subIffSr] with s hc h0 h
  calc c * s.t ^ a ≤ s.t * s.t ^ a := by gcongr
    _ = s.t ^ (a + 1) := by ring
    _ ≤ s.lam := h.powLeLam ha
/-- 借助整数运算证明 c ≤ s.lam。 -/
theorem cLeLam (c : ℝ) (hT : c ≤ srA.T) : ∀ᶠ s : Sc in subIff2, c ≤ s.lam := by simpa using evalE9 c 0 hT (Arithmetic.AbsCast.mvP3 (by intro _ _; omega))
/-- 利用单调性证明 c * s.lam ^ a ≤ s.J。 -/ theorem lamBd (c : ℝ) (a : ℕ) (hT : c ≤ srA.T) (ha : a + 1 ≤ K.be) : ∀ᶠ s : Sc in subIff2, c * s.lam ^ a ≤ s.J := by
  filter_upwards [cLeLam c hT, cLeLam 0 (Arithmetic.AbsCast.xLeSr (by norm_num)), subIffSr] with s hc h0 h
  calc c * s.lam ^ a ≤ s.lam * s.lam ^ a := by gcongr
    _ = s.lam ^ (a + 1) := by ring
    _ ≤ s.J := h.lamBd13 ha
/-- 借助整数运算证明 c ≤ s.J。 -/
theorem cBd (c : ℝ) (hT : c ≤ srA.T) : ∀ᶠ s : Sc in subIff2, c ≤ s.J := by simpa using lamBd c 0 hT (Arithmetic.AbsCast.mvP3 (by intro _ _; omega))
/-- 借助整数运算证明 2 ≤ s.t 等条件。 -/ theorem lamBd2 : ∀ᶠ s : Sc in subIff2, 2 ≤ s.t ∧ s.t ≤ s.lam ∧ s.lam ≤ s.J := by
  filter_upwards [evalEqDep 2 (Arithmetic.AbsCast.xLeSr (by norm_num)), subIffSr] with s h2 h
  exact ⟨h2, by simpa using h.powLeLam (a := 1) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)), by simpa using h.lamBd13 (a := 1) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega))⟩
/-- 逐步推得 2 ^ (n + 3) ≤ s.J。 -/ theorem powBd322 (n : ℕ) [hn : Bd (n : ℝ)] : ∀ᶠ s : Sc in subIff2, 2 ^ (n + 3) ≤ s.J := by
  have : n ≤ K.m := by exact_mod_cast hn.le
  filter_upwards [lamBd2, subIffSr] with s ⟨h2, _, hJA⟩ h
  exact (pow_le_pow_left₀ (by norm_num) h2 _).trans ((h.powLeLam (Arithmetic.AbsCast.mvP3 (by intro _ _; omega))).trans hJA)
omit K in
/-- 给出 c * x ^ b * x⁻¹ ^ (a + b + 1) 的上界。 -/ private theorem powBd160 {c x : ℝ} (hx : 0 < x) (hc : c ≤ x) (b a : ℕ) :
    c * x ^ b * x⁻¹ ^ (a + b + 1) ≤ x⁻¹ ^ a :=
  calc c * x ^ b * x⁻¹ ^ (a + b + 1) ≤ x * x ^ b * x⁻¹ ^ (a + b + 1) := by gcongr
    _ = (x * x⁻¹) ^ (b + 1) * x⁻¹ ^ a := by ring
    _ = x⁻¹ ^ a := by rw [mul_inv_cancel₀ hx.ne', one_pow, one_mul]
/-- 证明 c * s.t ^ b * s.erA (a + b + 1) ≤ s.erA a。 -/
theorem powBdA19 (c : ℝ) (b a : ℕ) (hT : c ≤ srA.T) : ∀ᶠ s : Sc in subIff2, c * s.t ^ b * s.erA (a + b + 1) ≤ s.erA a := by
  filter_upwards [evalEqDep c hT, evalEqDep 1 (Arithmetic.AbsCast.xLeSr (by norm_num))] with s hc h1
  exact powBd160 (one_pos.trans_le h1) hc b a
/-- 给出 c * s.lam ^ b * s.tiA (a + b + 1) 的上界。 -/
theorem lamBd4 (c : ℝ) (b a : ℕ) (hT : c ≤ srA.T) : ∀ᶠ s : Sc in subIff2, c * s.lam ^ b * s.tiA (a + b + 1) ≤ s.tiA a := by
  filter_upwards [cLeLam c hT, cLeLam 1 (Arithmetic.AbsCast.xLeSr (by norm_num))] with s hc h1
  exact powBd160 (one_pos.trans_le h1) hc b a
/-- 改写后证明 c * s.tiA 1 ≤ s.erA a。 -/ theorem mulBd7 (c : ℝ) (a : ℕ) (hT : c ≤ srA.T) (ha : a + 1 ≤ K.al) : ∀ᶠ s : Sc in subIff2, c * s.tiA 1 ≤ s.erA a := by
  filter_upwards [evalE9 c a hT ha, evalEqDep 1 (Arithmetic.AbsCast.xLeSr (by norm_num)), cLeLam 1 (Arithmetic.AbsCast.xLeSr (by norm_num))] with s hc ht hl
  have addBoundCls : 0 < s.t ^ a := by positivity
  rw [Sc.tiA, Sc.erA, pow_one, inv_pow, ← div_eq_mul_inv, ← one_div, div_le_div_iff₀ (by positivity) addBoundCls, one_mul]
  exact hc
/-- 改写后证明 1 ≤ s.erA a * s.lam。 -/ theorem oneLeLam_2 (a : ℕ) (ha : a + 1 ≤ K.al) : ∀ᶠ s : Sc in subIff2, 1 ≤ s.erA a * s.lam := by
  filter_upwards [evalE9 1 a (Arithmetic.AbsCast.xLeSr (by norm_num)) ha, evalEqDep 1 (Arithmetic.AbsCast.xLeSr (by norm_num))] with s hc ht
  rw [Sc.erA, inv_pow, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
  exact hc
/-- 证明 (∀ a, 0 < s.erA a) 等条件。 -/ theorem antitoneBd : ∀ᶠ s : Sc in subIff2, (∀ a, 0 < s.erA a) ∧ Antitone s.erA ∧ (∀ a, 0 < s.tiA a) ∧ Antitone s.tiA := by
  filter_upwards [evalEqDep 1 (Arithmetic.AbsCast.xLeSr (by norm_num)), cLeLam 1 (Arithmetic.AbsCast.xLeSr (by norm_num))] with s ht hl
  refine ⟨fun a => by unfold Sc.erA; positivity, fun a b hab => ?_, fun a => by unfold Sc.tiA; positivity, fun a b hab => ?_⟩
  · exact pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ ht) hab
  · exact pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hl) hab
/-- 利用单调性证明 20 * s.t ≤ s.logSubIff n C₀ 等条件。 -/ theorem mulLePow2 (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀) [Bd (n : ℝ)] : ∀ᶠ s : Sc in subIff2, 20 * s.t ≤ s.logSubIff n C₀ ∧
    s.logSubIff n C₀ ≤ ((n + 4) * C₀ + 21) * s.t ∧ (2 * s.J ^ C₀) ^ (n + 3) * s.J ^ 20 ≤ s.algMap n C₀ := by
  filter_upwards [cBd 2 (Arithmetic.AbsCast.xLeSr (by norm_num)), powBd322 n, evalEqDep 0 (Arithmetic.AbsCast.xLeSr (by norm_num))] with s h2 hn ht
  set N := (n + 4) * C₀ + 20 with hN
  have hJA : 0 < s.J := by linarith
  have hJEqVolume : 1 ≤ s.J ^ N := one_le_pow₀ (by linarith)
  have hlowAux : s.J ^ N ≤ s.algMap n C₀ := Nat.le_ceil _
  have hupAux : (s.algMap n C₀ : ℝ) ≤ s.J ^ (N + 1) :=
    calc (s.algMap n C₀ : ℝ) ≤ s.J ^ N + 1 := (Nat.ceil_lt_add_one (by positivity)).le
      _ ≤ s.J ^ N * 2 := by linarith
      _ ≤ s.J ^ N * s.J := by gcongr
      _ = s.J ^ (N + 1) := (pow_succ _ _).symm
  refine ⟨?_, ?_, le_trans ?_ hlowAux⟩
  · calc 20 * s.t ≤ (N : ℝ) * s.t := by gcongr; exact_mod_cast Nat.le_add_left _ _
      _ = Real.log (s.J ^ N) := (Real.log_pow _ _).symm
      _ ≤ s.logSubIff n C₀ := Real.log_le_log (by positivity) hlowAux
  · calc s.logSubIff n C₀ ≤ Real.log (s.J ^ (N + 1)) := Real.log_le_log (by linarith) hupAux
      _ = ((n + 4) * C₀ + 21) * s.t := by rw [Real.log_pow, hN, Sc.t]; push_cast; ring
  · have hC : (2 : ℝ) ^ (n + 3) ≤ s.J ^ C₀ := hn.trans (le_self_pow₀ (by linarith) (by omega))
    calc (2 * s.J ^ C₀) ^ (n + 3) * s.J ^ 20 = 2 ^ (n + 3) * ((s.J ^ C₀) ^ (n + 3) * s.J ^ 20) := by ring
      _ ≤ s.J ^ C₀ * ((s.J ^ C₀) ^ (n + 3) * s.J ^ 20) := by gcongr
      _ = s.J ^ N := by rw [hN]; ring
/-- 逐步推得 s.J ^ 9 ≤ instProperSpaceMat C₀ s.J。 -/ theorem powBd30 {C₀ : ℕ} (h : 10 ≤ C₀) : ∀ᶠ s : Sc in subIff2, s.J ^ 9 ≤ instProperSpaceMat C₀ s.J := by
  filter_upwards [cBd (361 ^ 2) (Arithmetic.AbsCast.xLeSr (by norm_num))] with s hJA
  have h1 : 1 ≤ s.J := le_trans (by norm_num) hJA
  have hx : 1 ≤ s.J ^ C₀ := one_le_pow₀ h1
  set m := ⌊s.J ^ C₀⌋₊
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast Nat.le_floor (by exact_mod_cast hx)
  have hlt : s.J ^ C₀ < m + 1 := Nat.lt_floor_add_one _
  have hle : (m : ℝ) ≤ s.J ^ C₀ := Nat.floor_le (by positivity)
  have hsub : UFRep.iocFilter m ⊆ (Finset.Icc ⌈s.J ^ C₀⌉₊ ⌊2 * s.J ^ C₀⌋₊).filter Nat.Prime := by
    refine Finset.filter_subset_filter _ fun q hq => ?_
    obtain ⟨hq1Aux, hq2Aux⟩ := Finset.mem_Ioc.1 hq
    refine Finset.mem_Icc.2 ⟨Nat.ceil_le.2 (hlt.le.trans (by exact_mod_cast hq1Aux)), Nat.le_floor ?_⟩
    have : (q : ℝ) ≤ 2 * m := by exact_mod_cast hq2Aux
    linarith
  have hTendstoEqBy : s.J ^ 10 ≤ 2 * m := by linarith [pow_le_pow_right₀ h1 h]
  exact (UFRep.powLeFilter hJA hTendstoEqBy).trans (by exact_mod_cast Finset.card_le_card hsub)
/-- 证明 instProperSpaceMat C₀ s.J 为正。 -/ theorem valPos13 {C₀ : ℕ} (h : 10 ≤ C₀) : ∀ᶠ s : Sc in subIff2, 0 < instProperSpaceMat C₀ s.J := by
  filter_upwards [powBd30 h, cBd 1 (Arithmetic.AbsCast.xLeSr (by norm_num))] with s hs h1
  exact_mod_cast (one_pos.trans_le (one_le_pow₀ h1)).trans_le hs
end Arithmetic.AbsCast
end
end

section -- P.M84951
open MeasureTheory ProbabilityTheory
open scoped NNReal
noncomputable section
namespace APF.Ultralimits.GaussianRealMgfTheory
/-- 给出 z ^ 4 的上界。 -/ private theorem powLeExp_8 (z : ℝ) : z ^ 4 ≤ 3 / 2 * (Real.exp (2 * z) + Real.exp (-2 * z)) := by
  have rootIff := Real.pow_div_factorial_le_exp (2 * |z|) (by positivity) 4
  have even : (2 * |z|) ^ 4 = 16 * z ^ 4 := by rw [mul_pow, Even.pow_abs (by norm_num)]; norm_num
  have side : Real.exp (2 * |z|) ≤ Real.exp (2 * z) + Real.exp (-2 * z) := by
    rcases abs_cases z with h | h <;> rw [h.1]
    · linarith [Real.exp_pos (-2 * z)]
    · rw [mul_neg, ← neg_mul]
      linarith [Real.exp_pos (2 * z)]
  rw [even] at rootIff
  norm_num [Nat.factorial] at rootIff
  linarith
/-- 化简后得到 (fun z : ℝ => z ^ 4) (gaussianReal 0 1) 的可积性。 -/ private theorem integrableGtGaussianReal_3 : Integrable (fun z : ℝ => z ^ 4) (gaussianReal 0 1) := by
  have := (memLp_id_gaussianReal (μ := 0) (v := 1) 4).integrable_norm_pow (p := 4) (by norm_num)
  simpa [Even.pow_abs (show Even 4 by norm_num)] using this
/-- 逐步推得 ∫ z, z ^ 4 ∂gaussianReal 0 1 ≤ 64。 -/ private theorem gaussianRealBound_3 : ∫ z, z ^ 4 ∂gaussianReal 0 1 ≤ 64 := by
  have int := fun t : ℝ => integrable_exp_mul_gaussianReal (μ := 0) (v := 1) t
  have mgf : ∀ t : ℝ, ∫ z, Real.exp (t * z) ∂gaussianReal 0 1 = Real.exp (t ^ 2 / 2) := fun t => by
    simpa [mgf] using congrFun (mgf_fun_id_gaussianReal (μ := 0) (v := 1)) t
  refine (integral_mono integrableGtGaussianReal_3 (((int 2).add (int (-2))).const_mul (3 / 2)) powLeExp_8).trans ?_
  simp only [Pi.add_apply]
  rw [integral_const_mul, integral_add (int 2) (int (-2)), mgf, mgf]
  have two : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  norm_num
  nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
/-- 给出 max (|a| - ρ) 0 ^ 2 的上界。 -/ private theorem maxLePow_4 {ρ : ℝ} (hρ : 0 < ρ) (a : ℝ) : max (|a| - ρ) 0 ^ 2 ≤ a ^ 4 / (16 * ρ ^ 2) := by
  have lin : max (|a| - ρ) 0 ≤ a ^ 2 / (4 * ρ) := by
    refine max_le ?_ (by positivity)
    rw [le_div_iff₀ (by positivity), ← sq_abs a]
    nlinarith [sq_nonneg (|a| - 2 * ρ)]
  refine (pow_le_pow_left₀ (le_max_right _ _) lin 2).trans_eq ?_
  field_simp
  norm_num
/-- 逐步推得 dist x (x.truncate ρ) ≤ 2 * σ ^ 2 / ρ。 -/
theorem distBound_41 {L : Type*} [CRL L] {x : L2F L} {σ : ℝ} (law : x.rankMes = (gaussianReal 0 1).map fun z => σ * z)
    {ρ : ℝ≥0} (hρ : 0 < ρ) : dist x (x.truncate ρ) ≤ 2 * σ ^ 2 / ρ := by
  have pos : (0 : ℝ) < ρ := hρ
  refine (sq_le_sq₀ dist_nonneg (by positivity)).1 ?_
  rw [L2F.distEqMax, law, integral_map (by fun_prop) (by fun_prop)]
  calc ∫ z, max (|σ * z| - ρ) 0 ^ 2 ∂gaussianReal 0 1
      ≤ ∫ z, σ ^ 4 / (16 * ρ ^ 2) * z ^ 4 ∂gaussianReal 0 1 := integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) (integrableGtGaussianReal_3.const_mul _)
          (.of_forall fun z => (maxLePow_4 pos _).trans_eq (by ring))
    _ ≤ σ ^ 4 / (16 * ρ ^ 2) * 64 := by
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left gaussianRealBound_3 (by positivity)
    _ = (2 * σ ^ 2 / ρ) ^ 2 := by ring
end APF.Ultralimits.GaussianRealMgfTheory
end
end

section -- P.M15542
noncomputable section
namespace APF.FlatR.TagTranspose
variable {C R A B : Type}
/-- 由定义直接得到 (e.up c).matGroup = e.matGroup.up c。 -/ theorem tagEq_3 (e : mvMat A) (c : ℝ) : (e.up c).matGroup = e.matGroup.up c := rfl
end APF.FlatR.TagTranspose
end
end

section -- P.M28993
end

section -- P.M51285
end
