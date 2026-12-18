import Conjectures.Goldbach.AlreadSlopeTwo.ImageEstimates2
import Conjectures.Goldbach.AlreadSlopeTwo.ImageDefectEstimates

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

/-! 在各个素数处比较子模与其像的秩，用行列式和互素条件估计局部次数的损失。 把模素数幂的滤过延拓到维特系数，检验线性运算与行变换的相容性。 -/

section -- P.M55909
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.CMProps.DepFactTheory_2
open APF APF.Ultralimits APF.PPM APF.PPM.WittGeo Arithmetic.AllDegreesForm RMA
/-- 用存在条件刻画与和有关的性质。 -/ def PrimeSubfieldCond_29 : Prop := ∀ (p : ℕ) [Fact p.Prime] {m : ℕ} {Ω M : FMS.{0} (ResGeo.PFC p)} {κ : ℝ}
  (X : SFModules m Ω κ) {Φ : Ω.toSMS.Hom M.toSMS} (h : FMS.SubAppH Φ), p ≠ 2 → ∃ c : ℝ, ∀ᶠ D in atTop, ∃ u : PrStab (n := m + 1) (fun z => (X.finsuppEqAdd z).map h) D c,
      ∀ ξ, u.U ξ = ofFnUnits (fun z => (X.finsuppEqAdd z).map h) D ξ
/-- 用存在条件刻画与有限类型的基数有关的性质。 -/ def PrimeNeZeroCond_77 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResGeo.ResGG p) (n : ℕ) (ζ : BotCases W n)
  (κ : ℝ) {σ : Type} [Fintype σ] [DecidableEq σ] (j : σ → ℕ) (E : σ × Bool → MSS → ZMod (p ^ n)) (d : CardSubMemH ζ κ j E)
  (D c : ℕ) (u : ∀ β, PrStab (d.prod5 β) D c), ∃ w : SACell d.midMem D (Fintype.card σ * c), ∀ ξ, (w.U ξ).1 = univList fun β => ((u β).U (ξ β)).1
/-- 规定维特向量所需满足的全称条件。 -/ def PrimeDepCond_16 : Prop := ∀ (p : ℕ) [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
  (y : ι → WittVectorSubfieldCarrier p), IsFrame (Matrix.of (G.rkE dep y fun α : G.mat2 dep => Pi.single α (1 : WittVectorSubfieldCarrier p)))
/-- 要求 matrixFinrankEq ξ E y ∅ = 0 等条件。 -/ def PrimeNeZeroCond_78 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResGeo.ResGG p) (n : ℕ) (ζ : BotCases W n)
  (ξ : SubmodZModCarrier W n) (κ : ℝ) {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (E : G.mat2 dep → MSS → ZMod (p ^ n))
  (y : ι → WittVectorSubfieldCarrier p) (hj : ∀ β : WCP.inrE dep, β.1.2 < n), BaseSubmodZModBotData ζ ξ κ → LocU (fun ω α => E α ω) →
    IsFrame (Matrix.of (G.rkE dep y fun α : G.mat2 dep => Pi.single α (1 : WittVectorSubfieldCarrier p))) →
    matrixFinrankEq ξ E y ∅ = 0 ∧ ∀ (β : WCP.inrE dep) (T : Finset (WCP.inrE dep)), β ∉ T → matrixFinrankEq ξ E y (insert β T) =
        (APF.RMA.box (ξ E (matrixAux_177 β (y β.1.1)) (Pi.single ((), ⟨β.1.2, hj β⟩) 1)) (matrixFinrankEq ξ E y T))
/-- 规定模整数环所需满足的全称条件。 -/ def PrimeNeZeroCond_79 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResGeo.ResGG p) (n : ℕ) (ζ : BotCases W n) (κ : ℝ)
  {σ : Type} [Fintype σ] [DecidableEq σ] (j : σ → ℕ) (E : σ × Bool → MSS → ZMod (p ^ n)) (d : CardSubMemH ζ κ j E) (D : ℕ)
  (c : ℝ) (u : ∀ β, PrStab (d.prod5 β) D c) (ξ : WCP.Pt p σ (midCl p)) (t : σ → W.M.F) (cone : Finset σ → W.M.F)
  (ε : ℝ), cone ∅ = 0 → (∀ β T, β ∉ T → cone (insert β T) = (APF.RMA.box (t β) (cone T))) → (∀ β, LocSm2 ((u β).U (ξ β)).1 (d.prod5 β 0).up (t β) ε) →
    ∀ T, LocSm2 (univList fun β => ((u β).U (ξ β)).1) (fractionSr ζ j E 0 (eval3 T) 0) (cone T) (T.card * ε)
/-- 要求满足 PrimeNeZeroCond_57。 -/ def ArithAllDegreesFormCond_84 : Prop :=
  PrimeSubfieldCond_29 → PrimeNeZeroCond_77 → PrimeDepCond_16 → PrimeNeZeroCond_78 → PrimeNeZeroCond_79 → PrimeNeZeroCond_57
end Arithmetic.AllDegreesForm.CMProps.DepFactTheory_2
end
end

section -- P.M06977
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.CMProps.DepFactTheory_2
open APF APF.Ultralimits APF.PPM APF.PPM.WittGeo Arithmetic.AllDegreesForm RMA
open FMS SMS APF.ResGeo
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResGG p} {n : ℕ} {ζ : Ultralimits.BotCases W n} {κ : ℝ}
  {σ : Type} [Fintype σ] [DecidableEq σ] {j : σ → ℕ} {E : σ × Bool → MSS → ZMod (p ^ n)}
omit [Fintype σ] in
/-- 求出 eval3 (insert β T) 的等价表达式。 -/ private theorem insertEqSingle {β : σ} {T : Finset σ} (h : β ∉ T) : eval3 (insert β T) = Pi.single β 1 + eval3 T := by
  ext β' : 1
  by_cases e : β' = β
  · simp [eval3, e, h]
  · simp [eval3, e]
/-- 求出 fractionSr ζ j E z (eval3 (insert β T)) 0 的等价表达式。 -/ private theorem insertWeightedShift (d : CardSubMemH ζ κ j E) (z : σ → ℤ) {β : σ} {T : Finset σ} (h : β ∉ T) :
    fractionSr ζ j E z (eval3 (insert β T)) 0 = (APF.RMA.box ((d.prod5 β (z β)).up) (fractionSr ζ j E z (eval3 T) 0)) := by
  rw [← d.singleEqProd2, ← d.add143, insertEqSingle h, add_zero]
/-- 求出 fractionSr ζ j E z (eval3 T) 0 的等价表达式。 -/ private theorem indOnEmptyEq2 (d : CardSubMemH ζ κ j E) {z z' : σ → ℤ} {T : Finset σ} (h : ∀ β ∈ T, z β = z' β) :
    fractionSr ζ j E z (eval3 T) 0 = fractionSr ζ j E z' (eval3 T) 0 := by
  induction T using Finset.induction_on with
  | empty => exact (d.evalEqU z fun _ => le_rfl).trans (d.evalEqU z' fun _ => le_rfl).symm
  | insert β T hβ ih =>
    rw [insertWeightedShift d z hβ, insertWeightedShift d z' hβ, h β (Finset.mem_insert_self β T), ih fun β' hβ' => h β' (Finset.mem_insert_of_mem hβ')]
/-- 证明关于d.prod5的断言。 -/ private theorem prodEq_115 (d : CardSubMemH ζ κ j E) (β β' : σ) (h : β ≠ β') (w w') :
    (d.prod5 β w).DifferentiableIcc (d.prod5 β' w').up ∧ (d.prod5 β w).DifferentiableIcc (d.prod5 β' w').degEv := d.prod15 h w w'
section Product
variable {d : CardSubMemH ζ κ j E} {D : ℕ} {c : ℝ} (u : ∀ β, PrStab (d.prod5 β) D c)
/-- 给出 overAux_22 的逐点定义。 -/ private def overAux_22 (ξ : WCP.Pt p σ (midCl p)) : (mvMat W.M)ˣ :=
  valInvMulE (prodEq_115 d) (fun β => (u β).U (ξ β)) fun β => (u β).over (ξ β)
/-- 由定义直接得到overAux_22的等式。 -/ private theorem overEq_7 (ξ : WCP.Pt p σ (midCl p)) :
    (overAux_22 u ξ).1 = univList fun β => ((u β).U (ξ β)).1 := rfl
/-- 由定义直接得到overAux_22的等式。 -/ private theorem overEq_9 (ξ : WCP.Pt p σ (midCl p)) :
    (overAux_22 u ξ)⁻¹.1 = univList fun β => ((u β).U (ξ β))⁻¹.1 := rfl
/-- 利用外延性证明 overAux_22 u 0 = 1。 -/ private theorem overEqOne_2 : overAux_22 u 0 = 1 :=
  Units.ext (by simp only [overEq_7, Pi.zero_apply, PrStab.U_zero]; exact one48)
/-- 改写后证明d.midMem.SAEndSupp的等式。 -/ private theorem cellOverGt {f : σ → WittVector p (midCl p) → mvMat W.M} {co : ∀ β, (Fin (j β + 1) →₀ ℕ) → mvMat W.M}
    (hf : ∀ β ξ, Over (d.prod5 β) (f β ξ)) (grA : ∀ β, IsLocalIdeal (d.prod5 β 0) D (f β) (co β)) :
    d.midMem.SAEndSupp D fun ξ => univList fun β => f β (ξ β) := fun k k' => by
  have cell := d.midMem.max11 d.cellIff2.hCellEqProd d.cellIff2.hCellEqProd2 D
  have pr : ∀ (k : σ → ℤ) β, Over (d.prod5 β) ((d.prod5 β 0).degMinpoly p D (k β)) := fun _ _ => .instMulIdCard 0 _
  obtain ⟨x, wt, val⟩ := prodMemSMon (fun β => (grA β).mulMemSMon (k' β) (k β)) Finset.univ.toList
  refine ⟨x, fun I hI β => ?_, fun ξ => ?_⟩
  · rw [wt I hI, Finset.sum_map_toList, Finset.univ_sum_single]
  · rw [cell, cell, mul210 (prodEq_115 d) (pr k') fun β => hf β _, mul210 (prodEq_115 d) (fun β => (pr k' β).mul (hf β _)) (pr k)]
    exact val ξ
/-- 证明 Stab (overAux_22 u ξ).1 S。 -/ private theorem stabOver_2 {S : W.M.Sub Unit} (h : ∀ β w, (d.prod5 β w).MsSetCell S)
    (ξ : WCP.Pt p σ (midCl p)) : Stab (overAux_22 u ξ).1 S := stabProd (fun β => (u β).stab10 _ (h β)) _
/-- 证明关于Commute的断言。 -/ private theorem commuteOver_2 (ξ : WCP.Pt p σ (midCl p)) {F : Set (σ → ℝ)} (hF : MeasurableSet F) :
    Commute (overAux_22 u ξ).1 (d.midMem.e (morGt ⁻¹' F)) := d.midMem.commute16 (msMorGt hF) (stabOver_2 u (fun β w => d.prodCell β w hF) ξ)
    (stabOver_2 u (fun β w => d.prodCell β w hF.compl) ξ)
/-- 改写后证明左端表达式等于 d.C.cell {ω | a ≤ (ω β).2}。 -/ private theorem cellEq_17 (ξ : WCP.Pt p σ (midCl p)) (β : σ) (a : ℝ) :
    (d.C.cell {ω | a ≤ (ω β).2}).sub3 (overAux_22 u ξ).1 = d.C.cell {ω | a ≤ (ω β).2} := by
  rw [d.cellIff2.hCellEqStep, ← d.single38 0]
  exact aEqB4 (stabOver_2 u (fun β' w => d.lam4 β' w 0 rfl a) ξ) (appEnd _ _).ge
variable (hc : 0 ≤ c)
include hc
/-- 分情况证明关于有限类型的基数的断言。 -/ private theorem overCard_2 (ξ ε : WCP.Pt p σ (midCl p)) (β : σ) :
    LocSm2 ((overAux_22 u ε)⁻¹ * (overAux_22 u ξ)⁻¹ * overAux_22 u (ξ + ε)).1 (d.prod5 β 0).up (d.prod5 β 0).up
      (Fintype.card σ * (c / (p : ℝ) ^ D)) := by
  have inv : ∀ (ξ : WCP.Pt p σ (midCl p)) β, Over (d.prod5 β) ((u β).U (ξ β))⁻¹.1 := fun ξ β => ((u β).over _).fderivE
  rw [Units.val_mul, Units.val_mul, overEq_9, overEq_9, overEq_7, mul210 (prodEq_115 d) (inv ε) (inv ξ),
    mul210 (prodEq_115 d) (fun β => (inv ε β).mul (inv ξ β)) fun β => (u β).over _, ← Finset.card_univ, ← Finset.length_toList]
  refine prodA3 (fun β' => ?_) _
  by_cases h : β' = β
  · subst h
    exact (sgSubIff.1 ((u β').castGtNe (ξ β') (ε β'))).1
  · have comapBd := fun a w => (d.prod15 h w 0).1 a
    refine (LocSm2.subZeroSubmSys fun a => ?_).mono (by positivity)
    exact (((u β').stab3 _ (comapBd a)).mul ((u β').stab3 _ (comapBd a))).mul ((u β').stab10 _ (comapBd a))
/-- 分情况证明关于乘方的断言。 -/ private theorem offEqRight {z z' : σ → ℤ} {β : σ} (h₀ : z β = 0) (off : ∀ β', β' ≠ β → z' β' = z β')
    (T : Finset σ) : LocSm2 ((u β).U (z' β)).1 (fractionSr ζ j E z (eval3 T) 0) (fractionSr ζ j E z' (eval3 T) 0) (c / (p : ℝ) ^ D) := by
  have sumSm2 : ∀ T : Finset σ, β ∉ T → LocSm2 ((u β).U (z' β)).1 (fractionSr ζ j E z (eval3 T) 0) (fractionSr ζ j E z' (eval3 T) 0) 0 := fun T hT => by
    rw [indOnEmptyEq2 d (z := z') (z' := z) fun β' hβ' => off β' fun e => hT (e ▸ hβ')]
    exact .subZeroSubmSys fun a => (u β).stab10 _ fun w => d.lam4 β w z (ite_eq_right hT) a
  by_cases hβ : β ∈ T
  · rw [← Finset.insert_erase hβ, insertWeightedShift d z (T.notMem_erase β), insertWeightedShift d z' (T.notMem_erase β), h₀, Int.cast_zero]
    simpa only [add_zero] using (sgSubIff.1 ((u β).pt (z' β))).1.box (sumSm2 _ (T.notMem_erase β))
  · exact (sumSm2 T hβ).mono (by positivity)
/-- 用归纳法证明乘方的归属条件。 -/ private theorem prodGt25 (z : σ → ℤ) (T : Finset σ) {l : List σ} (hl : l.Nodup) :
    LocSm2 (l.map fun β => ((u β).U (z β)).1).prod (fractionSr ζ j E 0 (eval3 T) 0)
      (fractionSr ζ j E (fun β => if β ∈ l then z β else 0) (eval3 T) 0) (l.length * (c / (p : ℝ) ^ D)) := by
  induction l with
  | nil => simpa [Pi.zero_def] using LocSm2.subZeroSubmSys fun a => Stab.ackMem ((fractionSr ζ j E 0 (eval3 T) 0).step a)
  | cons β l ih =>
    obtain ⟨hβ, hl⟩ := List.nodup_cons.1 hl
    have step := offEqRight u hc (z := fun β => if β ∈ l then z β else 0)
      (z' := fun β' => if β' ∈ β :: l then z β' else 0) (ite_eq_right hβ) (fun β' h => by simp [h]) T
    rw [ite_eq_left List.mem_cons_self] at step
    rw [List.map_cons, List.prod_cons, List.length_cons, Nat.cast_succ, add_mul, one_mul]
    exact (step.mul (ih hl)).mono (add_comm _ _).le
/-- 化简后得到关于有限类型的基数的断言。 -/ private theorem overCard (z : σ → ℤ) (T : Finset σ) :
    LocSm2 (overAux_22 u (WCP.wittVec2 p (midCl p) z)).1 (fractionSr ζ j E 0 (eval3 T) 0)
      (fractionSr ζ j E z (eval3 T) 0) (Fintype.card σ * (c / (p : ℝ) ^ D)) := by
  have all := prodGt25 u hc z T Finset.univ.nodup_toList
  simp only [Finset.mem_toList, Finset.mem_univ, ite_true, Finset.length_toList, Finset.card_univ] at all
  exact all
end Product
/-- 改写后证明条件 PrimeNeZeroCond_77。 -/ theorem castNonnegConst : PrimeNeZeroCond_77 := by
  intro p _ _ W n ζ κ σ _ _ j E d D c u
  have hc : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have const : ((Fintype.card σ * c : ℕ) : ℝ) / (p : ℝ) ^ D = Fintype.card σ * ((c : ℝ) / (p : ℝ) ^ D) := by
    rw [Nat.cast_mul, mul_div_assoc]
  refine ⟨{ U := overAux_22 u
            zero := overEqOne_2 u
            poly := cellOverGt (fun β => (u β).over) fun β => (u β).smE
            hGt_5 := cellOverGt (fun β ξ => ((u β).over ξ).fderivE) fun β => (u β).hGt_6
            measurableSetCommute := fun ξ _ => commuteOver_2 u ξ
            hCell3 := cellEq_17 u
            castGtNe := fun ξ ε β a => ?_
            pt := fun z T a => const ▸ overCard u hc z T a }, fun ξ => overEq_7 u ξ⟩
  rw [const]
  exact (congrArg _ (d.cellIff2.hCellEqProd β a)).trans_le
    ((overCard_2 u hc ξ ε β a).trans_eq (d.cellIff2.hCellEqProd β _).symm)
end Arithmetic.AllDegreesForm.CMProps.DepFactTheory_2
end
end

section -- P.M04718
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.CMProps.DepFactTheory_2
open APF APF.Ultralimits APF.PPM APF.PPM.WittGeo Arithmetic.AllDegreesForm RMA
namespace PrimeNeZeroCond_79
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResGeo.ResGG p} {n : ℕ} {ζ : BotCases W n} {κ : ℝ}
  {σ : Type} [Fintype σ] [DecidableEq σ] {j : σ → ℕ} {E : σ × Bool → MSS → ZMod (p ^ n)}
omit [Fintype σ] in
/-- 求出 eval3 (insert β T) 的等价表达式。 -/ theorem insertEqSingle {β : σ} {T : Finset σ} (h : β ∉ T) : eval3 (insert β T) = Pi.single β 1 + eval3 T := by
  ext β' : 1
  by_cases e : β' = β
  · simp [eval3, e, h]
  · simp [eval3, e]
omit [Fintype σ] in
/-- 利用外延性证明 eval3 (∅ : Finset σ) = 0。 -/ theorem aevalEqEqZero_18 : eval3 (∅ : Finset σ) = 0 := by
  ext β : 1
  simp [eval3]
/-- 逐点验证 fractionSr ζ j E 0 0 0 = 0。 -/ theorem valueEqZero_1065 (d : CardSubMemH ζ κ j E) : fractionSr ζ j E 0 0 0 = 0 := by
  obtain ⟨_, _, zeta⟩ := d.ex.zeta
  have h := zeta.smul (smZMod57 0 E) 0 (smZMod56 n j 0 0) (d.smModGt8 0)
  have w : smZMod56 n j (0 : σ → ℝ≥0) 0 = 0 := funext fun q => by simp [smZMod56]
  simp only [zero_smul, RMA.valEqZero3] at h
  change ζ (smZMod57 0 E) (smZMod56 n j 0 0) = 0
  rw [w]
  exact h
/-- 求出 fractionSr ζ j E 0 (eval3 (insert β T)) 0 的等价表达式。 -/ theorem insert4 (d : CardSubMemH ζ κ j E) {β : σ} {T : Finset σ} (h : β ∉ T) :
    fractionSr ζ j E 0 (eval3 (insert β T)) 0 = (APF.RMA.box ((d.prod5 β 0).up) (fractionSr ζ j E 0 (eval3 T) 0)) := by
  have single := d.singleEqProd2 0 β
  simp only [Pi.zero_apply, Int.cast_zero] at single
  rw [← single, ← d.add143, insertEqSingle h, add_zero]
/-- 分情况证明 LocSm2 φ 0 0 0。 -/ theorem subZeroLeTop {K : Type} [Field K] {M : FMS.{0} K} (φ : mvMat M) : LocSm2 φ 0 0 0 := fun a => by
  rw [sub_zero, L2F.stepEqBot]
  split_ifs
  · exact le_top
  · exact (SMS.Sub.subEqBot5 φ).le
/-- 用归纳法证明LocSm2的等式。 -/ theorem commuteEqOrNeGt (d : CardSubMemH ζ κ j E) {D : ℕ} {c : ℝ} (u : ∀ β, PrStab (d.prod5 β) D c)
    (ξ : WCP.Pt p σ (midCl p)) (β : σ) {y : W.M.F} {ε : ℝ}
    (h : LocSm2 ((u β).U (ξ β)).1 (d.prod5 β 0).up y ε) : LocSm2 (univList fun β => ((u β).U (ξ β)).1) (d.prod5 β 0).up y ε := by
  set f : σ → mvMat W.M := fun β => ((u β).U (ξ β)).1
  have mvPNeEval : ∀ a b, Commute (f a) (f b) := fun a b => by
    rcases eq_or_ne a b with rfl | ne
    · exact Commute.refl _
    · exact ((u a).over (ξ a)).commute6 (d.prod15 ne) ((u b).over (ξ b))
  have mem : β ∈ (Finset.univ : Finset σ).toList := Finset.mem_toList.2 (Finset.mem_univ β)
  have nd := Finset.nodup_toList (Finset.univ : Finset σ)
  have split : univList f = f β * ((Finset.univ.toList.erase β).map f).prod := by
    rw [univList, ← List.prod_cons, ← List.map_cons]
    exact ((List.perm_cons_erase mem).map f).prod_eq' (List.pairwise_map.2 (List.pairwise_of_forall fun a b => mvPNeEval a b))
  have adjLeSm : ∀ a, ResGeo.Stab ((Finset.univ.toList.erase β).map f).prod ((d.prod5 β 0).up.step a) := fun a =>
    List.prod_induction (fun φ => ResGeo.Stab φ _) (fun _ _ h h' => h.mul h') (ResGeo.Stab.ackMem _) fun x hx => by
      obtain ⟨β', hβ', rfl⟩ := List.mem_map.1 hx
      have ne : β' ≠ β := (nd.mem_erase_iff.1 hβ').1
      exact (u β').stab10 (ξ β') fun z => (d.prod15 ne z 0).1 a
  rw [split]
  simpa using h.mul (LocSm2.subZeroSubmSys adjLeSm)
end PrimeNeZeroCond_79
open PrimeNeZeroCond_79 in
/-- 用归纳法证明条件 PrimeNeZeroCond_79。 -/ theorem coneShift : PrimeNeZeroCond_79 := by
  intro p _ _ W n ζ κ σ _ _ j E d D c u ξ t cone ε coneShift_2 coneShift_3 shift T
  induction T using Finset.induction_on with
  | empty =>
    rw [aevalEqEqZero_18, valueEqZero_1065 d, coneShift_2, Finset.card_empty, Nat.cast_zero, zero_mul]
    exact subZeroLeTop _
  | insert β T hβ ih =>
    rw [insert4 d hβ, coneShift_3 β T hβ, Finset.card_insert_of_notMem hβ, Nat.cast_succ, add_one_mul]
    exact ((commuteEqOrNeGt d u ξ β (shift β)).box ih).mono (add_comm _ _).le
end Arithmetic.AllDegreesForm.CMProps.DepFactTheory_2
end
end

section -- P.M36519
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.CMProps.DepFactTheory_2
open APF APF.Ultralimits APF.PPM APF.PPM.WittGeo Arithmetic.AllDegreesForm RMA
variable {ι : Type} [DecidableEq ι] {dep : ι → ℕ}
/-- 根据条件分段定义 matrixDep_17。 -/ private def matrixDep_17 (n : ℕ) (β : WCP.inrE dep) : G.mat2 dep × Fin n → ℝ≥0 := fun q =>
  if q.1 = (β, false) ∧ (q.2 : ℕ) = β.1.2 then 1 else 0
/-- 逐点验证G.wt的等式。 -/ private theorem depAux_108 (n : ℕ) :
    G.wt dep (n := n) (eval3 (∅ : Finset (WCP.inrE dep))) 0 = 0 := by
  funext q
  simp [G.wt, eval3]
/-- 分情况证明和的等式。 -/ private theorem depAux_101 (n : ℕ) {β : WCP.inrE dep} {T : Finset (WCP.inrE dep)}
    (hβ : β ∉ T) : G.wt dep (n := n) (eval3 (insert β T)) 0 = matrixDep_17 n β + G.wt dep (eval3 T) 0 := by
  funext q
  rcases q with ⟨⟨γ, b⟩, k⟩
  by_cases hγ : γ = β
  · subst hγ
    cases b <;> simp [G.wt, eval3, matrixDep_17, hβ, G.InrD.matDep]
  · cases b <;> simp [G.wt, eval3, matrixDep_17, hγ, G.InrD.matDep]
/-- 分情况证明左端表达式等于 matrixAux_177 β (y β.1.1)。 -/ private theorem matrixEq_1202 {p : ℕ} [Fact p.Prime] (y : ι → WittVectorSubfieldCarrier p) (β : WCP.inrE dep) :
    (Matrix.of (G.rkE dep y fun α : G.mat2 dep => Pi.single α (1 : WittVectorSubfieldCarrier p))).submatrix
      (fun _ : Unit => (β, false)) id = matrixAux_177 β (y β.1.1) := by
  ext _ x
  rcases x with ⟨γ, b⟩
  by_cases hγ : γ = β
  · subst hγ
    cases b <;> simp [G.rkE, matrixAux_177, G.InrD.submatId]
  · cases b <;> simp [G.rkE, matrixAux_177, G.InrD.submatId, hγ]
/-- 逐点验证左端表达式等于 Pi.single ((), ⟨β.1.2, hβ⟩) 1。 -/ private theorem matrixDepEqSingle (n : ℕ) (β : WCP.inrE dep) (hβ : β.1.2 < n) :
    (fun q : Unit × Fin n => matrixDep_17 n β ((β, false), q.2)) = Pi.single ((), ⟨β.1.2, hβ⟩) 1 := by
  funext ⟨⟨⟩, k⟩
  simp [matrixDep_17, Pi.single_apply, Prod.ext_iff, Fin.ext_iff]
/-- 分情况证明条件 PrimeNeZeroCond_78。 -/ theorem depCone : PrimeNeZeroCond_78 := by
  intro p _ _ W n ζ ξ κ ι _ _ dep E y hj matNeZero hE hw
  have cone : ∀ T, matrixFinrankEq ξ E y T =
      ξ E (Matrix.of (G.rkE dep y fun α : G.mat2 dep => Pi.single α (1 : WittVectorSubfieldCarrier p))) (G.wt dep (eval3 T) 0) := fun _ => rfl
  refine ⟨?_, fun β T hβ => ?_⟩
  · rw [cone, depAux_108]
    calc _ = ξ E _ ((0 : ℝ≥0) • (0 : G.mat2 dep × Fin n → ℝ≥0)) := by rw [zero_smul]
      _ = 0 := by rw [matNeZero.smul E _ 0 0 hE hw, RMA.valEqZero3]
  · rw [cone, cone, depAux_101 n hβ, matNeZero.add E _ _ _ hE hw]
    congr 1
    let i : Unit ↪ G.mat2 dep := ⟨fun _ => (β, false), fun _ _ _ => rfl⟩
    rw [matNeZero.sub E _ i _ hE hw]
    · rw [← matrixEq_1202 y β, ← matrixDepEqSingle n β (hj β)]
      rfl
    · rintro ⟨γ, k⟩ hγ
      rw [matrixDep_17]
      split_ifs with h
      · exact absurd ⟨(), h.1.symm⟩ hγ
      · rfl
end Arithmetic.AllDegreesForm.CMProps.DepFactTheory_2
end
end

section -- P.M63359
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.CMProps.DepFactTheory_2
open APF APF.Ultralimits APF.PPM APF.PPM.WittGeo Arithmetic.AllDegreesForm RMA
/-- 逐步推得条件 ArithAllDegreesFormCond_84。 -/ theorem depElimInr_2 : ArithAllDegreesFormCond_84 := by
  intro depAux_137 submodZMod_29 hClosedBallCons hRootAux_3 submodZModDep p _ _ W n ζ ξ κ l ι _ _ dep E s hp hDepPos_3 hC hE
  have hj : ∀ β : WCP.inrE dep, fIff dep β < n := fun β => lt_of_lt_of_le β.2 (hDepPos_3 β.1.1)
  obtain ⟨b, hb⟩ := hC.action (fIff dep) hj E hE
  let d : CardSubMemH ζ κ (fIff dep) E := ⟨hC.exact, hj, hE, b⟩
  choose c₁ hc₁ using fun β : WCP.inrE dep => depAux_137 p (b.X β) (b.logAbs β) hp
  let domDeg : (ι → WittVectorSubfieldCarrier p) → ι → WittVectorSubfieldCarrier p := fun y i => (WittVector.frobenius)^[dep i - 1] (y i)
  choose c₂ hc₂ using fun q : WCP.inrE dep × s => hb q.1 (domDeg q.2.1 q.1.1.1)
  obtain ⟨C, sizes6⟩ := (Set.finite_range (Sum.elim c₁ c₂)).bddAbove
  have hK₁ : ∀ β, c₁ β ≤ ⌈C⌉₊ := fun β => (sizes6 ⟨Sum.inl β, rfl⟩).trans (Nat.le_ceil C)
  have hK₂ : ∀ q, c₂ q ≤ ⌈C⌉₊ := fun q => (sizes6 ⟨Sum.inr q, rfl⟩).trans (Nat.le_ceil C)
  refine ⟨d, Fintype.card (WCP.inrE dep) * ⌈C⌉₊, ?_⟩
  filter_upwards [eventually_all.2 hc₁, eventually_all.2 hc₂] with D hPowBd73 hPowBd75
  choose u hu using hPowBd73
  let u' : ∀ β, PrStab (d.prod5 β) D (⌈C⌉₊ : ℕ) := fun β => (u β).mono (hK₁ β)
  obtain ⟨w, hw⟩ := submodZMod_29 p W n ζ κ (fIff dep) E d D ⌈C⌉₊ u'
  refine ⟨w, fun y hy x hx T a => ?_⟩
  have hsplit := hRootAux_3 p W n ζ ξ κ dep E (domDeg y) hj hC.matNeZero hE (hClosedBallCons p dep (domDeg y))
  have hpD : (0 : ℝ) < (p : ℝ) ^ D := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) D
  have ht : ∀ β, LocSm2 ((u' β).U (x β)).1 (d.prod5 β 0).up
      (ξ E (matrixAux_177 β (domDeg y β.1.1)) (Pi.single ((), ⟨β.1.2, hj β⟩) 1)) ((⌈C⌉₊ : ℕ) / (p : ℝ) ^ D) := by
    intro β
    have hn := (sgSubIff.1 (hPowBd75 ⟨β, y, hy⟩ (x β) (hx β))).1
    rw [← hu β (x β)] at hn
    exact hn.mono (div_le_div_of_nonneg_right (hK₂ _) hpD.le)
  have algMap147 := submodZModDep p W n ζ κ (fIff dep) E d D _ u' x _ (matrixFinrankEq ξ E (domDeg y)) _ hsplit.1 hsplit.2 ht T
  have hcard : (T.card : ℝ) * ((⌈C⌉₊ : ℕ) / (p : ℝ) ^ D) ≤ ((Fintype.card (WCP.inrE dep) * ⌈C⌉₊ : ℕ) : ℝ) / (p : ℝ) ^ D := by
    rw [Nat.cast_mul, mul_div_assoc]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Finset.card_le_univ T)) (by positivity)
  have key := algMap147.mono hcard a
  rw [hw x]
  simp only [subAux_29, mul_one]
  exact key
end Arithmetic.AllDegreesForm.CMProps.DepFactTheory_2
end
end

section -- P.M16313
noncomputable section
namespace Arithmetic.AllDegreesForm.CMProps.DepFactTheory_2
open APF APF.PPM Arithmetic.AllDegreesForm
namespace PrimeDepCond_16
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ}
/-- 分情况证明维特向量的等式。 -/ theorem singleMatrix_3 [DecidableEq ι] (a l : G.mat2 dep) :
    ((Pi.single a (1 : WittVectorSubfieldCarrier p) : G.mat2 dep → WittVectorSubfieldCarrier p) l).coeff 0 = (Pi.single a (1 : ResGeo.PFC p) : G.mat2 dep → _) l := by
  rw [Pi.single_apply, Pi.single_apply]
  split_ifs <;> simp [WittVector.one_coeff_zero, WittVector.zero_coeff]
/-- 根据条件分段定义 wittShear。 -/ def wittShear (c : ι → ResGeo.PFC p) : (G.mat2 dep → ResGeo.PFC p) →ₗ[ResGeo.PFC p] (G.mat2 dep → ResGeo.PFC p) where
  toFun x α := x α + if α.2 then c α.1.submatId * x (α.1, false) else 0
  map_add' x x' := by
    funext α
    rcases α with ⟨β, _ | _⟩ <;> simp; ring
  map_smul' a x := by
    funext α
    rcases α with ⟨β, _ | _⟩ <;> simp; ring
/-- 逐点验证线性映射的等式。 -/ theorem linearMapKer_8 (c : ι → ResGeo.PFC p) : LinearMap.ker (wittShear (dep := dep) c) = ⊥ := by
  refine LinearMap.ker_eq_bot'.mpr fun x h => ?_
  have hf : ∀ β, x (β, false) = 0 := fun β => by simpa [wittShear] using congrFun h (β, false)
  funext ⟨β, b⟩
  cases b
  · exact hf β
  · simpa [wittShear, hf] using congrFun h (β, true)
end PrimeDepCond_16
open PrimeDepCond_16 in
/-- 分情况证明条件 PrimeDepCond_16。 -/ theorem depKey_2 : PrimeDepCond_16 := by
  intro p _ ι _ _ dep y
  have key : (fun α l => (Matrix.of (G.rkE dep y fun α : G.mat2 dep => Pi.single α (1 : WittVectorSubfieldCarrier p)) α l).coeff 0) =
      wittShear (dep := dep) (fun i => (y i).coeff 0) ∘ Pi.basisFun (ResGeo.PFC p) (G.mat2 dep) := by
    funext α l
    rcases α with ⟨β, _ | _⟩ <;>
      simp only [Matrix.of_apply, G.rkE, Pi.add_apply, Pi.smul_apply, smul_eq_mul, WittVector.add_coeff_zero, WittVector.mul_coeff_zero, singleMatrix_3] <;>
      rcases l with ⟨γ, _ | _⟩ <;> simp [wittShear, Pi.single_apply] <;> split_ifs <;> simp_all
  have h := (Pi.basisFun (ResGeo.PFC p) (G.mat2 dep)).linearIndependent.map'
    (wittShear (dep := dep) fun i => (y i).coeff 0) (linearMapKer_8 _)
  rw [← key] at h
  exact h
end Arithmetic.AllDegreesForm.CMProps.DepFactTheory_2
end
end

section -- P.M09936
open Filter
noncomputable section
namespace Arithmetic.AllDegreesForm.CMProps.DepFactTheory_2
open APF APF.PPM APF.ResGeo RMA
variable {p : ℕ} [Fact p.Prime] {Ω M : FMS.{0} (PFC p)}
/-- 逐步推得与u有关的存在性结论。 -/ private theorem existsIsHomogUnits {n D : ℕ} {c : ℝ} (L : ZMod (p ^ n) → MatMod Ω) (hL : ∀ z, (L z).degEv = (L 0).degEv)
    {Φ : Ω.toSMS.Hom M.toSMS} (h : FMS.SubAppH Φ)
    (castGtNe : ∀ ξ ε, SuccH (sgSub ((ofFnUnits L D ε)⁻¹ * (ofFnUnits L D ξ)⁻¹ * ofFnUnits L D (ξ + ε)) • (L 0).up) (L 0).up (c / (p : ℝ) ^ D))
    (pt : ∀ z : ℤ, SuccH (sgSub (ofFnUnits L D z) • (L 0).up) (L z).up (c / (p : ℝ) ^ D)) :
    ∃ u : PrStab (fun z => (L z).map h) D c, ∀ ξ, u.U ξ = ofFnUnits (fun z => (L z).map h) D ξ := by
  obtain ⟨co, optionEquivLeftCoeff, g, g', mvPNeEval, adjLeSm⟩ := exCommuteStab (fun z => (L z).map h) D fun z => congrArg (isHomA h) (hL z)
  refine ⟨⟨ofFnUnits _ D, one35 _ D, co, optionEquivLeftCoeff, g, g', mvPNeEval, adjLeSm, fun ξ ε => ?_, fun z => ?_⟩, fun _ => rfl⟩
  · have := (isHomIff h).2 (castGtNe ξ ε)
    have inv : ∀ η, Units.map (appIdSub Φ).toMonoidHom (ofFnUnits L D η)⁻¹ = (ofFnUnits (fun z => (L z).map h) D η)⁻¹ :=
      fun η => (map_inv _ _).trans (congrArg _ (unitsE L D h η))
    rwa [isHomEqSgSub, (Units.map _).map_mul, (Units.map _).map_mul, inv, inv, unitsE L D h] at this
  · have := (isHomIff h).2 (pt z)
    rwa [isHomEqSgSub, unitsE L D h] at this
/-- 利用单调性证明条件 PrimeSubfieldCond_29。 -/ theorem maxFilterUpwards : PrimeSubfieldCond_29 := by
  intro p _ m Ω M κ X Φ h hp
  obtain ⟨c₁, castGtNe⟩ := X.wittSF3 hp
  obtain ⟨c₂, pt⟩ := X.neZeroNeZero hp
  refine ⟨max c₁ c₂, ?_⟩
  filter_upwards [castGtNe, pt] with D castGtNe pt
  refine existsIsHomogUnits X.finsuppEqAdd (fun z => (X.stabEq2 z).trans (X.stabEq2 0).symm) h (fun ξ ε => ?_) fun z => ?_
  · exact (castGtNe (ξ, ε)).mono (by gcongr; exact le_max_left _ _)
  · exact (pt z).mono (by gcongr; exact le_max_right _ _)
end Arithmetic.AllDegreesForm.CMProps.DepFactTheory_2
end
end

section -- P.M74065
namespace Arithmetic.AllDegreesForm.CMProps.DepFactTheory_2
/-- 证明关于PrimeNeZeroCond_57的断言。 -/
theorem arithmeticAllDegreesForm_55 (h : ArithAllDegreesFormCond_84) (h₁ : PrimeSubfieldCond_29) (h₂ : PrimeNeZeroCond_77) (h₃ : PrimeDepCond_16)
    (h₄ : PrimeNeZeroCond_78) (h₅ : PrimeNeZeroCond_79) : Arithmetic.AllDegreesForm.PrimeNeZeroCond_57 := h h₁ h₂ h₃ h₄ h₅
end Arithmetic.AllDegreesForm.CMProps.DepFactTheory_2
end

section -- P.M79757
namespace Arithmetic.AllDegreesForm.CMProps.DepFactTheory_2
/-- 证明关于PrimeNeZeroCond_57的断言。 -/ theorem arithmeticAllDegreesForm_49 : Arithmetic.AllDegreesForm.PrimeNeZeroCond_57 :=
  arithmeticAllDegreesForm_55 depElimInr_2 maxFilterUpwards castNonnegConst depKey_2 depCone coneShift
end Arithmetic.AllDegreesForm.CMProps.DepFactTheory_2
end

section -- P.M12227
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperatorsTheory
open APF NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod APF.BinFm
/-- 规定对数所需满足的全称条件。 -/ def MatrixSubCond : Prop :=
  ∀ (A : SmMask) {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] (t : Matrix κ ι ℤ)
    (S : A.M.Sub ι) (q : ℕ), A.B.toGsGeo.StepGen S → q ≠ 0 → (∀ k i, (t k i).natAbs ≤ q) →
    A.dg.deg S - A.dg.deg (S ⊓ SMS.Sub.comap (matZ A.F t) (⊥ : A.M.Sub κ)) - A.dg.deg (S.map (matZ A.F t)) +
      A.B.rankLeMinpoly t S ≤ FMS.rank (S.map (matZ A.F t)) * Real.log q + 2 * lamBinEnt (Fintype.card ι + Fintype.card κ)
/-- 规定有限类型的基数所需满足的全称条件。 -/ def MatrixSubCond_5 : Prop :=
  ∀ (A : SmMask) {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] (t : Matrix κ ι ℤ)
    (Λ : A.M.Sub κ), A.B.toGsGeo.StepGen Λ → A.dg.deg (RedEmptyLeft.evalNeEqSm (matZ A.F t) Λ) ≤
      A.dg.deg (Λ.comap (matZ A.F t)) + lamBinEnt (Fintype.card ι + Fintype.card κ)
/-- 要求以 A.dg.deg (Λ.comap (matZ A.F t)) 为上界。 -/ def MatrixSubCond_3 : Prop :=
  ∀ (A : SmMask) {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] (t : Matrix κ ι ℤ)
    (Λ : A.M.Sub κ) (N : ℕ) (s : Finset Nat.Primes), A.B.toGsGeo.StepGen Λ → 1 ≤ N → maxAbs t ≤ N →
    A.dg.deg Λ - A.dg.deg (((⊤ : A.M.Sub ι).directSum Λ).map (matZ A.F (RedEmptyLeft.evalNeElim t))) +
      ∑ ℓ ∈ s, Real.log ℓ * (A.B.localReal ℓ (RedEmptyLeft.evalNeElim t) ((⊤ : A.M.Sub ι).directSum Λ)).toReal -
      (Fintype.card κ * Real.log N + 3 * lamBinEnt (Fintype.card ι + 2 * Fintype.card κ)) ≤ A.dg.deg (Λ.comap (matZ A.F t))
/-- 规定 A.dg.deg (RedEmptyLeft.lam E.z E.R) 的等价表达式。 -/ def DegLamCond : Prop :=
  ∀ (A : SmMask) {k : ℕ} (E : A.B.SuppDeg k), A.dg.deg (RedEmptyLeft.lam E.z E.R) = ∑ v, -A.D (E.z v)
/-- 要求以 A.dg.deg (E.sections e) 为上界。 -/ def PrimesLogCond_2 : Prop :=
  ∀ (A : SmMask) {k : ℕ} (E : A.B.SuppDeg k) (e : ℕ) (s : Finset Nat.Primes), 1 ≤ E.sumR → e ≤ 2 * E.sumR + 1 →
    ∑ v, -A.D (E.z v) + ∑ P ∈ s, Real.log P * (A.B.localReal P (RedEmptyLeft.evalNeElim (RedEmptyLeft.co E.exIsFac E.R e))
      ((⊤ : A.M.Sub (Fin e)).directSum (RedEmptyLeft.lam E.z E.R))).toReal - 90 * E.sumR ^ 2 * Real.log (2 * E.H * E.sumR) ≤ A.dg.deg (E.sections e)
/-- 要求 A.dg.deg S = 0。 -/ def SubDegCond_2 : Prop := ∀ (A : SmMask) (S : A.M.Sub (Fin 0)), A.dg.deg S = 0
/-- 限制 A.dg.deg (subAux_80 E s (e + 1)) 的上界。 -/ def DegLogCond : Prop :=
  ∀ (A : SmMask) {k : ℕ} (E : A.B.SuppDeg k) (s : A.psIdl), E.saMvP ((s : A.F), 1) → ∀ e : ℕ, A.dg.deg (subAux_80 E s (e + 1)) ≤ A.dg.deg (subAux_80 E s e) +
      A.idlEqP ((E.sections (e + 1)).map (monomialRow ((s : A.F), 1) (e + 1))) + (e + 1) * Real.log 2
/-- 规定对数所需满足的全称条件。 -/ def SubDegCond_3 : Prop :=
  ∀ (A : SmMask) (s : A.psIdl) (e : ℕ) (S : A.M.Sub (Fin e)), A.B.toGsGeo.StepGen S →
    A.dg.deg S - e * (e * (Real.log 2 + varLocalHeight s) + logFinrank_2 A.F + Real.log (1 + e)) ≤ A.dg.deg (S.map (mvPolyFractionRing (symMat (matrixAux_261 s) e)))
end Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperatorsTheory
end
end

section -- P.M55593
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperatorsTheory.VolumePositivity
open APF NumberField Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod
/-- 用下确界定义 addLeCard。 -/ def addLeCard (A : SmMask) {ι κ : Type} [Fintype ι] [Fintype κ] (S : A.M.Sub ι) (t : Matrix κ ι ℤ) : ℝ :=
  A.dg.deg S - A.dg.deg (S ⊓ SMS.Sub.comap (matZ A.F t) (⊥ : A.M.Sub κ)) - A.dg.deg (S.map (matZ A.F t)) + A.B.rankLeMinpoly t S
/-- 规定矩阵所需满足的全称条件。 -/ def PrimesMatrixCond_3 : Prop :=
  ∀ (A : SmMask) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : A.M.Sub ι),
    A.B.grpOver ℓ (⊤ : A.M.Sub ι) = (A.natNeEval2 ℓ).T.o.pow ι ∧ A.B.grpOver ℓ (⊥ : A.M.Sub ι) = ⊥ ∧
    A.B.grpOver ℓ (S ⊓ SMS.Sub.comap (matZ A.F t) (⊥ : A.M.Sub κ)) = A.B.grpOver ℓ S ⊓ SMS.Sub.comap t ⊥ ∧ (A.B.grpOver ℓ S).map t ≤ A.B.grpOver ℓ (S.map (matZ A.F t))
/-- 规定矩阵所需满足的全称条件。 -/ def PrimesMatrixCond_11 : Prop :=
  ∀ (A : SmMask) (ℓ : Nat.Primes) {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] (s : Matrix μ κ ℤ)
    (t : Matrix κ ι ℤ) (S : A.M.Sub ι), A.B.localReal ℓ (s * t) S + A.B.localReal ℓ t (S ⊓ SMS.Sub.comap (matZ A.F (s * t)) (⊥ : A.M.Sub μ)) =
      A.B.localReal ℓ s (S.map (matZ A.F t)) + A.B.localReal ℓ t S
/-- 规定 A.B.localReal ℓ (q • t) S 的等价表达式。 -/ def PrimesMatrixCond_5 : Prop :=
  ∀ (A : SmMask) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ] (q : ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι), q ≠ 0 → A.B.localReal ℓ (q • t) S =
      A.B.localReal ℓ t S + ENNReal.ofReal (padicValInt ℓ q * FMS.rank (S.map (matZ A.F t)))
/-- 要求 A.B.localReal ℓ t S = 0。 -/ def PrimesMatrixCond_8 : Prop :=
  ∀ (A : SmMask) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] (t : Matrix κ ι ℤ)
    (s : Matrix ι κ ℤ) (S : A.M.Sub ι), s * t = 1 → A.B.localReal ℓ t S = 0
/-- 规定 A.B.localReal ℓ t S 的等价表达式。 -/ def PrimesMatrixCond_7 : Prop :=
  ∀ (A : SmMask) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ] (t t' : Matrix κ ι ℤ) (S : A.M.Sub ι),
    S ≤ SMS.Sub.comap (matZ A.F t - matZ A.F t') (⊥ : A.M.Sub κ) → A.B.localReal ℓ t S = A.B.localReal ℓ t' S
/-- 要求 A.dg.deg (⊥ : A.M.Sub ι) = 0 等条件。 -/ def DegSubCond : Prop :=
  ∀ (A : SmMask) {ι : Type} [Fintype ι], A.dg.deg (⊥ : A.M.Sub ι) = 0 ∧ A.dg.deg (⊤ : A.M.Sub ι) = 0
/-- 规定矩阵所需满足的全称条件。 -/ def MatrixSubCond_7 : Prop :=
  ∀ (A : SmMask) {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ)
    (S : A.M.Sub ι), A.B.toGsGeo.StepGen S → addLeCard A S (s * t) + addLeCard A (S ⊓ SMS.Sub.comap (matZ A.F (s * t)) (⊥ : A.M.Sub μ)) t =
      addLeCard A S t + addLeCard A (S.map (matZ A.F t)) s
/-- 限制 addLeCard A S g 的上界。 -/ def MatrixSubCond_4 : Prop :=
  ∀ (A : SmMask) {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] (g : Matrix κ ι ℤ) (s : Matrix ι κ ℤ) (c : ℤ)
    (q : ℕ) (S : A.M.Sub ι), A.B.toGsGeo.StepGen S → c ≠ 0 → s * g = c • 1 → (∀ k i, (g k i).natAbs ≤ q) → addLeCard A S g ≤ FMS.rank S * Real.log q + logCost g
/-- 限制 addLeCard A X (projLeftMat ι κ) 的上界。 -/ def SubMatrixCond_2 : Prop :=
  ∀ (A : SmMask) {ι κ : Type} [Fintype ι] [Fintype κ] (X : A.M.Sub (ι ⊕ κ)), A.B.toGsGeo.StepGen X → addLeCard A X (projLeftMat ι κ) ≤ Fintype.card (ι ⊕ κ) * Real.log 2
/-- 规定 addLeCard A K (q • inclRightMat κ ι) 的等价表达式。 -/ def SubMatrixCond : Prop :=
  ∀ (A : SmMask) {ι κ : Type} [Fintype ι] [Fintype κ] (K : A.M.Sub ι) (q : ℤ), A.B.toGsGeo.StepGen K → q ≠ 0 →
    addLeCard A K (q • inclRightMat κ ι) = FMS.rank K * Real.log |(q : ℝ)|
/-- 要求 addLeCard A S t = addLeCard A S t'。 -/ def MatrixSubCond_6 : Prop :=
  ∀ (A : SmMask) {ι κ : Type} [Fintype ι] [Fintype κ] (t t' : Matrix κ ι ℤ) (S : A.M.Sub ι),
    S ≤ SMS.Sub.comap (matZ A.F t - matZ A.F t') (⊥ : A.M.Sub κ) → addLeCard A S t = addLeCard A S t'
end Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperatorsTheory.VolumePositivity
end
end

section -- P.M18539
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperatorsTheory
open APF APF.Ultralimits NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod APF.BinFm
/-- 用存在条件刻画与模整数环有关的性质。 -/ def DataResCond_3 : Prop :=
  ∀ (A : SmMask) {k R H : ℕ} {N : Fin k → ℤ} {z : Fin k → A.M.F} (C : A.MvPBall k R H N z) (π : A.PrA),
    2 * H < (π.1 : ℕ) → (∃ E' : BinFm.Data (A.A₀.res π.1).M k, C.E.ResH π E') ∧ Function.Injective (fun v => (N v : ZMod π.1))
/-- 规定秩所需满足的全称条件。 -/ def PrimesDataCond : Prop :=
  ∀ (A : SmMask) {k : ℕ} (E : A.B.SuppDeg k) (P : Nat.Primes) (s : Finset (A.psIdl →+* WittVectorSubfieldCarrier P))
    (E' : (A.psIdl →+* WittVectorSubfieldCarrier P) → BinFm.Data (A.A₀.res P).M k) (e : ℕ), (∀ τ ∈ s, E.ResH ⟨P, τ⟩ (E' τ)) →
    (∀ τ ∈ s, FMS.rank (E.sections e) ≤ FMS.rank ((E' τ).sections e)) ∧ ∑ τ ∈ s, (FMS.rank ((E' τ).sections e) - FMS.rank (E.sections e)) ≤
      A.dim * (A.B.localReal P (RedEmptyLeft.evalNeElim (RedEmptyLeft.co E.exIsFac E.R e))
        ((⊤ : A.M.Sub (Fin e)).directSum (RedEmptyLeft.lam E.z E.R))).toReal
/-- 规定秩所需满足的全称条件。 -/ def DataResCond : Prop :=
  ∀ (A : SmMask) {k : ℕ} (E : A.B.SuppDeg k) (π : A.PrA) (E' : BinFm.Data (A.A₀.res π.1).M k) (s : A.psIdl), E.ResH π E' → E'.saMvP (Pair.rkBd π s, 1) →
    dist (A.reduceFil π (E.rHBd ((s : A.F), 1))) (E'.rHBd (Pair.rkBd π s, 1)) ^ 2 ≤
      4 * E.sumR * ∑ j ∈ Finset.range (2 * E.sumR), (FMS.rank ((E'.sections (j + 1))) - FMS.rank (E.sections (j + 1)))
/-- 要求左端表达式等于 E'.rHBd (Pair.rkBd π s, 1)。 -/ def DataResCond_2 : Prop :=
  ∀ (A : SmMask) {k R H : ℕ} {N : Fin k → ℤ} {z : Fin k → A.M.F} (C : A.MvPBall k R H N z) (π : A.PrA)
    (E' : BinFm.Data (A.A₀.res π.1).M k) (s : A.psIdl), C.E.ResH π E' → Function.Injective (fun v => (N v : ZMod π.1)) → E'.saMvP (Pair.rkBd π s, 1) →
    evalE7 π.1 (fun v => oneCl (N v : ZMod π.1)) (fun v => A.reduceFil π (z v)) (onePointSubfield_2 (π.2 s)) = E'.rHBd (Pair.rkBd π s, 1)
end Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperatorsTheory
end
end

section -- P.M53513
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms
open APF APF.Ultralimits NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod APF.BinFm
namespace PrimesBelowCond
variable {A : SmMask} {k : ℕ}
open Classical in
/-- 根据条件分段定义 intCoeff。 -/ def intCoeff (E : A.B.SuppDeg k) (π : A.PrA) : ℝ :=
  if h : ∃ E' : BinFm.Data (A.A₀.res π.1).M k, E.ResH π E' then
    ∑ j ∈ Finset.range (2 * E.sumR), (FMS.rank (h.choose.sections (j + 1)) - FMS.rank (E.sections (j + 1)))
  else 0
/-- 用和定义 nNeVal。 -/ def nNeVal (E : A.B.SuppDeg k) (P : Nat.Primes) (j : ℕ) : ℝ :=
  (A.B.localReal P (RedEmptyLeft.evalNeElim (RedEmptyLeft.co E.exIsFac E.R (j + 1)))
    ((⊤ : A.M.Sub (Fin (j + 1))).directSum (RedEmptyLeft.lam E.z E.R))).toReal
/-- 用和式定义 imageSubsetLhs。 -/ def imageSubsetLhs (E : A.B.SuppDeg k) (P : Nat.Primes) : ℝ := ∑ j ∈ Finset.range (2 * E.sumR), nNeVal E P j
/-- 证明 A.B.toGsGeo.StepGen (E.sections e)。 -/ theorem finAux_5 (E : A.B.SuppDeg k) (e : ℕ) : A.B.toGsGeo.StepGen (E.sections e) :=
  (E.submSys2 (fun v => (E.fin v).2) e e).2
/-- 求出 intCoeff E π 的等价表达式。 -/ theorem rangeEq_46 (E : A.B.SuppDeg k) {π : A.PrA} (h : ∃ E' : BinFm.Data (A.A₀.res π.1).M k, E.ResH π E') :
    intCoeff E π = ∑ j ∈ Finset.range (2 * E.sumR), (FMS.rank (h.choose.sections (j + 1)) - FMS.rank (E.sections (j + 1))) := by
  rw [intCoeff, dif_pos h]
/-- 分情况证明 intCoeff E π 非负。 -/ theorem valNonneg65 (length : SubBigOperatorsTheory.PrimesDataCond) (E : A.B.SuppDeg k) (π : A.PrA) : 0 ≤ intCoeff E π := by
  by_cases h : ∃ E' : BinFm.Data (A.A₀.res π.1).M k, E.ResH π E'
  · rw [rangeEq_46 E h]
    refine Finset.sum_nonneg fun j _ => sub_nonneg.2 ?_
    exact (length A E π.1 {π.2} (fun _ => h.choose) (j + 1) (by simpa using h.choose_spec)).1 π.2
      (Finset.mem_singleton_self _)
  · rw [intCoeff, dif_neg h]
/-- 证明 imageSubsetLhs E P 非负。 -/ theorem valueNonneg_130 (E : A.B.SuppDeg k) (P : Nat.Primes) : 0 ≤ imageSubsetLhs E P :=
  Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
/-- 给出 ∑ τ ∈ s, intCoeff E ⟨P, τ⟩ 的上界。 -/ theorem sumLeDim (length : SubBigOperatorsTheory.PrimesDataCond) (E : A.B.SuppDeg k) (P : Nat.Primes)
    (s : Finset (A.psIdl →+* WittVectorSubfieldCarrier P)) : ∑ τ ∈ s, intCoeff E ⟨P, τ⟩ ≤ A.dim * imageSubsetLhs E P := by
  classical
  set t := s.filter fun τ => ∃ E' : BinFm.Data (A.A₀.res P).M k, E.ResH ⟨P, τ⟩ E'
  have split : ∑ τ ∈ s, intCoeff E ⟨P, τ⟩ = ∑ τ ∈ t, intCoeff E ⟨P, τ⟩ := by
    refine (Finset.sum_filter_of_ne fun τ _ hNeA => ?_).symm
    by_contra h
    exact hNeA (by rw [intCoeff, dif_neg h])
  rw [split]
  rcases t.eq_empty_or_nonempty with ht | ⟨τ₀, isSymm32⟩
  · rw [ht, Finset.sum_empty]
    exact mul_nonneg (le_trans zero_le_one A.one_le_dim) (valueNonneg_130 E P)
  have h₀ := (Finset.mem_filter.1 isSymm32).2
  let E' : (A.psIdl →+* WittVectorSubfieldCarrier P) → BinFm.Data (A.A₀.res P).M k := fun τ =>
    if h : ∃ E' : BinFm.Data (A.A₀.res P).M k, E.ResH ⟨P, τ⟩ E' then h.choose else h₀.choose
  have red : ∀ τ ∈ t, E.ResH ⟨P, τ⟩ (E' τ) := fun τ hτ => by
    have h := (Finset.mem_filter.1 hτ).2
    simp only [E', dif_pos h]
    exact h.choose_spec
  have powNeZero : ∀ τ ∈ t, intCoeff E ⟨P, τ⟩ = ∑ j ∈ Finset.range (2 * E.sumR), (FMS.rank ((E' τ).sections (j + 1)) - FMS.rank (E.sections (j + 1))) := fun τ hτ => by
    have h := (Finset.mem_filter.1 hτ).2
    rw [rangeEq_46 E h]
    simp only [E', dif_pos h]
  rw [Finset.sum_congr rfl powNeZero, Finset.sum_comm, imageSubsetLhs, Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => (length A E P t E' (j + 1) red).2
/-- 逐步推得对数的比较关系。 -/ theorem logBound_128 (gam : SubBigOperatorsTheory.PrimesLogCond_2) (E : A.B.SuppDeg k) (t : Finset Nat.Primes) :
    ∑ P ∈ t, imageSubsetLhs E P * Real.log (P : ℕ) ≤ 2 * E.sumR * (∑ v, A.D (E.z v) + 90 * E.sumR ^ 2 * Real.log (2 * E.H * E.sumR)) := by
  rcases Nat.eq_zero_or_pos E.sumR with h0 | hpos
  · simp [imageSubsetLhs, h0]
  have powNeZero : ∀ j ∈ Finset.range (2 * E.sumR), ∑ P ∈ t, Real.log (P : ℕ) * nNeVal E P j ≤
      ∑ v, A.D (E.z v) + 90 * E.sumR ^ 2 * Real.log (2 * E.H * E.sumR) := fun j hj => by
    have hj' : j + 1 ≤ 2 * E.sumR + 1 := by have := Finset.mem_range.1 hj; omega
    have low := gam A E (j + 1) t hpos hj'
    have top := A.dg.nonpos _ (finAux_5 E (j + 1))
    simp only [Finset.sum_neg_distrib] at low
    unfold nNeVal
    linarith
  calc ∑ P ∈ t, imageSubsetLhs E P * Real.log (P : ℕ)
      = ∑ j ∈ Finset.range (2 * E.sumR), ∑ P ∈ t, Real.log (P : ℕ) * nNeVal E P j := by
        simp only [imageSubsetLhs, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _
    _ ≤ ∑ _j ∈ Finset.range (2 * E.sumR), (∑ v, A.D (E.z v) + 90 * E.sumR ^ 2 * Real.log (2 * E.H * E.sumR)) := Finset.sum_le_sum powNeZero
    _ = 2 * E.sumR * (∑ v, A.D (E.z v) + 90 * E.sumR ^ 2 * Real.log (2 * E.H * E.sumR)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        ring
/-- 化简后得到 C.E.sumR = k * R。 -/ theorem rangeInclusionCast {R H : ℕ} {N : Fin k → ℤ} {z : Fin k → A.M.F} (C : A.MvPBall k R H N z) : C.E.sumR = k * R := by
  simp [Data.sumR, C.range]
/-- 改写后证明 E'.saMvP (Pair.rkBd π s, 1)。 -/ theorem pairFinrankBound {R H : ℕ} {N : Fin k → ℤ} {z : Fin k → A.M.F} (C : A.MvPBall k R H N z) (π : A.PrA)
    (E' : BinFm.Data (A.A₀.res π.1).M k) (hE : C.E.ResH π E') (s : A.psIdl)
    (unit : ∀ v, IsUnit (π.2 s - (N v : WittVectorSubfieldCarrier π.1))) : E'.saMvP (Pair.rkBd π s, 1) := by
  refine ⟨fun h => one_ne_zero (congrArg Prod.snd h), fun v => ?_⟩
  have hu := ((unit v).map (WittVector.constantCoeff (p := π.1))).ne_zero
  rw [map_sub, map_intCast] at hu
  simpa [Data.degNeEval, hE.1 v, C.exIsFac v, PrimesMass.exMvIdeal, Pair.rkBd, sub_eq_add_neg] using hu
end PrimesBelowCond
open PrimesBelowCond in
/-- 逐步推得条件 PrimesBelowCond。 -/
theorem valueNonnegUnit (data : SubBigOperatorsTheory.DataResCond_3) (length : SubBigOperatorsTheory.PrimesDataCond) (fiber : SubBigOperatorsTheory.DataResCond)
    (powLeDist : SubBigOperatorsTheory.DataResCond_2) (gam : SubBigOperatorsTheory.PrimesLogCond_2) : PrimesBelowCond := by
  intro A k R H N z C
  have rr : (C.E.sumR : ℝ) = k * R := by exact_mod_cast rangeInclusionCast C
  refine ⟨intCoeff C.E, imageSubsetLhs C.E, ⟨valNonneg65 length C.E, sumLeDim length C.E⟩, ⟨valueNonneg_130 C.E, fun t => ?_⟩, fun P s hP unit => ?_⟩
  · refine (logBound_128 gam C.E t).trans ?_
    have hz : ∀ v, C.E.z v = z v := C.lab
    simp only [hz, C.diteEqLeftConstEq, rr, logAux_6]
    have kronMapEqTr : (0 : ℝ) ≤ k * R := by positivity
    have L : 0 ≤ Real.log (2 * H * (k * R)) := by exact_mod_cast Real.log_natCast_nonneg (2 * H * (k * R))
    have : 90 * (k * R : ℝ) ^ 2 * Real.log (2 * H * (k * R)) ≤ 2000 * (k * R : ℝ) ^ 2 * Real.log (2 * H * (k * R)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)) L
    have := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 2 * (k * R))
    nlinarith
  · obtain ⟨hex, inj⟩ := data A C P hP
    have off := pairFinrankBound C P hex.choose hex.choose_spec s unit
    rw [powLeDist A C P hex.choose s hex.choose_spec inj off, rangeEq_46 C.E hex, ← rr]
    exact fiber A C.E P hex.choose s hex.choose_spec off
end Arithmetic.AllDegreesForm.ColumnAxioms
end
end

section -- P.M65862
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperatorsTheory
open APF APF.Ultralimits NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod APF.BinFm
namespace PrimesDataCond
section Over
variable {A₀ : AGG} {F : Type} [Field F] [NumberField F] (B : NumFieldPrimesPlaceDegData A₀ F) {ι κ : Type} [Fintype ι] [Fintype κ]
omit [NumberField F] [Fintype ι] [Fintype κ] in
/-- 求出 (matZ (𝓞 F) t).map π.rkBd 的等价表达式。 -/ theorem finrankBoundEq_10 (π : Pair F) (t : Matrix κ ι ℤ) : (matZ (𝓞 F) t).map π.rkBd = matZ (AlgClosZMod π.1) t := by
  ext i j
  simp [matZ]
omit [NumberField F] [Fintype ι] [Fintype κ] in
/-- 求出 mvPolyFractionRing (matZ (𝓞 F) t) 的等价表达式。 -/ theorem matrixEq_108 (t : Matrix κ ι ℤ) : mvPolyFractionRing (matZ (𝓞 F) t) = matZ F t := by
  ext i j
  simp [matZ, mvPolyFractionRing]
/-- 给出 (B.red π S).map (matZ _ t) 的上界。 -/ theorem redBd2 (π : Pair F) (t : Matrix κ ι ℤ) (S : B.M.Sub ι) :
    (B.red π S).map (matZ _ t) ≤ B.red π (S.map (matZ F t)) := by
  simpa only [finrankBoundEq_10, matrixEq_108] using B.pairMatrix π (matZ (𝓞 F) t) S
/-- 改写后证明 B.red π (⊤ : B.M.Sub ι) = ⊤。 -/ theorem redEqTop (π : Pair F) : B.red π (⊤ : B.M.Sub ι) = ⊤ :=
  FMS.aEqB4 le_top (by rw [B.finrankBoundPolynomialIdentity, FMS.rankmass, FMS.rankmass, B.mass, (A₀.res π.1).mass])
omit [Fintype ι] [Fintype κ] in
/-- 证明 matZ R (mat76 ℤ f) = mat76 R f。 -/ private theorem castTransposeEq (R : Type) [CommRing R] (f : κ → ι) : matZ R (mat76 ℤ f) = mat76 R f :=
  matE112 (Int.castRingHom R) f
omit [Fintype ι] [Fintype κ] in
/-- 求出 matZ R (mat76 ℤ f).transpose 的等价表达式。 -/ private theorem transpose2 (R : Type) [CommRing R] (f : κ → ι) :
    matZ R (mat76 ℤ f).transpose = (mat76 R f).transpose := by
  rw [← castTransposeEq R]
  rfl
/-- 证明BinFm.piSp的等式。 -/ private theorem equiv4 {K : Type} [Field K] {M : FMS.{0} K} (U : ι → M.Sub Unit) :
    BinFm.piSp U = Finset.univ.inf fun j => (U j).comap (mat76 K fun _ => j) := (Finset.inf_univ_eq_iInf _).symm
open SMS.Sub in
/-- 由双向不等式得到B.red的等式。 -/ theorem redEqMonomial (π : Pair F) (U : ι → B.M.Sub Unit) :
    B.red π (BinFm.piSp U) = BinFm.piSp fun j => B.red π (U j) := by
  classical
  rw [equiv4, equiv4]
  refine le_antisymm (Finset.le_inf fun j hj => ?_) (univLeB _ _ (matEqOne16 _ ι) fun j => ?_)
  · rw [← castTransposeEq]
    exact comapSmIff3.1 ((redBd2 B π (mat76 ℤ fun _ : Unit => j) _).trans
      ((B.red π).monotone (comapSmIff3.2 (castTransposeEq F _ ▸ Finset.inf_le hj))))
  · rw [← transpose2]
    exact (redBd2 B π (mat76 ℤ fun _ : Unit => j).transpose _).trans
      ((B.red π).monotone (transpose2 F _ ▸ matLeUniv U j))
/-- 求出 B.red π (RedEmptyLeft.lam z R) 的等价表达式。 -/ theorem redEqLam {k : ℕ} (π : Pair F) (z : Fin k → B.M.F) (R : Fin k → ℕ) :
    B.red π (RedEmptyLeft.lam z R) = RedEmptyLeft.lam (fun v => B.reduceFil π (z v)) R := by
  rw [RedEmptyLeft.lam, RedEmptyLeft.lam, redEqMonomial]
  rfl
end Over
variable (A : SmMask) {k : ℕ} (E : A.B.SuppDeg k)
/-- 改写后证明关于A.B.StepGen的断言。 -/ theorem subDirectSumSubmods_3 (e : ℕ) : A.B.StepGen ((⊤ : A.M.Sub (Fin e)).directSum (RedEmptyLeft.lam E.z E.R)) :=
  SMS.GeneratedBy.dirSubmodules (SMS.GeneratedBy.top _) (by
    rw [RedEmptyLeft.lam, equiv4]
    exact SMS.GeneratedBy.infGtPow _ fun i _ => ((E.fin i.1).2 _).comap _)
/-- 逐点验证秩的等式。 -/ theorem subEqRes (π : A.PrA) (E' : BinFm.Data (A.A₀.res π.1).M k) (h : E.ResH π E') (e : ℕ) :
    FMS.rank (E'.sections e) - FMS.rank (E.sections e) = ((A.A₀.res π.1).M.rel
        (A.B.red π (((⊤ : A.M.Sub (Fin e)).directSum (RedEmptyLeft.lam E.z E.R)).map
          (matZ A.F (RedEmptyLeft.evalNeElim (RedEmptyLeft.co E.exIsFac E.R e)))))
        ((A.B.red π ((⊤ : A.M.Sub (Fin e)).directSum (RedEmptyLeft.lam E.z E.R))).map
          (matZ _ (RedEmptyLeft.evalNeElim (RedEmptyLeft.co E.exIsFac E.R e))))).toReal := by
  have hΓ := RedEmptyLeft.lam7 E.toData E.cast E.one e
  have hLe_67 : E'.sections e = (A.B.red π (RedEmptyLeft.lam E.z E.R)).comap (matZ _ (RedEmptyLeft.co E.exIsFac E.R e)) := by
    rw [RedEmptyLeft.lam7 E' h.1 E.one, redEqLam, h.2.2, funext h.2.1]
  have g₁ := RedEmptyLeft.selLeRfl (matZ A.F (RedEmptyLeft.co E.exIsFac E.R e)) (RedEmptyLeft.lam E.z E.R)
  have g₂ := RedEmptyLeft.selLeRfl (matZ (AlgClosZMod π.1) (RedEmptyLeft.co E.exIsFac E.R e))
    (A.B.red π (RedEmptyLeft.lam E.z E.R))
  unfold RedEmptyLeft.evalNeEqSm at g₁ g₂
  rw [← RedEmptyLeft.oneApplyEq] at g₁ g₂
  have below := FMS.rankMapKer (matZ A.F (RedEmptyLeft.evalNeElim (RedEmptyLeft.co E.exIsFac E.R e)))
    ((⊤ : A.M.Sub (Fin e)).directSum (RedEmptyLeft.lam E.z E.R))
  have above := FMS.rankMapKer (matZ (AlgClosZMod π.1) (RedEmptyLeft.evalNeElim (RedEmptyLeft.co E.exIsFac E.R e)))
    (A.B.red π ((⊤ : A.M.Sub (Fin e)).directSum (RedEmptyLeft.lam E.z E.R)))
  have sum : A.B.red π ((⊤ : A.M.Sub (Fin e)).directSum (RedEmptyLeft.lam E.z E.R)) =
      (⊤ : (A.A₀.res π.1).M.Sub (Fin e)).directSum (A.B.red π (RedEmptyLeft.lam E.z E.R)) := by
    rw [A.B.poly3, redEqTop]
  rw [FMS.relEqSub (redBd2 A.B π _ _), A.B.finrankBoundPolynomialIdentity, hΓ, hLe_67, ← g₁, ← g₂]
  rw [A.B.finrankBoundPolynomialIdentity] at above
  rw [sum] at above
  rw [sum]
  linarith
end PrimesDataCond
open PrimesDataCond in
/-- 改写后证明条件 PrimesDataCond。 -/ theorem subNonnegTransGe : PrimesDataCond := by
  intro A k E P s E' e h
  have powNeZero := fun τ (hτ : τ ∈ s) => subEqRes A E ⟨P, τ⟩ (E' τ) (h τ hτ) e
  refine ⟨fun τ hτ => sub_nonneg.1 ((powNeZero τ hτ).trans_ge ENNReal.toReal_nonneg), ?_⟩
  have bound := A.B.polyIdBd P s (RedEmptyLeft.evalNeElim (RedEmptyLeft.co E.exIsFac E.R e))
    ((⊤ : A.M.Sub (Fin e)).directSum (RedEmptyLeft.lam E.z E.R))
  rw [← NumFieldPrimesPlaceDegData.localReal] at bound
  have fin : A.B.localReal P (RedEmptyLeft.evalNeElim (RedEmptyLeft.co E.exIsFac E.R e))
      ((⊤ : A.M.Sub (Fin e)).directSum (RedEmptyLeft.lam E.z E.R)) ≠ ∞ := by
    have sum := A.dg.summable (RedEmptyLeft.evalNeElim (RedEmptyLeft.co E.exIsFac E.R e)) _ (subDirectSumSubmods_3 A E e)
    have hP : ENNReal.ofReal (Real.log P) ≠ 0 := (ENNReal.ofReal_pos.2 (Real.log_pos (by exact_mod_cast P.2.one_lt))).ne'
    intro htop
    exact ENNReal.ne_top_of_tsum_ne_top sum P (by rw [htop, ENNReal.mul_top hP])
  have real := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) fin) bound
  rw [ENNReal.toReal_sum fun _ _ => FMS.relNe _ _, ENNReal.toReal_mul, ENNReal.toReal_natCast] at real
  rw [Finset.sum_congr rfl powNeZero, SmMask.dim]
  exact real
end Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperatorsTheory
end
end

section -- P.M51452
open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperatorsTheory
open APF NumberField Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod APF.BinFm Polynomial
namespace DegLogCond
variable {K : Type} [Field K]
/-- 给出 toFunTail 的逐点定义。 -/ def toFunTail (e : ℕ) : Fin (e + 1) ≃ Unit ⊕ Fin e where
  toFun i := Fin.cases (Sum.inl ()) Sum.inr i
  invFun := Sum.elim (fun _ => 0) Fin.succ
  left_inv i := by cases i using Fin.cases <;> simp
  right_inv x := by rcases x with _ | j <;> simp
/-- 利用外延性证明积的等式。 -/ theorem matrixEqOne_82 (e : ℕ) : reindexMat K (toFunTail e).symm * reindexMat K (toFunTail e) = 1 := by
  ext i j
  simp [Matrix.mul_apply, reindexMat, Matrix.one_apply, eq_comm]
/-- 利用外延性证明积的等式。 -/ theorem matrixEqOne_41 (e : ℕ) : reindexMat K (toFunTail e) * reindexMat K (toFunTail e).symm = 1 := by
  ext i j
  simp [Matrix.mul_apply, reindexMat, Matrix.one_apply, eq_comm]
/-- 利用外延性证明左端表达式等于 monomialRow ((0 : K), 1) (e + 1)。 -/ theorem matrixEqSupportMonom_3 (e : ℕ) :
    matZ K (projLeftMat Unit (Fin e)) * reindexMat K (toFunTail e) = monomialRow ((0 : K), 1) (e + 1) := by
  ext u i
  cases i using Fin.cases <;> simp [Matrix.mul_apply, projLeftMat, reindexMat, toFunTail, monomialRow, matZ]
/-- 分情况证明左端表达式等于 linMat (1 : K) 0 e。 -/ theorem matrixEqSupportMonom (e : ℕ) :
    reindexMat K (toFunTail e).symm * matZ K (inclRightMat Unit (Fin e)) = linMat (1 : K) 0 e := by
  ext i j
  simp [Matrix.mul_apply, inclRightMat, reindexMat, toFunTail, linMat, matZ, Fin.ext_iff, eq_comm]
  split_ifs <;> simp_all
/-- 求出 symMat (matrixAux_261 a) n i j 的等价表达式。 -/ theorem matrixEqCoeff_4 (a : K) (n : ℕ) (i j : Fin n) :
    symMat (matrixAux_261 a) n i j = ((X + C a) ^ (j : ℕ)).coeff i := by
  simp [symMat, rowPoly, matrixAux_261]
/-- 利用外延性证明积的等式。 -/ theorem matrixEqOne_56 (a : K) (n : ℕ) :
    symMat (matrixAux_261 a) n * symMat (matrixAux_261 (-a)) n = 1 := by
  rw [← matE16, ← matEqOne3 n]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matrixAux_261]
/-- 化简后得到积的等式。 -/ theorem matrixEqOne_77 (a : K) (n : ℕ) :
    symMat (matrixAux_261 (-a)) n * symMat (matrixAux_261 a) n = 1 := by
  simpa using matrixEqOne_56 (-a) n
/-- 利用外延性证明左端表达式等于 linMat 1 a e * symMat (matrixAux_261 a) e。 -/ theorem add104 (a : K) (e : ℕ) :
    symMat (matrixAux_261 a) (e + 1) * linMat (1 : K) 0 e = linMat 1 a e * symMat (matrixAux_261 a) e := by
  ext i j
  have hdegAux : ((X + C a) ^ (j : ℕ)).natDegree < e := by
    rw [natDegree_pow, natDegree_X_add_C]
    simp
  have lhs : (symMat (matrixAux_261 a) (e + 1) * linMat (1 : K) 0 e) i j = ((X + C a) ^ ((j : ℕ) + 1)).coeff i := by
    rw [Matrix.mul_apply, Finset.sum_eq_single j.succ]
    · simp [matrixEqCoeff_4, linMat]
    · intro k _ hk
      have : (k : ℕ) ≠ j + 1 := fun h => hk (Fin.ext (by simpa using h))
      simp [linMat, this]
    · simp
  rw [lhs, pow_succ', Matrix.mul_apply]
  conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow' ((X + C a) ^ (j : ℕ)) hdegAux, Finset.mul_sum, finsetSum_coeff]
  rw [Finset.sum_range]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [matrixEqCoeff_4, mat30, polyMat, mul_left_comm, coeff_C_mul, mul_comm]
  simp
end DegLogCond
open DegLogCond
/-- 利用外延性证明条件 DegLogCond。 -/ theorem matrixFinCases : DegLogCond := by
  intro A k E s hs e
  have hσ : ∀ n, mvPolyFractionRing (symMat (matrixAux_261 s) n) = symMat (matrixAux_261 (s : A.F)) n := by
    intro n
    rw [mvPolyFractionRing, mat35]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [matrixAux_261]
  have hSubmodSystemEq_6 : ∀ n, A.B.toGsGeo.StepGen (E.sections n) := fun n => (E.submSys2 (fun v => (E.fin v).2) n n).2
  have hAddEqSubmodSystem : A.B.toGsGeo.StepGen (subAux_80 E s (e + 1)) := SMS.GeneratedBy.map _ (hSubmodSystemEq_6 _)
  have hMatrixEq_99 : A.B.toGsGeo.StepGen ((subAux_80 E s (e + 1)).map (reindexMat A.F (toFunTail e))) := SMS.GeneratedBy.map _ hAddEqSubmodSystem
  have hCutEqMin := A.dg.cut _ hMatrixEq_99
  have hreImpl := A.dg.reindex (toFunTail e) _ hAddEqSubmodSystem
  have hUnfoldE : 0 ≤ A.B.rankLeMinpoly (projLeftMat Unit (Fin e)) ((subAux_80 E s (e + 1)).map (reindexMat A.F (toFunTail e))) :=
    tsum_nonneg fun _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
  have himageA : ((subAux_80 E s (e + 1)).map (reindexMat A.F (toFunTail e))).map (matZ A.F (projLeftMat Unit (Fin e))) =
      (E.sections (e + 1)).map (monomialRow ((s : A.F), 1) (e + 1)) := by
    rw [subAux_80, hσ, SMS.Sub.hIdL, SMS.Sub.hIdL, matrixEqSupportMonom_3, mat38]
    simp [matrixAux_261]
  have hoff : E.saMvP (-(s : A.F), -1) := by
    refine ⟨fun h => by simpa using congrArg Prod.snd h, fun v => ?_⟩
    have h := hs.2 v
    simp only [BinFm.Data.degNeEval] at h ⊢
    intro h'
    exact h (by linear_combination -h')
  have hflatA : ((subAux_80 E s (e + 1)).map (reindexMat A.F (toFunTail e))).comap (matZ A.F (inclRightMat Unit (Fin e))) = subAux_80 E s e := by
    rw [SMS.Sub.comapSmE (matrixEqOne_41 e) (matrixEqOne_82 e), SMS.Sub.comapEqV, matrixEqSupportMonom, subAux_80, subAux_80, hσ, hσ,
      SMS.Sub.comapSmE (matrixEqOne_56 _ _) (matrixEqOne_77 _ _), SMS.Sub.comapSmE (matrixEqOne_56 _ _) (matrixEqOne_77 _ _),
      SMS.Sub.comapEqV, add104, ← SMS.Sub.comapEqV, BinFm.Data.comapSmId5 _ hoff]
  have hcard : ((Fintype.card (Unit ⊕ Fin e) : ℕ) : ℝ) = e + 1 := by simp [add_comm]
  rw [hreImpl, himageA, hflatA, hcard] at hCutEqMin
  unfold SmMask.idlEqP
  linarith
end Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperatorsTheory
end
end

section -- P.M74541
open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperatorsTheory
open APF APF.Ultralimits NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod APF.BinFm
namespace DataResCond
variable {A : SmMask}
/-- 给出 A.B.red π (S.comap (mvPolyFractionRing t)) 的上界。 -/ theorem redBd (π : A.PrA) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι A.psIdl) (S : A.M.Sub κ) :
    A.B.red π (S.comap (mvPolyFractionRing t)) ≤ (A.B.red π S).comap (t.map π.rkBd) := by
  rw [← SMS.Sub.comapSmIff3]
  exact (A.B.pairMatrix π t _).trans ((A.B.red π).monotone (SMS.Sub.comapLeB _ _))
/-- 给出 A.B.red π (RedEmptyLeft.lam z R) 的上界。 -/ theorem redLeLam (π : A.PrA) {k : ℕ} (z : Fin k → A.M.F) (R : Fin k → ℕ) :
    A.B.red π (RedEmptyLeft.lam z R) ≤ RedEmptyLeft.lam (fun v => A.reduceFil π (z v)) R := by
  refine le_iInf fun j => ((A.B.red π).monotone (iInf_le _ j)).trans ?_
  have h := redBd π (fun (_ : Unit) i => if i = j then (1 : A.psIdl) else 0) ((z j.1).step (R j.1 - j.2))
  have e₁ : mvPolyFractionRing (fun (_ : Unit) i => if i = j then (1 : A.psIdl) else 0) = fun _ i => if i = j then 1 else 0 := by
    ext _ i
    by_cases hi : i = j <;> simp [mvPolyFractionRing, Matrix.map, hi]
  have e₂ : Matrix.map (fun (_ : Unit) i => if i = j then (1 : A.psIdl) else 0) π.rkBd = fun _ i => if i = j then 1 else 0 := by
    ext _ i
    by_cases hi : i = j <;> simp [Matrix.map, hi]
  rw [e₁, e₂] at h
  convert h using 2 <;> congr 1 <;> funext _ i <;> congr
/-- 逐点验证 A.B.red π (E.sections e) ≤ E'.sections e。 -/ theorem resBd {k : ℕ} (E : A.B.SuppDeg k) {π : A.PrA} {E' : BinFm.Data (A.rkBd π).M k} (h : E.ResH π E') (e : ℕ) :
    A.B.red π (E.sections e) ≤ E'.sections e := by
  rw [RedEmptyLeft.lam7 E.toData E.cast E.one, RedEmptyLeft.lam7 E' h.1 E.one, h.2.2, funext h.2.1]
  have h₁ := redBd π (matZ A.psIdl (RedEmptyLeft.co E.exIsFac E.R e)) (RedEmptyLeft.lam E.z E.R)
  have e₁ : mvPolyFractionRing (matZ A.psIdl (RedEmptyLeft.co E.exIsFac E.R e)) = matZ A.F (RedEmptyLeft.co E.exIsFac E.R e) := by
    ext i j
    simp [mvPolyFractionRing, matZ]
  have e₂ : (matZ A.psIdl (RedEmptyLeft.co E.exIsFac E.R e)).map π.rkBd = matZ _ (RedEmptyLeft.co E.exIsFac E.R e) := by
    ext i j
    simp [matZ]
  rw [e₁, e₂] at h₁
  exact h₁.trans (SMS.Sub.monotoneSetoid _ (redLeLam π E.z E.R))
/-- 逐步推得秩的比较关系。 -/ theorem relBd16 {k : ℕ} (E : A.B.SuppDeg k) {π : A.PrA} {E' : BinFm.Data (A.rkBd π).M k} (h : E.ResH π E') (s : A.psIdl)
    (e : ℕ) : RLat.rel ((E'.sections e).map (monomialRow (π.rkBd s, 1) e) : (A.rkBd π).M.Sub Unit)
      (A.polyE π ((E.sections e).map (monomialRow ((s : A.F), 1) e))) ≤ FMS.rank (E'.sections e) - FMS.rank (E.sections e) := by
  have low := A.B.pairMatrix π (monomialRow (s, 1) e) (E.sections e)
  rw [BinFm.mat69, mvPolyFractionRing, BinFm.mat69, map_one, map_one] at low
  refine (RLat.relBd _ low).trans ?_
  rw [← FMS.rel4, ← A.B.finrankBoundPolynomialIdentity π (E.sections e), ← FMS.relEqSub (resBd E h e)]
  exact ENNReal.toReal_mono (FMS.relNe _ _) (MSys.relBd5 _ _ _ _)
/-- 化简后得到 E.saMvP ((s : A.F), 1)。 -/ theorem exMvPEval {k : ℕ} (E : A.B.SuppDeg k) {π : A.PrA} {E' : BinFm.Data (A.rkBd π).M k} (h : E.ResH π E') {s : A.psIdl}
    (hs : E'.saMvP (π.rkBd s, 1)) : E.saMvP ((s : A.F), 1) := by
  refine ⟨fun h₀ => one_ne_zero (congrArg Prod.snd h₀), fun v h₀ => hs.2 v ?_⟩
  have int : (E.exIsFac v 0 0 : A.psIdl) * s + (E.exIsFac v 0 1 : A.psIdl) = 0 := by
    apply RingOfIntegers.coe_injective
    simpa [BinFm.Data.degNeEval, E.cast v, matZ] using h₀
  simpa [BinFm.Data.degNeEval, h.1 v, matZ] using congrArg π.rkBd int
end DataResCond
open DataResCond in
/-- 用多项式估计证明条件 DataResCond。 -/ theorem distLeRange : DataResCond := by
  intro A k E π E' s h hs'
  have hp := exMvPEval E h hs'
  have hCardLeR : E'.sumR = E.sumR := by rw [BinFm.Data.sumR, h.2.2, BinFm.Data.sumR]
  have hx : StepLog (E'.rHBd (π.rkBd s, 1)) 1 E.sumR := suppMonomialIff.2 (hCardLeR ▸ E'.stepVarEq hs' ▸ E'.oneInfty hs'.1)
  have hy : StepLog (A.reduceFil π (E.rHBd ((s : A.F), 1))) 1 E.sumR := suppMonomialIff.2 (SmMask.suppRes π (E.stepVarEq hp ▸ E.oneInfty hp.1))
  have mean : (E'.rHBd (π.rkBd s, 1)).mom1 = (A.reduceFil π (E.rHBd ((s : A.F), 1))).mom1 := by
    rw [SmMask.resE2, ← E.stepVarEq hp, ← E'.stepVarEq hs', E.sum3 hp.1, E'.sum3 hs'.1]
    exact Finset.sum_congr rfl fun v _ => by rw [h.2.1 v]; exact SmMask.resE2 π (E.z v)
  have l1 : ∫ a, RLat.rel ((E'.rHBd (π.rkBd s, 1)).step a) ((A.reduceFil π (E.rHBd ((s : A.F), 1))).step a) ≤
      ∑ j ∈ Finset.range (2 * E.sumR), (FMS.rank (E'.sections (j + 1)) - FMS.rank (E.sections (j + 1))) := by
    rw [intEqIoc one_pos (r := E.sumR) (fun a => by rw [← hx.1, ← hy.1])
      (fun a ha => RLat.relEqZero (by rw [hy.exComputableCase.low a (mul_one (E.sumR : ℝ) ▸ ha)]; exact le_top))
      (fun a ha => RLat.relEqZero (by rw [hx.2.2 a (mul_one (E.sumR : ℝ) ▸ ha)]; exact bot_le))]
    simp only [one_mul, mul_one]
    rw [RedEmptyLeft.iocEqRange _
      fun a => RLat.rel ((E'.rHBd (π.rkBd s, 1)).step a) ((A.reduceFil π (E.rHBd ((s : A.F), 1))).step a)]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [SmMask.resEqRed, RedEmptyLeft.stepEqAdd E.toData hp, ← hCardLeR, RedEmptyLeft.stepEqAdd E' hs']
    exact relBd16 E h s _
  have law := (L2F.distLeMes hx.exComputableCase hy.exComputableCase).1
  rw [L2F.mesEqRel mean, dist_comm] at law
  nlinarith [mul_le_mul_of_nonneg_left l1 (E.sumR.cast_nonneg (α := ℝ))]
end Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperatorsTheory
end
end

section -- P.M06325
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperatorsTheory
open APF NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod APF.BinFm
namespace MatrixSubCond_3
variable (A : SmMask)
/-- 利用外延性证明 reindexMat A.F e * reindexMat A.F e.symm = 1。 -/ theorem mulEqOne_17 {ι κ : Type} [Fintype ι] [DecidableEq κ] (e : ι ≃ κ) :
    reindexMat A.F e * reindexMat A.F e.symm = 1 := by
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single (e.symm j) (fun k _ hk => by simp [reindexMat, Ne.symm hk])
    (by simp)]
  simp [reindexMat, Matrix.one_apply, eq_comm]
/-- 求出 (⊤ : A.M.Sub ι).map (reindexMat A.F e) 的等价表达式。 -/ theorem subEqTop_19 {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ] (e : ι ≃ κ) :
    (⊤ : A.M.Sub ι).map (reindexMat A.F e) = ⊤ := SMS.Sub.subEqTop5 (mulEqOne_17 A e)
/-- 求出 A.dg.deg (⊤ : A.M.Sub ι) 的等价表达式。 -/ theorem degEq_9 {ι κ : Type} [Fintype ι] [Fintype κ] (e : ι ≃ κ) :
    A.dg.deg (⊤ : A.M.Sub ι) = A.dg.deg (⊤ : A.M.Sub κ) := by
  classical
  rw [← subEqTop_19 A e, A.dg.reindex e ⊤ (SMS.GeneratedBy.top ι)]
/-- 求出 A.dg.deg (⊤ : A.M.Sub (ι ⊕ Unit)) 的等价表达式。 -/ theorem degEq_5 (ι : Type) [Fintype ι] :
    A.dg.deg (⊤ : A.M.Sub (ι ⊕ Unit)) = A.dg.deg (⊤ : A.M.Sub ι) := by
  rw [← SMS.Sub.subEqTop11, A.dg.dirSubmodules _ _ (SMS.GeneratedBy.top ι) (SMS.GeneratedBy.top Unit)]
  have unit : A.dg.deg (⊤ : A.M.Sub Unit) = 0 := A.degEqZero2
  rw [unit, add_zero]
/-- 用归纳法证明 A.dg.deg (⊤ : A.M.Sub (Fin n)) = 0。 -/ theorem degEqZero_7 (n : ℕ) : A.dg.deg (⊤ : A.M.Sub (Fin n)) = 0 := by
  induction n with
  | zero =>
    rw [← degEq_5, degEq_9 A (Equiv.emptySum (Fin 0) Unit)]
    exact A.degEqZero2
  | succ n ih =>
    rw [← degEq_9 A ((Equiv.optionEquivSumPUnit (Fin n)).symm.trans (finSuccEquiv n).symm), degEq_5, ih]
/-- 改写后证明 A.dg.deg (⊤ : A.M.Sub ι) = 0。 -/ theorem degEqZero2 (ι : Type) [Fintype ι] : A.dg.deg (⊤ : A.M.Sub ι) = 0 := by
  classical
  rw [degEq_9 A (Fintype.equivFin ι), degEqZero_7]
/-- 改写后证明对数的等式。 -/ theorem summGtLog {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) {S : A.M.Sub ι}
    (hS : A.B.toGsGeo.StepGen S) : Summable fun ℓ : Nat.Primes => Real.log ℓ * (A.B.localReal ℓ t S).toReal :=
  (ENNReal.summable_toReal (A.dg.summable t S hS)).congr fun ℓ => by
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.log_natCast_nonneg _)]
/-- 分情况证明 (RedEmptyLeft.evalNeElim t k j).natAbs ≤ N。 -/ theorem natAbsLeN {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ] {t : Matrix κ ι ℤ} {N : ℕ}
    (hN : 1 ≤ N) (ht : maxAbs t ≤ N) (k : κ) (j : ι ⊕ κ) : (RedEmptyLeft.evalNeElim t k j).natAbs ≤ N := by
  rcases j with i | j
  · exact (Finset.le_sup (f := fun p : κ × ι => (t p.1 p.2).natAbs) (Finset.mem_univ (k, i))).trans ht
  · by_cases h : k = j
    · simpa [RedEmptyLeft.evalNeElim, Matrix.one_apply, h] using hN
    · simp [RedEmptyLeft.evalNeElim, h]
end MatrixSubCond_3
open MatrixSubCond_3 in
/-- 用线性估计证明条件 MatrixSubCond_3。 -/ theorem subDirectSumSubmods_2 (volume : MatrixSubCond) (graph : MatrixSubCond_5) : MatrixSubCond_3 := by
  intro A ι κ _ _ _ _ t Λ N s hΛ hN ht
  have hS : A.B.toGsGeo.StepGen ((⊤ : A.M.Sub ι).directSum Λ) := SMS.GeneratedBy.dirSubmodules (SMS.GeneratedBy.top ι) hΛ
  have intE := volume A (RedEmptyLeft.evalNeElim t) _ N hS (by omega) (natAbsLeN hN ht)
  have cut := graph A t Λ hΛ
  have ker : ((⊤ : A.M.Sub ι).directSum Λ) ⊓ SMS.Sub.comap (matZ A.F (RedEmptyLeft.evalNeElim t)) ⊥ = RedEmptyLeft.evalNeEqSm (matZ A.F t) Λ := by
    rw [RedEmptyLeft.oneApplyEq]
  have split : A.dg.deg ((⊤ : A.M.Sub ι).directSum Λ) = A.dg.deg Λ := by
    rw [A.dg.dirSubmodules _ _ (SMS.GeneratedBy.top ι) hΛ, degEqZero2, zero_add]
  have rank : FMS.rank (((⊤ : A.M.Sub ι).directSum Λ).map (matZ A.F (RedEmptyLeft.evalNeElim t))) ≤ Fintype.card κ :=
    (FMS.powSucc le_top).trans_eq (by rw [FMS.rankmass, A.eNNRealLeMetric, mul_one])
  have scale := mul_le_mul_of_nonneg_right rank (Real.log_nonneg (by exact_mod_cast hN : (1 : ℝ) ≤ N))
  have tau : ∑ ℓ ∈ s, Real.log ℓ * (A.B.localReal ℓ (RedEmptyLeft.evalNeElim t) ((⊤ : A.M.Sub ι).directSum Λ)).toReal ≤
      A.B.rankLeMinpoly (RedEmptyLeft.evalNeElim t) ((⊤ : A.M.Sub ι).directSum Λ) :=
    (summGtLog A _ hS).sum_le_tsum s fun ℓ _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
  have sizes : Fintype.card (ι ⊕ κ) + Fintype.card κ = Fintype.card ι + 2 * Fintype.card κ := by
    rw [Fintype.card_sum]; ring
  have mono : lamBinEnt (Fintype.card ι + Fintype.card κ) ≤ lamBinEnt (Fintype.card ι + 2 * Fintype.card κ) := monotone4 (by omega)
  rw [ker, split, sizes] at intE
  linarith
end Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperatorsTheory
end
end

section -- P.M21530
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms
open APF APF.Ultralimits RMA NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod APF.BinFm
namespace LogFinrankLogCond
/-- 用反证法证明 1 ≤ maxAbs t。 -/ theorem oneBound_219 {t : Matrix (Fin 2) (Fin 2) ℤ} (h : t.det = 1) : 1 ≤ maxAbs t := by
  by_contra hlt
  have h0 : ∀ i j, t i j = 0 := fun i j => by
    have hle := Finset.le_sup (f := fun p : Fin 2 × Fin 2 => (t p.1 p.2).natAbs) (Finset.mem_univ (i, j))
    unfold maxAbs at hlt
    exact Int.natAbs_eq_zero.1 (by simp only at hle; omega)
  rw [Matrix.det_fin_two, h0 0 0, h0 0 1] at h
  simp at h
/-- 改写后证明 C.E.saMvP ((s : A.F), 1)。 -/ theorem exMvPEval {A : SmMask} {k R H : ℕ} {N : Fin k → ℤ} {z : Fin k → A.M.F} (C : A.MvPBall k R H N z) {s : A.psIdl}
    (hs : ∀ v, s ≠ N v) : C.E.saMvP ((s : A.F), 1) := by
  refine ⟨fun h => one_ne_zero (congrArg Prod.snd h), fun v => ?_⟩
  have e : C.E.degNeEval v ((s : A.F), 1) = (s : A.F) - (N v : A.F) := by
    simp [BinFm.Data.degNeEval, C.E.cast v, C.exIsFac v, matZ, PrimesMass.exMvIdeal, sub_eq_add_neg]
  rw [e, sub_ne_zero]
  exact fun h => hs v (RingOfIntegers.coe_injective (by simpa using h))
/-- 用归纳法证明对数的比较关系。 -/ theorem rangeLeDeg_2 (step : SubBigOperatorsTheory.DegLogCond) (zero : SubBigOperatorsTheory.SubDegCond_2) {A : SmMask} {k : ℕ} (E : A.B.SuppDeg k)
    (s : A.psIdl) (hp : E.saMvP ((s : A.F), 1)) (n : ℕ) : -∑ j ∈ Finset.range n, A.idlEqP ((E.sections (j + 1)).map (monomialRow ((s : A.F), 1) (j + 1))) ≤
      -A.dg.deg (SubBigOperatorsTheory.subAux_80 E s n) + (n : ℝ) ^ 2 * Real.log 2 := by
  induction n with
  | zero => simp [zero A]
  | succ n ih =>
    have h := step A E s hp n
    have hl : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
    rw [Finset.sum_range_succ]
    push_cast
    nlinarith
/-- 用线性估计证明 Real.log (1 + 2 * x) ≤ 2 * x。 -/ theorem logBd31 {x : ℝ} (hx : 0 ≤ x) : Real.log (1 + 2 * x) ≤ 2 * x := by
  have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + 2 * x)
  linarith
end LogFinrankLogCond
open LogFinrankLogCond in
/-- 在给定条件下推出 LogFinrankLogCond。 -/
theorem fiberSumMap : SubBigOperatorsTheory.SupportMonomCond_3 → SubBigOperatorsTheory.RangeMatrixCond → SubBigOperatorsTheory.SubDegCond_2 → SubBigOperatorsTheory.DegLogCond →
    SubBigOperatorsTheory.SubDegCond_3 → SubBigOperatorsTheory.PrimesLogCond_2 → LogFinrankLogCond := by
  intro fiber sum zero step taylor gam A k R H N z C s hs
  obtain ⟨hf, hl⟩ := fiber A C s hs
  refine ⟨hf, hl, ?_⟩
  have hp := exMvPEval C hs
  have hR : C.E.sumR = k * R := by simp [BinFm.Data.sumR, C.range]
  have hx : (C.E.sumR : ℝ) = k * R := by exact_mod_cast hR
  rw [SmMask.MvPBall.rHBd, sum A C.E _ hp]
  have hD : 0 ≤ ∑ v, A.D (z v) := Finset.sum_nonneg fun v _ => A.valNonneg4 (C.lab v ▸ C.E.fin v)
  rcases Nat.eq_zero_or_pos C.E.sumR with h0 | h1
  · have hk : (k : ℝ) * R = 0 := by rw [← hx, h0]; simp
    simp only [h0, mul_zero, Finset.range_zero, Finset.sum_empty, neg_zero, logAux_6, hk]
    simpa using hD
  · have rangeEqSub := rangeLeDeg_2 step zero C.E s hp (2 * C.E.sumR)
    have hw : A.B.toGsGeo.StepGen (C.E.sections (2 * C.E.sumR)) := (C.E.submSys2 (fun v => (C.E.fin v).2) (2 * C.E.sumR) (2 * C.E.sumR)).2
    have aevalId6L := taylor A s (2 * C.E.sumR) (C.E.sections (2 * C.E.sumR)) hw
    have idealIdentity := gam A C.E (2 * C.E.sumR) ∅ h1 (by omega)
    simp only [C.lab, C.diteEqLeftConstEq, Finset.sum_empty, add_zero, Finset.sum_neg_distrib] at idealIdentity
    unfold SubBigOperatorsTheory.subAux_80 at rangeEqSub
    push_cast at rangeEqSub aevalId6L idealIdentity
    rw [hx] at rangeEqSub aevalId6L idealIdentity
    obtain ⟨v⟩ : Nonempty (Fin k) := by
      by_contra hNeA
      rw [not_nonempty_iff] at hNeA
      simp [BinFm.Data.sumR] at h1
    have hH : (1 : ℝ) ≤ H := by
      have := (oneBound_219 (C.E.one v)).trans (C.diteEqLeftConstEq ▸ C.E.bound v)
      exact_mod_cast this
    have hx1 : (1 : ℝ) ≤ k * R := by rw [← hx]; exact_mod_cast h1
    have hL2 : Real.log 2 ≤ Real.log (2 * H * (k * R)) := Real.log_le_log two_pos (by nlinarith)
    have hl2Aux := Real.log_two_gt_d9
    have diffExp := logBd31 (by linarith : (0 : ℝ) ≤ k * R)
    set x : ℝ := k * R
    set L := Real.log (2 * H * x)
    have h2 : x ^ 2 * Real.log 2 ≤ x ^ 2 * L := by gcongr
    have h3 : x * Real.log (1 + 2 * x) ≤ x * (2 * x) := by gcongr
    have h4 : x ^ 2 ≤ x ^ 2 * (3 / 2 * L) := by
      have : (1 : ℝ) ≤ 3 / 2 * L := by linarith
      nlinarith
    unfold logAux_6
    nlinarith
end Arithmetic.AllDegreesForm.ColumnAxioms
end
end

section -- P.M20321
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperatorsTheory.VolumePositivity
open APF NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod APF.BinFm
namespace DegSubCond
variable (A : SmMask)
/-- 利用外延性证明 reindexMat A.F e * reindexMat A.F e.symm = 1。 -/ private theorem mulEqOne_17 {ι κ : Type} [Fintype ι] [DecidableEq κ] (e : ι ≃ κ) :
    reindexMat A.F e * reindexMat A.F e.symm = 1 := by
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single (e.symm j) (fun k _ hk => by simp [reindexMat, Ne.symm hk])
    (by simp)]
  simp [reindexMat, Matrix.one_apply, eq_comm]
/-- 求出 A.dg.deg (⊥ : A.M.Sub ι) 的等价表达式。 -/ theorem degEq_10 {ι κ : Type} [Fintype ι] [Fintype κ] (e : ι ≃ κ) :
    A.dg.deg (⊥ : A.M.Sub ι) = A.dg.deg (⊥ : A.M.Sub κ) := by
  classical
  rw [← SMS.Sub.subEqBot2 (reindexMat A.F e), A.dg.reindex e ⊥ (SMS.GeneratedBy.bot ι)]
/-- 求出 A.dg.deg (⊤ : A.M.Sub ι) 的等价表达式。 -/ theorem degEq_9 {ι κ : Type} [Fintype ι] [Fintype κ] (e : ι ≃ κ) :
    A.dg.deg (⊤ : A.M.Sub ι) = A.dg.deg (⊤ : A.M.Sub κ) := by
  classical
  rw [← SMS.Sub.subEqTop5 (mulEqOne_17 A e), A.dg.reindex e ⊤ (SMS.GeneratedBy.top ι)]
/-- 求出 A.dg.deg (⊥ : A.M.Sub (ι ⊕ Unit)) 的等价表达式。 -/ theorem degEq_12 (ι : Type) [Fintype ι] :
    A.dg.deg (⊥ : A.M.Sub (ι ⊕ Unit)) = A.dg.deg (⊥ : A.M.Sub ι) := by
  rw [← SMS.Sub.subEqBot12, A.dg.dirSubmodules _ _ (SMS.GeneratedBy.bot ι) (SMS.GeneratedBy.bot Unit)]
  have unit : A.dg.deg (⊥ : A.M.Sub Unit) = 0 := A.degEqZero
  rw [unit, add_zero]
/-- 求出 A.dg.deg (⊤ : A.M.Sub (ι ⊕ Unit)) 的等价表达式。 -/ theorem degEq_5 (ι : Type) [Fintype ι] :
    A.dg.deg (⊤ : A.M.Sub (ι ⊕ Unit)) = A.dg.deg (⊤ : A.M.Sub ι) := by
  rw [← SMS.Sub.subEqTop11, A.dg.dirSubmodules _ _ (SMS.GeneratedBy.top ι) (SMS.GeneratedBy.top Unit)]
  have unit : A.dg.deg (⊤ : A.M.Sub Unit) = 0 := A.degEqZero2
  rw [unit, add_zero]
/-- 用归纳法证明 A.dg.deg (⊥ : A.M.Sub (Fin n)) = 0 等条件。 -/ theorem degEq_15 (n : ℕ) :
    A.dg.deg (⊥ : A.M.Sub (Fin n)) = 0 ∧ A.dg.deg (⊤ : A.M.Sub (Fin n)) = 0 := by
  induction n with
  | zero =>
    rw [← degEq_12, degEq_10 A (Equiv.emptySum (Fin 0) Unit), ← degEq_5, degEq_9 A (Equiv.emptySum (Fin 0) Unit)]
    exact ⟨A.degEqZero, A.degEqZero2⟩
  | succ n ih =>
    let e := (Equiv.optionEquivSumPUnit (Fin n)).symm.trans (finSuccEquiv n).symm
    rw [← degEq_10 A e, degEq_12, ← degEq_9 A e, degEq_5]
    exact ih
end DegSubCond
/-- 改写后证明条件 DegSubCond。 -/ theorem degEqEquivFin : DegSubCond := fun A ι _ => by
  rw [DegSubCond.degEq_10 A (Fintype.equivFin ι), DegSubCond.degEq_9 A (Fintype.equivFin ι)]
  exact DegSubCond.degEq_15 A _
end Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperatorsTheory.VolumePositivity
end
end

section -- P.M94443
open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperatorsTheory
open APF NumberField Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod APF.BinFm SMS.Sub
namespace DegLamCond
variable (A : SmMask) {ι κ : Type} [Fintype ι] [Fintype κ]
/-- 逐步推得 A.dg.deg T = A.dg.deg S。 -/ theorem deg8 (e : ι ≃ κ) {S : A.M.Sub ι} (hS : A.B.toGsGeo.StepGen S) {T : A.M.Sub κ}
    (h : ∀ x, x ∈ T.1 ↔ (fun i => x (e i)) ∈ S.1) : A.dg.deg T = A.dg.deg S := by
  rw [← A.dg.reindex e S hS]
  have act : ∀ x : ι → A.M.W, arAct A.M.W (reindexMat A.F e) x = fun k => x (e.symm k) := arAct10 e.symm _ (fun k => by simp [reindexMat]) fun k i hi => by
      simp only [reindexMat, ite_eq_right_iff, one_ne_zero, imp_false]
      exact fun he => hi (by rw [← he, Equiv.symm_apply_apply])
  refine congrArg _ (aEqB fun x => (h x).trans ?_)
  constructor
  · exact fun hx => ⟨_, hx, by simp [act]⟩
  · rintro ⟨y, hy, rfl⟩
    simpa [act] using hy
/-- 用线性估计证明 A.dg.deg S = 0。 -/ theorem degEqZero3 [IsEmpty ι] (S : A.M.Sub ι) : A.dg.deg S = 0 := by
  have eq : ∀ S' : A.M.Sub ι, S' = ⊥ := fun S' => aEqB fun x => by
    rw [Subsingleton.elim x 0]
    exact ⟨fun _ => (⊥ : A.M.Sub ι).1.zero_mem, fun _ => S'.1.zero_mem⟩
  have hS : A.B.toGsGeo.StepGen S := eq S ▸ SMS.GeneratedBy.bot ι
  have h := A.dg.reindex (Equiv.equivOfIsEmpty (ι ⊕ ι) ι) _ (SMS.GeneratedBy.dirSubmodules hS hS)
  rw [eq (SMS.Sub.map _ _), ← eq S, A.dg.dirSubmodules S S hS hS] at h
  linarith
/-- 求出 A.dg.deg (SMS.Sub.pi S : A.M.Sub (ι × J)) 的等价表达式。 -/ theorem subEqDeg (J : Type) [Fintype J] : ∀ S : J → A.M.Sub ι, (∀ j, A.B.toGsGeo.StepGen (S j)) →
    A.dg.deg (SMS.Sub.pi S : A.M.Sub (ι × J)) = ∑ j, A.dg.deg (S j) := by
  refine Fintype.induction_empty_option (P := fun J _ => ∀ S : J → A.M.Sub ι,
    (∀ j, A.B.toGsGeo.StepGen (S j)) → A.dg.deg (SMS.Sub.pi S : A.M.Sub (ι × J)) = ∑ j, A.dg.deg (S j))
    ?_ ?_ ?_ J
  · intro J J' _ e ih S hS
    let := Fintype.ofEquiv J' e.symm
    rw [← e.sum_comp, ← ih _ fun j => hS (e j)]
    refine deg8 A ((Equiv.refl ι).prodCongr e) (SMS.GeneratedBy.prodSubms fun j => hS (e j)) fun x => ?_
    rw [smsIff, smsIff]
    exact (e.forall_congr_right (q := fun j => (fun i => x (i, j)) ∈ (S j).1)).symm
  · exact fun S _ => (degEqZero3 A _).trans Finset.sum_empty.symm
  · intro J _ ih S hS
    have hS' : ∀ j, A.B.toGsGeo.StepGen (S (some j)) := fun j => hS _
    rw [Fintype.sum_option, ← ih _ hS', ← A.dg.dirSubmodules _ _ (hS none) (SMS.GeneratedBy.prodSubms hS')]
    let e : ι ⊕ ι × J ≃ ι × Option J :=
      { toFun := Sum.elim (fun i => (i, none)) fun p => (p.1, some p.2)
        invFun := fun p => p.2.elim (.inl p.1) fun j => .inr (p.1, j)
        left_inv := by rintro (i | p) <;> rfl
        right_inv := by rintro ⟨i, _ | j⟩ <;> rfl }
    refine deg8 A e (SMS.GeneratedBy.dirSubmodules (hS none) (SMS.GeneratedBy.prodSubms hS')) fun x => ?_
    rw [smsIff, dirIffInl, smsIff, Option.forall]
    rfl
/-- 求出 A.dg.deg (BinFm.piSp U) 的等价表达式。 -/ theorem deg3 {U : ι → A.M.Sub Unit} (h : ∀ j, A.B.toGsGeo.StepGen (U j)) :
    A.dg.deg (BinFm.piSp U) = ∑ j, A.dg.deg (U j) := by
  rw [← subEqDeg A ι U h]
  refine deg8 A (Equiv.uniqueProd ι Unit) (SMS.GeneratedBy.prodSubms h) fun x => ?_
  rw [smsIff, BinFm.iffEquiv]
  rfl
/-- 求出 A.D y 的等价表达式。 -/ theorem iocEq_5 (y : A.M.F) {R : ℕ} (hy : IntStep y R) :
    A.D y = -∑ j ∈ Finset.range (2 * R), A.idlEqP (y.step ((R : ℝ) - j)) := by
  rw [SmMask.D, hy.stepEqIoc A.idlEqP A.degEqZero A.degEqZero2, RedEmptyLeft.iocEqRange R fun a => A.idlEqP (y.step a)]
end DegLamCond
open DegLamCond in
/-- 改写后证明条件 DegLamCond。 -/ theorem lamDegEq : DegLamCond := by
  intro A k E
  rw [RedEmptyLeft.lam, deg3 A (U := fun i : RedEmptyLeft.TruncCarrier E.R => (E.z i.1).step ((E.R i.1 : ℝ) - (i.2 : ℕ)))
    fun i => (E.fin i.1).2 _, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [iocEq_5 A (E.z v) (E.int v), neg_neg, Finset.sum_range]
  rfl
end Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperatorsTheory
end
end

section -- P.M99602
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperatorsTheory.VolumePositivity
open APF NumberField Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod
namespace MatrixSubCond_7
variable {A : SmMask} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]
omit [Fintype ι] [Fintype μ] in
/-- 证明 matZ A.F (s * t) = matZ A.F s * matZ A.F t。 -/ theorem mul45 (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) : matZ A.F (s * t) = matZ A.F s * matZ A.F t :=
  Matrix.map_mul (f := Int.castRingHom A.F)
/-- 改写后证明下确界的等式。 -/ theorem sms8 (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    S ⊓ SMS.Sub.comap (matZ A.F (s * t)) (⊥ : A.M.Sub μ) ⊓ SMS.Sub.comap (matZ A.F t) (⊥ : A.M.Sub κ) = S ⊓ SMS.Sub.comap (matZ A.F t) (⊥ : A.M.Sub κ) := by
  rw [mul45, ← SMS.Sub.comapEqV, inf_assoc, ← SMS.Sub.comapSmId3, inf_bot_eq]
/-- 改写后证明下确界的等式。 -/ theorem submodSystemEqMatrix_2 (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    (S ⊓ SMS.Sub.comap (matZ A.F (s * t)) (⊥ : A.M.Sub μ)).map (matZ A.F t) = S.map (matZ A.F t) ⊓ SMS.Sub.comap (matZ A.F s) (⊥ : A.M.Sub μ) := by
  rw [mul45, ← SMS.Sub.comapEqV, SMS.Sub.comapSm2]
/-- 求出 S.map (matZ A.F (s * t)) 的等价表达式。 -/ theorem matrixEq_514 (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    S.map (matZ A.F (s * t)) = (S.map (matZ A.F t)).map (matZ A.F s) := by
  rw [mul45, SMS.Sub.hIdL]
/-- 求出 A.B.rankLeMinpoly t S 的等价表达式。 -/ theorem primesENNRealEq_5 {t : Matrix κ ι ℤ} {S : A.M.Sub ι} (h : A.B.globalReal t S ≠ ∞) :
    A.B.rankLeMinpoly t S = (A.B.globalReal t S).toReal := by
  rw [NumFieldPrimesPlaceDegData.globalReal, ENNReal.tsum_toReal_eq (ENNReal.ne_top_of_tsum_ne_top h), NumFieldPrimesPlaceDegData.rankLeMinpoly]
  refine tsum_congr fun ℓ => ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.log_natCast_nonneg _)]
/-- 改写后证明对数的等式。 -/ theorem addEqPrimes {ι' κ' : Type} [Fintype ι'] [Fintype κ'] {S : A.M.Sub ι} {S' : A.M.Sub ι'}
    (hS : A.B.toGsGeo.StepGen S) (hS' : A.B.toGsGeo.StepGen S') (t : Matrix κ ι ℤ) (t' : Matrix κ' ι' ℤ) : A.B.rankLeMinpoly t S + A.B.rankLeMinpoly t' S' =
      (∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * (A.B.localReal ℓ t S + A.B.localReal ℓ t' S')).toReal := by
  have h := A.dg.summable t S hS
  have h' := A.dg.summable t' S' hS'
  rw [primesENNRealEq_5 h, primesENNRealEq_5 h', ← ENNReal.toReal_add h h', NumFieldPrimesPlaceDegData.globalReal, NumFieldPrimesPlaceDegData.globalReal,
    ← ENNReal.tsum_add]
  simp only [mul_add]
/-- 逐点验证下确界的等式。 -/ theorem globalKernel (mul : PrimesMatrixCond_11) {S : A.M.Sub ι} (hS : A.B.toGsGeo.StepGen S) (s : Matrix μ κ ℤ)
    (t : Matrix κ ι ℤ) : A.B.rankLeMinpoly (s * t) S + A.B.rankLeMinpoly t (S ⊓ SMS.Sub.comap (matZ A.F (s * t)) (⊥ : A.M.Sub μ)) =
      A.B.rankLeMinpoly s (S.map (matZ A.F t)) + A.B.rankLeMinpoly t S := by
  have hK : A.B.toGsGeo.StepGen (S ⊓ SMS.Sub.comap (matZ A.F (s * t)) (⊥ : A.M.Sub μ)) := SMS.GeneratedBy.inf hS (SMS.GeneratedBy.comap _ (SMS.GeneratedBy.bot μ))
  rw [addEqPrimes hS hK, addEqPrimes (SMS.GeneratedBy.map _ hS) hS]
  exact congrArg (fun f : Nat.Primes → ℝ≥0∞ => (∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * f ℓ).toReal)
    (funext fun ℓ => mul A ℓ s t S)
end MatrixSubCond_7
/-- 用线性估计证明条件 MatrixSubCond_7。 -/ theorem divisorsBoundMatrixEq (mul : PrimesMatrixCond_11) : MatrixSubCond_7 := by
  intro A ι κ μ _ _ _ s t S hS
  have := MatrixSubCond_7.globalKernel mul hS s t
  simp only [addLeCard, MatrixSubCond_7.sms8, MatrixSubCond_7.submodSystemEqMatrix_2, MatrixSubCond_7.matrixEq_514]
  linarith
end Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperatorsTheory.VolumePositivity
end
end

section -- P.M06192
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperatorsTheory.VolumePositivity
open APF NumberField Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod
namespace PrimesMatrixCond_3
variable (A : SmMask) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ]
/-- 求出 A.B.grpOver ℓ (⊤ : A.M.Sub ι) 的等价表达式。 -/ theorem subE2 : A.B.grpOver ℓ (⊤ : A.M.Sub ι) = (A.natNeEval2 ℓ).T.o.pow ι :=
  EvalNeZero.xEqY6 (A.B.isPurerank ℓ ⊤).1 EvalNeZero.card5 (A.B.isPurerank ℓ ⊤).1.2.1 (by
    rw [(A.B.isPurerank ℓ ⊤).2, EvalNeZero.card25, FMS.rankmass, A.eNNRealLeMetric, mul_one])
/-- 改写后证明 A.B.grpOver ℓ (⊥ : A.M.Sub ι) = ⊥。 -/ theorem subEqBot : A.B.grpOver ℓ (⊥ : A.M.Sub ι) = ⊥ :=
  (EvalNeZero.xEqY6 EvalNeZero.subEqZero3 (A.B.isPurerank ℓ ⊥).1 bot_le
    (by rw [(A.B.isPurerank ℓ ⊥).2, EvalNeZero.subEqZero10, FMS.rank_bot])).symm
/-- 改写后证明左端表达式等于 A.B.grpOver ℓ S ⊓ SMS.Sub.comap t ⊥。 -/ theorem sms4 (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    A.B.grpOver ℓ (S ⊓ SMS.Sub.comap (matZ A.F t) (⊥ : A.M.Sub κ)) = A.B.grpOver ℓ S ⊓ SMS.Sub.comap t ⊥ := by
  rw [A.B.grpOverE, subEqBot]
omit [Fintype ι] [Fintype κ] in
/-- 求出 mvPolyFractionRing (matZ (𝓞 A.F) t) 的等价表达式。 -/ theorem matrixEq_108 (t : Matrix κ ι ℤ) : mvPolyFractionRing (matZ (𝓞 A.F) t) = matZ A.F t := by
  ext k i
  simp [mvPolyFractionRing, matZ]
/-- 给出 (A.B.grpOver ℓ S).map t 的上界。 -/ theorem grpOverBound_5 (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    (A.B.grpOver ℓ S).map t ≤ A.B.grpOver ℓ (S.map (matZ A.F t)) :=
  calc (A.B.grpOver ℓ S).map t = A.B.op ℓ (matZ (𝓞 A.F) t) (A.B.grpOver ℓ S) := (A.B.matrixAux_101 ℓ t _).symm
    _ ≤ A.B.grpOver ℓ (S.map (mvPolyFractionRing (matZ (𝓞 A.F) t))) := A.B.matrixSub_2 ℓ _ S
    _ = A.B.grpOver ℓ (S.map (matZ A.F t)) := by rw [matrixEq_108]
end PrimesMatrixCond_3
/-- 由 A 推出 PrimesMatrixCond_3。 -/ theorem subEq_23 : PrimesMatrixCond_3 := fun A ℓ _ _ _ _ t S =>
  ⟨PrimesMatrixCond_3.subE2 A ℓ, PrimesMatrixCond_3.subEqBot A ℓ, PrimesMatrixCond_3.sms4 A ℓ t S, PrimesMatrixCond_3.grpOverBound_5 A ℓ t S⟩
end Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperatorsTheory.VolumePositivity
end
end

section -- P.M07672
open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperatorsTheory
open APF NumberField Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod Matrix
namespace MatrixSubCond
variable {ι κ : Type} [Fintype ι] [Fintype κ]
/-- 利用外延性证明矩阵的等式。 -/ theorem fromRowsEqT (t : Matrix κ ι ℤ) (c : ℤ) [DecidableEq ι] :
    projLeftMat κ ι * fromRows t (c • (1 : Matrix ι ι ℤ)) = t := by
  ext k i
  simp [Matrix.mul_apply, projLeftMat]
/-- 改写后证明左端表达式等于 c • 1。 -/ theorem fromColsEq_5 (t : Matrix κ ι ℤ) (c : ℤ) [DecidableEq ι] :
    fromCols (0 : Matrix ι κ ℤ) (1 : Matrix ι ι ℤ) * fromRows t (c • (1 : Matrix ι ι ℤ)) = c • 1 := by
  rw [fromCols_mul_fromRows, Matrix.zero_mul, Matrix.one_mul, zero_add]
omit [Fintype ι] [Fintype κ] in
/-- 以 q 为上界。 -/ theorem fromRowsLeQ [DecidableEq ι] {t : Matrix κ ι ℤ} {q : ℕ} (ht : ∀ k i, (t k i).natAbs ≤ q) :
    ∀ k i, (fromRows t ((q : ℤ) • (1 : Matrix ι ι ℤ)) k i).natAbs ≤ q := by
  rintro (k | k) i
  · exact ht k i
  · change ((q : ℤ) * (1 : Matrix ι ι ℤ) k i).natAbs ≤ q
    rw [Matrix.one_apply]
    split_ifs <;> simp
/-- 逐点验证矩阵的比较关系。 -/ theorem submodSystemBound_8 (A : SmMask) [DecidableEq ι] (t : Matrix κ ι ℤ) (c : ℤ) (S : A.M.Sub ι) :
    S ⊓ SMS.Sub.comap (matZ A.F t) (⊥ : A.M.Sub κ) ≤ SMS.Sub.comap (matZ A.F (fromRows t (c • (1 : Matrix ι ι ℤ))) - matZ A.F (c • inclRightMat κ ι))
        (⊥ : A.M.Sub (κ ⊕ ι)) := by
  intro x hx
  have h0 : arAct A.M.W (matZ A.F t) x = 0 := (Submodule.mem_bot A.F).1 (SMS.Sub.sysActIff.1 hx.2)
  refine SMS.Sub.sysActIff.2 ((Submodule.mem_bot A.F).2 ?_)
  rw [arAct8, sub_eq_zero]
  funext j
  rcases j with k | i
  · have := congrFun h0 k
    simp only [arEqSum, Pi.zero_apply, matZ, Matrix.map_apply] at this
    simpa [arEqSum, matZ, inclRightMat] using this
  · simp only [arEqSum, matZ, Matrix.map_apply, fromRows_apply_inr, Matrix.smul_apply, smul_eq_mul, Int.cast_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [inclRightMat, Matrix.one_apply]
end MatrixSubCond
open MatrixSubCond in
/-- 用线性估计证明条件 MatrixSubCond。 -/
theorem hqNatCastNeZero (mul : VolumePositivity.MatrixSubCond_7) (evalNe : VolumePositivity.MatrixSubCond_4) (proj : VolumePositivity.SubMatrixCond_2)
    (smul : VolumePositivity.SubMatrixCond) (congr : VolumePositivity.MatrixSubCond_6) : MatrixSubCond := by
  intro A ι κ _ _ _ _ t S q hS hq ht
  change VolumePositivity.addLeCard A S t ≤ _
  have hq' : (q : ℤ) ≠ 0 := Int.natCast_ne_zero.2 hq
  set g : Matrix (κ ⊕ ι) ι ℤ := fromRows t ((q : ℤ) • 1) with hg
  have hkerAux : A.B.toGsGeo.StepGen (S ⊓ SMS.Sub.comap (matZ A.F t) (⊥ : A.M.Sub κ)) := SMS.GeneratedBy.inf hS (SMS.GeneratedBy.comap _ (SMS.GeneratedBy.bot κ))
  have hmul := mul A (projLeftMat κ ι) g S hS
  rw [fromRowsEqT, congr A g ((q : ℤ) • inclRightMat κ ι) _ (submodSystemBound_8 A t _ S), smul A _ _ hkerAux hq', Int.cast_natCast, Nat.abs_cast] at hmul
  have himgAux := evalNe A g (fromCols 0 1) (q : ℤ) q S hS hq' (fromColsEq_5 t _) (fromRowsLeQ ht)
  have hCutEqMin := proj A (S.map (matZ A.F g)) (SMS.GeneratedBy.map _ hS)
  have hrows := MatCalculus.cardBd11 (g := g) fun _ => ⟨Finset.univ, Finset.card_univ.le, fun i _ => Finset.mem_univ i⟩
  have h₁ := MatCalculus.logBd147 (m := Fintype.card (κ ⊕ ι)) (x := 1 + Fintype.card ι) (by positivity)
    (by simp [Fintype.card_sum])
  have h₂ := MatCalculus.logBd132 (Fintype.card (κ ⊕ ι))
  rw [FMS.rankMapKer (matZ A.F t) S, add_mul] at himgAux
  rw [add_comm (Fintype.card ι), ← Fintype.card_sum]
  linarith
end Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperatorsTheory
end
end

section -- P.M96933
open scoped ENNReal
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperatorsTheory.VolumePositivity
open APF NumberField Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod SMS SMS.Sub
namespace PrimesMatrixCond_5
variable (A : SmMask) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ]
/-- 改写后证明秩的等式。 -/ theorem relEqReal14 (t : Matrix κ ι ℤ) (S : A.M.Sub ι)
    (hkerAux : A.B.grpOver ℓ (S ⊓ comap (matZ A.F t) (⊥ : A.M.Sub κ)) = A.B.grpOver ℓ S ⊓ comap t ⊥)
    {ϑ : ℝ} (h : 0 ≤ ϑ) : (A.natNeEval2 ℓ).T.rel ((A.B.grpOver ℓ S).map t) ((A.natNeEval2 ℓ).T.scale ϑ ((A.B.grpOver ℓ S).map t)) =
      ENNReal.ofReal (ϑ * FMS.rank (S.map (matZ A.F t))) := by
  have e := EvalNeZero.relEqReal11 t (A.B.isPurerank ℓ S).1 (hkerAux ▸ (A.B.isPurerank ℓ _).1) h
  rw [← hkerAux, (A.B.isPurerank ℓ S).2, (A.B.isPurerank ℓ _).2, FMS.rankMapKer (matZ A.F t) S, mul_add,
    ENNReal.ofReal_add (mul_nonneg h (FMS.valNonneg5 _)) (mul_nonneg h (FMS.valNonneg5 _))] at e
  exact (ENNReal.add_left_inj ENNReal.ofReal_ne_top).1 e
end PrimesMatrixCond_5
/-- 利用外延性证明条件 PrimesMatrixCond_5。 -/ theorem matrixGrpOver (grpOver : PrimesMatrixCond_3) : PrimesMatrixCond_5 := by
  intro A ℓ ι κ _ _ q t S hq
  classical
  have e : matZ A.F (q • t) = (q : A.F) • matZ A.F t := by
    ext
    simp [matZ]
  have hC := (A.natNeEval2 ℓ).T.map_mem_C t _ (A.B.isPurerank ℓ S).1.1
  have e' : (A.B.grpOver ℓ S).map (q • t) = (A.natNeEval2 ℓ).T.scale (padicValInt ℓ q) ((A.B.grpOver ℓ S).map t) := by
    rw [← A.B.normLeN ℓ _ hC q hq, Sub.hIdL, Matrix.smul_mul, Matrix.one_mul]
  rw [NumFieldPrimesPlaceDegData.localReal, e, smulSmulEq (Int.cast_ne_zero.2 hq).isUnit, (A.natNeEval2 ℓ).T.rel_add (matLeS q t _) (grpOver A ℓ t S).2.2.2, e',
    PrimesMatrixCond_5.relEqReal14 A ℓ t S (grpOver A ℓ t S).2.2.1 (Nat.cast_nonneg _), NumFieldPrimesPlaceDegData.localReal]
end Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperatorsTheory.VolumePositivity
end
end

section -- P.M75219
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperatorsTheory.VolumePositivity
open APF NumberField Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod
variable {A : SmMask} {ι κ : Type} [Fintype ι] [Fintype κ]
omit [Fintype κ] in
/-- 利用外延性证明左端表达式等于 Sum.elim (0 : κ → A.M.W) x。 -/ private theorem arHom (x : ι → A.M.W) :
    arAct A.M.W (matZ A.F (inclRightMat κ ι)) x = Sum.elim (0 : κ → A.M.W) x := by
  classical
  ext (k | i) <;> simp [arEqSum, inclRightMat]
/-- 求出 K.map (matZ A.F (inclRightMat κ ι)) 的等价表达式。 -/ private theorem matrixEqSub_2 (K : A.M.Sub ι) : K.map (matZ A.F (inclRightMat κ ι)) = (⊥ : A.M.Sub κ).directSum K :=
  SMS.Sub.aEqB fun y => by
    simp only [SMS.Sub.specIffTop, SMS.Sub.dirIffInl, SMS.Sub.subIff3, arHom]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨rfl, hx⟩
    · rintro ⟨e, h⟩
      refine ⟨_, h, funext fun j => ?_⟩
      rcases j with k | i
      · exact (congrFun e k).symm
      · rfl
omit [Fintype ι] [Fintype κ] in
/-- 求出 matZ A.F (q • t) 的等价表达式。 -/ private theorem matrixEq_475 (q : ℤ) (t : Matrix κ ι ℤ) : matZ A.F (q • t) = (q : A.F) • matZ A.F t := by
  ext
  simp
/-- 利用外延性证明矩阵的等式。 -/ private theorem matrixEqOne_76 [DecidableEq ι] :
    Matrix.fromCols (0 : Matrix ι κ ℤ) (1 : Matrix ι ι ℤ) * inclRightMat κ ι = 1 := by
  ext i j
  simp [Matrix.mul_apply, inclRightMat, Matrix.one_apply]
/-- 逐点验证下确界的等式。 -/ private theorem submodSystemEqBot_7 {q : ℤ} (hq : q ≠ 0) (K : A.M.Sub ι) :
    K ⊓ SMS.Sub.comap (matZ A.F (q • inclRightMat κ ι)) (⊥ : A.M.Sub (κ ⊕ ι)) = ⊥ := by
  refine le_bot_iff.1 fun x hx => SMS.Sub.subIff3.2 ?_
  have h := SMS.Sub.subIff3.1 (SMS.Sub.sysActIff.1 hx.2)
  rw [matrixEq_475, actE, arHom] at h
  funext i
  simpa [Int.cast_ne_zero.2 hq] using congrFun h (.inr i)
/-- 逐点验证左端表达式等于 FMS.rank K * Real.log |(q : ℝ)|。 -/
private theorem matrixEqLog_5 (smul : PrimesMatrixCond_5) (split : PrimesMatrixCond_8) {q : ℤ} (hq : q ≠ 0) (K : A.M.Sub ι) :
    A.B.rankLeMinpoly (q • inclRightMat κ ι) K = FMS.rank K * Real.log |(q : ℝ)| := by
  classical
  have hlg : FMS.rank (K.map (matZ A.F (inclRightMat κ ι))) = FMS.rank K := by
    rw [matrixEqSub_2, FMS.rank_directSum, FMS.rank_bot, zero_add]
  have term : ∀ ℓ : Nat.Primes, Real.log ℓ * (A.B.localReal ℓ (q • inclRightMat κ ι) K).toReal = Real.log ℓ * padicValInt ℓ q * FMS.rank K := fun ℓ => by
    rw [smul A ℓ q _ K hq, split A ℓ _ _ K matrixEqOne_76, zero_add, hlg, ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg _) (FMS.valNonneg5 _)), mul_assoc]
  rw [NumFieldPrimesPlaceDegData.rankLeMinpoly, funext term, ((hasInt q).mul_right (FMS.rank K)).tsum_eq, mul_comm]
/-- 改写后证明条件 SubMatrixCond。 -/ theorem submodSystemSub_15 (smul : PrimesMatrixCond_5) (split : PrimesMatrixCond_8) (zero : DegSubCond) : SubMatrixCond := by
  intro A ι κ _ _ K q hK hq
  rw [addLeCard, submodSystemEqBot_7 hq, matrixEq_475, SMS.Sub.smulSmulEq (Int.cast_ne_zero.2 hq).isUnit,
    matrixEqLog_5 smul split hq, matrixEqSub_2, A.dg.dirSubmodules _ _ (SMS.GeneratedBy.bot κ) hK, (zero A).1, (zero A).1]
  ring
end Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperatorsTheory.VolumePositivity
end
end

section -- P.M13549
open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperatorsTheory
open APF NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod APF.BinFm
namespace SubDegCond_3
variable {F : Type} [Field F] [NumberField F]
/-- 利用外延性证明 matrixAux_261 s * matrixAux_261 (-s) = 1。 -/ theorem mulEqOne_77 {R : Type} [CommRing R] (s : R) : matrixAux_261 s * matrixAux_261 (-s) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matrixAux_261, Matrix.mul_apply, Fin.sum_univ_two]
/-- 改写后证明 (symMat (matrixAux_261 s) e).mulVec 的单射性。 -/ theorem injectiveMulVec_8 {R : Type} [CommRing R] (s : R) (e : ℕ) :
    Function.Injective (symMat (matrixAux_261 s) e).mulVec := by
  have h : symMat (matrixAux_261 (-s)) e * symMat (matrixAux_261 s) e = 1 := by
    rw [← matE16, mulEqOne_77, matEqOne3]
  intro v w hvw
  have := congrArg (symMat (matrixAux_261 (-s)) e).mulVec hvw
  simpa only [Matrix.mulVec_mulVec, h, Matrix.one_mulVec] using this
/-- 以 n * house (s : F) ^ p 为上界。 -/ theorem houseBound_32 (s : 𝓞 F) (p n q : ℕ) :
    house (((s ^ p * (n : 𝓞 F) * 1 ^ q : 𝓞 F)) : F) ≤ n * house (s : F) ^ p := by
  have : ((s ^ p * (n : 𝓞 F) * 1 ^ q : 𝓞 F) : F) = (n : F) * (s : F) ^ p := by
    push_cast
    ring
  rw [this, house_nat_mul]
  gcongr
  exact (house_pow _ _).le
/-- 以 e * (Real.log 2 + varLocalHeight s) 为上界。 -/ theorem logBound_357 (s : 𝓞 F) (e : ℕ) (k i : Fin e) :
    varLocalHeight (symMat (matrixAux_261 s) e k i) ≤ e * (Real.log 2 + varLocalHeight s) := by
  set m : ℝ := max 1 (house (s : F)) with hm
  have hm1 : 1 ≤ m := le_max_left _ _
  have hNormLeX : symMat (matrixAux_261 s) e k i = s ^ ((i : ℕ) - k) * ((i : ℕ).choose k : 𝓞 F) * 1 ^ (e - 1 - i) := FromColsSubTh.matEqPow7 s 1 k i
  have hch : ((i : ℕ).choose k : ℝ) ≤ 2 ^ e := by
    have h1 := Nat.choose_le_two_pow (i : ℕ) k
    have h2 : 2 ^ (i : ℕ) ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) i.2.le
    exact_mod_cast h1.trans h2
  have hpowA : house (s : F) ^ ((i : ℕ) - k) ≤ m ^ e := (pow_le_pow_left₀ (house_nonneg _) (le_max_right _ _) _).trans
      (pow_le_pow_right₀ hm1 (by omega))
  have hB : 1 ≤ 2 ^ e * m ^ e := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ hm1)
  have hle : max 1 (house ((symMat (matrixAux_261 s) e k i : 𝓞 F) : F)) ≤ 2 ^ e * m ^ e := by
    refine max_le hB ?_
    rw [hNormLeX]
    refine (houseBound_32 s _ _ _).trans ?_
    exact mul_le_mul hch hpowA (pow_nonneg (house_nonneg _) _) (by positivity)
  have diffExp := Real.log_le_log (by positivity) hle
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at diffExp
  unfold varLocalHeight
  rw [← hm]
  linarith
end SubDegCond_3
/-- 改写后证明条件 SubDegCond_3。 -/ theorem logLogBound : SubDegCond_3 := by
  intro A s e S hS
  have h := A.dg.matrixSub_7 (symMat (matrixAux_261 s) e) S (e * (Real.log 2 + varLocalHeight s)) hS
    (SubDegCond_3.injectiveMulVec_8 s e) (SubDegCond_3.logBound_357 s e)
  rwa [Fintype.card_fin] at h
end Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperatorsTheory
end
end

section -- P.M57751
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperatorsTheory
open APF NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod APF.BinFm
variable {A : SmMask} {k : ℕ} (E : A.B.SuppDeg k)
/-- 改写后证明关于A.B.toGsGeo.StepGen的断言。 -/ private theorem lam20 : A.B.toGsGeo.StepGen (RedEmptyLeft.lam E.z E.R) := by
  rw [RedEmptyLeft.lam, piSp, ← Finset.inf_univ_eq_iInf]
  exact SMS.GeneratedBy.infGtPow _ fun i _ => ((E.fin i.1).2 _).comap _
/-- 逐步推得 |E.exIsFac v i j| ≤ E.H。 -/ private theorem natAbsLeLe (v : Fin k) (i j : Fin 2) : |E.exIsFac v i j| ≤ E.H := by
  have le : (E.exIsFac v i j).natAbs ≤ maxAbs (E.exIsFac v) := Finset.le_sup (f := fun p : Fin 2 × Fin 2 => (E.exIsFac v p.1 p.2).natAbs) (Finset.mem_univ (i, j))
  rw [Int.abs_eq_natAbs]
  exact_mod_cast le.trans (E.bound v)
/-- 利用外延性证明 1 ≤ E.H。 -/ private theorem oneBd4 (hR : 1 ≤ E.sumR) : 1 ≤ E.H := by
  obtain ⟨v, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.one_le_iff_ne_zero.1 hR)
  refine Nat.one_le_iff_ne_zero.2 fun h => ?_
  have zero : E.exIsFac v = 0 := by
    ext i j
    simpa [h] using natAbsLeLe E v i j
  simpa [zero] using E.one v
/-- 给出 maxAbs (RedEmptyLeft.co E.exIsFac E.R e) 的上界。 -/ private theorem univSupLePow_2 (e : ℕ) : maxAbs (RedEmptyLeft.co E.exIsFac E.R e) ≤ (2 * E.H) ^ (e - 1) := by
  refine Finset.sup_le fun ⟨⟨v, i⟩, j⟩ _ => ?_
  have adj : ∀ a b, |(E.exIsFac v).adjugate a b| ≤ E.H := fun a b => by
    rw [Matrix.adjugate_fin_two]
    fin_cases a <;> fin_cases b <;> simpa using natAbsLeLe E v _ _
  have int : |RedEmptyLeft.co E.exIsFac E.R e ⟨v, i⟩ j| ≤ (2 * E.H) ^ (e - 1) := by
    rw [RedEmptyLeft.co, Matrix.mul_apply]
    by_cases h : (i : ℕ) < e
    · rw [Finset.sum_eq_single ⟨i, h⟩ (fun a _ ha => by simp [trunc, Fin.val_ne_iff.2 ha.symm]) (by simp)]
      simpa [trunc] using RedEmptyLeft.coeffOne adj e _ j
    · rw [Finset.sum_eq_zero fun a _ => by simp [trunc, (a.2.trans_le (not_lt.1 h)).ne'], abs_zero]
      positivity
  zify
  simpa using int
/-- 用线性估计证明条件 PrimesLogCond_2。 -/ theorem oneBoundOneLePow (comap : MatrixSubCond_3) (lam : DegLamCond) : PrimesLogCond_2 := by
  intro A k E e s hR he
  have hH := oneBd4 E hR
  have hN : 1 ≤ (2 * E.H) ^ (e - 1) := Nat.one_le_pow _ _ (by omega)
  have law := comap A (RedEmptyLeft.co E.exIsFac E.R e) (RedEmptyLeft.lam E.z E.R) ((2 * E.H) ^ (e - 1)) s
    (lam20 E) hN (univSupLePow_2 E e)
  rw [lam A E, ← RedEmptyLeft.lam7 E.toData E.cast E.one e, Fintype.card_fin, RedEmptyLeft.cardEqSum2, ← BinFm.Data.sumR] at law
  have evalNe := A.dg.nonpos _ (SMS.GeneratedBy.map (matZ A.F (RedEmptyLeft.evalNeElim (RedEmptyLeft.co E.exIsFac E.R e)))
    (SMS.GeneratedBy.dirSubmodules (SMS.GeneratedBy.top _) (lam20 E)))
  have hsRange := RedEmptyLeft.logBd9 (e := e) (R := E.sumR) (H := E.H) (m := E.sumR) (by omega) le_rfl hR hH
  rw [RedEmptyLeft.powLeAdd, Real.log_pow] at hsRange
  push_cast at law hsRange
  rw [Real.log_pow] at law
  linarith
end Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperatorsTheory
end
end

section -- P.M46984
open scoped ENNReal
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperatorsTheory.VolumePositivity
open APF Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod
namespace PrimesMatrixCond_11
variable {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]
omit [Fintype ι] [Fintype μ] in
/-- 证明 matZ R (s * t) = matZ R s * matZ R t。 -/ theorem mul45 (R : Type) [CommRing R] (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) :
    matZ R (s * t) = matZ R s * matZ R t := Matrix.map_mul (f := Int.castRingHom R)
/-- 改写后证明下确界的等式。 -/ theorem linMap2 (A : SmMask) (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    (S ⊓ SMS.Sub.comap (matZ A.F (s * t)) (⊥ : A.M.Sub μ)).map (matZ A.F t) = S.map (matZ A.F t) ⊓ SMS.Sub.comap (matZ A.F s) ⊥ := by
  rw [mul45, ← SMS.Sub.comapEqV, SMS.Sub.comapSm2]
end PrimesMatrixCond_11
open PrimesMatrixCond_11 in
/-- 改写后证明条件 PrimesMatrixCond_11。 -/ theorem grpOverSubmodSystem (grpOver : PrimesMatrixCond_3) : PrimesMatrixCond_11 := by
  intro A ℓ ι κ μ _ _ _ s t S
  have hXY := (grpOver A ℓ t S).2.2.2
  have hK : A.B.grpOver ℓ (S.map (matZ A.F t)) ⊓ SMS.Sub.comap s ⊥ ⊓ (A.B.grpOver ℓ S).map t = (A.B.grpOver ℓ S ⊓ SMS.Sub.comap (s * t) ⊥).map t := by
    rw [← SMS.Sub.comapEqV, SMS.Sub.comapSm2, inf_right_comm, inf_eq_right.2 hXY]
  have h₁ : A.B.localReal ℓ (s * t) S = A.B.localReal ℓ s (S.map (matZ A.F t)) +
      (A.B.pl ℓ).T.rel ((A.B.grpOver ℓ (S.map (matZ A.F t))).map s) (((A.B.grpOver ℓ S).map t).map s) := by
    rw [NumFieldPrimesPlaceDegData.localReal, mul45, ← SMS.Sub.hIdL, ← SMS.Sub.hIdL]
    exact (A.B.pl ℓ).T.rel_add (SMS.Sub.monoE s hXY) (grpOver A ℓ s (S.map (matZ A.F t))).2.2.2
  have h₂ := (A.B.pl ℓ).T.rel8 s hXY
  rw [← (A.B.pl ℓ).T.rel_inf (_ ⊓ _), hK] at h₂
  have h₃ : A.B.localReal ℓ t (S ⊓ SMS.Sub.comap (matZ A.F (s * t)) (⊥ : A.M.Sub μ)) = (A.B.pl ℓ).T.rel (A.B.grpOver ℓ (S.map (matZ A.F t)) ⊓ SMS.Sub.comap s ⊥)
        ((A.B.grpOver ℓ S ⊓ SMS.Sub.comap (s * t) ⊥).map t) := by
    rw [NumFieldPrimesPlaceDegData.localReal, linMap2, (grpOver A ℓ s (S.map (matZ A.F t))).2.2.1, (grpOver A ℓ (s * t) S).2.2.1]
  rw [h₁, h₃, add_assoc, ← h₂]
  rfl
end Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperatorsTheory.VolumePositivity
end
end

section -- P.M76640
open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperatorsTheory.VolumePositivity
open APF Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod
namespace SubMatrixCond_2
/-- 利用外延性证明arAct的等式。 -/ theorem arithmeticActionEqInl_2 {R W : Type} [CommRing R] [AddCommGroup W] [Module R W] {ι κ : Type} [Fintype ι]
    [Fintype κ] (x : ι ⊕ κ → W) : arAct W (matZ R (projLeftMat ι κ)) x = fun i => x (.inl i) := by
  classical
  ext i
  simp [arEqSum, matZ, projLeftMat]
/-- 求出 arAct W (matZ R (inclRightMat ι κ)) x 的等价表达式。 -/ theorem arithmeticActionMatrix_4 {R W : Type} [CommRing R] [AddCommGroup W] [Module R W] {ι κ : Type} [Fintype κ]
    (x : κ → W) : arAct W (matZ R (inclRightMat ι κ)) x = Sum.elim (0 : ι → W) x := by
  classical
  ext (i | k) <;> simp [arEqSum, matZ, inclRightMat]
/-- 利用外延性证明下确界的等式。 -/ theorem submodSystemEq_41 (A : SmMask) {ι κ : Type} [Fintype ι] [Fintype κ] (X : A.M.Sub (ι ⊕ κ)) :
    X ⊓ SMS.Sub.comap (matZ A.F (projLeftMat ι κ)) (⊥ : A.M.Sub ι) = SMS.Sub.directSum (⊥ : A.M.Sub ι) (X.comap (matZ A.F (inclRightMat ι κ))) := by
  refine SMS.Sub.ext fun x => ?_
  simp only [SMS.Sub.subMatEq, Submodule.mem_inf, SMS.Sub.sysActIff, SMS.Sub.dirIffInl, SMS.Sub.subEqBot3,
    Submodule.mem_bot, arithmeticActionEqInl_2, arithmeticActionMatrix_4]
  have elim : ∀ h : (fun i => x (.inl i)) = 0, Sum.elim (0 : ι → A.M.W) (fun k => x (.inr k)) = x := fun h => by
    ext (i | k)
    · exact (congrFun h i).symm
    · rfl
  constructor
  · rintro ⟨hx, h⟩
    exact ⟨h, by rwa [elim h]⟩
  · rintro ⟨h, hx⟩
    exact ⟨by rw [elim h] at hx <;> assumption, h⟩
end SubMatrixCond_2
open SubMatrixCond_2 in
/-- 在给定条件下推出 SubMatrixCond_2。 -/ theorem cutDirectSumSubmods : ∀ (_ : DegSubCond), SubMatrixCond_2 := by
  intro zero A ι κ _ _ X hX
  have cut := A.dg.cut X hX
  have hkerAux := A.dg.dirSubmodules (⊥ : A.M.Sub ι) (X.comap (matZ A.F (inclRightMat ι κ))) (SMS.GeneratedBy.bot ι) (SMS.GeneratedBy.comap _ hX)
  rw [(zero A).1] at hkerAux
  rw [addLeCard, submodSystemEq_41, hkerAux]
  linarith
end Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperatorsTheory.VolumePositivity
end
end

section -- P.M50551
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperatorsTheory
open APF APF.Ultralimits NumberField Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod
namespace DataResCond_3
/-- 用线性估计证明 ¬ (P : ℤ) ∣ a - b。 -/ theorem subDivisibility_11 {P H : ℕ} {a b : ℤ} (hab : a ≠ b) (ha : |a| ≤ H) (hb : |b| ≤ H) (hP : 2 * H < P) :
    ¬ (P : ℤ) ∣ a - b := by
  intro h
  have hpos : 0 < |a - b| := abs_pos.2 (sub_ne_zero.2 hab)
  have hle : (P : ℤ) ≤ |a - b| := Int.le_of_dvd hpos ((dvd_abs _ _).2 h)
  have hPz : 2 * (H : ℤ) < P := by exact_mod_cast hP
  linarith [abs_sub a b]
/-- 用反证法证明 (fun v => (N v : ZMod P)) 的单射性。 -/ theorem injectiveGtZMod_9 {P H k : ℕ} {N : Fin k → ℤ} (hN : Function.Injective N) (hle : ∀ v, |N v| ≤ H)
    (hP : 2 * H < P) : Function.Injective (fun v => (N v : ZMod P)) := by
  intro v w h
  by_contra hvw
  refine subDivisibility_11 (fun e => hvw (hN e)) (hle v) (hle w) hP ?_
  rw [← CharP.intCast_eq_zero_iff (ZMod P) P]
  push_cast
  exact sub_eq_zero.2 h
end DataResCond_3
open DataResCond_3 in
/-- 改写后证明条件 DataResCond_3。 -/ theorem pairwiseSubDivisibility : DataResCond_3 := by
  intro A k R H N z C π hP
  have hNeA : Pairwise fun v w => ¬ ((π.1 : ℕ) : ℤ) ∣ N v - N w := fun v w hvw =>
    subDivisibility_11 (fun e => hvw (C.inj e)) (C.le v) (C.le w) hP
  refine ⟨⟨⟨fun v => matZ _ (C.E.exIsFac v), fun v => ?_, fun v w hvw e => hNeA hvw ?_,
    fun v => A.reduceFil π (C.E.z v), C.E.R, fun v => A.suppRes π (C.E.int v)⟩, fun _ => rfl, fun _ => rfl, rfl⟩, injectiveGtZMod_9 C.inj C.le hP⟩
  · rw [← Int.cast_det, C.E.one, Int.cast_one]
    exact one_ne_zero
  · rw [← CharP.intCast_eq_zero_iff (AlgClosZMod π.1) (π.1 : ℕ)]
    simp only [matZ, Matrix.map_apply, C.exIsFac, PrimesMass.exMvIdeal] at e
    simp at e
    push_cast
    exact sub_eq_zero.2 e.symm
end Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperatorsTheory
end
end

section -- P.M11128
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperatorsTheory.VolumePositivity
open APF NumberField Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod Matrix
namespace MatrixSubCond_4
/-- 化简后得到 g.mulVec 的单射性。 -/ theorem injectiveMulVec_2 {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] {g : Matrix κ ι ℤ}
    {s : Matrix ι κ ℤ} {c : ℤ} (hc : c ≠ 0) (hs : s * g = c • 1) : Function.Injective g.mulVec := fun x y h => by
  have := congrArg s.mulVec h
  simp only [mulVec_mulVec, hs, smul_mulVec, one_mulVec] at this
  exact smul_right_injective _ hc this
/-- 分情况证明 ((c : F)⁻¹ • matZ F s) * matZ F g = 1。 -/ theorem mulEqOne_67 {F : Type} [Field F] [CharZero F] {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
    {g : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} {c : ℤ} (hc : c ≠ 0) (hs : s * g = c • 1) : ((c : F)⁻¹ • matZ F s) * matZ F g = 1 := by
  have hmul : matZ F s * matZ F g = (c : F) • 1 := by
    calc matZ F s * matZ F g = matZ F (s * g) := (Matrix.map_mul (f := Int.castRingHom F)).symm
      _ = (c : F) • 1 := by
        rw [hs]
        ext i j
        simp only [matZ, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
        split_ifs <;> simp
  rw [Matrix.smul_mul, hmul, smul_smul, inv_mul_cancel₀ (Int.cast_ne_zero.2 hc), one_smul]
end MatrixSubCond_4
/-- 用线性估计证明条件 MatrixSubCond_4。 -/ theorem evalDistinctMulLeMulOfNonnegLeft (zero : DegSubCond) : MatrixSubCond_4 := by
  intro A ι κ _ _ _ g s c q S hS hc hs hq
  have himgAux := A.dg.evalNe g S hS (MatrixSubCond_4.injectiveMulVec_2 hc hs)
  have diffExp := mul_le_mul_of_nonneg_left (MatCalculus.logBd122 hq) (FMS.valNonneg5 S)
  rw [addLeCard, SMS.Sub.comapSmEqBot (MatrixSubCond_4.mulEqOne_67 hc hs), inf_bot_eq, (zero A).1]
  linarith
end Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperatorsTheory.VolumePositivity
end
end

section -- P.M51380
open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperatorsTheory
open APF Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod
namespace MatrixSubCond_5
/-- 求出 matZ K (projLeftMat ι κ) 的等价表达式。 -/ theorem matrixEq_379 (K : Type) [Field K] (ι κ : Type) [DecidableEq ι] :
    matZ K (projLeftMat ι κ) = Matrix.fromCols (1 : Matrix ι ι K) (0 : Matrix ι κ K) := by
  ext i (j | j) <;> simp [projLeftMat, Matrix.one_apply, eq_comm]
/-- 用线性估计证明 m * Real.log 2 ≤ lamBinEnt m。 -/ theorem logBd161 (m : ℕ) : m * Real.log 2 ≤ lamBinEnt m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [lamBinEnt]
  · refine mul_le_mul_of_nonneg_left (Real.log_le_log two_pos ?_) (Nat.cast_nonneg m)
    have : (1 : ℝ) ≤ m := Nat.one_le_cast.2 hm
    linarith
end MatrixSubCond_5
open MatrixSubCond_5 in
/-- 用线性估计证明条件 MatrixSubCond_5。 -/ theorem submodSystemInf_2 : MatrixSubCond_5 := by
  intro A ι κ _ _ _ _ t Λ hΛ
  set X := RedEmptyLeft.evalNeEqSm (matZ A.F t) Λ
  have hX : A.B.toGsGeo.StepGen X := SMS.GeneratedBy.inf (SMS.GeneratedBy.dirSubmodules (SMS.GeneratedBy.top ι) hΛ) (SMS.GeneratedBy.comap _ (SMS.GeneratedBy.bot κ))
  have cut := A.dg.cut X hX
  have hmapAux : X.map (matZ A.F (projLeftMat ι κ)) = Λ.comap (matZ A.F t) := by
    rw [matrixEq_379]; exact RedEmptyLeft.fromEqSm _ _
  have hbot : A.dg.deg (X.comap (matZ A.F (inclRightMat ι κ)) : A.M.Sub κ) ≤ 0 := A.dg.nonpos _ (SMS.GeneratedBy.comap _ hX)
  have hUnfoldE : 0 ≤ A.B.rankLeMinpoly (projLeftMat ι κ) X := tsum_nonneg fun ℓ => mul_nonneg (Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le)) ENNReal.toReal_nonneg
  have hmgAux := logBd161 (Fintype.card ι + Fintype.card κ)
  rw [hmapAux, Fintype.card_sum] at cut
  push_cast at hmgAux cut
  linarith
end Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperatorsTheory
end
end

section -- P.M26499
open scoped ENNReal
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperatorsTheory.VolumePositivity
open APF NumberField Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod
namespace PrimesMatrixCond_7
/-- 证明 matZ R (t - t') = matZ R t - matZ R t'。 -/ theorem subEq_48 (R : Type) [CommRing R] {ι κ : Type} (t t' : Matrix κ ι ℤ) :
    matZ R (t - t') = matZ R t - matZ R t' := Matrix.map_sub _ Int.cast_sub _ _
/-- 给出 A.B.grpOver ℓ S 的上界。 -/ theorem grpOverLeSubmodSystem (grpOver : PrimesMatrixCond_3) (A : SmMask) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ]
    {t t' : Matrix κ ι ℤ} {S : A.M.Sub ι}
    (h : S ≤ SMS.Sub.comap (matZ A.F t - matZ A.F t') (⊥ : A.M.Sub κ)) : A.B.grpOver ℓ S ≤ SMS.Sub.comap (t - t') ⊥ := by
  rw [← subEq_48] at h
  have hkerAux := (grpOver A ℓ (t - t') S).2.2.1
  rw [inf_eq_left.2 h] at hkerAux
  rw [hkerAux]
  exact inf_le_right
end PrimesMatrixCond_7
/-- 改写后证明条件 PrimesMatrixCond_7。 -/ theorem grpOver_4 (grpOver : PrimesMatrixCond_3) : PrimesMatrixCond_7 := by
  intro A ℓ ι κ _ _ t t' S h
  rw [NumFieldPrimesPlaceDegData.localReal, NumFieldPrimesPlaceDegData.localReal, MatCalculus.coeCongrEq h,
    MatCalculus.coeCongrEq (PrimesMatrixCond_7.grpOverLeSubmodSystem grpOver A ℓ h)]
end Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperatorsTheory.VolumePositivity
end
end

section -- P.M24254
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperatorsTheory.VolumePositivity
open APF NumberField Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod SMS SMS.Sub
/-- 利用外延性证明条件 PrimesMatrixCond_8。 -/ theorem castRingHomMatrix (grpOver : PrimesMatrixCond_3) : PrimesMatrixCond_8 := by
  intro A ℓ ι κ _ _ _ t s S h
  classical
  have hc : matZ A.F s * matZ A.F t = 1 := by
    change s.map (Int.castRingHom A.F) * t.map (Int.castRingHom A.F) = 1
    rw [← Matrix.map_mul, h]
    exact Matrix.map_one _ Int.cast_zero Int.cast_one
  have e : 1 - matZ A.F t * matZ A.F s = matZ A.F (1 - t * s) := by
    ext i j
    simp [matZ, Matrix.mul_apply, Matrix.one_apply]
  have himgAux : S.map (matZ A.F t) = (⊤ ⊓ S.comap (matZ A.F s)) ⊓ Sub.comap (matZ A.F (1 - t * s)) ⊥ := by
    rw [comapSm13 hc, top_inf_eq, inf_comm, e]
  have hEq34 : A.B.grpOver ℓ (S.map (matZ A.F t)) ≤ (A.B.grpOver ℓ S).map t := by
    rw [himgAux, (grpOver A ℓ (1 - t * s) _).2.2.1, A.B.grpOverE, comapSm13 h]
    exact le_inf inf_le_right (inf_le_left.trans inf_le_right)
  exact (A.natNeEval2 ℓ).T.rel_eq_zero_of_le hEq34
end Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperatorsTheory.VolumePositivity
end
end

section -- P.M19703
end

section -- P.M19605
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperatorsTheory
open APF Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod
/-- 用线性估计证明条件 SubDegCond_2。 -/ theorem submodSystemSub_10 : SubDegCond_2 := by
  intro A S
  rw [SMS.Sub.sId2 S ⊥]
  have hsum : A.dg.deg (⊥ : A.M.Sub (Unit ⊕ Fin 0)) = A.dg.deg (⊥ : A.M.Sub Unit) + A.dg.deg (⊥ : A.M.Sub (Fin 0)) := by
    rw [← A.dg.dirSubmodules ⊥ ⊥ (SMS.GeneratedBy.bot _) (SMS.GeneratedBy.bot _), SMS.Sub.subEqBot12]
  have perm11 : A.dg.deg (⊥ : A.M.Sub (Unit ⊕ Fin 0)) = A.dg.deg (⊥ : A.M.Sub Unit) := by
    rw [← A.dg.reindex (Equiv.sumEmpty Unit (Fin 0)).symm ⊥ (SMS.GeneratedBy.bot _), SMS.Sub.subEqBot2]
  linarith
end Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperatorsTheory
end
end
