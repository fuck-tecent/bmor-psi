import Conjectures.Goldbach.AlreadFieldsDiscriminant.CAT0Ultralimits
import Conjectures.Goldbach.AlreadFieldsDiscriminant.AllDegreesAbcConstants

/-!
数域 abc 不等式，判别式项与次数项的分离。
原作 Copyright 2026 Levent Alpöge，与匿名合作者及 Claude 合作。
可读版 Copyright 2026 Andrew V. Sutherland。
https://github.com/AndrewVSutherland/alpoge-anon-claude
按 Apache License 2.0 授权，按原样提供，不附任何明示或暗示的担保。
许可全文 https://www.apache.org/licenses/LICENSE-2.0
声明 https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/main/NOTICE
Mathlib 另按 Apache License 2.0 授权。
移植至 4.36.0，沿用有理数证明中的公共结构，改写记号和实例，并补充中文说明。
原文件位于 Arithmetic/project-13/src 下，各节前的编号对应原路径。
-/

/- P.M42501 -/
/- 研究高度估计所需的辅助条件。 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
universe u
namespace L2F
variable {L : Type*} [CRL L]
open RMA
/-- 改写后证明所需的P存在。 -/
private theorem DegBot.degBoundAux_8 {deg : L → EReal} (hd : DegBot deg) : ∃ P : Sublattice L, (∀ S, S ∈ P ↔ deg S ≠ ⊥) ∧
    ∀ a ∈ P, ∀ b ∈ P, (deg a).toReal + (deg b).toReal ≤ (deg (a ⊔ b)).toReal + (deg (a ⊓ b)).toReal := by
  have fin : ∀ a b, deg a ≠ ⊥ → deg b ≠ ⊥ → deg (a ⊔ b) ≠ ⊥ ∧ deg (a ⊓ b) ≠ ⊥ := fun a b ha hb =>
    EReal.add_ne_bot_iff.1 (ne_bot_of_le_ne_bot (EReal.add_ne_bot_iff.2 ⟨ha, hb⟩) (hd.sup a b))
  refine ⟨⟨{S | deg S ≠ ⊥}, fun a ha b hb => (fin a b ha hb).1, fun a ha b hb => (fin a b ha hb).2⟩,
    fun _ => .rfl, fun a ha b hb => ?_⟩
  have := hd.sup a b
  rw [← EReal.coe_toReal (hd.ne_top a) ha, ← EReal.coe_toReal (hd.ne_top b) hb,
    ← EReal.coe_toReal (hd.ne_top _) (fin a b ha hb).1, ← EReal.coe_toReal (hd.ne_top _) (fin a b ha hb).2] at this
  exact_mod_cast this
/-- 用反证法证明EReal的上界。 -/
private theorem DegBot.eLeDeg {deg : L → EReal} (hd : DegBot deg) {T : L} {c : ℝ}
    (h : ∀ ε > 0, ∃ S, RLat.rkDist S T < ε ∧ ((c - ε : ℝ) : EReal) < deg S) : (c : EReal) ≤ deg T := by
  let _ := RLat.metSpace (L := L)
  by_contra! lt
  obtain ⟨c', h₁, h₂⟩ := EReal.lt_iff_exists_real_btwn.1 lt
  obtain ⟨δ, hδ, opTgt⟩ := Metric.eventually_nhds_iff.1 (hd.existsIdealWellFoundedGt T c' h₁)
  obtain ⟨S, h₃, h₄⟩ := h (min δ (c - c')) (lt_min hδ (sub_pos.2 (EReal.coe_lt_coe_iff.1 h₂)))
  have := EReal.coe_lt_coe_iff.1 (h₄.trans (opTgt (h₃.trans_le (min_le_left _ _))))
  linarith [min_le_right δ (c - c')]
/-- 改写后证明所需的h存在。 -/
theorem DegBot.degBoundAux_10 {deg : L → EReal} (hd : DegBot deg) (B : ℝ) (hB : ∀ x : L2F L, (Set.range x.step).Finite →
    (∀ a, deg (x.step a) ≠ ⊥) → integratedDeg (fun S => (deg S).toReal) x ≤ B * radius x) :
    ∃ h : L2F L, DegMat deg h ∧ radius h ≤ |B| := by
  obtain ⟨P, mem, sup⟩ := hd.degBoundAux_8
  have coe : ∀ S ∈ P, ((deg S).toReal : EReal) = deg S := fun S hS => EReal.coe_toReal (hd.ne_top S) ((mem S).1 hS)
  have hB' : ∀ x : L2F L, (Set.range x.step).Finite → (∀ a, x.step a ∈ P) →
      integratedDeg (fun S => (deg S).toReal) x ≤ B * radius x := fun x hx hx' => hB x hx fun a => (mem _).1 (hx' a)
  have bot : ⊥ ∈ P := (mem _).2 (by simp [hd.bot])
  have top : ⊤ ∈ P := (mem _).2 hd.top
  have h0 : (deg ⊥).toReal = 0 := by simp [hd.bot]
  have real : ValBotLiminfLe.SublatticeBotMemTopMemIioData P fun S => (deg S).toReal := by
    refine ⟨bot, top, h0, sup, fun T c opTgt => ?_, |B| * √(totalRank L), fun S hS => ?_⟩
    · have le : (c : EReal) ≤ deg T := hd.eLeDeg fun ε hε =>
        let ⟨S, hS, h₁, h₂⟩ := opTgt ε hε
        ⟨S, h₁, (EReal.coe_lt_coe_iff.2 h₂).trans_eq (coe S hS)⟩
      have hT : T ∈ P := (mem T).2 (ne_bot_of_le_ne_bot (EReal.coe_ne_bot c) le)
      exact ⟨hT, EReal.coe_le_coe_iff.1 (le.trans_eq (coe T hT).symm)⟩
    · exact (ValBotLiminfLe.mulBoundAux_101 h0 bot top hB' hS).trans (mul_le_mul (le_abs_self B)
        (Real.sqrt_le_sqrt (leTopNonnegLe S)) (Real.sqrt_nonneg _) (abs_nonneg B))
  obtain ⟨h, le, eq, norm⟩ := real.filterEqLim hB'
  refine ⟨h, ⟨fun S => ?_, fun a => by rw [← (eq a).2, coe _ (eq a).1]⟩, norm⟩
  rcases eq_or_ne (deg S) ⊥ with e | e
  · rw [e]; exact bot_le
  · exact (coe S ((mem S).2 e)).ge.trans (EReal.coe_le_coe_iff.2 (le S ((mem S).2 e)))
/-- 用归纳法证明属于EReal。 -/
private theorem eRealEqSum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ∑ i ∈ s, (f i : EReal) = (∑ i ∈ s, f i : ℝ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, ih, EReal.coe_add]
/-- 改写后证明所需的h存在。 -/
theorem degBoundAux_10 (deg : L → EReal) (h0 : deg ⊥ = 0) (h1 : deg ⊤ ≠ ⊥) (hT : ∀ a, deg a ≠ ⊤)
    (sup : ∀ a b, deg a + deg b ≤ deg (a ⊔ b) + deg (a ⊓ b))
    (existsIdealWellFoundedGt : @UpperSemicontinuous L _ (RLat.metSpace (L := L)).toUniformSpace.toTopologicalSpace _ deg)
    (B : ℝ) (hB : ∀ (n : ℕ) (S : Fin n → L) (w : Fin n → ℝ≥0) (c : ℝ≥0) (x : L2F L), Antitone S →
      (∀ z, cPair z x = ∑ i, w i * cPair z (ofLatEl (S i)) - c * z.mom1) →
      ∑ i, ((w i : ℝ) : EReal) * deg (S i) - ((c : ℝ) : EReal) * deg ⊤ ≤ (B * radius x : ℝ)) :
    ∃ h : L2F L, DegMat deg h := by
  refine (DegBot.degBoundAux_10 ⟨h0, h1, hT, sup, existsIdealWellFoundedGt⟩ B fun x fin hx => ?_).imp fun _ => And.left
  obtain ⟨n, β, hβ, top, chain⟩ := strictEqStep fin
  let w : Fin (n + 1) → ℝ≥0 := Fin.cons (β 0).toNNReal fun i => (β i.succ - β i.castSucc).toNNReal
  have sum : ∀ f : L → ℝ, f ⊥ = 0 →
      integratedDeg f x = ∑ i, w i * f (x.step (β i)) - (-β 0).toNNReal * f ⊤ := fun f hf => by
    rw [ValBotLiminfLe.succEq_4 hβ top chain fin hf, Fin.sum_univ_succ, top]
    simp only [w, Fin.cons_zero, Fin.cons_succ, Real.coe_toNNReal',
      fun i : Fin n => max_eq_left (sub_nonneg.2 (hβ i.castSucc_lt_succ).le)]
    linear_combination -f ⊤ * max_zero_sub_max_neg_zero_eq_self (β 0)
  have key := hB (n + 1) (fun i => x.step (β i)) w (-β 0).toNNReal x (x.anti.comp_monotone hβ.monotone) fun z => by
    rw [matE, degTopGt, sum _ (ValBotLiminfLe.matEqZero16 z), top3]
    simp only [matE z]
  rw [sum _ (by simp [h0]), ← EReal.coe_le_coe_iff]
  refine le_of_eq_of_le ?_ key
  rw [EReal.coe_sub, ← eRealEqSum, EReal.coe_mul, EReal.coe_toReal (hT _) h1]
  exact congrArg (· - _) (Finset.sum_congr rfl fun i _ => by rw [EReal.coe_mul, EReal.coe_toReal (hT _) (hx _)])
variable {deg totalDegreeLeMul : L → EReal} {h h' : L2F L}
end L2F
end APF
end
end

/- P.M96917 -/
/- 研究高度估计所需的辅助条件。 -/
section
open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.AemeasurableFst
universe u
open RMA L2F
section One
variable {L : Type*} [CRL L]
/-- 由线性关系推出距离的上界。 -/
theorem distLeMul_22 (x : L2F L) (c d : ℝ) : dist (x.shift c) (x.shift d) ≤ |c - d| * √(totalRank L) :=
  distLeMul4 (abs_nonneg _) (fun a => x.anti (by linarith [le_abs_self (c - d)]))
    fun a => x.anti (by linarith [neg_abs_le (c - d)])
end One
variable {I : Type} {𝒰 : Ultrafilter I} {L : I → Type u} [∀ i, CRL (L i)] {N : Type u} [CRL N]
  {U : CRL.UFProd 𝒰 L N} {x y : ∀ i, L2F (L i)} {z w : L2F N}
namespace StepIci
/-- 化简后证明StepIci。 -/
theorem shift (hx : StepIci U x z) {c : I → ℝ} {γ : ℝ} (hc : Tendsto c 𝒰 (𝓝 γ)) :
    StepIci U (fun i => (x i).shift (c i)) (z.shift γ) := by
  have fixed : StepIci U (fun i => (x i).shift γ) (z.shift γ) := by
    simpa only [constEqAbs] using hx.box (const U γ)
  refine fixed.evalBd4 (squeeze_zero (fun _ => dist_nonneg) (fun i => distLeMul_22 _ _ _) ?_)
  simpa only [sub_self, abs_zero, zero_mul] using (hc.const_sub γ).abs.mul U.tendstoGtLam4.sqrt
end StepIci
end APF.AemeasurableFst
end
end

/- P.M33755 -/
/- 研究高度估计所需的辅助条件。 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
universe u
open RMA
variable {I : Type} {𝒰 : Ultrafilter I} {L : I → Type u} [∀ i, CRL (L i)] {N : Type u} [CRL N]
namespace CRL.UFProd
variable (U : CRL.UFProd 𝒰 L N)
variable {x y : ∀ i, L2F (L i)}
/-- 由U.stepEqIio推出StepIci。 -/
private theorem lamGtIsomorphic (h : L2F.FilterDist 𝒰 x) : AemeasurableFst.StepIci U x (U.mvPIffHyperfilter x) := ⟨h, U.stepEqIio h⟩
/-- 由h.lamGt推出L2F.FilterDist等条件同时成立。 -/
private theorem limsupReal {z : L2F N} (h : AemeasurableFst.StepIci U x z) : L2F.FilterDist 𝒰 x ∧ U.mvPIffHyperfilter x = z := ⟨h.lamGt, (U.lamGtIsomorphic h.lamGt).isomorphicA h⟩
/-- 改写后证明L2F.FilterDist。 -/
theorem lowInt (A : ℝ≥0) (h : ∀ᶠ i in (𝒰 : Filter I), (x i).truncate A = x i) : L2F.FilterDist 𝒰 x :=
  fun _ hε => ⟨A, h.mono fun _ e => by rw [e, dist_self]; exact hε.le⟩
/-- 由U.limsupReal推出L2F.FilterDist等条件同时成立。 -/
theorem natAbsEq_18 (hx : L2F.FilterDist 𝒰 x) {c : I → ℝ} {γ : ℝ} (hc : Tendsto c 𝒰 (𝓝 γ)) :
    L2F.FilterDist 𝒰 (fun i => (x i).shift (c i)) ∧
      U.mvPIffHyperfilter (fun i => (x i).shift (c i)) = (U.mvPIffHyperfilter x).shift γ := U.limsupReal ((U.lamGtIsomorphic hx).shift hc)
end CRL.UFProd
end APF
namespace APF.L2F.FilterDist
export APF.CRL.UFProd (lowInt)
end APF.L2F.FilterDist
end
end

/- P.M93406 -/
/- 研究高度估计所需的辅助条件。 -/
section
open Filter Topology
open scoped ENNReal
noncomputable section
namespace APF.ZeroNeTopSupMem
open SMS SMS.Sub CSys
variable {T : CSys} {ι κ : Type} [Fintype ι] [Fintype κ] {S S' X Y : T.toSMS.Sub ι} {n : T.toSMS.Sub Unit}
/-- 由线性关系推出该量非负。 -/
theorem valueNonneg_80 {φ : ℝ} (h : T.scale φ T.o ≤ T.scale (-φ) T.o) : 0 ≤ φ := by
  have := (T.toLatSys.strictGtInt Unit).monotone
    (show (⟨_, hSTendstoMem φ smsSubMem2⟩ : T.L Unit) ≤ ⟨_, hSTendstoMem (-φ) smsSubMem2⟩ from h)
  simp only [intE6 _ smsSubMem2, Fintype.card_unit, Nat.cast_one] at this
  linarith
/-- 整理多项式得T.rel的上界。 -/
theorem relLeENNReal_6 (hS : T.IsPure S) (hS' : T.IsPure S') (h : S ≤ S') {φ : ℝ} (hφ : 0 ≤ φ)
    (hn : T.scale φ T.o ≤ n) : T.rel (T.scale (-φ) S') (n.pow ι) ≤
      ENNReal.ofReal (2 * φ * (T.locRank S' - T.locRank S)) + T.rel (T.scale (-φ) S) (n.pow ι) := by
  have ho : T.scale φ (T.o.pow ι) ≤ n.pow ι := by
    rw [univSupEq _ (T.L_le_C _ smsSubMem2)]
    exact relLe hn
  refine (T.relBd2 _ (T.scale (-φ) S ⊔ n.pow ι) _).trans (add_le_add ?_ (T.relE _ _).le)
  have hw := hS'.relLeReal2 hS (by positivity : 0 ≤ 2 * φ)
  rw [inf_eq_right.2 h, subA, ← relEqReal (-φ) hS'.1 ((T.C ι).sup_mem hS.1 (T.scaleC _ _ hSSIdMem)),
    supMemHSEq _ hS.1 (T.scaleC _ _ hSSIdMem), ← CSys.singleEqMul _ _ hSSIdMem, show -φ + 2 * φ = φ by ring] at hw
  exact (T.relBd _ (sup_le_sup_left ho _)).trans hw
end APF.ZeroNeTopSupMem
end
end

/- P.M88024 -/
/- 研究高度估计所需的辅助条件。 -/
section
open MeasureTheory Filter Topology Set
open scoped ENNReal
noncomputable section
namespace APF.ZeroNeTopSupMem
open SMS SMS.Sub CSys
variable {T : CSys} {n : T.toSMS.Sub Unit}
variable {A A' B B' : T.toSMS.Sub Unit}
/-- 分情形证明距离的上界。 -/
theorem oneLeCard (x x' : T.toLatSys.X) {φ : ℝ} (h₁ : T.scale φ T.o ≤ x.pt.1) (h₂ : x.pt.1 ≤ T.scale (-φ) T.o)
    (h₁' : T.scale φ T.o ≤ x'.pt.1) (h₂' : x'.pt.1 ≤ T.scale (-φ) T.o) :
    dist x x' ^ 2 ≤ 4 * φ * ((T.rel x.pt.1 x'.pt.1).toReal + (T.rel x'.pt.1 x.pt.1).toReal) := by
  have hφ := valueNonneg_80 (h₁.trans h₂)
  set c := (T.rel x.pt.1 x'.pt.1).toReal + (T.rel x'.pt.1 x.pt.1).toReal with hc
  have hpos : ∀ r, 0 ≤ drop x.pt.1 x'.pt.1 r + drop x'.pt.1 x.pt.1 r := fun r =>
    (add_nonneg) (dropNonneg _ _ r) (dropNonneg _ _ r)
  have hle : ∫ r in Ioi (0 : ℝ), (drop x.pt.1 x'.pt.1 r + drop x'.pt.1 x.pt.1 r) ≤
      ∫ r in Ioi (0 : ℝ), (Iic (2 * φ)).indicator (fun _ => c) r := by
    refine integral_mono_of_nonneg (.of_forall hpos) ?_ ?_
    · rw [integrable_indicator_iff measurableSet_Iic, IntegrableOn, Measure.restrict_restrict measurableSet_Iic,
        Iic_inter_Ioi]
      exact integrableOn_const measure_Ioc_lt_top.ne
    · refine (ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun r hr => ?_)
      by_cases hr' : r ≤ 2 * φ
      · rw [indicator_of_mem (mem_Iic.2 hr'), hc, ← dropEqRel x'.pt.2, ← dropEqRel x.pt.2]
        exact add_le_add (antitoneDrop x.pt.2 x'.pt.2 (le_of_lt hr)) (antitoneDrop x'.pt.2 x.pt.2 (le_of_lt hr))
      · have rAux_3 : φ + φ ≤ r := by linarith [not_le.1 hr']
        simp only [indicator_of_notMem  (show r ∉ Iic (2 * φ) from hr'), dropEqZero x'.pt.2 h₂ h₁' rAux_3,
          dropEqZero x.pt.2 h₂' h₁         rAux_3, add_zero, le_refl]
  rw [integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic, Iic_inter_Ioi,
    setIntegral_const, Real.volume_real_Ioc_of_le (by positivity), smul_eq_mul] at hle
  rw [dist11, Real.sq_sqrt (mul_nonneg zero_le_two (integral_nonneg hpos))]
  linarith
end APF.ZeroNeTopSupMem
end
end

/- P.M58991 -/
/- 研究高度估计所需的辅助条件。 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0 ZeroNeTopSupMem
namespace CSys
variable (T : CSys) {ι κ : Type} [Fintype ι] [Fintype κ]
variable {T} {S S' : T.toSMS.Sub ι} {n n' : T.toSMS.Sub Unit}
/-- 由线性关系推出差的上界。 -/
theorem subLeMul_2 (hS : T.IsPure S) (hS' : T.IsPure S') (h : S ≤ S') (hn : n ∈ T.L Unit) {φ : ℝ}
    (hb : T.BddDegA n φ) : |T.limTop2 S' n - T.limTop2 S n| ≤ φ * (T.locRank S' - T.locRank S) := by
  have hφ := valueNonneg_80 (hb.1.trans hb.2)
  have h₁ : (T.rel (T.scale (-φ) S) (n.pow ι)).toReal ≤ (T.rel (T.scale (-φ) S') (n.pow ι)).toReal :=
    ENNReal.toReal_mono (relNe14 hS' hn _) (T.relBd3 ((monotoneA _ hS.1 hS'.1).2 h) _)
  have h₂ := ENNReal.toReal_le_add (relLeENNReal_6 hS hS' h hφ hb.1) ENNReal.ofReal_ne_top
    (relNe14 hS hn _)
  rw [ENNReal.toReal_ofReal (mul_nonneg (by positivity) (sub_nonneg.2 (hSLe hS' h)))] at h₂
  rw [comapNeE hS hn hb.2, comapNeE hS' hn hb.2, comapNeEqRel3 hS hn, comapNeEqRel3 hS' hn, abs_le]
  constructor <;> linarith
/-- 由oneLeCard推出距离的上界。 -/
theorem distLeRel (x x' : T.toLatSys.X) {φ : ℝ} (h : T.BddDegA x.pt.1 φ) (h' : T.BddDegA x'.pt.1 φ) :
    dist x x' ^ 2 ≤ 4 * φ * ((T.rel x.pt.1 x'.pt.1).toReal + (T.rel x'.pt.1 x.pt.1).toReal) :=
  oneLeCard x x' h.1 h.2 h'.1 h'.2
end CSys
end APF
end
end

/- P.M21712 -/
/- 研究高度估计所需的辅助条件。 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
universe u
namespace CSys
namespace Action
variable {T : CSys} {Γ : Type} [Group Γ] (a : T.Action Γ) {ι κ : Type} [Fintype ι] [Fintype κ]
  {S S' : T.Sub ι}
/-- 用外延性验证所需的mv存在。 -/
theorem existsToFunInvFun : ∃ mv : Γ →* (T.X ≃ᵢ T.X), ∀ g n, mv g n = a.shiftBdSubty g n := by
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

/- P.M09174 -/
/- 研究高度估计所需的辅助条件。 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
/-- 由定义得所需的n存在。 -/
theorem RLat.subStrictBound_5 {L : Type*} [Lattice L] [RLat L] {D : Set L} {x : L}
    (dir : DirectedOn (· ≤ ·) D) (ne : D.Nonempty) (h : IsLUB D x) {ε : ℝ} (hε : 0 < ε) :
    ∃ n ∈ D, val x - val n < ε := by
  obtain ⟨b, hb, hvAux⟩ := RLat.exIsLUB dir ne
    ⟨val x, Set.forall_mem_image.2 fun a ha => RLat.strictMonotoneLe (h.1 ha)⟩
  obtain rfl : b = x := hb.unique h
  obtain ⟨_, ⟨n, hn, rfl⟩, lt, -⟩ := hvAux.exists_between (sub_lt_self _ hε)
  exact ⟨n, hn, sub_lt_comm.1 lt⟩
namespace CSys
variable {T : CSys}
/-- 汇集mem、bdd等数据。 -/
structure DerMid (T : CSys) (P : Set (T.Sub Unit)) : Prop where
  mem : ∀ n ∈ P, n ∈ T.L Unit
  bdd : ∀ n ∈ P, ∃ φ, T.BddDegA n φ
  sup : ∀ n ∈ P, ∀ n' ∈ P, n ⊔ n' ∈ P
  inf : ∀ n ∈ P, ∀ n' ∈ P, n ⊓ n' ∈ P
  scale : ∀ n ∈ P, ∀ ϑ, T.scale ϑ n ∈ P
  ne : P.Nonempty
/-- 由nId推出属于T.L。 -/
theorem nMem : T.o ∈ T.L Unit := nId T.o ▸ T.pow_mem Unit
/-- 由T.L_le_C推出属于T.C。 -/
theorem lubMem : T.o ∈ T.C Unit := T.L_le_C Unit nMem
/-- 由subNonnegLe推出T.BddDegA。 -/
theorem BddDegA.mono {n : T.Sub Unit} {φ φ' : ℝ} (h : T.BddDegA n φ) (le : φ ≤ φ') : T.BddDegA n φ' :=
  ⟨(subNonnegLe le lubMem).trans h.1, h.2.trans (subNonnegLe (neg_le_neg le) lubMem)⟩
/-- 改写后证明T.rel恒等式。 -/
theorem relEqIntegralEq {ι : Type} [Fintype ι] {S S' : T.Sub ι} (hS : S ∈ T.L ι) (hS' : S' ∈ T.L ι)
    (h : S' ≤ S) : (T.rel S S').toReal = T.toLatSys.logIdx S - T.toLatSys.logIdx S' := by
  rw [← comapNeEqInt hS hS', comapNe, T.rel_eq_zero_of_le h, ENNReal.toReal_zero, sub_zero]
/-- 改写后证明x.shift恒等式。 -/
theorem shiftE2 (s : ℝ) (x : T.X) : (x.shift s).pt.1 = T.scale (-s) x.pt.1 := by
  rw [T.scale_eq_shift_neg, neg_neg]
  rfl
namespace DerMid
variable {P : Set (T.Sub Unit)} (h : T.DerMid P)
include h
/-- 改写后证明属于closure。 -/
theorem xIndep {x : T.X} {φ : ℝ} (hφ : x.pt.1 ≤ T.scale (-φ) T.o) (ne : ∃ n ∈ P, n ≤ x.pt.1)
    (lub : ∀ b : T.L Unit, (∀ n ∈ P, n ≤ x.pt.1 → n ≤ b.1) → x.pt ≤ b) :
    x ∈ closure {x : T.X | x.pt.1 ∈ P} := by
  obtain ⟨n₀, h₀, hLe_70⟩ := ne
  obtain ⟨φ₀, hφ₀⟩ := h.bdd n₀ h₀
  obtain ⟨ψ, hLub, hψ, hEvalEqZero_2⟩ : ∃ ψ, 0 < ψ ∧ φ ≤ ψ ∧ φ₀ ≤ ψ :=
    ⟨max (max φ φ₀) 1, lt_max_of_lt_right one_pos, by simp, by simp⟩
  have bdd : ∀ n, n₀ ≤ n → n ≤ x.pt.1 → T.BddDegA n ψ := fun n h₁ h₂ =>
    ⟨(subNonnegLe hEvalEqZero_2 lubMem).trans (hφ₀.1.trans h₁), (h₂.trans hφ).trans (subNonnegLe (neg_le_neg hψ) lubMem)⟩
  let D : Set (T.L Unit) := {n | n.1 ∈ P ∧ n₀ ≤ n.1 ∧ n.1 ≤ x.pt.1}
  have dir : DirectedOn (· ≤ ·) D := fun a ha b hb =>
    ⟨a ⊔ b, ⟨h.sup _ ha.1 _ hb.1, ha.2.1.trans (le_sup_left : a.1 ≤ a.1 ⊔ b.1), sup_le ha.2.2 hb.2.2⟩,
      le_sup_left, le_sup_right⟩
  have isLUB : IsLUB D x.pt := by
    refine ⟨fun a ha => ha.2.2, fun b hb => lub b fun n hn le => ?_⟩
    have mem : (⟨n ⊔ n₀, h.mem _ (h.sup _ hn _ h₀)⟩ : T.L Unit) ∈ D := ⟨h.sup _ hn _ h₀, le_sup_right, sup_le le hLe_70⟩
    exact (le_sup_left : n ≤ n ⊔ n₀).trans (hb mem)
  have neZeroAux_7 : D.Nonempty := ⟨⟨n₀, h.mem _ h₀⟩, h₀, le_rfl, hLe_70⟩
  refine Metric.mem_closure_iff.2 fun ε hε => ?_
  obtain ⟨n, ⟨hn, low, up⟩, lt⟩ :=
    RLat.subStrictBound_5 dir neZeroAux_7 isLUB (by positivity : 0 < ε ^ 2 / (4 * ψ))
  obtain ⟨x', hx'⟩ := mvPId10 n.2 (bdd _ low up)
  rw [← hx'] at hn low up
  refine ⟨x', hn, lt_of_pow_lt_pow_left₀ 2 hε.le ?_⟩
  refine (distLeRel x x' (bdd _ hLe_70 le_rfl) (bdd _ low up)).trans_lt ?_
  rw [T.rel_eq_zero_of_le up, relEqIntegralEq x.pt.2 x'.pt.2 up, ENNReal.toReal_zero, add_zero,
    ← lt_div_iff₀' (by positivity), hx']
  exact lt
/-- 化简后证明属于closure。 -/
theorem closureMembership_4 {x x' : T.X} (hx : x.pt.1 ∈ P) (hx' : x'.pt.1 ∈ P) {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    geodesicPt x x' τ ∈ closure {x : T.X | x.pt.1 ∈ P} := by
  obtain ⟨φ, hφ⟩ := h.bdd _ hx
  obtain ⟨φ', hφ'⟩ := h.bdd _ hx'
  have lub := L2Pt.isLUBGtShift x x' hτ
  have mem : ∀ s : ℝ, (ShiftLat.shift (τ * s) x.pt ⊓ ShiftLat.shift (-(1 - τ) * s) x'.pt).1 ∈ P := fun s =>
    h.inf _ (shiftE2 (τ * s) x ▸ h.scale _ hx _) _ (shiftE2 (-(1 - τ) * s) x' ▸ h.scale _ hx' _)
  refine h.xIndep (φ := max φ φ') ?_ ⟨_, mem 0, lub.1 ⟨0, rfl⟩⟩ fun b hb => lub.2 ?_
  · refine @lub.2 ⟨_, hSTendstoMem _ nMem⟩ ?_
    rintro _ ⟨s, rfl⟩
    rcases le_total s 0 with hs | hs
    · have := x.monotoneGtShift (mul_nonpos_of_nonneg_of_nonpos hτ.1 hs)
      simp only [ShiftLat.shiftEqA] at this
      exact (inf_le_left.trans this).trans (hφ.mono (le_max_left _ _)).2
    · have := x'.monotoneGtShift (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sub_nonneg.2 hτ.2)) hs)
      simp only [ShiftLat.shiftEqA] at this
      exact (inf_le_right.trans this).trans (hφ'.mono (le_max_right _ _)).2
  · rintro _ ⟨s, rfl⟩
    exact hb _ (mem s) (lub.1 ⟨s, rfl⟩)
/-- 由hx推出ClNonemp。 -/
theorem closureMembership_2 : ClNonemp (closure {x : T.X | x.pt.1 ∈ P}) := by
  refine ⟨isClosed_closure, ?_, ?_⟩
  · intro x hx x' hx' τ hτ
    obtain ⟨a, ha, hMemClosureIffSeqLimit_3⟩ := mem_closure_iff_seq_limit.1 hx
    obtain ⟨a', ha', hHaMemClosureIffSeqLimit⟩ := mem_closure_iff_seq_limit.1 hx'
    exact isClosed_closure.mem_of_tendsto (tendstoGt7 hMemClosureIffSeqLimit_3 hHaMemClosureIffSeqLimit tendsto_const_nhds (fun _ => hτ) hτ)
      (.of_forall fun i => h.closureMembership_4 (ha i) (ha' i) hτ)
  · obtain ⟨n, hn⟩ := h.ne
    obtain ⟨φ, hφ⟩ := h.bdd n hn
    obtain ⟨x, hx⟩ := mvPId10 (h.mem n hn) hφ
    exact ⟨x, subset_closure (hx ▸ hn :)⟩
/-- 改写后证明属于closure。 -/
theorem xMemClosure {x : T.X} (hx : x ∈ closure {x : T.X | x.pt.1 ∈ P}) (h0 : T.toLatSys.logIdx x.pt.1 = 0) :
    x ∈ closure {x' ∈ {x : T.X | x.pt.1 ∈ P} | T.toLatSys.logIdx x'.pt.1 = 0} := by
  obtain ⟨a, ha, lim⟩ := mem_closure_iff_seq_limit.1 hx
  have rank : ShiftLat.rank (T.L Unit) = 1 := Nat.cast_one
  have intE : Tendsto (fun i => (a i).intE) atTop (𝓝 0) := h0 ▸ (L2Pt.contInt.tendsto x).comp lim
  refine mem_closure_of_tendsto (f := fun i => (a i).shift (-(a i).intE)) (b := atTop) ?_ (.of_forall fun i => ⟨?_, ?_⟩)
  · refine lim.congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) (by simpa using intE.abs))
    refine (sq_le_sq₀ dist_nonneg (abs_nonneg _)).1 ?_
    rw [dist_comm, L2Pt.dist43, rank]
    simp
  · exact (shiftE2 _ _ ▸ h.scale _ (ha i) _ :)
  · change ((a i).shift (-(a i).intE)).intE = 0
    rw [L2Pt.int9, rank, mul_one, add_neg_cancel]
end DerMid
end CSys
end APF
end
end

/- P.M18843 -/
/- 研究高度估计所需的辅助条件。 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
universe u
namespace GeoPlace
variable {𝔏 : Type} [CRL 𝔏] (v : GeoPlace 𝔏)
/-- 逐点定义placeAux_4。 -/
def placeAux_4 (T : CSys) (hm : totalRank 𝔏 = 1) (grpOver : 𝔏 →o T.toSMS.Sub Unit)
    (pure : ∀ S, T.IsPure (grpOver S)) (hGrpOver4 : ∀ S, T.locRank (grpOver S) = val S) : GeoPlace 𝔏 where
  T := T
  totalRank_eq_one := hm
  realize := grpOver
  pure := pure
  rank_realize := hGrpOver4
  B := Set.univ
  closedConvex := ⟨isClosed_univ, fun _ _ _ _ _ _ => trivial, ⟨L2Pt.o, trivial⟩⟩
  realizeFiltration := (T.contGtOver hm grpOver pure hGrpOver4).choose
  realizeFiltration_mem _ := trivial
  continuous_realizeFiltration := (T.contGtOver hm grpOver pure hGrpOver4).choose_spec.1
  isLUB_realizeFilt := (T.contGtOver hm grpOver pure hGrpOver4).choose_spec.2
open CSys.ClCmp
/-- 组合各分量定义pre。 -/
private def pre : v.T.ClCmp 𝔏 := ⟨v.totalRank_eq_one, v.realize, v.pure, v.rank_realize⟩
/-- 由v.pre.subE2推出v.realize恒等式。 -/
theorem subE2 : v.realize ⊤ = v.T.o := v.pre.subE2
/-- 由v.pre.subEqBot推出v.realize恒等式。 -/
theorem subEqBot : v.realize ⊥ = ⊥ := v.pre.subEqBot
/-- 验证属于v.B。 -/
theorem intMem (y : L2F 𝔏) : v.isUnitIffEval y ∈ v.B := v.realizeFiltration_mem _
/-- 由eval24推出ClNonemp。 -/
theorem integralEqEq_5 : ClNonemp {n ∈ v.B | v.intE n = 0} :=
  v.closedConvex.eval24 (L2Pt.integralEqEq_5 ⟨L2Pt.o, v.intEqZero⟩) ⟨v.isUnitIffEval 0, v.intMem 0, v.intEq ▸ v.intEqZero⟩
end GeoPlace
end APF
end
end

/- P.M75980 -/
/- 研究高度估计所需的辅助条件。 -/
section
open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
namespace BinFm
variable {K : Type} [Field K] {M : FMS.{0} K}
section Ring
variable {A : Type} [CommRing A] {B : Type} [CommRing B]
end Ring
namespace Frobenius
variable (Λ : Frobenius K)
/-- 化简后证明ackMem为一。 -/
@[simp] theorem ackMembershipEqOne (f : ℕ) : (ackMem K).Q f = 1 := by simp [Q, ackMem]
end Frobenius
end BinFm
end APF
end
end

/- P.M86677 -/
/- 研究高度估计所需的辅助条件。 -/
section
open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
namespace BinFm
variable {K : Type} [Field K] {M : FMS.{0} K}
section Ring
variable {A : Type} [CommRing A] {B : Type} [CommRing B]
end Ring
namespace Frobenius
variable (Λ : Frobenius K)
/-- 由定义得ackMem恒等式。 -/
@[simp] theorem ackMembershipEqS (f : ℕ) (s : OnePoint K) : (ackMem K).down f s = s := by
  cases s with
  | infty => rfl
  | coe a => exact congrArg _ (Function.iterate_fixed rfl f)
end Frobenius
end BinFm
end APF
end
end

/- P.M50673 -/
/- 构造带有素数处作用的算术高斯几何。 -/
section
open scoped ENNReal
noncomputable section
namespace APF.EvalNeZero
open SMS SMS.Sub
variable (A : AGG) {ι κ : Type} [Fintype ι] [Fintype κ] (ℓ : Nat.Primes)
/-- 改写后证明交恒等式。 -/
theorem comapSubmEqBot_9 [DecidableEq ι] {q : ℤ} (hq : q ≠ 0) {X : (A.pl ℓ).T.toSMS.Sub ι} (hX : X ∈ (A.pl ℓ).T.C ι) :
    X ⊓ comap (q • (1 : Matrix ι ι ℤ)) ⊥ = ⊥ := by
  have hK := (A.pl ℓ).T.inf_comap_mem_C (q • (1 : Matrix ι ι ℤ)) X hX ⊥ ((A.pl ℓ).T.bot_mem' ι)
  refine le_bot_iff.1 ((iffStrictSub (padicValInt ℓ q) hK ((A.pl ℓ).T.bot_mem' ι)).1 ?_)
  rw [← A.map_smul_eq_scale_padicValInt ℓ _ hK q hq, subEqBot4]
  exact comapSmIff3.2 inf_le_right
/-- 改写后证明交恒等式。 -/
theorem comapSubmEqBot_6 {t : Matrix κ ι ℤ} (ht : Function.Injective t.mulVec) {X : (A.pl ℓ).T.toSMS.Sub ι}
    (hX : X ∈ (A.pl ℓ).T.C ι) : X ⊓ comap t ⊥ = ⊥ := by
  classical
  obtain ⟨s, q, hq, e⟩ := mulEqFactorial_2 ht
  refine le_bot_iff.1 ((inf_le_inf_left X ?_).trans (comapSubmEqBot_9 A ℓ hq hX).le)
  rw [← e, ← comapEqV]
  exact monotoneSetoid t bot_le
/-- 由A.pl推出A.pl恒等式。 -/
theorem relEq_60 {t : Matrix κ ι ℤ} (ht : Function.Injective t.mulVec) {X Y : (A.pl ℓ).T.toSMS.Sub ι}
    (hX : X ∈ (A.pl ℓ).T.C ι) (hY : Y ∈ (A.pl ℓ).T.C ι) :
    (A.pl ℓ).T.rel (X.map t) (Y.map t) = (A.pl ℓ).T.rel X Y :=
  (A.pl ℓ).T.rel31 t (comapSubmEqBot_6 A ℓ ht (((A.pl ℓ).T.C ι).sup_mem hX hY))
variable [DecidableEq ι]
/-- 改写后证明Function.Injective。 -/
theorem injectiveMulVec_5 {p : Matrix ι ι ℤ} (hp : p.det ≠ 0) : Function.Injective p.mulVec := fun v w h =>
  sub_eq_zero.1 (Matrix.eq_zero_of_mulVec_eq_zero hp (by rw [Matrix.mulVec_sub, h, sub_self]))
/-- 改写后证明A.pl恒等式。 -/
theorem relEq_35 {p : Matrix ι ι ℤ} (hp : p.det ≠ 0) {Y : (A.pl ℓ).T.toSMS.Sub ι} (hY : Y ∈ (A.pl ℓ).T.C ι)
    (h : Y ≤ (A.pl ℓ).T.o.pow ι) : (A.pl ℓ).T.rel ((A.pl ℓ).T.o.pow ι) (Y.map p) =
      (A.pl ℓ).T.rel ((A.pl ℓ).T.o.pow ι) (((A.pl ℓ).T.o.pow ι).map p) + (A.pl ℓ).T.rel ((A.pl ℓ).T.o.pow ι) Y := by
  rw [(A.pl ℓ).T.rel_add (monoE p h) (arMemLe p _),
    relEq_60 A ℓ (injectiveMulVec_5 hp) (hSSIdMem _) hY]
/-- 改写后证明A.pl恒等式。 -/
theorem relEqPadicValInt_2 {q : ℤ} (hq : q ≠ 0) : (A.pl ℓ).T.rel ((A.pl ℓ).T.o.pow Unit)
    (((A.pl ℓ).T.o.pow Unit).map (q • (1 : Matrix Unit Unit ℤ))) = (padicValInt ℓ q : ℕ) := by
  rw [A.map_smul_eq_scale_padicValInt ℓ _ (hSSIdMem _) q hq, relEqReal22 _ (Nat.cast_nonneg _)]
  simp
/-- 分情形证明pow恒等式。 -/
theorem matrixEq_650 {R : Type} [CommRing R] {M : SMS.{0} R} (U : M.Sub Unit) (i : ι) (q : R) :
    (pow ι U).map (Matrix.diagonal (Function.update 1 i q)) =
      pow ι U ⊓ ((pow Unit U).map (q • (1 : Matrix Unit Unit R))).comap (mat76 R fun _ => i) := by
  have hact : ∀ x : ι → M.W,
      arAct M.W (Matrix.diagonal (Function.update 1 i q)) x = Function.update x i (q • x i) := fun x => by
    funext k
    by_cases hk : k = i <;> simp [arEqSum, Matrix.diagonal_apply, hk]
  refine le_antisymm (le_inf (arMemLe _ _) ?_) ?_
  · rintro _ ⟨x, hx, rfl⟩
    refine ⟨fun _ => x i, evalSm3.2 fun _ => evalSm3.1 hx i, ?_⟩
    funext u
    simp [actE, arEqEval, arAct19, hact]
  · rintro y ⟨hy, z, hz, e⟩
    refine ⟨Function.update y i (z ()), evalSm3.2 fun k => ?_, ?_⟩
    · by_cases hk : k = i
      · simpa [hk] using evalSm3.1 hz ()
      · simpa [hk] using evalSm3.1 hy k
    · have := congrFun e ()
      simp only [actE, arEqEval, arAct19, Pi.smul_apply] at this
      simp [hact, this]
/-- 改写后证明A.pl恒等式。 -/
theorem relEqPadicValInt {p : Matrix ι ι ℤ} (hp : p.det ≠ 0) :
    (A.pl ℓ).T.rel ((A.pl ℓ).T.o.pow ι) (((A.pl ℓ).T.o.pow ι).map p) = (padicValInt ℓ p.det : ℕ) := by
  have := Fact.mk ℓ.2
  have hmul : ∀ a b : Matrix ι ι ℤ, a.det ≠ 0 →
      (A.pl ℓ).T.rel ((A.pl ℓ).T.o.pow ι) (((A.pl ℓ).T.o.pow ι).map (a * b)) =
        (A.pl ℓ).T.rel ((A.pl ℓ).T.o.pow ι) (((A.pl ℓ).T.o.pow ι).map a) +
          (A.pl ℓ).T.rel ((A.pl ℓ).T.o.pow ι) (((A.pl ℓ).T.o.pow ι).map b) := fun a b ha => by
    rw [← hIdL, relEq_35 A ℓ ha ((A.pl ℓ).T.map_mem_C b _ (hSSIdMem _)) (arMemLe b _)]
  refine hdiagDiagonal (fun p => (A.pl ℓ).T.rel ((A.pl ℓ).T.o.pow ι) (((A.pl ℓ).T.o.pow ι).map p) =
    (padicValInt ℓ p.det : ℕ)) ?_ (fun i q hq => ?_) (fun i j c hij => ?_) (fun a b ha hb h h' => ?_)
    (fun c a hc ha h h' => ?_) hp
  · simp [Sub.matEqS, MSys.relEqZero2]
  · have hsplit : mat76 ℤ (fun _ : Unit => i) * (mat76 ℤ fun _ : Unit => i).transpose = 1 :=
      matEqOne21 (Function.injective_of_subsingleton _)
    rw [matrixEq_650, MSys.rel_inf, ← MSys.rel6, powEqObj hsplit, relEqPadicValInt_2 A ℓ hq]
    simp [Finset.prod_update_of_mem]
  · have hinv : Matrix.transvection i j c * Matrix.transvection i j (-c) = 1 := by
      rw [Matrix.transvection_mul_transvection_same i j hij, add_neg_cancel, Matrix.transvection_zero]
    simp [powEqObj hinv, MSys.relEqZero2, Matrix.det_transvection_of_ne i j hij]
  · rw [hmul a b ha, h, h', Matrix.det_mul, padicValInt.mul ha hb, Nat.cast_add]
  · have hc' : (c • (1 : Matrix ι ι ℤ)).det ≠ 0 := by
      rw [Matrix.det_smul, Matrix.det_one, mul_one]
      exact pow_ne_zero _ hc
    rw [← one_mul a, ← smul_mul_assoc, hmul _ a hc', h, Matrix.det_mul, padicValInt.mul hc' ha, Nat.cast_add] at h'
    exact (ENNReal.add_right_inj (ENNReal.natCast_ne_top _)).1 h'
end APF.EvalNeZero
end
end

/- P.M78089 -/
/- 研究高度估计所需的辅助条件。 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
namespace AGG
variable {A : AGG} {ι κ : Type} [Fintype ι] [Fintype κ]
variable {y z : A.M.F}
/-- 用归纳法证明SMS.GeneratedBy。 -/
theorem atTopSubmSystem {S : A.M.Sub ι} (h : A.StepGen S) :
    ∀ᶠ I : Finset MAI in atTop, SMS.GeneratedBy (stepSubspsOn PathP.FSF A.F I) ι S := by
  induction h with
  | gen h =>
    obtain ⟨x, a, ⟨I, hx⟩, rfl⟩ := h
    filter_upwards [eventually_ge_atTop I] with I' hI' using .gen ⟨x, a, ⟨I, hx⟩, hx.elimFin hI', rfl⟩
  | bot ι => exact .of_forall fun _ => .bot ι
  | inf _ _ h h' => filter_upwards [h, h'] with I h h' using h.inf h'
  | sup _ _ h h' => filter_upwards [h, h'] with I h h' using h.sup h'
  | map t _ h => filter_upwards [h] with I h using h.map t
  | comap t _ h => filter_upwards [h] with I h using h.comap t
/-- 由定义得所需的I存在。 -/
theorem IsFinGenerated.exElimInrSr (h : A.IsFinGenerated y) :
    ∃ I : Finset MAI, ∀ I' ⊇ I, ∀ a, SMS.GeneratedBy (stepSubspsOn PathP.FSF A.F I') Unit (y.step a) := by
  have all : ∀ᶠ I : Finset MAI in atTop, ∀ S ∈ Set.range y.step, SMS.GeneratedBy (stepSubspsOn PathP.FSF A.F I) Unit S :=
    (eventually_all_finite h.1).2 (Set.forall_mem_range.2 fun a => atTopSubmSystem (h.2 a))
  obtain ⟨I, hI⟩ := eventually_atTop.1 all
  exact ⟨I, fun I' hI' a => hI I' hI' _ ⟨a, rfl⟩⟩
variable (P : Nat.Primes)
/-- 由定义得A.reduceFil恒等式。 -/
theorem resEq_24 (y : A.M.F) {δ : ℝ} (θ : ℝ) (hδ : 0 < δ) :
    A.reduceFil P (y.discretize δ θ hδ) = (A.reduceFil P y).discretize δ θ hδ := rfl
/-- 逐点验证A.reduceFil恒等式。 -/
theorem resEq_18 {x : PathP MAI} (h : x.FSF) : A.reduceFil P (A.F x) = (A.res P).F x :=
  L2F.ext (funext fun a => A.red_step_F P x a h)
end AGG
end APF
end
end

/- P.M69642 -/
/- 研究高度估计所需的辅助条件。 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
namespace AGG
variable (A : AGG)
variable {A}
/-- 要求A.IsFinGenerated等条件同时成立。 -/
def SmSmH2 (A : AGG) (lam : ℕ → ℕ) (c : ℕ) (y : ℕ → A.M.F) : Prop :=
  ∀ J, A.IsFinGenerated (y J) ∧ BinFm.IntStep (y J) (c * lam J)
end AGG
namespace ArakDeg
open AGG
variable {A : AGG} (d : ArakDeg A) {ι κ : Type} [Fintype ι] [Fintype κ]
variable (C : ℝ)
/-- 汇集𝔏、v等数据。 -/
structure LimitDegree (𝒰 : Ultrafilter ℕ) (u lam : ℕ → ℕ) where
  𝔏 : Type
  [rk : CRL 𝔏]
  v : GeoPlace 𝔏
  cls : (ℕ → A.M.F) → L2F 𝔏
  mv : (ℕ → renamingGroup MAI) →* (v.T.toLatSys.X ≃ᵢ v.T.toLatSys.X)
  subsemiringDepMemOfEqOfMemMem : ∀ g, ∀ n ∈ v.B, mv g n ∈ v.B
  hIntegralEqEq : ∀ g n, v.intE (mv g n) = v.intE n
  oEq : ∀ g, mv g L2Pt.o = L2Pt.o
  tendstoGtMatrix_4 : ∀ c y z, A.SmSmH2 lam c y → A.SmSmH2 lam c z →
    Tendsto (fun J => cPair (y J) (z J) / (lam J : ℝ) ^ 2) 𝒰 (𝓝 (cPair (cls y) (cls z)))
  tendstoGtLam_10 : ∀ c y, A.SmSmH2 lam c y → Tendsto (fun J => (y J).mom1 / lam J) 𝒰 (𝓝 (cls y).mom1)
  idealInclusionEq_7 : ∀ c y z, A.SmSmH2 lam c y → A.SmSmH2 lam c z → cls (fun J => (APF.RMA.box (y J) (z J))) = (APF.RMA.box (cls y) (cls z))
  tendstoGtDist_4 : ∀ c y z (ξ : ℝ≥0), A.SmSmH2 lam c y → A.SmSmH2 lam c z →
    Tendsto (fun J => dist (ξ • y J) (z J) / lam J) 𝒰 (𝓝 (dist (ξ • cls y) (cls z)))
  artinLSeriesEq : ∀ c y (g : ℕ → renamingGroup MAI), A.SmSmH2 lam c y →
    v.isUnitIffEval (cls fun J => A.toGsGeo.actFil (g J) (y J)) = mv g (v.isUnitIffEval (cls y))
  sumCongrEq : ∀ c y (g : ℕ → renamingGroup MAI) n, A.SmSmH2 lam c y →
    v.b (cls fun J => A.toGsGeo.actFil (g J) (y J)) (mv g n) = v.b (cls y) n
  naturalAux_18 : ∀ (c : ℕ) (y z : ℕ → A.M.F) (R' R : ℕ → ℕ) (x : ℕ → ℚ) (ξ : ℝ≥0),
    (∀ J, A.IsFinGenerated (y J) ∧ A.IsFinGenerated (z J) ∧ BinFm.IntStep (y J) (R' J) ∧ BinFm.IntStep (z J) (R J) ∧
      R' J ≤ c * lam J ∧ R J ≤ c * lam J ∧ 1 ≤ |x J|) →
    Tendsto (fun J => Real.log |(x J : ℝ)| / Real.log (u J)) 𝒰 (𝓝 ξ) →
    Tendsto (fun J => d.logBd16 (y J) (z J) (R' J) (R J) (x J) / ((lam J : ℝ) ^ 2 * Real.log (u J))) 𝒰
      (𝓝 (v.b (cls y) (v.isUnitIffEval (ξ • cls z))))
  lamAux_30 : ∀ c y z (κ : ℝ), A.SmSmH2 lam c y → A.SmSmH2 lam c z →
    (∀ᶠ J in (𝒰 : Filter ℕ), d.primesLog (y J) (z J) ≤ κ * ((lam J : ℝ) ^ 2 * Real.log (u J))) →
    ∀ n ∈ v.B, v.intE n = 0 → v.b (cls y) n + v.b (cls z) n - κ ≤ v.b ((APF.RMA.box (cls y) (cls z))) n
/-- 给出CRL的实例。 -/
instance {d : ArakDeg A} {𝒰 : Ultrafilter ℕ} {u lam : ℕ → ℕ} (P : d.LimitDegree 𝒰 u lam) : CRL P.𝔏 := P.rk
end ArakDeg
end APF
end
end

/- P.M50779 -/
/- 研究高度估计所需的辅助条件。 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
namespace AGG
variable {A : AGG} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] (ℓ : Nat.Primes)
open SMS SMS.Sub
section Cast
variable (R : Type) [CommRing R]
omit [Fintype ι] [Fintype μ] in
/-- 由Matrix.map_mul推出乘积恒等式。 -/
private theorem cast3 (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) : matZ R (s * t) = matZ R s * matZ R t :=
  Matrix.map_mul (f := Int.castRingHom R)
end Cast
/-- 改写后证明乘积恒等式。 -/
private theorem evalNeE (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : ratIm (s * t) S = ratIm s (ratIm t S) := by
  rw [ratIm, cast3, ← Sub.hIdL]
/-- 由A.isPurerank推出A.pl。 -/
private theorem appE4 (S : A.M.Sub ι) : (A.pl ℓ).T.IsPure (A.realize ℓ S) := (A.isPurerank ℓ S).1
/-- 由appE4推出属于A.pl。 -/
private theorem mvPNeIsHom (S : A.M.Sub ι) : A.realize ℓ S ∈ (A.pl ℓ).T.C ι := (appE4 ℓ S).1
/-- 由appE4推出A.realize的上界。 -/
private theorem stepLeN (S : A.M.Sub ι) : A.realize ℓ S ≤ (A.pl ℓ).T.o.pow ι := (appE4 ℓ S).2.1
/-- 改写后证明乘积恒等式。 -/
theorem mulEqPadicValInt [DecidableEq ι] {p : Matrix ι ι ℤ} (hp : p.det ≠ 0) {t : Matrix ι κ ℤ} {S : A.M.Sub κ}
    (hS : ratIm t S = ⊤) :
    A.localReal ℓ (p * t) S = A.localReal ℓ t S + (padicValInt ℓ p.det : ℕ) := by
  have hq : IsUnit (matZ ℚ p).det := by
    rw [matZ, ← Int.cast_det]
    exact (Int.cast_ne_zero.2 hp).isUnit
  have hS' : ratIm (p * t) S = ⊤ := by
    rw [evalNeE, hS]
    exact Sub.subEqTop5 (Matrix.mul_nonsing_inv _ hq)
  have hle : (A.realize ℓ S).map t ≤ (A.pl ℓ).T.o.pow ι := (A.map_realize_le ℓ t S).trans (stepLeN ℓ _)
  unfold ratIm at hS hS'
  rw [localReal, localReal, hS, hS', subE2, ← Sub.hIdL,
    EvalNeZero.relEq_35 A ℓ hp ((A.pl ℓ).T.map_mem_C t _ (mvPNeIsHom ℓ S)) hle, EvalNeZero.relEqPadicValInt A ℓ hp, add_comm]
variable (P : Nat.Primes)
end AGG
end APF
end
end

/- P.M66627 -/
/- 研究高度估计所需的辅助条件。 -/
section
open scoped BigOperators ENNReal
noncomputable section
namespace APF
namespace MatCalculus
open AGG SMS.Sub Matrix
variable {ι ι' κ κ' μ : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ'] [Fintype μ]
  {A : AGG} {S : A.M.Sub ι} {S' : A.M.Sub ι'}
/-- 改写后证明logSumA恒等式。 -/
theorem logSumEqENNReal (q : ℤ) : logSumA (fun ℓ => (padicValInt ℓ q : ℕ)) = ENNReal.ofReal (Real.log |(q : ℝ)|) := by
  have hsum := hasInt q
  rw [← hsum.tsum_eq, ENNReal.ofReal_tsum_of_nonneg
    (fun ℓ => mul_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)) hsum.summable]
  exact tsum_congr fun ℓ => by rw [ENNReal.ofReal_mul (Real.log_natCast_nonneg _), ENNReal.ofReal_natCast]
variable (d : ArakDeg A)
include d
/-- 逐点验证乘积恒等式。 -/
theorem mulEqLog_3 [DecidableEq κ] (hS : A.StepGen S) {t : Matrix κ ι ℤ} (ht : ratIm t S = ⊤) {p : Matrix κ κ ℤ}
    (hp : p.det ≠ 0) : A.globalDefect (p * t) S = A.globalDefect t S + Real.log |(p.det : ℝ)| := by
  rw [primesReal (d.summable _ S hS), primesReal (d.summable t S hS), primesEqSum, funext fun ℓ => mulEqPadicValInt ℓ hp ht,
    logSumE, logSumEqENNReal, ← primesEqSum, ENNReal.toReal_add (d.summable t S hS) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (logNonneg39 _)]
/-- 改写后证明d.intDefect恒等式。 -/
theorem integralEqEq_20 (g : renamingGroup MAI) (hS : A.StepGen S) (t : Matrix κ ι ℤ) :
    d.intDefect ((A.act.hom g).app ι S) t = d.intDefect S t := by
  have hkerAux : restrictedKernel t ((A.act.hom g).app ι S) = (A.act.hom g).app ι (restrictedKernel t S) := by
    rw [SMS.Hom.appE, (A.act.hom g).app_comap, SMS.Hom.appEqBot]
  rw [ArakDeg.intDefect, summEq fun ℓ => act5 ℓ g t S, hkerAux, ratIm, ← (A.act.hom g).app_map, d.act g _ hS,
    d.act g _ (subSubmSys t hS), d.act g _ (sub16 _ hS), ArakDeg.intDefect]
/-- 改写后证明乘积恒等式。 -/
theorem integralEqEq_19 [DecidableEq κ] (hS : A.StepGen S) {t : Matrix κ ι ℤ} (ht : ratIm t S = ⊤) {p : Matrix κ κ ℤ}
    (hp : p.det ≠ 0) : d.intDefect S (p * t) = d.intDefect S t + Real.log |(p.det : ℝ)| := by
  have hu : IsUnit (matZ ℚ p).det := by
    rw [matZ, ← Int.cast_det]
    exact (Int.cast_ne_zero.2 hp).isUnit
  have himgAux : ratIm (p * t) S = ratIm t S := by
    rw [evalNeE, ht]
    exact SMS.Sub.subEqTop5 (Matrix.mul_nonsing_inv _ hu)
  have hkerAux : restrictedKernel (p * t) S = restrictedKernel t S := by
    rw [restrictedKernel, MatCalculus.cast3, ← comapEqV, comapSmEqBot (Matrix.nonsing_inv_mul _ hu)]
  rw [ArakDeg.intDefect, himgAux, hkerAux, mulEqLog_3 d hS ht hp, ArakDeg.intDefect, add_assoc]
end MatCalculus
end APF
end
end

/- P.M44989 -/
/- 研究高度估计所需的辅助条件。 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
namespace ArakDeg
open AGG MatCalculus
variable {A : AGG} (d : ArakDeg A) {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]
  {S S' : A.M.Sub ι}
/-- 改写后证明d.ratDefect恒等式。 -/
theorem actEq_9 (g : renamingGroup MAI) (hS : A.StepGen S) (t : Matrix κ ι ℚ) :
    d.ratDefect ((A.act.hom g).app ι S) t = d.ratDefect S t := by
  rw [ratDefect, ratDefect, integralEqEq_20 d g hS, ← (A.act.hom g).app_map, A.rank_act]
/-- 整理多项式得乘积恒等式。 -/
theorem mulEqLog [DecidableEq κ] (hS : A.StepGen S) {t : Matrix κ ι ℚ} (ht : (S.map t : A.M.Sub κ) = ⊤)
    {p : Matrix κ κ ℚ} (hp : p.det ≠ 0) : d.ratDefect S (p * t) = d.ratDefect S t + Real.log |(p.det : ℝ)| := by
  obtain ⟨q, u, v, hq, hu, hvAux⟩ := qNeMat t p
  have hq' : (q : ℝ) ≠ 0 := Int.cast_ne_zero.2 hq
  have h : matZ ℚ (v * u) = ((q * q : ℤ) : ℚ) • (p * t) := by
    rw [MatCalculus.cast3, hu, hvAux, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Int.cast_mul]
  have hdetAux : (v.det : ℚ) = q ^ Fintype.card κ * p.det := by rw [Int.cast_det, ← matZ, hvAux, Matrix.det_smul]
  have hv₀ : v.det ≠ 0 := Int.cast_ne_zero.1 (hdetAux ▸ mul_ne_zero (pow_ne_zero _ (Int.cast_ne_zero.2 hq)) hp)
  have hdet' : (v.det : ℝ) = q ^ Fintype.card κ * p.det := by
    simpa only [Rat.cast_intCast, Rat.cast_mul, Rat.cast_pow] using congrArg (Rat.cast : ℚ → ℝ) hdetAux
  have htop : (S.map (p * t) : A.M.Sub κ) = ⊤ := by
    rw [← SMS.Sub.hIdL, ht]
    exact SMS.Sub.subEqTop5 (Matrix.mul_nonsing_inv _ hp.isUnit)
  rw [d.int26 hS (mul_ne_zero hq hq) h, d.int26 hS hq hu,
    integralEqEq_19 d hS ((suppEqStep (Int.cast_ne_zero.2 hq) hu S).trans ht) hv₀, htop, ht, FMS.rankmass, A.mass, hdet',
    Int.cast_mul]
  simp only [Real.log_abs]
  rw [Real.log_mul hq' hq', Real.log_mul (pow_ne_zero _ hq') (Rat.cast_ne_zero.2 hp), Real.log_pow]
  ring
end ArakDeg
end APF
end
end

/- P.M53674 -/
/- 研究高度估计所需的辅助条件。 -/
section
open scoped BigOperators
noncomputable section
namespace APF
namespace FromSum
open AGG SMS.Sub Matrix
variable {A : AGG} {ι ι' κ κ' : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ']
variable (d : ArakDeg A) {S : A.M.Sub ι} {S' : A.M.Sub ι'}
/-- 改写后证明d.ratDefect的上界。 -/
theorem fromColsLeCard [DecidableEq ι'] {X : A.M.Sub (ι ⊕ ι')} (hX : A.StepGen X) :
    d.ratDefect X (fromCols (0 : Matrix ι' ι ℚ) (1 : Matrix ι' ι' ℚ)) ≤ lamBinEnt (Fintype.card ι + Fintype.card ι') := by
  rw [← swapEqCols d hX, add_comm]
  exact matLeCard d (sub16 _ hX)
/-- 改写后证明d.ratDefect为零。 -/
theorem fromColsEqZero_2 [DecidableEq ι] (hS : A.StepGen S) (hS' : A.StepGen S') :
    d.ratDefect (dirSp S S') (fromCols (1 : Matrix ι ι ℚ) (0 : Matrix ι ι' ℚ)) = 0 := by
  rw [← swapEqCols d (smsSubmodules hS hS'), swap2, fromEqZero d hS' hS]
/-- 改写后证明d.ratDefect恒等式。 -/
theorem fromColsEq (hS : A.StepGen S) (hS' : A.StepGen S') (t' : Matrix κ ι' ℚ) :
    d.ratDefect (dirSp S S') (fromCols (0 : Matrix κ ι ℚ) t') = d.ratDefect S' t' := by
  classical
  have := d.smsEqSub2 (smsSubmodules hS hS') t' (fromCols (0 : Matrix ι' ι ℚ) 1)
  have hkerAux : dirSp S S' ⊓ SMS.Sub.comap (fromCols (0 : Matrix κ ι ℚ) t') ⊥ = dirSp S (S' ⊓ SMS.Sub.comap t' ⊥) :=
    aEqB fun x => by
      simp only [iffIff, sysActIff, dirIffInl, arAct6, arEqZero, zero_add, and_assoc]
  have hmapAux : (dirSp S S').map (fromCols (0 : Matrix ι' ι ℚ) 1) = S' := by
    rw [directSumSubmsId, SMS.Sub.matEqS, sup_eq_right]
    exact comapSmIff3.2 (by rw [comapEqTop]; exact le_top)
  rwa [mul_fromCols, Matrix.mul_zero, Matrix.mul_one, hkerAux, hmapAux, fromEqZero d hS hS',
    fromEqZero d hS (smsSub6 hS' _), add_zero, zero_add] at this
/-- 由线性关系推出d.ratDefect恒等式。 -/
theorem fromRowsEq_3 (hS : A.StepGen S) (t : Matrix κ ι ℚ) :
    d.ratDefect S (fromRows t (0 : Matrix κ' ι ℚ)) = d.ratDefect S t := by
  classical
  have := d.smsEqSub2 hS (fromCols (1 : Matrix κ κ ℚ) (0 : Matrix κ κ' ℚ)) (fromRows t 0)
  have hmapAux : S.map (fromRows t (0 : Matrix κ' ι ℚ)) = dirSp (S.map t) ⊥ := aEqB fun y => by
    simp only [specIffTop, dirIffInl, subIff3, arEqElim, arEqZero]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx, rfl⟩, rfl⟩
    · rintro ⟨⟨x, hx, e⟩, e'⟩
      exact ⟨x, hx, by rw [e, ← e', elimEqX]⟩
  have hzeroA : d.ratDefect (S ⊓ SMS.Sub.comap t ⊥) (fromRows t (0 : Matrix κ' ι ℚ)) = 0 :=
    d.valEqZero62 (smsSub6 hS t) <| le_bot_iff.1 <| comapSmIff3.2 fun x hx => by
      rw [sysActIff, subIff3, arEqElim, arEqZero, subIff3.1 (sysActIff.1 hx.2), Sum.elim_zero_zero]
  rw [fromCols_mul_fromRows, Matrix.one_mul, Matrix.mul_zero, add_zero, hzeroA, hmapAux,
    fromColsEqZero_2 d (sub16 t hS) sub21] at this
  linarith
end FromSum
end APF
end
end

/- P.M44771 -/
/- 研究高度估计所需的辅助条件。 -/
section
open scoped BigOperators
noncomputable section
namespace APF
namespace FromSum
open AGG SMS.Sub Matrix
variable {A : AGG} (d : ArakDeg A) {ι ι' κ κ' : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ']
  {S : A.M.Sub ι} {S' : A.M.Sub ι'}
/-- 由线性关系推出基数的上界。 -/
theorem triA (hS : A.StepGen S) (hS' : A.StepGen S') {t₁ : Matrix κ ι ℚ} {t₂ : Matrix κ' ι' ℚ} (t₃ : Matrix κ ι' ℚ)
    (h₁ : (S.map t₁ : A.M.Sub κ) = ⊤) (h₂ : (S'.map t₂ : A.M.Sub κ') = ⊤) :
    d.ratDefect S t₁ + d.ratDefect S' t₂ - lamBinEnt (Fintype.card ι + Fintype.card ι') ≤
      d.ratDefect (dirSp S S') (fromBlocks t₁ t₃ 0 t₂) := by
  classical
  have hK := smsSub6 hS' t₂
  have gEqInl : (dirSp S S').map (fromBlocks t₁ t₃ 0 t₂) = dirSp ⊤ ⊤ := by
    refine le_antisymm (fun _ _ => ⟨xMemSub _, xMemSub _⟩) fun y _ => ?_
    obtain ⟨b, hb, e₂⟩ : (fun k => y (.inr k)) ∈ (S'.map t₂).1 := h₂ ▸ xMemSub _
    obtain ⟨a, ha, e₁⟩ : (fun k => y (.inl k)) - arAct A.M.W t₃ b ∈ (S.map t₁).1 := h₁ ▸ xMemSub _
    refine ⟨Sum.elim a b, ⟨ha, hb⟩, ?_⟩
    rw [arEqElim2, arEqZero, zero_add]
    simp only [Sum.elim_inl, Sum.elim_inr]
    rw [e₁, e₂, sub_add_cancel, elimEqX]
  have hkerAux : dirSp S S' ⊓ SMS.Sub.comap (fromCols (0 : Matrix κ' ι ℚ) t₂) ⊥ = dirSp S (S' ⊓ SMS.Sub.comap t₂ ⊥) :=
    aEqB fun x => by
      simp only [iffIff, sysActIff, dirIffInl, arAct6, arEqZero, zero_add, and_assoc]
  have top : d.ratDefect (dirSp S (S' ⊓ SMS.Sub.comap t₂ ⊥)) (fromBlocks t₁ t₃ 0 t₂) =
      d.ratDefect (dirSp S (S' ⊓ SMS.Sub.comap t₂ ⊥)) (fromCols t₁ t₃) := by
    rw [← fromRowsEq_3 d (κ' := κ') (smsSubmodules hS hK) (fromCols t₁ t₃)]
    refine d.huSubmSysEq (smsSubmodules hS hK) fun x hx => ?_
    rw [sysActIff, subIff3, arAct8, arEqElim2, arEqElim, arAct6, arEqZero, arEqZero,
      subIff3.1 (sysActIff.1 (dirIffInl.1 hx).2.2), add_zero, sub_self]
  have mul := d.smsEqSub2 (smsSubmodules hS hS') (fromCols (0 : Matrix κ' κ ℚ) 1) (fromBlocks t₁ t₃ 0 t₂)
  have plus := d.matEqSubmSys hS hK t₁ t₃ (h₁ ▸ le_top)
  have cut := fromColsLeCard d (smsSub6 (smsSubmodules hS hK) (fromCols t₁ t₃))
  simp only [fromCols_mul_fromBlocks, Matrix.zero_mul, Matrix.one_mul, zero_add] at mul
  rw [hkerAux, top, gEqInl, fromEqZero d sub24 sub24, fromColsEq d hS hS'] at mul
  linarith
end FromSum
end APF
end
end

/- P.M06565 -/
/- 研究高度估计所需的辅助条件。 -/
section
open scoped BigOperators ENNReal
noncomputable section
namespace APF
namespace FromSum
open AGG SMS.Sub Matrix
variable {A : AGG} (d : ArakDeg A) {ι ι' κ : Type} [Fintype ι] [Fintype ι'] [Fintype κ]
  {S₀ : A.M.Sub ι} {S' : A.M.Sub ι'} {t : Matrix Unit ι ℚ} {U U' : A.M.Sub Unit}
/-- 用外延性验证A.localReal恒等式。 -/
theorem matEqRel [DecidableEq ι] (ℓ : Nat.Primes) (X X' : A.M.Sub ι) :
    A.localReal ℓ (fromCols (1 : Matrix ι ι ℤ) 1) (dirSp X X') =
      (A.pl ℓ).T.rel (A.realize ℓ (X ⊔ X')) (A.realize ℓ X ⊔ A.realize ℓ X') := by
  have cast : matZ ℚ (fromCols (1 : Matrix ι ι ℤ) (1 : Matrix ι ι ℤ)) = fromCols 1 1 := by
    ext k (i | i) <;> simp [Matrix.one_apply]
  rw [localReal, cast, A.realize_directSum, directSumSubmsId, directSumSubmsId, SMS.Sub.matEqS, SMS.Sub.matEqS, SMS.Sub.matEqS,
    SMS.Sub.matEqS]
/-- 改写后证明和式的上界。 -/
theorem fromColsBound_3 [DecidableEq ι] [DecidableEq κ] (ℓ : Nat.Primes) (s : Matrix κ ι ℤ) {X X' : A.M.Sub ι}
    (h : ratIm s (X ⊓ X') = ratIm s X ⊓ ratIm s X') :
    A.localReal ℓ s X + A.localReal ℓ s X' + A.localReal ℓ (fromCols (1 : Matrix κ κ ℤ) 1) (dirSp (ratIm s X) (ratIm s X')) ≤
      A.localReal ℓ s (X ⊔ X') + A.localReal ℓ s (X ⊓ X') + A.localReal ℓ (fromCols (1 : Matrix ι ι ℤ) 1) (dirSp X X') := by
  set T := (A.pl ℓ).T.toMSys
  have val_sup_add_val_inf := T.rel5 (A.map_realize_le ℓ s X) (A.map_realize_le ℓ s X')
  have meet : T.rel (A.realize ℓ (ratIm s X) ⊓ A.realize ℓ (ratIm s X')) ((A.realize ℓ X).map s ⊓ (A.realize ℓ X').map s) ≤
      A.localReal ℓ s (X ⊓ X') := by
    rw [← comapMatEq, ← h, localReal, comapMatEq ℓ X X']
    exact T.relBd _ (leInfInfLeLeftLe _ _ _)
  have join : T.rel (A.realize ℓ (ratIm s X ⊔ ratIm s X')) (A.realize ℓ (ratIm s X) ⊔ A.realize ℓ (ratIm s X')) +
      T.rel (A.realize ℓ (ratIm s X) ⊔ A.realize ℓ (ratIm s X')) ((A.realize ℓ X).map s ⊔ (A.realize ℓ X').map s) ≤
      A.localReal ℓ s (X ⊔ X') + T.rel (A.realize ℓ (X ⊔ X')) (A.realize ℓ X ⊔ A.realize ℓ X') := by
    rw [← T.rel_add (sup_le_sup (A.map_realize_le ℓ s X) (A.map_realize_le ℓ s X'))
      (sup_le ((A.realize ℓ).mono le_sup_left) ((A.realize ℓ).mono le_sup_right)), ← SMS.Sub.subSubmodules, ← SMS.Sub.subSubmodules]
    exact (T.relBd2 _ ((A.realize ℓ (X ⊔ X')).map s) _).trans (add_le_add_right (T.relBd5 _ _ _) _)
  rw [matEqRel, matEqRel, show A.localReal ℓ s X + A.localReal ℓ s X' = _ from val_sup_add_val_inf, add_right_comm,
    (add_right_comm) (A.localReal _ _ _)]
  exact add_le_add ((add_comm _ _).trans_le join) meet
include d in
/-- 改写后证明对数的上界。 -/
theorem primesBound_2 [DecidableEq ι] [DecidableEq κ] (s : Matrix κ ι ℤ) {X X' : A.M.Sub ι} (hX : A.StepGen X)
    (hX' : A.StepGen X') (h : ratIm s (X ⊓ X') = ratIm s X ⊓ ratIm s X') :
    A.globalDefect s X + A.globalDefect s X' + ∑' ℓ : Nat.Primes, Real.log ℓ * A.locJoinDefect ℓ (ratIm s X) (ratIm s X') ≤
      A.globalDefect s (X ⊔ X') + A.globalDefect s (X ⊓ X') + ∑' ℓ : Nat.Primes, Real.log ℓ * A.locJoinDefect ℓ X X' := by
  have sum : A.globalReal s X + A.globalReal s X' + A.globalReal (fromCols (1 : Matrix κ κ ℤ) 1) (dirSp (ratIm s X) (ratIm s X')) ≤
      A.globalReal s (X ⊔ X') + A.globalReal s (X ⊓ X') + A.globalReal (fromCols (1 : Matrix ι ι ℤ) 1) (dirSp X X') := by
    simp only [globalReal, ← tsum_add, ← mul_add]
    exact tsum_le_tsum fun ℓ => mul_le_mul_right (fromColsBound_3 ℓ s h) _
  have f₁ := d.summable s X hX
  have f₂ := d.summable s X' hX'
  have f₃ := d.summable (fromCols (1 : Matrix κ κ ℤ) 1) _
    (smsSubmodules (sub16 (matZ ℚ s) hX) (sub16 (matZ ℚ s) hX'))
  have f₄ := d.summable s _ (smsSup hX hX')
  have f₅ := d.summable s _ (smsInf hX hX')
  have f₆ := d.summable (fromCols (1 : Matrix ι ι ℤ) 1) _ (smsSubmodules hX hX')
  have := ENNReal.toReal_mono (by finiteness) sum
  rw [ENNReal.toReal_add (by finiteness) f₃, ENNReal.toReal_add f₁ f₂, ENNReal.toReal_add (by finiteness) f₆,
    ENNReal.toReal_add f₄ f₅, ← primesReal f₁, ← primesReal f₂, ← primesReal f₃, ← primesReal f₄, ← primesReal f₅, ← primesReal f₆] at this
  simpa only [mat86, globalDefect] using this
/-- 改写后证明ratIm恒等式。 -/
theorem isUnitNeEq (t : Matrix κ ι ℚ) (X : A.M.Sub ι) : ratIm (mat195 t) X = X.map t := by
  rw [ratIm, matEqMat, smulSmulEq (IsUnit.mk0 _ (by exact_mod_cast (valPos34 t).ne'))]
/-- 整理多项式得和式恒等式。 -/
theorem degEq_11 (ht : (S₀.map t : A.M.Sub Unit) = ⊤) (U : A.M.Sub Unit) :
    d.suppGtLog S₀ t U + d.deg U = d.deg (S₀ ⊓ U.comap t) - d.deg (S₀ ⊓ SMS.Sub.comap t ⊥) +
      A.globalDefect (mat195 t) (S₀ ⊓ U.comap t) - FMS.rank U * Real.log (denMat t) := by
  have hkerAux : restrictedKernel (mat195 t) (S₀ ⊓ U.comap t) = S₀ ⊓ SMS.Sub.comap t ⊥ := by
    rw [restrictedKernel, matEqMat, comapSm6 (IsUnit.mk0 _ (by exact_mod_cast (valPos34 t).ne')), inf_assoc,
      ← SMS.Sub.comapSmId3, inf_bot_eq]
  rw [ArakDeg.suppGtLog, ArakDeg.ratDefect, ArakDeg.intDefect, hkerAux, isUnitNeEq, comapEqU ht]
  ring
/-- 由线性关系推出对数的上界。 -/
theorem degBoundAux_3 (h₀ : A.StepGen S₀) (ht : (S₀.map t : A.M.Sub Unit) = ⊤) (hU : A.StepGen U) (hU' : A.StepGen U') :
    (d.suppGtLog S₀ t U + d.deg U) + (d.suppGtLog S₀ t U' + d.deg U') + ∑' ℓ : Nat.Primes, Real.log ℓ * A.locJoinDefect ℓ U U' -
      4 * Fintype.card ι ≤ (d.suppGtLog S₀ t (U ⊔ U') + d.deg (U ⊔ U')) + (d.suppGtLog S₀ t (U ⊓ U') + d.deg (U ⊓ U')) := by
  classical
  have meet : S₀ ⊓ (U ⊓ U').comap t = (S₀ ⊓ U.comap t) ⊓ (S₀ ⊓ U'.comap t) := by
    rw [SMS.Sub.comapSmId3, inf_inf_distrib_left]
  have join : S₀ ⊓ (U ⊔ U').comap t = (S₀ ⊓ U.comap t) ⊔ (S₀ ⊓ U'.comap t) := by
    have hle : (S₀ ⊓ U.comap t) ⊔ (S₀ ⊓ U'.comap t) ≤ S₀ := sup_le inf_le_left inf_le_left
    have hK : SMS.Sub.comap t ⊥ ⊓ S₀ ≤ (S₀ ⊓ U.comap t) ⊔ (S₀ ⊓ U'.comap t) :=
      le_sup_of_le_left (le_inf inf_le_right (inf_le_of_left_le (monotoneSetoid t bot_le)))
    conv_lhs => rw [← comapEqU ht U, ← comapEqU ht U', ← SMS.Sub.subSubmodules, SMS.Sub.algEqI, inf_comm,
      sup_inf_assoc_of_le _ hle, sup_eq_left.2 hK]
  have val_sup_add_val_inf := primesBound_2 d (mat195 t) (comapSubm10 (t := t) h₀ hU) (comapSubm10 (t := t) h₀ hU')
    (by rw [← meet, isUnitNeEq, isUnitNeEq, isUnitNeEq, comapEqU ht, comapEqU ht, comapEqU ht])
  have sup := d.degBd (comapSubm10 (t := t) h₀ hU) (comapSubm10 (t := t) h₀ hU')
  have logAbs := congrArg (· * Real.log (denMat t)) (FMS.rankinf U U')
  rw [isUnitNeEq, isUnitNeEq, comapEqU ht, comapEqU ht] at val_sup_add_val_inf
  simp only [degEq_11 d ht, meet, join]
  linarith
end FromSum
end APF
end
end

/- P.M22145 -/
/- 研究高度估计所需的辅助条件。 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
namespace ArakDeg
open AGG
variable {A : AGG} (d : ArakDeg A) {ι ι' κ κ' : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ']
  {S : A.M.Sub ι} {S' : A.M.Sub ι'}
/-- 由triangular推出基数的上界。 -/
theorem triA (hS : A.StepGen S) (hS' : A.StepGen S') {t₁ : Matrix κ ι ℚ} {t₂ : Matrix κ' ι' ℚ} (t₃ : Matrix κ ι' ℚ)
    (h₁ : (S.map t₁ : A.M.Sub κ) = ⊤) (h₂ : (S'.map t₂ : A.M.Sub κ') = ⊤) :
    d.ratDefect S t₁ + d.ratDefect S' t₂ - lamBinEnt (Fintype.card ι + Fintype.card ι') ≤
      d.ratDefect (dirSp S S') (Matrix.fromBlocks t₁ t₃ 0 t₂) :=
  FromSum.triA d hS hS' t₃ h₁ h₂
variable {S₀ : A.M.Sub ι} {t : Matrix Unit ι ℚ} {U U' : A.M.Sub Unit}
/-- 由d.valEqZero62推出d.suppGtLog为零。 -/
theorem botEqZero_2 (h₀ : A.StepGen S₀) : d.suppGtLog S₀ t ⊥ = 0 :=
  d.valEqZero62 (FromSum.smsSub6 h₀ t) (le_bot_iff.1 (SMS.Sub.comapSmIff3.2 inf_le_right))
/-- 改写后证明d.suppGtLog恒等式。 -/
theorem topEq_25 : d.suppGtLog S₀ t ⊤ = d.ratDefect S₀ t := by
  rw [suppGtLog, SMS.Sub.subEqTop2, inf_top_eq]
/-- 由degBoundAux_3推出对数的上界。 -/
theorem degBoundAux_3 (h₀ : A.StepGen S₀) (ht : (S₀.map t : A.M.Sub Unit) = ⊤) (hU : A.StepGen U) (hU' : A.StepGen U') :
    (d.suppGtLog S₀ t U + d.deg U) + (d.suppGtLog S₀ t U' + d.deg U') + ∑' ℓ : Nat.Primes, Real.log ℓ * A.locJoinDefect ℓ U U' -
      4 * Fintype.card ι ≤ (d.suppGtLog S₀ t (U ⊔ U') + d.deg (U ⊔ U')) + (d.suppGtLog S₀ t (U ⊓ U') + d.deg (U ⊓ U')) :=
  FromSum.degBoundAux_3 d h₀ ht hU hU'
/-- 由norm_num推出所需的C存在。 -/
theorem oneLeLog4 : ∃ C : ℝ, 0 ≤ C ∧ ∀ (z : A.M.F) (R : ℕ) (x : ℚ), A.IsFinGenerated z → BinFm.IntStep z R → 1 ≤ |x| →
    d.ratDefect (sub37 z R) (mat110 x R) ≤ z.mom1 * Real.log |(x : ℝ)| + C * R ^ 2 * Real.log (2 * R) :=
  ⟨160, by norm_num, fun _ _ _ hfin hz hx => FromSum.oneLeLog4 d hfin hz hx⟩
end ArakDeg
end APF
end
end

/- P.M07929 -/
/- 研究高度估计所需的辅助条件。 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
/-- 化简后证明下确界恒等式。 -/
theorem supEq_10 {α β L C : Type*} [SemilatticeSup L] [OrderBot L] [CompleteLattice C] (Φ : L → C)
    (f : β → L) {e : α → β} (he : Function.Surjective e) :
    ⨅ s : Finset α, Φ (s.sup fun a => f (e a)) = ⨅ s : Finset β, Φ (s.sup f) := by
  classical
  obtain ⟨e', heAux⟩ := he.hasRightInverse
  refine le_antisymm (le_iInf fun s => iInf_le_of_le (s.image e') (le_of_eq ?_))
    (le_iInf fun s => iInf_le_of_le (s.image e) (le_of_eq ?_))
  · simp only [Finset.sup_image, Function.comp_def, heAux _]
  · simp only [Finset.sup_image, Function.comp_def]
variable {L : Type} [CRL L] {y z : L2F L} {δ R R' : ℝ}
/-- 改写后证明APF.RMA.box恒等式。 -/
theorem L2F.stepEq_34 {y' z' : L2F L} {φ ψ : ℝ → ℝ} (θ : ℝ ≃o ℝ) (hφ : Function.Surjective φ)
    (hy : ∀ a, y'.step a = y.step (φ a)) (hz : ∀ b, z'.step b = z.step (ψ b))
    (h : ∀ c a, ψ (c - a) = θ c - φ a) (c : ℝ) : ((APF.RMA.box (y') (z'))).step c = ((APF.RMA.box (y) (z))).step (θ c) := by
  rw [L2F.stepEqIcc, L2F.stepEqIcc]
  refine θ.surjective.iInf_congr θ fun c' => ?_
  simp only [Set.mem_Iio, θ.lt_iff_lt, hy, hz, h]
  exact iInf_congr fun _ => (hφ.iSup_comp fun a => y.step a ⊓ z.step (θ c' - a)).symm
namespace StepLog
/-- 改写后证明StepLog。 -/
theorem aevalIff : StepLog (0 : L2F L) 1 0 := by
  refine ⟨fun a => ?_, by simp [L2F.stepEqBot], fun a ha => by simp [L2F.stepEqBot, ha]⟩
  have : ((⌈a⌉ : ℤ) : ℝ) ≤ 0 ↔ a ≤ 0 := by rw [Int.cast_nonpos, Int.ceil_nonpos]
  simp [L2F.stepEqBot, this]
end StepLog
end APF
end
end

/- P.M73340 -/
/- 研究高度估计所需的辅助条件。 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
namespace AGG
variable {A : AGG} (ℓ : Nat.Primes) {y z : A.M.F} {δ R : ℝ}
/-- 用下确界定义relOver9。 -/
private def relOver9 (y z : A.M.F) (c : ℝ) : ℝ≥0∞ :=
  ⨅ s : Finset ℝ, (A.pl ℓ).T.rel (A.realize ℓ (((APF.RMA.box (y) (z))).step c)) (s.sup fun a => A.realize ℓ (y.step a ⊓ z.step (c - a)))
/-- 由定义得A.scalarIm恒等式。 -/
private theorem scalarEqReal (y z : A.M.F) : A.scalarIm ℓ y z = ∫ c, (relOver9 ℓ y z c).toReal := rfl
/-- 化简后证明relOver9恒等式。 -/
private theorem stepEqSupEqEq {y' z' : A.M.F} {φ ψ : ℝ → ℝ} (θ : ℝ ≃o ℝ) (hφ : Function.Surjective φ)
    (hy : ∀ a, y'.step a = y.step (φ a)) (hz : ∀ b, z'.step b = z.step (ψ b))
    (h : ∀ c a, ψ (c - a) = θ c - φ a) (c : ℝ) : relOver9 ℓ y' z' c = relOver9 ℓ y z (θ c) := by
  simp only [relOver9, L2F.stepEq_34 θ hφ hy hz h, hy, hz, h]
  exact supEq_10 _ (fun a => A.realize ℓ (y.step a ⊓ z.step (θ c - a))) hφ
/-- 改写后证明relOver9恒等式。 -/
private theorem conv2 (hδ : 0 < δ) (hy : StepLog y δ R) (hz : StepLog z δ R) (c : ℝ) : relOver9 ℓ y z c =
    (convA ⌊R / δ⌋₊ (fun j => y.step (j * δ)) (fun j => z.step (j * δ)) ⌈c / δ⌉).adjTop ℓ := by
  classical
  rw [relOver9, InrInlH3.adjTop, convE, ← hy.stepEqConv hδ hz]
  refine le_antisymm (iInf_le_of_le ((Finset.Icc (-(⌊R / δ⌋₊ : ℤ)) ⌊R / δ⌋₊).image fun j : ℤ => j * δ) ?_)
    (le_iInf fun s => (A.pl ℓ).T.relBd _ (Finset.sup_le fun a _ => ?_))
  · simp only [convEqIcc, Finset.sup_image, Function.comp_def, hz.step27 hδ, le_refl]
  · refine ((A.realize ℓ).mono (hy.stepBd11 hδ c a)).trans ?_
    rw [hz.step27 hδ, comapMatEq]
    exact (NumRk10.subLeConv (monotoneAntitoneGt (hy.stepEqTop3 hδ le_rfl).1) (monotoneAntitoneGt (hz.stepEqTop3 hδ le_rfl).1).anti _ _).2 ℓ
/-- 由整数约束推出A.scalarIm恒等式。 -/
private theorem scalarEqIoc2 (hδ : 0 < δ) (hy : StepLog y δ R) (hz : StepLog z δ R) :
    A.scalarIm ℓ y z = δ * ∑ i ∈ Finset.Ioc (-(2 * ⌊R / δ⌋₊ : ℤ)) (2 * ⌊R / δ⌋₊),
      ((convA ⌊R / δ⌋₊ (fun j => y.step (j * δ)) (fun j => z.step (j * δ)) i).adjTop ℓ).toReal := by
  obtain ⟨hY, hy'⟩ := hy.stepEqTop3 hδ le_rfl
  obtain ⟨hZImpl, hz'⟩ := hz.stepEqTop3 hδ le_rfl
  simp only [scalarEqReal, conv2 ℓ hδ hy hz]
  refine intEqSum2 hδ (fun i => ((convA _ _ _ i).adjTop ℓ).toReal) _ fun i hi => ?_
  refine (congrArg _ ((A.pl ℓ).T.rel_eq_zero_of_le ?_)).trans ENNReal.toReal_zero
  rcases not_and_or.1 (mt Finset.mem_Ioc.2 hi) with h | h
  · refine le_trans ?_ ((NumRk10.subLeConv (monotoneAntitoneGt hY) (monotoneAntitoneGt hZImpl).anti i (-⌊R / δ⌋₊)).2 ℓ)
    exact le_inf ((A.realize ℓ).mono (le_top.trans hy'.ge))
      ((A.realize ℓ).mono (le_top.trans (hz'.ge.trans (hZImpl.anti (by omega)))))
  · rw [convE, NumRk10.convEqBot hZImpl (not_le.1 h), subEqBot]
    exact bot_le
/-- 整理多项式得A.scalarIm恒等式。 -/
theorem scalarColumnImageEq_6 (y z : A.M.F) (c c' : ℝ) : A.scalarIm ℓ (y.shift c) (z.shift c') = A.scalarIm ℓ y z := by
  have h := stepEqSupEqEq ℓ (y := y) (z := z) (OrderIso.subRight (c + c')) (Equiv.subRight c).surjective
    (y.natAbsEqStep c) (z.natAbsEqStep c') fun a b => by simp; ring
  simp only [scalarEqReal, h]
  exact integral_sub_right_eq_self (fun a => (relOver9 ℓ y z a).toReal) (c + c')
/-- 改写后证明A.scalarIm恒等式。 -/
theorem scalarColumnImageEq_5 (ξ : ℝ≥0) (y z : A.M.F) : A.scalarIm ℓ (ξ • y) (ξ • z) = ξ * A.scalarIm ℓ y z := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · rw [RMA.zero_smul', RMA.zero_smul', scalarEqIoc2 ℓ one_pos StepLog.aevalIff StepLog.aevalIff]
    simp
  have hpos : (0 : ℝ) < ξ := NNReal.coe_pos.2 hξ.pos
  have h := stepEqSupEqEq ℓ (y := y) (z := z) (OrderIso.divRight₀ (ξ : ℝ) hpos)
    (OrderIso.divRight₀ (ξ : ℝ) hpos).surjective (L2F.stepBd hξ y) (L2F.stepBd hξ z) fun a b => sub_div a b _
  simp only [scalarEqReal, h]
  exact (Measure.integral_comp_div (fun a => (relOver9 ℓ y z a).toReal) ξ).trans (by rw [abs_of_pos hpos, smul_eq_mul])
end AGG
namespace ArakDeg
variable {A : AGG} (d : ArakDeg A) {y z : A.M.F} {δ R : ℝ}
include d
open AGG
end ArakDeg
end APF
end
end

/- P.M45441 -/
/- 研究高度估计所需的辅助条件。 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
namespace ArakDeg
open AGG
variable {A : AGG} (d : ArakDeg A) {y z : A.M.F} {δ R : ℝ} {ι κ : Type} [Fintype ι] [Fintype κ]
/-- 由多项式不等式推出d.InlBd。 -/
theorem atTopAux_17 : ∀ᶠ C in atTop, d.InlBd C := by
  filter_upwards [eventually_ge_atTop ((3 + 4 * √gsRealA) * Real.pi)] with C hC x δ θ hδ a hx
  have fin : A.IsFinGenerated (((A.F x).discretize δ θ hδ).truncate a) := by
    refine ⟨L2F.rangeInlBd _ θ hδ a, fun b => ?_⟩
    rw [L2F.stepE]
    split_ifs
    exacts [sub24, smsGen ⟨x, _, hx, rfl⟩, sub21]
  have hs : 0 < x.norm + δ := add_pos_of_nonneg_of_pos x.normNonneg hδ
  have bound : ∀ b, -d.deg ((((A.F x).discretize δ θ hδ).truncate a).step b) ≤
      (3 + 4 * √gsRealA) * (1 + (b / (x.norm + δ)) ^ 2)⁻¹ := fun b => by
    rw [L2F.stepE]
    split_ifs
    · rw [d.degEqZero2, neg_zero]; positivity
    · refine (neg_le.1 (d.step _ ⟨x, _, hx, rfl⟩)).trans ?_
      rw [A.toGsGeo.stepEqNorm hx]
      refine binLeReal x.normNonneg hδ (abs_le.2 ⟨?_, ?_⟩)
      · have := Int.le_ceil ((b - θ) / δ)
        rw [div_le_iff₀ hδ] at this
        linarith
      · have := Int.ceil_lt_add_one ((b - θ) / δ)
        rw [← sub_lt_iff_lt_add, lt_div_iff₀ hδ] at this
        linarith
    · rw [d.degEqZero, neg_zero]; positivity
  refine ⟨fin, ?_⟩
  have le := integral_mono (d.intgGtDeg fin).neg ((intgGtPow hs).const_mul _) bound
  rw [integral_const_mul, intEqMul hs] at le
  rw [D, ← integral_neg, (A.toGsGeo.normE hx).2]
  exact le.trans (by nlinarith)
/-- 由线性关系推出d.LogLog。 -/
theorem mes4 : ∀ᶠ C in atTop, d.LogLog C := by
  filter_upwards [eventually_ge_atTop 96] with C hC y z δ R hδ hR xEqZero sr8 hy hz
  have h := d.stepBd10 hδ hR xEqZero sr8 hy hz d.deg d.degEqZero d.degEqZero2 (fun ℓ => Real.log ℓ) 1
    (fun ℓ => by rw [one_mul, abs_of_nonneg (Real.log_natCast_nonneg _)]) 4 (by norm_num)
    fun S S' hS hS' => by simpa using d.degBd hS hS'
  have pos : 0 ≤ R * Real.log (2 * R / δ) :=
    mul_nonneg (hδ.le.trans hR) (Real.log_nonneg ((one_le_div hδ).2 (by linarith)))
  have := mul_le_mul_of_nonneg_right hC pos
  simp only [primesLog, D]
  linarith
variable (ν : CharZeroInj A) {S : A.M.Sub ι}
end ArakDeg
end APF
end
end

/- P.M54562 -/
/- 研究高度估计所需的辅助条件。 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
namespace AGG
variable {A : AGG} {k : ℕ}
end AGG
namespace ArakDeg
open AGG
variable {A : AGG} (d : ArakDeg A) (C : ℝ)
/-- 借助单调性证明对数的上界。 -/
private theorem logBound_121 {C C' : ℝ} (h : C ≤ C') (H m : ℕ) :
    C * m ^ 2 * Real.log (2 * H * m) ≤ C' * m ^ 2 * Real.log (2 * H * m) := by
  have log : 0 ≤ Real.log (2 * H * m) := by exact_mod_cast Real.log_natCast_nonneg (2 * H * m)
  gcongr
/-- 由线性关系推出d.Log6。 -/
theorem atTopLogCond : ∀ᶠ C in atTop, d.Log6 C := by
  filter_upwards [eventually_ge_atTop 90] with C hC k E ν e he
  linarith [RedEmptyLeft.logBd59 E d ν he, logBound_121 hC E.H e]
/-- 由线性关系推出属于A.localDefect。 -/
private theorem logBound_49 {C : ℝ} (hC : 90 ≤ C) {k : ℕ} (E : SuppDeg A k) (hR : 1 ≤ E.sumR) {e : ℕ}
    (he : e ≤ 2 * E.sumR + 1) (s : Finset Nat.Primes) :
    ∑ P ∈ s, A.localDefect P (RedEmptyLeft.generalAdj E e) (RedEmptyLeft.numSpan E e) * Real.log P ≤
      ∑ v, d.D (E.z v) + C * E.sumR ^ 2 * Real.log (2 * E.H * E.sumR) := by
  have law := RedEmptyLeft.logLeDeg E d hR he s
  rw [Finset.sum_neg_distrib] at law
  linarith [d.nonpos _ (finA E.toData E.fin e), logBound_121 hC E.H E.sumR]
/-- 由线性关系推出d.LogDeg。 -/
theorem atTopAux_5 : ∀ᶠ C in atTop, d.LogDeg C := by
  filter_upwards [eventually_ge_atTop 90] with C hC k E e he hR
  refine ⟨?_, fun P => A.localDefect P (RedEmptyLeft.generalAdj E e) (RedEmptyLeft.numSpan E e), fun _ => ENNReal.toReal_nonneg,
    d.logBound_49 hC E hR he, fun P E' h => RedEmptyLeft.subBd10 E d h e⟩
  have law := RedEmptyLeft.logLeDeg E d hR he ∅
  rw [Finset.sum_empty, add_zero] at law
  linarith [logBound_121 hC E.H E.sumR]
/-- 由整数约束推出d.EvalPrimes。 -/
theorem atTopAux_10 : ∀ᶠ C in atTop, d.EvalPrimes C := by
  filter_upwards [eventually_ge_atTop 90] with C hC k E
  refine ⟨RedEmptyLeft.evalA2 E, RedEmptyLeft.evalNonnegA E, fun s => ?_, fun P E' h =>
    ⟨fun p p' hp hp' => RedEmptyLeft.powEqEval E h hp hp', fun p hp => RedEmptyLeft.dist31 E h hp⟩⟩
  have powNeZero := Finset.sum_le_sum fun P (_ : P ∈ s) =>
    mul_le_mul_of_nonneg_right (RedEmptyLeft.evalLeRange E d P) (Real.log_natCast_nonneg P)
  simp only [Finset.sum_mul] at powNeZero
  rw [Finset.sum_comm] at powNeZero
  refine powNeZero.trans ((Finset.sum_le_card_nsmul _ _ _ fun j hj => d.logBound_49 hC E ?_ ?_ s).trans_eq ?_)
  · have := Finset.mem_range.1 hj
    omega
  · have := Finset.mem_range.1 hj
    omega
  · rw [Finset.card_range, nsmul_eq_mul, Nat.cast_mul, Nat.cast_two]
end ArakDeg
end APF
end
end

/- P.M51952 -/
/- 研究高度估计所需的辅助条件。 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
namespace ArakDeg
open AGG
variable {A : AGG} (d : ArakDeg A) (C : ℝ)
/-- 验证对数非负。 -/
private theorem logNonneg_20 (n : ℕ) : 0 ≤ Real.log (2 * n) := by
  exact_mod_cast Real.log_natCast_nonneg (2 * n)
/-- 由线性关系推出d.PrimesIsCoprime。 -/
theorem atTopAux_16 : ∀ᶠ C in atTop, d.PrimesIsCoprime C := by
  filter_upwards [eventually_ge_atTop 200] with C hC k E p ν 𝔓 hc hp hd hν
  have powLeAdd := mul_le_mul_of_nonneg_right hC (mul_nonneg (sq_nonneg (E.sumR : ℝ)) (logNonneg_20 E.sumR))
  refine ⟨?_, fun v hvAux h => ?_⟩
  · have sum := IsCoprimeInt.infLeHt d E ν hc hp hd hν (fun _ => 0) fun _ => IsCoprimeInt.intLeStep d E hc hp
    rw [Finset.sum_const_zero] at sum
    simp only [padicLog]
    linarith
  · have sum := IsCoprimeInt.infLeHt d E ν hc hp hd hν _ fun _ => IsCoprimeInt.intLeStep2 d E hp hvAux h
    rw [IsCoprimeInt.rangeEqLog d (IsCoprimeInt.oneInfty E hp)] at sum
    simp only [padicLog]
    linarith
section CoprimeCardCond
variable {k : ℕ} (E : SuppDeg A k) {p : ℤ × ℤ}
/-- 改写后证明E.exIsFac的上界。 -/
private theorem natAbsLeLe (v : Fin k) (i j : Fin 2) : |E.exIsFac v i j| ≤ E.H := by
  rw [← Int.natCast_natAbs, Nat.cast_le]
  exact (Finset.le_sup (f := fun q : Fin 2 × Fin 2 => (E.exIsFac v q.1 q.2).natAbs) (Finset.mem_univ (i, j))).trans
    (E.bound v)
/-- 用反证法证明E.H至少为一。 -/
private theorem oneBd4 (v : Fin k) : 1 ≤ E.H := by
  by_contra h
  have zero : E.exIsFac v = 0 := by
    ext i j
    exact abs_nonpos_iff.1 ((natAbsLeLe E v i j).trans (by omega))
  simpa [zero] using E.one v
/-- 由imp_right推出E.sumR恒等式。 -/
private theorem eqZeroOrPosImpRightLe : E.sumR = 0 ∨ (1 : ℝ) ≤ E.sumR ∧ (1 : ℝ) ≤ E.H := by
  refine E.sumR.eq_zero_or_pos.imp_right fun h => ?_
  obtain ⟨v, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero h.ne'
  exact ⟨by exact_mod_cast h, by exact_mod_cast oneBd4 E v⟩
/-- 由线性关系推出乘积的上界。 -/
private theorem addLeMax_6 {a b c e H N : ℤ} (ha : |a| ≤ H) (hb : |b| ≤ N) (hc : |c| ≤ H) (he : |e| ≤ N) :
    |a * b + c * e| ≤ 2 * H * N := by
  have hH := (abs_nonneg a).trans ha
  have h₁ := mul_le_mul ha hb (abs_nonneg _) hH
  have h₂ := mul_le_mul hc he (abs_nonneg _) hH
  have h₃ := abs_add_le (a * b) (c * e)
  rw [abs_mul, abs_mul] at h₃
  linarith
/-- 由整数约束推出对数的上界。 -/
private theorem logBound_80 (hc : IsCoprime p.1 p.2) (hp : E.saMvP (atTopElim p)) (v : Fin k) :
    Real.log |(E.u v p : ℝ)| ≤ ht p + Real.log (2 * E.H) := by
  have hN : (0 : ℝ) < (max p.1.natAbs p.2.natAbs : ℕ) := by exact_mod_cast IsCoprimeInt.oneLeMax2 hc
  have hH : (0 : ℝ) < E.H := by exact_mod_cast oneBd4 E v
  have le : |E.u v p| ≤ 2 * E.H * (max p.1.natAbs p.2.natAbs : ℕ) :=
    addLeMax_6 (natAbsLeLe E v 0 0) (by rw [← Int.natCast_natAbs]; omega) (natAbsLeLe E v 0 1)
      (by rw [← Int.natCast_natAbs]; omega)
  rw [ht, add_comm, ← Real.log_mul (by positivity) hN.ne']
  exact Real.log_le_log (abs_pos.2 (Int.cast_ne_zero.2 (IsCoprimeInt.valNeZero23 E hp v)))
    (by simpa only [Int.cast_abs, Int.cast_mul, Int.cast_natCast, Int.cast_two] using (Int.cast_le (R := ℝ)).2 le)
/-- 由多项式不等式推出所需的D存在。 -/
private theorem mDvdD (hc : IsCoprime p.1 p.2) : Pairwise fun v w => ∃ D : ℤ, D ≠ 0 ∧
    Real.log |(D : ℝ)| ≤ 2 * Real.log (2 * E.H) ∧ ∀ m, m ∣ E.u v p → m ∣ E.u w p → m ∣ D := fun v w h => by
  have ne : E.exIsFac v 0 0 * E.exIsFac w 0 1 - E.exIsFac v 0 1 * E.exIsFac w 0 0 ≠ 0 := fun e => E.pairwise_point_ne h <| by
    simp only [E.cast, matZ, Matrix.map_apply]
    exact_mod_cast sub_eq_zero.1 e
  have le : |E.exIsFac v 0 0 * E.exIsFac w 0 1 - E.exIsFac v 0 1 * E.exIsFac w 0 0| ≤ (2 * E.H) ^ 2 := by
    have := addLeMax_6 (natAbsLeLe E v 0 0) (natAbsLeLe E w 0 1) (natAbsLeLe E v 0 1)
      ((abs_neg _).trans_le (natAbsLeLe E w 0 0))
    rw [mul_neg, ← sub_eq_add_neg] at this
    nlinarith
  refine ⟨_, ne, ?_, fun m => IsCoprimeInt.mDvdMul hc⟩
  rw [← Nat.cast_two (R := ℝ), ← Real.log_pow]
  exact Real.log_le_log (abs_pos.2 (Int.cast_ne_zero.2 ne)) (by exact_mod_cast le)
/-- 由线性关系推出所需的Fin存在。 -/
private theorem primesLeInt (hc : IsCoprime p.1 p.2) (hp : E.saMvP (atTopElim p)) :
    ∃ 𝔓 : Fin k → Finset Nat.Primes, (Pairwise fun v w => Disjoint (𝔓 v) (𝔓 w)) ∧ ∀ v,
      (∀ ℓ ∈ 𝔓 v, ((ℓ : ℕ) : ℤ) ∣ E.u v p) ∧
      Real.log |(E.u v p : ℝ)| - k * (2 * Real.log (2 * E.H)) ≤ padicLog (𝔓 v) (E.u v p) ∧
      ∀ y z, ∑ ℓ ∈ 𝔓 v, A.logInt ℓ (E.u v p) y z ≤
        A.mvP4 (E.u v p) y z + k * (2 * Real.log (2 * E.H)) * (radius z.negShift * radius y.negShift) := by
  classical
  obtain ⟨𝔓, 𝔔, hd, h⟩ := IsCoprimeInt.primesLeInt (IsCoprimeInt.valNeZero23 E hp)
    (mul_nonneg zero_le_two (logNonneg_20 E.H)) (mDvdD E hc)
  refine ⟨𝔓, hd, fun v => ?_⟩
  obtain ⟨pairwise_disjoint_blocks, mem, lamBinEntropy_2⟩ := h v
  have all : ∀ ℓ : Nat.Primes, ((ℓ : ℕ) : ℤ) ∣ E.u v p → ℓ ∈ 𝔓 v ∪ 𝔔 v := fun ℓ hℓ =>
    Finset.mem_union.2 ((mem ℓ).1 hℓ)
  refine ⟨fun ℓ hℓ => (mem ℓ).2 (.inl hℓ), ?_, fun y z => ?_⟩
  · rw [← IsCoprimeInt.logE5 all, Finset.sum_union pairwise_disjoint_blocks, padicLog]
    linarith
  · have low := Finset.sum_le_sum fun ℓ (_ : ℓ ∈ 𝔔 v) => (neg_le_abs _).trans (IsCoprimeInt.padicLog2 ℓ (E.u v p) y z)
    rw [Finset.sum_neg_distrib, ← Finset.sum_mul] at low
    rw [mvPEqSum2 (IsCoprimeInt.valNeZero23 E hp v) y z _ all, Finset.sum_union pairwise_disjoint_blocks]
    linarith [mul_le_mul_of_nonneg_right lamBinEntropy_2 (mul_nonneg (valNN z.negShift) (valNN y.negShift))]
variable {d C} in
/-- 整理多项式得对数的上界。 -/
private theorem Log6.logLeMul_6 (h : d.Log6 C) (ν : CharZeroInj A) :
    -∑ v, d.suppLog ν (E.z v) - 4 * C * (E.sumR ^ 2 * Real.log (2 * E.H) + E.sumR ^ 2 * Real.log (2 * E.sumR)) ≤
      d.degSupp ν (E.sections (2 * E.sumR)) := by
  refine le_of_eq_of_le ?_ (h E ν _ le_rfl)
  rw [Finset.sum_neg_distrib, Nat.cast_mul, Nat.cast_two]
  rcases eqZeroOrPosImpRightLe E with h₀ | ⟨hR, hH⟩
  · simp [h₀]
  · rw [Real.log_mul (x := 2 * E.H) (by positivity) (by positivity)]
    ring
/-- 由线性关系推出和式的上界。 -/
private theorem sumBound_21 (hp : E.saMvP (atTopElim p)) {R : ℕ} (hR : ∀ v, E.R v = R) (t : ℝ) {ln δ : Fin k → ℝ}
    (hδ : ∀ v, 0 ≤ δ v) (h : ∀ v, t - δ v ≤ ln v) :
    t * radius (E.rHBd (atTopElim p)).negShift ^ 2 - 4 * k * R ^ 2 * ∑ v, δ v ≤ t * (radius (E.rHBd (atTopElim p)) ^ 2 - E.sumR ^ 2) +
      (E.sumR + (E.rHBd (atTopElim p)).mom1) * ∑ v, (E.R v - (E.z v).mom1) * ln v := by
  have sumR : (E.sumR : ℝ) = k * R := by simp [BinFm.Data.sumR, hR]
  have inner : t * (E.sumR - (E.rHBd (atTopElim p)).mom1) - 2 * R * ∑ v, δ v ≤ ∑ v, (E.R v - (E.z v).mom1) * ln v := by
    rw [IsCoprimeInt.sum3 E hp, BinFm.Data.sumR, Nat.cast_sum, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun v _ => ?_
    obtain ⟨low, high⟩ := abs_le.1 (IsCoprimeInt.rBd5 (E.int v))
    have := mul_le_mul_of_nonneg_left (h v) (sub_nonneg.2 high)
    have := mul_le_mul_of_nonneg_right low (hδ v)
    rw [← hR v]
    linarith
  obtain ⟨low, high⟩ := abs_le.1 (IsCoprimeInt.rBd5 (IsCoprimeInt.oneInfty E hp))
  have dualNum2 := mul_le_mul_of_nonneg_left inner (neg_le_iff_add_nonneg'.1 low)
  have range := mul_le_mul_of_nonneg_right high
    (mul_nonneg R.cast_nonneg (Finset.sum_nonneg fun v (_ : v ∈ Finset.univ) => hδ v))
  rw [L2F.pow3 (show totalRank (A.M.Sub Unit) = 1 from A.mass)]
  rw [sumR] at dualNum2 range ⊢
  linarith
end CoprimeCardCond
/-- 由多项式不等式推出d.IsCoprimeLog。 -/
theorem atTopAux_9 : ∀ᶠ C in atTop, d.IsCoprimeLog C := by
  obtain ⟨C₁, gam, h₁⟩ := (d.atTopLogCond.and (eventually_ge_atTop 0)).exists
  obtain ⟨C₂, star, h₂⟩ := (d.atTopAux_16.and (eventually_ge_atTop 0)).exists
  filter_upwards [eventually_ge_atTop (8 * C₁ + C₂)] with C hC k E p hc hp
  have low := gam.logLeMul_6 E (CharZeroInj.triv A)
  have main := (star E p (CharZeroInj.triv A) (fun _ => ∅) hc hp (fun _ _ _ => by simp) fun _ => by simp).1
  have height := mul_nonneg (Real.log_natCast_nonneg (max p.1.natAbs p.2.natAbs)) (sq_nonneg (radius (E.rHBd (atTopElim p))))
  simp only [padicLog, Finset.sum_empty, mul_zero, Finset.sum_const_zero, trivE] at low main
  rw [← ht] at height
  rcases eqZeroOrPosImpRightLe E with h₀ | ⟨hR, hH⟩
  · simp only [h₀, Nat.cast_zero] at low main ⊢
    linarith
  have hLogEqLogLeLog_11 : Real.log (2 * E.H) ≤ Real.log (2 * E.H * E.sumR) := Real.log_le_log (by positivity) (by nlinarith)
  have hLogEqLogLeLog_6 : Real.log (2 * E.sumR) ≤ Real.log (2 * E.H * E.sumR) := Real.log_le_log (by positivity) (by nlinarith)
  have sq := sq_nonneg (E.sumR : ℝ)
  linarith [mul_le_mul_of_nonneg_left hLogEqLogLeLog_11 (mul_nonneg h₁ sq), mul_le_mul_of_nonneg_left hLogEqLogLeLog_6 (mul_nonneg h₁ sq),
    mul_le_mul_of_nonneg_left hLogEqLogLeLog_6 (mul_nonneg h₂ sq),
    mul_le_mul_of_nonneg_right hC (mul_nonneg sq ((logNonneg_20 E.sumR).trans hLogEqLogLeLog_6))]
/-- 由线性关系推出对数的上界。 -/
private theorem logBound_110 {C C₁ C₂ : ℝ} (h₁ : 0 ≤ C₁) (h₂ : 0 ≤ C₂) (hC : 4 * C₁ + C₂ + 10 ≤ C) (k R H : ℕ) :
    4 * C₁ * ((k * R : ℕ) ^ 2 * Real.log (2 * H) + (k * R : ℕ) ^ 2 * Real.log (2 * (k * R : ℕ))) +
      C₂ * (k * R : ℕ) ^ 2 * Real.log (2 * (k * R : ℕ)) + 10 * (k ^ 3 * R ^ 2 * Real.log (2 * H)) ≤ log7 C k R H := by
  have expE : (k : ℝ) ^ 2 ≤ k ^ 3 := by
    rw [pow_succ _ 2, sq]
    exact_mod_cast Nat.mul_le_mul_right k (Nat.le_mul_self k)
  have X := mul_nonneg (sq_nonneg (R : ℝ)) (logNonneg_20 H)
  have Y := mul_nonneg (sq_nonneg ((k * R : ℕ) : ℝ)) (logNonneg_20 (k * R))
  have X' := mul_nonneg (pow_nonneg k.cast_nonneg 3) X
  rw [log7, mul_assoc 2 (k : ℝ)]
  rw [Nat.cast_mul] at Y ⊢
  linarith [mul_le_mul_of_nonneg_right hC X', mul_le_mul_of_nonneg_right hC Y, mul_nonneg h₂ X',
    mul_le_mul_of_nonneg_right expE (mul_nonneg h₁ X)]
/-- 分情形证明d.IsCoprimeSupp。 -/
theorem atTopAux_14 : ∀ᶠ C in atTop, d.IsCoprimeSupp C := by
  obtain ⟨C₁, gam, h₁⟩ := (d.atTopLogCond.and (eventually_ge_atTop 0)).exists
  obtain ⟨C₂, star, h₂⟩ := (d.atTopAux_16.and (eventually_ge_atTop 0)).exists
  filter_upwards [eventually_ge_atTop (4 * C₁ + C₂ + 10)] with C hC k E R p ν hR hc hp hν
  have sumR : E.sumR = k * R := by simp [BinFm.Data.sumR, hR]
  obtain ⟨𝔓, hd, share⟩ := primesLeInt E hc hp
  obtain ⟨fin, inf⟩ := star E p ν 𝔓 hc hp hd fun v =>
    Finset.disjoint_left.2 fun ℓ hℓ hDecEq => hν ℓ hDecEq v ((share v).1 ℓ hℓ)
  have low := gam.logLeMul_6 E ν
  have err := sumR ▸ logBound_110 h₁ h₂ hC k R E.H
  have hLogEqLogLeLog_11 := logNonneg_20 E.H
  have dualAux_3 : ∀ v, radius (E.z v).negShift * radius (E.rHBd (atTopElim p)).negShift ≤ k * R ^ 2 := fun v => by
    have := mul_le_mul (IsCoprimeInt.rBd2 (E.int v)) (IsCoprimeInt.rBd2 (IsCoprimeInt.oneInfty E hp)) (valNN _) (by positivity)
    rw [hR, sumR, Nat.cast_mul] at this
    linarith
  have expIdentityMemSubalgebra : ∑ v, ∑ ℓ ∈ 𝔓 v, A.logInt ℓ (E.u v p) (E.rHBd (atTopElim p)) (E.z v) ≤
      ∑ v, A.mvP4 (E.u v p) (E.rHBd (atTopElim p)) (E.z v) + 2 * (k ^ 3 * R ^ 2 * Real.log (2 * E.H)) := by
    refine (Finset.sum_le_sum fun v _ => ((share v).2.2 _ _).trans (add_le_add_right
      (mul_le_mul_of_nonneg_left (dualAux_3 v) (by positivity)) _)).trans_eq ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have mid : ∀ ln hMaxEq_3 : Fin k → ℝ, (∀ v, 0 ≤ hMaxEq_3 v) →
      (∀ v, ht p - hMaxEq_3 v ≤ Real.log |(E.u v p : ℝ)| + ln v) →
      ht p * radius (E.rHBd (atTopElim p)).negShift ^ 2 - 4 * k * R ^ 2 * ∑ v, hMaxEq_3 v - 8 * (k ^ 3 * R ^ 2 * Real.log (2 * E.H)) ≤
        ht p * (radius (E.rHBd (atTopElim p)) ^ 2 - E.sumR ^ 2) + (E.sumR + (E.rHBd (atTopElim p)).mom1) *
          (∑ v, (E.R v - (E.z v).mom1) * padicLog (𝔓 v) (E.u v p) + ∑ v, (E.R v - (E.z v).mom1) * ln v) := by
    intro ln hMaxEq_3 pos h
    have := sumBound_21 E hp hR (ht p) (ln := fun v => padicLog (𝔓 v) (E.u v p) + ln v)
      (δ := fun v => hMaxEq_3 v + k * (2 * Real.log (2 * E.H))) (fun v => add_nonneg (pos v) (by positivity))
      fun v => by linarith [(share v).2.1, h v]
    simp only [mul_add (E.R _ - _ : ℝ), Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at this
    linarith
  have hMaxEq_3 : ∀ v, ht p - max (ht p - Real.log |(E.u v p : ℝ)|) 0 ≤ Real.log |(E.u v p : ℝ)| + 0 := fun v => by
    linarith [le_max_left (ht p - Real.log |(E.u v p : ℝ)|) 0]
  refine ⟨?_, fun v => ?_, fun v₀ hvAux h => ?_⟩
  · have := mid (fun _ => 0) _ (fun v => le_max_right _ 0) hMaxEq_3
    simp only [mul_zero, Finset.sum_const_zero, add_zero] at this
    linarith
  · have mvP4 := (le_abs_self _).trans (mvPLog (IsCoprimeInt.valNeZero23 E hp v) (E.rHBd (atTopElim p)) (E.z v))
    have err := logBound_110 (C := C) le_rfl le_rfl (by linarith) k R E.H
    have expE : (k : ℝ) ≤ k ^ 3 := by exact_mod_cast Nat.le_self_pow three_ne_zero k
    have X := mul_nonneg (sq_nonneg (R : ℝ)) hLogEqLogLeLog_11
    linarith [mul_le_mul_of_nonneg_right (logBound_80 E hc hp v)
        (mul_nonneg (valNN (E.z v).negShift) (valNN (E.rHBd (atTopElim p)).negShift)),
      mul_le_mul_of_nonneg_left (dualAux_3 v) hLogEqLogLeLog_11, mul_le_mul_of_nonneg_right expE X,
      mul_nonneg (pow_nonneg k.cast_nonneg 3) X]
  ·
    have node : ht p = Real.log |(E.u v₀ p : ℝ)| + Real.log |((p.2 / p.1 : ℚ) : ℝ)| := by
      have u : E.u v₀ p = p.1 := by simp [SuppDeg.u, hvAux]
      have h₁ : (p.1 : ℝ) ≠ 0 := Int.cast_ne_zero.2 (u ▸ IsCoprimeInt.valNeZero23 E hp v₀)
      have h₂ : (p.2 : ℝ) ≠ 0 := Int.cast_ne_zero.2 (by omega)
      simp [u, IsCoprimeInt.log15 h, Real.log_div h₂ h₁]
    have := mid (fun v => if v = v₀ then Real.log |((p.2 / p.1 : ℚ) : ℝ)| else 0)
      (fun v => if v ≠ v₀ then max (ht p - Real.log |(E.u v p : ℝ)|) 0 else 0) (fun v => by positivity) fun v => by
        by_cases e : v = v₀
        · simp [e, node]
        · simpa only [ne_eq, e, not_false_eq_true, ite_true, ite_false] using hMaxEq_3 v
    have main := inf v₀ hvAux h
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, ← Finset.sum_filter] at this
    rw [show d.logBd16 (E.rHBd (atTopElim p)) (E.z v₀) (k * R) R = d.logBd16 _ _ E.sumR (E.R v₀) by rw [sumR, hR]]
    linarith
end ArakDeg
end APF
end
end

/- P.M65319 -/
/- 通过矩阵描述子模序列，比较其秩与极限。 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
/-- 汇集𝒰、le等数据。 -/
structure WordScale where
  𝒰 : Ultrafilter ℕ
  le : (𝒰 : Filter ℕ) ≤ atTop
  u : ℕ → ℝ
  tendstoGtHyperfilter : Tendsto u 𝒰 atTop
/-- 按条件分段定义expAux_19。 -/
def expAux_19 (u ϑ : ℝ) : ℚ := if 0 ≤ ϑ then ⌈Real.exp (ϑ * u)⌉ else (⌈Real.exp (-ϑ * u)⌉ : ℚ)⁻¹
namespace WordMatrices
/-- 由Int.ceil_pos.2推出指数的上界。 -/
theorem expStrictBound_14 (x : ℝ) : (0 : ℚ) < ⌈Real.exp x⌉ := by exact_mod_cast Int.ceil_pos.2 (Real.exp_pos x)
/-- 由expAux_19推出expAux_19为正。 -/
theorem expPos_2 (u ϑ : ℝ) : 0 < expAux_19 u ϑ := by
  unfold expAux_19
  split_ifs
  exacts [expStrictBound_14 _, inv_pos.2 (expStrictBound_14 _)]
/-- 由线性关系推出对数的上界。 -/
theorem logBound_392 {x : ℝ} (hx : 0 ≤ x) : |Real.log (⌈Real.exp x⌉ : ℤ) - x| ≤ Real.log 2 := by
  have h₁ : Real.exp x ≤ (⌈Real.exp x⌉ : ℤ) := Int.le_ceil _
  have h₂ : ((⌈Real.exp x⌉ : ℤ) : ℝ) ≤ 2 * Real.exp x := by
    linarith [Int.ceil_lt_add_one (Real.exp x), Real.one_le_exp hx]
  have h₃ := Real.log_le_log (Real.exp_pos x) h₁
  have h₄ := Real.log_le_log ((Real.exp_pos x).trans_le h₁) h₂
  rw [Real.log_mul two_ne_zero (Real.exp_pos x).ne'] at h₄
  rw [Real.log_exp] at h₃ h₄
  rw [abs_of_nonneg (sub_nonneg.2 h₃)]
  linarith
/-- 整理多项式得对数的上界。 -/
theorem logBound_138 {u : ℝ} (hu : 0 ≤ u) (ϑ : ℝ) : |Real.log (expAux_19 u ϑ) - ϑ * u| ≤ Real.log 2 := by
  unfold expAux_19
  split_ifs with h
  · simpa using logBound_392 (mul_nonneg h hu)
  · have := logBound_392 (mul_nonneg (neg_nonneg.2 (not_le.1 h).le) hu)
    rw [Rat.cast_inv, Real.log_inv, Rat.cast_intCast, ← abs_neg]
    convert this using 2
    ring
variable {σ : WordScale}
/-- 验证σ.u为正。 -/
theorem lamBd2 (σ : WordScale) : ∀ᶠ J in (σ.𝒰 : Filter ℕ), 0 < σ.u J := σ.tendstoGtHyperfilter.eventually_gt_atTop 0
/-- 由const_mul_atTop推出乘积的上界。 -/
theorem cLeMul (σ : WordScale) (C : ℝ) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ J in (σ.𝒰 : Filter ℕ), C ≤ ε * σ.u J :=
  (σ.tendstoGtHyperfilter.const_mul_atTop hε).eventually_ge_atTop C
/-- 要求乘积的上界。 -/
def FilterCond_4 (σ : WordScale) (f g : ℕ → ℝ) : Prop := ∀ ε > 0, ∀ᶠ J in (σ.𝒰 : Filter ℕ), f J ≤ g J + ε * σ.u J
section FilterCond_4
variable {f g h : ℕ → ℝ} {a b : ℝ}
/-- 由hε推出FilterCond_4。 -/
theorem FilterCond_4.aAux {K : ℝ} (hK : 0 < K) (H : ∀ ε > 0, ∀ᶠ J in (σ.𝒰 : Filter ℕ), f J ≤ g J + K * (ε * σ.u J)) :
    FilterCond_4 σ f g := fun ε hε => (H (ε / K) (div_pos hε hK)).mono fun J hJA => by
  rwa [← mul_assoc, mul_div_cancel₀ _ hK.ne'] at hJA
/-- 由线性关系推出FilterCond_4。 -/
theorem FilterCond_4.trans (h₁ : FilterCond_4 σ f g) (h₂ : FilterCond_4 σ g h) : FilterCond_4 σ f h :=
  .aAux two_pos fun ε hε => by
    filter_upwards [h₁ ε hε, h₂ ε hε] with J h₁ h₂
    linarith
/-- 沿滤子验证商的上界。 -/
theorem FilterCond_4.addBd22 (H : FilterCond_4 σ f g) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ J in (σ.𝒰 : Filter ℕ), f J / σ.u J ≤ g J / σ.u J + ε := by
  filter_upwards [H ε hε, lamBd2 σ] with J hJA pos
  rwa [div_add' _ _ _ pos.ne', div_le_div_iff_of_pos_right pos]
/-- 由hε推出大小关系。 -/
theorem FilterCond_4.limBd (H : FilterCond_4 σ f g) (hf : Tendsto (fun J => f J / σ.u J) σ.𝒰 (𝓝 a))
    (hg : Tendsto (fun J => g J / σ.u J) σ.𝒰 (𝓝 b)) : a ≤ b :=
  le_of_forall_pos_le_add fun ε hε => le_of_tendsto_of_tendsto hf (hg.add_const ε) (H.addBd22 hε)
/-- 由线性关系推出Tendsto。 -/
theorem tendstoGt_20 (h₁ : FilterCond_4 σ f g) (h₂ : FilterCond_4 σ g h) (hf : Tendsto (fun J => f J / σ.u J) σ.𝒰 (𝓝 a))
    (hh : Tendsto (fun J => h J / σ.u J) σ.𝒰 (𝓝 b)) :
    Tendsto (fun J => g J / σ.u J) σ.𝒰 (𝓝 (ultralimit σ.𝒰 fun J => g J / σ.u J)) := by
  refine tendstoTendstoGt σ.𝒰 (C := |a| + |b| + 2) ?_
  filter_upwards [h₁.addBd22 one_pos, h₂.addBd22 one_pos, hf.eventually (lt_mem_nhds (sub_one_lt a)),
    hh.eventually (gt_mem_nhds (lt_add_one b))] with J h₁ h₂ h₃ h₄
  refine abs_le.2 ⟨?_, ?_⟩ <;> linarith [neg_abs_le a, le_abs_self b, abs_nonneg a, abs_nonneg b]
/-- 由hg推出Tendsto。 -/
theorem tendstoGt_13 (h₁ : FilterCond_4 σ f g) (h₂ : FilterCond_4 σ g f) (hf : Tendsto (fun J => f J / σ.u J) σ.𝒰 (𝓝 a)) :
    Tendsto (fun J => g J / σ.u J) σ.𝒰 (𝓝 a) := by
  have hg := tendstoGt_20 h₁ h₂ hf hf
  rwa [le_antisymm (h₁.limBd hf hg) (h₂.limBd hg hf)]
/-- 由congr'推出Tendsto。 -/
theorem tendstoGtMul_2 (σ : WordScale) (a : ℝ) : Tendsto (fun J => a * σ.u J / σ.u J) σ.𝒰 (𝓝 a) :=
  tendsto_const_nhds.congr' ((lamBd2 σ).mono fun _ hJA => (mul_div_cancel_right₀ _ hJA.ne').symm)
/-- 由线性关系推出Tendsto。 -/
theorem tendstoGtLog_9 (σ : WordScale) (ϑ : ℝ) :
    Tendsto (fun J => Real.log (expAux_19 (σ.u J) ϑ) / σ.u J) σ.𝒰 (𝓝 ϑ) := by
  refine tendstoGt_13 (fun ε hε => ?_) (fun ε hε => ?_) (tendstoGtMul_2 σ ϑ) <;>
  filter_upwards [lamBd2 σ, cLeMul σ (Real.log 2) hε] with J pos hJA <;>
  linarith [abs_le.1 (logBound_138 pos.le ϑ)]
end FilterCond_4
/-- 要求所需的c存在。 -/
def SmSmH2 (σ : WordScale) (m : ℕ → ℕ) : Prop := ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), (m J : ℝ) ^ 3 ≤ c * σ.u J
section SmSmH2
variable {m m' : ℕ → ℕ}
/-- 由cLeMul推出SmSmH2。 -/
theorem kGt (σ : WordScale) (k : ℕ) : SmSmH2 σ fun _ => k :=
  ⟨1, cLeMul σ _ one_pos⟩
/-- 由多项式不等式推出SmSmH2。 -/
theorem SmSmH2.add (h : SmSmH2 σ m) (h' : SmSmH2 σ m') : SmSmH2 σ fun J => m J + m' J := by
  obtain ⟨c, h⟩ := h
  obtain ⟨c', h'⟩ := h'
  refine ⟨4 * (c + c'), ?_⟩
  filter_upwards [h, h'] with J h h'
  have : ((m J : ℝ) + m' J) ^ 3 ≤ 4 * ((m J : ℝ) ^ 3 + (m' J : ℝ) ^ 3) := by
    nlinarith [mul_nonneg (add_nonneg (Nat.cast_nonneg (α := ℝ) (m J)) (Nat.cast_nonneg (m' J)))
      (sq_nonneg ((m J : ℝ) - m' J))]
  push_cast
  linarith
/-- 用归纳法证明属于给定集合。 -/
theorem SmSmH2.mprA {κ : Type} (s : Finset κ) {m : κ → ℕ → ℕ} (h : ∀ i, SmSmH2 σ (m i)) :
    SmSmH2 σ fun J => ∑ i ∈ s, m i J := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using kGt σ 0
  | insert i s hi ih => simpa only [Finset.sum_insert hi] using (h i).add ih
/-- 由多项式不等式推出所需的C存在。 -/
theorem mulLePow_70 {δ : ℝ} (hδ : 0 < δ) : ∃ C : ℝ, ∀ m : ℕ, m * lamBinEnt m ≤ δ * (m : ℝ) ^ 3 + C := by
  have lim : Tendsto (fun m : ℕ => Real.log (2 * m) / m) atTop (𝓝 0) := by
    have h := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos)).const_mul 2
    rw [mul_zero] at h
    refine h.congr fun m => ?_
    simp only [Function.comp, id]
    rw [mul_div_assoc', mul_div_mul_left _ _ two_ne_zero]
  obtain ⟨k, hk⟩ := eventually_atTop.1 ((lim.eventually (gt_mem_nhds hδ)).and (eventually_gt_atTop 0))
  refine ⟨k * lamBinEnt k, fun m => ?_⟩
  rcases le_total k m with h | h
  · have pos : (0 : ℝ) < m := by exact_mod_cast (hk m h).2
    have := mul_le_mul_of_nonneg_left ((div_lt_iff₀ pos).1 (hk m h).1).le (mul_pos pos pos).le
    have := mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (valNonneg22 k)
    rw [lamBinEnt]
    nlinarith
  · have : (m : ℝ) * lamBinEnt m ≤ k * lamBinEnt k :=
      mul_le_mul (by exact_mod_cast h) (monotone4 h) (valNonneg22 m) (Nat.cast_nonneg k)
    have : 0 ≤ δ * (m : ℝ) ^ 3 := by positivity
    linarith
/-- 由线性关系推出FilterCond_4。 -/
theorem SmSmH2.filterCondGtZero (h : SmSmH2 σ m) : FilterCond_4 σ (fun J => m J * lamBinEnt (m J)) fun _ => 0 := by
  obtain ⟨c, h⟩ := h
  refine .aAux (K := |c| + 1) (by positivity) fun ε hε => ?_
  obtain ⟨C, hC⟩ := mulLePow_70 hε
  filter_upwards [h, lamBd2 σ, cLeMul σ C hε] with J hJA pos hMulEqMulLeMulOfNonnegRight
  have := mul_le_mul_of_nonneg_left (hJA.trans (mul_le_mul_of_nonneg_right (le_abs_self c) pos.le)) hε.le
  linarith [hC (m J)]
/-- 沿滤子验证lamBinEnt的上界。 -/
theorem SmSmH2.logBd25 (h : SmSmH2 σ m) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ J in (σ.𝒰 : Filter ℕ), lamBinEnt (m J) ≤ ε * σ.u J := by
  filter_upwards [h.filterCondGtZero ε hε] with J hJA
  refine le_trans ?_ (hJA.trans_eq (zero_add _))
  rcases (m J).eq_zero_or_pos with e | pos
  · simp [e, lamBinEnt]
  · exact le_mul_of_one_le_left (valNonneg22 _) (by exact_mod_cast pos)
/-- 由线性关系推出指数的上界。 -/
theorem SmSmH2.expBd9 (h : SmSmH2 σ m) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ J in (σ.𝒰 : Filter ℕ), (m J : ℝ) ≤ Real.exp (ε * σ.u J) := by
  filter_upwards [h.logBd25 hε, lamBd2 σ] with J hJA pos
  rcases (m J).eq_zero_or_pos with e | hm
  · rw [e, Nat.cast_zero]
    positivity
  · have hm : (1 : ℝ) ≤ m J := by exact_mod_cast hm
    rw [← Real.log_le_iff_le_exp (by linarith)]
    refine le_trans ((Real.log_le_log (y := 2 * m J) (by linarith) (by linarith)).trans ?_) hJA
    exact le_mul_of_one_le_left (Real.log_nonneg (by linarith)) hm
end SmSmH2
/-- 要求指数的上界。 -/
def FilterExpCond_4 (σ : WordScale) (a : ℝ) (c : ℕ → ℚ) : Prop :=
  ∀ ε > 0, ∀ᶠ J in (σ.𝒰 : Filter ℕ), |(c J : ℝ)| ≤ Real.exp ((a + ε) * σ.u J)
/-- 要求StepLog2。 -/
def FilterExpCond (σ : WordScale) (a : ℝ) {ι κ : ℕ → Type} (g : ∀ J, Matrix (κ J) (ι J) ℚ) : Prop :=
  ∀ ε > 0, ∀ᶠ J in (σ.𝒰 : Filter ℕ), StepLog2 (g J) (Real.exp ((a + ε) * σ.u J))
section FilterExpCond
variable {ι ι' κ κ' μ : ℕ → Type} {a b : ℝ} {c c' : ℕ → ℚ} {g g' : ∀ J, Matrix (κ J) (ι J) ℚ}
/-- 由线性关系推出指数的上界。 -/
theorem cLeExp (σ : WordScale) (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ J in (σ.𝒰 : Filter ℕ), C ≤ Real.exp (ε * σ.u J) :=
  (cLeMul σ C hε).mono fun J hJA => by linarith [Real.add_one_le_exp (ε * σ.u J)]
/-- 改写后证明指数恒等式。 -/
theorem expEq_92 (a b ε u : ℝ) :
    Real.exp ((a + ε / 2) * u) * Real.exp ((b + ε / 2) * u) = Real.exp ((a + b + ε) * u) := by
  rw [← Real.exp_add]
  ring_nf
/-- 化简后证明FilterExpCond_4。 -/
theorem xGt (σ : WordScale) (x : ℚ) : FilterExpCond_4 σ 0 fun _ => x := fun ε hε => by
  simpa using cLeExp σ _ hε
/-- 借助单调性证明FilterExpCond_4。 -/
theorem FilterExpCond_4.mul (h : FilterExpCond_4 σ a c) (h' : FilterExpCond_4 σ b c') : FilterExpCond_4 σ (a + b) fun J => c J * c' J := fun ε hε => by
  filter_upwards [h _ (half_pos hε), h' _ (half_pos hε)] with J h h'
  rw [Rat.cast_mul, abs_mul, ← expEq_92]
  gcongr
/-- 由线性关系推出FilterExpCond_4。 -/
theorem filterUpwardsLog_2 (pos : ∀ J, 0 < c J) (h : ∀ᶠ J in (σ.𝒰 : Filter ℕ), Real.log (c J) ≤ a * σ.u J + Real.log 2) :
    FilterExpCond_4 σ a c := fun ε hε => by
  filter_upwards [h, cLeMul σ (Real.log 2) hε] with J h hJA
  have : (0 : ℝ) < c J := by exact_mod_cast pos J
  rw [abs_of_pos this, ← Real.log_le_iff_le_exp this]
  linarith
/-- 由线性关系推出FilterExpCond_4。 -/
theorem expGt_9 (σ : WordScale) (ϑ : ℝ) : FilterExpCond_4 σ ϑ fun J => expAux_19 (σ.u J) ϑ :=
  filterUpwardsLog_2 (fun _ => expPos_2 _ _) <| (lamBd2 σ).mono fun J hJA => by
    linarith [(abs_le.1 (logBound_138 hJA.le ϑ)).2]
/-- 由线性关系推出FilterExpCond_4。 -/
theorem expGt_7 (σ : WordScale) (ϑ : ℝ) : FilterExpCond_4 σ (-ϑ) fun J => (expAux_19 (σ.u J) ϑ)⁻¹ :=
  filterUpwardsLog_2 (fun _ => inv_pos.2 (expPos_2 _ _)) <| (lamBd2 σ).mono fun J hJA => by
    rw [Rat.cast_inv, Real.log_inv]
    linarith [(abs_le.1 (logBound_138 hJA.le ϑ)).1]
/-- 借助单调性证明FilterExpCond。 -/
theorem FilterExpCond.mono (h : FilterExpCond σ a g) (le : a ≤ b) : FilterExpCond σ b g := fun ε hε => by
  filter_upwards [h ε hε, lamBd2 σ] with J h pos k i
  exact (h k i).trans (by gcongr)
/-- 由线性关系推出FilterExpCond。 -/
theorem filterUpwardsLamBound (h : ∀ᶠ J in (σ.𝒰 : Filter ℕ), StepLog2 (g J) (Real.exp (a * σ.u J))) : FilterExpCond σ a g :=
  fun ε hε => by
    filter_upwards [h, lamBd2 σ] with J h pos k i
    exact (h k i).trans (by gcongr; linarith)
/-- 沿滤子验证FilterExpCond。 -/
theorem filterUpwardsZeroAdd {C : ℝ} (h : ∀ J k i, |(g J k i : ℝ)| ≤ C) : FilterExpCond σ 0 g := fun ε hε => by
  filter_upwards [cLeExp σ C hε] with J hJA k i
  rw [zero_add]
  exact (h J k i).trans hJA
/-- 化简后证明FilterExpCond。 -/
theorem matrixGt_19 : FilterExpCond σ a fun J => (0 : Matrix (κ J) (ι J) ℚ) :=
  fun _ _ => .of_forall fun _ _ _ => by simp [Real.exp_nonneg]
/-- 化简后证明FilterExpCond。 -/
theorem selGt_2 (f : ∀ J, κ J → ι J) : FilterExpCond σ 0 fun J => selA ℚ (f J) :=
  filterUpwardsZeroAdd (C := 1) fun J k i => by unfold selA; split_ifs <;> simp
/-- 由定义得FilterExpCond。 -/
theorem pGt {ρ ρ' : Type} [Finite ρ] [Finite ρ'] (p : Matrix ρ' ρ ℚ) : FilterExpCond σ 0 fun _ => p := by
  obtain ⟨C, hC⟩ := Finite.bddAbove_range fun q : ρ' × ρ => |(p q.1 q.2 : ℝ)|
  exact filterUpwardsZeroAdd fun _ k i => hC ⟨(k, i), rfl⟩
/-- 由hε推出FilterExpCond。 -/
theorem FilterExpCond.transposeGt (h : FilterExpCond σ a g) : FilterExpCond σ a fun J => (g J).transpose :=
  fun ε hε => (h ε hε).mono fun _ hJA k i => hJA i k
/-- 沿滤子验证FilterExpCond。 -/
theorem FilterExpCond.smul (hc : FilterExpCond_4 σ a c) (h : FilterExpCond σ b g) : FilterExpCond σ (a + b) fun J => c J • g J := fun ε hε => by
  filter_upwards [hc _ (half_pos hε), h _ (half_pos hε)] with J hc h k i
  rw [Matrix.smul_apply, smul_eq_mul, Rat.cast_mul, abs_mul, ← expEq_92]
  exact mul_le_mul hc (h k i) (abs_nonneg _) (Real.exp_nonneg _)
/-- 由线性关系推出FilterExpCond。 -/
theorem FilterExpCond.add (h : FilterExpCond σ a g) (h' : FilterExpCond σ a g') : FilterExpCond σ a fun J => g J + g' J := fun ε hε => by
  filter_upwards [h _ (half_pos hε), h' _ (half_pos hε), cLeExp σ 2 (half_pos hε)] with J h h' two k i
  have e := expEq_92 a 0 ε (σ.u J)
  rw [add_zero, zero_add] at e
  rw [Matrix.add_apply, Rat.cast_add, ← e]
  have := mul_le_mul_of_nonneg_left two (Real.exp_nonneg ((a + ε / 2) * σ.u J))
  linarith [abs_add_le (g J k i : ℝ) (g' J k i), h k i, h' k i]
/-- 借助单调性证明FilterExpCond。 -/
theorem FilterExpCond.mul [∀ J, Fintype (κ J)] (cardGt2 : SmSmH2 σ fun J => Fintype.card (κ J)) {s : ∀ J, Matrix (μ J) (κ J) ℚ}
    (hs : FilterExpCond σ a s) (h : FilterExpCond σ b g) : FilterExpCond σ (a + b) fun J => s J * g J := fun ε hε => by
  have hε' := half_pos (half_pos hε)
  filter_upwards [hs _ hε', h _ hε', cardGt2.expBd9 (half_pos hε)] with J hs h hm k i
  have e := expEq_92 (a + b) 0 ε (σ.u J)
  rw [add_zero, zero_add] at e
  rw [Matrix.mul_apply, Rat.cast_sum, ← e, mul_comm]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ (Real.exp ((a + b + ε / 2) * σ.u J)) fun j _ => ?_).trans ?_
  · rw [Rat.cast_mul, abs_mul, ← expEq_92]
    exact mul_le_mul (hs k j) (h j i) (abs_nonneg _) (Real.exp_nonneg _)
  · rw [nsmul_eq_mul, Finset.card_univ]
    gcongr
/-- 沿滤子验证FilterExpCond。 -/
theorem FilterExpCond.matrixGt_21 {g' : ∀ J, Matrix (κ J) (ι' J) ℚ} (h : FilterExpCond σ a g) (h' : FilterExpCond σ a g') :
    FilterExpCond σ a fun J => Matrix.fromCols (g J) (g' J) := fun ε hε => by
  filter_upwards [h ε hε, h' ε hε] with J h h' k i
  cases i
  exacts [h _ _, h' _ _]
/-- 由hε推出FilterExpCond。 -/
theorem FilterExpCond.matGt2 {I : Type} [Finite I] {ι : I → ℕ → Type} {g : ∀ i J, Matrix (κ J) (ι i J) ℚ}
    (h : ∀ i, FilterExpCond σ a (g i)) : FilterExpCond σ a fun J => Matrix.of fun k (p : Σ i, ι i J) => g p.1 J k p.2 :=
  fun ε hε => (eventually_all.2 fun i => h i ε hε).mono fun _ hJA k p => hJA p.1 k p.2
end FilterExpCond
end WordMatrices
end APF
end
end
