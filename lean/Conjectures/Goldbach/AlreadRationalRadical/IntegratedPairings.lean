import Conjectures.Goldbach.AlreadRationalRadical.FiltrationDistance
import Conjectures.Goldbach.AlreadRationalRadical.PartitionEntropy
import Conjectures.Goldbach.AlreadRationalRadical.ValuationsAndLinearGroups

/-! 将有界滤过的配对写成阶梯截面的积分，比较复合与卷积。
Project 11, Apache 2.0. Adapted for 4.36. Alpöge, anonymous collaborator and Claude. Readable edition by Andrew V. Sutherland. -/

/- P.M20270 -/
section
open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.L2F.IsUpperSnd
variable {ι:Type*} [DecidableEq ι]
/-- 将g展开为有限和 -/
def Filter2 (g:Finset ι → ℝ) (f:ι → ℝ) (P:Finset ι) (m:ι → ℝ):Prop :=
  ∀ c, g (P.filter fun i => c ≤ f i) = ∑ i ∈ P.filter fun i => c ≤ f i, m i
omit [DecidableEq ι] in
/-- 化简得g P=∑i∈P,m i -/
theorem Filter2.disjointUnionA {g:Finset ι → ℝ} {f:ι → ℝ} {P:Finset ι} {m:ι → ℝ} (h:Filter2 g f P m) :
    g P = ∑ i ∈ P, m i := by
  obtain ⟨c, hc⟩ := (P.finite_toSet.image f).bddBelow
  have e:(P.filter fun i => c ≤ f i) = P := Finset.filter_true_of_mem fun i hi => hc (mem_image_of_mem f hi)
  simpa only [e] using h c
/-- 逐项传递Filter2条件 -/
theorem Filter2.insertUpdate {g:Finset ι → ℝ} {f:ι → ℝ} {P:Finset ι} {m:ι → ℝ} (h:Filter2 g f P m) {a:ι}
    (ha:a ∉ P) (least: ∀ i ∈ P, f a ≤ f i) :
    Filter2 g f (insert a P) (Function.update m a (g (insert a P)-g P)) := fun c => by
  have toLexE: ∀ D ⊆ P, ∑ i ∈ D, Function.update m a (g (Insert.insert a P)-g P) i = ∑ i ∈ D, m i :=
    fun D hD => Finset.sum_congr rfl fun i hi => Function.update_of_ne (ne_of_mem_of_not_mem (hD hi) ha) _ _
  rw [Finset.filter_insert]
  split_ifs with hc
  · rw [Finset.filter_true_of_mem fun i hi => hc.trans (least i hi), Finset.sum_insert ha, toLexE P subset_rfl,
      Function.update_self, ← h.disjointUnionA, sub_add_cancel]
  · rw [toLexE _ (Finset.filter_subset _ _), h c]
/-- 对P归纳得∃m,Filter2 g f P m -/
theorem logPos6 {g:Finset ι → ℝ} (h0:g ∅ = 0) (f:ι → ℝ) (P:Finset ι): ∃ m, Filter2 g f P m := by
  induction P using Finset.induction_on_min_value f with
  | empty => exact ⟨0, fun c => by simpa using h0⟩
  | insert a P ha least ih => exact ih.elim fun m hm => ⟨_, hm.insertUpdate ha least⟩
/-- 选取m控制g D -/
theorem sumBd119 [PartialOrder ι] {g:Finset ι → ℝ} (h0:g ∅ = 0)
    (sup: ∀ D E:Finset ι, IsUpperSet (D:Set ι) → IsUpperSet (E:Set ι) → g D+g E ≤ g (D ∪ E)+g (D ∩ E))
    {f:ι → ℝ} (hf:StrictMono f) (P:Finset ι) (hP:IsUpperSet (P:Set ι)) :
    ∃ m, Filter2 g f P m ∧ ∀ D ⊆ P, IsUpperSet (D:Set ι) → g D ≤ ∑ i ∈ D, m i := by
  induction P using Finset.induction_on_min_value f with
  | empty => exact ⟨0, fun c => by simpa using h0, fun D hD _ => by simp [Finset.subset_empty.1 hD, h0]⟩
  | insert a P ha least ih =>
    have up:IsUpperSet (P:Set ι) := fun i j hij hi => by
      refine (Finset.mem_insert.1 (hP hij (Finset.mem_insert_of_mem hi))).resolve_left fun e => ?_
      subst e
      exact (hf (hij.lt_of_ne fun e => ha (e ▸ hi))).not_ge (least i hi)
    obtain ⟨m, hm, le⟩ := ih up
    refine ⟨_, hm.insertUpdate ha least, fun D hD hD' => ?_⟩
    have toLexE: ∑ i ∈ D ∩ P, Function.update m a (g (insert a P)-g P) i = ∑ i ∈ D ∩ P, m i :=
      Finset.sum_congr rfl fun i hi => Function.update_of_ne (ne_of_mem_of_not_mem (Finset.mem_inter.1 hi).2 ha) _ _
    have low := le (D ∩ P) Finset.inter_subset_right (Finset.coe_inter D P ▸ hD'.inter up)
    by_cases hPowBd85:a ∈ D
    · have union:D ∪ P = insert a P := (Finset.union_subset hD (Finset.subset_insert a P)).antisymm
        (Finset.insert_subset (Finset.mem_union_left P hPowBd85) Finset.subset_union_right)
      have inter:insert a (D ∩ P) = D := by rw [← Finset.inter_insert_of_mem hPowBd85, Finset.inter_eq_left.2 hD]
      have step := sup D P hD' up
      have sum := Finset.sum_insert (s := D ∩ P) (a := a) (f := Function.update m a (g (insert a P)-g P))
        (by simp [ha])
      rw [union] at step
      rw [inter, toLexE, Function.update_self] at sum
      linarith
    · have inter:D ∩ P = D := Finset.inter_eq_left.2 ((Finset.subset_insert_iff_of_notMem hPowBd85).1 hD)
      rwa [← toLexE, inter] at low
variable [Fintype ι]
/-- 用差定义univFilter25 -/
def univFilter25 (g:Finset ι → ℝ) (f:ι → ℝ) (a:ℝ):ℝ :=
  g (Finset.univ.filter fun i => a ≤ f i)-if a ≤ 0 then g Finset.univ else 0
omit [DecidableEq ι] in
/-- 逐点求univFilter25的值 -/
theorem univEqSum2 (m f:ι → ℝ):univFilter25 (fun D => ∑ i ∈ D, m i) f = fun a => ∑ i, m i*evRange (f i) a := by
  funext a
  simp only [univFilter25, evRange, mul_sub, Finset.sum_sub_distrib, Finset.sum_filter, mul_ite, mul_one, mul_zero]
  split_ifs <;> simp
omit [DecidableEq ι] in
/-- 改写证univFilter25可积 -/
theorem integrableGtSum (m f:ι → ℝ):Integrable (univFilter25 (fun D => ∑ i ∈ D, m i) f) := by
  rw [univEqSum2]
  exact integrable_finsetSum _ fun i _ => (intgGtVolume _).const_mul _
omit [DecidableEq ι] in
/-- 把积分化为求和 -/
theorem univEqSum (m f:ι → ℝ): ∫ a, univFilter25 (fun D => ∑ i ∈ D, m i) f a = ∑ i, m i*f i := by
  rw [univEqSum2, integral_finsetSum _ fun i _ => (intgGtVolume _).const_mul _]
  simp only [integral_const_mul, ioiEqPow]
omit [DecidableEq ι] in
/-- 比较univFilter25第1个输入 -/
theorem Filter2.univFilter3 {g:Finset ι → ℝ} {f m:ι → ℝ} (h:Filter2 g f Finset.univ m) :
    univFilter25 g f = univFilter25 (fun D => ∑ i ∈ D, m i) f := by
  funext a
  rw [univFilter25, univFilter25, h a, h.disjointUnionA]
/-- 改写证univFilter25可积 -/
theorem intgFilter {g:Finset ι → ℝ} (h0:g ∅ = 0) (f:ι → ℝ):Integrable (univFilter25 g f) := by
  obtain ⟨m, hm⟩ := logPos6 h0 f Finset.univ
  rw [hm.univFilter3]
  exact integrableGtSum m f
/-- 由univEqSum推得univFilterBd -/
theorem univFilterBd [PartialOrder ι] {g:Finset ι → ℝ} (h0:g ∅ = 0)
    (sup: ∀ D E:Finset ι, IsUpperSet (D:Set ι) → IsUpperSet (E:Set ι) → g D+g E ≤ g (D ∪ E)+g (D ∩ E))
    {f f':ι → ℝ} (hf:Monotone f) (hf':Monotone f') (strict:StrictMono fun i => f i+f' i) :
    (∫ a, univFilter25 g f a) + ∫ a, univFilter25 g f' a ≤ ∫ a, univFilter25 g (fun i => f i+f' i) a := by
  obtain ⟨m, hm, le⟩ := sumBd119 h0 sup strict Finset.univ (by simpa using isUpperSet_univ)
  have bound: ∀ u:ι → ℝ, Monotone u → ∫ a, univFilter25 g u a ≤ ∑ i, m i*u i := fun u hu => by
    rw [← univEqSum]
    refine integral_mono (intgFilter h0 u) (integrableGtSum m u) fun a => ?_
    rw [univFilter25, univFilter25, hm.disjointUnionA]
    refine sub_le_sub_right (le _ (Finset.subset_univ _) fun i j hij hi => ?_) _
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, mem_ofPred_eq] at hi ⊢
    exact hi.trans (hu hij)
  rw [hm.univFilter3, univEqSum]
  simp only [mul_add, Finset.sum_add_distrib]
  exact add_le_add (bound f hf) (bound f' hf')
end APF.L2F.IsUpperSnd
end
end

/- P.M54974 -/
section
open Filter Topology MeasureTheory Set
noncomputable section
namespace APF
namespace L2Pt
open RLat ShiftLat
variable {L:Type*} [Lattice L] [ShiftLat L] (F G H:L2Pt L)
/-- 推出0≤shiftedRank F G r -/
theorem valNonneg284 (r:ℝ):0 ≤ shiftedRank F G r := relNonneg _ _
/-- 子模系中shiftedRank反单调 -/
theorem antitone16:Antitone (shiftedRank F G) := fun _ _ h => relBd _ (G.monotoneGtShift h)
/-- 证shiftedRank对加法次可加 -/
theorem addBd423 (r r':ℝ):shiftedRank F H (r+r') ≤ shiftedRank F G r+shiftedRank G H r' := by
  have := relBd2 F.pt (ShiftLat.shift r G.pt) (ShiftLat.shift (r+r') H.pt)
  rwa [shift_add, rel14, ← shift_add] at this
/-- 将shiftedRank化为和 -/
theorem int17 (r:ℝ):shiftedRank F G (-r) = shiftedRank G F r+(F.intE-G.intE)+r*rank L := by
  have h := subEqRel F.pt (ShiftLat.shift (-r) G.pt)
  have back:ShiftLat.shift r (ShiftLat.shift (-r) G.pt) = G.pt := by rw [shift5, shiftEqA2]
  rw [val_shift, ← rel14 r (ShiftLat.shift (-r) G.pt), back] at h
  simp only [shiftedRank, intE]
  linarith
/-- 推出shiftedRank F F r=0 -/
theorem valEqZero266 {r:ℝ} (hr:0 ≤ r):shiftedRank F F r = 0 := relEqZero (F.chain r hr)
/-- 用(r'-r)*rank L控制差 -/
theorem subLeRank {r r':ℝ} (h:r ≤ r'):shiftedRank F G r-shiftedRank F G r' ≤ (r'-r)*rank L := by
  have h₁ := addBd423 F G G r' (-(r'-r))
  rw [int17, valEqZero266 G (sub_nonneg.2 h), show r' + -(r'-r) = r by ring] at h₁
  linarith
/-- 线性组合证shiftedRank连续 -/
theorem cont38:Continuous (shiftedRank F G) := by
  refine (LipschitzWith.of_le_add_mul' (rank L) fun r r' => ?_).continuous
  have pos:0 ≤ rank L*dist r r' := mul_nonneg rankNonneg dist_nonneg
  rcases le_total r r' with h | h
  · rw [dist_comm, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 h)]
    linarith [subLeRank F G h]
  · linarith [antitone16 F G h]
/-- 改写估计和的上界 -/
theorem shiftBd3 {β β' γ γ':ℝ} (hβ:β ≤ β') (hγ:γ ≤ γ') :
    val (ShiftLat.shift β F.pt ⊓ ShiftLat.shift γ' G.pt)+val (ShiftLat.shift β' F.pt ⊓ ShiftLat.shift γ G.pt) ≤
    val (ShiftLat.shift β' F.pt ⊓ ShiftLat.shift γ' G.pt)+val (ShiftLat.shift β F.pt ⊓ ShiftLat.shift γ G.pt) := by
  have hF := F.monotoneGtShift hβ
  have hG := G.monotoneGtShift hγ
  rw [← val_sup_add_val_inf, inf_inf_inf_comm, inf_eq_left.2 hF, inf_eq_right.2 hG]
  exact add_le_add_left (strictMonotoneLe (sup_le (inf_le_inf_right _ hF) (inf_le_inf_left _ hG))) _
/-- 将val化为和 -/
theorem shiftEqInt2 (β γ:ℝ):val (ShiftLat.shift β F.pt ⊓ ShiftLat.shift γ G.pt) =
    F.intE+β*rank L-shiftedRank F G (γ-β) := by
  rw [shiftedRank, ← rel14 β, ← shift_add, add_sub_cancel, rel, val_shift, intE, sub_sub_cancel]
/-- 化简证线性组合验证ConvexOn -/
theorem convexIci:ConvexOn ℝ univ (shiftedRank F G) := by
  refine convexUniv2 (cont38 F G) fun r h pos => ?_
  have := shiftBd3 F G pos (le_add_of_nonneg_right pos:r ≤ r+h)
  simp only [shiftEqInt2, sub_zero, add_sub_cancel_right] at this
  linarith
/-- 改写证Ioi可积 -/
theorem intOnGtIoi11 {φ:ℝ → ℝ} (h:IntegrableOn φ (Ioi 0)) {t:ℝ} (ht:0 < t) :
    IntegrableOn (fun r => φ (t*r)) (Ioi 0) :=
  (integrableOn_Ioi_comp_mul_left_iff φ 0 ht).2 (by rwa [mul_zero])
/-- 改写证shiftedRank可积 -/
theorem intOnIoi2:IntegrableOn (shiftedRank F G) (Ioi 0) := by
  have mulReal:(0:ℝ) < 1/2 := one_half_pos
  refine ((intOnGtIoi11 F.integrableOn_rel_pt_shift_base mulReal).add (intOnGtIoi11 G.integrableOn_rel_base_shift_pt mulReal)).mono_nonneg
    (cont38 F G).aestronglyMeasurable (.of_forall (valNonneg284 F G)) (.of_forall fun r => ?_)
  have := addBd423 F o G (1/2*r) (1/2*r)
  rwa [← add_mul, add_halves, one_mul] at this
/-- 子模系中极限为零 -/
theorem tendstoTop11:Tendsto (shiftedRank F G) atTop (𝓝 0) :=
  tendstoTop10 (antitone16 F G) (valNonneg284 F G) (intOnIoi2 F G)
/-- 由zero_add推得tendstoGtRank -/
theorem tendstoGtRank:Tendsto (fun r => shiftedRank F G r+r*rank L) atBot (𝓝 (F.intE-G.intE)) := by
  have := ((tendstoTop11 G F).comp tendsto_neg_atBot_atTop).add_const (F.intE-G.intE)
  rw [zero_add] at this
  refine this.congr fun r => ?_
  have h := int17 F G (-r)
  rw [neg_neg] at h
  simp only [Function.comp, h]
  ring
/-- 子模系中有0≤l2Dist F G -/
theorem valNonneg85:0 ≤ l2Dist F G := Real.sqrt_nonneg _
/-- 以积分表示距离平方 -/
theorem powEqIoi2:l2Dist F G^2 = 2 * ∫ r in Ioi (0:ℝ), (shiftedRank F G r+shiftedRank G F r) :=
  Real.sq_sqrt (mul_nonneg zero_le_two (integral_nonneg fun r => add_nonneg (valNonneg284 F G r) (valNonneg284 G F r)))
/-- 用和控制幂 -/
theorem powBd851 {t t':ℝ} (ht:0 < t) (ht':0 < t') (sum:t+t' = 1) :
    l2Dist F H^2 ≤ l2Dist F G^2/t+l2Dist G H^2/t' := by
  have int: ∀ F G:L2Pt L, IntegrableOn (fun r => shiftedRank F G r+shiftedRank G F r) (Ioi 0) := fun F G =>
    (intOnIoi2 F G).add (intOnIoi2 G F)
  have scale: ∀ (F G:L2Pt L) {t:ℝ}, 0 < t →
      l2Dist F G^2/t = 2 * ∫ r in Ioi 0, (shiftedRank F G (t*r)+shiftedRank G F (t*r)) := fun F G t ht => by
    rw [integral_comp_mul_left_Ioi (fun r => shiftedRank F G r+shiftedRank G F r) 0 ht, mul_zero, powEqIoi2, smul_eq_mul]
    ring
  have i₁ := intOnGtIoi11 (int F G) ht
  have i₂ := intOnGtIoi11 (int G H) ht'
  rw [scale F G ht, scale G H ht', powEqIoi2, ← mul_add, ← integral_add i₁ i₂]
  refine mul_le_mul_of_nonneg_left (integral_mono (int F H) (i₁.add i₂) fun r => ?_) zero_le_two
  have h₁ := addBd423 F G H (t*r) (t'*r)
  have h₂ := addBd423 H G F (t'*r) (t*r)
  rw [← add_mul, sum, one_mul] at h₁
  rw [← add_mul, add_comm t', sum, one_mul] at h₂
  dsimp only
  linarith
/-- 清分母时用和控制l2Dist F H -/
theorem addBd215 (h₁:0 < l2Dist F G) (h₂:0 < l2Dist G H):l2Dist F H ≤ l2Dist F G+l2Dist G H := by
  have pos := add_pos h₁ h₂
  have := powBd851 F G H (div_pos h₁ pos) (div_pos h₂ pos) (by rw [← add_div, div_self pos.ne'])
  refine le_of_sq_le_sq (this.trans_eq ?_) pos.le
  field_simp
end L2Pt
end APF
end
end

/- P.M18389 -/
section
open Filter Topology MeasureTheory Set
noncomputable section
namespace APF
namespace L2Pt
open RLat ShiftLat
variable {L:Type*} [Lattice L] [ShiftLat L]
/-- 要求MesIntg含质量及mean -/
structure MesIntg (F G:L2Pt L) (μ:Measure ℝ):Prop where
  mass:μ univ = ENNReal.ofReal (rank L)
  integrable:Integrable (fun a => a) μ
  mean: ∫ a, a ∂μ = F.intE-G.intE
  max2: ∀ r, shiftedRank F G r = ∫ a, max (a-r) 0 ∂μ
/-- 选取μ使MesIntg F G μ -/
theorem exMassInt (F G:L2Pt L): ∃ μ, MesIntg F G μ := by
  obtain ⟨μ, mass, int, mean, eq⟩ :=
    IntgIsMes.univEqReal2 (convexIci F G) (tendstoTop11 F G) (tendstoGtRank F G)
  exact ⟨μ, mass, int, mean, fun r => (eq r).symm⟩
namespace MesIntg
variable {F G:L2Pt L} {μ:Measure ℝ} (h:MesIntg F G μ)
include h
/-- 推出IsFiniteMeasure μ -/
theorem isFinMes2:IsFiniteMeasure μ := ⟨h.mass ▸ ENNReal.ofReal_lt_top⟩
/-- 改写得μ.real univ=rank L -/
theorem realEqRank:μ.real univ = rank L := by rw [Measure.real, h.mass, ENNReal.toReal_ofReal rankNonneg]
/-- 将shiftedRank展开为积分 -/
theorem max15 (r:ℝ):shiftedRank G F r = ∫ a, max (-a-r) 0 ∂μ := by
  have := h.isFinMes2
  have e:(fun a:ℝ => max (-a-r) 0) = fun a => max (a - -r) 0-(a+r) := funext fun a => by
    rw [← max_sub_sub_right, max_comm]
    congr 1 <;> ring
  have lin:Integrable (fun a => a+r) μ := h.integrable.add (integrable_const r)
  rw [e, integral_sub (IntgIsMes.intgGtVolume h.integrable _) lin, ← h.max2,
    integral_add h.integrable (integrable_const r), integral_const, h.mean, h.realEqRank, int17, smul_eq_mul]
  ring
/-- 化简证幂可积 -/
theorem intgEqInt2 (s:ℝ) :
    Integrable (fun a => (a+s)^2) μ ∧ l2Dist (F.shift s) G^2 = ∫ a, (a+s)^2 ∂μ := by
  have := h.isFinMes2
  have e₁: ∀ r, shiftedRank (F.shift s) G r = ∫ a, max (a+s-r) 0 ∂μ := fun r => by
    have:shiftedRank (F.shift s) G r = shiftedRank F G (r-s) := by
      rw [shiftedRank, shiftedRank, ← rel14 s F.pt, ← shift_add, add_sub_cancel, shiftE2]
    simp only [this, h.max2, sub_sub_eq_add_sub]
  have e₂: ∀ r, shiftedRank G (F.shift s) r = ∫ a, max (-(a+s)-r) 0 ∂μ := fun r => by
    have:shiftedRank G (F.shift s) r = shiftedRank G F (s+r) := by rw [shiftedRank, shiftedRank, shiftE2, ← shift_add, add_comm]
    simp only [this, h.max15, neg_add', sub_sub]
  have key := IntgIsMes.intgEqIoi (X := fun a => a+s) (by fun_prop) (h.integrable.add (integrable_const s))
  simp only [← e₁, ← e₂] at key
  rw [powEqIoi2]
  exact (key ((intOnIoi2 _ _).add (intOnIoi2 _ _))).imp_right .symm
/-- 证明a^2可积 -/
theorem intgGtMes5:Integrable (fun a => a^2) μ := by simpa only [add_zero] using (h.intgEqInt2 0).1
/-- 化简得l2Dist F G^2=∫ a,a^2∂μ -/
theorem powEqIoi2:l2Dist F G^2 = ∫ a, a^2 ∂μ := by
  have zero:F.shift 0 = F := L2Pt.ext (shiftEqA _)
  simpa only [add_zero, zero] using (h.intgEqInt2 0).2
end MesIntg
/-- 用秩计算距离平方 -/
theorem shiftEqInt (s:ℝ) (F G:L2Pt L) :
    l2Dist (F.shift s) G^2 = l2Dist F G^2+2*s*(F.intE-G.intE)+s^2*rank L := by
  obtain ⟨μ, h⟩ := exMassInt F G
  have := h.isFinMes2
  have e:(fun a:ℝ => (a+s)^2) = fun a => a^2+2*s*a+s^2 := funext fun a => by ring
  have lin := h.integrable.const_mul (2*s)
  have distBd4:Integrable (fun a => a^2+2*s*a) μ := h.intgGtMes5.add lin
  rw [(h.intgEqInt2 s).2, e, integral_add distBd4 (integrable_const _), integral_add h.intgGtMes5 lin,
    integral_const_mul, integral_const, h.mean, h.realEqRank, h.powEqIoi2, smul_eq_mul, mul_comm (rank L)]
/-- 用积控制rkDist -/
theorem rankBd4 (F G:L2Pt L):rkDist F.pt G.pt ≤ √(rank L)*l2Dist F G := by
  obtain ⟨μ, h⟩ := exMassInt F G
  have := h.isFinMes2
  have e:rkDist F.pt G.pt = ∫ a, |a| ∂μ := by
    have:rkDist F.pt G.pt = shiftedRank F G 0+shiftedRank G F 0 := by simp only [shiftedRank, shiftEqA, rel2]
    rw [this, h.max2, h.max15, ← integral_add (IntgIsMes.intgGtVolume h.integrable 0)
      (IntgIsMes.intgGtVolume (X := fun a => -a) h.integrable.neg 0)]
    simp only [sub_zero, max_zero_add_max_neg_zero_eq_abs_self]
  have cs := IntgIsMes.intLeReal h.integrable h.intgGtMes5
  rwa [← e, h.realEqRank, ← h.powEqIoi2, Real.sqrt_sq (valNonneg85 F G)] at cs
/-- 改写得l2Dist F G≤δ*√(rank L) -/
theorem rankBd6 {F G:L2Pt L} {δ:ℝ} (hδ:0 ≤ δ) (h₁:shiftedRank F G δ = 0) (h₂:shiftedRank G F δ = 0) :
    l2Dist F G ≤ δ * √(rank L) := by
  obtain ⟨μ, h⟩ := exMassInt F G
  have := h.isFinMes2
  replace h₁ := (integral_eq_zero_iff_of_nonneg (fun a => le_max_right _ _)
    (IntgIsMes.intgGtVolume h.integrable δ)).1 ((h.max2 δ).symm.trans h₁)
  replace h₂ := (integral_eq_zero_iff_of_nonneg (fun a => le_max_right _ _)
    (IntgIsMes.intgGtVolume (X := fun a => -a) h.integrable.neg δ)).1 ((h.max15 δ).symm.trans h₂)
  have bound: ∫ a, a^2 ∂μ ≤ ∫ _, δ^2 ∂μ := by
    refine integral_mono_ae h.intgGtMes5 (integrable_const _) ?_
    filter_upwards [h₁, h₂] with a up down
    have up:a-δ ≤ 0 := max_eq_right_iff.1 up
    have down: -a-δ ≤ 0 := max_eq_right_iff.1 down
    exact sq_le_sq' (by linarith) (by linarith)
  rw [integral_const, h.realEqRank, ← h.powEqIoi2, smul_eq_mul] at bound
  refine le_of_sq_le_sq ?_ (by positivity)
  rwa [mul_pow, Real.sq_sqrt rankNonneg, mul_comm]
end L2Pt
end APF
end
end

/- P.M56139 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
universe u
namespace L2Pt
variable {L:Type*} [Lattice L] [ShiftLat L]
/-- 化简证双向比较得l2Dist F F=0 -/
theorem valEqZero601 (F:L2Pt L):l2Dist F F = 0 := le_antisymm (by
  simpa using rankBd6 le_rfl (valEqZero266 F le_rfl) (valEqZero266 F le_rfl))
  (valNonneg85 F F)
/-- 化简证l2Dist的对称性 -/
theorem addLeAntisymmEq (F G:L2Pt L):l2Dist F G = l2Dist G F := by simp only [l2Dist, add_comm]
/-- 用外延性得F=G -/
private theorem fEqG43 {F G:L2Pt L} (h:l2Dist F G ≤ 0):F = G :=
  L2Pt.ext (RLat.aEqB5 (le_antisymm
    ((rankBd4 F G).trans (mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg _) h)) (RLat.valNonneg8 _ _)))
/-- 用和控制l2Dist F H -/
theorem addBd437 (F G H:L2Pt L):l2Dist F H ≤ l2Dist F G+l2Dist G H := by
  rcases le_or_gt (l2Dist F G) 0 with h₁ | h₁
  · rw [fEqG43 h₁, valEqZero601, zero_add]
  rcases le_or_gt (l2Dist G H) 0 with h₂ | h₂
  · rw [fEqG43 h₂, valEqZero601, add_zero]
  exact addBd215 F G H h₁ h₂
/-- 子模系中有F=G -/
theorem fEqG28 {F G:L2Pt L} (h:l2Dist F G = 0):F = G := fEqG43 h.le
/-- 为L2Pt L给出MetricSpace -/
instance:MetricSpace (L2Pt L) where
  dist := l2Dist
  dist_self := valEqZero601
  dist_comm := addLeAntisymmEq
  dist_triangle := addBd437
  eq_of_dist_eq_zero := fEqG28
/-- 按定义，把dist F G化为积分 -/
theorem distEqIoi (F G:L2Pt L):dist F G = √(2 * ∫ r in Set.Ioi (0:ℝ), (shiftedRank F G r+shiftedRank G F r)) := rfl
/-- 使μ Set.univ与实数嵌入相等 -/
theorem univEqReal (F G:L2Pt L): ∃ μ:Measure ℝ, μ Set.univ = ENNReal.ofReal (ShiftLat.rank L) ∧
    (∀ r, shiftedRank F G r = ∫ a, max (a-r) 0 ∂μ) ∧ (∀ r, shiftedRank G F r = ∫ a, max (-a-r) 0 ∂μ) ∧
    dist F G^2 = ∫ a, a^2 ∂μ :=
  (exMassInt F G).imp fun _ h => ⟨h.mass, h.max2, h.max15, h.powEqIoi2⟩
/-- 子模系中shiftedRank可积 -/
theorem intOnIoi (F G:L2Pt L):IntegrableOn (shiftedRank F G) (Set.Ioi 0) := intOnIoi2 F G
/-- 用积控制RLat.rkDist -/
theorem rankBdL (F G:L2Pt L):RLat.rkDist F.pt G.pt ≤ √(ShiftLat.rank L)*dist F G := rankBd4 F G
/-- 子模系中intE连续 -/
theorem contInt:Continuous (intE:L2Pt L → ℝ) :=
  (LipschitzWith.of_dist_le' (K := √(ShiftLat.rank L)) fun F G =>
    (RLat.subBd F.pt G.pt).trans (rankBdL F G)).continuous
/-- 化简证平移保持距离 -/
theorem dist67 (s:ℝ) (F G:L2Pt L):dist (F.shift s) (G.shift s) = dist F G := by
  simp only [distEqIoi, shiftedRank, shiftE2, ShiftLat.shift5 _ s, ShiftLat.rel14]
/-- 用秩计算距离平方 -/
theorem dist43 (s:ℝ) (F G:L2Pt L) :
    dist (F.shift s) G^2 = dist F G^2+2*s*(F.intE-G.intE)+s^2*ShiftLat.rank L :=
  shiftEqInt s F G
/-- 把商化为和 -/
theorem distEqIoi2 (F H:L2Pt L):dist F H^2/2 =
    (∫ β in Set.Ioi (0:ℝ), (val H.pt-val (H.pt ⊓ ShiftLat.shift β F.pt))) +
    ∫ β in Set.Iic (0:ℝ), (val (ShiftLat.shift β F.pt)-val (H.pt ⊓ ShiftLat.shift β F.pt)) := by
  have low: ∀ β, val (ShiftLat.shift β F.pt)-val (H.pt ⊓ ShiftLat.shift β F.pt) = shiftedRank F H (-β) := fun β => by
    rw [shiftedRank, ← ShiftLat.rel14 β, ← ShiftLat.shift_add, add_neg_cancel, ShiftLat.shiftEqA, RLat.rel, inf_comm]
  simp only [low]
  rw [integral_comp_neg_Iic 0 (shiftedRank F H), neg_zero, show dist F H^2 = _ from powEqIoi2 F H,
    integral_add (intOnIoi F H) (intOnIoi H F), mul_div_cancel_left₀ _ two_ne_zero, add_comm]
  rfl
/-- 以平方根项估计距离 -/
theorem distLeRank {F G:L2Pt L} {δ:ℝ} (hδ:0 ≤ δ) (h₁:F.pt ≤ ShiftLat.shift δ G.pt)
    (h₂:G.pt ≤ ShiftLat.shift δ F.pt):dist F G ≤ δ * √(ShiftLat.rank L) :=
  rankBd6 hδ (RLat.relEqZero h₁) (RLat.relEqZero h₂)
variable {L':Type*} [Lattice L'] [ShiftLat L']
/-- 化简验证Isometry -/
theorem iso7 (f:L → L') (hi hvAux hs hb):Isometry (chainInfEqLeft f hi hvAux hs hb) :=
  Isometry.of_dist_eq fun F G => by simp only [distEqIoi, shiftedRank, chainInfEqLeft, ← hs, RLat.rel, ← hi, hvAux]
end L2Pt
end APF
end
end

/- P.M41972 -/
section
open Filter Topology MeasureTheory Set
noncomputable section
namespace APF
namespace L2Pt
open ShiftLat
variable {L:Type*} [Lattice L] [ShiftLat L]
/-- 改写证val可积 -/
private theorem intOnGtShift (F H:L2Pt L) :
    IntegrableOn (fun β => val (ShiftLat.shift β F.pt)-val (H.pt ⊓ ShiftLat.shift β F.pt)) (Iic 0) := by
  have h:IntegrableOn (shiftedRank F H) (Ioi (-0)) := by rw [neg_zero]; exact intOnIoi F H
  refine (integrableOn_Iic_iff_integrableOn_Iio).2 (h.comp_neg_Iio.congr_fun (fun β _ => ?_) measurableSet_Iio)
  have back:ShiftLat.shift β (ShiftLat.shift (-β) H.pt) = H.pt := by
    rw [← shift_add, add_neg_cancel, shiftEqA]
  dsimp only
  rw [shiftedRank, ← rel14 β, back, RLat.rel, inf_comm]
/-- 环化简，将商展开为积分 -/
theorem distEqShift (F H H':L2Pt L):(dist F H'^2-dist F H^2)/2 =
    ∫ β, (val (H.pt ⊓ ShiftLat.shift β F.pt)-val (H'.pt ⊓ ShiftLat.shift β F.pt) -
      if 0 < β then val H.pt-val H'.pt else 0) := by
  have high: ∀ H:L2Pt L, IntegrableOn (fun β => val H.pt-val (H.pt ⊓ ShiftLat.shift β F.pt)) (Ioi 0) :=
    fun H => intOnIoi H F
  have e₁:EqOn (fun β => (val (ShiftLat.shift β F.pt)-val (H'.pt ⊓ ShiftLat.shift β F.pt)) -
      (val (ShiftLat.shift β F.pt)-val (H.pt ⊓ ShiftLat.shift β F.pt)))
      (fun β => val (H.pt ⊓ ShiftLat.shift β F.pt)-val (H'.pt ⊓ ShiftLat.shift β F.pt) -
        if 0 < β then val H.pt-val H'.pt else 0) (Iic 0) := fun β hβ => by
    simp only [ite_eq_right (not_lt.2 (mem_Iic.1 hβ))]
    ring
  have e₂:EqOn (fun β => (val H'.pt-val (H'.pt ⊓ ShiftLat.shift β F.pt)) -
      (val H.pt-val (H.pt ⊓ ShiftLat.shift β F.pt)))
      (fun β => val (H.pt ⊓ ShiftLat.shift β F.pt)-val (H'.pt ⊓ ShiftLat.shift β F.pt) -
        if 0 < β then val H.pt-val H'.pt else 0) (Ioi 0) := fun β hβ => by
    simp only [ite_eq_left (mem_Ioi.1 hβ)]
    ring
  rw [← intervalIntegral.integral_Iic_add_Ioi
      (((intOnGtShift F H').sub (intOnGtShift F H)).congr_fun e₁ measurableSet_Iic)
      (((high H').sub (high H)).congr_fun e₂ measurableSet_Ioi),
    ← setIntegral_congr_fun measurableSet_Iic e₁, ← setIntegral_congr_fun measurableSet_Ioi e₂,
    integral_sub (intOnGtShift F H') (intOnGtShift F H), integral_sub (high H') (high H), sub_div,
    distEqIoi2, distEqIoi2]
  ring
end L2Pt
end APF
end
end

/- P.M28515 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
universe u
namespace RMA
/-- 环化简证f对数乘的封闭性 -/
theorem addEqMat2 {E X:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MetricSpace X] [RMA X]
    [CAT0 X] {C:Set E} (hC: ∀ (a:ℝ≥0), ∀ v ∈ C, (a:ℝ) • v ∈ C) (hC': ∀ v ∈ C, ∀ w ∈ C, v+w ∈ C)
    {f:E → X} (hf: ∀ v ∈ C, ∀ w ∈ C, dist (f v) (f w) = dist v w) (h0:f 0 = 0) {v w:E} (hvAux:v ∈ C)
    (hw:w ∈ C):f (v+w) = (APF.RMA.box (f v) (f w)) ∧ cPair (f v) (f w) = inner ℝ v w ∧
      ∀ a:ℝ≥0, f ((a:ℝ) • v) = a • f v := by
  have hz:(0:E) ∈ C := by simpa using hC 0 v hvAux
  have hn: ∀ u ∈ C, radius (f u) = ‖u‖ := fun u hu => by rw [radius, ← h0, hf u hu 0 hz, dist_zero_right]
  have hi: ∀ u ∈ C, ∀ u' ∈ C, cPair (f u) (f u') = inner ℝ u u' := fun u hu u' hu' => by
    rw [cPair, hn u hu, hn u' hu', hf u hu u' hu', dist_eq_norm, norm_sub_sq_real]; ring
  have hvw := hC' v hvAux w hw
  have hb:radius (APF.RMA.box (f v) (f w))^2 = ‖v+w‖ ^ 2 := by
    rw [powEqMat, hn v hvAux, hn w hw, hi v hvAux w hw, norm_add_sq_real]; ring
  refine ⟨wId (le_of_sq_le_sq (by rw [hb, hn _ hvw]) (valNN _)) (le_of_eq ?_), hi v hvAux w hw, fun a => ?_⟩
  · rw [hb, hi _ hvw v hvAux, hi _ hvw w hw, ← inner_add_right, real_inner_self_eq_norm_sq]
  · refine eq_of_dist_eq_zero ((pow_eq_zero_iff two_ne_zero).1 ?_)
    rw [intIoi, val3, matE2, hn _ (hC a v hvAux), hn v hvAux, hi _ (hC a v hvAux) v hvAux, real_inner_smul_left,
      real_inner_self_eq_norm_sq, norm_smul, Real.norm_of_nonneg a.coe_nonneg]
    ring
end RMA
end APF
end
end

/- P.M87624 -/
section
open Polynomial TensorProduct Matrix
noncomputable section
namespace APF.ResGeo.RatOnePt
variable {K:Type} [Field K] {W:Type} [AddCommGroup W] [Module K W] {m:ℕ}
/-- 要求g i j∈psIdl s -/
def SpecFunc (s:OnePoint K) (g:SpecialLinearGroup (Fin 2) (RatFunc K)):Prop := ∀ i j, g i j ∈ psIdl s
/-- 用映射定义coeffEqSupp -/
abbrev coeffEqSupp (g:SpecialLinearGroup (Fin 2) K):SpecialLinearGroup (Fin 2) (RatFunc K) :=
  SpecialLinearGroup.map (algebraMap K (RatFunc K)) g
/-- 由Units.mk0构造ratFunc34 -/
def ratFunc34 (c:K) (n:ℕ):(RatFunc K)ˣ := Units.mk0 (aevalId c^n) (pow_ne_zero n (evalNeZero c))
/-- 由Units.mk0构造ratFunc23 -/
def ratFunc23 (K:Type) [Field K] (n:ℕ):(RatFunc K)ˣ := Units.mk0 (RatFunc.X^n) (pow_ne_zero n RatFunc.X_ne_zero)
/-- 要求NullH含node及off -/
structure NullH {k:ℕ} (b:Fin k → K) (κ:Fin k → SpecialLinearGroup (Fin 2) K) (n:Fin k → ℕ) (G:ℕ)
    (g:SpecialLinearGroup (Fin 2) (RatFunc K)):Prop where
  node: ∀ v, ∃ r, SpecFunc (b v:OnePoint K) r ∧ g = coeffEqSupp (κ v)*specGroup2 (ratFunc34 (b v) (n v))*r
  off: ∀ s:K, (∀ v, s ≠ b v) → SpecFunc (s:OnePoint K) g
  infty: ∃ r, SpecFunc OnePoint.infty r ∧ g = r*specGroup2 (ratFunc23 K G)
/-- InlH含idem及suppE -/
structure InlH (K W:Type) [Field K] [AddCommGroup W] [Module K W] (m:ℕ) extends EndFunc K W m where
  idem: ∀ i, π i*π i = π i
  suppE: ∀ i j, i ≠ j → π i*π j = 0
  out: ∀ i ∉ Finset.Ico (-(m:ℤ)) m, π i = 0
  hAddEqMul: ∀ i (l:ℕ), π (i+l)*V l = V l*π i
  ϱ:SpecialLinearGroup (Fin 2) (RatFunc K) →* (Module.End (RatFunc K) (RatFunc K ⊗[K] W))ˣ
  hBaseChange: ∀ g, (ϱ (coeffEqSupp g)).1 = (ρ g).1.baseChange (RatFunc K)
  hRange3: ∀ β, (ϱ (specGroup β)).1 = ∑ l ∈ Finset.range (2*m+1), β^l • (V l).baseChange (RatFunc K)
  ratFunc_53: ∀ t:(RatFunc K)ˣ, (ϱ (specGroup2 t)).1 =
    ∑ i ∈ Finset.Ico (-(m:ℤ)) m, (t:RatFunc K)^(-2*i-1) • (π i).baseChange (RatFunc K)
  hMem_12: ∀ s g, SpecFunc s g → ∀ S, toEndFunc.DerMid S → ∀ w ∈ smFunc2 s S, (ϱ g).1 w ∈ smFunc2 s S
  specialLinearGroupRatFunc: ∀ (c:K) (g:SpecialLinearGroup (Fin 2) (RatFunc K)) (g₀:SpecialLinearGroup (Fin 2) K),
    (∀ i j, ElimDeg (c:OnePoint K) (g i j) ∧ g₀ i j = RatFunc.eval (RingHom.id K) c (g i j)) →
    ∀ w x, OneSm c w x → OneSm c ((ϱ g).1 w) ((ρ g₀).1 x)
namespace InlH
variable (R:InlH K W m)
/-- 用baseChange定义endFunc -/
abbrev endFunc (i:ℤ):Module.End (RatFunc K) (RatFunc K ⊗[K] W) := (R.π i).baseChange (RatFunc K)
/-- 核对(R.ϱ (g*g')).1 w与R.ϱ相等 -/
theorem mul705 (g g':SpecialLinearGroup (Fin 2) (RatFunc K)) (w) :
    (R.ϱ (g*g')).1 w = (R.ϱ g).1 ((R.ϱ g').1 w) := by rw [map_mul]; rfl
/-- 推出R.toEndFunc.DerMid⊤ -/
theorem endApply2:R.toEndFunc.DerMid ⊤ := fun _ => ⟨fun _ _ => trivial, fun _ _ => trivial⟩
/-- 分类求R.endFunc的值 -/
theorem endApplyEq (i j:ℤ) (w):R.endFunc i (R.endFunc j w) = if i = j then R.endFunc j w else 0 := by
  rw [← mul_apply_eq_comp, ← LinearMap.baseChange_mul]
  split_ifs with h
  · rw [h, R.idem]
  · simp [R.suppE i j h]
/-- 分类证核对R.ϱ与数乘相等 -/
theorem ratFunc4 (t:(RatFunc K)ˣ) {i:ℤ} {w} (h:R.endFunc i w = w) :
    (R.ϱ (specGroup2 t)).1 w = (t:RatFunc K)^(-2*i-1) • w := by
  by_cases hi:i ∈ Finset.Ico (-(m:ℤ)) m
  · rw [R.ratFunc_53, LinearMap.sum_apply, Finset.sum_eq_single_of_mem i hi, LinearMap.smul_apply, h]
    intro j _ hj
    rw [← h, LinearMap.smul_apply, R.endApplyEq, ite_eq_right hj, smul_zero]
  · obtain rfl:w = 0 := by rw [← h, endFunc, R.out i hi]; simp
    simp
variable {R}
/-- 推出(R.ϱ g).1 w∈smFunc c z -/
theorem nMemMem {c:K} {z:ℤ → Submodule K W} (hz: ∀ a, R.toEndFunc.DerMid (z a)) {g}
    (hg:SpecFunc (c:OnePoint K) g) {w} (hw:w ∈ smFunc c z):(R.ϱ g).1 w ∈ smFunc c z :=
  nMem5 _ _ (fun a _ hr _ hx => evalMem6 a (R.hMem_12 _ g hg _ (hz a) _ (smSpanMem hr hx))) hw
/-- 环化简证R.ϱ属于smFunc c z' -/
theorem ratFuncMem3 {c:K} {z z':ℤ → Submodule K W} {κ:SpecialLinearGroup (Fin 2) K} {n:ℕ}
    (hz: ∀ a i, ∀ x ∈ z a, (R.ρ κ).1 (R.π i x) ∈ z' (a+n*(2*i+1))) {w} (hw:w ∈ smFunc c z) :
    (R.ϱ (coeffEqSupp κ*specGroup2 (ratFunc34 c n))).1 w ∈ smFunc c z' := by
  refine nMem5 _ _ (fun a r hr x hx => ?_) hw
  rw [R.mul705, R.ratFunc_53, R.hBaseChange, LinearMap.sum_apply, map_sum, Finset.smul_sum]
  refine sum_mem fun i _ => ?_
  have e:aevalId c^(-a)*((ratFunc34 c n:(RatFunc K)ˣ):RatFunc K)^(-2*i-1) =
      aevalId c^(-(a+n*(2*i+1))) := by
    rw [ratFunc34, Units.val_mk0, ← zpow_natCast, ← zpow_mul (aevalId c), ← zpow_add₀ (evalNeZero c)]
    congr 1; ring
  rw [LinearMap.smul_apply, map_smul, smul_smul, e, LinearMap.baseChange_tmul, LinearMap.baseChange_tmul]
  exact evalMem3 _ hr (hz a i x hx)
variable {k:ℕ} {b:Fin k → K} {κ:Fin k → SpecialLinearGroup (Fin 2) K} {n:Fin k → ℕ} {G:ℕ}
  {g:SpecialLinearGroup (Fin 2) (RatFunc K)} {z z':Fin k → ℤ → Submodule K W}
/-- 用ratFuncMem3推出mvPS2 -/
theorem offNode (hg:NullH b κ n G g) (hs: ∀ v a, R.toEndFunc.DerMid (z v a))
    (hz: ∀ v a i, ∀ x ∈ z v a, (R.ρ (κ v)).1 (R.π i x) ∈ z' v (a+n v*(2*i+1))) {c i:ℤ} {w}
    (hw:mvPS2 b z c w) (hi:R.endFunc i w = w):mvPS2 b z' (c+G*(2*i+1)) ((R.ϱ g).1 w) := by
  refine ⟨fun v => ?_, fun s h => R.hMem_12 _ g (hg.off s h) _ R.endApply2 _ (hw.off s h), ?_⟩
  · obtain ⟨r, hr, rfl⟩ := hg.node v
    rw [R.mul705]
    exact ratFuncMem3 (hz v) (nMemMem (hs v) hr (hw.node v))
  · obtain ⟨r, hr, rfl⟩ := hg.infty
    have e:(RatFunc.X:RatFunc K)^(c+G*(2*i+1))*((ratFunc23 K G:(RatFunc K)ˣ):RatFunc K)^(-2*i-1) =
        RatFunc.X^c := by
      rw [ratFunc23, Units.val_mk0, ← zpow_natCast, ← zpow_mul (RatFunc.X : RatFunc K), ← zpow_add₀ RatFunc.X_ne_zero]
      congr 1; ring
    rw [R.mul705, R.ratFunc4 _ hi, ← map_smul, smul_smul, e]
    exact R.hMem_12 _ r hr _ R.endApply2 _ hw.infty
variable (R b z) in
/-- 取所给向量张成的子模 -/
def smFunc3 (G:ℕ) (c:ℤ):Submodule (RatFunc K) (RatFunc K ⊗[K] W) :=
  Submodule.span (RatFunc K) {w | ∃ i:ℤ, mvPS2 b z (c-G*(2*i+1)) w ∧ R.endFunc i w = w}
/-- 改写证R.endFunc属于R.smFunc3 -/
theorem addMem29 (hπ: ∀ v a i, ∀ x ∈ z v a, R.π i x ∈ z v a) {c:ℤ} (i:ℤ) {w} (hw:w ∈ gen b z c) :
    R.endFunc i w ∈ R.smFunc3 b z G (c+G*(2*i+1)) := by
  refine (Submodule.span_le (p := (R.smFunc3 b z G _).comap (R.endFunc i))).2 (fun w hw => ?_) hw
  refine Submodule.subset_span ⟨i, ?_, by rw [R.endApplyEq, ite_eq_left rfl]⟩
  rw [add_sub_cancel_right]
  exact mvPS2.baseChangeA hw _ fun v a => hπ v a i
/-- 线性组合证R.ϱ属于R.smFunc3 -/
theorem mulMem33 (hs: ∀ v a, R.toEndFunc.DerMid (z v a)) (t:(RatFunc K)ˣ) (β:RatFunc K) {c:ℤ} {w}
    (hw:w ∈ R.smFunc3 b z G c):(R.ϱ (specGroup2 t*specGroup β)).1 w ∈ R.smFunc3 b z G c := by
  have hV (l:ℕ): ∀ w ∈ R.smFunc3 b z G c, (R.V l).baseChange (RatFunc K) w ∈ R.smFunc3 b z G c := by
    refine (Submodule.span_le (p := (R.smFunc3 b z G c).comap _)).2 ?_
    rintro w ⟨i, hw, hi⟩
    refine Submodule.subset_span ⟨i+l, (hw.baseChangeA _ fun v a => (hs v a l).2).normLeSingle ?_, ?_⟩
    · have:(0:ℤ) ≤ G*l := by positivity
      linarith
    · rw [← mul_apply_eq_comp, ← LinearMap.baseChange_mul, R.hAddEqMul, LinearMap.baseChange_mul,
        mul_apply_eq_comp, hi]
  have hd: ∀ w ∈ R.smFunc3 b z G c, (R.ϱ (specGroup2 t)).1 w ∈ R.smFunc3 b z G c := by
    refine (Submodule.span_le (p := (R.smFunc3 b z G c).comap _)).2 ?_
    rintro w ⟨i, hw, hi⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, R.ratFunc4 t hi]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hw, hi⟩)
  rw [R.mul705, R.hRange3, LinearMap.sum_apply]
  exact hd _ (sum_mem fun l _ => Submodule.smul_mem _ _ (hV l w hw))
/-- 改写证R.ϱ属于gen -/
theorem mulGen (hg:NullH b κ n G g) (hs: ∀ v a, R.toEndFunc.DerMid (z v a))
    (hπ: ∀ v a i, ∀ x ∈ z v a, R.π i x ∈ z v a)
    (hz: ∀ v a i, ∀ x ∈ z v a, (R.ρ (κ v)).1 (R.π i x) ∈ z' v (a+n v*(2*i+1))) (t:(RatFunc K)ˣ)
    (β:RatFunc K) {c:ℤ} (i:ℤ) {w} (hw:w ∈ gen b z c) :
    (R.ϱ (g*(specGroup2 t*specGroup β))).1 (R.endFunc i w) ∈ gen b z' (c+G*(2*i+1)) := by
  rw [R.mul705]
  refine (Submodule.span_le (p := (gen b z' _).comap (R.ϱ g).1)).2 ?_
    (mulMem33 hs t β (addMem29 (G := G) hπ i hw))
  rintro u ⟨j, hu, hj⟩
  have := offNode hg hs hz hu hj
  rw [sub_add_cancel] at this
  exact Submodule.subset_span this
end InlH
end APF.ResGeo.RatOnePt
end
end

/- P.M65867 -/
section
open scoped NNReal
noncomputable section
namespace APF.RMA
variable {X:Type*} [MetricSpace X] [RMA X] [CAT0 X] {n n' m m' x y:X}
/-- 把box嵌套改为右结合 -/
theorem BindD.elimBoxEq2 (hn:(APF.RMA.box n n') = 0) (hm:(APF.RMA.box m m') = 0) (casesZero:BindD n n' x) (ny:BindD n n' y)
    (valuationBound:BindD m m' x) (my:BindD m m' y) (aeval0:BindD m m' n):(APF.RMA.box (APF.RMA.box x n) (APF.RMA.box y m)) = (APF.RMA.box (APF.RMA.box x y) (APF.RMA.box n m)) := by
  rw [← BindD.elimA hm (BindD.box hm valuationBound aeval0) my, boxMidEqL (APF.RMA.box x n), ← BindD.elimA hn ny casesZero, boxMidEqL y,
    BindD.elimA hm (BindD.box hm valuationBound my) aeval0]
/-- 改写证合并两次box运算 -/
theorem BindD.hnEq (hn:(APF.RMA.box n n') = 0) (casesZero:BindD n n' x) (ny:BindD n n' y) :
    (APF.RMA.box (APF.RMA.box x n) (APF.RMA.box y n')) = (APF.RMA.box x y) := by
  have hn':(APF.RMA.box n' n) = 0 := (boxMidEqL _ _).trans hn
  rw [BindD.elimBoxEq2 hn hn' casesZero ny casesZero.symm ny.symm (matSmul hn).symm, hn, boxEqTop]
/-- 改写证配对将box分解为和 -/
theorem BindD.matBd24 (hn:(APF.RMA.box n n') = 0) (hm:(APF.RMA.box m m') = 0) (casesZero:BindD n n' x) (ny:BindD n n' y)
    (nm:BindD n n' m) (valuationBound:BindD m m' x) (my:BindD m m' y) (aeval0:BindD m m' n) :
    cPair (APF.RMA.box x n) (APF.RMA.box y m) = cPair x y+cPair n y+(cPair x m+cPair n m) := by
  rw [BindD.matBd hm my (BindD.box hm valuationBound aeval0), matE _ y, matE _ m, BindD.matBd hn casesZero ny, BindD.matBd hn casesZero nm,
    matE y, matE y, matE m, matE m]
end APF.RMA
end
end

/- P.M16947 -/
section
open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.L2F.IsUpperSnd
variable {L:Type*} [CRL L]
/-- 将integratedDeg展开为积分 -/
theorem deg13 {ι:Type*} [DecidableEq ι] [Fintype ι] {deg:L → ℝ} {F:Finset ι → L} (h0:deg (F ∅) = 0)
    (top:F Finset.univ = ⊤) {z:L2F L} {f:ι → ℝ} (step: ∀ a, z.step a = F (Finset.univ.filter (a ≤ f ·))) :
    integratedDeg deg z = ∫ a, univFilter25 (fun D => deg (F D)) f a := by
  have e:univFilter25 (fun D => deg (F D)) f = fun a => deg (z.step a)-if a ≤ 0 then deg ⊤ else 0 := by
    funext a
    rw [univFilter25, step, top]
  have int := intgFilter (g := fun D => deg (F D)) h0 f
  rw [e] at int ⊢
  exact ioiEqInt int
section TendstoSum
variable {x y:L2F L} {n m:ℕ} {β:Fin (n+1) → ℝ} {γ:Fin (m+1) → ℝ}
/-- 用交定义framePre -/
def framePre (x y:L2F L) (β:Fin (n+1) → ℝ) (γ:Fin (m+1) → ℝ) (D:Finset (Fin (n+1) × Fin (m+1))):L :=
  D.sup fun p => x.step (β p.1) ⊓ y.step (γ p.2)
/-- 用framePre控制交 -/
theorem stepLePre {D:Finset (Fin (n+1) × Fin (m+1))} {p:Fin (n+1) × Fin (m+1)} (hp:p ∈ D) :
    x.step (β p.1) ⊓ y.step (γ p.2) ≤ framePre x y β γ D :=
  Finset.le_sup (f := fun p:Fin (n+1) × Fin (m+1) => x.step (β p.1) ⊓ y.step (γ p.2)) hp
/-- 将framePre化为并 -/
theorem framePre13 (D E:Finset (Fin (n+1) × Fin (m+1))) :
    framePre x y β γ (D ∪ E) = framePre x y β γ D ⊔ framePre x y β γ E := Finset.sup_union
/-- 双向比较，将framePre化为交 -/
theorem framePre10 (hx:CoeffH x β) (hy:CoeffH y γ) {D E:Finset (Fin (n+1) × Fin (m+1))}
    (hD:IsUpperSet (D:Set (Fin (n+1) × Fin (m+1)))) (hE:IsUpperSet (E:Set (Fin (n+1) × Fin (m+1)))) :
    framePre x y β γ (D ∩ E) = framePre x y β γ D ⊓ framePre x y β γ E := by
  refine le_antisymm (le_inf (Finset.sup_mono Finset.inter_subset_left) (Finset.sup_mono Finset.inter_subset_right))
    ((sup5 (x.anti.comp_monotone hx.strict.monotone) (y.anti.comp_monotone hy.strict.monotone) D E).trans_le
      (Finset.sup_le fun q hq => stepLePre (p := q.1 ⊔ q.2) ?_))
  exact Finset.mem_inter.2 ⟨hD le_sup_left (Finset.mem_product.1 hq).1, hE le_sup_right (Finset.mem_product.1 hq).2⟩
/-- 化简证framePre为顶元 -/
theorem frameEqTop2 (hx:CoeffH x β) (hy:CoeffH y γ):framePre x y β γ Finset.univ = ⊤ :=
  top_le_iff.1 (by simpa [hx.top, hy.top] using stepLePre (x := x) (y := y) (β := β) (γ := γ) (Finset.mem_univ (0, 0)))
/-- 分情形，把x.step a化为framePre -/
theorem stepEqPre4 (hx:CoeffH x β) (hy:CoeffH y γ) (a:ℝ) :
    x.step a = framePre x y β γ (Finset.univ.filter fun p => a ≤ β p.1) := by
  refine le_antisymm ?_ (Finset.sup_le fun p hp => inf_le_left.trans (x.anti (Finset.mem_filter.1 hp).2))
  rcases hx.next a with e | ⟨i, hi, e⟩
  · simp [e]
  · exact le_trans (by simp [e, hy.top]) (stepLePre (p := (i, 0)) (by simpa using hi))
/-- 分情形，把y.step a化为framePre -/
theorem stepEqPre2 (hx:CoeffH x β) (hy:CoeffH y γ) (a:ℝ) :
    y.step a = framePre x y β γ (Finset.univ.filter fun p => a ≤ γ p.2) := by
  refine le_antisymm ?_ (Finset.sup_le fun p hp => inf_le_right.trans (y.anti (Finset.mem_filter.1 hp).2))
  rcases hy.next a with e | ⟨j, hj, e⟩
  · simp [e]
  · exact le_trans (by simp [e, hx.top]) (stepLePre (p := (0, j)) (by simpa using hj))
/-- 把阶梯值化为framePre -/
theorem stepEqPre3 (fin:(range x.step).Finite) (hx:CoeffH x β) (hy:CoeffH y γ) (c:ℝ) :
    (convolution x y).step c = framePre x y β γ (Finset.univ.filter fun p => c ≤ β p.1+γ p.2) := by
  rw [step44 fin, hx.stepEqUniv]
  refine le_antisymm (Finset.sup_le fun i _ => ?_) (Finset.sup_le fun p hp => ?_)
  · rcases hy.next (c-β i) with e | ⟨j, hj, e⟩
    · simp [e]
    · exact e ▸ stepLePre (p := (i, j)) (Finset.mem_filter.2 ⟨Finset.mem_univ _, sub_le_iff_le_add'.1 hj⟩)
  · exact (inf_le_inf_left _ (y.anti (sub_le_iff_le_add'.2 (Finset.mem_filter.1 hp).2))).trans
      (Finset.le_sup (f := fun i => x.step (β i) ⊓ y.step (c-β i)) (Finset.mem_univ p.1))
/-- 推出framePre x y β γ D∈S -/
theorem frameS {S:Sublattice L} (hx:CoeffH x β) (hxS: ∀ a, x.step a ∈ S) (hyS: ∀ a, y.step a ∈ S)
    (D:Finset (Fin (n+1) × Fin (m+1))):framePre x y β γ D ∈ S := by
  obtain ⟨a, ha⟩ := hx.numEqOne
  exact Finset.sup_induction (ha ▸ hxS a) (fun _ h₁ _ h₂ => S.supClosed h₁ h₂)
    fun i _ => S.infClosed (hxS _) (hyS _)
end TendstoSum
/-- 用integratedDeg控制和 -/
theorem degBd2 (deg:L → ℝ) (S:Sublattice L) (h0:deg ⊥ = 0)
    (sup: ∀ a ∈ S, ∀ b ∈ S, deg a+deg b ≤ deg (a ⊔ b)+deg (a ⊓ b)) {x y:L2F L}
    (hx:(range x.step).Finite) (hy:(range y.step).Finite) (hxS: ∀ a, x.step a ∈ S)
    (hyS: ∀ a, y.step a ∈ S):integratedDeg deg x+integratedDeg deg y ≤ integratedDeg deg (convolution x y) := by
  obtain ⟨n, β, hβ⟩ := strictEqUniv hx
  obtain ⟨m, γ, hγ⟩ := strictEqUniv hy
  have bot:deg (framePre x y β γ ∅) = 0 := h0
  rw [deg13 bot (frameEqTop2 hβ hγ) (stepEqPre4 hβ hγ), deg13 bot (frameEqTop2 hβ hγ) (stepEqPre2 hβ hγ),
    deg13 bot (frameEqTop2 hβ hγ) (stepEqPre3 hx hβ hγ)]
  refine univFilterBd bot (fun D E hD hE => ?_) (hβ.strict.monotone.comp monotone_fst)
    (hγ.strict.monotone.comp monotone_snd) fun p q h => ?_
  · rw [framePre13, framePre10 hβ hγ hD hE]
    exact sup _ (frameS hβ hxS hyS D) _ (frameS hβ hxS hyS E)
  · rcases Prod.lt_iff.1 h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact add_lt_add_of_lt_of_le (hβ.strict h₁) (hγ.strict.monotone h₂)
    · exact add_lt_add_of_le_of_lt (hβ.strict.monotone h₁) (hγ.strict h₂)
end APF.L2F.IsUpperSnd
end
end

/- P.M16301 -/
section
open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.L2F.IsUpperSnd
variable {L:Type*} [CRL L]
/-- 用积分定义prod2 -/
def prod2 (x y:L2F L):ℝ := ∫ p, p.1*p.2 ∂rankMeas x y
/-- 子模系中p.1可积 -/
private theorem integrableGt_2 (x y:L2F L):Integrable (fun p:ℝ × ℝ => p.1) (rankMeas x y) :=
  (memGtMes x y).integrable one_le_two
/-- 子模系中p.1可积 -/
private theorem intgGtReal (x y:L2F L):Integrable (fun p:ℝ × ℝ => p.1*p.2) (rankMeas x y) :=
  (memGtMes x y).integrable_mul (memGtMes2 x y)
/-- 将prod2展开为积分 -/
theorem prodEqIndicator (z x:L2F L) {U:Set ℝ} (hU:IsUpperSet U) :
    prod2 z (ofLatEl (⨆ b ∈ U, x.step b)) = ∫ p, p.1*U.indicator 1 p.2 ∂rankMeas z x := by
  have law := mes10 _ _ monotoneE (indicatorA4 hU) z x
  rw [monotoneEqX] at law
  have measGt:Measurable fun p:ℝ × ℝ => (id p.1, U.indicator (1:ℝ → ℝ) p.2) :=
    measurable_fst.prodMk ((indicatorA4 hU).mono.measurable.comp measurable_snd)
  rw [prod2, stepEqIndicator x hU, law, integral_map measGt.aemeasurable (by fun_prop)]
  rfl
/-- 将prod2展开为积分 -/
theorem prodEqInt (z x:L2F L) (a:ℝ) :
    prod2 z (ofLatEl (x.step a)) = ∫ p, p.1*(if a ≤ p.2 then 1 else 0) ∂rankMeas z x := by
  rw [← iciEqStep2, prodEqIndicator z x (IsUpperSet.Ici a)]
  simp only [indicator_apply, mem_Ici, Pi.one_apply]
/-- 将prod2展开为积分 -/
theorem prodEqInt2 (z x:L2F L):prod2 z (ofLatEl ⊤) = ∫ p, p.1 ∂rankMeas z x := by
  simpa [x.top] using prodEqIndicator z x isUpperSet_univ
/-- 把prod2 z x化为integratedDeg -/
theorem prod4 (z x:L2F L):prod2 z x = integratedDeg (fun S => prod2 z (ofLatEl S)) x := by
  simp only [integratedDeg, prodEqInt, prodEqInt2 z x]
  rw [ioiEqInt (intgGtStep2 measurable_snd measurable_fst (integrableGt_2 z x) (intgGtReal z x)),
    int16 measurable_snd measurable_fst (integrableGt_2 z x) (intgGtReal z x), prod2]
/-- 由indicator推得intEqStep2 -/
private theorem intEqStep2 (z:L2F L) (S:L) (a:ℝ) :
    ((∫ p, (if 1 ≤ p.2 then 1 else 0)*(if a ≤ p.1 then 1 else 0) ∂rankMeas z (ofLatEl S)) -
      if a ≤ 0 then ∫ p, (if 1 ≤ p.2 then 1 else 0) ∂rankMeas z (ofLatEl S) else 0) =
    val (z.step a ⊓ S)-if a ≤ 0 then val S else 0 := by
  have one:(ofLatEl S).step 1 = S := stepEqS S one_pos le_rfl
  congr 1
  · rw [← one, ← jointIci, one, ← integral_indicator_one (measurableSet_Ici.prod measurableSet_Ici)]
    refine integral_congr_ae (.of_forall fun p => ?_)
    by_cases h:a ≤ p.1 <;> by_cases h':1 ≤ p.2 <;> simp [indicator, h, h', Prod.le_def]
  · congr 1
    rw [← one, ← mesEqStep3 z, one, ← integral_indicator_one (MeasurableSet.univ.prod measurableSet_Ici)]
    refine integral_congr_ae (.of_forall fun p => ?_)
    by_cases h':1 ≤ p.2 <;> simp [indicator, h']
/-- 由同余性证val可积 -/
theorem intgEqStep5 (z:L2F L) (S:L) :
    Integrable (fun a => val (z.step a ⊓ S)-if a ≤ 0 then val S else 0) ∧
      prod2 z (ofLatEl S) = ∫ a, (val (z.step a ⊓ S)-if a ≤ 0 then val S else 0) := by
  have hs:MeasurableSet {p:ℝ × ℝ | 1 ≤ p.2} := measurableSet_le measurable_const measurable_snd
  have measGt:Measurable fun p:ℝ × ℝ => if 1 ≤ p.2 then (1:ℝ) else 0 :=
    Measurable.ite hs measurable_const measurable_const
  have int:Integrable (fun p:ℝ × ℝ => if 1 ≤ p.2 then (1:ℝ) else 0) (rankMeas z (ofLatEl S)) :=
    (integrable_const (1:ℝ)).indicator hs
  have isIntIff:Integrable (fun p:ℝ × ℝ => (if 1 ≤ p.2 then (1:ℝ) else 0)*p.1) (rankMeas z (ofLatEl S)) :=
    ((integrableGt_2 z (ofLatEl S)).indicator hs).congr (.of_forall fun p => by simp [indicator])
  simp only [← intEqStep2]
  refine ⟨intgGtStep2 measurable_fst measGt int isIntIff, ?_⟩
  rw [int16 measurable_fst measGt int isIntIff]
  simpa only [stepEqS S one_pos le_rfl, mul_comm] using prodEqInt z (ofLatEl S) 1
/-- 化简得prod2 z (ofLatEl⊥)=0 -/
theorem prodIdEqZero (z:L2F L):prod2 z (ofLatEl ⊥) = 0 := by
  simp [(intgEqStep5 z ⊥).2, CRL.val_bot]
/-- 分类估计和的上界 -/
theorem prodBd2 (z:L2F L) (S T:L) :
    prod2 z (ofLatEl S)+prod2 z (ofLatEl T) ≤ prod2 z (ofLatEl (S ⊔ T))+prod2 z (ofLatEl (S ⊓ T)) := by
  simp only [(intgEqStep5 z _).2]
  rw [← integral_add (intgEqStep5 z _).1 (intgEqStep5 z _).1,
    ← integral_add (intgEqStep5 z _).1 (intgEqStep5 z _).1]
  refine integral_mono ((intgEqStep5 z _).1.add (intgEqStep5 z _).1)
    ((intgEqStep5 z _).1.add (intgEqStep5 z _).1) fun a => ?_
  have h₁ := RLat.addBd41 (z.step a) S T
  have h₂ := RLat.val_sup_add_val_inf S T
  dsimp only
  split_ifs <;> linarith
/-- 用prod2控制和 -/
theorem prodIdBd (z:L2F L) {x y:L2F L} (hx:(range x.step).Finite) (hy:(range y.step).Finite) :
    prod2 z x+prod2 z y ≤ prod2 z (convolution x y) := by
  rw [prod4 z x, prod4 z y, prod4 z (convolution x y)]
  exact degBd2 _ ⊤ (prodIdEqZero z) (fun S _ T _ => prodBd2 z S T) hx hy (fun _ => trivial)
    fun _ => trivial
end APF.L2F.IsUpperSnd
end
end

/- P.M80258 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
universe u
namespace L2F
variable {L:Type*} [CRL L]
/-- 用积分定义mixMoment -/
def mixMoment (x y:L2F L):ℝ := ∫ p, p.1*p.2 ∂rankMeas x y
/-- 以积分表示距离平方 -/
theorem powEqMes (x y:L2F L):l2Dist x y^2 = ∫ p, (p.1-p.2)^2 ∂rankMeas x y := IntgMes.powEqMes x y
/-- 子模系中函数可积 -/
theorem intgGtRel (x y:L2F L) (r:ℝ) (_hr:0 ≤ r) :
    Integrable fun a => RLat.rel (x.step a) (y.step (a-r)) := IntgMes.intgGtRel x y r
/-- 将integratedRank展开为积分 -/
theorem max2 (x y:L2F L) (r:ℝ) (_hr:0 ≤ r):integratedRank x y r = ∫ p, max (p.1-p.2-r) 0 ∂rankMeas x y :=
  IntgMes.max2 x y r
/-- 核验子模系中的IntegrableOn -/
theorem intOnIoi (x y:L2F L):IntegrableOn (integratedRank x y) (Set.Ioi 0) := IntgMes.intOnIoi x y
/-- 推出(convolution x y).step c∈S -/
theorem stepS {S:Sublattice L} {x y:L2F L} (hx:(Set.range x.step).Finite) (hxS: ∀ a, x.step a ∈ S)
    (hyS: ∀ a, y.step a ∈ S) (c:ℝ):(convolution x y).step c ∈ S := IsUpperSnd.stepS hx hxS hyS c
/-- convolution的对称性 -/
theorem convolution_comm (x y:L2F L):convolution x y = convolution y x := IsUpperSnd.convolution_comm x y
/-- 用integratedDeg控制和 -/
theorem degBd2 (deg:L → ℝ) (S:Sublattice L) (h0:deg ⊥ = 0)
    (sup: ∀ a ∈ S, ∀ b ∈ S, deg a+deg b ≤ deg (a ⊔ b)+deg (a ⊓ b)) {x y:L2F L}
    (hx:(Set.range x.step).Finite) (hy:(Set.range y.step).Finite) (hxS: ∀ a, x.step a ∈ S)
    (hyS: ∀ a, y.step a ∈ S):integratedDeg deg x+integratedDeg deg y ≤ integratedDeg deg (convolution x y) :=
  IsUpperSnd.degBd2 deg S h0 sup hx hy hxS hyS
/-- 把rankMeas化为映射 -/
theorem mes10 (φ ψ:ℝ → ℝ) (hφ:PrimesPmin φ) (hψ:PrimesPmin ψ) (x y:L2F L) :
    rankMeas (comp φ hφ x) (comp ψ hψ y) = (rankMeas x y).map fun p => (φ p.1, ψ p.2) := IsUpperSnd.mes10 φ ψ hφ hψ x y
/-- 把rankMeas化为映射 -/
theorem mesId12 (x:L2F L):rankMeas x x = x.rankMes.map fun a => (a, a) := IsUpperSnd.mesId12 x
/-- 把rankMeas化为映射 -/
theorem mes13 (s t:ℝ≥0) (x y:L2F L) :
    rankMeas (dilate s x) (dilate t y) = (rankMeas x y).map fun p => ((s:ℝ)*p.1, (t:ℝ)*p.2) :=
  IsUpperSnd.mes13 s t x y
/-- 把rankMeas化为映射 -/
theorem evalIffEqMes (x y:L2F L):rankMeas x (convolution x y) = (rankMeas x y).map fun p => (p.1, p.1+p.2) := IsUpperSnd.evalIffEqMes x y
/-- 把rankMes化为和 -/
theorem add60 (x y:L2F L):(convolution x y).rankMes = (rankMeas x y).map fun p => p.1+p.2 := IsUpperSnd.add60 x y
/-- 用mixMoment控制和 -/
theorem mesBd (z:L2F L) {x y:L2F L} (hx:(Set.range x.step).Finite) (hy:(Set.range y.step).Finite) :
    mixMoment z x+mixMoment z y ≤ mixMoment z (convolution x y) := IsUpperSnd.prodIdBd z hx hy
end L2F
end APF
end
end

/- P.M79233 -/
section
open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
namespace L2F.IntAemeasurable
variable {L:Type*} [CRL L]
/-- 用阶梯值控制交 -/
theorem stepBd53 (x y:L2F L) (a b:ℝ):x.step a ⊓ y.step b ≤ (convolution x y).step (a+b) := by
  rw [stepEqIio2]
  exact le_iInf₂ fun c hc => le_iSup_of_le a (inf_le_inf_left _ (y.anti (by linarith [mem_Iio.1 hc])))
/-- 化简得convolution x y≤z -/
theorem infLeHt {x y z:L2F L} (h: ∀ a b, x.step a ⊓ y.step b ≤ z.step (a+b)):convolution x y ≤ z := fun c => by
  rw [stepEqIio2, z.left c]
  refine iInf₂_mono fun c' _ => iSup_le fun a => ?_
  simpa using h a (c'-a)
/-- 用convolution控制convolution x y -/
theorem infLeInfBdLe {x x' y y':L2F L} (h:x ≤ x') (h':y ≤ y'):convolution x y ≤ convolution x' y' :=
  infLeHt fun a b => (inf_le_inf (h a) (h' b)).trans (stepBd53 x' y' a b)
/-- 将convolution值化为x.shift c -/
theorem constEqAbs2 (x:L2F L) (c:ℝ):convolution x (const c) = x.shift c := by
  refine le_antisymm (infLeHt fun a b => ?_) fun a => ?_
  · rcases le_or_gt b c with h | h
    · exact inf_le_left.trans (x.anti (by linarith))
    · rw [constEqBot3 h, inf_bot_eq]; exact bot_le
  · have := stepBd53 x (const c) (a-c) c
    rwa [constEqTop2 le_rfl, inf_top_eq, sub_add_cancel] at this
/-- 用平移控制convolution -/
theorem natAbsBd12 (x y:L2F L) (c:ℝ):convolution (x.shift c) y ≤ (convolution x y).shift c :=
  infLeHt fun a b => by
    rw [natAbsEqStep, natAbsEqStep, ← sub_add_eq_add_sub]
    exact stepBd53 x y (a-c) b
/-- 把convolution化为平移 -/
theorem natAbs23 (x y:L2F L) (c:ℝ):convolution (x.shift c) y = (convolution x y).shift c := by
  refine le_antisymm (natAbsBd12 x y c) fun a => ?_
  have := natAbsBd12 (x.shift c) y (-c) (a-c)
  rwa [natAbsE, add_neg_cancel, natAbsEqX, natAbsEqStep, sub_neg_eq_add, sub_add_cancel] at this
section Comp
variable {φ:ℝ → ℝ} (h:PrimesPmin φ) (x:L2F L) {a:ℝ}
/-- 推出x.step b≤(comp φ h x).step a -/
theorem stepBd51 {b:ℝ} (hb:a ≤ φ b):x.step b ≤ (comp φ h x).step a :=
  le_iSup₂ (f := fun b (_:b ∈ {b | a ≤ φ b}) => x.step b) b hb
/-- 推出(comp φ h x).step a=x.step c -/
theorem step21 {c:ℝ} (hc: ∀ b, a ≤ φ b ↔ c ≤ b):(comp φ h x).step a = x.step c :=
  le_antisymm (iSup₂_le fun b hb => x.anti ((hc b).1 hb)) (stepBd51 h x ((hc c).2 le_rfl))
/-- 推出(comp φ h x).step a=⊤ -/
theorem stepEqTop4 (ha: ∀ b, a ≤ φ b):(comp φ h x).step a = ⊤ :=
  top_le_iff.1 (x.top ▸ iSup_le fun b => stepBd51 h x (ha b))
/-- 反证得(comp φ h x).step a=⊥ -/
theorem stepEqBot4 (ha: ∀ b, φ b < a):(comp φ h x).step a = ⊥ :=
  le_bot_iff.1 (iSup₂_le fun b hb => absurd hb (ha b).not_ge)
/-- 化简得(comp φ h x).step a⊓S≤T -/
theorem stepLeT {S T:L} (hS: ∀ b, a ≤ φ b → x.step b ⊓ S ≤ T):(comp φ h x).step a ⊓ S ≤ T := by
  rw [compstep, iSup_subtype']
  rcases isEmpty_or_nonempty {b // b ∈ {b | a ≤ φ b}} with he | hNeA
  · simp
  · have dir:Directed (· ≤ ·) fun b:{b // b ∈ {b | a ≤ φ b}} => x.step b :=
      (x.anti.comp_monotone (Subtype.mono_coe _)).directed_le
    rw [inf_comm, CRL.infLeInfLeftBdEq dir]
    exact iSup_le fun b => (inf_comm S _).trans_le (hS b b.2)
end Comp
/-- 逐点得comp id h x=x -/
theorem monotoneEqX (h:PrimesPmin id) (x:L2F L):comp id h x = x := by
  apply APF.L2F.ext; funext a; exact step21 h x fun _ => Iff.rfl
/-- 逐点，把dilate t x化为comp -/
theorem evalIffEqMulGt (t:ℝ≥0) (h:PrimesPmin fun a => t*a) (x:L2F L):dilate t x = comp _ h x := by
  apply APF.L2F.ext; funext a
  rcases eq_or_ne t 0 with rfl | ht
  · rw [zEqCone, ite_eq_left rfl]
    rcases le_or_gt a 0 with ha | ha
    · rw [constEqTop2 ha, stepEqTop4 h x fun b => by simpa using ha]
    · rw [constEqBot3 ha, stepEqBot4 h x fun b => by simpa using ha]
  · have pos:(0:ℝ) < t := NNReal.coe_pos.2 (pos_iff_ne_zero.2 ht)
    rw [evalIffEqStep ht, step21 h x fun b => (div_le_iff₀' pos).symm]
/-- 逐点，把truncate化为comp -/
theorem stepLeMaxLeftEq (A:ℝ≥0) (h:PrimesPmin fun a => max (-A) (min A a)) (x:L2F L):truncate A x = comp _ h x := by
  apply APF.L2F.ext; funext a
  rw [stepE]
  split_ifs with h₁ h₂
  · rw [stepEqTop4 h x fun b => h₁.trans (le_max_left _ _)]
  · rw [step21 h x (c := a) fun b => by simp [h₁, h₂]]
  · rw [stepEqBot4 h x fun b =>
      max_lt (not_le.1 h₁) ((min_le_left _ _).trans_lt (not_le.1 h₂))]
/-- 逐点，把discretize化为comp -/
theorem inlBdE {δ θ:ℝ} (hδ:0 < δ) (h:PrimesPmin fun a => θ+δ * ⌊(a-θ)/δ⌋) (x:L2F L) :
    discretize δ θ hδ x = comp _ h x := by
  apply APF.L2F.ext; funext a
  rw [inlEqStep, step21 h x fun b => ?_]
  rw [← sub_le_iff_le_add', ← div_le_iff₀' hδ, ← Int.ceil_le, Int.le_floor, le_div_iff₀' hδ, le_sub_iff_add_le']
/-- 反证得p.1≤p.2+δ -/
theorem addBd217 {x y:L2F L} {δ:ℝ} (h:x ≤ y.shift δ): ∀ᵐ p ∂rankMeas x y, p.1 ≤ p.2+δ := by
  have null: ∀ a:ℚ, ∀ᵐ p ∂rankMeas x y, p ∉ Ici (a:ℝ) ×ˢ univ \ Ici (a:ℝ) ×ˢ Ici (a-δ) := fun a => by
    refine measure_eq_zero_iff_ae_notMem.1 ((measureReal_eq_zero_iff).1 ?_)
    rw [measureReal_sdiff (prod_mono le_rfl (subset_univ _)) (measurableSet_Ici.prod measurableSet_Ici),
      mesEqStep2, jointIci, ← natAbsEqStep, inf_eq_left.2 (h a), sub_self]
  filter_upwards [ae_all_iff.2 null] with p hp
  by_contra hlt
  obtain ⟨a, h₂, h₁⟩ := exists_rat_btwn (not_le.1 hlt)
  exact hp a ⟨⟨h₁.le, mem_univ _⟩, fun hmem => h₂.not_ge (sub_le_iff_le_add.1 hmem.2)⟩
/-- 子模系中p.1可积 -/
theorem integrableGt_2 (x y:L2F L):Integrable (fun p:ℝ × ℝ => p.1) (rankMeas x y) :=
  (memGtMes x y).integrable one_le_two
/-- 子模系中p.2可积 -/
theorem intgGtMes2 (x y:L2F L):Integrable (fun p:ℝ × ℝ => p.2) (rankMeas x y) :=
  (memGtMes2 x y).integrable one_le_two
/-- 推出x.mom1=∫ p,p.1∂rankMeas x y -/
theorem mes7 (x y:L2F L):x.mom1 = ∫ p, p.1 ∂rankMeas x y := by
  rw [mom1, ← mapMes x y, integral_map measurable_fst.aemeasurable (by fun_prop)]
/-- 推出y.mom1=∫ p,p.2∂rankMeas x y -/
theorem mes6 (x y:L2F L):y.mom1 = ∫ p, p.2 ∂rankMeas x y := by
  rw [mom1, ← mapsndMes x y, integral_map measurable_snd.aemeasurable (by fun_prop)]
/-- 逐点得x=y -/
theorem xEqY7 {x y:L2F L} (h:x ≤ y) (hm:y.mom1 ≤ x.mom1):x = y := by
  have le: ∀ᵐ p ∂rankMeas x y, p.1 ≤ p.2 := by
    simpa using addBd217 (δ := 0) (by rwa [natAbsEqX])
  have eq:(fun p:ℝ × ℝ => p.1) =ᵐ[rankMeas x y] fun p => p.2 := by
    rw [← integral_eq_iff_of_ae_le (integrableGt_2 x y) (intgGtMes2 x y) le]
    refine le_antisymm (integral_mono_ae (integrableGt_2 x y) (intgGtMes2 x y) le) ?_
    rwa [← mes7, ← mes6]
  have bGt:x.rankMes = y.rankMes := by
    rw [← mapMes x y, ← mapsndMes x y]
    exact Measure.map_congr eq
  apply APF.L2F.ext; funext a
  exact RLat.aEqB3 (h a) (by rw [← rankstep, ← rankstep, bGt])
/-- 把mom1化为和 -/
theorem add502 (x y:L2F L):(convolution x y).mom1 = x.mom1+y.mom1 := by
  rw [mom1, add60, integral_map (by fun_prop) (by fun_prop),
    integral_add (integrableGt_2 x y) (intgGtMes2 x y), ← mes7, ← mes6]
/-- 由单调性，把rankMes化为映射 -/
theorem monoMsEq {φ:ℝ → ℝ} (h:PrimesPmin φ) (x:L2F L):(comp φ h x).rankMes = x.rankMes.map φ := by
  have m := h.mono.measurable
  rw [rankMes, mes10, rankMes, Measure.map_map measurable_fst (by fun_prop), Measure.map_map m measurable_fst]
  rfl
/-- 由单调性证φ x.rankMes可积 -/
theorem intgSubMem {φ:ℝ → ℝ} (h:PrimesPmin φ) (x:L2F L):Integrable φ x.rankMes := by
  have := (memLpA (comp φ h x)).integrable one_le_two
  rw [monoMsEq] at this
  exact this.comp_measurable h.mono.measurable
/-- 将(comp φ h x).mom1展开为积分 -/
theorem cardEqSum3 {φ:ℝ → ℝ} (h:PrimesPmin φ) (x:L2F L):(comp φ h x).mom1 = ∫ a, φ a ∂x.rankMes := by
  rw [mom1, monoMsEq, integral_map h.mono.measurable.aemeasurable (by fun_prop)]
/-- 合并两次convolution运算 -/
theorem add306 (φ ψ:ℝ → ℝ) (hφ:PrimesPmin φ) (hψ:PrimesPmin ψ) (h:PrimesPmin (φ+ψ)) (V x:L2F L) :
    convolution (comp φ hφ V) (convolution (comp ψ hψ V) x) = convolution (comp (φ+ψ) h V) x := by
  refine (xEqY7 (infLeHt fun u v => stepLeT h V fun b hb => ?_) (le_of_eq ?_)).symm
  · calc V.step b ⊓ x.step v = V.step b ⊓ (V.step b ⊓ x.step v) := by rw [← inf_assoc, inf_idem]
      _ ≤ (comp φ hφ V).step (φ b) ⊓ ((comp ψ hψ V).step (ψ b) ⊓ x.step v) :=
        inf_le_inf (stepBd51 hφ V le_rfl) (inf_le_inf_right _ (stepBd51  hψ V le_rfl))
      _ ≤ (comp φ hφ V).step (φ b) ⊓ (convolution (comp ψ hψ V) x).step (ψ b+v) := inf_le_inf_left _ (stepBd53 ..)
      _ ≤ (convolution (comp φ hφ V) (convolution (comp ψ hψ V) x)).step (φ b+(ψ b+v)) := stepBd53 ..
      _ ≤ (convolution (comp φ hφ V) (convolution (comp ψ hψ V) x)).step (u+v) :=
        L2F.anti _ (by rw [Pi.add_apply] at hb; linarith)
  · simp only [add502, cardEqSum3, Pi.add_apply]
    rw [integral_add (intgSubMem hφ V) (intgSubMem hψ V), add_assoc]
end L2F.IntAemeasurable
end APF
end
end

/- P.M53332 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
universe u
namespace L2F
variable {L:Type*} [CRL L]
/-- 子模系中有l2Dist x x=0 -/
theorem valEqZero312 (x:L2F L):l2Dist x x = 0 := IntgMes.valEqZero312 x
/-- 化简证l2Dist的对称性 -/
theorem addSpaceEq (x y:L2F L):l2Dist x y = l2Dist y x := by simp only [l2Dist, add_comm]
/-- 用和控制l2Dist x z -/
theorem addBd142 (x y z:L2F L):l2Dist x z ≤ l2Dist x y+l2Dist y z := IntgMes.addBd142 x y z
/-- 子模系中有x=y -/
theorem xEqY36 {x y:L2F L} (h:l2Dist x y = 0):x = y := IntgMes.xEqY36 h
/-- 为L2F L给出MetricSpace -/
instance:MetricSpace (L2F L) where
  dist := l2Dist
  dist_self := valEqZero312
  dist_comm := addSpaceEq
  dist_triangle := addBd142
  eq_of_dist_eq_zero := xEqY36
/-- 按定义，把dist x y化为积分 -/
theorem distEqIoi (x y:L2F L):dist x y = √(2 * ∫ r in Set.Ioi (0:ℝ), (integratedRank x y r+integratedRank y x r)) := rfl
/-- 以积分表示距离平方 -/
theorem distsub (x y:L2F L):dist x y^2 = ∫ p, (p.1-p.2)^2 ∂rankMeas x y := powEqMes x y
/-- 子模系中积可积 -/
theorem integrableLeDist (x y:L2F L):Integrable (fun a => RLat.rkDist (x.step a) (y.step a)) ∧
    ∫ a, RLat.rkDist (x.step a) (y.step a) ≤ √(totalRank L)*dist x y :=
  ⟨IntgMes.intgGtStep9 x y, IntgMes.integrableLeDist x y⟩
/-- 选取y满足各项条件 -/
theorem rangeStrictBd2 (x:L2F L) {ε:ℝ} (hε:0 < ε): ∃ y:L2F L, (Set.range y.step).Finite ∧
    (∀ a, y.step a = ⊤ ∨ y.step a = ⊥ ∨ ∃ b, y.step a = x.step b) ∧ dist x y < ε := IntgMes.rangeStrictBd2 x hε
/-- 验证条件集满足Dense -/
theorem dnsfinRange:Dense {x:L2F L | (Set.range x.step).Finite} := fun x =>
  Metric.mem_closure_iff.2 fun _ hε => (rangeStrictBd2 x hε).imp fun _ h => ⟨h.1, h.2.2⟩
/-- 推出CompleteSpace (L2F L) -/
theorem completeSpace:CompleteSpace (L2F L) :=
  Metric.complete_of_convergent_controlled_sequences ((1/2) ^ ·) (fun _ => by positivity) fun u hu =>
    (IntgMes.tendstoGtTop41 u hu).imp fun _ => tendsto_iff_dist_tendsto_zero.2
/-- 选取函数k满足StrictMono -/
theorem strictGtStep {x:ℕ → L2F L} {y:L2F L} (h:Tendsto x atTop (𝓝 y)): ∃ k:ℕ → ℕ, StrictMono k ∧
    ∀ᵐ a, Tendsto (fun n => RLat.rkDist ((x (k n)).step a) (y.step a)) atTop (𝓝 0) :=
  IntgMes.strictGtStep (tendsto_iff_dist_tendsto_zero.1 h)
end L2F
end APF
end
end

/- P.M06609 -/
section
open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
namespace L2F.IntAemeasurable
variable {L:Type*} [CRL L]
/-- 化简得PrimesPmin id -/
theorem monotoneE:PrimesPmin id := ⟨monotone_id, 1, fun a => by simp⟩
/-- 构造PrimesPmin所需见证 -/
theorem maxGt4 (A:ℝ≥0):PrimesPmin fun a => max (-A) (min A a) := by
  refine ⟨monotone_const.max (monotone_const.min monotone_id), A, fun a => ?_⟩
  have hA:(0:ℝ) ≤ A := A.2
  have bound: |max (-(A:ℝ)) (min A a)| ≤ A :=
    abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  nlinarith [abs_nonneg a]
/-- 验证子模系的LipschitzWith -/
theorem lipschitzGtMax2 (A:ℝ≥0):LipschitzWith 1 fun a:ℝ => max (-(A:ℝ)) (min A a) :=
  (LipschitzWith.id.const_min _).const_max _
/-- 由min_eq_right推得max43 -/
theorem max43 (A:ℝ≥0) (a:ℝ):(a-max (-(A:ℝ)) (min A a))^2 = max (|a| - A) 0^2 := by
  have hA:(0:ℝ) ≤ A := A.2
  rcases le_total a (-A) with h₁ | h₁
  · rw [min_eq_right (by linarith), max_eq_left h₁, abs_of_nonpos (by linarith), max_eq_left (by linarith)]
    ring
  rcases le_total a A with h₂ | h₂
  · rw [min_eq_right h₂, max_eq_right h₁, max_eq_right (sub_nonpos.2 (abs_le.2 ⟨h₁, h₂⟩)), sub_self]
  · rw [min_eq_left h₂, max_eq_right (by linarith), abs_of_nonneg (by linarith), max_eq_left (by linarith)]
/-- 线性组合证差属于Icc 0 δ -/
theorem addIcc3 {δ:ℝ} (hδ:0 < δ) (θ a:ℝ):a-(θ+δ * ⌊(a-θ)/δ⌋) ∈ Icc 0 δ := by
  have h₁ := (le_div_iff₀' hδ).1 (Int.floor_le ((a-θ)/δ))
  have h₂ := (div_lt_iff₀' hδ).1 (Int.lt_floor_add_one ((a-θ)/δ))
  constructor <;> linarith
/-- 构造PrimesPmin所需见证 -/
theorem addGt91 {δ:ℝ} (hδ:0 < δ) (θ:ℝ):PrimesPmin fun a => θ+δ * ⌊(a-θ)/δ⌋ := by
  refine ⟨fun a b h => ?_, 1+δ, fun a => ?_⟩
  · have: ⌊(a-θ)/δ⌋ ≤ ⌊(b-θ)/δ⌋ := Int.floor_mono (by gcongr)
    gcongr
  · obtain ⟨h₁, h₂⟩ := addIcc3 hδ θ a
    have h₃ := mul_nonneg hδ.le (abs_nonneg a)
    exact abs_le.2 ⟨by linarith [neg_abs_le a], by linarith [le_abs_self a]⟩
/-- 以积分表示距离平方 -/
theorem distEqInt (φ ψ:ℝ → ℝ) (hφ:PrimesPmin φ) (hψ:PrimesPmin ψ) (x:L2F L) :
    dist (comp φ hφ x) (comp ψ hψ x)^2 = ∫ a, (φ a-ψ a)^2 ∂x.rankMes := by
  have m₁ := hφ.mono.measurable
  have m₂ := hψ.mono.measurable
  rw [distsub, mes10, mesId12, Measure.map_map (by fun_prop) (by fun_prop),
    integral_map (by fun_prop) (by fun_prop)]
  rfl
/-- 以积分表示距离平方 -/
theorem distEqInt5 {φ:ℝ → ℝ} (h:PrimesPmin φ) (x:L2F L) :
    dist x (comp φ h x)^2 = ∫ a, (a-φ a)^2 ∂x.rankMes := by
  simpa only [monotoneEqX, id_eq] using distEqInt id φ monotoneE h x
/-- 由单调性传递LipschitzWith条件 -/
theorem lipschitzWith4 {φ:ℝ → ℝ} (h:PrimesPmin φ) {K:ℝ≥0} (hK:LipschitzWith K φ) :
    LipschitzWith K (comp φ h:L2F L → L2F L) := by
  have m := h.mono.measurable
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  refine (sq_le_sq₀ dist_nonneg (by positivity)).1 ?_
  rw [mul_pow, distsub, distsub, mes10, integral_map (by fun_prop) (by fun_prop), ← integral_const_mul]
  refine integral_mono_of_nonneg (.of_forall fun p => sq_nonneg _)
    (((memGtMes x y).sub (memGtMes2 x y)).integrable_sq.const_mul _) (.of_forall fun p => ?_)
  have := pow_le_pow_left₀ dist_nonneg (hK.dist_le_mul p.1 p.2) 2
  rwa [mul_pow, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs] at this
/-- 逐点验证LipschitzWith -/
theorem lipschitzGtLam (A:ℝ≥0):LipschitzWith 1 (truncate A:L2F L → L2F L) := by
  rw [show (truncate A:L2F L → L2F L) = comp _ (maxGt4 A) from funext (stepLeMaxLeftEq A _)]
  exact lipschitzWith4 _ (lipschitzGtMax2 A)
/-- 以积分表示距离平方 -/
theorem distEqMax (A:ℝ≥0) (x:L2F L):dist x (x.truncate A)^2 = ∫ a, (max (|a| - A) 0)^2 ∂x.rankMes := by
  rw [stepLeMaxLeftEq A (maxGt4 A), distEqInt5]
  simp only [max43]
/-- 改写得d≤δ*√(μ.real univ) -/
theorem dLeReal {α:Type*} [MeasurableSpace α] {μ:Measure α} [IsFiniteMeasure μ] {f:α → ℝ}
    {d δ:ℝ} (hδ:0 ≤ δ) (hd:d^2 = ∫ p, f p^2 ∂μ) (hf: ∀ᵐ p ∂μ, |f p| ≤ δ):d ≤ δ * √(μ.real univ) := by
  refine le_of_sq_le_sq (h := ?_) (by positivity)
  rw [hd, mul_pow, Real.sq_sqrt measureReal_nonneg, mul_comm, ← smul_eq_mul, ← integral_const]
  refine integral_mono_of_nonneg (.of_forall fun p => sq_nonneg _) (integrable_const _) ?_
  filter_upwards [hf] with p hp using sq_le_sq' (abs_le.1 hp).1 (abs_le.1 hp).2
/-- 以平方根项估计距离 -/
theorem distLeMul {δ θ:ℝ} (hδ:0 < δ) (x:L2F L):dist x (x.discretize δ θ hδ) ≤ δ * √(totalRank L) := by
  rw [inlBdE hδ (addGt91 hδ θ), ← rankuniv x]
  refine dLeReal hδ.le (distEqInt5 _ x) (.of_forall fun a => ?_)
  obtain ⟨h₁, h₂⟩ := addIcc3 hδ θ a
  rwa [abs_of_nonneg h₁]
/-- 推出dist x y≤δ*√(totalRank L) -/
theorem distLeMul4 {x y:L2F L} {δ:ℝ} (hδ:0 ≤ δ) (h₁:x ≤ y.shift δ) (h₂:y ≤ x.shift δ) :
    dist x y ≤ δ * √(totalRank L) := by
  have up := addBd217 h₁
  have down := addBd217 h₂
  rw [mesId8 x y] at down
  rw [← mesId5 x y]
  refine dLeReal hδ (distsub x y) ?_
  filter_upwards [up, ae_of_ae_map measurable_swap.aemeasurable down] with p hp hq
  rw [Prod.fst_swap, Prod.snd_swap] at hq
  exact abs_le.2 ⟨by linarith, by linarith⟩
/-- 由max_eq_right推得tendstoGeTop -/
theorem tendstoGeTop (x:L2F L):Tendsto (fun A:ℝ≥0 => truncate A x) atTop (𝓝 x) := by
  have lim:Tendsto (fun A:ℝ≥0 => ∫ a, (max (|a| - A) 0)^2 ∂x.rankMes) atTop (𝓝 (∫ _, (0:ℝ) ∂x.rankMes)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun a => a^2) (.of_forall fun A => by fun_prop)
      (.of_forall fun A => .of_forall fun a => ?_) (memLpA x).integrable_sq (.of_forall fun a => ?_)
    · rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs a]
      exact pow_le_pow_left₀ (le_max_right _ _) (max_le (sub_le_self _ A.2) (abs_nonneg a)) 2
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop ‖a‖₊] with A hA
      rw [max_eq_right (sub_nonpos.2 (show |a| ≤ A from hA)), zero_pow two_ne_zero]
  simp only [← distEqMax, integral_zero] at lim
  rw [tendsto_iff_dist_tendsto_zero]
  simpa only [Real.sqrt_sq dist_nonneg, Real.sqrt_zero, dist_comm] using lim.sqrt
end L2F.IntAemeasurable
end APF
end
end

/- P.M68411 -/
section
open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
namespace L2F.IntAemeasurable
variable {L:Type*} [CRL L]
/-- 子模系中p.1可积 -/
theorem intgGtReal (x y:L2F L):Integrable (fun p:ℝ × ℝ => p.1*p.2) (rankMeas x y) :=
  (memGtMes x y).integrable_mul (memGtMes2 x y)
/-- 将mixMoment x x展开为积分 -/
theorem int41 (x:L2F L):mixMoment x x = ∫ a, a^2 ∂x.rankMes := by
  rw [mixMoment, mesId12, integral_map (by fun_prop) (by fun_prop)]
  simp only [sq]
/-- 将mixMoment x x展开为积分 -/
theorem mes33 (x y:L2F L):mixMoment x x = ∫ p, p.1^2 ∂rankMeas x y := by
  rw [int41, ← mapMes x y, integral_map measurable_fst.aemeasurable (by fun_prop)]
/-- 将mixMoment y y展开为积分 -/
theorem mes35 (x y:L2F L):mixMoment y y = ∫ p, p.2^2 ∂rankMeas x y := by
  rw [int41, ← mapsndMes x y, integral_map measurable_snd.aemeasurable (by fun_prop)]
/-- 把积分化为和 -/
theorem mesEqAdd2 (x y:L2F L) (α β γ:ℝ) :
    ∫ p, (α*p.1^2+β*p.2^2+γ*(p.1*p.2)) ∂rankMeas x y = α*mixMoment x x+β*mixMoment y y+γ*mixMoment x y := by
  have h₁ := (memGtMes x y).integrable_sq.const_mul α
  have h₂ := (memGtMes2 x y).integrable_sq.const_mul β
  have h₃:Integrable (fun p:ℝ × ℝ => α*p.1^2+β*p.2^2) (rankMeas x y) := h₁.add h₂
  rw [integral_add h₃ ((intgGtReal x y).const_mul γ), integral_add h₁ h₂, integral_const_mul,
    integral_const_mul, integral_const_mul, ← mes33, ← mes35, ← mixMoment]
/-- 用外延性，把幂化为和 -/
theorem distEqAdd4 (x y:L2F L):dist x y^2 = mixMoment x x+mixMoment y y-2*mixMoment x y := by
  calc dist x y^2 = ∫ p, (1*p.1^2+1*p.2^2 + -2*(p.1*p.2)) ∂rankMeas x y := by
        rw [distsub]; congr 1; ext p; ring
    _ = mixMoment x x+mixMoment y y-2*mixMoment x y := by rw [mesEqAdd2]; ring
/-- 环化简，将mixMoment化为积 -/
theorem evalIffEqMul8 (s t:ℝ≥0) (x y:L2F L):mixMoment (dilate s x) (dilate t y) = s*t*mixMoment x y := by
  rw [mixMoment, mes13, integral_map (by fun_prop) (by fun_prop), mixMoment, ← integral_const_mul]
  congr 1; ext p; ring
/-- 逐点得dilate 1 x=x -/
theorem evalIffEqX (x:L2F L):dilate 1 x = x := by apply APF.L2F.ext; funext a; simp [zEqCone]
/-- 逐点得dilate 0 x=const 0 -/
theorem evalIffEqConst (x:L2F L):dilate 0 x = const 0 := by apply APF.L2F.ext; funext a; simp [zEqCone]
/-- 将mixMoment化为积 -/
theorem evalIffEqMul6 (t:ℝ≥0) (x y:L2F L):mixMoment x (dilate t y) = t*mixMoment x y := by
  simpa [evalIffEqX] using evalIffEqMul8 1 t x y
/-- 化简得mixMoment x (const 0)=0 -/
theorem constEqZero9 (x:L2F L):mixMoment x (const 0) = 0 := by
  simpa [evalIffEqConst] using evalIffEqMul6 0 x x
/-- 环化简，将幂写作mixMoment值 -/
theorem dist76 (x:L2F L):dist x (const 0)^2 = mixMoment x x := by
  rw [distEqAdd4, constEqZero9, constEqZero9]; ring
/-- 环化简，将mixMoment化为和 -/
theorem add579 (x y:L2F L):mixMoment (convolution x y) (convolution x y) = mixMoment x x+mixMoment y y+2*mixMoment x y := by
  calc mixMoment (convolution x y) (convolution x y) = ∫ p, (1*p.1^2+1*p.2^2+2*(p.1*p.2)) ∂rankMeas x y := by
        rw [int41, add60, integral_map (by fun_prop) (by fun_prop)]; congr 1; ext p; ring
    _ = mixMoment x x+mixMoment y y+2*mixMoment x y := by rw [mesEqAdd2]; ring
/-- 环化简，将mixMoment化为和 -/
theorem add498 (x y:L2F L):mixMoment x (convolution x y) = mixMoment x x+mixMoment x y := by
  calc mixMoment x (convolution x y) = ∫ p, (1*p.1^2+0*p.2^2+1*(p.1*p.2)) ∂rankMeas x y := by
        rw [mixMoment, evalIffEqMes, integral_map (by fun_prop) (by fun_prop)]; congr 1; ext p; ring
    _ = mixMoment x x+mixMoment x y := by rw [mesEqAdd2]; ring
/-- 线性组合得CAT0 (L2F L) -/
theorem iccI:CAT0 (L2F L) := by
  have := completeSpace (L := L)
  refine CAT0.priorityGroup dnsfinRange fun x hx y hy => ⟨dilate (1/2) (convolution x y), fun z _ => ?_⟩
  have hIntMap := mesBd z hx hy
  rw [distEqAdd4, distEqAdd4, distEqAdd4, distEqAdd4, evalIffEqMul8, evalIffEqMul6, add579]
  push_cast
  linarith
/-- 逐点核对dilate的等式 -/
theorem evalIffE2 (s t:ℝ≥0) (x:L2F L):dilate (s*t) x = dilate s (dilate t x) := by
  rcases eq_or_ne s 0 with rfl | hs
  · rw [zero_mul, evalIffEqConst, evalIffEqConst]
  apply APF.L2F.ext; funext a
  rcases eq_or_ne t 0 with rfl | ht
  · have pos:(0:ℝ) < s := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hs)
    rw [mul_zero, evalIffEqConst, evalIffEqStep hs, constEqBot, constEqBot]
    simp only [div_le_iff₀ pos, zero_mul]
  · rw [evalIffEqStep (mul_ne_zero hs ht), evalIffEqStep hs, evalIffEqStep ht, NNReal.coe_mul, div_div]
/-- 将dist值化为t*dist x y -/
theorem dist72 (t:ℝ≥0) (x y:L2F L):dist (dilate t x) (dilate t y) = t*dist x y := by
  rw [← sq_eq_sq₀ dist_nonneg (by positivity), mul_pow, distEqAdd4, distEqAdd4, evalIffEqMul8, evalIffEqMul8, evalIffEqMul8]
  ring
/-- 改写证环化简求dist的值 -/
theorem dist77 (s t:ℝ≥0) (x:L2F L) :
    dist (dilate s x) (dilate t x) = |(s:ℝ)-t| * dist x (const 0) := by
  rw [← sq_eq_sq₀ dist_nonneg (by positivity), mul_pow, sq_abs, dist76, distEqAdd4, evalIffEqMul8,
    evalIffEqMul8, evalIffEqMul8]
  ring
/-- 将dist值化为1/2*dist x y -/
theorem dist70 (x y:L2F L):dist x (dilate (1/2) (convolution x y)) = 1/2*dist x y := by
  rw [← sq_eq_sq₀ dist_nonneg (by positivity), mul_pow, distEqAdd4, distEqAdd4, evalIffEqMul8, evalIffEqMul6,
    add579, add498]
  push_cast
  ring
end L2F.IntAemeasurable
end APF
end
end

/- P.M44585 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
universe u
namespace L2F
variable {L:Type*} [CRL L]
/-- 子模系中有CAT0 (L2F L) -/
theorem iccI:CAT0 (L2F L) := IntAemeasurable.iccI
/-- 为L2F L给出CAT0 -/
instance:CAT0 (L2F L) := iccI
/-- 逐点得dilate 1 x=x -/
theorem evalIffEqX (x:L2F L):dilate 1 x = x := by apply APF.L2F.ext; funext a; simp [zEqCone]
/-- 核对dilate (s*t) x与dilate相等 -/
theorem evalIffE2 (s t:ℝ≥0) (x:L2F L):dilate (s*t) x = dilate s (dilate t x) := IntAemeasurable.evalIffE2 s t x
/-- 逐点得dilate 0 x=const 0 -/
theorem evalIffEqConst (x:L2F L):dilate 0 x = const 0 := by apply APF.L2F.ext; funext a; simp [zEqCone]
/-- 将dist值化为t*dist x y -/
theorem dist72 (t:ℝ≥0) (x y:L2F L):dist (dilate t x) (dilate t y) = t*dist x y := IntAemeasurable.dist72 t x y
/-- 核对距离与dist相等 -/
theorem dist77 (s t:ℝ≥0) (x:L2F L) :
    dist (dilate s x) (dilate t x) = |(s:ℝ)-t| * dist x (const 0) := IntAemeasurable.dist77 s t x
/-- 为L2F L给出RMA -/
instance:RMA (L2F L) where
  zero := const 0
  smul := dilate
  one_smul := evalIffEqX
  mul_smul := evalIffE2
  zero_smul' := evalIffEqConst
  dist_smul_eq_mul := dist72
  dist_smul_smul_eq_abs_sub := dist77
/-- 按定义，把0:L2F L化为const 0 -/
theorem const2:(0:L2F L) = const 0 := rfl
/-- 按定义得t•x=dilate t x -/
theorem arLeftMat (t:ℝ≥0) (x:L2F L):t • x = dilate t x := rfl
/-- 核对阶梯值与分段式相等 -/
theorem stepEqBot (a:ℝ):(0:L2F L).step a = if a ≤ 0 then ⊤ else ⊥ := rfl
/-- 推出(t•x).step a=x.step (a/t) -/
theorem stepBd {t:ℝ≥0} (ht:t ≠ 0) (x:L2F L) (a:ℝ):(t • x).step a = x.step (a/t) := ite_eq_right ht
open RMA
/-- 要求(APF.RMA.box x x')=0 -/
def IsOpp (x x':L2F L):Prop := (APF.RMA.box x x') = 0
/-- 要求子模系中和为零 -/
def PairingsAt (x x':L2F L) (S:L):Prop := cPair (ofLatEl S) x+cPair (ofLatEl S) x' = 0
/-- 要求PairingsAt x x' (z.step a) -/
def stepCan (x x' z:L2F L):Prop := ∀ a, PairingsAt x x' (z.step a)
/-- 要求TopConst含topA及comapBdL -/
structure TopConst {J:Type} (x x':J → L2F L):Prop where
  topA: ∀ j, IsOpp (x j) (x' j)
  comapBdL: ∀ i j, stepCan (x i) (x' i) (x j) ∧ stepCan (x i) (x' i) (x' j)
end L2F
end APF
end
end

/- P.M72803 -/
section
open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
namespace L2F.IntAemeasurable
variable {L:Type*} [CRL L]
open RLat
/-- 选取b控制rkDist -/
theorem stepStrictBd4 (x:L2F L) {D:Set ℝ} (hD:Dense D) (a:ℝ) {ε:ℝ} (hε:0 < ε) :
    ∃ b ∈ D, rkDist (x.step a) (x.step b) < ε := by
  have dir:Directed (· ≥ ·) fun b:Iio a => x.step b := (x.anti.comp_monotone (Subtype.mono_coe _)).directed_ge
  have ballContinuousAt := CRL.isGLBGt dir
  rw [show ⨅ b:Iio a, x.step b = x.step a from ((x.left a).trans iInf_subtype').symm] at ballContinuousAt
  obtain ⟨_, ⟨b₀, rfl⟩, -, h₀⟩ := ballContinuousAt.exists_between (lt_add_of_pos_right _ hε)
  obtain ⟨b, hb, h₁, h₂⟩ := hD.exists_between (show b₀.1 < a from b₀.2)
  refine ⟨b, hb, ?_⟩
  have := strictMonotoneLe (x.anti h₁.le)
  rw [subE3 (x.anti h₂.le)]
  linarith
/-- 改写证条件集闭 -/
theorem clMem {S:Set L} (hS:isAlgIsRing S ⊆ S):IsClosed {x:L2F L | ∀ a, x.step a ∈ S} := by
  refine IsSeqClosed.isClosed fun x y hx lim a => ?_
  obtain ⟨k, -, conv⟩ := strictGtStep lim
  have mem: ∀ᵐ b, y.step b ∈ S := by
    filter_upwards [conv] with b hb
    refine hS fun ε hε => ?_
    obtain ⟨n, hn⟩ := (hb.eventually (gt_mem_nhds hε)).exists
    exact ⟨_, hx (k n) b, by rwa [supInfCommEq]⟩
  refine hS fun ε hε => ?_
  obtain ⟨b, hb, opTgt⟩ := stepStrictBd4 y (Measure.dense_of_ae mem) a hε
  exact ⟨_, hb, opTgt⟩
/-- 子模系中条件集闭 -/
theorem clBd:IsClosed {p:L2F L × L2F L | p.1 ≤ p.2} := by
  refine IsSeqClosed.isClosed fun p q hp lim => ?_
  obtain ⟨k, hk, hLimFstNhds⟩ := strictGtStep lim.fst_nhds
  obtain ⟨m, hm, hLimSndNhds⟩ := strictGtStep (lim.snd_nhds.comp hk.tendsto_atTop)
  have le: ∀ᵐ a, q.1.step a ≤ q.2.step a := by
    filter_upwards [hLimFstNhds, hLimSndNhds] with a h₁ h₂
    exact xLeY2 (h₁.comp hm.tendsto_atTop) h₂ (.of_forall fun n => hp (k (m n)) a)
  exact cBd5 (Measure.dense_of_ae le) fun _ h => h
end L2F.IntAemeasurable
end APF
end
end

/- P.M99878 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
universe u
namespace L2F
variable {L:Type*} [CRL L]
open RMA
/-- 把APF.RMA.box化为convolution -/
theorem distIffEq (x y:L2F L):(APF.RMA.box x y) = convolution x y := by
  have left:dist x (dilate (1/2) (convolution x y)) ≤ 1/2*dist x y := (IntAemeasurable.dist70 x y).le
  have right:dist (dilate (1/2) (convolution x y)) y ≤ (1-1/2)*dist x y := by
    rw [dist_comm, convolution_comm, IntAemeasurable.dist70, dist_comm]; linarith
  rw [box, CAT0.mid, ← CAT0.pId (by norm_num) left right, ← arLeftMat, ← mul_smul]
  norm_num
/-- 把阶梯值化为下确界 -/
theorem stepEqIcc (x y:L2F L) (c:ℝ):(APF.RMA.box x y).step c =
    ⨅ c' ∈ Set.Iio c, ⨆ a, x.step a ⊓ y.step (c'-a) := by rw [distIffEq, stepEqIio2]
/-- 将cPair x y展开为积分 -/
theorem lowE (x y:L2F L):cPair x y = ∫ p, p.1*p.2 ∂rankMeas x y := by
  rw [cPair, radius, radius, const2, IntAemeasurable.dist76, IntAemeasurable.dist76, IntAemeasurable.distEqAdd4, ← mixMoment]
  ring
/-- 把rankMes化为和 -/
theorem mes9 (x y:L2F L):(APF.RMA.box x y).rankMes = (rankMeas x y).map fun p => p.1+p.2 := by
  rw [distIffEq, add60]
/-- 验证子模系的LipschitzWith -/
theorem lipschitzGtLam (A:ℝ≥0):LipschitzWith 1 (truncate A:L2F L → L2F L) := IntAemeasurable.lipschitzGtLam A
/-- 以积分表示距离平方 -/
theorem distEqMax (A:ℝ≥0) (x:L2F L):dist x (x.truncate A)^2 = ∫ a, (max (|a| - A) 0)^2 ∂x.rankMes :=
  IntAemeasurable.distEqMax A x
/-- 以平方根项估计距离 -/
theorem distLeMul {δ θ:ℝ} (hδ:0 < δ) (x:L2F L):dist x (x.discretize δ θ hδ) ≤ δ * √(totalRank L) :=
  IntAemeasurable.distLeMul hδ x
/-- 验证和满足integratedDeg -/
theorem ioiDegBd (deg:L → ℝ) (P:Sublattice L) (h0:deg ⊥ = 0)
    (sup: ∀ a ∈ P, ∀ b ∈ P, deg a+deg b ≤ deg (a ⊔ b)+deg (a ⊓ b)) {x y:L2F L}
    (hx:(Set.range x.step).Finite) (hy:(Set.range y.step).Finite) (hx': ∀ a, x.step a ∈ P)
    (hy': ∀ a, y.step a ∈ P) :
    integratedDeg deg x+integratedDeg deg y ≤ integratedDeg deg (APF.RMA.box x y) ∧ ∀ a, (APF.RMA.box x y).step a ∈ P := by
  rw [distIffEq]
  exact ⟨degBd2 deg P h0 sup hx hy hx' hy', stepS hx hx' hy'⟩
/-- 改写比较APF.RMA.box的取值 -/
theorem boxInc {x x' y y':L2F L} (h:x ≤ x') (h':y ≤ y'):(APF.RMA.box x y) ≤ (APF.RMA.box x' y') := by
  rw [distIffEq, distIffEq]; exact IntAemeasurable.infLeInfBdLe h h'
/-- 把rankMeas化为映射 -/
theorem prod7 (x y:L2F L):rankMeas x (APF.RMA.box x y) = (rankMeas x y).map fun p => (p.1, p.1+p.2) := by
  rw [distIffEq, evalIffEqMes]
/-- 将box值化为x.shift c -/
theorem constEqAbs (x:L2F L) (c:ℝ):(APF.RMA.box x (const c)) = x.shift c := by rw [distIffEq, IntAemeasurable.constEqAbs2]
/-- 把APF.RMA.box化为平移 -/
theorem natAbsE2 (x y:L2F L) (c:ℝ):(APF.RMA.box (x.shift c) y) = (APF.RMA.box x y).shift c := by
  rw [distIffEq, distIffEq, IntAemeasurable.natAbs23]
/-- 改写证合并两次box运算 -/
theorem add235 (φ ψ:ℝ → ℝ) (hφ:PrimesPmin φ) (hψ:PrimesPmin ψ) (h:PrimesPmin (φ+ψ)) (V x:L2F L) :
    (APF.RMA.box (comp φ hφ V) (APF.RMA.box (comp ψ hψ V) x)) = (APF.RMA.box (comp (φ+ψ) h V) x) := by
  rw [distIffEq, distIffEq, distIffEq, IntAemeasurable.add306]
/-- 子模系中有comp id h x=x -/
theorem monotoneEqX (h:PrimesPmin id) (x:L2F L):comp id h x = x := IntAemeasurable.monotoneEqX h x
/-- 将数乘写作comp值 -/
theorem maxMinEq (t:ℝ≥0) (h:PrimesPmin fun a => t*a) (x:L2F L):t • x = comp _ h x := IntAemeasurable.evalIffEqMulGt t h x
/-- 把truncate化为comp -/
theorem stepLeMaxLeftEq (A:ℝ≥0) (h:PrimesPmin fun a => max (-A) (min A a)) (x:L2F L):truncate A x = comp _ h x :=
  IntAemeasurable.stepLeMaxLeftEq A h x
/-- 以积分表示距离平方 -/
theorem distEqInt (φ ψ:ℝ → ℝ) (hφ:PrimesPmin φ) (hψ:PrimesPmin ψ) (x:L2F L) :
    dist (comp φ hφ x) (comp ψ hψ x)^2 = ∫ a, (φ a-ψ a)^2 ∂x.rankMes := IntAemeasurable.distEqInt φ ψ hφ hψ x
/-- 验证comp满足LipschitzWith -/
theorem lipschitzWith4 {φ:ℝ → ℝ} (h:PrimesPmin φ) {K:ℝ≥0} (hK:LipschitzWith K φ) :
    LipschitzWith K (comp φ h:L2F L → L2F L) := IntAemeasurable.lipschitzWith4 h hK
/-- 验证tendstoGeTop -/
theorem tendstoGeTop (x:L2F L):Tendsto (fun A:ℝ≥0 => truncate A x) atTop (𝓝 x) := IntAemeasurable.tendstoGeTop x
/-- 推出dist x y≤δ*√(totalRank L) -/
theorem distLeMul4 {x y:L2F L} {δ:ℝ} (hδ:0 ≤ δ) (h₁:x ≤ y.shift δ) (h₂:y ≤ x.shift δ) :
    dist x y ≤ δ * √(totalRank L) := IntAemeasurable.distLeMul4 hδ h₁ h₂
/-- 子模系中条件集闭 -/
theorem clBd:IsClosed {p:L2F L × L2F L | p.1 ≤ p.2} := IntAemeasurable.clBd
/-- 子模系中条件集闭 -/
theorem clMem {S:Set L} (hS:RLat.isAlgIsRing S ⊆ S):IsClosed {x:L2F L | ∀ a, x.step a ∈ S} :=
  IntAemeasurable.clMem hS
end L2F
end APF
end
end

/- P.M71103 -/
section
open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
namespace L2F
open RMA
variable {L:Type*} [CRL L]
/-- 把rankMeas化为映射 -/
theorem mes19 (x y:L2F L) (c:ℝ) :
    rankMeas (x.shift c) y = (rankMeas x y).map fun p => (p.1+c, p.2) :=
  mesE _ _ fun a b => by
    rw [map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici), natAbsEqStep, ← jointIci]
    congr 1
    ext p
    simp [Prod.le_def]
/-- 阶梯滤过中函数可测 -/
private theorem msGt (a:ℝ) {f g:ℝ × ℝ → ℝ} (hf:Measurable f) (hg:Measurable g) :
    Measurable fun p:ℝ × ℝ => if a ≤ p.1 then f p else g p :=
  Measurable.ite (measurableSet_le measurable_const measurable_fst) hf hg
/-- 分类，把rankMeas化为映射 -/
theorem mes41 (x y:L2F L) (a:ℝ) :
    rankMeas (ofLatEl (x.step a)) y = (rankMeas x y).map fun p => (if a ≤ p.1 then 1 else 0, p.2) :=
  mesE _ _ fun c b => by
    rw [map_measureReal_apply ((msGt a measurable_const measurable_const).prodMk measurable_snd)
      (measurableSet_Ici.prod measurableSet_Ici)]
    rcases le_or_gt c 0 with h₀ | h₀
    · rw [stepEqTop _ h₀, top_inf_eq, ← mesEqStep3 x y]
      congr 1
      ext p
      by_cases h:a ≤ p.1 <;> simp [h, h₀, h₀.trans zero_le_one]
    rcases le_or_gt c 1 with h₁ | h₁
    · rw [stepEqS _ h₀ h₁, ← jointIci]
      congr 1
      ext p
      by_cases h:a ≤ p.1 <;> simp [h, h₀.not_ge, h₁, Prod.le_def]
    · rw [stepEqBot3 _ h₁, bot_inf_eq, CRL.val_bot, ← measureReal_empty (μ := rankMeas x y)]
      congr 1
      ext p
      by_cases h:a ≤ p.1 <;> simp [h, h₀.not_ge, h₁.not_ge]
/-- 推出x.mom1=∫ p,p.1∂rankMeas x y -/
theorem mes7 (x y:L2F L):x.mom1 = ∫ p, p.1 ∂rankMeas x y := by
  rw [mom1, ← mapMes x y, integral_map measurable_fst.aemeasurable (by fun_prop)]
/-- 推出y.mom1=∫ p,p.2∂rankMeas x y -/
theorem mes6 (x y:L2F L):y.mom1 = ∫ p, p.2 ∂rankMeas x y := by
  rw [mom1, ← mapsndMes x y, integral_map measurable_snd.aemeasurable (by fun_prop)]
/-- 阶梯滤过中p.1可积 -/
theorem integrableGt_2 (x y:L2F L):Integrable (fun p:ℝ × ℝ => p.1) (rankMeas x y) :=
  (memGtMes x y).integrable one_le_two
/-- 阶梯滤过中p.2可积 -/
theorem intgGtMes2 (x y:L2F L):Integrable (fun p:ℝ × ℝ => p.2) (rankMeas x y) :=
  (memGtMes2 x y).integrable one_le_two
/-- 阶梯滤过中p.1可积 -/
theorem intgGtMes4 (x y:L2F L):Integrable (fun p:ℝ × ℝ => p.1*p.2) (rankMeas x y) :=
  (memGtMes x y).integrable_mul (memGtMes2 x y)
/-- 将cPair化为和 -/
theorem mat33 (x y:L2F L) (c:ℝ):cPair (x.shift c) y = cPair x y+c*y.mom1 := by
  rw [lowE, lowE, mes19, integral_map (by fun_prop) (by fun_prop), mes6 x y, ← integral_const_mul,
    ← integral_add (intgGtMes4 x y) ((intgGtMes2 x y).const_mul c)]
  simp only [add_mul]
/-- 将cPair化为和 -/
theorem matE26 (x y:L2F L) (c:ℝ):cPair x (y.shift c) = cPair x y+c*x.mom1 := by
  rw [matE, mat33, matE]
/-- 逐点，把平移化为const c -/
theorem natAbsEqConst (c:ℝ):(0:L2F L).shift c = const c := by
  apply APF.L2F.ext; funext a; simp [stepEqBot, constEqBot]
/-- 改写得cPair (const c) y=c*y.mom1 -/
theorem matEqMul (c:ℝ) (y:L2F L):cPair (const c) y = c*y.mom1 := by
  rw [← natAbsEqConst, mat33, matEqZero2, zero_add]
/-- 把mom1化为和 -/
theorem natAbsEqAdd (x:L2F L) (c:ℝ):(x.shift c).mom1 = x.mom1+c*totalRank L := by
  rw [mes7 _ x, mes19, integral_map (by fun_prop) (by fun_prop), mes7 x x,
    integral_add (integrableGt_2 x x) (integrable_const c), integral_const, mesId5, smul_eq_mul, mul_comm]
/-- 化简证mom1为零 -/
theorem valEqZero6:(0:L2F L).mom1 = 0 := by
  simpa [matEqZero] using (matEqMul (L := L) 1 0).symm
/-- 把mom1化为积 -/
theorem cardEqC (c:ℝ):(const c:L2F L).mom1 = c*totalRank L := by
  rw [← natAbsEqConst, natAbsEqAdd, valEqZero6, zero_add]
/-- 化简得(t•x).mom1=t*x.mom1 -/
theorem mul2 (t:ℝ≥0) (x:L2F L):(t • x).mom1 = t*x.mom1 := by
  simpa [matEqMul] using matE2 t (const 1) x
/-- 将cPair展开为积分 -/
theorem matEqMes2 (x y:L2F L) (a:ℝ):cPair (ofLatEl (x.step a)) y = ∫ p, (if a ≤ p.1 then p.2 else 0) ∂rankMeas x y := by
  rw [lowE, mes41, integral_map
    ((msGt a measurable_const measurable_const).prodMk measurable_snd).aemeasurable (by fun_prop)]
  simp only [ite_mul, one_mul, zero_mul]
/-- 推出(ofLatEl S).step 1=S -/
theorem stepEqS2 (S:L):(ofLatEl S).step 1 = S := stepEqS S one_pos le_rfl
/-- 以交的值计算配对 -/
theorem matEqStep2 (x y:L2F L) (a b:ℝ) :
    cPair (ofLatEl (x.step a)) (ofLatEl (y.step b)) = val (x.step a ⊓ y.step b) := by
  have hm:Measurable fun p:ℝ × ℝ => (p.2, if a ≤ p.1 then (1:ℝ) else 0) :=
    measurable_snd.prodMk (msGt a measurable_const measurable_const)
  have law:rankMeas y (ofLatEl (x.step a)) = (rankMeas x y).map fun p => (p.2, if a ≤ p.1 then 1 else 0) := by
    rw [mesId8, mes41, Measure.map_map measurable_swap
      ((msGt a measurable_const measurable_const).prodMk measurable_snd)]
    rfl
  rw [matE, matEqMes2, law, integral_map hm.aemeasurable
    (msGt b measurable_snd measurable_const).aestronglyMeasurable, ← jointIci,
    ← integral_indicator_one (measurableSet_Ici.prod measurableSet_Ici)]
  congr 1
  ext p
  by_cases h:a ≤ p.1 <;> by_cases h':b ≤ p.2 <;> simp [indicator, h, h', Prod.le_def]
/-- 以交的值计算配对 -/
theorem mat29 (S T:L):cPair (ofLatEl S) (ofLatEl T) = val (S ⊓ T) := by
  simpa only [stepEqS2] using matEqStep2 (ofLatEl S) (ofLatEl T) 1 1
/-- 将ofLatEl的顶元值化为const -/
theorem topEqConst:ofLatEl (⊤ : L) = const 1 := by
  apply APF.L2F.ext; funext a; simp only [stepEqBot2, constEqBot]; split_ifs with h h' <;> first | rfl | linarith
/-- 逐点证ofLatEl为零 -/
theorem botEqZero:ofLatEl (⊥ : L) = 0 := by
  apply APF.L2F.ext; funext a; simp only [stepEqBot2, stepEqBot, ite_self]
/-- 化简得(ofLatEl S).mom1=val S -/
theorem matIdEq (S:L):(ofLatEl S).mom1 = val S := by
  simpa [topEqConst, matEqMul] using mat29 ⊤ S
/-- 改写得radius (ofLatEl S)^2=val S -/
theorem pow5 (S:L):radius (ofLatEl S)^2 = val S := by rw [← matEqPow, mat29, inf_idem]
/-- 以积分表示半径平方 -/
theorem powEqInt (x:L2F L):radius x^2 = ∫ a, a^2 ∂x.rankMes := by
  have diag:rankMeas x x = x.rankMes.map fun a => (a, a) := mesE _ _ fun a b => by
    rw [map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici), ← x.anti.map_sup, ← rankstep]
    congr 1
    ext p
    simp
  rw [← matEqPow, lowE, diag, integral_map (by fun_prop) (by fun_prop)]
  simp only [sq]
/-- 将rankMes写作x.rankMes值 -/
theorem stepIdEq {L':Type*} [CRL L'] (f:L →o L') (hvAux) (ht) (x:L2F L):(mapRank f hvAux ht x).rankMes = x.rankMes :=
  mesIciEq _ fun a => by rw [rankstep, stepE2, hvAux]
/-- 将mom1写作x.mom1值 -/
theorem msSndEq {L':Type*} [CRL L'] (f:L →o L') (hvAux) (ht) (x:L2F L) :
    (mapRank f hvAux ht x).mom1 = x.mom1 := by rw [mom1, stepIdEq, mom1]
/-- 将dist值化为dist x y -/
theorem dist30 {L':Type*} [CRL L'] (f:L →o L') (hvAux) (ht) (hi: ∀ a b, f (a ⊓ b) = f a ⊓ f b)
    (x y:L2F L):dist (mapRank f hvAux ht x) (mapRank f hvAux ht y) = dist x y := by
  simp only [distEqIoi, integratedRank, RLat.rel, stepE2, ← hi, hvAux]
/-- 化简证平移保持距离 -/
theorem dist17 (x y:L2F L) (c:ℝ):dist (x.shift c) (y.shift c) = dist x y := by
  have shift: ∀ (x y:L2F L) r, integratedRank (x.shift c) (y.shift c) r = integratedRank x y r := fun x y r => by
    rw [integratedRank, integratedRank, ← integral_sub_right_eq_self (fun a => RLat.rel (x.step a) (y.step (a-r))) c]
    simp only [natAbsEqStep, sub_right_comm]
  simp only [distEqIoi, shift]
/-- 反证得a∈Icc (-R) R -/
theorem aMemIcc {x:L2F L} {R:ℝ} (h₁:x.step (-R) = ⊤) (h₂: ∀ a > R, x.step a = ⊥) :
    ∀ᵐ a ∂x.rankMes, a ∈ Icc (-R) R := by
  have low: ∀ᵐ a ∂x.rankMes, a ∉ Iio (-R) := by
    refine measure_eq_zero_iff_ae_notMem.1 ((measureReal_eq_zero_iff).1 ?_)
    rw [realEqStep2, h₁, totalRank, sub_self]
  have high: ∀ᵐ a ∂x.rankMes, ∀ q:ℚ, R < q → a ∉ Ici (q:ℝ) := by
    refine ae_all_iff.2 fun q => ?_
    by_cases hq:R < q
    · have:x.rankMes (Ici (q:ℝ)) = 0 := (measureReal_eq_zero_iff).1 (by rw [rankstep, h₂ _ hq, CRL.val_bot])
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 this] with a ha _ using ha
    · exact ae_of_all _ fun a h => absurd h hq
  filter_upwards [low, high] with a ha hb
  refine ⟨not_lt.1 ha, not_lt.1 fun h => ?_⟩
  obtain ⟨q, h₁, h₂⟩ := exists_rat_btwn h
  exact hb q h₁ h₂.le
/-- 改写得radius x^2≤R^2*totalRank L -/
theorem powBd60 {x:L2F L} {R:ℝ} (h₁:x.step (-R) = ⊤) (h₂: ∀ a > R, x.step a = ⊥) :
    radius x^2 ≤ R^2*totalRank L := by
  rw [powEqInt, ← rankuniv x, mul_comm, ← smul_eq_mul, ← integral_const]
  refine integral_mono_ae (memLpA x).integrable_sq (integrable_const _) ?_
  filter_upwards [aMemIcc h₁ h₂] with a ha using sq_le_sq' ha.1 ha.2
/-- 分类证q.1可积 -/
private theorem intgGtVolume (x y:L2F L) (a b:ℝ) :
    Integrable (fun q:ℝ × ℝ × ℝ => if q.1 ≤ q.2.1 then q.2.2 else 0)
      ((volume.restrict (Ioc a b)).prod (rankMeas x y)) := by
  have bound:Integrable (fun q:ℝ × ℝ × ℝ => q.2.2) ((volume.restrict (Ioc a b)).prod (rankMeas x y)) :=
    (intgGtMes2 x y).comp_snd _
  refine bound.mono (Measurable.aestronglyMeasurable ?_) (ae_of_all _ fun q => ?_)
  · exact Measurable.ite (measurableSet_le measurable_fst (by fun_prop)) (by fun_prop) measurable_const
  · split_ifs <;> simp
/-- 由matEqMes2推得intervalGtMat -/
theorem intervalGtMat (x y:L2F L) (a b:ℝ) :
    IntervalIntegrable (fun c => cPair (ofLatEl (x.step c)) y) volume a b := by
  simp only [matEqMes2]
  exact ⟨(intgGtVolume x y a b).integral_prod_left, (intgGtVolume x y b a).integral_prod_left⟩
/-- 用外延性，将cPair化为和 -/
theorem mat60 {x:L2F L} {R:ℝ} (hR:0 ≤ R) (h₁:x.step (-R) = ⊤) (h₂: ∀ a > R, x.step a = ⊥)
    (y:L2F L):cPair x y = -R*y.mom1 + ∫ a in -R..R, cPair (ofLatEl (x.step a)) y := by
  have range: ∀ᵐ p ∂rankMeas x y, p.1 ∈ Icc (-R) R :=
    ae_of_ae_map measurable_fst.aemeasurable (by rw [mapMes]; exact aMemIcc h₁ h₂)
  have inner: ∀ᵐ p ∂rankMeas x y, ∫ a in Ioc (-R) R, (if a ≤ p.1 then p.2 else 0) = p.1*p.2+R*p.2 := by
    filter_upwards [range] with p hp
    have:(fun a => if a ≤ p.1 then p.2 else 0) = (Iic p.1).indicator fun _ => p.2 := by
      ext a; simp [indicator]
    rw [this, setIntegral_indicator measurableSet_Iic, Ioc_inter_Iic, min_eq_right hp.2, setIntegral_const,
      Real.volume_real_Ioc_of_le hp.1, smul_eq_mul]
    ring
  simp only [matEqMes2]
  rw [intervalIntegral.integral_of_le (by linarith), integral_integral_swap (intgGtVolume x y (-R) R),
    integral_congr_ae inner, integral_add (intgGtMes4 x y) ((intgGtMes2 x y).const_mul R),
    integral_const_mul, ← mes6, ← lowE]
  ring
end L2F
end APF
end
end

/- P.M03773 -/
section
open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.L2F.InfEqLeftStep
open RMA
variable {L:Type*} [CRL L]
/-- 用差定义evRange -/
private def evRange (s a:ℝ):ℝ := (if a ≤ s then 1 else 0)-if a ≤ 0 then 1 else 0
/-- 逐点，把evRange s化为差 -/
private theorem iocE (s:ℝ):evRange s = fun a => (Ioc 0 s).indicator 1 a-(Ioc s 0).indicator 1 a := by
  funext a
  simp only [evRange, indicator, mem_Ioc, Pi.one_apply]
  by_cases h₁:a ≤ s <;> by_cases h₂:a ≤ 0 <;> simp [h₁, h₂, not_le.1, not_lt.2]
/-- 分类，把绝对值化为和 -/
private theorem ioc6 (s a:ℝ): |evRange s a| = (Ioc 0 s).indicator 1 a+(Ioc s 0).indicator 1 a := by
  simp only [evRange, indicator, mem_Ioc, Pi.one_apply]
  by_cases h₁:a ≤ s <;> by_cases h₂:a ≤ 0 <;> simp [h₁, h₂, not_le.1, not_lt.2]
/-- 子模系中indicator可积 -/
private theorem intgIoc (a b:ℝ):Integrable ((Ioc a b).indicator (1:ℝ → ℝ)) :=
  (integrableOn_const measure_Ioc_lt_top.ne).integrable_indicator measurableSet_Ioc
/-- 将积分化为max (b-a) 0 -/
private theorem ioiEqLog (a b:ℝ): ∫ t, (Ioc a b).indicator (1:ℝ → ℝ) t = max (b-a) 0 := by
  rw [integral_indicator_one measurableSet_Ioc, Real.volume_real_Ioc]
/-- 改写证evRange s可积 -/
private theorem intg8 (s:ℝ):Integrable (evRange s) := by
  rw [iocE]; exact (intgIoc _ _).sub (intgIoc _ _)
/-- 改写得∫ a,evRange s a=s -/
private theorem ioiEqPow (s:ℝ): ∫ a, evRange s a = s := by
  rw [iocE, integral_sub (intgIoc _ _) (intgIoc _ _), ioiEqLog, ioiEqLog, sub_zero, zero_sub,
    max_zero_sub_max_neg_zero_eq_self]
/-- 化简得∫ a,|evRange s a|=|s| -/
private theorem int6 (s:ℝ): ∫ a, |evRange s a| = |s| := by
  simp only [ioc6]
  rw [integral_add (intgIoc _ _) (intgIoc _ _), ioiEqLog, ioiEqLog, sub_zero, zero_sub,
    max_zero_add_max_neg_zero_eq_abs_self]
/-- 化简证evRange可积 -/
private theorem intgGtProd (x y:L2F L) :
    Integrable (fun q:(ℝ × ℝ) × ℝ => evRange q.1.1 q.2*q.1.2) ((rankMeas x y).prod volume) := by
  have measGt:Measurable fun q:(ℝ × ℝ) × ℝ => evRange q.1.1 q.2*q.1.2 := by
    refine Measurable.mul (Measurable.sub ?_ ?_) (by fun_prop)
    · exact Measurable.ite (measurableSet_le measurable_snd (by fun_prop)) measurable_const measurable_const
    · exact Measurable.ite (measurableSet_le measurable_snd measurable_const) measurable_const measurable_const
  refine (integrable_prod_iff measGt.aestronglyMeasurable).2 ⟨.of_forall fun p => (intg8 p.1).mul_const p.2, ?_⟩
  simp only [Real.norm_eq_abs, abs_mul, integral_mul_const, int6]
  simpa only [abs_mul] using (intgGtMes4 x y).abs
/-- 分类，将差展开为积分 -/
private theorem stepEqInt (x y:L2F L) (a:ℝ) :
    cPair (ofLatEl (x.step a)) y-(if a ≤ 0 then y.mom1 else 0) = ∫ p, evRange p.1 a*p.2 ∂rankMeas x y := by
  have int:Integrable (fun p:ℝ × ℝ => if a ≤ p.1 then p.2 else 0) (rankMeas x y) :=
    ((intgGtMes2 x y).indicator (measurableSet_le (f := fun _ => a) measurable_const measurable_fst)).congr
      (.of_forall fun p => by simp [indicator])
  rw [matEqMes2, mes6 x y]
  split_ifs with h
  · rw [← integral_sub int (intgGtMes2 x y)]
    exact integral_congr_ae (.of_forall fun p => by simp [evRange, h, sub_mul])
  · rw [sub_zero]
    exact integral_congr_ae (.of_forall fun p => by simp [evRange, h])
/-- 化简证函数可积 -/
theorem intgGtStep2 (x y:L2F L) :
    Integrable fun a => cPair (ofLatEl (x.step a)) y-if a ≤ 0 then y.mom1 else 0 := by
  simp only [stepEqInt]
  exact (intgGtProd x y).integral_prod_right
/-- 将cPair x y展开为积分 -/
theorem integrableEqStep (x y:L2F L):cPair x y = ∫ a, (cPair (ofLatEl (x.step a)) y-if a ≤ 0 then y.mom1 else 0) := by
  simp only [stepEqInt]
  rw [← integral_integral_swap (intgGtProd x y), lowE]
  simp only [integral_mul_const, ioiEqPow]
/-- 证明S⊓x.step a可积 -/
theorem intgGtStep (S:L) (x:L2F L) :
    Integrable fun a => val (S ⊓ x.step a)-if a ≤ 0 then val S else 0 := by
  simpa only [mat29, matIdEq, inf_comm S] using intgGtStep2 x (ofLatEl S)
/-- 以交的值计算配对 -/
theorem stepE3 (S:L) (x:L2F L) :
    cPair (ofLatEl S) x = ∫ a, (val (S ⊓ x.step a)-if a ≤ 0 then val S else 0) := by
  simpa only [mat29, matIdEq, inf_comm S, matE x] using integrableEqStep x (ofLatEl S)
/-- 将幂写作RLat.rkDist值 -/
theorem dist19 (S T:L):dist (ofLatEl S) (ofLatEl T)^2 = RLat.rkDist S T := by
  rw [intIoi, pow5, pow5, mat29, RLat.add27]
/-- 由mem_iInter推得tendstoGtStep -/
theorem tendstoGtStep (x:L2F L) (a:ℝ) :
    Tendsto (fun b => val (x.step b)) (𝓝[<] a) (𝓝 (val (x.step a))) := by
  have lim := tendsto_measure_biInter_gt (μ := x.rankMes) (a := -a) (s := fun r => Ici (-r))
    (fun _ _ => measurableSet_Ici.nullMeasurableSet) (fun i j _ h => Ici_subset_Ici.2 (neg_le_neg h))
    ⟨-a+1, by simp, measure_ne_top _ _⟩
  have e: ⋂ r > -a, Ici (-r) = Ici a := by
    ext s
    simp only [mem_iInter, mem_Ici]
    exact ⟨fun h => le_of_forall_lt_imp_le_of_dense fun b hb => by simpa using h (-b) (neg_lt_neg hb),
      fun h r hr => by linarith⟩
  rw [e] at lim
  have neg:Tendsto (fun b:ℝ => -b) (𝓝[<] a) (𝓝[>] (-a)) := tendsto_neg_nhdsLT
  simpa only [← rankstep, Function.comp_def, neg_neg, Measure.real] using
    ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp lim).comp neg
/-- 由subE3推得tendstoGtStep3 -/
theorem tendstoGtStep3 (x:L2F L) (a:ℝ) :
    Tendsto (fun b => ofLatEl (x.step b)) (𝓝[<] a) (𝓝 (ofLatEl (x.step a))) := by
  have lim:Tendsto (fun b => √(val (x.step b)-val (x.step a))) (𝓝[<] a) (𝓝 0) := by
    simpa using ((tendstoGtStep x a).sub_const (val (x.step a))).sqrt
  refine tendsto_iff_dist_tendsto_zero.2 (lim.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with b hb
  rw [← RLat.subE3 (x.anti (le_of_lt hb)), RLat.supInfCommEq, ← dist19, Real.sqrt_sq dist_nonneg]
/-- 验证tendstoGtStep7 -/
theorem tendstoGtStep7 (x y:L2F L) (a:ℝ) :
    Tendsto (fun b => cPair (ofLatEl (x.step b)) y) (𝓝[<] a) (𝓝 (cPair (ofLatEl (x.step a)) y)) :=
  ((contGtMat.comp (Continuous.prodMk_left y)).tendsto _).comp (tendstoGtStep3 x a)
/-- 由mat29推得tendstoGtStep5 -/
theorem tendstoGtStep5 (S:L) (x:L2F L) (a:ℝ) :
    Tendsto (fun b => val (S ⊓ x.step b)) (𝓝[<] a) (𝓝 (val (S ⊓ x.step a))) := by
  simpa only [mat29, inf_comm S] using tendstoGtStep7 x (ofLatEl S) a
/-- 子模系中有u≤v -/
theorem uLeV2 {f g:ℝ → ℝ} {a u v:ℝ} (ae: ∀ᵐ b, b < a → f b ≤ g b)
    (hf:Tendsto f (𝓝[<] a) (𝓝 u)) (hg:Tendsto g (𝓝[<] a) (𝓝 v)):u ≤ v := by
  refine le_of_tendsto_of_tendsto_of_frequently hf hg ((nhdsLT_basis a).frequently_iff.2 fun l hl => ?_)
  obtain ⟨b, hb, mem⟩ := (Measure.dense_of_ae ae).exists_between hl
  exact ⟨b, mem, hb mem.2⟩
/-- 由单调性证双向比较得f a=g a -/
theorem leMonoEq {f g:ℝ → ℝ} (ae:f =ᵐ[volume] g) {a:ℝ}
    (hf:Tendsto f (𝓝[<] a) (𝓝 (f a))) (hg:Tendsto g (𝓝[<] a) (𝓝 (g a))):f a = g a :=
  le_antisymm (uLeV2 (ae.mono fun _ h _ => h.le) hf hg) (uLeV2 (ae.mono fun _ h _ => h.ge) hg hf)
/-- 双向比较得f=ᵐ[volume] g -/
theorem fEqVolume {f g:ℝ → ℝ} (hf:Integrable f) (hg:Integrable g) (le: ∀ᵐ a, f a ≤ g a)
    (h: ∫ a, g a ≤ ∫ a, f a):f =ᵐ[volume] g :=
  (integral_eq_iff_of_ae_le hf hg le).1 ((integral_mono_ae hf hg le).antisymm h)
/-- 将integratedDeg展开为积分 -/
theorem deg2 {deg:L → ℝ} {x:L2F L}
    (int:Integrable fun a => deg (x.step a)-if a ≤ 0 then deg ⊤ else 0) :
    integratedDeg deg x = ∫ a, (deg (x.step a)-if a ≤ 0 then deg ⊤ else 0) := by
  rw [← integral_add_compl measurableSet_Ioi int, compl_Ioi, integratedDeg]
  congr 1
  · exact setIntegral_congr_fun measurableSet_Ioi fun a ha => by simp [(mem_Ioi.1 ha).not_ge]
  · exact setIntegral_congr_fun measurableSet_Iic fun a ha => by simp [mem_Iic.1 ha]
/-- 改写得cPair (ofLatEl⊤) x=x.mom1 -/
theorem top3 (x:L2F L):cPair (ofLatEl ⊤) x = x.mom1 := by rw [topEqConst, matEqMul, one_mul]
/-- 把cPair z x化为integratedDeg -/
theorem degTopGt (z x:L2F L):cPair z x = integratedDeg (fun S => cPair (ofLatEl S) x) z := by
  rw [deg2] <;> simp only [top3]
  exacts [integrableEqStep z x, intgGtStep2 z x]
end APF.L2F.InfEqLeftStep
end
end

/- P.M81167 -/
section
open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.L2F.InfEqLeftStep
open RMA
variable {L:Type*} [CRL L]
/-- 分类估计和的上界 -/
theorem matBd20 (x:L2F L) (S T:L) :
    cPair (ofLatEl S) x+cPair (ofLatEl T) x ≤ cPair (ofLatEl (S ⊔ T)) x+cPair (ofLatEl (S ⊓ T)) x := by
  have int := fun U => intgGtStep U x
  simp only [stepE3]
  rw [← integral_add (int _) (int _), ← integral_add (int _) (int _)]
  refine integral_mono ((int _).add (int _)) ((int _).add (int _)) fun a => ?_
  have h₁ := RLat.addBd41 (x.step a) S T
  have h₂ := RLat.val_sup_add_val_inf S T
  simp only [inf_comm (x.step a)] at h₁
  dsimp only
  split_ifs <;> linarith
/-- 改写求dist的值 -/
theorem dist94 (S T:L):dist (ofLatEl S) (ofLatEl T) = √(RLat.rkDist S T) := by
  rw [← dist19, Real.sqrt_sq dist_nonneg]
/-- 用积控制两项之差 -/
theorem matTop (S T:L) (x:L2F L) :
    |cPair (ofLatEl S) x-cPair (ofLatEl T) x| ≤ radius x * √(RLat.rkDist S T) := by
  rw [matE _ x, matE _ x, ← dist94]
  exact matLeDist2 x _ _
/-- 子模系中差的上界 -/
private theorem stepBd14 (S:L) {x y:L2F L} (h:x ≤ y) (a:ℝ) :
    val (S ⊓ x.step a)-(if a ≤ 0 then val S else 0) ≤ val (S ⊓ y.step a)-if a ≤ 0 then val S else 0 :=
  sub_le_sub_right (strictMonotoneLe (inf_le_inf_left S (h a))) _
/-- 比较cPair在x和y处 -/
theorem matBd49 (S:L) {x y:L2F L} (h:x ≤ y):cPair (ofLatEl S) x ≤ cPair (ofLatEl S) y := by
  rw [stepE3, stepE3]
  exact integral_mono (intgGtStep S x) (intgGtStep S y) (stepBd14 S h)
/-- 由indicator推得maxBd4 -/
theorem maxBd4 {x y:L2F L} (h: ∀ a, 0 ≤ cPair (ofLatEl (x.step a)) y) (c:ℝ) :
    ∫ a, max (a-c) 0 ∂x.rankMes ≤ ∫ a, max (a-c) 0 ∂(APF.RMA.box x y).rankMes := by
  have revA:Integrable (fun p:ℝ × ℝ => max (p.1-c) 0) (rankMeas x y) :=
    ((integrableGt_2 x y).sub (integrable_const c)).pos_part
  have hIntegrableEqInt:Integrable (fun p:ℝ × ℝ => if c ≤ p.1 then p.2 else 0) (rankMeas x y) :=
    ((intgGtMes2 x y).indicator (measurableSet_le (f := fun _ => c) measurable_const measurable_fst)).congr
      (.of_forall fun p => by simp [indicator])
  have rangeInt:Integrable (fun p:ℝ × ℝ => max (p.1+p.2-c) 0) (rankMeas x y) :=
    (((integrableGt_2 x y).add (intgGtMes2 x y)).sub (integrable_const c)).pos_part
  rw [mes9, ← mapMes x y, integral_map (by fun_prop) (by fun_prop), integral_map (by fun_prop) (by fun_prop)]
  refine (le_add_of_nonneg_right (h c)).trans ?_
  rw [matEqMes2, ← integral_add revA hIntegrableEqInt]
  refine integral_mono (revA.add hIntegrableEqInt) rangeInt fun p => ?_
  dsimp only
  split_ifs with hp
  · rw [max_eq_left (sub_nonneg.2 hp)]
    exact le_max_of_le_left (by linarith)
  · rw [max_eq_right (sub_nonpos.2 (not_le.1 hp).le), add_zero]
    exact le_max_right _ _
end APF.L2F.InfEqLeftStep
end
end

/- P.M83562 -/
section
open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.L2F.InfEqLeftStep
open RMA
variable {L:Type*} [CRL L]
variable {x x':L2F L}
/-- 用量化式刻画IsOpp x x' -/
theorem mesIff:IsOpp x x' ↔ ∀ᵐ p ∂rankMeas x x', p.1+p.2 = 0 := by
  constructor
  · intro h
    have zero: ∀ᵐ a ∂(0:L2F L).rankMes, a ∈ Icc (-0:ℝ) 0 :=
      aMemIcc (constEqTop2 (by simp)) fun a ha => constEqBot3 ha
    rw [← h, mes9] at zero
    filter_upwards [ae_of_ae_map (by fun_prop) zero] with p hp using by simpa using hp
  · intro h
    refine iffEqZeroDist.1 (pow_eq_zero_iff two_ne_zero |>.1 ?_)
    rw [powEqInt, mes9, integral_map (by fun_prop) (by fun_prop)]
    exact integral_eq_zero_of_ae (h.mono fun p hp => by simp [hp])
/-- 把rankMeas化为映射 -/
theorem mes47 (h:IsOpp x x'):rankMeas x x' = x.rankMes.map fun a => (a, -a) := by
  rw [← mapMes x x', Measure.map_map (by fun_prop) measurable_fst]
  refine Measure.map_id.symm.trans (Measure.map_congr ?_)
  filter_upwards [mesIff.1 h] with p hp using Prod.ext rfl (eq_neg_of_add_eq_zero_right hp)
/-- 按定义，把x'.rankMes化为映射 -/
theorem negE (h:IsOpp x x'):x'.rankMes = x.rankMes.map Neg.neg := by
  rw [← mapsndMes x x', mes47 h, Measure.map_map measurable_snd (by fun_prop)]
  rfl
/-- 改写得x'.mom1=-x.mom1 -/
theorem negMapEq (h:IsOpp x x'):x'.mom1 = -x.mom1 := by
  rw [mom1, negE h, integral_map (by fun_prop) (by fun_prop), integral_neg, mom1]
/-- 用外延性求val的值 -/
theorem stepEqReal (h:IsOpp x x') (a b:ℝ):val (x.step a ⊓ x'.step (-b)) = x.rankMes.real (Icc a b) := by
  rw [← jointIci, mes47 h, map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici)]
  congr 1
  ext s
  simp [Prod.le_def]
/-- 用和控制totalRank L -/
theorem stepBd61 (h:IsOpp x x') (a:ℝ):totalRank L ≤ val (x.step a)+val (x'.step (-a)) := by
  have e:val (x'.step (-a)) = x.rankMes.real (Iic a) := by
    rw [← rankstep, negE h, map_measureReal_apply (by fun_prop) measurableSet_Ici]
    congr 1
    ext s
    simp
  have := measureReal_mono (μ := x.rankMes) (Iio_subset_Iic_self (a := a))
  rw [realEqStep2] at this
  linarith
/-- 改写得x.step a⊓x'.step (-b)=⊥ -/
theorem stepEqBot15 (h:IsOpp x x') {a b:ℝ} (hab:x.rankMes (Icc a b) = 0):x.step a ⊓ x'.step (-b) = ⊥ :=
  CRL.aEqBot (by rw [stepEqReal h, Measure.real, hab, ENNReal.toReal_zero])
/-- 改写得val (S⊔T)=val S+val T -/
private theorem add358 {S T:L} (h:S ⊓ T = ⊥):val (S ⊔ T) = val S+val T := by
  rw [← RLat.val_sup_add_val_inf, h, CRL.val_bot, add_zero]
/-- 用of_eq推出IsCompl -/
theorem isComplStep2 (h:IsOpp x x') {a:ℝ} (ha:x.rankMes {a} = 0):IsCompl (x.step a) (x'.step (-a)) := by
  have finSuccEquivGtScalarColumnImage := stepEqBot15 h (a := a) (b := a) (by rwa [Icc_self])
  exact .of_eq finSuccEquivGtScalarColumnImage (CRL.aEqTop (by rw [add358 finSuccEquivGtScalarColumnImage]; exact stepBd61 h a))
/-- 构造IsCompl所需见证 -/
theorem isComplIoi2 (h:IsOpp x x') (a:ℝ):IsCompl (x.step a) (⨆ b ∈ Ioi (-a), x'.step b) := by
  have finSuccEquivGtScalarColumnImage: ∀ c < a, x.step a ⊓ x'.step (-c) = ⊥ := fun c hc =>
    stepEqBot15 h (by rw [Icc_eq_empty hc.not_ge, measure_empty])
  refine .of_eq ?_ (CRL.aEqTop ?_)
  · have:Nonempty (Ioi (-a)) := ⟨⟨-a+1, by simp⟩⟩
    have dir:Directed (· ≤ ·) fun b:Ioi (-a) => x'.step b :=
      (x'.anti.comp_monotone (Subtype.mono_coe _)).directed_le
    rw [iSup_subtype', CRL.infLeInfLeftBdEq dir]
    exact iSup_eq_bot.2 fun b => by simpa using finSuccEquivGtScalarColumnImage (-b) (neg_lt.1 b.2)
  · rw [← add_le_add_iff_right (val (x.step a))]
    refine uLeV2 (f := fun _ => totalRank L+val (x.step a)) (.of_forall fun c hc => ?_) tendsto_const_nhds
      ((tendstoGtStep x a).const_add _)
    have h₁ := add358 (finSuccEquivGtScalarColumnImage c hc)
    have h₂ := strictMonotoneLe (sup_le_sup_left
      (le_iSup₂ (f := fun b (_:b ∈ Ioi (-a)) => x'.step b) (-c) (neg_lt_neg hc)) (x.step a))
    linarith [stepBd61 h c]
/-- 由jointIci推得mesAux17 -/
private theorem mesAux17 {a b:ℝ} (h:IsCompl (x.step a) (x'.step b)) :
    ∀ᵐ p ∂rankMeas x x', ¬(a ≤ p.1 ∧ b ≤ p.2) ∧ (a ≤ p.1 ∨ b ≤ p.2) := by
  have meet:(rankMeas x x').real (Ici a ×ˢ Ici b) = 0 := by rw [jointIci, h.inf_eq_bot, CRL.val_bot]
  have m₁:MeasurableSet (Ici a ×ˢ (univ:Set ℝ)) := measurableSet_Ici.prod .univ
  have m₂:MeasurableSet ((univ:Set ℝ) ×ˢ Ici b) := .prod .univ measurableSet_Ici
  have join:(rankMeas x x').real (Ici a ×ˢ univ ∪ univ ×ˢ Ici b)ᶜ = 0 := by
    have e := measureReal_union_add_inter (μ := rankMeas x x') (s := Ici a ×ˢ univ) m₂
    rw [prod_inter_prod, inter_univ, univ_inter, meet, mesEqStep2, mesEqStep3,
      ← add358 h.inf_eq_bot, h.sup_eq_top, add_zero] at e
    rw [measureReal_compl (m₁.union m₂), e, mesId5, totalRank, sub_self]
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 ((measureReal_eq_zero_iff).1 meet),
    measure_eq_zero_iff_ae_notMem.1 ((measureReal_eq_zero_iff).1 join)] with p h₁ h₂
  exact ⟨h₁, (not_not.1 h₂).imp And.left And.right⟩
/-- 反证得IsOpp x x' -/
theorem mat166 {D:Set ℝ} (hD:Dense D) (h: ∀ a ∈ D, IsCompl (x.step a) (x'.step (-a))):IsOpp x x' := by
  obtain ⟨E, sub, count, hE⟩ := hD.exists_countable_dense_subset
  refine mesIff.2 ?_
  filter_upwards [(ae_ball_iff count).2 fun a ha => mesAux17 (h a (sub ha))] with p hp
  rcases lt_trichotomy (-p.2) p.1 with hlt | heq | hlt
  · obtain ⟨a, ha, h₁, h₂⟩ := hE.exists_between hlt
    exact absurd ⟨h₂.le, by linarith⟩ (hp a ha).1
  · linarith
  · obtain ⟨a, ha, h₁, h₂⟩ := hE.exists_between hlt
    rcases (hp a ha).2 with h₃ | h₃ <;> linarith
/-- 由单调性传递IsOpp条件 -/
theorem msMono (h:IsOpp x x') (φ:ℝ → ℝ) (hφ:PrimesPmin φ) (hφ':PrimesPmin fun a => -φ (-a)) :
    IsOpp (comp φ hφ x) (comp _ hφ' x') := by
  have measGt:Measurable fun p:ℝ × ℝ => (φ p.1, -φ (-p.2)) :=
    (hφ.mono.measurable.comp measurable_fst).prodMk (hφ'.mono.measurable.comp measurable_snd)
  rw [mesIff, mes10, ae_map_iff measGt.aemeasurable (measurableSet_eq_fun (by fun_prop) measurable_const)]
  filter_upwards [mesIff.1 h] with p hp
  rw [neg_eq_of_add_eq_zero_left hp, add_neg_cancel]
/-- 子模系中x.rankMes为零 -/
theorem valEqZero141 (x:L2F L): ∀ᵐ a, x.rankMes {a} = 0 := by
  have count:{a | 0 < x.rankMes {a}}.Countable :=
    Measure.countable_meas_pos_of_disjoint_iUnion (fun a => measurableSet_singleton a)
      fun _ _ h => disjoint_singleton.2 h
  filter_upwards [count.ae_notMem volume] with a ha using nonpos_iff_eq_zero.1 (not_lt.1 ha)
end APF.L2F.InfEqLeftStep
end
end

/- P.M66584 -/
section
open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.L2F.InfEqLeftStep
open RMA
variable {L:Type*} [CRL L]
variable {x x':L2F L}
/-- 用和刻画stepCan x x' z -/
theorem sEqStep (h:IsOpp x x') (z:L2F L):stepCan x x' z ↔ cPair z x+cPair z x' = 0 := by
  have split: ∀ a, (cPair (ofLatEl (z.step a)) x-if a ≤ 0 then x.mom1 else 0) +
      (cPair (ofLatEl (z.step a)) x'-if a ≤ 0 then x'.mom1 else 0) =
      cPair (ofLatEl (z.step a)) x+cPair (ofLatEl (z.step a)) x' := fun a => by
    rw [negMapEq h]
    split_ifs <;> ring
  have int:Integrable fun a => cPair (ofLatEl (z.step a)) x+cPair (ofLatEl (z.step a)) x' :=
    ((intgGtStep2 z x).add (intgGtStep2 z x')).congr (.of_forall split)
  have matBd44:cPair z x+cPair z x' = ∫ a, (cPair (ofLatEl (z.step a)) x+cPair (ofLatEl (z.step a)) x') := by
    rw [integrableEqStep z x, integrableEqStep z x', ← integral_add (intgGtStep2 z x) (intgGtStep2 z x')]
    simp only [split]
  rw [matBd44]
  refine ⟨fun k => integral_eq_zero_of_ae (.of_forall k), fun e a => ?_⟩
  have ae := fEqVolume int (integrable_zero ..) (.of_forall fun a => matNonpos2 h _) (by simp [e])
  exact leMonoEq ae ((tendstoGtStep7 z x a).add (tendstoGtStep7 z x' a))
    tendsto_const_nhds
/-- 环化简证线性组合证和可积 -/
private theorem intgEqStep3 (x x':L2F L) (S:L) :
    Integrable (fun a => val (S ⊓ x.step a)+val (S ⊓ x'.step (-a))-val S) ∧
    cPair (ofLatEl S) x+cPair (ofLatEl S) x' = ∫ a, (val (S ⊓ x.step a)+val (S ⊓ x'.step (-a))-val S) := by
  have int := intgGtStep S x
  have isIntIff := (intgGtStep S x').comp_neg
  have ae:(fun a => (val (S ⊓ x.step a)-if a ≤ 0 then val S else 0) +
      (val (S ⊓ x'.step (-a))-if -a ≤ 0 then val S else 0)) =ᵐ[volume]
      fun a => val (S ⊓ x.step a)+val (S ⊓ x'.step (-a))-val S := by
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0:ℝ))] with a ha
    rcases lt_or_gt_of_ne (show a ≠ 0 from ha) with h | h
    · rw [ite_eq_left h.le, ite_eq_right (by linarith)]
      ring
    · rw [ite_eq_right h.not_ge, ite_eq_left (by linarith)]
      ring
  refine ⟨(int.add isIntIff).congr ae, ?_⟩
  rw [← integral_congr_ae ae, integral_add int isIntIff, stepE3, stepE3,
    integral_neg_eq_self fun a => val (S ⊓ x'.step a)-if a ≤ 0 then val S else 0]
/-- 将val化为和 -/
private theorem step80 (h:IsOpp x x') (S:L) {a:ℝ} (ha:x.rankMes {a} = 0) :
    val (S ⊓ x.step a ⊔ S ⊓ x'.step (-a)) = val (S ⊓ x.step a)+val (S ⊓ x'.step (-a)) := by
  rw [← RLat.val_sup_add_val_inf, ← inf_inf_distrib_left, (isComplStep2 h ha).inf_eq_bot, inf_bot_eq, CRL.val_bot, add_zero]
/-- 用量化式刻画PairingsAt -/
theorem stepIff4 (h:IsOpp x x') (S:L) :
    PairingsAt x x' S ↔ ∀ a, val S ≤ val (S ⊓ x.step a)+val (S ⊓ x'.step (-a)) := by
  obtain ⟨int, eq⟩ := intgEqStep3 x x' S
  refine ⟨fun k a => ?_, fun k => (matNonpos2 h _).antisymm (eq ▸ integral_nonneg fun a => sub_nonneg.2 (k a))⟩
  have le: ∀ᵐ b, val (S ⊓ x.step b)+val (S ⊓ x'.step (-b))-val S ≤ (0:ℝ → ℝ) b := by
    filter_upwards [valEqZero141 x] with b hb
    rw [← step80 h S hb]
    exact sub_nonpos.2 (strictMonotoneLe (sup_le inf_le_left inf_le_left))
  have ae := fEqVolume int (integrable_zero ..) le (by rw [← eq, k]; simp)
  refine uLeV2 ?_ tendsto_const_nhds ((tendstoGtStep5 S x a).add_const _)
  filter_upwards [ae] with b hb hba
  have := strictMonotoneLe (inf_le_inf_left S (x'.anti (neg_le_neg hba.le)))
  rw [Pi.zero_apply] at hb
  linarith
/-- 用量化式刻画PairingsAt -/
theorem sEqStep2 (h:IsOpp x x') (S:L):PairingsAt x x' S ↔
    ∀ a, x.rankMes {a} = 0 → S = (S ⊓ x.step a) ⊔ (S ⊓ x'.step (-a)) := by
  refine ⟨fun k a ha => ?_, fun k => (matNonpos2 h _).antisymm ?_⟩
  · refine (RLat.aEqB3 (sup_le inf_le_left inf_le_left) ?_).symm
    rw [step80 h S ha]
    exact (stepIff4 h S).1 k a
  · rw [(intgEqStep3 x x' S).2]
    refine integral_nonneg_of_ae ?_
    filter_upwards [valEqZero141 x] with a ha
    rw [← step80 h S ha, ← k a ha, sub_self]
    rfl
/-- 线性组合传递PairingsAt条件 -/
theorem unfoldNonpos (h:IsOpp x x') {S T:L} (hS:PairingsAt x x' S) (hT:PairingsAt x x' T) :
    PairingsAt x x' (S ⊔ T) ∧ PairingsAt x x' (S ⊓ T) := by
  have h₁ := matBd20 x S T
  have h₂ := matBd20 x' S T
  have h₃ := matNonpos2 h (ofLatEl (S ⊔ T))
  have h₄ := matNonpos2 h (ofLatEl (S ⊓ T))
  simp only [PairingsAt] at *
  constructor <;> linarith
/-- 构造PairingsAt所需见证 -/
theorem supInc (h:IsOpp x x'):PairingsAt x x' ⊥ ∧ PairingsAt x x' ⊤ ∧
    SupClosed {S | PairingsAt x x' S} ∧ InfClosed {S | PairingsAt x x' S} ∧
    RLat.isAlgIsRing {S | PairingsAt x x' S} ⊆ {S | PairingsAt x x' S} := by
  refine ⟨by simp [PairingsAt, botEqZero], by simp [PairingsAt, top3, negMapEq h],
    fun _ hS _ hT => (unfoldNonpos h hS hT).1, fun _ hS _ hT => (unfoldNonpos h hS hT).2, fun S hS => ?_⟩
  refine (cl6 x x').closure_subset (a := ofLatEl S) (Metric.mem_closure_iff.2 fun ε hε => ?_)
  obtain ⟨T, hT, d⟩ := hS (ε^2) (by positivity)
  exact ⟨ofLatEl T, hT, by rwa [dist94, Real.sqrt_lt' hε]⟩
/-- 推出val S≤val (S⊓A)+val (S⊓B) -/
private theorem addBd647 (h:IsOpp x x') {S A B:L} (hS:PairingsAt x x' S) {t:ℝ} (hA:x.step t ≤ A)
    (hB: ∀ c < t, x'.step (-c) ≤ B):val S ≤ val (S ⊓ A)+val (S ⊓ B) := by
  refine le_trans ?_ (add_le_add_left (strictMonotoneLe (inf_le_inf_left S hA)) _)
  refine uLeV2 (.of_forall fun c hc => ?_) tendsto_const_nhds
    ((tendstoGtStep5 S x t).add_const _)
  exact ((stepIff4 h S).1 hS c).trans (add_le_add_right (strictMonotoneLe (inf_le_inf_left S (hB c hc))) _)
/-- 分类传递PairingsAt条件 -/
theorem shiftConst (h:IsOpp x x') (φ:ℝ → ℝ) (hφ:PrimesPmin φ) (hφ':PrimesPmin fun a => -φ (-a))
    {S:L} (hS:PairingsAt x x' S):PairingsAt (L2F.comp φ hφ x) (L2F.comp _ hφ' x') S := by
  refine (stepIff4 (msMono h φ hφ hφ') S).2 fun a => ?_
  have up: ∀ b, a ≤ φ b → x.step b ≤ (L2F.comp φ hφ x).step a := fun b hb =>
    le_iSup₂ (f := fun b (_:b ∈ {b | a ≤ φ b}) => x.step b) b hb
  have down: ∀ c, φ c ≤ a → x'.step (-c) ≤ (L2F.comp _ hφ' x').step (-a) := fun c hc =>
    le_iSup₂ (f := fun b (_:b ∈ {b | -a ≤ -φ (-b)}) => x'.step b) (-c) (by simpa using hc)
  by_cases all: ∀ b, a ≤ φ b
  · rw [top_le_iff.1 (x.top.ge.trans (iSup_le fun b => up b (all b))), inf_top_eq]
    exact le_add_of_nonneg_right (padicNonneg _)
  by_cases all': ∀ c, φ c ≤ a
  · have top: ⊤ ≤ (L2F.comp _ hφ' x').step (-a) :=
      x'.top.ge.trans (iSup_le fun b => by simpa using down (-b) (all' _))
    rw [top_le_iff.1 top, inf_top_eq]
    exact le_add_of_nonneg_left (padicNonneg _)
  push Not at all all'
  obtain ⟨c₀, hc₀⟩ := all
  obtain ⟨b₀, hb₀⟩ := all'
  have bdd:BddBelow {b | a ≤ φ b} := ⟨c₀, fun b hb => (hφ.mono.reflect_lt (hc₀.trans_le hb)).le⟩
  have below: ∀ c < sInf {b | a ≤ φ b}, φ c ≤ a := fun c hc =>
    (not_le.1 fun hac => hc.not_ge (csInf_le bdd hac)).le
  have above: ∀ b, sInf {b | a ≤ φ b} < b → a ≤ φ b := fun b hb => by
    obtain ⟨b', hb', lt⟩ := exists_lt_of_csInf_lt ⟨b₀, hb₀.le⟩ hb
    exact hb'.trans (hφ.mono lt.le)
  rcases le_total a (φ (sInf {b | a ≤ φ b})) with ht | ht
  · exact addBd647 h hS (up _ ht) fun c hc => down c (below c hc)
  · rw [add_comm]
    exact addBd647 ((boxMidEqL _ _).trans h) ((add_comm _ _).trans hS) (down _ ht)
      fun c hc => up _ (above _ (lt_neg.1 hc))
end APF.L2F.InfEqLeftStep
end
end

/- P.M20991 -/
section
open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.L2F.InfEqLeftStep
open RMA
variable {L:Type*} [CRL L]
section shift8
variable {L':Type*} [CRL L'] (f:L →o L') (hvAux: ∀ a, val (f a) = val a) (ht:f ⊤ = ⊤)
include hvAux in
/-- 推出val (S⊓T)≤val (f S⊓f T) -/
private theorem monoInfLeLe (S T:L):val (S ⊓ T) ≤ val (f S ⊓ f T) :=
  (hvAux _).ge.trans (strictMonotoneLe (f.mono.map_inf_le S T))
include hvAux in
/-- 改写估计差的上界 -/
private theorem stepBd4 (S:L) (y:L2F L) (b:ℝ):val (S ⊓ y.step b)-(if b ≤ 0 then val S else 0) ≤
    val (f S ⊓ f (y.step b))-if b ≤ 0 then val (f S) else 0 := by
  rw [hvAux S]
  exact sub_le_sub_right (monoInfLeLe f hvAux _ _) _
/-- 改写比较cPair的取值 -/
private theorem matBd113 (S:L) (y:L2F L):cPair (ofLatEl S) y ≤ cPair (ofLatEl (f S)) (mapRank f hvAux ht y) := by
  rw [stepE3, stepE3]
  exact integral_mono (intgGtStep _ _) (intgGtStep _ _) (stepBd4 f hvAux S y)
/-- 改写估计差的上界 -/
private theorem matBd204 (x y:L2F L) (a:ℝ):cPair (ofLatEl (x.step a)) y-(if a ≤ 0 then y.mom1 else 0) ≤
    cPair (ofLatEl (f (x.step a))) (mapRank f hvAux ht y)-if a ≤ 0 then (mapRank f hvAux ht y).mom1 else 0 := by
  rw [msSndEq]
  exact sub_le_sub_right (matBd113 f hvAux ht _ y) _
/-- 用integral_mono推出cPair -/
theorem mat18 (x y:L2F L) :
    cPair x y ≤ cPair (mapRank f hvAux ht x) (mapRank f hvAux ht y) ∧ radius (mapRank f hvAux ht x) = radius x := by
  refine ⟨?_, (sq_eq_sq₀ (valNN _) (valNN _)).1 (by rw [powEqInt, powEqInt, stepIdEq])⟩
  rw [integrableEqStep, integrableEqStep]
  exact integral_mono (intgGtStep2 _ _) (intgGtStep2 _ _) (matBd204 f hvAux ht x y)
/-- 由单调性，比较val第1个输入 -/
private theorem step66 {S:L} {y:L2F L} (h:cPair (ofLatEl (f S)) (mapRank f hvAux ht y) ≤ cPair (ofLatEl S) y) (b:ℝ) :
    val (S ⊓ y.step b) = val (f S ⊓ f (y.step b)) := by
  rw [stepE3, stepE3] at h
  have ae := fEqVolume (intgGtStep S y) (intgGtStep (f S) (mapRank f hvAux ht y))
    (.of_forall (stepBd4 f hvAux S y)) h
  refine leMonoEq (ae.mono fun c hc => ?_) (tendstoGtStep5 S y b)
    (tendstoGtStep5 (f S) (mapRank f hvAux ht y) b)
  simpa only [hvAux S, sub_left_inj] using hc
/-- 将rankMeas值化为rankMeas x y -/
theorem distEq {x y:L2F L} (h:cPair (mapRank f hvAux ht x) (mapRank f hvAux ht y) ≤ cPair x y) :
    rankMeas (mapRank f hvAux ht x) (mapRank f hvAux ht y) = rankMeas x y := by
  rw [integrableEqStep, integrableEqStep] at h
  have ae := fEqVolume (intgGtStep2 x y) (intgGtStep2 (mapRank f hvAux ht x) (mapRank f hvAux ht y))
    (.of_forall (matBd204 f hvAux ht x y)) h
  refine mesE _ _ fun a b => ?_
  rw [jointIci]
  refine step66 f hvAux ht (leMonoEq (ae.mono fun c hc => ?_) (tendstoGtStep7 x y a)
    (tendstoGtStep7 (mapRank f hvAux ht x) (mapRank f hvAux ht y) a)).ge b
  simpa only [msSndEq, sub_left_inj] using hc
variable (hi: ∀ a b, f (a ⊓ b) = f a ⊓ f b)
include hvAux hi in
/-- 改写得a≤b -/
private theorem aLeB34 {a b:L} (h:f a ≤ f b):a ≤ b :=
  RLat.aLeB (by rw [RLat.rel, ← hvAux, ← hvAux (a ⊓ b), hi, inf_eq_left.2 h, sub_self])
include hi in
/-- 逐点，将range化为条件集 -/
theorem rangeEqStep2:range (mapRank f hvAux ht) = {y | ∀ a, y.step a ∈ range f} := by
  refine Subset.antisymm (by rintro _ ⟨x, rfl⟩ a; exact ⟨_, rfl⟩) fun y hy => ?_
  choose s hs using hy
  have inj:Function.Injective f := fun a b e => (aLeB34 f hvAux hi e.le).antisymm (aLeB34 f hvAux hi e.ge)
  have anti:Antitone s := fun a b hab => aLeB34 f hvAux hi (by rw [hs, hs]; exact y.anti hab)
  have evalBd: ∀ A B:L, B ≤ A → val (f A)-val (f B) ≤ 1*(val A-val B) :=
    fun A B _ => by rw [hvAux, hvAux, one_mul]
  have hStep7: ∀ a, val (s a) = val (y.step a) := fun a => by rw [← hs, hvAux]
  have matEqRange:totalRank L = totalRank L' := by rw [totalRank, totalRank, ← hvAux, ht]
  refine ⟨⟨s, anti, fun a => inj ?_, inj ?_, inj ?_, ?_, ?_⟩, L2F.ext (funext hs)⟩
  · have:Nonempty (Iio a) := ⟨⟨a-1, by simp⟩⟩
    have dir:Directed (· ≥ ·) fun b:Iio a => s b := (anti.comp_monotone (Subtype.mono_coe _)).directed_ge
    rw [hs, y.left, iInf_subtype', iInf_subtype', CRL.directedSupEq f.mono evalBd dir]
    simp only [hs]
  · rw [CRL.monotoneDirectedEq f.mono evalBd anti.directed_le, ht]
    simpa only [hs] using y.top
  · rw [CRL.directedSupEq f.mono evalBd anti.directed_ge, bot2 f hvAux]
    simpa only [hs] using y.bot
  · simpa only [hStep7] using y.integrableOn_Ioi_mul_val
  · simpa only [hStep7, matEqRange] using y.integrableOn_Iio_mul_sub_val
end shift8
section iInfSubtype
variable {L':Type*} [CRL L'] (f:L →o L') (C:ℝ)
  (hvAux: ∀ a b, b ≤ a → val (f a)-val (f b) ≤ C*(val a-val b)) (ht:f ⊤ = ⊤) (hb:f ⊥ = ⊥)
/-- 用积控制integratedRank -/
private theorem mulBd221 (x y:L2F L) {r:ℝ} (hr:0 ≤ r) :
    integratedRank (stepStepGt f C hvAux ht hb x) (stepStepGt f C hvAux ht hb y) r ≤ C*integratedRank x y r := by
  rw [integratedRank, integratedRank, ← integral_const_mul]
  refine integral_mono (intgGtRel _ _ r hr) ((intgGtRel x y r hr).const_mul C) fun a => ?_
  exact (sub_le_sub_left (strictMonotoneLe (f.mono.map_inf_le _ _)) _).trans (hvAux _ _ inf_le_left)
/-- 以平方根项估计距离 -/
theorem distBd67 (x y:L2F L):dist (stepStepGt f C hvAux ht hb x) (stepStepGt f C hvAux ht hb y) ≤ √C*dist x y := by
  have pos:0 ≤ 2 * ∫ r in Ioi (0:ℝ), (integratedRank x y r+integratedRank y x r) :=
    mul_nonneg zero_le_two (integral_nonneg fun r => add_nonneg
      (integral_nonneg fun _ => RLat.relNonneg _ _) (integral_nonneg fun _ => RLat.relNonneg _ _))
  rw [distEqIoi, distEqIoi, ← Real.sqrt_mul' _ pos, mul_left_comm, ← integral_const_mul C]
  refine Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ?_ zero_le_two)
  refine setIntegral_mono_on ((intOnIoi _ _).add (intOnIoi _ _))
    (((intOnIoi x y).add (intOnIoi y x)).const_mul C) measurableSet_Ioi fun r hr => ?_
  rw [mul_add]
  exact add_le_add (mulBd221 f C hvAux ht hb x y (le_of_lt hr)) (mulBd221 f C hvAux ht hb y x (le_of_lt hr))
end iInfSubtype
end APF.L2F.InfEqLeftStep
end
end

/- P.M39259 -/
section
open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.L2F.InfEqLeftStep
open RMA
variable {L:Type*} [CRL L]
section Icc
variable {b a:L} [hba:Fact (b ≤ a)]
/-- 线性组合，将val化为差 -/
theorem subE149 (T:Icc b a) (U:L):val (T ⊓ isLocalFld b a U) = val (T.1 ⊓ U)-val (b ⊓ U) := by
  have h₁:T.1 ⊓ (U ⊓ a ⊔ b) = b ⊔ T.1 ⊓ U := by
    rw [inf_comm, sup_comm, sup_inf_assoc_of_le _ T.2.1, inf_assoc, inf_eq_right.2 T.2.2, inf_comm]
  have h₂ := RLat.val_sup_add_val_inf b (T.1 ⊓ U)
  rw [← inf_assoc, inf_eq_left.2 T.2.1] at h₂
  change val (T.1 ⊓ (U ⊓ a ⊔ b))-val b = _
  rw [h₁]
  linarith
/-- 线性组合，将cPair化为差 -/
theorem mat684 (T:Icc b a) (x:L2F L):cPair (ofLatEl T) (rkBd b a x) = cPair (ofLatEl T.1) x-cPair (ofLatEl b) x := by
  simp only [stepE3]
  rw [← integral_sub (intgGtStep _ x) (intgGtStep _ x)]
  refine integral_congr_ae (.of_forall fun c => ?_)
  have h := subE149 T (x.step c)
  have h' := CRL.subE19 T
  dsimp only
  rw [show (rkBd b a x).step c = isLocalFld b a (x.step c) from rfl]
  split_ifs <;> linarith
/-- 按定义，把mom1化为差 -/
theorem rkEqMat (x:L2F L):(rkBd b a x).mom1 = cPair (ofLatEl a) x-cPair (ofLatEl b) x := by
  rw [← top3, mat684]
  rfl
variable {x x':L2F L}
end Icc
end APF.L2F.InfEqLeftStep
end
end

/- P.M23522 -/
section
section
namespace AbcStatement
/-- 定义AbcInequality -/
def AbcInequality:Prop := ∀ n:ℕ, NaturalInequalityAt (1/(n+1)) (tower 3 (12*n+90):ℕ)
/-- 用积控制差 -/
def LogarithmicRadicalBound:Prop := ∀ a b c:ℕ, 0 < a → 0 < b → a.Coprime b → a+b = c → 4 ≤ c →
  78 < Real.logb 2 (Real.logb 2 (Real.logb 2 c)) →
  Real.log c-Real.log (naturalRadical (a*b*c)) ≤ 12*Real.log c/(Real.logb 2 (Real.logb 2 (Real.logb 2 c))-78)
end AbcStatement
end
end
