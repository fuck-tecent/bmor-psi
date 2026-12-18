import Conjectures.Goldbach.AlreadRationalRadical.ModularSubspaceLimits
import Conjectures.Goldbach.AlreadRationalRadical.RecursiveTensorFamilies

/-! 在带标记矩阵之间建立等价关系，检验分组和行列式构造保持该关系。
Project 11, Apache 2.0. Adapted for 4.36. Alpöge, anonymous collaborator and Claude. Readable edition by Andrew V. Sutherland. -/

/- P.M02152 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo.LevelLift
open RMA CAT0
variable {p:ℕ} [Fact p.Prime] {W:ResGG p} {j:ℕ} {η l:ℝ}
/-- 由同余性证a:ZMod p与b不等 -/
theorem castNeNatAdd (h:WinOK p η l) {a b:ℕ} (ha:a < 7) (hb:b < 7) (hab:a ≠ b):(a:ZMod p) ≠ b := fun e => by
  have := congrArg ZMod.val e
  rw [ZMod.val_cast_of_lt (ha.trans_le h.seven_le), ZMod.val_cast_of_lt (hb.trans_le h.seven_le)] at this
  exact hab this
/-- 整数运算得(oneMod5 p).card=3 -/
theorem card4 (h:WinOK p η l):(oneMod5 p).card = 3 := by
  have h₁:(0:ZMod p) ≠ 2 := by exact_mod_cast castNeNatAdd h (a := 0) (b := 2) (by omega) (by omega) (by omega)
  have h₂:(0:ZMod p) ≠ 3 := by exact_mod_cast castNeNatAdd h (a := 0) (b := 3) (by omega) (by omega) (by omega)
  have h₃:(2:ZMod p) ≠ 3 := by exact_mod_cast castNeNatAdd h (a := 2) (b := 3) (by omega) (by omega) (by omega)
  rw [oneMod5, Finset.card_map, Finset.card_eq_three]
  exact ⟨0, 2, 3, h₁, h₂, h₃, rfl⟩
/-- 整数运算证ZMod不属于oneMod5 p -/
theorem zNotMem (h:WinOK p η l):((6:ZMod p):OnePoint (ZMod p)) ∉ oneMod5 p := by
  have h₁:(6:ZMod p) ≠ 0 := by exact_mod_cast castNeNatAdd h (a := 6) (b := 0) (by omega) (by omega) (by omega)
  have h₂:(6:ZMod p) ≠ 2 := by exact_mod_cast castNeNatAdd h (a := 6) (b := 2) (by omega) (by omega) (by omega)
  have h₃:(6:ZMod p) ≠ 3 := by exact_mod_cast castNeNatAdd h (a := 6) (b := 3) (by omega) (by omega) (by omega)
  simp [oneMod5, h₁, h₂, h₃]
/-- 整数运算证4:ZMod p非零 -/
theorem zNeZero6 (h:WinOK p η l):(4:ZMod p) ≠ 0 := by
  exact_mod_cast castNeNatAdd h (a := 4) (b := 0) (by omega) (by omega) (by omega)
/-- 化简证ZMod线性无关 -/
theorem liZMod2 {a b:ℕ} (h:a ≠ b) :
    LinearIndependent (ZMod p) ![(Finsupp.single a 1:FpSpace p), Finsupp.single b 1] := by
  rw [LinearIndependent.pair_iff]
  intro s t e
  exact ⟨by simpa [h, h.symm] using DFunLike.congr_fun e a, by simpa [h, h.symm] using DFunLike.congr_fun e b⟩
/-- 用积定义eval8 -/
def eval8 (p:ℕ) (l:ℝ):ℝ≥0 := ((oneMod5 p).card:ℝ≥0)*l.toNNReal
omit [Fact p.Prime] in
/-- 将eval4值化为l*(2-η/2) -/
theorem mul359 (h:WinOK p η l):(eval4 η l:ℝ) = l*(2-η/2) :=
  Real.coe_toNNReal _ (mul_nonneg (by linarith [h.two_le_l]) (by linarith [h.eta_lt]))
omit [Fact p.Prime] in
/-- 将hiEndNNReal值化为l*(1+η/2) -/
theorem add86 (h:WinOK p η l):(hiEndNNReal η l:ℝ) = l*(1+η/2) :=
  Real.coe_toNNReal _ (mul_nonneg (by linarith [h.two_le_l]) (by linarith [h.eta_pos]))
/-- 线性组合，将eval8化为和 -/
theorem vojtaEqAr (h:WinOK p η l):eval8 p l = hiEndNNReal η l+eval4 η l := by
  refine NNReal.eq ?_
  rw [eval8, card4 h, NNReal.coe_add, mul359 h, add86 h, NNReal.coe_mul,
    Real.coe_toNNReal _ (by linarith [h.two_le_l])]
  push_cast
  ring
/-- 要求PrIndicator含hp及hm -/
structure PrIndicator (p:ℕ) [Fact p.Prime] (η l:ℝ) (pr36 pr37:ℝ → ℝ≥0):Prop where
  hp:IsBddWt p pr36
  hm:IsBddWt p pr37
  val: ∀ μ ∈ Set.Ico (1:ℝ) p, pr37 μ ≤ eval4 η l ∧ pr36 μ-eval4 η l = windowTent η l μ
  evalEqMap: ∀ (M:FMS.{0} (PFC p)) (B:WtModel p M) (d d':FpSpace p), LinearIndependent (ZMod p) ![d, d'] →
    ∀ S:Set ℝ, MeasurableSet S →
      fibZMod p (oneMod5 p) (fun v => B.F (S.indicator fun _ => l.toNNReal) (oneMod9 p d d' v)) (6:ZMod p) =
        (APF.RMA.box (B.F (S.indicator pr36) (oneMod9 p d d' (6:ZMod p))) (B.F (S.indicator pr37) (oneMod9 p d d' (2:ZMod p))))
/-- 选取pr36满足PrIndicator -/
theorem exIndicator (h:WinOK p η l): ∃ pr36 pr37, PrIndicator p η l pr36 pr37 :=
  let ⟨pr36, pr37, hp, hm, val, evalEqMap⟩ := icoEqIndicator h
  ⟨pr36, pr37, hp, hm, fun μ hμ => ⟨(val μ hμ).1, (val μ hμ).2.1⟩, evalEqMap⟩
/-- 验证积满足S.indicator -/
theorem indicator5 (S:Set ℝ) (γ:ℝ → ℝ≥0) :
    S.indicator γ*winInd η l = (S ∩ window η l).indicator γ ∧
      S.indicator γ*(1-winInd η l) = (S \ window η l).indicator γ := by
  constructor <;> funext μ <;> by_cases h₁:μ ∈ S <;> by_cases h₂:μ ∈ window η l <;> simp [winInd, h₁, h₂]
variable {pr36 pr37:ℝ → ℝ≥0} {S:Set ℝ}
/-- 验证差满足liftWt -/
theorem PrIndicator.aId (hb:PrIndicator p η l pr36 pr37) (h:WinOK p η l) (hA:window η l ⊆ S) {i:ℕ} (hi:i < j+1) {μ:ℝ}
    (hμ:μ ∈ Set.Ico (1:ℝ) p) :
    liftWt η l j (eval8 p l) (S.indicator pr36) i μ-eval4 η l = liftWt η l j (hiEndNNReal η l) (windowTent η l) i μ ∧
      liftWt η l j (eval8 p l) (S.indicator pr37) i μ-eval4 η l = liftWt η l j (hiEndNNReal η l) 0 i μ := by
  obtain ⟨v₁, v₂⟩ := hb.val μ hμ
  have v₃ := tsub_eq_zero_of_le v₁
  rw [vojtaEqAr h]
  by_cases hw:μ ∈ window η l
  · rcases (Nat.lt_succ_iff.1 hi).eq_or_lt with rfl | lt
    · simp [liftWt, winInd, ite_apply, hw, hA hw, v₂, v₃]
    · simp [liftWt, winInd, ite_apply, hw, lt, lt.ne]
  · have z:windowTent η l μ = 0 := by simpa [hw] using (h.memLowLe μ).2
    rw [z] at v₂
    by_cases hS:μ ∈ S <;> by_cases  i₀:i = 0 <;> simp [liftWt, winInd, ite_apply, hw, hS, i₀, z, v₂, v₃]
/-- 把积化为和 -/
theorem PrIndicator.indicatorEqAdd (hb:PrIndicator p η l pr36 pr37) (h:WinOK p η l) (hA:window η l ⊆ S) {μ:ℝ}
    (hμ:μ ∈ Set.Ico (1:ℝ) p) :
    (S.indicator pr36 μ*windowTent η l μ:ℝ) = windowTent η l μ*windowTent η l μ+eval4 η l*windowTent η l μ := by
  rcases (zero_le (a := windowTent η l μ)).eq_or_lt with z | pos
  · simp [← z]
  · have v := (hb.val μ hμ).2
    have le:eval4 η l ≤ pr36 μ := (tsub_pos_iff_lt.1 (v ▸ pos)).le
    rw [Set.indicator_of_mem (hA ((h.memLowLe μ).2.1 pos)), ← add_mul, ← NNReal.coe_add, ← tsub_add_cancel_of_le le, v]
variable [W.IsDense] (D:DigMod W)
/-- 把fibZMod化为APF.RMA.box -/
theorem PrIndicator.indicatorE (hb:PrIndicator p η l pr36 pr37) (hS:MeasurableSet S) {e e':MSS → ZMod p} (he:LocU (pairV e e')) :
    fibZMod p (oneMod5 p) (fun v => D.wtFilt (S.indicator fun _ => l.toNNReal) (oneMod e e' v)) (6:ZMod p) =
      (APF.RMA.box (D.wtFilt (S.indicator pr36) (fun ω => 1*e ω+6*e' ω)) (D.wtFilt (S.indicator pr37) fun ω => 1*e ω+2*e' ω)) := by
  obtain ⟨Z, -, i⟩ := isRatLeSqrt Unit (finCasesGt2 he).1
  obtain ⟨B, hB, -⟩ := (finCasesGt2 he).rangeE i.symm
  obtain ⟨B', -, link, -⟩ := D.srNe (finCasesGt2 he) hB
  have line: ∀ γ, IsBddWt p γ → ∀ v,
      B'.F γ (oneMod9 p (Finsupp.single 0 1) (Finsupp.single 1 1) v) = D.wtFilt γ (oneMod e e' v) := fun γ hγ v => by
    cases v with
    | infty =>
      refine (link γ (Finsupp.single 1 1) hγ (by simp) (Finsupp.support_single_subset.trans (by simp))).trans ?_
      simp [oneMod]
    | coe s =>
      refine (link γ (Finsupp.single 0 1+s • Finsupp.single 1 1) hγ (fun e => by simpa using DFunLike.congr_fun e 0)
        (Finsupp.support_add.trans (Finset.union_subset (Finsupp.support_single_subset.trans (by simp))
          (Finsupp.support_smul.trans (Finsupp.support_single_subset.trans (by simp)))))).trans ?_
      simp [oneMod]
  have := hb.evalEqMap _ B' _ _ (liZMod2 zero_ne_one) S hS
  simp only [line _ ((IsBddWt.const _).indicatorA hS), line _ (hb.hp.indicatorA hS), line _ (hb.hm.indicatorA hS)] at this
  simpa [oneMod] using this
/-- 逐点证整理box中的数乘项 -/
theorem PrIndicator.indicator2 (hb:PrIndicator p η l pr36 pr37) (h:WinOK p η l) (hS:MeasurableSet S) (c:ℝ≥0)
    {X Y:MSS → ZMod (p^(j+1))} (hE:LocU (pairV X Y)) :
    (APF.RMA.box (c • oneMod13 D η l j X Y) (indicatorMod D η l j (S.indicator fun _ => l.toNNReal) (oneMod5 p) X Y (6:ZMod p))) =
      (APF.RMA.box (liftFil D η l j c (S.indicator pr36) (natNeEval2 1 6 X Y)) (liftFil D η l j c (S.indicator pr37) (natNeEval2 1 2 X Y))) := by
  have hw:MeasurableSet (window η l) := measurableSet_Ioo
  have powMemMem := zIffBij one_ne_zero 6 hE
  have e:natNeEval2 (-4) 1 Y (natNeEval2 1 6 X Y) = natNeEval2 1 2 X Y := funext fun ω => by
    simp only [natNeEval2, Equiv.apply_symm_apply]
    congr 1
    module
  have hNegNeZero := zIffBij (neg_ne_zero.2 (zNeZero6 h)) 1 (smHA powMemMem)
  rw [e] at hNegNeZero
  have hComapEqHB := smHA hNegNeZero
  obtain ⟨u, u', -⟩ := indepIff.1 hComapEqHB
  let ω:ℕ → ℝ → ℝ≥0 := fun i => if i < j then winInd η l else 0
  have hω: ∀ i, IsBddWt p (ω i) := fun i => by
    dsimp only [ω]
    split_ifs
    exacts [indicatorBase2 η l, IsBddWt.const 0]
  have one: ∀ {m:ℕ} {a:ℝ → ℝ≥0}, IsBddWt p a → ∀ i, IsBddWt p (if i = m then a else 0) := fun ha i => by
    split_ifs
    exacts [ha, IsBddWt.const 0]
  have coneMemNe: ∀ a:ℝ → ℝ≥0, liftWt η l j c a = c • ω +
      ((fun i => if i = 0 then a*(1-winInd η l) else 0)+fun i => if i = j then a*winInd η l else 0) := fun a => by
    funext i
    rw [liftWt, add_assoc]
    simp [ω]
  have V:oneMod13 D η l j X Y = (APF.RMA.box (digitFil D (j+1) ω (natNeEval2 1 6 X Y)) (digitFil D (j+1) ω (natNeEval2 1 2 X Y))) := by
    rw [oneMod13, windowFil, spanRangeE5 j.le_succ (fun _ => indicatorBase2 η l) (indepIff.1 hE).1,
      spanRangeE5 j.le_succ (fun _ => indicatorBase2 η l) (indepIff.1 hE).2.1,
      ← spanRangeEq2 D hω hω (fun _ _ _ => le_rfl) hE one_ne_zero 6, boxMidEqL, boxMidEqL (digitFil D _ ω (natNeEval2 1 6 X Y)),
      ← e, spanRangeEq2 D hω hω (fun _ _ _ => le_rfl) (smHA powMemMem) (neg_ne_zero.2 (zNeZero6 h)) 1]
  have p₁ := hb.hp.indicatorA (hS.diff hw)
  have p₂ := hb.hm.indicatorA (hS.diff hw)
  have p₃ := hb.hp.indicatorA (hS.inter hw)
  have p₄ := hb.hm.indicatorA (hS.inter hw)
  have hc: ∀ i, IsBddWt p ((c • ω) i) := fun i => (hω i).smul c
  have add: ∀ {γ δ:ℕ → ℝ → ℝ≥0}, (∀ i, IsBddWt p (γ i)) → (∀ i, IsBddWt p (δ i)) → ∀ i, IsBddWt p ((γ+δ) i) :=
    fun hγ hδ i => (hγ i).add (hδ i)
  rw [liftFil, liftFil, coneMemNe, coneMemNe]
  simp only [indicator5]
  rw [(addEqMat D hc hc (add (one p₁) (one p₃)) (add (one p₂) (one p₄)) hComapEqHB).1,
    (addEqMat D (one p₁) (one p₂) (one p₃) (one p₄) hComapEqHB).1,
    (spanRange hω hω c u).2.1, (spanRange hω hω c u').2.1, ← boxE, ← V,
    indicatorE2 D j.succ_pos _ u, indicatorE2 D j.succ_pos _ u', indicatorE2 D j.lt_succ_self _ u,
    indicatorE2 D j.lt_succ_self _ u', indicatorMod, (indicator5 _ _).1, (indicator5 _ _).2,
    hb.indicatorE D (hS.diff hw) (zMod17 hE j.succ_pos), hb.indicatorE D (hS.inter hw) (zMod17 hE j.lt_succ_self),
    zModE14 _ _ _ _ j.succ_pos, zModE14 _ _ _ _ j.succ_pos, zModE14 _ _ _ _ j.lt_succ_self, zModE14 _ _ _ _ j.lt_succ_self]
  rfl
end APF.ResGeo.LevelLift
end
end

/- P.M40156 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo.IsDnsEqv2
open RMA CAT0
section Seq
variable {Γ:Type} [Fintype Γ]
/-- 验证素幂滤过的LocU -/
def SmIndep (E:ℕ → MSS → Γ):Prop :=
  ∀ (σ:Type) [Fintype σ] [DecidableEq σ] (i:σ ↪ ℕ), LocU fun ω α => E (i α) ω
variable {E:ℕ → MSS → Γ} (hE:SmIndep E)
include hE
/-- 分类得LocU (pairV (E a) (E b)) -/
theorem SmIndep.evalEqZero {a b:ℕ} (h:a ≠ b):LocU (pairV (E a) (E b)) :=
  smIndep (hE (Fin 2) ⟨![a, b], by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [h, h.symm]⟩) (finTwoArrowEquiv Γ)
/-- 选取g满足SmRight -/
theorem SmIndep.addGt11: ∃ g, SmRight (E 0) (fun i => E (i+1)) g := by
  choose g hg using fun i:ℕ =>
    algNumsEqConj (hE.evalEqZero (a := 0) (b := 1) (by simp)) (hE.evalEqZero (a := 0) (b := i+1) (by simp))
  refine ⟨g, fun i => congrArg (Prod.fst ∘ ·) (hg i), fun i => congrArg (Prod.snd ∘ ·) (hg i), fun i => ?_⟩
  refine (indepGt2 (E := fun α:Fin (i+2) => E α) (hE _ Fin.valEmbedding) (Fin.last _)).mono (fun _ _ e => e)
    fun _ _ e => Prod.ext ?_ (funext fun l => ?_)
  · exact congrFun e ⟨0, (Fin.last_pos).ne⟩
  · exact congrFun e ⟨⟨l+1, by omega⟩, by simp [Fin.ext_iff]; omega⟩
end Seq
section ModelValuationSubringCondition
variable {K:Type} [Field K] {W:GsGeo K} {Γ:Type} [Fintype Γ] [AddCommGroup Γ]
omit [AddCommGroup Γ] in
/-- 由同余性证(grpOver的收敛性 -/
theorem SmIndep.tendstoGtTop56 {E:ℕ → MSS → Γ} (hE:SmIndep E) {z:(MSS → Γ) → (MSS → Γ) → W.M.F}
    (hz: ∀ (g:MixRen) L L', LocU (ResGeo.pairV L L') → g • z L L' = z (moveVar g L) (moveVar g L')) :
    Tendsto (grpOver fun i => z (E 0) (E (i+1))) atTop (𝓝 (stabProj (E 0) (z (E 0) (E 1)))) := by
  obtain ⟨g, hg⟩ := hE.addGt11
  have h01Aux := hE.evalEqZero (a := 0) (b := 1) (by simp)
  have fix:StabFix (ResGeo.pairV (E 0) (E (0+1))) (z (E 0) (E 1)) := fun g e => by
    rw [hz g _ _ h01Aux, show moveVar g (E 0) = E 0 from congrArg (Prod.fst ∘ ·) e,
      show moveVar g (E 1) = E 1 from congrArg (Prod.snd ∘ ·) e]
  have := (distLeTendsto hg fix).2
  simp only [hz _ _ _ h01Aux, hg.keep] at this
  exact this.congr fun N => unfoldEqEq fun i _ => congrArg _ (hg.move i)
/-- 由APF.RMA.box构造smEqv -/
def smEqv (c:ℝ≥0) (y:(MSS → Γ) → W.M.F) (L L':MSS → Γ):W.M.F := (APF.RMA.box (y L') (c • entF W fun ω => L ω+L' ω))
/-- 按定义，将数乘写作smEqv值 -/
theorem smEqvE {y:(MSS → Γ) → W.M.F} (hy:Eqv y) (c:ℝ≥0) (g:MixRen) (L L':MSS → Γ) (h:LocU (pairV L L')) :
    g • smEqv c y L L' = smEqv c y (moveVar g L) (moveVar g L') := by
  rw [smEqv, isoWithEq, smul_comm, hy g _ (submHASubm h), locE g (submHASubm (addGt2 h)).1]
  rfl
/-- 化简证(grpOver的收敛性 -/
theorem SmIndep.tendstoGtEqv {E:ℕ → MSS → Γ} (hE:SmIndep E) {y:(MSS → Γ) → W.M.F} (hy:Eqv y) (c:ℝ≥0) :
    Tendsto (grpOver fun i => smEqv c y (E 0) (E (i+1))) atTop (𝓝 (shiftProj W c y (E 0))) := by
  rw [add17 hy c (hE.evalEqZero (a := 0) (b := 1) (by simp))]
  exact hE.tendstoGtTop56 (smEqvE hy c)
end ModelValuationSubringCondition
variable {p:ℕ} [Fact p.Prime] {W:ResGG p} {n:ℕ}
/-- 化简证digitAt为零 -/
theorem zEqZero3:digitAt p 0 (0:ZMod (p^(n+1))) = 0 := by simp [digitAt]
/-- 化简证digitAt为一 -/
theorem zEqOne6:digitAt p 0 (1:ZMod (p^(n+1))) = 1 := by
  have:Fact (1 < p^(n+1)) := ⟨Nat.one_lt_pow n.succ_ne_zero (Fact.out:p.Prime).one_lt⟩
  simp [digitAt, ZMod.val_one]
/-- 由APF.RMA.box构造zMod137 -/
def zMod137 (D:DigMod W) (c:ℝ≥0) (β:ℕ → ℝ → ℝ≥0) (L L':MSS → ZMod (p^n)):W.M.F :=
  (APF.RMA.box (zMod59 D β (zMod71 p n ∘ L')) (zMod59 D (fun _ _ => c) fun ω => zMod71 p n (L ω)+zMod71 p n (L' ω)))
variable [W.IsDense] (D:DigMod W) (c:ℝ≥0) {β:ℕ → ℝ → ℝ≥0} (hβ: ∀ i, IsBddWt p (β i))
omit [W.IsDense] in
/-- 素幂滤过中传递LocU条件 -/
theorem zModGt {L L':MSS → ZMod (p^n)} (h:LocU (pairV L L')) :
    LocU (pairV (zMod71 p n ∘ L) (zMod71 p n ∘ L')) := smIndep h ((zMod71 p n).prodCongr (zMod71 p n))
omit [W.IsDense] in
/-- 把zMod59化为digitFil -/
theorem zMod105 (β:ℕ → ℝ → ℝ≥0) (L:MSS → ZMod (p^n)):zMod59 D β (zMod71 p n ∘ L) = digitFil D n β L := by
  rw [zMod59, ← Function.comp_assoc, Equiv.symm_comp_self, Function.id_comp]
omit [W.IsDense] in
/-- 把zMod137化为APF.RMA.box -/
theorem zEqSpan3 (β:ℕ → ℝ → ℝ≥0) (L L':MSS → ZMod (p^n)):zMod137 D c β L L' =
    (APF.RMA.box (boxSum (Finset.range n) (fun i => D.wtFilt (β i) (digitAt p i ∘ L'))) (boxSum (Finset.range n) fun i => D.wtFilt (fun _ => c) fun ω => digitAt p i (L ω)+digitAt p i (L' ω))) := by
  rw [zMod137, zMod105]
  exact congrArg _ (zEqSpan D fun _ => rfl)
include hβ
/-- 将数乘写作zMod137值 -/
theorem zMod96 (g:MixRen) (L L':MSS → ZMod (p^n)) (h:LocU (pairV L L')) :
    g • zMod137 D c β L L' = zMod137 D c β (moveVar g L) (moveVar g L') := by
  rw [zMod137, isoWithEq]
  exact congrArg₂ _ ((zMod66 D hβ).eqv g _ (submHASubm (zModGt h)))
    ((zMod66 D fun _ => IsBddWt.const c).eqv g _ (submHASubm (addGt2 (zModGt h))))
/-- 把stabProj化为digitFil -/
theorem zMod100 {ϱ:ℝ≥0} (h0:ϱ ≠ 0) (hLamBd3: ∀ i μ, β i μ ≤ ϱ) {L L':MSS → ZMod (p^n)} (h:LocU (pairV L L')) :
    stabProj L (zMod137 D c β L L') = digitFil D n ((fun _ _ => c) ⊓ β) L := by
  rw [← zMod105, ← zMod44 D hβ (fun _ => IsBddWt.const c) h0 hLamBd3 (zModGt h)]
  exact projMonoEq (fun _ _ e => (zMod71 p n).injective e) (fun _ _ e => congrArg (zMod71 p n) e) _
/-- 逐点传递IsAsymptotic条件 -/
theorem spanEqv (hp:3 ≤ p) {x:PPF W (n+1)} (hx:Eqv x)
    (opTgt: ∀ L, LocU L → IsAsymptotic (truncSum W (n+1) L) (x L) (digitFil D (n+1) β L)) {L L':MSS → ZMod (p^(n+1))}
    (h:LocU (pairV L L')):IsAsymptotic (spanUniv4 W (n+1) ![L, L']) (smEqv c x L L') (zMod137 D c β L L') := by
  have hE:LocU fun ω α => ![L, L'] α ω := by
    convert smIndep h (finTwoArrowEquiv _).symm using 1
    funext ω α
    fin_cases α <;> rfl
  have hS := submHASubm (addGt2 h)
  have e₀:degNeEval (!![0, 1; 1, 1] 0) ![L, L'] = L' := by funext ω; simp [degNeEval]
  have e₁:degNeEval (!![0, 1; 1, 1] 1) ![L, L'] = fun ω => L ω+L' ω := by funext ω; simp [degNeEval]
  have := chartA (D := D) hE !![0, 1; 1, 1] (by simp [Matrix.isUnit_iff_isUnit_det]) ![β, fun _ _ => c]
    (Fin.forall_fin_two.2 ⟨hβ, fun _ => IsBddWt.const c⟩) ![x L', c • entF W fun ω => L ω+L' ω]
    (Fin.forall_fin_two.2 ⟨e₀.symm ▸ hx.evalEqU (submHASubm h), e₁.symm ▸ (smMatCl _).1.smul c _ (smMat3 hS.1)⟩)
    (Fin.forall_fin_two.2 ⟨e₀.symm ▸ opTgt L' (submHASubm h), e₁.symm ▸ leTransEq2 (t := 0) ?_⟩) hp
  · rw [span6, span6] at this
    have d₀: ∀ i, smZMod14 i (!![0, 1; 1, 1] 0) ![L, L'] = digitAt p i ∘ L' := fun i => by
      funext ω
      simp [smZMod14, degNeEval, zEqZero3, zEqOne6]
    have d₁: ∀ i, smZMod14 i (!![0, 1; 1, 1] 1) ![L, L'] = fun ω => digitAt p i (L ω)+digitAt p i (L' ω) := fun i => by
      funext ω
      simp [smZMod14, degNeEval, zEqOne6]
    simp only [d₀, d₁] at this
    rw [zEqSpan3]
    exact this
  · have const:(fun _ _ => c:ℕ → ℝ → ℝ≥0) = c • fun _ => 1 := by
      funext i μ
      simp
    change (APF.RMA.box (c • entF W _) _) = (APF.RMA.box (digitFil D _ (fun _ _ => c) _) _)
    rw [const, (spanRange (γ := fun _ => 1) (fun _ => IsBddWt.const 1) hβ c hS).2.1, spanRange2 hS]
omit [W.IsDense] in
/-- 用comapBdL推出L2F.stepCan -/
theorem zMod122 {Ξ hyA2:W.M.F} (topA:L2F.IsOpp Ξ hyA2) {L L':MSS → ZMod (p^n)} (h:LocU (pairV L L'))
    (comapBdL: ∀ i < n, ∀ y, StabFix (pairV (digitAt p i ∘ L) (digitAt p i ∘ L')) y → L2F.stepCan Ξ hyA2 y) :
    L2F.stepCan Ξ hyA2 (zMod137 D c β L L') := by
  have cone := (coneSmul W.mass topA).cone
  have valE2: ∀ i < n, LocU (pairV (digitAt p i ∘ L) (digitAt p i ∘ L')) := fun i hi => indepIff.2
    ⟨(smSmHA h).comp (zZMod hi), (submHASubm h).comp (zZMod hi),
      (indep6 h).mono (fun _ _ e => congrArg (digitAt p i) e) fun _ _ e => congrArg (digitAt p i) e⟩
  rw [zEqSpan3]
  refine cone.box _ (cone.spanA fun i hi => ?_) _ (cone.spanA fun i hi => ?_) <;> rw [Finset.mem_range] at hi
  · exact comapBdL i hi _ (((D.eqv _ (hβ i)).evalEqU (submHASubm (valE2 i hi))).mono fun _ _ e => congrArg Prod.snd e)
  · exact comapBdL i hi _ (((D.eqv _ (IsBddWt.const c)).evalEqU (submHASubm (addGt2 (valE2 i hi)))).mono
      fun _ _ e => congrArg (fun z:ZMod p × ZMod p => z.1+z.2) e)
omit hβ in
include D in
/-- 比较asymptoticDist第1个输入 -/
theorem spanEqMat2 {σ:Type} [Fintype σ] [DecidableEq σ] {E:σ → MSS → ZMod (p^n)} (hE:LocU fun ω α => E α ω)
    (a:σ) {x y:W.M.F} (hx:StabFix (E a) x) (hy:StabFix (E a) y) :
    asymptoticDist (spanUniv4 W n E) x y = asymptoticDist (truncSum W n (E a)) x y := by
  obtain ⟨valE2, ind⟩ := iffIndep.1 hE
  have basic: ∀ α, IsPolar (truncSum W n (E α)) ∧ StabFix (E α) (truncSum W n (E α)) := fun α => by
    obtain ⟨Z, -, hZImpl⟩ := isRatLeSqrt Unit (valE2 α).1
    obtain ⟨B, hB, -⟩ := (valE2 α).rangeE hZImpl.symm
    exact (matRange (D := D) (valE2 α) hB).2.1
  obtain ⟨𝒦, flat, mem, top2⟩ := matCondMem ind basic
  rw [spanUniv4, ← Finset.insert_erase (Finset.mem_univ a), span4 flat (Finset.notMem_erase a _) fun α _ => mem α]
  refine iInfConeEq (indepGt2 hE a).symm (top2 _ ((smulBox flat).spanA fun α _ => mem α))
    ((smMatCl _).1.spanA fun α hα => (basic α).2.mono fun _ _ e => ?_) (basic a).2 hx hy
  exact congrFun e ⟨α, (Finset.mem_erase.1 hα).1⟩
/-- 用幂控制和 -/
theorem logLeRk3 (hp:3 ≤ p) {ϱ:ℝ≥0} (h0:ϱ ≠ 0) (hLamBd3: ∀ i μ, β i μ ≤ ϱ) {x:PPF W (n+1)} (hx:Eqv x)
    (opTgt: ∀ L, LocU L → IsAsymptotic (truncSum W (n+1) L) (x L) (digitFil D (n+1) β L))
    {E:ℕ → MSS → ZMod (p^(n+1))} (hE:SmIndep E) :
    radius (shiftProj W c x (E 0))^2 +
      asymptoticDist (truncSum W (n+1) (E 0)) (shiftProj W c x (E 0)) (digitFil D (n+1) ((fun _ _ => c) ⊓ β) (E 0))^2 ≤
        radius (digitFil D (n+1) ((fun _ _ => c) ⊓ β) (E 0))^2 := by
  have h01Aux := hE.evalEqZero (a := 0) (b := 1) (by simp)
  have lim := hE.tendstoGtTop56 (zMod96 D c hβ)
  rw [zMod100 D c hβ h0 hLamBd3 h01Aux] at lim
  refine powBd89 (hE.tendstoGtEqv hx c) lim fun N => ?_
  have hN:LocU fun ω (α:Fin (N+2)) => E α ω := hE _ Fin.valEmbedding
  obtain ⟨Z, -, hZImpl⟩ := isRatLeSqrt Unit hN.1
  obtain ⟨B, hB, -⟩ := hN.rangeE hZImpl.symm
  obtain ⟨hyA2, topA, -, -, -, comapBdL⟩ := exSpanMat2 (W := W) (E := fun α:Fin (N+2) => E α) hN hB
  refine ⟨_, hyA2, topA, fun i hi => ⟨?_, ?_⟩, (spanEqMat2 D hN 0 ((eqv6 hx c).evalEqU (smSmHA h01Aux))
    ((spanRange5 fun i => (IsBddWt.const c).min (hβ i).1).eqv.evalEqU (smSmHA h01Aux))).ge⟩
  · exact zMod122 D c hβ topA (hE.evalEqZero (by simp)) fun m hm y hy => comapBdL m hm y
      (hy.mono fun _ _ e => Prod.ext (congrFun e 0) (congrFun e ⟨i+1, by omega⟩))
  · have h := hE.evalEqZero (a := 0) (b := i+1) (by simp)
    let ι:Fin 2 ↪ Fin (N+2) := ⟨![0, ⟨i+1, by omega⟩], by
      intro a b
      fin_cases a <;> fin_cases b <;> simp [Fin.ext_iff]⟩
    have fix: ∀ z:(MSS → ZMod (p^(n+1))) → (MSS → ZMod (p^(n+1))) → W.M.F,
        (∀ (g:MixRen) L L', LocU (pairV L L') → g • z L L' = z (moveVar g L) (moveVar g L')) →
        StabFix (fun ω b => E (ι b) ω) (z (E 0) (E (i+1))) := fun z hz g e => by
      rw [hz g _ _ h, show moveVar g (E 0) = E 0 from congrArg (fun f ω => f ω 0) e,
        show moveVar g (E (i+1)) = E (i+1) from congrArg (fun f ω => f ω 1) e]
    refine (spanUnivIff (E := fun α:Fin (N+2) => E α) hN ι (fix _ (smEqvE hx c)) (fix _ (zMod96 D c hβ))).2 ?_
    convert spanEqv D c hβ hp hx opTgt h using 2
    funext b
    fin_cases b <;> rfl
end APF.ResGeo.IsDnsEqv2
end
end

/- P.M00860 -/
section
open Finset
noncomputable section
namespace APF.FlatR.mvMat
variable {A ι P:Type} [Fintype ι] [Fintype P]
open Classical in
/-- 由Option.rec构造supId -/
def supId (a:ι → mvMat A) (i:ι) (y: ∀ l, (a i).X l): ∀ o, (detCol a).X o :=
  Option.rec i fun p => Function.update (fun j (l:(a j).L) => (none:Option ((a j).X l))) i (fun l => some (y l))
    p.1 p.2
section emb
variable {a:ι → mvMat A} {i j:ι} (y: ∀ l, (a i).X l)
open Classical in
/-- 将supId值化为some (y l) -/
theorem sup4 (l):supId a i y (some ⟨i, l⟩) = some (y l) :=
  congrFun (Function.update_self (β := fun j => ∀ l:(a j).L, Option ((a j).X l)) i (fun l => some (y l))
    fun _ _ => none) l
open Classical in
/-- 将supId值化为none -/
theorem supEqNone (h:j ≠ i) (l):supId a i y (some ⟨j, l⟩) = none :=
  congrFun (Function.update_of_ne (β := fun j => ∀ l:(a j).L, Option ((a j).X l)) h (fun l => some (y l))
    fun _ _ => none) l
/-- 用z刻画z=supId a i y -/
theorem iffSup {z: ∀ o, (detCol a).X o}:z = supId a i y ↔
    z none = i ∧ (∀ j l, j ≠ i → z (some ⟨j, l⟩) = none) ∧ ∀ l, z (some ⟨i, l⟩) = some (y l) := by
  constructor
  · rintro rfl
    exact ⟨rfl, fun _ l h => supEqNone y h l, sup4 y⟩
  · rintro ⟨h₀, h₁, h₂⟩
    funext o
    rcases o with _ | ⟨j, l⟩
    · exact h₀
    · by_cases h:j = i
      · subst h
        exact (h₂ l).trans (sup4 y l).symm
      · exact (h₁ j l h).trans (supEqNone y h l).symm
/-- 逐点证supId a i为单射 -/
theorem injSup:Function.Injective (supId a i) := fun y y' h => funext fun l =>
  Option.some.inj ((sup4 y l).symm.trans ((congrFun h (some ⟨i, l⟩)).trans (sup4 y' l)))
/-- 由sum_sigma推得supE3 -/
theorem supE3:(detCol a).suppLeUniv (supId a i y) = (a i).suppLeUniv y := by
  classical
  have h₁: ∑ p:Σ j, (a j).L, (detCol a).wt (some p) (supId a i y (some p)) = ∑ l, (a i).wt l (y l) := by
    rw [Fintype.sum_sigma, Fintype.sum_eq_single i fun j h => sum_eq_zero fun l _ => by rw [supEqNone y h l]; rfl]
    exact sum_congr rfl fun l _ => by rw [sup4 y l]; rfl
  refine (add_zero _).trans ((Fintype.sum_option fun o => (detCol a).wt o (supId a i y o)).trans ?_)
  rw [h₁]
  exact add_comm _ _
end emb
/-- 将(detCol a).T ω z展开为求和 -/
theorem supE2 (a:ι → mvMat A) (ω:ι × A) (z) :
    (detCol a).T ω z = ∑ y, eval3 (z = supId a ω.1 y)*(a ω.1).T ω.2 y := by
  refine (eval5 _).trans ((congrArg _ ((eval5 _).trans
    (congrArg _ (sum_congr rfl fun _ _ => eval5 _)))).trans ?_)
  rw [mul_sum, mul_sum]
  refine sum_congr rfl fun y _ => ?_
  simp only [iffSup, evalE4, mul_assoc]
  rfl
/-- 化简证核对T与(a i).T ω y相等 -/
theorem sup10 (a:ι → mvMat A) (i:ι) (ω:A) (y):(detCol a).T (i, ω) (supId a i y) = (a i).T ω y := by
  simp only [supE2, injSup.eq_iff, eval7]
/-- 选取y使z=supId a ω.1 y -/
theorem strictEqVal {a:ι → mvMat A} {ω:ι × A} {z} (h:(detCol a).T ω z ≠ 0): ∃ y, z = supId a ω.1 y := by
  obtain ⟨y, -, hy⟩ := exists_ne_zero_of_sum_ne_zero (supE2 a ω z ▸ h)
  exact ⟨y, evalIffP.1 (left_ne_zero_of_mul hy)⟩
/-- 按定义得(detCol a).T ω z=0 -/
theorem valEqZero88 {a:ι → mvMat A} {ω:ι × A} {z: ∀ o, (detCol a).X o} (h:z none ≠ ω.1):(detCol a).T ω z = 0 :=
  not_not.1 fun h' => let ⟨_, hy⟩ := strictEqVal h'; h (hy ▸ rfl)
/-- 由sum_prod_type推得sum91 -/
theorem sum91 [Fintype A] (a:ι → mvMat A) (f:ι × A → ℚ) (z: ∀ o, (detCol a).X o) :
    ∑ α, f α*(detCol a).T α z = ∑ ω, f (z none, ω)*(detCol a).T (z none, ω) z := by
  rw [Fintype.sum_prod_type]
  refine Fintype.sum_eq_single (α := ι) (z none) fun i hi => sum_eq_zero fun ω _ => ?_
  rw [valEqZero88 hi.symm, mul_zero]
/-- 分情形证eval3属于sMon11 -/
theorem supIdMem (a:ι → mvMat A) (i:ι) :
    (fun z y => eval3 (z = supId a i y)) ∈ sMon11 (detCol a).X (a i).X (detCol a).d (a i).d := by
  refine evalSMon (detCol a).d (fun o z y => z o = supId a i y o) (fun o _ _ y y' h h' => ?_) fun _ _ => funext_iff
  have e:supId a i y o = supId a i y' o := by
    rcases o with _ | ⟨j, l⟩
    · rfl
    · by_cases hj:j = i
      · subst hj
        rw [sup4, sup4, h' l rfl]
      · rw [supEqNone y hj, supEqNone y' hj]
  simp only [e, h o rfl]
/-- 构造comapLoc的见证 -/
theorem comapLoc (a:ι → mvMat A) (i:ι):((detCol a).comapSm (Prod.mk i)).Loc (a i) :=
  ⟨_, supIdMem a i, fun ω z => supE2 a (i, ω) z, fun _ _ y _ h => (evalIffP.1 h).symm ▸ (supE3 y).le⟩
/-- 由eq_iff推得locSm2 -/
theorem locSm2 (a:ι → mvMat A) (i:ι):(a i).Loc ((detCol a).comapSm (Prod.mk i)) := by
  refine Loc.loc5 (fun _ => supId a i) (a i).T (fun ω z => supE2 a (i, ω) z) (sMonMem3 (supIdMem a i))
    (fun ω y => ?_) fun ω y y' _ h => ?_
  · simp only [injSup.eq_iff, evalE8]
  · obtain rfl:y' = y := injSup (evalIffP.1 h)
    exact (supE3 y').ge
/-- 化简得e.Loc (detCol a) -/
theorem Loc.loc28 {a:ι → mvMat A} {e:mvMat (ι × A)} (n: ∀ i, (∀ l, (a i).X l) → ∀ l, e.X l)
    (hT: ∀ ω x, e.T ω x = ∑ y, eval3 (x = n ω.1 y)*(a ω.1).T ω.2 y) (hw: ∀ i y, e.suppLeUniv (n i y) ≤ (a i).suppLeUniv y)
    {J:Type} [Finite J] (z:J → EuPl) (R:J → (∀ l, e.X l) → (∀ o, (detCol a).X o) → Prop)
    (hR: ∀ j, ProdSort e.d (detCol a).d (z j) (R j)) (h: ∀ i y x, (∀ j, R j x (supId a i y)) ↔ x = n i y) :
    e.Loc (detCol a) := by
  refine Loc.loc5 (fun ω => supId a ω.1) (fun ω => (a ω.1).T ω.2) (supE2 a) (evalSMon z R hR fun _ _ => Iff.rfl)
    (fun ω x => by simp only [hT, h]) fun ω x y _ hx => ?_
  obtain rfl := (h _ _ _).1 (evalIffP.1 hx)
  exact (hw _ y).trans (supE3 y).ge
/-- 由loc28推得comapSmGt -/
theorem comapSmGt (a:ι → mvMat A) (g:P → ι):((detCol a).comapSm (Prod.map g id)).Loc (detCol fun p => a (g p)) := by
  refine Loc.loc28 (fun p => supId a (g p)) (fun ω => supE2 a _) (fun _ y => (supE3 y).le)
    (J := Option ((Σ p, (a (g p)).L) ⊕ Σ i, (a i).L))
    (fun o => o.elim 0 (Sum.elim (fun q => (a (g q.1)).d q.2) fun q => (a q.1).d q.2))
    (fun o z z' => o.elim (z none = g (z' none)) (Sum.elim
      (fun q => z' (some q) = none ∨ z (some ⟨g q.1, q.2⟩) = z' (some q))
      fun q => z (some q) = none ∨ ∃ q':Σ p, (a (g p)).L, (⟨g q'.1, q'.2⟩:Σ i, (a i).L) = q ∧
        z' (some q') ≠ none)) ?_ fun p y z => ⟨fun h => (iffSup y).2 ⟨h none, fun j l hj => ?_, fun l => ?_⟩, ?_⟩
  · rintro (_ | q | q) z₁ z₂ z₁' z₂' h h'
    · exact congrArg₂ (fun (i:ι) p => i = g p) (h none rfl) (h' none rfl)
    · exact congrArg₂ (fun (c c':Option _) => c' = none ∨ c = c') (h (some ⟨g q.1, q.2⟩) rfl) (h' (some q) rfl)
    · refine congrArg₂ Or (congrArg (· = none) (h (some q) rfl)) (congrArg Exists (funext fun q' => propext ?_))
      refine and_congr_right fun e => ?_
      subst e
      rw [h' (some q') rfl]
  · refine (h (some (.inr ⟨j, l⟩))).resolve_right ?_
    rintro ⟨⟨p', l'⟩, e, hNeA⟩
    refine hNeA (supEqNone (a := fun p => a (g p)) y (fun hp => hj ?_) l')
    exact (congrArg Sigma.fst e).symm.trans (congrArg g hp)
  · have e := sup4 (a := fun p => a (g p)) y l
    exact ((h (some (.inl ⟨p, l⟩))).resolve_left fun e' => by cases e.symm.trans e').trans e
  · rintro rfl (_ | ⟨p', l⟩ | ⟨j, l⟩)
    · rfl
    · by_cases hp:p' = p
      · subst hp
        exact Or.inr ((sup4 y l).trans (sup4 (a := fun p => a (g p)) y l).symm)
      · exact Or.inl (supEqNone (a := fun p => a (g p)) y hp l)
    · by_cases hj:j = g p
      · subst hj
        exact Or.inr ⟨⟨p, l⟩, rfl, fun e => by cases (sup4 (a := fun p => a (g p)) y l).symm.trans e⟩
      · exact Or.inl (supEqNone y hj l)
open Classical in
/-- 按条件分段定义comapEqVal -/
private def comapEqVal {Y Y':Type} (B:Y → Y' → ℚ) (Q:Y × Y' → Prop):ℚ :=
  if h: ∃ p, Q p then B h.choose.1 h.choose.2 else 0
/-- 要求x (some ⟨i,l⟩)≠none -/
private def Propext2 (a:ι → mvMat A) (i:ι) (z:EuPl) (x: ∀ o, (detCol a).X o):Prop :=
  (z = 0 → x none = i) ∧ ∀ l, (a i).d l = z → x (some ⟨i, l⟩) ≠ none
/-- 要求x (some ⟨i,l⟩)=some (y l) -/
private def PropextH (a:ι → mvMat A) (i:ι) (z:EuPl) (x: ∀ o, (detCol a).X o) (y: ∀ l, (a i).X l):Prop :=
  ∀ l, (a i).d l = z → x (some ⟨i, l⟩) = some (y l)
/-- 要求x (some ⟨i,l⟩)=none -/
private def Propext3 (a:ι → mvMat A) (i:ι) (z:EuPl) (x: ∀ o, (detCol a).X o):Prop :=
  ∀ l, (a i).d l = z → x (some ⟨i, l⟩) = none
/-- 用和定义evalPropext -/
private def evalPropext (a a':ι → mvMat A) (i:ι) (B:(∀ l, (a i).X l) → (∀ l, (a' i).X l) → ℚ) (z:EuPl)
    (x: ∀ o, (detCol a).X o) (x': ∀ o, (detCol a').X o):ℚ :=
  eval3 (Propext2 a' i z x')*comapEqVal B (fun p => PropextH a i z x p.1 ∧ PropextH a' i z x' p.2) +
    eval3 (¬Propext2 a' i z x')*eval3 (Propext3 a i z x)
section factor
variable {a a':ι → mvMat A} {i:ι} {B:(∀ l, (a i).X l) → (∀ l, (a' i).X l) → ℚ} {z:EuPl}
/-- 构造Propext2所需见证 -/
private theorem forallRightEq {x₁ x₂: ∀ o, (detCol a).X o} (h: ∀ o, (detCol a).d o = z → x₁ o = x₂ o) :
    Propext2 a i z x₁ = Propext2 a i z x₂ ∧ PropextH a i z x₁ = PropextH a i z x₂ ∧ Propext3 a i z x₁ = Propext3 a i z x₂ := by
  have e (c: ∀ l, Option ((a i).X l) → Prop):(∀ l, (a i).d l = z → c l (x₁ (some ⟨i, l⟩))) ↔
      ∀ l, (a i).d l = z → c l (x₂ (some ⟨i, l⟩)) :=
    forall_congr' fun l => imp_congr_right fun hl => by rw [h (some ⟨i, l⟩) hl]
  exact ⟨propext (and_congr (imp_congr_right fun hz => by rw [h none hz.symm]) (e fun _ c => c ≠ none)),
    funext fun y => propext (e fun l c => c = some (y l)), propext (e fun _ c => c = none)⟩
/-- 验证d满足ProdSort -/
private theorem propextA:ProdSort (detCol a).d (detCol a').d z (evalPropext a a' i B z) := fun _ _ _ _ h h' => by
  rw [evalPropext, evalPropext, (forallRightEq h').1, (forallRightEq h').2.1, (forallRightEq h).2.1,
    (forallRightEq h).2.2]
/-- 把evalPropext化为eval3 -/
private theorem sup18 {j:ι} (hj:i ≠ j) (hz:z = 0 ∨ ∃ l, (a' i).d l = z) (x) (y') :
    evalPropext a a' i B z x (supId a' j y') = eval3 (Propext3 a i z x) := by
  have h: ¬Propext2 a' i z (supId a' j y') := fun h =>
    hz.elim (fun hz => hj (h.1 hz).symm) fun ⟨l, hl⟩ => h.2 l hl (supEqNone y' hj l)
  rw [evalPropext, evalIdEqZero3 h, evalIdEqOne h, zero_mul, zero_add, one_mul]
/-- 构造evalPropext所需见证 -/
private theorem sup23 (x) (y': ∀ l, (a' i).X l):evalPropext a a' i B z x (supId a' i y') =
    comapEqVal B fun p => PropextH a i z x p.1 ∧ PropextH a' i z (supId a' i y') p.2 := by
  have h:Propext2 a' i z (supId a' i y') := ⟨fun _ => rfl, fun l _ e => by cases (sup4 y' l).symm.trans e⟩
  rw [evalPropext, evalIdEqOne h, evalIdEqZero3 (not_not.2 h), zero_mul, add_zero, one_mul]
/-- 将evalPropext值化为B y y' -/
private theorem sup22 (hB:ProdSort (a i).d (a' i).d z B) (y) (y') :
    evalPropext a a' i B z (supId a i y) (supId a' i y') = B y y' := by
  have h: ∃ p:(∀ l, (a i).X l) × ∀ l, (a' i).X l, PropextH a i z (supId a i y) p.1 ∧ PropextH a' i z (supId a' i y') p.2 :=
    ⟨(y, y'), fun l _ => sup4 y l, fun l _ => sup4 y' l⟩
  refine (sup23 _ y').trans ((dite_eq_left h).trans (hB _ _ _ _ (fun l hl => ?_) fun l hl => ?_))
  · exact Option.some.inj ((h.choose_spec.1 l hl).symm.trans (sup4 y l))
  · exact Option.some.inj ((h.choose_spec.2 l hl).symm.trans (sup4 y' l))
/-- 推出∃c,x (some ⟨i,l⟩)=some c -/
private theorem exDiteEqRightFac {x} {y'} (h:evalPropext a a' i B z x (supId a' i y') ≠ 0) {l}
    (hl:(a i).d l = z): ∃ c, x (some ⟨i, l⟩) = some c := by
  by_contra hc
  exact h ((sup23 x y').trans (dite_eq_right fun ⟨p, hp, _⟩ => hc ⟨_, hp l hl⟩))
end factor
/-- 由inl推得inlRight -/
theorem inlRight {a a':ι → mvMat A} (h: ∀ i, (a i).CramerGlobal (a' i)):(detCol a).CramerGlobal (detCol a') := by
  rintro (_ | ⟨i, l⟩)
  · exact Or.inl rfl
  · exact (h i l).imp_right fun ⟨l', hl⟩ => ⟨some ⟨i, l'⟩, hl⟩
/-- 逐项得(detCol a).Loc (detCol a') -/
theorem loc46 {a a':ι → mvMat A} (ho: ∀ i, (a i).CramerGlobal (a' i)) (h: ∀ i, (a i).Loc (a' i)) :
    (detCol a).Loc (detCol a') := by
  classical
  choose K hK hT hw using h
  let Z:ι → Finset EuPl := fun i => insert 0 (univ.image (a' i).d)
  have hZImpl (i z):z ∈ Z i ↔ z = 0 ∨ ∃ l, (a' i).d l = z := by simp [Z]
  choose B hB dep135 using fun i => prod27 (hK i) (Z i) ((hZImpl i 0).2 (Or.inl rfl)) (fun l => (hZImpl i _).2 (ho i l))
    fun l => (hZImpl i _).2 (Or.inr ⟨l, rfl⟩)
  let L:(∀ o, (detCol a).X o) → (∀ o, (detCol a').X o) → ℚ := fun x x' =>
    eval3 ((x none:ι) = x' none) * ∏ i, ∏ z ∈ Z i, evalPropext a a' i (B i z) z x x'
  have hL:L ∈ sMon11 (detCol a).X (detCol a').X (detCol a).d (detCol a').d :=
    mulSMon (ProdSort.zModIff (z := 0) fun _ _ _ _ h h' => by rw [h none rfl, h' none rfl])
      (prodSMon _ fun i _ => prodSMon _ fun z _ => propextA.zModIff)
  have hembAux (i y y'):L (supId a i y) (supId a' i y') = K i y y' := by
    refine (congrArg₂ (· * ·) (evalIdEqOne rfl) (Fintype.prod_eq_single i fun j hj => prod_eq_one fun z hz => ?_)).trans ?_
    · exact (sup18 hj ((hZImpl j z).1 hz) _ _).trans (evalIdEqOne fun l _ => supEqNone y hj l)
    · rw [one_mul, dep135]
      exact prod_congr rfl fun z _ => sup22 (hB i z) y y'
  have hsupp (i x y') (h:L x (supId a' i y') ≠ 0): ∃ y, x = supId a i y := by
    have hf (j l) := prod_ne_zero_iff.1 (prod_ne_zero_iff.1 (right_ne_zero_of_mul h) j (mem_univ j)) _
      ((hZImpl j _).2 (ho j l))
    choose y hy using fun l => exDiteEqRightFac (hf i l) rfl
    refine ⟨y, (iffSup y).2 ⟨evalIffP.1 (left_ne_zero_of_mul h), fun j l hj => ?_, hy⟩⟩
    exact evalIffP.1 ((sup18 hj (ho j l) x y').symm.trans_ne (hf j l)) l rfl
  refine Loc.loc5 (fun ω => supId a' ω.1) (fun ω => (a' ω.1).T ω.2) (supE2 a') hL (fun ω x => ?_)
    fun ω x y' h h' => ?_
  · by_cases hx: ∃ y, x = supId a ω.1 y
    · obtain ⟨y, rfl⟩ := hx
      simp only [hembAux, ← hT]
      exact sup10 a ω.1 ω.2 y
    · rw [not_not.1 (mt strictEqVal hx)]
      exact (sum_eq_zero fun y' _ => by rw [not_not.1 (mt (hsupp _ x y') hx), zero_mul]).symm
  · obtain ⟨y, rfl⟩ := hsupp _ _ _ h'
    rw [supE3, supE3]
    exact hw _ _ y y' h (hembAux _ y y' ▸ h')
/-- 推出(detCol a).ZXH (detCol a') -/
theorem relationGen {a a':ι → mvMat A} (h: ∀ i, (a i).ZXH (a' i)):(detCol a).ZXH (detCol a') :=
  Relation.ReflTransGen.lift detCol (fun _ _ h => locIff.2 ⟨inlRight fun i => (locIff.1 (h i)).1,
    loc46 (fun i => (locIff.1 (h i)).1) fun i => (locIff.1 (h i)).2⟩) _ _
    (relationGt2 (r := fun _ => MatIsSymmCases) (fun _ => MatIsSymmCases.reflA) h)
end APF.FlatR.mvMat
end
end

/- P.M41265 -/
section
open Finset
noncomputable section
namespace APF.FlatR
variable {A B A' B':Type} [Fintype A] [Fintype B] [Fintype A'] [Fintype B'] (F:Flat)
/-- 把suppLeUniv化为和 -/
theorem kronT.add55 (a:kronT) (c:ℝ) (x):(a.up c).suppLeUniv x = a.suppLeUniv x+c := (add_assoc _ _ _).symm
/-- 推出(a.up c).ZXH (b.up c) -/
theorem kronT.ZXH.up {a b:kronT} (h:a.ZXH b) (c:ℝ):(a.up c).ZXH (b.up c) :=
  Relation.ReflTransGen.lift (kronT.up · c) (fun a b ⟨S, hT, hw⟩ => ⟨S, hT, fun x x' h h' =>
    (a.add55 c x).trans_le ((add_le_add_left (hw x x' h h') c).trans_eq (b.add55 c x').symm)⟩) _ _ h
/-- 按定义，把ex化为a.ex F G -/
theorem kronT.zXEq (G:ℝ) (a:kronT) (wt: ∀ v, a.X v → ℝ) (finsuppStrictBd:ℝ) (h: ∀ x, (a.leftInvSourceEq a.y wt finsuppStrictBd).suppLeUniv x = a.suppLeUniv x) :
    (a.leftInvSourceEq a.y wt finsuppStrictBd).ex F G = a.ex F G :=
  kronT.notNotTrueEq F G
    (kronT.ZXH.locSm id (fun _ => rfl) (fun _ _ => 1) (fun _ => id) (fun _ => by simp; rfl) fun z _ => (h z).le)
    (kronT.ZXH.locSm id (fun _ => rfl) (fun _ _ => 1) (fun _ => id) (fun _ => by simp; rfl) fun z _ => (h z).ge)
/-- 分类得(a.shift c).ex F G=a.ex F G -/
theorem kronT.shiftE6 (G:ℝ) (a:kronT) (c:EuPl):(a.shift c).ex F G = a.ex F G := by
  by_cases h:a.T = 0
  · exact (ite_eq_left h).trans (ite_eq_left h).symm
  · exact (ite_eq_right h).trans ((congrArg (fun r => Real.exp (r/G)) (a.shiftEqMod F h c)).trans
      (ite_eq_right h).symm)
/-- 改写得a.ex F' G=a.matGroup.ex F G -/
theorem kronT.reflGenEq {F F':Flat} (h:ExpMul F F') (G:ℝ) (a:kronT):a.ex F' G = a.matGroup.ex F G := by
  rw [kronT.ex, kronT.zMod65 h]
  rfl
/-- 高斯模型中有a.ex F G=0 -/
theorem kronT.valEqZero84 (G:ℝ) {a:kronT} (h:a.T = 0):a.ex F G = 0 := ite_eq_left h
/-- 定义shift -/
def mvMat.shift (e:mvMat A) (p:EuPl):mvMat A := { e with d := fun l => e.d l+p }
omit [Fintype A] in
/-- 推出(e.shift p).Loc (e'.shift p) -/
theorem mvMat.Loc.shift {e e':mvMat A} (h:e.Loc e') (p:EuPl):(e.shift p).Loc (e'.shift p) :=
  let ⟨_, hK, hT, hw⟩ := h
  ⟨_, sMonMem2 hK (· + p) id id (fun l _ _ h => h l rfl) fun l _ _ h => h l rfl, hT, hw⟩
/-- 把suppLeUniv化为和 -/
theorem inl5 (s:ℝ) (t:mvMat B) (u:mvMat A) (k:B → A → ℚ) (z) :
    (intE2 s t u k).suppLeUniv z = t.suppLeUniv (fun l => z (.inl l))+u.suppLeUniv fun l => z (.inr l) := mvMat.inl4 t u z
/-- 按定义证明shift18 -/
private theorem shift18 (s:ℝ) (t:mvMat B) (u:mvMat A) (k:B → A → ℚ) (z) :
    (intE2 s t u k).T z = (((t.shift !₂[0, s]).mul u).degNeEval fun _:Unit => Function.uncurry k).T () z :=
  (Fintype.sum_prod_type' _).symm.trans (sum_congr rfl fun _ _ => mul_assoc ..)
/-- 由iffSMon推得shiftUncurry -/
theorem shiftUncurry {s:ℝ} {t t':mvMat B} {u u':mvMat A} (h:t.Loc t') (h':u.Loc u') (k:B → A → ℚ) :
    (intE2 s t u k).MatIsSymmCases (intE2 s t' u' k) := by
  obtain ⟨K, hK, hT, hw⟩ := ((h.shift !₂[0, s]).mul h').degNeEval fun _:Unit => Function.uncurry k
  exact kronT.iffSMon hK (fun x => (shift18 s t u k x).trans ((hT () x).trans
    (sum_congr rfl fun x' _ => congrArg _ (shift18 s t' u' k x').symm)))
    fun x x' h₀ => hw () x x' ((shift18 s t' u' k x').symm.trans_ne h₀)
/-- 核验高斯模型中的intE2 -/
theorem zX4 {s:ℝ} {t t':mvMat B} {u u':mvMat A} (h:t.ZXH t') (h':u.ZXH u') (k:B → A → ℚ) :
    (intE2 s t u k).ZXH (intE2 s t' u' k) :=
  kronT.ZXH.trans (Relation.ReflTransGen.lift (intE2 s · u k)
      (fun _ _ h => shiftUncurry (mvMat.locIff.1 h).2 (mvMat.Loc.reflA u) k) _ _ h)
    (Relation.ReflTransGen.lift (intE2 s t' · k)
      (fun _ _ h => shiftUncurry (mvMat.Loc.reflA t') (mvMat.locIff.1 h).2 k) _ _ h')
/-- 将intE2值化为intE2 s t u k -/
theorem comapSm10 (s:ℝ) (t:mvMat B) (u:mvMat A) (φ:B' → B) (ψ:A' → A) {k':B' → A' → ℚ} {k:B → A → ℚ}
    (h: ∀ f:B → A → ℚ, ∑ β, ∑ α, k' β α*f (φ β) (ψ α) = ∑ β, ∑ α, k β α*f β α) :
    intE2 s (t.comapSm φ) (u.comapSm ψ) k' = intE2 s t u k := by
  refine congrArg (intE2 s t u k).evalIffShift (funext fun z => ?_)
  simp only [mul_assoc]
  exact h fun β α => t.T β (fun l => z (.inl l))*u.T α fun l => z (.inr l)
/-- 逐项核对intE2的等式 -/
theorem eval82 (s:ℝ) (t:mvMat B) (u:mvMat A) (k:B → A → ℚ) :
    intE2 s t u k = intE2 s t (u.degNeEval k) fun β β' => eval3 (β = β') := by
  refine congrArg (intE2 s t u k).evalIffShift (funext fun z => sum_congr rfl fun β _ => ?_)
  refine Eq.trans ?_ ((sum_congr rfl fun _ _ => mul_assoc ..).trans (eval7 β _)).symm
  exact ((mul_sum ..).trans (sum_congr rfl fun _ _ => (mul_left_comm ..).trans (mul_assoc ..).symm)).symm
/-- 由shiftUncurry推得shiftLoc -/
theorem shiftLoc {s:ℝ} (t:mvMat B) {u:mvMat A} {u':mvMat A'} {k:B → A → ℚ} {k':B → A' → ℚ}
    (h:(u.degNeEval k).Loc (u'.degNeEval k')):(intE2 s t u k).MatIsSymmCases (intE2 s t u' k') := by
  rw [eval82 s t u, eval82 s t u']
  exact shiftUncurry (mvMat.Loc.reflA t) h _
/-- 把intE2化为up -/
theorem add217 (s:ℝ) (t:mvMat B) (u:mvMat A) (k:B → A → ℚ) (c c':ℝ) :
    intE2 s (t.up c) (u.up c') k = (intE2 s t u k).up (c+c') :=
  congrArg ((intE2 s t u k).leftInvSourceEq (intE2 s t u k).y (intE2 s t u k).wt) (add_add_add_comm ..)
/-- 按定义证明zXGt -/
theorem zXGt (s:ℝ) (t:mvMat B) (u:mvMat A) (c:ℚ) (k:B → A → ℚ) :
    (intE2 s t u fun β α => c*k β α).ZXH (intE2 s t u k) := by
  refine (shiftLoc t (mvMat.Loc.loc10 (e := u.degNeEval fun β α => c*k β α) (e' := u.degNeEval k) id
    (fun l _ _ h => h l rfl) (fun _ => c) (sMonMem c) (fun β x => ?_) fun _ _ _ => le_rfl)).evalNe
  exact (sum_congr rfl fun _ _ => mul_assoc ..).trans (mul_sum univ (fun α => k β α*u.T α x) c).symm
/-- 由add_comm推得shiftGt5 -/
private theorem shiftGt5 (s:ℝ) (t:mvMat B) (u:mvMat A) (k:B → A → ℚ) (p q:EuPl)
    (h: !₂[0, s]+p = q) (h':p = !₂[0, -s]+q) :
    ((intE2 s t u k).shift p).ZXH ((intE2 (-s) u t fun α β => k β α).shift q) := by
  refine kronT.ZXH.locSm Sum.swap ?_ (fun _ _ => 1) (Sum.rec (fun _ => id) fun _ => id) (fun z => ?_) fun z _ => ?_
  · rintro (l | l)
    · exact (add_assoc ..).trans (congrArg _ h'.symm)
    · exact ((add_assoc ..).trans (congrArg _ h)).symm
  · rw [prod_const_one, one_mul]
    exact sum_comm.trans (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_right_comm ..)
  · refine ((inl5 s t u k z).trans (Eq.symm ((inl5 (-s) u t (fun α β => k β α) _).trans ?_))).le
    exact add_comm _ _
/-- 由neg_neg推得addZeroCasesGt -/
theorem addZeroCasesGt (G s:ℝ) (t:mvMat B) (u:mvMat A) (k:B → A → ℚ) :
    (intE2 s t u k).ex F G = (intE2 (-s) u t fun α β => k β α).ex F G := by
  have h:(!₂[0, s]:EuPl)+0 = !₂[0, s] := add_zero _
  have h':(0:EuPl) = !₂[0, -s] + !₂[0, s] := by
    ext i
    fin_cases i <;> simp
  have h₂ := shiftGt5 (-s) u t (fun α β => k β α) _ _ h'.symm (by rw [neg_neg, h])
  rw [neg_neg] at h₂
  rw [← kronT.shiftE6 F G _ 0, kronT.notNotTrueEq F G (shiftGt5 s t u k _ _ h h') h₂, kronT.shiftE6]
/-- 逐点，把matGroup化为intE2 -/
theorem finCommEq (s:ℝ) (t:mvMat B) (u:mvMat A) (k:B → A → ℚ) :
    (intE2 s t u k).matGroup = intE2 (-s) t.matGroup u.matGroup k := by
  refine congrArg (fun y => (intE2 s t u k).leftInvSourceEq y (intE2 s t u k).wt (intE2 s t u k).finsuppStrictBd) (funext ?_)
  rintro (l | l)
  · change rec2 (t.d l + !₂[0, s]) = rec2 (t.d l) + !₂[0, -s]
    ext i
    fin_cases i <;> simp [rec2, add_comm]
  · rfl
end APF.FlatR
end
end

/- P.M54139 -/
section
open Finset
noncomputable section
namespace APF.FlatR
open Flat (Vleft)
variable {A B C M Q ι ι' P:Type} [Fintype A] [Fintype B] [Fintype C] [Fintype M] [Fintype Q] [DecidableEq Q]
  [Fintype ι] [Fintype ι'] [Fintype P] (F:Flat) {G R:ℝ}
/-- 用基数控制ex -/
theorem kronT.recGtLeExp (a:kronT) (v₀:a.V) (c:a.X v₀ → M) (q:Q → EuPl) (hR:0 ≤ R)
    (hq: ∀ p, dist (q p) (a.y v₀) ≤ R) (hG:0 < G) :
    (a.recGt v₀ c q).ex F G ≤ a.ex F G*Real.exp (Real.pi*R*Real.log (Fintype.card M)/G) := by
  rcases isEmpty_or_nonempty M with hM | ⟨⟨m₀⟩⟩
  · rw [kronT.valEqZero84 F G (funext fun z => hM.elim (c (z (Sum.inl v₀))))]
    exact mul_nonneg (kronT.valNonneg16 F G a) (Real.exp_pos _).le
  have h := kronT.expBd16 F a {v₀} (Function.update (β := fun v => a.X v → M) (fun _ _ => m₀) v₀ c)
    (fun x _ u hu v hvAux => by rw [mem_singleton.1 hu, mem_singleton.1 hvAux]) (mem_singleton_self v₀) q hG
  rw [Function.update_self] at h
  have h₁:Vleft (Sum.elim (fun v:({v₀}:Finset a.V) => a.y v) q) ≤ Real.pi*R := by
    refine (vleftBd2 _ (fun _ => a.y v₀) hR ?_).trans_eq (by rw [vleftEqZero, zero_add])
    rintro (⟨v, hvAux⟩ | p)
    · simpa [mem_singleton.1 hvAux] using hR
    · exact hq p
  have h₂ := vleftNonneg fun v:({v₀}:Finset a.V) => a.y v
  have h₃ := kronT.valNonneg16 F G a
  have h₄ := Real.log_natCast_nonneg (Fintype.card M)
  refine h.trans ?_
  gcongr
  linarith
/-- 用积定义lab -/
def mvMat.lab (e:mvMat A) (π:C → A) (c:C → M) (q:Q → EuPl):mvMat C where
  L := e.L ⊕ Q
  X := Sum.rec e.X fun _ => M
  hFinPlaceE := Sum.rec e.hFinPlaceE fun _ => inferInstance
  T γ z := eval3 (∀ p, z (.inr p) = c γ)*e.T (π γ) fun l => z (.inl l)
  d := Sum.elim e.d q
  wt := Sum.rec e.wt fun _ _ => 0
  finsuppStrictBd := e.finsuppStrictBd
omit [Fintype A] [Fintype C] in
/-- 将suppLeUniv写作e.suppLeUniv值 -/
theorem mvMat.labEqInl (e:mvMat A) (π:C → A) (c:C → M) (q:Q → EuPl) (z) :
    (e.lab π c q).suppLeUniv z = e.suppLeUniv fun l => z (.inl l) := by
  refine congrArg (· + e.finsuppStrictBd) ((Fintype.sum_sum_type fun l => (e.lab π c q).wt l (z l)).trans ?_)
  exact (congrArg _ sum_const_zero).trans (add_zero _)
/-- 将suppLeUniv写作a.suppLeUniv值 -/
theorem kronT.inl6 (a:kronT) (v₀:a.V) (c:a.X v₀ → M) (q:Q → EuPl) (z) :
    (a.recGt v₀ c q).suppLeUniv z = a.suppLeUniv fun v => z (.inl v) := by
  refine congrArg (· + a.finsuppStrictBd) ((Fintype.sum_sum_type fun l => (a.recGt v₀ c q).wt l (z l)).trans ?_)
  exact (congrArg _ sum_const_zero).trans (add_zero _)
omit [Fintype A] in
/-- 由locSm推得labGtRecGt -/
private theorem labGtRecGt (s:ℝ) (t:mvMat B) (e:mvMat A) (π:C → A) (c:C → M) (q:Q → EuPl) {q₀:Q}
    (h₀:q q₀ = 0) (k:B → C → ℚ):(intE2 s t (e.lab π c q) k).ZXH
      ((intE2 s t (e.lab π c fun _:Unit => 0) k).recGt (M := M) (.inr (.inr ())) (fun x => x) q) := by
  refine kronT.ZXH.locSm (Sum.elim (Sum.map id (Sum.map id fun _ => q₀)) fun p => .inr (.inr p)) ?_ (fun _ _ => 1)
    (fun | .inl (.inl _) => id | .inl (.inr (.inl _)) => id | .inl (.inr (.inr _)) => id | .inr _ => id)
    (fun z => ?_) fun z _ => ?_
  · rintro ((l | l | l) | p)
    exacts [rfl, rfl, h₀.symm, rfl]
  · rw [prod_const_one, one_mul]
    refine Eq.symm ((eval5 _).trans ((mul_sum ..).trans (sum_congr rfl fun β _ => (mul_sum ..).trans
      (sum_congr rfl fun γ _ => (mul_left_comm ..).trans (congrArg _ ((mul_assoc ..).symm.trans ?_))))))
    refine congrArg (· * _) ((evalE4 _ _).symm.trans (congrArg eval3 (propext ?_)))
    exact ⟨fun h p => (h.1 p).trans (h.2 ()), fun h => ⟨fun p => (h p).trans (h q₀).symm, fun _ => h q₀⟩⟩
  · refine ((inl5 ..).trans (Eq.symm ((kronT.inl6 ..).trans ((inl5 ..).trans ?_)))).le
    exact congrArg₂ (· + ·) rfl ((mvMat.labEqInl ..).trans (mvMat.labEqInl e π c q fun l => z (.inr l)).symm)
omit [Fintype A] in
/-- 用基数控制ex -/
theorem labBd2 (s:ℝ) (t:mvMat B) (e:mvMat A) (π:C → A) (c:C → M) (q:Q → EuPl) {q₀:Q} (h₀:q q₀ = 0)
    (k:B → C → ℚ) (hR:0 ≤ R) (hq: ∀ p, ‖q p‖ ≤ R) (hG:0 < G):(intE2 s t (e.lab π c q) k).ex F G ≤
      (intE2 s t (e.lab π c fun _:Unit => 0) k).ex F G *
        Real.exp (Real.pi*R*Real.log (Fintype.card M)/G) :=
  ((labGtRecGt s t e π c q h₀ k).sumLeCard F hG).trans
    (kronT.recGtLeExp F (M := M) (intE2 s t (e.lab π c fun _:Unit => 0) k) (.inr (.inr ())) (fun x => x) q hR
      (fun p => (dist_zero_right _).trans_le (hq p)) hG)
omit [Fintype A] in
open Classical in
/-- 由loc5推得locGt15 -/
theorem mvMat.locGt15 (a:ι → mvMat A) (f:P → ι) :
    (detCol fun p => a (f p)).Loc ((detCol a).lab (Prod.map f id) Prod.fst (detCol a).d) := by
  let n (p:P) (y: ∀ l, (a (f p)).X l): ∀ l, ((detCol a).lab (Prod.map f id) Prod.fst (detCol a).d).X l :=
    Sum.rec (supId a (f p) y) fun _ => p
  let φ (x: ∀ l, ((detCol a).lab (Prod.map f id) Prod.fst (detCol a).d).X l): ∀ o, (detCol fun p => a (f p)).X o :=
    Option.rec (x (.inr none)) fun q =>
      if x (.inr (some ⟨f q.1, q.2⟩)) = q.1 then x (.inl (some ⟨f q.1, q.2⟩)) else none
  have hφ (p y):φ (n p y) = supId (fun p => a (f p)) p y := (iffSup _).2
    ⟨rfl, fun j l hj => ite_eq_right hj.symm, fun l => (ite_eq_left rfl).trans (sup4 y l)⟩
  refine Loc.loc5 (fun ω => n ω.1) (fun ω => (a (f ω.1)).T ω.2) (fun ω x => ?_)
    (evalSMon (detCol fun p => a (f p)).d (fun o x x' => x o = φ x' o) (fun o _ _ x x' h h' => ?_)
      fun _ _ => funext_iff) (fun ω x => by simp only [hφ, supE2]) fun ω x y _ h => ?_
  · refine (congrArg _ (supE2 ..)).trans ((mul_sum ..).trans (sum_congr rfl fun y _ => (mul_assoc ..).symm.trans ?_))
    refine congrArg (· * _) ((evalE4 _ _).symm.trans (congrArg eval3 (propext ⟨fun h => funext ?_, ?_⟩)))
    · rintro (l | l)
      exacts [congrFun h.2 l, h.1 l]
    · rintro rfl
      exact ⟨fun _ => rfl, rfl⟩
  · have e:φ x o = φ x' o := by
      rcases o with _ | q
      · exact h' (.inr none) rfl
      · exact congrArg₂ (fun (p:P) (c:Option _) => if p = q.1 then c else none)
          (h' (.inr (some ⟨f q.1, q.2⟩)) rfl) (h' (.inl (some ⟨f q.1, q.2⟩)) rfl)
    simp only [e, h o rfl]
  · obtain rfl := (evalIffP.1 h).trans (hφ _ _)
    exact ((supE3 (a := fun p => a (f p)) y).trans ((labEqInl ..).trans (supE3 y)).symm).le
omit [Fintype B] in
/-- 由sum_eq_zero推得labGtLoc -/
theorem mvMat.labGtLoc (a:ι → mvMat A) (f:P → ι) (c:P → ℚ) (k:B → ι × A → ℚ) :
    (((detCol a).lab (Prod.map f id) Prod.fst fun _:Unit => 0).degNeEval fun β α => c α.1*k β (Prod.map f id α)).Loc
      ((detCol a).degNeEval k) := by
  refine Loc.loc10 (fun x l => x (.inl l)) (fun l _ _ h => h (.inl l) rfl)
    (fun x => c (x (.inr ()))*eval3 (x (.inl none) = f (x (.inr ()))))
    (ProdSort.zModIff (z := 0) fun _ _ _ _ h _ => by rw [h (.inr ()) rfl, h (.inl none) rfl]) (fun β x => ?_)
    fun _ x _ => (labEqInl (detCol a) (Prod.map f id) Prod.fst (fun _:Unit => 0) x).le
  refine Eq.trans ?_ (congrArg _ (sum91 a (k β) _).symm)
  refine (Fintype.sum_prod_type _).trans ((Fintype.sum_eq_single (α := P) (x (.inr ())) fun p hp => ?_).trans ?_)
  · exact sum_eq_zero fun ω _ => mul_eq_zero_of_right _ (mul_eq_zero_of_left (evalIdEqZero3 fun h => hp (h ()).symm) _)
  refine (sum_congr rfl fun ω _ => ?_).trans (mul_sum ..).symm
  refine (congrArg _ ((congrArg (· * _) (evalIdEqOne fun _ => rfl)).trans (one_mul _))).trans ?_
  by_cases h:x (.inl none) = f (x (.inr ()))
  · rw [evalIdEqOne h, mul_one, mul_assoc, h]
    rfl
  · rw [evalIdEqZero3 h, mul_zero, zero_mul]
    exact mul_eq_zero_of_right _ (valEqZero88 h)
/-- 用基数控制ex -/
theorem mulLeExp9 (s:ℝ) (t:mvMat B) (a:ι → mvMat A) (f:P → ι) (c:P → ℚ) (k:B → ι × A → ℚ) (hR:0 ≤ R)
    (ha: ∀ i l, ‖(a i).d l‖ ≤ R) (hG:0 < G) :
    (intE2 s t (mvMat.detCol fun p => a (f p)) fun β α => c α.1*k β (Prod.map f id α)).ex F G ≤
      (intE2 s t (mvMat.detCol a) k).ex F G*Real.exp (Real.pi*R*Real.log (Fintype.card P)/G) := by
  refine ((shiftUncurry (mvMat.Loc.reflA t) (mvMat.locGt15 a f) _).evalNe.sumLeCard F hG).trans
    ((labBd2 F s t _ _ _ (mvMat.detCol a).d (q₀ := none) rfl _ hR ?_ hG).trans (mul_le_mul_of_nonneg_right
      ((shiftLoc t (mvMat.labGtLoc a f c k)).evalNe.sumLeCard F hG) (Real.exp_pos _).le))
  rintro (_ | ⟨i, l⟩)
  · exact norm_zero.trans_le hR
  · exact ha i l
/-- 逐项时用基数控制和式 -/
theorem sumLeExp2 (s:ℝ) (t:mvMat B) (a:ι → mvMat A) (a':ι' → mvMat A) (q:ι → ι' → ℚ)
    (h: ∀ i i', q i i' ≠ 0 → (a' i').ZXH (a i)) (k:B → ι × A → ℚ) (hR:0 ≤ R) (ha: ∀ i l, ‖(a i).d l‖ ≤ R)
    (hG:0 < G):(intE2 s t (mvMat.detCol a') fun β α => ∑ i, k β (i, α.2)*q i α.1).ex F G ≤
      (intE2 s t (mvMat.detCol a) k).ex F G*Real.exp (Real.pi*R*Real.log (Fintype.card (ι × ι'))/G) := by
  classical
  let P := {p:ι × ι' // q p.1 p.2 ≠ 0}
  let k':B → P × A → ℚ := fun β α => q α.1.1.1 α.1.1.2*k β (α.1.1.1, α.2)
  have e:(intE2 s t (mvMat.detCol a') fun β α => ∑ i, k β (i, α.2)*q i α.1) =
      intE2 s t ((mvMat.detCol a').comapSm (Prod.map (fun p:P => p.1.2) id)) k' := by
    refine (comapSm10 s t (mvMat.detCol a') id _ fun f => sum_congr rfl fun β _ => ?_).symm
    have hP (g:ι × ι' → ℚ): ∑ p:P, q p.1.1 p.1.2*g p.1 = ∑ p:ι × ι', q p.1 p.2*g p := by
      rw [← sum_subtype (univ.filter fun p:ι × ι' => q p.1 p.2 ≠ 0) (by simp) fun p => q p.1 p.2*g p]
      exact sum_filter_of_ne fun _ _ => left_ne_zero_of_mul
    calc _ = ∑ p:P, q p.1.1 p.1.2 * ∑ ω, k β (p.1.1, ω)*f β (p.1.2, ω) := by
          simp only [Fintype.sum_prod_type, mul_sum, k', mul_assoc, Prod.map, id]
      _ = _ := by
          rw [hP fun p => ∑ ω, k β (p.1, ω)*f β (p.2, ω), Fintype.sum_prod_type_right, Fintype.sum_prod_type]
          refine sum_congr rfl fun i' _ => ?_
          simp only [mul_sum, sum_mul]
          exact sum_comm.trans (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring)
  have h₁ := (shiftUncurry (s := s) (mvMat.Loc.reflA t) (mvMat.comapSmGt a' fun p:P => p.1.2) k').evalNe
  have h₂ := zX4 (s := s) (Relation.ReflTransGen.refl (a := t)) (mvMat.relationGen fun p:P => h _ _ p.2) k'
  have h₃ := mulLeExp9 F s t a (fun p:P => p.1.1) (fun p => q p.1.1 p.1.2) k hR ha hG
  have h₄:Real.log (Fintype.card P) ≤ Real.log (Fintype.card (ι × ι')) := by
    rcases (Fintype.card P).eq_zero_or_pos with h0 | h0
    · rw [h0, Nat.cast_zero, Real.log_zero]
      exact Real.log_natCast_nonneg _
    · exact Real.log_le_log (Nat.cast_pos.2 h0) (Nat.cast_le.2 (Fintype.card_subtype_le _))
  have h₅ := kronT.valNonneg16 F G (intE2 s t (mvMat.detCol a) k)
  rw [e]
  refine ((h₁.trans h₂).sumLeCard F hG).trans (h₃.trans ?_)
  gcongr
end APF.FlatR
end
end

/- P.M50156 -/
section
open Finset
noncomputable section
namespace APF.FlatR
open Flat (Vleft)
variable {A B M ι ι' κ κ':Type} [Fintype A] [Fintype B] [Fintype M] [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ']
  (F:Flat) {s G R:ℝ}
/-- 由hA推得sum646 -/
theorem kronT.sum646 (a:kronT) (g: ∀ v, a.X v → ℕ) (e:ℕ) (h: ∀ x, a.T x ≠ 0 → e ≤ ∑ v, g v (x v)) :
    (a.evalIffShift fun x => if ∑ v, g v (x v) = e then a.T x else 0).TotalTop a := by
  classical
  let A (v:a.V) (x x': ∀ v, a.X v):Polynomial ℚ := if x v = x' v then Polynomial.X^g v (x v) else 0
  have hA (x x'): ∏ v, A v x x' = if x = x' then Polynomial.X ^ ∑ v, g v (x v) else 0 := by
    simp only [A, prod_ite_zero, prod_pow_eq_pow_sum, mem_univ, forall_true_left, funext_iff]
  refine ⟨{ Z := a.V, place := a.y, p := id, p' := id, hp := fun _ => rfl, hp' := fun _ => rfl, A := A
            loc := fun v _ _ _ _ h h' => by simp only [A, h v rfl, h' v rfl] }, e, fun x i hi => ?_,
    fun x x' _ hx => ?_⟩
  · change ∀ v, a.X v at x
    change (∑ x', (∏ v, A v x x')*Polynomial.C (a.T x')).coeff i =
      if i = e then if ∑ v, g v (x v) = e then a.T x else 0 else 0
    simp only [hA, ite_mul, zero_mul, sum_ite_eq, mem_univ, ite_true, Polynomial.coeff_mul_C, Polynomial.coeff_X_pow,
      one_mul]
    by_cases h0:a.T x = 0
    · simp [h0]
    · have := h x h0
      split_ifs <;> first | rfl | omega
  · obtain rfl:x = x' := funext fun v => not_not.1 fun hvAux => hx v (ite_eq_right hvAux)
    exact le_rfl
/-- 推出Vleft (intE2 s t u k).y≤s+4*R -/
theorem vleftLeAdd3 (hs:0 ≤ s) (t:mvMat B) (u:mvMat A) (k:B → A → ℚ) (hR:0 ≤ R) (ht: ∀ l, ‖t.d l‖ ≤ R)
    (hu: ∀ l, ‖u.d l‖ ≤ R):Vleft (intE2 s t u k).y ≤ s+4*R := by
  have h₀ (p q:EuPl):dist (p+q) q = ‖p‖ := by simp
  have h₁ := vleftBd2 (intE2 s t u k).y (Sum.elim (fun _ => !₂[0, s]) fun _ => 0) hR (by
    rintro (l | l)
    · exact (h₀ (t.d l) _).trans_le (ht l)
    · exact (dist_zero_right _).trans_le (hu l))
  have h₂ := vleftBd (Sum.elim (fun _:t.L => (!₂[0, s]:EuPl)) fun _:u.L => 0) ![!₂[0, s], 0] (by
    rintro (l | l)
    exacts [subset_convexHull ℝ _ ⟨0, rfl⟩, subset_convexHull ℝ _ ⟨1, rfl⟩])
  have h₃:dist (!₂[0, s]:EuPl) 0 = s := by simp [EuclideanSpace.norm_eq, Real.sqrt_sq hs]
  rw [vleftEqDist, h₃] at h₂
  exact h₁.trans (add_le_add h₂ (mul_le_mul_of_nonneg_right Real.pi_le_four hR))
omit [Fintype A] in
/-- 分情形得‖(detCol a).d o‖≤R -/
theorem mvMat.normLeR3 {a:ι → mvMat A} (hR:0 ≤ R) (h: ∀ i l, ‖(a i).d l‖ ≤ R) (o): ‖(detCol a).d o‖ ≤ R := by
  rcases o with _ | ⟨i, l⟩
  exacts [norm_zero.trans_le hR, h i l]
variable (b:κ → mvMat A) (a:ι → mvMat A)
/-- 逐项，把T化为积 -/
theorem adjEqInl2 (s:ℝ) (m:Matrix κ ι ℚ) (z):(adjE s b a m).T z =
    m (z (.inl none)) (z (.inr none))*(adjE s b a fun _ _ => 1).T z := by
  refine Eq.symm ((mul_sum ..).trans (sum_congr rfl fun β _ => (mul_sum ..).trans (sum_congr rfl fun α _ => ?_)))
  by_cases hβ:z (.inl none) = β.1
  · by_cases hα:z (.inr none) = α.1
    · rw [hβ, hα, ← mul_assoc, ← mul_assoc, mul_ite, mul_one, mul_zero]
    · have h := mvMat.valEqZero88 (a := a) (z := fun l => z (.inr l)) hα
      exact (mul_eq_zero_of_right _ (mul_eq_zero_of_right _ h)).trans (mul_eq_zero_of_right _ h).symm
  · have h (c:ℚ):c*_*(mvMat.detCol a).T α (fun l => z (.inr l)) = 0 := mul_eq_zero_of_left
      (mul_eq_zero_of_right _ (mvMat.valEqZero88 (a := b) (z := fun l => z (.inl l)) hβ)) _
    exact (mul_eq_zero_of_right _ (h _)).trans (h _).symm
/-- 逐点，把adjE化为evalIffShift -/
theorem adj9 (s:ℝ) (m m':Matrix κ ι ℚ) (T:(∀ v, (adjE s b a m).X v) → ℚ)
    (h: ∀ z, m' (z (.inl none)) (z (.inr none))*(adjE s b a fun _ _ => 1).T z = T z) :
    adjE s b a m' = (adjE s b a m).evalIffShift T :=
  congrArg (adjE s b a m).evalIffShift (funext fun z => (adjEqInl2 b a s m' z).trans (h z))
/-- 把suppLeUniv化为和 -/
theorem adjEqInl (s:ℝ) (m:Matrix κ ι ℚ) (z):(adjE s b a m).suppLeUniv z =
    (mvMat.detCol b).suppLeUniv (fun l => z (.inl l))+(mvMat.detCol a).suppLeUniv (fun l => z (.inr l))-s*Real.log (Fintype.card A) :=
  (kronT.add55 ..).trans ((congrArg (· + _) (inl5 ..)).trans (sub_eq_add_neg ..).symm)
/-- 逐点得(adjE s b a 0).ex F G=0 -/
theorem adjEqZero:(adjE s b a 0).ex F G = 0 :=
  kronT.valEqZero84 F G (funext fun z => (adjEqInl2 b a s 0 z).trans (zero_mul _))
/-- 逐项时用求和控制ex -/
theorem adjBd3 (hs:0 ≤ s) (m:M → Matrix κ ι ℚ) (hR:0 ≤ R) (hb: ∀ k l, ‖(b k).d l‖ ≤ R)
    (ha: ∀ i l, ‖(a i).d l‖ ≤ R) (hG:s+4*R ≤ G) (h0:0 < G) :
    (adjE s b a (∑ j, m j)).ex F G ≤ ∑ j, (adjE s b a (m j)).ex F G := by
  have hV:Vleft (adjE s b a 0).y ≤ G :=
    (vleftLeAdd3 hs _ _ (fun _ _ => 0) hR (mvMat.normLeR3 hR hb) (mvMat.normLeR3 hR ha)).trans hG
  refine le_trans (le_of_eq (congrArg (kronT.ex F G) (adj9 b a s 0 _ _ fun z => ?_)))
    (kronT.hasGtFac F (adjE s b a 0) (fun j => (adjE s b a (m j)).T) h0 hV)
  refine (congrArg (· * _) (Matrix.sum_apply ..)).trans ((sum_mul ..).trans (Eq.symm ?_))
  exact (Finset.sum_apply ..).trans (sum_congr rfl fun j _ => adjEqInl2 b a s (m j) z)
/-- 逐项时用ex控制和式 -/
theorem adjBd8 [Inhabited M] [dec:DecidableEq M] (m:Matrix κ ι ℚ) (ρ:κ → M) (γ:ι → M)
    (h: ∀ k i, m k i ≠ 0 → ρ k = γ i) (hs:0 < s) :
    ∑ μ, (adjE s b a fun k i => if ρ k = μ then m k i else 0).ex F s ≤ (adjE s b a m).ex F s := by
  obtain rfl:dec = fun μ μ' => Classical.propDecidable (μ = μ') := Subsingleton.elim ..
  classical
  let c: ∀ v, (adjE s b a m).X v → M :=
    Sum.rec (Option.rec ρ fun _ _ => default) (Option.rec γ fun _ _ => default)
  let S:Finset (adjE s b a m).V := {.inl none, .inr none}
  have hc:(adjE s b a m).ExpMul2 S c := fun z hz => by
    have e := h _ _ (left_ne_zero_of_mul ((adjEqInl2 b a s m z).symm.trans_ne hz))
    have hvAux: ∀ v ∈ S, c v (z v) = ρ (z (.inl none)) := fun v hvAux => by
      rcases mem_insert.1 hvAux with rfl | hvAux
      · rfl
      · obtain rfl := mem_singleton.1 hvAux
        exact e.symm
    exact fun u hu v hv' => (hvAux u hu).trans (hvAux v hv').symm
  have hV:s ≤ Vleft fun v:S => (adjE s b a m).y v := by
    have h₁ := vleftBd ![(0:EuPl) + !₂[0, s], 0] (fun v:S => (adjE s b a m).y v) fun j => by
      refine subset_convexHull ℝ _ ?_
      fin_cases j
      exacts [⟨⟨.inl none, mem_insert_self ..⟩, rfl⟩, ⟨⟨.inr none, mem_insert_of_mem (mem_singleton_self _)⟩, rfl⟩]
    rw [vleftEqDist] at h₁
    refine le_trans (le_of_eq ?_) h₁
    simp [EuclideanSpace.norm_eq, Real.sqrt_sq hs.le]
  refine le_trans (le_of_eq (sum_congr rfl fun μ _ => congrArg (kronT.ex F s) ?_))
    (kronT.sumBd33 F (adjE s b a m) S c hc (mem_insert_self ..) hs hV)
  refine adj9 b a s m _ _ fun z => ?_
  exact (ite_mul ..).trans (if_congr Iff.rfl (adjEqInl2 b a s m z).symm (zero_mul _))
/-- 由同余性估计ex的上界 -/
theorem adjBd7 (m:Matrix κ ι ℚ) (ρ:κ → ℕ) (γ:ι → ℕ) (e:ℕ) (h: ∀ k i, m k i ≠ 0 → e ≤ ρ k+γ i)
    (hG:0 < G):(adjE s b a fun k i => if ρ k+γ i = e then m k i else 0).ex F G ≤ (adjE s b a m).ex F G := by
  let g: ∀ v, (adjE s b a m).X v → ℕ := Sum.rec (Option.rec ρ fun _ _ => 0) (Option.rec γ fun _ _ => 0)
  have hg (z: ∀ v, (adjE s b a m).X v): ∑ v, g v (z v) = ρ (z (.inl none))+γ (z (.inr none)) :=
    (Fintype.sum_sum_type fun v => g v (z v)).trans (congrArg₂ (· + ·)
      ((Fintype.sum_option fun v => g (.inl v) (z (.inl v))).trans ((congrArg _ sum_const_zero).trans (add_zero _)))
      ((Fintype.sum_option fun v => g (.inr v) (z (.inr v))).trans ((congrArg _ sum_const_zero).trans (add_zero _))))
  refine le_trans (le_of_eq (congrArg (kronT.ex F G) ?_)) ((kronT.sum646 (adjE s b a m) g e fun z hz =>
    (h _ _ (left_ne_zero_of_mul ((adjEqInl2 b a s m z).symm.trans_ne hz))).trans (hg z).ge).sumLeCard F hG)
  refine adj9 b a s m _ _ fun z => ?_
  exact (ite_mul ..).trans (if_congr (iff_of_eq (congrArg (· = e) (hg z).symm)) (adjEqInl2 b a s m z).symm (zero_mul _))
omit [Fintype A] in
/-- 把suppLeUniv化为和 -/
theorem mvMat.add224 (c:ℝ) (z):(detCol fun i => (a i).up c).suppLeUniv z = (detCol a).suppLeUniv z+c := by
  refine (add_zero _).trans ((Fintype.sum_option fun o => (detCol fun i => (a i).up c).wt o (z o)).trans (Eq.symm ?_))
  refine (congrArg (· + c) ((add_zero _).trans (Fintype.sum_option fun o => (detCol a).wt o (z o)))).trans ?_
  exact add_right_comm ..
/-- 线性组合，把ex化为积 -/
theorem adjEqExp (m:Matrix κ ι ℚ) (c c':ℝ) :
    (adjE s (fun k => (b k).up c) (fun i => (a i).up c') m).ex F G =
      Real.exp ((c+c')/G)*(adjE s b a m).ex F G := by
  refine Eq.trans (kronT.zXEq F G ((adjE s b a m).up (c+c'))
    (adjE s (fun k => (b k).up c) (fun i => (a i).up c') m).wt (adjE s b a m).finsuppStrictBd fun z => ?_) (kronT.exp8 F _ _)
  have key {x y x' y' w:ℝ} (h:x' = x+c) (h':y' = y+c'):x'+y'-w = x+y-w+(c+c') := by linarith
  exact (adjEqInl (fun k => (b k).up c) (fun i => (a i).up c') s m z).trans
    ((key (mvMat.add224 b c _) (mvMat.add224 a c' _)).trans
      ((kronT.add55 ..).trans (congrArg (· + (c+c')) (adjEqInl b a s m z))).symm)
/-- 由comapSm10推得adjZX -/
theorem adjZX (m:Matrix κ ι ℚ) (e:ι' ≃ ι) (f:κ' ≃ κ) :
    (adjE s b a m).ZXH (adjE s (b ∘ f) (a ∘ e) (m.submatrix f e)) := by
  refine kronT.ZXH.up (kronT.ZXH.trans ?_ (shiftUncurry (mvMat.comapSmGt b f) (mvMat.comapSmGt a e) _).evalNe) _
  rw [comapSm10 s _ _ _ _ fun g => ?_]
  · exact kronT.ZXH.reflA _
  · exact Fintype.sum_equiv (f.prodCongr (Equiv.refl A)) _ _ fun β =>
      Fintype.sum_equiv (e.prodCongr (Equiv.refl A)) _ _ fun α => rfl
/-- 由notNotTrueEq推得adjIdId2 -/
theorem adjIdId2 (m:Matrix κ ι ℚ) (e:ι' ≃ ι) (f:κ' ≃ κ) :
    (adjE s (b ∘ f) (a ∘ e) (m.submatrix f e)).ex F G = (adjE s b a m).ex F G := by
  refine kronT.notNotTrueEq F G ?_ (adjZX b a m e f)
  simpa [Function.comp_assoc] using adjZX (s := s) (b ∘ f) (a ∘ e) (m.submatrix f e) e.symm f.symm
/-- 分类时用基数控制ex -/
theorem adjBd2 (a':ι' → mvMat A) (m:Matrix κ ι ℚ) (q:Matrix ι ι' ℚ)
    (h: ∀ i i', q i i' ≠ 0 → (a' i').ZXH (a i)) (hR:0 ≤ R) (ha: ∀ i l, ‖(a i).d l‖ ≤ R) (hG:0 < G) :
    (adjE s b a' (m*q)).ex F G ≤
      (adjE s b a m).ex F G*Real.exp (Real.pi*R*Real.log (Fintype.card (ι × ι'))/G) := by
  rw [adjE, adjE, kronT.exp8, kronT.exp8, mul_assoc]
  refine mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_) (sumLeExp2 F s _ a a' q h _ hR ha hG))
    (Real.exp_pos _).le
  refine congrArg (fun k => (intE2 s (mvMat.detCol b) (mvMat.detCol a') k).ex F G) (funext₂ fun β α => ?_)
  split_ifs <;> simp [Matrix.mul_apply]
/-- 分类时用基数控制ex -/
theorem adjBd6 (b':κ' → mvMat A) (m:Matrix κ ι ℚ) (p:Matrix κ' κ ℚ)
    (h: ∀ k' k, p k' k ≠ 0 → (b' k').ZXH (b k)) (hR:0 ≤ R) (hb: ∀ k l, ‖(b k).d l‖ ≤ R) (hG:0 < G) :
    (adjE s b' a (p*m)).ex F G ≤
      (adjE s b a m).ex F G*Real.exp (Real.pi*R*Real.log (Fintype.card (κ × κ'))/G) := by
  rw [adjE, adjE, kronT.exp8, kronT.exp8, mul_assoc, addZeroCasesGt, addZeroCasesGt F G s (mvMat.detCol b)]
  refine mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_)
    (sumLeExp2 F (-s) _ b b' (fun k k' => p k' k) (fun k k' => h k' k) _ hR hb hG)) (Real.exp_pos _).le
  refine congrArg (fun k => (intE2 (-s) (mvMat.detCol a) (mvMat.detCol b') k).ex F G) (funext₂ fun α β => ?_)
  split_ifs <;> simp [Matrix.mul_apply, mul_comm]
open Classical in
/-- 把adjE化为基数 -/
private theorem adjEqSm (k:κ) (i:ι) (c:ℚ):adjE s b a (Matrix.single k i c) =
    (intE2 s ((mvMat.detCol b).comapSm (Prod.mk k)) ((mvMat.detCol a).comapSm (Prod.mk i)) fun β α =>
      c*if β = α then 1 else 0).up (-(s*Real.log (Fintype.card A))) := by
  refine congrArg (kronT.up · _) (comapSm10 s _ _ _ _ fun f => ?_).symm
  simp [Fintype.sum_prod_type, Matrix.single_apply, ite_and, eq_comm]
open Classical in
/-- 核验高斯模型中的adjE -/
theorem adjMat2 (k:κ) (i:ι) (c:ℚ):(adjE s b a (Matrix.single k i c)).ZXH (evalEqZero s (b k) (a i)) :=
  adjEqSm b a k i c ▸ ((zXGt ..).trans
    (shiftUncurry (mvMat.comapLoc b k) (mvMat.comapLoc a i) _).evalNe).up _
open Classical in
/-- 由adjEqSm推得zAdj -/
theorem zAdj (k:κ) (i:ι):(evalEqZero s (b k) (a i)).ZXH (adjE s b a (Matrix.single k i 1)) := by
  rw [adjEqSm]
  simp only [one_mul]
  exact (shiftUncurry (mvMat.locSm2 b k) (mvMat.locSm2 a i) _).evalNe.up _
/-- 用和式控制ex -/
theorem adjLeSum (hs:0 ≤ s) (m:Matrix κ ι ℚ) (hR:0 ≤ R) (hb: ∀ k l, ‖(b k).d l‖ ≤ R)
    (ha: ∀ i l, ‖(a i).d l‖ ≤ R) (hG:s+4*R ≤ G) (h0:0 < G) :
    (adjE s b a m).ex F G ≤ ∑ k, ∑ i, (evalEqZero s (b k) (a i)).ex F G := by
  classical
  have h := adjBd3 F b a hs (fun p:κ × ι => Matrix.single p.1 p.2 (m p.1 p.2)) hR hb ha hG h0
  simp only [Fintype.sum_prod_type, ← Matrix.matrix_eq_sum_single] at h
  refine h.trans (sum_le_sum fun k _ => sum_le_sum fun i _ => ?_)
  convert (adjMat2 b a k i (m k i)).sumLeCard F h0
/-- 把ex化为积 -/
theorem exp42 (t u:mvMat A) (c c':ℝ) :
    (evalEqZero s (t.up c) (u.up c')).ex F G = Real.exp ((c+c')/G)*(evalEqZero s t u).ex F G := by
  rw [evalEqZero, evalEqZero, add217, kronT.exp8, kronT.exp8, kronT.exp8, mul_left_comm]
end APF.FlatR
end
end

/- P.M92030 -/
section
open Finset Filter Topology
open scoped NNReal
noncomputable section
namespace APF.FlatR.RpowBool
variable {S C R ι ι' κ κ':Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ'] {𝒜:S → Type}
  [∀ σ, Fintype (𝒜 σ)] (F:Flat) {𝒰:Filter S} {s:ℝ}
omit [∀ σ, Fintype (𝒜 σ)] in
/-- 选取函数ρ满足Tendsto -/
theorem expBd14 {u:C → ∀ σ, mvMat (𝒜 σ)} (hu:TendstoIdealMemH 𝒰 u) (c:ι → C) :
    ∃ ρ:S → ℝ, Tendsto ρ 𝒰 (𝓝 0) ∧ (∀ σ, 0 ≤ ρ σ) ∧ ∀ σ i l, ‖(u (c i) σ).d l‖ ≤ ρ σ := by
  have h0 (σ i):0 ≤ (u (c i) σ).idealMem := Real.iSup_nonneg fun _ => norm_nonneg _
  refine ⟨fun σ => ∑ i, (u (c i) σ).idealMem, by simpa using tendsto_finsetSum univ fun i _ => hu (c i),
    fun σ => sum_nonneg fun i _ => h0 σ i, fun σ i l => ?_⟩
  exact (le_ciSup (f := fun l => ‖(u (c i) σ).d l‖) (Finite.bddAbove_range _) l).trans
    (single_le_sum (fun i _ => h0 σ i) (mem_univ i))
omit [∀ σ, Fintype (𝒜 σ)] in
/-- 选取函数ρ满足Tendsto -/
theorem tendstoBd14 {u:C → ∀ σ, mvMat (𝒜 σ)} {t:R → ∀ σ, mvMat (𝒜 σ)} (hu:TendstoIdealMemH 𝒰 u) (ht:TendstoIdealMemH 𝒰 t)
    (c:ι → C) (r:κ → R): ∃ ρ:S → ℝ, Tendsto ρ 𝒰 (𝓝 0) ∧ (∀ σ, 0 ≤ ρ σ) ∧
      (∀ σ i l, ‖(u (c i) σ).d l‖ ≤ ρ σ) ∧ ∀ σ k l, ‖(t (r k) σ).d l‖ ≤ ρ σ := by
  obtain ⟨ρ, h, h0, hρ⟩ := expBd14 hu c
  obtain ⟨ρ', h', h0Aux, hLamBd4⟩ := expBd14 ht r
  exact ⟨fun σ => ρ σ+ρ' σ, by simpa using h.add h', fun σ => add_nonneg (h0 σ) (h0Aux σ),
    fun σ i l => (hρ σ i l).trans (le_add_of_nonneg_right (h0Aux σ)),
    fun σ k l => (hLamBd4 σ k l).trans (le_add_of_nonneg_left (h0 σ))⟩
/-- 由mul推得tendstoGtExp -/
theorem tendstoGtExp {f ρ:S → ℝ} {x:ℝ} (hf:Tendsto f 𝒰 (𝓝 x)) (h:Tendsto ρ 𝒰 (𝓝 0)) (c:ℝ) :
    Tendsto (fun σ => f σ*Real.exp (Real.pi*ρ σ*c/s)) 𝒰 (𝓝 x) := by
  simpa using hf.mul (((h.const_mul Real.pi).mul_const c).div_const s).rexp
/-- 由rpow_one推得tendstoGtAdd2 -/
theorem tendstoGtAdd2 (hs:0 < s) {P:S → kronT} {x:ℝ} (hP:Tendsto (fun σ => (P σ).ex F s) 𝒰 (𝓝 x))
    {ρ:S → ℝ} (h:Tendsto ρ 𝒰 (𝓝 0)) (h0: ∀ σ, 0 ≤ ρ σ) :
    Tendsto (fun σ => (P σ).ex F (s+4*ρ σ)) 𝒰 (𝓝 x) := by
  have hG:Tendsto (fun σ => s/(s+4*ρ σ)) 𝒰 (𝓝 1) := by
    simpa [hs.ne', Pi.div_def] using
      (tendsto_const_nhds (x := s)).div ((h.const_mul 4).const_add s) (by simpa using hs.ne')
  have := hP.rpow hG (Or.inr one_pos)
  rw [Real.rpow_one] at this
  exact this.congr fun σ => (kronT.pow34 F hs (by linarith [h0 σ]) _).symm
variable (s) (u:C → ∀ σ, mvMat (𝒜 σ)) (t:R → ∀ σ, mvMat (𝒜 σ))
/-- 由adjE构造dAt -/
def dAt (b:κ → Tag R) (a:ι → Tag C) (m:Matrix κ ι ℚ) (σ:S):kronT :=
  adjE s (fun k => (t (b k).c σ).up (-(s*(b k).h))) (fun i => (u (a i).c σ).up (s*(a i).h)) m
variable (𝒰) in
/-- 定义sf3 -/
def sf3 (b:κ → Tag R) (a:ι → Tag C) (m:Matrix κ ι ℚ) (x:ℝ):Prop :=
  Tendsto (fun σ => (dAt s u t b a m σ).ex F s) 𝒰 (𝓝 x)
variable {F s u t} {b:κ → Tag R} {a:ι → Tag C} {m m':Matrix κ ι ℚ} {x y z:ℝ}
/-- 选取B控制绝对值 -/
theorem dAtLeB (hs:0 < s) (hu:TendstoIdealMemH 𝒰 u) (ht:TendstoIdealMemH 𝒰 t)
    (hb: ∀ c r, ∃ B:ℝ, ∀ᶠ σ in 𝒰, (evalEqZero s (t r σ) (u c σ)).ex F s ≤ B) (b:κ → Tag R) (a:ι → Tag C)
    (m:Matrix κ ι ℚ): ∃ B:ℝ, ∀ᶠ σ in 𝒰, |(dAt s u t b a m σ).ex F s| ≤ B := by
  choose B hB using hb
  obtain ⟨ρ, h, h0, hρ, hLamBd4⟩ := tendstoBd14 hu ht (fun i => (a i).c) fun k => (b k).c
  have h2:0 < 2*s := by linarith
  refine ⟨(∑ k, ∑ i, Real.exp ((-(s*(b k).h)+s*(a i).h)/(2*s))*B (a i).c (b k).c^(s/(2*s))) ^
    (2*s/s), ?_⟩
  filter_upwards [h.eventually_le_const (show (0:ℝ) < s/4 by linarith),
    eventually_all.2 fun k => eventually_all.2 fun i => hB (a i).c (b k).c] with σ hσ hσ'
  have hle := adjLeSum F (fun k => (t (b k).c σ).up (-(s*(b k).h)))
    (fun i => (u (a i).c σ).up (s*(a i).h)) hs.le m (h0 σ) (hLamBd4 σ) (hρ σ) (by linarith) h2
  rw [abs_of_nonneg (kronT.valNonneg16 ..), kronT.pow34 F h2 hs]
  refine Real.rpow_le_rpow (kronT.valNonneg16 ..) (hle.trans (sum_le_sum fun k _ => sum_le_sum fun i _ => ?_))
    (div_pos h2 hs).le
  rw [exp42, kronT.pow34 F hs h2]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (kronT.valNonneg16 ..) (hσ' k i) (div_pos hs h2).le)
    (Real.exp_pos _).le
omit [∀ σ, Fintype (𝒜 σ)] in
/-- 核验高斯模型中的σ -/
private theorem zX13 (e:C → ∀ σ, mvMat (𝒜 σ)) (σ:S) {c c':C} (h:c = c') {x x':ℝ} (hx:x ≤ x') :
    ((e c σ).up x).ZXH ((e c' σ).up x') :=
  h ▸ ((mvMat.Loc.reflA _).up hx).evalNe (mvMat.CramerGlobal.reflA (e c σ))
variable [𝒰.NeBot]
/-- 高斯模型中有y≤x -/
theorem sf3.scalarIm (hs:0 < s) (hu:TendstoIdealMemH 𝒰 u) {a':ι' → Tag C} {q:Matrix ι ι' ℚ}
    (hq: ∀ i i', q i i' ≠ 0 → a' i' ≤ a i) (h:sf3 F 𝒰 s u t b a m x) (h':sf3 F 𝒰 s u t b a' (m*q) y) :
    y ≤ x := by
  obtain ⟨ρ, hρ, h0, hd⟩ := expBd14 hu fun i => (a i).c
  exact le_of_tendsto_of_tendsto' h' (tendstoGtExp h hρ _) fun σ => adjBd2 F _ _ _ m q
    (fun i i' e => zX13 u σ (hq i i' e).1 (mul_le_mul_of_nonneg_left (hq i i' e).2 hs.le)) (h0 σ) (hd σ) hs
/-- 高斯模型中有y≤x -/
theorem sf3.row (hs:0 < s) (ht:TendstoIdealMemH 𝒰 t) {b':κ' → Tag R} {p:Matrix κ' κ ℚ}
    (hp: ∀ k' k, p k' k ≠ 0 → b k ≤ b' k') (h:sf3 F 𝒰 s u t b a m x) (h':sf3 F 𝒰 s u t b' a (p*m) y) :
    y ≤ x := by
  obtain ⟨ρ, hρ, h0, hd⟩ := expBd14 ht fun k => (b k).c
  exact le_of_tendsto_of_tendsto' h' (tendstoGtExp h hρ _) fun σ => adjBd6 F _ _ _ m p
    (fun k' k e => zX13 t σ (hp k' k e).1.symm (neg_le_neg (mul_le_mul_of_nonneg_left (hp k' k e).2 hs.le)))
    (h0 σ) (hd σ) hs
/-- 改写证线性组合得z≤x+y -/
theorem sf3.add (hs:0 < s) (hu:TendstoIdealMemH 𝒰 u) (ht:TendstoIdealMemH 𝒰 t) (h:sf3 F 𝒰 s u t b a m x)
    (h':sf3 F 𝒰 s u t b a m' y) (h'':sf3 F 𝒰 s u t b a (m+m') z):z ≤ x+y := by
  obtain ⟨ρ, hρ, h0, hd, hd'⟩ := tendstoBd14 hu ht (fun i => (a i).c) fun k => (b k).c
  refine le_of_tendsto_of_tendsto' (tendstoGtAdd2 F hs h'' hρ h0)
    ((tendstoGtAdd2 F hs h hρ h0).add (tendstoGtAdd2 F hs h' hρ h0)) fun σ => ?_
  have := adjBd3 F (fun k => (t (b k).c σ).up (-(s*(b k).h))) (fun i => (u (a i).c σ).up (s*(a i).h))
    hs.le (fun j:Bool => cond j m m') (h0 σ) (hd' σ) (hd σ) le_rfl (by linarith [h0 σ])
  rwa [Fintype.sum_bool, Fintype.sum_bool] at this
/-- 改写得x+y≤z -/
theorem sf3.differentialEqEval (hs:0 < s) (ρ:κ → Bool) (γ:ι → Bool) (hm: ∀ k i, m k i ≠ 0 → ρ k = γ i)
    (h:sf3 F 𝒰 s u t b a (fun k i => if ρ k = true then m k i else 0) x)
    (h':sf3 F 𝒰 s u t b a (fun k i => if ρ k = false then m k i else 0) y) (h'':sf3 F 𝒰 s u t b a m z) :
    x+y ≤ z := by
  refine le_of_tendsto_of_tendsto' (Tendsto.add h h') h'' fun σ => ?_
  have := adjBd8 F (fun k => (t (b k).c σ).up (-(s*(b k).h))) (fun i => (u (a i).c σ).up (s*(a i).h))
    m ρ γ hm hs
  rwa [Fintype.sum_bool] at this
/-- 高斯模型中有x≤y -/
theorem sf3.addLeSm (hs:0 < s) (ρ:κ → ℕ) (γ:ι → ℕ) (e:ℕ) (hm: ∀ k i, m k i ≠ 0 → e ≤ ρ k+γ i)
    (h:sf3 F 𝒰 s u t b a (fun k i => if ρ k+γ i = e then m k i else 0) x) (h':sf3 F 𝒰 s u t b a m y) :
    x ≤ y :=
  le_of_tendsto_of_tendsto' h h' fun _ => adjBd7 F _ _ m ρ γ e hm hs
/-- 清分母得y=Real.exp (c-d)*x -/
theorem sf3.shift (hs:0 < s) (c d:ℝ) (h:sf3 F 𝒰 s u t b a m x)
    (h':sf3 F 𝒰 s u t (Tag.up d ∘ b) (Tag.up c ∘ a) m y):y = Real.exp (c-d)*x := by
  refine tendsto_nhds_unique h' ((h.const_mul _).congr fun σ => ?_)
  have e:(-(s*d)+s*c)/s = c-d := by field_simp; ring
  rw [dAt, ← e, ← adjEqExp]
  simp only [dAt, mvMat.up, Function.comp, Tag.up, mul_add, neg_add, add_assoc]
open Classical in
/-- 按条件分段定义selA -/
private def selA (f:ι → ι'):Matrix ι ι' ℚ := fun i i' => if f i = i' then 1 else 0
omit [Fintype ι] [Fintype ι'] in
/-- 高斯模型中有f i=i' -/
private theorem notNotEqRightEq {f:ι → ι'} {i i'} (h:selA f i i' ≠ 0):f i = i' := not_not.1 fun e => h (ite_eq_right e)
/-- 选取r满足TagMat3 -/
theorem exTagMat (hs:0 < s) (hu:TendstoIdealMemH 𝒰 u) (ht:TendstoIdealMemH 𝒰 t)
    (N: ∀ {ι κ:Type} [Fintype ι] [Fintype κ], (κ → Tag R) → (ι → Tag C) → Matrix κ ι ℚ → ℝ≥0)
    (hN: ∀ {ι κ:Type} [Fintype ι] [Fintype κ] (b:κ → Tag R) (a:ι → Tag C) (m:Matrix κ ι ℚ),
      sf3 F 𝒰 s u t b a m (N b a m)): ∃ r:CardMono C R, TagMat3 F 𝒰 s u t r ∧ r.LocSm2 := by
  have sub {ι κ ι' κ':Type} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ'] (b:κ' → Tag R) (a:ι' → Tag C)
      (m:Matrix κ' ι' ℚ) (f:κ → κ') (e:ι → ι'):(N (b ∘ f) (a ∘ e) (m.submatrix f e):ℝ) ≤ N b a m := by
    have h:m.submatrix f e = selA f*m*(selA e).transpose := by
      classical
      ext k i
      simp [Matrix.mul_apply, selA]
    rw [h]
    exact (sf3.scalarIm hs hu (fun _ _ h => (congrArg a (notNotEqRightEq h)).le) (hN ..) (hN ..)).trans
      (sf3.row hs ht (fun _ _ h => (congrArg b (notNotEqRightEq h)).ge) (hN ..) (hN ..))
  have ext {ι κ ι' κ':Type} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ'] (b:κ' → Tag R) (a:ι' → Tag C)
      (m:Matrix κ ι ℚ) (f:κ → κ') (e:ι → ι') :
      (N b a ((selA f).transpose*m*selA e):ℝ) ≤ N (b ∘ f) (a ∘ e) m :=
    (sf3.scalarIm hs hu (fun _ _ h => (congrArg a (notNotEqRightEq h)).ge) (hN ..) (hN ..)).trans
      (sf3.row hs ht (fun _ _ h => (congrArg b (notNotEqRightEq h)).le) (hN ..) (hN ..))
  refine ⟨⟨N, fun b a => ?_, fun b a a' m q h => sf3.scalarIm hs hu h (hN ..) (hN ..),
    fun b b' a m p h => sf3.row hs ht h (hN ..) (hN ..), @fun ι ι' κ κ' _ _ _ _ b b' a a' m m' w => ?_⟩, hN,
    fun b a m c => ?_, fun b a m c => ?_⟩
  · exact NNReal.coe_injective (tendsto_nhds_unique (hN b a 0)
      (tendsto_const_nhds.congr fun _ => (adjEqZero F _ _).symm))
  · have lower:(N b a m:ℝ)+N b' a' m' ≤ N (Sum.elim b b') (Sum.elim a a') (Matrix.fromBlocks m 0 0 m') := by
      refine le_trans (add_le_add ?_ ?_) (sf3.differentialEqEval hs Sum.isLeft Sum.isLeft ?_ (hN ..) (hN ..) (hN ..))
      · exact sub (Sum.elim b b') (Sum.elim a a')
          (fun k i => if k.isLeft = true then Matrix.fromBlocks m 0 0 m' k i else 0) Sum.inl Sum.inl
      · exact sub (Sum.elim b b') (Sum.elim a a')
          (fun k i => if k.isLeft = false then Matrix.fromBlocks m 0 0 m' k i else 0) Sum.inr Sum.inr
      · rintro (k | k) (i | i) <;> simp
    have upper:(N (Sum.elim b b') (Sum.elim a a') (Matrix.fromBlocks m 0 0 m'):ℝ) ≤ N b a m+N b' a' m' := by
      have e:Matrix.fromBlocks m 0 0 m' =
          (selA (ι' := κ ⊕ κ') Sum.inl).transpose*m*selA (ι' := ι ⊕ ι') Sum.inl +
          (selA (ι' := κ ⊕ κ') Sum.inr).transpose*m'*selA (ι' := ι ⊕ ι') Sum.inr := by
        classical
        ext (k | k) (i | i) <;> simp [Matrix.mul_apply, selA]
      rw [e]
      exact (sf3.add hs hu ht (hN ..) (hN ..) (hN ..)).trans (add_le_add (ext ..) (ext ..))
    refine ⟨NNReal.coe_injective (le_antisymm upper lower), lower.trans (sf3.addLeSm hs
      (Sum.elim (fun _ => 1) fun _ => 0) (Sum.elim (fun _ => 0) fun _ => 1) 1 ?_ ?_ (hN ..))⟩
    · rintro (k | k) (i | i) <;> simp
    · refine (congrArg (sf3 F 𝒰 s u t _ _ · _) ?_).mp (hN _ _ (Matrix.fromBlocks m 0 0 m'))
      ext (k | k) (i | i) <;> simp
  · have e:Tag.up 0 ∘ b = b := funext fun k => Tag.ext rfl (add_zero _)
    simpa using sf3.shift hs c 0 (hN b a m) (e.symm ▸ hN b (Tag.up c ∘ a) m)
  · have e:Tag.up 0 ∘ a = a := funext fun k => Tag.ext rfl (add_zero _)
    simpa using sf3.shift hs 0 c (hN b a m) (e.symm ▸ hN (Tag.up c ∘ b) a m)
end APF.FlatR.RpowBool
end
end

/- P.M51933 -/
section
open Finset
noncomputable section
namespace APF.FlatR.mvMat
variable {A B ι:Type} {P:A → Type} {P':B → Type} [∀ ω, Fintype (P ω)] [∀ ω, Fintype (P' ω)]
/-- 将e.T ω x展开为求和 -/
def IdxMat (e:mvMat A) (n: ∀ ω, P ω → ∀ l, e.X l) (c: ∀ ω, P ω → ℚ):Prop :=
  ∀ ω x, e.T ω x = ∑ p, eval3 (x = n ω p)*c ω p
/-- 验证高斯模型的e.IdxMat -/
theorem IdxMat.self (e:mvMat A):e.IdxMat (fun _ y => y) e.T := fun ω x => (eval7 x (e.T ω)).symm
/-- 取algIndepAlg为Sum.rec x y -/
def algIndepAlg (e:mvMat A) (f:mvMat B) (x: ∀ l, e.X l) (y: ∀ l, f.X l): ∀ l, (e.mul f).X l := Sum.rec x y
/-- 把suppLeUniv化为和 -/
theorem add195 (e:mvMat A) (f:mvMat B) (x y):(e.mul f).suppLeUniv (algIndepAlg e f x y) = e.suppLeUniv x+f.suppLeUniv y := inl4 ..
/-- 由sum_prod_type推得mul -/
theorem IdxMat.mul {e:mvMat A} {f:mvMat B} {n c n' c'} (h:e.IdxMat (P := P) n c) (h':f.IdxMat (P := P') n' c') :
    (e.mul f).IdxMat (P := fun ω => P ω.1 × P' ω.2) (fun ω p => algIndepAlg e f (n ω.1 p.1) (n' ω.2 p.2))
      fun ω p => c ω.1 p.1*c' ω.2 p.2 := fun ω x => by
  refine (congrArg₂ (· * ·) (h _ _) (h' _ _)).trans ((sum_mul_sum ..).trans ?_)
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun p _ => sum_congr rfl fun p' _ => (mul_mul_mul_comm ..).trans (congrArg (· * _) ?_)
  refine (evalE4 _ _).symm.trans (congrArg eval3 (propext ⟨fun H => funext ?_, ?_⟩))
  · rintro (l | l)
    exacts [congrFun H.1 l, congrFun H.2 l]
  · rintro rfl
    exact ⟨rfl, rfl⟩
/-- 由sum_comm推得detCol -/
theorem IdxMat.detCol [Fintype ι] {a:ι → mvMat A} {P:ι → A → Type} [∀ i ω, Fintype (P i ω)]
    {n: ∀ i ω, P i ω → ∀ l, (a i).X l} {c: ∀ i ω, P i ω → ℚ}
    (h: ∀ i, (a i).IdxMat (P := P i) (n i) (c i)) :
    (detCol a).IdxMat (P := fun ω => P ω.1 ω.2) (fun ω p => supId a ω.1 (n ω.1 ω.2 p)) fun ω => c ω.1 ω.2 := fun ω x => by
  simp only [supE2, h ω.1 ω.2, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  simp only [mul_left_comm (eval3 (x = supId a ω.1 _)), evalE8]
/-- 逐点得e.Loc e' -/
theorem IdxMat.detLog {e e':mvMat A} {m n c} (h:e.IdxMat (P := P) m c) (h':e'.IdxMat n c)
    (hdetAux: ∀ l ω p ω' p', (∀ l', e'.d l' = e.d l → n ω p l' = n ω' p' l') → m ω p l = m ω' p' l)
    (hw: ∀ ω p, e.suppLeUniv (m ω p) ≤ e'.suppLeUniv (n ω p)):e.Loc e' := by
  let R (l:e.L) (x: ∀ l, e.X l) (x': ∀ l, e'.X l):Prop :=
    ∃ ω p, (∀ l', e'.d l' = e.d l → x' l' = n ω p l') ∧ x l = m ω p l
  have hR (x ω p):(∀ l, R l x (n ω p)) ↔ x = m ω p :=
    ⟨fun H => funext fun l => let ⟨ω', p', h₁, h₂⟩ := H l; h₂.trans (hdetAux l ω p ω' p' h₁).symm,
      fun H l => ⟨ω, p, fun _ _ => rfl, congrFun H l⟩⟩
  refine Loc.loc5 n c h' (evalSMon e.d R (fun l x₁ x₂ x₁' x₂' h₁ h₂ => propext ?_) fun _ _ => Iff.rfl)
    (fun ω x => by simp only [hR, h ω x]) fun ω x p _ hx => ?_
  · refine exists₂_congr fun ω p => and_congr (forall₂_congr fun l' hl' => ?_) ?_
    · rw [h₂ l' hl']
    · rw [h₁ l rfl]
  · obtain rfl := (hR _ _ _).1 (evalIffP.1 hx)
    exact hw ω p
end APF.FlatR.mvMat
end
end

/- P.M03255 -/
section
open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace APF.FlatR
variable {A B ι κ:Type} [Fintype A] [Fintype B] [Fintype ι] [Fintype κ] (F:Flat)
namespace mvMat
section
omit [Fintype A] in
/-- 高斯模型中有0≤e.idealMem -/
theorem valNonneg30 (e:mvMat A):0 ≤ e.idealMem := Real.iSup_nonneg fun _ => norm_nonneg _
omit [Fintype A] in
/-- 推出‖e.d l‖≤e.idealMem -/
theorem normBd6 (e:mvMat A) (l): ‖e.d l‖ ≤ e.idealMem :=
  le_ciSup (f := fun l => ‖e.d l‖) (Finite.bddAbove_range _) l
omit [Fintype A] [Fintype B] in
/-- 把idealMem化为最大值 -/
theorem max4 (e:mvMat A) (e':mvMat B):(e.mul e').idealMem = max e.idealMem e'.idealMem := by
  refine le_antisymm (Real.iSup_le ?_ (le_max_of_le_left e.valNonneg30)) (max_le ?_ ?_)
  · rintro (l | l)
    exacts [le_max_of_le_left (e.normBd6 l), le_max_of_le_right (e'.normBd6 l)]
  · exact Real.iSup_le (fun l => (e.mul e').normBd6 (.inl l)) (valNonneg30 _)
  · exact Real.iSup_le (fun l => (e.mul e').normBd6 (.inr l)) (valNonneg30 _)
/-- 用和式控制idealMem -/
theorem prodLeSum {P:Type} [Fintype P] {A:P → Type} (e: ∀ p, mvMat (A p)):(prodSubms e).idealMem ≤ ∑ p, (e p).idealMem := by
  have h0 (p):0 ≤ (e p).idealMem := Real.iSup_nonneg fun _ => norm_nonneg _
  refine Real.iSup_le (fun l => le_trans ?_ (single_le_sum (fun p _ => h0 p) (mem_univ l.1)))
    (sum_nonneg fun p _ => h0 p)
  exact le_ciSup (f := fun l' => ‖(e l.1).d l'‖) (Finite.bddAbove_range _) l.2
omit [Fintype A] in
/-- 把idealMem化为积 -/
theorem evalIffEqMul3 (e:mvMat A) {t:ℝ} (ht:0 ≤ t):(e.evalIff t).idealMem = t*e.idealMem :=
  Eq.symm ((Real.mul_iSup_of_nonneg ht _).trans (iSup_congr fun l => (norm_smul_of_nonneg ht (e.d l)).symm))
omit [Fintype A] in
/-- 推出e.matGroup.idealMem=e.idealMem -/
theorem iSupSpaceEq (e:mvMat A):e.matGroup.idealMem = e.idealMem :=
  iSup_congr fun l => show ‖rec2 (e.d l)‖ = ‖e.d l‖ by simp [rec2, EuclideanSpace.norm_eq]
omit [Fintype A] in
/-- 高斯模型中有e.ZXH e -/
theorem ZXH.reflA (e:mvMat A):e.ZXH e := Relation.ReflTransGen.refl
omit [Fintype A] in
/-- 高斯模型中有e.ZXH e'' -/
theorem ZXH.trans {e e' e'':mvMat A} (h:e.ZXH e') (h':e'.ZXH e''):e.ZXH e'' := Relation.ReflTransGen.trans h h'
omit [Fintype A] in
/-- 由同余性得e.ZXH e' -/
theorem ZXH.locSm {e e':mvMat A} (h:e'.L → e.L) (hd: ∀ l, e'.d l = e.d (h l))
    (hn: ∀ l, e.d l = 0 ∨ ∃ l', e'.d l' = e.d l) (f: ∀ l, e.X l → ℚ) (r: ∀ l, e.X (h l) → e'.X l)
    (hT: ∀ ω z, e.T ω z = (∏ l, f l (z l))*e'.T ω fun l => r l (z (h l)))
    (hw: ∀ ω z, e.T ω z ≠ 0 → e.suppLeUniv z ≤ e'.suppLeUniv fun l => r l (z (h l))):e.ZXH e' :=
  (Loc.loc10 _ (fun l _ _ hx => congrArg (r l) (hx (h l) (hd l).symm)) _
    (prodSMon _ fun l _ => ProdSort.zModIff (z := e.d l) fun _ _ _ _ hx _ => congrArg (f l) (hx l rfl)) hT hw).evalNe hn
omit [Fintype A] [Fintype B] in
/-- 构造comapSm的见证 -/
theorem ZXH.comapSm {e e':mvMat A} (h:e.ZXH e') (f:B → A):(e.comapSm f).ZXH (e'.comapSm f) :=
  h.lift (mvMat.comapSm · f) fun _ _ ho hl => ⟨ho, hl.comapSm f⟩
omit [Fintype A] in
/-- 推出(e.up c).ZXH (e'.up c') -/
theorem ZXH.up {e e':mvMat A} (h:e.ZXH e') {c c':ℝ} (hc:c ≤ c'):(e.up c).ZXH (e'.up c') :=
  (h.lift (mvMat.up · c) fun _ _ ho hl => ⟨ho, hl.up le_rfl⟩).trans (((Loc.reflA e').up hc).evalNe (CramerGlobal.reflA e'))
omit [Fintype A] [Fintype B] in
/-- 推出(e.mul f).ZXH (e'.mul f') -/
theorem ZXH.mul {e e':mvMat A} {f f':mvMat B} (h:e.ZXH e') (h':f.ZXH f'):(e.mul f).ZXH (e'.mul f') :=
  (h.lift (mvMat.mul · f) fun _ _ ho hl => ⟨ho.mul (CramerGlobal.reflA f), hl.mul (Loc.reflA f)⟩).trans
    (h'.lift e'.mul fun _ _ ho hl => ⟨(CramerGlobal.reflA e').mul ho, (Loc.reflA e').mul hl⟩)
omit [Fintype A] in
/-- 推出e.matGroup.ZXH e'.matGroup -/
theorem ZXH.matGroup {e e':mvMat A} (h:e.ZXH e'):e.matGroup.ZXH e'.matGroup :=
  h.lift mvMat.matGroup fun _ _ ho hl => ⟨fun l => (ho l).imp (fun h => (congrArg rec2 h).trans valEqZero258)
    fun ⟨l', h⟩ => ⟨l', congrArg rec2 h⟩, hl.matGroup⟩
omit [Fintype A] in
/-- 由同余性证明evalIff -/
theorem ZXH.evalIff {e e':mvMat A} (h:e.ZXH e') {t:ℝ} (ht:0 ≤ t):(e.evalIff t).ZXH (e'.evalIff t) :=
  h.lift (mvMat.evalIff · t) fun _ _ ho hl => ⟨fun l => (ho l).imp (fun h => (congrArg (t • ·) h).trans (smul_zero t))
    fun ⟨l', h⟩ => ⟨l', congrArg (t • ·) h⟩, hl.evalIff ht⟩
/-- 用hp推出e.MvPLenD -/
private theorem mulOneHp (e:mvMat A) (hd: ∀ l, e.d l = 0) (hw: ∀ x, e.suppLeUniv x = 0) (φ:(∀ l, e.X l) ≃ A)
    (hT: ∀ ω x, e.T ω x = eval3 (φ x = ω)):e.MvPLenD := by
  have hp (ω:A) (z):(sub9 A).T ω z = eval3 (z () = ω) := (eval5 1).trans (mul_one _)
  have hp' (z):(sub9 A).suppLeUniv z = 0 := (add_zero _).trans sum_const_zero
  constructor
  · exact (Loc.loc10 (e' := sub9 A) (fun x _ => φ x) (fun _ _ _ h => congrArg φ (funext fun l => h l (hd l)))
      (fun _ => 1) (sMonMem 1) (fun ω x => (hT ω x).trans ((one_mul _).trans (hp ω fun _ => φ x)).symm)
      fun _ x _ => ((hw x).trans (hp' _).symm).le).evalNe fun l => Or.inl (hd l)
  · exact (Loc.loc10 (e := sub9 A) (fun x => φ.symm (x ())) (fun l _ _ h => by rw [h () (hd l).symm])
      (fun _ => 1) (sMonMem 1) (fun ω x => by rw [hT, one_mul, φ.apply_symm_apply (x ())]; exact hp ω x)
      fun _ x _ => by rw [hw, hp']).evalNe fun _ => Or.inl rfl
/-- 推出((sub9 A).mul (sub9 B)).MvPLenD -/
theorem inlInr58:((sub9 A).mul (sub9 B)).MvPLenD := by
  refine mulOneHp _ (by rintro (l | l) <;> rfl) (fun x => (inl4 ..).trans (by simp [suppLeUniv, sub9]))
    ⟨fun x => (x (.inl ()), x (.inr ())), fun p => Sum.rec (fun _ => p.1) fun _ => p.2,
      fun x => funext (by rintro (l | l) <;> rfl), fun _ => rfl⟩ fun ω x => ?_
  refine (congrArg₂ (· * ·) (eval5 1) (eval5 1)).trans ?_
  rw [mul_one, mul_one, ← evalE4]
  exact congrArg eval3 (propext ⟨fun h => Prod.ext h.1 h.2, fun h => h ▸ ⟨rfl, rfl⟩⟩)
/-- 由mulOneHp推得prodSubmsGt2 -/
theorem prodSubmsGt2 {P:Type} [Fintype P] [DecidableEq P] (A:P → Type) [∀ p, Fintype (A p)] :
    (prodSubms fun p => sub9 (A p)).MvPLenD := by
  refine mulOneHp _ (fun _ => rfl) (fun x => (prodEqSum ..).trans (by simp [suppLeUniv, sub9]))
    ⟨fun x p => x ⟨p, ()⟩, fun ω l => ω l.1, fun _ => rfl, fun _ => rfl⟩ fun ω x => ?_
  refine (prod_congr rfl fun p _ => (eval5 1).trans (mul_one _)).trans ((eval16 _).symm.trans ?_)
  exact congrArg eval3 (propext funext_iff.symm)
/-- 推出(sub9 A).matGroup.MvPLenD -/
theorem addZeroZero:(sub9 A).matGroup.MvPLenD :=
  mulOneHp _ (fun _ => valEqZero258) (fun _ => (add_zero _).trans sum_const_zero) (Equiv.funUnique Unit A)
    fun _ _ => (eval5 1).trans (mul_one _)
/-- 化简得((sub9 A).evalIff t).MvPLenD -/
theorem evalIff14 (t:ℝ):((sub9 A).evalIff t).MvPLenD :=
  mulOneHp _ (fun _ => smul_zero t) (fun _ => (evalIffEqMul5 ..).trans (by simp [suppLeUniv, sub9]))
    (Equiv.funUnique Unit A) fun _ _ => (eval5 1).trans (mul_one _)
end
end mvMat
/-- 核验高斯模型中的evalEqZero -/
theorem mat132 {s:ℝ} {t t' u u':mvMat A} (h:t.ZXH t') (h':u.ZXH u'):(evalEqZero s t u).ZXH (evalEqZero s t' u') :=
  (zX4 h h' _).up _
/-- 验证matComapSm -/
theorem matComapSm {s:ℝ} {b b':κ → mvMat A} {a a':ι → mvMat A} (h: ∀ k, (b k).ZXH (b' k))
    (h': ∀ i, (a i).ZXH (a' i)) (m:Matrix κ ι ℚ):(adjE s b a m).ZXH (adjE s b' a' m) :=
  (zX4 (mvMat.relationGen h) (mvMat.relationGen h') _).up _
/-- 由card_congr推得comapSm15 -/
theorem comapSm15 (e:B ≃ A) (s G:ℝ) (b:κ → mvMat A) (a:ι → mvMat A) (m:Matrix κ ι ℚ) :
    (adjE s (fun k => (b k).comapSm e) (fun i => (a i).comapSm e) m).ex F G = (adjE s b a m).ex F G := by
  classical
  refine congrArg (kronT.ex F G) (congrArg₂ kronT.up ?_ (by rw [Fintype.card_congr e]))
  refine comapSm10 s (mvMat.detCol b) (mvMat.detCol a) (Prod.map id e) (Prod.map id e) fun f => ?_
  refine Fintype.sum_equiv ((Equiv.refl κ).prodCongr e) _ _ fun β =>
    Fintype.sum_equiv ((Equiv.refl ι).prodCongr e) _ _ fun α => ?_
  exact congrArg (· * _) (if_congr e.injective.eq_iff.symm rfl rfl)
/-- 由notNotTrueEq推得adjIdId -/
theorem adjIdId (s G:ℝ) (t u:mvMat A) :
    (adjE s (fun _:Unit => t) (fun _:Unit => u) 1).ex F G = (evalEqZero s t u).ex F G := by
  refine kronT.notNotTrueEq F G ?_ ?_
  · convert adjMat2 (s := s) (fun _:Unit => t) (fun _:Unit => u) () () 1
    ext
    simp
  · convert zAdj (s := s) (fun _:Unit => t) (fun _:Unit => u) () ()
    ext
    simp
/-- 化简证ex为一 -/
theorem one13 [Nonempty A] {s:ℝ} (hs:0 ≤ s) (G:ℝ) :
    (evalEqZero s (mvMat.sub9 A) (mvMat.sub9 A)).ex F G = 1 := by
  classical
  let y:Unit ⊕ Unit → EuPl := Sum.elim (fun _ => 0 + !₂[0, s]) fun _ => 0
  have hT (c c':A): ∑ β, ∑ α, (if β = α then (1:ℚ) else 0)*(if c = β then 1 else 0)*(if c' = α then 1 else 0) =
      if c = c' then 1 else 0 := by simp [eq_comm]
  have hU (z:Unit ⊕ Unit → A):(kronT.mvPE A y).T z = if z (.inl ()) = z (.inr ()) then 1 else 0 := by
    refine if_congr ⟨fun h => h _ _, fun h => ?_⟩ rfl rfl
    rintro (l | l) (l' | l')
    exacts [rfl, h, h.symm, rfl]
  have hw (z):(kronT.mvPE A y).suppLeUniv z = 0 := (add_zero _).trans sum_const_zero
  have hw' (k z):(intE2 s (mvMat.sub9 A) (mvMat.sub9 A) k).suppLeUniv z = 0 :=
    (inl5 ..).trans (by simp [mvMat.suppLeUniv, mvMat.sub9])
  have h0:(kronT.mvPE A y).T ≠ 0 := fun h =>
    one_ne_zero (((hU _).trans (ite_eq_left rfl)).symm.trans (congrFun h fun _ => Classical.arbitrary A))
  have hV:Flat.Vleft y = s := by
    rw [vleft2 y ![!₂[0, s], 0] (by simp [y]), vleftEqDist]
    simp [EuclideanSpace.norm_eq, Real.sqrt_sq hs]
  rw [evalEqZero, kronT.exp8, kronT.notNotTrueEq F G (b := kronT.mvPE A y), kronT.ex, ite_eq_right h0, kronT.zEqVleft, hV, ← Real.exp_add,
    neg_div, neg_add_cancel, Real.exp_zero]
  · refine kronT.ZXH.locSm id (fun _ => rfl) (fun _ _ => 1) (Sum.rec (fun _ => id) fun _ => id) (fun z => ?_)
      fun z _ => ((hw' _ z).trans (hw _).symm).le
    rw [prod_const_one, one_mul]
    exact Eq.symm ((hU _).trans (hT _ _).symm)
  · refine kronT.ZXH.locSm id (fun _ => rfl) (fun _ _ => 1) (Sum.rec (fun _ => id) fun _ => id) (fun z => ?_)
      fun z _ => ((hw z).trans (hw' _ _).symm).le
    rw [prod_const_one, one_mul]
    exact (hU _).trans (hT _ _).symm
/-- 由hy推得evalIffId3 -/
theorem evalIffId3 (hF:F.IsPoslyHomog) {t:ℝ} (ht:0 < t) (s G:ℝ) (b:κ → mvMat A) (a:ι → mvMat A)
    (m:Matrix κ ι ℚ):(adjE (t*s) (fun k => (b k).evalIff t) (fun i => (a i).evalIff t) m).ex F (t*G) =
      (adjE s b a m).ex F G := by
  refine Eq.trans (congrArg (kronT.ex F (t*G)) ?_) (kronT.evalIffE4 F hF (adjE s b a m) ht)
  have h {y y' w w' c c'} (hy:y = y') (hw:w = w') (hc:c = c') :
      (adjE s b a m).leftInvSourceEq y w c = (adjE s b a m).leftInvSourceEq y' w' c' := by rw [hy, hw, hc]
  refine h (funext ?_) (funext ?_) ?_
  · have e:(!₂[0, t*s]:EuPl) = t • !₂[0, s] := by
      ext i
      fin_cases i <;> simp
    rintro ((_ | l) | (_ | l))
    · exact (congrArg₂ (· + ·) (smul_zero t).symm e).trans (smul_add ..).symm
    · exact (congrArg _ e).trans (smul_add ..).symm
    · exact (smul_zero t).symm
    · rfl
  · rintro ((_ | l) | (_ | l))
    · rfl
    · exact funext fun o => o.rec (mul_zero t).symm fun _ => rfl
    · rfl
    · exact funext fun o => o.rec (mul_zero t).symm fun _ => rfl
  · change 0+0 + -(t*s*_) = t*(0+0 + -(s*_))
    ring
omit [Fintype A] in
/-- 把matGroup化为mvMat.detCol -/
private theorem exactsFlatGt (a:ι → mvMat A):(mvMat.detCol a).matGroup = mvMat.detCol fun i => (a i).matGroup := by
  simp only [mvMat.matGroup, mvMat.detCol]
  congr 1
  funext o
  cases o
  exacts [mvMat.valEqZero258, rfl]
/-- 由funext₂推得transposeE -/
theorem transposeE {F F':Flat} (h:ExpMul F F') (s G:ℝ) (b:κ → mvMat A) (a:ι → mvMat A)
    (m:Matrix κ ι ℚ):(adjE s b a m).ex F' G =
      (adjE s (fun i => (a i).matGroup) (fun k => (b k).matGroup) m.transpose).ex F G := by
  classical
  rw [adjE, adjE, kronT.exp8, kronT.exp8, kronT.reflGenEq h, finCommEq, addZeroCasesGt, neg_neg, exactsFlatGt, exactsFlatGt]
  congr 3
  exact funext₂ fun α β => if_congr eq_comm rfl rfl
/-- 用和式控制ex -/
theorem sumBd51 {s R G:ℝ} (hs:0 ≤ s) (b:κ → mvMat A) (a:ι → mvMat A) (m:Matrix κ ι ℚ)
    (hb: ∀ k, (b k).idealMem ≤ R) (ha: ∀ i, (a i).idealMem ≤ R) (hR:0 ≤ R) (hG:s+4*R ≤ G) (h0:0 < G) :
    (adjE s b a m).ex F G ≤ ∑ k, ∑ i, (evalEqZero s (b k) (a i)).ex F G :=
  adjLeSum F b a hs m hR (fun k l => ((b k).normBd6 l).trans (hb k))
    (fun i l => ((a i).normBd6 l).trans (ha i)) hG h0
variable {S C R:Type} {𝒜:S → Type} [∀ σ, Fintype (𝒜 σ)]
/-- 选取r满足TagMat3 -/
theorem exDataAtToNNReal (𝒰:Ultrafilter S) {s:ℝ} (hs:0 < s) (u:C → ∀ σ, mvMat (𝒜 σ)) (t:R → ∀ σ, mvMat (𝒜 σ))
    (hu:TendstoIdealMemH (𝒰:Filter S) u) (ht:TendstoIdealMemH (𝒰:Filter S) t)
    (hb: ∀ c r, ∃ B:ℝ, ∀ᶠ σ in (𝒰:Filter S), (evalEqZero s (t r σ) (u c σ)).ex F s ≤ B) :
    ∃ r:CardMono C R, TagMat3 F 𝒰 s u t r ∧ r.LocSm2 := by
  refine RpowBool.exTagMat hs hu ht (fun b a m => (ultralimit 𝒰 fun σ => (RpowBool.dAt s u t b a m σ).ex F s).toNNReal)
    fun b a m => ?_
  obtain ⟨B, hB⟩ := RpowBool.dAtLeB hs hu ht hb b a m
  have h := tendstoTendstoGt 𝒰 hB
  rwa [Real.coe_toNNReal _ (ge_of_tendsto' h fun _ => kronT.valNonneg16 ..)]
/-- 由adjIdId推得ackMem -/
theorem TagMat3.ackMem {𝒰:Filter S} {s:ℝ} {u:C → ∀ σ, mvMat (𝒜 σ)} {t:R → ∀ σ, mvMat (𝒜 σ)} {r:CardMono C R}
    (h:TagMat3 F 𝒰 s u t r) (c:C) (k:R) :
    Tendsto (fun σ => (evalEqZero s (t k σ) (u c σ)).ex F s) 𝒰 (𝓝 (r.ackMem ⟨k, 0⟩ ⟨c, 0⟩)) :=
  (h (fun _:Unit => ⟨k, 0⟩) (fun _:Unit => ⟨c, 0⟩) 1).congr fun σ => by simp [adjIdId, exp42]
/-- 推出TagMat3 F 𝒰 s u' t' r -/
theorem TagMat3.congr {𝒰:Filter S} {s:ℝ} (hs:0 < s) {u u':C → ∀ σ, mvMat (𝒜 σ)} {t t':R → ∀ σ, mvMat (𝒜 σ)}
    {r:CardMono C R} (h:TagMat3 F 𝒰 s u t r) (hu: ∀ c, ∀ᶠ σ in 𝒰, (u c σ).Eqv (u' c σ))
    (ht: ∀ k, ∀ᶠ σ in 𝒰, (t k σ).Eqv (t' k σ)):TagMat3 F 𝒰 s u' t' r := by
  have _ := hs
  intro ι κ _ _ b a m
  refine (h b a m).congr' ?_
  filter_upwards [eventually_all.2 fun i => hu (a i).c, eventually_all.2 fun k => ht (b k).c] with σ hσ hσ'
  exact kronT.notNotTrueEq F s (matComapSm (fun k => (hσ' k).1.up le_rfl) (fun i => (hσ i).1.up le_rfl) m)
    (matComapSm (fun k => (hσ' k).2.up le_rfl) (fun i => (hσ i).2.up le_rfl) m)
/-- 以Tag.map f为首项构造tagA -/
def Tag.tagA {C C':Type} (f:C → C'):Tag C →o Tag C' := ⟨Tag.map f, fun _ _ h => ⟨congrArg f h.1, h.2⟩⟩
/-- 高斯模型中传递TagMat3条件 -/
theorem TagMat3.pull {𝒰:Filter S} {s:ℝ} {u:C → ∀ σ, mvMat (𝒜 σ)} {t:R → ∀ σ, mvMat (𝒜 σ)} {r:CardMono C R}
    (h:TagMat3 F 𝒰 s u t r) {C' R':Type} (f:C' → C) (g:R' → R) :
    TagMat3 F 𝒰 s (u ∘ f) (t ∘ g) (r.pull (Tag.tagA f) (Tag.tagA g)) :=
  fun b a m => h (Tag.map g ∘ b) (Tag.map f ∘ a) m
/-- 由同余性传递TagMat3条件 -/
theorem TagMat3.matGroup {F F':Flat} (hm:ExpMul F F') {𝒰:Filter S} {s:ℝ} {u:C → ∀ σ, mvMat (𝒜 σ)}
    {t:R → ∀ σ, mvMat (𝒜 σ)} {r:CardMono C R} (h:TagMat3 F 𝒰 s u t r) :
    TagMat3 F' 𝒰 s (fun k σ => (t k σ).matGroup) (fun c σ => (u c σ).matGroup) r.matGroup := by
  intro ι κ _ _ b a m
  rw [PreTag.tagE]
  refine (h (Tag.exAlgClos ∘ a) (Tag.exAlgClos ∘ b) m.transpose).congr fun σ => ?_
  rw [transposeE hm]
  have hup (e : mvMat (𝒜 σ)) (c : ℝ) : (e.matGroup.up c).matGroup = e.up c :=
    mvMat.eId4 (e.up c)
  simp only [hup, Function.comp, Tag.exAlgClos, mul_neg, neg_neg]
end APF.FlatR
end
end

/- P.M62067 -/
section
open Finset
noncomputable section
namespace APF.FlatR.ProdOnePropext
variable {A B A' B' P:Type} [Fintype A] [Fintype B] [Fintype A'] [Fintype B'] [Fintype P] (F:Flat) (s G:ℝ)
/-- 逐项，把T化为积 -/
private theorem mulEqInl2 (t:mvMat B) (u:mvMat A) (t':mvMat B') (u':mvMat A') (k:B → A → ℚ) (k':B' → A' → ℚ)
    (z):(intE2 s (t.mul t') (u.mul u') fun β α => k β.1 α.1*k' β.2 α.2).T z =
      (∑ β, ∑ α, k β α*t.T β (fun l => z (.inl (.inl l)))*u.T α fun l => z (.inr (.inl l))) *
        ∑ β, ∑ α, k' β α*t'.T β (fun l => z (.inl (.inr l)))*u'.T α fun l => z (.inr (.inr l)) := by
  refine Eq.symm ((sum_mul_sum ..).trans ((Fintype.sum_prod_type' _).symm.trans (sum_congr rfl fun β _ => ?_)))
  refine (sum_mul_sum ..).trans ((Fintype.sum_prod_type' _).symm.trans (sum_congr rfl fun α _ => ?_))
  exact (mul_mul_mul_comm ..).trans (congrArg (· * _) (mul_mul_mul_comm ..))
/-- 把suppLeUniv化为和 -/
private theorem inl114 (t:mvMat B) (u:mvMat A) (t':mvMat B') (u':mvMat A') (K) (z) :
    (intE2 s (t.mul t') (u.mul u') K).suppLeUniv z =
      (t.suppLeUniv (fun l => z (.inl (.inl l)))+u.suppLeUniv fun l => z (.inr (.inl l))) +
        (t'.suppLeUniv (fun l => z (.inl (.inr l)))+u'.suppLeUniv fun l => z (.inr (.inr l))) :=
  (inl5 ..).trans ((congrArg₂ (· + ·) (mvMat.inl4 ..) (mvMat.inl4 ..)).trans (add_add_add_comm ..))
/-- 把suppLeUniv化为和 -/
private theorem inl102 (t:mvMat B) (u:mvMat A) (t':mvMat B') (u':mvMat A') (k k') (z) :
    ((intE2 s t u k).mul (intE2 s t' u' k')).suppLeUniv z =
      (t.suppLeUniv (fun l => z (.inl (.inl l)))+u.suppLeUniv fun l => z (.inl (.inr l))) +
        (t'.suppLeUniv (fun l => z (.inr (.inl l)))+u'.suppLeUniv fun l => z (.inr (.inr l))) :=
  (IteNeRightIffFlat.inl4 ..).trans (congrArg₂ (· + ·) (inl5 ..) (inl5 ..))
/-- 按定义，把ex化为积 -/
theorem mul289 (t:mvMat B) (u:mvMat A) (t':mvMat B') (u':mvMat A') (k:B → A → ℚ) (k':B' → A' → ℚ) :
    (intE2 s (t.mul t') (u.mul u') fun β α => k β.1 α.1*k' β.2 α.2).ex F G =
      (intE2 s t u k).ex F G*(intE2 s t' u' k').ex F G := by
  rw [← kronT.mul46]
  refine kronT.notNotTrueEq F G ?_ ?_
  · refine kronT.ZXH.locSm (Sum.elim (Sum.map .inl .inl) (Sum.map .inr .inr)) ?_ (fun _ _ => 1)
      (fun | .inl (.inl _) => id | .inl (.inr _) => id | .inr (.inl _) => id | .inr (.inr _) => id)
      (fun z => ?_) fun z _ => ?_
    · rintro ((l | l) | (l | l)) <;> rfl
    · rw [prod_const_one, one_mul]
      exact mulEqInl2 s t u t' u' k k' z
    · rw [inl114, inl102]
      rfl
  · refine kronT.ZXH.locSm (Sum.elim (Sum.map .inl .inl) (Sum.map .inr .inr)) ?_ (fun _ _ => 1)
      (fun | .inl (.inl _) => id | .inl (.inr _) => id | .inr (.inl _) => id | .inr (.inr _) => id)
      (fun z => ?_) fun z _ => ?_
    · rintro ((l | l) | (l | l)) <;> rfl
    · rw [prod_const_one, one_mul]
      exact Eq.symm ((mulEqInl2 ..).trans rfl)
    · rw [inl114, inl102]
      rfl
/-- 证明exp保持乘法 -/
theorem exp49 [Nonempty A] [Nonempty B]:Real.exp (-(s*Real.log (Fintype.card (A × B)))/G) =
    Real.exp (-(s*Real.log (Fintype.card A))/G)*Real.exp (-(s*Real.log (Fintype.card B))/G) := by
  rw [Fintype.card_prod, Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
    (Nat.cast_ne_zero.2 Fintype.card_ne_zero), mul_add, neg_add, add_div, Real.exp_add]
/-- 逐点得(evalEqZero s t u).ex F G=0 -/
theorem valEqZero690 [IsEmpty A] (t u:mvMat A):(evalEqZero s t u).ex F G = 0 :=
  kronT.valEqZero84 F G (funext fun _ => Fintype.sum_empty _)
/-- 按定义，把evalEqZero化为基数 -/
theorem withLpE (t u:mvMat A) :
    evalEqZero s t u = (intE2 s t u fun β α => eval3 (β = α)).up (-(s*Real.log (Fintype.card A))) := rfl
/-- 把adjE化为基数 -/
theorem adjEqEval {ι κ:Type} [Fintype ι] [Fintype κ] (b:κ → mvMat A) (a:ι → mvMat A) (m:Matrix κ ι ℚ) :
    adjE s b a m = (intE2 s (mvMat.detCol b) (mvMat.detCol a) fun β α => eval3 (β.2 = α.2)*m β.1 α.1).up
      (-(s*Real.log (Fintype.card A))) :=
  congrArg (fun k => (intE2 s (mvMat.detCol b) (mvMat.detCol a) k).up _) (funext₂ fun _ _ => eval5 _)
/-- 把ex化为积 -/
theorem mul69 (t u:mvMat A) (t' u':mvMat B) :
    (evalEqZero s (t.mul t') (u.mul u')).ex F G = (evalEqZero s t u).ex F G*(evalEqZero s t' u').ex F G := by
  rcases isEmpty_or_nonempty A with hA | hA
  · rw [valEqZero690, valEqZero690, zero_mul]
  rcases isEmpty_or_nonempty B with hB | hB
  · rw [valEqZero690, valEqZero690 F s G t', mul_zero]
  simp only [withLpE, kronT.exp8, exp49, Prod.ext_iff, evalE4]
  rw [mul289 F s G t u t' u' (fun β α => eval3 (β = α)) fun β α => eval3 (β = α), mul_mul_mul_comm]
/-- 逐点，将ex展开为连乘 -/
theorem prodEqProd2 (Y:P → kronT):(IteNeRightIffFlat.prodSubms Y).ex F G = ∏ p, (Y p).ex F G := by
  by_cases h: ∀ p, (Y p).T ≠ 0
  · simp only [kronT.exp20 F G (IteNeRightIffFlat.prodSubmsNeZero h), kronT.exp20 F G (h _), IteNeRightIffFlat.prodEqSum2 F Y h, sum_div,
      Real.exp_sum]
  · obtain ⟨p, hp⟩ := not_forall.1 h
    rw [prod_eq_zero (mem_univ p) (kronT.valEqZero84 F G (not_not.1 hp))]
    exact kronT.valEqZero84 F G (funext fun z => prod_eq_zero (mem_univ p) (congrFun (not_not.1 hp) _))
variable [DecidableEq P] {𝒜 ℬ:P → Type} [∀ p, Fintype (𝒜 p)] [∀ p, Fintype (ℬ p)]
  (t: ∀ p, mvMat (ℬ p)) (u: ∀ p, mvMat (𝒜 p)) (k: ∀ p, ℬ p → 𝒜 p → ℚ)
/-- 逐项，将T展开为连乘 -/
private theorem prodSubmsEqInl (z):(intE2 s (mvMat.prodSubms t) (mvMat.prodSubms u) fun β α => ∏ p, k p (β p) (α p)).T z =
    ∏ p, ∑ β, ∑ α, k p β α*(t p).T β (fun l => z (.inl ⟨p, l⟩))*(u p).T α fun l => z (.inr ⟨p, l⟩) := by
  refine Eq.symm ((Fintype.prod_sum _).trans (sum_congr rfl fun β _ => (Fintype.prod_sum _).trans
    (sum_congr rfl fun α _ => ?_)))
  exact prod_mul_distrib.trans (congrArg (· * _) prod_mul_distrib)
/-- 将suppLeUniv展开为求和 -/
private theorem prodEqInl3 (K) (z):(intE2 s (mvMat.prodSubms t) (mvMat.prodSubms u) K).suppLeUniv z =
    ∑ p, ((t p).suppLeUniv (fun l => z (.inl ⟨p, l⟩))+(u p).suppLeUniv fun l => z (.inr ⟨p, l⟩)) :=
  (inl5 ..).trans ((congrArg₂ (· + ·) (mvMat.prodEqSum ..) (mvMat.prodEqSum ..)).trans sum_add_distrib.symm)
omit [DecidableEq P] in
/-- 逐项，将suppLeUniv展开为求和 -/
private theorem prodEqInl2 (z):(IteNeRightIffFlat.prodSubms fun p => intE2 s (t p) (u p) (k p)).suppLeUniv z =
    ∑ p, ((t p).suppLeUniv (fun l => z ⟨p, .inl l⟩)+(u p).suppLeUniv fun l => z ⟨p, .inr l⟩) :=
  (IteNeRightIffFlat.prodEqSum ..).trans (sum_congr rfl fun _ _ => inl5 ..)
/-- 按定义，将ex展开为连乘 -/
theorem prodEqProd3:(intE2 s (mvMat.prodSubms t) (mvMat.prodSubms u) fun β α => ∏ p, k p (β p) (α p)).ex F G =
    ∏ p, (intE2 s (t p) (u p) (k p)).ex F G := by
  rw [← prodEqProd2]
  refine kronT.notNotTrueEq F G ?_ ?_
  · refine kronT.ZXH.locSm (fun | ⟨p, .inl l⟩ => .inl ⟨p, l⟩ | ⟨p, .inr l⟩ => .inr ⟨p, l⟩) ?_ (fun _ _ => 1)
      (fun | ⟨_, .inl _⟩ => id | ⟨_, .inr _⟩ => id) (fun z => ?_) fun z _ => ?_
    · rintro ⟨p, l | l⟩ <;> rfl
    · rw [prod_const_one, one_mul]
      exact prodSubmsEqInl s t u k z
    · rw [prodEqInl3, prodEqInl2]
      rfl
  · refine kronT.ZXH.locSm (fun | .inl ⟨p, l⟩ => ⟨p, .inl l⟩ | .inr ⟨p, l⟩ => ⟨p, .inr l⟩) ?_ (fun _ _ => 1)
      (fun | .inl ⟨_, _⟩ => id | .inr ⟨_, _⟩ => id) (fun z => ?_) fun z _ => ?_
    · rintro (l | l) <;> rfl
    · rw [prod_const_one, one_mul]
      exact Eq.symm ((prodSubmsEqInl ..).trans rfl)
    · rw [prodEqInl3, prodEqInl2]
      rfl
/-- 将Real.exp展开为连乘 -/
theorem exp56 (h: ∀ p, Nonempty (𝒜 p)):Real.exp (-(s*Real.log (Fintype.card (∀ p, 𝒜 p)))/G) =
    ∏ p, Real.exp (-(s*Real.log (Fintype.card (𝒜 p)))/G) := by
  rw [Fintype.card_pi, Nat.cast_prod, Real.log_prod fun _ _ => Nat.cast_ne_zero.2 Fintype.card_ne_zero, mul_sum,
    ← sum_neg_distrib, sum_div, Real.exp_sum]
/-- 分类，将ex展开为连乘 -/
theorem prodEqProd (t u: ∀ p, mvMat (𝒜 p)) :
    (evalEqZero s (mvMat.prodSubms t) (mvMat.prodSubms u)).ex F G = ∏ p, (evalEqZero s (t p) (u p)).ex F G := by
  by_cases h: ∀ p, Nonempty (𝒜 p)
  · simp only [withLpE, kronT.exp8, exp56 s G h, funext_iff, eval16, prod_mul_distrib]
    rw [prodEqProd3 F s G t u fun _ β α => eval3 (β = α)]
  · obtain ⟨p, hp⟩ := not_forall.1 h
    have := not_nonempty_iff.1 hp
    have:IsEmpty (∀ p, 𝒜 p) := ⟨fun ω => this.elim (ω p)⟩
    rw [valEqZero690, prod_eq_zero (mem_univ p) (valEqZero690 ..)]
end APF.FlatR.ProdOnePropext
end
end

/- P.M85612 -/
section
open Finset
noncomputable section
namespace APF.FlatR.ProdOnePropext
open mvMat
variable {A B ι:Type} [Fintype ι] {c:ι → mvMat A} {e:mvMat (ι × A)}
/-- 逐点得e.Loc (detCol c) -/
theorem loc47 (n: ∀ i, (∀ l, (c i).X l) → ∀ l, e.X l)
    (hT: ∀ ω x, e.T ω x = ∑ y, eval3 (x = n ω.1 y)*(c ω.1).T ω.2 y) (hw: ∀ i y, e.suppLeUniv (n i y) ≤ (c i).suppLeUniv y)
    (g:(Σ i, (c i).L) → e.L) (hd: ∀ q, e.d (g q) = (c q.1).d q.2) (r: ∀ q, (c q.1).X q.2 → e.X (g q))
    (hr: ∀ i y l, n i y (g ⟨i, l⟩) = r ⟨i, l⟩ (y l)) (fromBlocksE: ∀ l, ι → e.X l)
    (hbl: ∀ l, e.d l = 0 ∨ ∀ i j, fromBlocksE l i = fromBlocksE l j) (hn: ∀ i y l, (∀ l', g ⟨i, l'⟩ ≠ l) → n i y l = fromBlocksE l i) :
    e.Loc (detCol c) := by
  refine Loc.loc28 n hT hw (J := (Σ i, (c i).L) ⊕ e.L) (Sum.elim (fun q => e.d (g q)) e.d)
    (Sum.elim (fun q x x' => ∀ v, x' (some q) = some v → x (g q) = r q v)
      fun l x x' => (∀ q, g q = l → x' (some q) = none) → x l = fromBlocksE l (x' none)) ?_
    fun i y x => ⟨fun h => funext fun l => ?_, ?_⟩
  · rintro (q | l) x₁ x₂ x₁' x₂' h h'
    · exact congrArg₂ (fun (a:e.X (g q)) (o:Option _) => ∀ v, o = some v → a = r q v) (h (g q) rfl)
        (h' (some q) (hd q).symm)
    · refine congrArg₂ (· → ·) (forall_congr fun q => propext (imp_congr_right fun hq => ?_))
        (congrArg₂ (· = ·) (h l rfl) ?_)
      · rw [h' (some q) ((hd q).symm.trans (congrArg e.d hq))]
      · exact (hbl l).elim (fun h0 => congrArg (fromBlocksE l) (h' none h0.symm)) fun hb => hb _ _
  · by_cases hl: ∃ l', g ⟨i, l'⟩ = l
    · obtain ⟨l', rfl⟩ := hl
      exact (h (.inl ⟨i, l'⟩) _ (sup4 y l')).trans (hr i y l').symm
    · refine (h (.inr l) fun ⟨j, l'⟩ hq => supEqNone y ?_ l').trans (hn i y l (not_exists.1 hl)).symm
      rintro rfl
      exact hl ⟨l', hq⟩
  · rintro rfl (⟨j, l⟩ | l)
    · intro v hvAux
      by_cases hj:j = i
      · subst hj
        obtain rfl:y l = v := Option.some.inj ((sup4 y l).symm.trans hvAux)
        exact hr j y l
      · cases (supEqNone y hj l).symm.trans hvAux
    · intro h
      exact hn i y l fun l' hl => by cases (sup4 y l').symm.trans (h ⟨i, l'⟩ hl)
/-- 化简得(detCol c).Loc e -/
theorem loc27 (n: ∀ i, (∀ l, (c i).X l) → ∀ l, e.X l)
    (hT: ∀ ω x, e.T ω x = ∑ y, eval3 (x = n ω.1 y)*(c ω.1).T ω.2 y) (hw: ∀ i y, (c i).suppLeUniv y ≤ e.suppLeUniv (n i y))
    (φ:(∀ l, e.X l) → ∀ o, (detCol c).X o)
    (hφ: ∀ o x x', (∀ l, e.d l = (detCol c).d o → x l = x' l) → φ x o = φ x' o)
    (hn: ∀ i y, φ (n i y) = supId c i y):(detCol c).Loc e := by
  refine Loc.loc5 (fun ω => n ω.1) (fun ω => (c ω.1).T ω.2) hT
    (evalSMon (detCol c).d (fun o x x' => x o = φ x' o) (fun o _ _ x x' h h' => ?_) fun _ _ => funext_iff)
    (fun ω x => by simp only [hn, supE2]) fun ω x y _ h => ?_
  · simp only [hφ o x x' h', h o rfl]
  · obtain rfl := (evalIffP.1 h).trans (hn _ _)
    exact (supE3 y).trans_le (hw _ y)
/-- 由loc27推得locLab -/
theorem locLab (n: ∀ i, (∀ l, (c i).X l) → ∀ l, e.X l)
    (hT: ∀ ω x, e.T ω x = ∑ y, eval3 (x = n ω.1 y)*(c ω.1).T ω.2 y) (hw: ∀ i y, (c i).suppLeUniv y ≤ e.suppLeUniv (n i y))
    (g:(Σ i, (c i).L) → e.L) (hd: ∀ q, e.d (g q) = (c q.1).d q.2) (ρ: ∀ q, e.X (g q) → Option ((c q.1).X q.2))
    (hρ: ∀ i y l, ρ ⟨i, l⟩ (n i y (g ⟨i, l⟩)) = some (y l)) {l₀:e.L} (h₀:e.d l₀ = 0) :
    (detCol c).Loc (e.lab id Prod.fst e.d) := by
  classical
  refine loc27 (e := e.lab id Prod.fst e.d) (fun i y => Sum.rec (n i y) fun _ => i) (fun ω x => ?_)
    (fun i y => (hw i y).trans (labEqInl e id Prod.fst e.d (Sum.rec (n i y) fun _ => i)).ge)
    (fun x => Option.rec (x (.inr l₀)) fun q => if x (.inr (g q)) = q.1 then ρ q (x (.inl (g q))) else none)
    ?_ fun i y => (iffSup _).2 ⟨rfl, fun j l hj => ite_eq_right hj.symm,
      fun l => (ite_eq_left rfl).trans (hρ i y l)⟩
  · refine (congrArg _ (hT ..)).trans ((mul_sum ..).trans (sum_congr rfl fun y _ => (mul_assoc ..).symm.trans ?_))
    refine congrArg (· * _) ((evalE4 _ _).symm.trans (congrArg eval3 (propext ⟨fun h => funext ?_, ?_⟩)))
    · rintro (l | l)
      exacts [congrFun h.2 l, h.1 l]
    · rintro rfl
      exact ⟨fun _ => rfl, rfl⟩
  · rintro (_ | q) x x' h
    · exact h (.inr l₀) h₀
    · exact congrArg₂ (fun (i:ι) (v:e.X (g q)) => if i = q.1 then ρ q v else none) (h (.inr (g q)) (hd q))
        (h (.inl (g q)) (hd q))
/-- 由loc10推得labGtLoc2 -/
theorem labGtLoc2 (idx:(∀ l, e.X l) → ι) (hi: ∀ x x', (∀ l, e.d l = 0 → x l = x' l) → idx x = idx x')
    (h: ∀ ω x, e.T ω x ≠ 0 → idx x = ω.1):(e.lab id Prod.fst fun _:Unit => 0).Loc e := by
  refine Loc.loc10 (fun x l => x (.inl l)) (fun l _ _ h => h (.inl l) rfl)
    (fun x => eval3 (x (.inr ()) = idx fun l => x (.inl l)))
    (ProdSort.zModIff (z := 0) fun _ _ _ _ h _ => by rw [h (.inr ()) rfl, hi _ _ fun l hl => h (.inl l) hl])
    (fun ω x => ?_) fun _ x _ => (labEqInl e id Prod.fst (fun _:Unit => 0) x).le
  by_cases h0:e.T ω (fun l => x (.inl l)) = 0
  · exact (mul_eq_zero_of_right _ h0).trans (mul_eq_zero_of_right _ h0).symm
  · rw [h _ _ h0]
    exact congrArg (eval3 · * _) (propext Unique.forall_iff)
section mul
variable {ι':Type} [Fintype ι'] (a:ι → mvMat A) (a':ι' → mvMat B)
/-- 用comapSm定义comapSm7 -/
def comapSm7:mvMat ((ι × ι') × A × B) :=
  ((detCol a).mul (detCol a')).comapSm fun ω => ((ω.1.1, ω.2.1), (ω.1.2, ω.2.2))
/-- 由Sum.rec构造rec8 -/
private def rec8 (p:ι × ι') (y: ∀ l, ((a p.1).mul (a' p.2)).X l): ∀ l, (comapSm7 a a').X l :=
  Sum.rec (supId a p.1 fun l => y (.inl l)) (supId a' p.2 fun l => y (.inr l))
/-- 逐分支定义comapSubm14 -/
private def comapSubm14:(Σ p:ι × ι', ((a p.1).mul (a' p.2)).L) → (comapSm7 a a').L
  | ⟨p, .inl l⟩ => .inl (some ⟨p.1, l⟩)
  | ⟨p, .inr l⟩ => .inr (some ⟨p.2, l⟩)
/-- 逐项，将T展开为求和 -/
private theorem comapEqEval (ω x):(comapSm7 a a').T ω x =
    ∑ y, eval3 (x = rec8 a a' ω.1 y)*((a ω.1.1).mul (a' ω.1.2)).T ω.2 y := by
  refine (congrArg₂ (· * ·) (supE2 ..) (supE2 ..)).trans
    ((inlEqSum (X := ((a ω.1.1).mul (a' ω.1.2)).X) _ _).symm.trans (sum_congr rfl fun y _ => ?_))
  refine (mul_mul_mul_comm ..).trans (congrArg (· * _) ((evalE4 ..).symm.trans (congrArg eval3 (propext ?_))))
  refine ⟨fun h => funext ?_, ?_⟩
  · rintro (l | l)
    exacts [congrFun h.1 l, congrFun h.2 l]
  · rintro rfl
    exact ⟨rfl, rfl⟩
/-- 由同余性证明comapSm88 -/
private theorem comapSm88 (p y):(comapSm7 a a').suppLeUniv (rec8 a a' p y) = ((a p.1).mul (a' p.2)).suppLeUniv y :=
  (inl4 (detCol a) (detCol a') _).trans ((congrArg₂ (· + ·) (supE3 _) (supE3 _)).trans (inl4 ..).symm)
/-- 分情形证明comapSm69 -/
private theorem comapSm69 (q):(comapSm7 a a').d (comapSubm14 a a' q) = ((a q.1.1).mul (a' q.1.2)).d q.2 := by
  rcases q with ⟨p, l | l⟩ <;> rfl
/-- 由supEqNone推得comapSmGt2 -/
theorem comapSmGt2:(comapSm7 a a').Loc (detCol fun p:ι × ι' => (a p.1).mul (a' p.2)) := by
  refine loc47 (rec8 a a') (comapEqEval a a') (fun p y => (comapSm88 a a' p y).le) (comapSubm14 a a')
    (comapSm69 a a') (fun | ⟨_, .inl _⟩ => some | ⟨_, .inr _⟩ => some) ?_
    (fun | .inl none => Prod.fst | .inr none => Prod.snd | .inl (some _) => fun _ => none
         | .inr (some _) => fun _ => none) ?_ ?_
  · rintro p y (l | l)
    exacts [sup4 _ l, sup4 _ l]
  · rintro ((_ | q) | (_ | q))
    exacts [Or.inl rfl, Or.inr fun _ _ => rfl, Or.inl rfl, Or.inr fun _ _ => rfl]
  · rintro ⟨i, i'⟩ y ((_ | ⟨j, l⟩) | (_ | ⟨j, l⟩)) h
    · rfl
    · exact supEqNone _ (by rintro rfl; exact h (.inl l) rfl) l
    · rfl
    · exact supEqNone _ (by rintro rfl; exact h (.inr l) rfl) l
/-- 由locLab推得locGt5 -/
theorem locGt5:(detCol fun p:ι × ι' => (a p.1).mul (a' p.2)).Loc
    ((comapSm7 a a').lab id Prod.fst (comapSm7 a a').d) := by
  refine locLab (rec8 a a') (comapEqEval a a') (fun p y => (comapSm88 a a' p y).ge) (comapSubm14 a a')
    (comapSm69 a a') (fun | ⟨_, .inl _⟩ => id | ⟨_, .inr _⟩ => id) ?_ (l₀ := .inl none) rfl
  rintro p y (l | l)
  exacts [sup4 _ l, sup4 _ l]
/-- 用外延性证明comapGtLoc -/
theorem comapGtLoc:((comapSm7 a a').lab id Prod.fst fun _:Unit => 0).Loc (comapSm7 a a') :=
  labGtLoc2 (fun x => (x (.inl none), x (.inr none)))
    (fun _ _ h => Prod.ext (h (.inl none) rfl) (h (.inr none) rfl)) fun _ _ h => Prod.ext
      (not_not.1 fun hx => left_ne_zero_of_mul h (valEqZero88 hx))
      (not_not.1 fun hx => right_ne_zero_of_mul h (valEqZero88 hx))
end mul
section pi
variable {P:Type} [Fintype P] [DecidableEq P] (a:ι → mvMat A)
/-- 用comapSm定义prodSm -/
def prodSm (P:Type) [Fintype P]:mvMat ((P → ι) × (P → A)) :=
  (mvMat.prodSubms fun _:P => detCol a).comapSm fun ω p => (ω.1 p, ω.2 p)
omit [DecidableEq P] in
/-- 由supId构造sup14 -/
private def sup14 (f:P → ι) (y: ∀ l, (mvMat.prodSubms fun p => a (f p)).X l): ∀ l, (prodSm a P).X l :=
  fun l => supId a (f l.1) (fun l' => y ⟨l.1, l'⟩) l.2
omit [DecidableEq P] in
/-- 逐项，将T展开为求和 -/
private theorem evalE75 (ω:(P → ι) × (P → A)) (x):(prodSm a P).T ω x =
    ∑ y, eval3 (x = sup14 a ω.1 y)*(mvMat.prodSubms fun p => a (ω.1 p)).T ω.2 y := by
  classical
  refine (prod_congr rfl fun p _ => supE2 a (ω.1 p, ω.2 p) fun l => x ⟨p, l⟩).trans ((Fintype.prod_sum _).trans ?_)
  refine Eq.symm (Fintype.sum_equiv (M := ℚ) (Equiv.piCurry fun p => (a (ω.1 p)).X) _ _ fun y => ?_)
  refine Eq.symm (prod_mul_distrib.trans (congrArg (· * _) ((eval16 _).symm.trans (congrArg eval3 ?_))))
  exact propext ⟨fun h => funext fun l => congrFun (h l.1) l.2, fun h p => h ▸ rfl⟩
omit [DecidableEq P] in
/-- 按定义核对prodSm条件 -/
private theorem supEqSubmodules (f:P → ι) (y):(prodSm a P).suppLeUniv (sup14 a f y) = (mvMat.prodSubms fun p => a (f p)).suppLeUniv y :=
  (prodEqSum (fun _:P => detCol a) (sup14 a f y)).trans
    ((sum_congr rfl fun p _ => supE3 fun l' => y ⟨p, l'⟩).trans (prodEqSum (fun p => a (f p)) y).symm)
/-- 由supEqNone推得prodSubmsGt3 -/
theorem prodSubmsGt3:(prodSm a P).Loc (detCol fun f:P → ι => mvMat.prodSubms fun p => a (f p)) := by
  refine loc47 (sup14 a) (evalE75 a) (fun f y => (supEqSubmodules a f y).le)
    (fun q => ⟨q.2.1, some ⟨q.1 q.2.1, q.2.2⟩⟩) (fun _ => rfl) (fun _ => some) (fun f y l => sup4 _ l.2)
    (fun | ⟨p, none⟩ => fun f => f p | ⟨_, some _⟩ => fun _ => none) ?_ ?_
  · rintro ⟨p, _ | q⟩
    exacts [Or.inl rfl, Or.inr fun _ _ => rfl]
  · rintro f y ⟨p, _ | ⟨j, l⟩⟩ h
    · rfl
    · exact supEqNone _ (fun hj => by obtain rfl:j = f p := hj; exact h ⟨p, l⟩ rfl) l
end pi
end APF.FlatR.ProdOnePropext
end
end

/- P.M31835 -/
section
open Finset
noncomputable section
namespace APF.FlatR.ProdOnePropext
open mvMat
variable {A B:Type} (F:Flat) {R:ℝ}
/-- 定义end10 -/
def end10 (Y:kronT):mvMat Unit := { L := Y.V, X := Y.X, T := fun _ => Y.T, d := Y.y, wt := Y.wt, finsuppStrictBd := Y.finsuppStrictBd }
/-- 用comapSm定义comapSm3 -/
def comapSm3 (e:mvMat A) (Y:kronT):mvMat A := (e.mul (end10 Y)).comapSm (·, ())
/-- 把suppLeUniv化为和 -/
theorem comapEqInl (e:mvMat A) (Y:kronT) (z) :
    (comapSm3 e Y).suppLeUniv z = e.suppLeUniv (fun l => z (.inl l))+Y.suppLeUniv fun v => z (.inr v) := inl4 e (end10 Y) z
/-- 把up化为comapSm3 -/
theorem comapSm42 (e:mvMat A) (Y:kronT) (c:ℝ):(comapSm3 e Y).up c = comapSm3 (e.up c) Y :=
  congrArg (fun w => { comapSm3 e Y with finsuppStrictBd := w }) (add_right_comm ..)
variable [Fintype A] [Fintype B]
omit [Fintype A] [Fintype B] in
/-- 由locSm推得comapZX -/
theorem comapZX (e:mvMat A) (Y:kronT) (f:mvMat B):((comapSm3 e Y).mul f).ZXH (comapSm3 (e.mul f) Y) := by
  refine ZXH.locSm (fun | .inl (.inl l) => .inl (.inl l) | .inl (.inr l) => .inr l | .inr v => .inl (.inr v)) ?_ ?_
    (fun _ _ => 1) (fun | .inl (.inl _) => id | .inl (.inr _) => id | .inr _ => id) (fun ω z => ?_) fun ω z _ => ?_
  · rintro ((l | l) | l) <;> rfl
  · rintro ((l | l) | l)
    exacts [Or.inr ⟨.inl (.inl l), rfl⟩, Or.inr ⟨.inr l, rfl⟩, Or.inr ⟨.inl (.inr l), rfl⟩]
  · rw [prod_const_one, one_mul]
    exact mul_right_comm ..
  · refine ((inl4 ..).trans ((congrArg (· + _) (comapEqInl ..)).trans ((add_right_comm ..).trans ?_))).le
    exact Eq.symm ((comapEqInl ..).trans (congrArg (· + _) (inl4 ..)))
omit [Fintype A] [Fintype B] in
/-- 由locSm推得comapZX3 -/
theorem comapZX3 (f:mvMat B) (e:mvMat A) (Y:kronT):(f.mul (comapSm3 e Y)).ZXH (comapSm3 (f.mul e) Y) := by
  refine ZXH.locSm (fun | .inl (.inl l) => .inl l | .inl (.inr l) => .inr (.inl l) | .inr v => .inr (.inr v)) ?_ ?_
    (fun _ _ => 1) (fun | .inl (.inl _) => id | .inl (.inr _) => id | .inr _ => id) (fun ω z => ?_) fun ω z _ => ?_
  · rintro ((l | l) | l) <;> rfl
  · rintro (l | l | l)
    exacts [Or.inr ⟨.inl (.inl l), rfl⟩, Or.inr ⟨.inl (.inr l), rfl⟩, Or.inr ⟨.inr l, rfl⟩]
  · rw [prod_const_one, one_mul]
    exact (mul_assoc ..).symm
  · refine ((inl4 ..).trans ((congrArg (_ + ·) (comapEqInl ..)).trans ((add_assoc ..).symm.trans ?_))).le
    exact Eq.symm ((comapEqInl ..).trans (congrArg (· + _) (inl4 ..)))
omit [Fintype A] in
/-- 核验高斯模型中的comapSm3 -/
theorem comapZX2 {e e':mvMat A} (h:e.ZXH e') (Y:kronT):(comapSm3 e Y).ZXH (comapSm3 e' Y) :=
  (h.mul (ZXH.reflA _)).comapSm _
/-- 由locSm推得comapZX4 -/
theorem comapZX4 (s:ℝ) (t:mvMat B) (Y:kronT) (u:mvMat A) (k:B → A → ℚ) :
    (intE2 s (comapSm3 t Y) u k).ZXH ((intE2 s t u k).mul (Y.shift !₂[0, s])) := by
  refine kronT.ZXH.locSm (fun | .inl (.inl l) => .inl (.inl l) | .inl (.inr l) => .inr l | .inr v => .inl (.inr v)) ?_
    (fun _ _ => 1) (fun | .inl (.inl _) => id | .inl (.inr _) => id | .inr _ => id) (fun z => ?_) fun z _ => ?_
  · rintro ((l | l) | l) <;> rfl
  · rw [prod_const_one, one_mul]
    refine Eq.symm ((sum_mul ..).trans (sum_congr rfl fun β _ => (sum_mul ..).trans (sum_congr rfl fun α _ => ?_)))
    exact (mul_right_comm ..).trans (congrArg (· * _) (mul_assoc ..))
  · refine ((inl5 ..).trans ((congrArg (· + _) (comapEqInl ..)).trans ((add_right_comm ..).trans ?_))).le
    exact Eq.symm ((IteNeRightIffFlat.inl4 ..).trans (congrArg (· + _) (inl5 ..)))
/-- 推出(sub9 A).T ω z=eval3 (z ()=ω) -/
theorem evalE24 (ω:A) (z):(sub9 A).T ω z = eval3 (z () = ω) := (eval5 1).trans (mul_one _)
/-- 推出(sub9 A).suppLeUniv z=0 -/
theorem valEqZero542 (z):(sub9 A).suppLeUniv z = 0 := (add_zero _).trans sum_const_zero
/-- 逐项，将T写作τ.T值 -/
theorem evalIdEqInr2 (s:ℝ) (τ:mvMat A) (z):(intE2 s τ (sub9 A) fun β α => eval3 (β = α)).T z =
    τ.T (z (.inr ())) fun l => z (.inl l) := by
  refine (sum_congr rfl fun β _ => (sum_congr rfl fun α _ => mul_assoc ..).trans (eval7 β _)).trans ?_
  exact (sum_congr rfl fun β _ => (congrArg _ (evalE24 ..)).trans (mul_comm ..)).trans (eval7 ..)
/-- 由loc5推得shiftGtEval -/
theorem shiftGtEval (s:ℝ) (τ:mvMat A) :
    (τ.shift !₂[0, s]).Loc (comapSm3 (sub9 A) (intE2 s τ (sub9 A) fun β α => eval3 (β = α))) := by
  refine Loc.loc5 (P := fun _ => A × ∀ l, τ.X l)
    (fun ω p => Sum.rec (fun _ => ω) (Sum.rec p.2 fun _ => p.1)) (fun _ p => τ.T p.1 p.2) (fun ω x => ?_)
    (K := fun x x' => eval3 ((x' (.inr (.inr ())):A) = x' (.inl ()))*eval3 ((fun l => x' (.inr (.inl l))) = x))
    (mulSMon (ProdSort.zModIff (z := 0) fun _ _ _ _ _ h => by rw [h (.inr (.inr ())) rfl, h (.inl ()) rfl])
      (evalSMon (τ.shift !₂[0, s]).d (fun l x x' => x' (.inr (.inl l)) = x l)
        (fun l _ _ _ _ h h' => by simp only [h l rfl, h' (.inr (.inl l)) rfl]) fun _ _ => funext_iff))
    (fun ω x => ?_) fun ω x p _ h => ?_
  · refine (congrArg₂ (· * ·) (evalE24 ω fun l => x (.inl l)) (evalIdEqInr2 s τ fun l => x (.inr l))).trans ?_
    refine (congrArg _ (evalE8 (J := A × ∀ l, τ.X l) (x (.inr (.inr ())), fun l => x (.inr (.inl l)))
      fun p => τ.T p.1 p.2).symm).trans ((mul_sum ..).trans (sum_congr rfl fun p _ => (mul_assoc ..).symm.trans ?_))
    refine congrArg (· * _) ((evalE4 ..).symm.trans (congrArg eval3 (propext ⟨fun h => funext ?_, ?_⟩)))
    · obtain ⟨rfl, rfl⟩ := h
      rintro (l | l | l) <;> rfl
    · rintro rfl
      exact ⟨rfl, rfl⟩
  · refine (evalE8 (J := A × ∀ l, τ.X l) (ω, x) fun p => τ.T p.1 p.2).symm.trans (sum_congr rfl fun p _ => ?_)
    exact congrArg (· * _) ((congrArg eval3 (propext Prod.ext_iff)).trans (evalE4 ..))
  · obtain rfl:p.2 = x := evalIffP.1 (right_ne_zero_of_mul h)
    refine Eq.ge ((comapEqInl ..).trans ((congrArg₂ (· + ·) (valEqZero542 _) (inl5 ..)).trans ?_))
    exact (zero_add _).trans ((congrArg _ (valEqZero542 _)).trans (add_zero _))
/-- 由add_assoc推得zShift -/
theorem zShift (s s':ℝ) (t u:mvMat A) :
    (evalEqZero (s+s') t u).ZXH ((evalEqZero s (sub9 A) u).mul ((evalEqZero s' t (sub9 A)).shift !₂[0, s])) := by
  have h₁ (k):intE2 (s+s') t u k = intE2 s (t.shift !₂[0, s']) u k := by
    refine congrArg (fun y => (intE2 s t u k).leftInvSourceEq y (intE2 s t u k).wt (intE2 s t u k).finsuppStrictBd) (funext ?_)
    rintro (l | l)
    · change t.d l + !₂[0, s+s'] = t.d l + !₂[0, s'] + !₂[0, s]
      ext i
      fin_cases i <;> simp [add_assoc, add_comm]
    · rfl
  have h₂ (a b:kronT) (c c':ℝ) (p:EuPl):(a.up c).mul ((b.up c').shift p) = (a.mul (b.shift p)).up (c+c') :=
    congrArg (fun w => { a.mul (b.shift p) with finsuppStrictBd := w }) (add_add_add_comm ..)
  rw [withLpE, withLpE, withLpE, h₁, h₂, add_mul, neg_add]
  exact ((shiftUncurry (shiftGtEval s' t) (Loc.reflA u) _).evalNe.trans (comapZX4 ..)).up _
/-- 选取Y满足Y.zMod7 -/
theorem pderivEqAeval (τ:mvMat A) (hR:0 ≤ R) (hτ: ∀ l, ‖τ.d l‖ ≤ R): ∃ Y:kronT, Y.T ≠ 0 ∧ Y.zMod7 F = τ.mvP4 F ∧
    (∀ v, ‖Y.y v‖ ≤ R) ∧ τ.ZXH (comapSm3 (sub9 A) Y) := by
  have h0:(!₂[0, 0]:EuPl) = 0 := by
    ext i
    fin_cases i <;> rfl
  by_cases h:(intE2 0 τ (sub9 A) fun β α => eval3 (β = α)).T = 0
  ·
    have inl57 (ω x):τ.T ω x = 0 := (evalIdEqInr2 0 τ (Sum.rec x fun _ => ω)).symm.trans (congrFun h _)
    refine ⟨(kronT.mvPE Unit τ.d).up (τ.mvP4 F), Function.ne_iff.2 ⟨fun _ => (), ?_⟩, ?_, hτ,
      Loc.evalNe ⟨_, sMonMem 0, fun ω x => ?_, fun _ _ _ _ h => absurd rfl h⟩ fun l => Or.inr ⟨.inr l, rfl⟩⟩
    · exact (ite_eq_left fun _ _ => rfl).trans_ne one_ne_zero
    · simp [kronT.zMod21, kronT.zEqVleft]
    · simp [inl57]
  · have e := shiftGtEval 0 τ
    rw [show τ.shift !₂[0, 0] = τ by simp only [mvMat.shift, h0, add_zero]] at e
    refine ⟨_, h, ?_, ?_, e.evalNe fun l => Or.inr ⟨.inr (.inl l), ?_⟩⟩
    · rw [mvMat.mvP4, withLpE, kronT.zMod21, zero_mul, neg_zero, add_zero]
    · rintro (l | l)
      · exact (congrArg norm ((congrArg _ h0).trans (add_zero _))).trans_le (hτ l)
      · exact norm_zero.trans_le hR
    · exact (congrArg _ h0).trans (add_zero _)
end APF.FlatR.ProdOnePropext
end
end
