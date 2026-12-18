import Conjectures.Goldbach.AlreadRationalRadical.ResidueDigitEvents
import Conjectures.Goldbach.AlreadRationalRadical.FiniteEtaleCoordinates

/-! 研究有限坐标重排下的不变性，用独立性和投影控制滤过的配对与半径。
Project 11, Apache 2.0. Adapted for 4.36. Alpöge, anonymous collaborator and Claude. Readable edition by Andrew V. Sutherland. -/

/- P.M65132 -/
section
open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA CAT0 FMS
variable {K:Type} [Field K] {W:GsGeo K} {ι:Type} [Fintype ι]
section Normal
variable {L:Type*} [CRL L] {x y:L2F L} {p q r:ℝ}
/-- 用积定义γ₂ -/
private abbrev γ₂:Measure (ℝ × ℝ) := (gaussianReal 0 1).prod (gaussianReal 0 1)
/-- 把L2F.rankMeas化为映射 -/
private theorem mesEqAdd3 (h: ∀ a b, val (x.step a ⊓ y.step b) = bivariateTail p q r a b) :
    L2F.rankMeas x y = γ₂.map fun z => (p*z.1, q*z.1+r*z.2) :=
  L2F.mesE _ _ fun a b => by
    rw [map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici), h]
    rfl
/-- 化简证环化简得cPair x y=p*q -/
private theorem matEqMul88 (h: ∀ a b, val (x.step a ⊓ y.step b) = bivariateTail p q r a b):cPair x y = p*q := by
  have l2A:MemLp (fun t:ℝ => t) 2 (gaussianReal 0 1) := memLp_id_gaussianReal 2
  have int:Integrable (fun t:ℝ => t) (gaussianReal 0 1) := l2A.integrable one_le_two
  have sq: ∫ t, t^2 ∂gaussianReal 0 1 = 1 := by
    simpa [variance_eq_integral measurable_id.aemeasurable] using variance_id_gaussianReal (μ := 0) (v := 1)
  have e: ∀ z:ℝ × ℝ, p*z.1*(q*z.1+r*z.2) = p*q*(z.1^2*1)+p*r*(z.1*z.2) :=
    fun z => by ring
  rw [L2F.lowE, mesEqAdd3 h, integral_map (by fun_prop) (by fun_prop)]
  simp only [e]
  rw [integral_add ((l2A.integrable_sq.mul_prod (integrable_const 1)).const_mul _) ((int.mul_prod int).const_mul _),
    integral_const_mul, integral_const_mul, integral_prod_mul (fun t:ℝ => t^2) (fun _:ℝ => (1:ℝ)),
    integral_prod_mul (fun t:ℝ => t) (fun t:ℝ => t), sq]
  simp
/-- 用外延性，将val化为积 -/
theorem step79 (h: ∀ a b, val (x.step a ⊓ y.step b) = bivariateTail p q r a b) (h0:cPair x y = 0)
    (a b:ℝ):val (x.step a ⊓ y.step b) = val (x.step a)*val (y.step b) := by
  have hx:val (x.step a) = γ₂.real {z | a ≤ p*z.1} := by
    rw [← L2F.mesEqStep2 x y, mesEqAdd3 h,
      map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod .univ)]
    congr 1; ext; simp
  have hy:val (y.step b) = γ₂.real {z | b ≤ q*z.1+r*z.2} := by
    rw [← L2F.mesEqStep3 x y, mesEqAdd3 h,
      map_measureReal_apply (by fun_prop) (MeasurableSet.univ.prod measurableSet_Ici)]
    congr 1; ext; simp
  rw [h, hx, hy, bivariateTail]
  rcases mul_eq_zero.1 ((matEqMul88 h).symm.trans h0) with rfl | rfl
  · by_cases ha:a ≤ 0 <;> simp [ha]
  · have e₁:{z:ℝ × ℝ | a ≤ p*z.1 ∧ b ≤ 0*z.1+r*z.2} = {t | a ≤ p*t} ×ˢ {t | b ≤ r*t} := by
      ext; simp
    have e₂:{z:ℝ × ℝ | a ≤ p*z.1} = {t | a ≤ p*t} ×ˢ Set.univ := by ext; simp
    have e₃:{z:ℝ × ℝ | b ≤ 0*z.1+r*z.2} = Set.univ ×ˢ {t | b ≤ r*t} := by ext; simp
    rw [e₁, e₂, e₃]
    simp only [measureReal_prod_prod, probReal_univ, mul_one, one_mul]
end Normal
/-- 将rank化为积 -/
theorem step84 {I I':Finset MAI} {x x':PathP MAI} (h:x.IsFilOn I) (h':x'.IsFilOn I')
    (hd:Disjoint I I') (a b:ℝ) :
    rank ((W.F x).step a ⊓ (W.F x').step b) = rank ((W.F x).step a)*rank ((W.F x').step b) := by
  obtain ⟨p, q, r, hn⟩ := W.normal x x' ⟨I, h⟩ ⟨I', h'⟩
  exact step79 hn (W.matEqZero14 h h' hd) a b
/-- 选取函数g满足Pairwise -/
theorem pairwiseGtDisjoint3 {I:Finset MAI} {x:PathP MAI} (h:x.IsFilOn I) :
    ∃ (g:ℕ → MixRen) (J:ℕ → Finset MAI), Pairwise (fun i j => Disjoint (J i) (J j)) ∧
      ∀ i, (x.move (g i).1).IsFilOn (J i) := by
  choose g _ _ hg using fun c => move5 c I
  refine ⟨g, fun c => I.image (MAI.supId c), fun i j hij => Finset.disjoint_left.2 fun n hi hj => ?_,
    fun c => hg c x h ▸ h.mvPIffEval2 c⟩
  obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hi
  obtain ⟨m', -, e⟩ := Finset.mem_image.1 hj
  exact hij (MAI.supIff e).1.symm
/-- 验证disjointRange -/
theorem disjointRange {J:ℕ → Finset MAI} (h:Pairwise fun i j => Disjoint (J i) (J j)) (N:ℕ) :
    Disjoint ((Finset.range N).biUnion J) (J N) :=
  (Finset.disjoint_biUnion_left _ _ _).2 fun _ hi => h (Finset.mem_range.1 hi).ne
/-- 对N归纳得IsPolar (W.F x) -/
theorem mat32 {x:PathP MAI} (h:x.FSF):IsPolar (W.F x) := by
  obtain ⟨I, hI⟩ := h
  obtain ⟨g, J, hJA, on⟩ := pairwiseGtDisjoint3 hI
  have e: ∀ i, g i • W.F x = W.F (x.move (g i).1) := fun i => W.moveE (g i) ⟨I, hI⟩
  have sum: ∀ N, ∃ y:PathP MAI, y.IsFilOn ((Finset.range N).biUnion J) ∧
      succBoxMem (fun i => g i • W.F x) N = W.F y := fun N => by
    induction N with
    | zero => exact ⟨.zero, PathP.evalIff6, W.valEqZero25.symm⟩
    | succ N ih =>
      obtain ⟨y, hy, eyA⟩ := ih
      refine ⟨y.add (x.move (g N).1), ?_, ?_⟩
      · rw [Finset.range_add_one, Finset.biUnion_insert, Finset.union_comm]
        exact hy.add (on N) (disjointRange hJA N)
      · rw [succBoxMem, eyA, e, W.add _ _ _ _ hy (on N) (disjointRange hJA N)]
  refine rNonposRoot g fun N => ?_
  obtain ⟨y, hy, eyA⟩ := sum N
  rw [eyA, e, W.matEqZero14 hy (on N) (disjointRange hJA N)]
/-- 改写得cPair (W.F x) y=0 -/
theorem matEqZero87 {I:Finset MAI} {x:PathP MAI} (h:x.IsFilOn I) {y:W.M.F} (hy:StepIntg W I y) :
    cPair (W.F x) y = 0 := by
  refine matEqZero31 (mat32 ⟨I, h⟩) (move13 h) ?_ hy
  rintro _ ⟨I', hd, x', b, -, h', rfl⟩
  rw [matEqMul18 (step84 h' h hd.symm b), (W.normE ⟨I, h⟩).1, mul_zero]
/-- 用平移定义natAbs14 -/
def natAbs14 (U:W.M.Sub Unit):W.M.F := (L2F.ofLatEl U).shift (-rank U)
/-- 将数乘写作natAbs14值 -/
theorem natAbs24 (g:MixRen) (U:W.M.Sub Unit):g • natAbs14 U = natAbs14 ((W.act.hom g).app Unit U) := by
  rw [natAbs14, natAbs14, W.rank_act, W.arLeftMat, W.natAbs3]
  exact congrArg (L2F.shift · _)
    (L2F.stepIteEq _ (W.rank_act g Unit) ((W.act.hom g).app Unit).map_top' U)
/-- 环化简，将stepSub化为差 -/
theorem natAbs29 (U:W.M.Sub Unit) (S:W.M.Sub ι) :
    stepSub (natAbs14 U) S = rank (M := W.M) (S ⊓ U.pow ι)-rank S*rank U := by
  rw [natAbs14, natAbs19]; ring
/-- 环化简，将cPair化为差 -/
theorem mat691 (U:W.M.Sub Unit) (y:W.M.F):cPair (natAbs14 U) y = cPair (L2F.ofLatEl U) y-rank U*y.mom1 := by
  rw [natAbs14, L2F.mat33]; ring
/-- 化简证环化简证cPair为零 -/
theorem matEqZero119 {U V:W.M.Sub Unit} (h:rank (U ⊓ V) = rank U*rank V):cPair (natAbs14 U) (natAbs14 V) = 0 := by
  have m:totalRank (W.M.Sub Unit) = 1 := W.mass
  rw [mat691, natAbs14, L2F.matE26, L2F.mat29, L2F.natAbsEqAdd, L2F.matIdEq, L2F.matIdEq, m]
  simp only [subCardEq, h]
  ring
/-- 改写传递RenamingDisjoint条件 -/
theorem natAbsStep {I:Finset MAI} {y:W.M.F} (h:RenamingDisjoint I y) (a:ℝ):RenamingDisjoint I (natAbs14 (y.step a)) :=
  fun g J hg hd => by rw [natAbs24, ← W.stepEqAct, ← W.arLeftMat, h g J hg hd]
/-- 化简证配对将box分解为和 -/
theorem mat660 {I:Finset MAI} {x:PathP MAI} (h:x.IsFilOn I) (a:ℝ) {y z:W.M.F}
    (hy:StepIntg W I y) (hz:StepIntg W I z) :
    cPair (natAbs14 ((W.F x).step a)) (APF.RMA.box y z) = cPair (natAbs14 ((W.F x).step a)) y+cPair (natAbs14 ((W.F x).step a)) z := by
  have add:cPair (W.F x) (APF.RMA.box y z) = cPair (W.F x) y+cPair (W.F x) z := by
    rw [matEqZero87 h hy, matEqZero87 h hz, matEqZero87 h ((cl5 I).1.box y hy z hz), add_zero]
  simp only [mat691, L2F.mat373 add, L2F.addE]
  ring
variable [W.IsDense]
/-- 用matEqZero推出IsPolar -/
theorem matAbs {I:Finset MAI} {x:PathP MAI} (h:x.IsFilOn I) (a:ℝ):IsPolar (natAbs14 ((W.F x).step a)) := by
  obtain ⟨g, J, hJA, on⟩ := pairwiseGtDisjoint3 h
  have e: ∀ i, g i • natAbs14 ((W.F x).step a) = natAbs14 ((W.F (x.move (g i).1)).step a) := fun i => by
    rw [natAbs24, W.act_step_eq_step_move _ _ _ ⟨I, h⟩]
  refine rNonposRoot g fun N => ?_
  simp only [e]
  have off: ∀ i < N, StepIntg W (J N) (natAbs14 ((W.F (x.move (g i).1)).step a)) := fun i hi =>
    (natAbsStep (move13 (on i)) a).exMvPEval (hJA hi.ne')
  have part: ∀ n ≤ N, cPair (natAbs14 ((W.F (x.move (g N).1)).step a))
      (succBoxMem (fun i => natAbs14 ((W.F (x.move (g i).1)).step a)) n) = 0 := fun n hn => by
    induction n with
    | zero => exact matEqZero _
    | succ n ih =>
      rw [succBoxMem, mat660 (on N) a ((cl5 _).1.succBoxMem fun i hi => off i (by omega)) (off n hn),
        ih (by omega), matEqZero119 (step84 (on N) (on n) (hJA (by omega)) a a), add_zero]
  rw [matE, part N le_rfl]
/-- 将rank值化为rank S*rank U -/
theorem stepWord {I:Finset MAI} {U:W.M.Sub Unit} (hU:U ∈ stepSubspsOn PathP.FSF W.F I)
    {S:W.M.Sub ι} (hS:StepIntg2 W I S):rank (M := W.M) (S ⊓ U.pow ι) = rank S*rank U := by
  obtain ⟨x, a, -, h, rfl⟩ := hU
  set U := (W.F x).step a with hU
  have word: ∀ T:W.M.Sub ι, SMS.GeneratedBy (sub66 W I) ι T → rank (M := W.M) (T ⊓ U.pow ι) = rank T*rank U := by
    intro T hT
    rw [← sub_eq_zero, ← natAbs29]
    refine valEqZero304 (matAbs h a) (natAbsStep (move13 h) a) ?_ hT
    rintro _ ⟨I', hd, x', b, -, h', rfl⟩
    rw [← mat250, natAbs29, SMS.Sub.nId, step84 h' h hd.symm, sub_self]
  have le:rank U ≤ 1 := (powSucc le_top).trans_eq W.mass
  refine sub_eq_zero.1 (abs_nonpos_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_))
  obtain ⟨T, hT, opTgt⟩ := hS (ε/2) (half_pos hε)
  have h₁ := RLat.subBd30 (L := W.M.Sub ι) (U.pow ι) S T
  have h₂ := RLat.subBd33 S T
  simp only [subCardEq, inf_comm (U.pow ι), word T hT] at h₁ h₂
  have h₃: |rank T*rank U-rank S*rank U| ≤ ε/2 := by
    rw [← sub_mul, abs_mul, abs_sub_comm, abs_of_nonneg (valNonneg5 U)]
    nlinarith [abs_nonneg (rank S-rank T)]
  linarith [abs_sub_le (rank (M := W.M) (S ⊓ U.pow ι)) (rank T*rank U) (rank S*rank U)]
/-- 改写得cPair x y=0 -/
theorem matEqZero36 {I:Finset MAI} {x y:W.M.F} (hN:IsPolar x) (hx:RenamingDisjoint I x) (hy:StepIntg W I y) :
    cPair x y = 0 := by
  refine matEqZero31 hN hx ?_ hy
  rintro U ⟨I', hd, hU⟩
  rw [matEqMul18 fun a => ?_, valEqZero92 hN, mul_zero]
  have := stepWord hU (hx.exMvPEval hd.symm a)
  rwa [SMS.Sub.nId, inf_comm, mul_comm] at this
end APF.ResGeo
end
end

/- P.M62551 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA CAT0
variable {K:Type} [Field K] {W:GsGeo K} {Γ Δ Θ:Type}
/-- 素幂滤过中有x.mom1=0 -/
theorem IsPolar.eNNRealLeBall {x:W.M.F} (h:IsPolar x):x.mom1 = 0 := valEqZero92 h
/-- 素幂滤过中有IsPolar (W.F x) -/
theorem mat6 {x:PathP MAI} (h:x.FSF):IsPolar (W.F x) := mat32 h
/-- 推出IsPolar (entF W Z) -/
theorem matH {Z:MSS → Γ} (h:Loc Z):IsPolar (entF W Z) := mat6 (setoidKer h)
/-- 用move推出IsPolar -/
theorem InrD.top2 (B:InrD):IsPolar (B.top W) ∧ IsPolar (B.exAlgClos W) := by
  refine ⟨mat6 ?_, (mat6 ⟨B.I, PathP.smCond2 le_top⟩).g B.g⟩
  rw [InrD.exHt, ← PathP.move6]
  exact PathP.FSF.move ⟨B.I, PathP.zeroLeOneMove le_rfl⟩ B.g.2
/-- 改写传递IsPolar条件 -/
theorem clMat {x x':W.M.F} (_h:IsPolar x) (_h':IsPolar x') (h'':IsPolar (APF.RMA.box x x'))
    (h0: ∀ p:W.M.F, IsRenamingInv p → cPair x p = 0 ∧ cPair x' p = 0) (a b:ℝ≥0):IsPolar (APF.RMA.box (a • x) (b • x')) := fun p hp => by
  have := h'' p hp
  rw [matE] at this ⊢
  exact (matEqZero58 ((matE _ _).trans (h0 p hp).1) ((matE _ _).trans (h0 p hp).2) this a b).le
/-- 素幂滤过中有BindD a a' x -/
private theorem evalIffSmul2 {a a' x:W.M.F} (h:L2F.IsOpp a a') (hx:L2F.stepCan a a' x):BindD a a' x :=
  (h.sEqStep x).1 hx
/-- 改写证配对将box分解为和 -/
private theorem mat1050 {a a' x p:W.M.F} (h:L2F.IsOpp a a') (hx:BindD a a' x) (hp:BindD a a' p) (c:ℝ≥0) :
    cPair (APF.RMA.box x (c • a)) p = cPair x p+c*cPair a p := by
  rw [matE, BindD.matBd (valEqZero12 h c) (hx.stepH c) (hp.stepH c), matE2, matE p, matE p]
/-- 用trans推出IsPolar -/
theorem IsAsymptotic.top2 {Ξ hyA2 x y:W.M.F} (powerSeriesCoeff_13:L2F.IsOpp Ξ hyA2) (hy:L2F.stepCan Ξ hyA2 y) (h:IsAsymptotic Ξ x y) (hN:IsPolar y)
    (hk: ∀ p:W.M.F, IsRenamingInv p → L2F.stepCan Ξ hyA2 p ∧ cPair Ξ p = 0) (t:ℝ≥0):IsPolar (APF.RMA.box x (t • Ξ)) := fun p hp => by
  have pyA := evalIffSmul2 powerSeriesCoeff_13 hy
  have comapBd:L2F.stepCan Ξ hyA2 (APF.RMA.box y (t • Ξ)) := (powerSeriesCoeff_13.sEqStep _).2 (BindD.box powerSeriesCoeff_13 pyA ((matSmul powerSeriesCoeff_13).smul t))
  have opTgt:asymptoticDist Ξ (APF.RMA.box x (t • Ξ)) (APF.RMA.box y (t • Ξ)) = 0 := by
    have lim := (tendstoGeDist2 Ξ x y).comp (tendsto_atTop_mono (fun s => le_add_self (a := s) (b := t)) tendsto_id)
    rw [h] at lim
    refine tendsto_nhds_unique (tendstoGeDist2 Ξ _ _) ?_
    simpa only [add28, Function.comp_def] using lim
  have := matBd28 (x := (APF.RMA.box x (t • Ξ))) powerSeriesCoeff_13 comapBd (hk p hp).1
  rw [opTgt, zero_mul, add_zero, mat1050 powerSeriesCoeff_13 pyA (evalIffSmul2 powerSeriesCoeff_13 (hk p hp).1), (hk p hp).2, mul_zero,
    (add_zero)] at this
  exact this.trans (hN p hp)
variable [W.IsDense]
/-- 将FMS.rank化为积 -/
theorem adjTop {I:Finset MAI} {U:W.M.Sub Unit} (hU:U ∈ stepSubspsOn PathP.FSF W.F I) {ι:Type} [Fintype ι]
    {S:W.M.Sub ι} (hS:StepIntg2 W I S) :
    FMS.rank (M := W.M) (S ⊓ SMS.Sub.pow ι U) = FMS.rank S*FMS.rank U := stepWord hU hS
/-- 改写得cPair x y=0 -/
theorem matEqZero8 {B:InrD} {x y:W.M.F} (hN:IsPolar x) (hx:B.sr3 x) (hy:B.saMvP W y):cPair x y = 0 := by
  rw [← mat11 B.g⁻¹, matEqZero36 (hN.g _) hx hy]
/-- 素幂滤过中有cPair x y=0 -/
theorem matEqZero6 {I I':Finset MAI} (hd:Disjoint I I') {x y:W.M.F} (hN:IsPolar x) (hx:RenamingDisjoint I x)
    (hy:RenamingDisjoint I' y):cPair x y = 0 := matEqZero36 hN hx (hy.exMvPEval hd)
/-- 素幂滤过中有cPair x y=0 -/
theorem matEqZero3 {Z:MSS → Γ} {Z':MSS → Δ} (h:Indep Z Z') {x y:W.M.F} (hN:IsPolar x) (hx:StabFix Z x)
    (hy:StabFix Z' y):cPair x y = 0 :=
  let ⟨_, hB, hB'⟩ := h.rangeE
  matEqZero8 hN (hx.on hB) (hy.exMvPEval hB')
omit [W.IsDense] in
/-- 推出RenamingDisjoint ∅ p -/
private theorem IsRenamingInv.renamingZ {p:W.M.F} (hp:IsRenamingInv p):RenamingDisjoint ∅ p := fun g _ _ _ => hp g
/-- 改写得B.saMvP W p -/
private theorem IsRenamingInv.exMvPEval {p:W.M.F} (hp:IsRenamingInv p) (B:InrD):B.saMvP W p := by
  rw [InrD.saMvP, hp]
  exact hp.renamingZ.exMvPEval (Finset.disjoint_empty_right _)
/-- 素幂滤过中有cPair x p=0 -/
theorem IsPolar.matEqZero10 {x p:W.M.F} (hN:IsPolar x) (hx:SmSz2 x) (hp:IsRenamingInv p):cPair x p = 0 :=
  let ⟨I, hI⟩ := hx
  matEqZero6 (Finset.disjoint_empty_right I) hN hI hp.renamingZ
omit [W.IsDense] in
/-- 验证数乘满足BoxSum -/
private theorem rangeGe (x:W.M.F):BoxSum (Set.range fun c:ℝ≥0 => c • x) where
  zero := ⟨0, RMA.valEqZero3 x⟩
  smul := by rintro c _ ⟨a, rfl⟩; exact ⟨c*a, mul_smul c a x⟩
  box := by rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩; exact ⟨a+b, (add5 a b x).symm⟩
/-- 验证和满足dist -/
private theorem dist51 {B:InrD} {x y y':W.M.F} (hN:IsPolar x) (hx:B.sr3 x) (hy:B.saMvP W y) (hy':B.saMvP W y')
    (a b:ℝ≥0):dist (APF.RMA.box (a • x) y) (APF.RMA.box (b • x) y')^2 = dist (a • x) (b • x)^2+dist y y'^2 ∧
    cPair (APF.RMA.box (a • x) y) (APF.RMA.box (b • x) y') = cPair (a • x) (b • x)+cPair y y' ∧
    (APF.RMA.box (APF.RMA.box (a • x) y) (APF.RMA.box (b • x) y')) = (APF.RMA.box (APF.RMA.box (a • x) (b • x)) (APF.RMA.box y y')) :=
  dist39 (rangeGe x) B.cl4.1
    (by rintro _ ⟨c, rfl⟩ z hz; rw [mat4, matEqZero8 hN hx hz, mul_zero]) ⟨a, rfl⟩ ⟨b, rfl⟩ hy hy'
/-- 化简证核对box对cPair的影响 -/
private theorem mat362 {B:InrD} {x y u:W.M.F} (hN:IsPolar x) (hx:B.sr3 x) (hy:B.saMvP W y) (hu:B.saMvP W u) :
    cPair (APF.RMA.box x y) u = cPair y u := by simpa using (dist51 hN hx hy hu 1 0).2.1
/-- 构造dist所需见证 -/
theorem dist21 {B:InrD} {x y y':W.M.F} (hN:IsPolar x) (hx:B.sr3 x) (hy:B.saMvP W y) (hy':B.saMvP W y') :
    dist (APF.RMA.box x y) (APF.RMA.box x y') = dist y y' ∧ (APF.RMA.box x (APF.RMA.box y y')) = (APF.RMA.box (APF.RMA.box x y) y') :=
  ⟨(sq_eq_sq₀ dist_nonneg dist_nonneg).1 (by simpa using (dist51 hN hx hy hy' 1 1).1),
    by simpa using (dist51 hN hx hy hy' 1 0).2.2.symm⟩
/-- 构造dist所需见证 -/
theorem dist3 {Z:MSS → Γ} {Z':MSS → Δ} (h:Indep Z Z') {x y y':W.M.F} (hN:IsPolar x) (hx:StabFix Z x)
    (hy:StabFix Z' y) (hy':StabFix Z' y') :
    dist (APF.RMA.box x y) (APF.RMA.box x y') = dist y y' ∧ (APF.RMA.box x (APF.RMA.box y y')) = (APF.RMA.box (APF.RMA.box x y) y') :=
  let ⟨_, hB, hB'⟩ := h.rangeE
  dist21 hN (hx.on hB) (hy.exMvPEval hB') (hy'.exMvPEval hB')
/-- 推出IsPolar (APF.RMA.box x y) -/
theorem matH30 {B:InrD} {x y:W.M.F} (hN:IsPolar x) (hx:B.sr3 x) (hy:B.saMvP W y) (hN':IsPolar y) :
    IsPolar (APF.RMA.box x y) := fun p hp => (mat362 hN hx hy (hp.exMvPEval B)).trans_le (hN' p hp)
/-- 构造polyIff所需见证 -/
theorem polyIffMat {Z:MSS → Γ} {Z':MSS → Δ} (h:Indep Z Z') {x y:W.M.F} (hN:IsPolar x) (hx:StabFix Z x)
    (hy:StabFix Z' y):polyIff (APF.RMA.box x y) = polyIff y ∧ (IsPolar y → IsPolar (APF.RMA.box x y)) :=
  let ⟨B, hB, hB'⟩ := h.rangeE
  ⟨projcongr clAux2.1 clAux2.2 fun _ hp => mat362 hN (hx.on hB) (hy.exMvPEval hB') (IsRenamingInv.exMvPEval hp B),
    matH30 hN (hx.on hB) (hy.exMvPEval hB')⟩
/-- 验证和满足dist -/
theorem dist23 {B:InrD} {𝒦:Set W.M.F} (span19:BoxSum 𝒦) (hN: ∀ x ∈ 𝒦, IsPolar x ∧ B.sr3 x) {x x' y y':W.M.F}
    (hx:x ∈ 𝒦) (hx':x' ∈ 𝒦) (hy:B.saMvP W y) (hy':B.saMvP W y') :
    dist (APF.RMA.box x y) (APF.RMA.box x' y')^2 = dist x x'^2+dist y y'^2 ∧
    cPair (APF.RMA.box x y) (APF.RMA.box x' y') = cPair x x'+cPair y y' ∧ (APF.RMA.box (APF.RMA.box x y) (APF.RMA.box x' y')) = (APF.RMA.box (APF.RMA.box x x') (APF.RMA.box y y')) :=
  dist39 span19 B.cl4.1 (fun x hx _ hy => matEqZero8 (hN x hx).1 (hN x hx).2 hy) hx hx' hy hy'
/-- 验证和满足dist -/
theorem dist2 {Z:MSS → Γ} {Z':MSS → Δ} (h:Indep Z Z') {x x' y y':W.M.F} (hN:IsPolar x) (hN':IsPolar x')
    (hNLeM:IsPolar (APF.RMA.box x x')) (hx:StabFix Z x) (hx':StabFix Z x') (hy:StabFix Z' y) (hy':StabFix Z' y') :
    dist (APF.RMA.box x y) (APF.RMA.box x' y')^2 = dist x x'^2+dist y y'^2 ∧
    cPair (APF.RMA.box x y) (APF.RMA.box x' y') = cPair x x'+cPair y y' ∧ (APF.RMA.box (APF.RMA.box x y) (APF.RMA.box x' y')) = (APF.RMA.box (APF.RMA.box x x') (APF.RMA.box y y')) := by
  obtain ⟨B, hB, hB'⟩ := h.rangeE
  have flat := smulBoxGe x x'
  refine dist23 (B := B) ⟨flat.zero, flat.smul, flat.box⟩ ?_ ⟨1, 0, by simp⟩ ⟨0, 1, by simp⟩ (hy.exMvPEval hB')
    (hy'.exMvPEval hB')
  rintro _ ⟨a, b, rfl⟩
  exact ⟨clMat hN hN' hNLeM (fun p hp => ⟨hN.matEqZero10 (hx.monoLeft h.1) hp, hN'.matEqZero10 (hx'.monoLeft h.1) hp⟩) a b,
    (subrIsCl B).1.box _ ((subrIsCl B).1.smul a _ (hx.on hB)) _ ((subrIsCl B).1.smul b _ (hx'.on hB))⟩
omit [W.IsDense] in
/-- 选取函数B满足Disjoint -/
private theorem exSmSr {σ:Type} [Fintype σ] {Γ:σ → Type} {Z: ∀ α, MSS → Γ α} (h:MutuallyIndep Z) :
    ∃ B:σ → InrD, ∀ α, (∀ x:W.M.F, StabFix (Z α) x → (B α).sr3 x) ∧
      ∀ β ≠ α, ∀ x:W.M.F, StabFix (Z β) x → ∃ J, Disjoint (B α).I J ∧ RenamingDisjoint J ((B α).g⁻¹ • x) := by
  obtain ⟨g, I, hI, dep⟩ := h.pairwiseGtDisjoint
  have on: ∀ α (x:W.M.F), StabFix (Z α) x → RenamingDisjoint (I α) (g⁻¹⁻¹ • x) := fun α x hx => by
    rw [inv_inv]; exact (hx.smul g).renamingZ (dep α)
  exact ⟨fun α => ⟨g⁻¹, I α⟩, fun α => ⟨on α, fun β hβ x hx => ⟨I β, hI hβ.symm, on β x hx⟩⟩⟩
/-- 用foldr定义foldr5 -/
private def foldr5 {σ:Type} (l:List σ) (u:σ → W.M.F):W.M.F := (l.map u).foldr APF.RMA.box 0
omit [W.IsDense] in
/-- 核对c•foldr5 l u与数乘相等 -/
private theorem foldr22 {σ:Type} (l:List σ) (u:σ → W.M.F) (c:ℝ≥0) :
    c • foldr5 l u = foldr5 l fun α => c • u α := by
  induction l with
  | nil => exact RMA.valEqZero10 c
  | cons a l ih => exact (boxE c (u a) (foldr5 l u)).trans (congrArg _ ih)
omit [W.IsDense] in
/-- 对l归纳得foldr5 l u∈𝒦 -/
private theorem foldrMem2 {σ:Type} {𝒦:Set W.M.F} (h:BoxSum 𝒦) {l:List σ} {u:σ → W.M.F}
    (hu: ∀ α ∈ l, u α ∈ 𝒦):foldr5 l u ∈ 𝒦 := by
  induction l with
  | nil => exact h.zero
  | cons a l ih => exact h.box _ (hu a List.mem_cons_self) _ (ih fun α hα => hu α (List.mem_cons_of_mem a hα))
omit [W.IsDense] in
/-- 由ih推得foldr18 -/
private theorem foldr18 {σ:Type} {l:List σ} (hl:l.Nodup) {u:σ → W.M.F} {a:σ}
    (hu: ∀ β ≠ a, u β = 0):(a ∈ l → foldr5 l u = u a) ∧ (a ∉ l → foldr5 l u = 0) := by
  induction l with
  | nil => exact ⟨by simp, fun _ => rfl⟩
  | cons b l ih =>
    obtain ⟨hb, hl⟩ := List.nodup_cons.1 hl
    have e:foldr5 (b :: l) u = (APF.RMA.box (u b) (foldr5 l u)) := rfl
    rcases eq_or_ne b a with rfl | hNeA
    · exact ⟨fun _ => by rw [e, (ih hl).2 hb, boxEqTop], by simp⟩
    · simpa [e, hu b hNeA, hNeA.symm] using ih hl
/-- 对l归纳证映射保持IsPolar -/
private theorem nodupEqDist {σ:Type} {B:σ → InrD} {𝒦:σ → Set W.M.F} (span19: ∀ α, BoxSum (𝒦 α))
    (hN: ∀ α, ∀ x ∈ 𝒦 α, IsPolar x ∧ (B α).sr3 x) (off: ∀ α β, β ≠ α → ∀ x ∈ 𝒦 β, (B α).saMvP W x)
    {x x':σ → W.M.F} (hx: ∀ α, x α ∈ 𝒦 α) (hx': ∀ α, x' α ∈ 𝒦 α) {l:List σ} (hl:l.Nodup) :
    IsPolar (foldr5 l x) ∧ dist (foldr5 l x) (foldr5 l x')^2 = (l.map fun α => dist (x α) (x' α)^2).sum ∧
      cPair (foldr5 l x) (foldr5 l x') = (l.map fun α => cPair (x α) (x' α)).sum ∧
      (APF.RMA.box (foldr5 l x) (foldr5 l x')) = foldr5 l fun α => (APF.RMA.box (x α) (x' α)) := by
  induction l with
  | nil => exact ⟨fun p _ => (matEqZero2 p).le, by simp [foldr5], matEqZero2 _, boxEqTop _⟩
  | cons a l ih =>
    obtain ⟨ha, hl⟩ := List.nodup_cons.1 hl
    obtain ⟨i₁, i₂, i₃, i₄⟩ := ih hl
    have sumSm2: ∀ u:σ → W.M.F, (∀ α, u α ∈ 𝒦 α) → (B a).saMvP W (foldr5 l u) := fun u hu =>
      foldrMem2 (B a).cl4.1 fun β hβ => off a β (fun e => ha (e ▸ hβ)) _ (hu β)
    obtain ⟨p₁, p₂, p₃⟩ := dist23 (span19 a) (hN a) (hx a) (hx' a) (sumSm2 x hx) (sumSm2 x' hx')
    rw [i₂] at p₁
    rw [i₃] at p₂
    rw [i₄] at p₃
    exact ⟨matH30 (hN a _ (hx a)).1 (hN a _ (hx a)).2 (sumSm2 x hx) i₁, p₁, p₂, p₃⟩
/-- 化简证求和保持IsPolar -/
private theorem matEqDist2 {σ:Type} [Fintype σ] {Γ:σ → Type} {Z: ∀ α, MSS → Γ α} (h:MutuallyIndep Z)
    {𝒦:σ → Set W.M.F} (span19: ∀ α, BoxSum (𝒦 α)) (hN: ∀ α, ∀ x ∈ 𝒦 α, IsPolar x ∧ StabFix (Z α) x)
    {x x':σ → W.M.F} (hx: ∀ α, x α ∈ 𝒦 α) (hx': ∀ α, x' α ∈ 𝒦 α) :
    IsPolar (boxSum Finset.univ x) ∧ dist (boxSum Finset.univ x) (boxSum Finset.univ x')^2 = ∑ α, dist (x α) (x' α)^2 ∧
      cPair (boxSum Finset.univ x) (boxSum Finset.univ x') = ∑ α, cPair (x α) (x' α) ∧
      (APF.RMA.box (boxSum Finset.univ x) (boxSum Finset.univ x')) = boxSum Finset.univ fun α => (APF.RMA.box (x α) (x' α)) := by
  obtain ⟨B, hB⟩ := exSmSr (W := W) h
  simp only [← Finset.sum_map_toList]
  exact nodupEqDist span19 (fun α y hy => ⟨(hN α y hy).1, (hB α).1 y (hN α y hy).2⟩)
    (fun α β hβ y hy => let ⟨_, hd, hJA⟩ := (hB α).2 β hβ y (hN β y hy).2; hJA.exMvPEval hd) hx hx'
    (Finset.nodup_toList _)
/-- BoxSum对条件集的封闭性 -/
private theorem span152 {σ:Type} [Fintype σ] {Γ:σ → Type} {Z: ∀ α, MSS → Γ α} (h:MutuallyIndep Z)
    {𝒦:σ → Set W.M.F} (span19: ∀ α, BoxSum (𝒦 α)) (hN: ∀ α, ∀ x ∈ 𝒦 α, IsPolar x ∧ StabFix (Z α) x) :
    BoxSum {y | ∃ x:σ → W.M.F, (∀ α, x α ∈ 𝒦 α) ∧ y = boxSum Finset.univ x} := by
  have smul: ∀ (c:ℝ≥0) (x:σ → W.M.F), c • boxSum Finset.univ x = boxSum Finset.univ fun α => c • x α :=
    fun c x => foldr22 _ x c
  refine ⟨⟨fun _ => 0, fun α => (span19 α).zero, by simpa using smul 0 fun _ => 0⟩, ?_, ?_⟩
  · rintro c _ ⟨x, hx, rfl⟩
    exact ⟨_, fun α => (span19 α).smul c _ (hx α), smul c x⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨x', hx', rfl⟩
    exact ⟨_, fun α => (span19 α).box _ (hx α) _ (hx' α), (matEqDist2 h span19 hN hx hx').2.2.2⟩
/-- 由单调性证求和保持IsPolar -/
theorem matCondEqDist {σ:Type} [Fintype σ] {Γ:σ → Type} {Z: ∀ α, MSS → Γ α} {Z':MSS → Δ} (h:MutuallyIndep Z)
    (h':Indep (fun ω α => Z α ω) Z') {𝒦:σ → Set W.M.F} (span19: ∀ α, BoxSum (𝒦 α))
    (hN: ∀ α, ∀ x ∈ 𝒦 α, IsPolar x ∧ StabFix (Z α) x) {x x':σ → W.M.F} (hx: ∀ α, x α ∈ 𝒦 α) (hx': ∀ α, x' α ∈ 𝒦 α)
    {y y':W.M.F} (hy:StabFix Z' y) (hy':StabFix Z' y') :
    IsPolar (boxSum Finset.univ x) ∧
    dist (APF.RMA.box (boxSum Finset.univ x) y) (APF.RMA.box (boxSum Finset.univ x') y')^2 = ∑ α, dist (x α) (x' α)^2+dist y y'^2 ∧
    cPair (APF.RMA.box (boxSum Finset.univ x) y) (APF.RMA.box (boxSum Finset.univ x') y') = ∑ α, cPair (x α) (x' α)+cPair y y' ∧
    (APF.RMA.box (boxSum Finset.univ x) (boxSum Finset.univ x')) = boxSum Finset.univ fun α => (APF.RMA.box (x α) (x' α)) := by
  obtain ⟨B, hB, hB'⟩ := h'.rangeE
  obtain ⟨i₁, i₂, i₃, i₄⟩ := matEqDist2 h span19 hN hx hx'
  have on: ∀ z ∈ {y | ∃ x:σ → W.M.F, (∀ α, x α ∈ 𝒦 α) ∧ y = boxSum Finset.univ x}, IsPolar z ∧ B.sr3 z := by
    rintro _ ⟨u, hu, rfl⟩
    exact ⟨(matEqDist2 h span19 hN hu hu).1, (subrIsCl B).1.spanA fun α _ =>
      ((hN α _ (hu α)).2.mono (Z' := fun ω α => Z α ω) fun _ _ e => congrFun e α).on hB⟩
  obtain ⟨p₁, p₂, -⟩ := dist23 (span152 h span19 hN) on ⟨x, hx, rfl⟩ ⟨x', hx', rfl⟩ (hy.exMvPEval hB') (hy'.exMvPEval hB')
  exact ⟨i₁, i₂ ▸ p₁, i₃ ▸ p₂, i₄⟩
/-- 选取𝒦满足SmulInfixl -/
theorem matCondMem {σ:Type} [Fintype σ] {Γ:σ → Type} {Z: ∀ α, MSS → Γ α} (h:MutuallyIndep Z) {x:σ → W.M.F}
    (hx: ∀ α, IsPolar (x α) ∧ StabFix (Z α) (x α)): ∃ 𝒦:Set W.M.F, SmulInfixl 𝒦 ∧ (∀ α, x α ∈ 𝒦) ∧ ∀ y ∈ 𝒦, IsPolar y := by
  classical
  have hN: ∀ α, ∀ y ∈ Set.range fun c:ℝ≥0 => c • x α, IsPolar y ∧ StabFix (Z α) y := by
    rintro α _ ⟨c, rfl⟩
    exact ⟨(hx α).1.smul c, (smMatCl (Z α)).1.smul c _ (hx α).2⟩
  have mvPEqLam := fun α => rangeGe (x α)
  have cone := span152 h mvPEqLam hN
  refine ⟨_, ⟨cone.zero, cone.smul, cone.box, ?_⟩, fun α => ?_, ?_⟩
  · rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hvAux, rfl⟩ _ ⟨w, hw, rfl⟩
    rw [(matEqDist2 h mvPEqLam hN hu hvAux).2.2.2, (matEqDist2 h mvPEqLam hN hw fun α => (mvPEqLam α).box _ (hu α) _ (hvAux α)).2.2.1,
      (matEqDist2 h mvPEqLam hN hw hu).2.2.1, (matEqDist2 h mvPEqLam hN hw hvAux).2.2.1, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α _ => ?_
    obtain ⟨a, ha⟩ := hu α
    obtain ⟨b, hb⟩ := hvAux α
    rw [← ha, ← hb, add5, matE2, matE2, matE2, NNReal.coe_add, add_mul]
  · refine ⟨fun β => if β = α then x β else 0, fun β => ?_, ?_⟩
    · beta_reduce
      split_ifs
      exacts [⟨1, one_smul _ _⟩, (mvPEqLam β).zero]
    · exact (((foldr18 (u := fun β => if β = α then x β else 0) (a := α) (Finset.nodup_toList Finset.univ) fun β hβ => ite_eq_right hβ).1 (by simp)).trans
        (ite_eq_left rfl)).symm
  · rintro _ ⟨u, hu, rfl⟩
    exact (matEqDist2 h mvPEqLam hN hu hu).1
/-- 构造L2F.stepCan所需见证 -/
theorem mat58 {B:InrD} {a a' y:W.M.F} (h:L2F.IsOpp a a') (ha:IsPolar a ∧ B.sr3 a) (ha':IsPolar a' ∧ B.sr3 a')
    (hy:B.saMvP W y):L2F.stepCan a a' y ∧ cPair a y = 0 ∧ cPair a' y = 0 := by
  have e := matEqZero8 ha.1 ha.2 hy
  have e' := matEqZero8 ha'.1 ha'.2 hy
  exact ⟨(h.sEqStep y).2 (by rw [matE y, matE y, e, e', add_zero]), e, e'⟩
/-- 构造L2F.stepCan所需见证 -/
theorem mat97 {a a' p:W.M.F} (h:L2F.IsOpp a a') (ha:IsPolar a ∧ SmSz2 a) (ha':IsPolar a' ∧ SmSz2 a')
    (hp:IsRenamingInv p):L2F.stepCan a a' p ∧ cPair a p = 0 ∧ cPair a' p = 0 := by
  have e := ha.1.matEqZero10 ha.2 hp
  have e' := ha'.1.matEqZero10 ha'.2 hp
  exact ⟨(h.sEqStep p).2 (by rw [matE p, matE p, e, e', add_zero]), e, e'⟩
/-- 用hx推出IsPolar -/
theorem mat5 {a a' x:W.M.F} (h:L2F.IsOpp a a') (ha:IsPolar a ∧ SmSz2 a) (ha':IsPolar a' ∧ SmSz2 a')
    (hx:IsPolar x) (hk:L2F.stepCan a a' x) (c:ℝ≥0):IsPolar (APF.RMA.box x (c • a)) ∧ IsPolar (APF.RMA.box x (c • a')) := by
  have h':L2F.IsOpp a' a := (boxMidEqL a' a).trans h
  refine ⟨fun p hp => ?_, fun p hp => ?_⟩ <;> obtain ⟨k, e, e'⟩ := mat97 h ha ha' hp
  · rw [mat1050 h (evalIffSmul2 h hk) (evalIffSmul2 h k), e, mul_zero, add_zero]
    exact hx p hp
  · rw [mat1050 h' (evalIffSmul2 h hk).symm (evalIffSmul2 h k).symm, e', mul_zero, add_zero]
    exact hx p hp
/-- 用和刻画L2F.stepCan -/
theorem evalE5 {B:InrD} {x ptSm:W.M.F} (hx:IsPolar x ∧ B.sr3 x) (hxc:IsPolar ptSm ∧ B.sr3 ptSm) (h:(APF.RMA.box x ptSm) = B.top W) :
    L2F.IsOpp x (APF.RMA.box ptSm (B.exAlgClos W)) ∧ IsPolar (APF.RMA.box ptSm (B.exAlgClos W)) ∧ B.sr3 (APF.RMA.box ptSm (B.exAlgClos W)) ∧
    ∀ u, B.sr3 u → (L2F.stepCan x (APF.RMA.box ptSm (B.exAlgClos W)) u ↔ cPair u (B.top W) ≤ cPair u x+cPair u ptSm) := by
  have topA:(APF.RMA.box (B.exAlgClos W) (B.top W)) = 0 := (boxMidEqL _ _).trans B.topA
  have par: ∀ u:W.M.F, B.sr3 u → BindD (B.exAlgClos W) (B.top W) u := fun u hu =>
    (evalIffSmul2 B.topA (InrD.topA3 hu)).symm
  have valEqZero32:L2F.IsOpp x (APF.RMA.box ptSm (B.exAlgClos W)) := by
    rw [L2F.IsOpp, ← BindD.elimA topA (par x hx.2) (par ptSm hxc.2), h]
    exact B.topA
  refine ⟨valEqZero32, ?_, (subrIsCl B).1.box _ hxc.2 _ B.srTop.2, fun u hu => ?_⟩
  · simpa using (mat5 B.topA ⟨B.top2.1, B.srTop.1.monoLeft⟩ ⟨B.top2.2, B.srTop.2.monoLeft⟩ hxc.1
      (InrD.topA3 hxc.2) 1).2
  · have h₁ := matBd u x ptSm
    have h₂:cPair u (B.exAlgClos W)+cPair u (B.top W) = 0 := par u hu
    rw [h] at h₁
    rw [valEqZero32.sEqStep, BindD.matBd topA (par ptSm hxc.2) (par u hu)]
    constructor <;> intro <;> linarith
/-- 改写得IsPolar x -/
theorem matH4 (h:IndepMultiply PathP.FSF W.F) {x:W.M.F} (hx:x.mom1 = 0):IsPolar x := fun p hp => by
  have dense: ∀ S:W.M.Sub Unit, S ∈ W.M.genCl W.stepSubsps Unit := fun S =>
    GsGeo.IsDense.dense (W := W) Unit ▸ Set.mem_univ S
  have e:p = p.negShift.shift p.mom1 := by rw [L2F.negShift, L2F.natAbsE, neg_add_cancel, L2F.natAbsEqX]
  rw [e, W.valEqZero97 h dense p hp, L2F.matE26, hx, matEqZero, mul_zero, add_zero]
end APF.ResGeo
end
end

/- P.M36795 -/
section
open scoped NNReal
noncomputable section
namespace APF.ResGeo.DependsA
open RMA CAT0
variable {Γ Δ Θ:Type}
/-- 素幂滤过中有DetBy Z Z -/
theorem smInjSm (Z:MSS → Γ):DetBy Z Z := fun _ _ e => e
/-- 由同余性得DetBy Z (pairV Z Z') -/
theorem smInj (Z:MSS → Γ) (Z':MSS → Δ):DetBy Z (pairV Z Z') := fun _ _ e => congrArg Prod.fst e
/-- 由同余性得DetBy Z' (pairV Z Z') -/
theorem smInj2 (Z:MSS → Γ) (Z':MSS → Δ):DetBy Z' (pairV Z Z') := fun _ _ e => congrArg Prod.snd e
/-- 由同余性验证DetBy -/
theorem dependsGt (f:Γ → Δ) (Z:MSS → Γ):DetBy (fun ω => f (Z ω)) Z := fun _ _ e => congrArg f e
/-- 由单调性得Indep Z Y -/
theorem indep14 {Z:MSS → Γ} {Y:MSS → Δ} {Y':MSS → Θ} (h:Indep Z (pairV Y Y')):Indep Z Y :=
  h.mono (smInjSm Z) (smInj Y Y')
/-- 由单调性得Indep Z Y' -/
theorem indep13 {Z:MSS → Γ} {Y:MSS → Δ} {Y':MSS → Θ} (h:Indep Z (pairV Y Y')):Indep Z Y' :=
  h.mono (smInjSm Z) (smInj2 Y Y')
/-- 选取g满足DependsOn -/
theorem pairwiseGtDisjoint {Z:MSS → Γ} {Z':MSS → Δ} (h:Indep Z Z'): ∃ (g:MixRen) (I I':Finset MAI),
    Disjoint I I' ∧ DependsOn (moveVar g Z) (I:Set MAI) ∧ DependsOn (moveVar g Z') (I':Set MAI) := by
  obtain ⟨B, hB, hB'⟩ := h.rangeE
  have back: ∀ {Θ:Type} {Y:SampPart MAI} {V:MSS → Θ}, Y.move B.g.1 ≤ Setoid.ker V →
      Y ≤ Setoid.ker (moveVar B.g⁻¹ V) := fun {_ Y V} e => by
    rw [← SampPart.moveIff B.g.1, setoidEqInr, ← SampPart.move_mul, ← Subgroup.coe_mul, mul_inv_cancel]
    exact e
  obtain ⟨A, hA⟩ := (hB'.1.locA B.g⁻¹).exElimInrSr
  exact ⟨B.g⁻¹, B.I, A \ B.I, Finset.disjoint_sdiff, dependsIffInr.2 (back hB),
    dependsIffInr.2 ((valBd8 A B.I).le.trans (sup_le hA (back hB'.2)))⟩
/-- 素幂滤过中有DependsOn Z' I -/
theorem dependsOn6 {Z:MSS → Γ} {Z':MSS → Δ} {I:Set MAI} (h:DependsOn Z I) (h':DetBy Z' Z) :
    DependsOn Z' I := fun _ _ e => h' _ _ (h e)
/-- 验证moveVar满足DetBy -/
theorem loc14 {Z:MSS → Γ} {Z':MSS → Δ} (h:DetBy Z' Z) (g:MixRen):DetBy (moveVar g Z') (moveVar g Z) :=
  fun _ _ e => h _ _ e
variable [Fintype Γ]
/-- 逐点证使moveVar g E与E'相等 -/
theorem algNumsEqConj {E E':MSS → Γ} {Z:MSS → Δ} (hE:LocU E) (hEImpl:LocU E') (h:Indep E Z) (h':Indep E' Z) :
    ∃ g:MixRen, moveVar g E = E' ∧ moveVar g Z = Z := by
  obtain ⟨g, hg⟩ := conj' (hE.1.evalEqZero h.2.1) (hEImpl.1.evalEqZero h.2.1) fun c => by
    simp only [Prod.ext_iff]
    rw [h.2.2, h'.2.2, hE.2, hEImpl.2]
  exact ⟨g, funext fun ω => congrArg Prod.fst (congrFun hg ω), funext fun ω => congrArg Prod.snd (congrFun hg ω)⟩
/-- 改写得radius (x E)=radius (x E') -/
theorem conjHEEq {K:Type} [Field K] {W:GsGeo K} {x:(MSS → Γ) → W.M.F} (hx:Eqv x) {E E':MSS → Γ}
    (hE:LocU E) (hEImpl:LocU E'):radius (x E) = radius (x E') := by
  obtain ⟨g, rfl⟩ := conj' hE.1 hEImpl.1 fun c => by rw [hE.2, hEImpl.2]
  rw [← hx g E hE, radius, radius, ← dist_smul g, valEqZero4]
variable [AddCommGroup Γ]
/-- 素幂滤过中传递LocU条件 -/
theorem shift {E:MSS → Γ} {Z:MSS → Δ} (hE:LocU E) (h:Indep E Z) (κ:Δ → Γ) :
    LocU (fun ω => E ω+κ (Z ω)) ∧ Indep (fun ω => E ω+κ (Z ω)) Z :=
  h.mvPDvdEval hE fun z => Equiv.addRight (κ z)
/-- 要求LeadInlCarrier含indAA及indA2 -/
structure LeadInlCarrier (A D:MSS → Γ) (Z:MSS → Δ):Prop where
  indAA:LocU A
  indA2:LocU D
  indA:Indep A (pairV D Z)
  valueEqZero_69:Indep D Z
/-- 推出∃D,LeadInlCarrier A D Z -/
theorem qEqZero {A:MSS → Γ} {Z:MSS → Δ} (hA:LocU A) (h:Indep A Z): ∃ D, LeadInlCarrier A D Z := by
  obtain ⟨D, hD, ind⟩ := isRatLeSqrt Γ (hA.1.evalEqZero h.2.1)
  exact ⟨D, hA, hD, (ind.elimA h).2, indep13 ind⟩
namespace LeadInlCarrier
variable {A D:MSS → Γ} {Z:MSS → Δ} (h:LeadInlCarrier A D Z)
include h
omit [AddCommGroup Γ] in
/-- 推出Indep D (pairV A Z) -/
theorem indep8:Indep D (pairV A Z) := (h.indA.elimA h.valueEqZero_69).2
omit [AddCommGroup Γ] in
/-- 素幂滤过中有Indep A Z -/
theorem indep21:Indep A Z := indep13 h.indA
omit [AddCommGroup Γ] in
/-- 推出LocU (pairV A D) -/
theorem valE2:LocU (pairV A D) := indepIff.2 ⟨h.indAA, h.indA2, indep14 h.indA⟩
/-- 构造LeadInlCarrier所需见证 -/
theorem left (κ:Γ × Δ → Γ):LeadInlCarrier (fun ω => A ω+κ (D ω, Z ω)) D Z :=
  ⟨(shift h.indAA h.indA κ).1, h.indA2, (shift h.indAA h.indA κ).2, h.valueEqZero_69⟩
/-- 构造LeadInlCarrier所需见证 -/
theorem right (κ:Δ → Γ):LeadInlCarrier A (fun ω => D ω+κ (Z ω)) Z :=
  ⟨h.indAA, (shift h.indA2 h.valueEqZero_69 κ).1,
    h.indA.mono (smInjSm A) (dependsGt (fun p:Γ × Δ => (p.1+κ p.2, p.2)) (pairV D Z)),
    (shift h.indA2 h.valueEqZero_69 κ).2⟩
end LeadInlCarrier
end APF.ResGeo.DependsA
end
end

/- P.M94947 -/
section
open Filter Topology
open scoped NNReal
noncomputable section
namespace APF.ResGeo.DependsA
open RMA CAT0
section Cone
variable {X:Type} [MetricSpace X] [RMA X] [CAT0 X] {𝒦:Set X}
/-- 比较radius第1参数的影响 -/
theorem projBd (h:BoxSum 𝒦) (hc:IsClosed 𝒦) {z z':X} (e: ∀ u ∈ 𝒦, cPair z u ≤ cPair z' u) :
    radius (proj 𝒦 z) ≤ radius (proj 𝒦 z') := by
  obtain ⟨mem, sq, -⟩ := projE h hc z
  have h₁ := (projE h hc z').2.2.1 _ mem
  have h₂ := (le_abs_self _).trans (matLeMul (proj 𝒦 z') (proj 𝒦 z))
  have h₃ := e _ mem
  refine le_of_not_gt fun lt => ?_
  nlinarith [valNN (proj 𝒦 z')]
/-- 双向比较得proj 𝒦 z=u -/
theorem projEqU (h:BoxSum 𝒦) (hc:IsClosed 𝒦) {z u:X} (hu:u ∈ 𝒦) (e: ∀ v ∈ 𝒦, cPair z v ≤ cPair u v)
    (e':radius u^2 ≤ cPair z u):proj 𝒦 z = u := by
  have short := projBd h hc e
  rw [projEqX (h.projSmul hc) hu] at short
  have opTgt := (projE h hc z).2.2.2.2 u hu
  have sq := pow_le_pow_left₀ (valNN _) short 2
  exact (dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith) (sq_nonneg _)))).symm
/-- 环化简，把幂化为和 -/
theorem powEqProj (h:BoxSum 𝒦) (hc:IsClosed 𝒦) (z:X) :
    radius z^2 = radius (proj 𝒦 z)^2+dist z (proj 𝒦 z)^2 := by
  rw [intIoi, (projE h hc z).2.1]
  ring
end Cone
section Hull
variable {X:Type} [MulAction MixRen X] [MetricSpace X] [RMA X] [CAT0 X] [IsIsometricSMul MixRen X]
  [SMulCommClass MixRen ℝ≥0 X] {Δ:Type}
/-- 用交定义sg23 -/
def sg23 (Z:MSS → Δ) (J:Finset MAI):Subgroup MixRen :=
  adjLeSm (Setoid.ker Z) ⊓ (sgEquiv7 J).subgroupOf (renamingGroup MAI)
/-- 按定义证属于sg23的判据 -/
theorem sgIffLoc {Z:MSS → Δ} {J:Finset MAI} {g:MixRen}:g ∈ sg23 Z J ↔ moveVar g Z = Z ∧ Renaming g.1 J :=
  and_congr setoidIff2.symm Iff.rfl
/-- 用外延性证sg23 Z J有限 -/
theorem sg26 (Z:MSS → Δ) (J:Finset MAI):Finite (sg23 Z J) :=
  haveI := sgEquiv11 J
  Finite.of_injective (fun g:sg23 Z J => (⟨g.1.1, g.2.2⟩:sgEquiv7 J)) fun _ _ e =>
    Subtype.ext (Subtype.ext (congrArg (fun s:sgEquiv7 J => s.1) e))
/-- 用外延性得stabProj Z y∈A -/
theorem aMem9 {I I₀:Finset MAI} (hd:Disjoint I I₀) {Z:MSS → Δ} (hZImpl:DependsOn Z (I:Set MAI))
    {y:X} (hy:RenamingDisjoint I y) {A:Set X} (hA:ClNonemp A)
    (h: ∀ (g:MixRen) (J:Finset MAI), moveVar g Z = Z → Renaming g.1 J → Disjoint J I₀ → g • y ∈ A) :
    stabProj Z y ∈ A := by
  let F:Finset MAI → Set X := fun J => {v | ∀ g ∈ sg23 Z (J \ I₀), g • v = v}
  have cc: ∀ J, ClNonemp (F J) := fun J => (cl2 _).1.projSmul (cl2 _).2
  have anti:Antitone F := fun J J' hJA v hvAux g hg =>
    hvAux g (sgIffLoc.2 ((sgIffLoc.1 hg).imp_right fun r => r.mono (Finset.sdiff_subset_sdiff hJA le_rfl)))
  have inter: ⋂ J, F J = {v:X | ∀ (g:MixRen) (J:Finset MAI), moveVar g Z = Z → Renaming g.1 J →
      Disjoint J I₀ → g • v = v} := by
    refine Set.ext fun v => ⟨fun hvAux g J hg r hJA => Set.mem_iInter.1 hvAux J g (sgIffLoc.2 ⟨hg, ?_⟩),
      fun hvAux => Set.mem_iInter.2 fun J g hg =>
        hvAux g _ (sgIffLoc.1 hg).1 (sgIffLoc.1 hg).2 Finset.sdiff_disjoint⟩
    rwa [Finset.sdiff_eq_self_of_disjoint hJA]
  have lim := tendstoGtProj cc anti ⟨0, Set.mem_iInter.2 fun J g _ => valEqZero4 g⟩ y
  rw [inter, projLoc hd hZImpl hy] at lim
  refine hA.closed.mem_of_tendsto lim (.of_forall fun J => ?_)
  have := sg26 Z (J \ I₀)
  let _ := Fintype.ofFinite (sg23 Z (J \ I₀))
  have:IsIsometricSMul (sg23 Z (J \ I₀)) X := ⟨fun g => isometry_smul X g.1⟩
  have fixed:F J = MulAction.fixedPoints (sg23 Z (J \ I₀)) X :=
    Set.ext fun v => ⟨fun hvAux g => hvAux g.1 g.2, fun hvAux g hg => hvAux ⟨g, hg⟩⟩
  rw [fixed, ← univEqProj]
  refine kMem3 _ _ _ (fun _ _ => by positivity) (by simp) hA fun g _ => ?_
  exact h g.1 _ (sgIffLoc.1 g.2).1 (sgIffLoc.1 g.2).2 Finset.sdiff_disjoint
end Hull
variable {K:Type} [Field K] {W:GsGeo K} [W.IsDense] {Γ Δ:Type} {I I':Finset MAI}
/-- 将dist值化为dist y y' -/
theorem dist112 {x y y':W.M.F} (hN:IsPolar x) (hx:RenamingDisjoint I x) (hy:StepIntg W I y)
    (hy':StepIntg W I y'):dist (APF.RMA.box x y) (APF.RMA.box x y') = dist y y' := by
  have one: ∀ v:W.M.F, (InrD.cardLeMul I).g⁻¹ • v = v := fun v => by rw [InrD.cardLeMul, inv_one, one_smul]
  exact (dist21 (B := InrD.cardLeMul I) hN ((one x).symm ▸ hx :) ((one y).symm ▸ hy :) ((one y').symm ▸ hy' :)).1
set_option maxHeartbeats 800000 in
/-- 验证条件集满足ClNonemp -/
theorem matBd166 {x y:W.M.F} (hN:IsPolar x) (hx:RenamingDisjoint I x) (hy:StepIntg W I y) (u:W.M.F) :
    ClNonemp {w | StepIntg W I w ∧ cPair (APF.RMA.box x y) u ≤ cPair (APF.RMA.box x w) u} := by
  obtain ⟨cone, closed⟩ := cl5 (W := W) I
  have cont:Continuous fun w:W.M.F => cPair (APF.RMA.box x w) u :=
    contGtMat.comp ((contGt.comp (continuous_const.prodMk continuous_id)).prodMk continuous_const)
  refine ⟨closed.inter (isClosed_le continuous_const cont), ?_, y, hy, le_rfl⟩
  intro w hw w' hw' t ht
  have mem := (cone.projSmul closed).convex w hw.1 w' hw'.1 t ht
  have midMem:(APF.RMA.box x (geodesicPt w w' t)) = geodesicPt (APF.RMA.box x w) (APF.RMA.box x w') t := by
    refine pId ht ?_ ?_
    · rw [dist112 hN hx hw.1 mem, dist112 hN hx hw.1 hw'.1, dist13 w w' ht]
    · rw [dist112 hN hx mem hw'.1, dist112 hN hx hw.1 hw'.1, dist16 w w' ht]
  have mat170 := mat147 u (APF.RMA.box x w) (APF.RMA.box x w') t ht
  refine ⟨mem, ?_⟩
  rw [midMem, matE _ u, matE _ u]
  have h₁ := hw.2
  have h₂ := hw'.2
  rw [matE _ u, matE _ u] at h₁ h₂
  nlinarith [ht.1, ht.2]
/-- 比较cPair第1参数的影响 -/
theorem matBd100 (hd:Disjoint I I') {Z':MSS → Δ} (hZ':DependsOn Z' (I':Set MAI)) {x y u:W.M.F}
    (hN:IsPolar x) (hx:RenamingDisjoint I x) (hy:RenamingDisjoint I' y)
    (hu: ∀ (g:MixRen) (J:Finset MAI), moveVar g Z' = Z' → Renaming g.1 J → Disjoint J I → g • u = u) :
    cPair (APF.RMA.box x y) u ≤ cPair (APF.RMA.box x (stabProj Z' y)) u := by
  refine (aMem9 hd.symm hZ' hy (matBd166 hN hx (hy.exMvPEval hd) u) fun g J hg r hJA => ?_).2
  refine ⟨(hy.exMvPEval hd).g r hJA.symm, le_of_eq ?_⟩
  rw [← mat11 g, isoWithEq, hx g J r hJA.symm, hu g J hg r hJA]
/-- 把projMat化为APF.RMA.box -/
theorem projEqPolyIff2 (hd:Disjoint I I') {x y:W.M.F} (hN:IsPolar x) (hx:RenamingDisjoint I x) (hy:RenamingDisjoint I' y) :
    projMat I (APF.RMA.box x y) = (APF.RMA.box x (polyIff y)) := by
  obtain ⟨cone, closed⟩ := clA (X := W.M.F) I
  obtain ⟨inv, sq, -⟩ := projE clAux2.1 clAux2.2 y
  have suppE:cPair x (polyIff y) = 0 := hN.matEqZero10 ⟨I, hx⟩ inv
  refine projEqU cone closed (cone.box _ hx _ fun g _ _ _ => inv g) (fun v hvAux => ?_) ?_
  · rw [← polyIffE2 ()]
    exact matBd100 hd (fun _ _ _ => rfl) hN hx hy fun g J _ r hJA => hvAux g J r hJA.symm
  · have h₁ := matBd (APF.RMA.box x y) x (polyIff y)
    have h₂ := matBd x x y
    have h₃ := matBd (polyIff y) x y
    rw [matEqPow, matEqZero6 hd hN hx hy, matE] at h₂
    rw [matE _ x, suppE, matE _ y, matE (polyIff y)] at h₃
    rw [powEqMat, suppE]
    change cPair y (polyIff y) = radius (polyIff y)^2 at sq
    linarith
end APF.ResGeo.DependsA
end
end

/- P.M80661 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA CAT0 DependsA
variable {K:Type} [Field K] {W:GsGeo K} {Γ Δ Θ Γ' Δ':Type}
/-- 用δ控制距离 -/
def IndepDist [Fintype Γ] [AddCommGroup Γ] (δ:ℝ) (x:(MSS → Γ) → W.M.F) (Z:MSS → Δ) (f:Δ → Γ)
    (y:W.M.F):Prop :=
  ∀ E, LocU E → Indep E Z → dist (APF.RMA.box (x (fun ω => E ω+f (Z ω))) y) (APF.RMA.box (x E) y) ≤ δ
/-- 用δ控制距离 -/
def DistSm [Fintype Γ] [AddCommGroup Γ] (δ:ℝ) (x y:(MSS → Γ) → W.M.F):Prop :=
  ∀ E E', LocU (pairV E E') → dist (APF.RMA.box (x (fun ω => E ω+E' ω)) (y E')) (APF.RMA.box (x E) (y E')) ≤ δ
/-- 要求核对APF.RMA.box的等式 -/
def Le [Fintype Γ] [AddCommGroup Γ] (x y:(MSS → Γ) → W.M.F):Prop :=
  ∀ E E', LocU (pairV E E') → (APF.RMA.box (x (fun ω => E ω+E' ω)) (y E')) = (APF.RMA.box (x E) (y E'))
/-- 要求CtrEqv含eqv等字段 -/
structure CtrEqv [Fintype Γ] (x:(MSS → Γ) → W.M.F):Prop where
  eqv:Eqv x
  isCentered: ∀ E, LocU E → IsPolar (x E)
variable [W.IsDense]
/-- 化简证核对box对cPair的影响 -/
private theorem mat167 {Z:MSS → Γ} {Z':MSS → Δ} (h:Indep Z Z') {x y u:W.M.F} (hN:IsPolar x) (hx:StabFix Z x)
    (hy:StabFix Z' y) (hu:StabFix Z' u):cPair (APF.RMA.box x y) u = cPair y u := by
  have zero:IsPolar (0:W.M.F) := fun p _ => (matEqZero2 p).le
  simpa using (dist2 h hN zero ((boxEqTop x).symm ▸ hN) hx (smMatCl Z).1.zero hy hu).2.1
/-- 用距离控制差 -/
private theorem distBd273 {I I':Finset MAI} (hd:Disjoint I I') {Z:MSS → Γ} {Z':MSS → Δ}
    (hZImpl:DependsOn Z (I:Set MAI)) (hZ':DependsOn Z' (I':Set MAI)) {x y u:W.M.F} (hx:RenamingDisjoint I x)
    (hy:RenamingDisjoint I' y) (hN:IsPolar x) (hu:StabFix (pairV Z Z') u) :
    dist x (stabProj Z x)-radius (polyIff y) ≤ dist (APF.RMA.box x y) u := by
  have cc := (smMatCl (X := W.M.F) Z).1.projSmul (smMatCl Z).2
  have evalBd := (lipschitzProj ((clA (X := W.M.F) I).1.projSmul (clA I).2)).dist_le_mul (APF.RMA.box x y) u
  change dist (projMat I _) (projMat I _) ≤ _ at evalBd
  rw [projEqPolyIff2 hd hN hx hy, projMatE hd hZImpl hZ' hu, NNReal.coe_one, one_mul] at evalBd
  have opTgt:dist x (stabProj Z x) ≤ dist x (stabProj Z u) := distBd14 cc x (projMem cc u)
  have triA := dist_triangle x (APF.RMA.box x (polyIff y)) (stabProj Z u)
  rw [dist4] at triA
  linarith
/-- 以乘2的积约束幂 -/
theorem distBd140 {I I':Finset MAI} (hd:Disjoint I I') {Z:MSS → Γ} {Z':MSS → Δ} (hZImpl:DependsOn Z (I:Set MAI))
    (hZ':DependsOn Z' (I':Set MAI)) {x y:W.M.F} (hx:RenamingDisjoint I x) (hy:RenamingDisjoint I' y) (hN:IsPolar x)
    (hN₀:IsPolar (stabProj Z x)):dist (stabProj (pairV Z Z') (APF.RMA.box x y)) (APF.RMA.box (stabProj Z x) (stabProj Z' y))^2 ≤
      2*dist x (stabProj Z x)*radius (polyIff (stabProj Z' y)) := by
  obtain ⟨cone, closed⟩ := smMatCl (X := W.M.F) (pairV Z Z')
  obtain ⟨fx, mvPBd2, -⟩ := projE (smMatCl Z).1 (smMatCl Z).2 x
  obtain ⟨xEqZero, subIsSymm, -⟩ := projE (smMatCl Z').1 (smMatCl Z').2 y
  have pxA := powEqProj (smMatCl Z).1 (smMatCl Z).2 x
  change StabFix Z (stabProj Z x) at fx
  change StabFix Z' (stabProj Z' y) at xEqZero
  change cPair x (stabProj Z x) = radius (stabProj Z x)^2 at mvPBd2
  change cPair y (stabProj Z' y) = radius (stabProj Z' y)^2 at subIsSymm
  change _ = radius (stabProj Z x)^2+dist x (stabProj Z x)^2 at pxA
  generalize hx₀:stabProj Z x = x₀ at *
  generalize hy₀:stabProj Z' y = y₀ at *
  have hRenamingZ := fx.renamingZ hZImpl
  have sr81 := xEqZero.renamingZ hZ'
  have step₁:radius (stabProj (pairV Z Z') (APF.RMA.box x y)) ≤ radius (stabProj (pairV Z Z') (APF.RMA.box x y₀)) :=
    projBd cone closed fun u hu => hy₀ ▸ matBd100 hd hZ' hN hx hy fun g J hg r hJA =>
      hu g (funext fun ω => Prod.ext (congrFun (Renaming.zId2 r hJA hZImpl) ω) (congrFun hg ω))
  have signE := distBd273 hd hZImpl hZ' hx sr81 hN (projMem (cone.projSmul closed) (APF.RMA.box x y₀))
  have pyA := powEqProj cone closed (APF.RMA.box x y₀)
  rw [hx₀] at signE
  rw [powEqMat, matEqZero6 hd hN hx sr81] at pyA
  have step₂:radius (stabProj (pairV Z Z') (APF.RMA.box x y₀))^2 ≤
      radius x₀^2+radius y₀^2+2*dist x x₀*radius (polyIff y₀) := by
    have a₀:0 ≤ dist x x₀ := dist_nonneg
    have b₀ := valNN (polyIff y₀)
    have d₀:0 ≤ dist (APF.RMA.box x y₀) (proj {y | StabFix (pairV Z Z') y} (APF.RMA.box x y₀)) := dist_nonneg
    rw [stabProj]
    rcases le_total (dist x x₀) (radius (polyIff y₀)) with h | h <;> nlinarith
  have hMatTop:radius x₀^2+radius y₀^2 ≤ cPair (APF.RMA.box x y) (APF.RMA.box x₀ y₀) := by
    have h₁ := matBd (APF.RMA.box x y) x₀ y₀
    have h₂ := matBd x₀ x y
    have h₃ := matBd y₀ x y
    rw [matEqZero6 hd hN₀ hRenamingZ hy, matE x₀, matE x₀] at h₂
    rw [matE y₀, matE y₀, matE y₀, matEqZero6 hd hN hx sr81] at h₃
    linarith
  have mem:(APF.RMA.box x₀ y₀) ∈ {v:W.M.F | StabFix (pairV Z Z') v} :=
    cone.box _ (fx.mono (smInj Z Z')) _ (xEqZero.mono (smInj2 Z Z'))
  have opTgt := (projE cone closed (APF.RMA.box x y)).2.2.2.2 _ mem
  rw [powEqMat, matEqZero6 hd hN₀ hRenamingZ sr81, dist_comm] at opTgt
  have sq := pow_le_pow_left₀ (valNN _) step₁ 2
  rw [stabProj] at sq ⊢
  linarith
/-- 以乘2的积约束幂 -/
theorem distBd55 {Z₁:MSS → Γ'} {Z₂:MSS → Δ'} (h:Indep Z₁ Z₂) {Z:MSS → Γ} {Z':MSS → Δ} (hZImpl:DetBy Z Z₁)
    (hZ':DetBy Z' Z₂) {x y:W.M.F} (hx:StabFix Z₁ x) (hy:StabFix Z₂ y) (hN:IsPolar x) (hN₀:IsPolar (stabProj Z x)) :
    dist (stabProj (pairV Z Z') (APF.RMA.box x y)) (APF.RMA.box (stabProj Z x) (stabProj Z' y))^2 ≤
      2*dist x (stabProj Z x)*radius (polyIff (stabProj Z' y)) := by
  obtain ⟨g, I, I', hd, h₁, h₂⟩ := pairwiseGtDisjoint h
  have := distBd140 hd (dependsOn6 h₁ (loc14 hZImpl g)) (dependsOn6 h₂ (loc14 hZ' g))
    ((hx.smul g).renamingZ h₁) ((hy.smul g).renamingZ h₂) (hN.g g) (loc3 g Z x ▸ hN₀.g g)
  rwa [← isoWithEq, ← loc3, ← loc3, ← isoWithEq, (polyIffE g _).1, dist_smul g,
    show pairV (moveVar g Z) (moveVar g Z') = moveVar g (pairV Z Z') from rfl, ← loc3, dist_smul g] at this
omit [W.IsDense] in
/-- 素幂滤过中有stabProj Z x=x -/
private theorem uId4 {Z:MSS → Γ} {x:W.M.F} (h:StabFix Z x):stabProj Z x = x :=
  projEqX ((smMatCl Z).1.projSmul (smMatCl Z).2) h
/-- 改写证stabProj与box换序 -/
theorem distUEq {Z₁:MSS → Γ} {Z₃:MSS → Θ} {Z:MSS → Γ'} (h:Indep Z₁ Z₃) (hZImpl:DetBy Z Z₃) {x₁ u:W.M.F}
    (n₁:IsPolar x₁) (f₁:StabFix Z₁ x₁) (hu:StabFix Z₃ u):stabProj (pairV Z₁ Z) (APF.RMA.box x₁ u) = (APF.RMA.box x₁ (stabProj Z u)) := by
  have := distBd55 h (smInjSm Z₁) hZImpl f₁ hu n₁ ((uId4 f₁).symm ▸ n₁)
  rw [uId4 f₁, dist_self, mul_zero, zero_mul] at this
  exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm this (sq_nonneg _)))
/-- 核对box对stabProj的影响 -/
theorem projMatEq {Z₂:MSS → Δ} {Z₃:MSS → Θ} {Z:MSS → Γ'} (h:Indep Z₂ Z₃) (hZImpl:DetBy Z Z₃) {x₂ u:W.M.F}
    (n₂:IsPolar x₂) (f₂:StabFix Z₂ x₂) (hu:StabFix Z₃ u):stabProj Z (APF.RMA.box x₂ u) = stabProj Z u :=
  projcongr (smMatCl Z).1 (smMatCl Z).2 fun _ hvAux => mat167 h n₂ f₂ hu (StabFix.mono hvAux hZImpl)
/-- 由单调性证stabProj与box换序 -/
theorem boxMonoEq {Z₁:MSS → Γ} {Z₂:MSS → Δ} {Z₃:MSS → Θ} {Z:MSS → Γ'} (h₁:Indep Z₁ (pairV Z₂ Z₃)) (h₂:Indep Z₂ Z₃)
    (hZImpl:DetBy Z Z₃) {x₁ x₂ u:W.M.F} (n₁:IsPolar x₁) (f₁:StabFix Z₁ x₁) (n₂:IsPolar x₂) (f₂:StabFix Z₂ x₂)
    (hu:StabFix Z₃ u):stabProj (pairV Z₁ Z) (APF.RMA.box x₁ (APF.RMA.box x₂ u)) = (APF.RMA.box x₁ (stabProj Z u)) := by
  rw [distUEq h₁ (fun _ _ e => hZImpl _ _ (congrArg Prod.snd e)) n₁ f₁
    ((smMatCl _).1.box _ (f₂.mono (smInj Z₂ Z₃)) _ (hu.mono (smInj2 Z₂ Z₃))), projMatEq h₂ hZImpl n₂ f₂ hu]
variable [Fintype Γ] [AddCommGroup Γ]
omit [W.IsDense] in
/-- 化简得Le x y↔DistSm 0 x y -/
theorem valIffComap {x y:(MSS → Γ) → W.M.F}:Le x y ↔ DistSm 0 x y := by simp only [Le, DistSm, dist_le_zero]
omit [W.IsDense] in
/-- 用量化式刻画DistSm δ x y -/
theorem iffIndepIff {δ:ℝ} {x y:(MSS → Γ) → W.M.F}:DistSm δ x y ↔ ∀ E', LocU E' → IndepDist δ x E' id (y E') :=
  ⟨fun h E' hEImpl E hE hi => h E E' (indepIff.2 ⟨hE, hEImpl, hi⟩),
    fun h E E' hE => let ⟨a, b, c⟩ := indepIff.1 hE; h E' b E a c⟩
omit [W.IsDense] in
/-- 改写得IndepDist δ x Z f y -/
theorem hEHi {δ:ℝ} {x:(MSS → Γ) → W.M.F} (hx:Eqv x) {Z:MSS → Δ} {f:Δ → Γ} {y:W.M.F}
    (hy:StabFix Z y) {E:MSS → Γ} (hE:LocU E) (hi:Indep E Z)
    (h:dist (APF.RMA.box (x (fun ω => E ω+f (Z ω))) y) (APF.RMA.box (x E) y) ≤ δ):IndepDist δ x Z f y := by
  intro E' hEImpl hi'
  obtain ⟨g, rfl, keep⟩ := DependsA.algNumsEqConj hE hEImpl hi hi'
  rw [← dist_smul g, isoWithEq, isoWithEq, hy g keep, hx g E hE, hx g _ (shift hE hi f).1] at h
  have exMatFull:moveVar g (fun ω => E ω+f (Z ω)) = fun ω => moveVar g E ω+f (moveVar g Z ω) := rfl
  rwa [exMatFull, keep] at h
omit [W.IsDense] in
/-- 改写证Le对数乘的封闭性 -/
theorem Le.smul {x y:(MSS → Γ) → W.M.F} (h:Le x y) (c:ℝ≥0):Le (fun E => c • x E) fun E => c • y E :=
  fun E E' hE => by rw [← boxE, ← boxE, h E E' hE]
omit [W.IsDense] in
/-- 用leBdEq推出Le -/
theorem sm68:Le (entF W:(MSS → Γ) → W.M.F) (entF W) := fun E E' hE => by
  obtain ⟨u, -, ind⟩ := indepIff.1 hE
  rw [← (entropyindep ind).1, ← (entropyindep (shift u ind fun c => c).2).1]
  exact leBdEq (dependsGt (fun p:Γ × Γ => (p.1+p.2, p.2)) (pairV E E')) fun ω ω' e => by
    obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
    exact Prod.ext (add_right_cancel (e₁.trans (congrArg _ e₂.symm))) e₂
omit [W.IsDense] in
omit [AddCommGroup Γ] in
/-- 构造CtrEqv所需见证 -/
theorem sm64:CtrEqv (entF W:(MSS → Γ) → W.M.F) := ⟨eqvSm, fun _ hE => matH hE.1⟩
omit [W.IsDense] in
/-- 归纳证整理box中的数乘项 -/
theorem Le.valLeSz {x y:(MSS → Γ) → W.M.F} (_hx:Eqv x) (_hy:Eqv y) (h:Le x y) (m:ℕ) {E E':MSS → Γ}
    (hE:LocU (pairV E E')):(APF.RMA.box (x (fun ω => E ω+m • E' ω)) (y E')) = (APF.RMA.box (x E) (y E')) := by
  obtain ⟨u, u', ind⟩ := indepIff.1 hE
  induction m with
  | zero => simp
  | succ m ih =>
    obtain ⟨v, algebraicIndependentNeZero⟩ := shift u ind (m • ·)
    simp only [succ_nsmul, ← add_assoc]
    exact (h _ E' (indepIff.2 ⟨v, u', algebraicIndependentNeZero⟩)).trans ih
/-- 用h推出IndepDist -/
theorem IndepDist.box {δ:ℝ} {x:(MSS → Γ) → W.M.F} (hx:CtrEqv x) {Z:MSS → Δ} {f:Δ → Γ} {y y':W.M.F}
    (hy:StabFix Z y) (hy':StabFix Z y') (h:IndepDist δ x Z f y):IndepDist δ x Z f (APF.RMA.box y y') := by
  intro E hE hi
  obtain ⟨v, ind⟩ := shift hE hi f
  rw [(dist3 hi (hx.isCentered E hE) (hx.eqv.evalEqU hE) hy hy').2,
    (dist3 ind (hx.isCentered _ v) (hx.eqv.evalEqU v) hy hy').2]
  exact (distBd _ _ _ _).trans (by rw [dist_self, add_zero]; exact h E hE hi)
omit [W.IsDense] in
/-- 改写证Le对数乘的封闭性 -/
theorem Le.exAddLeAddGt {x:(MSS → Γ) → W.M.F} (_hx:Eqv x) {ϱ real38:ℝ≥0} (h:Le x fun E => ϱ • entF W E) (hLamBd3:ϱ ≤ real38) :
    Le x fun E => real38 • entF W E := fun E E' hE => by
  obtain ⟨c, rfl⟩ := exists_add_of_le hLamBd3
  rw [← add28, ← add28, h E E' hE]
/-- 逐点得0≤cPair (x E) u -/
theorem matNonneg {x:(MSS → Γ) → W.M.F} (hx:CtrEqv x) (hf:Le x x) {E:MSS → Γ} (hE:LocU E) {u:W.M.F}
    (hu:SmSz u):0 ≤ cPair (x E) u := by
  obtain ⟨I, hI⟩ := hu
  obtain ⟨D, hD, ind⟩ := isRatLeSqrt Γ (hE.1.evalEqZero (smSz4 I).1)
  obtain ⟨v, algebraicIndependentNeZero⟩ := shift hD ind Prod.fst
  have prA := hI.mono (smInj2 E (smSz I))
  have sum:(fun ω => D ω+E ω) = fun ω => E ω+D ω := funext fun _ => add_comm _ _
  have flat := hf E D (indepIff.2 ⟨hE, hD, (indep14 ind).symm⟩)
  have low := matBd u (x fun ω => D ω+E ω) (x D)
  rw [matE u, matE u, matE u, matEqZero3 algebraicIndependentNeZero (hx.isCentered _ v) (hx.eqv.evalEqU v) prA,
    matEqZero3 ind (hx.isCentered _ hD) (hx.eqv.evalEqU hD) prA, sum, flat, boxMidEqL,
    mat167 ind (hx.isCentered _ hD) (hx.eqv.evalEqU hD) ((hx.eqv.evalEqU hE).mono (smInj E _)) prA] at low
  simpa using low
omit [W.IsDense] [Fintype Γ] [AddCommGroup Γ] in
/-- 推出StabFix Z (ϱ•entF W Z) -/
private theorem smMat122 {Z:MSS → Δ} (hZImpl:Loc Z) (ϱ:ℝ≥0):StabFix Z (ϱ • entF W Z) :=
  (smMatCl Z).1.smul ϱ _ (smMat3 hZImpl)
omit [Fintype Γ] [AddCommGroup Γ] in
/-- 由boxE推得matSmulEq -/
private theorem matSmulEq {D:MSS → Γ} {T:MSS → Θ} {Z:MSS → Δ} (h:Indep D T) (hZImpl:DetBy Z T) {a:W.M.F}
    (ha:StabFix T a) (ϱ:ℝ≥0):(APF.RMA.box a (ϱ • entF W (pairV D Z))) = (APF.RMA.box (APF.RMA.box a (ϱ • entF W D)) (ϱ • entF W Z)) ∧
      (APF.RMA.box a (ϱ • entF W (pairV D Z))) = (APF.RMA.box (ϱ • entF W D) (APF.RMA.box a (ϱ • entF W Z))) := by
  have n := (matH (W := W) h.1).smul ϱ
  have sr8 := (smMat122 (W := W) (h.2.1.rootConjecture hZImpl) ϱ).mono hZImpl
  have e₁ := (dist3 h n (smMat122 h.1 ϱ) ha sr8).2
  have e₂ := (dist3 h n (smMat122 h.1 ϱ) sr8 ha).2
  rw [← boxE, ← (entropyindep (h.mono (smInjSm D) hZImpl)).1, boxMidEqL _ a, boxMidEqL _ a] at e₂
  exact ⟨by rw [← e₂, e₁, boxMidEqL _ a], e₂.symm⟩
/-- 用δ控制距离 -/
private theorem distBd263 {δ:ℝ} {x:(MSS → Γ) → W.M.F} (hx:Eqv x) {ϱ:ℝ≥0}
    (h:DistSm δ x fun E => ϱ • entF W E) {A D:MSS → Γ} {Z:MSS → Δ} (t:LeadInlCarrier A D Z) :
    dist (APF.RMA.box (x (fun ω => A ω+D ω)) (ϱ • entF W (pairV D Z))) (APF.RMA.box (x A) (ϱ • entF W (pairV D Z))) ≤ δ := by
  have t' := t.left Prod.fst
  rw [(matSmulEq t.indep8 (smInj2 _ Z) ((hx.evalEqU t.indAA).mono (smInj _ Z)) ϱ).1,
    (matSmulEq t'.indep8 (smInj2 _ Z) ((hx.evalEqU t'.indAA).mono (smInj _ Z)) ϱ).1]
  exact (distBd _ _ _ _).trans (by rw [dist_self, add_zero]; exact h A D t.valE2)
/-- 构造IndepDist所需见证 -/
theorem distMove {δ:ℝ} {x:(MSS → Γ) → W.M.F} (hx:Eqv x) {ϱ:ℝ≥0} (h:DistSm δ x fun E => ϱ • entF W E)
    {Z:MSS → Δ} (hZImpl:Loc Z) (κ:Δ → Γ):IndepDist (2*δ) x Z κ (ϱ • entF W Z) := by
  intro E hE hi
  obtain ⟨D, t⟩ := qEqZero hE hi
  have hIndep93 := distBd263 hx h t
  have move₂ := distBd263 hx h ((t.left fun p => κ p.2).right fun z => -κ z)
  have statement_eq_proof_type:entF W (pairV (fun ω => D ω + -κ (Z ω)) Z) = entF W (pairV D Z) :=
    leBdEq (dependsGt (fun p:Γ × Δ => (p.1 + -κ p.2, p.2)) (pairV D Z)) fun ω ω' e => by
      obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
      exact Prod.ext (add_right_cancel (e₁.trans (congrArg (fun z => D ω' + -κ z) e₂.symm))) e₂
  have sum:(fun ω => E ω+κ (Z ω)+(D ω + -κ (Z ω))) = fun ω => E ω+D ω := funext fun _ => by abel
  rw [statement_eq_proof_type, sum] at move₂
  have f₁:StabFix (pairV E Z) (x fun ω => E ω+κ (Z ω)) :=
    (hx.evalEqU (shift hE hi κ).1).mono (dependsGt (fun p:Γ × Δ => p.1+κ p.2) (pairV E Z))
  have f₂:StabFix (pairV E Z) (x E) := (hx.evalEqU hE).mono (smInj E Z)
  have sr8 := (smMat122 (W := W) hZImpl ϱ).mono (smInj2 E Z)
  rw [← (dist3 t.indep8 ((matH t.indA2.1).smul ϱ) (smMat122 t.indA2.1 ϱ)
      ((smMatCl _).1.box _ f₁ _ sr8) ((smMatCl _).1.box _ f₂ _ sr8)).1,
    ← (matSmulEq t.indep8 (smInj2 E Z) f₁ ϱ).2, ← (matSmulEq t.indep8 (smInj2 E Z) f₂ ϱ).2]
  exact (dist_triangle_left _ _ _).trans (by linarith)
/-- 替换box第1项x E -/
theorem add10 {x:(MSS → Γ) → W.M.F} (hx:Eqv x) {ϱ:ℝ≥0} (h:Le x fun E => ϱ • entF W E) {E:MSS → Γ}
    {Z:MSS → Δ} (hE:LocU E) (hi:Indep E Z) (κ:Δ → Γ) :
    (APF.RMA.box (x (fun ω => E ω+κ (Z ω))) (ϱ • entF W Z)) = (APF.RMA.box (x E) (ϱ • entF W Z)) :=
  dist_le_zero.1 ((distMove hx (valIffComap.1 h) hi.2.1 κ E hE hi).trans_eq (mul_zero 2))
omit [AddCommGroup Γ] in
/-- 由boxMidEqL推得monoInjEq -/
private theorem monoInjEq {x y:(MSS → Γ) → W.M.F} (hx:Eqv x) (hy:CtrEqv y) {A D:MSS → Γ} {Z:MSS → Δ}
    {z:W.M.F} (hz:StabFix Z z) (t:LeadInlCarrier A D Z) :
    (APF.RMA.box (y D) (APF.RMA.box (x A) z)) = (APF.RMA.box (APF.RMA.box (x A) (y D)) z) ∧ (APF.RMA.box (y D) (APF.RMA.box (x A) z)) = (APF.RMA.box (APF.RMA.box (y D) z) (x A)) := by
  have fx := (hx.evalEqU t.indAA).mono (smInj A Z)
  have sr8 := hz.mono (smInj2 A Z)
  have n := hy.isCentered D t.indA2
  have xEqZero := hy.eqv.evalEqU t.indA2
  exact ⟨by rw [(dist3 t.indep8 n xEqZero fx sr8).2, boxMidEqL (y D)],
    by rw [boxMidEqL (x A), (dist3 t.indep8 n xEqZero sr8 fx).2]⟩
/-- 逐点得IndepDist 0 x Z f z -/
theorem srAux7 {x y:(MSS → Γ) → W.M.F} (hx:Eqv x) (hy:CtrEqv y) (h:Le x y) {Z:MSS → Δ} (_hZImpl:Loc Z) {f:Δ → Γ}
    {z:W.M.F} (hz:StabFix Z z) (h':IndepDist 0 y Z f z):IndepDist 0 x Z f z := by
  have hIndep93: ∀ {A D:MSS → Γ}, LeadInlCarrier A D Z →
      (APF.RMA.box (y D) (APF.RMA.box (x (fun ω => A ω+D ω)) z)) = (APF.RMA.box (y D) (APF.RMA.box (x A) z)) := fun t => by
    rw [(monoInjEq hx hy hz t).1, (monoInjEq hx hy hz (t.left Prod.fst)).1, h _ _ t.valE2]
  have move₂: ∀ {A D:MSS → Γ}, LeadInlCarrier A D Z →
      (APF.RMA.box (y (fun ω => D ω+f (Z ω))) (APF.RMA.box (x A) z)) = (APF.RMA.box (y D) (APF.RMA.box (x A) z)) := fun t => by
    rw [(monoInjEq hx hy hz t).2, (monoInjEq hx hy hz (t.right f)).2, dist_le_zero.1 (h' _ t.indA2 t.valueEqZero_69)]
  intro E hE hi
  obtain ⟨D, t⟩ := qEqZero hE hi
  have sum:(fun ω => E ω+f (Z ω)+D ω) = fun ω => E ω+(D ω+f (Z ω)) := funext fun _ => by abel
  have comm:(APF.RMA.box (y D) (APF.RMA.box (x (fun ω => E ω+f (Z ω))) z)) = (APF.RMA.box (y D) (APF.RMA.box (x E) z)) := by
    rw [← hIndep93 (t.left fun p => f p.2), ← move₂ ((t.left fun p => f p.2).left Prod.fst), sum,
      hIndep93 (t.right f), move₂ t]
  have f₁:StabFix (pairV E Z) (x fun ω => E ω+f (Z ω)) :=
    (hx.evalEqU (shift hE hi f).1).mono (dependsGt (fun p:Γ × Δ => p.1+f p.2) (pairV E Z))
  have sr8 := hz.mono (smInj2 E Z)
  rw [← (dist3 t.indep8 (hy.isCentered D t.indA2) (hy.eqv.evalEqU t.indA2) ((smMatCl _).1.box _ f₁ _ sr8)
    ((smMatCl _).1.box _ ((hx.evalEqU hE).mono (smInj E Z)) _ sr8)).1, comm, dist_self]
/-- 素幂滤过中有Le x z -/
theorem Le.trans {x y z:(MSS → Γ) → W.M.F} (hx:Eqv x) (hy:CtrEqv y) (hz:Eqv z) (h:Le x y) (h':Le y z) :
    Le x z := valIffComap.2 (iffIndepIff.2 fun E hE => srAux7 hx hy h hE.1 (hz.evalEqU hE) (iffIndepIff.1 (valIffComap.1 h') E hE))
omit [W.IsDense] in
/-- 以平方根项估计距离 -/
private theorem distLeMul100 {D V:MSS → Γ} (hD:LocU D) (hV:Loc V) (hD':LocU fun ω => D ω+V ω) :
    dist (entF W fun ω => D ω+V ω) (entF W D) ≤ 2 * √(H V) := by
  have valLtOne7:H (pairV (fun ω => D ω+V ω) D) ≤ H D+H V :=
    (logBdLe (hD.1.evalEqZero hV) (dependsGt (fun p:Γ × Γ => (p.1+p.2, p.1)) (pairV D V))).trans (addBd24 hD.1 hV)
  have statement_eq_proof_type:H (fun ω => D ω+V ω) = H D := hD'.H.trans hD.H.symm
  have root: √(H (pairV (fun ω => D ω+V ω) D)-H D) ≤ √(H V) := Real.sqrt_le_sqrt (by linarith)
  have := distadd (W := W) hD'.1 hD.1
  rw [statement_eq_proof_type] at this
  linarith
/-- 以平方根项估计距离 -/
theorem distLeAdd {δ:ℝ} {x:(MSS → Γ) → W.M.F} (hx:Eqv x) {ϱ:ℝ≥0} (h:DistSm δ x fun E => ϱ • entF W E)
    {E₁ E₂:MSS → Γ} (h₁:LocU E₁) (h₂:LocU E₂) :
    dist (x E₁) (x E₂) ≤ 2*δ+4*ϱ * √(H fun ω => E₁ ω-E₂ ω) := by
  obtain ⟨D, hD, ind⟩ := isRatLeSqrt Γ (h₁.1.evalEqZero h₂.1)
  obtain ⟨hD', algebraicIndependentNeZero⟩ := shift hD ind fun p => p.1-p.2
  have opTgt := distLeMul100 (W := W) hD ((h₁.1.evalEqZero h₂.1).comp fun p => p.1-p.2) hD'
  have hIndep93 := h E₁ D (indepIff.2 ⟨h₁, hD, (indep14 ind).symm⟩)
  have move₂ := h E₂ _ (indepIff.2 ⟨h₂, hD', (indep13 algebraicIndependentNeZero).symm⟩)
  have sum:(fun ω => E₂ ω+(D ω+(E₁ ω-E₂ ω))) = fun ω => E₁ ω+D ω := funext fun _ => by abel
  have swap: ∀ a:W.M.F, dist (APF.RMA.box a (ϱ • entF W fun ω => D ω+(E₁ ω-E₂ ω))) (APF.RMA.box a (ϱ • entF W D)) ≤
      ϱ*(2 * √(H fun ω => E₁ ω-E₂ ω)) := fun a =>
    (distBd _ _ _ _).trans (by
      rw [dist_self, zero_add, RMA.distE]
      exact mul_le_mul_of_nonneg_left opTgt ϱ.2)
  have cancel := (dist3 ind ((matH (W := W) hD.1).smul ϱ) (smMat122 hD.1 ϱ)
    ((hx.evalEqU h₁).mono (smInj E₁ E₂)) ((hx.evalEqU h₂).mono (smInj2 E₁ E₂))).1
  rw [sum] at move₂
  rw [← cancel, boxMidEqL _ (x E₁), boxMidEqL _ (x E₂)]
  have hDistLeft := dist_triangle_left (APF.RMA.box (x E₁) (ϱ • entF W D)) (APF.RMA.box (x E₂) (ϱ • entF W D))
    (APF.RMA.box (x (fun ω => E₁ ω+D ω)) (ϱ • entF W D))
  have hAdd207 := dist_triangle4 (APF.RMA.box (x (fun ω => E₁ ω+D ω)) (ϱ • entF W D))
    (APF.RMA.box (x (fun ω => E₁ ω+D ω)) (ϱ • entF W fun ω => D ω+(E₁ ω-E₂ ω)))
    (APF.RMA.box (x E₂) (ϱ • entF W fun ω => D ω+(E₁ ω-E₂ ω))) (APF.RMA.box (x E₂) (ϱ • entF W D))
  have hDistComm2 := (dist_comm _ _).trans_le (swap (x fun ω => E₁ ω+D ω))
  have swap₂ := swap (x E₂)
  linarith
/-- 用cPair控制差 -/
theorem powLeMat {δ:ℝ} {q:(MSS → Γ) → W.M.F} (hq:CtrEqv q) {ϱ:ℝ≥0} (h:Le q fun E => ϱ • entF W E) {Z:MSS → Δ}
    (hZImpl:Loc Z) {f:Δ → Γ} (hf:LocU (f ∘ Z)) {y:W.M.F} (hy:StabFix Z y) (h':IndepDist δ q Z f y) :
    radius (q (f ∘ Z))^2-δ*radius (q (f ∘ Z)) ≤ cPair (q (f ∘ Z)) y := by
  obtain ⟨E, hE, ind⟩ := isRatLeSqrt Γ hZImpl
  obtain ⟨hS, algebraicIndependentNeZero⟩ := shift hE ind f
  obtain ⟨B, hB, hB'⟩ := hE.rangeE ind
  have algMap5:StabFix Z (q (f ∘ Z)) := (hq.eqv.evalEqU hf).mono (dependsGt f Z)
  have flat := h (f ∘ Z) E (indepIff.2 ⟨hf, hE, (ind.mono (smInjSm E) (dependsGt f Z)).symm⟩)
  have sum:(fun ω => (f ∘ Z) ω+E ω) = fun ω => E ω+f (Z ω) := funext fun _ => add_comm _ _
  rw [sum] at flat
  beta_reduce at flat
  generalize hs:q (fun ω => E ω+f (Z ω)) = s at flat
  have norm:radius s = radius (q (f ∘ Z)) := hs ▸ conjHEEq hq.eqv hS hf
  have low := matBd s s y
  have suppE:cPair s y = 0 := hs ▸ matEqZero3 algebraicIndependentNeZero (hq.isCentered _ hS) (hq.eqv.evalEqU hS) hy
  have evalBd := (matLeDist s (APF.RMA.box s y) (APF.RMA.box (q E) y)).trans
    (mul_le_mul_of_nonneg_left (hs ▸ h' E hE ind) (valNN s))
  rw [matEqPow, suppE, norm] at low
  rw [norm] at evalBd
  have up := matBd (APF.RMA.box (q E) y) s (ϱ • entF W E)
  have off: ∀ v:W.M.F, StabFix Z v → BindD (B.top W) (B.exAlgClos W) v := fun v hvAux =>
    (B.topA.sEqStep v).1 (InrD.lam4 (hvAux.exMvPEval hB'))
  have comapBd:BindD (B.top W) (B.exAlgClos W) (APF.RMA.box (q E) y) :=
    BindD.box B.topA ((B.topA.sEqStep _).1 (InrD.topA3 ((hq.eqv.evalEqU hE).on hB.ge))) (off y hy)
  rw [flat, ← hB.top, BindD.matBd (valEqZero12 B.topA ϱ) ((off _ algMap5).stepH ϱ) (comapBd.stepH ϱ),
    mat167 ind (hq.isCentered E hE) (hq.eqv.evalEqU hE) hy algMap5, matE _ s, matE y] at up
  linarith
/-- 用和控制半径 -/
theorem polyIffBd {δ:ℝ} {y q:(MSS → Γ) → W.M.F} (hy:Eqv y) (hq:CtrEqv q) (h:DistSm δ y q) {E:MSS → Γ} (hE:LocU E) :
    radius (y E) ≤ radius (q E)+radius (polyIff (y E))+δ := by
  obtain ⟨E', hEImpl, ind⟩ := isRatLeSqrt Γ hE.1
  obtain ⟨hS, algebraicIndependentGt_7⟩ := shift hE ind.symm fun c => c
  have hIndepEqBy_8:Indep E fun ω => E ω+E' ω := by
    simpa only [add_comm] using (shift hEImpl ind fun c => c).2.symm
  have n := hq.isCentered E' hEImpl
  have algMap5 := hq.eqv.evalEqU hEImpl
  have mvPNeEval: ∀ v:W.M.F, StabFix (fun ω => E ω+E' ω) v → IsRenamingInv (stabProj E v) := fun v hvAux => by
    rw [polyIff4 hIndepEqBy_8 hvAux]
    exact fun g => (polyIffE g v).2
  have key := starE clAux2.1 clAux2.2 (smMatCl E).1 (smMatCl E).2 (smMatCl fun ω => E ω+E' ω).1
    (smMatCl _).2 mvPNeEval (APF.RMA.box (q E') (y E))
  change radius (stabProj E _)^2+radius (stabProj _ _)^2 ≤ _+radius (polyIff _)^2 at key
  rw [projMatEq ind (smInjSm E) n algMap5 (hy.evalEqU hE), uId4 (hy.evalEqU hE), (polyIffMat ind n algMap5 (hy.evalEqU hE)).1,
    powEqMat, matEqZero3 ind n algMap5 (hy.evalEqU hE), conjHEEq hq.eqv hEImpl hE] at key
  have evalBd := (lipschitzProj ((smMatCl (X := W.M.F) fun ω => E ω+E' ω).1.projSmul (smMatCl _).2)).dist_le_mul
    (APF.RMA.box (q E') (y fun ω => E ω+E' ω)) (APF.RMA.box (q E') (y E))
  change dist (stabProj _ _) (stabProj _ _) ≤ _ at evalBd
  have opTgt := h E E' (indepIff.2 ⟨hE, hEImpl, ind.symm⟩)
  rw [boxMidEqL _ (q E'), boxMidEqL _ (q E')] at opTgt
  rw [projMatEq algebraicIndependentGt_7.symm (smInjSm _) n algMap5 (hy.evalEqU hS), uId4 (hy.evalEqU hS), NNReal.coe_one, one_mul] at evalBd
  have triA := dist_triangle (y fun ω => E ω+E' ω) (stabProj (fun ω => E ω+E' ω) (APF.RMA.box (q E') (y E))) 0
  have statement_eq_proof_type := conjHEEq hy hS hE
  have short:radius (stabProj (fun ω => E ω+E' ω) (APF.RMA.box (q E') (y E))) ≤ radius (q E)+radius (polyIff (y E)) :=
    abs_le_of_sq_le_sq' (by nlinarith [mul_nonneg (valNN (q E)) (valNN (polyIff (y E)))])
      (add_nonneg (valNN _) (valNN _)) |>.2
  change radius _ ≤ _+radius _ at triA
  linarith
end APF.ResGeo
end
end

/- P.M61418 -/
section
open scoped NNReal
noncomputable section
namespace APF.ResGeo.UnionSdiff
open RMA CAT0
section Cone
variable {X:Type} [MetricSpace X] [RMA X] [CAT0 X] {n n' m m' u x y:X}
/-- 改写证配对将box分解为和 -/
theorem mat304 (h:(APF.RMA.box n n') = 0) (hu:BindD n n' u) (hx:BindD n n' x) (θ:ℝ≥0) :
    cPair (APF.RMA.box u (θ • n')) x = cPair u x-θ*cPair n x := by
  have e:cPair x n+cPair x n' = 0 := hx
  rw [matE, BindD.matBd (valEqZero12 ((boxMidEqL n' n).trans h) θ) (hu.symm.stepH θ) (hx.symm.stepH θ),
    matE2, matE u, matE n, eq_neg_of_add_eq_zero_right e]
  ring
/-- 把box嵌套改为右结合 -/
theorem elimHxEq (h:(APF.RMA.box n n') = 0) (h':(APF.RMA.box m m') = 0) (hx:BindD n n' x) (hy:BindD n n' y) (hx':BindD m m' x)
    (hy':BindD m m' y) (hn:BindD m m' n):(APF.RMA.box (APF.RMA.box x y) (APF.RMA.box n m)) = (APF.RMA.box (APF.RMA.box x n) (APF.RMA.box y m)) := by
  rw [← BindD.elimA h' (hx'.box h' hy') hn, ← BindD.elimA h' (hx'.box h' hn) hy', boxMidEqL x y, BindD.elimA h hy hx,
    boxMidEqL y]
end Cone
variable {I J:Finset MAI}
/-- 验证素幂滤过的DependsOn -/
theorem dependsSz (I:Finset MAI):DependsOn (smSz I) (I:Set MAI) := dependsIffInr.2 le_rfl
/-- 逐点得DetBy (smSz I) (smSz J) -/
theorem smSz2 (h:I ⊆ J):DetBy (smSz I) (smSz J) := fun _ _ e =>
  funext fun n => congrFun e ⟨n, h n.2⟩
/-- 验证素幂滤过的DetBy -/
theorem smSz15 (I J:Finset MAI):DetBy (smSz (I ∪ J)) (pairV (smSz I) (smSz J)) := fun _ _ e =>
  (valBdE3 I J).ge (show (coordPart I ⊓ coordPart J) _ _ from Prod.ext_iff.1 e)
/-- 用外延性验证DetBy -/
theorem zAux (I J:Finset MAI):DetBy (pairV (smSz I) (smSz J)) (smSz (I ∪ J)) := fun _ _ e =>
  Prod.ext (smSz2 Finset.subset_union_left _ _ e) (smSz2 Finset.subset_union_right _ _ e)
/-- 推出DetBy Z (smSz I) -/
theorem submSize7 {Γ:Type} {Z:MSS → Γ} (h:DependsOn Z (I:Set MAI)):DetBy Z (smSz I) :=
  fun _ _ e => dependsIffInr.1 h e
variable {K:Type} [Field K] {W:GsGeo K}
/-- 推出RenamingDisjoint I (negFil W I) -/
theorem leTopMat (I:Finset MAI):RenamingDisjoint I (negFil W I) := move4 (PathP.smCond2 le_top)
/-- 推出IsPolar (negFil W I) -/
theorem matH11 (I:Finset MAI):IsPolar (negFil W I) := mat6 ⟨I, PathP.smCond2 le_top⟩
/-- 推出g•negFil W I=negFil W I -/
theorem oneSmulEq3 {g:MixRen} (hg:Renaming g.1 I):g • negFil W I = negFil W I :=
  (InrD.subBackEq (B := ⟨g, I⟩) (B' := InrD.cardLeMul I) hg.valBdE.2).trans (one_smul _ _)
variable [W.IsDense] {u x:W.M.F}
/-- 验证素幂滤过的BindD -/
theorem top9 (h:RenamingDisjoint I x):BindD (entF W (smSz I)) (negFil W I) x := (smSz3 I).iffStepComm.1 h.comapBdL
/-- 验证素幂滤过的BindD -/
theorem submSize18 (h:RenamingDisjoint J x) (hd:Disjoint I J):BindD (entF W (smSz I)) (negFil W I) x :=
  (smSz3 I).iffStepComm.1 fun t => smSz5 (h.exMvPEval hd t)
/-- 比较cPair第1参数的影响 -/
private theorem matBd273 (hd:Disjoint I J) (hu:RenamingDisjoint I u) (hx:StabFix (smSz (I ∪ J)) x) (θ:ℝ≥0) :
    cPair (APF.RMA.box u (θ • negFil W (I ∪ J))) x ≤ cPair (APF.RMA.box u (θ • negFil W I)) x := by
  have pxA := top9 (hx.renamingZ (dependsSz _))
  have level:cPair x (entF W (smSz (I ∪ J)))+cPair x (negFil W (I ∪ J)) = 0 := pxA
  have split := matBd x (entF W (smSz J)) (negFil W (I ∪ J))
  have pos := matNonneg sm64 sm68 (smSz4 J) (show SmSz x from ⟨_, hx⟩)
  have low := matBd x u (θ • negFil W I)
  rw [← unionE hd, matE x (entF W (smSz J))] at split
  rw [matE2, matE x (APF.RMA.box _ _), matE x u] at low
  rw [mat304 (smSz3 _) (top9 (hu.mono Finset.subset_union_left)) pxA, matE (entF W _) x]
  nlinarith [θ.coe_nonneg]
/-- 比较cPair第1参数的影响 -/
private theorem matBd239 (hd:Disjoint I J) (hu:RenamingDisjoint I u) (hx:RenamingDisjoint I x) (θ:ℝ≥0) :
    cPair (APF.RMA.box u (θ • negFil W I)) x ≤ cPair (APF.RMA.box u (θ • negFil W (I ∪ J))) x := by
  have pxA := top9 hx
  have level:cPair x (entF W (smSz I))+cPair x (negFil W I) = 0 := pxA
  have split := matBd x (negFil W I) (negFil W J)
  have low := matBd x u (θ • negFil W (I ∪ J))
  rw [← union2 hd, matE x (negFil W J), matEqZero6 hd.symm (matH11 J) (leTopMat J) hx] at split
  rw [matE2, matE x (APF.RMA.box _ _), matE x u] at low
  rw [mat304 (smSz3 _) (top9 hu) pxA, matE (entF W _) x]
  nlinarith [θ.coe_nonneg]
/-- 双向比较核对stabProj的等式 -/
theorem univMem6 (hd:Disjoint I J) (hu:RenamingDisjoint I u) (θ:ℝ≥0) :
    stabProj (smSz (I ∪ J)) (APF.RMA.box u (θ • negFil W (I ∪ J))) = stabProj (smSz I) (APF.RMA.box u (θ • negFil W I)) := by
  obtain ⟨cone, closed⟩ := smMatCl (X := W.M.F) (smSz (I ∪ J))
  obtain ⟨hSmSz2, hSmSz⟩ := smMatCl (X := W.M.F) (smSz I)
  obtain ⟨mem, sq, -, -, opTgt⟩ := projE cone closed (APF.RMA.box u (θ • negFil W (I ∪ J)))
  obtain ⟨mem₁, sq₁, le₁, -⟩ := projE hSmSz2 hSmSz (APF.RMA.box u (θ • negFil W I))
  rw [stabProj, stabProj]
  set p := proj {y:W.M.F | StabFix (smSz (I ∪ J)) y} (APF.RMA.box u (θ • negFil W (I ∪ J)))
  set p₁ := proj {y:W.M.F | StabFix (smSz I) y} (APF.RMA.box u (θ • negFil W I))
  have detCol:projMat I p = stabProj (smSz I) p :=
    projMatE hd (dependsSz I) (dependsSz J) (StabFix.mono mem (smSz15 I J))
  have avg:cPair p (APF.RMA.box u (θ • negFil W I)) ≤ cPair (projMat I p) (APF.RMA.box u (θ • negFil W I)) :=
    (projE (clA I).1 (clA I).2 p).2.2.1 _
      ((clA I).1.box _ hu _ ((clA I).1.smul θ _ (leTopMat I)))
  have down := matBd273 hd hu mem θ
  have top := le₁ _ (projE hSmSz2 hSmSz p).1
  have cs := (le_abs_self _).trans (matLeMul p₁ (stabProj (smSz I) p))
  have short:radius (stabProj (smSz I) p) ≤ radius p := by
    have := DependsA.powEqProj hSmSz2 hSmSz p
    exact le_of_sq_le_sq (by rw [this]; exact le_add_of_nonneg_right (sq_nonneg _)) (valNN _)
  rw [detCol, matE p, matE (stabProj _ _)] at avg
  have norm:radius p^2 ≤ radius p₁*radius p :=
    sq.symm.trans_le (down.trans (avg.trans (top.trans
      (cs.trans (mul_le_mul_of_nonneg_left short (valNN _))))))
  have up := matBd239 hd hu (StabFix.renamingZ mem₁ (dependsSz I)) θ
  have close := opTgt p₁ (StabFix.mono mem₁ (smSz2 Finset.subset_union_left))
  refine (dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm ?_ (sq_nonneg _)))).symm
  nlinarith [sq_nonneg (radius p-radius p₁)]
/-- 改写核对stabProj的等式 -/
theorem smSz14 (h:I ⊆ J) (hu:RenamingDisjoint I u) (θ:ℝ≥0) :
    stabProj (smSz J) (APF.RMA.box u (θ • negFil W J)) = stabProj (smSz I) (APF.RMA.box u (θ • negFil W I)) := by
  rw [← univMem6 (J := J \ I) Finset.disjoint_sdiff hu θ, Finset.union_sdiff_of_subset h]
/-- 核对stabProj的等式 -/
theorem smSz8 (hI:RenamingDisjoint I u) (hJA:RenamingDisjoint J u) (θ:ℝ≥0) :
    stabProj (smSz I) (APF.RMA.box u (θ • negFil W I)) = stabProj (smSz J) (APF.RMA.box u (θ • negFil W J)) :=
  (smSz14 Finset.subset_union_left hI θ).symm.trans (smSz14 Finset.subset_union_right hJA θ)
/-- 把box嵌套改为右结合 -/
theorem lamSm2 (hd:Disjoint I J) {u₁ lamSm:W.M.F} (h₁:RenamingDisjoint I u₁) (h₂:RenamingDisjoint J lamSm) (θ:ℝ≥0) :
    (APF.RMA.box (APF.RMA.box u₁ lamSm) (θ • negFil W (I ∪ J))) = (APF.RMA.box (APF.RMA.box u₁ (θ • negFil W I)) (APF.RMA.box lamSm (θ • negFil W J))) := by
  rw [union2 hd, boxE]
  exact elimHxEq (valEqZero12 (smSz3 I).symm θ) (valEqZero12 (smSz3 J).symm θ)
    ((top9 h₁).symm.stepH θ) ((submSize18 h₂ hd).symm.stepH θ) ((submSize18 h₁ hd.symm).symm.stepH θ)
    ((top9 h₂).symm.stepH θ) (((submSize18 (leTopMat I) hd.symm).symm.smul θ).stepH θ)
/-- 以乘2的积约束幂 -/
theorem distBd130 (hd:Disjoint I J) {u₁ lamSm:W.M.F} (h₁:RenamingDisjoint I u₁) (h₂:RenamingDisjoint J lamSm) (θ:ℝ≥0)
    (n₁:IsPolar u₁) (n₁':IsPolar (stabProj (smSz I) (APF.RMA.box u₁ (θ • negFil W I)))) :
    dist (stabProj (smSz (I ∪ J)) (APF.RMA.box (APF.RMA.box u₁ lamSm) (θ • negFil W (I ∪ J))))
        (APF.RMA.box (stabProj (smSz I) (APF.RMA.box u₁ (θ • negFil W I))) (stabProj (smSz J) (APF.RMA.box lamSm (θ • negFil W J))))^2 ≤
      2*dist (APF.RMA.box u₁ (θ • negFil W I)) (stabProj (smSz I) (APF.RMA.box u₁ (θ • negFil W I))) *
        radius (polyIff (stabProj (smSz J) (APF.RMA.box lamSm (θ • negFil W J)))) := by
  have on: ∀ {I:Finset MAI} {u:W.M.F}, RenamingDisjoint I u → RenamingDisjoint I (APF.RMA.box u (θ • negFil W I)) := fun {I _} hu =>
    (clA I).1.box _ hu _ ((clA I).1.smul θ _ (leTopMat I))
  have loc := (smSz4 I).1
  rw [lamSm2 hd h₁ h₂, projMonoEq (smSz15 I J) (zAux I J)]
  exact distBd140 hd (dependsSz I) (dependsSz J) (on h₁) (on h₂)
    (mat5 (smSz3 I) ⟨matH loc, (smMat3 loc).monoLeft loc⟩ ⟨matH11 I, I, leTopMat I⟩ n₁ h₁.comapBdL θ).2 n₁'
end APF.ResGeo.UnionSdiff
end
end

/- P.M26407 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA CAT0
variable {K:Type} [Field K] (W:GsGeo K) {Γ Δ Θ:Type}
open Classical in
/-- 按条件分段定义evRange -/
def evRange (θ:ℝ≥0) (u:W.M.F):W.M.F :=
  if h:SmSz u then stabProj (smSz h.choose) (APF.RMA.box u (θ • negFil W h.choose)) else u
open Classical in
/-- 按条件分段定义shiftProj -/
def shiftProj [Fintype Γ] [AddCommGroup Γ] (l:ℝ≥0) (y:(MSS → Γ) → W.M.F) (E:MSS → Γ):W.M.F :=
  if h: ∃ E':MSS → Γ, LocU (pairV E E') then stabProj E (APF.RMA.box (y h.choose) (l • entF W fun ω => E ω+h.choose ω)) else 0
variable {W} [W.IsDense]
/-- 把evRange化为stabProj -/
private theorem smSz18 {I:Finset MAI} {u:W.M.F} (hu:SmSz u) (hI:RenamingDisjoint I u) (θ:ℝ≥0) :
    evRange W θ u = stabProj (smSz I) (APF.RMA.box u (θ • negFil W I)) := by
  rw [evRange, dite_eq_left hu]
  exact UnionSdiff.smSz8 (hu.choose_spec.renamingZ (UnionSdiff.dependsSz _)) hI θ
omit [W.IsDense] in
/-- 素幂滤过中有SmSz (g•u) -/
private theorem SmSz.g {u:W.M.F} (hu:SmSz u) (g:MixRen):SmSz (g • u) :=
  let ⟨I, hI⟩ := hu
  (hI.smul g).impMono ((smSz4 I).1.locA g)
omit [W.IsDense] in
/-- 推出DetBy Z Z'∧DetBy Z' Z -/
private theorem eqv49 {Z:MSS → Γ} {Z':MSS → Δ} (h:Setoid.ker Z = Setoid.ker Z') :
    DetBy Z Z' ∧ DetBy Z' Z := ⟨fun _ _ e => h.ge e, fun _ _ e => h.le e⟩
/-- 将数乘写作evRange值 -/
theorem monoRightEq (g:MixRen) {u:W.M.F} (hu:SmSz u) (θ:ℝ≥0):g • evRange W θ u = evRange W θ (g • u) := by
  obtain ⟨J, hJA⟩ := g.2
  obtain ⟨I, hI⟩ := id hu
  have hg := hJA.mono (Finset.subset_union_right (s₁ := I))
  have on := (hI.renamingZ (UnionSdiff.dependsSz I)).mono (Finset.subset_union_left (s₂ := J))
  have statement_eq_proof_type := eqv49 ((setoidEqInr g (smSz (I ∪ J))).trans (hg.valBdE.1.trans (setoidE _).symm))
  rw [smSz18 hu on, smSz18 (hu.g g) (on.renaming hg), loc3, isoWithEq, smul_comm, UnionSdiff.oneSmulEq3 hg,
    projMonoEq statement_eq_proof_type.1 statement_eq_proof_type.2]
/-- 把evRange化为stabProj -/
theorem iocE {B:InrD} {T:MSS → Γ} (hB:B.Is T) {u:W.M.F} (hu:StabFix T u) (θ:ℝ≥0) :
    evRange W θ u = stabProj T (APF.RMA.box u (θ • B.exAlgClos W)) := by
  have plus := (hu.impMono hB.detLog).g B.g⁻¹
  have statement_eq_proof_type := eqv49 ((setoidEqInr B.g (smSz B.I)).trans hB.symm)
  rw [← smul_inv_smul B.g (evRange W θ u), monoRightEq _ (hu.impMono hB.detLog), smSz18 plus (hu.on hB.ge), loc3, isoWithEq,
    smul_inv_smul, smul_comm, projMonoEq statement_eq_proof_type.1 statement_eq_proof_type.2, InrD.exAlgClos]
/-- 用dist u u'控制距离 -/
theorem distBd25 {u u':W.M.F} (hu:SmSz u) (hu':SmSz u') (θ:ℝ≥0) :
    dist (evRange W θ u) (evRange W θ u') ≤ dist u u' := by
  obtain ⟨I, hI⟩ := id hu
  obtain ⟨J, hJA⟩ := id hu'
  rw [smSz18 hu ((hI.renamingZ (UnionSdiff.dependsSz I)).mono (Finset.subset_union_left (s₂ := J))),
    smSz18 hu' ((hJA.renamingZ (UnionSdiff.dependsSz J)).mono (Finset.subset_union_right (s₁ := I)))]
  refine ((lipschitzProj ((smMatCl _).1.projSmul (smMatCl _).2)).dist_le_mul _ _).trans ?_
  simpa using distBd u (θ • negFil W (I ∪ J)) u' (θ • negFil W (I ∪ J))
/-- 改写得StabFix Z (evRange W θ u) -/
theorem smMat35 {Z:MSS → Γ} (hZImpl:Loc Z) {u:W.M.F} (hu:StabFix Z u) (θ:ℝ≥0):StabFix Z (evRange W θ u) :=
  fun g hg => by rw [monoRightEq g (hu.impMono hZImpl), hu g hg]
/-- 以乘2的积约束幂 -/
private theorem distBd307 {B:InrD} {T₁:MSS → Γ} {Z:MSS → Δ} (hB:B.Is T₁) (hZImpl:B.LocSetoid Z) {u₁ lamSm:W.M.F}
    (h₁:StabFix T₁ u₁) (h₂:StabFix Z lamSm) (θ:ℝ≥0) (n₁:IsPolar u₁) (n₁':IsPolar (evRange W θ u₁)) :
    dist (evRange W θ (APF.RMA.box u₁ lamSm)) (APF.RMA.box (evRange W θ u₁) (evRange W θ lamSm))^2 ≤
      2*dist (APF.RMA.box u₁ (θ • B.exAlgClos W)) (evRange W θ u₁)*radius (polyIff (evRange W θ lamSm)) := by
  obtain ⟨A, hA⟩ := (hZImpl.1.locA B.g⁻¹).exElimInrSr
  have evalEqFderiv:outsidePartL B.I ≤ Setoid.ker (moveVar B.g⁻¹ Z) := by
    rw [← SampPart.moveIff B.g.1, setoidEqInr, ← SampPart.move_mul, ← Subgroup.coe_mul, mul_inv_cancel]
    exact hZImpl.2
  have hBoxE:RenamingDisjoint B.I (B.g⁻¹ • u₁) := h₁.on hB.ge
  have hLam9:RenamingDisjoint (A \ B.I) (B.g⁻¹ • lamSm) :=
    (h₂.smul B.g⁻¹).renamingZ (dependsIffInr.2 ((valBd8 A B.I).le.trans (sup_le hA evalEqFderiv)))
  have p₁ := h₁.impMono hB.detLog
  have p₂ := h₂.impMono hZImpl.1
  have p:SmSz (APF.RMA.box u₁ lamSm) := StabFix.impMono ((smMatCl _).1.box _ (h₁.mono (DependsA.smInj T₁ Z)) _
    (h₂.mono (DependsA.smInj2 T₁ Z))) (hB.detLog.evalEqZero hZImpl.1)
  have on:RenamingDisjoint (B.I ∪ A \ B.I) (APF.RMA.box (B.g⁻¹ • u₁) (B.g⁻¹ • lamSm)) := (clA _).1.box
    _ (hBoxE.mono Finset.subset_union_left) _ (hLam9.mono Finset.subset_union_right)
  have key := UnionSdiff.distBd130 Finset.disjoint_sdiff hBoxE hLam9 θ (n₁.g _)
    (by rw [← smSz18 (p₁.g _) hBoxE, ← monoRightEq _ p₁]; exact n₁'.g _)
  have neg:θ • negFil W B.I = B.g⁻¹ • θ • B.exAlgClos W := by rw [smul_comm, InrD.exAlgClos, inv_smul_smul]
  rwa [← smSz18 (isoWithEq B.g⁻¹ u₁ lamSm ▸ p.g B.g⁻¹) on, ← smSz18 (p₁.g _) hBoxE, ← smSz18 (p₂.g _) hLam9, ← isoWithEq,
    ← monoRightEq _ p, ← monoRightEq _ p₁, ← monoRightEq _ p₂, neg, ← isoWithEq, ← isoWithEq, dist_smul, dist_smul,
    (polyIffE _ _).1] at key
/-- 以平方根项估计距离 -/
theorem distLeSm [Fintype Γ] {T₁:MSS → Γ} {Z:MSS → Δ} (hT:LocU T₁) (h:Indep T₁ Z) {u₁ lamSm:W.M.F}
    (h₁:StabFix T₁ u₁) (h₂:StabFix Z lamSm) (θ:ℝ≥0) (n₁:IsPolar u₁) (n₁':IsPolar (evRange W θ u₁)) :
    dist (evRange W θ (APF.RMA.box u₁ lamSm)) (APF.RMA.box (evRange W θ u₁) (evRange W θ lamSm))^2 ≤
      2*(radius u₁+θ * √(H T₁))*radius (polyIff (evRange W θ lamSm)) := by
  obtain ⟨B, hB, hZImpl⟩ := hT.rangeE h
  refine (distBd307 hB hZImpl h₁ h₂ θ n₁ n₁').trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ zero_le_two) (valNN _))
  have neg:radius (B.exAlgClos W) = √(H T₁) := by
    rw [(mat21 B.topA).1, hB.top, ← radiusentropy (W := W) hT.1, Real.sqrt_sq (valNN _)]
  have triA := dist_triangle_left (APF.RMA.box u₁ (θ • B.exAlgClos W)) 0 u₁
  rw [dist4, val3, neg, add_comm] at triA
  rw [iocE hB h₁]
  exact (distBd14 ((smMatCl T₁).1.projSmul (smMatCl T₁).2) _ (smMatCl T₁).1.zero).trans triA
/-- 双向比较证evRange与box换序 -/
theorem lamSmE [Fintype Γ] {T₁:MSS → Γ} {Z:MSS → Δ} (hT:LocU T₁) (h:Indep T₁ Z) {lamSm:W.M.F} (h₂:StabFix Z lamSm)
    {θ ϱ:ℝ≥0} (hθ:θ ≤ ϱ):evRange W θ (APF.RMA.box (ϱ • entF W T₁) lamSm) = (APF.RMA.box ((ϱ-θ) • entF W T₁) (evRange W θ lamSm)) := by
  obtain ⟨B, hB, hZImpl⟩ := hT.rangeE h
  have fix: ∀ c:ℝ≥0, StabFix T₁ (c • entF W T₁) := fun c => (smMatCl T₁).1.smul c _ (smMat3 hT.1)
  have level:(APF.RMA.box (ϱ • entF W T₁) (θ • B.exAlgClos W)) = (ϱ-θ) • entF W T₁ := by
    have := ((evalIff_2 _ _).add25 (B.topA (W := W)) (ϱ-θ) θ).2
    rwa [tsub_add_cancel_of_le hθ, xIdL, xIdL, hB.top] at this
  have univCard:evRange W θ (ϱ • entF W T₁) = (ϱ-θ) • entF W T₁ := by
    rw [iocE hB (fix ϱ), level]
    exact projEqX ((smMatCl T₁).1.projSmul (smMatCl T₁).2) (fix _)
  have key := distBd307 hB hZImpl (fix ϱ) h₂ θ ((matH hT.1).smul ϱ) (univCard ▸ (matH hT.1).smul _)
  rw [level, univCard, dist_self, mul_zero, zero_mul] at key
  exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm key (sq_nonneg _)))
variable [Fintype Γ] [AddCommGroup Γ]
omit [W.IsDense] in
/-- 将数乘写作stabProj值 -/
private theorem addEqLoc {y:(MSS → Γ) → W.M.F} (hy:Eqv y) (l:ℝ≥0) {E E':MSS → Γ} (h:LocU (pairV E E'))
    (g:MixRen):g • stabProj E (APF.RMA.box (y E') (l • entF W fun ω => E ω+E' ω)) =
      stabProj (moveVar g E) (APF.RMA.box (y (moveVar g E')) (l • entF W fun ω => moveVar g E ω+moveVar g E' ω)) := by
  rw [loc3, isoWithEq, hy g E' (indepIff.1 h).2.1, smul_comm,
    locE g (show Loc fun ω => E ω+E' ω from h.1.comp fun p => p.1+p.2)]
  rfl
omit [W.IsDense] in
/-- 把shiftProj化为stabProj -/
theorem add17 {y:(MSS → Γ) → W.M.F} (hy:Eqv y) (l:ℝ≥0) {E E':MSS → Γ} (h:LocU (pairV E E')) :
    shiftProj W l y E = stabProj E (APF.RMA.box (y E') (l • entF W fun ω => E ω+E' ω)) := by
  have ex: ∃ E':MSS → Γ, LocU (pairV E E') := ⟨E', h⟩
  obtain ⟨-, u₀, i₀⟩ := indepIff.1 ex.choose_spec
  obtain ⟨-, u, i⟩ := indepIff.1 h
  obtain ⟨g, move, keep⟩ := DependsA.algNumsEqConj u₀ u i₀.symm i.symm
  have := addEqLoc hy l ex.choose_spec g
  rw [move, keep] at this
  rw [shiftProj, dite_eq_left ex, ← this]
  exact ((projE (smMatCl E).1 (smMatCl E).2 _).1 g keep).symm
omit [W.IsDense] in
/-- 改写得Eqv (shiftProj W l y) -/
theorem eqv6 {y:(MSS → Γ) → W.M.F} (hy:Eqv y) (l:ℝ≥0):Eqv (shiftProj W l y) := fun g E hE => by
  obtain ⟨E', hEImpl, ind⟩ := isRatLeSqrt Γ hE.1
  have h := indepIff.2 ⟨hE, hEImpl, ind.symm⟩
  rw [add17 hy l h, addEqLoc hy l h, add17 hy l (E := moveVar g E) (E' := moveVar g E') (h.locA g)]
/-- 把APF.RMA.box化为stabProj -/
private theorem eE19 {y:(MSS → Γ) → W.M.F} (hy:Eqv y) (l:ℝ≥0) {A D E':MSS → Γ} (t:DependsA.LeadInlCarrier A D E')
    (hEImpl:LocU E'):(APF.RMA.box (l • entF W D) (shiftProj W l y A)) =
      stabProj (pairV D A) (APF.RMA.box (y E') (l • entF W (pairV D fun ω => A ω+E' ω))) := by
  have sum:DetBy (fun ω => A ω+E' ω) (pairV A E') := DependsA.dependsGt (fun p:Γ × Γ => p.1+p.2) (pairV A E')
  have n := (matH (W := W) t.indA2.1).smul l
  have mvPLam:StabFix D (l • entF W D) := (smMatCl D).1.smul l _ (smMat3 t.indA2.1)
  have xEqZero:StabFix (pairV A E') (y E') := (hy.evalEqU hEImpl).mono (DependsA.smInj2 A E')
  have submoduleZMod_2:StabFix (pairV A E') (l • entF W fun ω => A ω+E' ω) :=
    (smMatCl _).1.smul l _ ((smMat3 (t.indep8.2.1.rootConjecture sum)).mono sum)
  rw [add17 hy l (indepIff.2 ⟨t.indAA, hEImpl, t.indep21⟩),
    ← distUEq t.indep8 (DependsA.smInj A E') n mvPLam ((smMatCl _).1.box _ xEqZero _ submoduleZMod_2), boxMidEqL (y E'),
    (dist3 t.indep8 n mvPLam submoduleZMod_2 xEqZero).2, ← boxE, ← (entropyindep (t.indep8.mono (DependsA.smInjSm D) sum)).1, boxMidEqL]
/-- 验证数乘满足Le -/
theorem liftLeCard {y:(MSS → Γ) → W.M.F} (hy:Eqv y) (l:ℝ≥0):Le (shiftProj W l y) fun E => l • entF W E := by
  intro E D h
  obtain ⟨hE, hD, ind⟩ := indepIff.1 h
  obtain ⟨E', hEImpl, algebraicIndependentNeZero⟩ := isRatLeSqrt Γ h.1
  have t:DependsA.LeadInlCarrier E D E' := ⟨hE, hD, (algebraicIndependentNeZero.elimA ind).2.mono (DependsA.smInjSm E)
    (DependsA.dependsGt Prod.swap (pairV E' D)), (DependsA.indep13 algebraicIndependentNeZero).symm⟩
  have mvPDvdEval: ∀ A:MSS → Γ, DetBy (pairV D fun ω => A ω+D ω) (pairV D A) ∧
      DetBy (pairV D A) (pairV D fun ω => A ω+D ω) := fun A =>
    ⟨DependsA.dependsGt (fun p:Γ × Γ => (p.1, p.2+p.1)) (pairV D A), fun ω ω' e => by
      obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
      exact Prod.ext e₁ (add_right_cancel (e₂.trans (congrArg _ e₁.symm)))⟩
  have sum:(fun ω => E ω+D ω+E' ω) = fun ω => E ω+E' ω+D ω := funext fun _ => add_right_comm _ _ _
  rw [boxMidEqL, boxMidEqL (shiftProj W l y E), eE19 hy l t hEImpl, eE19 hy l (t.left Prod.fst) hEImpl, sum,
    projMonoEq (mvPDvdEval E).1 (mvPDvdEval E).2, leBdEq (mvPDvdEval fun ω => E ω+E' ω).1 (mvPDvdEval _).2]
end APF.ResGeo
end
end

/- P.M50030 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo.LevelLift
open RMA CAT0
section Cone
variable {X:Type} [MetricSpace X] [RMA X] [CAT0 X] {σ:Type}
/-- 改写得boxSum s u=boxSum s v -/
theorem spanE {s:Finset σ} {u v:σ → X} (h: ∀ i ∈ s, u i = v i):boxSum s u = boxSum s v := by
  rw [boxSum, boxSum, List.map_congr_left fun i hi => h i (Finset.mem_toList.1 hi)]
/-- 把boxSum化为APF.RMA.box -/
theorem span14 [DecidableEq σ] {a b:σ} (h:a ≠ b) (u:σ → X):boxSum {a, b} u = (APF.RMA.box (u a) (u b)) := by
  have perm:({a, b}:Finset σ).toList.Perm [a, b] := by
    simpa using Finset.toList_insert (s := {b}) (a := a) (by simpa using h)
  rcases List.perm_pair.1 perm with e | e <;> simp [boxSum, e, boxMidEqL (u b)]
/-- 把boxSum化为APF.RMA.box -/
theorem span6 (u:Fin 2 → X):boxSum Finset.univ u = (APF.RMA.box (u 0) (u 1)) :=
  span14 (a := (0:Fin 2)) (b := 1) (by simp) u
/-- 化简得boxSum s u=0 -/
theorem spanEqZero4 {s:Finset σ} {u:σ → X} (h: ∀ i ∈ s, u i = 0):boxSum s u = 0 :=
  BoxSum.spanA (𝒦 := {0}) ⟨rfl, by simp, by simp⟩ h
/-- 分情形得boxSum s u=u a -/
theorem span9 {s:Finset σ} {a:σ} (ha:a ∈ s) {u:σ → X} (hu: ∀ i ∈ s, i ≠ a → u i = 0) :
    boxSum s u = u a := by
  classical
  have flat:SmulInfixl (Set.range fun c:ℝ≥0 => c • u a) := by
    refine ⟨⟨0, RMA.valEqZero3 _⟩, ?_, ?_, ?_⟩
    · rintro c _ ⟨b, rfl⟩; exact ⟨c*b, mul_smul _ _ _⟩
    · rintro _ ⟨b, rfl⟩ _ ⟨c, rfl⟩; exact ⟨b+c, (add5 _ _ _).symm⟩
    · rintro _ ⟨b, rfl⟩ _ ⟨c, rfl⟩ z -
      rw [add5, matE2, matE2, matE2, NNReal.coe_add, add_mul]
  rw [← Finset.insert_erase ha, span4 flat (Finset.notMem_erase a s),
    spanEqZero4 fun i hi => hu i (Finset.mem_of_mem_erase hi) (Finset.ne_of_mem_erase hi), boxEqTop]
  intro i hi
  rcases eq_or_ne i a with rfl | hNeA
  · exact ⟨1, one_smul _ _⟩
  · rw [hu i (by rwa [Finset.insert_erase ha] at hi) hNeA]; exact flat.zero
/-- 把box嵌套改为右结合 -/
theorem SmulInfixl.elimBoxEq {𝒦:Set X} (h:SmulInfixl 𝒦) {a b c d:X} (ha:a ∈ 𝒦) (hb:b ∈ 𝒦) (hc:c ∈ 𝒦)
    (hd:d ∈ 𝒦):(APF.RMA.box (APF.RMA.box a b) (APF.RMA.box c d)) = (APF.RMA.box (APF.RMA.box a c) (APF.RMA.box b d)) := by
  rw [h.elimA ha hb (h.box _ hc _ hd), ← h.elimA hb hc hd, boxMidEqL b c, h.elimA hc hb hd,
    ← h.elimA ha hc (h.box _ hb _ hd)]
/-- 对s归纳证box与boxSum换序 -/
theorem span5 {𝒦:Set X} (h:SmulInfixl 𝒦) {s:Finset σ} {u v:σ → X} (hu: ∀ i ∈ s, u i ∈ 𝒦)
    (hvAux: ∀ i ∈ s, v i ∈ 𝒦):(APF.RMA.box (boxSum s u) (boxSum s v)) = boxSum s fun i => (APF.RMA.box (u i) (v i)) := by
  classical
  have cone:BoxSum 𝒦 := ⟨h.zero, h.smul, h.box⟩
  induction s using Finset.induction_on with
  | empty => simp [boxSum]
  | insert a s ha ih =>
    have hu' := fun i hi => hu i (Finset.mem_insert_of_mem hi)
    have hv' := fun i hi => hvAux i (Finset.mem_insert_of_mem hi)
    rw [span4 h ha hu, span4 h ha hvAux, span4 h ha fun i hi => h.box _ (hu i hi) _ (hvAux i hi),
      ← ih hu' hv', SmulInfixl.elimBoxEq h (hu a (by simp)) (cone.spanA hu') (hvAux a (by simp)) (cone.spanA hv')]
/-- 拆配对并提取半径平方 -/
theorem mat31 (ξ x:X):cPair ξ (APF.RMA.box x ξ) = cPair ξ x+radius ξ^2 := by
  have h₁ := dist4 x ξ
  have h₂ := dist4 ξ x
  rw [boxMidEqL ξ x] at h₂
  rw [cPair, h₂, powEqMat, matE x]
  ring
/-- 线性组合传递cPair条件 -/
theorem mat654 {n n' x y:X} (h:(APF.RMA.box n n') = 0) (hx:cPair x n = 0 ∧ cPair x n' = 0) (hy:cPair y n = 0 ∧ cPair y n' = 0) :
    cPair (APF.RMA.box x y) n = 0 ∧ cPair (APF.RMA.box x y) n' = 0 := by
  have h₁ := matBd n x y
  have h₂ := matBd n' x y
  have h₃ := matNonpos2 h (APF.RMA.box x y)
  simp only [matE n, matE n', hx.1, hx.2, hy.1, hy.2] at h₁ h₂
  constructor <;> linarith
/-- 用半径控制乘(N+1)的积 -/
theorem grpLeAdd (u:ℕ → X) (N:ℕ):(N+1)*radius (grpOver u N) ≤ radius (succBoxMem u (N+1)) := by
  have pos:(0:ℝ) < N+1 := by positivity
  have h₁ := (sumEqPow (Finset.range (N+1)) (fun _ => 1/(N+1:ℝ)) u (fun _ _ => by positivity)
    (by simp; field_simp)).2
  rw [← Finset.mul_sum] at h₁
  change _ * ∑ i ∈ _, cPair (u i) (grpOver u N) = radius (grpOver u N)^2 at h₁
  simp only [matE _ (grpOver u N)] at h₁
  have h₂ := (rangeLeMat (grpOver u N) u (N+1)).trans (le_abs_self _ |>.trans (matLeMul _ _))
  rcases (valNN (grpOver u N)).eq_or_lt with e | lt
  · rw [← e, mul_zero]; exact valNN _
  · refine le_of_mul_le_mul_left ?_ lt
    have: ∑ i ∈ Finset.range (N+1), cPair (grpOver u N) (u i) = (N+1)*radius (grpOver u N)^2 := by
      rw [← h₁]; field_simp
    nlinarith
/-- 对m归纳证radius对和的封闭性 -/
theorem grpLeDist {ξ:X} {P N:ℕ → X} (topA: ∀ i, (APF.RMA.box (N i) (P i)) = 0) (hξ: ∀ i, cPair ξ (N i) = 0 ∧ cPair ξ (P i) = 0)
    (hN: ∀ i i', i' ≠ i → cPair (N i') (N i) = 0 ∧ cPair (N i') (P i) = 0) {C:ℝ} (hC: ∀ i, radius (N i)^2 = C)
    (n:ℕ):radius (grpOver (fun i => (APF.RMA.box ξ (N i))) n)^2 ≤ radius ξ^2+C/(n+1) ∧
      dist (grpOver (fun i => (APF.RMA.box ξ (N i))) n) ξ^2 ≤ C/(n+1) := by
  have par: ∀ {i x}, cPair x (N i) = 0 ∧ cPair x (P i) = 0 → RMA.BindD (N i) (P i) x := fun hx => by
    rw [RMA.BindD, hx.1, hx.2, add_zero]
  have sum: ∀ m, (∀ i ≥ m, cPair (succBoxMem (fun i => (APF.RMA.box ξ (N i))) m) (N i) = 0 ∧
      cPair (succBoxMem (fun i => (APF.RMA.box ξ (N i))) m) (P i) = 0) ∧ cPair ξ (succBoxMem (fun i => (APF.RMA.box ξ (N i))) m) = m*radius ξ^2 ∧
      radius (succBoxMem (fun i => (APF.RMA.box ξ (N i))) m)^2 = m^2*radius ξ^2+m*C := by
    intro m
    induction m with
    | zero => simp [succBoxMem]
    | succ m ih =>
      obtain ⟨i₁, i₂, i₃⟩ := ih
      have p₁ := mat654 (topA m) (i₁ m le_rfl) (hξ m)
      refine ⟨fun i hi => mat654 (topA i) (i₁ i (by omega)) (mat654 (topA i) (hξ i) (hN i m (by omega))), ?_⟩
      rw [succBoxMem, ← RMA.BindD.elimA (topA m) (par (i₁ m le_rfl)) (par (hξ m)),
        RMA.BindD.matBd (topA m) (par p₁) (par (hξ m)), mat31, powEqMat, powEqMat, p₁.1, (hξ m).1,
        matE _ ξ, i₂, i₃, hC]
      push_cast
      constructor <;> ring
  have pos:(0:ℝ) < n+1 := by positivity
  have h₁:radius (grpOver (fun i => (APF.RMA.box ξ (N i))) n)^2 ≤ radius ξ^2+C/(n+1) := by
    have := pow_le_pow_left₀ (mul_nonneg pos.le (valNN _)) (grpLeAdd (fun i => (APF.RMA.box ξ (N i))) n) 2
    rw [(sum _).2.2, mul_pow] at this
    push_cast at this
    refine le_of_mul_le_mul_left (this.trans_eq ?_) (pow_pos pos 2)
    field_simp
  have h₂ := (grpOverMem (fun i => (APF.RMA.box ξ (N i))) n).1 ξ
  simp only [matE _ ξ, boxMidEqL ξ, mat31, (hξ _).1, zero_add, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul] at h₂
  simp only [boxMidEqL _ ξ] at h₂
  push_cast at h₂
  rw [mul_div_cancel_left₀ _ pos.ne'] at h₂
  exact ⟨h₁, by rw [intIoi, matE]; linarith⟩
/-- 改写得grpOver u N=grpOver v N -/
theorem unfoldEqEq {u v:ℕ → X} {N:ℕ} (h: ∀ i ≤ N, u i = v i):grpOver u N = grpOver v N := by
  refine dist_le_zero.1 (((grpOverMem u N).2.2.1 v).trans_eq ?_)
  rw [Finset.sum_eq_zero fun i hi => by rw [h i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)), dist_self], zero_div]
end Cone
section Ray
variable {K:Type} [Field K] {M M':FMS.{0} K}
/-- 推出RMA.BindD a a' x -/
theorem evalIffSmul2 {a a' x:M.F} (h:L2F.IsOpp a a') (hx:L2F.stepCan a a' x):RMA.BindD a a' x :=
  (h.sEqStep x).1 hx
/-- 素幂滤过中有L2F.IsOpp a' a -/
theorem evalIffSmul4 {a a':M.F} (h:L2F.IsOpp a a'):L2F.IsOpp a' a := (boxMidEqL a' a).trans h
/-- 验证条件集满足BoxSum -/
theorem evalIffSmul {a a':M.F} (h:L2F.IsOpp a a'):BoxSum {x | L2F.stepCan a a' x} where
  zero := (h.sEqStep _).2 (evalIff_2 a a')
  smul c _ hx := (h.sEqStep _).2 ((evalIffSmul2 h hx).smul c)
  box _ hx _ hy := (h.sEqStep _).2 (RMA.BindD.box h (evalIffSmul2 h hx) (evalIffSmul2 h hy))
/-- 按定义得IsAsymptotic Ξ x x -/
theorem leTransEq (Ξ x:M.F):IsAsymptotic Ξ x x := leTransEq2 (t := 0) rfl
/-- 推出IsAsymptotic Ξ y x -/
theorem leTransEq3 {Ξ x y:M.F} (h:IsAsymptotic Ξ x y):IsAsymptotic Ξ y x := (distMes2 Ξ y x).trans h
/-- 双向比较得IsAsymptotic Ξ x z -/
theorem valStrictBd3 {Ξ x y z:M.F} (h:IsAsymptotic Ξ x y) (h':IsAsymptotic Ξ y z):IsAsymptotic Ξ x z :=
  le_antisymm ((distMesBd Ξ x y z).trans_eq (by rw [h, h', add_zero])) (distMesNonneg Ξ x z)
/-- 推出IsAsymptotic Ξ (c•x) (c•y) -/
theorem sfGe {Ξ x y:M.F} (h:IsAsymptotic Ξ x y) (c:ℝ≥0):IsAsymptotic Ξ (c • x) (c • y) := by
  rw [IsAsymptotic, distMes, h, mul_zero]
/-- 按定义证asymptoticDist的上界 -/
theorem distMesBd2 {Ξ x y:M.F} {hyA2 x' y':M'.F}
    (h: ∀ t:ℝ≥0, dist (APF.RMA.box x (t • Ξ)) (APF.RMA.box y (t • Ξ)) ≤ dist (APF.RMA.box x' (t • hyA2)) (APF.RMA.box y' (t • hyA2))) :
    asymptoticDist Ξ x y ≤ asymptoticDist hyA2 x' y' := ciInf_mono ⟨0, by rintro _ ⟨t, rfl⟩; exact dist_nonneg⟩ h
end Ray
section Model
variable {K:Type} [Field K] {W:GsGeo K} {Γ Δ Θ:Type}
/-- 用RenamingDisjoint刻画sr3 -/
theorem srIff {I:Finset MAI} {y:W.M.F}:(InrD.cardLeMul I).sr3 y ↔ RenamingDisjoint I y := by
  rw [InrD.sr3, InrD.cardLeMul, inv_one, one_smul]
/-- 用StepIntg W I y刻画saMvP -/
theorem iffInvOneOneSmul {I:Finset MAI} {y:W.M.F}:(InrD.cardLeMul I).saMvP W y ↔ StepIntg W I y := by
  rw [InrD.saMvP, InrD.cardLeMul, inv_one, one_smul]
/-- 把exAlgClos化为negFil W I -/
theorem oneDisjointEq (I:Finset MAI):(InrD.cardLeMul I).exAlgClos W = negFil W I := one_smul _ _
/-- 按定义证明ar8 -/
theorem ar8 (g:MixRen) {I J:Finset MAI} (h:Disjoint I J) :
    (InrD.mk g (I ∪ J)).ArH ⟨g, I⟩ ⟨g, J⟩ := ⟨g, I, J, h, rfl, rfl, rfl, rfl, rfl, rfl⟩
/-- 逐点得γ•y=y -/
theorem yId8 {X:Type} [MulAction MixRen X] {B:InrD} {y:X} (hy:B.sr3 y) {γ:MixRen}
    (h₁: ∀ ω, B.exHt (γ.1 ω) ω) (h₂: ∀ a b, B.evalEqFderiv a b → B.evalEqFderiv (γ.1 a) (γ.1 b)):γ • y = y := by
  obtain ⟨J, hJA⟩ := (B.g⁻¹*γ*B.g).2
  have suppAlg:Renaming (B.g⁻¹*γ*B.g).1 (J \ B.I) := by
    refine ⟨fun ω => funext fun n => ?_, fun ω ω' e => funext fun n => ?_⟩
    · by_cases hn:n.1 ∈ B.I
      · simpa using congrFun (h₁ (B.g.1 ω)) ⟨n.1, hn⟩
      · exact congrFun (hJA.1 ω) ⟨n.1, fun hJA => n.2 (Finset.mem_sdiff.2 ⟨hJA, hn⟩)⟩
    · obtain ⟨real56, hnI⟩ := Finset.mem_sdiff.1 n.2
      let ω₁:MSS := fun m => if m ∈ B.I then ω' m else ω m
      have e₁ := congrFun (h₂ (B.g.1 ω) (B.g.1 ω₁) (funext fun m => by simp [ω₁, m.2])) ⟨n.1, hnI⟩
      have e₂ := congrFun (hJA.2 ω₁ ω' (funext fun m => by
        by_cases hm:m.1 ∈ B.I
        · simp [ω₁, hm]
        · simpa [ω₁, hm] using congrFun e ⟨m.1, Finset.mem_sdiff.2 ⟨m.2, hm⟩⟩)) ⟨n.1, real56⟩
      exact e₁.trans e₂
  have := hy _ _ suppAlg Finset.disjoint_sdiff
  rw [mul_smul, mul_smul, smul_inv_smul] at this
  exact smul_left_cancel _ this
variable [W.IsDense]
/-- 验证素幂滤过的RMA.BindD -/
theorem top4 {B:InrD} {y:W.M.F} (h:B.sr3 y):RMA.BindD (B.top W) (B.exAlgClos W) y :=
  evalIffSmul2 B.topA (InrD.topA3 h)
omit [W.IsDense] in
/-- 素幂滤过中APF.RMA.box为零 -/
theorem topEqZero (B:InrD):(APF.RMA.box (B.exAlgClos W) (B.top W)) = 0 := evalIffSmul4 B.topA
/-- 化简证核对box对cPair的影响 -/
theorem mat27 {Z:MSS → Γ} {Z':MSS → Δ} (h:Indep Z Z') {x y u:W.M.F} (hN:IsPolar x) (hx:StabFix Z x)
    (hy:StabFix Z' y) (hu:StabFix Z' u):cPair (APF.RMA.box x y) u = cPair y u := by
  simpa using (dist2 h hN (x' := 0) (fun p _ => (matEqZero2 p).le) (by simpa using hN) hx
    (smMatCl Z).1.zero hy hu).2.1
/-- 核对box对asymptoticDist的影响 -/
theorem distMes3 {I J:Finset MAI} (hd:Disjoint J I) {Ξ finiteSet_5 x y:W.M.F} (hN:IsPolar finiteSet_5) (h₂:RenamingDisjoint J finiteSet_5)
    (powerSeriesCoeff_13:RenamingDisjoint I Ξ) (hx:RenamingDisjoint I x) (hy:RenamingDisjoint I y):asymptoticDist (APF.RMA.box Ξ finiteSet_5) x y = asymptoticDist Ξ x y := by
  refine iInf_congr fun t => ?_
  have on:(InrD.cardLeMul J).sr3 (t • finiteSet_5) := srIff.2 ((clA J).1.smul t _ h₂)
  have off: ∀ {z:W.M.F}, RenamingDisjoint I z → (InrD.cardLeMul J).saMvP W z := fun hz => iffInvOneOneSmul.2 (hz.exMvPEval hd)
  have submoduleMatrix_218 := (clA I).1.smul t _ powerSeriesCoeff_13
  have e: ∀ {z:W.M.F}, RenamingDisjoint I z → (APF.RMA.box z (t • (APF.RMA.box Ξ finiteSet_5))) = (APF.RMA.box (t • finiteSet_5) (APF.RMA.box z (t • Ξ))) := fun {z} hz => by
    rw [boxMidEqL z (t • Ξ), (dist21 (hN.smul t) on (off submoduleMatrix_218) (off hz)).2, boxE, boxMidEqL (t • Ξ), boxMidEqL z]
  rw [e hx, e hy]
  exact (dist21 (hN.smul t) on (off ((clA I).1.box _ hx _ submoduleMatrix_218))
    (off ((clA I).1.box _ hy _ submoduleMatrix_218))).1
end Model
end APF.ResGeo.LevelLift
end
end

/- P.M30734 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo.LevelLift
open RMA CAT0
variable {K:Type} [Field K] {W:GsGeo K} {Γ Δ Θ:Type}
/-- 一般位置中有LocU (f∘E) -/
theorem equivOfBijective [Fintype Γ] [Fintype Δ] {E:MSS → Γ} (h:LocU E) {f:Γ → Δ} (hf:Function.Bijective f) :
    LocU (f ∘ E) := h.comp (uniqueSymmApply (Equiv.ofBijective f hf))
/-- 由同余性得DetBy (f∘Z) Z -/
theorem dependsGt (Z:MSS → Γ) (f:Γ → Δ):DetBy (f ∘ Z) Z := fun _ _ e => congrArg f e
/-- 由同余性得DetBy Z (pairV Z Z') -/
theorem smInj (Z:MSS → Γ) (Z':MSS → Δ):DetBy Z (pairV Z Z') := fun _ _ e => congrArg Prod.fst e
/-- 由同余性得DetBy Z' (pairV Z Z') -/
theorem smInj2 (Z:MSS → Γ) (Z':MSS → Δ):DetBy Z' (pairV Z Z') := fun _ _ e => congrArg Prod.snd e
/-- 用外延性得B.Is (f∘Z) -/
theorem setoidEqIff {B:InrD} {Z:MSS → Γ} (h:B.Is Z) {f:Γ → Δ} (hf:Function.Injective f):B.Is (f ∘ Z) := by
  rw [InrD.Is, ← h]
  exact Setoid.ext fun _ _ => hf.eq_iff
/-- 改写得B.SetoidKer Z' -/
theorem smSmMat {B:InrD} {Z:MSS → Γ} {Z':MSS → Δ} (h:B.Is Z) (h':DetBy Z' Z):B.SetoidKer Z' := by
  rw [InrD.SetoidKer, ← h]
  exact fun a b e => h' a b e
/-- 一般位置中有B.sr3 y -/
theorem sr29 {B:InrD} {Z:MSS → Γ} (h:B.Is Z) {y:W.M.F} (hy:StabFix Z y):B.sr3 y :=
  hy.on (smSmMat h fun _ _ e => e)
/-- 要求组合valE2与is等条件 -/
structure GeneralPositionA [Fintype Γ] (I:Finset MAI) (e:MSS → Γ):Prop where
  valE2:LocU e
  is:(InrD.cardLeMul I).Is e
namespace GeneralPositionA
variable [Fintype Γ] [Fintype Δ] {I J:Finset MAI} {e:MSS → Γ} {w:MSS → Δ}
/-- e (I:Set MAI)满足DependsOn -/
theorem mvPEqZero (h:GeneralPositionA I e):DependsOn e (I:Set MAI) := dependsIffInr.2 h.is.ge
/-- 一般位置中有Indep e w -/
theorem pEqZero (h:GeneralPositionA I e) (h':GeneralPositionA J w) (hd:Disjoint I J):Indep e w := indepA h.mvPEqZero h'.mvPEqZero hd
/-- 改写传递GeneralPositionA条件 -/
theorem evalEqZero (h:GeneralPositionA I e) (h':GeneralPositionA J w) (hd:Disjoint I J):GeneralPositionA (I ∪ J) (pairV e w) :=
  ⟨indepIff.2 ⟨h.valE2, h'.valE2, h.pEqZero h' hd⟩, by
    rw [InrD.Is, setoid9, h.is, h'.is]; exact (valBdE3 I J).symm⟩
/-- 推出GeneralPositionA I (f∘e) -/
theorem bijGtCurve (h:GeneralPositionA I e) {f:Γ → Δ} (hf:Function.Bijective f):GeneralPositionA I (f ∘ e) :=
  ⟨equivOfBijective h.valE2 hf, setoidEqIff h.is hf.1⟩
/-- 推出RenamingDisjoint I y -/
theorem renamingZ (h:GeneralPositionA I e) {y:W.M.F} (hy:StabFix e y):RenamingDisjoint I y := hy.renamingZ h.mvPEqZero
/-- 把negFil W I化为APF.RMA.box -/
theorem unionE (h':GeneralPositionA J w) (hd:Disjoint I J):negFil W I = (APF.RMA.box (entF W w) (negFil W (I ∪ J))) := by
  have := (ar8 1 hd).topE (W := W) |>.2.2
  rwa [← InrD.cardLeMul, ← InrD.cardLeMul, ← InrD.cardLeMul, oneDisjointEq, oneDisjointEq, h'.is.top] at this
end GeneralPositionA
variable [W.IsDense]
/-- 改写证合并两次box运算 -/
theorem elimHzEq {B:InrD} {z:MSS → Γ} {z':MSS → Δ} (h:Indep z z') (hz:B.SetoidKer z) (hz':B.SetoidKer z') :
    (APF.RMA.box (entF W z) (APF.RMA.box (entF W z') (B.exAlgClos W))) = (APF.RMA.box (entF W (pairV z z')) (B.exAlgClos W)) := by
  rw [(entropyindep h).1, RMA.BindD.elimA (topEqZero B) (top4 ((smMat3 h.1).on hz)).symm
    (top4 ((smMat3 h.2.1).on hz')).symm]
/-- 改写证核对boxElimEq的box变换 -/
theorem boxElimEq {B:InrD} {x y:W.M.F} (hx:B.sr3 x) (hy:B.sr3 y) (θ:ℝ≥0) :
    (APF.RMA.box x (θ • (APF.RMA.box y (B.exAlgClos W)))) = (APF.RMA.box (APF.RMA.box x (θ • y)) (θ • B.exAlgClos W)) := by
  rw [boxE, RMA.BindD.elimA (valEqZero12 (topEqZero B) θ) ((top4 hx).symm.stepH θ)
    ((top4 ((subrIsCl B).1.smul θ _ hy)).symm.stepH θ)]
variable [Fintype Γ] [AddCommGroup Γ]
/-- 要求SmNegDisjoint含powBd57及和 -/
structure SmNegDisjoint (θ:ℝ≥0) (M P:(MSS → Γ) → W.M.F):Prop where
  powBd57:CtrEqv M
  instProperSpaceMat:CtrEqv P
  sum: ∀ e, LocU e → (APF.RMA.box (P e) (M e)) = θ • entF W e
  le:Le M fun e => θ • entF W e
  neg: ∀ e, LocU e → M (fun ω => -e ω) = M e
/-- 给出一般位置条件 -/
def generalPosition2 (W:GsGeo K) (I:Finset MAI) (e w:MSS → Γ):W.M.F :=
  (APF.RMA.box (entF W (fun ω => e ω+w ω)) (negFil W I))
variable {θ:ℝ≥0} {M P:(MSS → Γ) → W.M.F} {I J J':Finset MAI} {e w w':MSS → Γ}
omit [W.IsDense] in
/-- 用外延性证明union3 -/
theorem union3 (he:GeneralPositionA I e) (hw:GeneralPositionA J w) (hd:Disjoint I J) :
    (∃ B:InrD, B.Is e ∧ B.exAlgClos W = generalPosition2 W (I ∪ J) e w) ∧ ∃ B:InrD, B.Is w ∧ B.exAlgClos W = generalPosition2 W (I ∪ J) e w := by
  have g₁ := (he.evalEqZero hw hd).bijGtCurve (f := fun x => (x.1, x.1+x.2))
    (Finite.injective_iff_bijective.1 fun x y h => by
      obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
      exact Prod.ext h₁ (add_left_cancel (h₂.trans (congrArg (· + y.2) h₁.symm))))
  have g₂ := (he.evalEqZero hw hd).bijGtCurve (f := fun x => (x.2, x.1+x.2))
    (Finite.injective_iff_bijective.1 fun x y h => by
      obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
      exact Prod.ext (add_right_cancel (h₂.trans (congrArg _ h₁.symm))) h₁)
  obtain ⟨B₁, B₂, s, b₁, b₂⟩ := InrD.fEqCoeff (E := e) (E' := fun ω => e ω+w ω) g₁.is g₁.valE2
  obtain ⟨B₃, B₄, s', b₃, b₄⟩ := InrD.fEqCoeff (E := w) (E' := fun ω => e ω+w ω) g₂.is g₂.valE2
  exact ⟨⟨B₁, b₁, by rw [s.topE.2.2, b₂.top, oneDisjointEq, generalPosition2]⟩, B₃, b₃, by
    rw [s'.topE.2.2, b₄.top, oneDisjointEq, generalPosition2]⟩
omit [W.IsDense] in
/-- 由单调性验证RenamingDisjoint -/
theorem clBox (he:GeneralPositionA I e) (hw:GeneralPositionA J w) (hd:Disjoint I J) :
    RenamingDisjoint (I ∪ J) (generalPosition2 W (I ∪ J) e w) := by
  have g := he.evalEqZero hw hd
  have f:DetBy (fun ω => e ω+w ω) (pairV e w) := dependsGt (pairV e w) fun x => x.1+x.2
  refine (clA _).1.box _ (g.renamingZ ((smMat3 (g.valE2.1.rootConjecture f)).mono f)) _ ?_
  rw [← oneDisjointEq]
  exact srIff.1 (InrD.srTop _).2
/-- M e换成M w不改变box -/
theorem SmNegDisjoint.swap (h:SmNegDisjoint θ M P) (he:GeneralPositionA I e) (hw:GeneralPositionA J w) (hd:Disjoint I J) :
    (APF.RMA.box (M e) (θ • generalPosition2 W (I ∪ J) e w)) = (APF.RMA.box (M w) (θ • generalPosition2 W (I ∪ J) e w)) := by
  have g := he.evalEqZero hw hd
  have f:DetBy (fun ω => e ω+w ω) (pairV e w) := dependsGt (pairV e w) fun x => x.1+x.2
  have u := indepIff.1 (equivOfBijective g.valE2 (f := fun x => (-x.2, x.1+x.2))
    (Finite.injective_iff_bijective.1 fun x y h => by
      obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
      have h₁:x.2 = y.2 := neg_injective h₁
      exact Prod.ext (add_right_cancel (h₂.trans (congrArg _ h₁.symm))) h₁) :
    LocU (pairV (fun ω => -w ω) fun ω => e ω+w ω))
  have tiA := add10 h.powBd57.eqv h.le u.1 u.2.2 id
  have on := sr29 g.is ((smMat3 (W := W) u.2.1.1).mono f)
  simp only [id, neg_add_cancel_comm_assoc] at tiA
  rw [generalPosition2, ← oneDisjointEq, boxElimEq (sr29 g.is ((h.powBd57.eqv.evalEqU he.valE2).mono (smInj e w))) on,
    boxElimEq (sr29 g.is ((h.powBd57.eqv.evalEqU hw.valE2).mono (smInj2 e w))) on, ← h.neg w hw.valE2, ← tiA]
/-- 由valEqZero12推得topA -/
theorem SmNegDisjoint.topA (h:SmNegDisjoint θ M P) (hw:LocU w) {B:InrD} (hB:B.Is w) :
    (APF.RMA.box (APF.RMA.box (M w) (θ • B.exAlgClos W)) (P w)) = 0 ∧ IsPolar (APF.RMA.box (M w) (θ • B.exAlgClos W)) ∧ B.sr3 (APF.RMA.box (M w) (θ • B.exAlgClos W)) := by
  have hMonoEqInl := sr29 hB (h.powBd57.eqv.evalEqU hw)
  have hSubGt_3 := sr29 hB (h.instProperSpaceMat.eqv.evalEqU hw)
  refine ⟨?_, (mat5 B.topA ⟨B.top2.1, B.srTop.1.monoLeft⟩ ⟨B.top2.2, B.srTop.2.monoLeft⟩ (h.powBd57.isCentered w hw)
    (InrD.topA3 hMonoEqInl) θ).2, (subrIsCl B).1.box _ hMonoEqInl _ ((subrIsCl B).1.smul θ _ B.srTop.2)⟩
  rw [boxMidEqL, ← RMA.BindD.elimA (valEqZero12 (topEqZero B) θ) ((top4 hSubGt_3).symm.stepH θ)
    ((top4 hMonoEqInl).symm.stepH θ), h.sum w hw, ← hB.top]
  exact valEqZero12 B.topA θ
/-- 构造cPair所需见证 -/
theorem SmNegDisjoint.suppE (h:SmNegDisjoint θ M P) (he:GeneralPositionA I e) (hw:GeneralPositionA J w) (hw':GeneralPositionA J' w') (hd:Disjoint I J)
    (hd':Disjoint I J') (hJA:Disjoint J J') :
    cPair (APF.RMA.box (M e) (θ • generalPosition2 W (I ∪ J') e w')) (APF.RMA.box (M e) (θ • generalPosition2 W (I ∪ J) e w)) = 0 ∧
      cPair (APF.RMA.box (M e) (θ • generalPosition2 W (I ∪ J') e w')) (P w) = 0 := by
  have d₃:Disjoint (I ∪ J) J' := Finset.disjoint_union_left.2 ⟨hd', hJA⟩
  have hDisjointEqDisjointUnionLeft:Disjoint (I ∪ J') J := Finset.disjoint_union_left.2 ⟨hd, hJA.symm⟩
  constructor
  · let x:MSS → Γ := fun ω => e ω+w ω+w' ω
    have g:GeneralPositionA (I ∪ J ∪ J') (pairV w (pairV w' x)) := ((he.evalEqZero hw hd).evalEqZero hw' d₃).bijGtCurve
      (f := fun y => (y.1.2, y.2, y.1.1+y.1.2+y.2)) (Function.bijective_iff_has_inverse.2
        ⟨fun y => ((y.2.2-y.2.1-y.1, y.1), y.2.1), fun y => by simp, fun y => by simp⟩)
    obtain ⟨torZMod, impMulDivCan, smAux59⟩ := indepIff.1 g.valE2
    obtain ⟨B₁, B₂, s, b₁, b₂⟩ := InrD.fEqCoeff g.is g.valE2
    obtain ⟨B₃, B₄, s', b₃, b₄⟩ := InrD.fEqCoeff b₂ impMulDivCan
    have sm37 := smInj w (pairV w' x)
    have fw':DetBy w' (pairV w (pairV w' x)) := dependsGt (pairV w (pairV w' x)) fun y => y.2.1
    have fx:DetBy x (pairV w (pairV w' x)) := dependsGt (pairV w (pairV w' x)) fun y => y.2.2
    have subMemL: ∀ {J J':Finset MAI} {w w':MSS → Γ}, GeneralPositionA J w → GeneralPositionA J' w' → Disjoint I J → Disjoint (I ∪ J) J' →
        generalPosition2 W (I ∪ J) e w = (APF.RMA.box (entF W (pairV (fun ω => e ω+w ω+w' ω) w')) (negFil W (I ∪ J ∪ J'))) := by
      intro J J' w w' hw hw' hd d₃
      have g := (he.evalEqZero hw hd).evalEqZero hw' d₃
      have f:DetBy (fun ω => e ω+w ω) (pairV e w) := dependsGt (pairV e w) fun x => x.1+x.2
      rw [generalPosition2, hw'.unionE d₃, ← oneDisjointEq, elimHzEq (((he.evalEqZero hw hd).pEqZero hw' d₃).mono f fun _ _ e => e)
        (smSmMat g.is fun a b e => f a b (smInj _ _ a b e)) (smSmMat g.is (smInj2 _ _))]
      congr 1
      refine leBdEq (fun a b h => ?_) fun a b h => ?_ <;> obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
      · exact Prod.ext (add_right_cancel (h₁.trans (congrArg _ h₂.symm))) h₂
      · exact Prod.ext (congrArg₂ (· + ·) h₁ h₂) h₂
    have n₁:B₁.exAlgClos W = generalPosition2 W (I ∪ J) e w := by
      rw [s.topE.2.2, b₂.top, oneDisjointEq, subMemL hw hw' hd d₃]
      congr 1
      exact leBdEq (dependsGt _ Prod.swap) (dependsGt _ Prod.swap)
    have n₃:B₃.exAlgClos W = generalPosition2 W (I ∪ J') e w' := by
      rw [s'.topE.2.2, b₄.top, s.symm.topE.2.2, b₁.top,
        elimHzEq (smAux59.symm.mono (smInj2 w' x) fun _ _ e => e) (smSmMat g.is fx) (smSmMat g.is sm37),
        subMemL hw' hw hd' hDisjointEqDisjointUnionLeft, oneDisjointEq, Finset.union_right_comm]
      simp only [x, add_right_comm]
    rw [h.swap he hw hd, h.swap he hw' hd', ← n₁, ← n₃, matE]
    exact matEqZero8 (h.topA torZMod b₁).2.1 (h.topA torZMod b₁).2.2 (s.srIffMat (s'.on (h.topA hw'.valE2 b₃).2.2))
  · rw [matE]
    exact matEqZero6 hDisjointEqDisjointUnionLeft.symm (h.instProperSpaceMat.isCentered w hw.valE2) (hw.renamingZ (h.instProperSpaceMat.eqv.evalEqU hw.valE2))
      ((clA _).1.box _ ((he.renamingZ (h.powBd57.eqv.evalEqU he.valE2)).mono Finset.subset_union_left) _
        ((clA _).1.smul θ _ (clBox he hw' hd')))
/-- 双向比较合并和与商的条件 -/
theorem SmNegDisjoint.grpOver (h:SmNegDisjoint θ M P) (he:GeneralPositionA I e) {J:ℕ → Finset MAI} {w:ℕ → MSS → Γ}
    (hw: ∀ i, GeneralPositionA (J i) (w i)) (hd: ∀ i, Disjoint I (J i)) (hJA: ∀ i i', i ≠ i' → Disjoint (J i) (J i'))
    {ξ:W.M.F} (hξ:StabFix e ξ) (hip:θ*cPair ξ (entF W e) ≤ cPair ξ (M e)) (n:ℕ) :
    radius (grpOver (fun i => (APF.RMA.box (APF.RMA.box ξ (M e)) (θ • generalPosition2 W (I ∪ J i) e (w i)))) n)^2 ≤ radius ξ^2+radius (P e)^2/(n+1) ∧
      dist (grpOver (fun i => (APF.RMA.box (APF.RMA.box ξ (M e)) (θ • generalPosition2 W (I ∪ J i) e (w i)))) n) ξ^2 ≤ radius (P e)^2/(n+1) := by
  have par: ∀ i {y:W.M.F}, StabFix e y → RMA.BindD (generalPosition2 W (I ∪ J i) e (w i)) (entF W e) y ∧
      (APF.RMA.box (generalPosition2 W (I ∪ J i) e (w i)) (entF W e)) = 0 := fun i y hy => by
    obtain ⟨B, hB, n⟩ := (union3 (W := W) he (hw i) (hd i)).1
    rw [← n, ← hB.top]
    exact ⟨(top4 (sr29 hB hy)).symm, topEqZero B⟩
  have topA: ∀ i, (APF.RMA.box (APF.RMA.box (M e) (θ • generalPosition2 W (I ∪ J i) e (w i))) (P (w i))) = 0 := fun i => by
    obtain ⟨B, hB, n⟩ := (union3 (W := W) he (hw i) (hd i)).2
    rw [h.swap he (hw i) (hd i), ← n]
    exact (h.topA (hw i).valE2 hB).1
  have assoc: ∀ i, (APF.RMA.box (APF.RMA.box ξ (M e)) (θ • generalPosition2 W (I ∪ J i) e (w i))) = (APF.RMA.box ξ (APF.RMA.box (M e) (θ • generalPosition2 W (I ∪ J i) e (w i)))) :=
    fun i => RMA.BindD.elimA (valEqZero12 (par i hξ).2 θ) ((par i hξ).1.stepH θ)
      ((par i (h.powBd57.eqv.evalEqU he.valE2)).1.stepH θ)
  simp only [assoc]
  refine grpLeDist topA (fun i => ?_) (fun i i' hi => h.suppE he (hw i) (hw i') (hd i) (hd i') (hJA i i' hi.symm))
    (fun i => ?_) n
  · have h₁:cPair ξ (P (w i)) = 0 := by
      rw [matE]
      exact matEqZero3 ((hw i).pEqZero he (hd i).symm) (h.instProperSpaceMat.isCentered _ (hw i).valE2) (h.instProperSpaceMat.eqv.evalEqU (hw i).valE2) hξ
    have h₂ := matNonpos2 (topA i) ξ
    have h₃ := matBd ξ (M e) (θ • generalPosition2 W (I ∪ J i) e (w i))
    have h₄:_+_ = _ := (par i hξ).1
    rw [matE2] at h₃
    exact ⟨le_antisymm (by linarith) (by nlinarith), h₁⟩
  · obtain ⟨g, hg⟩ := conj' he.valE2.1 (hw i).valE2.1 fun c => (he.valE2.2 c).trans ((hw i).valE2.2 c).symm
    rw [← (mat21 (topA i)).1, ← hg, ← h.instProperSpaceMat.eqv g e he.valE2, ← matEqPow, mat11, matEqPow]
end APF.ResGeo.LevelLift
end
end

/- P.M44795 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo.InjNat
open RMA
variable {Γ Δ:Type}
/-- 化简证使moveVar g E与E'相等 -/
theorem locE18 [Fintype Γ] {E E':MSS → Γ} {Z:MSS → Δ} (h:LocU E) (h':LocU E') (i:Indep E Z)
    (i':Indep E' Z): ∃ g:MixRen, moveVar g E = E' ∧ moveVar g Z = Z := by
  have law:SameLaw (pairV E Z) (pairV E' Z) := fun c => by
    simp only [Prod.ext_iff]
    rw [i.2.2, i'.2.2, h.2, h'.2]
  obtain ⟨g, hg⟩ := conj' (h.1.evalEqZero i.2.1) (h'.1.evalEqZero i.2.1) law
  exact ⟨g, congrArg (Prod.fst ∘ ·) hg, congrArg (Prod.snd ∘ ·) hg⟩
/-- 逐点验证DependsOn -/
theorem dependsSz (I:Finset MAI):DependsOn (smSz I) (I:Set MAI) :=
  fun _ _ h => funext fun n => h n n.2
/-- 选取函数E满足Disjoint -/
theorem exSmDisjoint (Γ:Type) [Fintype Γ] [Nonempty Γ] (I:Finset MAI) :
    ∃ (E:MSS → Γ) (J:Finset MAI), Disjoint I J ∧ LocU E ∧ DependsOn E (J:Set MAI) := by
  obtain ⟨E, J, hd, hE, hB⟩ := finsuppE Γ I
  refine ⟨E, J, hd, hE, fun ω ω' h => ?_⟩
  have ker:Setoid.ker E = Setoid.ker (smSz J) := hB.trans (setoidEqInr 1 (smSz J)).symm
  have:Setoid.ker E ω ω' := ker ▸ dependsSz J h
  exact this
/-- 选取函数arRoth满足SmRight -/
theorem addGt11 [Fintype Γ] {E:MSS → Γ} {Z:MSS → Δ} (hE:LocU E) (hi:Indep E Z) :
    ∃ (arRoth:ℕ → MSS → Γ) (g:ℕ → MixRen), arRoth 0 = E ∧ SmRight Z arRoth g := by
  classical
  have:Nonempty Γ := ⟨E default⟩
  obtain ⟨I, hI⟩ := hE.1.evalEqZero hi.2.1
  obtain ⟨f, hf, disjointSpan⟩ := exists_seq_of_forall_finset_exists
    (fun x:(MSS → Γ) × Finset MAI => LocU x.1 ∧ DependsOn x.1 (x.2:Set MAI) ∧ Disjoint I x.2)
    (fun x y => Disjoint x.2 y.2) fun s _ => by
      obtain ⟨E', J, hd, hEImpl, dep⟩ := exSmDisjoint Γ (I ∪ s.biUnion Prod.snd)
      rw [Finset.disjoint_union_left, Finset.disjoint_biUnion_left] at hd
      exact ⟨(E', J), ⟨hEImpl, dep, hd.1⟩, hd.2⟩
  let arRoth:ℕ → MSS → Γ := fun l => Nat.casesOn l E fun l => (f l).1
  have valE2: ∀ l, LocU (arRoth l) := fun l => by cases l; exacts [hE, (hf _).1]
  have ind: ∀ i, Indep (arRoth i) (pairV Z fun ω (l:Fin i) => arRoth l ω) := by
    rintro (_ | i)
    · exact hi.mono (fun _ _ h => h) fun _ _ h => Prod.ext h (funext fun l => l.elim0)
    · refine indepA (I' := I ∪ (Finset.range i).biUnion fun l => (f l).2) (hf i).2.1 ?_ ?_
      · intro ω ω' h
        have e := hI fun n hn => h n (by simp [Finset.mem_coe.1 hn])
        refine Prod.ext (congrArg Prod.snd e) (funext fun ⟨l, hl⟩ => ?_)
        cases l with
        | zero => exact congrArg Prod.fst e
        | succ l =>
          refine (hf l).2.1 fun n hn => h n ?_
          simp only [Finset.coe_union, Finset.coe_biUnion, Set.mem_union, Set.mem_iUnion]
          exact .inr ⟨l, by simpa using hl, hn⟩
      · rw [Finset.disjoint_union_right, Finset.disjoint_biUnion_right]
        exact ⟨(hf i).2.2.symm, fun l hl => (disjointSpan l i (Finset.mem_range.1 hl)).symm⟩
  choose g move keep using fun l => locE18 hE (valE2 l) hi
    ((ind l).mono (fun _ _ h => h) fun _ _ h => congrArg Prod.fst h)
  exact ⟨arRoth, g, rfl, keep, move, ind⟩
variable {K:Type} [Field K] {W:GsGeo K} [Fintype Γ] [AddCommGroup Γ] {δ:ℝ}
/-- 素幂滤过中有stabProj Z v=v -/
theorem vId5 {Z:MSS → Δ} {v:W.M.F} (h:StabFix Z v):stabProj Z v = v :=
  CAT0.projEqX ((smMatCl Z).1.projSmul (smMatCl Z).2) h
/-- 推出StabFix Z (APF.RMA.box x y) -/
theorem smMatGt {Z:MSS → Δ} {x y:W.M.F} (hx:StabFix Z x) (hy:StabFix Z y):StabFix Z (APF.RMA.box x y) :=
  (smMatCl Z).1.box x hx y hy
end APF.ResGeo.InjNat
end
end

/- P.M14974 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA CAT0 ENNIsDns
variable {Γ Δ Θ Λ:Type}
/-- 推出dist x (stabProj Z x)≤δ -/
theorem distBd30 {K:Type} [Field K] {W:GsGeo K} (Z:MSS → Γ) (x:W.M.F) {δ:ℝ}
    (h: ∀ g:MixRen, moveVar g Z = Z → dist (g • x) x ≤ δ) :
    dist x (stabProj Z x) ≤ δ := by
  have:IsIsometricSMul (adjLeSm (Setoid.ker Z)) W.M.F := ⟨fun g => isometry_smul W.M.F g.1⟩
  obtain ⟨y, hy, hd⟩ := distLeR (G := adjLeSm (Setoid.ker Z)) x δ fun g => h g.1 (setoidIff2.2 g.2)
  have fix:StabFix Z y := fun g hg => hy ⟨g, setoidIff2.1 hg⟩
  exact (distBd14 ((smMatCl Z).1.projSmul (smMatCl Z).2) x fix).trans (dist_comm x y ▸ hd)
namespace ShareSmul
/-- 逐点得moveVar g V=V -/
theorem vIdL {g:MixRen} {Z:MSS → Γ} {V:MSS → Δ} (h:moveVar g Z = Z) (hV:DetBy V Z):moveVar g V = V :=
  funext fun ω => hV _ _ (congrFun h ω)
/-- 推出moveVar g (moveVar g⁻¹ Z)=Z -/
theorem zId7 (g:MixRen) (Z:MSS → Γ):moveVar g (moveVar g⁻¹ Z) = Z :=
  funext fun ω => congrArg Z (g.1.apply_symm_apply ω)
/-- 推出moveVar g⁻¹ (moveVar g Z)=Z -/
theorem zId8 (g:MixRen) (Z:MSS → Γ):moveVar g⁻¹ (moveVar g Z) = Z := zId7 g⁻¹ Z
/-- 使moveVar g E与E ω+f ω相等 -/
theorem add34 [Fintype Γ] [AddCommGroup Γ] {E f:MSS → Γ} {Z:MSS → Δ} (hE:LocU E) (h:Indep E Z)
    (hf:DetBy f Z): ∃ g:MixRen, moveVar g E = (fun ω => E ω+f ω) ∧ moveVar g Z = Z := by
  obtain ⟨κ, hκ⟩ := detLeSr hf
  simpa only [Equiv.coe_addRight, ← hκ] using locE5 hE h fun z => Equiv.addRight (κ z)
/-- 选取g满足moveVar -/
theorem add70 [Fintype Γ] [AddCommGroup Γ] {E₁ E₂ f₁ f₂:MSS → Γ} {Z:MSS → Δ} (hE:LocU (pairV E₁ E₂))
    (h:Indep (pairV E₁ E₂) Z) (h₁:DetBy f₁ Z) (h₂:DetBy f₂ Z): ∃ g:MixRen,
      moveVar g E₁ = (fun ω => E₁ ω+f₁ ω) ∧ moveVar g E₂ = (fun ω => E₂ ω+f₂ ω) ∧ moveVar g Z = Z := by
  obtain ⟨g, hg, hZImpl⟩ := add34 hE h (zAux h₁ h₂)
  exact ⟨g, funext fun ω => congrArg Prod.fst (congrFun hg ω), funext fun ω => congrArg Prod.snd (congrFun hg ω), hZImpl⟩
/-- 选取g使moveVar g E=E' -/
theorem algNumsEqConj [Fintype Γ] {E E':MSS → Γ} (h:LocU E) (h':LocU E'): ∃ g:MixRen, moveVar g E = E' :=
  conj' h.1 h'.1 (bothA h h')
/-- 素幂滤过中传递LocU条件 -/
theorem addGt2 [Fintype Γ] [AddCommGroup Γ] {E E':MSS → Γ} (h:LocU (pairV E E')) :
    LocU fun ω => E ω+E' ω :=
  (shift (indepIff.1 h).1 (indepIff.1 h).2.2 (smInjSm _)).1
/-- 推出Indep A (pairV B Z) -/
theorem indepGt2 {A:MSS → Γ} {B:MSS → Δ} {Z:MSS → Θ} (hAB:Indep A B) (h:Indep (pairV A B) Z) :
    Indep A (pairV B Z) :=
  indep2 (h.symm.elimA hAB).2 (zAux (smInj2 _ _) (smInj _ _))
variable {K:Type} [Field K] {W:GsGeo K}
/-- 改写传递Eqv条件 -/
theorem eqvSmul [Fintype Γ] {x:(MSS → Γ) → W.M.F} (h:Eqv x) (c:ℝ≥0):Eqv fun E => c • x E :=
  fun g E hE => by rw [smul_comm, h g E hE]
/-- 推出StabFix Z (APF.RMA.box x y) -/
theorem smMatGt {Z:MSS → Γ} {x y:W.M.F} (hx:StabFix Z x) (hy:StabFix Z y):StabFix Z (APF.RMA.box x y) :=
  (smMatCl Z).1.box _ hx _ hy
/-- 推出StabFix Z (c•x) -/
theorem smMat7 {Z:MSS → Γ} {x:W.M.F} (hx:StabFix Z x) (c:ℝ≥0):StabFix Z (c • x) := (smMatCl Z).1.smul c _ hx
/-- 推出StabFix Z (stabProj Z u) -/
theorem smMat11 (Z:MSS → Γ) (u:W.M.F):StabFix Z (stabProj Z u) := projMem ((smMatCl Z).1.projSmul (smMatCl Z).2) u
/-- 用dist u u'控制距离 -/
theorem distBd12 (Z:MSS → Γ) (u u':W.M.F):dist (stabProj Z u) (stabProj Z u') ≤ dist u u' := by
  simpa [stabProj] using (lipschitzProj ((smMatCl Z).1.projSmul (smMatCl Z).2)).dist_le_mul u u'
/-- 用和控制半径 -/
theorem distBd16 (u u':W.M.F):radius (polyIff u) ≤ radius (polyIff u')+dist u u' := by
  have evalBd:dist (polyIff u) (polyIff u') ≤ dist u u' := by
    simpa [polyIff] using (lipschitzProj (clAux2.1.projSmul clAux2.2)).dist_le_mul u u'
  rw [radius, radius]
  linarith [dist_triangle (polyIff u) (polyIff u') 0]
/-- 用dist x x'控制距离 -/
theorem distBd17 (x x' y:W.M.F):dist (APF.RMA.box x y) (APF.RMA.box x' y) ≤ dist x x' := by simpa using distBd x y x' y
/-- 用dist y y'控制距离 -/
theorem distBd18 (x y y':W.M.F):dist (APF.RMA.box x y) (APF.RMA.box x y') ≤ dist y y' := by simpa using distBd x y x y'
/-- 用和控制半径 -/
theorem spanLeCard (x y:W.M.F):radius (APF.RMA.box x y) ≤ radius x+radius y := by simpa [radius] using distBd x y 0 0
/-- 用dist (g•u) u控制距离 -/
theorem distBd57 {g:MixRen} {Z:MSS → Γ} (h:DetBy (moveVar g Z) Z) (h':DetBy Z (moveVar g Z)) (u:W.M.F) :
    dist (g • stabProj Z u) (stabProj Z u) ≤ dist (g • u) u := by
  rw [loc3, projMonoEq h h']
  exact distBd12 Z _ _
/-- Z换成E不改变stabProj -/
theorem eqvEq {Z:MSS → Γ} {V:MSS → Δ} {E:MSS → Θ} (h:Indep V Z) (hE:DetBy E Z) {u:W.M.F}
    (hu:StabFix (pairV V E) u):stabProj Z u = stabProj E u := mvPNeEval (eqNeIndep h hE) hE hu
section Order
variable [Fintype Γ]
variable [AddCommGroup Γ]
/-- 逐点得DistSm δ x y -/
theorem sumA3 {δ:ℝ} {x y:(MSS → Γ) → W.M.F} (hx:Eqv x) (hy:Eqv y) {E E':MSS → Γ}
    (hE:LocU (pairV E E')) (h:dist (APF.RMA.box (x (fun ω => E ω+E' ω)) (y E')) (APF.RMA.box (x E) (y E')) ≤ δ):DistSm δ x y := by
  intro E₁ E₁' hCoeffMemBd
  obtain ⟨g, hg⟩ := algNumsEqConj hE hCoeffMemBd
  obtain rfl:moveVar g E = E₁ := funext fun ω => congrArg Prod.fst (congrFun hg ω)
  obtain rfl:moveVar g E' = E₁' := funext fun ω => congrArg Prod.snd (congrFun hg ω)
  obtain ⟨u, u', -⟩ := indepIff.1 hE
  have sum:g • x (fun ω => E ω+E' ω) = x fun ω => moveVar g E ω+moveVar g E' ω := hx g _ (addGt2 hE)
  rwa [← sum, ← hx g E u, ← hy g E' u', ← isoWithEq, ← isoWithEq, dist_smul]
variable [W.IsDense]
/-- 以平方根项估计距离 -/
theorem distLeBinEnt2 {δ τ:ℝ} {x:(MSS → Γ) → W.M.F} (hx:Eqv x) {ϱ:ℝ≥0}
    (h:DistSm δ x fun E => ϱ • entF W E) {E E':MSS → Γ} (hE:LocU E) (hEImpl:LocU E')
    (hτ:eventProb (fun ω => E ω ≠ E' ω) ≤ τ) (h2:τ ≤ 1/2) :
    dist (x E) (x E') ≤ 2*δ+4*ϱ * √(Real.binEntropy τ+τ*Real.log (Fintype.card Γ)) := by
  have loc:Loc fun ω => E ω-E' ω := (hE.1.evalEqZero hEImpl.1).rootConjecture (by (intro ω ω' heq; simp only [pairV, Prod.mk.injEq] at heq ⊢; simp [heq]))
  have binBd := binBd2 loc 0
  simp only [sub_ne_zero] at binBd
  have h0 := valNonneg6 fun ω => E ω ≠ E' ω
  have mono:Real.binEntropy (eventProb fun ω => E ω ≠ E' ω) ≤ Real.binEntropy τ :=
    Real.binEntropy_strictMonoOn.monotoneOn ⟨h0, by linarith⟩ ⟨h0.trans hτ, by linarith⟩ hτ
  refine (distLeAdd hx h hE hEImpl).trans ?_
  have := Real.log_natCast_nonneg (Fintype.card Γ)
  gcongr
  refine binBd.trans ?_
  gcongr
/-- 用基数控制半径 -/
theorem logBd37 {x:(MSS → Γ) → W.M.F} (hx:CtrEqv x) (h:Le x (entF W)) {E:MSS → Γ} (hE:LocU E) :
    radius (x E) ≤ √(Real.log (Fintype.card Γ)) := by
  have := polyIffBd hx.eqv sm64 (valIffComap.1 h) hE
  rw [(matIffPolyIff _).1 (hx.isCentered E hE), valEqZero8, add_zero, add_zero] at this
  rwa [← hE.H, ← radiusentropy (W := W) hE.1, Real.sqrt_sq (valNN _)]
end Order
/-- 素幂滤过中τ对积的封闭性 -/
def BinLog (Γ:Type) [Fintype Γ] (τ κ:ℝ):Prop :=
  τ ≤ 1/2 ∧ 4 * √(Real.binEntropy τ+τ*Real.log (Fintype.card Γ)) ≤ κ
variable [W.IsDense]
/-- 推出dist (x E) (x E')≤2*δ+ϱ*κ -/
theorem BinLog.opTgt [Fintype Γ] [AddCommGroup Γ] {τ κ δ:ℝ} (hF:BinLog Γ τ κ) {x:(MSS → Γ) → W.M.F} (hx:Eqv x)
    {ϱ:ℝ≥0} (h:DistSm δ x fun E => ϱ • entF W E) {E E':MSS → Γ} (hE:LocU E) (hEImpl:LocU E')
    (hτ:eventProb (fun ω => E ω ≠ E' ω) ≤ τ):dist (x E) (x E') ≤ 2*δ+ϱ*κ := by
  refine (distLeBinEnt2 hx h hE hEImpl hτ hF.1).trans ?_
  rw [mul_comm 4, mul_assoc]
  gcongr
  exact hF.2
/-- 化简得dist (x E) (x E')≤ϱ*κ -/
theorem BinLog.distLeMul2 [Fintype Γ] [AddCommGroup Γ] {τ κ:ℝ} (hF:BinLog Γ τ κ) {x:(MSS → Γ) → W.M.F} (hx:Eqv x)
    {ϱ:ℝ≥0} (h:Le x fun E => ϱ • entF W E) {E E':MSS → Γ} (hE:LocU E) (hEImpl:LocU E')
    (hτ:eventProb (fun ω => E ω ≠ E' ω) ≤ τ):dist (x E) (x E') ≤ ϱ*κ := by
  simpa using hF.opTgt hx (valIffComap.1 h) hE hEImpl hτ
/-- 把box嵌套改为右结合 -/
theorem indepGtEq {A:MSS → Γ} {B:MSS → Δ} {Z:MSS → Θ} (hAB:Indep A B) (h:Indep (pairV A B) Z)
    {a b c d:W.M.F} (sumLeMul:IsPolar a) (fa:StabFix A a) (nb:IsPolar b) (fb:StabFix B b) (traceEqZero:StabFix Z c) (fd:StabFix Z d) :
    (APF.RMA.box (APF.RMA.box a b) (APF.RMA.box c d)) = (APF.RMA.box (APF.RMA.box b d) (APF.RMA.box a c)) := by
  have iMemRules:Indep B (pairV A Z) := indepGt2 hAB.symm (indep3 h (zAux (smInj2 _ _) (smInj _ _)))
  have specA:StabFix (pairV A Z) a := fa.mono (smInj _ _)
  have up: ∀ {u:W.M.F}, StabFix Z u → StabFix (pairV A Z) u := fun hu => hu.mono (smInj2 _ _)
  calc (APF.RMA.box (APF.RMA.box a b) (APF.RMA.box c d)) = (APF.RMA.box b (APF.RMA.box a (APF.RMA.box c d))) := by
        rw [boxMidEqL a b, (dist3 iMemRules nb fb specA (up (smMatGt traceEqZero fd))).2]
    _ = (APF.RMA.box b (APF.RMA.box d (APF.RMA.box a c))) := by
        rw [(dist3 (indep3 h (smInj _ _)) sumLeMul fa traceEqZero fd).2, boxMidEqL _ d]
    _ = (APF.RMA.box (APF.RMA.box b d) (APF.RMA.box a c)) := (dist3 iMemRules nb fb (up fd) (smMatGt specA (up traceEqZero))).2
/-- 改写证stabProj与box换序 -/
theorem indepGtMonoEq {A:MSS → Γ} {B:MSS → Δ} {Z:MSS → Θ} {C:MSS → Λ} (hAB:Indep A B) (h:Indep (pairV A B) Z)
    (hC:DetBy C Z) {a b u:W.M.F} (sumLeMul:IsPolar a) (fa:StabFix A a) (nb:IsPolar b) (fb:StabFix B b) (hu:StabFix Z u) :
    stabProj (pairV A C) (APF.RMA.box (APF.RMA.box a b) u) = (APF.RMA.box a (stabProj C u)) := by
  have iA := indepGt2 hAB h
  rw [← (dist3 iA sumLeMul fa (fb.mono (smInj _ _)) (hu.mono (smInj2 _ _))).2]
  exact boxMonoEq iA (indep3 h (smInj2 _ _)) hC sumLeMul fa nb fb hu
end ShareSmul
end APF.ResGeo
end
end
