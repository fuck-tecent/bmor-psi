import Conjectures.Goldbach.AlreadRationalRadical.SaturatedFiltrationLimits
import Conjectures.Goldbach.AlreadRationalRadical.TensorValueExtensions
import Conjectures.Goldbach.AlreadRationalRadical.GeodesicRankLimits

/-! 研究坐标重排下的不动点投影，利用配对和闭性分析滤过的有限和。
Project 11, Apache 2.0. Adapted for 4.36. Alpöge, anonymous collaborator and Claude. Readable edition by Andrew V. Sutherland. -/

/- P.M35644 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
universe u
/-- GsGeo含M及质量 -/
structure GsGeo (K:Type) [Field K] where
  M:FMS.{0} K
  mass:M.mass = 1
  F:PathP MAI → M.F
  act:SMS.Action (renamingGroup MAI) M.toSMS
  rank_act: ∀ g ι [Fintype ι] (S:M.Sub ι),FMS.rank (M:= M) ((act.hom g).app ι S) = FMS.rank S
  act_step_eq_step_move: ∀ (g:renamingGroup MAI) (x:PathP MAI) a,x.FSF → (act.hom g).app Unit ((F x).step a) = (F (x.move g.1)).step a
  chain:HasGsLaw PathP.FSF F
  normal: ∀ x x':PathP MAI,x.FSF → x'.FSF → ∃ p q r, ∀ a b,
    FMS.rank (M:= M) ((F x).step a ⊓ (F x').step b) = bivariateTail p q r a b
  scale: ∀ (ξ:ℝ≥0) (x:PathP MAI),ξ ≠ 0 → x.FSF → F (x.dilate ξ) = ξ • F x
  add: ∀ I I' (x x':PathP MAI),x.IsFilOn I → x'.IsFilOn I' → Disjoint I I' → F (x.add x') = (APF.RMA.box (F x) (F x'))
  lift: ∀ (ϱ:ℝ≥0) I (x:PathP MAI),x.IsFilOn I → F (x.lift ϱ I) = (APF.RMA.box (ϱ • F (PathP.F (coordPart I))) (F x))
  dist_lift: ∀ (ϱ:ℝ≥0) I (x x':PathP MAI),x.IsFilOn I → x'.IsFilOn I →
    dist (F (x.lift ϱ I)) (F (x'.lift ϱ I)) = dist (F x) (F x')
  power: ∀ {m} (c:BlockCopies m) {ρ κ:Type} [Fintype ρ] [Fintype κ] (v:Matrix ρ κ K)
    (x:κ → Fin m → PathP MAI) (a:κ → ℝ),(∀ i j,(x i j).IsFilOn (c.I j)) →
    FMS.rank (M:= M) (⨆ i,SMS.Sub.colImage (fun r => v r i) ((F (c.pow (x i))).step (a i))) =
      FMS.rank (M:= M) (⨆ i,SMS.Sub.colImage (fun r => v r i)
        ((F (PathP.listSum (List.ofFn (x i)))).step (a i)))
namespace GsGeo
variable {K:Type} [Field K] (A:GsGeo K)
/-- 由FMS.mapF构造actFil -/
def actFil (g:renamingGroup MAI) (y:A.M.F):A.M.F:= FMS.mapF (A.act.hom g) (A.rank_act g Unit) y
/-- 按定义，把阶梯值化为app -/
theorem stepEqAct (g:renamingGroup MAI) (y:A.M.F) (a:ℝ):(A.actFil g y).step a = (A.act.hom g).app Unit (y.step a):= rfl
/-- 逐点得A.actFil 1 y=y -/
theorem nId2 (y:A.M.F):A.actFil 1 y = y:= L2F.ext (funext fun _ => A.act.one Unit _)
/-- 逐点核对A.actFil的等式 -/
theorem mul18 (g h:renamingGroup MAI) (y:A.M.F):A.actFil (g*h) y = A.actFil g (A.actFil h y) :=
  L2F.ext (funext fun _ => A.act.mul g h Unit _)
/-- 实现MulAction实例 -/
instance:MulAction (renamingGroup MAI) A.M.F where
  smul:= A.actFil
  one_smul:= A.nId2
  mul_smul:= A.mul18
/-- 按定义得g•y=A.actFil g y -/
theorem arLeftMat (g:renamingGroup MAI) (y:A.M.F):g • y = A.actFil g y:= rfl
/-- 推出Isometry (A.actFil g) -/
theorem isoAux2 (g:renamingGroup MAI):Isometry (A.actFil g):= FMS.isoCone _ _
/-- 实现IsIsometricSMul实例 -/
instance:IsIsometricSMul (renamingGroup MAI) A.M.F:= ⟨A.isoAux2⟩
/-- 逐点，把A.actFil化为A.F -/
theorem moveE (g:renamingGroup MAI) {x:PathP MAI} (h:x.FSF):A.actFil g (A.F x) = A.F (x.move g.1) :=
  L2F.ext (funext fun a => A.act_step_eq_step_move g x a h)
/-- 高斯模型中有A.actFil g 0=0 -/
theorem exFilter (g:renamingGroup MAI):A.actFil g 0 = 0:= FMS.coneEqZero _ _
/-- actFil与box换序 -/
theorem sgAbsEq2 (g:renamingGroup MAI) (y z:A.M.F):A.actFil g (APF.RMA.box y z) = (APF.RMA.box (A.actFil g y) (A.actFil g z)) :=
  FMS.coneE _ _ y z
/-- 证明actFil与数乘相容 -/
theorem sgAbsEq (g:renamingGroup MAI) (ξ:ℝ≥0) (y:A.M.F):A.actFil g (ξ • y) = ξ • A.actFil g y :=
  FMS.cone2 _ _ ξ y
/-- 按定义，把A.actFil化为平移 -/
theorem natAbs3 (g:renamingGroup MAI) (y:A.M.F) (c:ℝ):A.actFil g (y.shift c) = (A.actFil g y).shift c:= rfl
/-- 改写得(A.actFil g y).mom1=y.mom1 -/
theorem sgMatEq (g:renamingGroup MAI) (y:A.M.F):(A.actFil g y).mom1 = y.mom1:= by
  rw [L2F.mom1,actFil,FMS.cone3,L2F.mom1]
/-- 将cPair值化为cPair y z -/
theorem mat34 (g:renamingGroup MAI) (y z:A.M.F):cPair (A.actFil g y) (A.actFil g z) = cPair y z:= FMS.mat43 _ _ y z
/-- 用条件集定义stepSubsps -/
def stepSubsps:Set (A.M.Sub Unit):= {U | ∃ x a,PathP.FSF x ∧ U = (A.F x).step a}
/-- 验证高斯模型的SMS.GeneratedBy -/
def StepGen {ι:Type} [Fintype ι] (S:A.M.Sub ι):Prop:= SMS.GeneratedBy A.stepSubsps ι S
/-- 推出A.F PathP.zero=0 -/
theorem valEqZero25:A.F PathP.zero = 0:= (HasGsLaw.algMapHom A.mass evalIffMap A.chain).1
/-- 改写得⊤∈A.stepSubsps -/
theorem subMem2: ⊤ ∈ A.stepSubsps :=
  ⟨.zero,0,evalIffMap.zero,by rw [A.valEqZero25,L2F.stepEqBot,ite_eq_left le_rfl]⟩
/-- 改写得⊥∈A.stepSubsps -/
theorem subMem3: ⊥ ∈ A.stepSubsps :=
  ⟨.zero,1,evalIffMap.zero,by rw [A.valEqZero25,L2F.stepEqBot,ite_eq_right one_pos.not_ge]⟩
/-- A.StepGen对app的封闭性 -/
theorem StepGen.arActA {A:GsGeo K} {ι:Type} [Fintype ι] {S:A.M.Sub ι} (h:A.StepGen S) (g:renamingGroup MAI) :
    A.StepGen ((A.act.hom g).app ι S) :=
  (A.act.hom g).matNeAbs (𝒰:= A.stepSubsps) (𝒱:= A.stepSubsps)
    (fun _ ⟨x,a,hx,e⟩ => .gen ⟨_,a,hx.move g.2,e ▸ A.act_step_eq_step_move g x a hx⟩) h
/-- 合并mom1与半径的条件 -/
theorem normE {x:PathP MAI} (h:x.FSF):(A.F x).mom1 = 0 ∧ radius (A.F x) = x.norm :=
  have facts:= (HasGsLaw.algMapHom A.mass evalIffMap A.chain).2.1 x h
  ⟨facts.1,facts.2.1⟩
/-- 把秩化为gsReal -/
theorem stepEqNorm {x:PathP MAI} (h:x.FSF) (b:ℝ):FMS.rank ((A.F x).step b) = gsReal x.norm b :=
  ((HasGsLaw.algMapHom A.mass evalIffMap A.chain).2.1 x h).2.2.1 b
/-- 核对cPair与entProfilePair相等 -/
theorem mat249 {I:Finset MAI} {x x':PathP MAI} (h:PathP.OnChain I x x') :
    cPair (A.F x) (A.F x') = PathP.entProfilePair I x x' :=
  ((HasGsLaw.algMapHom A.mass evalIffMap A.chain).2.2 I x x' ⟨I,h.1⟩ ⟨I,h.2.1⟩ h).1
/-- 改写得cPair (A.F x) (A.F x')=0 -/
theorem matEqZero14 {I I':Finset MAI} {x x':PathP MAI} (h:x.IsFilOn I) (h':x'.IsFilOn I')
    (hd:Disjoint I I'):cPair (A.F x) (A.F x') = 0:= by
  have sum:= powEqMat (A.F x) (A.F x')
  rw [← A.add I I' x x' h h' hd,(A.normE ⟨_,h.add h' hd⟩).2,(A.normE ⟨I,h⟩).2,(A.normE ⟨I',h'⟩).2,
    PathP.norm10 h h' hd] at sum
  linarith
/-- 改写验证L2F.IsOpp -/
theorem valBd30 (I:Finset MAI):L2F.IsOpp (A.F (PathP.F (coordPart I))) (A.F (PathP.negStep ⊤ I)):= by
  have lift:= A.lift 1 I _ (PathP.smCond2 le_top)
  rw [NNReal.coe_one,PathP.smEqEvalIff,A.valEqZero25,one_smul] at lift
  exact lift.symm
/-- 用box推出L2F.stepCan -/
theorem valBd40 {I I':Finset MAI} {x x':PathP MAI} (h:x.IsFilOn I) (h':x'.IsFilOn I')
    (hd:Disjoint I I'):L2F.stepCan (A.F (PathP.F (coordPart I))) (A.F (PathP.negStep ⊤ I)) (A.F (x.add x')):= by
  have top:(PathP.F (coordPart I)).IsFilOn I:= PathP.zeroLeOneMove le_rfl
  have top':(PathP.negStep ⊤ I).IsFilOn I:= PathP.smCond2 le_top
  have chain:= (h.liftValBd le_rfl le_rfl).2
  rw [h.valEqZero] at chain
  have par:BindD (A.F (PathP.F (coordPart I))) (A.F (PathP.negStep ⊤ I)) (A.F x):= by
    rw [BindD,A.mat249 chain.1,A.mat249 chain.2,PathP.valBdE4 I x (.negStep ⊤ I),PathP.valBdE18 h,
      PathP.valBdE4 I x,add_neg_cancel]
  have par':BindD (A.F (PathP.F (coordPart I))) (A.F (PathP.negStep ⊤ I)) (A.F x'):= by
    rw [BindD,A.matEqZero14 h' top hd.symm,A.matEqZero14 h' top' hd.symm,add_zero]
  rw [(A.valBd30 I).iffStepComm,A.add I I' x x' h h' hd]
  exact par.box (A.valBd30 I) par'
/-- 将幂写作partEnt值 -/
private theorem pow1187 {I:Finset MAI} {Y:SampPart MAI} (h:Y.IsSuppOn I):radius (A.F (PathP.F Y))^2 = partEnt I Y:= by
  rw [(A.normE ⟨I,PathP.zeroLeOneMove h⟩).2,(PathP.zeroLeOneMove h).normEqBd,(PathP.valBdE5 h le_rfl).2]
/-- 环化简，把幂化为差 -/
private theorem distEqSub5 {I:Finset MAI} {Y Y':SampPart MAI} (h:Y.IsSuppOn I) (le:Y ≤ Y') :
    dist (A.F (PathP.F Y)) (A.F (PathP.F Y'))^2 = partEnt I Y-partEnt I Y':= by
  rw [intIoi,A.pow1187 h,A.pow1187 (h.trans le),A.mat249 (PathP.valBdE5 h le).1,
    (PathP.valBdE5 h le).2]
  ring
/-- 改写证cPair为零 -/
private theorem matEqZero84 {I:Finset MAI} {Y Y':SampPart MAI} (h:Y.IsSuppOn I) (h':Y'.IsSuppOn I)
    (e:partEnt I (Y ⊓ Y') = partEnt I Y+partEnt I Y'):cPair (A.F (PathP.F Y)) (A.F (PathP.F Y')) = 0:= by
  obtain ⟨g,I',hd,keep,on⟩:= KerEqFin.disjointEqMove2 h h' e
  rw [← A.mat34 g,A.moveE g ⟨I,PathP.zeroLeOneMove h⟩,A.moveE g ⟨I,PathP.zeroLeOneMove h'⟩,PathP.move6,PathP.move6,keep,
    A.matEqZero14 (PathP.zeroLeOneMove h) (PathP.zeroLeOneMove on) hd]
/-- 以平方根项估计距离 -/
theorem distLeReal {I:Finset MAI} {Y Y':SampPart MAI} (h:Y.IsSuppOn I) (h':Y'.IsSuppOn I) :
    dist (A.F (PathP.F Y)) (A.F (PathP.F Y')) ≤
      √(partEnt I (Y ⊓ Y')-partEnt I Y') + √(partEnt I (Y ⊓ Y')-partEnt I Y):= by
  rw [← A.distEqSub5 (le_inf h h') inf_le_left, ← A.distEqSub5 (le_inf h h') inf_le_right,
    Real.sqrt_sq dist_nonneg,Real.sqrt_sq dist_nonneg,add_comm]
  exact dist_triangle_left _ _ _
/-- 环化简，把幂化为差 -/
theorem distEqMul5 {I:Finset MAI} {Y Y':SampPart MAI} (h:Y.IsSuppOn I) (h':Y'.IsSuppOn I)
    (hc:Y ≤ Y' ∨ Y' ≤ Y ∨ partEnt I (Y ⊓ Y') = partEnt I Y+partEnt I Y') :
    dist (A.F (PathP.F Y)) (A.F (PathP.F Y'))^2 = 2*partEnt I (Y ⊓ Y')-partEnt I Y-partEnt I Y':= by
  rcases hc with le | ge | e
  · rw [A.distEqSub5 h le,inf_eq_left.2 le]
    ring
  · rw [dist_comm,A.distEqSub5 h' ge,inf_eq_right.2 ge]
    ring
  · rw [intIoi,A.pow1187 h,A.pow1187 h',A.matEqZero84 h h' e,e]
    ring
/-- 验证高斯模型的SMS.GeneratedBy -/
private def SMSH (I:Finset MAI) {ι:Type} [Fintype ι] (S:A.M.Sub ι):Prop :=
  SMS.GeneratedBy (stepSubspsOn PathP.FSF A.F I) ι S
/-- 由单调性得A.SMSH J S -/
private theorem SMSH.mono {A:GsGeo K} {I J:Finset MAI} {ι:Type} [Fintype ι] {S:A.M.Sub ι}
    (h:A.SMSH I S) (le:I ⊆ J):A.SMSH J S :=
  SMS.GeneratedBy.mono (𝒰:= stepSubspsOn PathP.FSF A.F I) (𝒱:= stepSubspsOn PathP.FSF A.F J)
    (fun _ ⟨x,a,hx,on,e⟩ => .gen ⟨x,a,hx,on.elimFin le,e⟩) h
/-- 对h归纳得∃I,A.SMSH I S -/
private theorem StepGen.exElimInrSr {A:GsGeo K} {ι:Type} [Fintype ι] {S:A.M.Sub ι} (h:A.StepGen S) :
    ∃ I,A.SMSH I S:= by
  have both: ∀ {ι:Type} [Fintype ι] {S T:A.M.Sub ι},(∃ I,A.SMSH I S) → (∃ I,A.SMSH I T) →
      ∃ I,A.SMSH I S ∧ A.SMSH I T:= fun ⟨I,a⟩ ⟨J,b⟩ =>
    ⟨I ∪ J,a.mono Finset.subset_union_left,b.mono Finset.subset_union_right⟩
  induction h with
  | gen hU =>
    obtain ⟨x,a,⟨I,on⟩,e⟩:= hU
    exact ⟨I, .gen ⟨x,a,⟨I,on⟩,on,e⟩⟩
  | bot => exact ⟨∅, .bot _⟩
  | inf _ _ a b => exact (both a b).imp fun _ c => .inf c.1 c.2
  | sup _ _ a b => exact (both a b).imp fun _ c => .sup c.1 c.2
  | map t _ a => exact a.imp fun _ a => .map t a
  | comap t _ a => exact a.imp fun _ a => .comap t a
/-- 选取g实现幂等式 -/
private theorem atTopE (prod:IndepMultiply PathP.FSF A.F) {y:A.M.F} (fin:(Set.range y.step).Finite)
    (unifEqRoot: ∀ a,A.StepGen (y.step a)) (mean:y.mom1 = 0): ∃ g,dist y (A.actFil g y)^2 = 2*radius y^2:= by
  choose! J hJA using fun (S:A.M.Sub Unit) (hS:A.StepGen S) => hS.exElimInrSr
  obtain ⟨I',g,hd, -, hSetoid_3,hSdiffSubset⟩:= KerEqFin.disjointEqMove (fin.toFinset.biUnion J)
  have on: ∀ a,A.SMSH (fin.toFinset.biUnion J) (y.step a):= fun a =>
    (hJA _ (unifEqRoot a)).mono (Finset.subset_biUnion_of_mem J (fin.mem_toFinset.2 ⟨a,rfl⟩))
  have hcovA: ∀ a,A.SMSH I' ((A.actFil g y).step a):= fun a =>
    (A.act.hom g).matNeAbs (𝒰:= stepSubspsOn PathP.FSF A.F _) (fun _ ⟨x,b,hx,hI,e⟩ =>
      .gen ⟨_,b,hx.move g.2,hI.move hSetoid_3 hSdiffSubset,e ▸ A.act_step_eq_step_move g x b hx⟩) (on a)
  have zero: ∀ I a,A.SMSH I ((0:A.M.F).step a):= fun I a => by
    rw [L2F.stepEqBot]
    split_ifs
    exacts [SMS.GeneratedBy.top _,SMS.GeneratedBy.bot _]
  have signE:= FMS.Indep.dist29 (prod.pEqZero hd) (SMS.smsGt _) (SMS.smsGt _) A.mass on (zero _)
    (zero _) hcovA (mean.trans L2F.valEqZero6.symm)
  rw [boxEqTop,xIdL,dist_comm 0, ← radius, ← radius, ← matEqPow (A.actFil g y),A.mat34,matEqPow] at signE
  exact ⟨g,signE.trans (two_mul _).symm⟩
/-- 双向比较得y.negShift=0 -/
theorem valEqZero97 (prod:IndepMultiply PathP.FSF A.F)
    (dense: ∀ S:A.M.Sub Unit, ∀ ε > 0, ∃ S',A.StepGen S' ∧ RLat.rkDist S S' < ε)
    (y:A.M.F) (h: ∀ g:renamingGroup MAI,A.actFil g y = y):y.negShift = 0:= by
  have mass:APF.totalRank (A.M.Sub Unit) = 1:= A.mass
  have fix: ∀ g,A.actFil g y.negShift = y.negShift:= fun g => by rw [L2F.negShift,A.natAbs3,h]
  refine iffEqZeroDist.1 (le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (valNN _))
  obtain ⟨z,opTgt,fin,unifEqRoot⟩:= Metric.dense_iff.1 (L2F.dnsMem (𝒟:= {S | SMS.GeneratedBy A.stepSubsps Unit S})
    (.top _) (.bot _) (fun _ a _ b => a.sup b) dense) y (ε/3) (by positivity)
  have valuationIff_2:dist z.negShift y.negShift ≤ ε/3:= (L2F.distBd2 mass z y).trans (Metric.mem_ball.1 opTgt).le
  obtain ⟨g,signE⟩:= A.atTopE prod (y:= z.negShift) (fin.subset fun _ ⟨_,e⟩ => ⟨_,e⟩)
    (fun _ => unifEqRoot _) (L2F.valEqZero13 mass z)
  have close:dist z.negShift (A.actFil g z.negShift) ≤ 2*(ε/3):= by
    have exMatFull:dist (A.actFil g z.negShift) y.negShift = dist z.negShift y.negShift:= by rw [← (A.isoAux2 g).dist_eq z.negShift,fix]
    linarith [dist_triangle_right z.negShift (A.actFil g z.negShift) y.negShift]
  have small:radius z.negShift ≤ dist z.negShift (A.actFil g z.negShift) :=
    (abs_le_of_sq_le_sq' (by linarith [sq_nonneg (radius z.negShift)]) dist_nonneg).2
  have sm307:= dist_triangle_left y.negShift 0 z.negShift
  simp only [radius] at small ⊢
  linarith
end GsGeo
end APF
end
end

/- P.M26108 -/
section
noncomputable section
namespace APF.ResGeo.ILeSqLe
variable {Γ Δ:Type}
/-- 用ω'刻画coordPart I ω ω' -/
theorem valBdIff {I:Finset MAI} {ω ω':MSS}:coordPart I ω ω' ↔ ∀ n ∈ I,ω n = ω' n :=
  ⟨fun h n hn => congrFun h ⟨n,hn⟩,fun h => funext fun n => h n.1 n.2⟩
/-- 用量化式刻画outsidePartL -/
theorem iffElim {I:Finset MAI} {ω ω':MSS}:outsidePartL I ω ω' ↔ ∀ n ∉ I,ω n = ω' n :=
  ⟨fun h n hn => congrFun h ⟨n,hn⟩,fun h => funext fun n => h n.1 n.2⟩
/-- 用ω'刻画Renaming g I -/
theorem iffRenaming {g:Equiv.Perm MSS} {I:Finset MAI}:Renaming g I ↔
    (∀ ω, ∀ n ∉ I,g ω n = ω n) ∧ ∀ ω ω',(∀ n ∈ I,ω n = ω' n) → ∀ n ∈ I,g ω n = g ω' n:= by
  simp only [Renaming,valBdIff,iffElim]
/-- 按定义核对moveVar的等式 -/
theorem loc4 (g h:MixRen) (Z:MSS → Γ):moveVar (g*h) Z = moveVar g (moveVar h Z):= rfl
/-- 按定义得moveVar 1 Z=Z -/
theorem locEqZ2 (Z:MSS → Γ):moveVar 1 Z = Z:= rfl
/-- 推出moveVar g⁻¹ (moveVar g Z)=Z -/
theorem eIdL (g:MixRen) (Z:MSS → Γ):moveVar g⁻¹ (moveVar g Z) = Z:= by
  rw [← loc4,inv_mul_cancel,locEqZ2]
/-- 按定义证moveVar与pairV换序 -/
theorem loc12 (g:MixRen) (Z:MSS → Γ) (Z':MSS → Δ):moveVar g (pairV Z Z') = pairV (moveVar g Z) (moveVar g Z'):= rfl
/-- 逐点得moveVar g Z=Z -/
theorem locEqZ {Z:MSS → Γ} {Z':MSS → Δ} (hZImpl:DetBy Z Z') {g:MixRen} (hg:moveVar g Z' = Z') :
    moveVar g Z = Z:= funext fun ω => hZImpl _ _ (congrFun hg ω)
/-- 推出DetBy Z (smSz I) -/
theorem smSz2 {Z:MSS → Γ} {I:Finset MAI} (hZImpl:DependsOn Z (I:Set MAI)):DetBy Z (smSz I) :=
  fun _ _ h => hZImpl fun n hn => congrFun h ⟨n,hn⟩
/-- 逐点验证DependsOn -/
theorem dependsSz (I:Finset MAI):DependsOn (smSz I) (I:Set MAI) :=
  fun _ _ h => funext fun n => h n.1 n.2
/-- 渐近几何中有DependsOn Z I -/
theorem dependsOn6 {Z:MSS → Γ} {Z':MSS → Δ} (hZImpl:DetBy Z Z') {I:Set MAI} (h:DependsOn Z' I) :
    DependsOn Z I:= fun _ _ e => hZImpl _ _ (h e)
/-- 用外延性传递DependsOn条件 -/
theorem dependsOnA {Z:MSS → Γ} {Z':MSS → Δ} {I I':Finset MAI} (h:DependsOn Z (I:Set MAI))
    (h':DependsOn Z' (I':Set MAI)):DependsOn (pairV Z Z') ((I ∪ I':Finset MAI):Set MAI) :=
  fun _ _ e => Prod.ext (h fun n hn => e n (by simp [Finset.mem_coe.1 hn]))
    (h' fun n hn => e n (by simp [Finset.mem_coe.1 hn]))
/-- 逐点得g*h=h*g -/
theorem mul242 {g h:MixRen} {I I':Finset MAI} (hg:Renaming g.1 I) (hh:Renaming h.1 I')
    (hd:Disjoint I I'):g*h = h*g:= by
  obtain ⟨g₁,g₂⟩:= iffRenaming.1 hg
  obtain ⟨h₁,h₂⟩:= iffRenaming.1 hh
  refine Subtype.ext (Equiv.ext fun ω => funext fun n => ?_)
  change g.1 (h.1 ω) n = h.1 (g.1 ω) n
  by_cases hn:n ∈ I
  · rw [h₁ _ n (Finset.disjoint_left.1 hd hn)]
    exact g₂ _ _ (fun m hm => h₁ _ m (Finset.disjoint_left.1 hd hm)) n hn
  · rw [g₁ _ n hn]
    by_cases hn':n ∈ I'
    · exact (h₂ _ _ (fun m hm => g₁ _ m (Finset.disjoint_right.1 hd hm)) n hn').symm
    · rw [h₁ _ n hn',h₁ _ n hn',g₁ _ n hn]
/-- 要求Y' (g.1 ω) (g.1 ω') -/
def ICond (Y Y':SampPart MAI) (g:MixRen):Prop :=
  (∀ ω,Y (g.1 ω) ω) ∧ ∀ ω ω',Y' ω ω' → Y' (g.1 ω) (g.1 ω')
/-- 用存在性刻画ICond -/
theorem valIffRenaming {I:Finset MAI} {g:MixRen} :
    ICond (coordPart I) (outsidePartL I) g ↔ ∃ I',Renaming g.1 I' ∧ Disjoint I I':= by
  simp only [ICond,valBdIff,iffElim]
  constructor
  · rintro ⟨k₁,k₂⟩
    obtain ⟨J,hJA⟩:= g.2
    obtain ⟨g₁,g₂⟩:= iffRenaming.1 hJA
    refine ⟨J \ I,iffRenaming.2 ⟨fun ω n hn => ?_,fun ω ω' e n hn => ?_⟩,Finset.disjoint_sdiff⟩
    · by_cases hI:n ∈ I
      · exact k₁ ω n hI
      · exact g₁ ω n fun hJ' => hn (Finset.mem_sdiff.2 ⟨hJ',hI⟩)
    · obtain ⟨real56,hnI⟩:= Finset.mem_sdiff.1 hn
      let ω₁:MSS:= fun m => if m ∈ I then ω' m else ω m
      have e₁:g.1 ω n = g.1 ω₁ n:= k₂ ω ω₁ (fun m hm => by simp [ω₁,hm]) n hnI
      have e₂:g.1 ω₁ n = g.1 ω' n:= g₂ ω₁ ω' (fun m hm => by
        by_cases hI:m ∈ I
        · simp [ω₁,hI]
        · simpa [ω₁,hI] using e m (Finset.mem_sdiff.2 ⟨hm,hI⟩)) n real56
      exact e₁.trans e₂
  · rintro ⟨I',hI',hd⟩
    obtain ⟨g₁,g₂⟩:= iffRenaming.1 hI'
    refine ⟨fun ω n hn => g₁ ω n (Finset.disjoint_left.1 hd hn),fun ω ω' e n hn => ?_⟩
    by_cases hn':n ∈ I'
    · exact g₂ ω ω' (fun m hm => e m (Finset.disjoint_right.1 hd hm)) n hn'
    · rw [g₁ ω n hn',g₁ ω' n hn',e n hn]
/-- 改写证ICond的等价判据 -/
theorem moveIffMul {Y Y':SampPart MAI} (k g:MixRen) :
    ICond (Y.move k.1) (Y'.move k.1) g ↔ ICond Y Y' (k⁻¹*g*k):= by
  constructor
  · rintro ⟨k₁,k₂⟩
    refine ⟨fun ω => ?_,fun ω ω' e => k₂ (k.1 ω) (k.1 ω') ?_⟩
    · have:Y (k.1.symm (g.1 (k.1 ω))) (k.1.symm (k.1 ω)):= k₁ (k.1 ω)
      rwa [Equiv.symm_apply_apply] at this
    · change Y' (k.1.symm (k.1 ω)) (k.1.symm (k.1 ω'))
      rwa [Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  · rintro ⟨k₁,k₂⟩
    refine ⟨fun ω => ?_,fun ω ω' e => ?_⟩
    · have:Y (k.1.symm (g.1 (k.1 (k.1.symm ω)))) (k.1.symm ω):= k₁ (k.1.symm ω)
      rwa [Equiv.apply_symm_apply] at this
    · have:Y' (k.1.symm (g.1 (k.1 (k.1.symm ω)))) (k.1.symm (g.1 (k.1 (k.1.symm ω')))):= k₂ _ _ e
      rwa [Equiv.apply_symm_apply,Equiv.apply_symm_apply] at this
/-- 推出Renaming (σ⁻¹*g*σ).1 I'' -/
theorem renamingI {σ g:MixRen} {τ:ℕ → Equiv.Perm ℕ} (hσ:σ.1 = equivPerm7 τ) {I' I'':Finset MAI}
    (hI: ∀ n,n ∈ I'' ↔ equivPerm4 τ n ∈ I') (hg:Renaming g.1 I'):Renaming (σ⁻¹*g*σ).1 I'':= by
  obtain ⟨g₁,g₂⟩:= iffRenaming.1 hg
  have val: ∀ ω n,(σ⁻¹*g*σ).1 ω n = g.1 (equivPerm7 τ ω) (equivPerm4 τ n):= fun ω n => by
    change σ.1.symm (g.1 (σ.1 ω)) n = _
    rw [hσ]; rfl
  refine iffRenaming.2 ⟨fun ω n hn => ?_,fun ω ω' e n hn => ?_⟩
  · rw [val,g₁ _ _ (mt (hI n).2 hn)]
    exact congrFun ((equivPerm7 τ).symm_apply_apply ω) n
  · rw [val,val]
    refine g₂ _ _ (fun m hm => e (m.1,(τ m.1).symm m.2) ((hI _).2 ?_)) _ ((hI n).1 hn)
    have back:equivPerm4 τ (m.1,(τ m.1).symm m.2) = m:= Prod.ext rfl ((τ m.1).apply_symm_apply m.2)
    exact back.symm ▸ hm
/-- 选取I满足Renaming -/
theorem exIRenaming {σ g:MixRen} {J J':Finset MAI} (hσ:EquivPermH σ J J') {I':Finset MAI} (hg:Renaming g.1 I') :
    ∃ I'',Renaming (σ⁻¹*g*σ).1 I'' ∧ (Disjoint I' J' → Disjoint I'' J) ∧
      ∀ A,Disjoint A (J ∪ J') → Disjoint A I' → Disjoint A I'':= by
  obtain ⟨τ,hτ,inv,im,out⟩:= hσ
  have mem: ∀ n,n ∈ I'.image (equivPerm4 τ) ↔ equivPerm4 τ n ∈ I':= fun n => by
    rw [Finset.mem_image]
    exact ⟨fun ⟨m,hm,e⟩ => by rwa [← e,inv],fun h => ⟨_,h,inv n⟩⟩
  refine ⟨_,renamingI hτ mem hg,fun hd => ?_,fun A hA hd => ?_⟩
  · refine Finset.disjoint_left.2 fun n hn hJA => Finset.disjoint_left.1 hd ((mem n).1 hn) ?_
    exact im ▸ Finset.mem_image_of_mem _ hJA
  · refine Finset.disjoint_left.2 fun n hn hn' => Finset.disjoint_left.1 hd hn ?_
    have hJA:= Finset.notMem_union.1 (Finset.disjoint_left.1 hA hn)
    exact out n hJA.1 hJA.2 ▸ (mem n).1 hn'
end APF.ResGeo.ILeSqLe
end
end

/- P.M64917 -/
section
noncomputable section
namespace APF.ResGeo.ILeSqLe
variable {Γ Δ Θ:Type}
/-- 选取函数σ满足EquivPermH -/
theorem disjointGt (I₁ A:Finset MAI): ∃ (σ:ℕ → MixRen) (J:ℕ → Finset MAI),
    (∀ i,EquivPermH (σ i) I₁ (J i)) ∧ (∀ i,Disjoint (J i) (I₁ ∪ A)) ∧
      Pairwise fun i i' => Disjoint (J i) (J i'):= by
  choose σ J indepFunGt elimNeZero using exDisjoint I₁
  let used:ℕ → Finset MAI:= fun n => Nat.rec A (fun _ B => B ∪ J B) n
  have step: ∀ n,used (n+1) = used n ∪ J (used n):= fun _ => rfl
  have mono:Monotone used:= monotone_nat_of_le_succ fun n => step n ▸ Finset.subset_union_left
  have lt: ∀ i i',i < i' → Disjoint (J (used i)) (J (used i')):= fun i i' h =>
    ((indepFunGt (used i')).mono_right (le_trans (le_trans Finset.subset_union_right (mono h))
      Finset.subset_union_right)).symm
  refine ⟨fun i => σ (used i),fun i => J (used i),fun i => elimNeZero _,fun i => ?_,fun i i' h => ?_⟩
  · exact (indepFunGt (used i)).mono_right (Finset.union_subset_union le_rfl (mono i.zero_le))
  · exact (lt_or_gt_of_ne h).elim (lt i i') fun h' => (lt i' i h').symm
/-- 逐点得eventProb A=eventProb B -/
private theorem propextSmEq {A B:MSS → Prop} (h: ∀ ω,A ω ↔ B ω):eventProb A = eventProb B :=
  congrArg eventProb (funext fun ω => propext (h ω))
/-- 化简得eventProb A=0 -/
private theorem valEqZero28 {A:MSS → Prop} (h: ∀ ω, ¬A ω):eventProb A = 0:= by
  rw [propextSmEq (B:= fun _ => False) fun ω => iff_false_intro (h ω)]
  simp [eventProb]
/-- 推出CondallyIndep V (pairV Z W) Z -/
theorem locMono {V:MSS → Θ} {Z:MSS → Γ} {W:MSS → Δ} (h:Indep W V) (hZImpl:DetBy Z V) :
    CondallyIndep V (pairV Z W) Z:= by
  have hLoc53:Loc Z:= h.2.1.rootConjecture hZImpl
  refine ⟨h.2.1,hLoc53.evalEqZero h.1,hLoc53,fun c ⟨z,w⟩ e => ?_⟩
  by_cases hz:z = e
  · subst hz
    have h₁:= (h.mono (Y:= W) (Y':= pairV V Z) (fun _ _ e => e) fun _ _ e => Prod.ext e (hZImpl _ _ e)).2.2 w (c,z)
    have h₂:= (h.mono (Y:= W) (fun _ _ e => e) hZImpl).2.2 w z
    simp only [Prod.mk.injEq] at h₁ ⊢
    rw [propextSmEq (A:= fun ω => V ω = c ∧ (Z ω = z ∧ W ω = w) ∧ Z ω = z) (B:= fun ω => W ω = w ∧ V ω = c ∧ Z ω = z)
        fun ω => by tauto,h₁,
      propextSmEq (A:= fun ω => (Z ω = z ∧ W ω = w) ∧ Z ω = z) (B:= fun ω => W ω = w ∧ Z ω = z) fun ω => by tauto,h₂]
    ring
  · have none: ∀ ω, ¬(pairV Z W ω = (z,w) ∧ Z ω = e):= fun ω h => hz ((congrArg Prod.fst h.1).symm.trans h.2)
    rw [valEqZero28 none,valEqZero28 fun ω h => none ω h.2,zero_mul,mul_zero]
/-- 构造CondallyIndep所需见证 -/
theorem usedGt {Z:MSS → Γ} {Z':MSS → Δ} (h:Indep Z Z'):CondallyIndep Z Z' fun _ => () :=
  ⟨h.1,h.2.1,⟨∅, fun _ _ _ => rfl⟩,fun c z _ => by simpa [eventProb] using h.2.2 c z⟩
/-- 由pairV构造elimInr4 -/
def elimInr4 (Z:MSS → Γ) (W:ℕ → MSS → Δ) (i N:ℕ):MSS → Γ × ({l // l < N ∧ l ≠ i} → Δ) :=
  pairV Z fun ω l => W l ω
/-- 构造DetBy所需见证 -/
theorem elimInr34 {Z:MSS → Γ} {W:ℕ → MSS → Δ} {i N j:ℕ} (hj:j < N) (hi:j ≠ i) :
    DetBy (pairV Z (W j)) (elimInr4 Z W i N) :=
  fun _ _ e => Prod.ext (congrArg Prod.fst e :) (congrFun (congrArg Prod.snd e) ⟨j,hj,hi⟩)
/-- 推出Indep (W i) (elimInr4 Z W i N) -/
theorem indepInr {Z:MSS → Γ} {W:ℕ → MSS → Δ} (h: ∀ i,Indep (W i) (pairV Z fun ω (l:Fin i) => W l ω))
    (i N:ℕ):Indep (W i) (elimInr4 Z W i N):= by
  induction N with
  | zero => exact (h i).mono (fun _ _ e => e) fun _ _ e => Prod.ext (congrArg Prod.fst e :) (funext fun l => by omega)
  | succ N ih =>
    by_cases hN:N ≤ i
    · exact (h i).mono (fun _ _ e => e) fun _ _ e => Prod.ext (congrArg Prod.fst e :)
        (funext fun l => congrFun (congrArg Prod.snd e) ⟨l,by omega⟩)
    · have new:Indep (W N) (pairV (W i) (elimInr4 Z W i N)):= (h N).mono (fun _ _ e => e) fun _ _ e =>
        Prod.ext (congrFun (congrArg Prod.snd e) ⟨i,by omega⟩) (Prod.ext (congrArg Prod.fst e :)
          (funext fun l => congrFun (congrArg Prod.snd e) ⟨l,l.2.1⟩))
      refine (new.elimA ih).2.mono (fun _ _ e => e) fun ω ω' e => Prod.ext (congrArg (·.2.1) e) (funext fun l => ?_)
      by_cases hl:l.1 = N
      · have last:W N ω = W N ω':= congrArg Prod.fst e
        exact show W l ω = W l ω' by rw [hl,last]
      · exact congrFun (congrArg (·.2.2) e) ⟨l,by omega,l.2.2⟩
end APF.ResGeo.ILeSqLe
end
end

/- P.M98928 -/
section
noncomputable section
namespace APF.ResGeo.ILeSqLe
open CAT0
variable {X:Type} [MulAction MixRen X]
/-- 由条件集构造集合 -/
def renamingDisjoint (X:Type) [MulAction MixRen X] (Q:MixRen → Finset MAI → Prop) (J:Finset MAI):Set X :=
  {y | ∀ (g:MixRen) (I':Finset MAI),Q g I' → Renaming g.1 I' → Disjoint I' J → g • y = y}
/-- renamingDisjoint单调 -/
theorem monotoneDisjoint (Q:MixRen → Finset MAI → Prop):Monotone (renamingDisjoint X Q) :=
  fun _ _ hJA _ hy g I' hQ hg hd => hy g I' hQ hg (hd.mono_right hJA)
/-- 要求Q (σ⁻¹*g*σ) I'' -/
def IRenaming (Q:MixRen → Finset MAI → Prop) (A:Finset MAI):Prop :=
  ∀ (σ g:MixRen) (S I' I'':Finset MAI),Renaming σ.1 S → Disjoint A S →
    (∀ B ⊆ A,Disjoint B I' → Disjoint B I'') → Q g I' → Q (σ⁻¹*g*σ) I''
/-- 改写得g•σ•y=σ•y -/
theorem mulInvLeftEq {σ g:MixRen} {y:X} (h:(σ⁻¹*g*σ) • y = y):g • σ • y = σ • y:= by
  rw [← mul_smul, ← mul_inv_cancel_left σ (g*σ),mul_smul, ← mul_assoc,h]
/-- σ•y属于renamingDisjoint -/
theorem renamingDisjointMem {Q:MixRen → Finset MAI → Prop} {A J J':Finset MAI} (hQ:IRenaming Q A) {σ:MixRen}
    (hσ:EquivPermH σ J J') (hA:Disjoint A (J ∪ J')) {y:X} (hy:y ∈ renamingDisjoint X Q J):σ • y ∈ renamingDisjoint X Q J':= by
  intro g I' q hg hd
  obtain ⟨I'',hg',hJA,hB⟩:= exIRenaming hσ hg
  exact mulInvLeftEq (hy _ I'' (hQ σ g _ I' I'' hσ.renaming.1 hA (fun B hBA => hB B (hA.mono_left hBA)) q)
    hg' (hJA hd))
variable [MetricSpace X] [CAT0 X] [IsIsometricSMul MixRen X]
/-- 构造ClNonemp所需见证 -/
theorem renamingDisjoint2 {o:X} (ho: ∀ g:MixRen,g • o = o) (Q:MixRen → Finset MAI → Prop) (J:Finset MAI) :
    ClNonemp (renamingDisjoint X Q J):= by
  refine ⟨?_,fun x hx y hy t ht g I' q hg hd => ?_,o,fun g _ _ _ _ => ho g⟩
  · simp only [renamingDisjoint,Set.ofPred_forall]
    refine isClosed_iInter fun g => isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_iInter fun _ => isClosed_eq (isometry_smul X g).continuous continuous_id
  · rw [isoClEq g x y ht,hx g I' q hg hd,hy g I' q hg hd]
/-- 比较proj第1个输入 -/
theorem proj10 {o:X} (ho: ∀ g:MixRen,g • o = o) {Q:MixRen → Finset MAI → Prop} {A:Finset MAI}
    (hQ:IRenaming Q A) {u:X}
    (hu: ∀ (g:MixRen) (I':Finset MAI),Renaming g.1 I' → Disjoint A I' → g • u = u)
    {J:Finset MAI} (hJA:Disjoint J A):proj (renamingDisjoint X Q J) u = proj (renamingDisjoint X Q ∅) u:= by
  have cc:= renamingDisjoint2 ho Q
  let D:Set X:= ⋃ J:Finset MAI,renamingDisjoint X Q (J \ A)
  have hD:ClNonemp (closure D) :=
    (clGtProj (fun J => cc (J \ A))
      (fun _ _ h => monotoneDisjoint Q (Finset.sdiff_subset_sdiff h le_rfl)) u).1
  have sub: ∀ J,Disjoint J A → renamingDisjoint X Q J ⊆ D:= fun J hJA =>
    Set.subset_iUnion_of_subset J (by rw [Finset.sdiff_eq_self_of_disjoint hJA])
  have fixed:proj (closure D) u ∈ renamingDisjoint X Q ∅ := fun g I' q hg _ => by
    refine projL (L:= {y | g • y = y}) hD
      (isClosed_eq (isometry_smul X g).continuous continuous_id) u fun y hy => ?_
    obtain ⟨J,hy⟩:= Set.mem_iUnion.1 hy
    obtain ⟨σ,J',indepFunGt,hσ⟩:= exDisjoint (J \ A) (A ∪ I')
    simp only [Finset.disjoint_union_right] at indepFunGt
    have hA:Disjoint A (J \ A ∪ J'):= Finset.disjoint_union_right.2 ⟨Finset.disjoint_sdiff,indepFunGt.2.1.symm⟩
    have mem:= renamingDisjointMem hQ hσ hA hy
    refine ⟨σ • y,sub J' indepFunGt.2.1 mem,mem g I' q hg indepFunGt.2.2.symm,le_of_eq ?_⟩
    rw [← dist_smul σ u y,hu σ _ hσ.renaming.1 hA]
  have statement_eq_proof_type: ∀ J,Disjoint J A → proj (renamingDisjoint X Q J) u = proj (closure D) u:= fun J hJA =>
    proj4 (cc J) hD ((sub J hJA).trans subset_closure) (monotoneDisjoint Q (Finset.empty_subset J) fixed)
  rw [statement_eq_proof_type J hJA,statement_eq_proof_type ∅ (Finset.disjoint_empty_left A)]
end APF.ResGeo.ILeSqLe
end
end

/- P.M28661 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA CAT0
section Cone
variable {X:Type} [MetricSpace X] [RMA X] [CAT0 X]
/-- 要求BoxSum含zero及smul -/
structure BoxSum (𝒦:Set X):Prop where
  zero:(0:X) ∈ 𝒦
  smul: ∀ (c:ℝ≥0), ∀ x ∈ 𝒦,c • x ∈ 𝒦
  box: ∀ x ∈ 𝒦, ∀ y ∈ 𝒦,(APF.RMA.box x y) ∈ 𝒦
/-- 逐分支定义succBoxMem -/
def succBoxMem (u:ℕ → X):ℕ → X
  | 0 => 0
  | i+1 => (APF.RMA.box (succBoxMem u i) (u i))
/-- 用数乘定义spanList -/
def spanList (u:ℕ → X) (N:ℕ):X:= (N:ℝ≥0)⁻¹ • succBoxMem u N
/-- 用foldr定义boxSum -/
def boxSum {σ:Type} (s:Finset σ) (u:σ → X):X:= (s.toList.map u).foldr APF.RMA.box 0
/-- 由distInter构造grpOver -/
def grpOver (u:ℕ → X) (N:ℕ):X:= distInter (Finset.range (N+1)) (fun _ => 1/(N+1:ℝ)) u
/-- 由APF.RMA.box构造subMemL -/
def subMemL (n n':X) (α:ℝ):X:= (APF.RMA.box (α.toNNReal • n) ((-α).toNNReal • n'))
/-- 对N归纳求succBoxMem的值 -/
private theorem succAddEq3 (u:ℕ → X) (N:ℕ):succBoxMem u N = RMA.succBoxMem u N:= by
  induction N with
  | zero => rfl
  | succ n ih => rw [succBoxMem,RMA.succBoxMem,ih]
/-- 推出spanList u (n+1)=distUnder u n -/
private theorem add487 (u:ℕ → X) (n:ℕ):spanList u (n+1) = distUnder u n:= by
  rw [spanList,succAddEq3,add52,Nat.cast_succ]
/-- 渐近几何中有ClNonemp 𝒦 -/
theorem BoxSum.projSmul {𝒦:Set X} (h:BoxSum 𝒦) (hc:IsClosed 𝒦):ClNonemp 𝒦 :=
  ⟨hc,proj7 h.smul h.box,0,h.zero⟩
/-- 推出BoxSum (closure 𝒦) -/
theorem BoxSum.exCharZeroIsCl2 {𝒦:Set X} (h:BoxSum 𝒦):BoxSum (closure 𝒦) :=
  ⟨subset_closure h.zero,
    fun c _ hx => map_mem_closure (RMA.contGe.comp (.prodMk_right c)) hx (h.smul c),
    fun _ hx _ hy => map_mem_closure₂ contGt hx hy h.box⟩
set_option maxHeartbeats 600000 in
/-- 验证条件集满足BoxSum -/
theorem matBd29 (u:X):BoxSum {x | 0 ≤ cPair u x} ∧ IsClosed {x | 0 ≤ cPair u x} :=
  ⟨⟨(matEqZero u).ge,fun c x hx => (mul_nonneg c.2 hx).trans (matE2 c u x).ge,
    fun x hx y hy => (add_nonneg hx hy).trans (matBd u x y)⟩,
    isClosed_le (f:= fun _:X => (0:ℝ)) (g:= fun x => cPair u x) continuous_const (contGtMat.comp (.prodMk_right u))⟩
/-- 改写合并投影与差的条件 -/
theorem projE {𝒦:Set X} (h:BoxSum 𝒦) (hc:IsClosed 𝒦) (z:X) :
    proj 𝒦 z ∈ 𝒦 ∧ cPair z (proj 𝒦 z) = radius (proj 𝒦 z)^2 ∧ (∀ u ∈ 𝒦,cPair z u ≤ cPair (proj 𝒦 z) u) ∧
    (∀ u ∈ 𝒦,cPair z u-radius u^2/2 ≤ radius (proj 𝒦 z)^2/2) ∧
    ∀ u ∈ 𝒦,dist u (proj 𝒦 z)^2 ≤ radius (proj 𝒦 z)^2-(2*cPair z u-radius u^2):= by
  obtain ⟨self,le⟩:= proj6 (h.projSmul hc) h.smul z
  have last: ∀ u ∈ 𝒦,dist u (proj 𝒦 z)^2 ≤ radius (proj 𝒦 z)^2-(2*cPair z u-radius u^2):= fun u hu => by
    rw [intIoi,matE u]
    linarith [le u hu]
  exact ⟨projMem (h.projSmul hc) z,self,le,fun u hu => by linarith [last u hu,sq_nonneg (dist u (proj 𝒦 z))],last⟩
/-- z换成z'不改变投影 -/
theorem projcongr {𝒦:Set X} (h:BoxSum 𝒦) (hc:IsClosed 𝒦) {z z':X} (e: ∀ u ∈ 𝒦,cPair z u = cPair z' u) :
    proj 𝒦 z = proj 𝒦 z':= by
  obtain ⟨mem,self, -, -, opTgt⟩:= projE h hc z
  obtain ⟨mem',self', -, -, valuationIff_2⟩:= projE h hc z'
  have h₁:= opTgt _ mem'
  have h₂:= valuationIff_2 _ mem
  rw [e _ mem',self',dist_comm] at h₁
  rw [← e _ mem,self] at h₂
  exact eq_of_dist_eq_zero (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith) (sq_nonneg _)))
/-- 逐项得grpOver u N∈𝒦 -/
theorem grpOverMem (u:ℕ → X) (N:ℕ) :
    (∀ z,(∑ i ∈ Finset.range (N+1),cPair (u i) z)/(N+1) ≤ cPair (grpOver u N) z) ∧
    (∑ i ∈ Finset.range (N+1),dist (grpOver u N) (u i)^2)/(N+1) =
      (∑ i ∈ Finset.range (N+1),radius (u i)^2)/(N+1)-radius (grpOver u N)^2 ∧
    (∀ u':ℕ → X,dist (grpOver u N) (grpOver u' N) ≤ (∑ i ∈ Finset.range (N+1),dist (u i) (u' i))/(N+1)) ∧
    ∀ 𝒦:Set X,ClNonemp 𝒦 → (∀ i ≤ N,u i ∈ 𝒦) → grpOver u N ∈ 𝒦:= by
  have w₀: ∀ i ∈ Finset.range (N+1),(0:ℝ) ≤ 1/(N+1:ℝ):= fun _ _ => by positivity
  have w₁: ∑ _i ∈ Finset.range (N+1),1/(N+1:ℝ) = 1:= by simp; field_simp
  have mean: ∀ f:ℕ → ℝ,(∑ i ∈ Finset.range (N+1),f i)/(N+1) =
      ∑ i ∈ Finset.range (N+1),1/(N+1:ℝ)*f i:= fun f => by rw [← Finset.mul_sum]; ring
  obtain ⟨low,self⟩:= sumEqPow _ _ u w₀ w₁
  refine ⟨fun z => mean _ ▸ low z, ?_,fun u' => mean _ ▸ distBd58 _ _ _ w₀ w₁ u',
    fun 𝒦 hK hu => kMem3 _ _ _ w₀ w₁ hK fun i hi => hu i (by simpa [Nat.lt_succ_iff] using hi)⟩
  have expand: ∀ i,1/(N+1:ℝ)*dist (grpOver u N) (u i)^2 = 1/(N+1:ℝ)*radius (grpOver u N)^2 +
      1/(N+1:ℝ)*radius (u i)^2-2*(1/(N+1:ℝ)*cPair (u i) (grpOver u N)):= fun i => by
    rw [intIoi,matE]; ring
  rw [mean,mean,Finset.sum_congr rfl fun i _ => expand i,Finset.sum_sub_distrib,Finset.sum_add_distrib,
    ← Finset.sum_mul,w₁, ← Finset.mul_sum _ _ 2]
  change _ = radius (grpOver u N)^2 at self
  change 1*_+_-2*(∑ i ∈ Finset.range (N+1),1/(N+1:ℝ)*cPair (u i) (distInter _ _ u)) = _
  rw [self]; ring
/-- 用cPair控制和式 -/
theorem rangeLeMat (z:X) (u:ℕ → X) (N:ℕ): ∑ i ∈ Finset.range N,cPair z (u i) ≤ cPair z (succBoxMem u N) :=
  succAddEq3 u N ▸ RMA.rangeLeMat z u N
/-- 归纳时用cPair控制和式 -/
theorem matBd2 {σ:Type} (z:X) (s:Finset σ) (u:σ → X): ∑ i ∈ s,cPair z (u i) ≤ cPair z (boxSum s u):= by
  rw [← Finset.sum_map_toList,boxSum]
  induction s.toList with
  | nil => simp
  | cons a l ih => simpa using (add_le_add_right ih _).trans (matBd z _ _)
/-- 按定义得boxSum s u∈𝒦 -/
theorem BoxSum.spanA {𝒦:Set X} (h:BoxSum 𝒦) {σ:Type} {s:Finset σ} {u:σ → X} (hu: ∀ i ∈ s,u i ∈ 𝒦) :
    boxSum s u ∈ 𝒦:= ILeSqLe.foldrK h.zero h.box fun x hx => by
  obtain ⟨i,hi,rfl⟩:= List.mem_map.1 hx
  exact hu i (Finset.mem_toList.1 hi)
/-- 逐项相加控制距离 -/
theorem distBd7 {σ:Type} (s:Finset σ) (u u':σ → X) :
    dist (boxSum s u) (boxSum s u') ≤ ∑ i ∈ s,dist (u i) (u' i):= by
  rw [← Finset.sum_map_toList,boxSum,boxSum]
  induction s.toList with
  | nil => simp
  | cons a l ih => simpa using (distBd _ _ _ _).trans (add_le_add_right ih _)
/-- 把boxSum化为APF.RMA.box -/
theorem span4 {𝒦:Set X} (h:SmulInfixl 𝒦) {σ:Type} [DecidableEq σ] {s:Finset σ} {a:σ} (ha:a ∉ s)
    {u:σ → X} (hu: ∀ i ∈ insert a s,u i ∈ 𝒦):boxSum (insert a s) u = (APF.RMA.box (u a) (boxSum s u)) :=
  ILeSqLe.foldrE h ((Finset.toList_insert ha).map u) fun x hx => by
    obtain ⟨i,hi,rfl⟩:= List.mem_map.1 hx
    exact hu i (Finset.mem_toList.1 hi)
/-- 线性组合估计和的上界 -/
theorem starE {starIdentityIsClosed_2 starIdentityIsClosed_3 starIdentityIsClosed:Set X} (h₀:BoxSum starIdentityIsClosed_2) (c₀:IsClosed starIdentityIsClosed_2) (h₁:BoxSum starIdentityIsClosed_3) (c₁:IsClosed starIdentityIsClosed_3)
    (h₂:BoxSum starIdentityIsClosed) (c₂:IsClosed starIdentityIsClosed) (h: ∀ y ∈ starIdentityIsClosed,proj starIdentityIsClosed_3 y ∈ starIdentityIsClosed_2) (u:X) :
    radius (proj starIdentityIsClosed_3 u)^2+radius (proj starIdentityIsClosed u)^2 ≤ radius u^2+radius (proj starIdentityIsClosed_2 u)^2:= by
  have four:= distBd101 (h₁.projSmul c₁) u (proj starIdentityIsClosed u)
  have opTgt:= pow_le_pow_left₀ dist_nonneg (distBd14 (h₀.projSmul c₀) u (h _ (projMem (h₂.projSmul c₂) u))) 2
  rw [ILeSqLe.distEqProj (h₁.projSmul c₁) h₁.smul,ILeSqLe.distEqProj (h₂.projSmul c₂) h₂.smul] at four
  rw [ILeSqLe.distEqProj (h₀.projSmul c₀) h₀.smul] at opTgt
  linarith
end Cone
section G
variable {X:Type} [MulAction MixRen X] {Γ Δ Θ:Type}
/-- 要求g•y=y -/
def StabFix (Z:MSS → Γ) (y:X):Prop:= ∀ g:MixRen,moveVar g Z = Z → g • y = y
/-- 要求g•y=y -/
def IsRenamingInv (y:X):Prop:= ∀ g:MixRen,g • y = y
/-- 要求g•y=y -/
def RenamingDisjoint (I:Finset MAI) (y:X):Prop :=
  ∀ (g:MixRen) (I':Finset MAI),Renaming g.1 I' → Disjoint I I' → g • y = y
/-- 验证渐近几何的RenamingDisjoint -/
def InrD.sr3 (B:InrD) (y:X):Prop:= RenamingDisjoint B.I (B.g⁻¹ • y)
/-- 要求∃I,RenamingDisjoint I y -/
def SmSz2 (y:X):Prop:= ∃ I,RenamingDisjoint I y
/-- 要求存在I使StabFix (smSz I) y -/
def SmSz (y:X):Prop:= ∃ I,StabFix (smSz I) y
/-- 要求g•x E=x (moveVar g E) -/
def Eqv [Fintype Γ] (x:(MSS → Γ) → X):Prop:= ∀ (g:MixRen) (E:MSS → Γ),LocU E → g • x E = x (moveVar g E)
open Classical in
/-- 按条件分段定义locA3 -/
def locA3 (E₀:MSS → Γ) (y:X) (E:MSS → Γ):X:= if h: ∃ g:MixRen,moveVar g E₀ = E then h.choose • y else y
/-- 用量化式刻画B.sr3 y -/
private theorem srIffEval (B:InrD) (y:X):B.sr3 y ↔ ∀ g:MixRen,ILeSqLe.ICond B.exHt B.evalEqFderiv g → g • y = y:= by
  constructor
  · intro h g hg
    obtain ⟨I',hI',hd⟩:= ILeSqLe.valIffRenaming.1 ((ILeSqLe.moveIffMul B.g g).1 hg)
    simpa using ILeSqLe.mulInvLeftEq (h _ I' hI' hd)
  · intro h g I' hg hd
    refine ILeSqLe.mulInvLeftEq (h _ ((ILeSqLe.moveIffMul B.g _).2 (ILeSqLe.valIffRenaming.2 ⟨I', ?_,hd⟩)))
    simpa [mul_assoc] using hg
/-- 渐近几何中有StabFix Z' y -/
theorem StabFix.mono {Z:MSS → Γ} {Z':MSS → Δ} {y:X} (h:StabFix Z y) (hZImpl:DetBy Z Z'):StabFix Z' y :=
  fun g hg => h g (ILeSqLe.locEqZ hZImpl hg)
/-- 推出StabFix (moveVar g Z) (g•y) -/
theorem StabFix.smul {Z:MSS → Γ} {y:X} (h:StabFix Z y) (g:MixRen):StabFix (moveVar g Z) (g • y) :=
  fun k hk => ILeSqLe.mulInvLeftEq (h _ (by rw [ILeSqLe.loc4,ILeSqLe.loc4,hk,ILeSqLe.eIdL]))
/-- 渐近几何中有StabFix Z y -/
theorem IsRenamingInv.evalEqU {y:X} (h:IsRenamingInv y) (Z:MSS → Γ):StabFix Z y:= fun g _ => h g
/-- 由单调性得SmSz y -/
theorem StabFix.impMono {Z:MSS → Γ} {y:X} (h:StabFix Z y) (hZImpl:Loc Z):SmSz y :=
  hZImpl.imp fun _ hI => h.mono (ILeSqLe.smSz2 hI)
/-- 推出RenamingDisjoint I y -/
theorem StabFix.renamingZ {Z:MSS → Γ} {y:X} (h:StabFix Z y) {I:Finset MAI} (hZImpl:DependsOn Z (I:Set MAI)) :
    RenamingDisjoint I y:= fun g _ hg hd => h g (Renaming.zId2 hg hd.symm hZImpl)
/-- 渐近几何中有B.sr3 y -/
theorem StabFix.on {Z:MSS → Γ} {y:X} (h:StabFix Z y) {B:InrD} (hZImpl:B.SetoidKer Z):B.sr3 y :=
  (srIffEval B y).2 fun g hg => h g (setoidIff2.2 fun ω => hZImpl (hg.1 ω))
/-- 推出RenamingDisjoint J y -/
theorem RenamingDisjoint.mono {I J:Finset MAI} {y:X} (h:RenamingDisjoint I y) (hJA:I ⊆ J):RenamingDisjoint J y :=
  fun g I' hg hd => h g I' hg (hd.mono_left hJA)
/-- 用mulInvLeftEq推出RenamingDisjoint -/
theorem RenamingDisjoint.elimNeZero {I I₁ I₂:Finset MAI} {y:X} (h:RenamingDisjoint (I ∪ I₁) y) {g:MixRen} (hg:EquivPermH g I₁ I₂)
    (hd:Disjoint I (I₁ ∪ I₂)):RenamingDisjoint (I ∪ I₂) (g • y):= fun k I' hk hI' => by
  obtain ⟨I'',hk',h₁,h₂⟩:= ILeSqLe.exIRenaming hg hk
  rw [Finset.disjoint_union_left] at hI'
  exact ILeSqLe.mulInvLeftEq (h _ I'' hk' (Finset.disjoint_union_left.2 ⟨h₂ I hd hI'.1,(h₁ hI'.2.symm).symm⟩))
/-- 改写得RenamingDisjoint I (g•y) -/
theorem RenamingDisjoint.renaming {I:Finset MAI} {y:X} (h:RenamingDisjoint I y) {g:MixRen} (hg:Renaming g.1 I) :
    RenamingDisjoint I (g • y):= fun k I' hk hd => by
  rw [← mul_smul, ← ILeSqLe.mul242 hg hk hd,mul_smul,h k I' hk hd]
/-- 由单调性得SmSz2 y -/
theorem InrD.sr3.monoLeft {B:InrD} {y:X} (h:B.sr3 y):SmSz2 y:= by
  obtain ⟨J,hJA⟩:= B.g.2
  have:= (RenamingDisjoint.mono h (Finset.subset_union_left (s₂:= J))).renaming (hJA.mono Finset.subset_union_right)
  exact ⟨_,smul_inv_smul B.g y ▸ this⟩
/-- 渐近几何中有SmSz2 y -/
theorem StabFix.monoLeft {Z:MSS → Γ} {y:X} (h:StabFix Z y) (hZImpl:Loc Z):SmSz2 y:= hZImpl.imp fun _ hI => h.renamingZ hI
/-- 改写得B.sr3 y↔B'.sr3 y -/
theorem InrD.srIff2 {B B':InrD} (h:B.exHt = B'.exHt) (h':B.evalEqFderiv = B'.evalEqFderiv) (y:X):B.sr3 y ↔ B'.sr3 y:= by
  rw [srIffEval,srIffEval,h,h']
/-- 改写得StabFix E (x E) -/
theorem Eqv.evalEqU [Fintype Γ] {x:(MSS → Γ) → X} (h:Eqv x) {E:MSS → Γ} (hE:LocU E):StabFix E (x E) :=
  fun g hg => by rw [h g E hE,hg]
/-- 渐近几何中传递Eqv条件 -/
theorem Eqv.comp [Fintype Γ] [Fintype Δ] {x:(MSS → Δ) → X} (h:Eqv x) {f:Γ → Δ} (hf:Sm3 f) :
    Eqv fun E:MSS → Γ => x (f ∘ E):= fun g E hE => h g (f ∘ E) (hE.comp hf)
/-- 按定义，将locA3值化为g•y -/
theorem loc6 {E₀:MSS → Γ} {y:X} (h:StabFix E₀ y) (g:MixRen):locA3 E₀ y (moveVar g E₀) = g • y:= by
  have ex: ∃ k:MixRen,moveVar k E₀ = moveVar g E₀:= ⟨g,rfl⟩
  have keep:moveVar (g⁻¹*ex.choose) E₀ = E₀:= by rw [ILeSqLe.loc4,ex.choose_spec,ILeSqLe.eIdL]
  rw [locA3,dite_eq_left ex, ← mul_inv_cancel_left g ex.choose,mul_smul,h _ keep]
/-- 构造Eqv所需见证 -/
theorem eqvEqY [Fintype Γ] {E₀:MSS → Γ} {y:X} (h₀:LocU E₀) (h:StabFix E₀ y) :
    Eqv (locA3 E₀ y) ∧ locA3 E₀ y E₀ = y:= by
  refine ⟨fun g E hE => ?_,(loc6 h 1).trans (one_smul _ y)⟩
  obtain ⟨k,rfl⟩:= conj' h₀.1 hE.1 fun c => (h₀.2 c).trans (hE.2 c).symm
  rw [← ILeSqLe.loc4,loc6 h,loc6 h,mul_smul]
variable [MetricSpace X] [RMA X] [CAT0 X]
/-- 用投影定义stabProj -/
def stabProj (Z:MSS → Γ) (u:X):X:= proj {y | StabFix Z y} u
/-- 用投影定义polyIff -/
def polyIff (u:X):X:= proj {y | IsRenamingInv y} u
/-- 用投影定义projMat -/
def projMat (I:Finset MAI) (u:X):X:= proj {y | RenamingDisjoint I y} u
/-- 要求渐近几何中cPair x p非正 -/
def IsPolar (x:X):Prop:= ∀ p:X,IsRenamingInv p → cPair x p ≤ 0
variable [IsIsometricSMul MixRen X] [SMulCommClass MixRen ℝ≥0 X]
omit [CAT0 X] [IsIsometricSMul (↥MixRen) X] in
/-- 改写证g•(0:X)为零 -/
theorem valEqZero4 (g:MixRen):g • (0:X) = 0:= by
  rw [← RMA.valEqZero3 (0:X),smul_comm,RMA.valEqZero3,RMA.valEqZero3]
/-- 将数乘写作APF.RMA.box值 -/
theorem isoWithEq (g:MixRen) (x y:X):g • (APF.RMA.box x y) = (APF.RMA.box (g • x) (g • y)) :=
  boxMidEq (isometry_smul X g).lipschitzWith (fun a x => smul_comm g a x) (dist_smul g x y)
omit [CAT0 X] in
/-- 推出cPair (g•x) (g•y)=cPair x y -/
theorem mat11 (g:MixRen) (x y:X):cPair (g • x) (g • y) = cPair x y :=
  mat120 (isometry_smul X g) (valEqZero4 g) x y
/-- 核对g•boxSum s u与数乘相等 -/
theorem span2 (g:MixRen) {σ:Type} (s:Finset σ) (u:σ → X):g • boxSum s u = boxSum s fun i => g • u i:= by
  rw [boxSum,boxSum]
  induction s.toList with
  | nil => exact valEqZero4 g
  | cons a l ih => simp only [List.map_cons,List.foldr_cons,isoWithEq,ih]
omit [RMA X] [SMulCommClass ↥MixRen ℝ≥0 X] in
/-- 把数乘化为投影 -/
theorem proj15 (g:MixRen) {𝒦:Set X} (h:ClNonemp 𝒦) (u:X):g • proj 𝒦 u = proj ((g • ·) '' 𝒦) (g • u) :=
  proj5 (isometry_smul X g) h u
/-- 验证条件集满足BoxSum -/
theorem cl2 (S:Set MixRen):BoxSum {y:X | ∀ g ∈ S,g • y = y} ∧ IsClosed {y:X | ∀ g ∈ S,g • y = y}:= by
  refine ⟨⟨fun g _ => valEqZero4 g,fun c x hx g hg => by rw [smul_comm,hx g hg],
    fun x hx y hy g hg => by rw [isoWithEq,hx g hg,hy g hg]⟩, ?_⟩
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun g => isClosed_iInter fun _ => isClosed_eq (isometry_smul X g).continuous continuous_id
/-- 验证条件集满足BoxSum -/
theorem smMatCl (Z:MSS → Γ):BoxSum {y:X | StabFix Z y} ∧ IsClosed {y:X | StabFix Z y}:= cl2 {g | moveVar g Z = Z}
/-- 验证条件集满足BoxSum -/
theorem clAux2:BoxSum {y:X | IsRenamingInv y} ∧ IsClosed {y:X | IsRenamingInv y}:= by
  simpa [IsRenamingInv] using cl2 (X:= X) Set.univ
/-- 验证条件集满足BoxSum -/
theorem clA (I:Finset MAI):BoxSum {y:X | RenamingDisjoint I y} ∧ IsClosed {y:X | RenamingDisjoint I y}:= by
  have e:{y:X | RenamingDisjoint I y} = {y | ∀ g ∈ {g:MixRen | ∃ I',Renaming g.1 I' ∧ Disjoint I I'},g • y = y} :=
    Set.ext fun y => ⟨fun h g ⟨I',hg,hd⟩ => h g I' hg hd,fun h g I' hg hd => h g ⟨I',hg,hd⟩⟩
  exact e ▸ cl2 _
/-- 验证条件集满足BoxSum -/
theorem subrIsCl (B:InrD):BoxSum {y:X | B.sr3 y} ∧ IsClosed {y:X | B.sr3 y}:= by
  simp only [srIffEval]
  exact cl2 {g | ILeSqLe.ICond B.exHt B.evalEqFderiv g}
/-- 验证条件集满足ClNonemp -/
private theorem mulFixPoints2 (Z:MSS → Γ):ClNonemp {y:X | StabFix Z y}:= (smMatCl Z).1.projSmul (smMatCl Z).2
/-- 验证条件集满足ClNonemp -/
private theorem clSmul (I:Finset MAI):ClNonemp {y:X | RenamingDisjoint I y} :=
  (clA I).1.projSmul (clA I).2
omit [CAT0 X] in
/-- 改写得radius (g•x)=radius x -/
private theorem distHgEq (g:MixRen) (x:X):radius (g • x) = radius x:= by rw [radius,radius, ← dist_smul g x 0,valEqZero4]
omit [RMA X] [SMulCommClass ↥MixRen ℝ≥0 X] in
/-- 用外延性，把数乘化为投影 -/
private theorem proj26 {g:MixRen} {𝒦:Set X} (h:ClNonemp 𝒦) (hg: ∀ y ∈ 𝒦,g • y ∈ 𝒦)
    (hg': ∀ y ∈ 𝒦,g⁻¹ • y ∈ 𝒦) (u:X):g • proj 𝒦 u = proj 𝒦 (g • u):= by
  refine (proj15 g h u).trans (congrArg (proj · (g • u)) (Set.ext fun y => ⟨?_,fun hy => ?_⟩))
  · rintro ⟨x,hx,rfl⟩
    exact hg x hx
  · exact ⟨_,hg' y hy,smul_inv_smul g y⟩
omit [RMA X] [SMulCommClass ↥MixRen ℝ≥0 X] in
/-- 改写证g•u换成u不改变投影 -/
private theorem proj18 {g:MixRen} {𝒦:Set X} (h:ClNonemp 𝒦) (hg: ∀ y ∈ 𝒦,g • y = y) (u:X) :
    proj 𝒦 (g • u) = proj 𝒦 u:= by
  rw [← proj26 h (fun y hy => (hg y hy).symm ▸ hy)
    (fun y hy => (inv_smul_eq_iff.2 (hg y hy).symm).symm ▸ hy),hg _ (projMem h u)]
/-- 将数乘写作stabProj值 -/
theorem loc3 (g:MixRen) (Z:MSS → Γ) (u:X):g • stabProj Z u = stabProj (moveVar g Z) (g • u):= by
  refine (proj15 g (mulFixPoints2 Z) u).trans (congrArg (proj · (g • u)) (Set.ext fun y => ⟨?_,fun hy => ?_⟩))
  · rintro ⟨x,hx,rfl⟩
    exact StabFix.smul hx g
  · exact ⟨g⁻¹ • y,ILeSqLe.eIdL g Z ▸ StabFix.smul hy g⁻¹,smul_inv_smul g y⟩
/-- 验证数乘满足polyIff -/
theorem polyIffE (g:MixRen) (u:X):polyIff (g • u) = polyIff u ∧ g • polyIff u = polyIff u :=
  have cc:= (clAux2 (X:= X)).1.projSmul clAux2.2
  ⟨proj18 cc (fun _ hy => hy g) u,projMem cc u g⟩
omit [RMA X] [IsIsometricSMul (↥MixRen) X] [SMulCommClass ↥MixRen ℝ≥0 X] in
/-- Z换成Z'不改变stabProj -/
theorem projMonoEq {Z:MSS → Γ} {Z':MSS → Δ} (h:DetBy Z Z') (h':DetBy Z' Z) (u:X):stabProj Z u = stabProj Z' u :=
  congrArg (proj · u) (Set.ext fun _ => ⟨fun hy => StabFix.mono hy h,fun hy => StabFix.mono hy h'⟩)
omit [RMA X] [IsIsometricSMul (↥MixRen) X] [SMulCommClass ↥MixRen ℝ≥0 X] in
/-- 将stabProj值化为polyIff u -/
theorem polyIffE2 (c:Γ) (u:X):stabProj (fun _ => c) u = polyIff u :=
  congrArg (proj · u) (Set.ext fun _ => ⟨fun hy g => hy g rfl,fun hy => IsRenamingInv.evalEqU hy _⟩)
/-- 化简得IsPolar x↔polyIff x=0 -/
theorem matIffPolyIff (x:X):IsPolar x ↔ polyIff x = 0:= by
  obtain ⟨mem,self,le, -⟩:= projE (clAux2 (X:= X)).1 clAux2.2 x
  refine ⟨fun h => ?_,fun h p hp => by simpa [show proj {y | IsRenamingInv y} x = 0 from h] using le p hp⟩
  exact iffEqZeroDist.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (self ▸ h _ mem) (sq_nonneg _)))
omit [CAT0 X] in
/-- 改写得IsPolar (g•x) -/
theorem IsPolar.g {x:X} (h:IsPolar x) (g:MixRen):IsPolar (g • x) :=
  fun p hp => by rw [← hp g,mat11]; exact h p hp
omit [IsIsometricSMul (↥MixRen) X] [SMulCommClass ↥MixRen ℝ≥0 X] in
/-- 渐近几何中有IsPolar (c•x) -/
theorem IsPolar.smul {x:X} (h:IsPolar x) (c:ℝ≥0):IsPolar (c • x) :=
  fun p hp => (mat4 c x p).trans_le (mul_nonpos_of_nonneg_of_nonpos c.2 (h p hp))
set_option maxHeartbeats 700000 in
omit [CAT0 X] [IsIsometricSMul (↥MixRen) X] [SMulCommClass ↥MixRen ℝ≥0 X] in
/-- 化简证条件集闭 -/
theorem clMat2:IsClosed {x:X | IsPolar x}:= by
  simp only [IsPolar,Set.ofPred_forall]
  exact isClosed_iInter fun p => isClosed_iInter fun _ =>
    isClosed_le (f:= fun x:X => cPair x p) (g:= fun _ => (0:ℝ)) (contGtMat.comp (.prodMk_left p)) continuous_const
/-- 要求DepH含disjoint8等字段 -/
structure DepH (I I₁:Finset MAI) (σ:ℕ → MixRen) (J:ℕ → Finset MAI):Prop where
  disjoint8:Disjoint I I₁
  elimNeZero: ∀ i,EquivPermH (σ i) I₁ (J i)
  indepFunGt: ∀ i,Disjoint (J i) (I ∪ I₁)
  disjointSpan:Pairwise fun i i' => Disjoint (J i) (J i')
/-- 选取σ满足Disjoint -/
theorem intEqSum {I I₁:Finset MAI} (h:Disjoint I I₁) (I₀:Finset MAI) :
    ∃ σ J,DepH I I₁ σ J ∧ ∀ i,Disjoint (J i) I₀:= by
  obtain ⟨σ,J,elimNeZero,indepFunGt,disjointSpan⟩:= ILeSqLe.disjointGt I₁ (I ∪ I₀)
  simp only [Finset.disjoint_union_right] at indepFunGt
  exact ⟨σ,J,⟨h,elimNeZero,fun i => Finset.disjoint_union_right.2 ⟨(indepFunGt i).2.1,(indepFunGt i).1⟩,disjointSpan⟩,
    fun i => (indepFunGt i).2.2⟩
/-- 将数乘写作projMat值 -/
private theorem projMat2 {g:MixRen} {I:Finset MAI} (hg:Renaming g.1 I) (u:X) :
    g • projMat I u = projMat I (g • u) :=
  proj26 (clSmul I) (fun _ hy => RenamingDisjoint.renaming hy hg)
    (fun _ hy => RenamingDisjoint.renaming (g:= g⁻¹) hy hg.fderivE) u
/-- g•u换成u不改变projMat -/
private theorem projMat4 {g:MixRen} {I I':Finset MAI} (hg:Renaming g.1 I') (hd:Disjoint I I') (u:X) :
    projMat I (g • u) = projMat I u:= proj18 (clSmul I) (fun _ hy => hy g I' hg hd) u
/-- 将projMat值化为projMat I u -/
private theorem projMat3 {I I₁ I₂:Finset MAI} {u:X} (hu:RenamingDisjoint (I ∪ I₁) u)
    (h:Disjoint I₁ (I ∪ I₂)):projMat (I ∪ I₂) u = projMat I u:= by
  have midNumbers:ILeSqLe.IRenaming (fun _ I' => Disjoint I I') (I ∪ I₁) :=
    fun _ _ _ _ _ _ _ hB => hB I Finset.subset_union_left
  have set: ∀ J,{y:X | RenamingDisjoint (I ∪ J) y} = ILeSqLe.renamingDisjoint X (fun _ I' => Disjoint I I') (J \ I):= fun J => by
    rw [← Finset.union_sdiff_self_eq_union]
    exact Set.ext fun y => ⟨fun hy g I' h₁ hg h₂ => hy g I' hg (Finset.disjoint_union_left.2 ⟨h₁,h₂.symm⟩),
      fun hy g I' hg hd => hy g I' (hd.mono_left Finset.subset_union_left) hg
        (hd.mono_left Finset.subset_union_right).symm⟩
  have off:Disjoint (I₂ \ I) (I ∪ I₁):= Finset.disjoint_union_right.2 ⟨Finset.sdiff_disjoint,
    (h.mono_right (Finset.sdiff_subset.trans Finset.subset_union_right)).symm⟩
  have:= set ∅
  rw [Finset.union_empty,Finset.empty_sdiff] at this
  rw [projMat,projMat,set,this,ILeSqLe.proj10 valEqZero4 midNumbers hu off]
/-- 由hji推得mat15 -/
private theorem DepH.mat15 {I I₁ σ J} (h:DepH I I₁ σ J) {u:X} (hu:RenamingDisjoint (I ∪ I₁) u) :
    ILeSqLe.OrderDualH (fun i => σ i • u) (projMat I u):= fun N i => by
  have indepFunGt:= fun j => Finset.disjoint_union_right.1 (h.indepFunGt j)
  have off: ∀ j,Disjoint I (I₁ ∪ J j):= fun j => Finset.disjoint_union_right.2 ⟨h.disjoint8,(indepFunGt j).1.symm⟩
  have overLine: ∀ j,RenamingDisjoint (I ∪ J j) (σ j • u):= fun j => hu.elimNeZero (h.elimNeZero j) (off j)
  let sumSm2:= ((Finset.range (N+1)).erase i).biUnion J
  refine ⟨_,clSmul (I ∪ sumSm2),(clA _).1.smul,fun j hj hji => (overLine j).mono
    (Finset.union_subset_union le_rfl (Finset.subset_biUnion_of_mem J (by simp [hji,hj]))), ?_⟩
  refine (projMat3 (overLine i) (Finset.disjoint_union_right.2 ⟨(indepFunGt i).1, ?_⟩)).trans
    (projMat4 (h.elimNeZero i).renaming.1 (off i) u)
  exact (Finset.disjoint_biUnion_right _ _ _).2 fun j hj => h.disjointSpan (Finset.ne_of_mem_erase hj).symm
omit [MulAction (↥MixRen) X] [IsIsometricSMul (↥MixRen) X] [SMulCommClass ↥MixRen ℝ≥0 X] in
/-- 推出dist (spanList x N) p^2≤r^2/N -/
private theorem distLePow39 {x:ℕ → X} {p:X} {r:ℝ} (h:ILeSqLe.OrderDualH x p) (hr: ∀ i,radius (x i) ≤ r) {N:ℕ}
    (hN:0 < N):dist (spanList x N) p^2 ≤ r^2/N:= by
  obtain ⟨n,rfl⟩:= Nat.exists_eq_succ_of_ne_zero hN.ne'
  rw [add487,Nat.cast_succ]
  exact h.eNNRealLeBall hr n
/-- 化简得projMat I u=stabProj Z u -/
theorem projMatE {I I₁:Finset MAI} (hd:Disjoint I I₁) {Z:MSS → Γ} {Z₁:MSS → Δ}
    (hZImpl:DependsOn Z (I:Set MAI)) (dependsOn15:DependsOn Z₁ (I₁:Set MAI)) {u:X} (hu:StabFix (pairV Z Z₁) u) :
    projMat I u = stabProj Z u:= by
  refine (proj4 (mulFixPoints2 Z) (clSmul I) (fun _ hy => StabFix.renamingZ hy hZImpl) fun g hg => ?_).symm
  obtain ⟨J,hJA⟩:= g.2
  obtain ⟨σ,I₁',indepFunGt,hσ⟩:= exDisjoint I₁ (I ∪ J)
  simp only [Finset.disjoint_union_right] at indepFunGt
  have off:Disjoint I (I₁ ∪ I₁'):= Finset.disjoint_union_right.2 ⟨hd,indepFunGt.2.1.symm⟩
  have exMatFull:DependsOn (moveVar σ Z₁) (I₁':Set MAI):= by
    simpa using hσ.dependsOn4 (Finset.disjoint_empty_left _) (Z:= Z₁) (by simpa using dependsOn15)
  have fixed:g • σ • u = σ • u:= hu.smul σ g (by
    rw [ILeSqLe.loc12 σ Z,ILeSqLe.loc12 g (moveVar σ Z),Renaming.zId2 hσ.renaming.1 off.symm hZImpl,hg,
      Renaming.zId2 hJA indepFunGt.2.2.symm exMatFull])
  have overLine:RenamingDisjoint (I ∪ I₁') (σ • u):= (hu.renamingZ (ILeSqLe.dependsOnA hZImpl dependsOn15)).elimNeZero hσ off
  have e:projMat I u = projMat (I ∪ J) (σ • u):= by
    rw [projMat3 overLine (Finset.disjoint_union_right.2 indepFunGt.2),projMat4 hσ.renaming.1 off]
  change g • projMat I u = projMat I u
  rw [e,projMat2 (hJA.mono Finset.subset_union_right),fixed]
omit [RMA X] [IsIsometricSMul (↥MixRen) X] [SMulCommClass ↥MixRen ℝ≥0 X] in
/-- 推出projMat ∅ u=polyIff u -/
theorem projEqPolyIff {I₁:Finset MAI} {u:X} (_hu:RenamingDisjoint I₁ u):projMat ∅ u = polyIff u :=
  congrArg (proj · u) (Set.ext fun _ => ⟨fun hy g => g.2.elim fun I hI => hy g I hI (Finset.disjoint_empty_left I),
    fun hy g _ _ _ => hy g⟩)
/-- Z换成E不改变stabProj -/
theorem mvPNeEval {Z:MSS → Γ} {Z':MSS → Δ} {E:MSS → Θ} (h:CondallyIndep Z Z' E) (hE:DetBy E Z) {u:X}
    (hu:StabFix Z' u):stabProj Z u = stabProj E u:= by
  obtain ⟨I,hI⟩:= h.1
  obtain ⟨g,I₁,hd,keep,fn⟩:= h.algNumsEqConj hE hI
  have hSmEqSmul:StabFix (pairV E (smSz I₁)) (g • u):= (hu.smul g).mono fn
  have hInfLeRight:StabFix (pairV Z (smSz I₁)) (g • u) :=
    hSmEqSmul.mono fun _ _ e => Prod.ext (hE _ _ (congrArg Prod.fst e :)) (congrArg Prod.snd e :)
  refine smul_left_cancel g ?_
  rw [loc3,loc3,keep,ILeSqLe.locEqZ hE keep, ← projMatE hd hI (ILeSqLe.dependsSz I₁) hInfLeRight,
    projMatE hd (ILeSqLe.dependsOn6 hE hI) (ILeSqLe.dependsSz I₁) hSmEqSmul]
/-- 按定义得stabProj Z u=polyIff u -/
theorem polyIff4 {Z:MSS → Γ} {Z':MSS → Δ} (h:Indep Z Z') {u:X} (hu:StabFix Z' u):stabProj Z u = polyIff u :=
  (mvPNeEval (ILeSqLe.usedGt h) (fun _ _ _ => rfl) hu).trans (polyIffE2 () u)
/-- 将proj值化为stabProj Z u -/
theorem projLoc {I I₀:Finset MAI} (hd:Disjoint I I₀) {Z:MSS → Γ} (hZImpl:DependsOn Z (I:Set MAI)) {u:X}
    (hu:RenamingDisjoint I u) :
    proj {y:X | ∀ (g:MixRen) (I':Finset MAI),moveVar g Z = Z → Renaming g.1 I' → Disjoint I' I₀ → g • y = y} u =
      stabProj Z u:= by
  have midNumbers:ILeSqLe.IRenaming (fun g _ => moveVar g Z = Z) I:= fun σ g S _ _ hσ hS _ hg => by
    have keep:= Renaming.zId2 hσ hS.symm hZImpl
    change moveVar σ⁻¹ (moveVar g (moveVar σ Z)) = Z
    rw [keep,show moveVar g Z = moveVar σ Z from hg.trans keep.symm,ILeSqLe.eIdL]
  refine (ILeSqLe.proj10 valEqZero4 midNumbers hu hd.symm).trans (congrArg (proj · u) (Set.ext fun y => ?_))
  exact ⟨fun hy g hg => g.2.elim fun I' hI' => hy g I' hg hI' (Finset.disjoint_empty_right I'),
    fun hy g _ hg _ _ => hy g hg⟩
/-- 用radius u^2/N控制幂 -/
theorem distLePow17 {I I₁ σ J} (h:DepH I I₁ σ J) {u:X} (hu:RenamingDisjoint (I ∪ I₁) u) {N:ℕ} (hN:0 < N) :
    dist (spanList (fun i => σ i • u) N) (projMat I u)^2 ≤ radius u^2/N :=
  distLePow39 (h.mat15 hu) (fun i => (distHgEq (σ i) u).le) hN
/-- 要求SmRight含keep及move -/
structure SmRight (Z:MSS → Γ) (arRoth:ℕ → MSS → Δ) (g:ℕ → MixRen):Prop where
  keep: ∀ i,moveVar (g i) Z = Z
  move: ∀ i,moveVar (g i) (arRoth 0) = arRoth i
  ind: ∀ i,Indep (arRoth i) (pairV Z fun ω (l:Fin i) => arRoth l ω)
/-- 由loc12推得distLeTendsto -/
theorem distLeTendsto {Z:MSS → Γ} {arRoth:ℕ → MSS → Δ} {g} (h:SmRight Z arRoth g) {u:X} (hu:StabFix (pairV Z (arRoth 0)) u) :
    (∀ N:ℕ,0 < N → dist (spanList (fun i => g i • u) N) (stabProj Z u)^2 ≤ radius u^2/N) ∧
    Tendsto (grpOver fun i => g i • u) atTop (𝓝 (stabProj Z u)):= by
  have mat15:ILeSqLe.OrderDualH (fun i => g i • u) (stabProj Z u):= fun N i => by
    have fix: ∀ j,StabFix (pairV Z (arRoth j)) (g j • u):= fun j => by
      simpa only [ILeSqLe.loc12,h.keep,h.move] using hu.smul (g j)
    have fn:DetBy Z (ILeSqLe.elimInr4 Z arRoth i (N+1)):= fun _ _ e => congrArg Prod.fst e
    refine ⟨_,mulFixPoints2 (ILeSqLe.elimInr4 Z arRoth i (N+1)),(smMatCl _).1.smul,
      fun j hj hji => (fix j).mono (ILeSqLe.elimInr34 (Nat.lt_succ_of_le hj) hji), ?_⟩
    refine (mvPNeEval (ILeSqLe.locMono (ILeSqLe.indepInr h.ind i (N+1)) fn) fn (fix i)).trans ?_
    exact proj18 (mulFixPoints2 Z) (fun _ hy => hy _ (h.keep i)) u
  exact ⟨fun N hN => distLePow39 mat15 (fun i => (distHgEq (g i) u).le) hN,
    mat15.tendstoGtRange fun i => (distHgEq (g i) u).le⟩
/-- 用radius u^2/N控制基数 -/
theorem distLePow16 (S:Subgroup MixRen) [Fintype S] (u:X) {N:ℕ} (hN:0 < N) :
    (∑ g:Fin N → S,dist (spanList (fun i => if h:i < N then (g ⟨i,h⟩).1 • u else u) N)
      (proj {y:X | ∀ s ∈ S,s • y = y} u)^2)/(Fintype.card S:ℝ)^N ≤ radius u^2/N:= by
  obtain ⟨n,rfl⟩:= Nat.exists_eq_succ_of_ne_zero hN.ne'
  have:IsIsometricSMul S X:= ⟨fun s => isometry_smul X s.1⟩
  have e:{y:X | ∀ s ∈ S,s • y = y} = MulAction.fixedPoints S X :=
    Set.ext fun y => ⟨fun h s => h s.1 s.2,fun h s hs => h ⟨s,hs⟩⟩
  have cone:= cl2 (X:= X) (S:Set MixRen)
  have opTgt:= distBd14 (cone.1.projSmul cone.2) u cone.1.zero
  simp only [add487,e]
  refine (distBd76 (G:= S) u n).trans ?_
  rw [Nat.cast_succ, ← e]
  gcongr
  exact opTgt
/-- 选取I控制距离 -/
theorem exDistProj {Z:MSS → Γ} (_hZImpl:Loc Z) (u:X) {ε:ℝ} (hε:0 < ε) (I₀:Finset MAI) :
    ∃ I ⊇ I₀, ∀ I' ⊇ I,dist (proj {y:X | ∀ g:MixRen,moveVar g Z = Z → Renaming g.1 I' → g • y = y} u) (stabProj Z u) ≤ ε:= by
  have cc: ∀ I:Finset MAI,ClNonemp {y:X | ∀ g:MixRen,moveVar g Z = Z → Renaming g.1 I → g • y = y}:= fun I => by
    have cone:= cl2 (X:= X) {g | moveVar g Z = Z ∧ Renaming g.1 I}
    simpa only [Set.mem_ofPred_eq,and_imp] using cone.1.projSmul cone.2
  have e: ⋂ I:Finset MAI,{y:X | ∀ g:MixRen,moveVar g Z = Z → Renaming g.1 I → g • y = y} = {y | StabFix Z y} :=
    Set.ext fun y => Set.mem_iInter.trans ⟨fun h g hg => g.2.elim fun I hI => h I g hg hI,fun h _ g hg _ => h g hg⟩
  have lim:= tendstoGtProj cc (fun _ _ hI _ hy g hg hr => hy g hg (hr.mono hI)) (e ▸ (mulFixPoints2 Z).ne) u
  rw [e] at lim
  obtain ⟨I,hI⟩:= eventually_atTop.1 (Metric.tendsto_nhds.1 lim ε hε)
  exact ⟨I ∪ I₀,Finset.subset_union_right,fun I' hI' => (hI I' (Finset.subset_union_left.trans hI')).le⟩
end G
end APF.ResGeo
end
end

/- P.M79179 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
/-- 要求IsDense含dense等字段 -/
class GsGeo.IsDense {K:Type} [Field K] (W:GsGeo K):Prop where
  dense: ∀ (ι:Type) [Fintype ι],W.M.genCl W.stepSubsps ι = Set.univ
  exists_ne_zero_ne_one: ∃ α:K,α ≠ 0 ∧ α ≠ 1
namespace ResGeo
variable {K:Type} [Field K] (W:GsGeo K) {Γ Δ:Type}
/-- 推出g•c•y=c•g•y -/
theorem sClassGe: ∀ (g:MixRen) (c:ℝ≥0) (y:W.M.F),g • c • y = c • g • y:= W.sgAbsEq
/-- 为MixRen给出SMulCommClass -/
instance:SMulCommClass MixRen ℝ≥0 W.M.F:= ⟨sClassGe W⟩
/-- 由W.F构造entF -/
def entF (Z:MSS → Γ):W.M.F:= W.F (PathP.F (Setoid.ker Z))
/-- 由W.F构造negFil -/
def negFil (I:Finset MAI):W.M.F:= W.F (PathP.negStep ⊤ I)
/-- 取值为W.F (PathP.F B.exHt) -/
def InrD.top (B:InrD):W.M.F:= W.F (PathP.F B.exHt)
/-- 取exAlgClos为B.g•negFil W B.I -/
def InrD.exAlgClos (B:InrD):W.M.F:= B.g • negFil W B.I
/-- 要求y.step t属于W.M.genCl -/
def StepSub (y:W.M.F):Prop:= ∀ t,y.step t ∈ W.M.genCl W.stepSubsps Unit
/-- 用条件集定义sub66 -/
def sub66 (I:Finset MAI):Set (W.M.Sub Unit):= {U | ∃ I',Disjoint I I' ∧ U ∈ stepSubspsOn PathP.FSF W.F I'}
/-- 要求S∈W.M.genCl (sub66 W I) ι -/
def StepIntg2 (I:Finset MAI) {ι:Type} [Fintype ι] (S:W.M.Sub ι):Prop:= S ∈ W.M.genCl (sub66 W I) ι
/-- 要求StepIntg2 W I (y.step t) -/
def StepIntg (I:Finset MAI) (y:W.M.F):Prop:= ∀ t,StepIntg2 W I (y.step t)
/-- 要求StepIntg W B.I (B.g⁻¹•y) -/
def InrD.saMvP (B:InrD) (y:W.M.F):Prop:= StepIntg W B.I (B.g⁻¹ • y)
/-- 要求渐近几何中积可积 -/
def IntgFac {L:Type} [CRL L] (x:L2F L):Prop:= ∀ k:ℕ,Integrable (fun t:ℝ => t^(2*k)) x.rankMes ∧
  ∫ t,t^(2*k) ∂x.rankMes ≤ (Nat.doubleFactorial (2*k-1):ℝ)*radius x^(2*k)
end ResGeo
end APF
end
end

/- P.M39748 -/
section
open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo.CastNonneg
open RMA CAT0
variable {X:Type} [MetricSpace X] [RMA X] [CAT0 X]
/-- 1/2:ℝ属于Set.Icc -/
private theorem mulReal:(1/2:ℝ) ∈ Set.Icc (0:ℝ) 1:= by norm_num
/-- 改写证mid与box换序 -/
theorem mid9 {V u u':X} (h:cPair V (APF.RMA.box u u') = cPair V u+cPair V u') :
    mid (APF.RMA.box u V) (APF.RMA.box u' V) = (APF.RMA.box (mid u u') V):= by
  refine (pId mulReal ?_ ?_).symm
  · rw [dist54 h, ← dist13 u u' mulReal]
    exact (distBd u V (mid u u') V).trans_eq (by rw [dist_self,add_zero,mid])
  · rw [dist54 h, ← dist16 u u' mulReal]
    exact (distBd (mid u u') V u' V).trans_eq (by rw [dist_self,add_zero,mid])
omit [RMA X] in
/-- 推出mid a c=mid (mid a b) (mid d c) -/
theorem mid12 {a b c d:X} (h₁:dist c b ≤ dist (mid a b) (mid d c))
    (h₂:dist a d ≤ dist (mid a b) (mid d c)):mid a c = mid (mid a b) (mid d c):= by
  refine pId mulReal ?_ ?_
  · have:= distgeodesicle a b a c mulReal
    rw [dist_self,dist_comm b c] at this
    change dist (geodesicPt a b (1/2)) (geodesicPt a c (1/2)) ≤ _
    linarith
  · have:= distgeodesicle a c d c mulReal
    rw [dist_self] at this
    change dist (geodesicPt a c (1/2)) (geodesicPt d c (1/2)) ≤ _
    linarith
omit [RMA X] in
/-- 用和控制乘2的积 -/
theorem distBd161 {a b c d:X} {β:ℝ} (h₀:dist (mid a b) (mid d c) = β) (h₁:dist c b = β)
    (h₂:dist a d = β):2*(dist a b^2+β^2) ≤ dist a c^2+dist b d^2:= by
  have ac:mid a c = mid (mid a b) (mid d c):= mid12 (h₁.trans h₀.symm).le (h₂.trans h₀.symm).le
  have valLePow:mid b d = mid (mid a b) (mid d c):= by
    rw [mid2 a b,mid2 d c] at h₀ ⊢
    exact mid12 ((dist_comm _ _).trans (h₂.trans h₀.symm)).le ((dist_comm _ _).trans (h₁.trans h₀.symm)).le
  have cn:= distBd20 a b (mid (mid a b) (mid d c))
  have e₀:dist (mid (mid a b) (mid d c)) (mid a b) = 1/2*β:= by
    rw [dist_comm, ← h₀]; exact dist13 _ _ mulReal
  have e₁:dist (mid (mid a b) (mid d c)) a = 1/2*dist a c:= by
    rw [dist_comm, ← ac]; exact dist13 _ _ mulReal
  have e₂:dist (mid (mid a b) (mid d c)) b = 1/2*dist b d:= by
    rw [dist_comm, ← valLePow]; exact dist13 _ _ mulReal
  rw [e₀,e₁,e₂] at cn
  linarith
/-- 用cPair控制和 -/
theorem matBd24 (x y x' y':X):cPair x x'+cPair x y'+(cPair y x'+cPair y y') ≤ cPair (APF.RMA.box x y) (APF.RMA.box x' y'):= by
  have h:= matBd (APF.RMA.box x' y') x y
  rw [matE _ x,matE _ y,matE _ (APF.RMA.box x y)] at h
  linarith [matBd x x' y',matBd y x' y']
section Prod
variable {𝒦 set5:Set X} (span19:BoxSum 𝒦) (mid3:BoxSum set5) (h: ∀ x ∈ 𝒦, ∀ y ∈ set5,cPair x y = 0)
include h in
/-- 把幂化为和 -/
theorem pow122 {x y:X} (hx:x ∈ 𝒦) (hy:y ∈ set5):radius (APF.RMA.box x y)^2 = radius x^2+radius y^2:= by
  rw [powEqMat,h x hx y hy,mul_zero,add_zero]
include h in
/-- 把距离界分成两段 -/
theorem distBd191 {x x' y y':X} (hx:x ∈ 𝒦) (hx':x' ∈ 𝒦) (hy:y ∈ set5) (hy':y' ∈ set5) :
    dist (APF.RMA.box x y) (APF.RMA.box x' y')^2 ≤ dist x x'^2+dist y y'^2:= by
  have:= matBd24 x y x' y'
  rw [h x hx y' hy',matE y x',h x' hx' y hy] at this
  rw [intIoi,intIoi x,intIoi y,pow122 h hx hy,pow122 h hx' hy']
  linarith
include mid3 h in
/-- 将dist值化为dist y y' -/
theorem dist138 {x y y':X} (hx:x ∈ 𝒦) (hy:y ∈ set5) (hy':y' ∈ set5) :
    dist (APF.RMA.box x y) (APF.RMA.box x y') = dist y y':= by
  rw [boxMidEqL x,boxMidEqL x]
  exact dist54 (by rw [h x hx _ (mid3.box y hy y' hy'),h x hx y hy,h x hx y' hy',add_zero])
include span19 mid3 h
/-- 线性组合，把幂化为和 -/
theorem dist69 {x x' y y':X} (hx:x ∈ 𝒦) (hx':x' ∈ 𝒦) (hy:y ∈ set5) (hy':y' ∈ set5) :
    dist (APF.RMA.box x y) (APF.RMA.box x' y')^2 = dist x x'^2+dist y y'^2:= by
  have add: ∀ z ∈ set5,cPair z (APF.RMA.box x x') = cPair z x+cPair z x':= fun z hz => by
    rw [matE z,matE z,matE z,h _ (span19.box x hx x' hx') z hz,h x hx z hz,h x' hx' z hz,add_zero]
  have mem:mid x x' ∈ 𝒦:= by rw [midId]; exact span19.smul _ _ (span19.box x hx x' hx')
  have low:= distBd161 (a:= (APF.RMA.box x y)) (b:= (APF.RMA.box x' y)) (c:= (APF.RMA.box x' y')) (d:= (APF.RMA.box x y')) (β:= dist y y')
    (by rw [mid9 (add y hy),mid9 (add y' hy'),dist138 mid3 h mem hy hy'])
    (by rw [dist138 mid3 h hx' hy' hy,dist_comm]) (dist138 mid3 h hx hy hy')
  rw [dist54 (add y hy)] at low
  have up:= distBd191 h hx' hx hy hy'
  rw [dist_comm x' x] at up
  linarith [distBd191 h hx hx' hy hy']
/-- 改写证配对将box分解为和 -/
theorem mat301 {x x' y y':X} (hx:x ∈ 𝒦) (hx':x' ∈ 𝒦) (hy:y ∈ set5) (hy':y' ∈ set5) :
    cPair (APF.RMA.box x y) (APF.RMA.box x' y') = cPair x x'+cPair y y':= by
  rw [cPair,dist69 span19 mid3 h hx hx' hy hy',pow122 h hx hy,pow122 h hx' hy',cPair,cPair]
  ring
/-- 把box嵌套改为右结合 -/
theorem boxHxEq {x x' y y':X} (hx:x ∈ 𝒦) (hx':x' ∈ 𝒦) (hy:y ∈ set5) (hy':y' ∈ set5) :
    (APF.RMA.box (APF.RMA.box x y) (APF.RMA.box x' y')) = (APF.RMA.box (APF.RMA.box x x') (APF.RMA.box y y')):= by
  have hxx:= span19.box x hx x' hx'
  have hyyAux:= mid3.box y hy y' hy'
  have sq:radius (APF.RMA.box (APF.RMA.box x y) (APF.RMA.box x' y'))^2 = radius (APF.RMA.box (APF.RMA.box x x') (APF.RMA.box y y'))^2:= by
    rw [pow122 h hxx hyyAux,powEqMat,powEqMat x x',powEqMat y y',pow122 h hx hy,
      pow122 h hx' hy',mat301 span19 mid3 h hx hx' hy hy']
    ring
  refine (wId ((sq_eq_sq₀ (valNN _) (valNN _)).1 sq).ge ?_).symm
  rw [sq,mat301 span19 mid3 h hxx hx hyyAux hy,mat301 span19 mid3 h hxx hx' hyyAux hy',pow122 h hxx hyyAux,
    powEqMat x x',powEqMat y y']
  have h₁:= matBd x x x'
  have h₂:= matBd x' x x'
  have h₃:= matBd y y y'
  have h₄:= matBd y' y y'
  rw [matEqPow,matE _ (APF.RMA.box _ _)] at h₁ h₂ h₃ h₄
  linarith [matE x x',matE y y']
end Prod
end APF.ResGeo.CastNonneg
end
end

/- P.M94857 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA
variable {X:Type} [MetricSpace X] [RMA X] [CAT0 X] {σ:Type} {s:Finset σ} {u v:σ → X}
/-- 化简得boxSum ∅ u=0 -/
@[simp] theorem spanEqZero (u:σ → X):boxSum ∅ u = 0:= by simp [boxSum]
/-- 将boxSum值化为u a -/
@[simp] theorem span8 (a:σ) (u:σ → X):boxSum {a} u = u a:= by simp [boxSum]
/-- 改写得boxSum s u=boxSum s v -/
theorem spanE (h: ∀ i ∈ s,u i = v i):boxSum s u = boxSum s v:= by
  rw [boxSum,boxSum,List.map_congr_left fun i hi => h i (Finset.mem_toList.1 hi)]
/-- 核对c•boxSum s u与数乘相等 -/
theorem span3 (c:ℝ≥0) (s:Finset σ) (u:σ → X):c • boxSum s u = boxSum s fun i => c • u i:= by
  unfold boxSum
  induction s.toList with
  | nil => exact RMA.valEqZero10 c
  | cons a l ih => rw [List.map_cons,List.foldr_cons,boxE,ih,List.map_cons,List.foldr_cons]
/-- 改写得boxSum s u=0 -/
theorem spanEqZero3 (h: ∀ i ∈ s,u i = 0):boxSum s u = 0:= by
  rw [spanE (v:= fun i => (0:ℝ≥0) • u i) fun i hi => by rw [h i hi,RMA.valEqZero10], ← span3,
    RMA.valEqZero3]
end APF.ResGeo
namespace APF.RMA.SmulInfixl
open ResGeo
variable {X:Type} [MetricSpace X] [RMA X] [CAT0 X] {σ:Type} {s:Finset σ} {u v:σ → X} {𝒦:Set X}
  (h:SmulInfixl 𝒦)
include h
/-- 素幂滤过中有BoxSum 𝒦 -/
theorem coneGen:BoxSum 𝒦:= ⟨h.zero,h.smul,h.box⟩
/-- 推出boxSum s u∈𝒦 -/
theorem spanMemL (hu: ∀ i ∈ s,u i ∈ 𝒦):boxSum s u ∈ 𝒦:= h.coneGen.spanA hu
/-- 素幂滤过中有SmulInfixl set5 -/
theorem elimCone {set5:Set X} (h':BoxSum set5) (sub:set5 ⊆ 𝒦):SmulInfixl set5 :=
  ⟨h'.zero,h'.smul,h'.box,fun x hx y hy z hz => h.add x (sub hx) y (sub hy) z (sub hz)⟩
omit h in
/-- 改写证环化简得x=y -/
theorem ext (_h:SmulInfixl 𝒦) {x y:X} (hx:x ∈ 𝒦) (hy:y ∈ 𝒦) (e: ∀ z ∈ 𝒦,cPair z x = cPair z y):x = y:= by
  refine dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 ?_)
  rw [intIoi, ← matEqPow, ← matEqPow, ← e y hy,e x hx,matE y x]
  ring
/-- 对s归纳，把配对展开为求和 -/
theorem matBd2 {z:X} (hz:z ∈ 𝒦) (hu: ∀ i ∈ s,u i ∈ 𝒦):cPair z (boxSum s u) = ∑ i ∈ s,cPair z (u i):= by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hs: ∀ i ∈ s,u i ∈ 𝒦:= fun i hi => hu i (Finset.mem_insert_of_mem hi)
    rw [span4 h ha hu,h.add _ (hu a (Finset.mem_insert_self a s)) _ (h.spanMemL hs) z hz,ih hs,
      Finset.sum_insert ha]
/-- 用外延性证boxSum与box换序 -/
theorem span5 (hu: ∀ i ∈ s,u i ∈ 𝒦) (hvAux: ∀ i ∈ s,v i ∈ 𝒦) :
    boxSum s (fun i => (APF.RMA.box (u i) (v i))) = (APF.RMA.box (boxSum s u) (boxSum s v)):= by
  have huv: ∀ i ∈ s,(APF.RMA.box (u i) (v i)) ∈ 𝒦:= fun i hi => h.box _ (hu i hi) _ (hvAux i hi)
  refine h.ext (h.spanMemL huv) (h.box _ (h.spanMemL hu) _ (h.spanMemL hvAux)) fun z hz => ?_
  rw [h.add _ (h.spanMemL hu) _ (h.spanMemL hvAux) z hz,h.matBd2 hz huv,h.matBd2 hz hu,h.matBd2 hz hvAux,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i hi => h.add _ (hu i hi) _ (hvAux i hi) z hz
/-- 用外延性得boxSum s u=u a -/
theorem span9 {a:σ} (ha:a ∈ s) (hu:u a ∈ 𝒦) (h0: ∀ i ∈ s,i ≠ a → u i = 0):boxSum s u = u a:= by
  have mem: ∀ i ∈ s,u i ∈ 𝒦:= fun i hi => (eq_or_ne i a).elim (· ▸ hu) fun e => h0 i hi e ▸ h.zero
  refine h.ext (h.spanMemL mem) hu fun z hz => ?_
  rw [h.matBd2 hz mem,Finset.sum_eq_single_of_mem a ha fun i hi e => by rw [h0 i hi e,matEqZero]]
/-- 逐项核对boxSum的等式 -/
theorem span15 {τ:Type} [Fintype σ] [Fintype τ] {w:σ × τ → X} (hw: ∀ q,w q ∈ 𝒦) :
    boxSum Finset.univ w = boxSum Finset.univ fun a => boxSum Finset.univ fun b => w (a,b):= by
  have inner: ∀ a,(boxSum Finset.univ fun b => w (a,b)) ∈ 𝒦:= fun a => h.spanMemL fun b _ => hw _
  refine h.ext (h.spanMemL fun q _ => hw q) (h.spanMemL fun a _ => inner a) fun z hz => ?_
  rw [h.matBd2 hz fun q _ => hw q,h.matBd2 hz fun a _ => inner a,Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun a _ => (h.matBd2 hz fun b _ => hw _).symm
/-- 用外延性核对boxSum的等式 -/
theorem span38 {n:ℕ} {w:ℕ → X} (hw: ∀ i < n,w i ∈ 𝒦) :
    boxSum (Finset.range n) w = boxSum Finset.univ fun i:Fin n => w i:= by
  have hr: ∀ i ∈ Finset.range n,w i ∈ 𝒦:= fun i hi => hw i (Finset.mem_range.1 hi)
  refine h.ext (h.spanMemL hr) (h.spanMemL fun i _ => hw i i.2) fun z hz => ?_
  rw [h.matBd2 hz hr,h.matBd2 hz fun (i:Fin n) _ => hw i i.2,Finset.sum_range]
/-- 改写证u换成u∘i不改变boxSum -/
theorem spanE19 {τ:Type} [Fintype σ] [Fintype τ] (i:τ ↪ σ) (hu: ∀ a,u a ∈ 𝒦)
    (h0: ∀ a ∉ Set.range i,u a = 0):boxSum Finset.univ u = boxSum Finset.univ (u ∘ i):= by
  refine h.ext (h.spanMemL fun a _ => hu a) (h.spanMemL fun b _ => hu _) fun z hz => ?_
  rw [h.matBd2 hz fun a _ => hu a,h.matBd2 (u:= u ∘ i) hz fun b _ => hu _]
  exact (Fintype.sum_of_injective i i.injective _ _ (fun a ha => by rw [h0 a ha,matEqZero]) fun _ => rfl).symm
/-- 把box嵌套改为右结合 -/
theorem elimBoxEq2 {a b c d:X} (ha:a ∈ 𝒦) (hb:b ∈ 𝒦) (hc:c ∈ 𝒦) (hd:d ∈ 𝒦) :
    (APF.RMA.box (APF.RMA.box a b) (APF.RMA.box c d)) = (APF.RMA.box (APF.RMA.box a c) (APF.RMA.box b d)):= by
  have hab:= h.box a ha b hb
  have hcd:= h.box c hc d hd
  have hac:= h.box a ha c hc
  have hbdAux:= h.box b hb d hd
  refine h.ext (h.box _ hab _ hcd) (h.box _ hac _ hbdAux) fun z hz => ?_
  rw [h.add _ hab _ hcd z hz,h.add _ hac _ hbdAux z hz,h.add a ha b hb z hz,h.add c hc d hd z hz,
    h.add a ha c hc z hz,h.add b hb d hd z hz]
  ring
/-- 把boxSum化为APF.RMA.box -/
theorem span6 [Fintype σ] [DecidableEq σ] {a b:σ} (hab:a ≠ b) (hu: ∀ i,u i ∈ 𝒦) :
    boxSum Finset.univ u = (APF.RMA.box (APF.RMA.box (u a) (u b)) (boxSum ((Finset.univ.erase a).erase b) u)):= by
  have hb:b ∈ Finset.univ.erase a:= by simp [hab.symm]
  rw [h.elimA (hu a) (hu b) (h.spanMemL fun i _ => hu i),
    ← span4 h (Finset.notMem_erase b _) fun i _ => hu i,Finset.insert_erase hb,
    ← span4 h (Finset.notMem_erase a _) fun i _ => hu i,Finset.insert_erase (Finset.mem_univ a)]
end APF.RMA.SmulInfixl
end
end

/- P.M72247 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA CAT0
variable {X:Type} [MetricSpace X] [RMA X] [CAT0 X] {P:Set X} {x y z u u':X} {φ ψ:X → ℝ}
omit [CAT0 X] in
/-- 改写证环化简得x=y -/
theorem xEqY60 (hx:x ∈ P) (hy:y ∈ P) (h: ∀ z ∈ P,cPair z x = cPair z y):x = y:= by
  refine dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 ?_)
  rw [intIoi, ← matEqPow, ← matEqPow,h x hx, ← h y hy,matE y x]
  ring
/-- 对l归纳证求和保持r -/
theorem spanMem4 {σ A:Type} [AddCommMonoid A] {r:X → A → Prop} (zero:r 0 0)
    (add: ∀ x a y b,r x a → r y b → r (APF.RMA.box x y) (a+b)) {s:Finset σ} {u:σ → X} {c:σ → A}
    (h: ∀ i ∈ s,r (u i) (c i)):r (boxSum s u) (∑ i ∈ s,c i):= by
  have list: ∀ l:List σ,(∀ i ∈ l,r (u i) (c i)) → r ((l.map u).foldr APF.RMA.box 0) (l.map c).sum:= by
    intro l
    induction l with
    | nil => exact fun _ => zero
    | cons a l ih =>
      exact fun hl => add _ _ _ _ (hl a List.mem_cons_self) (ih fun i hi => hl i (List.mem_cons_of_mem a hi))
  rw [← Finset.sum_map_toList]
  exact list _ fun i hi => h i (Finset.mem_toList.1 hi)
/-- 清分母证f与grpOver换序 -/
theorem grpOver6 {Y:Type} [MetricSpace Y] [RMA Y] [CAT0 Y] {K:Set X} (hK:ClNonemp K) {f:X → Y}
    (hf: ∀ x ∈ K, ∀ y ∈ K,dist (f x) (f y) = dist x y) {u:ℕ → X} (hu: ∀ i,u i ∈ K) (N:ℕ) :
    f (grpOver u N) = grpOver (fun i => f (u i)) N:= by
  have:= hK.iccI
  have:Nonempty K:= hK.ne.to_subtype
  have h0: ∀ i ∈ Finset.range (N+1),(0:ℝ) ≤ 1/(N+1:ℝ):= fun _ _ => by positivity
  have h1: ∑ _i ∈ Finset.range (N+1),1/(N+1:ℝ) = 1:= by
    rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    push_cast
    field_simp
  have iso:Isometry fun x:K => f x:= Isometry.of_dist_eq fun x y => hf x x.2 y y.2
  have e₁:= kRangeGt _ _ (fun i => (⟨u i,hu i⟩:K)) h0 h1 isometry_subtype_coe
  have e₂:= kRangeGt _ _ (fun i => (⟨u i,hu i⟩:K)) h0 h1 iso
  rw [grpOver,grpOver, ← e₂,e₁]
/-- 要求CharZero2含mem及lowE -/
structure CharZero2 (P:Set X) (x:X) (φ:X → ℝ):Prop where
  mem:x ∈ P
  lowE: ∀ z ∈ P,cPair z x = φ z
  topA: ∃ x' ∈ P, ∀ z ∈ P,cPair z x' = -φ z
namespace CharZero2
/-- 选取x满足RMA.BindD -/
theorem lamEqRk (h:CharZero2 P x φ): ∃ x',(APF.RMA.box x x') = 0 ∧ ∀ z ∈ P,RMA.BindD x x' z:= by
  obtain ⟨x',hx',e⟩:= h.topA
  have cross:cPair x x' = -radius x^2:= by rw [e x h.mem, ← h.lowE x h.mem,matEqPow]
  have sq:radius x'^2 = radius x^2:= by
    rw [← matEqPow,e x' hx', ← h.lowE x' hx',matE,cross,neg_neg]
  exact ⟨x',valEqZero68 ((sq_eq_sq₀ (valNN _) (valNN _)).1 sq) cross.le,
    fun z hz => by rw [RMA.BindD,h.lowE z hz,e z hz,add_neg_cancel]⟩
omit [CAT0 X] in
/-- 构造CharZero2所需见证 -/
theorem matGt52 {n n':X} (hn:n ∈ P) (hn':n' ∈ P) (h: ∀ z ∈ P,RMA.BindD n n' z) :
    CharZero2 P n fun z => cPair z n :=
  ⟨hn,fun _ _ => rfl,n',hn',fun z hz => eq_neg_of_add_eq_zero_right (h z hz)⟩
omit [CAT0 X] in
/-- 验证差满足CharZero2 -/
theorem matGt55 {n n':X} (hn:n ∈ P) (hn':n' ∈ P) (h: ∀ z ∈ P,RMA.BindD n n' z) :
    CharZero2 P n' fun z => -cPair z n :=
  ⟨hn',fun z hz => eq_neg_of_add_eq_zero_right (h z hz),n,hn,fun _ _ => (neg_neg _).symm⟩
omit [CAT0 X] in
/-- 改写得CharZero2 P x ψ -/
theorem congr (h:CharZero2 P x φ) (e: ∀ z ∈ P,φ z = ψ z):CharZero2 P x ψ :=
  ⟨h.mem,fun z hz => (h.lowE z hz).trans (e z hz),
    h.topA.imp fun _ hx' => ⟨hx'.1,fun z hz => by rw [hx'.2 z hz,e z hz]⟩⟩
omit [CAT0 X] in
/-- 改写得x=y -/
theorem isomorphicA (h:CharZero2 P x φ) (h':CharZero2 P y ψ) (e: ∀ z ∈ P,φ z = ψ z):x = y :=
  xEqY60 h.mem h'.mem fun z hz => by rw [h.lowE z hz,h'.lowE z hz,e z hz]
/-- 配对将box分解为和 -/
theorem matBd (h:CharZero2 P x φ) (hu:u ∈ P) (hz:z ∈ P):cPair z (APF.RMA.box u x) = cPair z u+cPair z x :=
  let ⟨_,o,k⟩:= h.lamEqRk
  RMA.BindD.matBd o (k u hu) (k z hz)
/-- 把box嵌套改为右结合 -/
theorem elimA (h:CharZero2 P x φ) (hu:u ∈ P) (hu':u' ∈ P):(APF.RMA.box (APF.RMA.box u u') x) = (APF.RMA.box u (APF.RMA.box u' x)) :=
  let ⟨_,o,k⟩:= h.lamEqRk
  RMA.BindD.elimA o (k u hu) (k u' hu')
/-- box与grpOver换序 -/
theorem grpOver13 (h:CharZero2 P x φ) {v:ℕ → X} (hvAux: ∀ i,v i ∈ P) (N:ℕ) :
    (APF.RMA.box (grpOver v N) x) = grpOver (fun i => (APF.RMA.box (v i) x)) N :=
  let ⟨_,o,k⟩:= h.lamEqRk
  grpOver6 (f:= (fun t => APF.RMA.box t x)) (clProj o) (fun _ ha _ hb => RMA.BindD.distBd o ha hb) (fun i => k _ (hvAux i)) N
variable (hP:BoxSum P)
include hP
/-- 构造CharZero2所需见证 -/
theorem aevalIff:CharZero2 P 0 fun _ => 0 :=
  ⟨hP.zero,fun z _ => matEqZero z,0,hP.zero,fun z _ => by rw [matEqZero,neg_zero]⟩
/-- 改写证CharZero2对积的封闭性 -/
theorem smul (h:CharZero2 P x φ) (c:ℝ≥0):CharZero2 P (c • x) fun z => c*φ z:= by
  obtain ⟨x',hx',e⟩:= h.topA
  exact ⟨hP.smul c x h.mem,fun z hz => by rw [matE2,h.lowE z hz],c • x',hP.smul c x' hx',
    fun z hz => by rw [matE2,e z hz,mul_neg]⟩
/-- 改写证CharZero2对和的封闭性 -/
theorem box (h:CharZero2 P x φ) (h':CharZero2 P y ψ):CharZero2 P (APF.RMA.box x y) fun z => φ z+ψ z:= by
  obtain ⟨x',hx',e⟩:= h.topA
  obtain ⟨y',hy',e'⟩:= h'.topA
  have nBound_8:CharZero2 P y' fun z => -ψ z :=
    ⟨hy',e',y,h'.mem,fun z hz => by rw [h'.lowE z hz,neg_neg]⟩
  exact ⟨hP.box x h.mem y h'.mem,fun z hz => by rw [h'.matBd h.mem hz,h.lowE z hz,h'.lowE z hz],
    (APF.RMA.box x' y'),hP.box x' hx' y' hy',fun z hz => by rw [nBound_8.matBd hx' hz,e z hz,e' z hz,neg_add]⟩
/-- 由同余性证求和保持CharZero2 -/
theorem spanA {σ:Type} {s:Finset σ} {v:σ → X} {χ:σ → X → ℝ} (h: ∀ i ∈ s,CharZero2 P (v i) (χ i)) :
    CharZero2 P (boxSum s v) fun z => ∑ i ∈ s,χ i z :=
  (spanMem4 (r:= CharZero2 P) (aevalIff hP) (fun _ _ _ _ => box hP) h).congr fun z _ => Finset.sum_apply z s χ
/-- 验证积满足CharZero2 -/
theorem subMemL {n n':X} (hn:n ∈ P) (hn':n' ∈ P) (h: ∀ z ∈ P,RMA.BindD n n' z) (α:ℝ) :
    CharZero2 P (subMemL n n' α) fun z => α*cPair z n:= by
  refine (((matGt52 hn hn' h).smul hP _).box hP ((matGt55 hn hn' h).smul hP _)).congr fun z _ => ?_
  rw [Real.coe_toNNReal',Real.coe_toNNReal',mul_neg, ← sub_eq_add_neg, ← sub_mul,max_zero_sub_max_neg_zero_eq_self]
/-- 把box嵌套改为右结合 -/
theorem shiftElimEq (h:CharZero2 P x φ) (h':CharZero2 P y ψ) (hu:u ∈ P) (hu':u' ∈ P) :
    (APF.RMA.box (APF.RMA.box u x) (APF.RMA.box u' y)) = (APF.RMA.box (APF.RMA.box u u') (APF.RMA.box x y)):= by
  rw [← h'.elimA (hP.box u hu x h.mem) hu',boxMidEqL (APF.RMA.box u x) u', ← h.elimA hu' hu,boxMidEqL u' u,
    h'.elimA (hP.box u hu u' hu') h.mem]
end CharZero2
end APF.ResGeo
end
end

/- P.M19421 -/
section
open Finsupp
noncomputable section
namespace APF.ResGeo.SymmSymm
variable {q:ℕ} (ι:ℕ ↪ ℕ)
/-- 用l=l'刻画coordIdx -/
theorem iffBoth {l l':ℕ}:coordIdx q l = coordIdx q l' ↔ l = l':= ⟨congrArg Prod.snd,congrArg _⟩
/-- 用ω刻画coordVar -/
theorem coordIff (hq:2 ≤ q) {l:ℕ} {ω ω':MSS}:coordVar q l ω = coordVar q l ω' ↔ ω (coordIdx q l) = ω' (coordIdx q l):= by
  refine ⟨fun h => Fin.ext ?_,fun h => by rw [coordVar,coordVar,h]⟩
  have lt: ∀ ω:MSS,(ω (coordIdx q l):ℕ) < q:= fun ω => (ω (coordIdx q l)).2.trans_eq (Nat.sub_add_cancel hq)
  have:= (ZMod.natCast_eq_natCast_iff' _ _ _).1 h
  rwa [Nat.mod_eq_of_lt (lt ω),Nat.mod_eq_of_lt (lt ω')] at this
variable (q) in
/-- 给出ev的取值规则 -/
def ev (ω:MSS):(ℕ →₀ ZMod q) →ₗ[ZMod q] ZMod q:= linearCombination (ZMod q) fun l => coordVar q (ι l) ω
/-- 把ev化为coordVar -/
theorem singleEqCoord (ω:MSS) (l:ℕ):ev q ι ω (single l 1) = coordVar q (ι l) ω:= by simp [ev]
/-- 逐项得ev q ι ω a=ev q ι ω' a -/
theorem evalId5L {ω ω':MSS} {a:ℕ →₀ ZMod q} (h: ∀ l ∈ a.support,ω (coordIdx q (ι l)) = ω' (coordIdx q (ι l))) :
    ev q ι ω a = ev q ι ω' a :=
  Finsupp.sum_congr fun l hl => by simp only [coordVar,h l hl]
open Classical in
/-- 按条件分段定义matEqEval2 -/
def matEqEval2 (ω:MSS) (x:ℕ → ZMod q):MSS:= fun n =>
  if h: ∃ l,coordIdx q (ι l) = n then Fin.ofNat _ (x h.choose).val else ω n
/-- 推出matEqEval2 ι ω x n=ω n -/
theorem diteEqRightNotExEq (ω:MSS) (x:ℕ → ZMod q) {n:MAI} (h: ∀ l,coordIdx q (ι l) ≠ n):matEqEval2 ι ω x n = ω n :=
  dite_eq_right (not_exists.2 h)
/-- 将coordVar值化为x l -/
theorem coord21 (hq:2 ≤ q) (ω:MSS) (x:ℕ → ZMod q) (l:ℕ):coordVar q (ι l) (matEqEval2 ι ω x) = x l:= by
  have:NeZero q:= ⟨by omega⟩
  have h: ∃ l',coordIdx q (ι l') = coordIdx q (ι l):= ⟨l,rfl⟩
  have size:CoordAlph.size (coordIdx q (ι l)) = q:= Nat.sub_add_cancel hq
  rw [coordVar,matEqEval2,dite_eq_left h,ι.injective (iffBoth.1 h.choose_spec),Fin.val_ofNat,size,ZMod.natCast_mod,
    ZMod.natCast_zmod_val]
/-- 逐点得ω=ω' -/
theorem coordIffNotExEq (hq:2 ≤ q) {ω ω':MSS} (h: ∀ l,coordVar q (ι l) ω = coordVar q (ι l) ω')
    (h': ∀ n,(∀ l,coordIdx q (ι l) ≠ n) → ω n = ω' n):ω = ω':= by
  funext n
  by_cases hn: ∃ l,coordIdx q (ι l) = n
  · obtain ⟨l,rfl⟩:= hn
    exact (coordIff hq).1 (h l)
  · exact h' n (not_exists.1 hn)
/-- 由matEqEval2构造pull -/
def pull (f:Module.End (ZMod q) (ℕ →₀ ZMod q)) (ω:MSS):MSS:= matEqEval2 ι ω fun l => ev q ι ω (f (single l 1))
/-- 用外延性核对ev的等式 -/
theorem eval57 (hq:2 ≤ q) (f:Module.End (ZMod q) (ℕ →₀ ZMod q)) (ω:MSS) (a:ℕ →₀ ZMod q) :
    ev q ι (pull ι f ω) a = ev q ι ω (f a):= by
  refine LinearMap.congr_fun (f:= ev q ι (pull ι f ω)) (g:= ev q ι ω ∘ₗ f) (lhom_ext' fun l => ?_) a
  ext
  simp [singleEqCoord,pull,coord21 ι hq]
/-- 将pull值化为ω -/
theorem pull16 (hq:2 ≤ q) (ω:MSS):pull ι (1:Module.End (ZMod q) _) ω = ω :=
  coordIffNotExEq ι hq (fun l => by rw [← singleEqCoord,eval57 ι hq,one_apply_eq_self,singleEqCoord]) fun _ => diteEqRightNotExEq ι _ _
/-- 改写核对pull的等式 -/
theorem pull18 (hq:2 ≤ q) (f f':Module.End (ZMod q) (ℕ →₀ ZMod q)) (ω:MSS) :
    pull ι (f*f') ω = pull ι f' (pull ι f ω):= by
  refine coordIffNotExEq ι hq (fun l => ?_) fun n hn => ?_
  · rw [← singleEqCoord, ← singleEqCoord,eval57 ι hq,eval57 ι hq,eval57 ι hq,mul_apply_eq_comp]
  · rw [pull,pull,pull,diteEqRightNotExEq ι _ _ hn,diteEqRightNotExEq ι _ _ hn,diteEqRightNotExEq ι _ _ hn]
/-- 由g和toFun构造arActA -/
def arActA (hq:2 ≤ q):((ℕ →₀ ZMod q) ≃ₗ[ZMod q] (ℕ →₀ ZMod q)) →* Equiv.Perm MSS where
  toFun g :=
    { toFun:= pull ι g.symm.toLinearMap
      invFun:= pull ι g.toLinearMap
      left_inv ω:= by rw [← pull18 ι hq,Module.End.mul_eq_comp,g.symm_comp]; exact pull16 ι hq ω
      right_inv ω:= by rw [← pull18 ι hq,Module.End.mul_eq_comp,g.comp_symm]; exact pull16 ι hq ω }
  map_one':= Equiv.ext (pull16 ι hq)
  map_mul' g h:= Equiv.ext (pull18 ι hq h.symm.toLinearMap g.symm.toLinearMap)
/-- 核对ev与ev q ι ω (g a)相等 -/
theorem arAct71 (hq:2 ≤ q) (g:(ℕ →₀ ZMod q) ≃ₗ[ZMod q] (ℕ →₀ ZMod q)) (ω:MSS) (a:ℕ →₀ ZMod q) :
    ev q ι ((arActA ι hq g).symm ω) a = ev q ι ω (g a):= eval57 ι hq _ ω a
/-- 推出(arActA ι hq g).symm ω n=ω n -/
theorem arAct67 (hq:2 ≤ q) (g:(ℕ →₀ ZMod q) ≃ₗ[ZMod q] (ℕ →₀ ZMod q)) (ω:MSS) {n:MAI}
    (h: ∀ l,coordIdx q (ι l) ≠ n):(arActA ι hq g).symm ω n = ω n :=
  diteEqRightNotExEq ι ω (fun l => ev q ι ω (g (single l 1))) h
/-- 用other推出Renaming -/
theorem renamingGt2 (hq:2 ≤ q) {π:Equiv.Perm MSS} {g:(ℕ →₀ ZMod q) → ℕ →₀ ZMod q}
    (fmA: ∀ ω a,ev q ι (π.symm ω) a = ev q ι ω (g a)) (other: ∀ ω n,(∀ l,coordIdx q (ι l) ≠ n) → π.symm ω n = ω n)
    {T:Finset ℕ} (signE: ∀ l ∉ T,g (single l 1) = single l 1) (opTgt: ∀ l ∈ T,(g (single l 1)).support ⊆ T) :
    Renaming π (T.image fun l => coordIdx q (ι l)):= by
  refine Renaming.fderivE (g:= π.symm) ⟨fun ω => funext fun ⟨n,hn⟩ => ?_,fun ω ω' h => funext fun ⟨n,hn⟩ => ?_⟩
  · by_cases e: ∃ l,coordIdx q (ι l) = n
    · obtain ⟨l,rfl⟩:= e
      refine (coordIff hq).1 ?_
      rw [← singleEqCoord,fmA,signE l fun hl => hn (Finset.mem_image_of_mem _ hl),singleEqCoord]
    · exact other ω n (not_exists.1 e)
  · obtain ⟨l,hl,rfl⟩:= Finset.mem_image.1 hn
    refine (coordIff hq).1 ?_
    rw [← singleEqCoord, ← singleEqCoord,fmA,fmA]
    exact evalId5L ι fun k hk => congrFun h ⟨_,Finset.mem_image_of_mem _ (opTgt l hl hk)⟩
end APF.ResGeo.SymmSymm
end
end

/- P.M99325 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace APF.RMA
variable {X:Type} [MetricSpace X] [RMA X] [CAT0 X] {S:Set (X × X)} {n n' x x' y z:X}
/-- 双向比较得BindD n n' z -/
theorem leNonpos (h:(APF.RMA.box n n') = 0) (h₁:0 ≤ cPair z n) (h₂:0 ≤ cPair z n'):BindD n n' z :=
  le_antisymm (matNonpos2 h z) (add_nonneg h₁ h₂)
/-- 推出0≤cPair z (APF.RMA.box x y) -/
theorem matNonneg5 (h₁:0 ≤ cPair z x) (h₂:0 ≤ cPair z y):0 ≤ cPair z (APF.RMA.box x y) :=
  (add_nonneg h₁ h₂).trans (matBd z x y)
/-- 要求BindD q.1 q.2 z -/
def AtTopH3 (S:Set (X × X)) (z:X):Prop:= ∀ q ∈ S,BindD q.1 q.2 z
/-- 用条件集定义AlgMap3 -/
def AlgMap3 (S:Set (X × X)):Set X :=
  {x | ∃ x',(APF.RMA.box x x') = 0 ∧ AtTopH3 S x ∧ AtTopH3 S x' ∧ ∀ z,AtTopH3 S z → BindD x x' z}
/-- 要求CommuteMvP含topA及comapBdL -/
structure CommuteMvP (S:Set (X × X)):Prop where
  topA: ∀ q ∈ S,(APF.RMA.box q.1 q.2) = 0
  comapBdL: ∀ q ∈ S,AtTopH3 S q.1 ∧ AtTopH3 S q.2
/-- 渐近几何中有AtTopH3 S x -/
theorem AlgMap3.comapBd (hx:x ∈ AlgMap3 S):AtTopH3 S x:= hx.choose_spec.2.1
/-- 改写证配对将box分解为和 -/
theorem AlgMap3.matBd (hx:x ∈ AlgMap3 S) (hy:AtTopH3 S y) (hz:AtTopH3 S z):cPair z (APF.RMA.box x y) = cPair z x+cPair z y:= by
  obtain ⟨x',o, -, -, k⟩:= hx
  rw [boxMidEqL,BindD.matBd o (k y hy) (k z hz),add_comm]
/-- 把box嵌套改为右结合 -/
theorem AlgMap3.elimA (hx:x ∈ AlgMap3 S) (hy:AtTopH3 S y) (hz:AtTopH3 S z) :
    (APF.RMA.box (APF.RMA.box x y) z) = (APF.RMA.box x (APF.RMA.box y z)):= by
  obtain ⟨x',o, -, -, k⟩:= hx
  rw [boxMidEqL x (APF.RMA.box y z),boxMidEqL y z,BindD.elimA o (k z hz) (k y hy),boxMidEqL z,boxMidEqL x y]
namespace CommuteMvP
variable (h:CommuteMvP S)
include h
/-- 渐近几何中有n∈AlgMap3 S -/
theorem zModIff (hn:(n,n') ∈ S):n ∈ AlgMap3 S :=
  ⟨n',h.topA (n,n') hn,(h.comapBdL (n,n') hn).1,(h.comapBdL (n,n') hn).2,fun _ hz => hz (n,n') hn⟩
/-- 推出AtTopH3 S (APF.RMA.box x y) -/
theorem boxTop (hx:AtTopH3 S x) (hy:AtTopH3 S y):AtTopH3 S (APF.RMA.box x y) :=
  fun q hq => BindD.box (h.topA q hq) (hx q hq) (hy q hq)
/-- 化简得SmulInfixl (AlgMap3 S) -/
theorem evalIffSmul5:SmulInfixl (AlgMap3 S) where
  zero:= ⟨0,boxEqTop 0,fun q _ => evalIff_2 _ _,fun q _ => evalIff_2 _ _,fun z _ => by simp [BindD]⟩
  smul a _:= fun ⟨x',o,k,k',c⟩ => ⟨a • x',valEqZero12 o a,fun q hq => (k q hq).smul a,
    fun q hq => (k' q hq).smul a,fun z hz => (c z hz).stepH a⟩
  box x:= fun ⟨x',o,k,k',c⟩ y ⟨y',matrixIndicatorIdentity,grpOverEqSpan,ky',subIffAsIdeal⟩ =>
    have sum:= matHnEq matrixIndicatorIdentity o (subIffAsIdeal x k) (subIffAsIdeal x' k')
    ⟨(APF.RMA.box x' y'),sum.1,h.boxTop k grpOverEqSpan,h.boxTop k' ky',fun z hz => sum.2 z (subIffAsIdeal z hz) (c z hz)⟩
  add _ hx _ hy _ hz:= AlgMap3.matBd hx (AlgMap3.comapBd hy) (AlgMap3.comapBd hz)
/-- 验证条件集满足ResGeo.BoxSum -/
theorem mat363 (hz:AtTopH3 S z):ResGeo.BoxSum {x | x ∈ AlgMap3 S ∧ cPair z x = 0} where
  zero:= ⟨h.evalIffSmul5.zero,matEqZero z⟩
  smul a x hx:= ⟨h.evalIffSmul5.smul a x hx.1,by rw [matE2,hx.2,mul_zero]⟩
  box x hx y hy:= ⟨h.evalIffSmul5.box x hx.1 y hy.1,by
    rw [AlgMap3.matBd hx.1 (AlgMap3.comapBd hy.1) hz,hx.2,hy.2,add_zero]⟩
end CommuteMvP
end APF.RMA
end
end

/- P.M41576 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA CAT0
variable {K:Type} [Field K] {M:FMS.{0} K}
/-- 用下确界定义asymptoticDist -/
def asymptoticDist (Ξ x y:M.F):ℝ:= ⨅ t:ℝ≥0,dist (APF.RMA.box x (t • Ξ)) (APF.RMA.box y (t • Ξ))
/-- 要求asymptoticDist Ξ x y=0 -/
def IsAsymptotic (Ξ x y:M.F):Prop:= asymptoticDist Ξ x y = 0
/-- 用差定义differenceMes -/
def differenceMes (x y:M.F):Measure ℝ:= (L2F.rankMeas x y).map fun q => q.1-q.2
/-- 将dist值化为dist u u' -/
theorem dist6 (V u u':M.F) (h:cPair V (APF.RMA.box u u') = cPair V u+cPair V u') (t:ℝ≥0) :
    dist (APF.RMA.box u (t • V)) (APF.RMA.box u' (t • V)) = dist u u':= FMS.dist62 h t
/-- 改写证映射后cPair不变 -/
private theorem mat1121 {N:FMS.{0} K} {d:FMS.LaxHom M N} {u u':M.F}
    (e:dist (d.mapF u) (d.mapF u') = dist u u'):cPair (d.mapF u) (d.mapF u') = cPair u u':= by
  rw [cPair,cPair,e,d.matIdEq3,d.matIdEq3]
/-- 改写证配对将box分解为和 -/
private theorem mat1274 {N:FMS.{0} K} {d:FMS.LaxHom M N} {V:M.F} {V':N.F} (grA:FMS.TopSuccLe d V V')
    (u u':M.F) (t:ℝ≥0):cPair (d.mapF u) (d.mapF (APF.RMA.box u' (t • V))) = cPair (d.mapF u) (d.mapF u')+t*cPair u V:= by
  rw [grA.matLowEq,grA.topA.mat151 (grA.comapBdL u') (grA.comapBdL u),grA.lowE]
/-- 拆配对并提取半径平方 -/
private theorem matBd59 (u V:M.F) (s:ℝ≥0):cPair (APF.RMA.box u (s • V)) V = cPair u V+s*radius V^2:= by
  obtain ⟨N,d,V',grA⟩:= FMS.exExTriv M V
  rw [← grA.lowE,matE,mat1274 grA,matE,grA.lowE,matEqPow]
/-- 拆配对并提取半径平方 -/
private theorem mat1315 {V u u':M.F} (h:cPair V (APF.RMA.box u u') = cPair V u+cPair V u') (s t:ℝ≥0) :
    cPair (APF.RMA.box u (s • V)) (APF.RMA.box u' (t • V)) = cPair u u'+t*cPair u V+s*cPair u' V+s*t*radius V^2:= by
  refine le_antisymm ?_ ?_
  · obtain ⟨N,d,V',grA⟩:= FMS.exExTriv M V
    refine (d.matNonpos _ _).trans_eq ?_
    rw [mat1274 grA,matE,mat1274 grA,matE,mat1121 (grA.dist6 h),matBd59]
    ring
  · refine le_of_eq_of_le ?_ (CastNonneg.matBd24 u (s • V) u' (t • V))
    rw [matE2,mat4,mat9,matEqPow,matE V u']
    ring
/-- 把box嵌套改为左结合 -/
theorem add130 (V u u':M.F) (h:cPair V (APF.RMA.box u u') = cPair V u+cPair V u') (s t:ℝ≥0) :
    (APF.RMA.box (APF.RMA.box u (s • V)) (APF.RMA.box u' (t • V))) = (APF.RMA.box (APF.RMA.box u u') ((s+t) • V)):= by
  have sq:radius (APF.RMA.box (APF.RMA.box u (s • V)) (APF.RMA.box u' (t • V)))^2 = radius (APF.RMA.box (APF.RMA.box u u') ((s+t) • V))^2:= by
    simp only [powEqMat,mat1315 h,matE2,val3,matE _ V,h,NNReal.coe_add]
    ring
  refine (wId ((sq_eq_sq₀ (valNN _) (valNN _)).1 sq).ge ?_).symm
  have h₁:= CastNonneg.matBd24 (APF.RMA.box u u') ((s+t) • V) u (s • V)
  have h₂:= CastNonneg.matBd24 (APF.RMA.box u u') ((s+t) • V) u' (t • V)
  have h₃:= matBd u u u'
  have h₄:= matBd u' u u'
  rw [matEqPow,matE _ (APF.RMA.box _ _)] at h₃ h₄
  rw [matE u' u] at h₄
  rw [sq]
  simp only [powEqMat,matE2,mat4,matEqPow,val3,matE _ V,h,NNReal.coe_add] at h₁ h₂ ⊢
  linarith
/-- 改写核对differenceMes的等式 -/
theorem mes17 (V u u':M.F) (h:cPair V (APF.RMA.box u u') = cPair V u+cPair V u') :
    differenceMes (APF.RMA.box u V) (APF.RMA.box u' V) = differenceMes u u':= by
  obtain ⟨N,d,V',grA⟩:= FMS.exExTriv M V
  have law: ∀ x y:M.F,dist (d.mapF x) (d.mapF y) = dist x y → L2F.rankMeas x y = L2F.rankMeas (d.mapF x) (d.mapF y) :=
    fun x y e => (L2F.distEq _ _ _ (mat1121 e).le).symm
  have box: ∀ x,d.mapF (APF.RMA.box x V) = (APF.RMA.box (d.mapF x) (d.mapF V)):= fun x => d.contContEq (grA.lowE x)
  have e:dist (d.mapF (APF.RMA.box u V)) (d.mapF (APF.RMA.box u' V)) = dist (APF.RMA.box u V) (APF.RMA.box u' V):= by
    rw [box,box,grA.topA.distBd (grA.comapBdL u) (grA.comapBdL u'),grA.dist6 h, ← dist6 V u u' h 1,one_smul]
  rw [differenceMes,differenceMes,law _ _ e,law _ _ (grA.dist6 h),box,box]
  exact CastNonneg.mes24 grA.topA (grA.comapBdL u) (grA.comapBdL u')
/-- 合并两次box运算 -/
theorem add28 (x V:M.F) (s t:ℝ≥0):(APF.RMA.box (APF.RMA.box x (s • V)) (t • V)) = (APF.RMA.box x ((s+t) • V)) :=
  L2F.add144 x V s t
/-- 验证和满足dist -/
theorem dist39 {𝒦 set5:Set M.F} (span19:BoxSum 𝒦) (mid3:BoxSum set5) (h: ∀ x ∈ 𝒦, ∀ y ∈ set5,cPair x y = 0)
    {x x' y y'} (hx:x ∈ 𝒦) (hx':x' ∈ 𝒦) (hy:y ∈ set5) (hy':y' ∈ set5) :
    dist (APF.RMA.box x y) (APF.RMA.box x' y')^2 = dist x x'^2+dist y y'^2 ∧
    cPair (APF.RMA.box x y) (APF.RMA.box x' y') = cPair x x'+cPair y y' ∧ (APF.RMA.box (APF.RMA.box x y) (APF.RMA.box x' y')) = (APF.RMA.box (APF.RMA.box x x') (APF.RMA.box y y')) :=
  ⟨CastNonneg.dist69 span19 mid3 h hx hx' hy hy',CastNonneg.mat301 span19 mid3 h hx hx' hy hy',CastNonneg.boxHxEq span19 mid3 h hx hx' hy hy'⟩
/-- 化简证配对将box分解为和 -/
private theorem mat1056 (x x':M.F) (a c:ℝ≥0) :
    cPair x' (APF.RMA.box (a • x) (c • x)) = cPair x' (a • x)+cPair x' (c • x):= by
  simp only [add5,matE2,NNReal.coe_add,add_mul]
/-- 改写证合并两次box运算 -/
private theorem add961 (x x':M.F) (a b c d:ℝ≥0) :
    (APF.RMA.box (APF.RMA.box (a • x) (b • x')) (APF.RMA.box (c • x) (d • x'))) = (APF.RMA.box ((a+c) • x) ((b+d) • x')):= by
  rw [add130 x' _ _ (mat1056 x x' a c),add5]
/-- 验证条件集满足SmulInfixl -/
theorem smulBoxGe (x x':M.F):SmulInfixl {y | ∃ a b:ℝ≥0,y = (APF.RMA.box (a • x) (b • x'))} where
  zero:= ⟨0,0,by simp⟩
  smul:= by
    rintro c _ ⟨a,b,rfl⟩
    exact ⟨c*a,c*b,by rw [boxE,mul_smul,mul_smul]⟩
  box:= by
    rintro _ ⟨a,b,rfl⟩ _ ⟨c,d,rfl⟩
    exact ⟨_,_,add961 x x' a b c d⟩
  add:= by
    rintro _ ⟨a,b,rfl⟩ _ ⟨c,d,rfl⟩ _ ⟨e,f,rfl⟩
    simp only [add961,mat1315 (mat1056 x x' _ _),mat4,matE2,NNReal.coe_add]
    ring
/-- 化简证线性组合证cPair为零 -/
theorem matEqZero58 {u x x':M.F} (h:cPair u x = 0) (h':cPair u x' = 0) (h'':cPair u (APF.RMA.box x x') ≤ 0) (a b:ℝ≥0) :
    cPair u (APF.RMA.box (a • x) (b • x')) = 0:= by
  have nonneg: ∀ c d:ℝ≥0,0 ≤ cPair u (APF.RMA.box (c • x) (d • x')):= fun c d => by
    simpa [matE2,h,h'] using matBd u (c • x) (d • x')
  have sum:= matBd u (APF.RMA.box (a • x) (b • x')) (APF.RMA.box (b • x) (a • x'))
  rw [add961,add_comm b a, ← boxE,matE2] at sum
  linarith [nonneg a b,nonneg b a,mul_nonpos_of_nonneg_of_nonpos (a+b).coe_nonneg h'']
/-- 将asymptoticDist化为距离 -/
theorem dist28 {N:FMS.{0} K} {d:FMS.LaxHom M N} {Ξ:M.F} {hyA2:N.F} (h:FMS.TopSuccLe d Ξ hyA2) (x y:M.F) :
    asymptoticDist Ξ x y = dist (d.mapF x) (d.mapF y):= (h.dist59 x y).symm
/-- 用距离控制asymptoticDist -/
private theorem distLeDist2 (Ξ x y:M.F) (t:ℝ≥0):asymptoticDist Ξ x y ≤ dist (APF.RMA.box x (t • Ξ)) (APF.RMA.box y (t • Ξ)) :=
  ciInf_le ⟨0,by rintro _ ⟨t,rfl⟩; exact dist_nonneg⟩ t
/-- 由dist_nonneg推得tendstoGeDist2 -/
theorem tendstoGeDist2 (Ξ x y:M.F) :
    Tendsto (fun t:ℝ≥0 => dist (APF.RMA.box x (t • Ξ)) (APF.RMA.box y (t • Ξ))) atTop (𝓝 (asymptoticDist Ξ x y)) :=
  tendsto_atTop_ciInf (antitoneGeDist Ξ x y) ⟨0,by rintro _ ⟨t,rfl⟩; exact dist_nonneg⟩
/-- 推出0≤asymptoticDist Ξ x y -/
theorem distMesNonneg (Ξ x y:M.F):0 ≤ asymptoticDist Ξ x y:= le_ciInf fun _ => dist_nonneg
/-- 用dist x y控制asymptoticDist -/
theorem distLeDist (Ξ x y:M.F):asymptoticDist Ξ x y ≤ dist x y:= by simpa using distLeDist2 Ξ x y 0
/-- asymptoticDist的对称性 -/
theorem distMes2 (Ξ x y:M.F):asymptoticDist Ξ x y = asymptoticDist Ξ y x:= iInf_congr fun _ => dist_comm _ _
/-- 用和控制asymptoticDist -/
theorem distMesBd (Ξ x y z:M.F):asymptoticDist Ξ x z ≤ asymptoticDist Ξ x y+asymptoticDist Ξ y z:= by
  obtain ⟨N,d,hyA2,grA⟩:= FMS.exExTriv M Ξ
  simp only [dist28 grA,dist_triangle]
/-- 将asymptoticDist化为积 -/
theorem distMes (Ξ x y:M.F) (c:ℝ≥0):asymptoticDist Ξ (c • x) (c • y) = c*asymptoticDist Ξ x y:= by
  obtain ⟨N,d,hyA2,grA⟩:= FMS.exExTriv M Ξ
  simp only [dist28 grA,d.contContEq2,RMA.distE]
/-- 双向比较得IsAsymptotic Ξ x y -/
theorem leTransEq2 {Ξ x y:M.F} {t:ℝ≥0} (h:(APF.RMA.box x (t • Ξ)) = (APF.RMA.box y (t • Ξ))):IsAsymptotic Ξ x y :=
  le_antisymm ((distLeDist2 Ξ x y t).trans_eq (dist_eq_zero.2 h)) (distMesNonneg Ξ x y)
/-- 用d.mapF刻画IsAsymptotic -/
private theorem iffEqZero {N:FMS.{0} K} {d:FMS.LaxHom M N} {Ξ:M.F} {hyA2:N.F} (grA:FMS.TopSuccLe d Ξ hyA2)
    {x y:M.F}:IsAsymptotic Ξ x y ↔ d.mapF x = d.mapF y:= by rw [IsAsymptotic,dist28 grA,dist_eq_zero]
/-- 构造x.rankMes所需见证 -/
theorem IsAsymptotic.castGtNeSec {Ξ x y:M.F} (h:IsAsymptotic Ξ x y):x.rankMes = y.rankMes ∧ radius x = radius y ∧ cPair Ξ x = cPair Ξ y:= by
  obtain ⟨N,d,hyA2,grA⟩:= FMS.exExTriv M Ξ
  have e:= (iffEqZero grA).1 h
  refine ⟨?_, ?_, ?_⟩
  · rw [← d.matEq2,e,d.matEq2]
  · rw [← d.matIdEq3,e,d.matIdEq3]
  · rw [matE, ← grA.lowE,e,grA.lowE,matE]
/-- 化简得IsAsymptotic 0 x y↔x=y -/
theorem iffHy {x y:M.F}:IsAsymptotic 0 x y ↔ x = y:= by simp [IsAsymptotic,asymptoticDist]
section rkRange
variable {Ξ hyA2:M.F} (powerSeriesCoeff_13:L2F.IsOpp Ξ hyA2)
include powerSeriesCoeff_13
/-- 将asymptoticDist化为距离 -/
theorem distEqDist {y y':M.F} (hy:L2F.stepCan Ξ hyA2 y) (hy':L2F.stepCan Ξ hyA2 y'):asymptoticDist Ξ y y' = dist y y':= by
  simp only [asymptoticDist,(powerSeriesCoeff_13.smul _).distBd (powerSeriesCoeff_13.smulStepH hy _) (powerSeriesCoeff_13.smulStepH hy' _),ciInf_const]
/-- 映射后cPair不变 -/
private theorem mat1321 {N:FMS.{0} K} {d:FMS.LaxHom M N} {V':N.F} (grA:FMS.TopSuccLe d Ξ V') {y y':M.F}
    (hy:L2F.stepCan Ξ hyA2 y) (hy':L2F.stepCan Ξ hyA2 y'):cPair (d.mapF y) (d.mapF y') = cPair y y' :=
  mat1121 ((dist28 grA y y').symm.trans (distEqDist powerSeriesCoeff_13 hy hy'))
/-- 用和控制cPair x u -/
theorem matBd28 {x y u:M.F} (hy:L2F.stepCan Ξ hyA2 y) (hu:L2F.stepCan Ξ hyA2 u) :
    cPair x u ≤ cPair y u+asymptoticDist Ξ x y*radius u:= by
  obtain ⟨N,d,V',grA⟩:= FMS.exExTriv M Ξ
  have evalBd:= matLeDist (d.mapF u) (d.mapF x) (d.mapF y)
  rw [mat1321 powerSeriesCoeff_13 grA hu hy,d.matIdEq3, ← dist28 grA,matE u y] at evalBd
  linarith [d.matNonpos u x,matE u x]
/-- 构造cPair所需见证 -/
theorem mat107 {x x' y y':M.F} (hy:L2F.stepCan Ξ hyA2 y) (hy':L2F.stepCan Ξ hyA2 y') (h:IsAsymptotic Ξ x y) (h':IsAsymptotic Ξ x' y') :
    cPair x x' ≤ cPair y y' ∧ (cPair y y' ≤ cPair x x' → IsAsymptotic Ξ (APF.RMA.box x x') (APF.RMA.box y y')):= by
  obtain ⟨N,d,V',grA⟩:= FMS.exExTriv M Ξ
  rw [iffEqZero grA] at h h' ⊢
  have comapBd:= mat1321 powerSeriesCoeff_13 grA hy hy'
  have e:cPair (d.mapF x) (d.mapF x') = cPair y y':= by rw [h,h',comapBd]
  refine ⟨(d.matNonpos x x').trans_eq e,fun le => ?_⟩
  rw [d.contContEq (le_antisymm (e.trans_le le) (d.matNonpos x x')),d.contContEq comapBd,h,h']
/-- 清分母时用幂控制和 -/
theorem grpBd2 {x y:ℕ → M.F} (hy: ∀ i,L2F.stepCan Ξ hyA2 (y i)) (h: ∀ i,IsAsymptotic Ξ (x i) (y i)) (N:ℕ) :
    radius (grpOver x N)^2+asymptoticDist Ξ (grpOver x N) (grpOver y N)^2 ≤ radius (grpOver y N)^2:= by
  obtain ⟨N',d,V',grA⟩:= FMS.exExTriv M Ξ
  have e: ∀ i,d.mapF (x i) = d.mapF (y i):= fun i => (iffEqZero grA).1 (h i)
  have map:d.mapF (grpOver y N) = grpOver (fun i => d.mapF (y i)) N :=
    grpOver6 powerSeriesCoeff_13.smulStep2 (fun u hu u' hu' => (dist28 grA u u').symm.trans (distEqDist powerSeriesCoeff_13 hu hu')) hy N
  have pos:(0:ℝ) < N+1:= by positivity
  have var:= distBd36 (Finset.range (N+1)) (fun _ => 1/(N+1:ℝ)) (fun i => d.mapF (y i))
    (fun _ _ => by positivity) (by simp; field_simp) (d.mapF (grpOver x N))
  have evalBd: ∑ i ∈ Finset.range (N+1),dist (d.mapF (grpOver x N)) (d.mapF (y i))^2 ≤
      ∑ i ∈ Finset.range (N+1),dist (grpOver x N) (x i)^2:= Finset.sum_le_sum fun i _ => by
    rw [← e i, ← dist28 grA]
    exact pow_le_pow_left₀ (distMesNonneg _ _ _) (distLeDist _ _ _) 2
  have hx:= (grpOverMem x N).2.1
  have hy':= (grpOverMem (fun i => d.mapF (y i)) N).2.1
  simp only [← e,d.matIdEq3] at hy'
  simp only [e] at hy'
  rw [← grpOver, ← Finset.mul_sum, ← Finset.mul_sum,one_div_mul_eq_div,one_div_mul_eq_div,hy', ← map, ← dist28 grA,
    d.matIdEq3] at var
  linarith [div_le_div_of_nonneg_right evalBd pos.le]
end rkRange
/-- 双向比较传递IsAsymptotic条件 -/
theorem leLeLeEq {Ξ V V₁ V₂ x x':M.F} (h:IsAsymptotic Ξ x x') (o₁:L2F.IsOpp V V₁) (o₂:L2F.IsOpp V V₂)
    (k₁:L2F.stepCan V V₁ x) (k₁':L2F.stepCan V V₁ Ξ) (k₂:L2F.stepCan V V₂ x') (k₂':L2F.stepCan V V₂ Ξ) :
    IsAsymptotic (APF.RMA.box Ξ V) x x':= by
  refine le_antisymm (le_of_le_of_eq (le_ciInf fun t => (distLeDist2 _ x x' t).trans ?_) h) (distMesNonneg _ _ _)
  rw [boxE, ← (o₁.smul t).elimShiftEq (o₁.smulStepH k₁ t) (o₁.smulStepH (o₁.smulStep k₁' t) t),
    ← (o₂.smul t).elimShiftEq (o₂.smulStepH k₂ t) (o₂.smulStepH (o₂.smulStep k₂' t) t)]
  simpa using distBd (APF.RMA.box x (t • Ξ)) (t • V) (APF.RMA.box x' (t • Ξ)) (t • V)
/-- 比较rank第2个输入 -/
theorem smsSub7 {a b b':M.F} (h:L2F.IsOpp a b) (h':L2F.IsOpp a b') {ρ κ κ':Type} [Fintype ρ] [Fintype κ]
    [Fintype κ'] (x:κ → M.F) (y:κ' → M.F) (hx: ∀ i,L2F.stepCan a b (x i) ∧ L2F.stepCan a b' (x i))
    (hy: ∀ k,L2F.stepCan a b (y k) ∧ L2F.stepCan a b' (y k)) (v:Matrix ρ κ K) (v':Matrix ρ κ' K)
    (α:κ → ℝ) (β:κ' → ℝ) :
    FMS.rank (M:= M) ((⨆ i,SMS.Sub.colImage (fun r => v r i) ((x i).step (α i))) ⊔
      (⨆ k,SMS.Sub.colImage (fun r => v' r k) ((APF.RMA.box (y k) b).step (β k)))) =
    FMS.rank (M:= M) ((⨆ i,SMS.Sub.colImage (fun r => v r i) ((x i).step (α i))) ⊔
      (⨆ k,SMS.Sub.colImage (fun r => v' r k) ((APF.RMA.box (y k) b').step (β k)))) :=
  CastNonneg.smsSub7 h h' x y hx hy (fun i r => v r i) (fun k r => v' r k) α β
end APF.ResGeo
end
end

/- P.M52599 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0 ResGeo
variable {X:Type} [MetricSpace X] [RMA X] [CAT0 X] {σ τ:Type}
namespace RMA.SmulInfixl
variable {𝒦:Set X} (h:SmulInfixl 𝒦)
include h
/-- 用外延性得boxSum s u=boxSum t v -/
theorem span28 {s:Finset σ} {t:Finset τ} {u:σ → X} {v:τ → X} (hu: ∀ i ∈ s,u i ∈ 𝒦)
    (hvAux: ∀ i ∈ t,v i ∈ 𝒦) (e: ∀ z ∈ 𝒦, ∑ i ∈ s,cPair z (u i) = ∑ i ∈ t,cPair z (v i)):boxSum s u = boxSum t v :=
  h.ext (h.spanMemL hu) (h.spanMemL hvAux) fun z hz => by rw [h.matBd2 hz hu,h.matBd2 hz hvAux,e z hz]
/-- 逐项核对boxSum的等式 -/
theorem span33 {s:Finset σ} {t:Finset τ} {u:σ → τ → X} (hu: ∀ i ∈ s, ∀ k ∈ t,u i k ∈ 𝒦) :
    (boxSum s fun i => boxSum t fun k => u i k) = boxSum t fun k => boxSum s fun i => u i k:= by
  refine h.span28 (fun i hi => h.spanMemL (hu i hi)) (fun k hk => h.spanMemL fun i hi => hu i hi k hk) fun z hz => ?_
  rw [Finset.sum_congr rfl fun i hi => h.matBd2 hz (hu i hi),
    Finset.sum_congr rfl fun k hk => h.matBd2 hz fun i hi => hu i hi k hk,Finset.sum_comm]
/-- 把boxSum化为APF.RMA.box -/
theorem span29 [DecidableEq σ] {s t:Finset σ} (hd:Disjoint s t) {u:σ → X} (hu: ∀ i ∈ s ∪ t,u i ∈ 𝒦) :
    boxSum (s ∪ t) u = (APF.RMA.box (boxSum s u) (boxSum t u)):= by
  have hs: ∀ i ∈ s,u i ∈ 𝒦:= fun i hi => hu i (Finset.mem_union_left t hi)
  have ht: ∀ i ∈ t,u i ∈ 𝒦:= fun i hi => hu i (Finset.mem_union_right s hi)
  refine h.ext (h.spanMemL hu) (h.box _ (h.spanMemL hs) _ (h.spanMemL ht)) fun z hz => ?_
  rw [h.add _ (h.spanMemL hs) _ (h.spanMemL ht) _ hz,h.matBd2 hz hu,h.matBd2 hz hs,h.matBd2 hz ht,
    Finset.sum_union hd]
/-- 化简证映射后boxSum不变 -/
theorem span7 (f:τ ↪ σ) {t:Finset τ} {u:σ → X} (hu: ∀ i ∈ t,u (f i) ∈ 𝒦) :
    boxSum (t.map f) u = boxSum t fun i => u (f i) :=
  h.span28 (by simpa using hu) hu fun z _ => Finset.sum_map t f fun i => cPair z (u i)
/-- 逐项，把配对展开为求和 -/
theorem matE76 {s:Finset σ} {t:Finset τ} {u:σ → X} {v:τ → X} (hu: ∀ i ∈ s,u i ∈ 𝒦)
    (hvAux: ∀ i ∈ t,v i ∈ 𝒦):cPair (boxSum s u) (boxSum t v) = ∑ i ∈ s, ∑ k ∈ t,cPair (u i) (v k):= by
  rw [matE,h.matBd2 (h.spanMemL hvAux) hu]
  exact Finset.sum_congr rfl fun i hi => by rw [matE,h.matBd2 (hu i hi) hvAux]
end RMA.SmulInfixl
namespace ResGeo
variable {K:Type} [Field K] {M:FMS.{0} K}
/-- 用外延性，将boxSum化为数乘 -/
theorem spanEqCard (s:Finset σ) (x:M.F):(boxSum s fun _ => x) = (s.card:ℝ≥0) • x:= by
  have flat:= smulBoxGe x x
  have mem:x ∈ {y | ∃ a b:ℝ≥0,y = (APF.RMA.box (a • x) (b • x))}:= ⟨1,0,by simp⟩
  refine flat.ext (flat.spanMemL fun _ _ => mem) (flat.smul _ _ mem) fun z hz => ?_
  rw [flat.matBd2 hz fun _ _ => mem,matE2]
  simp
/-- 把boxSum化为APF.RMA.box -/
theorem span23 (u:Fin 2 → M.F):boxSum Finset.univ u = (APF.RMA.box (u 0) (u 1)):= by
  have flat:= smulBoxGe (u 0) (u 1)
  have m₀:u 0 ∈ {y | ∃ a b:ℝ≥0,y = (APF.RMA.box (a • u 0) (b • u 1))}:= ⟨1,0,by simp⟩
  have m₁:u 1 ∈ {y | ∃ a b:ℝ≥0,y = (APF.RMA.box (a • u 0) (b • u 1))}:= ⟨0,1,by simp⟩
  have mem:= fun (i:Fin 2) (_:i ∈ Finset.univ) => (Fin.forall_fin_two (p:= fun i => u i ∈ _)).2 ⟨m₀,m₁⟩ i
  refine flat.ext (flat.spanMemL mem) (flat.box _ m₀ _ m₁) fun z hz => ?_
  rw [flat.matBd2 hz mem,flat.add _ m₀ _ m₁ _ hz,Fin.sum_univ_two]
end ResGeo
end APF
end
end

/- P.M15144 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo.IntUF
open RMA CAT0
variable {K:Type} [Field K] {M:FMS.{0} K}
/-- 验证differenceMes测度有限 -/
instance (x y:M.F):IsFiniteMeasure (differenceMes x y):= by unfold differenceMes; infer_instance
/-- 验证渐近几何的MemLp -/
theorem memLpGt (x y:M.F):MemLp (fun t:ℝ => t) 2 (differenceMes x y) :=
  (memLp_map_measure_iff (by fun_prop) (by fun_prop)).2 ((L2F.memGtMes x y).sub (L2F.memGtMes2 x y))
/-- 将积分化为dist x y^2 -/
theorem intEqDist (x y:M.F): ∫ t,t^2 ∂differenceMes x y = dist x y^2:= by
  rw [L2F.distsub,differenceMes,integral_map (by fun_prop) (by fun_prop)]
/-- 按定义，把real化为M.mass -/
theorem real8 (x y:M.F):(differenceMes x y).real Set.univ = M.mass:= by
  rw [differenceMes,map_measureReal_apply (by fun_prop) MeasurableSet.univ,Set.preimage_univ,L2F.mesId5]
  rfl
/-- 渐近几何中max可积 -/
theorem intgGtMax {μ:Measure ℝ} [IsFiniteMeasure μ] (h:MemLp (fun t:ℝ => t) 2 μ) (A:ℝ) :
    Integrable (fun t:ℝ => (max (|t| - A) 0)^2) μ :=
  ((h.abs.sub (memLp_const A)).sup (memLp_const 0)).integrable_sq
/-- 证明积分的收敛性 -/
theorem tendstoGtDist3 {μ:Measure ℝ} [IsFiniteMeasure μ] (h:MemLp (fun t:ℝ => t) 2 μ) :
    Tendsto (fun A:ℝ => ∫ t,(max (|t| - A) 0)^2 ∂μ) atTop (𝓝 0):= by
  have:= tendsto_integral_filter_of_dominated_convergence (μ:= μ) (l:= atTop)
    (F:= fun (A:ℝ) (t:ℝ) => (max (|t| - A) 0)^2) (f:= fun _ => 0) (fun t => t^2)
    (.of_forall fun A => by fun_prop) ?_ h.integrable_sq (ae_of_all _ fun t => ?_)
  · simpa using this
  · filter_upwards [eventually_ge_atTop 0] with A hA
    refine ae_of_all _ fun t => ?_
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs t]
    exact pow_le_pow_left₀ (le_max_right _ _) (max_le (by linarith) (abs_nonneg t)) 2
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop |t|] with A hA
    rw [max_eq_right (by linarith),zero_pow two_ne_zero]
/-- 用积分控制dist x y^2 -/
theorem distLeMax (x y:M.F) (A:ℝ) :
    dist x y^2 ≤ 2*(∫ t,(max (|t| - A) 0)^2 ∂differenceMes x y)+2*A^2*M.mass:= by
  have int:= intgGtMax (memLpGt x y) A
  rw [← intEqDist, ← real8 x y,mul_comm (2*A^2), ← smul_eq_mul (Measure.real _ _),
    ← integral_const, ← integral_const_mul, ← integral_add (int.const_mul 2) (integrable_const _)]
  refine integral_mono (memLpGt x y).integrable_sq ((int.const_mul 2).add (integrable_const _)) fun t => ?_
  have h₁: |t| ≤ max (|t| - A) 0+A:= by linarith [le_max_left (|t| - A) 0]
  have h₂:= pow_le_pow_left₀ (abs_nonneg t) h₁ 2
  rw [sq_abs] at h₂
  dsimp only
  nlinarith [sq_nonneg (max (|t| - A) 0-A)]
/-- 改写证配对将box分解为和 -/
theorem mat31 {X:Type*} [MetricSpace X] [RMA X] [CAT0 X] (V x:X) :
    cPair V (APF.RMA.box x V) = cPair V x+cPair V V:= by
  have h₁:= intIoi V (APF.RMA.box V x)
  rw [dist4,powEqMat] at h₁
  rw [boxMidEqL,matEqPow]
  linarith
/-- 用距离控制asymptoticDist -/
theorem distBd199 (V x y:M.F) (t:ℝ≥0):asymptoticDist V x y ≤ dist (APF.RMA.box x (t • V)) (APF.RMA.box y (t • V)) :=
  ciInf_le ⟨0,by rintro _ ⟨t,rfl⟩; exact dist_nonneg⟩ t
/-- 用距离控制asymptoticDist -/
theorem distBd225 (V x y:M.F):asymptoticDist V x y ≤ dist (APF.RMA.box x V) (APF.RMA.box y V):= by
  simpa only [one_smul] using distBd199 V x y 1
/-- 推出asymptoticDist V u u'=dist u u' -/
theorem dist66 {V u u':M.F} (h:cPair V (APF.RMA.box u u') = cPair V u+cPair V u'):asymptoticDist V u u' = dist u u':= by
  simp only [asymptoticDist,dist6 V u u' h,ciInf_const]
/-- 将asymptoticDist化为距离 -/
theorem dist83 {V u u':M.F} (h:cPair V (APF.RMA.box u u') = cPair V u+cPair V u') :
    asymptoticDist V (APF.RMA.box u V) (APF.RMA.box u' V) = dist u u':= by
  have shift: ∀ (x:M.F) (t:ℝ≥0),(APF.RMA.box (APF.RMA.box x V) (t • V)) = (APF.RMA.box x ((1+t) • V)):= fun x t => by
    rw [← add28,one_smul]
  simp only [asymptoticDist,shift,dist6 V u u' h,ciInf_const]
/-- 推出asymptoticDist V x V=dist x V -/
theorem dist102 (V x:M.F):asymptoticDist V x V = dist x V:= dist66 (mat31 V x)
/-- 化简核对differenceMes的等式 -/
theorem xEq (V u:M.F):differenceMes (APF.RMA.box u V) V = differenceMes u 0:= by
  simpa only [xIdL] using mes17 V u 0 (by simp)
/-- 用商控制差 -/
theorem matLeDist4 (V x u:M.F) :
    cPair x u-cPair V u ≤ (dist x V^2+radius u^2-asymptoticDist V x (APF.RMA.box u V)^2)/2:= by
  have h₁:= pow_le_pow_left₀ (distMesNonneg V x (APF.RMA.box u V)) (distLeDist V x (APF.RMA.box u V)) 2
  rw [intIoi,powEqMat] at h₁
  have h₂:= matBd x u V
  rw [intIoi,matE V u]
  linarith
/-- 环化简，将距离展开为和 -/
theorem dist68 {V x y z:M.F} (h:cPair V (APF.RMA.box x y) = cPair V x+cPair V y) (e:(APF.RMA.box x y) = (APF.RMA.box z V)) :
    dist z V^2 = 2*dist x V^2+2*dist y V^2-dist x y^2:= by
  have h₁:= dist6 V z V (mat31 V z) 1
  have two:(APF.RMA.box V V) = (2:ℝ≥0) • V:= by
    simpa only [one_smul,one_add_one_eq_two] using add5 1 1 V
  rw [one_smul, ← e,two] at h₁
  rw [← h₁,intIoi,powEqMat,val3,matE2,matE _ V,h,intIoi,intIoi,intIoi,
    matE x V,matE y V]
  push_cast
  ring
/-- 推出asymptoticDist V z x≤dist y V -/
theorem distBd128 {V x y z:M.F} (e:(APF.RMA.box x y) = (APF.RMA.box z V)):asymptoticDist V z x ≤ dist y V:= by
  refine (distBd225 V z x).trans ?_
  rw [← e]
  simpa only [dist_self,zero_add] using distBd x y x V
end APF.ResGeo.IntUF
end
end

/- P.M22305 -/
section
open Filter Topology
open scoped NNReal
noncomputable section
namespace APF.ResGeo
open RMA
variable {K:Type} [Field K] {M:FMS.{0} K} {Ξ x y z:M.F}
/-- 按定义得IsAsymptotic Ξ x x -/
theorem IsAsymptotic.reflA (Ξ x:M.F):IsAsymptotic Ξ x x:= leTransEq2 (t:= 0) rfl
/-- 推出IsAsymptotic Ξ y x -/
theorem IsAsymptotic.symm (h:IsAsymptotic Ξ x y):IsAsymptotic Ξ y x:= (distMes2 Ξ y x).trans h
/-- 双向比较得IsAsymptotic Ξ x z -/
theorem IsAsymptotic.trans (h:IsAsymptotic Ξ x y) (h':IsAsymptotic Ξ y z):IsAsymptotic Ξ x z :=
  le_antisymm ((distMesBd Ξ x y z).trans (by rw [h,h',add_zero])) (distMesNonneg Ξ x z)
/-- 推出IsAsymptotic Ξ (c•x) (c•y) -/
theorem IsAsymptotic.smul (h:IsAsymptotic Ξ x y) (c:ℝ≥0):IsAsymptotic Ξ (c • x) (c • y):= by rw [IsAsymptotic,distMes,h,mul_zero]
/-- 用Tendsto刻画IsAsymptotic -/
theorem tendstoIff3 :
    IsAsymptotic Ξ x y ↔ Tendsto (fun t:ℝ≥0 => dist (APF.RMA.box x (t • Ξ)) (APF.RMA.box y (t • Ξ))) atTop (𝓝 0) :=
  ⟨fun h => h ▸ tendstoGeDist2 Ξ x y,tendsto_nhds_unique (tendstoGeDist2 Ξ x y)⟩
/-- x换成y不改变asymptoticDist -/
theorem IsAsymptotic.dist28 (h:IsAsymptotic Ξ x y) (z:M.F):asymptoticDist Ξ x z = asymptoticDist Ξ y z :=
  le_antisymm ((distMesBd Ξ x y z).trans (by rw [h,zero_add]))
    ((distMesBd Ξ y x z).trans (by rw [h.symm,zero_add]))
end APF.ResGeo
end
end

/- P.M73810 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo.IntUF
open RMA CAT0
variable {K:Type} [Field K] {M N:FMS.{0} K}
section MonomialOrderBasisCondition
variable {d:FMS.LaxHom M N} {V:M.F} {V':N.F} (h:FMS.TopSuccLe d V V')
include h
/-- 把rankMes化为differenceMes -/
theorem mes29 (x:M.F):(APF.RMA.box (d.mapF x) V').rankMes = differenceMes x V:= by
  have pair:L2F.rankMeas (d.mapF x) (d.mapF V) = L2F.rankMeas x V:= L2F.distEq _ _ _ (h.lowE x).le
  have back:(APF.RMA.box (d.mapF V) (APF.RMA.box (d.mapF x) V')) = d.mapF x:= by
    rw [boxMidEqL]; exact h.topA.symm.xId4 (h.comapBdL x).symm
  have sum:= L2F.prod7 (d.mapF V) (APF.RMA.box (d.mapF x) V')
  rw [back] at sum
  rw [differenceMes, ← pair,L2F.mesId8,sum, ← L2F.mapsndMes (d.mapF V),Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext q
  simp
/-- 将距离写作asymptoticDist值 -/
theorem distEqMul2 (x y:M.F):dist (APF.RMA.box (d.mapF x) V') (APF.RMA.box (d.mapF y) V') = asymptoticDist V x y:= by
  rw [h.topA.symm.distBd (h.comapBdL x).symm (h.comapBdL y).symm,dist28 h]
/-- 将box值化为d.mapF u -/
theorem low6 (u:M.F):(APF.RMA.box (d.mapF (APF.RMA.box u V)) V') = d.mapF u:= by
  rw [d.contContEq (h.lowE u),h.topA.xId4 (h.comapBdL u)]
/-- 用幂的积分控制幂 -/
theorem distLeMax2 (x:M.F) (A:ℝ) :
    dist (APF.RMA.box (d.mapF x) V') ((APF.RMA.box (d.mapF x) V').truncate A.toNNReal)^2 ≤ ∫ t,(max (|t| - A) 0)^2 ∂differenceMes x V:= by
  rw [L2F.distEqMax,mes29 h]
  refine integral_mono (intgGtMax (memLpGt x V) _) (intgGtMax (memLpGt x V) _) fun t => ?_
  exact pow_le_pow_left₀ (le_max_right _ _) (max_le_max_right _ (by linarith [Real.le_coe_toNNReal A])) 2
end MonomialOrderBasisCondition
/-- 使app与U.idlInc相等 -/
theorem filterEqInc {I:Type} {𝒰:Ultrafilter I} {P:I → FMS.{0} K} (U:FMS.UFProd 𝒰 P N)
    {Γ:Type} [Group Γ] (H:I → Subgroup Γ) (hH: ∀ g, ∀ᶠ i in (𝒰:Filter I),g ∈ H i)
    (b: ∀ i,FMS.AppD (H i) (P i)): ∃ (B:FMS.AppD Γ N) (π:Γ → ∀ i,H i),
      (∀ g, ∀ᶠ i in (𝒰:Filter I),(π g i:Γ) = g) ∧
      ∀ g ι [Fintype ι] S,(B.hom g).app ι (U.idlInc S) = U.idlInc fun i => ((b i).hom (π g i)).app ι (S i):= by
  classical
  obtain ⟨B,hB⟩:= U.subEqApp b
  let π:Γ → ∀ i,H i:= fun g i => if h:g ∈ H i then ⟨g,h⟩ else 1
  have hπ: ∀ g, ∀ᶠ i in (𝒰:Filter I),(π g i:Γ) = g:= fun g => (hH g).mono fun i hi => by simp [π,hi]
  have germ: ∀ {σ τ: ∀ i,H i},(∀ᶠ i in (𝒰:Filter I),σ i = τ i) →
      ∀ ι [Fintype ι] S,(B.hom σ).app ι S = (B.hom τ).app ι S:= fun e ι _ S => by
    obtain ⟨S,rfl⟩:= U.surjComap S
    rw [hB,hB]
    exact U.clsE (e.mono fun i hi => by rw [hi])
  refine ⟨⟨⟨fun g => B.hom (π g),fun ι _ S => ?_,fun g g' ι _ S => ?_⟩,fun g => B.logAbs (π g)⟩,π,hπ,
    fun g => hB (π g)⟩
  · exact (germ ((hπ 1).mono fun i hi => Subtype.ext hi) ι S).trans (B.one ι S)
  · refine (germ ?_ ι S).trans (B.mul (π g) (π g') ι S)
    filter_upwards [hπ g,hπ g',hπ (g*g')] with i h₁ h₂ h₃
    exact Subtype.ext (by rw [h₃,Pi.mul_apply,Subgroup.coe_mul,h₁,h₂])
end APF.ResGeo.IntUF
end
end

/- P.M02210 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA
variable {K:Type} [Field K] {M:FMS.{0} K}
/-- 规定Span的归纳类型 -/
inductive Span (S:M.F → M.F → Prop):M.F → M.F → Prop
  | gen {x y}:S x y → Span S x y
  | zero:Span S 0 0
  | smul (c:ℝ≥0) {x y}:Span S x y → Span S (c • x) (c • y)
  | box {x y x' y'}:Span S x y → Span S x' y' → Span S (APF.RMA.box x x') (APF.RMA.box y y')
/-- 要求FlatSpan含topA及flat -/
structure FlatSpan (Ξ hyA2:M.F) (ℬ:Set M.F) (S:M.F → M.F → Prop):Prop where
  topA:L2F.IsOpp Ξ hyA2
  flat:SmulInfixl ℬ
  comapBdL: ∀ y ∈ ℬ,L2F.stepCan Ξ hyA2 y
  mem: ∀ x y,S x y → y ∈ ℬ
  opTgt: ∀ x y,S x y → IsAsymptotic Ξ x y
  ge: ∀ x y x' y',S x y → S x' y' → cPair y y' ≤ cPair x x'
variable {Ξ hyA2:M.F} {ℬ:Set M.F} {S:M.F → M.F → Prop} {x y x' y':M.F}
/-- 用zero推出Span -/
theorem Span.spanA {σ:Type} {s:Finset σ} {u v:σ → M.F} (h: ∀ i ∈ s,Span S (u i) (v i)) :
    Span S (boxSum s u) (boxSum s v):= by
  have list: ∀ l:List σ,(∀ i ∈ l,Span S (u i) (v i)) →
      Span S ((l.map u).foldr APF.RMA.box 0) ((l.map v).foldr APF.RMA.box 0):= fun l hl => by
    induction l with
    | nil => exact .zero
    | cons a l ih => exact .box (hl a List.mem_cons_self) (ih fun i hi => hl i (List.mem_cons_of_mem a hi))
  exact list _ fun i hi => h i (Finset.mem_toList.1 hi)
/-- 对h归纳得x∈𝒦 -/
theorem Span.isIntGtPow2 {𝒦:Set M.F} (span19:BoxSum 𝒦) (hS: ∀ x y,S x y → x ∈ 𝒦) (h:Span S x y):x ∈ 𝒦:= by
  induction h with
  | gen h => exact hS _ _ h
  | zero => exact span19.zero
  | smul c _ ih => exact span19.smul c _ ih
  | box _ _ ih ih' => exact span19.box _ ih _ ih'
namespace FlatSpan
variable (G:FlatSpan Ξ hyA2 ℬ S)
include G
/-- 对h归纳得y∈ℬ -/
theorem smsMem (h:Span S x y):y ∈ ℬ:= by
  induction h with
  | gen h => exact G.mem _ _ h
  | zero => exact G.flat.zero
  | smul c _ ih => exact G.flat.smul c _ ih
  | box _ _ ih ih' => exact G.flat.box _ ih _ ih'
/-- 对h归纳得cPair v y≤cPair u x -/
private theorem genSmulLe {u v:M.F} (hvAux:v ∈ ℬ) (huv: ∀ x y,S x y → cPair v y ≤ cPair u x) (h:Span S x y) :
    cPair v y ≤ cPair u x:= by
  induction h with
  | gen h => exact huv _ _ h
  | zero => simp
  | smul c _ ih => rw [matE2,matE2]; exact mul_le_mul_of_nonneg_left ih c.2
  | box h h' ih ih' =>
    rw [G.flat.add _ (G.smsMem h) _ (G.smsMem h') v hvAux]
    exact (add_le_add ih ih').trans (matBd _ _ _)
/-- 改写得cPair y y'≤cPair x x' -/
theorem memLe (h:Span S x y) (h':Span S x' y'):cPair y y' ≤ cPair x x' :=
  G.genSmulLe (G.smsMem h) (fun a b hab => by
    rw [matE y,matE x]
    exact G.genSmulLe (G.mem a b hab) (fun c d hcd => G.ge a b c d hab hcd) h) h'
/-- 对h归纳得IsAsymptotic Ξ x y -/
theorem genRefl (h:Span S x y):IsAsymptotic Ξ x y:= by
  induction h with
  | gen h => exact G.opTgt _ _ h
  | zero => exact IsAsymptotic.reflA Ξ 0
  | smul c _ ih => exact ih.smul c
  | box h h' ih ih' =>
    exact (mat107 G.topA (G.comapBdL _ (G.smsMem h)) (G.comapBdL _ (G.smsMem h')) ih ih').2 (G.memLe h h')
/-- 双向比较得cPair x x'=cPair y y' -/
theorem leAntisymmBdEq (h:Span S x y) (h':Span S x' y'):cPair x x' = cPair y y' :=
  le_antisymm (mat107 G.topA (G.comapBdL _ (G.smsMem h)) (G.comapBdL _ (G.smsMem h')) (G.genRefl h) (G.genRefl h')).1
    (G.memLe h h')
/-- 改写证环化简得x=x' -/
theorem xE23 (h:Span S x y) (h':Span S x' y):x = x':= by
  refine dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 ?_)
  rw [intIoi, ← matEqPow, ← matEqPow,G.leAntisymmBdEq h h,G.leAntisymmBdEq h' h',G.leAntisymmBdEq h h']
  ring
/-- 验证条件集满足SmulInfixl -/
theorem spanA5:SmulInfixl {x | ∃ y,Span S x y} where
  zero:= ⟨0, .zero⟩
  smul:= fun c _ ⟨_,h⟩ => ⟨_,h.smul c⟩
  box:= fun _ ⟨_,h⟩ _ ⟨_,h'⟩ => ⟨_,h.box h'⟩
  add:= fun _ ⟨_,h⟩ _ ⟨_,h'⟩ _ ⟨_,hz⟩ => by
    rw [G.leAntisymmBdEq hz (h.box h'),G.leAntisymmBdEq hz h,G.leAntisymmBdEq hz h',
      G.flat.add _ (G.smsMem h) _ (G.smsMem h') _ (G.smsMem hz)]
end FlatSpan
end APF.ResGeo
end
end

/- P.M68071 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA CAT0
variable {K:Type} [Field K] {W:GsGeo K} {Γ Δ:Type}
/-- 在点与超平面中选取I -/
theorem Loc.exElimInrSr {Z:MSS → Γ} (h:Loc Z): ∃ I,SampPart.IsSuppOn (Setoid.ker Z) I :=
  h.imp fun _ => dependsIffInr.1
/-- 比较ker在Z和Z'处 -/
theorem setoidBd2 {Z:MSS → Γ} {Z':MSS → Δ} (h:DetBy Z' Z):Setoid.ker Z ≤ Setoid.ker Z' :=
  fun _ _ e => h _ _ e
/-- 用外延性，将Setoid.ker化为交 -/
theorem setoid9 (Z:MSS → Γ) (Z':MSS → Δ):Setoid.ker (pairV Z Z') = Setoid.ker Z ⊓ Setoid.ker Z' :=
  Setoid.ext fun _ _ => Prod.ext_iff
/-- 推出partEnt I (Setoid.ker Z)=H Z -/
theorem partentropy {Z:MSS → Γ} {I:Finset MAI} (h:SampPart.IsSuppOn (Setoid.ker Z) I):partEnt I (Setoid.ker Z) = H Z :=
  (setoid13 (dependsIffInr.2 h)).symm
/-- 推出g•W.F x=W.F (x.move g.1) -/
theorem move2 (g:MixRen) {x:PathP MAI} (h:x.FSF):g • W.F x = W.F (x.move g.1):= W.moveE g h
/-- 推出(PathP.F (Setoid.ker Z)).FSF -/
theorem setoidKer {Z:MSS → Γ} (h:Loc Z):(PathP.F (Setoid.ker Z)).FSF:= h.exElimInrSr.imp fun _ => PathP.zeroLeOneMove
/-- 将数乘写作entF值 -/
theorem locE (g:MixRen) {Z:MSS → Γ} (h:Loc Z):g • entF W Z = entF W (moveVar g Z):= by
  rw [entF,entF,move2 g (setoidKer h),PathP.move6,setoidEqInr]
/-- 双向比较得entF W Z=entF W Z' -/
theorem leBdEq {Z:MSS → Γ} {Z':MSS → Δ} (h:DetBy Z Z') (h':DetBy Z' Z):entF W Z = entF W Z':= by
  rw [entF,entF,le_antisymm (setoidBd2 h') (setoidBd2 h)]
/-- 改写得StabFix Z (entF W Z) -/
theorem smMat3 {Z:MSS → Γ} (h:Loc Z):StabFix Z (entF W Z):= fun g hg => by rw [locE g h,hg]
/-- 验证点与超平面的Eqv -/
theorem eqvSm [Fintype Γ]:Eqv (entF W:(MSS → Γ) → W.M.F):= fun g _ hE => locE g hE.1
/-- 改写证entF为零 -/
theorem valEqZero20 (c:Γ):entF W (fun _ => c) = 0:= by
  rw [entF,show Setoid.ker (fun _:MSS => c) = ⊤ from top_le_iff.1 fun _ _ _ => rfl]
  exact W.valEqZero25
/-- 将幂写作H值 -/
private theorem setoid29 {Z:MSS → Γ} (h:Loc Z):(PathP.F (Setoid.ker Z)).norm^2 = H Z:= by
  obtain ⟨I,hI⟩:= h.exElimInrSr
  rw [(PathP.zeroLeOneMove hI).normEqBd,(PathP.valBdE5 hI le_rfl).2,partentropy hI]
/-- 核对rankMes与gaussianReal相等 -/
theorem rankgs {Z:MSS → Γ} (h:Loc Z):(entF W Z).rankMes = ProbabilityTheory.gaussianReal 0 (H Z).toNNReal:= by
  refine L2F.mesIciEq _ fun a => ?_
  have map:= ProbabilityTheory.gaussianReal_map_const_mul (μ:= 0) (v:= 1) (PathP.F (Setoid.ker Z)).norm
  rw [mul_zero,mul_one] at map
  rw [entF,FMS.subCardEq,W.stepEqNorm (setoidKer h),gsReal, ← setoid29 h,Real.toNNReal_of_nonneg (sq_nonneg _),
    ← map,map_measureReal_apply (by fun_prop) measurableSet_Ici]
  rfl
/-- 改写得radius (entF W Z)^2=H Z -/
theorem radiusentropy {Z:MSS → Γ} (h:Loc Z):radius (entF W Z)^2 = H Z:= by
  rw [entF,(W.normE (setoidKer h)).2,setoid29 h]
/-- 将cPair值化为H Z' -/
theorem coneDetermined {Z:MSS → Γ} {Z':MSS → Δ} (h:Loc Z) (h':DetBy Z' Z) :
    cPair (entF W Z) (entF W Z') = H Z':= by
  obtain ⟨I,hI⟩:= h.exElimInrSr
  have chain:= PathP.valBdE5 hI (setoidBd2 h')
  rw [entF,entF,W.mat249 chain.1,chain.2,partentropy (hI.trans (setoidBd2 h'))]
/-- 以平方根项估计距离 -/
theorem distadd {Z:MSS → Γ} {Z':MSS → Δ} (h:Loc Z) (h':Loc Z') :
    dist (entF W Z) (entF W Z') ≤ √(H (pairV Z Z')-H Z') + √(H (pairV Z Z')-H Z):= by
  obtain ⟨I,hI⟩:= (h.evalEqZero h').exElimInrSr
  have h₁:SampPart.IsSuppOn (Setoid.ker Z) I:= hI.trans ((setoid9 Z Z').le.trans inf_le_left)
  have h₂:SampPart.IsSuppOn (Setoid.ker Z') I:= hI.trans ((setoid9 Z Z').le.trans inf_le_right)
  rw [← partentropy hI, ← partentropy h₁, ← partentropy h₂,setoid9]
  exact W.distLeReal h₁ h₂
/-- 构造entF所需见证 -/
theorem entropyindep {Z:MSS → Γ} {Z':MSS → Δ} (h:Indep Z Z') :
    entF W (pairV Z Z') = (APF.RMA.box (entF W Z) (entF W Z')) ∧ cPair (entF W Z) (entF W Z') = 0:= by
  have loc:= h.1.evalEqZero h.2.1
  obtain ⟨I,hI⟩:= loc.exElimInrSr
  have h₁:SampPart.IsSuppOn (Setoid.ker Z) I:= hI.trans ((setoid9 Z Z').le.trans inf_le_left)
  have h₂:SampPart.IsSuppOn (Setoid.ker Z') I:= hI.trans ((setoid9 Z Z').le.trans inf_le_right)
  have suppE:cPair (entF W Z) (entF W Z') = 0:= by
    have sq:dist (entF W Z) (entF W Z')^2 = _:= W.distEqMul5 h₁ h₂
      (.inr (.inr (by rw [← setoid9,partentropy hI,partentropy h₁,partentropy h₂,h.H])))
    rw [← setoid9,partentropy hI,partentropy h₁,partentropy h₂,h.H,intIoi,radiusentropy h.1,radiusentropy h.2.1] at sq
    linarith
  have sum:radius (APF.RMA.box (entF W Z) (entF W Z'))^2 = H Z+H Z':= by
    rw [powEqMat,radiusentropy h.1,radiusentropy h.2.1,suppE,mul_zero,add_zero]
  refine ⟨wId ((sq_le_sq₀ (valNN _) (valNN _)).1 ?_) ?_,suppE⟩
  · rw [sum,radiusentropy loc,h.H]
  · rw [sum,coneDetermined loc fun _ _ e => congrArg Prod.fst e,coneDetermined loc fun _ _ e => congrArg Prod.snd e]
/-- 合并rankMes与mom1的条件 -/
theorem actIndEq (g:MixRen) (y:W.M.F):(g • y).rankMes = y.rankMes ∧ (g • y).mom1 = y.mom1 :=
  ⟨L2F.stepIdEq _ (W.rank_act g Unit) (W.act.hom g).appEqTop y,W.sgMatEq g y⟩
/-- 用h推出L2F.stepCan -/
theorem indStep (g:MixRen) {n n' y:W.M.F} (h:L2F.stepCan n n' y):L2F.stepCan (g • n) (g • n') (g • y):= fun a => by
  have ind:L2F.ofLatEl ((g • y).step a) = g • L2F.ofLatEl (y.step a) :=
    (L2F.stepIteEq _ (W.rank_act g Unit) (W.act.hom g).appEqTop _).symm
  rw [L2F.PairingsAt,ind,mat11,mat11]
  exact h a
/-- 改写得L2F.IsOpp (g•n) (g•n') -/
theorem setoidA13 (g:MixRen) {n n':W.M.F} (h:L2F.IsOpp n n'):L2F.IsOpp (g • n) (g • n'):= by
  rw [L2F.IsOpp, ← isoWithEq,h,valEqZero4]
end APF.ResGeo
end
end
