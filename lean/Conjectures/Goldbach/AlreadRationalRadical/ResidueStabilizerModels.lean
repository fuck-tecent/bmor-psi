import Conjectures.Goldbach.AlreadRationalRadical.ModularIntersectionQuotients
import Conjectures.Goldbach.AlreadRationalRadical.LiftedCoordinateForms
import Conjectures.Goldbach.AlreadRationalRadical.ReductionDistanceEstimates

/-! 在模素数坐标上构造满足指标约束的模型，用稳定子投影比较局部取值。
Project 11, Apache 2.0. Adapted for 4.36. Alpöge, anonymous collaborator and Claude. Readable edition by Andrew V. Sutherland. -/

section
open scoped NNReal
namespace APF.ResGeo.OneIco
variable {p:ℕ} {η l:ℝ}
/-- 验证mul113 -/
private theorem mul113 (h:WinOK p η l) {α:ℝ≥0} (hα:α ≤ 1) {k:ℕ} (hk:2*Real.exp (winMass η) ≤ k*α)
    {γ:ℝ → ℝ≥0} (e: ∀ μ,(γ μ:ℝ) = lo η l*α*winInd η l μ) (μ:ℝ) :
    (γ μ = 0 ∨ 2*μ ≤ k*(γ μ:ℝ) ∧ (γ μ:ℝ) ≤ μ) ∧
      (expEqPow2 k γ μ:ℝ) = (k*α*lo η l-μ)*winInd η l μ ∧ (exDifferentiableExp γ μ:ℝ) = μ*winInd η l μ:= by
  have existsToAlgebraIsIntegral:= valPos9 h
  by_cases hw:μ ∈ window η l
  · have e₁:(γ μ:ℝ) = lo η l*α:= by simpa [indicatorEqOne hw] using e μ
    have two:2*μ ≤ k*(γ μ:ℝ):= by
      have:= mul_le_mul_of_nonneg_left hk existsToAlgebraIsIntegral.le
      have:= hw.2.trans_eq (exp21 h)
      rw [e₁]
      linarith
    obtain ⟨a,b⟩:= mul124 (existsToAlgebraIsIntegral.trans hw.1) two
    refine ⟨.inr ⟨two,e₁ ▸ (mul_le_of_le_one_right existsToAlgebraIsIntegral.le hα).trans hw.1.le⟩, ?_, ?_⟩
    · rw [a,e₁,indicatorEqOne hw,NNReal.coe_one]
      ring
    · rw [b,indicatorEqOne hw,NNReal.coe_one,    mul_one]
  · have e₀:γ μ = 0:= by simpa [indicatorEqZero hw] using e μ
    simp [e₀,toNNRealToNNRealLeIffLeCoeEq (k     := k) e₀,indicatorEqZero hw]
end APF.ResGeo.OneIco
end
/- P.M59694 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.PPM.EqvCone
open RMA CAT0 ResGeo ResGeo.LevelLift
variable {p:ℕ} [Fact p.Prime] {W:ResGG p} {j:ℕ} {η l η' l':ℝ} {D:DigMod W} {G:PPF W j}
variable {pr36 pr37:ℝ → ℝ≥0} {S:Set ℝ}
/-- 验证aevalId17L -/
theorem aevalId17L (hb:PrIndicator p η' l' pr36 pr37) (h':ResGeo.WinOK p η' l') (hA:window η' l' ⊆ S) (i:ℕ) {μ:ℝ}
    (hμ:μ ∈ Set.Ico (1:ℝ) p) :
    liftWt η l j (eval8 p l') (S.indicator pr36) i μ-ResGeo.eval4 η' l' = liftWt η l j (hiEndNNReal η' l') (windowTent η' l') i μ ∧
      liftWt η l j (eval8 p l') (S.indicator pr37) i μ-ResGeo.eval4 η' l' = liftWt η l j (hiEndNNReal η' l') 0 i μ:= by
  obtain ⟨v₁,v₂⟩:= hb.val μ hμ
  have plus:S.indicator pr36 μ-ResGeo.eval4 η' l' = windowTent η' l' μ:= by
    by_cases hS:μ ∈ S
    · rwa [Set.indicator_of_mem hS]
    · have z:windowTent η' l' μ = 0:= nonpos_iff_eq_zero.1 (not_lt.1 fun e => hS (hA ((h'.memLowLe μ).2.1 e)))
      simp [hS,z]
  have minus:S.indicator pr37 μ-ResGeo.eval4 η' l' = 0:= by
    by_cases hS:μ ∈ S <;> simp [hS,tsub_eq_zero_of_le v₁]
  rw [vojtaEqAr h']
  by_cases hw:μ ∈ window η l
  · rcases lt_trichotomy i j with lt | rfl | gt
    · simp [liftWt,winInd,ite_apply,hw,lt,lt.ne]
    · simp [liftWt,winInd,ite_apply,hw,plus,minus]
    · simp [liftWt,winInd,ite_apply,hw,gt.ne',gt.not_gt]
  · by_cases i₀:i = 0 <;> simp [liftWt,winInd,ite_apply,hw,i₀,plus,minus]
variable [W.IsDense]
variable (D) in
/-- 核对box条件 -/
theorem indicator11 (hb:PrIndicator p η' l' pr36 pr37) (h:ResGeo.WinOK p η l) (hS:MeasurableSet S) (c:ℝ≥0)
    {X Y:MSS → ZMod (p^(j+1))} (hE:LocU (pairV X Y)) :
    (APF.RMA.box (c • oneMod13 D η l j X Y) (indicatorMod D η l j (S.indicator fun _ => l'.toNNReal) (oneMod5 p) X Y (6:ZMod p))) =
      (APF.RMA.box (liftFil D η l j c (S.indicator pr36) (natNeEval2 1 6 X Y)) (liftFil D η l j c (S.indicator pr37) (natNeEval2 1 2 X Y))):= by
  have hw:MeasurableSet (window η l):= measurableSet_Ioo
  have powMemMem:= zIffBij one_ne_zero 6 hE
  have e:natNeEval2 (-4) 1 Y (natNeEval2 1 6 X Y) = natNeEval2 1 2 X Y:= funext fun ω => by
    simp only [natNeEval2,Equiv.apply_symm_apply]
    congr 1
    module
  have hNegNeZero:= zIffBij (neg_ne_zero.2 (zNeZero6 h)) 1 (smHA powMemMem)
  rw [e] at hNegNeZero
  have hComapEqHB:= smHA hNegNeZero
  obtain ⟨u,u', -⟩:= indepIff.1 hComapEqHB
  let ω:ℕ → ℝ → ℝ≥0:= fun i => if i < j then winInd η l else 0
  have hω: ∀ i,IsBddWt p (ω i):= fun i => by
    dsimp only [ω]
    split_ifs
    exacts [indicatorBase2 η l,IsBddWt.const 0]
  have one: ∀ {m:ℕ} {a:ℝ → ℝ≥0},IsBddWt p a → ∀ i,IsBddWt p (if i = m then a else 0):= fun ha i => by
    split_ifs
    exacts [ha,IsBddWt.const 0]
  have coneMemNe: ∀ a:ℝ → ℝ≥0,liftWt η l j c a = c • ω +
      ((fun i => if i = 0 then a*(1-winInd η l) else 0)+fun i => if i = j then a*winInd η l else 0):= fun a => by
    funext i
    rw [liftWt,add_assoc]
    simp [ω]
  have V:oneMod13 D η l j X Y = (APF.RMA.box (digitFil D (j+1) ω (natNeEval2 1 6 X Y)) (digitFil D (j+1) ω (natNeEval2 1 2 X Y))):= by
    rw [oneMod13,windowFil,spanRangeE5 j.le_succ (fun _ => indicatorBase2 η l) (indepIff.1 hE).1,
      spanRangeE5 j.le_succ (fun _ => indicatorBase2 η l) (indepIff.1 hE).2.1,
      ← spanRangeEq2 D hω hω (fun _ _ _ => le_rfl) hE one_ne_zero 6,boxMidEqL,boxMidEqL (digitFil D _ ω (natNeEval2 1 6 X Y)),
      ← e,spanRangeEq2 D hω hω (fun _ _ _ => le_rfl) (smHA powMemMem) (neg_ne_zero.2 (zNeZero6 h)) 1]
  have p₁:= hb.hp.indicatorA (hS.diff hw)
  have p₂:= hb.hm.indicatorA (hS.diff hw)
  have p₃:= hb.hp.indicatorA (hS.inter hw)
  have p₄:= hb.hm.indicatorA (hS.inter hw)
  have hc: ∀ i,IsBddWt p ((c • ω) i):= fun i => (hω i).smul c
  have add: ∀ {γ δ:ℕ → ℝ → ℝ≥0},(∀ i,IsBddWt p (γ i)) → (∀ i,IsBddWt p (δ i)) → ∀ i,IsBddWt p ((γ+δ) i) :=
    fun hγ hδ i => (hγ i).add (hδ i)
  rw [liftFil,liftFil,coneMemNe,coneMemNe]
  simp only [indicator5]
  rw [(addEqMat D hc hc (add (one p₁) (one p₃)) (add (one p₂) (one p₄)) hComapEqHB).1,
    (addEqMat D (one p₁) (one p₂) (one p₃) (one p₄) hComapEqHB).1,
    (spanRange hω hω c u).2.1,(spanRange hω hω c u').2.1, ← boxE, ← V,
    indicatorE2 D j.succ_pos _ u,indicatorE2 D j.succ_pos _ u',indicatorE2 D j.lt_succ_self _ u,
    indicatorE2 D j.lt_succ_self _ u',indicatorMod,(indicator5 _ _).1,(indicator5 _ _).2,
    hb.indicatorE D (hS.diff hw) (zMod17 hE j.succ_pos),hb.indicatorE D (hS.inter hw) (zMod17 hE j.lt_succ_self),
    zModE14 _ _ _ _ j.succ_pos,zModE14 _ _ _ _ j.succ_pos,zModE14 _ _ _ _ j.lt_succ_self,zModE14 _ _ _ _ j.lt_succ_self]
  rfl
variable {O:LiftingModel D η l G} (h:ResGeo.WinOK p η l) (hG:IsGoodRule D η l j G)
include h hG
/-- 验证evalEqMap -/
theorem evalEqMap (hb:PrIndicator p η' l' pr36 pr37) (hS:MeasurableSet S) {x:PPF W (j+1)}
    (hx:O.Lift l'.toNNReal (S.indicator fun _ => l'.toNNReal) x) {g:stabPow p j} (hg:Base g) :
    MvPBall O (eval8 p l') (S.indicator pr36) (S.indicator pr37) (fibZMod p (oneMod5 p)
      (lab x (fun E => l'.toNNReal • G.up (j+1) E) (evenFm (column g 0)) (evenFm (column g 1))) (6:ZMod p)):= by
  have hE:= smRk g zero_ne_one
  have ny:= eqvSmulGt (O.lift2 h hG).ctrEqv l'.toNNReal
  have fix: ∀ v:OnePoint (ZMod p),StabFix (pairV (evenFm (column g 0)) (evenFm (column g 1)))
      (lab x (fun E => l'.toNNReal • G.up (j+1) E) (evenFm (column g 0)) (evenFm (column g 1)) v):= fun v =>
    (smMat18 hx.ctrEqv.eqv ny.eqv (zInfty hE v).1).mono (zInfty hE v).2.1
  refine ⟨((smMat36 _).fib _ _ _ fun v _ => fix v).mono hg.rootConjecture,finsuppSingle5 hg.sp ?_, ?_, ?_, ?_⟩
  · have:= AtTopMat.rHBd h hG (oneMod5 p) (fun v _ => (hx.finsuppEqZMod h hG g v).1) (6:ZMod p)
    convert this using 1
    rw [finsuppEqFinsupp zero_ne_one,eval8,Finset.sum_const,smul_add,Finsupp.smul_single,Finsupp.smul_single]
    simp
  · rw [hx.labEqCard h hG,hb.evalEqMap _ _ _ _ (liZMod g zero_ne_one) S hS,hg.zEqFinsupp4,hg.zEqFinsupp2,
      rk2 O h hG g zero_ne_one,leModEq h hG g 1 _ _ hg.sp, ← rk2 O h hG 1 zero_ne_one]
    rfl
  · have n₁:= (hx.spanGeMat h hG hE (oneMod5 p) (card4 h).ge (zNotMem h)).1
    have n₂:= isUnitEqDom D (by linarith [h.seven_le]) hE (isUnitMod h)
      (exactsConst (η:= η) (l:= l) (j:= j) (ϱ:= eval8 p l') (hb.hp.indicatorA hS))
      (exactsConst (η:= η) (l:= l) (j:= j) (ϱ:= eval8 p l') (hb.hm.indicatorA hS))
    have e:= (spanUniv (W:= W) (finCasesGt2 hE) _ (isUnitMod h)).1
    rw [spanUniv4,spanUniv4,span6,span6,hg.lEqZero,hg.single11] at e
    rw [indicator11 D hb h hS _ hE,spanUniv4,span6] at n₁
    rw [hg.lEqZero,hg.single11] at n₂
    simp only [matZMod13,Matrix.of_apply,Matrix.cons_val',Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.cons_val_fin_one,zEqOne2,zModEqC] at n₂
    rw [matMod2,e]
    exact valStrictBd3 n₁ (leTransEq3 n₂)
  · obtain ⟨-, powMemMem,iA⟩:= indepIff.1 (smZMod19 (p:= p) (j:= j))
    have i:= iA.mono hg.rootConjecture fun _ _ e => e
    have u₃:= indepIff.2 ⟨hE,powMemMem,i⟩
    obtain ⟨eqv51, -, iX⟩:= indepIff.1 (u₃.comp (uniqueSymmApply (Equiv.prodAssoc _ _ _)) :
      LocU (pairV (evenFm (column g 0)) (pairV (evenFm (column g 1)) (smZMod6 p j 2))))
    obtain ⟨τ,t₁,t₂⟩:= locE5 eqv51 iX fun z => Equiv.addRight z.2
    have tX: ∀ ω,evenFm (column g 0) (τ.1.symm ω) = evenFm (column g 0) ω+smZMod6 p j 2 ω:= congrFun t₁
    have algebraMapTrace: ∀ ω,evenFm (column g 1) (τ.1.symm ω) = evenFm (column g 1) ω:= fun ω => congrArg Prod.fst (congrFun t₂ ω)
    have tA:moveVar τ (smZMod6 p j 2) = smZMod6 p j 2:= funext fun ω => congrArg Prod.snd (congrFun t₂ ω)
    refine ⟨τ, ?_, ?_,tA, ?_⟩
    · rw [hg.smZModId4]; funext ω; simp only [Function.comp_apply,tX,algebraMapTrace]; ring
    · rw [hg.smMod5]; funext ω; simp only [Function.comp_apply,tX,algebraMapTrace]; ring
    rw [boxMidEqL,eval8, ← card24 powMemMem i.symm _ _ fun v _ => fix v]
    refine (smMatMem {τ}).fib _ _ _ (fun v hvAux _ e => ?_) τ rfl
    obtain ⟨s, -, rfl⟩:= Finset.mem_map.1 hvAux
    obtain ⟨affA,fL, -⟩:= zInfty hE (s:OnePoint (ZMod p))
    obtain ⟨hIndepIff_7,hIndepIff_10, -⟩:= indepIff.1 affA
    have hEvalEqBy:moveVar τ (oneMod (evenFm (column g 0)) (evenFm (column g 1)) (s:OnePoint (ZMod p))) =
        fun ω => oneMod (evenFm (column g 0)) (evenFm (column g 1)) (s:OnePoint (ZMod p)) ω+smZMod6 p j 2 ω:= by
      funext ω; simp only [oneMod,Function.comp_apply,tX,algebraMapTrace]; ring
    rw [e,Function.Embedding.coeFn_mk,lab,isoWithEq,isoWithEq,hx.ctrEqv.eqv τ _ hIndepIff_7,ny.eqv τ _ hIndepIff_10,smul_comm,locE τ powMemMem.1,
      tA,hEvalEqBy,show moveVar τ (oneMod2 (evenFm (column g 0)) (evenFm (column g 1)) (s:OnePoint (ZMod p))) = _ from funext algebraMapTrace,
      boxMidEqL (x _),boxMidEqL (x _)]
    exact add36 hx.ctrEqv.eqv hx.le (indepIff.2 ⟨affA,powMemMem,i.mono fL fun _ _ e => e⟩) (ny.isCentered _ hIndepIff_10)
      (ny.eqv.evalEqU hIndepIff_10)
end APF.PPM.EqvCone
end
end

/- P.M76111 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.PPM.EqvCone
open RMA CAT0 ResGeo ResGeo.LevelLift
variable {p:ℕ} [Fact p.Prime] {W:ResGG p} {j:ℕ} {η l η' l':ℝ} {D:DigMod W} {G:PPF W j}
/-- 定义zModMod -/
def zModMod (O:LiftingModel D η l G) (η' l':ℝ) (a b:VecPow p j):O.T.N.F :=
  (APF.RMA.box (hiEndNNReal η' l' • (APF.RMA.box (O.G' a) (O.G' b))) (O.Z.F (windowTent η' l') (reduceP a)))
/-- 定义smZMod27 -/
def smZMod27 (D:DigMod W) (η l:ℝ) (j:ℕ) (η' l':ℝ):W.M.F :=
  (APF.RMA.box (liftFil D η l j (hiEndNNReal η' l') (windowTent η' l') (smZMod6 p j 0)) (liftFil D η l j (hiEndNNReal η' l') 0 (smZMod6 p j 1)))
variable [W.IsDense] (O:LiftingModel D η l G) (h:ResGeo.WinOK p η l) (hG:IsGoodRule D η l j G)
include h hG
/-- 把幂化为和 -/
theorem powEqMes2:radius (zModMod O η' l' (bVec 0) (bVec 1))^2 =
    hiEndNNReal η' l'^2*(2*(j*winMass η)) + ∫ μ,(windowTent η' l' μ*windowTent η' l' μ:ℝ) ∂logMes p:= by
  rw [zModMod,powEqMat,val3,mul_pow,powEqMul11 O h hG, ← matEqPow (O.Z.F _ _),
    O.Z.matEqInt (unfoldProp η' l') (unfoldProp η' l') (zNeZero2 0),O.castGtNeSec h hG,mat4,
    ((succ3 O h hG (zNeZero2 0) (zNeZero2 1)).coneMemNe (unfoldProp η' l')).1 _ (zNeZero2 0)]
  ring
omit hG in
/-- 把幂化为和 -/
theorem smEqMes:radius (smZMod27 D η l j η' l')^2 =
    hiEndNNReal η' l'^2*(2*(j*winMass η)) + ∫ μ,(windowTent η' l' μ*windowTent η' l' μ:ℝ) ∂logMes p:= by
  have zero:IsBddWt p 0:= IsBddWt.const 0
  rw [← matEqPow,smZMod27,liftFil,liftFil,(addEqMat D (exactsConst (unfoldProp η' l')) (exactsConst zero)
    (exactsConst (unfoldProp η' l')) (exactsConst zero) (generalMod zero_ne_one).valE2).2, ← liftFil, ← liftFil,
    matEqMes h (unfoldProp η' l') (unfoldProp η' l') (generalMod2 0).valE2,matEqMes h zero zero (generalMod2 1).valE2]
  simp
  ring
variable {O} (h':ResGeo.WinOK p η' l') {pr36 pr37:ℝ → ℝ≥0} {S:Set ℝ} {u:W.M.F}
include h'
/-- 核对G条件 -/
theorem finsuppSingleEval (hu:AtTopMat G 1 (finsuppSingle6 {0,1} (eval8 p l')) u) (i:ℕ) :
    AtTopMat G 1 (finsuppSingle6 {0,1} (hiEndNNReal η' l')) (smMat j (ResGeo.eval4 η' l') u i):= by
  refine finsuppSingle5 (finsuppSingleEq i) ?_
  have e:finsuppSingle6 {0,1} (hiEndNNReal η' l') = finsuppSingle6 {0,1} (eval8 p l') +
      (ResGeo.eval4 η' l':ℝ) • (Finsupp.single 0 (-1)+Finsupp.single 1 (-1)):= by
    rw [finsuppEqFinsupp zero_ne_one,finsuppEqFinsupp zero_ne_one,vojtaEqAr h',smul_add,add_add_add_comm]
    simp
  rw [e]
  exact (finsuppSingle5 (finsuppSingleEq i).symm hu).box h hG ((finsuppSingle10 h hG i).smul (ResGeo.eval4 η' l'))
/-- 幂的上界 -/
theorem finLeInfPlace (hb:PrIndicator p η' l' pr36 pr37) (hS:MeasurableSet S) (hA:window η' l' ⊆ S)
    (hu:MvPBall O (eval8 p l') (S.indicator pr36) (S.indicator pr37) u) (i:ℕ) :
    radius (zModMod O η' l' (bVec 0) (bVec 1))^2 ≤ cPair (O.embed (smMat j (ResGeo.eval4 η' l') u i)) (zModMod O η' l' (bVec 0) (bVec 1)):= by
  have hψ:= unfoldProp (p:= p) η' l'
  have g₀:= generalMod (p:= p) (j:= j) zero_ne_one
  obtain ⟨u₀,u₁,ind⟩:= indepIff.1 g₀.valE2
  have comapBd:= succ3 O h hG (zNeZero2 0) (zNeZero2 1)
  set V:= (APF.RMA.box (O.G' (bVec 0)) (O.G' (bVec 1))) with hV
  set ψ:= O.Z.F (windowTent η' l') (reduceP (bVec 0:VecPow p j)) with hEvalEqZero_2
  set n:= smZMod24 W j (2*i+2) (2*i+3) with hn
  have n₁: -(2*(j*winMass η)) ≤ cPair (O.embed n) V:= by
    rw [hV,smMod2 O h hG zero_ne_one]
    refine le_trans (le_of_eq ?_) (matBd8 O _ _)
    have f₀:= (leMod h hG).eqv.evalEqU u₀
    have f₁:= (leMod h hG).eqv.evalEqU u₁
    have par:_+_ = _:= top4 (W:= W) (sr29 (sgMod i) (smMat18 (leMod h hG).eqv (leMod h hG).eqv g₀.valE2))
    rw [sgZEqMod,(sgMod i).top,matE,matE74 g₀.valE2 (f₀.mono (smInj _ _)) (f₁.mono (smInj2 _ _)),
      (entropyindep ind).1,mat27 ind (matH u₀.1) (smMat3 u₀.1) (smMat3 u₁.1) f₁,boxMidEqL,
      mat27 ind.symm (matH u₁.1) (smMat3 u₁.1) (smMat3 u₀.1) f₀,(hG.matGtBase h j.le_succ).2.2.2.2.1 _ u₀,
      (hG.matGtBase h j.le_succ).2.2.2.2.1 _ u₁] at par
    rw [matE]
    linarith
  have n₂: -∫ μ,(windowTent η' l' μ:ℝ) ∂logMes p ≤ cPair (O.embed n) ψ:= by
    have m₀:= (O.eNNRealLeMetric h hG hψ (sgZMod7 p j i) 0 0).2
    have m₁:= (O.eNNRealLeMetric h hG hψ (sgZMod7 p j i) 1 0).2
    rw [(rkEqSF i).2.2 0 (by omega) (by omega),O.castGtNeSec h hG] at m₀ m₁
    rw [hn, ← sgZEqMod,matTopEq _ zero_ne_one,LiftingModel.embed,
      (dist9 h hG O.T (xMem3 (finsuppSingle9 (G:= G) _ 0)) (xMem3 (finsuppSingle9 (G:= G) _ 1))).2.1,matE]
    refine le_trans (le_of_eq ?_) (matBd _ _ _)
    rw [matE,matE ψ,m₀,m₁]
    simp
  have c₁:eval8 p l'*(2*(j*winMass η)) ≤ cPair V (O.embed u):= by
    rw [hu.grA]
    refine le_trans ?_ ((add_le_add le_rfl (matBd _ _ _)).trans (matBd _ _ _))
    rw [matE2,matEqPow,powEqMul11 O h hG,(comapBd.coneMemNe (hb.hp.indicatorA hS)).1 _ (by simp),
      (comapBd.coneMemNe (hb.hm.indicatorA hS)).1 _ (by simp)]
    simp
  have c₂: ∫ μ,(windowTent η' l' μ*windowTent η' l' μ:ℝ) ∂logMes p+ResGeo.eval4 η' l' * ∫ μ,(windowTent η' l' μ:ℝ) ∂logMes p ≤
      cPair ψ (O.embed u):= by
    rw [hu.grA]
    refine le_trans ?_ ((add_le_add le_rfl (matBd _ _ _)).trans (matBd _ _ _))
    have hd:(Finsupp.single 0 1:FpSpace p) ≠ 0:= by simp
    have hθ:IsBddWt p fun _ => ResGeo.eval4 η' l':= IsBddWt.const _
    have add:= matBd (O.Z.F (windowTent η' l') (Finsupp.single 0 1)) (O.Z.F (windowTent η' l') (Finsupp.single 0 1))
      (O.Z.F (fun _ => ResGeo.eval4 η' l') (Finsupp.single 0 1))
    rw [← O.Z.add13 hψ hθ hd,O.Z.matEqInt hψ hψ hd,O.Z.matEqInt hψ hθ hd,O.Z.matEqInt hψ (hψ.add hθ) hd,
      integral_mul_const,mul_comm] at add
    rw [matE2,matE,hEvalEqZero_2,(comapBd.coneMemNe hψ).1 _ (zNeZero2 0),zEqFinsupp,
      O.Z.matEqInt hψ (hb.hp.indicatorA hS) hd,O.Z.matEqZero7 hψ (hb.hm.indicatorA hS) (liZMod2 zero_ne_one),
      mul_zero,zero_add,add_zero, ← O.castGtNeSec h hG]
    refine add.trans_eq (integral_congr_ae ?_)
    filter_upwards [show Set.Ico (1:ℝ) p ∈ ae O.Z.m from O.Z.icoEqZero] with μ hμ
    rw [Pi.add_apply,NNReal.coe_add]
    linarith [hb.indicatorEqAdd h' hA hμ]
  rw [smMat,LiftingModel.embed,(dist9 h hG O.T (xMem3 (finsuppSingle5 (finsuppSingleEq i).symm hu.finsuppSingle2))
    (xMem3 ((finsuppSingle10 h hG i).smul (ResGeo.eval4 η' l')))).2.1,O.T.huMatEq,powEqMes2 O h hG,matE]
  refine le_trans ?_ (matBd _ _ _)
  have b₁:= matBd (O.embed u) (hiEndNNReal η' l' • V) ψ
  have b₂:= matBd (O.embed n) (hiEndNNReal η' l' • V) ψ
  rw [matE2] at b₁ b₂
  rw [matE2,zModMod, ← hV, ← hEvalEqZero_2,matE _ (O.embed u),matE _ (O.embed n)]
  rw [matE] at c₁ c₂
  rw [vojtaEqAr h',NNReal.coe_add] at c₁
  have r:= (hiEndNNReal η' l').coe_nonneg
  have t:= (ResGeo.eval4 η' l').coe_nonneg
  linarith [mul_le_mul_of_nonneg_left c₁ r,mul_le_mul_of_nonneg_left b₂ t,mul_le_mul_of_nonneg_left n₂ t,
    mul_le_mul_of_nonneg_left n₁ (mul_nonneg t r)]
/-- sf3含grA及on -/
structure sf3 (O:LiftingModel D η l G) (η' l':ℝ) (u Φ:W.M.F):Prop where
  isUnitComap:Φ ∈ prodMapA G 1 {0,1} (hiEndNNReal η' l')
  grA:O.embed Φ = zModMod O η' l' (bVec 0) (bVec 1)
  on:RenamingDisjoint (flatA p j 0 1) Φ
  opTgt:IsAsymptotic (matMod2 W j) Φ (smZMod27 D η l j η' l')
  cut:StabFix (smZMod9 p j 0 1) Φ → evRange W (ResGeo.eval4 η' l') u = Φ
/-- 验证exLimSig -/
theorem exLimSig (hb:PrIndicator p η' l' pr36 pr37) (hS:MeasurableSet S) (hA:window η' l' ⊆ S)
    (hu:MvPBall O (eval8 p l') (S.indicator pr36) (S.indicator pr37) u): ∃ Φ,sf3 O η' l' u Φ:= by
  have hp:3 ≤ p:= by linarith [h.seven_le]
  have coneMemNe:= fun {a} (ha:IsBddWt p a) => exactsConst (η:= η) (l:= l) (j:= j) (ϱ:= eval8 p l') ha
  obtain ⟨C,up⟩:= logLeRk3 D hp (coneMemNe (hb.hp.indicatorA hS)) (coneMemNe (hb.hm.indicatorA hS)) (ResGeo.eval4 η' l') hu.fix hu.opTgt
    (ξ:= smZMod27 D η l j η' l') (by
      rw [smZMod27,liftFil,liftFil]
      congr 1
      · exact spanRangeEq D (exactsConst (unfoldProp η' l'))
          (fun i => (coneMemNe (hb.hp.indicatorA hS) i).midFldGt measurable_const)
          (fun i _ μ hμ => (aevalId17L hb h' hA i hμ).1.symm) (generalMod2 0).valE2
      · exact spanRangeEq D (exactsConst (IsBddWt.const 0))
          (fun i => (coneMemNe (hb.hm.indicatorA hS) i).midFldGt measurable_const)
          (fun i _ μ hμ => (aevalId17L hb h' hA i hμ).2.symm) (generalMod2 1).valE2)
  set finIdx:= zModMod O η' l' (bVec 0) (bVec 1)
  set β:ℕ → ℕ → W.M.F:= fun m N => grpOver (fun i => smMat j (ResGeo.eval4 η' l') u (m+i)) N with hβ
  choose r r₀ r₁ r₂ using up
  have finsuppSingle2: ∀ m N,AtTopMat G 1 (finsuppSingle6 {0,1} (hiEndNNReal η' l')) (β m N):= fun m N =>
    AtTopMat.mvPNeIsHom h hG (fun i => finsuppSingleEval h hG h' hu.finsuppSingle2 (m+i)) N
  have low: ∀ m N,radius finIdx^2 ≤ cPair (O.embed (β m N)) finIdx:= fun m N => by
    rw [hβ,LiftingModel.embed,grpOver4 h hG O.T fun i => xMem3 (finsuppSingleEval h hG h' hu.finsuppSingle2 (m+i))]
    exact cLeMat (fun i => finLeInfPlace h hG h' hb hS hA hu (m+i)) N
  have evalMemMul: ∀ m N,dist (O.embed (β m N)) finIdx^2+r m N^2 ≤ C/(N+1):= fun m N => by
    have:= r₁ m N
    rw [smEqMes h, ← powEqMes2 O h hG] at this
    rw [intIoi,matIdEq2]
    linarith [low m N]
  have ε:Tendsto (fun N:ℕ => √(C/(N+1))) atTop (𝓝 0):= by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat C |>.comp (tendsto_add_atTop_nat 1)).sqrt
  have hTendstoEqTendstoIffDistTendstoZero: ∀ m,Tendsto (fun N => O.embed (β m N)) atTop (𝓝 finIdx):= fun m => tendsto_iff_dist_tendsto_zero.2
    (squeeze_zero (fun _ => dist_nonneg) (fun N => Real.le_sqrt_of_sq_le (by nlinarith [evalMemMul m N])) ε)
  have iso: ∀ {x y},x ∈ sub15 G 1 → y ∈ sub15 G 1 → dist (O.embed x) (O.embed y) = dist x y:= fun hx hy =>
    (dist9 h hG O.T hx hy).1
  obtain ⟨Φ,lim⟩: ∃ Φ,Tendsto (β 0) atTop (𝓝 Φ):= by
    refine cauchySeq_tendsto_of_complete ?_
    have:= (hTendstoEqTendstoIffDistTendstoZero 0).cauchySeq
    rw [Metric.cauchySeq_iff] at this ⊢
    simpa only [iso (xMem3 (finsuppSingle2 0 _)) (xMem3 (finsuppSingle2 0 _))] using this
  have isUnitComap:Φ ∈ prodMapA G 1 {0,1} (hiEndNNReal η' l'):= mem_closure_of_tendsto lim (Eventually.of_forall (finsuppSingle2 0))
  have grA:O.embed Φ = finIdx:= by
    refine tendsto_nhds_unique (tendsto_iff_dist_tendsto_zero.2 ?_) (hTendstoEqTendstoIffDistTendstoZero 0)
    simpa only [iso (xMem3 (finsuppSingle2 0 _)) (prodMapA.uMem isUnitComap)] using tendsto_iff_dist_tendsto_zero.1 lim
  have lim': ∀ m,Tendsto (β m) atTop (𝓝 Φ):= fun m => tendsto_iff_dist_tendsto_zero.2 (by
    simpa only [← grA,iso (xMem3 (finsuppSingle2 m _)) (prodMapA.uMem isUnitComap)] using tendsto_iff_dist_tendsto_zero.1 (hTendstoEqTendstoIffDistTendstoZero m))
  have on:RenamingDisjoint (flatA p j 0 1) Φ:= fun γ I hγ hd => by
    obtain ⟨m,hm⟩:= atTopE (p:= p) (j:= j) I
    refine (cl2 {γ}).2.mem_of_tendsto (lim' m) (Eventually.of_forall fun N => ?_) γ rfl
    refine (grpOverMem _ N).2.2.2 _ ((cl2 {γ}).1.projSmul (cl2 {γ}).2) fun i _ _ e => ?_
    exact e ▸ boxZeroNeOne hu.fix _ (m+i) γ I hγ (Finset.disjoint_union_left.2 ⟨hd,hm _ (by omega)⟩)
  refine ⟨Φ,isUnitComap,grA,on,le_antisymm ?_ (distMesNonneg _ _ _),fun fix => ?_⟩
  · have t₁:= tendsto_iff_dist_tendsto_zero.1 lim
    have t₂:Tendsto (r 0) atTop (𝓝 0) :=
      squeeze_zero (r₀ 0) (fun N => Real.le_sqrt_of_sq_le (by nlinarith [evalMemMul 0 N])) ε
    refine ge_of_tendsto' (by simpa using (t₁.add t₂).add ε) fun N => ?_
    rw [dist_comm]
    exact r₂ 0 N Φ on
  · have pr: ∀ i,evRange W (ResGeo.eval4 η' l') u = stabProj (smZMod9 p j 0 1) (smMat j (ResGeo.eval4 η' l') u i):= fun i => by
      rw [iocE (sgMod i) hu.fix,sgZEqMod,smMat]
    have cone:= smMatCl (X:= W.M.F) (smZMod9 p j 0 1)
    have h₁:radius (evRange W (ResGeo.eval4 η' l') u)^2 ≤ cPair Φ (evRange W (ResGeo.eval4 η' l') u) :=
      cLeMat2 lim fun N => cLeMat (fun i => by rw [pr (0+i)]; exact (projE cone.1 cone.2 _).2.1.ge) N
    have h₂:= (projE cone.1 cone.2 (smMat j (ResGeo.eval4 η' l') u 0)).2.2.2.2 Φ fix
    have h₃:= finLeInfPlace h hG h' hb hS hA hu 0
    rw [← stabProj, ← pr 0] at h₂
    rw [show zModMod O η' l' (bVec 0) (bVec 1) = O.embed Φ from grA.symm,matIdEq2,
      (dist9 h hG O.T (xMem3 (finsuppSingleEval h hG h' hu.finsuppSingle2 0)) (prodMapA.uMem isUnitComap)).2.2] at h₃
    have h₄:= intIoi Φ (evRange W (ResGeo.eval4 η' l') u)
    exact (dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith) (sq_nonneg _)))).symm
end APF.PPM.EqvCone
end
end

/- P.M26204 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.PPM.EqvCone
open RMA CAT0 ResGeo ResGeo.LevelLift
variable {p:ℕ} [Fact p.Prime] {W:ResGG p} {j:ℕ} {η l η' l':ℝ} {D:DigMod W} {G:PPF W j}
variable [W.IsDense] {O:LiftingModel D η l G} (h:ResGeo.WinOK p η l) (hG:IsGoodRule D η l j G) {u Φ:W.M.F}
omit h hG in
/-- 推出IsPolar Φ -/
theorem sf3.top2 (hΦ:sf3 O η' l' u Φ):IsPolar Φ:= by
  obtain ⟨Ξ,hyA2,R⟩:= exSmMod W j 2
  have p₁:= exactsConst (η:= η) (l:= l) (j:= j) (ϱ:= hiEndNNReal η' l') (unfoldProp (p:= p) η' l')
  have p₂:= exactsConst (η:= η) (l:= l) (j:= j) (ϱ:= hiEndNNReal η' l') (IsBddWt.const (p:= p) 0)
  have g₀:= generalMod (p:= p) (j:= j) zero_ne_one
  have opTgt:IsAsymptotic Ξ Φ (smZMod27 D η l j η' l'):= (R.two 0 two_pos 1 one_lt_two zero_ne_one _ _ hΦ.on
    (g₀.renamingZ (smMat18 (spanRange5 p₁).eqv (spanRange5 p₂).eqv g₀.valE2))).trans hΦ.opTgt
  simpa using opTgt.top2 R.topA ((evalIffSmul R.topA).box _ (R.smZMod35 D p₁ two_pos) _ (R.smZMod35 D p₂ one_lt_two))
    (matH12 (spanRange5 p₁) (spanRange5 p₂) g₀.valE2) R.inv 0
include h hG
/-- 由sr3推得move -/
theorem sf3.move (hΦ:sf3 O η' l' u Φ) (g:stabPow p j):stabRenaming _ evenEmb g • Φ ∈ prodMapA G g {0,1} (hiEndNNReal η' l') ∧
    O.embed (stabRenaming _ evenEmb g • Φ) = zModMod O η' l' (column g 0) (column g 1) ∧ (matZMod2 g 0 1).sr3 (stabRenaming _ evenEmb g • Φ):= by
  refine ⟨by simpa using prodMapA.move h hG hΦ.isUnitComap g, ?_,by simpa [InrD.sr3,matZMod2] using hΦ.on⟩
  rw [LiftingModel.embed, ← sgEqMod, ← O.T.stepEq, ← LiftingModel.embed,hΦ.grA,zModMod,zModMod, ← eqvSubfldEq h hG g (zNeZero2 0),
    ← eqvSubfldEq h hG g (zNeZero2 1), ← O.actEqMove h hG (unfoldProp η' l') g (zNeZero2 0)]
  simp only [Action.smul,FMS.coneE,FMS.cone2]
/-- 验证add83 -/
theorem add83 (i:ℕ) :
    (APF.RMA.box (zModMod O η' l' (bVec 0+bVec (2*i+2)) (bVec 1+bVec (2*i+3))) (zModMod O η' l' (bVec (2*i+2)) (bVec (2*i+3)))) =
      (APF.RMA.box (zModMod O η' l' (bVec 0) (bVec 1)) (zModMod O η' l' (bVec (2*i+2)) (bVec (2*i+3)))):= by
  have hψ:= unfoldProp (p:= p) η' l'
  obtain ⟨b₀,b₁,b₂⟩:= rkEqSF3 (p:= p) (j:= j) i
  have b₃:= b₂ (2*i+2) (by omega) (by omega)
  have b₄:= b₂ (2*i+3) (by omega) (by omega)
  have comapBd: ∀ {a b:VecPow p j},reduceP a ≠ 0 → reduceP b ≠ 0 → O.Z.SuccCond (hiEndNNReal η' l' • (APF.RMA.box (O.G' a) (O.G' b))) :=
    fun ha hb => O.Z.succH.cone.smul _ _ (succ3 O h hG ha hb)
  have ind:= liZMod (sgZMod12 p j i) (a:= 0) (b:= 2*i+2) (by omega)
  have algebraicIndependentNeZero:LinearIndependent (ZMod p) ![reduceP (bVec 0:VecPow p j),reduceP (bVec (2*i+2):VecPow p j)] :=
    liZMod 1 (by omega)
  have V:= rkEqMod (O:= O) h hG (sgZMod12 p j i) 0 1 (2*i+2) (2*i+3)
  have V':= rkEqMod (O:= O) h hG 1 0 1 (2*i+2) (2*i+3)
  have flat:= (hG.matGtBase h j.le_succ).2.1
  have e:= single21 (leMod h hG) (leMod h hG) (leMod h hG).eqv (leMod h hG).eqv flat flat _ _
    ((generalMod zero_ne_one).evalEqZero (generalMod (a:= 2*i+2) (b:= 2*i+3) (by omega)) (disjoint3 (by omega))).valE2
  rw [b₀,b₃] at ind
  rw [b₀,b₁,b₃,b₄,evenFm,evenFm,fmEqSym,fmEqSym] at V
  rw [zModMod,zModMod,zModMod,indNeZeroEq hψ (comapBd (b₀ ▸ zNeZero _ 0) (b₁ ▸ zNeZero _ 1))
      (comapBd (zNeZero2 _) (zNeZero2 _)) ind (i:= 0) (by simp [zMod4,zEqFinsupp]) (by simp [zEqFinsupp]),
    indNeZeroEq hψ (comapBd (zNeZero2 _) (zNeZero2 _)) (comapBd (zNeZero2 _) (zNeZero2 _)) algebraicIndependentNeZero (i:= 0)
      (by simp [zEqFinsupp]) (by simp [zEqFinsupp]),zMod4,O.Z.add9 hψ algebraicIndependentNeZero, ← boxE, ← boxE,V]
  exact congrArg₂ (fun x y => (APF.RMA.box (hiEndNNReal η' l' • x) y)) ((congrArg O.embed e).trans V'.symm) rfl
/-- 化简证明flat -/
theorem sf3.flat (hΦ:sf3 O η' l' u Φ) (i:ℕ):(APF.RMA.box (stabRenaming _ evenEmb (sgZMod7 p j i*sgZMod13 p j i) • Φ) (stabRenaming _ evenEmb (sgZMod13 p j i) • Φ)) =
    (APF.RMA.box Φ (stabRenaming _ evenEmb (sgZMod13 p j i) • Φ)):= by
  obtain ⟨a₀,a₁, -⟩:= rkEqSF (p:= p) (j:= j) i
  obtain ⟨b₀,b₁,b₂⟩:= rkEqSF3 (p:= p) (j:= j) i
  obtain ⟨c₀,c₁, -⟩:= rkEqSF2 (p:= p) (j:= j) i
  have b₃:= b₂ (2*i+2) (by omega) (by omega)
  have b₄:= b₂ (2*i+3) (by omega) (by omega)
  have e₀:column (sgZMod7 p j i*sgZMod13 p j i) 0 = bVec 0+bVec (2*i+2):= by rw [rkIdId,c₀, ← a₀]
  have e₁:column (sgZMod7 p j i*sgZMod13 p j i) 1 = bVec 1+bVec (2*i+3):= by rw [rkIdId,c₁, ← a₁]
  obtain ⟨m₁,g₁, -⟩:= hΦ.move h hG (sgZMod7 p j i*sgZMod13 p j i)
  obtain ⟨m₂,g₂, -⟩:= hΦ.move h hG (sgZMod13 p j i)
  have disjointSpan:Disjoint ({0,1}:Finset ℕ) {2*i+2,2*i+3}:= by simp
  have m₃:= prodMapA.eval2 (coePairEq (e₀.trans b₀.symm) (e₁.trans b₁.symm)) m₁
  have m₄:= prodMapA.eval2 (coePairEq (c₀.trans b₃.symm) (c₁.trans b₄.symm)) m₂
  have hMaxEqLeTrans:= prodMapA.eval2 (coePairEq (g':= 1) c₀ c₁) m₂
  have sp:smSMon (sgZMod12 p j i) ({0,1} ∪ {2*i+2,2*i+3}) = smSMon 1 ({0,1} ∪ {2*i+2,2*i+3}):= by
    have one:= fun l (hl:l ∈ ({0,1} ∪ {2*i+2,2*i+3}:Finset ℕ)) => evalIffValBd (1:stabPow p j) hl
    have canonicalHeights_5:= fun l (hl:l ∈ ({0,1} ∪ {2*i+2,2*i+3}:Finset ℕ)) => evalIffValBd (sgZMod12 p j i) hl
    refine rangeEqEval ?_ ?_ <;>
      simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,or_imp,forall_and,forall_eq] at one canonicalHeights_5 ⊢
    · rw [b₀,b₁,b₃,b₄]
      exact ⟨⟨add_mem one.1.1 one.2.1,add_mem one.1.2 one.2.2⟩,one.2⟩
    · rw [b₀,b₁,b₃,b₄] at canonicalHeights_5
      exact ⟨⟨(Submodule.add_mem_iff_left _ canonicalHeights_5.2.1).1 canonicalHeights_5.1.1,
        (Submodule.add_mem_iff_left _ canonicalHeights_5.2.2).1 canonicalHeights_5.1.2⟩,canonicalHeights_5.2⟩
  rw [← dist_eq_zero, ← (dist9 h hG O.T (prodMapA.uMem (prodMapA.eval2 sp (prodMapA.box h hG disjointSpan m₃ m₄)))
      (prodMapA.uMem (prodMapA.box h hG disjointSpan hΦ.isUnitComap hMaxEqLeTrans))).1,(dist9 h hG O.T (prodMapA.uMem m₃) (prodMapA.uMem m₄)).2.1,
    (dist9 h hG O.T (prodMapA.uMem hΦ.isUnitComap) (prodMapA.uMem hMaxEqLeTrans)).2.1,dist_eq_zero]
  change (APF.RMA.box (O.embed _) (O.embed _)) = (APF.RMA.box (O.embed _) (O.embed _))
  rw [g₁,g₂,hΦ.grA,e₀,e₁,c₀,c₁,add83 h hG]
/-- 验证evalEqU -/
theorem sf3.evalEqU (hΦ:sf3 O η' l' u Φ):StabFix (smZMod9 p j 0 1) Φ:= fun γ hγ => by
  obtain ⟨I,hI⟩:= γ.2
  obtain ⟨i,signE⟩:= atTopE (p:= p) (j:= j) I
  replace signE:= signE i le_rfl
  obtain ⟨a₀,a₁,a₂⟩:= rkEqSF (p:= p) (j:= j) i
  obtain ⟨c₀,c₁,c₂,c₃,c₄⟩:= rkEqSF2 (p:= p) (j:= j) i
  have minSqrt:= generalMod (p:= p) (j:= j) (a:= 2*i+2) (b:= 2*i+3) (by omega)
  have keep: ∀ {Γ:Type} {Z:MSS → Γ},moveVar γ Z = Z → ∀ ω,Z (γ.1 ω) = Z ω:= fun e ω => by
    simpa using (congrFun e (γ.1 ω)).symm
  have k₀:= keep hγ
  have k₁:= keep (Renaming.zId2 hI signE.symm minSqrt.mvPEqZero)
  have evalEqFderiv:= sgBdEq (g:= sgZMod13 p j i) (by omega) c₂ c₃ c₄
  have cov':= sgBdEq (g:= sgZMod7 p j i*sgZMod13 p j i) (m:= 2*i+2) (m':= 2*i+3) (by omega)
    (by rw [rkIdId,c₂]; exact a₂ 0 (by omega) (by omega)) (by rw [rkIdId,c₃]; exact a₂ 1 (by omega) (by omega))
    fun l h₀ h₁ h₂ h₃ => by rw [rkIdId,c₄ l h₀ h₁ h₂ h₃]; exact a₂ l h₂ h₃
  have is:= smRk5 (sgZMod13 p j i) zero_ne_one
  have is':= smRk5 (sgZMod7 p j i*sgZMod13 p j i) zero_ne_one
  rw [c₀,c₁] at is
  rw [rkIdId,rkIdId,c₀,c₁, ← column, ← column,a₀,a₁,evenFm,evenFm,fmEqSym,fmEqSym] at is'
  have on:RenamingDisjoint (flatA p j (2*i+2) (2*i+3)) (stabRenaming _ evenEmb (sgZMod13 p j i) • Φ) :=
    srIff.1 ((InrD.srIff2 (is.symm.trans minSqrt.is) evalEqFderiv _).1 (hΦ.move h hG _).2.2)
  have fixed:γ • stabRenaming _ evenEmb (sgZMod7 p j i*sgZMod13 p j i) • Φ = stabRenaming _ evenEmb (sgZMod7 p j i*sgZMod13 p j i) • Φ :=
    yId8 (hΦ.move h hG _).2.2 (fun ω => is' ▸ Prod.ext
        (congrArg₂ (· + ·) (congrArg Prod.fst (k₀ ω)) (congrArg Prod.fst (k₁ ω)))
        (congrArg₂ (· + ·) (congrArg Prod.snd (k₀ ω)) (congrArg Prod.snd (k₁ ω))))
      fun a b e => cov' ▸ disjointRight hI signE (cov' ▸ e)
  have e:= congrArg (γ • ·) (hΦ.flat h hG i)
  simp only [isoWithEq] at e
  rw [fixed,on γ I hI signE,hΦ.flat h hG i] at e
  have off:= hΦ.on.exMvPEval (W:= W) (disjoint3 (a:= 2*i+2) (b:= 2*i+3) (by omega))
  rw [← dist_eq_zero, ← (dist21 (hΦ.top2.g _) (srIff.2 on) (iffInvOneOneSmul.2 (off.g hI signE)) (iffInvOneOneSmul.2 off)).1,
    boxMidEqL, ← e,boxMidEqL,dist_self]
end APF.PPM.EqvCone
end
end

/- P.M37027 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.PPM.EqvCone
open RMA CAT0 ResGeo ResGeo.LevelLift
variable {p:ℕ} [Fact p.Prime] {W:ResGG p} {j:ℕ} {η l η' l':ℝ} {D:DigMod W} {G:PPF W j}
variable [W.IsDense] {O:LiftingModel D η l G} (h:ResGeo.WinOK p η l) (hG:IsGoodRule D η l j G) {u Φ:W.M.F}
include h hG
/-- 验证inlBd2 -/
theorem sf3.inlBd2 (hΦ:sf3 O η' l' u Φ):(APF.RMA.box Φ (hiEndNNReal η' l' • G.up (j+1) (smZMod6 p j 2))) =
    (APF.RMA.box (stabRenaming _ evenEmb (finsuppCongr p j 1 2) • Φ) (hiEndNNReal η' l' • G.up (j+1) (smZMod6 p j 1))):= by
  have s₀:column (finsuppCongr p j 1 2) 0 = bVec 0:= equivE 1 2 0
  have s₁:column (finsuppCongr p j 1 2) 1 = bVec 2:= equivE 1 2 1
  obtain ⟨m,grA, -⟩:= hΦ.move h hG (finsuppCongr p j 1 2)
  have m':= prodMapA.uMem (prodMapA.eval2 (coePairEq (g':= 1) s₀ s₁) m)
  have cone:= (cl3 h hG (1:stabPow p j)).1
  have mG:= fun a => cone.smul (hiEndNNReal η' l') _ (smModMem h hG O 1 a)
  have cover2:= fun a => O.Z.succH.cone.smul (hiEndNNReal η' l') _ (O.succ2 h hG (zNeZero2 a))
  have kV:= fun a b => O.Z.succH.cone.smul (hiEndNNReal η' l') _ (succ3 O h hG (zNeZero2 a) (zNeZero2 b))
  have V: ∀ a b c,(APF.RMA.box (APF.RMA.box (O.G' (bVec a)) (O.G' (bVec b))) (O.G' (bVec c))) =
      O.embed (APF.RMA.box (APF.RMA.box (G.up (j+1) (smZMod6 p j a)) (G.up (j+1) (smZMod6 p j b))) (G.up (j+1) (smZMod6 p j c))):= fun a b c => by
    have mem:= smModMem h hG O 1
    exact ((dist9 h hG O.T (cone.box _ (mem a) _ (mem b)) (mem c)).2.1.trans
      (congrArg (fun x => APF.RMA.box x _) (dist9 h hG O.T (mem a) (mem b)).2.1)).symm
  obtain ⟨u₀,u₁₂,ind⟩:= indepIff.1 (smZMod19.comp (uniqueSymmApply (Equiv.prodAssoc _ _ _)) :
    LocU (pairV (smZMod6 p j 0) (smZMod9 p j 1 2)))
  have assoc:= fun {y y'} => fun hy hy' =>
    (dist3 ind (y:= y) (y':= y') ((leMod h hG).isCentered _ u₀) ((leMod h hG).eqv.evalEqU u₀) hy hy').2
  have f₁:= ((leMod h hG).eqv.evalEqU (generalMod2 1).valE2).mono (smInj _ (smZMod6 p j 2))
  have f₂:= ((leMod h hG).eqv.evalEqU (generalMod2 2).valE2).mono (smInj2 (smZMod6 p j 1) _)
  refine dist_eq_zero.1 ((dist9 h hG O.T (cone.box _ (prodMapA.uMem hΦ.isUnitComap) _ (mG 2))
    (cone.box _ m' _ (mG 1))).1.symm.trans ?_)
  rw [(dist9 h hG O.T (prodMapA.uMem hΦ.isUnitComap) (mG 2)).2.1,(dist9 h hG O.T m' (mG 1)).2.1,O.T.huMatEq,O.T.huMatEq,
    dist_eq_zero]
  change (APF.RMA.box (O.embed _) (_ • O.G' (bVec 2))) = (APF.RMA.box (O.embed _) (_ • O.G' (bVec 1)))
  rw [hΦ.grA,grA,s₀,s₁,zModMod,zModMod,dNeIffEq (unfoldProp η' l') (kV 0 1) (cover2 2) (zNeZero2 0),
    dNeIffEq (unfoldProp η' l') (kV 0 2) (cover2 1) (zNeZero2 0), ← boxE, ← boxE,V,V, ← assoc f₁ f₂,
    ← assoc f₂ f₁,boxMidEqL (G.up _ (smZMod6 p j 1))]
/-- 验证split -/
theorem sf3.split (hΦ:sf3 O η' l' u Φ):Φ = (APF.RMA.box (hiEndNNReal η' l' • G.up (j+1) (smZMod6 p j 1)) (stabProj (smZMod6 p j 0) Φ)):= by
  have fix:= hΦ.evalEqU h hG
  have real41:= eqvSmulGt (leMod h hG) (hiEndNNReal η' l')
  have t₀:moveVar (stabRenaming _ evenEmb (finsuppCongr p j 1 2)) (smZMod6 p j 0) = smZMod6 p j 0:= (locEqMod _ _).trans (congrArg evenFm (equivE 1 2 0))
  have t₁:moveVar (stabRenaming _ evenEmb (finsuppCongr p j 1 2)) (smZMod6 p j 1) = smZMod6 p j 2:= (locEqMod _ _).trans (congrArg evenFm (equivE 1 2 1))
  have fix':StabFix (smZMod9 p j 0 2) (stabRenaming _ evenEmb (finsuppCongr p j 1 2) • Φ):= by
    rw [smZMod9, ← t₀, ← t₁]
    exact fix.smul _
  have e:= congrArg (stabProj (smZMod9 p j 0 1)) (hΦ.inlBd2 h hG)
  have cone:= smMatCl (X:= W.M.F) (smZMod9 p j 0 1)
  rw [boxMidEqL,boxMidEqL (_ • Φ),projMatEq (indepIff.1 smZMod19).2.2.symm (fun _ _ e => e)
      (real41.isCentered _ (generalMod2 2).valE2) (real41.eqv.evalEqU (generalMod2 2).valE2) fix,stabProj,projEqX (cone.1.projSmul cone.2) fix,
    projMonoEq (Z:= smZMod9 p j 0 1) (Z':= smZMod9 p j 1 0) (dependsGt _ Prod.swap) (dependsGt _ Prod.swap),
    distUEq (indepIff.1 (bijIffInverse smZMod19)).2.2 (smInj _ _) (real41.isCentered _ (generalMod2 1).valE2)
      (real41.eqv.evalEqU (generalMod2 1).valE2) fix'] at e
  have keep:= loc3 (stabRenaming _ evenEmb (finsuppCongr p j 1 2)) (smZMod6 p j 0) Φ
  have f₀:StabFix (smZMod6 p j 0) (stabProj (smZMod6 p j 0) Φ):= (projE (smMatCl _).1 (smMatCl _).2 Φ).1
  rw [t₀,f₀ _ t₀] at keep
  rwa [← keep] at e
/-- 化简证明lift -/
theorem sf3.lift (hΦ:sf3 O η' l' u Φ) (h':ResGeo.WinOK p η' l') {a a':ℝ → ℝ≥0} (hu:MvPBall O (eval8 p l') a a' u) :
    O.Lift (hiEndNNReal η' l') (windowTent η' l') (locA3 (smZMod6 p j 0) (stabProj (smZMod6 p j 0) Φ)):= by
  have split:= hΦ.split h hG
  set q₀:= stabProj (smZMod6 p j 0) Φ
  have hψ:= unfoldProp (p:= p) η' l'
  have g₀:= generalMod (p:= p) (j:= j) zero_ne_one
  obtain ⟨u₀,u₁,ind⟩:= indepIff.1 g₀.valE2
  have f₀:StabFix (smZMod6 p j 0) q₀:= (projE (smMatCl _).1 (smMatCl _).2 Φ).1
  obtain ⟨eqv,hEqv_8⟩:= eqvEqY u₀ f₀
  set q:= locA3 (smZMod6 p j 0) q₀
  have real41:= eqvSmulGt (leMod h hG) (hiEndNNReal η' l')
  have n₀:IsPolar q₀:= by
    rw [matIffPolyIff, ← (polyIffMat ind.symm (real41.isCentered _ u₁) (real41.eqv.evalEqU u₁) f₀).1, ← split, ← matIffPolyIff]
    exact hΦ.top2
  have eqvRefl:CtrEqv q:= ⟨eqv,fun L hL => by
    obtain ⟨g,rfl⟩:= ResGeo.LevelLift.algNumsEqConj u₀ hL
    rw [← eqv g _ u₀,hEqv_8]
    exact n₀.g g⟩
  have comapBd:= O.succ2 h hG (zNeZero2 (p:= p) (j:= j) 0)
  have hMatEqMul2: ∀ L,LocU L → cPair (q L) (G.up (j+1) L) = hiEndNNReal η' l'*(j*winMass η):= fun L hL => by
    obtain ⟨g,rfl⟩:= ResGeo.LevelLift.algNumsEqConj u₀ hL
    rw [← eqv g _ u₀, ← (leMod h hG).eqv g _ u₀,mat11,hEqv_8,
      ← mat27 ind.symm (real41.isCentered _ u₁) (real41.eqv.evalEqU u₁) f₀ ((leMod h hG).eqv.evalEqU u₀), ← split]
    refine (dist9 h hG O.T (prodMapA.uMem hΦ.isUnitComap) (smModMem h hG O 1 0)).2.2.symm.trans ?_
    have topA:= O.Z.topA hψ (finsuppLapply2 0) (d:= reduceP (bVec 0:VecPow p j)) (by simp [zEqFinsupp])
    change cPair (O.embed Φ) (O.G' (bVec 0)) = _
    rw [hΦ.grA,zModMod,matE,RMA.BindD.matBd topA
        (finsuppLapply4 hψ (O.Z.succH.cone.smul _ _ (succ3 O h hG (zNeZero2 0) (zNeZero2 1)))
          (by simp [zEqFinsupp])) (finsuppLapply4 hψ comapBd (by simp [zEqFinsupp])),(comapBd.coneMemNe hψ).1 _ (zNeZero2 0),
      matE2,boxMidEqL,mat31,matIdEq2,powEqMul5 h hG u₀,
      show cPair (O.G' (bVec 0)) (O.G' (bVec 1)) = _ from (dist9 h hG O.T (smModMem h hG O 1 0) (smModMem h hG O 1 1)).2.2]
    simp [show cPair (G.up (j+1) (evenFm (column 1 0))) (G.up (j+1) (evenFm (column 1 1))) = 0 from matEqZero17 h hG g₀.valE2]
  have le:Le q fun E => hiEndNNReal η' l' • entF W E:= by
    obtain ⟨τ,t₀,t₁,t₂,fixed⟩:= hu.shift
    obtain ⟨-, lamSm,i₂⟩:= indepIff.1 (smZMod19 (p:= p) (j:= j))
    have plus:SmSz (APF.RMA.box (eval8 p l' • entF W (smZMod6 p j 2)) u):= StabFix.impMono (Z:= pairV (smZMod9 p j 0 1) (smZMod6 p j 2))
      ((smMatCl _).1.box _ (((smMatCl _).1.smul _ _ (smMat3 lamSm.1)).mono (smInj2 _ _)) _
        (hu.fix.mono (smInj _ _))) smZMod19.1
    have e:= monoRightEq τ plus (ResGeo.eval4 η' l')
    rw [fixed,lamSmE lamSm i₂.symm hu.fix (vojtaEqAr h' ▸ le_add_self),vojtaEqAr h',add_tsub_cancel_right,
      hΦ.cut (hΦ.evalEqU h hG),split, ← hEqv_8,isoWithEq,isoWithEq,smul_comm,smul_comm τ,locE τ lamSm.1,eqv τ _ u₀,
      (leMod h hG).eqv τ _ u₁,t₀,t₁,t₂,boxMidEqL,boxMidEqL (_ • entF W _)] at e
    have u₃:LocU (pairV (pairV (smZMod6 p j 1) fun ω => smZMod6 p j 0 ω+smZMod6 p j 2 ω) (smZMod6 p j 2)) :=
      equivOfBijective smZMod19 (f:= fun x => ((x.1.2,x.1.1+x.2),x.2)) (Function.bijective_iff_has_inverse.2
        ⟨fun x => ((x.1.2-x.2,x.1.1),x.2),fun _ => by simp,fun _ => by simp⟩)
    have submoduleEqM:= (indepIff.1 (indepIff.1 u₃).1).2.1
    have sh:= add36 real41.eqv ((hG.matGtBase h j.le_succ).2.2.1.smul (hiEndNNReal η' l')) u₃ (eqvRefl.isCentered _ submoduleEqM) (eqv.evalEqU submoduleEqM)
    obtain ⟨-, hIndepIffMod,i₁⟩:= indepIff.1 (bijIffInverse (smZMod19 (p:= p) (j:= j)))
    have submoduleZMod_2:StabFix (smZMod9 p j 0 2) (hiEndNNReal η' l' • entF W (smZMod6 p j 2)) :=
      ((smMatCl _).1.smul _ _ (smMat3 lamSm.1)).mono (smInj2 _ _)
    have algMap5:StabFix (smZMod9 p j 0 2) (q (smZMod6 p j 0)):= (eqv.evalEqU u₀).mono (smInj _ _)
    have hEqvE:StabFix (smZMod9 p j 0 2) (q fun ω => smZMod6 p j 0 ω+smZMod6 p j 2 ω) :=
      (eqv.evalEqU submoduleEqM).mono (dependsGt (smZMod9 p j 0 2) fun x => x.1+x.2)
    have cancel:= fun {y y'} => fun hy hy' => dist3 i₁ (y:= y) (y':= y') (real41.isCentered _ u₁) (real41.eqv.evalEqU u₁) hy hy'
    have base:(APF.RMA.box (q fun ω => smZMod6 p j 0 ω+smZMod6 p j 2 ω) (hiEndNNReal η' l' • entF W (smZMod6 p j 2))) =
        (APF.RMA.box (q (smZMod6 p j 0)) (hiEndNNReal η' l' • entF W (smZMod6 p j 2))):= by
      rw [← dist_eq_zero, ← (cancel ((smMatCl _).1.box _ hEqvE _ submoduleZMod_2) ((smMatCl _).1.box _ algMap5 _ submoduleZMod_2)).1,
        (cancel hEqvE submoduleZMod_2).2,(cancel algMap5 submoduleZMod_2).2, ← e,dist_eq_zero,boxMidEqL _ (q _),boxMidEqL _ (q _)]
      exact sh.symm
    intro E E' hE
    obtain ⟨g,hg⟩:= ResGeo.LevelLift.algNumsEqConj hIndepIffMod hE
    obtain rfl:moveVar g (smZMod6 p j 0) = E:= funext fun ω => congrArg Prod.fst (congrFun hg ω)
    obtain rfl:moveVar g (smZMod6 p j 2) = E':= funext fun ω => congrArg Prod.snd (congrFun hg ω)
    have:= congrArg (g • ·) base
    simp only [isoWithEq] at this
    rwa [eqv g _ submoduleEqM,eqv g _ u₀,smul_comm,locE g lamSm.1] at this
  refine ⟨hψ,eqvRefl,le,hMatEqMul2, ?_,fun L hL => ?_⟩
  · have mvP5:q₀ ∈ sub15 G 1:= hEqv_8 ▸ xMem3 (finsuppSingle4 h hG 1 0 eqv le hMatEqMul2)
    have mG:= (cl3 h hG (1:stabPow p j)).1.smul (hiEndNNReal η' l') _ (smModMem h hG O 1 1)
    have e:O.embed Φ = (APF.RMA.box (hiEndNNReal η' l' • O.G' (bVec 1)) (O.embed q₀)):= by
      rw [← O.T.huMatEq,split]
      exact (dist9 h hG O.T mG mvP5).2.1
    obtain ⟨topA,comapBdL⟩:= O.rkEqZero h hG 1 1
    have off: ∀ {y:W.M.F},StabFix (smZMod6 p j 0) y → (matMod evenEmb (1:stabPow p j) 1).saMvP W y:= fun hy => by
      rw [matMod,map_one]
      exact iffInvOneOneSmul.2 (((generalMod2 0).renamingZ hy).exMvPEval (by simp [iffPr]))
    have par:= fun {y} hy => (evalIffSmul2 (x:= y) topA hy).stepH (hiEndNNReal η' l')
    have k₀:= (evalIffSmul topA).smul (hiEndNNReal η' l') _ (comapBdL _ (off ((leMod h hG).eqv.evalEqU u₀))).1
    have k₁:= (O.rkEqZero2 h hG hψ 1 1 (zNeZero2 (j:= j) 0)).1
    have cover2:= fun a => O.Z.succH.cone.smul (hiEndNNReal η' l') _ (O.succ2 h hG (zNeZero2 a))
    rw [hΦ.grA,zModMod,boxE, ← dNeIffEq hψ (cover2 0) (cover2 1) (zNeZero2 0),boxMidEqL _ (O.embed q₀)] at e
    rw [hEqv_8, ← zEqFinsupp (j:= j), ← dist_eq_zero, ← RMA.BindD.distBd (valEqZero12 topA (hiEndNNReal η' l'))
      (par (comapBdL _ (off f₀)).1) (par ((evalIffSmul topA).box _ k₀ _ k₁)),dist_eq_zero]
    exact e.symm
  · obtain ⟨g,rfl⟩:= ResGeo.LevelLift.algNumsEqConj u₀ hL
    have p₁:= spanRange5 (D:= D) (j:= j+1) (exactsConst (η:= η) (l:= l) (j:= j) (ϱ:= hiEndNNReal η' l') hψ)
    have p₂:= exactsConst (η:= η) (l:= l) (j:= j) (ϱ:= hiEndNNReal η' l') (IsBddWt.const (p:= p) 0)
    rw [← eqv g _ u₀, ← eqvMat _ g _ u₀,liftFil, ← p₁.eqv g _ u₀,hEqv_8]
    refine leComm g (le_antisymm (le_trans (distMesBd2 fun t => ?_) hΦ.opTgt.le) (distMesNonneg _ _ _))
    have hp:3 ≤ p:= by linarith [h.seven_le]
    have x₀:= (smMatCl _).1.smul t _ (matCondMat (W:= W) u₀).2
    have x₁:= (smMatCl _).1.smul t _ (matCondMat (W:= W) u₁).2
    have pr: ∀ {x y:W.M.F},IsPolar x → StabFix (smZMod6 p j 1) x → IsPolar (APF.RMA.box x (t • truncSum W (j+1) (smZMod6 p j 1))) → StabFix (smZMod6 p j 0) y →
        stabProj (smZMod6 p j 0) (APF.RMA.box (APF.RMA.box x y) (t • matMod2 W j)) = (APF.RMA.box y (t • truncSum W (j+1) (smZMod6 p j 0))):= fun casesZero fx hPow28 xEqZero => by
      have closeA:= (smMatCl _).1.box _ xEqZero _ x₀
      rw [matMod2,boxMidEqL (truncSum W _ _),boxE,
        (dist2 ind.symm casesZero ((matCondMat u₁).1.smul t) hPow28 fx x₁ xEqZero x₀).2.2,
        projMatEq ind.symm (fun _ _ e => e) hPow28 ((smMatCl _).1.box _ fx _ x₁) closeA,stabProj,
        projEqX ((smMatCl _).1.projSmul (smMatCl _).2) closeA]
    have hPowLeG:= ((O.lift2 h hG).smul (hiEndNNReal η' l')).isAsymptoticFil _ u₁
    rw [← pr (real41.isCentered _ u₁) (real41.eqv.evalEqU u₁) ((hPowLeG.zMod3 u₁ hp (exactsConst ((IsBddWt.const 0).smul _))).1 t) f₀,
      ← pr ((spanRange5 p₂).isCentered _ u₁) ((spanRange5 (D:= D) p₂).eqv.evalEqU u₁)
        (((leTransEq _ _).zMod3 u₁ hp p₂).1 t) (p₁.eqv.evalEqU u₀), ← split,boxMidEqL (digitFil D _ _ (smZMod6 p j 1))]
    exact ((lipschitzProj ((smMatCl (smZMod6 p j 0)).1.projSmul (smMatCl _).2)).dist_le_mul _ _).trans_eq (one_mul _)
end APF.PPM.EqvCone
end
end

/- P.M61070 -/
section
open scoped NNReal
noncomputable section
namespace APF.PPM
open RMA ResGeo
variable {p:ℕ} [Fact p.Prime] {W:ResGG p} {j:ℕ} {D:DigMod W} {η l η' l':ℝ} {G:PPF W j} [W.IsDense]
/-- 验证liftEqLab2 -/
theorem liftEqLab2 (O:LiftingModel D η l G) (h:ResGeo.WinOK p η l) (hG:IsGoodRule D η l j G) (h':ResGeo.WinOK p η' l') {S:Set ℝ}
    (hS:MeasurableSet S) (hA:window η' l' ⊆ S) {x:PPF W (j+1)}
    (hx:O.Lift l'.toNNReal (S.indicator fun _ => l'.toNNReal) x) :
    ∃ q,O.Lift (hiEndNNReal η' l') (windowTent η' l') q ∧ ∀ E₁ E₂,LocU (pairV E₁ E₂) →
      evRange W (ResGeo.eval4 η' l') (fibZMod p (oneMod5 p) (lab x (fun E => l'.toNNReal • G.up (j+1) E) E₁ E₂) (6:ZMod p)) =
        lab q (fun E => hiEndNNReal η' l' • G.up (j+1) E) E₁ E₂ (6:ZMod p):= by
  obtain ⟨pr36,pr37,hb⟩:= ResGeo.LevelLift.exIndicator h'
  obtain ⟨g,hg⟩:= ResGeo.LevelLift.exRangeIndep (j:= j) h
  have hu:= EqvCone.evalEqMap h hG hb hS hx hg
  obtain ⟨Φ,hΦ⟩:= EqvCone.exLimSig h hG h' hb hS hA hu
  have hq:= hΦ.lift h hG h' hu
  refine ⟨_,hq,fun E₁ E₂ hE => ?_⟩
  have dist12:= ResGeo.LevelLift.smRk g zero_ne_one
  have base:= hq.oneInfty4 h hG dist12 _ (ResGeo.LevelLift.isUnitMod h) (6:ZMod p)
    ((ResGeo.LevelLift.zModEqC 6).trans ((mul_one _).symm.trans (congrArg _ ResGeo.LevelLift.zEqOne2.symm)))
  have fix:StabFix (ResGeo.LevelLift.smZMod6 p j 0) (stabProj (ResGeo.LevelLift.smZMod6 p j 0) Φ):= (projE (smMatCl _).1 (smMatCl _).2 Φ).1
  rw [hg.lEqZero,hg.single11,(eqvEqY (ResGeo.LevelLift.generalMod2 0).valE2 fix).2,boxMidEqL, ← hΦ.split h hG] at base
  obtain ⟨σ,hσ⟩:= ResGeo.LevelLift.algNumsEqConj dist12 hE
  obtain rfl:moveVar σ (evenFm (column g 0)) = E₁:= funext fun ω => congrArg Prod.fst (congrFun hσ ω)
  obtain rfl:moveVar σ (evenFm (column g 1)) = E₂:= funext fun ω => congrArg Prod.snd (congrFun hσ ω)
  have move: ∀ {x:PPF W (j+1)} (c:ℝ≥0),Eqv x → ∀ s:OnePoint (ZMod p),
      σ • lab x (fun E => c • G.up (j+1) E) (evenFm (column g 0)) (evenFm (column g 1)) s =
        lab x (fun E => c • G.up (j+1) E) (moveVar σ (evenFm (column g 0))) (moveVar σ (evenFm (column g 1))) s:= fun c hx s => by
    obtain ⟨u,u', -⟩:= indepIff.1 (zInfty dist12 s).1
    rw [lab,isoWithEq,hx σ _ u,(ResGeo.LevelLift.eqvSmulGt (ResGeo.LevelLift.leMod h hG) c).eqv σ _ u']
    cases s <;> rfl
  rw [← move _ hq.ctrEqv.eqv, ← (hΦ.cut (hΦ.evalEqU h hG)).trans base,
    monoRightEq σ (hu.fix.impMono (ResGeo.LevelLift.generalMod zero_ne_one).valE2.1),actSmGt]
  simp only [move _ hx.ctrEqv.eqv]
end APF.PPM
end
end

/- P.M49388 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo.PrP3
open RMA CAT0
variable {p:ℕ} [Fact p.Prime] {W:ResGG p} {j:ℕ} {D:DigMod W} {η l:ℝ} {G:PPF W j} [W.IsDense]
/-- 验证mul298 -/
private theorem mul298 (μ:ℝ):(winInd η l μ*winInd η l μ:ℝ) = winInd η l μ:= by
  by_cases hμ:μ ∈ window η l <;> simp [winInd,hμ]
/-- 积分的上界 -/
private theorem mesLePow2 (D:DigMod W) (h:WinOK p η l) :
    ∫ μ,(windowTent η l μ*windowTent η l μ:ℝ) ∂logMes p ≤ (η*l/2)^2*winMass η:= by
  have m:= D.isFinEqReal
  rw [D.mes2 (by have:= h.seven_le; omega)] at m
  have:= m.1
  rw [← h.indicatorBase.1, ← integral_const_mul]
  refine integral_mono_of_nonneg (.of_forall fun μ => by positivity)
    (((indicatorBase2 η l).intgA m.2.1).const_mul _) (.of_forall fun μ => ?_)
  obtain ⟨le,supp⟩:= h.memLowLe μ
  by_cases hμ:μ ∈ window η l
  · simpa [winInd,hμ,sq] using mul_self_le_mul_self (windowTent η l μ).2 le
  · simp [winInd,hμ,nonpos_iff_eq_zero.1 (not_lt.1 (mt supp.1 hμ))]
variable {O:LiftingModel D η l G} (h:WinOK p η l) (hG:IsGoodRule D η l j G) {G' q x:PPF W (j+1)}
include h hG
/-- 验证liftGtAdd2 -/
theorem liftGtAdd2 (hG':O.Lift 1 (winInd η l) G') {α:ℝ≥0} (hα:α ≤ 1) :
    O.Lift 1 (α • winInd η l) fun E => (APF.RMA.box ((1-α) • G.up (j+1) E) (α • G' E)):= by
  simpa [tsub_add_cancel_of_le hα] using (O.liftGtAdd h hG (1-α)).box h hG (hG'.smul α)
/-- 验证matEqAdd -/
theorem matEqAdd (hG':O.Lift 1 (winInd η l) G') {α α':ℝ≥0} (hα:α ≤ 1) (hα':α' ≤ 1) {E} (hE:LocU E) :
    cPair (APF.RMA.box ((1-α) • G.up (j+1) E) (α • G' E)) (APF.RMA.box ((1-α') • G.up (j+1) E) (α' • G' E)) = (j+α*α')*winMass η:= by
  have prod: ∀ μ,((α • winInd η l) μ*(α' • winInd η l) μ:ℝ) = α*α'*winInd η l μ:= fun μ => by
    rw [← mul298 μ]
    simp only [Pi.smul_apply,smul_eq_mul,NNReal.coe_mul]
    ring
  rw [(liftGtAdd2 h hG hG' hα).lowE h hG (liftGtAdd2 h hG hG' hα') hE]
  simp only [prod]
  rw [integral_const_mul,h.indicatorBase.1]
  push_cast
  ring
/-- 半径的上界 -/
theorem lamBd20 (hq:O.Lift (hiEndNNReal η l) (windowTent η l) q) {n:ℕ} (hn:j ≤ n) {E} (hE:LocU E) :
    radius (q E) ≤ 2*l * √(n+1):= by
  have hl:0 < l:= by linarith [h.two_le_l]
  have hn':(j:ℝ) ≤ n:= Nat.cast_le.2 hn
  have w₀:0 ≤ winMass η:= by linarith [h.expBd2.1,h.eta_pos]
  have w₁:winMass η ≤ 1:= by linarith [h.expBd2.2.1,h.eta_lt]
  have R:(hiEndNNReal η l*hiEndNNReal η l:ℝ) ≤ (2*l)^2:= by
    rw [sq]
    exact mul_self_le_mul_self (hiEndNNReal η l).2 (by rw [LevelLift.add86 h]; nlinarith [h.eta_lt])
  have ψ:(η*l/2)^2 ≤ (2*l)^2 :=
    pow_le_pow_left₀ (by have:= h.eta_pos; positivity) (by nlinarith [h.eta_lt]) 2
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [← matEqPow,hq.lowE h hG hq hE,mul_pow,Real.sq_sqrt (by positivity),mul_add,mul_one]
  refine add_le_add (mul_le_mul R ((mul_le_of_le_one_right j.cast_nonneg w₁).trans hn') (by positivity)
    (sq_nonneg _)) ((mesLePow2 D h).trans ((mul_le_of_le_one_right (sq_nonneg _) w₁).trans ψ))
/-- 核对η条件 -/
theorem measSetGtToNNReal (hG':O.Lift 1 (winInd η l) G') (hx:x = lowExt G ∨ x = G'): ∃ S,MeasurableSet S ∧ window η l ⊆ S ∧
    O.Lift l.toNNReal (S.indicator fun _ => l.toNNReal) fun E => l.toNNReal • x E:= by
  obtain rfl | rfl:= hx
  · refine ⟨Set.univ, .univ,Set.subset_univ _, ?_⟩
    convert (O.lift5 h hG).smul l.toNNReal using 1
    · simp
    · funext μ; simp
  · refine ⟨window η l,measurableSet_Ioo,subset_rfl, ?_⟩
    convert hG'.smul l.toNNReal using 1
    · simp
    · funext μ
      by_cases hμ:μ ∈ window η l <;> simp [winInd,hμ]
/-- 验证matEqLab -/
theorem matEqLab (hq:O.Lift (hiEndNNReal η l) (windowTent η l) q) {S:Set ℝ} (hS:MeasurableSet S) (hA:window η l ⊆ S)
    (hx:O.Lift l.toNNReal (S.indicator fun _ => l.toNNReal) x) {E₁ E₂} (hE:LocU (pairV E₁ E₂)) :
    IsPolar (fibZMod p (oneMod5 p) (lab x (fun E => l.toNNReal • G.up (j+1) E) E₁ E₂) (6:ZMod p)) ∧
    evRange W (eval4 η l) (fibZMod p (oneMod5 p) (lab x (fun E => l.toNNReal • G.up (j+1) E) E₁ E₂) (6:ZMod p)) =
      lab q (fun E => hiEndNNReal η l • G.up (j+1) E) E₁ E₂ (6:ZMod p):= by
  obtain ⟨q',hq',e⟩:= O.liftEqLab h hG hS hA hx
  refine ⟨by simpa using (hx.spanGeMat h hG hE _ (LevelLift.card4 h).ge (LevelLift.zNotMem h)).2 0,(e E₁ E₂ hE).trans ?_⟩
  rw [lab,lab,hq'.isomorphicA h hG hq .rfl (zInfty hE _).1.computableGt]
end APF.ResGeo.PrP3
end
end

/- P.M04764 -/
section
open Filter Topology
open scoped NNReal
noncomputable section
namespace APF.PPM.AddEquivEquiv
open RMA ResGeo DependsA
variable {K:Type} [Field K] {W:GsGeo K} {Γ Δ:Type} [Fintype Γ] [Fintype Δ]
/-- 定义starE -/
def starE (x:(MSS → Γ) → W.M.F) (y:(MSS → Δ) → W.M.F) (E:MSS → Γ × Δ):W.M.F :=
  (APF.RMA.box (x (fun ω => (E ω).1)) (y fun ω => (E ω).2))
/-- 传递LocU条件 -/
theorem equivComm {Γ' Δ':Type} [Fintype Γ'] [Fintype Δ'] {A:MSS → Γ} {B:MSS → Δ} {A':MSS → Γ'} {B':MSS → Δ'}
    (h:LocU (pairV (pairV A B) (pairV A' B'))) :
    LocU (pairV (pairV A A') (pairV B B')):= h.comp (uniqueSymmApply (Equiv.prodProdProdComm _ _ _ _))
variable {x x':(MSS → Γ) → W.M.F} {y y':(MSS → Δ) → W.M.F}
/-- 传递Eqv条件 -/
theorem eqvStar (hx:Eqv x) (hy:Eqv y):Eqv (starE x y):= fun g E hE => by
  have u:LocU (pairV (fun ω => (E ω).1) fun ω => (E ω).2):= hE
  rw [starE,isoWithEq,hx g _ u.computableGt,hy g _ u.snd]
  rfl
section Limits
variable [AddCommGroup Γ]
/-- 化简得Le x x' -/
theorem limBd {xs:ℕ → (MSS → Γ) → W.M.F} (h: ∀ n,Le (xs n) x')
    (lim: ∀ E,LocU E → Tendsto (fun n => xs n E) atTop (𝓝 (x E))):Le x x':= fun E E' hE => by
  have box: ∀ L,LocU L → Tendsto (fun n => (APF.RMA.box (xs n L) (x' E'))) atTop (𝓝 (APF.RMA.box (x L) (x' E'))):= fun L hL => by
    simpa only [Function.comp_def] using
      (contGt.tendsto (x L,x' E')).comp ((lim L hL).prodMk_nhds tendsto_const_nhds)
  exact tendsto_nhds_unique (box _ (hE.addGt id).computableGt) ((box E hE.computableGt).congr fun n => (h n E E' hE).symm)
/-- 化简得Le x x' -/
theorem invSmul {c:ℝ≥0} (hc:c ≠ 0) (h:Le (fun E => c • x E) fun E => c • x' E):Le x x':= by
  simpa only [inv_smul_smul₀ hc] using h.smul c⁻¹
/-- 推出Le x x'' -/
theorem xAux {x'':(MSS → Γ) → W.M.F} (h:Le x x') (e: ∀ E,LocU E → x' E = x'' E):Le x x'' :=
  fun E E' hE => e E' hE.snd ▸ h E E' hE
variable [AddCommGroup Δ]
/-- 验证E满足Le -/
theorem compAddGt (e:Δ ≃+ Γ) (h:Le x x'):Le (fun E => x (e ∘ E)) fun E => x' (e ∘ E):= fun E E' hE => by
  simpa only [Function.comp_def,map_add] using
    h (e ∘ E) (e ∘ E') (hE.comp (uniqueSymmApply (e.toEquiv.prodCongr e.toEquiv)))
/-- 化简得Le x x' -/
theorem compDefEquiv (e:Δ ≃+ Γ) (h:Le (fun E => x (e ∘ E)) fun E => x' (e ∘ E)):Le x x':= by
  simpa only [Function.comp_def,AddEquiv.apply_symm_apply] using compAddGt e.symm h
end Limits
variable [W.IsDense]
/-- 验证topEqv -/
theorem topEqv (hx:CtrEqv x) (hy:CtrEqv y) {A:MSS → Γ} {B:MSS → Δ} (u:LocU (pairV A B)):IsPolar (APF.RMA.box (x A) (y B)) :=
  (polyIffMat u.pEqZero (hx.isCentered _ u.computableGt) (hx.eqv.evalEqU u.computableGt) (hy.eqv.evalEqU u.snd)).2 (hy.isCentered _ u.snd)
/-- 验证star8 -/
theorem star8 (hx:CtrEqv x) (hy:CtrEqv y):CtrEqv (starE x y) :=
  ⟨eqvStar hx.eqv hy.eqv,fun E hE => topEqv hx hy (A:= fun ω => (E ω).1) (B:= fun ω => (E ω).2) hE⟩
/-- 验证indTopEq -/
theorem indTopEq (hx:CtrEqv x) (hy:CtrEqv y) (hx':Eqv x') (hy':Eqv y') {A A':MSS → Γ} {B B':MSS → Δ}
    (h:LocU (pairV (pairV A B) (pairV A' B'))) :
    (APF.RMA.box (APF.RMA.box (x A) (y B)) (APF.RMA.box (x' A') (y' B'))) = (APF.RMA.box (APF.RMA.box (x A) (x' A')) (APF.RMA.box (y B) (y' B'))):= by
  obtain ⟨u,u',ind⟩:= indepIff.1 h
  exact (dist2 ind (hx.isCentered _ u.computableGt) (hy.isCentered _ u.snd) (topEqv hx hy u)
    ((hx.eqv.evalEqU u.computableGt).mono (smInj A B)) ((hy.eqv.evalEqU u.snd).mono (smInj2 A B))
    ((hx'.evalEqU u'.computableGt).mono (smInj A' B')) ((hy'.evalEqU u'.snd).mono (smInj2 A' B'))).2.2.symm
variable [AddCommGroup Γ] [AddCommGroup Δ]
/-- 传递Le条件 -/
theorem star6 (hx:CtrEqv x) (hy:CtrEqv y) (hx':Eqv x') (hy':Eqv y') (h₁:Le x x') (h₂:Le y y') :
    Le (starE x y) (starE x' y'):= fun E E' hE => by
  have cross:= equivComm (A:= fun ω => (E ω).1) (B:= fun ω => (E ω).2) hE
  refine (indTopEq hx hy hx' hy' (hE.addGt id)).trans (.trans ?_ (indTopEq hx hy hx' hy' hE).symm)
  exact congrArg₂ APF.RMA.box (h₁ _ _ cross.computableGt) (h₂ _ _ cross.snd)
omit [AddCommGroup Γ] [AddCommGroup Δ] in
/-- 验证crossFixEq -/
theorem crossFixEq (hx:CtrEqv x) (hy:CtrEqv y) (hx':Eqv x') (hy':CtrEqv y') {A A':MSS → Γ} {B B':MSS → Δ}
    (h:LocU (pairV (pairV A B) (pairV A' B'))) :
    stabProj (pairV A A') (APF.RMA.box (APF.RMA.box (x A) (y B)) (APF.RMA.box (x' A') (y' B'))) = (APF.RMA.box (x A) (x' A')):= by
  have cross:= equivComm h
  have fix:StabFix (pairV A A') (APF.RMA.box (x A) (x' A')):= (eqvStar hx.eqv hx').evalEqU cross.computableGt
  have fix':StabFix (pairV B B') (APF.RMA.box (y B) (y' B')):= (eqvStar hy.eqv hy'.eqv).evalEqU cross.snd
  rw [indTopEq hx hy hx' hy'.eqv h,boxMidEqL,
    projMatEq cross.pEqZero.symm (smInjSm _) (topEqv hy hy' cross.snd) fix' fix]
  exact CAT0.projEqX ((smMatCl _).1.projSmul (smMatCl _).2) fix
omit [Fintype Γ] [W.IsDense] in
/-- 验证add128 -/
theorem add128 (A A':MSS → Γ) (u:W.M.F):stabProj (pairV (fun ω => A ω+A' ω) A') u = stabProj (pairV A A') u :=
  projMonoEq (dependsGt (fun c:Γ × Γ => (c.1+c.2,c.2)) (pairV A A')) (fun ω ω' e => by
    obtain ⟨e₁,e₂⟩:= Prod.ext_iff.1 e
    exact Prod.ext (add_right_cancel (e₁.trans (congrArg _ e₂.symm))) e₂) u
/-- 改写得Le x x' -/
theorem indAllA (hx:CtrEqv x) (hy:CtrEqv y) (hx':Eqv x') (hy':CtrEqv y') (h:Le (starE x y) (starE x' y')) :
    Le x x':= fun A A' hA => by
  obtain ⟨B,hB,ind⟩:= isRatLeSqrt (Δ × Δ) hA.1
  have all:LocU (pairV (pairV A fun ω => (B ω).1) (pairV A' fun ω => (B ω).2)) :=
    equivComm (indepIff.2 ⟨hA,(hB :),ind.symm⟩:LocU (pairV (pairV A A') B))
  have exMatFull:LocU (pairV (pairV (fun ω => A ω+A' ω) fun ω => (B ω).1+(B ω).2) (pairV A' fun ω => (B ω).2)) :=
    all.addGt id
  rw [← crossFixEq hx hy hx' hy' all, ← crossFixEq hx hy hx' hy' exMatFull,add128]
  have fixed:= h _ _ all
  exact congrArg (stabProj (pairV A A')) fixed
end APF.PPM.AddEquivEquiv
end
end

/- P.M90292 -/
section
open scoped NNReal
noncomputable section
namespace APF.PPM.AddEquivEquiv
open RMA ResGeo
variable {p:ℕ} [Fact p.Prime] {W:ResGG p} {Γ:Type} [Fintype Γ] {n:ℕ}
omit [Fintype Γ] in
/-- 验证smMat48 -/
theorem smMat48 {Z:MSS → Γ} {C:Finset (OnePoint (ZMod p))} {y:OnePoint (ZMod p) → W.M.F}
    (hy: ∀ v ∈ C,StabFix Z (y v)) (s):StabFix Z (fibZMod p C y s):= fun g hg => by
  rw [actSmGt]
  exact DupIsDns.memInvFunEq C (fun v hvAux => hy v hvAux g hg) s
/-- 给出lab条件 -/
def finsuppEqAdd (x y:PPF W n) (s:OnePoint (ZMod p)) (E:MSS → ZMod (p^n) × ZMod (p^n)):W.M.F :=
  lab x y (fun ω => (E ω).1) (fun ω => (E ω).2) s
/-- 验证natEqMap -/
theorem natEqMap (n:ℕ) (s:OnePoint (ZMod p)) :
    ∃ e:ZMod (p^n) × ZMod (p^n) ≃+ ZMod (p^n) × ZMod (p^n),
      ∀ x y:PPF W n,finsuppEqAdd x y s = fun E => starE x y (e ∘ E):= by
  cases s with
  | infty => exact ⟨AddEquiv.prodComm,fun _ _ => rfl⟩
  | coe s =>
    refine ⟨{ Equiv.prodCongrLeft fun b => Equiv.addRight ((s.val:ZMod (p^n))*b) with map_add':= ?_ },
      fun _ _ => rfl⟩
    intro a b
    refine Prod.ext ?_ rfl
    change a.1+b.1+s.val*(a.2+b.2) = a.1+s.val*a.2+(b.1+s.val*b.2)
    ring
variable {x y x' y':PPF W n}
/-- 传递Eqv条件 -/
theorem eqv14 (hx:Eqv x) (hy:Eqv y) (s):Eqv (finsuppEqAdd x y s):= by
  obtain ⟨e,he⟩:= natEqMap (W:= W) n s
  rw [he]
  exact (eqvStar hx hy).comp (uniqueSymmApply e.toEquiv)
variable [W.IsDense]
/-- 由he推得mat17 -/
theorem mat17 (hx:CtrEqv x) (hy:CtrEqv y) (s) {E} (hE:LocU E):IsPolar (finsuppEqAdd x y s E):= by
  obtain ⟨e,he⟩:= natEqMap (W:= W) n s
  rw [he]
  exact (star8 hx hy).isCentered _ (hE.comp (uniqueSymmApply e.toEquiv))
/-- 验证x满足Le -/
theorem starHx (hx:CtrEqv x) (hy:CtrEqv y) (hx':Eqv x') (hy':Eqv y') (h₁:Le x x') (h₂:Le y y') (s) :
    Le (finsuppEqAdd x y s) (finsuppEqAdd x' y' s):= by
  obtain ⟨e,he⟩:= natEqMap (W:= W) n s
  rw [he,he]
  exact compAddGt e (star6 hx hy hx' hy' h₁ h₂)
/-- 改写得Le x x' -/
theorem indHx (hx:CtrEqv x) (hy:CtrEqv y) (hx':Eqv x') (hy':CtrEqv y') {s}
    (h:Le (finsuppEqAdd x y s) (finsuppEqAdd x' y' s)):Le x x':= by
  obtain ⟨e,he⟩:= natEqMap (W:= W) n s
  rw [he,he] at h
  exact indAllA hx hy hx' hy' (compDefEquiv e h)
/-- 推出Le Φ Ψ -/
theorem trEqZero2 [AddCommGroup Γ] {θ:ℝ≥0} {C:Finset (OnePoint (ZMod p))} {s}
    {X Y:OnePoint (ZMod p) → (MSS → Γ) → W.M.F} (hX: ∀ v,Eqv (X v)) (hY: ∀ v,Eqv (Y v))
    (add: ∀ E E',LocU (pairV E E') →
      fibZMod p C (fun v => (APF.RMA.box (X v E) (Y v E'))) s = (APF.RMA.box (fibZMod p C (fun v => X v E) s) (fibZMod p C (fun v => Y v E') s)))
    {Φ Ψ:(MSS → Γ) → W.M.F} (resA6: ∀ E,LocU E → IsPolar (Φ E)) (mat99: ∀ E,LocU E → IsPolar (Ψ E))
    (mvPBd4: ∀ E,LocU E → IsPolar (fibZMod p C (fun v => X v E) s) ∧ evRange W θ (fibZMod p C (fun v => X v E) s) = Φ E)
    (ratFunc_6: ∀ E,LocU E → evRange W θ (fibZMod p C (fun v => Y v E) s) = Ψ E) (le: ∀ v,Le (X v) (Y v)):Le Φ Ψ:= by
  have split: ∀ E E',LocU (pairV E E') →
      evRange W θ (fibZMod p C (fun v => (APF.RMA.box (X v E) (Y v E'))) s) = (APF.RMA.box (Φ E) (Ψ E')):= fun E E' hE => by
    obtain ⟨top2,hAdd51⟩:= mvPBd4 E hE.computableGt
    have opTgt:= distLeSm hE.computableGt hE.pEqZero (smMat48 (fun v _ => (hX v).evalEqU hE.computableGt) s)
      (smMat48 (C:= C) (fun v _ => (hY v).evalEqU hE.snd) s) θ top2 (hAdd51 ▸ resA6 E hE.computableGt)
    rw [hAdd51,ratFunc_6 E' hE.snd,(matIffPolyIff _).1 (mat99 E' hE.snd),valEqZero8,mul_zero, ← add E E' hE] at opTgt
    exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm opTgt (sq_nonneg _)))
  intro E E' hE
  rw [← split E E' hE, ← split _ E' (hE.addGt fun c => c)]
  exact congrArg (fun z => evRange W θ (fibZMod p C z s)) (funext fun v => le v E E' hE)
end APF.PPM.AddEquivEquiv
end
end

/- P.M38668 -/
section
open scoped NNReal
noncomputable section
namespace APF.PPM.AddEquivEquiv
open RMA ResGeo DependsA
variable {K:Type} [Field K] {W:GsGeo K} {Γ:Type} [Fintype Γ] [AddCommGroup Γ]
/-- 给出Γ条件 -/
def toFunInvFun (Γ:Type) [AddCommGroup Γ]:Γ × Γ ≃+ Γ × Γ where
  toFun c:= (c.2,c.1+c.2)
  invFun c:= (c.2-c.1,c.1)
  left_inv c:= by simp
  right_inv c:= by simp
  map_add' a b:= Prod.ext rfl (add_add_add_comm _ _ _ _)
omit [AddCommGroup Γ] in
/-- 验证eqvSmulGt -/
theorem eqvSmulGt {x:(MSS → Γ) → W.M.F} (hx:CtrEqv x) (c:ℝ≥0):CtrEqv fun E => c • x E :=
  ⟨hx.eqv.smul c,fun E hE => (hx.isCentered E hE).smul c⟩
variable [W.IsDense] {x y:(MSS → Γ) → W.M.F}
/-- 验证add56 -/
theorem add56 (hx:CtrEqv x) (hy:CtrEqv y) (c:ℝ≥0) (hx':CtrEqv (shiftProj W c x)) (hy':CtrEqv (shiftProj W c y))
    {E E' V V':MSS → Γ} (h:LocU (pairV (pairV E E') (pairV V V'))) :
    stabProj (pairV E V) (APF.RMA.box (APF.RMA.box (x E') (c • entF W fun ω => E ω+E' ω)) (APF.RMA.box (y V') (c • entF W fun ω => V ω+V' ω))) =
      (APF.RMA.box (shiftProj W c x E) (shiftProj W c y V)):= by
  obtain ⟨u,u',ind⟩:= indepIff.1 h
  have hF:CtrEqv fun E:MSS → Γ => c • entF W E:= eqvSmulGt sm64 c
  have fix: ∀ {z:(MSS → Γ) → W.M.F} {A A':MSS → Γ},Eqv z → LocU (pairV A A') →
      StabFix (pairV A A') (APF.RMA.box (z A') (c • entF W fun ω => A ω+A' ω)):= fun hz hA =>
    ((eqvStar hz hF.eqv).comp (uniqueSymmApply (toFunInvFun Γ).toEquiv)).evalEqU hA
  have opTgt:= distBd55 ind (smInj E E') (smInj V V') (fix hx.eqv u) (fix hy.eqv u')
    (topEqv hx hF (u.addGt id).swap) (add17 hx.eqv c u ▸ hx'.isCentered E u.computableGt)
  rw [← add17 hx.eqv c u, ← add17 hy.eqv c u',(matIffPolyIff _).1 (hy'.isCentered V u'.computableGt),valEqZero8,mul_zero] at opTgt
  exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm opTgt (sq_nonneg _)))
/-- 传递Le条件 -/
theorem indAll2 (hx:CtrEqv x) (hy:CtrEqv y) (c:ℝ≥0) (hx':CtrEqv (shiftProj W c x)) (hy':CtrEqv (shiftProj W c y))
    (h:Le x y):Le (shiftProj W c x) (shiftProj W c y):= fun E V hE => by
  obtain ⟨B,hB,ind⟩:= isRatLeSqrt (Γ × Γ) hE.1
  have all:LocU (pairV (pairV E fun ω => (B ω).1) (pairV V fun ω => (B ω).2)) :=
    equivComm (indepIff.2 ⟨hE,(hB :),ind.symm⟩:LocU (pairV (pairV E V) B))
  have exMatFull:LocU (pairV (pairV (fun ω => E ω+V ω) fun ω => (B ω).1+(B ω).2) (pairV V fun ω => (B ω).2)) :=
    all.addGt id
  have hF:CtrEqv fun E:MSS → Γ => c • entF W E:= eqvSmulGt sm64 c
  rw [← add56 hx hy c hx' hy' all, ← add56 hx hy c hx' hy' exMatFull,add128]
  have fixed:= compAddGt (toFunInvFun Γ) (star6 hx hF hy.eqv hF.eqv h (sm68.smul c)) _ _ all
  exact congrArg (stabProj (pairV E V)) fixed
end APF.PPM.AddEquivEquiv
end
end

/- P.M87483 -/
section
open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace APF.PPM.InftyIsDns
open RMA CAT0 ResGeo RenamingSubset
variable {p:ℕ} [Fact p.Prime]
section Curves
variable {M:FMS.{0} (PFC p)} {N:Finset (OnePoint (PFC p))} {z z':OnePoint (PFC p) → M.F}
/-- 验证precA -/
theorem precA {n n':M.F} (hn:(APF.RMA.box n n') = 0) (hk: ∀ v ∈ N,RMA.BindD n n' (z v)) (s) :
    RMA.BindD n n' (frobLim p N z s) :=
  (L2F.IsOpp.sEqStep hn _).1 (oneLab p N z s hn fun v hvAux => (L2F.IsOpp.sEqStep hn _).2 (hk v hvAux))
/-- 验证toNatE -/
theorem toNatE {n n':M.F} (hn:(APF.RMA.box n n') = 0) (hk: ∀ v ∈ N,RMA.BindD n n' (z v))
    (a:OnePoint (PFC p) → ℝ≥0) (s) :
    frobLim p N (fun v => (APF.RMA.box (z v) (a v • n))) s = (APF.RMA.box (frobLim p N z s) ((∑ v ∈ N,a v) • n)) :=
  sum6 p N z s hn (fun v hvAux => (L2F.IsOpp.sEqStep hn _).2 (hk v hvAux)) a
/-- 核对p条件 -/
theorem partIndOnGt {P:Set M.F} (hP:BoxSum P) {x:OnePoint (PFC p) → M.F}
    {φ:OnePoint (PFC p) → M.F → ℝ} (hz: ∀ v ∈ N,z v ∈ P) (hx: ∀ v,CharZero2 P (x v) (φ v)) {y:M.F}
    (hy:CharZero2 P y fun u => ∑ v ∈ N,φ v u) (s):frobLim p N (fun v => (APF.RMA.box (z v) (x v))) s = (APF.RMA.box (frobLim p N z s) y):= by
  classical
  have part: ∀ D ⊆ N, ∃ y,CharZero2 P y (fun u => ∑ v ∈ D,φ v u) ∧
      frobLim p N (fun v => if v ∈ D then (APF.RMA.box (z v) (x v)) else z v) s = (APF.RMA.box (frobLim p N z s) y):= by
    intro D
    induction D using Finset.induction_on with
    | empty => exact fun _ => ⟨0,CharZero2.aevalIff hP,by simp⟩
    | insert a D ha ih =>
      intro hD
      obtain ⟨y,hy,e⟩:= ih ((Finset.subset_insert a D).trans hD)
      obtain ⟨n',topA,par⟩:= (hx a).lamEqRk
      have mem: ∀ v ∈ N,(if v ∈ D then (APF.RMA.box (z v) (x v)) else z v) ∈ P:= fun v hvAux => by
        split_ifs
        exacts [hP.box _ (hz v hvAux) _ (hx v).mem,hz v hvAux]
      have one:= toNatE topA (fun v hvAux => par _ (mem v hvAux)) (fun v => if v = a then 1 else 0) s
      rw [Finset.sum_ite_eq',ite_eq_left (hD (Finset.mem_insert_self a D)),one_smul] at one
      refine ⟨(APF.RMA.box y (x a)),(hy.box hP (hx a)).congr fun u _ => by rw [Finset.sum_insert ha,add_comm], ?_⟩
      rw [← RMA.BindD.elimA topA (precA topA (fun v hvAux => par _ (hz v hvAux)) s) (par y hy.mem), ← e, ← one]
      refine rangeOnePtEq p _ _ _ _ fun v _ => ?_
      by_cases hvAux:v = a
      · simp [hvAux,ha]
      · simp [hvAux]
  obtain ⟨y',hy',e⟩:= part N subset_rfl
  rw [hy.isomorphicA hy' fun _ _ => rfl, ← e]
  exact rangeOnePtEq p _ _ _ _ fun v hvAux => (ite_eq_left hvAux).symm
/-- 验证smId37 -/
theorem smId37 (h: ∀ s ∉ N,frobLim p N z s = frobLim p N z' s):sm34 p N z = sm34 p N z':= by
  have off: ∀ᶠ s in cofinite,s ∉ N:= N.eventually_cofinite_notMem
  have prod: ∀ r,(∀ s ∉ N,radius (frobLim p N z s) = r) → cPair (sm34 p N z) (sm34 p N z') = r^2:= fun r hr =>
    tendsto_nhds_unique ((sm34 p N z).tendstoGtMat (sm34 p N z')) (tendsto_const_nhds.congr' (off.mono fun s hs => by
      simp only [smId2, ← h s hs,matEqPow,hr s hs]))
  have left:= prod _ fun s _ => (smId7 p N z s).symm
  have right:= prod _ fun s hs => (congrArg radius (h s hs)).trans (smId7 p N z' s).symm
  refine dist_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 ?_)
  rw [intIoi]
  linarith
/-- 核对map条件 -/
theorem memLeftInvFunGt (C:Finset (OnePoint (ZMod p))) (z:OnePoint (PFC p) → M.F) (s) :
    frobLim p (C.map (ptEmb p)) z (ptEmb p s) = fibZMod p C (fun v => z (ptEmb p v)) s :=
  rangeOnePtEq p _ _ _ _ fun v hvAux => by
    obtain ⟨w, -, rfl⟩:= Finset.mem_map.1 hvAux
    rw [Function.leftInverse_invFun (ptEmb p).injective]
end Curves
variable {W:ResGG p} {j:ℕ}
/-- 验证actGt5 -/
theorem actGt5 (σ:MixRen) (N) (z:OnePoint (PFC p) → W.M.F) (s) :
    σ • frobLim p N z s = frobLim p N (fun v => σ • z v) s :=
  (appRange p _ _ _ (W.act.hom σ) (W.rank_act σ Unit)).symm
variable [W.IsDense] {g:stabPow p j} {β:OnePoint (PFC p) → ℕ →₀ ℝ} {z:OnePoint (PFC p) → W.M.F}
set_option maxHeartbeats 700000 in
/-- 验证sumMem26 -/
theorem sumMem26 {d:ℕ} {N:Finset (OnePoint (PFC p))} (hz: ∀ v ∈ N,RangeTop d g (β v) (z v)) (s) :
    RangeTop d g (∑ v ∈ N,β v) (frobLim p N z s):= by
  obtain ⟨I,on,hI⟩:= powNotI fun v hvAux => (hz v hvAux).1
  refine iffIm.2 ⟨⟨I,fun a I' ha hd => ?_,hI⟩,
    precA (M:= W.M) (N:= N) (z:= z) (smSz3 (W:= W) _) (fun v hvAux => (iffIm.1 (hz v hvAux)).2.1) s,fun σ hσ => ?_⟩
  · rw [actGt5]
    exact rangeOnePtEq p _ _ _ _ fun v hvAux => on v hvAux a I' ha hd
  · rw [← partIndOnGt evalIffSmul3 (fun v hvAux => zMem5 (on v hvAux) hI g) (fun v => sumGt smMod4 g (β v))
      (sumGt3 smMod4 g N β),actGt5]
    exact rangeOnePtEq p _ _ _ _ fun v hvAux => (iffIm.1 (hz v hvAux)).2.2 σ hσ
variable {D:DigMod W} {η l:ℝ} (h:ResGeo.WinOK p η l) {G:PPF W j} (hG:IsGoodRule D η l j G)
include h hG
/-- 验证sumMem9 -/
theorem sumMem9 {N:Finset (OnePoint (PFC p))} (hz: ∀ v ∈ N,AtTopMat G g (β v) (z v)) (s) :
    AtTopMat G g (∑ v ∈ N,β v) (frobLim p N z s):= by
  filter_upwards [(eventually_all_finset N).2 hz,sgRange g (∑ v ∈ N,β v)] with d a b
  have prec:= sumMem26 (fun v hvAux => (a v hvAux).1) s
  refine ⟨prec,le_antisymm (matBd32 h hG b.1 b.2 prec) ?_⟩
  have comapBd:coordSum G d ∈ rkRange W evenEmb g :=
    Set.mem_of_eq_of_mem (rangeE22 (leSucc h hG) b.1) (spanMem (leSucc h hG).eqvRefl.eqv)
  have splitSum:= ((sumGt3 evenEmb g N β).lowE _ comapBd).trans
    (Finset.sum_congr rfl fun v _ => ((sumGt evenEmb g (β v)).lowE _ comapBd).symm)
  rw [splitSum, ← Finset.sum_congr rfl fun v hvAux => (a v hvAux).2,matE]
  simpa only [matE (coordSum G d)] using matBd6 p N z s (coordSum G d)
/-- 验证memMemGt -/
theorem memMemGt (O:LiftingModel D η l G) {C:Finset (OnePoint (ZMod p))}
    (hz: ∀ v ∈ C.map (ptEmb p),AtTopMat G g (β v) (z v)) (s:OnePoint (ZMod p)) :
    O.embed (frobLim p (C.map (ptEmb p)) z (ptEmb p s)) = frobLim p (C.map (ptEmb p)) (fun v => O.embed (z v)) (ptEmb p s):= by
  rw [memLeftInvFunGt,memLeftInvFunGt]
  exact labEqCard h hG O.T C (fun v hvAux => hz _ (Finset.mem_map_of_mem _ hvAux)) s
/-- 验证cardLeEqGt -/
theorem cardLeEqGt (O:LiftingModel D η l G) {C:Finset (OnePoint (ZMod p))} (h3:3 ≤ C.card)
    (hz: ∀ v ∈ C.map (ptEmb p),AtTopMat G g (β v) (z v)) {s} (hs:s ∉ C.map (ptEmb p)) :
    O.embed (frobLim p (C.map (ptEmb p)) z s) = frobLim p (C.map (ptEmb p)) (fun v => O.embed (z v)) s:= by
  refine distLeAntisymmGt p _ z O.T.embed (by rwa [Finset.card_map]) hs (le_of_eq ?_)
  rw [sqEqNonnegEq p _ _ s (ptEmb p OnePoint.infty),sqEqNonnegEq p _ z s (ptEmb p OnePoint.infty),
    ← memMemGt h hG O hz,O.matIdEq2]
end APF.PPM.InftyIsDns
end
end

/- P.M72355 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace APF.PPM.InftyIsDns
open RMA CAT0 ResGeo OneIco
variable {p:ℕ} [Fact p.Prime]
open Classical in
/-- 定义oneMod26 -/
def oneMod26 (p:ℕ) [Fact p.Prime]:Finset (OnePoint (ZMod p)) :=
  {((0:ZMod p):OnePoint (ZMod p)),((1:ZMod p):OnePoint (ZMod p)),OnePoint.infty}
open Classical in
/-- 定义comapEqVal -/
def comapEqVal {α:Type} (a b c:α) (v:OnePoint (PFC p)):α :=
  if v = ((0:PFC p):OnePoint (PFC p)) then a else if v = ((1:PFC p):OnePoint (PFC p)) then b else c
/-- 验证zEqOnePt -/
theorem zEqOnePt:ptEmb (K:= PFC p) p ((0:ZMod p):OnePoint (ZMod p)) = ((0:PFC p):OnePoint (PFC p)) :=
  congrArg OnePoint.some (map_zero (algebraMap (ZMod p) (PFC p)))
/-- 验证eval34 -/
theorem eval34:ptEmb (K:= PFC p) p ((1:ZMod p):OnePoint (ZMod p)) = ((1:PFC p):OnePoint (PFC p)) :=
  congrArg OnePoint.some (map_one (algebraMap (ZMod p) (PFC p)))
/-- 核对p条件 -/
theorem mapSingletonEq:oneMod3 p = (oneMod26 p).map (ptEmb p):= by
  classical
  rw [oneMod3,oneMod26,Finset.map_insert,Finset.map_insert,Finset.map_singleton,zEqOnePt,eval34]
  congr
/-- 把基数化为3 -/
theorem card21:(oneMod26 p).card = 3:= by
  classical
  rw [oneMod26,Finset.card_insert_of_notMem (by simp),Finset.card_insert_of_notMem (by simp),Finset.card_singleton]
/-- 验证zMod52 -/
theorem zMod52 {α:Type} [AddCommMonoid α] (a b c:α): ∑ v ∈ oneMod3 p,comapEqVal a b c v = a+b+c:= by
  classical
  rw [oneMod3,Finset.sum_insert (by simp),Finset.sum_insert (by simp),Finset.sum_singleton,add_assoc]
  simp [comapEqVal]
/-- 给出p条件 -/
abbrev contDiffAtA (j:ℕ) (s:OnePoint (ZMod p)):FpSpace p:= OneIco.matE10 (1:stabPow p j) s
variable {W:ResGG p} {j:ℕ} {D:DigMod W} {η l:ℝ} {G:PPF W j} [W.IsDense]
/-- 定义ComplIsRev -/
def ComplIsRev (O:LiftingModel D η l G) (g:stabPow p j) (γ:ℝ → ℝ≥0) (w:FpSpace p × ℝ≥0 × ℝ≥0) (u:W.M.F):Prop :=
  w.1 ≠ 0 ∧ AtTopMat G g (Finsupp.single 0 (w.2.1:ℝ)+Finsupp.single 1 (w.2.2:ℝ)) u ∧
    O.embed u = (APF.RMA.box (APF.RMA.box (O.Z.F γ w.1) (w.2.2 • O.G' (column g 1))) (w.2.1 • O.G' (column g 0)))
/-- 给出g条件 -/
def ComputableIrr (g:stabPow p j):Prop:= LevelLift.smSMon g {0,1} = LevelLift.smSMon 1 {0,1}
variable {O:LiftingModel D η l G} (h:ResGeo.WinOK p η l) (hG:IsGoodRule D η l j G) {c:ℝ≥0} {γ:ℝ → ℝ≥0} {q:PPF W (j+1)}
  {g:stabPow p j}
include h hG
/-- 化简证明zRk -/
theorem zRk (hq:O.Lift c γ q) (g:stabPow p j):ComplIsRev O g γ (reduceP (column g 0),c,0) (q (evenFm (column g 0))) :=
  ⟨IsDnsTop.zNeZero g 0,by simpa using hq.finsuppSingle2 h hG g 0,by
    rw [hq.smEqMod h hG (IsDnsTop.zNeZero g 0),RMA.valEqZero3,boxEqTop,boxMidEqL]⟩
/-- 化简证明zRk2 -/
theorem zRk2 (hq:O.Lift c γ q) (g:stabPow p j):ComplIsRev O g γ (reduceP (column g 1),0,c) (q (evenFm (column g 1))) :=
  ⟨IsDnsTop.zNeZero g 1,by simpa using hq.finsuppSingle2 h hG g 1,by
    rw [hq.smEqMod h hG (IsDnsTop.zNeZero g 1),RMA.valEqZero3,boxEqTop,boxMidEqL]⟩
/-- V'下g和1同值 -/
theorem zeroNeOneSingleEq (hg:ComputableIrr g):V' O g = V' O 1:= by
  rw [V',V',LevelLift.rk2 O h hG g zero_ne_one,LevelLift.rk2 O h hG 1 zero_ne_one,leModEq h hG g 1 _ _ hg]
omit h hG in
/-- 核对G条件 -/
theorem finsuppSingleIff (hg:ComputableIrr g) {u:W.M.F}:AtTopMat G g (finsuppSingle14 c) u ↔ AtTopMat G 1 (finsuppSingle14 c) u:= by
  rw [finsuppSingle14, ← LevelLift.finsuppEqFinsupp zero_ne_one]
  exact ⟨LevelLift.finsuppSingle5 hg,LevelLift.finsuppSingle5 hg.symm⟩
/-- 验证addGt18 -/
theorem addGt18 (hq:O.Lift c γ q) (hg:ComputableIrr g) (s) :
    ComplIsRev O g γ (contDiffAtA j s,c,c) (oneMod11 q (fun E => c • G.up (j+1) E) 1 s):= by
  obtain ⟨mem,grA⟩:= finsuppEqMat2 h hG hq 1 s
  have d:= matIdNeZero (1:stabPow p j) s
  refine ⟨d,(finsuppSingleIff (G:= G) hg).2 mem, ?_⟩
  rw [grA, ← zeroNeOneSingleEq h hG hg,(starE O h hG g).shift (memA O h hG g hq.isBddWt d).1]
/-- 定义zOnePt2 -/
def zOnePt2 (O:LiftingModel D η l G) (γ:ℝ → ℝ≥0) (s:OnePoint (PFC p)):O.T.N.F :=
  frobLim p (oneMod3 p) (fun v => O.Z.F γ (comapEqVal (contDiffAtA j (0:ZMod p)) (contDiffAtA j (1:ZMod p)) (contDiffAtA j OnePoint.infty) v)) s
omit h hG [W.IsDense] in
/-- 验证aevalId23L -/
theorem aevalId23L (s:OnePoint (ZMod p)):zOnePt2 O γ (ptEmb p s) = eval3 O γ 1 (oneMod26 p) s:= by
  rw [zOnePt2,mapSingletonEq,memLeftInvFunGt]
  refine memInvFunEq _ s fun v hvAux => congrArg _ ?_
  simp only [oneMod26,Finset.mem_insert,Finset.mem_singleton] at hvAux
  rcases hvAux with rfl | rfl | rfl
  · simp [comapEqVal,zEqOnePt]
  · simp [comapEqVal,eval34]
  · exact (ite_eq_right (OnePoint.infty_ne_coe _)).trans (ite_eq_right (OnePoint.infty_ne_coe _))
/-- 验证evalEqMap -/
theorem evalEqMap (hγ:IsBddWt p γ) (hg:ComputableIrr g) {a₀ a₁ a₂ b₀ b₁ b₂ e:ℝ≥0} {u₀ u₁ lamSm:W.M.F}
    (h₀:ComplIsRev O g γ (contDiffAtA j (0:ZMod p),a₀,b₀) u₀) (h₁:ComplIsRev O g γ (contDiffAtA j (1:ZMod p),a₁,b₁) u₁)
    (h₂:ComplIsRev O g γ (contDiffAtA j OnePoint.infty,a₂,b₂) lamSm) (ha:a₀+a₁+a₂ = e) (hb:b₀+b₁+b₂ = e)
    {s:OnePoint (PFC p)} (hs:s ∉ oneMod3 p ∨ ∃ t,ptEmb p t = s) :
    frobLim p (oneMod3 p) (oneMod8 u₀ u₁ lamSm) s ∈ sub15 G 1 ∧
      O.embed (frobLim p (oneMod3 p) (oneMod8 u₀ u₁ lamSm) s) = (APF.RMA.box (zOnePt2 O γ s) (e • V' O 1)):= by
  have T:= starE O h hG g
  set d:OnePoint (PFC p) → FpSpace p:= comapEqVal (contDiffAtA j (0:ZMod p)) (contDiffAtA j (1:ZMod p)) (contDiffAtA j OnePoint.infty)
  have all: ∀ v,ComplIsRev O g γ (d v,comapEqVal a₀ a₁ a₂ v,comapEqVal b₀ b₁ b₂ v) (oneMod8 u₀ u₁ lamSm v):= fun v => by
    simp only [d,comapEqVal,oneMod8]
    split_ifs <;> assumption
  have mem:= fun v (_:v ∈ oneMod3 p) => (all v).2.1
  have comapBd:= fun v => memA O h hG g hγ (all v).1
  constructor
  · have:= sumMem9 h hG mem s
    rw [Finset.sum_add_distrib, ← Finsupp.single_finsetSum, ← Finsupp.single_finsetSum, ← NNReal.coe_sum,
      ← NNReal.coe_sum,zMod52,zMod52,ha,hb] at this
    exact AtTopMat.uMem ((finsuppSingleIff (G:= G) hg).1 this)
  have bot:O.embed (frobLim p (oneMod3 p) (oneMod8 u₀ u₁ lamSm) s) =
      frobLim p (oneMod3 p) (fun v => O.embed (oneMod8 u₀ u₁ lamSm v)) s:= by
    rw [mapSingletonEq] at mem hs ⊢
    rcases hs with hs | ⟨t,rfl⟩
    exacts [cardLeEqGt h hG O card21.ge mem hs,memMemGt h hG O mem t]
  rw [bot,rangeOnePtEq p _ _ _ s fun v _ => (all v).2.2,
    toNatE T.hValueEqZero_7 fun v _ => RMA.BindD.box T.hValueEqZero_7 (comapBd v).1 (T.keep.smul _),
    toNatE T.hValueEqZero_2 fun v _ => (comapBd v).2,zMod52,zMod52,ha,hb, ← zeroNeOneSingleEq h hG hg,
    ← T.shift (precA T.hValueEqZero_7 (fun v _ => (comapBd v).1) s)]
  rfl
end APF.PPM.InftyIsDns
end
end

/- P.M68175 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace APF.PPM.InftyIsDns
open RMA CAT0 ResGeo OneIco
variable {p:ℕ} [Fact p.Prime] {W:ResGG p} {j:ℕ} {D:DigMod W} {η l:ℝ} {G:PPF W j} [W.IsDense]
  {O:LiftingModel D η l G} (h:ResGeo.WinOK p η l) (hG:IsGoodRule D η l j G) {c:ℝ≥0} {γ:ℝ → ℝ≥0} {q:PPF W (j+1)}
/-- 定义eXA -/
abbrev eXA (p j:ℕ):MSS → ZMod (p^(j+1)):= evenFm (column (1:stabPow p j) 0)
/-- 定义mvP12 -/
abbrev mvP12 (p j:ℕ):MSS → ZMod (p^(j+1)):= evenFm (column (1:stabPow p j) 1)
/-- 把oneMod化为X -/
theorem zModEqX3 (X Y:MSS → ZMod (p^(j+1))):oneMod X Y ((0:ZMod p):OnePoint (ZMod p)) = X:= by
  simp [oneMod]
/-- 验证zEqAdd4 -/
theorem zEqAdd4 (X Y:MSS → ZMod (p^(j+1))) :
    oneMod X Y ((1:ZMod p):OnePoint (ZMod p)) = fun ω => X ω+Y ω:= by
  simp [oneMod,ZMod.val_one]
/-- 验证zMod50 -/
theorem zMod50:contDiffAtA j ((0:ZMod p):OnePoint (ZMod p)) = reduceP (column (1:stabPow p j) 0):= by simp [contDiffAtA,OneIco.matE10,oneMod9]
include h hG
/-- 验证mvPMid -/
theorem mvPMid (hq:O.Lift c γ q) {s:OnePoint (PFC p)} (hs:s ∉ oneMod3 p ∨ ∃ t,ptEmb p t = s) :
    let z:= oneMod8 (q (eXA p j)) (APF.RMA.box (q (fun ω => eXA p j ω+mvP12 p j ω)) (c • G.up (j+1) (mvP12 p j))) (q (mvP12 p j))
    frobLim p (oneMod3 p) z s ∈ sub15 G 1 ∧ O.embed (frobLim p (oneMod3 p) z s) = (APF.RMA.box (zOnePt2 O γ s) ((c+c) • V' O 1)):= by
  have mid:= addGt18 h hG hq (g:= 1) rfl (1:ZMod p)
  rw [oneMod11,lab,zEqAdd4] at mid
  exact evalEqMap h hG hq.isBddWt rfl (zMod50 (p:= p) ▸ zRk h hG hq 1) mid (zRk2 h hG hq 1) (add_zero _)
    (by rw [zero_add]) hs
/-- 验证mvPMod -/
theorem mvPMod (hq:O.Lift c γ q) {s:OnePoint (PFC p)} (hs:s ∉ oneMod3 p ∨ ∃ t,ptEmb p t = s) :
    let z:= oneMod8 (APF.RMA.box (q (eXA p j)) (c • G.up (j+1) (mvP12 p j))) (q fun ω => eXA p j ω+mvP12 p j ω) (q (mvP12 p j))
    frobLim p (oneMod3 p) z s ∈ sub15 G 1 ∧ O.embed (frobLim p (oneMod3 p) z s) = (APF.RMA.box (zOnePt2 O γ s) ((c+c) • V' O 1)):= by
  obtain ⟨g,f⟩:= fldEqCoord (1:stabPow p j) (1:ZMod p)
  have mid:= addGt18 h hG hq (g:= g) f.span (0:ZMod p)
  have fst:= zRk h hG hq g
  have snd:= zRk2 h hG hq g
  rw [oneMod11,lab,zModEqX3] at mid
  rw [f.line,f.hZMod5,zEqAdd4] at fst
  rw [f.hSmMod,f.hZMod4] at snd
  exact evalEqMap h hG hq.isBddWt f.span mid fst snd (add_zero _) (by rw [add_zero]) hs
omit h hG in
omit [GsGeo.IsDense W] in
/-- 核对box条件 -/
private theorem boxPairWeight {d e:FpSpace p} (hγ:IsBddWt p γ)
    (ind:LinearIndependent (ZMod p) ![d,e]) :
    RMA.box (RMA.box (O.Z.F γ d) (O.Z.F γ e)) (O.Z.F γ d) =
    RMA.box (O.Z.F (γ+γ) d) (O.Z.F γ e):= by
  have d₀:d ≠ 0:= ind.ne_zero 0
  have d₁:e ≠ 0:= ind.ne_zero 1
  have boxWeights {d:FpSpace p} (hd:d ≠ 0):BoxSum {x | ∃ a,IsBddWt p a ∧ O.Z.F a d = x}:= by
    constructor
    · exact ⟨0,constMes,O.Z.valEqZero25 hd⟩
    · rintro c _ ⟨a,ha,rfl⟩; exact ⟨_,ha.smul c,O.Z.smulEq ha c hd⟩
    · rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩; exact ⟨_,ha.add hb,O.Z.add13 ha hb hd⟩
  have outPr:= (dist39 (M:= O.T.N) (x:= O.Z.F γ d) (x':= O.Z.F γ d) (y:= O.Z.F γ e) (y':= 0) (boxWeights d₀) (boxWeights d₁)
    (by rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩; exact O.Z.matEqZero7 ha hb ind)
    ⟨γ,hγ,rfl⟩ ⟨γ,hγ,rfl⟩ ⟨γ,hγ,rfl⟩ (boxWeights d₁).zero).2.2
  rw [boxEqTop,boxEqTop, ← O.Z.add13 hγ hγ d₀] at outPr
  exact outPr
/-- 核对q条件 -/
private theorem sumAtFinitePoint (hq:O.Lift c γ q) (s:ZMod p) :
    oneMod11 q q 1 (s:OnePoint (ZMod p)) = (APF.RMA.box (q (eXA p j)) (q (mvP12 p j))):= by
    simpa only [nsmul_eq_mul,oneMod11,lab,oneMod,oneMod2] using
      (hq.mono h hG hq le_rfl fun _ _ => le_rfl).valLeSz hq.ctrEqv.eqv hq.ctrEqv.eqv s.val (smRk4 1)
/-- 核对box条件 -/
private theorem boxExchange {g:stabPow p j} {x y:O.T.N.F} (hx:O.NegZeroBox g x) (hy:O.NegZeroBox g y) (c:ℝ≥0) :
    RMA.box (RMA.box (c • V' O g) (RMA.box x y)) (RMA.box (c • V' O g) x) =
    RMA.box ((c+c) • V' O g) (RMA.box (RMA.box x y) x):= by
  have prod:= (O.rkMat h hG ((O.evalIffSmul7 h hG g).box _ hx _ hy) hx c c c c).2
  rw [← boxE,add5] at prod
  exact prod
/-- 核对box条件 -/
private theorem assemblePair {g:stabPow p j} {d e:FpSpace p} {u v:W.M.F} (hg:IsBddWt p γ)
    (ind:LinearIndependent (ZMod p) ![d,e])
    (l:AtTopMat G g (finsuppSingle14 c) u ∧ O.embed u = RMA.box (RMA.box (O.Z.F γ d) (O.Z.F γ e)) (c • V' O g))
    (r:AtTopMat G g (finsuppSingle14 c) v ∧ O.embed v = RMA.box (O.Z.F γ d) (c • V' O g)) :
    RMA.box u v ∈ sub15 G g ∧ O.embed (RMA.box u v) =
      RMA.box (RMA.box (O.Z.F (γ+γ) d) (O.Z.F γ e)) ((c+c) • V' O g):= by
  have hd:d ≠ 0:= ind.ne_zero 0
  have he:e ≠ 0:= ind.ne_zero 1
  have hx:= O.sgEvalIff h hG g hg hd
  have hy:= O.sgEvalIff h hG g hg he
  have outPr:= boxPairWeight (O:= O) (d:= d) (e:= e) hg ind
  have prod:= boxExchange h hG hx hy c
  refine ⟨AtTopMat.uMem (l.1.box h hG r.1), ?_⟩
  rw [O.huMatEq2 h hG (AtTopMat.uMem l.1) (AtTopMat.uMem r.1),l.2,r.2,boxMidEqL _ (c • V' O g),boxMidEqL _ (c • V' O g),prod,outPr,boxMidEqL]
set_option maxHeartbeats 850000 in
/-- 核对box条件 -/
private theorem mvPOnePointPair (g:stabPow p j) (hq:O.Lift c γ q) (s:OnePoint (ZMod p)) :
    let u:= (APF.RMA.box (oneMod11 q q g s) (oneMod11 q (fun E => c • G.up (j+1) E) g s))
    u ∈ sub15 G g ∧
      O.embed u = (APF.RMA.box (APF.RMA.box (O.Z.F (γ+γ) (matE10 g s)) (O.Z.F γ (matE10 g (oneMod15 s)))) ((c+c) • V' O g)):= by
  exact assemblePair h hG (O:= O) (d:= matE10 g s) (e:= matE10 g (oneMod15 s)) hq.isBddWt
    (liZMod4 (liZMod g) s) (finsuppSingleEqMat h hG hq hq g s) (finsuppEqMat2 h hG hq g s)
set_option maxHeartbeats 400000 in
/-- 验证mvPOnePt -/
theorem mvPOnePt (hq:O.Lift c γ q) (s:ZMod p) :
    let u:= (APF.RMA.box (APF.RMA.box (q (eXA p j)) (q (mvP12 p j))) (oneMod11 q (fun E => c • G.up (j+1) E) 1 s))
    u ∈ sub15 G 1 ∧
      O.embed u = (APF.RMA.box (APF.RMA.box (O.Z.F (γ+γ) (contDiffAtA j s)) (O.Z.F γ (contDiffAtA j OnePoint.infty))) ((c+c) • V' O 1)):= by
  rw [← sumAtFinitePoint h hG hq s]
  have eq:= mvPOnePointPair h hG 1 hq (s:OnePoint (ZMod p))
  rw [show oneMod15 (s:OnePoint (ZMod p)) = OnePoint.infty from rfl] at eq
  exact eq
/-- 核对γ条件 -/
theorem distLeCard10 (s:ZMod p) :
    let γ:= (lo η l).toNNReal • winInd η l
    dist (eval3 O γ 1 (oneMod26 p) s) (APF.RMA.box (O.Z.F (γ+γ) (contDiffAtA j s)) (O.Z.F γ (contDiffAtA j OnePoint.infty)))^2 ≤
      2*(η*l)^2*winMass η:= by
  intro γ
  have hγ:IsBddWt p γ:= (indicatorBase2 η l).smul _
  have eγ: ∀ μ,(γ μ:ℝ) = lo η l*(1:ℝ≥0)*winInd η l μ:= fun μ => by
    simp [γ,Real.coe_toNNReal _ (valPos9 h).le]
  have three:2*Real.exp (winMass η) ≤ (oneMod26 p).card*((1:ℝ≥0):ℝ):= by
    rw [card21]
    push_cast
    linarith [h.expBd2.2.2,h.eta_lt]
  have coneMemNe:= APF.ResGeo.OneIco.mul113 h le_rfl three eγ
  have ind:= liZMod4 (liZMod (1:stabPow p j)) (s:OnePoint (ZMod p))
  have on:= smulMeasRealToNNReal hγ (oneMod26 p).card
  have off:= indicatorSingleton hγ
  have size:0 ≤ η*l:= mul_nonneg h.eta_pos.le (by linarith [h.two_le_l])
  have finsuppStrictBd:0 ≤ winMass η:= by linarith [h.expBd2.1,h.eta_pos]
  have opTgt: ∀ μ, |(μ-lo η l)*winInd η l μ| ≤ η*l*winInd η l μ:= fun μ => by
    by_cases hw:μ ∈ window η l
    · rw [indicatorEqOne hw,NNReal.coe_one,mul_one,mul_one,abs_of_nonneg (sub_nonneg.2 hw.1.le)]
      have:= hw.2
      rw [hiEnd] at this
      rw [lo]
      linarith
    · simp [indicatorEqZero hw]
  have b₀:= distLeReal O.Z (O.castGtNeSec h hG) h (ind.ne_zero 0) on (hγ.add hγ) size fun μ _ => by
    refine (opTgt μ).trans_eq' ((abs_neg _).symm.trans (congrArg _ ?_))
    rw [(coneMemNe μ).2.1,Pi.add_apply,NNReal.coe_add,eγ,card21]
    push_cast
    ring
  have b₁:= distLeReal O.Z (O.castGtNeSec h hG) h (ind.ne_zero 1) off hγ size fun μ _ => by
    refine (opTgt μ).trans_eq' (congrArg _ ?_)
    rw [(coneMemNe μ).2.2,eγ]
    push_cast
    ring
  rw [show eval3 O γ 1 (oneMod26 p) s = _ from O.Z.card11 (liZMod (1:stabPow p j)) hγ (oneMod26 p) (fun μ _ => (coneMemNe μ).1) (sNe (s:OnePoint (ZMod p)))]
  refine (dist33 O.Z ind on off (hγ.add hγ) hγ).trans_le
    ((add_le_add (pow_le_pow_left₀ dist_nonneg b₀ 2) (pow_le_pow_left₀ dist_nonneg b₁ 2)).trans_eq ?_)
  rw [mul_pow,Real.sq_sqrt finsuppStrictBd]
  ring
/-- 核对PPF条件 -/
theorem toNNRealDist_2 (hq:O.Lift (lo η l).toNNReal ((lo η l).toNNReal • winInd η l) q) (s:ZMod p) :
    let y:PPF W (j+1):= fun E => (lo η l).toNNReal • G.up (j+1) E
    dist (frobLim p (oneMod3 p) (oneMod8 (q (eXA p j)) (APF.RMA.box (q (fun ω => eXA p j ω+mvP12 p j ω)) (y (mvP12 p j))) (q (mvP12 p j)))
      (ptEmb p s)) (APF.RMA.box (APF.RMA.box (q (eXA p j)) (q (mvP12 p j))) (oneMod11 q y 1 s))^2 ≤ 2*(η*l)^2*winMass η:= by
  obtain ⟨mem,grA⟩:= mvPMid h hG hq (.inr ⟨(s:OnePoint (ZMod p)),rfl⟩)
  obtain ⟨mem',hClsE⟩:= mvPOnePt h hG hq s
  have T:= starE O h hG 1
  intro y
  rw [← O.dist38 h hG mem mem',grA,hClsE,aevalId23L,T.distBd (eval75 h hG hq.isBddWt 1 _ _)
    (T.boxOnePt (memA O h hG 1 (hq.isBddWt.add hq.isBddWt) (matIdNeZero _ _)) (memA O h hG 1 hq.isBddWt (matIdNeZero _ _)))]
  exact distLeCard10 h hG s
end APF.PPM.InftyIsDns
end
end

/- P.M71240 -/
section
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.DnsEstimates.CutWt
open APF RMA CAT0 ResGeo ResGeo.LevelLift
variable {p:ℕ} [Fact p.Prime] {W:ResGG p} {j:ℕ} {η l η' l':ℝ} {D:DigMod W} {G:PPF W j}
/-- 给出u条件 -/
class MsClass.{u}:Type u where
  S:Set ℝ
  measGt:MeasurableSet S
variable [K:MsClass]
/-- 定义maxLeRange -/
def maxLeRange (η l:ℝ):ℝ → ℝ≥0:= K.S.indicator (ResGeo.windowTent η l)
omit [Fact (Nat.Prime p)] in
/-- 验证unfoldProp -/
theorem unfoldProp (η l:ℝ):IsBddWt p (maxLeRange η l):= (ResGeo.unfoldProp η l).indicatorA K.measGt
section flat16
variable {pr36 pr37:ℝ → ℝ≥0}
/-- 验证aevalId17L -/
theorem aevalId17L (hb:PrIndicator p η' l' pr36 pr37) (h':ResGeo.WinOK p η' l') (i:ℕ) {μ:ℝ}
    (hμ:μ ∈ Set.Ico (1:ℝ) p) :
    liftWt η l j (eval8 p l') (K.S.indicator pr36) i μ-ResGeo.eval4 η' l' = liftWt η l j (hiEndNNReal η' l') (maxLeRange η' l') i μ ∧
      liftWt η l j (eval8 p l') (K.S.indicator pr37) i μ-ResGeo.eval4 η' l' = liftWt η l j (hiEndNNReal η' l') 0 i μ:= by
  obtain ⟨v₁,v₂⟩:= hb.val μ hμ
  have plus:K.S.indicator pr36 μ-ResGeo.eval4 η' l' = maxLeRange η' l' μ:= by
    by_cases hS:μ ∈ K.S <;> simp [maxLeRange,hS,v₂]
  have minus:K.S.indicator pr37 μ-ResGeo.eval4 η' l' = 0:= by
    by_cases hS:μ ∈ K.S <;> simp [hS,tsub_eq_zero_of_le v₁]
  rw [vojtaEqAr h']
  by_cases hw:μ ∈ window η l
  · rcases lt_trichotomy i j with lt | rfl | gt
    · simp [liftWt,winInd,ite_apply,hw,lt,lt.ne]
    · simp [liftWt,winInd,ite_apply,hw,plus,minus]
    · simp [liftWt,winInd,ite_apply,hw,gt.ne',gt.not_gt]
  · by_cases i₀:i = 0 <;> simp [liftWt,winInd,ite_apply,hw,i₀,plus,minus]
/-- 把积化为和 -/
theorem indicatorEqAdd (hb:PrIndicator p η' l' pr36 pr37) (h':ResGeo.WinOK p η' l') {μ:ℝ} (hμ:μ ∈ Set.Ico (1:ℝ) p) :
    (K.S.indicator pr36 μ*maxLeRange η' l' μ:ℝ) = maxLeRange η' l' μ*maxLeRange η' l' μ+ResGeo.eval4 η' l'*maxLeRange η' l' μ:= by
  by_cases hS:μ ∈ K.S
  · simpa [maxLeRange,hS] using hb.indicatorEqAdd h' (Set.subset_univ _) hμ
  · simp [maxLeRange,hS]
end flat16
/-- 定义zModMod -/
def zModMod (O:LiftingModel D η l G) (η' l':ℝ) (a b:VecPow p j):O.T.N.F :=
  (APF.RMA.box (hiEndNNReal η' l' • (APF.RMA.box (O.G' a) (O.G' b))) (O.Z.F (maxLeRange η' l') (reduceP a)))
/-- 定义smZMod27 -/
def smZMod27 (D:DigMod W) (η l:ℝ) (j:ℕ) (η' l':ℝ):W.M.F :=
  (APF.RMA.box (liftFil D η l j (hiEndNNReal η' l') (maxLeRange η' l') (smZMod6 p j 0)) (liftFil D η l j (hiEndNNReal η' l') 0 (smZMod6 p j 1)))
variable [W.IsDense] (O:LiftingModel D η l G) (h:ResGeo.WinOK p η l) (hG:IsGoodRule D η l j G)
include h hG
/-- 把幂化为和 -/
theorem powEqMes2:radius (zModMod O η' l' (bVec 0) (bVec 1))^2 =
    hiEndNNReal η' l'^2*(2*(j*winMass η)) + ∫ μ,(maxLeRange η' l' μ*maxLeRange η' l' μ:ℝ) ∂logMes p:= by
  rw [zModMod,powEqMat,val3,mul_pow,powEqMul11 O h hG, ← matEqPow (O.Z.F _ _),
    O.Z.matEqInt (unfoldProp η' l') (unfoldProp η' l') (zNeZero2 0),O.castGtNeSec h hG,mat4,
    ((succ3 O h hG (zNeZero2 0) (zNeZero2 1)).coneMemNe (unfoldProp η' l')).1 _ (zNeZero2 0)]
  ring
omit hG in
/-- 把幂化为和 -/
theorem smEqMes:radius (smZMod27 D η l j η' l')^2 =
    hiEndNNReal η' l'^2*(2*(j*winMass η)) + ∫ μ,(maxLeRange η' l' μ*maxLeRange η' l' μ:ℝ) ∂logMes p:= by
  have zero:IsBddWt p 0:= IsBddWt.const 0
  rw [← matEqPow,smZMod27,liftFil,liftFil,(addEqMat D (exactsConst (unfoldProp η' l')) (exactsConst zero)
    (exactsConst (unfoldProp η' l')) (exactsConst zero) (generalMod zero_ne_one).valE2).2, ← liftFil, ← liftFil,
    matEqMes h (unfoldProp η' l') (unfoldProp η' l') (generalMod2 0).valE2,matEqMes h zero zero (generalMod2 1).valE2]
  simp
  ring
variable {O} (h':ResGeo.WinOK p η' l') {pr36 pr37:ℝ → ℝ≥0} {u:W.M.F}
include h'
omit K in
/-- 核对G条件 -/
theorem finsuppSingleEval (hu:AtTopMat G 1 (finsuppSingle6 {0,1} (eval8 p l')) u) (i:ℕ) :
    AtTopMat G 1 (finsuppSingle6 {0,1} (hiEndNNReal η' l')) (smMat j (ResGeo.eval4 η' l') u i):= by
  refine finsuppSingle5 (finsuppSingleEq i) ?_
  have e:finsuppSingle6 {0,1} (hiEndNNReal η' l') = finsuppSingle6 {0,1} (eval8 p l') +
      (ResGeo.eval4 η' l':ℝ) • (Finsupp.single 0 (-1)+Finsupp.single 1 (-1)):= by
    rw [finsuppEqFinsupp zero_ne_one,finsuppEqFinsupp zero_ne_one,vojtaEqAr h',smul_add,add_add_add_comm]
    simp
  rw [e]
  exact (finsuppSingle5 (finsuppSingleEq i).symm hu).box h hG ((finsuppSingle10 h hG i).smul (ResGeo.eval4 η' l'))
/-- 幂的上界 -/
theorem finLeInfPlace (hb:PrIndicator p η' l' pr36 pr37)
    (hu:MvPBall O (eval8 p l') (K.S.indicator pr36) (K.S.indicator pr37) u) (i:ℕ) :
    radius (zModMod O η' l' (bVec 0) (bVec 1))^2 ≤ cPair (O.embed (smMat j (ResGeo.eval4 η' l') u i)) (zModMod O η' l' (bVec 0) (bVec 1)):= by
  have hψ:= unfoldProp (p:= p) η' l'
  have g₀:= generalMod (p:= p) (j:= j) zero_ne_one
  obtain ⟨u₀,u₁,ind⟩:= indepIff.1 g₀.valE2
  have comapBd:= succ3 O h hG (zNeZero2 0) (zNeZero2 1)
  set V:= (APF.RMA.box (O.G' (bVec 0)) (O.G' (bVec 1))) with hV
  set ψ:= O.Z.F (maxLeRange η' l') (reduceP (bVec 0:VecPow p j)) with hEvalEqZero_2
  set n:= smZMod24 W j (2*i+2) (2*i+3) with hn
  have n₁: -(2*(j*winMass η)) ≤ cPair (O.embed n) V:= by
    rw [hV,smMod2 O h hG zero_ne_one]
    refine le_trans (le_of_eq ?_) (matBd8 O _ _)
    have f₀:= (leMod h hG).eqv.evalEqU u₀
    have f₁:= (leMod h hG).eqv.evalEqU u₁
    have par:_+_ = _:= top4 (W:= W) (sr29 (sgMod i) (smMat18 (leMod h hG).eqv (leMod h hG).eqv g₀.valE2))
    rw [sgZEqMod,(sgMod i).top,matE,matE74 g₀.valE2 (f₀.mono (smInj _ _)) (f₁.mono (smInj2 _ _)),
      (entropyindep ind).1,mat27 ind (matH u₀.1) (smMat3 u₀.1) (smMat3 u₁.1) f₁,boxMidEqL,
      mat27 ind.symm (matH u₁.1) (smMat3 u₁.1) (smMat3 u₀.1) f₀,(hG.matGtBase h j.le_succ).2.2.2.2.1 _ u₀,
      (hG.matGtBase h j.le_succ).2.2.2.2.1 _ u₁] at par
    rw [matE]
    linarith
  have n₂: -∫ μ,(maxLeRange η' l' μ:ℝ) ∂logMes p ≤ cPair (O.embed n) ψ:= by
    have m₀:= (O.eNNRealLeMetric h hG hψ (sgZMod7 p j i) 0 0).2
    have m₁:= (O.eNNRealLeMetric h hG hψ (sgZMod7 p j i) 1 0).2
    rw [(rkEqSF i).2.2 0 (by omega) (by omega),O.castGtNeSec h hG] at m₀ m₁
    rw [hn, ← sgZEqMod,matTopEq _ zero_ne_one,LiftingModel.embed,
      (dist9 h hG O.T (xMem3 (finsuppSingle9 (G:= G) _ 0)) (xMem3 (finsuppSingle9 (G:= G) _ 1))).2.1,matE]
    refine le_trans (le_of_eq ?_) (matBd _ _ _)
    rw [matE,matE ψ,m₀,m₁]
    simp
  have c₁:eval8 p l'*(2*(j*winMass η)) ≤ cPair V (O.embed u):= by
    rw [hu.grA]
    refine le_trans ?_ ((add_le_add le_rfl (matBd _ _ _)).trans (matBd _ _ _))
    rw [matE2,matEqPow,powEqMul11 O h hG,(comapBd.coneMemNe (hb.hp.indicatorA K.measGt)).1 _ (by simp),
      (comapBd.coneMemNe (hb.hm.indicatorA K.measGt)).1 _ (by simp)]
    simp
  have c₂: ∫ μ,(maxLeRange η' l' μ*maxLeRange η' l' μ:ℝ) ∂logMes p+ResGeo.eval4 η' l' * ∫ μ,(maxLeRange η' l' μ:ℝ) ∂logMes p ≤
      cPair ψ (O.embed u):= by
    rw [hu.grA]
    refine le_trans ?_ ((add_le_add le_rfl (matBd _ _ _)).trans (matBd _ _ _))
    have hd:(Finsupp.single 0 1:FpSpace p) ≠ 0:= by simp
    have hθ:IsBddWt p fun _ => ResGeo.eval4 η' l':= IsBddWt.const _
    have add:= matBd (O.Z.F (maxLeRange η' l') (Finsupp.single 0 1)) (O.Z.F (maxLeRange η' l') (Finsupp.single 0 1))
      (O.Z.F (fun _ => ResGeo.eval4 η' l') (Finsupp.single 0 1))
    rw [← O.Z.add13 hψ hθ hd,O.Z.matEqInt hψ hψ hd,O.Z.matEqInt hψ hθ hd,O.Z.matEqInt hψ (hψ.add hθ) hd,
      integral_mul_const,mul_comm] at add
    rw [matE2,matE,hEvalEqZero_2,(comapBd.coneMemNe hψ).1 _ (zNeZero2 0),zEqFinsupp,
      O.Z.matEqInt hψ (hb.hp.indicatorA K.measGt) hd,O.Z.matEqZero7 hψ (hb.hm.indicatorA K.measGt) (liZMod2 zero_ne_one),
      mul_zero,zero_add,add_zero, ← O.castGtNeSec h hG]
    refine add.trans_eq (integral_congr_ae ?_)
    filter_upwards [show Set.Ico (1:ℝ) p ∈ ae O.Z.m from O.Z.icoEqZero] with μ hμ
    rw [Pi.add_apply,NNReal.coe_add]
    linarith [indicatorEqAdd hb h' hμ]
  rw [smMat,LiftingModel.embed,(dist9 h hG O.T (xMem3 (finsuppSingle5 (finsuppSingleEq i).symm hu.finsuppSingle2))
    (xMem3 ((finsuppSingle10 h hG i).smul (ResGeo.eval4 η' l')))).2.1,O.T.huMatEq,powEqMes2 O h hG,matE]
  refine le_trans ?_ (matBd _ _ _)
  have b₁:= matBd (O.embed u) (hiEndNNReal η' l' • V) ψ
  have b₂:= matBd (O.embed n) (hiEndNNReal η' l' • V) ψ
  rw [matE2] at b₁ b₂
  rw [matE2,zModMod, ← hV, ← hEvalEqZero_2,matE _ (O.embed u),matE _ (O.embed n)]
  rw [matE] at c₁ c₂
  rw [vojtaEqAr h',NNReal.coe_add] at c₁
  have r:= (hiEndNNReal η' l').coe_nonneg
  have t:= (ResGeo.eval4 η' l').coe_nonneg
  linarith [mul_le_mul_of_nonneg_left c₁ r,mul_le_mul_of_nonneg_left b₂ t,mul_le_mul_of_nonneg_left n₂ t,
    mul_le_mul_of_nonneg_left n₁ (mul_nonneg t r)]
/-- sf3含grA及on -/
structure sf3 (O:LiftingModel D η l G) (η' l':ℝ) (u Φ:W.M.F):Prop where
  isUnitComap:Φ ∈ prodMapA G 1 {0,1} (hiEndNNReal η' l')
  grA:O.embed Φ = zModMod O η' l' (bVec 0) (bVec 1)
  on:RenamingDisjoint (flatA p j 0 1) Φ
  opTgt:IsAsymptotic (matMod2 W j) Φ (smZMod27 D η l j η' l')
  cut:StabFix (smZMod9 p j 0 1) Φ → evRange W (ResGeo.eval4 η' l') u = Φ
/-- 验证exLimSig -/
theorem exLimSig (hb:PrIndicator p η' l' pr36 pr37)
    (hu:MvPBall O (eval8 p l') (K.S.indicator pr36) (K.S.indicator pr37) u): ∃ Φ,sf3 O η' l' u Φ:= by
  have hp:3 ≤ p:= by linarith [h.seven_le]
  have coneMemNe:= fun {a} (ha:IsBddWt p a) => exactsConst (η:= η) (l:= l) (j:= j) (ϱ:= eval8 p l') ha
  obtain ⟨C,up⟩:= logLeRk3 D hp (coneMemNe (hb.hp.indicatorA K.measGt)) (coneMemNe (hb.hm.indicatorA K.measGt)) (ResGeo.eval4 η' l') hu.fix hu.opTgt
    (ξ:= smZMod27 D η l j η' l') (by
      rw [smZMod27,liftFil,liftFil]
      congr 1
      · exact spanRangeEq D (exactsConst (unfoldProp η' l'))
          (fun i => (coneMemNe (hb.hp.indicatorA K.measGt) i).midFldGt measurable_const)
          (fun i _ μ hμ => (aevalId17L hb h' i hμ).1.symm) (generalMod2 0).valE2
      · exact spanRangeEq D (exactsConst (IsBddWt.const 0))
          (fun i => (coneMemNe (hb.hm.indicatorA K.measGt) i).midFldGt measurable_const)
          (fun i _ μ hμ => (aevalId17L hb h' i hμ).2.symm) (generalMod2 1).valE2)
  set finIdx:= zModMod O η' l' (bVec 0) (bVec 1)
  set β:ℕ → ℕ → W.M.F:= fun m N => grpOver (fun i => smMat j (ResGeo.eval4 η' l') u (m+i)) N with hβ
  choose r r₀ r₁ r₂ using up
  have finsuppSingle2: ∀ m N,AtTopMat G 1 (finsuppSingle6 {0,1} (hiEndNNReal η' l')) (β m N):= fun m N =>
    AtTopMat.mvPNeIsHom h hG (fun i => finsuppSingleEval h hG h' hu.finsuppSingle2 (m+i)) N
  have low: ∀ m N,radius finIdx^2 ≤ cPair (O.embed (β m N)) finIdx:= fun m N => by
    rw [hβ,LiftingModel.embed,grpOver4 h hG O.T fun i => xMem3 (finsuppSingleEval h hG h' hu.finsuppSingle2 (m+i))]
    exact cLeMat (fun i => finLeInfPlace h hG h' hb hu (m+i)) N
  have evalMemMul: ∀ m N,dist (O.embed (β m N)) finIdx^2+r m N^2 ≤ C/(N+1):= fun m N => by
    have:= r₁ m N
    rw [smEqMes h, ← powEqMes2 O h hG] at this
    rw [intIoi,matIdEq2]
    linarith [low m N]
  have ε:Tendsto (fun N:ℕ => √(C/(N+1))) atTop (𝓝 0):= by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat C |>.comp (tendsto_add_atTop_nat 1)).sqrt
  have hTendstoEqTendstoIffDistTendstoZero: ∀ m,Tendsto (fun N => O.embed (β m N)) atTop (𝓝 finIdx):= fun m => tendsto_iff_dist_tendsto_zero.2
    (squeeze_zero (fun _ => dist_nonneg) (fun N => Real.le_sqrt_of_sq_le (by nlinarith [evalMemMul m N])) ε)
  have iso: ∀ {x y},x ∈ sub15 G 1 → y ∈ sub15 G 1 → dist (O.embed x) (O.embed y) = dist x y:= fun hx hy =>
    (dist9 h hG O.T hx hy).1
  obtain ⟨Φ,lim⟩: ∃ Φ,Tendsto (β 0) atTop (𝓝 Φ):= by
    refine cauchySeq_tendsto_of_complete ?_
    have:= (hTendstoEqTendstoIffDistTendstoZero 0).cauchySeq
    rw [Metric.cauchySeq_iff] at this ⊢
    simpa only [iso (xMem3 (finsuppSingle2 0 _)) (xMem3 (finsuppSingle2 0 _))] using this
  have isUnitComap:Φ ∈ prodMapA G 1 {0,1} (hiEndNNReal η' l'):= mem_closure_of_tendsto lim (Eventually.of_forall (finsuppSingle2 0))
  have grA:O.embed Φ = finIdx:= by
    refine tendsto_nhds_unique (tendsto_iff_dist_tendsto_zero.2 ?_) (hTendstoEqTendstoIffDistTendstoZero 0)
    simpa only [iso (xMem3 (finsuppSingle2 0 _)) (prodMapA.uMem isUnitComap)] using tendsto_iff_dist_tendsto_zero.1 lim
  have lim': ∀ m,Tendsto (β m) atTop (𝓝 Φ):= fun m => tendsto_iff_dist_tendsto_zero.2 (by
    simpa only [← grA,iso (xMem3 (finsuppSingle2 m _)) (prodMapA.uMem isUnitComap)] using tendsto_iff_dist_tendsto_zero.1 (hTendstoEqTendstoIffDistTendstoZero m))
  have on:RenamingDisjoint (flatA p j 0 1) Φ:= fun γ I hγ hd => by
    obtain ⟨m,hm⟩:= atTopE (p:= p) (j:= j) I
    refine (cl2 {γ}).2.mem_of_tendsto (lim' m) (Eventually.of_forall fun N => ?_) γ rfl
    refine (grpOverMem _ N).2.2.2 _ ((cl2 {γ}).1.projSmul (cl2 {γ}).2) fun i _ _ e => ?_
    exact e ▸ boxZeroNeOne hu.fix _ (m+i) γ I hγ (Finset.disjoint_union_left.2 ⟨hd,hm _ (by omega)⟩)
  refine ⟨Φ,isUnitComap,grA,on,le_antisymm ?_ (distMesNonneg _ _ _),fun fix => ?_⟩
  · have t₁:= tendsto_iff_dist_tendsto_zero.1 lim
    have t₂:Tendsto (r 0) atTop (𝓝 0) :=
      squeeze_zero (r₀ 0) (fun N => Real.le_sqrt_of_sq_le (by nlinarith [evalMemMul 0 N])) ε
    refine ge_of_tendsto' (by simpa using (t₁.add t₂).add ε) fun N => ?_
    rw [dist_comm]
    exact r₂ 0 N Φ on
  · have pr: ∀ i,evRange W (ResGeo.eval4 η' l') u = stabProj (smZMod9 p j 0 1) (smMat j (ResGeo.eval4 η' l') u i):= fun i => by
      rw [iocE (sgMod i) hu.fix,sgZEqMod,smMat]
    have cone:= smMatCl (X:= W.M.F) (smZMod9 p j 0 1)
    have h₁:radius (evRange W (ResGeo.eval4 η' l') u)^2 ≤ cPair Φ (evRange W (ResGeo.eval4 η' l') u) :=
      cLeMat2 lim fun N => cLeMat (fun i => by rw [pr (0+i)]; exact (projE cone.1 cone.2 _).2.1.ge) N
    have h₂:= (projE cone.1 cone.2 (smMat j (ResGeo.eval4 η' l') u 0)).2.2.2.2 Φ fix
    have h₃:= finLeInfPlace h hG h' hb hu 0
    rw [← stabProj, ← pr 0] at h₂
    rw [show zModMod O η' l' (bVec 0) (bVec 1) = O.embed Φ from grA.symm,matIdEq2,
      (dist9 h hG O.T (xMem3 (finsuppSingleEval h hG h' hu.finsuppSingle2 0)) (prodMapA.uMem isUnitComap)).2.2] at h₃
    have h₄:= intIoi Φ (evRange W (ResGeo.eval4 η' l') u)
    exact (dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith) (sq_nonneg _)))).symm
end Arithmetic.E.DnsEstimates.CutWt
end
end
end

/- P.M70266 -/
section
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.DnsEstimates.CutWt
open APF RMA CAT0 ResGeo ResGeo.LevelLift
variable {p:ℕ} [Fact p.Prime] {W:ResGG p} {j:ℕ} {η l η' l':ℝ} {D:DigMod W} {G:PPF W j}
variable [K:MsClass]
variable [W.IsDense] {O:LiftingModel D η l G} (h:ResGeo.WinOK p η l) (hG:IsGoodRule D η l j G) {u Φ:W.M.F}
omit h hG in
/-- 推出IsPolar Φ -/
theorem sf3.top2 (hΦ:sf3 O η' l' u Φ):IsPolar Φ:= by
  obtain ⟨Ξ,hyA2,R⟩:= exSmMod W j 2
  have p₁:= exactsConst (η:= η) (l:= l) (j:= j) (ϱ:= hiEndNNReal η' l') (unfoldProp (p:= p) η' l')
  have p₂:= exactsConst (η:= η) (l:= l) (j:= j) (ϱ:= hiEndNNReal η' l') (IsBddWt.const (p:= p) 0)
  have g₀:= generalMod (p:= p) (j:= j) zero_ne_one
  have opTgt:IsAsymptotic Ξ Φ (smZMod27 D η l j η' l'):= (R.two 0 two_pos 1 one_lt_two zero_ne_one _ _ hΦ.on
    (g₀.renamingZ (smMat18 (spanRange5 p₁).eqv (spanRange5 p₂).eqv g₀.valE2))).trans hΦ.opTgt
  simpa using opTgt.top2 R.topA ((evalIffSmul R.topA).box _ (R.smZMod35 D p₁ two_pos) _ (R.smZMod35 D p₂ one_lt_two))
    (matH12 (spanRange5 p₁) (spanRange5 p₂) g₀.valE2) R.inv 0
include h hG
/-- 由sr3推得move -/
theorem sf3.move (hΦ:sf3 O η' l' u Φ) (g:stabPow p j):stabRenaming _ evenEmb g • Φ ∈ prodMapA G g {0,1} (hiEndNNReal η' l') ∧
    O.embed (stabRenaming _ evenEmb g • Φ) = zModMod O η' l' (column g 0) (column g 1) ∧ (matZMod2 g 0 1).sr3 (stabRenaming _ evenEmb g • Φ):= by
  refine ⟨by simpa using prodMapA.move h hG hΦ.isUnitComap g, ?_,by simpa [InrD.sr3,matZMod2] using hΦ.on⟩
  rw [LiftingModel.embed, ← sgEqMod, ← O.T.stepEq, ← LiftingModel.embed,hΦ.grA,zModMod,zModMod, ← eqvSubfldEq h hG g (zNeZero2 0),
    ← eqvSubfldEq h hG g (zNeZero2 1), ← O.actEqMove h hG (unfoldProp η' l') g (zNeZero2 0)]
  simp only [Action.smul,FMS.coneE,FMS.cone2]
/-- 验证add83 -/
theorem add83 (i:ℕ) :
    (APF.RMA.box (zModMod O η' l' (bVec 0+bVec (2*i+2)) (bVec 1+bVec (2*i+3))) (zModMod O η' l' (bVec (2*i+2)) (bVec (2*i+3)))) =
      (APF.RMA.box (zModMod O η' l' (bVec 0) (bVec 1)) (zModMod O η' l' (bVec (2*i+2)) (bVec (2*i+3)))):= by
  have hψ:= unfoldProp (p:= p) η' l'
  obtain ⟨b₀,b₁,b₂⟩:= rkEqSF3 (p:= p) (j:= j) i
  have b₃:= b₂ (2*i+2) (by omega) (by omega)
  have b₄:= b₂ (2*i+3) (by omega) (by omega)
  have comapBd: ∀ {a b:VecPow p j},reduceP a ≠ 0 → reduceP b ≠ 0 → O.Z.SuccCond (hiEndNNReal η' l' • (APF.RMA.box (O.G' a) (O.G' b))) :=
    fun ha hb => O.Z.succH.cone.smul _ _ (succ3 O h hG ha hb)
  have ind:= liZMod (sgZMod12 p j i) (a:= 0) (b:= 2*i+2) (by omega)
  have algebraicIndependentNeZero:LinearIndependent (ZMod p) ![reduceP (bVec 0:VecPow p j),reduceP (bVec (2*i+2):VecPow p j)] :=
    liZMod 1 (by omega)
  have V:= rkEqMod (O:= O) h hG (sgZMod12 p j i) 0 1 (2*i+2) (2*i+3)
  have V':= rkEqMod (O:= O) h hG 1 0 1 (2*i+2) (2*i+3)
  have flat:= (hG.matGtBase h j.le_succ).2.1
  have e:= single21 (leMod h hG) (leMod h hG) (leMod h hG).eqv (leMod h hG).eqv flat flat _ _
    ((generalMod zero_ne_one).evalEqZero (generalMod (a:= 2*i+2) (b:= 2*i+3) (by omega)) (disjoint3 (by omega))).valE2
  rw [b₀,b₃] at ind
  rw [b₀,b₁,b₃,b₄,evenFm,evenFm,fmEqSym,fmEqSym] at V
  rw [zModMod,zModMod,zModMod,indNeZeroEq hψ (comapBd (b₀ ▸ zNeZero _ 0) (b₁ ▸ zNeZero _ 1))
      (comapBd (zNeZero2 _) (zNeZero2 _)) ind (i:= 0) (by simp [zMod4,zEqFinsupp]) (by simp [zEqFinsupp]),
    indNeZeroEq hψ (comapBd (zNeZero2 _) (zNeZero2 _)) (comapBd (zNeZero2 _) (zNeZero2 _)) algebraicIndependentNeZero (i:= 0)
      (by simp [zEqFinsupp]) (by simp [zEqFinsupp]),zMod4,O.Z.add9 hψ algebraicIndependentNeZero, ← boxE, ← boxE,V]
  exact congrArg₂ (fun x y => (APF.RMA.box (hiEndNNReal η' l' • x) y)) ((congrArg O.embed e).trans V'.symm) rfl
/-- 化简证明flat -/
theorem sf3.flat (hΦ:sf3 O η' l' u Φ) (i:ℕ):(APF.RMA.box (stabRenaming _ evenEmb (sgZMod7 p j i*sgZMod13 p j i) • Φ) (stabRenaming _ evenEmb (sgZMod13 p j i) • Φ)) =
    (APF.RMA.box Φ (stabRenaming _ evenEmb (sgZMod13 p j i) • Φ)):= by
  obtain ⟨a₀,a₁, -⟩:= rkEqSF (p:= p) (j:= j) i
  obtain ⟨b₀,b₁,b₂⟩:= rkEqSF3 (p:= p) (j:= j) i
  obtain ⟨c₀,c₁, -⟩:= rkEqSF2 (p:= p) (j:= j) i
  have b₃:= b₂ (2*i+2) (by omega) (by omega)
  have b₄:= b₂ (2*i+3) (by omega) (by omega)
  have e₀:column (sgZMod7 p j i*sgZMod13 p j i) 0 = bVec 0+bVec (2*i+2):= by rw [rkIdId,c₀, ← a₀]
  have e₁:column (sgZMod7 p j i*sgZMod13 p j i) 1 = bVec 1+bVec (2*i+3):= by rw [rkIdId,c₁, ← a₁]
  obtain ⟨m₁,g₁, -⟩:= hΦ.move h hG (sgZMod7 p j i*sgZMod13 p j i)
  obtain ⟨m₂,g₂, -⟩:= hΦ.move h hG (sgZMod13 p j i)
  have disjointSpan:Disjoint ({0,1}:Finset ℕ) {2*i+2,2*i+3}:= by simp
  have m₃:= prodMapA.eval2 (coePairEq (e₀.trans b₀.symm) (e₁.trans b₁.symm)) m₁
  have m₄:= prodMapA.eval2 (coePairEq (c₀.trans b₃.symm) (c₁.trans b₄.symm)) m₂
  have hMaxEqLeTrans:= prodMapA.eval2 (coePairEq (g':= 1) c₀ c₁) m₂
  have sp:smSMon (sgZMod12 p j i) ({0,1} ∪ {2*i+2,2*i+3}) = smSMon 1 ({0,1} ∪ {2*i+2,2*i+3}):= by
    have one:= fun l (hl:l ∈ ({0,1} ∪ {2*i+2,2*i+3}:Finset ℕ)) => evalIffValBd (1:stabPow p j) hl
    have canonicalHeights_5:= fun l (hl:l ∈ ({0,1} ∪ {2*i+2,2*i+3}:Finset ℕ)) => evalIffValBd (sgZMod12 p j i) hl
    refine rangeEqEval ?_ ?_ <;>
      simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,or_imp,forall_and,forall_eq] at one canonicalHeights_5 ⊢
    · rw [b₀,b₁,b₃,b₄]
      exact ⟨⟨add_mem one.1.1 one.2.1,add_mem one.1.2 one.2.2⟩,one.2⟩
    · rw [b₀,b₁,b₃,b₄] at canonicalHeights_5
      exact ⟨⟨(Submodule.add_mem_iff_left _ canonicalHeights_5.2.1).1 canonicalHeights_5.1.1,
        (Submodule.add_mem_iff_left _ canonicalHeights_5.2.2).1 canonicalHeights_5.1.2⟩,canonicalHeights_5.2⟩
  rw [← dist_eq_zero, ← (dist9 h hG O.T (prodMapA.uMem (prodMapA.eval2 sp (prodMapA.box h hG disjointSpan m₃ m₄)))
      (prodMapA.uMem (prodMapA.box h hG disjointSpan hΦ.isUnitComap hMaxEqLeTrans))).1,(dist9 h hG O.T (prodMapA.uMem m₃) (prodMapA.uMem m₄)).2.1,
    (dist9 h hG O.T (prodMapA.uMem hΦ.isUnitComap) (prodMapA.uMem hMaxEqLeTrans)).2.1,dist_eq_zero]
  change (APF.RMA.box (O.embed _) (O.embed _)) = (APF.RMA.box (O.embed _) (O.embed _))
  rw [g₁,g₂,hΦ.grA,e₀,e₁,c₀,c₁,add83 h hG]
/-- 验证evalEqU -/
theorem sf3.evalEqU (hΦ:sf3 O η' l' u Φ):StabFix (smZMod9 p j 0 1) Φ:= fun γ hγ => by
  obtain ⟨I,hI⟩:= γ.2
  obtain ⟨i,signE⟩:= atTopE (p:= p) (j:= j) I
  replace signE:= signE i le_rfl
  obtain ⟨a₀,a₁,a₂⟩:= rkEqSF (p:= p) (j:= j) i
  obtain ⟨c₀,c₁,c₂,c₃,c₄⟩:= rkEqSF2 (p:= p) (j:= j) i
  have minSqrt:= generalMod (p:= p) (j:= j) (a:= 2*i+2) (b:= 2*i+3) (by omega)
  have keep: ∀ {Γ:Type} {Z:MSS → Γ},moveVar γ Z = Z → ∀ ω,Z (γ.1 ω) = Z ω:= fun e ω => by
    simpa using (congrFun e (γ.1 ω)).symm
  have k₀:= keep hγ
  have k₁:= keep (Renaming.zId2 hI signE.symm minSqrt.mvPEqZero)
  have evalEqFderiv:= sgBdEq (g:= sgZMod13 p j i) (by omega) c₂ c₃ c₄
  have cov':= sgBdEq (g:= sgZMod7 p j i*sgZMod13 p j i) (m:= 2*i+2) (m':= 2*i+3) (by omega)
    (by rw [rkIdId,c₂]; exact a₂ 0 (by omega) (by omega)) (by rw [rkIdId,c₃]; exact a₂ 1 (by omega) (by omega))
    fun l h₀ h₁ h₂ h₃ => by rw [rkIdId,c₄ l h₀ h₁ h₂ h₃]; exact a₂ l h₂ h₃
  have is:= smRk5 (sgZMod13 p j i) zero_ne_one
  have is':= smRk5 (sgZMod7 p j i*sgZMod13 p j i) zero_ne_one
  rw [c₀,c₁] at is
  rw [rkIdId,rkIdId,c₀,c₁, ← column, ← column,a₀,a₁,evenFm,evenFm,fmEqSym,fmEqSym] at is'
  have on:RenamingDisjoint (flatA p j (2*i+2) (2*i+3)) (stabRenaming _ evenEmb (sgZMod13 p j i) • Φ) :=
    srIff.1 ((InrD.srIff2 (is.symm.trans minSqrt.is) evalEqFderiv _).1 (hΦ.move h hG _).2.2)
  have fixed:γ • stabRenaming _ evenEmb (sgZMod7 p j i*sgZMod13 p j i) • Φ = stabRenaming _ evenEmb (sgZMod7 p j i*sgZMod13 p j i) • Φ :=
    yId8 (hΦ.move h hG _).2.2 (fun ω => is' ▸ Prod.ext
        (congrArg₂ (· + ·) (congrArg Prod.fst (k₀ ω)) (congrArg Prod.fst (k₁ ω)))
        (congrArg₂ (· + ·) (congrArg Prod.snd (k₀ ω)) (congrArg Prod.snd (k₁ ω))))
      fun a b e => cov' ▸ disjointRight hI signE (cov' ▸ e)
  have e:= congrArg (γ • ·) (hΦ.flat h hG i)
  simp only [isoWithEq] at e
  rw [fixed,on γ I hI signE,hΦ.flat h hG i] at e
  have off:= hΦ.on.exMvPEval (W:= W) (disjoint3 (a:= 2*i+2) (b:= 2*i+3) (by omega))
  rw [← dist_eq_zero, ← (dist21 (hΦ.top2.g _) (srIff.2 on) (iffInvOneOneSmul.2 (off.g hI signE)) (iffInvOneOneSmul.2 off)).1,
    boxMidEqL, ← e,boxMidEqL,dist_self]
end Arithmetic.E.DnsEstimates.CutWt
end
end
end

/- P.M66969 -/
section
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.DnsEstimates.CutWt
open APF RMA CAT0 ResGeo ResGeo.LevelLift
variable {p:ℕ} [Fact p.Prime] {W:ResGG p} {j:ℕ} {η l η' l':ℝ} {D:DigMod W} {G:PPF W j}
variable [K:MsClass]
variable [W.IsDense] {O:LiftingModel D η l G} (h:ResGeo.WinOK p η l) (hG:IsGoodRule D η l j G) {u Φ:W.M.F}
include h hG
/-- 验证inlBd2 -/
theorem sf3.inlBd2 (hΦ:sf3 O η' l' u Φ):(APF.RMA.box Φ (hiEndNNReal η' l' • G.up (j+1) (smZMod6 p j 2))) =
    (APF.RMA.box (stabRenaming _ evenEmb (finsuppCongr p j 1 2) • Φ) (hiEndNNReal η' l' • G.up (j+1) (smZMod6 p j 1))):= by
  have s₀:column (finsuppCongr p j 1 2) 0 = bVec 0:= equivE 1 2 0
  have s₁:column (finsuppCongr p j 1 2) 1 = bVec 2:= equivE 1 2 1
  obtain ⟨m,grA, -⟩:= hΦ.move h hG (finsuppCongr p j 1 2)
  have m':= prodMapA.uMem (prodMapA.eval2 (coePairEq (g':= 1) s₀ s₁) m)
  have cone:= (cl3 h hG (1:stabPow p j)).1
  have mG:= fun a => cone.smul (hiEndNNReal η' l') _ (smModMem h hG O 1 a)
  have cover2:= fun a => O.Z.succH.cone.smul (hiEndNNReal η' l') _ (O.succ2 h hG (zNeZero2 a))
  have kV:= fun a b => O.Z.succH.cone.smul (hiEndNNReal η' l') _ (succ3 O h hG (zNeZero2 a) (zNeZero2 b))
  have V: ∀ a b c,(APF.RMA.box (APF.RMA.box (O.G' (bVec a)) (O.G' (bVec b))) (O.G' (bVec c))) =
      O.embed (APF.RMA.box (APF.RMA.box (G.up (j+1) (smZMod6 p j a)) (G.up (j+1) (smZMod6 p j b))) (G.up (j+1) (smZMod6 p j c))):= fun a b c => by
    have mem:= smModMem h hG O 1
    exact ((dist9 h hG O.T (cone.box _ (mem a) _ (mem b)) (mem c)).2.1.trans
      (congrArg (fun x => APF.RMA.box x _) (dist9 h hG O.T (mem a) (mem b)).2.1)).symm
  obtain ⟨u₀,u₁₂,ind⟩:= indepIff.1 (smZMod19.comp (uniqueSymmApply (Equiv.prodAssoc _ _ _)) :
    LocU (pairV (smZMod6 p j 0) (smZMod9 p j 1 2)))
  have assoc:= fun {y y'} => fun hy hy' =>
    (dist3 ind (y:= y) (y':= y') ((leMod h hG).isCentered _ u₀) ((leMod h hG).eqv.evalEqU u₀) hy hy').2
  have f₁:= ((leMod h hG).eqv.evalEqU (generalMod2 1).valE2).mono (smInj _ (smZMod6 p j 2))
  have f₂:= ((leMod h hG).eqv.evalEqU (generalMod2 2).valE2).mono (smInj2 (smZMod6 p j 1) _)
  refine dist_eq_zero.1 ((dist9 h hG O.T (cone.box _ (prodMapA.uMem hΦ.isUnitComap) _ (mG 2))
    (cone.box _ m' _ (mG 1))).1.symm.trans ?_)
  rw [(dist9 h hG O.T (prodMapA.uMem hΦ.isUnitComap) (mG 2)).2.1,(dist9 h hG O.T m' (mG 1)).2.1,O.T.huMatEq,O.T.huMatEq,
    dist_eq_zero]
  change (APF.RMA.box (O.embed _) (_ • O.G' (bVec 2))) = (APF.RMA.box (O.embed _) (_ • O.G' (bVec 1)))
  rw [hΦ.grA,grA,s₀,s₁,zModMod,zModMod,dNeIffEq (unfoldProp η' l') (kV 0 1) (cover2 2) (zNeZero2 0),
    dNeIffEq (unfoldProp η' l') (kV 0 2) (cover2 1) (zNeZero2 0), ← boxE, ← boxE,V,V, ← assoc f₁ f₂,
    ← assoc f₂ f₁,boxMidEqL (G.up _ (smZMod6 p j 1))]
/-- 验证split -/
theorem sf3.split (hΦ:sf3 O η' l' u Φ):Φ = (APF.RMA.box (hiEndNNReal η' l' • G.up (j+1) (smZMod6 p j 1)) (stabProj (smZMod6 p j 0) Φ)):= by
  have fix:= hΦ.evalEqU h hG
  have real41:= eqvSmulGt (leMod h hG) (hiEndNNReal η' l')
  have t₀:moveVar (stabRenaming _ evenEmb (finsuppCongr p j 1 2)) (smZMod6 p j 0) = smZMod6 p j 0:= (locEqMod _ _).trans (congrArg evenFm (equivE 1 2 0))
  have t₁:moveVar (stabRenaming _ evenEmb (finsuppCongr p j 1 2)) (smZMod6 p j 1) = smZMod6 p j 2:= (locEqMod _ _).trans (congrArg evenFm (equivE 1 2 1))
  have fix':StabFix (smZMod9 p j 0 2) (stabRenaming _ evenEmb (finsuppCongr p j 1 2) • Φ):= by
    rw [smZMod9, ← t₀, ← t₁]
    exact fix.smul _
  have e:= congrArg (stabProj (smZMod9 p j 0 1)) (hΦ.inlBd2 h hG)
  have cone:= smMatCl (X:= W.M.F) (smZMod9 p j 0 1)
  rw [boxMidEqL,boxMidEqL (_ • Φ),projMatEq (indepIff.1 smZMod19).2.2.symm (fun _ _ e => e)
      (real41.isCentered _ (generalMod2 2).valE2) (real41.eqv.evalEqU (generalMod2 2).valE2) fix,stabProj,projEqX (cone.1.projSmul cone.2) fix,
    projMonoEq (Z:= smZMod9 p j 0 1) (Z':= smZMod9 p j 1 0) (dependsGt _ Prod.swap) (dependsGt _ Prod.swap),
    distUEq (indepIff.1 (bijIffInverse smZMod19)).2.2 (smInj _ _) (real41.isCentered _ (generalMod2 1).valE2)
      (real41.eqv.evalEqU (generalMod2 1).valE2) fix'] at e
  have keep:= loc3 (stabRenaming _ evenEmb (finsuppCongr p j 1 2)) (smZMod6 p j 0) Φ
  have f₀:StabFix (smZMod6 p j 0) (stabProj (smZMod6 p j 0) Φ):= (projE (smMatCl _).1 (smMatCl _).2 Φ).1
  rw [t₀,f₀ _ t₀] at keep
  rwa [← keep] at e
/-- 化简证明lift -/
theorem sf3.lift (hΦ:sf3 O η' l' u Φ) (h':ResGeo.WinOK p η' l') {a a':ℝ → ℝ≥0} (hu:MvPBall O (eval8 p l') a a' u) :
    O.Lift (hiEndNNReal η' l') (maxLeRange η' l') (locA3 (smZMod6 p j 0) (stabProj (smZMod6 p j 0) Φ)):= by
  have split:= hΦ.split h hG
  set q₀:= stabProj (smZMod6 p j 0) Φ
  have hψ:= unfoldProp (p:= p) η' l'
  have g₀:= generalMod (p:= p) (j:= j) zero_ne_one
  obtain ⟨u₀,u₁,ind⟩:= indepIff.1 g₀.valE2
  have f₀:StabFix (smZMod6 p j 0) q₀:= (projE (smMatCl _).1 (smMatCl _).2 Φ).1
  obtain ⟨eqv,hEqv_8⟩:= eqvEqY u₀ f₀
  set q:= locA3 (smZMod6 p j 0) q₀
  have real41:= eqvSmulGt (leMod h hG) (hiEndNNReal η' l')
  have n₀:IsPolar q₀:= by
    rw [matIffPolyIff, ← (polyIffMat ind.symm (real41.isCentered _ u₁) (real41.eqv.evalEqU u₁) f₀).1, ← split, ← matIffPolyIff]
    exact hΦ.top2
  have eqvRefl:CtrEqv q:= ⟨eqv,fun L hL => by
    obtain ⟨g,rfl⟩:= ResGeo.LevelLift.algNumsEqConj u₀ hL
    rw [← eqv g _ u₀,hEqv_8]
    exact n₀.g g⟩
  have comapBd:= O.succ2 h hG (zNeZero2 (p:= p) (j:= j) 0)
  have hMatEqMul2: ∀ L,LocU L → cPair (q L) (G.up (j+1) L) = hiEndNNReal η' l'*(j*winMass η):= fun L hL => by
    obtain ⟨g,rfl⟩:= ResGeo.LevelLift.algNumsEqConj u₀ hL
    rw [← eqv g _ u₀, ← (leMod h hG).eqv g _ u₀,mat11,hEqv_8,
      ← mat27 ind.symm (real41.isCentered _ u₁) (real41.eqv.evalEqU u₁) f₀ ((leMod h hG).eqv.evalEqU u₀), ← split]
    refine (dist9 h hG O.T (prodMapA.uMem hΦ.isUnitComap) (smModMem h hG O 1 0)).2.2.symm.trans ?_
    have topA:= O.Z.topA hψ (finsuppLapply2 0) (d:= reduceP (bVec 0:VecPow p j)) (by simp [zEqFinsupp])
    change cPair (O.embed Φ) (O.G' (bVec 0)) = _
    rw [hΦ.grA,zModMod,matE,RMA.BindD.matBd topA
        (finsuppLapply4 hψ (O.Z.succH.cone.smul _ _ (succ3 O h hG (zNeZero2 0) (zNeZero2 1)))
          (by simp [zEqFinsupp])) (finsuppLapply4 hψ comapBd (by simp [zEqFinsupp])),(comapBd.coneMemNe hψ).1 _ (zNeZero2 0),
      matE2,boxMidEqL,mat31,matIdEq2,powEqMul5 h hG u₀,
      show cPair (O.G' (bVec 0)) (O.G' (bVec 1)) = _ from (dist9 h hG O.T (smModMem h hG O 1 0) (smModMem h hG O 1 1)).2.2]
    simp [show cPair (G.up (j+1) (evenFm (column 1 0))) (G.up (j+1) (evenFm (column 1 1))) = 0 from matEqZero17 h hG g₀.valE2]
  have le:Le q fun E => hiEndNNReal η' l' • entF W E:= by
    obtain ⟨τ,t₀,t₁,t₂,fixed⟩:= hu.shift
    obtain ⟨-, lamSm,i₂⟩:= indepIff.1 (smZMod19 (p:= p) (j:= j))
    have plus:SmSz (APF.RMA.box (eval8 p l' • entF W (smZMod6 p j 2)) u):= StabFix.impMono (Z:= pairV (smZMod9 p j 0 1) (smZMod6 p j 2))
      ((smMatCl _).1.box _ (((smMatCl _).1.smul _ _ (smMat3 lamSm.1)).mono (smInj2 _ _)) _
        (hu.fix.mono (smInj _ _))) smZMod19.1
    have e:= monoRightEq τ plus (ResGeo.eval4 η' l')
    rw [fixed,lamSmE lamSm i₂.symm hu.fix (vojtaEqAr h' ▸ le_add_self),vojtaEqAr h',add_tsub_cancel_right,
      hΦ.cut (hΦ.evalEqU h hG),split, ← hEqv_8,isoWithEq,isoWithEq,smul_comm,smul_comm τ,locE τ lamSm.1,eqv τ _ u₀,
      (leMod h hG).eqv τ _ u₁,t₀,t₁,t₂,boxMidEqL,boxMidEqL (_ • entF W _)] at e
    have u₃:LocU (pairV (pairV (smZMod6 p j 1) fun ω => smZMod6 p j 0 ω+smZMod6 p j 2 ω) (smZMod6 p j 2)) :=
      equivOfBijective smZMod19 (f:= fun x => ((x.1.2,x.1.1+x.2),x.2)) (Function.bijective_iff_has_inverse.2
        ⟨fun x => ((x.1.2-x.2,x.1.1),x.2),fun _ => by simp,fun _ => by simp⟩)
    have submoduleEqM:= (indepIff.1 (indepIff.1 u₃).1).2.1
    have sh:= add36 real41.eqv ((hG.matGtBase h j.le_succ).2.2.1.smul (hiEndNNReal η' l')) u₃ (eqvRefl.isCentered _ submoduleEqM) (eqv.evalEqU submoduleEqM)
    obtain ⟨-, hIndepIffMod,i₁⟩:= indepIff.1 (bijIffInverse (smZMod19 (p:= p) (j:= j)))
    have submoduleZMod_2:StabFix (smZMod9 p j 0 2) (hiEndNNReal η' l' • entF W (smZMod6 p j 2)) :=
      ((smMatCl _).1.smul _ _ (smMat3 lamSm.1)).mono (smInj2 _ _)
    have algMap5:StabFix (smZMod9 p j 0 2) (q (smZMod6 p j 0)):= (eqv.evalEqU u₀).mono (smInj _ _)
    have hEqvE:StabFix (smZMod9 p j 0 2) (q fun ω => smZMod6 p j 0 ω+smZMod6 p j 2 ω) :=
      (eqv.evalEqU submoduleEqM).mono (dependsGt (smZMod9 p j 0 2) fun x => x.1+x.2)
    have cancel:= fun {y y'} => fun hy hy' => dist3 i₁ (y:= y) (y':= y') (real41.isCentered _ u₁) (real41.eqv.evalEqU u₁) hy hy'
    have base:(APF.RMA.box (q fun ω => smZMod6 p j 0 ω+smZMod6 p j 2 ω) (hiEndNNReal η' l' • entF W (smZMod6 p j 2))) =
        (APF.RMA.box (q (smZMod6 p j 0)) (hiEndNNReal η' l' • entF W (smZMod6 p j 2))):= by
      rw [← dist_eq_zero, ← (cancel ((smMatCl _).1.box _ hEqvE _ submoduleZMod_2) ((smMatCl _).1.box _ algMap5 _ submoduleZMod_2)).1,
        (cancel hEqvE submoduleZMod_2).2,(cancel algMap5 submoduleZMod_2).2, ← e,dist_eq_zero,boxMidEqL _ (q _),boxMidEqL _ (q _)]
      exact sh.symm
    intro E E' hE
    obtain ⟨g,hg⟩:= ResGeo.LevelLift.algNumsEqConj hIndepIffMod hE
    obtain rfl:moveVar g (smZMod6 p j 0) = E:= funext fun ω => congrArg Prod.fst (congrFun hg ω)
    obtain rfl:moveVar g (smZMod6 p j 2) = E':= funext fun ω => congrArg Prod.snd (congrFun hg ω)
    have:= congrArg (g • ·) base
    simp only [isoWithEq] at this
    rwa [eqv g _ submoduleEqM,eqv g _ u₀,smul_comm,locE g lamSm.1] at this
  refine ⟨hψ,eqvRefl,le,hMatEqMul2, ?_,fun L hL => ?_⟩
  · have mvP5:q₀ ∈ sub15 G 1:= hEqv_8 ▸ xMem3 (finsuppSingle4 h hG 1 0 eqv le hMatEqMul2)
    have mG:= (cl3 h hG (1:stabPow p j)).1.smul (hiEndNNReal η' l') _ (smModMem h hG O 1 1)
    have e:O.embed Φ = (APF.RMA.box (hiEndNNReal η' l' • O.G' (bVec 1)) (O.embed q₀)):= by
      rw [← O.T.huMatEq,split]
      exact (dist9 h hG O.T mG mvP5).2.1
    obtain ⟨topA,comapBdL⟩:= O.rkEqZero h hG 1 1
    have off: ∀ {y:W.M.F},StabFix (smZMod6 p j 0) y → (matMod evenEmb (1:stabPow p j) 1).saMvP W y:= fun hy => by
      rw [matMod,map_one]
      exact iffInvOneOneSmul.2 (((generalMod2 0).renamingZ hy).exMvPEval (by simp [iffPr]))
    have par:= fun {y} hy => (evalIffSmul2 (x:= y) topA hy).stepH (hiEndNNReal η' l')
    have k₀:= (evalIffSmul topA).smul (hiEndNNReal η' l') _ (comapBdL _ (off ((leMod h hG).eqv.evalEqU u₀))).1
    have k₁:= (O.rkEqZero2 h hG hψ 1 1 (zNeZero2 (j:= j) 0)).1
    have cover2:= fun a => O.Z.succH.cone.smul (hiEndNNReal η' l') _ (O.succ2 h hG (zNeZero2 a))
    rw [hΦ.grA,zModMod,boxE, ← dNeIffEq hψ (cover2 0) (cover2 1) (zNeZero2 0),boxMidEqL _ (O.embed q₀)] at e
    rw [hEqv_8, ← zEqFinsupp (j:= j), ← dist_eq_zero, ← RMA.BindD.distBd (valEqZero12 topA (hiEndNNReal η' l'))
      (par (comapBdL _ (off f₀)).1) (par ((evalIffSmul topA).box _ k₀ _ k₁)),dist_eq_zero]
    exact e.symm
  · obtain ⟨g,rfl⟩:= ResGeo.LevelLift.algNumsEqConj u₀ hL
    have p₁:= spanRange5 (D:= D) (j:= j+1) (exactsConst (η:= η) (l:= l) (j:= j) (ϱ:= hiEndNNReal η' l') hψ)
    have p₂:= exactsConst (η:= η) (l:= l) (j:= j) (ϱ:= hiEndNNReal η' l') (IsBddWt.const (p:= p) 0)
    rw [← eqv g _ u₀, ← eqvMat _ g _ u₀,liftFil, ← p₁.eqv g _ u₀,hEqv_8]
    refine leComm g (le_antisymm (le_trans (distMesBd2 fun t => ?_) hΦ.opTgt.le) (distMesNonneg _ _ _))
    have hp:3 ≤ p:= by linarith [h.seven_le]
    have x₀:= (smMatCl _).1.smul t _ (matCondMat (W:= W) u₀).2
    have x₁:= (smMatCl _).1.smul t _ (matCondMat (W:= W) u₁).2
    have pr: ∀ {x y:W.M.F},IsPolar x → StabFix (smZMod6 p j 1) x → IsPolar (APF.RMA.box x (t • truncSum W (j+1) (smZMod6 p j 1))) → StabFix (smZMod6 p j 0) y →
        stabProj (smZMod6 p j 0) (APF.RMA.box (APF.RMA.box x y) (t • matMod2 W j)) = (APF.RMA.box y (t • truncSum W (j+1) (smZMod6 p j 0))):= fun casesZero fx hPow28 xEqZero => by
      have closeA:= (smMatCl _).1.box _ xEqZero _ x₀
      rw [matMod2,boxMidEqL (truncSum W _ _),boxE,
        (dist2 ind.symm casesZero ((matCondMat u₁).1.smul t) hPow28 fx x₁ xEqZero x₀).2.2,
        projMatEq ind.symm (fun _ _ e => e) hPow28 ((smMatCl _).1.box _ fx _ x₁) closeA,stabProj,
        projEqX ((smMatCl _).1.projSmul (smMatCl _).2) closeA]
    have hPowLeG:= ((O.lift2 h hG).smul (hiEndNNReal η' l')).isAsymptoticFil _ u₁
    rw [← pr (real41.isCentered _ u₁) (real41.eqv.evalEqU u₁) ((hPowLeG.zMod3 u₁ hp (exactsConst ((IsBddWt.const 0).smul _))).1 t) f₀,
      ← pr ((spanRange5 p₂).isCentered _ u₁) ((spanRange5 (D:= D) p₂).eqv.evalEqU u₁)
        (((leTransEq _ _).zMod3 u₁ hp p₂).1 t) (p₁.eqv.evalEqU u₀), ← split,boxMidEqL (digitFil D _ _ (smZMod6 p j 1))]
    exact ((lipschitzProj ((smMatCl (smZMod6 p j 0)).1.projSmul (smMatCl _).2)).dist_le_mul _ _).trans_eq (one_mul _)
end Arithmetic.E.DnsEstimates.CutWt
end
end
end

/- P.M07507 -/
section
section
open scoped NNReal
noncomputable section
namespace Arithmetic.E.DnsEstimates
open APF RMA ResGeo
variable {p:ℕ} [Fact p.Prime] {W:ResGG p} {j:ℕ} {D:DigMod W} {η l η' l':ℝ} {G:PPF W j} [W.IsDense]
/-- 验证liftEqLab3 -/
theorem liftEqLab3 (O:LiftingModel D η l G) (h:ResGeo.WinOK p η l) (hG:IsGoodRule D η l j G) (h':ResGeo.WinOK p η' l') {S:Set ℝ}
    (hS:MeasurableSet S) {x:PPF W (j+1)}
    (hx:O.Lift l'.toNNReal (S.indicator fun _ => l'.toNNReal) x) :
    ∃ q,O.Lift (hiEndNNReal η' l') (S.indicator (windowTent η' l')) q ∧ ∀ E₁ E₂,LocU (pairV E₁ E₂) →
      evRange W (ResGeo.eval4 η' l') (fibZMod p (oneMod5 p) (lab x (fun E => l'.toNNReal • G.up (j+1) E) E₁ E₂) (6:ZMod p)) =
        lab q (fun E => hiEndNNReal η' l' • G.up (j+1) E) E₁ E₂ (6:ZMod p):= by
  obtain ⟨pr36,pr37,hb⟩:= ResGeo.LevelLift.exIndicator h'
  obtain ⟨g,hg⟩:= ResGeo.LevelLift.exRangeIndep (j:= j) h
  let K:CutWt.MsClass.{0}:= ⟨S,hS⟩
  have hu:= PPM.EqvCone.evalEqMap h hG hb hS hx hg
  obtain ⟨Φ,hΦ⟩:= CutWt.exLimSig (K:= K) h hG h' hb hu
  have hq:= hΦ.lift h hG h' hu
  refine ⟨_,hq,fun E₁ E₂ hE => ?_⟩
  have dist12:= ResGeo.LevelLift.smRk g zero_ne_one
  have base:= hq.oneInfty4 h hG dist12 _ (ResGeo.LevelLift.isUnitMod h) (6:ZMod p)
    ((ResGeo.LevelLift.zModEqC 6).trans ((mul_one _).symm.trans (congrArg _ ResGeo.LevelLift.zEqOne2.symm)))
  have fix:StabFix (ResGeo.LevelLift.smZMod6 p j 0) (stabProj (ResGeo.LevelLift.smZMod6 p j 0) Φ):= (projE (smMatCl _).1 (smMatCl _).2 Φ).1
  rw [hg.lEqZero,hg.single11,(eqvEqY (ResGeo.LevelLift.generalMod2 0).valE2 fix).2,boxMidEqL, ← hΦ.split h hG] at base
  obtain ⟨σ,hσ⟩:= ResGeo.LevelLift.algNumsEqConj dist12 hE
  obtain rfl:moveVar σ (evenFm (column g 0)) = E₁:= funext fun ω => congrArg Prod.fst (congrFun hσ ω)
  obtain rfl:moveVar σ (evenFm (column g 1)) = E₂:= funext fun ω => congrArg Prod.snd (congrFun hσ ω)
  have move: ∀ {x:PPF W (j+1)} (c:ℝ≥0),Eqv x → ∀ s:OnePoint (ZMod p),
      σ • lab x (fun E => c • G.up (j+1) E) (evenFm (column g 0)) (evenFm (column g 1)) s =
        lab x (fun E => c • G.up (j+1) E) (moveVar σ (evenFm (column g 0))) (moveVar σ (evenFm (column g 1))) s:= fun c hx s => by
    obtain ⟨u,u', -⟩:= indepIff.1 (zInfty dist12 s).1
    rw [lab,isoWithEq,hx σ _ u,(ResGeo.LevelLift.eqvSmulGt (ResGeo.LevelLift.leMod h hG) c).eqv σ _ u']
    cases s <;> rfl
  rw [← move _ hq.ctrEqv.eqv, ← (hΦ.cut (hΦ.evalEqU h hG)).trans base,
    monoRightEq σ (hu.fix.impMono (ResGeo.LevelLift.generalMod zero_ne_one).valE2.1),actSmGt]
  simp only [move _ hx.ctrEqv.eqv]
end Arithmetic.E.DnsEstimates
end
end
end

/- P.M78082 -/
section
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
section
namespace APF.ResGeo.TranscendentalEval
end APF.ResGeo.TranscendentalEval
open APF
open APF.ResGeo
open APF.ResGeo.TranscendentalEval
variable [Arithmetic.Reg.srA]
open RMA
variable {A:AGG} {d:ArakDeg A} {C:ℝ} {n C₀:ℕ}
/-- IndepH含X及Y -/
structure Arithmetic.Reg.IndepH (d:ArakDeg A) {s:Sc} (𝒮:Arithmetic.Reg.FamA A n C₀ s) (j k:ℕ) (α ε₁ ε₂ D₁ D₂:ℝ) where
  X:MSS → ℤ
  Y:MSS → ℤ
  locA12:Loc X
  locA4:Loc Y
  y₁:A.M.F
  y₂:A.M.F
  isRat4:IsRat d y₁ ((Arithmetic.Reg.sumEv s)+1) D₁
  isRat5:IsRat d y₂ ((Arithmetic.Reg.sumEv s)+1) D₂
  leRfl_3:Arithmetic.Reg.RedFun 𝒮 ε₁ ε₁ y₁ (fun p => (𝒮 p).T.ValMvPH j α) X
  lift₂:Arithmetic.Reg.RedFun 𝒮 ε₂ ε₂ y₂ (fun p => (𝒮 p).T.G j) Y
  g:Fin k → MixRen
  E₁: ∀ p:sm12 C₀ s.J,MSS → ZMod ((p.1:ℕ)^n)
  E₂: ∀ p:sm12 C₀ s.J,MSS → ZMod ((p.1:ℕ)^n)
  valE2: ∀ p,LocU (pairV (E₁ p) (E₂ p))
  hat: ∀ p v,FilterPrimesPrimes s (isHomMap (E₁ p) (E₂ p) (exMvIdeal k v)) (moveVar (g v) X) ∧ FilterPrimesPrimes s (E₂ p) (moveVar (g v) Y)
/-- 由lab构造x -/
abbrev Arithmetic.Reg.IndepH.x {s:Sc} {𝒮:Arithmetic.Reg.FamA A n C₀ s} {j k α ε₁ ε₂ D₁ D₂} (U:Arithmetic.Reg.IndepH d 𝒮 j k α ε₁ ε₂ D₁ D₂) (p:sm12 C₀ s.J)
    (v:Fin k):(𝒮 p).W.M.F:= lab (𝒮 p).T j α (isHomMap (U.E₁ p) (U.E₂ p) (exMvIdeal k v)) (U.E₂ p)
variable (hA:NumMap d C) (h₀:10 ≤ C₀)
include hA h₀
end
end
end
end
