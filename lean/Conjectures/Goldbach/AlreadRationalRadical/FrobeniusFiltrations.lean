import Conjectures.Goldbach.AlreadRationalRadical.SaturatedFamilyData
import Conjectures.Goldbach.AlreadRationalRadical.GradedRankComparisons

/-! 在完美域上结合弗罗贝尼乌斯映射与射影直线滤过，讨论超积中的收敛。
Project 11, Apache 2.0. Adapted for 4.36. Alpöge, anonymous collaborator and Claude. Readable edition by Andrew V. Sutherland. -/

/- P.M66984 -/
section
open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
namespace BinFm
variable {K:Type} [Field K] {M N:FMS.{0} K}
/-- AppApp含app及appE3 -/
structure AppApp (M N:FMS.{0} K) where
  app: ∀ (ι:Type) [Fintype ι],M.Sub ι →o N.Sub ι
  appE3: ∀ {ι} [Fintype ι] (A B:M.Sub ι),app ι (A ⊔ B) = app ι A ⊔ app ι B
  kroneckerMapApplyOneApplyEq: ∀ {ι κ} [Fintype ι] [Fintype κ] (t:Matrix κ ι K) (A:M.Sub ι),app κ (A.map t) = (app ι A).map t
  evalBd: ∀ {ι} [Fintype ι] {A B:M.Sub ι},B ≤ A → FMS.rank (app ι A)-FMS.rank (app ι B) ≤ FMS.rank A-FMS.rank B
  appEqBot: ∀ ι [Fintype ι],app ι ⊥ = ⊥
/-- 用逆像控制π.app -/
theorem AppApp.appBd4 (π:AppApp M N) {ι κ:Type} [Fintype ι] [Fintype κ] (t:Matrix κ ι K) (B:M.Sub κ) :
    π.app ι (B.comap t) ≤ (π.app κ B).comap t :=
  SMS.Sub.comapSmIff.1 ((π.kroneckerMapApplyOneApplyEq t _).ge.trans ((π.app κ).mono (SMS.Sub.comapLeB t B)))
/-- 将π.app化为上确界 -/
private theorem AppApp.appE7 (π:AppApp M N) {ι J:Type} [Fintype ι] [Fintype J] (A:J → M.Sub ι) :
    π.app ι (⨆ j,A j) = ⨆ j,π.app ι (A j):= by
  rw [← Finset.sup_univ_eq_iSup, ← Finset.sup_univ_eq_iSup]
  exact Finset.apply_sup_eq_sup_comp (π.app ι) π.appE3 (π.appEqBot ι)
/-- 推出π.app J (piSp A)≤piSp A' -/
private theorem AppApp.appBd2 (π:AppApp M N) {J:Type} [Fintype J] {A:J → M.Sub Unit} {A':J → N.Sub Unit}
    (h: ∀ j,π.app Unit (A j) ≤ A' j):π.app J (piSp A) ≤ piSp A' :=
  le_iInf fun j => ((π.app J).mono (iInf_le _ j)).trans ((π.appBd4 _ _).trans (SMS.Sub.monotoneSetoid _ (h j)))
/-- 用D'.saturatedFam控制π.app -/
private theorem AppApp.appBd6 (π:AppApp M N) {k:ℕ} {D:Data M k} {D':Data N k} (hg:D'.g = D.g)
    (hR:D'.R = D.R) (hz: ∀ v a,π.app Unit ((D.z v).step a) ≤ (D'.z v).step a) (e e':ℕ) :
    π.app _ (D.saturatedFam e e') ≤ D'.saturatedFam e e':= by
  have gam: ∀ e,π.app _ (D.sections e) ≤ D'.sections e:= fun e => le_iInf fun v => by
    refine ((π.app _).mono (iInf_le _ v)).trans ((π.kroneckerMapApplyOneApplyEq _ _).trans_le ?_)
    rw [hg,hR]
    exact SMS.Sub.monoE _ (π.appBd2 fun j => hz v _)
  have hApp5: ∀ e e',π.app _ (D.generatedSections e e') ≤ D'.generatedSections e e':= fun e e' =>
    (π.appE7 _).trans_le (iSup_mono fun i => (π.kroneckerMapApplyOneApplyEq _ _).trans_le (SMS.Sub.monoE _ (gam e)))
  have hCardLeR:D'.sumR = D.sumR:= by rw [Data.sumR,Data.sumR,hR]
  have hl:D'.vanPoly = D.vanPoly:= by rw [Data.vanPoly,Data.vanPoly,hg,hR]
  rw [Data.saturatedFam,Data.saturatedFam,hCardLeR,hl]
  exact (π.appBd4 _ _).trans (SMS.Sub.monotoneSetoid _ (hApp5 _ _))
/-- 选取D满足D'.z -/
private theorem filterLePow [Infinite K] {k:ℕ} (D:Data M k) {R:Fin k → ℕ} (hR: ∀ v,D.R v ≤ R v) :
    ∃ D':Data M k,D'.g = D.g ∧ D'.z = D.z ∧ D'.R = R ∧ ∀ p,D'.saturatedFil.fiber p = D.saturatedFil.fiber p:= by
  refine ⟨{ D with R:= R,int:= fun v => (D.int v).mono (hR v) },rfl,rfl,rfl,fun p => ?_⟩
  simpa using natAbs4 D { D with R:= R,int:= fun v => (D.int v).mono (hR v) } (Function.Embedding.refl _) 0
    (fun v => ⟨1,(one_smul _ _).symm⟩) (fun v => by simp) (fun w hw => absurd ⟨w,rfl⟩ hw) p 1 one_ne_zero
/-- 用阶梯值控制π.app -/
theorem AppApp.appLeStep [Infinite K] (π:AppApp M N) {k:ℕ} (D:Data M k) (D':Data N k) (hg:D'.g = D.g)
    (hz: ∀ v a,π.app Unit ((D.z v).step a) ≤ (D'.z v).step a) {p:K × K} (hp:p ≠ 0) (a:ℝ) :
    π.app Unit ((D.saturatedFil.fiber p).step a) ≤ (D'.saturatedFil.fiber p).step a:= by
  obtain ⟨E,Eval6,SubmoduleSubalgebraMonoConditionData,hMat22,hEvalLeSupLeft⟩:= filterLePow D (R:= D.R ⊔ D'.R) fun v => le_sup_left
  obtain ⟨E',hLeSupRight,hLeSupRight_4,hLeSupRight_3,hLeSupRight_2⟩:= filterLePow D' (R:= D.R ⊔ D'.R) fun v => le_sup_right
  have hR:E'.R = E.R:= hLeSupRight_3.trans hMat22.symm
  have idx:E'.sectionAt a = E.sectionAt a:= by rw [Data.sectionAt,Data.sectionAt,Data.sumR,Data.sumR,hR]
  rw [← hEvalLeSupLeft, ← hLeSupRight_2,Data.stepE4,Data.stepE4,idx,Data.isSaturatedE _ _ hp,Data.isSaturatedE _ _ hp,π.kroneckerMapApplyOneApplyEq]
  exact SMS.Sub.monoE _ (π.appBd6 (by rw [Eval6,hLeSupRight,hg]) hR (by rwa [SubmoduleSubalgebraMonoConditionData,hLeSupRight_4]) _ _)
/-- 定义sNeMass -/
abbrev sNeMass (A B:M.Sub Unit) (h:B ≤ A):FMS.{0} K:= M.toCMS.sNeMass A B h (FMS.relNe _ _)
/-- 将piSp值化为A.pow ι -/
private theorem smsSubGt3 (ι:Type) [Fintype ι] (A:M.Sub Unit):(piSp fun _:ι => A) = A.pow ι :=
  SMS.Sub.ext fun x => (iffEquiv _ x).trans SMS.Sub.evalSm3.symm
/-- 改写证属于SMS.sm129的判据 -/
private theorem smsIff6 {A B:M.Sub Unit} (h:B ≤ A) {ι:Type} [Fintype ι] (S:M.Sub ι)
    (x:ι × Unit → M.W):x ∈ SMS.sm129 A B (FMS.sub31 h ι S).1 ↔
      (fun i => x (i,())) ∈ ((S ⊓ piSp fun _ => A) ⊔ piSp fun _ => B).1:= by
  rw [smsSubGt3,smsSubGt3, ← MapIffInf.symmEqSubEq (h:= h),MapIffInf.maxIdealIff2]
  rfl
/-- 选取r满足等价条件 -/
theorem sgEqApp (A B:M.Sub Unit) (h:B ≤ A): ∃ r: ∀ (ι:Type) [Fintype ι],M.Sub ι →o (sNeMass A B h).Sub ι,
    ∀ ι [Fintype ι] (S:M.Sub ι) (x:ι × Unit → M.W),x ∈ SMS.sm129 A B (r ι S).1 ↔
      (fun i => x (i,())) ∈ ((S ⊓ piSp fun _ => A) ⊔ piSp fun _ => B).1 :=
  ⟨FMS.sub31 h,fun _ _ => smsIff6 h⟩
/-- 选取满足条件的rkBd -/
def rkBd (A B:M.Sub Unit) (h:B ≤ A) (ι:Type) [Fintype ι]:M.Sub ι →o (sNeMass A B h).Sub ι :=
  (sgEqApp A B h).choose ι
/-- 逐点得rkBd A B h ι=FMS.sub31 h ι -/
theorem isLocalIffVal2 (A B:M.Sub Unit) (h:B ≤ A) (ι:Type) [Fintype ι]:rkBd A B h ι = FMS.sub31 h ι :=
  OrderHom.ext _ _ (funext fun S => CMS.injGtCommute (SMS.Sub.ext fun x =>
    ((sgEqApp A B h).choose_spec ι S x).trans (smsIff6 h S x).symm))
/-- 将FMS.rank化为差 -/
theorem rkBdE (A B:M.Sub Unit) (h:B ≤ A) {ι:Type} [Fintype ι] (S:M.Sub ι):FMS.rank (rkBd A B h ι S) =
    FMS.rank (M:= M) (S ⊓ piSp fun _ => A)-FMS.rank (M:= M) (S ⊓ piSp fun _ => B):= by
  rw [isLocalIffVal2,smsSubGt3,smsSubGt3]
  exact FMS.subE21 h S
/-- 改写证rkBd为满射 -/
theorem surjBd (A B:M.Sub Unit) (h:B ≤ A) (ι:Type) [Fintype ι] :
    Function.Surjective (rkBd A B h ι):= by
  rw [isLocalIffVal2]
  exact FMS.surj9 h
/-- 改写验证IsL2Fil -/
theorem rkBdGt5 (A B:M.Sub Unit) (h:B ≤ A) (x:M.F):IsL2Fil fun a => rkBd A B h Unit (x.step a):= by
  rw [isLocalIffVal2]
  exact (FMS.topBotE h x).stepA4
/-- 用toL2F定义constRange -/
def constRange (A B:M.Sub Unit) (h:B ≤ A) (x:M.F):(sNeMass A B h).F:= (rkBdGt5 A B h x).toL2F
/-- 把constRange化为FMS.topBotE -/
theorem stepSubEq (A B:M.Sub Unit) (h:B ≤ A) (x:M.F):constRange A B h x = FMS.topBotE h x :=
  L2F.ext (funext fun a => congrArg (fun r => r (x.step a)) (isLocalIffVal2 A B h Unit))
/-- 把mom1化为差 -/
theorem mat347 (A B:M.Sub Unit) (h:B ≤ A) (x:M.F) :
    (constRange A B h x).mom1 = cPair (L2F.ofLatEl A) x-cPair (L2F.ofLatEl B) x:= by
  have:Fact (B ≤ A):= ⟨h⟩
  rw [stepSubEq, ← L2F.rkEqMat]
  exact (congrArg L2F.mom1 (MapIffInf.iccSubE x)).trans (L2F.msSndEq _ _ _ _)
/-- 用dist x y控制距离 -/
theorem distBd96 (A B:M.Sub Unit) (h:B ≤ A) (x y:M.F) :
    dist (constRange A B h x) (constRange A B h y) ≤ dist x y:= by
  rw [stepSubEq,stepSubEq]
  exact ((FMS.lipschitzWith7 h).dist_le_mul x y).trans_eq (by simp)
/-- 选取π实现π.app ι等式 -/
theorem appEqBd (B:M.Sub Unit) :
    ∃ π:AppApp M (sNeMass ⊤ B le_top), ∀ ι [Fintype ι],π.app ι = rkBd ⊤ B le_top ι:= by
  refine ⟨{
    app:= FMS.sub31 le_top
    appE3 S T:= FMS.injAboveEq le_top (le_top.trans SMS.Sub.subEqTop3.ge)
    kroneckerMapApplyOneApplyEq t S:= FMS.leSubEq le_top t (le_top.trans SMS.Sub.subEqTop3.ge)
    evalBd {ι} _ S T l:= ?_
    appEqBot:= FMS.bot5 le_top },fun ι _ => (isLocalIffVal2 ⊤ B le_top ι).symm⟩
  have mono:FMS.rank (M:= M) (T ⊓ B.pow ι) ≤ FMS.rank (M:= M) (S ⊓ B.pow ι) :=
    FMS.strictrank.monotone (inf_le_inf_right _ l)
  refine (congrArg₂ (· - ·) (FMS.subE21 le_top S) (FMS.subE21 le_top T)).trans_le ?_
  rw [SMS.Sub.subEqTop3,inf_top_eq,inf_top_eq]
  linarith
/-- 选取π实现π.app等式 -/
theorem subE56 (A:M.Sub Unit): ∃ π:AppApp (sNeMass A ⊥ bot_le) M,
    ∀ ι [Fintype ι] (S:M.Sub ι),π.app ι (rkBd A ⊥ bot_le ι S) = S ⊓ piSp fun _ => A:= by
  have above: ∀ ι [Fintype ι] (S:M.Sub ι),MapIffInf.evalEqZero3 (FMS.sub31 (bot_le: ⊥ ≤ A) ι S) = S ⊓ A.pow ι :=
    fun ι _ S => by rw [MapIffInf.symmEqSubEq,SMS.Sub.subEqBot8,sup_bot_eq]
  have len: ∀ ι [Fintype ι] (T:(M.relDistinctSubmSys ⊥ A bot_le).Sub ι),FMS.rank (MapIffInf.evalEqZero3 T) = FMS.rank T:= fun ι _ T => by
    obtain ⟨S,rfl⟩:= FMS.surj9 bot_le T
    rw [above,FMS.subE21,SMS.Sub.subEqBot8,inf_bot_eq,FMS.rank_bot,sub_zero]
  refine ⟨{
    app ι _:= ⟨MapIffInf.evalEqZero3 (h:= bot_le),fun _ _ => MapIffInf.valLeOne8.2⟩
    appE3:= MapIffInf.aboveE
    kroneckerMapApplyOneApplyEq t S:= (MapIffInf.subE7 t S).trans (by rw [SMS.Sub.subEqBot8,sup_bot_eq]; rfl)
    evalBd {ι} _ S T _:= (congrArg₂ (· - ·) (len ι S) (len ι T)).le
    appEqBot ι _:= ?_ },fun ι _ S => ?_⟩
  · exact (congrArg MapIffInf.evalEqZero3 (FMS.bot5 bot_le ι).symm).trans ((above ι ⊥).trans (bot_inf_eq _))
  · rw [isLocalIffVal2,smsSubGt3]
    exact above ι S
/-- 将dist化为距离 -/
private theorem dist135 (A B:M.Sub Unit) [h:Fact (B ≤ A)] (x y:M.F) :
    dist (constRange A B h.out x) (constRange A B h.out y) = dist (L2F.rkBd B A x) (L2F.rkBd B A y):= by
  refine (sq_eq_sq₀ dist_nonneg dist_nonneg).1 ?_
  rw [stepSubEq,stepSubEq,L2F.distsub (L2F.rkBd B A x), ← FMS.haveIBd h.out]
  exact L2F.distsub _ _
/-- 选取δ控制dist x y -/
theorem subLeDist21 (x y:M.F) {ε:ℝ} (hε:0 < ε): ∃ δ > 0, ∀ O:M.Sub Unit,FMS.rank O ≤ δ →
    dist x y ≤ dist (constRange ⊤ O le_top x) (constRange ⊤ O le_top y)+ε:= by
  obtain ⟨δ,hδ,h⟩:= IocIocLe.distBd110 x y hε
  exact ⟨δ,hδ,fun O hO => (h O hO).trans_eq (by rw [← dist135])⟩
/-- 证明constRange与数乘相容 -/
theorem stepApplyIteEq (A B:M.Sub Unit) (h:B ≤ A) (c:ℝ≥0) (x:M.F):constRange A B h (c • x) = c • constRange A B h x:= by
  rw [stepSubEq,stepSubEq]
  refine L2F.ext (funext fun a => ?_)
  change FMS.sub31 h Unit ((c • x).step a) = (c • FMS.topBotE h x).step a
  simp only [L2F.arLeftMat,L2F.zEqCone,L2F.constEqBot,apply_ite (FMS.sub31 h Unit),FMS.top6,
    FMS.bot5,FMS.step53]
/-- 选取δ控制距离 -/
theorem subLeDist22 (x y:M.F) {ε:ℝ} (hε:0 < ε): ∃ δ > 0, ∀ O:M.Sub Unit,FMS.rank O ≤ δ →
    dist (constRange ⊤ O le_top (APF.RMA.box x y)) (APF.RMA.box (constRange ⊤ O le_top x) (constRange ⊤ O le_top y)) ≤ ε:= by
  obtain ⟨δ,hδ,h⟩:= subLeDist21 x y (ε:= ε^2/(2*dist x y+1)) (by positivity)
  refine ⟨δ,hδ,fun O hO => (abs_le_of_sq_le_sq' ?_ hε.le).2⟩
  refine (IocIocLe.distBd111 (distBd96 ⊤ O le_top) (stepApplyIteEq ⊤ O le_top) x y).trans ?_
  have opTgt:= h O hO
  rw [← sub_le_iff_le_add',le_div_iff₀ (by positivity)] at opTgt
  have short:= sub_nonneg.2 (distBd96 ⊤ O le_top x y)
  nlinarith [mul_nonneg short short]
/-- 要求存在A控制距离 -/
def FilterDist {I:Type} (𝒰:Ultrafilter I) {M:I → FMS.{0} K} (x: ∀ i,(M i).F):Prop :=
  ∀ ε > 0, ∃ A, ∀ᶠ i in (𝒰:Filter I),dist (x i) ((x i).truncate A) ≤ ε
/-- 将y.step化为下确界 -/
def StepIci {I:Type} {𝒰:Ultrafilter I} {M:I → FMS.{0} K} {N:FMS.{0} K} (U:FMS.UFProd 𝒰 M N)
    (x: ∀ i,(M i).F) (y:N.F):Prop :=
  ∀ A:ℝ → (SMS.prodSubms fun i => (M i).toSMS).Sub Unit,
    (∀ b w,w ∈ (A b).1 ↔ ∀ i,(fun k => w k i) ∈ ((x i).step b).1) →
    ∀ a,y.step a = ⨅ b ∈ Set.Iio a,U.hom.app Unit (A b)
end BinFm
end APF
end
end

/- P.M17296 -/
section
noncomputable section
namespace APF.ResGeo
open SMS BinFm
variable {K:Type} [Field K] {M:FMS.{0} K} (O:M.Sub Unit)
/-- 由toFun构造idlInc -/
def idlInc:M.W →ₗ[K] (BinFm.sNeMass ⊤ O le_top).W where
  toFun w:= Submodule.Quotient.mk ⟨fun _ => w,trivial⟩
  map_add' _ _:= rfl
  map_smul' _ _:= rfl
/-- 按定义证idlInc O为满射 -/
theorem surjComap:Function.Surjective (idlInc O):= fun y => by
  obtain ⟨⟨x,_⟩,rfl⟩:= Submodule.Quotient.mk_surjective _ y
  exact ⟨x (),rfl⟩
variable {O}
/-- idlInc O w为零的判据 -/
theorem idealIncIff {w:M.W}:idlInc O w = 0 ↔ (fun _ => w) ∈ O.1:= Submodule.Quotient.mk_eq_zero _
/-- 按定义得idlInc O (f.1 w)=0 -/
theorem idealEqZero4 {f:M.toSMS.saEnd} (hf:Stab f O) {w:M.W} (hw:idlInc O w = 0):idlInc O (f.1 w) = 0 :=
  idealIncIff.2 (hf ⟨_,idealIncIff.1 hw,rfl⟩)
/-- 逐点证属于rkBd的判据 -/
theorem rkIffInc {ι:Type} [Fintype ι] {S:M.Sub ι} {y} :
    y ∈ (rkBd ⊤ O le_top ι S).1 ↔ ∃ x ∈ S.1,(fun i => idlInc O (x i)) = y:= by
  have spec (x:ι → M.W):(fun i => idlInc O (x i)) ∈ (rkBd ⊤ O le_top ι S).1 ↔ x ∈ (S ⊔ piSp fun _ => O).1:= by
    have h:= (sgEqApp ⊤ O le_top).choose_spec ι S fun p => x p.1
    rw [subEqTop,inf_top_eq] at h
    exact Iff.trans ⟨fun h => ⟨fun _ => trivial,h⟩,fun ⟨_,h⟩ => h⟩ h
  constructor
  · intro hy
    choose z hz using fun i => surjComap O (y i)
    obtain rfl:(fun i => idlInc O (z i)) = y:= funext hz
    obtain ⟨a,ha,b,hb,rfl⟩:= Sub.addIff3.1 ((spec z).1 hy)
    refine ⟨a,ha,funext fun i => ?_⟩
    rw [Pi.add_apply,map_add,idealIncIff.2 ((iffEquiv _ b).1 hb i),add_zero]
  · rintro ⟨x,hx,rfl⟩
    exact (spec x).2 (Submodule.mem_sup_left hx)
/-- 逐点证rkBd为顶元 -/
theorem rkEqTop:rkBd ⊤ O le_top Unit ⊤ = ⊤ := top_le_iff.1 fun y _ => by
  obtain ⟨w,hw⟩:= surjComap O (y ())
  exact rkIffInc.2 ⟨fun _ => w,trivial,funext fun _ => hw⟩
/-- 逐点证rkBd的等价判据 -/
theorem rkBdIff {S T:M.Sub Unit}:rkBd ⊤ O le_top Unit S ≤ rkBd ⊤ O le_top Unit T ↔ S ≤ T ⊔ O:= by
  constructor
  · intro h x hx
    obtain ⟨a,ha,e⟩:= rkIffInc.1 (h (rkIffInc.2 ⟨x,hx,rfl⟩))
    refine Sub.addIff3.2 ⟨a,ha,x-a,(idealIncIff (w:= x ()-a ())).1 ?_,add_sub_cancel a x⟩
    rw [map_sub,congrFun e (),sub_self]
  · intro h y hy
    obtain ⟨x,hx,rfl⟩:= rkIffInc.1 hy
    obtain ⟨a,ha,b,hb,rfl⟩:= Sub.addIff3.1 (h hx)
    refine rkIffInc.2 ⟨a,ha,funext fun i => ?_⟩
    rw [Pi.add_apply,map_add,(idealIncIff (w:= b i)).2 hb,add_zero]
/-- 计算rkBd在顶元处的值 -/
theorem rkBd8 {J:Sort*} (A:J → M.Sub Unit) :
    rkBd ⊤ O le_top Unit (⨆ j,A j) = ⨆ j,rkBd ⊤ O le_top Unit (A j):= by
  refine le_antisymm ?_ (iSup_le fun j => (rkBd ⊤ O le_top Unit).mono (le_iSup A j))
  obtain ⟨T,hT⟩:= surjBd ⊤ O le_top Unit (⨆ j,rkBd ⊤ O le_top Unit (A j))
  rw [← hT,rkBdIff]
  exact iSup_le fun j => rkBdIff.1 (hT ▸ le_iSup (fun j => rkBd ⊤ O le_top Unit (A j)) j)
/-- 比较rank第1参数的影响 -/
theorem rkBdBd2 (S:M.Sub Unit):FMS.rank (rkBd ⊤ O le_top Unit S) ≤ FMS.rank S:= by
  rw [rkBdE,subEqTop,inf_top_eq]
  exact sub_le_self _ (FMS.valNonneg5 _)
/-- 选取g实现g.1 (idlInc O w)等式 -/
theorem sub26 {f:M.toSMS.saEnd} (hf:Stab f O) :
    ∃ g:(BinFm.sNeMass ⊤ O le_top).toSMS.saEnd, ∀ w,g.1 (idlInc O w) = idlInc O (f.1 w):= by
  obtain ⟨s,hs⟩:= (idlInc O).exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 (surjComap O))
  have key: ∀ w,(idlInc O ∘ₗ f.1 ∘ₗ s) (idlInc O w) = idlInc O (f.1 w):= fun w => by
    have h:idlInc O (s (idlInc O w)-w) = 0:= by
      rw [map_sub,sub_eq_zero]
      exact LinearMap.congr_fun hs _
    simpa only [map_sub,sub_eq_zero,LinearMap.comp_apply] using idealEqZero4 hf h
  refine ⟨⟨idlInc O ∘ₗ f.1 ∘ₗ s,(rkBd ⊤ O le_top _ (evalNeEqSm f)).1,(rkBd ⊤ O le_top _ (evalNeEqSm f)).2,fun y => ?_⟩,key⟩
  rw [rkIffInc]
  constructor
  · rintro ⟨x,hx,rfl⟩
    rw [key, ← comapIffInr.1 hx]
  · intro hy
    obtain ⟨w,hw⟩:= surjComap O (y (.inl ()))
    refine ⟨Sum.elim (fun _ => w) fun _ => f.1 w,comapIffInr.2 rfl,funext fun | .inl () => hw | .inr () => ?_⟩
    rw [hy, ← hw,key]
    rfl
/-- 用外延性得g=g' -/
private theorem gId6 {g g':(BinFm.sNeMass ⊤ O le_top).toSMS.saEnd} (h: ∀ w,g.1 (idlInc O w) = g'.1 (idlInc O w)):g = g' :=
  Subtype.ext (LinearMap.ext ((surjComap O).forall.2 h))
variable (O) in
/-- 选取Φ实现idlInc等式 -/
theorem idealInc25: ∃ Φ:subalgSubalgEnd2 O →ₐ[K] (BinFm.sNeMass ⊤ O le_top).toSMS.saEnd,
    ∀ f w,(Φ f).1 (idlInc O w) = idlInc O (f.1.1 w):= by
  choose φ h using fun f:subalgSubalgEnd2 O => sub26 f.2
  refine ⟨AlgHom.mk' ⟨⟨⟨φ,gId6 fun w => h 1 w⟩,fun f g => gId6 fun w => ?_⟩,gId6 fun w => ?_,
    fun f g => gId6 fun w => ?_⟩ fun c f => gId6 fun w => ?_,h⟩
  · exact (h _ w).trans ((h f _).symm.trans (congrArg (φ f).1 (h g w).symm))
  · exact (h _ w).trans (map_zero _)
  · exact (h _ w).trans ((map_add _ _ _).trans (congrArg₂ (· + ·) (h f w).symm (h g w).symm))
  · exact (h _ w).trans ((map_smul _ _ _).trans (congrArg (c • ·) (h f w).symm))
variable (O) in
/-- 取值为(idealInc25 O).choose -/
def leTopA:subalgSubalgEnd2 O →ₐ[K] (BinFm.sNeMass ⊤ O le_top).toSMS.saEnd:= (idealInc25 O).choose
/-- 核对leTopA与idlInc相等 -/
theorem leTopEqInc (f:subalgSubalgEnd2 O) (w:M.W):(leTopA O f).1 (idlInc O w) = idlInc O (f.1.1 w) :=
  (idealInc25 O).choose_spec f w
/-- 用外延性，把sub3化为rkBd -/
theorem rkBd11 (f:subalgSubalgEnd2 O) (S:M.Sub Unit) :
    (rkBd ⊤ O le_top Unit S).sub3 (leTopA O f) = rkBd ⊤ O le_top Unit (S.sub3 f.1):= by
  refine Sub.ext fun y => ⟨?_,fun hy => ?_⟩
  · rintro ⟨z,hz,rfl⟩
    obtain ⟨x,hx,rfl⟩:= rkIffInc.1 hz
    exact rkIffInc.2 ⟨_,⟨x,hx,rfl⟩,funext fun i => (leTopEqInc f _).symm⟩
  · obtain ⟨_,⟨x,hx,rfl⟩,rfl⟩:= rkIffInc.1 hy
    exact ⟨_,rkIffInc.2 ⟨x,hx,rfl⟩,funext fun i => leTopEqInc f _⟩
/-- 把intgGtNorm化为rkBd -/
theorem leTopEqBd (f:subalgSubalgEnd2 O):intgGtNorm (leTopA O f) = rkBd ⊤ O le_top Unit (intgGtNorm f.1):= by
  rw [intgGtNorm, ← rkEqTop,rkBd11,intgGtNorm]
/-- 按定义得leTopA O f=0 -/
theorem leTopEqZero {f:subalgSubalgEnd2 O} (h:intgGtNorm f.1 ≤ O):leTopA O f = 0 :=
  gId6 fun w => (leTopEqInc f w).trans (idealIncIff.2 (h ⟨fun _ => w,trivial,rfl⟩))
/-- 由单调性传递Stab条件 -/
theorem Stab.grpOver {f:subalgSubalgEnd2 O} {T:M.Sub Unit} (h:Stab f.1 T):Stab (leTopA O f) (rkBd ⊤ O le_top Unit T) :=
  (rkBd11 f T).trans_le ((rkBd ⊤ O le_top Unit).mono h)
end APF.ResGeo
end
end

/- P.M01694 -/
section
noncomputable section
namespace APF.ResGeo
open SMS BinFm Matrix
variable {K:Type} [Field K] {M:FMS.{0} K} {O:M.Sub Unit}
namespace SASupp2
variable (G:SASupp2 M) (h: ∀ i,Stab (G.π i) O)
/-- 由i和i构造adjIdeal -/
def adjIdeal:SASupp2 (BinFm.sNeMass ⊤ O le_top) where
  π i:= leTopA O ⟨G.π i,h i⟩
  idem i:= by rw [← map_mul]; exact congrArg _ (Subtype.ext (G.idem i))
  suppE i j hij:= by rw [← map_mul, ← map_zero (leTopA O)]; exact congrArg _ (Subtype.ext (G.suppE i j hij))
  total:= by simp only [leTopEqBd, ← rkBd8,G.total,rkEqTop]
  sq:= G.sq.of_nonneg_of_le (fun _ => mul_nonneg (sq_nonneg _) (FMS.valNonneg5 _)) fun i =>
    mul_le_mul_of_nonneg_left (by rw [leTopEqBd]; exact rkBdBd2 _) (sq_nonneg _)
/-- 按定义，把π化为leTopA -/
theorem leTop2 (i:ℤ):(G.adjIdeal h).π i = leTopA O ⟨G.π i,h i⟩:= rfl
/-- 把oneLeRk化为rkBd -/
theorem rkBd25 (i:ℤ):(G.adjIdeal h).oneLeRk i = rkBd ⊤ O le_top Unit (G.oneLeRk i):= by
  simp only [oneLeRk,leTop2,leTopEqBd,rkBd8]
/-- 把valStrictBd2化为rkBd -/
theorem rkBd43 (i:ℤ):(G.adjIdeal h).valStrictBd2 i = rkBd ⊤ O le_top Unit (G.valStrictBd2 i):= by
  simp only [valStrictBd2,leTop2,leTopEqBd,rkBd8]
set_option synthInstance.maxHeartbeats 180000 in
set_option maxHeartbeats 900000 in
/-- 把leTopA化为instMulIdCard -/
theorem mapSmulEq (φ:ℤ → K) (hφ:Stab (G.instMulIdCard φ) O):leTopA O ⟨G.instMulIdCard φ,hφ⟩ = (G.adjIdeal h).instMulIdCard φ:= by
  refine (G.adjIdeal h).fEqG fun i => ?_
  rw [mul39,leTop2, ← map_mul, ← map_smul]
  exact congrArg _ (Subtype.ext (G.mul39 φ i))
/-- 推出(G.adjIdeal h).lam5 n -/
theorem iioIci {n:ℕ} (h₁:G.oneLeRk n ≤ O) (h₂:G.valStrictBd2 (-n) ≤ O):(G.adjIdeal h).lam5 n:= by
  rintro i (hi | hi)
  · exact leTopEqZero ((G.leSupLe (s:= Set.Iio _) hi).trans h₂)
  · exact leTopEqZero ((G.leSupLe (s:= Set.Ici _) hi).trans h₁)
end SASupp2
namespace SAZeroStab
variable {S:SAZeroStab M} {T:M.Sub Unit}
/-- 推出Stab (S.u α) T -/
theorem DerMid.stab17 (h:S.DerMid T) (α:K):Stab (S.u α) T:= S.signInl.adjLeSm h.1 (fun l => (h.2 l).1) α
/-- 推出Stab (S.v β) T -/
theorem DerMid.stab14 (h:S.DerMid T) (β:K):Stab (S.v β) T:= S.signInr.adjLeSm h.1 (fun l => (h.2 l).2) β
set_option synthInstance.maxHeartbeats 180000 in
set_option maxHeartbeats 1500000 in
/-- 由l和l构造adjIdeal -/
def adjIdeal (S:SAZeroStab M) (h:S.DerMid O):SAZeroStab (BinFm.sNeMass ⊤ O le_top) where
  toSASupp2:= S.toSASupp2.adjIdeal h.1
  U l:= leTopA O ⟨S.U l,(h.2 l).1⟩
  V l:= leTopA O ⟨S.V l,(h.2 l).2⟩
  u α:= leTopA O ⟨S.u α,h.stab17 α⟩
  v β:= leTopA O ⟨S.v β,h.stab14 β⟩
  U_zero:= (congrArg _ (Subtype.ext S.U_zero)).trans (map_one _)
  valueEqZero_93:= (congrArg _ (Subtype.ext S.valueEqZero_93)).trans (map_one _)
  natDegreeLeD i l:= by
    simp only [SASupp2.leTop2, ← map_mul]
    exact congrArg _ (Subtype.ext (S.natDegreeLeD i l))
  hAddEqMul i l:= by
    simp only [SASupp2.leTop2, ← map_mul]
    exact congrArg _ (Subtype.ext (S.hAddEqMul i l))
  hAddEqPow α i l:= by
    simp only [SASupp2.leTop2, ← map_mul, ← map_smul]
    exact congrArg _ (Subtype.ext (S.hAddEqPow α i l))
  updateMembership α i j hij:= by
    simp only [SASupp2.leTop2, ← map_mul]
    exact (congrArg _ (Subtype.ext (S.updateMembership α i j hij))).trans (map_zero _)
  hAddEqPow_2 β i l:= by
    simp only [SASupp2.leTop2, ← map_mul, ← map_smul]
    exact congrArg _ (Subtype.ext (S.hAddEqPow_2 β i l))
  hMulEqZero β i j hij:= by
    simp only [SASupp2.leTop2, ← map_mul]
    exact (congrArg _ (Subtype.ext (S.hMulEqZero β i j hij))).trans (map_zero _)
  addEqMul_3 α β:= (congrArg _ (Subtype.ext (S.addEqMul_3 α β))).trans (map_mul _ _ _)
  hAddEqMul_2 α β:= (congrArg _ (Subtype.ext (S.hAddEqMul_2 α β))).trans (map_mul _ _ _)
  join i:= by
    rw [SASupp2.rkBd25,SASupp2.rkBd43,rkBd11,rkBd11]
    exact congrArg _ (S.join i)
/-- 构造adjIdeal的见证 -/
theorem DerMid.adjIdeal (h:S.DerMid O) (hT:S.DerMid T):(S.adjIdeal h).DerMid (rkBd ⊤ O le_top Unit T) :=
  ⟨fun i => Stab.grpOver (hT.1 i),fun l => ⟨Stab.grpOver (hT.2 l).1,Stab.grpOver (hT.2 l).2⟩⟩
end SAZeroStab
namespace SpecOne
variable (S:SpecOne M) (h:S.DerMid O) (hρ: ∀ g,Stab (S.ρ g).1 O)
/-- 以映射复合构造specGroup7 -/
def specGroup7:SpecialLinearGroup (Fin 2) K →* subalgSubalgEnd2 O :=
  ((Units.coeHom _).comp S.ρ).codRestrict (subalgSubalgEnd2 O) hρ
/-- 以映射复合构造adjIdeal -/
def adjIdeal:SpecOne (BinFm.sNeMass ⊤ O le_top) where
  toSAZeroStab:= S.toSAZeroStab.adjIdeal h
  ρ:= ((leTopA O).toRingHom.toMonoidHom.comp (S.specGroup7 hρ)).toHomUnits
  hRange2 α:= congrArg (leTopA O) (Subtype.ext (S.hRange2 α))
  hRangeE β:= congrArg (leTopA O) (Subtype.ext (S.hRangeE β))
  hIcoE t:= (congrArg (leTopA O) (Subtype.ext (S.hIcoE t))).trans
    (S.toSASupp2.mapSmulEq h.1 _ (S.hIcoE t ▸ hρ (specGroup2 t)))
/-- 把isWtIffFilter化为constRange -/
theorem leTopE (s:OnePoint K):(S.adjIdeal h hρ).isWtIffFilter s = constRange ⊤ O le_top (S.isWtIffFilter s):= by
  refine L2F.ext (funext fun a => ?_)
  rw [isWtIffFilter,stepE6,constRange,IsL2Fil.stepEqApp,isWtIffFilter,stepE6]
  exact (congrArg _ (S.toSASupp2.rkBd25 h.1 _)).trans (rkBd11 (S.specGroup7 hρ (specGroup4 s)) _)
end SpecOne
end APF.ResGeo
end
end

/- P.M83922 -/
section
open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA CAT0 BinFm Matrix
variable {K:Type} [Field K] [Infinite K] {M:FMS.{0} K}
omit [Infinite K] in
/-- 选取S使S'.toSAZeroStab=S -/
theorem SAZeroStab.stepLePow (S:SAZeroStab M): ∃ S':SpecOne M,S'.toSAZeroStab = S:= by
  obtain ⟨ρ,hu,hvAux,ht⟩:= S.idealBd2
  exact ⟨⟨S,ρ,fun α => congrArg _ (hu α),fun β => congrArg _ (hvAux β),fun t => congrArg _ (ht t)⟩,rfl⟩
/-- 选取O满足S.DerMid -/
theorem SAZeroStab.isFinMes (S:SAZeroStab M) {ε:ℝ} (hε:0 < ε): ∃ (O:M.Sub Unit) (n:ℕ),S.DerMid O ∧
    FMS.rank O ≤ ε ∧ S.toSASupp2.oneLeRk n ≤ O ∧ S.toSASupp2.valStrictBd2 (-n) ≤ O:= by
  obtain ⟨N,hN⟩:= S.exEvGeTop hε
  exact ⟨S.computableGtTail N,N,S.iciIio N,hN,S.iciSupLe N,S.iioSupLe N⟩
namespace SpecOne
variable (S:SpecOne M)
omit [Infinite K]
/-- 对hg归纳得Stab (S.ρ g).1 T -/
theorem stab9 {T:M.Sub Unit} (h:S.DerMid T) (g:SpecialLinearGroup (Fin 2) K):Stab (S.ρ g).1 T:= by
  have hg:g ∈ Subgroup.closure (Set.range (specGroup3 (A:= K)) ∪ Set.range specGroup) :=
    sgCl (A:= K) ▸ Subgroup.mem_top g
  induction hg using Subgroup.closure_induction with
  | mem g hg =>
    rcases hg with ⟨α,rfl⟩ | ⟨β,rfl⟩
    · exact S.hRange2 α ▸ h.stab17 α
    · exact S.hRangeE β ▸ h.stab14 β
  | one => simpa using Stab.ackMem T
  | mul g g' _ _ hg hg' => simpa using hg.mul hg'
  | inv g _ hg => simpa only [map_inv] using hg.fderivE
/-- 核对isWtIffFilter与valA2相等 -/
theorem val37:S.isWtIffFilter (0:K) = S.toSASupp2.valA2 :=
  xE29 fun _ => ((S.hRange2 0).trans S.signInl.valLeGam).symm ▸ Stab.ackMem _
/-- 逐点求S.isWtIffFilter的值 -/
theorem onePtE13:S.isWtIffFilter OnePoint.infty = S.toSASupp2.w':= by
  have hu: ∀ α,S.ρ (specGroup3 α) = S.mvPEqDet α:= fun α => Units.ext (S.hRange2 α)
  have hvAux: ∀ β,S.ρ (specGroup β) = S.morGt β:= fun β => Units.ext (S.hRangeE β)
  have e:S.ρ (specGroup4 OnePoint.infty) = addLeMax2 S.mvPEqDet S.morGt 1:= by simp only [oneInfty6,addLeMax2,map_mul,hu,hvAux]
  refine L2F.ext (funext fun a => ?_)
  rw [isWtIffFilter,stepE6,e]
  exact congrFun (S.morGtEqMat one_ne_zero) _
/-- 按定义，把阶梯值化为sub3 -/
theorem stepEqSub4 (a:ℝ):(S.isWtIffFilter (1:K)).step a = (S.toSASupp2.oneLeRk ⌈a-1/2⌉).sub3 (S.u 1):= by
  rw [isWtIffFilter,stepE6, ← S.hRange2]
  rfl
set_option maxHeartbeats 1200000 in
/-- 由同余性求saStep的值 -/
theorem valEqMat (g:SpecialLinearGroup (Fin 2) K):saStep (S.ρ g) S.toSASupp2.valA2 = S.isWtIffFilter (mat3 (g 0 0) (g 1 0)):= by
  obtain ⟨t,β,e⟩:= gEqMul _ (matIdEqZero g)
  have fix:saStep (S.ρ (specGroup2 t*specGroup β)) S.toSASupp2.valA2 = S.toSASupp2.valA2:= xE29 fun a => by
    rw [map_mul,Units.val_mul,S.hIcoE,S.hRangeE,SASupp2.valEqSub]
    exact (S.toSASupp2.stab13 (fun i => (t:K)^(-2*i-1)) (Set.Ici ⌈a-1/2⌉)).mul ((S.sMon25 β).adjLeSm ⌈a-1/2⌉)
  rw [isWtIffFilter, ← congrArg (saStep (S.ρ (specGroup4 _))) fix, ← mul313, ← map_mul, ← e,mul_inv_cancel_left]
/-- 化简证在点与超平面中选取g -/
private theorem algEqDep {s s':OnePoint K} (h:s ≠ s'): ∃ g:SpecialLinearGroup (Fin 2) K,
    S.isWtIffFilter s = saStep (S.ρ g) S.toSASupp2.valA2 ∧ S.isWtIffFilter s' = saStep (S.ρ g) S.toSASupp2.w':= by
  obtain ⟨g,rfl,rfl⟩:= matId7L h
  refine ⟨g,(S.valEqMat g).symm, ?_⟩
  have e:= S.valEqMat (g*specGroup4 OnePoint.infty)
  rw [map_mul,mul313, ← isWtIffFilter,S.onePtE13] at e
  simpa [oneInfty7,Matrix.mul_apply,Fin.sum_univ_two] using e.symm
/-- 用stab18推出L2F.IsOpp -/
theorem valSub {s s':OnePoint K} (h:s ≠ s'):L2F.IsOpp (S.isWtIffFilter s) (S.isWtIffFilter s'):= by
  obtain ⟨g,e,e'⟩:= S.algEqDep h
  rw [e,e']
  exact stab18 _ S.toSASupp2.val9
/-- 用mat358推出L2F.PairingsAt -/
theorem matStab {T:M.Sub Unit} (hT:S.DerMid T) {s s':OnePoint K} (h:s ≠ s') :
    L2F.PairingsAt (S.isWtIffFilter s) (S.isWtIffFilter s') T:= by
  obtain ⟨g,e,e'⟩:= S.algEqDep h
  rw [e,e']
  exact mat358 (S.stab9 hT g) ((S.toSASupp2.sEqStep2 T).2 hT.1)
/-- 选取S满足S'.DerMid -/
theorem aevalDistinct_4 {O:M.Sub Unit} (hO:S.DerMid O) {n:ℕ} (h₁:S.toSASupp2.oneLeRk n ≤ O) (h₂:S.toSASupp2.valStrictBd2 (-n) ≤ O) :
    ∃ S':SpecOne (sNeMass ⊤ O le_top),S'.toSASupp2.lam5 n ∧ (∀ s,S'.isWtIffFilter s = constRange ⊤ O le_top (S.isWtIffFilter s)) ∧
      ∀ T,S.DerMid T → S'.DerMid (rkBd ⊤ O le_top Unit T) :=
  ⟨S.adjIdeal hO (S.stab9 hO),S.toSASupp2.iioIci hO.1 h₁ h₂,S.leTopE hO _,fun _ => hO.adjIdeal⟩
end SpecOne
end APF.ResGeo
end
end

/- P.M56535 -/
section
open Filter Topology
open scoped BigOperators NNReal
noncomputable section
namespace APF.ResGeo.SubChooseEq
open BinFm FMS RMA
variable {K:Type} [Field K] {M:FMS.{0} K}
/-- 改写得dist (x.shift 1) x=√M.mass -/
theorem dist152 (x:M.F):dist (x.shift 1) x = √M.mass:= by
  rw [← Real.sqrt_sq dist_nonneg,intIoi, ← matEqPow, ← matEqPow,L2F.mat33,L2F.matE26,
    L2F.mat33,L2F.natAbsEqAdd]
  congr 1
  rw [show APF.totalRank (M.Sub Unit) = M.mass from rfl]
  ring
/-- 以平方根项估计距离 -/
theorem distLeAdd19 (z:M.F): ∀ᶠ R:ℕ in atTop,dist (roundedTruncation R z) z ≤ √M.mass+1:= by
  filter_upwards [(L2F.tendstoGtDist2 z).eventually_le_const one_pos] with R hR
  refine (dist_triangle_left _ _ (z.truncate R)).trans (add_le_add ?_ (by rwa [dist_comm]))
  exact (L2F.distLeMul one_pos _).trans_eq (one_mul _)
/-- 以乘4的积约束商 -/
theorem powLeAdd17 {x y z:M.F} {c:ℝ} (hx:dist x z ≤ c) (hy:dist y z ≤ 3*c) :
    (radius x^2-radius y^2)/2 ≤ 4*c*(radius z+2*c):= by
  have h₁:radius x ≤ dist x z+radius z:= dist_triangle x z 0
  have h₂:radius y ≤ dist y z+radius z:= dist_triangle y z 0
  have h₃:radius z ≤ dist y z+radius y:= dist_comm y z ▸ dist_triangle z y 0
  have hc:0 ≤ c:= dist_nonneg.trans hx
  have h₄:(radius x-radius y)*(radius x+radius y) ≤ 4*c*(2*radius z+4*c) :=
    mul_le_mul (by linarith) (by linarith) (add_nonneg (valNN x) (valNN y)) (by positivity)
  linarith
namespace SrCan
variable (S:SrCan M)
/-- 用差控制秩 -/
theorem stepBd37 {θ:ℝ} (hθ:0 ≤ θ) (H:ℤ) :
    rank (S.G.oneLeRk H ⊓ S.idealMvP2 θ H) ≤ rank (S.L₀.step (H*S.h))-rank (S.L₀.step (H*S.h+θ)):= by
  have h:= rankinf (S.G.oneLeRk H ⊓ S.idealMvP2 θ H) (S.L₀.step (H*S.h+θ))
  have bot:S.G.oneLeRk H ⊓ S.idealMvP2 θ H ⊓ S.L₀.step (H*S.h+θ) = ⊥ := by
    rw [inf_assoc,inf_comm (S.idealMvP2 θ H),idealMvP2,(S.compl _).inf_eq_bot,inf_bot_eq]
  have le:S.G.oneLeRk H ⊓ S.idealMvP2 θ H ⊔ S.L₀.step (H*S.h+θ) ≤ S.L₀.step (H*S.h) :=
    sup_le (inf_le_left.trans (S.ge H).le) (S.L₀.anti (by linarith))
  rw [bot,FMS.rank_bot] at h
  linarith [powSucc le]
/-- 选取N控制秩 -/
theorem notBd2 (hh:0 < S.h) (ha: ∀ a,S.L₀.rankMes {a} = 0) {ε:ℝ} (hε:0 < ε) :
    ∃ N:ℕ, ∀ᶠ θ in 𝓝 (0:ℝ),0 ≤ θ → rank (notInPr S.G (S.idealMvP2 θ) N) ≤ ε:= by
  have h3:0 < ε/3:= by positivity
  obtain ⟨n,h₀,h'⟩:= (((L2F.tendstoGtStep6 S.L₀).eventually_le_const h3).and
    ((L2F.tendstoGtStep6 S.L').eventually_le_const h3)).exists
  obtain ⟨N,hN⟩:= exists_nat_ge (n/S.h)
  have hN:(n:ℝ) ≤ N*S.h:= (div_le_iff₀ hh).1 hN
  have lim:Tendsto (fun θ:ℝ => ∑ H ∈ Finset.Ico (-N:ℤ) N,
      (rank (S.L₀.step (H*S.h))-rank (S.L₀.step (H*S.h+θ)))) (𝓝 0) (𝓝 (∑ _H ∈ Finset.Ico (-N:ℤ) N,0)):= by
    refine tendsto_finsetSum _ fun H _ => ?_
    have:Tendsto (fun θ:ℝ => H*S.h+θ) (𝓝 0) (𝓝 (H*S.h)):= by
      simpa using (tendsto_id (x:= 𝓝 (0:ℝ))).const_add (H*S.h)
    have:= ((S.L₀.contAtGtStep (ha _)).tendsto.comp this).const_sub (val (S.L₀.step (H*S.h)))
    rwa [sub_self] at this
  rw [Finset.sum_const_zero] at lim
  refine ⟨N,(lim.eventually_le_const h3).mono fun θ hθ h => (notLeIco _).trans ?_⟩
  have t₀:rank (S.G.oneLeRk N) ≤ ε/3:= by
    rw [S.ge]; exact (powSucc (S.L₀.anti (by simpa using hN))).trans h₀
  have t':rank (S.G.valStrictBd2 (-N)) ≤ ε/3:= by
    rw [S.lt]; exact (powSucc (S.L'.anti (by simpa using hN))).trans h'
  linarith [Finset.sum_le_sum fun H (_:H ∈ Finset.Ico (-N:ℤ) N) => S.stepBd37 h H]
variable [Infinite K]
/-- 用和控制距离 -/
def DistH (v:K × K) (Λ:ℝ≥0):Prop:= ∀ T:ComplIsRev M,dist (T.valLePow3.saturatedFil.fiber v) (Λ • S.L₁) ≤
  dist T.x₀ (Λ • S.L₀)+dist T.x₁ (Λ • S.L₁)+dist T.x' (Λ • S.L')
/-- 选取E控制商 -/
theorem labLeMul (v:K × K): ∃ E:ℝ, ∀ (Λ:ℝ≥0) (hΛ:Λ ≠ 0),1 ≤ Λ → S.DistH v Λ → ∀ᶠ R in atTop,
    (radius (S.lab hΛ R).x₁^2-radius ((S.lab hΛ R).valLePow3.saturatedFil.fiber v)^2)/2 ≤ E*Λ:= by
  set c:ℝ:= 2 * √M.mass+1 with hc
  have μ:= Real.sqrt_nonneg M.mass
  refine ⟨4*c*(radius S.L₁+2*c),fun Λ hΛ h₁ hfix => ?_⟩
  filter_upwards [distLeAdd19 (Λ • S.L₀),distLeAdd19 (Λ • S.L₁),
    distLeAdd19 ((Λ • S.L').shift 1)] with R d₀ d₁ d'
  have d'':= dist_triangle (roundedTruncation R ((Λ • S.L').shift 1)) ((Λ • S.L').shift 1) (Λ • S.L')
  rw [dist152] at d''
  have hx:dist (S.lab hΛ R).x₁ (Λ • S.L₁) ≤ c:= d₁.trans (by linarith)
  have hy:dist ((S.lab hΛ R).valLePow3.saturatedFil.fiber v) (Λ • S.L₁) ≤ 3*c :=
    (hfix _).trans ((add_le_add (add_le_add d₀ d₁) d'').trans (by linarith))
  refine (powLeAdd17 hx hy).trans ?_
  have:(1:ℝ) ≤ Λ:= h₁
  rw [val3,mul_assoc (4*c)]
  exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
variable (p:ℕ) [Fact p.Prime] [CharP K p]
/-- 清分母时用秩控制RLat.rel -/
theorem relLeNotPr {j:ℕ} (hh:S.h = 1/p^j) {v:K × K} (hvAux:v ≠ 0) (hfix: ∀ e,S.DistH v ((p:ℝ≥0)^e))
    (n a:ℕ) (β:ℝ) (N:ℤ) :
    RLat.rel ((S.L₁.step β).sub3 (S.G.instMulIdCard (stab2 K (-1) (-1) n)):M.Sub Unit)
      (S.L₁.step (β-n*S.h-1/p^(j+a))) ≤ rank (notInPr S.G (S.idealMvP2 (1/p^(j+a))) N):= by
  have hp:1 < p:= (Fact.out:p.Prime).one_lt
  have hp':(1:ℝ) < p:= by exact_mod_cast hp
  obtain ⟨E,hE⟩:= S.labLeMul v
  have lim:Tendsto (fun b:ℕ => E*p^(j+a)/(p:ℝ)^b+rank (notInPr S.G (S.idealMvP2 (1/p^(j+a))) N)) atTop
      (𝓝 (0+_)):= ((tendsto_pow_atTop_atTop_of_one_lt hp').const_div_atTop _).add_const _
  rw [zero_add] at lim
  refine ge_of_tendsto' lim fun b => ?_
  have hΛ:(p:ℝ≥0)^(j+a+b) ≠ 0:= by positivity
  have mul:Tendsto (fun k:ℕ => p^(a+b)*(p^n*k)) atTop atTop :=
    (tendsto_id.const_mul_atTop' (by positivity)).const_mul_atTop' (by positivity)
  have int: ∀ c:ℤ, ∀ᶠ R:ℕ in atTop,c ≤ R:= fun c => tendsto_natCast_atTop_atTop.eventually_ge_atTop c
  obtain ⟨k,hk,hN,hβ⟩:= (mul.eventually ((hE _ hΛ (one_le_pow₀ (by exact_mod_cast hp.le)) (hfix _)).and
    ((int ((p^(a+b):ℕ)*N)).and (int (|⌊((p:ℝ≥0)^(j+a+b):ℝ≥0)*β⌋| + 2*(p^b:ℕ) +
      (p^(a+b)*n:ℕ)))))).exists
  refine (S.relLeLab p hΛ (θ:= 1/p^(j+a)) ?_ ?_ (by positivity) (Nat.pow_le_pow_right hp.le (by omega))
    (Nat.lt_pow_self hp) rfl hN hβ hvAux).trans (add_le_add ?_ le_rfl)
  · rw [hh]; push_cast; field_simp; ring
  · push_cast; field_simp; ring
  · refine (div_le_div_of_nonneg_right hk (by positivity)).trans_eq ?_
    push_cast; field_simp; ring
/-- 用阶梯值控制sub3 -/
theorem stepBd2 {j:ℕ} (hh:S.h = 1/p^j) (ha: ∀ a,S.L₀.rankMes {a} = 0) {v:K × K} (hvAux:v ≠ 0)
    (hfix: ∀ e,S.DistH v ((p:ℝ≥0)^e)) (n:ℕ) (β:ℝ) :
    (S.L₁.step β).sub3 (S.G.instMulIdCard (stab2 K (-1) (-1) n)) ≤ S.L₁.step (β-n*S.h):= by
  have hp:(1:ℝ) < p:= by exact_mod_cast (Fact.out:p.Prime).one_lt
  have lim:Tendsto (fun a:ℕ => 1/(p:ℝ)^(j+a)) atTop (𝓝 0) :=
    ((tendsto_pow_atTop_atTop_of_one_lt hp).comp
      (tendsto_atTop_mono (fun a => Nat.le_add_left a j) tendsto_id)).const_div_atTop 1
  rw [S.L₁.left (β-n*S.h)]
  refine le_iInf₂ fun γ hγ => RLat.aLeB (le_of_forall_pos_le_add fun ε hε => ?_)
  obtain ⟨N,hN⟩:= S.notBd2 (by rw [hh]; positivity) ha hε
  obtain ⟨a,h₁,h₂⟩:= ((lim.eventually hN).and (lim.eventually_le_const (sub_pos.2 (Set.mem_Iio.1 hγ)))).exists
  rw [zero_add]
  exact (RLat.relBd _ (S.L₁.anti (by linarith))).trans
    ((S.relLeNotPr p hh hvAux hfix n a β N).trans (h₁ (by positivity)))
end SrCan
end APF.ResGeo.SubChooseEq
end
end

/- P.M94478 -/
section
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.BinFm
variable {K:Type} [Field K] {M N P:FMS.{0} K}
/-- 用外延性，将piSp值化为A -/
theorem uId (A:M.Sub Unit):(piSp fun _:Unit => A) = A :=
  SMS.Sub.ext fun x => (iffEquiv _ x).trans ⟨fun h => h (),fun h _ => h⟩
/-- 逐点证展开线性映射复合 -/
theorem arEqLeft {W W':Type} [AddCommGroup W] [Module K W] [AddCommGroup W'] [Module K W'] (f:W →ₗ[K] W')
    {ι κ:Type} [Fintype ι] (t:Matrix κ ι K) :
    arAct W' t ∘ₗ f.compLeft ι = f.compLeft κ ∘ₗ arAct W t:= by
  refine LinearMap.ext fun x => funext fun k => ?_
  simp [arEqSum,map_sum]
/-- 由B和A构造appMem -/
def AppApp.appMem (f:M.W →ₗ[K] N.W)
    (mem: ∀ (ι:Type) [Fintype ι] (A:M.Sub ι),A.1.map (f.compLeft ι) ∈ N.D ι)
    (rel: ∀ (ι:Type) [Fintype ι] (A B:M.Sub ι),B ≤ A → N.rel ⟨_,mem ι A⟩ ⟨_,mem ι B⟩ ≤ M.rel A B) :
    AppApp M N where
  app ι _:= ⟨fun A => ⟨_,mem ι A⟩,fun _ _ h => Submodule.map_mono h⟩
  appE3 A B:= Subtype.ext (Submodule.map_sup _ _ _)
  kroneckerMapApplyOneApplyEq t A:= Subtype.ext <| by
    change (A.1.map _).map _ = (A.1.map _).map _
    rw [← Submodule.map_comp, ← Submodule.map_comp,arEqLeft]
  evalBd {ι} _ A B h:= by
    rw [← FMS.relEqSub h, ← FMS.relEqSub (M:= N) (Submodule.map_mono h)]
    exact ENNReal.toReal_mono (FMS.relNe _ _) (rel ι A B h)
  appEqBot ι _:= Subtype.ext (Submodule.map_bot _)
section Matrix2g
variable {κ κ':Type} [Fintype κ] [Fintype κ']
omit [Fintype κ] in
/-- 用S≤T刻画SMS.sm129 -/
theorem smsIff4 {A B:M.Sub κ} {ι:Type} {S T:Submodule K (ι → A.1 ⧸ B.1.comap A.1.subtype)} :
    SMS.sm129 A B S ≤ SMS.sm129 A B T ↔ S ≤ T:= by
  refine ⟨fun h q hq => ?_,fun h x ⟨hx,hS⟩ => ⟨hx,h hS⟩⟩
  choose y hy using fun i => Submodule.Quotient.mk_surjective _ (q i)
  obtain rfl:q = fun i => Submodule.Quotient.mk (y i):= funext fun i => (hy i).symm
  exact (h (show (fun p:ι × κ => (y p.1).1 p.2) ∈ SMS.sm129 A B S from ⟨fun i => (y i).2,hq⟩)).2
/-- 逐点证属于SMS.sm129的判据 -/
theorem iffSm {A B:M.Sub κ} (h:B ≤ A) {ι:Type} {x:ι × κ → M.W} :
    x ∈ SMS.sm129 A B (⊥ : Submodule K (ι → _)) ↔ ∀ i,(fun k => x (i,k)) ∈ B.1:= by
  constructor
  · rintro ⟨hx,h0⟩ i
    exact (Submodule.Quotient.mk_eq_zero (B.1.comap A.1.subtype)).1 (congrFun (show _ = 0 from h0) i)
  · exact fun hx => ⟨fun i => h (hx i),funext fun i => (Submodule.Quotient.mk_eq_zero _).2 (hx i)⟩
open Classical in
/-- 按条件分段定义mat108 -/
def mat108 (ι:Type) (t:Matrix κ' κ K):Matrix (ι × κ') (ι × κ) K :=
  fun p q => if q.1 = p.1 then t p.2 q.2 else 0
omit [Fintype κ'] in
/-- 逐点证fun与arAct换序 -/
theorem arAct121 {ι:Type} [Fintype ι] (t:Matrix κ' κ K) (x:ι × κ → M.W) (i:ι) :
    (fun k => arAct M.W (mat108 ι t) x (i,k)) = arAct M.W t fun k => x (i,k):= by
  funext k
  rw [arEqSum,Fintype.sum_prod_type,Finset.sum_eq_single i (fun j _ hj => by simp [mat108,hj]) (by simp)]
  simp [arEqSum,mat108]
/-- 选取ρ满足等价条件 -/
theorem smsIff3 {A B:M.Sub κ} {P Q:M.Sub κ'} (hBA:B ≤ A) (hQP:Q ≤ P) (t:Matrix κ' κ K)
    (hA:A.map t ≤ P) (hB:B.map t ≤ Q) :
    ∃ ρ:AppApp (M.toCMS.sNeMass A B hBA (FMS.relNe _ _)) (M.toCMS.sNeMass P Q hQP (FMS.relNe _ _)),
      ∀ (T) (x:Unit × κ' → M.W),x ∈ SMS.sm129 P Q (ρ.app Unit T).1 ↔
        ∃ y ∈ SMS.sm129 A B T.1,((fun k => x ((),k))-arAct M.W t fun k => y ((),k)) ∈ Q.1:= by
  let g:A.1 →ₗ[K] P.1:= ((arAct M.W t).domRestrict A.1).codRestrict P.1 fun a => hA ⟨a.1,a.2,rfl⟩
  let f:(A.1 ⧸ B.1.comap A.1.subtype) →ₗ[K] (P.1 ⧸ Q.1.comap P.1.subtype) :=
    Submodule.mapQ _ _ g fun a ha => hB ⟨a.1,ha,rfl⟩
  have key: ∀ (ι:Type) [Fintype ι] (T:Submodule K (ι → A.1 ⧸ B.1.comap A.1.subtype)),
      SMS.sm129 P Q (T.map (f.compLeft ι)) = (SMS.sm129 A B T).map (arAct M.W (mat108 ι t)) ⊔ SMS.sm129 P Q ⊥ := by
    intro ι _ T
    refine le_antisymm ?_ (sup_le ?_ (smsIff4.2 bot_le))
    · rintro x ⟨hx,q,hq,e⟩
      choose y hy using fun i => Submodule.Quotient.mk_surjective _ (q i)
      obtain rfl:q = fun i => Submodule.Quotient.mk (y i):= funext fun i => (hy i).symm
      refine Submodule.mem_sup.2 ⟨_,⟨fun p => (y p.1).1 p.2,⟨fun i => (y i).2,hq⟩,rfl⟩,
        x-arAct M.W (mat108 ι t) fun p => (y p.1).1 p.2,(iffSm hQP).2 fun i => ?_,add_sub_cancel _ _⟩
      have:= (Submodule.Quotient.eq _).1 (show Submodule.Quotient.mk _ = Submodule.Quotient.mk (g (y i)) from
        (congrFun e i).symm)
      have e':= arAct121 t (fun p => (y p.1).1 p.2) i
      change ((fun k => x (i,k))-fun k => arAct M.W (mat108 ι t) (fun p => (y p.1).1 p.2) (i,k)) ∈ Q.1
      rw [e']
      exact this
    · rintro _ ⟨y,⟨hy,hT⟩,rfl⟩
      refine ⟨fun i => arAct121 t y i ▸ hA ⟨_,hy i,rfl⟩,_,hT,funext fun i => ?_⟩
      exact congrArg Submodule.Quotient.mk (Subtype.ext (arAct121 t y i).symm)
  have mem: ∀ (ι:Type) [Fintype ι] (T:(M.toCMS.sNeMass A B hBA (FMS.relNe _ _)).Sub ι),
      T.1.map (f.compLeft ι) ∈ (M.toCMS.sNeMass P Q hQP (FMS.relNe _ _)).D ι:= fun ι _ T => by
    have:= M.sup_mem (M.map_mem (mat108 ι t) T.2) ((SMS.sNeMass P Q hQP).bot_mem ι)
    exact (congrArg (· ∈ M.D (ι × κ')) (key ι T.1)).mpr this
  refine ⟨AppApp.appMem f mem fun ι _ T T' _ => ?_,fun T x => ?_⟩
  · let O:M.Sub (ι × κ'):= ⟨SMS.sm129 P Q ⊥, (SMS.sNeMass P Q hQP).bot_mem ι⟩
    have:= (M.relLeReal _ _ O).trans (M.relBd5 (mat108 ι t) ⟨SMS.sm129 A B T.1,T.2⟩ ⟨SMS.sm129 A B T'.1,T'.2⟩)
    refine le_of_eq_of_le ?_ this
    exact congrArg₂ M.rel (Subtype.ext (key ι T.1)) (Subtype.ext (key ι T'.1))
  · refine (iff_of_eq (congrArg (x ∈ ·) (key Unit T.1))).trans ⟨fun hx => ?_,fun ⟨y,hy,hx⟩ => ?_⟩
    · obtain ⟨_,⟨y,hy,rfl⟩,c,hc,rfl⟩:= Submodule.mem_sup.1 hx
      refine ⟨y,hy, ?_⟩
      rw [← arAct121]
      convert (iffSm hQP).1 hc () using 1
      funext k
      simp
    · refine Submodule.mem_sup.2 ⟨_,⟨y,hy,rfl⟩,x-arAct M.W (mat108 Unit t) y,
        (iffSm hQP).2 fun i => ?_,add_sub_cancel _ _⟩
      rw [← arAct121] at hx
      exact hx
end Matrix2g
end APF.BinFm
end
end

/- P.M98678 -/
section
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.BinFm
open RMA
variable {K:Type} [Field K] {M:FMS.{0} K}
section Res
variable (A B:M.Sub Unit) (h:B ≤ A)
/-- 改写证属于SMS.sm129的判据 -/
theorem smsIff7 (S:M.Sub Unit) (x:Unit × Unit → M.W) :
    x ∈ SMS.sm129 A B (rkBd A B h Unit S).1 ↔ (fun i => x (i,())) ∈ (S ⊓ A ⊔ B).1:= by
  have:= (sgEqApp A B h).choose_spec Unit S x
  rwa [uId,uId] at this
/-- S⊓A换成S不改变rkBd -/
theorem rkBd12 (S:M.Sub Unit):rkBd A B h Unit (S ⊓ A) = rkBd A B h Unit S:= by
  refine le_antisymm ((rkBd A B h Unit).mono inf_le_left) (smsIff4.1 fun x hx => ?_)
  rwa [smsIff7,inf_assoc,inf_idem, ← smsIff7 A B h]
/-- 由单调性得rkBd A B h Unit⊤=⊤ -/
theorem rkEqTop2:rkBd A B h Unit ⊤ = ⊤ := by
  obtain ⟨S,hS⟩:= surjBd A B h Unit ⊤
  exact top_unique (hS ▸ (rkBd A B h Unit).mono le_top)
/-- 改写得rkBd A B h Unit⊥=⊥ -/
theorem rkEqBot:rkBd A B h Unit ⊥ = ⊥ :=
  CRL.aEqBot (by rw [FMS.subCardEq,rkBdE,bot_inf_eq,bot_inf_eq,sub_self])
/-- 按定义，把阶梯值化为rkBd -/
theorem stepEqBd (x:M.F) (a:ℝ):(constRange A B h x).step a = rkBd A B h Unit (x.step a):= rfl
/-- 改写得(constRange A B h x).LowS R -/
theorem lowA6 {x:M.F} {R:ℝ} (hx:x.LowS R):(constRange A B h x).LowS R :=
  ⟨fun a ha => by rw [stepEqBd,hx.low a ha,rkEqTop2],fun a ha => by rw [stepEqBd,hx.high a ha,rkEqBot]⟩
end Res
section Chain
variable (C:M.AntiD)
/-- 化简证属于SMS.sm129的判据 -/
theorem smsIffSucc (S:M.Sub Unit) (x:Unit × Unit × Fin C.n → M.W) :
    x ∈ SMS.sm129 _ _ (C.sub32 Unit S).1 ↔
      ∀ j,(fun i => x (i,(),j)) ∈ (S ⊓ C.c j.castSucc ⊔ C.c j.succ).1:= by
  refine ((C.smsIff2 Unit).choose_spec.2.2 S x).trans ?_
  simp only [SMS.Sub.nId]
/-- 按条件分段定义resNe -/
def resNe (K:Type) [Field K] {n:ℕ} (j:Fin n):Matrix (Unit × Fin n) Unit K :=
  fun q _ => if q.2 = j then 1 else 0
/-- 化简求arAct的值 -/
theorem arAct133 {n:ℕ} (j:Fin n) (y:Unit → M.W) (q:Unit × Fin n) :
    arAct M.W (resNe K j) y q = if q.2 = j then y () else 0:= by
  simp [arEqSum,resNe,ite_smul]
/-- 选取ρ满足等价条件 -/
theorem castIffApp: ∃ ρ: ∀ j:Fin C.n,AppApp (sNeMass (C.c j.castSucc) ⊥ bot_le) C.grA, ∀ S H,
    C.sub32 Unit S ≤ H ↔ ∀ j,(ρ j).app Unit (rkBd (C.c j.castSucc) ⊥ bot_le Unit S) ≤ H:= by
  have hA: ∀ j:Fin C.n,(C.c j.castSucc).map (resNe K j) ≤ SMS.Sub.pi fun j:Fin C.n => C.c j.castSucc:= by
    rintro j _ ⟨y,hy,rfl⟩
    refine SMS.Sub.smsIff.2 fun k => ?_
    simp only [arAct133]
    split_ifs with hk
    exacts [hk ▸ hy,Submodule.zero_mem _]
  choose ρ hρ using fun j => smsIff3 bot_le C.smsBd (resNe K j) (hA j) (by simp)
  refine ⟨ρ,fun S H => ⟨fun h j => le_trans (smsIff4.1 fun x hx => ?_) h,
    fun h => smsIff4.1 fun x hx => ?_⟩⟩
  · obtain ⟨y,hy,hx⟩:= (hρ j _ x).1 hx
    rw [smsIff7,sup_bot_eq] at hy
    refine (smsIffSucc C S x).2 fun k => Submodule.mem_sup.2
      ⟨fun _ => arAct M.W (resNe K j) (fun u => y ((),u)) ((),k), ?_,_,SMS.Sub.smsIff.1 hx k, ?_⟩
    · simp only [arAct133]
      split_ifs with hk
      exacts [hk ▸ hy,Submodule.zero_mem _]
    · funext i
      simp
  · choose a ha b hb e using fun j => Submodule.mem_sup.1 ((smsIffSucc C S x).1 hx j)
    have sum:x = ∑ j,fun q => arAct M.W (resNe K j) (a j+b j) q.2:= by
      funext q
      simp [arAct133,e]
    rw [sum]
    refine Submodule.sum_mem _ fun j _ => smsIff4.2 (h j) ((hρ j _ _).2
      ⟨fun q => a j q.1,(smsIff7 _ ⊥ bot_le S _).2 (Submodule.mem_sup_left (ha j)), ?_⟩)
    refine SMS.Sub.smsIff.2 fun k => ?_
    simp only [Pi.sub_apply,arAct133]
    split_ifs with hk
    · simpa [hk] using hb j
    · rw [sub_self]
      exact Submodule.zero_mem _
end Chain
end APF.BinFm
end
end

/- P.M56699 -/
section
open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.BinFm
open RMA
variable {K:Type} [Field K] {I:Type} {𝒰:Ultrafilter I} {M:I → FMS.{0} K} {M':FMS.{0} K}
  {U:FMS.UFProd 𝒰 M M'} {C:ℝ}
/-- 用量化式刻画StepIci U x y -/
theorem stepIff3 {x: ∀ i,(M i).F} {y:M'.F} :
    StepIci U x y ↔ ∀ a,y.step a = ⨅ b ∈ Set.Iio a,U.idlInc fun i => (x i).step b:= by
  refine ⟨fun h => h (fun b => SMS.submSysProdSubms fun i => (x i).step b) fun _ _ => SMS.iffInlIffSubmSys,fun h A hA a => ?_⟩
  obtain rfl:A = fun b => SMS.submSysProdSubms (M:= fun i => (M i).toSMS) fun i => (x i).step b :=
    funext fun b => SMS.Sub.ext fun w => (hA b w).trans SMS.iffInlIffSubmSys.symm
  exact h a
/-- 逐点得y=y' -/
theorem StepIci.isomorphicA {x: ∀ i,(M i).F} {y y':M'.F} (h:StepIci U x y) (h':StepIci U x y'):y = y' :=
  L2F.ext (funext fun a => (stepIff3.1 h a).trans (stepIff3.1 h' a).symm)
/-- 改写得FilterDist 𝒰 x -/
theorem ofForallLam {x: ∀ i,(M i).F} {R:ℝ≥0} (h: ∀ i,(x i).LowS R):FilterDist 𝒰 x :=
  fun _ hε => ⟨R, .of_forall fun i => by rw [(h i).lamE2,dist_self]; exact hε.le⟩
/-- 选取A控制距离 -/
theorem filterBd2 {J:Type} (s:Finset J) {x:J → ∀ i,(M i).F} (h: ∀ j ∈ s,FilterDist 𝒰 (x j)) {ε:ℝ}
    (hε:0 < ε): ∃ A:ℝ≥0, ∀ᶠ i in (𝒰:Filter I), ∀ j ∈ s,dist (x j i) ((x j i).truncate A) ≤ ε:= by
  choose! A hA using fun j hj => h j hj (ε/2) (half_pos hε)
  refine ⟨s.sup A,(eventually_all_finset s).2 fun j hj => (hA j hj).mono fun i hi => ?_⟩
  linarith [L2F.distBd80 (x j i) (Finset.le_sup (f:= A) hj)]
/-- 选取A控制距离 -/
theorem FilterDist.evalEqZero {x y: ∀ i,(M i).F} (hx:FilterDist 𝒰 x) (hy:FilterDist 𝒰 y) (ε:ℝ) (hε:0 < ε) :
    ∃ A, ∀ᶠ i in (𝒰:Filter I),dist (x i) ((x i).truncate A) ≤ ε ∧ dist (y i) ((y i).truncate A) ≤ ε:= by
  obtain ⟨A,hA⟩:= filterBd2 Finset.univ (x:= fun b:Bool => if b then x else y)
    (fun b _ => by cases b; exacts [hy,hx]) hε
  exact ⟨A,hA.mono fun i hi => ⟨hi true (Finset.mem_univ _),hi false (Finset.mem_univ _)⟩⟩
/-- 选取B使radius (x i)≤B -/
theorem FilterDist.filterLeB (hC: ∀ i,(M i).mass ≤ C) {x: ∀ i,(M i).F} (hx:FilterDist 𝒰 x) :
    ∃ B, ∀ᶠ i in (𝒰:Filter I),radius (x i) ≤ B:= by
  obtain ⟨A,hA⟩:= hx 1 one_pos
  refine ⟨1+A * √C,hA.mono fun i hi => (dist_triangle _ ((x i).truncate A) _).trans (add_le_add hi ?_)⟩
  exact ((L2F.lowEqLeft (x i) A).mulBd97 A.2).trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hC i)) A.2)
/-- 选取y使StepIci U x y -/
theorem FilterDist.exIntMs (U:FMS.UFProd 𝒰 M M') (hC: ∀ i,(M i).mass ≤ C) {x: ∀ i,(M i).F} (hx:FilterDist 𝒰 x) :
    ∃ y,StepIci U x y:= by
  obtain ⟨lim,h⟩:= (U.sub110 hC).filterEqLim C hC
  exact ⟨lim x,stepIff3.2 (h x x (hx.evalEqZero hx)).2.2⟩
/-- 由isomorphicA推得tendstoGtLim -/
theorem StepIci.tendstoGtLim (hC: ∀ i,(M i).mass ≤ C) {x x': ∀ i,(M i).F} (hx:FilterDist 𝒰 x) (hx':FilterDist 𝒰 x')
    {y y':M'.F} (h:StepIci U x y) (h':StepIci U x' y') :
    Tendsto (fun i => cPair (x i) (x' i)) 𝒰 (𝓝 (cPair y y')):= by
  obtain ⟨lim,hlim⟩:= (U.sub110 hC).filterEqLim C hC
  rw [h.isomorphicA (stepIff3.2 (hlim x x (hx.evalEqZero hx)).2.2),h'.isomorphicA (stepIff3.2 (hlim x' x' (hx'.evalEqZero hx')).2.2),
    (hlim x x' (hx.evalEqZero hx')).1]
  obtain ⟨B,hB⟩:= hx.filterLeB hC
  obtain ⟨B',hB'⟩:= hx'.filterLeB hC
  refine tendstoTendstoGt 𝒰 (C:= B*B') ((hB.and hB').mono fun i hi => (matLeMul _ _).trans ?_)
  exact mul_le_mul hi.1 hi.2 (valNN _) ((valNN _).trans hi.1)
/-- 化简得dist y y'≤ε -/
theorem StepIci.filterLeDist (hC: ∀ i,(M i).mass ≤ C) {x x': ∀ i,(M i).F} (hx:FilterDist 𝒰 x) (hx':FilterDist 𝒰 x')
    {y y':M'.F} (h:StepIci U x y) (h':StepIci U x' y') {ε:ℝ}
    (hε: ∀ᶠ i in (𝒰:Filter I),dist (x i) (x' i) ≤ ε):dist y y' ≤ ε:= by
  have lim:= (((h.tendstoGtLim hC hx hx h).add (h'.tendstoGtLim hC hx' hx' h')).sub
    ((h.tendstoGtLim hC hx hx' h').const_mul 2)).sqrt
  simp only [matEqPow, ← intIoi,Real.sqrt_sq dist_nonneg] at lim
  exact le_of_tendsto lim hε
/-- 双向比较传递StepIci条件 -/
theorem StepIci.smul {x: ∀ i,(M i).F} {y:M'.F} (h:StepIci U x y) {c:ℝ≥0} (hc:c ≠ 0) :
    StepIci U (fun i => c • x i) (c • y):= by
  have hc':(0:ℝ) < c:= by positivity
  refine stepIff3.2 fun a => ?_
  simp only [L2F.stepBd hc]
  rw [stepIff3.1 h]
  refine le_antisymm (le_iInf₂ fun b hb => ?_) (le_iInf₂ fun b hb => ?_)
  · have hb':b/c ∈ Set.Iio (a/c):= div_lt_div_of_pos_right hb hc'
    exact iInf₂_le_of_le (b/c) hb' le_rfl
  · have hb':b*c ∈ Set.Iio a:= (lt_div_iff₀ hc').1 hb
    refine iInf₂_le_of_le (b*c) hb' ?_
    rw [mul_div_cancel_right₀ _ hc'.ne']
/-- 化简得StepIci U x y -/
theorem stepIff2 {x: ∀ i,(M i).F} {y:M'.F} (h: ∀ a,(U.idlInc fun i => (x i).step a) = y.step a) :
    StepIci U x y:= stepIff3.2 fun a => by simpa only [h] using y.left a
/-- 将idlInc值化为y.step a -/
theorem StepIci.idealEqIio {x: ∀ i,(M i).F} {y:M'.F} (h:StepIci U x y) {R:ℕ} (hx: ∀ i,IntStep (x i) R) (a:ℝ) :
    (U.idlInc fun i => (x i).step a) = y.step a:= by
  rw [stepIff3.1 h]
  refine le_antisymm (le_iInf₂ fun b hb => U.monotoneInc fun i => (x i).anti (le_of_lt hb)) ?_
  have lt:((⌈a⌉ - 1:ℤ):ℝ) < a:= by
    push_cast
    linarith [Int.ceil_lt_add_one a]
  obtain ⟨b,hb,hba⟩:= exists_between lt
  have e: ⌈b⌉ = ⌈a⌉ := Int.ceil_eq_iff.2 ⟨by exact_mod_cast hb,hba.le.trans (Int.le_ceil a)⟩
  refine iInf₂_le_of_le b hba (U.monotoneInc fun i => ?_)
  rw [(hx i).1 b,(hx i).1 a,e]
/-- 逐点得IntStep y R -/
theorem StepIci.mulGeVal {x: ∀ i,(M i).F} {y:M'.F} (h:StepIci U x y) {R:ℕ} (hx: ∀ i,IntStep (x i) R) :
    IntStep y R:= by
  refine ⟨fun a => ?_, ?_, ?_⟩
  · rw [← h.idealEqIio hx, ← h.idealEqIio hx]
    exact congrArg U.idlInc (funext fun i => (hx i).1 a)
  · rw [← h.idealEqIio hx, ← U.idealIncEqTop]
    exact congrArg U.idlInc (funext fun i => (hx i).2.1)
  · rw [← h.idealEqIio hx, ← U.clsEqBot]
    exact congrArg U.idlInc (funext fun i => (hx i).2.2)
section CMProps
variable {k:ℕ} {D: ∀ i,Data (M i) k} {D':Data M' k} (hg: ∀ i,(D i).g = D'.g) (hR: ∀ i,(D i).R = D'.R)
  (hz: ∀ v a,(U.idlInc fun i => ((D i).z v).step a) = (D'.z v).step a)
/-- 化简证idlInc与piSp换序 -/
theorem idealInc28 {J:Type} [Fintype J] (A:J → ∀ i,(M i).Sub Unit) :
    (U.idlInc fun i => piSp fun j => A j i) = piSp fun j => U.idlInc (A j):= by
  simp only [piSp,U.idealInc15]
  exact iInf_congr fun j => U.idealInc6 _ (A j)
include hg hR hz
/-- 将idlInc值化为D'.sections e -/
theorem idealInc26 (e:ℕ):(U.idlInc fun i => (D i).sections e) = D'.sections e:= by
  simp only [Data.sections,hg,hR,U.idealInc15,U.idealInc4,idealInc28,hz]
/-- 化简求U.idlInc的值 -/
theorem idealInc24 (e e':ℕ):(U.idlInc fun i => (D i).generatedSections e e') = D'.generatedSections e e':= by
  simp only [Data.generatedSections,U.idealInc16,U.idealInc4,idealInc26 hg hR hz]
/-- 按定义求U.idlInc的值 -/
theorem idealInc27 (e e':ℕ):(U.idlInc fun i => (D i).saturatedFam e e') = D'.saturatedFam e e':= by
  have key: ∀ i,(D i).saturatedFam e e' = ((D i).generatedSections (min e (2*D'.sumR+1)) (e'+2*D'.sumR)).comap
      (polyMat D'.vanPoly e' (e'+2*D'.sumR)):= fun i => by
    have h₁:(D i).sumR = D'.sumR:= by rw [Data.sumR,hR,Data.sumR]
    have h₂:(D i).vanPoly = D'.vanPoly:= by rw [Data.vanPoly,hg,hR,Data.vanPoly]
    rw [Data.saturatedFam,h₂,h₁]
  simp only [key,U.idealInc6,idealInc24 hg hR hz]
  rfl
/-- 把U.idlInc化为阶梯值 -/
theorem idealEqStep [Infinite K] {p:K × K} (hp:p ≠ 0) (a:ℝ) :
    (U.idlInc fun i => ((D i).saturatedFil.fiber p).step a) = (D'.saturatedFil.fiber p).step a:= by
  have idx: ∀ i,(D i).sectionAt a = D'.sectionAt a:= fun i => by rw [Data.sectionAt,Data.sumR,hR,Data.sectionAt,Data.sumR]
  simp only [Data.stepE4,idx,Data.isSaturatedE _ _ hp,U.idealInc4,idealInc27 hg hR hz]
end CMProps
end APF.BinFm
end
end

/- P.M20230 -/
section
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo.DiracFin
open BinFm SMS FMS
variable {K:Type} [Field K] {ι μ κ:Type} [Fintype ι] [Fintype μ] [Fintype κ]
/-- 以矩阵作用表示T -/
theorem mulEqSm2 {W:Type} [AddCommGroup W] [Module K W] (T:Submodule K (μ → W))
    (hT: ∀ f:Module.End K W, ∀ x ∈ T,(fun i => f (x i)) ∈ T) :
    ∃ (r:ℕ) (t:Matrix μ (Fin r) K) (s:Matrix (Fin r) μ K),s*t = 1 ∧ T = Submodule.map (arAct W t) ⊤ := by
  classical
  let B:Submodule K (μ → K) :=
    { carrier:= {b | ∀ w:W,(fun i => b i • w) ∈ T},add_mem':= fun ha hb w => by simp only [Pi.add_apply,add_smul]; exact T.add_mem (ha w) (hb w)
      zero_mem':= fun w => by simp only [Pi.zero_apply,zero_smul]; exact T.zero_mem
      smul_mem':= fun c _ hb w => by simp only [Pi.smul_apply,smul_assoc]; exact T.smul_mem c (hb w) }
  obtain ⟨g,hg⟩:= B.subtype.exists_leftInverse_of_injective B.ker_subtype
  let e:= (Module.finBasis K B).equivFun
  let t:= LinearMap.toMatrix' (B.subtype ∘ₗ e.symm.toLinearMap)
  let s:= LinearMap.toMatrix' (e.toLinearMap ∘ₗ g)
  have left: ∀ b:B,g b = b:= fun b => LinearMap.congr_fun hg b
  have fix: ∀ b ∈ B,(t*s).mulVec b = b:= fun b hb => by
    simp [t,s, ← Matrix.mulVec_mulVec,LinearMap.toMatrix'_mulVec,left ⟨b,hb⟩]
  refine ⟨_,t,s, ?_,le_antisymm (fun x hx => ?_) ?_⟩
  · rw [← LinearMap.toMatrix'_comp, ← LinearMap.toMatrix'_id]
    exact congrArg _ (LinearMap.ext fun c => by simp [left])
  · refine ⟨arAct W s x,trivial,funext fun i => ?_⟩
    rw [arAct4, ← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff K]
    intro φ
    have:= congrFun (fix (fun i => φ (x i)) fun w => hT (φ.smulRight w) x hx) i
    simpa [arEqSum,sub_eq_zero,Matrix.mulVec,dotProduct] using this
  · rintro _ ⟨y, -, rfl⟩
    rw [show arAct W t y = ∑ ρ,fun i => t i ρ • y ρ from funext fun i => by simp [arEqSum,Finset.sum_apply]]
    exact T.sum_mem fun ρ _ => (e.symm (Pi.single ρ 1)).2 (y ρ)
/-- 属于(S.rectProd T).1的判据 -/
theorem iffSwap {M:SMS.{0} K} {S:M.Sub ι} {T:M.Sub μ} {x:ι × μ → M.W} :
    x ∈ (S.rectProd T).1 ↔ (∀ k,(fun i => x (i,k)) ∈ S.1) ∧ ∀ i,(fun k => x (i,k)) ∈ T.1:= by
  refine and_congr Sub.smsIff (Sub.sysActIff.trans ?_)
  rw [arAct10 Prod.swap _ (fun k => by simp) fun k i h => ite_eq_right fun e => h (by simp [e])]
  exact Sub.smsIff
variable {M:FMS.{0} K} {ρ:Type} [Fintype ρ]
open Classical in
/-- 按条件分段定义mat679 -/
def mat679 (ι:Type) (t:Matrix (μ × κ) ρ K):Matrix ((ι × μ) × κ) (ι × ρ) K :=
  fun p q => if q.1 = p.1.1 then t (p.1.2,p.2) q.2 else 0
omit [Fintype μ] [Fintype κ] in
/-- 逐点证fun与arAct换序 -/
theorem arAct131 (t:Matrix (μ × κ) ρ K) (z:ι × ρ → M.W) (i:ι) :
    (fun q:μ × κ => arAct M.W (mat679 ι t) z ((i,q.1),q.2)) = arAct M.W t fun j => z (i,j):= by
  classical
  funext q
  simp [arEqSum,mat679,Fintype.sum_prod_type,Finset.sum_ite_irrel]
omit [Fintype ι] in
/-- 逐点证和式属于A.1 -/
theorem arActMem {A:M.Sub ι} (c:ρ → K) {z:ι → ρ → M.W} (hz: ∀ j,(fun i => z i j) ∈ A.1) :
    (fun i => ∑ j,c j • z i j) ∈ A.1:= by
  rw [show (fun i => ∑ j,c j • z i j) = ∑ j,c j • fun i => z i j from funext fun i => by simp [Finset.sum_apply]]
  exact A.1.sum_mem fun j _ => A.1.smul_mem _ (hz j)
variable [DecidableEq ρ] {t:Matrix (μ × κ) ρ K} {s:Matrix ρ (μ × κ) K}
/-- 逐点，把flat化为映射 -/
theorem flatEqSub2 (h:s*t = 1) (A:M.Sub ι) {T:(M.toSMS.exSubalgAlgIndep κ).Sub μ} (hT:flat T = Sub.map t ⊤) :
    flat ((sub116 κ A).rectProd T) = (Sub.pi fun _:ρ => A).map (mat679 ι t):= by
  have row: ∀ y:μ → κ → M.W,y ∈ T.1 ↔ ∃ z,arAct M.W t z = fun q => y q.1 q.2:= fun y => by
    rw [← flat.symm_apply_apply T,flatIff,hT]
    exact ⟨fun ⟨z,_,e⟩ => ⟨z,e⟩,fun ⟨z,e⟩ => ⟨z,trivial,e⟩⟩
  refine Sub.ext fun x => flatIffElim.trans (iffSwap.trans ⟨fun ⟨col,mvPIffEval⟩ => ?_, ?_⟩)
  · refine ⟨fun q => arAct M.W s (fun m => x ((q.1,m.1),m.2)) q.2,Sub.smsIff.2 fun j => ?_,funext fun q => ?_⟩
    · exact arActMem (s j) fun m => iffFlatIffSub.1 (col m.1) m.2
    · obtain ⟨z,hz⟩:= (row _).1 (mvPIffEval q.1.1)
      refine (congrFun (arAct131 t _ q.1.1) (q.1.2,q.2)).trans ?_
      change arAct M.W t (arAct M.W s fun m => x ((q.1.1,m.1),m.2)) _ = _
      rw [← hz,arAct4 s,h,arEqEval,hz]
  · rintro ⟨z,hz,rfl⟩
    refine ⟨fun m => iffFlatIffSub.2 fun k => ?_,fun i => (row _).2 ⟨_,(arAct131 t z i).symm⟩⟩
    rw [show (fun i => arAct M.W (mat679 ι t) z ((i,m),k)) = fun i => ∑ j,t (m,k) j • z (i,j) from
      funext fun i => congrFun (arAct131 t z i) (m,k)]
    exact arActMem _ (Sub.smsIff.1 hz)
/-- 将rank化为积 -/
theorem subProdSubms3 (ρ:Type) [Fintype ρ] (A:M.Sub ι) :
    rank (M:= M) (Sub.pi fun _:ρ => A) = Fintype.card ρ*rank A:= by
  simp [smsEqSum]
/-- 改写证映射保持秩 -/
theorem sms12 (t:Matrix μ ι K) (h: ∀ x,arAct M.W t x = 0 → x = 0) (A:M.Sub ι) :
    rank (M:= M) (A.map t) = rank A:= by
  have ker:A ⊓ Sub.comap t ⊥ = ⊥ := bot_unique fun x hx => h x hx.2
  rw [rankMapKer t A,ker,FMS.rank_bot,add_zero]
/-- 逐点，将rank化为积 -/
theorem flatSingleE (h:s*t = 1) (A:M.Sub ι) {T:(M.toSMS.exSubalgAlgIndep κ).Sub μ} (hT:flat T = Sub.map t ⊤) :
    rank (M:= M) (flat ((sub116 κ A).rectProd T)) = Fintype.card ρ*rank A:= by
  rw [flatEqSub2 h A hT,sms12,subProdSubms3]
  refine fun z hz => funext fun q => ?_
  have e:arAct M.W t (fun j => z (q.1,j)) = 0:= by rw [← arAct131,hz]; rfl
  have:= congrArg (arAct M.W s) e
  rw [arAct4,h,arEqEval,map_zero] at this
  exact congrFun this q.2
/-- 将rank的顶元值化为card -/
theorem subCard3 (h:s*t = 1):rank (M:= M) (Sub.map t ⊤) = Fintype.card ρ*M.mass:= by
  rw [sms12,rankmass]
  intro x hx
  rw [← arEqEval (R:= K) x, ← h,arActE,hx,map_zero]
/-- 用tendstoNe定义finsuppEqAdd -/
def finsuppEqAdd (M:FMS.{0} K):FMS.{0} K:= (M.exSubalgAlgIndep (Fin 2)).tendstoNe (1/2) (by norm_num)
/-- 环化简，将rank化为商 -/
theorem flat5 (A:(M.toSMS.exSubalgAlgIndep (Fin 2)).Sub ι):rank (M:= finsuppEqAdd M) A = rank (M:= M) (flat A)/2:= by
  refine (tendstoNeReal (M.exSubalgAlgIndep (Fin 2)) _ _ A).trans ?_
  rw [flatRel]
  push_cast
  ring
/-- 取值为appFun M.toSMS (Fin 2) -/
def zMod33 (M:FMS.{0} K):M.toSMS.Hom (finsuppEqAdd M).toSMS:= appFun M.toSMS (Fin 2)
/-- 化简证作用保持秩 -/
theorem zModApp (A:M.Sub ι):rank (M:= finsuppEqAdd M) ((zMod33 M).app ι A) = rank A:= by
  refine (flat5 (sub116 (Fin 2) A)).trans ?_
  rw [flatEqSub,subProdSubms3]
  simp
/-- 构造APF.BinFm.Indep所需见证 -/
theorem indepRange (hM:M.mass = 1) {𝒰:Set ((finsuppEqAdd M).Sub Unit)}
    (h: ∀ f:Module.End K M.W, ∀ U ∈ 𝒰,U.DerMid (f.compLeft (Fin 2))) :
    APF.BinFm.Indep (M:= finsuppEqAdd M) (Set.range ((zMod33 M).app Unit)) 𝒰:= by
  intro ι μ _ _ S T hS hT
  obtain ⟨A, -, rfl⟩:= smsEqB (𝒰:= Set.range ((zMod33 M).app Unit)) (𝒱:= Set.univ) (zMod33 M) (fun U hU => hU.imp fun _ e => ⟨trivial,e⟩) hS
  obtain ⟨r,t,s,hst,e⟩:= mulEqSm2 (flat (M:= M.toSMS) (κ:= Fin 2) T).1
    fun f x hx => hT.midNumbers (h f) _ hx
  have e':flat (M:= M.toSMS) (κ:= Fin 2) T = Sub.map t ⊤ := Subtype.ext e
  rw [zModApp,flat5 T,e',subCard3 hst,hM]
  refine (flat5 ((sub116 (Fin 2) A).rectProd T)).trans ?_
  rw [flatSingleE hst A e']
  ring
end APF.ResGeo.DiracFin
end
end

/- P.M67832 -/
section
open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA CAT0 BinFm
section BinFm
variable {K:Type} [Field K] (M:FMS.{0} K)
/-- 取OneCoordSub为M.Sub Unit -/
abbrev OneCoordSub:= M.Sub Unit
/-- 取OneFil为L2F (OneCoordSub M) -/
abbrev OneFil:= L2F (OneCoordSub M)
variable {M}
/-- 用外延性证函数两两性质 -/
theorem pairwiseNeFin (N:Finset (OnePoint K)):Pairwise fun v w:Fin N.card =>
    toZeroMat (N.equivFin.symm v).1 0 0*toZeroMat (N.equivFin.symm w).1 0 1 ≠
      toZeroMat (N.equivFin.symm v).1 0 1*toZeroMat (N.equivFin.symm w).1 0 0:= by
  have key: ∀ a b:OnePoint K,a ≠ b → toZeroMat a 0 0*toZeroMat b 0 1 ≠ toZeroMat a 0 1*toZeroMat b 0 0:= by
    intro a b h
    cases a <;> cases b <;> simp_all [toZeroMat,eq_comm]
  exact fun v w hvw => key _ _ fun h => hvw (N.equivFin.symm.injective (Subtype.ext h))
/-- 由v和v构造dPoints -/
def dPoints (N:Finset (OnePoint K)) (z:OnePoint K → OneFil M) (R:ℕ):Data M N.card where
  g v:= toZeroMat (N.equivFin.symm v).1
  det v:= by rw [matEqOne2]; exact one_ne_zero
  pairwise_point_ne:= pairwiseNeFin N
  z v:= roundedTruncation R (z (N.equivFin.symm v).1)
  R _:= R
  int _:= rangeStep R _
variable [Infinite K]
/-- 用saturatedFil定义onePtD -/
def onePtD (N:Finset (OnePoint K)) (z:OnePoint K → OneFil M) (R:ℕ) (s:OnePoint K):OneFil M :=
  (dPoints N z R).saturatedFil.fiber (homCoords s)
open Classical in
/-- 由dPoints构造frobD -/
def frobD (Λ:Frobenius K) (N:Finset (OnePoint K)) (z:OnePoint K → OneFil M) (f:ℕ):Data M (N.image (Λ.down f)).card :=
  dPoints (N.image (Λ.down f)) (fun v => Λ.Q f • z (Λ.up f v)) (f*Λ.q^f)
/-- 用数乘定义frobFiber -/
def frobFiber (Λ:Frobenius K) (N:Finset (OnePoint K)) (z:OnePoint K → OneFil M) (s:OnePoint K) (f:ℕ):OneFil M :=
  (Λ.Q f)⁻¹ • (frobD Λ N z f).saturatedFil.fiber (homCoords (Λ.down f s))
variable (p:ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
/-- 用down定义pNeDeg -/
abbrev pNeDeg (e:ℕ):OnePoint K → OnePoint K:= (Frobenius.ofPerfectRing K p).down e
/-- 由haveI构造frobLim -/
def frobLim (N:Finset (OnePoint K)) (z:OnePoint K → OneFil M) (s:OnePoint K):OneFil M :=
  haveI:Nonempty (OneFil M):= ⟨0⟩
  limUnder atTop (frobFiber (Frobenius.ofPerfectRing K p) N z s)
omit [Infinite K] [CharP K p] [PerfectRing K p] in
/-- 点与超平面中映射为单射 -/
theorem injOnePt2 [Algebra (ZMod p) K] :
    Function.Injective (OnePoint.map (algebraMap (ZMod p) K)) :=
  Option.map_injective (algebraMap (ZMod p) K).injective
/-- 组合OnePoint数据得到ptEmb -/
def ptEmb [Algebra (ZMod p) K]:OnePoint (ZMod p) ↪ OnePoint K:= ⟨OnePoint.map (algebraMap _ _),injOnePt2 p⟩
end BinFm
end APF.ResGeo
end
end

/- P.M65294 -/
section
open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo.PerfectInf2
open RMA CAT0 BinFm
variable {K:Type} [Field K] {M:FMS.{0} K} {k k':ℕ}
/-- 分情形证明mulNe5 -/
theorem mulNe5 {v w:OnePoint K} (h:v ≠ w) :
    toZeroMat v 0 0*toZeroMat w 0 1 ≠ toZeroMat v 0 1*toZeroMat w 0 0:= by
  cases v <;> cases w <;> simp_all [toZeroMat,eq_comm]
/-- 由v和v构造exMvPIdeal -/
def exMvPIdeal (nd:Fin k ↪ OnePoint K) (y:Fin k → OneFil M) (R:ℕ):Data M k where
  g v:= toZeroMat (nd v)
  det v:= by rw [matEqOne2]; exact one_ne_zero
  pairwise_point_ne _ _ h:= mulNe5 (nd.injective.ne h)
  z v:= roundedTruncation R (y v)
  R _:= R
  int _:= rangeStep R _
/-- 按定义证degNeEval为零 -/
theorem valEqZero181 (nd:Fin k ↪ OnePoint K) (y:Fin k → OneFil M) (R:ℕ) (v:Fin k) :
    (exMvPIdeal nd y R).degNeEval v (homCoords (nd v)) = 0:= (matIff5 _ _).2 rfl
/-- 选取c使g' 0=c•g 0 -/
theorem exCrossNeOrEq {g g':Matrix (Fin 2) (Fin 2) K} (hg:g.det ≠ 0) {p:K × K} (hp:p ≠ 0)
    (h:g 0 0*p.1+g 0 1*p.2 = 0) (h':g' 0 0*p.1+g' 0 1*p.2 = 0): ∃ c:K,g' 0 = c • g 0:= by
  have cross:g 0 0*g' 0 1 = g 0 1*g' 0 0:= by
    rcases ne_or_eq p.1 0 with h₁ | h₁
    · exact mul_right_cancel₀ h₁ (by linear_combination g' 0 1*h-g 0 1*h')
    · have h₂:p.2 ≠ 0:= fun h₂ => hp (Prod.ext h₁ h₂)
      exact mul_right_cancel₀ h₂ (by linear_combination g 0 0*h'-g' 0 0*h)
  rw [Matrix.det_fin_two] at hg
  rcases ne_or_eq (g 0 0) 0 with h₀ | h₀
  · refine ⟨g' 0 0/g 0 0,funext fun i => ?_⟩
    fin_cases i
    · simp [h₀]
    · simp only [Fin.mk_one,Pi.smul_apply,smul_eq_mul]
      field_simp
      linear_combination cross
  · have h₁:g 0 1 ≠ 0:= fun h₁ => hg (by simp [h₀,h₁])
    refine ⟨g' 0 1/g 0 1,funext fun i => ?_⟩
    fin_cases i
    · simp only [Fin.zero_eta,Pi.smul_apply,smul_eq_mul]
      field_simp
      linear_combination -cross
    · simp [h₁]
/-- 反证证nd为单射 -/
theorem inj27 (D:Data M k) {nd:Fin k → OnePoint K} (hg: ∀ v,D.degNeEval v (homCoords (nd v)) = 0) :
    Function.Injective nd:= fun v w e => by
  by_contra hNeA
  obtain ⟨c,hc⟩:= exCrossNeOrEq (g':= D.g w) (D.det v) (valNeZero4 (nd v)) (hg v) (e ▸ hg w)
  refine D.pairwise_point_ne hNeA ?_
  simp only [hc,Pi.smul_apply,smul_eq_mul]
  ring
/-- 由单调性证明zIdEqZero -/
theorem zIdEqZero (R:ℕ):roundedTruncation R (0:M.F) = 0:= (IntStep.aevalIff.mono R.zero_le).zId
/-- 核验点与超平面中的R -/
theorem zIdBd (R:ℕ) {x y:M.F} (h:x ≤ y):roundedTruncation R x ≤ roundedTruncation R y :=
  fun _ => L2F.exactsLeRflLe3 _ h _
/-- mapF与roundedTruncation换序 -/
theorem appCone {M':FMS.{0} K} (φ:M.toSMS.Hom M'.toSMS)
    (hφ: ∀ A:M.Sub Unit,FMS.rank (M:= M') (φ.app Unit A) = FMS.rank A) (R:ℕ) (x:M.F) :
    FMS.mapF φ hφ (roundedTruncation R x) = roundedTruncation R (FMS.mapF φ hφ x):= by
  rw [roundedTruncation,roundedTruncation, ← FMS.cone6]
  rfl
variable [Infinite K]
/-- 由natAbs4推得detHgEq -/
theorem detHgEq (D:Data M k) (D':Data M k') (e:Fin k ↪ Fin k') {nd:Fin k → OnePoint K}
    (hg: ∀ v,D.degNeEval v (homCoords (nd v)) = 0) (hg': ∀ v,D'.degNeEval (e v) (homCoords (nd v)) = 0) (hz: ∀ v,D'.z (e v) = D.z v)
    (h0: ∀ w ∉ Set.range e,D'.z w = 0) (p:K × K) {c:K} (hc:c ≠ 0):D'.saturatedFil.fiber (c • p) = D.saturatedFil.fiber p:= by
  simpa using natAbs4 D D' e 0 (fun v => exCrossNeOrEq (D.det v) (valNeZero4 _) (hg v) (hg' v))
    (fun v => by simp [hz]) h0 p c hc
/-- 用saturatedFil定义dualNum5 -/
def dualNum5 (nd:Fin k ↪ OnePoint K) (y:Fin k → OneFil M) (R:ℕ) (s:OnePoint K):OneFil M:= (exMvPIdeal nd y R).saturatedFil.fiber (homCoords s)
variable (nd:Fin k ↪ OnePoint K) (y y':Fin k → OneFil M) (R R':ℕ) (s:OnePoint K)
/-- 化简证核对fiber与dualNum5相等 -/
theorem reflElimEq (D:Data M k) (hg: ∀ v,D.degNeEval v (homCoords (nd v)) = 0) (hz: ∀ v,D.z v = roundedTruncation R (y v)) :
    D.saturatedFil.fiber (homCoords s) = dualNum5 nd y R s:= by
  simpa [dualNum5] using detHgEq (exMvPIdeal nd y R) D (.refl _) (valEqZero181 nd y R) hg hz (fun w hw => (hw ⟨w,rfl⟩).elim)
    (homCoords s) one_ne_zero
/-- 由同余性核对dualNum5的等式 -/
theorem zOneNeZeroEq {aEqZero_2:Fin k' ↪ OnePoint K} {y':Fin k' → OneFil M} (e:Fin k ↪ Fin k') (hn: ∀ v,aEqZero_2 (e v) = nd v)
    (hy: ∀ v,y' (e v) = y v) (h0: ∀ w ∉ Set.range e,y' w = 0):dualNum5 aEqZero_2 y' R s = dualNum5 nd y R s:= by
  simpa [dualNum5] using detHgEq (exMvPIdeal nd y R) (exMvPIdeal aEqZero_2 y' R) e (valEqZero181 nd y R)
    (fun v => hn v ▸ valEqZero181 aEqZero_2 y' R (e v))
    (fun v => congrArg (roundedTruncation R) (hy v)) (fun w hw => (congrArg (roundedTruncation R) (h0 w hw)).trans (zIdEqZero R))
    (homCoords s) one_ne_zero
/-- 逐项相加控制距离 -/
theorem distBd121:dist (dualNum5 nd y R s) (dualNum5 nd y' R' s) ≤ ∑ v,dist (roundedTruncation R (y v)) (roundedTruncation R' (y' v)) :=
  distBd11 (exMvPIdeal nd y R) (exMvPIdeal nd y' R') rfl _ (valNeZero4 s)
/-- 用cPair控制和式 -/
theorem matBd90 (u:OneFil M): ∑ v,cPair (roundedTruncation R (y v)) u ≤ cPair (dualNum5 nd y R s) u :=
  aId (exMvPIdeal nd y R) _ (valNeZero4 s) u
/-- 将mom1展开为求和 -/
theorem zE2:(dualNum5 nd y R s).mom1 = ∑ v,(roundedTruncation R (y v)).mom1:= (exMvPIdeal nd y R).sum3 (valNeZero4 s)
/-- 比较val第1个输入 -/
theorem step38 (s':OnePoint K) (a:ℝ):val ((dualNum5 nd y R s).step a) = val ((dualNum5 nd y R s').step a) :=
  (SatF.tendstoUniqueEq _ (valNeZero4 s)).trans (SatF.tendstoUniqueEq _ (valNeZero4 s')).symm
/-- 比较dualNum5在y和y'处 -/
theorem stepBdLe (h: ∀ v,y v ≤ y' v):dualNum5 nd y R s ≤ dualNum5 nd y' R s:= fun a =>
  SatF.iSupMonoSubmSysLe (stepBd12 (exMvPIdeal nd y R) (exMvPIdeal nd y' R) rfl (fun v => zIdBd R (h v)) a) _
/-- 按定义，把dualNum5化为和式 -/
theorem natAbsE14 (q:Fin k → ℤ) (h: ∀ v,roundedTruncation R' (y' v) = (roundedTruncation R (y v)).shift (q v)) :
    dualNum5 nd y' R' s = (dualNum5 nd y R s).shift (∑ v,q v:ℤ):= by
  simpa [dualNum5] using natAbs4 (exMvPIdeal nd y R) (exMvPIdeal nd y' R') (.refl _) q (fun v => ⟨1,(one_smul _ _).symm⟩) h
    (fun w hw => (hw ⟨w,rfl⟩).elim) (homCoords s) 1 one_ne_zero
/-- 按定义证dualNum5与mapF换序 -/
theorem appCone4 {M':FMS.{0} K} (φ:M.toSMS.Hom M'.toSMS)
    (hφ: ∀ A:M.Sub Unit,FMS.rank (M:= M') (φ.app Unit A) = FMS.rank A) :
    dualNum5 nd (fun v => FMS.mapF φ hφ (y v)) R s = FMS.mapF φ hφ (dualNum5 nd y R s) :=
  appD φ hφ (exMvPIdeal nd y R) (exMvPIdeal nd _ R) rfl (fun v => (appCone φ hφ R (y v)).symm) _
/-- 把dualNum5化为APF.RMA.box -/
theorem zE3 (nd:Fin 2 ↪ OnePoint K) (y:Fin 2 → OneFil M) :
    dualNum5 nd y R s = (APF.RMA.box (roundedTruncation R (y 0)) (roundedTruncation R (y 1))):= sumTwoEq (exMvPIdeal nd y R) _ (valNeZero4 s)
/-- 核验点与超平面中的nd -/
theorem zId4 (nd:Fin 1 ↪ OnePoint K) (y:Fin 1 → OneFil M):dualNum5 nd y R s = roundedTruncation R (y 0) :=
  sumOneEq (exMvPIdeal nd y R) _ (valNeZero4 s)
/-- 推出dualNum5 nd y R s=0 -/
theorem dualEqZero (nd:Fin 0 ↪ OnePoint K) (y:Fin 0 → OneFil M):dualNum5 nd y R s = 0 :=
  valEqZero127 (exMvPIdeal nd y R) _ (valNeZero4 s)
omit [Infinite K] in
/-- 用积定义move -/
def move (D:Data M k) (γ:GL (Fin 2) K):Data M k where
  g v:= D.g v*γ
  det v:= by rw [Matrix.det_mul]; exact mul_ne_zero (D.det v) γ.det_ne_zero
  pairwise_point_ne v w h e:= by
    have hγ:= γ.det_ne_zero
    rw [Matrix.det_fin_two] at hγ
    simp only [Matrix.mul_apply,Fin.sum_univ_two] at e
    exact D.pairwise_point_ne h (mul_right_cancel₀ hγ (by linear_combination e))
  z:= D.z
  R:= D.R
  int:= D.int
/-- 线性组合核对dualNum5的等式 -/
theorem moveAddEq [DecidableEq K] (γ:GL (Fin 2) K) {aEqZero_2:Fin k ↪ OnePoint K} (h: ∀ v,aEqZero_2 v = γ • nd v) :
    dualNum5 aEqZero_2 y R (γ • s) = dualNum5 nd y R s:= by
  rw [← reflElimEq nd y R s (move (exMvPIdeal aEqZero_2 y R) γ) (fun v => ?_) fun _ => rfl,
    add63 (exMvPIdeal aEqZero_2 y R) (move (exMvPIdeal aEqZero_2 y R) γ) γ γ.det_ne_zero (fun _ => rfl) rfl]
  · obtain ⟨c,hc,e⟩:= depIdEq γ s
    rw [e]
    exact (detHgEq _ _ (.refl _) (valEqZero181 aEqZero_2 y R) (valEqZero181 aEqZero_2 y R) (fun _ => rfl)
      (fun w hw => (hw ⟨w,rfl⟩).elim) _ hc).symm
  · obtain ⟨c, -, e⟩:= depIdEq γ (nd v)
    have h₀:= valEqZero181 aEqZero_2 y R v
    have h₁:= congrArg Prod.fst e
    have h₂:= congrArg Prod.snd e
    rw [← h] at h₁ h₂
    simp only [Data.degNeEval,move,Matrix.mul_apply,Fin.sum_univ_two,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
      at h₀ h₁ h₂ ⊢
    linear_combination (exMvPIdeal aEqZero_2 y R).g v 0 0*h₁+(exMvPIdeal aEqZero_2 y R).g v 0 1*h₂+c*h₀
variable (p:ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
omit [Infinite K] in
/-- 把up化为幂 -/
theorem valEqOnePt (e:ℕ) (a:K):(Frobenius.ofPerfectRing K p).up e (a:OnePoint K) = (a^p^e:K) :=
  congrArg _ (iterate_frobenius p e a)
/-- 分类，将dualNum5化为数乘 -/
theorem valBd21 (e:ℕ) {aEqZero_2:Fin k ↪ OnePoint K} (h: ∀ v,nd v = (Frobenius.ofPerfectRing K p).up e (aEqZero_2 v))
    (hz: ∀ v,roundedTruncation R' (y' v) = (p:ℝ≥0)^e • roundedTruncation R (y v)) :
    dualNum5 aEqZero_2 y' R' s = (p:ℝ≥0)^e • dualNum5 nd y R ((Frobenius.ofPerfectRing K p).up e s):= by
  have ne:(0:K)^p^e = 0:= zero_pow (pow_ne_zero _ (Fact.out:p.Prime).ne_zero)
  have hptAux:homCoords ((Frobenius.ofPerfectRing K p).up e s) = ((homCoords s).1^p^e,(homCoords s).2^p^e):= by
    cases s with
    | infty => simp [homCoords,Frobenius.up,ne]
    | coe a => simp [valEqOnePt,homCoords]
  rw [dualNum5,dualNum5,hptAux]
  refine valBd3 p e (exMvPIdeal nd y R) (exMvPIdeal aEqZero_2 y' R') _ (valNeZero4 s) (fun v a => ?_) hz
  simp only [exMvPIdeal,h]
  cases aEqZero_2 v with
  | infty => fin_cases a <;> simp [toZeroMat,Frobenius.up,ne]
  | coe b => fin_cases a <;> simp [valEqOnePt,toZeroMat, ← iterateFrobenius_def]
end APF.ResGeo.PerfectInf2
end
end

/- P.M02811 -/
section
open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo.PerfectInf2
open RMA CAT0 BinFm
variable {K:Type} [Field K] {M:FMS.{0} K} {k:ℕ}
section OneMod
variable (Λ:Frobenius K)
/-- 阶梯滤过中Λ.Q f非零 -/
theorem valNeZero77 (f:ℕ):Λ.Q f ≠ 0:= (Λ.starPos f).ne'
/-- 用幂律得Λ.Q (f+e)=Λ.Q e*Λ.Q f -/
theorem addEqMul16 (f e:ℕ):Λ.Q (f+e) = Λ.Q e*Λ.Q f:= by simp [Frobenius.Q,pow_add,mul_comm]
/-- 改写得Λ.Q f•(Λ.Q f)⁻¹•x=x -/
theorem xE91 (f:ℕ) (x:OneFil M):Λ.Q f • (Λ.Q f)⁻¹ • x = x:= by
  rw [← mul_smul,mul_inv_cancel₀ (valNeZero77 Λ f),one_smul]
/-- 改写得(Λ.Q f)⁻¹•Λ.Q f•x=x -/
theorem xE67 (f:ℕ) (x:OneFil M):(Λ.Q f)⁻¹ • Λ.Q f • x = x:= by
  rw [← mul_smul,inv_mul_cancel₀ (valNeZero77 Λ f),one_smul]
/-- 把down的加法改为迭代 -/
theorem add219 (f e:ℕ) (s:OnePoint K):Λ.down (f+e) s = Λ.down f (Λ.down e s):= by
  cases s with
  | infty => rfl
  | coe a => exact congrArg _ (Function.iterate_add_apply _ f e a)
/-- 将up值化为Λ.down f s -/
theorem add533 (f e:ℕ) (s:OnePoint K):Λ.up e (Λ.down (f+e) s) = Λ.down f s:= by
  rw [add_comm,add219,Λ.sId5]
/-- 以Λ.down f为首项构造onePt14 -/
def onePt14 (f:ℕ):OnePoint K ↪ OnePoint K:= ⟨Λ.down f,Function.LeftInverse.injective (Λ.sId5 f)⟩
/-- 用数乘定义lab -/
def lab (f:ℕ) (x:OneFil M):OneFil M:= (Λ.Q f)⁻¹ • roundedTruncation (f*Λ.q^f) (Λ.Q f • x)
/-- 要求IntStep (Λ.Q f•w v) R -/
def TendstoSum (f:ℕ) (w:Fin k → OneFil M) (R:ℕ):Prop:= ∀ v,IntStep (Λ.Q f • w v) R
/-- 用rangeStep推出TendstoSum -/
theorem labGt4 (f:ℕ) (y:Fin k → OneFil M):TendstoSum Λ f (fun v => lab Λ f (y v)) (f*Λ.q^f):= fun v => by
  simp only [lab,xE91]
  exact rangeStep _ _
variable {Λ} in
/-- 改写传递TendstoSum条件 -/
theorem TendstoSum.lift {f R:ℕ} {w:Fin k → OneFil M} (h:TendstoSum Λ f w R) (e:ℕ):TendstoSum Λ (f+e) w (Λ.q^e*R) :=
  fun v => by
    rw [addEqMul16,mul_smul]
    exact (h v).smul _
/-- 由截断误差控制距离 -/
theorem distBd122 (f:ℕ) (x:OneFil M):dist x (lab Λ f x) ≤ √M.mass/Λ.Q f+dist x (x.truncate f):= by
  have clip:(Λ.Q f • x).truncate (f*Λ.q^f:ℕ) = Λ.Q f • x.truncate f:= by
    rw [← L2F.mul66 (valNeZero77 Λ f),Nat.cast_mul,mul_comm]
    rfl
  have round:dist (x.truncate f) (lab Λ f x) ≤ √M.mass/Λ.Q f:= by
    rw [← xE67 Λ f (x.truncate f),lab,RMA.distE,roundedTruncation,clip,NNReal.coe_inv,div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left ((L2F.distLeMul one_pos _).trans_eq (one_mul _)) (by positivity)
  linarith [dist_triangle x (x.truncate f) (lab Λ f x)]
variable [Infinite K]
/-- 用数乘定义exNumRk -/
def exNumRk (f:ℕ) (nd:Fin k ↪ OnePoint K) (w:Fin k → OneFil M) (R:ℕ) (s:OnePoint K):OneFil M :=
  (Λ.Q f)⁻¹ • dualNum5 (nd.trans (onePt14 Λ f)) (fun v => Λ.Q f • w v) R (Λ.down f s)
/-- 由exNumRk构造tendstoSum -/
def tendstoSum (nd:Fin k ↪ OnePoint K) (y:Fin k → OneFil M) (s:OnePoint K) (f:ℕ):OneFil M :=
  exNumRk Λ f nd y (f*Λ.q^f) s
/-- 把tendstoSum化为exNumRk -/
theorem lab18 (nd:Fin k ↪ OnePoint K) (y:Fin k → OneFil M) (s:OnePoint K) (f:ℕ) :
    tendstoSum Λ nd y s f = exNumRk Λ f nd (fun v => lab Λ f (y v)) (f*Λ.q^f) s:= by
  rw [tendstoSum,exNumRk,exNumRk,dualNum5,reflElimEq _ _ _ _ _ (valEqZero181 _ _ _) fun v => ?_]
  rw [lab,xE91,(rangeStep _ _).zId]
  rfl
variable {Λ} in
/-- 逐项相加控制距离 -/
theorem distBd221 {f R R':ℕ} {w w':Fin k → OneFil M} (h:TendstoSum Λ f w R) (h':TendstoSum Λ f w' R')
    (nd:Fin k ↪ OnePoint K) (s:OnePoint K) :
    dist (exNumRk Λ f nd w R s) (exNumRk Λ f nd w' R' s) ≤ ∑ v,dist (w v) (w' v):= by
  rw [exNumRk,exNumRk,RMA.distE]
  refine (mul_le_mul_of_nonneg_left (distBd121 ..) (by positivity)).trans_eq ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [(h v).zId,(h' v).zId, ← RMA.distE,xE67,xE67]
end OneMod
variable [Infinite K] (p:ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
omit [Infinite K] in
/-- 把Q化为幂 -/
theorem pow74 (f:ℕ):(Frobenius.ofPerfectRing K p).Q f = (p:ℝ≥0)^f:= Nat.cast_pow p f
omit [Infinite K] in
/-- 由pow74推得tendstoGtTop46 -/
theorem tendstoGtTop46:Tendsto (fun f => ((Frobenius.ofPerfectRing K p).Q f:ℝ)) atTop atTop:= by
  simpa only [pow74,NNReal.coe_pow,NNReal.coe_natCast] using
    tendsto_pow_atTop_atTop_of_one_lt (Nat.one_lt_cast.2 (Fact.out:p.Prime).one_lt)
omit [Infinite K] in
/-- 化简证明tendstoGtLab -/
theorem tendstoGtLab (x:OneFil M):Tendsto (fun f => lab (Frobenius.ofPerfectRing K p) f x) atTop (𝓝 x):= by
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
    (fun f => (dist_comm _ _).trans_le (distBd122 (Frobenius.ofPerfectRing K p) f x)) ?_)
  simpa using ((tendstoGtTop46 (K:= K) p).const_div_atTop √M.mass).add (L2F.tendstoGtDist2 x)
variable (nd:Fin k ↪ OnePoint K) (y y':Fin k → OneFil M) (s:OnePoint K)
variable {p}
/-- 改写核对exNumRk的等式 -/
theorem pow120 {f R:ℕ} {w:Fin k → OneFil M} (h:TendstoSum (Frobenius.ofPerfectRing K p) f w R) (e:ℕ) :
    exNumRk (Frobenius.ofPerfectRing K p) (f+e) nd w (p^e*R) s = exNumRk (Frobenius.ofPerfectRing K p) f nd w R s:= by
  rw [exNumRk,exNumRk,valBd21 (nd.trans (onePt14 (Frobenius.ofPerfectRing K p) f)) (fun v => (Frobenius.ofPerfectRing K p).Q f • w v) _ R _ _ p e
    (aEqZero_2:= nd.trans (onePt14 (Frobenius.ofPerfectRing K p) (f+e))) (fun v => (add533 (Frobenius.ofPerfectRing K p) f e _).symm) fun v => ?_,add533,
    ← pow74 (K:= K),addEqMul16,mul_inv_rev,mul_smul,xE67]
  rw [(h v).zId, ← pow74 (K:= K), ← mul_smul, ← addEqMul16]
  exact (h.lift e v).zId
/-- 逐项相加控制距离 -/
theorem distBd205 {f f' R R':ℕ} {w w':Fin k → OneFil M} (h:TendstoSum (Frobenius.ofPerfectRing K p) f w R) (h':TendstoSum (Frobenius.ofPerfectRing K p) f' w' R') :
    dist (exNumRk (Frobenius.ofPerfectRing K p) f nd w R s) (exNumRk (Frobenius.ofPerfectRing K p) f' nd w' R' s) ≤ ∑ v,dist (w v) (w' v):= by
  rw [← pow120 nd s h f', ← pow120 nd s h' f,add_comm f' f]
  exact distBd221 (h.lift f') (add_comm f' f ▸ h'.lift f) nd s
/-- 逐项相加控制距离 -/
theorem distBd189 (f f':ℕ) :
    dist (tendstoSum (Frobenius.ofPerfectRing K p) nd y s f) (tendstoSum (Frobenius.ofPerfectRing K p) nd y' s f') ≤ ∑ v,dist (lab (Frobenius.ofPerfectRing K p) f (y v)) (lab (Frobenius.ofPerfectRing K p) f' (y' v)):= by
  rw [lab18,lab18]
  exact distBd205 nd s (labGt4 (Frobenius.ofPerfectRing K p) f y) (labGt4 (Frobenius.ofPerfectRing K p) f' y')
/-- 化简验证CauchySeq -/
theorem cauchySeq5:CauchySeq (tendstoSum (Frobenius.ofPerfectRing K p) nd y s):= by
  refine cauchySeq_iff_tendsto_dist_atTop_0.2
    (squeeze_zero (fun _ => dist_nonneg) (fun n => distBd189 nd y y s n.1 n.2) ?_)
  rw [← prod_atTop_atTop_eq]
  simpa using tendsto_finsetSum Finset.univ fun v _ =>
    ((tendstoGtLab p (y v)).comp tendsto_fst).dist ((tendstoGtLab p (y v)).comp tendsto_snd)
variable (p) in
/-- 由haveI构造haveUnder2 -/
def haveUnder2:OneFil M :=
  haveI:Nonempty (OneFil M):= ⟨0⟩
  limUnder atTop (tendstoSum (Frobenius.ofPerfectRing K p) nd y s)
variable (p) in
/-- (tendstoSum的收敛性 -/
theorem tendstoTop7:Tendsto (tendstoSum (Frobenius.ofPerfectRing K p) nd y s) atTop (𝓝 (haveUnder2 p nd y s)) :=
  haveI:= L2F.completeSpace (L:= OneCoordSub M)
  (cauchySeq5 nd y s).tendsto_limUnder
/-- 逐项相加控制距离 -/
theorem distBd231 {f R:ℕ} {w:Fin k → OneFil M} (h:TendstoSum (Frobenius.ofPerfectRing K p) f w R) :
    dist (haveUnder2 p nd y s) (exNumRk (Frobenius.ofPerfectRing K p) f nd w R s) ≤ ∑ v,dist (y v) (w v) :=
  le_of_tendsto_of_tendsto' ((tendstoTop7 p nd y s).dist tendsto_const_nhds)
    (tendsto_finsetSum _ fun v _ => (tendstoGtLab p (y v)).dist tendsto_const_nhds) fun n => by
      rw [lab18]
      exact distBd205 nd s (labGt4 (Frobenius.ofPerfectRing K p) n y) h
/-- 把haveUnder2化为exNumRk -/
theorem distLeZeroBdEq {f R:ℕ} {w:Fin k → OneFil M} (h:TendstoSum (Frobenius.ofPerfectRing K p) f w R):haveUnder2 p nd w s = exNumRk (Frobenius.ofPerfectRing K p) f nd w R s :=
  dist_le_zero.1 (by simpa using distBd231 nd w s h)
variable (p)
/-- 逐项相加控制距离 -/
theorem distBd157:dist (haveUnder2 p nd y s) (haveUnder2 p nd y' s) ≤ ∑ v,dist (y v) (y' v) :=
  le_of_tendsto_of_tendsto' ((tendstoTop7 p nd y s).dist (tendstoTop7 p nd y' s))
    (tendsto_finsetSum _ fun v _ => (tendstoGtLab p (y v)).dist (tendstoGtLab p (y' v))) fun n =>
      distBd189 nd y y' s n n
/-- 化简证明tendstoGt24 -/
theorem tendstoGt24 {α:Type*} {l:Filter α} {w:α → Fin k → OneFil M} {y:Fin k → OneFil M}
    (h: ∀ v,Tendsto (w · v) l (𝓝 (y v))):Tendsto (fun n => haveUnder2 p nd (w n) s) l (𝓝 (haveUnder2 p nd y s)):= by
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => distBd157 p nd _ y s) ?_)
  simpa using tendsto_finsetSum Finset.univ fun v _ => tendsto_iff_dist_tendsto_zero.1 (h v)
end APF.ResGeo.PerfectInf2
end
end

/- P.M67548 -/
section
open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo.PerfectInf2
open RMA CAT0 BinFm
variable {K:Type} [Field K] [Infinite K] {M:FMS.{0} K} {k k':ℕ}
variable (p:ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
variable (nd:Fin k ↪ OnePoint K) (y y':Fin k → OneFil M) (s:OnePoint K)
/-- 把haveUnder2化为dualNum5 -/
theorem powZeroEq {R:ℕ} (h: ∀ v,IntStep (y v) R):haveUnder2 p nd y s = dualNum5 nd y R s:= by
  have LatticeSubmoduleCondition:(Frobenius.ofPerfectRing K p).Q 0 = 1:= by rw [pow74,pow_zero]
  rw [distLeZeroBdEq (p:= p) (f:= 0) (R:= R) nd s (by simpa [TendstoSum,LatticeSubmoduleCondition] using h),exNumRk,LatticeSubmoduleCondition,inv_one,one_smul,
    Frobenius.sId9]
  exact zOneNeZeroEq _ _ _ _ (.refl _) (fun v => Frobenius.sId9 _ _) (fun v => one_smul _ _)
    fun w hw => (hw ⟨w,rfl⟩).elim
/-- 逐点核对haveUnder2的等式 -/
theorem levelEq {aEqZero_2:Fin k' ↪ OnePoint K} {y':Fin k' → OneFil M} (e:Fin k ↪ Fin k') (hn: ∀ v,aEqZero_2 (e v) = nd v)
    (hy: ∀ v,y' (e v) = y v) (h0: ∀ w ∉ Set.range e,y' w = 0):haveUnder2 p aEqZero_2 y' s = haveUnder2 p nd y s:= by
  have level:tendstoSum (Frobenius.ofPerfectRing K p) aEqZero_2 y' s = tendstoSum (Frobenius.ofPerfectRing K p) nd y s:= funext fun f => congrArg _ <|
    zOneNeZeroEq _ _ _ _ e (fun v => congrArg ((Frobenius.ofPerfectRing K p).down f) (hn v)) (fun v => by rw [hy])
      fun w hw => by rw [h0 w hw,RMA.valEqZero10]
  rw [haveUnder2,level,haveUnder2]
set_option maxHeartbeats 1200000 in
/-- 用cPair控制和式 -/
theorem matBd92 (u:OneFil M): ∑ v,cPair (y v) u ≤ cPair (haveUnder2 p nd y s) u:= by
  have cont:Continuous fun x:OneFil M => cPair x u:= contGtMat.comp (continuous_id.prodMk continuous_const)
  refine le_of_tendsto_of_tendsto' (tendsto_finsetSum _ fun v _ => (cont.tendsto _).comp (tendstoGtLab p (y v)))
    ((cont.tendsto _).comp (tendstoTop7 p nd y s)) fun f => ?_
  simp only [Function.comp_apply,lab,tendstoSum,exNumRk,mat4, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (matBd90 ..) (by positivity)
/-- 将mom1展开为求和 -/
theorem sum157:(haveUnder2 p nd y s).mom1 = ∑ v,(y v).mom1:= by
  refine tendsto_nhds_unique ((L2F.cont7.tendsto _).comp (tendstoTop7 p nd y s))
    ((tendsto_finsetSum _ fun v _ => (L2F.cont7.tendsto _).comp (tendstoGtLab p (y v))).congr fun f => ?_)
  simp only [Function.comp_apply,lab,tendstoSum,exNumRk,L2F.mul2,zE2,Finset.mul_sum]
/-- 化简核对haveUnder2条件 -/
theorem stepInvNeZeroEq (s':OnePoint K):(haveUnder2 p nd y s).rankMes = (haveUnder2 p nd y s').rankMes :=
  L2F.leStepBdEq (tendstoTop7 p nd y s) (tendstoTop7 p nd y s') fun f a => by
    simp only [tendstoSum,exNumRk,L2F.stepBd (inv_ne_zero (valNeZero77 (Frobenius.ofPerfectRing K p) f))]
    exact step38 ..
/-- 比较haveUnder2在y和y'处 -/
theorem memNhdsLe (h: ∀ v,y v ≤ y' v):haveUnder2 p nd y s ≤ haveUnder2 p nd y' s :=
  L2F.clBd.mem_of_tendsto ((tendstoTop7 p nd y s).prodMk_nhds (tendstoTop7 p nd y' s))
    (.of_forall fun _ => L2F.exactsLeRflLe _ (stepBdLe _ _ _ _ _ fun v => L2F.exactsLeRflLe _ (h v)))
/-- 把haveUnder2化为和式 -/
theorem natAbs28 {f R:ℕ} {w:Fin k → OneFil M} (h:TendstoSum (Frobenius.ofPerfectRing K p) f w R) (q:Fin k → ℤ) :
    haveUnder2 p nd (fun v => (w v).shift (q v/(Frobenius.ofPerfectRing K p).Q f)) s = (haveUnder2 p nd w s).shift (∑ v,q v/(Frobenius.ofPerfectRing K p).Q f):= by
  have ne:((Frobenius.ofPerfectRing K p).Q f:ℝ) ≠ 0:= NNReal.coe_ne_zero.2 (valNeZero77 (Frobenius.ofPerfectRing K p) f)
  have scale: ∀ v,(Frobenius.ofPerfectRing K p).Q f • (w v).shift (q v/(Frobenius.ofPerfectRing K p).Q f) = ((Frobenius.ofPerfectRing K p).Q f • w v).shift (q v):= fun v => by
    rw [L2F.natAbs15 (valNeZero77 (Frobenius.ofPerfectRing K p) f),mul_div_cancel₀ _ ne]
  have normLePow:TendstoSum (Frobenius.ofPerfectRing K p) f (fun v => (w v).shift (q v/(Frobenius.ofPerfectRing K p).Q f)) (R + ∑ v,(q v).natAbs):= fun v => by
    rw [scale]
    exact ((h v).natAbsA (q v)).mono (Nat.add_le_add_left
      (Finset.single_le_sum (f:= fun v => (q v).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)) R)
  rw [distLeZeroBdEq nd s normLePow,distLeZeroBdEq nd s h,exNumRk,exNumRk,natAbsE14 _ (fun v => (Frobenius.ofPerfectRing K p).Q f • w v) _ R _ _ q
    fun v => by rw [(normLePow v).zId,(h v).zId,scale],L2F.natAbs15 (inv_ne_zero (valNeZero77 (Frobenius.ofPerfectRing K p) f)),
    ← Finset.sum_div,NNReal.coe_inv,inv_mul_eq_div,Int.cast_sum]
/-- 由const_sub推得tendstoGtTop54 -/
private theorem tendstoGtTop54 (c:ℝ):Tendsto (fun x:ℝ => (⌊c*x⌋ : ℝ)/x) atTop (𝓝 c):= by
  have low:Tendsto (fun x:ℝ => c-x⁻¹) atTop (𝓝 c):= by simpa using tendsto_inv_atTop_zero.const_sub c
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' low tendsto_const_nhds ?_ ?_
  all_goals filter_upwards [eventually_gt_atTop 0] with x hx
  · rw [le_div_iff₀ hx,sub_mul,inv_mul_cancel₀ hx.ne']
    exact (Int.sub_one_lt_floor _).le
  · exact (div_le_iff₀ hx).2 (Int.floor_le _)
/-- 把haveUnder2化为和式 -/
theorem natAbs17 (c:Fin k → ℝ) :
    haveUnder2 p nd (fun v => (y v).shift (c v)) s = (haveUnder2 p nd y s).shift (∑ v,c v):= by
  have lim: ∀ v,Tendsto (fun f => (⌊c v*(Frobenius.ofPerfectRing K p).Q f⌋ : ℝ)/(Frobenius.ofPerfectRing K p).Q f) atTop (𝓝 (c v)):= fun v =>
    (tendstoGtTop54 (c v)).comp (tendstoGtTop46 p)
  refine tendsto_nhds_unique
    (tendstoGt24 p nd s fun v => L2F.tendstoGtAbs (tendstoGtLab p (y v)) (lim v))
    ((L2F.tendstoGtAbs (tendstoGt24 p nd s fun v => tendstoGtLab p (y v))
      (tendsto_finsetSum _ fun v _ => lim v)).congr fun f => ?_)
  exact (natAbs28 p nd s (labGt4 (Frobenius.ofPerfectRing K p) f y) _).symm
/-- 把haveUnder2化为APF.RMA.box -/
theorem tendstoGtEq (nd:Fin 2 ↪ OnePoint K) (y:Fin 2 → OneFil M):haveUnder2 p nd y s = (APF.RMA.box (y 0) (y 1)):= by
  refine tendsto_nhds_unique (tendstoTop7 p nd y s) (((contGt.tendsto (y 0,y 1)).comp
    ((tendstoGtLab p (y 0)).prodMk_nhds (tendstoGtLab p (y 1)))).congr fun f => ?_)
  simp only [Function.comp_apply,lab,tendstoSum,exNumRk,zE3,boxE]
/-- 化简得haveUnder2 p nd y s=y 0 -/
theorem tendstoLabEq (nd:Fin 1 ↪ OnePoint K) (y:Fin 1 → OneFil M):haveUnder2 p nd y s = y 0 :=
  tendsto_nhds_unique (tendstoTop7 p nd y s) ((tendstoGtLab p (y 0)).congr fun f => by
    simp only [lab,tendstoSum,exNumRk,zId4])
/-- 改写得haveUnder2 p nd y s=0 -/
theorem valEqZero315 (nd:Fin 0 ↪ OnePoint K) (y:Fin 0 → OneFil M):haveUnder2 p nd y s = 0:= by
  rw [powZeroEq p nd y s (R:= 0) (fun v => v.elim0),dualEqZero]
/-- 证明haveUnder2与数乘相容 -/
theorem onePt38 {f R:ℕ} {w:Fin k → OneFil M} (h:TendstoSum (Frobenius.ofPerfectRing K p) f w R) (e:ℕ) :
    haveUnder2 p (nd.trans (onePt14 (Frobenius.ofPerfectRing K p) e)) (fun v => (Frobenius.ofPerfectRing K p).Q e • w v) ((Frobenius.ofPerfectRing K p).down e s) = (Frobenius.ofPerfectRing K p).Q e • haveUnder2 p nd w s:= by
  have scale: ∀ v,(Frobenius.ofPerfectRing K p).Q f • (Frobenius.ofPerfectRing K p).Q e • w v = (Frobenius.ofPerfectRing K p).Q (f+e) • w v:= fun v => by rw [← mul_smul,mul_comm,addEqMul16]
  have normLePow:TendstoSum (Frobenius.ofPerfectRing K p) f (fun v => (Frobenius.ofPerfectRing K p).Q e • w v) (p^e*R):= fun v => scale v ▸ h.lift e v
  rw [distLeZeroBdEq _ _ normLePow,distLeZeroBdEq nd s h, ← pow120 nd s h e,exNumRk,exNumRk,addEqMul16,mul_inv,mul_smul,xE91,
    ← add219]
  exact congrArg _ (zOneNeZeroEq _ _ _ _ (.refl _) (fun v => (add219 (Frobenius.ofPerfectRing K p) f e _).symm)
    (fun v => (scale v).trans (by rw [addEqMul16])) fun w hw => (hw ⟨w,rfl⟩).elim)
/-- 证明haveUnder2与数乘相容 -/
theorem onePtE27 (e:ℕ) :
    haveUnder2 p (nd.trans (onePt14 (Frobenius.ofPerfectRing K p) e)) (fun v => (Frobenius.ofPerfectRing K p).Q e • y v) ((Frobenius.ofPerfectRing K p).down e s) = (Frobenius.ofPerfectRing K p).Q e • haveUnder2 p nd y s:= by
  have cont:Continuous fun x:OneFil M => (Frobenius.ofPerfectRing K p).Q e • x :=
    RMA.contGe.comp (continuous_const.prodMk continuous_id)
  exact tendsto_nhds_unique (tendstoGt24 p _ _ fun v => (cont.tendsto _).comp (tendstoGtLab p (y v)))
    (((cont.tendsto _).comp (tendstoGt24 p nd s fun v => tendstoGtLab p (y v))).congr fun f =>
      (onePt38 p nd s (labGt4 (Frobenius.ofPerfectRing K p) f y) e).symm)
omit [Infinite K] in
/-- 按定义，把down化为映射 -/
theorem onePtE29 (f:ℕ):(Frobenius.ofPerfectRing K p).down f = OnePoint.map (((Frobenius.ofPerfectRing K p).φ.symm:K →+* K)^f):= by
  rw [Frobenius.down,RingHom.coe_pow]
  rfl
/-- 逐点核对haveUnder2的等式 -/
theorem levelRootEq [DecidableEq K] (γ:GL (Fin 2) K) {aEqZero_2:Fin k ↪ OnePoint K} (h: ∀ v,aEqZero_2 v = γ • nd v) :
    haveUnder2 p aEqZero_2 y (γ • s) = haveUnder2 p nd y s:= by
  have level:tendstoSum (Frobenius.ofPerfectRing K p) aEqZero_2 y (γ • s) = tendstoSum (Frobenius.ofPerfectRing K p) nd y s:= funext fun f => by
    have root: ∀ t,(Frobenius.ofPerfectRing K p).down f (γ • t) = γ.map (((Frobenius.ofPerfectRing K p).φ.symm:K →+* K)^f) • (Frobenius.ofPerfectRing K p).down f t:= fun t => by
      rw [onePtE29,OnePoint.map_smul]
    rw [tendstoSum,tendstoSum,exNumRk,exNumRk,root,moveAddEq (nd.trans (onePt14 (Frobenius.ofPerfectRing K p) f)) _ _ _ _
      fun v => (congrArg ((Frobenius.ofPerfectRing K p).down f) (h v)).trans (root _)]
  rw [haveUnder2,level,haveUnder2]
/-- 化简证haveUnder2与mapF换序 -/
theorem appCone3 {M':FMS.{0} K} (φ:M.toSMS.Hom M'.toSMS)
    (hφ: ∀ A:M.Sub Unit,FMS.rank (M:= M') (φ.app Unit A) = FMS.rank A) :
    haveUnder2 p nd (fun v => FMS.mapF φ hφ (y v)) s = FMS.mapF φ hφ (haveUnder2 p nd y s):= by
  refine tendsto_nhds_unique (tendstoTop7 p nd _ s)
    ((((FMS.isoCone φ hφ).continuous.tendsto _).comp (tendstoTop7 p nd y s)).congr fun f => ?_)
  simp only [Function.comp_apply,tendstoSum,exNumRk,FMS.cone2, ← appCone4]
end APF.ResGeo.PerfectInf2
end
end

/- P.M05663 -/
section
open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo.PerfectInf2
open RMA CAT0 BinFm
variable {K:Type} [Field K] {M:FMS.{0} K} {k:ℕ}
/-- 要求v∈N↔v∈Set.range nd -/
def Range3 (nd:Fin k ↪ OnePoint K) (N:Finset (OnePoint K)):Prop:= ∀ v,v ∈ N ↔ v ∈ Set.range nd
/-- 通过trans构造cardOnePt2 -/
def cardOnePt2 (N:Finset (OnePoint K)):Fin N.card ↪ OnePoint K:= N.equivFin.symm.toEmbedding.trans (.subtype _)
omit [Field K] in
/-- 化简得Range3 (cardOnePt2 N) N -/
theorem rangeH (N:Finset (OnePoint K)):Range3 (cardOnePt2 N) N:= fun v =>
  ⟨fun h => ⟨N.equivFin ⟨v,h⟩,by simp [cardOnePt2]⟩,by rintro ⟨i,rfl⟩; exact (N.equivFin.symm i).2⟩
variable {nd:Fin k ↪ OnePoint K} {N:Finset (OnePoint K)}
section Sets
omit [Field K]
/-- 按定义得nd i∈N -/
theorem Range3.zModIff (h:Range3 nd N) (i:Fin k):nd i ∈ N:= (h _).2 ⟨i,rfl⟩
/-- 化简得∑v∈N,F v=∑i,F (nd i) -/
theorem Range3.suppEqHt (h:Range3 nd N) (F:OnePoint K → ℝ): ∑ v ∈ N,F v = ∑ i,F (nd i):= by
  have:N = Finset.univ.map nd:= Finset.ext fun v => by simpa using h v
  rw [this,Finset.sum_map]
/-- 推出Range3 (nd.trans r) (N.image r) -/
theorem Range3.rangeIm [DecidableEq (OnePoint K)] (h:Range3 nd N) (r:OnePoint K ↪ OnePoint K) :
    Range3 (nd.trans r) (N.image r):= fun v => by
  simp only [Finset.mem_image,h _,Set.mem_range,exists_exists_eq_and,Function.Embedding.trans_apply]
/-- 改写证使aEqZero_2与nd v相等 -/
theorem Range3.strictEqVal {k':ℕ} {aEqZero_2:Fin k' ↪ OnePoint K} {N':Finset (OnePoint K)} (h:Range3 nd N)
    (h':Range3 aEqZero_2 N') (sub:N ⊆ N'): ∃ e:Fin k ↪ Fin k',(∀ v,aEqZero_2 (e v) = nd v) ∧
      ∀ w ∉ Set.range e,aEqZero_2 w ∉ N:= by
  choose e he using fun v => (h' _).1 (sub (h.zModIff v))
  refine ⟨⟨e,fun v w hvw => nd.injective (by rw [← he, ← he,hvw])⟩,he,fun w hw hN => ?_⟩
  obtain ⟨v,hvAux⟩:= (h _).1 hN
  exact hw ⟨v,aEqZero_2.injective ((he v).trans hvAux)⟩
end Sets
variable [Infinite K] (h:Range3 nd N) (z:OnePoint K → OneFil M) (s:OnePoint K)
include h
/-- 把onePtD化为dualNum5 -/
theorem Range3.rangeRflGt (R:ℕ):onePtD N z R s = dualNum5 nd (fun v => z (nd v)) R s:= by
  obtain ⟨e,he,gEqInl⟩:= h.strictEqVal (rangeH N) subset_rfl
  exact zOneNeZeroEq (aEqZero_2:= cardOnePt2 N) (y':= fun v => z (cardOnePt2 N v)) _ _ _ _ e he (fun v => by rw [he])
    fun w hw => (gEqInl w hw ((rangeH N).zModIff w)).elim
/-- 逐点，把frobFiber化为tendstoSum -/
theorem Range3.oneEmbGt (Λ:Frobenius K):frobFiber Λ N z s = tendstoSum Λ nd (fun v => z (nd v)) s:= funext fun f => by
  classical
  have:= (h.rangeIm (onePt14 Λ f)).rangeRflGt (fun v => Λ.Q f • z (Λ.up f v)) (Λ.down f s) (f*Λ.q^f)
  simp only [Function.Embedding.trans_apply,onePt14,Function.Embedding.coeFn_mk,Λ.sId5] at this
  exact congrArg ((Λ.Q f)⁻¹ • ·) this
/-- 把frobLim化为haveUnder2 -/
theorem Range3.rangeCondGt (p:ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p] :
    frobLim p N z s = haveUnder2 p nd (fun v => z (nd v)) s:= by
  rw [frobLim,h.oneEmbGt,haveUnder2]
end APF.ResGeo.PerfectInf2
end
end

/- P.M12300 -/
section
open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA CAT0 BinFm PerfectInf2
variable {K:Type} [Field K] [Infinite K] {M:FMS.{0} K}
/-- 由单调性求onePtD的值 -/
theorem rangeRflGt {k:ℕ} (D:Data M k) (N:Finset (OnePoint K)) (z:OnePoint K → OneFil M) (R:ℕ)
    (nd:Fin k → OnePoint K) (hN: ∀ v,v ∈ N ↔ v ∈ Set.range nd) (hg: ∀ v,D.degNeEval v (homCoords (nd v)) = 0)
    (hz: ∀ v,D.z v = z (nd v)) (hR: ∀ v,D.R v ≤ R) (s:OnePoint K):onePtD N z R s = D.saturatedFil.fiber (homCoords s):= by
  rw [Range3.rangeRflGt (nd:= ⟨nd,inj27 D hg⟩) hN]
  exact (reflElimEq _ _ _ _ D hg fun v =>
    ((D.int v).mono (hR v)).zId.symm.trans (congrArg (roundedTruncation R) (hz v))).symm
variable (p:ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
variable (N:Finset (OnePoint K)) (z z':OnePoint K → OneFil M) (s:OnePoint K)
omit [Infinite K] in
/-- 构造pNeDeg所需见证 -/
theorem inftyPow [Algebra (ZMod p) K] (e:ℕ) (v:OnePoint (ZMod p)) :
    pNeDeg p e (ptEmb (K:= K) p v) = ptEmb p v ∧ (Frobenius.ofPerfectRing K p).up e (ptEmb (K:= K) p v) = ptEmb p v:= by
  have up:(Frobenius.ofPerfectRing K p).up e (ptEmb (K:= K) p v) = ptEmb p v:= by
    cases v with
    | infty => rfl
    | coe a => exact (valEqOnePt p e _).trans (congrArg _ (by rw [← map_pow,ZMod.pow_card_pow]))
  exact ⟨by rw [← up,pNeDeg,Frobenius.sId7,up],up⟩
/-- 改写证(frobFiber的收敛性 -/
theorem tendstoTop5:Tendsto (frobFiber (Frobenius.ofPerfectRing K p) N z s) atTop (𝓝 (frobLim p N z s)):= by
  rw [(rangeH N).oneEmbGt,(rangeH N).rangeCondGt]
  exact tendstoTop7 ..
/-- 推出frobLim p N z s=onePtD N z R s -/
theorem rangeCondDEq {R:ℕ} (hz: ∀ v ∈ N,IntStep (z v) R):frobLim p N z s = onePtD N z R s:= by
  rw [(rangeH N).rangeCondGt,(rangeH N).rangeRflGt]
  exact powZeroEq _ _ _ _ fun v => hz _ ((rangeH N).zModIff v)
/-- 由单调性求frobLim的值 -/
theorem singleLeZeroLeEq {k:ℕ} (D:Data M k) (nd:Fin k → OnePoint K) (hN: ∀ v,v ∈ N ↔ v ∈ Set.range nd)
    (hg: ∀ v,D.degNeEval v (homCoords (nd v)) = 0) (hz: ∀ v,D.z v = z (nd v)):frobLim p N z s = D.saturatedFil.fiber (homCoords s):= by
  have hR: ∀ v,D.R v ≤ D.sumR:= fun v =>
    Finset.single_le_sum (f:= D.R) (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
  rw [rangeCondDEq p N z s (R:= D.sumR) fun v hvAux => ?_,rangeRflGt D N z _ nd hN hg hz hR]
  obtain ⟨i,rfl⟩:= (hN v).1 hvAux
  exact hz i ▸ (D.int i).mono (hR i)
/-- 逐点证z换成z'不改变frobLim -/
theorem rangeOnePtEq (h: ∀ v ∈ N,z v = z' v):frobLim p N z s = frobLim p N z' s:= by
  rw [(rangeH N).rangeCondGt,(rangeH N).rangeCondGt]
  exact congrArg (haveUnder2 p _ · s) (funext fun v => h _ ((rangeH N).zModIff v))
/-- 改写证N'换成N不改变frobLim -/
theorem offRangeEq {N N':Finset (OnePoint K)} (h:N ⊆ N') (h0: ∀ v ∈ N',v ∉ N → z v = 0) :
    frobLim p N' z s = frobLim p N z s:= by
  obtain ⟨e,he,off⟩:= (rangeH N).strictEqVal (rangeH N') h
  rw [(rangeH N).rangeCondGt,(rangeH N').rangeCondGt]
  exact levelEq _ _ _ _ e he (fun v => by rw [he]) fun w hw => h0 _ ((rangeH N').zModIff w) (off w hw)
/-- 逐项相加控制距离 -/
theorem distBd8:dist (frobLim p N z s) (frobLim p N z' s) ≤ ∑ v ∈ N,dist (z v) (z' v):= by
  rw [(rangeH N).rangeCondGt,(rangeH N).rangeCondGt,(rangeH N).suppEqHt]
  exact distBd157 ..
/-- 改写证frobLim为零 -/
theorem valEqZero45:frobLim p N (fun _ => (0:OneFil M)) s = 0:= by
  rw [(rangeH N).rangeCondGt,levelEq p .ofIsEmpty Fin.elim0 s .ofIsEmpty (fun v => v.elim0) (fun v => v.elim0)
    fun _ _ => rfl,valEqZero315]
/-- 用和式控制半径 -/
theorem sumBd5:radius (frobLim p N z s) ≤ ∑ v ∈ N,radius (z v):= by
  simpa only [valEqZero45,radius] using distBd8 p N z (fun _ => 0) s
/-- 用cPair控制和式 -/
theorem matBd6 (u:OneFil M): ∑ v ∈ N,cPair (z v) u ≤ cPair (frobLim p N z s) u:= by
  rw [(rangeH N).rangeCondGt,(rangeH N).suppEqHt]
  exact matBd92 ..
/-- 将mom1展开为有限和 -/
theorem sum12:(frobLim p N z s).mom1 = ∑ v ∈ N,(z v).mom1:= by
  rw [(rangeH N).rangeCondGt,(rangeH N).suppEqHt,sum157]
/-- 改写证明rangeOnePtEq2 -/
theorem rangeOnePtEq2 (s':OnePoint K):(frobLim p N z s).rankMes = (frobLim p N z s').rankMes:= by
  rw [(rangeH N).rangeCondGt,(rangeH N).rangeCondGt]
  exact stepInvNeZeroEq ..
/-- 核对frobLim对半径的影响 -/
theorem sqEqNonnegEq (s':OnePoint K):radius (frobLim p N z s) = radius (frobLim p N z s') :=
  (sq_eq_sq₀ (valNN _) (valNN _)).1 (by rw [L2F.powEqInt,L2F.powEqInt,rangeOnePtEq2 p N z s s'])
/-- 改写估计阶梯值的上界 -/
theorem stepBd9 (h: ∀ v ∈ N, ∀ a,(z v).step a ≤ (z' v).step a) (a:ℝ) :
    (frobLim p N z s).step a ≤ (frobLim p N z' s).step a:= by
  rw [(rangeH N).rangeCondGt,(rangeH N).rangeCondGt]
  exact memNhdsLe _ _ _ _ _ (fun v => h _ ((rangeH N).zModIff v)) a
/-- 把frobLim化为和式 -/
theorem natAbs7 (c:OnePoint K → ℝ) :
    frobLim p N (fun v => (z v).shift (c v)) s = (frobLim p N z s).shift (∑ v ∈ N,c v):= by
  rw [(rangeH N).rangeCondGt,(rangeH N).rangeCondGt,(rangeH N).suppEqHt,natAbs17]
/-- 分类，把frobLim化为APF.RMA.box -/
theorem injInjEq [DecidableEq (OnePoint K)] {a b:OnePoint K} (h:a ≠ b):frobLim p {a,b} z s = (APF.RMA.box (z a) (z b)):= by
  have inj:Function.Injective ![a,b]:= fun i j e => by
    fin_cases i <;> fin_cases j <;> simp_all
  rw [Range3.rangeCondGt (nd:= ⟨_,inj⟩) fun v => by simp [eq_comm,or_comm],tendstoGtEq]
  rfl
/-- 将frobLim值化为z a -/
theorem rangeInjOfEq (a:OnePoint K):frobLim p {a} z s = z a:= by
  rw [Range3.rangeCondGt (nd:= ⟨fun _:Fin 1 => a,Function.injective_of_subsingleton _⟩) fun v => by simp [eq_comm],
    tendstoLabEq]
  rfl
/-- 证明frobLim与数乘相容 -/
theorem imEqPow [DecidableEq (OnePoint K)] (e:ℕ) :
    frobLim p (N.image (pNeDeg p e)) (fun v => (p:ℝ≥0)^e • z ((Frobenius.ofPerfectRing K p).up e v)) (pNeDeg p e s) =
      (p:ℝ≥0)^e • frobLim p N z s:= by
  rw [(rangeH N).rangeCondGt,Range3.rangeCondGt (N:= N.image (pNeDeg p e)) ((rangeH N).rangeIm (onePt14 _ e)),
    ← pow74 (K:= K), ← onePtE27]
  simp only [Function.Embedding.trans_apply,onePt14,Function.Embedding.coeFn_mk,Frobenius.sId5]
/-- 证明frobLim与数乘相容 -/
theorem pow16 [Algebra (ZMod p) K] (C:Finset (OnePoint (ZMod p))) (e:ℕ) :
    frobLim p (C.map (ptEmb p)) (fun v => (p:ℝ≥0)^e • z v) (pNeDeg p e s) =
      (p:ℝ≥0)^e • frobLim p (C.map (ptEmb p)) z s:= by
  classical
  have fixed:(C.map (ptEmb p)).image (pNeDeg p e) = C.map (ptEmb (K:= K) p):= by
    rw [Finset.map_eq_image,Finset.image_image]
    exact Finset.image_congr fun v _ => (inftyPow p e v).1
  rw [← imEqPow,fixed]
  refine rangeOnePtEq _ _ _ _ _ fun v hvAux => ?_
  obtain ⟨c, -, rfl⟩:= Finset.mem_map.1 hvAux
  rw [(inftyPow p e c).2]
/-- 化简核对frobLim的等式 -/
theorem imE [DecidableEq K] [DecidableEq (OnePoint K)] (γ:GL (Fin 2) K) :
    frobLim p (N.image (γ • ·)) (fun v => z (γ⁻¹ • v)) (γ • s) = frobLim p N z s:= by
  rw [(rangeH N).rangeCondGt,
    Range3.rangeCondGt (N:= N.image (γ • ·)) ((rangeH N).rangeIm (MulAction.toPerm γ).toEmbedding),
    levelRootEq p (cardOnePt2 N) _ s γ fun _ => rfl]
  simp
/-- 改写证frobLim与mapF换序 -/
theorem appRange {M':FMS.{0} K} (φ:M.toSMS.Hom M'.toSMS)
    (hφ: ∀ A:M.Sub Unit,FMS.rank (M:= M') (φ.app Unit A) = FMS.rank A) :
    frobLim p N (fun v => FMS.mapF φ hφ (z v)) s = FMS.mapF φ hφ (frobLim p N z s):= by
  rw [(rangeH N).rangeCondGt,(rangeH N).rangeCondGt,appCone3]
end APF.ResGeo
end
end

/- P.M41336 -/
section
open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo.TendstoTopTendsto
open RMA BinFm
variable {K:Type} [Field K] {M:FMS.{0} K}
section ComplIsRev
variable (p:ℕ) [Fact p.Prime]
/-- 点与超平面中(p:ℝ≥0)^f非零 -/
theorem algNeZero3 (f:ℕ):(p:ℝ≥0)^f ≠ 0:= pow_ne_zero f (Nat.cast_ne_zero.2 (Fact.out:p.Prime).ne_zero)
/-- 验证tendstoGtTop19 -/
theorem tendstoGtTop19:Tendsto (fun f:ℕ => (p:ℝ)^f) atTop atTop :=
  tendsto_pow_atTop_atTop_of_one_lt (Nat.one_lt_cast.2 (Fact.out:p.Prime).one_lt)
/-- 用数乘定义lab -/
def lab (f:ℕ) (z:M.F):M.F:= ((p:ℝ≥0)^f)⁻¹ • roundedTruncation (p^f*f) ((p:ℝ≥0)^f • z)
/-- 核验点与超平面中的p -/
theorem labEqZ (f:ℕ) (z:M.F):(p:ℝ≥0)^f • lab p f z = roundedTruncation (p^f*f) ((p:ℝ≥0)^f • z) :=
  smul_inv_smul₀ (algNeZero3 p f) _
/-- 验证点与超平面的IntStep -/
theorem labGe (f:ℕ) (z:M.F):IntStep ((p:ℝ≥0)^f • lab p f z) (p^f*f) :=
  labEqZ p f z ▸ rangeStep _ _
/-- 由截断误差控制距离 -/
theorem distBd122 (f:ℕ) (z:M.F):dist (lab p f z) z ≤ √M.mass/p^f+dist z (z.truncate f):= by
  have round:dist (lab p f z) (z.truncate f) ≤ √M.mass/p^f:= by
    have opTgt:= L2F.distLeMul (θ:= 0) one_pos ((p:ℝ≥0)^f • z.truncate f)
    conv_lhs => rw [← inv_smul_smul₀ (algNeZero3 p f) (z.truncate f)]
    rw [lab,RMA.distE,roundedTruncation,Nat.cast_mul,Nat.cast_pow,L2F.mul66 (algNeZero3 p f),dist_comm,
      div_eq_inv_mul]
    push_cast
    gcongr
    exact opTgt.trans_eq (one_mul _)
  linarith [dist_triangle_right (lab p f z) z (z.truncate f)]
/-- 化简证明tendstoGtLab -/
theorem tendstoGtLab (z:M.F):Tendsto (fun f => lab p f z) atTop (𝓝 z):= by
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun f => distBd122 p f z) ?_)
  simpa using ((tendstoGtTop19 p).const_div_atTop √M.mass).add (L2F.tendstoGtDist2 z)
/-- 分类得(lab p f z).step a∈𝒟 -/
theorem labMem {𝒟:Set (OneCoordSub M)} (top: ⊤ ∈ 𝒟) (bot: ⊥ ∈ 𝒟) {z:M.F} (hz: ∀ a,z.step a ∈ 𝒟) (f:ℕ)
    (a:ℝ):(lab p f z).step a ∈ 𝒟:= by
  rw [lab,L2F.stepBd (inv_ne_zero (algNeZero3 p f)),roundedTruncation,L2F.inlEqStep,L2F.stepE,
    L2F.stepBd (algNeZero3 p f)]
  split_ifs
  exacts [top,hz _,bot]
end ComplIsRev
section Node
omit [Field K]
/-- 取exMvIdeal为N.equivFin.symm v -/
def exMvIdeal (N:Finset (OnePoint K)) (v:Fin N.card):OnePoint K:= N.equivFin.symm v
/-- 推出exMvIdeal N v∈N -/
theorem algI (N:Finset (OnePoint K)) (v:Fin N.card):exMvIdeal N v ∈ N:= (N.equivFin.symm v).2
/-- 化简得∃v,exMvIdeal N v=w -/
theorem yId4 {N:Finset (OnePoint K)} {w:OnePoint K} (hw:w ∈ N): ∃ v,exMvIdeal N v = w :=
  ⟨N.equivFin ⟨w,hw⟩,by simp [exMvIdeal]⟩
/-- 把求和化为有限和 -/
theorem sum148 {A:Type*} [AddCommMonoid A] (N:Finset (OnePoint K)) (F:OnePoint K → A) :
    ∑ v,F (exMvIdeal N v) = ∑ w ∈ N,F w :=
  (N.equivFin.symm.sum_comp fun w => F w).trans (Finset.sum_coe_sort N F)
end Node
/-- 分情形证明pairwiseNeFin -/
theorem pairwiseNeFin {a b:OnePoint K} (h:a ≠ b) :
    toZeroMat a 0 0*toZeroMat b 0 1 ≠ toZeroMat a 0 1*toZeroMat b 0 0:= by
  cases a <;> cases b <;> simp_all [toZeroMat,eq_comm]
variable [Infinite K] (p:ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p] (N:Finset (OnePoint K))
/-- 要求CharZero2含g及z -/
structure CharZero2 (f:ℕ) (y:OnePoint K → OneFil M) (D:Data M N.card):Prop where
  g:D.g = fun v => toZeroMat (pNeDeg p f (exMvIdeal N v))
  z: ∀ v,D.z v = (p:ℝ≥0)^f • y (exMvIdeal N v)
  fib: ∀ s,D.saturatedFil.fiber (homCoords (pNeDeg p f s)) = (p:ℝ≥0)^f • frobLim p N y s
/-- 改写得∃D,CharZero2 p N f y D -/
theorem exInjInj (f:ℕ) {y:OnePoint K → OneFil M} (hy: ∀ v ∈ N, ∃ R,IntStep ((p:ℝ≥0)^f • y v) R) :
    ∃ D,CharZero2 p N f y D:= by
  classical
  choose R hR using fun v => hy _ (algI N v)
  have inj:Function.Injective fun v => pNeDeg p f (exMvIdeal N v):= fun v w h =>
    N.equivFin.symm.injective (Subtype.ext (Function.LeftInverse.injective ((Frobenius.ofPerfectRing K p).sId5 f) h))
  let D:Data M N.card :=
    { g v:= toZeroMat (pNeDeg p f (exMvIdeal N v))
      det v:= by rw [matEqOne2]; exact one_ne_zero
      pairwise_point_ne _ _ h:= pairwiseNeFin (inj.ne h)
      z v:= (p:ℝ≥0)^f • y (exMvIdeal N v)
      R:= R
      int:= hR }
  refine ⟨D,rfl,fun _ => rfl,fun s => ?_⟩
  rw [← imEqPow p N y s f]
  refine (singleLeZeroLeEq p _ _ _ D (fun v => pNeDeg p f (exMvIdeal N v)) (fun w => ⟨fun hw => ?_, ?_⟩)
    (fun v => (matIff5 _ _).2 rfl) fun v => by rw [Frobenius.sId5]).symm
  · obtain ⟨u,hu,rfl⟩:= Finset.mem_image.1 hw
    obtain ⟨v,rfl⟩:= yId4 hu
    exact ⟨v,rfl⟩
  · rintro ⟨v,rfl⟩
    exact Finset.mem_image_of_mem _ (algI N v)
/-- 选取D满足CharZero2 -/
theorem labGt (f:ℕ) (z:OnePoint K → OneFil M): ∃ D,CharZero2 p N f (fun v => lab p f (z v)) D :=
  exInjInj p N f fun v _ => ⟨_,labGe p f (z v)⟩
/-- 化简证明tendstoGtTop25 -/
theorem tendstoGtTop25 {y:ℕ → OnePoint K → OneFil M} {z:OnePoint K → OneFil M}
    (h: ∀ v ∈ N,Tendsto (fun f => y f v) atTop (𝓝 (z v))) (s:OnePoint K) :
    Tendsto (fun f => frobLim p N (y f) s) atTop (𝓝 (frobLim p N z s)):= by
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun f => distBd8 p N _ z s) ?_)
  simpa using tendsto_finsetSum N fun v hvAux => tendsto_iff_dist_tendsto_zero.1 (h v hvAux)
/-- 验证tendstoGtLab2 -/
theorem tendstoGtLab2 (z:OnePoint K → OneFil M) (s:OnePoint K) :
    Tendsto (fun f => frobLim p N (fun v => lab p f (z v)) s) atTop (𝓝 (frobLim p N z s)) :=
  tendstoGtTop25 p N (fun v _ => tendstoGtLab p (z v)) s
/-- 推出(frobLim p N z s).step a∈𝒟 -/
theorem stepMem4 {𝒟:Set (OneCoordSub M)} (top: ⊤ ∈ 𝒟) (bot: ⊥ ∈ 𝒟) (closed:RLat.isAlgIsRing 𝒟 ⊆ 𝒟)
    (fib: ∀ D:Data M N.card,(∀ v a,(D.z v).step a ∈ 𝒟) → ∀ q ≠ 0, ∀ a,(D.saturatedFil.fiber q).step a ∈ 𝒟)
    {z:OnePoint K → OneFil M} (hz: ∀ v ∈ N, ∀ a,(z v).step a ∈ 𝒟) (s:OnePoint K) (a:ℝ) :
    (frobLim p N z s).step a ∈ 𝒟:= by
  refine (L2F.clMem closed).mem_of_tendsto (tendstoGtLab2 p N z s) (.of_forall fun f b => ?_) a
  obtain ⟨D,hD⟩:= labGt p N f z
  have steps: ∀ v c,(D.z v).step c ∈ 𝒟:= fun v c => by
    rw [hD.z,L2F.stepBd (algNeZero3 p f)]
    exact labMem p top bot (hz _ (algI N v)) f _
  rw [← inv_smul_smul₀ (algNeZero3 p f) (frobLim p N _ s), ← hD.fib,L2F.stepBd (inv_ne_zero (algNeZero3 p f))]
  exact fib D steps _ (valNeZero4 _) _
end APF.ResGeo.TendstoTopTendsto
end
end

/- P.M16614 -/
section
open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo.TendstoTopTendsto
open RMA BinFm
section Cone
variable {X:Type*} [MetricSpace X] [RMA X] {α:Type*} {l:Filter α}
/-- 改写得x=y -/
theorem xEqY20 {c:ℝ≥0} (hc:c ≠ 0) {x y:X} (h:c • x = c • y):x = y:= by
  rw [← inv_smul_smul₀ hc x,h,inv_smul_smul₀ hc]
/-- 验证tendstoGt17 -/
theorem tendstoGt17 {c:α → ℝ≥0} {c':ℝ≥0} {x:α → X} {x':X} (hc:Tendsto c l (𝓝 c'))
    (hx:Tendsto x l (𝓝 x')):Tendsto (fun i => c i • x i) l (𝓝 (c' • x')) :=
  (RMA.contGe.tendsto (c',x')).comp (hc.prodMk_nhds hx)
/-- 验证tendstoGeDist -/
theorem tendstoGeDist [CAT0 X] {x y:α → X} {x' y':X} (hx:Tendsto x l (𝓝 x')) (hy:Tendsto y l (𝓝 y')) :
    Tendsto (fun i => (APF.RMA.box (x i) (y i))) l (𝓝 (APF.RMA.box x' y')) :=
  (contGt.tendsto (x',y')).comp (f:= fun i => (x i,y i)) (hx.prodMk_nhds hy)
end Cone
/-- 由tendsto_coe推得tendstoGtTop37 -/
theorem tendstoGtTop37 (p:ℕ) [Fact p.Prime] (a:ℝ≥0) :
    Tendsto (fun f:ℕ => (⌊(a:ℝ)*p^f⌋₊ / p^f:ℝ≥0)) atTop (𝓝 a):= by
  rw [← NNReal.tendsto_coe]
  push_cast
  exact (tendsto_nat_floor_mul_div_atTop a.coe_nonneg).comp (tendstoGtTop19 p)
variable {K:Type} [Field K] {M:FMS.{0} K}
/-- 由同余性得IntStep (d.mapF z) R -/
theorem bot12 {M':FMS.{0} K} (d:FMS.LaxHom M M') {z:M.F} {R:ℕ} (h:IntStep z R) :
    IntStep (d.mapF z) R :=
  ⟨fun a => congrArg (d.app Unit) (h.1 a),(congrArg (d.app Unit) h.2.1).trans (d.app_top Unit),
    (congrArg (d.app Unit) h.2.2).trans (L2F.bot2 _ (d.rank_app Unit))⟩
end APF.ResGeo.TendstoTopTendsto
end
end

/- P.M23016 -/
section
open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA CAT0 BinFm TendstoTopTendsto
variable {K:Type} [Field K] [Infinite K] {M:FMS.{0} K}
variable (p:ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
variable (N:Finset (OnePoint K)) (z z':OnePoint K → OneFil M) (s:OnePoint K)
/-- 比较radius第1参数的影响 -/
theorem smulContLe {M':FMS.{0} K} (d:FMS.LaxHom M M') (s') :
    radius (frobLim p N z s) ≤ radius (frobLim p N (fun v => d.mapF (z v)) s'):= by
  have smul: ∀ (c:ℝ≥0) x,d.mapF (c • x) = c • d.mapF x:= L2F.lipschitzOneEq _ _ _
  have cont:Continuous d.mapF:= (L2F.lipschitzWithA _ (d.rank_app Unit) (d.app_top Unit)).continuous
  have lim:= tendstoGtTop25 p N (fun v _ => (cont.tendsto _).comp (tendstoGtLab p (z v))) s'
  refine le_of_tendsto_of_tendsto' ((tendstoGtLab2 p N z s).dist tendsto_const_nhds)
    (lim.dist tendsto_const_nhds) fun f => ?_
  obtain ⟨D,hD⟩:= labGt p N f z
  obtain ⟨D',hD'⟩:= exInjInj p N f (y:= fun v => d.mapF (lab p f (z v))) fun v _ =>
    ⟨_,smul _ _ ▸ bot12 d (labGe p f (z v))⟩
  have level:= dLe d D D' (hD'.g.trans hD.g.symm) (fun v => by rw [hD'.z,hD.z,smul]) _ _
    (valNeZero4 (pNeDeg p f s)) (valNeZero4 (pNeDeg p f s'))
  rw [hD.fib,hD'.fib,val3,val3] at level
  exact le_of_mul_le_mul_left level (NNReal.coe_pos.2 (algNeZero3 p f).bot_lt)
/-- 验证frobLim满足L2F.stepCan -/
theorem oneLab {n n':OneFil M} (hn:L2F.IsOpp n n') (hk: ∀ v ∈ N,L2F.stepCan n n' (z v)) :
    L2F.stepCan n n' (frobLim p N z s) :=
  have comapBd:= hn.supInc
  stepMem4 p N (𝒟:= {S | L2F.PairingsAt n n' S}) comapBd.2.1 comapBd.1 comapBd.2.2.2.2 (wordSubmSys n n' hn) hk s
/-- 用幂律证frobLim与box换序 -/
private theorem lab22 {n n':OneFil M} (hn:L2F.IsOpp n n') (hk: ∀ v ∈ N,L2F.stepCan n n' (z v)) (f:ℕ)
    (m:OnePoint K → ℕ) :
    frobLim p N (fun v => (APF.RMA.box (lab p f (z v)) ((m v/p^f:ℝ≥0) • lab p f n))) s =
      (APF.RMA.box (frobLim p N (fun v => lab p f (z v)) s) ((∑ v ∈ N,m v/p^f:ℝ≥0) • lab p f n)):= by
  obtain ⟨c, -, hc,comapBdL⟩:= cellIff hn (inv_ne_zero (algNeZero3 p f)) 0 (p^f*f)
  rw [inv_inv,L2F.natAbsEqX, ← labEqZ] at hc
  have comapBd:= hn.supInc
  have mult: ∀ t:ℝ≥0,(p:ℝ≥0)^(f+f) • (t/p^f) • lab p f n = t • c.z:= fun t => by
    rw [hc,smul_smul,smul_smul,pow_add,mul_assoc,mul_div_cancel₀ _ (algNeZero3 p f),mul_comm]
  have int: ∀ v,IntStep ((p:ℝ≥0)^(f+f) • lab p f (z v)) (p^f*(p^f*f)):= fun v => by
    simpa only [pow_add,mul_smul,Nat.cast_pow] using (labGe p f (z v)).smul (p^f)
  obtain ⟨D,hD⟩:= exInjInj p N (f+f) (y:= fun v => lab p f (z v)) fun v _ => ⟨_,int v⟩
  obtain ⟨D',hD'⟩:= exInjInj p N (f+f)
    (y:= fun v => (APF.RMA.box (lab p f (z v)) ((m v/p^f:ℝ≥0) • lab p f n))) fun v _ =>
      ⟨_,by rw [boxE,mult]; exact (int v).box (c.int.smul _)⟩
  have oneInf: ∀ v,L2F.stepCan c.z c.z' (D.z v):= fun v a => by
    rw [hD.z,L2F.stepBd (algNeZero3 p _)]
    exact comapBdL _ (labMem p (𝒟:= {S | L2F.PairingsAt n n' S}) comapBd.2.1 comapBd.1 (hk _ (algI N v)) f _)
  have level:= sum84 c D D' (hD'.g.trans hD.g.symm) oneInf (fun v => m (exMvIdeal N v))
    (fun v => by rw [hD'.z,hD.z,boxE,mult]) _ (valNeZero4 (pNeDeg p (f+f) s))
  rw [hD.fib,hD'.fib,sum148 N m, ← mult, ← boxE,Nat.cast_sum,Finset.sum_div] at level
  exact xEqY20 (algNeZero3 p _) level
/-- 由同余性证frobLim与box换序 -/
theorem sum6 {n n':OneFil M} (hn:L2F.IsOpp n n') (hk: ∀ v ∈ N,L2F.stepCan n n' (z v)) (a:OnePoint K → ℝ≥0) :
    frobLim p N (fun v => (APF.RMA.box (z v) (a v • n))) s = (APF.RMA.box (frobLim p N z s) ((∑ v ∈ N,a v) • n)):= by
  have left:= tendstoGtTop25 p N
    (fun v _ => tendstoGeDist (tendstoGtLab p (z v)) (tendstoGt17 (tendstoGtTop37 p (a v)) (tendstoGtLab p n))) s
  have right:= tendstoGeDist (tendstoGtLab2 p N z s)
    (tendstoGt17 (tendsto_finsetSum N fun v _ => tendstoGtTop37 p (a v)) (tendstoGtLab p n))
  exact tendsto_nhds_unique left (right.congr fun f => (lab22 p N z s hn hk f _).symm)
/-- 由同余性证frobLim与box换序 -/
theorem tendstoNhdsUniqueHEGt {𝒰 𝒰':Set (OneCoordSub M)} (h:APF.BinFm.Indep (M:= M) 𝒰 𝒰') (hz: ∀ v ∈ N, ∀ a,SMS.GeneratedBy 𝒰 Unit ((z v).step a))
    (hz': ∀ v ∈ N, ∀ a,SMS.GeneratedBy 𝒰' Unit ((z' v).step a)) :
    frobLim p N (fun v => (APF.RMA.box (z v) (z' v))) s = (APF.RMA.box (frobLim p N z s) (frobLim p N z' s)):= by
  refine tendsto_nhds_unique
    (tendstoGtTop25 p N (fun v _ => tendstoGeDist (tendstoGtLab p (z v)) (tendstoGtLab p (z' v))) s)
    ((tendstoGeDist (tendstoGtLab2 p N z s) (tendstoGtLab2 p N z' s)).congr fun f => ?_)
  obtain ⟨E,hE⟩:= labGt p N f z
  obtain ⟨E',hEImpl⟩:= labGt p N f z'
  obtain ⟨E'',hE''⟩:= exInjInj p N f (y:= fun v => (APF.RMA.box (lab p f (z v)) (lab p f (z' v)))) fun v _ =>
    ⟨_,by rw [boxE]; exact (labGe p f _).box (labGe p f _)⟩
  have unifEqRoot: ∀ {𝒱:Set (OneCoordSub M)} {y:OneFil M},(∀ a,SMS.GeneratedBy 𝒱 Unit (y.step a)) →
      ∀ a,SMS.GeneratedBy 𝒱 Unit (((p:ℝ≥0)^f • lab p f y).step a):= fun hy a => by
    rw [L2F.stepBd (algNeZero3 p _)]
    exact labMem p (𝒟:= {A | SMS.GeneratedBy _ Unit A}) (SMS.GeneratedBy.top _) (.bot _) hy f _
  have level:= BinFm.add h E E' E'' (fun v => hE.z v ▸ unifEqRoot (hz _ (algI N v)))
    (fun v => hEImpl.z v ▸ unifEqRoot (hz' _ (algI N v))) ⟨hEImpl.g.trans hE.g.symm,hE''.g.trans hE.g.symm⟩
    (fun v => by rw [hE''.z,hE.z,hEImpl.z,boxE]) _ (valNeZero4 (pNeDeg p f s))
  rw [hE.fib,hEImpl.fib,hE''.fib, ← boxE] at level
  exact (xEqY20 (algNeZero3 p _) level).symm
end APF.ResGeo
end
end

/- P.M34577 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo.PerfectLax
open RMA BinFm
variable {K:Type} [Field K] [Infinite K] {M:FMS.{0} K}
variable (p:ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
variable (N:Finset (OnePoint K)) (z:OnePoint K → OneFil M) (s:OnePoint K)
omit [Infinite K] in
/-- 分类时用阶梯值控制π.app -/
theorem appLeZ {M':FMS.{0} K} (π:AppApp M M') {x:M.F} {y:M'.F}
    (h: ∀ a,π.app Unit (x.step a) ≤ y.step a) (R:ℕ) (a:ℝ) :
    π.app Unit ((roundedTruncation R x).step a) ≤ (roundedTruncation R y).step a:= by
  simp only [roundedTruncation,L2F.inlEqStep,L2F.stepE]
  split_ifs
  exacts [le_top,h _,(π.appEqBot Unit).le]
/-- 用阶梯值控制π.app -/
theorem appLeStep2 {M':FMS.{0} K} (π:AppApp M M') (Λ:Frobenius K) (z':OnePoint K → OneFil M')
    (hz: ∀ v ∈ N, ∀ a,π.app Unit ((z v).step a) ≤ (z' v).step a) (f:ℕ) (a:ℝ) :
    π.app Unit ((frobFiber Λ N z s f).step a) ≤ (frobFiber Λ N z' s f).step a:= by
  classical
  have hQ:Λ.Q f ≠ 0:= (Λ.starPos f).ne'
  rw [frobFiber,frobFiber,L2F.stepBd (inv_ne_zero hQ),L2F.stepBd (inv_ne_zero hQ)]
  refine π.appLeStep (frobD Λ N z f) (frobD Λ N z' f) rfl (fun v b => ?_) (valNeZero4 _) _
  refine appLeZ π (fun c => ?_) _ b
  rw [L2F.stepBd hQ,L2F.stepBd hQ]
  obtain ⟨w,hw,e⟩:= Finset.mem_image.1 (Finset.equivFin _ |>.symm v).2
  refine hz _ ?_ _
  rwa [← e,Frobenius.sId5]
/-- 用阶梯值控制π.app -/
theorem lax {M':FMS.{0} K} (π:AppApp M M') (z':OnePoint K → OneFil M')
    (hz: ∀ v ∈ N, ∀ a,π.app Unit ((z v).step a) ≤ (z' v).step a) (a:ℝ) :
    π.app Unit ((frobLim p N z s).step a) ≤ (frobLim p N z' s).step a :=
  L2F.stepBd29 (π.app Unit).mono (fun _ _ h => π.evalBd h) (tendstoTop5 p N z s) (tendstoTop5 p N z' s)
    (appLeStep2 N z s π _ z' hz) a
/-- 用cPair控制和式 -/
theorem matBd63 (V:OneFil M): ∑ v ∈ N,cPair V (z v) ≤ cPair V (frobLim p N z s):= by
  simpa only [matE V] using matBd6 p N z s V
/-- 化简证frobLim与constRange换序 -/
theorem botLeE (A:OneCoordSub M) (hA:cPair (L2F.ofLatEl A) (frobLim p N z s) ≤ ∑ v ∈ N,cPair (L2F.ofLatEl A) (z v)) :
    frobLim p N (fun v => constRange A ⊥ bot_le (z v)) s = constRange A ⊥ bot_le (frobLim p N z s):= by
  obtain ⟨π,hπ⟩:= subE56 A
  refine L2F.xEqY5 (fun a => ?_) ?_
  · have:= lax p N (fun v => constRange A ⊥ bot_le (z v)) s π z (fun v _ b => by rw [stepEqBd,hπ]; exact inf_le_left) a
    obtain ⟨T,hT⟩:= surjBd A ⊥ bot_le Unit ((frobLim p N (fun v => constRange A ⊥ bot_le (z v)) s).step a)
    rw [← hT,hπ,uId] at this
    rw [← hT, ← rkBd12]
    exact (rkBd A ⊥ bot_le Unit).mono this
  · simpa only [sum12,mat347,L2F.botEqZero,matEqZero2,sub_zero] using hA
/-- 用阶梯值控制grA -/
theorem stepBd31 {M':FMS.{0} K} {J:Type} (A:J → OneCoordSub M) (ρ: ∀ j,AppApp (sNeMass (A j) ⊥ bot_le) M')
    (grA:OneCoordSub M → OneCoordSub M') (hgr: ∀ S H,grA S ≤ H ↔ ∀ j,(ρ j).app Unit (rkBd (A j) ⊥ bot_le Unit S) ≤ H)
    (hA: ∀ j,cPair (L2F.ofLatEl (A j)) (frobLim p N z s) ≤ ∑ v ∈ N,cPair (L2F.ofLatEl (A j)) (z v))
    (z':OnePoint K → OneFil M') (hz: ∀ v a,(z' v).step a = grA ((z v).step a)) (a:ℝ) :
    grA ((frobLim p N z s).step a) ≤ (frobLim p N z' s).step a:= by
  refine (hgr _ _).2 fun j => ?_
  rw [← stepEqBd, ← botLeE p N z s (A j) (hA j)]
  exact lax p N _ s (ρ j) z' (fun v _ b => (hgr _ _).1 (hz v b).ge j) a
/-- 由valEqZero45推得card58 -/
theorem card58 {R:ℝ} (hz: ∀ v ∈ N,(z v).LowS R):(frobLim p N z s).LowS (N.card*R):= by
  have const: ∀ c:ℝ,frobLim p N (fun _ => (L2F.const c:OneFil M)) s = L2F.const (N.card*c):= fun c => by
    have:= natAbs7 p N (fun _ => (0:OneFil M)) s fun _ => c
    simpa only [valEqZero45,L2F.natAbsEqConst,Finset.sum_const,nsmul_eq_mul] using this
  refine L2F.constIff.2 ⟨fun a => ?_,fun a => ?_⟩
  · rw [← mul_neg, ← const]
    exact stepBd9 p N _ _ s (fun v hvAux => (L2F.constIff.1 (hz v hvAux)).1) a
  · rw [← const]
    exact stepBd9 p N _ _ s (fun v hvAux => (L2F.constIff.1 (hz v hvAux)).2) a
/-- 以平方根项估计距离 -/
theorem distLeCard14 {R:ℝ} (hR:0 ≤ R) (hz: ∀ v ∈ N,(z v).LowS R) (O:OneCoordSub M) :
    dist (constRange ⊤ O le_top (frobLim p N z s)) (frobLim p N (fun v => constRange ⊤ O le_top (z v)) s)^2 ≤
      2*(N.card*R)*(2 * ∑ v ∈ N,radius (z v)) * √(FMS.rank O):= by
  obtain ⟨π,hπ⟩:= appEqBd O
  have le:= lax p N z s π (fun v => constRange ⊤ O le_top (z v)) fun v _ a => by rw [hπ,stepEqBd]
  rw [hπ] at le
  refine (L2F.distLeMul38 (lowA6 _ _ _ (card58 p N z s hz))
    (card58 p N _ s fun v hvAux => lowA6 _ _ _ (hz v hvAux)) le).trans ?_
  rw [mul_assoc (2*_)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hEvMem:radius (L2F.ofLatEl O) = √(FMS.rank O):= by
    rw [← FMS.subCardEq, ← L2F.pow5,Real.sqrt_sq (valNN _)]
  have h₁:cPair (L2F.ofLatEl O) (frobLim p N z s) ≤ √(FMS.rank O) * ∑ v ∈ N,radius (z v) :=
    (le_abs_self _).trans ((matLeMul _ _).trans
      (hEvMem ▸ mul_le_mul_of_nonneg_left (sumBd5 p N z s) (valNN _)))
  have h₂: -∑ v ∈ N,cPair (L2F.ofLatEl O) (z v) ≤ √(FMS.rank O) * ∑ v ∈ N,radius (z v):= by
    rw [← Finset.sum_neg_distrib,Finset.mul_sum]
    exact Finset.sum_le_sum fun v _ => (neg_le_abs _).trans (hEvMem ▸ matLeMul _ _)
  simp only [sum12,mat347,L2F.topEqConst,L2F.matEqMul,one_mul,Finset.sum_sub_distrib]
  linarith
omit [Infinite K] in
/-- 改写证选A使和式不超ε -/
theorem distBd29 {ε:ℝ} (hε:0 < ε): ∃ A:ℝ≥0, ∑ v ∈ N,dist (z v) ((z v).truncate A) < ε:= by
  have:= tendsto_finsetSum N fun v _ => L2F.tendstoGtDist2 (z v)
  rw [Finset.sum_const_zero] at this
  obtain ⟨n,hn⟩:= (this.eventually_lt_const hε).exists
  exact ⟨n,hn⟩
end APF.ResGeo.PerfectLax
end
end

/- P.M30052 -/
section
open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA CAT0 BinFm
variable {K:Type} [Field K] {M:FMS.{0} K}
/-- 定义ProjH -/
abbrev ProjH (n:ℕ):Type:= ↥(Finset.piAntidiag (Finset.univ:Finset (Fin 3)) n)
/-- 用系数定义mat210 -/
def mat210 (g:Matrix (Fin 3) (Fin 3) K) (n:ℕ):Matrix (ProjH n) (ProjH n) K:= fun m m' =>
  (∏ r,(∑ i,MvPolynomial.C (g r i)*MvPolynomial.X i)^m'.1 r:MvPolynomial (Fin 3) K).coeff
    (Finsupp.equivFunOnFinite.symm m.1)
/-- 用映射定义sub63 -/
def sub63 (g:Matrix (Fin 3) (Fin 3) K) (z:M.F) (R n:ℕ):M.Sub (ProjH n) :=
  (piSp fun m:ProjH n => z.step (R-m.1 0)).map (mat210 g n)
/-- 取onePt11为c*M.mass-x.mom1 -/
def onePt11 (x:M.F) (c:ℝ):ℝ:= c*M.mass-x.mom1
/-- 用商定义onePt10 -/
def onePt10 (x:M.F) (c:ℝ):ℝ:= (radius x^2-(2*c-1)*x.mom1+c*(c-1)*M.mass)/2
variable (p:ℕ) [Fact p.Prime] [Algebra (ZMod p) K]
/-- 由j.elim构造mat165 -/
def mat165 (j:OnePoint (ZMod p)) (a:ZMod p):Matrix (Fin 3) (Fin 3) K :=
  j.elim !![algebraMap _ K a,0,1; 1,0,0; 0,1,0] fun s => !![algebraMap _ K a,1,algebraMap _ K s; 1,0,0; 0,0,1]
/-- 用映射定义onePt7 -/
def onePt7 (K:Type) [Field K] [Algebra (ZMod p) K]:Finset (OnePoint K):= Finset.univ.map (ptEmb p)
/-- 通过y构造onePt6 -/
def onePt6 (y:OnePoint (ZMod p) → M.F):OnePoint K → M.F:= fun v => y (Function.invFun (ptEmb p) v)
variable {p}
/-- 由onePt6构造onePt12 -/
def onePt12 (z₀:M.F) (z:OnePoint (ZMod p) → ZMod p → M.F) (j:OnePoint (ZMod p)):OnePoint K → M.F :=
  onePt6 p fun t => t.elim z₀ (z j)
/-- 由onePt6构造onePt13 -/
def onePt13 (z:OnePoint (ZMod p) → ZMod p → M.F) (a b:ZMod p):OnePoint K → M.F :=
  onePt6 p fun t => t.elim (z OnePoint.infty b) fun s => z s (a+s*b)
variable (p) in
/-- ComputableIrr含c及z -/
structure ComputableIrr (M:FMS.{0} K) where
  c:TSmul M
  z:OnePoint (ZMod p) → ZMod p → M.F
  int: ∀ j a,IntStep (z j a) c.R
namespace ComputableIrr
variable (P:ComputableIrr p M)
/-- 用交定义E -/
def E (n:ℕ):M.Sub (ProjH n):= sub63 1 P.c.z P.c.R n ⊓ ⨅ j, ⨅ a,sub63 (mat165 p j a) (P.z j a) P.c.R n
variable [Infinite K]
/-- 由onePtD构造oneOnePt -/
def oneOnePt (j:OnePoint (ZMod p)):M.F:= onePtD (onePt7 p K) (onePt12 P.c.z P.z j) P.c.R OnePoint.infty
/-- 由onePtD构造oneInfty2 -/
def oneInfty2 (a b:ZMod p):M.F:= onePtD (onePt7 p K) (onePt13 P.z a b) P.c.R OnePoint.infty
/-- 用saturatedFil定义H -/
def H (j:OnePoint (ZMod p)):M.F:= (dPoints (onePt7 p K) (onePt12 P.c.z P.z j) P.c.R).saturatedFil.sub12
  (toZeroMat OnePoint.infty) (by rw [matEqOne2]; exact one_ne_zero) P.c
/-- 由APF.RMA.box构造AddIsFm -/
def AddIsFm:M.F:= (APF.RMA.box (onePtD (onePt7 p K) (onePt6 p P.H) ((p+1)*P.c.R) OnePoint.infty) ((p:ℝ≥0) • P.c.z'))
end ComputableIrr
end APF.ResGeo
end
end

/- P.M47483 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA
/-- 验证阶梯滤过的z.step -/
def StepH {L:Type*} [CRL L] (z:L2F L) (R:ℝ):Prop:= z.step (-R) = ⊤ ∧ ∀ a > R,z.step a = ⊥
/-- 定义StepStep -/
def StepStep {L:Type*} [CRL L] (z:L2F L) (δ R:ℝ):Prop :=
  (∀ a,z.step a = z.step (δ * ⌈a/δ⌉)) ∧ StepH z R
variable {K:Type} [Field K] [Infinite K]
namespace SubHom
variable {M:FMS.{0} K} {hM:M.mass = 1}
variable {ι:Type} [Fintype ι]
end SubHom
open Classical in
/-- 用π*Fintype.card ι控制基数 -/
def UnivFilterH {ι K:Type} [Fintype ι] (ν:ι → K) (π:ℝ):Prop :=
  ∀ c,((Finset.univ.filter fun i => ν i = c).card:ℝ) ≤ π*Fintype.card ι
end APF.ResGeo
end
end
