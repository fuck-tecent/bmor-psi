import Conjectures.Goldbach.AlreadRationalRadical.LatticeTowers
import Conjectures.Goldbach.AlreadRationalRadical.MeasurableCells

/-! 用二元齐次多项式的系数表示矩阵作用，并将取整滤过与稳定子联系起来。
Project 11, Apache 2.0. Adapted for 4.36. Alpöge, anonymous collaborator and Claude. Readable edition by Andrew V. Sutherland. -/

/- P.M50951 -/
section
open Filter Topology
open scoped BigOperators
noncomputable section
namespace APF
universe u
namespace SMS
variable {R:Type} [CommRing R] {M:SMS.{u} R} {ι κ:Type} [Fintype ι] [Fintype κ]
namespace Sub
/-- 用量化式刻画A.sub3 f≤B -/
theorem iffSub2 {f:M.saEnd} {A B:M.Sub ι} :
    A.sub3 f ≤ B ↔ ∀ x ∈ A.1, (fun i => f.1 (x i)) ∈ B.1 :=
  ⟨fun h x hx => h ⟨x, hx, rfl⟩, fun h _ ⟨x, hx, e⟩ => e ▸ h x hx⟩
/-- 把sub3化为并 -/
theorem lSupEq (f:M.saEnd) (A B:M.Sub ι):(A ⊔ B).sub3 f = A.sub3 f ⊔ B.sub3 f :=
  (galConnectionSub f).l_sup
/-- 二元型滤过中sub3为底元 -/
theorem subEqBot5 (f:M.saEnd):(⊥ : M.Sub ι).sub3 f = ⊥ := (galConnectionSub f).l_bot
/-- 按定义得A.sub3 (c•f)≤A.sub3 f -/
theorem smulMemLe (c:R) (f:M.saEnd) (A:M.Sub ι):A.sub3 (c • f) ≤ A.sub3 f :=
  iffSub2.2 fun x hx => (A.sub3 f).1.smul_mem c ⟨x, hx, rfl⟩
/-- 双向比较得A.sub3 (-f)=A.sub3 f -/
theorem negLeAntisymmEq (f:M.saEnd) (A:M.Sub ι):A.sub3 (-f) = A.sub3 f := by
  have le: ∀ g:M.saEnd, A.sub3 (-g) ≤ A.sub3 g := fun g => by simpa using smulMemLe (-1) g A
  exact le_antisymm (le f) (by simpa using le (-f))
/-- 用并控制A.sub3 -/
theorem sBd3 (f g:M.saEnd) (A:M.Sub ι):A.sub3 (f-g) ≤ A.sub3 f ⊔ A.sub3 g := by
  rw [sub_eq_add_neg, ← negLeAntisymmEq g]
  exact addBd11 f (-g) A
/-- 推出A.sub3 (∑j∈s,f j)≤B -/
theorem sumLeB {J:Type*} {s:Finset J} {f:J → M.saEnd} {A B:M.Sub ι}
    (h: ∀ j ∈ s, A.sub3 (f j) ≤ B):A.sub3 (∑ j ∈ s, f j) ≤ B :=
  Finset.sum_induction f (fun g => A.sub3 g ≤ B) (fun g g' hg hg' => (addBd11 g g' A).trans (sup_le hg hg'))
    ((botE A).trans_le bot_le) h
/-- 改写估计sub3的上界 -/
theorem subBd9 (f g:M.saEnd):(⊤ : M.Sub ι).sub3 (f*g) ≤ (⊤ : M.Sub ι).sub3 f := by
  rw [mul15]
  exact monotoneLLe f le_top
/-- 用f=0刻画sub3 -/
theorem subIff8 {f:M.saEnd}:(⊤ : M.Sub Unit).sub3 f = ⊥ ↔ f = 0 := by
  refine ⟨fun h => Subtype.ext (LinearMap.ext fun w => ?_), fun h => h ▸ botE ⊤⟩
  exact congrFun (subIff3.1 (iffSub2.1 h.le (fun _ => w) trivial)) ()
/-- 改写得(A.sub3 u.1).sub3 u⁻¹.1=A -/
theorem aE30 (u:M.saEndˣ) (A:M.Sub ι):(A.sub3 u.1).sub3 u⁻¹.1 = A := by
  rw [← mul15, Units.inv_mul, aId4]
/-- 改写得(A.sub3 u⁻¹.1).sub3 u.1=A -/
theorem aE40 (u:M.saEndˣ) (A:M.Sub ι):(A.sub3 u⁻¹.1).sub3 u.1 = A := by
  rw [← mul15, Units.mul_inv, aId4]
/-- 逐点证属于M.Sub的判据 -/
theorem subIff15 {e:M.saEnd} (he:e*e = e) {x:ι → M.W} :
    x ∈ ((⊤ : M.Sub ι).sub3 e).1 ↔ ∀ i, e.1 (x i) = x i := by
  refine ⟨?_, fun h => ⟨x, trivial, funext h⟩⟩
  rintro ⟨y, -, rfl⟩ i
  exact LinearMap.congr_fun (congrArg Subtype.val he) (y i)
/-- 用e*f=f刻画sub3 -/
theorem subIffMul {e f:M.saEnd} (he:e*e = e) :
    (⊤ : M.Sub Unit).sub3 f ≤ (⊤ : M.Sub Unit).sub3 e ↔ e*f = f := by
  refine ⟨fun h => Subtype.ext (LinearMap.ext fun w => ?_), fun h => h ▸ subBd9 e f⟩
  exact (subIff15 he).1 (h ⟨fun _ => w, trivial, rfl⟩) ()
/-- 双向比较，把交化为sub3 -/
theorem sub51 {e e':M.saEnd} (he:e*e = e) (heAux:e'*e' = e') (h:e*e' = e'*e) :
    (⊤ : M.Sub ι).sub3 e ⊓ (⊤ : M.Sub ι).sub3 e' = (⊤ : M.Sub ι).sub3 (e*e') := by
  refine le_antisymm (fun x hx => ⟨x, trivial, funext fun i => ?_⟩)
    (le_inf (subBd9 e e') (h ▸ subBd9 e' e))
  change e.1 (e'.1 (x i)) = x i
  rw [(subIff15 heAux).1 hx.2, (subIff15 he).1 hx.1]
/-- 构造IsCompl所需见证 -/
theorem isComplSub {e:M.saEnd} (he:e*e = e) :
    IsCompl ((⊤ : M.Sub ι).sub3 e) ((⊤ : M.Sub ι).sub3 (1-e)) := by
  have heAux:IsIdempotentElem e := he
  refine ⟨disjoint_iff.2 ?_, codisjoint_iff.2 (top_le_iff.1 ?_)⟩
  · rw [sub51 he heAux.one_sub (by rw [mul_sub,sub_mul,mul_one,one_mul]), heAux.mul_one_sub_self, botE]
  · simpa only [add_sub_cancel, aId4] using addBd11 e (1-e) (⊤ : M.Sub ι)
end Sub
end SMS
namespace FMS
open SMS
variable {R:Type} [CommRing R] {M:FMS.{u} R} {ι:Type} [Fintype ι]
/-- 用rank S控制秩 -/
theorem valNonneg51 (f:M.toSMS.saEnd) (S:M.Sub ι):rank (M := M) (S.sub3 f) ≤ rank S := by
  linarith [sub6 f S, valNonneg5 (M := M) (S ⊓ Sub.sub18 f ⊥)]
/-- 用rank S-rank T控制差 -/
theorem infLeInfRightSub (f:M.toSMS.saEnd) {S T:M.Sub ι} (h:T ≤ S) :
    rank (M := M) (S.sub3 f)-rank (M := M) (T.sub3 f) ≤ rank S-rank T := by
  linarith [sub6 f S, sub6 f T, powSucc (M := M) (inf_le_inf_right (Sub.sub18 f ⊥) h)]
/-- 把sub3化为上确界 -/
theorem subE11 {J:Sort*} (f:M.toSMS.saEnd) (A:J → M.Sub ι) :
    (⨆ j, A j:M.Sub ι).sub3 f = ⨆ j, (A j).sub3 f :=
  GaloisConnection.l_iSup (α := M.Sub ι) (β := M.Sub ι) (Sub.galConnectionSub f)
/-- 线性组合证证rank对并次可加 -/
theorem addBd38 (A B:M.Sub ι):rank (A ⊔ B) ≤ rank A+rank B := by
  linarith [rankinf A B, valNonneg5 (A ⊓ B)]
/-- 改写得rank A+rank B=M.mass -/
theorem add64 {A B:M.Sub Unit} (h:IsCompl A B):rank A+rank B = M.mass := by
  rw [← rankinf, h.sup_eq_top, h.inf_eq_bot, rank_bot, add_zero, mass]
/-- 由单调性得A≤B -/
theorem aLeB4 {α:Type*} {l:Filter α} [l.NeBot] {A B:M.Sub ι} {T:α → M.Sub ι}
    (hT:Tendsto (fun n => rank (T n)) l (𝓝 0)) (h: ∀ᶠ n in l, A ≤ B ⊔ T n):A ≤ B := by
  refine sup_eq_right.1 (aEqB4 le_sup_right ?_).symm
  refine ge_of_tendsto (by simpa using hT.const_add (rank B)) (h.mono fun n hn => ?_)
  exact (powSucc (sup_le hn le_sup_left)).trans (addBd38 B (T n))
end FMS
end APF
end
end

/- P.M52795 -/
section
open scoped BigOperators
noncomputable section
namespace APF
universe u
namespace SMS
variable {R:Type} [CommRing R] {M:SMS.{u} R} {ι:Type} [Fintype ι]
namespace Sub
/-- 用逆像定义analyticAtE -/
def analyticAtE (U:M.Sub Unit):Submodule R M.W := U.1.comap (LinearMap.pi fun _ => LinearMap.id)
variable {U V:M.Sub Unit} {w:M.W}
/-- 推出x∈U.1↔x ()∈U.analyticAtE -/
theorem iffIffSub3 {x:Unit → M.W}:x ∈ U.1 ↔ x () ∈ U.analyticAtE := Iff.rfl
/-- 推出U.analyticAtE≤V.analyticAtE -/
theorem hALe (h:U ≤ V):U.analyticAtE ≤ V.analyticAtE := fun _ hw => h hw
/-- 二元型滤过中有U≤V -/
theorem uLeV (h: ∀ w ∈ U.analyticAtE, w ∈ V.analyticAtE):U ≤ V := fun x hx => h (x ()) hx
/-- 按定义证w的等价判据 -/
theorem iffIffAddIff:w ∈ (U ⊓ V).analyticAtE ↔ w ∈ U.analyticAtE ∧ w ∈ V.analyticAtE := Iff.rfl
/-- 逐点证属于analyticAtE的判据 -/
theorem addIff6:w ∈ (U ⊔ V).analyticAtE ↔ ∃ a ∈ U.analyticAtE, ∃ b ∈ V.analyticAtE, a+b = w :=
  addIff3.trans ⟨fun ⟨a, ha, b, hb, e⟩ => ⟨a (), ha, b (), hb, congrFun e ()⟩,
    fun ⟨a, ha, b, hb, e⟩ => ⟨fun _ => a, ha, fun _ => b, hb, funext fun _ => e⟩⟩
/-- 改写证属于analyticAtE的判据 -/
theorem subIff16:w ∈ (U ⊔ V).analyticAtE ↔ ∃ a ∈ U.analyticAtE, w-a ∈ V.analyticAtE :=
  addIff6.trans ⟨fun ⟨a, ha, b, hb, e⟩ => ⟨a, ha, by rwa [← e, add_sub_cancel_left]⟩,
    fun ⟨a, ha, hb⟩ => ⟨a, ha, _, hb, add_sub_cancel a w⟩⟩
/-- w属于analyticAtE -/
theorem wMemSub (w:M.W):w ∈ (⊤ : M.Sub Unit).analyticAtE := trivial
/-- 逐点证属于analyticAtE的判据 -/
theorem subIff11:w ∈ (⊥ : M.Sub Unit).analyticAtE ↔ w = 0 :=
  subIff3.trans ⟨fun h => congrFun h (), fun h => funext fun _ => h⟩
/-- 逐点证属于analyticAtE的判据 -/
theorem arActIff3 {t:Matrix Unit ι R} {A:M.Sub ι} :
    w ∈ (A.map t).analyticAtE ↔ ∃ x ∈ A.1, arAct M.W t x () = w :=
  ⟨fun ⟨x, hx, e⟩ => ⟨x, hx, congrFun e ()⟩, fun ⟨x, hx, e⟩ => ⟨x, hx, funext fun _ => e⟩⟩
/-- 逐点证属于analyticAtE的判据 -/
theorem iffEndIff {f:M.saEnd}:w ∈ (U.sub3 f).analyticAtE ↔ ∃ v ∈ U.analyticAtE, f.1 v = w :=
  ⟨fun ⟨x, hx, e⟩ => ⟨x (), hx, congrFun e ()⟩, fun ⟨v, hvAux, e⟩ => ⟨fun _ => v, hvAux, funext fun _ => e⟩⟩
/-- 按定义证w的等价判据 -/
theorem iffIffSub5 {f:M.saEnd}:w ∈ (U.sub18 f).analyticAtE ↔ f.1 w ∈ U.analyticAtE := Iff.rfl
end Sub
end SMS
end APF
end
end

/- P.M55099 -/
section
noncomputable section
namespace APF
universe u
namespace FMS
variable {R:Type} [CommRing R] {M:FMS.{u} R}
/-- 用isComplSub推出IsCompl -/
theorem isComplStep {x x':M.F} (h:L2F.IsOpp x x') {a:ℝ} (ha:x.rankMes {a} = 0) :
    IsCompl (x.step a) (x'.step (-a)) := by
  obtain ⟨e, he, h₁, h₂⟩ := iccIff h a ha
  rw [← h₁, ← h₂]
  exact SMS.Sub.isComplSub he
end FMS
end APF
end
end

/- P.M17972 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
universe u
namespace FMS.UFProd
variable {R:Type} [CommRing R] {I:Type} {𝒰:Ultrafilter I} {M M':I → FMS.{u} R} {N N':FMS.{u} R}
  (U:UFProd 𝒰 M N)
open RMA
/-- 给出子模系条件 -/
abbrev mvPIffHyperfilter (x: ∀ i, (M i).F):N.F := (U.sub35 Unit).mvPIffHyperfilter x
/-- 选取Φ满足SubAppH -/
theorem toRingEqMap (U':UFProd 𝒰 M' N') (φ: ∀ i, (M i).toSMS.Hom (M' i).toSMS)
    (h: ∀ᶠ i in (𝒰:Filter I), SubAppH (φ i)): ∃ Φ:N.toSMS.Hom N'.toSMS, SubAppH Φ ∧
      ∀ ι [Fintype ι] S, Φ.app ι (U.idlInc S) = U'.idlInc fun i => (φ i).app ι (S i) := by
  obtain ⟨π, hπ⟩ := SMS.Hom.app40 φ
  have hAppEqIdealInclusion: ∀ ι [Fintype ι] S, (U'.hom.comp π).app ι (SMS.prodSubmsSub S) = U'.idlInc fun i => (φ i).app ι (S i) :=
    fun ι _ S => congrArg _ (hπ ι S)
  obtain ⟨Φ, hΦ⟩ := U.hom.szBd (U'.hom.comp π) U.surj fun ι _ A B e => by
    obtain ⟨S, rfl⟩ := SMS.bijSub.2 A
    obtain ⟨T, rfl⟩ := SMS.bijSub.2 B
    rw [hAppEqIdealInclusion, hAppEqIdealInclusion, UFLeLim.idealInc19 U U' h e]
  have subringIdealInclusion: ∀ ι [Fintype ι] S, Φ.app ι (U.idlInc S) = U'.idlInc fun i => (φ i).app ι (S i) :=
    fun ι _ S => (hΦ ι _).trans (hAppEqIdealInclusion ι S)
  refine ⟨Φ, fun ι _ A => ?_, subringIdealInclusion⟩
  obtain ⟨S, rfl⟩ := U.surjComap A
  rw [subringIdealInclusion, U'.idealInc3, U.idealInc3]
  exact tendstoGtE (h.mono fun i hi => hi ι (S i))
/-- 选取b实现app等式 -/
theorem subEqApp {G:I → Type} [∀ i, Group (G i)] (a: ∀ i, AppD (G i) (M i)): ∃ b:AppD (∀ i, G i) N,
    ∀ g ι [Fintype ι] S, (b.hom g).app ι (U.idlInc S) = U.idlInc fun i => ((a i).hom (g i)).app ι (S i) := by
  choose Φ comapBdL hΦ using fun g: ∀ i, G i =>
    U.toRingEqMap U (fun i => (a i).hom (g i)) (.of_forall fun i => (a i).coneStep (g i))
  refine ⟨⟨⟨Φ, fun ι _ A => ?_, fun g h ι _ A => ?_⟩, comapBdL⟩, hΦ⟩ <;> obtain ⟨S, rfl⟩ := U.surjComap A
  · simp only [hΦ, Pi.one_apply, SMS.Action.one]
  · simp only [hΦ, Pi.mul_apply, SMS.Action.mul]
/-- 选取b实现app等式 -/
theorem appEqInc {G:Type} [Group G] (a: ∀ i, AppD G (M i)): ∃ b:AppD G N,
    ∀ g ι [Fintype ι] S, (b.hom g).app ι (U.idlInc S) = U.idlInc fun i => ((a i).hom g).app ι (S i) :=
  let ⟨b, hb⟩ := U.subEqApp a
  ⟨b.comapSm (Pi.constMonoidHom I G), fun g => hb fun _ => g⟩
/-- 选取D实现D.app等式 -/
theorem cls2 (U':UFProd 𝒰 M' N') (d: ∀ i, LaxHom (M i) (M' i)): ∃ D:LaxHom N N',
    ∀ ι [Fintype ι] S, D.app ι (U.idlInc S) = U'.idlInc fun i => (d i).app ι (S i) := by
  have pass: ∀ ι [Fintype ι], ∃ F:N.Sub ι →o N'.Sub ι, ∀ S, F (U.idlInc S) = U'.idlInc fun i => (d i).app ι (S i) :=
    fun ι _ => ((U.sub35 ι).injEqIsPushout (U'.sub35 ι) (fun i => (d i).app ι) 1 (.of_forall fun i =>
      ⟨((d i).app ι).mono, fun a b _ => by simp only [subCardEq, LaxHom.rank_app, one_mul, le_refl]⟩)).imp fun _ => And.left
  choose F hF using pass
  refine ⟨⟨F, fun ι _ A => ?_, fun ι _ => ?_, fun t A => ?_, fun t A => ?_, fun A B => ?_⟩, hF⟩
  · obtain ⟨S, rfl⟩ := U.surjComap A
    simp only [hF, idealInc3, LaxHom.rank_app]
  · rw [← U.idealIncEqTop, hF, ← U'.idealIncEqTop]
    exact congrArg _ (funext fun i => (d i).app_top ι)
  · obtain ⟨S, rfl⟩ := U.surjComap A
    rw [← idealInc4, hF, hF, ← idealInc4]
    exact U'.monotoneInc fun i => (d i).map_le t (S i)
  · obtain ⟨S, rfl⟩ := U.surjComap A
    rw [← idealInc6, hF, hF, ← idealInc6]
    exact U'.monotoneInc fun i => (d i).le_comap t (S i)
  · obtain ⟨S, rfl⟩ := U.surjComap A
    obtain ⟨T, rfl⟩ := U.surjComap B
    simp only [← idealInc12, hF, LaxHom.app_directSum]
/-- 化简证核对idlInc对秩的影响 -/
theorem idealInc31 {M₀:FMS.{u} R} (d: ∀ i, LaxHom M₀ (M i)) (ι:Type) [Fintype ι] (A:M₀.Sub ι) :
    rank (U.idlInc fun i => (d i).app ι A) = rank A := by simp only [U.idealInc3, LaxHom.rank_app, tendstoGtEqC]
/-- 由rank_app和A构造valPolyLe -/
def valPolyLe {M₀:FMS.{u} R} (d: ∀ i, LaxHom M₀ (M i)):LaxHom M₀ N where
  app ι _ := ⟨fun A => U.idlInc fun i => (d i).app ι A, fun _ _ h => U.monotoneInc fun i => ((d i).app ι).mono h⟩
  rank_app := U.idealInc31 d
  app_top ι _ := (congrArg U.idlInc (funext fun i => (d i).app_top ι)).trans U.idealIncEqTop
  map_le t A := (U.idealInc4 t _).ge.trans (U.monotoneInc fun i => (d i).map_le t A)
  le_comap t B := (U.monotoneInc fun i => (d i).le_comap t B).trans (U.idealInc6 t _).le
  app_directSum A B := (congrArg U.idlInc (funext fun i => (d i).app_directSum A B)).trans (U.idealInc12 _ _)
/-- 按定义，把app化为U.idlInc -/
theorem idealInc8 {M₀:FMS.{u} R} (d: ∀ i, LaxHom M₀ (M i)) (ι:Type) [Fintype ι] (A:M₀.Sub ι) :
    (U.valPolyLe d).app ι A = U.idlInc fun i => (d i).app ι A := rfl
/-- 验证子模系的L2F.FilterDist -/
theorem ofForallGt {M₀:FMS.{u} R} (d: ∀ i, LaxHom M₀ (M i)) (x:M₀.F):L2F.FilterDist 𝒰 fun i => (d i).mapF x :=
  .boxLim (.of_forall fun i => (d i).matEq2 x)
/-- 按定义证明appGt -/
theorem appGt {M₀:FMS.{u} R} (d: ∀ i, LaxHom M₀ (M i)) (x:M₀.F) :
    (U.valPolyLe d).mapF x = U.mvPIffHyperfilter fun i => (d i).mapF x :=
  (U.sub35 Unit).limFilterGt (fun i => (d i).app Unit) _ _ _ _ _ (fun _ => rfl) x
/-- 推出(U.valPolyLe d).SubApp2 a₀ b -/
theorem idealInclusionSubmSys {M₀:FMS.{u} R} (d: ∀ i, LaxHom M₀ (M i)) {G:Type} [Group G] {a₀:AppD G M₀}
    {a: ∀ i, AppD G (M i)} (h: ∀ i, (d i).SubApp2 a₀ (a i)) {b:AppD G N}
    (hb: ∀ g ι [Fintype ι] S, (b.hom g).app ι (U.idlInc S) = U.idlInc fun i => ((a i).hom g).app ι (S i)) :
    (U.valPolyLe d).SubApp2 a₀ b := fun g ι _ A => by
  rw [idealInc8, idealInc8, hb]; exact congrArg U.idlInc (funext fun i => h i g ι A)
/-- 以映射复合构造smsSub16 -/
def smsSub16 {M₀:FMS.{u} R} (φ: ∀ i, M₀.toSMS.Hom (M i).toSMS):M₀.toSMS.Hom N.toSMS := U.hom.comp (SMS.Hom.prodSubms2 φ)
/-- 按定义，把app化为U.idlInc -/
theorem appEqInc2 {M₀:FMS.{u} R} (φ: ∀ i, M₀.toSMS.Hom (M i).toSMS) (ι:Type) [Fintype ι] (A:M₀.Sub ι) :
    (U.smsSub16 φ).app ι A = U.idlInc fun i => (φ i).app ι A := rfl
/-- 改写得SubAppH (U.smsSub16 φ) -/
theorem monoInc {M₀:FMS.{u} R} {φ: ∀ i, M₀.toSMS.Hom (M i).toSMS}
    (h: ∀ᶠ i in (𝒰:Filter I), SubAppH (φ i)):SubAppH (U.smsSub16 φ) := fun ι _ A => by
  rw [appEqInc2, idealInc3, tendstoGtE (g := fun _ => rank A) (h.mono fun _ e => e ι A), tendstoGtEqC]
/-- 核验子模系中的mapF -/
theorem lim10 (U':UFProd 𝒰 M' N') (d: ∀ i, LaxHom (M i) (M' i)) {D:LaxHom N N'}
    (hD: ∀ ι [Fintype ι] S, D.app ι (U.idlInc S) = U'.idlInc fun i => (d i).app ι (S i)) {x: ∀ i, (M i).F}
    (hx:L2F.FilterDist 𝒰 x):D.mapF (U.mvPIffHyperfilter x) = U'.mvPIffHyperfilter fun i => (d i).mapF (x i) :=
  (U.sub35 Unit).clsGt (U'.sub35 Unit) (fun i => (d i).app Unit) _ _ _ _ _ (hD Unit) hx
/-- 验证srcEqLim -/
theorem srcEqLim {G:Type} [Group G] {b:AppD G N} {g:G} {φ: ∀ i, (M i).toSMS.Hom (M i).toSMS}
    (h: ∀ i, SubAppH (φ i)) (hb: ∀ S, (b.hom g).app Unit (U.idlInc S) = U.idlInc fun i => (φ i).app Unit (S i))
    {x: ∀ i, (M i).F} (hx:L2F.FilterDist 𝒰 x):b.lmIff g (U.mvPIffHyperfilter x) = U.mvPIffHyperfilter fun i => mapF (φ i) (h i Unit) (x i) :=
  (U.sub35 Unit).clsGt (U.sub35 Unit) _ (fun i => h i Unit) (fun i => (φ i).appEqTop) _ (b.logAbs g Unit)
    (b.hom g).appEqTop hb hx
end FMS.UFProd
end APF
end
end

/- P.M81617 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
universe u
open RMA
/-- 将dist化为距离 -/
theorem L2F.IsOpp.dist15 {L:Type*} [CRL L] {x x':L2F L} (h:L2F.IsOpp x x') (A:ℝ≥0) :
    dist x' (x'.truncate A) = dist x (x.truncate A) := by
  refine (sq_eq_sq₀ dist_nonneg dist_nonneg).1 ?_
  rw [L2F.distEqMax, L2F.distEqMax, h.castGtNeSec, integral_map (by fun_prop) (by fun_prop)]
  simp only [abs_neg]
section Lattice
variable {I:Type} {𝒰:Ultrafilter I} {L:I → Type u} [∀ i, CRL (L i)] {N:Type u} [CRL N]
  {x x': ∀ i, L2F (L i)}
/-- 由单调性得L2F.FilterDist 𝒰 x' -/
theorem L2F.FilterDist.topA (hx:L2F.FilterDist 𝒰 x) (h: ∀ i, L2F.IsOpp (x i) (x' i)):L2F.FilterDist 𝒰 x' := fun ε hε =>
  (hx ε hε).imp fun A e => e.mono fun i hi => ((h i).dist15 A).trans_le hi
/-- 由单调性得L2F.FilterDist 𝒰 x' -/
theorem L2F.FilterDist.rootLeConst (hx:L2F.FilterDist 𝒰 x) (h:Tendsto (fun i => dist (x i) (x' i)) 𝒰 (𝓝 0)) :
    L2F.FilterDist 𝒰 x' := .rootFilter fun _ hε =>
  ⟨x, hx, (h.eventually_le_const hε).mono fun _ hi => (dist_comm _ _).trans_le hi⟩
namespace CRL.UFProd
variable (U:CRL.UFProd 𝒰 L N)
/-- 核验子模系中的x' -/
theorem distEqZeroUniqueEq (hx:L2F.FilterDist 𝒰 x) (h:Tendsto (fun i => dist (x i) (x' i)) 𝒰 (𝓝 0)) :
    U.mvPIffHyperfilter x = U.mvPIffHyperfilter x' :=
  dist_eq_zero.1 (tendsto_nhds_unique (U.tendstoGtDist hx (hx.rootLeConst h)) h)
/-- 改写传递L2F.IsOpp条件 -/
theorem limConst (hx:L2F.FilterDist 𝒰 x) (h: ∀ i, L2F.IsOpp (x i) (x' i)):L2F.IsOpp (U.mvPIffHyperfilter x) (U.mvPIffHyperfilter x') := by
  rw [L2F.IsOpp, ← (U.limE hx (hx.topA h)).2, U.limsupMonoEq (y := fun _ => L2F.const 0) (.of_forall h),
    (U.const4 0).2, L2F.const2]
/-- 改写传递L2F.PairingsAt条件 -/
theorem cls6 (hx:L2F.FilterDist 𝒰 x) (hx':L2F.FilterDist 𝒰 x') {S: ∀ i, L i}
    (h: ∀ i, L2F.PairingsAt (x i) (x' i) (S i)):L2F.PairingsAt (U.mvPIffHyperfilter x) (U.mvPIffHyperfilter x') (U.cls S) := by
  rw [L2F.PairingsAt, ← (U.cls3 S).2]
  exact tendsto_nhds_unique ((U.tendstoGtLim (U.cls3 S).1 hx).add (U.tendstoGtLim (U.cls3 S).1 hx'))
    (tendsto_const_nhds.congr fun i => Eq.symm (h i))
end CRL.UFProd
end Lattice
namespace FMS
variable {R:Type} [CommRing R] {ι:Type} [Fintype ι]
/-- 逐点，把truncate化为sub49 -/
theorem stepIteEq3 {M:FMS.{u} R} (x:M.F) (A:ℝ≥0):(sub49 ι x).truncate A = sub49 ι (x.truncate A) := by
  refine L2F.ext (funext fun a => ?_)
  simp only [L2F.stepE, stepE9, apply_ite (SMS.Sub.pow ι), SMS.Sub.subEqTop3, SMS.Sub.subEqBot8]
/-- 双向比较，把幂化为下确界 -/
theorem sub177 {M:FMS.{u} R} {J:Sort*} (U:J → M.Sub Unit) :
    ((⨅ j, U j).pow ι:M.Sub ι) = ⨅ j, ((U j).pow ι:M.Sub ι) := by
  refine le_antisymm (le_iInf fun j => SMS.Sub.spanBd2 (iInf_le U j)) ?_
  rw [SMS.Sub.powEqReal]
  refine Finset.le_inf fun i _ => ?_
  rw [comapInf]
  exact iInf_mono fun j => by rw [SMS.Sub.powEqReal]; exact Finset.inf_le (Finset.mem_univ i)
section Pow
variable {I:Type} {𝒰:Ultrafilter I} {P:I → FMS.{u} R} {N:FMS.{u} R} {x: ∀ i, (P i).F}
/-- 改写传递L2F.FilterDist条件 -/
theorem posCardGt (hx:L2F.FilterDist 𝒰 x):L2F.FilterDist 𝒰 fun i => sub49 ι (x i) := fun ε hε => by
  have pos:0 < √(Fintype.card ι:ℝ)+1 := by positivity
  obtain ⟨A, hA⟩ := hx (ε/(√(Fintype.card ι:ℝ)+1)) (by positivity)
  refine ⟨A, hA.mono fun i hi => ?_⟩
  rw [stepIteEq3]
  refine (L2F.distBd67 _ _ _ _ _ _ _).trans ?_
  rw [le_div_iff₀ pos] at hi
  linarith [dist_nonneg (x := x i) (y := (x i).truncate A)]
/-- 用外延性求sub49的值 -/
theorem UFProd.subPowGt (U:UFProd 𝒰 P N) (hx:L2F.FilterDist 𝒰 x) :
    sub49 ι (U.mvPIffHyperfilter x) = (U.sub35 ι).mvPIffHyperfilter fun i => sub49 ι (x i) := by
  refine L2F.ext (funext fun a => ?_)
  rw [stepE9, CRL.UFProd.stepEqIio _ hx, CRL.UFProd.stepEqIio _ (posCardGt hx)]
  simp only [sub177, UFProd.clsEqInc, stepE9, U.idealInc9]
end Pow
/-- 化简比较dist的取值 -/
theorem LaxHom.distBd241 {M N:FMS.{u} R} {d:LaxHom M N} {V:M.F} {V':N.F} (topA:L2F.IsOpp (d.mapF V) V')
    (comapBdL: ∀ x, L2F.stepCan (d.mapF V) V' (d.mapF x)) (lowE: ∀ x, cPair (d.mapF x) (d.mapF V) = cPair x V) (x y:M.F)
    (t:ℝ≥0):dist (d.mapF x) (d.mapF y) ≤ dist (APF.RMA.box x (t • V)) (APF.RMA.box y (t • V)) := by
  have box: ∀ z, d.mapF (APF.RMA.box z (t • V)) = (APF.RMA.box (d.mapF z) (t • d.mapF V)) := fun z => by
    rw [d.contContEq, d.contContEq2]
    rw [d.contContEq2, matE2, matE2, lowE]
  rw [← (topA.smul t).distBd (topA.smulStepH (comapBdL x) t) (topA.smulStepH (comapBdL y) t), ← box, ← box]
  simpa using d.lipschitzWith2.dist_le_mul _ _
/-- 由boxMidEqL推得tendstoGeDist3 -/
theorem tendstoGeDist3 {M:FMS.{u} R} (V x y:M.F):Tendsto (fun r:ℝ≥0 => dist (APF.RMA.box (r • V) x) (APF.RMA.box (r • V) y))
    atTop (𝓝 (⨅ t:ℝ≥0, dist (APF.RMA.box x (t • V)) (APF.RMA.box y (t • V)))) := by
  simp only [boxMidEqL _ x, boxMidEqL _ y]
  exact tendsto_atTop_ciInf (antitoneGeDist V x y) ⟨0, by rintro _ ⟨t, rfl⟩; exact dist_nonneg⟩
section Limit
variable {M N:FMS.{u} R} {I:Type} {𝒰:Ultrafilter I} {C:I → M.AntiD} (U:UFProd 𝒰 (fun i => (C i).grA) N)
  {V:M.F} {v: ∀ i, Fin (C i).n → ℝ}
  (opTgt:Tendsto (fun i => dist ((C i).stepH4 V) ((C i).univTop (v i))) 𝒰 (𝓝 0))
include opTgt
/-- 验证子模系的L2F.FilterDist -/
theorem powGt52:L2F.FilterDist 𝒰 fun i => (C i).univTop (v i) :=
  (UFProd.ofForallGt (fun i => (C i).valPolyLe) V).rootLeConst opTgt
/-- 验证差满足L2F.FilterDist -/
theorem topGt4:L2F.FilterDist 𝒰 fun i => (C i).univTop fun j => -v i j :=
  (powGt52 opTgt).topA fun i => (C i).matRangeGt (v i)
/-- 核验子模系中的valPolyLe -/
theorem UFProd.appGtGt2:(U.valPolyLe fun i => (C i).valPolyLe).mapF V = U.mvPIffHyperfilter fun i => (C i).univTop (v i) :=
  (U.appGt _ V).trans ((U.sub35 Unit).distEqZeroUniqueEq (UFProd.ofForallGt _ V) opTgt)
/-- 改写验证L2F.PairingsAt -/
theorem UFProd.topGtClsGt (S:M.Sub ι):L2F.PairingsAt (sub49 ι ((U.valPolyLe fun i => (C i).valPolyLe).mapF V))
    (sub49 ι (U.mvPIffHyperfilter fun i => (C i).univTop fun j => -v i j)) ((U.valPolyLe fun i => (C i).valPolyLe).app ι S) := by
  rw [U.appGtGt2 opTgt, U.subPowGt (powGt52 opTgt), U.subPowGt (topGt4 opTgt)]
  exact (U.sub35 ι).cls6 (posCardGt (powGt52 opTgt)) (posCardGt (topGt4 opTgt))
    fun i => (C i).stepLeTotalGt2 (v i) S
/-- 构造TopSuccLe所需见证 -/
theorem UFProd.lamGtTopGt (hC: ∀ i j, (C i).c j = ⊤ ∨ (C i).c j = ⊥ ∨ ∃ t, (C i).c j = V.step t) :
    TopSuccLe (U.valPolyLe fun i => (C i).valPolyLe) V (U.mvPIffHyperfilter fun i => (C i).univTop fun j => -v i j) := by
  have lamGt := UFProd.ofForallGt (𝒰 := 𝒰) fun i => (C i).valPolyLe
  have topA:L2F.IsOpp ((U.valPolyLe fun i => (C i).valPolyLe).mapF V) (U.mvPIffHyperfilter fun i => (C i).univTop fun j => -v i j) := by
    rw [U.appGtGt2 opTgt]
    exact (U.sub35 Unit).limConst (powGt52 opTgt) fun i => (C i).matRangeGt (v i)
  have comapBdL: ∀ x, L2F.stepCan ((U.valPolyLe fun i => (C i).valPolyLe).mapF V) (U.mvPIffHyperfilter fun i => (C i).univTop fun j => -v i j)
      ((U.valPolyLe fun i => (C i).valPolyLe).mapF x) := fun x a => by
    rw [U.appGtGt2 opTgt]
    exact (U.sub35 Unit).cls6 (powGt52 opTgt) (topGt4 opTgt)
      fun i => (C i).stepLeTotalGt (v i) (x.step a)
  have lowE: ∀ x, cPair ((U.valPolyLe fun i => (C i).valPolyLe).mapF x) ((U.valPolyLe fun i => (C i).valPolyLe).mapF V) = cPair x V :=
    fun x => by
      rw [U.appGt, U.appGt]
      exact tendsto_nhds_unique ((U.sub35 Unit).tendstoGtLim (lamGt x) (lamGt V))
        (tendsto_const_nhds.congr fun i => ((C i).matE371 (hC i) x).symm)
  refine ⟨topA, comapBdL, lowE, fun x y => ?_⟩
  convert tendstoGeDist3 V x y using 2
  refine le_antisymm (le_ciInf (LaxHom.distBd241 topA comapBdL lowE x y)) ?_
  rw [U.appGt, U.appGt]
  exact ge_of_tendsto' ((U.sub35 Unit).tendstoGtDist (lamGt x) (lamGt y)) fun i => (C i).distGe (hC i) x y
end Limit
/-- 选取C满足有界条件 -/
theorem ufLeTop2 (M:FMS.{u} R) (V:M.F) {G:Type} [Group G] (a:AppD G M)
    (hV: ∀ g, a.lmIff g V = V): ∃ (C:ℕ → M.AntiD) (𝒰:Ultrafilter ℕ) (N:FMS.{u} R)
      (U:UFProd 𝒰 (fun i => (C i).grA) N) (V':N.F) (b:AppD G N),
      (∀ i j, (C i).c j = ⊤ ∨ (C i).c j = ⊥ ∨ ∃ t, (C i).c j = V.step t) ∧ (𝒰:Filter ℕ) ≤ atTop ∧
      TopSuccLe (U.valPolyLe fun i => (C i).valPolyLe) V V' ∧ (U.valPolyLe fun i => (C i).valPolyLe).SubApp2 a b ∧
      (∀ g, b.lmIff g V' = V') ∧
      ∀ ι [Fintype ι] (S:M.Sub ι), L2F.PairingsAt (sub49 ι ((U.valPolyLe fun i => (C i).valPolyLe).mapF V)) (sub49 ι V')
        ((U.valPolyLe fun i => (C i).valPolyLe).app ι S) := by
  choose C v hC lt using fun i:ℕ => stepStrictBd V (Nat.one_div_pos_of_nat (α := ℝ) (n := i))
  have le:(hyperfilter ℕ:Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  have opTgt:Tendsto (fun i => dist ((C i).stepH4 V) ((C i).univTop (v i))) (hyperfilter ℕ) (𝓝 0) :=
    (squeeze_zero (fun _ => dist_nonneg) (fun i => (lt i).le) tendsto_one_div_add_atTop_nhds_zero_nat).mono_left le
  obtain ⟨N, ⟨U⟩⟩ := subGt (hyperfilter ℕ) (fun i => (C i).grA) M.mass fun i => (C i).valPolyLe.eNNRealLeMetric.le
  have fix: ∀ i g j, (a.hom g).app Unit ((C i).c j) = (C i).c j := fun i g j => by
    rcases hC i j with e | e | ⟨t, e⟩ <;> rw [e]
    exacts [(a.hom g).appEqTop, (a.hom g).appEqBot, congrArg (·.step t) (hV g)]
  choose b zMod_5 lift using fun i => (C i).subEqApp a (fix i)
  obtain ⟨β, hβ⟩ := U.appEqInc b
  refine ⟨C, hyperfilter ℕ, N, U, _, β, hC, le, U.lamGtTopGt opTgt hC, U.idealInclusionSubmSys _ zMod_5 hβ, fun g => ?_,
    fun ι _ => U.topGtClsGt opTgt⟩
  rw [U.srcEqLim (fun i => (b i).coneStep g) (hβ g Unit) (topGt4 opTgt)]
  exact congrArg U.mvPIffHyperfilter (funext fun i => (C i).injAppEq (fix i) (lift i) g _)
end FMS
end APF
end
end

/- P.M57263 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
universe u
namespace FMS
variable {R:Type} [CommRing R]
open RMA
/-- 选取C满足有界条件 -/
theorem ufLeTop (M:FMS.{u} R) (V:M.F) {G:Type} [Group G] (a:AppD G M)
    (hV: ∀ g, a.lmIff g V = V): ∃ (C:ℕ → M.AntiD) (𝒰:Ultrafilter ℕ) (N:FMS.{u} R)
      (U:UFProd 𝒰 (fun i => (C i).grA) N) (V':N.F) (b:AppD G N),
      (∀ i j, (C i).c j = ⊤ ∨ (C i).c j = ⊥ ∨ ∃ t, (C i).c j = V.step t) ∧ (𝒰:Filter ℕ) ≤ atTop ∧
      TopSuccLe (U.valPolyLe fun i => (C i).valPolyLe) V V' ∧ (U.valPolyLe fun i => (C i).valPolyLe).SubApp2 a b ∧
      (∀ g, b.lmIff g V' = V') ∧
      ∀ ι [Fintype ι] (S:M.Sub ι), L2F.PairingsAt (sub49 ι ((U.valPolyLe fun i => (C i).valPolyLe).mapF V)) (sub49 ι V')
        ((U.valPolyLe fun i => (C i).valPolyLe).app ι S) := ufLeTop2 M V a hV
/-- 改写传递L2F.IsOpp条件 -/
theorem UFProd.mat124 {M N:FMS.{u} R} {I:Type} {𝒰:Ultrafilter I} {P:I → FMS.{u} R}
    (U:UFProd 𝒰 P N) (d: ∀ i, LaxHom M (P i)) {n n':M.F}
    (h: ∀ᶠ i in (𝒰:Filter I), L2F.IsOpp ((d i).mapF n) ((d i).mapF n')) :
    L2F.IsOpp ((U.valPolyLe d).mapF n) ((U.valPolyLe d).mapF n') := by
  rw [L2F.IsOpp, U.appGt, U.appGt, ← ((U.sub35 Unit).limE (UFProd.ofForallGt d n) (UFProd.ofForallGt d n')).2,
    (U.sub35 Unit).limsupMonoEq (y := fun _ => L2F.const 0) h, ((U.sub35 Unit).const4 0).2, L2F.const2]
/-- 选取N满足TopSuccLe -/
theorem exSub (M:FMS.{u} R) (V:M.F) {G:Type} [Group G] (a:AppD G M)
    (hV: ∀ g, a.lmIff g V = V): ∃ (N:FMS.{u} R) (d:LaxHom M N) (V':N.F) (b:AppD G N),
      TopSuccLe d V V' ∧ d.SubApp2 a b ∧ (∀ g, b.lmIff g V' = V') ∧
      (∀ n n':M.F, L2F.IsOpp n n' → L2F.stepCan n n' V → L2F.IsOpp (d.mapF n) (d.mapF n')) ∧
      ∀ ι [Fintype ι] (S:M.Sub ι), L2F.PairingsAt (sub49 ι (d.mapF V)) (sub49 ι V') (d.app ι S) := by
  obtain ⟨C, 𝒰, N, U, V', b, hC, -, h₁, h₂, h₃, h₄⟩ := ufLeTop M V a hV
  refine ⟨N, _, V', b, h₁, h₂, h₃, fun n n' h hk => U.mat124 _ (.of_forall fun i => ?_), h₄⟩
  refine (C i).stepH8 h fun j => ?_
  rcases hC i j with e | e | ⟨t, e⟩ <;> rw [e]
  exacts [h.supInc.2.1, h.supInc.1, hk t]
/-- 组合AppD数据得到triv -/
def AppD.triv (G:Type) [Group G] (M:FMS.{u} R):AppD G M :=
  ⟨⟨fun _ => SMS.Hom.idA _, fun _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩, fun _ _ _ _ => rfl⟩
/-- 选取N使TopSuccLe d V V' -/
theorem exExTriv (M:FMS.{u} R) (V:M.F) :
    ∃ (N:FMS.{u} R) (d:LaxHom M N) (V':N.F), TopSuccLe d V V' :=
  let ⟨N, d, V', _, h, _⟩ := exSub M V (AppD.triv Unit M) fun _ => rfl
  ⟨N, d, V', h⟩
namespace TopSuccLe
variable {M N:FMS.{u} R} {d:LaxHom M N} {V:M.F} {V':N.F} (h:TopSuccLe d V V')
include h
/-- 改写证mapF与box换序 -/
theorem matLowEq (x:M.F) (t:ℝ≥0):d.mapF (APF.RMA.box x (t • V)) = (APF.RMA.box (d.mapF x) (t • d.mapF V)) := by
  rw [d.contContEq, d.contContEq2]
  rw [d.contContEq2, matE2, matE2, h.lowE]
/-- 把距离化为下确界 -/
theorem dist59 (x y:M.F):dist (d.mapF x) (d.mapF y) = ⨅ t:ℝ≥0, dist (APF.RMA.box x (t • V)) (APF.RMA.box y (t • V)) :=
  tendsto_nhds_unique (h.dist_eq x y) (tendstoGeDist3 V x y)
/-- 化简证映射后距离不变 -/
theorem dist6 {x y:M.F} (e:cPair V (APF.RMA.box x y) = cPair V x+cPair V y):dist (d.mapF x) (d.mapF y) = dist x y := by
  have flat: ∀ t:ℝ≥0, dist (APF.RMA.box x (t • V)) (APF.RMA.box y (t • V)) = dist x y := fun t =>
    dist54 (by simp only [mat4, e, mul_add])
  simp only [h.dist59, flat, ciInf_const]
end TopSuccLe
/-- 将cPair值化为cPair x y -/
theorem AntiD.dist6 {M:FMS.{u} R} (C:M.AntiD) {V x y:M.F}
    (hC: ∀ j, C.c j = ⊤ ∨ C.c j = ⊥ ∨ ∃ a, C.c j = V.step a) (e:cPair V (APF.RMA.box x y) = cPair V x+cPair V y) :
    cPair (C.stepH4 x) (C.stepH4 y) = cPair x y := by
  have flat: ∀ t:ℝ≥0, dist (APF.RMA.box x (t • V)) (APF.RMA.box y (t • V)) = dist x y := fun t =>
    dist54 (by simp only [mat4, e, mul_add])
  have ge := C.distGe hC x y
  simp only [flat, ciInf_const] at ge
  have eq:dist (C.valPolyLe.mapF x) (C.valPolyLe.mapF y) = dist x y :=
    le_antisymm (by simpa using C.valPolyLe.lipschitzWith2.dist_le_mul x y) ge
  rw [← C.appGt, ← C.appGt, cPair, cPair, eq, C.valPolyLe.matIdEq3, C.valPolyLe.matIdEq3]
/-- 将dist值化为dist x y -/
theorem dist62 {M:FMS.{u} R} {V x y:M.F} (e:cPair V (APF.RMA.box x y) = cPair V x+cPair V y) (t:ℝ≥0) :
    dist (APF.RMA.box x (t • V)) (APF.RMA.box y (t • V)) = dist x y :=
  dist54 (by simp only [mat4, e, mul_add])
end FMS
end APF
end
end

/- P.M75980 -/
section
open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
/-- 取toL2F为L2F.ofIsFil f h -/
def IsL2Fil.toL2F {L:Type*} [CRL L] {f:ℝ → L} (h:IsL2Fil f):L2F L := L2F.ofIsFil f h
/-- 按定义得h.toL2F.step a=f a -/
@[simp] theorem IsL2Fil.stepEqApp {L:Type*} [CRL L] {f:ℝ → L} (h:IsL2Fil f) (a:ℝ):h.toL2F.step a = f a := rfl
namespace BinFm
variable {K:Type} [Field K] {M:FMS.{0} K}
open Classical in
/-- 用下确界定义piSp -/
def piSp {J:Type} [Fintype J] (A:J → M.Sub Unit):M.Sub J :=
  ⨅ j, (A j).comap fun (_:Unit) i => if i = j then 1 else 0
/-- 定义IntStep -/
def IntStep (z:M.F) (R:ℕ):Prop :=
  (∀ a, z.step a = z.step (⌈a⌉ : ℤ)) ∧ z.step (-R) = ⊤ ∧ z.step (R+1) = ⊥
/-- 取二元型滤过中的discretize -/
def roundedTruncation (R:ℕ) (z:M.F):M.F := (z.truncate R).discretize 1 0 one_pos
section Ring
variable {A:Type} [CommRing A] {B:Type} [CommRing B]
/-- 取值为C (g i 0)*X+C (g i 1) -/
def rowPoly (g:Matrix (Fin 2) (Fin 2) A) (i:Fin 2):A[X] := C (g i 0)*X+C (g i 1)
/-- 用系数定义symMat -/
def symMat (g:Matrix (Fin 2) (Fin 2) A) (e:ℕ):Matrix (Fin e) (Fin e) A := fun i j =>
  (rowPoly g 0^(j:ℕ)*rowPoly g 1^(e-1-j)).coeff i
/-- 用积定义monomialRow -/
def monomialRow (p:A × A) (e:ℕ):Matrix Unit (Fin e) A := fun _ i => p.1^(i:ℕ)*p.2^(e-1-i)
/-- 取值为(q*X^(i:ℕ)).coeff r -/
def polyMat (q:A[X]) (e e':ℕ):Matrix (Fin e') (Fin e) A := fun r i => (q*X^(i:ℕ)).coeff r
/-- 用和定义linMat -/
def linMat (α β:A) (e:ℕ):Matrix (Fin (e+1)) (Fin e) A := fun i j =>
  (if (i:ℕ) = j+1 then α else 0)+if (i:ℕ) = j then β else 0
/-- 按条件分段定义trunc -/
def trunc (A:Type) [CommRing A] (q e:ℕ):Matrix (Fin q) (Fin e) A := fun i j => if (i:ℕ) = j then 1 else 0
/-- 按条件分段定义coordA -/
def coordA (A:Type) [CommRing A] (e i:ℕ):Matrix Unit (Fin e) A := fun _ j => if (j:ℕ) = i then 1 else 0
end Ring
/-- 用相反数定义oneMat -/
def oneMat (g:Matrix (Fin 2) (Fin 2) K):K × K := (-g 0 1, g 0 0)
/-- 由s.elim构造toZeroMat -/
def toZeroMat (s:OnePoint K):Matrix (Fin 2) (Fin 2) K := s.elim !![0, 1; -1, 0] fun a => !![1, -a; 0, 1]
/-- 由s.elim构造homCoords -/
def homCoords (s:OnePoint K):K × K := s.elim (1, 0) fun a => (a, 1)
/-- 用逆元定义mat66 -/
def mat66 (g:Matrix (Fin 2) (Fin 2) K) (q e:ℕ):Matrix (Fin q) (Fin e) K := trunc K q e*(symMat g e)⁻¹
/-- Frobenius含q及q_pos -/
structure Frobenius (K:Type) [Field K] where
  q:ℕ
  q_pos:0 < q
  φ:K ≃+* K
  apply_eq_pow: ∀ x, φ x = x^q
  poly: ∀ s, (X-C s)^q = X^q-C (φ s)
namespace Frobenius
/-- 以1为首项构造ackMem -/
def ackMem (K:Type) [Field K]:Frobenius K := ⟨1, one_pos, RingEquiv.refl K, by simp, by simp⟩
/-- 以p为首项构造ofPerfectRing -/
def ofPerfectRing (K:Type) [Field K] (p:ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]:Frobenius K :=
  ⟨p, (Fact.out:p.Prime).pos, frobeniusEquiv K p, fun _ => rfl, fun s => by
    rw [sub_pow_char, ← C_pow]; rfl⟩
variable (Λ:Frobenius K)
/-- 取Q为Λ.q^f:ℕ -/
def Q (f:ℕ):ℝ≥0 := (Λ.q^f:ℕ)
/-- 取值为OnePoint.map Λ.φ^[f] -/
def up (f:ℕ):OnePoint K → OnePoint K := OnePoint.map Λ.φ^[f]
/-- 用幂定义down -/
def down (f:ℕ):OnePoint K → OnePoint K := OnePoint.map Λ.φ.symm^[f]
/-- 展开证转换数域得0<Λ.Q f -/
theorem starPos (f:ℕ):0 < Λ.Q f := by
  unfold Q; exact_mod_cast pow_pos Λ.q_pos f
end Frobenius
end BinFm
end APF
end
end

/- P.M85138 -/
section
open Polynomial Matrix
open scoped BigOperators
noncomputable section
namespace APF.BinFm.ValNat
variable {A:Type} [CommRing A]
/-- 取prodGt为f.coeff i -/
def prodGt (e:ℕ) (f:A[X]):Fin e → A := fun i => f.coeff i
/-- 用外延性，将系数和化为f -/
theorem coeffEqF2 {f:A[X]} {e:ℕ} (hf:f.degree < e) :
    ∑ i:Fin e, C (f.coeff i)*X^(i:ℕ) = f := by
  rw [Fin.sum_univ_eq_sum_range (fun i => C (f.coeff i)*X^i)]
  ext n
  simp only [finsetSum_coeff, coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_range]
  split_ifs with h
  · rfl
  · exact (coeff_eq_zero_of_degree_lt (hf.trans_le (by exact_mod_cast not_lt.1 h))).symm
/-- 用e+m:ℕ控制次数 -/
theorem degLtAdd {q f:A[X]} {m e:ℕ} (hq:q.natDegree ≤ m) (hf:f.degree < e) :
    (q*f).degree < (e+m:ℕ) := by
  refine (degree_mul_le q f).trans_lt ?_
  rw [Nat.cast_add, add_comm (e:WithBot ℕ)]
  exact (add_le_add_left (degree_le_of_natDegree_le hq) _).trans_lt (WithBot.add_lt_add_left (by simp) hf)
/-- 用e控制次数 -/
theorem degLtE3 {e:ℕ} (i:Fin e):(X^(i:ℕ):A[X]).degree < e :=
  (degree_X_pow_le _).trans_lt (by exact_mod_cast i.2)
/-- 逐项，将积写作prodGt值 -/
theorem matEqProdGt (q:A[X]) {f:A[X]} {e:ℕ} (hf:f.degree < e) (e':ℕ) :
    polyMat q e e' *ᵥ prodGt e f = prodGt e' (q*f) := by
  funext r
  conv_rhs => rw [← coeffEqF2 hf]
  simp only [mulVec, dotProduct, polyMat, prodGt, Finset.mul_sum, finsetSum_coeff, mul_left_comm q, coeff_C_mul]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _
/-- 推出(rowPoly g i).natDegree≤1 -/
theorem natLeOne2 (g:Matrix (Fin 2) (Fin 2) A) (i:Fin 2):(rowPoly g i).natDegree ≤ 1 := natDegree_linear_le
/-- 推出(rowPoly g i^n).natDegree≤n -/
theorem natLeN (g:Matrix (Fin 2) (Fin 2) A) (i:Fin 2) (n:ℕ):(rowPoly g i^n).natDegree ≤ n := by
  simpa using natDegree_pow_le_of_le n (natLeOne2 g i)
/-- 用e控制次数 -/
theorem matLtE (g:Matrix (Fin 2) (Fin 2) A) {e:ℕ} (j:Fin e) :
    (rowPoly g 0^(j:ℕ)*rowPoly g 1^(e-1-j)).degree < e := by
  refine degree_le_natDegree.trans_lt (Nat.cast_lt.2 (natDegree_mul_le.trans_lt ?_))
  have h₀ := natLeN g 0 j
  have h₁ := natLeN g 1 (e-1-j)
  omega
/-- 选取f控制f.degree -/
theorem degEqProdGt {e:ℕ} (x:Fin e → A): ∃ f:A[X], f.degree < e ∧ x = prodGt e f := by
  refine ⟨∑ i, C (x i)*X^(i:ℕ), ?_, funext fun i => ?_⟩
  · refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe e)).2 fun i _ => ?_)
    exact (degree_C_mul_X_pow_le _ _).trans_lt (Nat.cast_lt.2 i.2)
  · simp [prodGt, Fin.val_inj]
/-- 逐项得f=f' -/
theorem fId4 {e:ℕ} {f f':A[X]} (hf:f.degree < e) (hf':f'.degree < e)
    (h:prodGt e f = prodGt e f'):f = f' := by
  rw [← coeffEqF2 hf, ← coeffEqF2 hf']
  exact Finset.sum_congr rfl fun i _ => congrArg (C · * _) (congrFun h i)
/-- 用求值定义val -/
def val (p:A × A) (d:ℕ) (f:A[X]):A := MvPolynomial.eval ![p.1, p.2] (f.homogenize d)
/-- 将val p d f展开为系数和 -/
theorem range11 (p:A × A) (d:ℕ) (f:A[X]) :
    val p d f = ∑ i:Fin (d+1), p.1^(i:ℕ)*p.2^(d-i)*f.coeff i := by
  rw [Fin.sum_univ_eq_sum_range (fun i => p.1^i*p.2^(d-i)*f.coeff i), val, homogenize, map_sum,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [MvPolynomial.eval_monomial, Finsupp.prod_fintype, mul_comm]
/-- 证明val保持乘法 -/
theorem algMap2 (p:A × A) {f f':A[X]} {d d':ℕ} (h:f.natDegree ≤ d) (h':f'.natDegree ≤ d') :
    val p (d+d') (f*f') = val p d f*val p d' f' := by
  rw [val, homogenize_mul _ _ h h', map_mul, val, val]
/-- 环化简，将val化为和 -/
theorem matMatEqAdd (p:A × A) (g:Matrix (Fin 2) (Fin 2) A) (i:Fin 2) :
    val p 1 (rowPoly g i) = g i 0*p.1+g i 1*p.2 := by
  simp [range11, rowPoly, coeff_X, coeff_C]
  ring
/-- 对n归纳，将val化为幂 -/
theorem matMatEqPow (p:A × A) (g:Matrix (Fin 2) (Fin 2) A) (i:Fin 2) (n:ℕ) :
    val p n (rowPoly g i^n) = (g i 0*p.1+g i 1*p.2)^n := by
  induction n with
  | zero => simp [range11]
  | succ n ih => rw [pow_succ, algMap2 p (natLeN g i n) (natLeOne2 g i), ih, matMatEqAdd, pow_succ]
/-- 把映射化为rowPoly -/
theorem matMatE {B:Type} [CommRing B] (φ:A →+* B) (g:Matrix (Fin 2) (Fin 2) A) (i:Fin 2) :
    (rowPoly g i).map φ = rowPoly (g.map φ) i := by
  simp [rowPoly]
/-- 用外延性，把映射化为symMat -/
theorem mat35 {B:Type} [CommRing B] (φ:A →+* B) (g:Matrix (Fin 2) (Fin 2) A) (e:ℕ) :
    (symMat g e).map φ = symMat (g.map φ) e := by
  ext i j
  simp only [Matrix.map_apply, symMat, ← matMatE, ← Polynomial.map_pow, ← Polynomial.map_mul, coeff_map]
/-- 将积写作monomialRow值 -/
theorem mat38 (γ:Matrix (Fin 2) (Fin 2) A) (p:A × A) (e:ℕ):monomialRow p e*symMat γ e =
    monomialRow (γ 0 0*p.1+γ 0 1*p.2, γ 1 0*p.1+γ 1 1*p.2) e := by
  ext u j
  obtain ⟨d, rfl⟩: ∃ d, e = d+1 := ⟨e-1, by have := j.2; omega⟩
  have h := algMap2 p (natLeN γ 0 j) (natLeN γ 1 (d-j))
  rw [matMatEqPow, matMatEqPow, Nat.add_sub_cancel' (Nat.lt_succ_iff.1 j.2), range11] at h
  exact h
/-- 逐项，将积写作prodGt值 -/
theorem matEqProdGt2 (g:Matrix (Fin 2) (Fin 2) A) {e:ℕ} (y:Fin e → A) :
    symMat g e *ᵥ y = prodGt e (∑ j, C (y j)*(rowPoly g 0^(j:ℕ)*rowPoly g 1^(e-1-j))) := by
  funext i
  simp only [mulVec, dotProduct, symMat, prodGt, finsetSum_coeff, coeff_C_mul]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _
/-- 环化简，将rowPoly化为和 -/
theorem matMatE2 (g γ:Matrix (Fin 2) (Fin 2) A) (i:Fin 2) :
    rowPoly (g*γ) i = C (g i 0)*rowPoly γ 0+C (g i 1)*rowPoly γ 1 := by
  simp only [rowPoly, Matrix.mul_apply, Fin.sum_univ_two, map_add, map_mul]
  ring
/-- 逐点证symMat保持乘法 -/
theorem matE16 (g γ:Matrix (Fin 2) (Fin 2) A) (e:ℕ):symMat (g*γ) e = symMat γ e*symMat g e := by
  ext i j
  have h := congrFun₂ (mat38 (g.map C) (rowPoly γ 0, rowPoly γ 1) e) () j
  simp only [← mat35, monomialRow, Matrix.mul_apply, Matrix.map_apply, ← matMatE2] at h
  rw [symMat, ← h, finsetSum_coeff, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun m _ => coeff_mul_C _ _ _
/-- 用外延性证symMat为一 -/
theorem matEqOne3 (e:ℕ):symMat (1:Matrix (Fin 2) (Fin 2) A) e = 1 := by
  ext i j
  simp [symMat, rowPoly, coeff_X_pow, Matrix.one_apply, Fin.ext_iff]
/-- 由同余性证行列式非零 -/
theorem matNeZero2 {K:Type} [Field K] {g:Matrix (Fin 2) (Fin 2) K} (hg:g.det ≠ 0) (e:ℕ) :
    (symMat g e).det ≠ 0 := by
  have h := congrArg det (matE16 g g⁻¹ e)
  rw [Matrix.mul_nonsing_inv g hg.isUnit, matEqOne3, det_one, det_mul] at h
  exact right_ne_zero_of_mul (h ▸ one_ne_zero)
end APF.BinFm.ValNat
end
end

/- P.M76010 -/
section
open Polynomial Matrix Module
open scoped BigOperators
noncomputable section
namespace APF.BinFm.ValNat
variable {K:Type} [Field K]
/-- 整数运算证t.mulVec为满射 -/
theorem surjVec2 {ι κ μ:Type} [Fintype ι] [Fintype κ] [Fintype μ] {s:Matrix κ ι K} {t:Matrix μ κ K}
    (h: ∀ x, t *ᵥ x = 0 → ∃ y, s *ᵥ y = x) (hc:Fintype.card ι+Fintype.card μ ≤ Fintype.card κ) :
    Function.Surjective t.mulVec := by
  have h₁ := t.mulVecLin.finrank_range_add_finrank_ker
  have h₂:finrank K (LinearMap.ker t.mulVecLin) ≤ finrank K (LinearMap.range s.mulVecLin) :=
    Submodule.finrank_mono fun x hx => h x hx
  have h₃ := s.mulVecLin.finrank_range_le
  have h₄ := (LinearMap.range t.mulVecLin).finrank_le
  rw [finrank_fintype_fun_eq_card] at h₁ h₃ h₄
  refine LinearMap.range_eq_top.1 (Submodule.eq_top_of_finrank_eq (S := LinearMap.range t.mulVecLin) ?_)
  rw [finrank_fintype_fun_eq_card]
  omega
/-- 整数运算得∃y,s*ᵥ y=x -/
theorem xE61 {ι κ μ:Type} [Fintype ι] [Fintype κ] [Fintype μ] {s:Matrix κ ι K} {t:Matrix μ κ K}
    (h₀:t*s = 0) (hs: ∀ y, s *ᵥ y = 0 → y = 0) (ht:Function.Surjective t.mulVec)
    (hc:Fintype.card κ ≤ Fintype.card ι+Fintype.card μ) (x:κ → K) (hx:t *ᵥ x = 0): ∃ y, s *ᵥ y = x := by
  have h₁ := t.mulVecLin.finrank_range_add_finrank_ker
  have h₂ := s.mulVecLin.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.2 ht, finrank_top, finrank_fintype_fun_eq_card, finrank_fintype_fun_eq_card] at h₁
  rw [LinearMap.ker_eq_bot'.2 hs, finrank_bot, finrank_fintype_fun_eq_card] at h₂
  have hle:LinearMap.range s.mulVecLin ≤ LinearMap.ker t.mulVecLin := by
    rintro _ ⟨y, rfl⟩
    change t *ᵥ (s *ᵥ y) = 0
    rw [mulVec_mulVec, h₀, zero_mulVec]
  exact (Submodule.eq_of_le_of_finrank_le hle (by omega)).ge hx
section One
variable {g:Matrix (Fin 2) (Fin 2) K}
/-- 核对积与trunc K q e*ᵥ y相等 -/
theorem matEqTrunc5 (hg:g.det ≠ 0) (q:ℕ) {e:ℕ} (y:Fin e → K) :
    mat66 g q e *ᵥ (symMat g e *ᵥ y) = trunc K q e *ᵥ y := by
  rw [mat66, mulVec_mulVec, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (matNeZero2 hg e).isUnit, Matrix.mul_one]
/-- 化简证积为零的判据 -/
theorem valEqZero474 {q e:ℕ} {y:Fin e → K}:trunc K q e *ᵥ y = 0 ↔ ∀ j:Fin e, j < q → y j = 0 := by
  simp only [funext_iff, mulVec, dotProduct, trunc, ite_mul, one_mul, zero_mul, Pi.zero_apply]
  constructor
  · intro h j hj
    simpa [Fin.val_inj] using h ⟨j, hj⟩
  · exact fun h i => Finset.sum_eq_zero fun j _ => ite_eq_right_iff.2 fun hij => h j (hij ▸ i.2)
/-- 改写得∃y,x=symMat g e*ᵥ y -/
theorem xEqMat (hg:g.det ≠ 0) {e:ℕ} (x:Fin e → K): ∃ y, x = symMat g e *ᵥ y :=
  ⟨(symMat g e)⁻¹ *ᵥ x, by rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ (matNeZero2 hg e).isUnit, one_mulVec]⟩
/-- 用e控制和式 -/
theorem matLtE2 (g:Matrix (Fin 2) (Fin 2) K) {e:ℕ} (y:Fin e → K) :
    (∑ j, C (y j)*(rowPoly g 0^(j:ℕ)*rowPoly g 1^(e-1-j))).degree < e := by
  refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe e)).2 fun j _ => ?_)
  exact degLtAdd (m := 0) (natDegree_C (y j)).le (matLtE g j)
/-- 选取u控制u.degree -/
theorem analyticNeAt (hg:g.det ≠ 0) {q m:ℕ} {f:K[X]} (hf:f.degree < (m+q:ℕ))
    (h:mat66 g q (m+q) *ᵥ prodGt (m+q) f = 0): ∃ u:K[X], u.degree < m ∧ f = rowPoly g 0^q*u := by
  obtain ⟨y, hy⟩ := xEqMat hg (prodGt (m+q) f)
  rw [hy, matEqTrunc5 hg, valEqZero474] at h
  rw [matEqProdGt2] at hy
  refine ⟨_, matLtE2 g fun j:Fin m => y (Fin.addNat j q), ?_⟩
  rw [fId4 hf (matLtE2 g y) hy, Finset.mul_sum, ← Finset.sum_subset
    (Finset.subset_univ (Finset.univ.map (Fin.addNatEmb q))), Finset.sum_map]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [Fin.addNatEmb_apply, Fin.val_addNat, show m+q-1-(j+q) = m-1-j by omega]
    ring
  · intro j _ hj
    rw [h j, map_zero, zero_mul]
    by_contra hq
    exact hj (Finset.mem_map.2 ⟨⟨j-q, by omega⟩, Finset.mem_univ _, Fin.ext (by simp; omega)⟩)
/-- 逐项证积为零 -/
theorem matEqZero62 (hg:g.det ≠ 0) (q:ℕ) {m:ℕ} {u:K[X]} (hu:u.degree < m) :
    mat66 g q (m+q) *ᵥ prodGt (m+q) (rowPoly g 0^q*u) = 0 := by
  obtain ⟨y, hy⟩ := xEqMat hg (prodGt m u)
  rw [matEqProdGt2] at hy
  rw [fId4 hu (matLtE2 g y) hy, Finset.mul_sum]
  have:prodGt (m+q) (∑ j:Fin m, rowPoly g 0^q*(C (y j)*(rowPoly g 0^(j:ℕ)*rowPoly g 1^(m-1-j)))) =
      ∑ j:Fin m, symMat g (m+q) *ᵥ Pi.single (Fin.addNat j q) (y j) := by
    funext i
    rw [prodGt, finsetSum_coeff, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_left_comm, coeff_C_mul, ← mul_assoc, ← pow_add, add_comm q, mulVec_single, Pi.smul_apply]
    simp [symMat, show m+q-1-(j+q) = m-1-j by omega, mul_comm]
  rw [this, mulVec_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [matEqTrunc5 hg, valEqZero474]
  exact fun i hi => Pi.single_eq_of_ne (fun h => by simp [h] at hi) _
/-- 由同余性证rowPoly g 0非零 -/
theorem matMatNeZero (hg:g.det ≠ 0):rowPoly g 0 ≠ 0 := fun h => by
  have h₀ := congrArg (fun g : K[X] => g.coeff 0) h
  have h₁ := congrArg (fun g : K[X] => g.coeff 1) h
  simp [rowPoly] at h₀ h₁
  simp [det_fin_two, h₀, h₁] at hg
/-- 化简证环化简证rowPoly互素 -/
theorem isCoprimeMat {g':Matrix (Fin 2) (Fin 2) K} (h:g 0 0*g' 0 1 ≠ g 0 1*g' 0 0) :
    IsCoprime (rowPoly g 0) (rowPoly g' 0) := by
  have hc := inv_mul_cancel₀ (sub_ne_zero.2 h)
  refine ⟨-C ((g 0 0*g' 0 1-g 0 1*g' 0 0)⁻¹*g' 0 0), C ((g 0 0*g' 0 1-g 0 1*g' 0 0)⁻¹*g 0 0), ?_⟩
  rw [← C_1, ← hc]
  simp only [rowPoly, map_mul, map_sub]
  ring
end One
section addNatA
variable {k:ℕ} {g:Fin k → Matrix (Fin 2) (Fin 2) K} (hg: ∀ v, (g v).det ≠ 0) (q:Fin k → ℕ)
/-- 用和式控制连乘 -/
theorem univBd7 (v:Fin k) :
    (∏ w ∈ Finset.univ.erase v, rowPoly (g w) 0^q w).natDegree ≤ ∑ w ∈ Finset.univ.erase v, q w :=
  (natDegree_prod_le _ _).trans (Finset.sum_le_sum fun _ _ => natLeN _ _ _)
include hg in
/-- 改写证积为零 -/
theorem matEqZero52 {e:ℕ} {u:K[X]} (hu:u.degree < e) (v:Fin k) :
    mat66 (g v) (q v) (e + ∑ w, q w) *ᵥ prodGt _ ((∏ w, rowPoly (g w) 0^q w)*u) = 0 := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ v), ← Finset.sum_erase_add _ _ (Finset.mem_univ v), ← add_assoc,
    mul_assoc]
  exact matEqZero62 (hg v) _ (degLtAdd (univBd7 q v) hu)
include hg in
/-- 选取u控制u.degree -/
theorem countEqProd (mat15:Pairwise fun v w => g v 0 0*g w 0 1 ≠ g v 0 1*g w 0 0) {e:ℕ} {f:K[X]}
    (hf:f.degree < (e + ∑ w, q w:ℕ)) (h: ∀ v, mat66 (g v) (q v) (e + ∑ w, q w) *ᵥ prodGt _ f = 0) :
    ∃ u:K[X], u.degree < e ∧ f = (∏ w, rowPoly (g w) 0^q w)*u := by
  have hvAux: ∀ v, ∃ u:K[X], u.degree < (e + ∑ w ∈ Finset.univ.erase v, q w:ℕ) ∧ f = rowPoly (g v) 0^q v*u := by
    intro v
    have h' := h v
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ v), ← add_assoc] at h' hf
    exact analyticNeAt (hg v) hf h'
  obtain ⟨u, rfl⟩: ∏ w, rowPoly (g w) 0^q w ∣ f :=
    Fintype.prod_dvd_of_coprime (fun v w hvw => (isCoprimeMat (mat15 hvw)).pow) fun v =>
      let ⟨u, _, hu⟩ := hvAux v; ⟨u, hu⟩
  refine ⟨u, ?_, rfl⟩
  rcases eq_or_ne u 0 with rfl | hu
  · simp
  have hP: ∀ s:Finset (Fin k), (∀ w ∈ s, g w 0 0 ≠ 0) → (∏ w ∈ s, rowPoly (g w) 0^q w).degree = (∑ w ∈ s, q w:ℕ) :=
    fun s hs => by
      rw [degree_prod, Nat.cast_sum]
      exact Finset.sum_congr rfl fun w hw => by rw [degree_pow, rowPoly, degree_linear (hs w hw)]; simp
  have key: ∀ n:ℕ, (n:WithBot ℕ)+u.degree < (e+n:ℕ) → u.degree < e := fun n hn => by
    rw [degree_eq_natDegree hu] at hn ⊢
    norm_cast at hn ⊢
    omega
  by_cases h₀: ∀ v, g v 0 0 ≠ 0
  · rw [degree_mul, hP _ fun w _ => h₀ w] at hf
    exact key _ hf
  · obtain ⟨v, hv₀⟩: ∃ v, g v 0 0 = 0 := by simpa using h₀
    obtain ⟨u', hu', e'⟩ := hvAux v
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ v), mul_assoc] at e'
    rw [← mul_left_cancel₀ (pow_ne_zero _ (matMatNeZero (hg v))) e', degree_mul,
      hP _ fun w hw hw₀ => mat15 (Finset.ne_of_mem_erase hw) (by rw [hv₀, hw₀, zero_mul, mul_zero])] at hu'
    exact key _ hu'
end addNatA
end APF.BinFm.ValNat
end
end

/- P.M86677 -/
section
open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
namespace BinFm
variable {K:Type} [Field K] {M:FMS.{0} K}
section Ring
variable {A:Type} [CommRing A] {B:Type} [CommRing B]
/-- 把映射化为symMat -/
theorem mat35 (φ:A →+* B) (g:Matrix (Fin 2) (Fin 2) A) (e:ℕ) :
    (symMat g e).map φ = symMat (g.map φ) e := ValNat.mat35 φ g e
/-- 把映射化为monomialRow -/
theorem mat69 (φ:A →+* B) (p:A × A) (e:ℕ):(monomialRow p e).map φ = monomialRow (φ p.1, φ p.2) e := by
  ext u i
  simp [monomialRow]
/-- 用外延性，把映射化为polyMat -/
theorem matE66 (φ:A →+* B) (q:A[X]) (e e':ℕ):(polyMat q e e').map φ = polyMat (q.map φ) e e' := by
  ext r i
  rw [Matrix.map_apply, polyMat, polyMat, ← coeff_map, Polynomial.map_mul, Polynomial.map_pow, map_X]
/-- 用外延性，把映射化为linMat -/
theorem mat130 (φ:A →+* B) (α β:A) (e:ℕ):(linMat α β e).map φ = linMat (φ α) (φ β) e := by
  ext i j
  simp [linMat, apply_ite φ]
/-- 用幂律，把linMat化为polyMat -/
theorem mat30 (α β:A) (e:ℕ):linMat α β e = polyMat (C α*X+C β) e (e+1) := by
  ext i j
  rw [polyMat, add_mul, mul_assoc, ← pow_succ', coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X_pow, linMat]
/-- 二元型滤过中symMat为一 -/
theorem matEqOne3 (e:ℕ):symMat (1:Matrix (Fin 2) (Fin 2) A) e = 1 := ValNat.matEqOne3 e
/-- 证明symMat保持乘法 -/
theorem matE16 (g γ:Matrix (Fin 2) (Fin 2) A) (e:ℕ) :
    symMat (g*γ) e = symMat γ e*symMat g e := ValNat.matE16 g γ e
/-- 将积写作monomialRow值 -/
theorem mat38 (γ:Matrix (Fin 2) (Fin 2) A) (p:A × A) (e:ℕ):monomialRow p e*symMat γ e =
    monomialRow (γ 0 0*p.1+γ 0 1*p.2, γ 1 0*p.1+γ 1 1*p.2) e := ValNat.mat38 γ p e
end Ring
/-- 二元型滤过中行列式非零 -/
theorem matNeZero2 {g:Matrix (Fin 2) (Fin 2) K} (hg:g.det ≠ 0) (e:ℕ):(symMat g e).det ≠ 0 :=
  ValNat.matNeZero2 hg e
/-- 分情形得(toZeroMat s).det=1 -/
theorem matEqOne2 (s:OnePoint K):(toZeroMat s).det = 1 := by
  cases s <;> simp [toZeroMat]
/-- 分情形证homCoords s非零 -/
theorem valNeZero4 (s:OnePoint K):homCoords s ≠ 0 := by
  cases s <;> simp [homCoords]
/-- 验证差满足oneMat -/
theorem oneNegEqZeroEq (s:OnePoint K):oneMat (toZeroMat s) = homCoords s ∨ oneMat (toZeroMat s) = -homCoords s := by
  cases s <;> simp [toZeroMat, oneMat, homCoords]
/-- 分情形证和为零的判据 -/
theorem matIff5 (v s:OnePoint K) :
    toZeroMat v 0 0*(homCoords s).1+toZeroMat v 0 1*(homCoords s).2 = 0 ↔ v = s := by
  cases v <;> cases s <;> simp [toZeroMat, homCoords, add_neg_eq_zero, eq_comm]
/-- 分情形证使p与数乘相等 -/
theorem cNe {p:K × K} (hp:p ≠ 0): ∃ (s:OnePoint K) (c:K), c ≠ 0 ∧ p = c • homCoords s := by
  obtain ⟨a, b⟩ := p
  rcases eq_or_ne b 0 with rfl | hb
  · exact ⟨OnePoint.infty, a, fun h => hp (by simp [h]), by simp [homCoords]⟩
  · exact ⟨(a/b:K), b, hb, by simp [homCoords, mul_div_cancel₀ a hb]⟩
/-- 分类证使和与数乘相等 -/
theorem depIdEq [DecidableEq K] (γ:GL (Fin 2) K) (s:OnePoint K): ∃ c:K, c ≠ 0 ∧
    (γ 0 0*(homCoords s).1+γ 0 1*(homCoords s).2, γ 1 0*(homCoords s).1+γ 1 1*(homCoords s).2) = c • homCoords (γ • s) := by
  have hdetAux:γ 0 0*γ 1 1-γ 0 1*γ 1 0 ≠ 0 := by simpa [Matrix.det_fin_two] using γ.det_ne_zero
  cases s with
  | infty =>
    rw [OnePoint.smul_infty_eq_ite]
    split_ifs with h
    · exact ⟨γ 0 0, fun h' => hdetAux (by simp [h, h']), by simp [homCoords, h]⟩
    · exact ⟨γ 1 0, h, by simp [homCoords, mul_div_cancel₀ _ h]⟩
  | coe a =>
    rw [OnePoint.smul_some_eq_ite]
    split_ifs with h
    · refine ⟨γ 0 0*a+γ 0 1, fun h' => hdetAux ?_, by simp [homCoords, h]⟩
      linear_combination γ 0 0*h-γ 1 0*h'
    · exact ⟨γ 1 0*a+γ 1 1, h, by simp [homCoords, mul_div_cancel₀ _ h]⟩
/-- 化简得x=0 -/
private theorem xEqZero34 {q:K[X]} (hq:q ≠ 0) {e m:ℕ} (hm:q.natDegree ≤ m) (x:Fin e → K)
    (hx:(polyMat q e (e+m)).mulVec x = 0):x = 0 := by
  obtain ⟨f, hf, rfl⟩ := ValNat.degEqProdGt x
  rw [ValNat.matEqProdGt q hf] at hx
  rw [(mul_eq_zero.1 (ValNat.fId4 (f' := 0) (ValNat.degLtAdd hm hf) (by simp) hx)).resolve_left hq]
  rfl
/-- 二元型滤过中逆像为底元 -/
theorem smsSub5 {q:K[X]} (hq:q ≠ 0) (e m:ℕ) (hm:q.natDegree ≤ m) :
    SMS.Sub.comap (M := M.toSMS) (polyMat q e (e+m)) ⊥ = ⊥ :=
  SMS.Sub.comapEqBot4 (xEqZero34 hq hm)
/-- 将comap的底元值化为map -/
theorem smsSub2 {p:K × K} (hp:p ≠ 0) (e:ℕ) :
    SMS.Sub.comap (M := M.toSMS) (monomialRow p (e+1)) ⊥ = SMS.Sub.map (linMat p.2 (-p.1) e) ⊤ := by
  have h₀:monomialRow p (e+1)*linMat p.2 (-p.1) e = 0 := by
    ext u j
    have h := ValNat.algMap2 p (natDegree_linear_le (a := p.2) (b := -p.1)) ((natDegree_X_pow_le j).trans
      (Nat.le_sub_one_of_lt j.2))
    rw [show 1+(e-1) = e by have := j.2; omega, ValNat.range11 p 1, ValNat.range11 p e] at h
    rw [mat30]
    refine h.trans (mul_eq_zero_of_left ?_ _)
    simp [coeff_X, coeff_C]
    ring
  refine SMS.Sub.comapEqTop2 h₀ (ValNat.xE61 h₀ ?_ ?_ (by simp))
  · rw [mat30]
    refine xEqZero34 (fun h => hp ?_) natDegree_linear_le
    have h₀ := congrArg (fun g : K[X] => g.coeff 0) h
    have h₁ := congrArg (fun g : K[X] => g.coeff 1) h
    exact Prod.ext (by simpa using h₀) (by simpa [coeff_C] using h₁)
  · have: ∃ i, monomialRow p (e+1) () i ≠ 0 := by
      rcases eq_or_ne p.2 0 with h | h
      · exact ⟨Fin.last e, by simpa [monomialRow] using fun h' => absurd (Prod.ext h' h) hp⟩
      · exact ⟨0, by simp [monomialRow, h]⟩
    obtain ⟨i, hi⟩ := this
    refine fun y => ⟨Pi.single i (y ()/monomialRow p (e+1) () i), funext fun u => ?_⟩
    simpa [div_eq_mul_inv] using mul_div_cancel₀ (y u) hi
/-- 由congrFun推得mat160 -/
theorem mat160 {k:ℕ} (g:Fin k → Matrix (Fin 2) (Fin 2) K) (hg: ∀ v, (g v).det ≠ 0)
    (mat15:Pairwise fun v w => g v 0 0*g w 0 1 ≠ g v 0 1*g w 0 0) (q:Fin k → ℕ) (e:ℕ) :
    let J:Matrix (Σ v, Fin (q v)) (Fin (e + ∑ v, q v)) K := fun i j => mat66 (g i.1) (q i.1) _ i.2 j
    SMS.Sub.map (M := M.toSMS) J ⊤ = ⊤ ∧
      SMS.Sub.comap (M := M.toSMS) J ⊥ = SMS.Sub.map (polyMat (∏ v, rowPoly (g v) 0^q v) e _) ⊤ := by
  intro J
  have hJA: ∀ x, J.mulVec x = 0 ↔ ∀ v, (mat66 (g v) (q v) _).mulVec x = 0 := fun x =>
    ⟨fun h v => funext fun i => congrFun h ⟨v, i⟩, fun h => funext fun i => congrFun (h i.1) i.2⟩
  have hkerAux: ∀ x, J.mulVec x = 0 → ∃ y, (polyMat (∏ v, rowPoly (g v) 0^q v) e _).mulVec y = x := fun x hx => by
    obtain ⟨f, hf, rfl⟩ := ValNat.degEqProdGt x
    obtain ⟨u, hu, rfl⟩ := ValNat.countEqProd hg q mat15 hf ((hJA _).1 hx)
    exact ⟨_, ValNat.matEqProdGt _ hu _⟩
  refine ⟨SMS.Sub.subEqTop10 (ValNat.surjVec2 hkerAux (by simp)),
    SMS.Sub.comapEqTop2 ?_ hkerAux⟩
  ext i j
  exact congrFun ((hJA _).2 (ValNat.matEqZero52 hg q (ValNat.degLtE3 j))) i
namespace Frobenius
variable (Λ:Frobenius K)
/-- 分情形得Λ.up f (Λ.down f s)=s -/
theorem sId5 (f:ℕ) (s:OnePoint K):Λ.up f (Λ.down f s) = s := by
  cases s with
  | infty => rfl
  | coe a => exact congrArg _ (Function.LeftInverse.iterate Λ.φ.apply_symm_apply f a)
/-- 分情形得Λ.down f (Λ.up f s)=s -/
theorem sId7 (f:ℕ) (s:OnePoint K):Λ.down f (Λ.up f s) = s := by
  cases s with
  | infty => rfl
  | coe a => exact congrArg _ (Function.LeftInverse.iterate Λ.φ.symm_apply_apply f a)
/-- 分情形得Λ.down 0 s=s -/
@[simp] theorem sId9 (s:OnePoint K):Λ.down 0 s = s := by
  cases s <;> rfl
/-- 分情形，将up值化为Λ.down f s -/
theorem add84 (f:ℕ) (s:OnePoint K):Λ.up 1 (Λ.down (f+1) s) = Λ.down f s := by
  cases s with
  | infty => rfl
  | coe a => exact congrArg _ ((congrArg Λ.φ (Function.iterate_succ_apply' _ f a)).trans (Λ.φ.apply_symm_apply _))
/-- 由同余性证down与up换序 -/
theorem inftyCommuteEq (f e:ℕ) (s:OnePoint K):Λ.down f (Λ.up e s) = Λ.up e (Λ.down f s) := by
  cases s with
  | infty => rfl
  | coe a =>
    have h:Function.Commute Λ.φ.symm Λ.φ := fun x => (Λ.φ.symm_apply_apply x).trans (Λ.φ.apply_symm_apply x).symm
    exact congrArg _ (h.iterate_iterate f e a)
/-- 分情形，把homCoords化为Λ.φ -/
theorem suppMonomialEq2 (s:OnePoint K):homCoords (Λ.up 1 s) = (Λ.φ (homCoords s).1, Λ.φ (homCoords s).2) := by
  cases s <;> simp [homCoords, up]
end Frobenius
end BinFm
end APF
end
end

/- P.M19127 -/
section
open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
/-- 双向比较得IsL2Fil f -/
theorem IsL2Fil.lowInt {L:Type*} [CRL L] {f:ℝ → L} (anti:Antitone f)
    (left: ∀ a, ∃ ε > 0, ∀ s ∈ Set.Ioc (a-ε) a, f s = f a) (low: ∃ a, f a = ⊤) (high: ∃ a, f a = ⊥) :
    IsL2Fil f := by
  obtain ⟨a, ha⟩ := low
  obtain ⟨b, hb⟩ := high
  have int := L2F.intOnGtIoi anti (R := max (-a) b)
    (fun c hc => top_unique (ha.ge.trans (anti (by linarith [le_max_left (-a) b]))))
    (fun c hc => bot_unique ((anti ((le_max_right _ _).trans hc.le)).trans hb.le))
  refine ⟨anti, fun c => le_antisymm (le_iInf₂ fun d hd => anti (le_of_lt hd)) ?_,
    top_unique (le_iSup_of_le a ha.ge), bot_unique (iInf_le_of_le b hb.le), int.1, int.2⟩
  obtain ⟨ε, hε, const⟩ := left c
  exact iInf₂_le_of_le (c-ε/2) (sub_lt_self c (half_pos hε)) (const _ ⟨by linarith, by linarith⟩).le
namespace BinFm
variable {K:Type} [Field K] {M:FMS.{0} K}
section
variable {J:Type} [Fintype J]
/-- 用量化式刻画x∈(piSp A).1 -/
theorem iffEquiv (A:J → M.Sub Unit) (x:J → M.W):x ∈ (piSp A).1 ↔ ∀ j, (fun _ => x j) ∈ (A j).1 :=
  FMS.iffInfLeFin.trans (forall_congr' fun j => SMS.Sub.comapSmIff2 (f := fun _:Unit => j))
/-- 将FMS.rank (piSp A)展开为求和 -/
theorem sum7 (A:J → M.Sub Unit):FMS.rank (piSp A) = ∑ j, FMS.rank (A j) := by
  have e:piSp A = (SMS.Sub.pi A).comap (selA K (Equiv.uniqueProd J Unit)) := SMS.Sub.ext fun x => by
    rw [iffEquiv, SMS.Sub.comapSmIff2, SMS.Sub.smsIff]
    rfl
  rw [e, FMS.comapSel, FMS.smsEqSum]
/-- 核对piSp A⊓piSp B与交相等 -/
theorem smsSubGt (A B:J → M.Sub Unit):piSp A ⊓ piSp B = piSp fun j => A j ⊓ B j := SMS.Sub.ext fun x =>
  ((and_congr (iffEquiv A x) (iffEquiv B x)).trans forall_and.symm).trans (iffEquiv (fun j => A j ⊓ B j) x).symm
/-- 比较piSp在A和B处 -/
theorem subTopUniqueLe {A B:J → M.Sub Unit} (h: ∀ j, A j ≤ B j):piSp A ≤ piSp B :=
  fun x hx => (iffEquiv B x).2 fun j => h j ((iffEquiv A x).1 hx j)
/-- 二元型滤过中piSp为顶元 -/
theorem subEqTop:piSp (fun _:J => (⊤ : M.Sub Unit)) = ⊤ :=
  top_unique fun x _ => (iffEquiv _ x).2 fun _ => trivial
/-- 逐点证piSp为底元 -/
theorem subEqBot6:piSp (fun _:J => (⊥ : M.Sub Unit)) = ⊥ :=
  bot_unique fun x hx => funext fun j => congrFun ((iffEquiv _ x).1 hx j) ()
/-- 化简验证IsL2Fil -/
theorem stepGt11 (x:J → M.F):IsL2Fil fun a => piSp fun j => (x j).step a :=
  L2F.stepGt4 (f := piSp) (fun _ _ => subTopUniqueLe) subEqTop subEqBot6
    (fun U V _ => by simp only [FMS.subCardEq, sum7, Finset.sum_sub_distrib, le_refl]) x
/-- 取sub42为(stepGt11 x).toL2F -/
def sub42 (x:J → M.F):L2F (M.Sub J) := (stepGt11 x).toL2F
/-- 按定义，把阶梯值化为piSp -/
private theorem step82 (x:J → M.F) (a:ℝ):(sub42 x).step a = piSp fun j => (x j).step a := rfl
/-- 将L2F.rankMeas展开为求和 -/
private theorem sum361 (x y:J → M.F):L2F.rankMeas (sub42 x) (sub42 y) = ∑ j, L2F.rankMeas (x j) (y j) :=
  L2F.mesE _ _ fun a b => by
    rw [step82, step82, smsSubGt, FMS.subCardEq, sum7, Measure.real, sum_apply,
      ENNReal.toReal_sum fun j _ => measure_ne_top _ _]
    exact Finset.sum_congr rfl fun j _ => L2F.jointIci (x j) (y j) a b
/-- 推出(sub42 x).mom1=∑j,(x j).mom1 -/
private theorem sum208 (x:J → M.F):(sub42 x).mom1 = ∑ j, (x j).mom1 := by
  simp only [fun j => L2F.mes7 (x j) (x j), L2F.mes7 (sub42 x) (sub42 x), sum361]
  exact integral_finsetSum_measure fun j _ => L2F.integrableGt_2 _ _
/-- 把配对展开为求和 -/
theorem mat142 (x y:J → M.F):cPair (sub42 x) (sub42 y) = ∑ j, cPair (x j) (y j) := by
  simp only [L2F.lowE, sum361]
  exact integral_finsetSum_measure fun j _ => L2F.intgGtMes4 _ _
/-- 化简证box与sub42换序 -/
theorem stepSumGt (x y:J → M.F):(APF.RMA.box (sub42 x) (sub42 y)) = sub42 fun j => (APF.RMA.box (x j) (y j)) := by
  refine L2F.zId6 (fun a b => ?_) ?_
  · rw [step82, step82, smsSubGt]
    exact subTopUniqueLe fun j => L2F.stepBd3 _ _ a b
  · simp only [sum208, L2F.addE, Finset.sum_add_distrib, le_refl]
/-- 核对c•sub42 x与数乘相等 -/
theorem stepIdExactsGt (c:ℝ≥0) (x:J → M.F):c • sub42 x = sub42 fun j => c • x j := by
  refine L2F.ext (funext fun a => ?_)
  simp only [step82, L2F.arLeftMat, L2F.zEqCone, L2F.constEqBot]
  split_ifs
  exacts [subEqTop.symm, subEqBot6.symm, rfl]
end
/-- 二元型滤过中有z.LowS R -/
private theorem IntStep.computableGtRange {z:M.F} {R:ℕ} (h:IntStep z R):z.LowS R := CeilLeCast.Step6.exComputableCase h.1 h.2.1 h.2.2
/-- 线性组合得IntStep z R -/
private theorem lowNegLeNeg2 {z:M.F} {R:ℕ} (h:CeilLeCast.Step6 z) {r:ℝ} (hr:z.LowS r) (le:r ≤ R) :
    IntStep z R := ⟨h, hr.low _ (neg_le_neg le), hr.high _ (by linarith)⟩
/-- 化简证明step15 -/
private theorem step15 (R:ℕ) (z:M.F) (a:ℝ):(roundedTruncation R z).step a = (z.truncate R).step (⌈a⌉ : ℤ) := by
  simp only [roundedTruncation, L2F.inlEqStep, sub_zero, div_one, one_mul, zero_add]
/-- 用low推出IntStep -/
theorem rangeStep (R:ℕ) (z:M.F):IntStep (roundedTruncation R z) R := by
  have range := L2F.lowEqLeft z R
  refine ⟨fun a => by rw [step15, step15, Int.ceil_intCast], ?_, ?_⟩ <;> rw [step15]
  · exact range.low _ (by simp [Int.ceil_neg])
  · exact range.high _ (by simp)
/-- 逐点得roundedTruncation R z=z -/
theorem IntStep.zId {z:M.F} {R:ℕ} (h:IntStep z R):roundedTruncation R z = z :=
  L2F.ext (funext fun a => by rw [step15, L2F.LowS.lamE2 (R := R) h.computableGtRange, ← h.1 a])
/-- 二元型滤过中有IntStep z R' -/
theorem IntStep.mono {z:M.F} {R R':ℕ} (h:IntStep z R) (hR:R ≤ R'):IntStep z R' :=
  lowNegLeNeg2 h.1 h.computableGtRange (Nat.cast_le.2 hR)
/-- 化简证(0:M.F) 0满足IntStep -/
theorem IntStep.aevalIff:IntStep (0:M.F) 0 :=
  ⟨CeilLeCast.Step6.aevalIff, L2F.constEqTop2 (by simp), L2F.constEqBot3 (by simp)⟩
/-- 验证APF.RMA.box满足IntStep -/
theorem IntStep.box {z z':M.F} {R R':ℕ} (h:IntStep z R) (h':IntStep z' R'):IntStep (APF.RMA.box z z') (R+R') :=
  lowNegLeNeg2 (CeilLeCast.Step6.box h.1 h'.1) (CeilLeCast.sumConst h.computableGtRange h'.computableGtRange) (Nat.cast_add R R').ge
/-- 把阶梯值化为上确界 -/
theorem IntStep.stepEqIcc {z z':M.F} {R R':ℕ} (h:IntStep z R) (h':IntStep z' R') (c:ℤ) :
    (APF.RMA.box z z').step c = ⨆ a:ℤ, z.step a ⊓ z'.step (c-a:ℤ) := by
  rw [CeilLeCast.Step6.stepEqIcc h.1 h'.1, Int.ceil_intCast]
/-- 化简传递IntStep条件 -/
theorem IntStep.smul {z:M.F} {R:ℕ} (h:IntStep z R) (n:ℕ):IntStep ((n:ℝ≥0) • z) (n*R) :=
  lowNegLeNeg2 (CeilLeCast.Step6.smul h.1 n) (h.computableGtRange.smul n) (by simp)
/-- 线性组合传递IntStep条件 -/
theorem IntStep.natAbsA {z:M.F} {R:ℕ} (h:IntStep z R) (q:ℤ):IntStep (z.shift q) (R+q.natAbs) := by
  have abs:((q.natAbs:ℕ):ℝ) = |(q:ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
  refine ⟨CeilLeCast.Step6.natAbsA h.1 q, h.computableGtRange.low _ ?_, h.computableGtRange.high _ ?_⟩ <;> rw [Nat.cast_add, abs]
  · linarith [neg_abs_le (q:ℝ)]
  · linarith [le_abs_self (q:ℝ)]
/-- 将z.mom1+R*M.mass展开为有限和 -/
theorem IntStep.addEqRange {z:M.F} {R:ℕ} (h:IntStep z R) :
    z.mom1+R*M.mass = ∑ i ∈ Finset.range (2*R), FMS.rank (z.step (R-i)) :=
  CeilLeCast.Step6.addEqRange h.1 h.computableGtRange
/-- 用秩计算半径平方 -/
theorem IntStep.powEqRk {z:M.F} {R:ℕ} (h:IntStep z R) :
    radius z^2 = R^2*M.mass + ∑ i ∈ Finset.range (2*R), (2*(R-i:ℝ)-1)*FMS.rank (z.step (R-i)) :=
  CeilLeCast.Step6.powEqRk h.1 h.computableGtRange
/-- 以交的值计算配对 -/
theorem IntStep.matEqRange2 {z:M.F} {R:ℕ} (h:IntStep z R) (S:M.Sub Unit) :
    cPair (L2F.ofLatEl S) z+R*FMS.rank S = ∑ i ∈ Finset.range (2*R), FMS.rank (M := M) (S ⊓ z.step (R-i)) :=
  CeilLeCast.Step6.matEqRange2 h.1 h.computableGtRange S
end BinFm
end APF
end
end

/- P.M48645 -/
section
open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
namespace BinFm
variable {K:Type} [Field K] {M:FMS.{0} K}
/-- 定义GradedFam -/
abbrev GradedFam (M:FMS.{0} K) := ∀ e:ℕ, M.Sub (Fin e)
/-- 用a (e+1)控制映射 -/
def GradedFam.FamIsSaturated (a:GradedFam M):Prop := ∀ α β e, (a e).map (linMat α β e) ≤ a (e+1)
/-- 将逆像写作a值 -/
def GradedFam.IsSaturated (a:GradedFam M):Prop := ∀ α β e, (α, β) ≠ 0 → (a (e+1)).comap (linMat α β e) = a e
/-- 用上确界定义fam9 -/
def GradedFam.fam9 (a:GradedFam M):GradedFam M := fun e =>
  ⨆ (m:ℕ) (l:Fin m → K × K) (_: ∀ i, l i ≠ 0),
    (a (e+m)).comap (polyMat (∏ i, (C (l i).1*X+C (l i).2)) e (e+m))
/-- 按条件分段定义comapEqVal -/
def comapEqVal (K:Type) [Field K] (q r e:ℕ):Matrix (Fin ((e+q-1-r)/q)) (Fin e) K :=
  fun j i => if (i:ℕ) = q*j+r then 1 else 0
/-- 用下确界定义pull -/
def GradedFam.pull (q:ℕ) (a:GradedFam M):GradedFam M := fun e => ⨅ r:Fin q, (a _).comap (comapEqVal K q r e)
end BinFm
end APF
end
end

/- P.M29954 -/
section
open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF
open RMA SMS SMS.Sub
namespace BinFm.LeSupIdem
variable {K:Type} [Field K] {M:FMS.{0} K} {z z':M.F} {R:ℕ}
/-- 转换数域得z.step m=⊤ -/
theorem stepEqTop5 (hz:IntStep z R) {m:ℤ} (hm:m ≤ -R):z.step m = ⊤ :=
  top_le_iff.1 (hz.2.1.ge.trans (z.anti (by exact_mod_cast hm)))
/-- 转换数域得z.step m=⊥ -/
theorem stepEqBot7 (hz:IntStep z R) {m:ℤ} (hm:(R:ℤ) < m):z.step m = ⊥ :=
  le_bot_iff.1 ((z.anti (by exact_mod_cast hm)).trans hz.2.2.le)
/-- 把上确界化为阶梯值 -/
theorem ioiEqStep (hz:IntStep z R) (a:ℝ): ⨆ b ∈ Set.Ioi (-a), z.step b = z.step (1 - ⌈a⌉ : ℤ) := by
  refine le_antisymm (iSup₂_le fun b hb => ?_) (le_iSup₂_of_le ((1 - ⌈a⌉ : ℤ):ℝ) ?_ le_rfl)
  · rw [hz.1 b]
    refine z.anti (Int.cast_le.2 ?_)
    have: -⌈a⌉ < ⌈b⌉ := Int.lt_ceil.2 (by push_cast; linarith [Int.le_ceil a, Set.mem_Ioi.1 hb])
    omega
  · rw [Set.mem_Ioi]
    push_cast
    linarith [Int.ceil_lt_add_one a]
/-- 构造z.rankMes所需见证 -/
theorem subEqStep (hz:IntStep z R) (m:ℤ):z.rankMes {(m:ℝ)-1/2} = 0 ∧ z.step (m-1/2) = z.step m := by
  have ceil: ⌈(m:ℝ)-1/2⌉ = m := Int.ceil_eq_iff.2 ⟨by linarith, by linarith⟩
  have step:z.step (m-1/2) = z.step m := by rw [hz.1, ceil]
  refine ⟨measure_mono_null (t := Set.Ici ((m:ℝ)-1/2) \ Set.Ici m) ?_ ?_, step⟩
  · rintro _ rfl
    exact ⟨Set.mem_Ici.2 le_rfl, by simp⟩
  · rw [← measureReal_eq_zero_iff, measureReal_sdiff (Set.Ici_subset_Ici.2 (by linarith)) measurableSet_Ici,
      L2F.rankstep, L2F.rankstep, step, sub_self]
variable (h:L2F.IsOpp z z') (hz:IntStep z R)
include h hz
/-- 验证二元型滤过的IsCompl -/
theorem isComplStep (a:ℝ):IsCompl (z'.step a) (z.step (1 - ⌈a⌉ : ℤ)) :=
  ioiEqStep hz a ▸ h.symm.isComplIoi a
/-- 线性组合得IntStep z' R -/
theorem ceilAnti:IntStep z' R := by
  refine ⟨fun a => ?_, ?_, ?_⟩
  · have h₁ := FMS.add64 (isComplStep h hz a)
    have h₂ := FMS.add64 (isComplStep h hz (⌈a⌉ : ℤ))
    rw [Int.ceil_intCast] at h₂
    exact (RLat.aEqB3 (z'.anti (Int.le_ceil a)) (by rw [FMS.subCardEq, FMS.subCardEq]; linarith)).symm
  · have := isComplStep h hz (-R:ℤ)
    rw [Int.ceil_intCast, stepEqBot7 hz (by omega)] at this
    simpa using eq_top_of_isCompl_bot this
  · have := isComplStep h hz (R+1:ℤ)
    rw [Int.ceil_intCast, stepEqTop5 hz (by omega)] at this
    simpa using eq_bot_of_isCompl_top this
/-- 改写验证IsCompl -/
theorem isComplStep3 (m:ℤ):IsCompl (z.step m) (z'.step (1-m:ℤ)) := by
  have := isComplStep h hz (1-m:ℤ)
  rw [Int.ceil_intCast, sub_sub_cancel] at this
  exact this.symm
omit h hz in
/-- 要求SATopIdem含topA及int -/
structure SATopIdem (z z':M.F) (R:ℕ) (e:ℤ → M.toSMS.saEnd):Prop where
  topA:L2F.IsOpp z z'
  int:IntStep z R
  idem: ∀ m, e m*e m = e m
  evalNe: ∀ m:ℤ, sub3 (e m) ⊤ = z.step m
  ker: ∀ m:ℤ, sub3 (1-e m) ⊤ = z'.step (1-m:ℤ)
/-- 选取e使SATopIdem z z' R e -/
theorem exIdemEvalNe: ∃ e, SATopIdem z z' R e := by
  choose e idem evalNe ker using fun m => mulEqSub (isComplStep3 h hz m)
  exact ⟨e, h, hz, idem, evalNe, ker⟩
omit h hz
/-- 取oneLeVal为e m-e (m+1) -/
def oneLeVal (e:ℤ → M.toSMS.saEnd) (m:ℤ):M.toSMS.saEnd := e m-e (m+1)
namespace SATopIdem
variable {e:ℤ → M.toSMS.saEnd} (c:SATopIdem z z' R e)
include c
/-- 推出(1-e m)*(1-e m)=1-e m -/
theorem mulEqSub2 (m:ℤ):(1-e m)*(1-e m) = 1-e m := IsIdempotentElem.one_sub (c.idem m)
/-- 将sub3的顶元值化为step -/
theorem topEqStep (m:ℤ):sub3 (1-e (m+1)) ⊤ = z'.step (-m) := by
  rw [c.ker]; congr 1; push_cast; ring
/-- 改写得e l*e m=e m -/
theorem mul260 {l m:ℤ} (hl:l ≤ m):e l*e m = e m :=
  (subIffMul (c.idem l)).1 (by rw [c.evalNe, c.evalNe]; exact z.anti (Int.cast_le.2 hl))
/-- 改写证整数运算得e m*e l=e m -/
theorem mul627 {l m:ℤ} (hl:l ≤ m):e m*e l = e m := by
  have := (subIffMul (f := 1-e l) (c.mulEqSub2 m)).1
    (by rw [c.ker, c.ker]; exact z'.anti (Int.cast_le.2 (by omega)))
  rw [sub_mul, one_mul, sub_eq_self, mul_sub, mul_one, sub_eq_zero] at this
  exact this.symm
/-- 二元型滤过中有e m=0 -/
theorem aEqZero {m:ℤ} (hm:(R:ℤ) < m):e m = 0 :=
  subIff8.1 ((c.evalNe m).trans (stepEqBot7 c.int hm))
/-- 整数运算得e m=1 -/
theorem cEqOne {m:ℤ} (hm:m ≤ -R):e m = 1 :=
  (sub_eq_zero.1 (subIff8.1 ((c.ker m).trans (stepEqBot7 (ceilAnti c.topA c.int) (by omega))))).symm
/-- 推出e l*oneLeVal e m=oneLeVal e m -/
theorem mul273 {l m:ℤ} (hl:l ≤ m):e l*oneLeVal e m = oneLeVal e m := by
  rw [oneLeVal, mul_sub, c.mul260 hl, c.mul260 (by omega)]
/-- 整数运算得e l*oneLeVal e m=0 -/
theorem mulEqZero30 {l m:ℤ} (hl:m < l):e l*oneLeVal e m = 0 := by
  rw [oneLeVal, mul_sub, c.mul627 hl.le, c.mul627 (by omega), sub_self]
/-- 推出oneLeVal e m*e l=oneLeVal e m -/
theorem mul814 {l m:ℤ} (hl:l ≤ m):oneLeVal e m*e l = oneLeVal e m := by
  rw [oneLeVal, sub_mul, c.mul627 hl, c.mul627 (by omega)]
/-- 整数运算得oneLeVal e m*e l=0 -/
theorem mulEqZero41 {l m:ℤ} (hl:m < l):oneLeVal e m*e l = 0 := by
  rw [oneLeVal, sub_mul, c.mul260 hl.le, c.mul260 (by omega), sub_self]
/-- 将积写作oneLeVal值 -/
theorem mul187 (m:ℤ):oneLeVal e m*oneLeVal e m = oneLeVal e m := by
  rw [oneLeVal.eq_1 e m, sub_mul, ← oneLeVal, c.mul273 le_rfl, c.mulEqZero30 (by omega), sub_zero]
/-- 分情形证整数运算证积为零 -/
theorem mulEqZero12 {l m:ℤ} (hl:l ≠ m):oneLeVal e l*oneLeVal e m = 0 := by
  rw [oneLeVal.eq_1 e l, sub_mul]
  rcases hl.lt_or_gt with hl | hl
  · rw [c.mul273 hl.le, c.mul273 (by omega), sub_self]
  · rw [c.mulEqZero30 hl, c.mulEqZero30 (by omega), sub_self]
/-- 对n归纳证有限和为一 -/
theorem iccEqOne: ∑ m ∈ Finset.Icc (-(R:ℤ)) R, oneLeVal e m = 1 := by
  have addLeMultiplicative: ∀ n:ℤ, -(R:ℤ)-1 ≤ n → ∑ m ∈ Finset.Icc (-(R:ℤ)) n, oneLeVal e m = 1-e (n+1) := by
    intro n hn
    induction n, hn using Int.leInduction with
    | base => rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty, c.cEqOne (by omega), sub_self]
    | succ n hn ih =>
      rw [← Finset.insert_Icc_right_eq_Icc_add_one (by omega), Finset.sum_insert (by simp), ih, oneLeVal]
      abel
  rw [addLeMultiplicative R (by omega), c.aEqZero (by omega), sub_zero]
/-- 将sub3的顶元值化为step -/
theorem topEqStep2 (m:ℤ):sub3 (oneLeVal e m) ⊤ = z.step m ⊓ z'.step (-m) := by
  have smSrcGt:e m*(1-e (m+1)) = oneLeVal e m := by rw [mul_sub, mul_one, c.mul260 (by omega), oneLeVal]
  rw [← c.evalNe, ← c.topEqStep, sub51 (c.idem m) (c.mulEqSub2 _), smSrcGt]
  rw [smSrcGt, sub_mul, one_mul, c.mul627 (by omega), oneLeVal]
/-- 分类时用上确界控制sub3 -/
theorem subBd50 {f:M.toSMS.saEnd} {p:ℤ → Prop} (hf: ∀ i, ¬ p i → oneLeVal e i*f = 0) :
    sub3 f (⊤ : M.Sub Unit) ≤ ⨆ i, ⨆ _:p i, (sub3 (oneLeVal e i) ⊤ : M.Sub Unit) := by
  rw [← one_mul f, ← c.iccEqOne, Finset.sum_mul]
  refine sumLeB fun i _ => ?_
  by_cases hi:p i
  · exact (subBd9 _ _).trans (le_iSup₂_of_le i hi le_rfl)
  · rw [hf i hi, botE]
    exact bot_le
/-- 把z.step m化为上确界 -/
theorem stepEqSub3 (m:ℤ):z.step m = ⨆ i ≥ m, (sub3 (oneLeVal e i) ⊤ : M.Sub Unit) := by
  refine le_antisymm ?_ (iSup₂_le fun i hi => ?_)
  · rw [← c.evalNe]
    exact c.subBd50 fun i hi => c.mulEqZero41 (not_le.1 hi)
  · rw [c.topEqStep2]
    exact inf_le_left.trans (z.anti (Int.cast_le.2 hi))
/-- 把阶梯值化为上确界 -/
theorem stepEqSub2 (m:ℤ):z'.step (-m) = ⨆ i ≤ m, (sub3 (oneLeVal e i) ⊤ : M.Sub Unit) := by
  refine le_antisymm ?_ (iSup₂_le fun i hi => ?_)
  · rw [← c.topEqStep]
    exact c.subBd50 fun i hi => by rw [mul_sub, mul_one, c.mul814 (by omega), sub_self]
  · rw [c.topEqStep2]
    exact inf_le_right.trans (z'.anti (neg_le_neg (Int.cast_le.2 hi)))
/-- 用量化式刻画L2F.PairingsAt -/
theorem iffTopSubIff (S:M.Sub Unit):L2F.PairingsAt z z' S ↔ ∀ m, S.sub3 (e m) ≤ S := by
  simp only [c.topA.sEqStep2, subIff10 (c.idem _), c.evalNe, c.ker]
  refine ⟨fun hS m => ?_, fun hS a _ => le_antisymm ?_ (sup_le inf_le_left inf_le_left)⟩
  · have := hS _ (subEqStep c.int m).1
    have mulReal := (subEqStep (ceilAnti c.topA c.int) (1-m)).2
    rwa [(subEqStep c.int m).2, show -((m:ℝ)-1/2) = (1-m:ℤ)-1/2 by push_cast; ring, mulReal] at this
  · refine (hS ⌈a⌉).le.trans (sup_le_sup (c.int.1 a ▸ le_rfl) (inf_le_inf_left S (z'.anti ?_)))
    push_cast
    linarith [Int.ceil_lt_add_one a]
/-- 用量化式刻画L2F.PairingsAt -/
theorem sEqStep2 (S:M.Sub Unit):L2F.PairingsAt z z' S ↔ ∀ m, S.sub3 (oneLeVal e m) ≤ S := by
  rw [c.iffTopSubIff]
  refine ⟨fun hS m => (sBd3 _ _ S).trans (sup_le (hS _) (hS _)), fun hS m => ?_⟩
  rw [← mul_one (e m), ← c.iccEqOne, Finset.mul_sum]
  refine sumLeB fun i _ => ?_
  rcases le_or_gt m i with hi | hi
  · rw [c.mul273 hi]
    exact hS i
  · rw [c.mulEqZero30 hi, botE]
    exact bot_le
end SATopIdem
end BinFm.LeSupIdem
end APF
end
end

/- P.M75190 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace APF
open RMA SMS SMS.Sub
namespace BinFm.LeSupIdem
variable {K:Type} [Field K] {M:FMS.{0} K} {ι κ:Type} [Fintype ι] [Fintype κ]
/-- 取二元型滤过中的交 -/
def iteratedPreimage (z z':M.F) (m:ℤ) (S:M.Sub ι):M.Sub ι :=
  ((S ⊓ piSp fun _ => z.step m) ⊔ piSp fun _ => z.step (m+1)) ⊓ piSp fun _ => z'.step (-m)
/-- 用上确界定义grA -/
def grA (z z':M.F) (S:M.Sub ι):M.Sub ι := ⨆ m:ℤ, iteratedPreimage z z' m S
variable {z z':M.F} {R:ℕ} {e:ℤ → M.toSMS.saEnd}
/-- 二元型滤过中grA单调 -/
theorem monotoneSub:Monotone (grA z z':M.Sub ι → M.Sub ι) := fun _ _ h =>
  iSup_mono fun _ => inf_le_inf_right _ (sup_le_sup_right (inf_le_inf_right _ h) _)
/-- 用grA z z' S控制iteratedPreimage -/
theorem iteratedBd (m:ℤ) (S:M.Sub ι):iteratedPreimage z z' m S ≤ grA z z' S := le_iSup (fun m => iteratedPreimage z z' m S) m
/-- 用外延性，将piSp值化为U -/
theorem uId (U:M.Sub Unit):(piSp fun _:Unit => U) = U :=
  Sub.ext fun x => (iffEquiv _ x).trans ⟨fun h => h (), fun h _ => h⟩
/-- 由同余性得f.1 (g.1 w)=k.1 w -/
theorem linFunEq5 {f g k:M.toSMS.saEnd} (h:f*g = k) (w:M.W):f.1 (g.1 w) = k.1 w :=
  LinearMap.congr_fun (congrArg Subtype.val h) w
/-- 核对(oneLeVal e m).1 w与差相等 -/
theorem add567 (m:ℤ) (w:M.W):(oneLeVal e m).1 w = (e m).1 w-(e (m+1)).1 w := rfl
namespace SATopIdem
variable (c:SATopIdem z z' R e)
include c
/-- 化简证属于piSp的判据 -/
theorem evalSm3 {m:ℤ} {x:ι → M.W}:x ∈ (piSp fun _:ι => z.step m).1 ↔ ∀ i, (e m).1 (x i) = x i := by
  simp only [iffEquiv, ← c.evalNe, subIff15 (c.idem m), forall_const]
/-- 改写证属于piSp的判据 -/
theorem stepIffAdd2 {m:ℤ} {x:ι → M.W} :
    x ∈ (piSp fun _:ι => z.step (m+1)).1 ↔ ∀ i, (e (m+1)).1 (x i) = x i := by
  rw [← c.evalSm3, Int.cast_add, Int.cast_one]
/-- 化简证属于piSp的判据 -/
theorem stepIffAdd3 {m:ℤ} {x:ι → M.W}:x ∈ (piSp fun _:ι => z'.step (-m)).1 ↔ ∀ i, (e (m+1)).1 (x i) = 0 := by
  simp only [iffEquiv, ← c.topEqStep, subIff15 (c.mulEqSub2 _), forall_const]
  exact forall_congr' fun i => sub_eq_self
omit [Fintype ι] in
/-- 逐点，将有限和化为x -/
theorem iccEqX2 (x:ι → M.W): ∑ m ∈ Finset.Icc (-(R:ℤ)) R, (fun i => (oneLeVal e m).1 (x i)) = x := by
  funext i
  have h := LinearMap.congr_fun (congrArg Subtype.val c.iccEqOne) (x i)
  rw [AddSubmonoidClass.coe_finsetSum, LinearMap.sum_apply] at h
  rw [Finset.sum_apply]
  exact h
/-- 将iteratedPreimage化为sub3 -/
theorem iteratedEqStep (m:ℤ) (S:M.Sub ι):iteratedPreimage z z' m S = (S ⊓ piSp fun _ => z.step m).sub3 (oneLeVal e m) := by
  refine le_antisymm ?_ (iffSub2.2 fun s hs => ⟨addIff3.2 ⟨s, hs, fun i => -(e (m+1)).1 (s i), ?_, ?_⟩, ?_⟩)
  · rintro x ⟨hx, hx'⟩
    obtain ⟨s, hs, t, ht, rfl⟩ := addIff3.1 hx
    refine ⟨s, hs, funext fun i => ?_⟩
    have := c.stepIffAdd3.1 hx' i
    rw [Pi.add_apply, map_add, c.stepIffAdd2.1 ht i] at this
    change (oneLeVal e m).1 (s i) = s i+t i
    rw [add567, c.evalSm3.1 hs.2 i, sub_eq_add_neg, eq_neg_of_add_eq_zero_right this]
  · exact c.stepIffAdd2.2 fun i => by rw [map_neg, linFunEq5 (c.idem _)]
  · funext i
    rw [Pi.add_apply, add567, c.evalSm3.1 hs.2 i, sub_eq_add_neg]
  · exact c.stepIffAdd3.2 fun i => linFunEq5 (c.mulEqZero30 (by omega)) _
/-- 用存在性刻画x -/
theorem iteratedPreimageIff2 {m:ℤ} {S:M.Sub ι} {x:ι → M.W}:x ∈ (iteratedPreimage z z' m S).1 ↔
    ∃ s ∈ S.1, (∀ i, (e m).1 (s i) = s i) ∧ (fun i => (oneLeVal e m).1 (s i)) = x := by
  rw [c.iteratedEqStep, iffIffSub]
  simp only [iffIff, c.evalSm3, and_assoc]
/-- 用oneLeVal刻画x∈(grA z z' S).1 -/
theorem iffIsHom {S:M.Sub ι} {x:ι → M.W} :
    x ∈ (grA z z' S).1 ↔ ∀ m, (fun i => (oneLeVal e m).1 (x i)) ∈ (iteratedPreimage z z' m S).1 := by
  refine ⟨fun hx m => ?_, fun hx => ?_⟩
  · have le:grA z z' S ≤ (iteratedPreimage z z' m S).sub18 (oneLeVal e m) := iSup_le fun l y hy => by
      obtain ⟨s, -, -, rfl⟩ := c.iteratedPreimageIff2.1 hy
      rw [iffIffSub2]
      rcases eq_or_ne m l with rfl | hl
      · simpa only [linFunEq5 (c.mul187 m)] using hy
      · exact Set.mem_of_eq_of_mem (funext fun i => linFunEq5 (c.mulEqZero12 hl) _) (Submodule.zero_mem _)
    exact le hx
  · rw [← c.iccEqX2 x]
    exact Submodule.sum_mem _ fun m _ => iteratedBd m S (hx m)
/-- 逐点求iteratedPreimage的值 -/
theorem iteratedPreimage2 (m:ℤ) (S:M.Sub ι):iteratedPreimage z z' m (grA z z' S) = iteratedPreimage z z' m S := by
  refine le_antisymm (fun x hx => ?_) fun x hx => ?_
  · obtain ⟨s, hs, -, rfl⟩ := c.iteratedPreimageIff2.1 hx
    exact c.iffIsHom.1 hs m
  · obtain ⟨s, -, -, rfl⟩ := c.iteratedPreimageIff2.1 hx
    exact c.iteratedPreimageIff2.2 ⟨_, iteratedBd m S hx, fun i => linFunEq5 (c.mul273 le_rfl) _,
      funext fun i => linFunEq5 (c.mul187 m) _⟩
/-- 把联合rank分解为两项和 -/
theorem iteratedEqAdd (m:ℤ) (S:M.Sub ι):FMS.rank (M := M) (S ⊓ piSp fun _ => z.step m) =
    FMS.rank (iteratedPreimage z z' m S)+FMS.rank (M := M) (S ⊓ piSp fun _ => z.step (m+1:ℤ)) := by
  rw [FMS.sub6 (oneLeVal e m), c.iteratedEqStep]
  congr 2
  refine Sub.ext fun x => ?_
  simp only [iffIff, iffIffSub2, subIff3, c.evalSm3, funext_iff, Pi.zero_apply, add567, sub_eq_zero, and_assoc]
  refine and_congr_right fun _ => ⟨fun hx i => (hx.2 i).symm.trans (hx.1 i), fun hx => ?_⟩
  have fix: ∀ i, (e m).1 (x i) = x i := fun i => by rw [← hx i, linFunEq5 (c.mul260 (by omega))]
  exact ⟨fix, fun i => (fix i).trans (hx i).symm⟩
/-- 归纳证核对grA对秩的影响 -/
theorem stepInt (m:ℤ) (S:M.Sub ι) :
    FMS.rank (M := M) (grA z z' S ⊓ piSp fun _ => z.step m) = FMS.rank (M := M) (S ⊓ piSp fun _ => z.step m) := by
  have high: ∀ l:ℤ, R < l →
      FMS.rank (M := M) (grA z z' S ⊓ piSp fun _ => z.step l) = FMS.rank (M := M) (S ⊓ piSp fun _ => z.step l) :=
    fun l hl => by rw [stepEqBot7 c.int hl, subEqBot6, inf_bot_eq, inf_bot_eq]
  rcases le_or_gt m (R+1) with hm | hm
  · induction m, hm using Int.leInductionDown with
    | base => exact high _ (by omega)
    | pred m _ ih => rw [c.iteratedEqAdd, c.iteratedEqAdd (m-1) S, c.iteratedPreimage2, sub_add_cancel, ih]
  · exact high m (by omega)
/-- 改写证核对grA对秩的影响 -/
theorem intLeRflEq (S:M.Sub ι):FMS.rank (grA z z' S) = FMS.rank S := by
  have := c.stepInt (-R) S
  rwa [stepEqTop5 c.int le_rfl, subEqTop, inf_top_eq, inf_top_eq] at this
/-- 二元型滤过中grA为顶元 -/
theorem topEqRk:grA z z' (⊤ : M.Sub ι) = ⊤ := FMS.aEqB4 le_top (c.intLeRflEq ⊤).ge
/-- 二元型滤过中grA为底元 -/
theorem subEqBot9:grA z z' (⊥ : M.Sub ι) = ⊥ := (FMS.aEqB4 bot_le (c.intLeRflEq ⊥).le).symm
/-- 用grA控制映射 -/
theorem fixLe (t:Matrix κ ι K) (A:M.Sub ι):(grA z z' A).map t ≤ grA z z' (A.map t) := by
  rintro _ ⟨x, hx, rfl⟩
  refine c.iffIsHom.2 fun m => ?_
  obtain ⟨s, hs, fix, eq⟩ := c.iteratedPreimageIff2.1 (c.iffIsHom.1 hx m)
  refine c.iteratedPreimageIff2.2 ⟨_, ⟨s, hs, rfl⟩, fun k => ?_, ?_⟩
  · rw [← congrFun (arAct32 (e m).1 t s) k, funext fix]
  · rw [← arAct32, ← arAct32, eq]
/-- 用逆像控制grA -/
theorem comapSmBd6 (t:Matrix κ ι K) (B:M.Sub κ):grA z z' (B.comap t) ≤ (grA z z' B).comap t :=
  comapSmIff.1 ((c.fixLe t _).trans (monotoneSub (comapSmIff.2 le_rfl)))
/-- 将iteratedPreimage化为直和 -/
theorem dirSubmodules8 (m:ℤ) (A:M.Sub ι) (B:M.Sub κ) :
    iteratedPreimage z z' m (A.directSum B) = (iteratedPreimage z z' m A).directSum (iteratedPreimage z z' m B) := by
  refine Sub.ext fun x => ?_
  simp only [dirIffInl, c.iteratedPreimageIff2]
  constructor
  · rintro ⟨s, hs, fix, rfl⟩
    exact ⟨⟨_, hs.1, fun i => fix _, rfl⟩, _, hs.2, fun i => fix _, rfl⟩
  · rintro ⟨⟨s, hs, fix, eq⟩, t, ht, fix', eq'⟩
    refine ⟨Sum.elim s t, ⟨hs, ht⟩, Sum.rec fix fix', funext (Sum.rec (congrFun eq) (congrFun eq'))⟩
/-- 用外延性，把grA化为直和 -/
theorem dirSubmodules4 (A:M.Sub ι) (B:M.Sub κ):grA z z' (A.directSum B) = (grA z z' A).directSum (grA z z' B) :=
  Sub.ext fun x => by simp only [dirIffInl, c.iffIsHom, c.dirSubmodules8, forall_and]
/-- 核验二元型滤过中的z -/
theorem iffSub3 (S:M.Sub Unit):L2F.PairingsAt z z' (grA z z' S) :=
  (c.sEqStep2 _).2 fun m => iffSub2.2 fun _ hx => iteratedBd m S (c.iffIsHom.1 hx m)
/-- 改写得grA z z' S=S -/
theorem sE35 {S:M.Sub Unit} (h:L2F.PairingsAt z z' S):grA z z' S = S := by
  refine FMS.aEqB4 (iSup_le fun m => ?_) (c.intLeRflEq S).ge
  rw [c.iteratedEqStep]
  exact (monotoneLLe _ inf_le_left).trans ((c.sEqStep2 S).1 h m)
/-- 化简证核对grA对秩的影响 -/
theorem stepUE (S:M.Sub Unit) (b:ℝ) :
    FMS.rank (M := M) (grA z z' S ⊓ z.step b) = FMS.rank (M := M) (S ⊓ z.step b) := by
  simpa only [uId, ← c.int.1 b] using c.stepInt ⌈b⌉ S
end SATopIdem
end BinFm.LeSupIdem
end APF
end
end

/- P.M80034 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace APF
open RMA
namespace BinFm.LeSupIdem
variable {K:Type} [Field K] {M:FMS.{0} K}
/-- 用下取整定义cellA -/
def cellA (δ θ:ℝ) (R:ℕ) (a:ℝ):ℝ := (⌊max (-R:ℝ) (min R (a/δ+θ))⌋ : ℤ)
variable {δ θ:ℝ} {R:ℕ}
/-- 转换数域证m的等价判据 -/
theorem mulIff35 (hδ:0 < δ) {m:ℤ} {a:ℝ}:m ≤ cellA δ θ R a ↔ m ≤ -(R:ℤ) ∨ (m ≤ R ∧ (m-θ)*δ ≤ a) := by
  rw [cellA, Int.cast_le, Int.le_floor, le_max_iff, le_min_iff, ← sub_le_iff_le_add, le_div_iff₀ hδ]
  norm_cast
/-- 由单调性证cellA单调 -/
theorem monotone24 (hδ:0 < δ):Monotone (cellA δ θ R) := fun a b h => by
  unfold cellA
  gcongr
/-- 转换数域得|cellA δ θ R a|≤R -/
theorem rBd21 (a:ℝ): |cellA δ θ R a| ≤ R := by
  have hR:(-R:ℝ) ≤ R := neg_le_self R.cast_nonneg
  refine abs_le.2 ⟨?_, (Int.floor_le _).trans (max_le hR (min_le_left _ _))⟩
  have: -(R:ℤ) ≤ ⌊max (-R:ℝ) (min R (a/δ+θ))⌋ := Int.le_floor.2 (by push_cast; exact le_max_left _ _)
  rw [cellA]
  exact_mod_cast this
/-- 推出L2F.PrimesPmin (cellA δ θ R) -/
theorem monotoneRBd (hδ:0 < δ):L2F.PrimesPmin (cellA δ θ R) :=
  ⟨monotone24 hδ, R, fun a => (rBd21 a).trans (le_mul_of_one_le_right R.cast_nonneg (by simp))⟩
/-- 构造L2F.PrimesPmin所需见证 -/
theorem negLeNegMonotoneGt (hδ:0 < δ):L2F.PrimesPmin fun a => -cellA δ θ R (-a) :=
  ⟨fun _ _ h => neg_le_neg (monotone24 hδ (neg_le_neg h)), R, fun a => by
    rw [abs_neg]
    exact (rBd21 _).trans (le_mul_of_one_le_right R.cast_nonneg (by simp))⟩
/-- 用外延性求L2F.comp的值 -/
theorem monotoneEqZ {δ:ℝ≥0} (hδ:(0:ℝ) < δ) (n:M.F) :
    L2F.comp (cellA δ θ R) (monotoneRBd hδ) n = roundedTruncation R ((δ⁻¹ • n).shift θ) := by
  apply APF.L2F.ext
  funext a
  have ceil: ∀ b, a ≤ cellA δ θ R b ↔ ((⌈a⌉ : ℤ):ℝ) ≤ cellA δ θ R b := fun b => by
    rw [cellA, Int.cast_le, Int.ceil_le]
  have ne:δ⁻¹ ≠ 0 := inv_ne_zero (NNReal.coe_pos.1 hδ).ne'
  simp only [L2F.compstep, roundedTruncation, L2F.inlEqStep, L2F.stepE, L2F.natAbsEqStep, L2F.stepBd ne, sub_zero,
    div_one, one_mul, zero_add, Set.mem_ofPred_eq, ceil, mulIff35 hδ, NNReal.coe_natCast, NNReal.coe_inv,
    div_inv_eq_mul]
  norm_cast
  split_ifs with low high
  · simp only [low, true_or, iSup_pos, n.top]
  · simp only [low, high, false_or, true_and]
    exact le_antisymm (iSup₂_le fun _ hb => n.anti hb) (le_iSup₂_of_le _ le_rfl le_rfl)
  · simp only [low, high, false_and, or_false, iSup_false, iSup_bot]
/-- 把阶梯值化为上确界 -/
theorem stepCut (hδ:0 < δ) (n':M.F) {m:ℤ} (low: -(R:ℤ) < m) (high:m ≤ R) :
    (L2F.comp _ (negLeNegMonotoneGt (θ := θ) (R := R) hδ) n').step (1-m) = ⨆ b > -((m-θ)*δ), n'.step b := by
  have cut: ∀ b:ℝ, 1-(m:ℝ) ≤ -cellA δ θ R (-b) ↔ b > -((m-θ)*δ) := fun b => by
    have lt:1-(m:ℝ) ≤ -cellA δ θ R (-b) ↔ ¬ m ≤ cellA δ θ R (-b) := by
      rw [cellA]
      norm_cast
      omega
    rw [lt, mulIff35 hδ, or_iff_right low.not_ge, and_iff_right high, not_le, gt_iff_lt, neg_lt]
  simp only [L2F.compstep, Set.mem_ofPred_eq, cut]
end BinFm.LeSupIdem
end APF
end
end

/- P.M23456 -/
section
open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
namespace BinFm
variable {K:Type} [Field K] {M:FMS.{0} K}
/-- TSmul含z及z' -/
structure TSmul (M:FMS.{0} K) where
  z:M.F
  z':M.F
  R:ℕ
  topA:L2F.IsOpp z z'
  int:IntStep z R
namespace TSmul
variable (c:TSmul M)
/-- 推出IntStep c.z' c.R -/
theorem isIntIff:IntStep c.z' c.R := LeSupIdem.ceilAnti c.topA c.int
/-- 验证二元型滤过的L2F.IsOpp -/
theorem valEqZero12 (n:ℕ):L2F.IsOpp ((n:ℝ≥0) • c.z) ((n:ℝ≥0) • c.z') := c.topA.smul n
/-- 组合TSmul数据得到smul -/
def smul (n:ℕ):TSmul M := ⟨(n:ℝ≥0) • c.z, (n:ℝ≥0) • c.z', n*c.R, c.valEqZero12 n, c.int.smul n⟩
/-- 用上确界定义sub27 -/
def sub27 (ι:Type) [Fintype ι] (S:M.Sub ι):M.Sub ι :=
  ⨆ m:ℤ, ((S ⊓ piSp fun _ => c.z.step m) ⊔ piSp fun _ => c.z.step (m+1)) ⊓ piSp fun _ => c.z'.step (-m)
/-- 核验二元型滤过中的z -/
private theorem topInt2:LeSupIdem.SATopIdem c.z c.z' c.R (LeSupIdem.exIdemEvalNe c.topA c.int).choose :=
  (LeSupIdem.exIdemEvalNe c.topA c.int).choose_spec
/-- 二元型滤过中c.sub27 ι单调 -/
theorem monotone13 (ι:Type) [Fintype ι]:Monotone (c.sub27 ι) := LeSupIdem.monotoneSub
/-- 核对sub27对秩的影响 -/
theorem topMatEq (ι:Type) [Fintype ι] (S:M.Sub ι):FMS.rank (c.sub27 ι S) = FMS.rank S := c.topInt2.intLeRflEq S
/-- 推出c.sub27 ι⊤=⊤ -/
theorem top13 (ι:Type) [Fintype ι]:c.sub27 ι ⊤ = ⊤ := c.topInt2.topEqRk
/-- 推出c.sub27 ι⊥=⊥ -/
theorem bot8 (ι:Type) [Fintype ι]:c.sub27 ι ⊥ = ⊥ := c.topInt2.subEqBot9
/-- 用c.sub27控制映射 -/
theorem topMatLe {ι κ:Type} [Fintype ι] [Fintype κ] (t:Matrix κ ι K) (A:M.Sub ι) :
    (c.sub27 ι A).map t ≤ c.sub27 κ (A.map t) := c.topInt2.fixLe t A
/-- 用逆像控制c.sub27 -/
theorem comapBd9 {ι κ:Type} [Fintype ι] [Fintype κ] (t:Matrix κ ι K) (B:M.Sub κ) :
    c.sub27 ι (B.comap t) ≤ (c.sub27 κ B).comap t := c.topInt2.comapSmBd6 t B
/-- 把c.sub27化为直和 -/
theorem dirSubmodules14 {ι κ:Type} [Fintype ι] [Fintype κ] (A:M.Sub ι) (B:M.Sub κ) :
    c.sub27 (ι ⊕ κ) (A.directSum B) = (c.sub27 ι A).directSum (c.sub27 κ B) := c.topInt2.dirSubmodules4 A B
/-- 由map_le和le_comap构造valPolyLe -/
def valPolyLe:FMS.LaxHom M M where
  app ι _ := ⟨c.sub27 ι, c.monotone13 ι⟩
  rank_app ι _ := c.topMatEq ι
  app_top ι _ := c.top13 ι
  map_le := c.topMatLe
  le_comap := c.comapBd9
  app_directSum := c.dirSubmodules14
/-- 核验二元型滤过中的z -/
theorem topIntSub (S:M.Sub Unit):L2F.PairingsAt c.z c.z' (c.sub27 Unit S) := c.topInt2.iffSub3 S
/-- 推出c.sub27 Unit S=S -/
theorem sId8 {S:M.Sub Unit} (h:L2F.PairingsAt c.z c.z' S):c.sub27 Unit S = S := c.topInt2.sE35 h
/-- 改写证核对mapF对cPair的影响 -/
theorem lawEq (x:M.F):cPair (c.valPolyLe.mapF x) c.z = cPair x c.z := by
  have law:L2F.rankMeas (c.valPolyLe.mapF x) c.z = L2F.rankMeas x c.z := L2F.mesE _ _ fun a b =>
    (L2F.jointIci x c.z a b).trans (c.topInt2.stepUE (x.step a) b).symm
  rw [L2F.lowE, L2F.lowE, law]
end TSmul
/-- 使乘π m的积与π m相等 -/
theorem TSmul.iccIff (c:TSmul M): ∃ π:ℤ → M.toSMS.saEnd, (∀ m, π m*π m = π m) ∧
    (∀ m m', m ≠ m' → π m*π m' = 0) ∧ ∑ m ∈ Finset.Icc (-(c.R:ℤ)) c.R, π m = 1 ∧
    (∀ m, SMS.Sub.sub3 (π m) ⊤ = c.z.step m ⊓ c.z'.step (-m)) ∧
    (∀ m:ℤ, c.z.step m = ⨆ i ≥ m, SMS.Sub.sub3 (π i) ⊤) ∧ (∀ m:ℤ, c.z'.step (-m) = ⨆ i ≤ m, SMS.Sub.sub3 (π i) ⊤) ∧
    ∀ S:M.Sub Unit, L2F.PairingsAt c.z c.z' S ↔ ∀ m, S.sub3 (π m) ≤ S :=
  have h := c.topInt2
  ⟨LeSupIdem.oneLeVal _, h.mul187, fun _ _ => h.mulEqZero12, h.iccEqOne, h.topEqStep2, h.stepEqSub3, h.stepEqSub2,
    h.sEqStep2⟩
/-- 使阶梯值与上确界相等 -/
theorem step85 {n n':M.F} (h:L2F.IsOpp n n') {δ:ℝ≥0} (hδ:δ ≠ 0) (θ:ℝ) (R:ℕ) :
    ∃ c:TSmul M, c.R = R ∧ c.z = roundedTruncation R ((δ⁻¹ • n).shift θ) ∧
      (∀ S, L2F.PairingsAt n n' S → L2F.PairingsAt c.z c.z' S) ∧
      ∀ m:ℤ, -(R:ℤ) < m → m ≤ R → c.z'.step (1-m) = ⨆ b > -((m-θ)*δ), n'.step b := by
  have pos:(0:ℝ) < δ := NNReal.coe_pos.2 hδ.bot_lt
  have eq := LeSupIdem.monotoneEqZ (θ := θ) (R := R) pos n
  exact ⟨⟨_, _, R, h.comp _ (LeSupIdem.monotoneRBd pos) (LeSupIdem.negLeNegMonotoneGt pos), eq ▸ rangeStep R _⟩, rfl, eq,
    fun _ => h.shiftConst _ (LeSupIdem.monotoneRBd pos) (LeSupIdem.negLeNegMonotoneGt pos), fun _ => LeSupIdem.stepCut pos n'⟩
/-- 选取c满足L2F.PairingsAt -/
theorem cellIff {n n':M.F} (h:L2F.IsOpp n n') {δ:ℝ≥0} (hδ:δ ≠ 0) (θ:ℝ) (R:ℕ) :
    ∃ c:TSmul M, c.R = R ∧ c.z = roundedTruncation R ((δ⁻¹ • n).shift θ) ∧
      ∀ S, L2F.PairingsAt n n' S → L2F.PairingsAt c.z c.z' S :=
  (step85 h hδ θ R).imp fun _ hc => ⟨hc.1, hc.2.1, hc.2.2.1⟩
end BinFm
namespace ResGeo
export BinFm (TSmul)
end ResGeo
end APF
end
end

/- P.M41338 -/
section
open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA CAT0 BinFm
variable {K:Type} [Field K] {M:FMS.{0} K}
/-- 取intgGtNorm为SMS.Sub.sub3 f⊤ -/
def intgGtNorm (f:M.toSMS.saEnd):M.Sub Unit := SMS.Sub.sub3 f ⊤
/-- 要求S.sub3 f≤S -/
def Stab (f:M.toSMS.saEnd) (S:M.Sub Unit):Prop := S.sub3 f ≤ S
/-- 将rank值化为FMS.rank S -/
theorem appEnd (u:M.toSMS.saEndˣ) {ι:Type} [Fintype ι] (S:M.Sub ι) :
    FMS.rank (M := M) (S.sub3 u.1) = FMS.rank S := by
  obtain ⟨φ, hφ, h⟩ := FMS.app12 u
  rw [← h, hφ ι S]
/-- 选取φ实现φ.app ι S等式 -/
theorem sub157 (u:M.toSMS.saEndˣ): ∃ φ:M.toSMS.Hom M.toSMS,
    ∀ (ι:Type) [Fintype ι] (S:M.Sub ι), φ.app ι S = S.sub3 u.1 := SMS.app12 u
/-- 取subEnd为(sub157 u).choose -/
def subEnd (u:M.toSMS.saEndˣ):M.toSMS.Hom M.toSMS := (sub157 u).choose
/-- 推出(subEnd u).app ι S=S.sub3 u.1 -/
theorem app44 (u:M.toSMS.saEndˣ) (ι:Type) [Fintype ι] (S:M.Sub ι):(subEnd u).app ι S = S.sub3 u.1 :=
  (sub157 u).choose_spec ι S
/-- 改写证作用保持秩 -/
theorem appApp2 (u:M.toSMS.saEndˣ) (S:M.Sub Unit):FMS.rank (M := M) ((subEnd u).app Unit S) = FMS.rank S := by
  rw [app44, appEnd]
/-- 由FMS.mapF构造saStep -/
def saStep (u:M.toSMS.saEndˣ) (x:M.F):M.F := FMS.mapF (subEnd u) (appApp2 u) x
/-- 把阶梯值化为sub3 -/
theorem stepE6 (u:M.toSMS.saEndˣ) (x:M.F) (a:ℝ):(saStep u x).step a = (x.step a).sub3 u.1 :=
  app44 u Unit _
/-- 逐点核对saStep的等式 -/
theorem mul313 (u u':M.toSMS.saEndˣ) (x:M.F):saStep (u*u') x = saStep u (saStep u' x) :=
  L2F.ext (funext fun a => by simp only [stepE6, Units.val_mul, SMS.Sub.mul15])
/-- saStep与box换序 -/
theorem saMatEq2 (u:M.toSMS.saEndˣ) (x y:M.F):saStep u (APF.RMA.box x y) = (APF.RMA.box (saStep u x) (saStep u y)) := FMS.coneE _ _ x y
/-- 证明saStep与数乘相容 -/
theorem saMatEq (u:M.toSMS.saEndˣ) (c:ℝ≥0) (x:M.F):saStep u (c • x) = c • saStep u x := FMS.cone2 _ _ c x
/-- 将cPair值化为cPair x y -/
theorem mat219 (u:M.toSMS.saEndˣ) (x y:M.F):cPair (saStep u x) (saStep u y) = cPair x y := FMS.mat43 _ _ x y
/-- 逐点得saStep u x=x -/
theorem xE29 {u:M.toSMS.saEndˣ} {x:M.F} (h: ∀ a, Stab u.1 (x.step a)):saStep u x = x :=
  L2F.ext (funext fun a => (stepE6 u x a).trans (FMS.aEqB4 (h a) (appEnd u _).ge))
section Calculus
variable {e f g:M.toSMS.saEnd} {S:M.Sub Unit}
/-- 把intgGtNorm化为sub3 -/
theorem mul48 (f g:M.toSMS.saEnd):intgGtNorm (f*g) = (intgGtNorm g).sub3 f := SMS.Sub.mul15 f g ⊤
/-- 比较intgGtNorm在f*g和f处 -/
theorem mulBd24 (f g:M.toSMS.saEnd):intgGtNorm (f*g) ≤ intgGtNorm f := SMS.Sub.subBd9 f g
/-- 用并控制intgGtNorm -/
theorem addBd309 (f g:M.toSMS.saEnd):intgGtNorm (f+g) ≤ intgGtNorm f ⊔ intgGtNorm g := SMS.Sub.addBd11 f g ⊤
/-- 推出intgGtNorm f=⊥↔f=0 -/
theorem botIff:intgGtNorm f = ⊥ ↔ f = 0 := SMS.Sub.subIff8
/-- 用e*f=f刻画intgGtNorm -/
theorem mulIff (he:e*e = e):intgGtNorm f ≤ intgGtNorm e ↔ e*f = f := SMS.Sub.subIffMul he
/-- 推出S.sub3 f≤intgGtNorm f -/
theorem smsSubLe (f:M.toSMS.saEnd) (S:M.Sub Unit):S.sub3 f ≤ intgGtNorm f := SMS.Sub.monotoneLLe f le_top
/-- 将秩写作FMS.rkLeMinpoly值 -/
theorem stabEq (f:M.toSMS.saEnd):FMS.rank (intgGtNorm f) = FMS.rkLeMinpoly f := rfl
/-- 二元型滤过中有Stab 0 S -/
theorem Stab.aevalIff (S:M.Sub Unit):Stab 0 S := (SMS.Sub.botE S).trans_le bot_le
/-- 二元型滤过中有Stab 1 S -/
theorem Stab.ackMem (S:M.Sub Unit):Stab 1 S := (SMS.Sub.aId4 S).le
/-- 二元型滤过中有Stab (f*g) S -/
theorem Stab.mul (hf:Stab f S) (hg:Stab g S):Stab (f*g) S :=
  (SMS.Sub.mul15 f g S).trans_le ((SMS.Sub.monotoneLLe f hg).trans hf)
/-- 二元型滤过中有Stab (f+g) S -/
theorem Stab.add (hf:Stab f S) (hg:Stab g S):Stab (f+g) S := (SMS.Sub.addBd11 f g S).trans (sup_le hf hg)
/-- 二元型滤过中有Stab (f-g) S -/
theorem Stab.midFldGt (hf:Stab f S) (hg:Stab g S):Stab (f-g) S := (SMS.Sub.sBd3 f g S).trans (sup_le hf hg)
/-- 推出Stab (c•f) S -/
theorem Stab.smul (c:K) (hf:Stab f S):Stab (c • f) S := (SMS.Sub.smulMemLe c f S).trans hf
/-- 求和保持Stab -/
theorem Stab.mprA {J:Type*} {s:Finset J} {a:J → M.toSMS.saEnd} (h: ∀ j ∈ s, Stab (a j) S) :
    Stab (∑ j ∈ s, a j) S := SMS.Sub.sumLeB h
/-- 双向比较得f=0 -/
theorem fEqZero3 {α:Type*} {l:Filter α} [l.NeBot] {r:α → ℝ} (hr:Tendsto r l (𝓝 0))
    (h: ∀ᶠ n in l, FMS.rkLeMinpoly f ≤ r n):f = 0 :=
  FMS.iffSubIffSub2.1 (le_antisymm (ge_of_tendsto hr h) (FMS.valNonneg36 f))
end Calculus
/-- SASupp2含π及idem -/
structure SASupp2 (M:FMS.{0} K) where
  π:ℤ → M.toSMS.saEnd
  idem: ∀ i, π i*π i = π i
  suppE: ∀ i j, i ≠ j → π i*π j = 0
  total: ⨆ i, intgGtNorm (π i) = ⊤
  sq:Summable fun i:ℤ => (i:ℝ)^2*FMS.rank (intgGtNorm (π i))
namespace SASupp2
variable (G:SASupp2 M)
/-- 用上确界定义oneLeRk -/
def oneLeRk (i:ℤ):M.Sub Unit := ⨆ l ≥ i, intgGtNorm (G.π l)
/-- 用上确界定义valStrictBd2 -/
def valStrictBd2 (i:ℤ):M.Sub Unit := ⨆ l < i, intgGtNorm (G.π l)
/-- 要求G.π i=0 -/
def lam5 (n:ℕ):Prop := ∀ i:ℤ, i < -n ∨ n ≤ i → G.π i = 0
/-- 核对G.π i*G.π j与G.π相等 -/
theorem mul76 (i j:ℤ):G.π i*G.π j = if i = j then G.π i else 0 := by
  split_ifs with h
  exacts [h ▸ G.idem i, G.suppE i j h]
/-- 改写证核对积与a i*G.π i相等 -/
theorem sumEqMul3 (a:ℤ → M.toSMS.saEnd) {s:Finset ℤ} {i:ℤ} (hi:i ∈ s) :
    (∑ j ∈ s, a j*G.π j)*G.π i = a i*G.π i := by
  rw [Finset.sum_mul, Finset.sum_eq_single_of_mem i hi fun j _ h => by rw [mul_assoc, G.suppE j i h, mul_zero],
    mul_assoc, G.idem]
/-- 推出(∑j∈s,G.π j)*G.π i=G.π i -/
theorem sum191 {s:Finset ℤ} {i:ℤ} (hi:i ∈ s):(∑ j ∈ s, G.π j)*G.π i = G.π i := by
  simpa using G.sumEqMul3 1 hi
/-- 逐项，将积展开为有限和 -/
theorem sum370 {s t:Finset ℤ} (h:s ⊆ t):(∑ j ∈ t, G.π j) * ∑ j ∈ s, G.π j = ∑ j ∈ s, G.π j := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i hi => G.sum191 (h hi)
/-- 证明和式的收敛性 -/
theorem tendstoGtTop14:Tendsto (fun s:Finset ℤ => FMS.rkLeMinpoly (1 - ∑ i ∈ s, G.π i)) atTop (𝓝 0) := by
  have idem: ∀ s:Finset ℤ, (∑ j ∈ s, G.π j) * ∑ j ∈ s, G.π j = ∑ j ∈ s, G.π j := fun s =>
    G.sum370 subset_rfl
  have mono:Monotone fun s:Finset ℤ => intgGtNorm (∑ i ∈ s, G.π i) := fun s t h =>
    (mulIff (idem t)).2 (G.sum370 h)
  have top: ⨆ s:Finset ℤ, intgGtNorm (∑ i ∈ s, G.π i) = ⊤ :=
    top_le_iff.1 (G.total.ge.trans (iSup_le fun i => le_iSup_of_le {i} (by rw [Finset.sum_singleton])))
  have lim := (CRL.tendstoGtTop7 mono).const_sub M.mass
  rw [top, FMS.subCardEq, ← FMS.mass, sub_self] at lim
  exact lim.congr fun s => sub_eq_of_eq_add' (FMS.add64 (SMS.Sub.isComplSub (idem s))).symm
/-- 由单调性证函数可求和 -/
theorem summGt2:Summable fun i:ℤ => FMS.rank (intgGtNorm (G.π i)) := by
  refine G.sq.of_norm_bounded_eventually ((eventually_cofinite_ne 0).mono fun i hi => ?_)
  rw [Real.norm_of_nonneg (FMS.valNonneg5 _)]
  exact le_mul_of_one_le_left (FMS.valNonneg5 _) (by exact_mod_cast (one_le_sq_iff_one_le_abs i).2 (Int.one_le_abs hi))
/-- 多项式估算证函数可求和 -/
theorem summGtPow4 (t:ℝ):Summable fun i:ℤ => (i+t)^2*FMS.rank (intgGtNorm (G.π i)) := by
  refine ((G.sq.mul_left 2).add (G.summGt2.mul_left (2*t^2))).of_nonneg_of_le
    (fun i => mul_nonneg (sq_nonneg _) (FMS.valNonneg5 _)) fun i => ?_
  rw [← mul_assoc, ← add_mul]
  exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (i-t)]) (FMS.valNonneg5 _)
/-- 把intgGtNorm化为上确界 -/
theorem mul406 (f:M.toSMS.saEnd):intgGtNorm f = ⨆ i, intgGtNorm (f*G.π i) := by
  simp only [mul48, ← FMS.subE11, G.total]
  rfl
/-- 改写得f=g -/
theorem fEqG {f g:M.toSMS.saEnd} (h: ∀ i, f*G.π i = g*G.π i):f = g := by
  rw [← sub_eq_zero, ← botIff, G.mul406]
  exact iSup_eq_bot.2 fun i => by rw [sub_mul, h, sub_self, botIff]
/-- 化简得f=g -/
theorem fEqG2 {f g:M.toSMS.saEnd} (h: ∀ i, G.π i*f = G.π i*g):f = g := by
  refine sub_eq_zero.1 (fEqZero3 G.tendstoGtTop14 (.of_forall fun s => ?_))
  have:(1 - ∑ i ∈ s, G.π i)*(f-g) = f-g := by simp [sub_mul, mul_sub, Finset.sum_mul, h]
  exact this ▸ (FMS.mulBd19 _ _).1
/-- 选取u实现u*G.π i等式 -/
theorem exSpanUniv (a:ℤ → M.toSMS.saEnd): ∃ u:M.toSMS.saEnd, ∀ i, u*G.π i = a i*G.π i := by
  obtain ⟨u, hu⟩ := FMS.tendstoGtTop16 (fun i => a i*G.π i)
    (G.summGt2.of_nonneg_of_le (fun _ => FMS.valNonneg36 _) fun i => (FMS.mulBd19 _ _).2)
  refine ⟨u, fun i => (sub_eq_zero.1 (fEqZero3 hu ((eventually_ge_atTop {i}).mono fun s hi => ?_))).symm⟩
  rw [← G.sumEqMul3 a (Finset.singleton_subset_iff.1 hi), ← sub_mul]
  exact (FMS.mulBd19 _ _).1
/-- 将f i•1).choose代入(G.exSpanUniv -/
def instMulIdCard (f:ℤ → K):M.toSMS.saEnd := (G.exSpanUniv fun i => f i • 1).choose
/-- 把积化为数乘 -/
theorem mul39 (f:ℤ → K) (i:ℤ):G.instMulIdCard f*G.π i = f i • G.π i := by
  rw [instMulIdCard, (G.exSpanUniv fun i => f i • 1).choose_spec i, smul_one_mul]
/-- 分类，把积化为数乘 -/
theorem mul78 (f:ℤ → K) (i:ℤ):G.π i*G.instMulIdCard f = f i • G.π i := G.fEqG fun j => by
  rw [mul_assoc, mul39, mul_smul_comm, smul_mul_assoc, mul76]
  split_ifs with h
  exacts [by rw [h], by simp]
/-- 证明instMulIdCard保持乘法 -/
theorem mul91 (f g:ℤ → K):G.instMulIdCard (f*g) = G.instMulIdCard f*G.instMulIdCard g := G.fEqG fun i => by
  rw [mul_assoc, mul39, mul39, mul_smul_comm, mul39, smul_smul, Pi.mul_apply, mul_comm]
/-- 证明instMulIdCard保持加法 -/
theorem add109 (f g:ℤ → K):G.instMulIdCard (f+g) = G.instMulIdCard f+G.instMulIdCard g := G.fEqG fun i => by
  rw [add_mul, mul39, mul39, mul39, Pi.add_apply, add_smul]
/-- 证明instMulIdCard与数乘相容 -/
theorem smulMulEq (c:K) (f:ℤ → K):G.instMulIdCard (c • f) = c • G.instMulIdCard f := G.fEqG fun i => by
  rw [smul_mul_assoc, mul39, mul39, smul_smul, Pi.smul_apply, smul_eq_mul]
/-- 改写得G.instMulIdCard 1=1 -/
theorem one22:G.instMulIdCard 1 = 1 := G.fEqG fun i => by rw [mul39, Pi.one_apply, one_smul, one_mul]
/-- 化简得Stab f S -/
theorem stab6 {f:M.toSMS.saEnd} {S:M.Sub Unit} (h: ∀ i j, Stab (G.π i*f*G.π j) S) :
    Stab f S := by
  let e := fun s:Finset ℤ => ∑ i ∈ s, G.π i
  refine FMS.aLeB4 (l := atTop) (T := fun s => intgGtNorm ((1-e s)*f+e s*f*(1-e s))) ?_
    (.of_forall fun s => ?_)
  · refine squeeze_zero (fun _ => FMS.valNonneg5 _) (fun s => ?_)
      (by simpa using G.tendstoGtTop14.add G.tendstoGtTop14)
    exact (FMS.addLeS _ _).trans (add_le_add (FMS.mulBd19 _ _).1 (FMS.mulBd19 _ _).2)
  · have block:Stab (e s*f*e s) S := by
      simp only [e, Finset.sum_mul, Finset.mul_sum]
      exact Stab.mprA fun j _ => Stab.mprA fun i _ => h i j
    have split:f = e s*f*e s+((1-e s)*f+e s*f*(1-e s)) := by rw [sub_mul,mul_sub,one_mul,mul_one]; abel
    conv_lhs => rw [split]
    exact (SMS.Sub.addBd11 _ _ S).trans (sup_le_sup block (smsSubLe _ S))
/-- 二元型滤过中有Stab f S -/
theorem stab21 {f:M.toSMS.saEnd} {S:M.Sub Unit} (h: ∀ i j, Stab (G.π i*f*G.π j) S)
    (_stab29: ∀ i, Stab (G.π i) S):Stab f S := G.stab6 h
/-- 改写得Stab (G.instMulIdCard f) S -/
theorem stabA {S:M.Sub Unit} (hS: ∀ i, Stab (G.π i) S) (f:ℤ → K):Stab (G.instMulIdCard f) S :=
  G.stab6 fun i j => by rw [mul78]; exact ((hS i).smul _).mul (hS j)
/-- 通过instMulIdCard构造degMinpoly -/
def degMinpoly (s:Set ℤ):M.toSMS.saEnd := G.instMulIdCard (s.indicator 1)
open Classical in
/-- 分类证核对积与分段式相等 -/
theorem mul88 (s:Set ℤ) (i:ℤ):G.degMinpoly s*G.π i = if i ∈ s then G.π i else 0 := by
  rw [degMinpoly, mul39, Set.indicator_apply]
  split_ifs <;> simp
/-- 将积写作G.degMinpoly值 -/
theorem mulEqInter (s t:Set ℤ):G.degMinpoly s*G.degMinpoly t = G.degMinpoly (s ∩ t) := by rw [degMinpoly, degMinpoly, degMinpoly, ← mul91, Set.inter_indicator_one]
/-- 将积写作G.degMinpoly值 -/
theorem mul67 (s:Set ℤ):G.degMinpoly s*G.degMinpoly s = G.degMinpoly s := by rw [mulEqInter, Set.inter_self]
/-- 把差化为补集 -/
theorem subE163 (s:Set ℤ):1-G.degMinpoly s = G.degMinpoly sᶜ := by
  rw [sub_eq_iff_eq_add, degMinpoly, degMinpoly, ← add109, Set.indicator_compl_add_self, one22]
/-- 分类，将degMinpoly值化为G.π i -/
theorem inlEqSingleEq (i:ℤ):G.degMinpoly {i} = G.π i := G.fEqG fun j => by
  rw [mul88, mul76]
  by_cases h:i = j <;> simp [h, eq_comm]
/-- 将差写作G.π值 -/
theorem ici2 (i:ℤ):G.degMinpoly (Set.Ici i)-G.degMinpoly (Set.Ici (i+1)) = G.π i := by
  rw [← G.inlEqSingleEq, sub_eq_iff_eq_add, degMinpoly, degMinpoly, degMinpoly, ← add109, ← Set.insert_Ioi, Set.insert_eq,
    Set.indicator_union_of_disjoint (by simp)]
  rfl
/-- 分类，把sub3化为上确界 -/
theorem mul451 (f:M.toSMS.saEnd) (s:Set ℤ):(intgGtNorm (G.degMinpoly s)).sub3 f = ⨆ l ∈ s, intgGtNorm (f*G.π l) := by
  rw [← mul48, G.mul406]
  refine iSup_congr fun l => ?_
  rw [mul_assoc, mul88]
  split_ifs with h <;> simp [h, botIff]
/-- 把intgGtNorm化为上确界 -/
theorem framePre3 (s:Set ℤ):intgGtNorm (G.degMinpoly s) = ⨆ l ∈ s, intgGtNorm (G.π l) := by
  simpa only [SMS.Sub.aId4, one_mul] using G.mul451 1 s
/-- 把G.oneLeRk i化为intgGtNorm -/
theorem iciE (i:ℤ):G.oneLeRk i = intgGtNorm (G.degMinpoly (Set.Ici i)) := (G.framePre3 (Set.Ici i)).symm
/-- 核对valStrictBd2与intgGtNorm相等 -/
theorem iioE (i:ℤ):G.valStrictBd2 i = intgGtNorm (G.degMinpoly (Set.Iio i)) := (G.framePre3 (Set.Iio i)).symm
/-- 二元型滤过中G.oneLeRk反单调 -/
theorem antitone7:Antitone G.oneLeRk := fun _ _ h => biSup_mono fun _ hl => h.trans hl
/-- G.valStrictBd2单调 -/
theorem monotone21:Monotone G.valStrictBd2 := fun _ _ h => biSup_mono fun _ hl => hl.trans_le h
/-- 用G.oneLeRk i控制intgGtNorm -/
theorem leSupLeLe {i l:ℤ} (h:i ≤ l):intgGtNorm (G.π l) ≤ G.oneLeRk i := le_iSup₂_of_le l h le_rfl
/-- 用G.valStrictBd2控制intgGtNorm -/
theorem leSupLeLe2 {i l:ℤ} (h:l < i):intgGtNorm (G.π l) ≤ G.valStrictBd2 i := le_iSup₂_of_le l h le_rfl
/-- 用isComplSub推出IsCompl -/
theorem isComplMap (i:ℤ):IsCompl (G.oneLeRk i) (G.valStrictBd2 i) := by
  rw [iciE, iioE, ← Set.compl_Ici, ← subE163]
  exact SMS.Sub.isComplSub (G.mul67 _)
/-- 按定义，把sub3化为上确界 -/
theorem mul142 (f:M.toSMS.saEnd) (i:ℤ):(G.oneLeRk i).sub3 f = ⨆ l ≥ i, intgGtNorm (f*G.π l) := by
  rw [iciE, mul451]
  rfl
/-- 按定义，把sub3化为上确界 -/
theorem mul339 (f:M.toSMS.saEnd) (i:ℤ):(G.valStrictBd2 i).sub3 f = ⨆ l < i, intgGtNorm (f*G.π l) := by
  rw [iioE, mul451]
  rfl
/-- 用G.oneLeRk刻画量化式 -/
theorem stabIff2 (S:M.Sub Unit):(∀ i, Stab (G.π i) S) ↔ ∀ i, S = S ⊓ G.oneLeRk i ⊔ S ⊓ G.valStrictBd2 i := by
  have cut: ∀ i, Stab (G.degMinpoly (Set.Ici i)) S ↔ S = S ⊓ G.oneLeRk i ⊔ S ⊓ G.valStrictBd2 i := fun i => by
    rw [iciE, iioE, ← Set.compl_Ici, ← subE163]
    exact SMS.subIff10 (G.mul67 _) S
  simp only [← cut]
  exact ⟨fun h i => G.stabA h _, fun h i => G.ici2 i ▸ (h i).midFldGt (h (i+1))⟩
/-- 用差定义evalEqZero8 -/
def evalEqZero8:SASupp2 M where
  π i := G.π (-i-1)
  idem _ := G.idem _
  suppE i j h := G.suppE _ _ (by omega)
  total := top_le_iff.1 (G.total.ge.trans (iSup_le fun i => le_iSup_of_le (-i-1) (by simp)))
  sq := by
    have inj:Function.Injective fun i:ℤ => -i-1 := fun i j (h: -i-1 = -j-1) => by omega
    simpa [Function.comp_def] using (G.summGtPow4 1).comp_injective inj
/-- 核对oneLeRk与valStrictBd2相等 -/
theorem leSupEq (i:ℤ):G.evalEqZero8.oneLeRk i = G.valStrictBd2 (-i) :=
  le_antisymm (iSup₂_le fun l hl => G.leSupLeLe2 (by omega))
    (iSup₂_le fun l hl => le_iSup₂_of_le (-l-1) (by omega) (by simp [evalEqZero8]))
/-- 逐项时用和式控制秩 -/
theorem indicatorBd2 (s:Set ℤ):FMS.rank (intgGtNorm (G.degMinpoly s)) ≤ ∑' l, s.indicator (fun l => FMS.rank (intgGtNorm (G.π l))) l := by
  have val: ∀ l, val (⨆ _:l ∈ s, intgGtNorm (G.π l)) = s.indicator (fun l => FMS.rank (intgGtNorm (G.π l))) l := fun l => by
    by_cases h:l ∈ s <;> simp [h, FMS.subCardEq, FMS.rank_bot]
  rw [framePre3, ← FMS.subCardEq, ← tsum_congr val]
  exact CRL.sumBd49 ((G.summGt2.indicator s).congr fun l => (val l).symm)
/-- 分类证极限为零 -/
theorem tendstoGtTop44:Tendsto (fun n:ℕ => (n:ℝ)*FMS.rank (G.oneLeRk n)) atTop (𝓝 0) := by
  let c := fun l => FMS.rank (intgGtNorm (G.π l))
  have lim:Tendsto (fun n:ℕ => ∑' l, n*(Set.Ici (n:ℤ)).indicator c l) atTop (𝓝 (∑' _:ℤ, (0:ℝ))) := by
    refine tendsto_tsum_of_dominated_convergence G.sq (fun l => tendsto_const_nhds.congr' ?_)
      (.of_forall fun n l => ?_)
    · filter_upwards [eventually_gt_atTop l.toNat] with n hn
      rw [Set.indicator_of_notMem (by simp only [Set.mem_Ici]; omega), mul_zero]
    · by_cases h:l ∈ Set.Ici (n:ℤ)
      · rw [Set.indicator_of_mem h, Real.norm_of_nonneg (mul_nonneg n.cast_nonneg (FMS.valNonneg5 _))]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast h.trans (Int.le_self_sq l)) (FMS.valNonneg5 _)
      · rw [Set.indicator_of_notMem h, mul_zero, norm_zero]
        exact mul_nonneg (sq_nonneg _) (FMS.valNonneg5 _)
  rw [tsum_zero] at lim
  refine squeeze_zero (fun n => mul_nonneg n.cast_nonneg (FMS.valNonneg5 _)) (fun n => ?_) lim
  rw [tsum_mul_left, iciE]
  exact mul_le_mul_of_nonneg_left (G.indicatorBd2 _) n.cast_nonneg
/-- 推出⨆ i,G.oneLeRk i=⊤ -/
theorem top18: ⨆ i, G.oneLeRk i = ⊤ :=
  top_le_iff.1 (G.total.ge.trans (iSup_mono fun _ => G.leSupLeLe le_rfl))
/-- 由单调性得⨅ i,G.oneLeRk i=⊥ -/
theorem bot15: ⨅ i, G.oneLeRk i = ⊥ := by
  refine CRL.aEqBot (ge_of_tendsto G.tendstoGtTop44 ((eventually_ge_atTop 1).mono fun n hn => ?_))
  exact (FMS.powSucc (iInf_le _ _)).trans (le_mul_of_one_le_left (FMS.valNonneg5 _) (by exact_mod_cast hn))
/-- 逐项证FMS.rank可积 -/
private theorem intOnGtIoi12:IntegrableOn (fun a:ℝ => a*FMS.rank (G.oneLeRk ⌈a-1/2⌉)) (Set.Ioi 0) := by
  refine intOnGtIoi2 (fun l => FMS.valNonneg5 (intgGtNorm (G.π l))) (G.summGtPow4 (1/2))
    (fun a b h => FMS.powSucc (G.antitone7 (Int.ceil_mono (by linarith)))) (fun _ => FMS.valNonneg5 _) fun a _ => ?_
  rw [iciE]
  refine (ENNReal.ofReal_le_ofReal (G.indicatorBd2 _)).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => Set.indicator_nonneg (fun _ _ => FMS.valNonneg5 _) _)
    (G.summGt2.indicator _)]
  refine tsum_congr fun l => ?_
  simp only [Set.indicator_apply, Set.mem_Ici, Set.mem_Iic, Int.ceil_le, sub_le_iff_le_add]
  split_ifs <;> simp
/-- 构造IsL2Fil所需见证 -/
theorem subGt16:IsL2Fil fun a:ℝ => G.oneLeRk ⌈a-1/2⌉ where
  anti a b h := G.antitone7 (Int.ceil_mono (by linarith))
  left a := by
    refine le_antisymm (le_iInf₂ fun b hb => G.antitone7 (Int.ceil_mono (by linarith [(Set.mem_Iio.1 hb).le]))) ?_
    obtain ⟨b, h₁, h₂⟩ := exists_between
      (show (⌈a-1/2⌉ : ℝ)-1/2 < a by linarith [Int.ceil_lt_add_one (a-1/2)])
    exact iInf₂_le_of_le b h₂ (G.antitone7 (Int.le_ceil_iff.2 (by linarith)))
  top := top_le_iff.1 (G.top18.ge.trans (iSup_le fun i => le_iSup_of_le (i+1/2) (by simp)))
  bot := le_bot_iff.1 ((le_iInf fun i => iInf_le_of_le ((i:ℤ)+1/2:ℝ) (by simp)).trans G.bot15.le)
  integrableOn_Ioi_mul_val := G.intOnGtIoi12
  integrableOn_Iio_mul_sub_val := by
    have rev:IntegrableOn (fun a:ℝ => -a*FMS.rank (G.evalEqZero8.oneLeRk ⌈-a-1/2⌉)) (Set.Iio 0) :=
      IntegrableOn.comp_neg_Iio (f := fun a:ℝ => a*FMS.rank (G.evalEqZero8.oneLeRk ⌈a-1/2⌉))
        (by rw [neg_zero]; exact G.evalEqZero8.intOnGtIoi12)
    have anti:Antitone fun a:ℝ => val (G.oneLeRk ⌈a-1/2⌉) := fun a b h =>
      FMS.powSucc (G.antitone7 (Int.ceil_mono (by linarith)))
    refine rev.mono' (measurable_id.mul (measurable_const.sub anti.measurable)).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Iio fun a ha => ?_)
    rw [FMS.matEqRange, FMS.subCardEq, sub_eq_of_eq_add' (FMS.add64 (G.isComplMap _)).symm, norm_mul,
      Real.norm_of_nonpos ha.le, Real.norm_of_nonneg (FMS.valNonneg5 _), leSupEq]
    refine mul_le_mul_of_nonneg_left (FMS.powSucc (G.monotone21 ?_)) (neg_nonneg.2 ha.le)
    rw [le_neg, Int.ceil_le]
    push_cast
    linarith [Int.ceil_lt_add_one (a-1/2)]
/-- 化简验证IsL2Fil -/
theorem subGt25:IsL2Fil fun a:ℝ => G.valStrictBd2 (-⌈a-1/2⌉) := by simpa only [leSupEq] using G.evalEqZero8.subGt16
/-- 取valA2为G.subGt16.toL2F -/
def valA2:M.F := G.subGt16.toL2F
/-- 取w'为G.subGt25.toL2F -/
def w':M.F := G.subGt25.toL2F
/-- 把阶梯值化为G.oneLeRk -/
theorem valEqSub (a:ℝ):G.valA2.step a = G.oneLeRk ⌈a-1/2⌉ := rfl
/-- 将阶梯值写作G.valStrictBd2值 -/
theorem stepEqSub (a:ℝ):G.w'.step a = G.valStrictBd2 (-⌈a-1/2⌉) := rfl
/-- 线性组合得L2F.IsOpp G.valA2 G.w' -/
theorem val9:L2F.IsOpp G.valA2 G.w' := by
  refine L2F.mat166 ((Set.countable_range fun i:ℤ => (i:ℝ)+1/2).dense_compl ℝ) fun a ha => ?_
  have ne:a-1/2 ≠ ⌈a-1/2⌉ := fun h => ha ⟨_, eq_add_of_sub_eq h |>.symm⟩
  have: ⌈-a-1/2⌉ = -⌈a-1/2⌉ := by
    rw [Int.ceil_eq_iff]
    push_cast
    constructor <;> linarith [(Int.le_ceil (a-1/2)).lt_of_ne ne, Int.ceil_lt_add_one (a-1/2)]
  rw [valEqSub, stepEqSub, this, neg_neg]
  exact G.isComplMap _
/-- 用量化式刻画L2F.PairingsAt -/
theorem sEqStep2 (S:M.Sub Unit):L2F.PairingsAt G.valA2 G.w' S ↔ ∀ i, Stab (G.π i) S := by
  rw [stabIff2]
  constructor
  · intro h i
    refine le_antisymm ((G.val9.sEqStep3 h (i+1/2)).trans_le ?_) (sup_le inf_le_left inf_le_left)
    rw [valEqSub, add_sub_cancel_right, Int.ceil_intCast]
    refine sup_le_sup_left (inf_le_inf_left S (iSup₂_le fun b hb => G.monotone21 ?_)) _
    rw [neg_le, Int.le_ceil_iff]
    push_cast
    linarith [Set.mem_Ioi.1 hb]
  · refine fun h => (G.val9.sEqStep2 S).2 fun a _ => ?_
    refine le_antisymm ((h ⌈a-1/2⌉).trans_le ?_) (sup_le inf_le_left inf_le_left)
    refine sup_le_sup_left (inf_le_inf_left S (G.monotone21 ?_)) _
    rw [le_neg, Int.ceil_le]
    push_cast
    linarith [Int.ceil_lt_add_one (a-1/2)]
/-- 推出G.oneLeRk i=⊥ -/
theorem lam5.bot30 {G:SASupp2 M} {n:ℕ} (h:G.lam5 n) {i:ℤ} (hi:n ≤ i):G.oneLeRk i = ⊥ :=
  le_bot_iff.1 (iSup₂_le fun l hl => (botIff.2 (h l (.inr (hi.trans hl)))).le)
/-- 推出G.valStrictBd2 i=⊥ -/
theorem lam5.bot37 {G:SASupp2 M} {n:ℕ} (h:G.lam5 n) {i:ℤ} (hi:i ≤ -n):G.valStrictBd2 i = ⊥ :=
  le_bot_iff.1 (iSup₂_le fun l hl => (botIff.2 (h l (.inl (hl.trans_le hi)))).le)
/-- 改写得G.oneLeRk i=⊤ -/
theorem lam5.topE65 {G:SASupp2 M} {n:ℕ} (h:G.lam5 n) {i:ℤ} (hi:i ≤ -n):G.oneLeRk i = ⊤ := by
  rw [← (G.isComplMap i).sup_eq_top, h.bot37 hi, sup_bot_eq]
/-- 用iff_of_eq推出IntStep -/
theorem lam5.mulGeVal {G:SASupp2 M} {n:ℕ} (h:G.lam5 n) (m:ℕ):IntStep (((2*m:ℕ):ℝ≥0) • G.valA2) (2*m*n) := by
  rcases m.eq_zero_or_pos with rfl | hm
  · simpa using IntStep.aevalIff
  have pos:(0:ℝ) < 2*m := by positivity
  have step: ∀ a, (((2*m:ℕ):ℝ≥0) • G.valA2).step a = G.oneLeRk ⌈a/(2*m)-1/2⌉ := fun a => by
    rw [L2F.stepBd (by positivity), valEqSub]
    simp
  have ceil: ∀ (a:ℝ) (k:ℤ), ⌈a/(2*m)-1/2⌉ ≤ k ↔ a ≤ (2*m*k+m:ℤ) := fun a k => by
    rw [Int.ceil_le, sub_le_iff_le_add, div_le_iff₀ pos]
    exact iff_of_eq (by push_cast; ring_nf)
  simp only [IntStep, step]
  refine ⟨fun a => congrArg G.oneLeRk (eq_of_forall_ge_iff fun k => ?_), h.topE65 ?_, h.bot30 ?_⟩
  · rw [ceil, ceil, ← Int.ceil_le, Int.cast_le]
  · rw [ceil]
    push_cast
    linarith
  · rw [← Int.sub_one_lt_iff, ← not_le, ceil, not_le]
    push_cast
    linarith
section Chain
variable {A:Type*} [Ring A] {e:ℤ → A} (mul: ∀ i j, e i*e j = e (max i j))
include mul
/-- 分类证核对积与分段式相等 -/
private theorem add601 (i l:ℤ):e i*(e l-e (l+1)) = if i ≤ l then e l-e (l+1) else 0 := by
  rw [mul_sub, mul, mul]
  split_ifs with hl
  · rw [max_eq_right hl, max_eq_right (by omega)]
  · rw [max_eq_left (by omega), max_eq_left (by omega), sub_self]
/-- 分类证核对积与分段式相等 -/
private theorem add363 (i j:ℤ) :
    (e i-e (i+1))*(e j-e (j+1)) = if i = j then e j-e (j+1) else 0 := by
  rw [sub_mul, add601 mul, add601 mul]
  split_ifs <;> first | omega | simp
/-- 化简得(e i-e (i+1))*e (i+1)=0 -/
private theorem addEqZero12 (i:ℤ):(e i-e (i+1))*e (i+1) = 0 := by simp [sub_mul, mul]
end Chain
/-- 使乘e i的积与e (max i j)相等 -/
private theorem evalEqTotalDeg {A C:ℤ → M.Sub Unit} (hA:Antitone A) (hC:Monotone C)
    (h: ∀ i, IsCompl (A i) (C i)): ∃ e:ℤ → M.toSMS.saEnd, (∀ i j, e i*e j = e (max i j)) ∧
      (∀ i, intgGtNorm (e i) = A i) ∧ ∀ i, intgGtNorm (1-e i) = C i := by
  choose e idem idemImC imC using fun i => SMS.mulEqSub (h i)
  refine ⟨e, fun i j => ?_, idemImC, imC⟩
  rcases le_total i j with hij | hij
  · rw [max_eq_right hij]
    exact (mulIff (idem i)).1 ((idemImC j).trans_le ((hA hij).trans (idemImC i).ge))
  · have := (mulIff (IsIdempotentElem.one_sub (idem i))).1 ((imC j).trans_le ((hC hij).trans (imC i).ge))
    rw [sub_mul, one_mul, sub_eq_self, mul_sub, mul_one, sub_eq_zero] at this
    rw [max_eq_left hij, ← this]
/-- 归纳时用上确界控制intgGtNorm -/
private theorem addBd446 {e:ℤ → M.toSMS.saEnd} (small:Tendsto (fun k => FMS.rank (intgGtNorm (e k))) atTop (𝓝 0))
    (i:ℤ):intgGtNorm (e i) ≤ ⨆ l ≥ i, intgGtNorm (e l-e (l+1)) := by
  refine FMS.aLeB4 small ((eventually_ge_atTop i).mono fun k hk => ?_)
  induction k, hk using Int.leInduction with
  | base => exact le_sup_right
  | succ k hk ih =>
    refine ih.trans (sup_le le_sup_left ?_)
    have := addBd309 (e k-e (k+1)) (e (k+1))
    rw [sub_add_cancel] at this
    exact this.trans (sup_le_sup_right (le_iSup₂ (f := fun l (_:l ≥ i) => intgGtNorm (e l-e (l+1))) k hk) _)
/-- 使G.oneLeRk i与A i相等 -/
theorem exImIdem {A C:ℤ → M.Sub Unit} (hA:Antitone A) (hC:Monotone C) (h: ∀ i, IsCompl (A i) (C i))
    (top: ⨆ i, A i = ⊤) (bot: ⨅ i, A i = ⊥)
    (sq:Summable fun i:ℤ => (i:ℝ)^2*(FMS.rank (A i)-FMS.rank (A (i+1)))) :
    ∃ G:SASupp2 M, (∀ i, G.oneLeRk i = A i) ∧ ∀ i, G.valStrictBd2 i = C i := by
  obtain ⟨e, mul, idemImC, imC⟩ := evalEqTotalDeg hA hC h
  have idem: ∀ i, e i*e i = e i := fun i => by rw [mul, max_self]
  have hAdd12 := fun i => (add363 mul i i).trans (ite_eq_left rfl)
  have hAdd348: ∀ i, FMS.rank (intgGtNorm (e i-e (i+1))) = FMS.rank (A i)-FMS.rank (A (i+1)) := fun i => by
    have := FMS.add145 (hAdd12 i) (idem (i+1)) (addEqZero12 mul i)
      ((add601 mul _ _).trans (ite_eq_right (by omega)))
    rw [sub_add_cancel] at this
    rw [← idemImC i, ← idemImC (i+1)]
    exact eq_sub_of_add_eq this.symm
  have le: ∀ i, A i ≤ ⨆ l ≥ i, intgGtNorm (e l-e (l+1)) := fun i => (idemImC i).ge.trans <| addBd446
    (by simpa only [bot, FMS.subCardEq, FMS.rank_bot, idemImC] using CRL.tendstoGtTop6 hA) i
  let G:SASupp2 M := ⟨fun i => e i-e (i+1), hAdd12, fun i j hij => (add363 mul i j).trans (ite_eq_right hij),
    top_le_iff.1 (top.ge.trans (iSup_le fun i => (le i).trans (iSup₂_le fun l _ => le_iSup_of_le l le_rfl))),
    by simpa only [hAdd348] using sq⟩
  have ge: ∀ i, G.oneLeRk i = A i := fun i => le_antisymm (iSup₂_le fun l hl =>
    ((mulIff (idem i)).2 ((add601 mul i l).trans (ite_eq_left hl))).trans (idemImC i).le) (le i)
  refine ⟨G, ge, fun i => FMS.aEqB4 (iSup₂_le fun l hl => ?_) ?_⟩
  · refine ((mulIff (IsIdempotentElem.one_sub (idem i))).2 ?_).trans (imC i).le
    rw [sub_mul, one_mul, sub_eq_self]
    exact (add601 mul i l).trans (ite_eq_right hl.not_ge)
  · linarith [FMS.add64 (h i), FMS.add64 (ge i ▸ G.isComplMap i)]
end SASupp2
/-- 使G.oneLeRk i与阶梯值相等 -/
theorem exStepStab {n n':M.F} (h:L2F.IsOpp n n') {δ:ℝ} (hδ:0 < δ): ∃ G:SASupp2 M,
    (∀ i:ℤ, G.oneLeRk i = n.step (i*δ)) ∧ (∀ i:ℤ, n.rankMes {i*δ} = 0 → G.valStrictBd2 i = n'.step (-(i*δ))) ∧
      ∀ S, L2F.PairingsAt n n' S → ∀ i, Stab (G.π i) S := by
  have mono:Monotone fun i:ℤ => (i:ℝ)*δ := fun i j hij =>
    mul_le_mul_of_nonneg_right (Int.cast_le.2 hij) hδ.le
  obtain ⟨G, ge, lt⟩ := SASupp2.exImIdem (A := fun i => n.step (i*δ))
    (C := fun i => ⨆ b ∈ Set.Ioi (-(i*δ)), n'.step b) (n.anti.comp_monotone mono)
    (fun i j hij => biSup_mono fun b hb => (neg_le_neg (mono hij)).trans_lt hb) (fun i => h.isComplIoi _)
    (top_le_iff.1 (n.top.ge.trans (iSup_le fun a => le_iSup_of_le ⌊a/δ⌋
      (n.anti ((le_div_iff₀ hδ).1 (Int.floor_le _))))))
    (le_bot_iff.1 ((le_iInf fun a => iInf_le_of_le ⌈a/δ⌉
      (n.anti ((div_le_iff₀ hδ).1 (Int.le_ceil _)))).trans n.bot.le))
    (n.summGtStep hδ)
  refine ⟨G, ge, fun i hi => FMS.aEqB4 ?_ ?_, fun S hS => (G.stabIff2 S).2 fun i => ?_⟩
  · exact (lt i).trans_le (iSup₂_le fun b hb => n'.anti (le_of_lt hb))
  · linarith [FMS.add64 (h.isComplMap hi), FMS.add64 (ge i ▸ G.isComplMap i)]
  · rw [ge, lt]
    exact h.sEqStep3 hS _
end APF.ResGeo
end
end

/- P.M51964 -/
section
open Polynomial
open scoped BigOperators Kronecker
noncomputable section
namespace APF
namespace BinFm
namespace KronWordThry
variable {A:Type} [CommRing A] {μ ι κ:Type}
/-- 按条件分段定义finInf -/
def finInf (A:Type) [CommRing A] (e e' n:ℕ):Matrix (Fin n) (Fin e × Fin e') A := fun r q =>
  if (r:ℕ) = q.1+q.2 then 1 else 0
/-- 化简证核对finInf与t相等 -/
theorem finInfEqAdd {e e' n:ℕ} (t:Matrix μ (Fin n) A) (m:μ) (i:Fin e) (j:Fin e')
    (h:(i:ℕ)+j < n):(t*finInf A e e' n) m (i, j) = t m ⟨i+j, h⟩ := by
  rw [Matrix.mul_apply, Finset.sum_eq_single ⟨i+j, h⟩ (fun r _ hr => ?_) (by simp)]
  · simp [finInf]
  · rw [finInf, ite_eq_right fun h' => hr (Fin.ext h'), mul_zero]
/-- 逐项证核对finInf与系数相等 -/
theorem finInfEqCoeff {e e' n:ℕ} (t:Matrix (Fin e) ι A) (t':Matrix (Fin e') κ A) (r:Fin n) (i:ι)
    (j:κ) {f f':A[X]} (hf:f.degree < e) (hf':f'.degree < e') (ht: ∀ a, t a i = f.coeff a)
    (ht': ∀ b, t' b j = f'.coeff b):(finInf A e e' n*t ⊗ₖ t') r (i, j) = (f*f').coeff r := by
  conv_rhs => rw [← ValNat.coeffEqF2 hf, ← ValNat.coeffEqF2 hf', Finset.sum_mul_sum]
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, finsetSum_coeff, Matrix.kroneckerMap_apply, ht, ht']
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [mul_mul_mul_comm, ← C_mul, ← pow_add, coeff_C_mul_X_pow, finInf]
  simp
/-- 由finInfEqCoeff推得finInf2 -/
theorem finInf2 {q q':A[X]} {d d' e e':ℕ} (hq:q.natDegree+d < e) (hq':q'.natDegree+d' < e')
    (n:ℕ):finInf A e e' n*polyMat q (d+1) e ⊗ₖ polyMat q' (d'+1) e' =
      polyMat (q*q') (d+d'+1) n*finInf A (d+1) (d'+1) (d+d'+1) := by
  have deg {q:A[X]} {d e:ℕ} (hq:q.natDegree+d < e) (i:Fin (d+1)) :
      degree (q*X^(i:ℕ)) < (e:WithBot ℕ) :=
    (ValNat.degLtAdd (q := q) le_rfl (ValNat.degLtE3 i)).trans_le (Nat.cast_le.2 (by omega))
  ext r ⟨i, j⟩
  rw [finInfEqCoeff _ _ r i j (deg hq i) (deg hq' j) (fun _ => rfl) fun _ => rfl,
    finInfEqAdd _ _ i j (by omega), polyMat, mul_mul_mul_comm, pow_add]
/-- 由finInfEqCoeff推得finInfEqMat -/
theorem finInfEqMat (g:Matrix (Fin 2) (Fin 2) A) (d d':ℕ) :
    finInf A (d+1) (d'+1) (d+d'+1)*symMat g (d+1) ⊗ₖ symMat g (d'+1) =
      symMat g (d+d'+1)*finInf A (d+1) (d'+1) (d+d'+1) := by
  ext r ⟨i, j⟩
  rw [finInfEqCoeff _ _ r i j (ValNat.matLtE g i) (ValNat.matLtE g j) (fun _ => rfl) fun _ => rfl,
    finInfEqAdd _ _ i j (by omega), symMat, mul_mul_mul_comm, ← pow_add, ← pow_add,
    show d+1-1-i+(d'+1-1-j) = d+d'+1-1-(i+j) by omega]
/-- 用幂律证monomialRow保持乘法 -/
theorem finInfEqSel (p:A × A) (d d':ℕ) :
    monomialRow p (d+d'+1)*finInf A (d+1) (d'+1) (d+d'+1) =
      selA A (fun _:Unit => ((), ()))*monomialRow p (d+1) ⊗ₖ monomialRow p (d'+1) := by
  ext u ⟨i, j⟩
  rw [finInfEqAdd _ _ i j (by omega), Matrix.mul_apply, Fintype.sum_subsingleton _ ((), ()),
    Matrix.kroneckerMap_apply, monomialRow, monomialRow, monomialRow, mul_mul_mul_comm, ← pow_add, ← pow_add,
    show d+1-1-i+(d'+1-1-j) = d+d'+1-1-(i+j) by omega]
  simp [selA]
end KronWordThry
end BinFm
end APF
end
end

/- P.M53909 -/
section
open Polynomial
open scoped NNReal BigOperators
noncomputable section
namespace APF
open RMA
namespace BinFm
namespace SubSatTh
open SMS SMS.Sub
variable {K:Type} [Field K] {M:FMS.{0} K}
section Cells
variable {c:TSmul M} {π:ℤ → M.toSMS.saEnd}
/-- 用阶梯值控制Sub.sub3 -/
theorem subLeStep (evalNe: ∀ m, Sub.sub3 (π m) ⊤ = c.z.step m ⊓ c.z'.step (-m)) (n:ℕ) (m:ℤ) :
    Sub.sub3 (π m) ⊤ ≤ ((n:ℝ≥0) • c.z).step (n*m) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [L2F.stepEqBot]
  · rw [evalNe, L2F.stepBd (Nat.cast_ne_zero.2 hn), NNReal.coe_natCast, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 hn)]
    exact inf_le_left
/-- 分情形证sub3为底元 -/
theorem stepEqBot12 (suppE: ∀ m m', m ≠ m' → π m*π m' = 0)
    (steps: ∀ m:ℤ, c.z.step m = ⨆ i ≥ m, Sub.sub3 (π i) ⊤) (n:ℕ) {m:ℤ} {b:ℝ} (hb:n*m < b) :
    (((n:ℝ≥0) • c.z).step b).sub3 (π m) = ⊥ := by
  rcases eq_or_ne n 0 with rfl | hn
  · rw [Nat.cast_zero, RMA.zero_smul', L2F.const2, L2F.constEqBot3 (by simpa using hb), Sub.subEqBot5]
  · have lt:m < ⌈b/n⌉ := Int.lt_ceil.2 ((lt_div_iff₀' (Nat.cast_pos.2 hn.bot_lt)).2 hb)
    rw [L2F.stepBd (Nat.cast_ne_zero.2 hn), NNReal.coe_natCast, c.int.1, steps, FMS.subE11]
    refine iSup_eq_bot.2 fun i => ?_
    rw [FMS.subE11]
    exact iSup_eq_bot.2 fun hi => by rw [← mul15, suppE m i (lt.trans_le hi).ne, botE]
/-- 分情形时用y.step (a+b)控制交 -/
theorem stepBd26 (suppE: ∀ m m', m ≠ m' → π m*π m' = 0)
    (total: ∑ m ∈ Finset.Icc (-(c.R:ℤ)) c.R, π m = 1)
    (steps: ∀ m:ℤ, c.z.step m = ⨆ i ≥ m, Sub.sub3 (π i) ⊤) {x y:M.F} {n:ℕ}
    (h: ∀ (m:ℤ) a, (x.step a).sub3 (π m) ≤ y.step (a+n*m)) (a b:ℝ) :
    x.step a ⊓ ((n:ℝ≥0) • c.z).step b ≤ y.step (a+b) := by
  rw [← aId4 (x.step a ⊓ _), ← total]
  refine sumLeB fun m _ => ?_
  rcases le_or_gt b (n*m) with hb | hb
  · exact (monotoneLLe _ inf_le_left).trans ((h m a).trans (y.anti (add_le_add_right hb a)))
  · exact (monotoneLLe _ inf_le_right).trans ((stepEqBot12 suppE steps n hb).trans_le bot_le)
/-- 用阶梯值控制sub3 -/
theorem natAbsLeStep (evalNe: ∀ m, Sub.sub3 (π m) ⊤ = c.z.step m ⊓ c.z'.step (-m)) {x:M.F}
    (keep: ∀ a m, (x.step a).sub3 (π m) ≤ x.step a) (n:ℕ) (m:ℤ) (a:ℝ) :
    ((x.shift (n*m:ℤ)).step a).sub3 (π m) ≤ (APF.RMA.box x ((n:ℝ≥0) • c.z)).step a := by
  have box := L2F.stepBd3 x ((n:ℝ≥0) • c.z) (a-n*m) (n*m)
  rw [sub_add_cancel] at box
  rw [L2F.natAbsEqStep, Int.cast_mul, Int.cast_natCast]
  exact (le_inf (keep _ m) ((monotoneLLe _ le_top).trans (subLeStep evalNe n m))).trans box
end Cells
end SubSatTh
end BinFm
end APF
end
end
