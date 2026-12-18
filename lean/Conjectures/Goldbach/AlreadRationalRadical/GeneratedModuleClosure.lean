import Conjectures.Goldbach.AlreadRationalRadical.CompleteModuleSystems
import Conjectures.Goldbach.AlreadRationalRadical.IntegratedPairings

/-! 通过秩距离描述生成子系统的闭包，检验滤过运算是否保留截面的成员关系。
Project 11, Apache 2.0. Adapted for 4.36. Alpöge, anonymous collaborator and Claude. Readable edition by Andrew V. Sutherland. -/
/-- 保留投影的依赖参数类型。 -/
private abbrev projectionType9 {T:Sort*} (_:T) := T

/- P.M96269 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
universe u
namespace FMS
variable {R:Type} [CommRing R] (M:FMS.{u} R)
/-- 取Sub为M.toSMS.Sub ι -/
abbrev Sub (ι:Type) := M.toSMS.Sub ι
variable {M} {ι κ:Type} [Fintype ι] [Fintype κ]
/-- 取rank为(M.rel A⊥).toReal -/
def rank (A:M.Sub ι):ℝ := (M.rel A ⊥).toReal
/-- 选取b使IsLUB s b -/
theorem exIsLUB3 (s:Set (M.Sub ι)): ∃ b, IsLUB s b := RelEdist.exIsLUB s
/-- 选取b使IsGLB s b -/
theorem exIsGLB3 (s:Set (M.Sub ι)): ∃ b, IsGLB s b := RelEdist.exIsGLB s
/-- 子模系中rank保持加法 -/
theorem rankinf (A B:M.Sub ι):rank (A ⊔ B)+rank (A ⊓ B) = rank A+rank B := RelEdist.add263 A B
/-- 子模系中秩严格单调 -/
theorem strictrank:StrictMono (rank:M.Sub ι → ℝ) := RelEdist.strictMonoSub2
/-- 选取b控制a n -/
theorem tendstoBd6 (a:ℕ → M.Sub ι) (h:Monotone a) (_:BddAbove (Set.range fun n => rank (a n))) :
    ∃ b, (∀ n, a n ≤ b) ∧ Tendsto (fun n => rank (a n)) atTop (𝓝 (rank b)) := RelEdist.tendstoBd10 a h
/-- 选取b控制b -/
theorem tendstoBd4 (a:ℕ → M.Sub ι) (h:Antitone a) (_:BddBelow (Set.range fun n => rank (a n))) :
    ∃ b, (∀ n, b ≤ a n) ∧ Tendsto (fun n => rank (a n)) atTop (𝓝 (rank b)) := RelEdist.tendstoBd11 a h
/-- 改写证秩为零 -/
theorem rank_bot:rank (⊥ : M.Sub ι) = 0 := by rw [rank, M.rel_eq_zero_of_le le_rfl]; rfl
/-- 为M.Sub ι给出CRL -/
instance:CRL (M.Sub ι) where
  __ := (inferInstance:Lattice (M.toSMS.Sub ι))
  __ := (inferInstance:BoundedOrder (M.toSMS.Sub ι))
  sSup s := (exIsLUB3 s).choose
  sInf s := (exIsGLB3 s).choose
  isLUB_sSup s := (exIsLUB3 s).choose_spec
  isGLB_sInf s := (exIsGLB3 s).choose_spec
  val := rank
  val_sup_add_val_inf := rankinf
  strict := strictrank
  up := tendstoBd6
  down := tendstoBd4
  val_bot := rank_bot
/-- 按定义得val A=rank A -/
theorem subCardEq (A:M.Sub ι):val A = rank A := rfl
/-- 取值为rank (⊤:M.Sub Unit) -/
def mass (M:FMS.{u} R):ℝ := rank (⊤ : M.Sub Unit)
/-- 将rank的顶元值化为card -/
theorem rankmass:rank (⊤ : M.Sub ι) = Fintype.card ι*M.mass := by
  rw [rank, RelEdist.relEqCard4, ENNReal.toReal_mul, ENNReal.toReal_natCast, mass, rank]
/-- 将rank化为和 -/
theorem rankMapKer (t:Matrix κ ι R) (A:M.Sub ι):rank A = rank (A.map t)+rank (A ⊓ SMS.Sub.comap t ⊥) :=
  RelEdist.add220 (RelEdist.rel6 _ t A ⊥)
/-- 将rank值化为rank A+rank B -/
theorem rank_directSum (A:M.Sub ι) (B:M.Sub κ):rank (A.directSum B:M.Sub (ι ⊕ κ)) = rank A+rank B := by
  rw [rank, RelEdist.rel43, ENNReal.toReal_add (RelEdist.relNe _ _) (RelEdist.relNe _ _), rank, rank]
/-- 取F为L2F (M.Sub Unit) -/
abbrev F (M:FMS.{u} R) := L2F (M.Sub Unit)
/-- 子模系中有M.rel A B≠∞ -/
theorem relNe (A B:M.Sub ι):M.rel A B ≠ ∞ := RelEdist.relNe A B
/-- 把M.rel A B化为实数嵌入 -/
theorem relEqReal2 (A B:M.Sub ι):M.rel A B = ENNReal.ofReal (RLat.rel A B) := by
  have h:RLat.rel A B = (M.rel A B).toReal := sub_eq_of_eq_add (RelEdist.rel41 A B)
  rw [h, ENNReal.ofReal_toReal (relNe A B)]
/-- 推出(M.rel A B).toReal=RLat.rel A B -/
theorem rel4 (A B:M.Sub ι):(M.rel A B).toReal = RLat.rel A B := by
  rw [relEqReal2, ENNReal.toReal_ofReal (RLat.relNonneg A B)]
/-- 将totalRank值化为M.mass -/
theorem matEqRange:APF.totalRank (M.Sub Unit) = M.mass := rfl
/-- 将APF.totalRank化为积 -/
theorem subEqCard3:APF.totalRank (M.Sub ι) = Fintype.card ι*M.mass := rankmass
/-- 按定义，将rank展开为求和 -/
theorem smsEqSum {J:Type} [Fintype J] (A:J → M.Sub ι):rank (SMS.Sub.pi A:M.Sub (ι × J)) = ∑ j, rank (A j) := by
  rw [rank, ← SMS.Sub.subEqBot10, M.rel12, ENNReal.toReal_sum fun _ _ => relNe _ _]
  rfl
/-- 将rank化为积 -/
theorem subEqCard2 (U:M.Sub Unit):rank (U.pow ι:M.Sub ι) = Fintype.card ι*rank U := by
  rw [rank, ← SMS.Sub.subEqBot8, RelEdist.relEqCard3, ENNReal.toReal_mul, ENNReal.toReal_natCast, rank]
/-- 比较rank第1参数的影响 -/
theorem subBd3 (t:Matrix κ ι R) (A:M.Sub ι):rank (A.map t:M.Sub κ) ≤ rank A :=
  (le_add_of_nonneg_right ENNReal.toReal_nonneg).trans (rankMapKer t A).ge
/-- 将rank化为和 -/
theorem sub6 (f:M.toSMS.saEnd) (A:M.Sub ι) :
    rank A = rank (A.sub3 f:M.Sub ι)+rank (A ⊓ SMS.Sub.sub18 f ⊥) :=
  RelEdist.add220 (RelEdist.rel24 _ f A ⊥)
/-- 化简比较RLat.rkDist的取值 -/
theorem subBd7 (t:Matrix κ ι R) (A B:M.Sub ι):RLat.rkDist (A.map t:M.Sub κ) (B.map t) ≤ RLat.rkDist A B := by
  simp only [RLat.rel2, ← rel4]
  gcongr
  exacts [relNe _ _, M.relBd5 t A B, relNe _ _, M.relBd5 t B A]
/-- 化简比较RLat.rkDist的取值 -/
theorem comapSmBd (t:Matrix κ ι R) (A B:M.Sub κ) :
    RLat.rkDist (A.comap t:M.Sub ι) (B.comap t) ≤ RLat.rkDist A B := by
  simp only [RLat.rel2, ← rel4]
  gcongr
  exacts [relNe _ _, M.relBd8 t A B, relNe _ _, M.relBd8 t B A]
/-- 把映射化为上确界 -/
theorem smsEqSub {J:Sort*} (t:Matrix κ ι R) (A:J → M.Sub ι) :
    ((⨆ j, A j).map t:M.Sub κ) = ⨆ j, ((A j).map t:M.Sub κ) := (SMS.Sub.galConnectionSub2 t).l_iSup
/-- 把逆像化为下确界 -/
theorem comapInf {J:Sort*} (t:Matrix κ ι R) (A:J → M.Sub κ) :
    ((⨅ j, A j).comap t:M.Sub ι) = ⨅ j, ((A j).comap t:M.Sub ι) := (SMS.Sub.galConnectionSub2 t).u_iInf
/-- 改写得(⨆ j,A j).1=⨆ j,(A j).1 -/
theorem ofFinSupEqSupEq {J:Type} [Finite J] (A:J → M.Sub ι):(⨆ j, A j).1 = ⨆ j, (A j).1 := by
  have := Fintype.ofFinite J
  rw [← Finset.sup_univ_eq_iSup, ← Finset.sup_univ_eq_iSup, SMS.Sub.supId2L]
/-- 把上确界化为映射 -/
theorem sms2 (t:Matrix κ ι R) (U:ι → M.Sub Unit):(⨆ i, SMS.Sub.colImage (fun k => t k i) (U i):M.Sub κ) =
    (SMS.Sub.pi U).map (Matrix.of fun k (p:Unit × ι) => t k p.2) :=
  Subtype.ext ((ofFinSupEqSupEq _).trans (RelEdist.sms2 t U))
/-- 用基数控制差 -/
theorem subLeCard9 (S T:M.Sub Unit) (_:T ≤ S) :
    val (S.pow ι:M.Sub ι)-val (T.pow ι:M.Sub ι) ≤ Fintype.card ι*(val S-val T) := by
  simp only [subCardEq, subEqCard2, mul_sub, le_refl]
/-- 通过stepStepGt构造sub49 -/
def sub49 (ι:Type) [Fintype ι] (x:M.F):L2F (M.Sub ι) :=
  L2F.stepStepGt ⟨SMS.Sub.pow ι, fun _ _ => SMS.Sub.spanBd2⟩ (Fintype.card ι) subLeCard9 SMS.Sub.subEqTop3 SMS.Sub.subEqBot8 x
/-- 按定义，把阶梯值化为幂 -/
@[simp] theorem stepE9 (x:M.F) (a:ℝ):(sub49 ι x).step a = (x.step a).pow ι := rfl
/-- 将rank化为秩 -/
def SubAppH {M N:FMS.{u} R} (φ:M.toSMS.Hom N.toSMS):Prop :=
  ∀ ι [Fintype ι] (A:M.Sub ι), rank (M := N) (φ.app ι A) = rank A
namespace SubAppH
variable {M N P:FMS.{u} R} {φ:M.toSMS.Hom N.toSMS} (h:SubAppH φ)
/-- 推出SubAppH (SMS.Hom.idA M.toSMS) -/
theorem idA (M:FMS.{u} R):SubAppH (SMS.Hom.idA M.toSMS) := fun _ _ _ => rfl
include h
/-- 推出SubAppH (ψ.comp φ) -/
theorem comp {ψ:N.toSMS.Hom P.toSMS} (h':SubAppH ψ):SubAppH (ψ.comp φ) := fun ι _ A => (h' ι _).trans (h ι A)
/-- 化简证作用保持rel -/
theorem relA7 (A B:M.Sub ι):RLat.rel (L := N.Sub ι) (φ.app ι A) (φ.app ι B) = RLat.rel A B := by
  simp only [RLat.rel, subCardEq, ← φ.appE, h ι]
/-- 将rel值化为M.rel A B -/
theorem rel (A B:M.Sub ι):N.rel (φ.app ι A) (φ.app ι B) = M.rel A B := by
  rw [relEqReal2, relEqReal2, h.relA7]
/-- 改写证作用保持rkDist -/
theorem inrLeCard (A B:M.Sub ι):RLat.rkDist (L := N.Sub ι) (φ.app ι A) (φ.app ι B) = RLat.rkDist A B := by
  rw [RLat.rel2, RLat.rel2, h.relA7, h.relA7]
/-- 用A≤B刻画φ.app -/
theorem valIffComap {A B:M.Sub ι}:φ.app ι A ≤ φ.app ι B ↔ A ≤ B :=
  ⟨fun l => RLat.aLeB ((h.relA7 A B).symm.trans (RLat.relEqZero l)).le, φ.mono⟩
/-- 双向比较证φ.app ι为单射 -/
theorem injMap:Function.Injective (φ.app ι) := fun _ _ e => le_antisymm (h.valIffComap.1 e.le) (h.valIffComap.1 e.ge)
/-- 改写得N.mass=M.mass -/
theorem eNNRealLeMetric:N.mass = M.mass := by rw [FMS.mass, ← φ.appEqTop, h, FMS.mass]
/-- 将φ.app化为上确界 -/
theorem appE7 {J:Sort*} (A:J → M.Sub ι) :
    φ.app ι (⨆ j, A j) = (⨆ j, φ.app ι (A j):N.Sub ι) :=
  RelEdist.iSupLeClassEq (L := M.Sub ι) (L' := N.Sub ι) (φ.app ι) (h ι) A
/-- 将φ.app化为下确界 -/
theorem app17 {J:Sort*} (A:J → M.Sub ι) :
    φ.app ι (⨅ j, A j) = (⨅ j, φ.app ι (A j):N.Sub ι) :=
  RelEdist.leInfClassEq (L := M.Sub ι) (L' := N.Sub ι) (φ.app ι) (h ι) A
end SubAppH
/-- 改写得SubAppH φ -/
theorem coneSub {M N:FMS.{u} R} {φ:M.toSMS.Hom N.toSMS}
    (h: ∀ ι [Fintype ι] A B, N.rel (φ.app ι A) (φ.app ι B) = M.rel A B):SubAppH φ := fun ι _ A => by
  rw [rank, ← φ.appEqBot, h, rank]
/-- 由L2F.mapRank构造mapF -/
def mapF {M N:FMS.{u} R} (φ:M.toSMS.Hom N.toSMS) (h: ∀ A:M.Sub Unit, rank (M := N) (φ.app Unit A) = rank A)
    (x:M.F):N.F :=
  L2F.mapRank (⟨φ.app Unit, OrderHomClass.mono (φ.app Unit)⟩:M.Sub Unit →o N.Sub Unit) h (φ.app Unit).map_top' x
end FMS
end APF
end
end

/- P.M97898 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
universe u
/-- 底元秩为零的完备秩格。 -/
structure CRL.UFProd {I:Type} (𝒰:Ultrafilter I) (L:I → Type u) [∀ i, CRL (L i)] (N:Type u) [CRL N] where
  cls:LatticeHom (∀ i, L i) N
  surj:Function.Surjective cls
  hClsEqTendstoGt: ∀ a, val (cls a) = ultralimit 𝒰 fun i => val (a i)
  bdd: ∃ C, ∀ᶠ i in (𝒰:Filter I), totalRank (L i) ≤ C
namespace CRL.UFProd
variable {I:Type} {𝒰:Ultrafilter I} {L:I → Type u} [∀ i, CRL (L i)] {N:Type u} [CRL N]
  (U:CRL.UFProd 𝒰 L N)
/-- 构造tendstoGtTop8的见证 -/
theorem tendstoGtTop8 (a: ∀ i, L i):Tendsto (fun i => val (a i)) 𝒰 (𝓝 (val (U.cls a))) :=
  let ⟨_, hC⟩ := U.bdd
  U.hClsEqTendstoGt a ▸ LatInfComm.tendstoGt25 hC a
/-- 由rel推得tendstoGtRel -/
theorem tendstoGtRel (a b: ∀ i, L i) :
    Tendsto (fun i => RLat.rel (a i) (b i)) 𝒰 (𝓝 (RLat.rel (U.cls a) (U.cls b))) := by
  rw [RLat.rel, ← InfHomClass.map_inf]
  exact (U.tendstoGtTop8 a).sub (U.tendstoGtTop8 (a ⊓ b))
/-- 由rel2推得tendstoGtStep2 -/
theorem tendstoGtStep2 (a b: ∀ i, L i) :
    Tendsto (fun i => RLat.rkDist (a i) (b i)) 𝒰 (𝓝 (RLat.rkDist (U.cls a) (U.cls b))) := by
  simpa only [RLat.rel2] using (U.tendstoGtRel a b).add (U.tendstoGtRel b a)
/-- 用Tendsto刻画U.cls a≤U.cls b -/
theorem clsIffTendsto {a b: ∀ i, L i} :
    U.cls a ≤ U.cls b ↔ Tendsto (fun i => RLat.rel (a i) (b i)) 𝒰 (𝓝 0) :=
  ⟨fun h => RLat.relEqZero h ▸ U.tendstoGtRel a b,
    fun h => RLat.aLeB (tendsto_nhds_unique (U.tendstoGtRel a b) h).le⟩
/-- a换成b不改变cls -/
theorem clsE {a b: ∀ i, L i} (h: ∀ᶠ i in (𝒰:Filter I), a i = b i):U.cls a = U.cls b :=
  RLat.aEqB5 (tendsto_nhds_unique (U.tendstoGtStep2 a b) (LatInfComm.SuccH.tendstoCongr h))
/-- 由单调性得U.cls⊤=⊤ -/
theorem idealIncEqTop:U.cls ⊤ = ⊤ :=
  let ⟨_, ha⟩ := U.surj ⊤
  top_unique (ha.ge.trans (OrderHomClass.mono U.cls le_top))
/-- 由单调性得U.cls⊥=⊥ -/
theorem clsEqBot:U.cls ⊥ = ⊥ :=
  let ⟨_, ha⟩ := U.surj ⊥
  bot_unique ((OrderHomClass.mono U.cls bot_le).trans ha.le)
include U in
/-- 改写证明tendstoGtLam4 -/
theorem tendstoGtLam4:Tendsto (fun i => totalRank (L i)) 𝒰 (𝓝 (totalRank N)) := by
  have h := U.tendstoGtTop8 ⊤
  rwa [U.idealIncEqTop] at h
/-- 选取函数F控制差 -/
theorem injEqIsPushout {L':I → Type u} [∀ i, CRL (L' i)] {N':Type u} [CRL N'] (U':CRL.UFProd 𝒰 L' N')
    (f: ∀ i, L i → L' i) (C:ℝ) (hf: ∀ᶠ i in (𝒰:Filter I), Monotone (f i) ∧
      ∀ a b, b ≤ a → val (f i a)-val (f i b) ≤ C*(val a-val b)) :
    ∃ F:N →o N', (∀ a, F (U.cls a) = U'.cls fun i => f i (a i)) ∧
      ∀ a b, b ≤ a → val (F a)-val (F b) ≤ C*(val a-val b) := by
  have key: ∀ a b, U.cls a ≤ U.cls b → (U'.cls fun i => f i (a i)) ≤ U'.cls fun i => f i (b i) := fun a b hab => by
    refine U'.clsIffTendsto.2 (squeeze_zero' (.of_forall fun _ => RLat.relNonneg ..) (hf.mono fun i hi => ?_)
      (by simpa using (U.clsIffTendsto.1 hab).const_mul C))
    exact (sub_le_sub_left (RLat.strictMonotoneLe (hi.1.map_inf_le _ _)) _).trans (hi.2 _ _ inf_le_left)
  choose r hr using U.surj
  have hF: ∀ a, (U'.cls fun i => f i (r (U.cls a) i)) = U'.cls fun i => f i (a i) := fun a =>
    le_antisymm (key _ _ (hr _).le) (key _ _ (hr _).ge)
  refine ⟨⟨fun x => U'.cls fun i => f i (r x i), fun x y hxy => key _ _ (by rwa [hr, hr])⟩, hF, fun x y hxy => ?_⟩
  obtain ⟨a, rfl⟩ := U.surj x
  obtain ⟨b, rfl⟩: ∃ b, U.cls (a ⊓ b) = y := ⟨r y, by rw [InfHomClass.map_inf, hr, inf_eq_right.2 hxy]⟩
  change val (U'.cls fun i => f i (r (U.cls a) i))-val (U'.cls fun i => f i (r (U.cls (a ⊓ b)) i)) ≤ _
  rw [hF, hF]
  exact le_of_tendsto_of_tendsto ((U'.tendstoGtTop8 _).sub (U'.tendstoGtTop8 _))
    (((U.tendstoGtTop8 a).sub (U.tendstoGtTop8 (a ⊓ b))).const_mul C) (hf.mono fun i hi => hi.2 _ _ inf_le_left)
end CRL.UFProd
end APF
end
end

/- P.M24591 -/
section
open Filter Topology
open scoped ENNReal
noncomputable section
namespace APF.UFLeLim
universe u
variable {R:Type} [CommRing R] {I:Type} (𝒰:Ultrafilter I) (M:I → MSys.{u} R)
  {ι κ:Type} [Fintype ι] [Fintype κ]
/-- 子模系中f的收敛性 -/
theorem tendstoUnder (f:I → ℝ≥0∞):Tendsto f 𝒰 (𝓝 (limUnder (𝒰:Filter I) f)) :=
  tendsto_nhds_limUnder ⟨_, (𝒰.map f).le_nhds_lim⟩
/-- 由limUnder构造limFilter -/
def limFilter (A B:(SMS.prodSubms fun i => (M i).toSMS).Sub ι):ℝ≥0∞ :=
  limUnder (𝒰:Filter I) fun i => (M i).rel (SMS.sub52 A i) (SMS.sub52 B i)
/-- 由limFilter推得tendstoGtRel9 -/
theorem tendstoGtRel9 (S T: ∀ i, (M i).toSMS.Sub ι) :
    Tendsto (fun i => (M i).rel (S i) (T i)) 𝒰 (𝓝 (limFilter 𝒰 M (SMS.prodSubmsSub S) (SMS.prodSubmsSub T))) := by
  rw [limFilter, SMS.sE10, SMS.sE10]
  exact tendstoUnder 𝒰 _
/-- 构造SMSMap2所需见证 -/
theorem smsGt6:SMSMap2 (SMS.prodSubms fun i => (M i).toSMS) (limFilter 𝒰 M) where
  relEqZero {ι _ A B} h := by
    obtain ⟨S, rfl⟩ := SMS.bijSub.2 A
    obtain ⟨T, rfl⟩ := SMS.bijSub.2 B
    refine tendsto_nhds_unique (tendstoGtRel9 𝒰 M S T) ?_
    simp only [fun i => (M i).rel_eq_zero_of_le (SMS.iffSubIffSub.1 h i), tendsto_const_nhds]
  hRelE {ι _} A B := by
    obtain ⟨S, rfl⟩ := SMS.bijSub.2 A
    obtain ⟨T, rfl⟩ := SMS.bijSub.2 B
    rw [← SMS.mapInfSubEq]
    refine tendsto_nhds_unique (tendstoGtRel9 𝒰 M S (S ⊓ T)) ?_
    simpa only [Pi.inf_apply, MSys.rel_inf] using tendstoGtRel9 𝒰 M S T
  rel_add {ι _ A B C} h h' := by
    obtain ⟨S, rfl⟩ := SMS.bijSub.2 A
    obtain ⟨T, rfl⟩ := SMS.bijSub.2 B
    obtain ⟨V, rfl⟩ := SMS.bijSub.2 C
    refine tendsto_nhds_unique (tendstoGtRel9 𝒰 M S V) ?_
    simpa only [fun i => (M i).rel_add (SMS.iffSubIffSub.1 h i) (SMS.iffSubIffSub.1 h' i)] using
      (tendstoGtRel9 𝒰 M S T).add (tendstoGtRel9 𝒰 M T V)
  rel_map {ι κ _ _} t A B := by
    obtain ⟨S, rfl⟩ := SMS.bijSub.2 A
    obtain ⟨T, rfl⟩ := SMS.bijSub.2 B
    rw [← SMS.subTheoreGt, ← SMS.mapSupSubEq, ← SMS.comapSm9]
    refine tendsto_nhds_unique (tendstoGtRel9 𝒰 M _ T) ?_
    simpa only [Pi.sup_apply, MSys.rel_map] using tendstoGtRel9 𝒰 M S fun i => (T i).comap t
/-- 由MSys.srMap构造pre -/
abbrev pre:MSys.{u} R := MSys.srMap (SMS.prodSubms fun i => (M i).toSMS) (limFilter 𝒰 M) (smsGt6 𝒰 M)
/-- 取sym为N.rel A B+N.rel B A -/
def sym (N:MSys.{u} R) (A B:N.toSMS.Sub ι):ℝ≥0∞ := N.rel A B+N.rel B A
/-- 推出sym N A C≤sym N A B+sym N B C -/
theorem symBd6 (N:MSys.{u} R) (A B C:N.toSMS.Sub ι):sym N A C ≤ sym N A B+sym N B C := by
  rw [sym, sym, sym, add_add_add_comm, add_comm (N.rel B A)]
  exact add_le_add (N.relBd2 A B C) (N.relBd2 C B A)
/-- 验证tendstoGtSym2 -/
theorem tendstoGtSym2 (S T: ∀ i, (M i).toSMS.Sub ι) :
    Tendsto (fun i => sym (M i) (S i) (T i)) 𝒰 (𝓝 (sym (pre 𝒰 M) (SMS.prodSubmsSub S) (SMS.prodSubmsSub T))) :=
  (tendstoGtRel9 𝒰 M S T).add (tendstoGtRel9 𝒰 M T S)
/-- 由单调性得sym N (T j) B≤δ -/
theorem symBd4 {N:MSys.{u} R} {T:ℕ → N.toSMS.Sub ι} {B:N.toSMS.Sub ι}
    (hB:Tendsto (fun n => sym N (T n) B) atTop (𝓝 0)) {j:ℕ} {δ:ℝ≥0∞}
    (h: ∀ n ≥ j, sym N (T j) (T n) ≤ δ):sym N (T j) B ≤ δ := by
  refine ge_of_tendsto (x := atTop) (f := fun n => δ+sym N (T n) B) (by simpa using hB.const_add δ) ?_
  exact (eventually_ge_atTop j).mono fun n hn => (symBd6 N _ _ _).trans (add_le_add (h n hn) le_rfl)
/-- 选取B控制sym -/
theorem symBd5 {N:MSys.{u} R} (T:ℕ → N.toSMS.Sub ι) {δ:ℕ → ℝ≥0∞} (hδ:Tendsto δ atTop (𝓝 0))
    (m:ℕ∞) (hm:m = ⊤ → N.IsComplete) (h: ∀ n:ℕ, n < m → ∀ j ≤ n, sym N (T j) (T n) ≤ δ j) :
    ∃ B, ∀ j:ℕ, j < m → sym N (T j) B ≤ δ j := by
  induction m using ENat.recTopCoe with
  | top =>
    have tail: ∀ j, ∀ n ≥ j, sym N (T j) (T n) ≤ δ j := fun j n hn => h n (ENat.natCast_lt_top n) j hn
    obtain ⟨B, hB⟩ := (hm rfl).exLimSig T fun ε hε => by
      obtain ⟨k, hk⟩ := (ENNReal.tendsto_atTop_zero.1 hδ) ε hε
      refine ⟨k, fun a ha b hb => ?_⟩
      rcases le_total a b with l | l
      · exact (le_self_add.trans (tail a b l)).trans (hk a ha)
      · exact (le_add_self.trans (tail b a l)).trans (hk b hb)
    exact ⟨B, fun j _ => symBd4 hB (tail j)⟩
  | coe m =>
    refine ⟨T (m-1), fun j hj => ?_⟩
    have hj':j < m := by exact_mod_cast hj
    exact h (m-1) (by exact_mod_cast (by omega:m-1 < m)) j (by omega)
/-- 选取B控制sym -/
theorem symBd3 (hc: ∃ s:ℕ → Set I, (∀ n, s n ∈ 𝒰) ∧ ∀ i, (∀ n, i ∈ s n) → (M i).IsComplete)
    (S:ℕ → ∀ i, (M i).toSMS.Sub ι) {δ:ℕ → ℝ≥0∞} (hδ:Tendsto δ atTop (𝓝 0))
    (h: ∀ n, ∀ j ≤ n, sym (pre 𝒰 M) (SMS.prodSubmsSub (S j)) (SMS.prodSubmsSub (S n)) < δ j) :
    ∃ B, ∀ j, sym (pre 𝒰 M) (SMS.prodSubmsSub (S j)) B ≤ δ j := by
  obtain ⟨s, hs, hc⟩ := hc
  have opTgt: ∀ n, ∀ᶠ i in (𝒰:Filter I), ∀ j ≤ n, sym (M i) (S j i) (S n i) ≤ δ j := fun n =>
    (Set.finite_le_nat n).eventually_all.2 fun j hj =>
      ((tendstoGtSym2 𝒰 M (S j) (S n)).eventually_lt_const (h n j hj)).mono fun _ => le_of_lt
  obtain ⟨m, hm, hp⟩ := exFilter3 𝒰 (fun n i => i ∈ s n ∧ ∀ j ≤ n, sym (M i) (S j i) (S n i) ≤ δ j)
    fun n => Eventually.and (hs n) (opTgt n)
  choose B hB using fun i => symBd5 (fun n => S n i) hδ (m i)
    (fun e => hc i fun n => (hp i n (e ▸ ENat.natCast_lt_top n)).1) fun n hn => (hp i n hn).2
  refine ⟨SMS.prodSubmsSub B, fun j => le_of_tendsto (tendstoGtSym2 𝒰 M (S j) B) ?_⟩
  exact (hm (j+1)).mono fun i hi => hB i j (lt_of_lt_of_le (by exact_mod_cast j.lt_succ_self) hi)
/-- 子模系中N完备 -/
theorem rangeSym {N:MSys.{u} R} {δ:ℕ → ℝ≥0∞} (hδ:Tendsto δ atTop (𝓝 0)) (pos: ∀ j, 0 < δ j)
    (h: ∀ ι [Fintype ι] (A:ℕ → N.toSMS.Sub ι), (∀ n, ∀ j ≤ n, sym N (A j) (A n) < δ j) →
      ∃ B, ∀ j, sym N (A j) B ≤ δ j):N.IsComplete := by
  refine MSys.cauchyNhds fun ι _ A hA => ?_
  have rangeBd2: ∀ j, ∃ k, ∀ a ≥ k, ∀ b ≥ k, sym N (A a) (A b) < δ j := fun j => by
    obtain ⟨ε, h₀, h₁⟩ := exists_between (pos j)
    obtain ⟨k, hk⟩ := hA (ε/2) (ENNReal.half_pos h₀.ne')
    refine ⟨k, fun a ha b hb => lt_of_le_of_lt ?_ h₁⟩
    exact (add_le_add (hk a ha b hb) (hk b hb a ha)).trans_eq (ENNReal.add_halves ε)
  choose k₀ hk₀ using rangeBd2
  have hPartialSupsEqLePartialSupsOfLe: ∀ {j n}, j ≤ n → k₀ j ≤ partialSups k₀ n := fun l => le_partialSups_of_le k₀ l
  obtain ⟨B, hB⟩ := h ι (fun n => A (partialSups k₀ n)) fun n j l => hk₀ j _ (hPartialSupsEqLePartialSupsOfLe le_rfl) _ (hPartialSupsEqLePartialSupsOfLe l)
  refine ⟨B, ENNReal.tendsto_atTop_zero.2 fun ε hε => ?_⟩
  obtain ⟨j, hj⟩ := ENNReal.tendsto_atTop_zero.1 hδ (ε/2) (ENNReal.half_pos hε.ne')
  refine ⟨k₀ j, fun n hn => (symBd6 N _ (A (partialSups k₀ j)) B).trans ?_⟩
  refine le_trans (add_le_add (hk₀ j _ hn _ (hPartialSupsEqLePartialSupsOfLe le_rfl)).le (hB j)) ?_
  exact (add_le_add (hj j le_rfl) (hj j le_rfl)).trans_eq (ENNReal.add_halves ε)
/-- 逐点得(pre 𝒰 M).IsComplete -/
theorem preA4 (hc: ∃ s:ℕ → Set I, (∀ n, s n ∈ 𝒰) ∧ ∀ i, (∀ n, i ∈ s n) → (M i).IsComplete) :
    (pre 𝒰 M).IsComplete := by
  refine rangeSym ENNReal.tendsto_inv_nat_nhds_zero (fun j => ENNReal.inv_pos.2 (ENNReal.natCast_ne_top j))
    fun ι _ A hA => ?_
  choose S hS using fun n => SMS.bijSub.2 (A n)
  obtain rfl:A = fun n => SMS.prodSubmsSub (S n) := funext fun n => (hS n).symm
  exact symBd3 𝒰 M hc S ENNReal.tendsto_inv_nat_nhds_zero hA
/-- 选取N满足Tendsto -/
theorem surjEqRel (hc: ∃ s:ℕ → Set I, (∀ n, s n ∈ 𝒰) ∧ ∀ i, (∀ n, i ∈ s n) → (M i).IsComplete) :
    ∃ (N:CMS.{u} R) (φ:(SMS.prodSubms fun i => (M i).toSMS).Hom N.toSMS), (∀ ι [Fintype ι], Function.Surjective (φ.app ι)) ∧
      ∀ ι [Fintype ι] (S T: ∀ i, (M i).toSMS.Sub ι), Tendsto (fun i => (M i).rel (S i) (T i)) 𝒰
        (𝓝 (N.rel (φ.app ι (SMS.prodSubmsSub S)) (φ.app ι (SMS.prodSubmsSub T)))) := by
  obtain ⟨N, φ, hs, h⟩ := (pre 𝒰 M).surjEqRel (preA4 𝒰 M hc)
  exact ⟨N, φ, hs, fun ι _ S T => (h ι _ _).symm ▸ tendstoGtRel9 𝒰 M S T⟩
end APF.UFLeLim
end
end

/- P.M42488 -/
section
open Matrix
noncomputable section
namespace APF.PreTop
/-- PreRows含N及zero -/
structure PreRows (R T:Type) [CommRing R] [Preorder T] where
  N: ∀ {ι κ:Type} [Fintype ι] [Fintype κ], (ι → T) → Matrix κ ι R → ℝ
  zero: ∀ {ι κ} [Fintype ι] [Fintype κ] (a:ι → T), N a (0:Matrix κ ι R) = 0
  row: ∀ {ι κ μ} [Fintype ι] [Fintype κ] [Fintype μ] (a:ι → T) (s:Matrix μ κ R) (t:Matrix κ ι R),
    N a (s*t) ≤ N a t
  col: ∀ {ι κ μ} [Fintype ι] [Fintype κ] [Fintype μ] (b:κ → T) (a:ι → T) (s:Matrix μ κ R)
    (t:Matrix κ ι R), IncH b a t → N a (s*t) ≤ N b s
  diag: ∀ {ι ι' κ κ'} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ'] (a:ι → T) (a':ι' → T)
    (t:Matrix κ ι R) (t':Matrix κ' ι' R), N (Sum.elim a a') (fromBlocks t 0 0 t') ≤ N a t+N a' t'
  triA: ∀ {ι ι' κ κ'} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ'] (a:ι → T) (a':ι' → T)
    (t:Matrix κ ι R) (t':Matrix κ' ι' R) (w:Matrix κ ι' R),
    N a t+N a' t' ≤ N (Sum.elim a a') (fromBlocks t w 0 t')
namespace PreRows
variable {R T:Type} [CommRing R] [Preorder T] (r:PreRows R T) {ι κ ν ν' μ μ':Type} [Fintype ι] [Fintype κ]
  [Fintype ν] [Fintype ν'] [Fintype μ] [Fintype μ']
/-- 比较N在t'和t处 -/
theorem rowLe (a:ν → T) {t:Matrix κ ν R} {t':Matrix μ ν R} (s:Matrix μ κ R) (h:s*t = t') :
    r.N a t' ≤ r.N a t := h ▸ r.row a s t
/-- 化简证核对fromRows对N的影响 -/
theorem fromRowsE (a:ν → T) (p:Matrix ι ν R):r.N a (fromRows (0:Matrix μ ν R) p) = r.N a p := by
  classical
  refine le_antisymm (r.rowLe a (fromRows 0 1) ?_) (r.rowLe a (fromCols 0 1) ?_)
  · simp [fromRows_mul]
  · simp [fromCols_mul_fromRows]
/-- 化简证核对fromRows对N的影响 -/
theorem fromRows2 (a:ν → T) (k:Matrix μ ν R) (p:Matrix ι ν R) (t:Matrix κ ι R) :
    r.N a (fromRows (fromRows k (t*p)) p) = r.N a (fromRows k p) := by
  classical
  refine le_antisymm (r.rowLe a (fromRows (fromBlocks 1 0 0 t) (fromCols 0 1)) ?_)
    (r.rowLe a (fromBlocks (fromCols 1 0) 0 0 1) ?_)
  · simp [fromRows_mul, fromBlocks_mul_fromRows, fromCols_mul_fromRows]
  · simp [fromBlocks_mul_fromRows, fromCols_mul_fromRows]
/-- 用外延性估计差的上界 -/
theorem elimBd5 {a:ν → T} {a':ν' → T} {k:Matrix μ ν R} {k':Matrix μ' ν' R} {p:Matrix ι ν R}
    {p':Matrix ι ν' R} {θ:Matrix ν' ν R} (hθ:IncH a' a θ) {l:Matrix μ' μ R} {l':Matrix ι μ R}
    (hk:k'*θ = l*k) (hp:p'*θ = p+l'*k) :
    r.N a (fromRows k p)-r.N a k ≤ r.N a' (fromRows k' p')-r.N a' k' := by
  classical
  have hcol:IncH (Sum.elim a a') (Sum.elim a a') (fromBlocks 1 0 θ 1) := by
    rintro (i | i) (j | j) hij <;> simp [Matrix.one_apply] at hij ⊢
    exacts [hij.1 ▸ le_rfl, hθ _ _ hij, hij.1 ▸ le_rfl]
  have h₁ := r.triA a a' (fromRows k p) k' (fromRows 0 p')
  have h₂ := r.diag a a' k (fromRows k' p')
  have h₃ := r.col _ _ (fromBlocks k 0 0 (fromRows k' p')) _ hcol
  have h₄:r.N (Sum.elim a a') (fromBlocks (fromRows k p) (fromRows 0 p') 0 k') ≤
      r.N (Sum.elim a a') ((fromBlocks k 0 0 (fromRows k' p'):Matrix (μ ⊕ μ' ⊕ ι) (ν ⊕ ν') R) *
        (fromBlocks 1 0 θ 1:Matrix (ν ⊕ ν') (ν ⊕ ν') R)) := by
    refine r.rowLe _ (fromBlocks (fromRows 1 (-l')) (fromBlocks 0 0 0 1) (-l) (fromCols 1 0)) ?_
    simp only [fromBlocks_multiply,  Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      fromRows_mul, Matrix.one_mul, fromCols_mul_fromRows, fromBlocks_mul_fromRows, hk, hp, Matrix.neg_mul,
      neg_add_cancel]
    ext ((m | m) | m) (j | j) <;> simp
  linarith
end PreRows
end APF.PreTop
end
end

/- P.M00948 -/
section
open Matrix
noncomputable section
namespace APF.PreTop
variable {R T W:Type} [CommRing R] [AddCommGroup W] [Module R W] (U:T → Submodule R W)
  {ι κ ν ν' μ μ':Type} [Fintype ν] [Fintype ν']
/-- 用映射定义bindEqAdd -/
def bindEqAdd (a:ν → T) (k:Matrix μ ν R) (p:Matrix ι ν R):Submodule R (ι → W) :=
  (Submodule.pi Set.univ (fun j => U (a j)) ⊓ LinearMap.ker (arAct W k)).map (arAct W p)
variable {U}
/-- 化简证属于bindEqAdd的判据 -/
theorem arActIff4 {a:ν → T} {k:Matrix μ ν R} {p:Matrix ι ν R} {x:ι → W} :
    x ∈ bindEqAdd U a k p ↔ ∃ y, (∀ j, y j ∈ U (a j)) ∧ arAct W k y = 0 ∧ arAct W p y = x := by
  simp only [bindEqAdd, Submodule.mem_map, Submodule.mem_inf, Submodule.mem_pi, Set.mem_univ, forall_const,
    LinearMap.mem_ker, and_assoc]
/-- 化简证arAct为零的判据 -/
theorem arActIff7 {k:Matrix μ ν R} {k':Matrix μ' ν R} {y:ν → W} :
    arAct W (fromRows k k') y = 0 ↔ arAct W k y = 0 ∧ arAct W k' y = 0 := by
  simp only [arEqElim, funext_iff, Sum.forall, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply]
/-- 化简证arAct为零的判据 -/
theorem arActIff6 {k:Matrix μ ν R} {k':Matrix μ' ν' R} {y:ν ⊕ ν' → W} :
    arAct W (fromBlocks k 0 0 k') y = 0 ↔ arAct W k (fun j => y (.inl j)) = 0 ∧ arAct W k' (fun j => y (.inr j)) = 0 := by
  simp only [arEqElim2, arEqZero, add_zero, zero_add, funext_iff, Sum.forall, Sum.elim_inl, Sum.elim_inr,
    Pi.zero_apply]
/-- 改写证属于bindEqAdd的判据 -/
theorem elimIffAct {a:ν → T} {a':ν' → T} {k:Matrix μ (ν ⊕ ν') R} {p:Matrix ι (ν ⊕ ν') R} {x:ι → W} :
    x ∈ bindEqAdd U (Sum.elim a a') k p ↔ ∃ y z, (∀ j, y j ∈ U (a j)) ∧ (∀ j, z j ∈ U (a' j)) ∧
      arAct W k (Sum.elim y z) = 0 ∧ arAct W p (Sum.elim y z) = x := by
  rw [arActIff4]
  constructor
  · rintro ⟨y, hy, hk, hp⟩
    refine ⟨y ∘ .inl, y ∘ .inr, fun j => hy (.inl j), fun j => hy (.inr j), ?_⟩
    rw [Sum.elim_comp_inl_inr]
    exact ⟨hk, hp⟩
  · rintro ⟨y, z, hy, hz, h⟩
    exact ⟨Sum.elim y z, Sum.rec hy hz, h⟩
/-- 化简证bindEqAdd为底元 -/
theorem matEqBot6 (a:ν → T) (k:Matrix μ ν R):bindEqAdd U a k (0:Matrix ι ν R) = ⊥ := by simp [bindEqAdd]
/-- 把映射化为bindEqAdd -/
theorem eval55 [Fintype ι] (a:ν → T) (k:Matrix μ ν R) (p:Matrix ι ν R) (t:Matrix κ ι R) :
    (bindEqAdd U a k p).map (arAct W t) = bindEqAdd U a k (t*p) := by
  rw [bindEqAdd, bindEqAdd, arAct12, Submodule.map_comp]
/-- 计算bindEqAdd在底元处的值 -/
theorem comapEqRows [Fintype ι] (a:ν → T) (k:Matrix μ ν R) (p:Matrix ι ν R) (t:Matrix κ ι R) :
    bindEqAdd U a k p ⊓ (⊥ : Submodule R (κ → W)).comap (arAct W t) = bindEqAdd U a (fromRows k (t*p)) p := by
  ext x
  simp only [Submodule.mem_inf, Submodule.mem_comap, Submodule.mem_bot, arActIff4, arActIff7, arActE]
  constructor
  · rintro ⟨⟨y, hy, hk, rfl⟩, h⟩
    exact ⟨y, hy, ⟨hk, h⟩, rfl⟩
  · rintro ⟨y, hy, ⟨hk, h⟩, rfl⟩
    exact ⟨⟨y, hy, hk, rfl⟩, h⟩
/-- 将并写作bindEqAdd值 -/
theorem elim77 (a:ν → T) (a':ν' → T) (k:Matrix μ ν R) (k':Matrix μ' ν' R) (p:Matrix ι ν R)
    (p':Matrix ι ν' R) :
    bindEqAdd U a k p ⊔ bindEqAdd U a' k' p' = bindEqAdd U (Sum.elim a a') (fromBlocks k 0 0 k') (fromCols p p') := by
  ext x
  simp only [Submodule.mem_sup, elimIffAct, arActIff6, arAct6, Sum.elim_inl, Sum.elim_inr]
  simp only [arActIff4]
  constructor
  · rintro ⟨_, ⟨y, hy, hk, rfl⟩, _, ⟨z, hz, hk', rfl⟩, e⟩
    exact ⟨y, z, hy, hz, ⟨hk, hk'⟩, e⟩
  · rintro ⟨y, z, hy, hz, ⟨hk, hk'⟩, e⟩
    exact ⟨_, ⟨y, hy, hk, rfl⟩, _, ⟨z, hz, hk', rfl⟩, e⟩
/-- 将交写作bindEqAdd值 -/
theorem elim70 (a:ν → T) (a':ν' → T) (k:Matrix μ ν R) (k':Matrix μ' ν' R) (p:Matrix ι ν R)
    (p':Matrix ι ν' R):bindEqAdd U a k p ⊓ bindEqAdd U a' k' p' =
      bindEqAdd U (Sum.elim a a') (fromRows (fromBlocks k 0 0 k') (fromCols p (-p'))) (fromCols p 0) := by
  ext x
  simp only [Submodule.mem_inf, elimIffAct, arActIff7, arActIff6, arAct6, Sum.elim_inl,
    Sum.elim_inr, arAct11, arEqZero, add_zero, add_neg_eq_zero]
  simp only [arActIff4]
  constructor
  · rintro ⟨⟨y, hy, hk, e⟩, z, hz, hk', e'⟩
    exact ⟨y, z, hy, hz, ⟨⟨hk, hk'⟩, e.trans e'.symm⟩, e⟩
  · rintro ⟨y, z, hy, hz, ⟨⟨hk, hk'⟩, e'⟩, e⟩
    exact ⟨⟨y, hy, hk, e⟩, z, hz, hk', e'.symm.trans e⟩
/-- 把逆像化为bindEqAdd -/
theorem comapEqElim [Fintype ι] [DecidableEq ι] {t₀:T} (h₀:U t₀ = ⊤) (a:ν → T) (k:Matrix μ ν R)
    (p:Matrix κ ν R) (t:Matrix κ ι R):(bindEqAdd U a k p).comap (arAct W t) =
      bindEqAdd U (Sum.elim a fun _:ι => t₀) (fromRows (fromCols k 0) (fromCols p (-t))) (fromCols 0 1) := by
  ext x
  simp only [Submodule.mem_comap, elimIffAct, arActIff7, arAct6, Sum.elim_inl,
    Sum.elim_inr, arAct11, arEqZero, arEqEval, add_zero, zero_add, add_neg_eq_zero, h₀, Submodule.mem_top]
  simp only [arActIff4]
  constructor
  · rintro ⟨y, hy, hk, e⟩
    exact ⟨y, x, hy, fun _ => trivial, ⟨hk, e⟩, rfl⟩
  · rintro ⟨y, z, hy, -, ⟨hk, e⟩, rfl⟩
    exact ⟨y, hy, hk, e⟩
/-- MatCols含fromCols4及fromCols3 -/
structure MatCols (R T ι:Type):Type 1 where
  {ν μ:Type}
  [fromCols4:Fintype ν]
  [fromCols3:Fintype μ]
  a:ν → T
  k:Matrix μ ν R
  p:Matrix ι ν R
/-- 实现projectionType9实例 -/
instance gi1804x106x0:projectionType9 @MatCols.fromCols4 := @MatCols.fromCols4
/-- 实现projectionType9实例 -/
instance gi1804x106x1:projectionType9 @MatCols.fromCols3 := @MatCols.fromCols3
variable (U) in
/-- 由bindEqAdd构造val -/
def MatCols.val (w:MatCols R T ι):Submodule R (ι → W) := bindEqAdd U w.a w.k w.p
/-- 构造SmBotInfBotMem所需见证 -/
theorem range35 {t₀:T} (h₀:U t₀ = ⊤):SmBotInfBotMem R W fun ι => Set.range (MatCols.val U:MatCols R T ι → _) where
  bot_mem ι _ := ⟨⟨(Empty.elim:Empty → T), (0:Matrix Empty Empty R), 0⟩, matEqBot6 _ _⟩
  inf_mem := by
    rintro ι _ _ _ ⟨w, rfl⟩ ⟨w', rfl⟩
    exact ⟨⟨_, _, _⟩, (elim70 w.a w'.a w.k w'.k w.p w'.p).symm⟩
  sup_mem := by
    rintro ι _ _ _ ⟨w, rfl⟩ ⟨w', rfl⟩
    exact ⟨⟨_, _, _⟩, (elim77 w.a w'.a w.k w'.k w.p w'.p).symm⟩
  map_mem := by
    rintro ι κ _ _ t _ ⟨w, rfl⟩
    exact ⟨⟨_, _, _⟩, (eval55 w.a w.k w.p t).symm⟩
  aMemComap := by
    classical
    rintro ι κ _ _ t _ ⟨w, rfl⟩
    exact ⟨⟨_, _, _⟩, (comapEqElim h₀ w.a w.k w.p t).symm⟩
/-- 把bindEqAdd化为恒等映射 -/
theorem matEqMap2 (a:ν → T) (t:Matrix κ ν R):bindEqAdd U a (0:Matrix Empty ν R) t =
    ⨆ i, (U (a i)).map (LinearMap.pi fun k => t k i • LinearMap.id) := by
  classical
  refine le_antisymm (fun x hx => ?_) (iSup_le fun i => ?_)
  · obtain ⟨y, hy, -, rfl⟩ := arActIff4.1 hx
    have:arAct W t y = ∑ i, (LinearMap.pi fun k => t k i • LinearMap.id:W →ₗ[R] κ → W) (y i) := by
      funext k
      simp [arEqSum]
    rw [this]
    exact Submodule.sum_mem _ fun i _ => Submodule.mem_iSup_of_mem i ⟨y i, hy i, rfl⟩
  · rintro _ ⟨u, hu, rfl⟩
    refine arActIff4.2 ⟨Pi.single i u, fun j => ?_, arEqZero _, ?_⟩
    · by_cases h:j = i
      · rwa [h, Pi.single_eq_same]
      · rw [Pi.single_eq_of_ne h]
        exact Submodule.zero_mem _
    · funext k
      simp [arEqSum, Pi.single_apply]
end APF.PreTop
end
end

/- P.M86502 -/
section
open Matrix
open scoped ENNReal
noncomputable section
namespace APF.PreTop
variable {R T:Type} [CommRing R] [Preorder T] [OrderTop T] (r:PreRows R T) {ι κ:Type} [Fintype ι] [Fintype κ]
/-- 用差定义lengthA -/
def MatCols.lengthA (w:MatCols R T ι):ℝ := r.N w.a (fromRows w.k w.p)-r.N w.a w.k
/-- 推出w.lengthA r≤w'.lengthA r -/
theorem MatCols.relLeLeLeft {w w':MatCols R T ι} (h:w.val (smPosition R) ≤ w'.val (smPosition R)):w.lengthA r ≤ w'.lengthA r := by
  obtain ⟨y, hy⟩ := ncardEqMap w.a w.k
  obtain ⟨z, hz, hk, hp⟩ := arActIff4.1 (h (arActIff4.2 ⟨y, hy.mem, hy.ker, rfl⟩))
  obtain ⟨θ, hθ, lift⟩ := hy.lift w'.a z hz
  obtain ⟨l, hl⟩ := lift w'.k 0 (hk.trans (arEqZero y).symm)
  obtain ⟨l', hl'⟩ := lift w'.p w.p hp
  exact r.elimBd5 hθ (hl.trans (zero_add _)) hl'
variable (R T) in
/-- 由SMS.srMap构造liEqInl -/
abbrev liEqInl:SMS.{0} R :=
  SMS.srMap (GeneralPositionA R T) (fun ι => Set.range (MatCols.val (smPosition R):MatCols R T ι → _)) (range35 top19)
/-- 取值为A.2.choose.lengthA r -/
def lengthA (A:(liEqInl R T).Sub ι):ℝ := A.2.choose.lengthA r
/-- 推出lengthA r A=w.lengthA r -/
theorem leneq (A:(liEqInl R T).Sub ι) (w:MatCols R T ι) (h:w.val (smPosition R) = A.1):lengthA r A = w.lengthA r :=
  le_antisymm (MatCols.relLeLeLeft r (A.2.choose_spec.trans h.symm).le) (MatCols.relLeLeLeft r (A.2.choose_spec.trans h.symm).ge)
/-- 构造ValMvP所需见证 -/
theorem monoLeTrans2:ValMvP (M := liEqInl R T) (lengthA r) where
  mono {_ _ A B} h := MatCols.relLeLeLeft r (A.2.choose_spec.le.trans (le_trans h B.2.choose_spec.ge))
  matrixSub_14 t A := by
    obtain ⟨w, hw⟩ := A.2
    have hkerAux:MatCols.val (smPosition R) ⟨w.a, fromRows w.k (t*w.p), w.p⟩ = (A ⊓ SMS.Sub.comap t ⊥).1 := by
      rw [SMS.Sub.subMatEq, SMS.Sub.comapEqComap, SMS.Sub.subEqBot3, ← hw]
      exact (comapEqRows w.a w.k w.p t).symm
    have himAux:MatCols.val (smPosition R) ⟨w.a, w.k, t*w.p⟩ = (A.map t).1 := by
      rw [SMS.Sub.arAct14, ← hw]
      exact (eval55 w.a w.k w.p t).symm
    rw [leneq r A w hw, leneq r _ _ hkerAux, leneq r _ _ himAux]
    simp only [MatCols.lengthA, r.fromRows2]
    ring
variable (R) in
/-- 构造Subsub69 -/
def sub69 (t:T):(liEqInl R T).Sub Unit :=
  ⟨_, ⟨fun _:Unit => t, (0:Matrix Empty Unit R), (1:Matrix Unit Unit R)⟩, rfl⟩
/-- 改写证属于(sub69 R t).1的判据 -/
theorem iffSupEqSup {t:T} {x:Unit → GeneralPositionA R T}:x ∈ (sub69 R t).1 ↔ x () ∈ smPosition R t := by
  refine arActIff4.trans ⟨?_, fun h => ⟨x, fun _ => h, arEqZero _, arEqEval _⟩⟩
  rintro ⟨y, hy, -, rfl⟩
  rw [arEqEval]
  exact hy ()
/-- 子模系中sub69单调 -/
theorem monotone46:Monotone (sub69 R:T → _) := fun _ _ h _ hx => iffSupEqSup.2 (monotoneSm2 h (iffSupEqSup.1 hx))
/-- 子模系中sub69为顶元 -/
theorem top42:sub69 R (⊤ : T) = ⊤ := top_unique fun _ _ => iffSupEqSup.2 (top19 (R := R) (T := T) ▸ trivial)
/-- 将lengthA值化为r.N a t -/
theorem univ49 (a:ι → T) (t:Matrix κ ι R) :
    lengthA r (Finset.univ.sup fun i => SMS.Sub.colImage (fun k => t k i) (sub69 R (a i))) = r.N a t := by
  rw [leneq r _ ⟨a, (0:Matrix Empty ι R), t⟩]
  · simp only [MatCols.lengthA, r.fromRowsE, r.zero, sub_zero]
  · rw [SMS.Sub.supId2L, Finset.sup_univ_eq_iSup]
    refine (matEqMap2 a t).trans (iSup_congr fun i => Submodule.ext fun x => ?_)
    simp only [SMS.Sub.scalarImIff, iffSupEqSup, Submodule.mem_map, eq_comm (a := x)]
    rfl
/-- 把上确界化为实数值 -/
theorem rel42 {M:FMS.{0} R} (A:ι → M.Sub κ) :
    FMS.rank (⨆ i, A i) = (M.rel (Finset.univ.sup A) ⊥).toReal := by
  rw [← Finset.sup_univ_eq_iSup]
  rfl
/-- 选取M满足Monotone -/
theorem PreRows.surjEqRel: ∃ (M:FMS.{0} R) (U:T → M.Sub Unit), Monotone U ∧ U ⊤ = ⊤ ∧
    ∀ {ι κ:Type} [Fintype ι] [Fintype κ] (a:ι → T) (t:Matrix κ ι R),
      FMS.rank (M := M) (⨆ i, SMS.Sub.colImage (fun k => t k i) (U (a i))) = r.N a t := by
  have h := monoLeTrans2 r
  obtain ⟨N, φ, hφ⟩ := (MSys.srMap (liEqInl R T) _ h.towGt).algIndepLeCard
  have hlen: ∀ (ι:Type) [Fintype ι] (A:(liEqInl R T).Sub ι), N.rel (φ.app ι A) ⊥ = ENNReal.ofReal (lengthA r A) := by
    intro ι _ A
    rw [← φ.appEqBot, hφ]
    simp only [inf_bot_eq, h.numEqOne, sub_zero]
  have hfin:N.rel (⊤ : N.toSMS.Sub Unit) ⊥ ≠ ∞ := by
    rw [← φ.appEqTop, hlen]
    exact ENNReal.ofReal_ne_top
  refine ⟨⟨N, hfin⟩, fun t => φ.app Unit (sub69 R t), fun _ _ e => φ.mono (monotone46 e), ?_, fun a t => ?_⟩
  · simp only [top42, φ.appEqTop]
  · rw [rel42, ← univ49, ← ENNReal.toReal_ofReal (r := lengthA r _) (h.numEqOne.ge.trans (h.mono bot_le)), ← hlen,
      φ.appEqSup]
    simp only [φ.app6]
end APF.PreTop
end
end

/- P.M64110 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
universe u
namespace FMS
variable {R:Type} [CommRing R]
/-- UFProd含hom及surj -/
structure UFProd {I:Type} (𝒰:Ultrafilter I) (M:I → FMS.{u} R) (N:FMS.{u} R) where
  hom:(SMS.prodSubms fun i => (M i).toSMS).Hom N.toSMS
  surj: ∀ ι [Fintype ι], Function.Surjective (hom.app ι)
  hSubGt: ∀ ι [Fintype ι] (S: ∀ i, (M i).Sub ι) (A:(SMS.prodSubms fun i => (M i).toSMS).Sub ι),
    (∀ x, x ∈ A.1 ↔ ∀ i, (fun k => x k i) ∈ (S i).1) → rank (M := N) (hom.app ι A) = ultralimit 𝒰 fun i => rank (S i)
  bdd: ∃ C, ∀ᶠ i in (𝒰:Filter I), (M i).mass ≤ C
/-- 推出∃N,Nonempty (UFProd 𝒰 M N) -/
theorem exLimUniv {I:Type} (𝒰:Ultrafilter I) (M:I → FMS.{u} R) (C:ℝ)
    (h: ∀ᶠ i in (𝒰:Filter I), (M i).mass ≤ C): ∃ N, Nonempty (UFProd 𝒰 M N) := by
  obtain ⟨N, φ, hs, lim⟩ := UFLeLim.surjEqRel 𝒰 (fun i => (M i).toMSys)
    ⟨fun _ => Set.univ, fun _ => univ_mem, fun i _ => (M i).complete⟩
  have hSub7: ∀ ι [Fintype ι] (S: ∀ i, (M i).Sub ι),
      Tendsto (fun i => (M i).rel (S i) ⊥) 𝒰 (𝓝 (N.rel (φ.app ι (SMS.prodSubmsSub S)) ⊥)) := fun ι _ S => by
    simpa only [SMS.subEqBot11, φ.appEqBot, Pi.bot_apply] using lim ι S ⊥
  have fin:N.rel (⊤ : N.toSMS.Sub Unit) ⊥ ≠ ∞ := by
    refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := C)) ?_
    rw [← φ.appEqTop, ← SMS.subEqTop8]
    exact le_of_tendsto (hSub7 Unit ⊤) (h.mono fun i hi =>
      (ENNReal.ofReal_toReal (M i).fin).ge.trans (ENNReal.ofReal_le_ofReal hi))
  refine ⟨⟨N, fin⟩, ⟨φ, hs, fun ι _ S A hA => ?_, C, h⟩⟩
  obtain rfl:A = SMS.prodSubmsSub S := SMS.Sub.ext fun x => (hA x).trans SMS.iffInf2.symm
  exact (subEqZeroAbsNonposIffGt ((ENNReal.tendsto_toReal (relNe (M := ⟨N, fin⟩) _ _)).comp (hSub7 ι S))).symm
/-- 推出∃N,Nonempty (UFProd 𝒰 M N) -/
theorem subGt {I:Type} (𝒰:Ultrafilter I) (M:I → FMS.{u} R) (C:ℝ) (h: ∀ i, (M i).mass ≤ C) :
    ∃ N, Nonempty (UFProd 𝒰 M N) := exLimUniv 𝒰 M C (.of_forall h)
/-- 选取N满足Tendsto -/
theorem surjGtRel {I:Type} (𝒰:Ultrafilter I) (M:I → MSys.{u} R)
    (hc: ∃ s:ℕ → Set I, (∀ n, s n ∈ 𝒰) ∧ ⋂ n, s n = ∅) :
    ∃ (N:CMS.{u} R) (φ:(SMS.prodSubms fun i => (M i).toSMS).Hom N.toSMS), (∀ ι [Fintype ι], Function.Surjective (φ.app ι)) ∧
      ∀ ι [Fintype ι] (S T: ∀ i, (M i).toSMS.Sub ι), Tendsto (fun i => (M i).rel (S i) (T i)) 𝒰
        (𝓝 (N.rel (φ.app ι (SMS.prodSubmsSub S)) (φ.app ι (SMS.prodSubmsSub T)))) :=
  let ⟨s, hs, empty⟩ := hc
  UFLeLim.surjEqRel 𝒰 M ⟨s, hs, fun _ hi => absurd (empty ▸ Set.mem_iInter.2 hi) (Set.notMem_empty _)⟩
/-- 选取N满足Tendsto -/
theorem tendstoIff2 {I:Type} (𝒰:Ultrafilter I) (M:I → MSys.{u} R)
    (hc: ∃ s:ℕ → Set I, (∀ n, s n ∈ 𝒰) ∧ ⋂ n, s n = ∅) :
    ∃ (N:CMS.{u} R) (φ:(SMS.prodSubms fun i => (M i).toSMS).Hom N.toSMS), (∀ ι [Fintype ι], Function.Surjective (φ.app ι)) ∧
      ∀ ι [Fintype ι] (S T: ∀ i, (M i).toSMS.Sub ι) (A B:(SMS.prodSubms fun i => (M i).toSMS).Sub ι),
        (∀ x, x ∈ A.1 ↔ ∀ i, (fun k => x k i) ∈ (S i).1) → (∀ x, x ∈ B.1 ↔ ∀ i, (fun k => x k i) ∈ (T i).1) →
        Tendsto (fun i => (M i).rel (S i) (T i)) 𝒰 (𝓝 (N.rel (φ.app ι A) (φ.app ι B))) := by
  obtain ⟨N, φ, hs, h⟩ := surjGtRel 𝒰 M hc
  refine ⟨N, φ, hs, fun ι _ S T A B hA hB => ?_⟩
  rw [show A = SMS.prodSubmsSub S from SMS.Sub.ext fun x => (hA x).trans SMS.iffInf2.symm,
    show B = SMS.prodSubmsSub T from SMS.Sub.ext fun x => (hB x).trans SMS.iffInf2.symm]
  exact h ι S T
namespace UFProd
variable {I:Type} {𝒰:Ultrafilter I} {M:I → FMS.{u} R} {N:FMS.{u} R} (U:UFProd 𝒰 M N)
  {ι κ:Type} [Fintype ι] [Fintype κ]
/-- 由U.hom.app构造idlInc -/
def idlInc (S: ∀ i, (M i).Sub ι):N.Sub ι := U.hom.app ι (SMS.prodSubmsSub S)
/-- 把秩化为ultralimit -/
theorem idealInc3 (S: ∀ i, (M i).Sub ι):rank (U.idlInc S) = ultralimit 𝒰 fun i => rank (S i) :=
  U.hSubGt ι S _ fun _ => SMS.iffInf2
/-- 子模系中U.idlInc为满射 -/
theorem surjComap:Function.Surjective (U.idlInc:(∀ i, (M i).Sub ι) → N.Sub ι) :=
  (U.surj ι).comp SMS.bijSub.2
/-- 证明idlInc保持交 -/
theorem idealInc2 (S T: ∀ i, (M i).Sub ι):U.idlInc (S ⊓ T) = U.idlInc S ⊓ U.idlInc T :=
  (congrArg _ (SMS.mapInfSubEq S T)).trans (U.hom.appE _ _)
/-- 证明idlInc保持并 -/
theorem idealInc (S T: ∀ i, (M i).Sub ι):U.idlInc (S ⊔ T) = U.idlInc S ⊔ U.idlInc T :=
  (congrArg _ (SMS.mapSupSubEq S T)).trans (U.hom.appE3 _ _)
/-- 由同余性证U.idlInc为顶元 -/
theorem idealIncEqTop:U.idlInc (⊤ : ∀ i, (M i).Sub ι) = ⊤ := (congrArg _ SMS.subEqTop8).trans U.hom.appEqTop
/-- 由同余性证U.idlInc为底元 -/
theorem clsEqBot:U.idlInc (⊥ : ∀ i, (M i).Sub ι) = ⊥ := (congrArg _ SMS.subEqBot11).trans U.hom.appEqBot
/-- 把U.idlInc化为映射 -/
theorem idealInc4 (t:Matrix κ ι R) (S: ∀ i, (M i).Sub ι):U.idlInc (fun i => (S i).map t) = (U.idlInc S).map t :=
  (congrArg _ (SMS.subTheoreGt t S)).trans (U.hom.app_map _ _)
/-- 把U.idlInc化为逆像 -/
theorem idealInc6 (t:Matrix κ ι R) (S: ∀ i, (M i).Sub κ) :
    U.idlInc (fun i => (S i).comap t) = (U.idlInc S).comap t :=
  (congrArg _ (SMS.comapSm9 t S)).trans (U.hom.app_comap _ _)
/-- 按定义，把U.idlInc化为直和 -/
theorem idealInc12 (S: ∀ i, (M i).Sub ι) (T: ∀ i, (M i).Sub κ) :
    U.idlInc (fun i => (S i).directSum (T i)) = (U.idlInc S).directSum (U.idlInc T) := by
  simp only [SMS.Sub.dirEqComap, ← idealInc6, ← idealInc2]; rfl
/-- 将U.idlInc化为幂 -/
theorem idealInc9 (S: ∀ i, (M i).Sub Unit):U.idlInc (fun i => (S i).pow ι) = (U.idlInc S).pow ι :=
  (congrArg _ (UFLeLim.subCongrGt S)).trans (U.hom.app11 _)
include U in
/-- 选取C控制APF.totalRank -/
theorem filterLeC3 (ι:Type) [Fintype ι]: ∃ C, ∀ᶠ i in (𝒰:Filter I), APF.totalRank ((M i).Sub ι) ≤ C := by
  obtain ⟨C, h⟩ := U.bdd
  exact ⟨Fintype.card ι*C, h.mono fun i hi => by rw [subEqCard3]; gcongr⟩
/-- 由cls和toFun构造sub35 -/
def sub35 (ι:Type) [Fintype ι]:CRL.UFProd 𝒰 (fun i => (M i).Sub ι) (N.Sub ι) where
  cls := { toFun := U.idlInc, map_sup' := U.idealInc, map_inf' := U.idealInc2 }
  surj := U.surjComap
  hClsEqTendstoGt := U.idealInc3
  bdd := U.filterLeC3 ι
/-- 推出(U.sub35 ι).cls S=U.idlInc S -/
@[simp] theorem clsEqInc (S: ∀ i, (M i).Sub ι):(U.sub35 ι).cls S = U.idlInc S := rfl
/-- 由单调性证U.idlInc单调 -/
theorem monotoneInc:Monotone (U.idlInc (ι := ι)) := OrderHomClass.mono (U.sub35 ι).cls
/-- S换成T不改变idlInc -/
theorem clsE {S T: ∀ i, (M i).Sub ι} (h: ∀ᶠ i in (𝒰:Filter I), S i = T i):U.idlInc S = U.idlInc T :=
  (U.sub35 ι).clsE h
include U in
/-- 验证tendstoGtLam4 -/
theorem tendstoGtLam4:Tendsto (fun i => (M i).mass) 𝒰 (𝓝 N.mass) := (U.sub35 Unit).tendstoGtLam4
end UFProd
end FMS
end APF
end
end

/- P.M17602 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
universe u
namespace L2F
variable {L:Type*} [CRL L]
open RMA
/-- 子模系中和的上界 -/
theorem matBd20 (x:L2F L) (S T:L) :
    cPair (ofLatEl S) x+cPair (ofLatEl T) x ≤ cPair (ofLatEl (S ⊔ T)) x+cPair (ofLatEl (S ⊓ T)) x := InfEqLeftStep.matBd20 x S T
/-- 把cPair z x化为integratedDeg -/
theorem degTopGt (z x:L2F L):cPair z x = integratedDeg (fun S => cPair (ofLatEl S) x) z := InfEqLeftStep.degTopGt z x
/-- 改写得cPair (ofLatEl⊤) x=x.mom1 -/
theorem top3 (x:L2F L):cPair (ofLatEl ⊤) x = x.mom1 := by rw [topEqConst, matEqMul, one_mul]
/-- 用积控制两项之差 -/
theorem matTop (S T:L) (x:L2F L) :
    |cPair (ofLatEl S) x-cPair (ofLatEl T) x| ≤ radius x * √(RLat.rkDist S T) := InfEqLeftStep.matTop S T x
/-- 比较cPair在x和y处 -/
theorem matBd49 (S:L) {x y:L2F L} (h:x ≤ y):cPair (ofLatEl S) x ≤ cPair (ofLatEl S) y := InfEqLeftStep.matBd49 S h
/-- 化简得x.mom1≤y.mom1 -/
theorem cardBd15 {x y:L2F L} (h:x ≤ y):x.mom1 ≤ y.mom1 := by simpa [top3] using matBd49 ⊤ h
/-- 子模系中有IsOpp x' x -/
theorem IsOpp.symm {x x':L2F L} (h:IsOpp x x'):IsOpp x' x := (boxMidEqL _ _).trans h
/-- 推出IsOpp (a•x) (a•x') -/
theorem IsOpp.smul {x x':L2F L} (h:IsOpp x x') (a:ℝ≥0):IsOpp (a • x) (a • x') := valEqZero12 h a
/-- 把x'.rankMes化为映射 -/
theorem IsOpp.castGtNeSec {x x':L2F L} (h:IsOpp x x'):x'.rankMes = x.rankMes.map Neg.neg := InfEqLeftStep.negE h
/-- 子模系中有x'.mom1=-x.mom1 -/
theorem IsOpp.eNNRealLeBall {x x':L2F L} (h:IsOpp x x'):x'.mom1 = -x.mom1 := InfEqLeftStep.negMapEq h
/-- 验证子模系的IsCompl -/
theorem IsOpp.isComplMap {x x':L2F L} (h:IsOpp x x') {a:ℝ} (ha:x.rankMes {a} = 0) :
    IsCompl (x.step a) (x'.step (-a)) := InfEqLeftStep.isComplStep2 h ha
/-- 验证子模系的IsCompl -/
theorem IsOpp.isComplIoi {x x':L2F L} (h:IsOpp x x') (a:ℝ) :
    IsCompl (x.step a) (⨆ b ∈ Set.Ioi (-a), x'.step b) := InfEqLeftStep.isComplIoi2 h a
/-- 子模系中有IsOpp x x' -/
theorem mat166 {x x':L2F L} {D:Set ℝ} (hD:Dense D)
    (h: ∀ a ∈ D, IsCompl (x.step a) (x'.step (-a))):IsOpp x x' := InfEqLeftStep.mat166 hD h
/-- 子模系中传递IsOpp条件 -/
theorem IsOpp.comp {x x':L2F L} (h:IsOpp x x') (φ:ℝ → ℝ) (hφ:PrimesPmin φ) (hφ':PrimesPmin fun a => -φ (-a)) :
    IsOpp (comp φ hφ x) (comp _ hφ' x') := InfEqLeftStep.msMono h φ hφ hφ'
/-- 推出cPair z x+cPair z x'≤0 -/
theorem IsOpp.matNonpos {x x':L2F L} (h:IsOpp x x') (z:L2F L):cPair z x+cPair z x' ≤ 0 := matNonpos2 h z
/-- 用和刻画stepCan x x' z -/
theorem IsOpp.sEqStep {x x':L2F L} (h:IsOpp x x') (z:L2F L):stepCan x x' z ↔ cPair z x+cPair z x' = 0 :=
  InfEqLeftStep.sEqStep h z
/-- 推出stepCan x x' z↔BindD x x' z -/
theorem IsOpp.iffStepComm {x x':L2F L} (h:IsOpp x x') {z:L2F L}:stepCan x x' z ↔ BindD x x' z := h.sEqStep z
/-- 用量化式刻画PairingsAt -/
theorem IsOpp.sEqStep2 {x x':L2F L} (h:IsOpp x x') (S:L):PairingsAt x x' S ↔
    ∀ a, x.rankMes {a} = 0 → S = (S ⊓ x.step a) ⊔ (S ⊓ x'.step (-a)) := InfEqLeftStep.sEqStep2 h S
/-- 推出PairingsAt x' x S -/
theorem PairingsAt.symm {x x':L2F L} {S:L} (h:PairingsAt x x' S):PairingsAt x' x S := (add_comm _ _).trans h
/-- 子模系中有stepCan x' x z -/
theorem stepCan.symm {x x' z:L2F L} (h:stepCan x x' z):stepCan x' x z := fun a => (h a).symm
/-- 验证子模系的PairingsAt -/
theorem IsOpp.supInc {x x':L2F L} (h:IsOpp x x'):PairingsAt x x' ⊥ ∧ PairingsAt x x' ⊤ ∧
    SupClosed {S | PairingsAt x x' S} ∧ InfClosed {S | PairingsAt x x' S} ∧
    RLat.isAlgIsRing {S | PairingsAt x x' S} ⊆ {S | PairingsAt x x' S} := InfEqLeftStep.supInc h
/-- 验证L2F.comp满足PairingsAt -/
theorem IsOpp.shiftConst {x x':L2F L} (h:IsOpp x x') (φ:ℝ → ℝ) (hφ:PrimesPmin φ) (hφ':PrimesPmin fun a => -φ (-a))
    {S:L} (hS:PairingsAt x x' S):PairingsAt (L2F.comp φ hφ x) (L2F.comp _ hφ' x') S := InfEqLeftStep.shiftConst h φ hφ hφ' hS
section Shift
variable {n n' x y z:L2F L} (h:IsOpp n n')
include h
/-- 子模系中有stepCan n n' n -/
theorem IsOpp.constSmul:stepCan n n' n := h.iffStepComm.2 (matSmul h)
/-- 子模系中有stepCan n n' n' -/
theorem IsOpp.constConst:stepCan n n' n' := h.symm.constSmul.symm
/-- 环化简得stepCan n n' (const c) -/
theorem IsOpp.constA4 (c:ℝ):stepCan n n' (const c) :=
  (h.sEqStep _).2 (by rw [matEqMul, matEqMul, h.eNNRealLeBall]; ring)
/-- 推出stepCan n n' (a•x) -/
theorem IsOpp.smulStep (hx:stepCan n n' x) (a:ℝ≥0):stepCan n n' (a • x) :=
  h.iffStepComm.2 ((h.iffStepComm.1 hx).smul a)
/-- 推出stepCan n n' (APF.RMA.box x y) -/
theorem IsOpp.stepA (hx:stepCan n n' x) (hy:stepCan n n' y):stepCan n n' (APF.RMA.box x y) :=
  h.iffStepComm.2 (BindD.box h (h.iffStepComm.1 hx) (h.iffStepComm.1 hy))
/-- 验证条件集满足CAT0.ClNonemp -/
theorem IsOpp.smulStep2:CAT0.ClNonemp {z | stepCan n n' z} := by
  simpa only [h.iffStepComm] using clProj h
/-- 推出stepCan (a•n) (a•n') x -/
theorem IsOpp.smulStepH (hx:stepCan n n' x) (a:ℝ≥0):stepCan (a • n) (a • n') x :=
  (h.smul a).iffStepComm.2 ((h.iffStepComm.1 hx).stepH a)
/-- 将box值化为x -/
theorem IsOpp.xId4 (hx:stepCan n n' x):(APF.RMA.box (APF.RMA.box x n) n') = x := BindD.equivEqZero h (h.iffStepComm.1 hx)
/-- 配对将box分解为和 -/
theorem IsOpp.matE15 (hx:stepCan n n' x) (hy:stepCan n n' y):cPair n (APF.RMA.box x y) = cPair n x+cPair n y :=
  BindD.matE15 h (h.iffStepComm.1 hx) (h.iffStepComm.1 hy)
/-- 配对将box分解为和 -/
theorem IsOpp.matBd (hx:stepCan n n' x) (hz:stepCan n n' z):cPair z (APF.RMA.box x n) = cPair z x+cPair z n :=
  BindD.matBd h (h.iffStepComm.1 hx) (h.iffStepComm.1 hz)
/-- 将dist值化为dist x y -/
theorem IsOpp.distBd (hx:stepCan n n' x) (hy:stepCan n n' y):dist (APF.RMA.box x n) (APF.RMA.box y n) = dist x y :=
  BindD.distBd h (h.iffStepComm.1 hx) (h.iffStepComm.1 hy)
/-- 把box嵌套改为右结合 -/
theorem IsOpp.elimShiftEq (hx:stepCan n n' x) (hy:stepCan n n' y):(APF.RMA.box (APF.RMA.box x y) n) = (APF.RMA.box x (APF.RMA.box y n)) :=
  BindD.elimA h (h.iffStepComm.1 hx) (h.iffStepComm.1 hy)
end Shift
/-- 改写得z=z' -/
theorem IsOpp.equivEqZero {x x' z z':L2F L} (h:IsOpp x x') (hz:stepCan x x' z) (hz':stepCan x x' z')
    (e:(APF.RMA.box z x) = (APF.RMA.box z' x)):z = z' := by rw [← h.xId4 hz, e, h.xId4 hz']
section shift8
variable {L':Type*} [CRL L'] (f:L →o L') (hvAux: ∀ a, val (f a) = val a) (ht:f ⊤ = ⊤)
/-- 验证子模系的cPair -/
theorem mat18 (x y:L2F L) :
    cPair x y ≤ cPair (mapRank f hvAux ht x) (mapRank f hvAux ht y) ∧ radius (mapRank f hvAux ht x) = radius x := InfEqLeftStep.mat18 f hvAux ht x y
/-- 证明mapRank与数乘相容 -/
theorem lipschitzOneEq (t:ℝ≥0) (x:L2F L):mapRank f hvAux ht (t • x) = t • mapRank f hvAux ht x := evalIffE8 f hvAux ht t x
/-- 推出mapRank f hvAux ht 0=0 -/
theorem valEqZero47:mapRank f hvAux ht 0 = 0 := const6 f hvAux ht 0
/-- 线性组合验证LipschitzWith -/
theorem lipschitzWithA:LipschitzWith 1 (mapRank f hvAux ht) := by
  refine LipschitzWith.mk_one fun x y => (sq_le_sq₀ dist_nonneg dist_nonneg).1 ?_
  have := (mat18 f hvAux ht x y).1
  rw [intIoi, intIoi, (mat18 f hvAux ht x y).2, (mat18 f hvAux ht y x).2]
  linarith
/-- 将dist值化为dist x y -/
theorem dist50 {x y:L2F L} (h:cPair (mapRank f hvAux ht x) (mapRank f hvAux ht y) = cPair x y) :
    dist (mapRank f hvAux ht x) (mapRank f hvAux ht y) = dist x y := by
  refine (sq_eq_sq₀ dist_nonneg dist_nonneg).1 ?_
  rw [intIoi, intIoi, (mat18 f hvAux ht x y).2, (mat18 f hvAux ht y x).2, h]
/-- mapRank与box换序 -/
theorem lipschitzMatEq {x y:L2F L} (h:dist (mapRank f hvAux ht x) (mapRank f hvAux ht y) = dist x y) :
    mapRank f hvAux ht (APF.RMA.box x y) = (APF.RMA.box (mapRank f hvAux ht x) (mapRank f hvAux ht y)) :=
  boxMidEq (lipschitzWithA f hvAux ht) (lipschitzOneEq f hvAux ht) h
/-- mapRank与box换序 -/
theorem distIdEq (x y:L2F L) (h:cPair (mapRank f hvAux ht x) (mapRank f hvAux ht y) = cPair x y) :
    mapRank f hvAux ht (APF.RMA.box x y) = (APF.RMA.box (mapRank f hvAux ht x) (mapRank f hvAux ht y)) :=
  lipschitzMatEq f hvAux ht (dist50 f hvAux ht h)
/-- 将rankMeas值化为rankMeas x y -/
theorem distEq {x y:L2F L} (h:cPair (mapRank f hvAux ht x) (mapRank f hvAux ht y) ≤ cPair x y) :
    rankMeas (mapRank f hvAux ht x) (mapRank f hvAux ht y) = rankMeas x y := InfEqLeftStep.distEq f hvAux ht h
/-- 改写传递IsOpp条件 -/
theorem IsOpp.isoOfDistEq {x x':L2F L} (h:IsOpp x x') (e:dist (mapRank f hvAux ht x) (mapRank f hvAux ht x') = dist x x') :
    IsOpp (mapRank f hvAux ht x) (mapRank f hvAux ht x') := by
  rw [IsOpp, ← lipschitzMatEq f hvAux ht e, h, valEqZero47]
variable (hi: ∀ a b, f (a ⊓ b) = f a ⊓ f b)
include hi
/-- 推出Isometry (mapRank f hvAux ht) -/
theorem iso4:Isometry (mapRank f hvAux ht) := .of_dist_eq (dist30 f hvAux ht hi)
/-- 将rankMeas值化为rankMeas x y -/
theorem matMatIdEq2 (x y:L2F L):rankMeas (mapRank f hvAux ht x) (mapRank f hvAux ht y) = rankMeas x y :=
  mesE _ _ fun a b => by rw [jointIci, stepE2, stepE2, ← hi, hvAux]
/-- 将cPair值化为cPair x y -/
theorem mat92 (x y:L2F L):cPair (mapRank f hvAux ht x) (mapRank f hvAux ht y) = cPair x y :=
  mat120 (iso4 f hvAux ht hi) (valEqZero47 f hvAux ht) x y
/-- mapRank与box换序 -/
theorem rangeStepEq2 (x y:L2F L):mapRank f hvAux ht (APF.RMA.box x y) = (APF.RMA.box (mapRank f hvAux ht x) (mapRank f hvAux ht y)) :=
  lipschitzMatEq f hvAux ht (dist30 f hvAux ht hi x y)
/-- 将Set.range化为条件集 -/
theorem rangeEqStep2:Set.range (mapRank f hvAux ht) = {y | ∀ a, y.step a ∈ Set.range f} := InfEqLeftStep.rangeEqStep2 f hvAux ht hi
end shift8
/-- 以平方根项估计距离 -/
theorem distBd67 {L':Type*} [CRL L'] (f:L →o L') (C:ℝ) (hvAux ht hb) (x y:L2F L) :
    dist (stepStepGt f C hvAux ht hb x) (stepStepGt f C hvAux ht hb y) ≤ √C*dist x y := InfEqLeftStep.distBd67 f C hvAux ht hb x y
/-- 为⊥≤S给出Fact -/
instance (S:L):Fact (⊥ ≤ S) := ⟨bot_le⟩
/-- 为S≤⊤给出Fact -/
instance (S:L):Fact (S ≤ ⊤) := ⟨le_top⟩
/-- 化简得LipschitzWith 1 (rkBd b a) -/
theorem lipschitzBd (b a:L) [Fact (b ≤ a)]:LipschitzWith 1 (rkBd b a) :=
  .mk_one fun x y => (distBd67 (isLocalFld b a) 1 _ _ _ x y).trans_eq (by simp)
/-- 把mom1化为差 -/
theorem rkEqMat (b a:L) [Fact (b ≤ a)] (x:L2F L):(rkBd b a x).mom1 = cPair (ofLatEl a) x-cPair (ofLatEl b) x := InfEqLeftStep.rkEqMat x
/-- 验证maxBd4 -/
theorem maxBd4 {x y:L2F L} (h: ∀ a, 0 ≤ cPair (ofLatEl (x.step a)) y) (c:ℝ) :
    ∫ a, max (a-c) 0 ∂x.rankMes ≤ ∫ a, max (a-c) 0 ∂(APF.RMA.box x y).rankMes := InfEqLeftStep.maxBd4 h c
end L2F
end APF
end
end

/- P.M75375 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
universe u
namespace FMS
variable {R:Type} [CommRing R] {M N P:FMS.{u} R}
open RMA
section rep9
variable (φ:M.toSMS.Hom N.toSMS) (h: ∀ A:M.Sub Unit, rank (M := N) (φ.app Unit A) = rank A)
/-- 按定义，把阶梯值化为φ.app -/
@[simp] theorem coneEqApp (x:M.F) (a:ℝ):(mapF φ h x).step a = φ.app Unit (x.step a) := rfl
/-- 推出Isometry (mapF φ h) -/
theorem isoCone:Isometry (mapF φ h) := .of_dist_eq (L2F.dist30 _ _ _ φ.appE)
/-- mapF与box换序 -/
theorem coneE (x y:M.F):mapF φ h (APF.RMA.box x y) = (APF.RMA.box (mapF φ h x) (mapF φ h y)) :=
  L2F.rangeStepEq2 _ _ _ φ.appE x y
/-- 证明mapF与数乘相容 -/
theorem cone2 (t:ℝ≥0) (x:M.F):mapF φ h (t • x) = t • mapF φ h x := L2F.lipschitzOneEq _ _ _ t x
/-- 子模系中有mapF φ h 0=0 -/
theorem coneEqZero:mapF φ h 0 = 0 := L2F.valEqZero47 _ _ _
/-- 将cPair值化为cPair x y -/
theorem mat43 (x y:M.F):cPair (mapF φ h x) (mapF φ h y) = cPair x y := L2F.mat92 _ _ _ φ.appE x y
/-- 推出(mapF φ h x).rankMes=x.rankMes -/
theorem cone3 (x:M.F):(mapF φ h x).rankMes = x.rankMes := L2F.stepIdEq _ _ _ x
/-- 把mapF化为truncate -/
theorem cone6 (A:ℝ≥0) (x:M.F):mapF φ h (x.truncate A) = (mapF φ h x).truncate A := L2F.stepIteEq2 _ _ _ A x
/-- 验证mapF满足L2F.IsOpp -/
theorem cone5 {x x':M.F} (e:L2F.IsOpp x x'):L2F.IsOpp (mapF φ h x) (mapF φ h x') :=
  e.isoOfDistEq _ _ _ ((isoCone φ h).dist_eq x x')
end rep9
/-- AppD含logAbs等字段 -/
structure AppD (G:Type) [Group G] (M:FMS.{u} R) extends SMS.Action G M.toSMS where
  logAbs: ∀ g ι [Fintype ι] (S:M.Sub ι), FMS.rank (M := M) ((hom g).app ι S) = FMS.rank S
namespace AppD
variable {G:Type} [Group G] (a:AppD G M)
/-- 推出SubAppH (a.hom g) -/
theorem coneStep (g:G):SubAppH (a.hom g) := a.logAbs g
/-- 由mapF构造lmIff -/
def lmIff (g:G) (x:M.F):M.F := mapF (a.hom g) (a.logAbs g Unit) x
/-- 按定义，把阶梯值化为app -/
@[simp] theorem stepEqApp (g:G) (x:M.F) (c:ℝ):(a.lmIff g x).step c = (a.hom g).app Unit (x.step c) := rfl
/-- 逐点得a.lmIff 1 x=x -/
theorem xId9 (x:M.F):a.lmIff 1 x = x := L2F.ext (funext fun _ => a.one Unit _)
/-- 逐点核对a.lmIff的等式 -/
theorem mul47 (g h:G) (x:M.F):a.lmIff (g*h) x = a.lmIff g (a.lmIff h x) :=
  L2F.ext (funext fun _ => a.mul g h Unit _)
/-- 由smul和one_smul构造mulAct -/
abbrev mulAct:MulAction G M.F where
  smul := a.lmIff
  one_smul := a.xId9
  mul_smul := a.mul47
/-- lmIff与box换序 -/
theorem contContEq (g:G) (x y:M.F):a.lmIff g (APF.RMA.box x y) = (APF.RMA.box (a.lmIff g x) (a.lmIff g y)) := coneE _ _ x y
/-- 子模系中有a.lmIff g 0=0 -/
theorem valEqZero66 (g:G):a.lmIff g 0 = 0 := coneEqZero _ _
/-- 组合AppD数据得到comapSm -/
def comapSm {H:Type} [Group H] (f:H →* G):AppD H M := ⟨a.toAction.comapSm f, fun h => a.logAbs (f h)⟩
/-- 按定义，将lmIff写作a.lmIff值 -/
@[simp] theorem comapSm60 {H:Type} [Group H] (f:H →* G) (h:H) (x:M.F) :
    (a.comapSm f).lmIff h x = a.lmIff (f h) x := rfl
end AppD
end FMS
end APF
end
end

/- P.M26432 -/
section
open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
namespace RLat
variable {L:Type*} [Lattice L] [RLat L]
/-- 推出rel a b≤rkDist a b -/
theorem relBd10 (a b:L):rel a b ≤ rkDist a b := sub_le_sub_right (strictMonotoneLe2 le_sup_left) _
/-- 用和式控制rel -/
theorem relBd42 [OrderBot L] {J:Type*} (s:Finset J) (a:J → L) (c:L) :
    rel (s.sup a) c ≤ ∑ j ∈ s, rel (a j) c := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [relEqZero]
  | insert j s hj ih =>
    rw [Finset.sup_insert, Finset.sum_insert hj]
    exact (relBd13 _ _ _).trans (add_le_add le_rfl ih)
end RLat
namespace L2F
open RMA RLat
variable {L:Type*} [CRL L]
/-- 要求LowS含low及high -/
structure LowS (x:L2F L) (R:ℝ):Prop where
  low: ∀ a ≤ -R, x.step a = ⊤
  high: ∀ a > R, x.step a = ⊥
/-- 线性组合得LowS (x.truncate R) R -/
theorem lowEqLeft (x:L2F L) (R:ℝ≥0):LowS (x.truncate R) R where
  low a ha := by rw [stepE, ite_eq_left ha]
  high a ha := by
    rw [stepE, ite_eq_right ha.not_ge, ite_eq_right]
    exact fun h => by linarith [R.coe_nonneg]
/-- 选取b使x.step b=x.step a -/
theorem stepE19 {x:L2F L} (hx:(range x.step).Finite) (a:ℝ): ∃ b < a, x.step b = x.step a := by
  obtain ⟨b, hb, hminAux⟩ := Set.Finite.exists_minimalFor' x.step (Iio a) (hx.subset (image_subset_range _ _))
    ⟨a-1, by simp⟩
  refine ⟨b, hb, le_antisymm ?_ (x.anti (le_of_lt hb))⟩
  rw [x.left a]
  refine le_iInf₂ fun c hc => ?_
  rcases le_total b c with h | h
  · exact hminAux hc (x.anti h)
  · exact x.anti h
/-- 反证证val可积 -/
theorem intOnGtIoi {s:ℝ → L} (anti:Antitone s) {R:ℝ} (low: ∀ a ≤ -R, s a = ⊤)
    (high: ∀ a > R, s a = ⊥):IntegrableOn (fun a => a*val (s a)) (Ioi 0) ∧
      IntegrableOn (fun a => a*(totalRank L-val (s a))) (Iio 0) := by
  have hvAux:Antitone fun a => val (s a) := fun a b h => strictMonotoneLe2 (anti h)
  have hI:IntegrableOn (fun a => val (s a)) (Icc (-|R|) |R|) := (hvAux.antitoneOn _).integrableOn_isCompact isCompact_Icc
  have hR := le_abs_self R
  constructor
  · refine (hI.continuousOn_mul continuousOn_id isCompact_Icc).of_forall_sdiff_eq_zero measurableSet_Ioi fun a ha => ?_
    have: |R| < a := by
      by_contra h
      exact ha.2 ⟨by linarith [abs_nonneg R, mem_Ioi.1 ha.1], not_lt.1 h⟩
    rw [high a (hR.trans_lt this), CRL.val_bot, mul_zero]
  · have hI':IntegrableOn (fun a => totalRank L-val (s a)) (Icc (-|R|) |R|) :=
      (integrableOn_const measure_Icc_lt_top.ne).sub hI
    refine (hI'.continuousOn_mul continuousOn_id isCompact_Icc).of_forall_sdiff_eq_zero measurableSet_Iio fun a ha => ?_
    have:a < -|R| := by
      by_contra h
      exact ha.2 ⟨not_lt.1 h, by linarith [abs_nonneg R, mem_Iio.1 ha.1]⟩
    rw [low a (by linarith), totalRank, sub_self, mul_zero]
/-- 构造IsL2Fil所需见证 -/
theorem stepGt20 {x:L2F L} (hx:(range x.step).Finite) {R:ℝ} (hR:LowS x R) {f:L → L}
    (hf:Monotone f) (top:f ⊤ = ⊤) (bot:f ⊥ = ⊥):IsL2Fil fun a => f (x.step a) := by
  have anti:Antitone fun a => f (x.step a) := hf.comp_antitone x.anti
  have low: ∀ a ≤ -R, f (x.step a) = ⊤ := fun a ha => by rw [hR.low a ha, top]
  have high: ∀ a > R, f (x.step a) = ⊥ := fun a ha => by rw [hR.high a ha, bot]
  refine ⟨anti, fun a => le_antisymm (le_iInf₂ fun b hb => anti (le_of_lt hb)) ?_,
    top_le_iff.1 (le_iSup_of_le (-R) (low _ le_rfl).ge), le_bot_iff.1 (iInf_le_of_le (R+1) (high _ (by simp)).le),
    (intOnGtIoi anti low high).1, (intOnGtIoi anti low high).2⟩
  obtain ⟨b, hb, e⟩ := stepE19 hx a
  exact iInf₂_le_of_le b hb (congrArg f e).le
/-- 用indicator控制integratedRank -/
theorem iocBd4 {x y:L2F L} {R ε:ℝ} (hx:LowS x R) (hy:LowS y R)
    (h: ∀ a, rel (x.step a) (y.step a) ≤ ε) {r:ℝ} (hr:0 < r) :
    integratedRank x y r ≤ (Ioc 0 (2*R)).indicator (fun _ => 2*R*ε) r := by
  have hε:0 ≤ ε := (relNonneg _ _).trans (h 0)
  rcases le_or_gt r (2*R) with hr' | hr'
  · rw [indicator_of_mem (mem_Ioc.2 ⟨hr, hr'⟩)]
    calc integratedRank x y r ≤ ∫ a, (Ioc (-R) R).indicator (fun _ => ε) a := by
          refine integral_mono_of_nonneg (.of_forall fun a => relNonneg _ _)
            ((integrableOn_const measure_Ioc_lt_top.ne).integrable_indicator measurableSet_Ioc)
            (.of_forall fun a => ?_)
          by_cases ha:a ∈ Ioc (-R) R
          · rw [indicator_of_mem ha]
            exact (relBd _ (y.anti (by linarith))).trans (h a)
          · rw [indicator_of_notMem ha]
            refine (relEqZero ?_).le
            rcases le_or_gt a (-R) with h₁ | h₁
            · rw [hy.low (a-r) (by linarith)]; exact le_top
            · rw [hx.high a (not_le.1 fun h₂ => ha ⟨h₁, h₂⟩)]; exact bot_le
      _ = 2*R*ε := by
          rw [integral_indicator_const _ measurableSet_Ioc, Real.volume_real_Ioc_of_le (by linarith), smul_eq_mul]
          ring
  · rw [indicator_of_notMem fun (h' : r ∈ Ioc 0 (2*R)) => h'.2.not_gt hr']
    refine (integral_eq_zero_of_ae (.of_forall fun a => relEqZero ?_)).le
    rcases le_or_gt a R with h₁ | h₁
    · rw [hy.low (a-r) (by linarith)]; exact le_top
    · rw [hx.high a h₁]; exact bot_le
/-- 推出0≤integratedRank x y r -/
theorem valNonneg34 (x y:L2F L) (r:ℝ):0 ≤ integratedRank x y r := integral_nonneg fun _ => relNonneg _ _
/-- 环化简得dist x y≤√(16*R^2*ε) -/
theorem distBd35 {x y:L2F L} {R ε:ℝ} (hR:0 ≤ R) (hx:LowS x R) (hy:LowS y R)
    (h: ∀ a, rel (x.step a) (y.step a) ≤ ε) (h': ∀ a, rel (y.step a) (x.step a) ≤ ε) :
    dist x y ≤ √(16*R^2*ε) := by
  have hi:Integrable ((Ioc 0 (2*R)).indicator fun _:ℝ => 2*R*ε) :=
    (integrableOn_const measure_Ioc_lt_top.ne).integrable_indicator measurableSet_Ioc
  have hε:0 ≤ ε := (relNonneg _ _).trans (h 0)
  rw [distEqIoi]
  refine Real.sqrt_le_sqrt ?_
  calc 2 * ∫ r in Ioi (0:ℝ), (integratedRank x y r+integratedRank y x r)
      ≤ 2 * ∫ r in Ioi (0:ℝ), 2*(Ioc 0 (2*R)).indicator (fun _ => 2*R*ε) r := by
        refine mul_le_mul_of_nonneg_left (integral_mono_of_nonneg
          (.of_forall fun r => add_nonneg (valNonneg34 _ _ _) (valNonneg34 _ _ _)) (hi.const_mul 2).integrableOn
          (ae_restrict_of_forall_mem measurableSet_Ioi fun r hr => ?_)) zero_le_two
        have h₁ := iocBd4 hx hy h hr
        have h₂ := iocBd4 hy hx h' hr
        dsimp only
        linarith
    _ = 16*R^2*ε := by
        rw [integral_const_mul, integral_indicator_const _ measurableSet_Ioc,
          measureReal_restrict_apply measurableSet_Ioc, inter_eq_left.2 Ioc_subset_Ioi_self,
          Real.volume_real_Ioc_of_le (by linarith), smul_eq_mul]
        ring
/-- 由同余性证极限为零 -/
theorem tendstoGtDist2 (x:L2F L):Tendsto (fun n:ℕ => dist x (x.truncate n)) atTop (𝓝 0) := by
  have lim:Tendsto (fun n:ℕ => ∫ a, (max (|a| - n) 0)^2 ∂x.rankMes) atTop (𝓝 (∫ _, (0:ℝ) ∂x.rankMes)) := by
    refine tendsto_integral_of_dominated_convergence (fun a => a^2) (fun n => by fun_prop)
      (memLpA x).integrable_sq (fun n => .of_forall fun a => ?_) (.of_forall fun a => ?_)
    · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs a]
      exact pow_le_pow_left₀ (le_max_right _ _) (max_le (sub_le_self _ n.cast_nonneg) (abs_nonneg a)) 2
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop |a|] with n hn
      rw [max_eq_right (sub_nonpos.2 hn), sq, mul_zero]
  rw [integral_zero] at lim
  have := lim.sqrt
  rw [Real.sqrt_zero] at this
  refine this.congr fun n => ?_
  rw [← NNReal.coe_natCast n, ← distEqMax, Real.sqrt_sq dist_nonneg]
/-- 由stepE推得rangeInlBd -/
theorem rangeInlBd (x:L2F L) {δ:ℝ} (θ:ℝ) (hδ:0 < δ) (R:ℝ≥0) :
    (range ((x.discretize δ θ hδ).truncate R).step).Finite := by
  refine (((finite_Icc ⌈(-R-θ)/δ⌉ ⌈(R-θ)/δ⌉).image fun k:ℤ => x.step (θ+δ*k)).insert ⊥
    |>.insert ⊤).subset ?_
  rintro _ ⟨a, rfl⟩
  rw [stepE]
  split_ifs with h₁ h₂
  · simp
  · refine .inr (.inr ⟨⌈(a-θ)/δ⌉, ⟨Int.ceil_mono ?_, Int.ceil_mono ?_⟩, rfl⟩) <;> gcongr
    exact (not_le.1 h₁).le
  · simp
/-- 选取y满足LowS -/
theorem rangeStrictBd (x:L2F L) {ε:ℝ} (hε:0 < ε) :
    ∃ (y:L2F L) (R:ℝ≥0), (range y.step).Finite ∧ LowS y R ∧ dist x y < ε := by
  obtain ⟨n, hn⟩ := ((tendstoGtDist2 x).eventually_lt_const (half_pos hε)).exists
  have hm:0 < √(totalRank L)+1 := by positivity
  have hδ:0 < ε/2/(√(totalRank L)+1) := by positivity
  refine ⟨(x.discretize _ 0 hδ).truncate n, n, rangeInlBd x 0 hδ n, lowEqLeft _ _, ?_⟩
  have h₁ := dist_triangle x (x.truncate n) ((x.discretize _ 0 hδ).truncate n)
  have h₂ := (lipschitzGtLam (L := L) n).dist_le_mul x (x.discretize _ 0 hδ)
  have h₃ := distLeMul (θ := 0) hδ x
  have h₄:ε/2/(√(totalRank L)+1) * √(totalRank L) ≤ ε/2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hm]
    exact mul_le_mul_of_nonneg_left (by linarith) (half_pos hε).le
  rw [NNReal.coe_one, one_mul] at h₂
  linarith
/-- 选取函数f满足Monotone -/
theorem monotoneEqRel {𝒟:Set L} (top: ⊤ ∈ 𝒟) (bot: ⊥ ∈ 𝒟) (sup: ∀ a ∈ 𝒟, ∀ b ∈ 𝒟, a ⊔ b ∈ 𝒟)
    (dense: ∀ a, ∀ ε > 0, ∃ b ∈ 𝒟, rkDist a b < ε) (s:Finset L) (hs: ⊤ ∈ s) {ε:ℝ} (hε:0 < ε) :
    ∃ f:L → L, Monotone f ∧ f ⊤ = ⊤ ∧ f ⊥ = ⊥ ∧ (∀ a, f a ∈ 𝒟) ∧
      ∀ a ∈ s, rel a (f a) ≤ ε ∧ rel (f a) a ≤ ε := by
  classical
  have hcard:(1:ℝ) ≤ s.card := Nat.one_le_cast.2 (Finset.card_pos.2 ⟨_, hs⟩)
  have hε':0 < ε/s.card := by positivity
  have opTgt: ∀ a, ∃ b ∈ 𝒟, rkDist a b ≤ ε/s.card ∧ (a = ⊤ → b = ⊤) ∧ (a = ⊥ → b = ⊥) := fun a => by
    by_cases h:a = ⊤ ∨ a = ⊥
    · exact ⟨a, by rcases h with rfl | rfl <;> assumption, by rw [valEqZero30]; exact hε'.le, id, id⟩
    · obtain ⟨b, hb, hab⟩ := dense a _ hε'
      exact ⟨b, hb, hab.le, fun e => absurd (.inl e) h, fun e => absurd (.inr e) h⟩
  choose w hw mul9 sm169 mulIdentitySubmodule using opTgt
  refine ⟨fun a => (s.filter (· ≤ a)).sup w, fun a b h => Finset.sup_mono fun c hc => ?_, ?_, ?_, fun a => ?_,
    fun a ha => ⟨?_, ?_⟩⟩
  · exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hc).1, (Finset.mem_filter.1 hc).2.trans h⟩
  · exact top_le_iff.1 ((sm169 ⊤ rfl).ge.trans (Finset.le_sup (Finset.mem_filter.2 ⟨hs, le_rfl⟩)))
  · exact le_bot_iff.1 (Finset.sup_le fun c hc => (mulIdentitySubmodule c (le_bot_iff.1 (Finset.mem_filter.1 hc).2)).le)
  · exact Finset.sup_induction bot (fun a ha b hb => sup a ha b hb) fun c _ => hw c
  · calc rel a ((s.filter (· ≤ a)).sup w) ≤ rel a (w a) :=
          relBd a (Finset.le_sup (f := w) (Finset.mem_filter.2 ⟨ha, le_rfl⟩))
      _ ≤ ε/s.card := (relBd10 _ _).trans (mul9 a)
      _ ≤ ε := div_le_self hε.le hcard
  · calc rel ((s.filter (· ≤ a)).sup w) a ≤ ∑ c ∈ s.filter (· ≤ a), rel (w c) a := relBd42 _ _ _
      _ ≤ ∑ c ∈ s.filter (· ≤ a), ε/s.card := Finset.sum_le_sum fun c hc =>
          (relBd _ (Finset.mem_filter.1 hc).2).trans ((relBd10 _ _).trans (supInfCommEq c _ ▸ mul9 c))
      _ ≤ ∑ _c ∈ s, ε/s.card :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => hε'.le
      _ = ε := by rw [Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ (by positivity)]
/-- 验证条件集满足Dense -/
theorem dnsMem {𝒟:Set L} (top: ⊤ ∈ 𝒟) (bot: ⊥ ∈ 𝒟) (sup: ∀ a ∈ 𝒟, ∀ b ∈ 𝒟, a ⊔ b ∈ 𝒟)
    (dense: ∀ a, ∀ ε > 0, ∃ b ∈ 𝒟, rkDist a b < ε) :
    Dense {y:L2F L | (range y.step).Finite ∧ ∀ a, y.step a ∈ 𝒟} := by
  refine Metric.dense_iff.2 fun x ε hε => ?_
  obtain ⟨y, R, hy, hR, hxy⟩ := rangeStrictBd x (half_pos hε)
  have hpos:0 < 16*(R:ℝ)^2+1 := by positivity
  have hη:0 < (ε/2)^2/(16*(R:ℝ)^2+1) := by positivity
  obtain ⟨f, mono, ftop, isForm_5, hf, opTgt⟩ := monotoneEqRel top bot sup dense hy.toFinset
    (hy.mem_toFinset.2 ⟨-R, hR.low _ le_rfl⟩) hη
  let z:L2F L := ofIsFil _ (stepGt20 hy hR mono ftop isForm_5)
  have hz:LowS z R := ⟨fun a ha => (congrArg f (hR.low a ha)).trans ftop,
    fun a ha => (congrArg f (hR.high a ha)).trans isForm_5⟩
  have hyz:dist y z ≤ ε/2 := by
    refine (distBd35 R.coe_nonneg hR hz (fun a => (opTgt _ (hy.mem_toFinset.2 ⟨a, rfl⟩)).1)
      fun a => (opTgt _ (hy.mem_toFinset.2 ⟨a, rfl⟩)).2).trans (Real.sqrt_le_iff.2 ⟨(half_pos hε).le, ?_⟩)
    rw [← mul_div_assoc, div_le_iff₀ hpos]
    nlinarith [sq_nonneg (ε/2)]
  refine ⟨z, ?_, (hy.image f).subset (by rintro _ ⟨a, rfl⟩; exact ⟨_, ⟨a, rfl⟩, rfl⟩), fun a => hf _⟩
  rw [Metric.mem_ball, dist_comm]
  linarith [dist_triangle x y z]
/-- 改写证阶梯值属于下确界 -/
theorem stepInf (x y:L2F L) (c:ℝ) :
    (APF.RMA.box x y).step c ∈ sInf '' 𝒫 (sSup '' 𝒫 image2 (· ⊓ ·) (range x.step) (range y.step)) := by
  refine ⟨(fun c' => ⨆ a, x.step a ⊓ y.step (c'-a)) '' Iio c, ?_, by rw [stepEqIcc, sInf_image]⟩
  rintro _ ⟨c', -, rfl⟩
  refine ⟨range fun a => x.step a ⊓ y.step (c'-a), ?_, rfl⟩
  rintro _ ⟨a, rfl⟩
  exact mem_image2_of_mem (mem_range_self _) (mem_range_self _)
/-- 验证rangeStep4 -/
theorem rangeStep4 {x y:L2F L} (hx:(range x.step).Finite) (hy:(range y.step).Finite) :
    (range (APF.RMA.box x y).step).Finite :=
  ((((hx.image2 _ hy).powerset.image _).powerset).image _).subset (range_subset_iff.2 (stepInf x y))
/-- 推出(APF.RMA.box x y).step c∈𝒟 -/
theorem stepMem {𝒟:Set L} (sup: ∀ s:Set L, s.Finite → s ⊆ 𝒟 → sSup s ∈ 𝒟)
    (inf: ∀ s:Set L, s.Finite → s ⊆ 𝒟 → sInf s ∈ 𝒟) {x y:L2F L} (hx:(range x.step).Finite)
    (hy:(range y.step).Finite) (hx': ∀ a, x.step a ∈ 𝒟) (hy': ∀ a, y.step a ∈ 𝒟) (c:ℝ) :
    (APF.RMA.box x y).step c ∈ 𝒟 := by
  have fin := hx.image2 (· ⊓ ·) hy
  have relBd6:image2 (· ⊓ ·) (range x.step) (range y.step) ⊆ 𝒟 := by
    rintro _ ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩
    have := inf {x.step a, y.step b} (toFinite _) (insert_subset (hx' a) (singleton_subset_iff.2 (hy' b)))
    rwa [sInf_pair] at this
  obtain ⟨s, hs, e⟩ := stepInf x y c
  rw [← e]
  refine inf s ((fin.powerset.image _).subset hs) fun b hb => ?_
  obtain ⟨t, ht, rfl⟩ := hs hb
  exact sup t (fin.subset ht) (Subset.trans ht relBd6)
end L2F
end APF
end
end

/- P.M52918 -/
section
open Filter Topology
open scoped ENNReal
noncomputable section
namespace APF
universe u
namespace SMS
variable {R:Type} [CommRing R] {M N:SMS.{u} R} {ι:Type} [hι:Fintype ι]
/-- 要求SubBotInfApp含bot及下确界 -/
structure SubBotInfApp (C: ∀ (ι:Type) [Fintype ι], Set (M.Sub ι)):Prop where
  bot: ∀ ι [Fintype ι], ⊥ ∈ C ι
  inf: ∀ {ι} [Fintype ι] {A B}, A ∈ C ι → B ∈ C ι → A ⊓ B ∈ C ι
  sup: ∀ {ι} [Fintype ι] {A B}, A ∈ C ι → B ∈ C ι → A ⊔ B ∈ C ι
  map: ∀ {ι κ} [Fintype ι] [Fintype κ] (t:Matrix κ ι R) {A}, A ∈ C ι → A.map t ∈ C κ
  comap: ∀ {ι κ} [Fintype ι] [Fintype κ] (t:Matrix κ ι R) {B}, B ∈ C κ → B.comap t ∈ C ι
/-- 构造SubBotInfApp所需见证 -/
theorem botInfGt (𝒰:Set (M.Sub Unit)):SubBotInfApp fun ι _ => {A | GeneratedBy 𝒰 ι A} :=
  ⟨fun ι _ => .bot ι, .inf, .sup, fun t _ => .map t, fun t _ => .comap t⟩
namespace SubBotInfApp
variable {C: ∀ (ι:Type) [Fintype ι], Set (M.Sub ι)}
/-- 用A∈C ι刻画量化式 -/
theorem rHIffBind (A:M.Sub ι):(∃ h:A.1 ∈ M.D ι, ∀ [Fintype ι], (⟨A.1, h⟩:M.Sub ι) ∈ C ι) ↔ A ∈ C ι :=
  ⟨fun ⟨_, h⟩ => h, fun h => ⟨A.2, fun [inst:Fintype ι] => by cases Subsingleton.elim inst hι; exact h⟩⟩
variable (h:SubBotInfApp C)
include h
/-- 构造SmBotInfBotMem所需见证 -/
theorem rangeGt:SmBotInfBotMem R M.W fun ι => {A | ∃ h:A ∈ M.D ι, ∀ [Fintype ι], (⟨A, h⟩:M.Sub ι) ∈ C ι} where
  bot_mem ι _ := (rHIffBind ⊥).2 (h.bot ι)
  inf_mem := fun {_ _ A B} ⟨a, ha⟩ ⟨b, hb⟩ => (rHIffBind (⟨A, a⟩ ⊓ ⟨B, b⟩)).2 (h.inf ha hb)
  sup_mem := fun {_ _ A B} ⟨a, ha⟩ ⟨b, hb⟩ => (rHIffBind (⟨A, a⟩ ⊔ ⟨B, b⟩)).2 (h.sup ha hb)
  map_mem := fun t A ⟨a, ha⟩ => (rHIffBind (Sub.map t ⟨A, a⟩)).2 (h.map t ha)
  aMemComap := fun t A ⟨a, ha⟩ => (rHIffBind (Sub.comap t ⟨A, a⟩)).2 (h.comap t ha)
/-- 由SMS.srMap构造liEqInl -/
def liEqInl:SMS.{u} R :=
  SMS.srMap M.W (fun ι => {A | ∃ h:A ∈ M.D ι, ∀ [Fintype ι], (⟨A, h⟩:M.Sub ι) ∈ C ι}) h.rangeGt
/-- 由app构造mvPId12 -/
def mvPId12:h.liEqInl.Hom M where
  app _ _ :=
    { toFun A := ⟨A.1, A.2.1⟩
      map_sup' _ _ := rfl
      map_inf' _ _ := rfl
      map_top' := rfl
      map_bot' := rfl }
  app_map _ _ := rfl
  app_comap _ _ := rfl
/-- 按定义，将range值化为C ι -/
theorem range16:Set.range (h.mvPId12.app ι) = C ι :=
  Set.ext fun A => ⟨fun ⟨B, e⟩ => e ▸ B.2.2, fun hA => ⟨⟨A.1, (rHIffBind A).2 hA⟩, rfl⟩⟩
/-- 对hA归纳得A∈C ι -/
theorem aMem15 {𝒰:Set (M.Sub Unit)} (hU:𝒰 ⊆ C Unit) {A:M.Sub ι} (hA:GeneratedBy 𝒰 ι A):A ∈ C ι := by
  induction hA with
  | gen a => exact hU a
  | bot => exact h.bot _
  | inf _ _ a b => exact h.inf a b
  | sup _ _ a b => exact h.sup a b
  | map t _ a => exact h.map t a
  | comap t _ a => exact h.comap t a
/-- 由A和B构造lift -/
def lift (φ:N.Hom M) (hφ: ∀ ι [Fintype ι] A, φ.app ι A ∈ C ι):N.Hom h.liEqInl where
  app ι _ :=
    { toFun A := ⟨(φ.app ι A).1, (rHIffBind _).2 (hφ ι A)⟩
      map_sup' A B := Subtype.ext (congrArg Subtype.val (φ.appE3 A B) :)
      map_inf' A B := Subtype.ext (congrArg Subtype.val (φ.appE A B) :)
      map_top' := Subtype.ext (congrArg Subtype.val (φ.appEqTop (ι := ι)) :)
      map_bot' := Subtype.ext (congrArg Subtype.val (φ.appEqBot (ι := ι)) :) }
  app_map t A := Subtype.ext (congrArg Subtype.val (φ.app_map t A) :)
  app_comap t A := Subtype.ext (congrArg Subtype.val (φ.app_comap t A) :)
end SubBotInfApp
/-- 构造SubBotInfApp所需见证 -/
theorem Hom.appGt2 (φ:M.Hom N) (𝒱:Set (M.Sub Unit)) :
    SubBotInfApp fun ι _ => {B | ∃ A, GeneratedBy 𝒱 ι A ∧ φ.app ι A = B} where
  bot ι _ := ⟨⊥, .bot ι, φ.appEqBot⟩
  inf := fun ⟨A, a, e⟩ ⟨B, b, e'⟩ => ⟨_, a.inf b, e ▸ e' ▸ φ.appE A B⟩
  sup := fun ⟨A, a, e⟩ ⟨B, b, e'⟩ => ⟨_, a.sup b, e ▸ e' ▸ φ.appE3 A B⟩
  map := fun t _ ⟨A, a, e⟩ => ⟨_, a.map t, e ▸ φ.app_map t A⟩
  comap := fun t _ ⟨A, a, e⟩ => ⟨_, a.comap t, e ▸ φ.app_comap t A⟩
/-- 选取A满足GeneratedBy -/
theorem Hom.pow17 (φ:M.Hom N) {𝒱:Set (M.Sub Unit)} {𝒰:Set (N.Sub Unit)}
    (h: ∀ U ∈ 𝒰, ∃ V ∈ 𝒱, φ.app Unit V = U) {B:N.Sub ι} (hB:GeneratedBy 𝒰 ι B) :
    ∃ A, GeneratedBy 𝒱 ι A ∧ φ.app ι A = B :=
  (φ.appGt2 𝒱).aMem15 (fun U hU => let ⟨V, hV, e⟩ := h U hU; ⟨V, .gen hV, e⟩) hB
end SMS
namespace FMS
variable {R:Type} [CommRing R] {M:FMS.{u} R} {ι:Type} [Fintype ι]
variable {C: ∀ (ι:Type) [Fintype ι], Set (M.Sub ι)}
/-- 构造SMS.SubBotInfApp所需见证 -/
theorem smsGt3 (h:SMS.SubBotInfApp C):SMS.SubBotInfApp fun ι _ => RLat.isAlgIsRing (L := M.Sub ι) (C ι) where
  bot ι _ := RLat.sInc2 _ (h.bot ι)
  inf a b := RLat.infCl (fun _ a _ b => h.inf a b) a b
  sup a b := RLat.supCl (fun _ a _ b => h.sup a b) a b
  map t A a ε hε := let ⟨B, hB, d⟩ := a ε hε; ⟨B.map t, h.map t hB, (subBd7 t A B).trans_lt d⟩
  comap t A a ε hε := let ⟨B, hB, d⟩ := a ε hε; ⟨B.comap t, h.comap t hB, (comapSmBd t A B).trans_lt d⟩
/-- 由单调性验证SMSMap2 -/
theorem relGt (h:SMS.SubBotInfApp C) :
    SMSMap2 h.liEqInl fun A B => M.rel (h.mvPId12.app _ A) (h.mvPId12.app _ B) where
  relEqZero l := M.rel_eq_zero_of_le (h.mvPId12.mono l)
  hRelE A B := by rw [h.mvPId12.appE, M.rel_inf]
  rel_add l l' := M.rel_add (h.mvPId12.mono l) (h.mvPId12.mono l')
  rel_map t A B := by rw [h.mvPId12.appE3, h.mvPId12.app_map, h.mvPId12.app_comap, M.rel_map]
/-- 改写得B∈RLat.isAlgIsRing s -/
theorem bMem5 {s:Set (M.Sub ι)} {A:ℕ → M.Sub ι} {B:M.Sub ι} (hA: ∀ n, A n ∈ s)
    (h:Tendsto (fun n => M.rel (A n) B+M.rel B (A n)) atTop (𝓝 0)):B ∈ RLat.isAlgIsRing s := fun ε hε => by
  obtain ⟨n, hn⟩ := (h.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hε))).exists
  refine ⟨A n, hA n, ?_⟩
  rw [relEqReal2, relEqReal2, ← ENNReal.ofReal_add (RLat.relNonneg ..) (RLat.relNonneg ..),
    ENNReal.ofReal_lt_ofReal_iff hε] at hn
  rwa [RLat.supInfCommEq, RLat.rel2]
/-- 构造StrictMap2所需见证 -/
theorem subRel (h:SMS.SubBotInfApp C) (hc: ∀ ι [Fintype ι], RLat.isAlgIsRing (L := M.Sub ι) (C ι) ⊆ C ι):StrictMap2
    (MSys.srMap h.liEqInl (fun A B => M.rel (h.mvPId12.app _ A) (h.mvPId12.app _ B)) (relGt h)) where
  strict e := M.strict e
  complete := MSys.cauchyNhds fun ι _ A hA => by
    obtain ⟨B, hB⟩ := M.complete.exLimSig (fun n => h.mvPId12.app ι (A n)) hA
    obtain ⟨B', rfl⟩ := h.range16.ge (hc ι (bMem5 (fun n => h.range16.le ⟨A n, rfl⟩) hB))
    exact ⟨B', hB⟩
  fin := M.fin
end FMS
end APF
end
end

/- P.M58993 -/
section
open scoped ENNReal
noncomputable section
namespace APF
universe u
namespace SMS
variable {R:Type} [CommRing R]
/-- 将comap的底元值化为comap -/
theorem Sub.sub33 {M:SMS.{u} R} {ι κ μ:Type} [Fintype ι] [Fintype κ] [Fintype μ] (p:Matrix ι μ R)
    (k:Matrix κ μ R):Sub.comap (Matrix.fromRows p k) (⊥ : M.Sub _) = Sub.comap k ⊥ ⊓ Sub.comap p ⊥ :=
  Sub.ext fun x => by
    simp only [Sub.subMatEq, Submodule.mem_inf, Sub.sysActIff, Sub.subEqBot3, Submodule.mem_bot, arEqElim,
      funext_iff, Sum.forall, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, and_comm]
/-- 使φ.app与A相等 -/
theorem algEqDep (M N:SMS.{u} R): ∃ (P:SMS.{u} R) (φ:P.Hom M) (ψ:P.Hom N),
    ∀ (A:M.Sub Unit) (B:N.Sub Unit), ∃ C, φ.app Unit C = A ∧ ψ.app Unit C = B := by
  obtain ⟨φ, hφ⟩ := app19 (N := fun b => cond b M N) true
  obtain ⟨ψ, hψ⟩ := app19 (N := fun b => cond b M N) false
  exact ⟨_, φ, ψ, fun A B => ⟨prodSubmsSub (M := fun b => cond b M N) (Bool.rec B A), hφ _ _, hψ _ _⟩⟩
end SMS
namespace FMS
open SMS
variable {R:Type} [CommRing R] {M N:FMS.{u} R} {ι κ μ:Type} [Fintype ι] [Fintype κ] [Fintype μ]
/-- 将rank的底元值化为rank -/
theorem subEqMat (S:M.Sub μ) (p:Matrix ι μ R) (k:Matrix κ μ R) :
    rank ((S ⊓ Sub.comap k ⊥).map p:M.Sub ι) =
      rank (S.map (Matrix.fromRows p k):M.Sub _)-rank (S.map k:M.Sub κ) := by
  have h₁ := rankMapKer k S
  have h₂ := rankMapKer (Matrix.fromRows p k) S
  have h₃ := rankMapKer p (S ⊓ Sub.comap k ⊥)
  rw [Sub.sub33, ← inf_assoc] at h₂
  linarith
/-- 把映射化为上确界 -/
theorem subE61 (t:Matrix κ (Unit × ι) R) (U:ι → M.Sub Unit) :
    (Sub.pi U).map t = (⨆ i, Sub.colImage (fun k => t k ((), i)) (U i):M.Sub κ) :=
  (sms2 (Matrix.of fun k i => t k ((), i)) U).symm
section Tagged
variable {T:Type} {U:Option T → M.Sub Unit} {V:Option T → N.Sub Unit} (hU:U none = ⊤) (hV:V none = ⊤)
  (h: ∀ {ι κ:Type} [Fintype ι] [Fintype κ] (a:ι → Option T) (t:Matrix κ ι R),
    rank (M := M) (⨆ i, Sub.colImage (fun k => t k i) (U (a i))) = rank (M := N) (⨆ i, Sub.colImage (fun k => t k i) (V (a i))))
include hU hV h
/-- 分情形，将rank化为秩 -/
theorem appTag {P:SMS.{u} R} (φ:P.Hom M.toSMS) (ψ:P.Hom N.toSMS) {W:Option T → P.Sub Unit}
    (hφ: ∀ j, φ.app Unit (W j) = U j) (hψ: ∀ j, ψ.app Unit (W j) = V j) {A:P.Sub ι}
    (hA:GeneratedBy (Set.range W) ι A):rank (M := N) (ψ.app ι A) = rank (M := M) (φ.app ι A) := by
  obtain ⟨n, m, S, k, p, hS, rfl⟩ := hA.subEqSubmSys
  have tag: ∀ i, ∃ j, φ.app Unit (S i) = U j ∧ ψ.app Unit (S i) = V j := fun i => by
    rcases hS i with ⟨j, e⟩ | e
    · exact ⟨j, e ▸ hφ j, e ▸ hψ j⟩
    · exact ⟨none, by rw [e, φ.appEqTop, hU], by rw [e, ψ.appEqTop, hV]⟩
  choose a ha ha' using tag
  simp only [Hom.app_map, Hom.appE, Hom.app_comap, Hom.appEqBot, Hom.appEqSub, ha, ha', subEqMat,
    subE61]
  exact congrArg₂ (· - ·) (h a (Matrix.of fun r i => Matrix.fromRows p k r ((), i))).symm
    (h a (Matrix.of fun r i => k r ((), i))).symm
/-- 选取χ满足SubAppH -/
theorem subRange (hgen: ∀ (ι:Type) [Fintype ι],
      RLat.isAlgIsRing (L := M.Sub ι) {A | GeneratedBy (Set.range U) ι A} = Set.univ) :
    ∃ χ:M.toSMS.Hom N.toSMS, (∀ j, χ.app Unit (U j) = V j) ∧ SubAppH χ := by
  obtain ⟨P, φ, ψ, pair⟩ := algEqDep M.toSMS N.toSMS
  choose W hφ hψ using fun j => pair (U j) (V j)
  have unifEqRoot := botInfGt (Set.range W)
  have word: ∀ ι [Fintype ι] A, GeneratedBy (Set.range W) ι (unifEqRoot.mvPId12.app ι A) := fun ι _ A =>
    unifEqRoot.range16.le ⟨A, rfl⟩
  have dense:Hom.OverVal2 (N := M.toMSys) (φ.comp unifEqRoot.mvPId12) := fun ι _ B ε hε => by
    obtain ⟨δ, hδ, hMvPEqMul⟩: ∃ δ:ℝ, 0 < δ ∧ ENNReal.ofReal δ < ε := by
      obtain ⟨δ, -, h₁, h₂⟩ := ENNReal.lt_iff_exists_real_btwn.1 hε
      exact ⟨δ, ENNReal.ofReal_pos.1 h₁, h₂⟩
    obtain ⟨A, hA, d⟩ := (hgen ι).ge (Set.mem_univ B) δ hδ
    obtain ⟨A', hA', rfl⟩ := φ.pow17 (𝒱 := Set.range W) (by rintro _ ⟨j, rfl⟩; exact ⟨_, ⟨j, rfl⟩, hφ j⟩) hA
    obtain ⟨A'', rfl⟩ := unifEqRoot.range16.ge hA'
    refine ⟨A'', lt_trans ?_ hMvPEqMul⟩
    rw [relEqReal2, relEqReal2, ← ENNReal.ofReal_add (RLat.relNonneg ..) (RLat.relNonneg ..),
      ENNReal.ofReal_lt_ofReal_iff hδ, ← RLat.rel2, RLat.supInfCommEq]
    exact d
  have statement_eq_proof_type: ∀ ι [Fintype ι] A B, N.rel ((ψ.comp unifEqRoot.mvPId12).app ι A) ((ψ.comp unifEqRoot.mvPId12).app ι B) =
      (1:NNReal)*M.rel ((φ.comp unifEqRoot.mvPId12).app ι A) ((φ.comp unifEqRoot.mvPId12).app ι B) := fun ι _ A B => by
    rw [ENNReal.coe_one, one_mul, relEqReal2, relEqReal2, RLat.rel, RLat.rel, ← Hom.appE,
      ← Hom.appE]
    simp only [subCardEq, Hom.app10, appTag hU hV h φ ψ hφ hψ (word ι _)]
  obtain ⟨χ, ⟨ext, rel⟩, -⟩ := Hom.OverVal2.castEqLast (N := M.toCMS) (P := N.toCMS) dense (ψ.comp unifEqRoot.mvPId12) 1 statement_eq_proof_type
  refine ⟨χ, fun j => ?_, coneSub fun ι _ A B => by rw [rel, ENNReal.coe_one, one_mul]⟩
  obtain ⟨A, hA⟩ := unifEqRoot.range16.ge (GeneratedBy.gen ⟨j, rfl⟩)
  have := ext Unit A
  rwa [Hom.app10, Hom.app10, hA, hφ, hψ] at this
end Tagged
end FMS
end APF
end
end

/- P.M23373 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
universe u
namespace FMS
variable {R:Type} [CommRing R]
/-- 取可任意逼近的元素 -/
def genCl (M:FMS.{u} R) (𝒰:Set (M.Sub Unit)) (ι:Type) [Fintype ι]:Set (M.Sub ι) :=
  {A | ∀ ε > 0, ∃ B, SMS.GeneratedBy 𝒰 ι B ∧ RLat.rkDist A B < ε}
/-- 验证子模系的SmBotInfBotMem -/
theorem subGt33 (M:FMS.{u} R) (𝒰:Set (M.Sub Unit)):SmBotInfBotMem R M.W
    fun ι => {A | ∃ h:A ∈ M.D ι, ∀ [Fintype ι], (⟨A, h⟩:M.Sub ι) ∈ M.genCl 𝒰 ι} :=
  (smsGt3 (SMS.botInfGt 𝒰)).rangeGt
/-- 由SMS.srMap构造submSys21 -/
def submSys21 (M:FMS.{u} R) (𝒰:Set (M.Sub Unit)):SMS.{u} R :=
  SMS.srMap M.W (fun ι => {A | ∃ h:A ∈ M.D ι, ∀ [Fintype ι], (⟨A, h⟩:M.Sub ι) ∈ M.genCl 𝒰 ι}) (subGt33 M 𝒰)
/-- 验证子模系的SMSMap2 -/
theorem smsGtRel5 (M:FMS.{u} R) (𝒰:Set (M.Sub Unit)) :
    SMSMap2 (submSys21 M 𝒰) fun A B => M.rel (⟨A.1, A.2.1⟩:M.Sub _) ⟨B.1, B.2.1⟩ :=
  relGt (smsGt3 (SMS.botInfGt 𝒰))
/-- 验证子模系的StrictMap2 -/
theorem smsGtRel7 (M:FMS.{u} R) (𝒰:Set (M.Sub Unit)):StrictMap2
    (MSys.srMap (submSys21 M 𝒰) (fun A B => M.rel (⟨A.1, A.2.1⟩:M.Sub _) ⟨B.1, B.2.1⟩) (smsGtRel5 M 𝒰)) :=
  subRel (smsGt3 (SMS.botInfGt 𝒰)) fun _ _ => (RLat.sAntisymmEq _).le
/-- 由FMS.srMap构造gen -/
def gen (M:FMS.{u} R) (𝒰:Set (M.Sub Unit)):FMS.{u} R := FMS.srMap
  (MSys.srMap (submSys21 M 𝒰) (fun A B => M.rel (⟨A.1, A.2.1⟩:M.Sub _) ⟨B.1, B.2.1⟩) (smsGtRel5 M 𝒰))
  (smsGtRel7 M 𝒰)
/-- 由app构造gen3 -/
def gen3 (M:FMS.{u} R) (𝒰:Set (M.Sub Unit)):(M.gen 𝒰).toSMS.Hom M.toSMS where
  app _ι _ :=
    { toFun A := ⟨A.1, A.2.1⟩
      map_sup' _ _ := rfl
      map_inf' _ _ := rfl
      map_top' := rfl
      map_bot' := rfl }
  app_map _ _ := rfl
  app_comap _ _ := rfl
section Gen
variable {M:FMS.{u} R} {𝒰:Set (M.Sub Unit)} {ι κ:Type} [Fintype ι] [Fintype κ]
/-- 按定义得SubAppH (M.gen3 𝒰) -/
theorem genA4:SubAppH (M.gen3 𝒰) := fun _ _ _ => rfl
/-- 推出A∈M.genCl 𝒰 ι -/
theorem aMem7 {A:M.Sub ι} (h:SMS.GeneratedBy 𝒰 ι A):A ∈ M.genCl 𝒰 ι := RLat.sInc2 {B : M.Sub ι | SMS.GeneratedBy 𝒰 ι B} h
/-- 把值域化为M.genCl -/
theorem range31:Set.range ((M.gen3 𝒰).app ι) = M.genCl 𝒰 ι :=
  (smsGt3 (SMS.botInfGt 𝒰)).range16
/-- 选取V实现app等式 -/
private theorem genEqU: ∀ U ∈ 𝒰, ∃ V ∈ (M.gen3 𝒰).app Unit ⁻¹' 𝒰, (M.gen3 𝒰).app Unit V = U := by
  intro U hU
  obtain ⟨V, rfl⟩ := range31.ge (aMem7 (.gen hU))
  exact ⟨V, hU, rfl⟩
/-- 按定义，把genCl化为Set.univ -/
theorem genEqUniv2:(M.gen 𝒰).genCl ((M.gen3 𝒰).app Unit ⁻¹' 𝒰) ι = Set.univ :=
  Set.eq_univ_of_forall fun A ε hε => by
    obtain ⟨B, hB, d⟩ := range31.le ⟨A, rfl⟩ ε hε
    obtain ⟨B', hB', rfl⟩ := (M.gen3 𝒰).pow17 genEqU hB
    exact ⟨B', hB', by rwa [genA4.inrLeCard] at d⟩
/-- RLat.isAlgIsRing包含于M.genCl -/
theorem genCl.nontrivialProd:RLat.isAlgIsRing (M.genCl 𝒰 ι) ⊆ M.genCl 𝒰 ι := (RLat.sAntisymmEq {B : M.Sub ι | SMS.GeneratedBy 𝒰 ι B}).le
/-- M.genCl包含于M.genCl -/
theorem genCl.mono {𝒱:Set (M.Sub Unit)} (h:𝒰 ⊆ M.genCl 𝒱 Unit):M.genCl 𝒰 ι ⊆ M.genCl 𝒱 ι := fun _ hA =>
  genCl.nontrivialProd fun ε hε =>
    let ⟨B, hB, d⟩ := hA ε hε
    ⟨B, (smsGt3 (SMS.botInfGt 𝒱)).aMem15 h hB, d⟩
/-- 推出φ.app ι A∈N.genCl 𝒱 ι -/
theorem genCl.eNNRealId {N:FMS.{u} R} {φ:M.toSMS.Hom N.toSMS} (hφ:SubAppH φ) {𝒱:Set (N.Sub Unit)}
    (h: ∀ U ∈ 𝒰, φ.app Unit U ∈ N.genCl 𝒱 Unit) {A:M.Sub ι} (hA:A ∈ M.genCl 𝒰 ι):φ.app ι A ∈ N.genCl 𝒱 ι :=
  genCl.mono (𝒰 := φ.app Unit '' 𝒰) (Set.forall_mem_image.2 h) fun ε hε =>
    let ⟨B, hB, d⟩ := hA ε hε
    ⟨_, φ.matNeAbs (fun _ hU => .gen (Set.mem_image_of_mem _ hU)) hB, (hφ.inrLeCard A B).trans_lt d⟩
/-- 改写得φ.app ι A=ψ.app ι A -/
theorem genCl.app13 {N:FMS.{u} R} {φ ψ:M.toSMS.Hom N.toSMS} (hφ:SubAppH φ) (hψ:SubAppH ψ)
    (h: ∀ U ∈ 𝒰, φ.app Unit U = ψ.app Unit U) {A:M.Sub ι} (hA:A ∈ M.genCl 𝒰 ι):φ.app ι A = ψ.app ι A := by
  refine RLat.aEqB5 (L := N.Sub ι) (le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (RLat.valNonneg8 ..))
  obtain ⟨B, hB, d⟩ := hA (ε/2) (half_pos hε)
  have triA := RLat.relBd4 (L := N.Sub ι) (φ.app ι A) (φ.app ι B) (ψ.app ι A)
  rw [hφ.inrLeCard, φ.app15 h hB, hψ.inrLeCard, RLat.supInfCommEq B] at triA
  linarith
/-- 将Set.range化为条件集 -/
theorem rangeEqStep :
    Set.range (mapF (M.gen3 𝒰) (genA4 Unit)) = {y | ∀ a, y.step a ∈ M.genCl 𝒰 Unit} := by
  rw [← range31]
  exact L2F.rangeEqStep2 _ (genA4 Unit) (M.gen3 𝒰).appEqTop (M.gen3 𝒰).appE
/-- 选取b实现app等式 -/
theorem AppD.appE2 {G:Type} [Group G] (a:AppD G M) (h: ∀ g, ∀ U ∈ 𝒰, (a.hom g).app Unit U ∈ M.genCl 𝒰 Unit) :
    ∃ b:AppD G (M.gen 𝒰), ∀ g ι [Fintype ι] A,
      (M.gen3 𝒰).app ι ((b.hom g).app ι A) = (a.hom g).app ι ((M.gen3 𝒰).app ι A) := by
  let b:G → (M.gen 𝒰).toSMS.Hom (M.gen 𝒰).toSMS := fun g =>
    (smsGt3 (SMS.botInfGt 𝒰)).lift ((a.hom g).comp (M.gen3 𝒰)) fun _ _ A =>
      genCl.eNNRealId (a.coneStep g) (h g) (range31.le (Set.mem_range_self A))
  have hb: ∀ g ι [Fintype ι] A,
      (M.gen3 𝒰).app ι ((b g).app ι A) = (a.hom g).app ι ((M.gen3 𝒰).app ι A) := fun _ _ _ _ => rfl
  refine ⟨⟨⟨b, fun ι _ A => genA4.injMap ?_, fun g g' ι _ A => genA4.injMap ?_⟩,
    fun g ι _ A => ?_⟩, hb⟩
  · rw [hb, a.one]
  · rw [hb, hb, hb, a.mul]
  · rw [← genA4, hb, a.logAbs, genA4]
end Gen
/-- 使φ.app与V j相等 -/
theorem toRingEqMap {T:Type} (M N:FMS.{u} R) (U:Option T → M.Sub Unit) (V:Option T → N.Sub Unit)
    (hU:U none = ⊤) (hV:V none = ⊤) (hgen: ∀ (ι:Type) [Fintype ι], M.genCl (Set.range U) ι = Set.univ)
    (h: ∀ {ι κ:Type} [Fintype ι] [Fintype κ] (a:ι → Option T) (t:Matrix κ ι R),
      rank (M := M) (⨆ i, SMS.Sub.colImage (fun k => t k i) (U (a i))) =
      rank (M := N) (⨆ i, SMS.Sub.colImage (fun k => t k i) (V (a i)))) :
    ∃ φ:M.toSMS.Hom N.toSMS, (∀ j, φ.app Unit (U j) = V j) ∧
      ∀ (ι:Type) [Fintype ι] (A:M.Sub ι), rank (M := N) (φ.app ι A) = rank A :=
  subRange hU hV h hgen
/-- 用外延性得φ=ψ -/
theorem smsAppEq {M N:FMS.{u} R} {𝒰:Set (M.Sub Unit)} (hgen: ∀ (ι:Type) [Fintype ι], M.genCl 𝒰 ι = Set.univ)
    {φ ψ:M.toSMS.Hom N.toSMS} (hφ:SubAppH φ) (hψ:SubAppH ψ) (h: ∀ U ∈ 𝒰, φ.app Unit U = ψ.app Unit U) :
    φ = ψ := SMS.Hom.ext fun ι _ _ => genCl.app13 hφ hψ h (by rw [hgen]; trivial)
/-- 选取b实现app等式 -/
theorem subEqApp {T G:Type} [Group G] [MulAction G T] (M:FMS.{u} R) (U:T → M.Sub Unit)
    (hgen: ∀ (ι:Type) [Fintype ι], M.genCl (Set.range U) ι = Set.univ)
    (h: ∀ (g:G) {ι κ:Type} [Fintype ι] [Fintype κ] (a:ι → Option T) (t:Matrix κ ι R),
      rank (M := M) (⨆ i, SMS.Sub.colImage (fun k => t k i) ((a i).elim ⊤ U)) =
      rank (M := M) (⨆ i, SMS.Sub.colImage (fun k => t k i) ((a i).elim ⊤ fun j => U (g • j)))) :
    ∃ b:AppD G M, ∀ g j, (b.hom g).app Unit (U j) = U (g • j) := by
  have gen: ∀ (ι:Type) [Fintype ι], M.genCl (Set.range fun o:Option T => o.elim ⊤ U) ι = Set.univ := fun ι _ =>
    Set.eq_univ_of_univ_subset ((hgen ι).ge.trans (genCl.mono (Set.range_subset_iff.2 fun j =>
      aMem7 (.gen ⟨some j, rfl⟩))))
  choose φ hφ comapBdL using fun g:G => toRingEqMap M M (fun o => o.elim ⊤ U) (fun o => o.elim ⊤ fun j => U (g • j))
    rfl rfl gen (h g)
  have app: ∀ g j, (φ g).app Unit (U j) = U (g • j) := fun g j => hφ g (some j)
  have one:φ 1 = SMS.Hom.idA _ := smsAppEq hgen (comapBdL 1) (SubAppH.idA M)
    (Set.forall_mem_range.2 fun j => by rw [app, one_smul, SMS.Hom.appEqA])
  have mul: ∀ g g', φ (g*g') = (φ g).comp (φ g') := fun g g' =>
    smsAppEq hgen (comapBdL _) (SubAppH.comp (comapBdL g') (comapBdL g))
      (Set.forall_mem_range.2 fun j => by rw [SMS.Hom.app10, app, app, app, mul_smul])
  exact ⟨⟨⟨φ, fun _ _ _ => by rw [one, SMS.Hom.appEqA], fun _ _ _ _ _ => by rw [mul, SMS.Hom.app10]⟩, comapBdL⟩, app⟩
end FMS
end APF
end
end

/- P.M61825 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
universe u
/-- PreMatLam含rk及rankBd3L -/
structure PreMatLam (R:Type) [CommRing R] (T:Type) [Preorder T] where
  rk: ∀ {ι κ:Type} [Fintype ι] [Fintype κ], (κ → T) → (ι → T) → Matrix κ ι R → ℝ≥0
  eRkIffIsAlgebraic: ∀ {ι κ} [Fintype ι] [Fintype κ] (b:κ → T) (a:ι → T), rk b a 0 = 0
  rankBd3L: ∀ {ι κ μ} [Fintype ι] [Fintype κ] [Fintype μ] (c:μ → T) (b:κ → T) (a:ι → T)
    (s:Matrix μ κ R) (t:Matrix κ ι R), (∀ m k, s m k ≠ 0 → b k ≤ c m) → (∀ k i, t k i ≠ 0 → a i ≤ b k) →
    rk c a (s*t) ≤ rk c b s ∧ rk c a (s*t) ≤ rk b a t
  hMap_53: ∀ {ι ι' κ κ'} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ'] (b:κ → T) (b':κ' → T)
    (a:ι → T) (a':ι' → T) (t:Matrix κ ι R) (t':Matrix κ' ι' R) (w:Matrix κ ι' R),
    (∀ k i, t k i ≠ 0 → a i ≤ b k) → (∀ k i, t' k i ≠ 0 → a' i ≤ b' k) → (∀ k i, w k i ≠ 0 → a' i ≤ b k) →
    rk (Sum.elim b b') (Sum.elim a a') (Matrix.fromBlocks t 0 0 t') = rk b a t+rk b' a' t' ∧
    rk b a t+rk b' a' t' ≤ rk (Sum.elim b b') (Sum.elim a a') (Matrix.fromBlocks t w 0 t')
/-- 由t和a构造nZero -/
private def PreMatLam.nZero {R T:Type} [CommRing R] [Preorder T] [OrderTop T] (r:PreMatLam R T) :
    PreTop.PreRows R T where
  N a t := r.rk (fun _ => ⊤) a t
  zero a := by rw [r.eRkIffIsAlgebraic, NNReal.coe_zero]
  row a s t := (r.rankBd3L _ (fun _ => ⊤) a s t (fun _ _ _ => le_top) fun _ _ _ => le_top).2
  col b a s t h := (r.rankBd3L _ b a s t (fun _ _ _ => le_top) h).1
  diag a a' t t' := by
    have h := (r.hMap_53 (fun _ => ⊤) (fun _ => ⊤) a a' t t' 0 (fun _ _ _ => le_top) (fun _ _ _ => le_top)
      fun _ _ _ => le_top).1
    rw [Sum.elim_lam_const_lam_const] at h
    exact_mod_cast h.le
  triA a a' t t' w := by
    have h := (r.hMap_53 (fun _ => ⊤) (fun _ => ⊤) a a' t t' w (fun _ _ _ => le_top) (fun _ _ _ => le_top)
      fun _ _ _ => le_top).2
    rw [Sum.elim_lam_const_lam_const] at h
    exact_mod_cast h
/-- 选取M满足Monotone -/
theorem PreMatLam.surjEqRel {R T:Type} [CommRing R] [Preorder T] [OrderTop T] (r:PreMatLam R T) :
    ∃ (M:FMS.{0} R) (U:T → M.Sub Unit), Monotone U ∧ U ⊤ = ⊤ ∧
      ∀ {ι κ:Type} [Fintype ι] [Fintype κ] (a:ι → T) (t:Matrix κ ι R),
        FMS.rank (M := M) (⨆ i, SMS.Sub.colImage (fun k => t k i) (U (a i))) = r.rk (fun _ => ⊤) a t :=
  r.nZero.surjEqRel
end APF
end
end

/- P.M83693 -/
section
open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.IocIocLe
open RMA RLat L2F
variable {L L':Type*} [CRL L] [CRL L']
/-- 分类时用和控制integratedRank -/
private theorem iocBd5 {x y:L2F L} {x' y':L2F L'} {R δ:ℝ} (hx:x.LowS R) (hy:y.LowS R)
    (h: ∀ a b, rel (x.step a) (y.step b) ≤ rel (x'.step a) (y'.step b)+δ) {r:ℝ} (hr:0 < r) :
    integratedRank x y r ≤ integratedRank x' y' r+(Ioc 0 (2*R)).indicator (fun _ => 2*R*δ) r := by
  have high: ∀ a, R < a → rel (x.step a) (y.step (a-r)) = 0 := fun a ha => relEqZero ((hx.high a ha).trans_le bot_le)
  have low: ∀ a, a-r ≤ -R → rel (x.step a) (y.step (a-r)) = 0 := fun a ha =>
    relEqZero (le_top.trans_eq (hy.low _ ha).symm)
  rcases le_or_gt r (2*R) with h₂ | h₂
  · have int:Integrable ((Ioc (-R) R).indicator fun _:ℝ => δ) :=
      (integrableOn_const measure_Ioc_lt_top.ne).integrable_indicator measurableSet_Ioc
    have val: ∫ a, (Ioc (-R) R).indicator (fun _:ℝ => δ) a = 2*R*δ := by
      rw [integral_indicator_const _ measurableSet_Ioc, Real.volume_real_Ioc_of_le (by linarith), smul_eq_mul]
      ring
    rw [indicator_of_mem (show r ∈ Ioc 0 (2*R) from ⟨hr, h₂⟩), ← val, integratedRank, integratedRank,
      ← integral_add (intgGtRel x' y' r hr.le) int]
    refine integral_mono (intgGtRel x y r hr.le) ((intgGtRel x' y' r hr.le).add int) fun a => ?_
    by_cases ha:a ∈ Ioc (-R) R
    · simpa only [indicator_of_mem ha] using h a (a-r)
    · have zero:rel (x.step a) (y.step (a-r)) = 0 := by
        rcases not_and_or.1 ha with h' | h'
        exacts [low a (by linarith [not_lt.1 h']), high a (not_le.1 h')]
      simpa only [indicator_of_notMem ha, add_zero, zero] using relNonneg _ _
  · rw [indicator_of_notMem (fun (h' : r ∈ Ioc 0 (2*R)) => h₂.not_ge h'.2), add_zero]
    refine integral_mono (intgGtRel x y r hr.le) (intgGtRel x' y' r hr.le) fun a => ?_
    have zero:rel (x.step a) (y.step (a-r)) = 0 := (lt_or_ge R a).elim (high a) fun h' => low a (by linarith)
    simpa only [zero] using relNonneg _ _
/-- 用和控制积分 -/
private theorem ioiBd5 {x y:L2F L} {x' y':L2F L'} {R δ:ℝ} (hR:0 ≤ R) (hx:x.LowS R)
    (hy:y.LowS R) (h: ∀ a b, rel (x.step a) (y.step b) ≤ rel (x'.step a) (y'.step b)+δ) :
    ∫ r in Ioi 0, integratedRank x y r ≤ (∫ r in Ioi 0, integratedRank x' y' r)+4*R^2*δ := by
  have int:IntegrableOn ((Ioc 0 (2*R)).indicator fun _:ℝ => 2*R*δ) (Ioi 0) :=
    ((integrableOn_const measure_Ioc_lt_top.ne).integrable_indicator measurableSet_Ioc).integrableOn
  have val: ∫ r in Ioi 0, (Ioc 0 (2*R)).indicator (fun _:ℝ => 2*R*δ) r = 4*R^2*δ := by
    rw [setIntegral_indicator measurableSet_Ioc, inter_eq_right.2 Ioc_subset_Ioi_self, setIntegral_const,
      Real.volume_real_Ioc_of_le (by linarith), smul_eq_mul]
    ring
  rw [← val, ← integral_add (intOnIoi x' y') int]
  exact setIntegral_mono_on (intOnIoi x y) ((intOnIoi x' y').add int) measurableSet_Ioi
    fun r hr => iocBd5 hx hy h hr
/-- 以积分表示距离平方 -/
private theorem distEqIoi3 (x y:L2F L) :
    dist x y^2 = 2*((∫ r in Ioi 0, integratedRank x y r) + ∫ r in Ioi 0, integratedRank y x r) := by
  have nonneg: ∀ x y:L2F L, 0 ≤ ∫ r in Ioi 0, integratedRank x y r := fun x y =>
    integral_nonneg fun r => integral_nonneg fun a => relNonneg _ _
  rw [distEqIoi, integral_add (intOnIoi x y) (intOnIoi y x),
    Real.sq_sqrt (by linarith [nonneg x y, nonneg y x])]
/-- 用和控制dist x y^2 -/
theorem distBd193 {x y:L2F L} {x' y':L2F L'} {R δ:ℝ} (hR:0 ≤ R) (hx:x.LowS R)
    (hy:y.LowS R) (h: ∀ a b, rel (x.step a) (y.step b) ≤ rel (x'.step a) (y'.step b)+δ)
    (h': ∀ a b, rel (y.step a) (x.step b) ≤ rel (y'.step a) (x'.step b)+δ) :
    dist x y^2 ≤ dist x' y'^2+16*R^2*δ := by
  rw [distEqIoi3, distEqIoi3]
  linarith [ioiBd5 hR hx hy h, ioiBd5 hR hy hx h']
/-- 用和控制rel S T -/
theorem relBd69 (O S T:L):rel S T ≤ rel (isLocalFld O ⊤ S) (isLocalFld O ⊤ T)+val O := by
  have e:rel (isLocalFld O ⊤ S) (isLocalFld O ⊤ T) = rel (S ⊔ O) (T ⊔ O) := by
    change val (S ⊓ ⊤ ⊔ O)-val O-(val ((S ⊓ ⊤ ⊔ O) ⊓ (T ⊓ ⊤ ⊔ O))-val O) = _
    rw [inf_top_eq, inf_top_eq, rel]
    ring
  have h₁ := relBd2 S (T ⊔ O) T
  have h₂ := relBd3 (le_sup_left:S ≤ S ⊔ O) (T ⊔ O)
  have h₃ := relBd13 T O T
  have h₄ := CRL.padicNonneg (O ⊓ T)
  rw [relEqZero le_rfl, zero_add] at h₃
  rw [e]
  linarith [show rel O T = val O-val (O ⊓ T) from rfl]
/-- 选取δ控制dist x y -/
theorem distBd110 (x y:L2F L) {ε:ℝ} (hε:0 < ε): ∃ δ > 0, ∀ O:L, val O ≤ δ →
    dist x y ≤ dist (rkBd O ⊤ x) (rkBd O ⊤ y)+ε := by
  have opTgt: ∀ z:L2F L, ∀ᶠ R:ℝ≥0 in atTop, dist (truncate R z) z < ε/5 := fun z =>
    Metric.tendsto_nhds.1 (tendstoGeTop z) _ (by positivity)
  obtain ⟨R, hx, hy⟩ := ((opTgt x).and (opTgt y)).exists
  refine ⟨(ε/5)^2/(16*R^2+1), by positivity, fun O hO => ?_⟩
  have small:16*(R:ℝ)^2*val O ≤ (ε/5)^2 := by
    rw [le_div_iff₀ (by positivity)] at hO
    nlinarith [CRL.padicNonneg O]
  have sq := distBd193 (x' := rkBd O ⊤ (truncate R x)) (y' := rkBd O ⊤ (truncate R y)) R.coe_nonneg
    (lowEqLeft x R) (lowEqLeft y R) (fun _ _ => relBd69 O _ _) fun _ _ => relBd69 O _ _
  have bounded:dist (truncate R x) (truncate R y) ≤ dist (rkBd O ⊤ (truncate R x)) (rkBd O ⊤ (truncate R y))+ε/5 := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    have := mul_nonneg (dist_nonneg (x := rkBd O ⊤ (truncate R x)) (y := rkBd O ⊤ (truncate R y))) hε.le
    linarith [add_sq (dist (rkBd O ⊤ (truncate R x)) (rkBd O ⊤ (truncate R y))) (ε/5)]
  have evalBd: ∀ z z':L2F L, dist (rkBd O ⊤ z) (rkBd O ⊤ z') ≤ dist z z' := fun z z' => by
    simpa using (lipschitzBd O ⊤).dist_le_mul z z'
  have h₁ := dist_triangle4 x (truncate R x) (truncate R y) y
  have h₂ := dist_triangle4 (rkBd O ⊤ (truncate R x)) (rkBd O ⊤ x) (rkBd O ⊤ y) (rkBd O ⊤ (truncate R y))
  have h₃ := evalBd y (truncate R y)
  rw [dist_comm x (truncate R x)] at h₁
  rw [dist_comm y (truncate R y)] at h₃
  linarith [evalBd (truncate R x) x]
/-- 用差控制幂 -/
theorem distBd111 {X Y:Type*} [MetricSpace X] [RMA X] [CAT0 X] [MetricSpace Y] [RMA Y]
    [CAT0 Y] {f:X → Y} (hf: ∀ x y, dist (f x) (f y) ≤ dist x y) (hs: ∀ (a:ℝ≥0) x, f (a • x) = a • f x)
    (x y:X):dist (f (APF.RMA.box x y)) (APF.RMA.box (f x) (f y))^2 ≤ dist x y^2-dist (f x) (f y)^2 := by
  have mulReal:(1/2:ℝ) ∈ Icc (0:ℝ) 1 := by norm_num
  have h₁ := (hf _ _).trans_eq ((dist_comm _ _).trans (CAT0.dist13 x y mulReal))
  have h₂ := (hf _ _).trans_eq (CAT0.dist16 x y mulReal)
  have cn := CAT0.distBd20 (f x) (f y) (f (CAT0.geodesicPt x y (1/2)))
  have s₁ := pow_le_pow_left₀ dist_nonneg h₁ 2
  have s₂ := pow_le_pow_left₀ dist_nonneg h₂ 2
  rw [box, box, hs, RMA.distE, CAT0.mid, NNReal.coe_ofNat]
  nlinarith
end APF.IocIocLe
end
end

/- P.M58667 -/
section
open scoped NNReal
noncomputable section
namespace APF
open RMA
/-- 选取𝒦满足SmulInfixl -/
theorem RMA.exEvalIffHy {X:Type*} [MetricSpace X] [RMA X] [CAT0 X] {J:Type*} {x x':J → X}
    (topA: ∀ j, (APF.RMA.box (x j) (x' j)) = 0) (par: ∀ i j, BindD (x i) (x' i) (x j) ∧ BindD (x i) (x' i) (x' j)) :
    ∃ 𝒦:Set X, SmulInfixl 𝒦 ∧ (∀ j, x j ∈ 𝒦 ∧ x' j ∈ 𝒦) ∧ ∀ j, ∀ y ∈ 𝒦, BindD (x j) (x' j) y := by
  let P:X → Prop := fun z => ∀ j, BindD (x j) (x' j) z
  refine ⟨{y | ∃ y', (APF.RMA.box y y') = 0 ∧ P y ∧ P y' ∧ ∀ z, P z → BindD y y' z}, ⟨?_, ?_, ?_, ?_⟩, fun j => ⟨?_, ?_⟩, ?_⟩
  · exact ⟨0, boxEqTop 0, fun j => evalIff_2 _ _, fun j => evalIff_2 _ _, fun z _ => by simp [BindD]⟩
  · rintro a y ⟨y', h, hy, hy', hz⟩
    exact ⟨a • y', valEqZero12 h a, fun j => (hy j).smul a, fun j => (hy' j).smul a, fun z h => (hz z h).stepH a⟩
  · rintro y ⟨y', h, hy, hy', hz⟩ w ⟨w', k, hw, hw', mulLeCast⟩
    obtain ⟨h₁, h₂⟩ := matHnEq k h (mulLeCast y hy) (mulLeCast y' hy')
    exact ⟨(APF.RMA.box y' w'), h₁, fun j => BindD.box (topA j) (hy j) (hw j), fun j => BindD.box (topA j) (hy' j) (hw' j),
      fun z h => h₂ z (mulLeCast z h) (hz z h)⟩
  · rintro y ⟨-, -, hy, -⟩ w ⟨-, -, hw, -⟩ z ⟨z', h, -, -, hz⟩
    exact BindD.matE15 h (hz y hy) (hz w hw)
  · exact ⟨x' j, topA j, fun i => (par i j).1, fun i => (par i j).2, fun z h => h j⟩
  · exact ⟨x j, (boxMidEqL _ _).trans (topA j), fun i => (par i j).2, fun i => (par i j).1, fun z h => (h j).symm⟩
  · rintro j y ⟨-, -, hy, -⟩
    exact hy j
/-- 选取𝒦满足SmulInfixl -/
theorem L2F.TopConst.exTopComapBd {L:Type*} [CRL L] {J:Type} {x x':J → L2F L} (h:L2F.TopConst x x') :
    ∃ 𝒦:Set (L2F L), SmulInfixl 𝒦 ∧ (∀ j, x j ∈ 𝒦 ∧ x' j ∈ 𝒦) ∧ ∀ j, ∀ y ∈ 𝒦, L2F.stepCan (x j) (x' j) y := by
  obtain ⟨𝒦, h₁, h₂, h₃⟩ := RMA.exEvalIffHy (x := x) (x' := x') h.topA fun i j =>
    ⟨((h.topA i).sEqStep _).1 (h.comapBdL i j).1, ((h.topA i).sEqStep _).1 (h.comapBdL i j).2⟩
  exact ⟨𝒦, h₁, h₂, fun j y hy => ((h.topA j).sEqStep y).2 (h₃ j y hy)⟩
end APF
end
end

/- P.M62385 -/
section
open Filter Topology MeasureTheory Set
noncomputable section
namespace APF
namespace L2Pt
open ShiftLat RLat
variable {L:Type*} [Lattice L] [ShiftLat L]
/-- 推出0≤shiftedRank F G r -/
theorem valNonneg34 (F G:L2Pt L) (r:ℝ):0 ≤ shiftedRank F G r := relNonneg ..
/-- 子模系中shiftedRank反单调 -/
theorem antitone3 (F G:L2Pt L):Antitone (shiftedRank F G) := fun _ _ h => relBd _ (G.monotoneGtShift h)
/-- 以积分表示距离平方 -/
theorem distEqSm (F G:L2Pt L):dist F G^2 = 2 * ∫ r in Ioi (0:ℝ), (shiftedRank F G r+shiftedRank G F r) := by
  rw [distEqIoi, Real.sq_sqrt]
  exact mul_nonneg two_pos.le (integral_nonneg fun r => add_nonneg (valNonneg34 ..) (valNonneg34 ..))
/-- 改写证函数单调 -/
theorem monotoneGtShift2 {a:L} (ha: ∀ s, 0 ≤ s → a ≤ ShiftLat.shift s a) :
    Monotone fun s => ShiftLat.shift s a := fun s t h => by
  have := (ShiftLat.shift s).monotone (ha (t-s) (sub_nonneg.2 h))
  rwa [← shift_add, add_sub_cancel] at this
/-- 由单调性证rel可积 -/
theorem intOnGtRel2 (x:L) {a:L} (ha: ∀ s, 0 ≤ s → a ≤ ShiftLat.shift s a) {f:ℝ → ℝ}
    (hf:IntegrableOn f (Ioi 0)) (h: ∀ r, rel x (ShiftLat.shift r a) ≤ f r) :
    IntegrableOn (fun r => rel x (ShiftLat.shift r a)) (Ioi 0) := by
  have anti:Antitone fun r => rel x (ShiftLat.shift r a) := fun _ _ h => relBd _ (monotoneGtShift2 ha h)
  exact Integrable.mono' hf anti.measurable.aestronglyMeasurable
    (ae_of_all _ fun r => by rw [Real.norm_of_nonneg (relNonneg ..)]; exact h r)
/-- 用平移控制F.pt⊓G.pt -/
theorem shiftBd (F G:L2Pt L) (s:ℝ) (hs:0 ≤ s):F.pt ⊓ G.pt ≤ ShiftLat.shift s (F.pt ⊓ G.pt) := by
  rw [OrderIso.map_inf]; exact inf_le_inf (F.chain s hs) (G.chain s hs)
/-- 用平移控制F.pt⊔G.pt -/
theorem shiftBd2 (F G:L2Pt L) (s:ℝ) (hs:0 ≤ s):F.pt ⊔ G.pt ≤ ShiftLat.shift s (F.pt ⊔ G.pt) := by
  rw [OrderIso.map_sup]; exact sup_le_sup (F.chain s hs) (G.chain s hs)
/-- 由pt和chain构造degLeN -/
def degLeN (F G:L2Pt L):L2Pt L where
  pt := F.pt ⊓ G.pt
  chain := shiftBd F G
  integrableOn_rel_pt_shift_base := intOnGtRel2 _ base_le_shift F.integrableOn_rel_pt_shift_base fun _ => relBd3 inf_le_left _
  integrableOn_rel_base_shift_pt := intOnGtRel2 _ (shiftBd F G) (F.integrableOn_rel_base_shift_pt.add G.integrableOn_rel_base_shift_pt) fun _ => by
    rw [OrderIso.map_inf]; exact relBd14 ..
/-- 由pt和chain构造smEqTop -/
def smEqTop (F G:L2Pt L):L2Pt L where
  pt := F.pt ⊔ G.pt
  chain := shiftBd2 F G
  integrableOn_rel_pt_shift_base := intOnGtRel2 _ base_le_shift (F.integrableOn_rel_pt_shift_base.add G.integrableOn_rel_pt_shift_base) fun _ => relBd13 ..
  integrableOn_rel_base_shift_pt := intOnGtRel2 _ (shiftBd2 F G) F.integrableOn_rel_base_shift_pt fun r =>
    relBd _ ((ShiftLat.shift r).monotone le_sup_left)
/-- 展开得(F.degLeN G).pt=F.pt⊓G.pt -/
@[simp] theorem orderIsoEq (F G:L2Pt L):(F.degLeN G).pt = F.pt ⊓ G.pt := rfl
/-- 展开得(F.smEqTop G).pt=F.pt⊔G.pt -/
@[simp] theorem orderIsoEq2 (F G:L2Pt L):(F.smEqTop G).pt = F.pt ⊔ G.pt := rfl
/-- 把距离界分成两段 -/
theorem distBd131 (H A B:L2Pt L) :
    dist H (A.smEqTop B)^2+dist H (A.degLeN B)^2 ≤ dist H A^2+dist H B^2 := by
  have int: ∀ C:L2Pt L, IntegrableOn (fun r => shiftedRank H C r+shiftedRank C H r) (Ioi 0) :=
    fun C => (intOnIoi H C).add (intOnIoi C H)
  simp only [distEqSm, ← mul_add]
  rw [← integral_add (int _) (int _), ← integral_add (int _) (int _)]
  refine mul_le_mul_of_nonneg_left (integral_mono ((int _).add (int _)) ((int _).add (int _)) fun r => ?_) two_pos.le
  have h₁ := addBd41 H.pt (ShiftLat.shift r A.pt) (ShiftLat.shift r B.pt)
  have h₂ := addBd41 (ShiftLat.shift r H.pt) A.pt B.pt
  have h₃ := val_sup_add_val_inf A.pt B.pt
  simp only [inf_comm (ShiftLat.shift r H.pt)] at h₂
  simp only [shiftedRank, rel, orderIsoEq2, orderIsoEq, OrderIso.map_inf, OrderIso.map_sup]
  linarith
/-- 分情形时用rank控制rel -/
theorem relLeRank (F:L2Pt L) (s t:ℝ) :
    rel (ShiftLat.shift s F.pt) (ShiftLat.shift t F.pt) ≤ |s-t| * rank L := by
  rcases le_total s t with h | h
  · rw [relEqZero (F.monotoneGtShift h)]; exact mul_nonneg (abs_nonneg _) rankNonneg
  · rw [rel, inf_eq_right.2 (F.monotoneGtShift h), val_shift, val_shift, abs_of_nonneg (sub_nonneg.2 h)]
    exact le_of_eq (by ring)
/-- 以平方根项估计距离 -/
theorem distLeRank2 (F G:L2Pt L) (s t:ℝ) :
    dist ((F.shift s).degLeN G) ((F.shift t).degLeN G) ≤ |s-t| * √(rank L) := by
  have key: ∀ s t:ℝ, ((F.shift s).degLeN G).pt ≤ ShiftLat.shift |s-t| ((F.shift t).degLeN G).pt := fun s t => by
    simp only [orderIsoEq, shiftE2, OrderIso.map_inf, ← shift_add]
    exact inf_le_inf (F.monotoneGtShift (by linarith [le_abs_self (s-t)])) (G.chain _ (abs_nonneg _))
  exact distLeRank (abs_nonneg _) (key s t) (by rw [abs_sub_comm]; exact key t s)
/-- 证明F.shift s连续 -/
theorem contGtShift (F G:L2Pt L):Continuous fun s => (F.shift s).degLeN G :=
  (LipschitzWith.of_dist_le' (K := √(rank L)) fun s t => by
    rw [Real.dist_eq, mul_comm]; exact distLeRank2 F G s t).continuous
/-- 由shiftedRank推得tendstoGtShift -/
theorem tendstoGtShift (F G:L2Pt L):Tendsto (fun s => (F.shift s).degLeN G) atTop (𝓝 G) := by
  have sq: ∀ s, dist ((F.shift s).degLeN G) G^2 = 2 * ∫ r in Ioi s, shiftedRank G F r := fun s => by
    have e:EqOn (fun r => shiftedRank ((F.shift s).degLeN G) G r+shiftedRank G ((F.shift s).degLeN G) r) (fun r => shiftedRank G F (r+s))
        (Ioi 0) := fun r hr => by
      have le := G.chain r (le_of_lt hr)
      simp only [shiftedRank, orderIsoEq, shiftE2, OrderIso.map_inf, ← shift_add]
      rw [relEqZero (inf_le_right.trans le), zero_add, rel, rel, inf_left_comm, inf_eq_left.2 le, inf_comm]
    have move := (measurePreserving_add_right volume s).setIntegral_preimage_emb
      (measurableEmbedding_addRight s) (shiftedRank G F) (Ioi s)
    rw [preimage_add_const_Ioi, sub_self] at move
    rw [distEqSm, setIntegral_congr_fun measurableSet_Ioi e, move]
  have lim := ((tendsto_integral_Ioi_zero (f := shiftedRank G F) (μ := volume) tendsto_id).const_mul 2).sqrt
  rw [mul_zero, Real.sqrt_zero] at lim
  exact tendsto_iff_dist_tendsto_zero.2 (lim.congr fun s => by rw [id, ← sq, Real.sqrt_sq dist_nonneg])
end L2Pt
end APF
end
end

/- P.M33696 -/
section
open Filter Topology MeasureTheory Set
noncomputable section
namespace APF.LatLeft
open L2Pt ShiftLat RLat
variable {L:Type*} [Lattice L] [ShiftLat L] (F G H:L2Pt L)
/-- 用degLeN定义oneLeVal -/
def oneLeVal (β γ:ℝ):L2Pt L := (F.shift β).degLeN (G.shift γ)
/-- 由oneLeVal构造term -/
def term (τ s:ℝ):L2Pt L := oneLeVal F G (τ*s) (-(1-τ)*s)
/-- 逐分支定义ofapplyA -/
def ofapplyA (τ a δ:ℝ):ℕ → L2Pt L
  | 0 => term F G τ a
  | k+1 => (ofapplyA τ a δ k).smEqTop (term F G τ (a+(k+1)*δ))
/-- 用intE定义evRange -/
def evRange (s:ℝ):ℝ := ((F.shift s).degLeN G).intE
/-- 用差定义contDiffAtE -/
def contDiffAtE (τ s:ℝ):ℝ :=
  dist H ((F.shift s).degLeN G)^2-2*(1-τ)*(s*evRange F G s - ∫ r in (0:ℝ)..s, evRange F G r)
/-- 按定义，把pt化为交 -/
theorem expLeRange_2 (β γ:ℝ):(oneLeVal F G β γ).pt = ShiftLat.shift β F.pt ⊓ ShiftLat.shift γ G.pt := rfl
/-- 把oneLeVal化为平移 -/
theorem shift15 (β γ:ℝ):oneLeVal F G β γ = ((F.shift (β-γ)).degLeN G).shift γ :=
  L2Pt.ext (by simp only [expLeRange_2, shiftE2, orderIsoEq, OrderIso.map_inf, ← shift_add, add_sub_cancel])
/-- 用秩计算距离平方 -/
theorem dist117 (β γ:ℝ):dist H (oneLeVal F G β γ)^2 = dist H ((F.shift (β-γ)).degLeN G)^2 +
    2*γ*(evRange F G (β-γ)-H.intE)+γ^2*rank L := by
  rw [shift15, dist_comm, dist43, dist_comm, evRange]
/-- 用秩计算距离平方 -/
theorem dist119 (τ s:ℝ):dist H (term F G τ s)^2 = dist H ((F.shift s).degLeN G)^2 -
    2*(1-τ)*s*(evRange F G s-H.intE)+((1-τ)*s)^2*rank L := by
  rw [term, dist117, show τ*s - -(1-τ)*s = s by ring]; ring
/-- 将evRange化为差 -/
theorem iocE (s:ℝ):evRange F G s = G.intE-shiftedRank G F s := by
  simp only [evRange, intE, shiftedRank, rel, orderIsoEq, shiftE2, inf_comm G.pt, sub_sub_cancel]
/-- 用外延性，把degLeN化为平移 -/
theorem shift22 (r:ℝ):(F.shift (-r)).degLeN G = ((G.shift r).degLeN F).shift (-r) :=
  L2Pt.ext (by simp only [shiftE2, orderIsoEq, OrderIso.map_inf, shiftEqA2, inf_comm])
/-- 环化简，将evRange化为差 -/
theorem rank6 (r:ℝ):evRange F G (-r) = evRange G F r-r*rank L := by
  rw [evRange, shift22, int9, evRange]; ring
/-- 子模系中evRange F G单调 -/
theorem monotone40:Monotone (evRange F G) := fun _ _ h => strictMonotoneLe (inf_le_inf_right _ (F.monotoneGtShift h))
/-- 子模系中evRange F G连续 -/
theorem cont30:Continuous (evRange F G) := contInt.comp (contGtShift F G)
/-- 展开证contDiffAtE连续 -/
theorem cont15 (τ:ℝ):Continuous (contDiffAtE F G H τ) := by
  have h₁ := contGtShift F G
  have h₂ := cont30 F G
  have h₃:Continuous fun s => ∫ r in (0:ℝ)..s, evRange F G r :=
    continuous_iff_continuousAt.2 fun s => (h₂.integral_hasStrictDerivAt 0 s).hasDerivAt.continuousAt
  unfold contDiffAtE
  fun_prop
/-- 证明term F G τ s连续 -/
theorem contGtDist (τ:ℝ):Continuous fun s => dist H (term F G τ s)^2 := by
  have h₁ := contGtShift F G
  have h₂ := cont30 F G
  simp only [dist119]
  fun_prop
variable {τ:ℝ} (hτ:τ ∈ Icc (0:ℝ) 1)
/-- 对k归纳估计pt的上界 -/
theorem termLeApply (τ a δ:ℝ) {j k:ℕ} (h:j ≤ k):(term F G τ (a+j*δ)).pt ≤ (ofapplyA F G τ a δ k).pt := by
  induction k, h using Nat.le_induction with
  | base =>
    rcases j with _ | j
    · simp [ofapplyA]
    · rw [Nat.cast_succ]; exact le_sup_right
  | succ k _ ih => exact ih.trans le_sup_left
/-- 推出(ofapplyA F G τ a δ k).pt≤x -/
theorem ofApplyLeReal {τ a δ:ℝ} {k:ℕ} {x:L} (h: ∀ j ≤ k, (term F G τ (a+j*δ)).pt ≤ x) :
    (ofapplyA F G τ a δ k).pt ≤ x := by
  induction k with
  | zero => simpa [ofapplyA] using h 0 le_rfl
  | succ k ih => exact sup_le (ih fun j hj => h j (hj.trans k.le_succ)) (by simpa using h (k+1) le_rfl)
include hτ
/-- 把degLeN化为oneLeVal -/
theorem ofApplyEqAdd (a:ℝ) {δ:ℝ} (hδ:0 ≤ δ) (k:ℕ) :
    (ofapplyA F G τ a δ k).degLeN (term F G τ (a+(k+1)*δ)) =
      oneLeVal F G (τ*(a+k*δ)) (-(1-τ)*(a+(k+1)*δ)) := by
  have upper:(ofapplyA F G τ a δ k).pt ≤ ShiftLat.shift (τ*(a+k*δ)) F.pt := ofApplyLeReal F G fun j hj =>
    inf_le_left.trans (F.monotoneGtShift (by have := hτ.1; gcongr))
  refine L2Pt.ext (le_antisymm (inf_le_inf upper inf_le_right)
    (le_inf (le_trans ?_ (termLeApply F G τ a δ le_rfl)) ?_))
  · exact inf_le_inf_left _ (G.monotoneGtShift (by nlinarith [mul_nonneg (sub_nonneg.2 hτ.2) hδ]))
  · exact inf_le_inf_right _ (F.monotoneGtShift (by nlinarith [mul_nonneg hτ.1 hδ]))
/-- 线性组合估计差的上界 -/
theorem coeffLeCard (s:ℝ) {δ:ℝ} (hδ:0 ≤ δ):dist H (term F G τ s)^2 -
    dist H (oneLeVal F G (τ*(s-δ)) (-(1-τ)*s))^2 ≤ contDiffAtE F G H τ s-contDiffAtE F G H τ (s-τ*δ) := by
  have t₀:0 ≤ τ*δ := mul_nonneg hτ.1 hδ
  have int := fun a b => (monotone40 F G).intervalIntegrable (μ := volume) (a := a) (b := b)
  have low: ∫ _ in (s-τ*δ)..s, evRange F G (s-τ*δ) ≤ ∫ r in (s-τ*δ)..s, evRange F G r :=
    intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const (int ..) fun r hr => monotone40 F G hr.1
  rw [intervalIntegral.integral_const, sub_sub_cancel, smul_eq_mul,
    ← intervalIntegral.integral_interval_sub_left (int 0 s) (int 0 _)] at low
  rw [dist119, dist117, show τ*(s-δ) - -(1-τ)*s = s-τ*δ by ring, contDiffAtE, contDiffAtE]
  nlinarith [mul_le_mul_of_nonneg_left low (sub_nonneg.2 hτ.2)]
/-- 逐项相加控制距离 -/
theorem distBd155 (a:ℝ) {δ:ℝ} (hδ:0 ≤ δ) (k:ℕ) :
    dist H (ofapplyA F G τ a δ k)^2 ≤ dist H (term F G τ a)^2 +
      ∑ j ∈ Finset.range k, (contDiffAtE F G H τ (a+(j+1)*δ)-contDiffAtE F G H τ (a+(j+1)*δ-τ*δ)) := by
  induction k with
  | zero => simp [ofapplyA]
  | succ k ih =>
    have sub := distBd131 H (ofapplyA F G τ a δ k) (term F G τ (a+(k+1)*δ))
    have step := coeffLeCard F G H hτ (a+(k+1)*δ) hδ
    rw [show a+(k+1)*δ-δ = a+k*δ by ring] at step
    rw [ofApplyEqAdd F G hτ a hδ] at sub
    rw [Finset.sum_range_succ, ofapplyA]
    linarith
/-- 用rank控制rel -/
theorem relLeRank2 (s t:ℝ):rel (term F G τ s).pt (term F G τ t).pt ≤ |s-t| * rank L := by
  have h₁ := (relBd3 (inf_le_left:(term F G τ s).pt ≤ _) _).trans (relLeRank F (τ*s) (τ*t))
  have h₂ := (relBd3 (inf_le_right:(term F G τ s).pt ≤ _) _).trans
    (relLeRank G (-(1-τ)*s) (-(1-τ)*t))
  rw [← mul_sub, abs_mul, abs_of_nonneg hτ.1] at h₁
  rw [← mul_sub, abs_mul, abs_neg, abs_of_nonneg (sub_nonneg.2 hτ.2)] at h₂
  exact (relBd14 ..).trans ((add_le_add h₁ h₂).trans_eq (by ring))
omit hτ
/-- 线性组合证dist保持加法 -/
theorem dist53 (τ c:ℝ):dist H (term F G τ (-c))^2+τ*(contDiffAtE F G H τ c-contDiffAtE F G H τ (-c)) =
    (1-τ)*dist H ((G.shift c).degLeN F)^2+τ*dist H ((F.shift c).degLeN G)^2-τ*(1-τ) *
      (2*(((∫ r in (0:ℝ)..c, shiftedRank F G r)-c*shiftedRank F G c)+((∫ r in (0:ℝ)..c, shiftedRank G F r)-c*shiftedRank G F c))) := by
  have right: ∀ F G:L2Pt L, ∫ r in (0:ℝ)..c, evRange F G r = c*G.intE - ∫ r in (0:ℝ)..c, shiftedRank G F r := fun F G => by
    simp only [iocE]
    rw [intervalIntegral.integral_sub intervalIntegrable_const (antitone3 G F).intervalIntegrable]
    simp
  have left: ∫ r in (0:ℝ)..(-c), evRange F G r = c^2/2*rank L - ∫ r in (0:ℝ)..c, evRange G F r := by
    have flip := intervalIntegral.integral_comp_neg (a := 0) (b := c) (evRange F G)
    simp only [rank6] at flip
    rw [intervalIntegral.integral_sub (monotone40 G F).intervalIntegrable
      ((continuous_mul_const (rank L)).intervalIntegrable ..), intervalIntegral.integral_mul_const,
      integral_id, neg_zero, intervalIntegral.integral_symm 0 (-c)] at flip
    linarith
  have signE:dist H ((F.shift (-c)).degLeN G)^2 =
      dist H ((G.shift c).degLeN F)^2-2*c*(evRange G F c-H.intE)+c^2*rank L := by
    rw [shift22, dist_comm, dist43, dist_comm, evRange]; ring
  rw [dist119, contDiffAtE, contDiffAtE, signE, left, right, right, rank6, iocE, iocE]
  ring
/-- 由dist53推得tendstoGtLog3 -/
theorem tendstoGtLog3 (τ:ℝ) :
    Tendsto (fun c => dist H (term F G τ (-c))^2+τ*(contDiffAtE F G H τ c-contDiffAtE F G H τ (-c))) atTop
      (𝓝 ((1-τ)*dist H F^2+τ*dist H G^2-τ*(1-τ)*dist F G^2)) := by
  have tail := fun F G:L2Pt L => tendstoGtTop34 (antitone3 F G) (valNonneg34 F G) (intOnIoi F G)
  have opTgt := fun F G:L2Pt L => (tendsto_const_nhds (x := H).dist (tendstoGtShift F G)).pow 2
  simp only [dist53]
  rw [distEqSm F G, integral_add (intOnIoi F G) (intOnIoi G F)]
  exact (((opTgt G F).const_mul _).add ((opTgt F G).const_mul _)).sub
    ((((tail F G).add (tail G F)).const_mul 2).const_mul _)
end APF.LatLeft
end
end

/- P.M45841 -/
section
open Filter Topology MeasureTheory Set
noncomputable section
namespace APF.LatLeft
open L2Pt ShiftLat RLat
variable {L:Type*} [Lattice L] [ShiftLat L]
/-- 改写证平移保持rkDist -/
theorem shift24 (s:ℝ) (a b:L):rkDist (ShiftLat.shift s a) (ShiftLat.shift s b) = rkDist a b := by
  rw [rel2, rel2, rel14, rel14]
/-- 用和控制两项之差 -/
theorem relLeAdd2 (a a' b b':L): |rel a b-rel a' b'| ≤ rkDist a a'+rkDist b b' := by
  have h₁ := relBd2 a a' b
  have h₂ := relBd2 a' b' b
  have h₃ := relBd2 a' a b'
  have h₄ := relBd2 a b b'
  rw [rel2, rel2, abs_le]
  constructor <;> linarith [relNonneg a a', relNonneg a' a, relNonneg b b', relNonneg b' b]
/-- 由单调性证商可积 -/
private theorem intOnBd {A:ℕ → L2Pt L} {a:L} (lim:Tendsto (fun n => rkDist (A n).pt a) atTop (𝓝 0))
    (H:L2Pt L) {c:ℝ} (hc: ∀ᶠ n in atTop, dist H (A n)^2 ≤ c) :
    IntegrableOn (fun r => rel H.pt (ShiftLat.shift r a)+rel a (ShiftLat.shift r H.pt)) (Ioi 0) ∧
      ∫ r in Ioi 0, (rel H.pt (ShiftLat.shift r a)+rel a (ShiftLat.shift r H.pt)) ≤ c/2 := by
  refine intgLeC (f := fun n r => shiftedRank H (A n) r+shiftedRank (A n) H r)
    (fun n => (intOnIoi ..).add (intOnIoi ..))
    (fun n r => add_nonneg (valNonneg34 ..) (valNonneg34 ..)) (fun r => Tendsto.add ?_ ?_)
    (hc.mono fun n hn => by rw [distEqSm] at hn; linarith)
  · refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) lim)
    simpa only [Real.dist_eq, shiftedRank, valEqZero30, zero_add, shift24] using
      relLeAdd2 H.pt H.pt (ShiftLat.shift r (A n).pt) (ShiftLat.shift r a)
  · refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) lim)
    simpa only [Real.dist_eq, shiftedRank, valEqZero30, add_zero] using
      relLeAdd2 (A n).pt a (ShiftLat.shift r H.pt) (ShiftLat.shift r H.pt)
/-- 线性组合得dist H B^2≤c -/
theorem distLeC {A:ℕ → L2Pt L} {B:L2Pt L} (lim:Tendsto (fun n => rkDist (A n).pt B.pt) atTop (𝓝 0))
    (H:L2Pt L) {c:ℝ} (hc: ∀ᶠ n in atTop, dist H (A n)^2 ≤ c):dist H B^2 ≤ c := by
  have := (intOnBd lim H hc).2
  rw [distEqSm]
  simp only [shiftedRank]
  linarith
/-- 选取B使B.pt=a -/
theorem aE70 {A:ℕ → L2Pt L} {a:L} (lim:Tendsto (fun n => rkDist (A n).pt a) atTop (𝓝 0))
    {c:ℝ} (hc: ∀ᶠ n in atTop, dist o (A n)^2 ≤ c): ∃ B:L2Pt L, B.pt = a := by
  have chain: ∀ s, 0 ≤ s → a ≤ ShiftLat.shift s a := fun s hs =>
    xLeY2 (b := fun n => ShiftLat.shift s (A n).pt) lim (by simpa only [shift24] using lim)
      (Eventually.of_forall fun n => (A n).chain s hs)
  have int := (intOnBd lim o hc).1
  exact ⟨⟨a, chain, intOnGtRel2 _ base_le_shift int fun r => le_add_of_nonneg_left (relNonneg ..),
    intOnGtRel2 _ chain int fun r => le_add_of_nonneg_right (relNonneg ..)⟩, rfl⟩
/-- 由单调性得CompleteSpace (L2Pt L) -/
theorem instCompleteSpaceSub:CompleteSpace (L2Pt L) := by
  refine Metric.complete_of_cauchySeq_tendsto fun A hA => ?_
  have rangeBd2 := Metric.cauchySeq_iff.1 hA
  obtain ⟨a, lim⟩ := exLimSig (fun n => (A n).pt) fun ε hε => by
    have pos:0 < √(rank L)+1 := by positivity
    obtain ⟨k, hk⟩ := rangeBd2 (ε/(√(rank L)+1)) (div_pos hε pos)
    refine ⟨k, fun m hm n hn => (rankBdL ..).trans_lt ?_⟩
    have := (lt_div_iff₀ pos).1 (hk m hm n hn)
    linarith [dist_nonneg (x := A m) (y := A n)]
  obtain ⟨R, -, hR⟩ := hA.isBounded_range.subset_closedBall_lt 0 o
  obtain ⟨B, rfl⟩ := aE70 lim (c := R^2) (Eventually.of_forall fun n =>
    pow_le_pow_left₀ dist_nonneg (Metric.mem_closedBall'.1 (hR (mem_range_self n))) 2)
  refine ⟨B, Metric.tendsto_atTop.2 fun ε hε => ?_⟩
  obtain ⟨k, hk⟩ := rangeBd2 (ε/2) (half_pos hε)
  refine ⟨k, fun n hn => ?_⟩
  have := distLeC lim (A n) (c := (ε/2)^2) ((eventually_ge_atTop k).mono fun m hm =>
    pow_le_pow_left₀ dist_nonneg (hk n hn m hm).le 2)
  exact (le_of_sq_le_sq (by simpa using this) (half_pos hε).le).trans_lt (half_lt_self hε)
end APF.LatLeft
end
end

/- P.M95647 -/
section
open Filter Topology MeasureTheory Set
noncomputable section
namespace APF.LatLeft
open L2Pt ShiftLat RLat
variable {L:Type*} [Lattice L] [ShiftLat L]
/-- 由单调性证极限为零 -/
private theorem tendstoGtTop84 {S:Set L} (ne:S.Nonempty) {M:L} (hM:IsLUB S M) {J:ℕ → L}
    (le: ∀ n, J n ≤ M) (h: ∀ x ∈ S, Tendsto (fun n => rel x (J n)) atTop (𝓝 0)) :
    Tendsto (fun n => rkDist (J n) M) atTop (𝓝 0) := by
  have hSupClosureEqSupClosureMin:supClosure S ⊆ {x | Tendsto (fun n => rel x (J n)) atTop (𝓝 0)} := supClosure_min h fun x hx y hy =>
    squeeze_zero (fun _ => relNonneg ..) (fun _ => relBd13 ..) (by simpa using Tendsto.add hx hy)
  have lub := isLUB_supClosure.2 hM
  obtain ⟨M', hValSupClosedSupClosure, val'⟩ := exIsLUB supClosed_supClosure.directedOn (ne.mono subset_supClosure)
    ⟨val M, by rintro _ ⟨x, hx, rfl⟩; exact strictMonotoneLe (lub.1 hx)⟩
  obtain rfl := lub.unique hValSupClosedSupClosure
  refine tendsto_order.2 ⟨fun ε hε => Eventually.of_forall fun n => hε.trans_le (valNonneg8 ..), fun ε hε => ?_⟩
  obtain ⟨_, ⟨x, hx, rfl⟩, opTgt, -⟩ := val'.exists_between (sub_lt_self _ (half_pos hε))
  filter_upwards [(hSupClosureEqSupClosureMin hx).eventually_lt_const (half_pos hε)] with n hn
  rw [subE3 (le n)]
  linarith [subEqRel x (J n), relNonneg (J n) x]
variable (F G:L2Pt L) {τ:ℝ} (hτ:τ ∈ Icc (0:ℝ) 1)
include hτ
/-- 取M作上确界 -/
private theorem grpEqReal: ∃ M:L2Pt L, IsLUB (range fun s => (term F G τ s).pt) M.pt := by
  have upper:(F.smEqTop G).pt ∈ upperBounds (range fun s => (term F G τ s).pt) := by
    rintro _ ⟨s, rfl⟩
    rcases le_total s 0 with h | h
    · have := F.monotoneGtShift (mul_nonpos_of_nonneg_of_nonpos hτ.1 h)
      simp only [shiftEqA] at this
      exact (inf_le_left.trans this).trans le_sup_left
    · have := G.monotoneGtShift (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sub_nonneg.2 hτ.2)) h)
      simp only [shiftEqA] at this
      exact (inf_le_right.trans this).trans le_sup_right
  have upper' := upper
  rw [← upperBounds_supClosure] at upper'
  obtain ⟨m, lub, -⟩ := exIsLUB (s := supClosure (range fun s => (term F G τ s).pt))
    supClosed_supClosure.directedOn ((range_nonempty _).mono subset_supClosure)
    ⟨val (F.smEqTop G).pt, by rintro _ ⟨x, hx, rfl⟩; exact strictMonotoneLe (upper' hx)⟩
  rw [isLUB_supClosure] at lub
  have fin := intOnGtRel3 (lub.1 (mem_range_self 0)) (lub.2 upper)
  refine ⟨⟨m, fun r hr => lub.2 ?_, fin.1, fin.2⟩, lub⟩
  rintro _ ⟨s, rfl⟩
  exact ((term F G τ s).chain r hr).trans ((ShiftLat.shift r).monotone (lub.1 (mem_range_self s)))
/-- 用和控制dist H M^2 -/
private theorem distBd252 {M:L2Pt L} (hM:IsLUB (range fun s => (term F G τ s).pt) M.pt) (H:L2Pt L) :
    dist H M^2 ≤ (1-τ)*dist H F^2+τ*dist H G^2-τ*(1-τ)*dist F G^2 := by
  have facBd:Tendsto (fun n:ℕ => (n:ℝ)+1) atTop atTop := tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have small:Tendsto (fun n:ℕ => 1/((n:ℝ)+1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose a δ k pos cellA start stop sum using fun n:ℕ =>
    addLeReal (contGtDist F G H τ) (cont15 F G H τ)
      (neg_lt_self (n.cast_add_one_pos (α := ℝ))) hτ (Nat.one_div_pos_of_nat (n := n))
  have lim:Tendsto (fun n => rkDist (ofapplyA F G τ (a n) (δ n) (k n)).pt M.pt) atTop (𝓝 0) := by
    refine tendstoGtTop84 (range_nonempty _) hM (fun n => ofApplyLeReal F G fun j _ => hM.1 (mem_range_self _)) ?_
    rintro _ ⟨t, rfl⟩
    refine squeeze_zero' (Eventually.of_forall fun _ => relNonneg ..) ?_
      (by simpa only [zero_mul] using small.mul_const (rank L))
    filter_upwards [facBd.eventually_ge_atTop (|t| + 1), small.eventually_le_const one_pos] with n signE one
    obtain ⟨j, hj, opTgt⟩ := addBd134 (a := a n) (t := t) (k := k n) (pos n)
      (by linarith [start n, neg_abs_le t]) (by linarith [stop n, le_abs_self t])
    refine (relBd _ (termLeApply F G τ _ _ hj)).trans ((relLeRank2 F G hτ ..).trans ?_)
    exact mul_le_mul_of_nonneg_right (opTgt.trans (cellA n)) rankNonneg
  have bound := ((tendstoGtLog3 F G H τ).comp facBd).add small
  refine le_of_forall_pos_le_add fun ε hε => distLeC lim H ?_
  filter_upwards [bound.eventually_le_const (add_lt_add_right hε _)] with n hn
  exact (distBd155 F G H hτ _ (pos n).le _).trans ((sum n).trans hn)
/-- 取M作上确界 -/
theorem isLUBLeDist: ∃ M:L2Pt L,
    IsLUB (range fun s => ShiftLat.shift (τ*s) F.pt ⊓ ShiftLat.shift (-(1-τ)*s) G.pt) M.pt ∧
    ∀ H, dist H M^2 ≤ (1-τ)*dist H F^2+τ*dist H G^2-τ*(1-τ)*dist F G^2 :=
  (grpEqReal F G hτ).imp fun _ hM => ⟨hM, distBd252 F G hτ hM⟩
end APF.LatLeft
end
end
