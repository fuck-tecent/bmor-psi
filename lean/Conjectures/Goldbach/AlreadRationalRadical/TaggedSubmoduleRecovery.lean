import Conjectures.Goldbach.AlreadRationalRadical.TensorFamilyBounds
import Conjectures.Goldbach.AlreadRationalRadical.ResidueDigitEvents
import Conjectures.Goldbach.AlreadRationalRadical.ExponentialRankIntegrals
import Conjectures.Goldbach.AlreadRationalRadical.FiniteImageCompression

/-! 借助标记和投影从子空间中读取子模，估计相应矩阵的秩。
Project 11, Apache 2.0. Adapted for 4.36. Alpöge, anonymous collaborator and Claude. Readable edition by Andrew V. Sutherland. -/

/- P.M77363 -/
section
open Filter Topology
open scoped ENNReal
noncomputable section
namespace APF.DepCondL
open SMS SMS.Sub
universe u
variable {R:Type} [CommRing R] {N:LatSys.{u} R} {ι κ:Type} [Fintype ι] [Fintype κ]
variable (N) in
/-- 取algMap为N.sub45 q Unit -/
def algMap (q:ℕ):N.toSMS.Sub Unit := N.sub45 q Unit
/-- 高斯模型中algMap N反单调 -/
theorem antitone5:Antitone (algMap N) := fun _ _ h => antitoneGt (Nat.cast_le.2 h)
/-- 将幂写作N.sub45值 -/
@[simp] theorem depCondEq (q:ℕ):(algMap N q).pow ι = N.sub45 q ι := leUnivEq q
/-- 要求高斯模型中极限为零 -/
def LimTopAnti (B:N.toSMS.Sub ι):Prop := Tendsto (fun q:ℕ => N.rel (N.sub45 q ι) B) atTop (𝓝 0)
/-- 高斯模型中有LimTopAnti B -/
theorem tailsTopTop (h:N.lamA) {B:N.toSMS.Sub ι} (hB:B ∈ N.L ι):LimTopAnti B :=
  MSys.SuccH.tendstoLeLe ((h.tails B hB).comp tendsto_natCast_atTop_atTop) (.of_forall fun _ => le_add_self)
/-- 取逆像保持LimTopAnti -/
theorem LimTopAnti.comapSm {B:N.toSMS.Sub κ} (hB:LimTopAnti B) (t:Matrix κ ι R):LimTopAnti (B.comap t) :=
  MSys.SuccH.tendstoLeLe hB (.of_forall fun q => by
    rw [← N.rel6]
    exact N.relBd3 (shiftSupEqRightLe t q) B)
/-- 验证高斯模型的N.SuccH -/
theorem LimTopAnti.opTgt {B:N.toSMS.Sub ι} (hB:LimTopAnti B):N.SuccH atTop (fun q:ℕ => B ⊔ N.sub45 q ι) fun _ => B :=
  (MSys.SuccH.lam2 (.of_forall fun _ => le_rfl)).degBd hB
variable (r:InlH N.toMSys (algMap N)) {A B:N.toSMS.Sub ι} {C:N.toSMS.Sub κ}
/-- 将A代入r.lim -/
def supId (A:N.toSMS.Sub ι):r.N.toSMS.Sub ι := r.lim fun _ => A
/-- 高斯模型中supId为底元 -/
theorem supIdEqBot:supId r (⊥ : N.toSMS.Sub ι) = ⊥ := r.bot ι
/-- 证明supId保持并 -/
theorem sup9 (A B:N.toSMS.Sub ι):supId r (A ⊔ B) = supId r A ⊔ supId r B := r.sup antitone_const antitone_const
/-- 把supId化为映射 -/
theorem sup24 (t:Matrix κ ι R) (A:N.toSMS.Sub ι):supId r (A.map t) = (supId r A).map t := r.map t antitone_const
/-- 由单调性得supId r A≤supId r B -/
theorem supIdBd (h:A ≤ B):supId r A ≤ supId r B := r.mono antitone_const antitone_const fun _ => h
/-- 按定义，将supId化为幂 -/
theorem sup6 (U:N.toSMS.Sub Unit):supId r (U.pow ι) = (supId r U).pow ι := by
  rw [univ12, univ12, Finset.apply_sup_eq_sup_comp (supId r) (sup9 r) (supIdEqBot r)]
  exact Finset.sup_congr rfl fun j _ => sup24 r _ U
/-- 把supId化为直和 -/
theorem sup15 (A:N.toSMS.Sub ι) (C:N.toSMS.Sub κ):supId r (A.directSum C) = (supId r A).directSum (supId r C) := by
  classical
  rw [dirEqMat, dirEqMat, sup9, sup24, sup24]
/-- 验证并满足SubTow -/
theorem antitoneConstGt (A:N.toSMS.Sub ι):SubTow (algMap N) fun q => A ⊔ (algMap N q).pow ι :=
  supLeSupBdGt antitone5 antitone_const
/-- 将supId化为并 -/
theorem supEqLim (A:N.toSMS.Sub ι):supId r A = r.lim fun q => A ⊔ (algMap N q).pow ι :=
  (r.limE3 antitone5 antitone_const).symm
/-- 将rel值化为N.rel A B -/
theorem rel55 (A:N.toSMS.Sub ι) (hB:LimTopAnti B):r.N.rel (supId r A) (supId r B) = N.rel A B := by
  rw [supId, supId, r.rel antitone_const antitone_const, lengthA]
  simp only [iInf_const, depCondEq]
  refine le_antisymm (iSup_le fun q => N.relBd A le_sup_left) ?_
  have lim := Tendsto.const_add (⨆ q:ℕ, N.rel A (B ⊔ N.sub45 q ι)) hB.opTgt
  rw [add_zero] at lim
  exact ge_of_tendsto' lim fun q => (N.relBd2 A (B ⊔ N.sub45 q ι) B).trans
    (add_le_add (le_iSup (fun q:ℕ => N.rel A (B ⊔ N.sub45 q ι)) q) le_rfl)
/-- 推出supId r A≤supId r B↔A≤B -/
theorem supIff2 (hB:LimTopAnti B):supId r A ≤ supId r B ↔ A ≤ B :=
  ⟨fun h => N.strict ((rel55 r A hB).symm.trans (r.N.rel_eq_zero_of_le h)), supIdBd r⟩
/-- 证明supId保持交 -/
theorem sup28 (hA:LimTopAnti A) (hB:LimTopAnti B):supId r (A ⊓ B) = supId r A ⊓ supId r B := by
  refine le_antisymm (le_inf (supIdBd r inf_le_left) (supIdBd r inf_le_right)) ?_
  rw [supEqLim r A, supEqLim r B, ← r.inf (antitoneConstGt A) (antitoneConstGt B)]
  refine r.limBd ((antitoneConstGt A).degLeN (antitoneConstGt B)).anti antitone_const fun q => ?_
  simp only [depCondEq]
  exact (hA.opTgt.degLeN hB.opTgt).mono (.of_forall fun _ => le_rfl) (.of_forall fun _ => le_sup_left)
/-- 双向比较，把supId化为逆像 -/
theorem sup26 (t:Matrix κ ι R) (hC:LimTopAnti C):supId r (C.comap t) = (supId r C).comap t := by
  refine le_antisymm (comapSmIff.1 ((sup24 r t _).ge.trans (supIdBd r (comapLeB t C)))) ?_
  rw [supEqLim r C, ← r.comap t (antitoneConstGt C)]
  refine r.limBd ((antitoneConstGt C).comapSm t).anti antitone_const fun q => ?_
  simp only [depCondEq]
  exact MSys.SuccH.tendstoLeLe hC.opTgt
    (.of_forall fun _ => (N.relBd _ le_sup_left).trans (N.relBd8 t _ _))
variable (h:N.lamA)
include h
/-- 证明supId保持交 -/
theorem sup21 (t:Matrix κ ι R) (hA:A ∈ N.L ι) (hC:C ∈ N.L κ) :
    supId r (A ⊓ C.comap t) = supId r A ⊓ (supId r C).comap t := by
  rw [sup28 r (tailsTopTop h hA) ((tailsTopTop h hC).comapSm t), sup26 r t (tailsTopTop h hC)]
omit h in
/-- 构造SupClosed所需见证 -/
theorem supSup:SupClosed (supId r '' (N.L ι:Set (N.toSMS.Sub ι))) := by
  rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩
  exact ⟨_, (N.L ι).supClosed hA hB, sup9 r A B⟩
/-- 构造InfClosed所需见证 -/
theorem infSup:InfClosed (supId r '' (N.L ι:Set (N.toSMS.Sub ι))) := by
  rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩
  exact ⟨_, (N.L ι).infClosed hA hB, sup28 r (tailsTopTop h hA) (tailsTopTop h hB)⟩
/-- 定义sublatSub3 -/
def sublatSub3 (ι:Type) [Fintype ι]:Sublattice (r.N.toSMS.Sub ι) :=
  ⟨supId r '' (N.L ι:Set (N.toSMS.Sub ι)), supSup r, infSup r h⟩
/-- 推出supId r A∈sublatSub3 r h ι -/
theorem supIdMem (hA:A ∈ N.L ι):supId r A ∈ sublatSub3 r h ι := ⟨A, hA, rfl⟩
/-- 按定义证函数为满射 -/
theorem surjGtSublatticeSub:Function.Surjective fun A:N.L ι => (⟨_, supIdMem r h A.2⟩:sublatSub3 r h ι) := by
  rintro ⟨_, A, hA, rfl⟩
  exact ⟨⟨A, hA⟩, rfl⟩
/-- 通过ofSurjective构造sublatSub6 -/
def sublatSub6 (ι:Type) [Fintype ι]:N.L ι ≃o sublatSub3 r h ι :=
  RelIso.ofSurjective (OrderEmbedding.ofMapLEIff (fun A:N.L ι => (⟨_, supIdMem r h A.2⟩:sublatSub3 r h ι))
    fun _ B => supIff2 r (tailsTopTop h B.2)) (surjGtSublatticeSub r h)
/-- 核对sublatSub6与supId相等 -/
@[simp] theorem sublatticeEqSup2 (A:N.L ι):(sublatSub6 r h ι A).1 = supId r A.1 := rfl
/-- 用trans定义sublatSub4 -/
def sublatSub4 (s:ℝ) (ι:Type) [Fintype ι]:sublatSub3 r h ι ≃o sublatSub3 r h ι :=
  ((sublatSub6 r h ι).symm.trans (N.shift s ι)).trans (sublatSub6 r h ι)
/-- 把sublatSub4化为sublatSub6 -/
theorem sublatSubId (s:ℝ) (A:N.L ι):sublatSub4 r h s ι (sublatSub6 r h ι A) = sublatSub6 r h ι (N.shift s ι A) := by
  simp only [sublatSub4, OrderIso.trans_apply, OrderIso.symm_apply_apply]
/-- 核对sublatSub4与supId相等 -/
theorem sublatticeEqSup (s:ℝ) {S:sublatSub3 r h ι} (A:N.L ι) (e:S.1 = supId r A.1) :
    (sublatSub4 r h s ι S).1 = supId r (N.shift s ι A).1 := by
  rw [show S = sublatSub6 r h ι A from Subtype.ext e, sublatSubId, sublatticeEqSup2]
/-- 双向比较得T∈sublatSub3 r h ι -/
theorem tMemSublatSub (S:ℕ → r.N.toSMS.Sub ι) (T:r.N.toSMS.Sub ι) (hS: ∀ n, S n ∈ sublatSub3 r h ι)
    (lim:Tendsto (fun n => r.N.rel (S n) T+r.N.rel T (S n)) atTop (𝓝 0)):T ∈ sublatSub3 r h ι := by
  choose a ha e using hS
  have fwd:r.N.SuccH atTop S fun _ => T := .tendstoLeLe lim (.of_forall fun _ => le_self_add)
  have traceEqSum:r.N.SuccH atTop (fun _ => T) S := .tendstoLeLe lim (.of_forall fun _ => le_add_self)
  obtain ⟨b, hb⟩ := exLimSig (fun n => (⟨a n, ha n⟩:N.L ι)) fun ε hε => by
    obtain ⟨k, hk⟩ := eventually_atTop.1 (lim.eventually (gt_mem_nhds (ENNReal.half_pos hε.ne')))
    refine ⟨k, fun m hm n hn => ?_⟩
    rw [← rel55 r _ (tailsTopTop h (ha n)), ← rel55 r _ (tailsTopTop h (ha m)), e, e, ← ENNReal.add_halves ε]
    refine lt_of_le_of_lt ?_ (ENNReal.add_lt_add (hk m hm) (hk n hn))
    refine (add_le_add (r.N.relBd2 _ T _) (r.N.relBd2 _ T _)).trans_eq ?_
    ac_rfl
  have transferBind:r.N.SuccH atTop S fun _ => supId r b.1 := .tendstoLeLe hb (.of_forall fun n => by
    rw [← e, rel55 r _ (tailsTopTop h b.2)]
    exact le_self_add)
  have hAtTopEqOfForall:r.N.SuccH atTop (fun _ => supId r b.1) S := .tendstoLeLe hb (.of_forall fun n => by
    rw [← e, rel55 r _ (tailsTopTop h (ha n))]
    exact le_add_self)
  exact ⟨b.1, b.2, le_antisymm (r.N.eLeDeg (hAtTopEqOfForall.trans fwd)) (r.N.eLeDeg (traceEqSum.trans transferBind))⟩
/-- 由toCMS和o构造norm -/
def norm:LatSys.{u} R where
  toCMS := r.N
  o := supId r N.o
  L ι _ := sublatSub3 r h ι
  pow_mem ι _ := ⟨_, N.pow_mem ι, sup6 r N.o⟩
  fin := by
    rintro ι _ _ ⟨A, hA, rfl⟩
    rw [← sup6, rel55 r _ (tailsTopTop h hA), rel55 r _ (tailsTopTop h (N.pow_mem ι))]
    exact N.fin A hA
  inf_comap_mem t := by
    rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩
    exact ⟨_, N.inf_comap_mem t A hA B hB, sup21 r h t hA hB⟩
  map_sup_mem t := by
    rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩
    exact ⟨_, N.map_sup_mem t A hA B hB, by rw [sup9, sup24]⟩
  map_mem' t s htsAux := by
    constructor <;> rintro _ ⟨A, hA, rfl⟩
    exacts [⟨_, (N.map_mem' t s htsAux).1 A hA, sup24 r t A⟩,
      ⟨_, (N.map_mem' t s htsAux).2 A hA, sup26 r s (tailsTopTop h hA)⟩]
  directSum_mem := by
    rintro ι κ _ _ _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩
    exact ⟨_, N.directSum_mem A hA B hB, sup15 r A B⟩
  closed := tMemSublatSub r h
  shift s ι _ := sublatSub4 r h s ι
  shift_add s t ι _ S := by
    obtain ⟨A, rfl⟩ := (sublatSub6 r h ι).surjective S
    rw [sublatSubId, sublatSubId, sublatSubId, N.shift_add]
  rel_shift_shift s ι _ S T := by
    obtain ⟨A, rfl⟩ := (sublatSub6 r h ι).surjective S
    obtain ⟨B, rfl⟩ := (sublatSub6 r h ι).surjective T
    simp only [sublatSubId, sublatticeEqSup2]
    rw [rel55 r _ (tailsTopTop h B.2), rel55 r _ (tailsTopTop h (N.shift s ι B).2), N.rel_shift_shift]
  pow_le_shift_and_rel_eq s ι _ hs := by
    rw [sublatticeEqSup r h s ⟨_, N.pow_mem ι⟩ (sup6 r N.o).symm, ← sup6, rel55 r _ (tailsTopTop h (N.pow_mem ι))]
    exact ⟨supIdBd r (N.pow_le_shift_and_rel_eq s ι hs).1, (N.pow_le_shift_and_rel_eq s ι hs).2⟩
  shift_map_sup s ι κ _ _ t S T := by
    obtain ⟨A, rfl⟩ := (sublatSub6 r h ι).surjective S
    obtain ⟨B, rfl⟩ := (sublatSub6 r h κ).surjective T
    rw [sublatticeEqSup r h s ⟨_, N.map_sup_mem t A.1 A.2 B.1 B.2⟩ (by rw [sup9, sup24]; rfl), N.shift_map_sup,
      sup9, sup24, sublatSubId, sublatSubId, sublatticeEqSup2, sublatticeEqSup2]
  shift_inf_comap s ι κ _ _ t S T := by
    obtain ⟨A, rfl⟩ := (sublatSub6 r h ι).surjective S
    obtain ⟨B, rfl⟩ := (sublatSub6 r h κ).surjective T
    rw [sublatticeEqSup r h s ⟨_, N.inf_comap_mem t A.1 A.2 B.1 B.2⟩ (sup21 r h t A.2 B.2).symm, N.shift_inf_comap,
      sup21 r h t (N.shift s ι A).2 (N.shift s κ B).2, sublatSubId, sublatSubId, sublatticeEqSup2, sublatticeEqSup2]
  shift_map_and_comap s ι κ _ _ _ t t' httAux S := by
    obtain ⟨A, rfl⟩ := (sublatSub6 r h ι).surjective S
    rw [sublatticeEqSup r h s ⟨_, (N.map_mem' t t' httAux).1 A.1 A.2⟩ (sup24 r t A.1).symm,
      sublatticeEqSup r h s ⟨_, (N.map_mem' t t' httAux).2 A.1 A.2⟩ (sup26 r t' (tailsTopTop h A.2)).symm,
      (N.shift_map_and_comap s t t' httAux A).1, (N.shift_map_and_comap s t t' httAux A).2, sup24,
      sup26 r t' (tailsTopTop h (N.shift s ι A).2), sublatSubId, sublatticeEqSup2]
    exact ⟨rfl, rfl⟩
  shift_directSum s ι κ _ _ S T := by
    obtain ⟨A, rfl⟩ := (sublatSub6 r h ι).surjective S
    obtain ⟨B, rfl⟩ := (sublatSub6 r h κ).surjective T
    rw [sublatticeEqSup r h s ⟨_, N.directSum_mem A.1 A.2 B.1 B.2⟩ (sup15 r A.1 B.1).symm, N.shift_directSum, sup15,
      sublatSubId, sublatSubId, sublatticeEqSup2, sublatticeEqSup2]
/-- 由B和A构造topEqAlg -/
def topEqAlg:N.depSR (norm r h) where
  e ι _ := sublatSub6 r h ι
  rel _ _ A B := rel55 r A.1 (tailsTopTop h B.2)
  o _ _ := Subtype.ext (sup6 r N.o)
  shift s _ _ A := (sublatSubId r h s A).symm
  map t A _ _ := sup24 r t A.1
  comapSubm2 t A B := sup21 r h t A.2 B.2
  dirSubmodules A B := sup15 r A.1 B.1
end APF.DepCondL
end
end

/- P.M73292 -/
section
open Filter Topology
open scoped ENNReal
noncomputable section
namespace APF.DepCondL
open SMS SMS.Sub
variable {N:LatSys.{0} ℤ} {ι κ:Type} [Fintype ι] [Fintype κ]
variable (N ι) in
/-- AntiConst含a及anti -/
structure AntiConst where
  a:ℕ → N.L ι
  anti:Antitone a
  ge: ∀ q:ℕ, shiftA N q ι ≤ a q
namespace AntiConst
variable (A B:AntiConst N ι) (C:AntiConst N κ)
/-- 构造SubTow所需见证 -/
theorem antiLeGt:SubTow (algMap N) fun q => (A.a q).1 := ⟨A.anti, fun q => (depCondEq q).trans_le (A.ge q)⟩
/-- 用并定义antiSupLeSup -/
def antiSupLeSup (a:ℕ → N.L ι) (h:Antitone a):AntiConst N ι where
  a q := a q ⊔ shiftA N q ι
  anti _ _ hq := sup_le_sup (h hq) (antitoneGt (Nat.cast_le.2 hq))
  ge _ := le_sup_right
/-- 组合AntiConst数据得到numEqOne -/
def numEqOne:AntiConst N ι := ⟨fun q => shiftA N q ι, fun _ _ hq => antitoneGt (Nat.cast_le.2 hq), fun _ => le_rfl⟩
/-- 给出高斯模型条件 -/
def supLeSupRightAnti (D:N.L ι):AntiConst N ι :=
  ⟨fun q => A.a q ⊔ D, fun _ _ hq => sup_le_sup_right (A.anti hq) D, fun q => (A.ge q).trans le_sup_left⟩
/-- 组合AntiConst数据得到memAnti -/
def memAnti {s:ℕ → N.toSMS.Sub ι} (hs:SubTow (algMap N) s) (mem: ∀ q, s q ∈ N.L ι):AntiConst N ι :=
  ⟨fun q => ⟨s q, mem q⟩, hs.anti, fun q => Subtype.coe_le_coe.1 ((depCondEq q).ge.trans (hs.ge q))⟩
/-- 验证并满足SubTow -/
theorem supLeSupAntiGt (t:Matrix κ ι ℤ):SubTow (algMap N) fun q => (A.a q).1.map t ⊔ (C.a q).1 :=
  ⟨fun _ _ hq => sup_le_sup (monoE t (A.antiLeGt.anti hq)) (C.antiLeGt.anti hq),
    fun q => (C.antiLeGt.ge q).trans le_sup_right⟩
/-- 由memAnti构造memMat -/
def memMat (t:Matrix κ ι ℤ):AntiConst N κ :=
  memAnti (A.supLeSupAntiGt C t) fun q => N.map_sup_mem t _ (A.a q).2 _ (C.a q).2
/-- 由memAnti构造elimRows -/
def elimRows (t:Matrix κ ι ℤ):AntiConst N ι :=
  memAnti (A.antiLeGt.degLeN (C.antiLeGt.comapSm t)) fun q => N.inf_comap_mem t _ (A.a q).2 _ (C.a q).2
variable (r:InlH N.toMSys (algMap N))
/-- 将(A.a q).1代入r.lim -/
def mvPIffHyperfilter:r.N.toSMS.Sub ι := r.lim fun q => (A.a q).1
/-- 核对antiSupLeSup与r.lim相等 -/
theorem lim13 (a:ℕ → N.L ι) (h:Antitone a):(antiSupLeSup a h).mvPIffHyperfilter r = r.lim fun q => (a q).1 := by
  rw [← r.limE3 antitone5 (A := fun q => (a q).1) h]
  simp only [depCondEq]
  rfl
/-- 化简证numEqOne为底元 -/
theorem bot35:(numEqOne:AntiConst N ι).mvPIffHyperfilter r = ⊥ := by
  rw [← r.bot, ← r.limE3 antitone5 antitone_const]
  simp only [depCondEq, bot_sup_eq]
  rfl
/-- 核验高斯模型中的supId -/
theorem sup16 (D:N.L ι):(A.supLeSupRightAnti D).mvPIffHyperfilter r = A.mvPIffHyperfilter r ⊔ supId r D.1 := r.sup A.antiLeGt.anti antitone_const
/-- 改写证核对A.memMat与并相等 -/
theorem antiSupEq (t:Matrix κ ι ℤ):(A.memMat C t).mvPIffHyperfilter r = (A.mvPIffHyperfilter r).map t ⊔ C.mvPIffHyperfilter r := by
  rw [mvPIffHyperfilter, mvPIffHyperfilter, mvPIffHyperfilter, ← r.map t A.antiLeGt.anti]
  exact r.sup (fun _ _ hq => monoE t (A.antiLeGt.anti hq)) C.antiLeGt.anti
/-- 改写证核对A.elimRows与交相等 -/
theorem comapSm82 (t:Matrix κ ι ℤ):(A.elimRows C t).mvPIffHyperfilter r = A.mvPIffHyperfilter r ⊓ (C.mvPIffHyperfilter r).comap t := by
  rw [mvPIffHyperfilter, mvPIffHyperfilter, mvPIffHyperfilter, ← r.comap t C.antiLeGt]
  exact r.inf A.antiLeGt (C.antiLeGt.comapSm t)
/-- 高斯模型中函数反单调 -/
theorem antitoneGtShift (s:ℝ):Antitone fun q => N.shift s ι (A.a q) := fun _ _ hq => (N.shift s ι).monotone (A.anti hq)
/-- 由r.lim构造sub167 -/
def sub167 (s:ℝ):r.N.toSMS.Sub ι := r.lim fun q => (N.shift s ι (A.a q)).1
variable {A B} in
/-- 改写得A.sub167 r s≤B.sub167 r s -/
theorem limAntiLe (s:ℝ) (h:A.mvPIffHyperfilter r ≤ B.mvPIffHyperfilter r):A.sub167 r s ≤ B.sub167 r s := by
  refine r.limBd (A.antitoneGtShift s) (B.antitoneGtShift s) fun q => ?_
  refine MSys.SuccH.tendstoLeLe (r.tendstoGtRel5 A.antiLeGt.anti B.antiLeGt.anti h q) (.of_forall fun q' => ?_)
  rw [B.antiLeGt.limE3, ← N.rel_shift_shift s]
  exact N.relBd _ le_sup_left
/-- 选取b实现supId r b等式 -/
theorem prLeIcc (D:N.L ι): ∃ b ∈ N.L ι, supId r b = A.mvPIffHyperfilter r ⊔ supId r D.1 := by
  obtain ⟨b, hb, le, lim⟩ := valEqS (fun q => ((A.supLeSupRightAnti D).a q).2) (A.supLeSupRightAnti D).antiLeGt.anti D fun _ => le_sup_right
  refine ⟨b, hb, ?_⟩
  rw [← sup16]
  exact le_antisymm (r.mono antitone_const (A.supLeSupRightAnti D).antiLeGt.anti le)
    (r.limBd (A.supLeSupRightAnti D).antiLeGt.anti antitone_const fun q =>
      MSys.SuccH.tendstoLeLe lim (.of_forall fun _ => N.relBd _ le_sup_left))
/-- 把r.N.rel化为上确界 -/
theorem rel79:r.N.rel (A.mvPIffHyperfilter r) (B.mvPIffHyperfilter r) = ⨆ φ:ℕ, r.N.rel (A.mvPIffHyperfilter r) (B.mvPIffHyperfilter r ⊔ supId r (N.sub45 φ ι)) := by
  refine le_antisymm ?_ (iSup_le fun φ => r.N.relBd _ le_sup_left)
  rw [mvPIffHyperfilter, mvPIffHyperfilter, r.rel A.antiLeGt.anti B.antiLeGt.anti]
  refine iSup_mono fun q => ?_
  rw [supId, ← r.sup B.antiLeGt.anti antitone_const,
    r.rel A.antiLeGt.anti fun _ _ h => sup_le_sup_right (B.antiLeGt.anti h) _]
  refine le_iSup_of_le q (iInf_mono fun q' => N.relBd _ ?_)
  simp only [depCondEq, sup_assoc, sup_idem, le_refl]
end AntiConst
variable (r:InlH N.toMSys (algMap N))
/-- 验证值域满足SupClosed -/
theorem supClGt:SupClosed (Set.range fun A:AntiConst N ι => A.mvPIffHyperfilter r) := by
  classical
  rintro _ ⟨A, rfl⟩ _ ⟨B, rfl⟩
  exact ⟨A.memMat B 1, by simp only [AntiConst.antiSupEq, Sub.matEqS]⟩
/-- 验证值域满足InfClosed -/
theorem infClGt:InfClosed (Set.range fun A:AntiConst N ι => A.mvPIffHyperfilter r) := by
  classical
  rintro _ ⟨A, rfl⟩ _ ⟨B, rfl⟩
  exact ⟨A.elimRows B 1, by simp only [AntiConst.comapSm82, comapIffVal4]⟩
/-- 组合Sublattice数据得到imC -/
def imC (ι:Type) [Fintype ι]:Sublattice (r.N.toSMS.Sub ι) :=
  ⟨Set.range fun A:AntiConst N ι => A.mvPIffHyperfilter r, supClGt r, infClGt r⟩
/-- 化简得S.map t∈imC r κ -/
theorem imCMem (t:Matrix κ ι ℤ) {S:r.N.toSMS.Sub ι} (hS:S ∈ imC r ι):S.map t ∈ imC r κ := by
  obtain ⟨A, rfl⟩ := hS
  exact ⟨A.memMat .numEqOne t, by simp only [AntiConst.antiSupEq, AntiConst.bot35, sup_bot_eq]⟩
open Classical in
/-- 按条件分段定义rkEqSm -/
def rkEqSm (t:ℝ) (S:r.N.toSMS.Sub ι):r.N.toSMS.Sub ι :=
  if h: ∃ A:AntiConst N ι, A.mvPIffHyperfilter r = S then h.choose.sub167 r (-t) else S
/-- 把rkEqSm化为A.sub167 -/
theorem diteEqLeftLeAntisymmEq (t:ℝ) (A:AntiConst N ι):rkEqSm r t (A.mvPIffHyperfilter r) = A.sub167 r (-t) := by
  have h: ∃ B:AntiConst N ι, B.mvPIffHyperfilter r = A.mvPIffHyperfilter r := ⟨A, rfl⟩
  rw [rkEqSm, dite_eq_left h]
  exact le_antisymm (AntiConst.limAntiLe r _ h.choose_spec.le) (AntiConst.limAntiLe r _ h.choose_spec.ge)
/-- 双向比较，把rkEqSm化为supId -/
theorem sup19 (t:ℝ) (A:N.L ι):rkEqSm r t (supId r A.1) = supId r (N.shift (-t) ι A).1 := by
  let B:AntiConst N ι := .antiSupLeSup (fun _ => A) antitone_const
  rw [show supId r A.1 = B.mvPIffHyperfilter r from (AntiConst.lim13 r _ _).symm, diteEqLeftLeAntisymmEq]
  have e: ∀ q:ℕ, (N.shift (-t) ι (B.a q)).1 = (N.shift (-t) ι A).1 ⊔ N.sub45 (q - -t) ι :=
    fun q => shift10 _ _ A
  refine le_antisymm (r.limBd2 (B.antitoneGtShift _) antitone_const fun q => ⟨q + ⌈-t⌉₊, ?_⟩)
    (r.mono antitone_const (B.antitoneGtShift _) fun q => le_sup_left.trans (e q).ge)
  rw [e, depCondEq]
  refine sup_le_sup_left (antitoneGt ?_) _
  push_cast
  linarith [Nat.le_ceil (-t)]
/-- 把rkEqSm化为supId -/
theorem app8 (φ:ℝ):rkEqSm r φ ((supId r N.o).pow ι) = supId r (N.sub45 φ ι) := by
  rw [← sup6]
  exact sup19 r φ ⟨_, N.pow_mem ι⟩
/-- 逐点，将并写作rkEqSm值 -/
theorem supIdL (t φ:ℝ) (A:AntiConst N ι) :
    rkEqSm r t (A.mvPIffHyperfilter r) ⊔ supId r (N.sub45 φ ι) = rkEqSm r t (A.mvPIffHyperfilter r ⊔ supId r (N.sub45 (φ-t) ι)) := by
  rw [← shift11 (φ-t), ← AntiConst.sup16, diteEqLeftLeAntisymmEq, diteEqLeftLeAntisymmEq, AntiConst.sub167, AntiConst.sub167, supId,
    ← r.sup (A := fun q => (N.shift (-t) ι (A.a q)).1) (A.antitoneGtShift _) antitone_const]
  refine congrArg _ (funext fun q => ?_)
  rw [show (A.supLeSupRightAnti (shiftA N (φ-t) ι)).a q = A.a q ⊔ shiftA N (φ-t) ι from rfl, shift10,
    show φ-t - -t = φ by ring]
variable (h:N.lamA)
include h
/-- 选取T实现并等式 -/
theorem valuedLeMul (S:ℕ → r.N.toSMS.Sub ι) (hS: ∀ n, S n ∈ sublatSub3 r h ι)
    (step: ∀ n, S n = S (n+1) ⊔ supId r (N.sub45 n ι)): ∃ T ∈ imC r ι, ∀ n:ℕ, T ⊔ supId r (N.sub45 n ι) = S n := by
  choose a ha e using hS
  have step8: ∀ n, a n = a (n+1) ⊔ N.sub45 n ι := fun n => by
    have e':supId r (a n) = supId r (a (n+1) ⊔ N.sub45 n ι) := by rw [sup9, e, e, ← step]
    exact le_antisymm
      ((supIff2 r (tailsTopTop h ((N.L ι).supClosed (ha _) (shiftMem _)))).1 e'.le)
      ((supIff2 r (tailsTopTop h (ha n))).1 e'.ge)
  have tow:SubTow (algMap N) a := ⟨antitone_nat_of_succ_le fun q => le_sup_left.trans (step8 q).ge,
    fun q => (depCondEq q).le.trans (le_sup_right.trans (step8 q).ge)⟩
  let A:AntiConst N ι := .memAnti tow ha
  refine ⟨_, ⟨A, rfl⟩, fun n => ?_⟩
  rw [← shift11, ← AntiConst.sup16, ← e]
  refine r.lim9 (A.supLeSupRightAnti _).antiLeGt.anti antitone_const n fun q hq => ?_
  change a q ⊔ N.sub45 n ι = a n
  induction q, hq using Nat.le_induction with
  | base => exact sup_eq_left.2 ((depCondEq n).ge.trans (tow.ge n))
  | succ q hq ih => rw [← ih, step8 q, sup_assoc, sup_eq_right.2 (antitoneGt (Nat.cast_le.2 hq))]
/-- 由toLatSys和t构造nontrivialProd -/
def nontrivialProd:CSys where
  toLatSys := norm r h
  C ι _ := imC r ι
  L_le_C ι _ := by
    rintro _ ⟨A, hA, rfl⟩
    exact ⟨.antiSupLeSup (fun _ => ⟨A, hA⟩) antitone_const, AntiConst.lim13 r _ _⟩
  bot_mem' ι _ := ⟨.numEqOne, AntiConst.bot35 r⟩
  map_mem_C t _ := imCMem r t
  inf_comap_mem_C t := by
    rintro _ ⟨A, rfl⟩ _ ⟨B, rfl⟩
    exact ⟨A.elimRows B t, A.comapSm82 B r t⟩
  directSum_mem_C S hS T hT := by
    classical
    rw [dirEqMat]
    exact (imC r _).supClosed (imCMem r _ hS) (imCMem r _ hT)
  scale t _ _ := rkEqSm r t
  scaleC t ι _ := by
    rintro _ ⟨A, rfl⟩
    exact ⟨.antiSupLeSup _ (A.antitoneGtShift (-t)), (AntiConst.lim13 r _ _).trans (diteEqLeftLeAntisymmEq r t A).symm⟩
  scale_eq_shift_neg t ι _ S := by
    obtain ⟨A, rfl⟩ := (sublatSub6 r h ι).surjective S
    exact (sup19 r t A).trans (sublatticeEqSup r h (-t) A rfl).symm
  scale_le t ht ι _ := by
    rintro _ ⟨A, rfl⟩
    refine (diteEqLeftLeAntisymmEq r t A).trans_le (r.mono (A.antitoneGtShift _) A.antiLeGt.anti fun q => ?_)
    have := h.chain t ht ι (N.shift (-t) ι (A.a q))
    rwa [← N.shift_add, add_neg_cancel, shiftEqA] at this
  scale_sup_scale t φ ι _ := by
    rintro _ ⟨A, rfl⟩
    exact (congrArg _ (app8 r φ)).trans ((supIdL r t φ A).trans (congrArg (fun X => rkEqSm r t (_ ⊔ X)) (app8 r _).symm))
  sup_scale_mem_L φ ι _ := by
    rintro _ ⟨A, rfl⟩
    obtain ⟨b, hb, e⟩ := A.prLeIcc r (shiftA N φ ι)
    exact ⟨b, hb, e.trans (congrArg _ (app8 r φ).symm)⟩
  rel_eq_iSup_rel_sup_scale := by
    rintro ι _ _ ⟨A, rfl⟩ _ ⟨B, rfl⟩
    refine (A.rel79 B r).trans (iSup_congr fun φ => ?_)
    rw [← app8, ← r.N.relE, ← sup_assoc]
    rfl
  limit S hS step := by
    obtain ⟨T, hT, e⟩ := valuedLeMul r h S hS fun n => (step n).trans (congrArg _ (app8 r n))
    exact ⟨T, hT, fun n => (congrArg _ (app8 r n)).trans (e n)⟩
  tails := by
    rintro ι _ _ ⟨A, hA, rfl⟩
    refine (h.tails A hA).congr fun φ => ?_
    rw [← rel55 r A (tailsTopTop h (shiftMem _)), ← rel55 r _ (tailsTopTop h hA), ← app8, ← app8]
    rfl
end APF.DepCondL
end
end

/- P.M39052 -/
section
open scoped ENNReal
noncomputable section
namespace APF.LatSys.depSR
open SMS SMS.Sub DepCondL
universe u
variable {R:Type} [CommRing R] {N N':LatSys.{u} R} (e:N.depSR N') {ι κ:Type} [Fintype ι] [Fintype κ]
/-- 要求存在h实现e.e等式 -/
def SubInfCases (A:N.toSMS.Sub ι) (A':N'.toSMS.Sub ι):Prop := ∃ h:A ∈ N.L ι, (e.e ι ⟨A, h⟩).1 = A'
/-- 构造e.SubInfCases所需见证 -/
theorem subtyShift (φ:ℝ):e.SubInfCases (N.sub45 φ ι) (N'.sub45 φ ι) :=
  ⟨shiftMem φ, congrArg Subtype.val ((e.shift (-φ) ι ⟨_, N.pow_mem ι⟩).trans (by rw [e.o]))⟩
/-- 构造e.SubInfCases所需见证 -/
theorem subtyAux:e.SubInfCases (N.o.pow ι) (N'.o.pow ι) := ⟨N.pow_mem ι, congrArg Subtype.val (e.o ι)⟩
namespace SubInfCases
variable {e} {A B:N.toSMS.Sub ι} {A' B':N'.toSMS.Sub ι} {C:N.toSMS.Sub κ} {C':N'.toSMS.Sub κ}
/-- 高斯模型中有A'∈N'.L ι -/
theorem zModIff (h:e.SubInfCases A A'):A' ∈ N'.L ι := h.2 ▸ (e.e ι ⟨A, h.1⟩).2
/-- 高斯模型中有A'=B' -/
theorem isomorphicA (h:e.SubInfCases A A') (h':e.SubInfCases A B'):A' = B' := h.2.symm.trans h'.2
/-- 改写得N'.rel A' B'=N.rel A B -/
theorem rel (hA:e.SubInfCases A A') (hB:e.SubInfCases B B'):N'.rel A' B' = N.rel A B := by
  rw [← hA.2, ← hB.2, e.rel]
/-- 改写得N'.logIdx A'=N.logIdx A -/
theorem intE (hA:e.SubInfCases A A'):N'.logIdx A' = N.logIdx A := by
  rw [LatSys.logIdx, LatSys.logIdx, hA.rel e.subtyAux, e.subtyAux.rel hA]
/-- 高斯模型中有A'≤B' -/
theorem mono (hA:e.SubInfCases A A') (hB:e.SubInfCases B B') (h:A ≤ B):A' ≤ B' :=
  N'.strict ((hA.rel hB).trans (N.rel_eq_zero_of_le h))
/-- 推出e.SubInfCases (A⊔B) (A'⊔B') -/
theorem smEqTop (hA:e.SubInfCases A A') (hB:e.SubInfCases B B'):e.SubInfCases (A ⊔ B) (A' ⊔ B') :=
  ⟨(N.L ι).supClosed hA.1 hB.1, by
    rw [← hA.2, ← hB.2]
    exact congrArg Subtype.val ((e.e ι).map_sup ⟨A, hA.1⟩ ⟨B, hB.1⟩)⟩
/-- 取逆像保持e.SubInfCases -/
theorem comapSubm2 (t:Matrix κ ι R) (hA:e.SubInfCases A A') (hC:e.SubInfCases C C') :
    e.SubInfCases (A ⊓ C.comap t) (A' ⊓ C'.comap t) :=
  ⟨N.inf_comap_mem t _ hA.1 _ hC.1, by rw [← hA.2, ← hC.2]; exact e.comapSubm2 t ⟨A, hA.1⟩ ⟨C, hC.1⟩⟩
/-- 取直和保持e.SubInfCases -/
theorem dirSubmodules (hA:e.SubInfCases A A') (hC:e.SubInfCases C C'):e.SubInfCases (A.directSum C) (A'.directSum C') :=
  ⟨N.directSum_mem _ hA.1 _ hC.1, by rw [← hA.2, ← hC.2]; exact e.dirSubmodules ⟨A, hA.1⟩ ⟨C, hC.1⟩⟩
/-- 改写证映射保持e.SubInfCases -/
theorem map {t:Matrix κ ι R} (ht:ValFinty t) (hA:e.SubInfCases A A'):e.SubInfCases (A.map t) (A'.map t) := by
  classical
  obtain ⟨s, hs⟩ := matIff17.1 ht
  have h := (N.map_mem' t s hs).1 A hA.1
  exact ⟨h, by rw [← hA.2]; exact e.map t ⟨A, hA.1⟩ h ht⟩
/-- 化简证映射保持e.SubInfCases -/
theorem subSubmodules (t:Matrix κ ι R) (hA:e.SubInfCases A A') (hC:e.SubInfCases C C') :
    e.SubInfCases (A.map t ⊔ C) (A'.map t ⊔ C') := by
  classical
  simpa only [directSumSubmsId, Sub.matEqS] using (hA.dirSubmodules hC).map (matCols t)
/-- 展开传递e.SubInfCases条件 -/
theorem unfoldUniv (v:Matrix ι κ R) {U:κ → N.toSMS.Sub Unit} {U':κ → N'.toSMS.Sub Unit}
    (hU: ∀ i, e.SubInfCases (U i) (U' i)) (hA:e.SubInfCases A A'):e.SubInfCases (isUnitGtElim v U ⊔ A) (isUnitGtElim v U' ⊔ A') := by
  classical
  unfold isUnitGtElim
  induction (Finset.univ:Finset κ) using Finset.induction_on with
  | empty => simpa only [Finset.sup_empty, bot_sup_eq] using hA
  | insert i s _ ih =>
    rw [Finset.sup_insert, Finset.sup_insert, sup_assoc, sup_assoc]
    exact (hU i).subSubmodules _ ih
/-- 由同余性传递e.SubInfCases条件 -/
theorem shift (s:ℝ) (hA:e.SubInfCases A A') :
    e.SubInfCases (N.shift s ι ⟨A, hA.1⟩).1 (N'.shift s ι ⟨A', hA.zModIff⟩).1 := by
  obtain ⟨h, rfl⟩ := hA
  exact ⟨(N.shift s ι _).2, congrArg Subtype.val (e.shift s ι _)⟩
/-- 用hU推出e.SubInfCases -/
theorem eval {T:Type} {U:T → N.toSMS.Sub Unit} {U':T → N'.toSMS.Sub Unit} (hU: ∀ a, e.SubInfCases (U a) (U' a))
    (x:GenCases R T ι):e.SubInfCases (x.eval U) (x.eval U') := by
  induction x with
  | gen a => exact hU a
  | dirSubmodules _ _ h h' => exact h.dirSubmodules h'
  | map _ ht _ h => exact h.map ht
  | elimRows t _ _ h h' => exact h.comapSubm2 t h'
end SubInfCases
/-- 由同余性得N'.GeneralPositionA U' -/
theorem gen {T:Type} {U:T → N.toSMS.Sub Unit} {U':T → N'.toSMS.Sub Unit} (hU: ∀ a, e.SubInfCases (U a) (U' a))
    (h:N.GeneralPositionA U):N'.GeneralPositionA U' := by
  refine ⟨fun a => (hU a).zModIff, fun ι _ S' hS' ε hε => ?_⟩
  let S := (e.e ι).symm ⟨S', hS'⟩
  have hS:e.SubInfCases S.1 S' := ⟨S.2, congrArg Subtype.val ((e.e ι).apply_symm_apply ⟨S', hS'⟩)⟩
  obtain ⟨x, hx⟩ := h.2 ι S.1 S.2 ε hε
  exact ⟨x, by rwa [hS.rel (SubInfCases.eval hU x), (SubInfCases.eval hU x).rel hS]⟩
end APF.LatSys.depSR
end
end

/- P.M17746 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
universe u
/-- 选取T满足Nonempty -/
theorem LatSys.exClosedsMvP (N:LatSys.{0} ℤ) (h:N.lamA) :
    ∃ T:CSys, Nonempty (N.depSR T.toLatSys) :=
  (DepCondL.idealBd2 DepCondL.antitone5).elim fun r => ⟨DepCondL.nontrivialProd r h, ⟨DepCondL.topEqAlg r h⟩⟩
namespace CSys
variable {C:CSys} {ι:Type} [Fintype ι] {S S':C.Sub ι}
/-- 将缩放写作C.toLatSys.sub45值 -/
private theorem app8 (φ:ℝ):C.scale φ (C.o.pow ι) = C.toLatSys.sub45 φ ι := C.scale_eq_shift_neg φ ⟨_, C.pow_mem ι⟩
/-- 双向比较得S=S' -/
private theorem sE16 (hS:S ∈ C.C ι) (hS':S' ∈ C.C ι) (h: ∀ φ:ℕ, C.subA φ S = C.subA φ S'):S = S' :=
  le_antisymm (sBd hS hS' fun φ => h φ ▸ le_sup_left) (sBd hS' hS fun φ => h φ ▸ le_sup_left)
/-- subA与缩放换序 -/
private theorem sub22 (t φ:ℝ) (hS:S ∈ C.C ι):C.subA φ (C.scale t S) = C.scale t (C.subA (φ-t) S) :=
  C.scale_sup_scale t φ S hS
end CSys
namespace PreShift
variable {T:Type} [Preorder T] (τ:PreShift T)
/-- 选取V满足e.SubInfCases -/
private theorem LamShift.valuedLeMul {τ:PreShift T} (P:τ.LamShift) {C:CSys} (e:P.N.depSR C.toLatSys) (l:T) :
    ∃ V ∈ C.C Unit, ∀ φ, e.SubInfCases (P.U l ⊔ P.N.sub45 φ Unit) (C.subA φ V) := by
  have self: ∀ φ:ℝ, e.SubInfCases (P.U l ⊔ P.N.sub45 φ Unit) (e.e Unit ⟨_, P.gen.1 (l, φ)⟩).1 :=
    fun φ => ⟨P.gen.1 (l, φ), rfl⟩
  have step: ∀ φ φ':ℝ, φ ≤ φ' → e.SubInfCases (P.U l ⊔ P.N.sub45 φ Unit)
      ((e.e Unit ⟨_, P.gen.1 (l, φ')⟩).1 ⊔ C.scale φ (C.o.pow Unit)) := fun φ φ' h => by
    have := (self φ').smEqTop (e.subtyShift φ)
    rwa [sup_assoc, sup_eq_right.2 (DepCondL.antitoneGt h), ← CSys.app8] at this
  obtain ⟨V, hV, hIcoInclusion⟩ := C.limit (fun n:ℕ => (e.e Unit ⟨_, P.gen.1 (l, n)⟩).1) (fun n => (self n).zModIff)
    fun n => (self n).isomorphicA (step n (n+1:ℕ) (Nat.cast_le.2 n.le_succ))
  refine ⟨V, hV, fun φ => ?_⟩
  have := step φ ⌈φ⌉₊ (Nat.le_ceil φ)
  rwa [← hIcoInclusion, sup_assoc, sup_eq_right.2 (CSys.subNonnegLe (Nat.le_ceil φ) CSys.hSSIdMem)] at this
/-- 双向比较证τ.Real非空 -/
theorem LamShift.localNeZero2 {τ:PreShift T} (P:τ.LamShift) {C:CSys} (e:P.N.depSR C.toLatSys) :
    Nonempty τ.Real := by
  choose V mem hV using P.valuedLeMul e
  refine ⟨{ C := C, U := V, mem := mem, mono := fun l l' h => ?_, unitA := ?_, hEq6 := fun ϑ l => ?_,
            gen := e.gen (fun p => hV p.1 p.2) P.gen, value := fun φ ρ κ _ _ v l => ?_ }⟩
  · exact CSys.sBd (mem l) (mem l') fun φ =>
      le_sup_left.trans ((hV l φ).mono (hV l' φ) (sup_le_sup_right (P.mono h) _))
  · have ho:P.U τ.o = P.N.o.pow Unit := by
      rw [← DepCondL.negZeroEq, ← P.unitA, neg_zero]
      exact le_antisymm (P.mono (τ.lBd2 0 le_rfl _)) (P.mono (τ.lBd _))
    refine CSys.sE16 (mem _) (SMS.Sub.nId C.o ▸ CSys.hSSIdMem) fun φ => (hV τ.o φ).isomorphicA ?_
    rw [ho, CSys.subA, CSys.app8]
    simpa only [SMS.Sub.nId] using e.subtyAux.smEqTop (e.subtyShift (ι := Unit) φ)
  · refine CSys.sE16 (mem _) (C.scaleC _ _ (mem l)) fun φ => (hV _ φ).isomorphicA ?_
    have := (hV l (φ - -ϑ)).shift ϑ
    rw [P.shift, show φ - -ϑ-ϑ = φ by ring, ← neg_neg ϑ, ← C.scale_eq_shift_neg] at this
    rw [CSys.sub22 _ _ (mem l)]
    simpa only [neg_neg] using this
  · have logBd15: ∀ {M:SMS.{0} ℤ} (U:κ → M.Sub Unit) (O:M.Sub Unit),
        (SMS.Sub.isUnitGtElim v fun i => U i ⊔ O) ⊔ O.pow ρ = SMS.Sub.isUnitGtElim v U ⊔ O.pow ρ := fun U O => by
      rw [DepCondL.unfoldUniv, sup_assoc]
      exact congrArg _ (sup_eq_right.2 (Finset.sup_le fun i _ => DepCondL.scalarBd _ O))
    have := (LatSys.depSR.SubInfCases.unfoldUniv v (fun i => hV (l i) φ) (e.subtyShift φ)).intE
    simp only [CSys.subA, CSys.app8] at this ⊢
    rw [← DepCondL.leUnivEq (ι := ρ), ← DepCondL.leUnivEq (ι := ρ), logBd15, logBd15, DepCondL.leUnivEq, DepCondL.leUnivEq] at this
    rw [this, P.value]
namespace Real
variable {τ} (R:τ.Real)
end Real
end PreShift
end APF
end
end

/- P.M02656 -/
section
open Finset (univ mem_univ)
open Filter Topology
open scoped NNReal ENNReal Kronecker
noncomputable section
namespace APF.FlatR.TagRead
open SMS.Sub
/-- 改写估计和的上界 -/
theorem relBd74 (M:MSys.{0} ℚ) {μ:Type} [Fintype μ] {X Y Z K:M.toSMS.Sub μ} (hX:Z ≤ X ⊔ K)
    (hY:Z ≤ Y ⊔ K):M.rel (X ⊔ Y) K+M.rel Z K ≤ M.rel X K+M.rel Y K := by
  have h₁:M.rel (X ⊔ Y) K ≤ M.rel (X ⊔ K) (Y ⊔ K)+M.rel Y K := by
    rw [← M.relE Y K, ← M.relE (X ⊔ K)]
    refine (M.relBd3 (sup_le_sup le_sup_left le_sup_left) K).trans (M.relBd2 _ _ _)
  have h₂:M.rel X K = M.rel (X ⊔ K) (Z ⊔ K)+M.rel Z K := by
    rw [← M.relE X K, ← M.relE Z K, M.rel_add le_sup_right (sup_le hX le_sup_right)]
  rw [h₂, add_right_comm]
  exact add_le_add_left (h₁.trans (add_le_add_left (M.relBd _ (sup_le hY le_sup_right)) _)) _
/-- 反证得x≤y -/
theorem xLeY9 {x y c:ℝ} (h: ∀ v ≥ (0:ℝ), Real.exp v*x ≤ Real.exp v*y+c):x ≤ y := by
  by_contra! hxy
  have h₁ := h (|c| / (x-y)) (div_nonneg (abs_nonneg c) (sub_pos.2 hxy).le)
  have h₂ := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (|c| / (x-y))) (sub_pos.2 hxy).le
  rw [add_mul, div_mul_cancel₀ _ (sub_pos.2 hxy).ne'] at h₂
  nlinarith [le_abs_self c]
variable {C R C' R':Type}
/-- 将r.N化为积 -/
def TagMat5 (r₁:CardMono C R) (r₂:CardMono C' R') (r:CardMono (C × C') (R × R')):Prop :=
  ∀ {ι κ ι' κ':Type} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ'] (b:κ → Tag R) (a:ι → Tag C)
    (m:Matrix κ ι ℚ) (b':κ' → Tag R') (a':ι' → Tag C') (m':Matrix κ' ι' ℚ),
    r.N (fun k:κ × κ' => (b k.1).mul (b' k.2)) (fun i:ι × ι' => (a i.1).mul (a' i.2)) (m ⊗ₖ m') =
      r₁.N b a m*r₂.N b' a' m'
variable {ι κ ι' κ' μ μ':Type} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ'] [Fintype μ] [Fintype μ']
  [DecidableEq μ] [DecidableEq μ']
/-- 将r.N化为和 -/
def ElimMat3 (r:CardMono C R) (c₀:C) (r₀:R) (a:ι → C) (v:Matrix μ ι ℚ):Prop :=
  ∀ c:ℝ, 0 ≤ c → (r.N (subMemL 0 fun _ => r₀) (Sum.elim (subMemL c a) (subMemL 0 fun _:μ => c₀)) (Matrix.fromCols v 1):ℝ) =
    (Real.exp c-1)*r.N (subMemL 0 fun _ => r₀) (subMemL 0 a) v+Fintype.card μ
/-- 将r.N化为和 -/
def ElimMat2 (r:CardMono C R) (c₀:C) (r₀:R) (b:κ → R) (v:Matrix κ μ ℚ):Prop :=
  ∀ c:ℝ, 0 ≤ c →
    (r.N (Sum.elim (subMemL (-c) b) (subMemL 0 fun _:μ => r₀)) (subMemL 0 fun _ => c₀) (Matrix.fromRows v 1):ℝ) =
    (Real.exp c-1)*r.N (subMemL 0 b) (subMemL 0 fun _ => c₀) v+Fintype.card μ
variable {r₁:CardMono C R} {r₂:CardMono C' R'} {r:CardMono (C × C') (R × R')}
/-- 将r.N化为积 -/
theorem TagMat5.subMemL (h:TagMat5 r₁ r₂ r) (b:κ → R) (a:ι → C) (m:Matrix κ ι ℚ) (b':κ' → R') (a':ι' → C')
    (m':Matrix κ' ι' ℚ) :
    (r.N (subMemL 0 fun k:κ × κ' => (b k.1, b' k.2)) (subMemL 0 fun i:ι × ι' => (a i.1, a' i.2)) (m ⊗ₖ m'):ℝ) =
      r₁.N (subMemL 0 b) (subMemL 0 a) m*r₂.N (subMemL 0 b') (subMemL 0 a') m' := by
  rw [← NNReal.coe_mul, ← h]
  simp only [TagRead.subMemL, Tag.mul, add_zero]
  rfl
/-- 逐点，将r.N化为积 -/
theorem subEqExp {r:CardMono C R} (hs:r.LocSm2) (b:κ → Tag R) (a:ι → C) (m:Matrix κ ι ℚ) (c:ℝ) :
    (r.N b (subMemL c a) m:ℝ) = Real.exp c*r.N b (subMemL 0 a) m := by
  rw [← hs.col]
  congr 2
  funext i
  simp [subMemL, Tag.up]
section join
variable {c₀:C} {r₀:R} {tag10:C'} {r₀':R'} {a:ι → C} {a':ι' → C'} (v:Matrix μ ι ℚ) (v':Matrix μ' ι' ℚ)
  (ρ:MonTag r)
omit [DecidableEq μ] in
/-- 反证时用并控制detNeZero2 -/
theorem subLeMat4 (hb': ∀ u j, r.TagMat (u, a' j) (u, tag10)) (h:ℝ) (k₀:Tag (R × R')) :
    detNeZero2 (v ⊗ₖ v') (ρ.U ∘ subMemL h fun i => (a i.1, a' i.2)) ≤
      detNeZero2 (v ⊗ₖ (1:Matrix μ' μ' ℚ)) (ρ.U ∘ subMemL h fun i => (a i.1, tag10)) ⊔ pow _ (ρ.K k₀) := by
  classical
  refine bSmulLe _ _ fun i => ⟨fun j => if j.1 = i.1 then v' j.2 i.2 else 0, fun m => ?_, fun j hj => ?_⟩
  · simp [Fintype.sum_prod_type, Matrix.one_apply]
  · have e:j.1 = i.1 := by by_contra e; exact hj (ite_eq_right e)
    simpa only [Function.comp, subMemL, e] using lowSupLeSupLeftLe ρ (hb' (a i.1) i.2) h k₀
omit [DecidableEq μ'] in
/-- 反证时用并控制detNeZero2 -/
theorem subLeMat3 (hb: ∀ i u', r.TagMat (a i, u') (c₀, u')) (h:ℝ) (k₀:Tag (R × R')) :
    detNeZero2 (v ⊗ₖ v') (ρ.U ∘ subMemL h fun i => (a i.1, a' i.2)) ≤
      detNeZero2 ((1:Matrix μ μ ℚ) ⊗ₖ v') (ρ.U ∘ subMemL h fun i => (c₀, a' i.2)) ⊔ pow _ (ρ.K k₀) := by
  classical
  refine bSmulLe _ _ fun i => ⟨fun j => if j.2 = i.2 then v j.1 i.1 else 0, fun m => ?_, fun j hj => ?_⟩
  · simp [Fintype.sum_prod_type, Matrix.one_apply, mul_comm]
  · have e:j.2 = i.2 := by by_contra e; exact hj (ite_eq_right e)
    simpa only [Function.comp, subMemL, e] using lowSupLeSupLeftLe ρ (hb i.1 (a' i.2)) h k₀
/-- 按左右分支定义elim63 -/
def elim63 (c₀:C) (tag10:C') (a:ι → C) (a':ι' → C') (μ μ':Type):(ι × μ') ⊕ (μ × ι') → C × C' :=
  Sum.elim (fun i => (a i.1, tag10)) fun i => (c₀, a' i.2)
/-- 逐点，将detNeZero2化为并 -/
theorem mat725 (h:ℝ) :
    detNeZero2 (Matrix.fromCols (v ⊗ₖ (1:Matrix μ' μ' ℚ)) ((1:Matrix μ μ ℚ) ⊗ₖ v'))
        (ρ.U ∘ subMemL h (elim63 c₀ tag10 a a' μ μ')) =
      detNeZero2 (v ⊗ₖ (1:Matrix μ' μ' ℚ)) (ρ.U ∘ subMemL h fun i => (a i.1, tag10)) ⊔
        detNeZero2 ((1:Matrix μ μ ℚ) ⊗ₖ v') (ρ.U ∘ subMemL h fun i => (c₀, a' i.2)) := by
  rw [← mat68]
  congr 1
  funext i
  cases i <;> rfl
/-- 用并控制detNeZero2 -/
theorem matLeSubMem (h:ℝ) :
    detNeZero2 (Matrix.fromCols v 1 ⊗ₖ Matrix.fromCols v' 1) (ρ.U ∘ fun i =>
        (Sum.elim (subMemL h a) (subMemL 0 fun _:μ => c₀) i.1).mul (Sum.elim (subMemL h a') (subMemL 0 fun _:μ' => tag10) i.2)) ≤
      (detNeZero2 (v ⊗ₖ v') (ρ.U ∘ subMemL (h+h) fun i => (a i.1, a' i.2)) ⊔
        detNeZero2 (Matrix.fromCols (v ⊗ₖ (1:Matrix μ' μ' ℚ)) ((1:Matrix μ μ ℚ) ⊗ₖ v'))
          (ρ.U ∘ subMemL h (elim63 c₀ tag10 a a' μ μ'))) ⊔
        detNeZero2 ((1:Matrix μ μ ℚ) ⊗ₖ (1:Matrix μ' μ' ℚ)) (ρ.U ∘ subMemL 0 fun _ => (c₀, tag10)) := by
  rw [mat725]
  refine bBd7 ?_
  rintro ⟨i | i, j | j⟩ <;> simp only [Function.comp, Sum.elim_inl, Sum.elim_inr, subMemL, Tag.mul, add_zero, zero_add]
  · refine le_sup_of_le_left (le_sup_of_le_left (le_trans ?_ (scalarBd4 _ _ (i, j))))
    exact le_rfl
  · refine le_sup_of_le_left (le_sup_of_le_right (le_sup_of_le_left (le_trans ?_ (scalarBd4 _ _ (i, j)))))
    exact le_rfl
  · refine le_sup_of_le_left (le_sup_of_le_right (le_sup_of_le_right (le_trans ?_ (scalarBd4 _ _ (i, j)))))
    exact le_rfl
  · refine le_sup_of_le_right (le_trans ?_ (scalarBd4 _ _ (i, j)))
    exact le_rfl
variable {v v'}
/-- 双向比较，将r.N化为和 -/
theorem subMem15 (hs:r.LocSm2) (hm:TagMat5 r₁ r₂ r) (hp:ElimMat3 r₁ c₀ r₀ a v) (hp':ElimMat3 r₂ tag10 r₀' a' v')
    (hu:(r₁.N (subMemL 0 fun _ => r₀) (subMemL 0 fun _ => c₀) (1:Matrix μ μ ℚ):ℝ) = Fintype.card μ)
    (hu':(r₂.N (subMemL 0 fun _ => r₀') (subMemL 0 fun _ => tag10) (1:Matrix μ' μ' ℚ):ℝ) = Fintype.card μ')
    (hb: ∀ i u', r.TagMat (a i, u') (c₀, u')) (hb': ∀ u j, r.TagMat (u, a' j) (u, tag10)) :
    (r.N (subMemL 0 fun _ => (r₀, r₀')) (subMemL 0 (elim63 c₀ tag10 a a' μ μ'))
      (Matrix.fromCols (v ⊗ₖ (1:Matrix μ' μ' ℚ)) ((1:Matrix μ μ ℚ) ⊗ₖ v')):ℝ) =
      r₁.N (subMemL 0 fun _ => r₀) (subMemL 0 a) v*Fintype.card μ' +
        Fintype.card μ*r₂.N (subMemL 0 fun _ => r₀') (subMemL 0 a') v' -
        r₁.N (subMemL 0 fun _ => r₀) (subMemL 0 a) v*r₂.N (subMemL 0 fun _ => r₀') (subMemL 0 a') v' := by
  obtain ⟨ρ⟩ := r.hcolsMat
  have hl: ∀ {ν:Type} [Fintype ν] (t:ν → Tag (C × C')) (q:Matrix (μ × μ') ν ℚ),
      ρ.M.rel (detNeZero2 q (ρ.U ∘ t)) (pow _ (ρ.K ⟨(r₀, r₀'), 0⟩)) = r.N (subMemL 0 fun _ => (r₀, r₀')) t q :=
    fun t q => rel27 ρ t _ q
  have hD := hm.subMemL (fun _:μ => r₀) a v (fun _:μ' => r₀') a' v'
  have hA := hm.subMemL (fun _:μ => r₀) a v (fun _:μ' => r₀') (fun _:μ' => tag10) 1
  have hB := hm.subMemL (fun _:μ => r₀) (fun _:μ => c₀) 1 (fun _:μ' => r₀') a' v'
  have hM := hm.subMemL (fun _:μ => r₀) (fun _:μ => c₀) 1 (fun _:μ' => r₀') (fun _:μ' => tag10) 1
  rw [hu'] at hA hM
  rw [hu] at hB hM
  refine le_antisymm ?_ ?_
  · have h := relBd74 ρ.M.toMSys (subLeMat4 v v' ρ hb' 0 ⟨(r₀, r₀'), 0⟩)
      (subLeMat3 v v' ρ hb 0 ⟨(r₀, r₀'), 0⟩)
    rw [← mat725, hl, hl, hl, hl, ← ENNReal.coe_add, ← ENNReal.coe_add, ENNReal.coe_le_coe,
      ← NNReal.coe_le_coe, NNReal.coe_add, NNReal.coe_add, hD, hA, hB] at h
    linarith
  · refine xLeY9 (c := Fintype.card μ*Fintype.card μ' -
      (Fintype.card μ-r₁.N (subMemL 0 fun _ => r₀) (subMemL 0 a) v) *
        (Fintype.card μ'-r₂.N (subMemL 0 fun _ => r₀') (subMemL 0 a') v')) fun c hc => ?_
    have h₁:detNeZero2 (v ⊗ₖ v') (ρ.U ∘ subMemL c fun i => (a i.1, a' i.2)) ≤
        detNeZero2 (v ⊗ₖ v') (ρ.U ∘ subMemL (c+c) fun i => (a i.1, a' i.2)) ⊔ pow _ (ρ.K ⟨(r₀, r₀'), 0⟩) :=
      le_sup_of_le_left (Finset.sup_mono_fun fun i _ => monoE _ (ρ.monotone7 ⟨rfl, le_add_of_nonneg_right hc⟩))
    have h₂ := (subLeMat4 (a := a) v v' ρ hb' c ⟨(r₀, r₀'), 0⟩).trans
      (sup_le_sup_right (le_sup_left.trans (mat725 (c₀ := c₀) (a' := a') v v' ρ c).ge) _)
    have h₃ := relBd74 ρ.M.toMSys h₁ h₂
    have h₄ := (ρ.M.relBd3 (matLeSubMem (c₀ := c₀) (tag10 := tag10) (a := a) (a' := a') v v' ρ c)
      (pow _ (ρ.K ⟨(r₀, r₀'), 0⟩))).trans (le_self_add.trans (relBd74 ρ.M.toMSys bot_le bot_le))
    have h := (add_le_add_left h₄ _).trans ((add_right_comm _ _ _).le.trans (add_le_add_left h₃ _))
    have hE := hm (subMemL 0 fun _:μ => r₀) (Sum.elim (subMemL c a) (subMemL 0 fun _:μ => c₀)) (Matrix.fromCols v 1)
      (subMemL 0 fun _:μ' => r₀') (Sum.elim (subMemL c a') (subMemL 0 fun _:μ' => tag10)) (Matrix.fromCols v' 1)
    have e:(fun k:μ × μ' => (subMemL 0 (fun _ => r₀) k.1).mul (subMemL 0 (fun _ => r₀') k.2)) =
        subMemL 0 fun _ => (r₀, r₀') := by funext k; simp [subMemL, Tag.mul]
    rw [e] at hE
    rw [hl, hl, hl, hl, hl, hE, ← ENNReal.coe_add, ← ENNReal.coe_add, ← ENNReal.coe_add, ENNReal.coe_le_coe,
      ← NNReal.coe_le_coe] at h
    simp only [NNReal.coe_add, NNReal.coe_mul] at h
    rw [hp c hc, hp' c hc, subEqExp hs _ _ _ c, subEqExp hs _ _ _ (c+c), subEqExp hs _ _ _ c, hD, hM,
      Real.exp_add] at h
    linarith
end join
omit [Fintype ι] in
/-- 按定义，将复合写作subMemL值 -/
theorem tagEqSubMem (h:ℝ) (a:ι → C):Tag.exAlgClos ∘ subMemL h a = subMemL (-h) a := rfl
/-- 改写求r.matGroup.N的值 -/
theorem subMem28 (r:CardMono C R) (b:κ → C) (a:ι → R) (m:Matrix κ ι ℚ) :
    r.matGroup.N (subMemL 0 b) (subMemL 0 a) m = r.N (subMemL 0 a) (subMemL 0 b) m.transpose := by
  rw [r.tagE, tagEqSubMem, tagEqSubMem, neg_zero]
/-- 逐点传递TagMat5条件 -/
theorem TagMat5.matGroup (h:TagMat5 r₁ r₂ r):TagMat5 r₁.matGroup r₂.matGroup r.matGroup := fun b a m b' a' m' => by
  rw [r.tagE, r₁.tagE, r₂.tagE, ← h, Matrix.kroneckerMap_transpose]
  congr 1 <;> funext i <;> simp [Tag.exAlgClos, Tag.mul, add_comm]
/-- 改写验证ElimMat3 -/
theorem ElimMat2.matGroup {r:CardMono C R} {c₀:C} {r₀:R} {b:κ → R} {v:Matrix κ μ ℚ} (h:ElimMat2 r c₀ r₀ b v) :
    ElimMat3 r.matGroup r₀ c₀ b v.transpose := fun c hc => by
  rw [subMem28, r.tagE, Sum.comp_elim, tagEqSubMem, tagEqSubMem, tagEqSubMem, neg_zero, Matrix.transpose_fromCols,
    Matrix.transpose_transpose, Matrix.transpose_one, h c hc]
/-- 逐点得r.matGroup.TagMat τ t₀ -/
theorem tagElim {r:CardMono C R} {τ t₀:R} (h:r.TagMat2 τ t₀):r.matGroup.TagMat τ t₀ := fun b a m c => by
  have e: ∀ τ:R, (Tag.exAlgClos ∘ fun o:Option _ => o.elim ⟨τ, c⟩ a) = fun o => o.elim ⟨τ, -c⟩ (Tag.exAlgClos ∘ a) :=
    fun τ => funext fun o => by cases o <;> rfl
  rw [r.tagE, r.tagE, e, e]
  exact h _ _ _ _
/-- 将r.N化为和 -/
theorem subMemE11 {c₀:C} {r₀:R} {tag10:C'} {r₀':R'} {b:κ → R} {b':κ' → R'} {p:Matrix κ μ ℚ}
    {p':Matrix κ' μ' ℚ} (hs:r.LocSm2) (hm:TagMat5 r₁ r₂ r) (hp:ElimMat2 r₁ c₀ r₀ b p)
    (hp':ElimMat2 r₂ tag10 r₀' b' p')
    (hu:(r₁.N (subMemL 0 fun _ => r₀) (subMemL 0 fun _ => c₀) (1:Matrix μ μ ℚ):ℝ) = Fintype.card μ)
    (hu':(r₂.N (subMemL 0 fun _ => r₀') (subMemL 0 fun _ => tag10) (1:Matrix μ' μ' ℚ):ℝ) = Fintype.card μ')
    (hb: ∀ k τ', r.TagMat2 (b k, τ') (r₀, τ')) (hb': ∀ τ k, r.TagMat2 (τ, b' k) (τ, r₀')) :
    (r.N (subMemL 0 (elim63 r₀ r₀' b b' μ μ')) (subMemL 0 fun _ => (c₀, tag10))
      (Matrix.fromRows (p ⊗ₖ (1:Matrix μ' μ' ℚ)) ((1:Matrix μ μ ℚ) ⊗ₖ p')):ℝ) =
      r₁.N (subMemL 0 b) (subMemL 0 fun _ => c₀) p*Fintype.card μ' +
        Fintype.card μ*r₂.N (subMemL 0 b') (subMemL 0 fun _ => tag10) p' -
        r₁.N (subMemL 0 b) (subMemL 0 fun _ => c₀) p*r₂.N (subMemL 0 b') (subMemL 0 fun _ => tag10) p' := by
  have h := subMem15 hs.matGroup hm.matGroup hp.matGroup hp'.matGroup (by rw [subMem28, Matrix.transpose_one, hu])
    (by rw [subMem28, Matrix.transpose_one, hu']) (fun k τ' => tagElim (hb k τ')) fun τ k => tagElim (hb' τ k)
  simpa only [subMem28, Matrix.transpose_fromCols, ← Matrix.kroneckerMap_transpose, Matrix.transpose_transpose,
    Matrix.transpose_one] using h
end APF.FlatR.TagRead
end
end

/- P.M25886 -/
section
open Finset (univ mem_univ)
open scoped NNReal ENNReal
noncomputable section
namespace APF.FlatR.TagRead
open SMS.Sub MonTag
variable {C R:Type} {r r':CardMono C R} {ρ:MonTag r} {ρ':MonTag r'} {k₀:Tag R}
  {A B:ρ.Sub Unit} {A' B':ρ'.Sub Unit} {ι κ μ:Type} [Fintype ι] [Fintype κ] [Fintype μ]
/-- 要求存在X满足有界条件 -/
def ReadH (k₀:Tag R) (W:SubRead ρ.M A B) (W':SubRead ρ'.M A' B') (ι:Type) [Fintype ι] (S:W.N.Sub ι)
    (S':W'.N.Sub ι):Prop :=
  ∃ X X', SubInfCases ρ ρ' (fun _:Unit => k₀) ι X X' ∧ (pow ι B ≤ X ∧ X ≤ pow ι A ∧ W.read ι X = S) ∧
    (pow ι B' ≤ X' ∧ X' ≤ pow ι A' ∧ W'.read ι X' = S')
/-- 将low值化为ρ.K k₀ -/
theorem low4 (ρ:MonTag r) (k₀:Tag R):ρ.low (fun _:Unit => k₀) = ρ.K k₀ :=
  le_antisymm (lowBd ρ (fun _:Unit => k₀) ()) (Finset.le_inf fun _ _ => le_rfl)
variable {W:SubRead ρ.M A B} {W':SubRead ρ'.M A' B'}
namespace ReadH
/-- 改写得W'.N.rel S' T'=W.N.rel S T -/
theorem rel11 (hN: ∀ {ι κ:Type} [Fintype ι] [Fintype κ] (b:κ → Tag R) (a:ι → Tag C) (m:Matrix κ ι ℚ),
      r'.N b a m = r.N b a m) {S S' T T'} (h:ReadH k₀ W W' ι S S') (h₀:ReadH k₀ W W' ι T T') :
    W'.N.rel S' T' = W.N.rel S T := by
  obtain ⟨X, X', hX, ⟨h₁, h₂, rfl⟩, h₁', h₂', rfl⟩ := h
  obtain ⟨Y, Y', hY, ⟨h₃, h₄, rfl⟩, h₃', hPowDvdAdd, rfl⟩ := h₀
  rw [W.rel15 ι _ _ h₁ h₂ h₃ h₄, W'.rel15 ι _ _ h₁' h₂' h₃' hPowDvdAdd,
    SubInfCases.ideal5 (c := 1) (fun b a m => by rw [hN, one_mul]) hX hY, ENNReal.coe_one, one_mul]
/-- 按定义传递ReadH条件 -/
theorem smEqTop {S S' T T'} (h:ReadH k₀ W W' ι S S') (h₀:ReadH k₀ W W' ι T T'):ReadH k₀ W W' ι (S ⊔ T) (S' ⊔ T') := by
  obtain ⟨X, X', hX, ⟨h₁, h₂, rfl⟩, h₁', h₂', rfl⟩ := h
  obtain ⟨Y, Y', hY, ⟨h₃, h₄, rfl⟩, h₃', hPowDvdAdd, rfl⟩ := h₀
  exact ⟨X ⊔ Y, X' ⊔ Y', hX.sup hY, ⟨le_sup_of_le_left h₁, sup_le h₂ h₄, W.hTBound ι _ _ h₁ h₂ h₃ h₄⟩,
    le_sup_of_le_left h₁', sup_le h₂' hPowDvdAdd, W'.hTBound ι _ _ h₁' h₂' h₃' hPowDvdAdd⟩
/-- 按定义传递ReadH条件 -/
theorem degLeN {S S' T T'} (h:ReadH k₀ W W' ι S S') (h₀:ReadH k₀ W W' ι T T'):ReadH k₀ W W' ι (S ⊓ T) (S' ⊓ T') := by
  obtain ⟨X, X', hX, ⟨h₁, h₂, rfl⟩, h₁', h₂', rfl⟩ := h
  obtain ⟨Y, Y', hY, ⟨h₃, h₄, rfl⟩, h₃', hPowDvdAdd, rfl⟩ := h₀
  exact ⟨X ⊓ Y, X' ⊓ Y', hX.inf hY, ⟨le_inf h₁ h₃, inf_le_of_left_le h₂, W.readE ι _ _ h₁ h₂ h₃ h₄⟩,
    le_inf h₁' h₃', inf_le_of_left_le h₂', W'.readE ι _ _ h₁' h₂' h₃' hPowDvdAdd⟩
end ReadH
/-- 要求SrcSrc含hA及hB -/
structure SrcSrc (c₀:Tag C) (k₀:Tag R) (A B:ρ.Sub Unit) (A' B':ρ'.Sub Unit):Prop where
  hA:A = ρ.U c₀ ⊔ ρ.K k₀
  hB:B = ρ.K k₀
  hA':A' = ρ'.U c₀ ⊔ ρ'.K k₀
  hB':B' = ρ'.K k₀
  hN: ∀ {ι κ:Type} [Fintype ι] [Fintype κ] (b:κ → Tag R) (a:ι → Tag C) (m:Matrix κ ι ℚ),
    r'.N b a m = r.N b a m
namespace SrcSrc
variable {c₀:Tag C} (L:SrcSrc c₀ k₀ A B A' B')
include L
/-- 改写得B≤A -/
theorem le:B ≤ A := by rw [L.hA, L.hB]; exact le_sup_right
/-- 改写得B'≤A' -/
theorem le':B' ≤ A' := by rw [L.hA', L.hB']; exact le_sup_right
/-- 按定义证映射保持ReadH -/
theorem map (t:Matrix κ ι ℚ) {S S'} (h:ReadH k₀ W W' ι S S'):ReadH k₀ W W' κ (S.map t) (S'.map t) := by
  obtain ⟨X, X', hX, ⟨h₁, h₂, rfl⟩, h₁', h₂', rfl⟩ := h
  have hc := hX.map t
  rw [low4, low4, ← L.hB, ← L.hB'] at hc
  exact ⟨_, _, hc, ⟨le_sup_right, sup_le ((monoE t h₂).trans (arMemLe t A)) (spanBd2 L.le),
    W.matrixSub_6 t X h₁ h₂⟩, le_sup_right, sup_le ((monoE t h₂').trans (arMemLe t A')) (spanBd2 L.le'),
    W'.matrixSub_6 t X' h₁' h₂'⟩
/-- 化简得ReadH k₀ W W' Unit⊤⊤ -/
theorem read9:ReadH k₀ W W' Unit ⊤ ⊤ := by
  have hc := SubInfCases.basic (ρ := ρ) (ρ' := ρ') (b₀ := fun _:Unit => k₀) (fun _:Unit => c₀) (Empty.elim:Empty → _)
    (1:Matrix Unit Unit ℚ) 0 (1:Matrix Unit Unit ℚ)
  have e: ∀ {s:CardMono C R} (σ:MonTag s), σ.U ∘ (fun _:Unit => c₀) = fun _ => σ.U c₀ := fun _ => rfl
  simp only [top7, inf_top_eq, SMS.Sub.matEqS, low4, nId, e, mat65, mat109] at hc
  rw [← L.hA, ← L.hA'] at hc
  exact ⟨_, _, hc, ⟨(nId B).le.trans L.le, (nId A).ge, (congrArg _ (nId A).symm).trans (W.hReadEqTop _)⟩,
    (nId B').le.trans L.le', (nId A').ge, (congrArg _ (nId A').symm).trans (W'.hReadEqTop _)⟩
/-- 改写得ReadH k₀ W W' ι⊥⊥ -/
theorem numEqOne (ι:Type) [Fintype ι]:ReadH k₀ W W' ι ⊥ ⊥ := by
  have h := L.map (W := W) (W' := W') (0:Matrix ι Unit ℚ) L.read9
  have e: ∀ (M:SMS.{0} ℚ), (⊤ : M.Sub Unit).map (0:Matrix ι Unit ℚ) = ⊥ := fun M =>
    le_bot_iff.1 (comapSmIff3.2 (comapEqTop _).ge)
  rwa [e, e] at h
/-- 取上确界保持ReadH -/
theorem readSup {J:Type} (s:Finset J) {S:J → W.N.Sub ι} {S':J → W'.N.Sub ι}
    (h: ∀ j, ReadH k₀ W W' ι (S j) (S' j)):ReadH k₀ W W' ι (s.sup S) (s.sup S') := by
  classical
  induction s using Finset.induction_on with
  | empty => exact L.numEqOne ι
  | insert j s _ ih => rw [Finset.sup_insert, Finset.sup_insert]; exact (h j).smEqTop ih
/-- 验证detNeZero2满足ReadH -/
theorem detNeZero2 (q:Matrix μ ι ℚ) {U:ι → W.N.Sub Unit} {U':ι → W'.N.Sub Unit}
    (h: ∀ i, ReadH k₀ W W' Unit (U i) (U' i)):ReadH k₀ W W' μ (detNeZero2 q U) (detNeZero2 q U') :=
  L.readSup univ fun i => L.map _ (h i)
/-- 改写得ReadH k₀ W W' ι⊤⊤ -/
theorem top (ι:Type) [Fintype ι]:ReadH k₀ W W' ι ⊤ ⊤ := by
  classical
  have h := L.detNeZero2 (W := W) (W' := W') (1:Matrix ι ι ℚ) fun _ => L.read9
  rwa [mat65, mat65, mat109, mat109, subEqTop3, subEqTop3] at h
/-- 取逆像保持ReadH -/
theorem comapSm (t:Matrix κ ι ℚ) {T T'} (h:ReadH k₀ W W' κ T T'):ReadH k₀ W W' ι (T.comap t) (T'.comap t) := by
  obtain ⟨X, X', hX, ⟨h₁, h₂, e⟩, h₁', h₂', e'⟩ := L.top (W := W) (W' := W') ι
  obtain rfl:X = pow ι A := h₂.antisymm (ρ.M.strict (by
    rw [← W.rel15 ι _ _ (spanBd2 L.le) le_rfl h₁ h₂, e]; exact W.N.rel_eq_zero_of_le le_top))
  obtain rfl:X' = pow ι A' := h₂'.antisymm (ρ'.M.strict (by
    rw [← W'.rel15 ι _ _ (spanBd2 L.le') le_rfl h₁' h₂', e']; exact W'.N.rel_eq_zero_of_le le_top))
  obtain ⟨Y, Y', hY, ⟨h₃, h₄, rfl⟩, h₃', hPowDvdAdd, rfl⟩ := h
  exact ⟨_, _, hX.comap t hY,
    ⟨le_inf h₁ (comapSmIff3.1 ((arMemLe t B).trans h₃)), inf_le_left, W.matrixSub_8 t Y h₃ h₄⟩,
    le_inf h₁' (comapSmIff3.1 ((arMemLe t B').trans h₃')), inf_le_left, W'.matrixSub_8 t Y' h₃' hPowDvdAdd⟩
/-- 取下确界保持ReadH -/
theorem readInf {J:Type} (s:Finset J) {S:J → W.N.Sub ι} {S':J → W'.N.Sub ι}
    (h: ∀ j, ReadH k₀ W W' ι (S j) (S' j)):ReadH k₀ W W' ι (s.inf S) (s.inf S') := by
  classical
  induction s using Finset.induction_on with
  | empty => exact L.top ι
  | insert j s _ ih => rw [Finset.inf_insert, Finset.inf_insert]; exact (h j).degLeN ih
/-- 验证mvPIffEval满足ReadH -/
theorem mvPIffEval (p:Matrix κ μ ℚ) {K:κ → W.N.Sub Unit} {K':κ → W'.N.Sub Unit}
    (h: ∀ k, ReadH k₀ W W' Unit (K k) (K' k)):ReadH k₀ W W' μ (mvPIffEval p K) (mvPIffEval p K') :=
  L.readInf univ fun k => L.comapSm _ (h k)
/-- 改写传递ReadH条件 -/
theorem single2 {S S' T T'} (hS:ReadH k₀ W W' ι S S') (hT:ReadH k₀ W W' κ T T') :
    ReadH k₀ W W' (ι × κ) (S.rectProd T) (S'.rectProd T') := by
  rw [singleE2, singleE2]
  exact (L.readInf univ fun _ => L.comapSm _ hS).degLeN (L.readInf univ fun _ => L.comapSm _ hT)
/-- 改写得FMS.rank S=FMS.rank S' -/
theorem rel11 {S S'} (h:ReadH k₀ W W' ι S S'):FMS.rank S = FMS.rank S' := by
  rw [FMS.rank, FMS.rank, h.rel11 L.hN (L.numEqOne ι)]
/-- 选取S满足ReadH -/
theorem logEqExp {𝒰:Set (W.N.Sub Unit)} {Q:W'.N.Sub Unit → Prop} (ht:Q ⊤) (hb:Q ⊥)
    (h𝒰: ∀ U ∈ 𝒰, ∃ U', ReadH k₀ W W' Unit U U' ∧ Q U') {S:W.N.Sub ι} (hS:SubCases 𝒰 ι S) :
    ∃ S', ReadH k₀ W W' ι S S' ∧ ∃ (κ:Type) (_:Fintype κ) (U':κ → W'.N.Sub Unit), (∀ k, Q (U' k)) ∧
      ((∃ q, S' = FlatR.detNeZero2 q U') ∨ ∃ p, S' = FlatR.mvPIffEval p U') := by
  obtain ⟨κ, _, U, hU, hform⟩ := subEqBot16 hS
  have: ∀ k, ∃ U', ReadH k₀ W W' Unit (U k) U' ∧ Q U' := fun k => by
    rcases hU k with h | h | h
    · exact h𝒰 _ h
    · exact ⟨⊤, h ▸ L.read9, ht⟩
    · exact ⟨⊥, h ▸ L.numEqOne Unit, hb⟩
  choose U' hU' hQ using this
  rcases hform with ⟨q, rfl⟩ | ⟨p, rfl⟩
  · exact ⟨_, L.detNeZero2 q hU', κ, _, U', hQ, .inl ⟨q, rfl⟩⟩
  · exact ⟨_, L.mvPIffEval p hU', κ, _, U', hQ, .inr ⟨p, rfl⟩⟩
end SrcSrc
/-- 改写证ρ.evRange的上下界 -/
theorem leSupRightLeRflLe (ρ:MonTag r) (k₀:Tag R) (γ:ℝ → C) (c b:ℝ) :
    ρ.K k₀ ≤ ρ.evRange k₀ γ c b ∧ ρ.evRange k₀ γ c b ≤ ρ.U ⟨γ 0, c⟩ ⊔ ρ.K k₀ :=
  ⟨(ρ.isGLBEqMul k₀ γ c b).2 fun _ ⟨_, _, e⟩ => e ▸ le_sup_right,
    (ρ.isGLBEqMul k₀ γ c b).1 ⟨0, le_rfl, by rw [zero_mul, sub_zero]⟩⟩
/-- 构造ReadH所需见证 -/
theorem SrcSrc.evRange {γ:ℝ → C} {c:ℝ} (L:SrcSrc ⟨γ 0, c⟩ k₀ A B A' B') (b:ℝ) :
    ReadH k₀ W W' Unit (W.read Unit (ρ.evRange k₀ γ c b)) (W'.read Unit (ρ'.evRange k₀ γ c b)) := by
  refine ⟨_, _, ρ.readGt ρ' k₀ γ c b, ⟨?_, ?_, rfl⟩, ?_, ?_, rfl⟩ <;> rw [nId]
  · rw [L.hB]; exact (leSupRightLeRflLe ρ k₀ γ c b).1
  · rw [L.hA]; exact (leSupRightLeRflLe ρ k₀ γ c b).2
  · rw [L.hB']; exact (leSupRightLeRflLe ρ' k₀ γ c b).1
  · rw [L.hA']; exact (leSupRightLeRflLe ρ' k₀ γ c b).2
end APF.FlatR.TagRead
end
end

/- P.M76174 -/
section
open Finset (univ mem_univ)
open scoped NNReal ENNReal Kronecker
noncomputable section
namespace APF.FlatR.TagRead
open SMS.Sub
variable {r₀:CardMono (PathP BinIdx) (PathP BinIdx)} {I:Finset BinIdx} (F:InjTag r₀ I)
  {ι κ μ:Type} [Fintype ι] [Fintype κ] [Fintype μ]
/-- 要求高斯模型中传递u条件 -/
def PullSMon (u:F.C):Prop := u = F.pc PathP.zero ∨ ∃ x b, TagH I x ∧ 0 < valBd22 I x ∧ u = F.injectiveIdentity x b
/-- 要求高斯模型中传递τ条件 -/
def EvalIffH (τ:F.R):Prop := τ = F.pr PathP.zero ∨ ∃ x b, TagH I x ∧ 0 < valBd22 I x ∧ τ = F.sτ x b
/-- 把F.r.N化为基数 -/
theorem filterLeMul2 (μ:Type) [Fintype μ] [DecidableEq μ] :
    (F.r.N (subMemL 0 fun _ => F.pr PathP.zero) (subMemL 0 fun _ => F.pc PathP.zero) (1:Matrix μ μ ℚ):ℝ) =
      Fintype.card μ := by
  have h := F.extendEqExp (ρ := μ) (Empty.elim:Empty → F.C) 0 0 le_rfl fun i => i.elim
  rw [Real.exp_zero, sub_self, zero_mul, zero_add,
    ← F.r.reindexA _ _ _ (Equiv.emptySum Empty μ).symm (Equiv.refl μ)] at h
  exact h
/-- 验证高斯模型的ElimMat3 -/
theorem extendEqExp [DecidableEq μ] {a:ι → F.C} (ha: ∀ i, PullSMon F (a i)) (v:Matrix μ ι ℚ) :
    ElimMat3 F.r (F.pc PathP.zero) (F.pr PathP.zero) a v := fun c hc => F.extendEqExp a v c hc ha
/-- 验证高斯模型的ElimMat2 -/
theorem evalIff20 [DecidableEq μ] {b:κ → F.R} (hb: ∀ k, EvalIffH F (b k)) (v:Matrix κ μ ℚ) :
    ElimMat2 F.r (F.pc PathP.zero) (F.pr PathP.zero) b v := fun c hc => F.evalIff20 b v c hc hb
/-- 要求RankMat含mat95及pow26 -/
structure RankMat {C R:Type} (r:CardMono C R) (traceEqZero:F.C → C) (fr:F.R → R):Prop where
  mat95:r.LocSm2
  pow26: ∀ {ι κ:Type} [Fintype ι] [Fintype κ] (b:κ → Tag F.R) (a:ι → Tag F.C) (m:Matrix κ ι ℚ),
    r.N (Tag.map fr ∘ b) (Tag.map traceEqZero ∘ a) m = F.r.N b a m
  inrExtend3: ∀ u, PullSMon F u → r.TagMat (traceEqZero u) (traceEqZero (F.pc PathP.zero))
  inrExtend: ∀ τ, EvalIffH F τ → r.TagMat2 (fr τ) (fr (F.pr PathP.zero))
variable {F} {C R:Type} {r:CardMono C R} {traceEqZero:F.C → C} {fr:F.R → R} {ρ:MonTag r}
/-- 验证traceEqZero满足U -/
def EvalNe (traceEqZero:F.C → C) (fr:F.R → R) {c₀:C} {t₀:R} (W:AMAlg ρ c₀ t₀) (U:W.N.Sub Unit):Prop :=
  U = ⊥ ∨ U = ⊤ ∨ ∃ u τ, PullSMon F u ∧ EvalIffH F τ ∧ U = evalNe W (traceEqZero u) ∧ U = cardEqLinMap W (fr τ)
/-- 推出gsReal2 0 b=0∨gsReal2 0 b=1 -/
theorem unfoldEq3 (b:ℝ):gsReal2 0 b = 0 ∨ gsReal2 0 b = 1 := by
  unfold gsReal2
  by_cases hb:b ≤ 0
  · right; simp [hb]
  · left; simp [hb]
namespace RankMat
variable (E:RankMat F r traceEqZero fr) (W:AMAlg ρ (traceEqZero (F.pc PathP.zero)) (fr (F.pr PathP.zero)))
include E
/-- 将ackMem值化为F.r.ackMem b a -/
theorem ackEqExp (b:Tag F.R) (a:Tag F.C):r.ackMem (b.map fr) (a.map traceEqZero) = F.r.ackMem b a :=
  congrArg NNReal.toReal (E.pow26 (fun _:Unit => b) (fun _:Unit => a) 1)
/-- 按定义，把秩化为F.r.N -/
theorem evalNeSubMem {a:ι → F.C} (ha: ∀ i, PullSMon F (a i)) (q:Matrix μ ι ℚ) :
    FMS.rank (M := W.N) (detNeZero2 q fun i => evalNe W (traceEqZero (a i))) = F.r.N (subMemL 0 fun _ => F.pr PathP.zero) (subMemL 0 a) q := by
  rw [TagRead.evalNeSubMem (fun i => E.inrExtend3 _ (ha i)), ← E.pow26]
  rfl
/-- 按定义，将FMS.rank化为差 -/
theorem subMat [DecidableEq μ] {b:κ → F.R} (hb: ∀ k, EvalIffH F (b k)) (p:Matrix κ μ ℚ) :
    FMS.rank (M := W.N) (mvPIffEval p fun k => cardEqLinMap W (fr (b k))) =
      Fintype.card μ-F.r.N (subMemL 0 b) (subMemL 0 fun _ => F.pc PathP.zero) p := by
  rw [TagRead.subMat (fun k => E.inrExtend _ (hb k)), ← filterLeMul2 F μ, ← E.pow26, ← E.pow26]
  rfl
/-- 化简证秩为一 -/
theorem subEqCard:FMS.rank (⊤ : W.N.Sub Unit) = 1 := by
  have h := E.subMat W (μ := Unit) (b := (Empty.elim:Empty → F.R)) (fun k => k.elim) 0
  simpa [top7, F.r.zero] using h
/-- 构造EuclideanInner所需见证 -/
theorem arEval (h:MatTag r₀) {x:PathP BinIdx} (hx:TagH I x) :
    EuclideanInner r (fun (_:Bool) y => traceEqZero (F.pc (evalIffEvalIff x y))) (fun _ y => fr (F.pr (evalIffEvalIff x y)))
      fun _ _ => PathP.entProfilePair I x x := by
  obtain ⟨q, ξ, r', hf, hG, hN⟩ := h.chain I (fun _ => x) (fun _ => hx.1) hx.valNonnegMat
  refine ⟨q, ξ, r', hf, hG, fun b a m => ?_⟩
  rw [← hN, ← F.agree _ _ _ (fun _ => hx.evalIffEvalIff _) fun _ => hx.evalIffEvalIff _, ← E.pow26]
  rfl
/-- 用inl推出EvalNe -/
theorem readGt3 (h:MatTag r₀) {x:PathP BinIdx} (hx:TagH I x) (b:ℝ) :
    EvalNe traceEqZero fr W (W.read Unit (ρ.evRange ⟨fr (F.pr PathP.zero), 0⟩ (fun y => traceEqZero (F.pc (evalIffEvalIff x y))) 0 b)) := by
  have h0:evalIffEvalIff x 0 = PathP.zero := ite_eq_left le_rfl
  have hF := E.arEval h hx
  have hc: ∀ _:Bool, traceEqZero (F.pc (evalIffEvalIff x 0)) = traceEqZero (F.pc PathP.zero) := fun _ => by rw [h0]
  have hr: ∀ _:Bool, fr (F.pr (evalIffEvalIff x 0)) = fr (F.pr PathP.zero) := fun _ => by rw [h0]
  rcases (Real.sqrt_nonneg (PathP.entProfilePair I x x)).eq_or_lt with hσ | hσ
  · have hb := leSupRightLeRflLe ρ ⟨fr (F.pr PathP.zero), 0⟩ (fun y => traceEqZero (F.pc (evalIffEvalIff x y))) 0 b
    rw [h0] at hb
    have hl := readEqRel3 W le_sup_right ((nId _).le.trans hb.1) (hb.2.trans (nId _).ge)
    rw [nId, hF.relEqReal8 hc hr ρ true, ← hσ, Real.exp_zero, one_mul] at hl
    rcases unfoldEq3 b with e | e <;> rw [e] at hl
    · exact .inl (FMS.aEqB4 bot_le (by simp [hl, FMS.rank_bot])).symm
    · exact .inr (.inl (FMS.aEqB4 le_top (by simp [hl, E.subEqCard W])))
  · have hu:PullSMon F (F.injectiveIdentity x b) := .inr ⟨x, b, hx, hσ, rfl⟩
    have hτ:EvalIffH F (F.sτ x b) := .inr ⟨x, b, hx, hσ, rfl⟩
    have hs := F.source x b hx hσ
    have ht := F.target x b hx hσ
    refine .inr (.inr ⟨_, _, hu, hτ, congrArg _ (Eq.symm ?_), congrArg _ (Eq.symm ?_)⟩)
    · exact hF.supLeBelowEq hc hr ρ E.mat95 true (Real.sqrt_pos.1 hσ)
        ⟨E.inrExtend3 _ hu, fun y hy => (E.ackEqExp ⟨_, 0⟩ ⟨_, 0⟩).trans_le (hs.kill y hy),
          hs.mass.trans_eq (E.ackEqExp ⟨_, 0⟩ ⟨_, 0⟩).symm⟩ 0
    · exact hF.aboveBelowEq hc hr ρ E.mat95 true (Real.sqrt_pos.1 hσ)
        ⟨E.inrExtend _ hτ, fun y hy => (E.ackEqExp ⟨_, 0⟩ ⟨_, 0⟩).trans_le (ht.kill y hy),
          ht.mass.trans_eq (E.ackEqExp ⟨_, 0⟩ ⟨_, 0⟩).symm⟩ 0
end RankMat
variable {W:AMAlg ρ (traceEqZero (F.pc PathP.zero)) (fr (F.pr PathP.zero))}
/-- 选取函数a满足PullSMon -/
theorem matEqEvalNe3 {U:ι → W.N.Sub Unit} (hU: ∀ i, EvalNe traceEqZero fr W (U i)) (q:Matrix μ ι ℚ) :
    ∃ (a:ι → F.C) (q':Matrix μ ι ℚ), (∀ i, PullSMon F (a i)) ∧ detNeZero2 q U = detNeZero2 q' fun i => evalNe W (traceEqZero (a i)) := by
  have: ∀ i, ∃ (u:F.C) (v:μ → ℚ), PullSMon F u ∧ colImage (fun m => q m i) (U i) = colImage v (evalNe W (traceEqZero u)) := fun i => by
    rcases hU i with h | h | ⟨u, τ, hu, -, h, -⟩
    · refine ⟨_, 0, .inl rfl, ?_⟩
      rw [h]
      exact (SMS.Sub.subEqBot2 _).trans (le_bot_iff.1 (comapSmIff3.2 (le_top.trans (comapEqTop _).ge))).symm
    · exact ⟨_, _, .inl rfl, by rw [h, evalNeEqTop]⟩
    · exact ⟨u, _, hu, by rw [h]⟩
  choose a v ha hvAux using this
  exact ⟨a, fun m i => v i m, ha, Finset.sup_congr rfl fun i _ => hvAux i⟩
/-- 选取函数b满足EvalIffH -/
theorem mat365 {K:κ → W.N.Sub Unit} (hK: ∀ k, EvalNe traceEqZero fr W (K k)) (p:Matrix κ μ ℚ) :
    ∃ (b:κ → F.R) (p':Matrix κ μ ℚ), (∀ k, EvalIffH F (b k)) ∧ mvPIffEval p K = mvPIffEval p' fun k => cardEqLinMap W (fr (b k)) := by
  have: ∀ k, ∃ (τ:F.R) (v:μ → ℚ), EvalIffH F τ ∧
      (K k).comap (fun _ m => p k m) = (cardEqLinMap W (fr τ)).comap fun _ m => v m := fun k => by
    rcases hK k with h | h | ⟨u, τ, -, hτ, -, h⟩
    · exact ⟨_, _, .inl rfl, by rw [h, bot18]⟩
    · refine ⟨_, 0, .inl rfl, ?_⟩
      rw [h]
      exact (subEqTop2 _).trans (comapEqTop _).symm
    · exact ⟨τ, _, hτ, by rw [h]⟩
  choose b v hb hvAux using this
  exact ⟨b, v, hb, Finset.inf_congr rfl fun k _ => hvAux k⟩
end APF.FlatR.TagRead
end
end

/- P.M55004 -/
section
open Finset (univ mem_univ)
open scoped NNReal ENNReal Kronecker
noncomputable section
namespace APF.FlatR.TagRead
open SMS.Sub
variable {r₀:CardMono (PathP BinIdx) (PathP BinIdx)} {I I':Finset BinIdx} (w:MatMat r₀ I I')
  {ι κ μ ι' κ' μ':Type} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ι'] [Fintype κ'] [Fintype μ']
/-- 推出TagMat5 w.A.r w.B.r w.r -/
theorem tag8:TagMat5 w.A.r w.B.r w.r := w.mul
/-- 构造w.r.TagMat所需见证 -/
theorem evalIff25 {u:w.A.C} (hu:PullSMon w.A u) (u':w.B.C):w.r.TagMat (u, u') (w.A.pc PathP.zero, u') := by
  rcases hu with rfl | ⟨x, b, hx, hσ, rfl⟩
  exacts [leRfl13 _, w.evalIff25 x b u' hx hσ]
/-- 构造w.r.TagMat所需见证 -/
theorem evalIff28 (u:w.A.C) {u':w.B.C} (hu:PullSMon w.B u'):w.r.TagMat (u, u') (u, w.B.pc PathP.zero) := by
  rcases hu with rfl | ⟨x, b, hx, hσ, rfl⟩
  exacts [leRfl13 _, w.evalIff28 x b u hx hσ]
/-- 构造w.r.TagMat2所需见证 -/
theorem extendEvalIff2 {τ:w.A.R} (hτ:EvalIffH w.A τ) (τ':w.B.R):w.r.TagMat2 (τ, τ') (w.A.pr PathP.zero, τ') := by
  rcases hτ with rfl | ⟨x, b, hx, hσ, rfl⟩
  exacts [leRfl15 _, w.extendEvalIff2 x b τ' hx hσ]
/-- 构造w.r.TagMat2所需见证 -/
theorem extendEvalIff3 (τ:w.A.R) {τ':w.B.R} (hτ:EvalIffH w.B τ'):w.r.TagMat2 (τ, τ') (τ, w.B.pr PathP.zero) := by
  rcases hτ with rfl | ⟨x, b, hx, hσ, rfl⟩
  exacts [leRfl15 _, w.extendEvalIff3 x b τ hx hσ]
/-- 化简证F.r.N为一 -/
theorem subMemEqOne {I:Finset BinIdx} (F:InjTag r₀ I) :
    F.r.N (subMemL 0 fun _ => F.pr PathP.zero) (subMemL 0 fun _ => F.pc PathP.zero) (1:Matrix Unit Unit ℚ) = 1 :=
  NNReal.eq (by simpa using filterLeMul2 F Unit)
/-- 用外延性验证RankMat -/
theorem evalIffGt4:RankMat w.A w.r (fun u => (u, w.B.pc PathP.zero)) fun τ => (τ, w.B.pr PathP.zero) where
  mat95 := w.mat95
  pow26 {ι κ} _ _ b a m := by
    have h := w.mul b a m (subMemL 0 fun _:Unit => w.B.pr PathP.zero) (subMemL 0 fun _:Unit => w.B.pc PathP.zero) 1
    rw [subMemEqOne, mul_one,
      ← w.r.reindexA _ _ _ (Equiv.prodUnique ι Unit).symm (Equiv.prodUnique κ Unit).symm] at h
    rw [← h]
    congr 1
    · funext k; simp [Tag.map, Tag.mul, subMemL]
    · funext i; simp [Tag.map, Tag.mul, subMemL]
    · ext k i; simp
  inrExtend3 _ hu := evalIff25 w hu _
  inrExtend _ hτ := extendEvalIff2 w hτ _
/-- 用外延性验证RankMat -/
theorem evalIffGt:RankMat w.B w.r (fun u => (w.A.pc PathP.zero, u)) fun τ => (w.A.pr PathP.zero, τ) where
  mat95 := w.mat95
  pow26 {ι κ} _ _ b a m := by
    have h := w.mul (subMemL 0 fun _:Unit => w.A.pr PathP.zero) (subMemL 0 fun _:Unit => w.A.pc PathP.zero) 1 b a m
    rw [subMemEqOne, one_mul,
      ← w.r.reindexA _ _ _ (Equiv.uniqueProd ι Unit).symm (Equiv.uniqueProd κ Unit).symm] at h
    rw [← h]
    congr 1
    · funext k; simp [Tag.map, Tag.mul, subMemL]
    · funext i; simp [Tag.map, Tag.mul, subMemL]
    · ext k i; simp
  inrExtend3 _ hu := evalIff28 w _ hu
  inrExtend _ hτ := extendEvalIff3 w _ hτ
variable {w} {ρ:MonTag w.r}
  (W:AMAlg ρ (w.A.pc PathP.zero, w.B.pc PathP.zero) (w.A.pr PathP.zero, w.B.pr PathP.zero))
  {a:ι → w.A.C} {a':ι' → w.B.C} {b:κ → w.A.R} {b':κ' → w.B.R}
  (ha: ∀ i, PullSMon w.A (a i)) (ha': ∀ i, PullSMon w.B (a' i)) (hb: ∀ k, EvalIffH w.A (b k)) (hb': ∀ k, EvalIffH w.B (b' k))
  (q:Matrix μ ι ℚ) (q':Matrix μ' ι' ℚ) (p:Matrix κ μ ℚ) (p':Matrix κ' μ' ℚ)
include ha hb' in
/-- 将FMS.rank化为积 -/
theorem evalNeEvalIff:FMS.rank (M := W.N) ((detNeZero2 q fun i => evalNe W (a i, w.B.pc PathP.zero)).rectProd
      (mvPIffEval p' fun k => cardEqLinMap W (w.A.pr PathP.zero, b' k))) =
    FMS.rank (M := W.N) (detNeZero2 q fun i => evalNe W (a i, w.B.pc PathP.zero)) *
      FMS.rank (M := W.N) (mvPIffEval p' fun k => cardEqLinMap W (w.A.pr PathP.zero, b' k)) := by
  classical
  rw [(evalIffGt4 w).evalNeSubMem W ha, (evalIffGt w).subMat W hb', singleE2, mat328, matE369,
    evalNeSubMem2 (a := fun i:ι × μ' => (a i.1, w.B.pc PathP.zero))
      (b := fun k:μ × κ' => (w.A.pr PathP.zero, b' k.2)) (fun i => evalIff25 w (ha i.1) _)
      (fun k => extendEvalIff3 w _ (hb' k.2)), ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
    TagMat5.subMemL (tag8 w) (fun _ => w.A.pr PathP.zero) a q (fun _ => w.B.pr PathP.zero) (fun _ => w.B.pc PathP.zero) 1,
    TagMat5.subMemL (tag8 w) (fun _ => w.A.pr PathP.zero) a q b' (fun _ => w.B.pc PathP.zero) p', filterLeMul2, mul_sub]
include hb ha' in
/-- 将FMS.rank化为积 -/
theorem evalIffSingle:FMS.rank (M := W.N) ((mvPIffEval p fun k => cardEqLinMap W (b k, w.B.pr PathP.zero)).rectProd
      (detNeZero2 q' fun i => evalNe W (w.A.pc PathP.zero, a' i))) =
    FMS.rank (M := W.N) (mvPIffEval p fun k => cardEqLinMap W (b k, w.B.pr PathP.zero)) *
      FMS.rank (M := W.N) (detNeZero2 q' fun i => evalNe W (w.A.pc PathP.zero, a' i)) := by
  classical
  rw [(evalIffGt4 w).subMat W hb, (evalIffGt w).evalNeSubMem W ha', singleE2, mat382, matE282, inf_comm,
    evalNeSubMem2 (a := fun i:μ × ι' => (w.A.pc PathP.zero, a' i.2))
      (b := fun k:κ × μ' => (b k.1, w.B.pr PathP.zero)) (fun i => evalIff28 w _ (ha' i.2))
      (fun k => extendEvalIff2 w (hb k.1) _), ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
    TagMat5.subMemL (tag8 w) (fun _ => w.A.pr PathP.zero) (fun _ => w.A.pc PathP.zero) 1
      (fun _ => w.B.pr PathP.zero) a' q',
    TagMat5.subMemL (tag8 w) b (fun _ => w.A.pc PathP.zero) p (fun _ => w.B.pr PathP.zero) a' q', filterLeMul2, sub_mul]
include ha ha' in
/-- 逐点，将FMS.rank化为积 -/
theorem evalNeEvalIff2:FMS.rank (M := W.N) ((detNeZero2 q fun i => evalNe W (a i, w.B.pc PathP.zero)).rectProd
      (detNeZero2 q' fun i => evalNe W (w.A.pc PathP.zero, a' i))) =
    FMS.rank (M := W.N) (detNeZero2 q fun i => evalNe W (a i, w.B.pc PathP.zero)) *
      FMS.rank (M := W.N) (detNeZero2 q' fun i => evalNe W (w.A.pc PathP.zero, a' i)) := by
  classical
  rw [(evalIffGt4 w).evalNeSubMem W ha, (evalIffGt w).evalNeSubMem W ha', singleE2, mat328, matE282]
  have h := FMS.rankinf (M := W.N)
    (detNeZero2 (q ⊗ₖ (1:Matrix μ' μ' ℚ)) fun i => evalNe W (a i.1, w.B.pc PathP.zero))
    (detNeZero2 ((1:Matrix μ μ ℚ) ⊗ₖ q') fun i => evalNe W (w.A.pc PathP.zero, a' i.2))
  have e:(Sum.elim (fun i:ι × μ' => evalNe W (a i.1, w.B.pc PathP.zero))
      fun i:μ × ι' => evalNe W (w.A.pc PathP.zero, a' i.2)) =
      fun i => evalNe W (elim63 (w.A.pc PathP.zero) (w.B.pc PathP.zero) a a' μ μ' i) := by
    funext i; cases i <;> rfl
  rw [← mat68, e, evalNeSubMem (by rintro (i | i); exacts [evalIff25 w (ha i.1) _, evalIff28 w _ (ha' i.2)]),
    subMem15 w.mat95 (tag8 w) (extendEqExp _ ha q) (extendEqExp _ ha' q') (filterLeMul2 _ μ) (filterLeMul2 _ μ')
      (fun i => evalIff25 w (ha i)) fun u j => evalIff28 w u (ha' j),
    evalNeSubMem (a := fun i:ι × μ' => (a i.1, w.B.pc PathP.zero)) fun i => evalIff25 w (ha i.1) _,
    evalNeSubMem (a := fun i:μ × ι' => (w.A.pc PathP.zero, a' i.2)) fun i => evalIff28 w _ (ha' i.2),
    TagMat5.subMemL (tag8 w) (fun _ => w.A.pr PathP.zero) a q (fun _ => w.B.pr PathP.zero) (fun _ => w.B.pc PathP.zero) 1,
    TagMat5.subMemL (tag8 w) (fun _ => w.A.pr PathP.zero) (fun _ => w.A.pc PathP.zero) 1
      (fun _ => w.B.pr PathP.zero) a' q',
    filterLeMul2, filterLeMul2] at h
  linarith
include hb hb' in
/-- 逐点，将FMS.rank化为积 -/
theorem evalIffSingle2:FMS.rank (M := W.N) ((mvPIffEval p fun k => cardEqLinMap W (b k, w.B.pr PathP.zero)).rectProd
      (mvPIffEval p' fun k => cardEqLinMap W (w.A.pr PathP.zero, b' k))) =
    FMS.rank (M := W.N) (mvPIffEval p fun k => cardEqLinMap W (b k, w.B.pr PathP.zero)) *
      FMS.rank (M := W.N) (mvPIffEval p' fun k => cardEqLinMap W (w.A.pr PathP.zero, b' k)) := by
  classical
  have e:(Sum.elim (fun k:κ × μ' => cardEqLinMap W (b k.1, w.B.pr PathP.zero))
      fun k:μ × κ' => cardEqLinMap W (w.A.pr PathP.zero, b' k.2)) =
      fun k => cardEqLinMap W (elim63 (w.A.pr PathP.zero) (w.B.pr PathP.zero) b b' μ μ' k) := by
    funext k; cases k <;> rfl
  rw [(evalIffGt4 w).subMat W hb, (evalIffGt w).subMat W hb', singleE2, mat382, matE369, ← matE195, e,
    subMat (by rintro (k | k); exacts [extendEvalIff2 w (hb k.1) _, extendEvalIff3 w _ (hb' k.2)]),
    subMemE11 w.mat95 (tag8 w) (evalIff20 _ hb p) (evalIff20 _ hb' p') (filterLeMul2 _ μ) (filterLeMul2 _ μ')
      (fun k => extendEvalIff2 w (hb k)) fun τ k => extendEvalIff3 w τ (hb' k), ← Matrix.one_kronecker_one,
    TagMat5.subMemL (tag8 w) (fun _ => w.A.pr PathP.zero) (fun _ => w.A.pc PathP.zero) 1 (fun _ => w.B.pr PathP.zero)
      (fun _ => w.B.pc PathP.zero) 1, filterLeMul2, filterLeMul2]
  ring
/-- 分情形，将FMS.rank化为积 -/
theorem singleEqRk {U:ι → W.N.Sub Unit} {U':ι' → W.N.Sub Unit}
    (hU: ∀ i, EvalNe (F := w.A) (fun u => (u, w.B.pc PathP.zero)) (fun τ => (τ, w.B.pr PathP.zero)) W (U i))
    (hU': ∀ i, EvalNe (F := w.B) (fun u => (w.A.pc PathP.zero, u)) (fun τ => (w.A.pr PathP.zero, τ)) W (U' i))
    {S:W.N.Sub μ} {T:W.N.Sub μ'} (hS:(∃ q, S = detNeZero2 q U) ∨ ∃ p, S = mvPIffEval p U)
    (hT:(∃ q, T = detNeZero2 q U') ∨ ∃ p, T = mvPIffEval p U'):FMS.rank (M := W.N) (S.rectProd T) = FMS.rank S*FMS.rank T := by
  rcases hS with ⟨q, rfl⟩ | ⟨p, rfl⟩ <;> rcases hT with ⟨q', rfl⟩ | ⟨p', rfl⟩
  · obtain ⟨a, q, ha, e⟩ := matEqEvalNe3 hU q
    obtain ⟨a', q', ha', e'⟩ := matEqEvalNe3 hU' q'
    rw [e, e']; exact evalNeEvalIff2 W ha ha' q q'
  · obtain ⟨a, q, ha, e⟩ := matEqEvalNe3 hU q
    obtain ⟨b', p', hb', e'⟩ := mat365 hU' p'
    rw [e, e']; exact evalNeEvalIff W ha hb' q p'
  · obtain ⟨b, p, hb, e⟩ := mat365 hU p
    obtain ⟨a', q', ha', e'⟩ := matEqEvalNe3 hU' q'
    rw [e, e']; exact evalIffSingle W ha' hb q' p
  · obtain ⟨b, p, hb, e⟩ := mat365 hU p
    obtain ⟨b', p', hb', e'⟩ := mat365 hU' p'
    rw [e, e']; exact evalIffSingle2 W hb hb' p p'
/-- 由toFun和h构造tag4 -/
def tag4 {C C':Type} (f:C → C'):Tag C →o Tag C' where
  toFun := Tag.map f
  monotone' _ _ h := ⟨congrArg f h.1, h.2⟩
/-- 按条件筛出IsCMCond -/
def IsCMCond (I I':Finset BinIdx):Type := {p:PathP BinIdx × PathP BinIdx // TagH I p.1 ∧ TagH I' p.2}
/-- 由ρ₀.pull构造pullTag2 -/
def pullTag2 (I I':Finset BinIdx) (ρ₀:MonTag r₀) :=
  ρ₀.pull (tag4 fun p:IsCMCond I I' => p.1.1.add p.1.2) (tag4 fun p:IsCMCond I I' => p.1.1.add p.1.2)
/-- 由ρ.pull构造pullTag -/
def pullTag (ρ:MonTag w.r) :=
  ρ.pull (tag4 fun p:IsCMCond I I' => (w.A.pc p.1.1, w.B.pc p.1.2))
    (tag4 fun p:IsCMCond I I' => (w.A.pr p.1.1, w.B.pr p.1.2))
/-- 组合IsCMCond数据得到aevalIff -/
def IsCMCond.aevalIff (I I':Finset BinIdx):IsCMCond I I' := ⟨(PathP.zero, PathP.zero), evalIff10 I, evalIff10 I'⟩
/-- 构造SrcSrc所需见证 -/
theorem intE2 (ρ₀:MonTag r₀) (ρ:MonTag w.r) :
    SrcSrc (ρ := pullTag2 I I' ρ₀) (ρ' := pullTag ρ) ⟨IsCMCond.aevalIff I I', 0⟩ ⟨IsCMCond.aevalIff I I', 0⟩
      (ρ₀.U ⟨PathP.zero, 0⟩ ⊔ ρ₀.K ⟨PathP.zero, 0⟩) (ρ₀.K ⟨PathP.zero, 0⟩)
      (ρ.U ⟨(w.A.pc PathP.zero, w.B.pc PathP.zero), 0⟩ ⊔ ρ.K ⟨(w.A.pr PathP.zero, w.B.pr PathP.zero), 0⟩)
      (ρ.K ⟨(w.A.pr PathP.zero, w.B.pr PathP.zero), 0⟩) where
  hA := congrArg (fun x => ρ₀.U ⟨x, 0⟩ ⊔ ρ₀.K ⟨x, 0⟩) (aevalIffEqX PathP.zero).1.symm
  hB := congrArg (fun x => ρ₀.K ⟨x, 0⟩) (aevalIffEqX PathP.zero).1.symm
  hA' := rfl
  hB' := rfl
  hN b a m := w.agree (Tag.map Subtype.val ∘ b) (Tag.map Subtype.val ∘ a) m (fun k => (b k).c.2) fun i => (a i).c.2
variable {ρ₀:MonTag r₀} (m:EvalIffTag ρ₀)
/-- 用h推出ReadH -/
theorem readH2 {x:PathP BinIdx} (hx:x.IsNonnegativeFil) (γ:ℝ → IsCMCond I I') (h₀:γ 0 = IsCMCond.aevalIff I I')
    (hγ: ∀ y, (γ y).1.1.add (γ y).1.2 = evalIffEvalIff x y) (b:ℝ) :
    ReadH (ρ := pullTag2 I I' ρ₀) (ρ' := pullTag ρ) ⟨IsCMCond.aevalIff I I', 0⟩ m.W W Unit ((m.F x).step b)
      (W.read Unit (ρ.evRange ⟨(w.A.pr PathP.zero, w.B.pr PathP.zero), 0⟩
        (fun y => (w.A.pc (γ y).1.1, w.B.pc (γ y).1.2)) 0 b)) := by
  have L := intE2 ρ₀ ρ
  rw [← h₀] at L
  have e:(pullTag2 I I' ρ₀).evRange ⟨γ 0, 0⟩ γ 0 b = sub75 ρ₀ x 0 b := by
    rw [sub75, ← funext hγ, ← (aevalIffEqX PathP.zero).1, h₀]
    rfl
  have h := SrcSrc.evRange (ρ := pullTag2 I I' ρ₀) (ρ' := pullTag ρ) (W := m.W) (W' := W) (γ := γ) L b
  rw [e, h₀] at h
  rw [m.step x hx]
  exact h
/-- 选取S满足ReadH -/
theorem exSubRead2 (h:MatTag r₀) {S:m.W.N.Sub μ} (hS:SubCases (stepSubspsOn PathP.IsNonnegativeFil m.F I) μ S) :
    ∃ S':W.N.Sub μ, ReadH (ρ := pullTag2 I I' ρ₀) (ρ' := pullTag ρ) ⟨IsCMCond.aevalIff I I', 0⟩ m.W W μ S S' ∧
      ∃ (κ:Type) (_:Fintype κ) (U:κ → W.N.Sub Unit),
        (∀ k, EvalNe (F := w.A) (fun u => (u, w.B.pc PathP.zero)) (fun τ => (τ, w.B.pr PathP.zero)) W (U k)) ∧
        ((∃ q, S' = detNeZero2 q U) ∨ ∃ p, S' = mvPIffEval p U) := by
  refine SrcSrc.logEqExp (ρ := pullTag2 I I' ρ₀) (ρ' := pullTag ρ) (intE2 ρ₀ ρ) (Or.inr (Or.inl rfl)) (Or.inl rfl) ?_ hS
  rintro _ ⟨x, b, hx, hI, rfl⟩
  have hx':TagH I x := ⟨hx, hI⟩
  exact ⟨_, readH2 W m hx (fun y => ⟨(evalIffEvalIff x y, PathP.zero), hx'.evalIffEvalIff y, evalIff10 I'⟩)
    (Subtype.ext (Prod.ext (ite_eq_left le_rfl) rfl)) (fun y => (aevalIffEqX _).1) b, (evalIffGt4 w).readGt3 W h hx' b⟩
/-- 选取T满足ReadH -/
theorem exSubRead (h:MatTag r₀) {T:m.W.N.Sub μ} (hT:SubCases (stepSubspsOn PathP.IsNonnegativeFil m.F I') μ T) :
    ∃ T':W.N.Sub μ, ReadH (ρ := pullTag2 I I' ρ₀) (ρ' := pullTag ρ) ⟨IsCMCond.aevalIff I I', 0⟩ m.W W μ T T' ∧
      ∃ (κ:Type) (_:Fintype κ) (U:κ → W.N.Sub Unit),
        (∀ k, EvalNe (F := w.B) (fun u => (w.A.pc PathP.zero, u)) (fun τ => (w.A.pr PathP.zero, τ)) W (U k)) ∧
        ((∃ q, T' = detNeZero2 q U) ∨ ∃ p, T' = mvPIffEval p U) := by
  refine SrcSrc.logEqExp (ρ := pullTag2 I I' ρ₀) (ρ' := pullTag ρ) (intE2 ρ₀ ρ) (Or.inr (Or.inl rfl)) (Or.inl rfl) ?_ hT
  rintro _ ⟨x, b, hx, hI, rfl⟩
  have hx':TagH I' x := ⟨hx, hI⟩
  exact ⟨_, readH2 W m hx (fun y => ⟨(PathP.zero, evalIffEvalIff x y), evalIff10 I, hx'.evalIffEvalIff y⟩)
    (Subtype.ext (Prod.ext rfl (ite_eq_left le_rfl))) (fun y => (aevalIffEqX _).2) b, (evalIffGt w).readGt3 W h hx' b⟩
end APF.FlatR.TagRead
end
end

/- P.M74161 -/
section
open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace APF.FlatR
variable {r:CardMono (PathP BinIdx) (PathP BinIdx)}
open TagRead in
/-- 将FMS.rank化为积 -/
theorem singleMat (h:MatTag r) {ρ:MonTag r} (m:EvalIffTag ρ) {I I':Finset BinIdx} (_hd:Disjoint I I')
    (w:MatMat r I I') {ι κ:Type} [Fintype ι] [Fintype κ] (S:m.W.N.Sub ι) (T:m.W.N.Sub κ)
    (hS:SubCases (stepSubspsOn PathP.IsNonnegativeFil m.F I) ι S) (hT:SubCases (stepSubspsOn PathP.IsNonnegativeFil m.F I') κ T) :
    FMS.rank (M := m.W.N) (S.rectProd T) = FMS.rank S*FMS.rank T := by
  obtain ⟨ρ'⟩ := w.r.hcolsMat
  obtain ⟨W⟩:Nonempty (AMAlg ρ' (w.A.pc PathP.zero, w.B.pc PathP.zero) (w.A.pr PathP.zero, w.B.pr PathP.zero)) :=
    prLeIcc _ _ _ le_sup_right (by rw [ρ'.M.relE, ρ'.relEqReal3]; exact ENNReal.ofReal_ne_top)
  have L := intE2 ρ ρ'
  obtain ⟨S', eSA, _, _, U, hU, dual2⟩ := exSubRead2 W m h hS
  obtain ⟨T', eT, _, _, U', hU', sm51⟩ := exSubRead W m h hT
  exact (L.rel11 (L.single2 eSA eT)).trans ((singleEqRk W hU hU' dual2 sm51).trans
    (congrArg₂ (· * ·) (L.rel11 eSA).symm (L.rel11 eT).symm))
/-- 验证高斯模型的IndepMultiply -/
theorem infNotFinset (h:MatTag r) {ρ:MonTag r} (m:EvalIffTag ρ)
    (w: ∀ I I', Disjoint I I' → Nonempty (MatMat r I I')):IndepMultiply PathP.IsNonnegativeFil m.F :=
  fun I I' hd _ _ _ _ S T hS hT => (w I I' hd).elim fun w =>
    singleSub _ _ (fun S T hS hT => singleMat h m hd w S T hS hT) S T hS hT
end APF.FlatR
end
end

/- P.M70938 -/
section
open Finset Filter Topology MeasureTheory
noncomputable section
namespace APF.FlatR.CastLtConst
variable {I:Finset BinIdx}
/-- 化简证partEnt为零 -/
theorem elimInrEqZero2 (I:Finset BinIdx):partEnt I (⊤ : SampPart BinIdx) = 0 := by
  rw [partEnt]
  refine Finset.expect_eq_zero fun a _ => ?_
  simp
open Classical in
/-- 用dens控制0:ℝ -/
private theorem densBd (Y:SampPart BinIdx) (a:MatAckD I) :
    (0:ℝ) < dens (univ.filter fun b:MatAckD I => Y (extendZero I a) (extendZero I b)) := by
  have:(univ.filter fun b:MatAckD I => Y (extendZero I a) (extendZero I b)).Nonempty := ⟨a, by simp⟩
  exact_mod_cast this.dens_pos
/-- 化简验证coordPart -/
private theorem valBdGt (ω:SampSpace BinIdx):coordPart I ω (extendZero I fun n => ω n) :=
  ElimH.valBdIff.2 fun n hn => by simp [extendZero, hn]
/-- 反证得partEnt I Y'<partEnt I Y -/
theorem univFilterLt {Y Y':SampPart BinIdx} (hY:Y.IsSuppOn I) (h:Y < Y'):partEnt I Y' < partEnt I Y := by
  classical
  have hsub: ∀ a:MatAckD I, (univ.filter fun b:MatAckD I => Y (extendZero I a) (extendZero I b)) ⊆
      univ.filter fun b:MatAckD I => Y' (extendZero I a) (extendZero I b) := fun a b hb => by
    simp only [mem_filter, mem_univ, true_and] at hb ⊢
    exact h.le hb
  obtain ⟨ω, ω', h', hn⟩: ∃ ω ω', Y' ω ω' ∧ ¬Y ω ω' := by
    by_contra hc
    push Not at hc
    exact h.not_ge fun _ _ e => hc _ _ e
  have hY':Y'.IsSuppOn I := le_trans hY h.le
  rw [partEnt, partEnt]
  refine Finset.expect_lt_expect (fun a _ => ?_) ⟨fun n => ω n, mem_univ _, ?_⟩
  · refine neg_le_neg (Real.log_le_log (densBd Y a) ?_)
    exact_mod_cast dens_le_dens (hsub a)
  · refine neg_lt_neg (Real.log_lt_log (densBd Y _) ?_)
    have:(univ.filter fun b:MatAckD I => Y (extendZero I fun n => ω n) (extendZero I b)) ⊂
        univ.filter fun b:MatAckD I => Y' (extendZero I fun n => ω n) (extendZero I b) := by
      refine (ssubset_iff_of_subset (hsub _)).2 ⟨fun n => ω' n, ?_, ?_⟩
      · simp only [mem_filter, mem_univ, true_and]
        exact Y'.trans (Y'.symm (hY' (valBdGt ω))) (Y'.trans h' (hY' (valBdGt ω')))
      · simp only [mem_filter, mem_univ, true_and]
        exact fun e => hn (Y.trans (hY (valBdGt ω)) (Y.trans e (Y.symm (hY (valBdGt ω')))))
    exact_mod_cast dens_lt_dens this
/-- 逐项，把积分化为和式 -/
theorem lastEqSucc {q:ℕ} (E:Fin (q+1) → ℝ) (hE:Antitone E) (f:ℝ → ℝ) (c:Fin q → ℝ)
    (hf: ∀ i:Fin q, ∀ h ∈ Set.Ioc (E i.succ) (E i.castSucc), f h = c i) :
    ∫ h in E (Fin.last q)..E 0, f h = ∑ i, c i*(E i.castSucc-E i.succ) := by
  have hle: ∀ i:Fin q, E i.succ ≤ E i.castSucc := fun i => hE Fin.castSucc_lt_succ.le
  have hint: ∀ i:Fin q, IntervalIntegrable f volume (E i.castSucc) (E i.succ) := fun i => by
    refine IntervalIntegrable.symm ?_
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (hle i)]
    exact (integrableOn_const (by simp)).congr_fun (fun h hh => (hf i h hh).symm) measurableSet_Ioc
  have hvalAux: ∀ i:Fin q, ∫ h in E i.castSucc..E i.succ, f h = -(c i*(E i.castSucc-E i.succ)) := fun i => by
    rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le (hle i),
      setIntegral_congr_fun measurableSet_Ioc (hf i), setIntegral_const, Real.volume_real_Ioc_of_le (hle i),
      smul_eq_mul, mul_comm]
  let a:ℕ → ℝ := fun k => if h:k < q+1 then E ⟨k, h⟩ else 0
  have ha: ∀ i:Fin q, a i = E i.castSucc ∧ a (i+1) = E i.succ := fun i =>
    ⟨dite_eq_left (by omega), dite_eq_left (by omega)⟩
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (f := f) (a := a) (n := q)
    fun k hk => by
      rw [(ha ⟨k, hk⟩).1, (ha ⟨k, hk⟩).2]
      exact hint _
  rw [Finset.sum_range, show a 0 = E 0 from dite_eq_left (by omega),
    show a q = E (Fin.last q) from dite_eq_left (by omega)] at hsum
  rw [intervalIntegral.integral_symm, ← hsum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(ha i).1, (ha i).2, hvalAux, neg_neg]
/-- MatInrAntitone含q及Y -/
structure MatInrAntitone (I:Finset BinIdx) where
  q:ℕ
  Y:Fin (q+1) → SampPart BinIdx
  mono:StrictMono Y
  bot:Y 0 = coordPart I
  top:Y (Fin.last q) = ⊤
/-- 选取c使c.Y m=Y -/
theorem yE40 {S:Set (SampPart BinIdx)} (hS:S.Finite) (hc:IsChain (· ≤ ·) S) (hI: ∀ Y ∈ S, SampPart.IsSuppOn Y I) :
    ∃ c:MatInrAntitone I, ∀ Y ∈ S, ∃ m, c.Y m = Y := by
  classical
  let T:Set (SampPart BinIdx) := insert (coordPart I) (insert ⊤ S)
  have hon: ∀ Y ∈ T, coordPart I ≤ Y := by
    rintro Y (rfl | rfl | hY)
    exacts [le_rfl, le_top, hI Y hY]
  have hT:IsChain (· ≤ ·) T :=
    (hc.insert fun _ _ _ => .inr le_top).insert fun Y hY _ => .inl (hon Y (.inr hY))
  have:Fintype T := ((hS.insert _).insert _).fintype
  let:LinearOrder T := hT.lt_of_le.linearOrder
  obtain ⟨q, hq⟩: ∃ q, Fintype.card T = q+1 :=
    Nat.exists_eq_succ_of_ne_zero (Fintype.card_pos_iff.2 ⟨⟨_, .inl rfl⟩⟩).ne'
  let σ := monoEquivOfFin T hq
  have hm:StrictMono fun m => (σ m:SampPart BinIdx) := fun _ _ h => σ.strictMono h
  have hs: ∀ Y ∈ T, ∃ m, (σ m:SampPart BinIdx) = Y := fun Y hY => ⟨σ.symm ⟨Y, hY⟩, by simp⟩
  refine ⟨⟨q, fun m => σ m, hm, le_antisymm ?_ (hon _ (σ 0).2), top_le_iff.1 ?_⟩, fun Y hY => hs Y (.inr (.inr hY))⟩
  · obtain ⟨m, e⟩ := hs _ (.inl rfl)
    exact e ▸ hm.monotone (Fin.zero_le m)
  · obtain ⟨m, e⟩ := hs ⊤ (.inr (.inl rfl))
    exact e ▸ hm.monotone (Fin.le_last m)
namespace MatInrAntitone
variable (c:MatInrAntitone I)
/-- 由单调性得(c.Y m).IsSuppOn I -/
theorem on (m:Fin (c.q+1)):(c.Y m).IsSuppOn I := c.bot.ge.trans (c.mono.monotone (Fin.zero_le m))
/-- 用差定义e -/
def e (i:Fin c.q):ℝ := partEnt I (c.Y i.castSucc)-partEnt I (c.Y i.succ)
/-- 由单调性证函数严格反单调 -/
theorem strictAntiGt:StrictAnti fun m => partEnt I (c.Y m) := fun m _ h => univFilterLt (c.on m) (c.mono h)
/-- 高斯模型中c.e i为正 -/
theorem valPos (i:Fin c.q):0 < c.e i := sub_pos.2 (c.strictAntiGt Fin.castSucc_lt_succ)
/-- 要求PrimesPmin含nonneg及eq -/
structure PrimesPmin (x:PathP BinIdx) (ξ:Fin c.q → ℝ):Prop where
  nonneg: ∀ i, 0 ≤ ξ i
  eq: ∀ t, 0 < t → ∃ m, x t = c.Y m ∧ ∀ i:Fin c.q, m ≤ i.castSucc ↔ t ≤ ξ i
variable {c} {x x':PathP BinIdx} {ξ finIdx:Fin c.q → ℝ}
/-- 推出x.restrict I t=x t -/
private theorem supEqLeftPosEq2 (hx:TagH I x) {t:ℝ} (ht:0 < t):x.restrict I t = x t := sup_eq_left.2 (hx.2.pos t ht)
/-- 改写得x.restrict I t=coordPart I -/
private theorem valBd41 (hx:TagH I x) {t:ℝ} (ht:t ≤ 0):x.restrict I t = coordPart I := by
  rw [PathP.restrict, hx.1.2 t ht, bot_sup_eq]
/-- 选取ξ使c.PrimesPmin x ξ -/
theorem containsLin (hx:TagH I x) (h: ∀ t, ∃ m, c.Y m = x.restrict I t): ∃ ξ, c.PrimesPmin x ξ := by
  have key: ∀ i:Fin c.q, ∃ ξ, 0 ≤ ξ ∧ ∀ t, x t ≤ c.Y i.castSucc ↔ t ≤ ξ := fun i => by
    let S := {t | x t ≤ c.Y i.castSucc}
    have h0:(0:ℝ) ∈ S := (hx.1.2 0 le_rfl).le.trans bot_le
    obtain ⟨T, hT⟩ := hx.2.high
    have hb:BddAbove S := ⟨T, fun t ht => le_of_not_gt fun hlt => by
      have := (hT.ge.trans (hx.2.mono hlt.le)).trans ht
      rw [← c.top] at this
      exact (c.mono (Fin.castSucc_lt_last i)).not_ge this⟩
    refine ⟨sSup S, le_csSup hb h0, fun t => ⟨fun ht => le_csSup hb ht, fun ht => ?_⟩⟩
    obtain ⟨ε, hε, hl⟩ := hx.2.left (sSup S)
    obtain ⟨s, hs, hlt⟩ := exists_lt_of_lt_csSup ⟨0, h0⟩ (sub_lt_self (sSup S) hε)
    exact (hx.2.mono ht).trans ((hl s ⟨hlt, le_csSup hb hs⟩).ge.trans hs)
  choose ξ h0 hξ using key
  refine ⟨ξ, h0, fun t ht => ?_⟩
  obtain ⟨m, hm⟩ := h t
  rw [supEqLeftPosEq2 hx ht] at hm
  exact ⟨m, hm.symm, fun i => by rw [← hξ, ← hm, c.mono.le_iff_le]⟩
/-- 改写得c.PrimesPmin PathP.zero 0 -/
theorem subEqZero:c.PrimesPmin PathP.zero 0 where
  nonneg _ := le_rfl
  eq t ht := ⟨Fin.last _, by rw [ElimH.evalIffEqBot, ite_eq_right ht.not_ge, c.top], fun i =>
    iff_of_false (Fin.castSucc_lt_last i).not_ge ht.not_ge⟩
/-- 用subEqZero推出c.PrimesPmin -/
theorem PrimesPmin.evalIffEvalIff (h:c.PrimesPmin x ξ) {y:ℝ} (hy:0 ≤ y):c.PrimesPmin (evalIffEvalIff x y) (y • ξ) := by
  rcases hy.eq_or_lt with rfl | hy
  · rw [zero_smul, FlatR.evalIffEvalIff, ite_eq_left le_rfl]
    exact subEqZero
  rw [FlatR.evalIffEvalIff, ite_eq_right hy.not_ge]
  refine ⟨fun i => mul_nonneg hy.le (h.nonneg i), fun t ht => ?_⟩
  obtain ⟨m, hm, hi⟩ := h.eq (t/y) (div_pos ht hy)
  exact ⟨m, hm, fun i => by rw [hi, div_le_iff₀' hy, Pi.smul_apply, smul_eq_mul]⟩
/-- 用外延性得x.entQuantile I s=ξ i -/
theorem PrimesPmin.exLogCard (h:c.PrimesPmin x ξ) (hx:TagH I x) (i:Fin c.q) {s:ℝ}
    (hs:s ∈ Set.Ioc (partEnt I (c.Y i.succ)) (partEnt I (c.Y i.castSucc))):x.entQuantile I s = ξ i := by
  have key: ∀ m, s ≤ partEnt I (c.Y m) ↔ m ≤ i.castSucc := fun m =>
    ⟨fun hm => le_of_not_gt fun hlt => (hm.trans (c.strictAntiGt.antitone
      (Fin.castSucc_lt_iff_succ_le.1 hlt))).not_gt hs.1, fun hm => hs.2.trans (c.strictAntiGt.antitone hm)⟩
  have:{t | s ≤ partEnt I (x.restrict I t)} = Set.Iic (ξ i) := by
    ext t
    rcases le_or_gt t 0 with ht | ht
    · rw [Set.mem_ofPred, valBd41 hx ht, ← c.bot, key]
      exact iff_of_true (Fin.zero_le _) (ht.trans (h.nonneg i))
    · obtain ⟨m, hm, hi⟩ := h.eq t ht
      rw [Set.mem_ofPred, supEqLeftPosEq2 hx ht, hm, key, hi, Set.mem_Iic]
  rw [PathP.entQuantile, this, csSup_Iic]
/-- 将entProfilePair展开为求和 -/
theorem PrimesPmin.valBd16 (h:c.PrimesPmin x ξ) (h':c.PrimesPmin x' finIdx) (hx:TagH I x) (hx':TagH I x') :
    PathP.entProfilePair I x x' = ∑ i, ξ i*finIdx i*c.e i := by
  have := lastEqSucc (fun m => partEnt I (c.Y m)) c.strictAntiGt.antitone
    (fun s => x.entQuantile I s*x'.entQuantile I s) (fun i => ξ i*finIdx i) fun i s hs => by
      rw [h.exLogCard hx i hs, h'.exLogCard hx' i hs]
  rw [c.top, c.bot, elimInrEqZero2] at this
  exact this
open Classical in
/-- 用le_antisymm推出Renaming2 -/
theorem PrimesPmin.univStrictBd (h:c.PrimesPmin x ξ):Renaming2 x ((univ.image ξ).filter (0 < ·)) := by
  refine ⟨fun e he => (mem_filter.1 he).2, fun s t hs hst hE => ?_⟩
  obtain ⟨m, hm, hi⟩ := h.eq s hs
  obtain ⟨m', hm', hi'⟩ := h.eq t (hs.trans_le hst)
  have key: ∀ i:Fin c.q, m ≤ i.castSucc ↔ m' ≤ i.castSucc := fun i => by
    rw [hi, hi']
    refine ⟨fun hle => ?_, hst.trans⟩
    exact (hE (ξ i) (mem_filter.2 ⟨mem_image_of_mem _ (mem_univ i), hs.trans_le hle⟩)).resolve_left hle.not_gt
  have hmm:m = m' := by
    rcases m.eq_castSucc_or_eq_last with ⟨i, rfl⟩ | rfl <;> rcases m'.eq_castSucc_or_eq_last with ⟨i', rfl⟩ | rfl
    · exact le_antisymm ((key i').2 le_rfl) ((key i).1 le_rfl)
    · exact absurd ((key i).1 le_rfl) (Fin.castSucc_lt_last i).not_ge
    · exact absurd ((key i').2 le_rfl) (Fin.castSucc_lt_last i').not_ge
    · rfl
  rw [hm, hm', hmm]
/-- 反证得ξ i∈E -/
theorem PrimesPmin.eMem2 (h:c.PrimesPmin x ξ) {E:Finset ℝ} (hE:Renaming2 x E) {i:Fin c.q} (hi:0 < ξ i) :
    ξ i ∈ E := by
  by_contra hn
  have htRank: ∀ᶠ t in 𝓝[>] ξ i, ∀ e ∈ E, e < ξ i ∨ t ≤ e := (eventually_all_finset E).2 fun e he => by
    rcases lt_trichotomy e (ξ i) with hlt | rfl | hlt
    · exact .of_forall fun _ => .inl hlt
    · exact absurd he hn
    · exact (eventually_le_nhds hlt).filter_mono nhdsWithin_le_nhds |>.mono fun _ ht => .inr ht
  obtain ⟨t, ht, hlt⟩ := (htRank.and self_mem_nhdsWithin).exists
  have hlt:ξ i < t := hlt
  obtain ⟨m, hm, h₁⟩ := h.eq _ hi
  obtain ⟨m', hm', h₂⟩ := h.eq t (hi.trans hlt)
  have hmm:m = m' := c.mono.injective (by rw [← hm, ← hm', hE.2 _ t hi hlt.le ht])
  exact hlt.not_ge ((h₂ i).1 (hmm ▸ (h₁ i).2 le_rfl))
end MatInrAntitone
/-- 选取c满足c.PrimesPmin -/
theorem exMatRange {x x':PathP BinIdx} (hx:TagH I x) (hx':TagH I x') (hc:PathP.OnChain I x x') :
    ∃ (c:MatInrAntitone I) (ξ finIdx:Fin c.q → ℝ), c.PrimesPmin x ξ ∧ c.PrimesPmin x' finIdx := by
  have hfin: ∀ {x:PathP BinIdx}, TagH I x → (Set.range (x.restrict I)).Finite := fun {x} hx =>
    (hx.2.finite.image (· ⊔ coordPart I)).subset (by rintro _ ⟨t, rfl⟩; exact ⟨_, ⟨t, rfl⟩, rfl⟩)
  obtain ⟨c, hS⟩ := yE40 (I := I) ((hfin hx).union (hfin hx'))
    (by
      rintro _ (⟨s, rfl⟩ | ⟨s, rfl⟩) _ (⟨t, rfl⟩ | ⟨t, rfl⟩) -
      exacts [hx.valNonnegMat.2.2 s t, hc.2.2 s t, (hc.2.2 t s).symm, hx'.valNonnegMat.2.2 s t])
    (by rintro _ (⟨s, rfl⟩ | ⟨s, rfl⟩) <;> exact le_sup_right)
  obtain ⟨ξ, hξ⟩ := MatInrAntitone.containsLin hx fun t => hS _ (.inl ⟨t, rfl⟩)
  obtain ⟨finIdx, hAevalIffEval⟩ := MatInrAntitone.containsLin hx' fun t => hS _ (.inr ⟨t, rfl⟩)
  exact ⟨c, ξ, finIdx, hξ, hAevalIffEval⟩
end APF.FlatR.CastLtConst
end
end

/- P.M00624 -/
section
open Finset Filter Topology
namespace APF
variable {V V':Type} {X Y Z:V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (Z v)]
namespace TensVal
variable {P:Type} (F:TensVal P)
/-- 逐项时用和式控制基数 -/
theorem differentialEqEval {M:Type} [Fintype M] [DecidableEq M] (T:M → (∀ v, X v) → ℚ) (y:V → P) (S:Finset V)
    (hS:S.Nonempty) {s:ℝ} (h: ∀ m, T m ≠ 0 ∧ s ≤ F.val (labT (T m) y)) (m₀:M) :
    s+(F.g fun v:S => y v)*Real.log (Fintype.card M) ≤
      F.val (labT (fun z: ∀ v, X v × M => ∑ m, if (∀ u ∈ S, (z u).2 = m) ∧ (∀ u ∉ S, (z u).2 = m₀)
        then T m fun v => (z v).1 else 0) y) := by
  have:Nonempty M := ⟨m₀⟩
  refine (L2Pt.logLePoly2 F T y hS h).trans
    (F.rkBd (RatTens.sub' (fun v a => (a.1, if v ∈ S then a.2 else m₀)) fun z => ?_) y)
  refine sum_congr rfl fun m _ => if_congr ?_ rfl rfl
  exact ⟨fun hz => ⟨fun u hu => (ite_eq_left hu).trans (hz u hu), fun u hu => ite_eq_right hu⟩,
    fun hz u hu => (ite_eq_left hu).symm.trans (hz.1 u hu)⟩
/-- 反证估计差的上界 -/
private theorem insertBd (y:V → P) {S A:Finset V} (hS:S.Nonempty) (hSA:S ⊆ A) (q:V) :
    L2Pt.sub111 F y (insert q A)-L2Pt.sub111 F y A ≤ L2Pt.sub111 F y (insert q S)-L2Pt.sub111 F y S := by
  have hc: ∀ z:V → Bool, eqTens A z ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, z u = z v :=
    fun z hz u hu v hvAux => by_contra fun h => hz (ite_eq_right fun h' => h (h' u (hSA hu) v (hSA hvAux)))
  have h1 := F.polyBd (eqTens (A := Bool) A) y S hS (fun _ a => a) hc q
  have h2 := le_trans (F.rkBd (S := eqTens (A := Bool) (insert q A)) (RatTens.sub' (fun _ a => (a, a)) fun z => by
    simp only [eqTens, ← ite_and]
    congr 1
    refine propext ⟨fun hz => ⟨fun u hu => hz u (mem_insert_of_mem (hSA hu)) q (mem_insert_self ..),
      fun u hu v hvAux => hz u (mem_insert_of_mem hu) v (mem_insert_of_mem hvAux)⟩, fun hz => ?_⟩
    obtain ⟨o, ho⟩ := hS
    have hq: ∀ u ∈ insert q A, z u = z q :=
      (forall_mem_insert ..).2 ⟨rfl, fun u hu => (hz.2 u hu o (hSA ho)).trans (hz.1 o ho)⟩
    exact fun u hu v hvAux => (hq u hu).trans (hq v hvAux).symm) y) h1
  rw [F.logCard2, F.logCard2] at h2
  have diffExp:0 < Real.log (Fintype.card Bool) := Real.log_pos (by simp)
  refine le_of_mul_le_mul_right ?_ diffExp
  unfold L2Pt.sub111
  linarith
/-- 对B归纳估计和的上界 -/
theorem addBd141 (y:V → P) (S T:Finset V) (h:(S ∩ T).Nonempty) :
    (F.g fun v:(S ∪ T:Finset V) => y v)+(F.g fun v:(S ∩ T:Finset V) => y v) ≤
      (F.g fun v:S => y v)+F.g fun v:T => y v := by
  have key: ∀ B:Finset V, L2Pt.sub111 F y (B ∪ S)-L2Pt.sub111 F y S ≤
      L2Pt.sub111 F y (B ∪ S ∩ T)-L2Pt.sub111 F y (S ∩ T) := fun B => by
    induction B using Finset.induction_on with
    | empty => simp
    | insert q B _ ih =>
      have := F.insertBd y (h.mono (subset_union_right (s₁ := B)))
        (union_subset_union_right (inter_subset_left (s₂ := T))) q
      rw [insert_union, insert_union]
      linarith
  have hT := key T
  rw [union_comm T S, union_eq_left.2 (inter_subset_right (s₁ := S))] at hT
  unfold L2Pt.sub111 at hT
  linarith
/-- 用和控制乘2的积 -/
theorem mulLeAdd17 (a b c:P):2*F.g ![a, b, c] ≤ F.d a b+F.d b c+F.d c a := by
  have hper:0 ≤ F.d a b+F.d b c+F.d c a :=
    (add_nonneg) (add_nonneg (F.valNonneg14 ..) (F.valNonneg14 ..)) (F.valNonneg14 ..)
  refine L2Pt.aLeB19 (c := F.d a b+F.d b c+F.d c a) fun t => ?_
  obtain ⟨k, hk⟩: ∃ k:ℕ, (k:ℝ)+1 = 2^t :=
    ⟨2^t-1, by exact_mod_cast Nat.sub_add_cancel Nat.one_le_two_pow⟩
  have h:F.g ![a, b, c]*(2*Real.log (k+1)) ≤ (F.d a b+F.d b c+F.d c a)*Real.log (2*k+1) :=
    L2Pt.logBd155 F ![a, b, c] k
  have diffExp:Real.log (2*k+1) ≤ (t+1)*Real.log 2 := by
    have := Real.log_le_log (by positivity) (show (2*k+1:ℝ) ≤ 2^(t+1) by rw [pow_succ, ← hk]; linarith)
    rwa [Real.log_pow, Nat.cast_succ] at this
  have h' := h.trans (mul_le_mul_of_nonneg_left diffExp hper)
  rw [hk, Real.log_pow] at h'
  refine le_of_mul_le_mul_right ?_ (Real.log_pos one_lt_two)
  linarith
end TensVal
end APF
end

/- P.M51174 -/
section
open Finset Filter Topology
namespace APF
variable {V V':Type} {X Y Z:V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (Z v)]
/-- 选取F控制F.val x -/
theorem TensVal.exFlat2 {P:Type} (G:TensVal P) (ι:EuPl → P) (H:Set EuPl) (hH:Convex ℝ H) (c:EuPl) (hc:H ∈ 𝓝 c)
    (hι: ∀ p ∈ H, ∀ q ∈ H, G.d (ι p) (ι q) = dist p q) :
    ∃ F:Flat, F.IsPoslyHomog ∧ (∀ O, G.distLeAdd O → F.distLeAdd O) ∧
      ∀ x:LabTens EuPl, (∀ v, c+x.y v ∈ H) → F.val x ≤ G.val { x with y := fun v => ι (c+x.y v) } :=
  AddLeft.comapSmBd5 G hH hc hι
/-- 化简得f a≤f b -/
private theorem tendstoContLe {f:EuPl → ℝ} (hf:ConvexOn ℝ Set.univ f) {B:ℝ} (hB: ∀ p, f p ≤ B)
    (a b:EuPl):f a ≤ f b := by
  have hlim:Tendsto (fun r:ℝ => (1-r)*f b+r*B) (𝓝[>] 0) (𝓝 (f b)) :=
    (Continuous.tendsto' (by fun_prop) 0 _ (by simp)).mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto hlim ?_
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with r hr
  have h := hf.2 (Set.mem_univ b) (Set.mem_univ (b+r⁻¹ • (a-b))) (sub_nonneg.2 hr.2) hr.1.le (sub_add_cancel ..)
  rw [smul_add, smul_inv_smul₀ hr.1.ne', show (1-r) • b+(r • b+(a-b)) = a by module] at h
  exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hB _) hr.1.le))
namespace Flat
variable (F:Flat)
/-- 用外延性得F=G -/
theorem ext {F G:Flat} (h:F.val = G.val):F = G := by
  cases F; cases G; congr; exact TensVal.ext h
/-- 构造ConvexOn所需见证 -/
theorem polyGt (T:(∀ v, X v) → ℚ):ConvexOn ℝ Set.univ fun y:V → EuPl => F.val (labT T y) := by
  refine ⟨convex_univ, fun y _ y' _ a r ha hr completionEqZero => ?_⟩
  obtain rfl:a = 1-r := eq_sub_of_add_eq completionEqZero
  refine F.evalLePow T y y' _ ⟨hr, sub_nonneg.1 ha⟩ fun v => ?_
  rw [F.d_eq_dist, F.d_eq_dist, F.d_eq_dist, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, dist_eq_norm, dist_eq_norm, dist_eq_norm,
    show y v-((1-r) • y v+r • y' v) = r • (y v-y' v) by module,
    show (1-r) • y v+r • y' v-y' v = (1-r) • (y v-y' v) by module, norm_smul, norm_smul,
    Real.norm_of_nonneg hr, Real.norm_of_nonneg ha]
  exact ⟨rfl, rfl⟩
/-- 逐点，将val值化为F.val x -/
theorem evalE10 (x:LabTens EuPl) (c:EuPl):F.val { x with y := fun v => x.y v+c } = F.val x := by
  have hconv:ConvexOn ℝ Set.univ fun c:EuPl => F.val (labT x.T fun v => x.y v+c) :=
    ⟨convex_univ, fun p _ q _ a r ha hr completionEqZero => by
      have h := (F.polyGt x.T).2 (Set.mem_univ fun v => x.y v+p) (Set.mem_univ fun v => x.y v+q) ha hr completionEqZero
      have hy:(a • fun v => x.y v+p)+(r • fun v => x.y v+q) = fun v => x.y v+(a • p+r • q) := by
        obtain rfl:a = 1-r := eq_sub_of_add_eq completionEqZero
        funext v
        simp only [Pi.add_apply, Pi.smul_apply]
        module
      rwa [hy] at h⟩
  have hbdd: ∀ c:EuPl, F.val (labT x.T fun v => x.y v+c) ≤ (∑ v, ‖x.y v‖)*x.logCard3 := fun c =>
    F.mulBd29 (x := labT x.T fun v => x.y v+c) x.univUniv c (sum_nonneg fun _ _ => norm_nonneg _) fun v => by
      rw [F.d_eq_dist, dist_comm, dist_add_self_left]
      exact single_le_sum (f := fun v => ‖x.y v‖) (fun _ _ => norm_nonneg _) (mem_univ v)
  simpa using! le_antisymm (tendstoContLe hconv hbdd c 0) (tendstoContLe hconv hbdd 0 c)
/-- 张量赋值中函数连续 -/
theorem contGt2 (x:LabTens EuPl):Continuous fun G:Flat => G.val x :=
  (continuous_apply x).comp continuous_induced_dom
/-- 由同余性得CompactSpace Flat -/
theorem compactFlat:CompactSpace Flat := by
  refine ⟨isCompact_iff_ultrafilter_le_nhds.2 fun 𝒰 _ => ?_⟩
  obtain ⟨F, hF, -⟩ := TensVal.exTendstoFilter 𝒰 (fun G:Flat => G.toTensVal) fun p q =>
    ⟨dist p q, .of_forall fun G => (G.d_eq_dist p q).le⟩
  have hDist13: ∀ p q, F.d p q = dist p q := fun p q =>
    tendsto_nhds_unique (TensVal.tendstoGt3 hF p q) (tendsto_const_nhds.congr fun G => (G.d_eq_dist p q).symm)
  refine ⟨⟨F, hDist13⟩, Set.mem_univ _, ?_⟩
  rw [nhds_induced, ← tendsto_iff_comap, tendsto_pi_nhds]
  exact hF
/-- 为Flat给出CompactSpace -/
instance:CompactSpace Flat := compactFlat
/-- 选取G满足G.distLeAdd -/
theorem exFlatSm (f:EuPl → EuPl) {c:ℝ} (hc:0 < c) (hf: ∀ p q, dist (f p) (f q) = c*dist p q) :
    ∃ G:Flat, (∀ x:LabTens EuPl, c*G.val x = (F.comapSm f).val x) ∧ ∀ O, F.distLeAdd O → G.distLeAdd O :=
  ⟨⟨(F.comapSm f).evalIff c⁻¹ (inv_nonneg.2 hc.le), fun p q => by
      rw [TensVal.evalIffEqMul, TensVal.comapSm4, F.d_eq_dist, hf, inv_mul_cancel_left₀ hc.ne']⟩,
    fun _ => mul_inv_cancel_left₀ hc.ne' _, fun _ hO => TensVal.distLeAdd.evalIff (TensVal.distLeAdd.comapSm hO f) _ (inv_nonneg.2 hc.le)⟩
/-- 选取G满足G.distLeAdd -/
theorem idealE6: ∃ G:Flat, G.IsPoslyHomog ∧ G.PtwiseLE F.toTensVal ∧ ∀ O, F.distLeAdd O → G.distLeAdd O := by
  obtain ⟨G, h1, h2, h3⟩ := F.toTensVal.exFlat2 id Set.univ convex_univ 0 univ_mem fun p _ q _ => F.d_eq_dist p q
  exact ⟨G, h1, fun x => by simpa using h3 x fun _ => trivial, h2⟩
end Flat
/-- 张量赋值中条件集闭 -/
theorem clFlat (O:MemMaxMax):IsClosed {F:Flat | F.distLeAdd O} := by
  refine isClosed_of_closure_subset fun F hF V X Y _ _ _ _ S T y hS hT hS0 hT0Aux H => ?_
  have hsub:{G:Flat | G.distLeAdd O} ⊆ {G | G.val (labT S y) ≤ G.val (labT T y)} := fun G hG => hG S T y hS hT hS0 hT0Aux H
  exact closure_minimal hsub (isClosed_le (Flat.contGt2 _) (Flat.contGt2 _)) hF
/-- 张量赋值中条件集闭 -/
theorem clFlat2:IsClosed {F:Flat | F.IsPoslyHomog} := by
  refine isClosed_of_closure_subset fun F hF x t ht => ?_
  have hsub:{G:Flat | G.IsPoslyHomog} ⊆ {G | G.val { x with y := fun v => t • x.y v } = t*G.val x} :=
    fun G hG => hG x t ht
  exact closure_minimal hsub (isClosed_eq (Flat.contGt2 _) ((Flat.contGt2 x).const_mul t)) hF
/-- 化简证条件集闭 -/
private theorem clFlat3 (F:Flat):IsClosed {G:Flat | G.PtwiseLE F.toTensVal} := by
  simp only [TensVal.PtwiseLE, Set.ofPred_forall]
  exact isClosed_iInter fun x => isClosed_le (Flat.contGt2 x) continuous_const
/-- 用外延性证使G与F相等 -/
theorem gEqF {K:Set Flat} (hK:IsClosed K) (h:K.Nonempty) :
    ∃ F ∈ K, ∀ G ∈ K, G.PtwiseLE F.toTensVal → G = F := by
  let _:Preorder Flat := Preorder.lift fun F => OrderDual.toDual F.val
  obtain ⟨F₀, hF₀⟩ := h
  obtain ⟨F, -, hF⟩ := zorn_le_nonempty₀ K (fun c hc hchain G₀ hG₀ => by
    have:Nonempty c := ⟨⟨G₀, hG₀⟩⟩
    have hclAux: ∀ G:c, IsClosed (K ∩ {G':Flat | G'.PtwiseLE G.1.toTensVal}) := fun G => hK.inter (clFlat3 _)
    obtain ⟨B, hB⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
      (fun G:c => K ∩ {G':Flat | G'.PtwiseLE G.1.toTensVal})
      (fun G G':c => by
        obtain ⟨G'', hG'', h₁, h₂⟩ := hchain.directedOn G G.2 G' G'.2
        exact ⟨⟨G'', hG''⟩, fun _ h => ⟨h.1, fun x => (h.2 x).trans (h₁ x)⟩,
          fun _ h => ⟨h.1, fun x => (h.2 x).trans (h₂ x)⟩⟩)
      (fun G => ⟨G.1, hc G.2, fun _ => le_rfl⟩) (fun G => (hclAux G).isCompact) hclAux
    rw [Set.mem_iInter] at hB
    exact ⟨B, (hB ⟨G₀, hG₀⟩).1, fun G hG => (hB ⟨G, hG⟩).2⟩) F₀ hF₀
  exact ⟨F, hF.1, fun G hG err15 => Flat.ext (funext fun x => le_antisymm (err15 x) (hF.2 hG err15 x))⟩
/-- 改写得G.PtwiseLE F.toTensVal -/
private theorem below21 {F G:Flat} (hF:F.IsPoslyHomog) (hG:G.IsPoslyHomog)
    (h: ∀ l:LabTens EuPl, (∀ v, ‖l.y v‖ ≤ 1) → G.val l ≤ F.val l):G.PtwiseLE F.toTensVal := fun x => by
  have hR:0 < 1 + ∑ v, ‖x.y v‖ := by positivity
  have := h { x with y := fun v => (1 + ∑ v, ‖x.y v‖)⁻¹ • x.y v } fun v => by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hR.le), inv_mul_le_one₀ hR]
    exact (single_le_sum (f := fun v => ‖x.y v‖) (fun _ _ => norm_nonneg _) (mem_univ v)).trans
      (le_add_of_nonneg_left zero_le_one)
  rw [hF x _ (inv_nonneg.2 hR.le), hG x _ (inv_nonneg.2 hR.le)] at this
  exact le_of_mul_le_mul_left this (inv_pos.2 hR)
/-- 选取L控制‖l.y v‖ -/
theorem LiouvilleCertificate.subBd25 (C:LiouvilleCertificate) (x:LabTens EuPl) {ε:ℝ} (hε:0 < ε) :
    ∃ (L:List (LabTens EuPl)) (δ:ℝ), (∀ l ∈ L, ∀ v, ‖l.y v‖ ≤ 1) ∧ 0 < δ ∧
      ∀ G ∈ C.K, (∀ l ∈ L, G.val l ≤ C.F.val l+δ) → C.F.val x-ε ≤ G.val x := by
  let I := {i:List (LabTens EuPl) × ℝ // (∀ l ∈ i.1, ∀ v, ‖l.y v‖ ≤ 1) ∧ 0 < i.2}
  let t:I → Set Flat := fun i => {G | ∀ l ∈ i.1.1, G.val l ≤ C.F.val l+i.1.2}
  have:Nonempty I := ⟨⟨([], 1), by simp, one_pos⟩⟩
  have hclAux: ∀ i, IsClosed (t i) := fun i => by
    simp only [t, Set.ofPred_forall]
    exact isClosed_iInter fun l => isClosed_iInter fun _ => isClosed_le (Flat.contGt2 l) continuous_const
  have hdir:Directed (· ⊇ ·) t := fun i j =>
    ⟨⟨(i.1.1 ++ j.1.1, min i.1.2 j.1.2), List.forall_mem_append.2 ⟨i.2.1, j.2.1⟩, lt_min i.2.2 j.2.2⟩,
      fun _ hG l hl => (hG l (List.mem_append_left _ hl)).trans (add_le_add le_rfl (min_le_left ..)),
      fun _ hG l hl => (hG l (List.mem_append_right _ hl)).trans (add_le_add le_rfl (min_le_right ..))⟩
  have hUnivGtGood:IsClosed (C.K ∩ {G | G.val x ≤ C.F.val x-ε}) :=
    C.closed.inter (isClosed_le (Flat.contGt2 x) continuous_const)
  obtain ⟨i, hi⟩ := hUnivGtGood.isCompact.elim_directed_family_closed t hclAux (Set.disjoint_left.2 fun G hG evalHom6 => by
    obtain rfl := C.minimal G hG.1 (below21 (C.homogeneous _ C.mem) (C.homogeneous G hG.1) fun l hl =>
      le_of_forall_pos_le_add fun δ hδ =>
        Set.mem_iInter.1 evalHom6 ⟨([l], δ), List.forall_mem_singleton.2 hl, hδ⟩ l (List.mem_singleton_self l))
    exact (sub_lt_self _ hε).not_ge hG.2) hdir
  exact ⟨i.1.1, i.1.2, i.2.1, i.2.2, fun G hG h => le_of_not_ge fun hx => Set.disjoint_left.1 hi ⟨hG, hx⟩ h⟩
end APF
end

/- P.M83999 -/
section
open Finset Filter Topology
namespace APF
namespace SubNonnegConvex
variable {P:Type}
/-- 线性组合得F.d x w=F.d y w -/
theorem addBdEq (F:TensVal P) {x y:P} (h:F.d x y = 0) (w:P):F.d x w = F.d y w := by
  have h1 := F.addBd12 x y w
  have h2 := F.addBd12 y x w
  rw [F.orCommEq y x] at h2
  linarith
/-- 改写得F.d w x=F.d w y -/
theorem convexIccEq (F:TensVal P) {x y:P} (h:F.d x y = 0) (w:P):F.d w x = F.d w y := by
  rw [F.orCommEq w x, F.orCommEq w y, addBdEq F h]
/-- 双向比较得F.d x y=0 -/
theorem valEqZero1254 (F:TensVal P) {x y:P} (h:F.d x y^2 ≤ 0):F.d x y = 0 :=
  pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h (sq_nonneg _))
/-- 张量赋值中有F.d x y≤b -/
theorem bBd3 (F:TensVal P) {x y:P} {b:ℝ} (hb:0 ≤ b) (h:F.d x y^2 ≤ b^2):F.d x y ≤ b :=
  (pow_le_pow_iff_left₀ (F.valNonneg14 x y) hb two_ne_zero).1 h
/-- 用和控制F.d c z -/
theorem addBd157 (F:TensVal P) {x v c:P} {r:ℝ} (hr:r ∈ Set.Icc (0:ℝ) 1) (h₁:F.d x c = r*F.d x v)
    (h₂:F.d c v = (1-r)*F.d x v) (z:P):F.d c z ≤ (1-r)*F.d x z+r*F.d v z := by
  have h0:0 ≤ 1-r := sub_nonneg.2 hr.2
  have hcnAux := F.distBd5 hr h₁ h₂ z
  have t1 := F.addBd12 x v z
  have t2 := F.addBd12 v x z
  rw [F.orCommEq v x] at t2
  have hsq:(F.d x z-F.d v z)^2 ≤ F.d x v^2 := sq_le_sq' (by linarith) (by linarith)
  have hmul := mul_le_mul_of_nonneg_left hsq (mul_nonneg hr.1 h0)
  refine bBd3 F (add_nonneg (mul_nonneg h0 (F.valNonneg14 ..)) (mul_nonneg hr.1 (F.valNonneg14 ..))) ?_
  nlinarith
variable (G:IccMaxD P)
/-- 将d值化为r*G.d p q -/
theorem mul108 (p q:P) {r:ℝ} (hr:r ∈ Set.Icc (0:ℝ) 1):G.d p (G.midMem p q r) = r*G.d p q :=
  (G.hIccEqMul p q r hr).1
/-- 将d值化为(1-r)*G.d p q -/
theorem mul118 (p q:P) {r:ℝ} (hr:r ∈ Set.Icc (0:ℝ) 1):G.d (G.midMem p q r) q = (1-r)*G.d p q :=
  (G.hIccEqMul p q r hr).2
/-- 改写得G.d (G.midMem p q 0) p=0 -/
theorem leftZeroLeOneEq (p q:P):G.d (G.midMem p q 0) p = 0 := by
  rw [G.orCommEq, mul108 G p q ⟨le_rfl, zero_le_one⟩, zero_mul]
/-- 用和控制幂 -/
theorem powBd171 (p q:P) {r:ℝ} (hr:r ∈ Set.Icc (0:ℝ) 1) (z:P) :
    G.d (G.midMem p q r) z^2 ≤ (1-r)*G.d p z^2+r*G.d q z^2-r*(1-r)*G.d p q^2 :=
  G.distBd5 hr (mul108 G p q hr) (mul118 G p q hr) z
/-- 改写得G.d c (G.midMem p q r)=0 -/
theorem valEqZero238 {p q c:P} {r:ℝ} (hr:r ∈ Set.Icc (0:ℝ) 1) (h₁:G.d p c ≤ r*G.d p q)
    (h₂:G.d c q ≤ (1-r)*G.d p q):G.d c (G.midMem p q r) = 0 := by
  have h0:0 ≤ 1-r := sub_nonneg.2 hr.2
  have hcnAux := powBd171 G p q hr c
  rw [G.orCommEq q c] at hcnAux
  have s1 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (G.valNonneg14 ..) h₁ 2) h0
  have s2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (G.valNonneg14 ..) h₂ 2) hr.1
  rw [G.orCommEq]
  exact valEqZero1254 _ (by nlinarith)
/-- 双向比较求G.d的值 -/
theorem mul52 (p q:P) {r s:ℝ} (hr:r ∈ Set.Icc (0:ℝ) 1) (hs:s ∈ Set.Icc (0:ℝ) 1) :
    G.d (G.midMem p q r) (G.midMem p q s) = |r-s| * G.d p q := by
  have hD := G.valNonneg14 p q
  refine le_antisymm (bBd3 _ (mul_nonneg (abs_nonneg _) hD) ?_) ?_
  · have hcnAux := powBd171 G p q hr (G.midMem p q s)
    rw [mul108 G p q hs, G.orCommEq q, mul118 G p q hs] at hcnAux
    rw [mul_pow, sq_abs]
    linarith
  · have t1 := G.addBd12 p (G.midMem p q r) (G.midMem p q s)
    have t2 := G.addBd12 p (G.midMem p q s) (G.midMem p q r)
    rw [mul108 G p q hs, mul108 G p q hr] at t1 t2
    rw [G.orCommEq (G.midMem p q s)] at t2
    rw [← abs_of_nonneg hD, ← abs_mul, abs_le]
    constructor <;> linarith
/-- 用r*G.d q q'控制G.d -/
theorem mulBd82 (p q q':P) {r:ℝ} (hr:r ∈ Set.Icc (0:ℝ) 1) :
    G.d (G.midMem p q r) (G.midMem p q' r) ≤ r*G.d q q' := by
  have h1 := powBd171 G p q hr (G.midMem p q' r)
  have h2 := mul_le_mul_of_nonneg_left (powBd171 G p q' hr q) hr.1
  rw [mul108 G p q' hr, G.orCommEq q] at h1
  rw [G.orCommEq q' q] at h2
  exact bBd3 _ (mul_nonneg hr.1 (G.valNonneg14 ..)) (by linarith)
/-- 以乘(1-r)的积约束G.d -/
theorem mulBd208 (p p' q:P) {r:ℝ} (hr:r ∈ Set.Icc (0:ℝ) 1) :
    G.d (G.midMem p q r) (G.midMem p' q r) ≤ (1-r)*G.d p p' := by
  have h0:0 ≤ 1-r := sub_nonneg.2 hr.2
  have h1 := powBd171 G p q hr (G.midMem p' q r)
  have h2 := mul_le_mul_of_nonneg_left (powBd171 G p' q hr p) h0
  rw [G.orCommEq q, mul118 G p' q hr, G.orCommEq p] at h1
  rw [G.orCommEq p' p, G.orCommEq q p] at h2
  exact bBd3 _ (mul_nonneg h0 (G.valNonneg14 ..)) (by linarith)
/-- 用和控制G.d -/
theorem addBd94 (p q p' q':P) {r:ℝ} (hr:r ∈ Set.Icc (0:ℝ) 1) :
    G.d (G.midMem p q r) (G.midMem p' q' r) ≤ (1-r)*G.d p p'+r*G.d q q' := by
  have t := G.addBd12 (G.midMem p q r) (G.midMem p q' r) (G.midMem p' q' r)
  linarith [mulBd82 G p q q' hr, mulBd208 G p p' q' hr]
/-- 构造ConvexOn所需见证 -/
theorem convexGt2 (a b q:P):ConvexOn ℝ (Set.Icc (0:ℝ) 1) fun s => G.d q (G.midMem a b s) := by
  refine ⟨convex_Icc 0 1, fun s hs t ht α β hα hβ hsum => ?_⟩
  have hm:α • s+β • t ∈ Set.Icc (0:ℝ) 1 := convex_Icc 0 1 hs ht hα hβ hsum
  obtain rfl:α = 1-β := by linarith
  simp only [smul_eq_mul] at hm ⊢
  rw [G.orCommEq q, G.orCommEq q, G.orCommEq q]
  refine addBd157 _ ⟨hβ, by linarith⟩ ?_ ?_ q
  · rw [mul52 G a b hs hm, mul52 G a b hs ht, show s-((1-β)*s+β*t) = β*(s-t) by ring,
      abs_mul, abs_of_nonneg hβ, mul_assoc]
  · rw [mul52 G a b hm ht, mul52 G a b hs ht,
      show (1-β)*s+β*t-t = (1-β)*(s-t) by ring, abs_mul, abs_of_nonneg hα, mul_assoc]
/-- 选取r满足DifferentiableAt -/
theorem differentiableAtGt (a b q:P) {r₀ r₁:ℝ} (h0:0 ≤ r₀) (h:r₀ < r₁) (h1:r₁ ≤ 1) :
    ∃ r ∈ Set.Ioo r₀ r₁, DifferentiableAt ℝ (fun s => G.d q (G.midMem a b s)) r := by
  have hsub:Set.Ioo r₀ r₁ ⊆ Set.Icc (0:ℝ) 1 := fun s hs => ⟨h0.trans hs.1.le, hs.2.le.trans h1⟩
  have hlip:LipschitzOnWith ⟨G.d a b, G.valNonneg14 a b⟩ (fun s => G.d q (G.midMem a b s)) (Set.Ioo r₀ r₁) := by
    refine LipschitzOnWith.of_dist_le_mul fun s hs t ht => ?_
    have t1 := G.addBd12 q (G.midMem a b s) (G.midMem a b t)
    have t2 := G.addBd12 q (G.midMem a b t) (G.midMem a b s)
    rw [G.orCommEq (G.midMem a b t)] at t2
    rw [mul52 G a b (hsub hs) (hsub ht), mul_comm] at t1 t2
    rw [Real.dist_eq, Real.dist_eq, abs_le]
    exact ⟨(by linarith: -(G.d a b * |s-t|) ≤ _), (by linarith:_ ≤ G.d a b * |s-t|)⟩
  have hpos:MeasureTheory.volume (Set.Ioo r₀ r₁) ≠ 0 := by simpa using h
  obtain ⟨r, hr, hd⟩ := MeasureTheory.Measure.exists_mem_of_measure_ne_zero_of_ae hpos
    (MeasureTheory.ae_restrict_of_ae hlip.ae_differentiableWithinAt_of_mem_real)
  exact ⟨r, hr, (hd hr).differentiableAt (Ioo_mem_nhds hr.1 hr.2)⟩
end SubNonnegConvex
end APF
end

/- P.M36528 -/
section
open Finset Filter Topology
namespace APF
namespace SubNonnegConvex
variable {P:Type}
/-- 把幂化为和 -/
theorem distEqPow7 (p q:EuPl):dist p q^2 = (p 0-q 0)^2+(p 1-q 1)^2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]
/-- 化简证计算数乘后的距离 -/
theorem dist144 (p q z:EuPl) (r:ℝ):dist ((1-r) • p+r • q) z^2 =
    (1-r)*dist p z^2+r*dist q z^2-r*(1-r)*dist p q^2 := by
  simp only [distEqPow7, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring
/-- 把距离化为两项之差 -/
theorem distEqSub3 (s t:ℝ):dist (!₂[s, 0]:EuPl) !₂[t, 0] = |s-t| := by
  refine (pow_left_inj₀ dist_nonneg (abs_nonneg _) two_ne_zero).1 ?_
  simp [distEqPow7]
/-- 改写证计算数乘后的距离 -/
theorem dist105 (p q:EuPl) {r:ℝ} (hr:0 ≤ r):dist p ((1-r) • p+r • q) = r*dist p q := by
  refine (pow_left_inj₀ dist_nonneg (mul_nonneg hr dist_nonneg) two_ne_zero).1 ?_
  rw [dist_comm, dist144, dist_self, dist_comm q p]
  ring
/-- 改写证计算数乘后的距离 -/
theorem dist104 (p q:EuPl) {r:ℝ} (hr:r ≤ 1):dist ((1-r) • p+r • q) q = (1-r)*dist p q := by
  refine (pow_left_inj₀ dist_nonneg (mul_nonneg (sub_nonneg.2 hr) dist_nonneg) two_ne_zero).1 ?_
  rw [dist144, dist_self]
  ring
/-- 要求F.d x (γ t)=dist X !₂[t,0] -/
def Dist5 (F:TensVal P) (γ:ℝ → P) (x:P) (X:EuPl):Prop := ∀ t, F.d x (γ t) = dist X !₂[t, 0]
/-- 双向比较得Dist5 F γ x X -/
theorem distH (F:TensVal P) {γ:ℝ → P} (hγ: ∀ s t, F.d (γ s) (γ t) = |s-t|) {x:P} {X:EuPl}
    (hle: ∀ t, F.d x (γ t)^2 ≤ dist X !₂[t, 0] ^2) (s:ℝ) (hs:F.d x (γ s) = dist X !₂[s, 0]) :
    Dist5 F γ x X := fun t => by
  refine (pow_left_inj₀ (F.valNonneg14 ..) dist_nonneg two_ne_zero).1 (le_antisymm (hle t) ?_)
  have hfarAux: |t-(2*s-t)| = 2 * |t-s| := by
    rw [show t-(2*s-t) = 2*(t-s) by ring, abs_mul, abs_two]
  have hcnAux := F.distBd5 (x := γ t) (v := γ (2*s-t)) (c := γ s) (r := 1/2) (by norm_num)
    (by rw [hγ, hγ, hfarAux]; ring)
    (by rw [hγ, hγ, hfarAux, show s-(2*s-t) = t-s by ring]; ring) x
  have ihA2 := hle (2*s-t)
  rw [F.orCommEq (γ s), F.orCommEq (γ t), F.orCommEq (γ _) x, hs, hγ, sq_abs] at hcnAux
  simp only [distEqPow7, Matrix.cons_val_zero, Matrix.cons_val_one] at hcnAux ihA2 ⊢
  linarith
variable (G:IccMaxD P) {γ:ℝ → P}
/-- 改写传递Dist5条件 -/
theorem Dist5.midMem (hγ: ∀ s t, G.d (γ s) (γ t) = |s-t|) {q:P} {Q:EuPl} (hq:Dist5 G.toTensVal γ q Q) (s:ℝ)
    {l:ℝ} (hl:l ∈ Set.Icc (0:ℝ) 1) :
    Dist5 G.toTensVal γ (G.midMem (γ s) q l) ((1-l) • !₂[s, 0]+l • Q) := by
  refine distH _ hγ (fun t => ?_) s ?_
  · have := powBd171 G (γ s) q hl (γ t)
    rwa [hγ, hq, G.orCommEq (γ s) q, hq, ← distEqSub3, dist_comm Q !₂[s, 0], ← dist144] at this
  · rw [G.orCommEq, mul108 G _ _ hl, G.orCommEq, hq, dist_comm _ !₂[s, 0], dist_comm _ !₂[s, 0],
      dist105 _ _ hl.1]
/-- 用外延性得F.d x y=dist X Y -/
theorem Dist5.dist146 {F:TensVal P} {x y:P} {X Y:EuPl} (hx:Dist5 F γ x X) (hy:Dist5 F γ y Y) (h0:X 1 = 0) :
    F.d x y = dist X Y := by
  have hX:X = !₂[X 0, 0] := by ext i; fin_cases i <;> simp [h0]
  have hz:F.d x (γ (X 0)) = 0 := by rw [hx, ← hX, dist_self]
  rw [addBdEq F hz, F.orCommEq, hy, ← hX, dist_comm]
/-- 用外延性得dist X Y≤G.d x y -/
theorem Dist5.filterLeDist (hγ: ∀ s t, G.d (γ s) (γ t) = |s-t|) {x y:P} {X Y:EuPl} (hx:Dist5 G.toTensVal γ x X)
    (hy:Dist5 G.toTensVal γ y Y) (hX:0 ≤ X 1) (hY:0 ≤ Y 1):dist X Y ≤ G.d x y := by
  rcases hX.eq_or_lt with hX | hX
  · exact (hx.dist146 hy hX.symm).ge
  rcases hY.eq_or_lt with hY | hY
  · rw [dist_comm, G.orCommEq]; exact (hy.dist146 hx hY.symm).ge
  obtain ⟨σ, h0, h1, hσ⟩: ∃ σ:ℝ, 0 < σ ∧ σ < 1 ∧ (1-σ)*X 1 = σ*Y 1 :=
    ⟨X 1/(X 1+Y 1), by positivity, by rw [div_lt_one (by positivity)]; linarith, by field_simp; ring⟩
  obtain ⟨u, hu⟩: ∃ u:ℝ, (1-σ)*X 0+σ*u = σ*Y 0 :=
    ⟨(σ*Y 0-(1-σ)*X 0)/σ, by field_simp; ring⟩
  have hPow9:(1-σ) • X+σ • !₂[u, 0] = (1-(1-σ)) • Y+(1-σ) • (!₂[0, 0]:EuPl) := by
    ext i; fin_cases i <;> simp [hσ, hu]
  have hσ1:σ ∈ Set.Icc (0:ℝ) 1 := ⟨h0.le, h1.le⟩
  have hσ2:1-σ ∈ Set.Icc (0:ℝ) 1 := ⟨by linarith, by linarith⟩
  have c0 := powBd171 G x (γ u) hσ1 (G.midMem y (γ 0) (1-σ))
  have c1 := mul_le_mul_of_nonneg_left (powBd171 G y (γ 0) hσ2 x) hσ2.1
  have c2 := mul_le_mul_of_nonneg_left (powBd171 G y (γ 0) hσ2 (γ u)) h0.le
  rw [G.orCommEq x (G.midMem ..), G.orCommEq (γ u), hx] at c0
  rw [G.orCommEq (γ 0), hx, hy, G.orCommEq y x] at c1
  rw [hy, hy, hγ, ← distEqSub3] at c2
  have e0 := dist144 X !₂[u, 0] ((1-(1-σ)) • Y+(1-σ) • (!₂[0, 0]:EuPl)) σ
  rw [hPow9, dist_self, dist_comm X, dist_comm !₂[u, 0], dist144, dist144, dist_comm Y X, dist_comm _ X] at e0
  have hdefAux:0 ≤ (1-σ)*σ*(G.d x y^2-dist X Y^2) := by
    have := sq_nonneg (G.d (G.midMem x (γ u) σ) (G.midMem y (γ 0) (1-σ)))
    linarith
  have hsq := sub_nonneg.1 (nonneg_of_mul_nonneg_right hdefAux (mul_pos (sub_pos.2 h1) h0))
  exact (pow_le_pow_iff_left₀ dist_nonneg (G.valNonneg14 ..) two_ne_zero).1 hsq
/-- 双向比较，把G.d化为距离 -/
theorem dist116 (hγ: ∀ s t, G.d (γ s) (γ t) = |s-t|) {q:P} {Q:EuPl} (hQ:0 ≤ Q 1)
    (hq:Dist5 G.toTensVal γ q Q) (s t:ℝ) {l m:ℝ} (hl:l ∈ Set.Icc (0:ℝ) 1) (hm:m ∈ Set.Icc (0:ℝ) 1) :
    G.d (G.midMem (γ s) q l) (G.midMem (γ t) q m) =
      dist ((1-l) • !₂[s, 0]+l • Q:EuPl) ((1-m) • !₂[t, 0]+m • Q) := by
  have h1 := hq.midMem G hγ s hl
  have h2 := hq.midMem G hγ t hm
  refine le_antisymm (bBd3 _ dist_nonneg ?_)
    (h1.filterLeDist G hγ h2 (by simpa using mul_nonneg hl.1 hQ) (by simpa using mul_nonneg hm.1 hQ))
  have hcnAux := powBd171 G (γ s) q hl (G.midMem (γ t) q m)
  rw [G.orCommEq (γ s), h2, G.orCommEq q, mul118 G _ _ hm, G.orCommEq (γ t), G.orCommEq (γ s), hq, hq] at hcnAux
  rw [dist144, dist_comm Q, dist104 _ _ hm.2, dist_comm !₂[t, 0], dist_comm !₂[s, 0], dist_comm !₂[s, 0]]
  exact hcnAux
/-- 分类证使G.d与dist p p'相等 -/
theorem exDifferentiableOnExp (hγ: ∀ s t, G.d (γ s) (γ t) = |s-t|) {q:P} {Q:EuPl} (hQ:0 < Q 1)
    (hq:Dist5 G.toTensVal γ q Q): ∃ f:EuPl → P,
      (∀ p ∈ {w:EuPl | 0 ≤ w 1 ∧ w 1 < Q 1}, ∀ p' ∈ {w:EuPl | 0 ≤ w 1 ∧ w 1 < Q 1}, G.d (f p) (f p') = dist p p') ∧
      ∀ s l, l < 1 → f ((1-l) • !₂[s, 0]+l • Q) = G.midMem (γ s) q l := by
  refine ⟨fun w => G.midMem (γ ((w 0-w 1/Q 1*Q 0)/(1-w 1/Q 1))) q (w 1/Q 1), ?_, fun s l hl => ?_⟩
  · have key: ∀ w:EuPl, 0 ≤ w 1 ∧ w 1 < Q 1 → w 1/Q 1 ∈ Set.Icc (0:ℝ) 1 ∧
        (1-w 1/Q 1) • !₂[(w 0-w 1/Q 1*Q 0)/(1-w 1/Q 1), 0]+(w 1/Q 1) • Q = w := fun w hw => by
      have h1:w 1/Q 1 < 1 := (div_lt_one hQ).2 hw.2
      refine ⟨⟨div_nonneg hw.1 hQ.le, h1.le⟩, ?_⟩
      ext i
      fin_cases i
      · simp [mul_div_cancel₀ _ (sub_pos.2 h1).ne']
      · simp [hQ.ne']
    intro p hp p' hp'
    rw [dist116 G hγ hQ.le hq _ _ (key p hp).1 (key p' hp').1, (key p hp).2, (key p' hp').2]
  · have h1:((1-l) • !₂[s, 0]+l • Q:EuPl) 1/Q 1 = l := by simp [hQ.ne']
    have h2:((1-l) • !₂[s, 0]+l • Q:EuPl) 0-l*Q 0 = (1-l)*s := by simp
    simp only [h1, h2, mul_div_cancel_left₀ _ (sub_pos.2 hl).ne']
/-- 用二重和控制幂 -/
theorem sumLeDist2 {ι:Type} [Fintype ι] (F:TensVal P) (f:EuPl → P) (H:Set EuPl) (hH:Convex ℝ H)
    (hf: ∀ p ∈ H, ∀ q ∈ H, F.d (f p) (f q) = dist p q) (A:ι → EuPl) (hA: ∀ i, A i ∈ H) (l:ι → ℝ)
    (hl: ∀ i, 0 ≤ l i) (hl1Aux: ∑ i, l i = 1) (p:P) :
    F.d p (f (∑ j, l j • A j))^2 ≤ ∑ i, l i*(F.d p (f (A i))^2-dist (∑ j, l j • A j) (A i)^2) := by
  set w := ∑ j, l j • A j with hw
  have hconv:ConvexOn ℝ H fun u => F.d (f u) p^2-dist u w^2 := by
    refine ⟨hH, fun u hu v hvAux α β hα hβ hsum => ?_⟩
    have hm := hH hu hvAux hα hβ hsum
    obtain rfl:α = 1-β := by linarith
    have hAddBd15:β ≤ 1 := by linarith
    have hcnAux := F.distBd5 (x := f u) (v := f v) (c := f ((1-β) • u+β • v)) ⟨hβ, hAddBd15⟩
      (by rw [hf _ hu _ hm, hf _ hu _ hvAux, dist105 _ _ hβ])
      (by rw [hf _ hm _ hvAux, hf _ hu _ hvAux, dist104 _ _ hAddBd15]) p
    rw [hf _ hu _ hvAux] at hcnAux
    simp only [smul_eq_mul, dist144]
    linarith
  have hj := hconv.map_sum_le (t := univ) (fun i _ => hl i) hl1Aux fun i _ => hA i
  simp only [← hw, dist_self, smul_eq_mul] at hj
  simpa only [F.orCommEq p, dist_comm w, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero] using hj
end SubNonnegConvex
end APF
end

/- P.M17606 -/
section
namespace APF.DCB.LogA
/-- 要求x≤2^n -/
def mvP6 (x n:ℕ):Prop := x ≤ 2^n
/-- 要求2^n≤x -/
def idealMvP2 (x n:ℕ):Prop := 2^n ≤ x
/-- 要求x=2^n -/
def Log8 (x n:ℕ):Prop := x = 2^n
variable {x y n m:ℕ}
/-- 参数选择中有mvP6 x n -/
theorem Log8.up (h:Log8 x n):mvP6 x n := le_of_eq h
/-- 参数选择中有idealMvP2 x n -/
theorem Log8.lo (h:Log8 x n):idealMvP2 x n := ge_of_eq h
/-- 参数选择中有x≤y -/
theorem xLeY (hx:mvP6 x n) (hy:idealMvP2 y m) (h:n ≤ m):x ≤ y :=
  (hx.trans (Nat.pow_le_pow_right two_pos h)).trans hy
/-- 参数选择中有x<y -/
theorem valLtOne13 (hx:mvP6 x n) (hy:idealMvP2 y m) (h:n < m):x < y :=
  (Nat.lt_of_le_of_lt hx (Nat.pow_lt_pow_right one_lt_two h)).trans_le hy
/-- 参数选择中有mvP6 x m -/
theorem mvP6.mono (hx:mvP6 x n) (h:n ≤ m):mvP6 x m := hx.trans (Nat.pow_le_pow_right two_pos h)
/-- 参数选择中有idealMvP2 x m -/
theorem idealMvP2.mono (hx:idealMvP2 x n) (h:m ≤ n):idealMvP2 x m := (Nat.pow_le_pow_right two_pos h).trans hx
/-- 参数选择中有mvP6 x n -/
theorem mvP6.lam2 (hy:mvP6 y n) (h:x ≤ y):mvP6 x n := h.trans hy
/-- 参数选择中有idealMvP2 y n -/
theorem idealMvP2.lam2 (hx:idealMvP2 x n) (h:x ≤ y):idealMvP2 y n := hx.trans h
/-- 参数选择中有mvP6 0 0 -/
theorem mvP6.aevalIff:mvP6 0 0 := Nat.zero_le _
/-- 参数选择中有mvP6 1 0 -/
theorem mvP6.ackMem:mvP6 1 0 := le_rfl
/-- 参数选择中有mvP6 2 1 -/
theorem mvP6.starE:mvP6 2 1 := le_rfl
/-- 验证参数选择的mvP6 -/
theorem mvP6.mvPNat (n:ℕ):mvP6 (OfNat.ofNat n) (OfNat.ofNat n) := Nat.lt_two_pow_self.le
/-- 参数选择中有mvP6 (2^n) n -/
theorem mvP6.powLeExp3 (n:ℕ):mvP6 (2^n) n := le_rfl
/-- 由单调性得mvP6 (x+y) (max n m+1) -/
theorem mvP6.add (hx:mvP6 x n) (hy:mvP6 y m):mvP6 (x+y) (max n m+1) := by
  have := hx.mono (le_max_left n m)
  have := hy.mono (le_max_right n m)
  unfold mvP6 at *
  omega
/-- 推出mvP6 (x*y) (n+m) -/
theorem mvP6.mul (hx:mvP6 x n) (hy:mvP6 y m):mvP6 (x*y) (n+m) := (Nat.mul_le_mul hx hy).trans_eq (pow_add ..).symm
/-- 推出mvP6 (x^k) (k*n) -/
theorem mvP6.pow (hx:mvP6 x n) (k:ℕ):mvP6 (x^k) (k*n) :=
  (Nat.pow_le_pow_left hx k).trans_eq (pow_mul' ..).symm
/-- 整数运算得mvP6 (x/y) (n-m) -/
theorem mvP6.evalLePow (hx:mvP6 x n) (hy:idealMvP2 y m):mvP6 (x/y) (n-m) := by
  refine Nat.div_le_of_le_mul (hx.trans ?_)
  calc 2^n ≤ 2^(m+(n-m)) := Nat.pow_le_pow_right two_pos (by omega)
    _ ≤ y*2^(n-m) := by rw [pow_add]; exact Nat.mul_le_mul_right _ hy
/-- 参数选择中有Nat.log 2 x≤n -/
theorem mvP6.logBd7 (hx:mvP6 x n):Nat.log 2 x ≤ n := (Nat.log_mono_right hx).trans_eq (Nat.log_pow one_lt_two n)
/-- 推出mvP6 (logAbs x) (3*m) -/
theorem mvP6.logAbs (hx:mvP6 x n) (hn:mvP6 (n+1) m):mvP6 (logAbs x) (3*m) :=
  (hn.lam2 (Nat.succ_le_succ hx.logBd7)).pow 3
/-- 参数选择中有idealMvP2 x 0 -/
theorem idealMvP2.aTwoPos (h:1 ≤ x):idealMvP2 x 0 := h
/-- 参数选择中有1≤x -/
theorem idealMvP2.aId (h:idealMvP2 x n):1 ≤ x := (Nat.two_pow_pos n).trans_le h
/-- 推出idealMvP2 (2^n) n -/
theorem idealMvP2.powLeExp3 (n:ℕ):idealMvP2 (2^n) n := le_rfl
/-- 推出idealMvP2 (x*y) (n+m) -/
theorem idealMvP2.mul (hx:idealMvP2 x n) (hy:idealMvP2 y m):idealMvP2 (x*y) (n+m) := (pow_add ..).trans_le (Nat.mul_le_mul hx hy)
/-- 推出idealMvP2 (x^k) (k*n) -/
theorem idealMvP2.pow (hx:idealMvP2 x n) (k:ℕ):idealMvP2 (x^k) (k*n) :=
  (pow_mul' ..).trans_le (Nat.pow_le_pow_left hx k)
/-- 用幂律得idealMvP2 (x/y) (n-m) -/
theorem idealMvP2.evalLePow (hx:idealMvP2 x n) (hy:mvP6 y m) (h0:0 < y) (h:m ≤ n):idealMvP2 (x/y) (n-m) := by
  refine (Nat.le_div_iff_mul_le h0).2 (le_trans ?_ hx)
  calc 2^(n-m)*y ≤ 2^(n-m)*2^m := Nat.mul_le_mul_left _ hy
    _ = 2^n := by rw [← pow_add, Nat.sub_add_cancel h]
/-- 推出idealMvP2 (logAbs x) 0 -/
theorem idealMvP2.logAbs (x:ℕ):idealMvP2 (logAbs x) 0 := Nat.one_le_pow _ _ (Nat.succ_pos _)
end APF.DCB.LogA
end
