import Conjectures.Goldbach.AlreadRationalRadical.BinaryFormCoordinates
import Conjectures.Goldbach.AlreadRationalRadical.TensorPowerValues

/-! 通过水平集的格值表示恢复滤过，检验阶梯极限下关系的保持性。
Project 11, Apache 2.0. Adapted for 4.36. Alpöge, anonymous collaborator and Claude. Readable edition by Andrew V. Sutherland. -/

/- P.M62579 -/
section
open Finset
namespace APF.ForTranscendental.UnusedVars
/-- 反证时用最大值控制和 -/
theorem distBd43 {O:MemMaxMax} (h: ¬ Max2 O) {V:Type} {F:TensVal V} (hF:F.distLeAdd O) (a b c e:V) :
    F.d a c+F.d b e ≤ max (F.d a b+F.d c e) (F.d a e+F.d b c) := by
  by_contra hlt
  refine h ⟨F.comapSm ![a, b, c, e], TensVal.distLeAdd.comapSm hF _, ?_⟩
  simpa using hlt
/-- 逐坐标求和定义线性映射 -/
def toFunEn {V E E':Type} [Fintype E] [Fintype E'] (en:E → Bool → V) (en':E' → Bool → V) (a:E → ℝ)
    (a':E' → ℝ):(V → V → ℝ) →ₗ[ℝ] ℝ where
  toFun D := ∑ e, a' e*D (en' e false) (en' e true) - ∑ e, a e*D (en e false) (en e true)
  map_add' D D' := by
    simp only [Pi.add_apply, mul_add, sum_add_distrib]
    ring
  map_smul' c D := by simp [mul_sub, mul_sum, mul_left_comm c]
/-- 由sum_filter推得sum393 -/
private theorem sum393 {V E:Type} [Fintype E] (en:E → Bool → V) (a:E → ℝ) (S:V → Prop) [DecidablePred S] :
    ∑ e, a e*(if S (en e false) ↔ S (en e true) then 0 else 1) =
      ∑ e with ¬ (S (en e false) ↔ S (en e true)), a e := by
  rw [sum_filter]
  exact sum_congr rfl fun e _ => by split_ifs <;> simp_all
/-- 由sum393推得sumLeEn -/
theorem sumLeEn {O:MemMaxMax} (h: ¬ Max2 O) {V E E':Type} [Fintype V] [Fintype E] [Fintype E']
    (en:E → Bool → V) (en':E' → Bool → V) (a:E → ℝ) (a':E' → ℝ)
    (hc: ∀ (S:V → Prop) [DecidablePred S], ∑ e with ¬ (S (en e false) ↔ S (en e true)), a e ≤
      ∑ e with ¬ (S (en' e false) ↔ S (en' e true)), a' e) (F:TensVal V) (hF:F.distLeAdd O) :
    ∑ e, a e*F.d (en e false) (en e true) ≤ ∑ e, a' e*F.d (en' e false) (en' e true) := by
  classical
  rcases isEmpty_or_nonempty V with hV | ⟨⟨o⟩⟩
  · have:IsEmpty E := ⟨fun e => hV.elim (en e false)⟩
    have:IsEmpty E' := ⟨fun e => hV.elim (en' e false)⟩
    simp
  let _:Inhabited V := ⟨o⟩
  let G:V → V → ℝ := fun u v => (F.d u o+F.d v o-F.d u v)/2
  have hG:(fun u v => G u u+G v v-2*G u v) = F.d := by
    funext u v
    simp only [G, F.valEqZero35]
    ring
  have key := MulSec.rkBd7 (toFunEn en en' a a') (fun S => ?_) _ G rfl (fun u v => ?_) (fun u v => ?_)
    fun u v w => ?_
  · rw [hG] at key
    exact sub_nonneg.1 key
  · have := hc S
    rw [← sum393, ← sum393] at this
    convert sub_nonneg.2 this using 1
    simp only [toFunEn, LinearMap.coe_mk, AddHom.coe_mk]
  · have := F.addBd12 u o v
    rw [F.orCommEq o v] at this
    simp only [G]
    linarith
  · simp only [G, F.orCommEq u v]
    ring
  · rcases le_max_iff.1 (distBd43 h hF u v w o) with q | q
    · exact (min_le_left ..).trans (by simp only [G]; linarith)
    · exact (min_le_right ..).trans (by simp only [G]; linarith)
end APF.ForTranscendental.UnusedVars
end

/- P.M62159 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA
/-- Sc含J及lam -/
structure Sc where
  J:ℝ
  lam:ℝ
namespace Sc
/-- 取tiA为s.lam⁻¹^c -/
def tiA (s:Sc) (c:ℕ):ℝ := s.lam⁻¹^c
/-- 用上取整定义algMap -/
def algMap (s:Sc) (n C₀:ℕ):ℕ := ⌈s.J^((n+4)*C₀+20)⌉₊
/-- 用对数定义logSubIff -/
def logSubIff (s:Sc) (n C₀:ℕ):ℝ := Real.log (s.algMap n C₀)
end Sc
/-- 按条件筛出sm12 -/
def sm12 (C₀:ℕ) (J:ℝ):Type := {p:Nat.Primes // J^C₀ ≤ (p:ℕ) ∧ ((p:ℕ):ℝ) ≤ 2*J^C₀}
/-- 用外延性证函数为单射 -/
theorem sm12.injGt10 (C₀:ℕ) (J:ℝ):Function.Injective fun p:sm12 C₀ J => p.1.1 :=
  fun _ _ h => Subtype.ext (Subtype.ext h)
/-- 改写证属于筛选集的判据 -/
theorem sm12.iccIffSm {C₀:ℕ} {J:ℝ} {q:ℕ} :
    q ∈ (Finset.Icc ⌈J^C₀⌉₊ ⌊2*J^C₀⌋₊).filter Nat.Prime ↔ ∃ p:sm12 C₀ J, p.1.1 = q := by
  rw [Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨h1, h2⟩, hq⟩
    exact ⟨⟨⟨q, hq⟩, Nat.ceil_le.1 h1, (Nat.le_floor_iff' hq.ne_zero).1 h2⟩, rfl⟩
  · rintro ⟨p, rfl⟩
    exact ⟨⟨Nat.ceil_le.2 p.2.1, Nat.le_floor p.2.2⟩, p.1.2⟩
/-- 按定义证sm12 C₀ J有限 -/
theorem sm12.adjCl (C₀:ℕ) (J:ℝ):Finite (sm12 C₀ J) :=
  Finite.of_injective (β := ↥((Finset.Icc ⌈J^C₀⌉₊ ⌊2*J^C₀⌋₊).filter Nat.Prime))
    (fun p => ⟨p.1.1, sm12.iccIffSm.2 ⟨p, rfl⟩⟩) fun _ _ h => sm12.injGt10 C₀ J (Subtype.mk.inj h)
/-- 赋予sm12 C₀ J有限性 -/
instance (C₀:ℕ) (J:ℝ):Finite (sm12 C₀ J) := sm12.adjCl C₀ J
/-- 取尺度中的基数 -/
def instProperSpaceMat (C₀:ℕ) (J:ℝ):ℕ := ((Finset.Icc ⌈J^C₀⌉₊ ⌊2*J^C₀⌋₊).filter Nat.Prime).card
/-- 按定义估计T.card的上界 -/
theorem sm12.rkLeNcard {C₀:ℕ} {J:ℝ} (T:Finset (sm12 C₀ J)):T.card ≤ instProperSpaceMat C₀ J :=
  Finset.card_le_card_of_injOn (fun p => p.1.1) (fun p _ => Finset.mem_coe.2 (sm12.iccIffSm.2 ⟨p, rfl⟩))
    (sm12.injGt10 C₀ J).injOn
/-- 在尺度中要求存在有限集 -/
def EvalGtNcard {C₀:ℕ} {J:ℝ} (ε:ℝ) (Q:sm12 C₀ J → Prop):Prop :=
  ∃ suppLeLog:Finset ℕ, (suppLeLog.card:ℝ) ≤ ε*instProperSpaceMat C₀ J ∧ ∀ p:sm12 C₀ J, p.1.1 ∉ suppLeLog → Q p
namespace EvalGtNcard
variable {C₀:ℕ} {J ε ε':ℝ} {Q Q':sm12 C₀ J → Prop}
/-- 化简得EvalGtNcard ε Q -/
theorem filterH (hε:0 ≤ ε) (h: ∀ p, Q p):EvalGtNcard ε Q := ⟨∅, by simpa using by positivity, fun p _ => h p⟩
/-- 推出EvalGtNcard ε' Q' -/
theorem mono (h:EvalGtNcard ε Q) (hε:ε ≤ ε') (hQ: ∀ p, Q p → Q' p):EvalGtNcard ε' Q' :=
  let ⟨b, hb, H⟩ := h
  ⟨b, hb.trans (mul_le_mul_of_nonneg_right hε (Nat.cast_nonneg _)), fun p hp => hQ p (H p hp)⟩
/-- 转换数域得EvalGtNcard ε Q -/
theorem imLeTrans (T:Finset (sm12 C₀ J)) (hT:(T.card:ℝ) ≤ ε*instProperSpaceMat C₀ J) (h: ∀ p ∉ T, Q p):EvalGtNcard ε Q :=
  ⟨T.image fun p => p.1.1, le_trans (by exact_mod_cast Finset.card_image_le) hT,
    fun p hp => h p fun hpT => hp (Finset.mem_image_of_mem _ hpT)⟩
/-- 线性组合传递EvalGtNcard条件 -/
theorem depGt (h:EvalGtNcard ε Q) (h':EvalGtNcard ε' Q'):EvalGtNcard (ε+ε') fun p => Q p ∧ Q' p := by
  obtain ⟨b, hb, H⟩ := h
  obtain ⟨b', hb', H'⟩ := h'
  refine ⟨b ∪ b', ?_, fun p hp => ?_⟩
  · have:((b ∪ b').card:ℝ) ≤ b.card+b'.card := by exact_mod_cast Finset.card_union_le b b'
    linarith
  · rw [Finset.mem_union, not_or] at hp
    exact ⟨H p hp.1, H' p hp.2⟩
/-- 逐项比较传递EvalGtNcard条件 -/
theorem mulGt4 {N:ℕ} {Q:Fin N → sm12 C₀ J → Prop} (h: ∀ i, EvalGtNcard ε (Q i)) :
    EvalGtNcard (N*ε) fun p => ∀ i, Q i p := by
  choose b hb H using h
  refine ⟨Finset.univ.biUnion b, ?_, fun p hp i => H i p fun hi => hp (Finset.mem_biUnion.2 ⟨i, by simp, hi⟩)⟩
  calc ((Finset.univ.biUnion b).card:ℝ) ≤ ∑ i, ((b i).card:ℝ) := by exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ _i:Fin N, ε*instProperSpaceMat C₀ J := Finset.sum_le_sum fun i _ => hb i
    _ = N*ε*instProperSpaceMat C₀ J := by simp [mul_assoc]
/-- 按定义证转换数域得∃p,Q p -/
theorem jLeRk (h:EvalGtNcard ε Q) (hε:ε < 1) (hn:0 < instProperSpaceMat C₀ J): ∃ p, Q p := by
  obtain ⟨b, hb, H⟩ := h
  have hn':(0:ℝ) < instProperSpaceMat C₀ J := by exact_mod_cast hn
  have hlt:b.card < instProperSpaceMat C₀ J := by exact_mod_cast hb.trans_lt (mul_lt_of_lt_one_left hn' hε)
  obtain ⟨q, hq, hqb⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  obtain ⟨p, rfl⟩ := sm12.iccIffSm.1 hq
  exact ⟨p, H p hqb⟩
/-- 用δ控制EvalGtNcard -/
theorem ofFinSm (f:Nat.Primes → ℝ) (h0: ∀ p, 0 ≤ f p) {B δ:ℝ} (hδ:0 < δ)
    (h: ∀ s:Finset Nat.Primes, ∑ p ∈ s, f p*Real.log (p:ℕ) ≤ B) (hB:2*B ≤ ε*δ*instProperSpaceMat C₀ J) :
    EvalGtNcard (C₀ := C₀) (J := J) ε fun p => f p.1 ≤ δ := by
  classical
  have := Fintype.ofFinite (sm12 C₀ J)
  have hB0:0 ≤ B := by simpa using h ∅
  have hM:0 ≤ ε*instProperSpaceMat C₀ J := nonneg_of_mul_nonneg_right (a := δ) (by linarith) hδ
  have diffExp: ∀ p:Nat.Primes, 1 ≤ 2*Real.log (p:ℕ) := fun p => by
    have:Real.log 2 ≤ Real.log (p:ℕ) := Real.log_le_log two_pos (by exact_mod_cast p.2.two_le)
    linarith [Real.log_two_gt_d9]
  have hsum: ∑ p:sm12 C₀ J, f p.1 ≤ δ*(ε*instProperSpaceMat C₀ J) :=
    calc ∑ p:sm12 C₀ J, f p.1 ≤ ∑ p:sm12 C₀ J, 2*(f p.1*Real.log (p.1:ℕ)) :=
          Finset.sum_le_sum fun p _ => by nlinarith [h0 p.1, diffExp p.1]
      _ = 2 * ∑ q ∈ Finset.univ.image fun p:sm12 C₀ J => p.1, f q*Real.log (q:ℕ) := by
          rw [← Finset.mul_sum]
          exact congrArg _ (Finset.sum_image (f := fun q:Nat.Primes => f q*Real.log (q:ℕ))
            fun _ _ _ _ h => Subtype.ext h).symm
      _ ≤ 2*B := by gcongr; exact h _
      _ ≤ δ*(ε*instProperSpaceMat C₀ J) := by linarith
  exact imLeTrans _ (UFRep.filterLeM _ _ (fun p _ => h0 p.1) hδ.le hM hsum) fun p hp => by simpa using hp
/-- 改写证EvalGtNcard整除m -/
theorem coeffBd {m:ℤ} (hm:m ≠ 0) (h:2*Real.log |(m:ℝ)| ≤ ε*instProperSpaceMat C₀ J) :
    EvalGtNcard (C₀ := C₀) (J := J) ε fun p => ¬ ((p.1.1:ℕ):ℤ) ∣ m := by
  have hm':m.natAbs ≠ 0 := Int.natAbs_ne_zero.2 hm
  refine ⟨m.natAbs.primeFactors, (UFRep.prBd hm').trans ?_, fun p hp hd => hp ?_⟩
  · rwa [Nat.cast_natAbs, Int.cast_abs]
  · exact Nat.mem_primeFactors.2 ⟨p.1.2, Int.natCast_dvd.1 hd, hm'⟩
/-- 选取θ控制EvalGtNcard -/
theorem choice {Θ:Type} [Fintype Θ] [Nonempty Θ] (f₀:Θ → ℝ) (f:Θ → sm12 C₀ J → ℝ)
    (h₀: ∀ θ, 0 ≤ f₀ θ) (h: ∀ θ p, 0 ≤ f θ p) {B₀ B:ℝ} (hB₀:(𝔼 θ, f₀ θ) ≤ B₀) (hε:0 < ε)
    (hB:EvalGtNcard ε' fun p => (𝔼 θ, f θ p) ≤ B) :
    ∃ θ, f₀ θ ≤ 3*B₀ ∧ EvalGtNcard (ε+ε') fun p => f θ p ≤ 3*B/ε := by
  classical
  have := Fintype.ofFinite (sm12 C₀ J)
  set good:Finset (sm12 C₀ J) := Finset.univ.filter fun p => (𝔼 θ, f θ p) ≤ B
  have spanUniv_33:(𝔼 θ, ∑ p ∈ good, f θ p) ≤ B*good.card := by
    rw [Finset.expect_sum_comm, mul_comm, ← nsmul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ fun p hp => (Finset.mem_filter.1 hp).2
  obtain ⟨θ, hθ₀, hθ⟩ := UFRep.mulBd103 f₀ (fun θ => ∑ p ∈ good, f θ p) h₀
    (fun θ => Finset.sum_nonneg fun p _ => h θ p) hB₀ spanUniv_33
  refine ⟨θ, hθ₀, ?_⟩
  have hcard:((good.filter fun p => 3*B/ε < f θ p).card:ℝ) ≤ ε*good.card := by
    rcases good.eq_empty_or_nonempty with hg | ⟨p, hp⟩
    · simp [hg]
    have hB0:0 ≤ B := (Finset.expect_nonneg fun θ _ => h θ p).trans (Finset.mem_filter.1 hp).2
    refine UFRep.filterLeM _ _ (fun p _ => h θ p) (by positivity) (by positivity) (hθ.trans_eq ?_)
    field_simp
  have hMulEqBy_148:EvalGtNcard ε fun p => p ∈ good → f θ p ≤ 3*B/ε := by
    refine imLeTrans _ (hcard.trans ?_) fun p hp hg => not_lt.1 fun hlt => hp (Finset.mem_filter.2 ⟨hg, hlt⟩)
    gcongr
    exact sm12.rkLeNcard good
  exact (hMulEqBy_148.depGt hB).mono le_rfl fun p hp => hp.1 (Finset.mem_filter.2 ⟨Finset.mem_univ p, hp.2⟩)
end EvalGtNcard
end APF.ResGeo
end
end

/- P.M50171 -/
section
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.Reg
open APF APF.ResGeo
/-- 组合m与al等结构 -/
class srA.{u} : Type u where
  m:ℕ
  al:ℕ
  be:ℕ
  t:ℝ
  hAddLeAl:m+4 ≤ al
  hBeBound:530 ≤ be
/-- 取值为10^6*((K.m:ℝ)+1)^3 -/
def srA.T [K:srA]:ℝ := 10^6*((K.m:ℝ)+1)^3
/-- 取sumEv为K.t -/
def sumEv [K:srA] (_s:Sc):ℝ := K.t
/-- 用幂定义srMem -/
def srMem [srA] (s:Sc):ℝ := (Arithmetic.Reg.sumEv s)⁻¹^2
/-- 用幂定义erA -/
def erA [srA] (s:Sc) (a:ℕ):ℝ := (Arithmetic.Reg.sumEv s)⁻¹^a
/-- 验证幂满足srA.T -/
def srA.SrLam [K:srA] (s:Sc):Prop := srA.T ≤ (Arithmetic.Reg.sumEv s) ∧ (Arithmetic.Reg.sumEv s)^K.al ≤ s.lam ∧ s.lam^K.be ≤ s.J ∧ Real.log s.J ≤ (Arithmetic.Reg.sumEv s)
/-- 通过𝓟构造subIff2 -/
def subIff2 [srA]:Filter Sc := 𝓟 {s | srA.SrLam s}
/-- 要求Bd含le等字段 -/
class Bd [K:srA] (x:ℝ):Prop where
  le:x ≤ K.m
variable [K:srA]
/-- 用量化式刻画subIff2 -/
theorem iffIffSr {p:Sc → Prop}:(∀ᶠ s in subIff2, p s) ↔ ∀ s:Sc, srA.SrLam s → p s := eventually_principal
/-- 用(K.m:ℝ)+1控制1:ℝ -/
theorem addBd30:(1:ℝ) ≤ (K.m:ℝ)+1 := le_add_of_nonneg_left K.m.cast_nonneg
/-- 推出x≤srA.T -/
theorem xLeSr3 {x:ℝ} (h:x ≤ 10^6*((K.m:ℝ)+1)):x ≤ srA.T :=
  h.trans (mul_le_mul_of_nonneg_left (le_self_pow₀ addBd30 (by norm_num)) (by norm_num))
/-- 线性组合得x≤srA.T -/
theorem xLeSr {x:ℝ} (h:x ≤ 10^6):x ≤ srA.T := xLeSr3 (by linarith [addBd30 (K := K)])
/-- 尺度中传递p条件 -/
theorem mvP3 {p:Prop} (h:K.m+4 ≤ K.al → 530 ≤ K.be → p):p := h K.hAddLeAl K.hBeBound
section Sites
variable (x:ℝ) [hx:Bd x]
/-- 线性组合得x≤srA.T -/
theorem xLeSr2:x ≤ srA.T := xLeSr3 (by linarith [hx.le, addBd30 (K := K)])
/-- 线性组合得2*x≤srA.T -/
theorem mulLeSr2:2*x ≤ srA.T := xLeSr3 (by linarith [hx.le, addBd30 (K := K)])
/-- 线性组合得8*x≤srA.T -/
theorem mulLeSr:8*x ≤ srA.T := xLeSr3 (by linarith [hx.le, addBd30 (K := K)])
/-- 线性组合得6+6*x≤srA.T -/
theorem addLeSr5:6+6*x ≤ srA.T := xLeSr3 (by linarith [hx.le, addBd30 (K := K)])
/-- 线性组合得2*x+2≤srA.T -/
theorem addLeSr6:2*x+2 ≤ srA.T := xLeSr3 (by linarith [hx.le, addBd30 (K := K)])
end Sites
section Nat
variable (n:ℕ) [hn:Bd (n:ℝ)]
/-- 用srA.T控制(n:ℝ)+1 -/
theorem addLeSr:(n:ℝ)+1 ≤ srA.T := xLeSr3 (by linarith [hn.le, addBd30 (K := K)])
variable (C₀:ℕ) [hC:Bd (C₀:ℝ)]
/-- 线性组合得x*y≤srA.T -/
theorem mulLeSr3 {x y:ℝ} (hx:x ≤ 400*(2*n+52)) (hy₀:0 ≤ y) (hy:y ≤ (n+4)*C₀+23):x*y ≤ srA.T := by
  have hm:(0:ℝ) ≤ K.m := K.m.cast_nonneg
  have h₁:x ≤ 20800*((K.m:ℝ)+1) := by linarith [hn.le]
  have h₂:((n:ℝ)+4)*C₀ ≤ (K.m+4)*K.m := mul_le_mul (by linarith [hn.le]) hC.le C₀.cast_nonneg (by linarith)
  have h₃:y ≤ 23*((K.m:ℝ)+1)^2 := by nlinarith [mul_nonneg hm hm]
  calc x*y ≤ 20800*((K.m:ℝ)+1)*(23*((K.m:ℝ)+1)^2) := mul_le_mul h₁ h₃ hy₀ (by positivity)
    _ = 478400*((K.m:ℝ)+1)^3 := by ring
    _ ≤ srA.T := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
/-- 用srA.T控制乘(n:ℝ)的积 -/
theorem addLeSr2:(n:ℝ)*(C₀+1) ≤ srA.T :=
  mulLeSr3 n C₀ (by linarith [n.cast_nonneg (α := ℝ)]) (by positivity)
    (by nlinarith [n.cast_nonneg (α := ℝ), C₀.cast_nonneg (α := ℝ)])
/-- 用srA.T控制和 -/
theorem addLeSr7:((n:ℝ)+4)*C₀+21 ≤ srA.T :=
  (one_mul _).symm.trans_le (mulLeSr3 n C₀ (by linarith [n.cast_nonneg (α := ℝ)]) (by positivity) (by linarith))
/-- 用srA.T控制积 -/
theorem addLeSr4:(2*(n:ℝ)+52)*((n+4)*C₀+21) ≤ srA.T :=
  mulLeSr3 n C₀ (by linarith [n.cast_nonneg (α := ℝ)]) (by positivity) (by linarith)
/-- 用srA.T控制乘(n:ℝ)的积 -/
theorem addLeSr3:(n:ℝ)*((n+4)*C₀+22) ≤ srA.T :=
  mulLeSr3 n C₀ (by linarith [n.cast_nonneg (α := ℝ)]) (by positivity) (by linarith)
end Nat
/-- 用s.lam控制幂 -/
theorem srA.SrLam.powLeLam {s:Sc} (h:srA.SrLam s) {a:ℕ} (ha:a ≤ K.al):(Arithmetic.Reg.sumEv s)^a ≤ s.lam :=
  (pow_le_pow_right₀ ((xLeSr (by norm_num)).trans h.1) ha).trans h.2.1
/-- 化简得s.lam^a≤s.J -/
theorem srA.SrLam.lamBd13 {s:Sc} (h:srA.SrLam s) {a:ℕ} (ha:a ≤ K.be):s.lam^a ≤ s.J :=
  (pow_le_pow_right₀ (by simpa using h.powLeLam (Nat.zero_le _)) ha).trans h.2.2.1
/-- 最终有srA.SrLam s -/
theorem subIffSr: ∀ᶠ s:Sc in subIff2, srA.SrLam s := iffIffSr.2 fun _ h => h
/-- 最终满足对数条件 -/
theorem logLeAr: ∀ᶠ s:Sc in subIff2, Real.log s.J ≤ (Arithmetic.Reg.sumEv s) := subIffSr.mono fun _ h => h.2.2.2
/-- 由单调性证明evalEqDep -/
theorem evalEqDep (c:ℝ) (hc:c ≤ srA.T): ∀ᶠ s:Sc in subIff2, c ≤ (Arithmetic.Reg.sumEv s) := subIffSr.mono fun _ h => hc.trans h.1
/-- 环化简证最终满足积条件 -/
theorem evalE9 (c:ℝ) (a:ℕ) (hT:c ≤ srA.T) (ha:a+1 ≤ K.al): ∀ᶠ s:Sc in subIff2, c*(Arithmetic.Reg.sumEv s)^a ≤ s.lam := by
  filter_upwards [evalEqDep c hT, evalEqDep 0 (Arithmetic.Reg.xLeSr (by norm_num)), subIffSr] with s hc h0 h
  calc c*(Arithmetic.Reg.sumEv s)^a ≤ (Arithmetic.Reg.sumEv s)*(Arithmetic.Reg.sumEv s)^a := by gcongr
    _ = (Arithmetic.Reg.sumEv s)^(a+1) := by ring
    _ ≤ s.lam := h.powLeLam ha
/-- 整数运算证最终有c≤s.lam -/
theorem cLeLam (c:ℝ) (hT:c ≤ srA.T): ∀ᶠ s:Sc in subIff2, c ≤ s.lam := by simpa using evalE9 c 0 hT (Arithmetic.Reg.mvP3 (by intro _ _; omega))
/-- 环化简证最终有c*s.lam^a≤s.J -/
theorem lamBd (c:ℝ) (a:ℕ) (hT:c ≤ srA.T) (ha:a+1 ≤ K.be): ∀ᶠ s:Sc in subIff2, c*s.lam^a ≤ s.J := by
  filter_upwards [cLeLam c hT, cLeLam 0 (Arithmetic.Reg.xLeSr (by norm_num)), subIffSr] with s hc h0 h
  calc c*s.lam^a ≤ s.lam*s.lam^a := by gcongr
    _ = s.lam^(a+1) := by ring
    _ ≤ s.J := h.lamBd13 ha
/-- 整数运算证最终有c≤s.J -/
theorem cBd (c:ℝ) (hT:c ≤ srA.T): ∀ᶠ s:Sc in subIff2, c ≤ s.J := by simpa using lamBd c 0 hT (Arithmetic.Reg.mvP3 (by intro _ _; omega))
/-- 化简证整数运算证明lamBd2 -/
theorem lamBd2: ∀ᶠ s:Sc in subIff2, 2 ≤ (Arithmetic.Reg.sumEv s) ∧ (Arithmetic.Reg.sumEv s) ≤ s.lam ∧ s.lam ≤ s.J := by
  filter_upwards [evalEqDep 2 (Arithmetic.Reg.xLeSr (by norm_num)), subIffSr] with s h2 h
  exact ⟨h2, by simpa using h.powLeLam (a := 1) (Arithmetic.Reg.mvP3 (by intro _ _; omega)), by simpa using h.lamBd13 (a := 1) (Arithmetic.Reg.mvP3 (by intro _ _; omega))⟩
/-- 整数运算证最终有2^(n+3)≤s.J -/
theorem powBd322 (n:ℕ) [hn:Bd (n:ℝ)]: ∀ᶠ s:Sc in subIff2, 2^(n+3) ≤ s.J := by
  have:n ≤ K.m := by exact_mod_cast hn.le
  filter_upwards [lamBd2, subIffSr] with s ⟨h2, _, hJA⟩ h
  exact (pow_le_pow_left₀ (by norm_num) h2 _).trans ((h.powLeLam (Arithmetic.Reg.mvP3 (by intro _ _; omega))).trans hJA)
omit K in
/-- 推出c*x^b*x⁻¹^(a+b+1)≤x⁻¹^a -/
private theorem powBd160 {c x:ℝ} (hx:0 < x) (hc:c ≤ x) (b a:ℕ) :
    c*x^b*x⁻¹^(a+b+1) ≤ x⁻¹^a :=
  calc c*x^b*x⁻¹^(a+b+1) ≤ x*x^b*x⁻¹^(a+b+1) := by gcongr
    _ = (x*x⁻¹)^(b+1)*x⁻¹^a := by ring
    _ = x⁻¹^a := by rw [mul_inv_cancel₀ hx.ne', one_pow, one_mul]
/-- 最终满足积条件 -/
theorem powBdA19 (c:ℝ) (b a:ℕ) (hT:c ≤ srA.T): ∀ᶠ s:Sc in subIff2, c*(Arithmetic.Reg.sumEv s)^b*(Arithmetic.Reg.erA s) (a+b+1) ≤ (Arithmetic.Reg.erA s) a := by
  filter_upwards [evalEqDep c hT, evalEqDep 1 (Arithmetic.Reg.xLeSr (by norm_num))] with s hc h1
  exact powBd160 (one_pos.trans_le h1) hc b a
/-- 最终满足积条件 -/
theorem lamBd4 (c:ℝ) (b a:ℕ) (hT:c ≤ srA.T): ∀ᶠ s:Sc in subIff2, c*s.lam^b*s.tiA (a+b+1) ≤ s.tiA a := by
  filter_upwards [cLeLam c hT, cLeLam 1 (Arithmetic.Reg.xLeSr (by norm_num))] with s hc h1
  exact powBd160 (one_pos.trans_le h1) hc b a
/-- 改写证最终满足积条件 -/
theorem mulBd7 (c:ℝ) (a:ℕ) (hT:c ≤ srA.T) (ha:a+1 ≤ K.al): ∀ᶠ s:Sc in subIff2, c*s.tiA 1 ≤ (Arithmetic.Reg.erA s) a := by
  filter_upwards [evalE9 c a hT ha, evalEqDep 1 (Arithmetic.Reg.xLeSr (by norm_num)), cLeLam 1 (Arithmetic.Reg.xLeSr (by norm_num))] with s hc ht hl
  have addBoundCls:0 < (Arithmetic.Reg.sumEv s)^a := by positivity
  rw [Sc.tiA, Arithmetic.Reg.erA, pow_one, inv_pow, ← div_eq_mul_inv, ← one_div, div_le_div_iff₀ (by positivity) addBoundCls, one_mul]
  exact hc
/-- 展开证明antitoneBd -/
theorem antitoneBd: ∀ᶠ s:Sc in subIff2, (∀ a, 0 < (Arithmetic.Reg.erA s) a) ∧ Antitone (Arithmetic.Reg.erA s) ∧ (∀ a, 0 < s.tiA a) ∧ Antitone s.tiA := by
  filter_upwards [evalEqDep 1 (Arithmetic.Reg.xLeSr (by norm_num)), cLeLam 1 (Arithmetic.Reg.xLeSr (by norm_num))] with s ht hl
  refine ⟨fun a => by unfold Arithmetic.Reg.erA; positivity, fun a b hab => ?_, fun a => by unfold Sc.tiA; positivity,
    fun a b hab => ?_⟩
  · exact pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ ht) hab
  · exact pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hl) hab
/-- 由单调性证最终满足积条件 -/
theorem mulLePow2 (n:ℕ) {C₀:ℕ} (h:1 ≤ C₀) [Bd (n:ℝ)]: ∀ᶠ s:Sc in subIff2, 20 ≤ s.logSubIff n C₀ ∧
    s.logSubIff n C₀ ≤ ((n+4)*C₀+21)*(Arithmetic.Reg.sumEv s) ∧ (2*s.J^C₀)^(n+3)*s.J^20 ≤ s.algMap n C₀ := by
  filter_upwards [cBd 2 (Arithmetic.Reg.xLeSr (by norm_num)), powBd322 n, logLeAr, cBd 3 (Arithmetic.Reg.xLeSr (by norm_num))] with s h2 hn hLog9 h3
  set N := (n+4)*C₀+20 with hN
  have hJA:0 < s.J := by linarith
  have hJEqVolume:1 ≤ s.J^N := one_le_pow₀ (by linarith)
  have hlowAux:s.J^N ≤ s.algMap n C₀ := Nat.le_ceil _
  have hupAux:(s.algMap n C₀:ℝ) ≤ s.J^(N+1) :=
    calc (s.algMap n C₀:ℝ) ≤ s.J^N+1 := (Nat.ceil_lt_add_one (by positivity)).le
      _ ≤ s.J^N*2 := by linarith
      _ ≤ s.J^N*s.J := by gcongr
      _ = s.J^(N+1) := (pow_succ _ _).symm
  refine ⟨?_, ?_, le_trans ?_ hlowAux⟩
  · have one:1 ≤ Real.log s.J := (Real.le_log_iff_exp_le hJA).2 (by linarith [Real.exp_one_lt_d9])
    have hLeLeft2:(20:ℝ) ≤ N := by exact_mod_cast Nat.le_add_left _ _
    calc (20:ℝ) ≤ (N:ℝ)*Real.log s.J := hLeLeft2.trans (le_mul_of_one_le_right N.cast_nonneg one)
      _ = Real.log (s.J^N) := (Real.log_pow _ _).symm
      _ ≤ s.logSubIff n C₀ := Real.log_le_log (by positivity) hlowAux
  · calc s.logSubIff n C₀ ≤ Real.log (s.J^(N+1)) := Real.log_le_log (by linarith) hupAux
      _ = ((n+4)*C₀+21)*Real.log s.J := by rw [Real.log_pow, hN]; push_cast; ring
      _ ≤ ((n+4)*C₀+21)*(Arithmetic.Reg.sumEv s) := mul_le_mul_of_nonneg_left hLog9 (by positivity)
  · have hC:(2:ℝ)^(n+3) ≤ s.J^C₀ := hn.trans (le_self_pow₀ (by linarith) (by omega))
    calc (2*s.J^C₀)^(n+3)*s.J^20 = 2^(n+3)*((s.J^C₀)^(n+3)*s.J^20) := by ring
      _ ≤ s.J^C₀*((s.J^C₀)^(n+3)*s.J^20) := by gcongr
      _ = s.J^N := by rw [hN]; ring
/-- 线性组合证最终满足幂条件 -/
theorem powBd30 {C₀:ℕ} (h:10 ≤ C₀): ∀ᶠ s:Sc in subIff2, s.J^9 ≤ instProperSpaceMat C₀ s.J := by
  filter_upwards [cBd (361^2) (Arithmetic.Reg.xLeSr (by norm_num))] with s hJA
  have h1:1 ≤ s.J := le_trans (by norm_num) hJA
  have hx:1 ≤ s.J^C₀ := one_le_pow₀ h1
  set m := ⌊s.J^C₀⌋₊
  have hm1:(1:ℝ) ≤ m := by exact_mod_cast Nat.le_floor (by exact_mod_cast hx)
  have hlt:s.J^C₀ < m+1 := Nat.lt_floor_add_one _
  have hle:(m:ℝ) ≤ s.J^C₀ := Nat.floor_le (by positivity)
  have hsub:UFRep.iocFilter m ⊆ (Finset.Icc ⌈s.J^C₀⌉₊ ⌊2*s.J^C₀⌋₊).filter Nat.Prime := by
    refine Finset.filter_subset_filter _ fun q hq => ?_
    obtain ⟨hq1Aux, hq2Aux⟩ := Finset.mem_Ioc.1 hq
    refine Finset.mem_Icc.2 ⟨Nat.ceil_le.2 (hlt.le.trans (by exact_mod_cast hq1Aux)), Nat.le_floor ?_⟩
    have:(q:ℝ) ≤ 2*m := by exact_mod_cast hq2Aux
    linarith
  have hTendstoEqBy:s.J^10 ≤ 2*m := by linarith [pow_le_pow_right₀ h1 h]
  exact (UFRep.powLeFilter hJA hTendstoEqBy).trans (by exact_mod_cast Finset.card_le_card hsub)
/-- 转换数域证明valPos13 -/
theorem valPos13 {C₀:ℕ} (h:10 ≤ C₀): ∀ᶠ s:Sc in subIff2, 0 < instProperSpaceMat C₀ s.J := by
  filter_upwards [powBd30 h, cBd 1 (Arithmetic.Reg.xLeSr (by norm_num))] with s hs h1
  exact_mod_cast (one_pos.trans_le (one_le_pow₀ h1)).trans_le hs
end Arithmetic.Reg
end
end
end

/- P.M38440 -/
section
open MeasureTheory
noncomputable section
namespace APF
variable {L:Type*} [CRL L] {𝒟:Set L} {Ω:Type*} [mΩ:MeasurableSpace Ω]
/-- 构造botTop2的见证 -/
theorem L2F.IsOpp.botTop2 {x x':L2F L} (h:L2F.IsOpp x x'):TopBotSupInfSubtype {S | L2F.PairingsAt x x' S} :=
  let ⟨bot, top, sup, inf, lim⟩ := h.supInc
  ⟨top, bot, fun _ ha _ hb => sup ha hb, fun _ ha _ hb => inf ha hb, fun _ ha => lim ha⟩
namespace TopBotSupInfSubtype
variable (h:TopBotSupInfSubtype 𝒟) (C:MsSpaceCell Ω L)
/-- 由E和hE构造msSpace2 -/
abbrev msSpace2:MeasurableSpace Ω where
  MeasurableSet' E := MeasurableSet E ∧ C.cell E ∈ 𝒟 ∧ C.cell Eᶜ ∈ 𝒟
  measurableSet_empty := ⟨.empty, C.cellEqBot ▸ h.bot, by rw [Set.compl_empty, C.hCellEqTop]; exact h.top⟩
  measurableSet_compl E hE := ⟨hE.1.compl, hE.2.2, by rw [compl_compl]; exact hE.2.1⟩
  measurableSet_iUnion E hE := by
    refine ⟨.iUnion fun i => (hE i).1, ?_, ?_⟩
    · rw [C.cell2 fun i => (hE i).1]
      exact h.limSupMem fun i => (hE i).2.1
    · rw [Set.compl_iUnion, C.cellE fun i => (hE i).1.compl]
      exact h.limInfMem fun i => (hE i).2.2
/-- 用外延性证[h.msSpace2 C] g可测 -/
theorem msSpace {g:Ω → ℝ} (hg:Measurable g) (up: ∀ a, C.cell {ω | a ≤ g ω} ∈ 𝒟)
    (degEv: ∀ a, C.cell {ω | a ≤ -g ω} ∈ 𝒟):Measurable[h.msSpace2 C] g := by
  refine @measurable_of_Ici _ _ _ _ _ (h.msSpace2 C) _ _ _ g fun a => ⟨hg measurableSet_Ici, up a, ?_⟩
  have below:(g ⁻¹' Set.Ici a)ᶜ = ⋃ n:ℕ, {ω | -a+1/(n+1) ≤ -g ω} := by
    ext ω
    simp only [Set.mem_compl_iff, Set.mem_preimage, Set.mem_Ici, not_le, Set.mem_iUnion, Set.mem_ofPred_eq]
    refine ⟨fun lt => ?_, fun ⟨n, le⟩ => ?_⟩
    · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 lt)
      exact ⟨n, by linarith⟩
    · linarith [(Nat.one_div_pos_of_nat:(0:ℝ) < 1/(n+1))]
  rw [below, C.cell2 fun n => measurableSet_le measurable_const hg.fun_neg]
  exact h.limSupMem fun n => degEv _
include h in
/-- 推出C.cell (g ⁻¹' F)∈𝒟 -/
theorem cellMem {J:Type*} {g:Ω → J → ℝ} (hg:Measurable g)
    (up: ∀ i a, C.cell {ω | a ≤ g ω i} ∈ 𝒟) (degEv: ∀ i a, C.cell {ω | a ≤ -g ω i} ∈ 𝒟) {F:Set (J → ℝ)}
    (hF:MeasurableSet F):C.cell (g ⁻¹' F) ∈ 𝒟 := by
  have measGt:Measurable[h.msSpace2 C] g := @Measurable.of_eval _ _ _ (h.msSpace2 C) _ g fun i =>
    h.msSpace C ((measurable_pi_apply i).comp hg) (up i) (degEv i)
  exact (measGt hF).2.1
end TopBotSupInfSubtype
end APF
end
end

/- P.M94311 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.PPM
open RMA APF.ResGeo
section Lattice
variable {L:Type*} [CRL L]
/-- 定义SuccH -/
def SuccH (x y:L2F L) (c:ℝ):Prop := (∀ a, x.step a ≤ y.step (a-c)) ∧ ∀ a, y.step a ≤ x.step (a-c)
/-- 由carrier和a构造sg17 -/
def sg17 (L:Type*) [CRL L]:Subgroup (L ≃o L) where
  carrier := {e | ∀ a, val (e a) = val a}
  mul_mem' {e f} he hf a := (he _).trans (hf a)
  one_mem' _ := rfl
  inv_mem' {e} he a := by rw [← he (e⁻¹ a)]; exact congrArg val (e.apply_symm_apply a)
/-- 为(sg17 L) (L2F L)给出MulAction -/
instance:MulAction (sg17 L) (L2F L) where
  smul e x := L2F.mapRank ⟨e.1, e.1.monotone⟩ e.2 e.1.map_top x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
/-- 推出(e•x).step a=e.1 (x.step a) -/
@[simp] theorem sg17.stepBd (e:sg17 L) (x:L2F L) (a:ℝ):(e • x).step a = e.1 (x.step a) := rfl
/-- 将数乘写作APF.RMA.box值 -/
theorem sg17.boxE (e:sg17 L) (x y:L2F L):e • (APF.RMA.box x y) = (APF.RMA.box (e • x) (e • y)) :=
  L2F.rangeStepEq2 ⟨e.1, e.1.monotone⟩ e.2 e.1.map_top e.1.map_inf x y
/-- 推出cPair (e•x) (e•y)=cPair x y -/
theorem sg17.mat9 (e:sg17 L) (x y:L2F L):cPair (e • x) (e • y) = cPair x y :=
  L2F.mat92 ⟨e.1, e.1.monotone⟩ e.2 e.1.map_top e.1.map_inf x y
/-- 将数乘写作L2F.ofLatEl值 -/
theorem sg17.monotoneTopEq (e:sg17 L) (S:L):e • L2F.ofLatEl S = L2F.ofLatEl (e.1 S) :=
  L2F.stepIteEq ⟨e.1, e.1.monotone⟩ e.2 e.1.map_top S
/-- 改写传递L2F.stepCan条件 -/
theorem sg17.comapBdL (e:sg17 L) {x x' y:L2F L} (h:L2F.stepCan x x' y) :
    L2F.stepCan (e • x) (e • x') (e • y) := fun a => by
  have comapBd := h a
  rwa [L2F.PairingsAt, ← mat9 e, ← mat9 e (L2F.ofLatEl _) x', monotoneTopEq] at comapBd
/-- 用阶梯值控制f -/
theorem stepBd50 {f:L → L} (mono:Monotone f) (sup: ∀ A:ℝ → L, f (⨆ a, A a) = ⨆ a, f (A a))
    {x y x' y':L2F L} {c c':ℝ} (h: ∀ a, f (x.step a) ≤ y.step (a-c))
    (h': ∀ a, f (x'.step a) ≤ y'.step (a-c')) (a:ℝ) :
    f ((APF.RMA.box x x').step a) ≤ (APF.RMA.box y y').step (a-(c+c')) := by
  rw [L2F.stepEqIcc, L2F.stepEqIcc]
  refine le_iInf₂ fun b hb => ?_
  have lt:b+(c+c') ∈ Set.Iio a := Set.mem_Iio.2 (lt_sub_iff_add_lt.1 (Set.mem_Iio.1 hb))
  refine (mono (iInf₂_le (b+(c+c')) lt)).trans ?_
  rw [sup]
  refine iSup_le fun t => le_iSup_of_le (t-c) ((mono.map_inf_le _ _).trans (inf_le_inf (h t) ?_))
  exact (h' _).trans_eq (congrArg y'.step (by ring))
namespace SuccH
variable {x y z x' y':L2F L} {c c':ℝ}
/-- 稳定子中有SuccH x x c -/
theorem reflA (x:L2F L) (hc:0 ≤ c):SuccH x x c :=
  ⟨fun _ => x.anti (sub_le_self _ hc), fun _ => x.anti (sub_le_self _ hc)⟩
/-- 稳定子中有SuccH y x c -/
theorem symm (h:SuccH x y c):SuccH y x c := ⟨h.2, h.1⟩
/-- 改写得SuccH x z (c+c') -/
theorem trans (h:SuccH x y c) (h':SuccH y z c'):SuccH x z (c+c') :=
  ⟨fun a => (h.1 a).trans ((h'.1 _).trans_eq (by rw [sub_sub])),
    fun a => (h'.2 a).trans ((h.2 _).trans_eq (by rw [sub_sub, add_comm]))⟩
/-- 稳定子中有SuccH x y c' -/
theorem mono (h:SuccH x y c) (hc:c ≤ c'):SuccH x y c' :=
  ⟨fun a => (h.1 a).trans (y.anti (sub_le_sub_left hc a)), fun a => (h.2 a).trans (x.anti (sub_le_sub_left hc a))⟩
/-- 推出SuccH (e•x) (e•y) c -/
theorem smul (e:sg17 L) (h:SuccH x y c):SuccH (e • x) (e • y) c :=
  ⟨fun a => e.1.monotone (h.1 a), fun a => e.1.monotone (h.2 a)⟩
/-- 按定义传递SuccH条件 -/
theorem box (h:SuccH x y c) (h':SuccH x' y' c'):SuccH (APF.RMA.box x x') (APF.RMA.box y y') (c+c') :=
  ⟨stepBd50 monotone_id (fun _ => rfl) h.1 h'.1, stepBd50 monotone_id (fun _ => rfl) h.2 h'.2⟩
/-- 改写得SuccH x y c -/
theorem equivEqZero {z':L2F L} (hz:L2F.IsOpp z z') (hx:L2F.stepCan z z' x) (hy:L2F.stepCan z z' y)
    (h:SuccH (APF.RMA.box x z) (APF.RMA.box y z) c):SuccH x y c := by
  have sum := h.box (reflA z' le_rfl)
  rwa [hz.xId4 hx, hz.xId4 hy, add_zero] at sum
end SuccH
/-- 要求在稳定子中要求存在c -/
def AtTopH (p:ℕ) {ι:Type} (x y:ℕ → ι → L2F L):Prop :=
  ∃ c:ℝ, ∀ᶠ D in atTop, ∀ i, SuccH (x D i) (y D i) (c/(p:ℝ)^D)
namespace AtTopH
variable {p:ℕ} {ι ι':Type} {x y z x' y':ℕ → ι → L2F L}
/-- 稳定子中有AtTopH p x x -/
theorem reflA (x:ℕ → ι → L2F L):AtTopH p x x :=
  ⟨0, .of_forall fun D i => SuccH.reflA (x D i) (zero_div _).ge⟩
/-- 按定义得AtTopH p x y -/
theorem ofeqA (h: ∀ D i, x D i = y D i):AtTopH p x y := by
  obtain rfl:x = y := funext₂ h
  exact reflA x
/-- 由单调性得AtTopH p y x -/
theorem symm (h:AtTopH p x y):AtTopH p y x := h.imp fun _ hc => hc.mono fun _ hD i => (hD i).symm
/-- 稳定子中有AtTopH p x z -/
theorem trans (h:AtTopH p x y) (h':AtTopH p y z):AtTopH p x z := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨c', hc'⟩ := h'
  refine ⟨c+c', ?_⟩
  filter_upwards [hc, hc'] with D hD hD' i
  exact add_div c c' _ ▸ (hD i).trans (hD' i)
/-- AtTopH对数乘的封闭性 -/
theorem smul (e:ℕ → ι → sg17 L) (h:AtTopH p x y):AtTopH p (fun D i => e D i • x D i) fun D i => e D i • y D i :=
  h.imp fun _ hc => hc.mono fun D hD i => (hD i).smul (e D i)
/-- 用add_div推出AtTopH -/
theorem box (h:AtTopH p x y) (h':AtTopH p x' y') :
    AtTopH p (fun D i => (APF.RMA.box (x D i) (x' D i))) fun D i => (APF.RMA.box (y D i) (y' D i)) := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨c', hc'⟩ := h'
  refine ⟨c+c', ?_⟩
  filter_upwards [hc, hc'] with D hD hD' i
  exact add_div c c' _ ▸ (hD i).box (hD' i)
/-- 由单调性传递AtTopH条件 -/
theorem comp (h:AtTopH p x y) (f:ℕ → ι' → ι):AtTopH p (fun D i => x D (f D i)) fun D i => y D (f D i) :=
  h.imp fun _ hc => hc.mono fun D hD i => hD (f D i)
/-- 由单调性得AtTopH p x y -/
theorem finAbove {J:Type} [Finite J] (f:ι → J)
    (h: ∀ j, AtTopH p (fun D (i:{i // f i = j}) => x D i) fun D i => y D i):AtTopH p x y := by
  choose c hc using h
  obtain ⟨C, hC⟩ := (Set.finite_range c).bddAbove
  refine ⟨C, (eventually_all.2 hc).mono fun D hD i => (hD (f i) ⟨i, rfl⟩).mono ?_⟩
  exact div_le_div_of_nonneg_right (hC (Set.mem_range_self _)) (by positivity)
/-- 由单调性得AtTopH p x y -/
theorem equivEqZero {z z':L2F L} (hz:L2F.IsOpp z z') (hx: ∀ D i, L2F.stepCan z z' (x D i))
    (hy: ∀ D i, L2F.stepCan z z' (y D i)) (h:AtTopH p (fun D i => (APF.RMA.box (x D i) z)) fun D i => (APF.RMA.box (y D i) z)):AtTopH p x y :=
  h.imp fun _ hc => hc.mono fun D hD i => (hD i).equivEqZero hz (hx D i) (hy D i)
end AtTopH
end Lattice
variable {K:Type} [Field K] {M M':FMS.{0} K}
/-- 取mvMat为M.toSMS.saEnd -/
abbrev mvMat (M:FMS.{0} K) := M.toSMS.saEnd
/-- 用y.step (a-c)控制sub3 -/
def LocSm2 (φ:mvMat M) (x y:M.F) (c:ℝ):Prop := ∀ a, (x.step a).sub3 φ ≤ y.step (a-c)
/-- 由u和toFun构造sgSub -/
def sgSub:(mvMat M)ˣ →* sg17 (M.Sub Unit) where
  toFun u := ⟨{ toFun := SMS.Sub.sub3 u.1, invFun := SMS.Sub.sub3 u⁻¹.1
                left_inv := SMS.Sub.aE30 u, right_inv := SMS.Sub.aE40 u
                map_rel_iff' := fun {a b} => ⟨fun h => (SMS.Sub.aE30 u a).ge.trans
                  ((SMS.Sub.monotoneLLe u⁻¹.1 h).trans (SMS.Sub.aE30 u b).le), SMS.Sub.monotoneLLe _⟩ },
    appEnd u⟩
  map_one' := Subtype.ext (OrderIso.ext (funext SMS.Sub.aId4))
  map_mul' u v := Subtype.ext (OrderIso.ext (funext (SMS.Sub.mul15 u.1 v.1)))
/-- 按定义，把阶梯值化为sub3 -/
theorem sgEqStep (u:(mvMat M)ˣ) (x:M.F) (a:ℝ):(sgSub u • x).step a = (x.step a).sub3 u.1 := rfl
section Action
variable {G:Type} [Group G] (b:FMS.AppD G M)
/-- 用逆作用还原S -/
theorem appEqS4 (g:G) (S:M.Sub Unit):(b.hom g⁻¹).app Unit ((b.hom g).app Unit S) = S := by
  rw [← b.mul, inv_mul_cancel, b.one]
/-- 由g和toFun构造sgSub2 -/
def sgSub2:G →* sg17 (M.Sub Unit) where
  toFun g := ⟨{ toFun := (b.hom g).app Unit, invFun := (b.hom g⁻¹).app Unit
                left_inv := appEqS4 b g, right_inv := fun S => by rw [← b.mul, mul_inv_cancel, b.one]
                map_rel_iff' := (b.coneStep g).valIffComap }, b.logAbs g Unit⟩
  map_one' := Subtype.ext (OrderIso.ext (funext (b.one Unit)))
  map_mul' g h := Subtype.ext (OrderIso.ext (funext (b.mul g h Unit)))
end Action
/-- 取appIdSub为Φ.app29.choose -/
def appIdSub (Φ:M.toSMS.Hom M'.toSMS):mvMat M →ₐ[K] mvMat M' := Φ.app29.choose
/-- 把Φ.app化为sub3 -/
theorem app20 (Φ:M.toSMS.Hom M'.toSMS) (φ:mvMat M) (S:M.Sub Unit) :
    Φ.app Unit (S.sub3 φ) = (Φ.app Unit S).sub3 (appIdSub Φ φ) := Φ.app29.choose_spec.2.1 φ Unit S
/-- 取值为FMS.mapF Φ (h Unit) x -/
abbrev isHomA {Φ:M.toSMS.Hom M'.toSMS} (h:FMS.SubAppH Φ) (x:M.F):M'.F := FMS.mapF Φ (h Unit) x
/-- 按定义，把阶梯值化为Φ.app -/
theorem isHomEqApp {Φ:M.toSMS.Hom M'.toSMS} (h:FMS.SubAppH Φ) (x:M.F) (a:ℝ) :
    (isHomA h x).step a = Φ.app Unit (x.step a) := rfl
/-- 证明isHomA与数乘相容 -/
theorem isHomEqSgSub {Φ:M.toSMS.Hom M'.toSMS} (h:FMS.SubAppH Φ) (u:(mvMat M)ˣ) (x:M.F) :
    isHomA h (sgSub u • x) = sgSub (Units.map (appIdSub Φ).toMonoidHom u) • isHomA h x :=
  L2F.ext (funext fun a => app20 Φ u.1 (x.step a))
/-- 用SuccH x y c刻画SuccH -/
theorem isHomIff {Φ:M.toSMS.Hom M'.toSMS} (h:FMS.SubAppH Φ) {x y:M.F} {c:ℝ} :
    SuccH (isHomA h x) (isHomA h y) c ↔ SuccH x y c :=
  and_congr (forall_congr' fun _ => h.valIffComap) (forall_congr' fun _ => h.valIffComap)
/-- 用LocSm2 φ x y c刻画LocSm2 -/
theorem isHomIff3 {Φ:M.toSMS.Hom M'.toSMS} (h:FMS.SubAppH Φ) {φ:mvMat M} {x y:M.F} {c:ℝ} :
    LocSm2 (appIdSub Φ φ) (isHomA h x) (isHomA h y) c ↔ LocSm2 φ x y c :=
  forall_congr' fun a => by rw [isHomEqApp, isHomEqApp, ← app20, h.valIffComap]
/-- 核对sgSub2 b g*sgSub u与积相等 -/
theorem sgSubE {G:Type} [Group G] (b:FMS.AppD G M) (g:G) (u:(mvMat M)ˣ) :
    sgSub2 b g*sgSub u = sgSub (Units.map (appIdSub (b.hom g)).toMonoidHom u)*sgSub2 b g :=
  Subtype.ext (OrderIso.ext (funext (app20 (b.hom g) u.1)))
namespace LocSm2
variable {φ ψ:mvMat M} {x y z x' y':M.F} {c c':ℝ}
/-- 推出LocSm2 φ x y c' -/
theorem mono (h:LocSm2 φ x y c) (hc:c ≤ c'):LocSm2 φ x y c' := fun a => (h a).trans (y.anti (sub_le_sub_left hc a))
/-- 改写得LocSm2 φ x x 0 -/
theorem subZeroSubmSys (h: ∀ a, Stab φ (x.step a)):LocSm2 φ x x 0 := fun a => by
  rw [sub_zero]
  exact h a
/-- 改写得LocSm2 (φ*ψ) x z (c+c') -/
theorem mul (h:LocSm2 φ y z c) (h':LocSm2 ψ x y c'):LocSm2 (φ*ψ) x z (c+c') := fun a => by
  rw [SMS.Sub.mul15, add_comm, ← sub_sub]
  exact (SMS.Sub.monotoneLLe φ (h' a)).trans (h _)
/-- 稳定子中有LocSm2 0 x y c -/
theorem aevalIff:LocSm2 0 x y c := fun _ => (SMS.Sub.botE _).trans_le bot_le
/-- 推出LocSm2 (φ+ψ) x y c -/
theorem add (h:LocSm2 φ x y c) (h':LocSm2 ψ x y c):LocSm2 (φ+ψ) x y c :=
  fun a => (SMS.Sub.addBd11 φ ψ _).trans (sup_le (h a) (h' a))
/-- 推出LocSm2 (a•φ) x y c -/
theorem smul (a:K) (h:LocSm2 φ x y c):LocSm2 (a • φ) x y c :=
  fun t => (SMS.Sub.smulMemLe a φ _).trans (h t)
/-- 验证APF.RMA.box满足LocSm2 -/
theorem box (h:LocSm2 φ x y c) (h':LocSm2 φ x' y' c'):LocSm2 φ (APF.RMA.box x x') (APF.RMA.box y y') (c+c') :=
  stepBd50 (L := M.Sub Unit) (fun _ _ => SMS.Sub.monotoneLLe φ) (FMS.subE11 φ) h h'
/-- 改写得LocSm2 φ x z (c+c') -/
theorem addSubSub (h:LocSm2 φ y z c) (h':SuccH x y c'):LocSm2 φ x z (c+c') := fun a => by
  rw [add_comm, ← sub_sub]
  exact (SMS.Sub.monotoneLLe φ (h'.1 a)).trans (h _)
/-- 改写得LocSm2 φ x z (c+c') -/
theorem subSgSub (h:LocSm2 φ x y c) (h':SuccH y z c'):LocSm2 φ x z (c+c') := fun a => by
  rw [← sub_sub]
  exact (h a).trans (h'.1 _)
/-- 改写证LocSm2的等价判据 -/
theorem valEqOne118 (u:(mvMat M)ˣ):LocSm2 φ (sgSub u • x) y c ↔ LocSm2 (φ*u.1) x y c :=
  forall_congr' fun a => by rw [sgEqStep, SMS.Sub.mul15]
/-- 改写证LocSm2的等价判据 -/
theorem sgIffMul (u:(mvMat M)ˣ):LocSm2 φ x (sgSub u • y) c ↔ LocSm2 (u⁻¹.1*φ) x y c :=
  forall_congr' fun a => by
    rw [SMS.Sub.mul15]
    exact (sgSub u).1.symm_apply_le.symm
/-- 改写传递LocSm2条件 -/
theorem conj (h:LocSm2 φ x y c) {u:(mvMat M)ˣ} (hu:Commute φ u.1) :
    LocSm2 φ (sgSub u • x) (sgSub u • y) c := by
  rwa [valEqOne118, sgIffMul, hu.eq, Units.inv_mul_cancel_left]
/-- 改写得LocSm2 φ x y c -/
theorem equivEqZero {z':M.F} (hz:L2F.IsOpp z z') (hx:L2F.stepCan z z' x) (hy:L2F.stepCan z z' y)
    (hφ: ∀ a, Stab φ (z'.step a)) (h:LocSm2 φ (APF.RMA.box x z) (APF.RMA.box y z) c):LocSm2 φ x y c := by
  have sum := h.box (subZeroSubmSys hφ)
  rwa [hz.xId4 hx, hz.xId4 hy, add_zero] at sum
end LocSm2
/-- 按定义证SuccH的等价判据 -/
theorem sgSubIff {u:(mvMat M)ˣ} {x y:M.F} {c:ℝ} :
    SuccH (sgSub u • x) y c ↔ LocSm2 u.1 x y c ∧ LocSm2 u⁻¹.1 y x c :=
  and_congr Iff.rfl (forall_congr' fun _ => (sgSub u).1.symm_apply_le.symm)
end APF.PPM
end
end

/- P.M62154 -/
section
open Filter Topology
noncomputable section
namespace APF.PPM.IciIio
open APF.ResGeo
variable {K:Type} [Field K] {M:FMS.{0} K}
section General
variable {e f g:mvMat M} {A B:M.Sub Unit}
/-- 逐点得A.sub3 e=A -/
theorem aE91 (he:e*e = e) (h:A ≤ intgGtNorm e):A.sub3 e = A := by
  have fix: ∀ x ∈ A.1, (fun i => e.1 (x i)) = x := fun x hx =>
    funext ((SMS.Sub.subIff15 he).1 (h hx))
  exact le_antisymm (SMS.Sub.iffSub2.2 fun x hx => (fix x hx).symm ▸ hx) fun x hx => ⟨x, hx, fix x hx⟩
/-- 用A.sub3 f=⊥刻画A -/
theorem evalIffRH:A ≤ SMS.Sub.sub18 f ⊥ ↔ A.sub3 f = ⊥ := by
  rw [← le_bot_iff]
  exact ((SMS.Sub.galConnectionSub f) A ⊥).symm
/-- 用RLat.rel A B控制RLat.rel -/
theorem relLeCard (f:mvMat M) (A B:M.Sub Unit) :
    RLat.rel (L := M.Sub Unit) (A.sub3 f) (B.sub3 f) ≤ RLat.rel A B := by
  rw [RLat.relEqSub2, RLat.relEqSub2, ← SMS.Sub.lSupEq]
  exact FMS.infLeInfRightSub f le_sup_right
/-- 改写比较RLat.rkDist的取值 -/
theorem subLeCard (f:mvMat M) (A B:M.Sub Unit) :
    RLat.rkDist (L := M.Sub Unit) (A.sub3 f) (B.sub3 f) ≤ RLat.rkDist A B := by
  rw [RLat.rel2, RLat.rel2]
  exact add_le_add (relLeCard f A B) (relLeCard f B A)
/-- 推出RLat.rel A B≤RLat.rkDist A B -/
theorem relBd10 (A B:M.Sub Unit):RLat.rel A B ≤ RLat.rkDist A B := by
  rw [RLat.rel2]
  exact le_add_of_nonneg_right (RLat.relNonneg B A)
/-- 用RLat.rel A B控制秩 -/
theorem relKer (h:B.sub3 g = ⊥) (A:M.Sub Unit):FMS.rank (M := M) (A.sub3 g) ≤ RLat.rel A B := by
  have ker := FMS.powSucc (inf_le_inf_left A (evalIffRH.2 h))
  rw [RLat.rel, FMS.subCardEq, FMS.subCardEq]
  linarith [FMS.sub6 g A]
/-- 用和控制FMS.rkLeMinpoly -/
theorem subLeRel2 (he:e*e = e) (f:mvMat M) :
    FMS.rkLeMinpoly (f-e) ≤ RLat.rel (intgGtNorm f) (intgGtNorm e)+RLat.rel (intgGtNorm (1-f)) (intgGtNorm (1-e)) := by
  have heAux:IsIdempotentElem e := he
  have split:f-e = (1-e)*f + -(e*(1-f)) := by rw [sub_mul,mul_sub,one_mul,mul_one]; abel
  rw [split]
  refine (FMS.addLeS _ _).trans (add_le_add ?_ ?_)
  · rw [← stabEq, mul48]
    exact relKer (by rw [← mul48, heAux.one_sub_mul_self, botIff]) _
  · rw [FMS.subBdSubmSysEq, ← stabEq, mul48]
    exact relKer (by rw [← mul48, heAux.mul_one_sub_self, botIff]) _
/-- 用和控制FMS.rkLeMinpoly -/
theorem leadBd2 (f g h:mvMat M):FMS.rkLeMinpoly (f-h) ≤ FMS.rkLeMinpoly (f-g)+FMS.rkLeMinpoly (g-h) := by
  simpa only [sub_add_sub_cancel] using FMS.addLeS (f-g) (g-h)
/-- f-g换成g-f不改变rkLeMinpoly -/
theorem sub74 (f g:mvMat M):FMS.rkLeMinpoly (f-g) = FMS.rkLeMinpoly (g-f) := by rw [← neg_sub, FMS.subBdSubmSysEq]
/-- 比较rkLeMinpoly在c•f和f处 -/
theorem smsSubLe5 (c:K) (f:mvMat M):FMS.rkLeMinpoly (c • f) ≤ FMS.rkLeMinpoly f :=
  FMS.powSucc (SMS.Sub.smulMemLe c f ⊤)
end General
variable (G:SASupp2 M) {φ ψ:mvMat M} {S T:M.Sub Unit}
/-- 选取满足条件的stab16 -/
def stab16 (φ:mvMat M):mvMat M := (G.exSpanUniv fun i => G.π i*φ).choose
/-- 核对积与G.π i*φ*G.π i相等 -/
theorem stabEqMul (φ:mvMat M) (i:ℤ):stab16 G φ*G.π i = G.π i*φ*G.π i :=
  (G.exSpanUniv fun i => G.π i*φ).choose_spec i
/-- 改写得stab16 G 1=1 -/
theorem one63:stab16 G 1 = 1 := G.fEqG fun i => by rw [stabEqMul, mul_one, G.idem, one_mul]
/-- 化简得stab16 G 0=0 -/
theorem stabEqZero:stab16 G 0 = 0 := G.fEqG fun i => by simp [stabEqMul]
/-- 证明stab16保持加法 -/
theorem add198 (φ ψ:mvMat M):stab16 G (φ+ψ) = stab16 G φ+stab16 G ψ := G.fEqG fun i => by
  simp only [stabEqMul, add_mul, mul_add]
/-- 证明stab16保持减法 -/
theorem subE81 (φ ψ:mvMat M):stab16 G (φ-ψ) = stab16 G φ-stab16 G ψ := G.fEqG fun i => by
  simp only [stabEqMul, sub_mul, mul_sub]
/-- 证明stab16与数乘相容 -/
theorem smulCommEq (c:K) (φ:mvMat M):stab16 G (c • φ) = c • stab16 G φ := G.fEqG fun i => by
  simp only [stabEqMul, smul_mul_assoc, mul_smul_comm]
/-- 分类证积为零 -/
theorem iciEqZero (i:ℤ):G.π i*G.degMinpoly (Set.Ici (i+1)) = 0 := G.fEqG fun j => by
  rw [mul_assoc, G.mul88, zero_mul]
  split_ifs with h
  exacts [G.suppE i j (by simp only [Set.mem_Ici] at h; omega), mul_zero _]
variable {G} in
/-- 由mulIff推得ici10 -/
theorem ici10 {i:ℤ} (h:Stab φ (G.oneLeRk i)) :
    G.degMinpoly (Set.Ici i)*(φ*G.degMinpoly (Set.Ici i)) = φ*G.degMinpoly (Set.Ici i) := by
  rw [← mulIff (G.mul67 _), mul48, ← G.iciE]
  exact h
variable {G} in
/-- 改写证π保持乘法 -/
theorem iciEqMul (h: ∀ i, Stab φ (G.oneLeRk i)) (i:ℤ):G.π i*φ*G.degMinpoly (Set.Ici i) = G.π i*φ*G.π i := by
  have zero:G.π i*φ*G.degMinpoly (Set.Ici (i+1)) = 0 := by
    rw [mul_assoc, ← ici10 (h (i+1)), ← mul_assoc, iciEqZero, zero_mul]
  rw [← sub_zero (G.π i*φ*G.degMinpoly (Set.Ici i)), ← zero, ← mul_sub, G.ici2]
variable {G} in
/-- 证明stab16保持乘法 -/
theorem mul320 (h: ∀ i, Stab φ (G.oneLeRk i)) (h': ∀ i, Stab ψ (G.oneLeRk i)) :
    stab16 G (φ*ψ) = stab16 G φ*stab16 G ψ := G.fEqG fun i => by
  have up:G.degMinpoly (Set.Ici i)*(ψ*G.π i) = ψ*G.π i := by
    rw [← mulIff (G.mul67 _), mul48, ← G.iciE]
    exact (SMS.Sub.monotoneLLe ψ (G.leSupLeLe le_rfl)).trans (h' i)
  calc stab16 G (φ*ψ)*G.π i = G.π i*φ*(ψ*G.π i) := by simp only [stabEqMul, mul_assoc]
    _ = G.π i*φ*G.π i*(ψ*G.π i) := by rw [← iciEqMul       h, mul_assoc _ (G.degMinpoly _), up]
    _ = stab16 G φ*stab16 G ψ*G.π i := by rw [mul_assoc (stab16 G φ), stabEqMul, ← stabEqMul]; simp only [mul_assoc]
/-- 取稳定子中的sub3 -/
def iteratedPreimage (S:M.Sub Unit) (i:ℤ):M.Sub Unit := (S ⊓ G.oneLeRk i).sub3 (G.π i)
/-- 用上确界定义sub117 -/
def sub117 (S:M.Sub Unit):M.Sub Unit := ⨆ i, iteratedPreimage G S i
/-- 比较sub117在S和T处 -/
theorem iSupMonoSubmSysLe3 (h:S ≤ T):sub117 G S ≤ sub117 G T :=
  iSup_mono fun _ => SMS.Sub.monotoneLLe _ (inf_le_inf_right _ h)
/-- 用intgGtNorm控制iteratedPreimage -/
theorem iteratedBd3 (S:M.Sub Unit) (i:ℤ):iteratedPreimage G S i ≤ intgGtNorm (G.π i) := smsSubLe _ _
/-- 将oneLeRk的底元值化为oneLeRk -/
theorem smsEqAdd (i:ℤ):G.oneLeRk i ⊓ SMS.Sub.sub18 (G.π i) ⊥ = G.oneLeRk (i+1) := by
  refine le_antisymm ?_ (le_inf (G.antitone7 (by omega)) (evalIffRH.2 ?_))
  · set A := G.oneLeRk i ⊓ SMS.Sub.sub18 (G.π i) ⊥
    have fix:A.sub3 (G.degMinpoly (Set.Ici i)) = A := aE91 (G.mul67 _) (inf_le_left.trans (G.iciE i).le)
    rw [← fix, eq_add_of_sub_eq (G.ici2 i), G.iciE (i+1)]
    refine (SMS.Sub.addBd11 _ _ A).trans (sup_le ?_ (smsSubLe _ _))
    exact (evalIffRH.1 inf_le_right).trans_le bot_le
  · rw [G.iciE, ← mul48, iciEqZero, botIff]
/-- 将FMS.rank化为差 -/
theorem iteratedEqAdd (S:M.Sub Unit) (i:ℤ) :
    FMS.rank (iteratedPreimage G S i) = FMS.rank (S ⊓ G.oneLeRk i)-FMS.rank (S ⊓ G.oneLeRk (i+1)) := by
  rw [FMS.sub6 (G.π i) (S ⊓ G.oneLeRk i), inf_assoc, smsEqAdd, add_sub_cancel_right, iteratedPreimage]
/-- 对b归纳，将FMS.rank化为差 -/
theorem icoEqSub (S:M.Sub Unit) {a b:ℤ} (h:a ≤ b) :
    FMS.rank (⨆ i ∈ Set.Ico a b, iteratedPreimage G S i) = FMS.rank (S ⊓ G.oneLeRk a)-FMS.rank (S ⊓ G.oneLeRk b) := by
  induction b, h using Int.leInduction with
  | base => simp [FMS.rank_bot]
  | succ b hb ih =>
    have ins:Set.Ico a (b+1) = insert b (Set.Ico a b) := by
      ext i
      simp only [Set.mem_Ico, Set.mem_insert_iff]
      omega
    have disjointSpan:iteratedPreimage G S b ⊓ ⨆ i ∈ Set.Ico a b, iteratedPreimage G S i = ⊥ :=
      ((G.isComplMap b).disjoint.mono ((iteratedBd3 G S b).trans (G.leSupLeLe le_rfl))
        (iSup₂_le fun i hi => (iteratedBd3 G S i).trans (G.leSupLeLe2 hi.2))).eq_bot
    have add := FMS.rankinf (iteratedPreimage G S b) (⨆ i ∈ Set.Ico a b, iteratedPreimage G S i)
    rw [disjointSpan, FMS.rank_bot, add_zero, ih, iteratedEqAdd] at add
    rw [ins, iSup_insert, add]
    ring
/-- 核对sub117对秩的影响 -/
theorem monoMonotoneEq (S:M.Sub Unit):FMS.rank (sub117 G S) = FMS.rank S := by
  have mono:Monotone fun n:ℕ => ⨆ i ∈ Set.Ico (-n:ℤ) n, iteratedPreimage G S i := fun m n h =>
    biSup_mono fun i hi => ⟨by have := hi.1; omega, by have := hi.2; omega⟩
  have all: ⨆ n:ℕ, ⨆ i ∈ Set.Ico (-n:ℤ) n, iteratedPreimage G S i = sub117 G S :=
    le_antisymm (iSup_le fun _ => iSup₂_le fun i _ => le_iSup _ i) (iSup_le fun i =>
      le_iSup_of_le (i.natAbs+1) (le_iSup₂_of_le i ⟨by omega, by omega⟩ le_rfl))
  have lim := CRL.tendstoGtTop7 mono
  rw [all] at lim
  have anti:Antitone fun i => S ⊓ G.oneLeRk i := fun _ _ h => inf_le_inf_left S (G.antitone7 h)
  have low:Tendsto (fun n:ℕ => val (S ⊓ G.oneLeRk (-n))) atTop (𝓝 (val S)) := by
    have mono':Monotone fun n:ℕ => G.oneLeRk (-n) := fun _ _ h => G.antitone7 (by omega)
    have top: ⨆ n:ℕ, G.oneLeRk (-n) = ⊤ := top_le_iff.1 (G.top18.ge.trans (iSup_le fun i =>
      le_iSup_of_le i.natAbs (G.antitone7 (by omega))))
    have := CRL.tendstoGtTop7 (a := fun n:ℕ => S ⊓ G.oneLeRk (-n)) fun _ _ h => anti (by omega)
    rwa [← CRL.infLeInfLeftBdEq mono'.directed_le, top, inf_top_eq] at this
  have high:Tendsto (fun n:ℕ => val (S ⊓ G.oneLeRk n)) atTop (𝓝 0) := by
    have := CRL.tendstoGtTop6 anti
    rw [← inf_iInf, G.bot15, inf_bot_eq, CRL.val_bot] at this
    exact this.comp tendsto_natCast_atTop_atTop
  refine tendsto_nhds_unique lim ?_
  simpa only [sub_zero, FMS.subCardEq, ← icoEqSub G S (neg_le_self (Int.natCast_nonneg _))] using low.sub high
variable {G} in
/-- 稳定子中有sub117 G S=S -/
theorem sE36 (h: ∀ i, Stab (G.π i) S):sub117 G S = S :=
  FMS.aEqB4 (iSup_le fun i => (SMS.Sub.monotoneLLe _ inf_le_left).trans (h i)) (monoMonotoneEq G S).ge
/-- 稳定子中有sub117 G⊤=⊤ -/
theorem top80:sub117 G ⊤ = ⊤ := sE36 fun _ => le_top
variable {G} in
/-- 用sub117控制sub3 -/
theorem subSupMonoLe (h: ∀ i, Stab φ (G.oneLeRk i)) (S:M.Sub Unit) :
    (sub117 G S).sub3 (stab16 G φ) ≤ sub117 G (S.sub3 φ) := by
  rw [sub117, FMS.subE11]
  refine iSup_mono fun i => ?_
  have fix:(S ⊓ G.oneLeRk i).sub3 (G.degMinpoly (Set.Ici i)) = S ⊓ G.oneLeRk i :=
    aE91 (G.mul67 _) (inf_le_right.trans (G.iciE i).le)
  rw [iteratedPreimage, ← SMS.Sub.mul15, stabEqMul, ← iciEqMul h, SMS.Sub.mul15, fix, SMS.Sub.mul15]
  exact SMS.Sub.monotoneLLe _ (le_inf (SMS.Sub.monotoneLLe φ inf_le_left)
    ((SMS.Sub.monotoneLLe φ inf_le_right).trans (h i)))
variable {G} in
/-- 用sub117控制intgGtNorm -/
theorem topLe (h: ∀ i, Stab φ (G.oneLeRk i)):intgGtNorm (stab16 G φ) ≤ sub117 G (intgGtNorm φ) := by
  simpa only [top80, intgGtNorm] using subSupMonoLe h ⊤
variable {G} in
/-- 比较rkLeMinpoly第1参数的影响 -/
theorem transEqLe (h: ∀ i, Stab φ (G.oneLeRk i)):FMS.rkLeMinpoly (stab16 G φ) ≤ FMS.rkLeMinpoly φ :=
  (FMS.powSucc (topLe h)).trans_eq (monoMonotoneEq G _)
variable {G} in
/-- 把sub3化为sub117 -/
theorem mulUnitsEq {u:(mvMat M)ˣ} (h: ∀ i, Stab u.1 (G.oneLeRk i)) (h': ∀ i, Stab u⁻¹.1 (G.oneLeRk i))
    (S:M.Sub Unit):(sub117 G S).sub3 (stab16 G u.1) = sub117 G (S.sub3 u.1) := by
  let v:(mvMat M)ˣ := ⟨stab16 G u.1, stab16 G u⁻¹.1, by rw [← mul320 h h', Units.mul_inv, one63],
    by rw [← mul320 h' h, Units.inv_mul, one63]⟩
  refine FMS.aEqB4 (subSupMonoLe h S) ?_
  rw [monoMonotoneEq, appEnd u, ← monoMonotoneEq G S]
  exact (appEnd v _).ge
end APF.PPM.IciIio
end
end

/- P.M14511 -/
section
open MeasureTheory Filter Topology
open scoped BigOperators
noncomputable section
namespace APF.PPM.IEqLtSum
open APF.ResGeo
section PlaceSumIdentityCondition
variable {X β:Type} [MeasurableSpace X] {f:X → β}
omit [MeasurableSpace X] in
/-- 把f ⁻¹' T化为并集 -/
theorem range100 (f:X → β) (T:Set β) :
    f ⁻¹' T = ⋃ k: ↥(T ∩ Set.range f), f ⁻¹' {k.1} := by
  ext x
  simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_singleton_iff]
  exact ⟨fun h => ⟨⟨f x, h, x, rfl⟩, rfl⟩, fun ⟨k, e⟩ => e ▸ k.2.1⟩
/-- 改写得MeasurableSet (f ⁻¹' T) -/
theorem msSet9 (hm: ∀ k, MeasurableSet (f ⁻¹' {k})) (hc:(Set.range f).Countable) (T:Set β) :
    MeasurableSet (f ⁻¹' T) := by
  have := (hc.mono (Set.inter_subset_right (s := T))).to_subtype
  rw [range100]
  exact .iUnion fun k => hm k
/-- 改写证函数可求和 -/
theorem summGtReal (ν:Measure X) [IsFiniteMeasure ν] (hm: ∀ k, MeasurableSet (f ⁻¹' {k})) :
    Summable fun k => ν.real (f ⁻¹' {k}) :=
  summable_of_sum_le (c := ν.real Set.univ) (fun _ => measureReal_nonneg) fun s => by
    rw [sum_measureReal_preimage_singleton s fun k _ => hm k]
    exact measureReal_mono (Set.subset_univ _)
variable {L:Type*} [CRL L] (C:MsSpaceCell X L)
/-- 比较cell在E和F处 -/
theorem cellBd3 {E F:Set X} (hE:MeasurableSet E) (hF:MeasurableSet F) (h:E ⊆ F) :
    C.cell E ≤ C.cell F := C.cellBd hE hF h.eventuallySubset
/-- 分情形，把C.cell化为上确界 -/
theorem cell12 {J:Type} [Countable J] {E:J → Set X} (hE: ∀ j, MeasurableSet (E j)) :
    C.cell (⋃ j, E j) = ⨆ j, C.cell (E j) := by
  rcases isEmpty_or_nonempty J with _ | _
  · rw [Set.iUnion_of_empty, iSup_of_empty, C.cellEqBot]
  · obtain ⟨g, hg⟩ := exists_surjective_nat J
    rw [← hg.iUnion_comp, ← hg.iSup_comp]
    exact C.cell2 fun n => hE (g n)
/-- 把C.cell化为上确界 -/
theorem cellE4 (hm: ∀ k, MeasurableSet (f ⁻¹' {k})) (hc:(Set.range f).Countable) (T:Set β) :
    C.cell (f ⁻¹' T) = ⨆ k ∈ T, C.cell (f ⁻¹' {k}) := by
  have := (hc.mono (Set.inter_subset_right (s := T))).to_subtype
  refine le_antisymm ?_ (iSup₂_le fun k hk => cellBd3 C (hm k) (msSet9 hm hc T)
    (Set.preimage_mono (Set.singleton_subset_iff.2 hk)))
  rw [range100, cell12 C fun k => hm _]
  exact iSup_le fun k => le_iSup₂_of_le k.1 k.2.1 le_rfl
/-- 化简证上确界为顶元 -/
theorem cellEqTop (hm: ∀ k, MeasurableSet (f ⁻¹' {k})) (hc:(Set.range f).Countable) :
    ⨆ k, C.cell (f ⁻¹' {k}) = ⊤ := by
  simpa [C.hCellEqTop] using (cellE4 C hm hc Set.univ).symm
/-- 由单调性证极限为零 -/
theorem tendstoGtCell (hm: ∀ k, MeasurableSet (f ⁻¹' {k})) (hc:(Set.range f).Countable) :
    Tendsto (fun s:Finset β => val (C.cell (f ⁻¹' (s:Set β))ᶜ)) atTop (𝓝 0) := by
  classical
  have measGt := msSet9 hm hc
  have mono:Monotone fun s:Finset β => C.cell (f ⁻¹' (s:Set β)) := fun s t h =>
    cellBd3 C (measGt _) (measGt _) (Set.preimage_mono h)
  have top: ⨆ s:Finset β, C.cell (f ⁻¹' (s:Set β)) = C.cell Set.univ := by
    rw [C.hCellEqTop, ← top_le_iff, ← cellEqTop C hm hc]
    exact iSup_le fun k => le_iSup_of_le {k} (by rw [Finset.coe_singleton])
  have lim := (CRL.tendstoGtTop7 mono).const_sub (C.ν.real Set.univ)
  rw [top, C.hCellEqReal _ .univ, sub_self] at lim
  exact lim.congr fun s => by rw [C.hCellEqReal _ (measGt _), C.hCellEqReal _ (measGt _).compl, measureReal_compl (measGt _)]
end PlaceSumIdentityCondition
/-- 对E归纳得P E -/
theorem genSpace {P:Set ℝ → Prop} (Ici: ∀ a, P (Set.Ici a)) (Iic: ∀ a, P (Set.Iic a))
    (empty:P ∅) (univ:P Set.univ)
    (iUnion: ∀ E:ℕ → Set ℝ, (∀ n, MeasurableSet (E n)) → (∀ n, P (E n)) → P (⋃ n, E n))
    (iInter: ∀ E:ℕ → Set ℝ, (∀ n, MeasurableSet (E n)) → (∀ n, P (E n)) → P (⋂ n, E n))
    {E:Set ℝ} (hE:MeasurableSet E):P E := by
  have gen:Real.measurableSpace = .generateFrom (Set.range Set.Ici) :=
    BorelSpace.measurable_eq.trans (borel_eq_generateFrom_Ici ℝ)
  have both: ∀ E, MeasurableSet[.generateFrom (Set.range Set.Ici)] E → P E ∧ P Eᶜ := fun E hE => by
    induction E, hE using MeasurableSpace.generateFrom_induction with
    | hC E mem _ =>
      obtain ⟨a, rfl⟩ := mem
      obtain ⟨u, -, lt, lim⟩ := exists_seq_strictMono_tendsto a
      refine ⟨Ici a, ?_⟩
      rw [Set.compl_Ici, ← iUnion_Iic_eq_Iio_of_lt_of_tendsto lt lim]
      exact iUnion _ (fun _ => measurableSet_Iic) fun n => Iic _
    | empty => exact ⟨empty, Set.compl_empty ▸ univ⟩
    | compl E _ h => exact ⟨h.2, (compl_compl E).symm ▸ h.1⟩
    | iUnion E hE h =>
      have measGt: ∀ n, MeasurableSet (E n) := fun n => gen.ge _ (hE n)
      refine ⟨iUnion E measGt fun n => (h n).1, ?_⟩
      rw [Set.compl_iUnion]
      exact iInter _ (fun n => (measGt n).compl) fun n => (h n).2
  exact (both E (gen.le _ hE)).1
section Line
variable {L:Type*} [CRL L]
/-- 改写得C.cell E=C'.cell E -/
theorem cell6 {C C':MsSpaceCell ℝ L} (Ici: ∀ a, C.cell (Set.Ici a) = C'.cell (Set.Ici a))
    (Iic: ∀ a, C.cell (Set.Iic a) = C'.cell (Set.Iic a)) {E:Set ℝ} (hE:MeasurableSet E) :
    C.cell E = C'.cell E :=
  genSpace (P := fun E => C.cell E = C'.cell E) Ici Iic (by rw [C.cellEqBot, C'.cellEqBot])
    (by rw [C.hCellEqTop, C'.hCellEqTop])
    (fun E hE h => by rw [C.cell2 hE, C'.cell2 hE, iSup_congr h])
    (fun E hE h => by rw [C.cellE hE, C'.cellE hE, iInf_congr h]) hE
/-- 把C.cell化为上确界 -/
theorem cell5 (C:MsSpaceCell ℝ L) (a:ℝ):C.cell (Set.Iio a) = ⨆ b > -a, C.cell (Set.Iic (-b)) := by
  refine le_antisymm ?_ (iSup₂_le fun b hb => cellBd3 C measurableSet_Iic measurableSet_Iio
    (Set.Iic_subset_Iio.2 (neg_lt.1 hb)))
  obtain ⟨u, -, lt, lim⟩ := exists_seq_strictMono_tendsto a
  rw [← iUnion_Iic_eq_Iio_of_lt_of_tendsto lt lim, C.cell2 fun _ => measurableSet_Iic]
  exact iSup_le fun n => le_iSup₂_of_le (-u n) (neg_lt_neg (lt n)) (by rw [neg_neg])
end Line
variable {K:Type} [Field K] {M:FMS.{0} K} {e φ:M.toSMS.saEnd}
/-- a•φ换成φ不改变intgGtNorm -/
theorem leAntisymmSubmSysEq {a:K} (ha:a ≠ 0) (φ:M.toSMS.saEnd):intgGtNorm (a • φ) = intgGtNorm φ :=
  le_antisymm (SMS.Sub.smulMemLe a φ ⊤)
    ((congrArg intgGtNorm (inv_smul_smul₀ ha φ)).ge.trans (SMS.Sub.smulMemLe a⁻¹ (a • φ) ⊤))
/-- 改写得u=v -/
theorem uEqV3 {J:Type} {π:J → M.toSMS.saEnd} (top: ⨆ j, intgGtNorm (π j) = ⊤) {u v:M.toSMS.saEnd}
    (h: ∀ j, u*π j = v*π j):u = v := by
  rw [← sub_eq_zero, ← botIff, intgGtNorm, ← top, FMS.subE11]
  exact iSup_eq_bot.2 fun j => by rw [← mul48, sub_mul, h, sub_self, botIff]
/-- 改写得S.sub3 φ≤T -/
theorem tBd5 {S T:M.Sub Unit} {α:Type*} {l:Filter α} [l.NeBot] {ψ:α → M.toSMS.saEnd}
    (lim:Tendsto (fun n => FMS.rkLeMinpoly (φ-ψ n)) l (𝓝 0)) (h: ∀ n, S.sub3 (ψ n) ≤ T):S.sub3 φ ≤ T := by
  refine FMS.aLeB4 (T := fun n => intgGtNorm (φ-ψ n)) lim (.of_forall fun n => ?_)
  conv_lhs => rw [← add_sub_cancel (ψ n) φ]
  exact (SMS.Sub.addBd11 _ _ S).trans (sup_le_sup (h n) (smsSubLe _ S))
/-- 改写得Commute e φ -/
theorem commute8 (he:e*e = e) (h₁:Stab φ (intgGtNorm e)) (h₂:Stab φ (intgGtNorm (1-e))):Commute e φ := by
  have image:e*(φ*e) = φ*e := (mulIff he).1 ((mul48 φ e).trans_le h₁)
  have kernel:(1-e)*(φ*(1-e)) = φ*(1-e) :=
    (mulIff (IsIdempotentElem.one_sub he)).1 ((mul48 φ _).trans_le h₂)
  rw [sub_mul, one_mul, sub_eq_self, mul_sub, mul_one, mul_sub, image, sub_eq_zero] at kernel
  exact kernel
/-- 改写得Stab φ (intgGtNorm e) -/
theorem stab15 (h:Commute e φ):Stab φ (intgGtNorm e) := by
  rw [Stab, ← mul48, ← h.eq]
  exact mulBd24 e φ
/-- 改写得Stab φ (C.cell E) -/
theorem stabCell (C:MsSpaceCell ℝ (M.Sub Unit)) (Ici: ∀ a, Stab φ (C.cell (Set.Ici a)))
    (Iic: ∀ a, Stab φ (C.cell (Set.Iic a))) {E:Set ℝ} (hE:MeasurableSet E):Stab φ (C.cell E) := by
  refine genSpace (P := fun E => Stab φ (C.cell E)) Ici Iic ?_ ?_ (fun E hE h => ?_) (fun E hE h => ?_) hE
  · rw [C.cellEqBot]
    exact (SMS.Sub.subEqBot5 φ).le
  · rw [C.hCellEqTop]
    exact le_top
  · rw [C.cell2 hE, Stab, FMS.subE11]
    exact iSup_mono h
  · rw [C.cellE hE]
    exact le_iInf fun n => (SMS.Sub.monotoneLLe φ (iInf_le _ n)).trans (h n)
end APF.PPM.IEqLtSum
end
end

/- P.M39365 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.PPM
open RMA APF.ResGeo
variable {K:Type} [Field K] {M M':FMS.{0} K} {X Y:Type} [MeasurableSpace X] [MeasurableSpace Y]
/-- 要求MsCell含measGt及logLeRk -/
structure MsCell {β:Type} (f:X → β):Prop where
  measGt: ∀ k, MeasurableSet (f ⁻¹' {k})
  logLeRk:(Set.range f).Countable
namespace MsCell
variable {β γ δ:Type} {f:X → β} {g:X → γ}
/-- 推出MeasurableSet (f ⁻¹' T) -/
private theorem msSet14 (hf:MsCell f) (T:Set β):MeasurableSet (f ⁻¹' T) :=
  IEqLtSum.msSet9 hf.measGt hf.logLeRk T
/-- 构造MsCell所需见证 -/
theorem const (k:β):MsCell fun _:X => k :=
  ⟨fun j => MeasurableSet.const (k ∈ ({j}:Set β)), (Set.countable_singleton k).mono Set.range_const_subset⟩
/-- 由单调性得MsCell (f∘h) -/
theorem comp (hf:MsCell f) {h:Y → X} (hh:Measurable h):MsCell (f ∘ h) :=
  ⟨fun k => hh (hf.measGt k), hf.logLeRk.mono (Set.range_comp_subset_range h f)⟩
/-- 由单调性传递MsCell条件 -/
theorem map (hf:MsCell f) (φ:β → γ):MsCell fun x => φ (f x) :=
  ⟨fun k => hf.msSet14 (φ ⁻¹' {k}), (hf.logLeRk.image φ).mono (Set.range_comp φ f).le⟩
/-- 由单调性传递MsCell条件 -/
private theorem evalEqZero (hf:MsCell f) (hg:MsCell g):MsCell fun x => (f x, g x) :=
  ⟨fun k => (Set.mk_preimage_prod f g ▸ (hf.measGt k.1).inter (hg.measGt k.2) :
      MeasurableSet ((fun x => (f x, g x)) ⁻¹' {k.1} ×ˢ {k.2})).congr (by rw [Set.singleton_prod_singleton]),
    (hf.logLeRk.prod hg.logLeRk).mono (Set.range_subset_iff.2 fun x =>
      Set.mk_mem_prod (Set.mem_range_self x) (Set.mem_range_self x))⟩
/-- 稳定子中传递MsCell条件 -/
theorem map₂ (hf:MsCell f) (hg:MsCell g) (φ:β → γ → δ):MsCell fun x => φ (f x) (g x) :=
  (hf.evalEqZero hg).map fun k => φ k.1 k.2
/-- 稳定子中有MsCell h -/
theorem coeffFinsupp {h:X → ℤ} (hh:Measurable h):MsCell h :=
  ⟨fun k => hh (measurableSet_singleton k), Set.to_countable _⟩
/-- 用map推出MsCell -/
theorem indicatorA {E:Set X} (hE:MeasurableSet E):MsCell (E.indicator (1:X → K)) := by
  classical
  have prop:MsCell fun x => x ∈ E :=
    ⟨fun k => measurable_mem.2 hE (measurableSet_singleton k), Set.to_countable _⟩
  exact prop.map fun q => if q then (1:K) else 0
end MsCell
section Cell
variable (C:MsSpaceCell X (M.Sub Unit))
/-- 使乘u的积与k•e E相等 -/
private theorem exSpanUniv {e:Set X → mvMat M}
    (inter: ∀ E F, MeasurableSet E → MeasurableSet F → e (E ∩ F) = e E*e F)
    (image: ∀ E, MeasurableSet E → intgGtNorm (e E) = C.cell E) {f:X → K} (hf:MsCell f) :
    ∃ u:mvMat M, ∀ k E, MeasurableSet E → (∀ x ∈ E, f x = k) → u*e E = k • e E := by
  obtain ⟨u, hu⟩ := FMS.tendstoGtTop16 (fun k => k • e (f ⁻¹' {k}))
    ((IEqLtSum.summGtReal C.ν hf.measGt).of_nonneg_of_le (fun _ => FMS.valNonneg36 _) fun k =>
      (FMS.powSucc ((SMS.Sub.smulMemLe k _ ⊤).trans (image _ (hf.measGt k)).le)).trans
        (C.hCellEqReal _ (hf.measGt k)).le)
  refine ⟨u, fun k E hE h => (sub_eq_zero.1 (fEqZero3 hu
    ((eventually_ge_atTop {k}).mono fun s hk => ?_))).symm⟩
  have empty:e ∅ = 0 := botIff.1 ((image _ .empty).trans C.cellEqBot)
  have sum:(∑ j ∈ s, j • e (f ⁻¹' {j}))*e E = k • e E := by
    rw [Finset.sum_mul, Finset.sum_eq_single_of_mem k (Finset.singleton_subset_iff.1 hk) fun j _ hj => ?_,
      smul_mul_assoc, ← inter _ _ (hf.measGt k) hE, Set.inter_eq_right.2 (show E ⊆ f ⁻¹' {k} from h)]
    rw [smul_mul_assoc, ← inter _ _ (hf.measGt j) hE,
      Set.eq_empty_of_forall_notMem (s := (f ⁻¹' {j}) ∩ E) fun x hx => hj (hx.1.symm.trans (h x hx.2)), empty,
      smul_zero]
  rw [← sum, ← sub_mul]
  exact (FMS.mulBd19 _ _).1
/-- 由同余性证使F 1与1相等 -/
theorem valEqZero317: ∃ F:(X → K) → mvMat M, F 1 = 1 ∧
    (∀ f g, MsCell f → MsCell g → F (f*g) = F f*F g ∧ F (f+g) = F f+F g) ∧
    (∀ (a:K) f, MsCell f → F (a • f) = a • F f) ∧
    (∀ f, MsCell f → intgGtNorm (F f) = C.cell {x | f x ≠ 0}) ∧ ∀ f, ¬ MsCell f → F f = 0 := by
  classical
  obtain ⟨e, univ, inter, -, image, -⟩ := FMS.smsLeS C
  choose u hu using fun f (hf:MsCell f) => exSpanUniv C inter image hf
  let F:(X → K) → mvMat M := fun f => if hf:MsCell f then u f hf else 0
  have spec: ∀ {f}, MsCell f → ∀ k E, MeasurableSet E → (∀ x ∈ E, f x = k) → F f*e E = k • e E :=
    fun {f} hf => by simpa only [F, dite_eq_left hf] using hu f hf
  have top: ∀ {β:Type} {q:X → β}, MsCell q → ⨆ k, intgGtNorm (e (q ⁻¹' {k})) = ⊤ := fun hq =>
    (iSup_congr fun k => image _ (hq.measGt k)).trans (IEqLtSum.cellEqTop C hq.measGt hq.logLeRk)
  refine ⟨F, ?_, fun f g hf hg => ?_, fun a f hf => IEqLtSum.uEqV3 (top hf) fun k => ?_, fun f hf => ?_,
    fun f hf => dite_eq_right hf⟩
  · simpa [univ] using spec (f := 1) (.const 1) 1 _ .univ fun _ _ => rfl
  · have measGt := (hf.evalEqZero hg).measGt
    have fst := fun k => spec hf k.1 _ (measGt k) fun _ hx => congrArg Prod.fst hx
    have snd := fun k => spec hg k.2 _ (measGt k) fun _ hx => congrArg Prod.snd hx
    refine ⟨IEqLtSum.uEqV3 (top (hf.evalEqZero hg)) fun k => ?_, IEqLtSum.uEqV3 (top (hf.evalEqZero hg)) fun k => ?_⟩
    · rw [mul_assoc, snd, mul_smul_comm, fst, smul_smul, mul_comm k.2]
      exact spec (hf.map₂ hg (· * ·)) _ _ (measGt k) fun _ hx => congrArg (fun k:K × K => k.1*k.2) hx
    · rw [add_mul, fst, snd, ← add_smul]
      exact spec (hf.map₂ hg (· + ·)) _ _ (measGt k) fun _ hx => congrArg (fun k:K × K => k.1+k.2) hx
  · rw [smul_mul_assoc, spec hf k _ (hf.measGt k) fun _ hx => hx, smul_smul]
    exact spec (hf.map (a * ·)) _ _ (hf.measGt k) fun _ hx => congrArg (a * ·) hx
  · have cells := IEqLtSum.cellE4 C hf.measGt hf.logLeRk {0}ᶜ
    rw [intgGtNorm, ← top hf, FMS.subE11]
    refine (iSup_congr fun k => ?_).trans cells.symm
    rw [← mul48, spec hf k _ (hf.measGt k) fun _ hx => hx]
    by_cases hk:k = 0
    · simp [hk, botIff]
    · rw [IEqLtSum.leAntisymmSubmSysEq hk, iSup_pos (Set.mem_compl_singleton_iff.2 hk), intgGtNorm, image _ (hf.measGt k)]
/-- 选取满足条件的add57 -/
def add57 (f:X → K):mvMat M := (valEqZero317 C).choose f
variable {C} {f g:X → K}
/-- 稳定子中有add57 C 1=1 -/
theorem addEqOne:add57 C 1 = 1 := (valEqZero317 C).choose_spec.1
/-- 证明add57保持乘法 -/
theorem addIdL (hf:MsCell f) (hg:MsCell g):add57 C (f*g) = add57 C f*add57 C g :=
  ((valEqZero317 C).choose_spec.2.1 f g hf hg).1
/-- 证明add57保持加法 -/
theorem add89 (hf:MsCell f) (hg:MsCell g):add57 C (f+g) = add57 C f+add57 C g :=
  ((valEqZero317 C).choose_spec.2.1 f g hf hg).2
/-- 证明add57与数乘相容 -/
theorem cellEq (a:K) (hf:MsCell f):add57 C (a • f) = a • add57 C f := (valEqZero317 C).choose_spec.2.2.1 a f hf
/-- 把intgGtNorm化为C.cell -/
theorem cell8 (hf:MsCell f):intgGtNorm (add57 C f) = C.cell {x | f x ≠ 0} := (valEqZero317 C).choose_spec.2.2.2.1 f hf
/-- 稳定子中有add57 C f=0 -/
private theorem valEqZero616 (hf: ¬ MsCell f):add57 C f = 0 := (valEqZero317 C).choose_spec.2.2.2.2 f hf
/-- 化简求FMS.rkLeMinpoly的值 -/
theorem subEqReal (hf:MsCell f) (hg:MsCell g):FMS.rkLeMinpoly (add57 C f-add57 C g) = C.ν.real {x | f x ≠ g x} := by
  have simp:MsCell (f-g) := hf.map₂ hg (· - ·)
  have sub:add57 C f-add57 C g = add57 C (f-g) := by rw [sub_eq_iff_eq_add, ← add89 simp hg, sub_add_cancel]
  rw [sub, ← stabEq, cell8 simp, ← FMS.subCardEq, C.hCellEqReal {x | (f-g) x ≠ 0} (simp.msSet14 {0}ᶜ)]
  exact congrArg _ (Set.ext fun x => sub_ne_zero)
section cellA8
variable {E E':Set X}
/-- 将积写作add57值 -/
private theorem indicator18 (hE:MeasurableSet E) (hEImpl:MeasurableSet E') :
    add57 C (E.indicator (1:X → K))*add57 C (E'.indicator 1) = add57 C ((E ∩ E').indicator 1) := by
  rw [← addIdL (.indicatorA hE) (.indicatorA hEImpl), Set.inter_indicator_one]
/-- 将积写作add57值 -/
private theorem indicator26 (hE:MeasurableSet E) :
    add57 C (E.indicator (1:X → K))*add57 C (E.indicator 1) = add57 C (E.indicator 1) := by
  rw [indicator18 hE hE, Set.inter_self]
/-- 将差写作add57值 -/
private theorem indicator21 (hE:MeasurableSet E) :
    1-add57 C (E.indicator (1:X → K)) = add57 C (Eᶜ.indicator 1) := by
  rw [sub_eq_iff_eq_add, ← add89 (.indicatorA hE.compl) (.indicatorA hE), Set.indicator_compl_add_self, addEqOne]
/-- 将intgGtNorm值化为C.cell E -/
private theorem cell11 (hE:MeasurableSet E):intgGtNorm (add57 C (E.indicator (1:X → K))) = C.cell E := by
  rw [cell8 (.indicatorA hE)]
  exact congrArg _ (Set.support_indicator.trans (by rw [Function.support_one, Set.inter_univ]))
/-- 逐点，把积化为数乘 -/
private theorem indicator23 (hf:MsCell f) (hE:MeasurableSet E) {k:K} (h: ∀ x ∈ E, f x = k) :
    add57 C f*add57 C (E.indicator 1) = k • add57 C (E.indicator 1) := by
  rw [← addIdL hf (.indicatorA hE), ← cellEq k (.indicatorA hE)]
  refine congrArg _ (funext fun x => ?_)
  by_cases hx:x ∈ E
  · simp [hx, h x hx]
  · simp [hx]
/-- 稳定子中有u=v -/
private theorem uEqV11 {β:Type} {q:X → β} (hq:MsCell q) {u v:mvMat M}
    (h: ∀ k, u*add57 C ((q ⁻¹' {k}).indicator 1) = v*add57 C ((q ⁻¹' {k}).indicator 1)):u = v :=
  IEqLtSum.uEqV3 ((iSup_congr fun k => cell11 (hq.measGt k)).trans (IEqLtSum.cellEqTop C hq.measGt hq.logLeRk)) h
end cellA8
/-- 证明和式的收敛性 -/
private theorem tendstoGtIndicator (hf:MsCell f):Tendsto (fun s:Finset K =>
    FMS.rkLeMinpoly (add57 C f - ∑ k ∈ s, k • add57 C ((f ⁻¹' {k}).indicator 1))) atTop (𝓝 0) := by
  refine squeeze_zero (fun _ => FMS.valNonneg36 _) (fun s => ?_) (IEqLtSum.tendstoGtCell C hf.measGt hf.logLeRk)
  have measGt := (hf.msSet14 (s:Set K)).compl
  have sumSm2:add57 C f - ∑ k ∈ s, k • add57 C ((f ⁻¹' {k}).indicator 1) =
      add57 C f*add57 C ((f ⁻¹' (s:Set K))ᶜ.indicator 1) := uEqV11 hf fun j => by
    have zero:add57 C ((∅ : Set X).indicator (1:X → K)) = 0 := botIff.1 ((cell11 .empty).trans C.cellEqBot)
    have suppE: ∀ k ≠ j, k • add57 C ((f ⁻¹' {k}).indicator 1)*add57 C ((f ⁻¹' {j}).indicator 1) = 0 := fun k hk => by
      rw [smul_mul_assoc, indicator18 (hf.measGt k) (hf.measGt j), ← Set.preimage_inter,
        (Set.disjoint_singleton.2 hk).inter_eq, Set.preimage_empty, zero, smul_zero]
    rw [sub_mul, Finset.sum_mul, mul_assoc, indicator18 measGt (hf.measGt j), ← Set.preimage_compl, ← Set.preimage_inter]
    by_cases hj:j ∈ s
    · rw [Finset.sum_eq_single_of_mem j hj fun k _ => suppE k, smul_mul_assoc, indicator26 (hf.measGt j),
        indicator23 hf (hf.measGt j) fun _ hx => hx, sub_self, Set.inter_singleton_of_notMem (not_not.2 hj),
        Set.preimage_empty, zero, mul_zero]
    · rw [Finset.sum_eq_zero fun k hk => suppE k (ne_of_mem_of_not_mem hk hj), sub_zero,
        Set.inter_singleton_of_mem hj]
  rw [sumSm2, ← cell11 (K := K) measGt]
  exact (FMS.mulBd19 _ _).2
/-- 推出S.sub3 (add57 C f)≤T -/
private theorem tBd11 (hf:MsCell f) {S T:M.Sub Unit}
    (h: ∀ k, S.sub3 (add57 C ((f ⁻¹' {k}).indicator 1)) ≤ T):S.sub3 (add57 C f) ≤ T :=
  IEqLtSum.tBd5 (tendstoGtIndicator hf) fun _ =>
    SMS.Sub.sumLeB fun k _ => (SMS.Sub.smulMemLe k _ S).trans (h k)
/-- 用量化式刻画C.MsSetCell -/
private theorem iffStab {S:M.Sub Unit} :
    C.MsSetCell S ↔ ∀ E, MeasurableSet E → Stab (add57 C (E.indicator 1)) S :=
  forall₂_congr fun E hE => by
    rw [← cell11 (K := K) hE, ← cell11 (K := K) hE.compl, ← indicator21 hE]
    exact (SMS.subIff10 (indicator26 hE) S).symm
/-- 分类得Stab (add57 C f) S -/
theorem stab11 {S:M.Sub Unit} (hS:C.MsSetCell S) (f:X → K):Stab (add57 C f) S := by
  by_cases hf:MsCell f
  · exact tBd11 hf fun k => iffStab.1 hS _ (hf.measGt k)
  · exact valEqZero616 (C := C) hf ▸ Stab.aevalIff S
/-- 稳定子中有C.MsSetCell S -/
theorem msStab {S:M.Sub Unit} (h: ∀ E, MeasurableSet E → Stab (add57 C (E.indicator 1)) S):C.MsSetCell S :=
  iffStab.2 h
/-- 分类得Commute (add57 C f) φ -/
private theorem commute33 {φ:mvMat M} (h: ∀ E, MeasurableSet E → Stab φ (C.cell E)) (f:X → K) :
    Commute (add57 C f) φ := by
  by_cases hf:MsCell f
  · refine uEqV11 (C := C) hf fun k => ?_
    have comm:Commute (add57 C ((f ⁻¹' {k}).indicator 1)) φ := IEqLtSum.commute8 (indicator26 (hf.measGt k))
      (by rw [cell11 (hf.measGt k)]; exact h _ (hf.measGt k))
      (by rw [indicator21 (hf.measGt k), cell11 (hf.measGt k).compl]; exact h _ (hf.measGt k).compl)
    have const := indicator23 (C := C) hf (hf.measGt k) fun _ hx => hx
    rw [mul_assoc, ← comm.eq, ← mul_assoc, const, mul_assoc, const, smul_mul_assoc, mul_smul_comm, comm.eq]
  · exact valEqZero616 (C := C) hf ▸ Commute.zero_left _
/-- 推出ψ (add57 C f)=add57 C' (f∘h) -/
private theorem idemSetEq (ψ:mvMat M →ₐ[K] mvMat M') {C':MsSpaceCell Y (M'.Sub Unit)} {h:Y → X} (hh:Measurable h)
    (cell: ∀ E, MeasurableSet E → intgGtNorm (ψ (add57 C (E.indicator 1))) = C'.cell (h ⁻¹' E)) (hf:MsCell f) :
    ψ (add57 C f) = add57 C' (f ∘ h) := by
  have idem: ∀ E, MeasurableSet E → ψ (add57 C (E.indicator 1)) = add57 C' ((h ⁻¹' E).indicator 1) := fun E hE =>
    SMS.eId7 (by rw [← map_mul, indicator26 hE]) (indicator26 (hh hE)) ((cell E hE).trans (cell11 (hh hE)).symm)
      (by
        rw [← map_one ψ, ← map_sub, indicator21 hE, map_one, indicator21 (hh hE)]
        exact (cell _ hE.compl).trans (cell11 (hh hE).compl).symm)
  refine uEqV11 (C := C') (hf.comp hh) fun k => ?_
  rw [indicator23 (hf.comp hh) ((hf.comp hh).measGt k) fun _ hx => hx, Set.preimage_comp, ← idem _ (hf.measGt k),
    ← map_mul, indicator23 hf (hf.measGt k) fun _ hx => hx, map_smul]
/-- 推出add57 C f=add57 C' (f∘h) -/
private theorem algCellEq {C':MsSpaceCell Y (M.Sub Unit)} {h:Y → X} (hh:Measurable h)
    (cell: ∀ E, MeasurableSet E → C.cell E = C'.cell (h ⁻¹' E)) (hf:MsCell f):add57 C f = add57 C' (f ∘ h) :=
  idemSetEq (AlgHom.id K _) hh (fun E hE => (cell11 hE).trans (cell E hE)) hf
/-- 分类得LocSm2 (add57 C f) x y c -/
theorem msSpaceGenerate {𝒜:Set (Set X)} (ring:IsSetRing 𝒜) (univ:Set.univ ∈ 𝒜)
    (measGt: ∀ E ∈ 𝒜, MeasurableSet E) {x y:M.F} {c:ℝ}
    (h: ∀ E ∈ 𝒜, LocSm2 (add57 C (E.indicator 1)) x y c) (hf:(Set.range f).Countable)
    (hf': ∀ k, MeasurableSet[.generateFrom 𝒜] (f ⁻¹' {k})):LocSm2 (add57 C f) x y c := by
  have le:MeasurableSpace.generateFrom 𝒜 ≤ ‹MeasurableSpace X› := MeasurableSpace.generateFrom_le measGt
  refine fun a => tBd11 ⟨fun k => le _ (hf' k), hf⟩ fun k => ?_
  obtain ⟨ε, lim, pos⟩: ∃ ε:ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ n, 0 < ε n :=
    ⟨_, tendsto_one_div_add_atTop_nhds_zero_nat, fun _ => Nat.one_div_pos_of_nat⟩
  choose A mem small using fun n => exists_measure_symmDiff_lt_of_generateFrom_isSetRing
    (mα := .generateFrom 𝒜) (μ := C.ν.trim le) ring
    ⟨{Set.univ}, Set.countable_singleton _, Set.singleton_subset_iff.2 univ, by simp⟩ rfl (hf' k)
    (ENNReal.ofReal_pos.2 (pos n))
  refine IEqLtSum.tBd5 (squeeze_zero (fun _ => FMS.valNonneg36 _) (fun n => ?_) lim) fun n => h _ (mem n) a
  rw [subEqReal (.indicatorA (le _ (hf' k))) (.indicatorA (measGt _ (mem n)))]
  refine ENNReal.toReal_le_of_le_ofReal (pos n).le
    (((measure_mono fun x hx => ?_).trans (le_trim le)).trans (small n).le)
  by_cases h₁:x ∈ f ⁻¹' {k} <;> by_cases h₂:x ∈ A n <;> simp_all [Set.mem_symmDiff]
end Cell
/-- MatMod含up及degEv -/
structure MatMod (M:FMS.{0} K) where
  up:M.F
  degEv:M.F
  topA:L2F.IsOpp up degEv
/-- 分情形得x=y -/
theorem MatMod.ext {M:FMS.{0} K}
    {x y:MatMod M} (h:x.up = y.up)
    (k:x.degEv = y.degEv):x = y := by
  cases x; cases y; cases h; cases k; rfl
section
namespace MatMod
end MatMod
open APF.PPM.MatMod
variable (n m:MatMod M)
/-- 以n.degEv为首项构造exAlgClos -/
def MatMod.exAlgClos:MatMod M := ⟨n.degEv, n.up, n.topA.symm⟩
/-- 要求L2F.PairingsAt n.up n.degEv S -/
abbrev MatMod.MsSetCell (S:M.Sub Unit):Prop := L2F.PairingsAt n.up n.degEv S
/-- 要求L2F.stepCan n.up n.degEv x -/
abbrev MatMod.DifferentiableIcc (x:M.F):Prop := L2F.stepCan n.up n.degEv x
/-- 使C.ν与n.up.rankMes相等 -/
theorem MatMod.cellIff: ∃ C:MsSpaceCell ℝ (M.Sub Unit), C.ν = n.up.rankMes ∧
    (∀ a, C.cell (Set.Ici a) = n.up.step a ∧ C.cell (Set.Iic (-a)) = n.degEv.step a) ∧
    ∀ S, C.MsSetCell S ↔ n.MsSetCell S := by
  have comm:L2F.TopConst (fun _:Unit => n.up) fun _ => n.degEv :=
    ⟨fun _ => n.topA, fun _ _ => ⟨n.topA.constSmul, n.topA.constConst⟩⟩
  obtain ⟨C₀, coord, comapBdL⟩ := comm.cellIff
  let C := C₀.comapSm (fun q => q ()) (measurable_pi_apply ())
  have up: ∀ a, C.cell (Set.Ici a) = n.up.step a := fun a => (coord () a).1
  have degEv: ∀ a, C.cell (Set.Iic (-a)) = n.degEv.step a := fun a =>
    (congrArg C₀.cell (Set.ext fun q => show q () ≤ -a ↔ a ≤ -q () from le_neg)).trans (coord () a).2
  refine ⟨C, (L2F.mesIciEq _ fun a => ?_).symm, fun a => ⟨up a, degEv a⟩, fun S => ⟨fun h => ?_, fun h E hE => ?_⟩⟩
  · rw [← up, C.hCellEqReal _ measurableSet_Ici]
  · refine (n.topA.sEqStep2 S).2 fun a _ => le_antisymm ?_ (sup_le inf_le_left inf_le_left)
    rw [← up, ← degEv, neg_neg]
    refine (h _ (measurableSet_Ici (a := a))).le.trans (sup_le_sup_left (inf_le_inf_left S ?_) _)
    exact IEqLtSum.cellBd3 C measurableSet_Ici.compl measurableSet_Iic (Set.compl_Ici.le.trans Set.Iio_subset_Iic_self)
  · exact comapBdL S (fun _ => h) _ (measurable_pi_apply () hE)
/-- 取framePre为n.cellIff.choose -/
def MatMod.framePre:MsSpaceCell ℝ (M.Sub Unit) := n.cellIff.choose
/-- 将cell值化为n.up.step a -/
private theorem MatMod.frameEqStep (a:ℝ):n.framePre.cell (Set.Ici a) = n.up.step a := (n.cellIff.choose_spec.2.1 a).1
/-- 将cell值化为n.degEv.step a -/
private theorem MatMod.frameEqStep2 (a:ℝ):n.framePre.cell (Set.Iic (-a)) = n.degEv.step a :=
  (n.cellIff.choose_spec.2.1 a).2
/-- 将n.framePre.cell化为阶梯值 -/
private theorem MatMod.frameEqStep3 (a:ℝ):n.framePre.cell (Set.Iic a) = n.degEv.step (-a) := by rw [← frameEqStep2, neg_neg]
/-- 用n.MsSetCell刻画MsSetCell -/
private theorem MatMod.framePreIff3 {S:M.Sub Unit}:n.framePre.MsSetCell S ↔ n.MsSetCell S := n.cellIff.choose_spec.2.2 S
/-- 推出n.framePre.cell E=C.cell E -/
private theorem MatMod.frameEqCell {C:MsSpaceCell ℝ (M.Sub Unit)} (up: ∀ a, C.cell (Set.Ici a) = n.up.step a)
    (degEv: ∀ a, C.cell (Set.Iic a) = n.degEv.step (-a)) {E:Set ℝ} (hE:MeasurableSet E):n.framePre.cell E = C.cell E :=
  IEqLtSum.cell6 (fun a => (n.frameEqStep a).trans (up a).symm) (fun a => (n.frameEqStep3 a).trans (degEv a).symm) hE
/-- 取instMulIdCard为add57 n.framePre f -/
def MatMod.instMulIdCard (f:ℝ → K):mvMat M := add57 n.framePre f
/-- 要求Commute (n.instMulIdCard f) φ -/
def MatMod.CommuteIsHom (φ:mvMat M):Prop := ∀ f, Commute (n.instMulIdCard f) φ
/-- 组合MatMod数据得到map -/
def MatMod.map {Φ:M.toSMS.Hom M'.toSMS} (h:FMS.SubAppH Φ) (n:MatMod M):MatMod M' :=
  ⟨isHomA h n.up, isHomA h n.degEv, FMS.cone5 _ _ n.topA⟩
/-- 把appIdSub化为instMulIdCard -/
theorem MatMod.msCellEq {Φ:M.toSMS.Hom M'.toSMS} (h:FMS.SubAppH Φ) (f:ℝ → K) :
    appIdSub Φ (n.instMulIdCard f) = (n.map h).instMulIdCard f := by
  by_cases hf:MsCell f
  · refine idemSetEq (appIdSub Φ) measurable_id (fun E hE => ?_) hf
    rw [intgGtNorm, ← Φ.appEqTop, ← app20, ← intgGtNorm, cell11 hE]
    exact ((n.map h).frameEqCell (C := n.framePre.tagA (Φ.app Unit) (h Unit))
      (fun a => congrArg (Φ.app Unit) (n.frameEqStep a)) (fun a => congrArg (Φ.app Unit) (n.frameEqStep3 a)) hE).symm
  · rw [instMulIdCard, instMulIdCard, valEqZero616 hf, valEqZero616 hf, map_zero]
/-- 由algCellEq推得msNegPreGt -/
theorem MatMod.msNegPreGt (f:ℝ → K):n.exAlgClos.instMulIdCard f = n.instMulIdCard fun a => f (-a) := by
  by_cases hf:MsCell f
  · refine algCellEq measurable_neg (fun E hE => n.exAlgClos.frameEqCell (C := n.framePre.comapSm _ measurable_neg)
      (fun a => ?_) (fun a => ?_) hE) hf
    · exact (congrArg n.framePre.cell (Set.ext fun b => show a ≤ -b ↔ b ≤ -a from le_neg)).trans (n.frameEqStep2 a)
    · exact (congrArg n.framePre.cell (Set.ext fun b => show -b ≤ a ↔ -a ≤ b from neg_le)).trans (n.frameEqStep (-a))
  · have hf': ¬ MsCell fun a => f (-a) := fun h => hf (by simpa [Function.comp_def] using h.comp measurable_neg)
    rw [instMulIdCard, instMulIdCard, valEqZero616 hf, valEqZero616 hf']
/-- 将intgGtNorm值化为n.up.step a -/
theorem MatMod.iciEqStep (a:ℝ):intgGtNorm (n.instMulIdCard ((Set.Ici a).indicator 1)) = n.up.step a :=
  (cell11 measurableSet_Ici).trans (n.frameEqStep a)
/-- 将intgGtNorm值化为n.degEv.step a -/
theorem MatMod.iicEqStep (a:ℝ):intgGtNorm (n.instMulIdCard ((Set.Iic (-a)).indicator 1)) = n.degEv.step a :=
  (cell11 measurableSet_Iic).trans (n.frameEqStep2 a)
variable {n m}
/-- 推出Stab (n.instMulIdCard f) S -/
theorem MatMod.stabA {S:M.Sub Unit} (h:n.MsSetCell S) (f:ℝ → K):Stab (n.instMulIdCard f) S :=
  stab11 (n.framePreIff3.2 h) f
/-- 用Stab刻画n.CommuteIsHom φ -/
theorem MatMod.stabIff {φ:mvMat M}:n.CommuteIsHom φ ↔ (∀ a, Stab φ (n.up.step a)) ∧ ∀ a, Stab φ (n.degEv.step a) :=
  ⟨fun h => ⟨fun a => n.iciEqStep a ▸ IEqLtSum.stab15 (h _),
      fun a => n.iicEqStep a ▸ IEqLtSum.stab15 (h _)⟩,
    fun h => commute33 fun _ => IEqLtSum.stabCell n.framePre (fun a => (n.frameEqStep a).symm ▸ h.1 a)
      fun a => (n.frameEqStep3 a).symm ▸ h.2 (-a)⟩
/-- 构造n.CommuteIsHom所需见证 -/
theorem MatMod.topStabIff (h:n.DifferentiableIcc m.up) (h':n.DifferentiableIcc m.degEv) (f:ℝ → K):n.CommuteIsHom (m.instMulIdCard f) := by
  obtain ⟨up, degEv⟩ := m.topA.matNonposMat2 n.topA h h'
  exact stabIff.2 ⟨fun a => stabA (up a) f, fun a => stabA (degEv a) f⟩
/-- 推出n.CommuteIsHom (φ*ψ) -/
theorem MatMod.CommuteIsHom.mul {φ ψ:mvMat M} (h:n.CommuteIsHom φ) (h':n.CommuteIsHom ψ):n.CommuteIsHom (φ*ψ) := fun f => (h f).mul_right (h' f)
/-- 推出n.CommuteIsHom u⁻¹.1 -/
theorem MatMod.CommuteIsHom.fderivE {u:(mvMat M)ˣ} (h:n.CommuteIsHom u.1):n.CommuteIsHom u⁻¹.1 := fun f => (h f).units_inv_right
/-- 改写得n.MsSetCell (S.sub3 φ) -/
theorem MatMod.CommuteIsHom.appA2 {φ:mvMat M} (h:n.CommuteIsHom φ) {S:M.Sub Unit} (hS:n.MsSetCell S):n.MsSetCell (S.sub3 φ) := by
  refine n.framePreIff3.1 (msStab fun E _ => ?_)
  rw [Stab, ← SMS.Sub.mul15, ← instMulIdCard, (h _).eq, SMS.Sub.mul15]
  exact SMS.Sub.monotoneLLe φ (stabA hS _)
/-- 验证comapBdL -/
theorem MatMod.CommuteIsHom.comapBdL {u:(mvMat M)ˣ} (h:n.CommuteIsHom u.1) {x:M.F} (hx:n.DifferentiableIcc x):n.DifferentiableIcc (sgSub u • x) :=
  fun a => h.appA2 (hx a)
/-- 逐点得sgSub u•x=x -/
theorem sgEqX {u:(mvMat M)ˣ} {x:M.F} (h: ∀ a, Stab u.1 (x.step a)):sgSub u • x = x :=
  L2F.ext (funext fun a => FMS.aEqB4 (h a) (appEnd u _).ge)
variable (n)
/-- 取coeffMs为⌊a*(p:ℝ)^D⌋ -/
def coeffMs (p D:ℕ) (a:ℝ):ℤ := ⌊a*(p:ℝ)^D⌋
/-- 推出MsCell (coeffMs p D) -/
private theorem MatMod.coeffMs2 (p D:ℕ):MsCell (coeffMs p D) := .coeffFinsupp (measurable_id.mul_const _).floor
/-- 逐点，把幂化为积 -/
theorem MatMod.pow369 (p D:ℕ) (s t:Kˣ):(n.instMulIdCard fun a => ((s*t:Kˣ):K)^coeffMs p D a) =
    (n.instMulIdCard fun a => (s:K)^coeffMs p D a)*n.instMulIdCard fun a => (t:K)^coeffMs p D a := by
  rw [instMulIdCard, instMulIdCard, instMulIdCard, ← addIdL ((coeffMs2 p D).map ((s:K) ^ ·)) ((coeffMs2 p D).map ((t:K) ^ ·))]
  exact congrArg _ (funext fun a => mul_zpow _ _ _)
/-- 逐点证幂为一 -/
theorem MatMod.powEqOne11 (p D:ℕ):(n.instMulIdCard fun a => ((1:Kˣ):K)^coeffMs p D a) = 1 :=
  (congrArg n.instMulIdCard (funext fun _ => one_zpow _)).trans addEqOne
/-- 通过toHomUnits构造tor -/
def MatMod.tor (p D:ℕ):Kˣ →* (mvMat M)ˣ := MonoidHom.toHomUnits
  { toFun := fun t => n.instMulIdCard fun a => (t:K)^coeffMs p D a
    map_one' := n.powEqOne11 p D
    map_mul' := n.pow369 p D }
/-- 核对(n.tor p D t).1与幂相等 -/
theorem MatMod.torEqPow (p D:ℕ) (t:Kˣ):(n.tor p D t).1 = n.instMulIdCard fun a => (t:K)^coeffMs p D a := rfl
/-- 通过instMulIdCard构造degMinpoly -/
def MatMod.degMinpoly (p D:ℕ) (i:ℤ):mvMat M := n.instMulIdCard ({a | coeffMs p D a = i}.indicator 1)
/-- 把coeffMs化为Set.Ici -/
private theorem MatMod.ici8 {p:ℕ} (hp:p ≠ 0) (D:ℕ) (i:ℤ) :
    coeffMs p D ⁻¹' Set.Ici i = Set.Ici (i/(p:ℝ)^D) := Set.ext fun a => by
  rw [Set.mem_preimage, Set.mem_Ici, Set.mem_Ici, coeffMs, Int.le_floor, div_le_iff₀ (by positivity)]
/-- 核对intgGtNorm与cell相等 -/
private theorem MatMod.framePre3 (p D:ℕ) (i:ℤ):intgGtNorm (n.degMinpoly p D i) = n.framePre.cell (coeffMs p D ⁻¹' {i}) :=
  cell11 ((coeffMs2 p D).measGt i)
/-- 用外延性证函数可求和 -/
private theorem MatMod.summGtPow10 {p:ℕ} (hp:p ≠ 0) (D:ℕ) :
    Summable fun i:ℤ => (i:ℝ)^2*FMS.rank (intgGtNorm (n.degMinpoly p D i)) := by
  refine (n.up.summGtStep (δ := ((p:ℝ)^D)⁻¹) (by positivity)).congr fun i => congrArg _ ?_
  have cell:coeffMs p D ⁻¹' {i} = coeffMs p D ⁻¹' Set.Ici i \ coeffMs p D ⁻¹' Set.Ici (i+1) := Set.ext fun a => by
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_sdiff, Set.mem_Ici]
    omega
  have measGt := (coeffMs2 p D).msSet14
  rw [framePre3, ← FMS.subCardEq, n.framePre.hCellEqReal _ (measGt _), cell,
    measureReal_sdiff (Set.preimage_mono (Set.Ici_subset_Ici.2 (by omega))) (measGt _),
    ← n.framePre.hCellEqReal _ (measGt _), ← n.framePre.hCellEqReal _ (measGt _), ici8 hp, ici8 hp,
    frameEqStep, frameEqStep, div_eq_mul_inv, div_eq_mul_inv]
/-- 使G.π i与n.degMinpoly相等 -/
theorem MatMod.exStepStab {p:ℕ} (hp:p ≠ 0) (D:ℕ): ∃ G:SASupp2 M, (∀ i, G.π i = n.degMinpoly p D i) ∧
    (∀ φ:ℤ → K, G.instMulIdCard φ = n.instMulIdCard fun a => φ (coeffMs p D a)) ∧ (∀ i:ℤ, G.oneLeRk i = n.up.step (i/(p:ℝ)^D)) ∧
    ∀ i:ℤ, G.valStrictBd2 i = ⨆ b > -(i/(p:ℝ)^D), n.degEv.step b := by
  have simp := coeffMs2 p D
  have join: ∀ T:Set ℤ, ⨆ l ∈ T, intgGtNorm (n.degMinpoly p D l) = n.framePre.cell (coeffMs p D ⁻¹' T) := fun T => by
    simp only [framePre3]
    exact (IEqLtSum.cellE4 n.framePre simp.measGt simp.logLeRk T).symm
  let G:SASupp2 M :=
    { π := n.degMinpoly p D
      idem i := indicator26 (simp.measGt i)
      suppE i j hij := botIff.1 <| (congrArg intgGtNorm (indicator18 (simp.measGt i) (simp.measGt j))).trans <| by
        rw [cell11 ((simp.measGt i).inter (simp.measGt j)),
          ((Set.disjoint_singleton.2 hij).preimage _).inter_eq, n.framePre.cellEqBot]
      total := (iSup_congr (n.framePre3 p D)).trans (IEqLtSum.cellEqTop n.framePre simp.measGt simp.logLeRk)
      sq := n.summGtPow10 hp D }
  refine ⟨G, fun _ => rfl, fun φ => G.fEqG fun i => ?_, fun i => ?_, fun i => ?_⟩
  · rw [G.mul39]
    exact (indicator23 (simp.map φ) (simp.measGt i) fun _ ha => congrArg φ ha).symm
  · exact (join (Set.Ici i)).trans (by rw [ici8 hp, frameEqStep])
  · refine (join (Set.Iio i)).trans ?_
    rw [← Set.compl_Ici, Set.preimage_compl, ici8 hp, Set.compl_Ici, IEqLtSum.cell5]
    simp only [frameEqStep2]
/-- 用外延性，把映射化为tor -/
theorem MatMod.unitsEqTor {Φ:M.toSMS.Hom M'.toSMS} (h:FMS.SubAppH Φ) (p D:ℕ) (t:Kˣ) :
    Units.map (appIdSub Φ).toMonoidHom (n.tor p D t) = (n.map h).tor p D t := Units.ext (n.msCellEq h _)
end
/-- 要求SubCell含measGt及mem -/
structure SubCell (C:MsSpaceCell X (M.Sub Unit)) (h:X → ℝ):Prop where
  measGt:Measurable h
  mem:MemLp h 2 C.ν
/-- 组合MatMod数据得到subMemMem -/
def subMemMem {C:MsSpaceCell X (M.Sub Unit)} {h:X → ℝ} (hh:SubCell C h):MatMod M :=
  ⟨C.subMemL (hh.mem.toLp h), C.subMemL (-hh.mem.toLp h), C.subMem10 _⟩
section
variable {C:MsSpaceCell X (M.Sub Unit)} {h:X → ℝ} (hh:SubCell C h)
/-- 把up化为C.cell -/
private theorem stepEqCell2 (a:ℝ):(subMemMem hh).up.step a = C.cell {x | a ≤ h x} :=
  C.subMemEqCell _ hh.measGt hh.mem.coeFn_toLp a
/-- 把degEv化为C.cell -/
private theorem stepEqCell3 (a:ℝ):(subMemMem hh).degEv.step a = C.cell {x | a ≤ -h x} :=
  C.subMemEqCell _ hh.measGt.neg ((Lp.coeFn_neg _).trans hh.mem.coeFn_toLp.neg) a
/-- 把instMulIdCard化为add57 -/
theorem comapCellEq {f:ℝ → K} (hf:MsCell f):(subMemMem hh).instMulIdCard f = add57 C (f ∘ h) :=
  algCellEq hh.measGt (fun _ => (subMemMem hh).frameEqCell (C := C.comapSm h hh.measGt) (fun a => (stepEqCell2 hh a).symm)
    fun a => (congrArg C.cell (Set.ext fun x => show h x ≤ a ↔ -a ≤ -h x from neg_le_neg_iff.symm)).trans (stepEqCell3 hh (-a)).symm) hf
/-- 逐点得subMemMem hh=n -/
theorem nId8 {n:MatMod M} (h₁: ∀ a, C.cell {x | a ≤ h x} = n.up.step a)
    (h₂: ∀ a, C.cell {x | a ≤ -h x} = n.degEv.step a):subMemMem hh = n :=
  MatMod.ext (L2F.ext (funext fun a => (stepEqCell2 hh a).trans (h₁ a)))
    (L2F.ext (funext fun a => (stepEqCell3 hh a).trans (h₂ a)))
end
end APF.PPM
end
end

/- P.M98863 -/
section
open MeasureTheory Filter Topology
noncomputable section
namespace APF.PPM.GenerateOneCancel
open RMA APF.ResGeo
variable {K:Type} [Field K] {M:FMS.{0} K} {X Y:Type} [MeasurableSpace X] [MeasurableSpace Y]
/-- 用条件集定义indicatorSm -/
def indicatorSm {X:Type} (S:Set (X → K)):Set (Set X) := {E | E.indicator 1 ∈ Submodule.span K S}
/-- 改写得f*g∈Submodule.span K S -/
theorem mulSm23 {X:Type} {S:Set (X → K)} (mul: ∀ f ∈ S, ∀ g ∈ S, f*g ∈ S) {f g:X → K}
    (hf:f ∈ Submodule.span K S) (hg:g ∈ Submodule.span K S):f*g ∈ Submodule.span K S := by
  have h := Submodule.mul_mem_mul hf hg
  rw [Submodule.span_mul_span] at h
  refine Submodule.span_mono ?_ h
  rintro _ ⟨a, ha, b, hb, rfl⟩
  exact mul a ha b hb
/-- 逐点得IsSetRing (indicatorSm S) -/
theorem isSetSm {X:Type} {S:Set (X → K)} (mul: ∀ f ∈ S, ∀ g ∈ S, f*g ∈ S) :
    IsSetRing (indicatorSm S) where
  empty_mem := by
    show _ ∈ Submodule.span K S
    rw [Set.indicator_empty]
    exact Submodule.zero_mem _
  union_mem := by
    intro E F hE hF
    have e:(E ∪ F).indicator (1:X → K) = E.indicator 1+F.indicator 1-E.indicator 1*F.indicator 1 := by
      funext x
      by_cases h₁:x ∈ E <;> by_cases h₂:x ∈ F <;> simp [h₁, h₂]
    show _ ∈ Submodule.span K S
    rw [e]
    exact Submodule.sub_mem _ (Submodule.add_mem _ hE hF) (mulSm23 mul hE hF)
  sdiff_mem := by
    intro E F hE hF
    have e:(E \ F).indicator (1:X → K) = E.indicator 1-E.indicator 1*F.indicator 1 := by
      funext x
      by_cases h₁:x ∈ E <;> by_cases h₂:x ∈ F <;> simp [h₁, h₂]
    show _ ∈ Submodule.span K S
    rw [e]
    exact Submodule.sub_mem _ hE (mulSm23 mul hE hF)
variable {C:MsSpaceCell X (M.Sub Unit)} {x y:M.F} {c:ℝ}
/-- 用aevalIff推出MsCell -/
theorem smInd5 {S:Set (X → K)} (simp: ∀ f ∈ S, MsCell f) (sh: ∀ f ∈ S, LocSm2 (add57 C f) x y c)
    {f:X → K} (hf:f ∈ Submodule.span K S):MsCell f ∧ LocSm2 (add57 C f) x y c := by
  induction hf using Submodule.span_induction with
  | mem f hf => exact ⟨simp f hf, sh f hf⟩
  | zero =>
    have h0:MsCell (0:X → K) := MsCell.const 0
    refine ⟨h0, ?_⟩
    have:add57 C (0:X → K) = 0 := by simpa using cellEq (C := C) (0:K) h0
    rw [this]
    exact LocSm2.aevalIff
  | add f g _ _ hf hg =>
    refine ⟨hf.1.map₂ hg.1 (· + ·), ?_⟩
    rw [add89 hf.1 hg.1]
    exact hf.2.add hg.2
  | smul a f _ hf =>
    refine ⟨hf.1.map (a • ·), ?_⟩
    rw [cellEq a hf.1]
    exact hf.2.smul a
/-- 推出LocSm2 (add57 C (g∘r)) x y c -/
theorem smSpan10 {S:Set (X → K)} (one:1 ∈ S) (mul: ∀ f ∈ S, ∀ g ∈ S, f*g ∈ S)
    (simp: ∀ f ∈ S, MsCell f) (sh: ∀ f ∈ S, LocSm2 (add57 C f) x y c)
    {r:X → Y} (hr:Measurable[.generateFrom (indicatorSm S)] r) {g:Y → K} (hg:MsCell g) :
    LocSm2 (add57 C (g ∘ r)) x y c := by
  refine msSpaceGenerate (isSetSm mul) ?_ ?_ ?_ ?_ fun k => hr (hg.measGt k)
  · show _ ∈ Submodule.span K S
    rw [Set.indicator_univ]
    exact Submodule.subset_span one
  · intro E hE
    have h := (smInd5 simp sh hE).1.measGt 1
    convert h using 1
    ext a
    by_cases ha:a ∈ E <;> simp [ha]
  · exact fun E hE => (smInd5 simp sh hE).2
  · exact hg.logLeRk.mono (Set.range_comp_subset_range r g)
/-- 稳定子中generateFrom可测 -/
theorem msGenerate {X:Type} {S:Set (X → K)} {r:X → Y}
    (h: ∀ T, MeasurableSet T → (r ⁻¹' T).indicator 1 ∈ S):Measurable[.generateFrom (indicatorSm S)] r :=
  fun T hT => MeasurableSpace.measurableSet_generateFrom (Submodule.subset_span (h T hT))
/-- 逐点，把u⁻¹.1化为add57 -/
theorem unitsInvEqEqOneRightGt {f:X → Kˣ} (hf:MsCell f) {u:(mvMat M)ˣ} (hu:u.1 = add57 C fun a => f a) :
    u⁻¹.1 = add57 C fun a => ((f a)⁻¹:Kˣ) := by
  refine Units.inv_eq_of_mul_eq_one_right ?_
  rw [hu, ← addIdL (hf.map Units.val) (hf.map fun t => ((t⁻¹:Kˣ):K)), ← addEqOne (C := C)]
  congr 1
  funext a
  simp
/-- 稳定子中coeffMs p D可测 -/
theorem ms13 (p D:ℕ):Measurable (coeffMs p D) := (measurable_id.mul_const _).floor
/-- 推出MsCell (coeffMs p D) -/
theorem coeffFinsuppMs (p D:ℕ):MsCell (coeffMs p D) := MsCell.coeffFinsupp (ms13 p D)
/-- 将coeffMs化为和 -/
theorem powEqAdd4 {p:ℕ} {D:ℕ} (hp:(p:ℝ)^D ≠ 0) (a:ℝ) :
    coeffMs p D (a+1/(p:ℝ)^D) = coeffMs p D a+1 := by
  rw [coeffMs, coeffMs, add_mul, one_div_mul_cancel hp, Int.floor_add_one]
/-- 用差定义polyE -/
def polyE (p D:ℕ) (a:ℝ):ℝ := a-coeffMs p D a*(1/(p:ℝ)^D)
/-- 稳定子中polyE p D可测 -/
theorem msPoly (p D:ℕ):Measurable (polyE p D) :=
  measurable_id.sub (((measurable_of_countable (fun n:ℤ => (n:ℝ))).comp (ms13 p D)).mul_const _)
/-- 分类验证Function.Periodic -/
theorem periodicPoly (p D:ℕ):Function.Periodic (polyE p D) (1/(p:ℝ)^D) := by
  intro a
  by_cases hp:(p:ℝ)^D = 0
  · simp [hp]
  · rw [polyE, polyE, powEqAdd4 hp]
    push_cast
    ring
/-- 推出f (polyE p D a)=f a -/
theorem polyE16 {β:Type} {p D:ℕ} {f:ℝ → β} (hf:Function.Periodic f (1/(p:ℝ)^D)) (a:ℝ) :
    f (polyE p D a) = f a := hf.sub_int_mul_eq _
end APF.PPM.GenerateOneCancel
end
end

/- P.M11033 -/
section
open MeasureTheory Filter Topology
noncomputable section
namespace APF.PPM.IciIio
variable {K:Type} [Field K] {X:Type} [gMemIdeal:MeasurableSpace X]
/-- 要求ClA含one及和 -/
structure ClA (P:(X → K) → Prop):Prop where
  one:P 1
  add: ∀ f g, MsCell f → MsCell g → P f → P g → P (f+g)
  mul: ∀ f g, MsCell f → MsCell g → P f → P g → P (f*g)
  smul: ∀ (c:K) f, MsCell f → P f → P (c • f)
  lim: ∀ f (g:ℕ → X → K), MsCell f → (∀ n, MsCell (g n)) → (∀ n, P (g n)) → (∀ x, ∀ᶠ n in atTop, g n x = f x) → P f
namespace ClA
variable {P:(X → K) → Prop} (h:ClA P) {E F:Set X}
include h
/-- 化简得P 0 -/
theorem aevalIff:P 0 := by simpa using h.smul 0 1 (MsCell.const 1) h.one
/-- 化简得P (Eᶜ.indicator 1) -/
theorem injNotRange (hE:MeasurableSet E) (pE:P (E.indicator 1)):P (Eᶜ.indicator 1) := by
  have simp := MsCell.indicatorA (K := K) hE
  have := h.add _ _ (MsCell.const 1) (simp.map ((-1:K) • ·)) h.one (h.smul (-1) _ simp pE)
  rwa [Set.indicator_compl, sub_eq_add_neg, ← neg_one_smul K]
/-- 改写得P ((E ∩ F).indicator 1) -/
theorem eval24 (hE:MeasurableSet E) (hF:MeasurableSet F) (pE:P (E.indicator 1)) (morGt_2:P (F.indicator 1)) :
    P ((E ∩ F).indicator 1) := by
  rw [Set.inter_indicator_one]
  exact h.mul _ _ (.indicatorA hE) (.indicatorA hF) pE morGt_2
/-- 改写得P ((E ∪ F).indicator 1) -/
theorem mvPNeEval2 (hE:MeasurableSet E) (hF:MeasurableSet F) (pE:P (E.indicator 1)) (morGt_2:P (F.indicator 1)) :
    P ((E ∪ F).indicator 1) := by
  rw [← compl_compl (E ∪ F), Set.compl_union]
  exact h.injNotRange (hE.compl.inter hF.compl) (h.eval24 hE.compl hF.compl (h.injNotRange hE pE) (h.injNotRange hF morGt_2))
/-- 归纳得P ((⋃ n,E n).indicator 1) -/
theorem indicatorA2 {E:ℕ → Set X} (hE: ∀ n, MeasurableSet (E n)) (pE: ∀ n, P ((E n).indicator 1)) :
    P ((⋃ n, E n).indicator 1) := by
  have measGt: ∀ n, MeasurableSet (Set.accumulate E n) := fun n => .biUnion (Set.to_countable _) fun k _ => hE k
  refine h.lim _ (fun n => (Set.accumulate E n).indicator 1) (.indicatorA (.iUnion hE)) (fun n => .indicatorA (measGt n))
    (fun n => ?_) fun x => ?_
  · induction n with
    | zero => simpa using pE 0
    | succ n ih => rw [Set.accumulate_succ]; exact h.mvPNeEval2 (measGt n) (hE _) ih (pE _)
  · by_cases hx:x ∈ ⋃ n, E n
    · obtain ⟨k, hk⟩ := Set.mem_iUnion.1 hx
      filter_upwards [eventually_ge_atTop k] with n hn
      rw [Set.indicator_of_mem hx, Set.indicator_of_mem (Set.mem_accumulate.2 ⟨k, hn, hk⟩)]
    · refine .of_forall fun n => ?_
      rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem fun hn => hx (Set.accumulate_subset_iUnion n hn)]
/-- 对E归纳得P (E.indicator 1) -/
theorem indicatorA {𝒢:Set (Set X)} (gen:gMemIdeal = .generateFrom 𝒢) (basic: ∀ E ∈ 𝒢, P (E.indicator 1))
    (hE:MeasurableSet E):P (E.indicator 1) := by
  have measGt: ∀ {E}, MeasurableSet[.generateFrom 𝒢] E → MeasurableSet E := fun hE => gen.ge _ hE
  replace hE:MeasurableSet[.generateFrom 𝒢] E := gen.le _ hE
  induction E, hE using MeasurableSpace.generateFrom_induction with
  | hC E hE _ => exact basic E hE
  | empty => simpa [Pi.zero_def] using h.aevalIff
  | compl E hE ih => exact h.injNotRange (measGt hE) ih
  | iUnion E hE ih => exact h.indicatorA2 (fun n => measGt (hE n)) ih
/-- 对s归纳传递P条件 -/
theorem adjCl (ind: ∀ E, MeasurableSet E → P (E.indicator 1)) {f:X → K} (hf:MsCell f) (s:Finset K) :
    P fun x => (s:Set K).indicator id (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa [Pi.zero_def] using h.aevalIff
  | insert c s hc ih =>
    have simp := MsCell.indicatorA (K := K) (hf.measGt c)
    convert h.add _ _ (simp.map (c • ·)) (hf.map _) (h.smul c _ simp (ind _ (hf.measGt c))) ih using 1
    ext x
    by_cases hx:f x = c <;> simp [Set.indicator_apply, hx, hc]
/-- 化简得P f -/
theorem all {𝒢:Set (Set X)} (gen:gMemIdeal = .generateFrom 𝒢) (basic: ∀ E ∈ 𝒢, P (E.indicator 1)) {f:X → K}
    (hf:MsCell f):P f := by
  classical
  obtain ⟨c, hc⟩ := (hf.logLeRk.insert 0).exists_eq_range (Set.insert_nonempty _ _)
  refine h.lim f (fun n x => (((Finset.range n).image c:Finset K):Set K).indicator id (f x)) hf
    (fun n => hf.map _) (fun n => h.adjCl (fun _ => h.indicatorA gen basic) hf _) fun x => ?_
  obtain ⟨k, hk⟩:f x ∈ Set.range c := hc ▸ Set.mem_insert_of_mem _ ⟨x, rfl⟩
  filter_upwards [eventually_gt_atTop k] with n hn
  exact Set.indicator_of_mem (by simpa using ⟨k, hn, hk⟩) _
end ClA
/-- 改写得P f -/
theorem ClA.allSpace {P:(ℝ → K) → Prop} (h:ClA P) {D:Set ℝ} (hD:Dense D)
    (basic: ∀ a ∈ D, P ((Set.Ici a).indicator 1)) {f:ℝ → K} (hf:MsCell f):P f := by
  refine h.all (BorelSpace.measurable_eq.trans hD.borel_eq_generateFrom_Ico_mem) ?_ hf
  rintro _ ⟨a, ha, b, hb, -, rfl⟩
  rw [← Set.Ici_inter_Iio, ← Set.compl_Ici]
  exact h.eval24 measurableSet_Ici measurableSet_Ici.compl (basic a ha) (h.injNotRange measurableSet_Ici (basic b hb))
/-- 由单调性证极限为零 -/
theorem tendstoGtTop27 {M:FMS.{0} K} (C:MsSpaceCell X (M.Sub Unit)) {f:X → K} {g:ℕ → X → K} (hf:MsCell f)
    (hg: ∀ n, MsCell (g n)) (lim: ∀ x, ∀ᶠ n in atTop, g n x = f x) :
    Tendsto (fun n => FMS.rkLeMinpoly (add57 C (g n)-add57 C f)) atTop (𝓝 0) := by
  have := C.fin
  have measGt: ∀ n, MeasurableSet {x | g n x ≠ f x} := fun n => by
    simpa [Set.preimage] using ((hg n).map₂ hf (· ≠ ·)).measGt True
  have zero := tendsto_measure_of_tendsto_indicator_of_isFiniteMeasure (A := ∅) atTop C.ν measGt
    fun x => (lim x).mono fun n hn => by simp [hn]
  rw [measure_empty] at zero
  simp only [subEqReal (hg _) hf]
  exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp zero
end APF.PPM.IciIio
end
end

/- P.M89363 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.PPM
open RMA APF.ResGeo
variable {K:Type} [Field K] {M:FMS.{0} K}
namespace MatMod
variable (m:MatMod M)
/-- 选取满足条件的twoNeZeroSub -/
def twoNeZeroSub (k:ℕ):SASupp2 M := (m.exStepStab two_ne_zero k).choose
/-- 选取满足条件的stab16 -/
def stab16 (k:ℕ) (φ:mvMat M):mvMat M := ((m.twoNeZeroSub k).exSpanUniv fun i => (m.twoNeZeroSub k).π i*φ).choose
/-- 用上确界定义sub117 -/
def sub117 (k:ℕ) (S:M.Sub Unit):M.Sub Unit := ⨆ i, (S ⊓ (m.twoNeZeroSub k).oneLeRk i).sub3 ((m.twoNeZeroSub k).π i)
/-- 定义StabStep -/
def StabStep (φ φ₀:mvMat M):Prop :=
  (∀ a, Stab φ (m.up.step a)) ∧ Tendsto (fun k => FMS.rkLeMinpoly (m.stab16 k φ-φ₀)) atTop (𝓝 0)
/-- 要求群作用中极限为零 -/
def TendstoStep (x x₀:M.F):Prop :=
  ∀ a, Tendsto (fun k => RLat.rkDist (m.sub117 k (x.step a)) (x₀.step a)) atTop (𝓝 0)
variable {m} {φ ψ φ₀ mat953:mvMat M} {x y x₀ y₀:M.F} {S T:M.Sub Unit} {k:ℕ} {c:ℝ}
/-- 把π化为m.degMinpoly -/
private theorem twoNeZeroStepEq (m:MatMod M) (k:ℕ) (i:ℤ):(m.twoNeZeroSub k).π i = m.degMinpoly 2 k i :=
  (m.exStepStab two_ne_zero k).choose_spec.1 i
/-- 把oneLeRk化为阶梯值 -/
private theorem step69 (m:MatMod M) (k:ℕ) (i:ℤ):(m.twoNeZeroSub k).oneLeRk i = m.up.step (i/2^k) := by
  simpa [twoNeZeroSub] using (m.exStepStab two_ne_zero k).choose_spec.2.2.1 i
/-- 用阶梯值控制valStrictBd2 -/
private theorem stepBd59 (m:MatMod M) (k:ℕ) (i:ℤ):(m.twoNeZeroSub k).valStrictBd2 i ≤ m.degEv.step (-(i/2^k)) := by
  have lt:(m.twoNeZeroSub k).valStrictBd2 i = _ := (m.exStepStab two_ne_zero k).choose_spec.2.2.2 i
  exact lt.trans_le (iSup₂_le fun b hb => m.degEv.anti (by simpa using hb.le))
/-- 群作用中传递Stab条件 -/
private theorem stab8 (h: ∀ a, Stab φ (m.up.step a)) (k:ℕ) (i:ℤ):Stab φ ((m.twoNeZeroSub k).oneLeRk i) :=
  step69 m k i ▸ h _
/-- 验证群作用的Stab -/
private theorem stab23 (h:m.MsSetCell S) (k:ℕ) (i:ℤ):Stab ((m.twoNeZeroSub k).π i) S := twoNeZeroStepEq m k i ▸ stabA h _
/-- 按定义求m.stab16的值 -/
private theorem subEq3 (m:MatMod M) (k:ℕ) (φ:mvMat M):m.stab16 k φ = IciIio.stab16 (m.twoNeZeroSub k) φ := rfl
/-- 按定义求m.sub117的值 -/
private theorem stabEq3 (m:MatMod M) (k:ℕ) (S:M.Sub Unit):m.sub117 k S = IciIio.sub117 (m.twoNeZeroSub k) S := rfl
/-- 比较sub117在S和T处 -/
theorem iSupMonoSubmSysLe3 (h:S ≤ T):m.sub117 k S ≤ m.sub117 k T := IciIio.iSupMonoSubmSysLe3 (m.twoNeZeroSub k) h
/-- 核对sub117对秩的影响 -/
theorem monoMonotoneEq (S:M.Sub Unit):FMS.rank (m.sub117 k S) = FMS.rank S := IciIio.monoMonotoneEq (m.twoNeZeroSub k) S
/-- 群作用中有m.sub117 k S=S -/
theorem sE36 (h:m.MsSetCell S):m.sub117 k S = S := IciIio.sE36 (stab23 h k)
/-- 证明stab16保持乘法 -/
theorem mul320 (h: ∀ a, Stab φ (m.up.step a)) (h': ∀ a, Stab ψ (m.up.step a)) :
    m.stab16 k (φ*ψ) = m.stab16 k φ*m.stab16 k ψ := IciIio.mul320 (stab8 h k) (stab8 h' k)
/-- 用m.sub117控制sub3 -/
theorem subSupMonoLe (h: ∀ a, Stab φ (m.up.step a)) (S:M.Sub Unit) :
    (m.sub117 k S).sub3 (m.stab16 k φ) ≤ m.sub117 k (S.sub3 φ) := IciIio.subSupMonoLe (stab8 h k) S
/-- 化简得m.StabStep 1 1 -/
theorem StabStep.ackMem:m.StabStep 1 1 :=
  ⟨fun _ => Stab.ackMem _, by simp [subEq3, IciIio.one63, FMS.iffSubIffSub2.2 rfl]⟩
/-- 化简得m.StabStep 0 0 -/
private theorem StabStep.aevalIff:m.StabStep 0 0 :=
  ⟨fun _ => Stab.aevalIff _, by simp [subEq3, IciIio.stabEqZero, FMS.iffSubIffSub2.2 rfl]⟩
/-- 化简传递m.StabStep条件 -/
theorem StabStep.mul (h:m.StabStep φ φ₀) (h':m.StabStep ψ mat953):m.StabStep (φ*ψ) (φ₀*mat953) := by
  refine ⟨fun a => (h.1 a).mul (h'.1 a), squeeze_zero (fun _ => FMS.valNonneg36 _) (fun k => ?_)
    (by simpa using h.2.add h'.2)⟩
  have split:m.stab16 k φ*m.stab16 k ψ-φ₀*mat953 = (m.stab16 k φ-φ₀)*m.stab16 k ψ+φ₀*(m.stab16 k ψ-mat953) := by
    rw [sub_mul,mul_sub]; abel
  rw [mul320 h.1 h'.1, split]
  exact (FMS.addLeS _ _).trans (add_le_add (FMS.mulBd19 _ _).1 (FMS.mulBd19 _ _).2)
/-- 用addLeS推出m.StabStep -/
private theorem StabStep.add (h:m.StabStep φ φ₀) (h':m.StabStep ψ mat953):m.StabStep (φ+ψ) (φ₀+mat953) := by
  refine ⟨fun a => (h.1 a).add (h'.1 a), squeeze_zero (fun _ => FMS.valNonneg36 _) (fun k => ?_)
    (by simpa using h.2.add h'.2)⟩
  rw [subEq3, IciIio.add198, add_sub_add_comm]
  exact FMS.addLeS _ _
/-- 推出m.StabStep (c•φ) (c•φ₀) -/
private theorem StabStep.smul (c:K) (h:m.StabStep φ φ₀):m.StabStep (c • φ) (c • φ₀) := by
  refine ⟨fun a => (h.1 a).smul c, squeeze_zero (fun _ => FMS.valNonneg36 _) (fun k => ?_) h.2⟩
  rw [subEq3, IciIio.smulCommEq, ← smul_sub]
  exact IciIio.smsSubLe5 _ _
/-- 线性组合得m.StabStep φ φ₀ -/
private theorem StabStep.ecA {a a₀:ℕ → mvMat M} (h: ∀ n, m.StabStep (a n) (a₀ n)) (hφ: ∀ b, Stab φ (m.up.step b))
    (lim:Tendsto (fun n => FMS.rkLeMinpoly (a n-φ)) atTop (𝓝 0))
    (hTendstoGtSub:Tendsto (fun n => FMS.rkLeMinpoly (a₀ n-φ₀)) atTop (𝓝 0)):m.StabStep φ φ₀ := by
  refine ⟨hφ, tendsto_order.2 ⟨fun b hb => .of_forall fun _ => hb.trans_le (FMS.valNonneg36 _), fun ε hε => ?_⟩⟩
  have analyticAtEqEval:0 < ε/3 := by positivity
  obtain ⟨n, h₁, h₂⟩ := ((lim.eventually_lt_const analyticAtEqEval).and (hTendstoGtSub.eventually_lt_const analyticAtEqEval)).exists
  filter_upwards [(h n).2.eventually_lt_const analyticAtEqEval] with k hk
  have small:FMS.rkLeMinpoly (m.stab16 k φ-m.stab16 k (a n)) ≤ FMS.rkLeMinpoly (a n-φ) := by
    rw [IciIio.sub74, subEq3, subEq3, ← IciIio.subE81]
    exact IciIio.transEqLe (stab8 (fun b => ((h n).1 b).midFldGt (hφ b)) k)
  linarith [IciIio.leadBd2 (m.stab16 k φ) (m.stab16 k (a n)) φ₀, IciIio.leadBd2 (m.stab16 k (a n)) (a₀ n) φ₀]
/-- 化简得m.TendstoStep x x -/
theorem TendstoStep.zeroStab (h:m.DifferentiableIcc x):m.TendstoStep x x := fun a => by
  simpa only [sE36 (h a), RLat.valEqZero30] using tendsto_const_nhds
/-- 用阶梯值控制m.sub117 -/
private theorem stepBd47 (h:m.DifferentiableIcc x₀) (e:(APF.RMA.box x m.up) = (APF.RMA.box x₀ m.up)) (k:ℕ) (a:ℝ) :
    m.sub117 k (x.step a) ≤ x₀.step (a-1/2^k) := by
  refine iSup_le fun i => ?_
  have up:x.step a ⊓ (m.twoNeZeroSub k).oneLeRk i ≤ (APF.RMA.box x₀ m.up).step (a+i/2^k) := by
    rw [step69, ← e]
    exact L2F.stepBd3 _ _ _ _
  have keep := stab23 (m.topA.stepA h m.topA.constSmul (a+i/2^k)) k i
  have degEv := ((m.twoNeZeroSub k).leSupLeLe2 (lt_add_one i)).trans (stepBd59 m k _)
  refine (le_inf ((SMS.Sub.monotoneLLe _ up).trans keep) ((smsSubLe _ _).trans degEv)).trans ?_
  refine (L2F.stepBd3 _ _ _ _).trans (le_of_eq ?_)
  rw [m.topA.xId4 h]
  congr 1
  push_cast
  ring
/-- 由le_antisymm推得tendstoGtLog2 -/
private theorem tendstoGtLog2 (x:M.F) (a:ℝ) :
    Tendsto (fun k:ℕ => val (x.step (a-1/2^k))) atTop (𝓝 (val (x.step a))) := by
  have cellA:Tendsto (fun k:ℕ => a-1/2^k) atTop (𝓝 a) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2:ℝ)) (by norm_num) (by norm_num)).const_sub a
  have anti:Antitone fun k:ℕ => x.step (a-1/2^k) := fun j k h => x.anti (by gcongr; norm_num)
  have inf: ⨅ k:ℕ, x.step (a-1/2^k) = x.step a := by
    refine le_antisymm ?_ (le_iInf fun k => x.anti (sub_le_self _ (by positivity)))
    rw [x.left a]
    refine le_iInf₂ fun b hb => ?_
    obtain ⟨k, hk⟩ := (cellA.eventually_const_lt hb).exists
    exact iInf_le_of_le k (x.anti hk.le)
  exact inf ▸ CRL.tendstoGtTop6 anti
/-- 线性组合得m.TendstoStep x x₀ -/
theorem TendstoStep.limSubConst (h:m.DifferentiableIcc x₀) (law:x.rankMes = x₀.rankMes) (e:(APF.RMA.box x m.up) = (APF.RMA.box x₀ m.up)):m.TendstoStep x x₀ := by
  intro a
  have lim := ((tendstoGtLog2 x₀ a).sub_const (val (x₀.step a))).const_mul 2
  rw [sub_self, mul_zero] at lim
  refine squeeze_zero (fun _ => RLat.valNonneg8 _ _) (fun k => ?_) lim
  have len:val (m.sub117 k (x.step a)) = val (x₀.step a) :=
    (monoMonotoneEq _).trans (by rw [← FMS.subCardEq, ← L2F.rankstep, law, L2F.rankstep])
  have triA := RLat.relBd4 (m.sub117 k (x.step a)) (x₀.step (a-1/2^k)) (x₀.step a)
  rw [RLat.subE3 (stepBd47 h e k a), RLat.supInfCommEq (x₀.step (a-_)),
    RLat.subE3 (x₀.anti (sub_le_self a (by positivity))), len] at triA
  linarith
section stab30
variable (N:MatMod M) (a:ℝ)
/-- 验证indicator满足MsCell -/
private theorem iciIndicator3:MsCell ((Set.Ici a).indicator (1:ℝ → K)) := .indicatorA measurableSet_Ici
/-- 验证indicator满足MsCell -/
private theorem iioIndicator:MsCell ((Set.Iio a).indicator (1:ℝ → K)) := .indicatorA measurableSet_Iio
/-- 将积写作N.instMulIdCard值 -/
private theorem ici9 :
    N.instMulIdCard ((Set.Ici a).indicator 1)*N.instMulIdCard ((Set.Ici a).indicator 1) = N.instMulIdCard ((Set.Ici a).indicator 1) := by
  rw [instMulIdCard, ← addIdL (iciIndicator3 a) (iciIndicator3 a), ← Set.inter_indicator_one, Set.inter_self]
/-- 用阶梯值控制intgGtNorm -/
private theorem iciLeStep:intgGtNorm (1-N.instMulIdCard ((Set.Ici a).indicator 1)) ≤ N.degEv.step (-a) := by
  have compl:1-N.instMulIdCard ((Set.Ici a).indicator 1) = N.instMulIdCard ((Set.Iio a).indicator 1) := by
    rw [sub_eq_iff_eq_add', instMulIdCard, instMulIdCard, ← add89 (iciIndicator3 a) (iioIndicator a), ← Set.compl_Ici,
      Set.indicator_self_add_compl, addEqOne]
  rw [compl, ← N.iicEqStep, neg_neg, ← Set.inter_eq_right.2 (Set.Iio_subset_Iic_self (a := a)),
    Set.inter_indicator_one, instMulIdCard, addIdL (.indicatorA measurableSet_Iic) (iioIndicator a)]
  exact mulBd24 _ _
/-- 把intgGtNorm化为阶梯值 -/
private theorem iciEqStep3 (ha:N.up.rankMes {a} = 0) :
    intgGtNorm (1-N.instMulIdCard ((Set.Ici a).indicator 1)) = N.degEv.step (-a) := by
  refine FMS.aEqB4 (iciLeStep N a) ?_
  have idem:IsCompl (intgGtNorm _) (intgGtNorm _) := SMS.Sub.isComplSub (ici9 N a)
  have add := FMS.add64 idem
  rw [iciEqStep] at add
  linarith [FMS.add64 (N.topA.isComplMap ha)]
end stab30
/-- 构造m.StabStep所需见证 -/
private theorem StabStep.iciIndicator {N N₀:MatMod M} (h:N.DifferentiableIcc m.up) (up:m.TendstoStep N.up N₀.up) (degEv:m.TendstoStep N.degEv N₀.degEv)
    {a:ℝ} (ha:N₀.up.rankMes {a} = 0) :
    m.StabStep (N.instMulIdCard ((Set.Ici a).indicator 1)) (N₀.instMulIdCard ((Set.Ici a).indicator 1)) := by
  have adjLeSm := fun b => stabA (h b) ((Set.Ici a).indicator (1:ℝ → K))
  refine ⟨adjLeSm, squeeze_zero (fun _ => FMS.valNonneg36 _) (fun k => ?_) (by simpa using (up a).add (degEv (-a)))⟩
  refine (IciIio.subLeRel2 (ici9 N₀ a) _).trans (add_le_add ?_ ?_)
  · rw [iciEqStep, ← N.iciEqStep]
    exact (RLat.relBd3 (IciIio.topLe (stab8 adjLeSm k)) _).trans (IciIio.relBd10 _ _)
  · rw [iciEqStep3 N₀ a ha, subEq3, ← IciIio.one63 (m.twoNeZeroSub k), ← IciIio.subE81]
    refine (RLat.relBd3 ?_ _).trans (IciIio.relBd10 _ _)
    exact (IciIio.topLe (stab8 (fun b => (Stab.ackMem _).midFldGt (adjLeSm b)) k)).trans
      (iSupMonoSubmSysLe3 (iciLeStep N a))
/-- 用allSpace推出m.StabStep -/
theorem StabStep.instMulIdCard {N N₀:MatMod M} (h:N.DifferentiableIcc m.up) (up:m.TendstoStep N.up N₀.up) (degEv:m.TendstoStep N.degEv N₀.degEv) (f:ℝ → K) :
    m.StabStep (N.instMulIdCard f) (N₀.instMulIdCard f) := by
  by_cases hf:MsCell f
  · have closed:IciIio.ClA fun f:ℝ → K => m.StabStep (add57 N.framePre f) (add57 N₀.framePre f) :=
      { one := by simpa only [addEqOne] using StabStep.ackMem
        add := fun f g hf hg p q => by simpa only [add89 hf hg] using p.add q
        mul := fun f g hf hg p q => by simpa only [addIdL hf hg] using p.mul q
        smul := fun c f hf p => by simpa only [cellEq c hf] using p.smul c
        lim := fun f g hf hg p lim => StabStep.ecA p (fun b => stabA (h b) f)
          (IciIio.tendstoGtTop27 _ hf hg lim) (IciIio.tendstoGtTop27 _ hf hg lim) }
    have atoms:{a:ℝ | 0 < N₀.up.rankMes {a}}.Countable := Measure.countable_meas_level_set_pos measurable_id
    exact closed.allSpace (atoms.dense_compl ℝ) (fun a ha => StabStep.iciIndicator h up degEv (by simpa using ha)) hf
  · have zero: ∀ n:MatMod M, n.instMulIdCard f = 0 := fun n => (valEqZero317 n.framePre).choose_spec.2.2.2.2 f hf
    rw [zero, zero]
    exact StabStep.aevalIff
/-- 化简证极限为零 -/
private theorem StabStep.tendstoGt39 (h:m.StabStep φ φ₀) {S₀:M.Sub Unit}
    (hS:Tendsto (fun k => RLat.rkDist (m.sub117 k S) S₀) atTop (𝓝 0)) :
    Tendsto (fun k => RLat.rkDist (L := M.Sub Unit) ((m.sub117 k S).sub3 (m.stab16 k φ)) (S₀.sub3 φ₀)) atTop (𝓝 0) := by
  refine squeeze_zero (fun _ => RLat.valNonneg8 _ _) (fun k => ?_) (by simpa using (h.2.const_mul 2).add hS)
  refine (RLat.relBd4 _ ((m.sub117 k S).sub3 φ₀) _).trans (add_le_add ?_ (IciIio.subLeCard _ _ _))
  simpa using FMS.subLeCard (m.stab16 k φ) φ₀ (m.sub117 k S)
/-- 由同余性传递m.TendstoStep条件 -/
theorem TendstoStep.mvPE {u u₀:(mvMat M)ˣ} (h:m.StabStep u.1 u₀.1) (h':m.StabStep u⁻¹.1 u₀⁻¹.1) (hx:m.TendstoStep x x₀) :
    m.TendstoStep (sgSub u • x) (sgSub u₀ • x₀) := fun a =>
  (h.tendstoGt39 (hx a)).congr fun k => by
    rw [sgEqStep, sgEqStep, stabEq3, stabEq3, subEq3,
      IciIio.mulUnitsEq (stab8 h.1 k) (stab8 h'.1 k)]
/-- 推出LocSm2 φ₀ x₀ y₀ c -/
theorem tendstoGtForall (h:m.StabStep φ φ₀) (hx:m.TendstoStep x x₀) (hy:m.TendstoStep y y₀) (s:LocSm2 φ x y c) :
    LocSm2 φ₀ x₀ y₀ c := fun a =>
  RLat.xLeY2 (h.tendstoGt39 (hx a)) (hy (a-c))
    (.of_forall fun _ => (subSupMonoLe h.1 _).trans (iSupMonoSubmSysLe3 (s a)))
/-- 推出SuccH x₀ y₀ c -/
theorem ofForall2 (hx:m.TendstoStep x x₀) (hy:m.TendstoStep y y₀) (s:SuccH x y c):SuccH x₀ y₀ c :=
  ⟨fun a => RLat.xLeY2 (hx a) (hy (a-c)) (.of_forall fun _ => iSupMonoSubmSysLe3 (s.1 a)),
    fun a => RLat.xLeY2 (hy a) (hx (a-c)) (.of_forall fun _ => iSupMonoSubmSysLe3 (s.2 a))⟩
end MatMod
end APF.PPM
end
end

/- P.M10939 -/
section
open scoped BigOperators
noncomputable section
namespace APF.PPM.WittGeo.EvalQ
open FMS SMS
variable {R:Type} [CommRing R]
section LocalObjects
variable {M:SMS.{0} R} {κ:Type} [Fintype κ] {A B:M.Sub κ}
/-- 选取X满足等价条件 -/
theorem inrIff12 (t:Matrix κ κ M.saEnd) (B:M.Sub κ): ∃ X:M.Sub ((Unit ⊕ Unit) × κ), ∀ x,
    x ∈ X.1 ↔ (fun k => x (.inr (), k))-linProj t (fun k => x (.inl (), k)) ∈ B.1 := by
  classical
  refine ⟨(B.sub53 (Matrix.fromCols (-t) 1)).comap
    (selA R (Sum.elim (fun k => (.inl (), k)) fun k => (.inr (), k))), fun x => Sub.comapSmIff2.trans ?_⟩
  refine iff_of_eq (congrArg (· ∈ B.1) (funext fun k => ?_))
  simp [sum15, Fintype.sum_sum_type, Matrix.one_apply, apply_ite, ite_apply, sub_eq_neg_add]
/-- 选取g实现g.1等式 -/
theorem sm32 (hBA:B ≤ A) (t:Matrix κ κ M.saEnd) (hA:A.sub34 t ≤ A) (hB:B.sub34 t ≤ B) :
    ∃ g:(SMS.sNeMass A B hBA).saEnd, ∀ x:A.1,
      g.1 (Submodule.Quotient.mk x) = Submodule.Quotient.mk ⟨linProj t x.1, hA ⟨x.1, x.2, rfl⟩⟩ := by
  let g:Module.End R (SMS.sNeMass A B hBA).W :=
    Submodule.mapQ _ _ ((linProj t).restrict fun x hx => hA ⟨x, hx, rfl⟩) fun x hx => hB ⟨x.1, hx, rfl⟩
  obtain ⟨X, hX⟩ := inrIff12 t B
  have mvPIffEval:B.mvPIffEval (Unit ⊕ Unit) ≤ X := fun x hx =>
    (hX x).2 (B.1.sub_mem (Sub.subIff7.1 hx _) (hB ⟨_, Sub.subIff7.1 hx _, rfl⟩))
  have lift:sub58 (sub67 hBA X) = X ⊓ A.mvPIffEval _ := by
    rw [exSubInjEq, sup_eq_left.2 (le_inf mvPIffEval (MapIffInf.subIffLe hBA))]
  refine ⟨⟨g, _, (sub67 hBA X).2, fun y => ?_⟩, fun _ => rfl⟩
  obtain ⟨x, rfl⟩ := AppSubTh.idealBd2 (hBA := hBA) y
  refine (AppSubTh.smIff24 (hBA := hBA) x).trans ?_
  rw [lift]
  refine (and_iff_left (Sub.subIff7.2 fun i => (x i).2)).trans ((hX _).trans ?_)
  exact (Submodule.Quotient.eq (B.1.comap A.1.subtype) (x := x (.inr ()))
    (y := ⟨linProj t (x (.inl ())).1, hA ⟨_, (x (.inl ())).2, rfl⟩⟩)).symm
end LocalObjects
variable {M:FMS.{0} R} {b a:M.Sub Unit} (h:b ≤ a)
/-- 通过mk构造idlInc -/
abbrev idlInc (x:a.1):(M.relDistinctSubmSys b a h).toSMS.W := Submodule.Quotient.mk x
/-- idlInc h x为零的判据 -/
theorem idealIncIff {x:a.1}:idlInc h x = 0 ↔ x.1 ∈ b.1 := Submodule.Quotient.mk_eq_zero _
/-- 用存在性刻画y -/
theorem idealIncIff3 {S:M.Sub Unit} (hS:S ≤ a) {y:Unit → (M.relDistinctSubmSys b a h).toSMS.W} :
    y ∈ (sub31 h Unit S).1 ↔ ∃ x:a.1, x.1 ∈ S.1 ∧ y = fun _ => idlInc h x := by
  have key: ∀ x:a.1, (fun _ => idlInc h x) ∈ (sub31 h Unit S).1 ↔ x.1 ∈ (S ⊔ b).1 := fun x => by
    refine (AppSubTh.smIff24 (hBA := h) (S := sub31 h Unit S) fun _ => x).trans
      ((MapIffInf.maxIdealIff2 (T := sub31 h Unit S) (x := x.1)).symm.trans ?_)
    rw [MapIffInf.symmEqSubEq, Sub.nId, Sub.nId, inf_eq_left.2 hS]
  constructor
  · intro hy
    obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _ (y ())
    obtain rfl:y = fun _ => idlInc h x := funext fun _ => hx.symm
    obtain ⟨s, hs, z, hz, e⟩ := Submodule.mem_sup.1 ((key x).1 hy)
    refine ⟨⟨s, hS hs⟩, hs, funext fun _ => (Submodule.Quotient.eq _).2 ?_⟩
    change x.1-s ∈ b.1
    rwa [← e, add_sub_cancel_left]
  · rintro ⟨x, hx, rfl⟩
    exact (key x).2 (Submodule.mem_sup_left hx)
/-- 要求g.1 (idlInc h x)=idlInc h y -/
def IdealInc (f:M.toSMS.saEnd) (g:(M.relDistinctSubmSys b a h).toSMS.saEnd):Prop :=
  ∀ x y:a.1, (fun k => f.1 (x.1 k)) = y.1 → g.1 (idlInc h x) = idlInc h y
/-- 逐点得∃g,IdealInc h f g -/
theorem exActMat (f:M.toSMS.saEnd) (ha:a.sub3 f ≤ a) (hb:b.sub3 f ≤ b): ∃ g, IdealInc h f g := by
  have act: ∀ x:Unit → M.toSMS.W, linProj (Matrix.of fun _ _:Unit => f) x = fun k => f.1 (x k) := fun x => by
    funext k
    simp [sum15]
  obtain ⟨g, hg⟩ := sm32 h (Matrix.of fun _ _:Unit => f)
    (by rintro _ ⟨x, hx, rfl⟩; exact act x ▸ ha ⟨x, hx, rfl⟩) (by rintro _ ⟨x, hx, rfl⟩; exact act x ▸ hb ⟨x, hx, rfl⟩)
  exact ⟨g, fun x y e => (hg x).trans (congrArg (idlInc h) (Subtype.ext ((act x.1).trans e)))⟩
/-- 用外延性得g=g' -/
theorem gE29 {g g':(M.relDistinctSubmSys b a h).toSMS.saEnd} (e: ∀ x, g.1 (idlInc h x) = g'.1 (idlInc h x)):g = g' :=
  Subtype.ext (LinearMap.ext fun y => by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    exact e x)
/-- 用外延性验证IdealInc -/
theorem algMapA29 (r:R):IdealInc h (algebraMap R _ r) (algebraMap R _ r) := fun x y e => by
  obtain rfl:r • x = y := Subtype.ext e
  rfl
namespace IdealInc
variable {h} {f f':M.toSMS.saEnd} {g g':(M.relDistinctSubmSys b a h).toSMS.saEnd}
/-- 按定义，把g.1化为idlInc -/
theorem apply (hg:IdealInc h f g) (ha:a.sub3 f ≤ a) (x:a.1) :
    g.1 (idlInc h x) = idlInc h ⟨fun k => f.1 (x.1 k), ha ⟨x.1, x.2, rfl⟩⟩ := hg _ _ rfl
/-- 商与分次中有g=g' -/
theorem isomorphicA (hg:IdealInc h f g) (hg':IdealInc h f g') (ha:a.sub3 f ≤ a):g = g' :=
  gE29 h fun x => (hg.apply ha x).trans (hg'.apply ha x).symm
/-- 推出IdealInc h (f*f') (g*g') -/
theorem mul (hg:IdealInc h f g) (hg':IdealInc h f' g') (ha':a.sub3 f' ≤ a):IdealInc h (f*f') (g*g') :=
  fun x y e => (congrArg g.1 (hg'.apply ha' x)).trans (hg _ y e)
/-- 按定义得IdealInc h (f+f') (g+g') -/
theorem add (hg:IdealInc h f g) (hg':IdealInc h f' g') (ha:a.sub3 f ≤ a) (ha':a.sub3 f' ≤ a) :
    IdealInc h (f+f') (g+g') := fun x y e => by
  obtain rfl:(⟨fun k => f.1 (x.1 k), ha ⟨x.1, x.2, rfl⟩⟩:a.1)+⟨fun k => f'.1 (x.1 k), ha' ⟨x.1, x.2, rfl⟩⟩ = y :=
    Subtype.ext e
  exact congrArg₂ (· + ·) (hg.apply ha x) (hg'.apply ha' x)
/-- 双向比较，把sub3化为sub31 -/
theorem subLEq (hg:IdealInc h f g) (ha:a.sub3 f ≤ a) {S:M.Sub Unit} (hS:S ≤ a) :
    (sub31 h Unit S).sub3 g = sub31 h Unit (S.sub3 f) := by
  have hfSAux:S.sub3 f ≤ a := ((Sub.galConnectionSub f).monotone_l hS).trans ha
  refine le_antisymm ?_ fun y hy => ?_
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨x, hx, rfl⟩ := (idealIncIff3 h hS).1 hz
    exact (idealIncIff3 h hfSAux).2 ⟨_, ⟨x.1, hx, rfl⟩, funext fun _ => hg.apply ha x⟩
  · obtain ⟨z, ⟨x, hx, e⟩, rfl⟩ := (idealIncIff3 h hfSAux).1 hy
    exact ⟨_, (idealIncIff3 h hS).2 ⟨⟨x, hS hx⟩, hx, rfl⟩, funext fun _ => hg ⟨x, hS hx⟩ z e⟩
/-- 按定义得g=0↔a.sub3 f≤b -/
theorem iffGE (hg:IdealInc h f g) (ha:a.sub3 f ≤ a):g = 0 ↔ a.sub3 f ≤ b := by
  constructor
  · rintro rfl _ ⟨x, hx, rfl⟩
    exact (idealIncIff h).1 (hg.apply ha ⟨x, hx⟩).symm
  · exact fun l => gE29 h fun x => (hg.apply ha x).trans ((idealIncIff h).2 (l ⟨x.1, x.2, rfl⟩))
end IdealInc
end APF.PPM.WittGeo.EvalQ
end
end

/- Q.M19258 -/
section
noncomputable section
namespace WVD
namespace XEqX
open MvPolynomial
open scoped Polynomial
section Theta
variable {σ k:Type*} [CommRing k] [Nontrivial k] [DecidableEq σ]
/-- 指定变量的代数求值 -/
def eval4 (v:σ):MvPolynomial σ k →ₐ[k] (MvPolynomial σ k)[X] :=
  aeval fun u => if u = v then Polynomial.X else Polynomial.C (X u)
omit [Nontrivial k] in
/-- 将eval4值化为Polynomial.X -/
theorem eval390 (v:σ):eval4 (k := k) v (X v) = Polynomial.X := by simp [eval4]
omit [Nontrivial k] in
/-- 对f归纳得(eval4 v f).eval (X v)=f -/
theorem evalEqF (v:σ) (f:MvPolynomial σ k):(eval4 v f).eval (X v) = f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [eval4, Polynomial.algebraMap_apply]
  | add f g hf hg => rw [map_add, Polynomial.eval_add, hf, hg]
  | mul_X f u hf =>
    rw [map_mul, Polynomial.eval_mul, hf]
    simp only [eval4, aeval_X]
    split_ifs with h <;> simp [h]
omit [Nontrivial k] in
/-- 归纳得eval4 v g=Polynomial.C g -/
theorem evalEqPoly3 {v:σ} {s:Set σ} (hvAux:v ∉ s) {g:MvPolynomial σ k}
    (hg:g ∈ supported k s):eval4 v g = Polynomial.C g := by
  rw [supported_eq_adjoin_X] at hg
  induction hg using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨u, hu, rfl⟩ := hx
    have:u ≠ v := fun h => hvAux (h ▸ hu)
    simp [eval4, this]
  | algebraMap r => simp [eval4, Polynomial.algebraMap_apply]
  | add x y _ _ hx hy => rw [map_add, hx, hy, Polynomial.C_add]
  | mul x y _ _ hx hy => rw [map_mul, hx, hy, Polynomial.C_mul]
/-- 要求P.coeff r∈S -/
def Coeff15 (S:Subalgebra k (MvPolynomial σ k)) (P:(MvPolynomial σ k)[X]):Prop :=
  ∀ r, P.coeff r ∈ S
variable {S:Subalgebra k (MvPolynomial σ k)} {P Q:(MvPolynomial σ k)[X]}
omit [Nontrivial k] [DecidableEq σ] in
/-- 改写得Coeff15 S (P+Q) -/
theorem Coeff15.add (hP:Coeff15 S P) (hQ:Coeff15 S Q):Coeff15 S (P+Q) := fun r => by
  rw [Polynomial.coeff_add]; exact S.add_mem (hP r) (hQ r)
omit [Nontrivial k] [DecidableEq σ] in
/-- 改写得Coeff15 S (P-Q) -/
theorem Coeff15.midFldGt (hP:Coeff15 S P) (hQ:Coeff15 S Q):Coeff15 S (P-Q) := fun r => by
  rw [Polynomial.coeff_sub]; exact S.sub_mem (hP r) (hQ r)
omit [Nontrivial k] [DecidableEq σ] in
/-- 改写得Coeff15 S (P*Q) -/
theorem Coeff15.mul (hP:Coeff15 S P) (hQ:Coeff15 S Q):Coeff15 S (P*Q) := fun r => by
  rw [Polynomial.coeff_mul]; exact S.sum_mem fun x _ => S.mul_mem (hP _) (hQ _)
omit [Nontrivial k] [DecidableEq σ] in
/-- 分类得Coeff15 S (Polynomial.C a) -/
theorem Coeff15.C {a:MvPolynomial σ k} (ha:a ∈ S):Coeff15 S (Polynomial.C a) := fun r => by
  rw [Polynomial.coeff_C]; split_ifs
  · exact ha
  · exact S.zero_mem
omit [Nontrivial k] [DecidableEq σ] in
/-- 分类得Coeff15 S (Polynomial.X^m) -/
theorem Coeff15.polyMvP16 (m:ℕ):Coeff15 S (Polynomial.X^m) := fun r => by
  rw [Polynomial.coeff_X_pow]; split_ifs
  · exact S.one_mem
  · exact S.zero_mem
omit [Nontrivial k] [DecidableEq σ] in
/-- 化简得Coeff15 S Polynomial.X -/
theorem Coeff15.X:Coeff15 S Polynomial.X := by
  simpa using Coeff15.polyMvP16 (S := S) 1
omit [Nontrivial k] [DecidableEq σ] in
/-- 用mul_mem推出Coeff15 -/
theorem Coeff15.derivPS (hP:Coeff15 S P):Coeff15 S (Polynomial.derivative P) := fun r => by
  rw [Polynomial.coeff_derivative]
  exact S.mul_mem (hP _) (S.add_mem (S.natCast_mem r) S.one_mem)
/-- 用X推出Coeff15 -/
theorem coeffCondSupp {v:σ} {s:Set σ} {f:MvPolynomial σ k} (hf:f ∈ supported k s) :
    Coeff15 (supported k (s \ {v})) (eval4 v f) := by
  rw [supported_eq_adjoin_X] at hf
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨u, hu, rfl⟩ := hx
    by_cases h:u = v
    · simp only [eval4, aeval_X, h, ite_true]; exact Coeff15.X
    · simp only [eval4, aeval_X, h, ite_false]
      exact Coeff15.C (X_mem_supported.mpr ⟨hu, h⟩)
  | algebraMap r =>
    rw [AlgHom.commutes, Polynomial.algebraMap_apply]
    exact Coeff15.C (Subalgebra.algebraMap_mem _ r)
  | add x y _ _ hx hy => rw [map_add]; exact hx.add hy
  | mul x y _ _ hx hy => rw [map_mul]; exact hx.mul hy
omit [Nontrivial k] in
/-- 化简得eval4 v (P.eval (X v))=P -/
theorem evalEqP4 {v:σ} {s:Set σ} (hvAux:v ∉ s) (hP:Coeff15 (supported k s) P) :
    eval4 v (P.eval (X v)) = P := by
  calc eval4 v (P.eval (X v))
      = eval4 v (∑ r ∈ Finset.range (P.natDegree+1), P.coeff r*X v^r) := by
        rw [Polynomial.eval_eq_sum_range]
    _ = ∑ r ∈ Finset.range (P.natDegree+1), Polynomial.C (P.coeff r)*Polynomial.X^r := by
        simp only [map_sum, map_mul, map_pow, evalEqPoly3 hvAux (hP _), eval390]
    _ = P := P.as_sum_range_C_mul_X_pow.symm
omit [Nontrivial k] in
/-- 改写得P=0 -/
theorem pEqZero4 {v:σ} {s:Set σ} (hvAux:v ∉ s) (hP:Coeff15 (supported k s) P)
    (h:P.eval (X v) = 0):P = 0 := by
  rw [← evalEqP4 hvAux hP, h, map_zero]
end Theta
section Dc
variable {k A:Type*} [CommRing k] [CommRing A] [Algebra k A]
/-- 用系数和定义suppEqUpdate -/
def suppEqUpdate (δ:Derivation k A A) (P:A[X]):A[X] :=
  ∑ r ∈ Finset.range (P.natDegree+1), Polynomial.monomial r (δ (P.coeff r))
/-- 分类，将系数写作δ值 -/
theorem coeff59 (δ:Derivation k A A) (P:A[X]) (r:ℕ):(suppEqUpdate δ P).coeff r = δ (P.coeff r) := by
  classical
  simp only [suppEqUpdate, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finsupp.single_apply]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by simp at h; omega), map_zero]
/-- 环化简，将δ化为和 -/
theorem eval126 (δ:Derivation k A A) (P:A[X]) (x:A) :
    δ (P.eval x) = (suppEqUpdate δ P).eval x+(Polynomial.derivative P).eval x*δ x := by
  have hd:Polynomial.derivative P = ∑ r ∈ Finset.range (P.natDegree+1),
      Polynomial.C (P.coeff r*r)*Polynomial.X^(r-1) := by
    conv_lhs => rw [P.as_sum_range_C_mul_X_pow]
    simp only [map_sum, Polynomial.derivative_C_mul_X_pow]
  rw [Polynomial.eval_eq_sum_range, hd, suppEqUpdate]
  simp only [map_sum, Polynomial.eval_finsetSum, Polynomial.eval_monomial, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, Finset.sum_mul,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Derivation.leibniz, Derivation.leibniz_pow]
  simp only [smul_eq_mul, nsmul_eq_mul]
  ring
end Dc
end XEqX
end WVD
end
end

/- P.M21395 -/
section
namespace ExpBd
/-- 逐项比较估计和的上界 -/
private theorem sumBd199 {α:Type} (pl:List α) (c a b a' b':α → ℝ)
    (t δ:ℝ) (hc: ∀ f ∈ pl, 0 ≤ c f)
    (hab: ∀ f ∈ pl, |a f-t*a' f| ≤ δ ∧ |b f-t*b' f| ≤ δ) :
    (pl.map fun f => c f*(a f+b f)).sum ≤
      t*(pl.map fun f => c f*(a' f+b' f)).sum+2*δ*(pl.map c).sum := by
  rw [← List.sum_map_mul_left, ← List.sum_map_mul_left, ← List.sum_map_add]
  refine List.sum_le_sum fun f hf => ?_
  obtain ⟨ha, hb⟩ := hab f hf
  have h:a f+b f ≤ t*(a' f+b' f)+2*δ := by
    linarith [(abs_le.mp ha).2, (abs_le.mp hb).2]
  linarith [mul_le_mul_of_nonneg_left h (hc f hf)]
/-- 用α+β控制两项之差 -/
theorem relAbsLe {L₁ L₂:Type} [Lattice L₁] [APF.RLat L₁] [Lattice L₂] [APF.RLat L₂]
    (a b:L₁) (a' b':L₂) (α β:ℝ)
    (ha: |APF.RLat.val a-APF.RLat.val a'| ≤ α)
    (hab: |APF.RLat.val (a ⊓ b)-APF.RLat.val (a' ⊓ b')| ≤ β) :
    |APF.RLat.rel a b-APF.RLat.rel a' b'| ≤ α+β := by
  rw [abs_le] at ha hab ⊢
  unfold APF.RLat.rel
  constructor <;> linarith [ha.1, ha.2, hab.1, hab.2]
/-- 用和控制积 -/
theorem sumBd127 {α:Type} (pl:List α) (c a b a' b':α → ℝ) (γ R R' e δ:ℝ)
    (_hδ:0 ≤ δ) (hc: ∀ f ∈ pl, 0 ≤ c f) (hR: |R-R'| ≤ δ)
    (hab: ∀ f ∈ pl, |a f-a' f| ≤ δ ∧ |b f-b' f| ≤ δ)
    (h:((pl.map c).sum-γ)*R ≤ (pl.map fun f => c f*(a f+b f)).sum+e) :
    ((pl.map c).sum-γ)*R' ≤ (pl.map fun f => c f*(a' f+b' f)).sum +
      (e+(|(pl.map c).sum-γ| + 2*(pl.map c).sum)*δ) := by
  have hs := sumBd199 pl c a b a' b' 1 δ hc (by simpa using hab)
  have hD:((pl.map c).sum-γ)*(R'-R) ≤ |(pl.map c).sum-γ| * δ := by
    rw [abs_sub_comm] at hR
    exact (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hR (abs_nonneg _))
  linarith
/-- 化简得0≤(pl.map c).sum≤k*b -/
theorem sumNonneg3 {α:Type} (pl:List α) (c:α → ℝ) (k:ℕ) (b:ℝ)
    (hk:pl.length ≤ k) (hb:0 ≤ b) (hc: ∀ f ∈ pl, 0 ≤ c f ∧ c f ≤ b) :
    0 ≤ (pl.map c).sum ∧ (pl.map c).sum ≤ k*b := by
  have h := List.sum_le_length_nsmul (pl.map c) b (by simpa using fun f hf => (hc f hf).2)
  rw [List.length_map, nsmul_eq_mul] at h
  exact ⟨List.sum_nonneg (by simpa using fun f hf => (hc f hf).1),
    h.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hb)⟩
/-- 层级中J为正 -/
theorem jPos {q:ℕ} {J:ℝ} (hq:q.Prime) (hJA:0 ≤ J)
    (real60:(q:ℝ) ≤ 2*J^10):0 < J := by
  refine hJA.lt_of_ne' fun h0 => ?_
  subst h0
  norm_num at real60
  exact Nat.not_prime_zero (real60 ▸ hq)
end ExpBd
end
