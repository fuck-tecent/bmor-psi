import Conjectures.Goldbach.AlreadRationalRadical.GeodesicRankLimits

/-! 对带符号的坐标乘积进行分解，并通过矩阵和权函数限制其取值。
Project 11, Apache 2.0. Adapted for 4.36. Alpöge, anonymous collaborator and Claude. Readable edition by Andrew V. Sutherland. -/
/-- 保留投影的依赖参数类型。 -/
private abbrev projectionType52 {T:Sort*} (_:T) := T

/- P.M74047 -/
section
namespace APF.DCB
open Finset hPow7 Classical
noncomputable section
variable {K X V W ι α:Type} [CommRing K]
/-- 按条件分段定义adjTop -/
def adjTop (p:Prop):K := if p then 1 else 0
/-- 由同余性求adjTop的值 -/
lemma indep5 (p:Prop) [Decidable p]:(adjTop p:K) = if p then 1 else 0 := by
  unfold adjTop; congr
/-- 化简证adjTop为一 -/
@[simp] lemma one4:(adjTop True:K) = 1 := by simp [adjTop]
/-- 化简证adjTop为零 -/
@[simp] lemma valEqZero75:(adjTop False:K) = 0 := by simp [adjTop]
/-- 分类，将积写作adjTop值 -/
lemma mul11 (p q:Prop):(adjTop p*adjTop q:K) = adjTop (p ∧ q) := by
  by_cases p <;> by_cases q <;> simp [*]
/-- 化简证adjTop p:K为零 -/
lemma valEqZero9 {p:Prop} (h: ¬ p):(adjTop p:K) = 0 := by simp [h]
/-- 化简证adjTop p:K为一 -/
lemma one2 {p:Prop} (h:p):(adjTop p:K) = 1 := by simp [h]
/-- 改写证p:K换成q不改变adjTop -/
lemma propextExactsEq {p q:Prop} (h:p ↔ q):(adjTop p:K) = adjTop q := by rw [propext h]
/-- 反证传递p条件 -/
lemma prodIndep {p:Prop} (h:(adjTop p:K) ≠ 0):p := by by_contra hp; simp [hp] at h
variable [Fintype X] [Fintype V] [Fintype W]
/-- 把连乘化为adjTop -/
lemma prodId (p:X → Prop):(∏ i, adjTop (p i):K) = adjTop (∀ i, p i) := by
  simp only [indep5, prod_boole]; congr 1; simp
/-- 化简得∑i,adjTop (a=i)*f i=f a -/
@[simp] lemma sumEqP (a:X) (f:X → K): ∑ i, adjTop (a = i)*f i = f a := by simp [indep5]
/-- 化简得∑i,adjTop (i=a)*f i=f a -/
@[simp] lemma sum4 (a:X) (f:X → K): ∑ i, adjTop (i = a)*f i = f a := by simp [indep5]
/-- 分类，将求和化为adjTop p -/
lemma sum19 [Fintype α] {Q:α → Prop} {p:Prop} (h1: ∀ a, Q a → p)
    (h2:p → ∃! a, Q a): ∑ a, (adjTop (Q a):K) = adjTop p := by
  by_cases hp:p
  · obtain ⟨a, ha, hu⟩ := h2 hp
    rw [Fintype.sum_eq_single a fun b hb => by simp [mt (hu b) hb]]; simp [*]
  · simp [hp, fun a => mt (h1 a) hp]
/-- 把求和化为连乘 -/
lemma sum8 {X:V → Type} [∀ v, Fintype (X v)] (F: ∀ v, X v → K) :
    ∑ y: ∀ v, X v, ∏ v, F v (y v) = ∏ v, ∑ y, F v y := (Fintype.prod_sum F).symm
/-- 按定义，将W展开为连乘 -/
lemma prodEqSum_2 {U:ι → Type} [Fintype ι] [∀ i, Fintype (U i)] (F: ∀ i, (U i → W) → K) :
    ∑ u:(Σ i, U i) → W, ∏ i, F i (fun j => u ⟨i, j⟩) = ∏ i, ∑ u, F i u := by
  rw [Fintype.prod_sum]
  exact Fintype.sum_equiv (Equiv.piCurry fun _ _ => W) _ _ fun _ => rfl
/-- 按定义，把求和化为二重和 -/
lemma inlEqSum {U U':Type} [Fintype U] [Fintype U'] (F:(U ⊕ U' → W) → K) :
    ∑ u, F u = ∑ u, ∑ v, F (Sum.elim u v) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow _ _ W).symm _ _ fun _ => rfl).symm
/-- 反证，将积展开为求和 -/
lemma range6 {Y A:Type} [Fintype Y] [Fintype A] (d:A) (pl:X → Y) (hp:pl.Injective)
    (F:(X → A) → K) :
    ∑ a:Y → A, adjTop (∀ y, (¬ ∃ x, pl x = y) → a y = d)*F (fun x => a (pl x)) = ∑ a, F a := by
  refine (Fintype.sum_of_injective (fun a => Function.extend pl a fun _ => d) (fun a b h => ?_)
    _ _ (fun a ha => ?_) fun a => ?_).symm
  · ext x; simpa [hp.extend_apply] using congrFun h (pl x)
  · by_contra hNeA
    refine ha ⟨fun x => a (pl x), funext fun y => ?_⟩
    by_cases hy: ∃ x, pl x = y
    · obtain ⟨x, rfl⟩ := hy; exact hp.extend_apply ..
    · exact (Function.extend_apply' _ _ _ hy).trans (prodIndep (left_ne_zero_of_mul hNeA) y hy).symm
  · rw [propextExactsEq (iff_true_intro fun y hy => Function.extend_apply' _ _ _ hy)]
    simp [hp.extend_apply]
/-- 按定义核对a条件 -/
lemma sumEquivEquivGt {S Λ:Type} [Fintype S] [Fintype Λ] (F:(X → S × Λ → W) → K) :
    ∑ a, F a = ∑ a:X × S → Λ → W, F fun x l => a (x, l.1) l.2 :=
  Fintype.sum_equiv ⟨fun a y l => a y.1 (y.2, l), fun a x l => a (x, l.1) l.2, fun _ => rfl,
    fun _ => rfl⟩ _ _ fun _ => rfl
/-- 将V展开为求和 -/
lemma sum10 {A B:Type} [Fintype A] [Fintype B] (f:(A → B → V) → K) :
    ∑ u:A × B → V, f (fun a b => u (a, b)) = ∑ u, f u := (Equiv.curry A B V).sum_comp f
/-- 要求存在s使w=s -/
def SignExacts (w:K):Prop := ∃ s:SignType, w = s
/-- 分类证adjTop p:K满足SignExacts -/
lemma SignExacts.adjTop (p:Prop):SignExacts (adjTop p:K) := by
  by_cases h:p
  exacts [⟨1, by simp [h]⟩, ⟨0, by simp [h]⟩]
/-- 化简证1:K满足SignExacts -/
lemma SignExacts.ackMem:SignExacts (1:K) := ⟨1, by simp⟩
/-- 化简证0:K满足SignExacts -/
lemma SignExacts.aevalIff:SignExacts (0:K) := ⟨0, by simp⟩
/-- 化简证-1:K满足SignExacts -/
lemma SignExacts.signInd:SignExacts (-1:K) := ⟨-1, by simp⟩
/-- 按定义证s:K满足SignExacts -/
lemma SignExacts.coe (s:SignType):SignExacts (s:K) := ⟨s, rfl⟩
/-- 化简得SignExacts (a*b) -/
lemma SignExacts.mul {a b:K} (h:SignExacts a) (h':SignExacts b):SignExacts (a*b) :=
  let ⟨s, e⟩ := h; let ⟨t, e'⟩ := h'; ⟨s*t, by simp [e, e']⟩
/-- 连乘保持SignExacts -/
lemma SignExacts.inlMemInr {f:X → K} (h: ∀ i, SignExacts (f i)):SignExacts (∏ i, f i) :=
  Finset.prod_induction _ _ (fun _ _ => SignExacts.mul) SignExacts.ackMem fun i _ => h i
/-- 分类传递SignExacts条件 -/
lemma SignExacts.computableGt2 {p:Prop} {_:Decidable p} {a b:K} (h:SignExacts a) (h':SignExacts b):SignExacts (if p then a else b) := by
  split_ifs <;> assumption
end
end APF.DCB
end

/- P.M77116 -/
section
namespace APF.DCB
open Finset hPow7 Classical
open MulSec (zMod)
open W (F)
open Comp (CompH)
open Fintype (card)
noncomputable section
/-- 组合a与mat55等结构 -/
class Val.{u} : Type (u+1) where
  a:ℕ
  mat55:Type
  [fin:Fintype mat55]
  var:mat55 → ℕ
  φ:mat55 → (Fin a → F) → SignType × ℤ
/-- 为@Val.fin给出projectionType52 -/
instance gi791x20x0:projectionType52 @Val.fin := @Val.fin
/-- 以0为首项构造aevalEqZero_2 -/
abbrev Val.aevalEqZero_2:Val := ⟨0, Empty, nofun, nofun⟩
/-- 要求二进循环中传递lo条件 -/
def Val.SrLam (V:Val) (D lo hi:ℕ):Prop := ∀ t:V.mat55, lo ≤ V.var t ∧ V.var t < hi ∧ ∀ v, |(V.φ t v).2| ≤ D
/-- 要求存在t满足各项条件 -/
def Val.SrcIffTgt (V:Val) (i:ℕ) {κ:Type} (ψ:(κ → F) → SignType × ℤ):Prop :=
  ∃ (t:V.mat55) (e:κ ↪ Fin V.a), V.var t = i ∧ ∀ v, V.φ t v = ψ fun k => v (e k)
/-- 要求V'.SrcIffTgt (V.var t) (V.φ t) -/
def Val.Le (V V':Val):Prop := ∀ t:V.mat55, V'.SrcIffTgt (V.var t) (V.φ t)
section
variable [V:Val]
/-- 取NumRk4为Fin 3 ⊕ Fin V.a -/
abbrev NumRk4 := Fin 3 ⊕ Fin V.a
/-- 按两类分支定义MatOver -/
abbrev MatOver := ((Fin 3 → F) → SignType) ⊕ V.mat55 × (F → F) × (Fin V.a → F → F)
/-- 由f.elim构造ev -/
def MatOver.ev (f:MatOver) (v:NumRk4 → F):sm3 :=
  f.elim (fun s => (s fun t => v (.inl t):SignType)) fun c =>
    if c.2.1 (v (.inl 0)) = 1 then mono (V.var c.1) (V.φ c.1 fun k => c.2.2 k (v (.inr k))) else 1
/-- 要求存在A满足有界条件 -/
def sm14 {ι:Type} (s:ℕ) (Φ:(ι → F) → sm3):Prop :=
  ∃ (A addSubgroupLam:Type) (_:Fintype A) (_:Fintype addSubgroupLam) (arg:addSubgroupLam → NumRk4 → ι ⊕ A) (rel:addSubgroupLam → MatOver),
    card A ≤ s ∧ card addSubgroupLam ≤ s ∧ ∀ x, Φ x = ∑ a:A → F, ∏ c, (rel c).ev fun t => Sum.elim x a (arg c t)
/-- 要求存在A满足有界条件 -/
def sa7 {T:ℕ} {ι:Type} (s:ℕ) (Θ:(zMod T → ι → F) → sm3):Prop :=
  ∃ (A addSubgroupLam:Type) (_:Fintype A) (_:Fintype addSubgroupLam) (arg:addSubgroupLam → NumRk4 → zMod T × (ι ⊕ A)) (rel:addSubgroupLam → MatOver),
    card A ≤ s ∧ card addSubgroupLam ≤ s ∧ ∀ x, Θ x = ∑ u:zMod T → A → F, ∏ g, ∏ c, (rel c).ev fun t =>
      Sum.elim (x (g+(arg c t).1)) (u (g+(arg c t).1)) (arg c t).2
/-- 要求存在D满足有界条件 -/
def StarCastGtH {T:ℕ} {ι I:Type} (s α:ℕ) (Φ:I → (zMod T → ι → F) → sm3):Prop :=
  ∃ (D:Type) (_:Fintype D) (Θ:(zMod T → D ⊕ ι → F) → sm3) (d:I → zMod T → D → F), card D ≤ α ∧ sa7 s Θ ∧
    ∀ i x, Θ (fun g => Sum.elim (d i g) (x g)) = Φ i x
/-- 验证二进循环的StarCastGtH -/
abbrev ArgH {T:ℕ} {ι:Type} (s α:ℕ) (Φ:(zMod T → ι → F) → sm3):Prop := StarCastGtH s α fun _:Unit => Φ
/-- 取sm6为zMod l→F -/
abbrev sm6 (l:ℕ) := zMod l → F
/-- 验证二进循环的sm14 -/
def smPoly {ι:Type} {l:ℕ} (s:ℕ) (f:(ι → sm6 l) → sm3):Prop :=
  sm14 s fun x:ι × zMod l → F => f fun i p => x (i, p)
end
/-- 定义SmVal -/
abbrev SmVal {ι:Type} (s:ℕ) (Φ:(ι → F) → sm3):Prop := @sm14.{0} Val.aevalEqZero_2 ι s Φ
/-- 验证二进循环的SmVal -/
def sm4 {ι κ:Type} (s:ℕ) (g:(ι → F) → κ → F):Prop :=
  SmVal s fun x:ι ⊕ κ → F => adjTop ((fun k => x (.inr k)) = g fun i => x (.inl i))
end
end APF.DCB
end

/- P.M14130 -/
section
namespace APF.DCB
open Finset hPow7 Classical
open W (F)
noncomputable section
/-- 用映射定义midFldGt -/
def MatOver.midFldGt [V:Val] (f:MatOver) (φ:NumRk4 → F → F):MatOver :=
  f.map (fun s v => s fun t => φ (.inl t) (v t)) fun c =>
    (c.1, fun a => c.2.1 (φ (.inl 0) a), fun k a => c.2.2 k (φ (.inr k) a))
/-- 分情形，将ev写作f.ev值 -/
lemma MatOver.evalE16 [V:Val] (f:MatOver) (φ:NumRk4 → F → F) (v:NumRk4 → F) :
    (f.midFldGt φ).ev v = f.ev fun t => φ t (v t) := by
  cases f <;> rfl
/-- 选取f实现MatOver.ev等式 -/
lemma MatOver.exliftA {V V':Val} (h:V.Le V') (f: @MatOver V) :
    ∃ (f': @MatOver V') (r: @NumRk4 V' → @NumRk4 V), ∀ v, @MatOver.ev V' f' (fun t => v (r t)) = @MatOver.ev V f v := by
  rcases f with s | ⟨t, gate, lit⟩
  · exact ⟨.inl s, Sum.elim .inl fun _ => .inl 0, fun v => rfl⟩
  · obtain ⟨t', e, hvar, hφ⟩ := h t
    refine ⟨.inr (t', gate, Function.extend e lit fun _ => id),
      Sum.elim .inl (Function.extend e .inr fun _ => .inl 0), fun v => ?_⟩
    simp only [MatOver.ev, Sum.elim_inl, Sum.elim_inr, hvar, hφ, e.injective.extend_apply]
/-- 核验二进循环中的Le -/
lemma Val.valA4 (V:Val):Val.aevalEqZero_2.Le V := fun t => t.elim
end
end APF.DCB
end

/- P.M25273 -/
section
namespace APF.DCB
open Finset hPow7 Classical
open MulSec (zMod)
open W (F)
open Comp (CompH fldNorm valLeOne kId powLt injA sumE)
open Fintype (card)
noncomputable section
variable [V₀:Val]
omit V₀ in
/-- 将adjTop化为积 -/
lemma smEqMul (p q:Prop):(adjTop (p ∧ q):sm3) = adjTop p*adjTop q := (mul11 ..).symm
omit V₀ in
/-- 将adjTop展开为连乘 -/
lemma smEqProd {J:Type} [Fintype J] (p:J → Prop):(adjTop (∀ j, p j):sm3) = ∏ j, adjTop (p j) := (prodId ..).symm
omit V₀ in
/-- 将求和化为adjTop q -/
lemma smSmGt5.sumEqP {A} [Fintype A] {p:A → Prop} {q:Prop} (a:A) (h: ∀ b, p b ↔ b = a ∧ q) :
    ∑ b, (adjTop (p b):sm3) = adjTop q := by
  simp only [h, smEqMul]
  rw [sum_eq_single a (fun b _ hb => by simp [adjTop, hb]) (by simp)]; simp [adjTop]
variable {ι κ:Type} {s s':ℕ} {Φ Ψ:(ι → F) → sm3}
omit V₀ in
/-- 逐点，把求和化为二重和 -/
lemma smSmGt5.sumEqElim5 {A B:Type} [Fintype A] [Fintype B] (f:(A ⊕ B → F) → sm3) :
    ∑ u, f u = ∑ a, ∑ b, f (Sum.elim a b) := by
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow _ _ _) _ _ fun u => by
    congr 1; funext i; cases i <;> rfl
namespace sm14
/-- 二进循环中有sm14 s' Ψ -/
lemma mono (h:sm14 s Φ) (hs:s ≤ s') (e: ∀ x, Φ x = Ψ x):sm14 s' Ψ :=
  let ⟨A, C, a, c, d, f, g, i, j⟩ := h
  ⟨A, C, a, c, d, f, g.trans hs, i.trans hs, fun x => e x ▸ j x⟩
/-- 逐项传递sm14条件 -/
lemma comp (h:sm14 s Φ) {g:(κ → F) → ι → F} (hg: ∀ i, CompH fun x => g x i):sm14 s fun x => Φ (g x) := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := h
  choose r φ e using hg
  refine ⟨A, C, _, _, fun c t => (arg c t).map r id,
    fun c => (rel c).midFldGt fun t => Sum.elim φ (fun _ => id) (arg c t), h1, h2, fun x => (h3 _).trans ?_⟩
  simp only [MatOver.evalE16]
  refine sum_congr rfl fun a _ => prod_congr rfl fun c _ => congrArg _ (funext fun t => ?_)
  cases arg c t
  exacts [e _ _, rfl]
/-- 构造sm14所需见证 -/
lemma val {f g k:(ι → F) → F} (hf:CompH f) (hg:CompH g) (hk:CompH k) (p:F → F → F → sm3)
    (hp: ∀ a b c, SignExacts (p a b c) := by (intros; repeat' first | exact SignExacts.adjTop _ | exact SignExacts.ackMem | exact SignExacts.aevalIff | exact SignExacts.signInd | exact SignExacts.coe _ | assumption | apply SignExacts.computableGt2 | apply SignExacts.mul)):sm14 1 fun x => p (f x) (g x) (k x) := by
  choose q hq using hp
  refine comp (Φ := fun v:Fin 3 → F => p (v 0) (v 1) (v 2)) (g := fun x => ![f x, g x, k x])
    ⟨Empty, Unit, inferInstance, inferInstance, fun _ => Sum.elim .inl fun _ => .inl 0,
      fun _ => .inl fun v => q (v 0) (v 1) (v 2), by simp, by simp, fun x => ?_⟩
    fun i => by fin_cases i <;> assumption
  simp [MatOver.ev, hq]
/-- 构造sm14所需见证 -/
lemma matEqEval [Nonempty ι] {i:ℕ} {ψ:(κ → F) → SignType × ℤ} (h:V₀.SrcIffTgt i ψ) {g:(ι → F) → κ → F}
    (hg: ∀ k, CompH (g · k)):sm14 1 fun x => DCB.mono i (ψ (g x)) := by
  obtain ⟨t, e, hvar, hφ⟩ := h
  choose r φ hr using hg
  let i₀:ι := Classical.arbitrary ι
  refine ⟨Empty, Unit, inferInstance, inferInstance,
    fun _ => Sum.elim (fun _ => .inl i₀) fun k => .inl (Function.extend e r (fun _ => i₀) k),
    fun _ => .inr (t, fun _ => 1, Function.extend e φ fun _ => id), by simp, by simp, fun x => ?_⟩
  simp [MatOver.ev, hvar, hφ, e.injective.extend_apply, ← hr]
omit V₀ in
/-- 由sum_congr推得lift' -/
lemma lift' {V V':Val} (h:V.Le V') (H: @sm14 V _ s Φ): @sm14 V' _ s Φ := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := H
  choose uniformBounds_27 r e using fun c => MatOver.exliftA h (rel c)
  refine ⟨A, C, _, _, fun c t => arg c (r c t), uniformBounds_27, h1, h2, fun x => (h3 x).trans ?_⟩
  exact sum_congr rfl fun a _ => prod_congr rfl fun c _ => (e c _).symm
/-- 二进循环中有sm14 s Φ -/
lemma lift (H:SmVal s Φ):sm14 s Φ := lift' (Val.valA4 V₀) H
/-- 验证二进循环的sm14 -/
lemma ackMem {f g k:(ι → F) → F} (hf:CompH f) (hg:CompH g) (hk:CompH k) (p:F → F → F → Prop) :
    sm14 1 fun x => adjTop (p (f x) (g x) (k x)) := val hf hg hk fun a b c => adjTop (p a b c)
/-- 逐项证求和保持sm14 -/
lemma prodCard {J:Type} [Fintype J] {s:J → ℕ} {Φ:J → (ι → F) → sm3} (h: ∀ j, sm14 (s j) (Φ j)) :
    sm14 (∑ j, s j) fun x => ∏ j, Φ j x := by
  choose A C i1A i3A arg rel h1 h2 h3 using h
  refine ⟨Σ j, A j, Σ j, C j, inferInstance, inferInstance,
    fun c t => (arg c.1 c.2 t).map id (Sigma.mk c.1), fun c => rel c.1 c.2,
    by simpa using sum_le_sum fun j _ => h1 j, by simpa using sum_le_sum fun j _ => h2 j, fun x => ?_⟩
  simp only [h3, Fintype.prod_sum, Fintype.prod_sigma]
  refine Fintype.sum_equiv (Equiv.piCurry fun j (_:A j) => F).symm _ _ fun a =>
    prod_congr rfl fun j _ => prod_congr rfl fun c _ => congrArg _ (funext fun t => ?_)
  cases arg j c t <;> rfl
/-- 由单调性证sm14对积的封闭性 -/
lemma mul (h:sm14 s Φ) (h':sm14 s' Ψ):sm14 (s+s') fun x => Φ x*Ψ x :=
  (prodCard (J := Bool) (s := fun b => cond b s s') (Φ := fun b => cond b Φ Ψ) fun b => by cases b <;> assumption).mono
    (by simp) fun x => by simp
/-- 由单调性传递sm14条件 -/
lemma depGt {p q:(ι → F) → Prop} (h:sm14 s fun x => adjTop (p x)) (h':sm14 s' fun x => adjTop (q x)) :
    sm14 (s+s') fun x => adjTop (p x ∧ q x) := (h.mul h').mono le_rfl fun _ => (smEqMul _ _).symm
/-- 由单调性传递sm14条件 -/
lemma all {J:Type} [Fintype J] {p:J → (ι → F) → Prop} (h: ∀ j, sm14 s fun x => adjTop (p j x)) :
    sm14 (Fintype.card J*s) fun x => adjTop (∀ j, p j x) := (prodCard h).mono (by simp) fun _ => (smEqProd _).symm
/-- 逐项证求和保持sm14 -/
lemma mprA {B:Type} [Fintype B] {Φ:(ι ⊕ B → F) → sm3} (h:sm14 s Φ) :
    sm14 (Fintype.card B+s) fun x => ∑ b:B → F, Φ (Sum.elim x b) := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := h
  refine ⟨B ⊕ A, C, inferInstance, _, fun c t => Equiv.sumAssoc _ _ _ (arg c t), rel,
    by simpa using h1, by omega, fun x => ?_⟩
  simp only [h3, smSmGt5.sumEqElim5]
  refine sum_congr rfl fun b _ => sum_congr rfl fun a _ => prod_congr rfl fun c _ => congrArg _ (funext fun t => ?_)
  rcases arg c t with (_ | _) | _ <;> rfl
/-- 由单调性传递sm14条件 -/
lemma elim {B:Type} [Fintype B] {p:(ι ⊕ B → F) → Prop} {q:(ι → F) → Prop}
    (h:sm14 s fun x => adjTop (p x)) (f:(ι → F) → B → F) (e: ∀ x b, p (Sum.elim x b) ↔ b = f x ∧ q x) :
    sm14 (Fintype.card B+s) fun x => adjTop (q x) := h.mprA.mono le_rfl fun x => smSmGt5.sumEqP _ (e x)
end sm14
/-- 由sum_congr推得smGt7 -/
lemma smSmGt5.smGt7 (n:ℕ): ∀ {ι:Type} {a b:(ι → F) → Fin n → F} {ci co:(ι → F) → F}, (∀ i, CompH fun x => a x i) →
    (∀ i, CompH fun x => b x i) → CompH ci → CompH co →
    sm14 (5*n+1) fun x => adjTop (co x = 1 ↔ fldNorm (a x) < fldNorm (b x) ∨ fldNorm (a x) = fldNorm (b x) ∧ ci x = 1) := by
  induction n with
  | zero => exact fun _ _ hi ho => (sm14.ackMem ho hi hi fun o i _ => o = 1 ↔ i = 1).mono le_rfl fun x => by simp [sumE]
  | succ n ih =>
    intro ι a b ci co ha hb hi ho
    have v: ∀ t, CompH fun x:ι ⊕ Bool → F => x (.inr t) := fun t => CompH.exHt _
    refine (((sm14.ackMem (v false) ((ha 0).suppAlg Sum.inl) ((hb 0).suppAlg Sum.inl) fun e p q => e = p+q).depGt
      (((sm14.ackMem (v false) (v true) (hi.suppAlg Sum.inl) fun e c i => e = 0 → c = i).depGt
        (sm14.ackMem (v false) (v true) ((hb 0).suppAlg Sum.inl) fun e c q => e = 1 → c = q)).depGt
      (ih (a := fun x i => a (fun j => x (.inl j)) i.succ) (b := fun x i => b (fun j => x (.inl j)) i.succ)
        (fun i => (ha _).suppAlg Sum.inl) (fun i => (hb _).suppAlg Sum.inl) (v true) (ho.suppAlg Sum.inl)))).elim
      (fun x t => cond t (if a x 0 = b x 0 then ci x else b x 0) (a x 0+b x 0)) fun x u => ?_).mono
      (by simp; omega) fun _ => rfl
    have e: ∀ c:Fin (n+1) → F, fldNorm c = (c 0).val+2*fldNorm fun i => c i.succ := fun c => by
      simp only [sumE, Fin.sum_univ_succ, mul_sum, Fin.val_succ, pow_succ, Fin.val_zero, pow_zero, mul_one]
      congr 1; exact sum_congr rfl fun i _ => by ring
    simp only [Sum.elim_inl, Sum.elim_inr, e (a x), e (b x), funext_iff, Bool.forall_bool, cond]
    generalize (fldNorm fun i => a x i.succ) = A, (fldNorm fun i => b x i.succ) = B, a x 0 = p, b x 0 = q, ci x = i,
      u false = y, u true = z
    have k: ∀ p q i y z:F, y = p+q ∧ (y = 0 → z = i) ∧ (y = 1 → z = q) ↔
      y = p+q ∧ z = if p = q then i else q := by decide
    have k2A: ∀ p q i:F, (if p = q then i else q) = 1 ↔ p.val < q.val ∨ p.val = q.val ∧ i = 1 := by decide
    rw [← and_assoc, k]
    refine and_congr_right fun h => iff_congr Iff.rfl ?_
    have := ZMod.val_lt p; have := ZMod.val_lt q
    rw [h.2, k2A]
    by_cases hi:i = 1 <;> simp only [hi, and_true, and_false, or_false] <;> omega
/-- 构造sm14所需见证 -/
lemma sm14.xLeExp2 [Nonempty ι] {n n'} {a b:(ι → F) → Fin n → F} {a' b':(ι → F) → Fin n' → F}
    (ha: ∀ i, CompH fun x => a x i) (hb: ∀ i, CompH fun x => b x i) (ha': ∀ i, CompH fun x => a' x i)
    (hb': ∀ i, CompH fun x => b' x i):sm14 (5*(n+n')+3) fun x =>
      adjTop (fldNorm (a x)*2^n'+fldNorm (a' x) < fldNorm (b x)*2^n'+fldNorm (b' x)) := by
  refine (((smSmGt5.smGt7 n' (fun i => (ha' i).suppAlg Sum.inl) (fun i => (hb' i).suppAlg Sum.inl) (CompH.const 0)
    (CompH.exHt (.inr ()))).depGt (smSmGt5.smGt7 n (fun i => (ha i).suppAlg Sum.inl) (fun i => (hb i).suppAlg Sum.inl)
    (CompH.exHt (.inr ())) (CompH.const 1))).elim (fun x _ => Comp.adjTop (fldNorm (a' x) < fldNorm (b' x))) fun x u => ?_).mono
    (by simp; omega) fun _ => rfl
  simp only [Sum.elim_inl, Sum.elim_inr, zero_ne_one, and_false, or_false, true_iff, funext_iff, Unique.forall_iff]
  have k:(u () = 1 ↔ fldNorm (a' x) < fldNorm (b' x)) ↔ u () = Comp.adjTop (fldNorm (a' x) < fldNorm (b' x)) :=
    ⟨fun h => by rw [← h, Comp.indep5], fun h => by rw [h]; simp [Comp.adjTop]⟩
  rw [← k]
  refine and_congr_right fun h => ?_
  have := powLt (a' x); have := powLt (b' x)
  rw [h]
  show fldNorm (a x) < fldNorm (b x) ∨ fldNorm (a x) = fldNorm (b x) ∧ fldNorm (a' x) < fldNorm (b' x) ↔ _
  rcases lt_trichotomy (fldNorm (a x)) (fldNorm (b x)) with l | l | l
  · have := Nat.mul_le_mul_right (2^n') (Nat.succ_le_of_lt l)
    rw [Nat.succ_mul] at this; omega
  · rw [l]; omega
  · have := Nat.mul_le_mul_right (2^n') (Nat.succ_le_of_lt l)
    rw [Nat.succ_mul] at this; omega
omit V₀ in
/-- 二进循环中有adjTop (a=1)=a -/
lemma aE14 (a:F):adjTop (a = 1) = a := Comp.indep5 a
/-- 用存在性刻画sm14 -/
lemma relGtElim:sm14 s Φ ↔ ∃ (A addSubgroupLam:Type) (_:Fintype A) (_:Fintype addSubgroupLam) (arg:addSubgroupLam → NumRk4 → ι ⊕ A)
    (rel:addSubgroupLam → MatOver), card A ≤ s ∧ card addSubgroupLam ≤ s ∧
    ∀ x, Φ x = ∑ a:A → F, ∏ c, (rel c).ev fun t => Sum.elim x a (arg c t) := Iff.rfl
/-- 由单调性得sm14 s' Φ -/
lemma sm27 (h:sm14 s Φ) (hs:s ≤ s'):sm14 s' Φ := h.mono hs fun _ => rfl
/-- 由单调性得sm14 s Ψ -/
lemma sm40 (h:sm14 s Φ) (e: ∀ x, Ψ x = Φ x):sm14 s Ψ := h.mono le_rfl fun x => (e x).symm
/-- 二进循环中传递sm14条件 -/
lemma smGt5 (h:sm14 s Φ) (r:ι → κ):sm14 s fun x => Φ fun i => x (r i) := h.comp fun _ => CompH.exHt _
/-- 验证二进循环的sm14 -/
lemma smGt2 {f g k:(ι → F) → F} (hf:CompH f) (hg:CompH g) (hk:CompH k) (p:F → F → F → Prop) :
    sm14 1 fun x => adjTop (p (f x) (g x) (k x)) := sm14.ackMem hf hg hk p
/-- 化简证连乘保持sm14 -/
lemma smGtProd {J:Type} [Fintype J] {Φ:J → (ι → F) → sm3} (h: ∀ j, sm14 s (Φ j)) :
    sm14 (Fintype.card J*s) fun x => ∏ j, Φ j x := sm27 (sm14.prodCard h) (by simp)
/-- 二进循环中传递sm14条件 -/
lemma smGt3 {p q:(ι → F) → Prop} (h:sm14 s fun x => adjTop (p x)) (h':sm14 s' fun x => adjTop (q x)) :
    sm14 (s+s') fun x => adjTop (p x ∧ q x) := sm14.depGt h h'
/-- 二进循环中传递sm14条件 -/
lemma smGt {J:Type} [Fintype J] {p:J → (ι → F) → Prop} (h: ∀ j, sm14 s fun x => adjTop (p j x)) :
    sm14 (Fintype.card J*s) fun x => adjTop (∀ j, p j x) := sm14.all h
/-- 求和保持sm14 -/
lemma smCard {B:Type} [Fintype B] {Φ:(ι ⊕ B → F) → sm3} (h:sm14 s Φ) :
    sm14 (Fintype.card B+s) fun x => ∑ b:B → F, Φ (Sum.elim x b) := h.mprA
/-- 二进循环中传递sm14条件 -/
lemma smGt6 {B:Type} [Fintype B] {p:(ι ⊕ B → F) → Prop} {q:(ι → F) → Prop}
    (h:sm14 s fun x => adjTop (p x)) (f:(ι → F) → B → F)
    (e: ∀ x b, p (Sum.elim x b) ↔ b = f x ∧ q x):sm14 (Fintype.card B+s) fun x => adjTop (q x) :=
  sm14.elim h f e
/-- 二进循环中传递sm14条件 -/
lemma sm4.use [Fintype κ] {g:(ι → F) → κ → F} (h:sm4 s g) {Φ:(ι ⊕ κ → F) → sm3} (h':sm14 s' Φ) :
    sm14 (Fintype.card κ+(s+s')) fun x => Φ (Sum.elim x (g x)) :=
  sm40 (smCard ((sm14.lift h).mul h')) fun x => (sum4 (g x) fun b => Φ (Sum.elim x b)).symm
/-- 用基数定义rkLeMinpoly -/
def rkLeMinpoly {J:Type} [Fintype J] (S:J → Prop) (j:J):ℕ :=
  #{i | S i ∧ Fintype.equivFin J i < Fintype.equivFin J j}
/-- 按条件分段定义smGtAct -/
def smGtAct {J V:Type} [Fintype J] [Zero V] (S:J → Prop) (v:J → V) (i:ℕ):V :=
  if h: ∃ j, S j ∧ rkLeMinpoly S j = i then v h.choose else 0
section
variable {J V:Type} [Fintype J] [Zero V] {S:J → Prop} {v:J → V} {i j:J}
omit V₀ in
/-- 用基数控制rkLeMinpoly -/
lemma cardLtFinLt (h:S j):rkLeMinpoly S j < #{j | S j} :=
  card_lt_card ⟨fun i hi => by simp at hi ⊢; exact hi.1, fun hh => by simpa [h] using @hh j⟩
omit V₀ in
/-- 反证得i=j -/
lemma iEqJ (h:S i) (h':S j) (e:rkLeMinpoly S i = rkLeMinpoly S j):i = j := by
  have k: ∀ i j, S i → Fintype.equivFin J i < Fintype.equivFin J j → rkLeMinpoly S i < rkLeMinpoly S j := fun i j h l =>
    card_lt_card ⟨fun a ha => by simp at ha ⊢; exact ⟨ha.1, ha.2.trans l⟩,
      fun hh => by simpa [h, l] using @hh i⟩
  rcases lt_trichotomy (Fintype.equivFin J i) (Fintype.equivFin J j) with l | l | l
  exacts [absurd e (k _ _ h l).ne, (Equiv.injective _) l, absurd e (k _ _ h' l).ne']
omit V₀ in
/-- 化简得∃j,S j∧rkLeMinpoly S j=n -/
lemma nId5 {n:ℕ} (h:n < #{j | S j}): ∃ j, S j ∧ rkLeMinpoly S j = n := by
  have := surj_on_of_inj_on_of_card_le (s := {j | S j}) (t := range #{j | S j}) (fun j _ => rkLeMinpoly S j)
    (fun a ha => mem_range.2 (cardLtFinLt (by simpa using ha)))
    (fun a b ha hb => iEqJ (by simpa using ha) (by simpa using hb)) (by simp) n (mem_range.2 h)
  simpa [eq_comm] using this
omit V₀ in
/-- 按定义，将smGtAct值化为v j -/
lemma difPosNegEq (h:S j):smGtAct S v (rkLeMinpoly S j) = v j := by
  have: ∃ i, S i ∧ rkLeMinpoly S i = rkLeMinpoly S j := ⟨j, h, rfl⟩
  rw [smGtAct, dite_eq_left this, iEqJ this.choose_spec.1 h this.choose_spec.2]
omit V₀ in
/-- 整数运算得smGtAct S v n=0 -/
lemma valEqZero180 {n:ℕ} (h: #{j | S j} ≤ n):smGtAct S v n = 0 :=
  dite_eq_right fun ⟨_, a, b⟩ => by have := cardLtFinLt a; omega
end
end
end APF.DCB
end

/- P.M73922 -/
section
namespace APF.DCB
open Finset hPow7 Classical
open MulSec (zMod)
open W (F)
open Comp (CompH fldNorm valLeOne kId powLt injA sumE)
open Fintype (card)
noncomputable section
variable [Val]
/-- 验证二进循环的CompH -/
def SmTag:Prop := ∀ (ι:Type) (s:ℕ) (Φ:(ι → F) → sm3) (b:(ι → F) → F), CompH b → sm14 s Φ →
  sm14 (10*s) fun x => if b x = 1 then Φ x else 1
/-- 验证幂满足card -/
def TagCard:Prop := ∀ (ι J smEnd Kv:Type) [Fintype J] [Fintype smEnd] [Fintype Kv] (σ:ℕ)
  (tag:(ι → F) → J → smEnd → F) (val:(ι → F) → J → Kv → F), card J ≤ 2^σ →
  (∀ j k, CompH (tag · j k)) → (∀ j k, CompH (val · j k)) →
  sm14 (1000*card J*(card smEnd+card Kv+1)*(σ+1)^2) fun x =>
    adjTop (∀ j j', tag x j = tag x j' → val x j = val x j')
/-- 要求存在Θ满足各项条件 -/
def TagCard2:Prop := ∀ (ι J smEnd Kv:Type) [Fintype J] [Fintype smEnd] [Fintype Kv] (σ T:ℕ) (ad:Fin T → ι)
  (tag:(ι → F) → J → smEnd → F) (val:(ι → F) → J → Kv → F), card J ≤ 2^σ →
  (∀ j k, CompH (tag · j k)) → (∀ j k, CompH (val · j k)) → ∃ Θ:(zMod T → ι → F) → sm3,
  sa7 (1000*card J*(card smEnd+card Kv+1)*(σ+T+1)^2) Θ ∧ ∀ x, (∀ g i, x g (ad i) = g i) →
    Θ x = adjTop (∀ g j g' j', tag (x g) j = tag (x g') j' → val (x g) j = val (x g') j')
/-- 验证和满足card -/
def HtOneIdeal:Prop := ∀ (ι J Kv:Type) [Fintype J] [Fintype Kv] (σ n:ℕ) (act:(ι → F) → J → F)
  (val:(ι → F) → J → Kv → F) (out:(ι → F) → Fin n → Kv → F), card J+n ≤ 2^σ →
  (∀ j, CompH (act · j)) → (∀ j k, CompH (val · j k)) → (∀ j k, CompH (out · j k)) →
  sm14 (10^5*(card J+n)*(card Kv+σ+1)*(σ+1)^2) fun x =>
    adjTop (∀ i:Fin n, out x i = smGtAct (act x · = 1) (val x) i)
/-- 二进循环中s对和的封闭性 -/
def CardSm2:Prop := ∀ (P:Type) [Fintype P] (T s σ:ℕ), s+card P+T < 2^σ → 3 ≤ T →
  ∃ (D:Type) (_:Fintype D) (Θ:(zMod T → D ⊕ P → F) → sm3),
    card D ≤ 100*(s+card P+1)*(σ+T+1) ∧ sa7 (10^6*(s+card P+1)*(σ+T+1)^3) Θ ∧
    ∀ Φ:(zMod T × P → F) → sm3, SmVal (s*2^T) Φ → ∃ d:zMod T → D → F,
      ∀ x:zMod T → P → F, Θ (fun g => Sum.elim (d g) (x g)) = Φ fun p => x p.1 p.2
/-- 要求MonoArg含mono及loc -/
structure MonoArg:Prop where
  mono: ∀ {T ι s s'} {Θ:(zMod T → ι → F) → sm3}, sa7 s Θ → s ≤ s' → sa7 s' Θ
  loc: ∀ {T ι s} {Φ:(ι → F) → sm3}, sm14 s Φ → sa7 s fun x:zMod T → ι → F => ∏ g, Φ (x g)
  mul: ∀ {T ι s s'} {Θ carrierA:(zMod T → ι → F) → sm3}, sa7 s Θ → sa7 s' carrierA → sa7 (s+s') fun x => Θ x*carrierA x
  add: ∀ {T ι s s'} {Θ carrierA:(zMod T → ι → F) → sm3}, sa7 s Θ → sa7 s' carrierA →
    sa7 (10*(s+s')+T+1) fun x => Θ x+carrierA x
  sum: ∀ {T ι B s} [Fintype B] {Θ:(zMod T → ι ⊕ B → F) → sm3}, sa7 s Θ →
    sa7 (card B+s) fun x => ∑ b:zMod T → B → F, Θ fun g => Sum.elim (x g) (b g)
  comp: ∀ {T ι κ s} {Θ:(zMod T → ι → F) → sm3} {f:(κ → F) → ι → F}, sa7 s Θ → (∀ i, CompH (f · i)) →
    sa7 s fun x => Θ fun g => f (x g)
  pc: ∀ {T ι s} {Θ:(zMod T → ι → F) → sm3}, sa7 s Θ →
    sm14 (2^T*s) fun x:zMod T × ι → F => Θ fun g i => x (g, i)
variable {ι κ:Type} {s s' T:ℕ}
/-- 由单调性验证sm14 -/
lemma oneGt:sm14 s fun _:ι → F => 1 :=
  (sm14.prodCard (J := Empty) (s := fun _ => 0) (Φ := fun _ _ => 0) nofun).mono (by simp) fun _ => by simp
/-- 由elim_inl推得sm136 -/
lemma sm136 (n:ℕ): ∀ {ι:Type} (a:(ι → F) → Fin n → F) (o:(ι → F) → F) (f:(Fin n → F) → sm3),
    (∀ y, SignExacts (f y)) → (∀ i, CompH (a · i)) → CompH o →
    ∃ s, s+4 ≤ 5*2^n ∧ sm14 s fun x => if o x = 1 then f (a x) else 1 := by
  induction n with
  | zero =>
    intro ι a o f hf _ ho
    exact ⟨1, by simp, sm40 (sm14.val ho ho ho (fun u _ _ => if u = 1 then f 0 else 1)
      fun _ _ _ => (hf 0).computableGt2 .ackMem) fun x => by rw [Subsingleton.elim (a x) 0]⟩
  | succ n ih =>
    intro ι a o f hf ha ho
    have v: ∀ t, CompH fun x:ι ⊕ F → F => x (.inr t) := fun t => CompH.exHt _
    have k := fun c:F => ih (fun x i => a (fun j => x (.inl j)) i.succ) _
      (fun y => f (Fin.cons c y)) (fun _ => hf _) (fun i => (ha _).suppAlg Sum.inl) (v c)
    obtain ⟨s0, h0, mvPA⟩ := k 0
    obtain ⟨s1, h1, k1A⟩ := k 1
    refine ⟨_, ?_, sm40 (smCard ((smGt fun c => smGt2 ((ha 0).suppAlg Sum.inl) (ho.suppAlg Sum.inl) (v c)
      fun p q r => r = if p = c then q else 0).mul (mvPA.mul k1A))) fun x => ?_⟩
    · simp; omega
    · simp only [Sum.elim_inl, Sum.elim_inr, ← funext_iff]
      rw [show f (a x) = f (Fin.cons (a x 0) fun i => a x i.succ) from congrArg f (Fin.cons_self_tail _).symm]
      rcases (by decide: ∀ c:F, c = 0 ∨ c = 1) (a x 0) with c | c <;> simp [c]
/-- 整数运算得sm14 (8*2^card ι) Φ -/
theorem smCard4 (ι:Type) [Fintype ι] (Φ:(ι → F) → sm3) (hΦ: ∀ x, SignExacts (Φ x) := by (intros; repeat' first | exact SignExacts.adjTop _ | exact SignExacts.ackMem | exact SignExacts.aevalIff | exact SignExacts.signInd | exact SignExacts.coe _ | assumption | apply SignExacts.computableGt2 | apply SignExacts.mul)) :
    sm14 (8*2^card ι) Φ := by
  obtain ⟨s, h, k⟩ := sm136 (card ι) (ι := ι ⊕ Unit) (fun x i => x (.inl ((Fintype.equivFin ι).symm i)))
    (fun x => x (.inr ())) (fun y => Φ fun i => y (Fintype.equivFin ι i)) (fun _ => hΦ _) (fun _ => CompH.exHt _)
    (CompH.exHt _)
  refine sm40 (sm27 (smCard ((smGt2 (CompH.exHt (.inr ())) (CompH.exHt (.inr ())) (CompH.exHt (.inr ()))
    fun u _ _ => u = 1).mul k)) (by simp; omega)) fun x => ?_
  simpa [funext_iff, Unique.forall_iff] using (sum4 (1:Unit → F) fun b => if b () = 1 then Φ x else 1).symm
/-- 构造sm14所需见证 -/
private lemma smGtRel2 (arg:NumRk4 → ι) (rel:MatOver):sm14 1 fun x => rel.ev fun t => x (arg t) :=
  relGtElim.2 ⟨Empty, Unit, inferInstance, inferInstance, fun _ t => .inl (arg t), fun _ => rel, by simp, by simp,
    fun x => by simp⟩
/-- 用外延性求sm14的值 -/
private lemma smEqRel2 {b:(ι → F) → F} (hb:CompH b) (arg:Fin 3 → ι) (rel:(Fin 3 → F) → SignType) :
    sm14 8 fun x => if b x = 1 then (rel fun t => x (arg t):SignType) else 1 := by
  have v: ∀ t, CompH fun x:ι ⊕ F → F => x (.inr t) := fun t => CompH.exHt _
  have w: ∀ t, CompH fun x:ι ⊕ F → F => x (.inl (arg t)) := fun t => CompH.exHt _
  have k := fun c => sm14.val (v c) (w 1) (w 2) fun y p q => if y = 1 then (rel ![c, p, q]:SignType) else 1
  refine sm40 (sm27 (smCard ((smGt fun c => smGt2 (w 0) (hb.suppAlg Sum.inl) (v c)
    fun p q r => r = if p = c then q else 0).mul ((k 0).mul (k 1)))) (by simp)) fun x => ?_
  have e:(fun t => x (arg t)) = ![x (arg 0), x (arg 1), x (arg 2)] := by
    ext t; fin_cases t <;> rfl
  simp only [Sum.elim_inl, Sum.elim_inr, ← funext_iff, e]
  rcases (by decide: ∀ c:F, c = 0 ∨ c = 1) (x (arg 0)) with c | c <;> simp [c]
/-- 由单调性求sm14的值 -/
lemma smEqRel {b:(ι → F) → F} (hb:CompH b) (arg:NumRk4 → ι) (rel:MatOver) :
    sm14 8 fun x => if b x = 1 then rel.ev fun t => x (arg t) else 1 := by
  rcases rel with rel | ⟨t, gate, lit⟩
  · exact smEqRel2 hb (fun t => arg (.inl t)) rel
  have v:CompH fun x:ι ⊕ Unit → F => x (.inr ()) := CompH.exHt _
  refine sm40 (sm27 (smCard ((smGt2 (hb.suppAlg Sum.inl) (CompH.exHt (.inl (arg (.inl 0)))) v
    fun p q r => r = if p = 1 then gate q else 0).mul
    (smGtRel2 (Sum.elim (fun _ => .inr ()) fun k => .inl (arg (.inr k))) (.inr (t, id, lit))))) (by simp)) fun x => ?_
  have e: ∀ (c:F) (G:F → sm3), ∑ u:Unit → F, adjTop (u () = c)*G (u ()) = G c := fun c G => by
    simpa [funext_iff, Unique.forall_iff] using sum4 (fun _:Unit => c) fun u => G (u ())
  refine Eq.trans ?_ (e (if b x = 1 then gate (x (arg (.inl 0))) else 0) fun u =>
    if u = 1 then mono (Val.var t) (Val.φ t fun k => lit k (x (arg (.inr k)))) else 1).symm
  by_cases h:b x = 1 <;> simp [h, MatOver.ev]
/-- 构造CompH所需见证 -/
theorem argRel:SmTag := fun ι s Φ b hb h => by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := relGtElim.1 h
  refine sm40 (sm27 (smCard ((smGtProd fun c => smEqRel (hb.suppAlg Sum.inl) (arg c) (rel c)).mul
    (smGt fun a:A => smGt2 (hb.suppAlg Sum.inl) (CompH.exHt (.inr a)) (CompH.exHt (.inr a))
      fun c p _ => c ≠ 1 → p = 0))) (by omega)) fun x => ?_
  by_cases hx:b x = 1
  · simp [hx, h3]
  · simpa [hx, funext_iff] using (sum4 (K := sm3) (0:A → F) fun _ => 1).symm
omit [Val] in
/-- 由sum_equiv推得elimGt4 -/
lemma elimGt4 {X A B:Type} [Fintype X] [Fintype A] [Fintype B] (f:(X → A ⊕ B → F) → sm3) :
    ∑ u, f u = ∑ a:X → A → F, ∑ b:X → B → F, f fun g => Sum.elim (a g) (b g) := by
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv ⟨fun a => (fun x l => a x (.inl l), fun x l => a x (.inr l)),
    fun p x => Sum.elim (p.1 x) (p.2 x), fun a => by ext x (l | l) <;> rfl, fun _ => rfl⟩ _ _
    fun a => by congr 1; ext x (l | l) <;> rfl
variable {Θ carrierA:(zMod T → ι → F) → sm3}
/-- 二进循环中有sa7 s' carrierA -/
lemma smArg (h:sa7 s Θ) (hs:s ≤ s') (e: ∀ x, carrierA x = Θ x):sa7 s' carrierA := by
  obtain ⟨A, C, a, c, d, f, g, i, j⟩ := h
  exact ⟨A, C, a, c, d, f, g.trans hs, i.trans hs, fun x => (e x).trans (j x)⟩
/-- 构造sa7所需见证 -/
lemma prodGt3 {Ψ:(zMod T × ι → F) → sm3} (h:sm14 s Ψ) :
    sa7 s fun x => ∏ g, Ψ fun p => x (g+p.1) p.2 := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := relGtElim.1 h
  refine ⟨A, C, _, _, fun c t => (arg c t).elim (fun p => (p.1, .inl p.2)) fun a => (0, .inr a), rel,
    h1, h2, fun x => ?_⟩
  simp only [h3, ← sum8]
  congr! with u _ g _ c _ t
  cases arg c t <;> simp
/-- 整数运算证求和保持sa7 -/
lemma elimGt2 {B:Type} [Fintype B] {Θ:(zMod T → ι ⊕ B → F) → sm3} (h:sa7 s Θ) :
    sa7 (card B+s) fun x => ∑ b:zMod T → B → F, Θ fun g => Sum.elim (x g) (b g) := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := h
  refine ⟨B ⊕ A, C, inferInstance, _, fun c t => ((arg c t).1, Equiv.sumAssoc _ _ _ (arg c t).2), rel,
    by simpa using h1, by omega, fun x => ?_⟩
  simp only [h3, elimGt4]
  congr! with b _ u _ g _ c _ t
  rcases (arg c t).2 with (_ | _) | _ <;> rfl
/-- 整数运算证sa7对积的封闭性 -/
lemma mat25 (h:sa7 s Θ) (h':sa7 s' carrierA):sa7 (s+s') fun x => Θ x*carrierA x := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := h
  obtain ⟨A', C', _, _, arg', uniformBounds_27, k1A, k2A, k3⟩ := h'
  refine ⟨A ⊕ A', C ⊕ C', inferInstance, inferInstance, Sum.elim
    (fun c t => ((arg c t).1, (arg c t).2.map id .inl)) fun c t => ((arg' c t).1, (arg' c t).2.map id .inr),
    Sum.elim rel uniformBounds_27, by simp; omega, by simp; omega, fun x => ?_⟩
  simp only [h3, k3, elimGt4, sum_mul_sum, Fintype.prod_sum_type, prod_mul_distrib, Sum.elim_inl,
    Sum.elim_inr]
  congr! with b _ u _ g _ c _ t g _ c _ t
  · cases (arg c t).2 <;> rfl
  · cases (arg' c t).2 <;> rfl
/-- 逐项传递sa7条件 -/
lemma argRelGt {f:(κ → F) → ι → F} (h:sa7 s Θ) (hf: ∀ i, CompH (f · i)) :
    sa7 s fun x => Θ fun g => f (x g) := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := h
  choose r φ e using hf
  refine ⟨A, C, _, _, fun c t => ((arg c t).1, (arg c t).2.map r id),
    fun c => (rel c).midFldGt fun t => Sum.elim φ (fun _ => id) (arg c t).2, h1, h2, fun x => (h3 _).trans ?_⟩
  simp only [MatOver.evalE16]
  refine sum_congr rfl fun u _ => prod_congr rfl fun g _ => prod_congr rfl fun c _ =>
    congrArg _ (funext fun t => ?_)
  cases (arg c t).2
  exacts [e _ _, rfl]
/-- 构造sm14所需见证 -/
lemma sm246 (h:sa7 s Θ):sm14 (2^T*s) fun x:zMod T × ι → F => Θ fun g i => x (g, i) := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := h
  refine relGtElim.2 ⟨zMod T × A, zMod T × C, inferInstance, inferInstance, fun c t =>
    (arg c.2 t).2.map (c.1+(arg c.2 t).1, ·) (c.1+(arg c.2 t).1, ·), fun c => rel c.2,
    by simpa using h1, by simpa using h2, fun x => ?_⟩
  rw [h3, ← (Equiv.curry _ _ F).sum_comp]
  simp only [Fintype.prod_prod_type]
  congr! with u _ g _ c _ t
  cases (arg c t).2 <;> rfl
/-- 选取函数满足sa7 -/
lemma exSm19 (h:sa7 s Θ) (b:ι) (v:F): ∃ carrierA:(zMod T → ι → F) → sm3, sa7 (10*s) carrierA ∧
    ∀ x c, (∀ g, x g b = c) → carrierA x = if c = v then Θ x else 1 := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := h
  have hb:CompH fun x:zMod T × (ι ⊕ A) → F => adjTop (x (0, .inl b) = v) :=
    (CompH.exHt _).map fun c => adjTop (c = v)
  refine ⟨_, smArg (elimGt2 (prodGt3 ((smGtProd fun c => smEqRel hb (arg c) (rel c)).mul
    (smGt fun a:A => smGt2 hb (CompH.exHt (0, .inr a)) hb fun c p _ => c ≠ 1 → p = 0))))
    (by omega) fun _ => rfl, fun x c hc => ?_⟩
  by_cases hx:c = v
  · simp [hx, h3, hc]
  · simpa [hx, hc, funext_iff, prodId] using (sum4 (K := sm3) (0:zMod T → A → F) fun _ => 1)
omit [Val] in
/-- 对S归纳得b g=b 0 -/
lemma cNeMap2 {b:zMod T → F} (h: ∀ g i, b (g+Pi.single i 1) = b g) (g):b g = b 0 := by
  have: ∀ S:Finset (Fin T), b (∑ i ∈ S, Pi.single i (g i)) = b 0 := fun S => by
    induction S using Finset.induction_on with
    | empty => simp
    | insert a S ha ih =>
      rw [sum_insert ha, add_comm, ← ih]
      rcases (by decide: ∀ c:F, c = 0 ∨ c = 1) (g a) with c | c <;> simp [c, h]
  simpa [univ_sum_single] using this univ
/-- 反证证sa7对和的封闭性 -/
lemma addGt13 (h:sa7 s Θ) (h':sa7 s' carrierA):sa7 (10*(s+s')+T+1) fun x => Θ x+carrierA x := by
  obtain ⟨A, a1, a2⟩ := exSm19 (argRelGt (f := fun (x:ι ⊕ Unit → F) i => x (.inl i)) h
    fun _ => CompH.exHt _) (.inr ()) 0
  obtain ⟨B, b1A, b2A⟩ := exSm19 (argRelGt (f := fun (x:ι ⊕ Unit → F) i => x (.inl i)) h'
    fun _ => CompH.exHt _) (.inr ()) 1
  refine smArg (elimGt2 (mat25 (prodGt3 (smGt fun i:Fin T => smGt2 (CompH.exHt (Pi.single i 1, .inr ()))
    (CompH.exHt (0, .inr ())) (CompH.exHt (0, .inr ())) fun p q _ => p = q)) (mat25 a1 b1A))) (by simp; omega)
    fun x => ?_
  rw [← Fintype.sum_of_injective (fun (c:F) _ _ => c) (fun a b h => congrFun₂ h 0 ())
    (fun c => (if c = 0 then Θ x else 1)*if c = 1 then carrierA x else 1) _ (fun u hu => ?_) fun c => ?_]
  · rw [show (univ:Finset F) = {0, 1} from rfl]; simp
  · by_contra hNeA
    rw [prodId] at hNeA
    have := prodIndep (left_ne_zero_of_mul hNeA)
    exact hu ⟨u 0 (), funext₂ fun g _ => (cNeMap2 (b := (u · ())) (by simpa using this) g).symm⟩
  · rw [a2 _ c fun _ => rfl, b2A _ c fun _ => rfl]; simp
/-- 构造MonoArg所需见证 -/
theorem smProdGt:MonoArg := ⟨fun h hs => smArg h hs fun _ => rfl,
  fun h => smArg (prodGt3 (smGt5 h (0, ·))) le_rfl fun _ => by simp, mat25, addGt13, elimGt2, argRelGt, sm246⟩
omit [Val] in
/-- 由sum_congr推得lift' -/
lemma sa7.lift' {V V':Val} (h:V.Le V') {Θ:(zMod T → ι → F) → sm3} (H: @sa7 V _ _ s Θ) :
    @sa7 V' _ _ s Θ := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := H
  choose uniformBounds_27 r e using fun c => MatOver.exliftA h (rel c)
  refine ⟨A, C, _, _, fun c t => arg c (r c t), uniformBounds_27, h1, h2, fun x => (h3 x).trans ?_⟩
  exact sum_congr rfl fun u _ => prod_congr rfl fun g _ => prod_congr rfl fun c _ => (e c _).symm
/-- 二进循环中有sa7 s Θ -/
lemma sa7.lift (H: @sa7 Val.aevalEqZero_2 _ _ s Θ):sa7 s Θ := sa7.lift' (Val.valA4 _) H
end
end APF.DCB
end

/- P.M71847 -/
section
namespace APF.DCB
open Finset hPow7 Classical
open MulSec
open W (F)
open Comp (CompH fldNorm valLeOne kId powLt injA sumE)
open Fintype (card)
noncomputable section
variable [Val]
variable {ι K:Type} [Fintype K] {n:ℕ}
/-- 将u (.inl i)代入fldNorm -/
def submatEqMul (u:Fin n ⊕ K → F):ℕ := fldNorm fun i => u (.inl i)
/-- 按条件分段定义mul5 -/
def mul5 (s:Prop) (u v:Fin n ⊕ K → F) := if s ↔ submatEqMul u < submatEqMul v then u else v
/-- 由toLex构造contEqFderiv -/
def contEqFderiv (u:Fin n ⊕ K → F) := toLex (submatEqMul u, Fintype.equivFin _ u)
omit [Val] in
/-- 用u=v刻画contEqFderiv -/
lemma iffOfLexMulE {u v:Fin n ⊕ K → F}:contEqFderiv u = contEqFderiv v ↔ u = v :=
  ⟨fun h => by simpa [contEqFderiv] using congrArg (fun a => (ofLex a).2) h, congrArg _⟩
omit [Val] in
/-- 分类，把minMax3化为contEqFderiv -/
lemma mul4 {u} (l:zMod u × Fin u) (it:zMod u → Fin n ⊕ K → F)
    (h: ∀ p, submatEqMul (it p) = submatEqMul (it (p+l.1)) → it p = it (p+l.1)) :
    minMax3 l (fun p => contEqFderiv (it p)) = fun p => contEqFderiv (mul5 (p l.2 = 0) (it p) (it (p+l.1))) := by
  ext1 p
  have := h p
  simp only [minMax3, mul5]
  rcases lt_trichotomy (submatEqMul (it p)) (submatEqMul (it (p+l.1))) with k | k | k
  · have:contEqFderiv (it p) ≤ contEqFderiv (it (p+l.1)) := Prod.Lex.toLex_le_toLex.2 (.inl k)
    by_cases e:p l.2 = 0 <;> simp [*]
  · simp [← this k]
  · have:contEqFderiv (it (p+l.1)) ≤ contEqFderiv (it p) := Prod.Lex.toLex_le_toLex.2 (.inl k)
    have k': ¬ submatEqMul (it p) < submatEqMul (it (p+l.1)) := k.not_gt
    by_cases e:p l.2 = 0 <;> simp [-not_lt, *]
omit [Val] in
/-- 分类得a=adjTop p↔(a=1↔p) -/
lemma iffAE {a:F} {p:Prop}:a = adjTop p ↔ (a = 1 ↔ p) :=
  ⟨fun h => by by_cases p <;> simp [*], fun h => by rw [← h, aE14]⟩
/-- 化简证整数运算验证sm14 -/
lemma mul3 {b:(ι → F) → F} {u v o:(ι → F) → Fin n ⊕ K → F} (hb:CompH b) (hu: ∀ k, CompH (u · k))
    (hvAux: ∀ k, CompH (v · k)) (ho: ∀ k, CompH (o · k)):sm14 (13*(n+card K+1)) fun x =>
      adjTop ((submatEqMul (u x) = submatEqMul (v x) → u x = v x) ∧ o x = mul5 (b x = 0) (u x) (v x)) := by
  have w: ∀ t, CompH fun x:ι ⊕ Fin 4 → F => x (.inr t) := fun t => CompH.exHt _
  have c := fun (c:F) t => DCB.smSmGt5.smGt7 n (fun i => (hu (.inl i)).suppAlg Sum.inl)
    (fun i => (hvAux (.inl i)).suppAlg Sum.inl) (CompH.const c) (w t)
  refine sm27 (smGt6 (smGt3 (smGt3 (c 0 0) (smGt3 (c 1 1) (smGt3
    (smGt2 (w 0) (w 1) (w 2) fun a b c => c = 1 ↔ a ≠ 1 ∧ b = 1)
    (smGt2 (w 0) (hb.suppAlg Sum.inl) (w 3) fun a b c => c = 1 ↔ (b = 0 ↔ a = 1)))))
    (smGt fun k => smGt3
      (smGt2 (w 2) ((hu k).suppAlg Sum.inl) ((hvAux k).suppAlg Sum.inl) fun a b c => a = 1 → b = c) (smGt3
      (smGt2 (w 3) ((ho k).suppAlg Sum.inl) ((hu k).suppAlg Sum.inl) fun a b c => a = 1 → b = c)
      (smGt2 (w 3) ((ho k).suppAlg Sum.inl) ((hvAux k).suppAlg Sum.inl) fun a b c => a ≠ 1 → b = c))))
    (fun x => ![adjTop (submatEqMul (u x) < submatEqMul (v x)), adjTop (submatEqMul (u x) ≤ submatEqMul (v x)), adjTop (submatEqMul (u x) = submatEqMul (v x)),
      adjTop (b x = 0 ↔ submatEqMul (u x) < submatEqMul (v x))]) fun x a => ?_) (by simp; omega)
  simp only [Sum.elim_inl, Sum.elim_inr, funext_iff (g := ![_, _, _, _]), Fin.forall_fin_succ, mul5]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_succ, iffAE, IsEmpty.forall_iff, and_true,
    zero_ne_one, and_false, or_false]
  change ((_ ↔ submatEqMul (u x) < submatEqMul (v x)) ∧ (_ ↔ submatEqMul (u x) < submatEqMul (v x) ∨ submatEqMul (u x) = submatEqMul (v x)) ∧ _ ∧
    (_ ↔ (b x = 0 ↔ _))) ∧ (∀ j, (_ → u x j = v x j) ∧ (_ → o x j = u x j) ∧ (_ → o x j = v x j)) ↔
    ((a 0 = 1 ↔ _) ∧ (a 1 = 1 ↔ _) ∧ (a 2 = 1 ↔ _) ∧ (a 3 = 1 ↔ _)) ∧ _
  generalize submatEqMul (u x) = A, submatEqMul (v x) = B
  refine (and_congr_left' (by grind)).trans (and_congr_right fun h => ?_)
  simp only [h.2.2.1, h.2.2.2, ne_eq, funext_iff, ite_apply]
  grind
/-- 选取函数Θ满足sa7 -/
lemma smEqLex {T σ:ℕ} (ly:List (zMod (T+σ) × Fin (T+σ))): ∀ {ι:Type} (ad:Fin T → ι)
    (it:(ι → F) → zMod σ → Fin n ⊕ K → F), (∀ q k, CompH (it · q k)) → ∃ Θ:(zMod T → ι → F) → sm3,
    sa7 (ly.length*(2^σ*(14*(n+card K+1))+1)) Θ ∧ ∀ x, (∀ g i, x g (ad i) = g i) →
      Θ x = adjTop (ValLex (fun a => (ofLex a).1) ly fun p =>
        contEqFderiv (it (x fun i => p (i.castAdd σ)) fun i => p (i.natAdd T))) := by
  induction ly with
  | nil => exact fun _ _ _ => ⟨_, smProdGt.loc oneGt, fun x _ => by simp [ValLex]⟩
  | cons l leCiSupBddAboveRangeLe ih =>
    intro ι ad it hi
    obtain ⟨Θ, h1, h2⟩ := ih (ι := ι ⊕ Option (zMod σ × (Fin n ⊕ K))) (fun i => .inl (ad i))
      (fun x q k => x (.inr (some (q, k)))) fun _ _ => CompH.exHt _
    let a:zMod T := fun i => l.1 (i.castAdd σ)
    let a':zMod σ := fun i => l.1 (i.natAdd T)
    have z:CompH fun x:zMod T × (ι ⊕ Option (zMod σ × (Fin n ⊕ K))) → F => x (0, .inr none) := CompH.exHt _
    refine ⟨_, smArg (elimGt2 (mat25 (prodGt3 (smGt3 (smGt2 z z z fun a _ _ => a = 0)
      (smGt fun q:zMod σ => mul3 (b := fun x => Fin.append (fun i => x (0, .inl (ad i))) q l.2) ?_
      (fun k => (hi q k).suppAlg fun i => (0, .inl i)) (fun k => (hi (q+a') k).suppAlg fun i => (a, .inl i))
      fun k => CompH.exHt (0, .inr (some (q, k)))))) h1)) ?_ fun _ => rfl, fun x hx => ?_⟩
    · induction l.2 using Fin.addCases <;> simp only [Fin.append_left, Fin.append_right]
      exacts [CompH.exHt _, z.map fun _ => _]
    · have:0 < 2^σ := by positivity
      simp; nlinarith
    have h3 := fun b:zMod T → Option (zMod σ × (Fin n ⊕ K)) → F =>
      h2 (fun g => Sum.elim (x g) (b g)) hx
    simp only [h3, prodId, mul11, add_zero, Sum.elim_inl, Sum.elim_inr, hx, ValLex, iffOfLexMulE]
    have ap: ∀ p:zMod (T+σ), Fin.append (fun i => p (i.castAdd σ)) (fun i => p (i.natAdd T)) = p :=
      fun p => Fin.append_castAdd_natAdd
    refine DCB.smSmGt5.sumEqP (fun g o => o.elim 0 fun o =>
      mul5 (Fin.append g o.1 l.2 = 0) (it (x g) o.1) (it (x (g+a)) (o.1+a')) o.2) fun b =>
      ⟨fun ⟨k1A, k2A⟩ => ?_, fun ⟨k1A, k2A, k3⟩ => ?_⟩
    · have k3 := fun p:zMod (T+σ) => (k1A fun i => p (i.castAdd σ)).2 fun i => p (i.natAdd T)
      refine ⟨funext₂ fun g o => ?_, fun p => (k3 p).1, ?_⟩
      · rcases o with _ | ⟨q, k⟩
        exacts [(k1A g).1, congrFun ((k1A g).2 q).2 k]
      · rw [mul4 l _ fun p => (k3 p).1]
        convert k2A using 3 with p
        rw [(k3 p).2, ap]; rfl
    · subst k1A
      refine ⟨fun g => ⟨rfl, fun q => ⟨?_, rfl⟩⟩, ?_⟩
      · have := k2A (Fin.append g q)
        simp only [Pi.add_apply, Fin.append_left, Fin.append_right] at this
        exact this
      · rw [mul4 l _ k2A] at k3
        convert k3 using 3 with p
        simp only [Option.elim, ap]; rfl
/-- 选取函数Θ满足sa7 -/
theorem tagIsEmptyNonemp:TagCard2 := fun ι J smEnd Kv _ _ _ σ T ad tag val hJA ht hvAux => by
  rcases isEmpty_or_nonempty J with _ | _
  · exact ⟨_, smProdGt.loc oneGt, fun x _ => by simp⟩
  have hp:0 < card J := Fintype.card_pos
  obtain ⟨τ, h1, h2, h3⟩: ∃ τ ≤ σ, card J ≤ 2^τ ∧ 2^τ ≤ 2*card J := by
    refine ⟨Nat.clog 2 (card J), Nat.clog_le_of_le_pow hJA, Nat.le_pow_clog one_lt_two _, ?_⟩
    rcases (by omega:card J = 1 ∨ 1 < card J) with h | h
    · simp [h]
    · have := Nat.pow_pred_clog_lt_self 2 h
      have k := Nat.succ_pred_eq_of_pos (Nat.clog_pos one_lt_two h)
      rw [← k, pow_succ]; omega
  obtain ⟨e⟩:Nonempty (J ↪ zMod τ) := Function.Embedding.nonempty_of_card_le (by simpa using h2)
  obtain ⟨d, hd⟩: ∃ d:zMod τ → J, d.Surjective := ⟨_, Function.invFun_surjective e.injective⟩
  obtain ⟨ly, hl, hs⟩ := sm134.exSSm (T+τ)
  let q := (Fintype.equivFin smEnd).symm
  obtain ⟨Θ, k1A, k2A⟩ := smEqLex ly ad (fun x p => Sum.elim (fun i => tag x (d p) (q i)) (val x (d p)))
    (by rintro p (k | k); exacts [ht _ _, hvAux _ _])
  refine ⟨Θ, smProdGt.mono k1A ?_, fun x hx => (k2A x hx).trans (propextExactsEq ?_)⟩
  · rw [mul_comm]
    refine Nat.mul_le_mul ?_ (hl.trans (Nat.pow_le_pow_left (by omega) 2))
    nlinarith [Nat.mul_le_mul_right (card smEnd+card Kv+1) h3,
      Nat.mul_pos hp (by omega:0 < card smEnd+card Kv+1)]
  rw [hs _ _ _ Prod.Lex.monotone_fst_ofLex]
  simp only [iffOfLexMulE]
  simp only [contEqFderiv, ofLex_toLex, submatEqMul, Sum.elim_inl, Comp.injA.eq_iff, hd.forall]
  have: ∀ u v:smEnd → F, (fun i => u (q i)) = (fun i => v (q i)) ↔ u = v := fun u v => by
    simp only [funext_iff, q.surjective.forall]
  simp only [this]
  refine ⟨fun H g j g' j' h => ?_, fun H p p' h => by rw [h, H _ _ _ _ h]⟩
  have := H (Fin.append g j) (Fin.append g' j')
  simp only [Fin.append_left, Fin.append_right] at this
  exact funext fun k => congrFun (this h) (.inr k)
/-- 验证幂满足card -/
theorem tagNofun:TagCard := fun ι J smEnd Kv _ _ _ σ tag val hJA ht hvAux => by
  obtain ⟨Θ, h1, h2⟩ := tagIsEmptyNonemp ι J smEnd Kv σ 0 nofun tag val hJA ht hvAux
  refine sm40 (sm27 (smGt5 (sm246 h1) Prod.snd) (by simp)) fun x => ?_
  rw [h2 _ nofun]; simp
end
end APF.DCB
end

/- P.M50631 -/
section
namespace APF.DCB
open Finset hPow7 Classical
open Fintype (card)
noncomputable section
variable {D i j lo hi lo' hi':ℕ} {H:ℕ → ℕ} {P:mat7 → Prop} {a b w:sm3} {ι:Type}
/-- 证明suppLeUniv保持加法 -/
private lemma add612 (e e':mat7):suppLeUniv (e+e') = suppLeUniv e+suppLeUniv e' :=
  Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)
/-- 按定义，将suppLeUniv值化为k -/
private lemma finsuppEqK2 (i:ℕ) (k:ℤ):suppLeUniv (Finsupp.single i k) = k := Finsupp.sum_single_index rfl
/-- 按定义得suppLeUniv 0=0 -/
private lemma valEqZero773:suppLeUniv 0 = 0 := rfl
/-- 推出suppLeUniv e=∑k∈range i,e k -/
private lemma range120 {e:mat7} (h: ∀ j ∈ e.support, j < i):suppLeUniv e = ∑ k ∈ range i, e k :=
  Finsupp.sum_of_support_subset e (fun j hj => mem_range.2 (h j hj)) _ fun _ _ => rfl
/-- 推出lengthA e=∑k∈s,(e k).natAbs -/
private lemma natAbs26 {e:mat7} {s:Finset ℕ} (h:e.support ⊆ s):lengthA e = ∑ k ∈ s, (e k).natAbs :=
  Finsupp.sum_of_support_subset e h _ fun _ _ => rfl
/-- 改写证证lengthA对加法次可加 -/
private lemma addBd438 (e e':mat7):lengthA (e+e') ≤ lengthA e+lengthA e' := by
  rw [natAbs26 (Finsupp.support_add (g₁ := e) (g₂ := e')), natAbs26 (e := e) subset_union_left,
    natAbs26 (e := e') subset_union_right, ← sum_add_distrib]
  exact sum_le_sum fun k _ => Int.natAbs_add_le _ _
/-- 将lengthA值化为k.natAbs -/
private lemma finsuppEqAbs (i:ℕ) (k:ℤ):lengthA (Finsupp.single i k) = k.natAbs := Finsupp.sum_single_index rfl
/-- 改写得(e k).natAbs≤lengthA e -/
private lemma natAbsBd7 (e:mat7) (k:ℕ):(e k).natAbs ≤ lengthA e := by
  rw [natAbs26 (subset_insert k e.support)]
  exact single_le_sum (f := fun k => (e k).natAbs) (fun _ _ => Nat.zero_le _) (mem_insert_self _ _)
/-- 改写求z的值 -/
private lemma smEqAlg (z:ℤ):(z:sm3) = AddMonoidAlgebra.single 0 z := by
  rw [AddMonoidAlgebra.intCast_def, Int.cast_id]
/-- 将w展开为系数和 -/
private lemma wEqCoeff (w:sm3):w = ∑ e ∈ w.coeff.support, AddMonoidAlgebra.single e (w.coeff e) :=
  (AddMonoidAlgebra.sum_coeff_single w).symm
/-- 取值为2^((lengthA e:ℝ)/D) -/
private def wt (D:ℕ) (e:mat7):ℝ := 2^((lengthA e:ℝ)/D)
/-- 二进循环中有1≤wt D e -/
private lemma oneBd78 (D:ℕ) (e:mat7):1 ≤ wt D e := Real.one_le_rpow one_le_two (by positivity)
/-- 二进循环中有0≤wt D e -/
private lemma valNonneg26 (D:ℕ) (e:mat7):0 ≤ wt D e := zero_le_one.trans (oneBd78 D e)
/-- 展开得wt D (e+e')≤wt D e*wt D e' -/
private lemma withTopLeAdd (D:ℕ) (e e':mat7):wt D (e+e') ≤ wt D e*wt D e' := by
  unfold wt
  rw [← Real.rpow_add two_pos, ← add_div]
  refine Real.rpow_le_rpow_of_exponent_le one_le_two (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg D))
  exact_mod_cast addBd438 e e'
/-- 将idealEqLog展开为绝对值和 -/
private lemma coeff197 {s:Finset mat7} (h:w.coeff.support ⊆ s) :
    idealEqLog D w = ∑ e ∈ s, |(w.coeff e:ℝ)| * wt D e :=
  Finsupp.sum_of_support_subset w.coeff h _ fun _ _ => by simp
/-- 化简求idealEqLog的值 -/
private lemma amEqMul (e:mat7) (z:ℤ):idealEqLog D (AddMonoidAlgebra.single e z) = |(z:ℝ)| * wt D e := by
  rw [idealEqLog, AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp), wt]
/-- 用idealEqLog控制w.coeff -/
private lemma coeffBd20 (e:mat7): |(w.coeff e:ℝ)| * wt D e ≤ idealEqLog D w := by
  rw [coeff197 (subset_insert e w.coeff.support)]
  exact single_le_sum (f := fun e => |(w.coeff e:ℝ)| * wt D e)
    (fun e _ => mul_nonneg (abs_nonneg _) (valNonneg26 D e)) (mem_insert_self _ _)
/-- 用idealEqLog控制和式 -/
private lemma coeffBd16: ∑ e ∈ w.coeff.support, |(w.coeff e:ℝ)| ≤ idealEqLog D w := by
  rw [coeff197 Subset.rfl]
  exact sum_le_sum fun e _ => le_mul_of_one_le_right (abs_nonneg _) (oneBd78 D e)
/-- 推出0≤idealEqLog D w -/
lemma valNN (D w):0 ≤ idealEqLog D w :=
  (mul_nonneg (abs_nonneg _) (valNonneg26 D 0)).trans (coeffBd20 (w := w) 0)
/-- 化简得idealEqLog D 0=0 -/
@[simp] lemma valEqZero8:idealEqLog D 0 = 0 := by simp [idealEqLog]
/-- 化简得idealEqLog D 1=1 -/
@[simp] lemma one84:idealEqLog D 1 = 1 := by simp [AddMonoidAlgebra.one_def, amEqMul, wt, lengthA]
/-- 化简证-w换成w不改变idealEqLog -/
@[simp] lemma coeffCoeffEq:idealEqLog D (-w) = idealEqLog D w := by
  rw [coeff197 (w := -w) (s := w.coeff.support) (by simp), coeff197 (w := w) Subset.rfl]
  simp
/-- 证idealEqLog对加法次可加 -/
lemma suppLeAdd2:idealEqLog D (a+b) ≤ idealEqLog D a+idealEqLog D b := by
  have h:(a+b).coeff.support ⊆ a.coeff.support ∪ b.coeff.support := by
    rw [AddMonoidAlgebra.coeff_add]; exact Finsupp.support_add
  rw [coeff197 h, coeff197 (w := a) subset_union_left, coeff197 (w := b) subset_union_right,
    ← sum_add_distrib]
  refine sum_le_sum fun e _ => ?_
  rw [← add_mul, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, Int.cast_add]
  exact mul_le_mul_of_nonneg_right (abs_add_le _ _) (valNonneg26 D e)
/-- 用有限和控制idealEqLog -/
private lemma sumBd179 (s:Finset ι) (f:ι → sm3):idealEqLog D (∑ i ∈ s, f i) ≤ ∑ i ∈ s, idealEqLog D (f i) :=
  Finset.le_sum_of_subadditive (idealEqLog D) valEqZero8.le (fun _ _ => suppLeAdd2) s f
/-- 用积控制idealEqLog -/
lemma mulLeCard:idealEqLog D (a*b) ≤ idealEqLog D a*idealEqLog D b := by
  conv_lhs => rw [wEqCoeff a, wEqCoeff b, sum_mul_sum]
  rw [coeff197 (w := a) Subset.rfl, coeff197 (w := b) Subset.rfl, sum_mul_sum]
  refine (sumBd179 _ _).trans (sum_le_sum fun e _ => (sumBd179 _ _).trans (sum_le_sum fun e' _ => ?_))
  rw [AddMonoidAlgebra.single_mul_single, amEqMul, Int.cast_mul, abs_mul, mul_mul_mul_comm]
  exact mul_le_mul_of_nonneg_left (withTopLeAdd D e e') (by positivity)
/-- 用有限和控制idealEqLog -/
lemma sumBd2 (s:Finset ι) (f:ι → sm3):idealEqLog D (∑ i ∈ s, f i) ≤ ∑ i ∈ s, idealEqLog D (f i) := sumBd179 s f
/-- 用连乘控制idealEqLog -/
lemma prodBd (s:Finset ι) (f:ι → sm3):idealEqLog D (∏ i ∈ s, f i) ≤ ∏ i ∈ s, idealEqLog D (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
    rw [prod_insert hk, prod_insert hk]
    exact mulLeCard.trans (mul_le_mul_of_nonneg_left ih (valNN _ _))
/-- 分情形得idealEqLog D w≤1 -/
lemma SignExacts.filterLeB (h:SignExacts w):idealEqLog D w ≤ 1 := by
  obtain ⟨s, rfl⟩ := h
  cases s <;> simp
/-- 推出idealEqLog D (adjTop p)≤1 -/
lemma oneBd3 (p:Prop):idealEqLog D (adjTop p) ≤ 1 := (SignExacts.adjTop p).filterLeB
/-- 化简得idealEqLog D (mono i p)≤2 -/
lemma monoBd {p:SignType × ℤ} (h: |p.2| ≤ D):idealEqLog D (mono i p) ≤ 2 := by
  have h1: |((p.1:ℤ):ℝ)| ≤ 1 := by cases p.1 <;> simp
  have h2:wt D (Finsupp.single i p.2) ≤ 2 := by
    refine (Real.rpow_le_rpow_of_exponent_le one_le_two (div_le_one_of_le₀ ?_ (Nat.cast_nonneg D))).trans
      (Real.rpow_one 2).le
    rw [finsuppEqAbs, Nat.cast_le]
    exact Int.ofNat_le.1 ((Int.natCast_natAbs p.2).trans_le h)
  rw [mono, amEqMul]
  exact (mul_le_of_le_one_left (valNonneg26 _ _) h1).trans h2
/-- 把idealEqLog值写成二的幂 -/
lemma pow119 (e:mat7):idealEqLog D (normEqCastGt e) = 2^((lengthA e:ℝ)/D) := by simp [normEqCastGt, amEqMul, wt]
/-- 转换数域得|w.coeff e|≤2^c -/
lemma evalLeMax {c:ℕ} (h:idealEqLog D w ≤ 2^c) (e:mat7): |w.coeff e| ≤ 2^c := by
  have := ((le_mul_of_one_le_right (abs_nonneg _) (oneBd78 D e)).trans (coeffBd20 (w := w) e)).trans h
  exact_mod_cast this
/-- 转换数域得lengthA e≤D*c -/
lemma finBd {c:ℕ} (hD:0 < D) (h:idealEqLog D w ≤ 2^c) {e:mat7} (he:e ∈ w.coeff.support):lengthA e ≤ D*c := by
  have h1:(1:ℝ) ≤ |(w.coeff e:ℝ)| := by exact_mod_cast Int.one_le_abs (Finsupp.mem_support_iff.1 he)
  have h2:wt D e ≤ 2^(c:ℝ) := by
    rw [Real.rpow_natCast]
    exact ((le_mul_of_one_le_left (valNonneg26 D e) h1).trans (coeffBd20 e)).trans h
  rw [wt, Real.rpow_le_rpow_left_iff one_lt_two, div_le_iff₀' (by exact_mod_cast hD)] at h2
  exact_mod_cast h2
/-- 改写验证CoeffSupp -/
private lemma amSingle4 {e:mat7} (z:ℤ) (h: ∀ j ∈ e.support, lo ≤ j ∧ j < hi) :
    CoeffSupp lo hi (AddMonoidAlgebra.single e z) := fun e' heAux => by
  rw [AddMonoidAlgebra.coeff_single] at heAux
  rwa [mem_singleton.1 (Finsupp.support_single_subset heAux)]
/-- 推出CoeffSupp lo' hi' w -/
lemma CoeffSupp.mono (h:CoeffSupp lo hi w) (h1:lo' ≤ lo) (h2:hi ≤ hi'):CoeffSupp lo' hi' w :=
  fun e he j hj => ⟨h1.trans (h e he j hj).1, (h e he j hj).2.trans_le h2⟩
/-- 化简得CoeffSupp lo hi 0 -/
lemma CoeffSupp.aevalIff:CoeffSupp lo hi 0 := fun e he => by simp at he
/-- 化简证lo hi (z:sm3)满足CoeffSupp -/
lemma CoeffSupp.natAbsMvP (z:ℤ):CoeffSupp lo hi (z:sm3) := smEqAlg z ▸ amSingle4 z (by simp)
/-- 改写得CoeffSupp lo hi w -/
lemma SignExacts.epA (h:SignExacts w):CoeffSupp lo hi w := by
  obtain ⟨s, rfl⟩ := h
  rw [← SignType.intCast_cast]
  exact CoeffSupp.natAbsMvP _
/-- 改写得CoeffSupp lo hi (a+b) -/
lemma CoeffSupp.add (h:CoeffSupp lo hi a) (h':CoeffSupp lo hi b):CoeffSupp lo hi (a+b) := fun e he => by
  rw [AddMonoidAlgebra.coeff_add] at he
  exact (mem_union.1 (Finsupp.support_add he)).elim (h e) (h' e)
/-- 按定义得CoeffSupp lo hi (a*b) -/
lemma CoeffSupp.mul (h:CoeffSupp lo hi a) (h':CoeffSupp lo hi b):CoeffSupp lo hi (a*b) := fun e he j hj => by
  obtain ⟨e₁, h₁, e₂, h₂, rfl⟩ := Finset.mem_add.1 (AddMonoidAlgebra.support_coeff_mul_subset a b he)
  exact (mem_union.1 (Finsupp.support_add hj)).elim (h e₁ h₁ j) (h' e₂ h₂ j)
/-- 求和保持CoeffSupp -/
lemma CoeffSupp.mprA {s:Finset ι} {f:ι → sm3} (h: ∀ i ∈ s, CoeffSupp lo hi (f i)):CoeffSupp lo hi (∑ i ∈ s, f i) :=
  Finset.sum_induction f _ (fun _ _ => CoeffSupp.add) CoeffSupp.aevalIff h
/-- 连乘保持CoeffSupp -/
lemma CoeffSupp.inlMemInr {s:Finset ι} {f:ι → sm3} (h: ∀ i ∈ s, CoeffSupp lo hi (f i)):CoeffSupp lo hi (∏ i ∈ s, f i) :=
  Finset.prod_induction f _ (fun _ _ => CoeffSupp.mul) SignExacts.ackMem.epA h
/-- 改写得CoeffSupp lo hi (mono i p) -/
lemma mono3 (p:SignType × ℤ) (h1:lo ≤ i) (h2:i < hi):CoeffSupp lo hi (mono i p) :=
  amSingle4 _ fun j hj => by
    rw [mem_singleton.1 (Finsupp.support_single_subset hj)]
    exact ⟨h1, h2⟩
/-- 验证二进循环的CoeffSupp -/
lemma amAlg3 {e:mat7} (h: ∀ j ∈ e.support, lo ≤ j ∧ j < hi):CoeffSupp lo hi (normEqCastGt e) := amSingle4 1 h
/-- 化简得coeffSum P 0=0 -/
private lemma coeffEqZero:coeffSum P 0 = 0 := by simp [coeffSum]
/-- 将coeffSum P w展开为系数和 -/
private lemma coeffEqCoeff :
    coeffSum P w = ∑ e ∈ w.coeff.support, if P e then w.coeff e*(2:ℚ)^(-suppLeUniv e) else 0 := rfl
/-- 证明coeffSum保持加法 -/
lemma coeffSum2:coeffSum P (a+b) = coeffSum P a+coeffSum P b := by
  unfold coeffSum
  rw [AddMonoidAlgebra.coeff_add]
  refine Finsupp.sum_add_index' (fun e => by simp) fun e x y => ?_
  split_ifs <;> simp [add_mul]
/-- 将coeffSum展开为系数和 -/
lemma coeffSumE (s:Finset ι) (f:ι → sm3):coeffSum P (∑ i ∈ s, f i) = ∑ i ∈ s, coeffSum P (f i) :=
  map_sum (⟨⟨coeffSum P, coeffEqZero⟩, fun _ _ => coeffSum2⟩:sm3 →+ ℚ) f s
/-- 将coeffSum值化为z*coeffSum P w -/
lemma coeffSum6 (z:ℤ):coeffSum P ((z:sm3)*w) = z*coeffSum P w := by
  rw [← zsmul_eq_mul, ← zsmul_eq_mul]
  exact map_zsmul (⟨⟨coeffSum P, coeffEqZero⟩, fun _ _ => coeffSum2⟩:sm3 →+ ℚ) z w
/-- 化简求coeffSum的值 -/
lemma coeffEqPow (e:mat7) (z:ℤ) :
    coeffSum P (AddMonoidAlgebra.single e z) = if P e then z*(2:ℚ)^(-suppLeUniv e) else 0 := by
  rw [coeffSum, AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp)]
/-- 逐项，将coeffSum化为积 -/
private lemma coeffSum4 (hP: ∀ e, ∀ e' ∈ b.coeff.support, (P (e+e') ↔ P e)) :
    coeffSum P (a*b) = coeffSum P a*ev b := by
  conv_lhs => rw [wEqCoeff a, wEqCoeff b, sum_mul_sum]
  rw [coeffEqCoeff (w := a), ev, coeffEqCoeff (w := b), sum_mul_sum, coeffSumE]
  refine sum_congr rfl fun e _ => ?_
  rw [coeffSumE]
  refine sum_congr rfl fun e' heAux => ?_
  rw [AddMonoidAlgebra.single_mul_single, coeffEqPow, ite_eq_left trivial, if_congr (hP e e' heAux) rfl rfl]
  split_ifs
  · rw [add612, neg_add, zpow_add₀ two_ne_zero, Int.cast_mul, mul_mul_mul_comm]
  · rw [zero_mul]
/-- 按定义得ev (a*b)=ev a*ev b -/
lemma searchMvP:ev (a*b) = ev a*ev b := coeffSum4 fun _ _ _ => Iff.rfl
/-- 由单调性，将ev化为积 -/
lemma depFinsupp2 (p:SignType × ℤ):ev (mono i p) = (p.1:ℤ)*(2:ℚ)^(-p.2) := by
  rw [ev, mono, coeffEqPow, ite_eq_left trivial, finsuppEqK2]
/-- 将ev值化为z -/
lemma smEqZ3 (z:ℤ):ev (z:sm3) = z := by
  simp [ev, smEqAlg, coeffEqPow, valEqZero773]
/-- 整数运算，将coeffSum化为积 -/
lemma coeffSum3 (hP: ∀ e h, P (e+Finsupp.single i h) ↔ P e) (hb:CoeffSupp i (i+1) b) :
    coeffSum P (a*b) = coeffSum P a*ev b := by
  refine coeffSum4 fun e e' heAux => ?_
  have hs:e'.support ⊆ {i} := fun j hj => by
    have := hb e' heAux j hj
    exact mem_singleton.2 (by omega)
  rw [Finsupp.support_subset_singleton.1 hs]
  exact hP e _
/-- 用RangeSm H j e刻画RangeSm -/
lemma finsuppIff2 (h:j ≤ i) (e:mat7) (k:ℤ):RangeSm H j (e+Finsupp.single i k) ↔ RangeSm H j e := by
  refine forall₂_congr fun l hl => ?_
  have: ∑ m ∈ range (l+1), (e+Finsupp.single i k) m = ∑ m ∈ range (l+1), e m :=
    sum_congr rfl fun m hm => by
      have:m ≠ i := by have := mem_range.1 hm; omega
      rw [Finsupp.add_apply, Finsupp.single_eq_of_ne this, add_zero]
  rw [this]
/-- 用RangeSm刻画RangeSm H (i+1) e -/
private lemma addIffRange {e:mat7} :
    RangeSm H (i+1) e ↔ RangeSm H i e ∧ 0 < ∑ k ∈ range (i+1), e k ∧ ∑ k ∈ range (i+1), e k ≤ H i := by
  simp only [RangeSm, Nat.forall_lt_succ_right]
/-- 用RangeSm刻画RangeSm H (i+1) e -/
private lemma addIff27 (h:CoeffSupp 0 (i+1) w) {e:mat7} (he:e ∈ w.coeff.support) :
    RangeSm H (i+1) e ↔ RangeSm H i e ∧ 0 < suppLeUniv e ∧ suppLeUniv e ≤ H i := by
  rw [addIffRange, range120 fun j hj => (h e he j hj).2]
/-- 按定义得0<suppLeUniv e≤H (i-1) -/
private lemma subPos2 (hi:1 ≤ i) (h:CoeffSupp 0 i w) {e:mat7} (he:e ∈ w.coeff.support)
    (hw:RangeSm H i e):0 < suppLeUniv e ∧ suppLeUniv e ≤ H (i-1) := by
  obtain ⟨i, rfl⟩: ∃ l, i = l+1 := ⟨i-1, by omega⟩
  exact ((addIff27 h he).1 hw).2
/-- 逐项得coeffSum P w=coeffSum Q w -/
private lemma coeffSum7 {Q:mat7 → Prop} (h: ∀ e ∈ w.coeff.support, (P e ↔ Q e)):coeffSum P w = coeffSum Q w :=
  sum_congr rfl fun e he => if_congr (h e he) rfl rfl
/-- 逐项，将coeffSum化为和 -/
private lemma coeffSum5 (Q:mat7 → Prop) :
    coeffSum P w = coeffSum (fun e => P e ∧ Q e) w+coeffSum (fun e => P e ∧ ¬ Q e) w := by
  simp only [coeffEqCoeff, ← sum_add_distrib]
  refine sum_congr rfl fun e _ => ?_
  by_cases P e <;> by_cases Q e <;> simp [*]
/-- 逐项得AMAlg2 (-k) (coeffSum P w) -/
private lemma coeffSum_2 {k:ℤ} (h: ∀ e ∈ w.coeff.support, P e → suppLeUniv e ≤ k):AMAlg2 (-k) (coeffSum P w) := by
  refine ⟨∑ e ∈ w.coeff.support, if P e then w.coeff e*2^(k-suppLeUniv e).toNat else 0, ?_⟩
  rw [coeffEqCoeff, Int.cast_sum, mul_sum]
  refine sum_congr rfl fun e he => ?_
  split_ifs with hp
  · push_cast
    rw [← zpow_natCast, Int.toNat_of_nonneg (sub_nonneg.2 (h e he hp)), mul_left_comm, ← zpow_add₀ two_ne_zero]
    congr 2
    ring
  · simp
/-- 用idealEqLog D w/2^k控制coeffSum -/
private lemma coeffLePow {k:ℕ} (h: ∀ e ∈ w.coeff.support, P e → (k:ℤ) ≤ suppLeUniv e) :
    (|coeffSum P w| : ℝ) ≤ idealEqLog D w/2^k := by
  refine le_trans ?_ (div_le_div_of_nonneg_right coeffBd16 (by positivity))
  rw [coeffEqCoeff, Rat.cast_sum, sum_div]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun e he => ?_)
  split_ifs with hp
  · push_cast
    rw [abs_mul, div_eq_mul_inv, ← zpow_natCast, ← zpow_neg, abs_of_pos (zpow_pos (two_pos (α := ℝ)) _)]
    exact mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ one_le_two (neg_le_neg (h e he hp))) (abs_nonneg _)
  · rw [Rat.cast_zero, abs_zero]
    positivity
/-- 用idealEqLog控制comapBd -/
lemma subPosSumLe (hi:1 ≤ i) (h:CoeffSupp 0 i w):(|comapBd H i w| : ℝ) ≤ idealEqLog D w := by
  simpa [comapBd] using coeffLePow (D := D) (k := 0) fun e he hw => (subPos2 (H := H) hi h he hw).1.le
/-- 验证二进循环的AMAlg2 -/
lemma coeffPos (hi:1 ≤ i) (h:CoeffSupp 0 i w):AMAlg2 (-(H (i-1):ℤ)) (comapBd H i w) :=
  coeffSum_2 fun _ he hw => (subPos2 hi h he hw).2
/-- 改写证i+1换成i不改变comapBd -/
lemma add139 (hi:1 ≤ i) (h:CoeffSupp 0 i w) (hH:H (i-1) ≤ H i):comapBd H (i+1) w = comapBd H i w := by
  refine coeffSum7 fun e he => ?_
  rw [addIff27 (h.mono le_rfl (Nat.le_succ i)) he, and_iff_left_iff_imp]
  intro hw
  obtain ⟨h1, h2⟩ := subPos2 hi h he hw
  exact ⟨h1, h2.trans (Int.ofNat_le.2 hH)⟩
/-- 将comapBd值化为z/2^H 0 -/
lemma finsuppEqPow4 (h:0 < H 0) (z:ℤ) :
    comapBd H 1 (normEqCastGt (Finsupp.single 0 (H 0))*(z:sm3)) = z/2^H 0 := by
  have hw:RangeSm H 1 (Finsupp.single 0 (H 0)) := by simpa [RangeSm] using h
  rw [comapBd, mul_comm, coeffSum6, normEqCastGt, coeffEqPow, ite_eq_left hw, finsuppEqK2]
  simp [div_eq_mul_inv]
/-- 化简得CoreH ε a a -/
lemma CoreH.reflA {ε:ℚ} (h:0 ≤ ε) (a:ℚ):CoreH ε a a := ⟨0, by simpa using h⟩
/-- 环化简得CoreH (ε+ε') a c -/
lemma CoreH.trans {ε ε' a b c:ℚ} (h:CoreH ε a b) (h':CoreH ε' b c):CoreH (ε+ε') a c := by
  obtain ⟨z, hz⟩ := h
  obtain ⟨z', hz'⟩ := h'
  refine ⟨z+z', le_trans ?_ ((abs_add_le _ _).trans (add_le_add hz hz'))⟩
  refine le_of_eq (congrArg _ ?_)
  push_cast
  ring
/-- 二进循环中有CoreH ε' a b -/
lemma CoreH.mono {ε ε' a b:ℚ} (h:CoreH ε a b) (h':ε ≤ ε'):CoreH ε' a b := h.imp fun _ k => k.trans h'
/-- 化简得CoreH ε (a+c) (b+c) -/
lemma CoreH.elimSumType {ε a b:ℚ} (h:CoreH ε a b) (c:ℚ):CoreH ε (a+c) (b+c) := by
  simpa only [CoreH, add_sub_add_right_eq_sub] using h
/-- 构造CoreH所需见证 -/
theorem trunc {c s:ℕ} (h:CoeffSupp 0 (i+1) w) (hn:idealEqLog D w ≤ 2^c) (hH:c+s ≤ H i) :
    CoreH (1/2^s) (comapBd H i w) (comapBd H (i+1) w) := by
  obtain ⟨z, hz⟩:AMAlg2 (-0) (coeffSum (fun e => RangeSm H i e ∧ suppLeUniv e ≤ 0) w) := coeffSum_2 fun _ _ h => h.2
  have finsuppSingle_53 := coeffLePow (D := D) (w := w) (k := c+s)
    (P := fun e => (RangeSm H i e ∧ ¬ suppLeUniv e ≤ 0) ∧ ¬ suppLeUniv e ≤ H i) fun e _ h => by have := h.2; omega
  have hnext:comapBd H (i+1) w = coeffSum (fun e => (RangeSm H i e ∧ ¬ suppLeUniv e ≤ 0) ∧ suppLeUniv e ≤ H i) w :=
    coeffSum7 fun e he => by rw [addIff27 h he, not_le, and_assoc]
  refine ⟨z, ?_⟩
  rw [hnext, comapBd, coeffSum5 fun e => suppLeUniv e ≤ 0, hz,
    coeffSum5 (P := fun e => RangeSm H i e ∧ ¬ suppLeUniv e ≤ 0) fun e => suppLeUniv e ≤ H i]
  have hle:idealEqLog D w/2^(c+s) ≤ 1/2^s := by
    rw [pow_add, ← div_div]
    exact div_le_div_of_nonneg_right ((div_le_one (by positivity)).2 hn) (by positivity)
  have hq: |coeffSum (fun e => (RangeSm H i e ∧ ¬ suppLeUniv e ≤ 0) ∧ ¬ suppLeUniv e ≤ H i) w| ≤ 1/2^s := by
    rw [← Rat.cast_le (K := ℝ)]
    push_cast
    exact finsuppSingle_53.trans hle
  convert hq using 2
  rw [neg_zero, zpow_zero]
  ring
/-- 按定义得MatFinsupp i w w -/
lemma MatFinsupp.reflA (w:sm3):MatFinsupp i w w := fun _ _ _ => rfl
/-- 改写得MatFinsupp i (a'*b') (a*b) -/
lemma MatFinsupp.mul {a' b':sm3} (h:MatFinsupp i a' a) (h':MatFinsupp i b' b):MatFinsupp i (a'*b') (a*b) := fun P hP L => by
  rw [← mul_assoc, h' P hP, mul_right_comm, h P hP, mul_assoc, mul_comm b]
/-- 逐项证求和保持MatFinsupp -/
lemma MatFinsupp.mprA {s:Finset ι} {f f':ι → sm3} (h: ∀ k ∈ s, MatFinsupp i (f' k) (f k)) :
    MatFinsupp i (∑ k ∈ s, f' k) (∑ k ∈ s, f k) := fun P hP L => by
  rw [mul_sum, mul_sum, coeffSumE, coeffSumE]
  exact sum_congr rfl fun k hk => h k hk P hP L
/-- 对s归纳证连乘保持MatFinsupp -/
lemma MatFinsupp.inlMemInr {s:Finset ι} {f f':ι → sm3} (h: ∀ k ∈ s, MatFinsupp i (f' k) (f k)) :
    MatFinsupp i (∏ k ∈ s, f' k) (∏ k ∈ s, f k) := by
  induction s using Finset.induction_on with
  | empty => exact MatFinsupp.reflA _
  | insert k s hk ih =>
    rw [prod_insert hk, prod_insert hk]
    exact (h k (mem_insert_self _ _)).mul (ih fun l hl => h l (mem_insert_of_mem hl))
/-- L*a'换成L*a不改变comapBd -/
lemma MatFinsupp.comapBd {a':sm3} (h:MatFinsupp i a' a) (L:sm3):comapBd H i (L*a') = comapBd H i (L*a) :=
  h _ (fun e k => finsuppIff2 le_rfl e k) L
/-- 选取b实现n:ℤ等式 -/
private lemma signEqSum: ∀ {c n:ℕ}, n < 2^c → ∃ b:Fin c → SignType, (n:ℤ) = ∑ k, (b k:ℤ)*2^k.1
  | 0, n, h => ⟨Fin.elim0, by simpa using h⟩
  | c+1, n, h => by
    by_cases hn:n < 2^c
    · obtain ⟨b, hb⟩ := signEqSum hn
      exact ⟨Fin.snoc (α := fun _ => SignType) b 0, by simp [Fin.sum_univ_castSucc, hb]⟩
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (not_lt.1 hn)
      obtain ⟨b, hb⟩ := signEqSum (c := c) (n := m) (by rw [pow_succ] at h; omega)
      exact ⟨Fin.snoc (α := fun _ => SignType) b 1, by simp [Fin.sum_univ_castSucc, hb]⟩
/-- 选取b实现z等式 -/
lemma expBd5 {c:ℕ} {z:ℤ} (h: |z| ≤ 2^c) :
    ∃ b:Fin (c+1) → SignType, z = ∑ k, (b k:ℤ)*2^k.1 := by
  have hlt:z.natAbs < 2^(c+1) := by
    have:z.natAbs ≤ 2^c := by exact_mod_cast (Int.natCast_natAbs z).trans_le h
    exact this.trans_lt (Nat.pow_lt_pow_succ one_lt_two)
  obtain ⟨b, hb⟩ := signEqSum hlt
  rcases Int.natAbs_eq z with e | e
  · exact ⟨b, e.trans hb⟩
  · exact ⟨fun k => -b k, by rw [e, hb]; simp⟩
/-- 用求和定义mat384 -/
def mat384 {R:Type} [Fintype R] (v:R → ℕ) (d:ℕ) (n:R → ℕ):mat7 := ∑ k, Finsupp.single (v k) ((n k:ℤ)-d)
section mat384
variable {R:Type} [Fintype R] {v:R → ℕ} {d:ℕ}
/-- 将mat384值化为(n r:ℤ)-d -/
private lemma matEqSub5 (hvAux:v.Injective) (n:R → ℕ) (r:R):mat384 v d n (v r) = (n r:ℤ)-d := by
  rw [mat384, Finsupp.finsetSum_apply, Fintype.sum_eq_single r fun r' hr => Finsupp.single_eq_of_ne (hvAux.ne hr).symm,
    Finsupp.single_eq_same]
/-- 改写得mat384 v d n j=0 -/
private lemma matEqZero85 (n:R → ℕ) (hj:j ∉ Set.range v):mat384 v d n j = 0 := by
  rw [mat384, Finsupp.finsetSum_apply]
  exact sum_eq_zero fun r _ => Finsupp.single_eq_of_ne fun e => hj ⟨r, e.symm⟩
/-- 用外延性证函数为单射 -/
private lemma matGt64 (hvAux:v.Injective) {N:ℕ} :
    Function.Injective fun n:R → Fin N => mat384 v d fun r => n r := fun n n' h => by
  ext r
  have := congrArg (fun e:mat7 => e (v r)) h
  simp only [matEqSub5 hvAux] at this
  omega
/-- 选取n实现mat384等式 -/
private lemma matEqE (hvAux:v.Injective) {e:mat7} (hl:lengthA e ≤ d) (he: ∀ j ∈ e.support, j ∈ Set.range v) :
    ∃ n:R → Fin (2*d+1), (mat384 v d fun r => n r) = e := by
  have hb: ∀ r, (e (v r)).natAbs ≤ d := fun r => (natAbsBd7 e _).trans hl
  refine ⟨fun r => ⟨(e (v r)+d).toNat, by have := hb r; omega⟩, Finsupp.ext fun j => ?_⟩
  by_cases hj:j ∈ Set.range v
  · obtain ⟨r, rfl⟩ := hj
    have := hb r
    simp only [matEqSub5 hvAux]
    omega
  · rw [matEqZero85 _ hj, Finsupp.notMem_support_iff.1 (mt (he j) hj)]
end mat384
/-- 化简验证MatFinsupp -/
private lemma monoSubm (s:SignType) (k:ℕ):MatFinsupp i (mono i (s, -(k:ℤ))) (((s:ℤ)*2^k:ℤ):sm3) :=
  fun P hP L => by
    rw [coeffSum3 hP (mono3 _ le_rfl (Nat.lt_succ_self i)), depFinsupp2, mul_comm L, coeffSum6, mul_comm]
    simp
/-- 选取函数b满足MatFinsupp -/
theorem indicator2 {R:Type} [Fintype R] {v:R → ℕ} (hvAux:v.Injective) {c:ℕ} (hD:0 < D) (h:idealEqLog D w ≤ 2^c)
    (hw: ∀ e ∈ w.coeff.support, ∀ j ∈ e.support, j ∈ Set.range v) :
    ∃ b:(R → Fin (2*(D*c)+1)) → Fin (c+1) → SignType,
      MatFinsupp i (∑ n, ∑ k, normEqCastGt (mat384 v (D*c) fun r => n r)*mono i (b n k, -(k.1:ℤ))) w := by
  set ex:(R → Fin (2*(D*c)+1)) → mat7 := fun n => mat384 v (D*c) fun r => n r with hex
  choose b hb using fun n => expBd5 (evalLeMax h (ex n))
  refine ⟨b, ?_⟩
  have hsupp:w.coeff.support ⊆ univ.image ex := fun e he => by
    obtain ⟨n, hn⟩ := matEqE hvAux (finBd hD h he) (hw e he)
    exact mem_image.2 ⟨n, mem_univ _, hn⟩
  have hsum: ∑ n, ∑ k, normEqCastGt (ex n)*(((b n k:ℤ)*2^k.1:ℤ):sm3) = w := by
    conv_rhs => rw [← AddMonoidAlgebra.sum_coeff_single w,
      Finsupp.sum_of_support_subset _ hsupp _ fun _ _ => AddMonoidAlgebra.single_zero _,
      sum_image (matGt64 hvAux).injOn]
    refine sum_congr rfl fun n _ => ?_
    rw [← mul_sum, ← Int.cast_sum, ← hb n, smEqAlg, normEqCastGt, AddMonoidAlgebra.single_mul_single, add_zero, one_mul]
  rw [← hsum]
  exact MatFinsupp.mprA fun n _ => MatFinsupp.mprA fun k _ => (MatFinsupp.reflA _).mul (monoSubm _ _)
end
end APF.DCB
end

/- P.M56743 -/
section
namespace APF.DCB
open Finset hPow7 Classical
open MulSec (zMod)
open W (F)
open Comp (CompH fldNorm valLeOne kId powLt injA sumE)
open Fintype (card)
noncomputable section
variable [Val]
/-- 由sumE推得smGtAdd -/
lemma smGtAdd (n:ℕ): ∀ {ι:Type} {a b c:(ι → F) → Fin n → F} {ci:(ι → F) → F}, (∀ i, CompH (a · i)) →
    (∀ i, CompH (b · i)) → (∀ i, CompH (c · i)) → CompH ci →
    sm14 (6*n+1) fun x => adjTop (fldNorm (c x) = fldNorm (a x)+fldNorm (b x)+(ci x).val) := by
  induction n with
  | zero => exact fun _ _ _ hi => sm40 (smGt2 hi hi hi fun o _ _ => 0 = o.val) fun x => by simp [sumE]
  | succ n ih =>
    intro ι a b c ci ha hb hc hi
    have v: ∀ t, CompH fun x:ι ⊕ Bool → F => x (.inr t) := fun t => CompH.exHt _
    refine sm27 (smGt6 (smGt3 (smGt3
      (smGt2 (v false) ((ha 0).suppAlg Sum.inl) ((hb 0).suppAlg Sum.inl) fun e p q => e = p+q) (smGt3
      (smGt2 (v false) (v true) ((ha 0).suppAlg Sum.inl) fun e c i => e = 0 → c = i) (smGt3
      (smGt2 (v false) (v true) (hi.suppAlg Sum.inl) fun e c q => e = 1 → c = q)
      (smGt2 (v false) ((hc 0).suppAlg Sum.inl) (hi.suppAlg Sum.inl) fun e c q => c = e+q))))
      (ih (fun i => (ha i.succ).suppAlg Sum.inl) (fun i => (hb i.succ).suppAlg Sum.inl)
        (fun i => (hc i.succ).suppAlg Sum.inl) (v true)))
      (fun x t => cond t (if a x 0 = b x 0 then a x 0 else ci x) (a x 0+b x 0)) fun x u => ?_)
      (by simp; omega)
    have e: ∀ c:Fin (n+1) → F, fldNorm c = (c 0).val+2*fldNorm fun i => c i.succ := fun c => by
      simp only [sumE, Fin.sum_univ_succ, mul_sum, Fin.val_succ, pow_succ, Fin.val_zero, pow_zero, mul_one]
      congr 1; exact sum_congr rfl fun i _ => by ring
    simp only [Sum.elim_inl, Sum.elim_inr, e (a x), e (b x), e (c x), funext_iff, Bool.forall_bool, cond]
    generalize (fldNorm fun i => a x i.succ) = A, (fldNorm fun i => b x i.succ) = B, (fldNorm fun i => c x i.succ) = C,
      a x 0 = p, b x 0 = q, c x 0 = r, ci x = i, u false = y, u true = z
    have k: ∀ p q r i y z:F, y = p+q ∧ (y = 0 → z = p) ∧ (y = 1 → z = i) ∧ r = y+i ↔
      (y = p+q ∧ z = if p = q then p else i) ∧ r.val+2*z.val = p.val+q.val+i.val := by decide
    have k2A: ∀ p q i:F, (if p = q then p else i).val = (p.val+q.val+i.val)/2 := by decide
    rw [k, and_assoc]
    refine and_congr_right fun h => ?_
    have := ZMod.val_lt r
    rw [h.2, k2A]; omega
/-- 用基数定义addBd2 -/
def addBd2 {J:Type} [Fintype J] (S:J → Prop) (t:ℕ):ℕ := #{j | S j ∧ (Fintype.equivFin J j:ℕ) < t}
omit [Val] in
/-- 把addBd2化为基数 -/
lemma addBdE {J:Type} [Fintype J] (S:J → Prop):addBd2 S (card J) = #{j | S j} := by simp [addBd2]
/-- 用sum_congr推出sm14 -/
lemma smGtBd {ι J:Type} [Fintype J] [Nonempty ι] {w:ℕ} {act:(ι → F) → J → F}
    {r:(ι → F) → Fin (card J+1) → Fin w → F} (ha: ∀ j, CompH (act · j)) (hr: ∀ t k, CompH (r · t k)) :
    sm14 ((card J+1)*(6*w+1)) fun x =>
      adjTop (∀ t, fldNorm (r x t) = addBd2 (act x · = 1) t) := by
  let e := Fintype.equivFin J
  have z: ∀ i:Fin w, CompH fun _:ι → F => (0:Fin w → F) i := fun _ => CompH.const _
  refine sm40 (sm27 (smGt3 (smGtAdd w z z (hr 0) (CompH.const 0)) (smGt fun t:Fin (card J) =>
    smGtAdd w (hr t.castSucc) z (hr t.succ) (ha (e.symm t)))) (by simp [add_mul, add_comm])) fun x => propextExactsEq ?_
  have k: ∀ t:Fin (card J), addBd2 (act x · = 1) (t+1) =
      addBd2 (act x · = 1) t+(act x (e.symm t)).val := fun t => by
    have:(act x (e.symm t)).val = ∑ j, if j = e.symm t then (if act x j = 1 then 1 else 0) else 0 := by
      rcases (by decide: ∀ c:F, c = 0 ∨ c = 1) (act x (e.symm t)) with c | c <;> simp [c, ZMod.val_one]
    simp only [this, addBd2, card_filter, ← sum_add_distrib, Equiv.eq_symm_apply, Fin.ext_iff]
    exact sum_congr rfl fun j _ => by grind
  have z0:fldNorm (0:Fin w → F) = 0 := by simp [sumE]
  simp only [z0, ZMod.val_zero, add_zero]
  refine ⟨fun h => ⟨by simp [h, addBd2], fun t => by rw [h, h]; exact k t⟩, fun h t => ?_⟩
  induction t using Fin.induction with
  | zero => simp [h.1, addBd2]
  | succ t ih => rw [h.2, ih]; exact (k t).symm
/-- 验证和满足card -/
theorem actOut:HtOneIdeal := fun ι J Kv _ _ σ n act val out hJA ha hvAux ho => by
  rcases n.eq_zero_or_pos with rfl | hn
  · exact sm40 oneGt fun x => by simp
  let e := Fintype.equivFin J
  let B := Fin (card J+1) × Fin (σ+1) ⊕ Fin n
  have w: ∀ t, CompH fun x:ι ⊕ B → F => x (.inr t) := fun t => CompH.exHt _
  have hlt: ∀ m ≤ card J+n, fldNorm (valLeOne (σ+1) m) = m := fun m hm => kId (by rw [pow_succ]; omega)
  have hc: ∀ (p:J → Prop) t, addBd2 p t ≤ card J+n := fun p t => (card_le_univ _).trans (by omega)
  refine sm27 (smGt6 (smGt3 (smGt3 (smGtBd (fun j => (ha j).suppAlg Sum.inl) fun t k => w (.inl (t, k)))
    (smGt fun i:Fin n => DCB.smSmGt5.smGt7 (σ+1) (fun k => CompH.const (valLeOne (σ+1) i k))
      (fun k => w (.inl (.last _, k))) (CompH.const 0) (w (.inr i)))) (smGt3
    (smGt fun i:Fin n × Kv => smGt2 (w (.inr i.1)) ((ho i.1 i.2).suppAlg Sum.inl) (CompH.const 0)
      fun a b _ => a ≠ 1 → b = 0)
    (tagNofun _ (J ⊕ Fin n) (Bool × Fin (σ+1)) Kv σ
      (fun x j k => j.elim (fun j => cond k.1 (x (.inr (.inl ((e j).castSucc, k.2))))
        (if act (fun i => x (.inl i)) j = 1 then 0 else valLeOne (σ+1) (e j+1) k.2))
        fun i:Fin n => cond k.1 (valLeOne (σ+1) i k.2) 0)
      (fun x j => j.elim (val fun i => x (.inl i)) (out fun i => x (.inl i))) (by simpa using hJA) ?_ ?_)))
    (fun x => Sum.elim (fun p => valLeOne (σ+1) (addBd2 (act x · = 1) p.1) p.2)
      fun i => adjTop (i < addBd2 (act x · = 1) (card J))) fun x b => ?_) ?_
  · rintro (j | j) ⟨_ | _, k⟩
    exacts [((ha j).suppAlg Sum.inl).map fun c => if c = 1 then 0 else _, w _, CompH.const _, CompH.const _]
  · rintro (j | j) k
    exacts [(hvAux j k).suppAlg Sum.inl, (ho j k).suppAlg Sum.inl]
  swap
  · simp only [B, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    generalize card J = m, card Kv = k
    have a1:(m+n)*(k+σ+1)*1 ≤ (m+n)*(k+σ+1)*(σ+1)^2 :=
      Nat.mul_le_mul_left _ (Nat.pow_pos (by omega))
    have a2:(m+n)*(2*(σ+1)+k+1)*(σ+1)^2 ≤ (m+n)*(3*(k+σ+1))*(σ+1)^2 := by
      gcongr; omega
    nlinarith [Nat.zero_le (m*k), Nat.zero_le (n*k), Nat.zero_le (m*σ), Nat.le_mul_of_pos_left σ hn]
  simp only [Sum.elim_inl, Sum.elim_inr, zero_ne_one, and_false, or_false]
  refine (and_congr_left' ⟨fun h => funext ?_, ?_⟩).trans (and_congr_right ?_)
  · rintro (⟨t, k⟩ | i)
    · exact congrFun (injA ((h.1 t).trans (hlt _ (hc _ _)).symm)) k
    · have := h.2 i
      rw [h.1, hlt _ (by omega)] at this
      exact iffAE.2 this
  · rintro rfl
    simp only [Sum.elim_inl, Sum.elim_inr]
    refine ⟨fun t => hlt (addBd2 (act x · = 1) t) (hc _ _), fun i => ?_⟩
    rw [hlt _ (hc _ _), hlt _ (by omega), ← iffAE]; rfl
  rintro rfl
  have hvAux: ∀ a ≤ card J+n, ∀ b ≤ card J+n, (∀ k, valLeOne (σ+1) a k = valLeOne (σ+1) b k) → a = b :=
    fun a h b h' H => by rw [← hlt a h, funext H, hlt b h']
  have h0: ∀ j, ¬ ∀ k, valLeOne (σ+1) (e j+1) k = 0 := fun j H => by
    have := hlt (e j+1) (by omega)
    rw [funext H] at this; simp [sumE] at this
  have hr: ∀ j, addBd2 (act x · = 1) (e j) = rkLeMinpoly (act x · = 1) j := fun j => rfl
  have hr': ∀ j, rkLeMinpoly (act x · = 1) j ≤ card J+n := fun j => hr j ▸ hc _ _
  simp only [Sum.forall, Sum.elim_inl, Sum.elim_inr, funext_iff (α := Bool × _), Prod.forall,
    Bool.forall_bool, cond, Fin.val_castSucc, hr, ne_eq, iffAE.1 rfl]
  refine ⟨fun h i => ?_, fun h => ⟨fun i k hi => ?_, ?_⟩⟩
  · by_cases hi:i < addBd2 (act x · = 1) (card J)
    · obtain ⟨j, h1, h2⟩ := nId5 (S := (act x · = 1)) (hi.trans_eq (addBdE _))
      rw [← h2, difPosNegEq (S := (act x · = 1)) h1]
      exact ((h.2.1 j).2 i (by simp [h1, h2])).symm
    · rw [valEqZero180 ((addBdE _).ge.trans (not_lt.1 hi))]; exact funext fun k => h.1 i k hi
  · rw [h, valEqZero180 ((addBdE _).ge.trans (not_lt.1 hi))]; rfl
  have k: ∀ j (i:Fin n), (∀ k, (if act x j = 1 then 0 else valLeOne (σ+1) (e j+1) k) = 0) →
      (∀ k, valLeOne (σ+1) (rkLeMinpoly (act x · = 1) j) k = valLeOne (σ+1) i k) → val x j = out x i := fun j i a b => by
    by_cases hj:act x j = 1
    · rw [h, ← hvAux _ (hr' _) _ (by omega) b, difPosNegEq (S := (act x · = 1)) hj]
    · exact absurd (by simpa [hj] using a) (h0 j)
  refine ⟨fun j => ⟨fun j' H => congrArg (val x) (?_:j = j'), fun i H => k j i H.1 H.2⟩, fun i =>
    ⟨fun j H => (k j i (fun k => (H.1 k).symm) fun k => (H.2 k).symm).symm,
      fun i' H => congrArg _ (Fin.ext (hvAux _ (by omega) _ (by omega) H.2))⟩⟩
  by_cases a:act x j = 1 <;> by_cases a':act x j' = 1 <;> simp only [a, a', ite_true, ite_false] at H
  · exact iEqJ (S := (act x · = 1)) a a' (hvAux _ (hr' _) _ (hr' _) H.2)
  · exact absurd (fun k => (H.1 k).symm) (h0 _)
  · exact absurd H.1 (h0 _)
  · exact e.injective (Fin.ext (by have := hvAux _ (by omega) _ (by omega) H.1; omega))
omit [Val] in
/-- 反证核对u条件 -/
lemma argInlEqDeduction {J ι A V:Type} [Fintype J] [Fintype A] [Fintype V] (nm:J → ι ⊕ A)
    (h: ∀ a, ∃ j, nm j = .inr a) (x:ι → V) (G:(J → V) → sm3) :
    ∑ u:J → V, adjTop ((∀ j j', nm j = nm j' → u j = u j') ∧ ∀ j i, nm j = .inl i → u j = x i)*G u =
      ∑ a:A → V, G fun j => Sum.elim x a (nm j) := by
  choose s hs using h
  refine (Fintype.sum_of_injective (fun a j => Sum.elim x a (nm j)) (fun a b e => funext fun i => by
    simpa [hs] using congrFun e (s i)) _ _ (fun u hu => ?_) fun a => ?_).symm
  · by_contra hNeA
    have := prodIndep (left_ne_zero_of_mul hNeA)
    refine hu ⟨fun a => u (s a), funext fun j => ?_⟩
    dsimp only
    rcases e:nm j with i | a
    exacts [(this.2 j i e).symm, this.1 _ _ (by rw [hs, e])]
  · rw [propextExactsEq (iff_true_intro ⟨fun j j' e => by simp [e], fun j i e => by simp [e]⟩)]; simp
omit [Val] in
/-- 选取A控制card A -/
private lemma relGtElim2 {ι:Type} {s:ℕ} {Φ:(ι → F) → sm3} (h:SmVal s Φ) :
    ∃ (A C:Type) (_:Fintype A) (_:Fintype C) (arg:C → Fin 3 → ι ⊕ A) (rel:C → (Fin 3 → F) → SignType),
      card A ≤ s ∧ card C ≤ s ∧
      ∀ x, Φ x = ∑ a:A → F, ∏ c, ((rel c fun t => Sum.elim x a (arg c t):SignType):sm3) := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := h
  refine ⟨A, C, _, _, fun c t => arg c (.inl t), fun c => (rel c).elim id fun k => k.1.elim, h1, h2,
    fun x => (h3 x).trans (sum_congr rfl fun a _ => prod_congr rfl fun c _ => ?_)⟩
  dsimp only
  rcases rel c with r | k
  exacts [rfl, k.1.elim]
omit [Val] in
/-- 选取A控制card A -/
private lemma relGtElim3 {ι S:Type} [Fintype S] {s:ℕ} {Φ:(ι → F) → sm3} (h:SmVal s Φ) (hS:s+1 ≤ card S) :
    ∃ (A:Type) (_:Fintype A) (nm:S × Option (Fin 3) → ι ⊕ A) (rel:S → (Fin 3 → F) → SignType),
      card A ≤ s+1 ∧ (∀ a, ∃ j, nm j = .inr a) ∧
      ∀ x, Φ x = ∑ a:A → F, ∏ c, ((rel c fun t => Sum.elim x a (nm (c, t)):SignType):sm3) := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := relGtElim2 h
  obtain ⟨e⟩:Nonempty (A ⊕ Unit ↪ S) := Function.Embedding.nonempty_of_card_le (by simp; omega)
  obtain ⟨f⟩:Nonempty (Option C ↪ S) := Function.Embedding.nonempty_of_card_le (by simp; omega)
  let d := Function.invFun f
  have hd: ∀ c, d (f c) = c := Function.leftInverse_invFun f.injective
  refine ⟨A ⊕ Unit, inferInstance, fun j => j.2.elim (.inr (Function.invFun e j.1)) fun t =>
    (d j.1).elim (.inr (.inr ())) fun c => (arg c t).map id .inl,
    fun c v => if c ∈ Set.range f then (d c).elim (if v 0 = 0 then 1 else 0) (rel · v) else 1, by simpa,
    fun a => ⟨(e a, none), congrArg _ (Function.leftInverse_invFun e.injective a)⟩, fun x => ?_⟩
  rw [h3, inlEqSum]
  refine sum_congr rfl fun a _ => ?_
  refine (sum4 (0:Unit → F) fun _ => _).symm.trans (sum_congr rfl fun u _ => ?_)
  rw [← Fintype.prod_of_injective f f.injective _ _ (fun c hc => by simp only [hc, ite_false, SignType.coe_one])
    fun c => rfl, Fintype.prod_option]
  simp only [Set.mem_range_self, ite_true, hd, Option.elim, Sum.elim_inr, funext_iff, Unique.forall_iff]
  refine congrArg₂ _ (by by_cases q:u () = 0 <;> simp [q])
    (prod_congr rfl fun c _ => congrArg _ (congrArg _ (funext fun t => ?_)))
  cases arg c t <;> rfl
/-- 逐项证s对和的封闭性 -/
theorem signCard:CardSm2 := fun P _ T s σ hσ hK => by
  let S := Fin (s+1) × Option (Fin 3)
  let D := Fin T ⊕ Fin (s+1) × (Fin 3 → F) × SignType ⊕ (S ⊕ P) × Fin (σ+T)
  have cS:card S = (s+1)*4 := by simp [S]
  have c3A:card SignType = 3 := rfl
  obtain ⟨Θ, h1, h2⟩ := tagIsEmptyNonemp ((D ⊕ P) ⊕ S) (S ⊕ P) (Fin (σ+T)) Unit (σ+2) T (fun i => .inl (.inl (.inl i)))
    (fun x j k => x (.inl (.inl (.inr (.inr (j, k)))))) (fun x j _ => x (j.elim .inr fun p => .inl (.inr p)))
    (by rw [Fintype.card_sum, cS, pow_add]; omega) (fun _ _ => CompH.exHt _) fun _ _ => CompH.exHt _
  refine ⟨D, inferInstance, _, ?_, smProdGt.mono (elimGt2 (mat25 h1 (smProdGt.loc (smGtProd fun c:Fin (s+1) =>
    smGtProd fun v:(Fin 3 → F) × SignType => smEqRel (.exHt (.inl (.inl (.inr (.inl (c, v))))))
      (Sum.elim (fun t => .inr (c, some t)) fun _ => .inr (c, none))
      (.inl fun y => if y = v.1 then v.2 else 1))))) ?_, fun Φ h => ?_⟩
  · simp [D, cS, c3A]
    nlinarith [Nat.zero_le (s*σ), Nat.zero_le (s*T), Nat.zero_le (card P*σ), Nat.zero_le (card P*T),
      Nat.mul_le_mul_left (s+1) hK]
  · simp only [Fintype.card_sum, cS, c3A, Fintype.card_fin, Fintype.card_unit, Fintype.card_fun, ZMod.card,
      Fintype.card_prod]
    have a1:((s+1)*4+card P)*(σ+T+1+1)*(σ+2+T+1)^2 ≤
      (4*(s+card P+1))*(2*(σ+T+1))*(3*(σ+T+1))^2 := by gcongr ?_ * ?_ * ?_^2 <;> omega
    have a2:(s+card P+1)*1 ≤ (s+card P+1)*(σ+T+1)^3 :=
      Nat.mul_le_mul_left _ (Nat.pow_pos (by omega))
    nlinarith [Nat.zero_le (card P)]
  have hT:0 < 2^T := by positivity
  obtain ⟨A, _, nm, rel, k1A, k2A, k3⟩ := relGtElim3 (S := zMod T × Fin (s+1)) h (by simp; nlinarith)
  clear h
  obtain ⟨cd⟩:Nonempty ((zMod T × P) ⊕ A ↪ zMod (σ+T)) := Function.Embedding.nonempty_of_card_le (by
    simp [pow_add]; nlinarith [Nat.mul_le_mul_right (2^T) (by omega:s+card P+1 ≤ 2^σ)])
  refine ⟨fun g => Sum.elim g (Sum.elim (fun p => adjTop (rel (g, p.1) p.2.1 = p.2.2)) fun p =>
    cd (p.1.elim (fun j => nm ((g, j.1), j.2)) fun q => .inl (g, q)) p.2), fun x => ?_⟩
  rw [k3, ← argInlEqDeduction nm k2A _ fun u => ∏ c, ((rel c fun t => u (c, t):SignType):sm3)]
  refine Fintype.sum_equiv ⟨fun u j => u j.1.1 (j.1.2, j.2), fun u g j => u ((g, j.1), j.2),
    fun _ => rfl, fun _ => rfl⟩ _ _ fun u => ?_
  rw [h2 _ fun _ _ => rfl, Fintype.prod_prod_type]
  refine congrArg₂ _ (propextExactsEq ?_) (prod_congr rfl fun g _ => prod_congr rfl fun c _ => by
    simp [Fintype.prod_prod_type, iffAE.1 rfl, MatOver.ev, apply_ite (SignType.cast:SignType → sm3)])
  simp only [Sum.forall, Sum.elim_inl, Sum.elim_inr, funext_iff (α := Unit), forall_const, Equiv.coe_fn_mk]
  simp only [cd.injective.eq_iff, S, Prod.forall, Sum.inl.injEq, Prod.mk.injEq]
  grind
/-- 验证二进循环的CompH -/
theorem actOutMat:SmTag := argRel
/-- 验证幂满足card -/
theorem consMvP:TagCard := tagNofun
/-- 验证和满足card -/
theorem actMat2:HtOneIdeal := actOut
/-- 二进循环中s对和的封闭性 -/
theorem matA403:CardSm2 := signCard
/-- 验证二进循环的MonoArg -/
theorem mat12:MonoArg := smProdGt
end
end APF.DCB
end

/- P.M48715 -/
section
namespace APF.DCB.AbsHom
open Finset Classical
open Fintype (card)
noncomputable section
/-- 由toFun构造polyE -/
def polyE (i k:ℕ):mat7 →+ (Fin i → ZMod k) where
  toFun e j := (e j:ℤ)
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp
/-- 用条件集定义box -/
def box (i d:ℕ):Set mat7 := {e | (∀ j ∈ e.support, j < i) ∧ lengthA e ≤ d}
/-- 分类得(e j).natAbs≤lengthA e -/
lemma natAbsBd7 (e:mat7) (j:ℕ):(e j).natAbs ≤ lengthA e := by
  by_cases hj:j ∈ e.support
  · exact single_le_sum (f := fun k => (e k).natAbs) (fun _ _ => Nat.zero_le _) hj
  · simp [Finsupp.notMem_support_iff.1 hj]
/-- 构造Set.InjOn所需见证 -/
lemma injPoly (i d:ℕ):Set.InjOn (polyE i (2*d+1)) (box i d) := by
  intro e he e' heAux h
  ext j
  by_cases hj:j < i
  · have hdvd:((2*d+1:ℕ):ℤ) ∣ e' j-e j :=
      (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (congrFun h ⟨j, hj⟩)
    have h1 := (natAbsBd7 e j).trans he.2
    have h2 := (natAbsBd7 e' j).trans heAux.2
    have := Int.eq_zero_of_abs_lt_dvd hdvd (by rw [abs_lt]; omega)
    omega
  · rw [Finsupp.notMem_support_iff.1 fun k => hj (he.1 j k), Finsupp.notMem_support_iff.1 fun k => hj (heAux.1 j k)]
/-- 选取φ满足归属条件 -/
lemma zEqAlg (i d:ℕ) (P:mat7 → Prop) :
    ∃ φ:AddMonoidAlgebra ℤ (Fin i → ZMod (2*d+1)) →+ ℚ, ∀ w:sm3, (∀ e ∈ w.coeff.support, e ∈ box i d) →
      coeffSum P w = φ (AddMonoidAlgebra.mapDomainRingHom ℤ (polyE i (2*d+1)) w) := by
  let s := Function.invFunOn (polyE i (2*d+1)) (box i d)
  refine ⟨AddMonoidHom.mk' (fun v => coeffSum P (AddMonoidAlgebra.mapDomain s v)) fun v v' => ?_, fun w hw => ?_⟩
  · rw [AddMonoidAlgebra.mapDomain_add, coeffSum2]
  · refine congrArg (coeffSum P) (AddMonoidAlgebra.coeff_injective ?_)
    change w.coeff = Finsupp.mapDomain s (Finsupp.mapDomain (polyE i (2*d+1)) w.coeff)
    rw [← Finsupp.mapDomain_comp, Finsupp.mapDomain_congr (g := id), Finsupp.mapDomain_id]
    exact fun e he => (injPoly i d).leftInvOn_invFunOn (hw e he)
/-- 将φ (a*b)展开为系数和 -/
lemma mulEqCoeff {G:Type} [Fintype G] [AddMonoid G] (φ:AddMonoidAlgebra ℤ G →+ ℚ)
    (a b:AddMonoidAlgebra ℤ G):φ (a*b) = ∑ g, a.coeff g*φ (.single g 1*b) := by
  have ha:a = ∑ g, a.coeff g • AddMonoidAlgebra.single g 1 := by
    ext g
    simp
  conv_lhs => rw [ha, sum_mul, map_sum]
  exact sum_congr rfl fun g _ => by rw [smul_mul_assoc, map_zsmul, zsmul_eq_mul]
/-- 逐项时用积控制秩 -/
theorem matLeCard6 {X Y M:Type} [Fintype X] [Fintype Y] [Fintype M] {i d:ℕ} (P:mat7 → Prop) (T:X → Y → sm3)
    (A:M → X → sm3) (B:M → Y → sm3) (hT: ∀ x y, T x y = ∑ m, A m x*B m y)
    (prodMulDistribHprod: ∀ x y, ∀ e ∈ (T x y).coeff.support, e ∈ box i d) :
    (Matrix.of fun x y => coeffSum P (T x y)).rank ≤ (2*d+1)^i*card M := by
  obtain ⟨φ, hφ⟩ := zEqAlg i d P
  set π := AddMonoidAlgebra.mapDomainRingHom ℤ (polyE i (2*d+1))
  let A':Matrix X ((Fin i → ZMod (2*d+1)) × M) ℚ := Matrix.of fun x k => (π (A k.2 x)).coeff k.1
  let B':Matrix ((Fin i → ZMod (2*d+1)) × M) Y ℚ := Matrix.of fun k y => φ (.single k.1 1*π (B k.2 y))
  have hAB:(Matrix.of fun x y => coeffSum P (T x y)) = A'*B' := by
    ext x y
    rw [Matrix.of_apply, hφ _ (prodMulDistribHprod x y), hT, map_sum, map_sum, Matrix.mul_apply, Fintype.sum_prod_type_right]
    exact sum_congr rfl fun m _ => by rw [map_mul, mulEqCoeff]; rfl
  rw [hAB]
  refine (Matrix.rank_mul_le_left _ _).trans (A'.rank_le_card_width.trans_eq ?_)
  simp
variable {X:Type} [Fintype X]
/-- 用连乘控制绝对值 -/
lemma detLeCard5 (A:Matrix X X ℚ) (r:X → ℚ) (h: ∀ x y, |A x y| ≤ r x) :
    |A.det| ≤ (card X).factorial * ∏ x, r x := by
  rw [← Matrix.det_transpose, Matrix.det_apply', ← Fintype.card_perm, ← nsmul_eq_mul, ← card_univ]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_card_nsmul _ _ _ fun σ _ => ?_)
  have hs: |((Equiv.Perm.sign σ:ℤ):ℚ)| = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e | e <;> simp [e]
  rw [abs_mul, hs, one_mul, abs_prod]
  exact prod_le_prod₀ (fun _ _ => abs_nonneg _) fun x _ => h x _
/-- 由Matrix.of构造normLeFn -/
def normLeFn (S:Finset X) (A E:Matrix X X ℚ):Matrix X X ℚ := Matrix.of fun x y => if x ∈ S then A x y else E x y
/-- 用A.rank控制基数 -/
lemma rankBd7L (A E:Matrix X X ℚ) (S:Finset X) (h:(normLeFn S A E).det ≠ 0) :
    Finset.card S ≤ A.rank := by
  have h1 := (Matrix.linearIndependent_rows_of_det_ne_zero h).comp (fun x:S => x.1) Subtype.val_injective
  have h2:LinearIndependent ℚ fun x:S => A.row x := by
    convert h1 using 1
    ext x y
    change A x y = normLeFn S A E x y
    simp [normLeFn]
  rw [Matrix.rank_eq_finrank_span_row, ← Fintype.card_coe, ← finrank_span_eq_card h2]
  exact Submodule.finrank_mono (Submodule.span_mono (by rintro _ ⟨x, rfl⟩; exact ⟨x, rfl⟩))
/-- 逐项时用积控制绝对值 -/
lemma detCard (A E:Matrix X X ℚ) {a ε:ℚ} (hε:0 < ε) (hABd6:ε ≤ a) (hA: ∀ x y, |A x y| ≤ a)
    (hE: ∀ x y, |E x y| ≤ ε) :
    |(A+E).det| ≤ 2^card X*((card X).factorial*(ε^card X*(a/ε)^A.rank)) := by
  have hexpAux:(A+E).det = ∑ S:Finset X, (normLeFn S A E).det := by
    refine ((Matrix.detRowAlternating (n := X) (R := ℚ)).map_add_univ A E).trans (sum_congr rfl fun S _ => ?_)
    refine congrArg Matrix.det (Matrix.ext fun x y => ?_)
    by_cases hx:x ∈ S
    · exact (congrFun (S.piecewise_eq_of_mem A E hx) y).trans (ite_eq_left hx).symm
    · exact (congrFun (S.piecewise_eq_of_notMem A E hx) y).trans (ite_eq_right hx).symm
  have hcard:(2:ℚ)^card X = card (Finset X) := by simp
  have h1:1 ≤ a/ε := (one_le_div hε).2 hABd6
  rw [hexpAux, hcard, ← nsmul_eq_mul, ← card_univ]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_card_nsmul _ _ _ fun S _ => ?_)
  by_cases h0:(normLeFn S A E).det = 0
  · rw [h0, abs_zero]; positivity
  refine (detLeCard5 _ (fun x => ε*if x ∈ S then a/ε else 1) fun x y => ?_).trans ?_
  · by_cases hx:x ∈ S
    · simpa [normLeFn, hx, mul_div_cancel₀ _ hε.ne'] using hA x y
    · simpa [normLeFn, hx] using hE x y
  · rw [prod_mul_distrib, prod_const, card_univ, prod_ite_mem, univ_inter, prod_const]
    have := rankBd7L A E S h0
    gcongr
/-- 用外延性得1≤|(1-2•Z).det| -/
lemma oneLeDet (Z:Matrix X X ℤ):1 ≤ |(1-2 • Z).det| := by
  refine Int.one_le_abs fun h0 => ?_
  have h := (Int.castRingHom (ZMod 2)).map_det (1-2 • Z)
  have h2:(Int.castRingHom (ZMod 2)).mapMatrix (2 • Z) = 0 := by
    rw [map_nsmul]
    ext x y
    rw [Matrix.smul_apply, two_nsmul, CharTwo.add_self_eq_zero, Matrix.zero_apply]
  rw [h0, map_zero, map_sub, map_one, h2, sub_zero, Matrix.det_one] at h
  exact zero_ne_one h
/-- 反证时用幂控制(4:ℚ)的幂 -/
lemma cardBd59 (A:Matrix X X ℚ) {h:ℕ} (hN:0 < card X) (hA: ∀ x y, |A x y| ≤ 2^h)
    (hc: ∀ x y, CoreH (1/(16*card X)) (adjTop (x = y)/2) (A x y)) :
    (4:ℚ)^card X ≤ (2^h*(16*card X))^A.rank := by
  choose z hz using hc
  set N := card X
  have hN':(1:ℚ) ≤ N := by exact_mod_cast hN
  let E:Matrix X X ℚ := Matrix.of fun x y => adjTop (x = y)/2-z x y-A x y
  have hE: ∀ x y, |E x y| ≤ 1/(16*N) := fun x y => by
    simpa only [E, Matrix.of_apply, sub_right_comm] using hz x y
  have hodd:1 ≤ 2^N * |(A+E).det| := by
    have hM:(Int.castRingHom ℚ).mapMatrix (1-2 • Matrix.of z) = (2:ℚ) • (A+E) := by
      ext x y
      simp only [E, Matrix.one_apply, indep5, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sub_apply,
        Matrix.smul_apply, Matrix.add_apply, Matrix.of_apply]
      split_ifs
      · simp; ring
      · simp
    have h1:(1:ℚ) ≤ |(((1-2 • Matrix.of z).det:ℤ):ℚ)| := by exact_mod_cast oneLeDet (Matrix.of z)
    rwa [← eq_intCast (Int.castRingHom ℚ), RingHom.map_det, hM, Matrix.det_smul, abs_mul, abs_pow, abs_two] at h1
  have hle:(1:ℚ)/(16*N) ≤ 2^h :=
    (div_le_one (by positivity)).2 (by linarith) |>.trans (one_le_pow₀ one_le_two)
  have hdetAux := detCard A E (by positivity) hle hA hE
  have hfac:(N.factorial:ℚ) ≤ N^N := by exact_mod_cast N.factorial_le_pow
  rw [div_div_eq_mul_div, div_one] at hdetAux
  generalize ((2:ℚ)^h*(16*N))^A.rank = R at hdetAux ⊢
  have hR:0 ≤ R := by
    by_contra hneg
    have:(2:ℚ)^N*(N.factorial*((1/(16*N))^N*R)) < 0 :=
      mul_neg_of_pos_of_neg (by positivity) (mul_neg_of_pos_of_neg (by positivity)
        (mul_neg_of_pos_of_neg (by positivity) (not_le.1 hneg)))
    exact (abs_nonneg _).not_gt (hdetAux.trans_lt this)
  calc (4:ℚ)^N = 4^N*1 := (mul_one _).symm
    _ ≤ 4^N*(2^N*(2^N*(N^N*((1/(16*N))^N*R)))) := by
        refine mul_le_mul_of_nonneg_left (hodd.trans ?_) (by positivity)
        refine mul_le_mul_of_nonneg_left (hdetAux.trans ?_) (by positivity)
        gcongr
    _ = (4*2*2*N*(1/(16*N)))^N*R := by simp only [mul_pow]; ring
    _ = R := by rw [show (4*2*2*N*(1/(16*N)):ℚ) = 1 by field_simp; norm_num, one_pow, one_mul]
/-- 用积控制card X -/
theorem cardLeRank (A:Matrix X X ℚ) {h:ℕ} (hA: ∀ x y, |A x y| ≤ 2^h)
    (hc: ∀ x y, CoreH (1/(16*card X)) (adjTop (x = y)/2) (A x y)) :
    card X ≤ A.rank*(h+Nat.log 2 (card X)+8) := by
  rcases (card X).eq_zero_or_pos with h0 | hN
  · omega
  have h1:4^card X ≤ (2^h*(16*card X))^A.rank := by exact_mod_cast cardBd59 A hN hA hc
  have h2:2^h*(16*card X) ≤ 2^(h+Nat.log 2 (card X)+8) := by
    have := Nat.lt_pow_succ_log_self one_lt_two (card X)
    rw [add_assoc, pow_add, pow_add]
    exact Nat.mul_le_mul_left _ (by omega)
  have h3:2^card X ≤ (2^(h+Nat.log 2 (card X)+8))^A.rank :=
    ((Nat.pow_le_pow_left (by norm_num) _).trans h1).trans (Nat.pow_le_pow_left h2 _)
  rwa [← pow_mul, Nat.pow_le_pow_iff_right one_lt_two, mul_comm] at h3
end
end APF.DCB.AbsHom
end

/- P.M83253 -/
section
namespace APF.DCB.AbsHom
open Finset hPow7 Classical
open Fintype (card)
noncomputable section
section
variable {k k':ℤ} {a b:ℚ} {ι:Type}
/-- 环化简得AMAlg2 k' a -/
lemma destZpowAdd (h:AMAlg2 k a) (hk:k' ≤ k):AMAlg2 k' a := by
  obtain ⟨z, rfl⟩ := h
  obtain ⟨n, rfl⟩ := Int.le.dest hk
  exact ⟨2^n*z, by rw [zpow_add₀ two_ne_zero, zpow_natCast]; push_cast; ring⟩
/-- 化简得AMAlg2 k 0 -/
lemma someA:AMAlg2 k 0 := ⟨0, by simp⟩
/-- 环化简得AMAlg2 k (a+b) -/
lemma some3 (h:AMAlg2 k a) (h':AMAlg2 k b):AMAlg2 k (a+b) := by
  obtain ⟨z, rfl⟩ := h
  obtain ⟨z', rfl⟩ := h'
  exact ⟨z+z', by push_cast; ring⟩
/-- 环化简得AMAlg2 k (a-b) -/
lemma some2 (h:AMAlg2 k a) (h':AMAlg2 k b):AMAlg2 k (a-b) := by
  obtain ⟨z, rfl⟩ := h
  obtain ⟨z', rfl⟩ := h'
  exact ⟨z-z', by push_cast; ring⟩
/-- 环化简得AMAlg2 (k+k') (a*b) -/
lemma zpowNeZero (h:AMAlg2 k a) (h':AMAlg2 k' b):AMAlg2 (k+k') (a*b) := by
  obtain ⟨z, rfl⟩ := h
  obtain ⟨z', rfl⟩ := h'
  exact ⟨z*z', by rw [zpow_add₀ two_ne_zero]; push_cast; ring⟩
/-- 分类得AMAlg2 0 (adjTop p) -/
lemma exactsA (p:Prop):AMAlg2 0 (adjTop p) := by
  by_cases hp:p
  exacts [⟨1, by simp [hp]⟩, ⟨0, by simp [hp]⟩]
/-- 求和保持AMAlg2 -/
lemma sumMem7 {s:Finset ι} {f:ι → ℚ} (h: ∀ j ∈ s, AMAlg2 k (f j)):AMAlg2 k (∑ j ∈ s, f j) :=
  sum_induction _ _ (fun _ _ => some3) someA h
/-- 对s归纳证求和保持AMAlg2 -/
lemma sumProd2 (s:Finset ι) {k:ι → ℤ} {f:ι → ℚ} (h: ∀ j, AMAlg2 (k j) (f j)) :
    AMAlg2 (∑ j ∈ s, k j) (∏ j ∈ s, f j) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1, by simp⟩
  | insert j s hj ih => rw [sum_insert hj, prod_insert hj]; exact zpowNeZero (h j) ih
end
/-- 分类得ev (adjTop p)=adjTop p -/
lemma someEq (p:Prop):ev (adjTop p) = adjTop p := by
  by_cases hp:p
  · simpa [hp] using smEqZ3 1
  · simpa [hp] using smEqZ3 0
/-- 对s归纳，将ev展开为连乘 -/
lemma coeff16 {ι:Type} (s:Finset ι) (f:ι → sm3):ev (∏ j ∈ s, f j) = ∏ j ∈ s, ev (f j) := by
  induction s using Finset.induction_on with
  | empty => simpa using smEqZ3 1
  | insert j s hj ih => rw [prod_insert hj, prod_insert hj, searchMvP, ih]
variable {U:Type} [Fintype U] {σ:ℕ}
/-- 把求和化为和 -/
lemma sumEqAdd {K:Type} [AddCommMonoid K] (f:amAlg → K) :
    ∑ t, f t = f none+(f (some true)+f (some false)) := by
  rw [Fintype.sum_option, Fintype.sum_bool]
/-- 由add_assoc推得cond3 -/
lemma cond3 (w:(U → Bool) → ℚ) (g:U → amAlg → ℚ) :
    ∑ st:U → amAlg, w (fun u => decide (st u = some false)) * ∏ u, g u (st u) =
      ∑ S:U → Bool, w S * ∏ u, cond (S u) (g u (some false)) (∑ t, g u t-g u (some false)) := by
  have hfac: ∀ (u:U) (v:Bool), cond v (g u (some false)) (∑ t, g u t-g u (some false)) =
      ∑ t, adjTop (v = decide (t = some false))*g u t := fun u v => by
    rw [sumEqAdd, sumEqAdd]
    cases v
    · simp [← add_assoc]
    · simp
  simp only [hfac, ← sum8, prod_mul_distrib, prodId, ← funext_iff, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun st _ => ?_
  simp only [mul_left_comm (w _), sum4]
/-- 分类时用商控制连乘 -/
lemma cardDivLeOne {e:ℕ} (g:U → amAlg → ℚ) (hI: ∀ u, |∑ t, g u t| ≤ 1)
    (hE: ∀ u, |g u (some false)| ≤ 1/2^e) :
    |∑ st:U → amAlg, adjTop (σ < #{u | st u = some false}) * ∏ u, g u (st u)| ≤ 2^(2*card U)/2^(e*σ) := by
  have he:(1:ℚ)/2^e ≤ 1 := (div_le_one (by positivity)).2 (one_le_pow₀ one_le_two)
  have hS := cond3 (fun S => adjTop (σ < #{u | S u = true})) g
  simp only [decide_eq_true_eq] at hS
  have htermA: ∀ S:U → Bool, |adjTop (σ < #{u | S u = true}) *
      ∏ u, cond (S u) (g u (some false)) (∑ t, g u t-g u (some false))| ≤ 2^card U*(1/2^e)^σ := by
    intro S
    by_cases hσ:σ < #{u | S u = true}
    swap
    · rw [valEqZero9 hσ, zero_mul, abs_zero]; positivity
    rw [one2 hσ, one_mul, abs_prod]
    calc _ ≤ ∏ u, 2*(if S u = true then (1:ℚ)/2^e else 1) := by
          refine prod_le_prod₀ (fun _ _ => abs_nonneg _) fun u _ => ?_
          have h1 := hI u
          have h2 := hE u
          have h3 := abs_nonneg (g u (some false))
          cases S u
          · simp only [Bool.cond_false, Bool.false_eq_true, ite_false]
            linarith [abs_sub (∑ t, g u t) (g u (some false))]
          · simp only [Bool.cond_true, ite_true]
            linarith
      _ = 2^card U*(1/2^e) ^ #{u | S u = true} := by
          rw [prod_mul_distrib, prod_const, card_univ, ← prod_filter, prod_const]
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by positivity) he hσ.le) (by positivity)
  rw [hS]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ _ fun S _ => htermA S).trans_eq ?_)
  have hcard:card (U → Bool) = 2^card U := by simp
  rw [card_univ, hcard, nsmul_eq_mul, two_mul, pow_add, pow_mul, one_div_pow]
  push_cast
  ring
/-- 由单调性证连乘保持AMAlg2 -/
lemma cardA51 {b ζ:ℕ} (g:U → amAlg → ℚ) (hI: ∀ u, AMAlg2 0 (∑ t, g u t))
    (hE: ∀ u, AMAlg2 (-b) (g u (some false))) (hZImpl: ∀ u, AMAlg2 ζ (g u (some true))) (st:U → amAlg)
    (hσ:σ < #{u | st u = some true}):AMAlg2 (ζ*σ-b*card U) (∏ u, g u (st u)) := by
  have hX: ∀ u, AMAlg2 (-b) (g u none) := fun u => by
    have := some2 (destZpowAdd (hI u) (by omega)) (some3 (destZpowAdd (hZImpl u) (by omega)) (hE u))
    rwa [sumEqAdd, add_sub_cancel_right] at this
  have hfac: ∀ u, AMAlg2 ((if st u = some true then (ζ:ℤ) else 0)-b) (g u (st u)) := fun u => by
    rcases st u with _ | _ | _
    · simpa using hX u
    · simpa using hE u
    · exact destZpowAdd (hZImpl u) (by simp)
  refine destZpowAdd (sumProd2 univ hfac) ?_
  rw [sum_sub_distrib, ← sum_filter, sum_const, sum_const, card_univ, nsmul_eq_mul, nsmul_eq_mul, mul_comm _ (b:ℤ),
    mul_comm _ (ζ:ℤ)]
  gcongr
/-- 分类证核对1:ℚ与和相等 -/
lemma add249 (n:Bool → ℕ) :
    (1:ℚ) = adjTop (∀ b, n b ≤ σ)+adjTop (σ < n false)+adjTop (n false ≤ σ ∧ σ < n true) := by
  rw [Bool.forall_bool]
  simp only [← not_le]
  by_cases h:n false ≤ σ <;> by_cases h':n true ≤ σ <;> simp [h, h', -not_le]
end
end APF.DCB.AbsHom
end

/- P.M02841 -/
section
namespace APF.DCB
open Finset hPow7 Classical AbsHom
open Fintype (card)
noncomputable section
variable {D i:ℕ} {H:ℕ → ℕ}
/-- 用σ控制基数 -/
def CutOutWt {U:Type} [Fintype U] (σ:ℕ) (st:U → amAlg):Prop := ∀ b, #{u | st u = some b} ≤ σ
/-- 构造CoreH所需见证 -/
theorem hsplitMap {Y U:Type} [Fintype Y] [Fintype U] {c s h σ:ℕ} (p:AMAlgD) (ℓ:Y → ℚ) (I:Y → U → Prop)
    (g:Y → U → amAlg → ℚ) (hℓ: ∑ y, |ℓ y| ≤ 2^c) (valuationWithZero_4: ∀ y, AMAlg2 (-(h:ℤ)) (ℓ y))
    (hg: ∀ y u, ∑ t, g y u t = adjTop (I y u) ∧ |g y u (some false)| ≤ 1/2^p.e ∧
      AMAlg2 (-p.b) (g y u (some false)) ∧ AMAlg2 p.ζ (g y u (some true)))
    (hc:c+s ≤ h) (hp:p.SignVec h (card U) σ) :
    CoreH (1/2^s) (∑ y, ℓ y * ∏ u, adjTop (I y u))
      (∑ y, ℓ y * ∑ st:U → amAlg, adjTop (CutOutWt σ st) * ∏ u, g y u (st u)) := by
  set condFalse_2:Y → ℚ := fun y => ∑ st:U → amAlg, adjTop (σ < #{u | st u = some false}) * ∏ u, g y u (st u)
  set condFalse:Y → ℚ := fun y => ∑ st:U → amAlg,
    adjTop (#{u | st u = some false} ≤ σ ∧ σ < #{u | st u = some true}) * ∏ u, g y u (st u)
  have hsplit: ∀ y, (∏ u, adjTop (I y u):ℚ) =
      ∑ st:U → amAlg, adjTop (CutOutWt σ st) * ∏ u, g y u (st u)+condFalse_2 y+condFalse y := fun y => by
    simp only [condFalse_2, condFalse, ← sum_add_distrib, ← add_mul, ← fun u => (hg y u).1, ← sum8]
    refine sum_congr rfl fun st _ => ?_
    rw [CutOutWt, ← add249 fun b => #{u | st u = some b}, one_mul]
  have hE: ∀ y, |condFalse_2 y| ≤ 1/2^h := fun y => by
    refine (cardDivLeOne (g y) (fun u => ?_) fun u => (hg y u).2.1).trans ?_
    · rw [(hg y u).1]
      by_cases hI:I y u <;> simp [hI]
    · rw [div_le_div_iff₀ (by positivity) (by positivity), ← pow_add, one_mul, add_comm]
      exact pow_le_pow_right₀ one_le_two hp.1
  have hZImpl: ∀ y, AMAlg2 h (condFalse y) := fun y => sumMem7 fun st _ => by
    by_cases hst: #{u | st u = some false} ≤ σ ∧ σ < #{u | st u = some true}
    · rw [one2 hst, one_mul]
      refine destZpowAdd (cardA51 (g y) (fun u => (hg y u).1 ▸ exactsA _) (fun u => (hg y u).2.2.1)
        (fun u => (hg y u).2.2.2) st hst.2) ?_
      have:(h:ℤ)+p.b*card U ≤ p.ζ*σ := by exact_mod_cast hp.2
      linarith
    · rw [valEqZero9 hst, zero_mul]
      exact someA
  obtain ⟨z, hz⟩:AMAlg2 0 (∑ y, ℓ y*condFalse y) :=
    sumMem7 fun y _ => destZpowAdd (zpowNeZero (valuationWithZero_4 y) (hZImpl y)) (by omega)
  rw [zpow_zero, one_mul] at hz
  refine ⟨z, ?_⟩
  simp only [hsplit, mul_add, sum_add_distrib, hz]
  rw [add_assoc, add_sub_cancel_left, add_sub_cancel_right]
  calc |∑ y, ℓ y*condFalse_2 y| ≤ ∑ y, |ℓ y| * (1/2^h) :=
        (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hE y) (abs_nonneg _))
    _ ≤ 2^c*(1/2^h) := by rw [← sum_mul]; gcongr
    _ ≤ 1/2^s := by
        rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), ← pow_add, one_mul]
        exact pow_le_pow_right₀ one_le_two hc
/-- 用2^(u*(m+2))控制和式 -/
private lemma prodLePow5 {U:Type} [Fintype U] {m u σ:ℕ} (g:U → amAlg → sm3) (hg: ∀ v t, idealEqLog D (g v t) ≤ 2^m)
    (hU:card U ≤ u):idealEqLog D (∑ st:U → amAlg, adjTop (CutOutWt σ st) * ∏ v, g v (st v)) ≤ 2^(u*(m+2)) :=
  calc _ ≤ ∑ st:U → amAlg, ∏ v, idealEqLog D (g v (st v)) :=
        (sumBd2 _ _).trans (sum_le_sum fun st _ => mulLeCard.trans
          ((mul_le_of_le_one_left (valNN _ _) (oneBd3 _)).trans (prodBd _ _)))
    _ = ∏ v, ∑ t, idealEqLog D (g v t) := sum8 fun v t => idealEqLog D (g v t)
    _ ≤ ∏ _v:U, (2:ℝ)^(m+2) := by
        refine prod_le_prod₀ (fun v _ => sum_nonneg fun t _ => valNN _ _) fun v _ => ?_
        rw [sumEqAdd, pow_add]
        linarith [hg v none, hg v (some true), hg v (some false), pow_pos (two_pos:(0:ℝ) < 2) m]
    _ ≤ _ := by
        rw [prod_const, card_univ, ← pow_mul, mul_comm]
        exact pow_le_pow_right₀ one_le_two (Nat.mul_le_mul_right _ hU)
/-- 构造CoreH所需见证 -/
theorem sumLeMap {Y U:Type} [Fintype Y] [Fintype U] {c s h u σ:ℕ} {p:AMAlgD} (L:Y → sm3) (I:Y → U → Prop)
    (g:Y → U → amAlg → sm3) (hi:1 ≤ i) (h0:H (i-1) ≤ h) (h1:h ≤ H i) (hL: ∀ y, CoeffSupp 0 i (L y))
    (hn: ∑ y, idealEqLog D (L y) ≤ 2^c) (hg: ∀ y u, ConstSaturation D i p (I y u) (g y u)) (hU:card U ≤ u)
    (hc:c+u*(p.m+2)+s ≤ h) (hp:p.SignVec h u σ) :
    CoreH (2/2^s) (comapBd H i (∑ y, L y * ∏ u, adjTop (I y u)))
      (comapBd H (i+1) (∑ y, L y * ∑ st:U → amAlg, adjTop (CutOutWt σ st) * ∏ u, g y u (st u))) := by
  have hLeadDistinct: ∀ b:Y → sm3, (∀ y, CoeffSupp i (i+1) (b y)) →
      comapBd H i (∑ y, L y*b y) = ∑ y, comapBd H i (L y)*ev (b y) := fun b hb =>
    (coeffSumE _ _).trans (sum_congr rfl fun y _ => coeffSum3 (finsuppIff2 le_rfl) (hb y))
  have hep: ∀ y, CoeffSupp i (i+1) (∑ st:U → amAlg, adjTop (CutOutWt σ st) * ∏ u, g y u (st u)) := fun y =>
    CoeffSupp.mprA fun st _ => (SignExacts.adjTop _).epA.mul (CoeffSupp.inlMemInr fun v _ => (hg y v).epA _)
  have htRank: ∀ y, ev (∑ st:U → amAlg, adjTop (CutOutWt σ st) * ∏ u, g y u (st u)) =
      ∑ st:U → amAlg, adjTop (CutOutWt σ st) * ∏ u, ev (g y u (st u)) := fun y =>
    (coeffSumE _ _).trans (sum_congr rfl fun st _ => by rw [← ev, searchMvP, someEq, coeff16])
  have hℓ: ∑ y, |comapBd H i (L y)| ≤ 2^c := by
    have: ∑ y, (|comapBd H i (L y)| : ℝ) ≤ 2^c := (sum_le_sum fun y _ => subPosSumLe hi (hL y)).trans hn
    exact_mod_cast this
  have hA := hsplitMap (s := s) p (fun y => comapBd H i (L y)) I (fun y v t => ev (g y v t)) hℓ
    (fun y => destZpowAdd (coeffPos hi (hL y)) (neg_le_neg (Int.ofNat_le.2 h0)))
    (fun y v => ⟨(hg y v).sum, (hg y v).small, (hg y v).pole, (hg y v).div⟩) (by omega)
    ⟨by have := hp.1; omega, (Nat.add_le_add_left (Nat.mul_le_mul_left _ hU) _).trans hp.2⟩
  have hT:CoreH (1/2^s) (comapBd H i (∑ y, L y * ∑ st:U → amAlg, adjTop (CutOutWt σ st) * ∏ u, g y u (st u)))
      (comapBd H (i+1) (∑ y, L y * ∑ st:U → amAlg, adjTop (CutOutWt σ st) * ∏ u, g y u (st u))) := by
    refine trunc (D := D) (c := c+u*(p.m+2))
      (CoeffSupp.mprA fun y _ => ((hL y).mono le_rfl i.le_succ).mul ((hep y).mono i.zero_le le_rfl)) ?_ (hc.trans h1)
    calc _ ≤ ∑ y, idealEqLog D (L y)*2^(u*(p.m+2)) :=
          (sumBd2 _ _).trans (sum_le_sum fun y _ => mulLeCard.trans (mul_le_mul_of_nonneg_left
            (prodLePow5 (g y) (fun v => (hg y v).norm) hU) (valNN _ _)))
      _ ≤ _ := by rw [← sum_mul, pow_add]; gcongr
  rw [hLeadDistinct _ hep] at hT
  rw [hLeadDistinct _ fun y => (SignExacts.inlMemInr fun v => SignExacts.adjTop (I y v)).epA]
  simp only [htRank] at hT
  simp only [coeff16, someEq]
  exact (hA.trans hT).mono (le_of_eq (by ring))
/-- 构造ConstSaturation所需见证 -/
lemma ConstSaturation.sumSmallGt (p:AMAlgD):ConstSaturation D i p True fun s => adjTop (s = none) where
  epA _ := (SignExacts.adjTop _).epA
  sum := by simp [someEq]
  small := by rw [someEq]; simp
  pole := ⟨0, by rw [someEq]; simp⟩
  div := ⟨0, by rw [someEq]; simp⟩
  norm _ := (oneBd3 _).trans (one_le_pow₀ one_le_two)
/-- 推出ConstSaturation D i p' I g -/
lemma ConstSaturation.mono {p p':AMAlgD} {I:Prop} {g:amAlg → sm3} (h:ConstSaturation D i p I g) (h1:p'.e ≤ p.e) (h2:p.b ≤ p'.b)
    (h3:p'.ζ ≤ p.ζ) (h4:p.m ≤ p'.m):ConstSaturation D i p' I g where
  epA := h.epA
  sum := h.sum
  small := h.small.trans (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two h1))
  pole := destZpowAdd h.pole (by omega)
  div := destZpowAdd h.div (by omega)
  norm s := (h.norm s).trans (pow_le_pow_right₀ one_le_two h4)
/-- 用(2*d+1)^i*n控制秩 -/
theorem matLePow11 {X Y:Type} [Fintype X] [Fintype Y] {n:ℝ} {d:ℕ} (P:mat7 → Prop) (T:X → Y → sm3)
    (hT:idealPS6 n T) (he: ∀ x y, CoeffSupp 0 i (T x y)) (hd: ∀ x y, ∀ e ∈ (T x y).coeff.support, lengthA e ≤ d) :
    ((Matrix.of fun x y => coeffSum P (T x y)).rank:ℝ) ≤ (2*d+1)^i*n := by
  obtain ⟨M, iM, A, B, hM, hT⟩ := hT
  have h := matLeCard6 (i := i) (d := d) P T A B hT fun x y e h => ⟨fun j hj => (he x y e h j hj).2, hd x y e h⟩
  calc _ ≤ (((2*d+1)^i*card M:ℕ):ℝ) := Nat.cast_le.2 h
    _ ≤ _ := by push_cast; gcongr
/-- 用积控制card X -/
theorem cardLeRank_2 {X:Type} [Fintype X] {h:ℕ} (A:Matrix X X ℚ) (hA: ∀ x y, |A x y| ≤ 2^h)
    (hc: ∀ x y, CoreH (1/(16*card X)) (adjTop (x = y)/2) (A x y)) :
    card X ≤ A.rank*(h+Nat.log 2 (card X)+8) := cardLeRank A hA hc
namespace idealPS6
variable {X Y X' Y' J:Type} {n n':ℝ} {T T':X → Y → sm3}
/-- 二进循环中有idealPS6 n' T -/
lemma mono (h:idealPS6 n T) (e:n ≤ n'):idealPS6 n' T := by
  obtain ⟨M, iM, A, B, hM, hT⟩ := h
  exact ⟨M, iM, A, B, hM.trans e, hT⟩
/-- 改写得idealPS6 n T' -/
lemma congr (h:idealPS6 n T) (e: ∀ x y, T' x y = T x y):idealPS6 n T' := by
  rwa [show T' = T from funext₂ e]
/-- 构造idealPS6所需见证 -/
lemma comp (h:idealPS6 n T) (f:X' → X) (g:Y' → Y):idealPS6 n fun x y => T (f x) (g y) := by
  obtain ⟨M, iM, A, B, hM, hT⟩ := h
  exact ⟨M, iM, fun m x => A m (f x), fun m y => B m (g y), hM, fun x y => hT _ _⟩
/-- 逐项传递idealPS6条件 -/
lemma swap (h:idealPS6 n T):idealPS6 n fun y x => T x y := by
  obtain ⟨M, iM, A, B, hM, hT⟩ := h
  exact ⟨M, iM, B, A, hM, fun y x => (hT x y).trans (sum_congr rfl fun m _ => mul_comm _ _)⟩
/-- 构造idealPS6所需见证 -/
lemma left (f:X → sm3):idealPS6 1 fun x (_:Y) => f x :=
  ⟨Unit, inferInstance, fun _ => f, fun _ _ => 1, by simp, fun x y => by simp⟩
/-- 验证二进循环的idealPS6 -/
lemma right (f:Y → sm3):idealPS6 1 fun (_:X) y => f y := (left f).swap
/-- 推出idealPS6 (card X) T -/
lemma triv [Fintype X] (T:X → Y → sm3):idealPS6 (card X) T :=
  ⟨X, inferInstance, fun m x => adjTop (m = x), T, le_rfl, fun x y => (sum4 x fun m => T m y).symm⟩
/-- 逐项证idealPS6对积的封闭性 -/
lemma mul (h:idealPS6 n T) (h':idealPS6 n' T'):idealPS6 (n*n') fun x y => T x y*T' x y := by
  obtain ⟨M, iM, A, B, hM, hT⟩ := h
  obtain ⟨M', iM', A', B', hM', hT'⟩ := h'
  refine ⟨M × M', inferInstance, fun m x => A m.1 x*A' m.2 x, fun m y => B m.1 y*B' m.2 y, ?_, fun x y => ?_⟩
  · rw [Fintype.card_prod, Nat.cast_mul]
    exact mul_le_mul hM hM' (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans hM)
  · beta_reduce
    rw [hT, hT', sum_mul_sum, Fintype.sum_prod_type]
    exact sum_congr rfl fun m _ => sum_congr rfl fun m' _ => mul_mul_mul_comm ..
/-- 逐项证求和保持idealPS6 -/
lemma algMapIff [Fintype J] {T:J → X → Y → sm3} (h: ∀ j, idealPS6 n (T j)) :
    idealPS6 (card J*n) fun x y => ∑ j, T j x y := by
  choose M iM A B hM hT using h
  refine ⟨Σ j, M j, inferInstance, fun m => A m.1 m.2, fun m => B m.1 m.2, ?_, fun x y => ?_⟩
  · rw [Fintype.card_sigma, Nat.cast_sum, ← nsmul_eq_mul, ← card_univ]
    exact sum_le_card_nsmul _ _ _ fun j _ => hM j
  · rw [Fintype.sum_sigma]
    exact sum_congr rfl fun j _ => hT j x y
/-- 逐项证求和保持idealPS6 -/
lemma mprA [Fintype X'] [Fintype Y'] {T:X × X' → Y × Y' → sm3} (h:idealPS6 n T) :
    idealPS6 n fun x y => ∑ a, ∑ b, T (x, a) (y, b) := by
  obtain ⟨M, iM, A, B, hM, hT⟩ := h
  refine ⟨M, iM, fun m x => ∑ a, A m (x, a), fun m y => ∑ b, B m (y, b), hM, fun x y => ?_⟩
  simp only [hT, sum_mul_sum]
  calc ∑ a, ∑ b, ∑ m, A m (x, a)*B m (y, b) = ∑ a, ∑ m, ∑ b, A m (x, a)*B m (y, b) :=
        sum_congr rfl fun a _ => sum_comm
    _ = _ := sum_comm
end idealPS6
open W (F)
/-- 验证二进循环的idealPS6 -/
def CutWt {Λ:Type} (sd:Λ → Bool) (b:ℝ) (T:(Λ → F) → sm3):Prop :=
  idealPS6 (2^b) fun x y:Λ → F => T fun j => cond (sd j) y x j
namespace CutWt
variable {Λ Λ' J:Type} {sd:Λ → Bool} {b b':ℝ} {T T':(Λ → F) → sm3}
/-- 由单调性得CutWt sd b' T -/
lemma mono (h:CutWt sd b T) (e:b ≤ b'):CutWt sd b' T :=
  idealPS6.mono h (Real.rpow_le_rpow_of_exponent_le one_le_two e)
/-- 逐点得CutWt sd b T' -/
lemma congr (h:CutWt sd b T) (e: ∀ x, T' x = T x):CutWt sd b T' := by rwa [funext e]
/-- 构造CutWt所需见证 -/
lemma aevalIff:CutWt sd b fun _ => 0 :=
  ⟨Empty, inferInstance, fun _ _ => 0, fun _ _ => 0, by simp; positivity, fun x y => by simp⟩
/-- 用hg推出CutWt -/
lemma midFldGt {flag2:Λ' → Bool} (h:CutWt sd b T) (g:(Λ' → F) → Λ → F)
    (hg: ∀ i x y, (∀ j, flag2 j = sd i → x j = y j) → g x i = g y i):CutWt flag2 b fun x => T (g x) := by
  refine (idealPS6.comp h g g).congr fun x y => congrArg T (funext fun i => ?_)
  cases hi:sd i
  · exact hg i _ _ fun j hj => by rw [hj, hi, Bool.cond_false]
  · exact hg i _ _ fun j hj => by rw [hj, hi, Bool.cond_true]
/-- 二进循环中传递CutWt条件 -/
lemma suppAlg {flag2:Λ' → Bool} (h:CutWt sd b T) (r:Λ → Λ') (e: ∀ i, flag2 (r i) = sd i) :
    CutWt flag2 b fun x => T fun i => x (r i) := h.midFldGt _ fun i _ _ H => H _ (e i)
/-- 由同余性得CutWt sd 0 T -/
lemma detLog (p:Bool) (h: ∀ x y, (∀ j, sd j = p → x j = y j) → T x = T y):CutWt sd 0 T := by
  rw [CutWt, Real.rpow_zero]
  cases p
  · exact (idealPS6.left T).congr fun x y => h _ _ fun j hj => by rw [hj, Bool.cond_false]
  · exact (idealPS6.right T).congr fun x y => h _ _ fun j hj => by rw [hj, Bool.cond_true]
/-- 用幂律证CutWt对积的封闭性 -/
lemma mul (h:CutWt sd b T) (h':CutWt sd b' T'):CutWt sd (b+b') fun x => T x*T' x := by
  rw [CutWt, Real.rpow_add two_pos]
  exact idealPS6.mul h h'
/-- 按定义证求和保持CutWt -/
lemma inlMemInr [Fintype J] {b:J → ℝ} {T:J → (Λ → F) → sm3} (h: ∀ j, CutWt sd (b j) (T j)) :
    CutWt sd (∑ j, b j) fun x => ∏ j, T j x := by
  induction (univ:Finset J) using Finset.induction_on with
  | empty => exact detLog true fun _ _ _ => rfl
  | insert j s e i => simpa only [sum_insert e, prod_insert e] using (h j).mul i
/-- 逐项证求和保持CutWt -/
lemma mprA [Fintype Λ'] {T:(Λ ⊕ Λ' → F) → sm3} (p:Λ' → Bool) (h:CutWt (Sum.elim sd p) b T) :
    CutWt sd b fun x => ∑ u, T (Sum.elim x u) := by
  let e := (Equiv.piEquivPiSubtypeProd (fun j => p j = true) fun _ => F).symm
  have h' := idealPS6.mprA (idealPS6.comp h (fun z:(Λ → F) × ({j // ¬ p j = true} → F) => Sum.elim z.1 (e (0, z.2)))
    fun z:(Λ → F) × ({j // p j = true} → F) => Sum.elim z.1 (e (z.2, 0)))
  refine h'.congr fun x y => ?_
  beta_reduce
  rw [← e.sum_comp, Fintype.sum_prod_type, sum_comm]
  refine sum_congr rfl fun a _ => sum_congr rfl fun c _ => congrArg T (funext ?_)
  rintro (j | j)
  · cases hj:sd j <;> simp [hj]
  · cases hj:p j <;> simp [hj, e]
/-- 用detLog推出CutWt -/
lemma cutWtGt (i j:Λ):CutWt sd (if sd i = sd j then 0 else 1) fun x => adjTop (x i = x j) := by
  split_ifs with hij
  · exact detLog (sd i) fun x y e => by rw [e i rfl, e j hij.symm]
  · have h:idealPS6 (2^(1:ℝ)) fun a c:F => (adjTop (a = c):sm3) := (idealPS6.triv _).mono (by simp)
    cases hi:sd i
    · have hj:sd j = true := by simpa [hi] using hij
      exact (h.comp (· i) (· j)).congr fun x y => by simp only [hi, hj, Bool.cond_true, Bool.cond_false]
    · have hj:sd j = false := by simpa [hi] using hij
      exact (h.comp (· i) (· j)).swap.congr fun x y => by simp only [hi, hj, Bool.cond_true, Bool.cond_false]
/-- 由单调性证求和保持CutWt -/
lemma algMapIff [Fintype J] {n:ℕ} (hn:card J ≤ 2^n) {T:J → (Λ → F) → sm3} (h: ∀ j, CutWt sd b (T j)) :
    CutWt sd (b+n) fun x => ∑ j, T j x := by
  refine (idealPS6.algMapIff h).mono ?_
  rw [Real.rpow_add two_pos, Real.rpow_natCast, mul_comm]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hn) (by positivity)
end CutWt
end
end APF.DCB
end

/- P.M55494 -/
section
namespace APF.DCB
open Finset hPow7 Classical
open Fintype (card)
noncomputable section
variable {D lo hi:ℕ}
section
variable {Y X:Type} [Fintype Y]
/-- 用求和定义sm270 -/
def sm270 (w:Y → sm3) (r:Y → X) (x:X):sm3 := ∑ y, adjTop (x = r y)*w y
/-- 推出CoeffSupp lo hi (sm270 w r x) -/
lemma sm267 {w:Y → sm3} (h: ∀ y, CoeffSupp lo hi (w y)) (r:Y → X) (x:X):CoeffSupp lo hi (sm270 w r x) :=
  CoeffSupp.mprA fun y _ => (SignExacts.adjTop _).epA.mul (h y)
variable [Fintype X]
/-- 逐项证交换两重求和次序 -/
lemma smEqSum (w:Y → sm3) (r:Y → X) (G:X → sm3): ∑ x, sm270 w r x*G x = ∑ y, w y*G (r y) := by
  simp only [sm270, sum_mul, mul_assoc]
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum4 (r y) fun x => w y*G x
/-- 由sum_le_sum推得smLeSum2 -/
lemma smLeSum2 (w:Y → sm3) (r:Y → X): ∑ x, idealEqLog D (sm270 w r x) ≤ ∑ y, idealEqLog D (w y) := by
  refine (sum_le_sum fun x _ => sumBd2 _ _).trans ?_
  rw [sum_comm]
  refine sum_le_sum fun y _ => le_of_eq ?_
  rw [Fintype.sum_eq_single (r y) fun x hx => by rw [valEqZero9 hx, zero_mul, valEqZero8], one2 rfl, one_mul]
end
/-- 用2^(c+m)控制和式 -/
lemma sumLePow7 {A B:Type} [Fintype A] [Fintype B] {c m:ℕ} {L:A → sm3} {M:A → B → sm3}
    (hL: ∑ a, idealEqLog D (L a) ≤ 2^c) (hM: ∀ a, ∑ b, idealEqLog D (M a b) ≤ 2^m) :
    ∑ a, ∑ b, idealEqLog D (L a*M a b) ≤ 2^(c+m) := by
  calc ∑ a, ∑ b, idealEqLog D (L a*M a b) ≤ ∑ a, idealEqLog D (L a)*2^m := by
        refine sum_le_sum fun a _ => (sum_le_sum fun b _ => mulLeCard).trans ?_
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (hM a) (valNN _ _)
    _ ≤ 2^(c+m) := by
        rw [← sum_mul, pow_add]
        exact mul_le_mul_of_nonneg_right hL (by positivity)
/-- 用2^(g+m)控制和式 -/
lemma sumLePow2 {A:Type} [Fintype A] {g m:ℕ} {f:A → sm3} (hA:card A ≤ 2^g)
    (hf: ∀ a, idealEqLog D (f a) ≤ 2^m): ∑ a, idealEqLog D (f a) ≤ 2^(g+m) := by
  refine (sum_le_card_nsmul _ _ _ fun a _ => hf a).trans ?_
  rw [card_univ, nsmul_eq_mul, pow_add]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hA) (by positivity)
/-- 推出idealEqLog D (a*b)≤2^(c+m) -/
lemma mulLePow9 {a b:sm3} {c m:ℕ} (ha:idealEqLog D a ≤ 2^c) (hb:idealEqLog D b ≤ 2^m) :
    idealEqLog D (a*b) ≤ 2^(c+m) :=
  mulLeCard.trans (pow_add (2:ℝ) c m ▸ mul_le_mul ha hb (valNN _ _) (by positivity))
/-- 用2^(n*m)控制和式 -/
lemma prodLePow2 {Q A B:Type} [Fintype Q] [Fintype A] [Fintype B] {n m:ℕ} {M:Q → A → B → sm3}
    (hQ:card Q ≤ n) (hM: ∀ q, ∑ a, ∑ b, idealEqLog D (M q a b) ≤ 2^m) :
    ∑ y:(Q → A) × (Q → B), ∏ q, idealEqLog D (M q (y.1 q) (y.2 q)) ≤ 2^(n*m) := by
  calc _ = ∏ q, ∑ a, ∑ b, idealEqLog D (M q a b) := by simp only [Fintype.sum_prod_type, ← sum8]
    _ ≤ ∏ _:Q, 2^m :=
        prod_le_prod₀ (fun q _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => valNN _ _) fun q _ => hM q
    _ ≤ _ := by
        rw [prod_const, card_univ, ← pow_mul, mul_comm]
        exact pow_le_pow_right₀ one_le_two (Nat.mul_le_mul_right _ hQ)
section
variable {K Z A T T':Type} [AddCommMonoid K] [Fintype Z] [Fintype A] [Fintype T] [Fintype T']
/-- 逐项证交换两重求和次序 -/
lemma sum163 (G:Z → A → T → K): ∑ z, ∑ a, ∑ b, G z a b = ∑ a, ∑ b, ∑ z, G z a b :=
  sum_comm.trans (sum_congr rfl fun _ _ => sum_comm)
/-- 由sum_equiv推得sum112 -/
lemma sum112 (G:(Z × (T' × T) × (T' × T)) × A → K) :
    ∑ q, G q = ∑ a, ∑ b, ∑ q:(Z × T' × T') × A, G ((q.1.1, (q.1.2.1, a), (q.1.2.2, b)), q.2) := by
  simp only [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv
    ⟨fun q => (q.1.2.1.2, q.1.2.2.2, (q.1.1, q.1.2.1.1, q.1.2.2.1), q.2),
      fun p => ((p.2.2.1.1, (p.2.2.1.2.1, p.1), (p.2.2.1.2.2, p.2.1)), p.2.2.2), fun _ => rfl, fun _ => rfl⟩
    _ _ fun _ => rfl
end
namespace idealPS6
variable {X Y Y' J:Type} {n:ℝ}
/-- 二进循环中有0≤n -/
lemma valNonneg3 {T:X → Y → sm3} (h:idealPS6 n T):0 ≤ n :=
  let ⟨_, _, _, _, e, _⟩ := h; (Nat.cast_nonneg _).trans e
/-- 化简证求和保持idealPS6 -/
lemma xEqInr [Fintype Y'] {T:X → Y × Y' → sm3} (h:idealPS6 n T):idealPS6 n fun x y => ∑ b, T x (y, b) :=
  (idealPS6.mprA (X' := Unit) (h.comp Prod.fst id)).congr fun x y => by simp
/-- idealPS6对积的封闭性 -/
lemma zXH {T:X → Y → sm3} (h:idealPS6 n T) (f:Y → sm3):idealPS6 n fun x y => T x y*f y :=
  (h.mul (idealPS6.right f)).mono (mul_one n).le
/-- 验证积满足idealPS6 -/
lemma index [Fintype J] (A:J → X → sm3) (B:Y → sm3) (j:Y → J):idealPS6 (card J) fun x y => A (j y) x*B y :=
  ⟨J, inferInstance, A, fun m y => adjTop (m = j y)*B y, le_rfl, fun x y => by
    simp only [mul_left_comm (A _ x)]
    exact (sum4 (j y) fun m => A m x*B y).symm⟩
end idealPS6
/-- 展开得(A+B).rank≤A.rank+B.rank -/
lemma rankBd5 {X Y:Type} [Fintype Y] (A B:Matrix X Y ℚ):(A+B).rank ≤ A.rank+B.rank := by
  unfold Matrix.rank
  refine le_trans ?_ (Submodule.finrank_add_le_finrank_add_finrank _ _)
  refine Submodule.finrank_mono ?_
  rw [Matrix.mulVecLin_add]
  exact LinearMap.range_add_le _ _
/-- 构造logPos的见证 -/
lemma Frame.Flat.logPos {frameA:Frame} {i i' j h:ℕ} (hF:frameA.Flat i i' h) (e:i ≤ j) (e':j < i') :
    1 ≤ j ∧ frameA.H (j-1) ≤ h ∧ h ≤ frameA.H j :=
  ⟨hF.1.trans e, (hF.midFldGt e e'.le le_rfl).2.1, (hF.2.2 j e e').ge⟩
/-- 归纳证i+k换成i不改变comapBd -/
lemma frame2 {frameA:Frame} {i k h:ℕ} {w:sm3} (hF:frameA.Flat i (i+k) h) (he:CoeffSupp 0 i w) :
    comapBd frameA.H (i+k) w = comapBd frameA.H i w := by
  have all j (hj:j ≤ k):comapBd frameA.H (i+j) w = comapBd frameA.H i w := by
    induction j with
    | zero => rfl
    | succ j ih =>
      obtain ⟨h1, h2, h3⟩ := hF.logPos (j := i+j) (by omega) (by omega)
      rw [← ih (by omega)]
      exact add139 h1 (he.mono le_rfl (Nat.le_add_right ..)) (h2.trans h3)
  exact all k le_rfl
end
end APF.DCB
end
