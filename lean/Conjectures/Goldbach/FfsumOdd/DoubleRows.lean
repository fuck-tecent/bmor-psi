import Conjectures.Goldbach.FfsumOdd.Inserted
import Conjectures.Goldbach.FfsumOdd.GateRatios
import Conjectures.Goldbach.FfsumOdd.RowParameters
import Conjectures.Goldbach.FfsumOdd.UnitWindows
import Conjectures.Goldbach.FfsumOdd.RegularData

section

/-!
Adapted for arbitrary finite fields of odd order from
Conjectures.Goldbach.FfsumMass.CriticalDuoCells in CGandGameEngineLearner/goldbach-proofs,
commit 275fa8c, under the Apache License, Version 2.0.
The analytic argument follows Sihan Chen,
Critical polynomials and factorization patterns,
https://hexagonmath.org/2612.01695v1, CC BY 4.0.
-/

open OddCarrier
variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]


section CriticalDuo

/-!
# 双行的四个外部参数与指定余数

用 D,J,E,M 分别记第二个素因子、第一行余因子、第一个素因子、
第二行余因子。共同分母为 B = DJ，第二分子的指定余数为
F(E−D)/(EM) 模 B。选定每个单位类的一个普通多项式代表，
从而所有模数的标签可在同一类型中比较。
-/

open Polynomial Finset
open scoped Classical

namespace OddGoldbach.Critical

noncomputable section

/-- 双行的外部参数，顺序为 E₂,J₁,E₁,J₂。 -/
structure Duo where
  D : Poly
  J : Poly
  E : Poly
  M : Poly

/-- 第二分母。 -/
def Duo.B (p : Duo) := p.D*p.J

/-- 第一分母。 -/
def Duo.A (p : Duo) := p.E*p.M

/-- 由两侧相减得到的目标。 -/
def Duo.target (p : Duo) (F : Poly) := F*(p.E-p.D)

/-- 同一组外部参数决定的单位种子。 -/
def Duo.seed (p : Duo) (F : Poly) := rowSeed p.B (p.target F) p.A

/-- 剔除对角和互素性例外之后的双行。次数 u 对应较短的 M。 -/
structure Duo.Clean (p : Duo) (F : Poly) (v u w : ℕ) : Prop where
  primeD : p.D ∈ primes v
  primeE : p.E ∈ primes v
  short : p.M ∈ monics u
  long : p.J ∈ monics w
  distinct : p.E ≠ p.D
  pair : IsCoprime p.B p.A
  rhs : IsCoprime p.B (p.target F)

/-- 选择单位种子的多项式代表。 -/
def seedLift (B : Poly) (z : (AdjoinRoot B)ˣ) : Poly :=
  Classical.choose (AdjoinRoot.mk_surjective z.val)

/-- 双行的碰撞标签，保留分母的带序分解。 -/
def Duo.mark (p : Duo) (F : Poly) : Poly × Poly × Poly :=
  (p.D,p.J,seedLift p.B (p.seed F))

variable {p p' : Duo} {F : Poly} {v u w : ℕ}

/-- 代表多项式确实落在原单位类。 -/
theorem seedLift_eval (B : Poly) (z : (AdjoinRoot B)ˣ) :
    AdjoinRoot.mk B (seedLift B z) = z.val :=
  Classical.choose_spec (AdjoinRoot.mk_surjective z.val)

/-- 第二分母首一且次数固定。 -/
theorem Duo.Clean.base (hp : p.Clean F v u w) : monicAt (v+w) p.B :=
  monicAt_mul (mem_monics.mp (mem_filter.mp hp.primeD).1) (mem_monics.mp hp.long)

/-- 第一分母首一且次数固定。 -/
theorem Duo.Clean.other (hp : p.Clean F v u w) : monicAt (v+u) p.A :=
  monicAt_mul (mem_monics.mp (mem_filter.mp hp.primeE).1) (mem_monics.mp hp.short)

/-- 在选定代表上清去单位分母。 -/
theorem Duo.Clean.represent (hp : p.Clean F v u w) :
    p.B ∣ p.A*(p.mark F).2.2-p.target F := by
  rw [← AdjoinRoot.mk_eq_zero,map_sub,map_mul,sub_eq_zero]
  change AdjoinRoot.mk p.B p.A * AdjoinRoot.mk p.B (seedLift p.B (p.seed F)) = _
  rw [seedLift_eval,← classUnit_eval hp.pair,← Units.val_mul,seed,rowSeed,
    mul_comm,div_mul_cancel,classUnit_eval hp.rhs]

/-- 给定任意准入双行子集的平凡总数。 -/
theorem duo_card {S : Finset Duo} (h : ∀ p ∈ S, p.Clean F v u w) :
    S.card ≤ 𝓺^(2*v+u+w) := by
  let T := monics v ×ˢ monics w ×ˢ monics v ×ˢ monics u
  have hc : T.card = 𝓺^(2*v+u+w) := by
    simp only [T,card_product,card_monics,← pow_add]
    congr 1
    omega
  rw [← hc]
  apply card_le_card_of_injOn (fun p : Duo => (p.D,p.J,p.E,p.M))
  · intro p hp
    exact mem_product.mpr ⟨(mem_filter.mp (h p hp).primeD).1,mem_product.mpr
      ⟨(h p hp).long,mem_product.mpr ⟨(mem_filter.mp (h p hp).primeE).1,(h p hp).short⟩⟩⟩
  · rintro ⟨D,J,E,M⟩ _ ⟨D',J',E',M'⟩ _
    simp

end
end OddGoldbach.Critical

end CriticalDuo

section FFTriRows

namespace OddGoldbach

open Finset Polynomial
open scoped Classical
noncomputable section

namespace Pick
open Critical

variable {ι : Type*} {S : Finset ι} {E C : ι → Poly}
    {F J P R A : Poly} {v u Δ : ℕ}

def triTests (z : ℕ) (A C C' U B' B : Poly) : Tests :=
  fun P => {x | (P.natDegree ≤ z ∧ AdjoinRoot.mk P A + AdjoinRoot.mk P U * x = 0) ∨
    AdjoinRoot.mk P C - AdjoinRoot.mk P B' * x = 0 ∨
    AdjoinRoot.mk P C' - AdjoinRoot.mk P B * x = 0}

theorem tri_iff (z : ℕ) (A C C' U B' B P x : Poly) :
    AdjoinRoot.mk P x ∈ triTests z A C C' U B' B P ↔
      (P.natDegree ≤ z ∧ P ∣ A+U*x) ∨ P ∣ C-B'*x ∨ P ∣ C'-B*x := by
  simp only [triTests,Set.mem_ofPred_eq,← AdjoinRoot.mk_eq_zero,map_add,map_sub,map_mul]

theorem tri_survive {z y : ℕ} (h : z ≤ y) (A C C' U B' B x : Poly) :
    survives (triTests z A C C' U B' B) (primeSet y) x ↔
      rough z (A+U*x) ∧ rough y (C-B'*x) ∧ rough y (C'-B*x) := by
  simp only [survives,tri_iff,rough]
  constructor
  · intro hp
    refine ⟨fun P hv hd => hp P (primeSet_mono h hv) (.inl ⟨(mem_primeSet.mp hv).2.2,hd⟩),
      fun P hv hd => hp P hv (.inr (.inl hd)),fun P hv hd => hp P hv (.inr (.inr hd))⟩
  · rintro ⟨ha,hl,hr⟩ P hp (⟨hlow,hd⟩|hd|hd)
    · exact ha P (mem_primeSet.mpr ⟨(mem_primeSet.mp hp).1,(mem_primeSet.mp hp).2.1,hlow⟩) hd
    · exact hl P hp hd
    · exact hr P hp hd


end Pick

end
end OddGoldbach

end FFTriRows

section CriticalDuoValid

/-!
# 双行的仿射参数

记共同变量 X、同一外部参数的两个余因子 Y,Z。在整条参数行上有
E X + J Y = F 及 D X + M Z = F。自由参数 x 使三个坐标的变动量依次为
JM x，−EM x，−DJ x。由此可把第二余因子的投影写成单行投影，
第一余因子在第二次分组中则作为公共函数。
-/

open Polynomial Finset
open scoped Classical

namespace OddGoldbach.Critical

noncomputable section

open Pick

/-- 可用于双行消去估计的一组外部参数与仿射原点。 -/
structure Duo.Valid (p : Duo) (F X Y Z : Poly) (v u w h₁ h₂ z y : ℕ) : Prop where
  clean : p.Clean F v u w
  first : p.E*X+p.J*Y=F
  second : p.D*X+p.M*Z=F
  left : monicAt h₁ Y
  right : monicAt h₂ Z
  square : Squarefree p.B
  base : rough z p.B
  other : rough z p.A
  outer : rough y (p.J*p.M)
  unit : IsCoprime p.A Y

/-- 双行仿射函数在参数 x 的三个坐标及三个斜率。 -/
def Duo.frame (p : Duo) (X Y Z x : Poly) : Trio :=
  ⟨X+(p.J*p.M)*x,Y-p.A*x,Z-p.B*x,p.J*p.M,p.A,p.B⟩

/-- 每枚素因子上禁止的三个剩余类，第一侧可提早截断。 -/
def Duo.tests (p : Duo) (z : ℕ) (X Y Z : Poly) :=
  triTests z X Y Z (p.J*p.M) p.A p.B

variable {p : Duo} {F X Y Z x : Poly} {v u w h₁ h₂ z y m : ℕ}

/-- 第一方程在整条线上保持。 -/
theorem Duo.Valid.shift_first (h : p.Valid F X Y Z v u w h₁ h₂ z y) (x : Poly) :
    p.E*(p.frame X Y Z x).a+p.J*(p.frame X Y Z x).c₁=F := by
  rw [← h.first]
  simp only [frame,A]
  ring

/-- 第二方程在整条线上保持。 -/
theorem Duo.Valid.shift_second (h : p.Valid F X Y Z v u w h₁ h₂ z y) (x : Poly) :
    p.D*(p.frame X Y Z x).a+p.M*(p.frame X Y Z x).c₂=F := by
  rw [← h.second]
  simp only [frame,B]
  ring

/-- 消掉共同变量，得到用于单侧投影的方程。 -/
theorem Duo.Valid.combined (h : p.Valid F X Y Z v u w h₁ h₂ z y) :
    p.B*(-Y)+p.A*Z=p.target F := by
  unfold A B target
  linear_combination -p.D*h.first + p.E*h.second

/-- 第二分子在分母处是单位。 -/
theorem Duo.Valid.unit_right (h : p.Valid F X Y Z v u w h₁ h₂ z y) : IsCoprime p.B Z := by
  have hh := h.clean.rhs
  rw [← h.combined,add_comm] at hh
  exact (IsCoprime.mul_right_iff.mp hh.of_add_mul_left_right).2

/-- 两个分子沿本方向平移后依旧和各自的分母互素。 -/
theorem Duo.Valid.ready (h : p.Valid F X Y Z v u w h₁ h₂ z y) (x : Poly) :
    (p.frame X Y Z x).ready y := by
  have aux {C B : Poly} (hc : IsCoprime B C) : IsCoprime B (C-B*x) :=
    (same_unit (show B ∣ C-B*x-C from ⟨-x,by ring⟩)).mp hc
  exact ⟨h.outer,aux h.unit,aux h.unit_right⟩

/-- 在指定长度的自由窗口内，减去斜率倍数不改变次数和首项。 -/
theorem frame_monic {C B : Poly} {h d : ℕ} (hc : monicAt h C) (hb : monicAt d B)
    (hl : d+m ≤ h) (hx : x ∈ vectors m) : monicAt h (C-B*x) := by
  rw [sub_eq_add_neg]
  apply monicAt_add hc
  rw [degree_neg]
  have hh := (vector_mul hb.1.ne_zero).mpr hx
  rw [hb.2] at hh
  exact mem_vectors.mp (vector_raise hh hl)

/-- 第一分子的首项在自由窗口内固定。 -/
theorem Duo.Valid.frame_left (h : p.Valid F X Y Z v u w h₁ h₂ z y)
    (hl : v+u+m ≤ h₁) (hx : x ∈ vectors m) : monicAt h₁ (p.frame X Y Z x).c₁ :=
  frame_monic h.left h.clean.other hl hx

/-- 第二分子的首项在自由窗口内固定。 -/
theorem Duo.Valid.frame_right (h : p.Valid F X Y Z v u w h₁ h₂ z y)
    (hl : v+w+m ≤ h₂) (hx : x ∈ vectors m) : monicAt h₂ (p.frame X Y Z x).c₂ :=
  frame_monic h.right h.clean.base hl hx

/-- 三侧粗糙条件下两个莫比乌斯符号的行相关。 -/
def duoRow (p : Duo) (X Y Z : Poly) (m z y : ℕ) (f : Frequency) : ℝ :=
  ‖∑ x ∈ vectors m,
    let q := p.frame X Y Z x
    if rough z q.a ∧ rough y q.c₁ ∧ rough y q.c₂ then
      (μ q.c₁:ℂ) * (μ q.c₂:ℂ) * phase f x else 0‖

/-- 双行估计的统一接口。允许任意双行子集及逐行加性特征。 -/
def DuoEstimate (v u w m h₁ h₂ z y : ℕ) (η τ : ℝ) : Prop :=
  ∀ {F : Poly} {S : Finset Duo} {X Y Z : Duo → Poly},
    (∀ p ∈ S, p.Valid F (X p) (Y p) (Z p) v u w h₁ h₂ z y) →
    ∀ f : Duo → Frequency, ∑ p ∈ S, duoRow p (X p) (Y p) (Z p) m z y (f p) ≤
      (𝓺:ℝ)^m * (∑ p ∈ S, triMass y (p.tests z (X p) (Y p) (Z p))) * η +
        (𝓺:ℝ)^(m+2*v+u+w)*τ

end
end OddGoldbach.Critical

end CriticalDuoValid

section CriticalDuoEligible

/-!
# 双行的第二分子选取

只使用第二分子的临界多项式，参加消去的条目还要求分子避开素方向、
临界多项式的平方预算及小素因子预算合格。这三项均沿特征次幂平移不变。
原有的光滑选取与此选取之间只差一个指数小的点集。
-/

open Polynomial hiding wronskian
open Finset
open scoped Classical

namespace OddGoldbach.Critical

noncomputable section

open Pick

/-- 第二分子的加强选取条件，不含起点的平方因子约束。 -/
def duoEligible (B A P R : Poly) (a T b t : ℕ) (Z : Poly) : Prop :=
  accept B A P R a Z ∧ IsCoprime (P*R) Z ∧ regularOne (wronskian (B*P) (Z*R)) T b t

/-- 加强条件与初选之间的差集。 -/
def duoDrop (B A P R Z : Poly) (a T b t m : ℕ) : Finset Poly :=
  (vectors m).filter fun x => accept B A P R a (Z-B*x) ∧
    ¬duoEligible B A P R a T b t (Z-B*x)

variable {B A P R Z : Poly} {a T b t m z s r l : ℕ}

/-- 特征次幂平移不改变分子的加强选取条件。 -/
theorem duoEligible_shift (B A P R Z z : Poly) (a T b t : ℕ) :
    duoEligible B A P R a T b t (Z-B*P*R^(𝓹-1)*z^𝓹) ↔ duoEligible B A P R a T b t Z := by
  have hu := same_unit (Y := Z) (Z := Z-B*P*R^(𝓹-1)*z^𝓹)
    (show P*R ∣ Z-B*P*R^(𝓹-1)*z^𝓹-Z from ⟨-B*polar R*z^𝓹,by rw [← polar_mul]; ring⟩)
  have hh := (wronskian_row_translate B A 0 (Z*R) P (R*z)).1
  unfold duoEligible accept
  rw [show (Z-B*P*R^(𝓹-1)*z^𝓹)*R=Z*R-B*(P*(R*z)^𝓹) by rw [mul_pow,← pow_pred R]; ring,hh,hu]

/-- 两类剔除的并集上界，用于非单位和正则性失败。 -/
theorem pair_count {S X Y : Finset Poly} {p q a : ℝ}
    (ha : 0 ≤ a) (hx : a*X.card ≤ p) (hy : a*Y.card ≤ q) (hs : S ⊆ X ∪ Y) :
    a*S.card ≤ p+q := by
  have hu := (card_le_card hs).trans (card_union_le _ _)
  have hv : (S.card:ℝ) ≤ (X.card:ℝ)+Y.card := by exact_mod_cast hu
  exact (mul_le_mul_of_nonneg_left hv ha).trans (by rw [mul_add]; exact add_le_add hx hy)

/-- 原选取与加强选取的误差，计数仍在整条行上进行。 -/
theorem duoDrop_cost (h : Control m z s r T b t l)
    (hb : B.Monic) (hp : P ∈ primes s) (hr : monicAt r R) (hR : Squarefree R)
    (hpr : IsCoprime P R) (hz : rough z (P*R)) (A Z : Poly) (a : ℕ) :
    (𝓺:ℝ)^b*(duoDrop B A P R Z a T b t m).card ≤
      (𝓺:ℝ)^m*((P*R).natDegree:ℝ) + (𝓺:ℝ)^m*singleCost B P R Z m T t := by
  obtain ⟨hm,hi,hd⟩ := mem_primes.mp hp
  have hn := h.powers
  have hl := h.positive
  have hh := regularOne_count hb.ne_zero hm.ne_zero hr.1.ne_zero
    (T := T) (b := b) (by omega) (by omega) h.start h.total
    (by rw [hd,hr.2]; exact h.width) h.small Z
  have hd' : (P*R).natDegree ≤ m := by
    rw [natDegree_mul hm.ne_zero hr.1.ne_zero,hd,hr.2]
    have hh := Nat.le_mul_of_pos_left r (show 0 < 𝓹-1 by have := char_ge; omega)
    have := h.width
    omega
  by_cases hv : IsCoprime (P*R) (B*A)
  · have hc := affine_drop (hm.mul hr.1) hz (IsCoprime.mul_right_iff.mp hv).1.neg_right
      hd' Z h.fuel h.room
    simp only [neg_mul,← sub_eq_add_neg] at hc
    refine pair_count (by positivity) hc hh ?_
    intro x hx
    obtain ⟨hxm,hq,hne⟩ := mem_filter.mp hx
    by_cases hu : IsCoprime (P*R) (Z-B*x)
    · have he := hi.coprime_iff_not_dvd.mp (IsCoprime.mul_left_iff.mp hq.2.2.1).2
      have hk := selected_unit hR
        ((IsCoprime.mul_right_iff.mp hq.2.1).1.symm.mul_left hpr)
        (IsCoprime.mul_right_iff.mp hu.symm).2 hq.2.2.1
      exact mem_union_right _ (mem_filter.mpr ⟨hxm,fun e => he (e ▸ dvd_zero _),
        hk,fun hreg => hne ⟨hq,hu,hreg⟩⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨hxm,hu⟩)
  have hem : duoDrop B A P R Z a T b t m = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    have ha := (mem_filter.mp hx).2.1
    exact hv (ha.1.mul_left ha.2.1)
  rw [hem,card_empty,Nat.cast_zero,mul_zero]
  exact add_nonneg (by positivity) (le_trans (by positivity) hh)

end
end OddGoldbach.Critical

end CriticalDuoEligible

section CriticalTriException

/-!
# 第二次分组后的素方向例外

固定行组内的两个起点和乘数 R，允许实际参加求和的条目依赖 D。
当两个分母不同，比较多项式非零。对两行同时入选且有大公共素因子的
D 先用全体首一方向计数，再花费至多三倍次数转为素方向的相对比例。
-/

open Polynomial hiding wronskian
open Finset
open scoped Classical

namespace OddGoldbach.Critical

noncomputable section

open Pick

/-- 不依赖于此次选取的素方向的起点条件。 -/
structure Trio.Start (q : Trio) (y t n : ℕ) : Prop where
  tested : q.ready y
  base : q.b₂.Monic
  square : Squarefree q.b₂
  large : rough t q.b₂
  simple : NoDouble q.c₂ t
  boundB : q.b₂.natDegree ≤ n
  boundC : q.c₂.natDegree ≤ n

/-- 第二分子的临界多项式。 -/
def Trio.key (q : Trio) (D R : Poly) : Poly := wronskian (q.b₂*D) (q.c₂*R)

/-- 一枚准入方向的临界多项式条件。 -/
structure Trio.Chosen (q : Trio) (D R : Poly) (c d k T b t L : ℕ) : Prop where
  line : SmoothLine (q.b₂*D) R q.c₂ (q.key D R) c d k
  regular : regularOne (q.key D R) T b t
  degree : 3*T+2*(b*t)+2*L < (q.key D R).natDegree

/-- 方向长度、筛截断与节省次数的相容条件。 -/
structure TriSize (y s c d k T b t L : ℕ) : Prop where
  positive : 1 ≤ y
  long : 0 < s
  space : 𝓹*t ≤ s
  depth : 0 < d
  cost : 3*d+2*L ≤ c
  saving : b*2^(k+k+2) ≤ t

variable {q q' : Trio} {D R : Poly} {y s c d k T b t L n : ℕ}

/-- 临界多项式与所有分母因子互素。 -/
theorem Trio.Chosen.unit (h : q.Chosen D R c d k T b t L) :
    IsCoprime (q.key D R) (q.b₂*D*R) :=
  h.line.unit.of_isCoprime_of_dvd_right
    (mul_dvd_mul (dvd_refl _) (dvd_pow (dvd_refl R) char_pred_ne))

/-- 起点间的公共大素因子计数，集合可以由任意额外条件截取。 -/
theorem tri_exceptional (hh : TriSize y s c d k T b t L)
    (hq : q.Start y t n) (hq' : q'.Start y t n) (hne : q.b₂ ≠ q'.b₂)
    {E : Finset Poly} (he : E ⊆ primes s)
    (hp : ∀ D ∈ E, q.Chosen D R c d k T b t L)
    (hm : ∀ D ∈ E, largeMeet (q.key D R) (q'.key D R) t) :
    𝓺^b * E.card ≤ (primes s).card * (12*s*n) := by
  have hc := comparison_ne hq.base hq'.base hq.square hq'.square
    hq.tested.2.2 hq'.tested.2.2 hq.large hq'.large hq.simple hq'.simple hne
  have hb : b ≤ t :=
    (Nat.le_mul_of_pos_right b (by positivity : 0 < 2^(k+k+2))).trans hh.saving
  have hN : q.b₂.natDegree+q.c₂.natDegree+q'.b₂.natDegree+q'.c₂.natDegree ≤ 4*n := by
    have h₁ := hq.boundB
    have h₂ := hq.boundC
    have h₃ := hq'.boundB
    have h₄ := hq'.boundC
    omega
  calc
    _ ≤ 𝓺^t * E.card :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right order_pos hb)
    _ ≤ 𝓺^s * (q.b₂.natDegree+q.c₂.natDegree+q'.b₂.natDegree+q'.c₂.natDegree) := by
      refine le_trans (Nat.mul_le_mul_left _ (card_le_card ?_))
        (largeMeet_count hc hq.simple hh.space R)
      intro D hD
      exact mem_filter.mpr ⟨(mem_filter.mp (he hD)).1,(hp D hD).line.nonzero,
        (hp D hD).unit,hm D hD⟩
    _ ≤ (3*s*(primes s).card)*(4*n) := Nat.mul_le_mul (primes_floor _ hh.long) hN
    _ = _ := by ring

end
end OddGoldbach.Critical

end CriticalTriException

section CriticalTriMeanPair

/-!
# 行对在素方向上的均摊

第二次柯西不等式给出的内积可在交换求和次序后先对方向求和。
不同分母时，方向中仅指数小比例可能发生大共享素因子。
相同分母时保留平凡界，其代价将在每组内由重数控制。
-/

open Polynomial Finset
open scoped Classical

namespace OddGoldbach.Critical

noncomputable section

open Pick

variable {y s c d k T b t L n : ℕ} {q q' : Trio} {R : Poly}
  {w : Finset Poly → ℝ} {E : Finset Poly}

/-- 同时计入大素因子例外和非例外消去的误差。 -/
def triLoss (s n b : ℕ) : ℝ := (12*(s:ℝ)*n+3)/(𝓺:ℝ)^b

/-- 方向上的例外误差非负。 -/
theorem triLoss_nonneg (s n b : ℕ) : 0 ≤ triLoss s n b := by
  unfold triLoss
  positivity

/-- 以全部素方向为单位汇总平凡界和节省界。 -/
theorem tri_sparse {V : ℝ} (hv : 0 ≤ V) (he : E ⊆ primes s)
    (bad : Poly → Prop) (hc : 𝓺^b * (E.filter bad).card ≤ (primes s).card * (12*s*n))
    (G : Poly → ℝ) (ht : ∀ D ∈ E, G D ≤ V)
    (hp : ∀ D ∈ E, ¬bad D → G D ≤ V*(3/(𝓺:ℝ)^b)) :
    ∑ D ∈ E, G D ≤ (primes s).card * V * triLoss s n b := by
  have hr : (𝓺:ℝ)^b * (E.filter bad).card ≤ (primes s).card * (12*(s:ℝ)*n) := by
    exact_mod_cast hc
  have hl : ((E.filter bad).card:ℝ) ≤ (primes s).card * (12*(s:ℝ)*n)/(𝓺:ℝ)^b :=
    (le_div_iff₀ (by positivity)).mpr (by rwa [mul_comm])
  have hd : (E.card:ℝ) ≤ (primes s).card := Nat.cast_le.mpr (card_le_card he)
  calc
    _ ≤ ∑ D ∈ E, ((if bad D then V else 0)+V*(3/(𝓺:ℝ)^b)) := by
      refine sum_le_sum fun D hD => ?_
      by_cases h : bad D
      · rw [ite_eq_left h]
        exact (ht D hD).trans (le_add_of_nonneg_right (by positivity))
      rw [ite_eq_right h,zero_add]
      exact hp D hD h
    _ = (E.filter bad).card * V + E.card * (V*(3/(𝓺:ℝ)^b)) := by
      rw [sum_add_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
    _ ≤ (primes s).card * (12*(s:ℝ)*n)/(𝓺:ℝ)^b * V + (primes s).card * (V*(3/(𝓺:ℝ)^b)) := add_le_add (mul_le_mul_of_nonneg_right hl hv) (mul_le_mul_of_nonneg_right hd (by positivity))
    _ = _ := by unfold triLoss; ring

/-- 对分母相同的条目另加一份平凡界。 -/
theorem tri_mean (hh : TriSize y s c d k T b t L)
    (hq : q.Start y t n) (hq' : q'.Start y t n)
    (he : E ⊆ primes s)
    (hp : ∀ D ∈ E, q.Chosen D R c d k T b t L)
    (hp' : ∀ D ∈ E, q'.Chosen D R c d k T b t L)
    (hD : ∀ D ∈ E, rough y D) (hR : rough y R)
    (hw : ∀ S, |w S| ≤ 1) (A : Poly → Prop) (f : Poly → Frequency) :
    ∑ D ∈ E, powerPair c (q.signed y L w A D R) (q'.signed y L w A D R) (f D) ≤
      (primes s).card * ((𝓺:ℝ)^c * triCost y) *
        ((if q.b₂ = q'.b₂ then 1 else 0)+triLoss s n b) := by
  have hv : 0 ≤ (𝓺:ℝ)^c * triCost y := mul_nonneg (by positivity) (triCost_nonneg _)
  have h (D) (hd : D ∈ E) := tri_trivial (c := c) (L := L) hh.positive
    ((Nat.le_add_left _ _).trans hh.cost) hq.tested hq'.tested (hD _ hd) hR hw A (f D)
  by_cases hne : q.b₂ = q'.b₂
  · rw [ite_eq_left hne]
    apply (sum_le_sum h).trans
    rw [sum_const,nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card he)) hv).trans
      (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (triLoss_nonneg _ _ _)))
  rw [ite_eq_right hne,zero_add]
  let bad (D : Poly) := largeMeet (q.key D R) (q'.key D R) t
  apply tri_sparse hv he bad _ _ h
  · intro D hd hgood
    exact tri_cancel (hp D hd).line (hp' D hd).line hh.depth hh.cost (hp D hd).regular
      hgood (hp D hd).degree hh.saving hh.positive hq.tested hq'.tested (hD D hd) hR hw A (f D)
  exact tri_exceptional hh hq hq' hne ((filter_subset _ _).trans he)
    (fun D hd => hp D (mem_filter.mp hd).1) (fun _ hd => (mem_filter.mp hd).2)

end
end OddGoldbach.Critical

end CriticalTriMeanPair

end

section

/-!
Adapted for arbitrary finite fields of odd order from
Conjectures.Goldbach.FfsumMass.CriticalDuoCells in CGandGameEngineLearner/goldbach-proofs,
commit 275fa8c, under the Apache License, Version 2.0.
The analytic argument follows Sihan Chen,
Critical polynomials and factorization patterns,
https://hexagonmath.org/2612.01695v1, CC BY 4.0.
-/

open OddCarrier
variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]


section CriticalTriGroup

/-!
# 固定行组在素方向上的二阶矩

先按行组在平移变量上用柯西不等式，再交换双条目与方向。
因此需要一个不随方向改变的母集合，但实际入选的子集可逐方向任意给定。
对给定分母有至多 ν 个条目时，分母相同的对数至多为 ν 倍条目数。
-/

open Polynomial Finset
open scoped Classical

namespace OddGoldbach.Critical

noncomputable section

open Pick

variable {ι : Type*} {S : Finset ι} {U : Finset Poly} {H : Poly → Finset ι}
  {c ν : ℕ} {B : ι → Poly} {V loss : ℝ}

/-- 位于两个入选子集中的公共方向。 -/
def jointSlot (U : Finset Poly) (H : Poly → Finset ι) (i j : ι) :=
  U.filter fun D => i ∈ H D ∧ j ∈ H D

/-- 先对参与求和的条目对固定，再对公共方向求和。 -/
theorem jointSlot_sum (h : ∀ D ∈ U, H D ⊆ S) (G : Poly → ι → ι → ℝ) :
    ∑ D ∈ U, ∑ i ∈ H D, ∑ j ∈ H D, G D i j =
      ∑ i ∈ S, ∑ j ∈ S, ∑ D ∈ jointSlot U H i j, G D i j := by
  calc
    _ = ∑ D ∈ U, ∑ i ∈ S, ∑ j ∈ S,
        if i ∈ H D ∧ j ∈ H D then G D i j else 0 := by
      refine sum_congr rfl fun D hD => ?_
      have he : S.filter (fun i => i ∈ H D) = H D := by
        ext i
        rw [mem_filter]
        exact and_iff_right_of_imp (fun h' => h _ hD h')
      trans ∑ i ∈ S.filter (fun i => i ∈ H D), ∑ j ∈ S.filter (fun j => j ∈ H D), G D i j
      · rw [he]
      rw [sum_filter]
      refine sum_congr rfl fun i hi => ?_
      by_cases h' : i ∈ H D
      · rw [ite_eq_left h',sum_filter]
        simp only [h',true_and]
      simp only [h',false_and,ite_false,sum_const_zero]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun i hi => ?_
      rw [sum_comm]
      exact sum_congr rfl fun j _ => (sum_filter _ _).symm

/-- 分母重数界给出的对角项代价。 -/
theorem group_pairs (hb : ∀ i ∈ S, (S.filter fun j => B i = B j).card ≤ ν)
    (hv : 0 ≤ V) (loss : ℝ) :
    ∑ i ∈ S, ∑ j ∈ S, V*((if B i = B j then 1 else 0)+loss) ≤
      V * S.card * (ν+S.card*loss) := by
  have hr (i) (hi : i ∈ S) :
      ∑ j ∈ S, V*((if B i = B j then 1 else 0)+loss) ≤ V*(ν+S.card*loss) := by
    rw [← mul_sum,sum_add_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,
      nsmul_eq_mul,mul_one]
    exact mul_le_mul_of_nonneg_left (add_le_add (Nat.cast_le.mpr (hb i hi)) le_rfl) hv
  refine (sum_le_sum hr).trans_eq ?_
  rw [sum_const,nsmul_eq_mul]
  ring

/-- 对任意一族条目和共同函数给出方向和的二阶矩估计。 -/
theorem group_energy (h : ∀ D ∈ U, H D ⊆ S)
    (hb : ∀ i ∈ S, (S.filter fun j => B i = B j).card ≤ ν) (hv : 0 ≤ V)
    {u : Poly → ι → ℂ} (hu : ∀ D ∈ U, ∀ i ∈ H D, ‖u D i‖ ≤ 1)
    (f : Poly → ι → Frequency) (G : Poly → ι → Poly → ℝ) {W : Poly → Poly → ℂ}
    (hw : ∀ D ∈ U, ∀ z ∈ vectors c, ‖W D z‖ ≤ 1)
    (hp : ∀ i ∈ S, ∀ j ∈ S, (∑ D ∈ jointSlot U H i j,
      powerPair c (G D i) (G D j) (f D i-f D j)) ≤
        U.card*((𝓺:ℝ)^c*V)*((if B i = B j then 1 else 0)+loss)) :
    (∑ D ∈ U, ‖∑ z ∈ vectors c, W D z * packet (H D) (u D) (f D) (G D) z‖)^2 ≤
      (U.card*(𝓺:ℝ)^c)^2 * V * S.card * (ν+S.card*loss) := by
  let A (D : Poly) (i j : ι) := powerPair c (G D i) (G D j) (f D i-f D j)
  have hc : ∑ D ∈ U, ∑ i ∈ H D, ∑ j ∈ H D, A D i j ≤
      U.card*((𝓺:ℝ)^c*V)*S.card*(ν+S.card*loss) := by
    rw [jointSlot_sum h]
    exact (sum_le_sum fun i hi => sum_le_sum (hp i hi)).trans
      (group_pairs hb (by positivity) _)
  apply sq_sum_le_card_mul_sum_sq.trans
  refine (mul_le_mul_of_nonneg_left
    (sum_le_sum fun D hd => packet_cs (hu D hd) (f D) (G D) (hw D hd)) (Nat.cast_nonneg _)).trans ?_
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc (by positivity))
    (Nat.cast_nonneg _)).trans_eq (by ring)

end
end OddGoldbach.Critical

end CriticalTriGroup

section CriticalTriBlock

/-!
# 含实际三侧筛符号的行组上界

每个起点可以乘模长至多一的复数，并允许随方向与条目变化的加性特征。
第一分子的符号对全组相同，只需验证其绝对值至多一。
先对每组得到平方界，最后用带组大小的柯西不等式把结果相加。
-/

open Polynomial Finset
open scoped Classical

namespace OddGoldbach.Critical

noncomputable section

open Pick

variable {ι : Type*} {S : Finset ι} {H : Poly → Finset ι}
  {y s c d k T b t L n ν : ℕ} {q : ι → Trio} {R : Poly} {w : Finset Poly → ℝ}

/-- 单组所有素方向上相应复数和的总绝对值。 -/
def triBlock (s c y L : ℕ) (R : Poly) (H : Poly → Finset ι) (q : ι → Trio)
    (u : Poly → ι → ℂ) (f : Poly → ι → Frequency) (W : Poly → Poly → ℂ)
    (w : Finset Poly → ℝ) (A : Poly → Prop) : ℝ :=
  ∑ D ∈ primes s, ‖∑ z ∈ vectors c, W D z *
    packet (H D) (u D) (f D) (fun i => (q i).signed y L w A D R) z‖

/-- 单组二阶矩，方向条件由实际入选子集给出。 -/
theorem tri_group (hh : TriSize y s c d k T b t L)
    (h : ∀ D ∈ primes s, H D ⊆ S)
    (hs : ∀ i ∈ S, (q i).Start y t n)
    (hb : ∀ i ∈ S, (S.filter fun j => (q i).b₂ = (q j).b₂).card ≤ ν)
    (hp : ∀ D ∈ primes s, ∀ i ∈ H D, (q i).Chosen D R c d k T b t L)
    (hD : ∀ D ∈ primes s, rough y D) (hR : rough y R)
    (hw : ∀ S, |w S| ≤ 1) (A : Poly → Prop)
    {u : Poly → ι → ℂ} (hu : ∀ D ∈ primes s, ∀ i ∈ H D, ‖u D i‖ ≤ 1)
    (f : Poly → ι → Frequency) {W : Poly → Poly → ℂ}
    (hW : ∀ D ∈ primes s, ∀ z ∈ vectors c, ‖W D z‖ ≤ 1) :
    (triBlock s c y L R H q u f W w A)^2 ≤
      ((primes s).card*(𝓺:ℝ)^c)^2 * triCost y * S.card * (ν+S.card*triLoss s n b) := by
  apply group_energy (B := fun i => (q i).b₂) h hb (triCost_nonneg _) hu f
    (fun D i => (q i).signed y L w A D R) hW
  intro i hi j hj
  exact tri_mean hh (hs i hi) (hs j hj) (filter_subset _ _)
    (fun D hd => hp D (mem_filter.mp hd).1 i (mem_filter.mp hd).2.1)
    (fun D hd => hp D (mem_filter.mp hd).1 j (mem_filter.mp hd).2.2)
    (fun D hd => hD D (mem_filter.mp hd).1) hR hw A (fun D => f D i - f D j)

/-- 按组大小加权，统一控制所有小组的对角损失。 -/
theorem weighted_groups {P V W loss : ℝ} (S : Finset ι) (M : ι → ℕ) (A : ι → ℝ)
    (hp : 0 ≤ P) (hv : 0 ≤ V) (hw : 0 ≤ W) (hl : 0 ≤ loss)
    (hm : ∑ i ∈ S, (M i:ℝ) ≤ P) (hg : (S.card:ℝ) * (𝓺:ℝ)^b ≤ P*(𝓺:ℝ))
    (ha : ∀ i ∈ S, (A i)^2 ≤ W^2*V*M i*(ν+M i*loss)) :
    ∑ i ∈ S, A i ≤ W*P*Real.sqrt (V*((𝓺:ℝ)*ν/(𝓺:ℝ)^b+loss)) := by
  let X (i : ι) : ℝ := M i
  let Y (i : ι) : ℝ := W^2*V*(ν+M i*loss)
  have hx (i) : 0 ≤ X i := Nat.cast_nonneg _
  have hy (i) : 0 ≤ Y i := by unfold Y; positivity
  have hu : ∑ i ∈ S, Y i ≤ W^2*V*(P*((𝓺:ℝ)*ν/(𝓺:ℝ)^b+loss)) := by
    unfold Y
    rw [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,← sum_mul]
    have hh : (S.card:ℝ) ≤ P*(𝓺:ℝ)/(𝓺:ℝ)^b := (le_div_iff₀ (by positivity)).mpr hg
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact (add_le_add (mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg _))
      (mul_le_mul_of_nonneg_right hm hl)).trans_eq (by ring)
  calc
    _ ≤ ∑ i ∈ S, Real.sqrt (X i) * Real.sqrt (Y i) := by
      refine sum_le_sum fun i hi => ?_
      rw [← Real.sqrt_mul (hx i)]
      exact Real.le_sqrt_of_sq_le ((ha i hi).trans_eq (by unfold X Y; ring))
    _ ≤ _ := by
      apply (Real.sum_sqrt_mul_sqrt_le S hx hy).trans
      refine (mul_le_mul (Real.sqrt_le_sqrt hm) (Real.sqrt_le_sqrt hu)
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_eq ?_
      rw [← Real.sqrt_mul hp,show P * (W^2*V*(P*((𝓺:ℝ)*(ν:ℝ)/(𝓺:ℝ)^b+loss))) =
        (W*P)^2*(V*((𝓺:ℝ)*ν/(𝓺:ℝ)^b+loss)) by ring,
        Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by positivity)]

end
end OddGoldbach.Critical

end CriticalTriBlock

section CriticalCollide

/-!
# 离散余数标签与有序碰撞

把带权二阶矩完全改写成有限集合的基数。总样本量的平方不超过
标签数量乘有序碰撞数，可以和异常标签的基数估计直接相乘。
-/

open Finset
open scoped Classical

namespace OddGoldbach.Critical

noncomputable section

variable {α β : Type*} [DecidableEq β] {S : Finset α} {T : Finset β} {N : ℕ}

/-- 对每个非空纤维应用统一上界。 -/
theorem fiber_count (f : α → β) (h : ∀ x ∈ S, f x ∈ T)
    (hc : ∀ x ∈ S, (S.filter fun y => f y = f x).card ≤ N) :
    S.card ≤ T.card*N := by
  rw [card_eq_sum_card_fiberwise (f := f) (s := S) (t := T) h,← smul_eq_mul,← sum_const]
  refine sum_le_sum fun y _ => ?_
  by_cases hy : ∃ x ∈ S, f x = y
  · obtain ⟨x,hx,rfl⟩ := hy
    exact hc x hx
  have hz : (S.filter fun x => f x = y) = ∅ := by
    ext x
    exact iff_of_false (fun he => hy ⟨x,mem_filter.mp he⟩) (notMem_empty _)
  rw [hz,card_empty]
  exact Nat.zero_le _

/-- 相同标签给出的有序碰撞。 -/
def matchesAt (S : Finset α) (f : α → β) :=
  (S ×ˢ S).filter fun p => f p.1 = f p.2

/-- 指定标签的碰撞数等于该纤维大小的平方。 -/
theorem matchesAt_fiber (S : Finset α) (f : α → β) (t : β) :
    ((matchesAt S f).filter fun p => f p.1 = t).card =
      (S.filter fun x => f x = t).card^2 := by
  rw [pow_two,← card_product]
  apply congrArg Finset.card
  ext p
  simp only [matchesAt,mem_filter,mem_product]
  constructor
  · rintro ⟨⟨⟨h,h'⟩,he⟩,ht⟩
    exact ⟨⟨h,ht⟩,h',he.symm.trans ht⟩
  · rintro ⟨⟨h,ht⟩,h',ht'⟩
    exact ⟨⟨⟨h,h'⟩,ht.trans ht'.symm⟩,ht⟩

/-- 基于有序碰撞数的柯西界，允许像集只知上界。 -/
theorem matchesAt_cs (S : Finset α) (f : α → β) :
    S.card^2 ≤ (S.image f).card * (matchesAt S f).card := by
  have hh (x) (hx : x ∈ S) := mem_image_of_mem f hx
  have hp (p) (hp : p ∈ matchesAt S f) := hh p.1 (mem_product.mp (mem_filter.mp hp).1).1
  rw [card_eq_sum_card_fiberwise (f := f) (s := S) (t := S.image f) hh,
    card_eq_sum_card_fiberwise (f := fun p : α × α => f p.1) (s := matchesAt S f) (t := S.image f) hp]
  simp_rw [matchesAt_fiber]
  simpa only [Nat.cast_id] using
    (sq_sum_le_card_mul_sum_sq (s := S.image f) (f := fun t => (S.filter fun x => f x = t).card))

end
end OddGoldbach.Critical

end CriticalCollide

section CriticalDuoCross

/-!
# 双行余数碰撞的两个整除式

碰撞先给出 J 整除交叉乘积差。模素因子 D 再次化简，
得 M 与另一条目的短因子之差是 D 的倍数。若交叉乘积差为零，
另一素因子必是 E 本身或者 M 的素因子，无需估计直线上的格点。
-/

open Polynomial Finset
open scoped Classical

namespace OddGoldbach.Critical

noncomputable section

/-- 消去共同目标后的交叉乘积差。 -/
def Duo.cross (p q : Duo) : Poly := (p.E-p.D)*q.A-(q.E-q.D)*p.A

/-- 同一标签上的两个合法双行条目。 -/
structure Duo.Match (p q : Duo) (F : Poly) (v u w : ℕ) : Prop where
  fst : p.Clean F v u w
  snd : q.Clean F v u w
  tag : p.mark F = q.mark F

variable {p q : Duo} {F : Poly} {v u w : ℕ}

/-- 相同标签包含相同的首素因子。 -/
theorem Duo.Match.sameD (h : p.Match q F v u w) : p.D = q.D := congrArg Prod.fst h.tag

/-- 相同标签包含相同的长因子。 -/
theorem Duo.Match.sameJ (h : p.Match q F v u w) : p.J = q.J :=
  congrArg (fun z => z.2.1) h.tag

/-- 相同标签包含相同的分母。 -/
theorem Duo.Match.sameB (h : p.Match q F v u w) : p.B = q.B := by
  rw [B,B,h.sameD,h.sameJ]

/-- 消去共同目标后，第二分母整除交叉乘积差。 -/
theorem Duo.Match.divides (h : p.Match q F v u w) : p.B ∣ p.cross q := by
  have hp := h.fst.represent
  have hq := h.snd.represent
  rw [← h.sameB,← h.tag] at hq
  apply (IsCoprime.mul_right_iff.mp h.fst.rhs).1.dvd_of_dvd_mul_left
  convert dvd_sub (dvd_mul_of_dvd_right hq p.A) (dvd_mul_of_dvd_right hp q.A) using 1
  unfold cross target
  ring

/-- 右分母的第二个因子也整除交叉乘积差。 -/
theorem Duo.Match.long_dvd (h : p.Match q F v u w) : p.J ∣ p.cross q :=
  (dvd_mul_left p.J p.D).trans h.divides

/-- 两个短因子的差为首素因子的倍数。 -/
theorem Duo.Match.difference (h : p.Match q F v u w) : p.D ∣ q.M-p.M := by
  have ha : IsCoprime p.D p.E :=
    (IsCoprime.mul_right_iff.mp (IsCoprime.mul_left_iff.mp h.fst.pair).1).1
  have hb : IsCoprime p.D q.E := by
    rw [h.sameD]
    exact (IsCoprime.mul_right_iff.mp (IsCoprime.mul_left_iff.mp h.snd.pair).1).1
  have hh := (dvd_mul_right p.D p.J).trans h.divides
  apply (ha.mul_right hb).dvd_of_dvd_mul_left
  convert dvd_add hh (dvd_mul_right p.D (q.A-p.A)) using 1
  unfold cross A
  rw [h.sameD]
  ring

/-- 交叉乘积差的次数至多为两个素因子的次数加短因子次数。 -/
theorem Duo.Match.cross_degree (h : p.Match q F v u w) :
    (p.cross q).natDegree ≤ 2*v+u := by
  have ha {r : Duo} (hr : r.Clean F v u w) : (r.E-r.D).natDegree ≤ v :=
    (natDegree_sub_le _ _).trans (max_le (mem_primes.mp hr.primeE).2.2.le
      (mem_primes.mp hr.primeD).2.2.le)
  rw [show 2*v+u = v+(v+u) by omega]
  exact (natDegree_sub_le _ _).trans (max_le
    (natDegree_mul_le_of_le (ha h.fst) h.snd.other.2.le)
    (natDegree_mul_le_of_le (ha h.snd) h.fst.other.2.le))

/-- 交叉乘积差为零时第二条目的素因子必须整除第一分母。 -/
theorem Duo.Match.special (h : p.Match q F v u w) (hz : p.cross q = 0) :
    q.E ∈ factors p.A := by
  obtain ⟨he,hi,_⟩ := mem_primes.mp h.snd.primeE
  apply (mem_factors h.fst.other.1.ne_zero).mpr
  refine ⟨he,hi,?_⟩
  have hn : ¬q.E ∣ q.E-q.D := by
    intro hd
    have hd' := (dvd_sub_right (dvd_refl q.E)).mp hd
    obtain ⟨hm,hk,_⟩ := mem_primes.mp h.snd.primeD
    exact h.snd.distinct (eq_of_monic_of_associated he hm (hi.associated_of_dvd hk hd'))
  apply (hi.coprime_iff_not_dvd.mpr hn).dvd_of_dvd_mul_left
  rw [← sub_eq_zero.mp hz]
  exact dvd_mul_of_dvd_right (dvd_mul_right q.E q.M) _

/-- 差商所得的自由短参数。 -/
def Duo.step (p q : Duo) : Poly := (q.M-p.M)/p.D

/-- 差商乘回首素因子恰为原差。 -/
theorem Duo.Match.step_mul (h : p.Match q F v u w) :
    p.D*p.step q = q.M-p.M :=
  EuclideanDomain.mul_div_cancel' (mem_primes.mp h.fst.primeD).1.ne_zero h.difference

/-- 短参数的长度为两次数之差。 -/
theorem Duo.Match.step_mem (h : p.Match q F v u w) (hv : v ≤ u) :
    p.step q ∈ vectors (u-v) := by
  obtain ⟨hm,_,hd⟩ := mem_primes.mp h.fst.primeD
  rw [← vector_mul hm.ne_zero,h.step_mul,hd,Nat.add_sub_of_le hv,mem_vectors]
  exact diff_degree (mem_monics.mp h.snd.short) (mem_monics.mp h.fst.short)

end
end OddGoldbach.Critical

end CriticalDuoCross

section CriticalDuoSpecial

/-!
# 交叉乘积差为零的碰撞

固定第一条目时，第二条目的素因子是一个固定非零多项式的首一素因子。
给定它之后，交叉乘积相等唯一决定短因子。于是每个条目损失最多
第一分母的次数，不需要对最大公因子作平均。
-/

open Polynomial Finset
open scoped Classical

namespace OddGoldbach.Critical

noncomputable section

variable {p q p' q' : Duo} {F : Poly} {v u w : ℕ}

/-- 用四个参数的等式比较两个条目。 -/
theorem Duo.equal (hd : p.D = q.D) (hj : p.J = q.J) (he : p.E = q.E) (hm : p.M = q.M) :
    p = q := by
  cases p
  cases q
  simp_all only

/-- 交叉乘积相等时，指定额外的素因子即可恢复第二个条目。 -/
theorem Duo.Match.unique (h : p.Match q F v u w) (h' : p.Match q' F v u w)
    (hz : p.cross q = 0) (hz' : p.cross q' = 0) (he : q.E = q'.E) : q = q' := by
  have hd := h.sameD.symm.trans h'.sameD
  apply Duo.equal hd (h.sameJ.symm.trans h'.sameJ) he
  have hq := sub_eq_zero.mp hz
  have hq' := sub_eq_zero.mp hz'
  unfold A at hq hq'
  rw [← hd,← he] at hq'
  exact mul_left_cancel₀ (mem_primes.mp h.snd.primeE).1.ne_zero
    (mul_left_cancel₀ (sub_ne_zero.mpr h.fst.distinct) (hq.trans hq'.symm))

/-- 外部条目子集上的有序碰撞一定满足对应约束。 -/
theorem match_mem {S : Finset Duo} (h : ∀ p ∈ S, p.Clean F v u w)
    {x : Duo × Duo} (hx : x ∈ matchesAt S (fun p => p.mark F)) :
    x.1.Match x.2 F v u w := by
  obtain ⟨hm,he⟩ := mem_filter.mp hx
  obtain ⟨hp,hq⟩ := mem_product.mp hm
  exact ⟨h _ hp,h _ hq,he⟩

/-- 交叉乘积差为零的有序对数。 -/
theorem special_count {S : Finset Duo} (h : ∀ p ∈ S, p.Clean F v u w) :
    ((matchesAt S (fun p => p.mark F)).filter fun x => x.1.cross x.2 = 0).card ≤
      𝓺^(2*v+u+w)*(v+u) := by
  apply le_trans _ (Nat.mul_le_mul_right _ (duo_card h))
  apply fiber_count Prod.fst
  · intro x hx
    exact (mem_product.mp (mem_filter.mp (mem_filter.mp hx).1).1).1
  intro x hx
  have h₀ := (match_mem h (mem_filter.mp hx).1).fst.other
  refine le_trans ?_ ((factors_card h₀.1.ne_zero).trans h₀.2.le)
  apply card_le_card_of_injOn (fun y : Duo × Duo => y.2.E)
  · intro y hy
    obtain ⟨hy,he⟩ := mem_filter.mp hy
    obtain ⟨hy,hz⟩ := mem_filter.mp hy
    rw [← he]
    exact (match_mem h hy).special hz
  · rintro ⟨p,q⟩ hy ⟨p',q'⟩ hy' he
    obtain ⟨hy,hy₀⟩ := mem_filter.mp hy
    obtain ⟨hy',hy₀'⟩ := mem_filter.mp hy'
    have hp : p' = p := hy₀'.trans hy₀.symm
    subst p'
    obtain ⟨hy,hz⟩ := mem_filter.mp hy
    obtain ⟨hy',hz'⟩ := mem_filter.mp hy'
    exact Prod.ext rfl ((match_mem h hy).unique (match_mem h hy') hz hz' he)

end
end OddGoldbach.Critical

end CriticalDuoSpecial

section CriticalDuoEntry

/-!
# 第二分组的原始条目

每个双行和一个自由参数组成一个起点。按 E、M 与第一分子分组后，
第一分子平移得到的莫比乌斯符号在每组中相同。
若再给定第二分母及其素因子 D，则长因子 J、公共坐标与起点依次唯一，
据此每组内一个给定分母的重数不超过其次数。
-/

open Polynomial Finset
open scoped Classical

namespace OddGoldbach.Critical

noncomputable section

/-- 起点由外部双行和自由参数组成。 -/
abbrev DuoEntry := Duo × Poly

/-- 第二次分组保留两枚因子及第一分子。 -/
abbrev DuoLabel := Poly × Poly × Poly

/-- 从双行的原点函数构造各起点的三侧数据。 -/
def rowFrame (X Y Z : Duo → Poly) (i : DuoEntry) : Trio :=
  i.1.frame (X i.1) (Y i.1) (Z i.1) i.2

/-- 用于第二次分组的键，与方向选取无关。 -/
def rowLabel (Y : Duo → Poly) (i : DuoEntry) : DuoLabel :=
  (i.1.E,i.1.M,Y i.1-i.1.A*i.2)

/-- 起点分组所需的包围集合。 -/
def labelBox (v u h : ℕ) : Finset DuoLabel := monics v ×ˢ monics u ×ˢ monics h

/-- 包围集合的精确大小。 -/
theorem labelBox_card (v u h : ℕ) : (labelBox v u h).card = 𝓺^(v+u+h) := by
  simp only [labelBox,card_product,card_monics,pow_add,mul_assoc]

variable {v u w h₁ h₂ z y m b : ℕ} {F : Poly} {X Y Z : Duo → Poly}
    {i j : DuoEntry} {S : Finset Duo} {L : Finset DuoEntry}

/-- 组数相对于总人口的指数节省。 -/
theorem labelBox_saving (hh : h₁ ≤ v+u+m+1) (hb : u+b ≤ w) :
    ((labelBox v u h₁).card:ℝ)*(𝓺:ℝ)^b ≤ (𝓺:ℝ)^(m+2*v+u+w)*(𝓺:ℝ) := by
  rw [labelBox_card,Nat.cast_pow,← pow_add,← pow_succ]
  exact pow_le_pow_right₀ order_gt_one_real.le (by omega)

/-- 全部合法起点的组键均落在包围集合中。 -/
theorem rowLabel_mem (hp : i.1.Valid F (X i.1) (Y i.1) (Z i.1) v u w h₁ h₂ z y)
    (hl : v+u+m ≤ h₁) (hx : i.2 ∈ vectors m) :
    rowLabel Y i ∈ labelBox v u h₁ :=
  mem_product.mpr ⟨(mem_filter.mp hp.clean.primeE).1,mem_product.mpr
    ⟨hp.clean.short,mem_monics.mpr (hp.frame_left hl hx)⟩⟩

/-- 固定组键、第二分母和其中的素因子，就能恢复整个起点。 -/
theorem rowLabel_unique (hi : i.1.Valid F (X i.1) (Y i.1) (Z i.1) v u w h₁ h₂ z y)
    (hj : j.1.Valid F (X j.1) (Y j.1) (Z j.1) v u w h₁ h₂ z y)
    (hl : rowLabel Y i = rowLabel Y j)
    (hb : i.1.B = j.1.B) (hd : i.1.D = j.1.D) : i = j := by
  obtain ⟨p,x⟩ := i
  obtain ⟨q,x'⟩ := j
  simp only [rowLabel,Prod.mk.injEq] at hl
  change p.D = q.D at hd
  change p.B = q.B at hb
  unfold Duo.B at hb
  rw [← hd] at hb
  obtain ⟨he,hm,hc⟩ := hl
  have hp := Duo.equal hd
    (mul_left_cancel₀ (mem_primes.mp hi.clean.primeD).1.ne_zero hb) he hm
  subst q
  exact Prod.ext rfl (mul_left_cancel₀ hi.clean.other.1.ne_zero (sub_right_inj.mp hc))

/-- 同组同分母的重数界，适用于任何起点子集。 -/
theorem rowLabel_repeat
    (hs : ∀ j ∈ L, j.1.Valid F (X j.1) (Y j.1) (Z j.1) v u w h₁ h₂ z y)
    (hl : ∀ j ∈ L, rowLabel Y i = rowLabel Y j) (hi : i ∈ L) :
    (L.filter fun j => (rowFrame X Y Z i).b₂ = (rowFrame X Y Z j).b₂).card ≤ v+w := by
  have h := (hs i hi).clean.base
  refine le_trans ?_ ((factors_card h.1.ne_zero).trans h.2.le)
  apply card_le_card_of_injOn (fun j => j.1.D)
  · intro j hj
    obtain ⟨hj,he⟩ := mem_filter.mp hj
    change i.1.B = j.1.B at he
    obtain ⟨hm,hir,_⟩ := mem_primes.mp (hs j hj).clean.primeD
    exact (mem_factors h.1.ne_zero).mpr ⟨hm,hir,by rw [he]; exact dvd_mul_right _ _⟩
  · intro j hj k hk he
    obtain ⟨hj,hb⟩ := mem_filter.mp hj
    obtain ⟨hk,hb'⟩ := mem_filter.mp hk
    exact rowLabel_unique (hs j hj) (hs k hk) ((hl j hj).symm.trans (hl k hk))
      (hb.symm.trans hb') he

end
end OddGoldbach.Critical

end CriticalDuoEntry

section CriticalDuoGroup

/-!
# 第二分组的共同函数

使用方向 P R² z³ 平移。固定组键 E,M,C₁ 后，第一分子符号只随 z
与方向改变，对该组中的所有条目相同。按组拆开总和，再将这个符号
留在组内求和之外，恰得三侧行组的二阶矩模型。
-/

open Polynomial Finset
open scoped Classical

namespace OddGoldbach.Critical

noncomputable section

open Pick

/-- 指定起点集合中属于某组的所有条目。 -/
def rowGroup (Y : Duo → Poly) (S : Finset DuoEntry) (g : DuoLabel) :=
  S.filter fun i => rowLabel Y i = g

/-- 第一分子作为整组共同的符号函数。 -/
def sharedSign (g : DuoLabel) (R P z : Poly) : ℂ :=
  μ (g.2.2-g.1*g.2.1*P*R^(𝓹-1)*z^𝓹)

/-- 第一分子的模长至多一。 -/
theorem sharedSign_le (g : DuoLabel) (R P z : Poly) : ‖sharedSign g R P z‖ ≤ 1 := by
  rw [sharedSign,Complex.norm_real,Real.norm_eq_abs]
  exact mu_le _

/-- 双行起点平移后两个符号与截断筛的乘积，附加任意逐条目相位。 -/
def duoCell (q : DuoEntry → Trio) (Y : Duo → Poly) (P R : Poly) (y L : ℕ)
    (w : Finset Poly → ℝ) (A : Poly → Prop) (u : DuoEntry → ℂ)
    (f : DuoEntry → Frequency) (i : DuoEntry) (z : Poly) : ℂ :=
  sharedSign (rowLabel Y i) R P z *
    (u i * phase (f i) z * ((q i).signed y L w A P R z:ℂ))

variable {v u w h₁ h₂ z y m b s c d k T t L n : ℕ} {F R : Poly}
    {X Y Z : Duo → Poly} {H : Poly → Finset DuoEntry} {q : DuoEntry → Trio}
    {U : Poly → DuoEntry → ℂ} {f : Poly → DuoEntry → Frequency}
    {W : Finset Poly → ℝ} {A : Poly → Prop} {S : Finset DuoEntry}

/-- 按标签先取三角不等式，再将方向求和移入各标签。 -/
theorem split_duo_cells (hm : ∀ P ∈ primes s, ∀ i ∈ H P, rowLabel Y i ∈ labelBox v u h₁)
    (q : DuoEntry → Trio) (R : Poly) (c y L : ℕ) (W : Finset Poly → ℝ)
    (A : Poly → Prop) (U : Poly → DuoEntry → ℂ) (f : Poly → DuoEntry → Frequency) :
    ∑ P ∈ primes s, ‖∑ i ∈ H P, ∑ z ∈ vectors c, duoCell q Y P R y L W A (U P) (f P) i z‖ ≤
      ∑ g ∈ labelBox v u h₁,
        triBlock s c y L R (fun P => rowGroup Y (H P) g) q U f (sharedSign g R) W A := by
  unfold triBlock
  rw [sum_comm (s := labelBox v u h₁)]
  refine sum_le_sum fun P hP => ?_
  rw [← sum_fiberwise_of_maps_to (g := rowLabel Y) (hm P hP)]
  apply (norm_sum_le _ _).trans
  refine sum_le_sum fun g _ => le_of_eq (congrArg (fun z : ℂ => ‖z‖) ?_)
  rw [sum_comm]
  refine sum_congr rfl fun z hz => ?_
  rw [packet,mul_sum]
  exact sum_congr rfl fun i hi => by rw [duoCell,(mem_filter.mp hi).2]

/-- 各组大小之和等于母集合大小。 -/
theorem total_groups (hm : ∀ i ∈ S, rowLabel Y i ∈ labelBox v u h₁) :
    ∑ g ∈ labelBox v u h₁, ((rowGroup Y S g).card:ℝ) = S.card := by
  rw [← Nat.cast_sum]
  exact congrArg Nat.cast (card_eq_sum_card_fiberwise
    (s := S) (t := labelBox v u h₁) (f := rowLabel Y) hm).symm

/-- 第二次分组的显式节省。 -/
def duoRate (y s n b ν : ℕ) :=
  Real.sqrt (triCost y * ((𝓺:ℝ)*(ν:ℝ)/(𝓺:ℝ)^b+triLoss s n b))

/-- 方向与分组的两层柯西不等式。 -/
theorem grouped_duo (hh : TriSize y s c d k T b t L)
    (hv : ∀ i ∈ S, i.1.Valid F (X i.1) (Y i.1) (Z i.1) v u w h₁ h₂ z y)
    (hm : ∀ i ∈ S, rowLabel Y i ∈ labelBox v u h₁)
    (hu : h₁ ≤ v+u+m+1) (hb : u+b ≤ w) (hN : (S.card:ℝ) ≤ (𝓺:ℝ)^(m+2*v+u+w))
    (hs : ∀ i ∈ S, (rowFrame X Y Z i).Start y t n)
    (h : ∀ P ∈ primes s, H P ⊆ S)
    (hp : ∀ P ∈ primes s, ∀ i ∈ H P, (rowFrame X Y Z i).Chosen P R c d k T b t L)
    (hD : ∀ P ∈ primes s, rough y P) (hR : rough y R)
    (hw : ∀ I, |W I| ≤ 1) (A : Poly → Prop)
    (hU : ∀ P ∈ primes s, ∀ i ∈ H P, ‖U P i‖ ≤ 1) (f : Poly → DuoEntry → Frequency) :
    ∑ P ∈ primes s, ‖∑ i ∈ H P, ∑ z ∈ vectors c,
      duoCell (rowFrame X Y Z) Y P R y L W A (U P) (f P) i z‖ ≤
      ((primes s).card*(𝓺:ℝ)^c)*(𝓺:ℝ)^(m+2*v+u+w)*duoRate y s n b (v+w) := by
  apply (split_duo_cells (fun P hP i hi => hm i (h P hP hi))
    (rowFrame X Y Z) R c y L W A U f).trans
  apply weighted_groups (ν := v+w) (M := fun g => (rowGroup Y S g).card)
    _ _ (by positivity) (triCost_nonneg _) (by positivity) (triLoss_nonneg _ _ _)
    ((total_groups hm).trans_le hN) (labelBox_saving hu hb)
  intro g hg
  apply tri_group hh (S := rowGroup Y S g) _ _ _ _ hD hR hw A _ f
    (W := sharedSign g R) (fun P _ z _ => sharedSign_le g R P z)
  · intro P hP i hi
    obtain ⟨hi,he⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨h P hP hi,he⟩
  · exact fun i hi => hs i (mem_filter.mp hi).1
  · intro i hi
    exact rowLabel_repeat (fun j hj => hv j (mem_filter.mp hj).1)
      (fun j hj => (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm) hi
  · exact fun P hP i hi => hp P hP i (mem_filter.mp hi).1
  · exact fun P hP i hi => hU P hP i (mem_filter.mp hi).1

end
end OddGoldbach.Critical

end CriticalDuoGroup

end

section

/-!
Adapted for arbitrary finite fields of odd order from
Conjectures.Goldbach.FfsumMass.CriticalDuoCells in CGandGameEngineLearner/goldbach-proofs,
commit 275fa8c, under the Apache License, Version 2.0.
The analytic argument follows Sihan Chen,
Critical polynomials and factorization patterns,
https://hexagonmath.org/2612.01695v1, CC BY 4.0.
-/

open OddCarrier
variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]


section CriticalStart

/-!
# 第二次分组之前剔除起点的大平方因子

第一方向在分子中增加一个分母乘特征次幂，故不改变有理函数的导数。
第二方向改变导数而保持窗口。由此即使素因子次数超过窗口长度，
仍能分别以常数个方向和有限候选列表控制其平方整除概率。
-/

open Polynomial hiding wronskian
open Finset
open scoped Classical

namespace OddGoldbach.Critical

noncomputable section

variable {P B C : Poly} {t m : ℕ}

/-- 检测起点重根的候选多项式。 -/
def startDerivative (B C x : Poly) := wronskian B (C-B*x)

/-- 沿特征次幂平移时，起点候选多项式不变。 -/
theorem start_fixed (B C x y : Poly) :
    startDerivative B C (x+y^𝓹) = startDerivative B C x := by
  rw [startDerivative,startDerivative,show C-B*(x+y^𝓹)=(C-B*x)-B*y^𝓹 by ring,wronskian_shift]

/-- 沿 X 乘特征次幂平移时，候选多项式减去分母平方乘特征次幂。 -/
theorem start_move (B C x y : Poly) :
    startDerivative B C (x+X*y^𝓹) = startDerivative B C x-B^2*y^𝓹 := by
  rw [startDerivative,startDerivative,show C-B*(x+X*y^𝓹)=C-B*x+B*(-(X*y^𝓹)) by ring,
    wronskian_translate,map_neg,derivative_mul,derivative_X,derivative_flat,
    one_mul,mul_zero,add_zero,mul_neg]
  simp only [sub_eq_add_neg]

/-- 起点候选为零只在很少的行参数上发生。 -/
theorem start_zero (hb : B ≠ 0) (hm : 𝓹*t ≤ m) (C : Poly) :
    𝓺^t * ((vectors m).filter fun x => startDerivative B C x=0).card ≤ 𝓺^m := by
  apply shift_unique _ (fun y => X*y^𝓹)
  · intro y hy
    simpa only [one_mul,pow_one] using cube_step (V := 1) hy (show 1 ≤ 2 by decide)
      (by rw [natDegree_one]; omega : (1:Poly).natDegree+𝓹*t ≤ m)
  intro x _ y _ z _ hy hz
  rw [start_move,sub_eq_zero] at hy hz
  apply frobenius_inj Poly 𝓹
  exact mul_left_cancel₀ (pow_ne_zero _ hb) (hy.symm.trans hz)

/-- 根的平方整除时，导数候选也被整除。 -/
theorem start_root {x : Poly} (hd : P^2 ∣ C-B*x) : P ∣ startDerivative B C x := by
  obtain ⟨q,hq⟩ := hd
  rw [startDerivative,hq]
  refine ⟨B*(2*derivative P*q+P*derivative q)-derivative B*P*q,?_⟩
  unfold wronskian Polynomial.wronskian
  simp only [sq,derivative_mul]
  ring

/-- 合格行的分子与分母互素，故特征次幂试验在任何候选上至多产生一组参数。 -/
theorem start_unique (hc : IsCoprime B C) {x y z : Poly}
    (hi : Irreducible P) (hn : t ≤ P.natDegree)
    (hy : y ∈ vectors t) (hz : z ∈ vectors t)
    (hy' : P^2 ∣ C-B*(x+y^𝓹)) (hz' : P^2 ∣ C-B*(x+z^𝓹)) : y=z := by
  have hd := (dvd_pow_self P (by decide : 2 ≠ 0)).trans hy'
  have he := (dvd_pow_self P (by decide : 2 ≠ 0)).trans hz'
  have hcp : IsCoprime P B := hi.coprime_iff_not_dvd.mpr fun hp =>
    hi.coprime_iff_not_dvd.mp (hc.of_isCoprime_of_dvd_left hp)
      ((dvd_sub_left (dvd_mul_of_dvd_left hp _)).mp hd)
  apply short_dvd_eq hy hz hn
  apply hi.prime.dvd_of_dvd_pow (n := 𝓹)
  apply hcp.dvd_of_dvd_mul_left
  rw [sub_pow_char,show B*(y^𝓹-z^𝓹)=C-B*(x+z^𝓹)-(C-B*(x+y^𝓹)) by ring]
  exact dvd_sub he hd

/-- 起点候选的次数上界。 -/
theorem start_degree (B C : Poly) {x : Poly} (hx : x ∈ vectors m) :
    (startDerivative B C x).natDegree ≤ 2*B.natDegree+C.natDegree+m := by
  unfold startDerivative wronskian Polynomial.wronskian
  have h₀ : x.natDegree ≤ m := mem_polyBox.mp (mem_filter.mp hx).1
  have h₁ := natDegree_mul_le (p := B) (q := x)
  have h₂ := natDegree_sub_le C (B*x)
  generalize C-B*x=A at *
  have h₃ := natDegree_mul_le (p := B) (q := derivative A)
  have h₄ := natDegree_mul_le (p := derivative B) (q := A)
  have h₅ := natDegree_derivative_le A
  have h₆ := natDegree_derivative_le B
  exact (natDegree_sub_le _ _).trans (by omega)

/-- 对给定行，删除起点含大素因子平方的样本。 -/
theorem start_count (hb : B ≠ 0) (hc : IsCoprime B C) (hm : 𝓹*t ≤ m) :
    𝓺^t * ((vectors m).filter fun x => ¬NoDouble (C-B*x) t).card ≤
      𝓺^m * (2*B.natDegree+C.natDegree+m+1) := by
  let bad := fun x => ¬NoDouble (C-B*x) t
  let U := fun x => startDerivative B C x ≠ 0 ∧ bad x
  let d := 2*B.natDegree+C.natDegree+m
  have hs : 𝓺^t * ((vectors m).filter U).card ≤ 𝓺^m*d := by
    apply shift_count _ (fun y => y^𝓹)
    · intro y hy
      simpa only [one_mul,pow_zero] using cube_step (V := 1) hy (show 0 ≤ 2 by decide)
        (by rw [natDegree_one]; omega : (1:Poly).natDegree+𝓹*t ≤ m)
    intro x hx
    by_cases he : startDerivative B C x = 0
    · simp only [U,start_fixed,he]
      simp
    let Z (P : Poly) := (vectors t).filter fun y =>
      t ≤ P.natDegree ∧ P^2 ∣ C-B*(x+y^𝓹)
    have hz (P) (hp : P ∈ factors (startDerivative B C x)) : (Z P).card ≤ 1 := by
      apply card_le_one.mpr
      intro y hy z hz
      obtain ⟨hy,hn,hy'⟩ := mem_filter.mp hy
      obtain ⟨hz,_,hz'⟩ := mem_filter.mp hz
      exact start_unique hc (factor_family he _ hp).2 hn hy hz hy' hz'
    refine (card_le_card ?_).trans ((card_biUnion_le_card_mul _ _ _ hz).trans
      (by rw [mul_one]; exact (factors_card he).trans (start_degree B C hx)))
    intro y hy
    obtain ⟨hy,_,hbad⟩ := mem_filter.mp hy
    unfold bad NoDouble at hbad
    push Not at hbad
    obtain ⟨P,hp,hi,ht,hp'⟩ := hbad
    have hh := start_root hp'
    rw [start_fixed] at hh
    exact mem_biUnion.mpr ⟨P,(mem_factors he).mpr ⟨hp,hi,hh⟩,mem_filter.mpr ⟨hy,ht,hp'⟩⟩
  rw [mul_add,mul_one]
  refine le_trans ?_ (Nat.add_le_add hs (start_zero hb hm C))
  rw [← mul_add]
  apply Nat.mul_le_mul_left
  refine (card_le_card ?_).trans (card_union_le _ _)
  intro x hx
  obtain ⟨hx,he⟩ := mem_filter.mp hx
  by_cases h : startDerivative B C x = 0
  · exact mem_union_right _ (mem_filter.mpr ⟨hx,h⟩)
  exact mem_union_left _ (mem_filter.mpr ⟨hx,h,he⟩)

end
end OddGoldbach.Critical

end CriticalStart

section CriticalDuoShape

/-!
# 双行消去中实际使用的参数条件

利用辅助素方向的次数调节模三条件，使临界多项式恒首一且具有固定次数。
起点条件与方向无关。大共享素因子是否出现是条目对的条件，
在确定单个条目参加求和时不作限制。
-/

open Polynomial hiding wronskian
open Finset
open scoped Classical

namespace OddGoldbach.Critical

noncomputable section

open Pick

/-- 操作自由窗口、搬移分子与临界多项式所需的有限不等式。 -/
structure DuoShape (v u w m h₁ h₂ z y s r a d T b t c n K L : ℕ) : Prop where
  trial : TriSize y s c a K T b t L
  lower : v+u+m ≤ h₁
  upper : h₁ ≤ v+u+m+1
  right : v+w+m ≤ h₂
  offset : u+b ≤ w
  small : t ≤ z
  starts : 𝓹*t ≤ m
  step : s+(𝓹-1)*r+𝓹*c ≤ m+(𝓹-1)
  residue : 𝓹 ∣ d
  degrees : h₂+r=v+w+s+d+1
  order : 2*(v+w+s)+d=n
  budget : n ≤ K*a
  volume : 3*T+2*(b*t)+2*L < n

variable {p : Duo} {v u w m h₁ h₂ z y s r a d T b t c n K L : ℕ}
  {F X Y Z x P R : Poly} (g : DuoShape v u w m h₁ h₂ z y s r a d T b t c n K L)

include g

/-- 起点不含大平方因子时满足分组前提。 -/
theorem DuoShape.start (h : p.Valid F X Y Z v u w h₁ h₂ z y)
    (hx : x ∈ vectors m) (he : NoDouble (Z-p.B*x) t) :
    (p.frame X Y Z x).Start y t (v+w+h₂) :=
  ⟨h.ready x,h.clean.base.1,h.square,rough_mono h.base g.small,he,
    h.clean.base.2.trans_le (Nat.le_add_right _ _),
    (h.frame_right g.right hx).2.trans_le (Nat.le_add_left _ _)⟩

/-- 第二个临界多项式的首项固定，故不需要最后再排除高次项的偶然消失。 -/
theorem DuoShape.critical {B C : Poly} (hb : monicAt (v+w) B) (hc : monicAt h₂ C)
    (hp : monicAt s P) (hr : monicAt r R) :
    monicAt n (wronskian (B*P) (C*R)) := by
  have hB := monicAt_mul hb hp
  have hY := monicAt_mul hc hr
  rw [g.degrees,← hB.2] at hY
  rw [← g.order,← hB.2]
  exact diff_monic hB.1 hY g.residue

/-- 合格的加强选取给出行对消去所需的全部方向性条件。 -/
theorem DuoShape.chosen (h : p.Valid F X Y Z v u w h₁ h₂ z y)
    (hx : x ∈ vectors m) (q : Step P R s r y)
    (he : duoEligible p.B p.A P R a T b t (Z-p.B*x)) :
    (p.frame X Y Z x).Chosen P R c a K T b t L := by
  have hc := h.frame_right g.right hx
  have hk := g.critical h.clean.base hc q.prime q.mult
  have hB := monicAt_mul h.clean.base q.prime
  refine ⟨?_,he.2.2,g.volume.trans_eq hk.2.symm⟩
  apply selected_line hB.1 q.mult.1 hc.1
    (squarefree_mul_iff.mpr ⟨(IsCoprime.mul_right_iff.mp he.1.1).1.symm.isRelPrime,h.square,q.sp⟩)
    q.sr ((IsCoprime.mul_right_iff.mp he.1.2.1).1.symm.mul_left q.unit)
    (IsCoprime.mul_right_iff.mp he.2.1.symm).2 rfl hk.1.ne_zero he.1.2.2.1
    he.1.2.2.2 (hk.2.trans_le g.budget)
  rw [natDegree_mul hB.1.ne_zero (pow_ne_zero _ q.mult.1.ne_zero),natDegree_pow,
    hB.2,q.mult.2,hc.2]
  have hh := g.right
  have hm := g.step
  omega

/-- 起点大平方因子在整条行上的损失。 -/
theorem DuoShape.drop_start (h : p.Valid F X Y Z v u w h₁ h₂ z y) :
    (𝓺:ℝ)^b * ((vectors m).filter fun x => ¬NoDouble (Z-p.B*x) t).card ≤
      (𝓺:ℝ)^m * ((2*(v+w)+h₂+m+1 : ℕ):ℝ) := by
  have hb : b ≤ t :=
    (Nat.le_mul_of_pos_right b (by positivity : 0 < 2^(K+K+2))).trans g.trial.saving
  have hh := start_count h.clean.base.1.ne_zero h.unit_right g.starts
  rw [h.clean.base.2,h.right.2] at hh
  exact real_count ((Nat.mul_le_mul_right _ (Nat.pow_le_pow_right order_pos hb)).trans hh)

end
end OddGoldbach.Critical

end CriticalDuoShape

section CriticalDuoPrune

/-!
# 移去起点的大平方因子

先把所有特征次幂平移写成按起点求和的形式，再排除含有大平方因子的第二分子。
此排除依赖起点而未必沿平移不变。单点对平移变量的截断筛绝对均值
只有多项式损失，故起点计数可直接给出所需误差。
-/

open Polynomial Finset
open scoped Classical

namespace OddGoldbach.Critical

noncomputable section

open Pick

/-- 未随方向改变的起点条件。 -/
def startSimple (Z : Duo → Poly) (t : ℕ) (i : DuoEntry) :=
  NoDouble (Z i.1-i.1.B*i.2) t

/-- 指定方向实际接受的全部起点，尚未删除大平方因子。 -/
def duoKept (S : Finset Duo) (m : ℕ) (Z : Duo → Poly) (R : Poly)
    (a T b t : ℕ) (P : Poly) : Finset DuoEntry :=
  (S ×ˢ vectors m).filter fun i =>
    duoEligible i.1.B i.1.A P R a T b t (Z i.1-i.1.B*i.2)

/-- 删除大平方起点的指数因子。 -/
def startLoss (v w h₂ m b : ℕ) : ℝ := ((2*(v+w)+h₂+m+1 : ℕ):ℝ)/(𝓺:ℝ)^b

variable {v u w h₁ h₂ z y s r m c a d n K T b t L : ℕ} {F P R : Poly}
    {X Y Z : Duo → Poly} {S : Finset Duo} {W : Finset Poly → ℝ}
    {A : Poly → Prop} {U : DuoEntry → ℂ} {q : DuoEntry → Trio} {i : DuoEntry}

/-- 任意一个起点对平移求和后的绝对值上界。 -/
theorem duoCell_absolute (hc : 2*L ≤ c) (hy : 1 ≤ y)
    (hq : (q i).ready y) (hp : rough y P) (hr : rough y R)
    (hw : ∀ I, |W I| ≤ 1) (hU : ‖U i‖ ≤ 1)
    (Y : Duo → Poly) (A : Poly → Prop) (f : DuoEntry → Frequency) :
    ‖∑ x ∈ vectors c, duoCell q Y P R y L W A U f i x‖ ≤ (𝓺:ℝ)^c*(1+triCost y) := by
  apply (norm_sum_le _ _).trans
  refine le_trans (sum_le_sum ?_) (Trio.weight_absolute hy hc hq (tri_rough hp hr) hw A)
  intro x _
  rw [duoCell,norm_mul]
  apply (mul_le_of_le_one_left (norm_nonneg _) (sharedSign_le _ _ _ _)).trans
  rw [norm_mul,norm_mul,phase_norm,mul_one]
  apply (mul_le_of_le_one_left (norm_nonneg _) hU).trans
  rw [Trio.signed,Complex.norm_real,Real.norm_eq_abs,abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (mu_le _)

variable (g : DuoShape v u w m h₁ h₂ z y s r a d T b t c n K L)
    (h : ∀ p ∈ S, p.Valid F (X p) (Y p) (Z p) v u w h₁ h₂ z y)
include g h

set_option maxHeartbeats 550000 in
/-- 在全部起点中统计需要排除的样本，统一保留指数节省。 -/
theorem DuoShape.bad_starts :
    (((S ×ˢ vectors m).filter fun i => ¬startSimple Z t i).card:ℝ) ≤
      (𝓺:ℝ)^(m+2*v+u+w)*startLoss v w h₂ m b := by
  have hc : (S.card:ℝ) ≤ (𝓺:ℝ)^(2*v+u+w) := by
    exact_mod_cast duo_card (fun p hp => (h p hp).clean)
  have hc' : (S.card:ℝ)*(𝓺:ℝ)^m ≤ (𝓺:ℝ)^(m+2*v+u+w) := by
    rw [show m+2*v+u+w = 2*v+u+w+m by omega,pow_add]
    exact mul_le_mul_of_nonneg_right hc (by positivity)
  rw [startLoss,← mul_div_assoc,le_div_iff₀ (by positivity),mul_comm,
    ← sum_boole,sum_product,mul_sum]
  apply le_trans _ (mul_le_mul_of_nonneg_right hc' (Nat.cast_nonneg (2*(v+w)+h₂+m+1)))
  rw [mul_assoc,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun p hp => ?_
  change (𝓺:ℝ)^b * (∑ x ∈ vectors m, if ¬NoDouble (Z p-p.B*x) t then (1:ℝ) else 0) ≤ _
  rw [sum_boole]
  exact g.drop_start (h p hp)

/-- 即使再按方向筛选，需删除的起点的总质量仍由母集合控制。 -/
theorem DuoShape.charge (q : Step P R s r y) (hw : ∀ I, |W I| ≤ 1)
    (hU : ∀ i, ‖U i‖ ≤ 1) (A : Poly → Prop) (f : DuoEntry → Frequency) :
    ‖∑ i ∈ (duoKept S m Z R a T b t P).filter (fun i => ¬startSimple Z t i),
      ∑ x ∈ vectors c, duoCell (rowFrame X Y Z) Y P R y L W A U f i x‖ ≤
      (𝓺:ℝ)^(m+2*v+u+w)*startLoss v w h₂ m b * ((𝓺:ℝ)^c*(1+triCost y)) := by
  have ht := triCost_nonneg y
  refine (norm_sum_le _ _).trans ?_
  have hc := g.bad_starts h
  apply le_trans _ (mul_le_mul_of_nonneg_right hc (by positivity))
  rw [← nsmul_eq_mul,← sum_const]
  have hsub : duoKept S m Z R a T b t P ⊆ S ×ˢ vectors m := filter_subset _ _
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg
    (filter_subset_filter (fun i => ¬startSimple Z t i) hsub)
    (fun _ _ _ => by positivity))
  refine sum_le_sum fun i hi => ?_
  have hp := (mem_product.mp (mem_filter.mp (mem_filter.mp hi).1).1).1
  exact duoCell_absolute (i := i) (q := rowFrame X Y Z) (U := U) ((Nat.le_add_left _ _).trans g.trial.cost) g.trial.positive
    ((h i.1 hp).ready i.2) q.rp q.rr hw (hU i) Y A f

end
end OddGoldbach.Critical

end CriticalDuoPrune

section CriticalDuoCells

/-!
# 汇总第二次分组和起点例外

每个固定乘数 R 上，按方向 P 及起点集合求和。
含大平方因子的起点逐一取绝对值，其余起点同时使用第二次分组上界。
两类截取都允许依赖外部条目，无须预先删去规模小的组。
-/

open Polynomial Finset
open scoped Classical

namespace OddGoldbach.Critical

noncomputable section

open Pick

variable {v u w h₁ h₂ z y s r m c a d n K T b t L : ℕ} {F R : Poly}
    {X Y Z : Duo → Poly} {S : Finset Duo} {W : Finset Poly → ℝ}
    {U : Poly → DuoEntry → ℂ}

/-- 先移动起点，再对平移方向求和的相对误差。 -/
def duoCellCost (v w h₂ m y s b : ℕ) :=
  duoRate y s (v+w+h₂) b (v+w) + startLoss v w h₂ m b * (1+triCost y)

/-- 分组误差非负。 -/
theorem duoCellCost_nonneg (v w h₂ m y s b : ℕ) : 0 ≤ duoCellCost v w h₂ m y s b := by
  have := triCost_nonneg y
  unfold duoCellCost startLoss duoRate
  positivity

variable (g : DuoShape v u w m h₁ h₂ z y s r a d T b t c n K L)
    (h : ∀ p ∈ S, p.Valid F (X p) (Y p) (Z p) v u w h₁ h₂ z y)
include g h

omit g in
/-- 全部起点的包围体积。 -/
theorem duo_population (m : ℕ) :
    ((S ×ˢ vectors m).card:ℝ) ≤ (𝓺:ℝ)^(m+2*v+u+w) := by
  rw [card_product,card_vectors,mul_comm]
  exact_mod_cast (Nat.mul_le_mul_left (𝓺^m) (duo_card (fun p hp => (h p hp).clean))).trans_eq
    (by rw [← pow_add]; congr 1; omega : 𝓺^m*𝓺^(2*v+u+w) = 𝓺^(m+2*v+u+w))

/-- 固定 R 后，对全部方向和起点的相位加权总和给出估计。 -/
theorem DuoShape.cells (q : ∀ P ∈ primes s, Step P R s r y) (hr : rough y R)
    (hw : ∀ I, |W I| ≤ 1) (A : Poly → Prop)
    (hU : ∀ P i, ‖U P i‖ ≤ 1) (f : Poly → DuoEntry → Frequency) :
    ∑ P ∈ primes s, ‖∑ i ∈ duoKept S m Z R a T b t P, ∑ x ∈ vectors c,
      duoCell (rowFrame X Y Z) Y P R y L W A (U P) (f P) i x‖ ≤
      ((primes s).card*(𝓺:ℝ)^c)*(𝓺:ℝ)^(m+2*v+u+w)*duoCellCost v w h₂ m y s b := by
  let S₀ := (S ×ˢ vectors m).filter (startSimple Z t)
  let H (P : Poly) := (duoKept S m Z R a T b t P).filter (startSimple Z t)
  let G (P : Poly) (i : DuoEntry) :=
    ∑ x ∈ vectors c, duoCell (rowFrame X Y Z) Y P R y L W A (U P) (f P) i x
  have h₀ (i) (hi : i ∈ S₀) := mem_product.mp (mem_filter.mp hi).1
  have hvalid (i) (hi : i ∈ S₀) := h i.1 (h₀ i hi).1
  have hm (i) (hi : i ∈ S₀) := rowLabel_mem (hvalid i hi) g.lower (h₀ i hi).2
  have hn : (S₀.card:ℝ) ≤ (𝓺:ℝ)^(m+2*v+u+w) :=
    (Nat.cast_le.mpr (card_filter_le _ _)).trans (duo_population h m)
  have hf (P) (_hp : P ∈ primes s) : H P ⊆ S₀ :=
    filter_subset_filter _ (filter_subset _ _)
  have ht (P) (hp : P ∈ primes s) (i) (hi : i ∈ H P) :
      (rowFrame X Y Z i).Chosen P R c a K T b t L := by
    have hh := hf P hp hi
    exact g.chosen (hvalid i hh) (h₀ i hh).2 (q P hp) (mem_filter.mp (mem_filter.mp hi).1).2
  have hh := grouped_duo g.trial hvalid hm g.upper g.offset hn
    (fun i hi => g.start (hvalid i hi) (h₀ i hi).2 (mem_filter.mp hi).2)
    hf ht (fun P hp => (q P hp).rp) hr hw A (fun P _ i _ => hU P i) f
  let V := (𝓺:ℝ)^(m+2*v+u+w)*startLoss v w h₂ m b * ((𝓺:ℝ)^c*(1+triCost y))
  calc
    _ ≤ ∑ P ∈ primes s, (‖∑ i ∈ H P, G P i‖ + V) := by
      refine sum_le_sum fun P hp => ?_
      change ‖∑ i ∈ duoKept S m Z R a T b t P, G P i‖ ≤ _
      rw [← sum_filter_add_sum_filter_not _ (startSimple Z t)]
      exact (norm_add_le _ _).trans (add_le_add le_rfl
        (g.charge h (q P hp) hw (hU P) A (f P)))
    _ ≤ _ := by
      rw [sum_add_distrib,sum_const,nsmul_eq_mul]
      exact (add_le_add hh le_rfl).trans_eq (by unfold V duoCellCost; ring)

end
end OddGoldbach.Critical

end CriticalDuoCells

end
