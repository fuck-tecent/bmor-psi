import Conjectures.Goldbach.FfsumOdd.OriginCost
import Conjectures.Goldbach.FfsumOdd.RegularData
import Conjectures.Goldbach.FfsumOdd.Inserted
import Conjectures.Goldbach.FfsumOdd.FieldAndSieve
import Conjectures.Goldbach.FfsumOdd.OriginTail
import Conjectures.Goldbach.FfsumOdd.UnitWindows
import Conjectures.Goldbach.FfsumOdd.WindowSupply

section

/-!
Adapted for arbitrary finite fields of odd order from
Conjectures.Goldbach.FfsumMass.PatternOriginJourney in CGandGameEngineLearner/goldbach-proofs,
commit 275fa8c, under the Apache License, Version 2.0.
The analytic argument follows Sihan Chen,
Critical polynomials and factorization patterns,
https://hexagonmath.org/2612.01695v1, CC BY 4.0.
-/

open OddCarrier
variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]


section PatternOriginPrune

/-!
# 从边际样本中保留单重且不共用的大素因子

候选素因子的次数至多为平滑阈值。平方整除的例外按次数求并，
一次整除的例外只沿固定临界多项式的不同素因子求并。
两项统一保留域大小的 U/3 次幂这一节省。
-/

open Polynomial hiding wronskian
open Finset Filter UniqueFactorizationMonoid
open scoped Classical

namespace OddGoldbach.Pattern.Unmarked

open Critical

noncomputable section

variable {A B C D E F G H I J K L M P Q R S W Y Z x y z : Poly}
  {a b c d e f h i j k l m n r s t u v N U T q : ℕ}
  {ε δ : ℝ}

/-- 双行配对前单个端点的充分条件。 -/
def Clear (D H W : Poly) (a r U : ℕ) : Prop :=
  Regular D H a r ∧ ∃ P ∈ factors H, U ≤ P.natDegree ∧ ¬P^2 ∣ H ∧ ¬P ∣ W

/-- 所有可能的重因子例外。 -/
def repeated (D C V : Poly) (m a U : ℕ) : Finset Poly :=
  (Icc U a).biUnion (squareLevel D C V m)

/-- 由逐层估计相加控制重因子。 -/
theorem repeated_count (D C V : Poly) (U : ℕ) (hm : 3*a ≤ m) :
    𝓺^(U/3) * (repeated D C V m a U).card ≤ 𝓺^m*(a+1) := by
  calc
    _ ≤ ∑ e ∈ Icc U a, 𝓺^(U/3)*(squareLevel D C V m e).card := by
      rw [← mul_sum]
      exact Nat.mul_le_mul_left _ card_biUnion_le
    _ ≤ ∑ _ ∈ Icc U a, 𝓺^m := by
      apply sum_le_sum
      intro e he
      obtain ⟨hl,hu⟩ := mem_Icc.mp he
      exact squareLevel_count D C V hl (by omega)
    _ ≤ _ := by
      rw [sum_const,smul_eq_mul,Nat.card_Icc,mul_comm]
      exact Nat.mul_le_mul_left _ (by omega)

/-- 与固定多项式 W 共有一枚大素因子的例外。 -/
def shared (D C V W : Poly) (m a U : ℕ) : Finset Poly :=
  ((factors W).filter fun P => U ≤ P.natDegree ∧ P.natDegree ≤ a ∧
    IsCoprime P D ∧ IsCoprime P V).biUnion fun P =>
      (vectors m).filter fun x => P ∣ linearCrit D C V x

/-- 每枚被禁止的大素因子至多留下其范数倒数大小的密度。 -/
theorem shared_count (D C V : Poly) (U : ℕ) (hw : W ≠ 0) (hm : 3*a ≤ m) :
    𝓺^(U/3) * (shared D C V W m a U).card ≤ 𝓺^m*W.natDegree := by
  let S := (factors W).filter fun P => U ≤ P.natDegree ∧ P.natDegree ≤ a ∧
    IsCoprime P D ∧ IsCoprime P V
  let T := fun P => (vectors m).filter fun x => P ∣ linearCrit D C V x
  calc
    _ ≤ ∑ P ∈ S, 𝓺^(U/3)*(T P).card := by
      rw [← mul_sum]
      exact Nat.mul_le_mul_left _ card_biUnion_le
    _ ≤ ∑ _ ∈ S, 𝓺^m := by
      refine sum_le_sum fun P hp => ?_
      obtain ⟨hp,hU,ha,hd,hv⟩ := mem_filter.mp hp
      have hi := ((mem_factors hw).mp hp).2.1
      exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right order_pos
        ((Nat.div_le_self U 3).trans hU))).trans
        (linearCrit_squarefree (C:=C) hi.squarefree hd hv (by omega))
    _ ≤ _ := by
      rw [sum_const,smul_eq_mul,mul_comm]
      exact Nat.mul_le_mul_left _ ((card_filter_le _ _).trans (factors_card hw))

/-- 在联合例外集以外，任一已标记的端点都满足所需的有效性。 -/
theorem clear_of_outside {V : Poly} (hv : V ≠ 0) (hV : V.natDegree < U) (hw : W ≠ 0)
    (hx : x ∈ vectors m) (hn : linearCrit D C V x ≠ 0)
    (hd : (linearCrit D C V x).natDegree ≤ r*a)
    (hr : regularSample D a (linearCrit D C V x))
    (hmark : ∃ P ∈ factors (linearCrit D C V x), U ≤ P.natDegree)
    (hout : x ∉ repeated D C V m a U ∪ shared D C V W m a U) :
    Clear D (linearCrit D C V x) W a r U := by
  obtain ⟨P,hp,hP⟩ := hmark
  obtain ⟨hm,hi,hf⟩ := (mem_factors hn).mp hp
  have ha := hr.2 P hm hi hf
  have hc := (hr.1.of_isCoprime_of_dvd_right hf).symm
  have hq : IsCoprime P V := hi.coprime_iff_not_dvd.mpr
    (fun h => by have := natDegree_le_of_dvd h hv; omega)
  refine ⟨⟨hn,hr,hd⟩,P,hp,hP,?_,?_⟩
  · intro he
    exact hout (mem_union_left _ (mem_biUnion.mpr ⟨P.natDegree,mem_Icc.mpr ⟨hP,ha⟩,
      mem_biUnion.mpr ⟨P,mem_filter.mpr ⟨mem_monics.mpr ⟨hm,rfl⟩,hc,hq⟩,mem_filter.mpr ⟨hx,he⟩⟩⟩))
  intro he
  exact hout (mem_union_right _ (mem_biUnion.mpr ⟨P,
    mem_filter.mpr ⟨(mem_factors hw).mpr ⟨hm,hi,he⟩,hP,ha,hc,hq⟩,mem_filter.mpr ⟨hx,hf⟩⟩))

/-- 由边际下界和例外预算，得到最终可用样本的定量比例。 -/
theorem prune {V : Poly} (hv : V ≠ 0) (hV : V.natDegree < U) (hw : W ≠ 0)
    (hm : 3*a ≤ m)
    (hn : ∀ x ∈ vectors m, linearCrit D C V x ≠ 0)
    (hd : ∀ x ∈ vectors m, (linearCrit D C V x).natDegree ≤ r*a)
    (he : 2*k*(a+1+W.natDegree) ≤ 𝓺^(U/3))
    (hl : 𝓺^m ≤ k*((vectors m).filter fun x => regularSample D a (linearCrit D C V x) ∧
       ∃ P ∈ factors (linearCrit D C V x), U ≤ P.natDegree).card) :
    𝓺^m ≤ 2*k*((vectors m).filter fun x => Clear D (linearCrit D C V x) W a r U).card := by
  let bad := repeated D C V m a U ∪ shared D C V W m a U
  let good := (vectors m).filter fun x => Clear D (linearCrit D C V x) W a r U
  have hb : 2*k*bad.card ≤ 𝓺^m := by
    apply (mul_le_mul_iff_right₀ (show (0:ℕ) < 𝓺^(U/3) by have := order_pos; positivity)).mp
    rw [mul_left_comm]
    calc
      _ ≤ 2*k*(𝓺^m*(a+1+W.natDegree)) := by
        apply Nat.mul_le_mul_left
        rw [mul_add]
        refine (Nat.mul_le_mul_left _ (card_union_le _ _)).trans ?_
        rw [mul_add]
        exact Nat.add_le_add (repeated_count D C V U hm) (shared_count D C V U hw hm)
      _ ≤ _ := by rw [mul_left_comm,mul_comm (𝓺^(U/3))]; exact Nat.mul_le_mul_left _ he
  have hh := hl.trans (Nat.mul_le_mul_left _ ((card_le_card (t:=good ∪ bad) (by
    intro x hx
    obtain ⟨hx,hr,hs⟩ := mem_filter.mp hx
    refine mem_union.mpr (or_iff_not_imp_right.mpr fun h => ?_)
    exact mem_filter.mpr ⟨hx,clear_of_outside hv hV hw hx (hn x hx) (hd x hx) hr hs h⟩
    )).trans (card_union_le _ _)))
  change 𝓺^m ≤ 2*k*good.card
  nlinarith only [hh,hb]

end

end OddGoldbach.Pattern.Unmarked

end PatternOriginPrune

section PatternOriginSample

/-!
# 平移族中单个端点的边际密度

取辅助素数次数 s，并令短端次数 N=s+3c。对首一 b，
多项式 R+b³F 的最高次来自 b³F。于是每个端点都可用同一矩形宽度、
同一平滑阈值和同一大因子阈值。临界多项式的次数差特意取为三的倍数，
保证固定的禁因子表来自非零的首一多项式。
-/

open Polynomial hiding wronskian
open Finset Filter UniqueFactorizationMonoid
open scoped Classical

namespace OddGoldbach.Pattern.Unmarked

open Critical

noncomputable section

variable {A B C D E F G H I J K L M P Q R S W Y Z x y z : Poly}
  {a b c d e f h i j k l m n r s t u v N U T q : ℕ}
  {ε δ : ℝ}

variable {H₀ : ℕ}

/-- 控制边际密度的参数。T 是平移多项式的共同次数上限。 -/
structure Sample (N s c T a r U H₀ k : ℕ) : Prop where
  degree : s+𝓹*c=N
  positive : 0 < r
  marks : Cost.Large r H₀ U
  total : N+s+𝓹*T ≤ H₀*U
  aspect : N+s+𝓹*T ≤ r*(𝓹*c)
  smooth : N+s+𝓹*T ≤ r*a
  room : Cost.baseLength r * U ≤ 𝓹*c
  cutoff : 5000*U < s
  price : Cost.marginalPrice r * H₀ ≤ k
  discard : 2*k*(a+1+(N+s)) ≤ 𝓺^(U/3)

/-- 平移前的一条端点事件。 -/
def event (F R I B D : Poly) (a r U : ℕ) (x : Poly) : Prop :=
  Clear D (linearCrit D (R+B^𝓹*F) (-I) x) (wronskian D F) a r U

/-- 取负在长度固定的窗口上保持每个子集的基数。 -/
theorem neg_filter (m : ℕ) (p : Poly → Prop) :
    ((vectors m).filter fun x => p (-x)).card = ((vectors m).filter p).card := by
  have hn (x : Poly) : -x ∈ vectors m ↔ x ∈ vectors m := by rw [mem_vectors,degree_neg,mem_vectors]
  refine card_bij (fun x _ => -x) ?_ (fun _ _ _ _ h => neg_injective h) ?_
  · intro x hx
    exact mem_filter.mpr ⟨(hn x).mpr (mem_filter.mp hx).1,(mem_filter.mp hx).2⟩
  intro x hx
  exact ⟨-x,mem_filter.mpr ⟨(hn x).mpr (mem_filter.mp hx).1,
    by rw [neg_neg]; exact (mem_filter.mp hx).2⟩,neg_neg _⟩

/-- 固定的临界多项式也是首一多项式，故一定不为零。 -/
theorem fixed_crit (hf : monicAt (N+1) F) (hd : D ∈ primes s) (hs : s+𝓹*c=N) :
    monicAt (N+s) (wronskian D F) := by
  obtain ⟨hm,_,he⟩ := mem_primes.mp hd
  have hh := diff_monic hm (A:=F) (d:=𝓹*c) (by rw [he,hs]; exact hf) (dvd_mul_right _ _)
  rwa [he,show 2*s+𝓹*c=N+s by omega] at hh

namespace Sample
variable (q₀ : Sample N s c T a r U H₀ k)

include q₀ in
/-- 共同的尺寸约束蕴含每一条平移的边际条件。 -/
theorem scope (hd : d ≤ T) (hi : 1+𝓹*T+𝓹*i ≤ U) :
    Cost.Scope r H₀ (N+s+𝓹*d) (𝓹*c+𝓹*d) (1+𝓹*d) i (s-1) a U := by
  have h : N+s+𝓹*d ≤ N+s+𝓹*T := by have := Nat.mul_le_mul_left 𝓹 hd; omega
  have hl := q₀.cutoff
  exact ⟨h.trans q₀.total,(h.trans q₀.aspect).trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)),
    h.trans q₀.smooth,by omega,q₀.room.trans (Nat.le_add_right _ _),by omega⟩

include q₀ in
/-- 原始矩形中，含有大素因子的平滑样本占固定正比例。 -/
theorem marks_lower (hd : D ∈ primes s) (hi : M.Monic) (hI : I=M^𝓹)
    (hB : B.natDegree ≤ T) (hr : 1+𝓹*T+I.natDegree ≤ U)
    (he : 1+I.natDegree ≤ 𝓹*c) (hm : m+I.natDegree=N)
    (hp : monicAt (N+𝓹*B.natDegree+1) A) :
    𝓺^m ≤ k*((vectors m).filter fun x => regularSample D a (linearCrit D A (-I) x) ∧
      ∃ P ∈ factors (linearCrit D A (-I) x), U ≤ P.natDegree).card := by
  have hI' : I.natDegree = 𝓹*M.natDegree := by rw [hI,natDegree_pow]
  have hs := q₀.degree
  have hs' := q₀.cutoff
  have hu := q₀.scope hB (show 1+𝓹*T+𝓹*M.natDegree ≤ U by omega)
  obtain ⟨hd₀,hd₁,hd₂⟩ := mem_primes.mp hd
  have h₁ := affine_marginal_marked q₀.positive q₀.marks hu (by omega)
    (by exact dvd_add (dvd_mul_right _ _) (dvd_mul_right _ _)) hd₀ hd₁.squarefree hi
    (Pick.prime_rough hd (by omega)) (A:=A) (by
      rw [show D.natDegree+(𝓹*c+𝓹*B.natDegree)+1=N+𝓹*B.natDegree+1 by omega]; exact hp)
  rw [show D.natDegree+(𝓹*c+𝓹*B.natDegree-(1+𝓹*B.natDegree)-𝓹*M.natDegree)+1=m by omega,
    card_vectors] at h₁
  have h₂ : Cost.marginalPrice r*(N+s+𝓹*B.natDegree) ≤ U*k := by
    refine (Nat.mul_le_mul_left _ hu.total).trans ?_
    rw [← mul_assoc,mul_comm U k]
    exact Nat.mul_le_mul_right _ q₀.price
  -- 边际公式以加号参数化。取负得到后续切分恒等式所用的方向。
  have hh : ((vectors m).filter fun x => regularSample D a (linearCrit D A (-I) x) ∧
      ∃ P ∈ factors (linearCrit D A (-I) x), U ≤ P.natDegree).card =
      ((vectors m).filter fun g => regularMarked D a U (affineCritical D M A g)).card := by
    rw [← neg_filter m (fun g => regularMarked D a U (affineCritical D M A g))]
    simp only [regularMarked,Cost.largeFactor,linearCrit,affineCritical,hI,neg_mul,mul_neg]
  rw [hh]
  apply (mul_le_mul_iff_right₀ (show 0 < U by omega)).mp
  rw [← mul_assoc U k]
  exact h₁.trans (Nat.mul_le_mul_right _ h₂)

include q₀ in
/-- 每个平移在剔除例外以后仍然保留可计算的正比例。 -/
theorem marginal (hf : monicAt (N+1) F) (hd : D ∈ primes s) (hi : M.Monic) (hI : I=M^𝓹)
    (hb : B.Monic) (hB : B.natDegree ≤ T) (hr : 1+𝓹*T+I.natDegree ≤ U)
    (he : 1+I.natDegree ≤ 𝓹*c) (hm : m+I.natDegree=N)
    (hR : R ∈ vectors I.natDegree) (ha : 3*a ≤ m) :
    𝓺^m ≤ 2*k*((vectors m).filter (event F R I B D a r U)).card := by
  have hs := q₀.degree
  have hI₀ : I ≠ 0 := by rw [hI]; exact (hi.pow 𝓹).ne_zero
  have hW := fixed_crit hf hd hs
  have hh := monicAt_mul (show monicAt (𝓹*B.natDegree) (B^𝓹) from
    ⟨hb.pow _,natDegree_pow _ _⟩) hf
  have hP : monicAt (N+𝓹*B.natDegree+1) (R+B^𝓹*F) := by
    rw [add_comm R,show N+𝓹*B.natDegree+1=𝓹*B.natDegree+(N+1) by omega]
    exact monicAt_add hh (mem_vectors.mp (vector_raise hR (by omega)))
  have hk (x : Poly) (hx : x ∈ vectors m) :
      monicAt (N+s+𝓹*B.natDegree) (linearCrit D (R+B^𝓹*F) (-I) x) := by
    obtain ⟨hd,_,hd'⟩ := mem_primes.mp hd
    have hv := (vector_mul (neg_ne_zero.mpr hI₀)).mpr hx
    rw [natDegree_neg] at hv
    have hu := monicAt_add hP (mem_vectors.mp (vector_raise hv (by omega)))
    rw [show N+𝓹*B.natDegree+1=D.natDegree+(𝓹*c+𝓹*B.natDegree)+1 by omega] at hu
    have hy := diff_monic hd hu (dvd_add (dvd_mul_right _ _) (dvd_mul_right _ _))
    rwa [show 2*D.natDegree+(𝓹*c+𝓹*B.natDegree)=N+s+𝓹*B.natDegree by omega] at hy
  exact prune (neg_ne_zero.mpr hI₀) (by rw [natDegree_neg]; omega) hW.1.ne_zero ha
    (fun x hx => (hk x hx).1.ne_zero) (fun x hx => by
      rw [(hk x hx).2]; exact le_trans (by have := Nat.mul_le_mul_left 𝓹 hB; omega) q₀.smooth)
    (by rw [hW.2]; exact q₀.discard) (q₀.marks_lower hd hi hI hB hr he hm hP)

end Sample

end

end OddGoldbach.Pattern.Unmarked

end PatternOriginSample

section PatternOriginFamily

/-!
# 公共低位窗口中成对平移的代数条件

同一族 `b` 的每个成员对应一个边际事件。两个成员的差决定回到
原切分窗口时要除掉的特征次幂。要求这个除法保留模数上所有素因子，
并且给出可覆盖原首尾类的平移量。
-/

open Polynomial hiding wronskian
open Finset Filter UniqueFactorizationMonoid
open scoped Classical

namespace OddGoldbach.Pattern.Unmarked


noncomputable section

variable {A B C D E F G H I J K L M P Q R S W Y Z x y z : Poly}
  {a b c d e f h i j k l m n r s t u v N U T q : ℕ}
  {ε δ : ℝ}

/-- 一对平移的除法数据。 -/
structure PairData (M I F R B E : Poly) (h N : ℕ) where
  d : Poly
  J : Poly
  C : Poly
  step : d = E-B
  monic : d.Monic
  gap : h+3 ≤ d.natDegree
  fixed : J.Monic
  decomp : I = J*d^𝓹
  old : M ∣ J
  rad : I ∣ J^2
  offset : R+B^𝓹*F = -(d^𝓹*C)
  residue : M ∣ C-F
  low : C ∈ vectors (N-h)

/-- 有界长度的低位窗口和全部两两平移。 -/
structure Family (M F : Poly) (h k N T : ℕ) where
  b : ℕ → Poly
  L : Poly
  R : Poly
  monic : ∀ i < k, (b i).Monic
  fixed : L.Monic
  bound : ∀ i < k, (b i).natDegree ≤ T
  limit : L.natDegree ≤ T
  short : R ∈ vectors (M*L^𝓹).natDegree
  pair : ∀ i l : ℕ, i < l → l < k → PairData M (M*L^𝓹) F R (b i) (b l) h N

end

end OddGoldbach.Pattern.Unmarked

end PatternOriginFamily

section CriticalCellBase

/-!
# 由平移对指定的矩形

方向 D 的低位在 M 处固定，首项附近的系数由 Z³ 的乘法反推。
由一对平移得到短端中心 C + DZ³，细矩形以 J 为低位模数，
顶部取差的特征次幂的次数。J 同原公共模 I 具有相同的不同素因子。
-/

open Polynomial hiding wronskian
open Finset
open scoped Classical

namespace OddGoldbach.Pattern.Unmarked

noncomputable section

variable {M I A B E F R D D₀ Z P : Poly} {N h k c s T : ℕ}

/-- 方向的原始首尾类，此处尚不要求是素数。 -/
def pool (s : ℕ) (M : Poly) (h : ℕ) (F A Z : Poly) : Finset Poly :=
  box s (AdjoinRoot.mk M (A-F), high h A / high h (Z^𝓹))

/-- 把方向送到短端的仿射中心。 -/
def center (C Z D : Poly) : Poly := C+D*Z^𝓹

/-- 从一个方向及一对平移得到短端的全部自由点。 -/
def cell (p : PairData M I F R B E h N) (Z D : Poly) : Finset Poly :=
  rect N p.J (𝓹*p.d.natDegree) (center p.C Z D)

/-- 方向在共同模数上可逆，全部平移对也都能避开该模数的素因子。 -/
def SafePool (f : Family M F h k N T) (Z D : Poly) : Prop :=
  IsCoprime (M*f.L^𝓹) D ∧ ∀ i l (hi : i < l) (hl : l < k),
    Safe F (M*f.L^𝓹) (center (f.pair i l hi hl).C Z D)

namespace PairData

variable (p : PairData M I F R B E h N)

/-- 两个模数之间的自然整除。 -/
theorem divides : p.J ∣ I := ⟨p.d^𝓹,p.decomp⟩

include p in
/-- 原模 M 也整除 I。 -/
theorem original : M ∣ I := p.old.trans p.divides

/-- 细矩形的首尾总长度恰为共同模的次数。 -/
theorem length : p.J.natDegree + 𝓹*p.d.natDegree = I.natDegree := by
  conv_rhs => rw [p.decomp,natDegree_mul p.fixed.ne_zero (p.monic.pow 𝓹).ne_zero,natDegree_pow]

/-- 矩形中心的次数由方向的高位给出。 -/
theorem center_monic (hz : monicAt c Z) (hs : s+𝓹*c=N) (hd : monicAt s D) :
    monicAt N (center p.C Z D) := by
  have ht : monicAt N (D*Z^𝓹) := by
    refine ⟨hd.1.mul (hz.1.pow _),?_⟩
    rw [natDegree_mul hd.1.ne_zero (hz.1.pow _).ne_zero,natDegree_pow,hd.2,hz.2,hs]
  rw [center,add_comm]
  exact monicAt_add ht ((mem_vectors.mp p.low).trans_le (by exact_mod_cast Nat.sub_le N h))

/-- 在细矩形中，原模数上的生存条件保持不变。 -/
theorem safe_cell (hs : Safe F I (center p.C Z D)) (hp : P ∈ cell p Z D) :
    Safe F I P := by
  have hdiv : p.J ∣ P-center p.C Z D :=
    AdjoinRoot.mk_eq_mk.mp (congrArg Prod.fst (mem_box.mp hp).2)
  have hs' : Safe F p.J (center p.C Z D) :=
    ⟨hs.1.of_isCoprime_of_dvd_left p.divides,hs.2.of_isCoprime_of_dvd_left p.divides⟩
  have ht := hs'.congr hdiv
  exact ⟨(ht.1.pow_left (m := 2)).of_isCoprime_of_dvd_left p.rad,
    (ht.2.pow_left (m := 2)).of_isCoprime_of_dvd_left p.rad⟩

/-- 方向乘以特征次幂后的首一性。 -/
theorem product_degree (hz : monicAt c Z) (hs : s+𝓹*c=N) (hd : monicAt s D) :
    monicAt N (D*Z^𝓹) := by
  refine ⟨hd.1.mul (hz.1.pow _),?_⟩
  rw [natDegree_mul hd.1.ne_zero (hz.1.pow _).ne_zero,natDegree_pow,hd.2,hz.2,hs]

/-- 方向在细标签下相同，中心给出的整个矩形也相同。 -/
theorem cell_same (_hi : I.Monic) (hz : monicAt c Z) (hs : s+𝓹*c=N)
    (hd : monicAt s D) (he : monicAt s D₀) (hl : 3*I.natDegree ≤ s)
    (hx : digits I (3*I.natDegree) D = digits I (3*I.natDegree) D₀) :
    cell p Z D = cell p Z D₀ := by
  have hlen := p.length
  have ht : 𝓹*p.d.natDegree ≤ 3*I.natDegree := by omega
  have hc := coarse_eq p.divides ht hl hd he hx
  have hh : digits p.J (𝓹*p.d.natDegree) (D*Z^𝓹) =
      digits p.J (𝓹*p.d.natDegree) (D₀*Z^𝓹) := by
    rw [Reciprocal.digits_mul _ _ hd.1 (hz.1.pow _),
      Reciprocal.digits_mul _ _ he.1 (hz.1.pow _),hc]
  have heq := (digits_eq (product_degree hz hs hd) (product_degree hz hs he)
    (show 𝓹*p.d.natDegree ≤ N by omega)).mp hh
  unfold cell
  apply recenter
  apply mem_box.mpr
  refine ⟨p.center_monic hz hs hd,(digits_eq (p.center_monic hz hs hd)
    (p.center_monic hz hs he) (by omega)).mpr ?_⟩
  rw [center,center,add_sub_add_left_eq_sub]
  exact heq

end PairData

end
end OddGoldbach.Pattern.Unmarked

end CriticalCellBase

section PatternOriginPair

/-!
# 两个平移事件合成一条有效的特征次幂轨道

设 d 是有序两平移量之差。两条临界多项式分别等于左右两端临界
多项式乘以 −d³ 与 d³。光滑性和互素性沿整除传递，而有效大素因子
次数大于 d 的次数，所以不会被约去。它不整除固定的总临界多项式，
因此也不整除另一端。
-/

open Polynomial hiding wronskian
open Finset Filter UniqueFactorizationMonoid
open scoped Classical

namespace OddGoldbach.Pattern.Unmarked

open Critical

noncomputable section

variable {A B C D E F G H I J K L M P Q R S W Y Z x y z : Poly}
  {a b c d e f h i j k l m n r s t u v N U T q : ℕ}
  {ε δ : ℝ}

/-- 非零、平滑、互素与次数上界均传给因子。 -/
theorem Regular.divisor (h₀ : Regular D H a r) (hd : K ∣ H) : Regular D K a r := by
  exact ⟨ne_zero_of_dvd_ne_zero h₀.1 hd,⟨h₀.2.1.1.of_isCoprime_of_dvd_right hd,
    fun P hp hi he => h₀.2.1.2 P hp hi (he.trans hd)⟩,
    (natDegree_le_of_dvd hd h₀.1).trans h₀.2.2⟩

/-- 第二个自变量中的特征次幂因子提出临界行列式。 -/
theorem extract (D B P : Poly) : wronskian D (B^𝓹*P) = B^𝓹*wronskian D P := by
  unfold wronskian Polynomial.wronskian
  rw [derivative_mul,derivative_flat]
  ring

namespace PairData

variable (p : PairData M I F R B E h N)

/-- 首一矩形中以自由参数 x 编号的切分点。 -/
def point (Z D x : Poly) : Poly := center p.C Z D+p.J*x

/-- 第一端的平移恒等式，含负的特征次幂倍数。 -/
theorem left (D Z x : Poly) :
    linearCrit D (R+B^𝓹*F) (-I) x = -(p.d^𝓹*wronskian D (p.point Z D x)) := by
  have he : R+B^𝓹*F+ -I*x = (-p.d)^𝓹*(p.point Z D x-D*Z^𝓹) := by
    rw [p.offset,show -I*x = -(p.J*p.d^𝓹)*x by rw [← p.decomp]]
    unfold point center
    rw [char_odd.neg_pow]; ring
  rw [linearCrit,he,extract,wronskian_shift]
  rw [char_odd.neg_pow]; ring

/-- 第二端的平移恒等式，正特征使差的特征次幂等于特征次幂之差。 -/
theorem right (D Z x : Poly) :
    linearCrit D (R+E^𝓹*F) (-I) x = p.d^𝓹*wronskian D (F-p.point Z D x) := by
  have hd : p.d^𝓹 = E^𝓹-B^𝓹 := by rw [p.step,sub_pow_char]
  have he : R+E^𝓹*F+ -I*x = p.d^𝓹*(F-p.point Z D x-D*(-Z)^𝓹) := by
    rw [show R+E^𝓹*F=R+B^𝓹*F+p.d^𝓹*F by rw [hd]; ring,p.offset,
      show -I*x = -(p.J*p.d^𝓹)*x by rw [← p.decomp]]
    unfold point center
    rw [char_odd.neg_pow]; ring
  rw [linearCrit,he,extract,wronskian_shift]

/-- 同一对平移同时命中时，输出有效点。 -/
theorem active (hu : I.natDegree < U) (Z : Poly)
    (hx : event F R I B D a r U x) (hy : event F R I E D a r U x) :
    Active F D (p.point Z D x) a r U := by
  rw [event,p.left D Z x] at hx
  rw [event,p.right D Z x] at hy
  obtain ⟨hx,P,hp,hU,hs,hn⟩ := hx
  have hl := hx.divisor (dvd_neg.mpr (dvd_mul_left _ _))
  have hr := hy.1.divisor (dvd_mul_left _ _)
  obtain ⟨hm,hi,hf⟩ := (mem_factors hx.1).mp hp
  have hd : ¬P ∣ p.d := by
    have := Cost.scaled p.d.natDegree
    intro hq
    have := natDegree_le_of_dvd hq p.monic.ne_zero
    have := p.length
    omega
  have hv := (hi.prime.dvd_or_dvd (dvd_neg.mp hf)).resolve_left
    (fun h => hd (hi.prime.dvd_of_dvd_pow h))
  refine ⟨hl,hr,P,(mem_factors hl.1).mpr ⟨hm,hi,hv⟩,
    fun h => hs (dvd_neg.mpr (dvd_mul_of_dvd_right h _)),?_,hU⟩
  intro hw
  rw [wronskian_sub] at hw
  exact hn ((dvd_sub_left hv).mp hw)

/-- 以实数指示函数表达同一条蕴含。 -/
theorem active_le (hu : I.natDegree < U) (D Z x : Poly) (a r : ℕ) :
    (if event F R I B D a r U x ∧ event F R I E D a r U x then (1:ℝ) else 0) ≤
      flag F D (p.point Z D x) a r U := by
  split
  next h => rw [flag,ite_eq_left (p.active hu Z h.1 h.2)]
  exact (flag_range _ _ _ _ _ _).1

end PairData

end

end OddGoldbach.Pattern.Unmarked

end PatternOriginPair

section PatternOriginPigeon

/-!
# 成对命中的初等计数

每个样本若至少命中一次，将除最小下标外的每次命中与最小下标配对。
因而全族的成对命中总数至少是单次命中总数减去样本数。
-/

open Polynomial hiding wronskian
open Finset Filter UniqueFactorizationMonoid
open scoped Classical

namespace OddGoldbach.Pattern.Unmarked


noncomputable section

variable {A B C D E F G H I J K L M P Q R S W Y Z x y z : Poly}
  {a b c d e f h i j k l m n r s t u v N U T q : ℕ}
  {ε δ : ℝ}

/-- 长为 q 的族中严格递增的下标对。 -/
abbrev Pairs (q : ℕ) := {p : Fin q × Fin q // p.1 < p.2}

/-- 使用全部有序对数作为粗上界。 -/
theorem pairs_le (q : ℕ) : Fintype.card (Pairs q) ≤ q^2 := by
  simpa [pow_two] using (Fintype.card_le_of_injective (fun p : Pairs q => p.val)
    Subtype.val_injective)

/-- 长度至少二时，可用第一对下标。 -/
theorem pairs_pos (hq : 2 ≤ q) : 0 < Fintype.card (Pairs q) := by
  apply Fintype.card_pos_iff.mpr
  exact ⟨⟨(⟨0,by omega⟩,⟨1,by omega⟩),show (0:ℕ) < 1 by decide⟩⟩

/-- 每一点上，固定最小命中下标，把其余下标单射到命中对。 -/
theorem pair_count (p : Fin q → Prop) :
    (∑ i : Fin q, if p i then (1:ℝ) else 0) ≤
      1 + ∑ u : Pairs q, if p u.1.1 ∧ p u.1.2 then (1:ℝ) else 0 := by
  rw [sum_boole,sum_boole]
  let S := univ.filter p
  let A := univ.filter fun u : Pairs q => p u.1.1 ∧ p u.1.2
  change (S.card:ℝ) ≤ 1 + (A.card:ℝ)
  suffices S.card ≤ 1 + A.card by exact_mod_cast this
  by_cases hs : S.Nonempty
  · let i := S.min' hs
    have hi : i ∈ S := min'_mem S hs
    have hl (j : ↥(S.erase i)) : i < j.val := lt_of_le_of_ne
      (min'_le S _ (mem_of_mem_erase j.property)) (Ne.symm (mem_erase.mp j.property).1)
    let f (j : ↥(S.erase i)) : Pairs q := ⟨(i,j.val),hl j⟩
    have hq : (S.erase i).attach.card ≤ A.card := by
      apply card_le_card_of_injOn f
      · exact fun j _ => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2,
          (mem_filter.mp (mem_of_mem_erase j.property)).2⟩
      exact fun j _ k _ he => Subtype.ext (congrArg (fun z : Pairs q => z.val.2) he)
    rw [card_attach,card_erase_of_mem hi] at hq
    omega
  rw [not_nonempty_iff_eq_empty.mp hs,card_empty]
  exact Nat.zero_le _

/-- 若期望命中次数至少为二，则成对命中的总数至少等于样本数。 -/
theorem pigeon (S : Finset Poly) (p : Fin q → Poly → Prop)
    (hk : 0 < k) (hq : 4*k ≤ q)
    (hs : ∀ i : Fin q, S.card ≤ 2*k*(S.filter (p i)).card) :
    (S.card:ℝ) ≤ ∑ u : Pairs q, ∑ x ∈ S,
      if p u.1.1 x ∧ p u.1.2 x then (1:ℝ) else 0 := by
  have hvol : 2*(S.card:ℝ) ≤ ∑ i : Fin q, ∑ x ∈ S, if p i x then (1:ℝ) else 0 := by
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2*k by positivity)
    rw [mul_sum]
    calc
      _ ≤ ∑ _i : Fin q, (S.card:ℝ) := by
        rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,← mul_assoc]
        exact mul_le_mul_of_nonneg_right (by
          rw [show (2:ℝ)*k*2=4*k by ring]; exact_mod_cast hq) (by positivity)
      _ ≤ _ := by
        refine sum_le_sum fun i _ => ?_
        rw [sum_boole]
        exact_mod_cast hs i
  rw [sum_comm] at hvol ⊢
  have hh := hvol.trans (sum_le_sum fun x _ => pair_count (fun i => p i x))
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one] at hh
  linarith

end

end OddGoldbach.Pattern.Unmarked

end PatternOriginPigeon

section PatternOriginJoint

/-!
# 从事件对转向全部切分点

对于固定的素数 D，把同一平移族各成员的边际下界相加。
两两命中的点给出相应矩形中的有效点。因为矩形的自由长度相同，
对所有下标对求和后，至少能取得一个完整矩形的样本量。
-/

open Polynomial hiding wronskian
open Finset Filter UniqueFactorizationMonoid
open scoped Classical

namespace OddGoldbach.Pattern.Unmarked

open Critical

noncomputable section

variable {A B C D E F G H I J K L M P Q R S W Y Z x y z : Poly}
  {a b c d e f h i j k l m n r s t u v N U T q : ℕ}
  {ε δ : ℝ}

variable {H₀ : ℕ}

namespace Family

variable (f₀ : Family M F h q N T)

/-- 共同低位模数。 -/
abbrev modAll := M*f₀.L^𝓹

/-- 所有下标对的数据，按非依赖类型统一编号。 -/
def duo (u : Pairs q) :
    PairData M f₀.modAll F f₀.R (f₀.b u.1.1.val) (f₀.b u.1.2.val) h N :=
  f₀.pair _ _ u.2 u.1.2.isLt

/-- 共同低位模数保持首一。 -/
theorem monic_mod (hm : M.Monic) : f₀.modAll.Monic := hm.mul (f₀.fixed.pow _)

/-- 一对平移的有效点数不少于该对同时命中的点数。 -/
theorem contributes (u : Pairs q) (hz : monicAt c Z) (hs : s+𝓹*c=N) (hd : monicAt s D)
    (hu : f₀.modAll.natDegree < U) (hm : m+f₀.modAll.natDegree=N) (a r : ℕ) :
    (∑ x ∈ vectors m, if event F f₀.R f₀.modAll (f₀.b u.1.1) D a r U x ∧
      event F f₀.R f₀.modAll (f₀.b u.1.2) D a r U x then (1:ℝ) else 0) ≤
    ∑ P ∈ cell (f₀.duo u) Z D, flag F D P a r U := by
  let p := f₀.duo u
  have he : m+p.J.natDegree+𝓹*p.d.natDegree=N := by rw [add_assoc,p.length,hm]
  rw [cell,param_sum (p.center_monic hz hs hd) p.fixed he]
  exact sum_le_sum fun x _ => p.active_le hu D Z x a r

/-- 边际估计相加后，所有下标对的有效点数总和的下界。 -/
theorem simultaneous (p₀ : Sample N s c T a r U H₀ k)
    (hk : 0 < k) (hq : 4*k ≤ q) (hf : monicAt (N+1) F)
    (hi : I.Monic) (hI : f₀.modAll=I^𝓹)
    (hr : 1+𝓹*T+f₀.modAll.natDegree ≤ U)
    (he : 1+f₀.modAll.natDegree ≤ 𝓹*c) (hm : m+f₀.modAll.natDegree=N)
    (ha : 3*a ≤ m) (hz : monicAt c Z) (hd : D ∈ primes s) :
    (𝓺:ℝ)^m ≤ ∑ u : Pairs q, ∑ P ∈ cell (f₀.duo u) Z D, flag F D P a r U := by
  let p (i : Fin q) := event F f₀.R f₀.modAll (f₀.b i) D a r U
  have hh (i : Fin q) : (vectors m).card ≤ 2*k*((vectors m).filter (p i)).card := by
    rw [card_vectors]
    exact p₀.marginal hf hd hi hI (f₀.monic _ i.isLt) (f₀.bound _ i.isLt) hr he hm f₀.short ha
  have hv := pigeon (vectors m) p hk hq hh
  rw [card_vectors,Nat.cast_pow] at hv
  obtain ⟨hd,_,hs⟩ := mem_primes.mp hd
  exact hv.trans (sum_le_sum fun u _ => f₀.contributes u hz p₀.degree ⟨hd,hs⟩ (by omega) hm a r)

/-- 方向分母类中的每个素数都给出相同的全部矩形。 -/
theorem subclass (u : Pairs q) (hi : f₀.modAll.Monic) (hz : monicAt c Z) (hs : s+𝓹*c=N)
    (hb : monicAt s B) (hl : l+f₀.modAll.natDegree+3*f₀.modAll.natDegree=s)
    (hd : D ∈ primeDirections f₀.modAll B l) :
    cell (f₀.duo u) Z (B+f₀.modAll*D) = cell (f₀.duo u) Z B := by
  have hh := (param (P:=B+f₀.modAll*D) hb hi hl).mpr ⟨D,(mem_filter.mp hd).1,rfl⟩
  obtain ⟨hx,he⟩ := mem_box.mp hh
  exact (f₀.duo u).cell_same hi hz hs hx hb (by omega) he

/-- 固定安全方向类后，以素数方向为参数平均前一估计。 -/
theorem all_hits (p₀ : Sample N s c T a r U H₀ k)
    (hk : 0 < k) (hq : 4*k ≤ q) (hf : monicAt (N+1) F)
    (hi : I.Monic) (hI : f₀.modAll=I^𝓹)
    (hr : 1+𝓹*T+f₀.modAll.natDegree ≤ U)
    (he : 1+f₀.modAll.natDegree ≤ 𝓹*c) (hm : m+f₀.modAll.natDegree=N)
    (ha : 3*a ≤ m) (hz : monicAt c Z)
    (hb : monicAt s B) (hl : l+f₀.modAll.natDegree+3*f₀.modAll.natDegree=s) :
    ((primeDirections f₀.modAll B l).card:ℝ)*(𝓺:ℝ)^m ≤
      ∑ u : Pairs q, ∑ P ∈ cell (f₀.duo u) Z B, hits F f₀.modAll B P l a r U := by
  have hfix : f₀.modAll.Monic := hI.symm ▸ hi.pow _
  have hsum (D : Poly) (hd : D ∈ primeDirections f₀.modAll B l) :
      (𝓺:ℝ)^m ≤ ∑ u : Pairs q, ∑ P ∈ cell (f₀.duo u) Z B, flag F (B+f₀.modAll*D) P a r U := by
    have hdeg := primeDirections_degree hfix.ne_zero hb (by omega) hd
    have hv := mem_primes.mpr ⟨hdeg.1,(mem_filter.mp hd).2,hdeg.2⟩
    refine (f₀.simultaneous p₀ hk hq hf hi hI hr he hm ha hz hv).trans_eq ?_
    exact sum_congr rfl fun u _ => by rw [f₀.subclass u hfix hz p₀.degree hb hl hd]
  have hh := sum_le_sum hsum
  rw [sum_const,nsmul_eq_mul,sum_comm] at hh
  refine hh.trans_eq (sum_congr rfl fun u _ => ?_)
  unfold hits
  rw [sum_comm]

end Family

end

end OddGoldbach.Pattern.Unmarked

end PatternOriginJoint

end

section

/-!
Adapted for arbitrary finite fields of odd order from
Conjectures.Goldbach.FfsumMass.PatternOriginJourney in CGandGameEngineLearner/goldbach-proofs,
commit 275fa8c, under the Apache License, Version 2.0.
The analytic argument follows Sihan Chen,
Critical polynomials and factorization patterns,
https://hexagonmath.org/2612.01695v1, CC BY 4.0.
-/

open OddCarrier
variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]


section PatternOriginTune

/-!
# 空标记证明的统一数值参数

设原次数为 N+1，粗糙阈值为 t。固定平移族的边际代价 v 以及容许的
相对误差以后，可令所有首尾标签的尺寸常数 T 任意大，再选择原次数。
以下约束同时支配整个有限迭代中每一层的筛、素数方向与轨道投影。
-/

open Polynomial hiding wronskian
open Finset Filter UniqueFactorizationMonoid
open scoped Classical

namespace OddGoldbach.Pattern.Unmarked

open Critical

noncomputable section

variable {A B C D E F G H I J K L M P Q R S W Y Z x y z : Poly}
  {a b c d e f h i j k l m n r s t u v N U T q : ℕ}
  {ε δ : ℝ}

/-- 一次选取，供每个首尾细分层共用的数值参数。 -/
structure Tune (N t T v : ℕ) (δ : ℝ) where
  s : ℕ
  c : ℕ
  a : ℕ
  r : ℕ
  U : ℕ
  H₀ : ℕ
  k : ℕ
  b : ℕ
  sample : Sample N s c T a r U H₀ v
  control : SiftControl t k b δ
  bound : 10*(𝓹*T)+𝓹+10 ≤ N
  rough : T ≤ t
  short : 8*t+10*(𝓹*T)+𝓹+10 ≤ s
  orbit : t+6*T+10 ≤ c
  head : 1+𝓹*T+T+OddGoldbach.budget t k ≤ U
  smooth : 0 < a
  line : 3*a+OddGoldbach.budget t k+4*T ≤ c
  decay : b*2^(r+r+2) ≤ U
  supply : ∀ {I B : Poly}, I.Monic → monicAt s B → IsCoprime I B →
    I.natDegree ≤ T → OriginDensity I B (s-4*I.natDegree)

end

end OddGoldbach.Pattern.Unmarked

end PatternOriginTune

section PatternOriginTransfer

/-!
# 将单窗口改进传回首尾矩形

将更细标签的界用于方向投影得到的非负权重，再把局部改进合并。
这里把收益写成未筛选矩形上的一个函数和，因此在最后一次双重计数前
不需要比较不同矩形内的有效点密度。
-/

open Polynomial hiding wronskian
open Finset Filter UniqueFactorizationMonoid
open scoped Classical

namespace OddGoldbach.Pattern.Unmarked

open Critical

noncomputable section

variable {A B C D E F G H I J K L M P Q R S W Y Z x y z : Poly}
  {a b c d e f h i j k l m n r s t u v N U T q : ℕ}
  {ε δ : ℝ}

variable {β : ℝ} {S : Finset Poly}

/-- 用矩形点上的函数记录从带符号和中扣除的收益。 -/
def Gain (F : Poly) (t : ℕ) (S : Finset Poly) (β : ℝ) (g : Poly → ℝ) : Prop :=
  |totalSign F t S| + ∑ P ∈ S, g P ≤ β * (kept F t S).card

/-- 同一粗类中固定一个已实现的细标签，给出完整的细矩形。 -/
theorem rect_fiber (hi : I ∣ J) (hj : h ≤ j) (hn : j ≤ N)
    (hp : P ∈ rect N I h A) :
    (rect N I h A).filter (fun x => digits J j x = digits J j P) = rect N J j P := by
  ext x
  rw [mem_filter]
  exact ⟨fun hx => mem_box.mpr ⟨(mem_box.mp hx.1).1,hx.2⟩,
    fun hx => ⟨refine_rect hi hj hn hp hx,(mem_box.mp hx).2⟩⟩

/-- 带收益的估计可以由任意一致的细标签分割后再相加。 -/
theorem merge {g : Poly → ℝ} (hi : I ∣ J) (hj : h ≤ j) (hn : j ≤ N)
    (hg : ∀ P ∈ rect N I h A, Gain F t (rect N J j P) β g) :
    Gain F t (rect N I h A) β g := by
  let S := rect N I h A
  have hw : ∀ P ∈ S, digits J j P ∈ S.image (digits J j) := fun _ hp => mem_image_of_mem _ hp
  have hh (T : Finset Poly) : Gain F t T β g ↔
      |∑ P ∈ T, if rough t P ∧ rough t (F-P) then duoSign F P else 0| +
      ∑ P ∈ T, g P ≤ β * ∑ P ∈ T, (if rough t P ∧ rough t (F-P) then 1 else (0:ℝ)) := by
    rw [Gain,totalSign,kept,sum_filter,sum_boole]
  rw [hh,← sum_fiberwise_of_maps_to hw,← sum_fiberwise_of_maps_to hw g,
    ← sum_fiberwise_of_maps_to hw (fun P => if rough t P ∧ rough t (F-P) then (1:ℝ) else 0)]
  refine (add_le_add (abs_sum_le_sum_abs _ _) le_rfl).trans ?_
  rw [← sum_add_distrib,mul_sum]
  refine sum_le_sum fun u hu => ?_
  obtain ⟨P,hP,rfl⟩ := mem_image.mp hu
  unfold S at *
  rw [rect_fiber hi hj hn hP]
  exact (hh _).mp (hg P hP)

/-- 已知更细标签的归纳结论，允许乘上该标签决定的任意非负权重。 -/
theorem BoxBound.weight (hc : BoxBound F N t J j β) (hi : I ∣ J) (hj : h ≤ j) (hn : j ≤ N)
    (p : Poly → ℝ) (hp : ∀ P, 0 ≤ p P)
    (he : ∀ x ∈ rect N I h A, ∀ y ∈ rect N I h A, digits J j x = digits J j y → p x = p y) :
    |∑ x ∈ kept F t (rect N I h A), p x*duoSign F x| ≤ β * ∑ x ∈ kept F t (rect N I h A), p x := by
  refine by_class (digits J j) ?_ (fun x _ => hp x) (fun x hx y hy =>
    he x (mem_filter.mp hx).1 y (mem_filter.mp hy).1)
  intro u hu
  obtain ⟨P,hP,rfl⟩ := mem_image.mp hu
  have hx := (mem_filter.mp hP).1
  rw [kept,filter_comm,rect_fiber hi hj hn hx]
  exact hc P (mem_box.mp hx).1

/-- 消去公共低位因子后，更细的高低位条件正是投影平移子群。 -/
theorem along (hi : I.Monic) (hn : n+I.natDegree+j=N)
    (hx : monicAt N (A+I*x)) (hy : monicAt N (A+I*y))
    (hd : digits (I*J) j (A+I*x) = digits (I*J) j (A+I*y)) :
    x-y ∈ shifts J n := by
  obtain ⟨hd,he⟩ := (digits_eq hx hy (by omega)).mp hd
  rw [show A+I*x-(A+I*y)=I*(x-y) by ring] at hd he
  rw [small_mul_iff hi.ne_zero (by omega),show N-j-I.natDegree=n by omega] at he
  exact mem_filter.mpr ⟨mem_vectors.mpr he,(mul_dvd_mul_iff_left hi.ne_zero).mp hd⟩

/-- 把投影中的自由变量权重拉回首一多项式上的权重。 -/
theorem BoxBound.lift (hc : BoxBound F N t (I*J) j β)
    (ha : monicAt N A) (hi : I.Monic) (hm : m+I.natDegree+h=N)
    (hj : h ≤ j) (hn : n+I.natDegree+j=N)
    (p : Poly → ℝ) (hp : ∀ x, 0 ≤ p x)
    (he : ∀ x y : Poly, x-y ∈ shifts J n → p x = p y) :
    |∑ x ∈ sifted m t F A I, p x*duoSign F (A+I*x)| ≤ β * ∑ x ∈ sifted m t F A I, p x := by
  have hh := hc.weight (A:=A) (dvd_mul_right I J) hj (by omega)
    (fun P => p ((P-A)/I)) (fun P => hp _) (by
      intro P hP Q hQ hd
      obtain ⟨x,hx,rfl⟩ := (param ha hi hm).mp hP
      obtain ⟨y,hy,rfl⟩ := (param ha hi hm).mp hQ
      rw [add_sub_cancel_left,add_sub_cancel_left,mul_div_cancel_left₀ _ hi.ne_zero,
        mul_div_cancel_left₀ _ hi.ne_zero]
      exact he x y (along hi hn (mem_box.mp hP).1 (mem_box.mp hQ).1 hd))
  rw [kept_sum ha hi hm,kept_sum ha hi hm] at hh
  simpa only [add_sub_cancel_left,mul_div_cancel_left₀ _ hi.ne_zero] using hh

/-- 在原变量中记录每个点的平均收益。 -/
def credit (F I B : Poly) (l a r U t : ℕ) (β : ℝ) (P : Poly) : ℝ :=
  (β*offMass t F I/2) * (hits F I B P l a r U / (primeDirections I B l).card)

/-- 单窗口改进转为矩形上的收益。 -/
theorem Stage.gain (u₀ : Stage F I B N t s m c l a r U k b j n δ)
    (ha : monicAt N A) (hs : Safe F I A) (hb : 0 ≤ β) (hb' : β ≤ 1)
    (hm : m+I.natDegree+h=N) (he : h ≤ e) (hn : n+I.natDegree+e=N)
    (hc : BoxBound F N t (I*advance I j) e β) :
    Gain F t (rect N I h A) (β+10*δ) (credit F I B l a r U t β) := by
  rw [Gain,totalSign,kept_sum ha u₀.fixed hm,param_sum ha u₀.fixed hm,kept_card ha u₀.fixed hm]
  simp only [credit,← mul_sum,← sum_div]
  exact u₀.improve ha hs hb hb' (hc.lift ha u₀.fixed hm he hn)

end

end OddGoldbach.Pattern.Unmarked

end PatternOriginTransfer

section PatternOriginStage

/-!
# 给定参数下的单步细分

方向和切分点各自固定模 I 的低位，以及三倍模数次数个高位。
更细类对应的低位模数乘以投影步长，顶部新增的深度由低秩截断决定。
不安全的方向直接应用更细类的归纳假设，其余方向另外获得有效点收益。
-/

open Polynomial hiding wronskian
open Finset Filter UniqueFactorizationMonoid
open scoped Classical

namespace OddGoldbach.Pattern.Unmarked

open Critical

noncomputable section

variable {A B C D E F G H I J K L M P Q R S W Y Z x y z : Poly}
  {a b c d e f h i j k l m n r s t u v N U T q : ℕ}
  {ε δ : ℝ}

variable {β : ℝ}

/-- 切分点投影后的低位模数。 -/
def newMod (I : Poly) (j : ℕ) : Poly := I*advance I j

/-- 顶部使平移总长度恰为低秩分离估计的上限。 -/
def newTop (I : Poly) (j : ℕ) : ℕ := 4*(𝓹*I.natDegree)+𝓹*(j+1)

/-- 由细矩形归纳假设得到粗矩形的普通估计。 -/
theorem BoxBound.coarsen (hb : BoxBound F N t J j β)
    (hi : I ∣ J) (hh : h ≤ j) (hn : j ≤ N) : BoxBound F N t I h β := by
  intro A _
  have hw := hb.weight (A:=A) hi hh hn (fun _ => 1) (by simp) (by intros; rfl)
  simpa only [totalSign,one_mul,sum_const,nsmul_eq_mul,mul_one] using hw

namespace Tune

variable (p : Tune N t T v δ)

/-- 每个方向的自由位数。 -/
def length (I : Poly) : ℕ := p.s-4*I.natDegree

/-- 单方向有效点的收益。 -/
def reward (F I B : Poly) (β : ℝ) : Poly → ℝ :=
  credit F I B (p.length I) p.a p.r p.U t β

/-- 参数不等式保证每一个安全方向都能使用一轮投影。 -/
theorem stage (hf : monicAt (N+1) F) (hi : I.Monic) (hi' : Includes I 1)
    (ht : I.natDegree ≤ T) (hj : j ≤ T) (hJ : ((fixedMod j)^𝓹).natDegree ≤ T)
    (hδ : OriginTail δ j) (hb : monicAt p.s B) (hs : IsCoprime I B) :
    Stage F I B N t p.s (N-4*I.natDegree) (p.c-4*I.natDegree) (p.length I)
      p.a p.r p.U p.k p.b j (N-I.natDegree-newTop I j) δ := by
  have h₁ := p.sample.degree
  have h₂ := p.head
  have h₃ := p.short
  have h₄ := p.orbit
  have h₅ := p.line
  have hpu := Nat.mul_le_mul_left 𝓹 ht
  have hpj := Nat.mul_le_mul_left 𝓹 hj
  have hpt := Cost.scaled T
  have hpi := Cost.scaled I.natDegree
  have hhj : 𝓹*(j+1)=𝓹*j+𝓹 := by rw [mul_add,mul_one]
  have hpc : 4*(𝓹*I.natDegree) ≤ 𝓹*p.c := by
    rw [mul_left_comm 4]
    exact Nat.mul_le_mul_left _ (by omega)
  have hp' := congrArg (· * I.natDegree) char_pred
  rw [add_mul,one_mul] at hp'
  have hp'' : 𝓹*(p.c-4*I.natDegree)=𝓹*p.c-4*(𝓹*I.natDegree) := by
    rw [Nat.mul_sub,mul_left_comm 𝓹 4]
  refine ⟨p.control,hf,hb,hi,hi',p.supply hi hb hs ht,?_,?_,?_,?_,p.smooth,
    ?_,p.decay,hδ,?_,?_,?_,?_,?_⟩ <;> (try simp only [newTop,length]) <;> omega

/-- 固定安全方向时，在该对平移对应的矩形上取得正收益。 -/
theorem benefit (w : PairData M I F R A E h N)
    (hf : monicAt (N+1) F) (hi : I.Monic) (hi' : Includes I 1)
    (ht : I.natDegree ≤ T) (hj : j ≤ T) (hJ : ((fixedMod j)^𝓹).natDegree ≤ T)
    (hδ : OriginTail δ j) (hb : monicAt p.s B) (hs : IsCoprime I B)
    (h0 : Safe F I (center w.C Z B)) (hβ : 0 ≤ β) (hβ' : β ≤ 1)
    (hc : BoxBound F N t (newMod I j) (newTop I j) β) :
    Gain F t (cell w Z B) (β+10*δ) (p.reward F I B β) := by
  have h₁ := p.sample.degree
  have h₂ := p.short
  have h₃ := p.orbit
  have h₄ := w.length
  have hpu := Nat.mul_le_mul_left 𝓹 ht
  have hpj := Nat.mul_le_mul_left 𝓹 hj
  have hpt := Cost.scaled T
  have hpi := Cost.scaled I.natDegree
  have hhj : 𝓹*(j+1)=𝓹*j+𝓹 := by rw [mul_add,mul_one]
  have hstage := p.stage hf hi hi' ht hj hJ hδ hb hs
  apply merge w.divides (show 𝓹*w.d.natDegree ≤ 3*I.natDegree by omega) (by omega)
  intro P hp
  refine hstage.gain (mem_box.mp hp).1 (w.safe_cell h0 hp) hβ hβ'
    (by omega) ?_ ?_ hc <;> unfold newTop <;> omega

/-- 不安全方向在这一轮不产生收益。 -/
theorem fallback (w : PairData M I F R A E h N)
    (ht : I.natDegree ≤ T) (hj : j ≤ T) (hz : monicAt p.c Z) (hb : monicAt p.s B)
    (hc : BoxBound F N t (newMod I j) (newTop I j) β) :
    Gain F t (cell w Z B) (β+10*δ) (fun _ => 0) := by
  have hs := p.sample.degree
  have h₁ := p.short
  have h₂ := p.orbit
  have h₃ := w.length
  have hpu := Nat.mul_le_mul_left 𝓹 ht
  have hpj := Nat.mul_le_mul_left 𝓹 hj
  have hpt := Cost.scaled T
  have hpi := Cost.scaled I.natDegree
  have hhj : 𝓹*(j+1)=𝓹*j+𝓹 := by rw [mul_add,mul_one]
  have hh := hc.coarsen (w.divides.trans (dvd_mul_right I (advance I j)))
    (show 𝓹*w.d.natDegree ≤ newTop I j by unfold newTop; omega)
    (by unfold newTop; omega)
  rw [Gain,sum_const_zero,add_zero]
  exact (hh _ (w.center_monic hz hs hb)).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by
      have := p.control.positive; positivity)) (Nat.cast_nonneg _))

end Tune

end

end OddGoldbach.Pattern.Unmarked

end PatternOriginStage

end

section

/-!
Adapted for arbitrary finite fields of odd order from
Conjectures.Goldbach.FfsumMass.PatternOriginJourney in CGandGameEngineLearner/goldbach-proofs,
commit 275fa8c, under the Apache License, Version 2.0.
The analytic argument follows Sihan Chen,
Critical polynomials and factorization patterns,
https://hexagonmath.org/2612.01695v1, CC BY 4.0.
-/

open OddCarrier
variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]


section CriticalCellDigits

/-!
# 方向标签和短端标签的对应

中心的常数项 C 在低位模 M 上与 F 相同，且不影响短端顶部的 h 位。
在更细的矩形上先减掉 C，再通过乘以 Z³ 的逆向变换恢复方向标签。
-/

open Polynomial hiding wronskian
open Finset
open scoped Classical

namespace OddGoldbach.Pattern.Unmarked

noncomputable section

variable {M I A B E F R D Z P : Poly} {N h c s : ℕ}

namespace PairData

variable (p : PairData M I F R B E h N)

/-- 从短端减去低位平移后次数与首一性不变。 -/
theorem remove_low (hp : monicAt N P) : monicAt N (P-p.C) := by
  have hlt : p.C.degree < P.degree := (mem_vectors.mp p.low).trans_le
    (by rw [monicAt_degree hp]; exact_mod_cast Nat.sub_le N h)
  rw [sub_eq_add_neg]
  exact monicAt_add hp (by rw [degree_neg,← monicAt_degree hp]; exact hlt)

/-- 方向的初始标签恰好使中心落在指定的粗矩形中。 -/
theorem pool_iff (_ha : monicAt N A) (hz : monicAt c Z) (hs : s+𝓹*c=N)
    (hu : I ∣ Z-1) (hl : h ≤ N) (hd : monicAt s D) :
    D ∈ pool s M h F A Z ↔ center p.C Z D ∈ rect N M h A := by
  have hc := p.center_monic hz hs hd
  have htop : high h (center p.C Z D) = high h D * high h (Z^𝓹) := by
    rw [← high_mul _ hd.1 (hz.1.pow _),high_eq hc (product_degree hz hs hd) hl,
      center,add_sub_cancel_right]
    exact p.low
  have he : AdjoinRoot.mk M (center p.C Z D) = AdjoinRoot.mk M F + AdjoinRoot.mk M D := by
    have ht := AdjoinRoot.mk_eq_mk.mpr (p.original.trans hu)
    rw [center,map_add,map_mul,map_pow,ht,map_one,one_pow,mul_one,
      AdjoinRoot.mk_eq_mk.mpr p.residue]
  rw [pool,rect,mem_box,mem_box,and_iff_right hd,and_iff_right hc,
    digits,digits,digits,Prod.mk.injEq,Prod.mk.injEq,htop,he,map_sub,eq_div_iff_mul_eq']
  exact and_congr_left' (by rw [eq_sub_iff_add_eq,add_comm])

/-- 细标签变换。方向与短端所需的矩形长度相差恰好三倍 c。 -/
theorem cell_iff (hp : monicAt N P) (hz : monicAt c Z) (hs : s+𝓹*c=N)
    (hu : I ∣ Z-1) (hl : I.natDegree ≤ s) (hd : monicAt s D) :
    P ∈ cell p Z D ↔ D ∈ box s (AdjoinRoot.mk p.J (P-p.C),
      high (𝓹*p.d.natDegree) (P-p.C) / high (𝓹*p.d.natDegree) (Z^𝓹)) := by
  have ht := p.length
  have hj : 𝓹*p.d.natDegree ≤ N := by omega
  have hc := p.center_monic hz hs hd
  have he : digits p.J (𝓹*p.d.natDegree) P =
      digits p.J (𝓹*p.d.natDegree) (center p.C Z D) ↔
      digits p.J (𝓹*p.d.natDegree) (D*Z^𝓹) =
      digits p.J (𝓹*p.d.natDegree) (P-p.C) := by
    rw [eq_comm,digits_eq hc hp hj,digits_eq (product_degree hz hs hd) (p.remove_low hp) hj,
      show center p.C Z D - P = D*Z^𝓹-(P-p.C) by unfold center; ring]
  have hZ := AdjoinRoot.mk_eq_mk.mpr (p.divides.trans hu)
  rw [cell,rect,mem_box,mem_box,and_iff_right hp,and_iff_right hd,he,digits,digits,digits,
    Prod.mk.injEq,Prod.mk.injEq,map_mul,map_pow,hZ,map_one,one_pow,mul_one,
    high_mul _ hd.1 (hz.1.pow _),eq_div_iff_mul_eq']

end PairData

end
end OddGoldbach.Pattern.Unmarked

end CriticalCellDigits

section CriticalCellCover

/-!
# 共同方向池精确覆盖每个粗矩形

固定短端点 P，反推的细方向标签填满一个矩形，
其中所有方向都自动满足原始标签。细方向标签使用的首尾总长度
是 I 的次数，因而每个短端点恰好有相同数目的原像。
-/

open Polynomial hiding wronskian
open Finset
open scoped Classical

namespace OddGoldbach.Pattern.Unmarked

noncomputable section

variable {M I A B E F R D Z P : Poly} {N h c s : ℕ}

namespace PairData

variable (p : PairData M I F R B E h N)

/-- 一个方向产生的细矩形要么完全落在粗矩形内，要么与之不相交。 -/
theorem cell_parent (ha : monicAt N A) (hz : monicAt c Z) (hs : s+𝓹*c=N)
    (hu : I ∣ Z-1) (hl : I.natDegree ≤ s) (hd : monicAt s D) (hp : P ∈ cell p Z D) :
    D ∈ pool s M h F A Z ↔ P ∈ rect N M h A := by
  have ht := p.length
  have hg := p.gap
  have hc := p.center_monic hz hs hd
  obtain ⟨hp',he⟩ := mem_box.mp hp
  have := Cost.scaled p.d.natDegree
  have he' := coarse_eq p.old (show h ≤ 𝓹*p.d.natDegree by omega)
    (by omega : 𝓹*p.d.natDegree ≤ N) hp' hc he
  rw [p.pool_iff ha hz hs hu (by omega) hd,rect,mem_box,mem_box,
    and_iff_right hc,and_iff_right hp',he']

/-- 一个指定点的全部方向，恰是一个首尾标签盒。 -/
theorem cell_fiber (ha : monicAt N A) (hz : monicAt c Z) (hs : s+𝓹*c=N)
    (hu : I ∣ Z-1) (hl : I.natDegree ≤ s) (hp : P ∈ rect N M h A) :
    ((pool s M h F A Z).filter fun D => P ∈ cell p Z D).card = 𝓺^(s-I.natDegree) := by
  let u : BoxData p.J (𝓹*p.d.natDegree) := (AdjoinRoot.mk p.J (P-p.C),
      high (𝓹*p.d.natDegree) (P-p.C) / high (𝓹*p.d.natDegree) (Z^𝓹))
  have he : ((pool s M h F A Z).filter fun D => P ∈ cell p Z D) = box s u := by
    ext D
    rw [mem_filter]
    constructor
    · rintro ⟨hd,hc⟩
      exact (p.cell_iff (mem_box.mp hp).1 hz hs hu hl (mem_box.mp hd).1).mp hc
    · intro hd
      have hd' := (mem_box.mp hd).1
      have hc := (p.cell_iff (mem_box.mp hp).1 hz hs hu hl hd').mpr hd
      exact ⟨(p.cell_parent ha hz hs hu hl hd' hc).mpr hp,hc⟩
  have ht := p.length
  rw [he,box_card p.fixed (by omega),show s-𝓹*p.d.natDegree-p.J.natDegree=s-I.natDegree by omega]

/-- 任意实值权在所有方向上的双重求和，按固定次数精确覆盖粗矩形。 -/
theorem cover (_hm : M.Monic) (_hi : I.Monic) (ha : monicAt N A) (hz : monicAt c Z)
    (hs : s+𝓹*c=N) (hu : I ∣ Z-1) (hl : I.natDegree ≤ s) (w : Poly → ℝ) :
    (∑ D ∈ pool s M h F A Z, ∑ P ∈ cell p Z D, w P) =
      (𝓺:ℝ)^(s-I.natDegree) * ∑ P ∈ rect N M h A, w P := by
  calc
    _ = ∑ D ∈ pool s M h F A Z, ∑ P ∈ rect N M h A, if P ∈ cell p Z D then w P else 0 := by
      refine sum_congr rfl fun D hD => ?_
      rw [← sum_filter]
      have hh : (rect N M h A).filter (fun P => P ∈ cell p Z D) = cell p Z D := by
        ext P
        rw [mem_filter]
        exact and_iff_right_of_imp (fun hp => (p.cell_parent ha hz hs hu hl
          (mem_box.mp hD).1 hp).mp hD)
      rw [hh]
    _ = _ := by
      rw [sum_comm,mul_sum]
      refine sum_congr rfl fun P hp => ?_
      rw [← sum_filter,sum_const,nsmul_eq_mul,p.cell_fiber ha hz hs hu hl hp,
        Nat.cast_pow]

end PairData

end
end OddGoldbach.Pattern.Unmarked

end CriticalCellCover

section CriticalCellForbidden

/-!
# 公共模数上可能失败的方向余数

原模数 M 的素因子在既定短端类中已经安全。对每个新增的素因子，
排除 D 等于零以及每对平移所规定的两个余数即可。
这些余数由一个与素因子无关的多项式集合代表。
-/

open Polynomial hiding wronskian
open Finset
open scoped Classical

namespace OddGoldbach.Pattern.Unmarked

noncomputable section

variable {M I A B E F R D Z P : Poly} {N h k s T : ℕ}

/-- 原始方向类中的低位等式。 -/
theorem pool_low (hd : D ∈ pool s M h F A Z) :
    AdjoinRoot.mk M D = AdjoinRoot.mk M (A-F) :=
  congrArg Prod.fst (mem_box.mp hd).2

/-- 一个平移中心在新模的每个素因子上恰好是加法平移。 -/
theorem center_low {C : Poly} (hp : P ∣ I) (hz : I ∣ Z-1) :
    AdjoinRoot.mk P (center C Z D) = AdjoinRoot.mk P C + AdjoinRoot.mk P D := by
  rw [center,map_add,map_mul,map_pow,AdjoinRoot.mk_eq_mk.mpr (hp.trans hz),
    map_one,one_pow,mul_one]

/-- 在原模上，所有平移中心都和 A 同余。 -/
theorem PairData.old_low (p : PairData M I F R B E h N)
    (hd : D ∈ pool s M h F A Z) (hz : I ∣ Z-1) :
    AdjoinRoot.mk M (center p.C Z D) = AdjoinRoot.mk M A := by
  rw [center_low p.original hz,pool_low hd,AdjoinRoot.mk_eq_mk.mpr p.residue,map_sub,add_sub_cancel]

namespace Family

variable (f : Family M F h k N T)

/-- 用编号对提取每个平移中心的偏置，无序编号用零补齐。 -/
def offsetAt (a : ℕ × ℕ) : Poly :=
  if h₁ : a.1 < a.2 then if h₂ : a.2 < k then (f.pair a.1 a.2 h₁ h₂).C else 0 else 0

/-- 最大只需 1+2k² 个禁值。 -/
def forbidden : Finset Poly :=
  {0} ∪ ((range k ×ˢ range k).image (fun a => -f.offsetAt a) ∪
    (range k ×ˢ range k).image (fun a => F-f.offsetAt a))

/-- 禁值集合的基数上界不依赖目标多项式或模数。 -/
theorem forbidden_card : f.forbidden.card ≤ 1+2*k^2 := by
  unfold forbidden
  refine (card_union_le _ _).trans (Nat.add_le_add (by rw [card_singleton]) ?_)
  refine (card_union_le _ _).trans ((Nat.add_le_add card_image_le card_image_le).trans ?_)
  rw [card_product,card_range,two_mul,sq]

/-- 取出一对合法编号贡献的两个禁值。 -/
theorem forbidden_pair {i l : ℕ} (hi : i < l) (hl : l < k) :
    -(f.pair i l hi hl).C ∈ f.forbidden ∧ F-(f.pair i l hi hl).C ∈ f.forbidden := by
  have hu : (i,l) ∈ range k ×ˢ range k := mem_product.mpr
    ⟨mem_range.mpr (hi.trans hl),mem_range.mpr hl⟩
  have he : f.offsetAt (i,l) = (f.pair i l hi hl).C := by simp [offsetAt,hi,hl]
  exact ⟨mem_union.mpr (Or.inr (mem_union.mpr (Or.inl
    (mem_image.mpr ⟨(i,l),hu,congrArg Neg.neg he⟩)))),
    mem_union.mpr (Or.inr (mem_union.mpr (Or.inr
    (mem_image.mpr ⟨(i,l),hu,congrArg (F-·) he⟩))))⟩

end Family

/-- 在 M 处通过的单位条件只须在新素因子上复查。 -/
theorem check_new (hi : I.Monic) {X : Poly} (hm : IsCoprime M X)
    (hc : ∀ P ∈ factors I, ¬P ∣ M → ¬P ∣ X) : IsCoprime I X := by
  by_contra hn
  obtain ⟨P,hp,hd⟩ := shared_factor hi hn
  have hP := ((mem_factors hi.ne_zero).mp hp).2.1
  exact hc P hp (fun ht => hP.not_isUnit (hm.isUnit_of_dvd' ht hd)) hd

/-- 只要避开全部新增素因子的禁值，即可同时保护所有平移对。 -/
theorem Family.safe_of_pass (f : Family M F h k N T) (hm : M.Monic)
    (hs : Safe F M A) (hz : M*f.L^𝓹 ∣ Z-1) (hd : D ∈ pool s M h F A Z)
    (hu : ∀ P ∈ factors (M*f.L^𝓹), ¬P ∣ M → ∀ W ∈ f.forbidden,
      AdjoinRoot.mk P D ≠ AdjoinRoot.mk P W) : SafePool f Z D := by
  have hi := hm.mul (f.fixed.pow 𝓹)
  have old : IsCoprime M D := by
    have he : M ∣ D-(A-F) := AdjoinRoot.mk_eq_mk.mp (pool_low hd)
    exact (isCoprime_transfer (show IsCoprime (A-F) M by
      simpa only [neg_sub] using hs.2.symm.neg_left) (by simpa only [neg_sub] using dvd_neg.mpr he)).symm
  refine ⟨check_new hi old ?_,?_⟩
  · intro P hp hP hD
    exact hu P hp hP 0 (by simp [Family.forbidden])
      ((AdjoinRoot.mk_eq_zero.mpr hD).trans (map_zero _).symm)
  intro i l hil hl
  let p := f.pair i l hil hl
  have hold := hs.congr (AdjoinRoot.mk_eq_mk.mp (p.old_low hd hz))
  obtain ⟨h₁,h₂⟩ := f.forbidden_pair hil hl
  refine ⟨check_new hi hold.1 ?_,check_new hi hold.2 ?_⟩
  · intro P hp hP hD
    have he := AdjoinRoot.mk_eq_zero.mpr hD
    rw [center_low ((mem_factors hi.ne_zero).mp hp).2.2 hz] at he
    apply hu P hp hP _ h₁
    rw [map_neg,eq_neg_iff_add_eq_zero,add_comm]
    exact he
  · intro P hp hP hD
    have he := AdjoinRoot.mk_eq_zero.mpr hD
    rw [map_sub,center_low ((mem_factors hi.ne_zero).mp hp).2.2 hz,sub_eq_zero] at he
    apply hu P hp hP _ h₂
    rw [map_sub,eq_sub_iff_add_eq,add_comm]
    exact he.symm

end
end OddGoldbach.Pattern.Unmarked

end CriticalCellForbidden

section CriticalCellSafe

/-!
# 同时可用的方向至少占一半

固定原标签及一个新增素因子后，每个禁值只占一个剩余类，
所占比例等于该素因子的范数倒数。把每项乘上 j·qʲ 后，
费用不超过素因子次数。所有不同素因子的次数总和不超过原多项式次数，
故一次并集估计即可同时保护所有平移对。
-/

open Polynomial hiding wronskian
open Finset
open scoped Classical

namespace OddGoldbach.Pattern.Unmarked

open Critical

noncomputable section

variable {M I A F Z P : Poly} {N h k j s T : ℕ}

/-- 一个额外素因子的一个指定余数只占其范数倒数的比例。 -/
theorem pool_single (hm : M.Monic) (hi : I.Monic) (hdiv : M ∣ I)
    (hj : Includes M j) (hl : 2*I.natDegree+h ≤ s)
    (hp : P ∈ factors I) (hn : ¬P ∣ M) (u : BoxData M h) (W : Poly) :
    (partBox P u (AdjoinRoot.mk P W) s).card * (j*𝓺^j) ≤ P.natDegree*(box s u).card := by
  obtain ⟨hm',hir,hd⟩ := (mem_factors hi.ne_zero).mp hp
  have hM := natDegree_le_of_dvd hdiv hi.ne_zero
  have hP := natDegree_le_of_dvd hd hi.ne_zero
  have hd' : j ≤ P.natDegree := le_of_not_gt fun hgt =>
    hn (hj P (mem_primeSet.mpr ⟨hm',hir,hgt.le⟩))
  rw [partBox_card hm' hm (hir.coprime_iff_not_dvd.mpr hn) (by omega),box_card hm (by omega)]
  calc
    _ ≤ 𝓺^(s-h-M.natDegree-P.natDegree)*(P.natDegree*𝓺^P.natDegree) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul hd' (Nat.pow_le_pow_right order_pos hd'))
    _ = _ := by
      rw [mul_left_comm,← pow_add,Nat.sub_add_cancel (by omega : P.natDegree ≤ s-h-M.natDegree)]

/-- 一组禁值的总代价。保留原矩形的精确基数作为因子。 -/
theorem pool_loss (hm : M.Monic) (hi : I.Monic) (hdiv : M ∣ I)
    (hj : Includes M j) (hl : 2*I.natDegree+h ≤ s)
    (u : BoxData M h) (V : Finset Poly) :
    (((factors I).filter fun P => ¬P ∣ M).biUnion fun P =>
      V.biUnion fun W => partBox P u (AdjoinRoot.mk P W) s).card * (j*𝓺^j) ≤
      V.card * I.natDegree * (box s u).card := by
  let S := (factors I).filter fun P => ¬P ∣ M
  let Y := fun P W => partBox P u (AdjoinRoot.mk P W) s
  have hsum : ∑ P ∈ S, P.natDegree ≤ I.natDegree :=
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)).trans
      (support_budget hi.ne_zero)
  calc
    _ ≤ (∑ P ∈ S, ∑ W ∈ V, (Y P W).card) * (j*𝓺^j) := by
      exact Nat.mul_le_mul_right _ (card_biUnion_le.trans (sum_le_sum fun _ _ => card_biUnion_le))
    _ ≤ ∑ P ∈ S, ∑ _W ∈ V, P.natDegree*(box s u).card := by
      rw [sum_mul]
      refine sum_le_sum fun P hp => ?_
      rw [sum_mul]
      exact sum_le_sum fun W _ => pool_single hm hi hdiv hj hl (mem_filter.mp hp).1
        (mem_filter.mp hp).2 u W
    _ = V.card * (∑ P ∈ S, P.natDegree) * (box s u).card := by
      simp only [sum_const,smul_eq_mul,← mul_sum,← sum_mul,mul_assoc]
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hsum)

/-- 只要原矩形包含全部小素因子，至少一半方向在每对平移中心上同时可用。 -/
theorem Family.safe_pool (f : Family M F h k N T) (hm : M.Monic)
    (hj : Includes M j) (hj' : 1 ≤ j)
    (hsize : 4*(1+2*k^2)*(M*f.L^𝓹).natDegree ≤ j*𝓺^j)
    (hl : 2*(M*f.L^𝓹).natDegree+h ≤ s)
    (hs : Safe F M A) (_ha : monicAt N A) (hz : M*f.L^𝓹 ∣ Z-1) :
    (pool s M h F A Z).card ≤ 2*((pool s M h F A Z).filter (SafePool f Z)).card := by
  let I := M*f.L^𝓹
  let S := (factors I).filter fun P => ¬P ∣ M
  let u : BoxData M h := (AdjoinRoot.mk M (A-F), high h A / high h (Z^𝓹))
  let X := pool s M h F A Z
  let B := X.filter fun D => ¬SafePool f Z D
  have hsub : B ⊆ S.biUnion (fun P =>
      f.forbidden.biUnion fun W => partBox P u (AdjoinRoot.mk P W) s) := by
    intro D hD
    obtain ⟨hD,hn⟩ := mem_filter.mp hD
    by_contra h
    apply hn
    refine f.safe_of_pass hm hs hz hD ?_
    intro P hp hP W hw he
    exact h (mem_biUnion.mpr ⟨P,mem_filter.mpr ⟨hp,hP⟩,mem_biUnion.mpr
      ⟨W,hw,mem_filter.mpr ⟨hD,he⟩⟩⟩)
  have hi : I.Monic := hm.mul (f.fixed.pow 𝓹)
  have hbad : B.card*(j*𝓺^j) ≤ f.forbidden.card*I.natDegree*X.card :=
    (Nat.mul_le_mul_right _ (card_le_card hsub)).trans
      (pool_loss hm hi (dvd_mul_right _ _) hj hl u f.forbidden)
  have hhalf : 2*B.card ≤ X.card := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < j*𝓺^j by have := order_pos; positivity)
    rw [mul_assoc]
    refine (Nat.mul_le_mul_left 2 hbad).trans ?_
    rw [← mul_assoc,← mul_assoc,mul_comm X.card]
    have ht : 2*f.forbidden.card ≤ 4*(1+2*k^2) :=
      Nat.mul_le_mul (by decide) f.forbidden_card
    exact Nat.mul_le_mul_right _ ((Nat.mul_le_mul_right _ ht).trans hsize)
  have hpart : (X.filter (SafePool f Z)).card + B.card = X.card :=
    card_filter_add_card_filter_not ..
  change X.card ≤ 2*(X.filter (SafePool f Z)).card
  omega

end
end OddGoldbach.Pattern.Unmarked

end CriticalCellSafe

section PatternOriginRound

/-!
# 一轮细分的方向与收益

在选定粗矩形中取一个中心 A。方向池由该中心决定，但与下标对无关。
辅助素数在每个安全方向类中单独归一化，所以比较时无需控制这些素数
计数之间的商。先对每个方向类的全部下标对估计收益，再求和。
-/

open Polynomial hiding wronskian
open Finset Filter UniqueFactorizationMonoid
open scoped Classical

namespace OddGoldbach.Pattern.Unmarked

open Critical

noncomputable section

variable {A B C D E F G H I J K L M P Q R S W Y Z x y z : Poly}
  {a b c d e f h i j k l m n r s t u v N U T q : ℕ}
  {ε δ : ℝ}

variable {β : ℝ} {p : Tune N t T v δ} {f₀ : Family M F h q N T}

/-- 一轮迭代中共享的几何、代数和数值条件。 -/
structure Round (p : Tune N t T v δ) (f₀ : Family M F h q N T) (Z : Poly) (j d : ℕ) : Prop where
  target : monicAt (N+1) F
  fixed : M.Monic
  small : Includes M d
  positive : 1 ≤ d
  size : 4*(1+2*q^2)*f₀.modAll.natDegree ≤ d*𝓺^d
  bound : f₀.modAll.natDegree+h ≤ T
  cube : ∃ I : Poly, I.Monic ∧ f₀.modAll=I^𝓹
  root : monicAt p.c Z
  unit : f₀.modAll ∣ Z-1
  price : 0 < v
  times : 4*v ≤ q
  rank : j ≤ T
  cutoff : ((fixedMod j)^𝓹).natDegree ≤ T
  tail : OriginTail δ j

/-- 只有安全的方向类使用投影取得的收益。 -/
def creditAt (p : Tune N t T v δ) (f₀ : Family M F h q N T) (Z B : Poly) (β : ℝ) :
    Poly → ℝ := if SafePool f₀ Z B then p.reward F f₀.modAll B β else fun _ => 0

/-- 一方向上汇总各对下标矩形的有效收益。 -/
def profit (p : Tune N t T v δ) (f₀ : Family M F h q N T) (Z B : Poly) (β : ℝ) : ℝ :=
  ∑ u : Pairs q, ∑ P ∈ cell (f₀.duo u) Z B, creditAt p f₀ Z B β P

namespace Round
variable (w : Round p f₀ Z j d)

include w in
/-- 低位模数包含全部一次因子。 -/
theorem included : Includes f₀.modAll 1 := fun P hp =>
  (w.small P (primeSet_mono w.positive hp)).trans (dvd_mul_right _ _)

include w in
/-- 安全与不安全方向的统一估计。 -/
theorem one (u : Pairs q) (hb : monicAt p.s B) (hβ : 0 ≤ β) (hβ' : β ≤ 1)
    (hc : BoxBound F N t (newMod f₀.modAll j) (newTop f₀.modAll j) β) :
    Gain F t (cell (f₀.duo u) Z B) (β+10*δ) (creditAt p f₀ Z B β) := by
  have ht := w.bound
  rw [creditAt]
  split
  next hs =>
    exact p.benefit _ w.target (f₀.monic_mod w.fixed) w.included (by omega)
      w.rank w.cutoff w.tail hb hs.1 (hs.2 _ _ u.2 u.1.2.isLt) hβ hβ' hc
  exact p.fallback _ (by omega) w.rank w.root hb hc

include w in
/-- 安全方向上，平均有效点数至少是一个完整矩形的体积。 -/
theorem marked (hb : monicAt p.s B) :
    ((primeDirections f₀.modAll B (p.length f₀.modAll)).card:ℝ)*(𝓺:ℝ)^(N-f₀.modAll.natDegree) ≤
    ∑ u : Pairs q, ∑ P ∈ cell (f₀.duo u) Z B, hits F f₀.modAll B P
      (p.length f₀.modAll) p.a p.r p.U := by
  have h₁ := w.bound
  have h₂ := p.head
  have h₃ := p.orbit
  have h₄ := p.short
  have h₅ := p.line
  have h₆ := p.sample.degree
  have := Cost.scaled T; have := Cost.scaled p.c
  obtain ⟨I,hi,hI⟩ := w.cube
  exact f₀.all_hits p.sample w.price w.times w.target hi hI (by omega) (by omega)
    (by omega) (by omega) w.root hb (by unfold Tune.length; omega)

include w in
/-- 安全的每个方向类都获得一致的绝对收益。 -/
theorem safe_gain (hb : monicAt p.s B) (hs : SafePool f₀ Z B) (hβ : 0 ≤ β) :
    (β*offMass t F M/2)*(𝓺:ℝ)^(N-f₀.modAll.natDegree) ≤ profit p f₀ Z B β := by
  have h₁ := w.bound
  have hd := p.supply (f₀.monic_mod w.fixed) hb hs.1 (by omega)
  let L : ℝ := (primeDirections f₀.modAll B (p.length f₀.modAll)).card
  have hl : 0 < L := Nat.cast_pos.mpr (card_pos.mpr hd.nonempty)
  have hu : 0 ≤ β*offMass t F f₀.modAll/2 := by
    have := off_pos t F f₀.modAll; positivity
  have hv := off_mono t F (show M ∣ f₀.modAll from dvd_mul_right _ _)
  have hw : β*offMass t F M/2 ≤ β*offMass t F f₀.modAll/2 := by
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hv hβ) (by norm_num)
  refine (mul_le_mul_of_nonneg_right hw (by positivity)).trans ?_
  simp only [profit,creditAt,ite_eq_left hs,Tune.reward,credit,← mul_sum,← sum_div]
  apply mul_le_mul_of_nonneg_left _ hu
  rw [le_div_iff₀ hl,mul_comm]
  exact w.marked hb

include w in
/-- 不安全方向的收益恰好为零。 -/
theorem lower (hb : monicAt p.s B) (hβ : 0 ≤ β) :
    (if SafePool f₀ Z B then (β*offMass t F M/2)*(𝓺:ℝ)^(N-f₀.modAll.natDegree)
      else 0) ≤ profit p f₀ Z B β := by
  split
  next hs => exact w.safe_gain hb hs hβ
  next hs => simp [profit,creditAt,hs]

end Round

end

end OddGoldbach.Pattern.Unmarked

end PatternOriginRound

section PatternOriginJourney

/-!
# 有限长的矩形细分序列

此处只记录每层可选的平移族、统一方向平移和下一层的首尾参数。
记录不含当前矩形的中心，因而一次性适用于同样首尾长度的所有矩形。
-/

open Polynomial hiding wronskian
open Finset Filter UniqueFactorizationMonoid
open scoped Classical

namespace OddGoldbach.Pattern.Unmarked

open Critical

noncomputable section

variable {A B C D E F G H I J K L M P Q R S W Y Z x y z : Poly}
  {a b c d e f h i j k l m n r s t u v N U T q : ℕ}
  {ε δ : ℝ}

variable {β : ℝ} {p : Tune N t T v δ} {f₀ : Family M F h q N T}

/-- 从头部长度 h、低位模数 M 开始，尚可按同一组参数细分 i 次。 -/
def Journey (p : Tune N t T v δ) (F : Poly) (q j d : ℕ) : ℕ → Poly → ℕ → Prop
  | 0, _, _ => True
  | i+1, M, h => ∃ (f₀ : Family M F h q N T) (Z : Poly), Round p f₀ Z j d ∧
      Journey p F q j d i (newMod f₀.modAll j) (newTop f₀.modAll j)

end

end OddGoldbach.Pattern.Unmarked

end PatternOriginJourney

end
