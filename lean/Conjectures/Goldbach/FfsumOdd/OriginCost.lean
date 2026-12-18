import Conjectures.Goldbach.FfsumOdd.Model
import Conjectures.Goldbach.FfsumOdd.PelletWeights
import Conjectures.Goldbach.FfsumOdd.GateRatios
import Conjectures.Goldbach.FfsumOdd.WindowSupply
import Conjectures.Goldbach.FfsumOdd.RegularData
import Conjectures.Goldbach.FfsumOdd.OriginTail
import Conjectures.Goldbach.FfsumOdd.DirectionMean
import Conjectures.Goldbach.FfsumOdd.RowParameters
import Conjectures.Goldbach.FfsumOdd.Inserted
import Conjectures.Goldbach.FfsumOdd.EdgeArcs
import Conjectures.Goldbach.FfsumOdd.RoughTools
import Conjectures.Goldbach.FfsumOdd.FieldAndSieve

section

/-!
Adapted for arbitrary finite fields of odd order from
Conjectures.Goldbach.FfsumMass.FFOriginCost in CGandGameEngineLearner/goldbach-proofs,
commit 275fa8c, under the Apache License, Version 2.0.
The analytic argument follows Sihan Chen,
Critical polynomials and factorization patterns,
https://hexagonmath.org/2612.01695v1, CC BY 4.0.
-/

open OddCarrier
variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]


section PatternOriginCancel

/-!
# 相反平移方向上的消去

短端沿一个特征次幂方向减少时，长端沿同一方向增加。两条佩莱行因此使用
相反的剩余类坐标。第一条行保留一个简单素因子，其余局部因子和第二条
行的局部因子均按短周期分组，最后使用完全和估计。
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

/-- 两条佩莱行可以取不同的原点和步长。 -/
theorem opposite_cancel (h : PelletLine D P H y I n a k)
    (h' : PelletLine D Q K z J n a k) (ha : 0 < a) (hn : 2*a+R.natDegree ≤ n)
    (hr : R ∈ FqtPellet.avoid H D) (hs : ¬R^2 ∣ H) (hl : ¬R ∣ I)
    (hr' : R ∉ FqtPellet.avoid K D) (hb : b * 2^(k+k+2) ≤ R.natDegree) :
    ‖∑ x ∈ vectors n, rowSign D P y I x * rowSign D Q z J x‖ ≤
      (𝓺:ℝ)^n * (3/(𝓺:ℝ)^b) := by
  obtain ⟨hm,hi,_⟩ := avoid_info h.nonzero hr
  let : Fact (Irreducible R) := ⟨hi⟩
  let : Module.Finite (𝓚) (AdjoinRoot R) := hm.finite_adjoinRoot
  let : Finite (AdjoinRoot R) := Module.finite_of_finite (𝓚)
  let : Fintype (AdjoinRoot R) := Fintype.ofFinite _
  let : CharP (AdjoinRoot R) 𝓹 :=
    ((algebraMap (𝓚) (AdjoinRoot R)).charP_iff_charP 𝓹).mp inferInstance
  obtain ⟨w,G,hG,hg⟩ := h.first ha hn hr hs hl
  obtain ⟨V,hV,hv⟩ := h'.other ⟨hm,hi⟩ ha hn hr'
  have hc : ((Fintype.card (AdjoinRoot R)):ℝ) = (𝓺:ℝ)^R.natDegree := by
    rw [← Nat.card_eq_fintype_card,OddGoldbach.Crt.rc hm,Nat.cast_pow]

  have hφ := full_atPrime hm.ne_zero (show R.natDegree ≤ n by omega)
  have hq : ((𝓺:ℝ)^b)^(2^(k+k+2) : ℕ) ≤ Fintype.card (AdjoinRoot R) := by
    rw [hc,← pow_mul]
    exact pow_le_pow_right₀ (order_gt_one_real.le) hb
  have hu := (hG.mul hV).cancel_phase hφ (singleton_nonempty w) 0 (one_le_pow₀ order_gt_one_real.le) hq
  rw [card_singleton,Nat.cast_one,mul_one] at hu
  refine le_trans (le_of_eq (congrArg (fun w : ℂ => ‖w‖) ?_)) hu
  apply sum_congr rfl
  intro x hx
  rw [hg x hx,hv x hx,phase_one 0 x rfl]
  ring

/-- 方向上没有额外乘数时，平滑行缩成原始佩莱行。 -/
theorem plain_line (h : SmoothLine D 1 P H c a k)
    (hz : z ∈ vectors c) (hl : L ≠ 0) (hn : L.natDegree+n ≤ c) :
    PelletLine D P H z L n a k := by
  simpa only [polar,one_pow,mul_one,one_mul] using h.line hz hl hn

/-- 单位乘数时的佩莱支撑恰为临界多项式的素因子集合。 -/
theorem plain_factors (h : SmoothLine D 1 P H c a k) :
    FqtPellet.avoid H D = factors H := by
  simpa only [polar,one_pow,mul_one,one_mul] using h.avoid

end

end OddGoldbach.Pattern.Unmarked

end PatternOriginCancel

section FFMarkedMarginal

namespace OddGoldbach

open Finset Polynomial
open scoped Classical
noncomputable section

namespace Cost
open Critical Windows Filter

variable {B K M G : Poly} {U C A n d a j i y l k m : ℕ}

def largeFactor (U : ℕ) (G : Poly) := ∃ P ∈ factors G, U ≤ P.natDegree

theorem marked_factor (hg : G ≠ 0) (hl : U ≤ l+1) (hi : 0 < i)
    {X : Poly} (hx : X ∈ marked l i G) : largeFactor U G := by
  obtain ⟨_,hd,he,hr⟩ := (mem_marked hg).mp hx
  obtain ⟨P,hp,hi',ht⟩ := exists_monic_irreducible_factor X
    (not_isUnit_of_natDegree_pos X (by omega))
  have h₀ : l < P.natDegree :=
    lt_of_not_ge fun h => hr P (mem_primeSet.mpr ⟨hp,hi',h⟩) ht
  exact ⟨P,(mem_factors hg).mpr ⟨hp,hi',ht.trans hd⟩,hl.trans h₀⟩

theorem restrict_mark {T : Finset Poly} (ht : T ⊆ monics n)
    (hl : U ≤ l+1) (hi : 0 < i) :
    markCount l i T = markCount l i (T.filter (largeFactor U)) := by
  unfold markCount
  symm
  apply sum_subset (filter_subset _ _)
  intro G hg hn
  exact card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun X hx =>
    hn (mem_filter.mpr ⟨hg,marked_factor (mem_monics.mp (ht hg)).1.ne_zero hl hi hx⟩))

theorem marginal_count_marked (hb : B.Monic) (hs : Squarefree B) (hm : M.Monic)
    (hn : 2*B.natDegree+d=n) (hj : j+𝓹*M.natDegree ≤ U)
    (hk : monicAt n K) (hc : cartier (polar B*K) = 0)
    (hU : 𝓹 ≤ U) (hd : 30000*(𝓹*(𝓹*U)) ≤ d)
    (hl₀ : U ≤ l+1)
    (hlevel : ∀ i < U, ∃ t t',
      Level B M (leftExcess d U i) (rightExcess d U i) j m t t' U y k ∧
        cap m t ≤ a ∧ cap m t' ≤ a ∧ l < t ∧ t ≤ n) :
    U*(criticalClass B (M^𝓹) K n (n-j-𝓹*M.natDegree)).card ≤
      markedPrice m*n*(((smoothClass B M K n j a).filter (largeFactor U)).card*2^(n/(l+1))) := by
  let T := smoothClass B M K n j a
  let f (i : ℕ) := B.natDegree+leftExcess d U i
  have hf : Set.InjOn f ↑(range U) := by
    intro i hi i' hi' he
    have hi₁ := mem_range.mp hi
    have hi₂ := mem_range.mp hi'
    have hx := (split_of_index hU hd hj hi₁).2.1
    have hx' := (split_of_index hU hd hj hi₂).2.1
    unfold f at he
    unfold rightExcess at hx hx'
    omega
  have hp (i) (hi : i ∈ range U) :
      (criticalClass B (M^𝓹) K n (n-j-𝓹*M.natDegree)).card ≤
        markedPrice m*n*markCount l (f i) T := by
    obtain ⟨t,t',p,ha,ha',hl,ht⟩ := hlevel i (mem_range.mp hi)
    obtain ⟨h,he,_,_⟩ := split_of_index hU hd hj (mem_range.mp hi)
    have hp := p.mark (by omega : B.natDegree+leftExcess d U i+
      (B.natDegree+rightExcess d U i)=n) hk hc ha ha' hl
    refine le_trans ?_ (Nat.mul_le_mul_right (markCount l (f i) T) (Nat.mul_le_mul_left _ ht))
    have hu := scaled U
    have hp₀ := scaled (𝓹*U)
    rw [full_class_count hb hs hm hn (by omega) hk hc]
    have hh := h.main.2
    refine le_trans (le_of_eq ?_) hp
    exact congrArg (fun e : ℕ => 𝓺^e) (by rw [he] at hh; have := Nat.div_le_self (d-j-𝓹*M.natDegree) 𝓹; omega)
  have h := sum_le_sum hp
  rw [sum_const,card_range,smul_eq_mul,← mul_sum] at h
  have he : ∑ i ∈ range U, markCount l (f i) T =
      ∑ i ∈ range U, markCount l (f i) (T.filter (largeFactor U)) := by
    refine sum_congr rfl fun i hi => restrict_mark (smooth_sub _ _ _ _ _ _) hl₀ ?_
    have hx := (split_of_index hU hd hj (mem_range.mp hi)).2.2.1
    have := char_ge; have := scaled U; have := scaled (𝓹*U); have hpos : 1 ≤ d/𝓹 := char_floor (by rw [mul_one]; omega)
    unfold f
    omega
  rw [he] at h
  exact h.trans (Nat.mul_le_mul_left _ (mark_budget l
    ((filter_subset _ _).trans (smooth_sub _ _ _ _ _ _)) f hf))

theorem marginal_explicit_marked (hc : 0 < C) (hU : 𝓹 ≤ U)
    (hbox : blockSize (arity C) ≤ U) (hq : Bill (arity C) n (4*A) U)
    (h : Scope C A n d j M.natDegree y a U) (hn : 2*B.natDegree+d=n)
    (hb : B.Monic) (hs : Squarefree B) (hm : M.Monic) (hr : rough y B)
    (hk : monicAt n K) (ht : cartier (polar B*K) = 0) :
    U*(criticalClass B (M^𝓹) K n (n-j-𝓹*M.natDegree)).card ≤
      marginalPrice C*n*((smoothClass B M K n j a).filter (largeFactor U)).card := by
  obtain ⟨hd,hmin,hb'⟩ := scale_budgets h.room hbox
  have hpu := scaled U
  have hp := char_ge
  have hf := marginal_count_marked (y := y) (k := 4*A) (m := arity C)
    (l := markSize (arity C) d-1) hb hs hm hn h.head hk ht hU hd (by omega)
    (fun _ hi => find_level hc h.aspect h.smooth hd hU h.cutoff h.head hb hs hm hr hn hmin hb' hq hi)
  have hm' := mult_budget (C := C) (m := arity C) h.aspect (by omega)
  refine hf.trans ((Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right (by decide : 0 < 2) hm'))).trans_eq ?_)
  unfold marginalPrice
  ring

theorem marginal_marked (hc : 0 < C) (hU : Large C A U)
    (h : Scope C A n d j M.natDegree y a U) (hn : 2*B.natDegree+d=n)
    (hb : B.Monic) (hs : Squarefree B) (hm : M.Monic) (hr : rough y B)
    (hk : monicAt n K) (ht : cartier (polar B*K) = 0) :
    U*(criticalClass B (M^𝓹) K n (n-j-𝓹*M.natDegree)).card ≤
      marginalPrice C*n*((smoothClass B M K n j a).filter (largeFactor U)).card :=
  marginal_explicit_marked hc hU.1 hU.2.1 (hU.2.2 _ h.total) h hn hb hs hm hr hk ht

end Cost

end
end OddGoldbach

end FFMarkedMarginal

section FFBoxMarked

namespace OddGoldbach

open Finset Polynomial
open scoped Classical
noncomputable section

open Critical

variable {B M A : Poly} {a j h y d C H U n : ℕ}

def regularMarked (B : Poly) (a U : ℕ) (G : Poly) : Prop :=
  regularSample B a G ∧ Cost.largeFactor U G

theorem affine_marginal_marked (hc : 0 < C) (hU : Cost.Large C H U)
    (h : Cost.Scope C H n d j M.natDegree y a U)
    (hn : 2*B.natDegree+d=n) (hd : 𝓹 ∣ d)
    (hb : B.Monic) (hs : Squarefree B) (hm : M.Monic) (hr : rough y B)
    (ha : monicAt (B.natDegree+d+1) A) :
    U*(vectors (B.natDegree+(d-j-𝓹*M.natDegree)+1)).card ≤
      Cost.marginalPrice C*n*
        ((vectors (B.natDegree+(d-j-𝓹*M.natDegree)+1)).filter fun g =>
          regularMarked B a U (affineCritical B M A g)).card := by
  have hj : j+𝓹*M.natDegree ≤ d :=
    h.head.trans ((Nat.le_mul_of_pos_left _
      (show 0 < Cost.baseLength C by
        unfold Cost.baseLength
        exact Nat.mul_pos (by have := char_pos; positivity) (Cost.block_pos _))).trans h.room)
  have hk : monicAt n (wronskian B A) := hn ▸ diff_monic hb ha hd
  have hK := cartier_wronskian B A
  have H₀ := Cost.marginal_marked hc hU h hn hb hs hm hr hk hK
  let d' := d-j-𝓹*M.natDegree
  have h₀ : (M^𝓹).natDegree+(2*B.natDegree+d') ≤ n := by
    rw [natDegree_pow]
    unfold d'
    omega
  have h₁ := affine_uniform hb hs hm.ne_zero hk h₀ (regularMarked B a U)
  have ht : 2*B.natDegree+d' = n-j-𝓹*M.natDegree := by unfold d'; omega
  rw [ht] at h₁
  have ht' : (vectors (B.natDegree+d'+1)).card =
      (criticalClass B (M^𝓹) (wronskian B A) n (n-j-𝓹*M.natDegree)).card * 𝓺^(d'/𝓹+1) := by
    rw [card_vectors,Cost.full_class_count hb hs hm hn hj hk hK,← pow_add]
    exact congrArg (fun k : ℕ => 𝓺^k) (by have := Nat.div_le_self d' 𝓹; unfold d' at *; omega)
  rw [h₁,ht',← mul_assoc,← mul_assoc]
  have he : ((criticalClass B (M^𝓹) (wronskian B A) n (n-j-𝓹*M.natDegree)).filter
      (regularMarked B a U)) =
        (smoothClass B M (wronskian B A) n j a).filter (Cost.largeFactor U) := by
    ext Y
    simp only [smoothClass,regularMarked,regularSample,mem_filter,and_assoc]
  rw [he]
  exact Nat.mul_le_mul_right _ H₀


theorem box_marginal_marked (hc : 0 < C) (hU : Cost.Large C H U)
    (s : Cost.Scope C H n d j M.natDegree y a U)
    (hn : 2*B.natDegree+d=n) (hd : 𝓹 ∣ d)
    (hb : B.Monic) (hs : Squarefree B) (hm : M.Monic) (hr : rough y B)
    (hh : h = B.natDegree+d+1) (u : BoxData (M^𝓹) j) :
    U*𝓺^(h-j-(M^𝓹).natDegree) ≤ Cost.marginalPrice C*n*
      ((box h u).filter fun Y => regularSample B a (wronskian B Y) ∧
        ∃ P ∈ factors (wronskian B Y), U ≤ P.natDegree).card := by
  have hj : j+(M^𝓹).natDegree ≤ d := by
    rw [natDegree_pow]
    exact s.head.trans ((Nat.le_mul_of_pos_left _
      (show 0 < Cost.baseLength C by
        unfold Cost.baseLength
        exact Nat.mul_pos (by have := char_pos; positivity) (Cost.block_pos _))).trans s.room)
  have hi : j+(M^𝓹).natDegree ≤ h := by omega
  obtain ⟨Y,hY⟩ := card_pos.mp (show 0 < (box h u).card by rw [box_card (hm.pow _) hi]; positivity)
  have hY' := (mem_box.mp hY).1
  rw [hh] at hY'
  have h0 := affine_marginal_marked hc hU s hn hd hb hs hm hr hY'
  have ht : B.natDegree+(d-j-𝓹*M.natDegree)+1 = h-j-(M^𝓹).natDegree := by
    rw [natDegree_pow] at hj ⊢
    omega
  rw [ht,card_vectors] at h0
  refine h0.trans_eq (congrArg (Cost.marginalPrice C*n * ·) ?_)
  refine (box_translate (hm.pow _) hi hY
    (fun X => regularMarked B a U (wronskian B X))).trans ?_
  apply congrArg Finset.card
  ext X
  rw [mem_filter,mem_filter]
  rfl


end
end OddGoldbach

end FFBoxMarked

end

section

/-!
Adapted for arbitrary finite fields of odd order from
Conjectures.Goldbach.FfsumMass.FFOriginCost in CGandGameEngineLearner/goldbach-proofs,
commit 275fa8c, under the Apache License, Version 2.0.
The analytic argument follows Sihan Chen,
Critical polynomials and factorization patterns,
https://hexagonmath.org/2612.01695v1, CC BY 4.0.
-/

open OddCarrier
variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]


section PatternOriginActive

/-!
# 平移不变的有效点

选择条件完全由两个临界多项式决定。一枚仅在第一端出现一次的大素因子
负责产生消去。把原始特征次幂变量限制到任意低次数同余类后，该素因子仍然
不整除步长，因而消去对筛所需的全部同余类一致。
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

/-- 一条临界多项式的平滑、非零、互素与周期预算。 -/
def Regular (D H : Poly) (a k : ℕ) : Prop :=
  H ≠ 0 ∧ regularSample D a H ∧ H.natDegree ≤ k*a

/-- 两条临界多项式的有效性判据。 -/
def Selected (D H K : Poly) (a k U : ℕ) : Prop :=
  Regular D H a k ∧ Regular D K a k ∧
    ∃ R ∈ factors H, ¬R^2 ∣ H ∧ ¬R ∣ K ∧ U ≤ R.natDegree

/-- 对一个切分点作选择，不依赖任何素数方向标签。 -/
def Active (F D P : Poly) (a k U : ℕ) : Prop :=
  Selected D (wronskian D P) (wronskian D (F-P)) a k U

/-- 沿特征次幂方向平移不改变选择。 -/
theorem active_move (F D P z : Poly) (a k U : ℕ) :
    Active F D (P+D*z^𝓹) a k U ↔ Active F D P a k U := by
  rw [Active,Active,wronskian_translate,derivative_flat,mul_zero,add_zero,
    show F-(P+D*z^𝓹)=F-P-D*z^𝓹 by ring,wronskian_shift]

/-- 选择的一端给出一条佩莱平滑行。 -/
theorem Regular.line (h : Regular D (wronskian D P) a k) (hd : D.Monic)
    (hs : Squarefree D) (hp : P.Monic) (hc : D.natDegree+𝓹*c ≤ P.natDegree+(𝓹-1)) :
    SmoothLine D 1 P (wronskian D P) c a k := by
  obtain ⟨hn,⟨hu,hg⟩,hb⟩ := h
  exact ⟨hd,monic_one,hp,hs,squarefree_one,isCoprime_one_right,numerator_unit hu,
    isCoprime_one_right,by rw [mul_one],hn,hg,hb,by simpa using hc⟩

/-- 以 I 的特征次幂倍限制方向的双符号函数。 -/
def orbitSign (F P D I z : Poly) : ℝ := duoSign F (P-D*(I*z)^𝓹)

/-- 每个有效点的轨道，在每一个短同余类中都有统一的消去上界。 -/
theorem Active.classes (ha : Active F D P a k U) (hd : D.Monic) (hs : Squarefree D)
    (hp : monicAt N P) (hq : monicAt (N+1) (F-P)) (hc : D.natDegree+𝓹*c ≤ N)
    (hi : I ≠ 0) (hm : I.natDegree+m ≤ c) (ht : I.natDegree+t < U)
    (h₁ : 0 < a) (h₂ : 3*a+t ≤ m) (h₃ : b*2^(k+k+2) ≤ U) :
    ClassBound m t (fun z => (orbitSign F P D I z:ℂ)) (3/(𝓺:ℝ)^b) := by
  obtain ⟨h,h',R,hR,hr,hr',he⟩ := ha
  obtain ⟨hp,hp'⟩ := hp
  obtain ⟨hq,hq'⟩ := hq
  have hu := h.line hd hs hp (show D.natDegree+𝓹*c ≤ P.natDegree+(𝓹-1) by omega)
  have hv := h'.line hd hs hq (show D.natDegree+𝓹*c ≤ (F-P).natDegree+(𝓹-1) by omega)
  intro L hl hL z hz
  have hli := mul_ne_zero hi hl
  have hlen : (I*L).natDegree+(m-L.natDegree) ≤ c := by rw [natDegree_mul hi hl]; omega
  have hz' := vector_raise ((vector_mul hi).mpr hz) (by omega : I.natDegree+L.natDegree ≤ c)
  have hu' := plain_line hu hz' hli hlen
  have hv' := plain_line hv (z:=-(I*z)) (L:=-(I*L))
    (by rw [mem_vectors,degree_neg]; exact mem_vectors.mp hz') (neg_ne_zero.mpr hli)
    (by rw [natDegree_neg]; exact hlen)
  have hpn : ¬R ∣ I*L := fun hdiv => by
    have hdeg := natDegree_le_of_dvd hdiv hli
    rw [natDegree_mul hi hl] at hdeg
    omega
  have hra : R.natDegree ≤ a := by
    obtain ⟨hm,hi,hf⟩ := (mem_factors h.1).mp hR
    exact h.2.1.2 R hm hi hf
  have hx : R ∉ FqtPellet.avoid (wronskian D (F-P)) D := by
    rw [plain_factors hv,mem_factors h'.1]
    exact fun h => hr' h.2.2
  have he' := opposite_cancel hu' hv' h₁ (by omega : 2*a+R.natDegree ≤ m-L.natDegree)
    (by rwa [plain_factors hu]) hr hpn hx (h₃.trans he)
  refine le_trans (le_of_eq (congrArg (fun w : ℂ => ‖w‖) ?_)) he'
  refine sum_congr rfl fun x _ => ?_
  simp only [orbitSign,duoSign,Complex.ofReal_mul,rowSign]
  rw [show I*(z+L*x)=I*z+I*L*x by ring]
  rw [show F-(P-D*(I*z+I*L*x)^𝓹)=(F-P)-D*(-(I*z) + -(I*L)*x)^𝓹 by rw [neg_mul,← neg_add,char_odd.neg_pow]; ring]

end

end OddGoldbach.Pattern.Unmarked

end PatternOriginActive

section PatternOriginLocal

/-!
# 忽略固定模数上的局部筛

已规定两端在 I 上都为单位。故在整除 I 的素数处没有禁值，
在其他素数处则仍须排除零及 F。三元域上特征次幂映射在每个余域上为
双射，所以线性窗口与特征次幂轨道共用同一组局部概率。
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

/-- 两端均为固定模数的单位。 -/
def Safe (F I A : Poly) : Prop := IsCoprime I A ∧ IsCoprime I (F-A)

/-- 固定模数已经纳入所有指定低次数素数。 -/
def Includes (I : Poly) (j : ℕ) : Prop := ∀ P ∈ primeSet j, P ∣ I

/-- 只在固定模数之外保留禁值概率。 -/
def outside (F I P : Poly) : ℝ := if P ∣ I then 0 else badProb F P

/-- 足以进行一次线性或特征次幂轨道筛的条件。 -/
def Local (F I : Poly) (y : ℕ) (f : Poly → Poly) : Prop :=
  ∃ V : OddGoldbach.Tests,
    (∀ P ∈ primeSet y, ∀ x : Poly, AdjoinRoot.mk P x ∈ V P ↔
      P ∣ f x ∨ P ∣ (F-f x)) ∧
    ∀ P ∈ primeSet y, freq P (V P) = outside F I P

/-- 线性窗口中，步长和固定模数只须在筛选范围内有相同的素因子。 -/
theorem local_affine (ha : Safe F I A)
    (hb : ∀ P ∈ primeSet t, P ∣ B ↔ P ∣ I) :
    Local F I t (fun x => A+B*x) := by
  refine ⟨affineTests F A B,?_,?_⟩
  · intro P _ x
    exact not_iff_not.mp ((tests_iff F A B P x).trans not_or.symm)
  intro P hp
  obtain ⟨hm,hi,_⟩ := mem_primeSet.mp hp
  by_cases h : P ∣ I
  · have hx := hi.coprime_iff_not_dvd.mp (ha.1.of_isCoprime_of_dvd_left h)
    have hy := hi.coprime_iff_not_dvd.mp (ha.2.of_isCoprime_of_dvd_left h)
    have he : affineTests F A B P = ∅ := by
      ext z
      simp only [affineTests,Set.mem_preimage,AdjoinRoot.mk_eq_zero.mpr ((hb P hp).mpr h),
        zero_mul,add_zero,Set.mem_insert_iff,Set.mem_singleton_iff,Set.notMem_empty,iff_false]
      exact not_or.mpr ⟨fun he => hy (AdjoinRoot.mk_eq_mk.mp he.symm),
        fun he => hx (AdjoinRoot.mk_eq_zero.mp he)⟩
    simp [he,freq,outside,h]
  · rw [outside,ite_eq_right h]
    exact affineTests_freq _ _ _ _ hi (mt (hb P hp).mp h)

/-- 特征次幂在余域上置换所有元素，任意测试集合的大小都不变。 -/
theorem cube_freq (hp : P.Monic) (hi : Irreducible P) (V : Set (AdjoinRoot P)) :
    freq P ((fun x => x^𝓹) ⁻¹' V) = freq P V := by
  let : Fact (Irreducible P) := ⟨hi⟩
  let : Module.Finite (𝓚) (AdjoinRoot P) := hp.finite_adjoinRoot
  let : Finite (AdjoinRoot P) := Module.finite_of_finite (𝓚)
  let : CharP (AdjoinRoot P) 𝓹 :=
    ((algebraMap (𝓚) (AdjoinRoot P)).charP_iff_charP 𝓹).mp inferInstance
  let e : AdjoinRoot P ≃ AdjoinRoot P :=
    Equiv.ofBijective (fun x => x^𝓹) (Finite.injective_iff_bijective.mp
      (frobenius_inj (AdjoinRoot P) 𝓹))
  change freq P (e ⁻¹' V) = _
  rw [freq,freq,← e.image_symm_eq_preimage,Set.ncard_image_of_injective _ e.symm.injective]

/-- 对局部筛测试的输入先取特征次幂。 -/
theorem Local.cube {f : Poly → Poly} (h : Local F I t f) :
    Local F I t (fun x => f (x^𝓹)) := by
  obtain ⟨V,hv,hf⟩ := h
  refine ⟨fun P => (fun x => x^𝓹) ⁻¹' V P,?_,?_⟩
  · intro P hp x
    change AdjoinRoot.mk P x ^ 𝓹 ∈ V P ↔ _
    rw [← map_pow]
    exact hv P hp (x^𝓹)
  intro P hp
  exact (cube_freq (mem_primeSet.mp hp).1 (mem_primeSet.mp hp).2.1 _).trans (hf P hp)

/-- 选定的素数方向高于筛阈值时，特征次幂平移只在模数内部退化。 -/
theorem local_orbit (ha : Safe F I A) (hd : rough t D) :
    Local F I t (fun x => A-D*(I*x)^𝓹) := by
  have hv (P : Poly) (hp : P ∈ primeSet t) : P ∣ -(D*I^𝓹) ↔ P ∣ I := by
    have h := (mem_primeSet.mp hp).2.1.prime
    rw [dvd_neg,h.dvd_mul,or_iff_right (hd _ hp)]
    exact ⟨fun h' => h.dvd_of_dvd_pow h',fun h' => dvd_pow h' char_pos.ne'⟩
  convert (local_affine ha hv).cube using 1
  funext x
  ring

end

end OddGoldbach.Pattern.Unmarked

end PatternOriginLocal

section PatternOriginOff

/-!
# 轨道筛中的局部乘积

在 I 处已经固定两个单位。剔除这些位置增大了局部乘积，故统一下界仍适用。
一次素数全在 I 中时，只余次数至少二的素数需要逐层筛选。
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

/-- 局部失败概率非负。 -/
theorem outside_nonneg (F I P : Poly) : 0 ≤ outside F I P := by
  unfold outside
  split
  · exact le_rfl
  exact badProb_nonneg _ _

/-- 删除固定素数只会减少失败率。 -/
theorem outside_le (F I P : Poly) : outside F I P ≤ badProb F P := by
  unfold outside
  split
  · exact badProb_nonneg _ _
  exact le_rfl

/-- 乘积中被剔除的位置也可保留，只须把该处的失败概率取为零。 -/
theorem off_eq (t : ℕ) (F I : Poly) :
    offMass t F I = Sieve.model (primeSet t) (outside F I) := by
  rw [offMass,prod_filter,Sieve.model]
  refine prod_congr rfl fun P _ => ?_
  by_cases hp : P ∣ I <;> simp [outside,hp,localWeight,badProb]

/-- 乘积只含正因子。 -/
theorem off_pos (t : ℕ) (F I : Poly) : 0 < offMass t F I := by
  refine prod_pos fun P hp => ?_
  obtain ⟨hm,hi,_⟩ := mem_primeSet.mp (mem_filter.mp hp).1
  exact localWeight_pos F P (prime_deg_pos hm hi)

/-- 增加固定模数的素因子后，筛选通过率不会下降。 -/
theorem off_mono (t : ℕ) (F : Poly) (hi : I ∣ J) :
    offMass t F I ≤ offMass t F J := by
  rw [off_eq,off_eq,Sieve.model,Sieve.model]
  apply Finset.prod_le_prod₀
  · intro P hp
    obtain ⟨hm,hr,_⟩ := mem_primeSet.mp hp
    exact (localWeight_pos F P (prime_deg_pos hm hr)).le.trans
      (sub_le_sub_left (outside_le _ _ _) 1)
  intro P _
  apply sub_le_sub_left
  by_cases h : P ∣ J
  · simpa only [outside,ite_eq_left h] using outside_nonneg F I P
  simp [outside,h,mt (fun hh : P ∣ I => hh.trans hi) h]

/-- 原先未固定任何素数的乘积，是所有完成因子的下界。 -/
theorem avoid_le_off (t : ℕ) (F I : Poly) : OddGoldbach.avoid t F ≤ offMass t F I := by
  rw [off_eq,Sieve.model,OddGoldbach.avoid]
  apply Finset.prod_le_prod₀
  · intro P hp
    obtain ⟨hm,hr,_⟩ := mem_primeSet.mp hp
    exact (localWeight_pos F P (prime_deg_pos hm hr)).le
  exact fun P _ => sub_le_sub_left (outside_le _ _ _) 1

/-- 全部一次位置均为单位，可从筛积中删除。 -/
theorem off_large (ht : 1 ≤ t) (hi : Includes I 1) (F : Poly) :
    Sieve.model (larger t) (outside F I) = offMass t F I := by
  rw [off_eq,Sieve.model,Sieve.model,larger]
  conv_rhs => rw [← union_sdiff_of_subset (tiny_subset ht),prod_union sdiff_disjoint.symm]
  rw [prod_eq_one (s:=primeSet tinyCut) (fun P hp => by simp [outside,hi P (primeSet_mono tiny_le hp)]),one_mul]

/-- 局部事件在一次素数处的频率为零，故恒不发生。 -/
theorem never_fails {V : OddGoldbach.Tests} (ht : 1 ≤ t) (hi : Includes I 1)
    (hf : ∀ P ∈ primeSet t, freq P (V P) = outside F I P)
    (x : Poly) : survives V (primeSet tinyCut) x := by
  intro P hp hx
  obtain ⟨hm,_,_⟩ := mem_primeSet.mp hp
  let : Module.Finite (𝓚) (AdjoinRoot P) := hm.finite_adjoinRoot
  let : Finite (AdjoinRoot P) := Module.finite_of_finite (𝓚)
  have he := hf P (tiny_subset ht hp)
  rw [outside,ite_eq_left (hi P (primeSet_mono tiny_le hp))] at he
  have hh : 0 < freq P (V P) := div_pos (by
    exact_mod_cast (Set.ncard_pos (Set.toFinite _)).mpr ⟨_,hx⟩) (by positivity)
  exact hh.ne he.symm

/-- 通过全部有效测试，恰好等价于两侧都粗糙。 -/
theorem through {V : OddGoldbach.Tests} {f : Poly → Poly} (ht : 1 ≤ t) (hi : Includes I 1)
    (hv : ∀ P ∈ primeSet t, ∀ x : Poly, AdjoinRoot.mk P x ∈ V P ↔
      P ∣ f x ∨ P ∣ (F-f x))
    (hf : ∀ P ∈ primeSet t, freq P (V P) = outside F I P) (x : Poly) :
    survives V (larger t) x ↔ rough t (f x) ∧ rough t (F-f x) := by
  have hall : survives V (larger t) x ↔ survives V (primeSet t) x := by
    conv_rhs => rw [← union_sdiff_of_subset (tiny_subset ht)]
    simp only [survives,forall_mem_union]
    exact (and_iff_right (never_fails ht hi hf x)).symm
  rw [hall]
  constructor
  · intro h
    exact ⟨fun P hp ha => h P hp ((hv P hp x).mpr (.inl ha)),
      fun P hp ha => h P hp ((hv P hp x).mpr (.inr ha))⟩
  rintro ⟨h,h'⟩ P hp hx
  exact ((hv P hp x).mp hx).elim (h P hp) (h' P hp)

end

end OddGoldbach.Pattern.Unmarked

end PatternOriginOff

section PatternOriginScreen

/-!
# 短同余类消去与筛条件的相容性

一组局部失败事件只依赖于这组素数乘积下的剩余类。
先把权重 1+g 的联合矩拆为精确无权项与同余类和，
再用分层筛将短同余类上的统一估计传给完整的双侧筛。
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

open SuperPolyChar2.Part52JointBinBound SuperPolyChar2.Part52DyadicModel

variable {g : Poly → ℝ} {w : Poly → Poly}

set_option maxHeartbeats 800000 in
/-- 固定一组失败事件，在对应同余类中进行带符号求和。 -/
theorem joint_error (V : OddGoldbach.Tests) {T : Finset Poly} (ht : T ⊆ larger t)
    (hd : (∑ P ∈ T, P.natDegree) ≤ r) (hm : r ≤ m)
    (he : 0 ≤ ε) (hg : ClassBound m r (fun x => (g x:ℂ)) ε) :
    |Sieve.joint (vectors m) g (failures V (larger t)) T| ≤ (𝓺:ℝ)^m * ε := by
  have hp := Reciprocal.monic_family (ht.trans sdiff_subset)
  have hq := (Reciprocal.modulus_degree hp).trans_le hd
  have hh := hg.gate (Reciprocal.modulus_monic hp).ne_zero hq hm
    (fun z => T ⊆ failures V (larger t) z) (by
      intro z x
      simp only [Finset.subset_iff,failures,mem_filter]
      apply forall_congr'
      intro P
      refine forall_congr' fun hP => ?_
      have hw : P ∣ Reciprocal.modulus T := dvd_prod_of_mem id hP
      rw [map_add,map_mul,AdjoinRoot.mk_eq_zero.mpr hw,zero_mul,add_zero])
  rw [← sum_filter,← Complex.ofReal_sum,Complex.norm_real,Real.norm_eq_abs] at hh
  rw [Sieve.joint]
  refine (le_of_eq ?_).trans (hh.trans ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_filter_le _ _))
    (by positivity)).trans_eq ?_))
  · congr!
  rw [card_vectors,Nat.cast_pow,← mul_assoc,← pow_add,
    Nat.add_sub_of_le (hq.trans hm)]

/-- 有界符号扰动对联合矩只引入同余类估计的误差。 -/
theorem perturbed (V : OddGoldbach.Tests) (hf : ∀ P ∈ primeSet t, freq P (V P) = outside F I P)
    {T : Finset Poly} (ht : T ⊆ larger t) (hd : (∑ P ∈ T, P.natDegree) ≤ r) (hm : r ≤ m)
    (he : 0 ≤ ε) (hg : ClassBound m r (fun x => (g x:ℂ)) ε) :
    |Sieve.joint (vectors m) (fun z => 1+g z) (failures V (larger t)) T -
      (𝓺:ℝ)^m * ∏ P ∈ T, outside F I P| ≤ (𝓺:ℝ)^m * ε := by
  have hp := Reciprocal.monic_family (ht.trans sdiff_subset)
  have hh := joint_product V ∅ (larger t) T (disjoint_empty_left _) ht m
    (by rw [empty_union]; exact hp) (by simpa only [empty_union] using hd.trans hm)
  have h₀ (x : Poly) : initialWeight V ∅ x = 1 := by simp [initialWeight,survives]
  rw [prod_empty,mul_one,prod_congr rfl fun P hP => hf P (mem_sdiff.mp (ht hP)).1] at hh
  simp only [Sieve.joint,h₀] at hh
  rw [Sieve.joint,sum_add_distrib,hh,add_sub_cancel_left]
  exact joint_error V ht hd hm he hg

/-- 通过两端筛选的窗口参数。 -/
def live (m t : ℕ) (F : Poly) (w : Poly → Poly) : Finset Poly :=
  (vectors m).filter fun x => rough t (w x) ∧ rough t (F-w x)

/-- 所有测试余类引起的总误差系数。 -/
def testCost (t k : ℕ) : ℝ := (1+((t:ℝ)+1)*2) * (𝓺:ℝ)^(OddGoldbach.budget t k + 1)

set_option maxHeartbeats 600000 in
/-- 筛选后的非负扰动和与期望主项的误差。 -/
theorem screen (ht : 1 ≤ t) (hi : Includes I 1) (hw : Local F I t w)
    (hm : OddGoldbach.budget t k ≤ m)
    (he : 0 ≤ ε) (hg : ClassBound m (OddGoldbach.budget t k) (fun x => (g x:ℂ)) ε)
    (h1 : ∀ x, |g x| ≤ 1) :
    |(∑ x ∈ live m t F w, (1+g x)) - (𝓺:ℝ)^m*offMass t F I| ≤
      (𝓺:ℝ)^m*offMass t F I * rate 2 k + testCost t k * ((𝓺:ℝ)^m * ε) := by
  obtain ⟨V,hv,hf⟩ := hw
  have hh := Sieve.approx_sieve (range (t+1)) (bin tinyProduct t)
    (fun _ _ _ _ h => bins_disjoint _ _ h) k (outside F I) (outside_nonneg F I)
    (fun _ _ _ h => (outside_le _ _ _).trans (badProb_half F h)) (by norm_num : (0:ℝ) ≤ 2)
    (fun j _ => (sum_le_sum fun P _ => outside_le F I P).trans (band_prob F t j))
    (vectors m) (fun x => 1+g x) (failures V (larger t))
    (by positivity : (0:ℝ) ≤ (𝓺:ℝ)^m) (fun x _ => by linarith [(abs_le.mp (h1 x)).1])
    (by positivity : (0:ℝ) ≤ (𝓺:ℝ)^m * ε)
  rw [part_all] at hh
  have he' := hh fun D hd hc => perturbed V hf hd
    ((sum_le_sum_of_subset subset_union_right).trans (degree_cost t k D hd hc ht)) hm he hg
  rw [off_large ht hi,card_range,Nat.cast_add,Nat.cast_one] at he'
  have heq : Sieve.total (larger t) (vectors m) (fun x => 1+g x) (failures V (larger t)) =
      ∑ x ∈ live m t F w, (1+g x) := by
    rw [live,sum_filter,Sieve.total]
    refine sum_congr rfl fun x _ => ?_
    simp only [Sieve.clean,← survives_iff,through ht hi hv hf]
    split <;> simp
  rw [heq] at he'
  refine he'.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity)))
  exact_mod_cast Reciprocal.test_number t k ht

end

end OddGoldbach.Pattern.Unmarked

end PatternOriginScreen

section PatternOriginSieve

/-!
# 粗糙窗口的统一上下界

把筛误差写成一次性的参数条件。无需估计任何余类的素数密度，
只在轨道测试允许的长度上做近似筛，便可同时控制无权和与带符号和。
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

open SuperPolyChar2.Part52JointBinBound SuperPolyChar2.Part52DyadicModel

variable {g : Poly → ℝ} {w : Poly → Poly}

/-- 筛的截断深度、同余类消去指数及相对误差。 -/
structure SiftControl (t k b : ℕ) (δ : ℝ) : Prop where
  pos : 1 ≤ t
  small : δ ≤ 1/2
  rate_le : rate 2 k ≤ δ
  tests : testCost t k * (3/(𝓺:ℝ)^b) ≤ δ * ((euler 1)^2/4) / (t:ℝ)^2

namespace SiftControl

variable (p : SiftControl t k b δ)

include p in
/-- 误差参数严格为正。 -/
theorem positive : 0 < δ := (positive_rate k).trans_le p.rate_le

include p in
/-- 除去模数的素因子后，所有余类的误差和仍然足够小。 -/
theorem test_le (F I : Poly) : testCost t k * (3/(𝓺:ℝ)^b) ≤ δ * offMass t F I := by
  have ht : 0 < t := p.pos
  refine p.tests.trans ?_
  rw [div_le_iff₀ (by positivity)]
  calc
    _ ≤ δ * ((t:ℝ)^2 * avoid t F) := mul_le_mul_of_nonneg_left (avoid_floor F p.pos) p.positive.le
    _ ≤ δ * ((t:ℝ)^2 * offMass t F I) := by
      have h := p.positive
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (avoid_le_off t F I)
        (by positivity)) h.le
    _ = _ := by ring

include p in
/-- 期望粗糙点数的相对误差。 -/
theorem approximate (hi : Includes I 1) (hw : Local F I t w) (hm : OddGoldbach.budget t k ≤ m) :
    |((live m t F w).card:ℝ) - (𝓺:ℝ)^m*offMass t F I| ≤ (𝓺:ℝ)^m*offMass t F I*δ := by
  have hh := screen p.pos hi hw hm le_rfl (g:=fun _ => 0)
    (by intro M _ _ z _; simp) (by simp)
  simp only [add_zero,sum_const,nsmul_eq_mul,mul_one,mul_zero] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left p.rate_le
    (mul_nonneg (by positivity) (off_pos t F I).le))

include p in
/-- 任一安全的窗口保留至少一半的期望粗糙点数。 -/
theorem lower (hi : Includes I 1) (hw : Local F I t w) (hm : OddGoldbach.budget t k ≤ m) :
    (𝓺:ℝ)^m*offMass t F I ≤ 2*((live m t F w).card:ℝ) := by
  have h := (abs_le.mp (p.approximate hi hw hm)).1
  have h' := mul_le_mul_of_nonneg_left p.small
    (mul_nonneg (show (0:ℝ) ≤ (𝓺:ℝ)^m by positivity) (off_pos t F I).le)
  linarith

include p in
/-- 粗糙点数也至多为期望的两倍。 -/
theorem upper (hi : Includes I 1) (hw : Local F I t w) (hm : OddGoldbach.budget t k ≤ m) :
    ((live m t F w).card:ℝ) ≤ 2*((𝓺:ℝ)^m*offMass t F I) := by
  have h := (abs_le.mp (p.approximate hi hw hm)).2
  have h' := mul_le_mul_of_nonneg_left (p.small.trans (by norm_num : (1:ℝ)/2 ≤ 1))
    (mul_nonneg (show (0:ℝ) ≤ (𝓺:ℝ)^m by positivity) (off_pos t F I).le)
  linarith

include p in
/-- 从非负扰动和中减去无权项，得到完整的轨道消去。 -/
theorem signed (hi : Includes I 1) (hw : Local F I t w) (hm : OddGoldbach.budget t k ≤ m)
    (hg : ClassBound m (OddGoldbach.budget t k) (fun x => (g x:ℂ)) (3/(𝓺:ℝ)^b))
    (h1 : ∀ x, |g x| ≤ 1) :
    |∑ x ∈ live m t F w, g x| ≤ 3*((𝓺:ℝ)^m*offMass t F I)*δ := by
  have hh := screen p.pos hi hw hm (by positivity) hg h1
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one] at hh
  have h0 := p.approximate hi hw hm
  have h' := mul_le_mul_of_nonneg_left p.rate_le
    (mul_nonneg (show (0:ℝ) ≤ (𝓺:ℝ)^m by positivity) (off_pos t F I).le)
  have h'' := mul_le_mul_of_nonneg_left (p.test_le F I) (show (0:ℝ) ≤ (𝓺:ℝ)^m by positivity)
  rw [abs_le] at hh h0 ⊢
  constructor <;> linarith

end SiftControl

end

end OddGoldbach.Pattern.Unmarked

end PatternOriginSieve

end

section

/-!
Adapted for arbitrary finite fields of odd order from
Conjectures.Goldbach.FfsumMass.FFOriginCost in CGandGameEngineLearner/goldbach-proofs,
commit 275fa8c, under the Apache License, Version 2.0.
The analytic argument follows Sihan Chen,
Critical polynomials and factorization patterns,
https://hexagonmath.org/2612.01695v1, CC BY 4.0.
-/

open OddCarrier
variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]


section PatternOriginOrbit

/-!
# 在有效点上合并特征次幂轨道

把筛后有效点的任意权重沿完整的特征次幂子群平均。每次平移都是窗口
的置换，且选择条件不变，于是可逐轨道调用消去估计而不重复计数。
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

/-- 有效切分点的零一权重。 -/
def flag (F D P : Poly) (a r U : ℕ) : ℝ := if Active F D P a r U then 1 else 0

/-- 选择权重属于单位区间。 -/
theorem flag_range (F D P : Poly) (a r U : ℕ) : 0 ≤ flag F D P a r U ∧
    flag F D P a r U ≤ 1 := by unfold flag; split <;> norm_num

/-- 沿允许的平移，选择权重不变。 -/
theorem flag_move (F D P z : Poly) (a r U : ℕ) :
    flag F D (P+D*z^𝓹) a r U = flag F D P a r U := by
  simp only [flag,active_move]

/-- 同一低位类中两个单位条件相同。 -/
theorem safe_move (F I A x : Poly) : Safe F I (A+I*x) ↔ Safe F I A := by
  rw [Safe,Safe,show F-(A+I*x)=(F-A)-I*x by ring]
  simp only [IsCoprime.add_mul_left_right_iff,IsCoprime.sub_mul_left_right_iff]

/-- 一条满足长度、粗糙与选择预算的特征次幂方向。 -/
structure Orbit (F I A D : Poly) (N t s m c a r U k b : ℕ) (δ : ℝ) : Prop where
  control : SiftControl t k b δ
  target : monicAt (N+1) F
  anchor : monicAt N A
  safe : Safe F I A
  fixed : I.Monic
  includes : Includes I 1
  direction : D ∈ primes s
  large : t < s
  size : I.natDegree+m ≤ N
  step : s+(𝓹-1)*I.natDegree+𝓹*c ≤ m
  single : I.natDegree+OddGoldbach.budget t k < U
  smooth : 0 < a
  line : 3*a+OddGoldbach.budget t k ≤ c
  decay : b*2^(r+r+2) ≤ U

namespace Orbit

variable (o : Orbit F I A D N t s m c a r U k b δ)

include o in
/-- 固定低位类中的点都有预定次数。 -/
theorem degree (hx : x ∈ vectors m) : monicAt N (A+I*x) :=
  monicAt_add o.anchor (mem_vectors.mp (vector_raise ((vector_mul o.fixed.ne_zero).mpr hx) o.size))

include o in
/-- 统计恒等式，等号右侧的外层窗口尚未筛选。 -/
theorem average (w : Poly → ℝ) :
    (𝓺:ℝ)^c * (∑ x ∈ sifted m t F A I, flag F D (A+I*x) a r U * w (A+I*x)) =
      ∑ x ∈ vectors m, flag F D (A+I*x) a r U *
        ∑ z ∈ live c t F (fun z => A+I*x-D*(I*z)^𝓹), w (A+I*x-D*(I*z)^𝓹) := by
  let f (x : Poly) := if rough t (A+I*x) ∧ rough t (F-(A+I*x))
    then flag F D (A+I*x) a r U * w (A+I*x) else 0
  have hd : monicAt s D := ⟨(mem_primes.mp o.direction).1,(mem_primes.mp o.direction).2.2⟩
  rw [sifted,sum_filter]
  change (𝓺:ℝ)^c * (∑ x ∈ vectors m, f x) = _
  rw [show (𝓺:ℝ)^c = ((vectors c).card:ℝ) by rw [card_vectors]; norm_cast,
    ← nsmul_eq_mul,← sum_const]
  calc
    _ = ∑ z ∈ vectors c, ∑ x ∈ vectors m, f (x+ -(D*I^(𝓹-1)*z^𝓹)) := by
      refine sum_congr rfl fun z hz => (sum_shift ?_ f).symm
      rw [mem_vectors,degree_neg]
      exact mem_vectors.mp (Pick.step_mem hd ⟨o.fixed,rfl⟩
        (o.step.trans (Nat.le_add_right _ _)) hz)
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun x _ => ?_
      rw [live,sum_filter,mul_sum]
      refine sum_congr rfl fun z _ => ?_
      have h0 : flag F D (A+I*x-D*(I*z)^𝓹) a r U = flag F D (A+I*x) a r U := by
        rw [show A+I*x-D*(I*z)^𝓹=A+I*x+D*(-(I*z))^𝓹 by rw [char_odd.neg_pow]; ring,flag_move]
      simp only [f,show A+I*(x+ -(D*I^(𝓹-1)*z^𝓹))=A+I*x-D*(I*z)^𝓹 by rw [mul_pow,← pow_pred I]; ring,h0,mul_ite,mul_zero]

include o in
/-- 无权平均保留至少一半预期的有效点。 -/
theorem selected_lower :
    offMass t F I * (∑ x ∈ vectors m, flag F D (A+I*x) a r U) ≤
      2 * (∑ x ∈ sifted m t F A I, flag F D (A+I*x) a r U) := by
  have hh := o.average (fun _ => 1)
  simp only [mul_one,sum_const,nsmul_eq_mul] at hh
  apply le_of_mul_le_mul_left _ (show 0 < (𝓺:ℝ)^c by positivity)
  rw [mul_left_comm ((𝓺:ℝ)^c) 2,hh,← mul_assoc,mul_sum,mul_sum]
  refine sum_le_sum fun x _ => ?_
  have hx := o.control.lower o.includes
    (local_orbit ((safe_move F I A x).mpr o.safe) (Pick.prime_rough o.direction o.large))
    (show OddGoldbach.budget t k ≤ c by have := o.line; omega)
  rw [mul_left_comm 2,mul_comm _ (flag _ _ _ _ _ _)]
  exact mul_le_mul_of_nonneg_left hx (flag_range _ _ _ _ _ _).1

include o in
/-- 有效点上的带符号粗糙和极小。 -/
theorem selected_signed :
    |∑ x ∈ sifted m t F A I, flag F D (A+I*x) a r U * duoSign F (A+I*x)| ≤
      3*((𝓺:ℝ)^m*offMass t F I)*δ := by
  apply le_of_mul_le_mul_left _ (show 0 < (𝓺:ℝ)^c by positivity)
  rw [← abs_of_pos (show (0:ℝ) < (𝓺:ℝ)^c by positivity),← abs_mul,o.average (duoSign F),
    abs_of_pos (show (0:ℝ) < (𝓺:ℝ)^c by positivity)]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  let bound := 3*((𝓺:ℝ)^c*offMass t F I)*δ
  calc
    _ ≤ ∑ _x ∈ vectors m, bound := by
      refine sum_le_sum fun x hx => ?_
      unfold flag
      split
      next ha =>
        rw [one_mul]
        obtain ⟨hd,he,hdeg⟩ := mem_primes.mp o.direction
        have hp := o.degree hx
        have hq := other_degree (Nat.succ_pos _) o.target hp
        have hclass := ha.classes hd he.squarefree hp hq
          (show D.natDegree+𝓹*(I.natDegree+c) ≤ N by
            rw [mul_add];have hh := congrArg (· * I.natDegree) char_pred
            rw [add_mul,one_mul] at hh
            have := o.size; have := o.step; omega)
          o.fixed.ne_zero (le_refl (I.natDegree+c)) o.single o.smooth o.line o.decay
        exact o.control.signed o.includes
          (local_orbit ((safe_move F I A x).mpr o.safe) (Pick.prime_rough o.direction o.large))
          (by have := o.line; omega) hclass (fun _ => duoSign_le _ _)
      rw [zero_mul,abs_zero]
      have := o.control.positive
      have := off_pos t F I
      unfold bound
      positivity
    _ = _ := by
      rw [sum_const,nsmul_eq_mul,card_vectors,Nat.cast_pow]
      unfold bound
      ring

end Orbit

end

end OddGoldbach.Pattern.Unmarked

end PatternOriginOrbit

section PatternOriginProjection

/-!
# 投影后的正权传递

把选择权重投影到更细的首尾类上。投影的余权仍非负，可以在每个细类内
使用归纳假设。投影前后选择权重的一次范数差同时控制粗糙点数误差与
带符号和的误差。有效点数则按未筛选窗口折算。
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

variable {X S T : Finset Poly} {f g p : Poly → ℝ} {β L V : ℝ}

/-- 分割成有限多个互不相交的类，在每一类中将非负权提出。 -/
theorem by_class {ι : Type*} [DecidableEq ι] (d : Poly → ι)
    (h : ∀ i ∈ S.image d,
      |∑ x ∈ S.filter (fun x => d x = i), f x| ≤ β * ((S.filter (fun x => d x = i)).card:ℝ))
    (hp : ∀ x ∈ S, 0 ≤ p x)
    (he : ∀ x ∈ S, ∀ y ∈ S, d x = d y → p x = p y) :
    |∑ x ∈ S, p x * f x| ≤ β * ∑ x ∈ S, p x := by
  have hw : ∀ x ∈ S, d x ∈ S.image d := fun x hx => mem_image_of_mem _ hx
  rw [← sum_fiberwise_of_maps_to hw,← sum_fiberwise_of_maps_to hw p,mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
  have hs := h (d x) (hw x hx)
  have hp' (y : Poly) (hy : y ∈ S.filter fun y => d y = d x) : p y = p x :=
    he y (mem_filter.mp hy).1 x hx (mem_filter.mp hy).2
  rw [sum_congr rfl (fun y hy => congrArg (· * f y) (hp' y hy)),← mul_sum,
    abs_mul,abs_of_nonneg (hp x hx),sum_congr rfl hp',sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_left hs (hp x hx)).trans_eq (by ring)

/-- 投影只沿允许的平移取平均，因而在同一细类中恒定。 -/
theorem projected_same (h : x-y ∈ shifts I n) (g : Poly → ℝ) :
    originProject I n g x = originProject I n g y := by
  rw [originProject,originProject]
  refine congrArg (· / ((shifts I n).card:ℝ)) ?_
  refine Eq.trans ?_ (shifts_sum h (fun z => g (y+z)))
  exact sum_congr rfl fun z _ => congrArg g (by ring)

/-- 上有界的实值函数经平移投影仍满足同一上界。 -/
theorem projected_le (I : Poly) (n : ℕ) (hg : ∀ x, g x ≤ L) (x : Poly) :
    originProject I n g x ≤ L := by
  have ht : 0 < (shifts I n).card := card_pos.mpr ⟨_,zero_shift I n⟩
  rw [originProject,div_le_iff₀ (by positivity)]
  exact (sum_le_sum fun z _ => hg (x+z)).trans_eq
    (by rw [sum_const,nsmul_eq_mul,mul_comm])

/-- 绝对值不超过一的测试不能放大投影的一次范数误差。 -/
theorem l1_change (hf : ∀ x ∈ S, |f x| ≤ 1)
    (he : (∑ x ∈ S, |g x-p x|) ≤ ε) :
    |∑ x ∈ S, (g x-p x)*f x| ≤ ε := by
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum ?_).trans he)
  intro x hx
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (hf x hx)

set_option maxHeartbeats 500000 in
/-- 投影传递中的标量不等式。保留无筛有效质量，供随后对所有方向求和。 -/
theorem sharpen (hb : 0 ≤ β) (hb' : β ≤ 1) (hl : 0 ≤ L)
    (hf : ∀ x ∈ S, |f x| ≤ 1)
    (h0 : V * (∑ x ∈ X, g x) ≤ 2 * ∑ x ∈ S, g x)
    (h1 : |∑ x ∈ S, g x * f x| ≤ 3*ε)
    (he : (∑ x ∈ S, |g x-p x|) ≤ ε)
    (hc : |∑ x ∈ S, (L-p x)*f x| ≤ β * ∑ x ∈ S, (L-p x)) :
    L * |∑ x ∈ S, f x| + β * V * (∑ x ∈ X, g x)/2 ≤ β*L*S.card + 5*ε := by
  have hq := l1_change hf he
  have hu := (le_abs_self _).trans ((abs_sum_le_sum_abs _ _).trans he)
  rw [sum_sub_distrib] at hu
  have hx := mul_le_mul_of_nonneg_left hu hb
  have hy := mul_le_mul_of_nonneg_left h0 hb
  have he₀ : 0 ≤ ε := le_trans (sum_nonneg fun _ _ => abs_nonneg _) he
  have he₁ := mul_le_of_le_one_left he₀ hb'
  have hv : L * |∑ x ∈ S, f x| ≤ β * (∑ x ∈ S, (L-p x)) + 3*ε + ε := by
    rw [← abs_of_nonneg hl,← abs_mul,abs_of_nonneg hl]
    have hsplit : L * (∑ x ∈ S, f x) =
        (∑ x ∈ S, (L-p x)*f x) + (∑ x ∈ S, g x*f x) -
          ∑ x ∈ S, (g x-p x)*f x := by
      rw [mul_sum,← sum_add_distrib,← sum_sub_distrib]
      exact sum_congr rfl fun x _ => by ring
    rw [hsplit]
    exact (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hc h1)) hq)
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul] at hv
  linarith

end

end OddGoldbach.Pattern.Unmarked

end PatternOriginProjection

section PatternOriginFine

/-!
# 在固定的一对首尾类上取得改进

切分点和辅助素数分别写成 A+Ix 与 B+Id。对固定方向 d 的粗糙与消去估计
先直接求和，再以方向总数归一化。经高秩尾估计，未选择的部分带上一个
非负、且在更细类上恒定的权重。这是向下调用归纳假设的唯一入口。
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

/-- 下一步低位模数在 x 坐标中的表达。 -/
def advance (I : Poly) (j : ℕ) : Poly := I^𝓹*(fixedMod j)^𝓹

/-- 在所有允许的辅助素数中计算选择的次数。 -/
def hits (F I B P : Poly) (l a r U : ℕ) : ℝ :=
  ∑ d ∈ primeDirections I B l, flag F (B+I*d) P a r U

/-- 高秩方向投影使用的局部参数。 -/
structure Stage (F I B : Poly) (N t s m c l a r U k b j n : ℕ) (δ : ℝ) : Prop where
  control : SiftControl t k b δ
  target : monicAt (N+1) F
  base : monicAt s B
  fixed : I.Monic
  includes : Includes I 1
  density : OriginDensity I B l
  length : I.natDegree+l ≤ s
  size : I.natDegree+m ≤ N
  step : s+(𝓹-1)*I.natDegree+𝓹*c ≤ m
  single : I.natDegree+OddGoldbach.budget t k < U
  smooth : 0 < a
  line : 3*a+OddGoldbach.budget t k ≤ c
  decay : b*2^(r+r+2) ≤ U
  tail : OriginTail δ j
  sieve : t ≤ c
  depth : 3+8*t ≤ l
  rank : j < c
  modulus : ((fixedMod j)^𝓹).natDegree+𝓹 ≤ l
  top : n+𝓹*(j+1) ≤ l+𝓹*c+𝓹*I.natDegree

namespace Stage

variable (u₀ : Stage F I B N t s m c l a r U k b j n δ)

include u₀ in
/-- 每个方向都能应用特征次幂轨道的两个估计。 -/
theorem orbit (ha : monicAt N A) (hs : Safe F I A) (hd : D ∈ primeDirections I B l) :
    Orbit F I A (B+I*D) N t s m c a r U k b δ := by
  have hh := primeDirections_degree u₀.fixed.ne_zero u₀.base u₀.length hd
  have hp : B+I*D ∈ primes s := mem_primes.mpr ⟨hh.1,(mem_filter.mp hd).2,hh.2⟩
  have := u₀.length
  have := u₀.depth
  exact ⟨u₀.control,u₀.target,ha,hs,u₀.fixed,u₀.includes,hp,by omega,u₀.size,
    u₀.step,u₀.single,u₀.smooth,u₀.line,u₀.decay⟩

include u₀ in
/-- 筛后有效点数的下界，对所有方向相加。 -/
theorem selected (ha : monicAt N A) (hs : Safe F I A) :
    offMass t F I * (∑ x ∈ vectors m, hits F I B (A+I*x) l a r U) ≤
      2 * ∑ x ∈ sifted m t F A I, hits F I B (A+I*x) l a r U := by
  rw [show (∑ x ∈ vectors m, hits F I B (A+I*x) l a r U) =
    ∑ d ∈ primeDirections I B l, ∑ x ∈ vectors m, flag F (B+I*d) (A+I*x) a r U
    from sum_comm]
  conv_rhs => unfold hits; rw [sum_comm]
  rw [mul_sum,mul_sum]
  exact sum_le_sum fun d hd => (u₀.orbit ha hs hd).selected_lower

include u₀ in
/-- 带双符号的有效点数，对所有方向求和后的绝对上界。 -/
theorem signed (ha : monicAt N A) (hs : Safe F I A) :
    |∑ x ∈ sifted m t F A I, hits F I B (A+I*x) l a r U * duoSign F (A+I*x)| ≤
      3*((𝓺:ℝ)^m * offMass t F I * (primeDirections I B l).card * δ) := by
  simp only [hits,sum_mul]
  rw [sum_comm]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum
    fun d hd => (u₀.orbit ha hs hd).selected_signed).trans_eq ?_)
  rw [sum_const,nsmul_eq_mul]
  ring

include u₀ in
/-- 方向平均的高秩误差。 -/
theorem variation (A : Poly) :
    (∑ x ∈ sifted m t F A I, |hits F I B (A+I*x) l a r U -
      originProject (advance I j) n (fun z => hits F I B (A+I*z) l a r U) x|) ≤
      (𝓺:ℝ)^m*offMass t F I*(primeDirections I B l).card*δ := by
  refine u₀.tail (G:=fun d x => flag F (B+I*d) (A+I*x) a r U)
    u₀.fixed.ne_zero u₀.base u₀.length u₀.step u₀.control.pos u₀.sieve u₀.depth
    u₀.rank u₀.modulus (dvd_refl _) u₀.top u₀.density ?_ ?_
  · intro d _ x _
    rw [abs_of_nonneg (flag_range _ _ _ _ _ _).1]
    exact (flag_range _ _ _ _ _ _).2
  intro d _ z _ x _
  rw [show A+I*(x+(B+I*d)*I^(𝓹-1)*z^𝓹)=A+I*x+(B+I*d)*(I*z)^𝓹 by rw [mul_pow,← pow_pred I]; ring,flag_move]

include u₀ in
/-- 正权归纳的单窗口版本。 -/
theorem improve (ha : monicAt N A) (hs : Safe F I A) (hb : 0 ≤ β) (hb' : β ≤ 1)
    (hc : ∀ p : Poly → ℝ, (∀ x, 0 ≤ p x) →
      (∀ x y : Poly, x-y ∈ shifts (advance I j) n → p x = p y) →
      |∑ x ∈ sifted m t F A I, p x * duoSign F (A+I*x)| ≤ β * ∑ x ∈ sifted m t F A I, p x) :
    |∑ x ∈ sifted m t F A I, duoSign F (A+I*x)| +
      (β*offMass t F I/2) * ((∑ x ∈ vectors m, hits F I B (A+I*x) l a r U) /
        (primeDirections I B l).card) ≤
      (β+10*δ) * (sifted m t F A I).card := by
  let L : ℝ := (primeDirections I B l).card
  have hl : 0 < L := Nat.cast_pos.mpr (card_pos.mpr u₀.density.nonempty)
  let g (x : Poly) := hits F I B (A+I*x) l a r U
  let p := originProject (advance I j) n g
  have hL (x : Poly) : g x ≤ L := by
    unfold g hits L
    exact (sum_le_sum fun d _ => (flag_range _ _ _ _ _ _).2).trans_eq
      (by rw [sum_const,nsmul_eq_mul,mul_one])
  have hp := hc (fun x => L-p x) (fun x => sub_nonneg.mpr (projected_le _ _ hL x))
    (fun _ _ h => congrArg (L-·) (projected_same h g))
  have hh := sharpen hb hb' hl.le (fun x _ => duoSign_le F (A+I*x))
    (u₀.selected ha hs) (u₀.signed ha hs) (u₀.variation A) hp
  have h0 : (𝓺:ℝ)^m*offMass t F I ≤ 2*((sifted m t F A I).card:ℝ) :=
    u₀.control.lower u₀.includes (local_affine hs (fun _ _ => Iff.rfl))
      (by have := u₀.step; have := u₀.line; have := Cost.scaled c; omega)
  have h1 := mul_le_mul_of_nonneg_right h0 (mul_nonneg hl.le u₀.control.positive.le)
  apply le_of_mul_le_mul_left _ hl
  rw [mul_add,mul_left_comm L (β*offMass t F I/2),mul_div_cancel₀ _ hl.ne']
  unfold L at *
  linarith

end Stage

end

end OddGoldbach.Pattern.Unmarked

end PatternOriginFine

section PatternOriginRect

/-!
# 首尾矩形与分割

所用的窗口均为首一多项式上固定低位余类及顶部若干位的矩形。
用任意中心表示该矩形，则粗糙性筛与全部加权求和都可以平移到向量空间。
低位模数的整除及高位深度的单调性给出精确的嵌套分割。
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

/-- 以 A 为中心的首一矩形。 -/
def rect (N : ℕ) (I : Poly) (h : ℕ) (A : Poly) := box N (digits I h A)

/-- 两端同时通过筛选的点。 -/
def kept (F : Poly) (t : ℕ) (S : Finset Poly) := S.filter fun P => rough t P ∧ rough t (F-P)

/-- 一个矩形上带符号的筛后和。 -/
def totalSign (F : Poly) (t : ℕ) (S : Finset Poly) := ∑ P ∈ kept F t S, duoSign F P

/-- 给定的全部首尾类上，符号和相对于粗糙点数的一致控制。 -/
def BoxBound (F : Poly) (N t : ℕ) (I : Poly) (h : ℕ) (β : ℝ) : Prop :=
  ∀ A : Poly, monicAt N A → |totalSign F t (rect N I h A)| ≤
    β * (kept F t (rect N I h A)).card

/-- 每一个中心属于自己的矩形。 -/
theorem center_mem (ha : monicAt N A) (I : Poly) (h : ℕ) : A ∈ rect N I h A :=
  mem_box.mpr ⟨ha,rfl⟩

/-- 取矩形内任一点作为中心都给出相同的矩形。 -/
theorem recenter (hp : P ∈ rect N I h A) : rect N I h P = rect N I h A :=
  congrArg (box N) (mem_box.mp hp).2

/-- 在细标签上一致的两点，在粗标签上也一致。 -/
theorem coarse_eq (hi : I ∣ J) (hj : h ≤ j) (hn : j ≤ N)
    (hp : monicAt N P) (ha : monicAt N A) (he : digits J j P = digits J j A) :
    digits I h P = digits I h A := by
  obtain ⟨hd,hl⟩ := (digits_eq hp ha hn).mp he
  exact (digits_eq hp ha (hj.trans hn)).mpr ⟨hi.trans hd,hl.trans_le
    (by exact_mod_cast Nat.sub_le_sub_left hj N)⟩

/-- 细矩形的中心落在粗矩形内时，整个细矩形都落在其中。 -/
theorem refine_rect (hi : I ∣ J) (hj : h ≤ j) (hn : j ≤ N)
    (hp : P ∈ rect N I h A) : rect N J j P ⊆ rect N I h A := by
  intro x hx
  obtain ⟨hx,he⟩ := mem_box.mp hx
  obtain ⟨hp,hp'⟩ := mem_box.mp hp
  exact mem_box.mpr ⟨hx,(coarse_eq hi hj hn hx hp he).trans hp'⟩

/-- 低位同余的精确仿射参数。 -/
theorem param (ha : monicAt N A) (hi : I.Monic) (hm : m+I.natDegree+h = N) :
    P ∈ rect N I h A ↔ ∃ x ∈ vectors m, A+I*x=P := by
  rw [rect,mem_box]
  constructor
  · rintro ⟨hp,he⟩
    obtain ⟨⟨x,hx⟩,hd⟩ := (digits_eq hp ha (by omega)).mp he
    rw [hx,small_mul_iff hi.ne_zero (by omega),show N-h-I.natDegree=m by omega] at hd
    exact ⟨x,mem_vectors.mpr hd,by rw [← hx]; abel⟩
  rintro ⟨x,hx,rfl⟩
  have hd := mem_vectors.mp ((vector_mul hi.ne_zero).mpr hx)
  have he := monicAt_add ha (hd.trans_le (by exact_mod_cast (show I.natDegree+m ≤ N by omega)))
  rw [digits_eq he ha (by omega),add_sub_cancel_left,show N-h = I.natDegree+m by omega]
  exact ⟨he,dvd_mul_right _ _,hd⟩

/-- 使用指定中心的求和换元。 -/
theorem param_sum (ha : monicAt N A) (hi : I.Monic) (hm : m+I.natDegree+h = N)
    (f : Poly → ℝ) :
    (∑ P ∈ rect N I h A, f P) = ∑ x ∈ vectors m, f (A+I*x) := by
  symm
  exact sum_bij (fun x _ => A+I*x)
    (fun x hx => (param ha hi hm).mpr ⟨x,hx,rfl⟩)
    (fun _ _ _ _ he => mul_left_cancel₀ hi.ne_zero (add_left_cancel he))
    (fun _ hp => by obtain ⟨x,hx,he⟩ := (param ha hi hm).mp hp; exact ⟨x,hx,he⟩) (fun _ _ => rfl)

/-- 筛后的同一求和换元。 -/
theorem kept_sum (ha : monicAt N A) (hi : I.Monic) (hm : m+I.natDegree+h = N)
    (F : Poly) (t : ℕ) (f : Poly → ℝ) :
    (∑ P ∈ kept F t (rect N I h A), f P) = ∑ x ∈ sifted m t F A I, f (A+I*x) := by
  rw [kept,sum_filter,param_sum ha hi hm,sifted,sum_filter]

/-- 粗糙点数在换元下不变。 -/
theorem kept_card (ha : monicAt N A) (hi : I.Monic) (hm : m+I.natDegree+h = N)
    (F : Poly) (t : ℕ) :
    (kept F t (rect N I h A)).card = (sifted m t F A I).card := by
  simpa only [sum_const,nsmul_eq_mul,mul_one,Nat.cast_inj] using
    kept_sum ha hi hm F t (fun _ => 1)

/-- 固定条件在低位模数上只是单位条件，任意代表均可检验。 -/
theorem Safe.congr (ha : Safe F I A) (he : I ∣ P-A) : Safe F I P := by
  obtain ⟨x,hx⟩ := he
  have heq : P = A+I*x := by rw [← hx]; abel
  rw [heq,safe_move]
  exact ha

/-- 只要存在一个粗糙点，矩形中心自动满足两端单位条件。 -/
theorem safe_of_kept (hi : I.Monic) (ht : I.natDegree ≤ t)
    (he : (kept F t (rect N I h A)).Nonempty) : Safe F I A := by
  obtain ⟨P,hp⟩ := he
  obtain ⟨hp,hx,hy⟩ := mem_filter.mp hp
  have h0 : Safe F I P := ⟨(rough_small hx hi ht).symm,(rough_small hy hi ht).symm⟩
  exact h0.congr (AdjoinRoot.mk_eq_mk.mp (congrArg Prod.fst (mem_box.mp hp).2.symm))

/-- 由点上平凡界得到归纳的起点。 -/
theorem trivial_box (F : Poly) (N t : ℕ) (I : Poly) (h : ℕ) : BoxBound F N t I h 1 := by
  intro A _
  exact (abs_sum_le_sum_abs _ _).trans
    ((sum_le_sum fun P _ => duoSign_le F P).trans_eq
      (by rw [sum_const,nsmul_eq_mul,mul_one,one_mul]))

end

end OddGoldbach.Pattern.Unmarked

end PatternOriginRect

section FFOriginCount

open Polynomial hiding wronskian
open Finset Filter UniqueFactorizationMonoid
open scoped Classical

namespace OddGoldbach.Pattern.Unmarked

open Critical SuperPolyChar2.Part52JointBinBound
noncomputable section

variable {F A : Poly} {n Q K d : ℕ} {C : ℝ}

theorem rect_at_monic (ha : monicAt d A) : rect d 1 0 A = monics d := by
  ext P
  rw [rect,mem_box,mem_monics]
  refine ⟨fun h => h.1,fun h => ⟨h,?_⟩⟩
  exact (digits_eq (show monicAt d P from h) ha (Nat.zero_le _)).mpr
    ⟨one_dvd _,by rw [Nat.sub_zero];exact diff_degree h ha⟩

def roughCost : ℝ := 1 + |rate 2 1|

theorem roughCost_pos : 0 < roughCost := by unfold roughCost;positivity

theorem rough_count (hq : 16 ≤ Q) (hn : Q ≤ n) (F : Poly) :
    ((kept F (n/Q) (monics (n-1))).card:ℝ) ≤
      roughCost * ((𝓺:ℝ)^(n-1) * OddGoldbach.avoid (n/Q) F) := by
  have hy := Nat.div_pos hn (show 0 < Q by omega)
  have hd : 3+4*(1+2)*(n/Q) ≤ n-1 := by
    have := (Nat.mul_le_mul_right (n/Q) hq).trans (Nat.mul_div_le n Q)
    omega
  have hx : monicAt (n-1) (X^(n-1)) := ⟨monic_X_pow _,natDegree_X_pow _⟩
  have hu : rough (n/Q) 1 := fun P hp h => (mem_primeSet.mp hp).2.1.not_isUnit
    (isUnit_of_dvd_one h)
  rw [← rect_at_monic hx,kept_card hx monic_one (m:=n-1) (by simp)]
  have he := (le_abs_self _).trans (sifted_count (n-1) (n/Q) 1 F (X^(n-1)) 1 hy hd hu)
  have hp := avoid_positive (n/Q) F
  unfold roughCost
  linarith only [he,mul_le_mul_of_nonneg_left (le_abs_self (rate 2 1))
    (show (0:ℝ) ≤ (𝓺:ℝ)^(n-1) * OddGoldbach.avoid (n/Q) F by positivity)]

end
end OddGoldbach.Pattern.Unmarked

end FFOriginCount

section FFOriginCost

open Polynomial hiding wronskian
open Finset Filter UniqueFactorizationMonoid
open scoped Classical

namespace OddGoldbach.Pattern.Unmarked

open Critical SuperPolyChar2.Part52JointBinBound
noncomputable section

variable {F A : Poly} {n Q K d : ℕ} {C : ℝ}

theorem scale_avoid (hq : 1 ≤ Q) (hn : Q ≤ n) (F : Poly) :
    (n:ℝ)^2 * OddGoldbach.avoid (n/Q) F ≤ 2 * (Q:ℝ)^2 * singular n F := by
  have hh := singular_tail_lower (Nat.div_pos hn hq) (Nat.div_le_self n Q) F
  have hs := singular_pos n F
  have hu := avoid_positive (n/Q) F
  have hx : (n:ℝ) ≤ Q*((n/Q:ℕ)+1:ℝ) := by exact_mod_cast (Nat.lt_mul_div_succ n hq).le
  calc
    _ ≤ (Q*((n/Q:ℕ)+1:ℝ))^2 * OddGoldbach.avoid (n/Q) F := by gcongr
    _ = (Q:ℝ)^2 * (OddGoldbach.avoid (n/Q) F * ((n/Q:ℕ)+1:ℝ)^2) := by ring
    _ ≤ (Q:ℝ)^2 * (2*singular n F) := by
      refine mul_le_mul_of_nonneg_left ((avoid_upper (n/Q) F).trans ?_) (by positivity)
      linarith
    _ = _ := by ring

theorem bound_source (hq : 16 ≤ Q) (hn : Q ≤ n) (F : Poly) :
    ((kept F (n/Q) (monics (n-1))).card:ℝ) ≤
      (2 * roughCost * (Q:ℝ)^2) * ((𝓺:ℝ)^(n-1) * singular n F / (n:ℝ)^2) := by
  refine (rough_count hq hn F).trans ?_
  have he := scale_avoid (show 1 ≤ Q by omega) hn F
  have hp := roughCost_pos
  have h₀ : 0 < n := by omega
  rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left he (show (0:ℝ) ≤ roughCost * (𝓺:ℝ)^(n-1) by positivity)]

theorem origin_factor (hq : 1 ≤ Q) (hc : 2 * C * roughCost ≤ Q) (K : ℕ) :
    C * (1/(Q:ℝ)^(K+3)) * (2 * roughCost * (Q:ℝ)^2) ≤ 1/(Q:ℝ)^K := by
  rw [pow_add]
  field_simp
  linarith only [hc]

end
end OddGoldbach.Pattern.Unmarked

end FFOriginCost

end

section

/-!
Adapted for arbitrary finite fields of odd order from
Conjectures.Goldbach.FfsumMass.FFOriginFinal in CGandGameEngineLearner/goldbach-proofs,
commit 275fa8c, under the Apache License, Version 2.0.
The analytic argument follows Sihan Chen,
Critical polynomials and factorization patterns,
https://hexagonmath.org/2612.01695v1, CC BY 4.0.
-/

open OddCarrier
variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]


section FFOriginFinal

open Polynomial hiding wronskian
open Finset Filter UniqueFactorizationMonoid
open scoped Classical

namespace OddGoldbach.Pattern.Unmarked

open Critical SuperPolyChar2.Part52JointBinBound
noncomputable section

variable {F A : Poly} {n Q K d : ℕ} {C : ℝ}

/-- Increasing the exponent by three absorbs the two missing local density factors
and a fixed constant. No rate uniform in the starting exponent is needed. -/
theorem from_box (h : ∀ K : ℕ, 1 ≤ K → ∃ C : ℝ, 0 < C ∧
    ∀ᶠ Q : ℕ in atTop, ∀ᶠ n : ℕ in atTop, ∀ F : Poly, monicAt n F →
      |totalSign F (n/Q) (monics (n-1))| ≤
        C * (1/(Q:ℝ)^K) * (kept F (n/Q) (monics (n-1))).card)
    (K : ℕ) : EmptyEstimate K := by
  obtain ⟨B,hb,hh⟩ := h (K+3) (by omega)
  obtain ⟨m,hm⟩ := exists_nat_gt (2 * B * roughCost)
  filter_upwards [hh,eventually_ge_atTop 16,eventually_ge_atTop m] with Q hg hq hQ
  filter_upwards [hg,eventually_ge_atTop Q] with n hf hn F hF
  have hs := singular_pos n F
  have h₁ := (hf F hF).trans (mul_le_mul_of_nonneg_left (bound_source hq hn F) (by positivity))
  have h₂ := origin_factor (show 1 ≤ Q by omega) (hm.le.trans (Nat.cast_le.mpr hQ)) K
  rw [← mul_assoc] at h₁
  have h₃ := h₁.trans (mul_le_mul_of_nonneg_right h₂ (by positivity))
  rw [totalSign,kept,sum_filter,one_div,inv_mul_eq_div] at h₃
  exact h₃

theorem from_box_witness (hrw : Degree.Assembly.RowExtension) (h : ∀ K : ℕ, 1 ≤ K → ∃ C : ℝ, 0 < C ∧
    ∀ᶠ Q : ℕ in atTop, ∀ᶠ n : ℕ in atTop, ∀ F : Poly, monicAt n F →
      |totalSign F (n/Q) (monics (n-1))| ≤
        C * (1/(Q:ℝ)^K) * (kept F (n/Q) (monics (n-1))).card) :
    Witnesses := Degree.Assembly.remaining hrw (from_box h)

end
end OddGoldbach.Pattern.Unmarked

end FFOriginFinal

end
