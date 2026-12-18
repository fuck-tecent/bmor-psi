import Conjectures.Goldbach.FfsumOdd.EdgeRanks
import Conjectures.Goldbach.FfsumOdd.WindowSupply

section

/-!
Adapted for arbitrary finite fields of odd order from
Conjectures.Goldbach.FfsumMass.PatternEdgeConv in CGandGameEngineLearner/goldbach-proofs,
commit 275fa8c, under the Apache License, Version 2.0.
The analytic argument follows Sihan Chen,
Critical polynomials and factorization patterns,
https://hexagonmath.org/2612.01695v1, CC BY 4.0.
-/

open OddCarrier
variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]


section PatternEdgeDigits

/-!
# 低位同余与一个高位的联合小盒

在固定首一次数中，规定低位余类和高位首若干项得到一个仿射窗口。
选择一组中心，将所有小盒的求和化为自由变量求和。两项首一多项式相乘时，
联合标签也沿两个坐标分别相乘。
-/

open Finset Polynomial
open scoped Classical

namespace OddGoldbach.Pattern.Reciprocal

noncomputable section

variable {A B D E H Y U V : Poly} {j h d : ℕ}

/-- 联合位数标签保持首一多项式的乘积。 -/
theorem digits_mul (A : Poly) (j : ℕ) (hx : H.Monic) (hy : Y.Monic) :
    digits A j (H*Y) = digits A j H * digits A j Y := by
  rw [digits,digits,digits,map_mul,high_mul j hx hy]
  rfl

/-- 合法盒子有代表。 -/
theorem box_picks (ha : A.Monic) (hh : j+A.natDegree ≤ h) (v : BoxData A j) :
    ∃ x, x ∈ box h v := card_pos.mp (by rw [box_card ha hh]; positivity)

/-- 为每组标签指定一个代表。 -/
def anchor (ha : A.Monic) (hh : j+A.natDegree ≤ h) (v : BoxData A j) : Poly :=
  Classical.choose (box_picks ha hh v)

/-- 代表满足规定的次数和标签。 -/
theorem anchor_spec (ha : A.Monic) (hh : j+A.natDegree ≤ h) (v : BoxData A j) :
    monicAt h (anchor ha hh v) ∧ digits A j (anchor ha hh v) = v :=
  mem_box.mp (Classical.choose_spec (box_picks ha hh v))

/-- 以指定代表为中心时，每个盒子为整块仿射窗口。 -/
theorem box_sum {M : Type} [AddCommMonoid M] (ha : A.Monic) (hh : j+A.natDegree ≤ h)
    (v : BoxData A j) (f : Poly → M) :
    (∑ F ∈ box h v, f F) =
      ∑ z ∈ vectors (h-j-A.natDegree), f (anchor ha hh v + A*z) := by
  let H := anchor ha hh v
  obtain ⟨hm,he⟩ := anchor_spec ha hh v
  symm
  refine sum_bij (fun z _ => H+A*z) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro z hz
    have hd := (small_mul_iff ha.ne_zero (by omega : A.natDegree ≤ h-j)).mpr (mem_vectors.mp hz)
    have hf := monicAt_add hm (hd.trans_le (by exact_mod_cast Nat.sub_le h j))
    refine mem_box.mpr ⟨hf,?_⟩
    exact (show digits A j (H+A*z) = digits A j H from (digits_eq hf hm (by omega)).mpr
      (by rw [show H+A*z-H=A*z by abel]; exact ⟨dvd_mul_right _ _,hd⟩)).trans he
  · intro x _ y _ e
    exact mul_left_cancel₀ ha.ne_zero (add_left_cancel e)
  · intro F hF
    obtain ⟨hf,hg⟩ := mem_box.mp hF
    obtain ⟨⟨z,hz⟩,hd⟩ := (digits_eq hf hm (by omega)).mp (hg.trans he.symm)
    rw [hz,small_mul_iff ha.ne_zero (by omega)] at hd
    exact ⟨z,mem_vectors.mpr hd, by rw [← hz]; unfold H; abel⟩

/-- 为任意宽度选择标签枚举。 -/
abbrev tags (ha : A.Monic) (j : ℕ) : Fintype (BoxData A j) := by
  have : Finite (BoxData A j) :=
    (Nat.card_pos_iff.mp (by rw [digits_card ha]; positivity)).2
  exact Fintype.ofFinite _

/-- 将首一集合分成所有标签盒子。 -/
theorem label_sum {M : Type} [AddCommMonoid M] [Fintype (BoxData A j)] (d : ℕ)
    (f : Poly → M) :
    (∑ Y ∈ monics d, f Y) = ∑ v : BoxData A j, ∑ Y ∈ box d v, f Y :=
  (sum_fiberwise (monics d) (digits A j) f).symm

/-- 首一族中只保留指定的顶部，其余按低位分布求和。 -/
theorem glimpse_sum {M : Type} [AddCommMonoid M] [Fintype (AdjoinRoot A)] (d : ℕ)
    (v : FqMonicThree.Jet.unitsAt (𝓚) j) (f : Poly → M) :
    (∑ Y ∈ monics d, if high j Y = v then f Y else 0) =
      ∑ r : AdjoinRoot A, ∑ Y ∈ box d (r,v), f Y := by
  rw [← sum_filter,← sum_fiberwise _ (AdjoinRoot.mk A)]
  refine sum_congr rfl fun r _ => ?_
  have he : ((monics d).filter (fun Y => high j Y = v)).filter
      (fun Y => AdjoinRoot.mk A Y = r) = box d (r,v) := by
    ext Y
    simp only [box,digits,mem_filter,Prod.mk.injEq]
    tauto
  rw [he]

end

end OddGoldbach.Pattern.Reciprocal

end PatternEdgeDigits

section PatternEdgeRational

/-!
# 既约分式的有理四元组上界

把四元组按公分母长度、公分母和四个分母依次分层。
公分母长度确定以后，公分母的选择数恰好抵消分子上界中的同一幂次。
-/

open Finset Polynomial
open scoped Classical

namespace OddGoldbach.Pattern.Reciprocal

noncomputable section

variable {A B D E H Y U V : Poly} {j h d : ℕ}

open Critical

variable {N L : ℕ}

/-- 有序四个分母。 -/
abbrev FourPolys := (Poly × Poly) × (Poly × Poly)

/-- 取出分母。 -/
def bases (q : Four) : FourPolys :=
  ((q.1.1.1,q.1.2.1),(q.2.1.1,q.2.2.1))

/-- 分子按逐层加入的次序排列。 -/
def heads (q : Four) : ((Poly × Poly) × Poly) × Poly :=
  (((q.1.1.2,q.1.2.2),q.2.1.2),q.2.2.2)

/-- 固定全部分母后的纤维。 -/
theorem fixed_bases {S : Finset Four} (hs : S ⊆ quads (reduced d h) rat)
    (hh : h ≤ d) (hc : ∀ q ∈ S, common q = A) (b : FourPolys) :
    (S.filter (fun q => bases q = b)).card ≤ 𝓺^(2*(d+h)-A.natDegree) := by
  by_cases hb : (S.filter (fun q => bases q = b)).Nonempty
  · obtain ⟨q,hq⟩ := hb
    obtain ⟨hq',rfl⟩ := mem_filter.mp hq
    have ht := hs hq'
    have hv := (common_bound ht).2
    obtain ⟨h₁,h₂⟩ := mem_product.mp (mem_quads.mp ht).1
    have ha := (reduced_info (mem_product.mp h₁).1).1
    have hb := (reduced_info (mem_product.mp h₁).2).1
    have hd := (reduced_info (mem_product.mp h₂).1).1
    have he := (reduced_info (mem_product.mp h₂).2).1
    rw [← hc q hq']
    by_cases hz : h = 0
    · refine (show (S.filter (fun p => bases p = bases q)).card ≤ 1 from ?_).trans (one_le_pow₀ (Nat.one_le_of_lt order_gt_one))
      apply card_le_one.mpr
      have unique (p : Four) (hp : p ∈ S.filter (fun t => bases t = bases q)) :
          heads p = (((1,1),1),1) := by
        obtain ⟨hp,_⟩ := mem_filter.mp hp
        obtain ⟨hx,hy⟩ := mem_product.mp (mem_quads.mp (hs hp)).1
        have one (i : Point) (hi : i ∈ reduced d h) : i.2 = 1 := by
          simpa [tops,hz] using (reduced_info hi).2.1
        exact Prod.ext (Prod.ext (Prod.ext (one p.1.1 (mem_product.mp hx).1)
          (one p.1.2 (mem_product.mp hx).2)) (one p.2.1 (mem_product.mp hy).1)) (one p.2.2 (mem_product.mp hy).2)
      intro p hp t ht
      have e := (mem_filter.mp hp).2.trans (mem_filter.mp ht).2.symm
      have f := (unique p hp).trans (unique t ht).symm
      simp only [bases,heads,Prod.ext_iff] at e f ⊢
      tauto
    refine le_trans (card_le_card_of_injOn heads ?_ ?_) (fixed_numerators ha hb hd he hh hv)
    · intro p hp
      obtain ⟨hp,heq⟩ := mem_filter.mp hp
      obtain ⟨hu,hv⟩ := mem_quads.mp (hs hp)
      obtain ⟨hx,hy⟩ := mem_product.mp hu
      have mem (i : Point) (hi : i ∈ reduced d h) : i.2 ∈ vectors h := by
        have h₁ := (reduced_info hi).2.1
        rw [tops,ite_eq_right hz] at h₁
        exact (mem_live.mp h₁).2
      refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_product.mpr ⟨mem_product.mpr
        ⟨mem p.1.1 (mem_product.mp hx).1,mem p.1.2 (mem_product.mp hx).2⟩,
        mem p.2.1 (mem_product.mp hy).1⟩,mem p.2.2 (mem_product.mp hy).2⟩,?_⟩
      simp only [bases,Prod.ext_iff] at heq
      simp only [rat,heq.1.1,heq.1.2,heq.2.1,heq.2.2] at hv
      exact hv
    · intro p hp t ht f
      have e := (mem_filter.mp hp).2.trans (mem_filter.mp ht).2.symm
      simp only [bases,heads,Prod.ext_iff] at e f ⊢
      tauto
  · rw [not_nonempty_iff_eq_empty.mp hb,card_empty]
    exact Nat.zero_le _

/-- 规定公分母后，四个分母最多有统一因子上界的四次方种选择。 -/
theorem fixed_common (hb : DivisorBound N L) (hd : 2*d ≤ N) (hh : h ≤ d)
    {S : Finset Four} (hs : S ⊆ quads (reduced d h) rat) (hc : ∀ q ∈ S, common q = A)
    (ha : A.Monic) (hl : A.natDegree ≤ 2*d) :
    S.card ≤ L^4 * 𝓺^(2*(d+h)-A.natDegree) := by
  let T := (monics d).filter fun P => P ∣ A
  have ht := hb A ha.ne_zero (hl.trans hd) T (fun P hp =>
    ⟨(mem_monics.mp (mem_filter.mp hp).1).1,(mem_filter.mp hp).2⟩)
  have hu (q : Four) (hq : q ∈ S) : bases q ∈ (T ×ˢ T) ×ˢ (T ×ˢ T) := by
    obtain ⟨hx,hy⟩ := mem_product.mp (mem_quads.mp (hs hq)).1
    have mem (i : Point) (hi : i ∈ reduced d h) (hv : i.1 ∣ common q) : i.1 ∈ T :=
      mem_filter.mpr ⟨mem_monics.mpr (reduced_info hi).1,(hc q hq) ▸ hv⟩
    exact mem_product.mpr ⟨mem_product.mpr
      ⟨mem q.1.1 (mem_product.mp hx).1 ((dvd_lcm_left _ _).trans (dvd_lcm_left _ _)),
      mem q.1.2 (mem_product.mp hx).2 ((dvd_lcm_right _ _).trans (dvd_lcm_left _ _))⟩,
      mem_product.mpr
      ⟨mem q.2.1 (mem_product.mp hy).1 ((dvd_lcm_left _ _).trans (dvd_lcm_right _ _)),
      mem q.2.2 (mem_product.mp hy).2 ((dvd_lcm_right _ _).trans (dvd_lcm_right _ _))⟩⟩
  refine (card_le_mul_card_image_of_maps_to hu _ (fun b _ => fixed_bases hs hh hc b)).trans ?_
  rw [mul_comm,card_product,card_product,show T.card*T.card*(T.card*T.card) = T.card^4 by ring]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left ht _)

/-- 汇总所有长度和所有首一公分母。 -/
theorem rational_count (hb : DivisorBound N L) (hd : 2*d ≤ N) (hh : h ≤ d) :
    (quads (reduced d h) rat).card ≤ (2*d+1) * L^4 * 𝓺^(2*(d+h)) := by
  let T := quads (reduced d h) rat
  have ht (q : Four) (hq : q ∈ T) : (common q).natDegree ∈ range (2*d+1) :=
    mem_range.mpr (Nat.lt_succ_of_le (common_bound hq).2)
  rw [mul_assoc,← card_range (2*d+1),mul_comm]
  apply card_le_mul_card_image_of_maps_to ht
  intro k hk
  have hl : k ≤ 2*d := Nat.le_of_lt_succ (mem_range.mp hk)
  let S := T.filter (fun q => (common q).natDegree = k)
  have hs (q : Four) (hq : q ∈ S) : common q ∈ monics k :=
    mem_monics.mpr ⟨(common_bound (mem_filter.mp hq).1).1,(mem_filter.mp hq).2⟩
  have he (D : Poly) (hD : D ∈ monics k) :
      (S.filter (fun q => common q = D)).card ≤ L^4 * 𝓺^(2*(d+h)-k) := by
    obtain ⟨hm,he⟩ := mem_monics.mp hD
    rw [← he]
    exact fixed_common hb hd hh (fun _ hq => (mem_filter.mp (mem_filter.mp hq).1).1)
      (fun _ hq => (mem_filter.mp hq).2) hm (he.le.trans hl)
  exact (card_le_mul_card_image_of_maps_to hs _ he).trans_eq (by
    rw [card_monics,mul_assoc,← pow_add,Nat.sub_add_cancel (by omega)])

end

end OddGoldbach.Pattern.Reciprocal

end PatternEdgeRational

section PatternEdgeReduce

/-!
# 提取分式的公因子

按分子、分母的最大公因子次数分层。提取后分母保持首一，
两边的窗口宽度一起减少，因而恢复公因子的费用恰好由宽度的减少补偿。
-/

open Finset hiding normalize_lcm normalize_gcd
open Polynomial
open scoped Classical

namespace OddGoldbach.Pattern.Reciprocal

noncomputable section

variable {A B D E H Y U V : Poly} {j h d : ℕ}

open Critical

/-- 最大公因子的次数给出层编号。 -/
def grade (p : Point) := (gcd p.1 p.2).natDegree

/-- 同时除去一对多项式的首一公因子。 -/
def shrink (p : Point) : Point := (p.1 / gcd p.1 p.2, p.2 / gcd p.1 p.2)

/-- 一个非零分式在缩短后的窗口中有一个既约代表。 -/
theorem shrink_point {p : Point} (hp : p ∈ points d h) :
    gcd p.1 p.2 ∈ monics (grade p) ∧ grade p ≤ d ∧ grade p ≤ h ∧
    shrink p ∈ reduced (d-grade p) (h-grade p) ∧
    rat (shrink p) = rat p ∧
    p.1 = gcd p.1 p.2 * (shrink p).1 ∧ p.2 = gcd p.1 p.2 * (shrink p).2 := by
  obtain ⟨⟨hm,hd⟩,ht⟩ := point_info hp
  let G := gcd p.1 p.2
  have hn := hm.ne_zero
  have hv := tops_ne ht
  have hg : G ≠ 0 := fun he => hn ((zero_dvd_iff).mp (he ▸ gcd_dvd_left p.1 p.2))
  have hG : G.Monic := by simpa only [G,normalize_gcd] using monic_normalize hg
  have h₁ : p.1 = G * (shrink p).1 := (EuclideanDomain.mul_div_cancel' hg (gcd_dvd_left _ _)).symm
  have h₂ : p.2 = G * (shrink p).2 := (EuclideanDomain.mul_div_cancel' hg (gcd_dvd_right _ _)).symm
  have ha : (shrink p).1 ≠ 0 := fun e => hn (by rw [h₁,e,mul_zero])
  have hb : (shrink p).2 ≠ 0 := fun e => hv (by rw [h₂,e,mul_zero])
  have hx : (shrink p).1.Monic := by
    change (shrink p).1.leadingCoeff = 1
    have h₀ := hm.leadingCoeff
    rw [h₁,leadingCoeff_mul,hG,one_mul] at h₀
    exact h₀
  have he : grade p + (shrink p).1.natDegree = d :=
    (natDegree_mul hg ha).symm.trans (by rw [← h₁,hd])
  have hl : grade p + (shrink p).2.natDegree = p.2.natDegree :=
    (natDegree_mul hg hb).symm.trans (by rw [← h₂])
  have htop : (shrink p).2 ∈ tops (h-grade p) := by
    by_cases hh : h = 0
    · have hy : p.2 = 1 := by simpa [tops,hh] using ht
      simp [tops,hh,shrink,hy]
    rw [tops,ite_eq_right hh] at ht
    have hk := short_degree (mem_live.mp ht).2 hv
    rw [tops,ite_eq_right (by omega : h-grade p ≠ 0),mem_live,mem_vectors,degree_eq_natDegree hb]
    exact ⟨hb,by exact_mod_cast (show (shrink p).2.natDegree < h-grade p by omega)⟩
  have hcop : IsCoprime (shrink p).2 (shrink p).1 := by
    apply isCoprime_of_dvd _ _ (fun he => hb he.1)
    intro X hX _ h₂' h₁'
    have hX' : G*X ∣ G := dvd_gcd (by rw [h₁];exact mul_dvd_mul_left _ h₁')
      (by rw [h₂]; exact mul_dvd_mul_left _ h₂')
    exact hX (isUnit_of_dvd_one ((mul_dvd_mul_iff_left hg).mp (by rw [mul_one]; exact hX')))
  have hh := tops_degree ht
  refine ⟨mem_monics.mpr ⟨hG,rfl⟩,by omega,by omega,mem_filter.mpr ⟨mem_product.mpr
    ⟨mem_monics.mpr ⟨hx,by omega⟩,htop⟩,hcop⟩,?_,h₁,h₂⟩
  rw [rat,rat,frac,frac,h₁,h₂,map_mul,map_mul]
  exact (mul_div_mul_left _ _ (inc_ne hg)).symm

/-- 固定公因子和既约分式就唯一确定原始分式。 -/
theorem shrink_injective {p q : Point} (hp : p ∈ points d h) (hq : q ∈ points d h)
    (he : shrink p = shrink q) (hg : gcd p.1 p.2 = gcd q.1 q.2) : p=q := by
  have hp' := (shrink_point hp).2.2.2.2.2
  have hq' := (shrink_point hq).2.2.2.2.2
  exact Prod.ext (by rw [hp'.1,hg,he,← hq'.1]) (by rw [hp'.2,hg,he,← hq'.2])

end

end OddGoldbach.Pattern.Reciprocal

end PatternEdgeReduce

section PatternEdgeAll

/-!
# 所有分式的有理能量

同一层内每个既约点至多有 𝓺^g 个原像。四个原像的费用由缩短后的
分子和分母指数精确吸收。最后只需付出层数四次方。
-/

open Finset Polynomial
open scoped Classical

namespace OddGoldbach.Pattern.Reciprocal

noncomputable section

variable {A B D E H Y U V : Poly} {j h d : ℕ}

open Critical

variable {N L g : ℕ}

/-- 编码四个非既约分式，第一项是既约四元组，第二项是四个公因子。 -/
def code (q : Four) : Four × FourPolys :=
  (((shrink q.1.1,shrink q.1.2),(shrink q.2.1,shrink q.2.2)),
    ((gcd q.1.1.1 q.1.1.2,gcd q.1.2.1 q.1.2.2),(gcd q.2.1.1 q.2.1.2,gcd q.2.2.1 q.2.2.2)))

/-- 第 g 层的成员。 -/
def level (d h g : ℕ) := (points d h).filter fun p => grade p = g

/-- 本层的编码确实落在缩短后的窗口。 -/
theorem code_mem {q : Four} (hq : q ∈ quads (level d h g) rat) :
    code q ∈ quads (reduced (d-g) (h-g)) rat ×ˢ
      ((monics g ×ˢ monics g) ×ˢ (monics g ×ˢ monics g)) := by
  have he (p : Point) (hp : p ∈ level d h g) :
      shrink p ∈ reduced (d-g) (h-g) ∧ rat (shrink p) = rat p ∧ gcd p.1 p.2 ∈ monics g := by
    obtain ⟨hp,hg⟩ := mem_filter.mp hp
    rw [← hg]
    obtain ⟨hm,_,_,hr,ht,_⟩ := shrink_point hp
    exact ⟨hr,ht,hm⟩
  obtain ⟨hs,hv⟩ := mem_quads.mp hq
  obtain ⟨h₁,h₂⟩ := mem_product.mp hs
  have ha := he q.1.1 (mem_product.mp h₁).1
  have hb := he q.1.2 (mem_product.mp h₁).2
  have hc := he q.2.1 (mem_product.mp h₂).1
  have hd := he q.2.2 (mem_product.mp h₂).2
  simp only [code,mem_product,mem_quads,ha.2.1,hb.2.1,hc.2.1,hd.2.1]
  exact ⟨⟨⟨⟨ha.1,hb.1⟩,hc.1,hd.1⟩,hv⟩,⟨ha.2.2,hb.2.2⟩,hc.2.2,hd.2.2⟩

/-- 编码的单射性。 -/
theorem code_inj : Set.InjOn code ↑(quads (level d h g) rat) := by
  have valid {p : Four} (hp : p ∈ quads (level d h g) rat) :
      (p.1.1 ∈ points d h ∧ p.1.2 ∈ points d h) ∧
      (p.2.1 ∈ points d h ∧ p.2.2 ∈ points d h) := by
    simp only [mem_quads,mem_product,level,mem_filter] at hp
    tauto
  intro p hp q hq he
  have a := valid hp
  have b := valid hq
  have h₁ := Prod.mk.inj he
  have h₂ := Prod.mk.inj h₁.1
  have h₃ := Prod.mk.inj h₁.2
  exact Prod.ext (Prod.ext
    (shrink_injective a.1.1 b.1.1 (Prod.mk.inj h₂.1).1 (Prod.mk.inj h₃.1).1)
    (shrink_injective a.1.2 b.1.2 (Prod.mk.inj h₂.1).2 (Prod.mk.inj h₃.1).2))
    (Prod.ext
    (shrink_injective a.2.1 b.2.1 (Prod.mk.inj h₂.2).1 (Prod.mk.inj h₃.2).1)
    (shrink_injective a.2.2 b.2.2 (Prod.mk.inj h₂.2).2 (Prod.mk.inj h₃.2).2))

/-- 同一层的分式有理能量。 -/
theorem level_count (hb : DivisorBound N L) (hd : 2*d ≤ N) (hh : h ≤ d) (hg : g ≤ h) :
    (quads (level d h g) rat).card ≤ (2*d+1) * L^4 * 𝓺^(2*(d+h)) := by
  refine (card_le_card_of_injOn code (fun _ hq => code_mem hq) code_inj).trans ?_
  simp only [card_product,card_monics]
  have he : 𝓺^g * 𝓺^g * (𝓺^g * 𝓺^g) = 𝓺^(4*g) := by
    simp only [← pow_add]; congr 1;omega
  rw [he]
  refine (Nat.mul_le_mul_right _ (rational_count (d:=d-g) (h:=h-g) hb (by omega) (by omega))).trans ?_
  rw [mul_assoc,← pow_add,show 2*(d-g+(h-g))+4*g=2*(d+h) by omega]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))

/-- 包括所有公因子的二重有理能量。 -/
theorem all_count (hb : DivisorBound N L) (hd : 2*d ≤ N) (hh : h ≤ d) :
    (quads (points d h) rat).card ≤
      (2*d+1) * L^4 * 𝓺^(2*(d+h)) * (h+1)^4 := by
  have hg (p : Point) (hp : p ∈ points d h) : grade p ∈ range (h+1) :=
    mem_range.mpr (Nat.lt_succ_of_le (shrink_point hp).2.2.1)
  simpa only [card_range] using graded_count hg (f:=rat)
    (fun _ hk => level_count hb hd hh (Nat.le_of_lt_succ (mem_range.mp hk)))

end

end OddGoldbach.Pattern.Reciprocal

end PatternEdgeAll

section PatternEdgeCollision

/-!
# 一次分式的碰撞

在 d+h 小于模数次数时，余类相等直接给出一个多项式恒等式。
固定第一个分母和第二个分子，非零乘积的每个首一因子至多
对应一种剩余选择。这个界逐模数成立。
-/

open Finset Polynomial
open scoped Classical

namespace OddGoldbach.Pattern.Reciprocal

noncomputable section

variable {A B D E H Y U V : Poly} {j h d : ℕ}

open Critical

variable {N L : ℕ} {p q : Point}

/-- 固定模数下可用于倒数相位的所有分式。 -/
def available (A : Poly) (d h : ℕ) :=
  (points d h).filter fun p => IsUnit (AdjoinRoot.mk A p.1)

/-- 点的剩余类。 -/
def residue (A : Poly) (p : Point) : AdjoinRoot A :=
  AdjoinRoot.mk A p.2 * Ring.inverse (AdjoinRoot.mk A p.1)

/-- 在容许点上消去分母。 -/
theorem residue_mul (hp : p ∈ available A d h) :
    residue A p * AdjoinRoot.mk A p.1 = AdjoinRoot.mk A p.2 := by
  rw [residue,mul_assoc,Ring.inverse_mul_cancel _ (mem_filter.mp hp).2,mul_one]

/-- 两个多项式的短乘积次数界。 -/
theorem cross_degree (hp : p ∈ points d h) (hq : q ∈ points d h) :
    (p.2*q.1).natDegree ≤ h+d := by
  obtain ⟨⟨hm,hd⟩,_⟩ := point_info hq
  have ht := (point_info hp).2
  rw [natDegree_mul (tops_ne ht) hm.ne_zero,hd]
  exact Nat.add_le_add_right (tops_degree ht) _

/-- 模相等在短区间内提升为多项式等式。 -/
theorem residue_lift (hp : p ∈ available A d h) (hq : q ∈ available A d h)
    (hr : h+d < A.natDegree) (he : residue A p = residue A q) :
    p.2*q.1 = q.2*p.1 := by
  have hh : AdjoinRoot.mk A (p.2*q.1) = AdjoinRoot.mk A (q.2*p.1) := by
    rw [map_mul,map_mul,← residue_mul hp,← residue_mul hq,he,mul_right_comm]
  apply sub_eq_zero.mp
  by_contra hn
  have hx := (mem_filter.mp hp).1
  have hy := (mem_filter.mp hq).1
  exact hr.not_ge ((natDegree_le_of_dvd (AdjoinRoot.mk_eq_mk.mp hh) hn).trans
    ((natDegree_sub_le _ _).trans (max_le (cross_degree hx hy) (cross_degree hy hx))))

/-- 短区间内的一次碰撞计数。 -/
theorem residue_pairs (hb : DivisorBound N L) (hd : h+d ≤ N) (hr : h+d < A.natDegree) :
    (agree (available A d h) (available A d h) (residue A)).card ≤ L * 𝓺^(d+h) := by
  let S := agree (available A d h) (available A d h) (residue A)
  let f (u : Point × Point) := (u.1.1,u.2.2)
  have hm (u : Point × Point) (hu : u ∈ S) : f u ∈ points d h := by
    obtain ⟨⟨hp,hq⟩,_⟩ := mem_agree.mp hu
    exact mem_product.mpr ⟨(mem_product.mp (mem_filter.mp hp).1).1,
      (mem_product.mp (mem_filter.mp hq).1).2⟩
  refine le_trans (card_le_mul_card_image_of_maps_to hm L ?_)
    (Nat.mul_le_mul_left L (points_card d h))
  intro t ht
  have hh {u} (hu : u ∈ S.filter (fun u => f u = t)) :
      u.1.1 = t.1 ∧ u.2.2 = t.2 ∧ monicAt d u.2.1 ∧ u.1.2*u.2.1 = t.2*t.1 := by
    obtain ⟨hS,hf⟩ := mem_filter.mp hu
    obtain ⟨⟨hp,hq⟩,he⟩ := mem_agree.mp hS
    rw [← hf]
    exact ⟨rfl,rfl,(point_info (mem_filter.mp hq).1).1,residue_lift hp hq hr he⟩
  let T := (monics d).filter (fun D => D ∣ t.2*t.1)
  have hc := hb _ (mul_ne_zero (tops_ne (point_info ht).2) (point_info ht).1.1.ne_zero)
    ((cross_degree ht ht).trans hd) T (fun _ hp =>
      ⟨(mem_monics.mp (mem_filter.mp hp).1).1,(mem_filter.mp hp).2⟩)
  refine le_trans (card_le_card_of_injOn (fun u : Point × Point => u.2.1) ?_ ?_) hc
  · intro u hu
    obtain ⟨_,_,hU,he⟩ := hh hu
    exact mem_filter.mpr ⟨mem_monics.mpr hU,he ▸ dvd_mul_left _ _⟩
  · intro u hu v hv he
    obtain ⟨ha,hb,hU,hu'⟩ := hh hu
    obtain ⟨hc,hd,_,hv'⟩ := hh hv
    change u.2.1=v.2.1 at he
    rw [← he] at hv'
    exact Prod.ext (Prod.ext (ha.trans hc.symm)
      (mul_right_cancel₀ hU.1.ne_zero (hu'.trans hv'.symm))) (Prod.ext he (hb.trans hd.symm))

/-- 将碰撞计数写成二阶矩接口需要的形式。 -/
theorem residue_collision (hb : DivisorBound N L) (hd : h+d ≤ N) (hr : h+d < A.natDegree) :
    collision (available A d h) (residue A) ≤ L * (𝓺:ℝ)^(d+h) := by
  have he {ι R : Type} (S : Finset ι) (f : ι → R) :
      collision S f = ((agree S S f).card:ℝ) := by
    rw [collision,agree,← sum_product']
    simp only [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  rw [he]
  exact_mod_cast residue_pairs hb hd hr

end

end OddGoldbach.Pattern.Reciprocal

end PatternEdgeCollision

section PatternEdgeMismatch

/-!
# 四个倒数相位的清分母

同余等式给出一个次数至多为 3d+h 的多项式。若它非零，
模数是它的首一因子。若它为零，四个分式在有理函数域中相等。
-/

open Finset Polynomial
open scoped Classical

namespace OddGoldbach.Pattern.Reciprocal

noncomputable section

variable {A B D E H Y U V : Poly} {j h d : ℕ}

/-- 两个分式相加后的分子。不作约分。 -/
def up (p : Point × Point) : Poly := p.1.2*p.2.1 + p.2.2*p.1.1

/-- 两个分式的分母直积。 -/
def down (p : Point × Point) : Poly := p.1.1*p.2.1

/-- 四个分式清分母后的差。 -/
def mismatch (q : Four) : Poly := up q.1 * down q.2 - up q.2 * down q.1

/-- 不施加同余条件的四元组。 -/
def scope4 (d h : ℕ) : Finset Four :=
  (points d h ×ˢ points d h) ×ˢ (points d h ×ˢ points d h)

/-- 所有四元组的粗计数。 -/
theorem scope4_card (d h : ℕ) : (scope4 d h).card ≤ 𝓺^(4*(d+h)) := by
  simp only [scope4,card_product]
  rw [show 4*(d+h)=d+h+(d+h)+(d+h+(d+h)) by omega,pow_add,pow_add 𝓺 (d+h)]
  exact Nat.mul_le_mul (Nat.mul_le_mul (points_card _ _) (points_card _ _))
    (Nat.mul_le_mul (points_card _ _) (points_card _ _))

/-- 差多项式的次数。 -/
theorem mismatch_degree {q : Four} (hq : q ∈ scope4 d h) :
    (mismatch q).natDegree ≤ h+3*d := by
  have hh (p : Point × Point) (hp : p ∈ points d h ×ˢ points d h) :
      (up p).natDegree ≤ h+d ∧ (down p).natDegree = d+d := by
    obtain ⟨hx,hy⟩ := mem_product.mp hp
    have ha := (point_info hx).1
    have hb := (point_info hy).1
    exact ⟨(natDegree_add_le _ _).trans (max_le (cross_degree hx hy) (cross_degree hy hx)),
      by rw [down,natDegree_mul ha.1.ne_zero hb.1.ne_zero,ha.2,hb.2]⟩
  obtain ⟨hx,hy⟩ := mem_product.mp hq
  obtain ⟨h₁,h₂⟩ := hh q.1 hx
  obtain ⟨h₃,h₄⟩ := hh q.2 hy
  exact (natDegree_sub_le _ _).trans (max_le ((natDegree_mul_le).trans (by omega))
    ((natDegree_mul_le).trans (by omega)))

/-- 模四元组包含在全部四元组中。 -/
theorem within4 (A : Poly) (d h : ℕ) :
    quads (available A d h) (residue A) ⊆ scope4 d h := by
  have hs : available A d h ⊆ points d h := filter_subset _ _
  exact fun _ hq => product_subset_product (product_subset_product hs hs)
    (product_subset_product hs hs) (mem_quads.mp hq).1

/-- 模相等迫使模数整除差多项式。 -/
theorem divides_mismatch {q : Four} (hq : q ∈ quads (available A d h) (residue A)) :
    A ∣ mismatch q := by
  have he (p : Point × Point) (hp : p ∈ available A d h ×ˢ available A d h) :
      AdjoinRoot.mk A (up p) = (residue A p.1 + residue A p.2) * AdjoinRoot.mk A (down p) := by
    obtain ⟨hx,hy⟩ := mem_product.mp hp
    rw [up,down,map_add,map_mul,map_mul,map_mul,← residue_mul hx,← residue_mul hy]
    ring
  obtain ⟨hs,hr⟩ := mem_quads.mp hq
  obtain ⟨hx,hy⟩ := mem_product.mp hs
  rw [← AdjoinRoot.mk_eq_zero,mismatch,map_sub,map_mul,map_mul,he _ hx,he _ hy,hr]
  ring

/-- 差多项式恒零就得到一个真正的有理等式。 -/
theorem zero_mismatch {q : Four} (hq : q ∈ scope4 d h) (hz : mismatch q = 0) :
    q ∈ quads (points d h) rat := by
  have he (p : Point × Point) (hp : p ∈ points d h ×ˢ points d h) :
      rat p.1 + rat p.2 = frac (up p) (down p) ∧ down p ≠ 0 := by
    obtain ⟨hx,hy⟩ := mem_product.mp hp
    have ha := (point_info hx).1.1.ne_zero
    have hb := (point_info hy).1.1.ne_zero
    refine ⟨?_,mul_ne_zero ha hb⟩
    rw [rat,rat,frac,frac,frac,up,down,map_add,map_mul,map_mul,map_mul]
    field_simp [inc_ne ha,inc_ne hb]
  obtain ⟨hx,hy⟩ := mem_product.mp hq
  obtain ⟨h₁,h₂⟩ := he _ hx
  obtain ⟨h₃,h₄⟩ := he _ hy
  refine mem_quads.mpr ⟨hq,?_⟩
  rw [h₁,h₃,frac,frac,div_eq_div_iff (inc_ne h₂) (inc_ne h₄),← map_mul,← map_mul]
  exact congrArg inc (sub_eq_zero.mp hz)

end

end OddGoldbach.Pattern.Reciprocal

end PatternEdgeMismatch

section PatternEdgeMean

/-!
# 模数平均的倒数能量

将模数和四元组的两个有限和换序。真正的有理等式可在全部模数出现，
非恒等式出现的模数数目由差多项式的首一因子界控制。
-/

open Finset Polynomial
open scoped Classical

namespace OddGoldbach.Pattern.Reciprocal

noncomputable section

variable {A B D E H Y U V : Poly} {j h d : ℕ}

open Critical

variable {N L r : ℕ} {S : Finset Poly}

/-- 余类碰撞和的精确换序。 -/
theorem energy_exchange (S : Finset Poly) (d h : ℕ) :
    (∑ A ∈ S, (quads (available A d h) (residue A)).card) =
      ∑ q ∈ scope4 d h, (S.filter (fun A => q ∈ quads (available A d h) (residue A))).card := by
  have he (A : Poly) :
      (quads (available A d h) (residue A)).card =
      ∑ q ∈ scope4 d h, if q ∈ quads (available A d h) (residue A) then 1 else 0 := by
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (within4 A d h)]
    simp
  rw [sum_congr rfl (fun A _ => he A),sum_comm]
  simp only [← sum_filter,sum_const,nsmul_eq_mul,mul_one,Nat.cast_id]

/-- 单个四元组在模数集上出现的次数。 -/
theorem one_four (hs : S ⊆ monics r) (hb : DivisorBound N L) (hd : h+3*d ≤ N)
    {q : Four} (hq : q ∈ scope4 d h) :
    (S.filter (fun A => q ∈ quads (available A d h) (residue A))).card ≤
      L + if q ∈ quads (points d h) rat then 𝓺^r else 0 := by
  split
  · exact (card_filter_le _ _).trans
      (((card_le_card hs).trans_eq (card_monics r)).trans (Nat.le_add_left _ _))
  · rename_i he
    rw [add_zero]
    apply hb _ (fun hn => he (zero_mismatch hq hn)) ((mismatch_degree hq).trans hd)
    intro A hA
    obtain ⟨ha,hq'⟩ := mem_filter.mp hA
    exact ⟨(mem_monics.mp (hs ha)).1,divides_mismatch hq'⟩

/-- 非恒等式与恒等式两部分的能量上界。 -/
def meanCost (L r d h : ℕ) : ℕ :=
  𝓺^(4*(d+h))*L + (2*d+1)*L^4*𝓺^(2*(d+h))*(h+1)^4*𝓺^r

/-- 允许只对一部分首一模数取和。 -/
theorem mean_count (hs : S ⊆ monics r) (hb : DivisorBound N L) (hd : h+3*d ≤ N)
    (hh : h ≤ d) :
    (∑ A ∈ S, (quads (available A d h) (residue A)).card) ≤ meanCost L r d h := by
  rw [energy_exchange]
  refine (sum_le_sum fun _ hq => one_four hs hb hd hq).trans ?_
  have hsub : quads (points d h) rat ⊆ scope4 d h := fun _ hq => (mem_quads.mp hq).1
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,← sum_filter,filter_mem_eq_inter,
    inter_eq_right.mpr hsub,sum_const,nsmul_eq_mul]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ (scope4_card _ _))
    (Nat.mul_le_mul_right _ (all_count hb (by omega) hh))

/-- 实计数版的能量界，可直接代回双线性估计。 -/
theorem mean_energy (hs : S ⊆ monics r) (hb : DivisorBound N L) (hd : h+3*d ≤ N)
    (hh : h ≤ d) :
    (∑ A ∈ S, energy (available A d h) (residue A)) ≤ (meanCost L r d h:ℝ) := by
  simp only [energy_card,← Nat.cast_sum]
  exact Nat.cast_le.mpr (mean_count hs hb hd hh)

end

end OddGoldbach.Pattern.Reciprocal

end PatternEdgeMean

end

section

/-!
Adapted for arbitrary finite fields of odd order from
Conjectures.Goldbach.FfsumMass.PatternEdgeConv in CGandGameEngineLearner/goldbach-proofs,
commit 275fa8c, under the Apache License, Version 2.0.
The analytic argument follows Sihan Chen,
Critical polynomials and factorization patterns,
https://hexagonmath.org/2612.01695v1, CC BY 4.0.
-/

open OddCarrier
variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]


section PatternEdgePower

/-!
# 倒数双线性和的四次方总费用

左群体长 a+h，右群体长 b+k。左群体的碰撞数使用逐模界，
右群体的四元能量使用模平均。两次柯西产生的模数损失最终为三次方。
-/

open Finset Polynomial
open scoped Classical

namespace OddGoldbach.Pattern.Reciprocal

noncomputable section

variable {A B D E H Y U V : Poly} {j h d : ℕ}

open Critical OddGoldbach.Crt

variable {N L r a b k s : ℕ} {C D : ℝ} {S : Finset Poly}

/-- 参数形式的双线性和，只要求每个模数各自存在有界乘积系数。 -/
def Packet (A : Poly) (a h b k : ℕ) (C D : ℝ) (z : ℂ) : Prop :=
  ∃ ψ : AddChar (AdjoinRoot A) ℂ, ψ.IsPrimitive ∧ ∃ u v : Point → ℂ,
    (∀ p ∈ available A a h, ‖u p‖ ≤ C) ∧
    (∀ q ∈ available A b k, ‖v q‖ ≤ D) ∧
    z = ∑ p ∈ available A a h, ∑ q ∈ available A b k,
      u p * v q * ψ (residue A q * residue A p)

/-- 单个模数上的四次方。 -/
theorem Packet.fourth {z : ℂ} (hp : Packet A a h b k C D z) (ha : monicAt r A)
    (hb : DivisorBound N L) (hd : h+a ≤ N) (hr : h+a < r) :
    ‖z‖^4 ≤ C^4 * D^4 * L * (𝓺:ℝ)^(3*(a+h)+r) * energy (available A b k) (residue A) := by
  obtain ⟨ψ,hψ,u,v,hu,hv,rfl⟩ := hp
  have hx : ((available A a h).card:ℝ) ≤ (𝓺:ℝ)^(a+h) := by
    have hh : available A a h ⊆ points a h := filter_subset _ _
    exact_mod_cast (card_le_card hh).trans (points_card a h)
  let _ := residues ha.1
  have he := bilinear hψ (residue A) (residue A) hu hv
  rw [← Nat.card_eq_fintype_card,rc ha.1,ha.2,Nat.cast_pow] at he
  refine he.trans ?_
  have ht := residue_collision hb hd (hr.trans_eq ha.2.symm)
  refine (mul_le_mul_of_nonneg_right ?_ (energy_nonneg _ _))
  calc
    _ ≤ ((𝓺:ℝ)^(a+h))^2 * C^4 * D^4 * (𝓺:ℝ)^r * (L*(𝓺:ℝ)^(a+h)) :=
      mul_le_mul (by gcongr) ht (collision_nonneg _ _) (by positivity)
    _ = _ := by rw [pow_add (𝓺:ℝ) (3*(a+h)),mul_comm 3 (a+h),pow_mul]; ring

/-- 一般有限和的四次方代价。 -/
theorem summed_fourth {ι : Type} (T : Finset ι) (z : ι → ℂ) :
    (∑ i ∈ T, ‖z i‖)^4 ≤ (T.card:ℝ)^3 * ∑ i ∈ T, ‖z i‖^4 := by
  have he := sq_sum_le_card_mul_sum_sq (s:=T) (f:=fun i => ‖z i‖)
  have hf := sq_sum_le_card_mul_sum_sq (s:=T) (f:=fun i => ‖z i‖^2)
  simp only [← pow_mul,show 2*2=4 by decide] at hf
  rw [show (∑ i ∈ T, ‖z i‖)^4=((∑ i ∈ T, ‖z i‖)^2)^2 by ring]
  refine (pow_le_pow_left₀ (sq_nonneg _) he 2).trans ?_
  rw [mul_pow]
  exact (mul_le_mul_of_nonneg_left hf (sq_nonneg _)).trans_eq (by ring)

/-- 汇总所有模数，用统一的能量费用表示上界。 -/
theorem packet_mean {z : Poly → ℂ} (hs : S ⊆ monics r)
    (hp : ∀ A ∈ S, Packet A a h b k C D (z A)) (hb : DivisorBound N L)
    (hd : h+a ≤ N) (hr : h+a < r) (ht : k+3*b ≤ N) (hk : k ≤ b) :
    (∑ A ∈ S, ‖z A‖)^4 ≤
      C^4*D^4*L*(𝓺:ℝ)^(3*(a+h)+4*r) * meanCost L r b k := by
  have hu : (S.card:ℝ) ≤ (𝓺:ℝ)^r := by exact_mod_cast (card_le_card hs).trans_eq (card_monics r)
  have hh := sum_le_sum fun A hA => (hp A hA).fourth (mem_monics.mp (hs hA)) hb hd hr
  rw [← mul_sum] at hh
  have hv := hh.trans (mul_le_mul_of_nonneg_left (mean_energy hs hb ht hk) (by positivity))
  refine (summed_fourth S z).trans ?_
  refine (mul_le_mul (pow_le_pow_left₀ (by positivity) hu 3) hv
    (sum_nonneg fun _ _ => by positivity) (by positivity)).trans_eq ?_
  rw [show 3*(a+h)+4*r=3*(a+h)+r+r*3 by omega,pow_add (𝓺:ℝ) (3*(a+h)+r),pow_mul]
  ring

end

end OddGoldbach.Pattern.Reciprocal

end PatternEdgePower

section PatternEdgeSavings

/-!
# 双线性估计的净节省

两项指数条件分别吸收非恒等式和恒等式。多项式因子由同一个
可调的因子上界 L 控制，取四次方根后只需 L 的三次方。
-/

open Finset Polynomial
open scoped Classical

namespace OddGoldbach.Pattern.Reciprocal

noncomputable section

variable {A B D E H Y U V : Poly} {j h d : ℕ}

open Critical

variable {N L r a b k s t : ℕ} {C D : ℝ} {S : Finset Poly}

/-- 能量项与非恒等项的常数预算。 -/
theorem leading_price (hn : 2 ≤ L) (hb : 2*b+1 ≤ L) (hk : k+1 ≤ L) :
    L^2 + (2*b+1)*L^5*(k+1)^4 ≤ L^12 := by
  have hl : 1 ≤ L := by omega
  calc
    _ ≤ L^10 + L*L^5*L^4 := Nat.add_le_add
      (Nat.pow_le_pow_right hl (by decide))
      (Nat.mul_le_mul (Nat.mul_le_mul_right _ hb) (Nat.pow_le_pow_left hk _))
    _ = L^10*2 := by ring
    _ ≤ L^10*L^2 := Nat.mul_le_mul_left _ (hn.trans (Nat.le_self_pow (by decide) L))
    _ = _ := by rw [← pow_add]

/-- 用同一个目标指数 t 统一两种能量来源。 -/
theorem power_price (hn : 2 ≤ L) (hb : 2*b+1 ≤ L) (hk : k+1 ≤ L)
    (h₁ : 3*a+4*r+4*(b+k) ≤ 4*t) (h₂ : 3*a+5*r+2*(b+k) ≤ 4*t) :
    L*𝓺^(3*a+4*r) * meanCost L r b k ≤ L^12 * 𝓺^(4*t) := by
  calc
    _ = L^2 * 𝓺^(3*a+4*r+4*(b+k)) +
        ((2*b+1)*L^5*(k+1)^4) * 𝓺^(3*a+5*r+2*(b+k)) := by
      rw [meanCost,show 3*a+5*r+2*(b+k)=3*a+4*r+2*(b+k)+r by omega,
        pow_add 𝓺 (3*a+4*r+2*(b+k)),pow_add 𝓺 (3*a+4*r) (2*(b+k)),
        pow_add 𝓺 (3*a+4*r) (4*(b+k))]
      ring
    _ ≤ (L^2 + (2*b+1)*L^5*(k+1)^4) * 𝓺^(4*t) := by
      rw [add_mul (L^2)]
      exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right order_pos h₁))
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right order_pos h₂))
    _ ≤ _ := Nat.mul_le_mul_right _ (leading_price hn hb hk)

/-- 两个指数不等式都成立时所有模数上的总模长。 -/
theorem packet_bound {z : Poly → ℂ} (hs : S ⊆ monics r)
    (hp : ∀ A ∈ S, Packet A a h b k C D (z A)) (hc : 0 ≤ C) (hd' : 0 ≤ D)
    (hb : DivisorBound N L) (hl : N+2 ≤ L)
    (hd : h+a ≤ N) (hr : h+a < r) (ht : k+3*b ≤ N) (hk : k ≤ b)
    (h₁ : 3*(a+h)+4*r+4*(b+k) ≤ 4*t) (h₂ : 3*(a+h)+5*r+2*(b+k) ≤ 4*t) :
    (∑ A ∈ S, ‖z A‖) ≤ C * D * (L:ℝ)^3 * (𝓺:ℝ)^t := by
  have hw : (L:ℝ)*(𝓺:ℝ)^(3*(a+h)+4*r)*meanCost L r b k ≤ L^12 * (𝓺:ℝ)^(4*t) := by
    exact_mod_cast power_price (L:=L) (by omega) (by omega) (by omega) h₁ h₂
  apply le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) (by positivity)
  refine (packet_mean hs hp hb hd hr ht hk).trans ?_
  calc
    _ = C^4 * D^4 * ((L:ℝ)*(𝓺:ℝ)^(3*(a+h)+4*r)*meanCost L r b k) := by ring
    _ ≤ C^4 * D^4 * (L^12 * (𝓺:ℝ)^(4*t)) :=
      mul_le_mul_of_nonneg_left hw (by positivity)
    _ = _ := by rw [mul_comm 4 t,pow_mul (𝓺:ℝ) t]; ring

end

end OddGoldbach.Pattern.Reciprocal

end PatternEdgeSavings

section PatternEdgeComplete

/-!
# 仿射窗口的倒数和估计

短窗口用互补窗口 Fourier 展开，所有系数的绝对值和为一。
长窗口可直接使用常数项估计。附加整除条件只改变窗口的基点与步长。
-/

open Finset Polynomial UniqueFactorizationMonoid
open scoped Classical

namespace OddGoldbach.Pattern.Reciprocal

noncomputable section

variable {R : Type} [CommRing R] [Fintype R] {u : R} {ψ : AddChar R ℂ} {L D : ℝ}

/-- 仿射变量代换不改变零频率完全和。 -/
theorem translate_wave (ψ : AddChar R ℂ) (b : R) (hu : IsUnit u) :
    (∑ z : R, wave ψ (b + u*z)) = complete ψ 0 := by
  have h := Equiv.sum_comp (hu.unit.mulLeft.trans (Equiv.addLeft b)) (wave ψ)
  change (∑ z : R, wave ψ (b+u*z)) = ∑ z : R, wave ψ z at h
  simpa only [complete,AddChar.zero_apply,mul_one] using h

/-- 仿射变量代换只改变线性频率和一个单位模长的常数相位。 -/
theorem Payment.translate (hp : Payment ψ L D) (b : R) (hu : IsUnit u)
    (φ : AddChar R ℂ) :
    ‖∑ z : R, wave ψ (b+u*z) * φ z‖ ≤ D * L := by
  let χ := φ.mulShift (Ring.inverse u)
  have h := Equiv.sum_comp (hu.unit.mulLeft.trans (Equiv.addLeft b)) (fun x => wave ψ x * χ x)
  change (∑ z : R, wave ψ (b+u*z) * χ (b+u*z)) = complete ψ χ at h
  have he (z : R) : χ (b+u*z) = χ b * φ z := by
    rw [AddChar.map_add_eq_mul]
    change χ b * φ (Ring.inverse u * (u*z)) = _
    rw [Ring.inverse_mul_cancel_left _ _ hu]
  simp only [he,← mul_assoc,mul_right_comm (wave ψ _) (χ b),← sum_mul] at h
  have hn := hp.general χ
  rw [← h,norm_mul,AddChar.norm_apply,mul_one] at hn
  exact hn

variable {A : Poly} {j : ℕ} [Fintype (AdjoinRoot A)] {ψ : AddChar (AdjoinRoot A) ℂ}
  {u : AdjoinRoot A}

/-- 短窗口上任意步长的局部和。 -/
theorem Payment.short (hp : Payment ψ L D) (hm : A.Monic) (hj : j ≤ A.natDegree)
    (b : AdjoinRoot A) (hu : IsUnit u) :
    ‖∑ x ∈ vectors j, wave ψ (b+u*AdjoinRoot.mk A x)‖ ≤ D * L := by
  have he := expand hm j (fun z => wave ψ (b+u*z))
  rw [Nat.sub_eq_zero_of_le hj,pow_zero,one_mul] at he
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ)<(𝓺:ℝ)^(A.natDegree-j))
  have hN : ‖(𝓺:ℂ)^(A.natDegree-j)‖ = (𝓺:ℝ)^(A.natDegree-j) := by simp
  rw [← hN,← norm_mul,he]
  refine (norm_sum_le _ _).trans ?_
  have hh (H : Poly) : ‖∑ z : AdjoinRoot A, wave ψ (b+u*z) *
      standard hm (z * AdjoinRoot.mk A H)‖ ≤ D*L := by
    simpa only [AddChar.mulShift_apply,mul_comm (AdjoinRoot.mk A H)]
      using hp.translate b hu ((standard hm).mulShift (AdjoinRoot.mk A H))
  exact (sum_le_sum fun H _ => hh H).trans (by
    rw [sum_const,nsmul_eq_mul,card_vectors,Nat.cast_pow,hN,mul_comm])

/-- 长窗口只留下常数频率。 -/
theorem Payment.long (hp : Payment ψ L D) (hm : A.Monic) (hj : A.natDegree ≤ j)
    (b : AdjoinRoot A) (hu : IsUnit u) :
    ‖∑ x ∈ vectors j, wave ψ (b+u*AdjoinRoot.mk A x)‖ ≤ D * (𝓺:ℝ)^(j-A.natDegree) := by
  rw [expand_long hm hj (fun z => wave ψ (b+u*z)),translate_wave ψ b hu,norm_mul,norm_pow,
    Complex.norm_natCast,mul_comm]
  exact mul_le_mul_of_nonneg_right hp.constant (by positivity)

/-- 在无平方模数和任意可逆相位系数下统一两个窗口。 -/
theorem inverse_sum (hm : A.Monic) (hs : (normalizedFactors A).Nodup) (H : Poly) (j : ℕ)
    (b : AdjoinRoot A) (hu : IsUnit u) {a : AdjoinRoot A} (ha : IsUnit a) :
    ‖∑ x ∈ vectors j, wave ((standard hm).mulShift (a * AdjoinRoot.mk A H))
          (b+u*AdjoinRoot.mk A x)‖ ≤
      charge A H * (2^(factors A).card * Real.sqrt ((𝓺:ℝ)^A.natDegree) + (𝓺:ℝ)^(j-A.natDegree)) := by
  have hp := pay_shift hm hs (primitive_scale (primitive_standard hm) ha) H
  rw [AddChar.mulShift_mulShift] at hp
  rcases le_total j A.natDegree with hj | hj
  · exact (hp.short hm hj b hu).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (charge_nonneg _ _))
  · exact (hp.long hm hj b hu).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (charge_nonneg _ _))

end

end OddGoldbach.Pattern.Reciprocal

end PatternEdgeComplete

section PatternEdgeCharge

/-!
# 对非零分子平均公因子费用

每个公因子的发生次数至多是窗口总数除以其范数。
零分子必须排除，尤其在因子次数不小于窗口宽度时。
-/

open Finset Polynomial
open scoped Classical

namespace OddGoldbach.Pattern.Reciprocal

open Critical

noncomputable section

variable {A B H Y : Poly} {j h : ℕ}

/-- 乘以一个固定非零多项式的费用在全部窗口上得到补偿。 -/
theorem cost_one (hm : A.Monic) (h : ℕ) :
    (∑ H ∈ live h, if A ∣ H then (𝓺:ℝ)^A.natDegree else 0) ≤ (𝓺:ℝ)^h := by
  by_cases hd : A.natDegree ≤ h
  · simp only [← sum_filter,sum_const,nsmul_eq_mul]
    have hk : ((live h).filter (fun H => A ∣ H)).card ≤ 𝓺^(h-A.natDegree) := by
      rw [← null_size hm]
      apply card_le_card
      intro H hH
      obtain ⟨hx,hy⟩ := mem_filter.mp hH
      exact mem_filter.mpr ⟨(mem_live.mp hx).2,AdjoinRoot.mk_eq_zero.mpr hy⟩
    have hr : (((live h).filter (fun H => A ∣ H)).card:ℝ) ≤ (𝓺:ℝ)^(h-A.natDegree) :=
      by exact_mod_cast hk
    exact (mul_le_mul_of_nonneg_right hr (by positivity : 0 ≤ (𝓺:ℝ)^A.natDegree)).trans_eq
      (by rw [← pow_add,Nat.sub_add_cancel hd])
  have he (H : Poly) (hH : H ∈ live h) : ¬A ∣ H := by
    obtain ⟨hne,hx⟩ := mem_live.mp hH
    exact fun hv => hd ((natDegree_le_of_dvd hv hne).trans (short_degree hx hne).le)
  rw [sum_eq_zero fun H hH => ite_eq_right (he H hH)]
  positivity

/-- 总费用至多为因子选择的个数乘以全窗口大小。 -/
theorem charge_sum (A : Poly) (h : ℕ) :
    (∑ H ∈ live h, charge A H) ≤ 2^(factors A).card * (𝓺:ℝ)^h := by
  unfold charge
  rw [sum_comm]
  refine (sum_le_sum fun S hS => cost_one (factor_choice_monic (mem_powerset.mp hS)) h).trans_eq ?_
  rw [sum_const,nsmul_eq_mul,card_powerset,Nat.cast_pow,Nat.cast_ofNat]

end

end OddGoldbach.Pattern.Reciprocal

end PatternEdgeCharge

end

section

/-!
Adapted for arbitrary finite fields of odd order from
Conjectures.Goldbach.FfsumMass.PatternEdgeConv in CGandGameEngineLearner/goldbach-proofs,
commit 275fa8c, under the Apache License, Version 2.0.
The analytic argument follows Sihan Chen,
Critical polynomials and factorization patterns,
https://hexagonmath.org/2612.01695v1, CC BY 4.0.
-/

open OddCarrier
variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]


section PatternEdgePhase

/-!
# 小盒权与倒数相位

非零频率部分的系数只依赖模数、分子和 Y 的联合标签。
这一层记录小盒权及其绝对值条件，并定义后续单变量与双变量的求和。
-/

open Finset Polynomial UniqueFactorizationMonoid
open scoped Classical

namespace OddGoldbach.Pattern.Reciprocal

open Critical

noncomputable section

variable {A T P Q H : Poly} {U V : Poly → ℂ} {d b h k n r N L s t : ℕ}
  {C D : ℝ} {S : Finset Poly}

/-- 首一模数上的标准特征，在无关的模数上任意延拓。 -/
def charAt (A : Poly) : AddChar (AdjoinRoot A) ℂ :=
  if hm : A.Monic then standard hm else 0

/-- 给定首一模数时特征本原。 -/
theorem charAt_primitive (ha : A.Monic) : (charAt A).IsPrimitive := by
  rw [charAt,dite_eq_left ha]
  exact primitive_standard ha

/-- 记录相位的单位乘数和小盒系数。 -/
structure Phase (T : Poly) where
  base : ∀ A : Poly, AdjoinRoot A
  weight : Poly → Poly → BoxData T 1 → ℂ

/-- 在指定模数族上可用的条件。 -/
structure Phase.Usable (p : Phase T) (S : Finset Poly) : Prop where
  unit : ∀ A ∈ S, IsUnit (p.base A)
  small : ∀ A ∈ S, ∀ H u, ‖p.weight A H u‖ ≤ 1

namespace Phase

variable (p : Phase T)

/-- 只包含倒数相位，分母非单位时取零。 -/
def inverse (A H Y : Poly) : ℂ :=
  wave ((charAt A).mulShift (p.base A * AdjoinRoot.mk A H)) (AdjoinRoot.mk A Y)

/-- 带小盒系数的相位。 -/
def term (A H Y : Poly) : ℂ := p.weight A H (digits T 1 Y) * p.inverse A H Y

/-- 固定 Y 次数的完整频率总和。 -/
def spectrum (A : Poly) (h d : ℕ) (U : Poly → ℂ) : ℂ :=
  ∑ H ∈ live h, ∑ Y ∈ monics d, U Y * p.term A H Y

/-- 展开 Y 的两个因子后得到的双线性和。 -/
def twin (A : Poly) (h d b : ℕ) (U V : Poly → ℂ) : ℂ :=
  ∑ H ∈ live h, ∑ P ∈ monics d, ∑ Q ∈ monics b, U P * V Q * p.term A H (P*Q)

/-- 两个因子及相应系数可以整体交换。 -/
theorem twin_swap (A : Poly) (h d b : ℕ) (U V : Poly → ℂ) :
    p.twin A h d b U V = p.twin A h b d V U := by
  unfold twin
  refine sum_congr rfl fun H _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun Q _ => sum_congr rfl fun P _ => ?_
  rw [mul_comm (U P),mul_comm P]

/-- 用于把伴随分子的一侧移入第一群体。 -/
theorem inverse_pair (A H : Poly) (hp : IsUnit (AdjoinRoot.mk A P))
    (hq : IsUnit (AdjoinRoot.mk A Q)) :
    p.inverse A H (P*Q) = (charAt A).mulShift (p.base A)
      (residue A (Q,1) * residue A (P,H)) := by
  have hm : Ring.inverse (AdjoinRoot.mk A P * AdjoinRoot.mk A Q) =
      Ring.inverse (AdjoinRoot.mk A P) * Ring.inverse (AdjoinRoot.mk A Q) := by
    rw [← mul_one (Ring.inverse _),Ring.inverse_mul_eq_iff_eq_mul _ _ _ (hp.mul hq)]
    rw [mul_mul_mul_comm,Ring.mul_inverse_cancel _ hp,Ring.mul_inverse_cancel _ hq,one_mul]
  rw [inverse,wave,map_mul,ite_eq_left (hp.mul hq),hm,
    AddChar.mulShift_apply,AddChar.mulShift_apply,residue,residue]
  simp only [map_one,one_mul]
  congr 1
  ring

/-- 非单位分母在求和中没有贡献。 -/
theorem term_vanish (A H : Poly) (hn : ¬(IsUnit (AdjoinRoot.mk A P) ∧
    IsUnit (AdjoinRoot.mk A Q))) : p.term A H (P*Q) = 0 := by
  rw [term,inverse,wave,map_mul,ite_eq_right (mt IsUnit.mul_iff.mp hn),mul_zero]

end Phase

/-- 双线性和交换两个群体后仍是同类和。 -/
theorem Packet.swap {z : ℂ} (hp : Packet A d h b k C D z) :
    Packet A b k d h D C z := by
  obtain ⟨ψ,hψ,u,v,hu,hv,rfl⟩ := hp
  refine ⟨ψ,hψ,v,u,hv,hu,?_⟩
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [mul_comm (u j),mul_comm (residue A i)]

end

end OddGoldbach.Pattern.Reciprocal

end PatternEdgePhase

section PatternEdgeSeparate

/-!
# 按第二因子的联合标签分离系数

固定第二因子 Q 的低位余类与最高一位之后，Y=P Q 的标签由 P 单独确定。
故小盒系数可全部并入分子 H 和第一个因子 P 的权重。
-/

open Finset Polynomial UniqueFactorizationMonoid
open scoped Classical

namespace OddGoldbach.Pattern.Reciprocal

open Critical

noncomputable section

variable {A T P Q H : Poly} {U V : Poly → ℂ} {d b h k n r N L s t : ℕ}
  {C D : ℝ} {S : Finset Poly}

/-- 分母与模数互素的一层。 -/
def unitsOf (A : Poly) (d : ℕ) : Finset Poly :=
  (monics d).filter fun P => IsUnit (AdjoinRoot.mk A P)

/-- 分母受限制，分子可任意选择。 -/
theorem available_prod (A : Poly) (d h : ℕ) :
    available A d h = unitsOf A d ×ˢ tops h := by
  ext i
  simp only [available,unitsOf,points,mem_filter,mem_product]
  tauto

/-- 有非零贡献的相位中，两侧都是单位。 -/
theorem Phase.units_twin (p : Phase T) (A : Poly) (h d b : ℕ) (U V : Poly → ℂ) :
    p.twin A h d b U V =
      ∑ H ∈ live h, ∑ P ∈ unitsOf A d, ∑ Q ∈ unitsOf A b, U P * V Q * p.term A H (P*Q) := by
  rw [twin]
  refine sum_congr rfl fun H _ => ?_
  rw [unitsOf,sum_filter]
  refine sum_congr rfl fun P _ => ?_
  split
  · rename_i hp
    rw [unitsOf,sum_filter]
    refine sum_congr rfl fun Q _ => ?_
    split
    · rfl
    · rename_i hn
      rw [p.term_vanish A H (Q:=Q) (P:=P) (fun h => hn h.2),mul_zero]
  · rename_i hn
    exact sum_eq_zero fun Q _ => by
      rw [p.term_vanish A H (Q:=Q) (P:=P) (fun h => hn h.1),mul_zero]

namespace Phase

variable (p : Phase T)

/-- 固定第二因子标签后的部分和。 -/
def panel (A : Poly) (h d b : ℕ) (U V : Poly → ℂ) (v : BoxData T 1) : ℂ :=
  ∑ H ∈ live h, ∑ P ∈ unitsOf A d, ∑ Q ∈ unitsOf A b,
    if digits T 1 Q = v then U P * V Q * p.term A H (P*Q) else 0

/-- 全部标签的部分和恢复双线性和。 -/
theorem panel_sum [Fintype (BoxData T 1)] (A : Poly) (h d b : ℕ) (U V : Poly → ℂ) :
    p.twin A h d b U V = ∑ v : BoxData T 1, p.panel A h d b U V v := by
  rw [p.units_twin]
  unfold panel
  rw [sum_comm (s := univ)]
  refine sum_congr rfl fun H _ => ?_
  rw [sum_comm (s := univ)]
  refine sum_congr rfl fun P _ => ?_
  rw [sum_comm (s := univ)]
  simp

variable {p}

/-- 固定标签后得到的正是双线性估计所需的形式。 -/
theorem packet_panel (hp : p.Usable S) (hA : A ∈ S) (ha : A.Monic)
    (hh : 0 < h) (hv : 0 ≤ D)
    (hU : ∀ X ∈ monics d, ‖U X‖ ≤ C) (hV : ∀ X ∈ monics b, ‖V X‖ ≤ D)
    (v : BoxData T 1) : Packet A d h b 0 C D (p.panel A h d b U V v) := by
  let u : Point → ℂ := fun i => U i.1 * p.weight A i.2 (digits T 1 i.1 * v)
  let w : Point → ℂ := fun i => if digits T 1 i.1 = v then V i.1 else 0
  refine ⟨_,primitive_scale (charAt_primitive ha) (hp.unit A hA),u,w,?_,?_,?_⟩
  · intro i hi
    rw [available_prod] at hi
    change ‖U i.1 * p.weight A i.2 (digits T 1 i.1*v)‖ ≤ _
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hp.small A hA _ _)).trans
      (hU _ (mem_filter.mp (mem_product.mp hi).1).1)
  · intro i hi
    rw [available_prod] at hi
    unfold w
    split
    · exact hV _ (mem_filter.mp (mem_product.mp hi).1).1
    · simpa using hv
  rw [panel,available_prod,available_prod,tops,ite_eq_right hh.ne',tops,ite_eq_left rfl,
    sum_product,sum_comm (s:=live h)]
  refine sum_congr rfl fun P hP => sum_congr rfl fun H _ => ?_
  rw [sum_product]
  refine sum_congr rfl fun Q hQ => ?_
  obtain ⟨hm,hp⟩ := mem_filter.mp hP
  obtain ⟨hn,hq⟩ := mem_filter.mp hQ
  rw [sum_singleton]
  dsimp only [u,w]
  split
  · rename_i hv
    rw [term,digits_mul _ _ (mem_monics.mp hm).1 (mem_monics.mp hn).1,hv,p.inverse_pair _ _ hp hq]
    ring
  · ring

end Phase

end

end OddGoldbach.Pattern.Reciprocal

end PatternEdgeSeparate

section PatternEdgeArc

/-!
# 两种分子归组的适用区间

分母因子长度为 d 和 b，分子窗口长度为 h。
较大的因子与分子归在左侧，或者较小的因子与分子归在右侧。
适当选择较小因子的临界点可使两段严格重叠。
-/

open Finset Polynomial UniqueFactorizationMonoid
open scoped Classical

namespace OddGoldbach.Pattern.Reciprocal

open Critical

noncomputable section

variable {A T P Q H : Poly} {U V : Poly → ℂ} {d b h k n r N L s t : ℕ}
  {C D : ℝ} {S : Finset Poly}

/-- 分子附于第一因子时，允许交换双线性估计中的左右群体。 -/
def Gate (N r h d b t : ℕ) : Prop :=
  (h+d ≤ N ∧ h+d < r ∧ 3*b ≤ N ∧
    3*(d+h)+4*r+4*b ≤ 4*t ∧ 3*(d+h)+5*r+2*b ≤ 4*t) ∨
  (b ≤ N ∧ b < r ∧ h+3*d ≤ N ∧ h ≤ d ∧
    3*b+4*r+4*(d+h) ≤ 4*t ∧ 3*b+5*r+2*(d+h) ≤ 4*t)

/-- 确保双线性估计和长变量完成同时适用的几何条件。 -/
structure Arc (N r n h s : ℕ) : Prop where
  extent : h+3*n ≤ N
  offset : r ≤ n+2
  left : 3*h + 2*n + 5 ≤ 3*r
  long : 6*h + 12*s + 12 ≤ n
  wide : 7*h + 8*s + r + 2 ≤ 2*n

/-- 若 d 为较短者，则可把分子分配给 b 侧，或交换后分配给 d 侧。 -/
theorem Arc.ordered (ha : Arc N r n h s) (hd : 3*d+2 ≥ n) (hb : d ≤ b)
    (he : d+b=n) : Gate N r h b d (r+n-s) ∨ Gate N r h d b (r+n-s) := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := ha
  by_cases hh : d+n ≥ r+3*h+4*s
  · exact Or.inl (Or.inl (by omega))
  · exact Or.inr (Or.inr (by omega))

/-- 无须预先指定哪一侧较短。 -/
theorem Arc.gate (ha : Arc N r n h s) (hd : 3*d+2 ≥ n) (hb : 3*b+2 ≥ n)
    (he : d+b=n) : Gate N r h d b (r+n-s) ∨ Gate N r h b d (r+n-s) := by
  rcases le_total d b with h|h
  · exact (ha.ordered hd h he).symm
  · exact ha.ordered hb h (by omega)

/-- 同一门槛涵盖频率窗口归于任一群体的情形。 -/
theorem gate_bound {z : Poly → ℂ} (hs : S ⊆ monics r)
    (hp : ∀ A ∈ S, Packet A d h b 0 C D (z A)) (hc : 0 ≤ C) (hd' : 0 ≤ D)
    (hb : DivisorBound N L) (hl : N+2 ≤ L) (hg : Gate N r h d b t) :
    (∑ A ∈ S, ‖z A‖) ≤ C * D * (L:ℝ)^3 * (𝓺:ℝ)^t := by
  rcases hg with ⟨h₁,h₂,h₃,h₄,h₅⟩|⟨h₁,h₂,h₃,h₄,h₅,h₆⟩
  · exact packet_bound hs hp hc hd' hb hl h₁ h₂ (by omega) (by omega) (by omega) (by omega)
  · rw [mul_comm C D]
    exact packet_bound hs (fun A hA => (hp A hA).swap) hd' hc hb hl
      (by omega) (by omega) h₃ h₄ (by omega) (by omega)

namespace Phase
variable {p : Phase T}

/-- 标签的个数是唯一剩余的拆分费用。 -/
theorem twin_bound (ht : T.Monic) (hs : S ⊆ monics r) (hp : p.Usable S)
    (hc : 0 ≤ C) (hd' : 0 ≤ D) (hb : DivisorBound N L) (hl : N+2 ≤ L)
    (hh : 0 < h) (hg : Gate N r h d b t)
    (hU : ∀ X ∈ monics d, ‖U X‖ ≤ C) (hV : ∀ X ∈ monics b, ‖V X‖ ≤ D) :
    (∑ A ∈ S, ‖p.twin A h d b U V‖) ≤
      (𝓺:ℝ)^(1+T.natDegree) * (C * D * (L:ℝ)^3 * (𝓺:ℝ)^t) := by
  let _ := tags ht 1
  have he (v : BoxData T 1) :
      (∑ A ∈ S, ‖p.panel A h d b U V v‖) ≤ C*D*(L:ℝ)^3*(𝓺:ℝ)^t :=
    gate_bound hs (fun A hA => packet_panel hp hA (mem_monics.mp (hs hA)).1
      hh hd' hU hV v) hc hd' hb hl hg
  simp only [p.panel_sum]
  refine (sum_le_sum fun _ _ => norm_sum_le _ _).trans ?_
  rw [sum_comm]
  exact (sum_le_sum fun v _ => he v).trans_eq (by
    rw [sum_const,nsmul_eq_mul,card_univ,← Nat.card_eq_fintype_card,digits_card ht,
      Nat.cast_pow])

/-- 落在中间三分之一区间的两个因子可获得统一节省。 -/
theorem middle (ht : T.Monic) (hs : S ⊆ monics r) (hp : p.Usable S)
    (hc : 0 ≤ C) (hd' : 0 ≤ D) (hb : DivisorBound N L) (hl : N+2 ≤ L)
    (hh : 0 < h) (ha : Arc N r n h s) (hd : 3*d+2 ≥ n) (hk : 3*b+2 ≥ n)
    (he : d+b=n) (hU : ∀ X ∈ monics d, ‖U X‖ ≤ C) (hV : ∀ X ∈ monics b, ‖V X‖ ≤ D) :
    (∑ A ∈ S, ‖p.twin A h d b U V‖) ≤
      (𝓺:ℝ)^(1+T.natDegree) * (C * D * (L:ℝ)^3 * (𝓺:ℝ)^(r+n-s)) := by
  rcases ha.gate hd hk he with hg|hg
  · exact twin_bound ht hs hp hc hd' hb hl hh hg hU hV
  · rw [mul_comm C D]
    simp only [p.twin_swap (h:=h) (d:=d) (b:=b) (U:=U) (V:=V)]
    exact twin_bound ht hs hp hd' hc hb hl hh hg hV hU

end Phase

end

end OddGoldbach.Pattern.Reciprocal

end PatternEdgeArc

section PatternEdgeBox

/-!
# 长变量的单盒完成

分出联合标签以后，长因子上只剩可逆的仿射平移。
在模数上完成倒数和，再对全部非零分子平均。素因子总数的损失
统一由短多项式的除数上界吸收，因而无须在每一行固定因子个数。
-/

open Finset Polynomial UniqueFactorizationMonoid
open scoped Classical

namespace OddGoldbach.Pattern.Reciprocal

open Critical

noncomputable section

variable {A T P Q H : Poly} {U V : Poly → ℂ} {d b h k n r N L s t : ℕ}
  {C D : ℝ} {S : Finset Poly}

/-- 任取不同素因子组成的乘积都是不同的首一除数。 -/
theorem support_bound (hm : A.Monic) (hd : A.natDegree ≤ N) (hb : DivisorBound N L) :
    2^(factors A).card ≤ L := by
  let f (U : Finset Poly) := U.val.prod
  let W := (factors A).powerset
  have hin : Set.InjOn f ↑W := by
    intro U hU V hV he
    exact (Degree.factors_choice (mem_powerset.mp hU)).symm.trans
      ((congrArg factors he).trans (Degree.factors_choice (mem_powerset.mp hV)))
  rw [← card_powerset, ← card_image_of_injOn hin]
  apply hb _ hm.ne_zero hd
  intro P hp
  obtain ⟨U,hU,rfl⟩ := mem_image.mp hp
  have hu := mem_powerset.mp hU
  have hle : U.val ≤ normalizedFactors A :=
    (Multiset.le_iff_subset U.nodup).mpr fun _ hp => Multiset.mem_toFinset.mp (hu hp)
  exact ⟨factor_choice_monic hu,(Multiset.prod_dvd_prod_of_le hle).trans
    (prod_normalizedFactors hm.ne_zero).dvd⟩

/-- 一次莫比乌斯分解所需的统一条件。 -/
structure Mission (T : Poly) (S : Finset Poly) (N L r n h s : ℕ) : Prop where
  arc : Arc N r n h s
  monic : T.Monic
  short : 1 + T.natDegree ≤ s
  bound : DivisorBound N L
  loss : N+2 ≤ L
  proper : ∀ A ∈ S, monicAt r A ∧ (normalizedFactors A).Nodup ∧ IsCoprime T A

/-- 模数族不会超过一个首一次数层。 -/
theorem Mission.subset (m : Mission T S N L r n h s) : S ⊆ monics r :=
  fun A hA => mem_monics.mpr (m.proper A hA).1

namespace Phase

variable {p : Phase T}

/-- 同一标签内，联合相位中的权重恒定，长因子可直接完成。 -/
theorem single (ht : T.Monic) (hp : p.Usable S) (hA : A ∈ S) (hm : A.Monic)
    (hs : (normalizedFactors A).Nodup) (hc : IsCoprime T A) (hu : P.Monic)
    (hj : 1+T.natDegree ≤ b) (v : BoxData T 1) (H : Poly) :
    ‖∑ Q ∈ box b v, p.term A H (P*Q)‖ ≤
      charge A H * (2^(factors A).card * Real.sqrt ((𝓺:ℝ)^A.natDegree) +
        (𝓺:ℝ)^(b-1-T.natDegree-A.natDegree)) := by
  let _ := residues hm
  by_cases hz : IsUnit (AdjoinRoot.mk A P)
  · have he : (∑ Q ∈ box b v, p.term A H (P*Q)) =
        p.weight A H (digits T 1 P*v) * ∑ Q ∈ box b v, p.inverse A H (P*Q) := by
      rw [mul_sum]
      refine sum_congr rfl fun Q hQ => ?_
      obtain ⟨hQ',hd⟩ := mem_box.mp hQ
      rw [term,digits_mul T 1 hu hQ'.1,hd]
    rw [he,norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) (hp.small A hA H _)).trans ?_
    rw [box_sum ht hj v (fun Q => p.inverse A H (P*Q))]
    conv_lhs => simp only [inverse,charAt,dite_eq_left hm,map_mul,map_add,mul_add,← mul_assoc]
    exact inverse_sum hm hs H _ _ (hz.mul (FqMonicThree.Jet.residue_isUnit _ _ _ hc))
      (hp.unit A hA)
  · rw [sum_eq_zero fun Q _ => p.term_vanish A H (Q:=Q) (P:=P) fun hh => hz hh.1,norm_zero]
    exact mul_nonneg (charge_nonneg _ _) (by positivity)

/-- 全部标签盒的代价由它们的总数控制。 -/
theorem single_all (ht : T.Monic) (hp : p.Usable S) (hA : A ∈ S) (hm : A.Monic)
    (hs : (normalizedFactors A).Nodup) (hc : IsCoprime T A) (hu : P.Monic)
    (hj : 1+T.natDegree ≤ b) (H : Poly) :
    ‖∑ Q ∈ monics b, p.term A H (P*Q)‖ ≤
      (𝓺:ℝ)^(1+T.natDegree) * (charge A H * (2^(factors A).card * Real.sqrt ((𝓺:ℝ)^A.natDegree) +
        (𝓺:ℝ)^(b-1-T.natDegree-A.natDegree))) := by
  let _ := tags ht 1
  rw [label_sum (A:=T) (j:=1) b]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun v _ => single ht hp hA hm hs hc hu hj v H).trans_eq ?_)
  rw [sum_const,nsmul_eq_mul,card_univ,← Nat.card_eq_fintype_card,digits_card ht,
    Nat.cast_pow]

end Phase

end

end OddGoldbach.Pattern.Reciprocal

end PatternEdgeBox

section PatternEdgeLong

/-!
# 长因子的估计

当带权因子次数不超过三分之一时，自由因子次数足够大。
对每个模数先用单盒估计，再依次求和带权因子、非零频率、模数。
长窗口和短窗口两项均由同一个目标幂次控制。
-/

open Finset Polynomial UniqueFactorizationMonoid
open scoped Classical

namespace OddGoldbach.Pattern.Reciprocal

open Critical

noncomputable section

variable {A T P Q H : Poly} {U V : Poly → ℂ} {d b h k n r N L s t : ℕ}
  {C D : ℝ} {S : Finset Poly}

/-- 在长因子区间，两个可能支配完全和的幂次都小于目标幂次。 -/
theorem Mission.kernel (m : Mission T S N L r n h s) (hd : 3*d ≤ n+2) (he : d+b=n)
    (hA : A ∈ S) :
    (∑ H ∈ live h, charge A H) *
      (2^(factors A).card * Real.sqrt ((𝓺:ℝ)^A.natDegree) + (𝓺:ℝ)^(b-1-T.natDegree-A.natDegree)) ≤
      (L:ℝ)^3 * (𝓺:ℝ)^(b-s) := by
  obtain ⟨ha,hb⟩ := (m.proper A hA).1
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := m.arc
  have hl := m.loss
  have hL : (2:ℝ)^(factors A).card ≤ L := by
    exact_mod_cast support_bound ha (by omega : A.natDegree ≤ N) m.bound
  have hch := (charge_sum A h).trans (mul_le_mul_of_nonneg_right hL (by positivity))
  have hsq : Real.sqrt ((𝓺:ℝ)^A.natDegree) ≤ (𝓺:ℝ)^(b-h-s) := by
    apply Real.sqrt_le_iff.mpr
    rw [← pow_mul]
    exact ⟨by positivity,pow_le_pow_right₀ order_gt_one_real.le (by omega)⟩
  have hh : (𝓺:ℝ)^(b-1-T.natDegree-A.natDegree) ≤ (𝓺:ℝ)^(b-h-s) :=
    pow_le_pow_right₀ order_gt_one_real.le (by omega)
  refine (mul_le_mul hch (add_le_add (mul_le_mul hL hsq (by positivity) (by positivity)) hh)
    (by positivity) (by positivity)).trans ?_
  have h2 : (2:ℝ) ≤ L := by exact_mod_cast (show 2 ≤ L by omega)
  calc
    _ = ((L:ℝ)*(L+1)) * ((𝓺:ℝ)^h * (𝓺:ℝ)^(b-h-s)) := by ring
    _ ≤ (L:ℝ)^3 * (𝓺:ℝ)^(b-s) := by
      rw [← pow_add,show h+(b-h-s)=b-s by omega]
      exact mul_le_mul_of_nonneg_right (by
        rw [pow_succ, mul_comm ((L:ℝ)^2)]
        exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)) (by positivity)

namespace Phase

variable {p : Phase T}

/-- 固定模数时，先对自由因子完成，带权短因子和非零分子付绝对值。 -/
theorem long_one (m : Mission T S N L r n h s) (hp : p.Usable S) (hA : A ∈ S)
    (hc : 0 ≤ C) (hd : 3*d ≤ n+2) (he : d+b=n) (hU : ∀ X ∈ monics d, ‖U X‖ ≤ C) :
    ‖p.twin A h d b U (fun _ => 1)‖ ≤
      (𝓺:ℝ)^(1+T.natDegree) * (C * (L:ℝ)^3 * (𝓺:ℝ)^(n-s)) := by
  obtain ⟨⟨ha,_⟩,hs,hc'⟩ := m.proper A hA
  have h₁ := m.short
  have h₂ := m.arc.long
  have hj : 1+T.natDegree ≤ b := by omega
  let W := 2^(factors A).card * Real.sqrt ((𝓺:ℝ)^A.natDegree) +
      (𝓺:ℝ)^(b-1-T.natDegree-A.natDegree)
  have ho (H : Poly) (P : Poly) (hP : P ∈ monics d) :
      ‖∑ Q ∈ monics b, U P * 1 * p.term A H (P*Q)‖ ≤
        C*((𝓺:ℝ)^(1+T.natDegree) * (charge A H * W)) := by
    simp only [mul_one,← mul_sum,norm_mul]
    exact mul_le_mul (hU P hP) (single_all m.monic hp hA ha hs hc'
      (mem_monics.mp hP).1 hj H) (norm_nonneg _) hc
  unfold twin
  refine (norm_sum_le _ _).trans ((sum_le_sum fun H _ =>
    (norm_sum_le _ _).trans (sum_le_sum fun P hP => ho H P hP)).trans ?_)
  simp only [sum_const,nsmul_eq_mul,card_monics,Nat.cast_pow,← mul_sum,← sum_mul]
  calc
    _ ≤ (𝓺:ℝ)^d * (C * ((𝓺:ℝ)^(1+T.natDegree) * ((L:ℝ)^3 * (𝓺:ℝ)^(b-s)))) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (m.kernel hd he hA) (by positivity)) hc) (by positivity)
    _ = _ := by rw [show n-s=d+(b-s) by omega,pow_add (𝓺:ℝ) d]; ring

/-- 长因子范围的统一模数平均估计。 -/
theorem long (m : Mission T S N L r n h s) (hp : p.Usable S)
    (hc : 0 ≤ C) (hd : 3*d ≤ n+2) (he : d+b=n) (hU : ∀ X ∈ monics d, ‖U X‖ ≤ C) :
    (∑ A ∈ S, ‖p.twin A h d b U (fun _ => 1)‖) ≤
      (𝓺:ℝ)^(1+T.natDegree) * (C * (L:ℝ)^3 * (𝓺:ℝ)^(r+n-s)) := by
  have h₁ := m.arc.long
  refine (sum_le_sum fun A hA => long_one m hp hA hc hd he hU).trans ?_
  rw [sum_const,nsmul_eq_mul]
  have hs : (S.card:ℝ) ≤ (𝓺:ℝ)^r := by
    exact_mod_cast (card_le_card m.subset).trans_eq (card_monics r)
  refine (mul_le_mul_of_nonneg_right hs (by positivity)).trans_eq ?_
  rw [show r+n-s=r+(n-s) by omega,pow_add (𝓺:ℝ) r]
  ring

end Phase

end

end OddGoldbach.Pattern.Reciprocal

end PatternEdgeLong

section PatternEdgeConv

/-!
# 首一多项式上的卷积

以固定乘积的首一除子枚举一切分解。对指定次数层求和后可以先选第一因子
及其次数，再选余因子。固定乘积下的二重除子和另有两种展开，用来交换
带符号因子以及重新组合两个短变量。
-/

open Finset Polynomial UniqueFactorizationMonoid
open scoped Classical

namespace OddGoldbach.Pattern.Reciprocal

open Critical

noncomputable section

variable {A T P Q H : Poly} {U V : Poly → ℂ} {d b h k n r N L s t : ℕ}
  {C D : ℝ} {S : Finset Poly}

/-- 多项式的全部首一除子。仅在非零输入上使用。 -/
def divs (A : Poly) := (parts (A.natDegree+1)).filter fun D => D ∣ A

/-- 除子次数上界自动满足。 -/
theorem mem_divs (hm : A.Monic) : P ∈ divs A ↔ P.Monic ∧ P ∣ A := by
  simp only [divs,mem_filter,mem_parts]
  exact ⟨fun h => ⟨h.1.1,h.2⟩, fun h => ⟨⟨h.1,Nat.lt_succ_of_le
    (natDegree_le_of_dvd h.2 hm.ne_zero)⟩,h.2⟩⟩

/-- 余因子仍首一，且乘回去恢复原多项式。 -/
theorem relation (hm : A.Monic) (hd : P ∈ divs A) :
    P.Monic ∧ (A /ₘ P).Monic ∧ P * (A /ₘ P) = A := by
  obtain ⟨hp,Q,rfl⟩ := (mem_divs hm).mp hd
  rw [mul_divByMonic_cancel_left Q hp]
  exact ⟨hp,hp.of_mul_monic_left hm,rfl⟩

/-- 固定次数中的首一倍数按自由的首一余因子重标。 -/
theorem multiples {M : Type} [AddCommMonoid M] (hp : monicAt d P) (hd : d ≤ n)
    (f : Poly → M) :
    (∑ X ∈ (monics n).filter (fun X => P ∣ X), f X) =
      ∑ Y ∈ monics (n-d), f (P*Y) := by
  obtain ⟨hm,he⟩ := hp
  symm
  refine sum_bij (fun Y _ => P*Y) ?_ (fun _ _ _ _ h => mul_left_cancel₀ hm.ne_zero h)
    ?_ (fun _ _ => rfl)
  · intro Y hY
    obtain ⟨hy,hj⟩ := mem_monics.mp hY
    exact mem_filter.mpr ⟨mem_monics.mpr ⟨hm.mul hy,by rw [natDegree_mul hm.ne_zero hy.ne_zero,
      he,hj,Nat.add_sub_of_le hd]⟩,dvd_mul_right _ _⟩
  · intro X hx
    obtain ⟨hx,Y,rfl⟩ := mem_filter.mp hx
    obtain ⟨hh,hj⟩ := mem_monics.mp hx
    have hy := hm.of_mul_monic_left hh
    rw [natDegree_mul hm.ne_zero hy.ne_zero,he] at hj
    exact ⟨Y,mem_monics.mpr ⟨hy,by omega⟩,rfl⟩

/-- 首一多项式上的加权卷积。 -/
def mix (U V : Poly → ℂ) (A : Poly) := ∑ P ∈ divs A, U P * V (A /ₘ P)

/-- 对卷积系数的平凡估计只损失除子函数。 -/
theorem mix_bound (ha : A.Monic) (hn : A.natDegree ≤ N) (hb : DivisorBound N L)
    (hu : ∀ X, ‖U X‖ ≤ 1) (hv : ∀ X, ‖V X‖ ≤ 1) :
    ‖mix U V A‖ ≤ L := by
  refine (norm_sum_le _ _).trans ?_
  have hc := hb A ha.ne_zero hn (divs A) fun _ h => (mem_divs ha).mp h
  refine (sum_le_sum fun P _ => ?_).trans (b := ∑ _ ∈ divs A, (1:ℝ)) ?_
  · rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hu P)).trans (hv _)
  · simpa using (show ((divs A).card:ℝ) ≤ L by exact_mod_cast hc)

/-- 先枚举乘积再枚举除子，等同于先枚举两个因子及其次数。 -/
theorem grade_mix (U V W : Poly → ℂ) (n : ℕ) :
    (∑ X ∈ monics n, mix U V X * W X) =
      ∑ d ∈ range (n+1), ∑ P ∈ monics d, ∑ Q ∈ monics (n-d), U P * V Q * W (P*Q) := by
  have decomp (X : Poly) (hx : X ∈ monics n) :
      mix U V X * W X = ∑ d ∈ range (n+1), ∑ P ∈ monics d,
        if P ∣ X then U P * V (X /ₘ P) * W X else 0 := by
    obtain ⟨hm,he⟩ := mem_monics.mp hx
    have hde (P : Poly) (hp : P ∈ divs X) : P.natDegree ∈ range (n+1) :=
      mem_range.mpr (Nat.lt_succ_of_le ((natDegree_le_of_dvd ((mem_divs hm).mp hp).2
        hm.ne_zero).trans he.le))
    rw [mix,sum_mul,← sum_fiberwise_of_maps_to (g:=fun P : Poly => P.natDegree) hde]
    refine sum_congr rfl fun d _ => ?_
    rw [← sum_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext P
    simp only [mem_filter,mem_divs hm,mem_monics]
    tauto
  rw [sum_congr rfl decomp,sum_comm]
  refine sum_congr rfl fun d hd => ?_
  rw [sum_comm]
  refine sum_congr rfl fun P hP => ?_
  rw [← sum_filter,multiples (mem_monics.mp hP) (Nat.le_of_lt_succ (mem_range.mp hd))]
  simp only [mul_divByMonic_cancel_left _ (mem_monics.mp hP).1]

end

end OddGoldbach.Pattern.Reciprocal

end PatternEdgeConv

end
