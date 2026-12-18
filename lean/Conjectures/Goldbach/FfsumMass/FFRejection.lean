import Conjectures.Goldbach.FfsumMass.CriticalEnergy
import Conjectures.Goldbach.FfsumMass.CriticalBilinear
import Conjectures.Goldbach.FfsumMass.FFRoughTools
import Conjectures.Goldbach.FfsumMass.FFScreenError

section CriticalSlack

/-!
# 失平衡类中首一元素的个数

普通平衡窗口的精确大小只在自由长度达到亏损时直接可用。
若自由长度 w 不及亏损 e，就扩展到 e，再用一个次数落在
[b+w,b+w+2] 的同余解沿三次幂方向填入新位置。
每增三位至少有一位是独立自由的，故点数只损失约三分之二的亏损，
足以配合失平衡类数目的全部亏损节省。
-/

open Polynomial Finset
open scoped Classical

namespace FFSum.Critical

noncomputable section

variable {B u v f g : Poly} {w e k h l : ℕ}

/-- 同余条件的两侧可交换。 -/
theorem dual.symm (hd : dual B u v) : dual B v u := by
  unfold dual
  rw [add_comm]
  exact hd

/-- 首一同余类，参数是超过分母次数的长度。 -/
def monicJet (B u : Poly) (w : ℕ) :=
  (monics (B.natDegree+w)).filter (jet B u)

/-- 首一同余类的成员判据。 -/
theorem mem_monicJet : f ∈ monicJet B u w ↔ monicAt (B.natDegree+w) f ∧ jet B u f := by
  rw [monicJet,mem_filter,mem_monics]
  rfl

/-- 有一个首一代表元后，整个同余类为低次窗口的平移。 -/
theorem monic_jet_translation (hf : f ∈ monicJet B u w) :
    (monicJet B u w).card = (jetBox B u (B.natDegree+w)).card := by
  obtain ⟨hm,hj⟩ := mem_monicJet.mp hf
  apply card_bij' (fun g _ => g-f) (fun t _ => f+t)
  · intro g hg
    obtain ⟨hg,hg'⟩ := mem_monicJet.mp hg
    exact mem_jetBox.mpr ⟨mem_vectors.mpr (diff_degree hg hm),hg'.sub hj⟩
  · intro t ht
    obtain ⟨ht,ht'⟩ := mem_jetBox.mp ht
    exact mem_monicJet.mpr ⟨monicAt_add hm (mem_vectors.mp ht),hj.add ht'⟩
  · exact fun _ _ => add_sub_cancel _ _
  · exact fun _ _ => add_sub_cancel_left _ _

/-- 空首一类当然也不超过低次窗口大小。 -/
theorem monic_jet_le (B u : Poly) (w : ℕ) :
    (monicJet B u w).card ≤ (jetBox B u (B.natDegree+w)).card := by
  by_cases h : (monicJet B u w).Nonempty
  · obtain ⟨_,hf⟩ := h
    exact (monic_jet_translation hf).le
  · rw [not_nonempty_iff_eq_empty.mp h,card_empty]
    exact Nat.zero_le _

/-- 平衡时可以指定一个首一高位再作低位修正，故首一类恰有 3^w 个元素。 -/
theorem monic_jet_size (hm : B.Monic) (hs : Squarefree B) (hd : dual B u v)
    (hv : Balanced B v e) (he : e ≤ w) :
    (monicJet B u w).card = 3^w := by
  obtain ⟨t,ht,hj⟩ := jet_origin hm hs hd.symm hv he (isCoprime_one_right)
    (X^(B.natDegree+w))
  rw [one_pow,one_mul] at hj
  have hx : monicAt (B.natDegree+w) (X^(B.natDegree+w)) := ⟨monic_X_pow _,natDegree_X_pow _⟩
  have ht' := mem_monicJet.mpr ⟨monicAt_add hx (mem_vectors.mp ht),hj⟩
  exact (monic_jet_translation ht').trans (jet_size hm hs hd.symm hv he)

/-- 三个最低次数的指标上界保证至少一个不超过 b。 -/
theorem small_jet (hm : B.Monic) (u : Poly) :
    ∃ g, jet B u g ∧ g ≠ 0 ∧ g.natDegree ≤ B.natDegree := by
  obtain ⟨U,hU⟩ := minimal_exists hm u
  have h : ∃ i, (U i).natDegree ≤ B.natDegree := by
    by_contra! he
    have ht := hU.degree_total hm
    rw [Fin.sum_univ_three] at ht
    have h₀ := he 0
    have h₁ := he 1
    have h₂ := he 2
    have ha := hU.residue 0
    have hb := hU.residue 1
    omega
  obtain ⟨i,hi⟩ := h
  exact ⟨U i,hU.congr i,(hU.monic i).ne_zero,hi⟩

/-- 在任意不小于 b 的位置开始，总能在三位内找到一个非零解的首项。 -/
theorem nearby_jet (hm : B.Monic) (u : Poly) (hl : B.natDegree ≤ h) :
    ∃ g, jet B u g ∧ g ≠ 0 ∧ h ≤ g.natDegree ∧ g.natDegree ≤ h+2 := by
  obtain ⟨f,hf,hf0,ht⟩ := small_jet hm u
  let a := (h-f.natDegree+2)/3
  have hx := pow_ne_zero 3 (monic_X_pow (R := ZMod 3) a).ne_zero
  refine ⟨f*(X^a)^3,hf.mul_cube _,mul_ne_zero hf0 hx,?_⟩
  rw [natDegree_mul hf0 hx,natDegree_pow,natDegree_X_pow]
  unfold a
  omega

/-- 扩展窗口中补上的高位不能与原窗口抵消。 -/
theorem high_injective (hg : g ≠ 0) (hl : h ≤ g.natDegree)
    {a b p q : Poly} (ha : a ∈ vectors h) (hb : b ∈ vectors h)
    (he : a+g*p^3 = b+g*q^3) : a = b ∧ p = q := by
  have heq : a-b = g*(q-p)^3 := by
    rw [sub_pow_char]
    linear_combination he
  have hp : q-p = 0 := by
    by_contra hne
    have ht := vector_sub ha hb
    rw [heq] at ht
    have hdeg := short_degree ht (mul_ne_zero hg (pow_ne_zero _ hne))
    rw [natDegree_mul hg (pow_ne_zero _ hne)] at hdeg
    omega
  rw [hp,zero_pow (by decide : 3 ≠ 0),mul_zero] at heq
  exact ⟨sub_eq_zero.mp heq,(sub_eq_zero.mp hp).symm⟩

/-- 向量窗口每延长三位，至少增加一个独立三元系数。 -/
theorem grow_jet (hm : B.Monic) (u : Poly) (hl : B.natDegree ≤ h) (hk : h+3*k ≤ l) :
    (jetBox B u h).card * 3^k ≤ (jetBox B u l).card := by
  obtain ⟨g,hg,hg0,hg₁,hg₂⟩ := nearby_jet hm u hl
  rw [← card_vectors,← card_product]
  apply card_le_card_of_injOn (fun t : Poly × Poly => t.1+g*t.2^3)
  · intro t ht
    obtain ⟨ha,hp⟩ := mem_product.mp ht
    obtain ⟨ha,hj⟩ := mem_jetBox.mp ha
    apply mem_jetBox.mpr
    refine ⟨vector_add (mem_vectors.mpr ((mem_vectors.mp ha).trans_le ?_)) ?_,hj.add (hg.mul_cube _)⟩
    · exact_mod_cast (show h ≤ l by omega)
    · by_cases h0 : t.2 = 0
      · rw [h0,zero_pow (by decide : 3 ≠ 0),mul_zero,mem_vectors,degree_zero]
        exact WithBot.bot_lt_coe _
      have ht₂ := short_degree hp h0
      rw [mem_vectors,degree_eq_natDegree (mul_ne_zero hg0 (pow_ne_zero _ h0)),
        natDegree_mul hg0 (pow_ne_zero _ h0),natDegree_pow]
      norm_cast
      omega
  · intro a ha b hb he
    have ht := high_injective hg0 hg₁ (mem_jetBox.mp (mem_product.mp ha).1).1
      (mem_jetBox.mp (mem_product.mp hb).1).1 he
    exact Prod.ext ht.1 ht.2

/-- 此界对所有长度成立，不再要求 w 至少为 e。 -/
theorem monic_jet_bound (hm : B.Monic) (hs : Squarefree B) (hd : dual B u v)
    (hv : Balanced B v e) (w : ℕ) :
    (monicJet B u w).card ≤ 3^(max e w - (e-w)/3) := by
  have h := grow_jet hm u (Nat.le_add_right B.natDegree w)
    (by omega : B.natDegree+w+3*((e-w)/3) ≤ B.natDegree+max e w)
  rw [jet_size hm hs hd.symm hv (le_max_left e w)] at h
  apply (monic_jet_le B u w).trans
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < 3^((e-w)/3))
  rw [← pow_add,Nat.sub_add_cancel (by omega : (e-w)/3 ≤ max e w)]
  exact h

end
end FFSum.Critical

end CriticalSlack

section CriticalExceptional

/-!
# 失去平衡的一阶同余类

若某个非零低次 f 满足导数同余，取 G 为 f 与 B 的首一最大公因子。
一方面 G² 必整除 f，另一方面固定 f 后同余参数至多有 3^deg G 种。
按 G 分层即得失去平衡类的总数。这里允许 n 为零。
-/

open Polynomial Finset
open scoped Classical

namespace FFSum.Critical

noncomputable section

variable {B u v f G : Poly} {n e : ℕ}

/-- 在右边零点处模平方消失。此处只需 G 是 B 与 f 的公共因子。 -/
theorem common_square (hs : Squarefree B) (hg : G ∣ B) (hf : G ∣ f)
    (hj : jet B u f) : G^2 ∣ f := by
  have hd : G ∣ derivative f := by
    have ht := dvd_add (hg.trans hj) (dvd_mul_of_dvd_right hf u)
    simpa only [sub_add_cancel] using ht
  have hc : IsCoprime G (derivative G) :=
    PerfectField.separable_iff_squarefree.mpr (hs.squarefree_of_dvd hg)
  obtain ⟨g,rfl⟩ := hf
  rw [derivative_mul] at hd
  have h := hc.dvd_of_dvd_mul_left ((dvd_add_left (dvd_mul_right _ _)).mp hd)
  rw [pow_two]
  exact mul_dvd_mul_left _ h

/-- 最大公因子的贝祖表达给出两个可行参数之差的必要条件。 -/
theorem difference_multiple (hu : jet B u f) (hv : jet B v f) :
    B ∣ GCDMonoid.gcd B f * (u-v) := by
  have hd : B ∣ f*(u-v) := by
    rw [show f*(u-v) = (derivative f-v*f)-(derivative f-u*f) by ring]
    exact dvd_sub hv hu
  let d := EuclideanDomain.gcd B f
  have hg : d ∣ GCDMonoid.gcd B f := GCDMonoid.dvd_gcd
    (EuclideanDomain.gcd_dvd_left _ _) (EuclideanDomain.gcd_dvd_right _ _)
  obtain ⟨a,ha⟩ := hg
  rw [ha,mul_right_comm]
  unfold d
  rw [EuclideanDomain.gcd_eq_gcd_ab,add_mul,
    mul_right_comm f]
  exact dvd_mul_of_dvd_left (dvd_add (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
    (dvd_mul_of_dvd_left hd _)) _

/-- 固定 f 时，按 G*(u−v)/B 编码所有解参数，商的次数严格小于 deg G。 -/
theorem parameters_count (hb : B ≠ 0) (hg : GCDMonoid.gcd B f = G)
    (T : Finset Poly) (ht : ∀ u ∈ T, u ∈ vectors B.natDegree ∧ jet B u f) :
    T.card ≤ 3^G.natDegree := by
  by_cases h : T.Nonempty
  · obtain ⟨v,hv⟩ := h
    have hG : G ≠ 0 := by
      intro he
      have hd : G ∣ B := hg ▸ (GCDMonoid.gcd_dvd_left B f)
      exact hb (zero_dvd_iff.mp (he ▸ hd))
    choose! q hq using fun u hu => (show B ∣ G*(u-v) from
      hg ▸ difference_multiple (ht u hu).2 (ht v hv).2)
    rw [← card_vectors]
    apply card_le_card_of_injOn q
    · intro u hu
      change q u ∈ vectors G.natDegree
      rw [← vector_mul hb,← hq u hu,add_comm B.natDegree,vector_mul hG]
      exact vector_sub (ht _ hu).1 (ht _ hv).1
    · intro x hx y hy he
      have hxy : x-v = y-v := mul_left_cancel₀ hG (by rw [hq x hx,hq y hy,he])
      exact sub_left_inj.mp hxy
  · rw [not_nonempty_iff_eq_empty.mp h,card_empty]
    exact Nat.zero_le _

/-- B 的全部首一因子。 -/
def monicDivs (B : Poly) :=
  (vectors (B.natDegree+1)).filter fun G => G.Monic ∧ G ∣ B

/-- 非零分母的首一因子总在上述有限集内。 -/
theorem mem_monicDivs (hb : B ≠ 0) :
    G ∈ monicDivs B ↔ G.Monic ∧ G ∣ B := by
  rw [monicDivs,mem_filter]
  apply and_iff_right_of_imp
  rintro ⟨hm,hg⟩
  rw [mem_vectors,degree_eq_natDegree hm.ne_zero]
  exact_mod_cast Nat.lt_succ_of_le (natDegree_le_of_dvd hg hb)

/-- 有非零低次解的一阶同余类，参数取标准余数。 -/
def shortClasses (B : Poly) (n : ℕ) :=
  (vectors B.natDegree).filter fun u => ∃ f ∈ vectors n, f ≠ 0 ∧ jet B u f

/-- 每个给定 G 的类集合。 -/
def shortLayer (B G : Poly) (n : ℕ) :=
  (vectors B.natDegree).filter fun u => ∃ f ∈ vectors n,
    f ≠ 0 ∧ jet B u f ∧ GCDMonoid.gcd B f = G

/-- 固定 G 后，公共平方因子的两个次数损失补足了参数的一个次数增长。 -/
theorem short_layer_count (hb : B ≠ 0) (hs : Squarefree B)
    (hm : G.Monic) (hg : G ∣ B) (n : ℕ) :
    (shortLayer B G n).card ≤ 3^n := by
  by_cases h : (shortLayer B G n).Nonempty
  · have he : 2*G.natDegree ≤ n := by
      obtain ⟨u,hu⟩ := h
      obtain ⟨_,f,hf,hn,hj,he⟩ := mem_filter.mp hu
      have hgf : G ∣ f := he ▸ GCDMonoid.gcd_dvd_right B f
      have hl := (natDegree_le_of_dvd (common_square hs hg hgf hj) hn).trans
        (short_degree hf hn).le
      rwa [natDegree_pow] at hl
    let T := fun t : Poly => (vectors B.natDegree).filter fun u =>
      jet B u (G^2*t) ∧ GCDMonoid.gcd B (G^2*t) = G
    have hsub : shortLayer B G n ⊆ (vectors (n-2*G.natDegree)).biUnion T := by
      intro u hu
      obtain ⟨hv,f,hf,_,hj,heq⟩ := mem_filter.mp hu
      have hgf : G ∣ f := heq ▸ GCDMonoid.gcd_dvd_right B f
      obtain ⟨t,rfl⟩ := common_square hs hg hgf hj
      refine mem_biUnion.mpr ⟨t,?_,mem_filter.mpr ⟨hv,hj,heq⟩⟩
      have hle : (G^2).natDegree ≤ n := by rw [natDegree_pow]; exact he
      have ht := (small_mul_iff (G := t) (pow_ne_zero 2 hm.ne_zero) hle).mp (mem_vectors.mp hf)
      rw [natDegree_pow] at ht
      exact mem_vectors.mpr ht
    have hcnt (t : Poly) (_ : t ∈ vectors (n-2*G.natDegree)) : (T t).card ≤ 3^G.natDegree := by
      by_cases ht : (T t).Nonempty
      · obtain ⟨u,hu⟩ := ht
        exact parameters_count hb (mem_filter.mp hu).2.2 _ (fun _ hv =>
          ⟨(mem_filter.mp hv).1,(mem_filter.mp hv).2.1⟩)
      · rw [not_nonempty_iff_eq_empty.mp ht,card_empty]
        exact Nat.zero_le _
    refine ((card_le_card hsub).trans (card_biUnion_le_card_mul _ _ _ hcnt)).trans ?_
    rw [card_vectors,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · rw [not_nonempty_iff_eq_empty.mp h,card_empty]
    exact Nat.zero_le _

/-- 按最大公因子分层后得到短解类的总数上界。 -/
theorem short_classes_count (hb : B ≠ 0) (hs : Squarefree B) (n : ℕ) :
    (shortClasses B n).card ≤ (monicDivs B).card * 3^n := by
  have hsub : shortClasses B n ⊆ (monicDivs B).biUnion (fun G => shortLayer B G n) := by
    intro u hu
    obtain ⟨hv,f,hf,hn,hj⟩ := mem_filter.mp hu
    have hd := GCDMonoid.gcd_dvd_left B f
    have hne : GCDMonoid.gcd B f ≠ 0 := fun h => hb (zero_dvd_iff.mp (h ▸ hd))
    have hm := (normalize_eq_self_iff_monic hne).mp (normalize_gcd B f)
    exact mem_biUnion.mpr ⟨_,(mem_monicDivs hb).mpr ⟨hm,hd⟩,
      mem_filter.mpr ⟨hv,f,hf,hn,hj,rfl⟩⟩
  exact (card_le_card hsub).trans (card_biUnion_le_card_mul _ _ _ fun _ hg =>
    short_layer_count hb hs ((mem_monicDivs hb).mp hg).1 ((mem_monicDivs hb).mp hg).2 n)

/-- 平衡阈值 e 的失败等价于存在次数严格小于 b−e 的非零解。 -/
theorem unbalanced_iff (hu : u ∈ vectors B.natDegree) :
    ¬Balanced B u e ↔ u ∈ shortClasses B (B.natDegree-e) := by
  rw [shortClasses,mem_filter,and_iff_right hu]
  unfold Balanced
  push Not
  refine ⟨fun ⟨f,hj,hf,hl⟩ => ⟨f,?_,hf,hj⟩,fun ⟨f,ht,hf,hj⟩ => ⟨f,hj,hf,?_⟩⟩
  · rw [mem_vectors,degree_eq_natDegree hf]
    exact_mod_cast (show f.natDegree < B.natDegree-e by omega)
  · have := short_degree ht hf
    omega

end
end FFSum.Critical

end CriticalExceptional

section CriticalImbalance

/-!
# 失平衡参数所含的全部首一元素

按左右格中最大的最低次数亏损分层。第 j 层的参数数目损失 j 位，
每个参数的首一元素数至多增加约 2j/3 位。两者相消后还剩约 j/3 位
节省。因此丢弃失平衡类不需要再对普通首一多项式作特征和估计。
-/

open Polynomial Finset
open scoped Classical

namespace FFSum.Critical

noncomputable section

variable {B t u : Poly} {e j w : ℕ}

/-- 取一次标准余数即可让对偶变换在整个余数窗口内实施。 -/
theorem dual_center (hm : B.Monic) (hs : Squarefree B) :
    ∃ t ∈ vectors B.natDegree, dual B 0 t := by
  obtain ⟨v,hv⟩ := dual_exists hs 0
  have hlt := (degree_mod_lt v hm.ne_zero).trans_le (degree_eq_natDegree hm.ne_zero).le
  refine ⟨v % B,mem_vectors.mpr hlt,?_⟩
  obtain ⟨a,ha⟩ := hv
  refine ⟨a + derivative B*(v/B),?_⟩
  linear_combination ha - derivative B*(EuclideanDomain.mod_add_div v B)

/-- 对偶参数可用同一个中心 t 减去当前的参数。 -/
theorem dual.partner (ht : dual B 0 t) (u : Poly) : dual B u (t-u) := by
  unfold dual at ht ⊢
  rw [add_sub_cancel]
  simpa only [zero_add] using ht

/-- 平衡条件随容许亏损增加而保持。 -/
theorem Balanced.mono (h : Balanced B u e) (hl : e ≤ j) : Balanced B u j :=
  fun f hf h0 => (h f hf h0).trans (Nat.add_le_add_left hl _)

/-- 同一参数及其对偶同时平衡。 -/
def Both (B t u : Poly) (e : ℕ) := Balanced B u e ∧ Balanced B (t-u) e

/-- 低于阈值的全部参数，包括另一侧失去平衡者。 -/
def badParams (B t : Poly) (e : ℕ) :=
  (vectors B.natDegree).filter fun u => ¬Both B t u e

/-- 左右两侧各套一次短解计数。 -/
theorem bad_params_count (hb : B ≠ 0) (hs : Squarefree B) (ht : t ∈ vectors B.natDegree)
    (e : ℕ) :
    (badParams B t e).card ≤ 2*(monicDivs B).card * 3^(B.natDegree-e) := by
  let A := shortClasses B (B.natDegree-e)
  have hsub : badParams B t e ⊆ A ∪ A.image (fun v => t-v) := by
    intro u hu
    obtain ⟨hu,hn⟩ := mem_filter.mp hu
    by_cases h : Balanced B u e
    · have hv : ¬Balanced B (t-u) e := fun h' => hn ⟨h,h'⟩
      exact mem_union_right _ (mem_image.mpr
        ⟨t-u,(unbalanced_iff (vector_sub ht hu)).mp hv,sub_sub_cancel _ _⟩)
    · exact mem_union_left _ ((unbalanced_iff hu).mp h)
  have hc := short_classes_count hb hs (B.natDegree-e)
  rw [mul_assoc,two_mul]
  exact ((card_le_card hsub).trans (card_union_le _ _)).trans
    (Nat.add_le_add hc (card_image_le.trans hc))

/-- 亏损刚超过 j 的参数。 -/
def badBand (B t : Poly) (j : ℕ) :=
  (badParams B t j).filter fun u => Both B t u (j+1)

/-- 所有失平衡参数都落在 e 到 b−1 的某个细层中。 -/
theorem bad_partition (B t : Poly) (e : ℕ) :
    badParams B t e ⊆ (Ico e B.natDegree).biUnion (badBand B t) := by
  intro u hu
  obtain ⟨hu,hn⟩ := mem_filter.mp hu
  have hb : Both B t u B.natDegree :=
    ⟨fun _ _ _ => Nat.le_add_left _ _,fun _ _ _ => Nat.le_add_left _ _⟩
  have he : ∃ j, Both B t u j := ⟨_,hb⟩
  have hmin := Nat.find_spec he
  have hlo : e < Nat.find he := by
    by_contra! h
    exact hn ⟨hmin.1.mono h,hmin.2.mono h⟩
  have hhi := Nat.find_min' he hb
  let j := Nat.find he - 1
  have hj : j+1 = Nat.find he := by unfold j; omega
  refine mem_biUnion.mpr ⟨j,mem_Ico.mpr (by constructor <;> omega),
    mem_filter.mpr ⟨mem_filter.mpr ⟨hu,?_⟩,hj.symm ▸ hmin⟩⟩
  exact fun h => (Nat.find_min' he h).not_gt (by omega)

/-- 第 j 层中的全部首一元素。 -/
def badBandMonics (B t : Poly) (w j : ℕ) :=
  (badBand B t j).biUnion fun u => monicJet B u w

/-- 第 j 层中，首一元素数目只损失约三分之二的亏损。 -/
theorem bad_band_count (hm : B.Monic) (hs : Squarefree B) (ht : t ∈ vectors B.natDegree)
    (hd : dual B 0 t) (hlo : e ≤ j) (hhi : j < B.natDegree) (w : ℕ) :
    (badBandMonics B t w j).card ≤
      2*(monicDivs B).card * 3^(B.natDegree+w+1-e/3) := by
  have hc : (badBand B t j).card ≤ 2*(monicDivs B).card*3^(B.natDegree-j) :=
    (card_filter_le _ _).trans (bad_params_count hm.ne_zero hs ht j)
  have h (u) (hu : u ∈ badBand B t j) :
      (monicJet B u w).card ≤ 3^(max (j+1) w-(j+1-w)/3) :=
    monic_jet_bound hm hs (hd.partner u) (mem_filter.mp hu).2.2 w
  refine ((card_biUnion_le_card_mul _ _ _ h).trans (Nat.mul_le_mul_right _ hc)).trans ?_
  rw [mul_assoc (2*(monicDivs B).card),← pow_add]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))

/-- 所有失平衡参数的首一元素并集。 -/
def badMonics (B t : Poly) (e w : ℕ) :=
  (badParams B t e).biUnion fun u => monicJet B u w

/-- 对所有首一多项式直接得到亏损 e/3 的节省。 -/
theorem bad_monics_count (hm : B.Monic) (hs : Squarefree B) (ht : t ∈ vectors B.natDegree)
    (hd : dual B 0 t) (e w : ℕ) :
    (badMonics B t e w).card ≤
      (B.natDegree-e) * (2*(monicDivs B).card * 3^(B.natDegree+w+1-e/3)) := by
  have hsub : badMonics B t e w ⊆ (Ico e B.natDegree).biUnion (badBandMonics B t w) := by
    intro f hf
    obtain ⟨u,hu,hf⟩ := mem_biUnion.mp hf
    obtain ⟨j,hj,huj⟩ := mem_biUnion.mp (bad_partition B t e hu)
    exact mem_biUnion.mpr ⟨j,hj,mem_biUnion.mpr ⟨u,huj,hf⟩⟩
  have h := card_biUnion_le_card_mul (Ico e B.natDegree) (badBandMonics B t w)
    (2*(monicDivs B).card * 3^(B.natDegree+w+1-e/3)) (fun _ hj =>
      bad_band_count hm hs ht hd (mem_Ico.mp hj).1 (mem_Ico.mp hj).2 w)
  rw [Nat.card_Ico] at h
  exact (card_le_card hsub).trans h

end
end FFSum.Critical

end CriticalImbalance

section CriticalCells

/-!
# 平衡类中固定同余及首端系数的精确计数

右格的一阶数据固定，另指定模 D³ 的余数和首一项以下的 j 个系数。
先取满足全部条件的一个中心，其余元素与中心的差恰好是 D³ 乘
长度 b+w−j−3deg D 的同格向量。因此每个块的大小恰为
3^(w−j−3deg D)，包括原多项式与 D 不互素的块。
-/

open Polynomial Finset
open scoped Classical

namespace FFSum.Critical

noncomputable section

variable {B u v D A Y I : Poly} {w z n e j : ℕ}

/-- 同余与高位相同这一关系是对称的。 -/
theorem digits_symm : Digits I n (Y-A) ↔ Digits I n (A-Y) := by
  rw [show A-Y = -(Y-A) by ring]
  simp only [Digits,dvd_neg,mem_vectors,degree_neg]

/-- 差分宽度直接用剩余自由次数 z 表示时的单块计数。 -/
theorem jet_block_size (hm : B.Monic) (hs : Squarefree B) (hd : dual B u v)
    (hu : Balanced B u e) (he : e ≤ z) (hc : IsCoprime B D) (hD : D ≠ 0)
    (hA : monicAt (B.natDegree+w) A) (hn : (D^3).natDegree+z ≤ w) :
    ((monicJet B v w).filter fun g => Digits (D^3) (B.natDegree+z) (g-A)).card = 3^z := by
  -- 先用常数左因子取到一个格内中心，不要求给定代表 A 自身属于右格。
  obtain ⟨y,hy,h₀⟩ := right_origin hm hs hd hu he hc hD
    (one_ne_zero : (1:Poly) ≠ 0) isCoprime_one_right A
  rw [natDegree_one,zero_add,one_mul] at h₀
  refine Eq.trans ?_ (jet_size hm hs hd hu he)
  symm
  apply card_bij (fun g _ => y+D^3*g)
  · intro g hg
    obtain ⟨hg,hj⟩ := mem_jetBox.mp hg
    have h₁ : Digits (D^3) (B.natDegree+z) (y+D^3*g-A) := by
      rw [show y+D^3*g-A = y-A + D^3*g by ring]
      exact h₀.add ((digits_iff (pow_ne_zero _ hD)).mpr ⟨g,hg,rfl⟩)
    exact mem_filter.mpr ⟨mem_monicJet.mpr ⟨monic_of_digits hA (by omega) h₁,
      (jet_shift_iff hc hy g).mpr hj⟩,h₁⟩
  · intro a _ b _ heq
    exact mul_left_cancel₀ (pow_ne_zero _ hD) (add_left_cancel heq)
  · intro g hg
    obtain ⟨hg,hg'⟩ := mem_filter.mp hg
    have h₁ := hg'.sub h₀
    rw [show g-A-(y-A) = g-y by ring] at h₁
    obtain ⟨t,ht,ht'⟩ := (digits_iff (pow_ne_zero _ hD)).mp h₁
    have heq : y+D^3*t = g := by rw [← ht',add_sub_cancel]
    refine ⟨t,mem_jetBox.mpr ⟨ht,(jet_shift_iff hc hy t).mp ?_⟩,heq⟩
    rw [heq]
    exact (mem_monicJet.mp hg).2

/-- 右格中指定模 D³ 的余数以及前 j 个首端系数。 -/
def jetCell (B v D A : Poly) (w j : ℕ) :=
  (monicJet B v w).filter fun Y => D^3 ∣ Y-A ∧ Y-A ∈ vectors (B.natDegree+w-j)

/-- 换成扣除模数、高位后的差分窗口。 -/
theorem mem_jetCell (hl : j + 3*D.natDegree ≤ w) :
    Y ∈ jetCell B v D A w j ↔ Y ∈ monicJet B v w ∧
      Digits (D^3) (B.natDegree+(w-j-3*D.natDegree)) (Y-A) := by
  rw [jetCell,mem_filter,Digits,natDegree_pow]
  rw [show 3*D.natDegree+(B.natDegree+(w-j-3*D.natDegree)) =
    B.natDegree+w-j by omega]

/-- 首一同余类中每个块的大小。 -/
theorem jet_cell_size (hm : B.Monic) (hs : Squarefree B) (hd : dual B u v)
    (hu : Balanced B u e) (hc : IsCoprime B D) (hD : D.Monic)
    (hA : monicAt (B.natDegree+w) A) (hl : j+3*D.natDegree+e ≤ w) :
    (jetCell B v D A w j).card = 3^(w-j-3*D.natDegree) := by
  refine Eq.trans (congrArg Finset.card ?_)
    (jet_block_size hm hs hd hu (by omega : e ≤ w-j-3*D.natDegree)
      hc hD.ne_zero hA (by rw [natDegree_pow]; omega))
  ext f
  rw [mem_jetCell (by omega : j+3*D.natDegree ≤ w),mem_filter]

/-- 两个格内代表的相互归属等价。 -/
theorem cell_symm (hA : A ∈ monicJet B v w) (hY : Y ∈ monicJet B v w) (D : Poly) (j : ℕ) :
    Y ∈ jetCell B v D A w j ↔ A ∈ jetCell B v D Y w j := by
  simp only [jetCell,mem_filter,hA,hY,true_and,show A-Y = -(Y-A) by ring,dvd_neg,
    mem_vectors,degree_neg]

/-- 不选商集代表，直接在全部中心上作等重双计数。 -/
theorem sum_cells (hm : B.Monic) (hs : Squarefree B) (hd : dual B u v)
    (hu : Balanced B u e) (hc : IsCoprime B D) (hD : D.Monic)
    (hl : j+3*D.natDegree+e ≤ w) (F : Poly → ℝ) :
    (∑ A ∈ monicJet B v w, ∑ Y ∈ jetCell B v D A w j, F Y) =
      3^(w-j-3*D.natDegree) * ∑ Y ∈ monicJet B v w, F Y := by
  unfold jetCell
  simp_rw [sum_filter]
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro Y hY
  have he : (∑ A ∈ jetCell B v D Y w j, F Y) =
      (3:ℝ)^(w-j-3*D.natDegree) * F Y := by
    rw [sum_const,jet_cell_size hm hs hd hu hc hD (mem_monicJet.mp hY).1 hl,nsmul_eq_mul]
    norm_cast
  refine Eq.trans ?_ he
  rw [jetCell,sum_filter]
  exact sum_congr rfl fun A _ => by
    simp only [show A-Y = -(Y-A) by ring,dvd_neg,mem_vectors,degree_neg]

end
end FFSum.Critical

end CriticalCells

section CriticalProjection

/-!
# 单块误差到普通投影误差

一个在同余和高位上可测的事件，对每个块要么恒真，要么恒假。
先在块内求和，再对全部格内中心相加。每个元素按块大小重复，
因此可直接使用带重复中心的总变差估计，或使用逐块的均匀估计。
-/

open Polynomial Finset
open scoped Classical

namespace FFSum.Critical

noncomputable section

variable {B u v D A : Poly} {j w n e r : ℕ} {W : Poly → ℝ} {E : ℝ}

/-- 块常值事件的贡献，以该块原权重和的绝对值控制。 -/
theorem cell_test (hA : A ∈ monicJet B v w) (P : Poly → Prop)
    (hP : ∀ Y ∈ monicJet B v w, ∀ Z ∈ monicJet B v w,
      D^3 ∣ Y-Z → Y-Z ∈ vectors (B.natDegree+w-j) → (P Y ↔ P Z)) (W : Poly → ℝ) :
    |∑ Y ∈ jetCell B v D A w j, if P Y then W Y else 0| ≤
      |∑ Y ∈ jetCell B v D A w j, W Y| := by
  have he : (∑ Y ∈ jetCell B v D A w j, if P Y then W Y else 0) =
      ∑ Y ∈ jetCell B v D A w j, if P A then W Y else 0 := by
    refine sum_congr rfl fun Y hY => ?_
    obtain ⟨ht,hd,hv⟩ := mem_filter.mp hY
    rw [hP Y ht A hA hd hv]
  rw [he]
  by_cases hp : P A
  · simp only [hp,ite_true,le_refl]
  · simp only [hp,ite_false,sum_const_zero,abs_zero,abs_nonneg]

/-- 总变差以全体中心重复计数时，对任意块可测事件的投影上界。 -/
theorem projected_of_variation (hm : B.Monic) (hs : Squarefree B) (hd : dual B u v)
    (hu : Balanced B u e) (hl : j+3*r+e ≤ w)
    (hc : ∀ D : Poly, D.Monic → D.natDegree < r → IsCoprime B D)
    (ht : ∀ D : Poly, D.Monic → D.natDegree < r →
      (∑ A ∈ monicJet B v w, |∑ Y ∈ jetCell B v D A w j, W Y|) ≤
        (3:ℝ)^(w-j-3*D.natDegree) * E) :
    PolyProjected (monicJet B v w) W (B.natDegree+w-j) r E := by
  intro D hD hr P hP
  have hn : j+3*D.natDegree+e ≤ w := by omega
  have h := sum_cells hm hs hd hu (hc D hD hr) hD hn (fun Y => if P Y then W Y else 0)
  apply (mul_le_mul_iff_right₀ (by positivity : (0:ℝ) < 3^(w-j-3*D.natDegree))).mp
  rw [← abs_of_nonneg (show 0 ≤ (3:ℝ)^(w-j-3*D.natDegree) by positivity),← abs_mul,← h,
    abs_of_nonneg (show 0 ≤ (3:ℝ)^(w-j-3*D.natDegree) by positivity)]
  exact (abs_sum_le_sum_abs _ _).trans
    ((sum_le_sum fun _ hA => cell_test hA P hP W).trans (ht D hD hr))

/-- 若每个块的误差有均匀上界，乘全部块数即为投影所需误差。 -/
theorem projected_of_cells (hm : B.Monic) (hs : Squarefree B) (hd : dual B u v)
    (hu : Balanced B u e) (hl : j+3*r+e ≤ w)
    (hc : ∀ D : Poly, D.Monic → D.natDegree < r → IsCoprime B D)
    (ht : ∀ D : Poly, D.Monic → D.natDegree < r → ∀ A ∈ monicJet B v w,
      (3:ℝ)^(j+3*D.natDegree) * |∑ Y ∈ jetCell B v D A w j, W Y| ≤ E) :
    PolyProjected (monicJet B v w) W (B.natDegree+w-j) r E := by
  apply projected_of_variation hm hs hd hu hl hc
  intro D hD hr
  apply (mul_le_mul_iff_right₀ (by positivity : (0:ℝ) < 3^(j+3*D.natDegree))).mp
  rw [mul_sum,← mul_assoc,← pow_add,show j+3*D.natDegree+(w-j-3*D.natDegree) = w by omega]
  refine (sum_le_sum (ht D hD hr)).trans ?_
  rw [sum_const,monic_jet_size hm hs hd.symm hu (by omega : e ≤ w),nsmul_eq_mul]
  norm_cast

/-- 若事件已经由现有投影数据看出，限制到该事件不增加误差。 -/
theorem PolyProjected.restrict {T : Finset Poly} {P : Poly → Prop}
    (hp : PolyProjected T W n r E)
    (hP : ∀ D : Poly, D.Monic → D.natDegree < r → ∀ Y ∈ T, ∀ Z ∈ T,
      D^3 ∣ Y-Z → Y-Z ∈ vectors n → (P Y ↔ P Z)) :
    PolyProjected T (fun Y => if P Y then W Y else 0) n r E := by
  intro D hD hr Q hQ
  have h := hp D hD hr (fun Y => Q Y ∧ P Y)
    (fun Y hy Z hz h₁ h₂ => and_congr (hQ Y hy Z hz h₁ h₂) (hP D hD hr Y hy Z hz h₁ h₂))
  refine le_trans (le_of_eq ?_) h
  congr 1
  refine sum_congr rfl fun Y _ => ?_
  by_cases hq : Q Y <;> by_cases hpy : P Y <;> simp [hq,hpy]

end
end FFSum.Critical

end CriticalProjection

section CriticalBuckets

/-!
# 对偶参数的选择与筛去例外

左多项式与 B 互素时，对数导数给出唯一一个长度 b 的余数代表。
失平衡参数的损失由纯代数计数给出。已平衡但右投影误差过大的参数，
每个至多含 3^w 个首一左多项式。其余全部保留。
-/

open Polynomial Finset
open scoped Classical

namespace FFSum.Critical

noncomputable section

variable {B t u v f : Poly} {w z e n r : ℕ} {T : Finset Poly}
  {W : Poly → ℝ} {E : ℝ}

/-- 左因子为单位时，一阶同余参数有标准余数代表。 -/
theorem parameter_exists (hb : B ≠ 0) (hc : IsCoprime B f) :
    ∃ u ∈ vectors B.natDegree, jet B u f := by
  obtain ⟨a,b,h⟩ := hc
  let H := b*derivative f
  refine ⟨H % B,mem_vectors.mpr ((degree_mod_lt H hb).trans_le (degree_eq_natDegree hb).le),
    a*derivative f + H/B*f,?_⟩
  have he : derivative f - H*f = B*(a*derivative f) := by
    unfold H
    linear_combination -(derivative f)*h
  linear_combination he - f*(EuclideanDomain.mod_add_div H B)

/-- 余数代表的唯一性。 -/
theorem parameter_unique (hc : IsCoprime B f)
    (hu : u ∈ vectors B.natDegree) (hv : v ∈ vectors B.natDegree)
    (hj : jet B u f) (hj' : jet B v f) : u = v := by
  have hd : B ∣ u-v := by
    apply hc.dvd_of_dvd_mul_left
    rw [show f*(u-v) = (derivative f-v*f)-(derivative f-u*f) by ring]
    exact dvd_sub hj' hj
  apply sub_eq_zero.mp
  by_contra hn
  exact (short_degree (vector_sub hu hv) hn).not_ge (natDegree_le_of_dvd hd hn)

/-- 对一阶余数参数取左因子子集。 -/
def leftSlice (B u : Poly) (T : Finset Poly) := T.filter (jet B u)

/-- 两格均平衡且对应右格有足够的投影估计。 -/
def retained (B t : Poly) (z e n r : ℕ) (W : Poly → ℝ) (E : ℝ) :=
  (vectors B.natDegree).filter fun u =>
    Both B t u e ∧ PolyProjected (monicJet B (t-u) z) W n r E

/-- 两格均平衡但对应右格未满足投影估计。 -/
def rejected (B t : Poly) (z e n r : ℕ) (W : Poly → ℝ) (E : ℝ) :=
  (vectors B.natDegree).filter fun u =>
    Both B t u e ∧ ¬PolyProjected (monicJet B (t-u) z) W n r E

/-- 只在右格参数上控制失败数即可。 -/
theorem rejected_le (ht : t ∈ vectors B.natDegree) :
    (rejected B t z e n r W E).card ≤
      ((vectors B.natDegree).filter fun v =>
        ¬PolyProjected (monicJet B v z) W n r E).card := by
  apply card_le_card_of_injOn (fun u => t-u)
  · intro x hx
    obtain ⟨hx,_,hb⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨vector_sub ht hx,hb⟩
  · intro x _ y _ he
    exact sub_right_inj.mp he

/-- 两类例外与保留的左因子覆盖全部给定单位。 -/
theorem retained_cover (hb : B ≠ 0)
    (hT : ∀ f ∈ T, monicAt (B.natDegree+w) f ∧ IsCoprime B f)
    (t : Poly) (z e n r : ℕ) (W : Poly → ℝ) (E : ℝ) :
    T ⊆ (badMonics B t e w ∪
      (rejected B t z e n r W E).biUnion (fun u => monicJet B u w)) ∪
      (retained B t z e n r W E).biUnion (fun u => leftSlice B u T) := by
  intro f hf
  obtain ⟨u,hu,hj⟩ := parameter_exists hb (hT f hf).2
  have hm := mem_monicJet.mpr ⟨(hT f hf).1,hj⟩
  by_cases h₀ : Both B t u e
  · by_cases hp : PolyProjected (monicJet B (t-u) z) W n r E
    · exact mem_union_right _ (mem_biUnion.mpr ⟨u,mem_filter.mpr ⟨hu,h₀,hp⟩,
        mem_filter.mpr ⟨hf,hj⟩⟩)
    · exact mem_union_left _ (mem_union_right _ (mem_biUnion.mpr
        ⟨u,mem_filter.mpr ⟨hu,h₀,hp⟩,hm⟩))
  · exact mem_union_left _ (mem_union_left _ (mem_biUnion.mpr ⟨u,mem_filter.mpr ⟨hu,h₀⟩,hm⟩))

/-- 失平衡及投影例外所能删除的左多项式总数。 -/
def excluded (B : Poly) (e w J : ℕ) : ℕ :=
  (B.natDegree-e) * (2*(monicDivs B).card * 3^(B.natDegree+w+1-e/3)) + J * 3^w

/-- 给定投影失败数上界 J 后的保留量。 -/
theorem retained_count (hm : B.Monic) (hs : Squarefree B)
    (ht : t ∈ vectors B.natDegree) (hd : dual B 0 t) (he : e ≤ w)
    (hT : ∀ f ∈ T, monicAt (B.natDegree+w) f ∧ IsCoprime B f)
    {J : ℕ} (hJ : (rejected B t z e n r W E).card ≤ J) :
    T.card ≤ excluded B e w J +
      ∑ u ∈ retained B t z e n r W E, (leftSlice B u T).card := by
  let S := rejected B t z e n r W E
  have hbad : (S.biUnion (fun u => monicJet B u w)).card ≤ J*3^w := by
    refine (card_biUnion_le_card_mul _ _ (3^w) ?_).trans (Nat.mul_le_mul_right _ hJ)
    intro u hu
    exact (monic_jet_size hm hs (hd.partner u) (mem_filter.mp hu).2.1.2 he).le
  have h := card_le_card (retained_cover hm.ne_zero hT t z e n r W E)
  exact (h.trans (card_union_le _ _)).trans (Nat.add_le_add ((card_union_le _ _).trans
    (Nat.add_le_add (bad_monics_count hm hs ht hd e w) hbad)) card_biUnion_le)

end
end FFSum.Critical

end CriticalBuckets

section FFJetHom

/-!
A finite quotient of the ray class group. Its first coordinate
is logarithmic differentiation, defined even over a non-field
residue ring. The square on the modulus makes the jet well-defined.
-/

namespace FFSum

open Finset Polynomial
open scoped Classical
noncomputable section

open Critical FqMonicThree.Jet

variable {B I f g u v : Poly}

theorem jet_transfer (h : jet B u f) (ht : B^2 ∣ g-f) : jet B u g := by
  obtain ⟨t,ht⟩ := ht
  rw [show g = f+B^2*t by linear_combination ht]
  exact h.add (jet_square_multiple _ _ _)

theorem jet_residue (hc : IsCoprime B f) (hu : jet B u f) (hv : jet B v f) :
    AdjoinRoot.mk B u = AdjoinRoot.mk B v := by
  apply AdjoinRoot.mk_eq_mk.mpr
  apply hc.dvd_of_dvd_mul_left
  rw [show f*(u-v) = (derivative f-v*f)-(derivative f-u*f) by ring]
  exact dvd_sub hv hu

theorem jet_parameter (hc : IsCoprime B f) : ∃ u : Poly, jet B u f := by
  obtain ⟨a,b,e⟩ := hc
  refine ⟨b*derivative f,a*derivative f,?_⟩
  linear_combination -(derivative f)*e

theorem unit_rep {T : Poly} (x : (AdjoinRoot T)ˣ) :
    ∃ f : Poly, AdjoinRoot.mk T f = x.val ∧ IsCoprime T f := by
  obtain ⟨f,hf⟩ := AdjoinRoot.mk_surjective x.val
  exact ⟨f,hf,(GoldbachDesk.Hayes.coprimeIffResidueUnit T f).mpr (hf.symm ▸ x.isUnit)⟩

abbrev JetResidue (B I : Poly) := Multiplicative (AdjoinRoot B) × (AdjoinRoot I)ˣ

def coord (B : Poly) (u : Poly) {I f : Poly} (hc : IsCoprime I f) : JetResidue B I :=
  (Multiplicative.ofAdd (AdjoinRoot.mk B u),residueUnit (ZMod 3) f I hc.symm)

theorem coordinate_exists (x : (AdjoinRoot (B^2*I))ˣ) :
    ∃ y : JetResidue B I, ∀ (f u : Poly) (_ : AdjoinRoot.mk (B^2*I) f = x.val)
      (hc : IsCoprime I f) (_ : jet B u f), y = coord B u hc := by
  obtain ⟨g,hg,hg'⟩ := unit_rep x
  have hgi := (IsCoprime.mul_left_iff.mp hg').2
  have hgb := (IsCoprime.mul_left_iff.mp (show IsCoprime (B*B) g by
    rw [← pow_two]; exact (IsCoprime.mul_left_iff.mp hg').1)).1
  obtain ⟨v,hv⟩ := jet_parameter hgb
  refine ⟨coord B v hgi,fun f u hf hc hu => ?_⟩
  have h := AdjoinRoot.mk_eq_mk.mp (hg.trans hf.symm)
  refine Prod.ext (congrArg Multiplicative.ofAdd (jet_residue hgb hv
    (jet_transfer hu ((dvd_mul_right _ _).trans h)))) ?_
  apply Units.ext
  simp only [coord,residueUnit_val]
  exact AdjoinRoot.mk_eq_mk.mpr ((dvd_mul_left _ _).trans h)

def finiteCoords (B I : Poly) : (AdjoinRoot (B^2*I))ˣ →* JetResidue B I where
  toFun x := (coordinate_exists x).choose
  map_one' := by
    rw [(coordinate_exists _).choose_spec 1 0 (by simp) isCoprime_one_right (by simp [jet])]
    refine Prod.ext ?_ (Units.ext ?_)
    · simp [coord]
    · simp [coord,residueUnit_val]
  map_mul' x y := by
    obtain ⟨f,hf,cf⟩ := unit_rep x
    obtain ⟨g,hg,cg⟩ := unit_rep y
    rw [pow_two,IsCoprime.mul_left_iff,IsCoprime.mul_left_iff] at cf cg
    obtain ⟨u,hu⟩ := jet_parameter cf.1.1
    obtain ⟨v,hv⟩ := jet_parameter cg.1.1
    have hfg : AdjoinRoot.mk (B^2*I) (f*g) = (x*y).val := by rw [map_mul,hf,hg]; rfl
    rw [(coordinate_exists (x*y)).choose_spec (f*g) _ hfg (cf.2.mul_right cg.2) (hu.mul hv),
      (coordinate_exists x).choose_spec f _ hf cf.2 hu,(coordinate_exists y).choose_spec g _ hg cg.2 hv]
    refine Prod.ext ?_ (Units.ext ?_)
    · simp [coord]
    · simp [coord,residueUnit_val]

end
end FFSum

end FFJetHom

section FFJetOnto

/-!
The quotient is onto for a squarefree base and a coprime
auxiliary modulus. Both may be constant.
-/

namespace FFSum

open Finset Polynomial
open scoped Classical
noncomputable section

open Critical FqMonicThree.Jet Conjectures.Goldbach.FfsumCrt_aux

variable {B I f u : Poly}

theorem full_unit : IsCoprime (B^2*I) f ↔ IsCoprime B f ∧ IsCoprime I f := by
  rw [pow_two,IsCoprime.mul_left_iff,IsCoprime.mul_left_iff,and_self]

theorem jet_one (hs : Squarefree B) (u : Poly) :
    ∃ f : Poly, IsCoprime B f ∧ jet B u f := by
  have he : IsCoprime B (derivative B) := PerfectField.separable_iff_squarefree.mpr hs
  obtain ⟨a,b,hab⟩ := he
  let t := b*u
  refine ⟨1+B*t,⟨-t,1,by ring⟩,derivative t-u*t-a*u,?_⟩
  rw [map_add,derivative_one,derivative_mul]
  unfold t
  linear_combination u*hab

theorem mix_coords (hs : Squarefree B) (hc : IsCoprime B I) (u g : Poly)
    (hg : IsCoprime I g) :
    ∃ f : Poly, IsCoprime (B^2*I) f ∧ jet B u f ∧ AdjoinRoot.mk I f = AdjoinRoot.mk I g := by
  obtain ⟨f,hf,hj⟩ := jet_one hs u
  obtain ⟨a,b,h⟩ := (hc.pow_left : IsCoprime (B^2) I)
  let Y := b*I*f+a*B^2*g
  have hY : B^2 ∣ Y-f := by
    refine ⟨a*(g-f),?_⟩
    unfold Y
    linear_combination f*h
  have hi : I ∣ Y-g := by
    refine ⟨b*(f-g),?_⟩
    unfold Y
    linear_combination g*h
  refine ⟨Y,full_unit.mpr ⟨?_,?_⟩,jet_transfer hj hY,AdjoinRoot.mk_eq_mk.mpr hi⟩
  · refine (isCoprime_transfer hf.symm ?_).symm
    exact (dvd_pow_self B (by decide : 2 ≠ 0)).trans (by simpa using dvd_neg.mpr hY)
  · exact (isCoprime_transfer hg.symm (by simpa using dvd_neg.mpr hi)).symm

theorem finite_onto (hs : Squarefree B) (hc : IsCoprime B I) :
    Function.Surjective (finiteCoords B I) := by
  rintro ⟨x,y⟩
  obtain ⟨u,hu⟩ := AdjoinRoot.mk_surjective x.toAdd
  obtain ⟨g,hg,hc'⟩ := unit_rep y
  obtain ⟨f,hf,hj,hi⟩ := mix_coords hs hc u g hc'
  let r := residueUnit (ZMod 3) f (B^2*I) hf.symm
  refine ⟨r,((coordinate_exists r).choose_spec f u
    (residueUnit_val _ _ _ _).symm (full_unit.mp hf).2 hj).trans ?_⟩
  refine Prod.ext (congrArg Multiplicative.ofAdd hu) (Units.ext ?_)
  simp only [coord,residueUnit_val,hi,hg]

abbrev JetGroup (B I : Poly) (l : ℕ) := JetResidue B I × unitsAt (ZMod 3) l

def jetQuot (B I : Poly) (l : ℕ) : Hayes (B^2*I) l →* JetGroup B I l :=
  (finiteCoords B I).prodMap (MonoidHom.id _)

theorem jet_onto (hs : Squarefree B) (hc : IsCoprime B I) (l : ℕ) :
    Function.Surjective (jetQuot B I l) := by
  rintro ⟨a,b⟩
  obtain ⟨x,hx⟩ := finite_onto hs hc a
  exact ⟨(x,b),Prod.ext hx rfl⟩

theorem card_jetGroup (hm : B.Monic) (I : Poly) (l : ℕ) :
    Nat.card (JetGroup B I l) = 3^B.natDegree * phi I * 3^l := by
  rw [Nat.card_prod,Nat.card_prod,cardinalAt,Nat.card_eq_fintype_card (α := ZMod 3),ZMod.card]
  change Nat.card (AdjoinRoot B) * phi I * 3^l = _
  rw [rc hm]

end
end FFSum

end FFJetOnto

section FFJetLabels

/-!
Labels on monic polynomials. The residual polynomial is
permitted to be a nonunit at the auxiliary modulus.
-/

namespace FFSum

open Finset Polynomial
open scoped Classical
noncomputable section

open Critical FqMonicThree.Jet

variable {B I f g u : Poly} {h j : ℕ}

def high (j : ℕ) (f : Poly) : unitsAt (ZMod 3) j :=
  if h : f.Monic then reciprocalAt (ZMod 3) j f h else 1

theorem high_mul (j : ℕ) (hf : f.Monic) (hg : g.Monic) :
    high j (f*g) = high j f * high j g := by
  simp only [high,dite_eq_left (hf.mul hg),dite_eq_left hf,dite_eq_left hg]
  apply Subtype.ext
  apply Units.ext
  change ((reciprocalAt (ZMod 3) j (f*g) (hf.mul hg)).1 : TruncAt (ZMod 3) j) =
    ((reciprocalAt (ZMod 3) j f hf).1 : TruncAt (ZMod 3) j) *
      ((reciprocalAt (ZMod 3) j g hg).1 : TruncAt (ZMod 3) j)
  rw [reciprocalAt_val,reciprocalAt_val,reciprocalAt_val,
    reverse_mul (by rw [hf,hg,one_mul]; exact one_ne_zero)]
  exact map_mul (classAt (ZMod 3) j) _ _

theorem high_eq (hf : monicAt h f) (hg : monicAt h g) (hj : j ≤ h) :
    high j f = high j g ↔ f-g ∈ vectors (h-j) := by
  have hh : high j f = high j g ↔ (X:Poly)^(j+1) ∣ f.reverse - g.reverse := by
    rw [← AdjoinRoot.mk_eq_mk]
    simp only [high,dite_eq_left hf.1,dite_eq_left hg.1]
    constructor
    · intro he
      have hc := congrArg (fun u : unitsAt (ZMod 3) j => (u.1 : TruncAt (ZMod 3) j)) he
      rw [reciprocalAt_val,reciprocalAt_val] at hc
      exact hc
    · intro he
      apply Subtype.ext
      apply Units.ext
      rw [reciprocalAt_val,reciprocalAt_val]
      exact he
  rw [hh,X_pow_dvd_iff,mem_vectors,degree_lt_iff_coeff_zero]
  constructor
  · intro hc m hm
    by_cases ht : m ≤ h
    · have H := hc (h-m) (by omega)
      rw [coeff_sub,coeff_reverse,coeff_reverse,hf.2,hg.2,revAt_le (by omega : h-m ≤ h),
        show h-(h-m) = m by omega] at H
      rwa [coeff_sub]
    · rw [coeff_sub,coeff_eq_zero_of_natDegree_lt (by rw [hf.2]; omega),
        coeff_eq_zero_of_natDegree_lt (by rw [hg.2]; omega),sub_zero]
  · intro hc m hm
    rw [coeff_sub,coeff_reverse,coeff_reverse,hf.2,hg.2,revAt_le (by omega : m ≤ h)]
    simpa only [coeff_sub] using hc (h-m) (by omega)

def derivCode (B f : Poly) : Multiplicative (AdjoinRoot B) :=
  if h : IsCoprime B f then
    Multiplicative.ofAdd (AdjoinRoot.mk B (jet_parameter h).choose)
  else 1

theorem derivCode_value (hc : IsCoprime B f) (hj : jet B u f) :
    derivCode B f = Multiplicative.ofAdd (AdjoinRoot.mk B u) := by
  rw [derivCode,dite_eq_left hc]
  exact congrArg Multiplicative.ofAdd (jet_residue hc (jet_parameter hc).choose_spec hj)

theorem derivCode_eq (hc : IsCoprime B f) :
    derivCode B f = Multiplicative.ofAdd (AdjoinRoot.mk B u) ↔ jet B u f := by
  refine ⟨fun e => ?_,derivCode_value hc⟩
  obtain ⟨v,hv⟩ := jet_parameter hc
  rw [derivCode_value hc hv] at e
  have hu := AdjoinRoot.mk_eq_mk.mp (Multiplicative.ofAdd.injective e)
  have he : derivative f-u*f = (derivative f-v*f)+(v-u)*f := by ring
  unfold jet
  rw [he]
  exact dvd_add hv (dvd_mul_of_dvd_left hu f)

theorem derivCode_mul (hf : IsCoprime B f) (hg : IsCoprime B g) :
    derivCode B (f*g) = derivCode B f * derivCode B g := by
  obtain ⟨u,hu⟩ := jet_parameter hf
  obtain ⟨v,hv⟩ := jet_parameter hg
  rw [derivCode_value (hf.mul_right hg) (hu.mul hv),derivCode_value hf hu,
    derivCode_value hg hv,map_add]
  rfl

end
end FFSum

end FFJetLabels

section FFVariation

/-!
The total variation estimate is at the square root of the
group size, not at the full size given by summing pointwise bounds.
-/

namespace FFSum

open Finset Polynomial
open scoped Classical
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {G : Type*} [CommGroup G] [Fintype G] {g : Poly} {l : ℕ}

theorem slot_class_sum (D : ι → ℕ) (q : Hayes g l →* G) (f : G → ℂ) :
    (∑ t : G, ((classSlots D q t).card:ℂ) * f t) =
      ∑ x ∈ slots D, onRay q f (slotProduct x) := by
  have h (t : G) : ((classSlots D q t).card:ℂ) =
      bucket q (slots D) (fun _ => 1) slotProduct t := by
    rw [classSlots,← sum_boole,bucket]
    exact sum_congr rfl fun x _ => by rw [one_mul,pointTest]
  simp_rw [h]
  rw [bucket_test]
  simp only [one_mul]

def flag (r : ℝ) : ℝ := if 0 ≤ r then 1 else -1

theorem flag_abs (r : ℝ) : r * flag r = |r| := by
  unfold flag
  split
  · simp [abs_of_nonneg ‹_›]
  · simp [abs_of_neg (lt_of_not_ge ‹_›)]

theorem abs_flag (r : ℝ) : |flag r| = 1 := by
  unfold flag
  split <;> simp

theorem slot_variation (hg : g.Monic) (q : Hayes g l →* G) (hq : Function.Surjective q)
    (D : ι → ℕ) (hd : ∀ i, 0 < D i) :
    (∑ t : G, |((classSlots D q t).card:ℝ) - (unitSlots D g).card / (Nat.card G:ℝ)|) ≤
      slotError g l D * Real.sqrt (Nat.card G:ℝ) := by
  let a (t : G) : ℝ := ((classSlots D q t).card:ℝ) - (unitSlots D g).card / (Nat.card G:ℝ)
  let f (t : G) : ℂ := flag (a t)
  have he : ∑ t : G, ‖f t‖^2 = (Nat.card G:ℝ) := by
    simp [f,Complex.norm_real,Real.norm_eq_abs,abs_flag,Nat.card_eq_fintype_card]
  have hp := slot_projection hg q hq D hd f
  rw [he,← slot_class_sum,principal_slots,← Nat.card_eq_fintype_card,
    mul_div_right_comm,mul_sum,← sum_sub_distrib] at hp
  have hz (t : G) :
      ((classSlots D q t).card:ℂ) * f t - (unitSlots D g).card / (Nat.card G:ℂ) * f t =
        (|a t|:ℝ) := by
    rw [← sub_mul,← flag_abs (a t)]
    unfold f a
    push_cast
    rfl
  simp_rw [hz] at hp
  rw [← Complex.ofReal_sum,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (sum_nonneg fun _ _ => abs_nonneg _)] at hp
  exact hp

end
end FFSum

end FFVariation

section FFResidual

/-!
Averaging the residual factor. The leading data can be translated
by any group element, including one depending on the residual factor.
-/

namespace FFSum

open Finset Polynomial
open scoped Classical
noncomputable section

variable {I : Poly} {d : ℕ}

theorem residue_count (hm : I.Monic) (hd : I.natDegree ≤ d) (x : AdjoinRoot I) :
    ((monics d).filter fun R => AdjoinRoot.mk I R = x).card = 3^(d-I.natDegree) := by
  obtain ⟨T,rfl⟩ := AdjoinRoot.mk_surjective x
  have e : ((monics d).filter fun R => AdjoinRoot.mk I R = AdjoinRoot.mk I T) =
      rowPts d T 1 I := by
    apply filter_congr
    intro R _
    rw [and_iff_right (one_dvd _),eq_comm,AdjoinRoot.mk_eq_mk]
  rw [e,row_card T monic_one hm isCoprime_one_left (by simpa),natDegree_one,Nat.sub_zero]

theorem residue_sum [Fintype (AdjoinRoot I)] (hm : I.Monic) (hd : I.natDegree ≤ d)
    (w : AdjoinRoot I → ℝ) :
    ∑ R ∈ monics d, w (AdjoinRoot.mk I R) =
      3^(d-I.natDegree) * ∑ x : AdjoinRoot I, w x := by
  rw [← sum_fiberwise (monics d) (AdjoinRoot.mk I),mul_sum]
  refine sum_congr rfl fun x _ => ?_
  have e := sum_congr (s₁ := (monics d).filter fun R => AdjoinRoot.mk I R = x)
    (g := fun _ => w x) rfl (fun R hR => congrArg w (mem_filter.mp hR).2)
  rw [e,sum_const,nsmul_eq_mul,residue_count hm hd,Nat.cast_pow,Nat.cast_ofNat]

theorem residual_average {A : Type*} [CommGroup A] [Fintype A] [Fintype (AdjoinRoot I)]
    (hm : I.Monic) (hd : I.natDegree ≤ d) (b : Poly → A) (w : A × AdjoinRoot I → ℝ) :
    (∑ R ∈ monics d, ∑ t : A × (AdjoinRoot I)ˣ,
      w (t.1 * b R,t.2.val * AdjoinRoot.mk I R)) =
        (Fintype.card (AdjoinRoot I)ˣ:ℝ) * 3^(d-I.natDegree) *
          ∑ v : A × AdjoinRoot I, w v := by
  have he (R : Poly) :
      (∑ t : A × (AdjoinRoot I)ˣ, w (t.1 * b R,t.2.val * AdjoinRoot.mk I R)) =
      ∑ t : A × (AdjoinRoot I)ˣ, w (t.1,t.2.val * AdjoinRoot.mk I R) :=
    Equiv.sum_comp ((Equiv.mulRight (b R)).prodCongr (Equiv.refl _))
      (fun t : A × (AdjoinRoot I)ˣ => w (t.1,t.2.val * AdjoinRoot.mk I R))
  simp_rw [he]
  rw [sum_comm,Fintype.sum_prod_type,Fintype.sum_prod_type,mul_sum]
  refine sum_congr rfl fun t _ => ?_
  have ht (u : (AdjoinRoot I)ˣ) :
      (∑ R ∈ monics d, w (t,u.val * AdjoinRoot.mk I R)) =
        3^(d-I.natDegree) * ∑ s : AdjoinRoot I, w (t,s) := by
    rw [residue_sum hm hd (fun x => w (t,u.val * x))]
    exact congrArg _ (Equiv.sum_comp (u.mulLeft) (fun s => w (t,s)))
  simp_rw [ht]
  rw [sum_const,card_univ,nsmul_eq_mul,mul_assoc]

end
end FFSum

end FFResidual

section FFTables

/-!
Separating the logarithmic and high data from the auxiliary
residue makes the translation by nonunit residual factors explicit.
-/

namespace FFSum

open Finset Polynomial
open scoped Classical
noncomputable section

open Critical FqMonicThree.Jet

abbrev Focus (B : Poly) (j : ℕ) :=
  Multiplicative (AdjoinRoot B) × unitsAt (ZMod 3) j

abbrev Obs (B I : Poly) (j : ℕ) := Focus B j × AdjoinRoot I

abbrev ObsUnit (B I : Poly) (j : ℕ) := Focus B j × (AdjoinRoot I)ˣ

def focus (B : Poly) (j : ℕ) (f : Poly) : Focus B j := (derivCode B f,high j f)

def obs (B I : Poly) (j : ℕ) (f : Poly) : Obs B I j :=
  (focus B j f,AdjoinRoot.mk I f)

def permute (B I : Poly) (j : ℕ) : JetGroup B I j ≃* ObsUnit B I j where
  toFun t := ((t.1.1,t.2),t.1.2)
  invFun t := ((t.1.1,t.2),t.1.2)
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

def obsQuot (B I : Poly) (j : ℕ) : Hayes (B^2*I) j →* ObsUnit B I j :=
  (permute B I j).toMonoidHom.comp (jetQuot B I j)

variable {B I f g : Poly} {j : ℕ}

theorem obs_onto (hs : Squarefree B) (hc : IsCoprime B I) (l : ℕ) :
    Function.Surjective (obsQuot B I l) :=
  (permute B I l).surjective.comp (FFSum.jet_onto hs hc l)

theorem obs_value (j : ℕ) (hm : f.Monic) (hc : IsCoprime f (B^2*I)) :
    obsQuot B I j (mixedRayAt (ZMod 3) j (B^2*I) ⟨f,hm,hc⟩) =
      (focus B j f,residueUnit (ZMod 3) f I (full_unit.mp hc.symm).2.symm) := by
  obtain ⟨hb,hi⟩ := full_unit.mp hc.symm
  obtain ⟨u,hu⟩ := jet_parameter hb
  let r := residueUnit (ZMod 3) f (B^2*I) hc
  change permute B I j (finiteCoords B I r,reciprocalAt _ _ _ hm) = _
  have e : finiteCoords B I r = coord B u hi :=
    (coordinate_exists r).choose_spec f u (residueUnit_val _ _ _ _).symm hi hu
  rw [e,focus,derivCode_value hb hu,high,dite_eq_left hm]
  rfl

theorem obs_mul (j : ℕ) (hf : f.Monic) (hg : g.Monic)
    (hbf : IsCoprime B f) (hbg : IsCoprime B g) (I : Poly) :
    obs B I j (f*g) = (focus B j f * focus B j g,AdjoinRoot.mk I f * AdjoinRoot.mk I g) := by
  rw [obs,focus,derivCode_mul hbf hbg,high_mul j hf hg,map_mul]
  rfl

theorem obsUnit_card (hm : B.Monic) (I : Poly) (j : ℕ) :
    Nat.card (ObsUnit B I j) = 3^B.natDegree * phi I * 3^j :=
  (Nat.card_congr (permute B I j).toEquiv.symm).trans (card_jetGroup hm I j)

theorem obs_card (hm : B.Monic) (hi : I.Monic) (j : ℕ) :
    Nat.card (Obs B I j) = 3^(B.natDegree+j+I.natDegree) := by
  rw [Nat.card_prod,Nat.card_prod,cardinalAt,Nat.card_eq_fintype_card (α := ZMod 3),ZMod.card]
  change Nat.card (AdjoinRoot B) * 3^j * Nat.card (AdjoinRoot I) = _
  rw [Conjectures.Goldbach.FfsumCrt_aux.rc hm,Conjectures.Goldbach.FfsumCrt_aux.rc hi,
    ← pow_add,← pow_add]

end
end FFSum

end FFTables

section FFShifted

/-!
Joint distribution of logarithmic and high classes and
unrestricted ordinary residues for a shifted slot product.
-/

namespace FFSum

open Finset Polynomial
open scoped Classical
noncomputable section

open Critical FqMonicThree.Jet

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {G : Type*} [CommGroup G] [Fintype G] {g : Poly} {j : ℕ}

theorem slot_real (hg : g.Monic) (q : Hayes g j →* G) (hq : Function.Surjective q)
    (D : ι → ℕ) (hd : ∀ i, 0 < D i) (hc : ∀ x ∈ slots D, IsCoprime (slotProduct x) g)
    (f : G → ℝ) (hf : ∀ t, |f t| ≤ 1) (w : (ι → Poly) → ℝ)
    (hw : ∀ x, ∀ hx : x ∈ slots D,
      w x = f (q (mixedRayAt (ZMod 3) j g ⟨_,(slot_degree hx).1,hc x hx⟩))) :
    |∑ x ∈ slots D, w x - ((slots D).card:ℝ)/(Nat.card G:ℝ) * ∑ t : G, f t| ≤
      slotError g j D * Real.sqrt (Nat.card G:ℝ) := by
  have h : ∑ x ∈ slots D, w x = ∑ t : G, ((classSlots D q t).card:ℝ) * f t := by
    apply Complex.ofReal_injective
    push_cast
    rw [slot_class_sum D q (fun t => (f t:ℂ))]
    refine sum_congr rfl fun x hx => ?_
    rw [hw x hx,onRay,dite_eq_left ⟨(slot_degree hx).1,hc x hx⟩]
  have e : unitSlots D g = slots D := filter_true_of_mem hc
  have ht := slot_variation hg q hq D hd
  rw [e] at ht
  rw [h,mul_sum,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum ?_).trans ht)
  intro t _
  rw [← sub_mul,abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (hf t)

variable {B I : Poly}

def tableCost (B I : Poly) (j : ℕ) (D : ι → ℕ) : ℝ :=
  slotError (B^2*I) j D * Real.sqrt (Nat.card (ObsUnit B I j):ℝ)

theorem slot_shift [Fintype (AdjoinRoot B)] [Fintype (AdjoinRoot I)]
    (hb : B.Monic) (hs : Squarefree B) (hi : I.Monic) (hc : IsCoprime B I)
    (D : ι → ℕ) (hd : ∀ i, 0 < D i) (hu : ∀ x ∈ slots D, IsCoprime (B^2*I) (slotProduct x))
    {R : Poly} (hr : R.Monic) (hr' : IsCoprime B R)
    (w : Obs B I j → ℝ) (hw : ∀ t, |w t| ≤ 1) :
    |∑ x ∈ slots D, w (obs B I j (slotProduct x * R)) -
      ((slots D).card:ℝ)/(Nat.card (ObsUnit B I j):ℝ) *
        ∑ t : ObsUnit B I j, w (t.1 * focus B j R,t.2.val * AdjoinRoot.mk I R)| ≤
        tableCost B I j D := by
  refine slot_real ((hb.pow _).mul hi) (obsQuot B I j) (obs_onto hs hc j)
    D hd (fun x hx => (hu x hx).symm) (fun t => w (t.1 * focus B j R,
    t.2.val * AdjoinRoot.mk I R)) (fun _ => hw _) _ ?_
  intro x hx
  rw [obs_mul _ (slot_degree hx).1 hr (full_unit.mp (hu x hx)).1 hr',obs_value j (slot_degree hx).1 (hu x hx).symm]
  simp only [residueUnit_val]

end
end FFSum

end FFShifted

section FFAveraged

/-!
Uniformity of the full right sample under any bounded
observation at the three places. No exceptional slot products
or residual factors are needed when all degrees are small enough.
-/

namespace FFSum

open Finset Polynomial
open scoped Classical
noncomputable section

open Critical FqMonicThree.Jet

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {j d : ℕ} {B I : Poly}

theorem residual_constant [Fintype (AdjoinRoot I)]
    (hb : B.Monic) (hi : I.Monic) (hd : I.natDegree ≤ d) (a : ℝ) (j : ℕ) :
    a / (Nat.card (ObsUnit B I j):ℝ) *
      ((Fintype.card (AdjoinRoot I)ˣ:ℝ) * 3^(d-I.natDegree)) =
      a * 3^d / (Nat.card (Obs B I j):ℝ) := by
  rw [obsUnit_card hb,obs_card hb hi,← Nat.card_eq_fintype_card]
  change a / (↑(3^B.natDegree * phi I * 3^j : ℕ)) *
    ((phi I:ℝ) * 3^(d-I.natDegree)) = _
  have hp := phi_pos hi
  push_cast
  rw [pow_add,pow_add]
  have e : (3:ℝ) ^ d = 3^(d-I.natDegree) * 3^I.natDegree := by
    rw [← pow_add,Nat.sub_add_cancel hd]
  rw [e]
  field_simp

theorem sample_average [Fintype (AdjoinRoot B)] [Fintype (AdjoinRoot I)]
    (hb : B.Monic) (hs : Squarefree B) (hi : I.Monic) (hc : IsCoprime B I)
    (D : ι → ℕ) (hd : ∀ i, 0 < D i) (hu : ∀ x ∈ slots D, IsCoprime (B^2*I) (slotProduct x))
    (hle : I.natDegree ≤ d) (hr : ∀ R ∈ monics d, IsCoprime B R)
    (w : Obs B I j → ℝ) (hw : ∀ t, |w t| ≤ 1) :
    |(∑ R ∈ monics d, ∑ x ∈ slots D, w (obs B I j (slotProduct x * R))) -
      ((slots D).card:ℝ) * 3^d / (Nat.card (Obs B I j):ℝ) * ∑ t : Obs B I j, w t| ≤
        3^d * tableCost B I j D := by
  rw [← residual_constant hb hi hle _ j,mul_assoc,
    ← residual_average hi hle (focus B j) w,mul_sum,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun _ => tableCost B I j D)
    (fun R hR => slot_shift hb hs hi hc D hd hu (mem_monics.mp hR).1 (hr R hR) w hw)).trans ?_)
  rw [sum_const,nsmul_eq_mul,card_monics,Nat.cast_pow,Nat.cast_ofNat]

end
end FFSum

end FFAveraged

section FFSpread

/-!
Express the distribution bound without a choice of a finite type
instance. Only lists of distinct visible observations will be needed.
-/

namespace FFSum

open Finset Polynomial
open scoped Classical
noncomputable section

open Critical FqMonicThree.Jet

def obsGap (B I : Poly) (j h : ℕ) (W : Poly → ℝ) (t : Obs B I j) : ℝ :=
  |(∑ Y ∈ monics h, if obs B I j Y = t then W Y else 0) -
    3^(h-(B.natDegree+j+I.natDegree))|

def Spread (B I : Poly) (j h : ℕ) (W : Poly → ℝ) (E : ℝ) : Prop :=
  ∀ T : Finset (Obs B I j), ∑ t ∈ T, obsGap B I j h W t ≤ E

theorem mass_duality {α β : Type*} [Fintype β] (T : Finset α) (W : α → ℝ) (p : α → β)
    (a E : ℝ) (he : ∀ w : β → ℝ, (∀ t, |w t| ≤ 1) →
      |(∑ x ∈ T, W x * w (p x)) - a * ∑ t : β, w t| ≤ E)
    (S : Finset β) :
    ∑ t ∈ S, |(∑ x ∈ T, if p x = t then W x else 0) - a| ≤ E := by
  let f (t : β) := (∑ x ∈ T, if p x = t then W x else 0) - a
  let w (t : β) := flag (f t)
  have hp : (∑ t, |f t|) = (∑ x ∈ T, W x * w (p x)) - a * ∑ t : β, w t := by
    simp_rw [← flag_abs]
    change (∑ t, f t * w t) = _
    simp only [f,sub_mul,sum_sub_distrib,← mul_sum,sum_mul]
    congr 1
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    simp [ite_mul]
  refine (sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun _ _ _ => abs_nonneg _)).trans ?_
  change ∑ t, |f t| ≤ E
  rw [hp]
  exact (le_abs_self _).trans (he w (fun _ => (abs_flag _).le))

variable {B I : Poly} {j h : ℕ} {W : Poly → ℝ} {E : ℝ}

set_option maxHeartbeats 550000 in
theorem spread_of_average [Fintype (AdjoinRoot B)] [Fintype (AdjoinRoot I)]
    (hb : B.Monic) (hi : I.Monic) (hl : B.natDegree+j+I.natDegree ≤ h)
    (he : ∀ w : Obs B I j → ℝ, (∀ t, |w t| ≤ 1) →
      |(∑ Y ∈ monics h, W Y * w (obs B I j Y)) -
        3^h / (Nat.card (Obs B I j):ℝ) * ∑ t, w t| ≤ E) :
    Spread B I j h W E := by
  have heq : (3:ℝ)^h / (Nat.card (Obs B I j):ℝ) = 3^(h-(B.natDegree+j+I.natDegree)) := by
    rw [obs_card hb hi j,Nat.cast_pow,Nat.cast_ofNat,div_eq_mul_inv,pow_sub₀ (3:ℝ) (by norm_num) hl]
  simp_rw [heq] at he
  intro T
  have hp := mass_duality (monics h) W (obs B I j) (3^(h-(B.natDegree+j+I.natDegree))) E he T
  refine le_trans (le_of_eq (sum_congr rfl fun t _ => ?_)) hp
  unfold obsGap
  congr! 6

end
end FFSum

end FFSpread

section FFCellIdentity

/-!
Within a derivative class, an observation determines exactly one
cell of the ordinary projection partition. Nonunits are allowed
as cell centres, but have zero sampling weight.
-/

namespace FFSum

open Finset Polynomial
open scoped Classical
noncomputable section

open Critical FqMonicThree.Jet

variable {B D v A Y u : Poly} {j z e : ℕ} {W : Poly → ℝ}

def cellLabel (B D : Poly) (j : ℕ) (v A : Poly) : Obs B (D^3) j :=
  ((Multiplicative.ofAdd (AdjoinRoot.mk B v),high j A),AdjoinRoot.mk (D^3) A)

theorem cell_label_eq (hY : monicAt (B.natDegree+z) Y)
    (hA : monicAt (B.natDegree+z) A) (hj : j ≤ B.natDegree+z) :
    cellLabel B D j v Y = cellLabel B D j v A ↔
      D^3 ∣ Y-A ∧ Y-A ∈ vectors (B.natDegree+z-j) := by
  simp only [cellLabel,Prod.mk.injEq,true_and,AdjoinRoot.mk_eq_mk,high_eq hY hA hj]
  exact and_comm

theorem obs_label_eq (hY : monicAt (B.natDegree+z) Y) (hc : IsCoprime B Y)
    (hA : monicAt (B.natDegree+z) A) (hj : j ≤ B.natDegree+z) :
    obs B (D^3) j Y = cellLabel B D j v A ↔ Y ∈ jetCell B v D A z j := by
  simp only [obs,focus,cellLabel,Prod.mk.injEq,AdjoinRoot.mk_eq_mk,high_eq hY hA hj,
    derivCode_eq hc,jetCell,mem_filter,mem_monicJet,hY,true_and]
  tauto

theorem obs_cell (hA : monicAt (B.natDegree+z) A) (hj : j ≤ B.natDegree+z)
    (hw : ∀ Y ∈ monics (B.natDegree+z), W Y ≠ 0 → IsCoprime B Y) :
    (∑ Y ∈ monics (B.natDegree+z), if obs B (D^3) j Y = cellLabel B D j v A then W Y else 0) =
      ∑ Y ∈ jetCell B v D A z j, W Y := by
  rw [jetCell,monicJet,filter_filter,sum_filter]
  refine sum_congr rfl fun Y hY => ?_
  by_cases hy : W Y = 0
  · simp [hy]
  have he := obs_label_eq (D := D) (v := v) (mem_monics.mp hY) (hw Y hY hy) hA hj
  rw [jetCell,mem_filter,monicJet,mem_filter,and_iff_right hY] at he
  by_cases h : obs B (D^3) j Y = cellLabel B D j v A
  · rw [ite_eq_left h,ite_eq_left (he.mp h)]
  · rw [ite_eq_right h,ite_eq_right (mt he.mpr h)]

theorem gap_identity (hm : B.Monic) (hs : Squarefree B) (hd : dual B u v)
    (hu : Balanced B u e) (hc : IsCoprime B D) (hD : D.Monic)
    (hA : monicAt (B.natDegree+z) A) (hl : j+3*D.natDegree+e ≤ z)
    (hw : ∀ Y ∈ monics (B.natDegree+z), W Y ≠ 0 → IsCoprime B Y) :
    |∑ Y ∈ jetCell B v D A z j, (W Y - 1)| =
      obsGap B (D^3) j (B.natDegree+z) W (cellLabel B D j v A) := by
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,jet_cell_size hm hs hd hu hc hD hA hl,
    Nat.cast_pow,Nat.cast_ofNat,obsGap,obs_cell hA (by omega) hw,natDegree_pow,
    show B.natDegree+z-(B.natDegree+j+3*D.natDegree) = z-j-3*D.natDegree by omega]

end
end FFSum

end FFCellIdentity

section FFJetGap

/-!
The gap sum over visible values suffices. Repetition of
centres has exactly the cardinality of a projection cell.
-/

namespace FFSum

open Finset Polynomial
open scoped Classical
noncomputable section

open Critical

def visible (B v D : Poly) (z j : ℕ) : Finset (Obs B (D^3) j) :=
  (monicJet B v z).image (cellLabel B D j v)

def jetGap (B v D : Poly) (z j : ℕ) (W : Poly → ℝ) : ℝ :=
  ∑ t ∈ visible B v D z j, obsGap B (D^3) j (B.natDegree+z) W t

variable {B D v A u : Poly} {j z e r : ℕ} {W : Poly → ℝ} {E : ℝ}

theorem jetGap_nonneg (B v D : Poly) (z j : ℕ) (W : Poly → ℝ) :
    0 ≤ jetGap B v D z j W := sum_nonneg fun _ _ => abs_nonneg _

theorem label_filter (D : Poly) (hA : A ∈ monicJet B v z)
    (hj : j ≤ B.natDegree+z) :
    ((monicJet B v z).filter fun Y => cellLabel B D j v Y = cellLabel B D j v A) =
      jetCell B v D A z j := by
  exact filter_congr fun Y hY =>
    cell_label_eq (mem_monicJet.mp hY).1 (mem_monicJet.mp hA).1 hj

theorem sum_visible (hm : B.Monic) (hs : Squarefree B) (hd : dual B u v)
    (hu : Balanced B u e) (hc : IsCoprime B D) (hD : D.Monic)
    (hl : j+3*D.natDegree+e ≤ z)
    (hw : ∀ Y ∈ monics (B.natDegree+z), W Y ≠ 0 → IsCoprime B Y) :
    (∑ A ∈ monicJet B v z, |∑ Y ∈ jetCell B v D A z j, (W Y - 1)|) =
      (3:ℝ)^(z-j-3*D.natDegree) * jetGap B v D z j W := by
  let g := obsGap B (D^3) j (B.natDegree+z) W
  have hv : ∀ A ∈ monicJet B v z, cellLabel B D j v A ∈ visible B v D z j :=
    fun _ h => mem_image_of_mem _ h
  calc
    _ = ∑ A ∈ monicJet B v z, g (cellLabel B D j v A) :=
      sum_congr rfl fun _ hA => gap_identity hm hs hd hu hc hD (mem_monicJet.mp hA).1 hl hw
    _ = _ := by
      rw [← sum_fiberwise_of_maps_to hv,jetGap,mul_sum]
      refine sum_congr rfl fun t ht => ?_
      have he : ∑ A ∈ (monicJet B v z).filter (fun A => cellLabel B D j v A = t),
          g (cellLabel B D j v A) =
          ∑ _ ∈ (monicJet B v z).filter (fun A => cellLabel B D j v A = t), g t :=
        sum_congr rfl fun A hA => congrArg g (mem_filter.mp hA).2
      rw [he,sum_const,nsmul_eq_mul]
      obtain ⟨A,hA,rfl⟩ := mem_image.mp ht
      rw [label_filter D hA (by omega),jet_cell_size hm hs hd hu hc hD
        (mem_monicJet.mp hA).1 hl,Nat.cast_pow,Nat.cast_ofNat]

theorem gap_project (hm : B.Monic) (hs : Squarefree B) (hd : dual B u v)
    (hu : Balanced B u e) (hl : j+3*r+e ≤ z)
    (hw : ∀ Y ∈ monics (B.natDegree+z), W Y ≠ 0 → IsCoprime B Y)
    (hc : ∀ D : Poly, D.Monic → D.natDegree < r → IsCoprime B D)
    (ht : ∀ D : Poly, D.Monic → D.natDegree < r → jetGap B v D z j W ≤ E) :
    PolyProjected (monicJet B v z) (fun Y => W Y - 1) (B.natDegree+z-j) r E := by
  apply projected_of_variation hm hs hd hu hl hc
  intro D hD hr
  rw [sum_visible hm hs hd hu (hc D hD hr) hD (by omega) hw]
  exact mul_le_mul_of_nonneg_left (ht D hD hr) (by positivity)

end
end FFSum

end FFJetGap

section FFRejection

/-!
A finite union bound over the ordinary projection moduli,
followed by Markov's inequality in the left parameter.
-/

namespace FFSum

open Finset Polynomial
open scoped Classical
noncomputable section

open Critical

variable {B t u v D : Poly} {z j r e : ℕ} {W : Poly → ℝ} {E L : ℝ}

theorem residue_injective (hu : u ∈ vectors B.natDegree) (hv : v ∈ vectors B.natDegree)
    (h : AdjoinRoot.mk B u = AdjoinRoot.mk B v) : u = v := by
  apply sub_eq_zero.mp
  by_contra hn
  exact (short_degree (vector_sub hu hv) hn).not_ge
    (natDegree_le_of_dvd (AdjoinRoot.mk_eq_mk.mp h) hn)

theorem disjoint_visible (hu : u ∈ vectors B.natDegree) (hv : v ∈ vectors B.natDegree)
    (hne : u ≠ v) (t D : Poly) (z j : ℕ) :
    Disjoint (visible B (t-u) D z j) (visible B (t-v) D z j) := by
  rw [disjoint_left]
  intro a ha hb
  obtain ⟨Y,_,rfl⟩ := mem_image.mp ha
  obtain ⟨Z,_,he⟩ := mem_image.mp hb
  have h := congrArg (fun x : Obs B (D^3) j => x.1.1.toAdd) he
  change AdjoinRoot.mk B (t-v) = AdjoinRoot.mk B (t-u) at h
  rw [map_sub,map_sub,sub_right_inj] at h
  exact hne (residue_injective hu hv h.symm)

theorem sum_jetGap (t : Poly) {S : Finset Poly} (hs : S ⊆ vectors B.natDegree)
    (ht : Spread B (D^3) j (B.natDegree+z) W L) :
    (∑ u ∈ S, jetGap B (t-u) D z j W) ≤ L := by
  have hd : (S : Set Poly).PairwiseDisjoint (fun u => visible B (t-u) D z j) :=
    fun _ hu _ hv hne => disjoint_visible (hs hu) (hs hv) hne t D z j
  unfold jetGap
  rw [← sum_biUnion hd]
  exact ht _

def smallMonics (r : ℕ) := (vectors r).filter Monic

theorem mem_smallMonics : D ∈ smallMonics r ↔ D.Monic ∧ D.natDegree < r := by
  rw [smallMonics,mem_filter,mem_vectors,and_comm]
  refine and_congr_right fun h => ?_
  rw [degree_eq_natDegree h.ne_zero]
  norm_cast

theorem sum_rejected (hm : B.Monic) (hs : Squarefree B) (hd : dual B 0 t)
    (hl : j+3*r+e ≤ z) (hw : ∀ Y ∈ monics (B.natDegree+z), W Y ≠ 0 → IsCoprime B Y)
    (hc : ∀ D : Poly, D.Monic → D.natDegree < r → IsCoprime B D)
    (ht : ∀ D ∈ smallMonics r, Spread B (D^3) j (B.natDegree+z) W L)
    (hn : 0 ≤ L) (E : ℝ) :
    ((rejected B t z e (B.natDegree+z-j) r (fun Y => W Y - 1) E).card:ℝ) * E ≤ 3^r * L := by
  let S := rejected B t z e (B.natDegree+z-j) r (fun Y => W Y - 1) E
  have hp (u : Poly) (hu : u ∈ S) :
      E ≤ ∑ D ∈ smallMonics r, jetGap B (t-u) D z j W := by
    obtain ⟨_,h,hnot⟩ := mem_filter.mp hu
    by_contra! hlt
    apply hnot
    refine gap_project hm hs (hd.partner u) h.1 hl hw hc ?_
    intro D hD hr
    exact le_trans (single_le_sum (f := fun T => jetGap B (t-u) T z j W)
      (fun _ _ => jetGap_nonneg _ _ _ _ _ _) (mem_smallMonics.mpr ⟨hD,hr⟩)) hlt.le
  change (S.card:ℝ) * E ≤ _
  rw [← nsmul_eq_mul,← sum_const]
  refine (sum_le_sum hp).trans ?_
  rw [sum_comm]
  have hq (D : Poly) (hD : D ∈ smallMonics r) :
      ∑ u ∈ S, jetGap B (t-u) D z j W ≤ L :=
    sum_jetGap t (filter_subset _ _) (ht D hD)
  refine (sum_le_sum hq).trans ?_
  rw [sum_const,nsmul_eq_mul]
  have hk : (smallMonics r).card ≤ 3^r := (card_filter_le _ _).trans_eq (card_vectors r)
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hn

end
end FFSum

end FFRejection
