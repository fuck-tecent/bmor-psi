import Conjectures.Goldbach.FfsumOdd.CriticalSpaces

section

/-!
Adapted for arbitrary finite fields of odd order from
Conjectures.Goldbach.FfsumMass.CriticalEnergy in CGandGameEngineLearner/goldbach-proofs,
commit 275fa8c, under the Apache License, Version 2.0.
The analytic argument follows Sihan Chen,
Critical polynomials and factorization patterns,
https://hexagonmath.org/2612.01695v1, CC BY 4.0.
-/

open OddCarrier
variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]


section CriticalSize

/-!
# 平衡同余格的窗口大小

先处理有限加法群上的同纤维计数，再回到一阶同余条件。
互补次数等式说明缺失的系数恰有 deg B 个，且平衡下所有缺失位置
都落在给定窗口中。于是这些位置与模 B 的导数差形成一一对应，
特别地在任意更大的窗口还可任意指定导数差。
-/

open Polynomial Finset
open scoped Classical

namespace OddGoldbach.Critical

noncomputable section

/-- 低于给定次数的窗口对加法封闭。 -/
theorem vector_add {z : ℕ} {f g : Poly} (hf : f ∈ vectors z) (hg : g ∈ vectors z) :
    f+g ∈ vectors z :=
  mem_vectors.mpr ((degree_add_le _ _).trans_lt (max_lt (mem_vectors.mp hf) (mem_vectors.mp hg)))

/-- 低于给定次数的窗口对减法封闭。 -/
theorem vector_sub {z : ℕ} {f g : Poly} (hf : f ∈ vectors z) (hg : g ∈ vectors z) :
    f-g ∈ vectors z :=
  mem_vectors.mpr ((degree_sub_le _ _).trans_lt (max_lt (mem_vectors.mp hf) (mem_vectors.mp hg)))

/-- 在加法封闭的窗口上，各个非空纤维均为零纤维的平移。 -/
theorem fiber_eq {R : Type*} [AddCommGroup R] [DecidableEq R] {S : Finset Poly}
    (ha : ∀ x ∈ S, ∀ y ∈ S, x+y ∈ S) (hd : ∀ x ∈ S, ∀ y ∈ S, x-y ∈ S)
    {f : Poly → R} (hf : ∀ x y, f (x-y) = f x - f y)
    {t : R} (ht : ∃ x ∈ S, f x = t) :
    (S.filter fun x => f x = t).card = (S.filter fun x => f x = 0).card := by
  obtain ⟨g,hg,rfl⟩ := ht
  refine card_bij' (fun x _ => x-g) (fun y _ => y+g) ?_ ?_
    (fun _ _ => sub_add_cancel _ _) (fun _ _ => add_sub_cancel_right _ _)
  · intro x hx
    obtain ⟨hx,he⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hd x hx g hg, by rw [hf,he,sub_self]⟩
  · intro y hy
    obtain ⟨hy,he⟩ := mem_filter.mp hy
    refine mem_filter.mpr ⟨ha y hy g hg,sub_eq_zero.mp ?_⟩
    rw [← hf,add_sub_cancel_right,he]

/-- 目标和定义域大小均为三的幂时，可读出核的大小。 -/
theorem kernel_size {R : Type*} [AddCommGroup R] [DecidableEq R] {S : Finset Poly}
    (ha : ∀ x ∈ S, ∀ y ∈ S, x+y ∈ S) (hd : ∀ x ∈ S, ∀ y ∈ S, x-y ∈ S)
    {f : Poly → R} (hf : ∀ x y, f (x-y) = f x - f y)
    {T : Finset R} (hm : ∀ x ∈ S, f x ∈ T) (hu : ∀ t ∈ T, ∃ x ∈ S, f x = t)
    {m n : ℕ} (hs : S.card = 𝓺^m) (ht : T.card = 𝓺^n) :
    (S.filter fun x => f x = 0).card = 𝓺^(m-n) := by
  have he : S.card = T.card * (S.filter fun x => f x = 0).card :=
    (card_eq_sum_card_fiberwise (f := f) (s := S) (t := T) hm).trans
      (sum_const_nat fun t ht => fiber_eq ha hd hf (hu t ht))
  have hle : n ≤ m := by
    apply (pow_le_pow_iff_right₀ order_gt_one).mp
    rw [← ht, ← hs, ← show S.image f = T from by
      ext t
      exact mem_image.trans ⟨fun ⟨x,hx,he⟩ => he ▸ hm x hx, hu t⟩]
    exact card_image_le
  rw [hs,ht] at he
  apply Nat.mul_left_cancel (by positivity : 0 < 𝓺^n)
  rw [← he, ← pow_add, Nat.add_sub_of_le hle]

variable {B u v : Poly} {U V : Fin 𝓹 → Poly} {e z : ℕ}

/-- 左格中非零元素的最低次数亏损不超过 e。 -/
def Balanced (B u : Poly) (e : ℕ) : Prop :=
  ∀ f : Poly, jet B u f → f ≠ 0 → B.natDegree ≤ f.natDegree + e

/-- 互补恒等式迫使右格指标达到先前的上界。 -/
theorem missing_total (hm : B.Monic) (hs : Squarefree B) (hd : dual B u v)
    (hU : Minimal B u U) (hV : Minimal B v V) :
    ∑ i, (V i).natDegree / 𝓹 = B.natDegree := by
  have hall := sum_congr (s₁ := (univ : Finset (Fin 𝓹))) rfl
    (fun i _ => complementary_degree hm hs hd hU hV i)
  rw [sum_add_distrib,Equiv.sum_comp (complement B) (fun k => (V k).natDegree),
    sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at hall
  have hu := hU.degree_total hm
  have hr : (∑ j : Fin 𝓹, j.val) * 2 = 𝓹 * (𝓹-1) := by
    rw [Fin.sum_univ_eq_sum_range (fun i => i) 𝓹, sum_range_id_mul_two]
  have hv : ∑ i, (V i).natDegree = 𝓹 * (∑ i, (V i).natDegree / 𝓹) +
      ∑ i : Fin 𝓹, i.val := by
    rw [mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [← hV.residue i, Nat.div_add_mod]
  refine le_antisymm (hV.missing_le hm) ?_
  apply (Nat.mul_le_mul_left_iff char_pos).mp
  nlinarith only [hu,hall,hr,hv]

/-- 平衡时，缺失位置的全部编码已在 deg B + e 长的窗口内。 -/
theorem short_sparse (hm : B.Monic) (hs : Squarefree B) (hd : dual B u v)
    (hb : Balanced B u e) (hU : Minimal B u U) (hV : Minimal B v V)
    (x : Missing V → 𝓚) :
    (sparse x).degree < ↑(B.natDegree + e) := by
  apply (degree_lt_iff_coeff_zero _ _).mpr
  intro n hn
  apply sparse_outside
  rintro ⟨i,j⟩
  obtain ⟨k,rfl⟩ := (complement B).surjective i
  have hk := complementary_degree hm hs hd hU hV k
  have hl := hb _ (hU.congr k) (hU.monic k).ne_zero
  have hr := hV.residue (complement B k)
  have hj := Nat.mul_le_mul_left 𝓹
    (show j.val+1 ≤ (V (complement B k)).natDegree / 𝓹 from j.isLt)
  rw [mul_add, mul_one] at hj
  have ht := Nat.div_add_mod (V (complement B k)).natDegree 𝓹
  rw [hr] at ht
  have := char_pos
  change 𝓹*j.val + (complement B k).val ≠ n
  omega

/-- 窗口里可以单独指定任意模 B 的导数差。 -/
theorem jet_onto (hm : B.Monic) (hs : Squarefree B) (hd : dual B u v)
    (hb : Balanced B u e) (he : e ≤ z) (r : AdjoinRoot B) :
    ∃ g ∈ vectors (B.natDegree + z), AdjoinRoot.mk B (derivative g - v*g) = r := by
  obtain ⟨U,hU⟩ := minimal_exists hm u
  obtain ⟨V,hV⟩ := minimal_exists hm v
  let E := (AdjoinRoot.powerBasis hm.ne_zero).basis.equivFun
  let code : (Missing V → 𝓚) → (Fin B.natDegree → 𝓚) :=
    fun x => E (AdjoinRoot.mk B (derivative (sparse x) - v * sparse x))
  have hc : Function.Injective code := by
    intro x y hxy
    apply hV.separate
    unfold jet
    rw [← AdjoinRoot.mk_eq_zero, derivative_sub, mul_sub, sub_sub_sub_comm, map_sub, sub_eq_zero]
    exact E.injective hxy
  -- 缺失位置的数目精确相等，因此单射也是满射。
  have hbij : Function.Bijective code := by
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨hc,?_⟩
    simp only [Fintype.card_fun,order_card,Fintype.card_fin,Fintype.card_sigma,
      missing_total hm hs hd hU hV]
  obtain ⟨x,hx⟩ := hbij.2 (E r)
  refine ⟨sparse x, mem_vectors.mpr ?_, E.injective hx⟩
  exact (short_sparse hm hs hd hb hU hV x).trans_le (by exact_mod_cast Nat.add_le_add_left he _)

/-- 右格中次数严格小于 h 的所有元素。 -/
def jetBox (B v : Poly) (h : ℕ) : Finset Poly := (vectors h).filter (jet B v)

/-- 一阶同余右格窗口的成员判据。 -/
theorem mem_jetBox {g : Poly} {h : ℕ} :
    g ∈ jetBox B v h ↔ g ∈ vectors h ∧ jet B v g := mem_filter

/-- 平衡格窗口恰有 z 个自由位置。 -/
theorem jet_size (hm : B.Monic) (hs : Squarefree B) (hd : dual B u v)
    (hb : Balanced B u e) (he : e ≤ z) :
    (jetBox B v (B.natDegree+z)).card = 𝓺^z := by
  let f := fun g => AdjoinRoot.mk B (derivative g - v*g)
  let E := (AdjoinRoot.powerBasis hm.ne_zero).basis.equivFun
  let : Fintype (AdjoinRoot B) := Fintype.ofEquiv _ E.symm.toEquiv
  have hT : (univ : Finset (AdjoinRoot B)).card = 𝓺^B.natDegree := by
    rw [card_univ,Fintype.card_congr E.toEquiv,Fintype.card_fun,Fintype.card_fin,order_card,
      AdjoinRoot.powerBasis_dim]
  have hf (x y : Poly) : f (x-y) = f x - f y := by
    unfold f
    rw [derivative_sub,mul_sub,sub_sub_sub_comm,map_sub]
  have hker := kernel_size (fun _ hx _ hy => vector_add hx hy) (fun _ hx _ hy => vector_sub hx hy)
    hf (fun _ _ => mem_univ _) (fun t _ => jet_onto hm hs hd hb he t)
    (card_vectors _) hT
  have heq : jetBox B v (B.natDegree + z) =
      (vectors (B.natDegree + z)).filter fun x => f x = 0 := by
    ext x
    rw [mem_jetBox,mem_filter]
    exact and_congr_right' AdjoinRoot.mk_eq_zero.symm
  rw [heq,hker,Nat.add_sub_cancel_left]

end
end OddGoldbach.Critical

end CriticalSize

section CriticalFiber

/-!
# 临界配对的输出纤维

用分子而非有理式表示配对，故每个输出都带固定因子 B。
满射与右格大小给出精确计数。取左因子为 1 时，右格条件由
Cartier 消失自动蕴含，而且可以用 B² 乘一个简单多项式实现任意输出。
这同时给出整行的临界解数。
-/

open Polynomial Finset
open scoped Classical

namespace OddGoldbach.Critical

noncomputable section

variable {B u v f g t : Poly} {z e a h d : ℕ}

/-- 给定左因子，右格窗口的输出次数上界。 -/
theorem output_degree (hm : B.Monic) (hg : g.degree < h)
    (ha : f.natDegree + h ≤ 2*B.natDegree + 𝓹*a + (𝓹-1))
    (ht : cartier (polar B*(f*g)) = B*t) : t.degree < a := by
  by_cases h0 : t = 0
  · simp [h0]
  have hne : cartier (polar B*(f*g)) ≠ 0 := ht.trans_ne (mul_ne_zero hm.ne_zero h0)
  have hg0 : g ≠ 0 := by
    rintro rfl
    apply hne
    simp [cartier_zero]
  have hl := cartier_degree hne
  rw [ht,natDegree_mul hm.ne_zero h0] at hl
  have := polar_degree B
  rw [add_mul] at hl
  have hm₁ := natDegree_mul_le (p := polar B) (q := f*g)
  have hm₂ := natDegree_mul_le (p := f) (q := g)
  rw [degree_eq_natDegree hg0] at hg
  rw [degree_eq_natDegree h0]
  norm_cast at hg ⊢
  apply Nat.lt_of_mul_lt_mul_right (a := 𝓹)
  rw [mul_comm a 𝓹]
  omega

/-- 在满射情形，每一给定输出恰占右格的域大小的 a 次方分之一。 -/
theorem covers_fiber (hm : B.Monic) (hs : Squarefree B) (hd : dual B u v)
    (hb : Balanced B u e) (he : e ≤ z) (hf : jet B u f)
    (ha : f.natDegree + (B.natDegree+z) ≤ 2*B.natDegree + 𝓹*a + (𝓹-1))
    (hc : Covers B v f (B.natDegree+z) a) (ht : t.degree < a) :
    ((jetBox B v (B.natDegree+z)).filter fun g => cartier (polar B*(f*g)) = B*t).card =
      𝓺^(z-a) := by
  let S := jetBox B v (B.natDegree+z)
  let T := (vectors a).image (fun t => B*t)
  let F := fun g => cartier (polar B*(f*g))
  have hF (x y : Poly) : F (x-y) = F x - F y := by
    unfold F
    rw [mul_sub,mul_sub,cartier_sub]
  have hadd : ∀ x ∈ S, ∀ y ∈ S, x+y ∈ S := by
    intro x hx y hy
    obtain ⟨hx,hx'⟩ := mem_jetBox.mp hx
    obtain ⟨hy,hy'⟩ := mem_jetBox.mp hy
    exact mem_jetBox.mpr ⟨vector_add hx hy,hx'.add hy'⟩
  have hsub : ∀ x ∈ S, ∀ y ∈ S, x-y ∈ S := by
    intro x hx y hy
    obtain ⟨hx,hx'⟩ := mem_jetBox.mp hx
    obtain ⟨hy,hy'⟩ := mem_jetBox.mp hy
    exact mem_jetBox.mpr ⟨vector_sub hx hy,hx'.sub hy'⟩
  have hmap : ∀ g ∈ S, F g ∈ T := by
    intro g hg
    obtain ⟨hg,hj⟩ := mem_jetBox.mp hg
    obtain ⟨q,hq⟩ := dvd_cartier hs hd hf hj
    exact mem_image.mpr ⟨q,mem_vectors.mpr (output_degree hm (mem_vectors.mp hg) ha hq),hq.symm⟩
  have honto : ∀ y ∈ T, ∃ g ∈ S, F g = y := by
    intro y hy
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hy
    obtain ⟨g,hg,hg',he⟩ := hc q (mem_vectors.mp hq)
    exact ⟨g,mem_jetBox.mpr ⟨mem_vectors.mpr hg',hg⟩,he⟩
  have htcard : T.card = 𝓺^a :=
    (card_image_iff.mpr (fun _ _ _ _ h => mul_left_cancel₀ hm.ne_zero h)).trans (card_vectors a)
  have hmT : B*t ∈ T := mem_image.mpr ⟨t,mem_vectors.mpr ht,rfl⟩
  exact (fiber_eq hadd hsub hF (honto _ hmT)).trans
    (kernel_size hadd hsub hF hmap honto (jet_size hm hs hd hb he) htcard)

theorem cartier_X_pred : cartier (X^(𝓹-1)) = 1 := by
  ext n
  rw [coeff_cartier,coeff_X_pow,coeff_one]
  by_cases he : n = 0
  · simp [he]
  · have hne : n * 𝓹 ≠ 0 := mul_ne_zero he char_pos.ne'
    split <;> first | exact map_zero _ | omega

/-- 分母平方的倍数总满足一阶同余。 -/
theorem jet_square_multiple (B v t : Poly) : jet B v (B^2*t) := by
  refine ⟨2 * derivative B * t + B * derivative t - v * B * t,?_⟩
  rw [pow_two,derivative_mul,derivative_mul]
  ring

/-- 常数左因子可通过 B² 乘 X 的特征减一次幂和 t 的特征次幂 实现任意短输出。 -/
theorem unit_covers (hm : B.Monic) (v : Poly) (d : ℕ) :
    Covers B v 1 (B.natDegree + (B.natDegree+d)) (d/𝓹) := by
  intro t ht
  refine ⟨B^2 * (X^(𝓹-1) * t^𝓹),jet_square_multiple _ _ _,?_,?_⟩
  · by_cases h0 : t = 0
    · rw [h0,zero_pow char_pos.ne',mul_zero,mul_zero]; simp
    rw [degree_eq_natDegree h0] at ht
    have ht' : t.natDegree < d/𝓹 := by exact_mod_cast ht
    have hX : (X : Poly) ≠ 0 := X_ne_zero
    rw [degree_eq_natDegree (mul_ne_zero (pow_ne_zero _ hm.ne_zero)
      (mul_ne_zero (pow_ne_zero _ hX) (pow_ne_zero _ h0)))]
    have h₁ := natDegree_mul_le (p := B^2) (q := X^(𝓹-1)*t^𝓹)
    have h₂ := natDegree_mul_le (p := (X : Poly)^(𝓹-1)) (q := t^𝓹)
    rw [natDegree_pow] at h₁
    rw [natDegree_X_pow,natDegree_pow] at h₂
    norm_cast
    have he := Nat.mul_le_mul_left 𝓹 (show t.natDegree + 1 ≤ d/𝓹 from ht')
    rw [mul_add,mul_one] at he
    have := char_div d
    have := char_pos
    omega
  · rw [one_mul,show polar B*(B^2*(X^(𝓹-1)*t^𝓹)) = X^(𝓹-1) * (B*t)^𝓹 by
        rw [← mul_assoc,polar_square,mul_pow]; ring,
      cartier_mul_flat,cartier_X_pred,one_mul]

/-- 整个临界小值窗口的精确大小，包括无附加自由系数的端点。 -/
theorem full_cartier_size (hm : B.Monic) (hs : Squarefree B) (d : ℕ) :
    ((vectors (2*B.natDegree+d)).filter fun g => cartier (polar B*g) = 0).card =
      𝓺^(B.natDegree+d-d/𝓹) := by
  obtain ⟨v,hd⟩ := dual_exists hs 0
  have hb : Balanced B 0 B.natDegree := fun _ _ _ => Nat.le_add_left _ _
  have hf : jet B 0 1 := by simp [jet]
  have h := covers_fiber (z := B.natDegree+d) hm hs hd hb (Nat.le_add_right B.natDegree d) hf
    (a := d/𝓹) (by rw [natDegree_one]; have := char_div d; omega) (unit_covers hm v d)
    (t := 0) (by simp)
  refine Eq.trans (congrArg Finset.card ?_) h
  rw [show 2*B.natDegree+d = B.natDegree+(B.natDegree+d) by omega]
  ext g
  rw [mem_filter,mem_filter,mem_jetBox,one_mul,mul_zero]
  exact ⟨fun ⟨hg,hc⟩ => ⟨⟨hg,jet_of_cartier hm hs hd hc⟩,hc⟩,
    fun ⟨⟨hg,_⟩,hc⟩ => ⟨hg,hc⟩⟩

end
end OddGoldbach.Critical

end CriticalFiber

section CriticalDigits

/-!
# 固定同余和首端系数的差分窗口

固定模 I 的余数及所有次数不小于 deg I + n 的系数，两个解之差恰为
I 乘一个长度 n 的向量。取 I 为特征次幂时，相乘可从 Cartier 运算中
提出一次幂。这给出任意非空临界类的精确大小。
-/

open Polynomial Finset
open scoped Classical

namespace OddGoldbach.Critical

noncomputable section

variable {B u v I M K f g : Poly} {n h d : ℕ}

/-- 同余及首端条件同时为零的差分窗口。 -/
def Digits (I : Poly) (n : ℕ) (g : Poly) : Prop :=
  I ∣ g ∧ g ∈ vectors (I.natDegree+n)

/-- 差分窗口对加法封闭。 -/
theorem Digits.add (hf : Digits I n f) (hg : Digits I n g) : Digits I n (f+g) :=
  ⟨dvd_add hf.1 hg.1,vector_add hf.2 hg.2⟩

/-- 差分窗口对减法封闭。 -/
theorem Digits.sub (hf : Digits I n f) (hg : Digits I n g) : Digits I n (f-g) :=
  ⟨dvd_sub hf.1 hg.1,vector_sub hf.2 hg.2⟩

/-- 提出固定因子后窗口长度直接减去因子次数。 -/
theorem vector_mul (hf : f ≠ 0) :
    f*g ∈ vectors (f.natDegree+n) ↔ g ∈ vectors n := by
  rw [mem_vectors,mem_vectors,small_mul_iff hf (Nat.le_add_right _ _),Nat.add_sub_cancel_left]

/-- 差分窗口中的元素等价于较短向量乘以模数。 -/
theorem digits_iff (hi : I ≠ 0) :
    Digits I n g ↔ ∃ y ∈ vectors n, g = I*y := by
  refine ⟨fun h => ?_,fun ⟨y,hy,he⟩ => he.symm ▸
    (show Digits I n (I*y) from ⟨dvd_mul_right _ _, (vector_mul hi).mpr hy⟩)⟩
  obtain ⟨⟨y,rfl⟩,hy⟩ := h
  exact ⟨y,(vector_mul hi).mp hy,rfl⟩

/-- 固定左因子与模数互素时，乘积的差分条件正好降为右因子的差分条件。 -/
theorem digits_mul (hf : f ≠ 0) (hc : IsCoprime I f) :
    Digits I (f.natDegree+n) (f*g) ↔ Digits I n g := by
  unfold Digits
  rw [← add_assoc,add_comm I.natDegree,add_assoc,vector_mul hf]
  exact and_congr_left' ⟨hc.dvd_of_dvd_mul_left,fun h => dvd_mul_of_dvd_right h _⟩

/-- 低于指定窗口的差分不会改变首一性或总次数。 -/
theorem monic_of_digits (hk : monicAt h K) (hn : I.natDegree+n ≤ h)
    (hd : Digits I n (g-K)) : monicAt h g := by
  have hlt := (mem_vectors.mp hd.2).trans_le (show (I.natDegree+n : ℕ) ≤ (h : WithBot ℕ)
    by exact_mod_cast hn)
  simpa only [add_sub_cancel] using monicAt_add hk hlt

/-- 高位及模条件固定的临界参数类。 -/
def criticalClass (B I K : Poly) (h n : ℕ) : Finset Poly :=
  (monics h).filter fun g => Digits I n (g-K) ∧ cartier (polar B*g) = 0

/-- 当已知中心和宽度时，差分条件本身保证首一性。 -/
theorem mem_criticalClass (hk : monicAt h K) (hn : I.natDegree+n ≤ h) :
    g ∈ criticalClass B I K h n ↔ Digits I n (g-K) ∧ cartier (polar B*g) = 0 := by
  rw [criticalClass,mem_filter,mem_monics]
  exact and_iff_right_of_imp fun h => monic_of_digits hk hn h.1

/-- 固定的特征次幂模数从 Cartier 运算中提出。 -/
theorem cartier_shift (B M K g : Poly) :
    cartier (polar B*(K+M^𝓹*g)) = cartier (polar B*K) + cartier (polar B*g)*M := by
  rw [mul_add,cartier_add,mul_comm (M^𝓹),← mul_assoc (polar B) g,cartier_mul_flat]

/-- 已知临界中心时，参数化全部临界解。 -/
theorem critical_param (hk : monicAt h K) (hK : cartier (polar B*K) = 0)
    (hm : M ≠ 0) (hn : (M^𝓹).natDegree+n ≤ h) (g : Poly) :
    K+M^𝓹*g ∈ criticalClass B (M^𝓹) K h n ↔
    g ∈ vectors n ∧ cartier (polar B*g) = 0 := by
  rw [mem_criticalClass hk hn,add_sub_cancel_left,cartier_shift,hK,zero_add,
    mul_eq_zero,or_iff_left hm]
  unfold Digits
  rw [vector_mul (pow_ne_zero _ hm),and_iff_right (dvd_mul_right _ _)]

/-- 固定余数及高位之后，临界类的大小只取决于剩余自由长度。 -/
theorem critical_class_size (hb : B.Monic) (hs : Squarefree B)
    (hk : monicAt h K) (hK : cartier (polar B*K) = 0)
    (hm : M ≠ 0) (hn : (M^𝓹).natDegree+(2*B.natDegree+d) ≤ h) :
    (criticalClass B (M^𝓹) K h (2*B.natDegree+d)).card =
      𝓺^(B.natDegree+d-d/𝓹) := by
  refine Eq.trans ?_ (full_cartier_size hb hs d)
  symm
  apply card_bij (fun g _ => K+M^𝓹*g)
  · intro g hg
    exact (critical_param hk hK hm hn g).mpr (mem_filter.mp hg)
  · intro x _ y _ hxy
    exact mul_left_cancel₀ (pow_ne_zero _ hm) (add_left_cancel hxy)
  · intro g hg
    obtain ⟨x,_,hx⟩ := (digits_iff (pow_ne_zero _ hm)).mp ((mem_criticalClass hk hn).mp hg).1
    have he : K+M^𝓹*x = g := by rw [← hx,add_sub_cancel]
    exact ⟨x,mem_filter.mpr ((critical_param hk hK hm hn x).mp (he.symm ▸ hg)),he⟩

end
end OddGoldbach.Critical

end CriticalDigits

section CriticalOrigin

/-!
# 固定左因子时右因子的自由参数

先用贝祖等式满足乘积的余数，再对剩余误差作一次除法，使首端也匹配。
模 B 的导数差由平衡窗口修正。最后一次修正要消去的是 Cartier 输出，
它同时带有 B 与 M 两个互素因子，故满射判据正好够用。
-/

open Polynomial Finset
open scoped Classical

namespace OddGoldbach.Critical

noncomputable section

variable {B u v I M K f y : Poly} {n z e a : ℕ}

/-- 用一次长除法同时满足乘积的同余及高位，尚不要求右格同余。 -/
theorem digits_origin (hi : I ≠ 0) (hf : f ≠ 0) (hc : IsCoprime I f)
    (K : Poly) (n : ℕ) : ∃ y, Digits I (f.natDegree+n) (f*y-K) := by
  obtain ⟨a,b,h⟩ := hc
  let T := -a*K
  refine ⟨b*K-I*(T/f), (digits_iff hi).mpr ⟨T % f,mem_vectors.mpr ?_,?_⟩⟩
  · apply (degree_mod_lt T hf).trans_le
    rw [degree_eq_natDegree hf]
    exact_mod_cast Nat.le_add_right _ _
  · have he : f*(b*K)-K = I*T := by
      unfold T
      linear_combination K*h
    linear_combination he - I * (EuclideanDomain.mod_add_div T f)

/-- 若模数是特征次幂，则平移后的导数差也只是乘上该模数。 -/
theorem jet_shift (M y t v : Poly) :
    derivative (y+M^𝓹*t) - v*(y+M^𝓹*t) =
      derivative y - v*y + M^𝓹*(derivative t-v*t) := by
  rw [derivative_add,derivative_mul,derivative_flat]
  ring

/-- 中心在右格内时，所有满足一阶同余的差恰由较短的同格向量给出。 -/
theorem jet_shift_iff (hc : IsCoprime B M) (hy : jet B v y) (t : Poly) :
    jet B v (y+M^𝓹*t) ↔ jet B v t := by
  unfold jet
  rw [jet_shift]
  have hc' : IsCoprime B (M^𝓹) := hc.pow_right
  refine ⟨fun h => hc'.dvd_of_dvd_mul_left ?_, fun h => dvd_add hy (dvd_mul_of_dvd_right h _)⟩
  exact (dvd_add_right hy).mp h

/-- 在保留前两项条件时，还能消去任意给定一阶导数差。 -/
theorem jet_origin (hm : B.Monic) (hs : Squarefree B) (hd : dual B u v)
    (hb : Balanced B u e) (he : e ≤ z) (hbm : IsCoprime B M) (y : Poly) :
    ∃ t ∈ vectors (B.natDegree+z), jet B v (y+M^𝓹*t) := by
  obtain ⟨a,b,h⟩ := (show IsCoprime B (M^𝓹) from hbm.pow_right)
  let r := derivative y-v*y
  obtain ⟨t,ht,ht'⟩ := jet_onto hm hs hd hb he (AdjoinRoot.mk B (-b*r))
  refine ⟨t,ht,?_⟩
  unfold jet
  rw [jet_shift,← AdjoinRoot.mk_eq_zero,map_add,map_mul,ht',← map_mul,← map_add,AdjoinRoot.mk_eq_zero]
  refine ⟨a*r,?_⟩
  change r+M^𝓹*(-b*r) = B*(a*r)
  linear_combination -r*h

/-- 同时满足乘积高位、余数、右格条件的一个中心。 -/
theorem right_origin (hm : B.Monic) (hs : Squarefree B) (hd : dual B u v)
    (hb : Balanced B u e) (he : e ≤ z) (hbm : IsCoprime B M)
    (hM : M ≠ 0) (hf : f ≠ 0) (hc : IsCoprime M f) (K : Poly) :
    ∃ y, jet B v y ∧ Digits (M^𝓹) (f.natDegree+(B.natDegree+z)) (f*y-K) := by
  have hc' : IsCoprime (M^𝓹) f := hc.pow_left
  obtain ⟨y,hy⟩ := digits_origin (pow_ne_zero _ hM) hf hc' K (B.natDegree+z)
  obtain ⟨t,ht,hj⟩ := jet_origin hm hs hd hb he hbm y
  refine ⟨y+M^𝓹*t,hj,?_⟩
  rw [show f*(y+M^𝓹*t)-K = (f*y-K) + f*(M^𝓹*t) by ring]
  exact hy.add ((digits_mul hf hc').mpr
    ((digits_iff (pow_ne_zero _ hM)).mpr ⟨t,ht,rfl⟩))

/-- 已有临界中心时，目标误差恰为短多项式乘 BM。 -/
theorem short_target (hm : B.Monic) (hs : Squarefree B) (hd : dual B u v)
    (hbm : IsCoprime B M) (hM : M ≠ 0) (hf : jet B u f) (hy : jet B v y)
    (hK : cartier (polar B*K) = 0) (hD : Digits (M^𝓹) n (f*y-K))
    (ha : n ≤ 2*B.natDegree + 𝓹*a + (𝓹-1)) :
    ∃ t : Poly, t.degree < a ∧ cartier (polar B*(f*y)) = B*t*M := by
  obtain ⟨Z,hZ,he⟩ := (digits_iff (pow_ne_zero _ hM)).mp hD
  have h₁ : cartier (polar B*(f*y)) = cartier (polar B*Z)*M := by
    have hfy : f*y = K + M^𝓹*Z := by rw [← he,add_sub_cancel]
    rw [hfy,cartier_shift,hK,zero_add]
  have h₂ := dvd_cartier hs hd hf hy
  rw [h₁] at h₂
  obtain ⟨t,ht⟩ := hbm.dvd_of_dvd_mul_right h₂
  refine ⟨t,?_,by rw [h₁,ht]⟩
  apply output_degree (f := 1) hm (mem_vectors.mp hZ)
  · simpa using ha
  · simpa only [one_mul] using ht

/-- 三个给定条件以外，再令配对的 Cartier 输出为零。 -/
theorem critical_origin (hm : B.Monic) (hs : Squarefree B) (hd : dual B u v)
    (hb : Balanced B u e) (he : e ≤ z) (hbm : IsCoprime B M)
    (hM : M ≠ 0) (hf : f ≠ 0) (hc : IsCoprime M f) (hj : jet B u f)
    (hK : cartier (polar B*K) = 0)
    (ha : f.natDegree+(B.natDegree+z) ≤ 2*B.natDegree + 𝓹*a + (𝓹-1))
    (hu : Covers B v f (B.natDegree+z) a) :
    ∃ y, jet B v y ∧ Digits (M^𝓹) (f.natDegree+(B.natDegree+z)) (f*y-K) ∧
      cartier (polar B*(f*y)) = 0 := by
  obtain ⟨y,hy,hD⟩ := right_origin hm hs hd hb he hbm hM hf hc K
  obtain ⟨t,ht,htt⟩ := short_target hm hs hd hbm hM hj hy hK hD ha
  obtain ⟨g,hg,hg',he⟩ := hu t ht
  refine ⟨y-M^𝓹*g,hy.sub (by rw [mul_comm]; exact hg.mul_frob M),?_,?_⟩
  · rw [show f*(y-M^𝓹*g)-K = (f*y-K) - f*(M^𝓹*g) by ring]
    exact hD.sub ((digits_mul hf hc.pow_left).mpr
      ((digits_iff (pow_ne_zero _ hM)).mpr ⟨g,mem_vectors.mpr hg',rfl⟩))
  · rw [mul_sub,mul_sub,cartier_sub,htt,
      show polar B*(f*(M^𝓹*g)) = (polar B*(f*g))*M^𝓹 by ring,cartier_mul_flat,he,sub_self]

end
end OddGoldbach.Critical

end CriticalOrigin

end

section

/-!
Adapted for arbitrary finite fields of odd order from
Conjectures.Goldbach.FfsumMass.CriticalEnergy in CGandGameEngineLearner/goldbach-proofs,
commit 275fa8c, under the Apache License, Version 2.0.
The analytic argument follows Sihan Chen,
Critical polynomials and factorization patterns,
https://hexagonmath.org/2612.01695v1, CC BY 4.0.
-/

open OddCarrier
variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]


section CriticalRank

/-!
# 非线性平移方向的秩

把频率看成多项式上的三元线性泛函。对固定 Q，研究双线性型
(g,z) ↦ λ(Q g z³)，两侧分别取长度 l 与 c 的窗口。其矩阵就是
列间隔为三的系数矩阵，以下改用像空间的维数来定义秩。
-/

open Polynomial Finset Module
open scoped Classical

namespace OddGoldbach.Critical

noncomputable section

/-- 全局频率；有限窗口频率可任取一个线性延拓。 -/
abbrev Frequency := Module.Dual (𝓚) Poly

/-- The coefficients of the right test can be untwisted bijectively.
The probe itself uses a linear substitution on the polynomial variable. -/
def untwist (z : Poly) : Poly := z.map ((frobeniusEquiv 𝓚 𝓹).symm : 𝓚 →+* 𝓚)

theorem untwist_mem {c : ℕ} {z : Poly} (hz : z ∈ vectors c) : untwist z ∈ vectors c :=
  mem_vectors.mpr (lt_of_le_of_lt degree_map_le (mem_vectors.mp hz))

theorem untwist_inj : Function.Injective untwist :=
  Polynomial.map_injective _ (RingEquiv.injective _)

theorem untwist_ne {z : Poly} (hz : z ≠ 0) : untwist z ≠ 0 := by
  intro h
  apply hz
  exact untwist_inj (h.trans (show untwist 0 = 0 from Polynomial.map_zero _).symm)

def cubeLine (c : ℕ) : Window c →ₗ[𝓚] Poly :=
  (expand 𝓚 𝓹).toLinearMap.comp (degreeLT 𝓚 c).subtype

theorem cubeLine_apply {c : ℕ} (z : Window c) : cubeLine c z = (untwist z.val)^𝓹 := by
  change expand 𝓚 𝓹 z.val = _
  rw [untwist,← map_frobenius_expand,← map_expand,Polynomial.map_map,
    frobenius_comp_frobeniusEquiv_symm,Polynomial.map_id]

/-- 用 g 变化探测平移方向得到的线性映射。 -/
def probe (f : Frequency) (Q : Poly) (l c : ℕ) :
    Window l →ₗ[𝓚] Module.Dual (𝓚) (Window c) where
  toFun g := (f.comp (LinearMap.mul (𝓚) Poly (Q*g.val))).comp (cubeLine c)
  map_add' g h := by
    apply LinearMap.ext
    intro z
    change f (Q*(g.val+h.val)*cubeLine c z) =
      f (Q*g.val*cubeLine c z) + f (Q*h.val*cubeLine c z)
    rw [mul_add,add_mul,map_add]
  map_smul' a g := by
    apply LinearMap.ext
    intro z
    change f (Q*(a • g.val)*cubeLine c z) = a • f (Q*g.val*cubeLine c z)
    rw [mul_smul_comm,smul_mul_assoc,map_smul]

/-- 非线性方向秩。 -/
def probeRank (f : Frequency) (Q : Poly) (l c : ℕ) :=
  finrank (𝓚) (LinearMap.range (probe f Q l c))

variable {f g : Frequency} {Q P R : Poly} {l c a j e : ℕ}

/-- 在两个窗口上恢复原双线性型。 -/
theorem probe_apply (f : Frequency) (Q : Poly) (x : Window l) (z : Window c) :
    probe f Q l c x z = f (Q*x.val*(untwist z.val)^𝓹) := by
  change f (Q*x.val*cubeLine c z) = _
  rw [cubeLine_apply]

/-- 秩不超过任一侧窗口长度。 -/
theorem probeRank_le (f : Frequency) (Q : Poly) (l c : ℕ) :
    probeRank f Q l c ≤ l ∧ probeRank f Q l c ≤ c := by
  have h₁ := (probe f Q l c).finrank_range_le
  have h₂ := (LinearMap.range (probe f Q l c)).finrank_le
  rw [window_finrank] at h₁
  rw [Subspace.dual_finrank_eq,window_finrank] at h₂
  exact ⟨h₁,h₂⟩

/-- 若一像空间在另两个的和中，则其维数不超过二者之和。 -/
theorem rank_le_two {V : Type*} [AddCommGroup V] [Module (𝓚) V]
    [Module.Finite (𝓚) V] {S T U : Submodule (𝓚) V}
    (h : S ≤ T ⊔ U) :
    finrank (𝓚) S ≤ finrank (𝓚) T + finrank (𝓚) U := by
  have hl := Submodule.finrank_mono h
  have he := T.finrank_sup_add_finrank_inf_eq U
  omega

/-- 两个频率之差的秩满足三角不等式。 -/
theorem probeRank_sub (f g : Frequency) (Q : Poly) (l c : ℕ) :
    probeRank (f-g) Q l c ≤ probeRank f Q l c + probeRank g Q l c := by
  apply rank_le_two
  rintro _ ⟨x,rfl⟩
  refine Submodule.mem_sup.mpr ⟨_,⟨x,rfl⟩,_,⟨-x,rfl⟩,?_⟩
  rw [map_neg,← sub_eq_add_neg]
  apply LinearMap.ext
  intro z
  rw [LinearMap.sub_apply,probe_apply,probe_apply,probe_apply,LinearMap.sub_apply]

/-- 两个互素同次多项式的短倍数张成完整窗口。 -/
theorem two_span (hp : monicAt e P) (hr : monicAt e R)
    (hc : IsCoprime P R) (he : e ≤ l) {H : Poly} (hh : H ∈ vectors (l+e)) :
    ∃ x ∈ vectors l, ∃ y ∈ vectors l, H = P*x+R*y := by
  obtain ⟨y,hy⟩ := digits_origin hp.1.ne_zero hr.1.ne_zero hc H 0
  obtain ⟨t,ht,heq⟩ := (digits_iff hp.1.ne_zero).mp hy
  rw [add_zero,hr.2] at ht
  have hx : -t ∈ vectors l := by
    rw [mem_vectors,degree_neg]
    exact (mem_vectors.mp ht).trans_le (by exact_mod_cast he)
  have hpt : P*t ∈ vectors (l+e) := by
    rw [add_comm,← hp.2,vector_mul hp.1.ne_zero]
    exact mem_vectors.mpr ((mem_vectors.mp ht).trans_le (by exact_mod_cast he))
  have hr' : R*y ∈ vectors (l+e) := by
    rw [show R*y = P*t+H by rw [← heq,sub_add_cancel]]
    exact vector_add hpt hh
  rw [add_comm,← hr.2,vector_mul hr.1.ne_zero] at hr'
  exact ⟨-t,hx,y,hr',by linear_combination -heq⟩

/-- 一步限制的秩估计。两个互异选择不能同时使秩下降超过一半。 -/
theorem probeRank_two (f : Frequency) (Q : Poly) (c : ℕ)
    (hp : monicAt e P) (hr : monicAt e R) (hc : IsCoprime P R) (he : e ≤ l) :
    probeRank f Q (l+e) c ≤ probeRank f (Q*P) l c + probeRank f (Q*R) l c := by
  apply rank_le_two
  rintro _ ⟨H,rfl⟩
  obtain ⟨x,hx,y,hy,hxy⟩ := two_span hp hr hc he
    (mem_vectors.mpr (mem_degreeLT.mp H.property))
  let X₀ : Window l := ⟨x,mem_degreeLT.mpr (mem_vectors.mp hx)⟩
  let Y₀ : Window l := ⟨y,mem_degreeLT.mpr (mem_vectors.mp hy)⟩
  refine Submodule.mem_sup.mpr ⟨_,⟨X₀,rfl⟩,_,⟨Y₀,rfl⟩,?_⟩
  apply LinearMap.ext
  intro z
  rw [LinearMap.add_apply,probe_apply,probe_apply,probe_apply,hxy,← map_add]
  change f (Q*P*x*(untwist z.val)^𝓹 + Q*R*y*(untwist z.val)^𝓹) = _
  congr 1
  ring

/-- 一个独立素数槽至多有一个造成秩减半以上的选择。 -/
theorem exceptional_rank (f : Frequency) (Q : Poly) (c : ℕ)
    (T : Finset Poly) (ht : ∀ P ∈ T, monicAt e P)
    (hc : ∀ P ∈ T, ∀ R ∈ T, P ≠ R → IsCoprime P R) (he : 2*e ≤ l) :
    (T.filter fun P => 2 * probeRank f (Q*P^2) l c < probeRank f Q (l+2*e) c).card ≤ 1 := by
  have hm (P) (hp : P ∈ T) : monicAt (2*e) (P^2) :=
    ⟨(ht _ hp).1.pow 2,by rw [natDegree_pow,(ht _ hp).2]⟩
  apply card_le_one.mpr
  intro P hp R hr
  obtain ⟨hp,hp'⟩ := mem_filter.mp hp
  obtain ⟨hr,hr'⟩ := mem_filter.mp hr
  by_contra hne
  have h := probeRank_two f Q c (hm _ hp) (hm _ hr) (hc _ hp _ hr hne).pow he
  omega

end
end OddGoldbach.Critical

end CriticalRank

section CriticalFrequency

/-!
# 有限多项式窗口的频率

A primitive additive character separates elements after scaling. We use
linearity to choose such a scale before applying translation invariance.
-/

open Polynomial Finset Module
open scoped Classical

namespace OddGoldbach.Critical

noncomputable section

def additive : AddChar 𝓚 ℂ := AddChar.FiniteField.primitiveChar_to_Complex 𝓚

theorem additive_separates {x : 𝓚} (h : x ≠ 0) : ∃ c : 𝓚, additive (c*x) ≠ 1 := by
  by_contra! hn
  apply AddChar.FiniteField.primitiveChar_to_Complex_isPrimitive 𝓚 h
  ext c
  rw [AddChar.mulShift_apply, mul_comm]
  exact hn c

theorem vector_scale {t : Poly} {m : ℕ} (ht : t ∈ vectors m) (c : 𝓚) : c • t ∈ vectors m :=
  mem_vectors.mpr (mem_degreeLT.mp ((degreeLT 𝓚 m).smul_mem c
    (mem_degreeLT.mpr (mem_vectors.mp ht))))

theorem scale_dvd {I t : Poly} (h : I ∣ t) (c : 𝓚) : I ∣ c • t := by
  rw [← Polynomial.C_mul']
  exact dvd_mul_of_dvd_right h _

def phase (f : Frequency) (g : Poly) : ℂ := additive (f g)

/-- 加法化成相乘。 -/
theorem phase_add (f : Frequency) (x y : Poly) :
    phase f (x+y) = phase f x * phase f y := by
  rw [phase,phase,phase,map_add,AddChar.map_add_eq_mul]

/-- 任意频率在任意点的模长等于一。 -/
theorem phase_norm (f : Frequency) (x : Poly) : ‖phase f x‖ = 1 := AddChar.norm_apply _ _

theorem phase_one (f : Frequency) (x : Poly) (h : f x = 0) : phase f x = 1 := by
  rw [phase,h,AddChar.map_zero_eq_one]

theorem phase_scale (f : Frequency) {x : Poly} (h : f x ≠ 0) :
    ∃ c : 𝓚, phase f (c • x) ≠ 1 := by
  obtain ⟨c,hc⟩ := additive_separates h
  refine ⟨c,?_⟩
  rw [phase, map_smul]
  exact hc

/-- 负点的相位为原相位的共轭。 -/
theorem phase_neg (f : Frequency) (x : Poly) :
    phase f (-x) = starRingEnd ℂ (phase f x) := by
  rw [← Complex.inv_eq_conj (phase_norm f x),phase,phase,map_neg,AddChar.map_neg_eq_inv]

/-- 两频率之差对应相位乘积。 -/
theorem phase_sub (f g : Frequency) (x : Poly) :
    phase (f-g) x = phase f x * starRingEnd ℂ (phase g x) := by
  rw [← phase_neg,phase,phase,phase,LinearMap.sub_apply,sub_eq_add_neg,map_neg,
    AddChar.map_add_eq_mul]

/-- 两个点之差对应的相位。 -/
theorem phase_diff (f : Frequency) (x y : Poly) :
    phase f (x-y) = phase f x * starRingEnd ℂ (phase f y) := by
  rw [sub_eq_add_neg,phase_add,phase_neg]

/-- 在有限窗口内平移求和。 -/
theorem sum_shift {R : Type*} [AddCommMonoid R] {m : ℕ} {t : Poly}
    (ht : t ∈ vectors m) (F : Poly → R) :
    (∑ x ∈ vectors m, F (x+t)) = ∑ x ∈ vectors m, F x := by
  exact sum_bij (fun x _ => x+t) (fun _ hx => vector_add hx ht)
    (fun _ _ _ _ h => add_right_cancel h)
    (fun x hx => ⟨x-t,vector_sub hx ht,sub_add_cancel _ _⟩) (fun _ _ => rfl)

/-- 逐频率选取任意一个全空间延拓。 -/
def extendFreq {m : ℕ} (w : Module.Dual (𝓚) (Window m)) : Frequency :=
  Classical.choose (LinearMap.exists_extend w)

/-- 恢复低次窗口上的已知值。 -/
theorem extend_apply {m : ℕ} (w : Module.Dual (𝓚) (Window m)) (x : Window m) :
    extendFreq w x.val = w x :=
  congrArg (fun L : Module.Dual (𝓚) (Window m) => L x)
    (Classical.choose_spec (LinearMap.exists_extend w))

/-- 延拓不混淆不同的频率。 -/
theorem extend_injective (m : ℕ) : Function.Injective (extendFreq (m := m)) := by
  intro u v he
  apply LinearMap.ext
  intro x
  rw [← extend_apply,← extend_apply,he]

/-- 固定长度窗口上的有限对偶。 -/
abbrev ShortDual (m : ℕ) := Module.Dual (𝓚) (Window m)

local instance dualFinite (m : ℕ) : Finite (ShortDual m) :=
  Module.finite_of_finite (𝓚)

local instance dualFintype (m : ℕ) : Fintype (ShortDual m) := Fintype.ofFinite _

/-- 每个窗口上的频率只保留一个全局代表。 -/
def modes (m : ℕ) : Finset Frequency :=
  (univ : Finset (ShortDual m)).image extendFreq

/-- 频率个数和点数相同。 -/
theorem card_modes (m : ℕ) : (modes m).card = 𝓺^m := by
  rw [modes,card_image_iff.mpr (extend_injective m).injOn,card_univ,← Nat.card_eq_fintype_card,
    Module.natCard_eq_pow_finrank (K := 𝓚),Subspace.dual_finrank_eq,
    window_finrank,Nat.card_eq_fintype_card,order_card]

/-- 不同的频率在窗口内必能区分。 -/
theorem modes_separate {m : ℕ} {f g : Frequency}
    (hf : f ∈ modes m) (hg : g ∈ modes m) (hne : f ≠ g) :
    ∃ x ∈ vectors m, (f-g) x ≠ 0 := by
  obtain ⟨u,_,rfl⟩ := mem_image.mp hf
  obtain ⟨v,_,rfl⟩ := mem_image.mp hg
  by_contra! h
  apply hne
  congr 1
  apply LinearMap.ext
  intro x
  have ht := h x.val (mem_vectors.mpr (mem_degreeLT.mp x.property))
  rw [LinearMap.sub_apply,sub_eq_zero,extend_apply,extend_apply] at ht
  exact ht

/-- 复数求和若被一个非平凡标量保持，就只能为零。 -/
theorem fixed_phase_zero {z a : ℂ} (ha : a ≠ 1) (hz : a*z = z) : z = 0 :=
  (mul_eq_zero.mp (show (a-1)*z = 0 by rw [sub_mul,hz,one_mul,sub_self])).resolve_left
    (sub_ne_zero.mpr ha)

/-- 对所有频率求和得到窗口上的单位脉冲。 -/
theorem sum_modes {m : ℕ} {x : Poly} (hx : x ∈ vectors m) :
    (∑ f ∈ modes m, phase f x) = if x = 0 then (𝓺:ℂ)^m else 0 := by
  by_cases h0 : x = 0
  · rw [ite_eq_left h0,h0]
    simp [phase,AddChar.map_zero_eq_one,card_modes]
  rw [ite_eq_right h0,modes,sum_image (extend_injective m).injOn]
  let X₀ : Window m := ⟨x,mem_degreeLT.mpr (mem_vectors.mp hx)⟩
  let b : ShortDual m := (lcoeff (𝓚) x.natDegree).comp (degreeLT (𝓚) m).subtype
  have hb : b X₀ ≠ 0 := leadingCoeff_ne_zero.mpr h0
  obtain ⟨d,hd⟩ := additive_separates hb
  let B := d • b
  apply fixed_phase_zero (a := phase (extendFreq B) x)
  · change additive (extendFreq B X₀.val) ≠ 1
    rw [extend_apply]
    exact hd
  · rw [mul_sum]
    refine Eq.trans ?_ (Equiv.sum_comp (Equiv.addLeft B) (fun w => phase (extendFreq w) x))
    apply sum_congr rfl
    intro u _
    change additive (extendFreq B X₀.val) * additive (extendFreq u X₀.val) =
      additive (extendFreq (B+u) X₀.val)
    rw [extend_apply,extend_apply,extend_apply,LinearMap.add_apply,AddChar.map_add_eq_mul]

end
end OddGoldbach.Critical

end CriticalFrequency

section CriticalRelation

/-!
# 低秩频率的局部关系

取任意连续 j+1 个特征次幂列。如果秩至多 j，则这些列上的低次多项式
空间到像空间对偶不是单射。两个相同像之差给出所求非零关系。
再利用公共倍式 I 消去各个关系的分母，将重叠的低次窗口接起来。
-/

open Polynomial Finset Module
open scoped Classical

namespace OddGoldbach.Critical

noncomputable section

variable {f : Frequency} {Q I : Poly} {l c a j n m : ℕ}

/-- 将多项式乘 X^a 移到指定窗口。 -/
def windowShift (h : a+j < c) : Window (j+1) →ₗ[𝓚] Window c :=
  (((LinearMap.mul (𝓚) Poly ((X : Poly)^a)).comp
    (degreeLT (𝓚) (j+1)).subtype)).codRestrict (degreeLT (𝓚) c) (by
      intro x
      apply mem_degreeLT.mpr
      change ((X : Poly)^a*x.val).degree < c
      have he : (X : Poly)^a*x.val ∈ vectors (((X : Poly)^a).natDegree+(j+1)) :=
        (vector_mul (monic_X_pow _).ne_zero).mpr (mem_vectors.mpr (mem_degreeLT.mp x.property))
      rw [natDegree_X_pow] at he
      exact (mem_vectors.mp he).trans_le (by exact_mod_cast (show a+(j+1) ≤ c by omega)))

/-- 若低次窗口比像空间长，核必非零。 -/
theorem short_relation {V : Type} [AddCommGroup V] [Module (𝓚) V]
    (L : Window (j+1) →ₗ[𝓚] V)
    (hr : finrank (𝓚) (LinearMap.range L) ≤ j) :
    ∃ p, p ≠ 0 ∧ L p = 0 := by
  have hn : ¬Function.Injective L := by
    intro hi
    rw [LinearMap.finrank_range_of_inj hi,window_finrank] at hr
    omega
  unfold Function.Injective at hn
  push Not at hn
  obtain ⟨x,y,hxy,hne⟩ := hn
  exact ⟨x-y,sub_ne_zero.mpr hne,by rw [map_sub,hxy,sub_self]⟩

theorem untwist_shift (hc : a+j < c) (p : Window (j+1)) :
    untwist (windowShift hc p).val = X^a * untwist p.val := by
  have he : (windowShift hc p).val = X^a * p.val := rfl
  rw [he,untwist,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X]
  rfl

set_option maxHeartbeats 500000 in
/-- 任意连续 j+1 列都有非零的多项式关系。 -/
theorem probe_relation (hr : probeRank f Q l c ≤ j) (hc : a+j < c) :
    ∃ p ∈ vectors (j+1), p ≠ 0 ∧
      ∀ g ∈ vectors l, f (Q*g*(X^a*p)^𝓹) = 0 := by
  let A := probe f Q l c
  let L := A.flip.comp (windowShift hc)
  have hsub : LinearMap.range L ≤ LinearMap.range A.dualMap := by
    rintro _ ⟨x,rfl⟩
    exact ⟨Module.Dual.eval (𝓚) (Window c) (windowShift hc x),rfl⟩
  have hle := Submodule.finrank_mono hsub
  rw [LinearMap.finrank_range_dualMap_eq_finrank_range] at hle
  obtain ⟨p,hp,he⟩ := short_relation L (hle.trans hr)
  refine ⟨untwist p.val,untwist_mem (mem_vectors.mpr (mem_degreeLT.mp p.property)),
    untwist_ne (fun h => hp (Subtype.ext h)),?_⟩
  intro g hg
  let G : Window l := ⟨g,mem_degreeLT.mpr (mem_vectors.mp hg)⟩
  have htest : probe f Q l c G (windowShift hc p) = 0 :=
    congrArg (fun h : Module.Dual (𝓚) (Window l) => h G) he
  rw [probe_apply,untwist_shift] at htest
  exact htest

/-- 低次非零关系的特征次幂都整除 I。 -/
def Universal (I : Poly) (j : ℕ) : Prop :=
  I ≠ 0 ∧ ∀ p ∈ vectors (j+1), p ≠ 0 → p^𝓹 ∣ I

/-- 任意一个连续列窗口都消去 X^(p*a) I 乘低次多项式的频率。 -/
theorem universal_block (hr : probeRank f 1 l c ≤ j) (hc : a+j < c)
    (hi : Universal I j) (hl : I.natDegree+n ≤ l) :
    ∀ g ∈ vectors n, f (I*(X^(𝓹*a)*g)) = 0 := by
  obtain ⟨p,hp,hp0,hrel⟩ := probe_relation hr hc
  obtain ⟨R,hR⟩ := hi.2 p hp hp0
  have hr₀ : R ≠ 0 := fun hz => hi.1 (by rw [hR,hz,mul_zero])
  have hd : R.natDegree ≤ I.natDegree := natDegree_le_of_dvd ⟨p^𝓹,by rw [hR,mul_comm]⟩ hi.1
  intro g hg
  have hRg : R*g ∈ vectors l := mem_vectors.mpr
    ((mem_vectors.mp ((vector_mul hr₀).mpr hg)).trans_le
      (by exact_mod_cast (show R.natDegree+n ≤ l by omega)))
  have h := hrel _ hRg
  rw [hR,show p^𝓹*R*(X^(𝓹*a)*g) = 1*(R*g)*(X^a*p)^𝓹 by
    rw [mul_comm 𝓹 a,pow_mul,mul_pow]; ring]
  exact h

/-- 相邻的移位窗口只要各自长度至少为特征数，即可拼成一个连续窗口。 -/
theorem join_windows (f : Frequency) (I : Poly) (hn : 𝓹 ≤ n)
    (h : ∀ b ≤ a, ∀ g ∈ vectors n, f (I*(X^(𝓹*b)*g)) = 0) :
    ∀ g ∈ vectors (𝓹*a+n), f (I*g) = 0 := by
  induction a with
  | zero =>
    intro g hg
    simpa only [Nat.mul_zero,pow_zero,one_mul] using
      h 0 le_rfl g (by simpa only [Nat.mul_zero,zero_add] using hg)
  | succ a ih =>
    intro g hg
    let P := (X : Poly)^(𝓹*(a+1))
    have hp : P ≠ 0 := (monic_X_pow _).ne_zero
    have hd : P.natDegree = 𝓹*(a+1) := natDegree_X_pow _
    have hrem : g % P ∈ vectors (𝓹*a+n) := by
      apply mem_vectors.mpr
      apply (degree_mod_lt g hp).trans_le
      rw [degree_eq_natDegree hp,hd]
      exact_mod_cast (show 𝓹*(a+1) ≤ 𝓹*a+n by rw [mul_add,mul_one]; omega)
    have hrem' : g % P ∈ vectors (𝓹*(a+1)+n) := mem_vectors.mpr
      ((mem_vectors.mp hrem).trans_le
        (by exact_mod_cast (show 𝓹*a+n ≤ 𝓹*(a+1)+n by rw [mul_add,mul_one]; omega)))
    have hdiv : g/P ∈ vectors n := by
      rw [← vector_mul hp,hd,show P*(g/P)=g-g % P by
        linear_combination EuclideanDomain.mod_add_div g P]
      exact vector_sub hg hrem'
    have h₁ := ih (fun b hb => h b (by omega)) _ hrem
    have h₂ := h (a+1) le_rfl _ hdiv
    calc
      _ = f (I*(g % P+P*(g/P))) := by rw [EuclideanDomain.mod_add_div]
      _ = 0 := by rw [mul_add,map_add,h₁,zero_add]; exact h₂

/-- 低秩频率只依赖模 I 的余数和 p(j+1) 个高位。 -/
theorem low_rank_digits (hr : probeRank f 1 l c ≤ j) (hc : j < c)
    (hi : Universal I j) (hl : I.natDegree+𝓹 ≤ l) (hm : m ≤ l+𝓹*c)
    {g : Poly} (hg : I ∣ g) (ht : g ∈ vectors (m-𝓹*(j+1))) : f g = 0 := by
  let n := l-I.natDegree
  let a := c-j-1
  have h₀ : 𝓹 ≤ n := by unfold n; omega
  have h₁ : ∀ b ≤ a, ∀ p ∈ vectors n, f (I*(X^(𝓹*b)*p)) = 0 := by
    intro b hb
    exact universal_block hr (by unfold a at hb; omega) hi (by unfold n; omega)
  have ha : 𝓹*c = 𝓹*a + 𝓹*(j+1) := by rw [← mul_add,show a+(j+1)=c by unfold a; omega]
  obtain ⟨q,rfl⟩ := hg
  apply join_windows f I h₀ h₁
  rw [← vector_mul hi.1]
  exact mem_vectors.mpr ((mem_vectors.mp ht).trans_le
    (by exact_mod_cast (show m-𝓹*(j+1) ≤ I.natDegree+(𝓹*a+n) by unfold n; omega)))

end
end OddGoldbach.Critical

end CriticalRelation

end

section

/-!
Adapted for arbitrary finite fields of odd order from
Conjectures.Goldbach.FfsumMass.CriticalEnergy in CGandGameEngineLearner/goldbach-proofs,
commit 275fa8c, under the Apache License, Version 2.0.
The analytic argument follows Sihan Chen,
Critical polynomials and factorization patterns,
https://hexagonmath.org/2612.01695v1, CC BY 4.0.
-/

open OddCarrier
variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]


section CriticalPlane

/-!
# 三元正交平面的短点数

给定本原法向 (P,A,B)。求平面上的短点数可以先模 P 消掉首坐标。
若平面内已有两个独立的短向量，就用它们后两坐标组成二阶矩阵。
对任意待缩短的向量，用克拉默公式求有理坐标，逐项去掉整商。
剩下的两个坐标自动变短，而模 P 的值没有变化。
因此右侧的余类映射满射，无需求出全部关系的约化基。
-/

open Polynomial Finset Module
open scoped Classical

namespace OddGoldbach.Critical

noncomputable section

variable {P A B p q r s : Poly} {k n : ℕ}

/-- 两个短窗口相乘的次数上界。 -/
theorem vector_product {f g : Poly} (hf : f ∈ vectors n) (hg : g ∈ vectors k) :
    f*g ∈ vectors (n+k) := by
  by_cases h0 : f = 0
  · rw [h0,zero_mul,mem_vectors,degree_zero]
    exact WithBot.bot_lt_coe _
  have hl := mem_vectors.mp hf
  rw [degree_eq_natDegree h0] at hl
  have hle : f.natDegree < n := by exact_mod_cast hl
  exact mem_vectors.mpr ((mem_vectors.mp ((vector_mul h0).mpr hg)).trans_le
    (by exact_mod_cast Nat.add_le_add_right hle.le k))

/-- 除去短向量的多项式倍数后，第一坐标的余项也短。 -/
theorem reduce_component {D U C H : Poly} (hD : D ≠ 0)
    (hp : p ∈ vectors k) (hr : r ∈ vectors k)
    (he : D*U = C*p+H*r) :
    U - p*(C/D) - r*(H/D) ∈ vectors k := by
  rw [← vector_mul hD,
    show D*(U-p*(C/D)-r*(H/D)) = (C % D)*p + (H % D)*r by
      linear_combination he - p*(EuclideanDomain.mod_add_div C D) -
        r*(EuclideanDomain.mod_add_div H D)]
  have hm (x : Poly) : x % D ∈ vectors D.natDegree := mem_vectors.mpr
    ((degree_mod_lt x hD).trans_le (degree_eq_natDegree hD).le)
  exact vector_add (vector_product (hm C) hp) (vector_product (hm H) hr)

/-- 本原性给出任意余类的一个表达式，暂不限制次数。 -/
theorem primitive.rep (h : primitive P A B) (t : AdjoinRoot P) :
    ∃ U V : Poly, AdjoinRoot.mk P (A*U+B*V) = t := by
  obtain ⟨f,rfl⟩ := (AdjoinRoot.mk_surjective (g := P)) t
  obtain ⟨x,y,z,he⟩ := h.bezout
  refine ⟨y*f,z*f,sub_eq_zero.mp ?_⟩
  rw [← map_sub,AdjoinRoot.mk_eq_zero]
  exact ⟨-x*f,by linear_combination f*he⟩

/-- 两个独立短向量足以保证模 P 线性映射满射。 -/
theorem pairMap_of_independent (h : primitive P A B)
    (hp : p ∈ vectors k) (hq : q ∈ vectors k) (hr : r ∈ vectors k) (hs : s ∈ vectors k)
    (h₁ : P ∣ A*p+B*q) (h₂ : P ∣ A*r+B*s) (hD : p*s-q*r ≠ 0) :
    Function.Surjective (pairMap P A B k) := by
  intro t
  obtain ⟨U,V,ht⟩ := h.rep t
  let D := p*s-q*r
  let C := U*s-V*r
  let H := V*p-U*q
  let y := U-p*(C/D)-r*(H/D)
  let z := V-q*(C/D)-s*(H/D)
  have hy : y ∈ vectors k := reduce_component hD hp hr (by unfold C H; ring)
  have hz : z ∈ vectors k := reduce_component hD hq hs (by unfold C H; ring)
  refine ⟨(⟨y,mem_degreeLT.mpr (mem_vectors.mp hy)⟩,
    ⟨z,mem_degreeLT.mpr (mem_vectors.mp hz)⟩),?_⟩
  -- 除去的是两个已知短关系的整倍数，模 P 余数不变。
  change AdjoinRoot.mk P A * AdjoinRoot.mk P y + AdjoinRoot.mk P B * AdjoinRoot.mk P z = t
  rw [← map_mul,← map_mul,← map_add,← ht,← sub_eq_zero,← map_sub,AdjoinRoot.mk_eq_zero]
  obtain ⟨a,ha⟩ := h₁
  obtain ⟨b,hb⟩ := h₂
  refine ⟨-a*(C/D)-b*(H/D),?_⟩
  unfold y z
  linear_combination -(C/D)*ha - (H/D)*hb

/-- 窗口已经容纳完整余数时，不需要独立短向量。 -/
theorem pairMap_of_full (h : primitive P A B) (hp : P ≠ 0) (hk : P.natDegree ≤ k) :
    Function.Surjective (pairMap P A B k) := by
  intro t
  obtain ⟨U,V,ht⟩ := h.rep t
  obtain ⟨y,hy⟩ := residue_onto hp hk (AdjoinRoot.mk P U)
  obtain ⟨z,hz⟩ := residue_onto hp hk (AdjoinRoot.mk P V)
  refine ⟨(y,z),?_⟩
  change AdjoinRoot.mk P A * residue P k y + AdjoinRoot.mk P B * residue P k z = t
  rw [hy,hz,← map_mul,← map_mul,← map_add,ht]

/-- 短向量给满余数时，模关系的核恰有 2k−deg P 个自由系数。 -/
theorem pairMap_rank (hp : P ≠ 0) (hs : Function.Surjective (pairMap P A B k)) :
    P.natDegree ≤ 2*k ∧ Nat.card (LinearMap.ker (pairMap P A B k)) = 𝓺^(2*k-P.natDegree) := by
  let : Module.Finite (𝓚) (AdjoinRoot P) := (AdjoinRoot.powerBasis hp).finite
  have he := (pairMap P A B k).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hs,finrank_top,Module.finrank_eq_card_basis
    (AdjoinRoot.powerBasis hp).basis,Fintype.card_fin,AdjoinRoot.powerBasis_dim,
    Module.finrank_prod,window_finrank] at he
  have hr : finrank (𝓚) (LinearMap.ker (pairMap P A B k)) = 2*k-P.natDegree := by omega
  refine ⟨by omega,?_⟩
  rw [Module.natCard_eq_pow_finrank (K := 𝓚),hr,Nat.card_eq_fintype_card,order_card]

/-- 任意一族短模关系的数量上界，以不重的后两坐标标记。
外层平面计数时，P 非零将保证首坐标可以唯一恢复。 -/
theorem projected_count {ι : Type*} (hp : P ≠ 0) (hs : Function.Surjective (pairMap P A B k))
    (T : Finset ι) (x y : ι → Poly)
    (hc : ∀ t ∈ T, x t ∈ vectors k ∧ y t ∈ vectors k ∧ P ∣ A*x t+B*y t)
    (hi : Set.InjOn (fun t => (x t,y t)) ↑T) :
    T.card ≤ 𝓺^(2*k-P.natDegree) := by
  let K := LinearMap.ker (pairMap P A B k)
  let : Finite K := Module.finite_of_finite (𝓚)
  let code : ↥T → K := fun t =>
    ⟨(⟨x t,mem_degreeLT.mpr (mem_vectors.mp (hc t t.property).1)⟩,
      ⟨y t,mem_degreeLT.mpr (mem_vectors.mp (hc t t.property).2.1)⟩),by
      change AdjoinRoot.mk P A * AdjoinRoot.mk P (x t) +
        AdjoinRoot.mk P B * AdjoinRoot.mk P (y t) = 0
      rw [← map_mul,← map_mul,← map_add,AdjoinRoot.mk_eq_zero]
      exact (hc t t.property).2.2⟩
  have hinj : Function.Injective code := by
    intro t w h
    apply Subtype.ext (hi t.property w.property _)
    exact congrArg (fun r : K => (r.val.1.val,r.val.2.val)) h
  have hle := Nat.card_le_card_of_injective code hinj
  rw [Nat.card_eq_fintype_card,Fintype.card_coe] at hle
  exact hle.trans_eq (pairMap_rank hp hs).2

end
end OddGoldbach.Critical

end CriticalPlane

section CriticalTriple

/-!
# 三元组的本原方向与外积

向量由三个多项式组成。非零向量可以提出首一的最大公因子，
余下的本原三元组没有公共非常数因子。外积为零时可用贝祖等式
把另一向量写成本原方向的整倍数。正交平面上的两点若独立，
外积提供唯一的法向直线。
-/

open Polynomial Finset
open scoped Classical

namespace OddGoldbach.Critical

noncomputable section

/-- 多项式三元组。 -/
abbrev Tri := Fin 3 → Poly

/-- 三个分量都限制在同一个低次窗口。 -/
def triBox (k : ℕ) : Finset Tri := Fintype.piFinset fun _ : Fin 3 => vectors k

/-- 逐坐标的窗口条件。 -/
theorem mem_triBox {x : Tri} {k : ℕ} : x ∈ triBox k ↔ ∀ i, x i ∈ vectors k :=
  Fintype.mem_piFinset

/-- 公共长度 k 的三元盒恰有 3k 个自由系数。 -/
theorem card_triBox (k : ℕ) : (triBox k).card = 𝓺^(3*k) := by
  rw [triBox,Fintype.card_piFinset]
  simp only [card_vectors,prod_const,card_univ,Fintype.card_fin,← pow_mul,mul_comm k 3]

/-- 正交的多项式恒等式。 -/
def Orth (x y : Tri) : Prop := ∑ i, x i*y i = 0

/-- 坐标循环取向的外积。 -/
def wedge (x y : Tri) : Tri :=
  fun i => x (i+1)*y (i+2)-x (i+2)*y (i+1)

/-- 用多项式逐坐标缩放。 -/
def scaleTri (D : Poly) (x : Tri) : Tri := fun i => D*x i

/-- 各坐标最大公因子取首一形式。 -/
def contentTri (x : Tri) : Poly := univ.gcd x

/-- 一个三元组为本原向量。 -/
def Prim (x : Tri) : Prop := ∀ D : Poly, (∀ i, D ∣ x i) → IsUnit D

/-- 最高次数为 m，包括至少一个恰为 m 次的坐标。 -/
def Peak (x : Tri) (m : ℕ) : Prop :=
  x ∈ triBox (m+1) ∧ ∃ i, x i ≠ 0 ∧ (x i).natDegree = m

variable {x y z : Tri} {D : Poly} {k m : ℕ}

/-- 非零坐标的次数上界。 -/
theorem short_degree {f : Poly} (hf : f ∈ vectors k) (hn : f ≠ 0) : f.natDegree < k := by
  have hl := mem_vectors.mp hf
  rw [degree_eq_natDegree hn] at hl
  exact_mod_cast hl

/-- 任一非零三元组都有某个最高次数。 -/
theorem peak_exists (hx : x ≠ 0) : ∃ m, Peak x m := by
  obtain ⟨i,_,hi⟩ := exists_max_image univ (fun j => (x j).degree) univ_nonempty
  have hn : x i ≠ 0 := by
    intro he
    apply hx
    funext j
    have hh := hi j (mem_univ _)
    rw [he,degree_zero,le_bot_iff,degree_eq_bot] at hh
    exact hh
  refine ⟨(x i).natDegree, mem_triBox.mpr ?_,i,hn,rfl⟩
  intro j
  apply mem_vectors.mpr
  apply (hi j (mem_univ _)).trans_lt
  rw [degree_eq_natDegree hn]
  exact_mod_cast Nat.lt_succ_self _

/-- 有最高次数 m 的向量必非零。 -/
theorem Peak.ne_zero (h : Peak x m) : x ≠ 0 := by
  obtain ⟨i,hi,_⟩ := h.2
  exact fun he => hi (congrFun he i)

/-- 倍数仍在短盒时，缩放量的次数不能太大。 -/
theorem Peak.scale_bound (h : Peak x m) (hs : scaleTri D x ∈ triBox k) :
    D ∈ vectors (k-m) := by
  by_cases h0 : D = 0
  · rw [h0,mem_vectors,degree_zero]
    exact WithBot.bot_lt_coe _
  obtain ⟨i,hi,hj⟩ := h.2
  have hl := short_degree (mem_triBox.mp hs i) (mul_ne_zero h0 hi)
  change (D*x i).natDegree < k at hl
  rw [natDegree_mul h0 hi,hj] at hl
  rw [mem_vectors,degree_eq_natDegree h0]
  exact_mod_cast (show D.natDegree < k-m by omega)

/-- 从任一个坐标开始的三项循环枚举全部指标。 -/
theorem fin_three_cycle (i j : Fin 3) : j = i ∨ j = i+1 ∨ j = i+2 := by
  exact (by decide : ∀ i j : Fin 3, j = i ∨ j = i+1 ∨ j = i+2) i j

/-- 本原性保证任意循环顺序都给出本原三元组。 -/
theorem Prim.cycle (h : Prim x) (i : Fin 3) : primitive (x i) (x (i+1)) (x (i+2)) := by
  intro D h₁ h₂ h₃
  apply h D
  intro j
  rcases fin_three_cycle i j with rfl | rfl | rfl <;> assumption

/-- 公因子指定为首一的最大公因子。 -/
theorem content_monic (hx : x ≠ 0) : (contentTri x).Monic := by
  have hc : contentTri x ≠ 0 := by
    intro h
    exact hx (funext fun i => Finset.gcd_eq_zero_iff.mp h i (mem_univ _))
  exact (normalize_eq_self_iff_monic hc).mp Finset.normalize_gcd

/-- 提出内容后得到本原三元组。 -/
theorem primitive_part (hx : x ≠ 0) :
    ∃ y : Tri, Prim y ∧ x = scaleTri (contentTri x) y := by
  choose y hy using fun i => (show contentTri x ∣ x i from Finset.gcd_dvd (mem_univ i))
  refine ⟨y,?_,funext hy⟩
  intro D hD
  have he : contentTri x * D ∣ contentTri x := by
    apply Finset.dvd_gcd
    intro i _
    rw [hy i]
    exact mul_dvd_mul_left _ (hD i)
  obtain ⟨c,hc⟩ := he
  apply isUnit_of_dvd_one
  refine ⟨c,mul_left_cancel₀ (content_monic hx).ne_zero ?_⟩
  rw [mul_one,← mul_assoc]
  exact hc

/-- 规定从任一坐标起读出三个分量。 -/
theorem tri_sum (x : Tri) (i : Fin 3) :
    ∑ j, x j = x i+x (i+1)+x (i+2) := by
  rw [Fin.sum_univ_three]
  fin_cases i
  · rfl
  · change x 0+x 1+x 2 = x 1+x 2+x 0
    ring
  · change x 0+x 1+x 2 = x 2+x 0+x 1
    ring

/-- 对称性。 -/
theorem Orth.symm (h : Orth x y) : Orth y x := by
  unfold Orth
  simpa only [mul_comm] using (show ∑ i, x i*y i = 0 from h)

/-- 将正交关系放入指定循环次序。 -/
theorem Orth.atIndex (h : Orth x y) (i : Fin 3) :
    x i*y i + x (i+1)*y (i+1) + x (i+2)*y (i+2) = 0 := by
  rw [← tri_sum (fun j => x j*y j) i]
  exact h

/-- 去除非零缩放量不改变正交性。 -/
theorem orth_scale (hD : D ≠ 0) : Orth (scaleTri D x) y ↔ Orth x y := by
  unfold Orth scaleTri
  simp only [mul_assoc,← mul_sum,mul_eq_zero,or_iff_right hD]

/-- 外积与每一个输入向量都正交。 -/
theorem wedge_orth (x y : Tri) : Orth (wedge x y) x ∧ Orth (wedge x y) y := by
  have h₀ : wedge x y 0 = x 1*y 2-x 2*y 1 := rfl
  have h₁ : wedge x y 1 = x 2*y 0-x 0*y 2 := rfl
  have h₂ : wedge x y 2 = x 0*y 1-x 1*y 0 := rfl
  unfold Orth
  simp only [Fin.sum_univ_three,h₀,h₁,h₂]
  constructor <;> ring

/-- 外积为零意味着任意两列的二阶子式都为零。 -/
theorem wedge_zero_relation (h : wedge x y = 0) (i j : Fin 3) :
    x i*y j = x j*y i := by
  have h₀ : x 1*y 2-x 2*y 1 = 0 := congrFun h 0
  have h₁ : x 2*y 0-x 0*y 2 = 0 := congrFun h 1
  have h₂ : x 0*y 1-x 1*y 0 = 0 := congrFun h 2
  fin_cases i <;> fin_cases j
  · rfl
  · exact sub_eq_zero.mp h₂
  · exact (sub_eq_zero.mp h₁).symm
  · exact (sub_eq_zero.mp h₂).symm
  · rfl
  · exact sub_eq_zero.mp h₀
  · exact sub_eq_zero.mp h₁
  · exact (sub_eq_zero.mp h₀).symm
  · rfl

/-- 本原向量张成的有理直线中的整点都是其多项式倍数。 -/
theorem Prim.multiple (hp : Prim x) (h : wedge x y = 0) :
    ∃ D, y = scaleTri D x := by
  obtain ⟨a,b,c,he⟩ := (hp.cycle 0).bezout
  change x 0*a+x 1*b+x 2*c = 1 at he
  refine ⟨y 0*a+y 1*b+y 2*c,?_⟩
  funext i
  unfold scaleTri
  linear_combination -(y i)*he + a*(wedge_zero_relation h 0 i) +
    b*(wedge_zero_relation h 1 i) + c*(wedge_zero_relation h 2 i)

/-- 抽出第一项的缩放系数。 -/
theorem wedge_scale (D : Poly) (x y : Tri) :
    wedge (scaleTri D x) y = scaleTri D (wedge x y) := by
  funext i
  unfold wedge scaleTri
  ring

/-- 非零缩放量可以从向量等式中消去。 -/
theorem scale_eq_zero (hD : D ≠ 0) (h : scaleTri D x = 0) : x = 0 := by
  funext i
  exact (mul_eq_zero.mp (show D*x i = 0 from congrFun h i)).resolve_left hD

end
end OddGoldbach.Critical

end CriticalTriple


section CriticalSeparation

/-!
# 短筛模数与低秩频率的分离

若筛模数全由次数高于 j 的素因子组成，任意次数至多 j 的非零
多项式在这些素因子处均为单位。低秩给出的首个窗口关系乘数可逆，
因而通过该模数的低秩频率在整个窗口上必定为零。
-/

open Polynomial Finset
open scoped Classical

namespace OddGoldbach.Critical

noncomputable section

variable {f : Frequency} {m l c j : ℕ} {I : Poly}

/-- 用频率的核包含模数倍数来表示由余数决定。 -/
def Through (m : ℕ) (I : Poly) (f : Frequency) : Prop :=
  ∀ g ∈ vectors m, I ∣ g → f g = 0

/-- 素因子次数超过 j 的模数与全部 j 次以下的非零多项式互素。 -/
theorem rough_coprime {S : Finset Poly}
    (hs : ∀ P ∈ S, Irreducible P ∧ j < P.natDegree) {p : Poly}
    (hp : p ∈ vectors (j+1)) (hne : p ≠ 0) : IsCoprime (∏ P ∈ S, P) p := by
  apply IsCoprime.prod_left
  intro P hP
  apply (hs P hP).1.coprime_iff_not_dvd.mpr
  intro hd
  have h₁ := natDegree_le_of_dvd hd hne
  have h₂ := short_degree hp hne
  have h₃ := (hs P hP).2
  omega

/-- 低秩关系和余数代表足够推出全窗口为零。 -/
theorem rank_separation (hr : probeRank f 1 l c ≤ j) (hc : j < c)
    (hm : l+𝓹*j ≤ m) (hi : I ≠ 0) (hd : I.natDegree ≤ l)
    (hu : ∀ p ∈ vectors (j+1), p ≠ 0 → IsCoprime I p)
    (ht : Through m I f) :
    ∀ x ∈ vectors m, f x = 0 := by
  obtain ⟨p,hp,hp0,hrel⟩ := probe_relation hr (a := 0) (by omega)
  have hdeg := short_degree hp hp0
  have hcop : IsCoprime I (p^𝓹) := (hu p hp hp0).pow_right
  obtain ⟨a,b,he⟩ := hcop
  intro x hx
  let g := (b*x) % I
  have hg : g ∈ vectors l := by
    apply mem_vectors.mpr
    apply (degree_mod_lt (b*x) hi).trans_le
    rw [degree_eq_natDegree hi]
    exact_mod_cast hd
  have hfg : f (p^𝓹*g) = 0 := by
    simpa only [one_mul,pow_zero,mul_comm g] using hrel g hg
  have hs : p^𝓹*g ∈ vectors m := by
    apply mem_vectors.mpr
    apply (mem_vectors.mp ((vector_mul (pow_ne_zero 𝓹 hp0)).mpr hg)).trans_le
    rw [natDegree_pow]
    exact_mod_cast (show 𝓹*p.natDegree+l ≤ m by have := Nat.mul_le_mul_left 𝓹 (show p.natDegree ≤ j by omega); omega)
  have hdv : I ∣ x-p^𝓹*g := by
    refine ⟨a*x + p^𝓹*((b*x)/I),?_⟩
    unfold g
    linear_combination -x*he - p^𝓹*(EuclideanDomain.mod_add_div (b*x) I)
  have h := ht _ (vector_sub hx hs) hdv
  rwa [map_sub,hfg,sub_zero] at h

/-- 给定任一非零频率，可以找到筛模数的倍数使其值非零。 -/
theorem rank_shift (hr : probeRank f 1 l c ≤ j) (hc : j < c)
    (hm : l+𝓹*j ≤ m) {S : Finset Poly}
    (hs : ∀ P ∈ S, Irreducible P ∧ j < P.natDegree)
    (hd : (∏ P ∈ S, P).natDegree ≤ l) (hne : ∃ x ∈ vectors m, f x ≠ 0) :
    ∃ g ∈ vectors m, (∏ P ∈ S, P) ∣ g ∧ f g ≠ 0 := by
  by_contra! h
  have hi : (∏ P ∈ S, P) ≠ 0 := prod_ne_zero_iff.mpr fun _ hP => (hs _ hP).1.ne_zero
  obtain ⟨x,hx,hf⟩ := hne
  exact hf (rank_separation hr hc hm hi hd (fun _ hp h0 => rough_coprime hs hp h0) h x hx)

end
end OddGoldbach.Critical

end CriticalSeparation

section CriticalFourier

/-!
# 普通和筛权下的帕塞瓦尔公式

对三个系数方向的二次字符消去，前置步骤是从精确的加法
平移不变性得到频谱限制。所有频率系数按窗口点数归一化，
空间侧使用未归一化总和。乘以短模数的周期筛权后，
低秩频率的交叉项仍然为零。
-/

open Polynomial Finset
open scoped Classical

namespace OddGoldbach.Critical

noncomputable section

/-- 频率系数，空间侧除以窗口点数。 -/
def fourier (m : ℕ) (F : Poly → ℂ) (f : Frequency) : ℂ :=
  (∑ x ∈ vectors m, F x * starRingEnd ℂ (phase f x)) / (𝓺:ℂ)^m

/-- 从任意频率子集重建相应的波。 -/
def wave (T : Finset Frequency) (b : Frequency → ℂ) (x : Poly) : ℂ :=
  ∑ f ∈ T, b f * phase f x

variable {m l c j : ℕ} {T : Finset Frequency} {f g : Frequency}
  {x t : Poly} {F : Poly → ℂ}

/-- 相位差的平移平均。 -/
theorem phase_sum_zero (ht : t ∈ vectors m) (hne : f t ≠ 0)
    (hF : ∀ b : 𝓚, ∀ x ∈ vectors m, F (x+b • t) = F x) :
    (∑ x ∈ vectors m, F x * phase f x) = 0 := by
  obtain ⟨b,hb⟩ := phase_scale f hne
  apply fixed_phase_zero hb
  rw [mul_sum]
  refine Eq.trans ?_ (sum_shift (vector_scale ht b) (fun x => F x * phase f x))
  exact sum_congr rfl fun x hx => by rw [hF b x hx,phase_add]; ring

/-- 一维不变平移已足以使不相容的傅里叶系数为零。 -/
theorem fourier_zero (ht : t ∈ vectors m) (hne : f t ≠ 0)
    (hF : ∀ b : 𝓚, ∀ x ∈ vectors m, F (x+b • t) = F x) : fourier m F f = 0 := by
  have h := phase_sum_zero (f := -f) ht (by simpa using hne) hF
  have he (x : Poly) : phase (-f) x = starRingEnd ℂ (phase f x) := by
    rw [← phase_neg,phase,phase,LinearMap.neg_apply,map_neg f]
  simp_rw [he] at h
  rw [fourier,h,zero_div]

/-- 有限窗口上的逐点傅里叶反演。 -/
theorem inversion (F : Poly → ℂ) (hx : x ∈ vectors m) :
    wave (modes m) (fourier m F) x = F x := by
  unfold wave fourier
  simp_rw [div_mul_eq_mul_div,sum_mul]
  rw [← sum_div,div_eq_iff (pow_ne_zero m (by exact_mod_cast order_pos.ne' : (𝓺:ℂ) ≠ 0)),sum_comm]
  have ht (y : Poly) (hy : y ∈ vectors m) :
      (∑ f ∈ modes m, F y * starRingEnd ℂ (phase f y) * phase f x) =
        F y * (if x-y = 0 then (𝓺:ℂ)^m else 0) := by
    rw [← sum_modes (vector_sub hx hy),mul_sum]
    exact sum_congr rfl fun _ _ => by rw [phase_diff]; ring
  rw [sum_eq_single_of_mem x hx]
  · rw [ht x hx,sub_self,ite_eq_left rfl]
  · intro y hy hne
    rw [ht y hy,ite_eq_right (sub_ne_zero.mpr hne.symm),mul_zero]

/-- 乘上筛权之后，要求的只是不同频率相互正交。 -/
def Separated (m : ℕ) (T : Finset Frequency) (H : Poly → ℂ) : Prop :=
  ∀ f ∈ T, ∀ g ∈ T, f ≠ g → ∑ x ∈ vectors m, H x * phase (f-g) x = 0

/-- 同一窗口中不同的频率在普通计数下相互正交。 -/
theorem separated_one (ht : T ⊆ modes m) : Separated m T (fun _ => 1) := by
  intro f hf g hg hne
  obtain ⟨t,ht,hh⟩ := modes_separate (ht hf) (ht hg) hne
  exact phase_sum_zero ht hh (fun _ _ _ => rfl)

/-- 如果筛权只依赖一个短模数，且其素因子次数大，则低秩频率仍相互正交。 -/
theorem separated_periodic (ht : T ⊆ modes m)
    (hr : ∀ f ∈ T, probeRank f 1 l c ≤ j)
    (hc : 2*j < c) (hm : l+𝓹*(2*j) ≤ m)
    {S : Finset Poly} (hs : ∀ P ∈ S, Irreducible P ∧ 2*j < P.natDegree)
    (hd : (∏ P ∈ S, P).natDegree ≤ l)
    (hF : ∀ x ∈ vectors m, ∀ y ∈ vectors m, (∏ P ∈ S, P) ∣ x-y → F x = F y) :
    Separated m T F := by
  intro f hf g hg hne
  have h₁ : probeRank (f-g) 1 l c ≤ 2*j :=
    (probeRank_sub _ _ _ _ _).trans ((Nat.add_le_add (hr _ hf) (hr _ hg)).trans_eq
      (two_mul j).symm)
  obtain ⟨t,ht,hd,hn⟩ := rank_shift h₁ hc hm hs hd (modes_separate (ht hf) (ht hg) hne)
  apply phase_sum_zero ht hn
  exact fun b x hx => hF _ (vector_add hx (vector_scale ht b)) _ hx
    (by rw [add_sub_cancel_left]; exact scale_dvd hd b)

/-- 单个频率对的能量贡献。两个频率相同才非零。 -/
theorem spectral_pair (h : Separated m T F) (hf : f ∈ T) (hg : g ∈ T)
    (b : Frequency → ℂ) :
    (∑ x ∈ vectors m, F x * ((b f * phase f x) * starRingEnd ℂ (b g * phase g x))) =
      if f = g then (∑ x ∈ vectors m, F x) * (‖b f‖^2:ℝ) else 0 := by
  have he (x) : F x * ((b f * phase f x) * starRingEnd ℂ (b g * phase g x)) =
      (F x * phase (f-g) x) * (b f * starRingEnd ℂ (b g)) := by
    rw [map_mul,phase_sub]
    ring
  simp_rw [he]
  rw [← sum_mul]
  by_cases hfg : f = g
  · subst g
    have h₀ (x) : phase (0:Frequency) x = 1 := phase_one _ _ rfl
    simp only [sub_self,h₀,mul_one,ite_true,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  · rw [h _ hf _ hg hfg,zero_mul,ite_eq_right hfg]

set_option maxHeartbeats 600000 in
/-- 加权平方能量恒等式。右侧频率贡献已完全对角化。 -/
theorem spectral_energy (h : Separated m T F) (b : Frequency → ℂ) :
    (∑ x ∈ vectors m, F x * (‖wave T b x‖^2:ℝ)) =
      (∑ x ∈ vectors m, F x) * (∑ f ∈ T, ‖b f‖^2 : ℝ) := by
  conv_rhs => rw [Complex.ofReal_sum,mul_sum]
  conv_lhs =>
    simp only [← Complex.normSq_eq_norm_sq,← Complex.mul_conj,wave,map_sum]
    simp only [sum_mul,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun f hf => ?_
  rw [sum_comm,sum_eq_single_of_mem f hf]
  · rw [spectral_pair h hf hf b,ite_eq_left rfl]
  · intro g hg hne
    rw [spectral_pair h hg hf b,ite_eq_right hne]

end
end OddGoldbach.Critical

end CriticalFourier

section CriticalEnergy

/-!
# 频带能量的上界

把非线性平移族的平均先写成未归一化和。对每个频率，
只有平移落入此频率核中的指标贡献。逐频率用柯西不等式，
再交换求和次序，就只需要每个被平均函数的普通平方和估计。
-/

open Polynomial Finset
open scoped Classical

namespace OddGoldbach.Critical

noncomputable section

variable {m c : ℕ} {T : Finset Frequency} {F : Poly → ℂ}

/-- 将复值正交公式转回实值权重。 -/
theorem energy {H : Poly → ℝ} (h : Separated m T (fun x => H x))
    (b : Frequency → ℂ) :
    (∑ x ∈ vectors m, H x * ‖wave T b x‖^2) =
      (∑ x ∈ vectors m, H x) * ∑ f ∈ T, ‖b f‖^2 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul,Complex.ofReal_sum,Complex.ofReal_sum]
  simp only [Complex.ofReal_mul]
  exact spectral_energy h b

/-- 普通平方和恒等式。 -/
theorem energy_wave (ht : T ⊆ modes m) (b : Frequency → ℂ) :
    (∑ x ∈ vectors m, ‖wave T b x‖^2) =
      (𝓺:ℝ)^m * ∑ f ∈ T, ‖b f‖^2 := by
  have h := energy (m := m) (H := fun _ => 1) (T := T)
      (by simpa only [Complex.ofReal_one] using separated_one ht) b
  simpa [card_vectors] using h

/-- 从傅里叶反演恢复原函数的全能量。 -/
theorem parseval (m : ℕ) (F : Poly → ℂ) :
    (∑ x ∈ vectors m, ‖F x‖^2) =
      (𝓺:ℝ)^m * ∑ f ∈ modes m, ‖fourier m F f‖^2 := by
  rw [← energy_wave (Subset.refl (modes m))]
  exact sum_congr rfl fun _ hx => by rw [inversion _ hx]

/-- 任意频率子集的能量不超过一。 -/
theorem energy_le_one (ht : T ⊆ modes m) (hF : ∀ x ∈ vectors m, ‖F x‖ ≤ 1) :
    ∑ f ∈ T, ‖fourier m F f‖^2 ≤ 1 := by
  apply le_trans (sum_le_sum_of_subset_of_nonneg ht fun _ _ _ => sq_nonneg _)
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < (𝓺:ℝ)^m by positivity)
  rw [← parseval,mul_one]
  calc
    _ ≤ ∑ _x ∈ vectors m, (1:ℝ)^2 := sum_le_sum fun x hx =>
      pow_le_pow_left₀ (norm_nonneg _) (hF x hx) _
    _ = _ := by simp [card_vectors]

variable {ι : Type*} {A B : Finset ι}

/-- 稀支撑下的柯西不等式，允许使用实数支撑上界。 -/
theorem mass_le {d : ℝ} (hBA : B ⊆ A) (hb : (B.card:ℝ) ≤ d)
    (b : ι → ℂ) (hz : ∀ a ∈ A, a ∉ B → b a = 0) :
    ‖∑ a ∈ A, b a‖^2 ≤ d * ∑ a ∈ A, ‖b a‖^2 := by
  rw [← sum_subset hBA hz]
  calc
    _ ≤ (∑ a ∈ B, ‖b a‖)^2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) _
    _ ≤ B.card * ∑ a ∈ B, ‖b a‖^2 := sq_sum_le_card_mul_sum_sq
    _ ≤ _ := mul_le_mul hb
      (sum_le_sum_of_subset_of_nonneg hBA fun _ _ _ => sq_nonneg _)
      (sum_nonneg fun _ _ => sq_nonneg _) ((Nat.cast_nonneg _).trans hb)

/-- Q 及一个特征次幂方向窗口所允许的非零频率。 -/
def compatible (Q : ι → Poly) (c : ℕ) (f : Frequency) (a : ι) : Prop :=
  ∀ z ∈ vectors c, f (Q a * z^𝓹) = 0

/-- 定义每个频率的有效指标集。 -/
def live (A : Finset ι) (Q : ι → Poly) (c : ℕ) (f : Frequency) : Finset ι :=
  A.filter (compatible Q c f)

/-- 各个函数平移不变的假设也记录平移向量确实留在原窗口中。 -/
def Stable (m c : ℕ) (A : Finset ι) (Q : ι → Poly) (G : ι → Poly → ℂ) : Prop :=
  ∀ a ∈ A, ∀ z ∈ vectors c,
    Q a*z^𝓹 ∈ vectors m ∧ ∀ x ∈ vectors m, G a (x+Q a*z^𝓹) = G a x

/-- 全部函数相加后的频率系数。 -/
def combined (m : ℕ) (A : Finset ι) (G : ι → Poly → ℂ) (f : Frequency) : ℂ :=
  ∑ a ∈ A, fourier m (G a) f

variable {Q : ι → Poly} {G : ι → Poly → ℂ}

/-- 非有效指标上的频率系数为零。 -/
theorem outside_live (h : Stable m c A Q G)
    (f : Frequency) (a : ι) (ha : a ∈ A) (he : a ∉ live A Q c f) :
    fourier m (G a) f = 0 := by
  obtain ⟨z,hz,hn⟩ : ∃ z ∈ vectors c, f (Q a*z^𝓹) ≠ 0 := by
    by_contra! hh
    exact he (mem_filter.mpr ⟨ha,hh⟩)
  apply fourier_zero (h _ ha _ hz).1 hn
  intro b
  have heq : b • (Q a * z^𝓹) = Q a * (((frobeniusEquiv 𝓚 𝓹).symm b) • z)^𝓹 := by
    rw [← Polynomial.C_mul',← Polynomial.C_mul',mul_pow,← map_pow,
      frobeniusEquiv_symm_pow_p]; ring
  rw [heq]
  exact (h _ ha _ (vector_scale hz _)).2

/-- 从平移族的有效比例得到频带能量上界，未除以指标总数。 -/
theorem combined_energy {d : ℝ} (hd : 0 ≤ d) (ht : T ⊆ modes m)
    (hg : ∀ a ∈ A, ∀ x ∈ vectors m, ‖G a x‖ ≤ 1)
    (h : Stable m c A Q G) (hl : ∀ f ∈ T, ((live A Q c f).card:ℝ) ≤ d * A.card) :
    ∑ f ∈ T, ‖combined m A G f‖^2 ≤ d * (A.card:ℝ)^2 := by
  calc
    _ ≤ ∑ f ∈ T, (d * A.card) * ∑ a ∈ A, ‖fourier m (G a) f‖^2 := by
      exact sum_le_sum fun f hf => mass_le (filter_subset _ _) (hl f hf) _ (outside_live h f)
    _ = (d * A.card) * ∑ a ∈ A, ∑ f ∈ T, ‖fourier m (G a) f‖^2 := by
      rw [← mul_sum,sum_comm]
    _ ≤ (d * A.card) * ∑ _a ∈ A, (1:ℝ) := by
      exact mul_le_mul_of_nonneg_left (sum_le_sum fun a ha => energy_le_one ht (hg a ha))
        (by positivity)
    _ = _ := by simp [mul_assoc,sq]

/-- 所有频率给出原函数族之和。 -/
theorem combined_total (A : Finset ι) (G : ι → Poly → ℂ)
    {x : Poly} (hx : x ∈ vectors m) :
    wave (modes m) (combined m A G) x = ∑ a ∈ A, G a x := by
  simp only [wave,combined,sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun a _ => inversion (G a) hx

end
end OddGoldbach.Critical

end CriticalEnergy

end
