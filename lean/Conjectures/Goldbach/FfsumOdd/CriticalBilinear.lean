import Conjectures.Goldbach.FfsumOdd.CriticalEnergy
import Conjectures.Goldbach.FfsumOdd.RoughTools
import Conjectures.Goldbach.FfsumOdd.WideSquare

section

/-!
Adapted for arbitrary finite fields of odd order from
Conjectures.Goldbach.FfsumMass.CriticalBilinear in CGandGameEngineLearner/goldbach-proofs,
commit 275fa8c, under the Apache License, Version 2.0.
The analytic argument follows Sihan Chen,
Critical polynomials and factorization patterns,
https://hexagonmath.org/2612.01695v1, CC BY 4.0.
-/

open OddCarrier
variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]


section CriticalTail

/-!
# 外积内容过大的尾项

独立向量的外积等于其本原法向乘以首一内容。若内容次数至少为 r，
本原法向的三个坐标次数都严格小于 2k−r。逐个法向计算平面内短点数，
所得两点数与法向数相乘后只剩一次法向最高次数，给出尾项节省。
-/

open Polynomial Finset
open scoped Classical

namespace OddGoldbach.Critical

noncomputable section

variable {x y z : Tri} {i : Fin 3} {k m r : ℕ}

/-- 给定法向的完整平面短点盒。 -/
def plane (k : ℕ) (x : Tri) := (triBox k).filter (Orth x)

/-- 对正交关系模一个坐标取余。 -/
theorem Orth.divides (h : Orth x y) (i : Fin 3) :
    x i ∣ x (i+1)*y (i+1)+x (i+2)*y (i+2) := by
  exact ⟨-y i,by linear_combination h.atIndex i⟩

/-- 模映射满射时，正交平面中的短点至多 𝓺^(2k−deg P) 个。 -/
theorem plane_count (hi : x i ≠ 0)
    (hs : Function.Surjective (pairMap (x i) (x (i+1)) (x (i+2)) k)) :
    (plane k x).card ≤ 𝓺^(2*k-(x i).natDegree) := by
  apply projected_count hi hs _ (fun y => y (i+1)) (fun y => y (i+2))
  · intro y hy
    obtain ⟨hy,ho⟩ := mem_filter.mp hy
    exact ⟨mem_triBox.mp hy _,mem_triBox.mp hy _,ho.divides i⟩
  · intro y hy z hz he
    have h₁ : y (i+1) = z (i+1) := congrArg Prod.fst he
    have h₂ : y (i+2) = z (i+2) := congrArg Prod.snd he
    have hy' := (mem_filter.mp hy).2.atIndex i
    have hz' := (mem_filter.mp hz).2.atIndex i
    rw [h₁,h₂] at hy'
    have h₀ : y i = z i := by
      apply mul_left_cancel₀ hi
      linear_combination hy' - hz'
    funext j
    rcases fin_three_cycle i j with rfl | rfl | rfl <;> assumption

/-- 在长度至少为法向最高次数时，任何本原法向均适用。 -/
theorem plane_full (hp : Prim x) (hm : Peak x m) (hk : m ≤ k) :
    (plane k x).card ≤ 𝓺^(2*k-m) := by
  obtain ⟨i,hi,hj⟩ := hm.2
  rw [← hj]
  exact plane_count hi (pairMap_of_full (hp.cycle i) hi (hj.le.trans hk))

/-- 两个独立短向量所确定的法向，即使高过长度 k 仍然适用。 -/
theorem plane_independent (hp : Prim x) (hm : Peak x m)
    (hy : y ∈ triBox k) (hz : z ∈ triBox k)
    (ho : Orth x y) (ho' : Orth x z) {D : Poly} (hD : D ≠ 0)
    (he : wedge y z = scaleTri D x) :
    (plane k x).card ≤ 𝓺^(2*k-m) := by
  obtain ⟨i,hi,hj⟩ := hm.2
  have hne : wedge y z i ≠ 0 := (congrFun he i).trans_ne (mul_ne_zero hD hi)
  rw [← hj]
  exact plane_count hi (pairMap_of_independent (hp.cycle i) (mem_triBox.mp hy _)
    (mem_triBox.mp hy _) (mem_triBox.mp hz _) (mem_triBox.mp hz _)
    (ho.divides i) (ho'.divides i) hne)

/-- 外积坐标落在长度 2k 的窗口中。 -/
theorem wedge_short (hy : y ∈ triBox k) (hz : z ∈ triBox k) :
    wedge y z ∈ triBox (2*k) := by
  rw [two_mul]
  exact mem_triBox.mpr fun _ =>
    vector_sub (vector_product (mem_triBox.mp hy _) (mem_triBox.mp hz _))
      (vector_product (mem_triBox.mp hy _) (mem_triBox.mp hz _))

/-- 独立对且外积的首一公因子次数至少为 r。 -/
def tailPairs (k r : ℕ) :=
  (triBox k ×ˢ triBox k).filter fun t =>
    wedge t.1 t.2 ≠ 0 ∧ r ≤ (contentTri (wedge t.1 t.2)).natDegree

/-- 在每一法向层，只保留已验证平面短点数上界的法向。 -/
def tailLayer (k m : ℕ) : Finset (Tri × Tri) :=
  ((triBox (m+1)).filter fun x => (plane k x).card ≤ 𝓺^(2*k-m)).biUnion
    fun x => plane k x ×ˢ plane k x

/-- 提出外积公因子，得到最高次数严格小于 2k−r 的法向。 -/
theorem tail_cover (k r : ℕ) :
    tailPairs k r ⊆ (range (2*k-r)).biUnion (tailLayer k) := by
  rintro ⟨y,z⟩ ht
  obtain ⟨⟨hy,hz⟩,hne,hr⟩ := (show (y ∈ triBox k ∧ z ∈ triBox k) ∧
      wedge y z ≠ 0 ∧ r ≤ (contentTri (wedge y z)).natDegree from
    ⟨mem_product.mp (mem_filter.mp ht).1,(mem_filter.mp ht).2⟩)
  obtain ⟨x,hp,he⟩ := primitive_part hne
  have hD := (content_monic hne).ne_zero
  have hx : x ≠ 0 := by
    intro h
    apply hne
    rw [he,h]
    funext i
    exact mul_zero _
  obtain ⟨m,hm⟩ := peak_exists hx
  have hdeg : m < 2*k-r := by
    obtain ⟨i,hi,hj⟩ := hm.2
    have hs := wedge_short hy hz
    rw [he] at hs
    have hd := short_degree (mem_triBox.mp hs i) (mul_ne_zero hD hi)
    change (contentTri (wedge y z) * x i).natDegree < 2*k at hd
    rw [natDegree_mul hD hi,hj] at hd
    omega
  have ho := wedge_orth y z
  rw [he,orth_scale hD,orth_scale hD] at ho
  have hcount := plane_independent hp hm hy hz ho.1 ho.2 hD he
  exact mem_biUnion.mpr ⟨m,mem_range.mpr hdeg,
    mem_biUnion.mpr ⟨x,mem_filter.mpr ⟨hm.1,hcount⟩,
      mem_product.mpr ⟨mem_filter.mpr ⟨hy,ho.1⟩,mem_filter.mpr ⟨hz,ho.2⟩⟩⟩⟩

/-- 法向次数 m 的贡献至多 𝓺^(4k+m+3)。 -/
theorem tail_layer_count (hm : m ≤ 2*k) :
    (tailLayer k m).card ≤ 𝓺^(4*k+m+3) := by
  unfold tailLayer
  refine (card_biUnion_le_card_mul _ _ (𝓺^(2*k-m) * 𝓺^(2*k-m)) ?_).trans ?_
  · intro x hx
    have h := (mem_filter.mp hx).2
    rw [card_product]
    exact Nat.mul_le_mul h h
  · refine (Nat.mul_le_mul_right _ (card_filter_le _ _)).trans ?_
    rw [card_triBox,← pow_add,← pow_add]
    exact Nat.pow_le_pow_right order_pos (by omega)

/-- 尾项的有限参数上界。左侧额外乘 𝓺^r 便于与主项比较。 -/
theorem tail_count (k r : ℕ) :
    (tailPairs k r).card * 𝓺^r ≤ (2*k-r) * 𝓺^(6*k+3) := by
  by_cases hr : r ≤ 2*k
  · have h := card_biUnion_le_card_mul (range (2*k-r)) (tailLayer k)
      (𝓺^(6*k+3-r)) (by
        intro m hm
        have hlt := mem_range.mp hm
        exact (tail_layer_count (by omega : m ≤ 2*k)).trans
          (Nat.pow_le_pow_right order_pos (by omega)))
    refine (Nat.mul_le_mul_right _ ((card_le_card (tail_cover k r)).trans h)).trans ?_
    rw [card_range,mul_assoc,← pow_add,Nat.sub_add_cancel (by omega : r ≤ 6*k+3)]
  · have h := card_le_card (tail_cover k r)
    simp only [Nat.sub_eq_zero_of_le (by omega : 2*k ≤ r)] at h
    have h₀ : ((range 0).biUnion (tailLayer k)).card = 0 := by simp
    rw [h₀] at h
    rw [Nat.eq_zero_of_le_zero h,zero_mul]
    exact Nat.zero_le _

end
end OddGoldbach.Critical

end CriticalTail

section CriticalParallel

/-!
# 比例向量对的贡献

若两个非零向量方向相同，把第一个写成内容乘一本原向量，第二个
也必为同一向量的多项式倍数。逐个本原方向求和。方向次数 m 增大时，
两个缩放量的自由度各减少 m，法向再减少 m，恰好抵消可选方向数的变化。
-/

open Polynomial Finset
open scoped Classical

namespace OddGoldbach.Critical

noncomputable section

variable {k n m : ℕ}

/-- 两个右向量方向相同且与左向量都正交。只须要求首个右向量非零。 -/
def parallelRows (n k : ℕ) :=
  (triBox n ×ˢ (triBox k ×ˢ triBox k)).filter fun t =>
    t.2.1 ≠ 0 ∧ wedge t.2.1 t.2.2 = 0 ∧ Orth t.1 t.2.1 ∧ Orth t.1 t.2.2

/-- 固定本原方向后，余下一个平面短点和两个缩放量。 -/
def scaledRows (n k m : ℕ) (x : Tri) : Finset (Tri × Tri × Tri) :=
  (plane n x ×ˢ (vectors (k-m) ×ˢ vectors (k-m))).image fun t =>
    (t.1, scaleTri t.2.1 x, scaleTri t.2.2 x)

/-- 按本原方向的最高次数分层。 -/
def parallelLayer (n k m : ℕ) :=
  ((triBox (m+1)).filter fun x => Prim x ∧ Peak x m).biUnion (scaledRows n k m)

/-- 每个比例对都落入某个本原方向层。 -/
theorem parallel_cover (n k : ℕ) :
    parallelRows n k ⊆ (range k).biUnion (parallelLayer n k) := by
  rintro ⟨x,y,z⟩ ht
  change (x,y,z) ∈ _ at ht
  have hh : x ∈ triBox n ∧ y ∈ triBox k ∧ z ∈ triBox k := by
    have h := mem_product.mp (mem_filter.mp ht).1
    exact ⟨h.1,mem_product.mp h.2⟩
  obtain ⟨hx,hy,hz⟩ := hh
  have hh' : y ≠ 0 ∧ wedge y z = 0 ∧ Orth x y ∧ Orth x z := (mem_filter.mp ht).2
  obtain ⟨hne,hc,ho,_⟩ := hh'
  obtain ⟨v,hp,he⟩ := primitive_part hne
  have hD := (content_monic hne).ne_zero
  have hv : v ≠ 0 := by
    intro h
    apply hne
    rw [he,h]
    funext i
    exact mul_zero _
  obtain ⟨m,hm⟩ := peak_exists hv
  have he' := ho.symm
  rw [he,orth_scale hD] at he'
  rw [he,wedge_scale] at hc
  obtain ⟨D,hz'⟩ := hp.multiple (scale_eq_zero hD hc)
  have hd := hm.scale_bound (D := contentTri y) (k := k) (by rw [← he]; exact hy)
  have hk := short_degree hd hD
  refine mem_biUnion.mpr ⟨m,mem_range.mpr (by omega),mem_biUnion.mpr
    ⟨v,mem_filter.mpr ⟨hm.1,hp,hm⟩,?_⟩⟩
  refine mem_image.mpr ⟨(x,contentTri y,D),mem_product.mpr
    ⟨mem_filter.mpr ⟨hx,he'⟩,mem_product.mpr ⟨hd,hm.scale_bound ?_⟩⟩,?_⟩
  · rw [← hz']
    exact hz
  · exact Prod.ext rfl (Prod.ext he.symm hz'.symm)

/-- 固定次数 m 的比例层至多 𝓺^(2n+2k+3) 项。 -/
theorem parallel_layer_count (hm : m < k) (hn : k ≤ n) :
    (parallelLayer n k m).card ≤ 𝓺^(2*n+2*k+3) := by
  unfold parallelLayer
  refine (card_biUnion_le_card_mul _ _ (𝓺^(2*n-m) * (𝓺^(k-m)*𝓺^(k-m))) ?_).trans ?_
  · intro x hx
    obtain ⟨hp,hq⟩ := (mem_filter.mp hx).2
    unfold scaledRows
    refine card_image_le.trans ?_
    rw [card_product,card_product,card_vectors]
    exact Nat.mul_le_mul_right _ (plane_full hp hq (by omega))
  · refine (Nat.mul_le_mul_right _ (card_filter_le _ _)).trans ?_
    rw [card_triBox,← pow_add,← pow_add,← pow_add]
    exact Nat.pow_le_pow_right order_pos (by omega)

/-- 比例项的总数，只付出 k 个方向层的因子。 -/
theorem parallel_count (hn : k ≤ n) :
    (parallelRows n k).card ≤ k * 𝓺^(2*n+2*k+3) := by
  have h := card_biUnion_le_card_mul (range k) (parallelLayer n k)
    (𝓺^(2*n+2*k+3)) (fun _ hm => parallel_layer_count (mem_range.mp hm) hn)
  rw [card_range] at h
  exact (card_le_card (parallel_cover n k)).trans h

end
end OddGoldbach.Critical

end CriticalParallel

section CriticalNormal

/-!
# 外积与指定高度的法向数

在展开平方后，允许放宽左因子的全部限制，仅保留本原性和
三坐标的最高次数 m。两个独立右向量的原始法向恰好相差一个非零常数。
因此只需知道外积的最高次数是否正好等于 m 加其内容的次数。
-/

open Polynomial Finset
open scoped Classical

namespace OddGoldbach.Critical

noncomputable section

variable {x y z n : Tri} {D : Poly} {m : ℕ}

/-- 同时垂直于 y,z 的向量和外积平行。 -/
theorem double_wedge (hy : Orth x y) (hz : Orth x z) :
    wedge (wedge y z) x = 0 := by
  funext i
  have h₁ : i+1+1 = i+2 := (by decide : ∀ i : Fin 3, i+1+1 = i+2) i
  have h₂ : i+1+2 = i := (by decide : ∀ i : Fin 3, i+1+2 = i) i
  have h₃ : i+2+1 = i := (by decide : ∀ i : Fin 3, i+2+1 = i) i
  have h₄ : i+2+2 = i+1 := (by decide : ∀ i : Fin 3, i+2+2 = i+1) i
  simp only [wedge,h₁,h₂,h₃,h₄,Pi.zero_apply]
  linear_combination z i * hy.atIndex i - y i * hz.atIndex i

/-- An independent pair determines the primitive normal up to a unit. -/
theorem normal_scale (hD : D ≠ 0) (he : wedge y z = scaleTri D n)
    (hp : Prim n) (hx : Prim x) (hy : Orth x y) (hz : Orth x z) :
    ∃ a : 𝓚, a ≠ 0 ∧ x = scaleTri (C a) n := by
  have h := double_wedge hy hz
  rw [he,wedge_scale] at h
  obtain ⟨d,hd⟩ := hp.multiple (scale_eq_zero hD h)
  have hu : IsUnit d := hx d (fun i => ⟨n i,congrFun hd i⟩)
  have hz := natDegree_eq_zero_iff_degree_le_zero.mpr (isUnit_iff_degree_eq_zero.mp hu).le
  have hc := eq_C_of_natDegree_eq_zero hz
  exact ⟨d.coeff 0,fun h => hu.ne_zero (by rw [hc,h,map_zero]),by rw [← hc,hd]⟩

/-- 最高次数的三个等价描述在非零缩放下相容。 -/
theorem peak_scale (hD : D ≠ 0) : Peak (scaleTri D x) (m+D.natDegree) ↔ Peak x m := by
  have hbox : scaleTri D x ∈ triBox (m+D.natDegree+1) ↔ x ∈ triBox (m+1) := by
    rw [mem_triBox,mem_triBox,show m+D.natDegree+1 = D.natDegree+(m+1) by omega]
    exact forall_congr' fun _ => vector_mul hD
  unfold Peak
  rw [hbox]
  refine and_congr_right' (exists_congr fun i => ?_)
  change D*x i ≠ 0 ∧ (D*x i).natDegree = _ ↔ _
  rw [mul_ne_zero_iff,and_iff_right hD]
  refine and_congr_right fun hi => ?_
  rw [natDegree_mul hD hi,add_comm m,add_right_inj]

def directionsCount := ((univ : Finset 𝓚).erase 0).card

theorem directions_le : directionsCount ≤ 𝓺 := card_le_univ _

theorem prime_scale (hp : Prim n) {a : 𝓚} (ha : a ≠ 0) : Prim (scaleTri (C a) n) := by
  intro d hd
  have h : IsUnit (C a) := isUnit_C.mpr (isUnit_iff_ne_zero.mpr ha)
  exact hp d fun i => h.dvd_mul_left.mp (hd i)

theorem peak_scale_const {a : 𝓚} (ha : a ≠ 0) :
    Peak (scaleTri (C a) n) m ↔ Peak n m := by
  simpa only [natDegree_C, Nat.add_zero] using
    (peak_scale (x := n) (m := m) (C_ne_zero.mpr ha))

/-- 全部本原法向，按最高次数分层。 -/
def normals (m : ℕ) := (triBox (m+1)).filter fun x => Prim x ∧ Peak x m

/-- 法向集合的成员判据。 -/
theorem mem_normals : x ∈ normals m ↔ Prim x ∧ Peak x m := by
  rw [normals,mem_filter]
  exact and_iff_right_of_imp (fun h => h.2.1)

/-- 同时满足两个正交条件的法向。 -/
def commonNormals (m : ℕ) (y z : Tri) :=
  (normals m).filter fun x => Orth x y ∧ Orth x z

/-- 外积非零时，正交法向有一个单位轨道或为空。 -/
theorem independent_count (m : ℕ) (hne : wedge y z ≠ 0) :
    (commonNormals m y z).card =
      if Peak (wedge y z) (m+(contentTri (wedge y z)).natDegree) then directionsCount else 0 := by
  obtain ⟨n,hp,he⟩ := primitive_part hne
  have hD := (content_monic hne).ne_zero
  have hh : Peak (wedge y z) (m+(contentTri (wedge y z)).natDegree) ↔ Peak n m :=
    (congrArg (fun w => Peak w (m+(contentTri (wedge y z)).natDegree)) he).to_iff.trans
      (peak_scale hD)
  have ho := wedge_orth y z
  rw [he,orth_scale hD,orth_scale hD] at ho
  rw [hh]
  split
  next hm =>
    let S := (univ : Finset 𝓚).erase 0
    let f (a : 𝓚) := scaleTri (C a) n
    have heq : commonNormals m y z = S.image f := by
      ext x
      rw [commonNormals,mem_filter,mem_normals,mem_image]
      constructor
      · rintro ⟨⟨hx,_⟩,hy,hz⟩
        obtain ⟨a,ha,hx⟩ := normal_scale hD he hp hx hy hz
        exact ⟨a,mem_erase.mpr ⟨ha,mem_univ _⟩,hx.symm⟩
      · rintro ⟨a,ha,rfl⟩
        have hn := (mem_erase.mp ha).1
        have hu := C_ne_zero.mpr hn
        exact ⟨⟨prime_scale hp hn,(peak_scale_const hn).mpr hm⟩,
          (orth_scale hu).mpr ho.1,(orth_scale hu).mpr ho.2⟩
    have hi : Set.InjOn f ↑S := by
      intro a _ b _ hab
      obtain ⟨i,hi,_⟩ := hm.2
      exact C_injective (mul_right_cancel₀ hi (congrFun hab i))
    rw [heq,card_image_iff.mpr hi]
    rfl
  next hm =>
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    rw [commonNormals,mem_filter,mem_normals] at hx
    obtain ⟨⟨hp',hq⟩,hy,hz⟩ := hx
    obtain ⟨a,ha,rfl⟩ := normal_scale hD he hp hp' hy hz
    exact hm ((peak_scale_const ha).mp hq)

end
end OddGoldbach.Critical

end CriticalNormal

section CriticalRows

/-!
# 平方展开与比例点之和

左变量按本原法向的最高次数 m 分层，右变量保留原来的实权重。
展开平方后对每个向量对计数。若外积为零，直接嵌入先前计过的
全部比例三元组，不再使用任何权重的抵消性质。
-/

open Polynomial Finset
open scoped Classical

namespace OddGoldbach.Critical

noncomputable section

variable {S : Finset Tri} {W : Tri → ℝ} {m k : ℕ} {C : ℝ}

/-- 一行中所有正交向量的权重之和。 -/
def rowWeight (S : Finset Tri) (W : Tri → ℝ) (x : Tri) : ℝ :=
  ∑ y ∈ S, if Orth x y then W y else 0

/-- 每个给定右向量对贡献共同法向数乘权重。 -/
theorem pair_sum (m : ℕ) (W : Tri → ℝ) (y z : Tri) :
    (∑ x ∈ normals m, (if Orth x y then W y else 0)*(if Orth x z then W z else 0)) =
      (commonNormals m y z).card * W y * W z := by
  rw [mul_assoc,← nsmul_eq_mul,← sum_const,commonNormals,sum_filter]
  refine sum_congr rfl fun x _ => ?_
  by_cases hy : Orth x y <;> by_cases hz : Orth x z <;> simp [hy,hz]

/-- 平方展开后交换三个有限求和的顺序。 -/
theorem square_expand (m : ℕ) (S : Finset Tri) (W : Tri → ℝ) :
    (∑ x ∈ normals m, rowWeight S W x ^ 2) =
      ∑ z ∈ S, ∑ y ∈ S, (commonNormals m y z).card * W y * W z := by
  unfold rowWeight
  simp only [pow_two,mul_sum,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun y _ => pair_sum m W y z

/-- 外积为零的共同法向数。 -/
def dependent (m : ℕ) (y z : Tri) : ℝ :=
  if wedge y z = 0 then (commonNormals m y z).card else 0

/-- 固定右向量对，比较本原法向和整个短左盒中的法向。 -/
theorem dependent_size {y z : Tri} (hy : y ≠ 0) (m : ℕ) :
    dependent m y z ≤
      ∑ x ∈ triBox (m+1), if y ≠ 0 ∧ wedge y z = 0 ∧ Orth x y ∧ Orth x z
        then (1:ℝ) else 0 := by
  by_cases hn : wedge y z = 0
  · rw [dependent,ite_eq_left hn,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    apply Nat.cast_le.mpr
    apply card_le_card
    intro x hx
    obtain ⟨hx,hx'⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨(mem_normals.mp hx).2.1,hy,hn,hx'⟩
  · simp [dependent,hn]

/-- 对所有比例向量对求和，所得计数被整个比例点集的大小控制。 -/
theorem dependent_total (ht : S ⊆ triBox k) (hn : ∀ y ∈ S, y ≠ 0) (m : ℕ) :
    (∑ z ∈ S, ∑ y ∈ S, dependent m y z) ≤ (parallelRows (m+1) k).card := by
  let P := fun x y z : Tri => y ≠ 0 ∧ wedge y z = 0 ∧ Orth x y ∧ Orth x z
  let T := (triBox (m+1) ×ˢ (S ×ˢ S)).filter fun t => P t.1 t.2.1 t.2.2
  have hT : T ⊆ parallelRows (m+1) k := by
    intro t ht'
    obtain ⟨h,hp⟩ := mem_filter.mp ht'
    obtain ⟨hx,hyz⟩ := mem_product.mp h
    obtain ⟨hy,hz⟩ := mem_product.mp hyz
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hx,mem_product.mpr ⟨ht hy,ht hz⟩⟩,hp⟩
  refine le_trans ?_ (Nat.cast_le.mpr (card_le_card hT))
  calc
    _ ≤ ∑ z ∈ S, ∑ y ∈ S, ∑ x ∈ triBox (m+1), if P x y z then (1:ℝ) else 0 := by
      exact sum_le_sum fun z _ => sum_le_sum fun y hy => dependent_size (hn y hy) m
    _ = (T.card:ℝ) := by
      have hh : (T.card:ℝ) = ∑ _ ∈ T, (1:ℝ) := by simp
      rw [hh]
      unfold T
      rw [sum_filter,sum_product]
      simp_rw [sum_product]
      rw [sum_comm (s := triBox (m+1)) (t := S)]
      simp_rw [sum_comm (s := triBox (m+1)) (t := S)]
      exact sum_comm

/-- 对比例项的加权上界。 -/
theorem dependent_weighted (ht : S ⊆ triBox k) (hn : ∀ y ∈ S, y ≠ 0)
    (hw : ∀ y ∈ S, |W y| ≤ C) (hk : k ≤ m+1) :
    (∑ z ∈ S, ∑ y ∈ S, dependent m y z * W y * W z) ≤
      (k:ℝ) * (𝓺:ℝ)^(2*m+2*k+5) * C^2 := by
  have hh : (parallelRows (m+1) k).card ≤ k * 𝓺^(2*m+2*k+5) := by
    rw [show 2*m+2*k+5 = 2*(m+1)+2*k+3 by omega]
    exact parallel_count hk
  have hle : ((parallelRows (m+1) k).card:ℝ) ≤ k * (𝓺:ℝ)^(2*m+2*k+5) := by
    exact_mod_cast hh
  refine le_trans ?_ (mul_le_mul_of_nonneg_right ((dependent_total ht hn m).trans hle)
    (sq_nonneg C))
  simp only [sum_mul]
  refine sum_le_sum fun z hz => sum_le_sum fun y hy => ?_
  have hpos : 0 ≤ dependent m y z := by unfold dependent; split <;> positivity
  rw [mul_assoc,pow_two]
  apply mul_le_mul_of_nonneg_left _ hpos
  apply (le_abs_self _).trans
  rw [abs_mul]
  exact mul_le_mul (hw y hy) (hw z hz) (abs_nonneg _) ((abs_nonneg _).trans (hw y hy))

end
end OddGoldbach.Critical

end CriticalRows

section CriticalShortTest

/-!
# 外积的短同余测试

设每个右坐标均短于 k。改变某右向量次数低于 m−k 的位置，
不会影响外积次数大于等于 m 的项。若同时保留右坐标模 D 的余数，
则外积各坐标是否能被 D 整除也不变。两项测试就是截断反演所需的数据。
-/

open Polynomial Finset
open scoped Classical

namespace OddGoldbach.Critical

noncomputable section

variable {x y z : Tri} {m k r l : ℕ} {D : Poly}

/-- 较短的三元盒包含于较长的三元盒。 -/
theorem tri_mono (hl : l ≤ m) (hx : x ∈ triBox l) : x ∈ triBox m := by
  refine mem_triBox.mpr fun i => mem_vectors.mpr ?_
  exact (mem_vectors.mp (mem_triBox.mp hx i)).trans_le (by exact_mod_cast hl)

/-- 三元盒对加法封闭。 -/
theorem tri_add (hx : x ∈ triBox m) (hy : y ∈ triBox m) : x+y ∈ triBox m :=
  mem_triBox.mpr fun i => vector_add (mem_triBox.mp hx i) (mem_triBox.mp hy i)

/-- 三元盒对减法封闭。 -/
theorem tri_sub (hx : x ∈ triBox m) (hy : y ∈ triBox m) : x-y ∈ triBox m :=
  mem_triBox.mpr fun i => vector_sub (mem_triBox.mp hx i) (mem_triBox.mp hy i)

/-- 最高次数测试可由相邻两个窗口之差给出。 -/
theorem peak_iff : Peak x m ↔ x ∈ triBox (m+1) ∧ x ∉ triBox m := by
  refine ⟨fun h => ⟨h.1,?_⟩,fun ⟨hh,hl⟩ => ⟨hh,?_⟩⟩
  · obtain ⟨i,hi,hj⟩ := h.2
    exact fun hm => (short_degree (mem_triBox.mp hm i) hi).ne hj
  · by_contra! h
    apply hl
    apply mem_triBox.mpr
    intro i
    by_cases h0 : x i = 0
    · rw [h0,mem_vectors,degree_zero]
      exact WithBot.bot_lt_coe _
    have hi := short_degree (mem_triBox.mp hh i) h0
    have hj := h i h0
    rw [mem_vectors,degree_eq_natDegree h0]
    exact_mod_cast (show (x i).natDegree < m by omega)

/-- 改动低位不影响窗口判据。 -/
theorem tri_eq_of_diff (h : x-y ∈ triBox m) : x ∈ triBox m ↔ y ∈ triBox m := by
  refine ⟨fun hx => ?_,fun hy => ?_⟩
  · simpa only [sub_sub_cancel] using tri_sub hx h
  · simpa only [sub_add_cancel] using tri_add h hy

/-- 改动低位不影响最高次数测试。 -/
theorem peak_of_diff (h : x-y ∈ triBox m) : Peak x m ↔ Peak y m := by
  rw [peak_iff,peak_iff,tri_eq_of_diff h,tri_eq_of_diff (tri_mono (Nat.le_succ _) h)]

/-- 所有外积分量可被 D 整除，等价于内容可被 D 整除。 -/
theorem dvd_content : D ∣ contentTri x ↔ ∀ i, D ∣ x i := by
  rw [contentTri,Finset.dvd_gcd_iff]
  simp only [mem_univ,forall_const]

/-- 每个坐标的同余与最高位置数据相同。 -/
def SameData (D : Poly) (l : ℕ) (x y : Tri) : Prop :=
  x-y ∈ triBox l ∧ ∀ i, D ∣ x i-y i

/-- 短高位测试对外积的次数判据已经足够。 -/
theorem SameData.peak (h : SameData D (m-k) x y)
    (hz : z ∈ triBox k) (hl : m ≤ l) :
    Peak (wedge x z) l ↔ Peak (wedge y z) l := by
  apply peak_of_diff
  have he : wedge x z - wedge y z = wedge (x-y) z := by
    funext i
    simp only [wedge,Pi.sub_apply]
    ring
  rw [he]
  by_cases hk : k ≤ m
  · apply tri_mono (show m-k+k ≤ l by omega)
    exact mem_triBox.mpr fun _ =>
      vector_sub (vector_product (mem_triBox.mp h.1 _) (mem_triBox.mp hz _))
        (vector_product (mem_triBox.mp h.1 _) (mem_triBox.mp hz _))
  · have hx : x-y = 0 := by
      funext i
      by_contra hne
      have hh := short_degree (mem_triBox.mp h.1 i) hne
      omega
    rw [hx]
    refine mem_triBox.mpr fun i => ?_
    simp only [wedge,Pi.zero_apply,zero_mul,sub_zero,mem_vectors,degree_zero]
    exact WithBot.bot_lt_coe _

/-- 有限同余测试对外积的共同整除性已经足够。 -/
theorem SameData.content (h : SameData D l x y) (z : Tri) :
    D ∣ contentTri (wedge x z) ↔ D ∣ contentTri (wedge y z) := by
  rw [dvd_content,dvd_content]
  apply forall_congr'
  intro i
  have hd : D ∣ wedge x z i-wedge y z i := by
    rw [show wedge x z i-wedge y z i =
      (x (i+1)-y (i+1))*z (i+2)-(x (i+2)-y (i+2))*z (i+1) by unfold wedge; ring]
    exact dvd_sub (dvd_mul_of_dvd_left (h.2 _) _) (dvd_mul_of_dvd_left (h.2 _) _)
  exact ⟨fun hx => by simpa only [sub_sub_cancel] using dvd_sub hx hd,
    fun hy => by simpa only [sub_add_cancel] using dvd_add hd hy⟩

/-- 低次数模数的投影条件，以每个可测事件上的未归一化实权和表述。 -/
def Projected (S : Finset Tri) (W : Tri → ℝ) (l r : ℕ) (E : ℝ) : Prop :=
  ∀ D : Poly, D.Monic → D.natDegree < r → ∀ P : Tri → Prop,
    (∀ x ∈ S, ∀ y ∈ S, SameData D l x y → (P x ↔ P y)) →
    |∑ x ∈ S, if P x then W x else 0| ≤ E

/-- 固定外积第二变量，单项截断测试受到投影上界控制。 -/
theorem Projected.single {S : Finset Tri} {W : Tri → ℝ} {E : ℝ}
    (hp : Projected S W (m-k) r E) (hd : D.Monic) (hr : D.natDegree < r)
    (hz : z ∈ triBox k) (hl : m ≤ l) :
    |∑ x ∈ S, if Peak (wedge x z) l ∧ D ∣ contentTri (wedge x z) then W x else 0| ≤ E := by
  let P := fun x => Peak (wedge x z) l ∧ D ∣ contentTri (wedge x z)
  have h := hp D hd hr P (fun _ _ _ _ h => and_congr (h.peak hz hl) (h.content z))
  refine le_trans (le_of_eq ?_) h
  congr 1
  refine sum_congr rfl fun x _ => ?_
  by_cases ht : P x
  · exact (ite_eq_left ht).trans (ite_eq_left ht).symm
  · exact (ite_eq_right ht).trans (ite_eq_right ht).symm

end
end OddGoldbach.Critical

end CriticalShortTest

section CriticalMobius

/-!
# 对外积内容作截断反演

右向量对的外积记为 v。指定高度 m 的两个本原法向出现的条件，
是最高次数等于 m 加上内容的次数。取首一 A 为候选内容，
使用对 D 求和的莫比乌斯恒等式检测 A 是否恰等于内容。
只保留 deg(AD) < r 的条件；内容短时没有截断误差，
内容长时只需一项统一的因子个数界。
-/

open Polynomial Finset
open scoped Classical

namespace OddGoldbach.Critical

noncomputable section

/-- 反演所需的首一莫比乌斯函数性质。 -/
def Inverts (μ : Poly → ℝ) : Prop :=
  (∀ D, |μ D| ≤ 1) ∧
  ∀ {A B : Poly}, A.Monic → B.Monic → ∀ S : Finset Poly,
    (∀ D, D ∈ S ↔ D.Monic ∧ B*D ∣ A) →
    ∑ D ∈ S, μ D = if A=B then 1 else 0

/-- 短非零多项式的首一因子数上界。 -/
def DivisorBound (n H : ℕ) : Prop :=
  ∀ A : Poly, A ≠ 0 → A.natDegree ≤ n → ∀ S : Finset Poly,
    (∀ D ∈ S, D.Monic ∧ D ∣ A) → S.card ≤ H

/-- 参与反演的首一短多项式。 -/
def parts (r : ℕ) := (vectors r).filter Monic

/-- 首一短多项式的次数刻画。 -/
theorem mem_parts {A : Poly} {r : ℕ} : A ∈ parts r ↔ A.Monic ∧ A.natDegree < r := by
  rw [parts,mem_filter]
  refine ⟨fun ⟨ha,hm⟩ => ⟨hm,short_degree ha hm.ne_zero⟩,
    fun ⟨hm,ha⟩ => ⟨mem_vectors.mpr ?_,hm⟩⟩
  rw [degree_eq_natDegree hm.ne_zero]
  exact_mod_cast ha

/-- 截断的一项。 -/
def testTerm (μ : Poly → ℝ) (m r : ℕ) (x : Tri) (A D : Poly) : ℝ :=
  if (A*D).natDegree < r ∧ Peak x (m+A.natDegree) ∧ A*D ∣ contentTri x then μ D else 0

/-- 截断的法向个数，系数取自所有非零常数。 -/
def approximate (μ : Poly → ℝ) (m r : ℕ) (x : Tri) : ℝ :=
  (directionsCount:ℝ) * ∑ A ∈ parts r, ∑ D ∈ parts r, testTerm μ m r x A D

variable {A D : Poly} {x y z : Tri} {m k r H : ℕ} {μ : Poly → ℝ}

/-- 外积为零时，任何截断测试都不给贡献。 -/
theorem approximate_zero (μ : Poly → ℝ) (m r : ℕ) : approximate μ m r 0 = 0 := by
  have he : ∀ l, ¬Peak 0 l := fun _ h => h.ne_zero rfl
  simp [approximate,testTerm,he]

/-- 外积内容已短于截断长度时，对第二个多项式的求和没有被截断。 -/
theorem exact_inner (hμ : Inverts μ) (hx : x ≠ 0) (hr : (contentTri x).natDegree < r)
    (ha : A.Monic) :
    (∑ D ∈ parts r, testTerm μ m r x A D) =
      if Peak x (m+A.natDegree) ∧ contentTri x = A then 1 else 0 := by
  by_cases hp : Peak x (m+A.natDegree)
  · let S := (parts r).filter fun D => (A*D).natDegree < r ∧ A*D ∣ contentTri x
    have hs : ∀ D, D ∈ S ↔ D.Monic ∧ A*D ∣ contentTri x := by
      intro D
      unfold S
      rw [mem_filter,mem_parts]
      refine ⟨fun ⟨⟨hd,_⟩,_,ht⟩ => ⟨hd,ht⟩,fun ⟨hd,ht⟩ => ?_⟩
      have hn := (natDegree_le_of_dvd ht (content_monic hx).ne_zero).trans_lt hr
      exact ⟨⟨hd,(natDegree_le_of_dvd ((dvd_mul_left D A).trans ht)
        (content_monic hx).ne_zero).trans_lt hr⟩,hn,ht⟩
    have h := hμ.2 (content_monic hx) ha S hs
    unfold S at h
    rw [sum_filter] at h
    simpa only [testTerm,hp,true_and] using h
  · simp [testTerm,hp]

/-- 内容短时，截断的法向数与实际法向数相等。 -/
theorem approximate_exact (hμ : Inverts μ) (hne : wedge y z ≠ 0)
    (hr : (contentTri (wedge y z)).natDegree < r) (m : ℕ) :
    approximate μ m r (wedge y z) = (commonNormals m y z).card := by
  rw [independent_count m hne,approximate]
  have hc := mem_parts.mpr ⟨content_monic hne,hr⟩
  rw [sum_eq_single_of_mem _ hc]
  · rw [exact_inner hμ hne hr (content_monic hne)]
    by_cases hh : Peak (wedge y z) (m+(contentTri (wedge y z)).natDegree) <;> simp [hh]
  · intro A ha he
    rw [exact_inner hμ hne hr (mem_parts.mp ha).1,ite_eq_right (fun hh => he hh.2.symm)]

/-- 反演的非零项只可能用到内容的两个首一因子。 -/
theorem approximate_restrict (μ : Poly → ℝ) (m r : ℕ) (x : Tri) :
    let S := (parts r).filter fun D => D ∣ contentTri x
    approximate μ m r x = (directionsCount:ℝ) * ∑ A ∈ S, ∑ D ∈ S, testTerm μ m r x A D := by
  intro S
  unfold approximate
  congr 1
  calc
    _ = ∑ A ∈ S, ∑ D ∈ parts r, testTerm μ m r x A D := by
      symm
      apply sum_subset (filter_subset _ _)
      intro A ha he
      apply sum_eq_zero
      intro D _
      exact ite_eq_right (fun h => he (mem_filter.mpr ⟨ha,(dvd_mul_right _ _).trans h.2.2⟩))
    _ = _ := by
      refine sum_congr rfl fun A _ => ?_
      symm
      apply sum_subset (filter_subset _ _)
      intro D hd he
      exact ite_eq_right (fun h => he (mem_filter.mpr ⟨hd,(dvd_mul_left _ _).trans h.2.2⟩))

/-- 大内容上的粗绝对值估计，损失至多因子数上界的平方。 -/
theorem approximate_bound (hμ : Inverts μ) (hb : DivisorBound (2*k) H)
    (hy : y ∈ triBox k) (hz : z ∈ triBox k) (hne : wedge y z ≠ 0) (m r : ℕ) :
    |approximate μ m r (wedge y z)| ≤ (directionsCount:ℝ)*(H:ℝ)^2 := by
  let S := (parts r).filter fun D => D ∣ contentTri (wedge y z)
  have hdeg : (contentTri (wedge y z)).natDegree ≤ 2*k := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
    have hn : wedge y z i ≠ 0 := hi
    exact (natDegree_le_of_dvd (dvd_content.mp (dvd_refl _) i) hn).trans
      (short_degree (mem_triBox.mp (wedge_short hy hz) i) hn).le
  have hS : S.card ≤ H := hb _ (content_monic hne).ne_zero hdeg S (fun _ ht =>
    ⟨(mem_parts.mp (mem_filter.mp ht).1).1,(mem_filter.mp ht).2⟩)
  rw [approximate_restrict,abs_mul,abs_of_nonneg (Nat.cast_nonneg directionsCount : (0:ℝ) ≤ _)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hs : (S.card:ℝ) ≤ H := by exact_mod_cast hS
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _A ∈ S, ∑ _D ∈ S, (1:ℝ) := by
      refine sum_le_sum fun A _ => (abs_sum_le_sum_abs _ _).trans ?_
      refine sum_le_sum fun D _ => ?_
      unfold testTerm
      split
      · exact hμ.1 _
      · norm_num
    _ = (S.card:ℝ)^2 := by simp [pow_two]
    _ ≤ _ := by gcongr

end
end OddGoldbach.Critical

end CriticalMobius

section CriticalWeighted

/-!
# 截断外积测试的加权消去

先固定第二向量 z，模数 AD 和首端宽度 m−k 足以判定每一个测试。
应用一次投影假设后，再对短多项式和 z 求绝对值和。
大内容只按数量处理，代价来自截断反演的因子数界。
-/

open Polynomial Finset
open scoped Classical

namespace OddGoldbach.Critical

noncomputable section

variable {S : Finset Tri} {W : Tri → ℝ} {μ : Poly → ℝ} {A D : Poly}
  {x y z : Tri} {m k r H : ℕ} {C E : ℝ}

/-- 固定两个短因子及第二向量时，截断项的加权和至多 E。 -/
theorem Projected.test (hp : Projected S W (m-k) r E) (he : 0 ≤ E)
    (hμ : Inverts μ) (ha : A ∈ parts r) (hd : D ∈ parts r) (hz : z ∈ triBox k) :
    |∑ y ∈ S, testTerm μ m r (wedge y z) A D * W y| ≤ E := by
  by_cases h : (A*D).natDegree < r
  · have hmon := (mem_parts.mp ha).1.mul (mem_parts.mp hd).1
    have hs := hp.single hmon h hz (Nat.le_add_right m A.natDegree)
    have hmul := mul_le_mul (hμ.1 D) hs (abs_nonneg _) zero_le_one
    rw [one_mul,← abs_mul,mul_sum] at hmul
    simpa only [testTerm,h,true_and,ite_mul,zero_mul,mul_ite,mul_zero] using hmul
  · simpa only [testTerm,h,false_and,ite_false,zero_mul,sum_const_zero,abs_zero] using he

/-- 一个列向量 z 的全部截断测试。两个短因子的总枚举量至多 (𝓺:ℝ)^(2r)。 -/
theorem Projected.column (hp : Projected S W (m-k) r E) (he : 0 ≤ E)
    (hμ : Inverts μ) (hz : z ∈ triBox k) :
    |∑ y ∈ S, approximate μ m r (wedge y z) * W y| ≤ (directionsCount:ℝ) * (𝓺:ℝ)^(2*r) * E := by
  have hc : ((parts r).card:ℝ) ≤ (𝓺:ℝ)^r := by
    exact_mod_cast ((card_filter_le (vectors r) Monic).trans_eq (card_vectors r))
  have hterm : |∑ A ∈ parts r, ∑ D ∈ parts r, ∑ y ∈ S,
      testTerm μ m r (wedge y z) A D * W y| ≤ (𝓺:ℝ)^(2*r)*E := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _A ∈ parts r, ∑ _D ∈ parts r, E := by
        refine sum_le_sum fun _ ha => (abs_sum_le_sum_abs _ _).trans ?_
        exact sum_le_sum fun _ hd => hp.test he hμ ha hd hz
      _ = (parts r).card * ((parts r).card * E : ℝ) := by simp
      _ ≤ _ := by rw [two_mul,pow_add,mul_assoc]; gcongr
  unfold approximate
  simp only [mul_assoc,sum_mul]
  rw [← mul_sum,sum_comm]
  simp_rw [sum_comm (s := S) (t := parts r)]
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg directionsCount : (0:ℝ) ≤ _)]
  exact mul_le_mul_of_nonneg_left hterm (by positivity)

/-- 对第二向量应用有界性，无须再次投影。 -/
theorem Projected.bilinear (hp : Projected S W (m-k) r E) (he : 0 ≤ E)
    (hμ : Inverts μ) (ht : S ⊆ triBox k) (hw : ∀ y ∈ S, |W y| ≤ C) :
    |∑ z ∈ S, ∑ y ∈ S, approximate μ m r (wedge y z) * W y * W z| ≤
      S.card * ((directionsCount:ℝ) * (𝓺:ℝ)^(2*r) * E * C) := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro z hz
  rw [← sum_mul,abs_mul]
  exact mul_le_mul (hp.column he hμ (ht hz)) (hw z hz) (abs_nonneg _) (by positivity)

/-- 展开平方后，去掉比例点的法向数。 -/
def independent (m : ℕ) (y z : Tri) : ℝ :=
  if wedge y z = 0 then 0 else (commonNormals m y z).card

/-- 截断误差只出现在大内容尾项；该处用因子数平方估计。 -/
theorem approximate_error (hμ : Inverts μ) (hb : DivisorBound (2*k) H)
    (hy : y ∈ triBox k) (hz : z ∈ triBox k) (m r : ℕ) :
    |independent m y z-approximate μ m r (wedge y z)| ≤
      if (y,z) ∈ tailPairs k r then (directionsCount:ℝ)*(1+(H:ℝ)^2) else 0 := by
  by_cases hn : wedge y z = 0
  · simp [independent,hn,approximate_zero,tailPairs]
  by_cases hr : (contentTri (wedge y z)).natDegree < r
  · rw [independent,ite_eq_right hn,approximate_exact hμ hn hr,sub_self,abs_zero]
    split <;> positivity
  have ht : (y,z) ∈ tailPairs k r := mem_filter.mpr ⟨mem_product.mpr ⟨hy,hz⟩,hn,le_of_not_gt hr⟩
  rw [ite_eq_left ht,mul_add,mul_one]
  apply (abs_sub _ _).trans
  refine add_le_add ?_ (approximate_bound hμ hb hy hz hn m r)
  rw [independent,ite_eq_right hn,abs_of_nonneg (Nat.cast_nonneg _),independent_count m hn]
  split <;> simp

end
end OddGoldbach.Critical

end CriticalWeighted

section CriticalSquare

/-!
# 三元临界配对的均方估计

按法向最高次数 m 求平方和。比例部分直接计数；独立部分用外积
内容的截断反演，把每个测试归约到短同余和高位的投影误差 E。
保留全部常数与整数边界，便于选择参数并转成指数界。
-/

open Polynomial Finset
open scoped Classical

namespace OddGoldbach.Critical

noncomputable section

variable {S : Finset Tri} {W : Tri → ℝ} {m k r H : ℕ} {C E : ℝ}

/-- 首一莫比乌斯系数满足所需反演。 -/
theorem inverts_mu : Inverts OddGoldbach.μ := ⟨mu_le,moebius_sum⟩

/-- 因子计数中的可调截断。 -/
def divisorLoss (d n : ℕ) := (n+1)^(𝓺^(d+1)) * 2^(n/(d+1))

/-- 调用实际的首一因子计数界。 -/
theorem divisor_loss (d n : ℕ) : DivisorBound n (divisorLoss d n) :=
  divisor_count d n

/-- 双重求和中的大内容尾项由完整尾集合计数控制。 -/
theorem tail_mass (S : Finset Tri) (k r : ℕ) {L : ℝ} (hl : 0 ≤ L) :
    (∑ z ∈ S, ∑ y ∈ S, if (y,z) ∈ tailPairs k r then L else 0) ≤
      (tailPairs k r).card * L := by
  rw [sum_comm,← sum_product']
  let T := (S ×ˢ S).filter fun t => t ∈ tailPairs k r
  have he : (∑ p ∈ S ×ˢ S, if (p.1,p.2) ∈ tailPairs k r then L else 0) =
      T.card * L := by
    unfold T
    rw [← nsmul_eq_mul,← sum_const,sum_filter]
  refine he.le.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card ?_)) hl)
  exact fun _ ht => (mem_filter.mp ht).2

/-- 对每个右向量对，将独立项替换为短测试之和。 -/
theorem independent_error (hb : DivisorBound (2*k) H) {y z : Tri}
    (hy : y ∈ triBox k) (hz : z ∈ triBox k) (hwy : |W y| ≤ C) (hwz : |W z| ≤ C)
    (m r : ℕ) :
    independent m y z * W y * W z ≤
      (if (y,z) ∈ tailPairs k r then (directionsCount:ℝ)*(1+(H:ℝ)^2)*C^2 else 0) +
      approximate OddGoldbach.μ m r (wedge y z) * W y * W z := by
  rw [← sub_le_iff_le_add,← sub_mul,← sub_mul]
  apply (le_abs_self _).trans
  rw [abs_mul,abs_mul,mul_assoc]
  have h₁ := approximate_error inverts_mu hb hy hz m r
  have h₂ := mul_le_mul hwy hwz (abs_nonneg _) ((abs_nonneg _).trans hwy)
  refine (mul_le_mul h₁ h₂ (by positivity) ((abs_nonneg _).trans h₁)).trans ?_
  rw [← pow_two,ite_mul,zero_mul]

/-- 所有独立向量对的带权贡献。 -/
theorem independent_weighted (hp : Projected S W (m-k) r E) (he : 0 ≤ E)
    (hb : DivisorBound (2*k) H) (ht : S ⊆ triBox k) (hw : ∀ y ∈ S, |W y| ≤ C) :
    (∑ z ∈ S, ∑ y ∈ S, independent m y z * W y * W z) ≤
      (tailPairs k r).card * ((directionsCount:ℝ)*(1+(H:ℝ)^2)*C^2) + S.card * ((directionsCount:ℝ) * (𝓺:ℝ)^(2*r) * E * C) := by
  refine (sum_le_sum fun z hz => sum_le_sum fun y hy =>
    independent_error hb (ht hy) (ht hz) (hw y hy) (hw z hz) m r).trans ?_
  simp only [sum_add_distrib]
  exact add_le_add (tail_mass _ _ _ (by positivity))
    ((le_abs_self _).trans (hp.bilinear he inverts_mu ht hw))

/-- 三元均方界的三个显式误差项。 -/
def squareBound (m k r H s : ℕ) (C E : ℝ) : ℝ :=
  (k:ℝ) * (𝓺:ℝ)^(2*m+2*k+5) * C^2 +
  ((tailPairs k r).card * ((directionsCount:ℝ)*(1+(H:ℝ)^2)*C^2) + s * ((directionsCount:ℝ) * (𝓺:ℝ)^(2*r) * E * C))

/-- 三元配对的均方上界。第一项为比例对，第二项为内容过大的尾，
第三项来自投影。 -/
theorem ternary_square (hp : Projected S W (m-k) r E) (he : 0 ≤ E)
    (hb : DivisorBound (2*k) H) (ht : S ⊆ triBox k) (hn : ∀ y ∈ S, y ≠ 0)
    (hw : ∀ y ∈ S, |W y| ≤ C) (hk : k ≤ m+1) :
    (∑ x ∈ normals m, rowWeight S W x ^ 2) ≤ squareBound m k r H S.card C E := by
  have hs (y z : Tri) : ((commonNormals m y z).card:ℝ) =
      dependent m y z + independent m y z := by
    by_cases h : wedge y z = 0 <;> simp [dependent,independent,h]
  rw [square_expand]
  simp only [hs,add_mul,sum_add_distrib]
  exact add_le_add (dependent_weighted ht hn hw hk) (independent_weighted hp he hb ht hw)

/-- 不含任何几何集合基数的实数界，保留明确的指数节省。 -/
theorem square_numeric (hp : Projected S W (m-k) r E) (he : 0 ≤ E)
    (ht : S ⊆ triBox k) (hn : ∀ y ∈ S, y ≠ 0)
    (hw : ∀ y ∈ S, |W y| ≤ C) (hk : k ≤ m+1) (d : ℕ) :
    (∑ x ∈ normals m, rowWeight S W x ^ 2) ≤
      (k:ℝ) * (𝓺:ℝ)^(2*m+2*k+5) * C^2 +
      ((2*k:ℝ) * (𝓺:ℝ)^(6*k+3) / (𝓺:ℝ)^r * ((directionsCount:ℝ)*(1+(divisorLoss d (2*k):ℝ)^2)*C^2) +
        S.card * ((directionsCount:ℝ) * (𝓺:ℝ)^(2*r) * E * C)) := by
  refine (ternary_square hp he (divisor_loss d _) ht hn hw hk).trans ?_
  unfold squareBound
  apply add_le_add le_rfl
  apply add_le_add _ le_rfl
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply (le_div_iff₀ (by positivity : (0:ℝ) < (𝓺:ℝ)^r)).mpr
  exact_mod_cast (tail_count k r).trans (Nat.mul_le_mul_right _ (Nat.sub_le _ _))

end
end OddGoldbach.Critical

end CriticalSquare

end

section

/-!
Adapted for arbitrary finite fields of odd order from
Conjectures.Goldbach.FfsumMass.CriticalBilinear in CGandGameEngineLearner/goldbach-proofs,
commit 275fa8c, under the Apache License, Version 2.0.
The analytic argument follows Sihan Chen,
Critical polynomials and factorization patterns,
https://hexagonmath.org/2612.01695v1, CC BY 4.0.
-/

open OddCarrier
variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]


section CriticalTransfer

/-!
# 从实际多项式回到三元配对

普通模 D 的特征次幂 的余数已经决定每个三元坐标模 D 的值。若两个原多项式
在高位相同，差的次数上界给出每个三元坐标的高位相同。本节由此
把普通投影误差转成三元坐标的投影误差，并验证配对的行和完全相同。
-/

open Polynomial Finset
open scoped Classical

namespace OddGoldbach.Critical

noncomputable section

/-- 普通多项式上的投影上界。第一参数 n 是允许改变的低位长度，
第二参数 r 是特征次根模数的严格次数上界。 -/
def PolyProjected (T : Finset Poly) (W : Poly → ℝ) (n r : ℕ) (E : ℝ) : Prop :=
  ∀ D : Poly, D.Monic → D.natDegree < r → ∀ P : Poly → Prop,
    (∀ Y ∈ T, ∀ Z ∈ T, D^𝓹 ∣ Y-Z → Y-Z ∈ vectors n → (P Y ↔ P Z)) →
    |∑ Y ∈ T, if P Y then W Y else 0| ≤ E

/-- 原多项式中，以 Cartier 条件筛选后的右权重。 -/
def polyRow (B : Poly) (T : Finset Poly) (W : Poly → ℝ) (f : Poly) : ℝ :=
  ∑ g ∈ T, if cartier (polar B*(f*g)) = 0 then W g else 0

variable {B u v : Poly} {U V : Fin 𝓹 → Poly} {x y : Tri} {T : Finset Poly} {W : Poly → ℝ}
  {Y : Poly → Tri} {n r l k h m e : ℕ} {E : ℝ}

/-- 特征次幂合成保持减法。 -/
theorem synth_sub (V x y : Fin 𝓹 → Poly) : synth V (x-y) = synth V x-synth V y := by
  simp only [synth,Pi.sub_apply,sub_pow_char,mul_sub,sum_sub_distrib]

/-- 特征次幂合成的零输入给出零。 -/
theorem synth_zero (V : Fin 𝓹 → Poly) : synth V 0 = 0 := by
  simp [synth,char_pos.ne']


/-- Coordinate bounds before choosing an indexing of the characteristic. -/
theorem window_coordinates (hm : B.Monic) (hd : Matched B u v U V) (hp : paired B U V)
    {a : Fin 𝓹 → Poly} (hx : synth V a ∈ vectors n) (hn : ∀ i, n ≤ (V i).natDegree+𝓹*l)
    (i : Fin 𝓹) : a i ∈ vectors l := by
  by_cases h0 : a i = 0
  · rw [h0,mem_vectors,degree_zero]
    exact WithBot.bot_lt_coe _
  have hz : synth V a ≠ 0 := by
    intro h
    exact h0 (congrFun (hp.injective hm.ne_zero (h.trans (synth_zero V).symm)) i)
  have hh := short_degree hx hz
  have hl := hp.degree_contribution hm.ne_zero hd.degrees a i h0
  have hle := hn i
  rw [mem_vectors,degree_eq_natDegree h0]
  exact_mod_cast (Nat.lt_of_mul_lt_mul_left (show 𝓹 * (a i).natDegree < 𝓹*l by omega))

/-- In characteristic three, identify the indexing set with the ternary one. -/
def fromTri (h3 : 𝓹 = 3) (x : Tri) : Fin 𝓹 → Poly := fun i => x (finCongr h3 i)

def synthT (h3 : 𝓹 = 3) (V : Fin 𝓹 → Poly) (x : Tri) : Poly :=
  synth V (fromTri h3 x)

theorem liftTri (h3 : 𝓹 = 3) {f : Poly} (h : ∃ a, synth V a = f) :
    ∃ y, synthT h3 V y = f := by
  obtain ⟨a,ha⟩ := h
  refine ⟨fun i => a ((finCongr h3).symm i),?_⟩
  refine Eq.trans (congrArg (synth V) ?_) ha
  funext i
  exact congrArg a ((finCongr h3).symm_apply_apply i)

variable {h3 : 𝓹 = 3}

theorem synthT_zero (h3 : 𝓹 = 3) (V : Fin 𝓹 → Poly) : synthT h3 V 0 = 0 :=
  synth_zero V

theorem synthT_sub (V : Fin 𝓹 → Poly) (x y : Tri) :
    synthT h3 V (x-y) = synthT h3 V x - synthT h3 V y :=
  synth_sub V (fromTri h3 x) (fromTri h3 y)

theorem short_coordinates (hm : B.Monic) (hd : Matched B u v U V) (hp : paired B U V)
    (hx : synthT h3 V x ∈ vectors n) (hn : ∀ i, n ≤ (V i).natDegree+3*l) :
    x ∈ triBox l := by
  apply mem_triBox.mpr
  intro i
  obtain ⟨j,rfl⟩ := (finCongr h3).surjective i
  exact window_coordinates hm hd hp hx (l := l) (fun t => by rw [h3]; exact hn t) j

/-- 逐项读回坐标时，不同原多项式不可能给出同一向量。 -/
theorem coordinate_inj (hY : ∀ f ∈ T, synthT h3 V (Y f) = f) : Set.InjOn Y ↑T :=
  fun f hf g hg he => (hY f hf).symm.trans ((congrArg (synthT h3 V) he).trans (hY g hg))

/-- 低位长度和同余模数满足对应关系时，普通投影蕴含三元投影。 -/
theorem PolyProjected.transfer (hm : B.Monic) (hd : Matched B u v U V) (hp : paired B U V)
    (hY : ∀ f ∈ T, synthT h3 V (Y f) = f)
    (hc : ∀ D : Poly, D.Monic → D.natDegree < r → IsCoprime D B)
    (hn : ∀ i, n ≤ (V i).natDegree+3*l) (ht : PolyProjected T W n r E) :
    Projected (T.image Y) (fun y => W (synthT h3 V y)) l r E := by
  intro D hD hr P hP
  have htest (f) (hf : f ∈ T) (g) (hg : g ∈ T) (hmod : D^𝓹 ∣ f-g)
      (hshort : f-g ∈ vectors n) : P (Y f) ↔ P (Y g) := by
    apply hP _ (mem_image_of_mem Y hf) _ (mem_image_of_mem Y hg)
    constructor
    · apply short_coordinates (h3 := h3) hm hd hp _ hn
      rw [synthT_sub,hY f hf,hY g hg]
      exact hshort
    · intro i
      obtain ⟨j,rfl⟩ := (finCongr h3).surjective i
      apply (hp.mod_iff (fromTri h3 (Y f)) (fromTri h3 (Y g)) (hc D hD hr)).mp _ j
      change D^𝓹 ∣ synthT h3 V (Y f)-synthT h3 V (Y g)
      rw [hY f hf,hY g hg]
      exact hmod
  have h := ht D hD hr (fun g => P (Y g)) htest
  rw [sum_image (coordinate_inj hY)]
  refine le_trans (le_of_eq ?_) h
  congr 1
  exact sum_congr rfl fun g hg => by simp only [hY g hg]

/-- 首一右多项式的坐标有统一上界，且坐标向量不为零。 -/
theorem right_coordinates (hm : B.Monic) (hd : Matched B u v U V) (hp : paired B U V)
    (hy : monicAt h (synthT h3 V y)) (hk : ∀ i, h < (V i).natDegree+3*k) :
    y ∈ triBox k ∧ y ≠ 0 := by
  have ht : synthT h3 V y ∈ vectors (h+1) := by
    rw [mem_vectors,monicAt_degree hy]
    exact_mod_cast Nat.lt_succ_self h
  refine ⟨short_coordinates hm hd hp ht (fun i => hk i),?_⟩
  intro h0
  exact hy.1.ne_zero (h0.symm ▸ synthT_zero h3 V)

/-- 原配对行和与三元正交行和逐项一致。 -/
theorem row_transfer (hm : B.Monic) (hp : paired B U V)
    (hY : ∀ f ∈ T, synthT h3 V (Y f) = f) (W : Poly → ℝ) (x : Tri) :
    polyRow B T W (synthT h3 U x) =
      rowWeight (T.image Y) (fun y => W (synthT h3 V y)) x := by
  rw [rowWeight,sum_image (coordinate_inj hY),polyRow]
  apply sum_congr rfl
  intro g hg
  have he : cartier (polar B*(synthT h3 U x*g)) = 0 ↔ Orth x (Y g) := by
    have hh := hp.zero_iff hm.ne_zero (fromTri h3 x) (fromTri h3 (Y g))
    change cartier (polar B*(synthT h3 U x*synthT h3 V (Y g))) = 0 ↔
      ∑ i, x (finCongr h3 i) * Y g (finCongr h3 i) = 0 at hh
    rw [hY g hg, (finCongr h3).sum_comp (fun i => x i * Y g i)] at hh
    exact hh
  rw [hY g hg]
  by_cases ho : Orth x (Y g)
  · rw [ite_eq_left (he.mpr ho),ite_eq_left ho]
  · rw [ite_eq_right (mt he.mp ho),ite_eq_right ho]

/-- 用于一次调用的所有数值误差项。 -/
def errorBoundThree (m k r d s : ℕ) (C E : ℝ) : ℝ :=
  (k:ℝ) * (𝓺:ℝ)^(2*m+2*k+5) * C^2 +
  ((2*k:ℝ) * (𝓺:ℝ)^(6*k+3) / (𝓺:ℝ)^r * ((directionsCount:ℝ)*(1+(divisorLoss d (2*k):ℝ)^2)*C^2) +
    s * ((directionsCount:ℝ) * (𝓺:ℝ)^(2*r) * E * C))

/-- 固定法向次数，直接控制实际多项式的行权重平方和。 -/
theorem poly_square_level (h3 : 𝓹 = 3) (hm : B.Monic) (hs : Squarefree B) (ha : dual B u v)
    (hd : Matched B u v U V) (hp : paired B U V)
    (hT : ∀ f ∈ T, monicAt h f ∧ jet B v f)
    (hc : ∀ D : Poly, D.Monic → D.natDegree < r → IsCoprime D B)
    (hn : ∀ i, n ≤ (V i).natDegree+3*(m-k)) (hk : ∀ i, h < (V i).natDegree+3*k)
    (hl : k ≤ m+1) (ht : PolyProjected T W n r E) (he : 0 ≤ E)
    {C : ℝ} (hw : ∀ f ∈ T, |W f| ≤ C) (d : ℕ) :
    (∑ x ∈ normals m, polyRow B T W (synthT h3 U x)^2) ≤ errorBoundThree m k r d T.card C E := by
  choose! Y hY using fun f hf => liftTri h3 (hd.exists_right hp hm hs ha (hT f hf).2)
  let S := T.image Y
  have hy : ∀ y ∈ S, monicAt h (synthT h3 V y) ∧ |W (synthT h3 V y)| ≤ C := by
    intro y hy
    obtain ⟨f,hf,rfl⟩ := mem_image.mp hy
    rw [hY _ hf]
    exact ⟨(hT _ hf).1,hw _ hf⟩
  have hshort (y) (hy' : y ∈ S) := right_coordinates hm hd hp (hy y hy').1 hk
  have hsum := square_numeric (ht.transfer hm hd hp hY hc hn) he
    (fun y hy' => (hshort y hy').1) (fun y hy' => (hshort y hy').2)
    (fun y hy' => (hy y hy').2) hl d
  rw [card_image_iff.mpr (coordinate_inj hY)] at hsum
  simp_rw [row_transfer hm hp hY W]
  exact hsum

end
end OddGoldbach.Critical

end CriticalTransfer

section CriticalBilinear

/-!
# 左因子的分层和双线性总误差

两侧格的非零最低次数均不低于 b−e。于是首一的 b+w 次左因子的
三元坐标最高次数落在 ⌊(w−e)/3⌋ 至 ⌊(w+e)/3⌋。平方后可以把每一层
放大到所有本原三元组。柯西不等式随后把平方和转为总误差。
-/

open Polynomial Finset
open scoped Classical

namespace OddGoldbach.Critical

noncomputable section

variable {B u v : Poly} {U V : Fin 𝓹 → Poly} {x : Tri} {h3 : 𝓹 = 3} {S T : Finset Poly} {W : Poly → ℝ}
  {e w h n r k m l : ℕ} {C E : ℝ}

/-- 同一非零向量不能跨越两个最高次数层。 -/
theorem Peak.unique (hm : Peak x m) (hl : Peak x l) : m = l := by
  obtain ⟨i,hi,he⟩ := hm.2
  obtain ⟨j,hj,hf⟩ := hl.2
  have h₁ := short_degree (mem_triBox.mp hl.1 i) hi
  have h₂ := short_degree (mem_triBox.mp hm.1 j) hj
  omega

/-- 首一左因子的最高坐标次数只在短区间中变化。 -/
theorem left_range (hm : B.Monic) (hd : Matched B u v U V) (hp : paired B U V)
    (hu : Balanced B u e) (hv : Balanced B v e)
    (hf : monicAt (B.natDegree+w) (synthT h3 U x)) (hs : Squarefree (synthT h3 U x)) :
    ∃ m ∈ Icc ((w-e)/3) ((w+e)/3), x ∈ normals m := by
  have hx : x ≠ 0 := fun h => hf.1.ne_zero (h.symm ▸ synthT_zero h3 U)
  obtain ⟨m,hq⟩ := peak_exists hx
  obtain ⟨i,hi,he⟩ := hq.2
  obtain ⟨a,rfl⟩ := (finCongr h3).surjective i
  obtain ⟨j,hj,hj'⟩ := pivot_exists hm hd hp (x := fromTri h3 x) hf
  have hu' := hu _ (hd.left.congr a) (hd.left.monic a).ne_zero
  have hv' := hv _ (hd.rightJet j) (hd.rightMonic j).ne_zero
  have h₁ := (left_degree hm hd hp (fromTri h3 x) a hi).trans hf.2.le
  have h₂ := short_degree (mem_triBox.mp hq.1 (finCongr h3 j)) hj
  have h₃ := hd.degrees j
  change (fromTri h3 x a).natDegree = m at he
  change (fromTri h3 x j).natDegree < m+1 at h₂
  rw [he] at h₁
  have hh : (U j).natDegree + 3 * (fromTri h3 x j).natDegree = B.natDegree+w := by
    simpa only [show ∀ t, 𝓹*t = 3*t from fun t => by rw [h3]] using hj'
  have hh' : (U a).natDegree + 3*m ≤ B.natDegree+w := by
    rw [← h3]
    exact h₁
  exact ⟨m,mem_Icc.mpr (by constructor <;> omega),mem_normals.mpr
    ⟨fun _ h => primitive_of_squarefree U (fromTri h3 x) hs (fun i => h _),hq⟩⟩

/-- 各最高次数层互不交叠。 -/
theorem normals_disjoint (I : Finset ℕ) : Set.PairwiseDisjoint (↑I : Set ℕ) normals := by
  intro m _ l _ hne
  exact disjoint_left.mpr fun _ hm hl =>
    hne ((mem_normals.mp hm).2.unique (mem_normals.mp hl).2)

/-- 误差右端关于最高次数单调。 -/
theorem errorBoundThree_mono (h : m ≤ l) (k r d s : ℕ) (C E : ℝ) :
    errorBoundThree m k r d s C E ≤ errorBoundThree l k r d s C E := by
  unfold errorBoundThree
  apply add_le_add _ le_rfl
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  exact pow_le_pow_right₀ order_gt_one_real.le (by omega)

/-- 保留平方自由左因子的所有分层限制，计算实际多项式行和的均方。 -/
theorem poly_square_three (h3 : 𝓹 = 3) (hm : B.Monic) (hs : Squarefree B) (ha : dual B u v)
    (hu : Balanced B u e) (hv : Balanced B v e)
    (hS : ∀ f ∈ S, monicAt (B.natDegree+w) f ∧ Squarefree f ∧ jet B u f)
    (hT : ∀ f ∈ T, monicAt h f ∧ jet B v f)
    (hc : ∀ D : Poly, D.Monic → D.natDegree < r → IsCoprime D B)
    (hn : n+e ≤ B.natDegree+3*((w-e)/3-k))
    (hk : h+e < B.natDegree+3*k) (hl : k ≤ (w-e)/3+1)
    (ht : PolyProjected T W n r E) (he : 0 ≤ E)
    (hw : ∀ f ∈ T, |W f| ≤ C) (d : ℕ) :
    (∑ f ∈ S, polyRow B T W f ^ 2) ≤
      (((w+e)/3+1:ℕ):ℝ) * errorBoundThree ((w+e)/3) k r d T.card C E := by
  obtain ⟨U,V,hd,hp⟩ := dual_bases hm hs ha
  choose! X hX using fun f hf => liftTri h3 (hd.exists_left hp hm hs ha (hS f hf).2.2)
  let I := Icc ((w-e)/3) ((w+e)/3)
  let F := fun x => polyRow B T W (synthT h3 U x) ^ 2
  have hsub : S.image X ⊆ I.biUnion normals := by
    intro x hx
    obtain ⟨f,hf,rfl⟩ := mem_image.mp hx
    apply mem_biUnion.mpr
    exact left_range hm hd hp hu hv (by rw [hX f hf]; exact (hS f hf).1)
      (by rw [hX f hf]; exact (hS f hf).2.1)
  have hlevel (m : ℕ) (hm' : m ∈ I) :
      (∑ x ∈ normals m, F x) ≤ errorBoundThree ((w+e)/3) k r d T.card C E := by
    obtain ⟨hlo,hhi⟩ := mem_Icc.mp hm'
    have hmin (i) := hv _ (hd.rightJet i) (hd.rightMonic i).ne_zero
    exact (poly_square_level h3 hm hs ha hd hp hT hc
      (fun i => by have := hmin i; omega) (fun i => by have := hmin i; omega)
      (by omega : k ≤ m+1) ht he hw d).trans (errorBoundThree_mono hhi _ _ _ _ _ _)
  calc
    _ = ∑ x ∈ S.image X, F x := by
      rw [sum_image (coordinate_inj hX)]
      exact sum_congr rfl fun f hf => by simp only [F,hX f hf]
    _ ≤ ∑ x ∈ I.biUnion normals, F x :=
      sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)
    _ = ∑ m ∈ I, ∑ x ∈ normals m, F x := sum_biUnion (normals_disjoint I)
    _ ≤ ∑ _ ∈ I, errorBoundThree ((w+e)/3) k r d T.card C E := sum_le_sum hlevel
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      have hbound : 0 ≤ errorBoundThree ((w+e)/3) k r d T.card C E := by
        have h₀ := hlevel ((w+e)/3) (mem_Icc.mpr ⟨by omega,le_rfl⟩)
        exact (sum_nonneg fun _ _ => sq_nonneg _).trans h₀
      apply mul_le_mul_of_nonneg_right _ hbound
      apply Nat.cast_le.mpr
      unfold I
      rw [Nat.card_Icc]
      omega

end
end OddGoldbach.Critical

end CriticalBilinear

end

section

/-!
Adapted for arbitrary finite fields of odd order from
Conjectures.Goldbach.FfsumMass.CriticalBilinear in CGandGameEngineLearner/goldbach-proofs,
commit 275fa8c, under the Apache License, Version 2.0.
The analytic argument follows Sihan Chen,
Critical polynomials and factorization patterns,
https://hexagonmath.org/2612.01695v1, CC BY 4.0.
-/



open OddCarrier
variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]

open Polynomial Finset Module
open scoped Classical

namespace OddGoldbach.Critical

noncomputable section

/-!
Transfer the moment bounds back to polynomial rows. The dimensions of the
Cartier coordinates are set by the characteristic, whereas counts are
powers of the order of the field.
-/

open Wide

variable {B u v : Poly} {U V : Fin 𝓹 → Poly} {S T : Finset Poly} {W : Poly → ℝ}
  {n r l k h m e w : ℕ} {C E : ℝ}

def synthBox (V : Fin 𝓹 → Poly) (y : Vec k) : Poly := synth V (coords y)

theorem box_inj {Y : Poly → Vec k} (hY : ∀ f ∈ T, synthBox V (Y f) = f) : Set.InjOn Y ↑T :=
  fun f hf g hg he => (hY f hf).symm.trans ((congrArg (synthBox V) he).trans (hY g hg))

theorem PolyProjected.box {Y : Poly → Vec k}
    (hm : B.Monic) (hd : Matched B u v U V) (hp : paired B U V)
    (hY : ∀ f ∈ T, synthBox V (Y f) = f)
    (hc : ∀ D : Poly, D.Monic → D.natDegree < r → IsCoprime D B)
    (hn : ∀ i, n ≤ (V i).natDegree+𝓹*l) (ht : PolyProjected T W n r E) :
    Project (T.image Y) (fun y => W (synthBox V y)) l r E := by
  intro D hD hr P hP
  have htest (f) (hf : f ∈ T) (g) (hg : g ∈ T) (hmod : D^𝓹 ∣ f-g)
      (hshort : f-g ∈ vectors n) : P (Y f) ↔ P (Y g) := by
    apply hP _ (mem_image_of_mem Y hf) _ (mem_image_of_mem Y hg)
    have he : synth V (coords (Y f))-synth V (coords (Y g)) = f-g :=
      congrArg₂ (· - ·) (hY f hf) (hY g hg)
    intro i
    constructor
    · apply (hp.mod_iff (coords (Y f)) (coords (Y g)) (hc D hD hr)).mp _ i
      rwa [he]
    · apply window_coordinates hm hd hp (a := coords (Y f)-coords (Y g)) _ hn i
      rwa [synth_sub,he]
  have hx := ht D hD hr (fun g => P (Y g)) htest
  rw [sum_image (box_inj hY)]
  refine le_trans (le_of_eq ?_) hx
  congr 1
  exact sum_congr rfl fun g hg => by simp only [hY g hg]

theorem row_box {Y : Poly → Vec k} (hm : B.Monic) (hp : paired B U V)
    (hY : ∀ f ∈ T, synthBox V (Y f) = f) (W : Poly → ℝ) (x : Vec m) :
    polyRow B T W (synthBox U x) = row (T.image Y) (fun y => W (synthBox V y)) x := by
  rw [row,sum_image (box_inj hY),polyRow]
  apply sum_congr rfl
  intro g hg
  have he : cartier (polar B*(synthBox U x*g)) = 0 ↔ ZeroDot x (Y g) := by
    have hh := hp.zero_iff hm.ne_zero (coords x) (coords (Y g))
    change cartier (polar B*(synthBox U x*synthBox V (Y g))) = 0 ↔
      ∑ i, coords x i * coords (Y g) i = 0 at hh
    rw [hY g hg] at hh
    simpa only [ZeroDot,coords,mul_comm] using hh
  rw [hY g hg]
  by_cases h : ZeroDot x (Y g)
  · rw [ite_eq_left h,ite_eq_left (he.mpr h)]
  · rw [ite_eq_right h,ite_eq_right (mt he.mp h)]

theorem left_box (hm : B.Monic) (hs : Squarefree B) (ha : dual B u v)
    (hd : Matched B u v U V) (hp : paired B U V) (hu : Balanced B u e)
    {f : Poly} (hf : monicAt (B.natDegree+w) f) (hj : jet B u f) (hw : w+e < 𝓹*m) :
    ∃ x : Vec m, synthBox U x = f := by
  obtain ⟨a,ha⟩ := hd.exists_left hp hm hs ha hj
  have hf' : monicAt (B.natDegree+w) (synth U a) := ha.symm ▸ hf
  have he (i) := hu _ (hd.left.congr i) (hd.left.monic i).ne_zero
  have hx := left_window hm hd hp hf' (L := m) (fun i => by have := he i; omega)
  exact ⟨fun i => ⟨a i,mem_degreeLT.mpr (hx i)⟩,ha⟩

theorem right_box (hm : B.Monic) (hs : Squarefree B) (ha : dual B u v)
    (hd : Matched B u v U V) (hp : paired B U V) (hv : Balanced B v e)
    {f : Poly} (hf : monicAt h f) (hj : jet B v f) (hk : h+e < B.natDegree+𝓹*k) :
    ∃ y : Vec k, synthBox V y = f := by
  obtain ⟨a,ha⟩ := hd.exists_right hp hm hs ha hj
  have hf' : synth V a ∈ vectors (h+1) := by
    rw [ha,mem_vectors,monicAt_degree hf]
    exact_mod_cast Nat.lt_succ_self h
  have he (i) := hv _ (hd.rightJet i) (hd.rightMonic i).ne_zero
  have hy := window_coordinates hm hd hp hf' (l := k) (fun i => by have := he i; omega)
  exact ⟨fun i => ⟨a i,mem_degreeLT.mpr (mem_vectors.mp (hy i))⟩,ha⟩

theorem poly_square_wide (hp5 : 5 ≤ 𝓹)
    (hm : B.Monic) (hs : Squarefree B) (ha : dual B u v)
    (hu : Balanced B u e) (hv : Balanced B v e)
    (hS : ∀ f ∈ S, monicAt (B.natDegree+w) f ∧ Squarefree f ∧ jet B u f)
    (hT : ∀ f ∈ T, monicAt h f ∧ jet B v f)
    (hc : ∀ D : Poly, D.Monic → D.natDegree < r → IsCoprime D B)
    (hn : n+e ≤ B.natDegree+𝓹*(k-r))
    (hk : h+e < B.natDegree+𝓹*k) (hl : k ≤ m) (hf : w+e < 𝓹*m)
    (hr : r ≤ k) (hr0 : 0 < r)
    (ht : PolyProjected T W n r E) (he : 0 ≤ E) (hC : 0 ≤ C)
    (hw : ∀ f ∈ T, |W f| ≤ C) :
    (∑ f ∈ S, polyRow B T W f ^ 2) ≤ estimate m k r T.card C E := by
  obtain ⟨U,V,hd,hp⟩ := dual_bases hm hs ha
  choose! X hX using fun f h => left_box hm hs ha hd hp hu (hS f h).1 (hS f h).2.2 hf
  choose! Y hY using fun f h => right_box hm hs ha hd hp hv (hT f h).1 (hT f h).2 hk
  have hb (i) := hv _ (hd.rightJet i) (hd.rightMonic i).ne_zero
  have ht' := ht.box hm hd hp hY hc (l := k-r) (fun i => by have := hb i; omega)
  have hz (y) (hy : y ∈ T.image Y) : y ≠ 0 ∧ |W (synthBox V y)| ≤ C := by
    obtain ⟨g,hg,rfl⟩ := mem_image.mp hy
    rw [hY g hg]
    refine ⟨?_,hw _ hg⟩
    intro h0
    apply (hT g hg).1.1.ne_zero
    have he' := hY g hg
    rw [h0] at he'
    exact he'.symm.trans (synth_zero V)
  have hsum := weighted_square hl hp5 hr hr0 (fun y hy => (hz y hy).1) ht' he hC
    (fun y hy => (hz y hy).2)
  rw [card_image_iff.mpr (box_inj hY)] at hsum
  let F := fun x : Vec m => row (T.image Y) (fun y => W (synthBox V y)) x ^ 2
  calc
    _ = ∑ x ∈ S.image X, F x := by
      rw [sum_image (box_inj hX)]
      apply sum_congr rfl
      intro g hg
      unfold F
      rw [← row_box hm hp hY W,hX g hg]
    _ ≤ ∑ x, F x := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
    _ ≤ _ := hsum

def Transfer (b w e n k r : ℕ) : Prop :=
  if 𝓹 = 3 then n+e ≤ b+3*((w-e)/3-k)
  else n+e ≤ b+𝓹*(k-r) ∧ r ≤ k ∧ 0 < r

def errorBound (m k r d s : ℕ) (C E : ℝ) : ℝ :=
  if 𝓹 = 3 then errorBoundThree m k r d s C E
  else estimate (m+1) k r s C E

theorem errorBound_nonneg (m k r d s : ℕ) (hc : 0 ≤ C) (he : 0 ≤ E) :
    0 ≤ errorBound m k r d s C E := by
  unfold errorBound
  split
  · unfold errorBoundThree
    positivity
  exact estimate_nonneg _ _ _ _ hc he

theorem poly_square (hm : B.Monic) (hs : Squarefree B) (ha : dual B u v)
    (hu : Balanced B u e) (hv : Balanced B v e)
    (hS : ∀ f ∈ S, monicAt (B.natDegree+w) f ∧ Squarefree f ∧ jet B u f)
    (hT : ∀ f ∈ T, monicAt h f ∧ jet B v f)
    (hc : ∀ D : Poly, D.Monic → D.natDegree < r → IsCoprime D B)
    (hn : Transfer B.natDegree w e n k r)
    (hk : h+e < B.natDegree+𝓹*k) (hl : k ≤ (w-e)/𝓹+1)
    (ht : PolyProjected T W n r E) (he : 0 ≤ E) (hC : 0 ≤ C)
    (hw : ∀ f ∈ T, |W f| ≤ C) (d : ℕ) :
    (∑ f ∈ S, polyRow B T W f ^ 2) ≤
      (((w+e)/𝓹+1:ℕ):ℝ) * errorBound ((w+e)/𝓹) k r d T.card C E := by
  unfold Transfer at hn
  unfold errorBound
  by_cases h3 : 𝓹 = 3
  · rw [ite_eq_left h3,h3]
    rw [ite_eq_left h3] at hn
    rw [h3] at hk hl
    exact poly_square_three h3 hm hs ha hu hv hS hT hc hn hk hl ht he hw d
  rw [ite_eq_right h3]
  rw [ite_eq_right h3] at hn
  have hp5 : 5 ≤ 𝓹 := by
    obtain ⟨a,ha⟩ := char_odd
    have := char_ge
    omega
  have hl' : k ≤ (w+e)/𝓹+1 :=
    hl.trans (Nat.add_le_add_right (Nat.div_le_div_right (by omega)) _)
  have hf : w+e < 𝓹*((w+e)/𝓹+1) := by
    rw [mul_add,mul_one]
    exact (char_div _).2
  exact (poly_square_wide hp5 hm hs ha hu hv hS hT hc hn.1 hk hl' hf hn.2.1 hn.2.2 ht he hC hw).trans
    (le_mul_of_one_le_left (estimate_nonneg _ _ _ _ hC he) (by exact_mod_cast Nat.le_add_left 1 _))

end
end OddGoldbach.Critical

end
