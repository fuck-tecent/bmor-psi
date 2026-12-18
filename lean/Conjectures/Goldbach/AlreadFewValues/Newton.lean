import Conjectures.Goldbach.AlreadSectorSlope

/-!
# 全格上的牛顿归纳
改写自 goldbach-proofs 的 AlreadSectorSlope，遵循 Apache 2.0 许可。
这里保留原来各个步骤的名称，将 Panel 改为 Stage，Rich 改为 Persistent。
在所有整格换元上排除低次数和一元合成，替代扇区双射条件。
原 SectorNewtonStep、Induction、Cost、Slice、Cover、Positive、
Classification、StartSide、Start、ShiftPackage 和 EvenSparse 中的局部论证依次使用。
-/

namespace Conjectures.Goldbach.ValueCount
open Conjectures.Goldbach.SectorPacking Conjectures.Goldbach.SectorPacking.Newton
open Polynomial

/-- 在一个满秩子格上非负。 -/
def GridPositive (P : Poly) : Prop := ∃ m : ℤ, 0 < m ∧ ∀ z, Grid m z → 0 ≤ value P z

/-- 一元高次多项式在固定分母的格点上给出全部值。 -/
def Scalar (P : Poly) : Prop :=
  ∃ Q : ℝ[X], 2 ≤ Q.natDegree ∧ ∃ D : ℝ, 0 < D ∧
    ∀ z : Pt, ∃ x : ℝ, ∃ t : ℤ, D*x=t ∧ Q.eval x=(value P z:ℝ)

/-- 换元后仍需要高次分析的条件。 -/
structure Difficult (P : Poly) : Prop where
  /-- 子格非负。 -/
  grid : GridPositive P
  /-- 总次数下界。 -/
  degree : 3 ≤ P.totalDegree
  /-- 两坐标次数下界。 -/
  axes : ∀ i, 2 ≤ P.degreeOf i
  /-- 排除一元合成。 -/
  nonscalar : ¬ Scalar P

/-- 对所有可用的坐标变换保留以上条件。 -/
def Persistent (P : Poly) : Prop :=
  ∀ {Q : Poly} {f : Pt → Pt} {A : ℕ}, Chart f → 0 < A →
    (∀ z, value Q (f z) = (A:ℤ)*value P z) → Difficult Q

/-- 恒等变换给出本身的条件。 -/
theorem Persistent.base {P : Poly} (h : Persistent P) : Difficult P :=
  h Chart.id (A := 1) one_pos (by simp)

/-- 合成两个换元并相乘两个倍数。 -/
theorem Persistent.move {P Q : Poly} {f : Pt → Pt} {A : ℕ}
    (h : Persistent P) (hf : Chart f) (ha : 0 < A)
    (he : ∀ z, value Q (f z) = (A:ℤ)*value P z) : Persistent Q := by
  intro R g B hg hb eq
  exact h (hg.comp hf) (Nat.mul_pos hb ha) (fun z => by rw [eq,he,Nat.cast_mul,mul_assoc])

/-- 交换坐标也属于允许的换元。 -/
theorem Persistent.swap {P : Poly} (h : Persistent P) : Persistent (swapP P) :=
  h.move swap_chart (A := 1) one_pos (fun z => by simp [swap_value])

/-- 扇带归纳只需子格上的非负性和最高层。 -/
structure Stage (P : Poly) (S : Set Pt) (r M : ℕ) : Prop where
  /-- 保留所有换元的假设。 -/
  rich : Persistent P
  /-- 幂次为正。 -/
  pos : 0 < r
  /-- 最高层。 -/
  top : TopLayer P r 1 M
  /-- 包含相应的扇带。 -/
  wedge : Wedge S r

section
variable {P Q : Poly} {f : Pt → Pt} {S : Set Pt} {r R n k M d A : ℕ} {c σ : ℤ}
/-- 较小的正整数次有理平移产生合法的新结点，秩严格下降。 -/
theorem Stage.integral (h : Stage P S r R) (hn : 0 < n) (hl : n < r)
    (hi : TopLayer P n 1 M) (hd : 0 < d) (hc : 0 < c) (hσ : σ^2 = 1) :
    ∃ (Q : Poly) (A : ℕ), 0 < A ∧
      (∀ z, value Q (shear d c σ n z) = (A:ℤ)*value P z) ∧
      Stage Q (region (shear d c σ n) S) n M ∧ Earlier (rank Q n M) (rank P r R) := by
  have hs : σ ≠ 0 := by rintro rfl; norm_num at hσ
  -- 使用整格换元构造新多项式及放大倍数。
  have hf := shear_chart hd c hσ hn
  obtain ⟨Q,A,ha,he⟩ := hf.lift P
  obtain ⟨top,small⟩ := smaller_integral hn hl h.top hi hd ha hs he
  have central := h.wedge.integral hl hd hc hσ
  exact ⟨Q,A,ha,he,⟨Persistent.move h.rich hf ha he,hn,top,central.wedge⟩,small⟩
/-- 在正的倒数幂方向交换坐标并平移，得到指数为 k、秩严格下降的新结点。 -/
theorem Stage.reciprocal (h : Stage P S r R) (hk : 1 < k)
    (hi : TopLayer P 1 k M) (hp : 0 < (rank P r R).1)
    (hd : 0 < d) (hc : 0 < c) (hσ : σ^2 = 1) :
    ∃ (Q : Poly) (A : ℕ), 0 < A ∧
      (∀ z : Pt, value Q (shear d c σ k z.swap) = (A:ℤ)*value P z) ∧
      Stage Q (region (fun z : Pt => shear d c σ k z.swap) S) k M ∧
      Earlier (rank Q k M) (rank P r R) := by
  have hk' : 0 < k := by omega
  have hs : σ ≠ 0 := by rintro rfl; norm_num at hσ
  -- 倒数幂换元的横坐标取自旧纵坐标。
  have hf := reciprocal_chart hd c hσ hk'
  obtain ⟨Q,A,ha,he⟩ := hf.lift P
  obtain ⟨top,small⟩ := smaller_reciprocal hk h.pos h.top hi hp hd ha hs hc.ne' he
  have central := h.wedge.reciprocal h.pos hk hd hc hσ
  exact ⟨Q,A,ha,he,⟨Persistent.move h.rich hf ha he,hk',top,central.wedge⟩,small⟩
end

section
variable {P : Poly} {S : Set Pt} {r R n k M : ℕ} {a : ℝ}
/-- 若内层面有根，则当前秩的第一分量为正，允许进行倒数幂次换元。 -/
theorem Stage.positive_rank (h : Stage P S r R) (hn : 0 < n) (hk : 0 < k)
    (hl : n < k*r) (hi : TopLayer P n k M) (hr : (asReal (face P n k M 0)).IsRoot a) :
    0 < (rank P r R).1 := by
  -- 根重数为正，故内层面的最高横指数为正。
  have nz := asReal_ne ((face_nonzero hn hk 0).mpr hi.1)
  have pos := ((rootMultiplicity_pos nz).mpr hr).trans_le (root_le nz a)
  rw [asReal_degree] at pos
  obtain ⟨e,he,em,_⟩ := face_max hn hk 0 hi.1
  obtain ⟨b,hb,bm,_⟩ := face_min h.pos one_pos 0 h.top.1
  change 0 < (face P r 1 R 0).natTrailingDegree
  rw [← em] at pos
  rw [← bm]
  exact pos.trans_le (horizontal_bound hl (hi.active he) (h.top.active hb))

/-- 把降秩后的扇带上界拉回，在剩余方向估计的帮助下覆盖全部正根。 -/
theorem Stage.directions (h : Stage P S r R) (nonrat : Remaining P r)
    (ih : ∀ (Q : Poly) (U : Set Pt) (s T : ℕ), Stage Q U s T →
      Earlier (rank Q s T) (rank P r R) → Thin Q s) : Directions P r := by
  intro n k M hn hk cp hl hi a ha hr
  -- 整数幂方向若根本身有理，直接在两侧作平移。
  by_cases rat : k = 1 ∧ ¬ Irrational a
  · obtain ⟨rfl,hir⟩ := rat
    obtain ⟨c,d,hc,hd,he⟩ := rational_positive ha hir
    rw [Nat.cast_one,div_one]
    rw [one_mul] at hl
    apply Near.integral hd hn he
    intro σ hs
    obtain ⟨Q,A,hA,eq,hq,less⟩ := h.integral hn hl hi hd hc hs
    exact (ih _ _ _ _ hq less).along _ (shear_chart hd c hs hn) hA eq
  -- 排除第一种情况后，k = 1 必然对应无理根。
  have irr : k = 1 → Irrational a := by
    intro e
    by_contra bad
    exact rat ⟨e,bad⟩
  -- 倒数幂方向若 a^k 有理，则其倒数也是可用的正有理平移中心。
  by_cases rat' : n = 1 ∧ ¬ Irrational (a^k)
  · obtain ⟨rfl,hir⟩ := rat'
    have hk' : 1 < k := by
      by_contra! bad
      have he : k = 1 := by omega
      exact hir (by rw [he,pow_one]; exact irr he)
    have invrat : ¬ Irrational (1/a^k) := by rwa [one_div,irrational_inv_iff]
    obtain ⟨c,d,hc,hd,he⟩ := rational_positive (by positivity) invrat
    rw [Nat.cast_one]
    apply Near.reciprocal hd hk ha he
    intro σ hs
    -- 此时旧秩的首项为正，倒数幂变换严格降秩。
    have hp := h.positive_rank one_pos hk hl hi hr
    obtain ⟨Q,A,hA,eq,hq,less⟩ := h.reciprocal hk' hi hp hd hc hs
    exact (ih _ _ _ _ hq less).along _ (reciprocal_chart hd c hs hk) hA eq
  -- 两种消去方式都不适用时，转入剩余方向估计。
  apply nonrat n k M hn hk cp hl hi a ha hr irr
  intro he
  by_contra bad
  exact rat' ⟨he,bad⟩

/-- 固定秩而允许多项式、区域及权重变化，用良基归纳得到每个结点的扇带上界。 -/
theorem by_panels
    (cover : ∀ (P : Poly) (S : Set Pt) (r R : ℕ), Stage P S r R → Directions P r → Thin P r)
    (nonrat : ∀ (P : Poly) (S : Set Pt) (r R : ℕ), Stage P S r R → Remaining P r)
    (h : Stage P S r R) : Thin P r := by
  -- 归纳命题量化具有同一秩的全部结点，以容许换元后区域和多项式改变。
  let C := fun x => ∀ (Q : Poly) (U : Set Pt) (s T : ℕ), Stage Q U s T →
    rank Q s T = x → Thin Q s
  suffices ∀ x, C x from this _ _ _ _ _ h rfl
  intro x
  apply earlier_wf.induction x
  intro x ih Q U s T hq he
  -- 先应用单层覆盖，再把较小秩的完整结论交给方向归约。
  apply cover _ _ _ _ hq
  apply hq.directions (nonrat _ _ _ _ hq)
  intro Q' U' s' T' hq' hs
  exact ih _ (he ▸ hs) _ _ _ _ hq' rfl

end
section
variable {P : Poly} {S : Set Pt} {r R : ℕ} {z : Pt}
/-- 把大坐标的平方界和小坐标的立方界组合成乘积的六次幂界。 -/
private theorem product_bound {x y C : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y)
    (hu : max x y ^ 2 ≤ C) (hv : min x y ^ 3 ≤ C) :
    (x*y)^6 ≤ C^5 := by
  have hc : 0 ≤ C := (sq_nonneg _).trans hu
  have hm : 0 ≤ min x y := le_min (by linarith) (by linarith)
  -- 无论两坐标谁大，最大值与最小值之积都等于原乘积。
  calc
    (x*y)^6 = (max x y ^ 2)^3 * (min x y ^ 3)^2 := by
      rcases le_total x y with h|h
      · rw [max_eq_right h,min_eq_left h]
        ring
      · rw [max_eq_left h,min_eq_right h]
        ring
    _ ≤ C^3 * C^2 := by gcongr
    _ = C^5 := by ring

/-- 在扇带内，全部支撑单项式的共同上界 C 推出 (uv)^6 ≤ C^5。 -/
theorem Stage.mass_bound (h : Stage P S r R) (hx : 0 < z.1) (hy : 0 < z.2)
    (hw : z.1 ≤ z.2^r) {C : ℝ} (hs : ∀ e ∈ P.support, mass z e ≤ C) :
    ((z.1:ℝ)*z.2)^6 ≤ C^5 := by
  have hx' := int_one hx
  have hy' := int_one hy
  apply product_bound hx' hy'
  -- 若纵坐标较大，直接用纵向次数下界。
  · rcases le_or_gt (z.1:ℝ) (z.2:ℝ) with hxy|hxy
    · rw [max_eq_right hxy]
      obtain ⟨e,he,hle⟩ := coordinate_attained ((Persistent.base h.rich).axes 1)
      refine (pow_le_pow_right₀ hy' hle).trans (le_trans ?_ (hs e he))
      exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ hx')
    · rw [max_eq_left hxy.le]
      -- 若横坐标更大，扇带指数不可能为一，故也有横向次数下界。
      have hr : 1 < r := by
        by_contra! hr
        have er : r = 1 := by have := h.pos; omega
        rw [er,pow_one] at hw
        exact hxy.not_ge (by exact_mod_cast hw)
      obtain ⟨e,he,hle⟩ := coordinate_attained ((Persistent.base h.rich).axes 0)
      refine (pow_le_pow_right₀ hx' hle).trans (le_trans ?_ (hs e he))
      exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ hy')
  -- 选择总次数至少三的项，用较小坐标的幂从下方控制它。
  · obtain ⟨e,he,hle⟩ := total_attained (Persistent.base h.rich).degree
    have lower := le_min hx' hy'
    refine (pow_le_pow_right₀ lower hle).trans (le_trans ?_ (hs e he))
    rw [pow_add,mass]
    have hn := zero_le_one.trans lower
    exact mul_le_mul (pow_le_pow_left₀ hn (min_le_left _ _) _)
      (pow_le_pow_left₀ hn (min_le_right _ _) _) (by positivity) (by positivity)

/-- 将单项式控制转化为双曲线计数所需的幂次不等式。 -/
theorem Stage.regular (h : Stage P S r R) {B : ℝ} (hb : 0 < B) :
    OffSparse P {z | 0 < z.1 ∧ 0 < z.2 ∧ z.1 ≤ z.2^r ∧ Regular P B z} := by
  apply hyper_sparse
  refine ⟨B^5,by positivity,?_⟩
  intro z hz
  obtain ⟨hx,hy,hw,hs⟩ := hz
  refine ⟨hx,hy,?_⟩
  rw [← mul_pow]
  exact h.mass_bound hx hy hw hs

end
section
variable {P : Poly} {S : Set Pt} {z : Pt} {r R n k M : ℕ} {a L δ V B : ℝ}
/-- 归纳结点给出的最高层非空，因此多项式支撑也非空。 -/
theorem Stage.support (h : Stage P S r R) : P.support.Nonempty := by
  obtain ⟨e,he⟩ := h.top.1
  exact ⟨e,(layer_mem.mp he).1⟩
/-- 在非根方向，零阶缩放下界控制全部支撑单项式，得到局部上界。 -/
theorem Stage.nonroot (h : Stage P S r R) (hn : 0 < n) (hk : 0 < k)
    (hi : TopLayer P n k M) (ha : 0 < a)
    (hr : ¬ (asReal (face P n k M 0)).IsRoot a) :
    Near P (strip r 1) ((n:ℝ)/k) a := by
  -- 非根方向的根重数是零，纵向导数下界在此就是函数值的下界。
  obtain ⟨δ,V,c,hd,hv,hc,low⟩ := hi.lower_v hn hk ha.ne'
    (Polynomial.rootMultiplicity_eq_zero hr).symm
  let D := max 1 (a+δ)
  have hp : 0 < D := zero_lt_one.trans_le (le_max_left _ _)
  have hb : 0 < D^P.totalDegree/c := by positivity
  refine ⟨δ,V,hd,hv,(h.regular hb).mono ?_⟩
  rintro z ⟨⟨hx,hy,hw⟩,hz⟩
  rw [one_mul] at hw
  refine ⟨hx,hy,hw,?_⟩
  intro e he
  -- 把实点估计转为整数格点估计，再用同一常数处理全部单项式。
  have hu := low z.1 z.2 hz.2.1 hz.2.2
  rw [Nat.cast_zero,sub_zero,Function.iterate_zero_apply,real_value_pair] at hu
  refine (hi.mass_le hk hz hv e he).trans ?_
  calc
    D^P.totalDegree * (z.2:ℝ)^((M:ℝ)/k) =
      D^P.totalDegree/c * (c*(z.2:ℝ)^((M:ℝ)/k)) := by
        rw [← mul_assoc,div_mul_cancel₀ _ hc.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left hu hb.le

/-- 固定内层斜率，用根邻域假设和非根估计覆盖任意正闭区间。 -/
theorem Stage.slice (h : Stage P S r R) (all : Directions P r)
    (hn : 0 < n) (hk : 0 < k) (hcp : Nat.Coprime n k) (hl : n < k*r)
    (b c : ℝ) (hb : 0 < b) :
    OffSparse P {z ∈ strip r 1 | 0 < z.1 ∧ (z.1:ℝ)/(z.2:ℝ)^((n:ℝ)/k) ∈ Set.Icc b c} := by
  apply slice_sparse (S := strip r 1) _ _ _ (fun _ hz => hz.2.1)
  intro a ha
  have ha' := hb.trans_le ha.1
  obtain ⟨M,hi⟩ := top_exists h.support n k
  by_cases hr : (asReal (face P n k M 0)).IsRoot a
  · exact (all n k M hn hk hcp hl hi a ha' hr).mono (Set.subset_univ _)
  · exact h.nonroot hn hk hi ha' hr

end
section
variable {P : Poly} {S : Set Pt} {r R p q : ℕ} {B : ℤ} {z : Pt} {e f : Exponent}
/-- 在两个坐标均充分大时，只可能出现单项式控制或某个有限方向区间。 -/
theorem strip_cover (h : Stage P S r R) (hb : factor P < B) (hz : z ∈ strip r B)
    (hx : factor P < z.1) (hy : factor P < z.2) :
    Regular P 2 z ∨ ∃ p ∈ slopes P r, z ∈ window P r p := by
  rcases regular_or_pair h.support hz.1 hz.2.1 with norm|⟨e,he,f,hf,ne,comp⟩
  · exact Or.inl norm
  right
  rcases comp.cross hx hy (factor_ge P) ne with ⟨hu,hv⟩|⟨hu,hv⟩
  · exact window_of_pair hb hz he hf hu hv comp
  · exact window_of_pair hb hz hf he hu hv comp.symm

/-- 合并轴附近、受控制区域及全部方向区间，得到一条足够窄扇带上的幂次节省。 -/
theorem Stage.cover (h : Stage P S r R) (all : Directions P r) : Thin P r := by
  -- 同一个整数 N 同时控制扇带宽度和需要剔除的有限行列。
  obtain ⟨N,hN⟩ := exists_nat_gt (factor P)
  have hb : factor P < ((N:ℤ):ℝ) := by simpa using hN
  have hf := zero_lt_one.trans_le (factor_ge P)
  have hb' : 0 < (N:ℤ) := by exact_mod_cast hf.trans hb
  -- 对每个候选斜率用紧区间覆盖，再对全部斜率取有限并。
  have spans : OffSparse P (⋃ p ∈ slopes P r, window P r p) := by
    apply finite_sparse
    intro p hp
    obtain ⟨hn,hk,cp,hl⟩ := (Finset.mem_filter.mp hp).2
    exact h.slice all hn hk cp hl (1/factor P) (factor P) (by positivity)
  have axes := (axis_interval P 0 N).union (axis_interval P 1 N)
  refine ⟨N,hb',((axes.union (h.regular (by norm_num : (0:ℝ) < 2))).union spans).mono ?_⟩
  intro z hz
  -- 任一坐标未超过比较倍数时，格点落在已处理的有限行列中。
  by_cases hx : (z.1:ℝ) ≤ factor P
  · exact Or.inl (Or.inl (Or.inl ⟨hz.1.le,show z.1 ≤ (N:ℤ) by exact_mod_cast hx.trans hb.le⟩))
  by_cases hy : (z.2:ℝ) ≤ factor P
  · exact Or.inl (Or.inl (Or.inr ⟨hz.2.1.le,show z.2 ≤ (N:ℤ) by exact_mod_cast hy.trans hb.le⟩))
  -- 其余格点用单项式控制或可比项对的二分结论。
  rcases strip_cover h hb hz (lt_of_not_ge hx) (lt_of_not_ge hy) with reg|hw
  · have hw' := (strip_one hb' hz).2.2
    rw [one_mul] at hw'
    exact Or.inl (Or.inr ⟨hz.1,hz.2.1,hw',reg⟩)
  · obtain ⟨p,hp,hz⟩ := hw
    exact Or.inr (Set.mem_iUnion₂.mpr ⟨p,hp,hz⟩)

/-- 把每层有限覆盖代入字典序归纳后，仅留下不能经有理换元处理的方向。 -/
theorem Stage.thin
    (nonrat : ∀ (P : Poly) (S : Set Pt) (r R : ℕ), Stage P S r R → Remaining P r)
    (h : Stage P S r R) : Thin P r :=
  by_panels (fun _ _ _ _ hp => hp.cover) nonrat h

end
section
variable {P : Poly} {S : Set Pt} {m : ℤ} {r R n k M : ℕ} {a δ : ℝ}
/-- 子格非负性推出每个内层面的横向多项式在正半轴上处处非负。 -/
theorem Stage.positive_face (h : Stage P S r R) (hn : 0 < n) (hk : 0 < k)
    (hl : n < k*r) (hi : TopLayer P n k M) : PositiveFace P n k M := by
  intro x hx
  have el : rescale P n k M 0 0 0 x 1 = (asReal (face P n k M 0)).eval x :=
    hi.horizontal 0 x
  rw [← el]
  by_contra! neg
  -- 若面值为负，先取一个保持严格负号的小邻域。
  obtain ⟨δ,hd,hδ⟩ := rescale_box P n k M 0 0 x 1 (neg_pos.mpr neg)
  obtain ⟨m,hp,hnnGrid⟩ := (Persistent.base h.rich).grid
  -- 在同一邻域中取满足子格及区域条件的实际整数点。
  obtain ⟨t,u,ht,hin,hg,h₁,h₂⟩ := h.wedge.sample hp hn hk hl hx hd
  have hsmall := (abs_lt.mp (hδ _ _ 1 h₁ h₂ (by simpa using hd))).2
  have hs : rescale P n k M 0 0 (t:ℝ)⁻¹ ((u:ℝ)/(t:ℝ)^n) 1 < 0 := by linarith
  -- 缩放只乘以正数，故在该点得到负值，违反子格非负性。
  have eq := hi.scale 0 0 (t:ℝ) ((u:ℝ)/(t:ℝ)^n) 1 (by positivity)
  rw [Nat.mul_zero,Nat.mul_zero,zero_add,pow_zero,one_mul,
    mul_div_cancel₀ _ (by positivity),mul_one,Function.iterate_zero_apply,
    Function.iterate_zero_apply,← Int.cast_pow] at eq
  have hreal := real_value_pair P (u,t^k)
  have hnn : 0 ≤ (value P (u,t^k):ℝ) := by exact_mod_cast hnnGrid _ hg
  rw [← hreal] at hnn
  exact (mul_neg_of_pos_of_neg (pow_pos (by positivity : (0:ℝ) < t) M) hs).not_ge
    (eq ▸ hnn)
end
section
/-- 将普通方向、尖点方向及两种斜率一方向的四条局部计数定理列为明确前提。 -/
structure LocalBounds : Prop where
  /-- 严格阈值 n+(n+k)m < M 给出的普通方向估计。 -/
  ordinary : ∀ {P : Poly} {n k M m : ℕ} {a : ℝ},
    TopLayer P n k M → 0 < n → 0 < k → n ≤ k → 0 < a →
    m = (asReal (face P n k M 0)).rootMultiplicity a → 0 < m → n+(n+k)*m < M →
    ∃ δ V : ℝ, 0 < δ ∧ 1 ≤ V ∧ OffSparse P (band ((n:ℝ)/k) a δ V)
  /-- 斜率 2/3、权重 12、二重根的临界估计。 -/
  cusp : ∀ {P : Poly} {a : ℝ}, TopLayer P 2 3 12 → 0 < a →
    2 = (asReal (face P 2 3 12 0)).rootMultiplicity a →
    ∃ δ V : ℝ, 0 < δ ∧ 1 ≤ V ∧ OffSparse P (band ((2:ℝ)/3) a δ V)
  /-- 斜率一、权重 2m+1 方向的局部估计。 -/
  odd : ∀ {P : Poly} {m : ℕ} {a : ℝ}, TopLayer P 1 1 (2*m+1) → 1 ≤ m → 0 < a →
    Irrational a → IsAlgebraic ℚ a → (minpoly ℚ a).natDegree ≤ 3 →
    m = (asReal (face P 1 1 (2*m+1) 0)).rootMultiplicity a →
    ∃ δ V : ℝ, 0 < δ ∧ 1 ≤ V ∧ OffSparse P (band 1 a δ V)
  /-- 斜率一、权重 2m 的局部估计，还需排除一元合成的条件。 -/
  even : ∀ {P : Poly} {m : ℕ} {a : ℝ}, TopLayer P 1 1 (2*m) → 2 ≤ m → 0 < a →
    Irrational a → IsAlgebraic ℚ a → (minpoly ℚ a).natDegree = 2 →
    m = (asReal (face P 1 1 (2*m) 0)).rootMultiplicity a → Persistent P →
    ∃ δ V : ℝ, 0 < δ ∧ 1 ≤ V ∧ OffSparse P (band 1 a δ V)

variable {P : Poly} {S : Set Pt} {r R n k M m : ℕ} {a : ℝ}
/-- 对 n ≤ k 的非消去方向，用重数与最小多项式的次数选择四类计数结论中的一类。 -/
theorem LocalBounds.classify (B : LocalBounds) (rich : Persistent P)
    (h : TopLayer P n k M) (hn : 0 < n) (hk : 0 < k) (hle : n ≤ k)
    (cp : Nat.Coprime n k) (ha : 0 < a) (hr : (asReal (face P n k M 0)).IsRoot a)
    (hirr : n = 1 → Irrational (a^k))
    (hm : m = (asReal (face P n k M 0)).rootMultiplicity a)
    (good : 2 ≤ m ∨ (n = 1 ∧ k = 1 ∧ 3 ≤ M)) :
    Near P Set.univ ((n:ℝ)/k) a := by
  -- 最高层非空且 a 是根，故 m 为正。
  have mp := (rootMultiplicity_pos (asReal_ne ((face_nonzero hn hk 0).mpr h.1))).mpr hr
  rw [← hm] at mp
  -- 从压缩面取得权重分解和代数次数乘重数的下界。
  obtain ⟨hq,hqr,eq⟩ := compress_root h hn hk cp ha hr
  obtain ⟨i,j,hw⟩ := compressed_degree hq
  obtain ⟨halg,hd⟩ := degree_multiple hq hqr
  rw [← eq,← hm,Nat.mul_comm] at hd
  have hpos := minpoly.natDegree_pos halg.isIntegral
  -- 当 n = 1 时，去掉可换元方向后 a^k 为无理数，代数次数至少二。
  have hnr : n = 1 → 2 ≤ (minpoly ℚ (a^k)).natDegree :=
    fun e => degree_irr (hirr e) halg
  -- 既约性保证 n = k 只有 n = k = 1 一种可能。
  have rn : n = 1 ∨ n < k := by
    rcases hle.eq_or_lt with rfl|lt
    · left
      simpa [Nat.Coprime] using cp
    · exact Or.inr lt
  -- 调用纯自然数分类。低权单根由内层重根条件或初始总次数下界排除。
  rcases critical_weights n k m i j _ _ M hn hk rn mp hpos hnr hd hw with
      lt|⟨low,one⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,hdeg⟩|⟨rfl,rfl,rfl,hdeg⟩
  · exact near_univ (B.ordinary h hn hk hle ha hm mp lt)
  · omega
  · exact near_univ (by simpa using B.cusp h ha hm)
  -- 当 n = k = 1 时，a^k 就是 a，奇权分支所需代数次数上界随之成立。
  · have hia := hirr rfl
    rw [pow_one] at hia halg hdeg
    rw [Nat.cast_one,div_one]
    exact near_univ (B.odd h mp ha hia halg hdeg hm)
  -- 偶权分支必须有 m ≥ 2 且方向恰为二次无理数。
  · have hia := hirr rfl
    rw [pow_one] at hia halg hdeg
    rw [Nat.cast_one,div_one]
    exact near_univ (B.even h (by omega) ha hia halg hdeg hm rich)

/-- 归纳结点的任一剩余方向均能归入四类局部情形，必要时先交换坐标。 -/
theorem LocalBounds.remaining (B : LocalBounds) (h : Stage P S r R) : Remaining P r := by
  intro n k M hn hk cp hl hi a ha hr hi₁ hi₂
  -- 内层面的非负性来自子格近似。
  have pos := h.positive_face hn hk hl hi
  rcases le_or_gt n k with le|lt
  · exact B.classify h.rich hi hn hk le cp ha hr hi₂ rfl
      (Or.inl (pos.double hi hn hk ha hr))
  -- 斜率大于一时交换横纵轴，面上的根和非负性都能传递。
  apply Near.exchange hn hk ha
  have sw := hi.swap hn hk
  have sr := hi.swap_root hn ha hr
  have sp := pos.swap hi hn hk
  have hb : 0 < (1/a)^((k:ℝ)/n) := by positivity
  refine B.classify (Persistent.swap h.rich) sw hk hn lt.le cp.symm hb sr ?_ rfl
    (Or.inl (sp.double sw hk hn hb sr))
  -- 交换后的分子为一时，新的幂次方向等于 1/a，仍为无理数。
  intro he
  rw [← Real.rpow_mul_natCast (by positivity),div_mul_cancel₀ _ (by positivity),
    he,Nat.cast_one,Real.rpow_one,one_div,irrational_inv_iff]
  exact hi₁ he

/-- 结合方向分类、有限覆盖及换元归纳，得到每个归纳结点的正扇带上界。 -/
theorem LocalBounds.thin (B : LocalBounds) (h : Stage P S r R) : Thin P r :=
  h.thin (fun _ _ _ _ h' => B.remaining h')

end
section
/-- 初始扇区中的格点条件、排除一元合成的条件、总次数下界及最高齐次层。 -/
structure SectorData (P : Poly) (s : ℝ) : Prop where
  /-- 在换元下保持条件。 -/
  rich : Persistent P
  /-- 保留高次反设下的总次数下界。 -/
  degree : 3 ≤ P.totalDegree
  /-- 单位权重的最高层就是总次数层。 -/
  top : TopLayer P 1 1 P.totalDegree

variable {P : Poly} {s a : ℝ} {d : ℕ} {c σ : ℤ}
/-- 向内的一侧用次数保持的线性换元进入归纳，空侧则直接取得上界。 -/
theorem SectorData.side (h : SectorData P s) (B : LocalBounds) (hd : 0 < d) (hc : 0 ≤ c)
    (hs : (c:ℝ) ≤ s*d) (hσ : σ^2 = 1) : Along P (start s) (shear d c σ 1) 1 := by
  rcases start_sides hd hc hs hσ with hw|empty
  -- 非空的一侧用线性换元保留最高齐次层及总次数。
  · have hf := shear_chart hd c hσ (show 0 < (1:ℕ) by decide)
    obtain ⟨Q,A,hA,eq⟩ := hf.lift P
    have hs' : σ ≠ 0 := by rintro rfl; norm_num at hσ
    have ht := shift_top one_pos one_pos h.top hd hA hs' one_pos one_pos (integral_shift eq)

    have hq : Stage Q (region (shear d c σ 1) (start s)) 1 P.totalDegree :=
      ⟨Persistent.move h.rich hf hA eq,one_pos,ht,hw⟩
    exact (B.thin hq).along _ hf hA eq
  · exact Along.empty empty

/-- 有理方向两侧的局部结论连同中轴的例外曲线，给出整个方向邻域的上界。 -/
theorem SectorData.rational (h : SectorData P s) (B : LocalBounds) (ha : 0 ≤ a) (hs : a ≤ s)
    (hir : ¬ Irrational a) : Near P (start s) 1 a := by
  have ex : ∃ (c : ℤ) (d : ℕ), 0 ≤ c ∧ 0 < d ∧ a = (c:ℝ)/d := by
    -- 零方向显式取分母一，正有理方向则取通常的整数分子、分母。
    rcases ha.eq_or_lt with rfl|lt
    · exact ⟨0,1,le_rfl,one_pos,by simp⟩
    obtain ⟨c,d,hc,hd,eq⟩ := rational_positive lt hir
    exact ⟨c,d,hc.le,hd,eq⟩
  obtain ⟨c,d,hc,hd,eq⟩ := ex
  rw [eq] at hs
  have hbound := (div_le_iff₀ (by positivity : (0:ℝ) < d)).mp hs
  simpa only [Nat.cast_one] using
    Near.integral hd (show 0 < (1:ℕ) by decide) eq (fun _ hσ => h.side B hd hc hbound hσ)

/-- 初始非根方向上，函数值至少按纵坐标三次增长，可直接应用双曲线估计。 -/
theorem SectorData.nonroot (h : SectorData P s) (ha : 0 < a)
    (hr : ¬ (asReal (face P 1 1 P.totalDegree 0)).IsRoot a) :
    Near P (start s) 1 a := by
  -- 非根处的重数为零，零阶偏导下界即函数值的下界。
  obtain ⟨δ,V,c,hd,hv,hc,low⟩ := h.top.lower_v one_pos one_pos ha.ne'
    (Polynomial.rootMultiplicity_eq_zero hr).symm
  simp only [Nat.cast_one,div_one,Nat.cast_zero,sub_zero,Function.iterate_zero_apply,
    Real.rpow_one,Real.rpow_natCast] at low
  refine ⟨δ,V,hd,hv,hyper_sparse _ _ ⟨(a+δ)^6/c^5,by positivity,?_⟩⟩
  rintro z ⟨_,hx,hy,hi⟩
  have hY := hv.trans hy
  have hY' := zero_lt_one.trans_le hY
  have hy' : 0 < z.2 := by exact_mod_cast hY'
  rw [Real.rpow_one] at hi
  have lb := low (z.1:ℝ) z.2 hy hi
  rw [real_value_pair] at lb
  -- 方向宽度给出 u ≤ (a+δ)v，总次数至少三则给出 v³ 的控制。
  have le : (z.1:ℝ) ≤ (a+δ)*z.2 := (div_le_iff₀ hY').mp (by linarith [(abs_lt.mp hi).2])
  have lb' : (z.2:ℝ)^3 ≤ |(value P z:ℝ)|/c := by
    rw [le_div_iff₀ hc,mul_comm]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hY h.degree) hc.le).trans lb
  refine ⟨hx,hy',?_⟩
  -- 将乘积六次幂先控制在常数乘 v^12 以下，再用 v^12 ≤ v^15。
  calc
    ((z.1:ℝ)*z.2)^6 ≤ ((a+δ)*z.2*z.2)^6 := by gcongr
    _ = (a+δ)^6 * (z.2:ℝ)^12 := by ring
    _ ≤ (a+δ)^6 * ((z.2:ℝ)^3)^5 := by
      rw [← pow_mul]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hY (by decide)) (by positivity)
    _ ≤ (a+δ)^6 * (|(value P z:ℝ)|/c)^5 := by gcongr
    _ = _ := by rw [div_pow,div_mul_eq_mul_div,mul_div_assoc]

/-- 在闭方向区间内，分别处理有理方向、无理根与无理非根。 -/
theorem SectorData.near (h : SectorData P s) (B : LocalBounds) (ha : 0 ≤ a) (hs : a ≤ s) :
    Near P (start s) 1 a := by
  by_cases irr : Irrational a
  -- 无理方向在区间内必严格为正，可区分是否为最高齐次层的根。
  · have ha' : 0 < a := lt_of_le_of_ne ha irr.ne_zero.symm
    by_cases hr : (asReal (face P 1 1 P.totalDegree 0)).IsRoot a
    · have near := B.classify h.rich h.top one_pos one_pos le_rfl (by decide) ha' hr
        (fun _ => by simpa using irr) rfl (Or.inr ⟨rfl,rfl,h.degree⟩)
      rw [Nat.cast_one,div_one] at near
      exact near.mono (Set.subset_univ _)
    · exact h.nonroot ha' hr
  · exact h.rational B ha hs irr

/-- 合并方向参数区间上的有限覆盖和两条坐标轴，获得整个初始扇区的曲线外上界。 -/
theorem SectorData.sparse (h : SectorData P s) (B : LocalBounds) : OffSparse P (start s) := by
  -- 先去掉纵坐标为零的点，便于应用按比值组织的紧区间覆盖。
  let U : Set Pt := {z ∈ start s | 0 < z.2}
  have all (a : ℝ) (ha : a ∈ Set.Icc 0 s) : Near P U 1 a :=
    (h.near B ha.1 ha.2).mono (fun _ hu => hu.1)
  -- 两轴各由一个非零线性多项式处理。
  have sides := (axis_line P 0 0).union (axis_line P 1 0)
  have hs := slice_sparse 1 0 s (S := U) (fun _ hu => hu.2) all
  refine (sides.union hs).mono ?_
  intro z hz
  obtain ⟨hx,hy,hxy⟩ := hz
  rcases hx.eq_or_lt with he|hx
  · exact Or.inl (Or.inl he.symm)
  rcases hy.eq_or_lt with he|hy
  · exact Or.inl (Or.inr he.symm)
  -- 正象限内比值 u/v 自动属于 [0,s]。
  refine Or.inr ⟨⟨⟨hx.le,hy.le,hxy⟩,hy⟩,hx,?_⟩
  rw [Real.rpow_one]
  exact ⟨by positivity,(div_le_iff₀ (by positivity)).mpr hxy⟩
end
section
variable {P : Poly} {a b : ℝ} {m d : ℕ}

/-- 将合成恒等式、固定公分母和一元计数矛盾连接起来。 -/
theorem quadratic_obstruction {A B : ℚ} {c : ℕ → ℕ → ℝ}
    (h : ShiftExpansion P a b m (2*m) c) (hm : 2 ≤ m)
    (hd : (minpoly ℚ a).natDegree=2) (hb : b=(A:ℝ)+B*a)
    (hl : ∀ i j, i < j → c i j=0)
    (honto : Persistent P) : False := by
  obtain ⟨D,hD,hq⟩ := RationalLattice.quadratic a A B
  let Q := (scalarPoly P A B m).map (algebraMap ℚ ℝ)
  -- 外层一元多项式次数至少为 m，因此可使用二次增长结论。
  have hdeg : 2 ≤ Q.natDegree := by
    rw [show Q=(scalarPoly P A B m).map (algebraMap ℚ ℝ) by rfl,natDegree_map]
    exact hm.trans (h.scalar_degree hb hl hd)
  apply honto.base.nonscalar
  refine ⟨Q,hdeg,D,by positivity,fun z => ?_⟩
  obtain ⟨t,ht⟩ := hq z
  refine ⟨normQuad a A B z.1 z.2,t,ht,?_⟩
  unfold Q
  rw [← h.compose hb hl hd,value_aeval]
/-- 当 d=2m、m≥2 且方向 a 为二次无理数时，存在移位展开及 i<j 的非零系数。 -/
theorem quadratic_shift (h : TopLayer P 1 1 (2*m)) (hm : 2 ≤ m)
    (_ha : Irrational a) (hdeg : (minpoly ℚ a).natDegree=2)
    (hroot : m=(asReal (face P 1 1 (2*m) 0)).rootMultiplicity a)
    (honto : Persistent P) :
    ∃ b : ℝ, ∃ c : ℕ → ℕ → ℝ, ShiftExpansion P a b m (2*m) c ∧
      ∃ i j : ℕ, i < j ∧ c i j ≠ 0 := by
  have h₁ := shift_center h (show 1 ≤ m by omega) (by omega) hroot
  -- 确定平移量的二次域表示，把不存在越界项的反设交给合成矛盾。
  obtain ⟨A,B,hb⟩ := shiftCenter_rational h (show 1 ≤ m by omega) (by omega) hdeg hroot
  refine ⟨_,_,h₁,?_⟩
  by_contra! hl
  exact quadratic_obstruction h₁ hm hdeg hb hl honto
set_option maxHeartbeats 700000 in
/-- 任一二次无理临界根都具有一个固定带区，其曲线外的小值点数有幂次节省。 -/
theorem even_sparse (h : TopLayer P 1 1 (2*m)) (hm : 2 ≤ m) (ha : 0 < a)
    (hi : Irrational a) (halg : IsAlgebraic ℚ a) (hdeg : (minpoly ℚ a).natDegree = 2)
    (hroot : m = (asReal (face P 1 1 (2*m) 0)).rootMultiplicity a) (hrich : Persistent P) :
    ∃ δ V : ℝ, 0 < δ ∧ 1 ≤ V ∧ OffSparse P (band 1 a δ V) := by
  -- 从二次域的系数结构得到平移、非对角项及允许的实指数。
  obtain ⟨η,he,he',hex⟩ := even_exponent m
  obtain ⟨b,c,hc,hoff⟩ := quadratic_shift h hm hi hdeg hroot hrich
  obtain ⟨H,A,hH,ha',hor⟩ := band_horizontal P (2*m) a b η ha he
  obtain ⟨δ,V,C,R,hδ,hV,hC,est⟩ := hc.even_input hm hoff A η ha' he hex
  obtain ⟨ρ,U,hρ,hU,hband⟩ := hor δ hδ
  obtain ⟨B,Y₀,hB,hY₀,hcount⟩ := even_spacing a b C η hi halg hdeg.le hC he he'
  -- 统一升高纵坐标下限，保留同一个例外多项式 H。
  let W := max U (max V Y₀)
  have hw : 1 ≤ W := hU.trans (le_max_left _ _)
  refine h.irrational_sparse ha hroot (by omega) le_rfl (by omega) he he'
    H hH ρ W B hρ hw hB ?_
  intro N Y hn hy hN T hT ht
  obtain ⟨hu,h'⟩ := max_le_iff.mp hy
  obtain ⟨hv,hy₀⟩ := max_le_iff.mp h'
  -- 对同一盒中任意一个格点，将横向导数输入平方偏差估计。
  have bound (z : Pt) (hz : z ∈ T) :
      Y^(12*η) ≤ C*N ∧ |(z.1:ℝ)-a*z.2-b| * Y ≤ C*N*Y^η ∧
      |(((z.1:ℝ)-a*z.2-b)*z.2)^2+R z.2| ≤ C*N*Y^(5*η) ∧
      ∀ w : ℝ, (z.2:ℝ) ≤ w → w ≤ 2*Y → |R z.2-R w| * Y ≤ C*N^2*Y^(2*η)*|w-z.2| := by
    obtain ⟨hz',hk,hp,h₁,h₂⟩ := ht z hz
    have hm' : z ∈ band 1 a ρ U := band_mono le_rfl (le_max_left _ _) hz'
    obtain ⟨hs,hh⟩ := hband N Y hn (hU.trans hu) z hm' hk hp h₁ h₂
    refine est _ _ _ _ hn hv hN h₁ hs ?_
    rwa [show (z.1:ℝ)-a*z.2-b+a*z.2+b = z.1 by ring]
  -- 非空性用于取得盒子的共同高度上界。同号偏差之间的间隔给出计数。
  obtain ⟨z,hz⟩ := hT
  refine hcount N Y T R hn hy₀ (bound z hz).1 hN ?_ ?_
  · intro w hw'
    obtain ⟨_,_,_,h₁,h₂⟩ := ht w hw'
    obtain ⟨_,h₃,h₄,_⟩ := bound w hw'
    exact ⟨h₁,h₂,h₃,h₄⟩
  · intro p hp q hq hpq
    exact (bound p hp).2.2.2 _ hpq (ht q hq).2.2.2.2.le

end

/-- 对任意正向扇区，四类局部上界经归纳得到曲线外的幂次节省。 -/
theorem sector {P : Poly} (h : Persistent P) (s : ℝ) : OffSparse P (start s) := by
  obtain ⟨e,he,_⟩ := total_attained h.base.degree
  obtain ⟨M,ht⟩ := top_exists (P := P) ⟨e,he⟩ 1 1
  have hi : SectorData P s := ⟨h,h.base.degree,by rw [ht.total]; exact ht⟩
  exact hi.sparse ⟨TopLayer.strict_sparse,TopLayer.cusp_sparse,TopLayer.odd_sparse,even_sparse⟩

/-- 在换元像上使用局部结论并拉回。 -/
theorem pull_sector {P : Poly} (h : Persistent P) (U : Set Pt)
    {f : Pt → Pt} (hf : Chart f) (hm : Set.MapsTo f U (start 1)) : OffSparse P U := by
  obtain ⟨Q,A,ha,he⟩ := hf.lift P
  exact hf.transfer hm ha he (sector (h.move hf ha he) 1)

/-- 沿对角线切分第一象限。 -/
theorem quadrant {P : Poly} (h : Persistent P) :
    OffSparse P {z | 0 ≤ z.1 ∧ 0 ≤ z.2} := by
  have h' := pull_sector h {z | 0 ≤ z.1 ∧ 0 ≤ z.2 ∧ z.2 ≤ z.1} swap_chart
    (by
      intro z hz
      refine ⟨hz.2.1,hz.1,?_⟩
      simpa using hz.2.2)
  apply ((sector h 1).union h').mono
  intro z hz
  rcases le_total z.1 z.2 with hl|hl
  · exact Or.inl ⟨hz.1,hz.2,by simpa using hl⟩
  · exact Or.inr ⟨hz.1,hz.2,hl⟩

/-- 取横坐标的相反数，将两个象限并为上半平面。 -/
theorem half {P : Poly} (h : Persistent P) : OffSparse P {z | 0 ≤ z.2} := by
  have hf := shear_chart (d := 1) one_pos 0 (σ := -1) (by norm_num) (n := 1) one_pos
  obtain ⟨Q,A,ha,he⟩ := hf.lift P
  have h' := hf.transfer (S := {z | z.1 ≤ 0 ∧ 0 ≤ z.2}) (by
    intro z hz
    exact ⟨by simpa [shear] using hz.1,hz.2⟩) ha he (quadrant (h.move hf ha he))
  apply ((quadrant h).union h').mono
  intro z hz
  exact (le_total 0 z.1).imp (fun e => ⟨e,hz⟩) (fun e => ⟨e,hz⟩)

/-- 交换两坐标、反射、再交换回来，合并上下半平面。 -/
theorem full {P : Poly} (h : Persistent P) : OffSparse P Set.univ := by
  have hr := shear_chart (d := 1) one_pos 0 (σ := -1) (by norm_num) (n := 1) one_pos
  have hf := swap_chart.comp (hr.comp swap_chart)
  obtain ⟨Q,A,ha,he⟩ := hf.lift P
  have h' := hf.transfer (S := {z | z.2 ≤ 0}) (by
    intro z hz
    change 0 ≤ (shear 1 0 (-1) 1 z.swap).1
    simpa [shear] using hz) ha he (half (h.move hf ha he))
  exact ((half h).union h').mono (fun z _ => le_total 0 z.2)

end Conjectures.Goldbach.ValueCount
