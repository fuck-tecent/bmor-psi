import Conjectures.Goldbach.AlreadSectorSlope.SectorCost
import Conjectures.Goldbach.AlreadSectorSlope.SectorInduction

/-!
# 固定斜率上的紧区间覆盖

归一化比值限制在一个正的闭有界区间时，每个非根附近由最高层控制全部单项式，
每个根附近则用相应方向的局部结论。各邻域可能有不同的起始高度，
先把高度较低的整数点并入有限条直线，再用紧性抽取有限子覆盖。
-/

namespace Conjectures.Goldbach.SectorPacking.Newton

open MvPolynomial Filter

variable {P : Poly} {S : Set Pt} {z : Pt} {r R n k M : ℕ} {a L δ V B : ℝ}

/-- 支撑非空时，每对整数权重都有达到最大值的一层。 -/
theorem top_exists (h : P.support.Nonempty) (n k : ℕ) : ∃ M, TopLayer P n k M := by
  obtain ⟨e,he,hmax⟩ := Finset.exists_max_image P.support (weight n k) h
  exact ⟨weight n k e,⟨e,layer_mem.mpr ⟨he,rfl⟩⟩,hmax⟩

/-- 归纳结点给出的最高层非空，因此多项式支撑也非空。 -/
theorem Panel.support (h : Panel P S r R) : P.support.Nonempty := by
  obtain ⟨e,he⟩ := h.top.1
  exact ⟨e,(layer_mem.mp he).1⟩

/-- 整数格点处的实数代入等于先取整数值再嵌入实数域。 -/
theorem real_value_pair (P : Poly) (z : Pt) :
    aeval ![(z.1:ℝ),(z.2:ℝ)] P = (value P z : ℝ) := by
  obtain ⟨x,y⟩ := z
  rw [value_sum]
  simpa [Int.cast_sum] using mixed_sum P 0 0 (x:ℝ) (y:ℝ)

/-- 在固定方向带上，每个单项式都不超过共同常数乘 v^(M/k)。 -/
theorem TopLayer.mass_le (h : TopLayer P n k M) (hk : 0 < k)
    (hz : z ∈ band ((n:ℝ)/k) a δ V) (hv : 1 ≤ V) (e : Exponent) (he : e ∈ P.support) :
    mass z e ≤ (max 1 (a+δ))^P.totalDegree * (z.2:ℝ)^((M:ℝ)/k) := by
  let D := max 1 (a+δ)
  have hD : 1 ≤ D := le_max_left _ _
  have hD' : 0 ≤ D := zero_le_one.trans hD
  have hz' : (1:ℝ) ≤ z.2 := hv.trans hz.2.1
  have hp : (0:ℝ) < z.2 := by linarith
  have hr : (0:ℝ) < z.1 := by exact_mod_cast hz.1
  -- 利用方向带上限，把横坐标换成常数乘 v^(n/k)。
  have hratio : (z.1:ℝ) ≤ D*(z.2:ℝ)^((n:ℝ)/k) := by
    apply (div_le_iff₀ (by positivity)).mp
    exact (show (z.1:ℝ)/(z.2:ℝ)^((n:ℝ)/k) ≤ a+δ by
      linarith [(abs_lt.mp hz.2.2).2]).trans (le_max_right _ _)
  have he' := weight_one_le he
  simp only [weight,one_mul] at he'
  -- 最高层条件保证合并后的纵坐标实数指数不超过 M/k。
  have hw : (n:ℝ)/k*e 0 + e 1 ≤ (M:ℝ)/k := by
    have hw' : (n:ℝ)*e 0+k*e 1 ≤ M := by exact_mod_cast (show n*e 0+k*e 1 ≤ M from h.2 e he)
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ (by positivity : (0:ℝ) < k)).mpr
    rw [add_mul,div_mul_cancel₀ _ (by positivity),mul_comm (e 1:ℝ)]
    exact hw'
  -- 常数底数至少为一，故横向幂次可统一提高到多项式总次数。
  calc
    mass z e ≤ (D*(z.2:ℝ)^((n:ℝ)/k))^(e 0)*(z.2:ℝ)^(e 1) := by
      unfold mass
      gcongr
    _ = D^(e 0) * (z.2:ℝ)^((n:ℝ)/k*e 0 + e 1) := by
      rw [Real.rpow_add hp,Real.rpow_mul_natCast hp.le,Real.rpow_natCast,mul_pow,mul_assoc]
    _ ≤ D^P.totalDegree * (z.2:ℝ)^((M:ℝ)/k) :=
      mul_le_mul (pow_le_pow_right₀ hD (by omega))
        (Real.rpow_le_rpow_of_exponent_le hz' hw) (by positivity) (by positivity)

/-- 在非根方向，零阶缩放下界控制全部支撑单项式，得到局部上界。 -/
theorem Panel.nonroot (h : Panel P S r R) (hn : 0 < n) (hk : 0 < k)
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

/-- 有限族区域各有曲线外上界时，它们的并也有同类上界。 -/
theorem finite_sparse {ι : Type} (P : Poly) (t : Finset ι) (U : ι → Set Pt)
    (h : ∀ i ∈ t, OffSparse P (U i)) : OffSparse P (⋃ i ∈ t, U i) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    refine OffSparse.curve 1 one_ne_zero ?_
    simp
  | @insert i t _ ih =>
    have hi := h i (Finset.mem_insert_self _ _)
    have ht := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    simpa only [Finset.set_biUnion_insert] using hi.union ht

/-- 把局部估计中的纵坐标下界去掉，所增加的低行由坐标直线吸收。 -/
theorem Near.local (h : Near P S L a) (hy : ∀ z ∈ S, 0 < z.2) :
    ∃ δ : ℝ, 0 < δ ∧ OffSparse P {z ∈ S | |(z.1:ℝ)/(z.2:ℝ)^L-a| < δ ∧ 0 < z.1} := by
  obtain ⟨δ,V,hd,_,hs⟩ := h
  obtain ⟨N,hN⟩ := exists_nat_ge V
  refine ⟨δ,hd,(hs.union (axis_interval P 1 N)).mono ?_⟩
  rintro z ⟨hz,hi,hx⟩
  rcases le_total V (z.2:ℝ) with hv|hv
  · exact Or.inl ⟨hz,hx,hv,hi⟩
  · exact Or.inr ⟨(hy z hz).le,show z.2 ≤ (N:ℤ) by exact_mod_cast hv.trans hN⟩

/-- 由正闭区间上每一点的局部上界得到整个比值区间的统一上界。 -/
theorem slice_sparse (L b c : ℝ) (hy : ∀ z ∈ S, 0 < z.2)
    (h : ∀ a ∈ Set.Icc b c, Near P S L a) :
    OffSparse P {z ∈ S | 0 < z.1 ∧ (z.1:ℝ)/(z.2:ℝ)^L ∈ Set.Icc b c} := by
  classical
  -- 为每个区间内的中心取一个有效半径，区间外的半径可任取正值。
  have ex (a : ℝ) : ∃ δ : ℝ, 0 < δ ∧ (a ∈ Set.Icc b c →
      OffSparse P {z ∈ S | |(z.1:ℝ)/(z.2:ℝ)^L-a| < δ ∧ 0 < z.1}) := by
    by_cases ha : a ∈ Set.Icc b c
    · obtain ⟨δ,hd,hs⟩ := (h a ha).local hy
      exact ⟨δ,hd,fun _ => hs⟩
    · exact ⟨1,one_pos,fun e => (ha e).elim⟩
  choose d hd hs using ex
  -- 闭区间紧，抽出的有限个中心都仍在区间中。
  obtain ⟨t,ht,sub⟩ := isCompact_Icc.elim_nhds_subcover
    (fun a => Metric.ball a (d a)) (s := Set.Icc b c)
    (fun a _ => Metric.ball_mem_nhds a (hd a))
  -- 只合并有限多个局部上界，因此仅需有限多个例外因子。
  refine (finite_sparse P t _ (fun a ha => hs a (ht a ha))).mono ?_
  rintro z ⟨hz,hx,hi⟩
  obtain ⟨a,ha,hm⟩ := Set.mem_iUnion₂.mp (sub hi)
  rw [Metric.mem_ball,Real.dist_eq] at hm
  exact Set.mem_iUnion₂.mpr ⟨a,ha,hz,hm,hx⟩

/-- 固定内层斜率，用根邻域假设和非根估计覆盖任意正闭区间。 -/
theorem Panel.slice (h : Panel P S r R) (all : Directions P r)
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

end Conjectures.Goldbach.SectorPacking.Newton
