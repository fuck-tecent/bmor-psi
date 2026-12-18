import Conjectures.Goldbach.FfsumMass.PatternProfile
import Conjectures.Goldbach.FfsumMass.PatternBad
import Conjectures.Goldbach.FfsumMass.FFScreenError
import Conjectures.Goldbach.FfsumMass.PatternRectangle

section PatternPickedMean

/-!
# 已经提出的小因子的平均权重

每个被提出的素因子有一次质量因子，正好抵消次数 j 的不可约多项式数上界
3ʲ/j 中的分母。因此所有小于 t 的单因子的总权不超过 t。取出 k 个因子时
按有序选择作上界，放弃 k! 的节省后仍可完成预算。
-/

namespace FFSum.Pattern.Degree

open Finset Polynomial
open scoped Classical

noncomputable section

/-- 去掉差分常数后的 k 个小因子权。 -/
def pieces (d t : ℝ) (k : ℕ) (X : Finset Poly) : ℝ :=
  if X.card = k ∧ ∀ P ∈ X, normDeg d P < t then ∏ P ∈ X, normDeg d P else 0

/-- 归一化次数非负。 -/
theorem norm_nonneg (d : ℝ) (hd : 0 ≤ d) (P : Poly) : 0 ≤ normDeg d P := by
  unfold normDeg
  positivity

/-- 提取的权非负。 -/
theorem pieces_nonneg {d : ℝ} (hd : 0 < d) (t : ℝ) (k : ℕ) (X : Finset Poly) :
    0 ≤ pieces d t k X := by
  unfold pieces
  split
  · exact prod_nonneg fun P _ => norm_nonneg _ hd.le P
  · exact le_rfl

/-- 把 k+1 个小因子里任取一个作为首个标记。 -/
theorem pieces_step {d : ℝ} (hd : 0 < d) (t : ℝ) (k : ℕ) (X : Finset Poly) :
    pieces d t (k+1) X ≤ splitTest (fun S T => pieces d t 1 S * pieces d t k T) X := by
  have hp (S : Finset Poly) : 0 ≤ pieces d t 1 S * pieces d t k (X \ S) :=
    mul_nonneg (pieces_nonneg hd t _ _) (pieces_nonneg hd t _ _)
  by_cases h : X.card = k+1 ∧ ∀ P ∈ X, normDeg d P < t
  · obtain ⟨P,hP⟩ := card_pos.mp (by omega : 0 < X.card)
    have hs : ({P} : Finset Poly) ⊆ X := singleton_subset_iff.mpr hP
    have h₁ : ({P} : Finset Poly).card = 1 ∧ ∀ Q ∈ ({P} : Finset Poly), normDeg d Q < t :=
      ⟨card_singleton _,fun _ hq => h.2 _ (hs hq)⟩
    have h₂ : (X \ {P}).card = k ∧ ∀ Q ∈ X \ {P}, normDeg d Q < t :=
      ⟨by rw [card_sdiff_of_subset hs,h.1,card_singleton,Nat.add_sub_cancel],
        fun _ hq => h.2 _ (mem_sdiff.mp hq).1⟩
    refine le_trans (le_of_eq ?_) (single_le_sum
      (f := fun S => pieces d t 1 S * pieces d t k (X \ S)) (fun S _ => hp S)
      (mem_powerset.mpr hs))
    rw [pieces,ite_eq_left h,pieces,ite_eq_left h₁,pieces,ite_eq_left h₂,mul_comm,prod_sdiff hs]
  · rw [pieces,ite_eq_right h]
    exact sum_nonneg fun S _ => hp S

/-- 单因子层上恰是归一化次数，非零则该因子小于 t。 -/
theorem pieces_single {d t : ℝ} {i y : ℕ} {F : Poly} (h : F ∈ modelSet y i)
    (he : pieces d t 1 (factors F) ≠ 0) :
    Irreducible F ∧ (i:ℝ)/d < t ∧ pieces d t 1 (factors F) = i/d := by
  have hs : (factors F).card = 1 ∧ ∀ P ∈ factors F, normDeg d P < t := by
    by_contra hh
    exact he (ite_eq_right hh)
  obtain ⟨P,hP⟩ := card_eq_one.mp hs.1
  have hm := mass_sample d h
  rw [hP,mass,sum_singleton] at hm
  exact ⟨(factors_one (mem_modelSet.mp h).1 (mem_modelSet.mp h).2.2.2).mp hs.1,
    hm ▸ hs.2 P (by simp [hP]),
    by rw [pieces,ite_eq_left hs,hP,prod_singleton,hm]⟩

/-- 零次首一多项式不能产生一个小因子。 -/
theorem pieces_zero (y : ℕ) (d t : ℝ) : mean y (pieces d t 1) 0 = 0 := by
  rw [mean,sum_eq_zero,zero_div]
  intro A ha
  by_contra he
  have hi := (pieces_single ha he).1
  have ht := prime_deg_pos (mem_modelSet.mp ha).1 hi
  rw [(mem_modelSet.mp ha).2.1] at ht
  exact (Nat.lt_irrefl _ ht)

/-- 第 i+1 次的小因子平均权至多是一个网格步长。 -/
theorem pieces_grade {d t : ℝ} (hd : 0 < d) (y i : ℕ) :
    mean y (pieces d t 1) (i+1) ≤ if i < ⌊t*d⌋₊ then 1/d else 0 := by
  by_cases hh : i < ⌊t*d⌋₊
  · rw [ite_eq_left hh,mean]
    let A := (modelSet y (i+1)).filter fun F => pieces d t 1 (factors F) ≠ 0
    have ha : A ⊆ primes (i+1) := by
      intro F hf
      obtain ⟨h,hne⟩ := mem_filter.mp hf
      obtain ⟨hm,he,_⟩ := mem_modelSet.mp h
      exact mem_primes.mpr ⟨hm,(pieces_single h hne).1,he⟩
    have hx : ((A.card:ℝ) * ((i+1:ℕ):ℝ)) ≤ 3^(i+1) := by
      rw [mul_comm]
      exact_mod_cast ((Nat.mul_le_mul_left _ (card_le_card ha)).trans
        (prime_formula (i+1) (Nat.succ_pos _)).1)
    have he : (∑ F ∈ modelSet y (i+1), pieces d t 1 (factors F)) =
        ∑ _F ∈ A, ((i+1:ℕ):ℝ)/d := by
      rw [← sum_filter_ne_zero]
      exact sum_congr rfl fun F hf =>
        (pieces_single (mem_filter.mp hf).1 (mem_filter.mp hf).2).2.2
    rw [he,sum_const,nsmul_eq_mul]
    field_simp
    exact hx
  · rw [ite_eq_right hh,mean,sum_eq_zero,zero_div]
    intro F hf
    by_contra hn
    have ht := (div_lt_iff₀ hd).mp (pieces_single hf hn).2.1
    exact hh (Nat.le_floor ht.le)

/-- 汇总所有正次数的单因子层。 -/
theorem pieces_one {d t : ℝ} (hd : 0 < d) (ht : 0 < t) (y n : ℕ) :
    pref (mean y (pieces d t 1)) n ≤ t := by
  rw [pref,sum_range_succ',pieces_zero,add_zero]
  refine (sum_le_sum (fun _ _ => pieces_grade hd y _)).trans ?_
  rw [← sum_filter]
  have hs : (range n).filter (fun i => i < ⌊t*d⌋₊) ⊆ range ⌊t*d⌋₊ :=
    fun _ hi => mem_range.mpr (mem_filter.mp hi).2
  refine (sum_le_sum_of_subset_of_nonneg (f := fun _ => 1/d) hs
    (fun _ _ _ => by positivity)).trans ?_
  rw [sum_const,card_range,nsmul_eq_mul,← mul_div_assoc,mul_one,div_le_iff₀ hd]
  exact Nat.floor_le (by positivity)

/-- 有序选择的上界已经足够，不需区分同次的小因子。 -/
theorem pieces_pref {d t : ℝ} (hd : 0 < d) (ht : 0 < t) (y n k : ℕ) :
    pref (mean y (pieces d t k)) n ≤ t^k := by
  induction k with
  | zero =>
    rw [pow_zero]
    exact mean_empty y n (fun X hx => ite_eq_right (fun h => (card_pos.mpr hx).ne' h.1))
      (by simp [pieces])
  | succ k ih =>
    have he := mean_prefix y n (pieces_nonneg hd t 1) (pieces_nonneg hd t k)
      (pieces_step hd t k)
    rw [pow_succ']
    exact he.trans (mul_le_mul (pieces_one hd ht y n) ih
      (prefix_nonneg (mean_nonneg y (pieces_nonneg hd t k)) n) ht.le)

/-- 补回第 k 阶差分的统一常数。 -/
theorem picked_pref {d t : ℝ} (hd : 0 < d) (ht : 0 < t) (y n k : ℕ) :
    pref (mean y (pickedWeight (normDeg d) k t)) n ≤ diffCost k * t^k := by
  have he (X : Finset Poly) : pickedWeight (normDeg d) k t X = diffCost k * pieces d t k X := by
    unfold pickedWeight pieces
    split <;> simp
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (pieces_pref hd ht y n k)
    (diffCost_nonneg k))
  simp only [pref,mean,he,← mul_sum,mul_div_assoc]

end

end FFSum.Pattern.Degree

end PatternPickedMean

section PatternColors

/-!
# 平方展开的标记系数

平方产生两张可相交的列表，按两张列表的并计数，每个素因子至多四种状态。
初始标记与该并集不交，因此再乘至多两种选择。八色估计有意保留冗余，
便于直接在无平方模型上作标记卷积。
-/

namespace FFSum.Pattern.Degree

open Finset
open scoped Classical

noncomputable section

variable {a b : Test Poly} {w : Poly → ℝ} {H l e u r : ℝ}

/-- 固定不交并的系数，一旦给定第一部分，第二部分恰是补集。 -/
theorem separate_coeff (a b : Test Poly) (X : Finset Poly) :
    separate a b X = splitTest (fun S T => a S * b T) X := by
  rw [separate,collect,splitTest]
  refine sum_congr rfl fun S hs => ?_
  have h := mem_powerset.mp hs
  have hu : S ∪ (X \ S) = X := by
    ext P
    simp only [mem_union,mem_sdiff]
    exact ⟨fun hx => hx.elim (fun hp => h hp) And.left,
      fun hp => or_iff_not_imp_left.mpr fun hn => ⟨hp,hn⟩⟩
  have hd : Disjoint S (X \ S) := disjoint_left.mpr
    (fun _ hp hq => (mem_sdiff.mp hq).2 hp)
  rw [sum_eq_single_of_mem (X \ S) (mem_powerset.mpr sdiff_subset),ite_eq_left hu,ite_eq_left hd]
  intro T _ ht
  split
  · rename_i he
    split
    · rename_i hd'
      exfalso
      apply ht
      rw [← he,union_sdiff_left,sdiff_eq_self_of_disjoint hd'.symm]
    · exact rfl
  · exact rfl

/-- 每个标记的两次独立选取产生至多四次方个贡献。 -/
theorem join_bound (ha : ∀ S, |a S| ≤ 1) (hb : ∀ S, |b S| ≤ 1) (X : Finset Poly) :
    |joinMark a b X| ≤ (4:ℝ)^X.card := by
  rw [joinMark,collect]
  have he (S T : Finset Poly) : |if S ∪ T = X then a S * b T else 0| ≤ 1 := by
    split
    · rw [abs_mul]
      simpa only [one_mul] using mul_le_mul (ha S) (hb T) (abs_nonneg _) zero_le_one
    · simp
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun S _ =>
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun T _ => he S T)).trans_eq ?_)
  rw [sum_const,sum_const,card_powerset,nsmul_eq_mul,nsmul_eq_mul,mul_one,
    Nat.cast_pow,Nat.cast_ofNat,← mul_pow]
  norm_num

/-- 线性平方中的每个因子权绝对值至多一。 -/
theorem taper_bound (hw : ∀ P, 0 ≤ w P) (hh : 0 < H) (S : Finset Poly) :
    |scalar w (taper H) S| ≤ 1 := by
  have hm : 0 ≤ mass w S := sum_nonneg fun _ _ => hw _
  rw [scalar,abs_mul,show |sign S| = 1 by simp [sign,abs_pow],one_mul,
    taper,abs_of_nonneg (le_max_right _ _)]
  exact max_le (sub_le_self _ (div_nonneg hm hh.le)) zero_le_one

/-- 三张列表的合并系数受八色权控制。 -/
theorem expand_bound (hw : ∀ P, 0 ≤ w P) (hh : 0 < H) (ha : ∀ S, |a S| ≤ 1)
    (X : Finset Poly) : |expand w H a X| ≤ colors 8 X := by
  rw [expand,separate_coeff,splitTest]
  let f := scalar w (taper H)
  have he (S : Finset Poly) : |a S * joinMark f f (X \ S)| ≤ (4:ℝ)^X.card := by
    have hj := join_bound (taper_bound hw hh) (taper_bound hw hh) (X \ S)
    rw [abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _) (ha S)).trans (hj.trans ?_)
    exact pow_le_pow_right₀ (by norm_num) (card_le_card sdiff_subset)
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun S _ => he S).trans_eq ?_)
  rw [sum_const,nsmul_eq_mul,card_powerset,Nat.cast_pow,Nat.cast_ofNat,← mul_pow,colors]
  norm_num

/-- 初始线性权绝对值至多一，额外截断只能降低绝对值。 -/
theorem initial_bound (hw : ∀ P, 0 ≤ w P) (hb : e ≤ 1/2) (S : Finset Poly) :
    |initialY w l e u id S| ≤ 1 := by
  have hm : 0 ≤ mass w S := sum_nonneg fun _ _ => hw _
  rw [initialY,id_eq,retain]
  split
  · rw [coeff_abs _ _ _ hb,Set.indicator_apply]
    split
    · linarith
    · exact zero_le_one
  · simp

/-- 具体平方标记在半质量以内，且系数具有统一的八色上界。 -/
theorem lifted_bounds (hw : ∀ P, 0 ≤ w P) (hr : 0 < r) (he : e+r < 1/2) (S : Finset Poly) :
    |liftedY w l e u r id S| ≤ colors 8 S ∧
      (liftedY w l e u r id S ≠ 0 → mass w S < 1/2) := by
  refine ⟨expand_bound hw (half_pos hr) (initial_bound hw (by linarith)) S,?_⟩
  intro hs
  exact (liftedY_mem hr rfl (fun P _ => hw P) hs).2.trans he

end

end FFSum.Pattern.Degree

end PatternColors

section PatternFixed

/-!
# 固定网格的无符号模型主项

每格使用同一组整数分点。舍弃格不用模型估计，其余格的代价由各自上取整预算
控制，总预算小于一，故各格都有足够的绝对误差余量。
-/

namespace FFSum.Pattern.Degree

open Finset Grid

noncomputable section

variable {y n m i j : ℕ}

/-- 便于复用已经通过整数检验的单格几何。 -/
abbrev Geom (i j : ℕ) : Prop :=
  Geometry (X i) (X (i+1)) (Y j) (Y (j+1))
    (q (cell i j).dx) (q (cell i j).dy) (q (cell i j).r)

/-- 第二坐标的所有分点至少为四分之一。 -/
theorem grid_quarter (j : ℕ) : 1/4 ≤ Y j := by
  have hs : Y 0 ≤ Y j := q_le (Nat.div_le_div_right (Nat.mul_le_mul_left _
    (show 72+0 ≤ 72+j by omega)))
  linarith [limits.2.2.1]

/-- 每个网格预算非负。 -/
theorem budget_nonneg (i j : ℕ) : 0 ≤ Grid.budget (cell i j) := by
  unfold Grid.budget
  positivity

/-- 任一保留格的代价不超过一。 -/
theorem price_le_one (hi : i < 22) (hj : j < 16) (hk : ¬Skip (cell i j)) :
    price i j ≤ 1 := by
  have h₁ : price i j ≤ Grid.budget (cell i j) := by
    simpa only [price,X,Y,cell] using cost_le (p := cell i j) (valid hi hj) hk
  have h₂ := single_le_sum (f := fun j => Grid.budget (cell i j))
    (fun j _ => budget_nonneg i j) (mem_range.mpr hj)
  have h₃ := single_le_sum (f := fun i => ∑ j ∈ range 16, Grid.budget (cell i j))
    (fun i _ => sum_nonneg (fun j _ => budget_nonneg i j)) (mem_range.mpr hi)
  exact h₁.trans (h₂.trans (h₃.trans (budget_total.le.trans (by norm_num))))

/-- 第一坐标的单向非负估价。 -/
theorem Ready.row_bound (h : Ready y n) (hi : i < 22) (hj : j < 16) (g : Geom i j) :
    model y n (majorX (normDeg n) (X i) (X (i+1)) (q (cell i j).dx)) ≤
      (1+tolerance)^4 * priceX (X i) (X (i+1)) (q (cell i j).dx) := by
  obtain ⟨_,hab,_,_,_,_,_,_,_,_,_,_,_,hx,_⟩ := valid hi hj
  exact h.reserve.majorX_bound g.a_pos g.ab g.b_half.le g.dx_pos
    (h.cut (q_le hx)) (h.mesh g.b_half.le (grid_gap hab))

/-- 第二坐标的单向非负估价，平方半径符合窗口要求。 -/
theorem Ready.col_bound (h : Ready y n) (hi : i < 22) (hj : j < 16) (g : Geom i j) :
    model y n (majorY (normDeg n) (Y j) (Y (j+1)) (q (cell i j).dy) (q (cell i j).r)) ≤
      (1+tolerance)^5 * priceY (Y j) (Y (j+1)) (q (cell i j).dy) (q (cell i j).r) := by
  obtain ⟨_,_,_,_,hle,_,hy,_,_,_,hr,_⟩ := valid hi hj
  have hb := g.ea.le.trans (g.ab.le.trans g.b_half.le)
  exact h.reserve.majorY_bound g.l_pos g.le_lt hb g.dy_pos
    (h.cut (q_le hy)) (h.mesh hb (grid_gap hle)) g.r_pos
    (by linarith only [g.support,grid_quarter (j+1)])
    (by linarith only [g.support,grid_quarter (j+1)]) (h.radius (q_le hr))

/-- 代入 δ 后，任何保留格的正模型余量都小于 ε/6。 -/
theorem positive_cell (h : Ready y n) (h' : Ready y m)
    (hi : i < 22) (hj : j < 16) (hk : ¬Skip (cell i j)) (g : Geom i j) :
    productModel y n m (majorX (normDeg n) (X i) (X (i+1)) (q (cell i j).dx))
      (majorY (normDeg m) (Y j) (Y (j+1)) (q (cell i j).dy) (q (cell i j).r)) ≤
      priceX (X i) (X (i+1)) (q (cell i j).dx) *
        priceY (Y j) (Y (j+1)) (q (cell i j).dy) (q (cell i j).r) + (1/10000)/6 := by
  have hx := h.row_bound hi hj g
  have hy := h'.col_bound hi hj g
  rw [product_apply]
  refine (mul_le_mul hx hy (model_majorY_nonneg _ _ _ _ _ _)
    ((model_majorX_nonneg _ _ _ _ _).trans hx)).trans ?_
  rw [mul_mul_mul_comm,← pow_add,price_product]
  change (1+tolerance)^(4+5) * price i j ≤ price i j + (1/10000)/6
  unfold tolerance
  linarith only [price_le_one hi hj hk]

/-- 有符号模型中的第一坐标只需与网格分母有关的粗界。 -/
theorem Ready.row_abs (h : Ready y n) (hi : i < 22) (hj : j < 16) (g : Geom i j) :
    |model y n (active (normDeg n) (X i) (X (i+1)) (q (cell i j).dx))| ≤ (10:ℝ)^20 := by
  refine (model_abs (fun _ _ => active_abs _ _ _ _ _)).trans ((h.row_bound hi hj g).trans ?_)
  have hb : 0 < 1-X (i+1) := by linarith only [g.b_half]
  rw [priceX,Grid.density_eq g.a_pos g.dx_pos g.dx_a,Grid.density_eq hb g.dx_pos g.dx_b]
  have hx := g.dx_pos
  have hcut : q 1 ≤ q (cell i j).dx := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,h₀,_⟩ := valid hi hj
    exact q_le h₀
  have hd : (2/3)/q (cell i j).dx ≤ (2:ℝ)*10^9 := by
    refine (div_le_div_of_nonneg_left (by norm_num) (q_pos (by decide : 0 < 1)) hcut).trans ?_
    norm_num [q,D]
  have hj' : J (X i) (X (i+1)) ≤ 1 := by
    have hs := mul_le_mul (show X (i+1)-X i ≤ 1 by linarith [g.a_pos,g.b_half])
      (show 1-X i-X (i+1) ≤ 1 by linarith [g.a_pos,g.ab])
      (by linarith [g.ab,g.b_half]) zero_le_one
    unfold J
    linarith
  have hd' : 0 ≤ (2/3)/q (cell i j).dx := by positivity
  have hu := mul_le_mul (mul_le_mul hj' hd hd' zero_le_one) hd hd' (by norm_num)
  refine (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ (1+tolerance)^4)).trans ?_
  norm_num [tolerance]

end

end FFSum.Pattern.Degree

end PatternFixed

section PatternSignedModel

/-!
# 带符号测试的比较模型

适用于支撑严格小于半质量且系数由八色权支配的任意合并标记。
先用未标记余因子的 Möbius 消去，再对标记求绝对值。次序相反将无法
获得总次数的倒数及额外的十次方节省。最后代入固定格的平方标记。
-/

namespace FFSum.Pattern.Degree

open Finset Polynomial Grid
open scoped Classical

noncomputable section

variable {y n m i j : ℕ} {f : Test Poly}

/-- 标记部分与余部各自带上整体奇偶符号。 -/
def signedMark (f : Test Poly) (S T : Finset Poly) : ℝ := sign S * f S * sign T

/-- 标记与补集的符号乘积复原整个模式的符号。 -/
theorem signed_split (f : Test Poly) : signed f = splitTest (signedMark f) := by
  funext X
  rw [signed,unsigned,mul_sum,splitTest]
  refine sum_congr rfl fun S hs => ?_
  rw [signedMark,sign_sdiff (mem_powerset.mp hs)]
  linear_combination -(sign X * f S) * sign_sq S

/-- 每一层先对余因子精确求和。 -/
theorem signed_pair (f : Test Poly) (y i j : ℕ) :
    paired y i j (signedMark f) =
      (∑ A ∈ modelSet y i, sign (factors A) * f (factors A) * avoid y j A) / 3^i := by
  rw [paired,show ∀ x : ℝ, x / (3^i*3^j) = x / 3^j / 3^i by intro x; ring,sum_div]
  congr 1
  refine sum_congr rfl fun A _ => ?_
  rw [avoid,← mul_div_assoc,mul_sum]
  congr 1
  exact sum_congr rfl fun B hb => by
    rw [signedMark,factors_sign (mem_modelSet.mp (mem_filter.mp hb).1).2.2.2]

/-- 对每个次数层，提取八色质量的平均值。 -/
theorem Ready.sign_grade (h : Ready y n) (hi : i ≤ n)
    (hf : ∀ S, |f S| ≤ colors 8 S ∧ (f S ≠ 0 → mass (normDeg n) S < 1/2)) :
    n * |paired y i (n-i) (signedMark f)| ≤
      5 * ratio y n^10 * mean y (colors 8) i := by
  have hd := h.reserve.pos_n
  rw [signed_pair,abs_div,abs_of_pos (by positivity : (0:ℝ)<3^i),mean,
    ← mul_div_assoc,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) hd.le).trans ?_
  rw [mul_sum,mul_sum]
  refine sum_le_sum fun A ha => ?_
  rw [abs_mul,abs_mul,show |sign (factors A)| = 1 by simp [sign,abs_pow],one_mul,
    mul_comm |f (factors A)|,← mul_assoc]
  by_cases he : f (factors A) = 0
  · rw [he,abs_zero,mul_zero]
    unfold colors
    positivity
  have hu := (hf _).2 he
  rw [mass_sample n ha] at hu
  have hj : (n:ℝ)/2 ≤ ((n-i:ℕ):ℝ) := by
    rw [Nat.cast_sub hi]
    linarith only [(div_lt_iff₀ hd).mp hu]
  exact mul_le_mul (h.avoid_long ha hi hj) (hf _).1 (abs_nonneg _) (by positivity)

/-- 半质量以下任意八色标记的统一带符号估计。 -/
theorem Ready.signed_bound (h : Ready y n)
    (hf : ∀ S, |f S| ≤ colors 8 S ∧ (f S ≠ 0 → mass (normDeg n) S < 1/2)) :
    |model y n (signed f)| ≤ 1/(10:ℝ)^26 := by
  have hd := h.reserve.pos_n
  rw [signed_split,model_split,abs_mul,abs_of_pos hd]
  refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) hd.le).trans ?_
  rw [mul_sum]
  refine (sum_le_sum (fun i hi => h.sign_grade (Nat.le_of_lt_succ (mem_range.mp hi)) hf)).trans ?_
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left (colors_bound h.y_pos 8 n) (by positivity)).trans h.signed_price

/-- 具体平方展开后的带符号模型估计。 -/
theorem Ready.smoothed {l e u r : ℝ} (h : Ready y n) (hr : 0 < r) (he : e+r < 1/2) :
    |model y n (Pattern.smoothed (normDeg n) l e u r)| ≤ 1/(10:ℝ)^26 := by
  rw [Pattern.smoothed,map_neg,abs_neg]
  exact h.signed_bound (lifted_bounds (norm_nonneg _ h.reserve.pos_n.le) hr he)

/-- 每个保留格的带符号模型剩余小于单格误差的六分之一。 -/
theorem signed_cell (h : Ready y n) (h' : Ready y m)
    (hi : i < 22) (hj : j < 16) (g : Geom i j) :
    |productModel y n m (active (normDeg n) (X i) (X (i+1)) (q (cell i j).dx))
      (smoothed (normDeg m) (Y j) (Y (j+1)) (q (cell i j).dy) (q (cell i j).r))| ≤
      (1/10000)/6 := by
  rw [product_apply,abs_mul]
  exact (mul_le_mul (h.row_abs hi hj g) (h'.smoothed g.r_pos g.support)
    (abs_nonneg _) (by norm_num)).trans (by norm_num)

end

end FFSum.Pattern.Degree

end PatternSignedModel

section PatternOuter

/-!
# 窄条带未标记部分

提取至多三个小素因子后，余部至少占九成。外标记只占不到 0.44，
故剩下的因子仍在长平方窗口内。外标记中每个因子至少为 t/2，贡献
至多 3/t；未标记余部的平方贡献至多 168/t。两者相乘留出整数余量。
-/

namespace FFSum.Pattern.Degree

open Finset
open scoped Classical

noncomputable section

variable {y n j i z m : ℕ} {t : ℝ}

/-- 选取外标记后，只在补集中插入线性截断平方。 -/
def outerMark (d t : ℝ) (S T : Finset Poly) : ℝ :=
  outerWeight (normDeg d) t S * sieve (normDeg d) (t/4) T

/-- 不展开平方时，外标记总重非负。 -/
theorem outer_nonneg (d t : ℝ) (X : Finset Poly) : 0 ≤ splitTest (outerMark d t) X :=
  sum_nonneg fun _ _ => mul_nonneg (outerWeight_nonneg _ _ _) (sieve_nonneg _ _ _)

/-- 当外标记次数过大时，该层完全没有贡献。 -/
theorem outer_zero (y i j : ℕ) (d t : ℝ) (hi : ¬(i:ℝ)/d < 44/100) :
    paired y i j (outerMark d t) = 0 := by
  rw [paired,sum_eq_zero,zero_div]
  intro A ha
  refine sum_eq_zero fun B _ => ?_
  rw [outerMark,outerWeight,mass_sample d ha,ite_eq_right (fun h => hi h.2),zero_mul]

/-- 去掉互素条件后的外标记层。 -/
theorem outer_pair (h : Ready y n) (hz : (z:ℝ) < t/2*n) (i j : ℕ) :
    paired y i j (outerMark n t) ≤ R z i * squareAvg y j n (t/4) := by
  have he : R z i = avg z i (fun _ => 1) := by
    rw [avg,sum_const,nsmul_eq_mul,mul_one,R,density]
  rw [he,squareAvg]
  refine paired_product (fun _ => zero_le_one) (fun _ => sieve_nonneg _ _ _) ?_
  intro A ha B hb
  unfold outerMark outerWeight
  split
  · rename_i hw
    rw [ite_eq_left (And.intro (forced_rough h.reserve.pos_n hz ha hw.1)
      (mem_modelSet.mp hb).2.2.1)]
  · rw [zero_mul]
    split
    · rw [one_mul]
      exact sieve_nonneg _ _ _
    · exact le_rfl

/-- 逐层放入平方窗口。 -/
theorem outer_term (h : Ready y n) (ht : 0 < t) (hh : t ≤ 1/100)
    (hty : (y:ℝ) ≤ t*n) (hz : (z:ℝ) < t/2*n)
    (hm : 9/10*(n:ℝ) ≤ m) (hi : i ≤ m) :
    n * paired y i (m-i) (outerMark n t) ≤ R z i * (168/t) := by
  have hd := h.reserve.pos_n
  by_cases hx : (i:ℝ)/n < 44/100
  · have hs := (div_lt_iff₀ hd).mp hx
    have hj : (n:ℝ)/4 + 4*(n*(t/4)) ≤ ((m-i:ℕ):ℝ) := by
      rw [Nat.cast_sub hi]
      linarith only [mul_le_mul_of_nonneg_right hh hd.le,hs,hm,hd]
    have he := h.reserve.square_dynamic (by positivity : 0 < t/4) (by linarith)
      hj (by linarith only [hty])
    refine (mul_le_mul_of_nonneg_left (outer_pair h hz _ _) hd.le).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (he.trans_eq (by ring)) (R_nonneg _ _)
  · rw [outer_zero _ _ _ _ _ hx,mul_zero]
    exact mul_nonneg (R_nonneg _ _) (by positivity)

/-- 取整后的外标记阈值与总前缀质量。 -/
theorem outer_prefix (h : Ready y n) (ht : 0 < t) (hh : t ≤ 1/100)
    (hty : (y:ℝ) ≤ t*n) (hm : m ≤ n) :
    ∃ z : ℕ, (z:ℝ) < t/2*n ∧ pref (R z) m ≤ 3/t := by
  let z := ⌈t/2*n⌉₊ - 1
  have hd := h.reserve.pos_n
  have hz : (z:ℝ) < t/2*n := Nat.lt_ceil.mp (by
    have hp := Nat.ceil_pos.mpr (show 0 < t/2*n by positivity)
    unfold z
    omega)
  have he : ⌈t/2*n⌉₊ ≤ z+1 := by unfold z; omega
  have he' := (Nat.le_ceil (t/2*n)).trans (show ((⌈t/2*n⌉₊ : ℕ):ℝ) ≤ (z:ℝ)+1 by
    exact_mod_cast he)
  have hsmall : t*n ≤ 5/2*z := by linarith [h.ten]
  have hp : (0:ℝ) < z := by linarith [h.ten]
  refine ⟨z,hz,(short_prefix_RS (by exact_mod_cast hp) m).trans ?_⟩
  have hx : (m:ℝ) ≤ n := by exact_mod_cast hm
  have hw : (m:ℝ)/z ≤ (5/2)/t := by
    rw [div_le_div_iff₀ hp ht]
    linarith only [mul_le_mul_of_nonneg_left hx ht.le,hsmall]
  refine (add_le_add_right hw 1).trans ?_
  field_simp
  linarith

/-- 提出小因子后的完整外标记预算，与提出多少个因子无关。 -/
theorem outer_bound (h : Ready y n) (ht : 0 < t) (hh : t ≤ 1/100)
    (hty : (y:ℝ) ≤ t*n) (hm : 9/10*(n:ℝ) ≤ m) (hm' : m ≤ n) :
    n * mean y (splitTest (outerMark n t)) m ≤ 540/t^2 := by
  obtain ⟨z,hz,hp⟩ := outer_prefix h ht hh hty hm'
  rw [mean_split,mul_sum]
  refine (sum_le_sum (fun i hi => outer_term h ht hh hty hz hm
    (Nat.le_of_lt_succ (mem_range.mp hi)))).trans ?_
  rw [← sum_mul]
  refine (mul_le_mul_of_nonneg_right hp (by positivity : 0 ≤ 168/t)).trans ?_
  field_simp
  norm_num

end

end FFSum.Pattern.Degree

end PatternOuter

section PatternNarrowModel

/-!
# 窄条带的完整比较模型上界

每层先按小因子集合分层，再对余部应用外标记预算。尺度即使低于粗糙门槛，
也不会影响结论，此时需要选出小因子的层本身就恒为零。
-/

namespace FFSum.Pattern.Degree

open Finset Polynomial

noncomputable section

variable {y n m i k : ℕ} {t : ℝ}

/-- 所选因子非空时，尺度大于粗糙度；零个因子的唯一尺度为百分之一。 -/
theorem picked_support (h : Ready y n) (ht : 0 < t) (hh : t ≤ 1/100)
    (hk : k ≤ 3) (hc : 0 < k ∨ t = 1/100) (hi : i ≤ n)
    (he : mean y (pickedWeight (normDeg n) k t) i ≠ 0) :
    (y:ℝ) ≤ t*n ∧ 9/10*(n:ℝ) ≤ ((n-i:ℕ):ℝ) := by
  obtain ⟨A,ha,hA⟩ := exists_ne_zero_of_sum_ne_zero
    (show (∑ A ∈ modelSet y i, pickedWeight (normDeg n) k t (factors A)) ≠ 0 by
      intro hx
      exact he (by rw [mean,hx,zero_div]))
  have hf : (factors A).card = k ∧ ∀ P ∈ factors A, normDeg n P < t := by
    by_contra hf
    exact hA (ite_eq_right hf)
  have hd := h.reserve.pos_n
  constructor
  · rcases hc with hp|rfl
    · obtain ⟨P,hP⟩ := card_pos.mp (hf.1.symm ▸ hp : 0 < (factors A).card)
      obtain ⟨hm,_,hr,_⟩ := mem_modelSet.mp ha
      have hq := (rough_iff hm y).mp hr P (Multiset.mem_toFinset.mp hP)
      have hu := (div_lt_iff₀ hd).mp (hf.2 P hP)
      exact le_trans (by exact_mod_cast hq.le : (y:ℝ) ≤ P.natDegree) hu.le
    · linarith [h.ten,h.span]
  · have hs : mass (normDeg n) (factors A) ≤ 3*t := by
      calc
        _ ≤ ∑ _P ∈ factors A, t := sum_le_sum fun P hP => (hf.2 P hP).le
        _ = (k:ℝ)*t := by rw [sum_const,nsmul_eq_mul,hf.1]
        _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hk) ht.le
    rw [mass_sample n ha] at hs
    rw [Nat.cast_sub hi]
    linarith only [(div_le_iff₀ hd).mp hs,mul_le_mul_of_nonneg_right hh hd.le,hd]

/-- 小因子与外标记按先后两层展开。 -/
theorem layer_split (n k : ℕ) (t : ℝ) :
    unsigned (layer (normDeg n) k t) = splitTest
      (fun S T => pickedWeight (normDeg n) k t S * splitTest (outerMark n t) T) :=
  funext (layer_eq _ _ _)

/-- 每层无需任何额外离散误差。 -/
theorem Ready.layer (h : Ready y n) (ht : 0 < t) (hh : t ≤ 1/100)
    (hk : k ≤ 3) (hc : 0 < k ∨ t = 1/100) :
    model y n (unsigned (Pattern.layer (normDeg n) k t)) ≤ layerPrice k t := by
  have hd := h.reserve.pos_n
  have hp (X : Finset Poly) : 0 ≤ pickedWeight (normDeg n) k t X :=
    pickedWeight_nonneg (fun P _ => norm_nonneg _ hd.le P) _ _
  rw [layer_split,model_mean]
  refine (mul_le_mul_of_nonneg_left
    (mean_conv y n hp (outer_nonneg n t)) hd.le).trans ?_
  have hs := mul_le_mul_of_nonneg_right (picked_pref hd ht y n k)
    (by positivity : 0 ≤ 540/t^2)
  refine le_trans ?_ (hs.trans_eq (by unfold layerPrice; ring))
  rw [conv,mul_sum,pref,sum_mul]
  refine sum_le_sum fun i hi => ?_
  have hin := Nat.le_of_lt_succ (mem_range.mp hi)
  rw [mul_left_comm]
  by_cases he : mean y (pickedWeight (normDeg n) k t) i = 0
  · rw [he,zero_mul,zero_mul]
  obtain ⟨hy,hm⟩ := picked_support h ht hh hk hc hin he
  exact mul_le_mul_of_nonneg_left (outer_bound h ht hh hy hm (Nat.sub_le _ _))
    (mean_nonneg _ hp _)

/-- 整个平滑主控量的正模型上界，对任意层数成立。 -/
theorem Ready.smooth (h : Ready y n) (N : ℕ) :
    model y n (majorSmooth (normDeg n) N) ≤ 40000000 := by
  refine model_majorSmooth _ _ _ (fun _ => 0) (fun _ => 0) ?_ ?_ (by norm_num)
  · intro k hk
    rw [add_zero]
    exact h.layer (scale_pos 0) (scale_le 0) hk.le (Or.inr (by norm_num [scale]))
  · intro i _
    rw [add_zero]
    exact h.layer (scale_pos i) (scale_le i) le_rfl (Or.inl (by decide))

/-- 窄条带双端点模型预算，正好补全最后一个正模型输入。 -/
theorem positive_strip (h : Ready y n) (h' : Ready y m) (N : ℕ) :
    productModel y n m (stripMajor (normDeg n)) (majorSmooth (normDeg m) N) ≤
      32*Grid.η^2*40000000 + (1/10000)/7 := by
  have hy : 0 ≤ model y m (majorSmooth (normDeg m) N) := by
    rw [model_apply]
    exact mul_nonneg (by positivity) (sum_nonneg fun _ _ => majorSmooth_nonneg
      (fun P _ => norm_nonneg _ h'.reserve.pos_n.le P) _)
  rw [product_apply]
  exact (mul_le_mul h.strip (h'.smooth N) hy (by positivity)).trans
    (le_add_of_nonneg_right (by norm_num))

end

end FFSum.Pattern.Degree

end PatternNarrowModel

section PatternActual

/-!
# 相邻次数的实际样本

取短端 Q，长端为 F−Q。两端都要求粗糙、无平方并且彼此互素。
归一化使用未截断的有限奇异因子 singular n F，与目标的 normalized 一致。
两端为不可约多项式时，次数不同自动给出互素性，故不会丢失任何素数解。
-/

namespace FFSum.Pattern.Degree

open Finset Polynomial
open scoped Classical

noncomputable section

variable {F Q : Poly} {y n m : ℕ}

/-- 取样的短端多项式，长端由和唯一确定。 -/
def actualSet (y n : ℕ) (F : Poly) : Finset Poly :=
  (modelSet y (n-1)).filter fun Q => F-Q ∈ modelSet y n ∧ IsCoprime (F-Q) Q

/-- 每份样本的标准权重。 -/
def unitWeight (n : ℕ) (F : Poly) : ℝ :=
  (n:ℝ) * (n-1:ℕ) / ((3:ℝ)^(n-1) * singular n F)

/-- 实测双线性型。长端始终列在第一位。 -/
def actual (y n : ℕ) (F : Poly) : Pairing Poly Poly :=
  sample (actualSet y n F) (fun _ => unitWeight n F)
    (fun Q => factors (F-Q)) factors

/-- 实际样本的逐点条件。 -/
theorem mem_actual :
    Q ∈ actualSet y n F ↔
      Q ∈ modelSet y (n-1) ∧ F-Q ∈ modelSet y n ∧ IsCoprime (F-Q) Q :=
  mem_filter

/-- 单位样本权重非负。 -/
theorem unit_nonneg (n : ℕ) (F : Poly) : 0 ≤ unitWeight n F :=
  div_nonneg (by positivity) (mul_nonneg (by positivity) (singular_pos _ _).le)

/-- 实测值是显式的单个有限和。 -/
theorem actual_apply (y n : ℕ) (F : Poly) (f g : Test Poly) :
    actual y n F f g =
      unitWeight n F * ∑ Q ∈ actualSet y n F, f (factors (F-Q)) * g (factors Q) := by
  rw [actual,sample_apply,mul_sum]

/-- 两端归一化后都支撑在有效模式上。 -/
theorem actual_supported (h : Ready y n) (h' : Ready y (n-1)) (F : Poly) :
    Supported (normDeg n) (normDeg (n-1:ℕ)) (actual y n F) :=
  sample_supported fun _ hq _ => ⟨model_good h.n_pos (mem_actual.mp hq).2.1,
    model_good h'.n_pos (mem_actual.mp hq).1⟩

/-- 正样本可同时比较两端的绝对值。 -/
theorem actual_dominates (y n : ℕ) (F : Poly) : Dominates (actual y n F) :=
  sample_dominates _ _ fun _ _ => unit_nonneg _ _

/-- 最小质量下界在短端的传递。 -/
theorem actual_guarded (h : Ready y (n-1)) (F : Poly) {t : ℝ}
    (ht : t*(n-1:ℕ) ≤ (y:ℝ)+1) :
    Guarded (normDeg (n-1:ℕ)) t (actual y n F) :=
  sample_guarded _ fun _ hq _ => model_large h.n_pos ht (mem_actual.mp hq).1

/-- 同一最小质量下界在交换端点后的传递。 -/
theorem actual_guarded_flip (h : Ready y n) (F : Poly) {t : ℝ}
    (ht : t*n ≤ (y:ℝ)+1) :
    Guarded (normDeg n) t (actual y n F).flip := by
  intro f g
  change actual y n F g f = actual y n F (retain (normDeg n) t g) f
  rw [actual_apply,actual_apply]
  exact congrArg (_ * ·) (sum_congr rfl fun _ hq => by
    rw [retain_eq (model_large h.n_pos ht (mem_actual.mp hq).2.1)])

/-- 两个不同次数的首一不可约多项式彼此互素。 -/
theorem coprime_adjacent (hn : 0 < n) (hF : monicAt n F) (hQ : monicAt (n-1) Q)
    (hj : Irreducible (F-Q)) : IsCoprime (F-Q) Q := by
  apply hj.coprime_iff_not_dvd.mpr
  intro hd
  have he := natDegree_le_of_dvd hd hQ.1.ne_zero
  rw [(other_degree hn hF hQ).2,hQ.2] at he
  omega

/-- 所有不可约解都属于实际样本。 -/
theorem solutions_sub (h : Ready y n) (h' : Ready y (n-1)) (hF : monicAt n F) :
    solutions n F ⊆ actualSet y n F := by
  intro Q hq
  obtain ⟨hm,hi,hj⟩ := mem_solutions.mp hq
  have hp := other_degree h.n_pos hF hm
  exact mem_actual.mpr ⟨prime_mem h'.lt (mem_primes.mpr ⟨hm.1,hi,hm.2⟩),
    prime_mem h.lt (mem_primes.mpr ⟨hp.1,hj,hp.2⟩),coprime_adjacent h.n_pos hF hm hj⟩

/-- 单因子对的实测值与标准化素数解数完全相等。 -/
theorem actual_single (h : Ready y n) (h' : Ready y (n-1)) (hF : monicAt n F) :
    actual y n F single single = normalized n F := by
  have he : (actualSet y n F).filter (fun Q =>
      (factors (F-Q)).card = 1 ∧ (factors Q).card = 1) = solutions n F := by
    ext Q
    rw [mem_filter]
    constructor
    · rintro ⟨hq,h₁,h₂⟩
      obtain ⟨ha,hb,_⟩ := mem_actual.mp hq
      obtain ⟨ma,da,_,ca⟩ := mem_modelSet.mp ha
      obtain ⟨mb,_,_,cb⟩ := mem_modelSet.mp hb
      exact mem_solutions.mpr ⟨⟨ma,da⟩,(factors_one ma ca).mp h₂,(factors_one mb cb).mp h₁⟩
    · intro hq
      have ht := solutions_sub h h' hF hq
      obtain ⟨ha,hb,_⟩ := mem_actual.mp ht
      obtain ⟨ma,_,_,ca⟩ := mem_modelSet.mp ha
      obtain ⟨mb,_,_,cb⟩ := mem_modelSet.mp hb
      obtain ⟨_,hi,hj⟩ := mem_solutions.mp hq
      exact ⟨ht,(factors_one mb cb).mpr hj,(factors_one ma ca).mpr hi⟩
  rw [actual_apply,normalized,primePairCount,← he]
  have hx (Q : Poly) : single (factors (F-Q)) * single (factors Q) =
      if (factors (F-Q)).card = 1 ∧ (factors Q).card = 1 then (1:ℝ) else 0 := by
    unfold single
    split_ifs <;> simp_all only [one_mul,zero_mul,mul_zero] <;> tauto
  simp only [hx,← sum_filter,sum_const,nsmul_eq_mul,mul_one,unitWeight,div_mul_eq_mul_div]

/-- 单端点比较模型的素数质量至少为 19/20。 -/
theorem Ready.single_lower (h : Ready y n) : 19/20 ≤ model y n single := by
  have hn := h.n_pos
  have hn' : 10 ≤ n := by
    have ht : 10 ≤ y := by exact_mod_cast h.ten
    exact ht.trans h.lt.le
  have hs : (40:ℝ)*3^(n/2) ≤ 3^n := by
    calc
      _ ≤ 3^4 * (3:ℝ)^(n/2) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ ≤ _ := by rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega)
  have he : (3:ℝ)^n < n * ((primes n).card:ℝ) + 2*3^(n/2) :=
    by exact_mod_cast (prime_formula n hn).2
  rw [model_single h.lt,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  linarith only [hs,he]

/-- 两端独立时的单因子质量满足 9/10 主项下界。 -/
theorem product_lower (h : Ready y n) (h' : Ready y m) :
    9/10 ≤ productModel y n m single single := by
  rw [product_apply]
  exact le_trans (by norm_num : (9:ℝ)/10 ≤ 19/20 * (19/20))
    (mul_le_mul h.single_lower h'.single_lower (by norm_num)
      ((by norm_num : (0:ℝ) ≤ 19/20).trans h.single_lower))

end

end FFSum.Pattern.Degree

end PatternActual

section PatternLowTests

/-!
# 低区的有限误差传递

以 ε 统一表示每个解析测试允许的误差。不要求在趋于零的带宽中具有一致性，
只列出证明实际使用的有限个测试。两条低区的删除阈值分别为 0.26 和 0.2795。
第二条的带符号单因子质量在 [0.2795,0.441]，因此两端都在特征三的直接带内。
-/

namespace FFSum.Pattern

noncomputable section

variable {α β : Type*}

/-- 第一低区。 -/
def first (w : α → ℝ) : Test α := Z w 0 (33/100)

/-- 第二低区。 -/
def second (w : α → ℝ) : Test α := Z w (33/100) (36/100)

/-- 第一低区的最靠近零的一段。 -/
def tiny (w : α → ℝ) : Test α := Z w 0 (1/10)

/-- 删除至 0.26 后的单因子表达式。 -/
def repl₀ (w : α → ℝ) : Test α :=
  ((2/3:ℝ) • (1 : Test α)) - ((1/3:ℝ) • sign) - ((1/3:ℝ) • N₁ w)

/-- 删除至 0.2795 后的单因子表达式。 -/
def repl₁ (w : α → ℝ) : Test α :=
  1 - N₁ w + ((1/3:ℝ) • (M w - signed (oneBand w)))

/-- 删除至 0.2795 后对近零空标记所作的替换。 -/
def replTiny (w : α → ℝ) : Test α :=
  (-(1/2):ℝ) • (-1 + (2:ℝ) • N₁ w - (M w - signed (oneBand w)))

/-- 两个低区恰好分割 L。 -/
theorem L_parts (w : α → ℝ) : L w = first w + second w :=
  Z_split w (show (0:ℝ) ≤ 33/100 by norm_num) (by norm_num)

/-- 第一低区的替换在保留的模式上精确成立。 -/
theorem repl₀_eq (w : α → ℝ) (X : Finset α) (h : Good w X) (hd : Large w (26/100) X) :
    single X = repl₀ w X := by
  rw [single_small h.2 hd]
  simp only [repl₀,Pi.sub_apply,Pi.smul_apply,Pi.one_apply,smul_eq_mul]
  ring

/-- 第二低区的替换在保留的模式上精确成立。 -/
theorem repl₁_eq (w : α → ℝ) (X : Finset α) (h : Good w X) (hd : Large w (559/2000) X) :
    single X = repl₁ w X := by
  rw [single_mid h.2 hd]
  simp only [repl₁,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,Pi.one_apply,smul_eq_mul,M,signed]
  ring

/-- 近零标记在保留的模式上可替换成相同的四个测试。 -/
theorem replTiny_eq (w : α → ℝ) (X : Finset α) (h : Good w X) (hd : Large w (559/2000) X) :
    tiny w X = replTiny w X := by
  rw [tiny,Z,markedOn_low_cross h.2 hd]
  simp only [replTiny,Pi.add_apply,Pi.sub_apply,Pi.neg_apply,Pi.smul_apply,Pi.one_apply,smul_eq_mul]
  ring

/-- 一种方向上实际用到的低区测试。最后一个测试位于 3×0.36−0.1 < 1 的直接带内。 -/
structure LowSide (w : α → ℝ) (v : β → ℝ) (Δ : Pairing α β) (ε : ℝ) : Prop where
  erase₀ : |Δ (deleted w (26/100) (single - repl₀ w)) (first v)| ≤ ε
  const₀ : |Δ 1 (first v)| ≤ ε
  sign₀ : |Δ sign (first v)| ≤ ε
  one₀ : |Δ (N₁ w) (first v)| ≤ ε
  erase₁ : |Δ (deleted w (559/2000) (single - repl₁ w)) (second v)| ≤ ε
  const₁ : |Δ 1 (second v)| ≤ ε
  one₁ : |Δ (N₁ w) (second v)| ≤ ε
  band₁ : |Δ (M w) (second v)| ≤ ε
  signed₁ : |Δ (signed (oneBand w)) (second v)| ≤ ε
  eraseTiny : |Δ (deleted w (559/2000) (tiny w - replTiny w)) (second v)| ≤ ε
  direct : |Δ (Z w (1/10) (33/100)) (second v)| ≤ ε

variable {w : α → ℝ} {v : β → ℝ} {Δ : Pairing α β} {ε : ℝ}

/-- 第一低区的单因子测试代价不超过三倍单位误差。 -/
theorem LowSide.first_bound (h : LowSide w v Δ ε) (hs : Supported w v Δ) :
    |Δ single (first v)| ≤ 3*ε := by
  rw [hs.replace (repl₀_eq w) (first v)]
  have h₀ := abs_le.mp h.const₀
  have h₁ := abs_le.mp h.sign₀
  have h₂ := abs_le.mp h.one₀
  have h₃ := abs_le.mp h.erase₀
  -- 只展开首项的替换，删除项保留原函数形式。
  have he : Δ (repl₀ w) (first v) =
      2/3*Δ 1 (first v) - 1/3*Δ sign (first v) - 1/3*Δ (N₁ w) (first v) := by
    simp only [repl₀,map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul]
  rw [he]
  apply abs_le.mpr
  constructor <;> linarith

/-- 第二低区的单因子测试代价不超过四倍单位误差。 -/
theorem LowSide.second_bound (h : LowSide w v Δ ε) (hs : Supported w v Δ) :
    |Δ single (second v)| ≤ 4*ε := by
  rw [hs.replace (repl₁_eq w) (second v)]
  have h₀ := abs_le.mp h.const₁
  have h₁ := abs_le.mp h.one₁
  have h₂ := abs_le.mp h.band₁
  have h₃ := abs_le.mp h.signed₁
  have h₄ := abs_le.mp h.erase₁
  have he : Δ (repl₁ w) (second v) =
      Δ 1 (second v) - Δ (N₁ w) (second v) +
        1/3*(Δ (M w) (second v) - Δ (signed (oneBand w)) (second v)) := by
    simp only [repl₁,map_add,map_sub,map_smul,LinearMap.add_apply,LinearMap.sub_apply,
      LinearMap.smul_apply,smul_eq_mul]
  rw [he]
  apply abs_le.mpr
  constructor <;> linarith

/-- 合并两个低区后单因子测试的预算。 -/
theorem LowSide.single_low (h : LowSide w v Δ ε) (hs : Supported w v Δ) :
    |Δ single (L v)| ≤ 7*ε := by
  rw [L_parts,map_add]
  exact (abs_add_le _ _).trans (by linarith [h.first_bound hs,h.second_bound hs])

/-- 第一与第二低区的交叉项，单独处理过小的第一标记。 -/
theorem LowSide.cross (h : LowSide w v Δ ε) (hs : Supported w v Δ) :
    |Δ (first w) (second v)| ≤ 5*ε := by
  have hf : first w = tiny w + Z w (1/10) (33/100) :=
    Z_split w (show (0:ℝ) ≤ 1/10 by norm_num) (by norm_num)
  rw [hf,map_add,LinearMap.add_apply,hs.replace (replTiny_eq w) (second v)]
  have h₀ := abs_le.mp h.const₁
  have h₁ := abs_le.mp h.one₁
  have h₂ := abs_le.mp h.band₁
  have h₃ := abs_le.mp h.signed₁
  have h₄ := abs_le.mp h.eraseTiny
  have h₅ := abs_le.mp h.direct
  have he : Δ (replTiny w) (second v) =
      -(1/2)*(-Δ 1 (second v) + 2*Δ (N₁ w) (second v) -
        (Δ (M w) (second v) - Δ (signed (oneBand w)) (second v))) := by
    simp only [replTiny,map_add,map_sub,map_smul,map_neg,LinearMap.add_apply,
      LinearMap.sub_apply,LinearMap.neg_apply,LinearMap.smul_apply,smul_eq_mul]
  rw [he]
  apply abs_le.mpr
  constructor <;> linarith

/-- 两个低区在两端全部组合后的总预算。两个同区项直接位于签名带内。 -/
theorem low_low (h : LowSide w v Δ ε) (h' : LowSide v w Δ.flip ε) (hs : Supported w v Δ)
    (h₀ : |Δ (first w) (first v)| ≤ ε) (h₁ : |Δ (second w) (second v)| ≤ ε) :
    |Δ (L w) (L v)| ≤ 12*ε := by
  have hc := h.cross hs
  have hd : |Δ (second w) (first v)| ≤ 5*ε := h'.cross hs.flip
  simp only [L_parts,map_add,LinearMap.add_apply]
  apply abs_le.mpr
  constructor <;> linarith only [abs_le.mp h₀,abs_le.mp h₁,abs_le.mp hc,abs_le.mp hd]

end

end FFSum.Pattern

end PatternLowTests

section PatternAssembly

/-!
# 模式计算的有限总装

在两个端点均支撑在有效模式时，将单因子对差值完全归约到有限个测试。
本模块只传播已有的测试误差。解析测试本身、模型主项和极限由应用处分别给出。

高区 [0.36,0.5) 的每对标记只算一次。把 [0.44,0.5) 分别在 0.45 和
0.479 切开，前者用于与 [0.36,0.44) 交叉，后者用于自身配对。
-/

namespace FFSum.Pattern

noncomputable section

variable {α β : Type*}

/-- 高区里位于 0.44 以上的部分。 -/
def upper (w : α → ℝ) : Test α := Z w (44/100) (1/2)

/-- 网格外的短接续区间。 -/
def gap (w : α → ℝ) : Test α := Z w (44/100) (45/100)

/-- 上部区间的第一段。 -/
def lowerTop (w : α → ℝ) : Test α := Z w (44/100) (479/1000)

/-- 上部区间的第二段。 -/
def higherTop (w : α → ℝ) : Test α := Z w (479/1000) (1/2)

/-- 高区的两个部分。 -/
theorem H_parts (w : α → ℝ) : H w = near w + upper w :=
  Z_split w (show (36/100:ℝ) ≤ 44/100 by norm_num) (by norm_num)

/-- 与小标记交叉时，取出网格覆盖的大标记区间。 -/
theorem upper_far (w : α → ℝ) : upper w = gap w + far w :=
  Z_split w (show (44/100:ℝ) ≤ 45/100 by norm_num) (by norm_num)

/-- 上部自身配对时，把直接带与边缘带分开。 -/
theorem upper_top (w : α → ℝ) : upper w = lowerTop w + higherTop w :=
  Z_split w (show (44/100:ℝ) ≤ 479/1000 by norm_num) (by norm_num)

/-- 高区的全部输入。中间网格之外只剩七个直接项与两个方向的窄条带。 -/
structure HighTests (w : α → ℝ) (v : β → ℝ) (Δ : Pairing α β) (ε : ℝ) : Prop where
  grid : GridSide w v Δ ε
  grid' : GridSide v w Δ.flip ε
  small : |Δ (near w) (near v)| ≤ ε
  short : |Δ (near w) (gap v)| ≤ ε
  short' : |Δ (gap w) (near v)| ≤ ε
  lower : |Δ (lowerTop w) (lowerTop v)| ≤ ε
  edge : |Δ (lowerTop w) (higherTop v)| ≤ ε
  edge' : |Δ (higherTop w) (lowerTop v)| ≤ ε
  top : |Δ (higherTop w) (higherTop v)| ≤ ε

/-- 全部解析输入。无符号项仅涉及未截断的半权测试 U 与高区的混合。 -/
structure Tests (w : α → ℝ) (v : β → ℝ) (Δ : Pairing α β) (ε : ℝ) : Prop where
  low : LowSide w v Δ ε
  low' : LowSide v w Δ.flip ε
  first_pair : |Δ (first w) (first v)| ≤ ε
  second_pair : |Δ (second w) (second v)| ≤ ε
  high : HighTests w v Δ ε
  pure : |Δ (U w) (U v)| ≤ ε
  mixed : |Δ (U w) (H v)| ≤ ε
  mixed' : |Δ (H w) (U v)| ≤ ε

variable {w : α → ℝ} {v : β → ℝ} {Δ : Pairing α β} {ε : ℝ}

/-- 上部自身配对的四项均可直接消去。 -/
theorem HighTests.upper_bound (h : HighTests w v Δ ε) :
    |Δ (upper w) (upper v)| ≤ 4*ε := by
  simp only [upper_top,map_add,LinearMap.add_apply]
  apply abs_le.mpr
  constructor <;> linarith only [abs_le.mp h.lower,abs_le.mp h.edge,abs_le.mp h.edge',abs_le.mp h.top]

/-- 高区完整预算。剩余误差为两次 353 加七次单位误差。 -/
theorem HighTests.high_bound (h : HighTests w v Δ ε) :
    |Δ (H w) (H v)| ≤ 638474/1000000 + 713*ε := by
  have hg := h.grid.far_bound
  have hg' : |Δ (near w) (far v)| ≤ 319237/1000000 + 353*ε := h.grid'.far_bound
  -- 上部与小标记交叉的两项才需要按网格分解。
  have hx : Δ (upper w) (near v) = Δ (gap w) (near v) + Δ (far w) (near v) := by
    rw [upper_far,map_add,LinearMap.add_apply]
  have hy : Δ (near w) (upper v) = Δ (near w) (gap v) + Δ (near w) (far v) := by
    rw [upper_far,map_add]
  simp only [H_parts,map_add,LinearMap.add_apply,hx,hy]
  apply abs_le.mpr
  constructor <;> linarith only [abs_le.mp hg,abs_le.mp hg',abs_le.mp h.small,
    abs_le.mp h.short,abs_le.mp h.short',abs_le.mp h.upper_bound]

/-- 用两个低区项分别对单因子配对，重叠的低区方块只需减去一次。 -/
theorem single_pair_eq (hs : Supported w v Δ) :
    Δ single single =
      Δ single (L v) + Δ (L w) single - Δ (L w) (L v) +
      Δ (U w) (U v) + Δ (U w) (H v) + Δ (H w) (U v) + Δ (H w) (H v) := by
  rw [hs (single_parts w) (single_parts v),
      hs.left (single_parts w) (L v),hs.right (L w) (single_parts v)]
  simp only [map_add,LinearMap.add_apply]
  ring

/-- 任一支撑在有效模式上的双线性型，只要各测试达到指定预算，就满足总差值界。 -/
theorem single_pair_bound (hs : Supported w v Δ) (h : Tests w v Δ ε) :
    |Δ single single| ≤ 638474/1000000 + 742*ε := by
  have hl := h.low.single_low hs
  have hr : |Δ (L w) single| ≤ 7*ε := h.low'.single_low hs.flip
  have hd := low_low h.low h.low' hs h.first_pair h.second_pair
  rw [single_pair_eq hs]
  apply abs_le.mpr
  constructor <;> linarith only [abs_le.mp hl,abs_le.mp hr,abs_le.mp hd,abs_le.mp h.pure,
    abs_le.mp h.mixed,abs_le.mp h.mixed',abs_le.mp h.high.high_bound]

/-- 用固定的宽松误差与模型下界得到正的计数下界。 -/
theorem single_pair_lower {actual model : Pairing α β}
    (hs : Supported w v (actual-model)) (h : Tests w v (actual-model) ε)
    (he : ε ≤ 1/10000) (hm : 9/10 ≤ model single single) :
    1/6 ≤ actual single single := by
  have hb := (abs_le.mp (single_pair_bound hs h)).1
  simp only [LinearMap.sub_apply] at hb
  linarith

end

end FFSum.Pattern

end PatternAssembly

section PatternRequirements

/-!
# 第十九节最终需要的差值测试

只保留实测减去独立模型的差值估计。正模型的预算、带符号模型的消去、单因子
主项、支撑与正性都已单独证明。每个方向使用同一套单端输入，中间格四项、
窄条带五项，其余为低区直接消去和七个高区边角项。所有误差阈值固定，
应用时不需对任意容差重新做组合估计。
-/

namespace FFSum.Pattern.Degree

open Finset Grid

noncomputable section

/-- 总装中统一采用的单位误差。 -/
abbrev epsilon : ℝ := 1/10000

/-- 一个保留格所需的四个差值估计。 -/
structure CellInput (w v : Poly → ℝ) (Δ : Pairing Poly Poly)
    (a b l e dx dy r : ℝ) : Prop where
  eraseY : |Δ (Z w a b) (deleted v dy (Z v l e - smoothed v l e dy r))| ≤ epsilon/6
  unsignedX : |Δ (unsigned (coeff w a b)) (smoothed v l e dy r)| ≤ epsilon/6
  eraseX : |Δ (deleted w dx (adjusted w a b)) (smoothed v l e dy r)| ≤ epsilon/6
  unsignedY : |Δ (majorX w a b dx) (majorY v l e dy r)| ≤ epsilon/6

/-- 一个方向的极窄条带所需的五个差值估计。 -/
structure StripInput (w v : Poly → ℝ) (Δ : Pairing Poly Poly) (N : ℕ) : Prop where
  dropSmall : |Δ (stripDeleted w (26/100)) (patchLow v)| ≤ epsilon/7
  edge : |Δ (strip w) (patchHigh v)| ≤ epsilon/7
  unsignedX : |Δ (stripUnsigned w) (smoothTest v - patchLow v)| ≤ epsilon/7
  dropMain : |Δ (stripDeleted w (119/1000)) (smoothTest v)| ≤ epsilon/7
  unsignedY : |Δ (stripMajor w) (majorSmooth v N)| ≤ epsilon/7

/-- 同时用于长端在前、短端在前的单向差值输入。 -/
structure SideInput (w v : Poly → ℝ) (Δ : Pairing Poly Poly) (N : ℕ) : Prop where
  low : LowSide w v Δ epsilon
  discard : ∀ i < 22, ∀ j < 16, (3*X (i+1) < 1+Y j ∨ 6 < 8*X i+5*Y j) →
    |Δ (row w i) (col v j)| ≤ epsilon
  keep : ∀ i < 22, ∀ j < 16, ¬Skip (cell i j) → Geom i j →
    CellInput w v Δ (X i) (X (i+1)) (Y j) (Y (j+1))
      (q (cell i j).dx) (q (cell i j).dy) (q (cell i j).r)
  narrow : StripInput w v Δ N
  short : |Δ (near w) (gap v)| ≤ epsilon
  edge : |Δ (lowerTop w) (higherTop v)| ≤ epsilon
  mixed : |Δ (U w) (H v)| ≤ epsilon

/-- 两个方向加上不分方向的六个对角项，构成全部外部输入。 -/
structure Inputs (w v : Poly → ℝ) (Δ : Pairing Poly Poly) (N : ℕ) : Prop where
  forward : SideInput w v Δ N
  reverse : SideInput v w Δ.flip N
  first : |Δ (Pattern.first w) (Pattern.first v)| ≤ epsilon
  second : |Δ (Pattern.second w) (Pattern.second v)| ≤ epsilon
  small : |Δ (near w) (near v)| ≤ epsilon
  lower : |Δ (lowerTop w) (lowerTop v)| ≤ epsilon
  top : |Δ (higherTop w) (higherTop v)| ≤ epsilon
  pure : |Δ (U w) (U v)| ≤ epsilon

/-- 实际双端点减去独立粗糙模型。 -/
def discrepancy (y n : ℕ) (F : Poly) : Pairing Poly Poly :=
  actual y n F - productModel y n (n-1)

variable {y n m N : ℕ} {Γ : Pairing Poly Poly}

/-- 只凭单向差值输入，补充所有模型项并完成一个方向的网格预算。 -/
theorem SideInput.grid (h : Ready y n) (h' : Ready y m)
    (hi : SideInput (normDeg n) (normDeg m) (Γ - productModel y n m) N)
    (hs : Supported (normDeg n) (normDeg m) Γ) (hp : Dominates Γ)
    (hg : Guarded (normDeg m) (scale (N+1)) Γ)
    (ht : scale (N+1) * m ≤ (y:ℝ)+1) :
    GridSide (normDeg n) (normDeg m) (Γ - productModel y n m) epsilon := by
  have hs' : Supported (normDeg n) (normDeg m) (Γ - productModel y n m) := hs.sub (product_supported y h.n_pos h'.n_pos)
  refine gridSide_of_rectangles hs' hp hi.discard ?_ ?_
  · intro i hx j hy hk g
    have hh := hi.keep i hx j hy hk g
    exact ⟨hh.eraseY,hh.unsignedX,hh.eraseX,signed_cell h h' hx hy g,
      hh.unsignedY,positive_cell h h' hx hy hk g⟩
  · have ht' : StripTests (normDeg n) (normDeg m) Γ (productModel y n m) N epsilon :=
      ⟨hi.narrow.dropSmall,hi.narrow.edge,hi.narrow.unsignedX,hi.narrow.dropMain,
        hi.narrow.unsignedY,positive_strip h h' N⟩
    exact ht'.bound hs' hp (product_dominates _ _ _) (norm_nonneg _ h'.reserve.pos_n.le)
      (hg.sub (product_guarded h'.n_pos ht))

/-- 使用交换方向后的独立模型，再送回原双线性型的翻转。 -/
theorem discrepancy_flip (y n : ℕ) (F : Poly) :
    (discrepancy y n F).flip = (actual y n F).flip - productModel y (n-1) n := by
  rw [← product_flip y n (n-1)]
  rfl

/-- 在两侧统一的最小质量下界下补全组合总装。 -/
theorem Inputs.tests {F : Poly} (h : Ready y n) (h' : Ready y (n-1))
    (hi : Inputs (normDeg n) (normDeg (n-1:ℕ)) (discrepancy y n F) N)
    (ht : scale (N+1)*n ≤ (y:ℝ)+1) :
    Tests (normDeg n) (normDeg (n-1:ℕ)) (discrepancy y n F) epsilon := by
  have ht' := (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.sub_le n 1))
    (scale_pos (N+1)).le).trans ht
  have hs : Supported (normDeg n) (normDeg (n-1:ℕ)) (actual y n F) := actual_supported h h' F
  have hp : Dominates (actual y n F) := actual_dominates y n F
  refine ⟨hi.forward.low,hi.reverse.low,hi.first,hi.second,?_,hi.pure,
    hi.forward.mixed,hi.reverse.mixed⟩
  refine ⟨SideInput.grid h h' hi.forward hs hp (actual_guarded h' F ht') ht',
    ?_,hi.small,hi.forward.short,hi.reverse.short,hi.lower,hi.forward.edge,
    hi.reverse.edge,hi.top⟩
  have hr := hi.reverse
  rw [discrepancy_flip] at hr ⊢
  exact SideInput.grid h' h hr hs.flip hp.flip (actual_guarded_flip h F ht) ht

/-- 固定目标、固定次数的有限版结论。 -/
theorem normalized_lower {F : Poly} (h : Ready y n) (h' : Ready y (n-1)) (hF : monicAt n F)
    (hi : Inputs (normDeg n) (normDeg (n-1:ℕ)) (discrepancy y n F) N)
    (ht : scale (N+1)*n ≤ (y:ℝ)+1) : 1/6 ≤ normalized n F := by
  rw [← actual_single h h' hF]
  exact single_pair_lower (Supported.sub (actual_supported h h' F) (product_supported y h.n_pos h'.n_pos))
    (hi.tests h h' ht) le_rfl (product_lower h h')

end

end FFSum.Pattern.Degree

end PatternRequirements

section PatternSignedRows

/-!
# 与下层带符号行估计的接口

这里只提出四种带符号估计。固定的几何余量为整数网格的一个单位，
统一绝对误差为百万分之一。两个方向用同一组条件，可由布尔值选择。
所有测试系数均允许依赖具体的标记次数，不要求其连续。
-/

namespace FFSum.Pattern.Degree

noncomputable section

/-- 长端在第一位时取真。 -/
def leftDegree (o : Bool) (n : ℕ) : ℕ := if o then n else n-1

/-- 另一个端点的次数。 -/
def rightDegree (o : Bool) (n : ℕ) : ℕ := if o then n-1 else n

/-- 从指定方向观察等截断的实测与比较差。 -/
def oriented (o : Bool) (A n : ℕ) (F : Poly) : Pairing Poly Poly :=
  if o then discrepancy (n/A) n F else (discrepancy (n/A) n F).flip

/-- 第一端点的质量函数。 -/
def leftMass (o : Bool) (n : ℕ) := normDeg (leftDegree o n)

/-- 第二端点的质量函数。 -/
def rightMass (o : Bool) (n : ℕ) := normDeg (rightDegree o n)

/-- 第一个可以无误差吸收的正余量，等于整数网格的一单位。 -/
def margin : ℝ := Grid.q 1

/-- 每次带符号替换的误差预算。 -/
def rowError : ℝ := epsilon/100

/-- 原始截断，折算为任一端点的质量下界。 -/
def oldCut (A n d : ℕ) : ℝ := ((n/A:ℕ)+1:ℝ)/d

/-- 近对角的宽带测试。允许零标记。 -/
def Direct (o : Bool) (A n : ℕ) (F : Poly) : Prop :=
  ∀ a b : Test Poly, ByDegree a → ByDegree b →
    (∀ S, |a S| ≤ 1) → (∀ T, |b T| ≤ 1) →
    (∀ S T, a S ≠ 0 → b T ≠ 0 →
      3 * mass (leftMass o n) S + margin ≤ 1 + mass (rightMass o n) T ∧
      3 * mass (rightMass o n) T + margin ≤ 1 + mass (leftMass o n) S) →
    |oriented o A n F (signed a) (signed b)| ≤ rowError

/-- 边缘带只使用标量系数。越过半长以后，另一端至少为 0.45。 -/
def Edge (o : Bool) (A n : ℕ) (F : Poly) : Prop :=
  ∀ f g : ℝ → ℝ, (∀ x ∈ Set.Icc (0:ℝ) 1, |f x| ≤ 2) →
    (∀ x ∈ Set.Icc (0:ℝ) 1, |g x| ≤ 2) →
    (∀ s ∈ Set.Icc (0:ℝ) 1, ∀ t ∈ Set.Icc (0:ℝ) 1,
      f s ≠ 0 → g t ≠ 0 →
      6 + margin ≤ 8*max s t + 5*min s t ∧
      max s t ≤ 501/1000 ∧ (max s t ≤ 1/2 ∨ 45/100 ≤ min s t)) →
    |oriented o A n F (signed (scalar (leftMass o n) f))
      (signed (scalar (rightMass o n) g))| ≤ rowError

/-- 第一端点有一个小因子，第二端点携带符号和带标记权重。 -/
def Erase (o : Bool) (A n : ℕ) (F : Poly) : Prop :=
  ∀ (t : ℝ) (G b : Test Poly), 0 < t → ByDegree G → ByDegree b →
    Growth 16 16 G → Growth 8 1 b →
    (∀ T, b T ≠ 0 →
      3*t + margin ≤ 1 + mass (rightMass o n) T ∧
      t + 2*mass (rightMass o n) T + margin ≤ 1) →
    |oriented o A n F (deleted (leftMass o n) t G) (signed b)| ≤ rowError

/-- 改变一侧粗糙度。两侧先用较低截断 n/A¹⁰，
再在完整的第二端点强制原截断，第一端点只保留新增的样本。 -/
def UnequalErase (o : Bool) (A n : ℕ) (F : Poly) : Prop :=
  ∀ a b : Test Poly, ByDegree a → ByDegree b →
    (∀ S, |a S| ≤ 1) → (∀ T, |b T| ≤ 1) →
    (∀ S, a S ≠ 0 → mass (leftMass o n) S ≤ 1/2) →
    (∀ T, b T ≠ 0 → mass (rightMass o n) T ≤ 45/100) →
    |oriented o (A^10) n F
      (deleted (leftMass o n) (oldCut A n (leftDegree o n)) (unsigned a))
      (retain (rightMass o n) (oldCut A n (rightDegree o n)) (signed b))| ≤ rowError

/-- 逐个方向需提供的全部带符号输入。 -/
structure SignedRows (o : Bool) (A n : ℕ) (F : Poly) : Prop where
  direct : Direct o A n F
  edge : Edge o A n F
  erase : Erase o A n F
  unequal : UnequalErase o A n F

/-- 下层带符号估计统一成立的次序，先固定足够大的 A，再取足够大的 n。 -/
def SignedAnalytic : Prop :=
  ∀ᶠ A : ℕ in Filter.atTop, ∀ᶠ n : ℕ in Filter.atTop, ∀ F : Poly,
    monicAt n F → ∀ o : Bool, SignedRows o A n F

end

end FFSum.Pattern.Degree

end PatternSignedRows
