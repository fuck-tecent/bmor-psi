import Conjectures.Goldbach.FfsumOdd.Profile
import Conjectures.Goldbach.FfsumOdd.ReservedFactors
import Conjectures.Goldbach.FfsumOdd.FieldAndSieve
import Conjectures.Goldbach.FfsumOdd.Rectangle
import Conjectures.Goldbach.FfsumOdd.WindowSupply
import Conjectures.Goldbach.FfsumOdd.RoughTools

section

/-!
Adapted for arbitrary finite fields of odd order from
Conjectures.Goldbach.FfsumMass.PatternSignedRows in CGandGameEngineLearner/goldbach-proofs,
commit 275fa8c, under the Apache License, Version 2.0.
The analytic argument follows Sihan Chen,
Critical polynomials and factorization patterns,
https://hexagonmath.org/2612.01695v1, CC BY 4.0.
-/

open OddCarrier
variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]


section PatternPickedMean

/-!
# 已经提出的小因子的平均权重

每个被提出的素因子有一次质量因子，正好抵消次数 j 的不可约多项式数上界
3ʲ/j 中的分母。因此所有小于 t 的单因子的总权不超过 t。取出 k 个因子时
按有序选择作上界，放弃 k! 的节省后仍可完成预算。
-/

namespace OddGoldbach.Pattern.Degree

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
    have hx : ((A.card:ℝ) * ((i+1:ℕ):ℝ)) ≤ (𝓺:ℝ)^(i+1) := by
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

end OddGoldbach.Pattern.Degree

end PatternPickedMean

section PatternColors

/-!
# 平方展开的标记系数

平方产生两张可相交的列表，按两张列表的并计数，每个素因子至多四种状态。
初始标记与该并集不交，因此再乘至多两种选择。八色估计有意保留冗余，
便于直接在无平方模型上作标记卷积。
-/

namespace OddGoldbach.Pattern.Degree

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

end OddGoldbach.Pattern.Degree

end PatternColors

section PatternFixed

/-!
# 固定网格的无符号模型主项

每格使用同一组整数分点。舍弃格不用模型估计，其余格的代价由各自上取整预算
控制，总预算小于一，故各格都有足够的绝对误差余量。
-/

namespace OddGoldbach.Pattern.Degree

open Finset Grid

noncomputable section

variable {y n m i j : ℕ}

/-- 便于复用已经通过整数检验的单格几何。 -/
abbrev Geom (i j : ℕ) : Prop :=
  Geometry (X i) (X (i+1)) (Y j) (Y (j+1))
    (q (cell i j).dx) (q (cell i j).dy) (q (cell i j).r)

/-- 每个网格预算非负。 -/
theorem budget_nonneg (i j : ℕ) : 0 ≤ Grid.budget (cell i j) := by
  unfold Grid.budget
  positivity

/-- 任一保留格的代价不超过一。 -/
theorem price_le_one (hi : i < 95) (hj : j < 95) (hk : ¬Skip (cell i j)) :
    price i j ≤ 1 := by
  have h₁ : price i j ≤ Grid.budget (cell i j) := by
    simpa only [price,X,Y,cell] using cost_le (p := cell i j) (valid hi hj) hk
  have h₂ := single_le_sum (f := fun j => Grid.budget (cell i j))
    (fun j _ => budget_nonneg i j) (mem_range.mpr hj)
  have h₃ := single_le_sum (f := fun i => ∑ j ∈ range 95, Grid.budget (cell i j))
    (fun i _ => sum_nonneg (fun j _ => budget_nonneg i j)) (mem_range.mpr hi)
  exact h₁.trans (h₂.trans (h₃.trans (budget_total.le.trans (by norm_num))))

/-- 第一坐标的单向非负估价。 -/
theorem Ready.row_bound (h : Ready y n) (hi : i < 95) (hj : j < 95) (g : Geom i j) :
    model y n (majorX (normDeg n) (X i) (X (i+1)) (q (cell i j).dx)) ≤
      (1+tolerance)^4 * priceX (X i) (X (i+1)) (q (cell i j).dx) := by
  obtain ⟨_,hab,_,_,_,_,_,_,_,_,_,_,_,hx,_⟩ := valid hi hj
  exact h.reserve.majorX_bound g.a_pos g.ab g.b_half.le g.dx_pos
    (h.cut (q_le hx)) (h.mesh g.b_half.le (grid_gap hab))

/-- 第二坐标的单向非负估价，平方半径符合窗口要求。 -/
theorem Ready.col_bound (h : Ready y n) (hi : i < 95) (hj : j < 95) (g : Geom i j) :
    model y n (majorY (normDeg n) (Y j) (Y (j+1)) (q (cell i j).dy) (q (cell i j).r)) ≤
      (1+tolerance)^5 * priceY (Y j) (Y (j+1)) (q (cell i j).dy) (q (cell i j).r) := by
  obtain ⟨_,_,_,_,hle,_,hy,_,_,_,hr,_⟩ := valid hi hj
  have hb := (show Y (j+1) ≤ 1/2 by linarith only [g.support,g.r_pos])
  exact h.reserve.majorY_bound g.l_pos g.le_lt hb g.dy_pos
    (h.cut (q_le hy)) (h.mesh hb (grid_gap hle)) g.r_pos
    (by linarith only [g.support,g.quarter])
    (by linarith only [g.support,g.quarter]) (h.radius (q_le hr))

/-- 代入 δ 后，任何保留格的正模型余量都小于 ε/6。 -/
theorem positive_cell (h : Ready y n) (h' : Ready y m)
    (hi : i < 95) (hj : j < 95) (hk : ¬Skip (cell i j)) (g : Geom i j) :
    productModel y n m (majorX (normDeg n) (X i) (X (i+1)) (q (cell i j).dx))
      (majorY (normDeg m) (Y j) (Y (j+1)) (q (cell i j).dy) (q (cell i j).r)) ≤
      priceX (X i) (X (i+1)) (q (cell i j).dx) *
        priceY (Y j) (Y (j+1)) (q (cell i j).dy) (q (cell i j).r) + (1/1000000)/6 := by
  have hx := h.row_bound hi hj g
  have hy := h'.col_bound hi hj g
  rw [product_apply]
  refine (mul_le_mul hx hy (model_majorY_nonneg _ _ _ _ _ _)
    ((model_majorX_nonneg _ _ _ _ _).trans hx)).trans ?_
  rw [mul_mul_mul_comm,← pow_add,price_product]
  change (1+tolerance)^(4+5) * price i j ≤ price i j + (1/1000000)/6
  unfold tolerance
  linarith only [price_le_one hi hj hk]

/-- 有符号模型中的第一坐标只需与网格分母有关的粗界。 -/
theorem Ready.row_abs (h : Ready y n) (hi : i < 95) (hj : j < 95) (g : Geom i j) :
    |model y n (active (normDeg n) (X i) (X (i+1)) (q (cell i j).dx))| ≤ (10:ℝ)^19 := by
  refine (model_abs (fun _ _ => active_abs _ _ _ _ _)).trans ((h.row_bound hi hj g).trans ?_)
  have hb : 0 < 1-X (i+1) := by linarith only [g.b_half]
  rw [priceX,Grid.density_eq g.a_pos g.dx_pos g.dx_a,Grid.density_eq hb g.dx_pos g.dx_b]
  have hx := g.dx_pos
  have hcut : q 1 ≤ q (cell i j).dx := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,h₀,_⟩ := valid hi hj
    exact q_le h₀
  have hd : (4/7)/q (cell i j).dx ≤ (2:ℝ)*10^9 := by
    refine (div_le_div_of_nonneg_left (by norm_num) (q_pos (by decide : 0 < 1)) hcut).trans ?_
    norm_num [q,D]
  have hj' : J (X i) (X (i+1)) ≤ 1 := by
    have hs := mul_le_mul (show X (i+1)-X i ≤ 1 by linarith [g.a_pos,g.b_half])
      (show 1-X i-X (i+1) ≤ 1 by linarith [g.a_pos,g.ab])
      (by linarith [g.ab,g.b_half]) zero_le_one
    unfold J
    linarith
  have hd' : 0 ≤ (4/7)/q (cell i j).dx := by positivity
  have hu := mul_le_mul (mul_le_mul hj' hd hd' zero_le_one) hd hd' (by norm_num)
  refine (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ (1+tolerance)^4)).trans ?_
  norm_num [tolerance]

end

end OddGoldbach.Pattern.Degree

end PatternFixed

section PatternSignedModel

/-!
# 带符号测试的比较模型

适用于支撑严格小于半质量且系数由八色权支配的任意合并标记。
先用未标记余因子的 Möbius 消去，再对标记求绝对值。次序相反将无法
获得总次数的倒数及额外的十次方节省。最后代入固定格的平方标记。
-/

namespace OddGoldbach.Pattern.Degree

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
      (∑ A ∈ modelSet y i, sign (factors A) * f (factors A) * avoid y j A) / (𝓺:ℝ)^i := by
  rw [paired,show ∀ x : ℝ, x / ((𝓺:ℝ)^i*(𝓺:ℝ)^j) = x / (𝓺:ℝ)^j / (𝓺:ℝ)^i by intro x; ring,sum_div]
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
  rw [signed_pair,abs_div,abs_of_pos (by positivity : (0:ℝ)<(𝓺:ℝ)^i),mean,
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
    (hi : i < 95) (hj : j < 95) (g : Geom i j) :
    |productModel y n m (active (normDeg n) (X i) (X (i+1)) (q (cell i j).dx))
      (smoothed (normDeg m) (Y j) (Y (j+1)) (q (cell i j).dy) (q (cell i j).r))| ≤
      (1/1000000)/6 := by
  rw [product_apply,abs_mul]
  exact (mul_le_mul (h.row_abs hi hj g) (h'.smoothed g.r_pos g.support)
    (abs_nonneg _) (by norm_num)).trans (by norm_num)

end

end OddGoldbach.Pattern.Degree

end PatternSignedModel

section PatternOuter

/-!
# 窄条带未标记部分

提取至多三个小素因子后，余部至少占九成。外标记只占不到 0.44，
故剩下的因子仍在长平方窗口内。外标记中每个因子至少为 t/2，贡献
至多 3/t；未标记余部的平方贡献至多 168/t。两者相乘留出整数余量。
-/

namespace OddGoldbach.Pattern.Degree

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

end OddGoldbach.Pattern.Degree

end PatternOuter

section PatternNarrowModel

/-!
# 窄条带的完整比较模型上界

每层先按小因子集合分层，再对余部应用外标记预算。尺度即使低于粗糙门槛，
也不会影响结论，此时需要选出小因子的层本身就恒为零。
-/

namespace OddGoldbach.Pattern.Degree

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

end OddGoldbach.Pattern.Degree

end PatternNarrowModel

section PatternActual

/-!
# 相邻次数的实际样本

取短端 Q，长端为 F−Q。两端都要求粗糙、无平方并且彼此互素。
归一化使用未截断的有限奇异因子 singular n F，与目标的 normalized 一致。
两端为不可约多项式时，次数不同自动给出互素性，故不会丢失任何素数解。
-/

namespace OddGoldbach.Pattern.Degree

open Finset Polynomial
open scoped Classical

noncomputable section

variable {F Q : Poly} {y n m : ℕ}

/-- 取样的短端多项式，长端由和唯一确定。 -/
def actualSet (y n : ℕ) (F : Poly) : Finset Poly :=
  (modelSet y (n-1)).filter fun Q => F-Q ∈ modelSet y n ∧ IsCoprime (F-Q) Q

/-- 每份样本的标准权重。 -/
def unitWeight (n : ℕ) (F : Poly) : ℝ :=
  (n:ℝ) * (n-1:ℕ) / ((𝓺:ℝ)^(n-1) * singular n F)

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
theorem Ready.single_lower (h : Ready y n) : 99/100 ≤ model y n single := by
  have hn := h.n_pos
  have hn' : 10 ≤ n := by
    have ht : 10 ≤ y := by exact_mod_cast h.ten
    exact ht.trans h.lt.le
  have hs : (200:ℝ)*(𝓺:ℝ)^(n/2) ≤ (𝓺:ℝ)^n := by
    calc
      _ ≤ (𝓺:ℝ)^5 * (𝓺:ℝ)^(n/2) := mul_le_mul_of_nonneg_right ((by norm_num : (200:ℝ) ≤ 3^5).trans (pow_le_pow_left₀ (by norm_num) order_ge_real 5)) (by positivity)
      _ ≤ _ := by rw [← pow_add]; exact pow_le_pow_right₀ order_gt_one_real.le (by omega)
  have he : (𝓺:ℝ)^n < n * ((primes n).card:ℝ) + 2*(𝓺:ℝ)^(n/2) :=
    by exact_mod_cast (prime_formula n hn).2
  rw [model_single h.lt,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  linarith only [hs,he]

/-- 两端独立时的单因子质量满足 98/100 主项下界。 -/
theorem product_lower (h : Ready y n) (h' : Ready y m) :
    98/100 ≤ productModel y n m single single := by
  rw [product_apply]
  exact le_trans (by norm_num : (98:ℝ)/100 ≤ 99/100 * (99/100))
    (mul_le_mul h.single_lower h'.single_lower (by norm_num)
      ((by norm_num : (0:ℝ) ≤ 99/100).trans h.single_lower))

end

end OddGoldbach.Pattern.Degree

end PatternActual

end

section

/-!
Adapted for arbitrary finite fields of odd order from
Conjectures.Goldbach.FfsumMass.PatternSignedRows in CGandGameEngineLearner/goldbach-proofs,
commit 275fa8c, under the Apache License, Version 2.0.
The analytic argument follows Sihan Chen,
Critical polynomials and factorization patterns,
https://hexagonmath.org/2612.01695v1, CC BY 4.0.
-/

open OddCarrier
variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]


section PatternAssembly

namespace OddGoldbach.Pattern
noncomputable section

variable {α β : Type*} {w : α → ℝ} {v : β → ℝ} {Δ : Pairing α β}

/-- 用两个低区项分别对单因子配对，重叠的低区方块只需减去一次。 -/
theorem single_pair_eq (hs : Supported w v Δ) :
    Δ single single =
      Δ single (L v) + Δ (L w) single - Δ (L w) (L v) +
      Δ (U w) (U v) + Δ (U w) (H v) + Δ (H w) (U v) + Δ (H w) (H v) := by
  rw [hs (single_parts w) (single_parts v),
      hs.left (single_parts w) (L v),hs.right (L w) (single_parts v)]
  simp only [map_add,LinearMap.add_apply]
  ring

end

end OddGoldbach.Pattern

end PatternAssembly

section PatternRequirements

/-!
# 第十九节最终需要的差值测试

只保留实测减去独立模型的差值估计。正模型的预算、带符号模型的消去、单因子
主项、支撑与正性都已单独证明。每个方向使用同一套单端输入，中间格四项、
窄条带五项，其余为低区直接消去和七个高区边角项。所有误差阈值固定，
应用时不需对任意容差重新做组合估计。
-/

namespace OddGoldbach.Pattern.Degree

open Finset Grid

noncomputable section

/-- 总装中统一采用的单位误差。 -/
abbrev epsilon : ℝ := 1/1000000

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

/-- 实际双端点减去独立粗糙模型。 -/
def discrepancy (y n : ℕ) (F : Poly) : Pairing Poly Poly :=
  actual y n F - productModel y n (n-1)

/-- 使用交换方向后的独立模型，再送回原双线性型的翻转。 -/
theorem discrepancy_flip (y n : ℕ) (F : Poly) :
    (discrepancy y n F).flip = (actual y n F).flip - productModel y (n-1) n := by
  rw [← product_flip y n (n-1)]
  rfl


end

end OddGoldbach.Pattern.Degree

end PatternRequirements

section PatternSignedRows

/-!
# 与下层带符号行估计的接口

这里只提出四种带符号估计。固定的几何余量为整数网格的一个单位，
统一绝对误差为百万分之一。两个方向用同一组条件，可由布尔值选择。
所有测试系数均允许依赖具体的标记次数，不要求其连续。
-/

namespace OddGoldbach.Pattern.Degree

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

/-- 远小于网格单位的正余量，用于低区例外项。 -/
def margin : ℝ := Grid.q 1 / 10^16

/-- 每次带符号替换的误差预算。 -/
def rowError : ℝ := epsilon/100

/-- 原始截断，折算为任一端点的质量下界。 -/
def oldCut (A n d : ℕ) : ℝ := ((n/A:ℕ)+1:ℝ)/d

/-- 近对角的宽带测试。允许零标记。 -/
def Direct (o : Bool) (A n : ℕ) (F : Poly) : Prop :=
  ∀ a b : Test Poly, ByDegree a → ByDegree b →
    (∀ S, |a S| ≤ 1) → (∀ T, |b T| ≤ 1) →
    (∀ S T, a S ≠ 0 → b T ≠ 0 →
      4 * mass (leftMass o n) S + margin ≤ 1 + mass (rightMass o n) T ∧
      4 * mass (rightMass o n) T + margin ≤ 1 + mass (leftMass o n) S) →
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
      4*t + margin ≤ 1 + mass (rightMass o n) T ∧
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

end OddGoldbach.Pattern.Degree

end PatternSignedRows

end

section

/-!
Adapted for arbitrary finite fields of odd order from
Conjectures.Goldbach.FfsumMass.PatternPolyTail in CGandGameEngineLearner/goldbach-proofs,
commit 275fa8c, under the Apache License, Version 2.0.
The analytic argument follows Sihan Chen,
Critical polynomials and factorization patterns,
https://hexagonmath.org/2612.01695v1, CC BY 4.0.
-/

open OddCarrier
variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]


section PatternMarks

/-!
# 合并所有次数的无平方标记

总次数恰好等于标记次数和剩余次数之和。先在完整的标记盒中计算，
再利用标记系数的支撑限制筛预算。这样处理空标记和零次余因子无需例外。
-/

namespace OddGoldbach.Pattern.Degree

open Finset Polynomial UniqueFactorizationMonoid
open scoped Classical

noncomputable section

variable {y n d j i u A C : ℕ} {F X E : Poly} {L : ℝ} {a : Test Poly}

/-- 全部次数不超过 d 的粗糙无平方标记。 -/
def marks (y d : ℕ) : Finset Poly :=
  (roughBox y d).filter fun E => (normalizedFactors E).Nodup

/-- 标记盒中的精确条件。 -/
theorem mem_marks : E ∈ marks y d ↔ E.natDegree ≤ d ∧ E ∈ modelSet y E.natDegree := by
  rw [marks,mem_filter,mem_roughBox,mem_modelSet]
  tauto

/-- 标记次数分层。 -/
theorem marks_grade (y d : ℕ) (f : Poly → ℝ) :
    ∑ E ∈ marks y d, f E = ∑ i ∈ range (d+1), ∑ E ∈ modelSet y i, f E := by
  rw [marks,sum_filter,roughBox_grade]
  simp only [modelSet,sum_filter]

/-- 保留与目标多项式互素的全部标记。 -/
def kept (y d : ℕ) (F : Poly) : Finset Poly :=
  (marks y d).filter fun E => IsCoprime F E

/-- 只对非零标记施加次数上界。 -/
def Cutoff (y u : ℕ) (a : Test Poly) : Prop :=
  ∀ E ∈ modelSet y E.natDegree, a (factors E) ≠ 0 → E.natDegree ≤ u

/-- 从按质量给出的实际限制取整到标记的次数上界。 -/
theorem cutoff_of_mass {b : ℝ} (hd : 0 < d)
    (h : ∀ S, a S ≠ 0 → mass (normDeg d) S ≤ b) (y : ℕ) :
    Cutoff y ⌊b*d⌋₊ a := by
  intro E hE hn
  have ht := h _ hn
  rw [mass_sample d hE,div_le_iff₀ (by positivity)] at ht
  exact Nat.le_floor ht

/-- 无平方多项式的标记系数在粗糙盒中满足指数上界。 -/
theorem growth_monic (hg : Growth C L a) (hl : 0 ≤ L) (hc : 1 ≤ C)
    (ha : d/(y+1) ≤ A) (hE : E ∈ modelSet y d) :
    |a (factors E)| ≤ L*(C:ℝ)^A := by
  refine (hg _).trans (mul_le_mul_of_nonneg_left ?_ hl)
  exact pow_le_pow_right₀ (by exact_mod_cast hc : (1:ℝ) ≤ C)
    ((factor_cap (mem_filter.mp hE).1).trans ha)

/-- 标记盒内的统一指数上界。 -/
theorem growth_box (hg : Growth C L a) (hl : 0 ≤ L) (hc : 1 ≤ C)
    (ha : d/(y+1) ≤ A) (hE : E ∈ marks y d) :
    |a (factors E)| ≤ L*(C:ℝ)^A := by
  have ht := mem_marks.mp hE
  exact growth_monic hg hl hc ((Nat.div_le_div_right ht.1).trans ha) ht.2

/-- 在模型样本上取所有子集等价于在完整标记盒中取因子。 -/
theorem marks_divisors (hX : X ∈ modelSet y d) (a : Test Poly) :
    unsigned a (factors X) =
      ∑ E ∈ (marks y d).filter (· ∣ X), a (factors E) := by
  refine sum_bij' (fun S _ => S.val.prod) (fun E _ => factors E) ?_ ?_ ?_ ?_ ?_
  · intro S hs
    have ht := mem_powerset.mp hs
    have he := choice_product hX ht
    have hd : S.val.prod ∣ X := ⟨_,he.symm⟩
    have hb := divisor_box (mem_filter.mp hX).1 (factor_choice_monic ht) hd
    apply mem_filter.mpr
    refine ⟨mem_filter.mpr ⟨hb,?_⟩,hd⟩
    rw [factor_choice ht]
    exact S.nodup
  · intro E h
    obtain ⟨hE,hd⟩ := mem_filter.mp h
    have hm := (mem_modelSet.mp (mem_marks.mp hE).2).1
    have hX' := (mem_modelSet.mp hX).1
    apply mem_powerset.mpr
    intro P hP
    obtain ⟨hp,hi,hpe⟩ := (mem_factors hm.ne_zero).mp hP
    exact (mem_factors hX'.ne_zero).mpr ⟨hp,hi,hpe.trans hd⟩
  · exact fun _ h => factors_choice (mem_powerset.mp h)
  · intro E h
    obtain ⟨hm,_,_,hc⟩ := mem_modelSet.mp (mem_marks.mp (mem_filter.mp h).1).2
    exact factors_prod hm hc
  · exact fun _ h => (congrArg a (factors_choice (mem_powerset.mp h))).symm

/-- 用目标代替一侧不改变端点互素性。 -/
theorem endpoint_coprime (F X : Poly) :
    IsCoprime (F-X) X ↔ IsCoprime F (F-X) := by
  constructor
  · rintro ⟨a,b,h⟩
    exact ⟨b,a-b,by linear_combination h⟩
  · rintro ⟨a,b,h⟩
    exact ⟨a+b,a,by linear_combination h⟩

/-- 在实际样本中，与目标不互素的标记不可能出现。 -/
theorem kept_divisors (hX : X ∈ modelSet y d) (hc : IsCoprime F X) (a : Test Poly) :
    unsigned a (factors X) =
      ∑ E ∈ (kept y d F).filter (· ∣ X), a (factors E) := by
  rw [marks_divisors hX,kept,filter_filter]
  refine sum_congr (filter_congr fun E _ => ?_) fun _ _ => rfl
  exact ⟨fun h => ⟨hc.of_isCoprime_of_dvd_right h,h⟩,And.right⟩

/-- 即使实际样本有重复因子，所有可用标记的总数仍至多是二的 A 次幂。 -/
theorem kept_card (hX : monicAt d X) (ha : d/(y+1) ≤ A) (F : Poly) :
    ((kept y d F).filter (· ∣ X)).card ≤ 2^A := by
  refine (rough_divisors (a := y) hX.1.ne_zero ?_).trans
    (Nat.pow_le_pow_right (by omega) (by rw [hX.2]; exact ha))
  intro E h
  obtain ⟨hE,hx⟩ := mem_filter.mp h
  obtain ⟨hm,_,hr,_⟩ := mem_modelSet.mp (mem_marks.mp (mem_filter.mp hE).1).2
  exact ⟨hm,hx,hr⟩

end

end OddGoldbach.Pattern.Degree

end PatternMarks

section PatternGrouped

/-!
# 槽位线性组合与插值权

给定次数型测试 g，构造粗糙多项式上的延拓。无平方样本上精确等于 g，
其余样本上仅需固定 A 后关于总次数的多项式界。每个有序长度的 k! 除数
在延拓及主项中完全相同，因而不会引入阶乘损失。
-/

namespace OddGoldbach.Pattern.Degree

open Finset Polynomial UniqueFactorizationMonoid
open scoped Classical

noncomputable section

/-- 每种长度允许一张任意实值次数列表。 -/
abbrev Column := ∀ k : ℕ, (Fin k → ℕ) → ℝ

/-- 按长度、次数列并除以长度阶乘求和。 -/
def group (y j A : ℕ) (f : Column) : ℝ :=
  ∑ k ∈ range (A+1), (∑ D ∈ lists y j k, f k D) / (k.factorial:ℝ)

variable {A y j k C : ℕ} {f g : Column} {D : Fin k → ℕ} {L : ℝ}

/-- 逐列相等得到合并后相等。 -/
theorem group_congr (h : ∀ k ≤ A, ∀ D ∈ lists y j k, f k D = g k D) :
    group y j A f = group y j A g :=
  sum_congr rfl fun k hk =>
    congrArg (· / (k.factorial:ℝ)) (sum_congr rfl (h k (Nat.le_of_lt_succ (mem_range.mp hk))))

/-- 正权重合并保序。 -/
theorem group_le (h : ∀ k ≤ A, ∀ D ∈ lists y j k, f k D ≤ g k D) :
    group y j A f ≤ group y j A g :=
  sum_le_sum fun _ hk =>
    div_le_div_of_nonneg_right (sum_le_sum (h _ (Nat.le_of_lt_succ (mem_range.mp hk)))) (by positivity)

/-- 合并后取绝对值可以逐列控制。 -/
theorem group_abs (f : Column) (y j A : ℕ) :
    |group y j A f| ≤ group y j A (fun k D => |f k D|) := by
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => ?_)
  rw [abs_div,abs_of_pos (by positivity : (0:ℝ)<k.factorial)]
  exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) (by positivity)

/-- 合并保持加法。 -/
theorem group_add (f g : Column) (y j A : ℕ) :
    group y j A (fun k D => f k D + g k D) = group y j A f + group y j A g := by
  simp only [group,sum_add_distrib,add_div]

/-- 合并保持减法。 -/
theorem group_sub (f g : Column) (y j A : ℕ) :
    group y j A (fun k D => f k D - g k D) = group y j A f - group y j A g := by
  simp only [group,sum_sub_distrib,sub_div]

/-- 常数权重可以移出合并。 -/
theorem group_mul (c : ℝ) (f : Column) (y j A : ℕ) :
    group y j A (fun k D => c * f k D) = c * group y j A f := by
  simp only [group,← mul_sum,mul_div_assoc]

/-- 所有次数列及长度的总个数上界。 -/
theorem group_uniform (hL : 0 ≤ L) (h : ∀ k ≤ A, ∀ D ∈ lists y j k, f k D ≤ L) :
    group y j A f ≤ ((A:ℝ)+1) * ((j:ℝ)+1)^A * L := by
  have hp (k : ℕ) (hk : k ∈ range (A+1)) :
      (∑ D ∈ lists y j k, f k D)/(k.factorial:ℝ) ≤ ((j:ℝ)+1)^A * L := by
    have ha := Nat.le_of_lt_succ (mem_range.mp hk)
    have ht : ((lists y j k).card:ℝ) ≤ ((j:ℝ)+1)^A :=
      by exact_mod_cast (lists_card y j k).trans (Nat.pow_le_pow_right (by omega) ha)
    refine (div_le_div_of_nonneg_right (sum_le_sum (h k ha)) (by positivity)).trans ?_
    rw [sum_const,nsmul_eq_mul]
    exact (div_le_self (by positivity)
      (by exact_mod_cast Nat.factorial_pos k : 1 ≤ (k.factorial:ℝ))).trans
      (mul_le_mul_of_nonneg_right ht hL)
  refine (sum_le_sum hp).trans_eq ?_
  rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_succ,mul_assoc]

/-- 每列在固定乘积上的槽位数。 -/
def fiber (D : Fin k → ℕ) (Y : Poly) : ℕ :=
  ((slots D).filter (fun x => slotProduct x = Y)).card

/-- 用有序次数列给粗糙样本定义的延拓权。 -/
def packed (y j A : ℕ) (g : Test Poly) (Y : Poly) : ℝ :=
  group y j A (fun _ D => profile g D * (fiber D Y:ℝ))

/-- 延拓权的全部求和公式。 -/
theorem packed_sum (y j A : ℕ) (g : Test Poly) (w : Poly → ℝ) :
    (∑ Y ∈ (monics j).filter (rough y), packed y j A g Y * w Y) =
    group y j A (fun _ D => profile g D * ∑ x ∈ slots D, w (slotProduct x)) := by
  unfold packed group
  simp only [sum_mul,div_mul_eq_mul_div]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [← sum_div]
  congr 1
  rw [sum_comm]
  refine sum_congr rfl fun D hd => ?_
  have hm (x : Fin k → Poly) (hx : x ∈ slots D) := slot_sample hd hx
  rw [← sum_fiberwise_of_maps_to (g := slotProduct) hm,mul_sum]
  refine sum_congr rfl fun Y _ => ?_
  rw [sum_congr rfl (g := fun _ => w Y) (fun _ h => congrArg w (mem_filter.mp h).2),
    sum_const,nsmul_eq_mul,fiber,mul_assoc]

/-- 延拓在无平方样本上精确地恢复原始次数型测试。 -/
theorem packed_model {g : Test Poly} (hg : ByDegree g) (ha : j/(y+1) ≤ A)
    {Y : Poly} (hY : Y ∈ modelSet y j) : packed y j A g Y = g (factors Y) := by
  let w (P : Poly) := if Y = P then (1:ℝ) else 0
  have hp : Y ∈ (monics j).filter (rough y) := (mem_filter.mp hY).1
  have hs (P : Poly) (he : w P ≠ 0) : P = Y := by
    exact (Classical.byContradiction fun h => he (ite_eq_right (Ne.symm h)))
  calc
    _ = ∑ P ∈ (monics j).filter (rough y), packed y j A g P * w P := by
      simp [w,hp]
    _ = _ := by
      rw [packed_sum]
      have he : (∑ P ∈ modelSet y j, g (factors P) * w P) = g (factors Y) := by simp [w,hY]
      rw [← he,← ordered_total ha]
      refine sum_congr rfl fun k _ => ?_
      rw [sum_ordered]
      congr 1
      refine sum_congr rfl fun D hd => ?_
      dsimp only
      rw [mul_sum,sum_filter]
      refine sum_congr rfl fun x hx => ?_
      by_cases h : w (slotProduct x) = 0
      · simp [h]
      have hp' : slotProduct x ∈ modelSet y j := (hs _ h).symm ▸ hY
      have hi := injective_of_model hx hp'
      have ho : x ∈ ordered y j k :=
        mem_filter.mpr ⟨mem_biUnion.mpr ⟨D,hd,hx⟩,hi⟩
      rw [ite_eq_left hi,profile_eq hg hx hi,(ordered_info ho).2.1]

/-- 每个槽位均在该乘积的素因子支撑中。 -/
theorem fiber_bound {Y : Poly} (hy : Y ∈ (monics j).filter (rough y)) (D : Fin k → ℕ) :
    fiber D Y ≤ (j+1)^k := by
  have hs : (slots D).filter (fun x => slotProduct x = Y) ⊆
      Fintype.piFinset (fun _ : Fin k => factors Y) := by
    intro x hx
    obtain ⟨hx,he⟩ := mem_filter.mp hx
    apply Fintype.mem_piFinset.mpr
    intro i
    rw [← he,factors,slot_normalized hx]
    exact Multiset.mem_toFinset.mpr (Multiset.mem_map.mpr ⟨i,by simp,rfl⟩)
  refine (card_le_card hs).trans ?_
  rw [Fintype.card_piFinset,prod_const,card_univ,Fintype.card_fin]
  exact Nat.pow_le_pow_left ((factor_cap hy).trans
    ((Nat.div_le_self _ _).trans (Nat.le_succ _))) _

/-- 延拓权在包含重复因子的整个支撑上只需粗略的多项式上界。 -/
theorem packed_bound {g : Test Poly} (hg : Growth C L g) (hl : 0 ≤ L) (hc : 1 ≤ C)
    {Y : Poly} (hY : Y ∈ (monics j).filter (rough y)) (A : ℕ) :
    |packed y j A g Y| ≤ ((A:ℝ)+1)*((j:ℝ)+1)^A * (L*(C:ℝ)^A*((j:ℝ)+1)^A) := by
  refine (group_abs _ y j A).trans (group_uniform (by positivity) ?_)
  intro k hk D _
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (fiber D Y))]
  have he := (profile_bound hg hl D).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by exact_mod_cast hc : (1:ℝ) ≤ C) hk) hl)
  have hx := (fiber_bound hY D).trans (Nat.pow_le_pow_right (by omega) hk)
  exact mul_le_mul he (by exact_mod_cast hx) (by positivity) (by positivity)

end

end OddGoldbach.Pattern.Degree

end PatternGrouped

section PatternAdjacent

/-!
# 长短端的统一槽位约束

把任意一侧当成带标记的端点 X，另一侧 Y 由完整素因子组给出。
若 Y 较长，两个首项自动相消，只需限制 Y 的次首项系数；
若 Y 较短，X 自动具有指定的首项与次数。
-/

namespace OddGoldbach.Pattern.Degree

open Finset Polynomial
open scoped Classical

noncomputable section

/-- 总次数 n，带标记端次数 d，完整槽位端次数 j，额外首位数 l。 -/
def Adjacent (n d j l : ℕ) : Prop :=
  (d = n ∧ j = n-1 ∧ l = 0) ∨ (d = n-1 ∧ j = n ∧ l = 1)

variable {F X Y E : Poly} {n d j l k y : ℕ}

/-- 相同首项次数的两个多项式相减时，次首项给出唯一的额外条件。 -/
theorem next_iff (hn : 0 < n) (hf : monicAt n F) (hy : monicAt n Y) :
    monicAt (n-1) (F-Y) ↔ Y.nextCoeff = F.nextCoeff - 1 := by
  have hd := IsMonicOfDegree.natDegree_sub_lt hn.ne'
    (show IsMonicOfDegree F n from ⟨hf.2,hf.1⟩)
    (show IsMonicOfDegree Y n from ⟨hy.2,hy.1⟩)
  have he : monicAt (n-1) (F-Y) ↔ IsMonicOfDegree (F-Y) (n-1) :=
    ⟨fun h => ⟨h.2,h.1⟩,fun h => ⟨h.2,h.1⟩⟩
  rw [he,isMonicOfDegree_iff,and_iff_right (by omega),coeff_sub,
    nextCoeff_of_natDegree_pos (show 0 < Y.natDegree by rw [hy.2]; exact hn),
    nextCoeff_of_natDegree_pos (show 0 < F.natDegree by rw [hf.2]; exact hn),hy.2,hf.2]
  constructor <;> intro h <;> linear_combination -h

/-- 统一说法，直接用于指定槽位的筛法。 -/
theorem Adjacent.monic_iff (h : Adjacent n d j l) (hn : 0 < n) (hf : monicAt n F)
    (hy : monicAt j Y) : monicAt d (F-Y) ↔ l = 0 ∨ Y.nextCoeff = F.nextCoeff - 1 := by
  rcases h with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · exact iff_of_true (other_degree hn hf hy) (Or.inl rfl)
  · simpa only [one_ne_zero,false_or] using next_iff hn hf hy

/-- 两个次数在 n−1 至 n 之间。 -/
theorem Adjacent.range (h : Adjacent n d j l) :
    n-1 ≤ d ∧ d ≤ n ∧ n-1 ≤ j ∧ j ≤ n ∧ l ≤ 1 := by
  unfold Adjacent at h
  omega

/-- 筛法使用的额外因子 3ˡ 恰好抵消两种方向的分母差异。 -/
theorem Adjacent.shift (h : Adjacent n d j l) (hn : 0 < n) :
    n-1+l = j := by unfold Adjacent at h; omega

/-- 归一化的次数乘积不依赖标记的是哪一端。 -/
theorem Adjacent.total (h : Adjacent n d j l) : (n:ℝ) * (n-1:ℕ) = d * (j:ℝ) := by
  rcases h with ⟨rfl,rfl,_⟩|⟨rfl,rfl,_⟩
  · rfl
  · exact mul_comm _ _

/-- 以完整端多项式为下标的实际支撑。 -/
def sampleSet (y d j : ℕ) (F : Poly) : Finset Poly :=
  (modelSet y j).filter fun Y => F-Y ∈ modelSet y d ∧ IsCoprime (F-Y) Y

/-- 以完整端多项式为下标的实际加权和。 -/
def sampleValue (y n d j : ℕ) (F : Poly) (f g : Test Poly) : ℝ :=
  unitWeight n F * ∑ Y ∈ sampleSet y d j F, f (factors (F-Y)) * g (factors Y)

/-- 长端标记时，与原定义相同。 -/
theorem sample_long (y n : ℕ) (F : Poly) (f g : Test Poly) :
    sampleValue y n n (n-1) F f g = actual y n F f g := (actual_apply _ _ _ _ _).symm

/-- 短端标记时，用减法对合换元。 -/
theorem sample_short (y n : ℕ) (F : Poly) (f g : Test Poly) :
    sampleValue y n (n-1) n F f g = actual y n F g f := by
  rw [sampleValue,actual_apply]
  refine congrArg (_ * ·) (sum_bij' (fun Y _ => F-Y) (fun Q _ => F-Q) ?_ ?_
    (fun _ _ => sub_sub_cancel _ _) (fun _ _ => sub_sub_cancel _ _) ?_)
  · intro Y hY
    obtain ⟨hy,hq,hc⟩ := mem_filter.mp hY
    rw [mem_actual,sub_sub_cancel]
    exact ⟨hq,hy,hc.symm⟩
  · intro Q hQ
    obtain ⟨hq,hy,hc⟩ := mem_actual.mp hQ
    rw [sampleSet,mem_filter,sub_sub_cancel]
    exact ⟨hy,hq,hc.symm⟩
  · intro Y _
    rw [sub_sub_cancel,mul_comm]

/-- 指定带标记端的粗糙同余条件，暂不排除重因子与公共因子。 -/
def rowEvent (y d : ℕ) (F E Y : Poly) : Prop :=
  monicAt d (F-Y) ∧ rough y (F-Y) ∧ E ∣ F-Y

/-- 实际同余条件与已有分块槽位筛法完全一致。 -/
theorem Adjacent.sifted (h : Adjacent n d j l) (hn : 0 < n) (hf : monicAt n F)
    {D : Fin k → ℕ} (hd : (∑ i, D i) = j) (y : ℕ) (E : Poly) :
    (slots D).filter (fun x => rowEvent y d F E (slotProduct x)) =
      siftedSlots D E F l (F.nextCoeff-1) y := by
  rw [siftedSlots,specified,filter_filter]
  refine filter_congr fun x hx => ?_
  have ht := slot_degree hx
  rw [hd] at ht
  rw [rowEvent,h.monic_iff hn hf ht]
  tauto

end

end OddGoldbach.Pattern.Degree

end PatternAdjacent

section PatternSlotTransfer

/-!
# 指定标记的无符号比较

标记 E 固定后，在互素类全体和局部同余类上分别用次数列延拓权。
主项里的相对误差只对延拓权的绝对值版本计费。非主特征项保留
平方根因子，允许多项式损失。
-/

namespace OddGoldbach.Pattern.Degree

open Finset Polynomial
open scoped Classical

noncomputable section

variable {y n d j l A C k e : ℕ} {F E : Poly} {L : ℝ} {g : Test Poly}

/-- 主特征的系数。 -/
def mainCoeff (y l : ℕ) (F E : Poly) : ℝ :=
  singular y F * euler y / ((phi E:ℝ)*(𝓺:ℝ)^l)

/-- 带标记的粗糙端点对，按完整端点延拓权求和。 -/
def sift (y d j A : ℕ) (F E : Poly) (g : Test Poly) : ℝ :=
  ∑ Y ∈ (rawSet y j).filter (rowEvent y d F E), packed y j A g Y

/-- 完整端点与标记互素时的参考和。 -/
def units (y j A : ℕ) (E : Poly) (g : Test Poly) : ℝ :=
  ∑ Y ∈ (rawSet y j).filter (fun Y => IsCoprime E Y), packed y j A g Y

/-- 将粗糙端点的任意筛选重新写为有序槽位积分。 -/
theorem packed_count (y j A : ℕ) (g : Test Poly) (p : Poly → Prop) :
    (∑ Y ∈ (rawSet y j).filter p, packed y j A g Y) =
      group y j A (fun _ D => profile g D *
        (((slots D).filter fun x => p (slotProduct x)).card:ℝ)) := by
  have h := packed_sum y j A g (fun Y => if p Y then 1 else 0)
  simpa only [mul_ite,mul_one,mul_zero,← sum_filter,sum_const,nsmul_eq_mul,rawSet] using h

/-- 把参考和写成单位槽位积分。 -/
theorem units_eq (y j A : ℕ) (E : Poly) (g : Test Poly) :
    units y j A E g =
      group y j A (fun _ D => profile g D * ((unitSlots D E).card:ℝ)) := by
  rw [units,packed_count]
  refine group_congr fun _ _ D _ => ?_
  rw [unitSlots,filter_congr (fun x (_ : x ∈ slots D) =>
    (isCoprime_comm : IsCoprime E (slotProduct x) ↔ _))]

/-- 以带局部约束的槽位积分表示筛选和。 -/
theorem sift_eq (h : Adjacent n d j l) (hn : 0 < n) (hf : monicAt n F)
    (y A : ℕ) (E : Poly) (g : Test Poly) :
    sift y d j A F E g = group y j A (fun _ D => profile g D *
      ((siftedSlots D E F l (F.nextCoeff-1) y).card:ℝ)) := by
  rw [sift,packed_count]
  refine group_congr fun _ _ D hd => ?_
  rw [h.sifted hn hf (mem_lists.mp hd).2]

/-- 非主项中允许损失的固定次数多项式。 -/
def slotLoss (A C n : ℕ) (L : ℝ) : ℝ :=
  ((A:ℝ)+1)*((n:ℝ)+1)^A * (L*(C:ℝ)^A * ((1+((n:ℝ)+2)*2) * (3*n+10)^A))

/-- 单个槽位列的筛法估计，主项相对误差留在列内。 -/
theorem column_transfer (h : Adjacent n d j l)
    (hy : 1 ≤ y) (hm : E.Monic) (he : rough y E) (hc : IsCoprime F E)
    (g : Test Poly) {t : ℕ} {D : Fin t → ℕ} (hd : D ∈ lists y j t) (k : ℕ) :
    |profile g D * ((siftedSlots D E F l (F.nextCoeff-1) y).card:ℝ) -
      mainCoeff y l F E * (profile g D * (unitSlots D E).card)| ≤
    (mainCoeff y l F E * sieveRate k) *
      (profile (fun S => |g S|) D * (unitSlots D E).card) +
      |profile g D| * ((1+((y:ℝ)+2)*2) * (𝓺:ℝ)^(budget y k+1) * uniformSlotError D E l y k) := by
  have ht := sifted_slots_bound hm hc hy he h.range.2.2.2.2
    (F.nextCoeff-1) D (mem_lists.mp hd).1 k
  rw [mul_left_comm (mainCoeff y l F E),← mul_sub,abs_mul,← profile_abs]
  unfold mainCoeff slotMain sieveRate at *
  rw [sieveError] at ht
  convert mul_le_mul_of_nonneg_left ht (abs_nonneg (profile g D)) using 1 <;>
    congr 2 <;> ring

/-- 统一压低单列特征误差时，允许长度等于 A。 -/
theorem column_loss (h : Adjacent n d j l) (hn : y ≤ n)
    (he : E.natDegree ≤ n) (hb : budget y k ≤ n)
    (hg : Growth C L g) (hl : 0 ≤ L) (hc : 1 ≤ C)
    {t : ℕ} (ht : t ≤ A) {D : Fin t → ℕ} (hd : D ∈ lists y j t) :
    |profile g D| * ((1+((y:ℝ)+2)*2) * (𝓺:ℝ)^(budget y k+1) * uniformSlotError D E l y k) ≤
      L*(C:ℝ)^A * ((1+((n:ℝ)+2)*2) * (3*n+10)^A) *
        ((𝓺:ℝ)^(budget y k+1) * Real.sqrt ((𝓺:ℝ)^j)) := by
  have hp := (profile_bound hg hl D).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by exact_mod_cast hc : (1:ℝ) ≤ C) ht) hl)
  have hx : (E.natDegree:ℝ)+budget y k+l+2 ≤ 3*n+10 := by
    exact_mod_cast (show E.natDegree + budget y k + l + 2 ≤ 3*n+10 from
      by have := h.range; omega)
  rw [uniformSlotError,Fintype.card_fin,(mem_lists.mp hd).2]
  calc
    _ ≤ L*(C:ℝ)^A * ((1+((n:ℝ)+2)*2) * (𝓺:ℝ)^(budget y k+1) *
        ((3*(n:ℝ)+10)^A * Real.sqrt ((𝓺:ℝ)^j))) := by
      have ht' := (pow_le_pow_left₀ (by positivity) hx t).trans
        (pow_le_pow_right₀ (by linarith) ht)
      gcongr
    _ = _ := by ring

/-- 合并所有次数列后的筛法估计。相对误差与绝对误差分别入账。 -/
theorem grouped_transfer (h : Adjacent n d j l) (hf : monicAt n F)
    (hy : 1 ≤ y) (hn : y ≤ n) (hm : E.Monic) (he : rough y E) (hc : IsCoprime F E)
    (hz : E.natDegree ≤ n) (hb : budget y k ≤ n)
    (hg : Growth C L g) (hl : 0 ≤ L) (hC : 1 ≤ C) (A : ℕ) :
    |sift y d j A F E g - mainCoeff y l F E * units y j A E g| ≤
      (mainCoeff y l F E * sieveRate k) * units y j A E (fun S => |g S|) +
      slotLoss A C n L * ((𝓺:ℝ)^(budget y k+1) * Real.sqrt ((𝓺:ℝ)^j)) := by
  rw [sift_eq h (hy.trans hn) hf,units_eq,units_eq,← group_mul,← group_sub,← group_mul]
  let err : Column := fun _ D => |profile g D| *
    ((1+((y:ℝ)+2)*2) * (𝓺:ℝ)^(budget y k+1) * uniformSlotError D E l y k)
  refine (group_abs _ y j A).trans (le_trans ?_ (add_le_add_right
    (show group y j A err ≤ slotLoss A C n L * ((𝓺:ℝ)^(budget y k+1) * Real.sqrt ((𝓺:ℝ)^j))
      from ?_) _))
  · rw [← group_add]
    exact group_le fun _ _ _ hd => column_transfer h hy hm he hc g hd k
  · refine (group_uniform (by positivity) (fun _ ht _ hd =>
      column_loss h hn hz hb hg hl hC ht hd)).trans ?_
    rw [slotLoss,mul_assoc (((A:ℝ)+1)*((n:ℝ)+1)^A)]
    have hj := h.range.2.2.2.1
    gcongr

end

end OddGoldbach.Pattern.Degree

end PatternSlotTransfer

section PatternUnits

/-!
# 单位槽位和与完整独立样本

在所有粗糙多项式上计算延拓权。去掉非互素多项式或去掉含平方因子的多项式，
都只损失一个大素点代价，余下是固定 A 后对次数的多项式。
-/

namespace OddGoldbach.Pattern.Degree

open Finset Polynomial
open scoped Classical

noncomputable section

variable {y n j A C e : ℕ} {E : Poly} {L : ℝ} {g : Test Poly}

/-- 延拓权的统一多项式界。 -/
def packLoss (A C n : ℕ) (L : ℝ) : ℝ :=
  ((A:ℝ)+1)*((n:ℝ)+1)^A * (L*(C:ℝ)^A*((n:ℝ)+1)^A)

/-- 去掉非单位项或非无平方项的标准化损失。 -/
def dropLoss (A C n : ℕ) (L : ℝ) : ℝ :=
  n*(2*(n:ℝ)+1)*packLoss A C n L

/-- 非负增长参数给出非负的损失。 -/
theorem packLoss_nonneg (A C n : ℕ) (hl : 0 ≤ L) : 0 ≤ packLoss A C n L := by
  unfold packLoss
  positivity

/-- 去掉非单位项或非无平方项的标准化损失非负。 -/
theorem dropLoss_nonneg (A C n : ℕ) (hl : 0 ≤ L) : 0 ≤ dropLoss A C n L := by
  unfold dropLoss
  exact mul_nonneg (by positivity) (packLoss_nonneg _ _ _ hl)

/-- 延拓权在任意较低次数的统一界。 -/
theorem packed_le (hg : Growth C L g) (hl : 0 ≤ L) (hc : 1 ≤ C)
    (hj : j ≤ n) (A : ℕ) {Y : Poly} (hY : Y ∈ rawSet y j) :
    |packed y j A g Y| ≤ packLoss A C n L := by
  refine (packed_bound hg hl hc hY A).trans ?_
  unfold packLoss
  gcongr

/-- 有限和去掉任意一部分，损失不超过删去的项数乘以统一界。 -/
theorem dropped {α : Type*} [DecidableEq α] {S T : Finset α} (hs : S ⊆ T)
    {f : α → ℝ} {B : ℝ} (hf : ∀ x ∈ T, |f x| ≤ B) :
    |(∑ x ∈ T, f x) - ∑ x ∈ S, f x| ≤ ((T \ S).card:ℝ) * B := by
  rw [← sum_sdiff_eq_sub hs]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun _ => B)
    (fun _ hx => hf _ (mem_sdiff.mp hx).1)).trans_eq ?_)
  rw [sum_const,nsmul_eq_mul]

/-- 延拓权恢复独立模型的总和。 -/
theorem model_packed (hg : ByDegree g) (ha : j/(y+1) ≤ A) :
    model y j g = (j:ℝ)/(𝓺:ℝ)^j * ∑ Y ∈ modelSet y j, packed y j A g Y := by
  rw [model_apply]
  congr 1
  exact sum_congr rfl fun _ h => (packed_model hg ha h).symm

/-- 粗糙集合中互素条件的补。 -/
theorem not_unit (E : Poly) (T : Finset Poly) :
    T \ T.filter (fun Y => IsCoprime E Y) = T.filter (fun Y => ¬IsCoprime E Y) := by
  ext Y
  simp only [mem_sdiff,mem_filter]
  tauto

/-- 标准化的单位槽位和等于完整模型，容许两种异常集合的误差。 -/
theorem units_model (hg : Growth C L g) (hdeg : ByDegree g)
    (hl : 0 ≤ L) (hc : 1 ≤ C) (hj : j ≤ n) (ha : j/(y+1) ≤ A)
    (hE : monicAt e E) (he : e ≤ n) :
    |(j:ℝ)/(𝓺:ℝ)^j * units y j A E g - model y j g| ≤ dropLoss A C n L * tail y := by
  have hp := packLoss_nonneg A C n hl
  have ht := (tail_pos y).le
  have hP (Y : Poly) (hY : Y ∈ rawSet y j) := packed_le hg hl hc hj A hY
  have hu := dropped (filter_subset (fun Y => IsCoprime E Y) (rawSet y j)) hP
  rw [not_unit,abs_sub_comm] at hu
  have hm := dropped (show modelSet y j ⊆ rawSet y j from filter_subset _ _) hP
  rw [model_packed hdeg ha,← mul_sub,abs_mul,abs_of_nonneg
    (by positivity : (0:ℝ) ≤ j/(𝓺:ℝ)^j)]
  unfold units
  have h₁ := hu.trans (mul_le_mul_of_nonneg_right (shared_bound hE (Subset.refl _)) hp)
  have h₂ := hm.trans (mul_le_mul_of_nonneg_right (repeats_bound y j) hp)
  refine (mul_le_mul_of_nonneg_left ((abs_sub_le _ _ _).trans
    (add_le_add h₁ h₂)) (by positivity : (0:ℝ) ≤ j/(𝓺:ℝ)^j)).trans ?_
  calc
    _ = (j:ℝ)*(e+j+1)*packLoss A C n L*tail y := by field_simp; ring
    _ ≤ (n:ℝ)*(n+n+1)*packLoss A C n L*tail y := by gcongr
    _ = _ := by unfold dropLoss; ring

/-- 绝对值版本仍是次数型测试。 -/
theorem ByDegree.abs (h : ByDegree g) : ByDegree (fun S => |g S|) :=
  fun k x z hx S => congrArg (fun v : ℝ => |v|) (h k x z hx S)

/-- 绝对值版本仍满足原来的增长界。 -/
theorem Growth.abs (h : Growth C L g) : Growth C L (fun S => |g S|) :=
  fun S => by rw [abs_abs]; exact h S

end

end OddGoldbach.Pattern.Degree

end PatternUnits

section PatternWeights

/-!
# 标准样本权重的平方根节省

任意方向上，实际权重至多为十二倍的两个次数之积除以完整端点的样本总数。
若标记次数、筛预算及一份粗糙截断均可放入完整端点的前半段，
平方根误差在标准化后就至少节省一个大素因子。
-/

namespace OddGoldbach.Pattern.Degree

open Finset Polynomial
open scoped Classical

noncomputable section

variable {n d j l e y k : ℕ}

/-- 标准化样本权重的统一上界。 -/
theorem Adjacent.weight (h : Adjacent n d j l) (F : Poly) :
    unitWeight n F ≤ (4*(𝓺:ℝ))*(n:ℝ)^2/(𝓺:ℝ)^j := by
  have hh : (𝓺:ℝ)^j ≤ (𝓺:ℝ)^((n-1)+1) := pow_le_pow_right₀ order_gt_one_real.le
    (by have := h.range; omega)
  have hp := singular_pos n F
  rw [pow_succ] at hh
  rw [unitWeight,div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ (n:ℝ)*n*((𝓺:ℝ)^(n-1)*(𝓺:ℝ)) := by
      gcongr
      exact Nat.sub_le _ _
    _ = (4*(𝓺:ℝ))*(n:ℝ)^2*((𝓺:ℝ)^(n-1)*(1/4)) := by ring
    _ ≤ _ := by gcongr; exact singular_lower _ _

/-- 相邻端点中任意一端至多比完整端点多一位。 -/
theorem Adjacent.scale (h : Adjacent n d j l) :
    (𝓺:ℝ)^d ≤ (𝓺:ℝ) * (𝓺:ℝ)^j := by
  rw [← pow_succ']
  exact pow_le_pow_right₀ order_gt_one_real.le (by have := h.range; omega)

/-- 半长度条件保留一份大素点代价。 -/
theorem root_saving (h : 2*(e+k+1+y) ≤ j) :
    (𝓺:ℝ)^(k+1) * Real.sqrt ((𝓺:ℝ)^j) / (𝓺:ℝ)^j ≤ tail e * tail y := by
  have hx : (𝓺:ℝ)^e * (𝓺:ℝ)^(k+1) * (𝓺:ℝ)^y ≤ Real.sqrt ((𝓺:ℝ)^j) := by
    rw [← pow_add,← pow_add,Real.le_sqrt (by positivity) (by positivity),← pow_mul]
    exact pow_le_pow_right₀ order_gt_one_real.le (by omega)
  have hm := mul_le_mul_of_nonneg_right hx (Real.sqrt_nonneg ((𝓺:ℝ)^j))
  rw [Real.mul_self_sqrt (by positivity : 0 ≤ (𝓺:ℝ)^j)] at hm
  rw [tail,tail]
  field_simp
  linarith only [hm]

/-- 带任意非负损失系数的平方根误差。 -/
theorem Adjacent.weight_error (h : Adjacent n d j l) (F : Poly)
    (hs : 2*(e+k+1+y) ≤ j) {B : ℝ} (hb : 0 ≤ B) :
    unitWeight n F * (B * ((𝓺:ℝ)^(k+1) * Real.sqrt ((𝓺:ℝ)^j))) ≤
      tail e * ((4*(𝓺:ℝ))*(n:ℝ)^2 * B * tail y) := by
  refine (mul_le_mul_of_nonneg_right (h.weight F) (by positivity)).trans ?_
  calc
    _ = (4*(𝓺:ℝ))*(n:ℝ)^2 * B * ((𝓺:ℝ)^(k+1) * Real.sqrt ((𝓺:ℝ)^j) / (𝓺:ℝ)^j) := by ring
    _ ≤ (4*(𝓺:ℝ))*(n:ℝ)^2 * B * (tail e * tail y) :=
      mul_le_mul_of_nonneg_left (root_saving hs) (by positivity)
    _ = _ := by ring

end

end OddGoldbach.Pattern.Degree

end PatternWeights

end
