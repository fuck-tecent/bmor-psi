import Conjectures.Goldbach.FfsumOdd.OriginJourney
import Conjectures.Goldbach.FfsumOdd.RowTails
import Conjectures.Goldbach.FfsumOdd.WindowSupply
import Conjectures.Goldbach.FfsumOdd.HalfShift
import Conjectures.Goldbach.FfsumOdd.CriticalEnergy
import Conjectures.Goldbach.FfsumOdd.OriginCost

section

/-!
Adapted for arbitrary finite fields of odd order from
Conjectures.Goldbach.FfsumMass.PatternOriginGlobal in CGandGameEngineLearner/goldbach-proofs,
commit 275fa8c, under the Apache License, Version 2.0.
The analytic argument follows Sihan Chen,
Critical polynomials and factorization patterns,
https://hexagonmath.org/2612.01695v1, CC BY 4.0.
-/

open OddCarrier
variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]


section PatternOriginAggregate

/-!
# 所有方向上的统一收益

每个下标对，按方向 D 的低位与顶部类覆盖粗矩形，每个粗矩形内的点
都被覆盖相同的次数。对带收益的估计求和时，左侧的绝对值可用三角
不等式降为粗矩形上的绝对值，而收益仍保留全部方向和下标的贡献。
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


namespace PairData
variable (u₀ : PairData M I F R B E h N)

/-- 固定下标对，求和得到粗糙点的覆盖恒等式。 -/
theorem cover_kept (hm : M.Monic) (hi : I.Monic) (ha : monicAt N A) (hz : monicAt c Z)
    (hs : s+𝓹*c=N) (hu : I ∣ Z-1) (hl : I.natDegree ≤ s) (t : ℕ) :
    (∑ D ∈ pool s M h F A Z, ((kept F t (cell u₀ Z D)).card:ℝ)) =
      (𝓺:ℝ)^(s-I.natDegree) * (kept F t (rect N M h A)).card := by
  simpa only [kept,sum_boole] using u₀.cover hm hi ha hz hs hu hl
    (fun P => if rough t P ∧ rough t (F-P) then (1:ℝ) else 0)

/-- 同一覆盖也适用于双符号。 -/
theorem cover_sign (hm : M.Monic) (hi : I.Monic) (ha : monicAt N A) (hz : monicAt c Z)
    (hs : s+𝓹*c=N) (hu : I ∣ Z-1) (hl : I.natDegree ≤ s) (t : ℕ) :
    (∑ D ∈ pool s M h F A Z, totalSign F t (cell u₀ Z D)) =
      (𝓺:ℝ)^(s-I.natDegree) * totalSign F t (rect N M h A) := by
  simp only [totalSign,kept,sum_filter]
  exact u₀.cover hm hi ha hz hs hu hl _

end PairData

namespace Round
variable (w : Round p f₀ Z j d)

include w in
/-- 共同模数和旧模数的次数均落在预算内。 -/
theorem small_old : M.natDegree+h ≤ T := by
  have he := natDegree_le_of_dvd (dvd_mul_right M (f₀.L^𝓹)) (f₀.monic_mod w.fixed).ne_zero
  exact (Nat.add_le_add_right he h).trans w.bound

include w in
/-- 固定一对平移，把各细类的估计累加。 -/
theorem one_pair (u : Pairs q) (ha : monicAt N A) (hβ : 0 ≤ β) (hβ' : β ≤ 1)
    (hc : BoxBound F N t (newMod f₀.modAll j) (newTop f₀.modAll j) β) :
    (𝓺:ℝ)^(p.s-f₀.modAll.natDegree) * |totalSign F t (rect N M h A)| +
      (∑ B ∈ pool p.s M h F A Z, ∑ P ∈ cell (f₀.duo u) Z B, creditAt p f₀ Z B β P) ≤
      (β+10*δ) * ((𝓺:ℝ)^(p.s-f₀.modAll.natDegree) * (kept F t (rect N M h A)).card) := by
  have h₁ := p.short
  have h₂ := w.bound
  have := Cost.scaled T; have := Cost.scaled p.c
  have ht : f₀.modAll.natDegree ≤ p.s := by omega
  have hs := (f₀.duo u).cover_sign w.fixed (f₀.monic_mod w.fixed) ha w.root p.sample.degree
    w.unit ht t
  have hk := (f₀.duo u).cover_kept w.fixed (f₀.monic_mod w.fixed) ha w.root p.sample.degree
    w.unit ht t
  have hh : (𝓺:ℝ)^(p.s-f₀.modAll.natDegree) * |totalSign F t (rect N M h A)| =
      |∑ D ∈ pool p.s M h F A Z, totalSign F t (cell (f₀.duo u) Z D)| := by
    rw [hs,abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ (𝓺:ℝ)^(p.s-f₀.modAll.natDegree))]
  rw [hh,← hk]
  refine (add_le_add (abs_sum_le_sum_abs _ _) le_rfl).trans ?_
  rw [← sum_add_distrib,mul_sum]
  exact sum_le_sum fun B hB => w.one u (mem_box.mp hB).1 hβ hβ' hc

include w in
/-- 对所有下标对及所有方向同时求和。 -/
theorem aggregate (ha : monicAt N A) (hβ : 0 ≤ β) (hβ' : β ≤ 1)
    (hc : BoxBound F N t (newMod f₀.modAll j) (newTop f₀.modAll j) β) :
    Fintype.card (Pairs q) * ((𝓺:ℝ)^(p.s-f₀.modAll.natDegree) * |totalSign F t (rect N M h A)|) +
      (∑ B ∈ pool p.s M h F A Z, profit p f₀ Z B β) ≤
      Fintype.card (Pairs q) *
      ((β+10*δ) * ((𝓺:ℝ)^(p.s-f₀.modAll.natDegree) * (kept F t (rect N M h A)).card)) := by
  have hh := sum_le_sum (s:=univ) (fun u _ => w.one_pair u ha hβ hβ' hc)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,sum_const,nsmul_eq_mul,card_univ] at hh
  unfold profit
  rwa [sum_comm]

include w in
/-- 当方向池与点窗口同时变粗时，两个体积之间的换算率正好是覆盖次数。 -/
theorem volume (A : Poly) :
    ((pool p.s M h F A Z).card:ℝ) * (𝓺:ℝ)^(N-f₀.modAll.natDegree) =
      (𝓺:ℝ)^(p.s-f₀.modAll.natDegree) * (𝓺:ℝ)^(N-h-M.natDegree) := by
  have h₁ := p.short
  have h₂ := w.bound
  have := Cost.scaled T; have := Cost.scaled p.c
  have h₃ := w.small_old
  have h₄ := p.sample.degree
  rw [pool,box_card w.fixed (by omega),Nat.cast_pow,← pow_add,← pow_add]
  congr 1
  omega

include w in
/-- 粗矩形中，筛后的存活质量受未固定位置的局部乘积控制。 -/
theorem count (ha : monicAt N A) (hs : Safe F M A) :
    ((kept F t (rect N M h A)).card:ℝ) ≤ 2*((𝓺:ℝ)^(N-h-M.natDegree)*offMass t F M) := by
  have h₁ := p.line
  have h₂ := p.sample.degree
  have h₃ := w.small_old
  have := Cost.scaled T; have := Cost.scaled p.c
  have h₄ := p.bound
  rw [kept_card ha w.fixed (show N-h-M.natDegree+M.natDegree+h=N by omega)]
  exact p.control.upper (fun P hp => w.small P (primeSet_mono w.positive hp))
    (local_affine hs fun _ _ => Iff.rfl) (by omega)

end Round

end

end OddGoldbach.Pattern.Unmarked

end PatternOriginAggregate

section PatternOriginContract

/-!
# 一次细分的收缩量

至少一半的原始方向类是安全的。安全类上至少取得一个矩形的有效质量，
粗糙点数至多是预测值的两倍，故总收益折算回单个粗矩形后至少为
原带符号上界的八分之一。再以 q² 支付全部下标对，得到统一收缩。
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

/-- 每一步在误差项之外的保留比例。 -/
def ratio (q : ℕ) : ℝ := 1 - 1/(8*(q:ℝ)^2)

/-- 至少一个下标时，实数比例在零与一之间。 -/
theorem ratio_range (hq : 1 ≤ q) : 0 ≤ ratio q ∧ ratio q < 1 := by
  have h : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hh : (1:ℝ) ≤ 8*(q:ℝ)^2 := by nlinarith
  exact ⟨sub_nonneg.mpr (div_le_self (by norm_num) hh),sub_lt_self _ (by positivity)⟩

/-- 实数层的合并不等式。L 是覆盖次数，P 是实际下标对数。 -/
theorem contract {L P R W H : ℝ} (hq : 1 ≤ q) (hl : 0 < L) (hp : 0 < P)
    (hP : P ≤ (q:ℝ)^2) (hr : 0 ≤ R) (hb : 0 ≤ β)
    (hu : P*(L*W)+H ≤ P*((β+10*δ)*(L*R))) (hd : β*L*R/8 ≤ H) :
    W ≤ (β*ratio q + 10*δ)*R := by
  have hq' : 0 < (q:ℝ) := by exact_mod_cast (show 0 < q by omega)
  have ht : P*((β*L*R)/(8*(q:ℝ)^2)) ≤ H := by
    refine (mul_le_mul_of_nonneg_right hP (by positivity)).trans ?_
    exact le_trans (le_of_eq (by field_simp)) hd
  apply le_of_mul_le_mul_left _ hl
  apply le_of_mul_le_mul_left _ hp
  rw [show L*((β*ratio q+10*δ)*R) =
    (β+10*δ)*(L*R)-β*L*R/(8*(q:ℝ)^2) by unfold ratio; ring]
  rw [mul_sub]
  exact le_sub_iff_add_le.mpr ((add_le_add le_rfl ht).trans hu)

namespace Round
variable (w : Round p f₀ Z j d)

include w in
/-- 全池方向的收益至少等于未筛选粗矩形的四分之一预测质量。 -/
theorem predicted (ha : monicAt N A) (hs : Safe F M A) (hβ : 0 ≤ β) :
    (β*offMass t F M/4) *
        ((𝓺:ℝ)^(p.s-f₀.modAll.natDegree) * (𝓺:ℝ)^(N-h-M.natDegree)) ≤
      ∑ B ∈ pool p.s M h F A Z, profit p f₀ Z B β := by
  have h₁ := p.short
  have h₂ := w.bound
  have := Cost.scaled T; have := Cost.scaled p.c
  have hh := f₀.safe_pool w.fixed w.small w.positive w.size
    (show 2*f₀.modAll.natDegree+h ≤ p.s by omega) hs ha w.unit
  have hcard : ((pool p.s M h F A Z).card:ℝ) ≤
      2*((pool p.s M h F A Z).filter (SafePool f₀ Z)).card := by exact_mod_cast hh
  have hx := sum_le_sum (s:=pool p.s M h F A Z) (fun B hb => w.lower (mem_box.mp hb).1 hβ)
  rw [← sum_filter,sum_const,nsmul_eq_mul] at hx
  rw [← w.volume A]
  refine le_trans ?_ hx
  have hpos := off_pos t F M
  have hh' := mul_le_mul_of_nonneg_right hcard
    (show 0 ≤ (β*offMass t F M/4)*(𝓺:ℝ)^(N-f₀.modAll.natDegree) by positivity)
  linarith only [hh']

include w in
/-- 将预测质量转换为粗糙点数，保留一个固定比例。 -/
theorem earned (ha : monicAt N A) (hs : Safe F M A) (hβ : 0 ≤ β) :
    β*(𝓺:ℝ)^(p.s-f₀.modAll.natDegree)*(kept F t (rect N M h A)).card/8 ≤
      ∑ B ∈ pool p.s M h F A Z, profit p f₀ Z B β := by
  refine le_trans ?_ (w.predicted ha hs hβ)
  have he := mul_le_mul_of_nonneg_left (w.count ha hs)
    (show (0:ℝ) ≤ β*(𝓺:ℝ)^(p.s-f₀.modAll.natDegree) by positivity)
  linarith only [he]

include w in
/-- 完整一轮的收缩估计。没有粗糙点的类不必参加任何局部构造。 -/
theorem step (hβ : 0 ≤ β) (hβ' : β ≤ 1)
    (hc : BoxBound F N t (newMod f₀.modAll j) (newTop f₀.modAll j) β) :
    BoxBound F N t M h (β*ratio q+10*δ) := by
  intro A ha
  by_cases h : (kept F t (rect N M h A)).Nonempty
  · have hs := safe_of_kept w.fixed
      ((Nat.le_add_right M.natDegree _).trans (w.small_old.trans p.rough)) h
    have := order_pos_real
    have hq : 2 ≤ q := by have := w.price; have := w.times; omega
    exact contract (by omega) (by positivity)
      (Nat.cast_pos.mpr (pairs_pos hq)) (by exact_mod_cast pairs_le q) (by positivity) hβ
      (w.aggregate ha hβ hβ' hc) (w.earned ha hs hβ)
  simp only [totalSign,not_nonempty_iff_eq_empty.mp h,sum_empty,card_empty,Nat.cast_zero,
    abs_zero,mul_zero,le_refl]

end Round

end

end OddGoldbach.Pattern.Unmarked

end PatternOriginContract

section PatternOriginIterate

/-!
# 有限次收缩与未标记的总和

每轮遗漏量来自轨道筛和方向投影，均为 δ 的固定倍数。
累加等比级数时用 80 q² δ 作为恒定余量，故无需让筛参数随迭代次数增加。
完成迭代以后，最初的低位模数可直接由三角不等式去掉。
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

/-- 估计常数的放宽。 -/
theorem BoxBound.enlarge (hβ : BoxBound F N t M h β) (he : β ≤ ε) :
    BoxBound F N t M h ε := fun A ha =>
  (hβ A ha).trans (mul_le_mul_of_nonneg_right he (Nat.cast_nonneg _))

/-- 一次增量与固定的几何级数余项恰好抵消。 -/
theorem reserve_step (hq : 1 ≤ q) (δ : ℝ) (i : ℕ) :
    (ratio q^i+80*(q:ℝ)^2*δ)*ratio q+10*δ = ratio q^(i+1)+80*(q:ℝ)^2*δ := by
  have hq' : (0:ℝ) < q := Nat.cast_pos.mpr hq
  rw [pow_succ (ratio q) i,add_mul]
  have hh : 80*(q:ℝ)^2*δ*ratio q+10*δ=80*(q:ℝ)^2*δ := by
    unfold ratio
    field_simp
    ring
  rw [add_assoc,hh]

/-- 有界轮数的矩形归纳。若余量过大，先用点上平凡界截断到一。 -/
theorem Journey.bound (u : Journey p F q j d i M h) (hq : 1 ≤ q) :
    BoxBound F N t M h (ratio q^i+80*(q:ℝ)^2*δ) := by
  have hδ := p.control.positive
  have hr := (ratio_range hq).1
  induction i generalizing M h with
  | zero =>
    rw [pow_zero]
    exact (trivial_box _ _ _ _ _).enlarge (le_add_of_nonneg_right (by positivity))
  | succ i ih =>
    rw [Journey] at u
    obtain ⟨f₀,Z,w,u⟩ := u
    have hh := ih u
    rw [← reserve_step hq]
    by_cases he : ratio q^i+80*(q:ℝ)^2*δ ≤ 1
    · exact w.step (by positivity) he hh
    exact (w.step zero_le_one le_rfl (trivial_box _ _ _ _ _)).enlarge
      (add_le_add (mul_le_mul_of_nonneg_right (le_of_not_ge he) hr) le_rfl)

/-- 空的首尾限制给出所有首一多项式。 -/
theorem full_rect (N : ℕ) : rect N 1 0 (X^N) = monics N := by
  ext P
  rw [rect,mem_box,mem_monics]
  change (monicAt N P ∧ _) ↔ monicAt N P
  exact and_iff_left_of_imp fun hp => (digits_eq hp (monicAt_x N) (Nat.zero_le _)).mpr
    ⟨one_dvd _,diff_degree hp (monicAt_x N)⟩

/-- 在初始低位模数上求和，得到未附加任何首尾条件的界。 -/
theorem BoxBound.all (hb : BoxBound F N t M 0 β) :
    |totalSign F t (monics N)| ≤ β * (kept F t (monics N)).card := by
  have hh := hb.coarsen (one_dvd M) le_rfl (Nat.zero_le N) _ (monicAt_x N)
  rwa [full_rect] at hh

/-- 任何正误差都只需有限的收缩轮数。 -/
theorem depth_exists (hq : 1 ≤ q) (hd : 0 < δ) : ∃ i : ℕ, ratio q^i ≤ δ := by
  have hh := tendsto_pow_atTop_nhds_zero_of_lt_one (ratio_range hq).1 (ratio_range hq).2
  exact (hh.eventually (ge_mem_nhds hd)).exists

/-- 当收缩主项也降到 δ 后，得到相对于粗糙点数的最终上界。 -/
theorem Journey.finish (u : Journey p F q j d i M 0) (hq : 1 ≤ q) (hi : ratio q^i ≤ δ) :
    |totalSign F t (monics N)| ≤ (1+80*(q:ℝ)^2)*δ * (kept F t (monics N)).card := by
  refine ((u.bound hq).enlarge ?_).all
  linarith

end

end OddGoldbach.Pattern.Unmarked

end PatternOriginIterate

end

section

/-!
Adapted for arbitrary finite fields of odd order from
Conjectures.Goldbach.FfsumMass.PatternOriginGlobal in CGandGameEngineLearner/goldbach-proofs,
commit 275fa8c, under the Apache License, Version 2.0.
The analytic argument follows Sihan Chen,
Critical polynomials and factorization patterns,
https://hexagonmath.org/2612.01695v1, CC BY 4.0.
-/

open OddCarrier
variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]


section CriticalTuneSample

/-!
# 边际抽样的固定比率

令 N=n−1，特征次幂平移与方向的次数均取 N 的一半附近，
平滑阈值取自由长度除以十，纵横比上界为特征的一百倍。
另取一个固定但更大的分母 L，确定辅助次数 U 和总长度系数 6L。
大因子剔除的多项式代价由 U 除以三后的剩余指数吸收。
-/

open Finset Filter
open scoped Classical

namespace OddGoldbach.Pattern.Unmarked

noncomputable section

variable {n N L U T v : ℕ}

/-- n 除以固定正整数后，指数仍足以吸收任意固定的线性损失。 -/
theorem tune_discard (v : ℕ) (hL : 0 < L) :
    ∀ᶠ n : ℕ in atTop, 6*v*n ≤ 𝓺^(n/L/3) := by
  have hp : 0 < L*3 := by positivity
  filter_upwards [(div_to_top (L*3) hp).eventually (eventually_ge_atTop 1),
    (div_to_top (L*3) hp).eventually (exp_uniform (2*(L*3)) (6*v) 1)] with n hn he
  have h := he n (Degree.quotient_range hp hn)
  rw [pow_one] at h
  rw [Nat.div_div_eq_div_mul]
  exact h
/-- Polynomial power used in the sample. -/
def sampleC (n : ℕ) := (n-1)/2/𝓹
def sampleR := 100*𝓹
theorem sample_bounds (hn : 1000*(𝓹*T+𝓹+1) ≤ n) :
    2*(𝓹*sampleC n) ≤ n-1 ∧ n ≤ 3*(𝓹*sampleC n) ∧ 100*(T+1) ≤ sampleC n := by
  have h := Critical.char_div ((n-1)/2)
  have hp := char_ge
  refine ⟨by unfold sampleC; omega,by unfold sampleC; omega,?_⟩
  apply Critical.char_floor
  rw [mul_left_comm, mul_add 𝓹,mul_one]
  omega

/-- 给定辅助次数 U 的上下界，验证临界多项式筛的全部边际结构。 -/
theorem tune_sample (hn : 1000*(𝓹*T+𝓹+1) ≤ n) (hL : 50000*𝓹 ≤ L)
    (hB : 100*Cost.baseLength sampleR ≤ L) (hl : L*U ≤ n) (hu : n ≤ 2*L*U)
    (hm : Cost.Large sampleR (6*L) U) (hv : Cost.marginalPrice sampleR*(6*L) ≤ v)
    (hd : 6*v*n ≤ 𝓺^(U/3)) :
    Sample (n-1) ((n-1)-𝓹*sampleC n) (sampleC n) T (sampleC n/10) sampleR U (6*L) v := by
  have hp := char_ge
  have h₁ := (Nat.mul_le_mul_right U (show 50000 ≤ L by omega)).trans hl
  have h₂ := (Nat.mul_le_mul_right U hB).trans hl
  rw [mul_assoc 100] at h₂
  have h₃ : 3*n ≤ 6*L*U := (Nat.mul_le_mul_left 3 hu).trans_eq (by ring)
  obtain ⟨h₄,h₅,h₆⟩ := sample_bounds hn
  have h₇ := Cost.scaled (sampleC n)
  have h₈ : 9*(𝓹*sampleC n) ≤ sampleR*(𝓹*sampleC n) :=
    Nat.mul_le_mul_right _ (by unfold sampleR; omega)
  have h₉ : 9*(𝓹*sampleC n) ≤ sampleR*(sampleC n/10) := by
    unfold sampleR
    rw [mul_left_comm, mul_comm 100 𝓹,mul_assoc]
    exact Nat.mul_le_mul_left _ (by omega)
  refine ⟨by omega,by unfold sampleR; omega,hm,by omega,by omega,by omega,
    by omega,by omega,hv,?_⟩
  refine le_trans (Nat.mul_le_mul_left (2*v)
    (show sampleC n/10+1+((n-1)+((n-1)-𝓹*sampleC n)) ≤ 3*n by omega)) ?_
  rw [show 2*v*(3*n)=6*v*n by ring]
  exact hd

/-- 只依赖固定分母和边际密度预算的充分大条件。 -/
theorem tune_sample_eventually (T v : ℕ) (hL : 50000*𝓹 ≤ L)
    (hB : 100*Cost.baseLength sampleR ≤ L) (hv : Cost.marginalPrice sampleR*(6*L) ≤ v) :
    ∀ᶠ n : ℕ in atTop,
      Sample (n-1) ((n-1)-𝓹*sampleC n) (sampleC n) T (sampleC n/10) sampleR (n/L) (6*L) v := by
  have hp : 0 < L := by have := char_ge; omega
  filter_upwards [eventually_ge_atTop (1000*(𝓹*T+𝓹+1)),tune_discard v hp,
    (div_to_top L hp).eventually (Cost.eventually_large sampleR (6*L))] with n hn hd hm
  exact tune_sample hn hL hB (Nat.mul_div_le n L)
    (Degree.quotient_range hp (le_trans char_pos hm.1)) hm hv hd

end
end OddGoldbach.Pattern.Unmarked

end CriticalTuneSample

section CriticalTuneSift

/-!
# 空标记筛的两层误差

截断深度取为 Q 除以固定正整数。相对误差在选择 Q 时已经足够小。
将消去指数 b 取作所有筛测试的次数预算再加 t+2，
使测试展开后仍保留整整 t 次的指数衰减。
-/

open Polynomial Finset Filter
open scoped Classical

namespace OddGoldbach.Pattern.Unmarked

noncomputable section

open Degree

variable {D K Q k t b : ℕ}

/-- 筛中保留余量的消去指数。 -/
def tuneExponent (t k : ℕ) : ℕ := OddGoldbach.budget t k + 2 + t

/-- 代入所选指数时，费用恰好消去预算产生的指数。 -/
theorem tune_test_eq (t k : ℕ) :
    testCost t k * (3/(𝓺:ℝ)^tuneExponent t k) ≤ (1+((t:ℝ)+1)*2) * (1/(𝓺:ℝ))^t := by
  have hp := order_pos_real
  apply le_trans (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right order_ge_real (by positivity)) (show 0 ≤ testCost t k by
      unfold testCost; positivity))
  apply le_of_eq
  rw [testCost,tuneExponent,pow_add,pow_add,
    show OddGoldbach.budget t k + 2 = OddGoldbach.budget t k + 1 + 1 by omega,
    pow_succ _ (OddGoldbach.budget t k + 1),div_pow,one_pow]
  field_simp
  ring

/-- 在固定的误差下，所有充分大的筛阈值都能支付展开费用。 -/
theorem tune_tests_aux {x : ℝ} (he : 0 < x) :
    ∀ᶠ t : ℕ in atTop, ∀ k : ℕ,
      testCost t k * (3/(𝓺:ℝ)^tuneExponent t k) ≤ x / (t:ℝ)^2 := by
  have hp : PolyBound (fun t => (1+((t:ℝ)+1)*2)*t^2) :=
    ((PolyBound.const 1).add
      ((PolyBound.arg.add (PolyBound.const 1)).mul (PolyBound.const 2))).mul (PolyBound.arg.pow 2)
  filter_upwards [eventually_ge_atTop 1,hp.decay (by decide : 0 < 1)
    (by positivity : (0:ℝ) ≤ 1/(𝓺:ℝ)) ((div_lt_one order_pos_real).mpr order_gt_one_real) he] with t ht h k
  rw [Nat.div_one,abs_of_nonneg (by positivity)] at h
  refine le_trans (tune_test_eq t k) ?_
  rw [le_div_iff₀ (by positivity),mul_right_comm]
  exact h

/-- 用最低欧拉积常数归一化测试费用。 -/
theorem tune_tests {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ t : ℕ in atTop, ∀ k : ℕ,
      testCost t k * (3/(𝓺:ℝ)^tuneExponent t k) ≤ δ * ((euler 1)^2/4) / (t:ℝ)^2 :=
  tune_tests_aux (mul_pos hδ (div_pos (sq_pos_of_pos (euler_pos _)) (by norm_num)))

/-- 选择 Q 控制相对误差，之后固定 Q 令 t 趋向无穷。 -/
theorem tune_sift (hD : 0 < D) (hK : 1 ≤ K) :
    ∀ᶠ Q : ℕ in atTop, ∀ᶠ t : ℕ in atTop,
      SiftControl t (Q/D) (tuneExponent t (Q/D)) (1/(Q:ℝ)^K) := by
  filter_upwards [eventually_ge_atTop 2,(PolyBound.arg.pow K).rate hD zero_lt_one] with Q hQ hr
  have hq : (2:ℝ) ≤ Q := by exact_mod_cast hQ
  have hp : 0 < (Q:ℝ) := lt_of_lt_of_le (by norm_num) hq
  filter_upwards [eventually_ge_atTop 1,tune_tests (one_div_pos.mpr (pow_pos hp K))] with t ht he
  refine ⟨ht,?_,?_,he _⟩
  · exact one_div_le_one_div_of_le (by norm_num) (hq.trans
      (by simpa only [pow_one] using pow_le_pow_right₀ (by linarith : (1:ℝ) ≤ Q) hK))
  · rw [le_div_iff₀ (pow_pos hp K),mul_comm]
    exact hr

/-- 预算的粗估计，供固定线性长度与筛深度的相容性使用。 -/
theorem tune_exponent_le (hk : 1 ≤ k) (ht : 1 ≤ t) :
    tuneExponent t k ≤ 32*k*t := by
  have h₀ : t ≤ k*t := Nat.le_mul_of_pos_left _ hk
  rw [tuneExponent,OddGoldbach.budget,mul_assoc 4,add_mul,mul_assoc 32]
  omega

end
end OddGoldbach.Pattern.Unmarked

end CriticalTuneSift

section CriticalTune

/-!
# 固定平移族的全部尺度同时可选

首先选择边际密度代价 v。其次选择粗糙比 Q，使截断筛的相对误差足够小。
此后才固定所有矩形长度的上界 T。最后增大 n，同时得到充分长的自由窗口、
方向供给下界与展开测试所需的消去余量。
-/

open Polynomial Finset Filter
open scoped Classical

namespace OddGoldbach.Pattern.Unmarked

open Critical

noncomputable section

variable {n t Q L P K T U v s : ℕ}

/-- 若截断深度的分母保留 P 倍余量，消去指数乘 P 后仍在 U 以内。 -/
theorem tune_decay (hL : 0 < L) (hP : 0 < P) (hQ : 32*P*L ≤ Q)
    (ht : 1 ≤ n/Q) :
    tuneExponent (n/Q) (Q/(32*P*L))*P ≤ n/L := by
  have hd : 0 < 32*P*L := by positivity
  have hk : 1 ≤ Q/(32*P*L) := Nat.div_pos hQ hd
  have hh : (32*P*L)*(Q/(32*P*L))*(n/Q) ≤ n :=
    (Nat.mul_le_mul_right _ (Nat.mul_div_le Q (32*P*L))).trans (Nat.mul_div_le n Q)
  apply (Nat.le_div_iff_mul_le hL).mpr
  exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (tune_exponent_le hk ht))).trans
    (le_trans (by apply le_of_eq; ring) hh)

/-- 首尾矩形任意固定以后，长度 s 的方向在每个单位类中都有足够供应。 -/
theorem tune_supply (T : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ {I B : Poly}, I.Monic →
    monicAt ((n-1)-𝓹*sampleC n) B → IsCoprime I B → I.natDegree ≤ T →
    OriginDensity I B ((n-1)-𝓹*sampleC n-4*I.natDegree) := by
  obtain ⟨r,hr⟩ := eventually_atTop.1 (origin_density (4*T))
  filter_upwards [eventually_ge_atTop (4*r+16*T+10)] with n hn I B hi hb hu ht
  have := (Critical.char_div ((n-1)/2)).1
  unfold sampleC at *
  exact hr _ (by omega) hi hb hu (h := 3*I.natDegree) (by omega) (by omega)

/-- 先固定纵横比分母 L 和 v，再按次序选择筛比与总长度。 -/
theorem tune_fixed (hL : (50000*𝓹) ≤ L) (hB : 100*Cost.baseLength sampleR ≤ L)
    (hv : Cost.marginalPrice sampleR*(6*L) ≤ v) (hK : 1 ≤ K) :
    ∀ᶠ Q : ℕ in atTop, ∀ T : ℕ, ∀ᶠ n : ℕ in atTop,
      Nonempty (Tune (n-1) (n/Q) T v (1/(Q:ℝ)^K)) := by
  let P := 2^(sampleR+sampleR+2)
  have hP : 0 < P := by unfold P; positivity
  have hp : 0 < L := by have := char_ge; omega
  have hd : 0 < 32*P*L := by positivity
  filter_upwards [eventually_ge_atTop (32*P*L),tune_sift hd hK] with Q hQ hS T
  have hq := hd.trans_le hQ
  filter_upwards [tune_sample_eventually T v hL hB hv,
    (div_to_top Q hq).eventually hS,tune_supply T,
    (div_to_top Q hq).eventually (eventually_ge_atTop (𝓹*T+T+1)),
    eventually_ge_atTop (1000*(𝓹*T+𝓹+1))] with n hm hs hu ht hn
  have hdec := tune_decay hp hP hQ hs.pos
  have hbudget : OddGoldbach.budget (n/Q) (Q/(32*P*L))+2+n/Q ≤ n/L :=
    (Nat.le_mul_of_pos_right _ hP).trans hdec
  have hsmall : (50000*𝓹)*(n/L) ≤ n := (Nat.mul_le_mul_right _ hL).trans (Nat.mul_div_le n L)
  rw [mul_assoc] at hsmall
  obtain ⟨h₁,h₂,h₃⟩ := sample_bounds hn
  have hc : 100*(n/L) ≤ sampleC n := by
    apply Nat.le_of_mul_le_mul_left _ char_pos
    rw [mul_left_comm]
    omega
  have := Cost.scaled T
  have := Cost.scaled (n/L)
  have := char_ge
  exact ⟨⟨_,_,_,_,_,_,_,_,hm,hs,by omega,by omega,by omega,by omega,by omega,by omega,
    by omega,hdec,hu⟩⟩

/-- 空标记估计中，边际代价在 Q 及一切迭代层长度确定之前选定。 -/
theorem tune (K : ℕ) (hK : 1 ≤ K) :
    ∃ v : ℕ, 1 ≤ v ∧ ∀ᶠ Q : ℕ in atTop, ∀ T : ℕ, ∀ᶠ n : ℕ in atTop,
      Nonempty (Tune (n-1) (n/Q) T v (1/(Q:ℝ)^K)) := by
  let L := (50000*𝓹)+100*Cost.baseLength sampleR
  let v := Cost.marginalPrice sampleR*(6*L)+1
  exact ⟨v,Nat.succ_pos _,tune_fixed (Nat.le_add_right (50000*𝓹) _)
    (Nat.le_add_left (100*Cost.baseLength sampleR) (50000*𝓹)) (Nat.le_succ _) hK⟩

end
end OddGoldbach.Pattern.Unmarked

end CriticalTune

end

section

/-!
Adapted for arbitrary finite fields of odd order from
Conjectures.Goldbach.FfsumMass.PatternOriginGlobal in CGandGameEngineLearner/goldbach-proofs,
commit 275fa8c, under the Apache License, Version 2.0.
The analytic argument follows Sihan Chen,
Critical polynomials and factorization patterns,
https://hexagonmath.org/2612.01695v1, CC BY 4.0.
-/

open OddCarrier
variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]


section CriticalFamilyPrefix

/-!
# 两两差同时适用的平移族

递归保留一个首一公倍式 L，使每个先前差的平方都整除 L。
下一次增加的平移量取为模数 M、L 和一个固定幂次单项式的乘积。
新平移量的次数严格大于所有旧成员，且它是所有旧差与 M 的乘积的倍数。
因此两两差始终首一，最后一项在各个旧窗口中留下所需的同余。
-/

open Polynomial Finset
open scoped Classical

namespace OddGoldbach.Pattern.Unmarked

noncomputable section

variable {M L : Poly} {b : ℕ → Poly} {n h : ℕ}

/-- 已有编号从零到 n 的成员。记录最后一个成员在各旧差处的同余关系。 -/
structure ShiftPrefix (M : Poly) (h n : ℕ) (b : ℕ → Poly) (L : Poly) : Prop where
  monic : ∀ i ≤ n, (b i).Monic
  fixed : L.Monic
  small : ∀ i ≤ n, (b i).natDegree ≤ L.natDegree
  diff : ∀ i l : ℕ, i < l → l ≤ n →
    (b l-b i).Monic ∧ h+3+(b i).natDegree ≤ (b l-b i).natDegree ∧
      (b l-b i)^2 ∣ L ∧ M*(b l-b i) ∣ b n-b l

set_option maxHeartbeats 550000 in
/-- 加入一个新成员。旧差在扩大后的公倍式中仍然有效。 -/
theorem ShiftPrefix.extend (p : ShiftPrefix M h n b L) (hm : M.Monic) :
    ∃ b' L', ShiftPrefix M h (n+1) b' L' ∧
      L'.natDegree = L.natDegree + 2*((n+1)*(h+3+M.natDegree+L.natDegree)) := by
  let U : Poly := X^(h+3)*M*L
  let E := U + b n
  have hU : U.Monic := ((monic_X_pow _).mul hm).mul p.fixed
  have hdeg : U.natDegree = h+3+M.natDegree+L.natDegree := by
    rw [show U=X^(h+3)*M*L from rfl,natDegree_mul ((monic_X_pow _).mul hm).ne_zero p.fixed.ne_zero,
      natDegree_mul (monic_X_pow _).ne_zero hm.ne_zero,natDegree_X_pow]
  have ht (i : ℕ) (hi : i ≤ n) : (b i).degree < U.degree := by
    rw [degree_eq_natDegree (p.monic i hi).ne_zero,degree_eq_natDegree hU.ne_zero]
    exact_mod_cast (show (b i).natDegree < U.natDegree by have := p.small i hi; omega)
  have hE : E.Monic := hU.add_of_left (ht n le_rfl)
  have he : E.natDegree = U.natDegree := natDegree_add_eq_left_of_degree_lt (ht n le_rfl)
  have ht' (i : ℕ) (hi : i ≤ n) : (b i).degree < E.degree := by
    rw [degree_eq_natDegree hE.ne_zero,he,← degree_eq_natDegree hU.ne_zero]
    exact ht i hi
  let D := fun i => E-b i
  have hD (i : ℕ) (hi : i ≤ n) : (D i).Monic := hE.sub_of_left (ht' i hi)
  have hdegD (i : ℕ) (hi : i ≤ n) : (D i).natDegree = U.natDegree := by
    have hsmall := p.small i hi
    exact (natDegree_sub_eq_left_of_natDegree_lt (show (b i).natDegree < E.natDegree by omega)).trans he
  -- 新增差的总次数由数量和相同的最高次数精确给出。
  let R := ∏ i ∈ range (n+1), D i
  have hr (i : ℕ) (hi : i ∈ range (n+1)) := hD i (Nat.le_of_lt_succ (mem_range.mp hi))
  have hR : R.Monic := monic_prod_of_monic _ _ hr
  have hdegR : R.natDegree = (n+1)*U.natDegree := by
    unfold R
    rw [natDegree_prod_of_monic _ _ hr,sum_congr rfl (g := fun _ => U.natDegree)
      (fun i hi => hdegD i (Nat.le_of_lt_succ (mem_range.mp hi))),sum_const,card_range,smul_eq_mul]
  let L' := L*R^2
  have hdegL : L'.natDegree = L.natDegree+2*((n+1)*U.natDegree) := by
    rw [show L'=L*R^2 from rfl,natDegree_mul p.fixed.ne_zero (hR.pow _).ne_zero,
      natDegree_pow,hdegR]
  let b' := fun i => if i ≤ n then b i else E
  have old (i) (hi : i ≤ n) : b' i = b i := ite_eq_left hi
  have last : b' (n+1) = E := ite_eq_right (by omega)
  refine ⟨b',L',⟨?_,p.fixed.mul (hR.pow _),?_,?_⟩,by rw [hdegL,hdeg]⟩
  · intro i hi
    rcases Nat.lt_or_eq_of_le hi with hlo|rfl
    · rw [old i (by omega)]
      exact p.monic i (by omega)
    · rw [last]
      exact hE
  · intro i hi
    rw [hdegL]
    rcases Nat.lt_or_eq_of_le hi with hlo|rfl
    · rw [old i (by omega)]
      exact (p.small i (by omega)).trans (Nat.le_add_right _ _)
    · rw [last,he,Nat.succ_mul n U.natDegree]
      omega
  intro i l hil hl
  rw [old i (by omega),last]
  rcases Nat.lt_or_eq_of_le hl with hlo|rfl
  · -- 对旧差，末项的变化量自身已经含有需要的模因子。
    rw [old l (by omega)]
    obtain ⟨hd,hb,hdv,hres⟩ := p.diff i l hil (by omega)
    have hu : M*(b l-b i) ∣ U := by
      have hd' : b l-b i ∣ L := (dvd_pow (dvd_refl _) (by decide : 2 ≠ 0)).trans hdv
      unfold U
      rw [mul_assoc]
      exact dvd_mul_of_dvd_right (mul_dvd_mul_left _ hd') _
    refine ⟨hd,hb,hdv.trans (dvd_mul_right _ _),?_⟩
    rw [show E-b l = U+(b n-b l) by unfold E; ring]
    exact dvd_add hu hres
  · rw [last]
    have hi : i ≤ n := by omega
    have hdv : D i ∣ R := dvd_prod_of_mem D (mem_range.mpr hil)
    refine ⟨hD i hi,?_,(pow_dvd_pow_of_dvd hdv 2).trans (dvd_mul_left _ _),by rw [sub_self]; exact dvd_zero _⟩
    change h+3+(b i).natDegree ≤ (D i).natDegree
    rw [hdegD i hi]
    have := p.small i hi
    omega

end
end OddGoldbach.Pattern.Unmarked

end CriticalFamilyPrefix

section CriticalFamilyPair

/-!
# 两个平移共用同一个余数

设 E 是较晚的平移，B 是较早的平移，末项为 W。
以 R 为 −W³F 的短余数。旧差处的同余说明 W−B 等于
E−B 乘以模 M 同余于一的因子。除去差的特征次幂后，指定的余数
正好是 F。前缀次数之间的空隙保证整商满足高位限制。
-/

open Polynomial Finset
open scoped Classical

namespace OddGoldbach.Pattern.Unmarked

open Critical

noncomputable section

variable {M I L B E W F R C d : Poly} {N h : ℕ}

/-- 由被除式的长度和首项间隙直接控制商的长度。 -/
theorem shift_low (hf : monicAt (N+1) F) (hb : B.Monic) (hd : d.Monic)
    (hg : h+3+B.natDegree ≤ d.natDegree) (hi : I.natDegree ≤ N)
    (hr : R ∈ vectors I.natDegree) (he : R+B^𝓹*F = -(d^𝓹*C)) :
    C ∈ vectors (N-h) := by
  have hg' := Nat.mul_le_mul_left 𝓹 hg
  rw [mul_add,mul_add] at hg'
  have := Cost.scaled h; have := Cost.scaled 3
  rw [← vector_mul (hd.pow 𝓹).ne_zero,mem_vectors,← degree_neg (d^𝓹*C),← he,natDegree_pow]
  apply degree_add_le _ _ |>.trans_lt
  apply max_lt
  · apply (mem_vectors.mp hr).trans_le
    exact_mod_cast (show I.natDegree ≤ 𝓹*d.natDegree+(N-h) by omega)
  · rw [degree_eq_natDegree ((hb.pow _).mul hf.1).ne_zero,
      natDegree_mul (hb.pow _).ne_zero hf.1.ne_zero,natDegree_pow,hf.2]
    exact_mod_cast (show 𝓹*B.natDegree+(N+1) < 𝓹*d.natDegree+(N-h) by omega)

/-- 末项同余条件与平方整除条件共同给出一对平移的全部数据。 -/
theorem shift_pair (hm : M.Monic) (hf : monicAt (N+1) F) (hb : B.Monic)
    (hl : L.Monic) (hd : (E-B).Monic)
    (hg : h+3+B.natDegree ≤ (E-B).natDegree)
    (hp : (E-B)^2 ∣ L) (hw : M*(E-B) ∣ W-E)
    (hi : (M*L^𝓹).natDegree ≤ N)
    (hr : R ∈ vectors (M*L^𝓹).natDegree) (hu : M*L^𝓹 ∣ R+W^𝓹*F) :
    Nonempty (PairData M (M*L^𝓹) F R B E h N) := by
  let d := E-B
  obtain ⟨V,hv⟩ := hp
  obtain ⟨t,ht⟩ := hw
  obtain ⟨y,hy⟩ := hu
  have hV : V.Monic := (hd.pow 2).of_mul_monic_left (by rw [← hv]; exact hl)
  let J := M*(d*V)^𝓹
  have hJ : J.Monic := hm.mul ((hd.mul hV).pow 𝓹)
  have hdec : M*L^𝓹 = J*d^𝓹 := by rw [hv]; unfold J d; rw [mul_pow (_^2) V,← pow_mul,mul_comm 2 𝓹,pow_mul]; simp only [mul_pow]; ring
  have hrad : M*L^𝓹 ∣ J^2 := by
    refine ⟨M*V^𝓹,?_⟩
    rw [hv]
    unfold J d
    rw [mul_pow (_^2) V,← pow_mul,mul_comm 2 𝓹,pow_mul]; simp only [mul_pow]; ring
  have hw' : W-B = d*(1+M*t) := by unfold d; linear_combination ht
  -- 先用正特征的恒等式取出差的特征次幂，再消去公模数。
  let C := (1+M*t)^𝓹*F - J*y
  have hoff : R+B^𝓹*F = -(d^𝓹*C) := by
    have he := congrArg (fun x : Poly => x^𝓹) hw'
    rw [sub_pow_char,mul_pow d] at he
    rw [hdec] at hy
    unfold C
    linear_combination hy - F*he
  have hres : M ∣ C-F := by
    refine ⟨M^(𝓹-1)*t^𝓹*F - (d*V)^𝓹*y,?_⟩
    unfold C J
    rw [add_pow_char,one_pow,mul_pow M t,← pow_pred M]
    ring
  exact ⟨⟨d,J,C,rfl,hd,(Nat.le_add_right _ _).trans hg,hJ,hdec,dvd_mul_right _ _,hrad,
    hoff,hres,shift_low hf hb hd hg hi hr hoff⟩⟩

end
end OddGoldbach.Pattern.Unmarked

end CriticalFamilyPair

section CriticalFamily

/-!
# 平移族及其统一长度预算

递推中每次增加的次数至多是旧次数加上固定首尾长度。
成员数 k 固定时，公倍式次数由只依赖 k 的常数乘首尾长度控制。
最后对共同的末项取一个短余数，给出所有有序对所需的除法数据。
-/

open Polynomial Finset
open scoped Classical

namespace OddGoldbach.Pattern.Unmarked

noncomputable section

/-- 构造给定长度的前缀，同时控制全部差所需的公倍式次数。 -/
theorem shift_prefix_exists (n : ℕ) :
    ∃ a : ℕ, 1 ≤ a ∧ ∀ {M : Poly} {h : ℕ}, M.Monic →
      ∃ b L, ShiftPrefix M h n b L ∧ L.natDegree ≤ a*(M.natDegree+h+1) := by
  induction n with
  | zero =>
    refine ⟨1,le_rfl,?_⟩
    intro M h hm
    exact ⟨fun _ => 1,1,⟨fun _ _ => monic_one,monic_one,
      fun _ _ => le_rfl,fun _ _ hi hl => False.elim (by omega)⟩,by simp⟩
  | succ n ih =>
    obtain ⟨a,ha,he⟩ := ih
    refine ⟨a+2*((n+1)*(3+a)),by omega,?_⟩
    intro M h hm
    obtain ⟨b,L,hb,hL⟩ := he (h := h) hm
    obtain ⟨b',L',hb',hl'⟩ := hb.extend hm
    refine ⟨b',L',hb',?_⟩
    have hu : h+3+M.natDegree+L.natDegree ≤ (3+a)*(M.natDegree+h+1) := by
      rw [add_mul]
      omega
    rw [hl',add_mul a,mul_assoc 2 ((n+1)*(3+a)),mul_assoc (n+1)]
    exact Nat.add_le_add hL (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hu))

/-- 首尾长度预算足够时，存在满足两两平移与差商条件的共同族。 -/
theorem family_exists (k : ℕ) (hk : 2 ≤ k) :
    ∃ a : ℕ, 1 ≤ a ∧ ∀ {M F : Poly} {h N T : ℕ}, M.Monic → monicAt (N+1) F →
    a*(M.natDegree+h+1) ≤ T → 10*(𝓹*T)+10 ≤ N → Nonempty (Family M F h k N T) := by
  obtain ⟨a,ha,he⟩ := shift_prefix_exists (k-1)
  refine ⟨a,ha,?_⟩
  intro M F h N T hm hf ht hn
  obtain ⟨b,L,p,hL⟩ := he (h := h) hm
  have hb := hL.trans ht
  have hM : M.natDegree+h+1 ≤ T := (Nat.le_mul_of_pos_left _ ha).trans ht
  let I := M*L^𝓹
  have hi : I.Monic := hm.mul (p.fixed.pow 𝓹)
  have hs : I.natDegree ≤ N := by
    rw [show I=M*L^𝓹 from rfl,natDegree_mul hm.ne_zero (p.fixed.pow _).ne_zero,natDegree_pow]
    have := Cost.scaled T; have := Nat.mul_le_mul_left 𝓹 hb
    omega
  -- 余数的次数界和同余只须验证一次，随后可供所有对共同使用。
  let W := b (k-1)
  let R := (-(W^𝓹*F)) % I
  have hr : R ∈ vectors I.natDegree :=
    mem_vectors.mpr ((degree_mod_lt _ hi.ne_zero).trans_le (degree_eq_natDegree hi.ne_zero).le)
  have hu : I ∣ R+W^𝓹*F := by
    refine ⟨-((-(W^𝓹*F))/I),?_⟩
    unfold R
    linear_combination EuclideanDomain.mod_add_div (-(W^𝓹*F)) I
  refine ⟨⟨b,L,R,fun i h => p.monic i (by omega),p.fixed,
    fun i h => (p.small i (by omega)).trans hb,hb,hr,?_⟩⟩
  intro i l hil hl
  obtain ⟨hd,hg,hp,hw⟩ := p.diff i l hil (by omega)
  exact Classical.choice (shift_pair hm hf (p.monic i (by omega)) p.fixed hd hg hp hw hs hr hu)

end
end OddGoldbach.Pattern.Unmarked

end CriticalFamily

section CriticalJourneyBase

/-!
# 有限迭代的初始模数

把次数不超过 d 的所有素多项式相乘再取特征次幂。素多项式计数公式
给出其次数至多为 6·𝓺^d，所以在迭代次数固定时，可以用 d·𝓺^d
支付每一层的安全率代价。辅助平移量只需取一个首一的同余代表。
-/

open Polynomial hiding wronskian
open Finset Filter
open scoped Classical

namespace OddGoldbach.Pattern.Unmarked

open Critical

noncomputable section

/-- 各次的素多项式总次数至多为相应的几何和。 -/
theorem journey_degree (d : ℕ) : (∑ P ∈ primeSet d, P.natDegree) ≤ 2*𝓺^d := by
  induction d with
  | zero =>
    have hz : primeSet 0 = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro P hp
      obtain ⟨hm,hi,hd⟩ := mem_primeSet.mp hp
      exact (prime_deg_pos hm hi).not_ge hd
    simp [hz]
  | succ d ih =>
    -- 增量正好是一次新的首一素多项式计数，次数权抵消分母。
    have he : primeSet (d+1) = primeSet d ∪ primes (d+1) := by
      ext P
      simp only [mem_primeSet,mem_union,mem_primes]
      constructor
      · rintro ⟨hm,hi,hp⟩
        by_cases h : P.natDegree ≤ d
        · exact Or.inl ⟨hm,hi,h⟩
        · exact Or.inr ⟨hm,hi,by omega⟩
      · rintro (⟨hm,hi,hp⟩ | ⟨hm,hi,hp⟩) <;> exact ⟨hm,hi,by omega⟩
    have hd : Disjoint (primeSet d) (primes (d+1)) := by
      refine disjoint_left.mpr fun P hp hq => ?_
      have := (mem_primeSet.mp hp).2.2
      have := (mem_primes.mp hq).2.2
      omega
    have hc : (∑ P ∈ primes (d+1), P.natDegree) ≤ 𝓺^(d+1) := by
      rw [sum_congr rfl (g := fun _ => d+1) (fun _ hp => (mem_primes.mp hp).2.2),
        sum_const,smul_eq_mul,mul_comm]
      exact (prime_formula (d+1) (by omega)).1
    rw [he,sum_union hd,pow_succ]
    rw [pow_succ] at hc
    have := Nat.mul_le_mul_left (𝓺^d) order_ge
    omega

/-- 初次进入细分时，为所有低次素因子同时留出位置。 -/
theorem journey_start (d : ℕ) :
    ∃ M : Poly, M.Monic ∧ Includes M d ∧ (∃ I : Poly, I.Monic ∧ M=I^𝓹) ∧
      M.natDegree+1 ≤ (2*𝓹+1)*𝓺^d := by
  let I : Poly := ∏ P ∈ primeSet d, P
  have hm : ∀ P ∈ primeSet d, P.Monic := fun _ hp => (mem_primeSet.mp hp).1
  have hi : I.Monic := monic_prod_of_monic _ _ hm
  refine ⟨I^𝓹,hi.pow _,?_,⟨I,hi,rfl⟩,?_⟩
  · intro P hp
    exact dvd_pow (show P ∣ I from dvd_prod_of_mem (fun Q => Q) hp) char_pos.ne'
  · unfold I
    rw [natDegree_pow,natDegree_prod_of_monic _ _ hm]
    have hb := Nat.mul_le_mul_left 𝓹 (journey_degree d)
    rw [mul_left_comm] at hb
    rw [add_mul,mul_assoc,one_mul]
    have hz : 0 < 𝓺^d := by have := order_pos; positivity
    omega

/-- 首一首项加一个低次余数使方向平移在共同模数下等于一。 -/
theorem journey_root {I : Poly} {c : ℕ} (hi : I.Monic) (hc : I.natDegree ≤ c) :
    ∃ Z : Poly, monicAt c Z ∧ I ∣ Z-1 := by
  refine ⟨X^c+((1-X^c) % I),monicAt_add ⟨monic_X_pow _,natDegree_X_pow _⟩ ?_,?_⟩
  · apply (degree_mod_lt _ hi.ne_zero).trans_le
    rw [degree_eq_natDegree hi.ne_zero]
    exact_mod_cast hc
  · refine ⟨-((1-X^c)/I),?_⟩
    linear_combination EuclideanDomain.mod_add_div (1-X^c) I

end
end OddGoldbach.Pattern.Unmarked

end CriticalJourneyBase

section CriticalJourneyGrowth

/-!
# 细分过程中的模数增长

构造平移族时使用依赖当前首尾尺寸的局部上界，之后将它放进
全体迭代的公共上界。这样下一层的尺寸只按已使用的预算增长。
模数的特征次幂形状和低次素多项式的包含性在细分下都保持不变。
-/

open Polynomial hiding wronskian
open Finset Filter
open scoped Classical

namespace OddGoldbach.Pattern.Unmarked

open Critical

noncomputable section

variable {M F I : Poly} {h q N T U d R j : ℕ}

/-- 只增大次数上界，平移、差商和共同模数都保持原样。 -/
def Family.enlarge (f : Family M F h q N U) (hu : U ≤ T) : Family M F h q N T :=
  ⟨f.b,f.L,f.R,f.monic,f.fixed,fun i hi => (f.bound i hi).trans hu,
    f.limit.trans hu,f.short,f.pair⟩

/-- 在特征次幂模数上选出的平移族仍给出首一的特征次幂模数。 -/
theorem Family.mod_cube (f : Family M F h q N T) (hc : ∃ I : Poly, I.Monic ∧ M=I^𝓹) :
    ∃ J : Poly, J.Monic ∧ f.modAll=J^𝓹 := by
  obtain ⟨I,hi,he⟩ := hc
  refine ⟨I*f.L,hi.mul f.fixed,?_⟩
  rw [Family.modAll,mul_pow,← he]

/-- 低位投影模数的乘子本身也是特征次幂。 -/
theorem journey_cube (j : ℕ) (hc : ∃ J : Poly, J.Monic ∧ I=J^𝓹) :
    ∃ J : Poly, J.Monic ∧ newMod I j=J^𝓹 := by
  obtain ⟨J,hj,he⟩ := hc
  have hi : I.Monic := he.symm ▸ hj.pow 𝓹
  refine ⟨J*(I*fixedMod j),hj.mul (hi.mul (fixedMod_monic j)),?_⟩
  rw [newMod,advance,mul_pow,mul_pow,← he]

/-- 当前共同模数次数有界时，下一层低位与高位的总长度至多放大常数倍。 -/
theorem journey_growth (hi : I.Monic) (hr : I.natDegree ≤ R*𝓺^d)
    (hj : ((fixedMod j)^𝓹).natDegree+𝓹*(j+1) ≤ 𝓺^d) :
    (newMod I j).natDegree+newTop I j+1 ≤ ((1+5*𝓹)*R+2)*𝓺^d := by
  have hf := (fixedMod_monic j).pow 𝓹
  rw [newMod,advance,natDegree_mul hi.ne_zero ((hi.pow 𝓹).mul hf).ne_zero,
    natDegree_mul (hi.pow 𝓹).ne_zero hf.ne_zero,natDegree_pow I,newTop, add_mul _ 2,mul_assoc (1+5*𝓹) R,add_mul,one_mul,mul_assoc 5]
  have hz : 0 < 𝓺^d := by have := order_pos; positivity
  have := Nat.mul_le_mul_left 𝓹 hr
  omega

end
end OddGoldbach.Pattern.Unmarked

end CriticalJourneyGrowth

section CriticalJourney

/-!
# 任意固定次数细分的统一尺寸

先固定平移族大小、秩截断与层数。对给定的尺寸系数 B，逐层求
一个更大的系数 C。若初始总长度至多 B·𝓺^d，则 d≥C 且 T≥C·𝓺^d
保证全部几何要求。系数与目标多项式和总次数无关，所以可先固定
d 与 T，再按最终次数选择筛法和轨道参数。
-/

open Polynomial hiding wronskian
open Finset Filter
open scoped Classical

namespace OddGoldbach.Pattern.Unmarked

open Critical

noncomputable section

set_option maxHeartbeats 650000 in
/-- 所有起始模数共用的有限层次数预算。 -/
theorem journey_plan (j i q v B : ℕ) (hv : 1 ≤ v) (hq : 4*v ≤ q) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ {d T : ℕ}, C ≤ d → C*𝓺^d ≤ T →
      ((fixedMod j)^𝓹).natDegree+𝓹*(j+1) ≤ 𝓺^d →
      ∀ {N t : ℕ} {δ : ℝ} (p : Tune N t T v δ) (F : Poly),
      monicAt (N+1) F → OriginTail δ j → ∀ {M : Poly} {h : ℕ},
      M.Monic → Includes M d → (∃ I : Poly, I.Monic ∧ M=I^𝓹) →
      M.natDegree+h+1 ≤ B*𝓺^d → Journey p F q j d i M h := by
  induction i generalizing B with
  | zero =>
    refine ⟨1,le_rfl,?_⟩
    intro d T hd ht hj N t δ p F hf he M h hm hs hc hb
    rw [Journey]
    trivial
  | succ i ih =>
    -- R 控制当前共同模数，(1+5p)R+2 控制细分后的下一个矩形。
    obtain ⟨a,ha,ex⟩ := family_exists q (by omega)
    let R := B+𝓹*(a*B)
    obtain ⟨C,hC,next₀⟩ := ih ((1+5*𝓹)*R+2)
    let W := C+R+4*(1+2*q^2)*R
    have hw : C ≤ W := by unfold W; omega
    refine ⟨W,hC.trans hw,?_⟩
    intro d T hd ht hj N t δ p F hf he M h hm hs hc hb
    have hR : R*𝓺^d ≤ T :=
      (Nat.mul_le_mul_right _ (show R ≤ W by unfold W; omega)).trans ht
    have hT : 𝓺^d ≤ T := (Nat.le_mul_of_pos_left _ (hC.trans hw)).trans ht
    have hh : 0 < d := hC.trans (hw.trans hd)
    -- 先取仅依赖当前尺寸的预算 U，保证族的实际次数没有被公共 T 放大。
    let U := a*(M.natDegree+h+1)
    have hu : U ≤ a*B*𝓺^d := by
      rw [mul_assoc]
      exact Nat.mul_le_mul_left _ hb
    have ht' : U ≤ T := hu.trans ((Nat.mul_le_mul_right _ (show a*B ≤ R by
      unfold R; have := Cost.scaled (a*B); omega)).trans hR)
    have hp := p.bound
    obtain ⟨f⟩ := ex (h := h) hm hf (show a*(M.natDegree+h+1) ≤ U from le_rfl)
      (by have := Nat.mul_le_mul_left 𝓹 ht'; omega)
    let g := f.enlarge ht'
    have hg := g.monic_mod hm
    have hL : g.L.natDegree ≤ U := f.limit
    have hg' : g.modAll.natDegree+h ≤ R*𝓺^d := by
      rw [Family.modAll,natDegree_mul hm.ne_zero (g.fixed.pow _).ne_zero,natDegree_pow]
      unfold R
      rw [add_mul,mul_assoc 𝓹 (a*B)]
      have := Nat.mul_le_mul_left 𝓹 (hL.trans hu)
      omega
    have hg₀ : g.modAll.natDegree ≤ R*𝓺^d := by omega
    have hg₁ := hg'.trans hR
    -- 在 d 的选择中同时纳入安全率的常数，避免任何随目标次数变化的损失。
    have sz : 4*(1+2*q^2)*g.modAll.natDegree ≤ d*𝓺^d := by
      apply (Nat.mul_le_mul_left _ hg₀).trans
      rw [← mul_assoc]
      exact Nat.mul_le_mul_right _ ((show 4*(1+2*q^2)*R ≤ W by unfold W; omega).trans hd)
    obtain ⟨Z,hz,hz'⟩ := journey_root hg (show g.modAll.natDegree ≤ p.c by
      have := p.orbit; omega)
    have hc' := g.mod_cube hc
    rw [Journey]
    have := Cost.scaled (j+1)
    refine ⟨g,Z,⟨hf,hm,hs,hh,sz,hg₁,hc',hz,hz',hv,hq,by omega,by omega,he⟩,?_⟩
    obtain ⟨J,hJ,hnew⟩ := journey_cube j hc'
    have hn : (newMod g.modAll j).Monic := hnew.symm ▸ hJ.pow 𝓹
    have hs' : Includes (newMod g.modAll j) d := fun P hP =>
      ((hs P hP).trans (dvd_mul_right M (g.L^𝓹))).trans (dvd_mul_right _ _)
    exact next₀ (hw.trans hd) ((Nat.mul_le_mul_right _ hw).trans ht) hj p F hf he
      hn hs' ⟨J,hJ,hnew⟩ (journey_growth hg hg₀ hj)

/-- 在目标次数之前确定所有层共用的初始模数、截断与尺寸上界。 -/
theorem journey (j i q v : ℕ) (hv : 1 ≤ v) (hq : 4*v ≤ q) :
    ∃ (T d : ℕ) (M : Poly), M.Monic ∧ ∀ {N t : ℕ} {δ : ℝ}
    (p : Tune N t T v δ) (F : Poly), monicAt (N+1) F → OriginTail δ j →
      Journey p F q j d i M 0 := by
  obtain ⟨C,hC,he⟩ := journey_plan j i q v (2*𝓹+1) hv hq
  let d := C+(((fixedMod j)^𝓹).natDegree+𝓹*(j+1))
  have hd : C ≤ d := Nat.le_add_right _ _
  have hj : ((fixedMod j)^𝓹).natDegree+𝓹*(j+1) ≤ 𝓺^d := by
    exact (Nat.le_add_left _ C).trans ((show d < 2^d from Nat.lt_two_pow_self).le.trans
      (Nat.pow_le_pow_left order_gt_one _))
  obtain ⟨M,hm,hs,hc,hb⟩ := journey_start d
  refine ⟨C*𝓺^d,d,M,hm,?_⟩
  intro N t δ p F hf htail
  exact he hd le_rfl hj p F hf htail hm hs hc hb

end
end OddGoldbach.Pattern.Unmarked

end CriticalJourney

section PatternOriginGlobal

/-!
# 空标记的相对消去结论

先固定任意目标幂次 K，由统一参数定理锁定平移数 q。
随后给定充分大的筛比 Q，取 δ=Q⁻ᴷ，才选择迭代深度与秩截断。
全部首尾条件至此已有与原次数无关的上限，最后趋于无穷的是原次数。
结论相对于实际的粗糙点数，且对每一个首一目标 F 一致。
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

/-- 双侧粗糙、没有外部标记时，双莫比乌斯和有任意次幂的相对节省。 -/
theorem global_box (K : ℕ) (hK : 1 ≤ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ Q : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
      ∀ F : Poly, monicAt n F →
      |totalSign F (n/Q) (monics (n-1))| ≤
        C * (1/(Q:ℝ)^K) * (kept F (n/Q) (monics (n-1))).card := by
  obtain ⟨v,hv,hQ⟩ := tune K hK
  let q := 4*v
  have hq : 1 ≤ q := by unfold q; omega
  refine ⟨1+80*(q:ℝ)^2,by positivity,?_⟩
  filter_upwards [hQ,eventually_ge_atTop 1] with Q ht hpos
  have hδ : 0 < 1/(Q:ℝ)^K := by positivity
  -- 两个有限选择在给定 Q 后即可完成，未使用 F 或 n。
  obtain ⟨i,hi⟩ := depth_exists hq hδ
  obtain ⟨j,hj⟩ := (origin_tail hδ).exists
  obtain ⟨T,d,M,_,prod⟩ := journey j i q v hv le_rfl
  filter_upwards [ht T,eventually_ge_atTop 1] with n hp hn F hF
  obtain ⟨p⟩ := hp
  have hf : monicAt (n-1+1) F := by rwa [Nat.sub_add_cancel hn]
  exact (prod p F hf hj).finish hq hi

end

end OddGoldbach.Pattern.Unmarked

end PatternOriginGlobal

end

section

/-!
Adapted for arbitrary finite fields of odd order from
Conjectures.Goldbach.FfsumMass.FFFinal in CGandGameEngineLearner/goldbach-proofs,
commit 275fa8c, under the Apache License, Version 2.0.
The analytic argument follows Sihan Chen,
Critical polynomials and factorization patterns,
https://hexagonmath.org/2612.01695v1, CC BY 4.0.
-/

open OddCarrier
variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]


section FFFinal

/-!
# Adjacent degrees in odd characteristic
The reduction separates the large degree gap from the estimates
for empty marks, which hold over every finite field of odd characteristic.
-/

namespace OddGoldbach.Pattern.Degree.Assembly

theorem complete_of_rows (hrw : RowExtension) : Witnesses :=
  Unmarked.from_box_witness hrw Unmarked.global_box

theorem complete_three (h : 𝓹=3) : Witnesses :=
  complete_of_rows (rowExtension_three h)

end OddGoldbach.Pattern.Degree.Assembly

end FFFinal

end
