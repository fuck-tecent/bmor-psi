import Conjectures.Goldbach.AlreadSectorSlope.SectorSeparable
import Conjectures.Goldbach.AlreadSectorSlope.SectorStrictBand
import Mathlib.NumberTheory.Transcendental.Liouville.Basic
import Mathlib.Data.Finset.Prod

/-!
# 无理斜率附近的整数点间距

在纵坐标位于 [Y,2Y) 的整数点集中，用 Q = Y^(1+2η)/N 划分纵坐标区间。
奇数分支直接比较有理逼近与偏差估计。偶数分支再按偏差符号划分，
利用平方的近似关系消去共同主项。于是每个窗口和每个符号对应至多一个格点。

本文件给出 `odd_spacing` 与 `even_spacing`，所需的高度下界、偏差估计
和平方近似由调用方提供。
-/

/-!
## 低次无理代数斜率上的格点间隔

先将最小多项式整体清除分母，再用实代数无理数的刘维尔逼近界。
若代数次数不超过 d+1，则任意不同格点且纵向距离不超过 Q 时，
坐标差 Δu−aΔv 的绝对值至少为 c/Q^d。其中 c>0 与格点无关。
-/

namespace Conjectures.Goldbach.SectorPacking.Newton

open Polynomial Filter

namespace Spacing

/-- 不增加次数地把代数数的最小多项式转换为整系数方程。 -/
theorem integral_equation {a : ℝ} (halg : IsAlgebraic ℚ a) :
    ∃ p : ℤ[X], p ≠ 0 ∧ (p.map (algebraMap ℤ ℝ)).eval a = 0 ∧
      p.natDegree ≤ (minpoly ℚ a).natDegree := by
  -- 清分母只乘一个非零常数。利用整数到有理数的嵌入，在有理数域中验证非零性。
  obtain ⟨p,b,hb,hp⟩ := Elimination.clear (R := ℤ) (minpoly ℚ a)
  have hinj : Function.Injective (algebraMap ℤ ℚ) := IsFractionRing.injective ℤ ℚ
  have hm : algebraMap ℤ ℚ b ≠ 0 := (map_ne_zero_iff _ hinj).mpr hb
  refine ⟨p,?_,?_,?_⟩
  · intro h
    rw [h,Polynomial.map_zero] at hp
    exact mul_ne_zero (Polynomial.C_ne_zero.mpr hm) (minpoly.ne_zero halg.isIntegral) hp.symm
  -- 经由有理数再到实数的嵌入与直接嵌入相同，故代入 a 后仍然为零。
  · have he : p.map (algebraMap ℤ ℝ) = (p.map (algebraMap ℤ ℚ)).map (algebraMap ℚ ℝ) := by
      rw [Polynomial.map_map]
      exact congrArg (fun f : ℤ →+* ℝ => p.map f) (Subsingleton.elim _ _)
    rw [he,hp,eval_map_algebraMap,map_mul,minpoly.aeval,mul_zero]
  · rw [← natDegree_map_eq_of_injective hinj p,hp]
    exact natDegree_C_mul_le _ _

/-- 以一个整数分母的上界 Q 表示的刘维尔间隔。
分母为零的边界情形用非零整数绝对值至少为一处理。 -/
theorem liouville {a : ℝ} (ha : Irrational a) (halg : IsAlgebraic ℚ a)
    (d : ℕ) (hd : (minpoly ℚ a).natDegree ≤ d+1) :
    ∃ c : ℝ, 0 < c ∧ ∀ (Q : ℝ), 1 ≤ Q → ∀ u v : ℤ,
      0 ≤ v → (v:ℝ) ≤ Q → (u ≠ 0 ∨ v ≠ 0) →
      c ≤ Q^d * |(u:ℝ)-a*v| := by
  obtain ⟨p,hp,hr,hdeg⟩ := integral_equation halg
  obtain ⟨A,hA,h⟩ := Liouville.exists_pos_real_of_irrational_root ha hp hr
  refine ⟨min 1 (1/A),lt_min one_pos (by positivity),?_⟩
  intro Q hQ u v hv hv' hne
  -- 若分母为零，两个格点之差落在水平方向，直接使用非零整数的绝对值下界。
  rcases hv.eq_or_lt with hzero|hpos
  · subst v
    simp only [Int.cast_zero,mul_zero,sub_zero,ne_eq,not_true_eq_false,or_false] at hne ⊢
    have hu : 1 ≤ |(u:ℝ)| := by exact_mod_cast Int.one_le_abs hne
    exact (min_le_left _ _).trans (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hQ) hu)
  · -- 把正整数 v 写成 n+1，使用有理逼近的标准版本。
    obtain ⟨n,hn⟩ : ∃ n : ℕ, (v:ℝ) = n+1 := by
      refine ⟨v.toNat-1,?_⟩
      exact_mod_cast (show v = ((v.toNat-1:ℕ):ℤ)+1 by omega)
    have h₀ := h u n
    rw [← hn] at h₀
    have h₁ : 1 ≤ (v:ℝ) := by exact_mod_cast (show (1:ℤ) ≤ v by omega)
    have hv₀ : 0 < (v:ℝ) := zero_lt_one.trans_le h₁
    -- 消去一个分母因子，剩余的 d 次幂用 Q^d 放大。
    have he : (v:ℝ)*|a-(u:ℝ)/v| = |(u:ℝ)-a*v| := by
      rw [abs_sub_comm,← abs_of_pos hv₀,← abs_mul,abs_of_pos hv₀,mul_sub,
        mul_div_cancel₀ _ hv₀.ne',mul_comm (v:ℝ)]
    refine (min_le_right _ _).trans ((div_le_iff₀ hA).mpr ?_)
    calc
      (1:ℝ) ≤ (v:ℝ)^p.natDegree * (|a-(u:ℝ)/v| * A) := h₀
      _ ≤ (v:ℝ)^(d+1) * (|a-(u:ℝ)/v| * A) := mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ h₁ (hdeg.trans hd)) (by positivity)
      _ = (v:ℝ)^d * |(u:ℝ)-a*v| * A := by rw [← he,pow_succ]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hv₀.le hv' _) (abs_nonneg _)) hA.le

/-- 两个格点各自到同一仿射直线的有符号偏差。 -/
noncomputable def offset (a b : ℝ) (z : Pt) : ℝ := (z.1:ℝ)-a*z.2-b

/-- 对同一直线的两个偏差作差，平移常数 b 消掉，间隔常数不受其影响。 -/
theorem offset_gap {a : ℝ} (ha : Irrational a) (halg : IsAlgebraic ℚ a)
    (d : ℕ) (hd : (minpoly ℚ a).natDegree ≤ d+1) :
    ∃ c : ℝ, 0 < c ∧ ∀ b Q : ℝ, 1 ≤ Q → ∀ z w : Pt, z ≠ w →
      (z.2:ℝ) ≤ w.2 → (w.2:ℝ)-z.2 ≤ Q →
      c ≤ Q^d * |offset a b w-offset a b z| := by
  obtain ⟨c,hc,h⟩ := liouville ha halg d hd
  refine ⟨c,hc,?_⟩
  intro b Q hQ z w hne hle hgap
  -- 按纵坐标排好顺序后，纵向差为非负整数，两个坐标差不能同时为零。
  have hv : z.2 ≤ w.2 := by exact_mod_cast hle
  have hn : w.1-z.1 ≠ 0 ∨ w.2-z.2 ≠ 0 := by
    by_contra! he
    exact hne (Prod.ext (sub_eq_zero.mp he.1).symm (sub_eq_zero.mp he.2).symm)
  have huv := h Q hQ _ _ (sub_nonneg.mpr hv) (by exact_mod_cast hgap) hn
  push_cast at huv
  -- 同一条直线上的平移量 b 在偏差之差中消去。
  rw [show offset a b w-offset a b z = ((w.1:ℝ)-z.1)-a*((w.2:ℝ)-z.2) by unfold offset; ring]
  exact huv

end Spacing
end Conjectures.Goldbach.SectorPacking.Newton

/-!
## 以纵向窗口和偏差符号计数

取 Q=Y^(1+2η)/N，把每个点标记为有符号偏差所在的半平面及纵坐标所处的
长度为 Q 的窗口。若同侧的不同点之间距离大于 Q，则标签在点集上单射。
-/

namespace Conjectures.Goldbach.SectorPacking.Newton

open Polynomial Filter

namespace Spacing

/-- 临界间距 Q。 -/
noncomputable def gap (Y N η : ℝ) : ℝ := Y^(1+2*η)/N

/-- 小值域条件保证窗口长度至少为一。 -/
theorem gap_ge_one {Y N η : ℝ} (hy : 1 ≤ Y) (hn : 1 ≤ N) (he : 0 < η) (h : N ≤ Y^(1+η)) :
    1 ≤ gap Y N η := by
  have hp : 0 < N := zero_lt_one.trans_le hn
  rw [gap,le_div_iff₀ hp,one_mul]
  exact h.trans (Real.rpow_le_rpow_of_exponent_le hy (by linarith))

/-- 对同号且纵坐标相距至多 Q 的点作排除后，用整数窗口编码给出计数。 -/
theorem count_windows (T : Finset Pt) (s : Pt → ℝ) {Y Q : ℝ} (hy : 0 < Y) (hq : 0 < Q)
    (hband : ∀ z ∈ T, Y ≤ (z.2:ℝ) ∧ (z.2:ℝ) < 2*Y)
    (hsep : ∀ z ∈ T, ∀ w ∈ T, z ≠ w → (z.2:ℝ) ≤ w.2 →
      (w.2:ℝ)-z.2 ≤ Q → 0 ≤ s z*s w → False) :
    (T.card:ℝ) ≤ 2*(2*Y/Q+1) := by
  classical
  -- 编号由半平面和纵坐标两部分组成。为零的偏差一律归入非负侧。
  let i := fun z : Pt => ⌊(z.2:ℝ)/Q⌋₊
  let f := fun z : Pt => (decide (0 ≤ s z),i z)
  let n := ⌊2*Y/Q⌋₊+1
  have hf (z : Pt) (hz : z ∈ T) (w : Pt) (hw : w ∈ T) (h : f z = f w)
      (hle : (z.2:ℝ) ≤ w.2) : z = w := by
    -- 先从编号相等恢复两个偏差同号，再从同一个取整值恢复纵坐标间距上界。
    have hs : (0 ≤ s z) ↔ (0 ≤ s w) := by
      have hh : decide (0 ≤ s z) = decide (0 ≤ s w) := congrArg Prod.fst h
      simpa using hh
    have he : i z = i w := congrArg Prod.snd h
    have hv : (i z:ℝ) ≤ (z.2:ℝ)/Q :=
      Nat.floor_le (div_nonneg (hy.le.trans (hband z hz).1) hq.le)
    have hu : (w.2:ℝ)/Q < (i w:ℝ)+1 := Nat.lt_floor_add_one _
    rw [← he] at hu
    have hgap : (w.2:ℝ)-z.2 ≤ Q := by
      have h' : (w.2:ℝ)/Q-(z.2:ℝ)/Q ≤ 1 := by linarith
      rw [← sub_div,div_le_iff₀ hq,one_mul] at h'
      exact h'
    -- 若两点不同，间距排除条件给出矛盾。这也涵盖纵坐标相同的情形。
    by_contra hne
    apply hsep z hz w hw hne hle hgap
    by_cases hx : 0 ≤ s z
    · exact mul_nonneg hx (hs.mp hx)
    · exact mul_nonneg_of_nonpos_of_nonpos (not_le.mp hx).le (not_le.mp (mt hs.mpr hx)).le
  -- 互换两点使纵坐标有序，便得到编号映射在整个点集上的单射性。
  have hinj : Set.InjOn f ↑T := by
    intro z hz w hw he
    rcases le_total (z.2:ℝ) (w.2:ℝ) with h|h
    · exact hf z hz w hw he h
    · exact (hf w hw z hz he.symm h).symm
  -- 每个符号的窗口编号都严格小于 n，用有限集合的直积计数。
  have hsub : T.image f ⊆ (Finset.univ : Finset Bool) ×ˢ Finset.range n := by
    intro b hb
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hb
    refine Finset.mem_product.mpr ⟨Finset.mem_univ _,Finset.mem_range.mpr (Nat.lt_succ_of_le ?_)⟩
    exact Nat.floor_le_floor (div_le_div_of_nonneg_right (hband z hz).2.le hq.le)
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn hinj,Finset.card_product,Finset.card_univ,
    Fintype.card_bool,Finset.card_range] at hcard
  -- 从自然数点数转回实数上界，放松最后一个窗口端点的取整。
  have h₁ : (T.card:ℝ) ≤ 2*(n:ℝ) := by exact_mod_cast hcard
  refine h₁.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  rw [show n = _+1 from rfl,Nat.cast_add,Nat.cast_one]
  exact add_le_add (Nat.floor_le (by positivity)) le_rfl

/-- 把窗口总数整理成所需的 N·Y^(−2η) 上界。
高度条件用于吸收至多两个边界窗口。 -/
theorem window_bound {Y N η C n : ℝ} (hy : 1 ≤ Y) (hn : 1 ≤ N) (he : 0 < η)
    (hheight : Y^(12*η) ≤ C*N)
    (h : n ≤ 2*(2*Y/gap Y N η+1)) : n ≤ (4+2*C)*N*Y^(-(2*η)) := by
  have hp := zero_lt_one.trans_le hy
  have hn' := zero_lt_one.trans_le hn
  -- 高度下界比吸收常数项所需的 2η 更强，可覆盖两个半平面的边界窗口。
  have h₀ : 1 ≤ C*N*Y^(-(2*η)) := by
    rw [Real.rpow_neg hp.le,← div_eq_mul_inv,le_div_iff₀ (by positivity),one_mul]
    exact (Real.rpow_le_rpow_of_exponent_le hy (by linarith : 2*η ≤ 12*η)).trans hheight
  have heq : 2*Y/gap Y N η = 2*N*Y^(-(2*η)) := by
    rw [gap,Real.rpow_add hp,Real.rpow_one,Real.rpow_neg hp.le]
    field_simp
  rw [heq] at h
  linarith only [h,h₀]

/-- 固定低阶幂上界与较高阶幂下界在大尺度上不可能同时成立。 -/
theorem reject_small {η C c : ℝ} (hc : 0 < c) (hC : 0 < C)
    (D e : ℝ) (h : e < 12*η) :
    ∀ᶠ Y : ℝ in atTop, ∀ N : ℝ, Y^(12*η) ≤ C*N → c*N ≤ D*Y^e → False := by
  -- 先让两个幂的比值超过全部固定常数，使阈值不依赖于 N。
  have ht := (tendsto_rpow_atTop (sub_pos.mpr h)).eventually (eventually_gt_atTop (C*D/c))
  filter_upwards [ht,eventually_gt_atTop (0:ℝ)] with Y hY hp N hN hsmall
  have h₁ := (div_lt_iff₀ hc).mp hY
  -- 乘回较低次幂，再用对 N 的两条相反方向的估计推出矛盾。
  have h₂ := mul_lt_mul_of_pos_right h₁ (Real.rpow_pos_of_pos hp e)
  rw [mul_right_comm (Y^(12*η-e)) c,← Real.rpow_add hp,sub_add_cancel] at h₂
  linarith only [h₂,mul_le_mul_of_nonneg_left hN hc.le,
      mul_le_mul_of_nonneg_left hsmall hC.le]

end Spacing
end Conjectures.Goldbach.SectorPacking.Newton

/-!
## 奇数总次数时的无理斜率计数

若偏差至多为 C·N·Y^(−2+η)，且最小多项式次数至多为三，
则同一长度 Q 的窗口里出现两个不同格点会推出 N≪Y^(5η)。
这与预先得到的 Y^(12η)≪N 相冲突。
-/

namespace Conjectures.Goldbach.SectorPacking.Newton

open Polynomial Filter

namespace Spacing

/-- 对三个及以下的代数次数，竖直间距小于 Q 时会得到 N 的低次幂上界。 -/
theorem odd_penalty {c C N Y η s : ℝ} (hn : 0 < N) (hy : 0 < Y)
    (hlow : c ≤ (gap Y N η)^2*s) (hup : s ≤ 2*C*N*Y^(-2+η)) :
    c*N ≤ 2*C*Y^(5*η) := by
  -- 把 1/Q² 间隔与偏差上界相比，乘回 N 后高度的指数为 2(1+2η)−2+η。
  have h := hlow.trans (mul_le_mul_of_nonneg_left hup (sq_nonneg _))
  refine (mul_le_mul_of_nonneg_right h hn.le).trans_eq ?_
  rw [gap,div_pow,← Real.rpow_mul_natCast hy.le]
  calc
    _ = 2*C*(Y^((1+2*η)*(2:ℕ))*Y^(-2+η)) := by field_simp
    _ = _ := by rw [← Real.rpow_add hy]; congr 2; push_cast; ring

end Spacing

open Spacing

/-- 代数次数至多为三的无理斜率，若偏差有奇数分支的小量估计，
则倍增带内的点数为 O(N·Y^(−2η))。 -/
theorem odd_spacing (a b C η : ℝ) (ha : Irrational a) (halg : IsAlgebraic ℚ a)
    (hd : (minpoly ℚ a).natDegree ≤ 3) (hC : 0 < C) (hη : 0 < η) (_hη' : η < 1/10) :
    ∃ C' Y₀ : ℝ, 0 < C' ∧ 1 ≤ Y₀ ∧ ∀ (N Y : ℝ) (T : Finset Pt),
      1 ≤ N → Y₀ ≤ Y → Y^(12*η) ≤ C*N → N ≤ Y^(1+η) →
      (∀ z ∈ T, Y ≤ (z.2:ℝ) ∧ (z.2:ℝ) < 2*Y ∧
        |(z.1:ℝ)-a*z.2-b| ≤ C*N*Y^(-2+η)) →
      (T.card:ℝ) ≤ C'*N*Y^(-(2*η)) := by
  -- 间距常数只依赖斜率。再排除高度损失 5η，得到统一的盒尺度起点。
  obtain ⟨c,hc,hgap⟩ := offset_gap ha halg 2 hd
  obtain ⟨V,hV⟩ := eventually_atTop.mp
    (reject_small hc hC (2*C) (5*η) (η := η) (by linarith))
  refine ⟨4+2*C,max 1 V,by positivity,le_max_left _ _,?_⟩
  intro N Y T hn hy hheight hsize ht
  have hY := (le_max_left _ _).trans hy
  have hV' := (le_max_right _ _).trans hy
  have hp := zero_lt_one.trans_le hY
  have hq := gap_ge_one hY hn hη hsize
  -- 每个偏差符号和纵向窗口内至多一点。奇数分支实际上无需偏差同号。
  refine window_bound hY hn hη hheight (count_windows T (offset a b) hp
    (zero_lt_one.trans_le hq) (fun z hz => ⟨(ht z hz).1,(ht z hz).2.1⟩) ?_)
  intro z hz w hw hne hle hclose _
  -- 两个偏差作差至多为各自上界之和。
  have hu : |offset a b w-offset a b z| ≤ 2*C*N*Y^(-2+η) := by
    apply (abs_sub _ _).trans
    exact (add_le_add (ht w hw).2.2 (ht z hz).2.2).trans_eq (by ring)
  have hl := hgap b _ hq z w hne hle hclose
  exact hV Y hV' N hheight (odd_penalty (zero_lt_one.trans_le hn) hp hl hu)

end Conjectures.Goldbach.SectorPacking.Newton

/-!
## 偶数分支中的平方差估计

对同号偏差 s,t 以及纵坐标 v≤w，先把 t·w 换成 t·v，利用
|t|Y 的上界和 w−v 的窗口限制控制变化。两点上的平方近似
及同号条件于是给出 Y²|t−s|² 的上界。
-/

namespace Conjectures.Goldbach.SectorPacking.Newton

open Polynomial Filter

namespace Spacing

/-- 长度不超过 Q 的区间使 N² Y^(2η) 乘以其长度至多为 N Y^(5η)·Y。 -/
theorem short_interval {N Y η d : ℝ} (hn : 0 < N) (hy : 1 ≤ Y) (he : 0 < η)
    (hd : d ≤ gap Y N η) :
    N^2*Y^(2*η)*d ≤ N*Y^(5*η)*Y := by
  have hp := zero_lt_one.trans_le hy
  refine (mul_le_mul_of_nonneg_left hd (by positivity)).trans ?_
  calc
    _ = N*Y^(2*η+(1+2*η)) := by rw [gap,Real.rpow_add hp (2*η) (1+2*η)]; field_simp
    _ ≤ N*Y^(5*η+1) := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hy (by linarith)) hn.le
    _ = _ := by rw [Real.rpow_add hp,Real.rpow_one,mul_assoc]

/-- 两端的纵坐标改为共同的较小者时，平方项的变化量。 -/
theorem square_move {t v w C N Y η : ℝ} (hn : 0 < N) (hy : 1 ≤ Y) (he : 0 < η)
    (hv : Y ≤ v) (hw : w < 2*Y) (hle : v ≤ w) (hd : w-v ≤ gap Y N η)
    (ht : |t| * Y ≤ C*N*Y^η) :
    |(t*w)^2-(t*v)^2| * Y ≤ 4*C^2*(N*Y^(5*η)*Y) := by
  have hp := zero_lt_one.trans_le hy
  have hdiff : 0 ≤ w-v := sub_nonneg.mpr hle
  have hadd : 0 ≤ w+v := by linarith
  have hsum : w+v ≤ 4*Y := by linarith
  -- 先把给定的 |t|Y 上界平方。分解 w²−v² 后，和因子用 4Y 控制。
  have ht' := pow_le_pow_left₀ (show 0 ≤ |t| * Y by positivity) ht 2
  calc
    _ = t^2*(w+v)*(w-v)*Y := by
      rw [show (t*w)^2-(t*v)^2 = t^2*(w+v)*(w-v) by ring,abs_of_nonneg (by positivity)]
    _ ≤ t^2*(4*Y)*(w-v)*Y := by gcongr
    _ = 4*(|t| * Y)^2*(w-v) := by rw [mul_pow (|t|),sq_abs]; ring
    _ ≤ 4*(C*N*Y^η)^2*(w-v) := by gcongr
    -- 剩余距离 w−v 至多为 Q，代入后一个 N 被窗口长度中的分母消去。
    _ = 4*C^2*(N^2*Y^(2*η)*(w-v)) := by
      rw [mul_pow,mul_pow,← Real.rpow_mul_natCast hp.le]
      push_cast
      rw [mul_comm η]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (short_interval hn hy he hd) (by positivity)

/-- 两个实数同号时，它们的平方差的绝对值至少为差的平方。 -/
theorem square_sign {s t : ℝ} (h : 0 ≤ s*t) :
    (t-s)^2 ≤ |t^2-s^2| := by
  have h₁ : (t-s)^2 ≤ (t+s)^2 := by nlinarith
  have h₂ : |t-s| ≤ |t+s| := by
    apply le_of_sq_le_sq _ (abs_nonneg _)
    rwa [sq_abs,sq_abs]
  rw [show t^2-s^2=(t-s)*(t+s) by ring,abs_mul,← sq_abs (t-s),sq]
  exact mul_le_mul_of_nonneg_left h₂ (abs_nonneg _)

/-- 同号偏差的平方间隔。A(v)、A(w) 的差只按给定的连续性估计控制。 -/
theorem even_difference {s t v w C N Y η U V : ℝ} (hn : 0 < N) (hy : 1 ≤ Y) (he : 0 < η)
    (hc : 0 < C) (hv : Y ≤ v) (hw : w < 2*Y) (hle : v ≤ w)
    (hd : w-v ≤ gap Y N η) (hsign : 0 ≤ s*t)
    (ht : |t| * Y ≤ C*N*Y^η) (hu : |(s*v)^2+U| ≤ C*N*Y^(5*η))
    (hv' : |(t*w)^2+V| ≤ C*N*Y^(5*η))
    (ha : |U-V| * Y ≤ C*N^2*Y^(2*η)*|w-v|) :
    Y^2*|t-s|^2 ≤ (4*C^2+3*C)*N*Y^(5*η) := by
  have hp := zero_lt_one.trans_le hy
  -- 缩到同一个纵坐标 v，分别估计坐标变动及辅助函数变动带来的误差。
  have hmove := square_move hn hy he hv hw hle hd ht
  rw [abs_of_nonneg (sub_nonneg.mpr hle)] at ha
  have hA : |U-V| * Y ≤ C*(N*Y^(5*η)*Y) :=
    ha.trans ((le_of_eq (by ring)).trans
      (mul_le_mul_of_nonneg_left (short_interval hn hy he hd) hc.le))
  -- 两点的平方近似相减，依赖纵坐标的主项只剩 U−V。
  have hdiff : |(t*w)^2-(s*v)^2| ≤ 2*(C*N*Y^(5*η))+|U-V| := by
    rw [show (t*w)^2-(s*v)^2 = ((t*w)^2+V-((s*v)^2+U))+(U-V) by ring]
    apply (abs_add_le _ _).trans
    exact add_le_add ((abs_sub _ _).trans ((add_le_add hv' hu).trans_eq (by ring))) le_rfl
  -- 同号条件用于这一步。先用 v≥Y 缩小系数，再以平方差控制差的平方。
  have hs : Y^2*|t-s|^2 ≤ |(t*v)^2-(s*v)^2| := by
    rw [sq_abs]
    calc
      _ ≤ v^2*(t-s)^2 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp.le hv _) (sq_nonneg _)
      _ = (t*v-s*v)^2 := by ring
      _ ≤ _ := square_sign (by rw [show s*v*(t*v) = s*t*v^2 by ring]; positivity)
  -- 插入 (tw)² 进行拆分，同时乘上 Y 以配合两条误差不等式。
  have hsplit : |(t*v)^2-(s*v)^2| ≤ |(t*w)^2-(t*v)^2| + |(t*w)^2-(s*v)^2| := by
    rw [abs_sub_comm ((t*w)^2) ((t*v)^2)]
    rw [show (t*v)^2-(s*v)^2 = ((t*v)^2-(t*w)^2)+((t*w)^2-(s*v)^2) by ring]
    exact abs_add_le _ _
  apply (mul_le_mul_iff_left₀ hp).mp
  have hm := mul_le_mul_of_nonneg_right (hs.trans (hsplit.trans (add_le_add le_rfl hdiff))) hp.le
  linarith only [hm,hmove,hA]

/-- 用二次无理数的 c/Q 间隔与平方间隔上界合并，导出 N≪Y^(9η)。 -/
theorem even_penalty {c C N Y η s : ℝ} (hn : 0 < N) (hy : 0 < Y) (hc : 0 < c)
    (hlow : c ≤ gap Y N η*s) (hup : Y^2*s^2 ≤ C*N*Y^(5*η)) :
    c^2*N ≤ C*Y^(9*η) := by
  -- 把刘维尔间隔平方并乘以 N。Q² 中的 Y² 正好与偏差平方的系数匹配。
  have h := pow_le_pow_left₀ hc.le hlow 2
  calc
    _ ≤ (gap Y N η*s)^2*N := mul_le_mul_of_nonneg_right h hn.le
    _ = (Y^(4*η)/N)*(Y^2*s^2) := by
      rw [gap,Real.rpow_add hy,Real.rpow_one,show 4*η = 2*η*(2:ℕ) by push_cast; ring,
        Real.rpow_mul_natCast hy.le]
      field_simp
    _ ≤ (Y^(4*η)/N)*(C*N*Y^(5*η)) := mul_le_mul_of_nonneg_left hup (by positivity)
    _ = _ := by
      rw [show 9*η = 4*η+5*η by ring,Real.rpow_add hy]
      field_simp

end Spacing
end Conjectures.Goldbach.SectorPacking.Newton

/-!
## 偶数总次数时的二次无理斜率计数

同一半平面上两个不同小值点若落入同一窗口，平方差估计与无理间隔
共同迫使 N 至多为 Y^(9η) 的常数倍。由预设的 Y^(12η) 下界排除这一可能。
-/

namespace Conjectures.Goldbach.SectorPacking.Newton

open Filter Spacing

/-- 二次无理斜率，若偏差及平方偏差满足给定估计，则整数点数为 O(N·Y^(−2η))。 -/
theorem even_spacing (a b C η : ℝ) (ha : Irrational a) (halg : IsAlgebraic ℚ a)
    (hd : (minpoly ℚ a).natDegree ≤ 2) (hC : 0 < C) (hη : 0 < η) (_hη' : η < 1/10) :
    ∃ C' Y₀ : ℝ, 0 < C' ∧ 1 ≤ Y₀ ∧ ∀ (N Y : ℝ) (T : Finset Pt) (A : ℝ → ℝ),
      1 ≤ N → Y₀ ≤ Y → Y^(12*η) ≤ C*N → N ≤ Y^(1+η) →
      (∀ z ∈ T, Y ≤ (z.2:ℝ) ∧ (z.2:ℝ) < 2*Y ∧
        |(z.1:ℝ)-a*z.2-b| * Y ≤ C*N*Y^η ∧
        |(((z.1:ℝ)-a*z.2-b)*z.2)^2+A z.2| ≤ C*N*Y^(5*η)) →
      (∀ z ∈ T, ∀ w ∈ T, (z.2:ℝ) ≤ w.2 →
        |A z.2-A w.2| * Y ≤ C*N^2*Y^(2*η)*|(w.2:ℝ)-z.2|) →
      (T.card:ℝ) ≤ C'*N*Y^(-(2*η)) := by
  -- 二次无理数给一次倒数间隔，平方后对应 9η 的高度损失，仍小于 12η。
  obtain ⟨c,hc,hgap⟩ := offset_gap ha halg 1 hd
  obtain ⟨V,hV⟩ := eventually_atTop.mp
    (reject_small (pow_pos hc 2) hC (4*C^2+3*C) (9*η) (η := η) (by linarith))
  refine ⟨4+2*C,max 1 V,by positivity,le_max_left _ _,?_⟩
  intro N Y T A hn hy hheight hsize ht hA
  have hY := (le_max_left _ _).trans hy
  have hV' := (le_max_right _ _).trans hy
  have hp := zero_lt_one.trans_le hY
  have hn' := zero_lt_one.trans_le hn
  have hq := gap_ge_one hY hn hη hsize
  -- 首个编号分量保证偏差同号，因此可对同窗的两个不同点应用平方差估计。
  refine window_bound hY hn hη hheight (count_windows T (offset a b) hp
    (zero_lt_one.trans_le hq) (fun z hz => ⟨(ht z hz).1,(ht z hz).2.1⟩) ?_)
  intro z hz w hw hne hle hclose hsign
  have hl := hgap b _ hq z w hne hle hclose
  rw [pow_one] at hl
  obtain ⟨hz₀,_,_,hs⟩ := ht z hz
  obtain ⟨_,hw₁,ht',hu⟩ := ht w hw
  -- 平方差与代数间隔合并，得到已被高度下界排除的低次幂上界。
  have hb := even_difference hn' hY hη hC hz₀ hw₁ hle hclose hsign ht' hs hu (hA z hz w hw hle)
  exact hV Y hV' N hheight (even_penalty hn' hp hc hl hb)

end Conjectures.Goldbach.SectorPacking.Newton
