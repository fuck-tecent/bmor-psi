import Conjectures.Goldbach.FfsumMass.PatternProfile
import Conjectures.Goldbach.FfsumMass.PatternBad
import Conjectures.Goldbach.FfsumMass.PatternPolyTail
import Conjectures.Goldbach.FfsumMass.PatternSignedRows

section PatternRelabel

/-!
# 在次数不变的重标号下传递测试

以互异槽位组的嵌入为统一参数。所有标量权只读总次数；
取子集与其补集的操作都与嵌入交换，所以插入的未标记平方也不会读取标签。
-/

namespace FFSum.Pattern.Degree

open Finset
open scoped Classical

noncomputable section

variable {k : ℕ} {x z : Fin k ↪ Poly} {a g : Test Poly}

/-- 全部子集经过嵌入恰好成为像集合的全部子集。 -/
theorem relabel_subsets (x : Fin k ↪ Poly) (S : Finset (Fin k)) :
    (S.map x).powerset = S.powerset.map (mapEmbedding x).toEmbedding := by
  symm
  apply eq_of_subset_of_card_le
  · intro T hT
    obtain ⟨U,hu,rfl⟩ := mem_map.mp hT
    exact mem_powerset.mpr (map_subset_map.mpr (mem_powerset.mp hu))
  · simp only [card_powerset,card_map,le_refl]

/-- 总质量只读标号对应的次数。 -/
theorem relabel_mass (d : ℝ) (h : ∀ i, (x i).natDegree = (z i).natDegree)
    (S : Finset (Fin k)) :
    mass (normDeg d) (S.map x) = mass (normDeg d) (S.map z) := by
  rw [mass,mass,sum_map,sum_map]
  exact sum_congr rfl fun i _ => by rw [normDeg,normDeg,h i]

/-- 对每个因子施加共同的阈值不受重标号影响。 -/
theorem relabel_large (d u : ℝ) (h : ∀ i, (x i).natDegree = (z i).natDegree)
    (S : Finset (Fin k)) :
    Large (normDeg d) u (S.map x) ↔ Large (normDeg d) u (S.map z) := by
  simp only [Large,forall_mem_map,normDeg,h]

/-- 任意标量函数生成次数型权重。 -/
theorem scalar_degree (d : ℝ) (f : ℝ → ℝ) : ByDegree (scalar (normDeg d) f) := by
  intro k x z h S
  rw [scalar,scalar,sign,sign,card_map,card_map,relabel_mass d h]

/-- 逐点取绝对值和标量变换仍保持次数型。 -/
theorem ByDegree.comp (ha : ByDegree a) (f : ℝ → ℝ) : ByDegree (fun S => f (a S)) :=
  fun k x z h S => congrArg f (ha k x z h S)

/-- 在整个集合上施加阈值仍保持次数型。 -/
theorem ByDegree.keep (ha : ByDegree a) (d u : ℝ) : ByDegree (retain (normDeg d) u a) := by
  intro k x z h S
  rw [retain,retain,ha k x z h,relabel_large d u h]

/-- 无符号子集和保持次数型。 -/
theorem ByDegree.plain (ha : ByDegree a) : ByDegree (unsigned a) := by
  intro k x z h S
  rw [unsigned,unsigned,relabel_subsets,relabel_subsets,sum_map,sum_map]
  exact sum_congr rfl fun T _ => ha k x z h T

/-- 大集合的奇偶符号只由其基数给出。 -/
theorem ByDegree.twist (ha : ByDegree a) : ByDegree (fun S => sign S * a S) := by
  intro k x z h S
  dsimp only
  rw [ha k x z h,sign,sign,card_map,card_map]

/-- 在子集和中，对余部同时附加权重。 -/
theorem ByDegree.split (ha : ByDegree a) (hg : ByDegree g) :
    ByDegree (splitTest fun S T => a S * g T) := by
  intro k x z h S
  rw [splitTest,splitTest,relabel_subsets,relabel_subsets,sum_map,sum_map]
  refine sum_congr rfl fun T _ => ?_
  change a (T.map x) * g (S.map x \ T.map x) = a (T.map z) * g (S.map z \ T.map z)
  rw [← Finset.map_sdiff,← Finset.map_sdiff,ha k x z h,hg k x z h]

/-- 截断线性测试在任意标记区间均为次数型。 -/
theorem Z_degree (d a b : ℝ) : ByDegree (Z (normDeg d) a b) :=
  (scalar_degree d ((Set.Ico a b).indicator (ramp (1/2)))).plain.twist.comp (fun x => -x)

/-- 未标记平方是次数型测试。 -/
theorem sieve_degree (d H : ℝ) : ByDegree (sieve (normDeg d) H) :=
  (scalar_degree d (taper H)).plain.comp (fun x => x^2)

/-- 小标记端的光滑插入仍是次数型测试。 -/
theorem smoothed_degree (d l e u r : ℝ) : ByDegree (smoothed (normDeg d) l e u r) := by
  have hi : ByDegree (initialY (normDeg d) l e u id) :=
    (scalar_degree d ((Set.Ico l e).indicator (ramp (1/2)))).keep d u
  have hs := (hi.split (sieve_degree d (r/2))).twist.comp (fun x => -x)
  have he : smoothed (normDeg d) l e u r =
      (fun X => -(sign X * splitTest (fun S T =>
        initialY (normDeg d) l e u id S * sieve (normDeg d) (r/2) T) X)) := by
    funext X
    rw [smoothed,Pi.neg_apply,signed,liftedY,unsigned_expand]
    rfl
  rwa [he]

/-- 大标记端绝对主控量由奇偶和无符号子集和组成。 -/
theorem majorX_degree (d a b u : ℝ) : ByDegree (majorX (normDeg d) a b u) := by
  have ha : ByDegree (fun S => |coeff (normDeg d) a b S|) :=
    (scalar_degree d ((Set.Ico a b).indicator (ramp (1/2)))).comp (fun v : ℝ => |v|)
  apply ByDegree.keep
  intro k x z h S
  dsimp only
  rw [ha.plain k x z h,sign,sign,card_map,card_map]

end

end FFSum.Pattern.Degree

end PatternRelabel

section PatternGrowthMean

/-!
# 完整端点的颜色矩

把总次数因子拆到每个卷积因子上，逐一估计。这样得到的代价是粗糙比的
固定次幂，不含依赖总次数的额外因子。空样本在取加权系数时自动为零。
-/

namespace FFSum.Pattern.Degree

open Finset

noncomputable section

variable {y n C : ℕ} {g : Test Poly} {L : ℝ}

/-- 对系数乘以次数时的卷积乘法规则。 -/
theorem weight_conv (f g : ℕ → ℝ) (n : ℕ) :
    n * conv f g n =
      conv (fun i => i*f i) g n + conv (fun j => j*g j) f n := by
  rw [conv_comm (fun j => j*g j)]
  unfold conv
  rw [mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  dsimp only
  rw [Nat.cast_sub (Nat.le_of_lt_succ (mem_range.mp hi))]
  ring

/-- 卷积一端给定统一上界，另一端只需前缀和。 -/
theorem conv_pref_bound {f h : ℕ → ℝ} {B : ℝ}
    (hb : ∀ i ≤ n, f i ≤ B) (hh : ∀ i, 0 ≤ h i) :
    conv f h n ≤ B * pref h n := by
  rw [conv_comm,conv,pref,mul_sum]
  exact sum_le_sum fun i _ => by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (hb _ (Nat.sub_le _ _)) (hh _)

/-- 粗糙度带来的固定颜色数矩界。 -/
theorem colors_weighted (hy : 0 < y) (k n : ℕ) :
    n * mean y (colors k) n ≤ (k:ℝ)*(1+n/(y:ℝ))^k := by
  induction k generalizing n with
  | zero =>
    by_cases hn : n = 0
    · simp [hn]
    have hz : ∀ F ∈ modelSet y n, colors 0 (factors F) = 0 := by
      intro F hF
      have hh := nonempty_of_mass (model_good (Nat.pos_of_ne_zero hn) hF).2
      simp [colors,(card_pos.mpr hh).ne']
    rw [mean,sum_eq_zero hz,zero_div,mul_zero,Nat.cast_zero,zero_mul]
  | succ k ih =>
    let f := mean y (colors k)
    let h := mean y (fun _ => 1)
    let B : ℝ := 1+n/(y:ℝ)
    have hb : 0 ≤ B := by unfold B; positivity
    have hf : ∀ i, 0 ≤ f i := mean_nonneg y (fun _ => by unfold colors; positivity)
    have hh : ∀ i, 0 ≤ h i := mean_nonneg y (fun _ => zero_le_one)
    have hc : pref h n ≤ B :=
      (sum_le_sum fun _ _ => mean_const y _).trans (short_prefix_RS hy _)
    have he (i : ℕ) (hi : i ≤ n) : i*f i ≤ k*B^k := by
      refine (ih i).trans ?_
      unfold B
      gcongr
    have hm (i : ℕ) (hi : i ≤ n) : i*h i ≤ B := by
      by_cases hz : i = 0
      · simpa only [hz,Nat.cast_zero,zero_mul] using hb
      refine (mul_le_mul_of_nonneg_left ((mean_const y i).trans
        (R_crude hy (Nat.pos_of_ne_zero hz))) (Nat.cast_nonneg _)).trans ?_
      rw [mul_one_div]
      exact (div_le_div_of_nonneg_right (by exact_mod_cast hi) (by positivity)).trans
        (le_add_of_nonneg_left zero_le_one)
    have hu : mean y (colors (k+1)) n ≤ conv f h n := by
      rw [show colors (k+1) = splitTest (fun S _ => colors k S * 1) from
        funext (colors_succ k)]
      exact mean_conv (g := fun _ => 1) y n
        (fun _ => by unfold colors; positivity) (fun _ => zero_le_one)
    refine (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg _)).trans ?_
    rw [weight_conv]
    refine (add_le_add ((conv_pref_bound he hh).trans
      (mul_le_mul_of_nonneg_left hc (by positivity))) ((conv_pref_bound hm hf).trans
      (mul_le_mul_of_nonneg_left (colors_bound hy k n) hb))).trans_eq ?_
    rw [Nat.cast_succ,pow_succ]
    unfold B
    ring

/-- 允许任意符号的次数测试，其绝对值模型仍由颜色矩支配。 -/
theorem growth_model (hy : 0 < y) (hg : Growth C L g) (hl : 0 ≤ L) (n : ℕ) :
    model y n (fun S => |g S|) ≤ L*((C:ℝ)*(1+n/(y:ℝ))^C) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (colors_weighted hy C n) hl)
  rw [model_mean,mul_left_comm L,mean,mean,← mul_div_assoc L,mul_sum]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (sum_le_sum (fun _ _ => hg _))
    (by positivity)) (by positivity)

end

end FFSum.Pattern.Degree

end PatternGrowthMean

section PatternUniformBound

/-!
# 无符号模型均值和两种极限

在 A 足够大时，粗糙度 y 取 n/A 的下取整。单位主项、完整端平均和标记前缀
共同使用一个关于 A 的多项式。主项的筛误差由先选 A 来控制，剩余损失随后
由 n 趋于无穷来控制。
-/

namespace FFSum.Pattern.Degree

open Filter
open scoped Topology

noncomputable section

variable {A C n y D i : ℕ} {f : ℕ → ℝ} {ε : ℝ} {a g : Test Poly}

/-- 允许的系数常数随 A 平方增长。 -/
def amplitude (A : ℕ) : ℝ := (A:ℝ)^2

/-- 同时控制三处均值的多项式。 -/
def meanPrice (C A : ℕ) : ℝ :=
  2*A + amplitude A * (((C:ℝ)+1) * (1+2*A)^C)

/-- 均值预算是 A 的固定次多项式。 -/
theorem meanPrice_poly (C : ℕ) : PolyBound (meanPrice C) := by
  have h := (PolyBound.const 2).mul PolyBound.arg
  exact h.add ((PolyBound.arg.pow 2).mul
    ((PolyBound.const ((C:ℝ)+1)).mul (((PolyBound.const 1).add h).pow C)))

/-- 粗糙度换算后，欧拉积预算不大于二倍粗糙比。 -/
theorem meanPrice_euler (hA : 0 < A) (hy : 1 ≤ n/A) (hi : i ≤ n) (C : ℕ) :
    i * euler (n/A) ≤ meanPrice C A := by
  have hu := euler_pos (n/A)
  have hx : (i:ℝ) ≤ 2*A*(((n/A:ℕ):ℝ)+1) := by
    have ht : (i:ℝ) ≤ 2*A*((n/A:ℕ):ℝ) := by exact_mod_cast hi.trans (quotient_range hA hy)
    linarith
  refine (mul_le_mul_of_nonneg_right hx hu.le).trans ?_
  rw [mul_assoc,mul_comm (((n/A:ℕ):ℝ)+1)]
  refine (mul_le_of_le_one_right (by positivity) (euler_upper _)).trans ?_
  unfold meanPrice amplitude
  exact le_add_of_nonneg_right (by positivity)

/-- 两侧使用的共同粗糙比上界。 -/
theorem quotient_ratio (hA : 0 < A) (hy : 1 ≤ n/A) (hi : i ≤ n) :
    (i:ℝ)/((n/A:ℕ):ℝ) ≤ 2*A := by
  rw [div_le_iff₀ (by positivity : (0:ℝ) < (n/A:ℕ))]
  exact_mod_cast hi.trans (quotient_range hA hy)

/-- 标记前缀由均值预算控制。 -/
theorem meanPrice_mark (hA : 0 < A) (hy : 1 ≤ n/A) (hi : i ≤ n)
    (ha : Growth C (amplitude A) a) : markMean (n/A) i a ≤ meanPrice C A := by
  have hl : 0 ≤ amplitude A := sq_nonneg _
  have ht := quotient_ratio hA hy hi
  unfold meanPrice
  refine (markMean_le hy ha hl _).trans (le_trans ?_ (le_add_of_nonneg_left
    (by positivity : (0:ℝ) ≤ 2*A)))
  refine mul_le_mul_of_nonneg_left (le_trans ?_ (le_mul_of_one_le_left
    (by positivity) (by linarith : (1:ℝ) ≤ C+1))) hl
  gcongr

/-- 完整端绝对均值由同一预算控制。 -/
theorem meanPrice_model (hA : 0 < A) (hy : 1 ≤ n/A) (hi : i ≤ n)
    (hg : Growth C (amplitude A) g) :
    model (n/A) i (fun S => |g S|) ≤ meanPrice C A := by
  have hl : 0 ≤ amplitude A := sq_nonneg _
  have ht := quotient_ratio hA hy hi
  refine (growth_model hy hg hl _).trans ?_
  unfold meanPrice
  apply le_trans _ (le_add_of_nonneg_left (by positivity : (0:ℝ) ≤ 2*A))
  gcongr
  linarith

/-- 分块筛误差可由固定常数乘二进指数尾和控制。 -/
theorem rate_geometric :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ k : ℕ, sieveRate k ≤ M*(1/2)^k := by
  let B : ℝ := (4/3)*Real.exp (4*2)
  have hb : 0 ≤ B := by unfold B; positivity
  refine ⟨Real.exp B * B,by positivity,fun k => ?_⟩
  let E := B*(1/2:ℝ)^(2*k+2)
  have he : E ≤ B := mul_le_of_le_one_right hb (pow_le_one₀ (by norm_num) (by norm_num))
  have ht : E ≤ B*(1/2)^k := mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)) hb
  change Real.exp E * E ≤ _
  rw [mul_assoc (Real.exp B)]
  exact mul_le_mul (Real.exp_le_exp.mpr he) ht (by unfold E; positivity) (by positivity)

/-- 筛预算随 A 线性上升时，带任意固定多项式损失的筛误差最终任意小。 -/
theorem PolyBound.rate (hf : PolyBound f) (hd : 0 < D) (he : 0 < ε) :
    ∀ᶠ A : ℕ in atTop, f A * sieveRate (A/D) ≤ ε := by
  obtain ⟨M,hm,h⟩ := rate_geometric
  filter_upwards [(hf.mul (PolyBound.const M)).decay hd (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num) he] with A ha
  rw [abs_mul,abs_of_nonneg hm,mul_assoc] at ha
  exact (mul_le_mul (le_abs_self _) (h _) (rate_nonneg _) (abs_nonneg _)).trans ha

/-- 固定 A 后，大素点尾和也吸收任意固定多项式损失。 -/
theorem PolyBound.tail (hf : PolyBound f) (ha : 0 < A) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, f n * tail (n/A) ≤ ε := by
  filter_upwards [hf.decay ha (by norm_num : (0:ℝ) ≤ 1/3) (by norm_num) he] with n hn
  rw [div_pow,one_pow,← FFSum.Pattern.Degree.tail] at hn
  exact (mul_le_mul_of_nonneg_right (le_abs_self _) (tail_pos _).le).trans hn

end

end FFSum.Pattern.Degree

end PatternUniformBound

section PatternHalfRoom

/-!
# 半长余量的选择

给定 b < 1/2，选取一个整数 D 使 2b+40/D 不超过一。
当 A 至少为 D 时，取 k=⌊A/D⌋，这使粗糙筛的相对误差随 A 递减；
两个方向上的取整、额外首位和筛预算均由同一份余量容纳。
-/

namespace FFSum.Pattern.Degree

open Filter
open scoped Topology

noncomputable section

variable {n d j l y A D k : ℕ} {b : ℝ}

/-- 任意固定半长间隔可用一个整数分母控制。 -/
theorem half_denominator (hb : b < 1/2) :
    ∃ D : ℕ, 0 < D ∧ 2*b + 40/D ≤ 1 := by
  obtain ⟨D,hD⟩ := exists_nat_gt (40/(1-2*b))
  have hp : 0 < 1-2*b := by linarith
  have hd : (0:ℝ) < D := (div_pos (by norm_num) hp).trans hD
  refine ⟨D,by exact_mod_cast hd,?_⟩
  rw [← le_sub_iff_add_le',div_le_iff₀ hd]
  linarith only [(div_lt_iff₀ hp).mp hD]

/-- 任何一个端点可用的完整槽位数不超过 A。 -/
theorem factor_capacity (ha : 0 < A) (hd : d ≤ n) : d/(n/A+1) ≤ A := by
  refine (Nat.div_le_div_right hd).trans ?_
  have ht := Nat.lt_mul_div_succ n ha
  exact (Nat.le_of_lt ((Nat.div_lt_iff_lt_mul (Nat.succ_pos (n/A))).mpr ht))

/-- 除数预算与粗糙度之积不超过总次数的 D 分之一。 -/
theorem sieve_span (hd : 0 < D) (A n : ℕ) :
    ((A/D:ℕ):ℝ) * ((n/A:ℕ):ℝ) ≤ n/D := by
  rw [le_div_iff₀ (by positivity)]
  have h := (Nat.mul_le_mul_right (n/A) (Nat.mul_div_le A D)).trans (Nat.mul_div_le n A)
  have he : D*(A/D)*(n/A) = A/D*(n/A)*D := by ring
  rw [he] at h
  exact_mod_cast h

/-- 当预算参数和粗糙度都至少为一时，端点及取整损失由 40ky 吸收。 -/
theorem budget_reserve (hk : 1 ≤ k) (hy : 1 ≤ y) :
    2*(budget y k+1+y)+1 ≤ 40*(k*y) := by
  have hh : y ≤ k*y := Nat.le_mul_of_pos_left y hk
  unfold budget
  rw [mul_assoc,add_mul]
  omega

/-- 固定间隔的所有标记都能同时满足两个方向的半长度要求。 -/
theorem half_room (h : Adjacent n d j l) (hb : 0 ≤ b)
    (hd : 0 < D) (hs : 2*b+40/D ≤ 1) (ha : D ≤ A) (hy : 1 ≤ n/A) :
    2*(⌊b*d⌋₊ + budget (n/A) (A/D) + 1 + n/A) ≤ j := by
  have hk : 1 ≤ A/D := (Nat.le_div_iff_mul_le hd).mpr (by simpa)
  have ht := budget_reserve hk hy
  have hx := (Nat.floor_le (mul_nonneg hb (Nat.cast_nonneg d))).trans
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h.range.2.1) hb)
  have hp : 2*⌊b*d⌋₊ + 40*(A/D*(n/A)) ≤ n := by
    have hh := mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg (α := ℝ) n)
    have hu : 2*(⌊b*d⌋₊:ℝ) + 40*(((A/D:ℕ):ℝ) * ((n/A:ℕ):ℝ)) ≤ n := by
      rw [add_mul,one_mul,div_mul_eq_mul_div,mul_div_assoc] at hh
      linarith only [hx,hh,sieve_span hd A n]
    exact_mod_cast hu
  have hj := h.range.2.2.1
  omega

/-- 足够大的 A 时，筛误差满足有限比较中的单位上界。 -/
theorem rate_unit (hd : 0 < D) : ∀ᶠ A : ℕ in atTop, sieveRate (A/D) ≤ 1 := by
  simpa using (PolyBound.const 1).rate hd (by norm_num : (0:ℝ) < 1)

/-- 足够大的 n 时，模数单位修正落在小量区间。 -/
theorem tail_unit (ha : 0 < A) :
    ∀ᶠ n : ℕ in atTop, ((n:ℝ)+1)*tail (n/A) ≤ 1/8 :=
  (PolyBound.arg.add (PolyBound.const 1)).tail ha (by norm_num)

/-- 将所有半长条件合并为有限比较的统一预算。 -/
theorem fit_half (h : Adjacent n d j l) (hb : 0 ≤ b)
    (hd : 0 < D) (hs : 2*b+40/D ≤ 1) (ha : D ≤ A) (hy : 1 ≤ n/A)
    (ht : ((n:ℝ)+1)*tail (n/A) ≤ 1/8) (hk : sieveRate (A/D) ≤ 1) :
    Fit n (n/A) d j A (A/D) ⌊b*d⌋₊ := by
  have hA := hd.trans_le ha
  have hh := half_room h hb hd hs ha hy
  refine ⟨hy,Nat.div_le_self _ _,factor_capacity hA h.range.2.1,
    factor_capacity hA h.range.2.2.2.1,hh,?_,ht,hk⟩
  have := h.range
  omega

end

end FFSum.Pattern.Degree

end PatternHalfRoom

section PatternUnsignedFixed

/-!
# 具有固定半长间隔的统一无符号测试

任何固定间隔和固定颜色底数都可一次选定粗糙度比例 A，此后对所有足够大的 n
以及所有次数型权重同时得到所需误差。取整和单位修正在两种方向上已经统一。
-/

namespace FFSum.Pattern.Degree

open Filter
open scoped Topology

noncomputable section

variable {A C n d j l D : ℕ} {b ε : ℝ} {F : Poly} {a g : Test Poly}

/-- 在任一方向上，所有标记质量不超过 b 的无符号测试。 -/
def UnsignedControl (A C : ℕ) (b ε : ℝ) (w : Poly → ℝ) (Δ : Pairing Poly Poly) : Prop :=
  ∀ {a g : Test Poly}, Growth C (amplitude A) a → Growth C (amplitude A) g →
    ByDegree g → (∀ S, a S ≠ 0 → mass w S ≤ b) → |Δ (unsigned a) g| ≤ ε

/-- 统一有限预算下一个方向的估计。 -/
theorem sample_fixed (h : Adjacent n d j l) (hf : monicAt n F) (hn : 2 ≤ n)
    (hc : 1 ≤ C) (hb : 0 ≤ b) (hd : 0 < D) (hs : 2*b+40/D ≤ 1)
    (ha : D ≤ A) (hy : 1 ≤ n/A) (ht : ((n:ℝ)+1)*tail (n/A) ≤ 1/8)
    (hk : sieveRate (A/D) ≤ 1)
    (hr : 3*meanPrice C A^3*sieveRate (A/D) ≤ ε/2)
    (hm : comparisonLoss A C n (amplitude A) (meanPrice C A)*tail (n/A) ≤ ε/2)
    (hg₁ : Growth C (amplitude A) a) (hg₂ : Growth C (amplitude A) g)
    (hdeg : ByDegree g) (hu : ∀ S, a S ≠ 0 → mass (normDeg d) S ≤ b) :
    |sampleValue (n/A) n d j F (unsigned a) g -
      model (n/A) d (unsigned a) * model (n/A) j g| ≤ ε := by
  have hA := hd.trans_le ha
  have hpos : 0 < d := by have := h.range; omega
  exact (finite_comparison h hf (fit_half h hb hd hs ha hy ht hk)
    (cutoff_of_mass hpos hu _) hg₁ hg₂ hdeg (sq_nonneg _) hc
    (meanPrice_mark hA hy h.range.2.1 hg₁)
    (meanPrice_euler hA hy h.range.2.1 C)
    (meanPrice_model hA hy h.range.2.2.2.1 hg₂)).trans
      ((add_le_add hr hm).trans_eq (add_halves ε))

/-- 长短两个方向同时成立，误差不依赖 F 和次数型权重。 -/
theorem unsigned_fixed (hc : 1 ≤ C) (hb : 0 ≤ b) (hb' : b < 1/2) (he : 0 < ε) :
    ∀ᶠ A : ℕ in atTop, ∀ᶠ n : ℕ in atTop, ∀ F : Poly, monicAt n F →
      UnsignedControl A C b ε (normDeg n) (discrepancy (n/A) n F) ∧
      UnsignedControl A C b ε (normDeg (n-1:ℕ)) (discrepancy (n/A) n F).flip := by
  obtain ⟨D,hd,hs⟩ := half_denominator hb'
  have hp := (PolyBound.const 3).mul ((meanPrice_poly C).pow 3)
  filter_upwards [eventually_ge_atTop D,rate_unit hd,hp.rate hd (half_pos he)] with A ha hk hr
  have hA := hd.trans_le ha
  have hq := comparison_poly A C (amplitude A) (meanPrice C A)
  filter_upwards [eventually_ge_atTop 2,(quotient_atTop hA).eventually (eventually_ge_atTop 1),
    tail_unit hA,hq.tail hA (half_pos he)] with n hn hy ht hm F hf
  constructor
  · intro a g h₁ h₂ h₃ h₄
    have hx := sample_fixed (show Adjacent n n (n-1) 0 from Or.inl ⟨rfl,rfl,rfl⟩)
      hf hn hc hb hd hs ha hy ht hk hr hm h₁ h₂ h₃ h₄
    rw [sample_long] at hx
    exact hx
  · intro a g h₁ h₂ h₃ h₄
    have hx := sample_fixed (show Adjacent n (n-1) n 1 from Or.inr ⟨rfl,rfl,rfl⟩)
      hf hn hc hb hd hs ha hy ht hk hr hm h₁ h₂ h₃ h₄
    rw [sample_short,mul_comm (model _ _ _)] at hx
    exact hx

end

end FFSum.Pattern.Degree

end PatternUnsignedFixed

section PatternGrowthCore

/-!
# 次数权的基本代价

任意给定子集上，单位权的无符号或带符号和至多为二色权。
对平方标记使用八色系数界，展开后放宽成十六色权；
所有常数均独立于粗糙度和总次数。
-/

namespace FFSum.Pattern.Degree

open Finset
open scoped Classical

noncomputable section

variable {C D : ℕ} {L M a b r : ℝ} {f g : Test Poly} {w : Poly → ℝ}

/-- 颜色数非零时，每个支撑的颜色权至少为一。 -/
theorem color_one (hc : 1 ≤ C) (X : Finset Poly) : 1 ≤ colors C X :=
  one_le_pow₀ (by exact_mod_cast hc)

/-- 放宽颜色数和前因子。 -/
theorem Growth.enlarge (hf : Growth C L f) (hl : 0 ≤ L) (hc : C ≤ D) (hm : L ≤ M) :
    Growth D M f := by
  intro X
  exact (hf X).trans (mul_le_mul hm (pow_le_pow_left₀ (by positivity)
    (by exact_mod_cast hc : (C:ℝ) ≤ D) _) (by unfold colors; positivity) (hl.trans hm))

/-- 单位系数自动具有一色界。 -/
theorem unit_growth (h : ∀ S, |f S| ≤ 1) : Growth 1 1 f := by
  intro S
  simpa [colors] using h S

/-- 加法代价是两个常数之和。 -/
theorem Growth.add (hf : Growth C L f) (hg : Growth C M g) : Growth C (L+M) (f+g) := by
  intro X
  rw [Pi.add_apply,add_mul]
  exact (abs_add_le _ _).trans (add_le_add (hf X) (hg X))

/-- 减法代价是两个常数之和。 -/
theorem Growth.sub (hf : Growth C L f) (hg : Growth C M g) : Growth C (L+M) (f-g) := by
  intro X
  rw [Pi.sub_apply,add_mul]
  exact (abs_sub _ _).trans (add_le_add (hf X) (hg X))

/-- 逐点取负不增加代价。 -/
theorem Growth.neg (hf : Growth C L f) : Growth C L (-f) :=
  fun X => by rw [Pi.neg_apply,abs_neg]; exact hf X

/-- 截掉某些模式不会增大代价。 -/
theorem Growth.retain (hf : Growth C L f) (w : Poly → ℝ) (u : ℝ) :
    Growth C L (Pattern.retain w u f) := by
  intro X
  unfold Pattern.retain
  split
  · exact hf X
  · rw [abs_zero]
    exact (abs_nonneg _).trans (hf X)

/-- 对所有子集求和时每个因子至多再贡献一种二分选择。 -/
theorem Growth.unsigned (hf : Growth C L f) (hc : 1 ≤ C) (hl : 0 ≤ L) :
    Growth (2*C) L (Pattern.unsigned f) := by
  intro X
  have ht (S : Finset Poly) (hS : S ∈ X.powerset) : |f S| ≤ L * (C:ℝ)^X.card :=
    (hf S).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by exact_mod_cast hc : (1:ℝ) ≤ C)
        (card_le_card (mem_powerset.mp hS))) hl)
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum ht).trans_eq ?_)
  rw [sum_const,nsmul_eq_mul,card_powerset,Nat.cast_pow,Nat.cast_ofNat,colors,Nat.cast_mul,
    Nat.cast_ofNat,mul_pow,mul_left_comm]

/-- 带符号求和与无符号求和有相同颜色数。 -/
theorem Growth.signed (hf : Growth C L f) (hc : 1 ≤ C) (hl : 0 ≤ L) :
    Growth (2*C) L (Pattern.signed f) :=
  fun X => by rw [abs_signed]; exact hf.unsigned hc hl X

/-- 任意非负质量上，线性截断权都不超过一。 -/
theorem ramp_unit {s : ℝ} (hs : 0 ≤ s) : |ramp (1/2) s| ≤ 1 := by
  rcases lt_or_ge s (1/2) with h | h
  · rw [ramp_half_lt h,abs_of_nonneg (by linarith)]
    linarith
  rcases h.eq_or_lt with hm | hm
  · simp [← hm,ramp]
  · rw [ramp,half,ite_eq_right hm.not_gt,ite_eq_right hm.ne',zero_mul,abs_zero]
    exact zero_le_one

/-- 任何区间截断的系数都是单位系数。 -/
theorem coeff_unit (hw : ∀ P, 0 ≤ w P) (a b : ℝ) (S : Finset Poly) :
    |coeff w a b S| ≤ 1 := by
  rw [coeff,scalar,abs_mul,show |sign S| = 1 by simp [sign,abs_pow],one_mul,
    Set.indicator_apply]
  split
  · exact ramp_unit (sum_nonneg fun _ _ => hw _)
  · simp

/-- 一个 Z 测试只损失一组二色权。 -/
theorem Z_growth (hw : ∀ P, 0 ≤ w P) (a b : ℝ) : Growth 2 1 (Z w a b) :=
  ((unit_growth (coeff_unit hw a b)).signed le_rfl zero_le_one).neg

/-- 大标记端的主控量带一个额外的二倍常数。 -/
theorem majorX_growth (hw : ∀ P, 0 ≤ w P) (a b u : ℝ) :
    Growth 2 2 (majorX w a b u) := by
  have ht := (unit_growth (coeff_unit hw a b)).abs.unsigned le_rfl zero_le_one
  apply Growth.retain
  intro X
  dsimp only
  have hs : |1-sign X| ≤ 2 := (abs_sub _ _).trans (by norm_num [sign,abs_pow])
  rw [abs_mul]
  exact mul_le_mul hs ((ht X).trans_eq (one_mul _)) (abs_nonneg _) (by norm_num)

/-- 光滑插入及其绝对主控量共享八色系数代价。 -/
theorem lifted_growth (hw : ∀ P, 0 ≤ w P) (a b u : ℝ) (hr : 0 < r) (hb : b ≤ 1/2) :
    Growth 8 1 (liftedY w a b u r id) ∧ Growth 8 1 (liftedY w a b u r abs) := by
  constructor
  · intro S
    rw [one_mul]
    exact expand_bound hw (half_pos hr) (initial_bound hw hb) _
  · intro S
    rw [one_mul]
    apply expand_bound hw (half_pos hr)
    intro T
    rw [initialY,abs_abs]
    exact initial_bound hw hb T

/-- 小标记端的带符号光滑测试使用十六色权。 -/
theorem smoothed_growth (hw : ∀ P, 0 ≤ w P) (a b u : ℝ) (hr : 0 < r) (hb : b ≤ 1/2) :
    Growth 16 1 (smoothed w a b u r) :=
  ((lifted_growth hw a b u hr hb).1.signed (by decide) zero_le_one).neg

end

end FFSum.Pattern.Degree

end PatternGrowthCore

section PatternCoefficientDegree

/-!
# 组合系数的次数不变性

平方展开可能两次选取同一因子。重标号同时作用于两张列表时，
两者的并仍保持不变，因此列表按并归组后每个系数也只依赖次数。
-/

namespace FFSum.Pattern.Degree

open Finset
open scoped Classical

noncomputable section

variable {a g : Test Poly}

/-- 合并两个次数型测试仍是次数型。 -/
theorem ByDegree.add (ha : ByDegree a) (hg : ByDegree g) : ByDegree (a+g) :=
  fun k x z h S => congrArg₂ (· + ·) (ha k x z h S) (hg k x z h S)

/-- 两个次数型测试的差仍是次数型。 -/
theorem ByDegree.sub (ha : ByDegree a) (hg : ByDegree g) : ByDegree (a-g) :=
  fun k x z h S => congrArg₂ (· - ·) (ha k x z h S) (hg k x z h S)

/-- 带符号求和保持次数型。 -/
theorem ByDegree.signed (ha : ByDegree a) : ByDegree (Pattern.signed a) :=
  ha.plain.twist

/-- 按标记的并收集，不改变次数不变性。 -/
theorem ByDegree.join (ha : ByDegree a) (hg : ByDegree g) : ByDegree (joinMark a g) := by
  intro k x z h S
  rw [joinMark,collect,collect,relabel_subsets,relabel_subsets,sum_map,sum_map]
  refine sum_congr rfl fun U _ => ?_
  rw [sum_map,sum_map]
  refine sum_congr rfl fun V _ => ?_
  change (if U.map x ∪ V.map x = S.map x then a (U.map x) * g (V.map x) else 0) =
    (if U.map z ∪ V.map z = S.map z then a (U.map z) * g (V.map z) else 0)
  have hx : (U ∪ V).map x = S.map x ↔ U ∪ V = S := (map_injective x).eq_iff
  have hz : (U ∪ V).map z = S.map z ↔ U ∪ V = S := (map_injective z).eq_iff
  simp only [← Finset.map_union,hx,hz,ha k x z h,hg k x z h]

/-- 平方展开中的每个标记系数只读次数。 -/
theorem lifted_degree (d l e u r : ℝ) : ByDegree (liftedY (normDeg d) l e u r id) := by
  have hi : ByDegree (initialY (normDeg d) l e u id) :=
    (scalar_degree d ((Set.Ico l e).indicator (ramp (1/2)))).keep d u
  have ht := scalar_degree d (taper (r/2))
  have he := hi.split (ht.join ht)
  intro k x z h S
  rw [liftedY,expand,separate_coeff,separate_coeff]
  exact he k x z h S

/-- 按总质量截断任意次数型标记。 -/
theorem ByDegree.truncate (ha : ByDegree a) (d b : ℝ) :
    ByDegree (fun S => if mass (normDeg d) S ≤ b then a S else 0) := by
  intro k x z h S
  dsimp only
  rw [relabel_mass d h,ha k x z h]

/-- 半权单标记只读次数。 -/
theorem oneHalf_degree (d : ℝ) : ByDegree (oneHalf (normDeg d)) := by
  intro k x z h S
  rw [oneHalf,oneHalf,card_map,card_map,relabel_mass d h]

/-- 中间带单标记只读次数。 -/
theorem oneBand_degree (d : ℝ) : ByDegree (oneBand (normDeg d)) := by
  intro k x z h S
  rw [oneBand,oneBand,card_map,card_map,relabel_mass d h]

/-- 截断区间中带标记的系数只读次数。 -/
theorem coeff_degree (d a b : ℝ) : ByDegree (coeff (normDeg d) a b) :=
  scalar_degree d _

/-- 增添无符号部分后，调整权仍是次数型。 -/
theorem adjusted_degree (d a b : ℝ) : ByDegree (adjusted (normDeg d) a b) :=
  (Z_degree d a b).add (coeff_degree d a b).plain

/-- 对低区第一条替换所需的测试进行重标号。 -/
theorem first_degree (d : ℝ) : ByDegree (single - repl₀ (normDeg d)) := by
  intro k x z h S
  simp only [Pi.sub_apply,single,repl₀,Pi.smul_apply,smul_eq_mul,Pi.one_apply,
    sign,card_map,N₁,(oneHalf_degree d).plain k x z h]

/-- 对低区第二条替换所需的测试进行重标号。 -/
theorem second_degree (d : ℝ) : ByDegree (single - repl₁ (normDeg d)) := by
  intro k x z h S
  simp only [Pi.sub_apply,single,repl₁,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.one_apply,
    card_map,N₁,Pattern.M,(oneHalf_degree d).plain k x z h,(oneBand_degree d).plain k x z h,
    (oneBand_degree d).signed k x z h]

/-- 对近零标记的替换同样保持次数型。 -/
theorem tiny_degree (d : ℝ) : ByDegree (tiny (normDeg d) - replTiny (normDeg d)) := by
  intro k x z h S
  simp only [Pi.sub_apply,tiny,replTiny,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.one_apply,
    Pi.neg_apply,N₁,Pattern.M,(oneHalf_degree d).plain k x z h,(oneBand_degree d).plain k x z h,
    (oneBand_degree d).signed k x z h,Z_degree d 0 (1/10) k x z h]

end

end FFSum.Pattern.Degree

end PatternCoefficientDegree

section PatternEventually

/-!
# 固定线性比例的粗糙度

给定足够大的整数 A，取 y=⌊n/A⌋。令 n 趋于无穷即可同时满足相邻次数的
模型条件，二进分层只需到 A 的二进对数。端点数值与目标多项式均不参与
这些参数的选择。
-/

namespace FFSum.Pattern.Degree

open Filter
open scoped Topology

noncomputable section

/-- 粗糙门槛所对应的最大二进层编号。 -/
def depth (A : ℕ) : ℕ := Nat.log 2 A

/-- 线性比例选定后，每个粗糙因子都高于该最后一层的下端点。 -/
theorem depth_bound {A n : ℕ} (ha : 0 < A) :
    scale (depth A+1) * n ≤ ((n/A:ℕ):ℝ)+1 := by
  have ht : (A:ℝ) ≤ 2^(depth A+1) := by
    exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) A).le
  have hs : (n:ℝ) < A * (((n/A:ℕ):ℝ)+1) := by
    exact_mod_cast Nat.lt_mul_div_succ n ha
  rw [scale,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith only [hs,Nat.cast_nonneg (α := ℝ) n,
    mul_le_mul_of_nonneg_right ht (by positivity : (0:ℝ) ≤ ((n/A:ℕ):ℝ)+1)]

/-- 较短端点同样满足最后一层的下界。 -/
theorem depth_short {A n : ℕ} (ha : 0 < A) :
    scale (depth A+1) * (n-1:ℕ) ≤ ((n/A:ℕ):ℝ)+1 :=
  (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.sub_le n 1))
    (scale_pos _).le).trans (depth_bound ha)

/-- 指数尾和对任何固定线性比例都比十六次幂小。 -/
theorem eventual_exp (A : ℕ) :
    ∀ᶠ y : ℕ in atTop, err y * (2*A*(y:ℝ))^16 ≤ 1 := by
  have hs := tendsto_pow_const_mul_const_pow_of_lt_one 16
    (by norm_num : (0:ℝ) ≤ 2/3) (by norm_num)
  have he : Tendsto (fun y : ℕ => 6*((2:ℝ)*A)^16 * ((y:ℝ)^16*(2/3)^y))
      atTop (𝓝 0) := by simpa using hs.const_mul (6*((2:ℝ)*A)^16)
  filter_upwards [he.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1))] with y hy
  exact le_of_eq_of_le (by unfold err; rw [mul_pow]; ring) hy.le

/-- 只要门槛足够大，同时容纳长、短两端。 -/
theorem ready_pair {A n : ℕ} (ha : 2*10^24 ≤ A)
    (hy : 10^20 ≤ n/A)
    (he : err (n/A) * (2*A*((n/A:ℕ):ℝ))^16 ≤ 1) :
    Ready (n/A) n ∧ Ready (n/A) (n-1) := by
  have hp : 0 < A := by omega
  have ht := (Nat.mul_le_mul_right (n/A) ha).trans (Nat.mul_div_le n A)
  have hs : n ≤ 2*A*(n/A) := by
    have hu := Nat.lt_mul_div_succ n hp
    have hm := Nat.mul_le_mul_left A (show n/A+1 ≤ 2*(n/A) by omega)
    exact hu.le.trans (hm.trans_eq (by ring))
  have aux (j : ℕ) (hj : n-1 ≤ j) (hj' : j ≤ n) : Ready (n/A) j := by
    have hd : 0 < j := by omega
    refine ⟨by exact_mod_cast hy,
      by exact_mod_cast (show 10^24*(n/A) ≤ j by omega),?_⟩
    rw [le_div_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hj'.trans hs :
        (j:ℝ) ≤ 2*A*((n/A:ℕ):ℝ)) 16) (err_pos _).le).trans he
  exact ⟨aux n (Nat.sub_le _ _) le_rfl,aux (n-1) le_rfl (Nat.sub_le _ _)⟩

/-- 固定 A 后，模型工作条件对所有充分大的总次数都成立。 -/
theorem ready_eventually {A : ℕ} (ha : 2*10^24 ≤ A) :
    ∀ᶠ n : ℕ in atTop, Ready (n/A) n ∧ Ready (n/A) (n-1) := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp (eventual_exp A)
  refine eventually_atTop.mpr ⟨(T+10^20)*A,fun n hn => ?_⟩
  have hh := (Nat.le_div_iff_mul_le (by omega : 0 < A)).mpr hn
  exact ready_pair ha (by omega) (hT _ (by omega))

end

end FFSum.Pattern.Degree

end PatternEventually

section PatternGrowthExtras

/-!
# 低区代换和窄条带的系数界

所有低区的代换共用十六色上界。窄条带上第 k 阶差分的系数受固定常数控制，
与八色平方展开作不交并后至多十六色。总层数随二进深度增长，
因此充分大的粗糙比 A 的平方足以吸收全部外部常数。
-/

namespace FFSum.Pattern.Degree

open Finset
open scoped Classical

noncomputable section

variable {w : Poly → ℝ} {a b u r t : ℝ} {A : ℕ}

/-- 半长单标记的绝对值不大于一。 -/
theorem oneHalf_unit (w : Poly → ℝ) (S : Finset Poly) : |oneHalf w S| ≤ 1 := by
  unfold oneHalf half
  split_ifs <;> norm_num

/-- 中间带单标记的绝对值不大于一。 -/
theorem oneBand_unit (w : Poly → ℝ) (S : Finset Poly) : |oneBand w S| ≤ 1 := by
  unfold oneBand
  split <;> simp

/-- 低区全部代换可以同时放入十六色权中。 -/
theorem low_growth (hw : ∀ P, 0 ≤ w P) :
    Growth 16 16 (single - repl₀ w) ∧ Growth 16 16 (single - repl₁ w) ∧
      Growth 16 16 (tiny w - replTiny w) := by
  have hx (S : Finset Poly) :
      |single S| ≤ colors 16 S ∧ |sign S| ≤ colors 16 S ∧
      |N₁ w S| ≤ colors 16 S ∧ |Pattern.M w S| ≤ colors 16 S ∧
      |signed (oneBand w) S| ≤ colors 16 S ∧ |tiny w S| ≤ colors 16 S := by
    have hc := color_one (by decide : 1 ≤ 16) S
    have hg {f : Test Poly} (hf : Growth 2 1 f) : |f S| ≤ colors 16 S :=
      ((hf.enlarge zero_le_one (by decide : 2 ≤ 16) le_rfl) S).trans_eq (one_mul _)
    refine ⟨le_trans ?_ hc,le_trans ?_ hc,hg ((unit_growth (oneHalf_unit w)).unsigned
      le_rfl zero_le_one),hg ((unit_growth (oneBand_unit w)).unsigned le_rfl zero_le_one),
      hg ((unit_growth (oneBand_unit w)).signed le_rfl zero_le_one),hg (Z_growth hw _ _)⟩
    · unfold single
      split <;> simp
    · simp [sign,abs_pow]
  refine ⟨?_,?_,?_⟩ <;> intro S
  all_goals
    have hh := hx S
    simp only [abs_le] at hh
    simp only [repl₀,repl₁,replTiny,Pi.add_apply,Pi.sub_apply,Pi.neg_apply,Pi.one_apply,
      Pi.smul_apply,smul_eq_mul,abs_le]
    constructor <;> linarith only [hh,color_one (by decide : 1 ≤ 16) S]

/-- 调整权至多是两个二色测试之和。 -/
theorem adjusted_growth (hw : ∀ P, 0 ≤ w P) (a b : ℝ) :
    Growth 16 16 (adjusted w a b) :=
  ((Z_growth hw a b).add ((unit_growth (coeff_unit hw a b)).unsigned le_rfl zero_le_one)).enlarge
    (by norm_num) (by decide) (by norm_num)

/-- 光滑修正之差可直接作为第一端点的删除权重。 -/
theorem residual_growth (hw : ∀ P, 0 ≤ w P) (a u : ℝ) (hr : 0 < r) (hb : b ≤ 1/2) :
    Growth 16 16 (Z w a b - smoothed w a b u r) :=
  (((Z_growth hw a b).enlarge zero_le_one (by decide : 2 ≤ 16) le_rfl).sub
    (smoothed_growth hw a b u hr hb)).enlarge (by norm_num) le_rfl (by norm_num)

/-- 选中因子的乘积不超过一，故各层差分代价具有统一常数。 -/
theorem picked_bound (hw : ∀ P, 0 ≤ w P) (ht : t ≤ 1/100)
    (k : ℕ) (S : Finset Poly) : |pickedWeight w k t S| ≤ 1920000 := by
  rw [abs_of_nonneg (pickedWeight_nonneg (fun P _ => hw P) k t (A := S)),pickedWeight]
  split
  · rename_i h
    have hu : (∏ P ∈ S, w P) ≤ 1 :=
      prod_le_one₀ (fun P _ => hw P) (fun P hp => (h.2 P hp).le.trans (ht.trans (by norm_num)))
    exact (mul_le_of_le_one_right (diffCost_nonneg k) hu).trans
      (by unfold diffCost; split <;> norm_num)
  · norm_num

/-- 每层十六色界。 -/
theorem layer_growth (hw : ∀ P, 0 ≤ w P) (ht : 0 < t) (ht' : t ≤ 1/100) (k : ℕ) :
    Growth 16 1920000 (layer w k t) := by
  intro X
  have hu (S : Finset Poly) : |outerWeight w t S| ≤ 1 := by unfold outerWeight; split <;> simp
  have hs (S : Finset Poly) :
      |pickedWeight w k t S * expand w (t/4) (outerWeight w t) (X \ S)| ≤
        1920000 * (8:ℝ)^X.card := by
    rw [abs_mul]
    have he := expand_bound hw (by positivity : 0 < t/4) hu (X \ S)
    exact mul_le_mul (picked_bound hw ht' k S)
      (he.trans (pow_le_pow_right₀ (by norm_num) (card_le_card sdiff_subset)))
      (abs_nonneg _) (by norm_num)
  rw [layer,separate_coeff,splitTest]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun S _ => hs S)).trans_eq ?_)
  rw [sum_const,nsmul_eq_mul,card_powerset,Nat.cast_pow,Nat.cast_ofNat,mul_left_comm,
    ← mul_pow,colors]
  norm_num

/-- 对二进层求和，得到 A² 前因子。 -/
theorem envelope_growth (hw : ∀ P, 0 ≤ w P) (ha : 10000000 ≤ A) :
    Growth 16 (amplitude A) (envelope w (depth A)) := by
  intro X
  have hh (k i : ℕ) := layer_growth hw (scale_pos i) (scale_le i) k X
  rw [envelope,Pi.add_apply,Finset.sum_apply,Finset.sum_apply]
  refine (abs_add_le _ _).trans ((add_le_add
    ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => hh k 0))
    ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => hh 3 i))).trans ?_)
  rw [sum_const,sum_const,card_range,card_range,nsmul_eq_mul,nsmul_eq_mul,← add_mul,
    ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (by unfold colors; positivity)
  have hd : (depth A:ℝ) ≤ A := by exact_mod_cast Nat.log_le_self 2 A
  have hl : (10000000:ℝ) ≤ A := by exact_mod_cast ha
  unfold amplitude
  push_cast
  nlinarith only [hd,hl]

end

end FFSum.Pattern.Degree

end PatternGrowthExtras

section PatternThird

/-!
# 由半长以下的无符号比较控制全体矩

将模式的因子分成三个同样大小的组，允许余下至多两个因子。
至少一组的质量不超过三分之一。对该组施以三次方颜色代价，
再给未分组的因子两个颜色常数，就可从下方覆盖原来的任意颜色矩。
-/

namespace FFSum.Pattern.Degree

open Finset
open scoped Classical

noncomputable section

variable {w : Poly → ℝ} {X : Finset Poly} {A C : ℕ}

/-- 选择至少三分之一向下取整的因子，质量至多为三分之一。 -/
theorem light_third (h : Good w X) :
    ∃ S ⊆ X, S.card = X.card/3 ∧ mass w S ≤ 1/3 := by
  obtain ⟨S,hs,hc⟩ := exists_subset_card_eq (s := X) (Nat.div_le_self X.card 3)
  obtain ⟨T,ht,hd⟩ := exists_subset_card_eq (s := X \ S)
    (show X.card/3 ≤ (X \ S).card by rw [card_sdiff_of_subset hs]; omega)
  obtain ⟨U,hu,he⟩ := exists_subset_card_eq (s := (X \ S) \ T)
    (show X.card/3 ≤ ((X \ S) \ T).card by
      rw [card_sdiff_of_subset ht,card_sdiff_of_subset hs]
      omega)
  by_cases ha : mass w S ≤ 1/3
  · exact ⟨S,hs,hc,ha⟩
  by_cases hb : mass w T ≤ 1/3
  · exact ⟨T,ht.trans sdiff_subset,hd,hb⟩
  refine ⟨U,hu.trans (sdiff_subset.trans sdiff_subset),he,?_⟩
  have hm : mass w U ≤ mass w ((X \ S) \ T) :=
    sum_le_sum_of_subset_of_nonneg hu fun _ hi _ =>
      h.nonneg _ (sdiff_subset (sdiff_subset hi))
  rw [mass_sdiff w ht,mass_sdiff w hs,h.2] at hm
  linarith

/-- 颜色底数预增一，兼容 C=0 和空模式。 -/
def thirdMark (w : Poly → ℝ) (C : ℕ) (S : Finset Poly) : ℝ :=
  if mass w S ≤ 1/3 then ((C:ℝ)+1)^2 * colors ((C+1)^3) S else 0

/-- 三分之一阈值和颜色计数均产生非负值。 -/
theorem thirdMark_nonneg (w : Poly → ℝ) (C : ℕ) (S : Finset Poly) :
    0 ≤ thirdMark w C S := by unfold thirdMark colors; split <;> positivity

/-- 一个三分之一标记的贡献足以覆盖整个颜色权。 -/
theorem thirdMark_covers (h : Good w X) (C : ℕ) : colors C X ≤ unsigned (thirdMark w C) X := by
  obtain ⟨S,hS,hc,hm⟩ := light_third h
  refine le_trans ?_ (single_le_sum (f := thirdMark w C)
    (fun S _ => thirdMark_nonneg w C S) (mem_powerset.mpr hS))
  rw [thirdMark,ite_eq_left hm,colors,colors,Nat.cast_pow,Nat.cast_succ,← pow_mul,← pow_add]
  exact (pow_le_pow_left₀ (by positivity) (by linarith : (C:ℝ) ≤ C+1) _).trans
    (pow_le_pow_right₀ (by linarith) (by omega))

/-- 三分之一标记使用的颜色底数，同时控制展开前后的矩。 -/
def thirdBase (C : ℕ) : ℕ := 2*(C+1)^3

/-- 三分之一代价正且不小于原始代价。 -/
theorem thirdBase_large (C : ℕ) : 1 ≤ thirdBase C ∧ C ≤ thirdBase C := by
  have ht : C+1 ≤ (C+1)^3 :=
    Nat.le_self_pow (by decide : (3:ℕ) ≠ 0) _
  unfold thirdBase
  omega

/-- 完整颜色矩只读取因子个数。 -/
theorem colors_degree (C : ℕ) : ByDegree (colors C) := by
  intro k x z h S
  rw [colors,colors,card_map,card_map]

/-- 完整颜色权在统一底数下满足增长条件。 -/
theorem color_growth (ha : C+1 ≤ A) : Growth (thirdBase C) (amplitude A) (colors C) := by
  have hb : 1 ≤ amplitude A := one_le_pow₀ (by exact_mod_cast (show 1 ≤ A by omega))
  refine Growth.enlarge (C := C) (L := 1) ?_ zero_le_one (thirdBase_large C).2 hb
  intro X
  rw [one_mul,abs_of_nonneg (by unfold colors; positivity)]

/-- 三分之一标记自身及其全部子集和的增长条件。 -/
theorem third_growth (ha : C+1 ≤ A) (w : Poly → ℝ) :
    Growth (thirdBase C) (amplitude A) (thirdMark w C) ∧
      Growth (thirdBase C) (amplitude A) (unsigned (thirdMark w C)) := by
  have hm : ((C:ℝ)+1)^2 ≤ amplitude A :=
    pow_le_pow_left₀ (by positivity) (by exact_mod_cast ha) _
  have hl : 0 ≤ amplitude A := sq_nonneg _
  have hh : Growth ((C+1)^3) (amplitude A) (thirdMark w C) := by
    intro S
    rw [abs_of_nonneg (thirdMark_nonneg _ _ _),thirdMark]
    split
    · exact mul_le_mul_of_nonneg_right hm (by unfold colors; positivity)
    · unfold colors
      positivity
  exact ⟨hh.enlarge hl (by unfold thirdBase; omega) le_rfl,
    hh.unsigned (one_le_pow₀ (by omega)) hl⟩

end

end FFSum.Pattern.Degree

end PatternThird

section PatternMomentPair

/-!
# 实测和独立模型的任意固定联合矩

固定颜色数 C 后，先用三分之一标记的无符号估计控制实测均值，
然后完全以独立模型的两侧矩为上界。所得粗糙比的多项式在 A 足够大时
可吸收入单项式 Aᴷ。两种方向及任意固定正幂的比例变换均可使用。
-/

namespace FFSum.Pattern.Degree

open Filter Finset
open scoped Topology

noncomputable section

variable {n A C : ℕ} {F : Poly} {f : Test Poly}

/-- 按指定方向取样的实测双线性型。 -/
def actAt (o : Bool) (A n : ℕ) (F : Poly) : Pairing Poly Poly :=
  if o then actual (n/A) n F else (actual (n/A) n F).flip

/-- 按相同方向取样的独立模型。 -/
def modAt (o : Bool) (A n : ℕ) : Pairing Poly Poly :=
  productModel (n/A) (leftDegree o n) (rightDegree o n)

/-- 按指定方向观察的差值即实测减模型。 -/
theorem oriented_eq (o : Bool) (A n : ℕ) (F : Poly) :
    oriented o A n F = actAt o A n F - modAt o A n := by
  cases o
  · exact discrepancy_flip _ _ _
  · rfl

/-- 模型中一侧的增长界对两侧分别使用。 -/
theorem joint_model (hA : C+1 ≤ A) (hy : 1 ≤ n/A)
    (hf : Growth (thirdBase C) (amplitude A) f) :
    |productModel (n/A) n (n-1) f (colors C)| ≤ meanPrice (thirdBase C) A ^ 2 := by
  have ha : 0 < A := by omega
  have h₁ := (model_abs (f := f) (g := fun S => |f S|) (fun _ _ => le_rfl)).trans
    (meanPrice_model ha hy (le_refl n) hf)
  have h₂ := (model_abs (f := colors C) (g := fun S => |colors C S|) (fun _ _ => le_rfl)).trans
    (meanPrice_model ha hy (Nat.sub_le n 1) (color_growth hA))
  rw [product_apply,abs_mul,sq]
  exact mul_le_mul h₁ h₂ (abs_nonneg _) ((abs_nonneg _).trans h₁)

/-- 从短标记测试获得全模式的实测矩界。 -/
theorem joint_actual (hA : C+1 ≤ A) (hy : 1 ≤ n/A)
    (hc : UnsignedControl A (thirdBase C) (1/3) 1 (normDeg n) (discrepancy (n/A) n F)) :
    actual (n/A) n F (colors C) (colors C) ≤ 1 + meanPrice (thirdBase C) A ^ 2 := by
  have hn : 0 < n := hy.trans (Nat.div_le_self _ _)
  let h := thirdMark (normDeg n) C
  have hg := third_growth hA (normDeg n)
  have hd : ∀ S, h S ≠ 0 → mass (normDeg n) S ≤ 1/3 :=
    fun S he => Classical.byContradiction fun hs => he (ite_eq_right hs)
  have hx := hc hg.1 (color_growth hA) (colors_degree C) hd
  change |actual (n/A) n F (unsigned h) (colors C) -
    productModel (n/A) n (n-1) (unsigned h) (colors C)| ≤ 1 at hx
  refine le_trans ?_ (sub_le_iff_le_add.mp ((abs_le.mp hx).2) |>.trans
    (add_le_add le_rfl ((le_abs_self _).trans (joint_model hA hy hg.2))))
  rw [actual_apply,actual_apply]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun Q hQ => ?_) (unit_nonneg n F)
  exact mul_le_mul_of_nonneg_right
    (thirdMark_covers (model_good hn (mem_actual.mp hQ).2.1) C) (by unfold colors; positivity)

/-- 任何固定多项式上界都能由单个自然幂吸收。 -/
theorem PolyBound.eventual_power {f : ℕ → ℝ} (h : PolyBound f) :
    ∃ K : ℕ, ∀ᶠ A : ℕ in atTop, f A ≤ (A:ℝ)^K := by
  obtain ⟨M,_,p,hf⟩ := h
  refine ⟨p+1,?_⟩
  filter_upwards [eventually_ge_atTop 1,eventually_ge_atTop ⌈M⌉₊] with A hA hM
  rw [pow_succ']
  exact (le_abs_self _).trans ((hf A hA).trans (mul_le_mul_of_nonneg_right
    (Nat.ceil_le.mp hM) (by positivity)))

/-- 任意固定颜色数的联合矩，方向与目标多项式均一致。 -/
theorem moments (C : ℕ) :
    ∃ K : ℕ, ∀ᶠ A : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
      ∀ F : Poly, monicAt n F → ∀ o : Bool,
        actAt o A n F (colors C) (colors C) ≤ (A:ℝ)^K ∧
          modAt o A n (colors C) (colors C) ≤ (A:ℝ)^K := by
  obtain ⟨K,hK⟩ := ((PolyBound.const 1).add
    ((meanPrice_poly (thirdBase C)).pow 2)).eventual_power
  refine ⟨K,?_⟩
  filter_upwards [hK,eventually_ge_atTop (C+1),unsigned_fixed (thirdBase_large C).1
    (by norm_num : (0:ℝ) ≤ 1/3) (by norm_num) zero_lt_one] with A hk ha hu
  have hp : 0 < A := by omega
  filter_upwards [hu,(quotient_atTop hp).eventually (eventually_ge_atTop 1)] with n hh hy F hf o
  have hx := (joint_actual ha hy (hh F hf).1).trans hk
  have hm := (le_abs_self _).trans ((joint_model ha hy (color_growth ha)).trans
    ((le_add_of_nonneg_left zero_le_one).trans hk))
  cases o
  · refine ⟨hx,?_⟩
    change productModel (n/A) (n-1) n (colors C) (colors C) ≤ _
    rw [← product_flip]
    exact hm
  · exact ⟨hx,hm⟩

/-- 同一矩界允许把 A 替换成固定正整数次幂，右边仍是 A 的固定次幂。 -/
theorem moments_scaled (C r : ℕ) (hr : 0 < r) :
    ∃ K : ℕ, ∀ᶠ A : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
      ∀ F : Poly, monicAt n F → ∀ o : Bool,
        actAt o (A^r) n F (colors C) (colors C) ≤ (A:ℝ)^K ∧
          modAt o (A^r) n (colors C) (colors C) ≤ (A:ℝ)^K := by
  obtain ⟨K,hK⟩ := moments C
  obtain ⟨A₀,h₀⟩ := eventually_atTop.mp hK
  refine ⟨r*K,?_⟩
  filter_upwards [eventually_ge_atTop A₀] with A hA
  have hx := h₀ (A^r) (hA.trans (Nat.le_self_pow hr.ne' _))
  simpa only [Nat.cast_pow,pow_mul] using hx

end

end FFSum.Pattern.Degree

end PatternMomentPair

section PatternOrientation

/-!
# 双向测试的共同记号

所有一侧估计都在带方向的差值上陈述。翻转方向相当于交换双线性型的参数。
把固定半长间隔的无符号测试、允许端点的混合测试与带符号行估计分开，
以便在同一固定网格内独立使用。
-/

namespace FFSum.Pattern.Degree

open Finset
open scoped Classical

noncomputable section

variable {o : Bool} {A n : ℕ} {F : Poly} {a b : Test Poly}

/-- 固定网格共同的半长截断。 -/
def inner : ℝ := 1/2-margin

/-- 单位网格余量的上下界。 -/
theorem margin_bound : 0 < margin ∧ margin ≤ 1/1000000 := by
  norm_num [margin,Grid.q,Grid.D]

/-- 固定截断包含整个光滑标记支撑。 -/
theorem inner_bound : 475/1000 ≤ inner ∧ inner < 1/2 := by
  unfold inner
  constructor <;> linarith [margin_bound.1,margin_bound.2]

/-- 上界落在相同网格上时，严格小于半长就自动保留一单位。 -/
theorem q_inner {i : ℕ} (hi : Grid.q i < 1/2) : Grid.q i ≤ inner := by
  have ht : Grid.q (Grid.D/2) = 1/2 := by norm_num [Grid.q,Grid.D]
  have hx : i < Grid.D/2 := by
    by_contra! h
    exact hi.not_ge (ht.ge.trans (Grid.q_le h))
  unfold inner
  linarith only [ht,show margin ≤ Grid.q (Grid.D/2)-Grid.q i from grid_gap hx]

/-- 原方向的第一端点也是反方向的第二端点。 -/
theorem right_not (o : Bool) (n : ℕ) : rightDegree (!o) n = leftDegree o n := by cases o <;> rfl

/-- 原方向的第二端点也是反方向的第一端点。 -/
theorem left_not (o : Bool) (n : ℕ) : leftDegree (!o) n = rightDegree o n := by cases o <;> rfl

/-- 交换方向后第一质量函数的简化。 -/
theorem leftMass_not (o : Bool) (n : ℕ) : leftMass (!o) n = rightMass o n := by
  rw [leftMass,left_not,rightMass]

/-- 交换方向后第二质量函数的简化。 -/
theorem rightMass_not (o : Bool) (n : ℕ) : rightMass (!o) n = leftMass o n := by
  rw [rightMass,right_not,leftMass]

/-- 翻转方向精确交换差值的两个测试。 -/
theorem oriented_not (o : Bool) (A n : ℕ) (F : Poly) :
    oriented (!o) A n F = (oriented o A n F).flip := by cases o <;> rfl

/-- 两侧的归一化次数都是非负函数，包括零次。 -/
theorem left_nonneg (o : Bool) (n : ℕ) (P : Poly) : 0 ≤ leftMass o n P :=
  norm_nonneg _ (by positivity) _

/-- 第二端点归一化次数非负。 -/
theorem right_nonneg (o : Bool) (n : ℕ) (P : Poly) : 0 ≤ rightMass o n P :=
  norm_nonneg _ (by positivity) _

/-- 包含半长等号的混合测试。 -/
def ThroughHalf (o : Bool) (A n : ℕ) (F : Poly) : Prop :=
  ∀ {a b : Test Poly}, ByDegree a → ByDegree b →
    (∀ S, |a S| ≤ 1) → (∀ T, |b T| ≤ 1) →
    (∀ S, a S ≠ 0 → mass (leftMass o n) S ≤ 1/2) →
    (∀ T, b T ≠ 0 → mass (rightMass o n) T ≤ 45/100) →
    |oriented o A n F (unsigned a) (signed b)| ≤ 6*rowError

/-- 有效支撑、算术行和带固定间隔的无符号估计。 -/
structure Working (A n : ℕ) (F : Poly) : Prop where
  size : 10000000 ≤ A
  signedRows : ∀ o, SignedRows o A n F
  control : ∀ o, UnsignedControl A 16 inner rowError (leftMass o n) (oriented o A n F)
  supported : ∀ o, Supported (leftMass o n) (rightMass o n) (oriented o A n F)

/-- 用于末段的全部已合并估计。 -/
structure Finished (A n : ℕ) (F : Poly)  : Prop extends Working A n F where
  half : ∀ o, ThroughHalf o A n F

/-- 允许统一使用不超过十六的前因子。 -/
theorem Working.allow (h : Working A n F) : 16 ≤ amplitude A := by
  unfold amplitude
  have hx : (10000000:ℝ) ≤ A := by exact_mod_cast h.size
  nlinarith

/-- 颜色代价不大于十六时，满足最终无符号测试的统一预算。 -/
theorem Working.grows (h : Working A n F) {C : ℕ} {L : ℝ}
    (hg : Growth C L a) (hc : C ≤ 16) (hl : 0 ≤ L) (hl' : L ≤ 16) :
    Growth 16 (amplitude A) a :=
  hg.enlarge hl hc (hl'.trans h.allow)

/-- 单位权符合统一预算。 -/
theorem Working.unit (h : Working A n F) (hu : ∀ S, |a S| ≤ 1) :
    Growth 16 (amplitude A) a :=
  h.grows (unit_growth hu) (by decide) zero_le_one (by norm_num)

/-- 第二端点无符号的版本，省去每次翻转。 -/
theorem Working.reverse (h : Working A n F) (o : Bool)
    (ha : Growth 16 (amplitude A) a) (hb : Growth 16 (amplitude A) b)
    (hg : ByDegree a) (hs : ∀ S, b S ≠ 0 → mass (rightMass o n) S ≤ inner) :
    |oriented o A n F a (unsigned b)| ≤ rowError := by
  have hu := h.control (!o) hb ha hg
  rw [oriented_not,leftMass_not] at hu
  exact hu hs

end

end FFSum.Pattern.Degree

end PatternOrientation

section PatternApproach

/-!
# 半长边界内侧的细截断

在粗糙比 A 的十次幂上使用无符号比较，仍保留宽度 A⁻⁴ 的间隔。
分母 D 现在随 A 变化，但筛预算参数至少为 A，足以吸收任意固定次数的代价。
-/

namespace FFSum.Pattern.Degree

open Filter
open scoped Topology

noncomputable section

variable {A n : ℕ} {f : ℕ → ℝ} {ε : ℝ}

/-- 半长处临时保留的条带宽度。 -/
def edgeWidth (A : ℕ) : ℝ := 1/(A:ℝ)^4

/-- 半长条带的内沿。 -/
def inside (A : ℕ) : ℝ := 1/2-edgeWidth A

/-- 尺度分母，保证足够的半长度余量。 -/
def fineDen (A : ℕ) : ℕ := 40*A^4

/-- 代入自然数的十次幂仍是多项式上界。 -/
theorem PolyBound.tenth (h : PolyBound f) : PolyBound (fun n => f (n^10)) := by
  obtain ⟨M,hm,p,hp⟩ := h
  refine ⟨M,hm,10*p,fun n hn => ?_⟩
  rw [pow_mul,← Nat.cast_pow]
  exact hp _ (one_le_pow₀ hn)

/-- 细截断下的分块数至少为 A。 -/
theorem fine_blocks (ha : 40 ≤ A) : A*fineDen A ≤ A^10 := by
  have ht : 40 ≤ A^5 := ha.trans (Nat.le_self_pow (by decide : (5:ℕ) ≠ 0) _)
  calc
    _ = 40*A^5 := by unfold fineDen; ring
    _ ≤ A^5*A^5 := Nat.mul_le_mul_right _ ht
    _ = _ := by ring

/-- 细截断的筛损失足以吸收关于 A 的固定多项式。 -/
theorem PolyBound.fine (hf : PolyBound f) (he : 0 < ε) :
    ∀ᶠ A : ℕ in atTop, f A * sieveRate (A^10/fineDen A) ≤ ε := by
  obtain ⟨M,hm,h⟩ := rate_geometric
  filter_upwards [eventually_ge_atTop 40,(hf.mul (PolyBound.const M)).decay
    (by decide : 0 < 1) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) he] with A ha ht
  have hp : 0 < fineDen A := by unfold fineDen; positivity
  have hk := (Nat.le_div_iff_mul_le hp).mpr (fine_blocks ha)
  have hu := (h (A^10/fineDen A)).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) hk) hm)
  rw [Nat.div_one,abs_mul,abs_of_nonneg hm,mul_assoc] at ht
  exact (mul_le_mul (le_abs_self _) hu (rate_nonneg _) (abs_nonneg _)).trans ht

/-- 当 A 足够大时，条带宽度不超过四分之一。 -/
theorem width_bound (ha : 40 ≤ A) : 0 < edgeWidth A ∧ edgeWidth A ≤ 1/4 := by
  have hx : 4 ≤ (A:ℝ)^4 := by
    exact_mod_cast (show 4 ≤ A^4 from (by omega : 4 ≤ A).trans
      (Nat.le_self_pow (by decide : (4:ℕ) ≠ 0) _))
  exact ⟨one_div_pos.mpr (by linarith),one_div_le_one_div_of_le (by norm_num) hx⟩

/-- 细分母满足半长要求。 -/
theorem fine_room (ha : 40 ≤ A) : 2*inside A + 40/fineDen A ≤ 1 := by
  have hh : (40:ℝ)/fineDen A = edgeWidth A := by
    unfold fineDen edgeWidth
    push_cast
    field_simp
  unfold inside
  linarith only [hh,(width_bound ha).1]

/-- 细截断给出内区在两个方向的统一无符号比较。 -/
theorem fine_control :
    ∀ᶠ A : ℕ in atTop, ∀ᶠ n : ℕ in atTop, ∀ F : Poly, monicAt n F → ∀ o : Bool,
      UnsignedControl (A^10) 16 (inside A) rowError (leftMass o n) (oriented o (A^10) n F) := by
  have he : 0 < rowError := by norm_num [rowError,epsilon]
  have hp := (PolyBound.const 3).mul ((meanPrice_poly 16).tenth.pow 3)
  filter_upwards [eventually_ge_atTop 40,(PolyBound.const 1).fine zero_lt_one,
    hp.fine (half_pos he)] with A ha hk hr
  rw [one_mul] at hk
  have hs := fine_room ha
  have hA : 0 < A^10 := by positivity
  have hd : 0 < fineDen A := by unfold fineDen; positivity
  have hD : fineDen A ≤ A^10 := (Nat.le_mul_of_pos_left _ (by omega : 0 < A)).trans
    (fine_blocks ha)
  have hb : 0 ≤ inside A := by unfold inside; linarith [(width_bound ha).2]
  have hq := comparison_poly (A^10) 16 (amplitude (A^10)) (meanPrice 16 (A^10))
  filter_upwards [eventually_ge_atTop 2,(quotient_atTop hA).eventually (eventually_ge_atTop 1),
    tail_unit hA,hq.tail hA (half_pos he)] with n hn hy ht hm F hf o
  intro a g h₁ h₂ h₃ h₄
  cases o
  · have hx := sample_fixed (show Adjacent n (n-1) n 1 from Or.inr ⟨rfl,rfl,rfl⟩)
      hf hn (by decide : 1 ≤ 16) hb hd hs hD hy ht hk hr hm h₁ h₂ h₃ h₄
    rw [sample_short,mul_comm (model _ _ _)] at hx
    exact hx
  · have hx := sample_fixed (show Adjacent n n (n-1) 0 from Or.inl ⟨rfl,rfl,rfl⟩)
      hf hn (by decide : 1 ≤ 16) hb hd hs hD hy ht hk hr hm h₁ h₂ h₃ h₄
    rw [sample_long] at hx
    exact hx

end

end FFSum.Pattern.Degree

end PatternApproach

section PatternReturn

/-!
# 降低粗糙度再回到原始截断

两端先同时降低粗糙度，在相应端点的模式上再施加旧的逐因子次数下界。
这一限制对实测与独立模型都恰好恢复旧的样本集合。本模块保持精确等式，
不需要估计因子数，也不改动奇异乘积。
-/

namespace FFSum.Pattern.Degree

open Finset Polynomial
open scoped Classical

noncomputable section

variable {o : Bool} {A B n d : ℕ} {F X : Poly}

/-- 质量下界还原为原始的最小次数。 -/
theorem oldCut_eq (A n : ℕ) (hd : 0 < d) :
    oldCut A n d * d = ((n/A:ℕ)+1:ℝ) := by
  rw [oldCut,div_mul_cancel₀ _ (by positivity)]

/-- 粗糙度由 A 降至 B 后，用一个 Large 条件精确挑出原模型样本。 -/
theorem old_sample (ha : 0 < A) (hb : A ≤ B) (hd : 0 < d) :
    X ∈ modelSet (n/A) d ↔ X ∈ modelSet (n/B) d ∧
      Large (normDeg d) (oldCut A n d) (factors X) := by
  constructor
  · intro hX
    refine ⟨?_,model_large hd (oldCut_eq A n hd).le hX⟩
    obtain ⟨hm,he,hr,hc⟩ := mem_modelSet.mp hX
    exact mem_modelSet.mpr ⟨hm,he,fun P hp => hr P
      (primeSet_mono (Nat.div_le_div_left hb ha) hp),hc⟩
  · rintro ⟨hX,h⟩
    have hh : rough (n/A) X :=
      forced_rough (by positivity : (0:ℝ) < d)
        (by rw [oldCut_eq A n hd]; linarith : ((n/A:ℕ):ℝ) < oldCut A n d * d) hX h
    obtain ⟨hm,he,_,hc⟩ := mem_modelSet.mp hX
    exact mem_modelSet.mpr ⟨hm,he,hh,hc⟩

/-- 单端点模型的旧样本与新样本精确比较。 -/
theorem old_model (ha : 0 < A) (hb : A ≤ B) (hd : 0 < d) (n : ℕ) (f : Test Poly) :
    model (n/A) d f =
      model (n/B) d (retain (normDeg d) (oldCut A n d) f) := by
  have hs : modelSet (n/A) d =
      (modelSet (n/B) d).filter fun X => Large (normDeg d) (oldCut A n d) (factors X) := by
    ext X
    rw [mem_filter]
    exact old_sample ha hb hd
  rw [model_apply,model_apply,hs,sum_filter]
  rfl

/-- 实测样本中同时还原两个粗糙条件，互素条件不变。 -/
theorem old_actual (ha : 0 < A) (hb : A ≤ B) (hn : 2 ≤ n) (F : Poly) (f g : Test Poly) :
    actual (n/A) n F f g = actual (n/B) n F
      (retain (normDeg n) (oldCut A n n) f)
      (retain (normDeg (n-1:ℕ)) (oldCut A n (n-1)) g) := by
  have hs : actualSet (n/A) n F =
      (actualSet (n/B) n F).filter fun Q =>
        Large (normDeg n) (oldCut A n n) (factors (F-Q)) ∧
        Large (normDeg (n-1:ℕ)) (oldCut A n (n-1)) (factors Q) := by
    ext Q
    rw [mem_filter,mem_actual,mem_actual,old_sample ha hb (by omega : 0 < n-1),
      old_sample ha hb (by omega : 0 < n)]
    tauto
  rw [actual_apply,actual_apply,hs,sum_filter]
  congr 1
  refine sum_congr rfl fun Q _ => ?_
  unfold retain
  rw [ite_mul,mul_ite,mul_zero,zero_mul,ite_and]

/-- 在长端在前的差值上组合两条还原等式。 -/
theorem old_discrepancy (ha : 0 < A) (hb : A ≤ B) (hn : 2 ≤ n) (F : Poly) (f g : Test Poly) :
    discrepancy (n/A) n F f g = discrepancy (n/B) n F
      (retain (normDeg n) (oldCut A n n) f)
      (retain (normDeg (n-1:ℕ)) (oldCut A n (n-1)) g) := by
  simp only [discrepancy,LinearMap.sub_apply,product_apply]
  rw [old_actual ha hb hn,old_model ha hb (by omega : 0 < n),
    old_model ha hb (by omega : 0 < n-1)]

/-- 任意方向的旧差值等于新差值中对两端同时施加旧截断。 -/
theorem old_oriented (ha : 0 < A) (hb : A ≤ B) (hn : 2 ≤ n) (o : Bool) (F : Poly)
    (f g : Test Poly) :
    oriented o A n F f g = oriented o B n F
      (retain (leftMass o n) (oldCut A n (leftDegree o n)) f)
      (retain (rightMass o n) (oldCut A n (rightDegree o n)) g) := by
  cases o
  · exact old_discrepancy ha hb hn F g f
  · exact old_discrepancy ha hb hn F f g

/-- 任一测试恰由保留和删除两部分组装。 -/
theorem retain_deleted (w : Poly → ℝ) (t : ℝ) (f : Test Poly) :
    retain w t f + deleted w t f = f := by
  funext X
  rw [Pi.add_apply,retain,deleted]
  split <;> simp

/-- 只在第二端点施加旧截断时，差额完全落在第一端点新增的样本中。 -/
theorem return_eq (ha : 0 < A) (hb : A ≤ B) (hn : 2 ≤ n) (o : Bool) (F : Poly)
    (f g : Test Poly) :
    oriented o A n F f g =
      oriented o B n F f (retain (rightMass o n) (oldCut A n (rightDegree o n)) g) -
      oriented o B n F (deleted (leftMass o n) (oldCut A n (leftDegree o n)) f)
        (retain (rightMass o n) (oldCut A n (rightDegree o n)) g) := by
  rw [old_oriented ha hb hn,eq_sub_iff_add_eq,← LinearMap.add_apply,← map_add,
    retain_deleted]

end

end FFSum.Pattern.Degree

end PatternReturn

section PatternHalfShift

/-!
# 细截断下的半长内段

先将原始截断下的实测和独立模型同时还原到细截断。
完整端点的旧截断可以视为次数型测试的一部分，
另一端点新增的样本由不等截断删除规则负责。
-/

namespace FFSum.Pattern.Degree

open Finset
open scoped Classical

noncomputable section

variable {o : Bool} {A n : ℕ} {F : Poly} {a b : Test Poly}

/-- 两个截断同时可用时的有限假设。 -/
structure Corridor (A n : ℕ) (F : Poly) : Prop extends Working A n F where
  large : 2 ≤ n
  coarse : 1 ≤ n/A
  degree : ∀ o, 400 ≤ leftDegree o n
  mesh : ∀ o, 1/(leftDegree o n:ℝ) ≤ edgeWidth A
  fine : ∀ o, UnsignedControl (A^10) 16 (inside A) rowError (leftMass o n)
    (oriented o (A^10) n F)

/-- 降低粗糙度后，所有带半长间隔的子集测试都仍受控。 -/
theorem Corridor.lower (h : Corridor A n F) (o : Bool) (ha : ByDegree a) (hb : ByDegree b)
    (hu : ∀ S, |a S| ≤ 1) (hv : ∀ S, |b S| ≤ 1)
    (hs : ∀ S, a S ≠ 0 → mass (leftMass o n) S ≤ inside A)
    (ht : ∀ S, b S ≠ 0 → mass (rightMass o n) S ≤ 45/100) :
    |oriented o A n F (unsigned a) (signed b)| ≤ 2*rowError := by
  have hA : 0 < A := by have := h.size; omega
  have hh : A ≤ A^10 := Nat.le_self_pow (by decide : (10:ℕ) ≠ 0) _
  have hw : 1 ≤ amplitude (A^10) := one_le_pow₀
    (by exact_mod_cast (show 1 ≤ A^10 by omega))
  have he : inside A ≤ 1/2 := sub_le_self _ (by unfold edgeWidth; positivity)
  have hx := (h.signedRows o).unequal _ _ ha hb hu hv
    (fun S hn => (hs S hn).trans he) ht
  have hc := h.fine o ((unit_growth hu).enlarge zero_le_one (by decide) hw)
    ((((unit_growth hv).signed le_rfl zero_le_one).retain (rightMass o n)
      (oldCut A n (rightDegree o n))).enlarge zero_le_one (by decide) hw)
    (hb.signed.keep _ _) hs
  rw [return_eq hA hh h.large,two_mul]
  exact (abs_sub _ _).trans (add_le_add hc hx)

/-- 实测双线性型在任意方向保持正性。 -/
theorem dominates_act (o : Bool) (A n : ℕ) (F : Poly) : Dominates (actAt o A n F) := by
  cases o
  · exact Dominates.flip (actual_dominates _ _ _)
  · exact actual_dominates _ _ _

/-- 独立模型在任意方向保持正性。 -/
theorem dominates_mod (o : Bool) (A n : ℕ) : Dominates (modAt o A n) :=
  product_dominates _ _ _

/-- 若两侧由正测试支配，则差值不超过正测试的差值加两份模型代价。 -/
theorem absolute_control {a' b' : Test Poly}
    (ha : ∀ S, |a S| ≤ a' S) (hb : ∀ T, |b T| ≤ b' T)
    (hΔ : |oriented o A n F a' b'| ≤ rowError)
    (hm : modAt o A n a' b' ≤ rowError) :
    |oriented o A n F a b| ≤ 3*rowError := by
  have hx := dominates_act o A n F ha hb
  have hy := dominates_mod o A n ha hb
  rw [oriented_eq,LinearMap.sub_apply,LinearMap.sub_apply] at hΔ ⊢
  exact (abs_sub _ _).trans (by linarith only [hx,hy,(abs_le.mp hΔ).2,hm])

/-- 单个有符号和的绝对值受其绝对系数无符号和支配。 -/
theorem signed_plain_le (b : Test Poly) (S : Finset Poly) :
    |signed b S| ≤ unsigned (fun T => |b T|) S := by
  rw [abs_signed]
  exact abs_sum_le_sum_abs _ _

/-- 保留阈值与绝对值系数支配相容。 -/
theorem retain_plain_le (w : Poly → ℝ) (t : ℝ) (a : Test Poly) (S : Finset Poly) :
    |retain w t (unsigned a) S| ≤ retain w t (unsigned fun T => |a T|) S := by
  rw [retain,retain]
  split
  · exact abs_sum_le_sum_abs _ _
  · exact abs_zero.le

end

end FFSum.Pattern.Degree

end PatternHalfShift
