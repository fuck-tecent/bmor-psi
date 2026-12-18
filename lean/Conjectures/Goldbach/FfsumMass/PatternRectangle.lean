import Mathlib

section PatternBasic

/-!
# 因子模式上的标记与互补

依据 Chen 的 critical_polynomials 第 17、19 节。用有限集 X 中的元素标号各个
不同的因子。两个因子可以同次数，即质量函数 w 无须单射。多项式取次数 d 时，
因子的质量是其次数除以 d。互补恒等式只用总质量为一，不依赖基域。

证明将论文中单独处理半质量平局项的步骤并入一次补集换元。
全体子集上的常数系数由容斥直接消掉，故线性系数中的中心 c 可任取。
-/

namespace FFSum.Pattern

open Finset

noncomputable section

variable {α : Type*}

/-- 一组带标号因子的总质量。 -/
def mass (w : α → ℝ) (S : Finset α) : ℝ := ∑ x ∈ S, w x

/-- 因子个数的奇偶符号。 -/
def sign (S : Finset α) : ℝ := (-1:ℝ)^S.card

/-- 恰有一个因子的实数指示函数。 -/
def single (X : Finset α) : ℝ := if X.card = 1 then 1 else 0

/-- 截断到半质量，恰为一半时两个互补子集各占一半。 -/
def half (s : ℝ) : ℝ := if s < 1/2 then 1 else if s = 1/2 then 1/2 else 0

/-- 无符号测试对所有标记求和，系数 a 可自带标记内部的符号。 -/
def unsigned (a : Finset α → ℝ) (X : Finset α) : ℝ := ∑ S ∈ X.powerset, a S

/-- 有符号测试在无符号测试前乘上整个端点的符号。 -/
def signed (a : Finset α → ℝ) (X : Finset α) : ℝ := sign X * unsigned a X

/-- 标量质量函数附上标记自身的奇偶符号。 -/
def scalar (w : α → ℝ) (f : ℝ → ℝ) (S : Finset α) : ℝ := sign S * f (mass w S)

/-- 以 c 为中心的半质量截断线性权。 -/
def ramp (c s : ℝ) : ℝ := half s * (c-s)

/-- 论文第 19 节的带负号标记测试，保留参数 c。 -/
def marked (w : α → ℝ) (c : ℝ) (X : Finset α) : ℝ := -signed (scalar w (ramp c)) X

/-- 将标记测试限定在指定的质量区间。 -/
def markedOn (w : α → ℝ) (c : ℝ) (I : Set ℝ) (X : Finset α) : ℝ :=
  -signed (scalar w (I.indicator (ramp c))) X

/-- 正规化的模式一定非空。 -/
theorem nonempty_of_mass {w : α → ℝ} {X : Finset α} (h : mass w X = 1) : X.Nonempty := by
  by_contra he
  rw [not_nonempty_iff_eq_empty.mp he] at h
  simp [mass] at h

/-- 单个新标号使奇偶符号反向。 -/
theorem sign_insert [DecidableEq α] {x : α} {S : Finset α} (hx : x ∉ S) :
    sign (insert x S) = -sign S := by
  rw [sign, card_insert_of_notMem hx, pow_succ, sign, mul_neg_one]

/-- 奇偶符号的平方为一。 -/
theorem sign_sq (X : Finset α) : sign X * sign X = 1 := by
  rw [sign, ← mul_pow, neg_one_mul, neg_neg, one_pow]

/-- 整个模式和子集的符号之积就是余集符号。 -/
theorem sign_sdiff [DecidableEq α] {X S : Finset α} (h : S ⊆ X) :
    sign (X \ S) = sign X * sign S := by
  have he : sign X = sign (X \ S) * sign S := by
    unfold sign
    rw [← pow_add, card_sdiff_add_card_eq_card h]
  rw [he, mul_assoc, sign_sq, mul_one]

/-- 余集质量等于总质量减去子集质量。 -/
theorem mass_sdiff [DecidableEq α] (w : α → ℝ) {X S : Finset α} (h : S ⊆ X) :
    mass w (X \ S) = mass w X - mass w S :=
  eq_sub_iff_add_eq.mpr (sum_sdiff h)

/-- 互补质量的半权相加为一，包含半质量平局。 -/
theorem half_compl (s : ℝ) : half (1-s) = 1 - half s := by
  unfold half
  rcases lt_trichotomy s (1/2) with h | h | h
  · have hl : 1/2 < 1-s := by linarith
    rw [ite_eq_right (not_lt.mpr hl.le), ite_eq_right hl.ne', ite_eq_left h, sub_self]
  · norm_num [h]
  · have hl : 1-s < 1/2 := by linarith
    rw [ite_eq_left hl, ite_eq_right (not_lt.mpr h.le), ite_eq_right h.ne', sub_zero]

/-- 非空模式所有子集的符号和为零。用一个固定标号对消。 -/
theorem sign_sum_zero {X : Finset α} (h : X.Nonempty) : unsigned sign X = 0 := by
  classical
  obtain ⟨x,hx⟩ := h
  unfold unsigned
  rw [← insert_erase hx, sum_powerset_insert (notMem_erase x X), ← sum_add_distrib]
  refine sum_eq_zero fun S hS => ?_
  rw [sign_insert (notMem_mono (mem_powerset.mp hS) (notMem_erase x X)), add_neg_cancel]

/-- 对所有标记作取补换元。该等式不需要各因子质量互异。 -/
theorem unsigned_compl [DecidableEq α] (X : Finset α) (a : Finset α → ℝ) :
    unsigned a X = ∑ S ∈ X.powerset, a (X \ S) := by
  have hback (S : Finset α) (hS : S ∈ X.powerset) : X \ (X \ S) = S := by
    have hs := mem_powerset.mp hS
    ext x
    simp only [mem_sdiff]
    exact ⟨fun hx => by by_contra hn; exact hx.2 ⟨hx.1,hn⟩,
      fun hx => ⟨hs hx,fun h => h.2 hx⟩⟩
  -- 取补是幂集上的对合，对每个子集只计一次。
  symm
  exact sum_bij' (fun S _ => X \ S) (fun S _ => X \ S)
    (fun _ _ => mem_powerset.mpr sdiff_subset) (fun _ _ => mem_powerset.mpr sdiff_subset)
    hback hback (fun _ _ => rfl)

/-- 完整线性除数和检测一个因子。空余集给该因子的质量，非空余集由容斥抵消。 -/
theorem affine_single (w : α → ℝ) (X : Finset α) (h : mass w X = 1) (c : ℝ) :
    unsigned (scalar w (fun t => c-t)) X = single X := by
  classical
  obtain ⟨x,hx⟩ := nonempty_of_mass h
  let R := X.erase x
  have hxR : x ∉ R := notMem_erase x X
  have hX : insert x R = X := insert_erase hx
  -- 成对比较 S 与 insert x S。常数 c 与质量 m(S) 一起消去。
  have pair : unsigned (scalar w (fun t => c-t)) X = unsigned sign R * w x := by
    unfold unsigned
    rw [← hX, sum_powerset_insert hxR, ← sum_add_distrib, sum_mul]
    refine sum_congr rfl fun S hS => ?_
    have hxs := notMem_mono (mem_powerset.mp hS) hxR
    simp only [scalar, mass, sign_insert hxs, sum_insert hxs]
    ring
  rw [pair]
  by_cases he : R = ∅
  · rw [he, insert_empty] at hX
    have hw : w x = 1 := by simpa [← hX, mass] using h
    simp [he, unsigned, sign, hw, ← hX, single]
  · have hp : X.card ≠ 1 := by
      have hc := card_insert_of_notMem hxR
      rw [hX] at hc
      have ht := card_pos.mpr (nonempty_iff_ne_empty.mpr he)
      omega
    rw [sign_sum_zero (nonempty_iff_ne_empty.mpr he), zero_mul, single, ite_eq_right hp]

/-- 取补后，原标记的整体符号消失，且半质量截断变为其补权。 -/
theorem marked_compl (w : α → ℝ) (X : Finset α) (h : mass w X = 1) (c : ℝ) :
    marked w c X = unsigned (scalar w (fun s => (1-half s)*(1-c-s))) X := by
  classical
  unfold marked signed
  rw [unsigned_compl X, mul_sum, ← sum_neg_distrib]
  refine sum_congr rfl fun S hS => ?_
  have hs := mem_powerset.mp hS
  simp only [scalar, ramp, mass_sdiff w hs, h, half_compl, sign_sdiff hs]
  -- 两个整体符号相乘后为一。
  linear_combination -sign S * ((1 - half (mass w S)) * (c-(1-mass w S))) * sign_sq X

/-- 单因子测试分解成一个有符号标记测试与一个无符号测试。 -/
theorem single_decompose (w : α → ℝ) (X : Finset α) (h : mass w X = 1) (c : ℝ) :
    single X = marked w c X + unsigned (scalar w (ramp (1-c))) X := by
  rw [marked_compl w X h c, ← affine_single w X h (1-c)]
  unfold unsigned
  rw [← sum_add_distrib]
  refine sum_congr rfl fun S _ => ?_
  unfold scalar ramp
  ring

/-- 常用的中心 1/2 情形。 -/
theorem single_half (w : α → ℝ) (X : Finset α) (h : mass w X = 1) :
    single X = (1-sign X) * unsigned (scalar w (ramp (1/2))) X := by
  rw [single_decompose w X h (1/2), show (1:ℝ)-1/2 = 1/2 by norm_num]
  unfold marked signed
  ring

end

end FFSum.Pattern

end PatternBasic

section PatternLow

/-!
# 小标记消去的三条恒等式

Chen 第 19 节的行估计在特征三时有额外余量。因此可以先去掉含质量小于
0.26 的因子的模式，余下至多三个因子。N₁ 是质量不超过一半的单因子数，
恰为一半时计一半。M 是质量落在闭区间 [0.2795,0.441] 的单因子数。
这些计数没有限制各个质量互异。

全体子集在取补下对称，故半权和恰为幂集大小的一半。大因子模式中只需减去
空集就得到 N₁，在长度 1、2、3 上分别为 0、1、3。由此直接验证三条等式。
-/

namespace FFSum.Pattern

open Finset

noncomputable section

variable {α : Type*}

/-- 模式中的所有因子质量至少为 d。 -/
def Large (w : α → ℝ) (d : ℝ) (X : Finset α) : Prop := ∀ x ∈ X, d ≤ w x

/-- 一个单因子的半质量标记。 -/
def oneHalf (w : α → ℝ) (S : Finset α) : ℝ :=
  if S.card = 1 then half (mass w S) else 0

/-- 只保留质量适宜的单因子标记。 -/
def oneBand (w : α → ℝ) (S : Finset α) : ℝ :=
  if S.card = 1 ∧ (559/2000:ℝ) ≤ mass w S ∧ mass w S ≤ 441/1000 then 1 else 0

/-- 计平局半权的单因子数。 -/
def N₁ (w : α → ℝ) (X : Finset α) : ℝ := unsigned (oneHalf w) X

/-- 中间质量区间里的单因子数。 -/
def M (w : α → ℝ) (X : Finset α) : ℝ := unsigned (oneBand w) X

/-- 阈值降低保持大因子条件。 -/
theorem Large.mono {w : α → ℝ} {d e : ℝ} {X : Finset α} (hd : Large w d X)
    (he : e ≤ d) : Large w e X := fun x hx => he.trans (hd x hx)

/-- 子集质量至少为因子个数乘最小质量。 -/
theorem mass_lower {w : α → ℝ} {d : ℝ} {X S : Finset α} (hd : Large w d X)
    (hs : S ⊆ X) : S.card * d ≤ mass w S := by
  simpa only [mass, sum_const, nsmul_eq_mul] using
    (sum_le_sum (s := S) (f := fun _ => d) (g := w) fun x hx => hd x (hs hx))

/-- 当每个因子质量严格超过四分之一，模式长度只可能是 1、2、3。 -/
theorem card_cases {w : α → ℝ} {d : ℝ} {X : Finset α} (h : mass w X = 1)
    (hd : Large w d X) (h₀ : 1/4 < d) : X.card = 1 ∨ X.card = 2 ∨ X.card = 3 := by
  have hz := card_pos.mpr (nonempty_of_mass h)
  have ht := mass_lower hd (Subset.refl X)
  rw [h] at ht
  by_contra hn
  have hc : (4:ℝ) ≤ X.card := by exact_mod_cast (show 4 ≤ X.card by omega)
  nlinarith

/-- 取补得到半权和的精确值。 -/
theorem unsigned_half {w : α → ℝ} {X : Finset α} (h : mass w X = 1) :
    2 * unsigned (fun S => half (mass w S)) X = (2:ℝ)^X.card := by
  classical
  rw [two_mul]
  conv_lhs => lhs; rw [unsigned_compl X]
  unfold unsigned
  rw [← sum_add_distrib]
  calc
    _ = ∑ _S ∈ X.powerset, (1:ℝ) := by
      refine sum_congr rfl fun S hS => ?_
      rw [mass_sdiff w (mem_powerset.mp hS), h, half_compl, sub_add_cancel]
    _ = _ := by simp

/-- 质量大于四分之一时，除空集以外只有单因子标记可贡献半权。 -/
theorem N₁_eq {w : α → ℝ} {d : ℝ} {X : Finset α} (h : mass w X = 1)
    (hd : Large w d X) (h₀ : 1/4 < d) : 2 * (1 + N₁ w X) = (2:ℝ)^X.card := by
  classical
  rw [← unsigned_half h]
  congr 1
  have he : (1:ℝ) = ∑ S ∈ X.powerset, if S = ∅ then (1:ℝ) else 0 := by simp
  unfold N₁ unsigned
  rw [he, ← sum_add_distrib]
  refine sum_congr rfl fun S hS => ?_
  by_cases hs : S = ∅
  · norm_num [hs,oneHalf,half,mass]
  rw [ite_eq_right hs, zero_add, oneHalf]
  by_cases hc : S.card = 1
  · rw [ite_eq_left hc]
  -- 至少两个因子时质量严格超过一半。
  have ht := mass_lower hd (mem_powerset.mp hS)
  have hz := card_pos.mpr (nonempty_iff_ne_empty.mpr hs)
  have hc' : (2:ℝ) ≤ S.card := by exact_mod_cast (show 2 ≤ S.card by omega)
  have hm : 1/2 < mass w S := by nlinarith
  simp only [ite_eq_right hc, half, ite_eq_right (not_lt.mpr hm.le), ite_eq_right hm.ne']

/-- 小于 0.33 的标记可用空标记符号测试和 N₁ 消去。 -/
theorem single_small {w : α → ℝ} {X : Finset α} (h : mass w X = 1)
    (hd : Large w (26/100) X) : single X = 2/3 - sign X/3 - N₁ w X/3 := by
  have hn := N₁_eq h hd (by norm_num)
  rcases card_cases h hd (by norm_num) with hc | hc | hc <;>
    norm_num [single,sign,hc] at hn ⊢ <;> linarith

/-- 对具有三个大因子的模式，每一个单因子都在指定的中间区间里。 -/
theorem M_three {w : α → ℝ} {X : Finset α} (h : mass w X = 1)
    (hd : Large w (559/2000) X) (hc : X.card = 3) : M w X = N₁ w X := by
  classical
  refine sum_congr rfl fun S hS => ?_
  by_cases hk : S.card = 1
  · have hs := mem_powerset.mp hS
    -- 标记和余集的因子数分别为一与二。对两者应用阈值下界。
    have ht := mass_lower hd hs
    have hr := mass_lower hd (show X \ S ⊆ X from sdiff_subset)
    rw [mass_sdiff w hs, h, card_sdiff_of_subset hs, hc, hk] at hr
    norm_num [hk] at hr ht
    have hl : 559/2000 ≤ mass w S := by linarith
    have hu : mass w S ≤ 441/1000 := by linarith
    have hm : mass w S < 1/2 := by linarith
    simp only [oneBand, ite_eq_left (And.intro hk (And.intro hl hu)), oneHalf,
      ite_eq_left hk, half, ite_eq_left hm]
  · simp [oneBand,oneHalf,hk]

/-- 只有一个因子时，因子质量为一，区间标记数为零。 -/
theorem M_one {w : α → ℝ} {X : Finset α} (h : mass w X = 1) (hc : X.card = 1) :
    M w X = 0 := by
  refine sum_eq_zero fun S hS => ?_
  by_cases hk : S.card = 1
  · have hs := eq_of_subset_of_card_le (mem_powerset.mp hS) (by omega)
    norm_num [oneBand,hs,h]
  · simp [oneBand,hk]

/-- 中间标记用区间内的带符号单因子测试代替整体符号。 -/
theorem single_mid {w : α → ℝ} {X : Finset α} (h : mass w X = 1)
    (hd : Large w (559/2000) X) : single X = 1 - N₁ w X + (1 - sign X) * M w X/3 := by
  have hn := N₁_eq h hd (by norm_num)
  rcases card_cases h hd (by norm_num) with hc | hc | hc
  · rw [M_one h hc]
    norm_num [single,sign,hc] at hn ⊢
    linarith
  · norm_num [single,sign,hc] at hn ⊢
    linarith
  · rw [M_three h hd hc]
    norm_num [single,sign,hc] at hn ⊢
    linarith

/-- 两个低区交叉时，近零标记仅剩空集。空集所带的整体符号也可同样消去。 -/
theorem sign_mid {w : α → ℝ} {X : Finset α} (h : mass w X = 1)
    (hd : Large w (559/2000) X) : sign X = -1 + 2*N₁ w X - (1 - sign X) * M w X := by
  linarith [single_small h (hd.mono (by norm_num)), single_mid h hd]

end

end FFSum.Pattern

end PatternLow

section PatternCut

/-!
# 半质量标记的截断和支撑

以 c = 1/2 为中心时，恰在一半的标记系数为零，因此下述分割全用左闭右开区间。
两个低区分别用单因子短展开消去。余下区间再按矩形法的网格细分。
-/

namespace FFSum.Pattern

open Finset

noncomputable section

variable {α : Type*}

/-- 模式的所有因子非负时，子集质量非负。 -/
theorem mass_nonneg {w : α → ℝ} {X S : Finset α}
    (hd : Large w 0 X) (hs : S ⊆ X) : 0 ≤ mass w S := by
  simpa only [mul_zero] using mass_lower hd hs

/-- 大因子模式中，每个非空标记都至少达到相同下界。 -/
theorem mass_nonempty {w : α → ℝ} {X S : Finset α} {d : ℝ}
    (hd : Large w d X) (hs : S ⊆ X) (hn : S.Nonempty) (h₀ : 0 ≤ d) :
    d ≤ mass w S := by
  have hc : (1:ℝ) ≤ S.card := by exact_mod_cast (show 1 ≤ S.card from card_pos.mpr hn)
  exact (le_mul_of_one_le_left h₀ hc).trans (mass_lower hd hs)

/-- 达到或超过半质量时截断线性权为零。 -/
theorem ramp_half_zero {s : ℝ} (hs : 1/2 ≤ s) : ramp (1/2) s = 0 := by
  rcases hs.eq_or_lt with h | h
  · rw [← h, ramp, sub_self, mul_zero]
  · simp only [ramp,half,ite_eq_right (not_lt.mpr h.le),ite_eq_right h.ne',zero_mul]

/-- 在本区间内线性权不含半权修正。 -/
theorem ramp_half_lt {s : ℝ} (hs : s < 1/2) : ramp (1/2) s = 1/2 - s := by
  rw [ramp,half,ite_eq_left hs,one_mul]

/-- 中心取一半的全部标记恰好等于左半区间标记。 -/
theorem marked_eq {w : α → ℝ} {X : Finset α} (hd : Large w 0 X) :
    marked w (1/2) X = markedOn w (1/2) (Set.Ico 0 (1/2)) X := by
  unfold marked markedOn signed unsigned
  congr 2
  refine sum_congr rfl fun S hS => ?_
  have hs := mass_nonneg hd (mem_powerset.mp hS)
  unfold scalar
  by_cases h : mass w S < 1/2
  · rw [Set.indicator_of_mem (Set.mem_Ico.mpr ⟨hs,h⟩)]
  · rw [Set.indicator_of_notMem (fun h' => h (Set.mem_Ico.mp h').2),ramp_half_zero (le_of_not_gt h)]

/-- 在任一内部断点处把标记测试精确切成两段。 -/
theorem markedOn_split (w : α → ℝ) (c : ℝ) (X : Finset α) {a u b : ℝ}
    (ha : a ≤ u) (hb : u ≤ b) :
    markedOn w c (Set.Ico a b) X =
      markedOn w c (Set.Ico a u) X + markedOn w c (Set.Ico u b) X := by
  unfold markedOn signed unsigned
  rw [← neg_add, ← mul_add, ← sum_add_distrib]
  congr 2
  refine sum_congr rfl fun S _ => ?_
  unfold scalar
  rw [← mul_add]
  congr 1
  by_cases h : mass w S < u
  · have he : mass w S ∉ Set.Ico u b := fun ht => h.not_ge ht.1
    rw [Set.indicator_of_notMem he,add_zero]
    simp only [Set.indicator,Set.mem_Ico,
      h,h.trans_le hb,and_true]
  · have he : mass w S ∉ Set.Ico a u := fun ht => h ht.2
    have hu := le_of_not_gt h
    rw [Set.indicator_of_notMem he,zero_add]
    simp only [Set.indicator,Set.mem_Ico,
      hu,ha.trans hu,true_and]

/-- 同一格点序列连续拼接后，各段恰好组成原区间。 -/
theorem markedOn_sum (w : α → ℝ) (c : ℝ) (X : Finset α) (p : ℕ → ℝ)
    (n : ℕ) (hp : ∀ i < n, p i ≤ p (i+1)) :
    markedOn w c (Set.Ico (p 0) (p n)) X =
      ∑ i ∈ range n, markedOn w c (Set.Ico (p i) (p (i+1))) X := by
  have h0 (k : ℕ) (hk : k ≤ n) : p 0 ≤ p k := by
    induction k with
    | zero => exact le_rfl
    | succ k ih => exact (ih (by omega)).trans (hp k hk)
  induction n with
  | zero => simp [markedOn,signed,unsigned,scalar]
  | succ n ih =>
    rw [sum_range_succ, markedOn_split w c X (h0 n (by omega)) (hp n (by omega))]
    rw [ih (fun i hi => hp i (by omega)) (fun k hk => h0 k (by omega))]

/-- 在最小因子下界以下仅有空标记，因而此测试是整体符号乘常数。 -/
theorem markedOn_tiny {w : α → ℝ} (c : ℝ) {X : Finset α} {d : ℝ}
    (hd : Large w d X) (h₀ : 0 < d) :
    markedOn w c (Set.Ico 0 d) X = -(sign X * c) := by
  classical
  unfold markedOn signed unsigned
  rw [sum_eq_single_of_mem (∅ : Finset α) (mem_powerset.mpr (empty_subset X))]
  · norm_num [scalar,sign,mass,Set.indicator,h₀,ramp,half]
  · intro S hS hn
    have h := mass_nonempty hd (mem_powerset.mp hS) (nonempty_iff_ne_empty.mpr hn) h₀.le
    rw [scalar, Set.indicator_of_notMem (fun ht : mass w S ∈ Set.Ico 0 d => h.not_gt ht.2), mul_zero]

/-- 本文所需的两段低标记及剩余高标记。 -/
theorem marked_low_high {w : α → ℝ} {X : Finset α} (hd : Large w 0 X) :
    marked w (1/2) X =
      markedOn w (1/2) (Set.Ico 0 (33/100)) X +
      markedOn w (1/2) (Set.Ico (33/100) (36/100)) X +
      markedOn w (1/2) (Set.Ico (36/100) (1/2)) X := by
  rw [marked_eq hd,
      markedOn_split w _ _ (show (0:ℝ) ≤ 36/100 by norm_num) (by norm_num),
      markedOn_split w _ _ (show (0:ℝ) ≤ 33/100 by norm_num) (by norm_num)]

/-- 近零小标记与中间标记交叉时的精确替换。 -/
theorem markedOn_low_cross {w : α → ℝ} {X : Finset α} (h : mass w X = 1)
    (hd : Large w (559/2000) X) :
    markedOn w (1/2) (Set.Ico 0 (1/10)) X =
      -((-1 + 2*N₁ w X - (M w X - signed (oneBand w) X)) * (1/2)) := by
  rw [markedOn_tiny _ (hd.mono (show (1:ℝ)/10 ≤ 559/2000 by norm_num)) (by norm_num)]
  have he : M w X - signed (oneBand w) X = (1 - sign X) * M w X := by
    rw [signed, M, sub_mul, one_mul]
  rw [he, ← sign_mid h hd]

end

end FFSum.Pattern

end PatternCut

section PatternUnion

/-!
# 两个标记的并与不交分解

乘积标记不能简单地把两个质量相加，因为同一个因子可能被两次选到。
把每个有序标记对送到它的并，便得到一个普通标记测试。相交的标记对
用于未标记平方，不交的标记对用于把该平方放在首个标记的补集里。
-/

namespace FFSum.Pattern

open Finset

noncomputable section

variable {α : Type*} [DecidableEq α]

/-- 把一对标记按并集收集，f 可包含内部的任意权。 -/
def collect (f : Finset α → Finset α → ℝ) (U : Finset α) : ℝ :=
  ∑ S ∈ U.powerset, ∑ T ∈ U.powerset, if S ∪ T = U then f S T else 0

/-- 只要目标并仍为 U，把两个标记的取值范围拓展到整个模式不会增添非零项。 -/
private theorem collect_extend (f : Finset α → Finset α → ℝ) {U X : Finset α} (h : U ⊆ X) :
    collect f U = ∑ S ∈ X.powerset, ∑ T ∈ X.powerset, if S ∪ T = U then f S T else 0 := by
  have hp := powerset_mono.mpr h
  calc
    _ = ∑ S ∈ U.powerset, ∑ T ∈ X.powerset, if S ∪ T = U then f S T else 0 := by
      refine sum_congr rfl fun S _ => sum_subset hp ?_
      intro T _ ht
      refine ite_eq_right fun he => ht (mem_powerset.mpr ?_)
      rw [← he]
      exact subset_union_right
    _ = _ := by
      refine sum_subset hp fun S _ hs => sum_eq_zero fun T _ => ?_
      refine ite_eq_right fun he => hs (mem_powerset.mpr ?_)
      rw [← he]
      exact subset_union_left

/-- 收集后的无符号测试等于直接对两个标记求和。 -/
theorem unsigned_collect (f : Finset α → Finset α → ℝ) (X : Finset α) :
    unsigned (collect f) X = ∑ S ∈ X.powerset, ∑ T ∈ X.powerset, f S T := by
  calc
    _ = ∑ U ∈ X.powerset, ∑ S ∈ X.powerset, ∑ T ∈ X.powerset,
          if S ∪ T = U then f S T else 0 :=
      sum_congr rfl fun _ hU => collect_extend f (mem_powerset.mp hU)
    _ = _ := by
      -- 将目标并的求和移到最内层，每对恰有一个合格的并集。
      rw [sum_comm]
      refine sum_congr rfl fun S hS => ?_
      rw [sum_comm]
      refine sum_congr rfl fun T hT => ?_
      have hu := mem_powerset.mpr (union_subset (mem_powerset.mp hS) (mem_powerset.mp hT))
      simp only [sum_ite_eq,ite_eq_left hu]

/-- 非零的并标记必由至少一对非零贡献产生。 -/
theorem collect_ne {f : Finset α → Finset α → ℝ} {U : Finset α} (h : collect f U ≠ 0) :
    ∃ S T : Finset α, S ∪ T = U ∧ f S T ≠ 0 := by
  obtain ⟨S,_,hs⟩ := exists_ne_zero_of_sum_ne_zero h
  obtain ⟨T,_,ht⟩ := exists_ne_zero_of_sum_ne_zero hs
  by_cases he : S ∪ T = U
  · rw [ite_eq_left he] at ht
    exact ⟨S,T,he,ht⟩
  · rw [ite_eq_right he] at ht
    exact (ht rfl).elim

/-- 有重叠的两组标记相乘所产生的并标记系数。 -/
def joinMark (a b : Finset α → ℝ) : Finset α → ℝ := collect fun S T => a S * b T

/-- 有重叠时的展开给两个普通测试的乘积。 -/
theorem unsigned_joinMark (a b : Finset α → ℝ) (X : Finset α) :
    unsigned (joinMark a b) X = unsigned a X * unsigned b X := by
  rw [joinMark,unsigned_collect]
  simp only [unsigned,sum_mul,mul_sum]
  exact sum_comm

/-- 仅允许不交的两组标记，其并标记系数。 -/
def separate (a b : Finset α → ℝ) : Finset α → ℝ :=
  collect fun S T => if Disjoint S T then a S * b T else 0

/-- 不交时先取一个标记，随后只在它的补集上作第二次测试。 -/
theorem unsigned_separate (a b : Finset α → ℝ) (X : Finset α) :
    unsigned (separate a b) X = ∑ S ∈ X.powerset, a S * unsigned b (X \ S) := by
  rw [separate,unsigned_collect]
  refine sum_congr rfl fun S _ => ?_
  rw [unsigned,mul_sum]
  calc
    _ = ∑ T ∈ (X \ S).powerset, if Disjoint S T then a S * b T else 0 := by
      symm
      refine sum_subset (powerset_mono.mpr sdiff_subset) fun T ht hn => ?_
      exact ite_eq_right fun hd => hn
        (mem_powerset.mpr (subset_sdiff.mpr ⟨mem_powerset.mp ht,hd.symm⟩))
    _ = _ := by
      refine sum_congr rfl fun T ht => ?_
      exact ite_eq_left (subset_sdiff.mp (mem_powerset.mp ht)).2.symm

/-- 并标记非零时，内部两个标记的系数都非零。 -/
theorem joinMark_ne {a b : Finset α → ℝ} {U : Finset α} (h : joinMark a b U ≠ 0) :
    ∃ S T : Finset α, S ∪ T = U ∧ a S ≠ 0 ∧ b T ≠ 0 := by
  obtain ⟨S,T,he,ht⟩ := collect_ne h
  exact ⟨S,T,he,left_ne_zero_of_mul ht,right_ne_zero_of_mul ht⟩

/-- 不交并标记非零时，还可取出内部两个标记的不交性。 -/
theorem separate_ne {a b : Finset α → ℝ} {U : Finset α} (h : separate a b U ≠ 0) :
    ∃ S T : Finset α, S ∪ T = U ∧ Disjoint S T ∧ a S ≠ 0 ∧ b T ≠ 0 := by
  obtain ⟨S,T,he,ht⟩ := collect_ne h
  by_cases hd : Disjoint S T
  · rw [ite_eq_left hd] at ht
    exact ⟨S,T,he,hd,left_ne_zero_of_mul ht,right_ne_zero_of_mul ht⟩
  · rw [ite_eq_right hd] at ht
    exact (ht rfl).elim

/-- 非负质量下，并集的总质量不超过两组标记质量之和。 -/
theorem mass_union_le {w : α → ℝ} {S T : Finset α} (hw : Large w 0 (S ∪ T)) :
    mass w (S ∪ T) ≤ mass w S + mass w T := by
  have hm := mass_nonneg hw (show S ∩ T ⊆ S ∪ T from inter_subset_left.trans subset_union_left)
  unfold mass at *
  rw [← sum_union_inter]
  exact le_add_of_nonneg_right hm

/-- 不交并质量恰好相加。 -/
theorem mass_union {w : α → ℝ} {S T : Finset α} (hd : Disjoint S T) :
    mass w (S ∪ T) = mass w S + mass w T := sum_union hd

omit [DecidableEq α] in
/-- 限制到更小的模式保持因子下界。 -/
theorem Large.subset {w : α → ℝ} {d : ℝ} {S X : Finset α} (hw : Large w d X)
    (hs : S ⊆ X) : Large w d S := fun i hi => hw i (hs hi)

end

end FFSum.Pattern

end PatternUnion

section PatternSquare

/-!
# 未标记余部上的平方

依 Chen 的式 odd-square-insert。在第二个端点 Y 先标记 U，平方仅落在
Y \ U 上。所有因子质量达到 d 且 H ≤ d 时，平方为一。展开后标记质量
最多增加 2H，因此之后仍可应用严格小于半质量的无符号测试。
-/

namespace FFSum.Pattern

open Finset
open scoped Classical

noncomputable section

variable {α : Type*}

/-- 斜率为负、在 H 处截断的线性函数。 -/
def taper (H t : ℝ) : ℝ := max (1-t/H) 0

/-- 未标记余部上的非负平方。 -/
def sieve (w : α → ℝ) (H : ℝ) (X : Finset α) : ℝ :=
  (unsigned (scalar w (taper H)) X)^2

/-- 对初始标记本身施加因子质量下界，不约束标记外的因子。 -/
def retain (w : α → ℝ) (d : ℝ) (a : Finset α → ℝ) (S : Finset α) : ℝ :=
  if Large w d S then a S else 0

/-- 平方非负。 -/
theorem sieve_nonneg (w : α → ℝ) (H : ℝ) (X : Finset α) : 0 ≤ sieve w H X :=
  sq_nonneg _

/-- 无小因子时，初始标记的截断不改变权重。 -/
theorem retain_eq {w : α → ℝ} {d : ℝ} {S : Finset α}
    (h : Large w d S) (a : Finset α → ℝ) : retain w d a S = a S := ite_eq_left h

/-- 截断后非零的标记确实由大因子组成，且原系数非零。 -/
theorem retain_ne {w : α → ℝ} {d : ℝ} {S : Finset α} {a : Finset α → ℝ}
    (h : retain w d a S ≠ 0) : Large w d S ∧ a S ≠ 0 := by
  by_cases hd : Large w d S
  · exact ⟨hd,by rwa [retain_eq hd] at h⟩
  · exact (h (ite_eq_right hd)).elim

/-- 标量标记的截断支撑。 -/
theorem scalar_taper_lt {w : α → ℝ} {H : ℝ} {S : Finset α}
    (hH : 0 < H) (h : scalar w (taper H) S ≠ 0) : mass w S < H := by
  by_contra! he
  have ht := (one_le_div hH).mpr he
  exact h (by rw [scalar,taper,max_eq_right (sub_nonpos.mpr ht),mul_zero])

/-- 所有非空标记都达到截断点时只剩空集。 -/
theorem sieve_eq_one {w : α → ℝ} {H : ℝ} {X : Finset α}
    (hH : 0 < H) (hd : Large w H X) : sieve w H X = 1 := by
  unfold sieve unsigned
  rw [sum_eq_single_of_mem (∅ : Finset α) (mem_powerset.mpr (empty_subset X))]
  · norm_num [scalar,sign,taper,mass]
  · intro S hS hn
    have h := mass_nonempty hd (mem_powerset.mp hS) (nonempty_iff_ne_empty.mpr hn) hH.le
    by_contra hs
    exact h.not_gt (scalar_taper_lt hH hs)

/-- 下界为一减整体符号的非负性，在按奇偶模式取绝对值时使用。 -/
theorem one_sub_sign_nonneg (X : Finset α) : 0 ≤ 1 - sign X := by
  have h : |sign X| = 1 := by simp [sign,abs_pow]
  exact sub_nonneg.mpr ((le_abs_self _).trans h.le)

/-- 整体符号不改变绝对值。 -/
theorem abs_signed (a : Finset α → ℝ) (X : Finset α) :
    |signed a X| = |unsigned a X| := by simp [signed,abs_mul,sign,abs_pow]

variable [DecidableEq α]

/-- 把两个截断标记先按并集收集，再和初始标记作不交并。 -/
def expand (w : α → ℝ) (H : ℝ) (a : Finset α → ℝ) : Finset α → ℝ :=
  separate a (joinMark (scalar w (taper H)) (scalar w (taper H)))

/-- 并展开与只在初始标记的余部上插入平方完全相同。 -/
theorem unsigned_expand (w : α → ℝ) (H : ℝ) (a : Finset α → ℝ) (X : Finset α) :
    unsigned (expand w H a) X = ∑ S ∈ X.powerset, a S * sieve w H (X \ S) := by
  rw [expand,unsigned_separate]
  simp only [unsigned_joinMark,sieve,sq]

/-- 模式没有小因子时，先截断初始标记再插入平方，原测试值保持不变。 -/
theorem unsigned_expand_eq {w : α → ℝ} {d H : ℝ} {X : Finset α}
    (hH : 0 < H) (hHd : H ≤ d) (hd : Large w d X) (a : Finset α → ℝ) :
    unsigned (expand w H (retain w d a)) X = unsigned a X := by
  rw [unsigned_expand]
  refine sum_congr rfl fun S hS => ?_
  have hs := hd.subset (mem_powerset.mp hS)
  have hr := (hd.mono hHd).subset (show X \ S ⊆ X from sdiff_subset)
  rw [retain_eq hs,sieve_eq_one hH hr,mul_one]

/-- 对应的有符号测试也只在含小因子的模式上发生变化。 -/
theorem signed_expand_eq {w : α → ℝ} {d H : ℝ} {X : Finset α}
    (hH : 0 < H) (hHd : H ≤ d) (hd : Large w d X) (a : Finset α → ℝ) :
    signed (expand w H (retain w d a)) X = signed a X := by
  rw [signed,signed,unsigned_expand_eq hH hHd hd]

/-- 如果初始标记质量在 [l,e)，整个新标记质量就在 [l,e+2H)。 -/
theorem expand_support {w : α → ℝ} {l e H : ℝ} {U : Finset α}
    {a : Finset α → ℝ} (hH : 0 < H) (hw : Large w 0 U)
    (ha : ∀ S ⊆ U, a S ≠ 0 → mass w S ∈ Set.Ico l e)
    (hu : expand w H a U ≠ 0) : mass w U ∈ Set.Ico l (e + 2*H) := by
  obtain ⟨S,T,rfl,hd,hs,ht⟩ := separate_ne hu
  have hst := ha S subset_union_left hs
  have hwT := hw.subset (show T ⊆ S ∪ T from subset_union_right)
  rw [mass_union hd]
  refine ⟨hst.1.trans (le_add_of_nonneg_right (mass_nonneg hwT (Subset.refl _))), ?_⟩
  -- 两个内部标记可能重叠，因子非负保证它们的并质量至多是两者之和。
  obtain ⟨A,B,rfl,ha',hb'⟩ := joinMark_ne ht
  have hsum := mass_union_le hwT
  exact add_lt_add hst.2 (hsum.trans_lt (by
    rw [two_mul]
    exact add_lt_add (scalar_taper_lt hH ha') (scalar_taper_lt hH hb')))

/-- 先保留大因子单侧标记的实用版本。 -/
theorem expand_retain_support {w : α → ℝ} {l e H d : ℝ} {U : Finset α}
    {a : Finset α → ℝ} (hH : 0 < H) (hw : Large w 0 U)
    (ha : ∀ S ⊆ U, a S ≠ 0 → mass w S ∈ Set.Ico l e)
    (hu : expand w H (retain w d a) U ≠ 0) : mass w U ∈ Set.Ico l (e + 2*H) :=
  expand_support hH hw (fun S hs h => ha S hs (retain_ne h).2) hu

/-- 取绝对值时保留平方，只给初始标记系数取绝对值。 -/
theorem abs_signed_expand_le (w : α → ℝ) (H : ℝ) (a : Finset α → ℝ) (X : Finset α) :
    |signed (expand w H a) X| ≤ unsigned (expand w H (fun S => |a S|)) X := by
  rw [abs_signed,unsigned_expand,unsigned_expand]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine sum_le_sum fun S _ => ?_
  rw [abs_mul,abs_of_nonneg (sieve_nonneg w H _)]

end

end FFSum.Pattern

end PatternSquare

section PatternGridNat

/-!
# 矩形法的整数证书

对 Chen 第 19 节中间区域的矩形估计，取特征三的直接消去带和中心 1/2。
只需处理大标记 [0.45,0.5−η) 和小标记 [0.36,0.44)，其中 η=0.01/2^14。
大标记前八格等宽，接着十四格逐次减半，小标记十六格等宽。

下文采用固定分母，将每格的几何条件、密度常数选支、向上取整总和全部交给
内核的自然数运算核验。下一模块解释这些整数条件的实数含义。
-/

namespace FFSum.Pattern.Grid

open Finset

/-- 统一分母。最细步长为 1000 个单位，给辅助阈值留出取整空间。 -/
def D : ℕ := 1638400000

/-- 大标记一侧的分点。 -/
def x (i : ℕ) : ℕ := if i ≤ 8 then D*(90+i)/200 else D/2 - 1000*2^(22-i)

/-- 小标记一侧的分点。 -/
def y (j : ℕ) : ℕ := D*(72+j)/200

/-- 每格存储四个边界、两次删除的阈值以及未标记平方的两倍支撑。 -/
structure Cell where
  a : ℕ
  b : ℕ
  l : ℕ
  e : ℕ
  dx : ℕ
  dy : ℕ
  r : ℕ

/-- 先确定第二坐标的删除阈值，插入平方后再确定第一坐标的删除阈值。 -/
def cell (i j : ℕ) : Cell :=
  let dy := 99*(D-2*x (i+1))/100
  let r := min ((D-2*y (j+1))/6) (199*dy/100)
  let dx := 99*(D-2*y (j+1)-2*r)/100
  ⟨x i,x (i+1),y j,y (j+1),dx,dy,r⟩

/-- 区间次序、两次删除与平方支撑的严格裕量，以及三个密度上界的分支判据。 -/
abbrev Valid (p : Cell) : Prop :=
  0 < p.a ∧ p.a < p.b ∧ 2*p.b < D ∧ 0 < p.l ∧ p.l < p.e ∧ p.e < p.a ∧
  0 < p.dy ∧ p.dy+2*p.b < D ∧ 3*p.dy < D+p.a ∧ p.dy < p.l ∧
  0 < p.r ∧ p.r < 2*p.dy ∧ 2*(p.e+p.r) < D ∧
  0 < p.dx ∧ p.dx < p.l ∧ p.dx+2*(p.e+p.r) < D ∧
  3*p.dx ≤ 2*p.a ∧ 3*p.dx ≤ 2*(D-p.b) ∧ 3*p.dy ≤ 2*p.l

/-- 直接签名消去带或边缘消去带内的整格。 -/
abbrev Skip (p : Cell) : Prop := 3*p.b < D+p.l ∨ 6*D < 8*p.a+5*p.l

/-- 矩形代价的分子，两段线性权积分的分母与密度项约分后得到系数四。 -/
def num (p : Cell) : ℕ := 4*(p.b-p.a)*(D-p.a-p.b)*(p.e-p.l)*(D-p.l-p.e)

/-- 两个删除阈值和平方支撑贡献的分母。 -/
def den (p : Cell) : ℕ := 27*p.dx*p.dx*p.dy*p.r

/-- 每格上取整到百万分之一，直接消去的格不计。 -/
def cap (p : Cell) : ℕ := if Skip p then 0 else 1000000*num p / den p + 1

/-- 检查前 n 项，使用自然数递归来避免幂集式的证明项。 -/
private def check (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => check f n && f n

/-- 从全部检查通过提取单项。 -/
private theorem checked {f : ℕ → Bool} {n i : ℕ} (h : check f n = true)
    (hi : i < n) : f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [check, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
    · exact ih h.1 hlt
    · exact h.2

/-- 逐项整数加法。 -/
private def tally (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => tally f n + f n

/-- 整数累加与常用的有限和一致。 -/
private theorem tally_eq (f : ℕ → ℕ) (n : ℕ) : tally f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [tally]
  | succ n ih => rw [tally,ih,sum_range_succ]

/-- 全部 352 个方格的几何条件由内核逐个检查。 -/
private theorem check_all :
    check (fun i => check (fun j => decide (Valid (cell i j))) 16) 22 = true := by
  decide +kernel

/-- 任一格满足全部严格条件。 -/
theorem valid {i j : ℕ} (hi : i < 22) (hj : j < 16) : Valid (cell i j) := by
  have hr : check (fun k => decide (Valid (cell i k))) 16 = true :=
    checked (f := fun a => check (fun b => decide (Valid (cell a b))) 16)
      (n := 22) (i := i) check_all hi
  have hc : decide (Valid (cell i j)) = true :=
    checked (f := fun b => decide (Valid (cell i b))) (n := 16) (i := j) hr hj
  exact of_decide_eq_true hc

/-- 内核验证整数加法的最终结果，不使用外部生成的数表。 -/
private theorem sum_all :
    tally (fun i => tally (fun j => cap (cell i j)) 16) 22 = 315237 := by
  decide +kernel

/-- 全部矩形的总预算，每一单位代表百万分之一。 -/
theorem cap_total :
    ∑ i ∈ range 22, ∑ j ∈ range 16, cap (cell i j) = 315237 := by
  simpa only [tally_eq] using sum_all

/-- 四个端点对应 0.45、0.5−η、0.36、0.44。 -/
theorem endpoints : x 0 = 737280000 ∧ x 22 = 819199000 ∧
    y 0 = 589824000 ∧ y 16 = 720896000 := by decide +kernel

end FFSum.Pattern.Grid

end PatternGridNat

section PatternGridReal

/-!
# 矩形参数与单向代价

将整数证书还原到实数。几何引理逐项给出 §19 中两次删除和未标记平方所需
的不等式，密度上界只用常数 2/3。每格上界用向上取整的整数预算表示，
因而改变区间的端点归属不会影响最终的有限和上界。
-/

namespace FFSum.Pattern.Grid

open Finset

noncomputable section

/-- 以 D 为分母归一化。 -/
def q (n : ℕ) : ℝ := (n:ℝ)/D

/-- 大标记的实数分点。 -/
def X (i : ℕ) : ℝ := q (x i)

/-- 小标记的实数分点。 -/
def Y (j : ℕ) : ℝ := q (y j)

/-- 留给最后窄条带的宽度。 -/
def η : ℝ := (1/100)/2^14

/-- 分母严格为正。 -/
theorem D_pos : (0:ℝ) < D := by norm_num [D]

/-- 分母的归一化值为一。 -/
theorem q_D : q D = 1 := div_self D_pos.ne'

/-- 正分子归一化后仍正。 -/
theorem q_pos {m : ℕ} (h : 0 < m) : 0 < q m :=
  div_pos (by exact_mod_cast h) D_pos

/-- 归一化保持严格次序。 -/
theorem q_lt {m n : ℕ} (h : m < n) : q m < q n :=
  div_lt_div_of_pos_right (by exact_mod_cast h) D_pos

/-- 归一化保持弱次序。 -/
theorem q_le {m n : ℕ} (h : m ≤ n) : q m ≤ q n :=
  div_le_div_of_nonneg_right (by exact_mod_cast h) D_pos.le

/-- 加法归一化。 -/
theorem q_add (m n : ℕ) : q (m+n) = q m + q n := by
  rw [q,q,q,Nat.cast_add,add_div]

/-- 无截断的减法归一化。 -/
theorem q_sub {m n : ℕ} (h : n ≤ m) : q (m-n) = q m - q n := by
  rw [q,q,q,Nat.cast_sub h,sub_div]

/-- 整数倍归一化。 -/
theorem q_mul (m n : ℕ) : q (m*n) = (m:ℝ) * q n := by
  rw [q,q,Nat.cast_mul,mul_div_assoc]

/-- 两组分点的端点。 -/
theorem limits : X 0 = 45/100 ∧ X 22 = 1/2-η ∧ Y 0 = 36/100 ∧ Y 16 = 44/100 := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := endpoints
  norm_num [X,Y,q,η,h₁,h₂,h₃,h₄,D]

/-- 大标记分点递增。 -/
theorem X_lt {i : ℕ} (hi : i < 22) : X i < X (i+1) :=
  q_lt (valid hi (show 0 < 16 by decide)).2.1

/-- 小标记分点递增。 -/
theorem Y_lt {j : ℕ} (hj : j < 16) : Y j < Y (j+1) :=
  q_lt (valid (show 0 < 22 by decide) hj).2.2.2.2.1

/-- 实参数几何条件。先删除小因子至 dy，平方的支撑半径为 r/2，再删除到 dx。 -/
structure Geometry (a b l e dx dy r : ℝ) : Prop where
  a_pos : 0 < a
  ab : a < b
  b_half : b < 1/2
  l_pos : 0 < l
  le_lt : l < e
  ea : e < a
  dy_pos : 0 < dy
  dy_b : dy + 2*b < 1
  dy_a : 3*dy < 1+a
  dy_l : dy < l
  r_pos : 0 < r
  radius : r/2 < dy
  support : e+r < 1/2
  dx_pos : 0 < dx
  dx_l : dx < l
  dx_e : dx + 2*(e+r) < 1
  dx_a : 3*dx ≤ 2*a
  dx_b : 3*dx ≤ 2*(1-b)
  dy_bound : 3*dy ≤ 2*l

/-- 整数证书中的几何不等式同时给出实数参数的全部约束。 -/
theorem geometry {p : Cell} (hp : Valid p) :
    Geometry (q p.a) (q p.b) (q p.l) (q p.e) (q p.dx) (q p.dy) (q p.r) := by
  obtain ⟨ha,hab,hb,hl,hle,hea,hy,hyb,hya,hyl,hr,hry,her,hx,hxl,hxe,hxa,hxb,hyl'⟩ := hp
  refine ⟨q_pos ha,q_lt hab,?_,q_pos hl,q_lt hle,q_lt hea,q_pos hy,?_,?_,q_lt hyl,
    q_pos hr,?_,?_,q_pos hx,q_lt hxl,?_,?_,?_,?_⟩
  · have h := q_lt hb
    rw [q_mul,q_D,Nat.cast_ofNat] at h
    linarith
  · simpa only [q_add,q_mul,q_D,Nat.cast_ofNat] using q_lt hyb
  · simpa only [q_add,q_mul,q_D,Nat.cast_ofNat] using q_lt hya
  · have h := q_lt hry
    rw [q_mul,Nat.cast_ofNat] at h
    linarith
  · have h := q_lt her
    rw [q_mul,q_add,q_D,Nat.cast_ofNat] at h
    linarith
  · simpa only [q_add,q_mul,q_D,Nat.cast_ofNat] using q_lt hxe
  · simpa only [q_mul,Nat.cast_ofNat] using q_le hxa
  · have hb' : p.b ≤ D := by omega
    simpa only [q_mul,q_sub hb',q_D,Nat.cast_ofNat] using q_le hxb
  · simpa only [q_mul,Nat.cast_ofNat] using q_le hyl'

/-- 按整格丢弃时，严格裕量在该格的两个边界上已成立。 -/
theorem skip_band {p : Cell} (hs : Skip p) :
    3*q p.b < 1+q p.l ∨ 6 < 8*q p.a + 5*q p.l := by
  rcases hs with h | h
  · left
    simpa only [q_mul,q_add,q_D,Nat.cast_ofNat] using q_lt h
  · right
    simpa only [q_mul,q_add,q_D,Nat.cast_ofNat,mul_one] using q_lt h

/-- 左半区间上线性权的积分。 -/
def J (a b : ℝ) : ℝ := (b-a)*(1-a-b)/2

/-- 列表密度的统一上界，常数 2/3 足够。 -/
def density (t d : ℝ) : ℝ := max (1/t) ((2/3)/d)

/-- 本矩形网格中三个密度上界都由第二项取得。 -/
theorem density_eq {t d : ℝ} (ht : 0 < t) (hd : 0 < d) (h : 3*d ≤ 2*t) :
    density t d = (2/3)/d := by
  apply max_eq_right
  rw [div_le_div_iff₀ ht hd]
  linarith

/-- 论文式 odd-rect 的单格代价。 -/
def cost (a b l e dx dy r : ℝ) : ℝ :=
  J a b * J l e * density a dx * density (1-b) dx * density l dy * 2 / r

/-- 四个线性权分母和四个密度、平方分母恰好消去全部尺度 D。 -/
theorem cost_eq {p : Cell} (hp : Valid p) :
    cost (q p.a) (q p.b) (q p.l) (q p.e) (q p.dx) (q p.dy) (q p.r) =
      (num p:ℝ)/den p := by
  have h := geometry hp
  have hb : 0 < 1 - q p.b := by linarith [h.b_half]
  rw [cost, density_eq h.a_pos h.dx_pos h.dx_a, density_eq hb h.dx_pos h.dx_b,
    density_eq h.l_pos h.dy_pos h.dy_bound]
  obtain ⟨_,hab,hb',_,hle,hea,hy,_,_,_,hr,_,_,hx,_⟩ := hp
  have haD : p.a ≤ D := by omega
  have hbD : p.b ≤ D-p.a := by omega
  have hlD : p.l ≤ D := by omega
  have heD : p.e ≤ D-p.l := by omega
  have hx' : (0:ℝ) < p.dx := by exact_mod_cast hx
  have hy' : (0:ℝ) < p.dy := by exact_mod_cast hy
  have hr' : (0:ℝ) < p.r := by exact_mod_cast hr
  have hD := D_pos
  -- 自然数减法在上述次序下不会截断。
  simp only [J,q,num,den,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sub hab.le,Nat.cast_sub hle.le,
    Nat.cast_sub haD,Nat.cast_sub hbD,Nat.cast_sub hlD,Nat.cast_sub heD]
  field_simp
  ring

/-- 单格上取整预算。 -/
def budget (p : Cell) : ℝ := (cap p : ℝ)/1000000

/-- 对保留的格，整数上取整后的预算支配实数代价。 -/
theorem cost_le {p : Cell} (hp : Valid p) (hs : ¬ Skip p) :
    cost (q p.a) (q p.b) (q p.l) (q p.e) (q p.dx) (q p.dy) (q p.r) ≤ budget p := by
  rw [cost_eq hp,budget]
  obtain ⟨_,_,_,_,_,_,hy,_,_,_,hr,_,_,hx,_⟩ := hp
  have hd : 0 < den p := by unfold den; positivity
  have he : 1000000*num p ≤ cap p * den p := by
    rw [cap,ite_eq_right hs,mul_comm (_ + 1)]
    exact (Nat.lt_mul_div_succ _ hd).le
  rw [div_le_div_iff₀ (by exact_mod_cast hd) (by norm_num),mul_comm (num p : ℝ)]
  exact_mod_cast he

/-- 一个方向的矩形预算总计恰为 0.315237。 -/
theorem budget_total :
    ∑ i ∈ range 22, ∑ j ∈ range 16, budget (cell i j) = 315237/1000000 := by
  simp only [budget,← sum_div,← Nat.cast_sum,cap_total,Nat.cast_ofNat]

end

end FFSum.Pattern.Grid

end PatternGridReal

section PatternPair

/-!
# 有限的双线性差值与有效支撑

本模块不涉及极限。把实测加权和与独立模型加权和之差记成一个双线性型。
在每个端点质量为一且每个因子质量为正的支撑上相等的函数可以交换。
下文只在这个支撑上使用单因子恒等式。
-/

namespace FFSum.Pattern

open Finset
open scoped Classical

noncomputable section

/-- 一个端点上的实值测试。 -/
abbrev Test (α : Type*) := Finset α → ℝ

/-- 双线性加权和，可取实测值、独立模型值或两者之差。 -/
abbrev Pairing (α β : Type*) := Test α →ₗ[ℝ] Test β →ₗ[ℝ] ℝ

variable {α β ι : Type*}

/-- 有效模式，各因子为正质量且总和恰好为一。 -/
def Good (w : α → ℝ) (X : Finset α) : Prop :=
  (∀ x ∈ X, 0 < w x) ∧ mass w X = 1

/-- 有效模式的因子质量非负。 -/
theorem Good.nonneg {w : α → ℝ} {X : Finset α} (h : Good w X) : Large w 0 X :=
  fun i hi => (h.1 i hi).le

/-- 支撑上两端逐点相等即可交换。 -/
def Supported (w : α → ℝ) (v : β → ℝ) (Δ : Pairing α β) : Prop :=
  ∀ {f f' : Test α} {g g' : Test β},
    (∀ X, Good w X → f X = f' X) → (∀ Y, Good v Y → g Y = g' Y) → Δ f g = Δ f' g'

/-- 一个样本点的双线性测试值。 -/
def point (X : Finset α) (Y : Finset β) : Pairing α β where
  toFun f :=
    { toFun := fun g => f X * g Y
      map_add' := by intros; simp only [Pi.add_apply,mul_add]
      map_smul' := by intros; simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply]; ring }
  map_add' f f' := by
    ext g
    simp only [Pi.add_apply,LinearMap.coe_mk,AddHom.coe_mk,LinearMap.add_apply,add_mul]
  map_smul' r f := by
    ext g
    simp only [Pi.smul_apply,LinearMap.coe_mk,AddHom.coe_mk,LinearMap.smul_apply,
      smul_eq_mul,RingHom.id_apply,mul_assoc]

/-- 由有限个样本及其任意实权构造双线性型。 -/
def sample (A : Finset ι) (b : ι → ℝ) (X : ι → Finset α) (Y : ι → Finset β) : Pairing α β :=
  ∑ i ∈ A, b i • point (X i) (Y i)

/-- 有限样本双线性型的求值公式。 -/
theorem sample_apply (A : Finset ι) (b : ι → ℝ) (X : ι → Finset α) (Y : ι → Finset β)
    (f : Test α) (g : Test β) :
    sample A b X Y f g = ∑ i ∈ A, b i * (f (X i) * g (Y i)) := by
  simp only [sample,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]
  rfl

/-- 非零样本都有效时，有限样本双线性型支撑在有效模式上。 -/
theorem sample_supported {A : Finset ι} {b : ι → ℝ} {X : ι → Finset α} {Y : ι → Finset β}
    {w : α → ℝ} {v : β → ℝ} (h : ∀ i ∈ A, b i ≠ 0 → Good w (X i) ∧ Good v (Y i)) :
    Supported w v (sample A b X Y) := by
  intro f f' g g' hf hg
  rw [sample_apply,sample_apply]
  refine sum_congr rfl fun i hi => ?_
  by_cases hb : b i = 0
  · rw [hb,zero_mul,zero_mul]
  obtain ⟨hx,hy⟩ := h i hi hb
  rw [hf _ hx,hg _ hy]

variable {w : α → ℝ} {v : β → ℝ} {Δ Δ' : Pairing α β}

/-- 相减保持有效支撑。 -/
theorem Supported.sub (h : Supported w v Δ) (h' : Supported w v Δ') :
    Supported w v (Δ - Δ') := by
  intro f f' g g' hf hg
  simp only [LinearMap.sub_apply,h hf hg,h' hf hg]

/-- 交换两个端点保持有效支撑。 -/
theorem Supported.flip (h : Supported w v Δ) : Supported v w Δ.flip := by
  intro f f' g g' hf hg
  exact h hg hf

/-- 只替换第一个端点。 -/
theorem Supported.left (h : Supported w v Δ) {f f' : Test α}
    (hf : ∀ X, Good w X → f X = f' X) (g : Test β) : Δ f g = Δ f' g := h hf (fun _ _ => rfl)

/-- 只替换第二个端点。 -/
theorem Supported.right (h : Supported w v Δ) (f : Test α) {g g' : Test β}
    (hg : ∀ Y, Good v Y → g Y = g' Y) : Δ f g = Δ f g' := h (fun _ _ => rfl) hg

/-- 需用删除估计舍去的部分，只支撑在含有小因子的模式上。 -/
def deleted (w : α → ℝ) (d : ℝ) (f : Test α) : Test α := fun X =>
  if Large w d X then 0 else f X

/-- 如果两个函数在没有小因子时一致，差值恰由删除项给出。 -/
theorem Supported.replace (h : Supported w v Δ) {f f' : Test α} {d : ℝ}
    (hf : ∀ X, Good w X → Large w d X → f X = f' X) (g : Test β) :
    Δ f g = Δ f' g + Δ (deleted w d (f - f')) g := by
  rw [← LinearMap.add_apply,← map_add]
  refine h.left (fun X hx => ?_) g
  simp only [Pi.add_apply,deleted,Pi.sub_apply]
  by_cases hd : Large w d X
  · rw [ite_eq_left hd,add_zero,hf X hx hd]
  · rw [ite_eq_right hd,add_sub_cancel]

/-- 任一左闭右开区间上的有符号半质量线性标记。 -/
def Z (w : α → ℝ) (a b : ℝ) : Test α := markedOn w (1/2) (Set.Ico a b)

/-- 无符号半质量线性标记。 -/
def U (w : α → ℝ) : Test α := unsigned (scalar w (ramp (1/2)))

/-- 两个低区的合并测试。 -/
def L (w : α → ℝ) : Test α := Z w 0 (36/100)

/-- 剩余的高区测试。 -/
def H (w : α → ℝ) : Test α := Z w (36/100) (1/2)

/-- 函数层面的标记分割。 -/
theorem Z_split (w : α → ℝ) {a u b : ℝ} (h : a ≤ u) (h' : u ≤ b) :
    Z w a b = Z w a u + Z w u b := by
  funext X
  exact markedOn_split w (1/2) X h h'

/-- 有效模式上的单因子分解，给出后续双线性计算的三个部分。 -/
theorem single_parts (w : α → ℝ) (X : Finset α) (h : Good w X) :
    single X = (L w + (U w + H w)) X := by
  rw [single_decompose w X h.2 (1/2),marked_eq h.nonneg,
    markedOn_split w _ X (show (0:ℝ) ≤ 36/100 by norm_num) (by norm_num),
    show (1:ℝ)-1/2 = 1/2 by norm_num]
  simp only [L,U,H,Z,Pi.add_apply]
  ring

end

end FFSum.Pattern

end PatternPair

section PatternDomination

/-!
# 绝对值比较与单格主控量

仅在准备好未标记余部上的平方之后才取绝对值。记 X 为较大标记的端点，
Y 为另一端点。X 端保留奇偶因子 1−μ(X)，Y 端保留非负平方。
这两项若在展开前就直接估为绝对值，会丢失矩形预算所需的常数。
-/

namespace FFSum.Pattern

open Finset
open scoped Classical

noncomputable section

variable {α β ι : Type*}

/-- 正测度的双线性绝对值比较性质。 -/
def Dominates (Γ : Pairing α β) : Prop :=
  ∀ {f F : Test α} {g G : Test β}, (∀ X, |f X| ≤ F X) → (∀ Y, |g Y| ≤ G Y) →
    |Γ f g| ≤ Γ F G

/-- 权重非负的有限样本具有所需的比较性质。 -/
theorem sample_dominates {A : Finset ι} {b : ι → ℝ}
    (X : ι → Finset α) (Y : ι → Finset β) (hb : ∀ i ∈ A, 0 ≤ b i) :
    Dominates (sample A b X Y) := by
  intro f F g G hf hg
  rw [sample_apply,sample_apply]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
  rw [abs_mul,abs_of_nonneg (hb i hi),abs_mul]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (hf _) (hg _) (abs_nonneg _) ((abs_nonneg _).trans (hf _))) (hb i hi)

/-- 比较性质可交换方向。 -/
theorem Dominates.flip {Γ : Pairing α β} (h : Dominates Γ) : Dominates Γ.flip :=
  fun hx hy => h hy hx

/-- 区间内的原始标记系数，包含标记自身的符号。 -/
def coeff (w : α → ℝ) (a b : ℝ) : Test α :=
  scalar w ((Set.Ico a b).indicator (ramp (1/2)))

/-- 标记区间的支撑。 -/
theorem coeff_mem {w : α → ℝ} {a b : ℝ} {S : Finset α} (h : coeff w a b S ≠ 0) :
    mass w S ∈ Set.Ico a b := by
  by_contra hn
  exact h (by rw [coeff,scalar,Set.indicator_of_notMem hn,mul_zero])

/-- 在左半区间中，原始系数的绝对值为截断线性权。 -/
theorem coeff_abs (w : α → ℝ) (a b : ℝ) (hb : b ≤ 1/2) (S : Finset α) :
    |coeff w a b S| = (Set.Ico a b).indicator (fun s => 1/2-s) (mass w S) := by
  rw [coeff,scalar,abs_mul,show |sign S| = 1 by simp [sign,abs_pow],one_mul]
  by_cases h : mass w S ∈ Set.Ico a b
  · have hs := h.2.trans_le hb
    rw [Set.indicator_of_mem h,Set.indicator_of_mem h,ramp_half_lt hs,abs_of_nonneg (sub_nonneg.mpr hs.le)]
  · rw [Set.indicator_of_notMem h,Set.indicator_of_notMem h,abs_zero]

/-- X 端补回一个无符号测试，使前因子从 −μ(X) 变为 1−μ(X)。 -/
def adjusted (w : α → ℝ) (a b : ℝ) : Test α := Z w a b + unsigned (coeff w a b)

/-- 补回无符号项的逐点效果。 -/
theorem adjusted_eq (w : α → ℝ) (a b : ℝ) (X : Finset α) :
    adjusted w a b X = (1-sign X) * unsigned (coeff w a b) X := by
  change -(sign X * unsigned (coeff w a b) X) + unsigned (coeff w a b) X = _
  ring

/-- X 端补回无符号项且只保留所有因子达到 dx 的模式。 -/
def active (w : α → ℝ) (a b dx : ℝ) : Test α := retain w dx (adjusted w a b)

/-- X 端的非负主控量。 -/
def majorX (w : α → ℝ) (a b dx : ℝ) : Test α :=
  retain w dx (fun X => (1-sign X) * unsigned (fun S => |coeff w a b S|) X)

/-- 已调整的测试分成保留与删除两部分。 -/
theorem adjusted_parts (w : α → ℝ) (a b dx : ℝ) :
    adjusted w a b = active w a b dx + deleted w dx (adjusted w a b) := by
  funext X
  by_cases h : Large w dx X <;> simp [active,retain,deleted,h]

/-- X 端取绝对值保留整个模式的奇偶因子。 -/
theorem active_abs (w : α → ℝ) (a b dx : ℝ) (X : Finset α) :
    |active w a b dx X| ≤ majorX w a b dx X := by
  by_cases h : Large w dx X
  · rw [active,majorX,retain_eq h,retain_eq h,adjusted_eq,abs_mul,
      abs_of_nonneg (one_sub_sign_nonneg X)]
    exact mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (one_sub_sign_nonneg X)
  · simp [active,majorX,retain,h]

variable [DecidableEq β]

/-- 先在 Y 的初始标记内删除小因子，再对初始系数作指定变换。 -/
def initialY (v : β → ℝ) (l e dy : ℝ) (φ : ℝ → ℝ) : Test β :=
  fun S => φ (retain v dy (coeff v l e) S)

/-- 收集未标记平方的各个并标记。 -/
def liftedY (v : β → ℝ) (l e dy r : ℝ) (φ : ℝ → ℝ) : Test β :=
  expand v (r/2) (initialY v l e dy φ)

/-- Y 端插入平方后的带符号测试。 -/
def smoothed (v : β → ℝ) (l e dy r : ℝ) : Test β := -signed (liftedY v l e dy r id)

/-- Y 端对初始系数取绝对值但不拆平方的主控量。 -/
def majorY (v : β → ℝ) (l e dy r : ℝ) : Test β := unsigned (liftedY v l e dy r abs)

/-- 没有小因子时，Y 端的这次变化没有代价。 -/
theorem smoothed_eq {v : β → ℝ} {l e dy r : ℝ} {Y : Finset β} (hr : 0 < r)
    (hd : r/2 ≤ dy) (hy : Large v dy Y) : Z v l e Y = smoothed v l e dy r Y := by
  change -signed (coeff v l e) Y = -signed (expand v (r/2) (retain v dy (coeff v l e))) Y
  rw [signed_expand_eq (half_pos hr) hd hy]

/-- 两个新测试的标记质量都在同一扩大后的区间中。 -/
theorem liftedY_mem {v : β → ℝ} {l e dy r : ℝ} {φ : ℝ → ℝ} {S : Finset β}
    (hr : 0 < r) (hφ : φ 0 = 0) (hv : Large v 0 S) (hs : liftedY v l e dy r φ S ≠ 0) :
    mass v S ∈ Set.Ico l (e+r) := by
  have he : ∀ T ⊆ S, initialY v l e dy φ T ≠ 0 → mass v T ∈ Set.Ico l e := by
    intro T _ h
    have hh : retain v dy (coeff v l e) T ≠ 0 := by
      intro hn
      exact h (by rw [initialY,hn,hφ])
    exact coeff_mem (retain_ne hh).2
  simpa only [mul_div_cancel₀ r (show (2:ℝ) ≠ 0 by norm_num)] using
    expand_support (half_pos hr) hv he hs

/-- Y 端只给初始标记取绝对值，平方保留。 -/
theorem smoothed_abs (v : β → ℝ) (l e dy r : ℝ) (Y : Finset β) :
    |smoothed v l e dy r Y| ≤ majorY v l e dy r Y := by
  rw [smoothed,Pi.neg_apply,abs_neg]
  exact abs_signed_expand_le v (r/2) (retain v dy (coeff v l e)) Y

/-- 主控量的未展开形式，供模型估价时直接使用。 -/
theorem majorY_eq (v : β → ℝ) (l e dy r : ℝ) (Y : Finset β) :
    majorY v l e dy r Y =
      ∑ S ∈ Y.powerset, |retain v dy (coeff v l e) S| * sieve v (r/2) (Y \ S) :=
  unsigned_expand v (r/2) (initialY v l e dy abs) Y

end

end FFSum.Pattern

end PatternDomination

section PatternGridTests

/-!
# 单向网格与窄条带的预算

大标记 [0.45,1/2) 与小标记 [0.36,0.44) 组成一个方向。
大标记先分去最靠近半质量的窄条带，其余与小标记组成 22×16 个矩形。
舍弃格只需一个直接带误差，保留格另加对应的几何预算。
-/

namespace FFSum.Pattern

open Finset Grid

noncomputable section

variable {α β : Type*}

/-- 小标记整段。 -/
def near (w : α → ℝ) : Test α := Z w (36/100) (44/100)

/-- 大标记整段。 -/
def far (w : α → ℝ) : Test α := Z w (45/100) (1/2)

/-- 大标记去掉最末窄条带。 -/
def mainBand (w : α → ℝ) : Test α := Z w (45/100) (1/2-η)

/-- 最末窄条带。 -/
def strip (w : α → ℝ) : Test α := Z w (1/2-η) (1/2)

/-- 大标记的第 i 个网格区间。 -/
def row (w : α → ℝ) (i : ℕ) : Test α := Z w (X i) (X (i+1))

/-- 小标记的第 j 个网格区间。 -/
def col (w : α → ℝ) (j : ℕ) : Test α := Z w (Y j) (Y (j+1))

/-- 大标记按最后的条带分开。 -/
theorem far_parts (w : α → ℝ) : far w = mainBand w + strip w :=
  Z_split w (show (45/100:ℝ) ≤ 1/2-η by norm_num [η]) (by norm_num [η])

/-- 大标记的主段分成 22 个互不重叠的左闭右开区间。 -/
theorem mainBand_parts (w : α → ℝ) : mainBand w = ∑ i ∈ range 22, row w i := by
  obtain ⟨ha,hb,_⟩ := limits
  funext S
  rw [mainBand,← ha,← hb,Finset.sum_apply]
  exact markedOn_sum w (1/2) S X 22 fun _ hi => (X_lt hi).le

/-- 小标记分成 16 个互不重叠的左闭右开区间。 -/
theorem near_parts (w : α → ℝ) : near w = ∑ j ∈ range 16, col w j := by
  obtain ⟨_,_,hl,he⟩ := limits
  funext S
  rw [near,← hl,← he,Finset.sum_apply]
  exact markedOn_sum w (1/2) S Y 16 fun _ hj => (Y_lt hj).le

/-- 保留格的代价，使用已经按整数证书选定的辅助参数。 -/
def price (i j : ℕ) : ℝ :=
  let p := cell i j
  cost (X i) (X (i+1)) (Y j) (Y (j+1)) (q p.dx) (q p.dy) (q p.r)

/-- 一种方向上需要的网格和窄条带估计。
把区间几何作为已证明的输入传给各单格，避免多次验证小数条件。 -/
structure GridSide (w : α → ℝ) (v : β → ℝ) (Δ : Pairing α β) (ε : ℝ) : Prop where
  discard : ∀ i < 22, ∀ j < 16,
    (3*X (i+1) < 1+Y j ∨ 6 < 8*X i+5*Y j) → |Δ (row w i) (col v j)| ≤ ε
  keep : ∀ i < 22, ∀ j < 16, ¬Skip (cell i j) →
    Geometry (X i) (X (i+1)) (Y j) (Y (j+1))
      (q (cell i j).dx) (q (cell i j).dy) (q (cell i j).r) →
    |Δ (row w i) (col v j)| ≤ price i j + ε
  narrow : |Δ (strip w) (near v)| ≤ 1/250 + ε

variable {w : α → ℝ} {v : β → ℝ} {Δ : Pairing α β} {ε : ℝ}

/-- 保留和丢弃两类矩形有同一种形式的整数预算。 -/
theorem GridSide.entry (h : GridSide w v Δ ε) {i j : ℕ} (hi : i < 22) (hj : j < 16) :
    |Δ (row w i) (col v j)| ≤ budget (cell i j) + ε := by
  by_cases hs : Skip (cell i j)
  · have hb : budget (cell i j) = 0 := by rw [budget,cap,ite_eq_left hs,Nat.cast_zero,zero_div]
    rw [hb,zero_add]
    apply h.discard i hi j hj
    simpa only [X,Y,cell] using skip_band (p := cell i j) hs
  · have hp := valid hi hj
    have hc : price i j ≤ budget (cell i j) := by
      simpa only [price,X,Y,cell] using cost_le (p := cell i j) hp hs
    refine (h.keep i hi j hj hs ?_).trans (add_le_add hc le_rfl)
    simpa only [X,Y,cell] using geometry (p := cell i j) hp

/-- 两侧的区间和先用双线性展开，再逐格取绝对值。 -/
theorem GridSide.main_bound (h : GridSide w v Δ ε) :
    |Δ (mainBand w) (near v)| ≤ 315237/1000000 + 352*ε := by
  have he : Δ (mainBand w) (near v) =
      ∑ i ∈ range 22, ∑ j ∈ range 16, Δ (row w i) (col v j) := by
    rw [mainBand_parts,map_sum,LinearMap.sum_apply,near_parts]
    exact sum_congr rfl fun _ _ => map_sum _ _ _
  rw [he]
  calc
    _ ≤ ∑ i ∈ range 22, ∑ j ∈ range 16, (budget (cell i j) + ε) := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj => ?_)
      exact h.entry (mem_range.mp hi) (mem_range.mp hj)
    _ = _ := by
      simp only [sum_add_distrib,budget_total,sum_const,card_range,nsmul_eq_mul,Nat.cast_ofNat]
      ring

/-- 单方向全代价由主段与窄条带之和控制。 -/
theorem GridSide.far_bound (h : GridSide w v Δ ε) :
    |Δ (far w) (near v)| ≤ 319237/1000000 + 353*ε := by
  rw [far_parts,map_add,LinearMap.add_apply]
  exact (abs_add_le _ _).trans (by linarith [h.main_bound,h.narrow])

end

end FFSum.Pattern

end PatternGridTests

section PatternRectangle

/-!
# 单格从标记到正测度的六次估计

依次插入 Y 端平方、调整 X 端奇偶符号、删除 X 的小因子，再对模型中的带符号项
取界。之后才在实测值中使用正性比较。最后用无符号比较和模型中的正密度代价。
每处输入占单格误差的六分之一，不改变总装中的预算。
-/

namespace FFSum.Pattern

open Grid

noncomputable section

variable {α β : Type*}

/-- X 端两个互补非空标记列表的代价。 -/
def priceX (a b dx : ℝ) : ℝ := J a b * density a dx * density (1-b) dx

/-- Y 端的初始标记列表与未标记平方的代价。 -/
def priceY (l e dy r : ℝ) : ℝ := J l e * density l dy * 2 / r

/-- 两端代价相乘正是整数网格所用的实数单格代价。 -/
theorem price_product (a b l e dx dy r : ℝ) :
    priceX a b dx * priceY l e dy r = cost a b l e dx dy r := by
  unfold priceX priceY cost
  ring

variable [DecidableEq β]

/-- 单格所需的六个输入，前两次删除分别放在不同的端点上。 -/
structure Rectangle (w : α → ℝ) (v : β → ℝ) (actual model : Pairing α β)
    (a b l e dx dy r ε : ℝ) : Prop where
  eraseY :
    |(actual-model) (Z w a b) (deleted v dy (Z v l e - smoothed v l e dy r))| ≤ ε/6
  unsignedX :
    |(actual-model) (unsigned (coeff w a b)) (smoothed v l e dy r)| ≤ ε/6
  eraseX :
    |(actual-model) (deleted w dx (adjusted w a b)) (smoothed v l e dy r)| ≤ ε/6
  signedModel :
    |model (active w a b dx) (smoothed v l e dy r)| ≤ ε/6
  unsignedY :
    |(actual-model) (majorX w a b dx) (majorY v l e dy r)| ≤ ε/6
  positiveModel :
    model (majorX w a b dx) (majorY v l e dy r) ≤ priceX a b dx * priceY l e dy r + ε/6

variable {w : α → ℝ} {v : β → ℝ} {Δ actual model : Pairing α β} {a b l e dx dy r ε : ℝ}

/-- 绝对值之前的三次测试变形，完全由有效支撑和平方恒等式推出。 -/
theorem rectangle_identity (hs : Supported w v Δ) (hg : Geometry a b l e dx dy r) :
    Δ (Z w a b) (Z v l e) =
      Δ (active w a b dx) (smoothed v l e dy r) +
      Δ (deleted w dx (adjusted w a b)) (smoothed v l e dy r) -
      Δ (unsigned (coeff w a b)) (smoothed v l e dy r) +
      Δ (Z w a b) (deleted v dy (Z v l e - smoothed v l e dy r)) := by
  -- 第一次删除作用在 Y，X 此时还是原始的带符号标记。
  have hy : Δ (Z w a b) (Z v l e) =
      Δ (Z w a b) (smoothed v l e dy r) +
      Δ (Z w a b) (deleted v dy (Z v l e - smoothed v l e dy r)) :=
    Supported.replace (Δ := Δ.flip) (w := v) (v := w) (d := dy) (f := Z v l e)
      (f' := smoothed v l e dy r) hs.flip
      (fun _ _ h => smoothed_eq hg.r_pos hg.radius.le h) (Z w a b)
  -- 将无符号测试补回 X 端后，保留与删除两项恰好分割全部模式。
  have hx : Δ (Z w a b) (smoothed v l e dy r) +
      Δ (unsigned (coeff w a b)) (smoothed v l e dy r) =
      Δ (active w a b dx) (smoothed v l e dy r) +
      Δ (deleted w dx (adjusted w a b)) (smoothed v l e dy r) := by
    rw [← LinearMap.add_apply,← map_add]
    change Δ (adjusted w a b) _ = _
    conv_lhs => rw [adjusted_parts w a b dx,map_add,LinearMap.add_apply]
  rw [hy,← hx,add_sub_cancel_right]

/-- 模型估价和实测的绝对值比较合并后，给出已变形测试的上界。 -/
theorem Rectangle.transformed (h : Rectangle w v actual model a b l e dx dy r ε)
    (hp : Dominates actual) :
    |(actual-model) (active w a b dx) (smoothed v l e dy r)| ≤
      cost a b l e dx dy r + 3*(ε/6) := by
  have hpos := hp (active_abs w a b dx) (smoothed_abs v l e dy r)
  have hu := (abs_le.mp h.unsignedY).2
  have hcost := h.positiveModel
  rw [price_product] at hcost
  simp only [LinearMap.sub_apply] at hu ⊢
  refine (abs_sub _ _).trans ?_
  linarith only [hpos,hu,hcost,h.signedModel]

/-- 一个未丢弃矩形的预算，代入网格时无需再支付其他系数。 -/
theorem Rectangle.bound (h : Rectangle w v actual model a b l e dx dy r ε)
    (hs : Supported w v (actual-model)) (hp : Dominates actual)
    (hg : Geometry a b l e dx dy r) :
    |(actual-model) (Z w a b) (Z v l e)| ≤ cost a b l e dx dy r + ε := by
  rw [rectangle_identity hs hg]
  apply abs_le.mpr
  constructor <;> linarith only [abs_le.mp (h.transformed hp),abs_le.mp h.eraseX,
    abs_le.mp h.eraseY,abs_le.mp h.unsignedX]

/-- 以单格六项测试代替总装里的保留格条件。 -/
theorem gridSide_of_rectangles (hs : Supported w v (actual-model)) (hp : Dominates actual)
    (discard : ∀ i < 22, ∀ j < 16,
      (3*X (i+1) < 1+Y j ∨ 6 < 8*X i+5*Y j) →
        |(actual-model) (row w i) (col v j)| ≤ ε)
    (rect : ∀ i < 22, ∀ j < 16, ¬Skip (cell i j) →
      Geometry (X i) (X (i+1)) (Y j) (Y (j+1))
        (q (cell i j).dx) (q (cell i j).dy) (q (cell i j).r) →
      Rectangle w v actual model (X i) (X (i+1)) (Y j) (Y (j+1))
        (q (cell i j).dx) (q (cell i j).dy) (q (cell i j).r) ε)
    (narrow : |(actual-model) (strip w) (near v)| ≤ 1/250 + ε) :
    GridSide w v (actual-model) ε := by
  refine ⟨discard,?_,narrow⟩
  intro i hi j hj hk hg
  exact (rect i hi j hj hk hg).bound hs hp hg

end

end FFSum.Pattern

end PatternRectangle
