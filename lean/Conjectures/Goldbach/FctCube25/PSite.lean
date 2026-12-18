import Conjectures.Goldbach.FctCube25.PData

/-!
# 由有符号方程提取有限处资料

记 T=t²。四次映射和它的平方分支分别给出两条赋值恒等式。
齐次化的好处在于两个坐标的共同赋值可直接用 h=v(t) 与 C=v(z²⁵) 表示，
无需逐根选取整系数代表。
-/

noncomputable section

namespace CubeTwentyFive.Price

open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic


variable {p : Nat.Primes}

/-- 2 的标准赋值。 -/
def e (p : Nat.Primes) : ℝ := if p.val = 2 then 1 else 0

/-- 3 的标准赋值。 -/
def f (p : Nat.Primes) : ℝ := if p.val = 3 then 1 else 0

/-- 每个素数处的一条纤维记录。 -/
structure Site (p : Nat.Primes) (t : PadicAlgCl p.val) where
  /-- t 的赋值。 -/
  h : ℝ
  /-- T−1 的赋值。 -/
  d : ℝ
  /-- T−9 的赋值。 -/
  r : ℝ
  /-- T²+18T−27 的赋值。 -/
  w : ℝ
  /-- 立方项的赋值。 -/
  A : ℝ
  /-- 二十五次幂项的赋值。 -/
  C : ℝ
  /-- 平方项的赋值。 -/
  X : ℝ
  /-- 对应三个入口的离散赋值。 -/
  a_gap : A = 0 ∨ 3 ≤ A
  /-- 二十五次幂的离散赋值。 -/
  c_gap : C = 0 ∨ 25 ≤ C
  /-- 平方的离散赋值。 -/
  x_gap : X = 0 ∨ 2 ≤ X
  /-- 立方处及平方处互素。 -/
  ax : 0 < A → X = 0
  /-- 二十五次幂处与其余两处互素。 -/
  ca : 0 < C → A = 0 ∧ X = 0
  /-- 原变量的赋值。 -/
  ht : VExact p.val t h
  /-- 第一平移的赋值。 -/
  hd : VExact p.val (t^2-1) d
  /-- 第二平移的赋值。 -/
  hr : VExact p.val (t^2-9) r
  /-- 分歧因子的赋值。 -/
  hw : VExact p.val ((t^2)^2+18*t^2-27) w
  /-- 四次恒等式。 -/
  valA : d+3*r = 6*e p+A-C+6*h
  /-- 四次式减去分母后的平方恒等式。 -/
  valX : 2*w = 6*e p+X-C+6*h
  /-- 可供对数微分的有理常数。 -/
  slope : ∃ L : PadicAlgCl p.val, ∃ l : ℝ,
    JExact L l (l-1) ∧ (t^2-1)*(t^2-9)^3 = L*(t^2)^3
  /-- 在 z 为单位的地方，平方根 W 的一阶系数界。 -/
  square : C = 0 → ∃ W : PadicAlgCl p.val,
    t^4+18*t^2-27 = 8*W*t^3 ∧ JBound W 0 (0-e p)

namespace Site

variable {t : PadicAlgCl p.val} (s : Site p t)

/-- 齐次化坐标带来的公共因子。 -/
def common : ℝ := (2/3 : ℝ) * (min s.h 0 + (s.C-6*s.h)/8)

/-- 只有整除立方底数的素数才计入正贡献。 -/
def measured : ℝ := if 0 < s.A then s.d else 0

/-- 将各个有限处的两个相反平方根放在一起计算。 -/
def Pays : Prop :=
  ∃ d₁ d₂ : ℝ, Shape.hex.Local p 4 t d₁ ∧ Shape.hex.Local p 4 (-t) d₂ ∧
    s.common ≤ fee p ∧
    (4/5 : ℝ)*s.measured-loss p ≤ d₁+d₂+2*s.common

/-- 原方程的三个赋值非负。 -/
theorem nonneg : 0 ≤ s.A ∧ 0 ≤ s.C ∧ 0 ≤ s.X := by
  exact ⟨s.a_gap.elim (fun h ↦ h.ge) (by intro h; linarith),
    s.c_gap.elim (fun h ↦ h.ge) (by intro h; linarith),
    s.x_gap.elim (fun h ↦ h.ge) (by intro h; linarith)⟩

end Site

/-- 对 2 的赋值使用可直接代入的形式。 -/
theorem val_two (p : Nat.Primes) : VExact p.val (2 : PadicAlgCl p.val) (e p) :=
  VExact.two

/-- 对 3 的赋值使用可直接代入的形式。 -/
theorem val_three (p : Nat.Primes) : VExact p.val (3 : PadicAlgCl p.val) (f p) := by
  simpa only [Nat.cast_ofNat, f] using
    (VExact.prime (p:=p.val) Nat.prime_three : VExact p.val (↑(3 : ℕ) : PadicAlgCl p.val) _)

/-- 2 的赋值非负。 -/
theorem e_nonneg (p : Nat.Primes) : 0 ≤ e p := by unfold e; split <;> norm_num

/-- 平方根坐标 W 的导数界只需要取一次二次根。 -/
theorem get_W {x z : ℤ} {t : PadicAlgCl p.val}
    (ht : t ≠ 0)
    (hz : VExact p.val ((z : PadicAlgCl p.val)^25) 0)
    (he : (t^4+18*t^2-27)^2 * (z : PadicAlgCl p.val)^25 =
      64*(x : PadicAlgCl p.val)^2*(t^2)^3) :
    ∃ W : PadicAlgCl p.val,
      t^4+18*t^2-27 = 8*W*t^3 ∧ JBound W 0 (0-e p) := by
  let W := (t^4+18*t^2-27)/(8*t^3)
  have hw : W^2*(z : PadicAlgCl p.val)^25 = (x : PadicAlgCl p.val)^2 := by
    unfold W
    field_simp
    linear_combination he
  refine ⟨W, by unfold W; field_simp, ?_⟩
  by_cases hx : (x : PadicAlgCl p.val) = 0
  · rw [hx, zero_pow (by decide : 2 ≠ 0)] at hw
    rw [pow_eq_zero_iff (by decide : 2 ≠ 0) |>.mp ((mul_eq_zero.mp hw).resolve_right hz.ne)]
    exact JBound.zero
  have hn : W ≠ 0 := by intro h; rw [h, zero_pow (by decide : 2 ≠ 0), zero_mul] at hw; exact pow_ne_zero 2 hx hw.symm
  have heq : ((x : PadicAlgCl p.val)/W)^2 = (z : PadicAlgCl p.val)^25 := by
    rw [div_pow, ← hw, mul_div_cancel_left₀ _ (pow_ne_zero _ hn)]
  have jz : JExact (((x : PadicAlgCl p.val)/W)^2) 0 (0-0) := by
    rw [heq, sub_zero]
    have hh := JBound.intCast (p:=p.val) (z^25)
    rw [Int.cast_pow] at hh
    exact hh.exact hz
  have j := jz.of_pow (n:=2) (by simpa using val_two p)
  norm_num at j
  have j' := (JBound.intCast (p:=p.val) x).div j
  rw [div_div_cancel₀ hx] at j'
  exact j'.mono (by norm_num) (le_min (by linarith) (by linarith [e_nonneg p]))

/-- 将底数与整数互素性化成素数处的正赋值判别。 -/
theorem factor_pos (p : Nat.Primes) {n : ℕ} (hn : 0 < n) :
    0 < (n.factorization p.val : ℝ) ↔ p.val ∣ n := by
  rw [Nat.cast_pos]
  exact ⟨fun h ↦ Nat.dvd_of_factorization_pos h.ne', p.property.factorization_pos_of_dvd hn.ne'⟩

/-- 同一素数不能整除两个互素的数。 -/
theorem not_common (p : Nat.Primes) {m n : ℕ} (hmn : m.Coprime n)
    (hm : p.val ∣ m) : ¬p.val ∣ n := by
  intro hn
  exact p.property.not_dvd_one (hmn.gcd_eq_one ▸ Nat.dvd_gcd hm hn)

/-- 非负整数在实数中若非零则至少为一。 -/
theorem gap (n : ℕ) : (n : ℝ) = 0 ∨ 1 ≤ (n : ℝ) := by
  exact_mod_cast Nat.eq_zero_or_pos n

end CubeTwentyFive.Price
