import Conjectures.Goldbach.FctCube25.PSite

/-!
# 由原始整数解构造有限处记录

先消去齐次坐标的公共分母，得到立方项与平方项所对应的两个方程。
取赋值后，互素条件给出三条入口的互斥性，而指数 3、25、2 给出各自的最小间距。
最后从公共分母的赋值还原两坐标的最小赋值。
-/

noncomputable section

namespace CubeTwentyFive.Price

open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic

/-- 整数底数的离散赋值，同时保留一次微分最多损失一层的信息。 -/
private lemma integerJet (p : Nat.Primes) {u : ℤ} (hu : 1 < u.natAbs) :
    JExact (u : PadicAlgCl p.val) (u.natAbs.factorization p.val)
      ((u.natAbs.factorization p.val : ℝ) - 1) := by
  rw [Nat.factorization_def _ p.property]
  exact JExact.intCast (by omega)

/-- 三条入口的指数可直接乘在离散间距上。 -/
private lemma gapMul (k : ℝ) (hk : 0 ≤ k) (n : ℕ) :
    k * (n : ℝ) = 0 ∨ k ≤ k * (n : ℝ) := by
  rcases gap n with h|h
  · exact Or.inl (by rw [h, mul_zero])
  · exact Or.inr (le_mul_of_one_le_right hk h)

/-- 互素的两个底数在同一素数处不能同时有正赋值。 -/
private lemma gapPrime (p : Nat.Primes) {m n : ℕ} (hmn : m.Coprime n)
    (hm : 0 < m) {k : ℝ} (hk : 0 ≤ k)
    (h : 0 < k * (m.factorization p.val : ℝ)) :
    (n.factorization p.val : ℝ) = 0 := by
  have hd := (factor_pos p hm).mp (pos_of_mul_pos_right h hk)
  exact_mod_cast Nat.factorization_eq_zero_of_not_dvd (not_common p hmn hd)

/-- 齐次四次式除去公共因子后的等式。乘上分母后无需对整数底数作除法。 -/
private lemma cubicEquation {K : Type*} [Field K] {a b Y Z : K} (hb : b ≠ 0)
    (hC : a^6*b^2 = Z) (hA : (a^2-b^2)*(a^2-9*b^2)^3 = -64*Y) :
    ((a/b)^2-1)*((a/b)^2-9)^3 * Z = -64*Y*((a/b)^2)^3 := by
  rw [← hA, ← hC]
  field_simp

/-- 四次式加上 64 倍立方项恰为完全平方，右端因而只含平方底数。 -/
private lemma squareEquation {K : Type*} [Field K] {t X Y Z : K} (h : X + Y = Z)
    (hA : (t^2-1)*(t^2-9)^3 * Z = -64*Y*(t^2)^3) :
    ((t^2)^2+18*t^2-27)^2 * Z = 64*X*(t^2)^3 := by
  linear_combination hA - 64*(t^2)^3 * h

/-- 通过分母赋值和比值的赋值恢复公共因子，允许任一坐标较小。 -/
private lemma padCommon {p : Nat.Primes} {a b : PadicAlgCl p.val} (ha : a ≠ 0)
    (hb : b ≠ 0) {C : ℝ} (hc : VExact p.val (a^6*b^2) C)
    (s : Site p (a/b)) (hsc : s.C = C) :
    Shape.hex.padMin a b = s.common := by
  have va : VExact p.val a (padVal a) := VExact.of_log ha
  have vb : VExact p.val b (padVal b) := VExact.of_log hb
  have h₁ := ((va.pow 6).mul (vb.pow 2)).unique hc
  have h₂ := s.ht.unique (va.div vb)
  norm_num only [Nat.cast_ofNat] at h₁
  -- 公共坐标 b 的赋值等于 (C−6h)/8。
  have h₃ : (s.C - 6*s.h)/8 = padVal b := by linarith
  change (2 / ((3 : ℕ) : ℝ)) * min (padVal a) (padVal b) = _
  rw [Site.common, h₃, h₂, Nat.cast_ofNat, ← min_add_add_right, sub_add_cancel, zero_add]

/-- 在任意素数处由原始整数解提取两条有理恒等式及其赋值。
保留立方项和分母的赋值，以便最后恢复齐次坐标的费用。 -/
private lemma constructSite {x y z : ℤ} (h : Core x y z) (p : Nat.Primes)
    {t : PadicAlgCl p.val} (ht : t ≠ 0)
    (hA : (t^2-1)*(t^2-9)^3 * (z : PadicAlgCl p.val)^25 =
      -64*(y : PadicAlgCl p.val)^3*(t^2)^3) :
    ∃ s : Site p t, s.A = 3 * (y.natAbs.factorization p.val : ℝ) ∧
      VExact p.val ((z : PadicAlgCl p.val)^25) s.C := by
  obtain ⟨hx,hy,hz,hxy,hxz,hyz,he⟩ := h
  have he' : (x : PadicAlgCl p.val)^2 + (y : PadicAlgCl p.val)^3 =
      (z : PadicAlgCl p.val)^25 := by exact_mod_cast he
  have hX := squareEquation he' hA
  -- 先独立计算三个整数幂和常数 64 的精确赋值。
  have jA := (integerJet p hy).pow_loss 3
  have jC := (integerJet p hz).pow_loss 25
  have jX := (integerJet p hx).pow_loss 2
  have j64 : JExact (64 : PadicAlgCl p.val) (6 * e p) (6 * e p - 1) := by
    convert (JExact.two_of (val_two p)).pow_loss 6 using 1
    norm_num
  norm_num only [Nat.cast_ofNat] at jA jC jX
  have vt : VExact p.val t (padVal t) := VExact.of_log ht
  have va := ((j64.neg.mul_loss jA).val.mul ((vt.pow 2).pow 3))
  have vx := ((j64.mul_loss jX).val.mul ((vt.pow 2).pow 3))
  rw [← hA] at va
  rw [← hX] at vx
  -- 两个右端非零，故左端的各个因子均可取对数。
  obtain ⟨hd, hr⟩ := mul_ne_zero_iff.mp (mul_ne_zero_iff.mp va.ne).1
  have hw := (mul_ne_zero_iff.mp vx.ne).1
  have nr : t^2-9 ≠ 0 := fun heq ↦ hr (by rw [heq, zero_pow (by decide : 3 ≠ 0)])
  have nw : (t^2)^2+18*t^2-27 ≠ 0 := fun heq ↦ hw (by rw [heq, zero_pow (by decide : 2 ≠ 0)])
  obtain ⟨d,vd⟩ := VExact.exists (p:=p.val) hd
  obtain ⟨r,vr⟩ := VExact.exists (p:=p.val) nr
  obtain ⟨w,vw⟩ := VExact.exists (p:=p.val) nw
  have eqA := ((vd.mul (vr.pow 3)).mul jC.val).unique va
  have eqX := ((vw.pow 2).mul jC.val).unique vx
  norm_num only [Nat.cast_ofNat] at eqA eqX
  -- 入口间的互斥来自底数两两互素。
  refine ⟨{
    h := padVal t
    d := d
    r := r
    w := w
    A := 3 * (y.natAbs.factorization p.val : ℝ)
    C := 25 * (z.natAbs.factorization p.val : ℝ)
    X := 2 * (x.natAbs.factorization p.val : ℝ)
    a_gap := gapMul 3 (by norm_num) _
    c_gap := gapMul 25 (by norm_num) _
    x_gap := gapMul 2 (by norm_num) _
    ax := ?_
    ca := ?_
    ht := vt
    hd := vd
    hr := vr
    hw := vw
    valA := by linarith only [eqA]
    valX := by linarith only [eqX]
    slope := ?_
    square := ?_ }, rfl, jC.val⟩
  · intro hpos
    rw [gapPrime p hxy.symm (by omega) (by norm_num) hpos, mul_zero]
  · intro hpos
    rw [gapPrime p hyz.symm (by omega) (by norm_num) hpos,
      gapPrime p hxz.symm (by omega) (by norm_num) hpos, mul_zero, mul_zero]
    exact ⟨rfl,rfl⟩
  · -- 有理常数为 −64 y³/z²⁵，乘除均不增加相对的一阶损失。
    refine ⟨_, _, (j64.neg.mul_loss jA).div_loss jC, ?_⟩
    rw [div_mul_eq_mul_div, eq_div_iff jC.val.ne]
    exact hA
  · -- 分母为单位时平方恒等式容许提取受控的平方根。
    intro hzero
    have vz := jC.val
    rw [hzero] at vz
    apply get_W (x:=x) ht vz
    rw [show t^4 = (t^2)^2 by ring]
    exact hX

/-- 当每条局部记录都足以支付费用时，所有平衡齐次坐标都满足成对局部界。 -/
theorem local_pair_of_site (pay : ∀ {p : Nat.Primes} {t : PadicAlgCl p.val}
    (s : Site p t), s.Pays) {x y z : ℤ} (h : Core x y z) (p : Nat.Primes)
    (a b : PadicAlgCl p.val) (hb : b ≠ 0)
    (hC : a^6*b^2 = (z : PadicAlgCl p.val)^25)
    (hA : (a^2-b^2)*(a^2-9*b^2)^3 = -64*(y : PadicAlgCl p.val)^3) :
    PairBound y p a b := by
  have ha : a ≠ 0 := by
    have hn := ((integerJet p h.2.2.1).pow_loss 25).val.ne
    rw [← hC] at hn
    exact mt (pow_eq_zero_iff (by decide : 6 ≠ 0)).mpr (mul_ne_zero_iff.mp hn).1
  obtain ⟨s,hs,vz⟩ := constructSite h p (div_ne_zero ha hb) (cubicEquation hb hC hA)
  -- 利用整除判别把局部记录的奖励与原来定义的奖励逐项对齐。
  have hm : s.measured = credit y p (a/b) := by
    have hy : 0 < y.natAbs := lt_trans Nat.zero_lt_one h.2.1
    have vd : padVal ((a/b)^2-1) = s.d := s.hd.log_eq
    simp only [Site.measured, credit, hs, vd, factor_pos p hy,
      mul_pos_iff_of_pos_left (by norm_num : (0:ℝ) < 3)]
  rw [← hC] at vz
  have hc := padCommon ha hb vz s rfl
  obtain ⟨d₁,d₂,h₁,h₂,h₃,h₄⟩ := pay s
  refine ⟨d₁,d₂,h₁,by rw [neg_div]; exact h₂, ?_, ?_⟩
  · rwa [hc]
  · rwa [hc, ← hm]

end CubeTwentyFive.Price
