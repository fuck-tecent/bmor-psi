import Conjectures.Erdos.Oai14Beal.CyclicPart03
import Conjectures.Erdos.Oai14Beal.SpectralBoundPart01
import Conjectures.Goldbach.FctCube25.Bridge

/-
SPDX-License-Identifier: Apache-2.0
改编自 OpenAI/math d8a83e95f2784780115951f4e26343f0de305676
https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/NumberTheory/Beal/Cyclic/DegreeSixBound.lean
以及 Goldbach 的移植 Conjectures.Erdos.Oai14Beal.CyclicPart01。
许可见 https://www.apache.org/licenses/LICENSE-2.0 及原项目 LICENSE。
本文件改用频率端点 7/4，只对 25 次幂计入正增益，放宽另一项到平方，
并独立证明数值不等式及大项分支的幂高上界。
-/

/-!
# 六次覆盖给出的 25 次幂高度界

记 A 为 25 次幂、J 为平方、C 为立方。先将 A 和 J 分别加上适当的符号，
在代数闭包内取平方根 x、y，使 (y+x)(y-x)=C。对其比值和倒数应用
六边形覆盖。在整除 A 的素数处，每阶得到 7/20。其余处只需非活跃估计。
复位成本为三项对数高度的三分之一，因 7/20 大于三分之一，若 A 与 C
中的较大者不超过 2A，就能给出绝对高度界。
-/

noncomputable section

namespace OAI.NumberTheory.Beal.Cyclic.CubeSix

open Shape Real DegreeSix

variable {A J C : ℕ} {p : Nat.Primes} {m : ℝ}

/-- 频率端点 7/4 下的单位收益。用指数函数的切线和两个有理平方下界。 -/
private lemma score_short :
    (7:ℝ)/10 ≤ score (7/4) (hex.weightLog true) 1 (23/25) := by
  have he : (23:ℝ)/24 ≤ exp (-(log (4/3) / 4) / 2) := by
    apply le_trans _ (add_one_le_exp _)
    linarith [log_le_sub_one_of_pos (show (0:ℝ) < 4/3 by norm_num)]
  have hq : (13228:ℝ)/10000 ≤ sqrt (7/4) := by
    rw [le_sqrt (by norm_num) (by norm_num)]
    norm_num
  have hd : (9967:ℝ)/10000 ≤ sqrt (23/25 * (2*1 - 23/25)) := by
    rw [le_sqrt (by norm_num) (by norm_num)]
    norm_num
  have hmul := mul_le_mul_of_nonneg_right
    (mul_le_mul he hq (by norm_num) (by positivity)) (by norm_num : (0:ℝ) ≤ 9967/10000)
  have hprod := hmul.trans (mul_le_mul_of_nonneg_left hd (by positivity))
  rw [score, weightLog, le_div_iff₀ (by norm_num)]
  linarith only [hprod]

/-- 记录指定素数处的收益与公共因子的上界。 -/
private def Gain (p : Nat.Primes) (r t : PadicAlgCl p.val) (g : ℝ) : Prop :=
  hex.Local p (7/4) (r/t) (g - hex.vd p.val - hex.padMin r t) ∧ hex.padMin r t ≤ cap p

/-- 整除 25 次幂的一侧。对野分歧项预留四倍的判别式代价。 -/
private lemma activeGain {r t : PadicAlgCl p.val} (hm : 25 ≤ m)
    (h : JBound (r/t - 1) (m/2) (m/2 - 1))
    (hr : VExact p.val r 0) (ht : VExact p.val t 0) :
    Gain p r t (7/20*m) := by
  rw [Gain, padMin, hr.padVal, ht.padVal, min_self, mul_zero, sub_zero]
  refine ⟨?_, mul_nonneg (by norm_num) (w_bounds p).1⟩
  have hav : 0 ≤ hex.vd p.val ∧ hex.vd p.val ≤ 1/2 := by
    rw [vd, wild]
    split <;> norm_num
  have hvf : hex.vf p.val true = hex.vd p.val := rfl
  have hd : hex.depth p.val true (m/2) = m/2 - 3*hex.vd p.val := by
    rw [depth, wild_hex, hvf]
    ring
  refine Local.scaled true (m/2 - 4*hex.vd p.val) (23/25) (7/10) h
    ?_ ?_ (by norm_num) (by norm_num) ?_ ?_ score_short ?_
  · rw [wild_hex]
    linarith [hav.2]
  · linarith [hav.2]
  · rw [hd]
    linarith [hav.1]
  · rw [hd]
    linarith [hav.1]
  · rw [hvf]
    linarith [hav.1]

/-- 其余位置的代价。当两个阶数能支付三倍的损失时，无需启动正收益项。 -/
private lemma inactiveGain {x y : PadicAlgCl p.val} {α β D : ℝ}
    (h : JExact (x/y) (α-β) (α-β-D))
    (hx : VExact p.val x α) (hy : VExact p.val y β) (hD : 0 ≤ D)
    (hcost : 3 * D ≤ α + β)
    (h₀ : 0 ≤ min α β) (h₁ : min α β ≤ w p) :
    Gain p x y 0 := by
  rw [Gain, padMin, hx.padVal, hy.padVal, cap, show (hex.n : ℝ) = 3 by norm_num [n]]
  refine ⟨.inactive h hD ?_, by gcongr⟩
  rw [wild_hex, show (hex.n : ℝ) = 3 by norm_num [n]]
  refine le_min (by linarith) ?_
  have : (α + β - |α - β|) / 2 ≤ min α β := by
    apply le_min <;> linarith [le_abs_self (α - β), neg_le_abs (α - β)]
  linarith

/-- 在整除 C 的位置，利用平方差和至少三重的零点支付损失。 -/
private lemma atCube {x y : PadicAlgCl p.val} (hm : 3 ≤ m)
    (hc : JExact (y^2 - x^2) m (m-1)) (hx : JExact x 0 (0-1)) :
    Gain p (y+x) (y-x) 0 := by
  have := w_bounds p
  rcases hc.peel_sq hx (show VExact p.val 2 (w p) from VExact.two) (by linarith)
      (by linarith) with ⟨hb, ha⟩ | ⟨ha, hb⟩ <;>
    apply inactiveGain (ha.div_loss hb) ha.val hb.val (by norm_num) (by linarith)
        (le_min (by linarith) (by linarith))
  · exact min_le_left ..
  · exact min_le_right ..

variable {x y : PadicAlgCl p.val} {X Y : ℤ}

/-- 平方项只提供局部有界性。若素数整除 J，则阶数至少为二，开平方后仍至少为一。 -/
private lemma square_input (hy : Y.natAbs = J) (hj : 0 < J) (f : Full 2 J)
    (h : y^2 = Y) : DegreeSix.Input p y (J.factorization p.val) := by
  refine ⟨by positivity, ?_⟩
  have hh := int_exact p hy hj
  rw [← h] at hh
  by_cases hp : p.val ∣ J
  · have : (2:ℝ) ≤ J.factorization p.val := by exact_mod_cast f _ p.property hp
    rw [max_eq_right (by linarith)]
    simpa only [Nat.cast_ofNat] using hh.of_pow (two p)
  · rw [Nat.factorization_eq_zero_of_not_dvd hp, Nat.cast_zero] at hh ⊢
    have hu : JExact (y^2) 0 (0-0) := by
      rw [h] at hh ⊢
      rw [sub_zero]
      exact (JBound.intCast Y).exact hh.val
    simpa using hu.of_pow (two p)

/-- 在每个有限位置验证局部不等式。即使该位置整除平方 J，也只使用 x 的局部估计。 -/
private lemma localGain (h : PrimitiveSum A J C)
    (fa : Full 25 A) (fj : Full 2 J) (fc : Full 3 C)
    (hX : X.natAbs = A) (hY : Y.natAbs = J) (hd : Y-X = C)
    (hx : x^2 = X) (hy : y^2 = Y) :
    Gain p (y+x) (y-x) (7/20 * A.factorization p.val) := by
  have ha := input hX h.a_pos fa (by norm_num) hx
  have hb := square_input hY h.b_pos fj hy
  have hc := int_exact p (X := Y-X) (by omega) h.c_pos
  rw [Int.cast_sub, ← hy, ← hx] at hc
  by_cases pc : p.val ∣ C
  · have pa : ¬ p.val ∣ A := by
      intro hn
      exact p.property.not_dvd_one (h.ac.gcd_eq_one ▸ Nat.dvd_gcd hn pc)
    rw [Nat.factorization_eq_zero_of_not_dvd pa, Nat.cast_zero] at ha ⊢
    rw [mul_zero]
    apply atCube (by exact_mod_cast fc _ p.property pc) hc
    have hx' : VExact p.val x 0 := by simpa using ha.jet.val
    exact (ha.bound.exact hx').mono (by linarith [w_bounds p])

  -- 若 C 为单位，平方差的两因子都是单位。商减一等于 2x/(y-x)。
  rw [Nat.factorization_eq_zero_of_not_dvd pc, Nat.cast_zero, sq_sub_sq] at hc
  have ht' := hb.bound.sub ha.bound
  obtain ⟨hr, ht⟩ := unit_factors hc.val (hb.bound.add ha.bound).val ht'.val
  have near := ha.two_div (ht'.exact ht)
  rw [show 2*x/(y-x) = (y+x)/(y-x) - 1 by field_simp [ht.ne]; ring] at near
  by_cases pa : p.val ∣ A
  · exact activeGain (by exact_mod_cast fa _ p.property pa)
      (near.mono le_rfl (le_max_right ..)) hr ht

  -- 当 A 也是单位时，把一加回来即得零损失，无需再按 J 是否被整除分类。
  rw [Nat.factorization_eq_zero_of_not_dvd pa, Nat.cast_zero] at near ⊢
  rw [mul_zero]
  apply inactiveGain _ hr ht (le_refl (0:ℝ)) (by simp) (by simp) (by simpa using (w_bounds p).1)
  norm_num at near
  have jet := near.add JExact.one.bound
  rw [sub_add_cancel] at jet
  rw [sub_zero, sub_zero]
  exact jet.exact (by simpa using hr.div ht)

/-- 绝对常数的粗界。所有对数只用切线上界与倒数切线下界。 -/
private lemma overhead_six :
    log 2 + hex.delta + max 0 (log 3 + budget (7/4)) + log 3 / 2 ≤ 6 := by
  have h₂ := log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
  have h₃ := log_le_sub_one_of_pos (show (0:ℝ) < 3 by norm_num)
  have hd : hex.delta = log 3 / 2 := by
    rw [delta, e, Nat.cast_one, one_pow, show (4:ℝ)-1=3 by norm_num, log_sqrt (by norm_num)]
  rw [hd, budget, add_max, max_add]
  apply max_le
  · linarith
  · have hi := log_le_sub_one_of_pos (show (0:ℝ) < 7/4 by norm_num)
    have hj := one_sub_inv_le_log_of_pos (show (0:ℝ) < 7/4-1 by norm_num)
    norm_num at hi hj ⊢
    linarith

/-- 对两个互逆的比值应用全局不等式，平方项没有进入左端对数。 -/
theorem logarithmic (h : PrimitiveSum A J C)
    (fa : Full 25 A) (fj : Full 2 J) (fc : Full 3 C) :
    7/20 * log A ≤ max (logHt A J C / 3) 10 + 6 := by
  have hg := global_of_spectral @Spectral.inequality localBridge
  obtain ⟨X, Y, hX, hY, hd⟩ := signed h
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq (X:Qbar) (show 0 < 2 by decide)
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (Y:Qbar) (show 0 < 2 by decide)
  obtain ⟨ω, hω⟩ := hex.exists_root Qbar
  obtain ⟨R, card, mem, stable, avoid⟩ :=
    envelope ω hx hy (by have := h.a_pos; omega) (by have := h.b_pos; omega)
      (by have := h.c_pos; omega)

  -- 通过素数的加权求和把有限位置的总增益化为 A 的对数。
  let g (p : Nat.Primes) := 7/20 * (A.factorization p.val : ℝ) - hex.vd p.val
  have hs : HasPrimeSum g (7/20 * log A - log 3 / 2) :=
    ((HasPrimeSum.factorization A).const_mul (7/20)).sub (HasPrimeSum.three.div_const 2)
  have hc : HasPrimeSum cap (2/3 * log 2) := HasPrimeSum.two.const_mul _
  let L := max (logHt A J C / 3) 10
  have hb : primeSum g ≤
      log 2 + L + hex.delta + max 0 (log ((hex.n : ℝ)*R.card/2) + budget (7/4)) := by
    apply hg hex ω R (fun _ : Unit ↦ y+x) (fun _ ↦ y-x) (7/4) _ g cap hω stable avoid
      (fun _ ↦ mem) (by norm_num) hs.fin hc.fin
    · intro _ σ
      rw [map_add, map_sub]
      exact (arch h hX hY hd (by rw [← map_pow, hx, map_intCast])
        (by rw [← map_pow, hy, map_intCast])).trans (add_le_add le_rfl (le_max_left ..))
    · intro p σ
      simp only [map_add, map_sub]
      refine ⟨fun _ ↦ g p - hex.padMin (σ y+σ x) (σ y-σ x), fun _ ↦ ?_, by simp⟩
      exact localGain h fa fj fc hX hY hd
        (by rw [← map_pow, hx, map_intCast]) (by rw [← map_pow, hy, map_intCast])
    · have : 10 ≤ L := le_max_right ..
      rw [hc.eq]
      linarith [log_pos (show (1:ℝ) < 2 by norm_num)]
  rw [hs.eq, card, show (hex.n : ℝ)*((2:ℕ):ℝ)/2 = 3 by norm_num [n]] at hb
  change _ ≤ L + _
  linear_combination hb + overhead_six

/-- 若 A 不小于 C 的一半，则全局估计的左端增长严格更快。 -/
theorem bound (h : PrimitiveSum A J C)
    (fa : Full 25 A) (fj : Full 2 J) (fc : Full 3 C) (ha : max C A ≤ 2*A) :
    max C A ≤ 2^734 := by
  let M := max C A
  have hA : (0:ℝ) < A := by exact_mod_cast h.a_pos
  have hm : (0:ℝ) < M := hA.trans_le (by exact_mod_cast le_max_right C A)
  have h₂ := log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
  have hma : log M ≤ log 2 + log A := by
    rw [← log_mul (by norm_num) hA.ne']
    exact log_le_log hm (by exact_mod_cast ha)

  -- 三项中的最大者也不超过 2M，故它至多增加一个 log 2。
  have hj : max A (max J C) ≤ 2*M := by
    have := h.b_le
    dsimp only [M]
    omega
  have hHt : logHt A J C ≤ log 2 + log M := by
    rw [← log_mul (by norm_num) hm.ne']
    have hp : 0 < max A (max J C) := h.a_pos.trans_le (le_max_left ..)
    exact log_le_log (by exact_mod_cast hp) (by exact_mod_cast hj)
  have est := logarithmic h fa fj fc
  have hu : log M ≤ 734 * log 2 := by
    rcases le_total 10 (logHt A J C / 3) with he | he
    · rw [max_eq_left he] at est
      linarith only [est, hma, hHt, h₂, log_two_gt_d9]
    · rw [max_eq_right he] at est
      linarith only [est, hma, h₂, log_two_gt_d9]
  have hpow : (M:ℝ) ≤ 2^734 := by
    apply (log_le_log_iff hm (by positivity)).mp
    rw [log_pow]
    exact_mod_cast hu
  exact_mod_cast hpow

end OAI.NumberTheory.Beal.Cyclic.CubeSix

end

namespace CubeTwentyFive

open OAI.NumberTheory.Beal

/-- 大 25 次幂分支。允许平方、立方或 25 次幂中的任一项作为和。 -/
theorem large_z {x y z : ℕ} (h : Input x y z) (ha : max (y^3) (z^25) ≤ 2*z^25) :
    max (y^3) (z^25) ≤ 2^734 := by
  have hx : 0 < x := Nat.zero_lt_of_lt h.hx
  have hy : 0 < y := Nat.zero_lt_of_lt h.hy
  have hz : 0 < z := Nat.zero_lt_of_lt h.hz
  have hs : PrimitiveSum (z^25) (x^2) (y^3) := by
    refine ⟨pow_pos hz _, pow_pos hx _, pow_pos hy _,
      (h.xz.symm.pow_left _).pow_right _, (h.xy.pow_left _).pow_right _,
      (h.yz.symm.pow_left _).pow_right _, ?_⟩
    rcases h.eqn with he | he | he <;> omega
  exact Cyclic.CubeSix.bound hs (Full.pow hz _) (Full.pow hx _) (Full.pow hy _) ha

end CubeTwentyFive
