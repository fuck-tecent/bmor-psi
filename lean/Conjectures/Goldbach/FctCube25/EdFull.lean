import Conjectures.Goldbach.FctCube25.EdReduction
import Conjectures.Goldbach.FctCube25.EdCheck

/-
Adapted from OpenAI/math d8a83e95f2784780115951f4e26343f0de305676.
https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Uses the Mathlib 4.36.0 port in Conjectures.Erdos.Oai14Beal.
变更：保留短基底归约和整数运算。以表的成员检验替代四次幂条件，不再预设原解高度。
-/

/-!
# 三十三个整数型表的完备性

枚举只涉及短基底首向量的不变量及少数首项极化系数。
每当筛后有一项通过全部必要条件，就从系数的逐槽比较推出该型在表内。
-/

open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Edwards

namespace Cube25.Ed
open OAI.NumberTheory.Beal.Edwards.Search

/-- 公因数若整除全部系数，也整除每个本原取值的两个坐标。 -/
lemma primitiveContent (v : Form Diff) (l : Reduced (decode v)) : content v = 1 := by
  obtain ⟨m,n,b⟩ := l.represents
  let d := content v
  have empty : (decode v).map (Int.cast (R := ZMod d)) = Form.ofFn (fun _ => 0) := by
    refine Form.ext fun i => ?_
    rw [Form.get_map, Form.get_ofFn, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact content_dvd v i
  have ee := (intCast_preserves (ZMod d)).eval (decode v) m n
  rw [empty, eval_empty, Prod.mk.injEq,
    ZMod.intCast_zmod_eq_zero_iff_dvd, ZMod.intCast_zmod_eq_zero_iff_dvd] at ee
  have hd := Int.dvd_gcd ee.1 ee.2
  rw [b] at hd
  exact Nat.eq_one_of_dvd_one hd


/-- 每一槽相同即可由有限比较提升为二元型的相等。 -/
lemma listed_ok (v : Form Diff) (h : listed v) : decode v ∈ forms := by
  obtain ⟨u,hu,he⟩ := List.any_eq_true.mp h
  suffices decode v = u by rwa [this]
  apply Form.ext
  intro i
  have hi : i ∈ slots := by cases i <;> simp [slots]
  have e := List.all_eq_true.mp he i hi
  rw [decode,Form.get_map]
  simpa only [Diff.val_intCast] using (Diff.equal_iff _ _).mp e

/-- 排除前三个高度比较失败和公因数失败后，必然有表的成员证明。 -/
lemma cfFinish_ok (v : Form Diff) (h : cfFinish v) (l : Reduced (decode v)) :
    decode v ∈ forms := by
  simp only [cfFinish, Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq, ht_eval,
    preserves.zero, preserves.neg, Diff.val_nat, Nat.cast_one] at h
  rcases h with (((ne | lt) | lt) | lt) | found
  · exact (ne (primitiveContent v l)).elim
  · exact (l.small1.not_gt lt).elim
  · exact (l.small2.not_gt lt).elim
  · exact (l.small3.not_gt lt).elim
  exact listed_ok v found

/-- 验证恢复步骤确实给回原型，包括带负号的除法。 -/
lemma cfRecover_ok {w : Form Diff} {d k : Diff} {v : Form ℤ}
    (h : cfRecover w d k) (hd : d.val ≠ 0)
    (eqn : v.scale d.val = (decode w).shear k.val) (l : Reduced v) : v ∈ forms := by
  let u := shear w k
  have ee : u.map Diff.val = v.scale d.val := by
    simp only [u, shear_eq, preserves.shear, eqn, decode]
  have ev (i : Slot) : (u.get i).val = d.val^i.deg * v.get i := by
    rw [← Form.get_map Diff.val, ee, Form.get_scale]
  have ex (i : Slot) : (u.get i).mag % d.mag^i.deg = 0 := by
    rw [Diff.mag_eq, ev, Int.natAbs_mul, Int.natAbs_pow, Diff.mag_eq, Nat.mul_mod_right]
  simp only [cfRecover, Bool.or_eq_true, bne_iff_ne] at h
  rcases h with (ne | ne) | f
  · exact (ne (ex .i11)).elim
  · exact (ne (ex .i12)).elim

  have eu : decode (unscale u d) = v := by
    refine Form.ext fun i => ?_
    rw [decode, Form.get_map, unscale, Form.get_ofFn]
    refine Diff.val_quot (by rw [Diff.val_pow]; exact pow_ne_zero _ hd) ?_
    rw [Diff.val_pow, ev]
  rw [← eu] at l ⊢
  exact cfFinish_ok _ f l

/-- 首项为零时，第二槽为正整数，其余不变量由它唯一决定。 -/
lemma cfZero_ok {v : Form ℤ} {x y : ℤ} (o : Frame v x y 0) : v ∈ forms := by
  have hy := o.nonzero.resolve_left (by simp)
  have ey : y = -v.a1^2 := by simpa using o.hessian
  have ex : x = v.a1^3 := by
    apply mul_left_cancel₀ (show (2:ℤ) ≠ 0 by decide)
    rw [o.jacobian, ey]
    ring
  have hb : 0 < v.a1 := by
    have nx := o.nonneg
    rw [ex] at nx
    have nn : 0 ≤ v.a1 := (show Odd 3 from ⟨1,rfl⟩).pow_nonneg_iff.mp nx
    exact lt_of_le_of_ne nn fun e => hy (by simp [ey, ← e])

  let b := v.a1.natAbs
  have eb : (b:ℤ) = v.a1 := Int.natAbs_of_nonneg hb.le
  have hz : cfZero b :=
    loop_positive (p := cfZero) cfZeroVerified (by omega)
      (by have := o.boundB; dsimp [b]; omega)

  -- 零首项时用第二张图进行恢复，缩放因子由第二槽的平方给出。
  have ed : (-Diff.nat (2*b^2)).val = 2*y := by
    rw [preserves.neg, Diff.val_nat, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, eb, ey, mul_neg]
  have cw : decode (frameY b) = (chartY x y 0).scale 2 := by
    rw [decode, frameY_eq, frameYBody, preserves.scale, preserves.map_chartY]
    simp only [preserves.zero, preserves.neg, Diff.val_nat, Nat.cast_pow, Nat.cast_ofNat,
      eb, ex, ey]

  -- 四次转积关系控制第三槽的模数，从而落实逐项枚举。
  have bc : v.a2.natAbs < b+1 := by have := o.boundC; dsimp [b]; omega
  simp only [cfZero] at hz
  have hh := loop_ok hz bc
  simp only [Bool.or_eq_true, bne_iff_ne] at hh
  rcases hh with ne | s
  · exfalso
    apply ne
    rw [← Nat.dvd_iff_mod_eq_zero, ← Int.natCast_dvd_natCast]
    refine ⟨v.a3, ?_⟩
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Int.natAbs_sq, eb]
    norm_num
    have rel := o.transvectant
    rw [zero_mul] at rel
    omega
  obtain ⟨k,ek,hk⟩ := both_ok s
  refine cfRecover_ok hk (by rw [ed]; omega) ?_ o.last
  rw [ed, cw, o.recoverY, preserves.neg, preserves.smul, ek, nsmul_eq_mul,
    eb, zero_mul, zero_sub]

/-- 首项非零时，Hessian 等式保证首个极化系数通过必要同余条件。 -/
lemma cfCandidates_ok {x : ℕ} {y z : Diff} {v : Form ℤ}
    (h : cfCandidates x y z) (hz : z.val ≠ 0)
    (o : Frame v (x:ℤ) y.val z.val) : v ∈ forms := by
  have cw : decode (frameZ (.nat x) y z) = chartZ (x:ℤ) y.val z.val := by
    rw [decode, frameZ_eq, preserves.map_chartZ, Diff.val_nat]
  have bb : v.a1.natAbs < (600+z.mag)/2+1 := by
    rw [Diff.mag_eq]
    have := o.boundB
    omega
  have et : (y + Diff.nat (v.a1.natAbs^2)).mag = z.mag * v.a2.natAbs := by
    rw [Diff.mag_eq, preserves.add, Diff.val_nat, Nat.cast_pow, Int.natAbs_sq, o.hessian,
      sub_add_cancel, Int.natAbs_mul, Diff.mag_eq]
  simp only [cfCandidates_eq, cfCandidatesBody] at h
  have hh := loop_ok h bb
  simp only [et, Bool.or_eq_true, bne_iff_ne, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
    Nat.ble_eq] at hh
  rcases hh with (ne | gt) | s
  · exact (ne (Nat.mul_mod_right _ _)).elim
  · exfalso
    apply gt
    rw [Diff.mag_eq]
    exact Nat.mul_le_mul_left _ o.boundC
  obtain ⟨b,eb,hb⟩ := both_ok s
  refine cfRecover_ok hb hz ?_ o.last
  rw [cw, eb, o.recoverZ]

/-- 平方根检验的排除分支不能误删规范化的整数根。 -/
lemma cfTest_ok {y z : Diff} {v : Form ℤ} {x : ℤ}
    (h : cfTest y z) (hz : z.val ≠ 0) (o : Frame v x y.val z.val) : v ∈ forms := by
  obtain ⟨u,rfl⟩ : ∃ u : ℕ, x = u := ⟨x.toNat, (Int.toNat_of_nonneg o.nonneg).symm⟩
  have ea : (-(z^5 + y^3)).val = ((u^2 : ℕ):ℤ) := by
    rw [preserves.neg, preserves.add, Diff.val_pow, Diff.val_pow, Nat.cast_pow,
      neg_eq_of_add_eq_zero_right o.syzygy]
  have en : (-(z^5 + y^3)).neg = 0 := by rw [Diff.neg_eq, ea]; omega
  have ep : (-(z^5 + y^3)).pos = u^2 := by rw [Diff.pos_eq, ea, Int.toNat_natCast]
  simp only [cfTest, Bool.or_eq_true, bne_iff_ne, Bool.and_eq_true, decide_eq_true_eq,
    beq_iff_eq, ep] at h
  rcases h with (ne | gap) | ⟨eq, hc⟩
  · exact (ne en).elim
  · exact (no_gap gap.1 gap.2).elim
  rw [(Nat.pow_left_inj (by decide : 2 ≠ 0)).mp eq] at hc
  exact cfCandidates_ok hc hz o

/-- 用位筛保留给定原始坐标，随后同时测试正负号。 -/
lemma cfVia_sieve {z : ℕ} {y : ℤ}
    (scan : cfNonzero z) (hy : y.natAbs ≤ 90000)
    (hp : Pair.HasPower 2 3 (z^5) y) :
    ∃ a : Diff, a.val = y ∧ cfTest a (-Diff.nat z) ∧ cfTest (-a) (.nat z) := by
  let t := (y+90000).toNat
  have ht : t < 180001 := by dsimp [t]; omega
  have ey : y = (t:ℤ) - (90000:ℕ) := by dsimp [t]; omega
  have bit : (mask z).testBit t := by
    unfold mask
    apply Pair.sift_bit _ (Pair.testBit_low ht)
    intro q _
    apply Pair.basic_bit' hp (by omega) ht
    rw [ey]
    simp
  unfold cfNonzero at scan
  have tests := Pair.allBits_ok scan bit
  rw [zero_add] at tests
  simp only [cfBoth, Bool.and_eq_true] at tests
  exact ⟨⟨t,90000⟩, ey.symm, tests⟩

/-- 每个满足短基底约束的整数型都在列出的三十三个型中。 -/
theorem inTable {v : Form ℤ} {x y z : ℤ} (o : Frame v x y z) : v ∈ forms := by
  by_cases hz : z = 0
  · subst z
    exact cfZero_ok o
  have scan := loop_positive (p := cfNonzero) cfNonzeroVerified
    (Int.natAbs_pos.mpr hz) o.boundZ
  -- 位筛以首项为负的符号组合建表。另一种符号只需对立方坐标取反。
  rcases le_total 0 z with pos | neg
  · have ez := Int.natAbs_of_nonneg pos
    have p : Pair.HasPower 2 3 (z.natAbs^5) (-y) := by
      refine ⟨x.natAbs, ?_⟩
      rw [Nat.cast_pow, ez, show (-y)^3 = -(y^3) by ring, sub_neg_eq_add,
        eq_neg_of_add_eq_zero_left o.syzygy, Int.natAbs_neg, Int.natAbs_pow]
    obtain ⟨a,ea,_,h⟩ := cfVia_sieve scan (by simpa using o.boundY) p
    apply cfTest_ok (v := v) (x := x) h (by rwa [Diff.val_nat,ez])
    rwa [Diff.val_nat, ez, preserves.neg, ea, neg_neg]
  · have ez : (z.natAbs : ℤ) = -z := by omega
    have p : Pair.HasPower 2 3 (z.natAbs^5) y := by
      refine ⟨x.natAbs, ?_⟩
      rw [Nat.cast_pow, ez, show (-z)^5-y^3 = -(z^5+y^3) by ring,
        neg_eq_of_add_eq_zero_right o.syzygy, Int.natAbs_pow]
    obtain ⟨a,ea,h,_⟩ := cfVia_sieve scan o.boundY p
    apply cfTest_ok (v := v) (x := x) h (by rwa [preserves.neg, Diff.val_nat, ez, neg_neg])
    rwa [ea, preserves.neg, Diff.val_nat, ez, neg_neg]


/-- 参数盒的通用版本。换用任何更强的原始高度上界时，表均保持不变。 -/
theorem reduceBox {z y x : ℤ} {B : ℕ} (hz : z ≠ 0) (hp : z.gcd y = 1)
    (he : z^5+y^3+x^2=0) (hh : height (z,y) ≤ 10^12 * B^30) :
    ∃ v ∈ forms, Param z y B v := by
  obtain ⟨v,a,b,c,f,p⟩ := reduceFrame hz hp he hh
  exact ⟨v,inTable f,p⟩

/-- 任意本原解都落在表内某个整数型上，不限制原始解高度。 -/
theorem reduceAny {z y x : ℤ} (hz : z ≠ 0) (hp : z.gcd y = 1)
    (he : z^5+y^3+x^2=0) :
    ∃ v ∈ forms, ∃ m : ℤ, ∃ n : ℕ, m.natAbs.gcd n = 1 ∧ v.eval m n = (z,y) := by
  have hh : height (z,y) ≤ 10^12 * (height (z,y))^30 :=
    (Nat.le_self_pow (by decide : 30 ≠ 0) _).trans (Nat.le_mul_of_pos_left _ (by decide))
  obtain ⟨v,hv,m,n,cp,_,_,e⟩ := reduceBox hz hp he hh
  exact ⟨v,hv,m,n,cp,e⟩

/-- 在高度不超过二的 734 次幂的情形，把原解放入可用同余位筛处理的矩形。 -/
theorem reduce {z y x : ℤ} (hz : z ≠ 0) (hp : z.gcd y = 1) (he : z^5+y^3+x^2=0)
    (hh : height (z,y) ≤ 2^734) :
    ∃ v ∈ forms, ∃ m : ℤ, ∃ n : ℕ, m.natAbs.gcd n = 1 ∧ m.natAbs ≤ 5500 ∧
      n ≤ 3400 ∧ v.eval m n = (z,y) := by
  have hb : height (z,y) ≤ 10^12 * 9700000^30 := hh.trans (by decide +kernel)
  obtain ⟨v,hv,m,n,cp,hm,hn,e⟩ := reduceBox hz hp he hb
  refine ⟨v,hv,m,n,cp,?_,?_,e⟩
  · by_contra! h
    have t := Nat.pow_le_pow_left (show 5501 ≤ m.natAbs by omega) 2
    omega
  · by_contra! h
    have t := Nat.pow_le_pow_left (show 3401 ≤ n by omega) 2
    omega

end Cube25.Ed
