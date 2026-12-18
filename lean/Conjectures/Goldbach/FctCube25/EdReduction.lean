import Conjectures.Erdos.Oai14Beal.EdwardsPart02

/-
Adapted from OpenAI/math d8a83e95f2784780115951f4e26343f0de305676.
https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Uses the Mathlib 4.36.0 port in Conjectures.Erdos.Oai14Beal.
变更：保留短基底归约和整数运算。以表的成员检验替代四次幂条件，不再预设原解高度。
-/

/-!
# 原始平方、立方、五次幂方程的整数参数

本文件沿用 Edwards 归约的平面格和极化公式，但固定原始解的两个坐标。
短基底的系数界与原始解高度无关。高度只在最后一步用于限制格坐标。
-/

open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Edwards

namespace Cube25.Ed

/-- 四个基本方向上的高度比较和一个本原取值，供后续的短基底枚举使用。 -/
structure Reduced (v : Form ℤ) : Prop where
  small1 : height (v.eval 1 0) ≤ 16 * height (v.eval 0 1)
  small2 : height (v.eval 0 1) ≤ 16 * height (v.eval 1 1)
  small3 : height (v.eval 0 1) ≤ 16 * height (v.eval (-1) 1)
  represents : ∃ (m : ℤ) (n : ℕ), (v.eval m n).1.gcd (v.eval m n).2 = 1

/-- 短基底满足的有限条件。三个整数是基底首向量的 Klein 不变量。 -/
structure Frame (v : Form ℤ) (x y z : ℤ) : Prop where
  nonzero : z ≠ 0 ∨ y ≠ 0
  syzygy : z^5 + y^3 + x^2 = 0
  nonneg : 0 ≤ x
  boundZ : z.natAbs ≤ 768
  boundY : y.natAbs ≤ 90000
  boundB : 2 * v.a1.natAbs ≤ 600 + z.natAbs
  boundC : v.a2.natAbs ≤ v.a1.natAbs + 2 * z.natAbs
  hessian : y = z * v.a2 - v.a1^2
  jacobian : 2*x = z * (z * v.a3 - v.a1 * v.a2) - 2 * v.a1 * y
  transvectant : z * v.a4 - 4 * v.a1 * v.a3 + 3 * v.a2^2 = 0
  recoverZ : v.scale z = (chartZ x y z).shear v.a1
  recoverY : v.scale (2*y) =
    ((chartY x y z).scale 2).shear (z * v.a3 - v.a1 * v.a2)
  last : Reduced v

/-- 参数盒采用平方不等式，以便用纯整数算术调整高度。 -/
def Param (z₀ y₀ : ℤ) (B : ℕ) (v : Form ℤ) : Prop :=
  ∃ (m : ℤ) (n : ℕ), m.natAbs.gcd n = 1 ∧ m.natAbs^2 * 10 ≤ 31*B ∧
    n^2 * 1000 ≤ 1156 * B ∧ v.eval m n = (z₀,y₀)

noncomputable section

/-- 约化过程中始终跟踪同一个整数解，避免换基时丢失其坐标。 -/
structure BasisPair (z₀ y₀ : ℤ) (P Q : Point) : Prop where
  det_sq : det P Q ^ 2 = 1
  integral : ∃ v : Form ℤ, v.map Int.cast = polar P Q
  hit : ∃ m n : ℤ, IsCoprime m n ∧
    Z (add (dil m P) (dil n Q)) = z₀ ∧ Y (add (dil m P) (dil n Q)) = y₀

/-- Bézout 系数给出行列式一的伴随向量，两张极化坐标图共同保证整性。 -/
lemma good_partner {P : Point} {a b z y x : ℤ}
    (hZ : Z P = z) (hY : Y P = y) (hX : X P = x)
    (bez : a*z + b*y = 1) :
    BasisPair z y P (partner P a b) := by
  have bez' : (a:ℝ)*Z P + (b:ℝ)*Y P = 1 := by
    rw [hZ, hY]
    exact_mod_cast bez
  constructor
  · rw [det_partner, bez', one_pow]
  · refine integral_of_scales (v₁ := (chartZ x y z).shear (-b*x))
      (v₂ := (chartY x y z).shear (a*x)) ⟨a,b,bez⟩ ?_ ?_
    · rw [(intCast_preserves ℝ).shear, (intCast_preserves ℝ).map_chartZ,
        Int.cast_mul, Int.cast_neg, ← hX, ← hY, ← hZ,
        ← scale_polar, Z_partner, bez', dil_one, shear_polar, polar_WZ]
    · rw [(intCast_preserves ℝ).shear, (intCast_preserves ℝ).map_chartY,
        Int.cast_mul, ← hX, ← hY, ← hZ,
        ← scale_polar, Y_partner, bez', dil_one, shear_polar, polar_WY]
  · refine ⟨1,0, ⟨1,0, by simp⟩, ?_⟩
    have e (Q : Point) : add (dil 1 P) (dil 0 Q) = P := by
      apply Point.ext <;> simp [add,dil]
    rw [Int.cast_one, Int.cast_zero, e]
    exact ⟨hZ, hY⟩


/-- 平方坐标可以取绝对值，故不必假设它自身是平方数。 -/
lemma start {z y x : ℤ} (hz : z ≠ 0) (hp : z.gcd y = 1) (he : z^5+y^3+x^2 = 0) :
    ∃ P Q, BasisPair z y P Q := by
  obtain ⟨a,b,bez⟩ := Int.isCoprime_iff_gcd_eq_one.mpr hp
  have e : (z:ℝ)^5 + (y:ℝ)^3 + (|x|:ℝ)^2 = 0 := by
    rw [sq_abs]
    exact_mod_cast he
  obtain ⟨P,hZ,hY,hX⟩ := lift_real (by exact_mod_cast hz) (abs_nonneg _) e
  exact ⟨_,_,good_partner (x := -|x|) hZ hY (by simpa only [Int.cast_neg, Int.cast_abs] using hX) bez⟩

namespace BasisPair
open OAI.NumberTheory.Beal.Edwards.Good
variable {z₀ y₀ : ℤ} {P Q : Point}

/-- 交换基向量及其整数坐标。 -/
lemma swap (h : BasisPair z₀ y₀ P Q) : BasisPair z₀ y₀ Q P := by
  constructor
  · rw [show det Q P = -det P Q by unfold det; ring, neg_sq, h.det_sq]
  · obtain ⟨v,e⟩ := h.integral
    exact ⟨v.swap, by rw [Form.map_swap, e, ← swap_polar]⟩
  · obtain ⟨m,n,cp,hh⟩ := h.hit
    refine ⟨n,m,cp.symm,?_⟩
    rw [show add (dil n Q) (dil m P) = add (dil m P) (dil n Q) by
      apply Point.ext <;> exact add_comm _ _]
    exact hh

/-- 第二个向量反号时一起更换对应坐标的符号。 -/
lemma flip (h : BasisPair z₀ y₀ P Q) : BasisPair z₀ y₀ P (dil (-1) Q) := by
  constructor
  · rw [det_flip, neg_sq, h.det_sq]
  · obtain ⟨v,e⟩ := h.integral
    refine ⟨v.scale (-1), ?_⟩
    rw [(intCast_preserves ℝ).scale, e, Int.cast_neg, Int.cast_one, scale_polar]
  · obtain ⟨m,n,cp,hh⟩ := h.hit
    refine ⟨m,-n,cp.neg_right,?_⟩
    rw [Int.cast_neg, show dil (-(n:ℝ)) (dil (-1) Q) = dil n Q by
      apply Point.ext <;> simp [dil]]
    exact hh

/-- 整系数剪切保持格、极化系数整性和本原性。 -/
lemma shear (h : BasisPair z₀ y₀ P Q) (a : ℤ) : BasisPair z₀ y₀ P (add Q (dil a P)) := by
  constructor
  · rw [det_shear, h.det_sq]
  · obtain ⟨v,e⟩ := h.integral
    exact ⟨v.shear a, by rw [(intCast_preserves ℝ).shear, e, shear_polar]⟩
  · obtain ⟨m,n,cp,hh⟩ := h.hit
    refine ⟨m-n*a,n, by simpa using cp, ?_⟩

    have e : add (dil ((m:ℝ)-n*a) P) (dil n (add Q (dil a P))) =
        add (dil m P) (dil n Q) := by
      apply Point.ext <;> dsimp only [add,dil] <;> ring
    rw [Int.cast_sub, Int.cast_mul, e]
    exact hh

/-- 行列式非零使首向量有正的平方长度。 -/
lemma pos (h : BasisPair z₀ y₀ P Q) : 0 < N P := by
  have d := det_sq_le P Q
  rw [h.det_sq] at d
  exact pos_of_mul_pos_left (lt_of_lt_of_le zero_lt_one d) (N_nonneg Q)

/-- 先调整取向，再沿首向量取最近整数以缩短正交投影。 -/
lemma center (h : BasisPair z₀ y₀ P Q) : ∃ Q', BasisPair z₀ y₀ P Q' ∧
    0 ≤ det P Q' * X P ∧ |dot P Q'| ≤ 0.5 * N P := by
  obtain ⟨R, hr, hx⟩ : ∃ R, BasisPair z₀ y₀ P R ∧ 0 ≤ det P R * X P := by
    rcases le_total 0 (det P Q * X P) with hx|hx
    · exact ⟨Q,h,hx⟩
    · refine ⟨_, h.flip, ?_⟩
      rwa [det_flip, neg_mul, neg_nonneg]
  let a := round (dot P R / N P)
  refine ⟨_, hr.shear (-a), by rwa [det_shear], ?_⟩
  have e : dot P (add R (dil (-(a:ℝ)) P)) = (dot P R / N P - a) * N P := by
    rw [sub_mul, div_mul_cancel₀ _ h.pos.ne']
    dsimp only [add,dil,N,dot]
    ring
  rw [Int.cast_neg, e, abs_mul, abs_of_pos h.pos]
  apply mul_le_mul_of_nonneg_right _ h.pos.le
  rw [show (0.5:ℝ) = 1/2 by norm_num]
  exact abs_sub_round _

/-- 取接近最小平方长度的向量，交换向量得到另一项的下界。 -/
lemma almost (hne : ∃ P Q, BasisPair z₀ y₀ P Q) :
    ∃ P Q, BasisPair z₀ y₀ P Q ∧ 0 ≤ det P Q * X P ∧
      |dot P Q| ≤ 0.5 * N P ∧ N P ≤ N Q + 0.0001 := by
  let S := {r | ∃ P Q, BasisPair z₀ y₀ P Q ∧ r = N P}
  have ne : S.Nonempty := by
    obtain ⟨P,Q,h⟩ := hne
    exact ⟨_,P,Q,h,rfl⟩
  have bd : BddBelow S := by
    refine ⟨0, ?_⟩
    rintro _ ⟨P,Q,_,rfl⟩
    exact N_nonneg P
  obtain ⟨_, ⟨P,R,h,rfl⟩, hlo⟩ := exists_lt_of_csInf_lt ne
    (lt_add_of_pos_right (sInf S) (by norm_num : (0:ℝ) < 0.0001))
  obtain ⟨Q,hq,hx,hd⟩ := h.center
  exact ⟨P,Q,hq,hx,hd, hlo.le.trans (add_le_add
    (csInf_le bd ⟨Q,P,hq.swap,rfl⟩) le_rfl)⟩

/-- 两个坐标同时取反不改变偶次齐次式，以此规范第二坐标。 -/
lemma hit_nonneg (h : BasisPair z₀ y₀ P Q) :
    ∃ m n : ℤ, 0 ≤ n ∧ IsCoprime m n ∧
    Z (add (dil m P) (dil n Q)) = z₀ ∧ Y (add (dil m P) (dil n Q)) = y₀ := by
  obtain ⟨m,n,cp,hZ,hY⟩ := h.hit
  rcases le_total 0 n with hn | hn
  · exact ⟨m,n,hn,cp,hZ,hY⟩
  · refine ⟨-m,-n,neg_nonneg.mpr hn,cp.neg_left.neg_right,?_⟩
    have e : add (dil (-(m:ℝ)) P) (dil (-(n:ℝ)) Q) =
        dil (-1) (add (dil m P) (dil n Q)) := by
      apply Point.ext <;> dsimp only [add,dil] <;> ring
    rw [Int.cast_neg, Int.cast_neg, e, Z_dil, Y_dil, hZ, hY]
    norm_num


/-- Klein 不变量的下界控制目标向量长度，再由行列式控制两个整数坐标。 -/
lemma box (sh : ShortPair P Q) {m n : ℝ} {B : ℕ}
    (hs : size (add (dil m P) (dil n Q)) ≤ 10^12 * (B:ℝ)^30) :
    |m|^2 * 10 ≤ 31 * (B:ℝ) ∧ n^2 * 1000 ≤ 1156 * (B:ℝ) := by
  let R := add (dil m P) (dil n Q)
  have hR : N R ≤ (B:ℝ) := by
    by_contra! h
    exact ((size_low R).trans hs).not_gt (mul_lt_mul_of_pos_left
      (pow_lt_pow_left₀ h (Nat.cast_nonneg _) (by decide)) (by norm_num))
  -- 找到两个坐标与行列式相乘的表达式，避免除以可能带符号的行列式。
  have hm : det R Q = m * det P Q := by
    dsimp only [R, add, dil, det]; ring
  have hn : det P R = n * det P Q := by
    dsimp only [R, add, dil, det]; ring
  have hm' := (det_sq_le R Q).trans
    (mul_le_mul hR sh.high' (N_nonneg Q) (by positivity))
  have hn' := (det_sq_le P R).trans
    (mul_le_mul sh.high hR (N_nonneg R) (by positivity))
  rw [hm, mul_pow, sh.det_sq, mul_one] at hm'
  rw [hn, mul_pow, sh.det_sq, mul_one] at hn'
  rw [sq_abs]
  constructor
  · linarith only [hm']
  · linarith only [hn']

/-- 对极化式作整数求值，保留给定解和参数界。 -/
lemma last (h : BasisPair z₀ y₀ P Q) (sh : ShortPair P Q) {B : ℕ}
    (hp : z₀.gcd y₀ = 1) (hh : height (z₀,y₀) ≤ 10^12 * B^30)
    {v : Form ℤ} (hv : v.map Int.cast = polar P Q) :
    Reduced v ∧ Param z₀ y₀ B v := by
  have ev (m : ℤ) (n : ℕ) :
      Z (add (dil m P) (dil n Q)) = (v.eval m n).1 ∧
      Y (add (dil m P) (dil n Q)) = (v.eval m n).2 := by
    have e := (intCast_preserves ℝ).eval v m n
    rw [hv, eval_polar, h.det_sq, mul_one] at e
    exact Prod.mk.inj e.symm
  have cmp (m : ℤ) (n : ℕ) (r : ℤ) (s : ℕ)
      (hle : size (add (dil m P) (dil n Q)) ≤ 16 * size (add (dil r P) (dil s Q))) :
      height (v.eval m n) ≤ 16 * height (v.eval r s) := by
    have ch (a : ℤ) (b : ℕ) : (height (v.eval a b) : ℝ) =
        size (add (dil a P) (dil b Q)) :=
      cast_height (ev a b).1 (ev a b).2
    rw [← ch, ← ch] at hle
    exact_mod_cast hle
  have e1 (R : Point) : add R (dil 0 Q) = R := by apply Point.ext <;> simp [add,dil]
  have e2 (R : Point) : add (dil 0 P) R = R := by apply Point.ext <;> simp [add,dil]

  have witness : Param z₀ y₀ B v := by
    obtain ⟨m,n,hn,cp,hZ,hY⟩ := h.hit_nonneg
    obtain ⟨n,rfl⟩ : ∃ t : ℕ, n = t := ⟨n.toNat, by omega⟩
    rw [Int.cast_natCast] at hZ hY
    have hs : size (add (dil m P) (dil n Q)) ≤ 10^12 * (B:ℝ)^30 := by
      rw [← cast_height hZ hY]
      exact_mod_cast hh
    obtain ⟨bm,bn⟩ := box sh hs
    have bm' : (m.natAbs:ℝ)^2 * 10 ≤ 31 * (B:ℝ) := by
      rwa [Nat.cast_natAbs,Int.cast_abs]
    have eg : m.natAbs.gcd n = 1 := by
      simpa only [Int.gcd, Int.natAbs_natCast] using Int.isCoprime_iff_gcd_eq_one.mp cp
    have ez : (v.eval m n).1 = z₀ := Int.cast_injective ((ev m n).1.symm.trans hZ)
    have ey : (v.eval m n).2 = y₀ := Int.cast_injective ((ev m n).2.symm.trans hY)
    exact ⟨m,n,eg,by exact_mod_cast bm',by exact_mod_cast bn,Prod.ext ez ey⟩
  refine ⟨?_,witness⟩
  -- 比较四个短方向，毋需枚举原始解的参数。
  constructor
  · apply cmp
    rw [Int.cast_one, Nat.cast_zero, Int.cast_zero, Nat.cast_one, e1, e2, dil_one, dil_one]
    exact size_compare sh.ordered
  · apply cmp
    rw [Int.cast_zero, Nat.cast_one, Int.cast_one, e2, dil_one, dil_one]
    exact sh.size_plus
  · apply cmp
    rw [Int.cast_zero, Nat.cast_one, Int.cast_neg, Int.cast_one, e2, dil_one]
    exact sh.size_minus
  · obtain ⟨m,n,_,_,_,e⟩ := witness
    exact ⟨m,n,by rw [e]; exact hp⟩

/-- 用短基底估计和极化恢复公式给出有限系数约束。 -/
lemma obstruct (h : BasisPair z₀ y₀ P Q) (hx : 0 ≤ det P Q * X P)
    (hd : |dot P Q| ≤ 0.5 * N P) (ho : N P ≤ N Q + 0.0001) :
    ∀ {B : ℕ}, z₀.gcd y₀ = 1 → height (z₀,y₀) ≤ 10^12 * B^30 →
    ∃ v x y z, Frame v x y z ∧ Param z₀ y₀ B v := by
  intro B hp0 hh
  obtain ⟨v,hv⟩ := h.integral
  have hb : polarCoeff1 P Q = v.a1 := congrArg Form.a1 hv.symm
  have hc : polarCoeff2 P Q = v.a2 := congrArg Form.a2 hv.symm
  have hd' : polarCoeff3 P Q = v.a3 := congrArg Form.a3 hv.symm
  have he : polarCoeff4 P Q = v.a4 := congrArg Form.a4 hv.symm

  obtain ⟨z,hZ⟩ : ∃ z : ℤ, Z P = z := ⟨v.a0, congrArg Form.a0 hv.symm⟩
  -- 从 Hessian 及 Jacobian 公式先得到第二个整数不变量与第三个的二倍。
  have hess := hessian P Q
  rw [h.det_sq, mul_one, hZ, hc, hb] at hess
  obtain ⟨y,hY⟩ : ∃ y : ℤ, Y P = y := by
    exact ⟨z*v.a2 - v.a1^2, by rw [hess, Int.cast_sub, Int.cast_mul, Int.cast_pow]⟩
  rw [hY] at hess
  have syz : (z:ℝ)^5 + (y:ℝ)^3 + (det P Q * X P)^2 = 0 := by
    rw [← hZ, ← hY, mul_pow, h.det_sq, one_mul]
    exact syzygy P
  have jac := jacobian P Q
  rw [pow_succ (det P Q) 2, h.det_sq, one_mul, mul_one, hZ, hd', hb, hc, hY] at jac

  obtain ⟨x,hX⟩ : ∃ x : ℤ, det P Q * X P = x := by
    refine integral_of_twice_and_square
      (s := z*(z*v.a3 - v.a1*v.a2) - 2*v.a1*y) (t := -(z^5 + y^3)) ?_ ?_
    · simpa only [Int.cast_sub, Int.cast_mul, Int.cast_ofNat] using jac
    · rw [Int.cast_neg, Int.cast_add, Int.cast_pow, Int.cast_pow]
      exact eq_neg_of_add_eq_zero_right syz
  rw [hX] at hx syz jac

  -- 两个不变量不同时为零，归一化后的短向量长度便有统一下界。
  have sizePos : 0 < size P := by
    have pp := h.pos
    exact lt_of_lt_of_le (by positivity) (size_low P)
  have ht : 1 ≤ height (z,y) := by
    rw [← cast_height hZ hY] at sizePos
    exact Nat.succ_le_iff.mpr (by exact_mod_cast sizePos)
  have low : 0.36 ≤ N P := N_low (by rw [← cast_height hZ hY]; exact_mod_cast ht)
  have sh : ShortPair P Q := ⟨h.det_sq, low, by linarith only [low,ho], hd⟩

  obtain ⟨reduced,param⟩ := h.last sh hp0 hh hv
  refine ⟨v,x,y,z, ?_,param⟩
  constructor
  · by_contra! hz
    rw [hz.1,hz.2] at ht
    exact (by decide : ¬ 1 ≤ height (0,0)) ht
  · exact_mod_cast syz
  · exact_mod_cast hx

  · apply (Nat.cast_le (α := ℝ)).mp
    rw [Nat.cast_natAbs, Int.cast_abs, Nat.cast_ofNat, ← hZ]
    exact sh.boundZ
  · apply (Nat.cast_le (α := ℝ)).mp
    rw [Nat.cast_natAbs, Int.cast_abs, Nat.cast_ofNat, ← hY]
    exact sh.boundY
  · apply (Nat.cast_le (α := ℝ)).mp
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_natAbs, Int.cast_abs,
      Nat.cast_ofNat, ← hb, ← hZ]
    exact sh.boundB
  · apply (Nat.cast_le (α := ℝ)).mp
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_natAbs, Int.cast_abs,
      Nat.cast_ofNat, ← hc, ← hb, ← hZ]
    exact sh.boundC
  · exact_mod_cast hess
  · exact_mod_cast jac
  · have rel := transvectant P Q
    rw [hZ, he, hb, hd', hc] at rel
    exact_mod_cast rel
  · apply form_inj
    rw [(intCast_preserves ℝ).scale, (intCast_preserves ℝ).shear,
      (intCast_preserves ℝ).map_chartZ, hv, ← hX, ← hY, ← hZ, ← hb]
    exact recoverZ P Q h.det_sq
  · apply form_inj
    rw [(intCast_preserves ℝ).scale, (intCast_preserves ℝ).shear,
      (intCast_preserves ℝ).scale, (intCast_preserves ℝ).map_chartY, hv]
    simp only [Int.cast_sub, Int.cast_mul, Int.cast_ofNat, ← hX, ← hY, ← hZ, ← hd', ← hb, ← hc]
    exact recoverY P Q h.det_sq
  · exact reduced


end BasisPair

/-- 任意给定高度的本原解都有短基底参数表示。 -/
theorem reduceFrame {z y x : ℤ} {B : ℕ} (hz : z ≠ 0) (hp : z.gcd y = 1)
    (he : z^5+y^3+x^2 = 0) (hh : height (z,y) ≤ 10^12 * B^30) :
    ∃ v a b c, Frame v a b c ∧ Param z y B v := by
  obtain ⟨P,Q,h,hx,hd,ho⟩ := BasisPair.almost (start hz hp he)
  exact h.obstruct hx hd ho hp hh

end

end Cube25.Ed
