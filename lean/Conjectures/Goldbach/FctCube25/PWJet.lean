import Conjectures.Goldbach.FctCube25.PData

/-!
# 平方分支的一阶系数

消去四次映射所得的平方给出另一个局部坐标 W。
隐式求导后的主系数乘以 t 恰等于 (t²−9)²，避免除以可能很小的 W。
在二进处，先以 t−1 为坐标再展开，使常数项至少含有 8。
-/

noncomputable section

namespace CubeTwentyFive.Price

open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic


variable {p : ℕ} [Fact p.Prime] {t W : PadicAlgCl p} {h r k w : ℝ}

/-- 已有同阶导数界时，固定项的一阶代表可以取零。 -/
theorem constant_proxy {u : PadicAlgCl p} (j : Jet p)
    (hu : JBound u k k) : j.Proxy u 0 k :=
  ⟨hu.val, by rw [sub_zero]; exact hu.der j⟩

/-- 消去 W 以后剩余的因子。 -/
theorem w_solve (ht : VExact p t h) (hr : VExact p (t^2-9) r)
    (eq : t^4+18*t^2-27 = 8*W*t^3)
    {D : ℂ_[p]}
    (hd : VBound p ((4*(t : ℂ_[p])^3+36*t-24*W*t^2)*D) k) :
    VBound p D (h+k-2*r) := by
  have hcoeff := hr.coe.pow 2
  apply hcoeff.cancel_left
  rw [Nat.cast_ofNat, show 2*r+(h+k-2*r) = h+k by ring]
  apply (ht.coe.bound.mul hd).congr
  have eq' := congrArg (algebraMap (PadicAlgCl p) ℂ_[p]) eq
  simp only [PadicComplex.coe_eq, map_add, map_sub, map_pow, map_mul, map_ofNat] at eq' ⊢
  linear_combination -3 * D * eq'

/-- 直接对平方分支的四次等式求导。 -/
theorem w_jet (ht : VExact p t h) (hr : VExact p (t^2-9) r)
    (eq : t^4+18*t^2-27 = 8*W*t^3) (hW : JBound W 0 0)
    (hk : k ≤ 3*h) (hh : 0 ≤ h)
    (h18 : JBound (18 : PadicAlgCl p) w w) (h18k : k ≤ w+2*h)
    (h27 : JBound (27 : PadicAlgCl p) k k) :
    JExact t h (h+k-2*r) := by
  refine ⟨ht, fun j ↦ ?_⟩
  have jt := j.proxy ht.bound
  have a := (jt.pow 4).mono (show k ≤ (4 : ℕ)*h by norm_num; linarith)
  have b := ((constant_proxy j h18).mul (jt.pow 2)).mono
    (show k ≤ w+(2 : ℕ)*h by norm_num; exact h18k)
  have c := constant_proxy j h27
  have hw := (JBound.natCast (p := p) 8).mul hW
  norm_num at hw
  have d := ((constant_proxy j hw).mul (jt.pow 3)).mono
    (show k ≤ 0+(3 : ℕ)*h by norm_num; exact hk)
  have he := (((a.add b).sub c).sub d).err
  rw [eq, sub_self, j.D_zero] at he
  apply w_solve ht hr eq
  apply he.neg.congr
  simp only [PadicComplex.coe_eq, map_pow, map_mul, map_ofNat]
  norm_num
  ring

/-- 在二进处由 t²−1 的赋值得到足够的平移深度。 -/
theorem shifted_two (he : VExact p (2 : PadicAlgCl p) 1)
    (hd : VExact p (t^2-1) (3/2)) : VBound p (t-1) (1/2) := by
  by_cases h : t-1=0
  · rw [h]
    exact VBound.zero
  obtain ⟨v, hv⟩ := VExact.exists (p:=p) h
  rw [hv.bound_iff]
  by_contra! h'
  have hp := hv.add_of_lt he.bound (by linarith)
  have hm := hv.mul hp
  rw [show (t-1)*(t-1+2)=t^2-1 by ring] at hm
  linarith [hd.unique hm]

/-- 平移二进坐标以后，导数界只损失一阶。 -/
theorem w_jet_two (ht : VExact p t 0)
    (hd : VExact p (t^2-1) (3/2)) (hr : VExact p (t^2-9) (3/2))
    (eq : t^4+18*t^2-27 = 8*W*t^3)
    (he : VExact p (2 : PadicAlgCl p) 1)
    (hW : JBound W 0 (0-1)) :
    JExact t 0 (0-1) := by
  have two : JExact (2 : PadicAlgCl p) 1 (1-1) := by
    rw [sub_self]
    exact ((JBound.natCast (p:=p) 2).exact (by simpa using he))
  have four := two.pow_loss 2
  have eight := two.pow_loss 3
  norm_num at four eight
  have f : JBound (4 : PadicAlgCl p) 1 1 :=
    four.bound.mono (by norm_num) le_rfl
  have g : JBound (8 : PadicAlgCl p) 2 2 :=
    eight.bound.mono (by norm_num) le_rfl
  have z : JBound (24 : PadicAlgCl p) 2 2 := by
    have a := eight.bound.mul (JBound.natCast (p:=p) 3)
    norm_num at a
    exact a.mono (by norm_num) le_rfl
  have u : JBound (40 : PadicAlgCl p) 2 2 := by
    have a := eight.bound.mul (JBound.natCast (p:=p) 5)
    norm_num at a
    exact a.mono (by norm_num) le_rfl
  have e : JBound (8*W) 2 2 := by
    have a := eight.bound.mul hW
    norm_num at a
    exact a.mono (by norm_num) le_rfl
  refine ⟨ht, fun j ↦ ?_⟩
  have jt := j.proxy (shifted_two he hd)
  have zt : j.Proxy t (j.D (t-1)) 0 := by
    simpa using (jt.mono (by norm_num : (0:ℝ) ≤ 1/2)).add Jet.Proxy.one
  have a := (jt.pow 4).mono (show (2 : ℝ) ≤ (4 : ℕ)*(1/2 : ℝ) by norm_num)
  have b := ((constant_proxy j f).mul (jt.pow 3)).mono
    (show (2 : ℝ) ≤ 1+(3 : ℕ)*(1/2 : ℝ) by norm_num)
  have c := ((constant_proxy j z).mul (jt.pow 2)).mono
    (show (2 : ℝ) ≤ 2+(2 : ℕ)*(1/2 : ℝ) by norm_num)
  have d := ((constant_proxy j u).mul jt).mono (show (2 : ℝ) ≤ 2+1/2 by norm_num)
  have q := ((constant_proxy j e).mul (zt.pow 3)).mono
    (show (2 : ℝ) ≤ 2+(3 : ℕ)*(0 : ℝ) by norm_num)
  have h := (((((a.add b).add c).add d).sub (constant_proxy j g)).sub q).err
  have ident : (t-1)^4+4*(t-1)^3+24*(t-1)^2+40*(t-1)-8-8*W*t^3 = 0 := by
    linear_combination eq
  rw [ident, j.D_zero] at h
  rw [zt.der_iff (by norm_num)]
  convert w_solve (k:=2) (D:=j.D (t-1)) ht hr eq ?_ using 1
  · norm_num
  apply h.neg.congr
  simp only [PadicComplex.coe_eq, map_sub, map_pow, map_mul, map_one, map_ofNat]
  norm_num
  ring

end CubeTwentyFive.Price
