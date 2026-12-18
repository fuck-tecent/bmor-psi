import Conjectures.Goldbach.FctCube25.PData

/-!
# 四次方程的一阶系数

计算一阶系数时，整数因子允许损失一阶。乘积仍然只损失一阶。
选择三个相差整数的局部坐标中赋值最大的一个作为变量，避免在相消处
直接微分后舍掉高次信息。
-/

noncomputable section

namespace CubeTwentyFive.Price

open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic

variable {p : ℕ} [Fact p.Prime]

/-- 带一阶容差的系数估计，记录原值以及一阶系数的误差。 -/
structure Approx (j : Jet p) (u : PadicAlgCl p) (du : ℂ_[p]) (m : ℝ) : Prop where
  /-- 原值的赋值下界。 -/
  val : VBound p u m
  /-- 误差至多损失一阶。 -/
  err : VBound p (j.D u - du) (m - 1)

namespace Approx

variable {j : Jet p} {u v : PadicAlgCl p} {du dv : ℂ_[p]} {m n : ℝ}

/-- 以原来的一阶系数作代表。 -/
theorem refl (j : Jet p) (hu : VBound p u m) : Approx j u (j.D u) m :=
  ⟨hu, by rw [sub_self]; exact VBound.zero⟩

/-- 有理数的系数估计在此精度上可以取零作代表。 -/
theorem const (j : Jet p) (hu : JExact u m (m-1)) : Approx j u 0 m :=
  ⟨hu.val.bound, by rw [sub_zero]; exact hu.der j⟩

/-- 两坐标相差整数时，可以沿用较深坐标的一阶系数。 -/
theorem shift (j : Jet p) (hu : VBound p u m) (hv : VBound p v n)
    (hn : n ≤ m) (c : ℤ) (he : u + c = v) : Approx j v (j.D u) n := by
  subst v
  have hc : VBound p (c : PadicAlgCl p) n := by
    simpa using hv.sub (hu.mono hn)
  have hc' : VBound p (j.D c) (n - 1) := by
    by_cases h : c = 0
    · rw [h, Int.cast_zero, j.D_zero]
      exact VBound.zero
    have hx := JExact.intCast (p := p) h
    exact (hx.der j).mono (sub_le_sub_right (hx.val.bound_iff.mp hc) 1)
  refine ⟨hv, ?_⟩
  have h := (j.add_err (hu.mono hn) hc).mono (show n - 1 ≤ n by linarith)
  simpa using h.add hc'

/-- 乘法误差用原值界控制另一因子，因此不累积阶数损失。 -/
theorem mul (hu : Approx j u du m) (hv : Approx j v dv n) :
    Approx j (u*v) (u*dv + v*du) (m+n) := by
  refine ⟨hu.val.mul hv.val, ?_⟩
  have h₀ := (j.mul_err hu.val hv.val).mono (show m+n-1 ≤ m+n by linarith)
  have h₁ := (hu.val.coe.mul hv.err).mono (show m+n-1 ≤ m+(n-1) by linarith)
  have h₂ := (hu.err.mul hv.val.coe).mono (show m+n-1 ≤ m-1+n by linarith)
  apply ((h₀.add h₁).add h₂).congr
  ring

/-- 三次幂的导数公式。 -/
theorem cube (hu : Approx j u du m) :
    Approx j (u^3) (3*(u : ℂ_[p])^2*du) (3*m) := by
  convert (hu.mul hu).mul hu using 1
  · ring
  · simp only [PadicComplex.coe_eq, map_mul]
    ring
  · ring

/-- 同一量的两种一阶展开相差不超过各自的误差。 -/
theorem compare (hu : Approx j u du m) (hv : Approx j v dv n)
    (he : u = v) (hm : n = m) : VBound p (du-dv) (m-1) := by
  subst v n
  apply (hv.err.sub hu.err).congr
  ring

end Approx

/-- 四次映射的对数导数。平移后的坐标为 `u`，底层变量为 `T`。 -/
theorem quartic_jet {T u L : PadicAlgCl p} {m d r w l n : ℝ}
    (ht : VExact p T m) (hd : VExact p (T-1) d) (hr : VExact p (T-9) r)
    (hw : VExact p (T^2+18*T-27) w)
    (hl : JExact L l (l-1)) (eq : (T-1)*(T-9)^3 = L*T^3)
    (hu : VExact p u n) (htn : m ≤ n) (hdn : d ≤ n) (hrn : r ≤ n)
    (c : ℤ) (he : u+c = T) :
    JExact u n (m+d+r-w-1) := by
  refine ⟨hu, fun j ↦ ?_⟩
  have a₀ := Approx.shift j hu.bound ht.bound htn c he
  have a₁ := Approx.shift j hu.bound hd.bound hdn (c-1)
    (by push_cast; rw [← he]; ring)
  have a₉ := Approx.shift j hu.bound hr.bound hrn (c-9)
    (by push_cast; rw [← he]; ring)
  have hv := hd.mul (hr.pow 3)
  rw [eq] at hv
  have rel := hv.unique (hl.val.mul (ht.pow 3))
  norm_num at rel
  have h := (a₁.mul a₉.cube).compare ((Approx.const j hl).mul a₀.cube) eq rel.symm
  -- 用原方程消去 L。余下的因子恰好是二次式与 (T-9) 的平方。
  have hh := ht.coe.bound.mul h
  have hc := hw.coe.mul (hr.coe.pow 2)
  apply hc.cancel_left
  norm_num at hh ⊢
  apply (hh.mono (show w+2*r+(m+d+r-w-1) ≤ m+(d+3*r-1) by linarith)).congr
  have eq' := congrArg (algebraMap (PadicAlgCl p) ℂ_[p]) eq
  simp only [PadicComplex.coe_eq, map_add, map_sub, map_pow, map_mul, map_one, map_ofNat] at eq' ⊢
  linear_combination -3 * j.D u * eq'

/-- 靠近 1 时取平移后的坐标。 -/
theorem jet_one {T L : PadicAlgCl p} {m d r w l : ℝ}
    (ht : VExact p T m) (hd : VExact p (T-1) d) (hr : VExact p (T-9) r)
    (hw : VExact p (T^2+18*T-27) w)
    (hl : JExact L l (l-1)) (eq : (T-1)*(T-9)^3 = L*T^3)
    (htd : m ≤ d) (hrd : r ≤ d) :
    JExact (T-1) d (m+d+r-w-1) :=
  quartic_jet ht hd hr hw hl eq hd htd le_rfl hrd 1 (by simp)

/-- 靠近 9 时取平移后的坐标。 -/
theorem jet_nine {T L : PadicAlgCl p} {m d r w l : ℝ}
    (ht : VExact p T m) (hd : VExact p (T-1) d) (hr : VExact p (T-9) r)
    (hw : VExact p (T^2+18*T-27) w)
    (hl : JExact L l (l-1)) (eq : (T-1)*(T-9)^3 = L*T^3)
    (htr : m ≤ r) (hdr : d ≤ r) :
    JExact (T-9) r (m+d+r-w-1) :=
  quartic_jet ht hd hr hw hl eq hr htr hdr le_rfl 9 (by norm_num)

/-- 靠近零或无穷时直接取 T。 -/
theorem jet_plain {T L : PadicAlgCl p} {m d r w l : ℝ}
    (ht : VExact p T m) (hd : VExact p (T-1) d) (hr : VExact p (T-9) r)
    (hw : VExact p (T^2+18*T-27) w)
    (hl : JExact L l (l-1)) (eq : (T-1)*(T-9)^3 = L*T^3)
    (hdt : d ≤ m) (hrt : r ≤ m) :
    JExact T m (m+d+r-w-1) :=
  quartic_jet ht hd hr hw hl eq ht le_rfl hdt hrt 0 (by simp)

end CubeTwentyFive.Price
