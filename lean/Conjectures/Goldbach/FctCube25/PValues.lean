import Conjectures.Goldbach.FctCube25.PSite

/-!
# 四次纤维的分支判别

三处中心在特征 2 与 3 以外互不相撞。在 3 处，t² 和 t²−9
可能同时有正赋值，需用平方分支方程确定内侧的唯一额外深度 3/4。
-/

noncomputable section

namespace CubeTwentyFive.Price

open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic


variable {p : Nat.Primes} {t : PadicAlgCl p.val}

/-- 2 的赋值上界。 -/
theorem e_le (p : Nat.Primes) : e p ≤ 1 := (val_two p).two_le

/-- 3 的赋值非负。 -/
theorem f_nonneg (p : Nat.Primes) : 0 ≤ f p := by unfold f; split <;> norm_num

/-- 两类坏素数不会同时出现。 -/
theorem ef_le (p : Nat.Primes) : e p + f p ≤ 1 := by
  unfold e f
  split_ifs <;> first | omega | norm_num

/-- 8 的赋值。 -/
theorem val_eight (p : Nat.Primes) : VExact p.val (8 : PadicAlgCl p.val) (3*e p) := by
  convert (val_two p).pow 3 using 1
  norm_num

/-- 9 的赋值。 -/
theorem val_nine (p : Nat.Primes) : VExact p.val (9 : PadicAlgCl p.val) (2*f p) := by
  convert (val_three p).pow 2 using 1
  norm_num

/-- 18 的赋值。 -/
theorem val_eighteen (p : Nat.Primes) : VExact p.val (18 : PadicAlgCl p.val) (e p+2*f p) := by
  convert (val_two p).mul (val_nine p) using 1
  norm_num

/-- 27 的赋值。 -/
theorem val_twentyseven (p : Nat.Primes) : VExact p.val (27 : PadicAlgCl p.val) (3*f p) := by
  convert (val_three p).pow 3 using 1
  norm_num

namespace Site
variable (s : Site p t)

/-- 底层自变量 T 的赋值。 -/
theorem hT : VExact p.val (t^2) (2*s.h) := by
  simpa only [Nat.cast_ofNat] using s.ht.pow 2

/-- T 不为单位时，T−1 的赋值确定。 -/
theorem d_eq (h : s.h ≠ 0) : s.d = min (2*s.h) 0 :=
  s.hd.unique (s.hT.sub_of_ne VExact.one (by intro he; apply h; linarith))

/-- T 与 9 的赋值不同时，T−9 的赋值确定。 -/
theorem r_eq (h : s.h ≠ f p) : s.r = min (2*s.h) (2*f p) :=
  s.hr.unique (s.hT.sub_of_ne (val_nine p) (by intro he; apply h; linarith))

/-- T−1 的一般下界。 -/
theorem d_ge : min (2*s.h) 0 ≤ s.d :=
  s.hd.bound_iff.mp (s.hT.bound.sub_min VExact.one.bound)

/-- T−9 的一般下界。 -/
theorem r_ge : min (2*s.h) (2*f p) ≤ s.r :=
  s.hr.bound_iff.mp (s.hT.bound.sub_min (val_nine p).bound)

/-- 两个平移坐标相差 8，较浅者的深度至多为 8 的赋值。 -/
theorem dr : (s.d=s.r ∧ s.d ≤ 3*e p) ∨
    (s.d=3*e p ∧ 3*e p ≤ s.r) ∨ (s.r=3*e p ∧ 3*e p ≤ s.d) := by
  have h := s.hd.bound.sub_min s.hr.bound
  rw [show t^2-1-(t^2-9) = 8 by ring] at h
  have hmin := (val_eight p).bound_iff.mp h
  rcases lt_trichotomy s.d s.r with hd|hd|hd
  · have h' := s.hd.sub_of_lt s.hr.bound hd
    rw [show t^2-1-(t^2-9) = 8 by ring] at h'
    exact .inr (.inl ⟨h'.unique (val_eight p), by linarith [h'.unique (val_eight p)]⟩)
  · exact .inl ⟨hd, by simpa [← hd] using hmin⟩
  · have h' := s.hr.sub_of_lt s.hd.bound hd
    rw [show t^2-9-(t^2-1) = -8 by ring] at h'
    exact .inr (.inr ⟨h'.unique (val_eight p).neg, by linarith [h'.unique (val_eight p).neg]⟩)

/-- 单位纤维的分母必为单位。 -/
theorem c_zero (hh : s.h = 0) : s.C=0 := by
  have hd := s.d_ge
  have hr := s.r_ge
  rw [hh, mul_zero, min_self] at hd
  rw [hh, mul_zero, min_eq_left (by linarith [f_nonneg p] : 0 ≤ 2*f p)] at hr
  rcases s.c_gap with h|h
  · exact h
  linarith [s.valA, (s.ca (by linarith)).1, e_le p]

/-- 三进外圈由常数项 27 决定平方分支的赋值。 -/
theorem three_far (hp : p.val=3) (hh : 3/4 < s.h) : s.w=3 := by
  have a := s.hT.pow 2
  have b := (val_eighteen p).mul s.hT
  have c := (val_twentyseven p).neg
  norm_num [show e p=0 by simp [e,hp], show f p=1 by simp [f,hp]] at a b c
  have h := c.add_of_lt (a.bound.add_min b.bound) (by
    exact lt_min (by linarith) (by linarith))
  rw [add_comm, ← sub_eq_add_neg] at h
  exact s.hw.unique h

/-- 三进内圈由首项 T² 决定平方分支的赋值。 -/
theorem three_near (hp : p.val=3) (hh : s.h < 3/4) : s.w=4*s.h := by
  have a := s.hT.pow 2
  have b := (val_eighteen p).mul s.hT
  have c := val_twentyseven p
  norm_num [show e p=0 by simp [e,hp], show f p=1 by simp [f,hp]] at a b c
  have h := (a.add_of_lt b.bound (by linarith)).sub_of_lt c.bound (by linarith)
  exact (s.hw.unique h).trans (by ring)

/-- 唯一剩余的内部深度来自二次分歧。 -/
theorem three_inner (hp : p.val=3) (h₀ : 0 < s.h) (h₁ : s.h < 1) :
    s.A=0 ∧ s.C=0 ∧ s.h=3/4 ∧ s.r=3/2 := by
  have hd : s.d=0 := (s.d_eq h₀.ne').trans (min_eq_right (by linarith))
  have hr : s.r=2*s.h := (s.r_eq (by simp [f, hp]; linarith)).trans
    (min_eq_left (by simp [f, hp]; linarith))
  have ha := s.valA
  have hx := s.valX
  norm_num [e, hp] at ha hx
  have heq : s.A=s.C := by linarith
  have hc : s.C=0 := by
    rcases s.c_gap with h|h
    · exact h
    linarith [(s.ca (by linarith)).1]
  have hm : s.h=3/4 := by
    rcases lt_trichotomy s.h (3/4) with h|h|h
    · rcases s.x_gap with hx'|hx' <;> linarith [s.three_near hp h]
    · exact h
    · rcases s.x_gap with hx'|hx' <;> linarith [s.three_far hp h]
  exact ⟨heq.trans hc, hc, hm, by linarith⟩

end Site

end CubeTwentyFive.Price
