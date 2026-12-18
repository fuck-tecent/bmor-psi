import Conjectures.Goldbach.FctCube25.PGain
import Conjectures.Goldbach.FctCube25.PJet
import Conjectures.Goldbach.FctCube25.PWJet
import Conjectures.Goldbach.FctCube25.PValues

/-!
# 奇素数处的单位分支

当 t 为单位而剩余特征为奇数时，T−1 与 T−9 不会同时落入极大理想。
若两者都可逆，改用平方分支求导。靠近 9 的根不产生费用，靠近 1 的根
同时给出两条目标线的贡献。
-/

noncomputable section

namespace CubeTwentyFive.Price

open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic


namespace Site

variable {p : Nat.Primes} {t : PadicAlgCl p.val} (s : Site p t)

/-- 单位根且分母为单位，两个齐次坐标没有公共因子。 -/
theorem common_zero (hh : s.h=0) : s.common = 0 := by
  simp [common, hh, s.c_zero hh]

/-- 对单位处的非靶分支，导数整性已足够。 -/
theorem unit_integral (hh : s.h=0) (hp : p.val ≠ 2) (hd : s.d=0)
    (hj : JBound t 0 0) : s.Pays := by
  have hmeas : s.measured = 0 := by simp [measured, hd]
  have he : JExact t s.h (s.h-0) := by
    simpa [hh] using hj.exact s.ht
  apply s.inactive (G := -f p/2) he (by norm_num)
  · simp [s.common_zero hh, fee, hp]
  · exact le_rfl
  · simp [hh]
  · rw [hmeas, s.common_zero hh]
    by_cases h₃ : p.val=3 <;> norm_num [loss, f, hp, h₃]

/-- 在 9 附近，先恢复 T 的整性，再开二次根。 -/
theorem unit_nine (hh : s.h=0) (hp : p.val ≠ 2) (hd : s.d=0)
    (hr : 1 ≤ s.r) (hw : s.w=0) :
    s.Pays := by
  have he : e p=0 := by simp [e, hp]
  obtain ⟨L, l, hl, hL⟩ := s.slope
  have hz := jet_nine s.hT s.hd s.hr s.hw hl hL (by linarith) (by linarith)
  have h₁ := hz.bound.mono (show 0 ≤ s.r by linarith)
    (show 0 ≤ 2*s.h+s.d+s.r-s.w-1 by linarith)
  have h₂ := h₁.add (JBound.natCast (p := p.val) 9)
  rw [Nat.cast_ofNat, sub_add_cancel] at h₂
  have ht : JExact (t^2) 0 (0-0) := by
    simpa [hh] using h₂.exact s.hT
  have hv : VExact p.val (↑(2 : ℕ) : PadicAlgCl p.val) (e p) := by
    simpa only [Nat.cast_ofNat] using val_two p
  apply s.unit_integral hh hp hd
  simpa [he] using (ht.of_pow hv).bound

/-- 两个平移都为单位，W 方程的导数系数也是单位。 -/
theorem unit_regular (hh : s.h=0) (hp : p.val ≠ 2) (hd : s.d=0) (hr : s.r=0) :
    s.Pays := by
  obtain ⟨W, heq, hw⟩ := s.square (s.c_zero hh)
  have he : e p=0 := by simp [e, hp]
  rw [he, sub_zero] at hw
  have h18 : JBound (18 : PadicAlgCl p.val) 0 0 := by
    simpa only [Nat.cast_ofNat] using JBound.natCast (p:=p.val) 18
  have h27 : JBound (27 : PadicAlgCl p.val) 0 0 := by
    simpa only [Nat.cast_ofNat] using JBound.natCast (p:=p.val) 27
  have ht := w_jet (k:=0) s.ht s.hr heq hw (by linarith) (by linarith)
    h18 (by linarith) h27
  apply s.unit_integral hh hp hd
  simpa [hh, hr] using ht.bound

/-- 奇素数的单位分支。 -/
theorem unit_odd (hh : s.h=0) (hp : p.val ≠ 2) :
    s.Pays := by
  have he : e p=0 := by simp [e, hp]
  have hc := s.c_zero hh
  have hA := s.valA
  have hX := s.valX
  have hd0 : 0 ≤ s.d := by simpa [hh] using s.d_ge
  have hr0 : 0 ≤ s.r := by simpa [hh, min_eq_left (mul_nonneg
    (by norm_num : (0:ℝ) ≤ 2) (f_nonneg p))] using s.r_ge
  have hsep : s.d=0 ∨ s.r=0 := by
    rcases s.dr with h|h|h
    · left; linarith
    · left; linarith
    · right; linarith
  rcases s.a_gap with ha|ha
  · exact s.unit_regular hh hp (by linarith) (by linarith)
  have hx := s.ax (by linarith)
  have hw : s.w=0 := by linarith
  rcases hsep with hd|hr
  · exact s.unit_nine hh hp hd (by linarith) hw
  obtain ⟨L, l, hl, hL⟩ := s.slope
  have hz := jet_one s.hT s.hd s.hr s.hw hl hL (by linarith) (by linarith)
  exact s.active hh hc (by linarith) (by linarith) (hz.mono (by linarith))

end Site

end CubeTwentyFive.Price
