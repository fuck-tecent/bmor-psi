import Conjectures.Goldbach.FctCube25.PGain
import Conjectures.Goldbach.FctCube25.PJet
import Conjectures.Goldbach.FctCube25.PWJet
import Conjectures.Goldbach.FctCube25.PValues

/-!
# 二进单位分支

两个中心相差 8。浅层上两者同深，先由平方分支或平移后的对数导数
控制一阶系数。碰撞深度达到 3 后，两个中心的估计都可转移到 T−1。
-/

noncomputable section

namespace CubeTwentyFive.Price

open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic


namespace Site

variable {p : Nat.Primes} {t : PadicAlgCl p.val} (s : Site p t)

/-- 二进处分支进入极小平移坐标时，两个符号都至少有半阶深度。 -/
private theorem half_depth {d : ℝ}
    (he : VExact p.val (2 : PadicAlgCl p.val) 1)
    (hd : VExact p.val (t^2-1) d) (h : 1 ≤ d) :
    VBound p.val (t-1) (1/2) := by
  by_cases hz : t-1=0
  · rw [hz]
    exact VBound.zero
  obtain ⟨v, hv⟩ := VExact.exists (p:=p.val) hz
  rw [hv.bound_iff]
  by_contra! h'
  have hp := hv.add_of_lt he.bound (by linarith)
  have hm := hv.mul hp
  rw [show (t-1)*(t-1+2)=t^2-1 by ring] at hm
  linarith [hd.unique hm]

/-- 浅层只需恢复半阶精度。 -/
private theorem two_shallow (hh : s.h=0) (hp : p.val=2)
    (hd : 9/4 ≤ s.d) (hd' : s.d ≤ 3) (hr : s.d=s.r)
    (hw : s.w=3) (ha : 0 < s.A) :
    s.Pays := by
  have h₂ : VExact p.val (2 : PadicAlgCl p.val) 1 := by
    simpa only [show e p=1 by simp [e,hp]] using val_two p
  obtain ⟨L, l, hl, hL⟩ := s.slope
  have hz := jet_one s.hT s.hd s.hr s.hw hl hL (by linarith) (by linarith)
  -- 把高于 9/4 的原深度降至 3/2，以便直接开平方根。
  have h₁ : JBound (t^2-1) (3/2) (3/2-1) := hz.bound.mono (by linarith) (by linarith)
  have hnear : VBound p.val (t-1) (3/2-1) := by
    convert half_depth h₂ s.hd (by linarith) using 1
    norm_num
  have hn : VExact p.val ((2:ℕ) : PadicAlgCl p.val) 1 := by simpa only [Nat.cast_ofNat] using h₂
  have h₂' := h₁.peel_one hn (by norm_num) hnear (by norm_num)
  have ha' := h₂'.add_min (JExact.one (p:=p.val)).bound
  rw [sub_add_cancel] at ha'
  have hj : JExact t s.h (s.h-1/2) := (ha'.exact s.ht).mono
    (by rw [hh]; norm_num)
  have hc : s.common=0 := by simp [common, hh, s.c_zero hh]
  apply s.inactive (G := -(1/2)) hj (by norm_num)
  · norm_num [hc, fee, hp]
  · norm_num [f, hp]
  · norm_num [f, hp, hh]
  · norm_num [loss, hp, measured, ha, hc]
    linarith

/-- 立方项为二进单位时，两个平移坐标恰有 3/2 阶。 -/
private theorem two_zero (hh : s.h=0) (hp : p.val=2) (ha : s.A=0)
    (hd : s.d=3/2) (hr : s.r=3/2) :
    s.Pays := by
  obtain ⟨W, heq, hw⟩ := s.square (s.c_zero hh)
  have he : e p=1 := by simp [e,hp]
  have h₂ := val_two p
  rw [he] at hw h₂
  have ht := s.ht
  have ht₁ := s.hd
  have ht₉ := s.hr
  rw [hh] at ht
  rw [hd] at ht₁
  rw [hr] at ht₉
  have hj := w_jet_two ht ht₁ ht₉ heq h₂ hw
  have hc : s.common=0 := by simp [common, hh, s.c_zero hh]
  apply s.inactive (D := 1) (G := -1) (by rwa [hh]) (by norm_num)
  · norm_num [hc, fee, hp]
  · norm_num [f, hp]
  · norm_num [f, hp, hh]
  · norm_num [loss, hp, measured, ha, hc]

/-- 当 T−9 更深时，从该处的计算恢复 T−1 的所需深度。 -/
private theorem two_nine (hh : s.h=0) (hp : p.val=2) (ha : 0 < s.A)
    (hd : s.d=3) (hr : 3 ≤ s.r) (hw : s.w=3) :
    s.Pays := by
  obtain ⟨L, l, hl, hL⟩ := s.slope
  have hz := jet_nine s.hT s.hd s.hr s.hw hl hL (by linarith) (by linarith)
  have three : JBound (t^2-9) 3 (3-1) := hz.bound.mono hr (by linarith)
  have h₂ : JExact (2 : PadicAlgCl p.val) 1 (1-1) := by
    have h := val_two p
    rw [show e p=1 by simp [e,hp]] at h
    rw [sub_self]
    exact (JBound.natCast (p:=p.val) 2).exact (by simpa only [Nat.cast_ofNat] using h)
  have h₈ : JBound (8 : PadicAlgCl p.val) 3 (3-1) := by
    convert (h₂.pow_loss 3).bound using 1 <;> norm_num
  have h := three.add h₈
  rw [show t^2-9+8=t^2-1 by ring] at h
  apply s.active hh (s.c_zero hh) ha hd.ge
  rw [hd]
  exact h.exact (by rw [← hd]; exact s.hd)

/-- 二进单位分支的完整分类。 -/
theorem unit_two (hh : s.h=0) (hp : p.val=2) :
    s.Pays := by
  have he : e p=1 := by simp [e,hp]
  have hc := s.c_zero hh
  have hA := s.valA
  have hX := s.valX
  rcases s.a_gap with ha|ha
  · apply s.two_zero hh hp ha <;> rcases s.dr with h|h|h <;> linarith
  have hx := s.ax (by linarith)
  have hw : s.w=3 := by linarith
  rcases s.dr with h|h|h
  · exact s.two_shallow hh hp (by linarith) (by linarith) h.1 hw (by linarith)
  · exact s.two_nine hh hp (by linarith) (by linarith) (by linarith) hw
  obtain ⟨L, l, hl, hL⟩ := s.slope
  have hz := jet_one s.hT s.hd s.hr s.hw hl hL (by linarith) (by linarith)
  exact s.active hh hc (by linarith) (by linarith) (hz.mono (by linarith))

end Site

end CubeTwentyFive.Price
