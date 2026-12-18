import Conjectures.Goldbach.FctCube25.PGain
import Conjectures.Goldbach.FctCube25.PJet
import Conjectures.Goldbach.FctCube25.PWJet
import Conjectures.Goldbach.FctCube25.PValues

/-!
# P 图的非单位纤维

若 t 的赋值不为零，而且不属于三进的两个内部分支，则分母含有
至少二十五重的零点。对 T=t² 直接求导，开平方后的一阶损失由
t 的绝对赋值与坏素数费用共同支付。三进的两个内部分支分别在
深度 3/4 和 1，前者对 W 所在的等式求导，后者先平移到 9。
-/

noncomputable section

namespace CubeTwentyFive.Price.Site

open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic

variable {p : Nat.Primes} {t : PadicAlgCl p.val} (s : Site p t)

/-- 从 T 的一阶界返回 t。开平方额外付出 2 的赋值。 -/
private theorem halve {D : ℝ}
    (hj : JExact (t^2) (2*s.h) (2*s.h-D)) :
    JExact t s.h (s.h-D-e p) := by
  have hk := hj.of_pow (DegreeSix.two p)
  rw [Nat.cast_ofNat, mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)] at hk
  exact hk

/-- 远离三进内部两支时，用统一的一阶损失 1+e+f。
深度的下界确保非活跃分支的收益至少为 −e−f。 -/
private theorem far_pays
    (hd : s.d ≤ 2*s.h) (hr : s.r ≤ 2*s.h)
    (hw : -f p ≤ s.d + s.r - s.w)
    (hm : 3 + 3*f p/2 ≤ |s.h|) (ha : s.A = 0)
    (hlo : e p-f p ≤ 2*s.common) (hhi : s.common ≤ e p/2) :
    s.Pays := by
  obtain ⟨L, l, hL, heq⟩ := s.slope
  have hj := jet_plain s.hT s.hd s.hr s.hw hL heq hd hr
  have hk : JExact (t^2) (2*s.h) (2*s.h-(1+f p)) :=
    hj.mono (by linarith only [hw])
  have ht : JExact t s.h (s.h-((1+f p)+e p)) := by
    rw [← sub_sub]
    exact s.halve hk
  -- 在好素数处费用为零，2、3 处的损失可由标准预算支付。
  have he := e_nonneg p
  have hf := f_nonneg p
  have hfee : e p / 2 = fee p := by
    unfold fee e
    split <;> norm_num
  have hl : e p+3*f p ≤ loss p := by
    unfold e f loss
    split_ifs <;> first | omega | norm_num
  apply s.inactive (G := -e p-f p) ht (by linarith) (hhi.trans hfee.le)
  · linarith
  · linarith only [hm]
  · have hmeas : s.measured = 0 := by simp [measured, ha]
    linarith only [hmeas, hlo, hl]

/-- 极点分支中两个平移的赋值都等于 2h。四次式给 C=6e−2h。 -/
private theorem negative_pays (hh : s.h < 0) : s.Pays := by
  have hd : s.d = 2*s.h := (s.d_eq hh.ne).trans (min_eq_left (by linarith))
  have hr : s.r = 2*s.h :=
    (s.r_eq (by linarith [f_nonneg p])).trans (min_eq_left (by linarith [f_nonneg p]))
  have hc : 0 < s.C := by linarith [s.valA, (s.nonneg).1, e_nonneg p]
  obtain ⟨ha, hx⟩ := s.ca hc
  have hc' : 25 ≤ s.C := s.c_gap.resolve_left hc.ne'
  have heq : s.C = 6*e p - 2*s.h := by linarith [s.valA]
  have hw : s.w = 4*s.h := by linarith [s.valX]
  have hcom : s.common = e p/2 := by
    rw [common, min_eq_left hh.le, heq]
    ring
  apply s.far_pays hd.le hr.le _ _ ha _ hcom.le
  · linarith [f_nonneg p]
  · rw [abs_of_neg hh]
    linarith [ef_le p, f_nonneg p, e_nonneg p]
  · linarith [f_nonneg p]

/-- 靠近零且 h 大于 3 的赋值时，两个平移的赋值是 0 与 2f。
分母的贡献给出 h=C/6−e+f。 -/
private theorem positive_far_pays (hh : f p < s.h) : s.Pays := by
  have h₀ := (f_nonneg p).trans_lt hh
  have hd : s.d = 0 := (s.d_eq h₀.ne').trans (min_eq_right (by linarith))
  have hr : s.r = 2*f p := (s.r_eq hh.ne').trans (min_eq_right (by linarith))
  have hc : 0 < s.C := by linarith [s.valA, (s.nonneg).1, e_nonneg p]
  obtain ⟨ha, hx⟩ := s.ca hc
  have hc' : 25 ≤ s.C := s.c_gap.resolve_left hc.ne'
  have heq : s.C = 6*(e p+s.h-f p) := by linarith [s.valA]
  have hw : s.w = 3*f p := by linarith [s.valX]
  have hcom : s.common = (e p-f p)/2 := by
    rw [common, min_eq_right h₀.le, heq]
    ring
  apply s.far_pays (by linarith) (by linarith) (by linarith) _ ha
    (by linarith) (by linarith [f_nonneg p])
  rw [abs_of_pos h₀]
  linarith [ef_le p, e_nonneg p, f_nonneg p]

/-- 整数常数的一阶损失至多为一。 -/
private lemma constant_bound (p : Nat.Primes) {n : ℕ} {d : ℝ} (hn : n ≠ 0)
    (hv : VExact p.val (n : PadicAlgCl p.val) (d+1)) :
    JBound (n : PadicAlgCl p.val) d d := by
  have h := JExact.natCast (p := p.val) hn
  rw [h.val.unique hv] at h
  exact h.bound.mono (by linarith) (by linarith)

/-- 在三进内部分支中，两个符号均计 −13/6。
当 h=1 时公共赋值为 −1/2，所需预算恰为 16/3。 -/
private theorem three_pay (hp : p.val = 3) (hh : 0 < s.h) (hle : s.h ≤ 1)
    (hc : s.C = 0) {D : ℝ} (hj : JExact t s.h (s.h-D)) (hD : 0 ≤ D)
    (hgap : D ≤ (5+s.h)/3) : s.Pays := by
  have hcom : s.common = -s.h/2 := by
    rw [common, min_eq_right hh.le, hc]
    ring
  have hd := (s.d_eq hh.ne').trans (min_eq_right (by linarith))
  have hm : s.measured = 0 := by simp [measured, hd]
  apply s.inactive (G := -13/6) hj hD
  · norm_num [fee, hp]
    linarith
  · norm_num [f, hp]
  · rw [abs_of_pos hh]
    norm_num [f, hp]
    linarith
  · rw [hm, hcom]
    norm_num [loss, hp]
    linarith

/-- 三进深度小于一时必为 3/4。利用 W 的等式，给 18 和 27
分别保留一阶及二阶的导数精度。 -/
private theorem three_small_pays (hp : p.val = 3) (h₀ : 0 < s.h) (h₁ : s.h < 1) :
    s.Pays := by
  obtain ⟨_, hc, hh, hr⟩ := s.three_inner hp h₀ h₁
  obtain ⟨W, heq, hW⟩ := s.square hc
  have he : e p = 0 := by simp [e, hp]
  rw [he, sub_zero] at hW
  have j18 : JBound (18 : PadicAlgCl p.val) 1 1 := by
    have h := constant_bound p (n := 18) (d := 1) (by decide) (by
      have hv := val_eighteen p
      norm_num [e, f, hp] at hv ⊢
      exact hv)
    simpa only [Nat.cast_ofNat] using h
  have j27 : JBound (27 : PadicAlgCl p.val) 2 2 := by
    have h := constant_bound p (n := 27) (d := 2) (by decide) (by
      have hv := val_twentyseven p
      norm_num [f, hp] at hv ⊢
      exact hv)
    simpa only [Nat.cast_ofNat] using h
  have hj := w_jet (k := 2) s.ht s.hr heq hW (by linarith) h₀.le j18 (by linarith) j27
  apply s.three_pay hp h₀ h₁.le hc (D := 1) _ (by norm_num) (by linarith)
  exact hj.mono (by linarith)

/-- 三进深度恰为一时，先在 T−9 上有界，再加回常数 9 并开平方。 -/
private theorem three_equal_pays (hp : p.val = 3) (hh : s.h = 1) : s.Pays := by
  have h₀ : 0 < s.h := by linarith
  have hd := (s.d_eq h₀.ne').trans (min_eq_right (by linarith))
  have hr := s.r_ge
  have he : e p = 0 := by simp [e, hp]
  have hf : f p = 1 := by simp [f, hp]
  rw [hh, hf, min_self] at hr
  have hc : s.C = 0 := by
    rcases s.c_gap with h | h
    · exact h
    linarith [s.valA, (s.ca (by linarith)).1]
  have hw := s.three_far hp (by linarith)
  obtain ⟨L, l, hL, hL'⟩ := s.slope
  have hj := jet_nine s.hT s.hd s.hr s.hw hL hL' (by linarith) (by linarith)
  have h₉ : JBound (t^2-9) 0 0 := hj.bound.mono (by linarith) (by linarith)
  have jt := h₉.add (JBound.natCast 9)
  rw [Nat.cast_ofNat, sub_add_cancel] at jt
  have ht := s.halve (D := 2) ((jt.exact s.hT).mono (by linarith))
  rw [he, sub_zero] at ht
  exact s.three_pay hp h₀ hh.le hc ht (by norm_num) (by linarith)

/-- 非单位纤维的全部局部估计。仅 3 处要将正深度分成三个区间。 -/
theorem nonunit (hh : s.h ≠ 0) : s.Pays := by
  rcases lt_or_gt_of_ne hh with h | h
  · exact s.negative_pays h
  by_cases hf : f p < s.h
  · exact s.positive_far_pays hf
  have hp : p.val = 3 := by
    by_contra hne
    simp [f, hne, h] at hf
  rw [show f p = 1 by simp [f, hp]] at hf
  rcases lt_or_eq_of_le (not_lt.mp hf) with h₁ | h₁
  · exact s.three_small_pays hp h h₁
  · exact s.three_equal_pays hp h₁

end CubeTwentyFive.Price.Site

end
