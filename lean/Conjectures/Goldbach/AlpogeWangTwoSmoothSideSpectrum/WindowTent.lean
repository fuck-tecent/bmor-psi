import Mathlib.Data.ZMod.ValMinAbs
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Data.Int.Interval

/- WindowTent -/
section SourceWindowTent

namespace WangSieve
noncomputable section

def tent3 (x : ℝ) := (max 0 (1 - |x|))^3

namespace Window

variable {P : ℕ}

def rad (a : ZMod P) : ℝ := |(a.valMinAbs:ℝ)|
def tent (c : ℝ) (a : ZMod P) : ℝ := max 0 (1-c*rad a)
def freq (c : ℝ) (a : ZMod P) := (tent c a)^3
def diff (f : ZMod P → ℝ) (a : ZMod P) := f (a+1) + f (a-1) - 2*f a

lemma rad_eq (a : ZMod P) : rad a = (a.valMinAbs.natAbs:ℝ) := by
  rw [rad,Nat.cast_natAbs,Int.cast_abs]

lemma rad_nonneg (a : ZMod P) : 0 ≤ rad a := abs_nonneg _

lemma rad_neg (a : ZMod P) : rad (-a) = rad a := by
  rw [rad_eq,rad_eq,ZMod.natAbs_valMinAbs_neg]

lemma rad_pos {a : ZMod P} (ha : a ≠ 0) : 0 < rad a := by
  rw [rad_eq,Nat.cast_pos,Int.natAbs_pos,Ne, ZMod.valMinAbs_eq_zero]
  exact ha

lemma rad_half [NeZero P] (a : ZMod P) : 2*rad a ≤ P := by
  rw [rad_eq]
  exact_mod_cast (show 2*a.valMinAbs.natAbs ≤ P by have := ZMod.natAbs_valMinAbs_le a; omega)

lemma rad_cast_le [NeZero P] (n : ℤ) : rad (n:ZMod P) ≤ (n.natAbs:ℝ) := by
  rw [rad_eq,Nat.cast_le]
  by_cases h : -(P:ℤ) < n*2 ∧ n*2 ≤ (P:ℤ)
  · rw [(ZMod.valMinAbs_spec (n:ZMod P) n).mpr ⟨rfl,h⟩]
  · have := ZMod.natAbs_valMinAbs_le (n:ZMod P)
    omega

lemma rad_adjacent [NeZero P] {a : ZMod P} (ha : a ≠ 0) :
    rad (a+1) + rad (a-1) ≤ 2 * rad a := by
  have hp := rad_cast_le (P:=P) (a.valMinAbs+1)
  have hm := rad_cast_le (P:=P) (a.valMinAbs-1)
  rw [Int.cast_add,Int.cast_one,ZMod.coe_valMinAbs] at hp
  rw [Int.cast_sub,Int.cast_one,ZMod.coe_valMinAbs] at hm
  have h : a.valMinAbs ≠ 0 := mt (ZMod.valMinAbs_eq_zero a).mp ha
  apply (add_le_add hp hm).trans
  rw [rad_eq]
  exact_mod_cast (show (a.valMinAbs+1).natAbs + (a.valMinAbs-1).natAbs ≤
      2*a.valMinAbs.natAbs by omega)

lemma freq_eq (M : ℕ) (a : ZMod P) :
    freq ((M:ℝ)/P) a = tent3 ((M:ℝ)*(a.valMinAbs:ℝ)/P) := by
  unfold freq tent tent3 rad
  rw [abs_div,abs_mul,abs_of_nonneg (show (0:ℝ) ≤ M by positivity),
    abs_of_nonneg (show (0:ℝ) ≤ P by positivity),div_mul_eq_mul_div]

lemma freq_neg (c : ℝ) (a : ZMod P) : freq c (-a) = freq c a := by
  unfold freq tent
  rw [rad_neg]

lemma freq_zero (c : ℝ) : freq c (0:ZMod P) = 1 := by
  simp [freq,tent,rad,ZMod.valMinAbs_zero]

lemma freq_nonneg (c : ℝ) (a : ZMod P) : 0 ≤ freq c a := by
  unfold freq tent
  positivity

lemma freq_le_one {c : ℝ} (hc : 0 ≤ c) (a : ZMod P) : freq c a ≤ 1 := by
  have ht : tent c a ≤ 1 :=
    max_le zero_le_one (sub_le_self _ (mul_nonneg hc (rad_nonneg _)))
  exact pow_le_one₀ (le_max_left _ _) ht

lemma freq_zero_of_ge {c : ℝ} {a : ZMod P} (h : 1 ≤ c*rad a) : freq c a = 0 := by
  rw [freq,tent,max_eq_left (sub_nonpos.mpr h)]
  norm_num

lemma freq_lower {c : ℝ} {a : ZMod P} (h : c*rad a ≤ 1/2) : 1/8 ≤ freq c a := by
  have ht : 1/2 ≤ tent c a := le_trans (by linarith : 1/2 ≤ 1-c*rad a) (le_max_right _ _)
  exact (show (1:ℝ)/8 = (1/2:ℝ)^3 by norm_num).le.trans
    (pow_le_pow_left₀ (by norm_num) ht 3)

lemma freq_convex [NeZero P] {c : ℝ} (hc : 0 ≤ c) {a : ZMod P} (ha : a ≠ 0) :
    0 ≤ diff (freq c) a := by
  have hp : 0 ≤ tent c (a+1) := le_max_left _ _
  have hm : 0 ≤ tent c (a-1) := le_max_left _ _
  have ht : 0 ≤ tent c a := le_max_left _ _
  have h : 2*tent c a ≤ tent c (a+1) + tent c (a-1) := by
    have h₁ : 1 - c*rad (a+1) ≤ tent c (a+1) := le_max_right _ _
    have h₂ : 1 - c*rad (a-1) ≤ tent c (a-1) := le_max_right _ _
    rcases le_total (1-c*rad a) 0 with hl|hl
    · rw [tent,max_eq_left hl, mul_zero]
      exact add_nonneg hp hm
    · rw [tent,max_eq_right hl]
      linarith only [h₁,h₂,mul_le_mul_of_nonneg_left (rad_adjacent ha) hc]
  have h₁ := pow_le_pow_left₀ (show 0 ≤ 2*tent c a by positivity) h 3
  have h₂ := mul_nonneg (sq_nonneg (tent c (a+1) - tent c (a-1))) (add_nonneg hp hm)
  unfold diff freq
  linarith only [h₁,h₂]

lemma freq_origin [NeZero P] {c : ℝ} (hc : 0 ≤ c) :
    -(6*c) ≤ diff (freq c) (0:ZMod P) := by
  have hr : rad (1:ZMod P) ≤ 1 := by simpa using rad_cast_le (P:=P) 1
  have ht : 0 ≤ tent c (1:ZMod P) := le_max_left _ _
  have ht' : 1 - c ≤ tent c (1:ZMod P) :=
    le_trans (sub_le_sub_left (mul_le_of_le_one_right hc hr) _) (le_max_right _ _)
  rw [diff,zero_add,zero_sub,freq_neg,freq_zero,freq]
  linarith only [ht',mul_nonneg (sq_nonneg (tent c (1:ZMod P) - 1))
    (show 0 ≤ tent c (1:ZMod P)+2 by positivity)]

end Window
end
end WangSieve

end SourceWindowTent

/- WindowFourier -/
section SourceWindowFourier

namespace WangSieve.Window
open Finset
open scoped ComplexConjugate
noncomputable section

variable {P : ℕ} [NeZero P]

def osc (x a : ZMod P) : ℝ := (ZMod.stdAddChar (x*a)).re

def window (c : ℝ) (x : ZMod P) : ℝ := c * ∑ a, freq c a * osc x a

lemma char_neg (t : ZMod P) : ZMod.stdAddChar (-t) = conj (ZMod.stdAddChar t) := by
  rw [ZMod.stdAddChar_apply,ZMod.stdAddChar_apply,AddChar.map_neg_eq_inv,Circle.coe_inv_eq_conj]

lemma osc_zero (x : ZMod P) : osc x 0 = 1 := by simp [osc]

lemma osc_shift (x a : ZMod P) :
    osc x (a-1) + osc x (a+1) = 2*osc x 1*osc x a := by
  unfold osc
  rw [sub_eq_add_neg, mul_add, mul_neg, mul_one, AddChar.map_add_eq_mul, char_neg,
    mul_add, mul_one, AddChar.map_add_eq_mul]
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

lemma osc_cast (n : ℤ) (a : ZMod P) :
    osc (n:ZMod P) a = Real.cos (2*Real.pi*((n:ℝ)*a.valMinAbs)/P) := by
  have h : (n:ZMod P)*a = (↑(n*a.valMinAbs):ZMod P) := by
    rw [Int.cast_mul,ZMod.coe_valMinAbs]
  rw [osc,h,ZMod.stdAddChar_coe,← Complex.exp_ofReal_mul_I_re]
  congr 2
  push_cast
  ring

lemma osc_one (x : ZMod P) :
    osc x 1 = Real.cos (2*(Real.pi*x.valMinAbs/P)) := by
  have h : x*1 = (x.valMinAbs:ZMod P) := by rw [mul_one,ZMod.coe_valMinAbs]
  rw [osc,h,ZMod.stdAddChar_coe,← Complex.exp_ofReal_mul_I_re]
  congr 2
  push_cast
  ring

lemma osc_abs (x a : ZMod P) : |osc x a| ≤ 1 := by
  rw [← x.coe_valMinAbs,osc_cast]
  exact Real.abs_cos_le_one _

lemma coe_window (c : ℝ) (x : ZMod P) :
    (window c x:ℂ) = (c:ℂ) * ∑ a, (freq c a:ℂ) * ZMod.stdAddChar (x*a) := by
  let z := ∑ a, (freq c a:ℂ) * ZMod.stdAddChar (x*a)
  have hz : conj z = z := by
    unfold z
    rw [map_sum]
    refine Fintype.sum_equiv (Equiv.neg (ZMod P)) _ _ ?_
    intro a
    change _ = (freq c (-a):ℂ) * ZMod.stdAddChar (x*(-a))
    rw [map_mul, Complex.conj_ofReal, freq_neg, mul_neg, char_neg]
  have hr : z.re = ∑ a, freq c a * osc x a := by
    simp only [z,Complex.re_sum,Complex.re_ofReal_mul,osc]
  rw [window, ← hr, Complex.ofReal_mul, Complex.conj_eq_iff_re.mp hz]

lemma transform_window (c : ℝ) (a : ZMod P) :
    (∑ x : ZMod P, (window c x:ℂ) * ZMod.stdAddChar (x*a)) =
      (c:ℂ) * ((freq c a:ℂ)*(P:ℂ)) := by
  have h (t : ZMod P) : (∑ x, ZMod.stdAddChar (x*(t+a))) =
      if t = -a then (P:ℂ) else 0 := by
    rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar P),ZMod.card]
    simp [add_eq_zero_iff_eq_neg,Nat.cast_ite]
  simp_rw [coe_window, mul_assoc (c:ℂ), sum_mul, mul_assoc (freq c _:ℂ),
    ← AddChar.map_add_eq_mul, ← mul_add]
  rw [← mul_sum, sum_comm]
  simp_rw [← mul_sum,h,mul_ite,mul_zero]
  rw [sum_ite_eq', ite_eq_left (mem_univ _), freq_neg]

lemma laplace_identity (f : ZMod P → ℝ) (x : ZMod P) :
    (∑ a, diff f a * (1 - osc x a)) =
      (2*(1-osc x 1)) * ∑ a, f a * osc x a := by
  let g := fun a => 1 - osc x a
  have hp : (∑ a, f (a+1)*g a) = ∑ a, f a*g (a-1) := by
    refine Fintype.sum_equiv (Equiv.addRight (1:ZMod P)) _ _ (fun a => ?_)
    change _ = f (a+1) * g (a+1-1)
    rw [add_sub_cancel_right]
  have hm : (∑ a, f (a-1)*g a) = ∑ a, f a*g (a+1) := by
    refine Fintype.sum_equiv (Equiv.subRight (1:ZMod P)) _ _ (fun a => ?_)
    change _ = f (a-1) * g (a-1+1)
    rw [sub_add_cancel]
  change (∑ a, diff f a * g a) = _
  simp only [diff,sub_mul,add_mul,sum_sub_distrib,sum_add_distrib]
  rw [hp,hm,← sum_add_distrib,← sum_sub_distrib,mul_sum]
  refine sum_congr rfl ?_
  intro a _
  unfold g
  linear_combination -f a * osc_shift x a

lemma laplace_sum (f : ZMod P → ℝ) : (∑ a, diff f a) = 0 := by
  have hp : (∑ a, f (a+1)) = ∑ a, f a := Equiv.sum_comp (Equiv.addRight (1:ZMod P)) f
  have hm : (∑ a, f (a-1)) = ∑ a, f a := Equiv.sum_comp (Equiv.subRight (1:ZMod P)) f
  simp only [diff,sum_sub_distrib,sum_add_distrib,hp,hm,← mul_sum]
  ring

end
end WangSieve.Window

end SourceWindowFourier

/- WindowLaplace -/
section SourceWindowLaplace

namespace WangSieve.Window
open Finset
noncomputable section

variable {P : ℕ} [NeZero P]

lemma laplace_bound {c : ℝ} (hc : 0 ≤ c) (x : ZMod P) :
    0 ≤ window c x * (2*(1-osc x 1)) ∧ window c x * (2*(1-osc x 1)) ≤ 12*c^2 := by
  have hn (a : ZMod P) :
      0 ≤ diff (freq c) a * (1 - osc x a) := by
    by_cases ha : a = 0
    · simp [ha,osc_zero]
    · exact mul_nonneg (freq_convex hc ha)
        (sub_nonneg.mpr (abs_le.mp (osc_abs x a)).2)
  have hu (a : ZMod P) :
      diff (freq c) a * (1 - osc x a) ≤
        2 * diff (freq c) a + if a = 0 then 12*c else 0 := by
    by_cases ha : a = 0
    · rw [ha,osc_zero,ite_eq_left rfl,sub_self,mul_zero]
      linarith only [freq_origin (P:=P) hc]
    · rw [ite_eq_right ha, add_zero, mul_comm (2:ℝ)]
      exact mul_le_mul_of_nonneg_left (by linarith only [(abs_le.mp (osc_abs x a)).1])
        (freq_convex hc ha)
  have he : window c x * (2*(1-osc x 1)) = c * ∑ a, diff (freq c) a * (1 - osc x a) := by
    rw [laplace_identity,window]
    ring
  rw [he]
  refine ⟨mul_nonneg hc (sum_nonneg (fun a _ => hn a)),?_⟩
  apply (mul_le_mul_of_nonneg_left (sum_le_sum (fun a _ => hu a)) hc).trans
  rw [sum_add_distrib,← mul_sum,laplace_sum,sum_ite_eq',ite_eq_left (mem_univ _)]
  exact le_of_eq (by ring)

lemma laplace_scale (x : ZMod P) :
    16*(rad x/P)^2 ≤ 2*(1-osc x 1) := by
  have hp : (0:ℝ) < P := Nat.cast_pos.mpr (NeZero.pos P)
  let t := Real.pi*x.valMinAbs/P
  have habs : |t| = Real.pi*(rad x/P) := by
    unfold t rad
    rw [abs_div,abs_mul,abs_of_pos Real.pi_pos,abs_of_pos hp,mul_div_assoc]
  have ht : |t| ≤ Real.pi/2 := by
    rw [habs,← mul_one_div Real.pi]
    exact mul_le_mul_of_nonneg_left ((div_le_iff₀ hp).mpr
      (by linarith only [rad_half x])) Real.pi_pos.le
  have hs : 2*(rad x/P) ≤ |Real.sin t| := by
    have h := Real.mul_abs_le_abs_sin ht
    rw [habs, ← mul_assoc,div_mul_cancel₀ _ Real.pi_pos.ne'] at h
    exact h
  have hr := pow_le_pow_left₀ (show 0 ≤ 2*(rad x/P) from
    mul_nonneg (by norm_num) (div_nonneg (rad_nonneg _) hp.le)) hs 2
  rw [sq_abs] at hr
  rw [osc_one,Real.cos_two_mul']
  change 16 * (rad x / P) ^ 2 ≤ 2 * (1 - (Real.cos t ^ 2 - Real.sin t ^ 2))
  linarith only [hr,Real.sin_sq_add_cos_sq t]

lemma window_nonneg {c : ℝ} (hc : 0 ≤ c) (x : ZMod P) : 0 ≤ window c x := by
  by_cases hx : x = 0
  · subst x
    apply mul_nonneg hc
    refine sum_nonneg ?_
    intro a _
    simp only [osc,zero_mul,AddChar.map_zero_eq_one,Complex.one_re,mul_one]
    exact freq_nonneg _ _
  · have hp : (0:ℝ) < P := Nat.cast_pos.mpr (NeZero.pos P)
    have ht := rad_pos hx
    have hpos : 0 < 2*(1-osc x 1) :=
      lt_of_lt_of_le (by positivity) (laplace_scale x)
    exact nonneg_of_mul_nonneg_left (laplace_bound hc x).1 hpos

lemma window_decay (M : ℕ) (x : ZMod P) :
    window ((M:ℝ)/P) x * (x.valMinAbs:ℝ)^2 ≤ (M:ℝ)^2 := by
  have hp : (0:ℝ) < P := Nat.cast_pos.mpr (NeZero.pos P)
  have hc : 0 ≤ (M:ℝ)/P := by positivity
  have h := (mul_le_mul_of_nonneg_left (laplace_scale x)
    (window_nonneg hc x)).trans (laplace_bound hc x).2
  rw [div_pow,div_pow,rad,sq_abs] at h
  field_simp at h
  linarith only [h,sq_nonneg (M:ℝ)]

end
end WangSieve.Window

end SourceWindowLaplace

/- WindowMass -/
section SourceWindowMass

namespace WangSieve.Window
open Finset
noncomputable section

variable {P : ℕ} [NeZero P] {L : ℕ} {c : ℝ}

omit [NeZero P] in
lemma freq_support (hc : 0 < c) (hL : c*L = 1) {a : ZMod P} (ha : freq c a ≠ 0) :
    a.valMinAbs ∈ Icc (-(L:ℤ)) (L:ℤ) := by
  have h : c * rad a < 1 := lt_of_not_ge (fun h => ha (freq_zero_of_ge h))
  have h' := le_of_mul_le_mul_left (h.le.trans_eq hL.symm) hc
  rw [rad_eq,Nat.cast_le] at h'
  exact mem_Icc.mpr (by omega)

lemma freq_mass_upper (hc : 0 < c) (hL : c*L = 1) :
    (∑ a : ZMod P, freq c a) ≤ 2*(L:ℝ)+1 := by
  let s := (univ:Finset (ZMod P)).filter (fun a => freq c a ≠ 0)
  have hs : s.card ≤ (Icc (-(L:ℤ)) (L:ℤ)).card :=
    card_le_card_of_injOn ZMod.valMinAbs
      (fun _ ha => freq_support hc hL (mem_filter.mp ha).2)
      ZMod.injective_valMinAbs.injOn
  have he : (∑ a ∈ s, freq c a) = ∑ a : ZMod P, freq c a := by
    refine sum_subset (filter_subset _ _) ?_
    intro a ha hn
    exact not_ne_iff.mp (fun h => hn (mem_filter.mpr ⟨ha,h⟩))
  rw [← he]
  calc
    _ ≤ ∑ _a ∈ s, (1:ℝ) := sum_le_sum (fun a _ => freq_le_one hc.le a)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,mul_one]
      rw [Int.card_Icc] at hs
      exact_mod_cast (show s.card ≤ 2*L+1 by omega)

lemma freq_mass_lower (hc : 0 < c) (hL : c*L = 1) (hl : L ≤ P) :
    (L:ℝ)/16 ≤ ∑ a : ZMod P, freq c a := by
  have hval (a : ℕ) (ha : a ∈ range (L/2+1)) : (a:ZMod P).valMinAbs = a := by
    have h := mem_range.mp ha
    exact ZMod.valMinAbs_natCast_of_le_half (by omega)
  have hsize : (L:ℝ)/16 ≤ ∑ _a ∈ range (L/2+1), (1:ℝ)/8 := by
    rw [sum_const,nsmul_eq_mul,card_range]
    have hl' : (L:ℝ) ≤ 2*((L/2+1:ℕ):ℝ) := by exact_mod_cast (show L ≤ 2*(L/2+1) by omega)
    linarith only [hl']
  apply hsize.trans
  refine sum_le_sum_of_injOn (fun a : ℕ => (a:ZMod P)) ?_ (subset_univ _) ?_
    (fun a _ _ => freq_nonneg _ a)
  · intro a ha b hb he
    have h := congrArg ZMod.valMinAbs he
    rw [hval a ha,hval b hb] at h
    exact Int.ofNat_inj.mp h
  · intro a ha
    apply freq_lower
    rw [rad_eq,hval a ha,Int.natAbs_natCast]
    have hab := mem_range.mp ha
    have hl' : 2*(a:ℝ) ≤ L := by exact_mod_cast (show 2*a ≤ L by omega)
    linarith only [mul_le_mul_of_nonneg_left hl' hc.le,hL]

lemma window_upper (hc : 0 < c) (hc' : c ≤ 1) (hL : c*L = 1) (x : ZMod P) :
    window c x ≤ 3 := by
  have hs : (∑ a, freq c a * osc x a) ≤ ∑ a : ZMod P, freq c a :=
    sum_le_sum (fun a _ => mul_le_of_le_one_right (freq_nonneg c a)
      (abs_le.mp (osc_abs x a)).2)
  apply (mul_le_mul_of_nonneg_left (hs.trans (freq_mass_upper hc hL)) hc.le).trans
  linarith only [hc',hL]

lemma osc_flat {M : ℕ} (n : ℤ) (hn : 8*n.natAbs ≤ M) (a : ZMod P)
    (ha : freq ((M:ℝ)/P) a ≠ 0) : 1/2 ≤ osc (n:ZMod P) a := by
  have hp : (0:ℝ) < P := Nat.cast_pos.mpr (NeZero.pos P)
  have ht : (M:ℝ)/P*rad a < 1 := lt_of_not_ge (fun h => ha (freq_zero_of_ge h))
  rw [div_mul_eq_mul_div, div_lt_iff₀ hp,one_mul] at ht
  have hn' : 8*(n.natAbs:ℝ) ≤ M := by exact_mod_cast hn
  rw [Nat.cast_natAbs, Int.cast_abs] at hn'
  have hs := (mul_le_mul_of_nonneg_right hn' (rad_nonneg a)).trans ht.le
  rw [osc_cast, ← Real.cos_abs (2*Real.pi*((n:ℝ)*a.valMinAbs)/P), ← Real.cos_pi_div_three]
  apply Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith only [Real.pi_pos])
  rw [abs_div,abs_mul,abs_mul (n:ℝ),abs_of_pos hp,abs_of_pos (by positivity : 0 < 2*Real.pi)]
  apply (div_le_iff₀ hp).mpr
  unfold rad at hs
  linarith only [mul_le_mul_of_nonneg_left hs Real.pi_pos.le,
    show 0 ≤ Real.pi*P by positivity]

lemma window_lower {M : ℕ} (hc : 0 < (M:ℝ)/P) (hL : ((M:ℝ)/P)*L = 1)
    (hl : L ≤ P) (n : ℤ) (hn : 8*n.natAbs ≤ M) :
    1/32 ≤ window ((M:ℝ)/P) (n:ZMod P) := by
  have ht (a : ZMod P) :
      1/2 * freq ((M:ℝ)/P) a ≤ freq ((M:ℝ)/P) a * osc (n:ZMod P) a := by
    rw [mul_comm]
    by_cases ha : freq ((M:ℝ)/P) a = 0
    · simp [ha]
    · exact mul_le_mul_of_nonneg_left (osc_flat n hn a ha) (freq_nonneg _ _)
  have hs := sum_le_sum (s:=(univ:Finset (ZMod P))) (fun a _ => ht a)
  rw [← mul_sum] at hs
  have hh := (mul_le_mul_of_nonneg_left (freq_mass_lower hc hL hl)
    (by norm_num : (0:ℝ) ≤ 1/2)).trans hs
  exact (by linarith only [hL] : 1/32 ≤ (M:ℝ)/P*(1/2*((L:ℝ)/16))).trans
    (mul_le_mul_of_nonneg_left hh hc.le)

end
end WangSieve.Window

end SourceWindowMass

/- ProjWindow -/
section SourceProjWindow

namespace WangSieve

open Window Finset

/-- A nonnegative finite majorant with cubic tent spectrum. Nonnegativity
and quadratic decay follow from convexity of its spectrum off the origin. -/
theorem finite_window (P M : ℕ) [NeZero P] (hm : 2 ≤ M) (hd : M ∣ P) (hp : 16*M ≤ P) :
    ∃ W : ZMod P → ℝ, (∀ x, 0 ≤ W x ∧ W x ≤ 10) ∧
      (∀ x : ℤ, 8*x.natAbs ≤ M → (1:ℝ)/100 ≤ W x) ∧
      (∀ x, W x * ((x.valMinAbs : ℝ)^2) ≤ 100 * (M:ℝ)^2) ∧
      ∀ a : ZMod P, (∑ x : ZMod P, (W x : ℂ) * ZMod.stdAddChar (x*a)) =
        ((M:ℝ)*tent3 ((M:ℝ)*(a.valMinAbs:ℝ)/P) : ℝ) := by
  have hm0 : 0 < M := by omega
  have hp0 := NeZero.pos P
  have hP : (0:ℝ) < P := Nat.cast_pos.mpr hp0
  have hM : (0:ℝ) < M := Nat.cast_pos.mpr hm0
  obtain ⟨L,hL⟩ := hd
  have hl : L ≤ P := Nat.le_of_dvd hp0 ⟨M,hL.trans (Nat.mul_comm _ _)⟩
  have hc : 0 < (M:ℝ)/P := by positivity
  have hc' : (M:ℝ)/P ≤ 1 := (div_le_one hP).mpr (Nat.cast_le.mpr (by omega))
  have hL' : (M:ℝ)/P*L = 1 := by
    rw [div_mul_eq_mul_div,← Nat.cast_mul,← hL,div_self hP.ne']
  refine ⟨window ((M:ℝ)/P),fun x =>
    ⟨window_nonneg hc.le x,(window_upper hc hc' hL' x).trans (by norm_num)⟩,?_,?_,?_⟩
  · intro n hn
    exact (by norm_num : (1:ℝ)/100 ≤ 1/32).trans (window_lower hc hL' hl n hn)
  · intro x
    apply (window_decay M x).trans
    linarith only [sq_nonneg (M:ℝ)]
  · intro a
    rw [transform_window,freq_eq]
    push_cast
    have h : (P:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp0.ne'
    field_simp

end WangSieve

end SourceProjWindow
