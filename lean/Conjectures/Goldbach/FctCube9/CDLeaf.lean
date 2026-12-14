import Mathlib.Tactic
import Mathlib.RingTheory.Int.Basic
namespace FctCube9.CD
def C (s t : ℤ) := s*(s^3+8*t^3)
def D (s t : ℤ) := 4*t*(t^3-s^3)
def FLT3 : Prop := ∀ a b c : ℤ, a^3+b^3=c^3 → a=0 ∨ b=0 ∨ c=0
def AP3 : Prop := ∀ a b c : ℤ, a^3+b^3=2*c^3 → a=b ∨ c=0
private theorem o3 : Odd (3:ℕ) := by decide
private theorem isodd (s : ℤ) (h : s % 2 = 1) : Odd s := ⟨s/2, by omega⟩
private theorem powpar (x : ℤ) : x^3 % 2 = x % 2 := by
  rw [show x^3=(x*x)*(x) by ring, Int.mul_emod (x*x) x 2, Int.mul_emod x x 2]
  rcases (show x % 2=0 ∨ x % 2=1 by omega) with e|e <;> norm_num [e]
private theorem abs_one_of_self {s : ℤ} (hc : IsCoprime s s) : s.natAbs=1 := by
  exact Int.isUnit_iff_natAbs_eq.mp (show IsUnit s from hc.isUnit_of_dvd (dvd_refl s))
theorem C_small (flt : FLT3) {s t y : ℤ} (hc : IsCoprime s t)
    (hs : s % 2=1) (h : y^3=C s t) : y.natAbs ≤ 1 := by
  have ht : IsCoprime s (2*t) := (Int.isCoprime_two_right.mpr (isodd s hs)).mul_right hc
  have H : IsCoprime s (s^3+8*t^3) := by
    convert ((ht.pow_right (n := 3)).add_mul_left_right (z := s^2)) using 1 <;> ring
  obtain ⟨b,hb⟩ := Int.eq_pow_of_mul_eq_pow_odd_right H o3 h.symm
  have hfb : s^3+(2*t)^3=b^3 := by linear_combination hb
  rcases flt s (2*t) b hfb with ha|ht0|hb0
  · omega
  · have et : t=0 := by omega
    have a1 : s.natAbs=1 := Int.isUnit_iff_natAbs_eq.mp ((et ▸ hc).isUnit_of_dvd (dvd_zero s))
    have E : y^3=1^3 := by
      rcases Int.natAbs_eq_natAbs_iff.mp (show s.natAbs=(1:ℤ).natAbs by simpa using a1) with es|es
      · simpa [C,et,es] using h
      · norm_num [C,et,es] at h ⊢
        exact h
    rw [o3.pow_injective E]
    decide
  · have E : s= -(2*t) := by
      apply o3.pow_injective
      simp only [hb0, zero_pow (by decide : (3:ℕ)≠0)] at hfb
      linear_combination hfb
    omega
theorem D_class (flt : FLT3) (ap : AP3) {s t y : ℤ} (hc : IsCoprime s t)
    (hs : s % 2=1) (hy : 1 < y.natAbs) (h : y^3=D s t) : C s t = -7 ∧ y=2 := by
  have hn : y ≠ 0 := by intro e; simp [e] at hy
  have H : IsCoprime t (t^3-s^3) := by
    convert ((hc.symm.pow_right (n := 3)).neg_right).add_mul_left_right (z := t^2) using 1 <;> ring
  by_cases ht : t % 2=0
  · have hd : (t^3-s^3) % 2=1 := by
      have ht' : t^3 % 2 = 0 := by rw [powpar, ht]
      have hs' : s^3 % 2 = 1 := by rw [powpar, hs]
      omega
    have h4 : IsCoprime (4*t) (t^3-s^3) := by
      have h2 : IsCoprime (2 : ℤ) (t^3-s^3) := (Int.isCoprime_two_right.mpr (isodd _ hd)).symm
      exact (show IsCoprime (4:ℤ) (t^3-s^3) by convert h2.pow_left (m := 2) using 1 <;> norm_num).mul_left H
    obtain ⟨b,hb⟩ := Int.eq_pow_of_mul_eq_pow_odd_right h4 o3 h.symm
    have hf : s^3+b^3=t^3 := by linear_combination -hb
    rcases flt s b t hf with e|e|e
    · omega
    · have hzero : y^3=0 := by simpa [D, hb,e] using h
      exact False.elim (hn (o3.pow_injective (show y^3=(0:ℤ)^3 by simpa using hzero)))
    · have hzero : y^3=0 := by simpa [D,e] using h
      exact False.elim (hn (o3.pow_injective (show y^3=(0:ℤ)^3 by simpa using hzero)))
  · have hi : IsCoprime t 2 := Int.isCoprime_two_right.mpr (isodd t (by omega))
    have hp : IsCoprime t (4*(t^3-s^3)) := (show IsCoprime t 4 by convert hi.pow_right (n := 2) using 1 <;> norm_num).mul_right H
    have h' : t*(4*(t^3-s^3))=y^3 := by unfold D at h; linear_combination -h
    obtain ⟨b,hb⟩ := Int.eq_pow_of_mul_eq_pow_odd_right hp o3 h'
    have be : b % 2=0 := by
      by_contra hbne
      have hh := congrArg (· % (2:ℤ)) hb
      rw [Int.mul_emod, powpar] at hh
      norm_num [show b % 2=1 by omega] at hh
    let l : ℤ := b/2
    have el : b=2*l := by dsimp [l]; omega
    have eq : t^3+(-s)^3=2*l^3 := by
      rw [el] at hb
      have E : 4*(t^3+(-s)^3)=4*(2*l^3) := by linear_combination hb
      omega
    have neg : t= -s := (ap t (-s) l eq).resolve_right (fun e => by
      have hzero : y^3=0 := by simp [D, show t^3-s^3=0 by rw [el,e] at hb; nlinarith] at h ⊢; exact h
      exact hn (o3.pow_injective (show y^3=(0:ℤ)^3 by simpa using hzero)))
    have hh : IsCoprime s (-s) := by simpa only [neg] using hc
    have hss : IsCoprime s s := by simpa only [neg_neg] using hh.neg_right
    have hx := abs_one_of_self hss
    rcases Int.natAbs_eq_natAbs_iff.mp (show s.natAbs=(1:ℤ).natAbs by simpa using hx) with e|e
    · refine ⟨by norm_num [C,e,neg], o3.pow_injective ?_⟩
      norm_num [D,e,neg] at h ⊢; exact h
    · refine ⟨by norm_num [C,e,neg], o3.pow_injective ?_⟩
      norm_num [D,e,neg] at h ⊢; exact h


end FctCube9.CD
