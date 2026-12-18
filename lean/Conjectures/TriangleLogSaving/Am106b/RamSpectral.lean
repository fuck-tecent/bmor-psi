import Conjectures.TriangleLogSaving.Am106b.RamArithmetic
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.NumberTheory.Divisors
import Mathlib.Algebra.Order.Interval.Finset.SuccPred
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Data.Int.ModEq
namespace RamPrefix
noncomputable section

def ringFreq (q a : ℕ) : ℂ := e (2*Real.pi*a/q)

end
end RamPrefix

namespace RamPrefix
open Finset

noncomputable section

def fullSaw (z : ℂ) (h n : ℕ) : ℂ :=
  ∑ a ∈ Ico 1 h, (z^a)^n/(1-(z^a)⁻¹)

theorem root_nontriv {z : ℂ} {h a : ℕ} (hz : IsPrimitiveRoot z h)
    (ha : a ∈ Ico 1 h) : z^a ≠ 1 := by
  intro hi
  have hd := (hz.pow_eq_one_iff_dvd _).mp hi
  exact (not_le_of_gt (mem_Ico.mp ha).2)
    (Nat.le_of_dvd (mem_Ico.mp ha).1 hd)

theorem root_nz {z : ℂ} {h : ℕ} (hh : 0 < h) (hz : IsPrimitiveRoot z h) : z ≠ 0 := by
  intro he
  simpa only [he,zero_pow hh.ne',zero_ne_one] using hz.pow_eq_one

theorem sum_reflect_Ico {A : Type*} [AddCommMonoid A] (h : ℕ) (g : ℕ → A) :
    (∑ a ∈ Ico 1 h, g (h-a)) = ∑ a ∈ Ico 1 h, g a := by
  refine sum_bij (fun a _ => h-a) ?_ ?_ ?_ ?_
  · intro a ha
    obtain ⟨h₁,h₂⟩ := mem_Ico.mp ha
    exact mem_Ico.mpr (by omega)
  · intro a ha b hb h
    have := (mem_Ico.mp ha).2
    have := (mem_Ico.mp hb).2
    omega
  · intro a ha
    obtain ⟨h₁,h₂⟩ := mem_Ico.mp ha
    exact ⟨h-a,mem_Ico.mpr (by omega),by omega⟩
  · intros
    rfl

theorem saw_pair {x : ℂ} (h₀ : x ≠ 0) (h₁ : x ≠ 1) :
    (1-x⁻¹)⁻¹ + (1-x)⁻¹ = 1 := by
  have hi : (1-x⁻¹) ≠ 0 := sub_ne_zero.mpr (fun he => h₁ (inv_eq_one.mp he.symm))
  have hi' : (1-x) ≠ 0 := sub_ne_zero.mpr h₁.symm
  field_simp [hi,hi',h₀]
  ring

theorem full_initial {z : ℂ} {h : ℕ} (hh : 0 < h) (hz : IsPrimitiveRoot z h) :
    fullSaw z h 0 = ((h:ℂ)-1)/2 := by
  unfold fullSaw
  simp only [pow_zero,one_div]
  let f : ℕ → ℂ := fun a => (1-(z^a)⁻¹)⁻¹
  change (∑ a ∈ Ico 1 h, f a) = _
  have he : (∑ a ∈ Ico 1 h, f a) + (∑ a ∈ Ico 1 h, f a) = (h:ℂ)-1 := by
    nth_rw 2 [←sum_reflect_Ico h f]
    rw [←sum_add_distrib]
    have hs : (∑ a ∈ Ico 1 h, (f a+f (h-a))) = ∑ a ∈ Ico 1 h, (1:ℂ) := by
      apply sum_congr rfl
      intro a ha
      have hv : (z^(h-a))⁻¹ = z^a := inv_eq_of_mul_eq_one_right (by
        rw [←pow_add,Nat.sub_add_cancel (mem_Ico.mp ha).2.le,hz.pow_eq_one])
      dsimp only [f]
      rw [hv]
      exact saw_pair (pow_ne_zero _ (root_nz hh hz)) (root_nontriv hz ha)
    rw [hs,sum_const,Nat.card_Ico,nsmul_eq_mul,mul_one,Nat.cast_sub hh]
    simp
  linear_combination he/2

theorem full_geom {z : ℂ} {h : ℕ} (_hh : 0 < h) (hz : IsPrimitiveRoot z h) (n : ℕ) :
    (∑ a ∈ range h, (z^a)^n) = if h ∣ n then (h:ℂ) else 0 := by
  have he : (∑ a ∈ range h, (z^a)^n) = ∑ a ∈ range h, (z^n)^a := by
    apply sum_congr rfl
    intro a _
    rw [←pow_mul,←pow_mul,mul_comm]
  rw [he]
  by_cases hd : h ∣ n
  · rw [ite_eq_left hd,(hz.pow_eq_one_iff_dvd _).mpr hd]
    simp
  · rw [ite_eq_right hd]
    have hn : z^n ≠ 1 := fun hv => hd ((hz.pow_eq_one_iff_dvd _).mp hv)
    apply mul_right_cancel₀ (sub_ne_zero.mpr hn)
    rw [geom_sum_mul,←pow_mul,mul_comm,pow_mul,hz.pow_eq_one,one_pow,sub_self,zero_mul]

theorem full_geom_nonzero {z : ℂ} {h : ℕ} (hh : 0 < h) (hz : IsPrimitiveRoot z h) (n : ℕ) :
    (∑ a ∈ Ico 1 h, (z^a)^n) = (if h ∣ n then (h:ℂ) else 0) - 1 := by
  have he : range h = insert 0 (Ico 1 h) := by
    ext a
    simp only [mem_range,mem_insert,mem_Ico]
    omega
  have hs := full_geom hh hz n
  rw [he,sum_insert (by simp),pow_zero,one_pow] at hs
  linear_combination hs

theorem saw_inc {x : ℂ} (h0 : x ≠ 0) (h1 : x ≠ 1) (n : ℕ) :
    x^(n+1)/(1-x⁻¹) - x^n/(1-x⁻¹) = x^(n+1) := by
  have hi : (1-x⁻¹) ≠ 0 := sub_ne_zero.mpr (fun he => h1 (inv_eq_one.mp he.symm))
  rw [←sub_div,div_eq_iff hi,pow_succ]
  field_simp

theorem full_step {z : ℂ} {h : ℕ} (hh : 0 < h) (hz : IsPrimitiveRoot z h) (n : ℕ) :
    fullSaw z h (n+1)-fullSaw z h n = (if h ∣ n+1 then (h:ℂ) else 0)-1 := by
  rw [fullSaw,fullSaw,←sum_sub_distrib,←full_geom_nonzero hh hz]
  apply sum_congr rfl
  intro a ha
  exact saw_inc (pow_ne_zero _ (root_nz hh hz)) (root_nontriv hz ha) n

theorem saw_rem_step {h : ℕ} (hh : 0 < h) (n : ℕ) :
    ((n % h:ℕ):ℂ) - (((n+1) % h:ℕ):ℂ) = (if h ∣ n+1 then (h:ℂ) else 0)-1 := by
  have hr : n % h < h := Nat.mod_lt n hh
  have hs : (n+1) % h=(n % h+1) % h := (Nat.mod_add_mod n h 1).symm
  by_cases he : n % h+1=h
  · have hv : (n+1) % h=0 := by rw [hs,he,Nat.mod_self]
    have hd := (Nat.dvd_iff_mod_eq_zero).mpr hv
    have hc := congrArg (fun i : ℕ => (i:ℂ)) he
    simp only [Nat.cast_add,Nat.cast_one] at hc
    rw [ite_eq_left hd,hv,Nat.cast_zero,sub_zero]
    linear_combination hc
  · have hj : n % h+1<h := by omega
    have hv : (n+1) % h=n % h+1 := hs.trans (Nat.mod_eq_of_lt hj)
    have hd : ¬h∣n+1 := by rw [Nat.dvd_iff_mod_eq_zero,hv];omega
    rw [ite_eq_right hd,hv,Nat.cast_add,Nat.cast_one]
    ring

theorem full_formula {z : ℂ} {h : ℕ} (hh : 0 < h) (hz : IsPrimitiveRoot z h) (n : ℕ) :
    ((h:ℂ)-1)/2 - ((n % h : ℕ):ℂ) = fullSaw z h n := by
  induction n with
  | zero => simp only [Nat.zero_mod,Nat.cast_zero,sub_zero];exact (full_initial hh hz).symm
  | succ n ih =>
    have h := (full_step hh hz n).trans (saw_rem_step hh n).symm
    rw [←ih] at h
    linear_combination -h

end
end RamPrefix

namespace RamPrefix
open Finset

noncomputable section

def sawRoot (h : ℕ) : ℂ := e (2*Real.pi/h)

theorem sawRoot_prim {h : ℕ} (hh : 0<h) : IsPrimitiveRoot (sawRoot h) h := by
  convert Complex.isPrimitiveRoot_exp h hh.ne' using 2
  unfold sawRoot e
  push_cast
  ring

theorem sawRoot_pow (h a : ℕ) : (sawRoot h)^a = e (2*Real.pi*a/h) := by
  unfold sawRoot e
  rw [←Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem saw_e_neg (x : ℝ) : e (-x) = (e x)⁻¹ := by
  unfold e
  rw [Complex.ofReal_neg,mul_neg,Complex.exp_neg]

theorem fullSaw_e (h n : ℕ) : fullSaw (sawRoot h) h n =
    ∑ a ∈ Ico 1 h, e (2*Real.pi*a*n/h)/(1-e (-2*Real.pi*a/h)) := by
  unfold fullSaw
  apply sum_congr rfl
  intro a _
  rw [←pow_mul,sawRoot_pow h (a*n),sawRoot_pow h a,←saw_e_neg]
  push_cast
  congr 2 <;> ring

theorem scale_factor_pos {h q : ℕ} (hh : 0<h) (hq : q∣h) : 0 < h/q :=
  Nat.div_pos (Nat.le_of_dvd hh hq) (Nat.pos_of_dvd_of_pos hq hh)

theorem gcd_scaled {h q a : ℕ} (hq : q∣h) (ha : a.Coprime q) :
    (a*(h/q)).gcd h = h/q := by
  calc
    _ = (a*(h/q)).gcd (q*(h/q)) := congrArg (Nat.gcd (a*(h/q))) (Nat.mul_div_cancel' hq).symm
    _ = _ := by rw [Nat.gcd_mul_right,ha.gcd_eq_one,one_mul]

theorem scaled_real_freq {h q a : ℕ} (hh : 0<h) (hq : q∣h) :
    ((a*(h/q):ℕ):ℝ)/(h:ℝ) = (a:ℝ)/(q:ℝ) := by
  have hq0 : (q:ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_dvd_of_pos hq hh).ne'
  have hh0 : (h:ℝ) ≠ 0 := by exact_mod_cast hh.ne'
  have he : (q:ℝ)*((h/q:ℕ):ℝ)=(h:ℝ) := by exact_mod_cast Nat.mul_div_cancel' hq
  rw [Nat.cast_mul,div_eq_div_iff hh0 hq0,mul_assoc,mul_comm ((h/q:ℕ):ℝ),he]

theorem gcd_partition {A : Type*} [AddCommMonoid A] {h : ℕ} (hh : 0<h) (g : ℝ → A) :
    (∑ a ∈ Ico 1 h, g ((a:ℝ)/h)) =
      ∑ q ∈ h.divisors, ∑ a ∈ residues q, g ((a:ℝ)/q) := by
  rw [sum_sigma']
  symm
  refine sum_bij (fun p _ => p.2*(h/p.1)) ?_ ?_ ?_ ?_
  · intro p hp
    obtain ⟨hq,ha⟩ := mem_sigma.mp hp
    obtain ⟨hqa,_⟩ := Nat.mem_divisors.mp hq
    obtain ⟨ha',_⟩ := mem_filter.mp ha
    obtain ⟨hb,hb'⟩ := mem_Ico.mp ha'
    have hd := scale_factor_pos hh hqa
    exact mem_Ico.mpr ⟨Nat.mul_pos hb hd,
      (Nat.mul_lt_mul_of_pos_right hb' hd).trans_le (Nat.mul_div_cancel' hqa).le⟩
  · rintro ⟨q,a⟩ hqa ⟨r,b⟩ hrb he
    obtain ⟨hq,ha⟩ := mem_sigma.mp hqa
    obtain ⟨hr,hb⟩ := mem_sigma.mp hrb
    have hqd := (Nat.mem_divisors.mp hq).1
    have hrd := (Nat.mem_divisors.mp hr).1
    have hca := (mem_filter.mp ha).2
    have hcb := (mem_filter.mp hb).2
    have he' : h/q=h/r := (gcd_scaled hqd hca).symm.trans
      ((congrArg (fun x : ℕ => x.gcd h) he).trans (gcd_scaled hrd hcb))
    have hq' : q=r := Nat.mul_right_cancel (scale_factor_pos hh hqd) (by
      rw [Nat.mul_div_cancel' hqd,he',Nat.mul_div_cancel' hrd])
    subst r
    have ha' : a=b := Nat.mul_right_cancel (scale_factor_pos hh hqd) he
    subst b
    rfl
  · intro a ha
    obtain ⟨ha₀,ha₁⟩ := mem_Ico.mp ha
    let d := a.gcd h
    let q := h/d
    let b := a/d
    have hd : 0<d := Nat.gcd_pos_of_pos_right a hh
    have hda : d∣a := Nat.gcd_dvd_left _ _
    have hdh : d∣h := Nat.gcd_dvd_right _ _
    have heH : q*d=h := Nat.div_mul_cancel hdh
    have heA : b*d=a := Nat.div_mul_cancel hda
    have hq0 : 0<q := Nat.div_pos (Nat.le_of_dvd hh hdh) hd
    have hb0 : 0<b := Nat.div_pos (Nat.le_of_dvd ha₀ hda) hd
    have hbq : b<q := Nat.lt_of_mul_lt_mul_right (by rwa [heH,heA])
    have hbc : b.Coprime q := Nat.coprime_div_gcd_div_gcd hd
    have hqD : q∣h := ⟨d,heH.symm⟩
    have hdq : h/q=d := by
      conv_lhs => rw [←heH]
      exact Nat.mul_div_cancel_left d hq0
    exact ⟨⟨q,b⟩,mem_sigma.mpr ⟨Nat.mem_divisors.mpr ⟨hqD,hh.ne'⟩,
      mem_filter.mpr ⟨mem_Ico.mpr ⟨hb0,hbq⟩,hbc⟩⟩,by change b*(h/q)=a;rw [hdq,heA]⟩
  · intro p hp
    have hq := (Nat.mem_divisors.mp (mem_sigma.mp hp).1).1
    rw [scaled_real_freq hh hq]

theorem saw_eq {h : ℕ} (hh : 0 < h) (n : ℕ) :
    ((h:ℂ)-1)/2 - ((n % h : ℕ):ℂ) = ∑ q ∈ h.divisors, shell q n := by
  rw [full_formula hh (sawRoot_prim hh),fullSaw_e]
  let g : ℝ → ℂ := fun r => e (2*Real.pi*r*n)/(1-e (-2*Real.pi*r))
  have he (a q : ℕ) : e (2*Real.pi*a*n/q)/(1-e (-2*Real.pi*a/q)) = g ((a:ℝ)/q) := by
    dsimp only [g]
    congr 2 <;> ring
  simp_rw [he]
  rw [gcd_partition hh]
  apply sum_congr rfl
  intro q _
  unfold shell
  apply sum_congr rfl
  intro a _
  exact (he a q).symm

end
end RamPrefix

namespace RamPrefix
open Finset
noncomputable section

theorem norm_e (x : ℝ) : ‖e x‖=1 := by
  unfold e
  rw [Complex.norm_exp]
  simp [Complex.mul_re]

theorem e_add (x y : ℝ) : e (x+y) = e x*e y := by
  simp only [e,Complex.ofReal_add,mul_add,Complex.exp_add]

theorem e_star (x : ℝ) : star (e x)=e (-x) := by
  change (starRingEnd ℂ) (Complex.exp (Complex.I*x)) = _
  rw [←Complex.exp_conj,map_mul]
  simp [e]

theorem e_angle_int (t : ℤ) : e (2*Real.pi*(t:ℝ))=1 := by
  unfold e
  push_cast
  rw [show Complex.I*(2*(Real.pi:ℂ)*(t:ℂ)) = (t:ℂ)*(2*(Real.pi:ℂ)*Complex.I) by ring,
    Complex.exp_int_mul_two_pi_mul_I]

theorem freq_shift (q r a b : ℕ) (t : ℤ) :
    ringFreq q a*star (ringFreq r b) = e (2*Real.pi*((a:ℝ)/q-(b:ℝ)/r+(t:ℝ))) := by
  unfold ringFreq
  rw [e_star,←e_add,mul_add]
  rw [e_add (2*Real.pi*((a:ℝ)/q-(b:ℝ)/r)) (2*Real.pi*(t:ℝ)),e_angle_int,mul_one]
  congr 1
  ring

theorem chord_ge {x : ℝ} (hx : |x|≤1/2) : 4*|x| ≤ ‖e (2*Real.pi*x)-1‖ := by
  unfold e
  rw [Complex.norm_exp_I_mul_ofReal_sub_one,Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have ht : |Real.pi*x| ≤ Real.pi/2 := by
    rw [abs_mul,abs_of_pos Real.pi_pos]
    nlinarith only [mul_le_mul_of_nonneg_left hx Real.pi_pos.le]
  have h := Real.mul_abs_le_abs_sin ht
  rw [abs_mul,abs_of_pos Real.pi_pos] at h
  have he : 2/Real.pi*(Real.pi*|x|)=2*|x| := by field_simp
  rw [he] at h
  rw [show 2*Real.pi*x/2=Real.pi*x by ring]
  linarith

theorem geom_short {x : ℝ} (hx : |x|≤1/2) (hx0 : x≠0) (X : ℕ) :
    ‖∑ n ∈ Icc 1 X, (e (2*Real.pi*x))^n‖ ≤ 1/(2*|x|) := by
  let z := e (2*Real.pi*x)
  have hz : ‖z‖=1 := norm_e _
  have hgeom : (∑ n ∈ Icc 1 X, z^n)*(z-1) = z^(X+1)-z := by
    rw [←Ico_add_one_right_eq_Icc,geom_sum_Ico_mul z (by omega),pow_one]
  have hsub : ‖z^(X+1)-z‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_pow,hz,one_pow]
    norm_num
  have hl : 4*|x| ≤ ‖z-1‖ := chord_ge hx
  have h : ‖∑ n ∈ Icc 1 X, z^n‖ * ‖z-1‖ ≤ 2 := by
    rw [←norm_mul,hgeom]
    exact hsub
  change ‖∑ n ∈ Icc 1 X, z^n‖ ≤ _
  rw [le_div_iff₀ (by positivity)]
  have hmul := (mul_le_mul_of_nonneg_left hl (norm_nonneg (∑ n ∈ Icc 1 X, z^n))).trans h
  linarith

def shiftDiff (q a r b : ℕ) (t : ℤ) : ℤ :=
  ((a:ℤ)+t*(q:ℤ))*(r:ℤ)-(b:ℤ)*(q:ℤ)

theorem shiftDiff_cast {q r : ℕ} (hq : 0<q) (hr : 0<r) (a b : ℕ) (t : ℤ) :
    ((shiftDiff q a r b t:ℤ):ℝ) / ((q:ℝ)*(r:ℝ)) =
      (a:ℝ)/q-(b:ℝ)/r+(t:ℝ) := by
  unfold shiftDiff
  push_cast
  field_simp
  ring

theorem freq_frac_ne {q a r b : ℕ} (hq : 0<q) (hr : 0<r) (ha : a.Coprime q) (hb : b.Coprime r)
    (hne : (q,a) ≠ (r,b)) : (a:ℝ)/q ≠ (b:ℝ)/r := by
  intro he
  have ht := (div_eq_div_iff (show (q:ℝ)≠0 by positivity) (show (r:ℝ)≠0 by positivity)).mp he
  have htN : a*r=b*q := by exact_mod_cast ht
  have hqr : q∣r := ha.symm.dvd_of_dvd_mul_left (htN ▸ dvd_mul_left _ _)
  have hrq : r∣q := hb.symm.dvd_of_dvd_mul_left (htN.symm ▸ dvd_mul_left _ _)
  have hEq := Nat.dvd_antisymm hqr hrq
  subst r
  have hA := Nat.mul_right_cancel hq htN
  exact hne (by rw [hA])

theorem proper_frac {q a : ℕ} (ha : a ∈ residues q) :
    0 < (a:ℝ)/q ∧ (a:ℝ)/q < 1 := by
  obtain ⟨h₁,h₂⟩ := mem_Ico.mp (mem_filter.mp ha).1
  have hq : (0:ℝ) < q := by exact_mod_cast (show 0<q by omega)
  constructor
  · exact div_pos (by exact_mod_cast h₁) hq
  · rw [div_lt_one hq]
    exact_mod_cast h₂

theorem shift_nonzero {q a r b : ℕ} (ha : a ∈ residues q) (hb : b ∈ residues r)
    (hne : (q,a) ≠ (r,b)) {t : ℤ} (ht : t ∈ Icc (-1:ℤ) 1) : shiftDiff q a r b t ≠ 0 := by
  have hq : 0<q := by have := (mem_Ico.mp (mem_filter.mp ha).1).2; omega
  have hr : 0<r := by have := (mem_Ico.mp (mem_filter.mp hb).1).2; omega
  intro he
  have hx := shiftDiff_cast hq hr a b t
  rw [he,Int.cast_zero,zero_div] at hx
  obtain ⟨ha₁,ha₂⟩ := proper_frac ha
  obtain ⟨hb₁,hb₂⟩ := proper_frac hb
  obtain ⟨ht₁,ht₂⟩ := mem_Icc.mp ht
  have ht' : t=(-1) ∨ t=0 ∨ t=1 := by omega
  rcases ht' with h|h|h
  · simp only [h,Int.cast_neg,Int.cast_one] at hx
    linarith
  · simp only [h,Int.cast_zero,add_zero] at hx
    exact freq_frac_ne hq hr (mem_filter.mp ha).2 (mem_filter.mp hb).2 hne (by linarith)
  · simp only [h,Int.cast_one] at hx
    linarith

theorem close_shift (x : ℝ) (hx₁ : -1<x) (hx₂ : x<1) :
    ∃ t ∈ Icc (-1:ℤ) 1, |x+(t:ℝ)|≤1/2 := by
  by_cases h₁ : x< -1/2
  · refine ⟨1,by decide,?_⟩
    simp only [Int.cast_one]
    exact abs_le.mpr (by constructor <;> linarith)
  by_cases h₂ : x>1/2
  · refine ⟨-1,by decide,?_⟩
    simp only [Int.cast_neg,Int.cast_one]
    exact abs_le.mpr (by constructor <;> linarith)
  · exact ⟨0,by decide,by simp only [Int.cast_zero,add_zero];exact abs_le.mpr (by constructor <;> linarith)⟩

theorem row_point_le {q a r b : ℕ} (ha : a ∈ residues q) (hb : b ∈ residues r)
    (hne : (q,a) ≠ (r,b)) (X : ℕ) :
    (q:ℝ)/r * ‖∑ n ∈ Icc 1 X, (ringFreq q a*star (ringFreq r b))^n‖ ≤
      (q:ℝ)^2 * ∑ t ∈ Icc (-1:ℤ) 1, ((shiftDiff q a r b t).natAbs:ℝ)⁻¹ := by
  have hq : 0<q := by have := (mem_Ico.mp (mem_filter.mp ha).1).2; omega
  have hr : 0<r := by have := (mem_Ico.mp (mem_filter.mp hb).1).2; omega
  let x : ℝ := (a:ℝ)/q-(b:ℝ)/r
  obtain ⟨ha₁,ha₂⟩ := proper_frac ha
  obtain ⟨hb₁,hb₂⟩ := proper_frac hb
  obtain ⟨t,ht,hx⟩ := close_shift x (by dsimp [x]; linarith) (by dsimp [x]; linarith)
  have hk := shift_nonzero ha hb hne ht
  have he : ((shiftDiff q a r b t:ℤ):ℝ)/((q:ℝ)*(r:ℝ)) = x+t := shiftDiff_cast hq hr a b t
  have hne' : x+(t:ℝ) ≠ 0 := fun h => (div_ne_zero (by exact_mod_cast hk) (by positivity)) (he.trans h)
  have hn := geom_short hx hne' X
  rw [freq_shift q r a b t]
  change (q:ℝ)/r * ‖∑ n ∈ Icc 1 X, (e (2*Real.pi*(x+(t:ℝ))))^n‖ ≤ _
  apply (mul_le_mul_of_nonneg_left hn (by positivity)).trans
  rw [←he,abs_div,abs_of_pos (by positivity : 0 < (q:ℝ)*(r:ℝ)),←Int.cast_abs,Int.abs_eq_natAbs,Int.cast_natCast]
  have hpa : 0<((shiftDiff q a r b t).natAbs:ℝ) := by exact_mod_cast Int.natAbs_pos.mpr hk
  have hrw : (q:ℝ)/r*(1/(2*(((shiftDiff q a r b t).natAbs:ℝ)/((q:ℝ)*r)))) =
      ((q:ℝ)^2)*(((shiftDiff q a r b t).natAbs:ℝ)⁻¹)/2 := by
    field_simp
  rw [hrw]
  refine (div_le_self (by positivity) (by norm_num)).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact single_le_sum (f:=fun t => ((shiftDiff q a r b t).natAbs:ℝ)⁻¹) (fun _ _ => by positivity) ht

end
end RamPrefix

namespace RamPrefix
open Finset
open scoped Classical
noncomputable section

def freqRows (D q a : ℕ) : Finset (Σ _ : ℕ, ℕ) :=
  ((Icc 2 D).sigma residues).filter (fun u => (q,a) ≠ (u.1,u.2))

theorem mem_freqRows {D q a r b : ℕ} (h : (⟨r,b⟩ : Σ _ : ℕ, ℕ) ∈ freqRows D q a) :
    r ∈ Icc 2 D ∧ b ∈ residues r ∧ (q,a) ≠ (r,b) := by
  obtain ⟨h₁,h₂⟩ := mem_filter.mp h
  obtain ⟨h₃,h₄⟩ := mem_sigma.mp h₁
  exact ⟨h₃,h₄,h₂⟩

def rowIndex (q a : ℕ) (t : ℤ) (u : Σ _ : ℕ, ℕ) : ℕ × (ℕ × Bool) :=
  let d := shiftDiff q a u.1 u.2 t
  (u.1/q,(d.natAbs,decide (0≤d)))

theorem signed_abs_inj {d f : ℤ} (hA : d.natAbs=f.natAbs)
    (hS : (decide (0≤d):Bool)=decide (0≤f)) : d=f := by
  rcases Int.natAbs_eq_natAbs_iff.mp hA with he|he
  · exact he
  · by_cases hd : 0≤d <;> by_cases hf : 0≤f <;> simp [hd,hf] at hS <;> omega

theorem rowIndex_inj {D q a : ℕ} (hq : 0<q) (ha : a.Coprime q) (t : ℤ) :
    Set.InjOn (rowIndex q a t) (freqRows D q a) := by
  intro u _ v _ he
  rcases u with ⟨r,b⟩
  rcases v with ⟨s,c⟩
  have hQ : r/q=s/q := congrArg Prod.fst he
  have hAbs : (shiftDiff q a r b t).natAbs=(shiftDiff q a s c t).natAbs :=
    congrArg (fun p : ℕ × (ℕ × Bool) => p.2.1) he
  have hSign : (decide (0≤shiftDiff q a r b t):Bool)=decide (0≤shiftDiff q a s c t) :=
    congrArg (fun p : ℕ × (ℕ × Bool) => p.2.2) he
  have hE := signed_abs_inj hAbs hSign
  have hC : a*r ≡ a*s [MOD q] := by
    rw [←Int.natCast_modEq_iff,Int.modEq_iff_dvd]
    push_cast
    refine ⟨t*(r:ℤ)-b-t*(s:ℤ)+c,?_⟩
    unfold shiftDiff at hE
    linear_combination -hE
  have hM := Nat.ModEq.cancel_left_of_coprime ha.symm.gcd_eq_one hC
  change r % q=s % q at hM
  have hR : r=s := by
    rw [←Nat.mod_add_div r q,←Nat.mod_add_div s q]
    rw [hM,hQ]
  subst s
  unfold shiftDiff at hE
  have hEq : (b:ℤ)*(q:ℤ)=(c:ℤ)*(q:ℤ) := by linarith only [hE]
  have hb := mul_right_cancel₀ (show (q:ℤ) ≠ 0 by exact_mod_cast hq.ne') hEq
  have hc : b=c := by exact_mod_cast hb
  subst c
  rfl

theorem shift_abs_le {D q a r b : ℕ} (hq : q≤D) (hr : r≤D)
    (ha : a<q) (hb : b<r) {t : ℤ} (ht : t ∈ Icc (-1:ℤ) 1) :
    (shiftDiff q a r b t).natAbs ≤ 3*D^2 := by
  have hQ : (q:ℝ)≤D := by exact_mod_cast hq
  have hR : (r:ℝ)≤D := by exact_mod_cast hr
  have hA : (a:ℝ)≤D := by exact_mod_cast ha.le.trans hq
  have hB : (b:ℝ)≤D := by exact_mod_cast hb.le.trans hr
  have hD : 0≤(D:ℝ) := by positivity
  have hT : |(t:ℝ)|≤1 := abs_le.mpr ⟨by exact_mod_cast (mem_Icc.mp ht).1,
    by exact_mod_cast (mem_Icc.mp ht).2⟩
  have hAQ : |(a:ℝ)+(t:ℝ)*(q:ℝ)|≤2*(D:ℝ) := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg (by positivity : 0≤(a:ℝ)),abs_mul,abs_of_nonneg (by positivity : 0≤(q:ℝ))]
    have htq := (mul_le_mul_of_nonneg_right hT (show 0≤(q:ℝ) by positivity)).trans
      (by simpa only [one_mul] using hQ)
    linarith
  have hmul := mul_le_mul hAQ hR (show 0≤(r:ℝ) by positivity) (by positivity)
  have hmul' := mul_le_mul hB hQ (show 0≤(q:ℝ) by positivity) hD
  have hCast : (((shiftDiff q a r b t).natAbs:ℕ):ℝ)=
      |((a:ℝ)+(t:ℝ)*q)*(r:ℝ)-(b:ℝ)*q| := by
    rw [←Int.cast_natCast,←Int.abs_eq_natAbs,Int.cast_abs]
    unfold shiftDiff
    push_cast
    rfl
  have habs : |((a:ℝ)+(t:ℝ)*q)*(r:ℝ)-(b:ℝ)*q| ≤ 3*(D:ℝ)^2 := by
    have hTri : |((a:ℝ)+(t:ℝ)*q)*(r:ℝ)-(b:ℝ)*q| ≤
        |((a:ℝ)+(t:ℝ)*q)*(r:ℝ)| + |(b:ℝ)*q| := by
      simpa only [sub_eq_add_neg,abs_neg] using abs_add_le (((a:ℝ)+(t:ℝ)*q)*(r:ℝ)) (-((b:ℝ)*q))
    refine hTri.trans ?_
    rw [abs_mul,abs_of_nonneg (show 0≤(r:ℝ) by positivity),
      abs_of_nonneg (show 0≤(b:ℝ)*(q:ℝ) by positivity)]
    nlinarith only [hmul,hmul']
  rw [←hCast] at habs
  exact_mod_cast habs

def rowBox (D q : ℕ) : Finset (ℕ × (ℕ × Bool)) :=
  Icc 0 (D/q) ×ˢ (Icc (1:ℕ) (3*D^2) ×ˢ univ)

theorem rowIndex_mem {D q a : ℕ} (hq : q≤D) (ha : a ∈ residues q) {t : ℤ}
    (ht : t ∈ Icc (-1:ℤ) 1) {u : Σ _ : ℕ, ℕ} (hu : u ∈ freqRows D q a) :
    rowIndex q a t u ∈ rowBox D q := by
  rcases u with ⟨r,b⟩
  obtain ⟨hr,hb,hne⟩ := mem_freqRows hu
  have hd := shift_nonzero ha hb hne ht
  have hrD := (mem_Icc.mp hr).2
  have haQ := (mem_Ico.mp (mem_filter.mp ha).1).2
  have hbR := (mem_Ico.mp (mem_filter.mp hb).1).2
  exact mem_product.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le _,Nat.div_le_div_right hrD⟩,
    mem_product.mpr ⟨mem_Icc.mpr ⟨Int.natAbs_pos.mpr hd,shift_abs_le hq hrD haQ hbR ht⟩,mem_univ _⟩⟩

theorem box_value (D q : ℕ) :
    (∑ v ∈ rowBox D q, (v.2.1:ℝ)⁻¹) =
      (((D/q:ℕ):ℝ)+1)*(2*∑ j ∈ Icc (1:ℕ) (3*D^2), (j:ℝ)⁻¹) := by
  simp only [rowBox,sum_product,sum_const,card_univ,Fintype.card_bool,Nat.card_Icc,Nat.sub_zero,
    nsmul_eq_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
  rw [←mul_sum]

theorem shifted_row_sum {D q a : ℕ} (hq : 0<q) (hqD : q≤D) (ha : a ∈ residues q)
    {t : ℤ} (ht : t ∈ Icc (-1:ℤ) 1) :
    (∑ u ∈ freqRows D q a, ((shiftDiff q a u.1 u.2 t).natAbs:ℝ)⁻¹) ≤
      12*((D:ℝ)/q)*(1+Real.log D) := by
  apply (sum_le_sum_of_injOn (rowIndex q a t) (g:=fun v => (v.2.1:ℝ)⁻¹)
    (rowIndex_inj hq (mem_filter.mp ha).2 t)
    (by intro v hv; obtain ⟨u,hu,rfl⟩ := mem_image.mp hv;exact rowIndex_mem hqD ha ht hu)
    (fun _ _ => le_rfl) (fun _ _ _ => by positivity)).trans
  rw [box_value]
  have hD : 0<D := hq.trans_le hqD
  have hqR : 0<(q:ℝ) := by exact_mod_cast hq
  have hqD' : (q:ℝ)≤D := by exact_mod_cast hqD
  have hD' : (D:ℝ) ≠ 0 := by exact_mod_cast hD.ne'
  have hc : ((D/q:ℕ):ℝ) ≤ (D:ℝ)/q := (le_div_iff₀ hqR).mpr
    (by exact_mod_cast Nat.div_mul_le_self D q)
  have hc₁ : 1 ≤ (D:ℝ)/q := (le_div_iff₀ hqR).mpr (by simpa only [one_mul] using hqD')
  have hca : ((D/q:ℕ):ℝ)+1 ≤ 2*((D:ℝ)/q) := by linarith
  have hLog : 0 ≤ Real.log (D:ℝ) := Real.log_nonneg (by exact_mod_cast (show 1≤D by omega))
  have hH : (∑ j ∈ Icc (1:ℕ) (3*D^2), (j:ℝ)⁻¹) ≤ 3*(1+Real.log D) := by
    have h := harmonic_le_one_add_log (3*D^2)
    simp only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast,Nat.cast_mul,
      Nat.cast_ofNat,Nat.cast_pow] at h
    rw [Real.log_mul (by positivity) (pow_ne_zero _ hD'),Real.log_pow] at h
    have h3 := Real.log_le_sub_one_of_pos (by norm_num : 0<(3:ℝ))
    linarith
  have hv := mul_le_mul hca (show
      2*(∑ j ∈ Icc (1:ℕ) (3*D^2), (j:ℝ)⁻¹) ≤ 6*(1+Real.log D) by linarith)
    (by positivity) (by positivity)
  exact hv.trans_eq (by ring)

theorem row_bound : ∃ C : ℝ, 0 < C ∧ ∀ {D q a X : ℕ}, 2 ≤ q → q ≤ D → a ∈ residues q →
    (∑ r ∈ Icc 2 D, ∑ b ∈ residues r,
      if (q,a) = (r,b) then 0 else (q:ℝ)/r *
        ‖∑ n ∈ Icc 1 X, (ringFreq q a*star (ringFreq r b))^n‖) ≤
      C*q*D*(1+Real.log D) := by
  refine ⟨36,by norm_num,?_⟩
  intro D q a X hq hqD ha
  have hq₀ : 0<q := by omega
  rw [sum_sigma']
  let f : (Σ _ : ℕ, ℕ) → ℝ := fun u => (q:ℝ)/u.1 *
    ‖∑ n ∈ Icc 1 X, (ringFreq q a*star (ringFreq u.1 u.2))^n‖
  change (∑ u ∈ (Icc 2 D).sigma residues, if (q,a)=(u.1,u.2) then 0 else f u) ≤ _
  have he : (∑ u ∈ (Icc 2 D).sigma residues, if (q,a)=(u.1,u.2) then 0 else f u) =
      ∑ u ∈ freqRows D q a, f u := by
    rw [freqRows,sum_filter]
    exact sum_congr rfl fun u _ => by by_cases h : (q,a)=(u.1,u.2) <;> simp [h]
  rw [he]
  calc
    _ ≤ ∑ u ∈ freqRows D q a, (q:ℝ)^2 * ∑ t ∈ Icc (-1:ℤ) 1, ((shiftDiff q a u.1 u.2 t).natAbs:ℝ)⁻¹ := by
      apply sum_le_sum
      rintro ⟨r,b⟩ hu
      obtain ⟨_,hb,hne⟩ := mem_freqRows hu
      exact row_point_le ha hb hne X
    _ = (q:ℝ)^2 * ∑ t ∈ Icc (-1:ℤ) 1,
        ∑ u ∈ freqRows D q a, ((shiftDiff q a u.1 u.2 t).natAbs:ℝ)⁻¹ := by
      rw [←mul_sum,sum_comm]
    _ ≤ (q:ℝ)^2 * ∑ _t ∈ Icc (-1:ℤ) 1, 12*((D:ℝ)/q)*(1+Real.log D) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact sum_le_sum (fun _ ht => shifted_row_sum hq₀ hqD ha ht)
    _ = _ := by
      have hc : (Icc (-1:ℤ) 1).card = 3 := by decide
      rw [sum_const,hc,nsmul_eq_mul]
      push_cast
      field_simp
      ring

end
end RamPrefix

namespace RamPrefix
open Finset
noncomputable section

abbrev Index := Σ _ : ℕ, ℕ

def freqs (D : ℕ) : Finset Index := (Icc 2 D).sigma residues

def freq (i : Index) : ℂ := ringFreq i.1 i.2

def amp (c : ℕ → ℝ) (i : Index) : ℂ := (c i.1:ℂ) / (1-e (-2*Real.pi*i.2/i.1))

def squares : ℝ := 2 * (∑' a : ℕ, 1/(a:ℝ)^2)

theorem squares_nonneg : 0 ≤ squares :=
  mul_nonneg (by norm_num) (tsum_nonneg (fun _ => by positivity))

theorem amp_eq (c : ℕ → ℝ) (D n : ℕ) :
    (∑ q ∈ Icc 2 D, (c q:ℂ) * shell q n) =
      ∑ i ∈ freqs D, amp c i * (freq i)^n := by
  rw [freqs,sum_sigma]
  apply sum_congr rfl
  intro q _
  rw [shell,mul_sum]
  apply sum_congr rfl
  intro a _
  simp only [amp,freq,ringFreq]
  rw [←sawRoot_pow q a,←pow_mul,sawRoot_pow q (a*n)]
  push_cast
  rw [←mul_assoc (2*Real.pi)]
  ring

theorem chord_div {q a j : ℕ} (hq : (0:ℝ)<q) (hj : (0:ℝ)<j)
    (h : (j:ℝ)/q ≤ ‖e (-2*Real.pi*a/q) - 1‖) :
    1 / ‖1-e (-2*Real.pi*a/q)‖^2 ≤ (q:ℝ)^2*(1/(j:ℝ)^2) := by
  rw [norm_sub_rev]
  have hp := div_pos hj hq
  calc
    _ ≤ 1 / ((j:ℝ)/q)^2 :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hp.le h 2)
    _ = _ := by field_simp

theorem coeff_bound {q a : ℕ} (ha : a ∈ residues q) :
    1 / ‖1-e (-2*Real.pi*a/q)‖^2 ≤ (q:ℝ)^2 * (1/(a:ℝ)^2 + 1/((q-a:ℕ):ℝ)^2) := by
  obtain ⟨ha₀,haq⟩ := mem_Ico.mp (mem_filter.mp ha).1
  have hq : (0:ℝ)<q := by exact_mod_cast (show 0<q by omega)
  have h₀ : (0:ℝ)<a := by exact_mod_cast ha₀
  have hc : (0:ℝ)<((q-a:ℕ):ℝ) := by exact_mod_cast (show 0<q-a by omega)
  obtain ⟨hp₀,hp₁⟩ := proper_frac ha
  rw [mul_add]
  by_cases h : (a:ℝ)/q ≤ 1/2
  · apply le_add_of_le_of_nonneg (chord_div hq h₀ _) (by positivity)
    have h' : |-((a:ℝ)/q)| ≤ 1/2 := by rw [abs_neg,abs_of_pos hp₀];exact h
    have ht := chord_ge h'
    rw [abs_neg,abs_of_pos hp₀,show 2*Real.pi*(-((a:ℝ)/q)) = -2*Real.pi*a/q by ring] at ht
    linarith
  · apply le_add_of_nonneg_of_le (by positivity) (chord_div hq hc _)
    have h' : |1-(a:ℝ)/q| ≤ 1/2 := by rw [abs_of_pos (by linarith)];linarith
    have ht := chord_ge h'
    have hb : e (2*Real.pi)=1 := by simpa using e_angle_int 1
    rw [abs_of_pos (by linarith : 0 < 1-(a:ℝ)/q),
      show 2*Real.pi*(1-(a:ℝ)/q) = 2*Real.pi + (-2*Real.pi*a/q) by ring,e_add,hb,one_mul] at ht
    rw [Nat.cast_sub haq.le,sub_div,div_self hq.ne']
    linarith

theorem amp_row (c : ℕ → ℝ) (q : ℕ) :
    (∑ a ∈ residues q, ‖amp c ⟨q,a⟩‖^2) ≤ squares * ((c q)^2*q^2) := by
  let g := fun a : ℕ => 1/(a:ℝ)^2
  have hg : Summable g := Real.summable_one_div_nat_pow.mpr (by decide)
  calc
    _ ≤ ∑ a ∈ residues q, (c q)^2*(q:ℝ)^2 * (g a + g (q-a)) := by
      apply sum_le_sum
      intro a ha
      simp only [amp,norm_div,Complex.norm_real,Real.norm_eq_abs,div_pow,sq_abs]
      convert mul_le_mul_of_nonneg_left (coeff_bound ha) (sq_nonneg (c q)) using 1 <;>
        (try dsimp [g]) <;> ring
    _ ≤ ∑ a ∈ Ico 1 q, (c q)^2*(q:ℝ)^2 * (g a + g (q-a)) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by dsimp [g]; positivity)
    _ ≤ _ := by
      rw [←mul_sum,sum_add_distrib,sum_reflect_Ico q g,squares,mul_comm (2*_)]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [two_mul]
      exact add_le_add (hg.sum_le_tsum _ (fun _ _ => by dsimp [g];positivity))
        (hg.sum_le_tsum _ (fun _ _ => by dsimp [g];positivity))

end
end RamPrefix

namespace RamPrefix
open Finset
noncomputable section

def kernel (X : ℕ) (i j : Index) : ℂ :=
  ∑ n ∈ Icc 1 X, (freq i * star (freq j))^n

def weighted (X : ℕ) (i j : Index) : ℝ := (i.1:ℝ) / j.1 * ‖kernel X i j‖

theorem kernel_symm (X : ℕ) (i j : Index) : ‖kernel X i j‖ = ‖kernel X j i‖ := by
  have he : kernel X i j = star (kernel X j i) := by
    simp only [kernel,star_sum,star_pow,star_mul,star_star]
  rw [he,norm_star]

theorem kernel_diag (X : ℕ) (i : Index) : ‖kernel X i i‖ = X := by
  have hf : ‖freq i‖ = 1 := norm_e _
  have h : freq i * star (freq i) = 1 := by
    show freq i * (starRingEnd ℂ) (freq i) = 1
    rw [Complex.mul_conj',hf]
    norm_num
  simp only [kernel,h,one_pow,sum_const,Nat.card_Icc,Nat.add_sub_cancel]
  simp

theorem weighted_row : ∃ C : ℝ, 0 < C ∧ ∀ {D X : ℕ} {i : Index}, i ∈ freqs D →
    (∑ j ∈ freqs D, weighted X i j) ≤ X+C*i.1*D*(1+Real.log D) := by
  obtain ⟨C,hC,h⟩ := row_bound
  refine ⟨C,hC,?_⟩
  rintro D X ⟨q,a⟩ hi
  obtain ⟨hq,ha⟩ := mem_sigma.mp hi
  obtain ⟨hq₁,hq₂⟩ := mem_Icc.mp hq
  have hq₀ : (0:ℝ)<q := by exact_mod_cast (show 0<q from lt_of_lt_of_le (by decide) hq₁)
  have ht := h (X:=X) hq₁ hq₂ ha
  rw [sum_sigma'] at ht
  let i : Index := ⟨q,a⟩
  have hdi : ∑ j ∈ freqs D, (if i=j then (X:ℝ) else 0) = X := by
    rw [sum_ite_eq,ite_eq_left hi]
  apply le_trans _ (add_le_add (le_of_eq hdi) ht)
  unfold freqs
  rw [←sum_add_distrib]
  apply sum_le_sum
  rintro ⟨r,b⟩ _
  dsimp only
  by_cases h' : (q,a) = (r,b)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h'
    rw [ite_eq_left rfl,ite_eq_left rfl,weighted,kernel_diag]
    dsimp only
    rw [div_self hq₀.ne',one_mul,add_zero]
  · have h₁ : i ≠ ⟨r,b⟩ := by
      intro he
      exact h' (congrArg (fun j : Index => (j.1,j.2)) he)
    rw [ite_eq_right h₁,ite_eq_right h',zero_add]
    exact le_rfl

theorem expand (s : Finset Index) (a : Index → ℂ) (X : ℕ) :
    ((∑ n ∈ Icc 1 X, ‖∑ i ∈ s, a i * freq i ^ n‖^2 : ℝ):ℂ)
      = ∑ i ∈ s, ∑ j ∈ s, a i * star (a j) * kernel X i j := by
  have hs (z : ℂ) : ((‖z‖^2:ℝ):ℂ) = z * star z := by
    rw [Complex.ofReal_pow]
    exact (Complex.mul_conj' z).symm
  rw [Complex.ofReal_sum]
  simp_rw [hs,star_sum,sum_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [kernel,mul_sum]
  apply sum_congr rfl
  intro n _
  rw [star_mul,star_pow,mul_pow]
  ring

theorem expand_le (s : Finset Index) (a : Index → ℂ) (X : ℕ) :
    (∑ n ∈ Icc 1 X, ‖∑ i ∈ s, a i * freq i ^ n‖^2) ≤
      ∑ i ∈ s, ∑ j ∈ s, (‖a i‖ * ‖a j‖) * ‖kernel X i j‖ := by
  have he := congrArg norm (expand s a X)
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sum_nonneg
    (fun _ _ => sq_nonneg _))] at he
  rw [he]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro i _
  apply (norm_sum_le _ _).trans
  simp only [norm_mul,norm_star,le_refl]

theorem weighted_pair {X : ℕ} {i j : Index} (hi : (0:ℝ) < i.1) (hj : (0:ℝ) < j.1)
    (x y : ℝ) :
    2 * ((x*y) * ‖kernel X i j‖) ≤ x^2 * weighted X i j + y^2 * weighted X j i := by
  have hh : 2*(x*y) ≤ x^2*((i.1:ℝ)/j.1)+y^2*((j.1:ℝ)/i.1) := by
    field_simp
    nlinarith only [sq_nonneg (x*(i.1:ℝ) - y*(j.1:ℝ))]
  unfold weighted
  rw [kernel_symm X j i]
  exact (by linarith only [mul_le_mul_of_nonneg_right hh (norm_nonneg (kernel X i j))])

theorem weighted_total {D : ℕ} (a : Index → ℂ) (X : ℕ) :
    (∑ n ∈ Icc 1 X, ‖∑ i ∈ freqs D, a i * freq i ^ n‖^2) ≤
      ∑ i ∈ freqs D, ‖a i‖^2 * ∑ j ∈ freqs D, weighted X i j := by
  have hpos (i : Index) (hi : i ∈ freqs D) : (0:ℝ) < i.1 := by
    exact_mod_cast (show 0 < i.1 from lt_of_lt_of_le (by decide)
      (mem_Icc.mp (mem_sigma.mp hi).1).1)
  apply (expand_le _ _ _).trans
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ)<2)
  simp_rw [mul_sum]
  have ht := sum_le_sum (s:=freqs D) (fun i hi => sum_le_sum (s:=freqs D)
    (fun j hj => weighted_pair (X:=X) (hpos i hi) (hpos j hj) ‖a i‖ ‖a j‖))
  apply ht.trans
  simp_rw [sum_add_distrib]
  rw [sum_comm (f:=fun i j => ‖a j‖^2 * weighted X j i)]
  simp_rw [two_mul,sum_add_distrib]
  exact le_rfl

end
end RamPrefix

namespace RamPrefix
open Finset Filter
noncomputable section

def saw (h n : ℕ) : ℝ := ((h:ℝ)-1)/2 - ((n % h:ℕ):ℝ)

def approx (D n : ℕ) : ℝ := ∑ h ∈ Icc 1 D, mass h * saw h n

theorem sum_divisor_swap {R : Type*} [AddCommMonoid R] (D : ℕ) (f : ℕ → ℕ → R) :
    (∑ h ∈ Icc 1 D, ∑ q ∈ h.divisors, f h q) =
      ∑ q ∈ Icc 1 D, ∑ h ∈ Icc 1 D, if q ∣ h then f h q else 0 := by
  rw [sum_comm (s:=Icc 1 D) (f:=fun q h => if q ∣ h then f h q else 0)]
  apply sum_congr rfl
  intro h hh
  obtain ⟨hh₀,hh₁⟩ := mem_Icc.mp hh
  rw [←sum_filter]
  apply sum_congr _ (fun _ _ => rfl)
  ext q
  rw [Nat.mem_divisors,mem_filter,mem_Icc]
  refine ⟨fun hq => ⟨⟨Nat.pos_of_dvd_of_pos hq.1 hh₀,(Nat.le_of_dvd hh₀ hq.1).trans hh₁⟩,hq.1⟩,
    fun hq => ⟨hq.2,by omega⟩⟩

theorem approx_shell (D n : ℕ) :
    (approx D n : ℂ) = ∑ q ∈ Icc 2 D, (trunc D q:ℂ) * shell q n := by
  have hex (h : ℕ) : ((mass h * saw h n:ℝ):ℂ) =
      ∑ q ∈ h.divisors, (mass h:ℂ)*shell q n := by
    by_cases hp : 0<h
    · rw [←mul_sum,←saw_eq hp,saw]
      push_cast
      rfl
    · simp [show h=0 by omega,mass_zero]
  rw [approx,Complex.ofReal_sum]
  simp_rw [hex]
  rw [sum_divisor_swap D (fun h q => (mass h:ℂ)*shell q n)]
  have he : (∑ q ∈ Icc 2 D, (trunc D q:ℂ)*shell q n) =
      ∑ q ∈ Icc 1 D, (trunc D q:ℂ)*shell q n := by
    apply sum_subset (fun q hq => by simp at *;omega)
    intro q hq hq'
    have h : q=1 := by simp at hq hq';omega
    simp [h,shell,residues]
  rw [he]
  apply sum_congr rfl
  intro q _
  rw [trunc,Complex.ofReal_sum,sum_mul]
  apply sum_congr rfl
  intro h _
  by_cases hd : q ∣ h <;> simp [atDiv,hd]

theorem approx_delta {Q D : ℕ} (hQD : Q ≤ D) (n : ℕ) :
    (approx D n:ℂ)-B Q n =
      ∑ i ∈ freqs D, amp (delta D Q) i * (freq i)^n := by
  have he : B Q n = ∑ q ∈ Icc 2 D, if q ≤ Q then (v q:ℂ)*shell q n else 0 := by
    rw [←sum_filter,B]
    apply sum_congr _ (fun _ _ => rfl)
    ext q
    simp
    omega
  rw [approx_shell,he,←amp_eq,←sum_sub_distrib]
  apply sum_congr rfl
  intro q _
  unfold delta
  split <;> simp [sub_mul]

theorem sieve_general :
    ∃ C : ℝ, 0 < C ∧ ∀ {D X : ℕ} (c : ℕ → ℝ), 1 ≤ D →
    (∑ n ∈ Icc 1 X, ‖∑ i ∈ freqs D, amp c i * (freq i)^n‖^2) ≤
      squares * X * (∑ q ∈ Icc 2 D, c q ^ 2 * (q:ℝ)^2) +
      squares * C * D * (1+Real.log D) * (∑ q ∈ Icc 2 D, c q ^ 2 * (q:ℝ)^3) := by
  obtain ⟨C,hC,h⟩ := weighted_row
  refine ⟨C,hC,?_⟩
  intro D X c hD
  have hl := Real.log_nonneg (by exact_mod_cast hD : (1:ℝ)≤D)
  apply (weighted_total (D:=D) _ _).trans
  apply le_trans (sum_le_sum (s:=freqs D) (fun i hi =>
    mul_le_mul_of_nonneg_left (h (X:=X) hi) (sq_nonneg ‖amp c i‖)))
  rw [freqs,sum_sigma,mul_sum,mul_sum,←sum_add_distrib]
  apply sum_le_sum
  intro q _
  simp only
  rw [←sum_mul]
  apply (mul_le_mul_of_nonneg_right (amp_row c q) (by positivity :
    0 ≤ (X:ℝ)+C*q*D*(1+Real.log D))).trans
  exact le_of_eq (by ring)

theorem sieve :
    ∃ C : ℝ, 0 < C ∧ ∀ {Q D X : ℕ}, 1 ≤ D → Q ≤ D →
    (∑ n ∈ Icc 1 X, ‖(approx D n:ℂ)-B Q n‖^2) ≤
      squares * X * (∑ q ∈ Icc 2 D, delta D Q q ^ 2 * (q:ℝ)^2) +
      C * D * (1+Real.log D) * (D:ℝ)^(1/16:ℝ) := by
  obtain ⟨C,hC,h⟩ := sieve_general
  have hs := squares_nonneg
  have hb := budget_pos
  refine ⟨squares*C*budget+1,by positivity,?_⟩
  intro Q D X hD hQD
  simp_rw [approx_delta hQD]
  apply (h _ hD).trans
  have hl := Real.log_nonneg (by exact_mod_cast hD : (1:ℝ)≤D)
  apply add_le_add le_rfl
  apply (mul_le_mul_of_nonneg_left (off_power (D:=D) (Q:=Q))
    (by positivity : 0 ≤ squares*C*D*(1+Real.log D))).trans
  have hp : 0 ≤ (D:ℝ)*(1+Real.log D)*(D:ℝ)^(1/16:ℝ) := by positivity
  linarith only [hp]

end
end RamPrefix
