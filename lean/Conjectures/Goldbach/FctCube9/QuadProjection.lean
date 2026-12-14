import Mathlib.Tactic
import Mathlib.RingTheory.IntegralDomain
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Data.ZMod.Basic

namespace FctCube9.Rational

def E (d X Y : ℚ) : Prop := Y^2 = X^3 + 9*d^2*X - 18*d^3

private theorem sq_extract (a b c : ℤ) (hab : IsCoprime a b)
    (he : a*b = c^2) (hb : 0 < b) : ∃ r : ℤ, a = r^2 := by
  obtain ⟨r,hr⟩ := exists_associated_pow_of_mul_eq_pow
    (hab.isUnit_of_dvd' (gcd_dvd_left a b) (gcd_dvd_right a b)) he
  refine ⟨r,?_⟩
  rcases Int.associated_iff.mp hr with h|h
  · exact h.symm
  · have ha : 0 ≤ a := nonneg_of_mul_nonneg_left (he.symm ▸ sq_nonneg c) hb
    nlinarith [sq_nonneg r]

private theorem cop_two (u v : ℤ) (hp : u % 2 ≠ v % 2) :
    IsCoprime (2 : ℤ) (u^2 + v^2) ∧ IsCoprime (2 : ℤ) (u^2 + 9*v^2) := by
  rw [Int.prime_two.coprime_iff_not_dvd, Int.prime_two.coprime_iff_not_dvd]
  have hz : ∀ x y : ZMod 2, x ≠ y → x^2+y^2 ≠ 0 ∧ x^2+9*y^2 ≠ 0 := by decide
  have hne : (u : ZMod 2) ≠ v := by
    intro he
    have he' := congrArg (fun x : ZMod 2 => (x.val : ℤ)) he
    simp only [ZMod.val_intCast] at he'
    omega
  obtain ⟨ha,hb⟩ := hz _ _ hne
  constructor
  · rintro ⟨t,ht⟩
    apply ha
    have h := congrArg (fun x : ℤ => (x : ZMod 2)) ht
    push_cast at h
    rw [h,show (2 : ZMod 2) = 0 by decide, zero_mul]
  · rintro ⟨t,ht⟩
    apply hb
    have h := congrArg (fun x : ℤ => (x : ZMod 2)) ht
    push_cast at h
    rw [h,show (2 : ZMod 2) = 0 by decide, zero_mul]

private theorem cop_three (u v : ℤ) (hu : ¬ (3 : ℤ) ∣ u) :
    IsCoprime (3 : ℤ) (u^2 + v^2) := by
  rw [Int.prime_three.coprime_iff_not_dvd]
  rintro ⟨t,ht⟩
  have hz : ∀ x y : ZMod 3, x^2+y^2=0 → x=0 := by decide
  have h := congrArg (fun x : ℤ => (x : ZMod 3)) ht
  push_cast at h
  rw [show (3 : ZMod 3) = 0 by decide,zero_mul] at h
  have h' := hz _ _ h
  rw [← ZMod.val_eq_zero] at h'
  have hv : ((u : ZMod 3).val : ℤ) = u % 3 := by rw [ZMod.val_intCast]; omega
  apply hu
  exact Int.dvd_of_emod_eq_zero (by omega)

theorem q3_extract {h u v t : ℤ} (hh : h = 1 ∨ h = 2)
    (hc : IsCoprime u v) (hp : u % 2 ≠ v % 2) (hu : ¬ (3 : ℤ) ∣ u)
    (he : 2*t^2 = 3*h*v*(u^2+v^2)) : ∃ q : ℤ, h*v = 6*q^2 := by
  have h2 := (cop_two u v hp).1
  have h3 := cop_three u v hu
  have h6 : IsCoprime (6:ℤ) (u^2+v^2) := by
    convert h2.mul_left h3 using 1; norm_num
  have hv : IsCoprime v (u^2+v^2) := by
    simpa [pow_two] using (hc.symm.pow_right (n:=2)).add_mul_left_right v
  have hh' : IsCoprime h (u^2+v^2) := by
    rcases hh with rfl|rfl
    · exact isCoprime_one_left
    · exact h2
  have hep : (6*h*v)*(u^2+v^2) = (2*t)^2 := by linear_combination -2*he
  have un : u ≠ 0 := by intro hz; apply hu; rw [hz]; exact dvd_zero _
  obtain ⟨r,hr⟩ := sq_extract _ _ _ ((h6.mul_left hh').mul_left hv)
    hep (by positivity)
  have h2r : (2 : ℤ) ∣ r := Int.prime_two.dvd_of_dvd_pow (n:=2)
    (by rw [← hr]; exact ⟨3*h*v, by ring⟩)
  have h3r : (3 : ℤ) ∣ r := Int.prime_three.dvd_of_dvd_pow (n:=2)
    (by rw [← hr]; exact ⟨2*h*v, by ring⟩)
  have h6r : (6 : ℤ) ∣ r := by omega
  obtain ⟨q,rfl⟩ := h6r
  exact ⟨q,by nlinarith [hr]⟩

theorem q1_extract {h u v s : ℤ} (hh : h = 1 ∨ h = 2)
    (hc : IsCoprime u v) (hp : u % 2 ≠ v % 2) (hu : ¬ (3 : ℤ) ∣ u)
    (he : 2*s^2 = h*u*(u^2+9*v^2)) : ∃ q : ℤ, h*u = 2*q^2 := by
  have h2 := (cop_two u v hp).2
  have h3 := (Int.prime_three.coprime_iff_not_dvd.mpr hu).symm
  have hu' : IsCoprime u (u^2+9*v^2) := by
    have hh' := ((h3.mul_right hc).pow_right (n:=2)).add_mul_left_right u
    convert hh' using 1; ring
  have hh' : IsCoprime h (u^2+9*v^2) := by
    rcases hh with rfl|rfl
    · exact isCoprime_one_left
    · exact h2
  have hep : (2*h*u)*(u^2+9*v^2) = (2*s)^2 := by linear_combination -2*he
  have un : u ≠ 0 := by intro hz; apply hu; rw [hz]; exact dvd_zero _
  obtain ⟨r,hr⟩ := sq_extract _ _ _ ((h2.mul_left hh').mul_left hu')
    hep (by positivity)
  have h2r : (2 : ℤ) ∣ r := Int.prime_two.dvd_of_dvd_pow (n:=2)
    (by rw [← hr]; exact ⟨h*u, by ring⟩)
  obtain ⟨q,rfl⟩ := h2r
  exact ⟨q,by nlinarith [hr]⟩

private theorem e_rat {d X Y q : ℤ} (hq : q ≠ 0)
    (e : Y^2 = X^3 + 9*d^2*X*q^4 - 18*d^3*q^6) :
    E d ((X:ℚ)/q^2) ((Y:ℚ)/q^3) := by
  have h : (Y:ℚ)^2 = (X:ℚ)^3 + 9*(d:ℚ)^2*X*q^4 - 18*(d:ℚ)^3*q^6 := by
    exact_mod_cast e
  have hq' : (q:ℚ) ≠ 0 := by exact_mod_cast hq
  unfold E
  field_simp
  linear_combination h

theorem q3_project {h u v s t σ : ℤ} (hh : h = 1 ∨ h = 2)
    (hσ : σ = 1 ∨ σ = -1) (ht : t ≠ 0)
    (hc : IsCoprime u v) (hp : u % 2 ≠ v % 2) (hu : ¬ (3 : ℤ) ∣ u)
    (es : s^2+3*σ*t^2 = h*(u^3+9*u*v^2))
    (et : 2*t^2 = 3*h*v*(u^2+v^2)) :
    ∃ X Y : ℚ, E ((-3*σ : ℤ) : ℚ) X Y := by
  obtain ⟨q,eq⟩ := q3_extract hh hc hp hu et
  have hq : q ≠ 0 := by
    intro e
    rw [e] at eq
    have e' : h*v=0 := by simpa using eq
    rw [mul_assoc (3:ℤ) h v,e'] at et
    nlinarith [sq_pos_of_ne_zero ht]
  have es' : (h*s)^2+3*σ*(h*t)^2 = (h*u)^3+9*(h*u)*(h*v)^2 := by
    linear_combination h^2 * es
  have et' : 2*(h*t)^2 = 3*(h*v)*((h*u)^2+(h*v)^2) := by
    linear_combination h^2 * et
  rw [eq] at es' et'
  refine ⟨_,_,e_rat (q:=q) (X:=h*u-9*σ*q^2) (Y:=h*s) hq ?_⟩
  apply mul_left_cancel₀ (show (2:ℤ) ≠ 0 by decide)
  rcases hσ with rfl|rfl
  · linear_combination 2*es' - 3*et'
  · linear_combination 2*es' + 3*et'

theorem q1_project {h u v s t : ℤ} (hh : h = 1 ∨ h = 2)
    (hc : IsCoprime u v) (hp : u % 2 ≠ v % 2) (hu : ¬ (3 : ℤ) ∣ u)
    (es : s^2+3*t^2 = h*(2*u^3+18*u*v^2+9*u^2*v+9*v^3))
    (et : 2*t^2 = h*(u^3+9*u*v^2+6*u^2*v+6*v^3)) :
    ∃ q : ℤ, q ≠ 0 ∧ h*u=2*q^2 ∧
      E 1 (((3*h*v+3*q^2:ℤ):ℚ)/q^2) (((3*h*t:ℤ):ℚ)/q^3) := by
  have he : 2*s^2 = h*u*(u^2+9*v^2) := by linear_combination 2*es - 3*et
  obtain ⟨q,eq⟩ := q1_extract hh hc hp hu he
  have hq : q ≠ 0 := by
    intro e
    rw [e] at eq
    have hz : h*u=0 := by simpa using eq
    rcases mul_eq_zero.mp hz with a|b
    · omega
    · exact hu (by rw [b]; exact dvd_zero _)
  have et' : 2*(h*t)^2 = (h*u)^3+9*(h*u)*(h*v)^2+6*(h*u)^2*(h*v)+6*(h*v)^3 := by
    linear_combination h^2 * et
  rw [eq] at et'
  refine ⟨q,hq,eq,?_⟩
  rw [← Int.cast_one (R:=ℚ)]
  apply e_rat hq
  apply mul_left_cancel₀ (show (2:ℤ) ≠ 0 by decide)
  linear_combination 9*et'

theorem q1_unique (he : ∀ X Y : ℚ, E 1 X Y → X=3)
    {h u v s t : ℤ} (hh : h = 1 ∨ h = 2)
    (hc : IsCoprime u v) (hp : u % 2 ≠ v % 2) (hu : ¬ (3 : ℤ) ∣ u)
    (es : s^2+3*t^2 = h*(2*u^3+18*u*v^2+9*u^2*v+9*v^3))
    (et : 2*t^2 = h*(u^3+9*u*v^2+6*u^2*v+6*v^3)) :
    v=0 ∧ s^2=t^2 := by
  obtain ⟨q,hq,_,hE⟩ := q1_project hh hc hp hu es et
  have hq' : (q:ℚ) ≠ 0 := by exact_mod_cast hq
  have em := (div_eq_iff (pow_ne_zero 2 hq')).mp (he _ _ hE)
  have e : 3*h*v+3*q^2 = 3*q^2 := by exact_mod_cast em
  have hv : v=0 := by rcases hh with rfl|rfl <;> nlinarith [e]
  refine ⟨hv,?_⟩
  rw [hv] at es et
  linear_combination es - 2*et





end FctCube9.Rational
