import Conjectures.Erdos.Oai14Nagell.Gaussian.Base
import Conjectures.Erdos.Oai14Nagell.Cubes.Split
import Conjectures.Erdos.Oai14Nagell.Cubes.Thue
import Conjectures.Erdos.Oai14Nagell.Gaussian.Base
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Algebra.BigOperators.Intervals

namespace NagellCubes

open OAI.NumberTheory.Beal QuadraticAlgebra

theorem prime_mod_six {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    ∃ k : ℕ, p=6*k+1 ∨ p=6*k+5 := by
  have odd := hp.odd_of_ne_two (by omega)
  obtain ⟨t,ht⟩ := odd
  have q : ¬ 3 ∣ p := by
    intro d
    rcases (Nat.dvd_prime hp).mp d with h|h <;> omega
  exact ⟨p/6,by omega⟩

theorem units_six {u : Eisenstein} (hu : IsUnit u) : u^6=1 := by
  rw [show 6 = 3*2 by rfl,pow_mul]
  rcases Eisenstein.unit_cube hu with h|h <;> rw [h] <;> ring

theorem unit_fix {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (u : Eisenstein) (hu : IsUnit u) :
    (u^p)^p=u := by
  have md : ∃ t : ℕ, p*p=6*t+1 := by
    obtain ⟨k,h|h⟩ := prime_mod_six hp hp5
    · exact ⟨6*k^2+2*k,by rw [h];ring⟩
    · exact ⟨6*k^2+10*k+4,by rw [h];ring⟩
  obtain ⟨t,ht⟩ := md
  rw [←pow_mul,ht,pow_succ,pow_mul,units_six hu,one_pow,one_mul]

theorem coeff_unit {z : Eisenstein} {p : ℕ} (hi : (z^p).im = -1) :
    z.im = 1 ∨ z.im = -1 := by
  have d : (z.im:Eisenstein) ∣ z - (z.re:Eisenstein) := ⟨ω,by ext <;> simp⟩
  obtain ⟨t,ht⟩ := d.trans (sub_dvd_pow_sub_pow z (z.re:Eisenstein) p)
  have h := congrArg (fun a : Eisenstein => a.im) ht
  change (z^p-(z.re:Eisenstein)^p).im = ((z.im:Eisenstein)*t).im at h
  rw [im_sub,hi,← Int.cast_pow,im_intCast,im_mul,re_intCast,im_intCast] at h
  simp at h
  have dv : z.im ∣ 1 := ⟨-t.im,by linear_combination -h⟩
  have he := Int.isUnit_iff_natAbs_eq.mp (isUnit_iff_dvd_one.mpr dv)
  omega

def Tiny (B : Eisenstein) : Prop :=
  B=ω ∨ B= -ω ∨ B=ω^2 ∨ B= -(ω^2)

theorem near_unit {z : Eisenstein} (hi : z.im=1 ∨ z.im= -1) :
    ∃ B : Eisenstein, ∃ t : ℤ, Tiny B ∧ Even t ∧ z = (t:Eisenstein)+B := by
  obtain ⟨a,b⟩ := z
  change b=1 ∨ b= -1 at hi
  rcases Int.even_or_odd a with even|odd
  · rcases hi with rfl|rfl
    · exact ⟨ω,a,.inl rfl,even,by ext <;> simp⟩
    · exact ⟨-ω,a,.inr (.inl rfl),even,by ext <;> simp⟩
  · obtain ⟨k,hk⟩ := odd
    rcases hi with rfl|rfl
    · refine ⟨-(ω^2),a-1,.inr (.inr (.inr rfl)),⟨k,by omega⟩,?_⟩
      rw [Eisenstein.omega_sq]
      ext <;> simp
    · refine ⟨ω^2,a+1,.inr (.inr (.inl rfl)),⟨k+1,by omega⟩,?_⟩
      rw [Eisenstein.omega_sq]
      ext <;> simp

private def imMap : Eisenstein →+ ℤ where
  toFun z := z.im
  map_zero' := rfl
  map_add' _ _ := rfl

theorem sum_im (s : Finset ℕ) (f : ℕ → Eisenstein) :
    (∑ j ∈ s,f j).im = ∑ j ∈ s,(f j).im := map_sum imMap f s

theorem expand_im (B : Eisenstein) (t : ℤ) (p : ℕ) :
    (((t:Eisenstein)+B)^p).im = (B^p).im +
      ∑ j ∈ Finset.Icc 1 p,(p.choose j:ℤ)*t^j*(B^(p-j)).im := by
  rw [add_pow,sum_im,Finset.sum_range_eq_add_Ico _ (Nat.succ_pos p)]
  simp only [pow_zero,one_mul,tsub_zero,Nat.choose_zero_right,Nat.cast_one,mul_one]
  have cut : Finset.Ico 1 (p+1) = Finset.Icc 1 p := by
    ext j
    simp only [Finset.mem_Ico,Finset.mem_Icc]
    omega
  rw [cut]
  refine congrArg (_ + ·) (Finset.sum_congr rfl ?_)
  intro j _
  rw [show (t:Eisenstein)^j*B^(p-j)*(p.choose j:Eisenstein) =
      (((p.choose j:ℤ)*t^j:ℤ):Eisenstein)*B^(p-j) by push_cast; ring]
  rw [im_mul,re_intCast,im_intCast]
  simp

theorem tiny_coeff {B : Eisenstein} (hb : Tiny B) {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    ((B^p).im=1 ∨ (B^p).im= -1) ∧
      (Odd (B^(p-1)).im ∨ ((B^(p-1)).im=0 ∧ Odd (B^(p-2)).im)) := by
  have six : B^6=1 := by rcases hb with rfl|rfl|rfl|rfl <;> decide
  have red (k j : ℕ) : B^(6*k+j)=B^j := by rw [pow_add,pow_mul,six,one_pow,one_mul]
  obtain ⟨k,h|h⟩ := prime_mod_six hp hp5
  · rw [show p-1=6*k+0 by omega,show p-2=6*(k-1)+5 by omega,h,red,red,red]
    rcases hb with rfl|rfl|rfl|rfl <;> decide
  · rw [show p-1=6*k+4 by omega,show p-2=6*k+3 by omega,h,red,red,red]
    rcases hb with rfl|rfl|rfl|rfl <;> decide

theorem no_shift {B : Eisenstein} {t : ℤ} {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hb : Tiny B) (ht : Even t) (hn : t ≠ 0)
    (hi : (((t:Eisenstein)+B)^p).im = -1) : False := by
  let c := fun j : ℕ => (B^(p-j)).im
  let f := fun j : ℕ => (p.choose j:ℤ)*t^j*c j
  obtain ⟨sign,lead⟩ := tiny_coeff hb hp hp5
  have dv : (p:ℤ) ∣ ∑ j ∈ Finset.Icc 1 p,f j := by
    refine Finset.dvd_sum (fun j hj => ?_)
    obtain ⟨hj1,hjp⟩ := Finset.mem_Icc.mp hj
    rcases eq_or_lt_of_le hjp with h|h
    · subst j
      simp [f,c]
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (Int.natCast_dvd_natCast.mpr (hp.dvd_choose_self (by omega) h)) _) _
  have he : (B^p).im + (∑ j ∈ Finset.Icc 1 p,f j) = -1 :=
    (expand_im B t p).symm.trans hi
  have zero : (∑ j ∈ Finset.Icc 1 p,f j) = 0 := by
    rcases sign with h|h
    · have d : (p:ℤ) ∣ 2 := by
        have e : (∑ j ∈ Finset.Icc 1 p,f j) = -2 := by omega
        rw [e] at dv
        exact (dvd_neg.mp dv)
      have := Int.le_of_dvd (by decide : (0:ℤ)<2) d
      omega
    · omega
  rcases lead with first1|⟨z,second2⟩
  · exact NagellBinom.first (hp.odd_of_ne_two (by omega)) ht hn c first1 zero
  · have cut : Finset.Icc 1 p = insert 1 (Finset.Icc 2 p) := by
      ext j
      simp only [Finset.mem_Icc,Finset.mem_insert]
      omega
    rw [cut,Finset.sum_insert (by simp),show f 1=0 by simp [f,c,z],zero_add] at zero
    exact NagellBinom.second (by omega : 2 ≤ p) ht hn c second2 zero

theorem no_large_prime {x y p : ℕ} (hy : 1 < y) (hp : p.Prime) (hp5 : 5 ≤ p)
    (he : x^2+x+1=y^p) : False := by
  obtain ⟨u,z,hu,hz,hn⟩ := split_power (show 2 ≤ p by omega) he
  let v := u^p*z
  have ev : v^p = (⟨(x:ℤ),-1⟩ : Eisenstein) := by
    dsimp [v]
    rw [mul_pow,unit_fix hp hp5 u hu]
    exact hz.symm
  have vn : v.norm=(y:ℤ) := by
    dsimp [v]
    rw [map_mul,map_pow,Eisenstein.isUnit_iff.mp hu,one_pow,one_mul,hn]
  have hi : (v^p).im = -1 := by rw [ev]
  obtain ⟨B,t,hb,ht,e⟩ := near_unit (coeff_unit hi)
  have hne : t ≠ 0 := by
    intro et
    rw [et,Int.cast_zero,zero_add] at e
    have bn : B.norm = 1 := by rcases hb with rfl|rfl|rfl|rfl <;> decide
    rw [e,bn] at vn
    omega
  rw [e] at hi
  exact no_shift hp hp5 hb ht hne hi

theorem three (thue : ∀ a b : ℤ, a^3-3*a*b^2-b^3=1 →
    a^2+a*b+b^2=1 ∨ a^2+a*b+b^2=7) (x y p : ℕ)
    (hx : 1 < x) (hy : 1 < y) (hp : p.Prime) (h3 : 3 ≤ p)
    (he : (∑ i ∈ Finset.range 3,x^i)=y^p) : (x,y,p)=(18,7,3) := by
  have e : x^2+x+1=y^p := by
    rw [←he]
    simp only [Finset.sum_range_succ,Finset.sum_range_zero]
    ring
  by_cases h : p=3
  · subst p
    obtain ⟨a,b⟩ := solve_cube thue x y hx hy e
    rw [a,b]
  have h5 : 5 ≤ p := by
    by_contra! bad
    have h4 : p=4 := by omega
    rw [h4] at hp
    exact (by decide : ¬Nat.Prime 4) hp
  exact (no_large_prime hy hp h5 e).elim

theorem three_final (x y p : ℕ)
    (hx : 1 < x) (hy : 1 < y) (hp : p.Prime) (h3 : 3 ≤ p)
    (he : (∑ i ∈ Finset.range 3,x^i)=y^p) : (x,y,p)=(18,7,3) :=
  three solve_thue x y p hx hy hp h3 he

end NagellCubes
