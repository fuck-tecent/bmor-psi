import Mathlib
open Polynomial
noncomputable section
namespace SesameQuadratic

abbrev Z := Zsqrtd (-5)

lemma domain : IsDomain Z := by
  have : NoZeroDivisors Z := by
    constructor
    intro a b h
    have e : a.norm*b.norm = 0 := by rw [← Zsqrtd.norm_mul, h, Zsqrtd.norm_zero]
    rw [← Zsqrtd.norm_eq_zero_iff (by decide : (-5:ℤ) < 0),
      ← Zsqrtd.norm_eq_zero_iff (by decide : (-5:ℤ) < 0)]
    exact mul_eq_zero.mp e
  exact NoZeroDivisors.to_isDomain _

def inert (p : ℕ) := p.Prime ∧ 2 < p ∧
  ∀ x y : ZMod p, x*x+5*y*y = 0 → x = 0 ∧ y = 0

lemma detects {p : ℕ} (hp : inert p) (x : Z) (h : (p:ℤ) ∣ x.norm) : ((p:ℤ):Z) ∣ x := by
  rw [Zsqrtd.intCast_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Zsqrtd.norm_def] at h
  push_cast at h
  apply hp.2.2
  linear_combination h

lemma inert.prime {p : ℕ} (hp : inert p) : Prime ((p:ℤ):Z) := by
  have h : Prime (p:ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp.1)
  refine ⟨by exact_mod_cast hp.1.ne_zero,?_,?_⟩
  · intro hu
    apply h.not_dvd_one
    have e := isUnit_iff_dvd_one.mp hu
    exact (Zsqrtd.intCast_dvd _ _ |>.mp e).1
  · intro x y hd
    obtain ⟨t,ht⟩ := hd
    have d : (p:ℤ) ∣ x.norm * y.norm := by
      rw [← Zsqrtd.norm_mul,ht,Zsqrtd.norm_mul,Zsqrtd.norm_intCast]
      exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
    exact (h.dvd_or_dvd d).imp (detects hp _) (detects hp _)

lemma inert.coprime {p : ℕ} (hp : inert p) (x : Z) (h : ¬((p:ℤ):Z) ∣ x) :
    IsCoprime ((p:ℤ):Z) x := by
  have c : IsCoprime (p:ℤ) x.norm := by
    rw [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast,hp.1.coprime_iff_not_dvd,← Int.natCast_dvd]
    exact fun e => h (detects hp _ e)
  have hc : IsCoprime ((p:ℤ):Z) (x.norm:Z) := c.map (Int.castRingHom Z)
  rw [Zsqrtd.norm_eq_mul_conj] at hc
  exact hc.of_isCoprime_of_dvd_right (dvd_mul_right _ _)

lemma signs {p : ℕ} (hp : inert p) (b : Z) :
    IsCoprime ((p:ℤ):Z) (b-1) ∨ IsCoprime ((p:ℤ):Z) (b-(-1)) := by
  by_cases h : ((p:ℤ):Z) ∣ b-1
  · right
    apply hp.coprime
    intro e
    have d : ((p:ℤ):Z) ∣ ((2:ℤ):Z) := by
      convert dvd_sub e h using 1
      push_cast; ring
    have dd : p ∣ (2:ℕ) := Int.natCast_dvd_natCast.mp ((Zsqrtd.intCast_dvd_intCast _ _).mp d)
    exact Nat.not_dvd_of_pos_of_lt (by decide) hp.2.1 dd
  · exact Or.inl (hp.coprime _ h)

lemma co {p q : ℕ} (hp : inert p) (hq : inert q) (h : p ≠ q) :
    IsCoprime ((p:ℤ):Z) ((q:ℤ):Z) := by
  have e : IsCoprime (p:ℤ) (q:ℤ) := by
    rw [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast,Int.natAbs_natCast]
    exact (Nat.coprime_primes hp.1 hq.1).mpr h
  exact e.map (Int.castRingHom Z)

set_option maxHeartbeats 700000 in
lemma parameters (b : Z) : ∃ a c p q : Z, a+c = b ∧ IsUnit a ∧ Prime p ∧ Prime q ∧
    IsCoprime p c ∧ IsCoprime q c ∧ IsCoprime p q := by
  have h : inert 11 := by unfold inert; decide +kernel
  have j : inert 13 := by unfold inert; decide +kernel
  have l : inert 17 := by unfold inert; decide +kernel
  rcases signs h b with s|s <;> rcases signs j b with t|t
  · exact ⟨1,b-1,_,_,add_sub_cancel _ _,isUnit_one,h.prime,j.prime,s,t,co h j (by decide)⟩
  · rcases signs l b with z|z
    · exact ⟨1,b-1,_,_,add_sub_cancel _ _,isUnit_one,h.prime,l.prime,s,z,co h l (by decide)⟩
    · exact ⟨-1,b-(-1),_,_,add_sub_cancel _ _,isUnit_one.neg,j.prime,l.prime,t,z,co j l (by decide)⟩
  · rcases signs l b with z|z
    · exact ⟨1,b-1,_,_,add_sub_cancel _ _,isUnit_one,j.prime,l.prime,t,z,co j l (by decide)⟩
    · exact ⟨-1,b-(-1),_,_,add_sub_cancel _ _,isUnit_one.neg,h.prime,l.prime,s,z,co h l (by decide)⟩
  · exact ⟨-1,b-(-1),_,_,add_sub_cancel _ _,isUnit_one.neg,h.prime,j.prime,s,t,co h j (by decide)⟩

end SesameQuadratic
