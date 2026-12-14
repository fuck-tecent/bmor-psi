import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Prime.Defs
import Mathlib.Algebra.Ring.Divisibility.Basic

/-!
For the 2-adic square-class test on the genus-five curve.
All identities are local in a completely arbitrary domain in which b is prime and b^11=2.
-/
namespace Fermat511.C11
variable {R : Type*} [CommRing R] {b z w : R} {r s : ℕ}

/-- Distance to a square of exact order 2r+1. -/
def Gap (b : R) (r : ℕ) (z : R) : Prop :=
  ∃ x u : R, z = x^2 + b^(2*r+1)*u ∧ ¬ b ∣ u

private theorem cancelProduct [IsDomain R] (hb : Prime b) (n : ℕ) {x y u : R}
    (he : x*y = b^(2*n+1)*u) (hd : b^(n+1) ∣ x-y) : b ∣ u := by
  induction n generalizing x y with
  | zero =>
    simp only [mul_zero,zero_add,pow_one] at he hd
    have h : b ∣ x*y := ⟨u,he⟩
    have hxy : b ∣ x ∧ b ∣ y := by
      rcases hb.dvd_or_dvd h with hx|hy
      · exact ⟨hx, (sub_sub_cancel x y) ▸ dvd_sub hx hd⟩
      · exact ⟨(sub_add_cancel x y) ▸ dvd_add hd hy,hy⟩
    obtain ⟨⟨a,rfl⟩,⟨c,rfl⟩⟩ := hxy
    refine ⟨a*c,mul_left_cancel₀ hb.ne_zero ?_⟩
    rw [←he];ring
  | succ n ih =>
    have h : b ∣ x*y := by rw [he,pow_succ];exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
    have hd' : b ∣ x-y := dvd_trans (dvd_pow_self b (Nat.succ_ne_zero _)) hd
    have hxy : b ∣ x ∧ b ∣ y := by
      rcases hb.dvd_or_dvd h with hx|hy
      · exact ⟨hx, (sub_sub_cancel x y) ▸ dvd_sub hx hd'⟩
      · exact ⟨(sub_add_cancel x y) ▸ dvd_add hd' hy,hy⟩
    obtain ⟨⟨a,rfl⟩,⟨c,rfl⟩⟩ := hxy
    apply ih (x:=a) (y:=c)
    · apply mul_left_cancel₀ (pow_ne_zero 2 hb.ne_zero)
      rw [show 2*(n+1)+1 = 2+(2*n+1) by omega,pow_add,mul_assoc (b^2)] at he
      rw [←he];ring
    · obtain ⟨d,hd⟩ := hd
      refine ⟨d,mul_left_cancel₀ hb.ne_zero ?_⟩
      rw [pow_succ' b (n+1),mul_assoc] at hd
      rw [←hd];ring

theorem Gap.no_square [IsDomain R] (h : Gap b r z) (hb : Prime b) (he : b^11=2)
    (hr : r < 11) (x : R) : z ≠ x^2 := by
  obtain ⟨y,u,hu,hn⟩ := h
  intro hx
  apply hn
  apply cancelProduct hb r (x:=x+y) (y:=x-y)
  · rw [hx] at hu
    linear_combination hu
  · rw [show x+y-(x-y)=2*y by ring, ←he]
    exact dvd_mul_of_dvd_left (pow_dvd_pow b hr) _

theorem Gap.shift (h : Gap b r z) (hd : b^(2*r+2) ∣ w-z) : Gap b r w := by
  obtain ⟨x,u,hu,hn⟩ := h
  obtain ⟨a,ha⟩ := hd
  refine ⟨x,u+b*a,?_,fun ht => hn ?_⟩
  · rw [pow_succ b (2*r+1)] at ha
    linear_combination ha+hu
  · simpa only [add_sub_cancel_right] using dvd_sub ht (dvd_mul_right b a)

theorem Gap.unique [IsDomain R] (h : Gap b r z) (h' : Gap b s z) (hb : Prime b) (he : b^11=2)
    (hr : r < 11) (hs : s < 11) : r = s := by
  rcases lt_trichotomy r s with hlt|heq|hgt
  · obtain ⟨x,u,hu,_⟩ := h'
    have hd : b^(2*r+2) ∣ x^2-z := by
      rw [hu,sub_add_cancel_left]
      exact dvd_neg.mpr (dvd_mul_of_dvd_left (pow_dvd_pow b (by omega)) _)
    exact ((h.shift hd).no_square hb he hr x rfl).elim
  · exact heq
  · obtain ⟨x,u,hu,_⟩ := h
    have hd : b^(2*s+2) ∣ x^2-z := by
      rw [hu,sub_add_cancel_left]
      exact dvd_neg.mpr (dvd_mul_of_dvd_left (pow_dvd_pow b (by omega)) _)
    exact ((h'.shift hd).no_square hb he hs x rfl).elim

theorem Gap.mul_square (h : Gap b r z) (hb : Prime b) {x : R} (hx : ¬ b ∣ x) :
    Gap b r (z*x^2) := by
  obtain ⟨w,u,hu,hn⟩ := h
  refine ⟨w*x,u*x^2,by rw [hu]; ring,fun ht => ?_⟩
  rcases hb.dvd_or_dvd ht with hd|hd
  · exact hn hd
  · exact hx (hb.dvd_of_dvd_pow hd)

private theorem unit_tail (hb : Prime b) (x : R) : ¬ b ∣ 1+b*x := by
  intro ht
  have hd : b ∣ 1 := by simpa only [add_sub_cancel_right] using dvd_sub ht (dvd_mul_right b x)
  exact hb.not_isUnit (isUnit_of_dvd_one hd)

/-- The degree-one prime at 5 gives the known rational point. -/
def delta (b : R) := 5*(1+b^2)
/-- A degree-five prime at 5 with square reduction mod 2. -/
def piFive (b : R) := 1+4*b-b^2-2*b^3+b^4+2*b^6+2*b^7-b^8
def epsilon (b : R) := 5*piFive b

theorem gap_delta (hb : Prime b) (he : b^11=2) : Gap b 8 (delta b) := by
  refine ⟨b^6+b+1,1+b*(-b^10+b^6-b^5+b^4-1),?_,unit_tail hb _⟩
  unfold delta
  linear_combination (b^17-b^13+b^12-b^11+b^7+b^6-2*b^2+b-2)*he

theorem gap_epsilon (hb : Prime b) (he : b^11=2) : Gap b 7 (epsilon b) := by
  refine ⟨b^6+b^4+b^2+b+1,1+b*(-3*b^9-2*b^8+4*b^7+b^6-b^5-4*b^3+4*b^2+3*b-1),?_,unit_tail hb _⟩
  unfold epsilon piFive
  linear_combination (3*b^14+2*b^13-4*b^12-b^11+b^10+4*b^8-4*b^7-3*b^6+b^5-b^4+6*b^3+4*b^2-9*b-2)*he

theorem gap_product (hb : Prime b) (he : b^11=2) : Gap b 7 (delta b*epsilon b) := by
  let x := b^6+b+1
  have hx : ¬ b ∣ x := by
    rw [show x=1+b*(b^5+1) by unfold x;ring]
    exact unit_tail hb _
  apply ((gap_epsilon hb he).mul_square hb hx).shift
  have hd : b^17 ∣ delta b-x^2 := by
    refine ⟨1+b*(-b^10+b^6-b^5+b^4-1),?_⟩
    unfold delta x
    linear_combination (b^17-b^13+b^12-b^11+b^7+b^6-2*b^2+b-2)*he
  rw [mul_comm (epsilon b),← sub_mul]
  exact dvd_mul_of_dvd_left ((pow_dvd_pow b (by decide : 2*7+2 ≤ 17)).trans hd) _

end Fermat511.C11

namespace Fermat511.C11
variable {R : Type*} [CommRing R] [IsDomain R] {b z : R} {r : ℕ}

/-- The four proposed global classes, allowing multiplication by a 2-adic unit square. -/
def Four (b z : R) : Prop :=
  ∃ x : R, ¬ b ∣ x ∧ (z=x^2 ∨ z=delta b*x^2 ∨ z=epsilon b*x^2 ∨ z=delta b*epsilon b*x^2)

theorem Four.separate (h : Four b z) (hb : Prime b) (he : b^11=2)
    (hr : r < 11) (hg : Gap b r z) : r=7 ∨ r=8 := by
  obtain ⟨x,hx,hx'|hx'|hx'|hx'⟩ := h
  · exact (hg.no_square hb he hr x hx').elim
  · rw [hx'] at hg
    exact Or.inr (hg.unique ((gap_delta hb he).mul_square hb hx) hb he hr (by decide))
  · rw [hx'] at hg
    exact Or.inl (hg.unique ((gap_epsilon hb he).mul_square hb hx) hb he hr (by decide))
  · rw [hx'] at hg
    exact Or.inl (hg.unique ((gap_product hb he).mul_square hb hx) hb he hr (by decide))

theorem Four.exclude (h : Four b z) (hb : Prime b) (he : b^11=2) :
    ¬ Gap b 6 z ∧ ¬ Gap b 10 z := by
  constructor <;> intro hg <;> have ht := h.separate hb he (by omega) hg <;> omega

end Fermat511.C11
