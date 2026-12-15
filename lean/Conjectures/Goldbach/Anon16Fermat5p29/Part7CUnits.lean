import Conjectures.Goldbach.Anon16Fermat5p29.Part7CProof
import Conjectures.Goldbach.Anon16Fermat5p29.Part7CTable00
import Conjectures.Goldbach.Anon16Fermat5p29.Part7CTable01
import Conjectures.Goldbach.Anon16Fermat5p29.Part7CTable02
import Conjectures.Goldbach.Anon16Fermat5p29.Part7CTable03
import Conjectures.Goldbach.Anon16Fermat5p29.Part7CTable04
import Conjectures.Goldbach.Anon16Fermat5p29.Part7CTable05
import Conjectures.Goldbach.Anon16Fermat5p29.Part7CTable06
import Conjectures.Goldbach.Anon16Fermat5p29.Part7CTable07
import Conjectures.Goldbach.Anon16Fermat5p29.Part7CTable08
import Conjectures.Goldbach.Anon16Fermat5p29.Part7CTable09
import Conjectures.Goldbach.Anon16Fermat5p29.Part7CTable10
import Conjectures.Goldbach.Anon16Fermat5p29.Part7CTable11
import Conjectures.Goldbach.Anon16Fermat5p29.Part7CTable12
import Conjectures.Goldbach.Anon16Fermat5p29.Part7CTable13
import Conjectures.Goldbach.Anon16Fermat5p29.Part7CTable14
import Conjectures.Goldbach.Anon16Fermat5p29.Part7CTable15
import Conjectures.Goldbach.Anon16Fermat5p29.Part7CTable16
import Conjectures.Goldbach.Anon16Fermat5p29.Part7CTable17
import Conjectures.Goldbach.Anon16Fermat5p29.Part7CTable18
import Conjectures.Goldbach.Anon16Fermat5p29.Part7CTable19
import Conjectures.Goldbach.Anon16Fermat5p29.Part7CTable20
import Conjectures.Goldbach.Anon16Fermat5p29.Part7CTable21
import Conjectures.Goldbach.Anon16Fermat5p29.Part7CTable22
import Conjectures.Goldbach.Anon16Fermat5p29.Part7CTable23
import Conjectures.Goldbach.Anon16Fermat5p29.Part7CTable24
import Conjectures.Goldbach.Anon16Fermat5p29.Part7CTable25
import Conjectures.Goldbach.Anon16Fermat5p29.Part7CTable26
import Conjectures.Goldbach.Anon16Fermat5p29.Part7CTable27
import Conjectures.Goldbach.Anon16Fermat5p29.Part7CTable28
import Conjectures.Goldbach.Anon16Fermat5p29.Part7CTable29
import Conjectures.Goldbach.Anon16Fermat5p29.Part7CTable30
import Conjectures.Goldbach.Anon16Fermat5p29.Part7CTable31
import Conjectures.Goldbach.Anon16Fermat5p29.Part7CTable32
import Conjectures.Goldbach.Anon16Fermat5p29.Part7CTable33
import Conjectures.Goldbach.Anon16Fermat5p29.Part7CTable34
import Conjectures.Goldbach.Anon16Fermat5p29.Part7CTable35
import Conjectures.Goldbach.Anon16Fermat5p29.Part7CTable36
import Conjectures.Goldbach.Anon16Fermat5p29.Part7CTable37
import Conjectures.Goldbach.Anon16Fermat5p29.Part7CTable38
import Conjectures.Goldbach.Anon16Fermat5p29.Part7CTable39
import Conjectures.Goldbach.Anon16Fermat5p29.Part1Parity

/- Adapted from bangbangcow’s Anon16Fermat5p11 Parts 002 and 025. -/
/- Adapted from Part002. -/
/-!
For the 2-adic square-class test on the genus-fourteen curve.
All identities are local in a completely arbitrary domain in which b is prime and b^29=2.
-/
namespace Fermat529.C29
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

theorem Gap.no_square [IsDomain R] (h : Gap b r z) (hb : Prime b) (he : b^29=2)
    (hr : r < 29) (x : R) : z ≠ x^2 := by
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

theorem Gap.unique [IsDomain R] (h : Gap b r z) (h' : Gap b s z) (hb : Prime b) (he : b^29=2)
    (hr : r < 29) (hs : s < 29) : r = s := by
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

end Fermat529.C29

section
namespace Fermat529.C29
variable {R : Type*} [CommRing R] {b z w : R} {r s : ℕ}

theorem Gap.mul_of_lt (g : Gap b r z) (h : Gap b s w) (hb : Prime b)
    (hw : ¬ b ∣ w) (hr : r < s) : Gap b r (z*w) := by
  obtain ⟨x,u,hu,_⟩ := h
  have hx : ¬ b ∣ x := by
    intro hd
    apply hw
    rw [hu,sq]
    exact dvd_add (dvd_mul_of_dvd_left hd _)
      (dvd_mul_of_dvd_left (dvd_pow_self b (Nat.succ_ne_zero _)) _)
  apply (g.mul_square hb hx).shift
  rw [hu,mul_add,add_sub_cancel_left]
  exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (pow_dvd_pow b (by omega)) _) _

end Fermat529.C29

end

/- The binary family argument adapts bangbangcow’s Anon16Fermat5p11 Part025.
   All inverse and gap certificates are polynomial identities modulo b^29 - 2. -/
section
namespace Fermat529.UnitCert
open Fermat529.C29

variable {R : Type*} [CommRing R] {b : R} {r : ℕ}
variable {I : Type*} [Fintype I]

theorem unit_not_dvd (hb : Prime b) (u : Rˣ) : ¬ b ∣ (u:R) :=
  fun hd => hb.not_isUnit (isUnit_of_dvd_unit hd u.isUnit)

def Family (b : R) (r m : ℕ) (I : Type*) [Fintype I] : Prop :=
  Fintype.card I = 2 ^ m ∧ ∃ f : I → Rˣ, (∃ i, f i = 1) ∧
    ∀ i j, i ≠ j → ∃ n, r ≤ n ∧ (n ≤ 11 ∨ n = 13 ∨ n = 14 ∨ n = 16) ∧ Gap b n ((f i:R)*(f j:R))

theorem family_empty (b : R) : Family b 17 0 Unit := by
  exact ⟨by simp,fun _ => 1,⟨(),rfl⟩,fun i j h => False.elim (h (Subsingleton.elim i j))⟩

theorem family_add {s m : ℕ} (hb : Prime b) (hr : r ≤ 11 ∨ r = 13 ∨ r = 14 ∨ r = 16) (hlt : r < s)
    (h : ∃ u : Rˣ, Gap b r (u:R)) (hf : Family b s m I) : Family b r (m+1) (Bool × I) := by
  obtain ⟨u,hu⟩ := h
  obtain ⟨hc,f,⟨i0,h0⟩,hs⟩ := hf
  have hh (i j : I) : Gap b r ((u:R)*((f i:R)*(f j:R))) := by
    by_cases he : i = j
    · rw [he,←sq]
      exact hu.mul_square hb (unit_not_dvd hb (f j))
    obtain ⟨n,hn,_,g⟩ := hs i j he
    exact hu.mul_of_lt g hb (unit_not_dvd hb (f i*f j)) (by omega)
  refine ⟨?_,fun p => if p.1 then u * f p.2 else f p.2,⟨(false,i0),h0⟩,?_⟩
  · rw [Fintype.card_prod,Fintype.card_bool,hc,pow_succ']
  rintro ⟨a,i⟩ ⟨c,j⟩ hne
  cases a <;> cases c
  · obtain ⟨n,hn,hn',g⟩ := hs i j (by intro he;exact hne (by rw [he]))
    exact ⟨n,by omega,hn',g⟩
  · refine ⟨r,le_rfl,hr,?_⟩
    change Gap b r ((f i:R)*((u:R)*(f j:R)))
    rw [mul_left_comm]
    exact hh i j
  · refine ⟨r,le_rfl,hr,?_⟩
    change Gap b r ((u:R)*(f i:R)*(f j:R))
    rw [mul_assoc]
    exact hh i j
  · obtain ⟨n,hn,hn',g⟩ := hs i j (by intro he;exact hne (by rw [he]))
    refine ⟨n,by omega,hn',?_⟩
    change Gap b n ((u:R)*(f i:R)*((u:R)*(f j:R)))
    rw [show (u:R)*(f i:R)*((u:R)*(f j:R))=(f i:R)*(f j:R)*(u:R)^2 by ring]
    exact g.mul_square hb (unit_not_dvd hb u)

end Fermat529.UnitCert

end

section
namespace Fermat529.UnitCert
open Fermat529.C29
variable {R : Type*} [CommRing R] {b : R}

theorem tail_not_dvd (hb : Prime b) (t : R) : ¬ b ∣ 1+b*t := by
  intro h
  have hd : b ∣ 1 := by simpa only [add_sub_cancel_right] using dvd_sub h (dvd_mul_right b t)
  exact hb.not_isUnit (isUnit_of_dvd_one hd)


set_option maxRecDepth 8000 in
set_option maxHeartbeats 24000000 in
theorem generator0 (hb : Prime b) (he : b^29=2) :
    ∃ u : Rˣ, Gap b 0 (u:R) := by
  let z := (1 - b : R)
  have hz : IsUnit z := by
    refine isUnit_iff_exists_inv.mpr ⟨-b^28 - b^27 - b^26 - b^25 - b^24 - b^23 - b^22 - b^21 - b^20 - b^19 - b^18 - b^17 - b^16 - b^15 - b^14 - b^13 - b^12 - b^11 - b^10 - b^9 - b^8 - b^7 - b^6 - b^5 - b^4 - b^3 - b^2 - b - 1,?_⟩
    unfold z
    linear_combination (1) * he
  refine ⟨hz.unit,1,1+b*(-b^28),?_,tail_not_dvd hb _⟩
  rw [IsUnit.unit_spec]
  unfold z
  linear_combination (b) * he

set_option maxRecDepth 8000 in
set_option maxHeartbeats 24000000 in
theorem generator1 (hb : Prime b) (he : b^29=2) :
    ∃ u : Rˣ, Gap b 1 (u:R) := by
  let z := (b^17 - b^15 + b^3 - 1 : R)
  have hz : IsUnit z := by
    refine isUnit_iff_exists_inv.mpr ⟨b^24 + b^23 + 2*b^22 + 2*b^21 + 2*b^20 + 2*b^19 + b^18 + b^17 + b^12 - b^9 - 2*b^8 - 2*b^7 - 3*b^6 - 2*b^5 - 2*b^4 - b^3 + 1,?_⟩
    unfold z
    linear_combination (b^12 + b^11 + b^10 + b^9 - b^6 - b^5 - b^4 - b^3 + 1) * he
  refine ⟨hz.unit,1,1+b*(-b^25 + b^13 - b^11),?_,tail_not_dvd hb _⟩
  rw [IsUnit.unit_spec]
  unfold z
  linear_combination (1) * he

set_option maxRecDepth 8000 in
set_option maxHeartbeats 24000000 in
theorem generator2 (hb : Prime b) (he : b^29=2) :
    ∃ u : Rˣ, Gap b 2 (u:R) := by
  let z := (-b^28 + b^26 - 2*b^25 + 3*b^24 - 3*b^23 + 3*b^22 - 2*b^21 + 2*b^20 - b^19 + b^18 - b^16 + 2*b^15 - 3*b^14 + 4*b^13 - 4*b^12 + 4*b^11 - 3*b^10 + b^9 - 2*b^7 + 2*b^6 - 3*b^5 + 3*b^4 - 4*b^3 + 4*b^2 - 4*b + 3 : R)
  have hz : IsUnit z := by
    refine isUnit_iff_exists_inv.mpr ⟨-2*b^28 - 2*b^27 - 3*b^26 - 3*b^25 - 2*b^24 - 2*b^23 - 3*b^22 - 3*b^21 - 2*b^20 - 2*b^19 - 3*b^18 - 3*b^17 - 2*b^16 - 3*b^15 - 4*b^14 - 3*b^13 - 3*b^12 - 4*b^11 - 4*b^10 - 3*b^9 - 3*b^8 - 4*b^7 - 4*b^6 - 3*b^5 - 3*b^4 - 4*b^3 - 4*b^2 - 4*b - 5,?_⟩
    unfold z
    linear_combination (2*b^27 + 2*b^26 + b^25 + 5*b^24 - 3*b^23 + 5*b^22 - 2*b^21 + 3*b^20 - 3*b^19 - 2*b^17 - 2*b^16 - b^15 - 4*b^14 + 4*b^13 - 8*b^12 + 4*b^11 - 7*b^10 + b^9 - 3*b^8 - 3*b^7 + 3*b^6 - 3*b^5 + 4*b^4 - 4*b^3 + 8*b^2 - 4*b + 8) * he
  refine ⟨hz.unit,b^2 + 1,1+b*(-2*b^28 + b^27 - 2*b^26 + b^25 - 2*b^24 + b^23 - b^22 + b^20 - 2*b^19 + 3*b^18 - 3*b^17 + 3*b^16 - 2*b^15 + 2*b^14 - b^13 + b^12 - b^10 + 2*b^9 - 3*b^8 + 4*b^7 - 4*b^6 + 4*b^5 - 3*b^4 + b^3 - 2*b + 2),?_,tail_not_dvd hb _⟩
  rw [IsUnit.unit_spec]
  unfold z
  linear_combination (2*b^5 - b^4 + 2*b^3 - b^2 + 2*b - 1) * he

set_option maxRecDepth 8000 in
set_option maxHeartbeats 24000000 in
theorem generator3 (hb : Prime b) (he : b^29=2) :
    ∃ u : Rˣ, Gap b 3 (u:R) := by
  let z := (b^25 - 2*b^24 + b^23 - 2*b^20 + 2*b^19 - 3*b^18 + b^17 - b^16 + 2*b^15 - 4*b^14 + 3*b^13 - 2*b^12 + b^11 - b^10 + 3*b^9 - 3*b^8 + b^7 + b^6 + 2*b^3 - 2*b + 3 : R)
  have hz : IsUnit z := by
    refine isUnit_iff_exists_inv.mpr ⟨-3*b^28 + 6*b^27 - 4*b^26 - b^25 + 6*b^24 - 6*b^23 + 6*b^21 - 7*b^20 + b^19 + 5*b^18 - 7*b^17 + 4*b^16 + 4*b^15 - 9*b^14 + 5*b^13 + 3*b^12 - 9*b^11 + 7*b^10 + b^9 - 9*b^8 + 9*b^7 - b^6 - 8*b^5 + 10*b^4 - 4*b^3 - 6*b^2 + 12*b - 7,?_⟩
    unfold z
    linear_combination (-3*b^24 + 12*b^23 - 19*b^22 + 13*b^21 + 4*b^20 - 13*b^19 + 29*b^17 - 46*b^16 + 28*b^15 + 7*b^14 - 19*b^13 - 5*b^12 + 41*b^11 - 52*b^10 + 24*b^9 + 17*b^8 - 27*b^7 + b^6 + 28*b^5 - 31*b^4 + 7*b^3 + 21*b^2 - 25*b + 11) * he
  refine ⟨hz.unit,b^3 + 1,1+b*(-b^22 + b^21 + b^17 - 2*b^16 + b^15 - 2*b^12 + 2*b^11 - 3*b^10 + b^9 - b^8 + 2*b^7 - 4*b^6 + 3*b^5 - 2*b^4 + b^3 - b^2 + 3*b - 3),?_,tail_not_dvd hb _⟩
  rw [IsUnit.unit_spec]
  unfold z
  linear_combination (b - 1) * he

set_option maxRecDepth 8000 in
set_option maxHeartbeats 24000000 in
theorem generator4 (hb : Prime b) (he : b^29=2) :
    ∃ u : Rˣ, Gap b 4 (u:R) := by
  let z := (3*b^28 + 2*b^27 - b^25 - 3*b^24 - 4*b^23 - 2*b^22 + 4*b^20 + 7*b^19 + 4*b^18 + 2*b^17 + 2*b^16 - 2*b^15 - 5*b^14 - 4*b^13 - 3*b^12 + b^11 + 5*b^10 + 5*b^9 + 4*b^8 - 4*b^6 - 4*b^5 - 7*b^4 - 10*b^3 - 3*b^2 + 4*b + 5 : R)
  have hz : IsUnit z := by
    refine isUnit_iff_exists_inv.mpr ⟨-4*b^28 + 4*b^27 - 4*b^26 + 2*b^25 - 6*b^24 - 6*b^22 + b^21 - b^20 + 3*b^19 + b^18 + 2*b^17 + 3*b^16 + b^15 + 5*b^14 - b^13 + 2*b^12 - 7*b^11 + b^10 - 9*b^9 + 3*b^8 - 8*b^7 + 5*b^6 - 8*b^5 + 10*b^4 - 4*b^3 + 13*b^2 - 4*b + 11,?_⟩
    unfold z
    linear_combination (-12*b^27 + 4*b^26 - 4*b^25 + 2*b^24 - 6*b^23 - 4*b^22 - 16*b^21 - b^20 + b^19 + 21*b^18 + 34*b^17 + 18*b^16 - 5*b^15 - 25*b^14 - 38*b^13 - 54*b^12 - 37*b^11 - 42*b^10 - 6*b^9 + 7*b^8 + 52*b^7 + 58*b^6 + 67*b^5 + 21*b^4 + 33*b^3 - 8*b^2 - 12*b - 27) * he
  refine ⟨hz.unit,b^2 + b + 1,1+b*(2*b^28 + 2*b^27 - 2*b^25 - 2*b^24 - 4*b^23 - 6*b^22 - 3*b^21 + b^20 + 2*b^19 + 3*b^18 + 2*b^17 - b^15 - 3*b^14 - 4*b^13 - 2*b^12 + 4*b^10 + 7*b^9 + 4*b^8 + 2*b^7 + 2*b^6 - 2*b^5 - 5*b^4 - 4*b^3 - 3*b^2 + b + 5),?_,tail_not_dvd hb _⟩
  rw [IsUnit.unit_spec]
  unfold z
  linear_combination (-2*b^9 - 2*b^8 + 2*b^6 + 2*b^5 + 4*b^4 + 6*b^3 + 3*b^2 - b - 2) * he

set_option maxRecDepth 8000 in
set_option maxHeartbeats 24000000 in
theorem generator5 (hb : Prime b) (he : b^29=2) :
    ∃ u : Rˣ, Gap b 5 (u:R) := by
  let z := (-b^28 + 2*b^27 + b^26 + 2*b^24 - b^23 - 3*b^22 + b^21 + b^20 - b^19 + 4*b^18 - 4*b^16 + b^15 - 2*b^13 + 4*b^12 + 3*b^11 - 2*b^10 + 2*b^9 - 2*b^8 - 4*b^7 + b^6 + 2*b^5 + 2*b^4 + 2*b^3 - b^2 - 2*b - 1 : R)
  have hz : IsUnit z := by
    refine isUnit_iff_exists_inv.mpr ⟨8*b^28 - 21*b^27 + 22*b^26 - 13*b^25 + 4*b^24 + 5*b^23 - 21*b^22 + 33*b^21 - 31*b^20 + 19*b^19 - 9*b^18 - 4*b^17 + 23*b^16 - 36*b^15 + 31*b^14 - 18*b^13 + 8*b^12 + 7*b^11 - 28*b^10 + 38*b^9 - 27*b^8 + 12*b^7 + 2*b^6 - 22*b^5 + 47*b^4 - 54*b^3 + 41*b^2 - 24*b + 9,?_⟩
    unfold z
    linear_combination (-8*b^27 + 37*b^26 - 56*b^25 + 36*b^24 + 8*b^23 - 60*b^22 + 76*b^21 - 47*b^20 + 18*b^19 - 10*b^18 + 19*b^17 - 38*b^16 + 6*b^15 + 68*b^14 - 110*b^13 + 89*b^12 - 20*b^11 - 39*b^10 + 47*b^9 - 31*b^8 - 7*b^7 + 35*b^6 - 17*b^5 + 5*b^4 - 7*b^3 + b^2 - 3*b + 5) * he
  refine ⟨hz.unit,b^3 + b + 1,1+b*(b^28 - b^27 + b^26 - b^25 - 2*b^24 + b^22 - b^19 - 2*b^18 - b^17 - b^16 + 2*b^15 + b^14 + 2*b^12 - b^11 - 3*b^10 + b^9 + b^8 - b^7 + 4*b^6 - 4*b^4 + b^3 - 2*b + 4),?_,tail_not_dvd hb _⟩
  rw [IsUnit.unit_spec]
  unfold z
  linear_combination (-b^11 + b^10 - b^9 + b^8 + 2*b^7 - b^5 + b^2 + 2*b + 1) * he

set_option maxRecDepth 8000 in
set_option maxHeartbeats 24000000 in
theorem generator6 (hb : Prime b) (he : b^29=2) :
    ∃ u : Rˣ, Gap b 6 (u:R) := by
  let z := (b^25 + b^23 - b^22 - b^21 + b^20 + 3*b^18 - b^17 - 3*b^16 + 2*b^15 + b^14 - b^13 - b^12 + 2*b^11 - 2*b^9 + b^8 + 2*b^7 + 3*b^6 - 4*b^5 - 3*b^4 + 4*b^3 - b^2 + 1 : R)
  have hz : IsUnit z := by
    refine isUnit_iff_exists_inv.mpr ⟨3*b^28 + 13*b^27 - 9*b^26 - 4*b^25 + 12*b^24 - 9*b^23 - 9*b^22 + 12*b^21 + 5*b^20 - 14*b^19 + 12*b^18 + 4*b^17 - 18*b^16 + 2*b^15 + 17*b^14 - 17*b^13 + 4*b^12 + 16*b^11 - 11*b^10 - 14*b^9 + 18*b^8 - 6*b^7 - 12*b^6 + 18*b^5 + 10*b^4 - 26*b^3 + 9*b^2 + 12*b - 25,?_⟩
    unfold z
    linear_combination (3*b^24 + 13*b^23 - 6*b^22 + 6*b^21 - 13*b^20 - 14*b^19 + 29*b^18 - 5*b^17 + 25*b^16 - 21*b^15 - 31*b^14 + 60*b^13 - 20*b^12 - 74*b^11 + 63*b^10 + 74*b^9 - 101*b^8 - 22*b^7 + 138*b^6 - 72*b^5 - 62*b^4 + 69*b^3 - 17*b^2 - 6*b + 13) * he
  refine ⟨hz.unit,b^6 + b^4 + b^3 + b^2 + b + 1,1+b*(-b^28 - b^27 + b^26 - b^25 - 2*b^24 - b^23 - b^22 - b^21 - 4*b^20 - 4*b^19 - 2*b^17 - b^16 + b^11 + b^9 - b^8 - b^7 + b^6 + 3*b^4 - b^3 - 3*b^2 + 2*b + 1),?_,tail_not_dvd hb _⟩
  rw [IsUnit.unit_spec]
  unfold z
  linear_combination (b^13 + b^12 - b^11 + b^10 + 2*b^9 + b^8 + b^7 + b^6 + 4*b^5 + 4*b^4 + 2*b^2 + b) * he

set_option maxRecDepth 8000 in
set_option maxHeartbeats 24000000 in
theorem generator7 (hb : Prime b) (he : b^29=2) :
    ∃ u : Rˣ, Gap b 7 (u:R) := by
  let z := (-b^16 + b^15 - b^2 + 1 : R)
  have hz : IsUnit z := by
    refine isUnit_iff_exists_inv.mpr ⟨-b^27 - b^26 - b^23 - b^22 - b^19 - b^18 - b^15 - b^14 + b^12 - b^10 + b^8 - b^6 + b^4 - b^2 + 1,?_⟩
    unfold z
    linear_combination (b^14 - b^12 + b^10 - b^8 + b^6 - b^4 + b^2) * he
  refine ⟨hz.unit,b + 1,1+b*(-b^15 - b^14 - 1),?_,tail_not_dvd hb _⟩
  rw [IsUnit.unit_spec]
  unfold z
  linear_combination (b^2 + b) * he

set_option maxRecDepth 8000 in
set_option maxHeartbeats 24000000 in
theorem generator8 (hb : Prime b) (he : b^29=2) :
    ∃ u : Rˣ, Gap b 8 (u:R) := by
  let z := (-2*b^28 - 2*b^27 - 2*b^25 + 2*b^23 - b^22 + 4*b^21 + b^20 + b^19 + 3*b^18 + b^17 + 2*b^16 + 4*b^15 + 4*b^13 + b^12 + 2*b^10 - 2*b^9 + b^8 - 2*b^7 - 3*b^6 - 2*b^5 - 4*b^4 - 4*b^3 - b^2 - 6*b + 1 : R)
  have hz : IsUnit z := by
    refine isUnit_iff_exists_inv.mpr ⟨-2*b^28 + 27*b^27 + 22*b^26 + 3*b^25 - 21*b^24 - 33*b^23 + 37*b^21 + 26*b^20 - 9*b^19 - 29*b^18 - 27*b^17 + 4*b^16 + 44*b^15 + 29*b^14 - 22*b^13 - 38*b^12 - 20*b^11 + 14*b^10 + 46*b^9 + 30*b^8 - 32*b^7 - 52*b^6 - 8*b^5 + 29*b^4 + 44*b^3 + 25*b^2 - 38*b - 63,?_⟩
    unfold z
    linear_combination (4*b^27 - 50*b^26 - 98*b^25 - 46*b^24 - 18*b^23 + 60*b^22 + 116*b^21 - 23*b^20 + 30*b^19 + 34*b^18 + 12*b^17 + 113*b^16 + 77*b^15 + 71*b^13 + 36*b^12 + 77*b^11 + 70*b^10 + 7*b^9 - 20*b^8 - 93*b^7 + 22*b^6 + 24*b^5 - 72*b^4 - 92*b^3 - 158*b^2 - 170*b + 32) * he
  refine ⟨hz.unit,b^6 + b^4 + b^3 + b + 1,1+b*(b^27 + 2*b^26 + 2*b^24 - 2*b^20 - 3*b^18 - 3*b^17 - 2*b^16 - 4*b^15 - 3*b^14 - b^13 - 4*b^12 - 2*b^10 - 2*b^9 - 2*b^7 + 2*b^5 - b^4 + 4*b^3 + b^2 + b + 3),?_,tail_not_dvd hb _⟩
  rw [IsUnit.unit_spec]
  unfold z
  linear_combination (-b^16 - 2*b^15 - 2*b^13 + 2*b^9 + 3*b^7 + 3*b^6 + 2*b^5 + 4*b^4 + 3*b^3 + b^2 + 4*b) * he

set_option maxRecDepth 8000 in
set_option maxHeartbeats 24000000 in
theorem generator9 (hb : Prime b) (he : b^29=2) :
    ∃ u : Rˣ, Gap b 9 (u:R) := by
  let z := (-b^28 + 2*b^27 + 2*b^26 - b^25 - 2*b^24 + b^22 + b^19 - 2*b^17 - b^16 + 2*b^15 + 2*b^14 - 2*b^13 - 4*b^12 + 4*b^10 + 2*b^9 - 2*b^8 - 2*b^7 + 2*b^3 + 2*b^2 - 2*b - 5 : R)
  have hz : IsUnit z := by
    refine isUnit_iff_exists_inv.mpr ⟨b^28 - 4*b^27 + 6*b^26 - 7*b^25 + 6*b^24 - 4*b^23 + b^22 + 2*b^21 - 4*b^20 + 5*b^19 - 4*b^18 + 2*b^17 + b^16 - 4*b^15 + 6*b^14 - 6*b^13 + 4*b^12 - 4*b^10 + 8*b^9 - 10*b^8 + 10*b^7 - 8*b^6 + 4*b^5 - 4*b^3 + 6*b^2 - 6*b + 3,?_⟩
    unfold z
    linear_combination (-b^27 + 6*b^26 - 12*b^25 + 10*b^24 - 6*b^23 + 4*b^22 - b^21 - 4*b^20 + 8*b^19 - 8*b^18 + 4*b^17 - b^15 + 6*b^14 - 12*b^13 + 8*b^12 + 5*b^9 - 14*b^8 + 16*b^7 - 12*b^6 + 8*b^5 - 4*b^4 - b^3 + 6*b^2 - 12*b + 8) * he
  refine ⟨hz.unit,b^8 + 1,1+b*(-b^26 - b^25 + b^24 + b^23 - b^22 - 2*b^21 + 2*b^19 + b^18 - 2*b^17 - b^16 + b^12 + b^11 - b^10 - 3*b^9 - b^8 + 2*b^7 + 2*b^6 - b^5 - 2*b^4 + b^2),?_,tail_not_dvd hb _⟩
  rw [IsUnit.unit_spec]
  unfold z
  linear_combination (b^17 + b^16 - b^15 - b^14 + b^13 + 2*b^12 - 2*b^10 - b^9 + 2*b^8 + b^7 - b^3 - b^2 + b + 3) * he

set_option maxRecDepth 8000 in
set_option maxHeartbeats 24000000 in
theorem generator10 (hb : Prime b) (he : b^29=2) :
    ∃ u : Rˣ, Gap b 10 (u:R) := by
  let z := (9*b^28 + 4*b^27 - 9*b^26 - 8*b^25 - b^24 + 14*b^23 - 5*b^21 - 2*b^19 - b^18 - 10*b^17 + 9*b^16 + 12*b^15 - 4*b^14 - 10*b^13 - 9*b^12 + 14*b^11 + b^10 - 10*b^9 + 6*b^7 + 11*b^6 - 16*b^5 - 7*b^4 + 8*b^3 + 2*b^2 - 2*b - 11 : R)
  have hz : IsUnit z := by
    refine isUnit_iff_exists_inv.mpr ⟨-183*b^28 - 784*b^27 + 454*b^26 + 674*b^25 - 701*b^24 - 474*b^23 + 888*b^22 + 201*b^21 - 1005*b^20 + 118*b^19 + 1007*b^18 - 464*b^17 - 909*b^16 + 780*b^15 + 691*b^14 - 1054*b^13 - 377*b^12 + 1226*b^11 - 9*b^10 - 1284*b^9 + 439*b^8 + 1206*b^7 - 855*b^6 - 972*b^5 + 1225*b^4 + 626*b^3 - 1486*b^2 - 152*b + 1615,?_⟩
    unfold z
    linear_combination (-1647*b^27 - 7788*b^26 + 2597*b^25 + 16402*b^24 - 1244*b^23 - 18546*b^22 - 4417*b^21 + 21832*b^20 + 1616*b^19 - 23115*b^18 + 7829*b^17 + 24272*b^16 - 9464*b^15 - 32188*b^14 + 11191*b^13 + 35305*b^12 - 13345*b^11 - 27548*b^10 + 11079*b^9 + 26288*b^8 - 11856*b^7 - 24703*b^6 + 13585*b^5 + 15110*b^4 - 4351*b^3 - 9940*b^2 + 779*b + 8883) * he
  refine ⟨hz.unit,b^9 + b^8 + b^6 + b^5 + b^3 + b^2 + 1,1+b*(-3*b^28 - b^26 - b^25 - 6*b^24 + 4*b^23 + 5*b^22 - 4*b^21 - 6*b^20 - 6*b^19 + 4*b^18 - b^17 - 7*b^16 - 3*b^15 + 2*b^14 + 4*b^13 - 10*b^12 - 4*b^11 + 3*b^10 - b^8 - 6*b^7 + 9*b^6 + 4*b^5 - 9*b^4 - 8*b^3 - b^2 + 14*b),?_,tail_not_dvd hb _⟩
  rw [IsUnit.unit_spec]
  unfold z
  linear_combination (3*b^21 + b^19 + b^18 + 6*b^17 - 4*b^16 - 5*b^15 + 4*b^14 + 6*b^13 + 6*b^12 - 4*b^11 + b^10 + 7*b^9 + 3*b^8 - 2*b^7 - 4*b^6 + 10*b^5 + 4*b^4 - 3*b^3 + b + 6) * he

set_option maxRecDepth 8000 in
set_option maxHeartbeats 24000000 in
theorem generator11 (hb : Prime b) (he : b^29=2) :
    ∃ u : Rˣ, Gap b 11 (u:R) := by
  let z := (-7*b^28 - 6*b^27 + 7*b^26 - b^25 - 6*b^24 + 5*b^23 - 2*b^22 - 10*b^21 + 7*b^20 + 8*b^19 - 12*b^18 - 6*b^17 + 8*b^16 - 2*b^15 - 3*b^14 + 4*b^13 - 7*b^12 - 6*b^11 + 10*b^10 - 12*b^8 + 2*b^7 + 3*b^6 - 6*b^5 + 5*b^4 - 16*b^2 + 4*b + 15 : R)
  have hz : IsUnit z := by
    refine isUnit_iff_exists_inv.mpr ⟨8*b^28 - 20*b^27 + 12*b^26 - 5*b^25 - 10*b^24 + 19*b^23 - 16*b^22 + 8*b^21 + 11*b^20 - 18*b^19 + 21*b^18 - 8*b^17 - 6*b^16 + 22*b^15 - 22*b^14 + 14*b^13 + 7*b^12 - 20*b^11 + 26*b^10 - 16*b^9 - 3*b^8 + 22*b^7 - 29*b^6 + 20*b^5 + b^4 - 22*b^3 + 30*b^2 - 28*b - 1,?_⟩
    unfold z
    linear_combination (-56*b^27 + 92*b^26 + 92*b^25 - 185*b^24 + 156*b^23 + 40*b^22 - 255*b^21 + 233*b^20 + 11*b^19 - 218*b^18 + 119*b^17 - 20*b^16 + b^15 - 23*b^14 - 28*b^13 + 61*b^12 - 198*b^11 + 151*b^10 + 90*b^9 - 345*b^8 + 241*b^7 + 28*b^6 - 261*b^5 + 279*b^4 - 119*b^3 - 177*b^2 + 212*b + 8) * he
  refine ⟨hz.unit,b^10 + b^7 + b^6 + b^3 + b^2 + 1,1+b*(2*b^28 - b^27 - 5*b^26 + 3*b^25 + 4*b^24 - 6*b^23 - 4*b^22 + 3*b^21 - b^20 - 2*b^19 - 5*b^17 - 3*b^16 + 3*b^15 - 2*b^14 - 7*b^13 - 4*b^10 + 2*b^9 - b^8 - 9*b^7 + 2*b^6 + 7*b^5 - 7*b^4 - 6*b^3 + 7*b^2 - b - 6),?_,tail_not_dvd hb _⟩
  rw [IsUnit.unit_spec]
  unfold z
  linear_combination (-2*b^23 + b^22 + 5*b^21 - 3*b^20 - 4*b^19 + 6*b^18 + 4*b^17 - 3*b^16 + b^15 + 2*b^14 + 5*b^12 + 3*b^11 - 3*b^10 + 2*b^9 + 7*b^8 + 4*b^5 - 2*b^4 + b^3 + 9*b^2 - 2*b - 7) * he

set_option maxRecDepth 8000 in
set_option maxHeartbeats 24000000 in
theorem generator13 (hb : Prime b) (he : b^29=2) :
    ∃ u : Rˣ, Gap b 13 (u:R) := by
  let z := (-37*b^28 + 17*b^27 + 26*b^26 - 8*b^25 - 10*b^24 + 34*b^23 + 54*b^22 - 6*b^21 - 79*b^20 - 60*b^19 + 41*b^18 + 100*b^17 + 41*b^16 - 50*b^15 - 59*b^14 + 10*b^13 + 40*b^12 - 10*b^11 - 46*b^10 + 18*b^9 + 104*b^8 + 66*b^7 - 77*b^6 - 150*b^5 - 38*b^4 + 130*b^3 + 152*b^2 + 6*b - 115 : R)
  have hz : IsUnit z := by
    refine isUnit_iff_exists_inv.mpr ⟨125*b^28 + 125*b^27 + 99*b^26 - 26*b^25 - 3*b^24 - 150*b^23 - 124*b^22 - 154*b^21 - 171*b^20 - 48*b^19 - 92*b^18 + 72*b^17 + 65*b^16 + 112*b^15 + 175*b^14 + 56*b^13 + 133*b^12 - 40*b^11 - 48*b^10 - 110*b^9 - 228*b^8 - 122*b^7 - 243*b^6 - 72*b^5 - 46*b^4 + 34*b^3 + 232*b^2 + 166*b + 373,?_⟩
    unfold z
    linear_combination (-4625*b^27 - 2500*b^26 + 1712*b^25 + 4895*b^24 - 7*b^23 + 7031*b^22 + 12178*b^21 + 9340*b^20 - 4448*b^19 - 22118*b^18 - 14688*b^17 - 1127*b^16 + 10970*b^15 + 6402*b^14 - 5972*b^13 - 1104*b^12 + 1054*b^11 + 4939*b^10 - 3728*b^9 - 3862*b^8 + 14304*b^7 + 18748*b^6 + 9463*b^5 - 24082*b^4 - 35602*b^3 - 15506*b^2 + 8426*b + 21448) * he
  refine ⟨hz.unit,b^10 + b^9 + b^8 + b^7 + b^3 + 1,1+b*(8*b^28 + 13*b^27 - 4*b^26 - 5*b^25 + 17*b^24 + 27*b^23 - 3*b^22 - 40*b^21 - 31*b^20 + 19*b^19 + 48*b^18 + 19*b^17 - 26*b^16 - 30*b^15 + 4*b^14 + 19*b^13 - 6*b^12 - 25*b^11 + 8*b^10 + 51*b^9 + 32*b^8 - 39*b^7 - 75*b^6 - 19*b^5 + 64*b^4 + 76*b^3 + 3*b^2 - 58*b - 37),?_,tail_not_dvd hb _⟩
  rw [IsUnit.unit_spec]
  unfold z
  linear_combination (-8*b^27 - 13*b^26 + 4*b^25 + 5*b^24 - 17*b^23 - 27*b^22 + 3*b^21 + 40*b^20 + 31*b^19 - 19*b^18 - 48*b^17 - 19*b^16 + 26*b^15 + 30*b^14 - 4*b^13 - 19*b^12 + 6*b^11 + 25*b^10 - 8*b^9 - 51*b^8 - 32*b^7 + 39*b^6 + 75*b^5 + 19*b^4 - 64*b^3 - 76*b^2 - 3*b + 58) * he

set_option maxRecDepth 8000 in
set_option maxHeartbeats 24000000 in
theorem generator14 (hb : Prime b) (he : b^29=2) :
    ∃ u : Rˣ, Gap b 14 (u:R) := by
  let z := (-1 : R)
  have hz : IsUnit z := by
    refine isUnit_iff_exists_inv.mpr ⟨-1,?_⟩
    unfold z
    linear_combination (0) * he
  refine ⟨hz.unit,1,1+b*(-b^28),?_,tail_not_dvd hb _⟩
  rw [IsUnit.unit_spec]
  unfold z
  linear_combination (b^29 + 1) * he

set_option maxRecDepth 8000 in
set_option maxHeartbeats 24000000 in
theorem generator16 (hb : Prime b) (he : b^29=2) :
    ∃ u : Rˣ, Gap b 16 (u:R) := by
  let z := (32*b^28 - 40*b^27 - 14*b^26 + 14*b^25 + 12*b^24 + 32*b^23 - 63*b^22 + 16*b^21 - 25*b^20 + 90*b^19 - 75*b^18 + 50*b^17 - 105*b^16 + 120*b^15 - 61*b^14 + 88*b^13 - 150*b^12 + 110*b^11 - 88*b^10 + 146*b^9 - 131*b^8 + 62*b^7 - 109*b^6 + 154*b^5 - 80*b^4 + 64*b^3 - 120*b^2 + 68*b + 5 : R)
  have hz : IsUnit z := by
    refine isUnit_iff_exists_inv.mpr ⟨-74*b^28 - 86*b^27 - 83*b^26 - 52*b^25 + 38*b^24 + 58*b^23 + 130*b^22 + 66*b^21 + 56*b^20 - 58*b^19 - 88*b^18 - 132*b^17 - 102*b^16 - 20*b^15 + 27*b^14 + 144*b^13 + 99*b^12 + 128*b^11 - 12*b^10 - 54*b^9 - 149*b^8 - 146*b^7 - 83*b^6 - 16*b^5 + 132*b^4 + 134*b^3 + 208*b^2 + 58*b + 25,?_⟩
    unfold z
    linear_combination (-2368*b^27 + 208*b^26 + 1820*b^25 + 1824*b^24 + 2366*b^23 - 3498*b^22 + 1494*b^21 - 2414*b^20 + 2639*b^19 - 3850*b^18 - 281*b^17 - 622*b^16 + 2023*b^15 + 4944*b^14 - 4711*b^13 + 4364*b^12 - 8027*b^11 + 9040*b^10 - 8878*b^9 + 7006*b^8 - 10267*b^7 + 9600*b^6 - 2669*b^5 + 6738*b^4 - 4727*b^3 - 992*b^2 - 995*b - 62) * he
  refine ⟨hz.unit,b^16 + b^11 + b^10 + b^9 + b^8 + b^7 + b^4 + b^3 + 1,1+b*(-21*b^28 + 15*b^27 - 30*b^26 + 17*b^25 + b^24 + 16*b^23 - 21*b^22 - 8*b^21 + 6*b^20 + 5*b^19 + 15*b^18 - 32*b^17 + 7*b^16 - 15*b^15 + 42*b^14 - 40*b^13 + 23*b^12 - 55*b^11 + 58*b^10 - 33*b^9 + 42*b^8 - 77*b^7 + 52*b^6 - 46*b^5 + 72*b^4 - 67*b^3 + 29*b^2 - 55*b + 77),?_,tail_not_dvd hb _⟩
  rw [IsUnit.unit_spec]
  unfold z
  linear_combination (21*b^33 - 15*b^32 + 30*b^31 - 17*b^30 - b^29 - 16*b^28 + 21*b^27 + 8*b^26 - 6*b^25 - 5*b^24 - 15*b^23 + 32*b^22 - 7*b^21 + 15*b^20 - 42*b^19 + 40*b^18 - 23*b^17 + 55*b^16 - 58*b^15 + 33*b^14 - 42*b^13 + 77*b^12 - 52*b^11 + 46*b^10 - 72*b^9 + 67*b^8 - 29*b^7 + 55*b^6 - 77*b^5 + 41*b^4 - 31*b^3 + 60*b^2 - 34*b - 2) * he

abbrev Code := Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool × Unit

theorem family_full (hb : Prime b) (he : b^29=2) : Family b 0 15 Code := by
  apply family_add (r:=0) (s:=1) hb (by decide) (by decide) (generator0 hb he)
  apply family_add (r:=1) (s:=2) hb (by decide) (by decide) (generator1 hb he)
  apply family_add (r:=2) (s:=3) hb (by decide) (by decide) (generator2 hb he)
  apply family_add (r:=3) (s:=4) hb (by decide) (by decide) (generator3 hb he)
  apply family_add (r:=4) (s:=5) hb (by decide) (by decide) (generator4 hb he)
  apply family_add (r:=5) (s:=6) hb (by decide) (by decide) (generator5 hb he)
  apply family_add (r:=6) (s:=7) hb (by decide) (by decide) (generator6 hb he)
  apply family_add (r:=7) (s:=8) hb (by decide) (by decide) (generator7 hb he)
  apply family_add (r:=8) (s:=9) hb (by decide) (by decide) (generator8 hb he)
  apply family_add (r:=9) (s:=10) hb (by decide) (by decide) (generator9 hb he)
  apply family_add (r:=10) (s:=11) hb (by decide) (by decide) (generator10 hb he)
  apply family_add (r:=11) (s:=13) hb (by decide) (by decide) (generator11 hb he)
  apply family_add (r:=13) (s:=14) hb (by decide) (by decide) (generator13 hb he)
  apply family_add (r:=14) (s:=16) hb (by decide) (by decide) (generator14 hb he)
  apply family_add (r:=16) (s:=17) hb (by decide) (by decide) (generator16 hb he)
  exact family_empty b

set_option maxRecDepth 8000 in
set_option maxHeartbeats 24000000 in
theorem delta_gap (hb : Prime b) (he : b^29=2) : Gap b 22 (delta b) := by
  refine ⟨b^22 + b^15 + b + 1,1+b*(-b^28 - b^27 - b^20 + b^14 - b^13 + b^12 - b^6 - b^5),?_,tail_not_dvd hb _⟩
  unfold delta
  linear_combination (b^45 + b^44 + b^37 - b^31 + b^30 - b^29 + b^23 + b^22 + b^16 + b^15 - 2*b^2 + b - 2) * he

def epsilon (b : R) : R :=
  -39*b^28 - 28*b^27 + 22*b^26 - 5*b^25 - 44*b^24 - 24*b^23 + 15*b^22 + 30*b^21 - 22*b^20 + 4*b^19 + 25*b^18 + 42*b^17 - 7*b^16 + 34*b^14 + 20*b^13 - 9*b^12 - 24*b^11 + 48*b^10 + 20*b^9 - 16*b^8 - 42*b^7 + 38*b^6 + 48*b^5 - 31*b^4 - 56*b^3 - 6*b^2 + 68*b - 35

set_option maxRecDepth 8000 in
set_option maxHeartbeats 24000000 in
theorem epsilon_gap (hb : Prime b) (he : b^29=2) : Gap b 12 (epsilon b) := by
  refine ⟨b^11 + b^9 + b^8 + b^6 + b^2 + 1,1+b*(-3*b^28 - 22*b^27 - 12*b^26 + 7*b^25 + 15*b^24 - 12*b^23 + b^22 + 12*b^21 + 19*b^20 - 4*b^19 - b^18 + 16*b^17 + 9*b^16 - 5*b^15 - 14*b^14 + 23*b^13 + 9*b^12 - 10*b^11 - 21*b^10 + 18*b^9 + 24*b^8 - 16*b^7 - 28*b^6 - 4*b^5 + 34*b^4 - 18*b^3 - 39*b^2 - 28*b + 22),?_,tail_not_dvd hb _⟩
  unfold epsilon
  linear_combination (3*b^25 + 22*b^24 + 12*b^23 - 7*b^22 - 15*b^21 + 12*b^20 - b^19 - 12*b^18 - 19*b^17 + 4*b^16 + b^15 - 16*b^14 - 9*b^13 + 5*b^12 + 14*b^11 - 23*b^10 - 9*b^9 + 10*b^8 + 21*b^7 - 18*b^6 - 24*b^5 + 16*b^4 + 28*b^3 + 4*b^2 - 34*b + 18) * he

def piC (b : R) : R :=
  -65*b^28 + 173*b^27 - 95*b^26 - 165*b^25 + 164*b^24 + 12*b^23 - 225*b^22 + 92*b^21 + 108*b^20 - 216*b^19 - 6*b^18 + 154*b^17 - 157*b^16 - 92*b^15 + 163*b^14 - 106*b^13 - 135*b^12 + 154*b^11 - 63*b^10 - 184*b^9 + 157*b^8 - 10*b^7 - 248*b^6 + 132*b^5 + 106*b^4 - 326*b^3 + 47*b^2 + 244*b - 317

set_option maxRecDepth 8000 in
set_option maxHeartbeats 24000000 in
theorem five_split (he : b^29=2) : (1+b^2)*epsilon b*piC b=5 := by
  unfold epsilon piC
  linear_combination (2535*b^29 - 4927*b^28 - 34*b^27 + 8299*b^26 - 4440*b^25 - 1041*b^24 + 10054*b^23 - 1926*b^22 + 2066*b^21 + 7035*b^20 + 6618*b^19 - 5139*b^18 + 10339*b^17 + 4177*b^16 - 3692*b^15 + 5710*b^14 + 3905*b^13 - 3284*b^12 - 2269*b^11 + 12218*b^10 - 9580*b^9 + 459*b^8 + 4581*b^7 - 1744*b^6 - 5013*b^5 + 6574*b^4 - 399*b^3 - 13972*b^2 + 15048*b - 5545) * he

end Fermat529.UnitCert
end


namespace Fermat529.CPack
theorem allRows : Good 3 500001 := (join (join (join (join (join rows3 rows9603) (join rows20163 (join rows31683 rows43203))) (join (join rows55203 rows67683) (join rows79683 (join rows91683 rows104643)))) (join (join (join rows117123 rows129603) (join rows142563 (join rows155043 rows168483))) (join (join rows180963 rows192963) (join rows205923 (join rows218883 rows231843))))) (join (join (join (join rows245283 rows258243) (join rows270723 (join rows284163 rows297603))) (join (join rows310083 rows323043) (join rows336483 (join rows349443 rows362883)))) (join (join (join rows376803 rows389763) (join rows403683 (join rows417123 rows430563))) (join (join rows443523 rows456003) (join rows469443 (join rows481923 rows495363))))))

end Fermat529.CPack

namespace Fermat529.Cert
open NumberField Ideal Fermat529.Certificate
open scoped nonZeroDivisors
variable {E : Type*} [Field E] [NumberField E] {b : 𝓞 E}

theorem small_relations (hd : Module.finrank ℚ E = 29) (hb : b^29 = 2)
    (P : (Ideal (𝓞 E))⁰) (hc : Candidate 0 P)
    (hle : absNorm (P : Ideal (𝓞 E)) ≤ 500000) : Relation P := by
  obtain ⟨hP,hq,h2,p,f,hp,hm,hn,hf,hdeg,hcop,hpos⟩ := hc
  have hne : p ≠ 2 := by
    rintro rfl
    exact h2 (by simpa [radicand] using hm)
  have h29 : p ≠ 29 := by
    rintro rfl
    exact hq (by simpa using hm)
  rw [hn] at hle
  rcases hf with rfl|hf
  · rw [pow_one] at hle hn hpos
    exact CPack.linearPrincipal CPack.allRows hd hb hp hne h29 hle hP hm hn hpos
  · have h1 : ¬ 29 ∣ p-1 := by
      intro he
      have hh := hdeg 1 (by simpa using he)
      rcases hf with rfl|rfl|rfl|rfl <;> revert hh <;> decide
    have hh : 29 ∣ p^f-1 := by
      by_contra h
      have hh := hcop (((by decide : Nat.Prime 29).coprime_iff_not_dvd.mpr h).symm)
      rcases hf with rfl|rfl|rfl|rfl <;> revert hh <;> decide
    obtain ⟨hl,hdg,hs⟩ := CPack.possibilities p f hp hle hf h1 hh
    exact CPack.highPrincipal hd hb hp hne h29 hl hdg hP hm hn hs

end Fermat529.Cert
