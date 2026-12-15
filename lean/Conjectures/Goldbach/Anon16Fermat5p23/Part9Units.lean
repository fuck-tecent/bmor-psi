import Mathlib
import Conjectures.Goldbach.Anon16Fermat5p23.Part1Parity

/- Adapted from bangbangcow’s Anon16Fermat5p11 Parts 002 and 025. -/
/- Adapted from Part002. -/
/-!
For the 2-adic square-class test on the genus-eleven curve.
All identities are local in a completely arbitrary domain in which b is prime and b^23=2.
-/
namespace Fermat523.C23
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

theorem Gap.no_square [IsDomain R] (h : Gap b r z) (hb : Prime b) (he : b^23=2)
    (hr : r < 23) (x : R) : z ≠ x^2 := by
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

theorem Gap.unique [IsDomain R] (h : Gap b r z) (h' : Gap b s z) (hb : Prime b) (he : b^23=2)
    (hr : r < 23) (hs : s < 23) : r = s := by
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

end Fermat523.C23

section
namespace Fermat523.C23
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

end Fermat523.C23

namespace Fermat523.UnitCert
open Fermat523.C23

variable {R : Type*} [CommRing R] {b : R} {r : ℕ}
variable {I : Type*} [Fintype I]

theorem unit_not_dvd (hb : Prime b) (u : Rˣ) : ¬ b ∣ (u:R) :=
  fun hd => hb.not_isUnit (isUnit_of_dvd_unit hd u.isUnit)

def Family (b : R) (r m : ℕ) (I : Type*) [Fintype I] : Prop :=
  Fintype.card I = 2 ^ m ∧ ∃ f : I → Rˣ, (∃ i, f i = 1) ∧
    ∀ i j, i ≠ j → ∃ n, r ≤ n ∧ (n ≤ 11 ∨ n = 13) ∧ Gap b n ((f i:R)*(f j:R))

theorem family_empty (b : R) : Family b 14 0 Unit := by
  exact ⟨by simp,fun _ => 1,⟨(),rfl⟩,fun i j h => False.elim (h (Subsingleton.elim i j))⟩

theorem family_add {s m : ℕ} (hb : Prime b) (hr : r ≤ 11 ∨ r = 13) (hlt : r < s)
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

end Fermat523.UnitCert

end

section
namespace Fermat523.UnitCert
open Fermat523.C23
variable {R : Type*} [CommRing R] {b : R}

theorem tail_not_dvd (hb : Prime b) (t : R) : ¬ b ∣ 1+b*t := by
  intro h
  have hd : b ∣ 1 := by simpa only [add_sub_cancel_right] using dvd_sub h (dvd_mul_right b t)
  exact hb.not_isUnit (isUnit_of_dvd_one hd)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 8000000 in
theorem generator0 (hb : Prime b) (he : b^23=2) :
    ∃ u : Rˣ, Gap b 0 (u:R) := by
  let z := (b - 1 : R)
  have hz : IsUnit z := by
    refine isUnit_iff_exists_inv.mpr ⟨b^22 + b^21 + b^20 + b^19 + b^18 + b^17 + b^16 + b^15 + b^14 + b^13 + b^12 + b^11 + b^10 + b^9 + b^8 + b^7 + b^6 + b^5 + b^4 + b^3 + b^2 + b + 1,?_⟩
    unfold z
    linear_combination (1) * he
  refine ⟨hz.unit,1,1+b*(-b^21),?_,tail_not_dvd hb _⟩
  rw [IsUnit.unit_spec]
  unfold z
  linear_combination (1) * he

set_option maxRecDepth 4000 in
set_option maxHeartbeats 8000000 in
theorem generator1 (hb : Prime b) (he : b^23=2) :
    ∃ u : Rˣ, Gap b 1 (u:R) := by
  let z := (-b^22 + b^20 - b^18 + b^16 - b^14 + b^12 - b^11 - b^10 + b^9 + b^8 - b^7 - b^6 + b^5 + b^4 - b^3 - b^2 + 2*b + 1 : R)
  have hz : IsUnit z := by
    refine isUnit_iff_exists_inv.mpr ⟨b^20 + b^19 + b^18 + b^17 - b^14 - b^13 - b^12 - b^11 + b^9 + b^8 + 2*b^7 + b^6 + b^5 - b^3 - b^2 - 2*b - 1,?_⟩
    unfold z
    linear_combination (-b^19 - b^18 + b^13 + b^12 - 2*b^8 - 2*b^7 - b^6 + 2*b^2 + 2*b + 1) * he
  refine ⟨hz.unit,b + 1,1+b*(-b^22 - b^21 - b^18 + b^16 - b^14 + b^12 - b^10 + b^8 - b^7 - b^6 + b^5 + b^4 - b^3 - b^2 + b + 1),?_,tail_not_dvd hb _⟩
  rw [IsUnit.unit_spec]
  unfold z
  linear_combination (b^3 + b^2) * he

set_option maxRecDepth 4000 in
set_option maxHeartbeats 8000000 in
theorem generator2 (hb : Prime b) (he : b^23=2) :
    ∃ u : Rˣ, Gap b 2 (u:R) := by
  let z := (b^22 - b^21 - b^15 + b^14 - b^12 - b^6 + b^5 - b^4 - 1 : R)
  have hz : IsUnit z := by
    refine isUnit_iff_exists_inv.mpr ⟨2*b^22 - b^20 - 2*b^19 - 3*b^18 - 3*b^17 - b^16 + b^14 + 3*b^13 + 3*b^12 + 2*b^11 + b^10 - 3*b^8 - 4*b^7 - 3*b^6 - 3*b^5 - b^4 + 2*b^3 + 4*b^2 + 4*b + 5,?_⟩
    unfold z
    linear_combination (2*b^21 - 2*b^20 - b^19 - b^18 - b^17 + 2*b^15 - b^14 + 3*b^13 + 3*b^12 - b^11 - b^8 - b^7 + b^6 - 2*b^5 + 2*b^4 + b^3 + 2*b^2 + 2*b + 3) * he
  refine ⟨hz.unit,b^2 + 1,1+b*(-b^21 - b^19 - b^17 + b^16 - b^15 - b^9 + b^8 - b^6 - 1),?_,tail_not_dvd hb _⟩
  rw [IsUnit.unit_spec]
  unfold z
  linear_combination (b^4 + b^2 + 1) * he

set_option maxRecDepth 4000 in
set_option maxHeartbeats 8000000 in
theorem generator3 (hb : Prime b) (he : b^23=2) :
    ∃ u : Rˣ, Gap b 3 (u:R) := by
  let z := (2*b^19 + b^18 - b^17 - 2*b^15 + b^12 + 2*b^11 + b^10 - b^9 - b^8 - b^7 + 3*b^4 + 2*b^3 - 3 : R)
  have hz : IsUnit z := by
    refine isUnit_iff_exists_inv.mpr ⟨b^21 + 2*b^20 - 4*b^17 + b^16 + b^15 + b^14 - 2*b^12 - b^10 + 5*b^9 - b^7 - 2*b^6 - 2*b^5 + b^4 + 4*b^2 - 4*b - 1,?_⟩
    unfold z
    linear_combination (2*b^17 + 5*b^16 + b^15 - 2*b^14 - 10*b^13 - 6*b^12 + 7*b^11 + 3*b^10 + 12*b^9 - 2*b^8 - 3*b^7 - 9*b^6 - b^5 + 7*b^4 + b^3 + 6*b^2 - 6*b - 1) * he
  refine ⟨hz.unit,b^2 + 1,1+b*(-b^22 + b^19 + b^18 - b^17 - 2*b^15 + 2*b^11 + b^10 - b^9 - 2*b^7 + b^4 + 2*b^3 + b^2 - b - 1),?_,tail_not_dvd hb _⟩
  rw [IsUnit.unit_spec]
  unfold z
  linear_combination (b^7 - b^4 - b^3 + b^2 + 2) * he

set_option maxRecDepth 4000 in
set_option maxHeartbeats 8000000 in
theorem generator4 (hb : Prime b) (he : b^23=2) :
    ∃ u : Rˣ, Gap b 4 (u:R) := by
  let z := (b^22 - b^20 + b^18 + b^17 - b^15 - b^14 + 2*b^13 + 2*b^12 - b^11 - 2*b^10 + b^9 + 4*b^8 - 3*b^6 + 4*b^4 + 2*b^3 - 2*b^2 - 2*b + 3 : R)
  have hz : IsUnit z := by
    refine isUnit_iff_exists_inv.mpr ⟨-4*b^22 - 9*b^21 - 5*b^20 - 8*b^19 + b^18 + b^17 + 8*b^16 + 9*b^15 + 7*b^14 + 8*b^13 - 3*b^12 - b^11 - 12*b^10 - 9*b^9 - 10*b^8 - 6*b^7 + 3*b^6 + 4*b^5 + 16*b^4 + 8*b^3 + 14*b^2 + 2*b - 3,?_⟩
    unfold z
    linear_combination (-4*b^21 - 9*b^20 - b^19 + b^18 + 2*b^17 - 4*b^16 - 7*b^15 - b^14 + 5*b^13 + 7*b^12 - 14*b^11 - 9*b^10 - 4*b^9 + 3*b^8 - 13*b^7 - 25*b^6 + 2*b^4 + 7*b^3 - 22*b^2 - 6*b + 5) * he
  refine ⟨hz.unit,b^3 + 1,1+b*(2*b^21 - 2*b^19 + 2*b^17 - b^15 - b^14 + b^13 + b^12 - b^10 + b^8 + b^7 - b^5 - b^4 + 2*b^3 + 2*b^2 - b - 2),?_,tail_not_dvd hb _⟩
  rw [IsUnit.unit_spec]
  unfold z
  linear_combination (-2*b^8 + 2*b^6 - 2*b^4 + b^2 + b - 1) * he

set_option maxRecDepth 4000 in
set_option maxHeartbeats 8000000 in
theorem generator5 (hb : Prime b) (he : b^23=2) :
    ∃ u : Rˣ, Gap b 5 (u:R) := by
  let z := (-2*b^22 - b^21 - b^20 + b^17 + 2*b^16 + 2*b^15 + 3*b^14 + 3*b^13 + 3*b^12 + 3*b^11 + 2*b^10 + 2*b^9 + b^8 - 2*b^5 - 3*b^4 - 4*b^3 - 5*b^2 - 4*b - 5 : R)
  have hz : IsUnit z := by
    refine isUnit_iff_exists_inv.mpr ⟨5*b^22 - 4*b^20 + 4*b^19 + 3*b^18 - 4*b^17 + 2*b^16 + 5*b^15 - 4*b^14 - b^13 + 7*b^12 - b^11 - 4*b^10 + 6*b^9 + 2*b^8 - 6*b^7 + 5*b^6 + 6*b^5 - 6*b^4 + 9*b^2 - 4*b - 3,?_⟩
    unfold z
    linear_combination (-10*b^21 - 5*b^20 + 3*b^19 - 4*b^18 - 6*b^17 + 6*b^16 + 7*b^15 - 2*b^14 + 12*b^13 + 19*b^12 + 4*b^11 + 11*b^10 + 22*b^9 + 10*b^8 + 7*b^7 + 19*b^6 + 12*b^5 - 5*b^4 + 2*b^3 + 7*b^2 - 16*b - 7) * he
  refine ⟨hz.unit,b^4 + b^2 + b + 1,1+b*(b^22 + b^21 + b^20 - b^17 - 2*b^16 - 3*b^15 - 3*b^14 - 4*b^13 - 3*b^12 - 3*b^11 - 2*b^10 - b^9 - b^8 + b^5 + 2*b^4 + 2*b^3 + 3*b^2 + 3*b + 3),?_,tail_not_dvd hb _⟩
  rw [IsUnit.unit_spec]
  unfold z
  linear_combination (-b^11 - b^10 - b^9 + b^6 + 2*b^5 + 3*b^4 + 3*b^3 + 4*b^2 + 3*b + 3) * he

set_option maxRecDepth 4000 in
set_option maxHeartbeats 8000000 in
theorem generator6 (hb : Prime b) (he : b^23=2) :
    ∃ u : Rˣ, Gap b 6 (u:R) := by
  let z := (-b^13 + b^12 + b^2 - 1 : R)
  have hz : IsUnit z := by
    refine isUnit_iff_exists_inv.mpr ⟨b^22 + b^21 + 2*b^20 + 2*b^19 + b^18 + b^17 + 2*b^16 + 2*b^15 + b^14 + b^13 + 2*b^12 + 2*b^11 + b^10 + 2*b^9 + 3*b^8 + 2*b^7 + b^6 + 2*b^5 + 3*b^4 + 2*b^3 + b^2 + 2*b + 3,?_⟩
    unfold z
    linear_combination (-b^12 - b^10 + b^8 - b^6 + b^4 - b^2 + b + 2) * he
  refine ⟨hz.unit,b^6 + b + 1,1+b*(-b^22 - b^16 - b^15 - b^10 - b^9),?_,tail_not_dvd hb _⟩
  rw [IsUnit.unit_spec]
  unfold z
  linear_combination (b^13 + b^7 + b^6 + b + 1) * he

set_option maxRecDepth 4000 in
set_option maxHeartbeats 8000000 in
theorem generator7 (hb : Prime b) (he : b^23=2) :
    ∃ u : Rˣ, Gap b 7 (u:R) := by
  let z := (b^22 - b^16 - b^15 - b^14 + b^12 + b^10 + 2*b^9 + b^8 - 2*b^6 - 2*b^5 - b^4 + b^2 + 1 : R)
  have hz : IsUnit z := by
    refine isUnit_iff_exists_inv.mpr ⟨7*b^22 - 8*b^21 - 5*b^20 + 9*b^19 + 5*b^18 - 10*b^17 - 3*b^16 + 11*b^15 + 3*b^14 - 12*b^13 - b^12 + 14*b^11 - b^10 - 14*b^9 + 4*b^8 + 14*b^7 - 5*b^6 - 14*b^5 + 8*b^4 + 14*b^3 - 9*b^2 - 14*b + 13,?_⟩
    unfold z
    linear_combination (7*b^21 - 8*b^20 - 5*b^19 + 9*b^18 + 5*b^17 - 10*b^16 - 10*b^15 + 12*b^14 + 9*b^13 - 8*b^12 - 3*b^11 + 2*b^10 + 9*b^9 + 3*b^8 - 16*b^7 - 7*b^6 + 6*b^5 + 7*b^4 - 2*b^2 + 7*b - 6) * he
  refine ⟨hz.unit,b^7 + b^6 + b^5 + b^4 + b^2 + b + 1,1+b*(-b^22 - b^21 - b^20 - b^19 - 2*b^18 - b^17 - b^16 - 2*b^15 - 3*b^14 - 4*b^13 - 3*b^12 - 2*b^11 - b^10 - b^9 - b^8 + b^6 - 1),?_,tail_not_dvd hb _⟩
  rw [IsUnit.unit_spec]
  unfold z
  linear_combination (b^15 + b^14 + b^13 + b^12 + 2*b^11 + b^10 + b^9 + 2*b^8 + 3*b^7 + 4*b^6 + 3*b^5 + 2*b^4 + b^3 + b^2 + b) * he

set_option maxRecDepth 4000 in
set_option maxHeartbeats 8000000 in
theorem generator8 (hb : Prime b) (he : b^23=2) :
    ∃ u : Rˣ, Gap b 8 (u:R) := by
  let z := (2*b^22 + 4*b^21 + 4*b^20 + 2*b^19 + 4*b^18 + 3*b^17 - b^16 + 2*b^15 + b^14 - 4*b^13 - 3*b^12 - 2*b^11 - 4*b^10 - 6*b^9 - 4*b^8 - 4*b^7 - 6*b^6 - 4*b^3 + 3*b^2 + 6*b + 3 : R)
  have hz : IsUnit z := by
    refine isUnit_iff_exists_inv.mpr ⟨2*b^22 + 27*b^21 - 55*b^20 + 72*b^19 - 82*b^18 + 75*b^17 - 57*b^16 + 28*b^15 + 10*b^14 - 44*b^13 + 78*b^12 - 96*b^11 + 101*b^10 - 90*b^9 + 59*b^8 - 22*b^7 - 27*b^6 + 70*b^5 - 105*b^4 + 126*b^3 - 121*b^2 + 102*b - 57,?_⟩
    unfold z
    linear_combination (4*b^21 + 62*b^20 + 6*b^19 + 36*b^18 - 34*b^17 + 114*b^16 - 139*b^15 + 64*b^14 + 53*b^13 - 159*b^12 + 130*b^11 - 127*b^10 + 106*b^9 - 115*b^8 - 9*b^7 + 69*b^6 - 221*b^5 + 165*b^4 - 93*b^3 - 39*b^2 + 18*b + 86) * he
  refine ⟨hz.unit,b^8 + b^7 + b^6 + b + 1,1+b*(b^22 - b^21 - b^19 - 3*b^18 - 2*b^17 - b^16 - 2*b^15 - 4*b^14 - 4*b^13 - 4*b^12 - 4*b^11 - 2*b^8 + b^7 + 2*b^6 + b^5 + 2*b^4 + 4*b^3 + 4*b^2 + 2*b + 4),?_,tail_not_dvd hb _⟩
  rw [IsUnit.unit_spec]
  unfold z
  linear_combination (-b^17 + b^16 + b^14 + 3*b^13 + 2*b^12 + b^11 + 2*b^10 + 4*b^9 + 4*b^8 + 4*b^7 + 4*b^6 + 2*b^3 - b^2 - 2*b - 1) * he

set_option maxRecDepth 4000 in
set_option maxHeartbeats 8000000 in
theorem generator10 (hb : Prime b) (he : b^23=2) :
    ∃ u : Rˣ, Gap b 10 (u:R) := by
  let z := (17*b^22 + 11*b^21 + 14*b^20 + 14*b^19 + 4*b^18 - 8*b^15 - 15*b^14 - 12*b^13 - 16*b^12 - 26*b^11 - 20*b^10 - 16*b^9 - 21*b^8 - 12*b^7 - b^6 - 2*b^5 + 3*b^4 + 18*b^3 + 21*b^2 + 18*b + 31 : R)
  have hz : IsUnit z := by
    refine isUnit_iff_exists_inv.mpr ⟨128*b^22 - 7*b^21 - 123*b^20 + 240*b^19 - 323*b^18 + 356*b^17 - 330*b^16 + 246*b^15 - 113*b^14 - 48*b^13 + 209*b^12 - 342*b^11 + 427*b^10 - 446*b^9 + 388*b^8 - 258*b^7 + 78*b^6 + 126*b^5 - 324*b^4 + 480*b^3 - 559*b^2 + 546*b - 441,?_⟩
    unfold z
    linear_combination (2176*b^21 + 1289*b^20 - 376*b^19 + 4421*b^18 - 4159*b^17 + 4109*b^16 - 3348*b^15 + 950*b^14 - 2007*b^13 - 2258*b^12 + 1528*b^11 - 7541*b^10 + 4006*b^9 - 6313*b^8 + 1238*b^7 - 2097*b^6 - 306*b^5 + 2319*b^4 - 4173*b^3 + 8381*b^2 - 4494*b + 6836) * he
  refine ⟨hz.unit,b^7 + b^4 + b^3 + b^2 + b + 1,1+b*(5*b^22 + 7*b^21 + 7*b^20 + 2*b^19 - 4*b^16 - 8*b^15 - 6*b^14 - 8*b^13 - 14*b^12 - 11*b^11 - 9*b^10 - 12*b^9 - 8*b^8 - 2*b^7 - 3*b^6 - b^5 + 7*b^4 + 9*b^3 + 8*b^2 + 15*b + 17),?_,tail_not_dvd hb _⟩
  rw [IsUnit.unit_spec]
  unfold z
  linear_combination (-5*b^21 - 7*b^20 - 7*b^19 - 2*b^18 + 4*b^15 + 8*b^14 + 6*b^13 + 8*b^12 + 14*b^11 + 11*b^10 + 9*b^9 + 12*b^8 + 8*b^7 + 2*b^6 + 3*b^5 + b^4 - 7*b^3 - 9*b^2 - 8*b - 15) * he

set_option maxRecDepth 4000 in
set_option maxHeartbeats 8000000 in
theorem generator11 (hb : Prime b) (he : b^23=2) :
    ∃ u : Rˣ, Gap b 11 (u:R) := by
  let z := (-1 : R)
  have hz : IsUnit z := by
    refine isUnit_iff_exists_inv.mpr ⟨-1,?_⟩
    unfold z
    linear_combination (0) * he
  refine ⟨hz.unit,1,1+b*(-b^22),?_,tail_not_dvd hb _⟩
  rw [IsUnit.unit_spec]
  unfold z
  linear_combination (b^23 + 1) * he

set_option maxRecDepth 4000 in
set_option maxHeartbeats 8000000 in
theorem generator13 (hb : Prime b) (he : b^23=2) :
    ∃ u : Rˣ, Gap b 13 (u:R) := by
  let z := (-10*b^22 + 10*b^21 - 3*b^20 - 6*b^19 + 7*b^18 - 4*b^17 + 3*b^16 + 2*b^15 - 10*b^14 + 10*b^13 - 2*b^12 - 4*b^11 + 9*b^10 - 18*b^9 + 20*b^8 - 10*b^7 + 2*b^6 - 5*b^4 + 6*b^3 + 7*b^2 - 20*b + 21 : R)
  have hz : IsUnit z := by
    refine isUnit_iff_exists_inv.mpr ⟨1513*b^22 + 1756*b^21 + 1486*b^20 + 752*b^19 - 254*b^18 - 1246*b^17 - 1925*b^16 - 2066*b^15 - 1594*b^14 - 614*b^13 + 613*b^12 + 1732*b^11 + 2397*b^10 + 2384*b^9 + 1653*b^8 + 376*b^7 - 1091*b^6 - 2320*b^5 - 2930*b^4 - 2694*b^3 - 1631*b^2 - 14*b + 1709,?_⟩
    unfold z
    linear_combination (-15130*b^21 - 2430*b^20 - 1839*b^19 - 7006*b^18 + 5657*b^17 + 4988*b^16 + 10957*b^15 + 14286*b^14 - 3415*b^13 + 3040*b^12 - 3167*b^11 - 13016*b^10 - 2285*b^9 - 25672*b^8 + 3876*b^7 + 806*b^6 + 9347*b^5 + 13848*b^4 + 6899*b^3 + 11004*b^2 + 17237*b - 17944) * he
  refine ⟨hz.unit,b^12 + b^10 + b^9 + b^8 + b^5 + b^2 + b + 1,1+b*(-2*b^22 + b^21 + b^20 - 6*b^19 + 5*b^18 - 6*b^17 + 4*b^16 - 3*b^15 - 4*b^14 + 2*b^13 - 4*b^12 + b^11 - 7*b^9 + 3*b^8 - 3*b^7 - 4*b^6 + b^5 - 11*b^4 + 9*b^3 - 6*b^2 - 1),?_,tail_not_dvd hb _⟩
  rw [IsUnit.unit_spec]
  unfold z
  linear_combination (2*b^27 - b^26 - b^25 + 6*b^24 - 5*b^23 + 6*b^22 - 4*b^21 + 3*b^20 + 4*b^19 - 2*b^18 + 4*b^17 - b^16 + 7*b^14 - 3*b^13 + 3*b^12 + 4*b^11 - b^10 + 11*b^9 - 9*b^8 + 6*b^7 + b^5 + 3*b^4 - 2*b^3 - 2*b^2 + 11*b - 10) * he

abbrev Code := Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool × Unit

theorem family_full (hb : Prime b) (he : b^23=2) : Family b 0 12 Code := by
  apply family_add (r:=0) (s:=1) hb (by decide) (by decide) (generator0 hb he)
  apply family_add (r:=1) (s:=2) hb (by decide) (by decide) (generator1 hb he)
  apply family_add (r:=2) (s:=3) hb (by decide) (by decide) (generator2 hb he)
  apply family_add (r:=3) (s:=4) hb (by decide) (by decide) (generator3 hb he)
  apply family_add (r:=4) (s:=5) hb (by decide) (by decide) (generator4 hb he)
  apply family_add (r:=5) (s:=6) hb (by decide) (by decide) (generator5 hb he)
  apply family_add (r:=6) (s:=7) hb (by decide) (by decide) (generator6 hb he)
  apply family_add (r:=7) (s:=8) hb (by decide) (by decide) (generator7 hb he)
  apply family_add (r:=8) (s:=10) hb (by decide) (by decide) (generator8 hb he)
  apply family_add (r:=10) (s:=11) hb (by decide) (by decide) (generator10 hb he)
  apply family_add (r:=11) (s:=13) hb (by decide) (by decide) (generator11 hb he)
  apply family_add (r:=13) (s:=14) hb (by decide) (by decide) (generator13 hb he)
  exact family_empty b

theorem delta_gap (hb : Prime b) (he : b^23=2) : Gap b 17 (delta b) := by
  refine ⟨1+b+b^12,1+b*(-b^22-1+b^10-b^11+b^12),?_,tail_not_dvd hb _⟩
  unfold delta
  linear_combination (b^35 - b^25 + b^24 - b^23 + b^13 + b^12 - 2*b^2 + b - 2)*he

end Fermat523.UnitCert
end

/- Integral and local identities for a unit certificate.
   Multiplying the power basis by the indicated powers of five
   clears the common denominator in the ring of integers. -/
noncomputable section
namespace Fermat523.D23
open NumberField

theorem scale_term (i j : ℕ) (h : 13*23 ≤ j*23 + 14*i) :
    (5:𝓞 K)^13 ∣ 5^j*lambda^i := by
  rw [← Ideal.span_singleton_dvd_span_singleton_iff_dvd,
    ← UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide : 23 ≠ 0),
    Ideal.span_singleton_pow,Ideal.span_singleton_pow,
    Ideal.span_singleton_dvd_span_singleton_iff_dvd]
  rw [mul_pow,←pow_mul,←pow_mul,←pow_mul,mul_comm i,pow_mul lambda,lambda_pow,mul_pow,
    ←pow_mul,mul_left_comm,←pow_add]
  exact dvd_mul_of_dvd_right (pow_dvd_pow _ h) _

def BasisGap (r : ℕ) : Prop :=
  ∃ u : (𝓞 K)ˣ, ∀ {D : Type} [CommRing D] (φ : 𝓞 K →+* D),
    Prime (φ lambda) → IsUnit (5:D) → Gap (φ lambda) r (φ u.val)

theorem from_row {r : ℕ} (a c x t k : 𝓞 K)
    (ha : (5:𝓞 K)^13 ∣ a) (hc : (5:𝓞 K)^13 ∣ c)
    (hinv : a*c=5^26)
    (hg : 5^41*a=x^2+lambda^(2*r+1)*(1+2*k+lambda*t)) : BasisGap r := by
  obtain ⟨u,hu⟩ := ha
  obtain ⟨w,hw⟩ := hc
  have hi : u*w=1 := by
    apply mul_left_cancel₀ (by norm_num : (5:𝓞 K)^26 ≠ 0)
    rw [hu,hw] at hinv
    linear_combination hinv
  refine ⟨⟨u,w,hi,by rw [mul_comm,hi]⟩,?_⟩
  intro D inst φ hp h5
  change Gap (φ lambda) r (φ u)
  have hd : φ lambda ∣ (2:D) := by
    apply (h5.pow 14).dvd_mul_right.mp
    rw [←show φ lambda ^ 23 = 2 * 5^14 by rw [←map_pow,lambda_pow,map_mul,map_pow,map_ofNat,map_ofNat]]
    exact dvd_pow_self _ (by decide)
  have hh : Gap (φ lambda) r (φ u * ((5:D)^27)^2) := by
    refine ⟨φ x,1+2*φ k+φ lambda*φ t,?_,?_⟩
    · have he := congrArg φ hg
      rw [hu] at he
      simp only [map_mul,map_pow,map_add,map_one,map_ofNat] at he
      linear_combination he
    · intro h
      apply hp.not_isUnit
      apply isUnit_of_dvd_one
      have h' := dvd_sub h (dvd_mul_right (φ lambda) (φ t))
      rw [add_sub_cancel_right] at h'
      simpa only [add_sub_cancel_right] using dvd_sub h' (dvd_mul_of_dvd_left hd (φ k))
  obtain ⟨v,hv⟩ := (h5.pow 27).exists_right_inv
  have hn : ¬φ lambda ∣ v := fun h =>
    hp.not_isUnit (isUnit_of_dvd_one (hv ▸ dvd_mul_of_dvd_right h ((5:D)^27)))
  have H := hh.mul_square hp hn
  rwa [mul_assoc,←mul_pow,hv,one_pow,mul_one] at H

end Fermat523.D23
end

/- The powers of five clear denominators in the two integral vectors.
   The first identity proves the inverse and the second determines the local gap. -/
namespace Fermat523.D23
open NumberField

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 6000 in
theorem row0 : BasisGap 0 := by
  let l := lambda
  have he : l^23 = 2*5^14 := lambda_pow
  refine from_row
    ((-17619)*(5^13*l^0) + (6197)*(5^13*l^1) + (49307)*(5^12*l^2) + (1359)*(5^12*l^3) + (-2904)*(5^11*l^4) + (51378)*(5^10*l^5) + (5252)*(5^10*l^6) + (-19531)*(5^9*l^7) + (5475)*(5^9*l^8) + (7034)*(5^8*l^9) + (-38170)*(5^7*l^10) + (-3892)*(5^7*l^11) + (7714)*(5^6*l^12) + (-9323)*(5^6*l^13) + (-14077)*(5^5*l^14) + (10052)*(5^4*l^15) + (-6279)*(5^4*l^16) + (-19877)*(5^3*l^17) + (3118)*(5^3*l^18) + (2523)*(5^2*l^19) + (-17962)*(5^1*l^20) + (4076)*(5^1*l^21) + (14736)*(5^0*l^22))
    ((-170319)*(5^13*l^0) + (45833)*(5^13*l^1) + (-57810)*(5^12*l^2) + (14058)*(5^12*l^3) + (-18479)*(5^11*l^4) + (31287)*(5^10*l^5) + (-13522)*(5^10*l^6) + (30709)*(5^9*l^7) + (-12738)*(5^9*l^8) + (22602)*(5^8*l^9) + (-31581)*(5^7*l^10) + (4754)*(5^7*l^11) + (8927)*(5^6*l^12) + (-11208)*(5^6*l^13) + (36772)*(5^5*l^14) + (-97569)*(5^4*l^15) + (45744)*(5^4*l^16) + (-97635)*(5^3*l^17) + (38456)*(5^3*l^18) + (-70468)*(5^2*l^19) + (120865)*(5^1*l^20) + (-39002)*(5^1*l^21) + (59375)*(5^0*l^22))
    ((7450580596923828125))
    ((547417666751925935386680066585540771484375) + (15087930904655877384357154369354248046875)*l^1 + (-6448175327022909186780452728271484375000)*l^2 + (22816415423676517093554139137268066406250)*l^3 + (2332356530132528860121965408325195312500)*l^4 + (-1734701271516314591281116008758544921875)*l^5 + (486277684785818564705550670623779296875)*l^6 + (124948940083413617685437202453613281250)*l^7 + (-135607081119815120473504066467285156250)*l^8 + (-13827161637891549617052078247070312500)*l^9 + (5481126663653412833809852600097656250)*l^10 + (-6624389925491414032876491546630859375)*l^11 + (-2000462018258986063301563262939453125)*l^12 + (285695023194421082735061645507812500)*l^13 + (-178459913513506762683391571044921875)*l^14 + (-112987663669628091156482696533203125)*l^15 + (17723778000799939036369323730468750)*l^16 + (2868318915716372430324554443359375)*l^17 + (-4084085958311334252357482910156250)*l^18 + (926775101106613874435424804687500)*l^19 + (670115696266293525695800781250000)*l^20 + (-80126483226194977760314941406250)*l^21)
    (172001302090052377025131136178970336914062) ?_ ?_ ?_ ?_
  · repeat' first | apply dvd_add | exact dvd_mul_of_dvd_right (scale_term _ _ (by decide)) _
  · repeat' first | apply dvd_add | exact dvd_mul_of_dvd_right (scale_term _ _ (by decide)) _
  · linear_combination ((-366314753417968750) + (227416805419921875)*l^1 + (145488990185546875)*l^2 + (-34728704541015625)*l^3 + (6265758925781250)*l^4 + (7291984501953125)*l^5 + (-1215510195312500)*l^6 + (-354072830468750)*l^7 + (305628858203125)*l^8 + (-44687824765625)*l^9 + (-37509671250000)*l^10 + (4833027421875)*l^11 + (980598853125)*l^12 + (-2844892884375)*l^13 + (33502381875)*l^14 + (116793804375)*l^15 + (-109070690500)*l^16 + (-8500771750)*l^17 + (7614658525)*l^18 + (-401439350)*l^19 + (-1663604860)*l^20 + (874950000)*l^21) * he
  · change _ = _ + l^(2*0+1)*(1+2*(172001302090052377025131136178970336914062)+l*_)
    linear_combination ((80126483226194977760314941406250)) * he

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 6000 in
theorem row1 : BasisGap 1 := by
  let l := lambda
  have he : l^23 = 2*5^14 := lambda_pow
  refine from_row
    ((-32589)*(5^13*l^0) + (-6596)*(5^13*l^1) + (-1489)*(5^12*l^2) + (6431)*(5^12*l^3) + (11979)*(5^11*l^4) + (16030)*(5^10*l^5) + (-1627)*(5^10*l^6) + (-14224)*(5^9*l^7) + (-5274)*(5^9*l^8) + (-6419)*(5^8*l^9) + (8518)*(5^7*l^10) + (5703)*(5^7*l^11) + (13131)*(5^6*l^12) + (1474)*(5^6*l^13) + (-3826)*(5^5*l^14) + (-14086)*(5^4*l^15) + (-5480)*(5^4*l^16) + (-1216)*(5^3*l^17) + (1634)*(5^3*l^18) + (7565)*(5^2*l^19) + (9141)*(5^1*l^20) + (556)*(5^1*l^21) + (-5401)*(5^0*l^22))
    ((-25359)*(5^13*l^0) + (9328)*(5^13*l^1) + (38147)*(5^12*l^2) + (8657)*(5^12*l^3) + (-7070)*(5^11*l^4) + (-33700)*(5^10*l^5) + (-4117)*(5^10*l^6) + (19979)*(5^9*l^7) + (11088)*(5^9*l^8) + (8330)*(5^8*l^9) + (-17358)*(5^7*l^10) + (-9343)*(5^7*l^11) + (-515)*(5^6*l^12) + (7351)*(5^6*l^13) + (15080)*(5^5*l^14) + (5261)*(5^4*l^15) + (-6639)*(5^4*l^16) + (-11698)*(5^3*l^17) + (1541)*(5^3*l^18) + (12287)*(5^2*l^19) + (19008)*(5^1*l^20) + (-505)*(5^1*l^21) + (-11108)*(5^0*l^22))
    ((7450580596923828125) + (7450580596923828125)*l^1)
    ((26598723223969500395469367504119873046875) + (7118750033896503737196326255798339843750)*l^1 + (-722533144426051876507699489593505859375)*l^2 + (-1263344984181458130478858947753906250000)*l^3 + (-468425298549846047535538673400878906250)*l^4 + (-114024345521102077327668666839599609375)*l^5 + (30262015116022666916251182556152343750)*l^6 + (20261126110199256800115108489990234375)*l^7 + (9330136663265875540673732757568359375)*l^8 + (1047339992510387673974037170410156250)*l^9 + (-543707301403628662228584289550781250)*l^10 + (-400348199036670848727226257324218750)*l^11 + (-155750967678613960742950439453125000)*l^12 + (-6912159733474254608154296875000000)*l^13 + (9288214641856029629707336425781250)*l^14 + (8600409273640252649784088134765625)*l^15 + (2078422767226584255695343017578125)*l^16 + (126419763546437025070190429687500)*l^17 + (-245609044213779270648956298828125)*l^18 + (-148202161653898656368255615234375)*l^19 + (-30004230211488902568817138671875)*l^20 + (-1358785084448754787445068359375)*l^21)
    (35699221356821908557321876287460327148437) ?_ ?_ ?_ ?_
  · repeat' first | apply dvd_add | exact dvd_mul_of_dvd_right (scale_term _ _ (by decide)) _
  · repeat' first | apply dvd_add | exact dvd_mul_of_dvd_right (scale_term _ _ (by decide)) _
  · linear_combination ((-100881890869140625) + (16689725097656250)*l^1 + (36939708789062500)*l^2 + (17351408837890625)*l^3 + (565127607421875)*l^4 + (-2583768662109375)*l^5 + (-1262790062500000)*l^6 + (-141085359375000)*l^7 + (138798026953125)*l^8 + (78614509296875)*l^9 + (15745824765625)*l^10 + (-4324320468750)*l^11 + (-3566182709375)*l^12 + (-889395803125)*l^13 + (95038235000)*l^14 + (143084736875)*l^15 + (41619667875)*l^16 + (1411032450)*l^17 + (-3611046600)*l^18 + (-1028021680)*l^19 + (-17242715)*l^20 + (59994308)*l^21) * he
  · change _ = _ + l^(2*1+1)*(1+2*(35699221356821908557321876287460327148437)+l*_)
    linear_combination ((148202161653898656368255615234375) + (30004230211488902568817138671875)*l^1 + (1358785084448754787445068359375)*l^2) * he

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 6000 in
theorem row2 : BasisGap 2 := by
  let l := lambda
  have he : l^23 = 2*5^14 := lambda_pow
  refine from_row
    ((318539)*(5^13*l^0) + (-138580)*(5^13*l^1) + (251623)*(5^12*l^2) + (-76202)*(5^12*l^3) + (87674)*(5^11*l^4) + (-40145)*(5^10*l^5) + (-31366)*(5^10*l^6) + (131388)*(5^9*l^7) + (-66994)*(5^9*l^8) + (136687)*(5^8*l^9) + (-234465)*(5^7*l^10) + (65976)*(5^7*l^11) + (-64892)*(5^6*l^12) + (-414)*(5^6*l^13) + (44448)*(5^5*l^14) + (-147188)*(5^4*l^15) + (68854)*(5^4*l^16) + (-132402)*(5^3*l^17) + (42796)*(5^3*l^18) + (-55134)*(5^2*l^19) + (42197)*(5^1*l^20) + (8374)*(5^1*l^21) + (-55982)*(5^0*l^22))
    ((-1111401)*(5^13*l^0) + (486130)*(5^13*l^1) + (616637)*(5^12*l^2) + (-353240)*(5^12*l^3) + (-321347)*(5^11*l^4) + (1251875)*(5^10*l^5) + (150973)*(5^10*l^6) + (-868206)*(5^9*l^7) + (-57005)*(5^9*l^8) + (590254)*(5^8*l^9) + (42395)*(5^7*l^10) + (-393766)*(5^7*l^11) + (69746)*(5^6*l^12) + (257818)*(5^6*l^13) + (-110370)*(5^5*l^14) + (-827947)*(5^4*l^15) + (114405)*(5^4*l^16) + (520942)*(5^3*l^17) + (-101816)*(5^3*l^18) + (-320355)*(5^2*l^19) + (417433)*(5^1*l^20) + (191816)*(5^1*l^21) + (-324668)*(5^0*l^22))
    ((7450580596923828125) + (7450580596923828125)*l^1)
    ((-13929302156157064018771052360534667968750) + (11669598620756005402654409408569335937500)*l^1 + (-5950262504939018981531262397766113281250)*l^2 + (2428048873071020352654159069061279296875)*l^3 + (-832987012699959450401365756988525390625)*l^4 + (234393837672541849315166473388671875000)*l^5 + (-46108539208944421261548995971679687500)*l^6 + (-294164692604681476950645446777343750)*l^7 + (6316440703812986612319946289062500000)*l^8 + (-4183334567642305046319961547851562500)*l^9 + (1956948381121037527918815612792968750)*l^10 + (-752618234400870278477668762207031250)*l^11 + (243267095356713980436325073242187500)*l^12 + (-62680101109435781836509704589843750)*l^13 + (9594486982678063213825225830078125)*l^14 + (1904027158161625266075134277343750)*l^15 + (-2545766619732603430747985839843750)*l^16 + (1448543116566725075244903564453125)*l^17 + (-630197973805479705333709716796875)*l^18 + (228845237870700657367706298828125)*l^19 + (-69305315264500677585601806640625)*l^20 + (15947807696647942066192626953125)*l^21)
    (-8913980664715381863061338663101196289063) ?_ ?_ ?_ ?_
  · repeat' first | apply dvd_add | exact dvd_mul_of_dvd_right (scale_term _ _ (by decide)) _
  · repeat' first | apply dvd_add | exact dvd_mul_of_dvd_right (scale_term _ _ (by decide)) _
  · linear_combination ((43215889055175781250) + (-37703773760986328125)*l^1 + (10255629821289062500)*l^2 + (-220659086230468750)*l^3 + (-72739908417968750)*l^4 + (-195110295117187500)*l^5 + (2203931230468750)*l^6 + (67499791560937500)*l^7 + (-29247075396093750)*l^8 + (4068104563593750)*l^9 + (-657239527031250)*l^10 + (854894710187500)*l^11 + (-290050151634375)*l^12 + (-56066978565625)*l^13 + (56997045960000)*l^14 + (-11601987137500)*l^15 + (1759037286875)*l^16 + (-2241247558725)*l^17 + (1185600070400)*l^18 + (-145187069410)*l^19 + (-67285065720)*l^20 + (18175563976)*l^21) * he
  · change _ = _ + l^(2*2+1)*(1+2*(-8913980664715381863061338663101196289063)+l*_)
    linear_combination ((-1448543116566725075244903564453125) + (630197973805479705333709716796875)*l^1 + (-228845237870700657367706298828125)*l^2 + (69305315264500677585601806640625)*l^3 + (-15947807696647942066192626953125)*l^4) * he

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 6000 in
theorem row3 : BasisGap 3 := by
  let l := lambda
  have he : l^23 = 2*5^14 := lambda_pow
  refine from_row
    ((-5481)*(5^13*l^0) + (11680)*(5^13*l^1) + (-35439)*(5^12*l^2) + (16026)*(5^12*l^3) + (-29853)*(5^11*l^4) + (46554)*(5^10*l^5) + (-11377)*(5^10*l^6) + (7135)*(5^9*l^7) + (2848)*(5^9*l^8) + (-14201)*(5^8*l^9) + (37795)*(5^7*l^10) + (-15913)*(5^7*l^11) + (28114)*(5^6*l^12) + (-8197)*(5^6*l^13) + (8693)*(5^5*l^14) + (-2094)*(5^4*l^15) + (-4413)*(5^4*l^16) + (16208)*(5^3*l^17) + (-7880)*(5^3*l^18) + (15522)*(5^2*l^19) + (-25854)*(5^1*l^20) + (6994)*(5^1*l^21) + (-6100)*(5^0*l^22))
    ((18019959)*(5^13*l^0) + (7584616)*(5^13*l^1) + (1244089)*(5^12*l^2) + (-4791480)*(5^12*l^3) + (-8552810)*(5^11*l^4) + (1040096)*(5^10*l^5) + (6195662)*(5^10*l^6) + (9412815)*(5^9*l^7) + (-869963)*(5^9*l^8) + (-7832937)*(5^8*l^9) + (-10070426)*(5^7*l^10) + (1780702)*(5^7*l^11) + (9695930)*(5^6*l^12) + (2072514)*(5^6*l^13) + (-2998257)*(5^5*l^14) + (-11784575)*(5^4*l^15) + (-2022207)*(5^4*l^16) + (4570395)*(5^3*l^17) + (2811894)*(5^3*l^18) + (1807462)*(5^2*l^19) + (-6560190)*(5^1*l^20) + (-3297097)*(5^1*l^21) + (-1369282)*(5^0*l^22))
    ((7450580596923828125) + (7450580596923828125)*l^1 + (7450580596923828125)*l^2 + (7450580596923828125)*l^3)
    ((252953213930595666170120239257812500000) + (-252260434763229568488895893096923828125)*l^1 + (134274813490264932624995708465576171875)*l^2 + (-56534332770752371288836002349853515625)*l^3 + (19976198473159456625580787658691406250)*l^4 + (-5824318805025541223585605621337890625)*l^5 + (1235349600392510183155536651611328125)*l^6 + (-59515059547265991568565368652343750)*l^7 + (-125425003716372884809970855712890625)*l^8 + (92131813289597630500793457031250000)*l^9 + (-44792614062316715717315673828125000)*l^10 + (17646470951149240136146545410156250)*l^11 + (-5878519004909321665763854980468750)*l^12 + (1590251486049965023994445800781250)*l^13 + (-277395884040743112564086914062500)*l^14 + (-24929249775595963001251220703125)*l^15 + (53105395636521279811859130859375)*l^16 + (-32245225156657397747039794921875)*l^17 + (14557372196577489376068115234375)*l^18 + (-5443871486932039260864257812500)*l^19 + (1684529706835746765136718750000)*l^20 + (-418440322391688823699951171875)*l^21)
    (316857651228019676636904478073120117187) ?_ ?_ ?_ ?_
  · repeat' first | apply dvd_add | exact dvd_mul_of_dvd_right (scale_term _ _ (by decide)) _
  · repeat' first | apply dvd_add | exact dvd_mul_of_dvd_right (scale_term _ _ (by decide)) _
  · linear_combination ((12056566806640625000) + (-20617900491210937500)*l^1 + (4943520615478515625)*l^2 + (-1484123972412109375)*l^3 + (1011856964882812500)*l^4 + (-146790765664062500)*l^5 + (-8098622902343750)*l^6 + (-11382324639062500)*l^7 + (-6905862134765625)*l^8 + (5494920310937500)*l^9 + (-825036336953125)*l^10 + (554028922765625)*l^11 + (-268301219546875)*l^12 + (4842664925000)*l^13 + (-429006741875)*l^14 + (2471945942500)*l^15 + (3700928887000)*l^16 + (-1372166399250)*l^17 + (177041589350)*l^18 + (-199404531310)*l^19 + (52677666960)*l^20 + (8352620200)*l^21) * he
  · change _ = _ + l^(2*3+1)*(1+2*(316857651228019676636904478073120117187)+l*_)
    linear_combination ((24929249775595963001251220703125) + (-53105395636521279811859130859375)*l^1 + (32245225156657397747039794921875)*l^2 + (-14557372196577489376068115234375)*l^3 + (5443871486932039260864257812500)*l^4 + (-1684529706835746765136718750000)*l^5 + (418440322391688823699951171875)*l^6) * he

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 6000 in
theorem row4 : BasisGap 4 := by
  let l := lambda
  have he : l^23 = 2*5^14 := lambda_pow
  refine from_row
    ((87323429)*(5^13*l^0) + (-33137120)*(5^13*l^1) + (11681513)*(5^12*l^2) + (17081878)*(5^12*l^3) + (-43626102)*(5^11*l^4) + (34984508)*(5^10*l^5) + (14249819)*(5^10*l^6) + (-53146364)*(5^9*l^7) + (12874678)*(5^9*l^8) + (8215441)*(5^8*l^9) + (-59983455)*(5^7*l^10) + (19750144)*(5^7*l^11) + (-1696630)*(5^6*l^12) + (-12396412)*(5^6*l^13) + (27166651)*(5^5*l^14) + (-15953161)*(5^4*l^15) + (-11327359)*(5^4*l^16) + (34381507)*(5^3*l^17) + (-6930366)*(5^3*l^18) + (-8255341)*(5^2*l^19) + (40337290)*(5^1*l^20) + (-11468470)*(5^1*l^21) + (-2669773)*(5^0*l^22))
    ((-15275387711)*(5^13*l^0) + (-5266433088)*(5^13*l^1) + (-6256830505)*(5^12*l^2) + (-400237986)*(5^12*l^3) + (2905503523)*(5^11*l^4) + (10372414282)*(5^10*l^5) + (4528752998)*(5^10*l^6) + (7214182492)*(5^9*l^7) + (1485686505)*(5^9*l^8) + (-162217473)*(5^8*l^9) + (-5434779039)*(5^7*l^10) + (-3275361506)*(5^7*l^11) + (-6589058314)*(5^6*l^12) + (-1928308049)*(5^6*l^13) + (-1630106171)*(5^5*l^14) + (1324126759)*(5^4*l^15) + (1905847060)*(5^4*l^16) + (5053644804)*(5^3*l^17) + (1881336828)*(5^3*l^18) + (2502519698)*(5^2*l^19) + (1547564745)*(5^1*l^20) + (-697191783)*(5^1*l^21) + (-3196858554)*(5^0*l^22))
    ((7450580596923828125) + (7450580596923828125)*l^1 + (7450580596923828125)*l^3)
    ((-213104041080214301473461091518402099609375) + (70166606747079640626907348632812500000000)*l^1 + (-1205528121772658778354525566101074218750)*l^2 + (-8808180496089335065335035324096679687500)*l^3 + (3860613304595972294919192790985107421875)*l^4 + (-453416106438453425653278827667236328125)*l^5 + (-321942906111871707253158092498779296875)*l^6 + (195436240346680278889834880828857421875)*l^7 + (-39394569739670259878039360046386718750)*l^8 + (-9385236126036033965647220611572265625)*l^9 + (9171637884719530120491981506347656250)*l^10 + (-2607628175610443577170372009277343750)*l^11 + (-121407219921820797026157379150390625)*l^12 + (397100975533248856663703918457031250)*l^13 + (-150690184455015696585178375244140625)*l^14 + (10624269634718075394630432128906250)*l^15 + (15535868442384526133537292480468750)*l^16 + (-7935550820548087358474731445312500)*l^17 + (1272728986805304884910583496093750)*l^18 + (518400847795419394969940185546875)*l^19 + (-386690691811963915824890136718750)*l^20 + (93675611424259841442108154296875)*l^21)
    (72967774045196165388915687799453735351562) ?_ ?_ ?_ ?_
  · repeat' first | apply dvd_add | exact dvd_mul_of_dvd_right (scale_term _ _ (by decide)) _
  · repeat' first | apply dvd_add | exact dvd_mul_of_dvd_right (scale_term _ _ (by decide)) _
  · linear_combination ((162829496365842409667968750) + (-5651777317225777343750000)*l^1 + (-3607533973404404589843750)*l^2 + (3663794578926557519531250)*l^3 + (-2263406930751582539062500)*l^4 + (-469681148869113115234375)*l^5 + (75627984046786564453125)*l^6 + (-108194428517429622656250)*l^7 + (5064363490188804687500)*l^8 + (11742696912476996171875)*l^9 + (-1881091240094884921875)*l^10 + (1615532658087572625000)*l^11 + (560250566899907578125)*l^12 + (-150260202811517846875)*l^13 + (43969694995169229375)*l^14 + (-3937879275914326875)*l^15 + (-14869626852429738125)*l^16 + (834131871857484125)*l^17 + (-654025725430746500)*l^18 + (-465528209578607475)*l^19 + (192622101094338195)*l^20 + (8534886652288242)*l^21) * he
  · change _ = _ + l^(2*4+1)*(1+2*(72967774045196165388915687799453735351562)+l*_)
    linear_combination ((-397100975533248856663703918457031250) + (150690184455015696585178375244140625)*l^1 + (-10624269634718075394630432128906250)*l^2 + (-15535868442384526133537292480468750)*l^3 + (7935550820548087358474731445312500)*l^4 + (-1272728986805304884910583496093750)*l^5 + (-518400847795419394969940185546875)*l^6 + (386690691811963915824890136718750)*l^7 + (-93675611424259841442108154296875)*l^8) * he

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 6000 in
theorem row5 : BasisGap 5 := by
  let l := lambda
  have he : l^23 = 2*5^14 := lambda_pow
  refine from_row
    ((-6668205637559)*(5^13*l^0) + (770360425692)*(5^13*l^1) + (1850647790989)*(5^12*l^2) + (-1747902600828)*(5^12*l^3) + (4612346371029)*(5^11*l^4) + (-9612332058818)*(5^10*l^5) + (3363099323536)*(5^10*l^6) + (-4859009614992)*(5^9*l^7) + (1015540340168)*(5^9*l^8) + (-169074704612)*(5^8*l^9) + (-2804370470726)*(5^7*l^10) + (1986262361669)*(5^7*l^11) + (-4775945351108)*(5^6*l^12) + (1873630966518)*(5^6*l^13) + (-3091367643841)*(5^5*l^14) + (4113085109103)*(5^4*l^15) + (-697370092769)*(5^4*l^16) + (-399083230842)*(5^3*l^17) + (729434592858)*(5^3*l^18) + (-2172480096578)*(5^2*l^19) + (4838922141121)*(5^1*l^20) + (-1792151814038)*(5^1*l^21) + (2777329516297)*(5^0*l^22))
    ((59818910971)*(5^13*l^0) + (-1043084286)*(5^13*l^1) + (-42942894325)*(5^12*l^2) + (-26043719328)*(5^12*l^3) + (-52571771112)*(5^11*l^4) + (-77222887022)*(5^10*l^5) + (-13185036067)*(5^10*l^6) + (10204239730)*(5^9*l^7) + (15099702937)*(5^9*l^8) + (40223851992)*(5^8*l^9) + (75101384520)*(5^7*l^10) + (20063720991)*(5^7*l^11) + (12621898819)*(5^6*l^12) + (-5455629062)*(5^6*l^13) + (-25359381068)*(5^5*l^14) + (-60838964640)*(5^4*l^15) + (-21046221943)*(5^4*l^16) + (-25134844152)*(5^3*l^17) + (-1680410358)*(5^3*l^18) + (11447386297)*(5^2*l^19) + (41201303395)*(5^1*l^20) + (18051290240)*(5^1*l^21) + (28848214672)*(5^0*l^22))
    ((7450580596923828125) + (7450580596923828125)*l^1 + (7450580596923828125)*l^2)
    ((-3393513275617010549467522650957107543945312500) + (1331294872754540392634226009249687194824218750)*l^1 + (-439309764579007833162904717028141021728515625)*l^2 + (116900909833447030905517749488353729248046875)*l^3 + (-19820450142134404813987202942371368408203125)*l^4 + (-2268525525107634166488423943519592285156250)*l^5 + (4146355609339025249937549233436584472656250)*l^6 + (-2469823921931038057664409279823303222656250)*l^7 + (1100243512410315815941430628299713134765625)*l^8 + (-407488144910075789084658026695251464843750)*l^9 + (126298324007484552566893398761749267578125)*l^10 + (-30323488488465955015271902084350585937500)*l^11 + (3503193628102962975390255451202392578125)*l^12 + (1683154360738626564852893352508544921875)*l^13 + (-1589708154677282436750829219818115234375)*l^14 + (838980917433946160599589347839355468750)*l^15 + (-349694603167081368155777454376220703125)*l^16 + (122348840651684440672397613525390625000)*l^17 + (-35353948005591519176959991455078125000)*l^18 + (7389028470555786043405532836914062500)*l^19 + (-246036076877498999238014221191406250)*l^20 + (-816179227178799919784069061279296875)*l^21)
    (3528310730994022037521062884479761123657226562) ?_ ?_ ?_ ?_
  · repeat' first | apply dvd_add | exact dvd_mul_of_dvd_right (scale_term _ _ (by decide)) _
  · repeat' first | apply dvd_add | exact dvd_mul_of_dvd_right (scale_term _ _ (by decide)) _
  · linear_combination ((48691992110530043305638427734375) + (-6474319120655006514258544921875)*l^1 + (-9595655058738677138999853515625)*l^2 + (-832406201140371065908447265625)*l^3 + (-2225554394831879857844248046875)*l^4 + (148731747912459150003349609375)*l^5 + (-167856031369709906754257812500)*l^6 + (58266281750455759846755859375)*l^7 + (10350085772228625591401171875)*l^8 + (6698220941300203565910625000)*l^9 + (3853942518982289622842812500)*l^10 + (-256599612135184165106890625)*l^11 + (369269344163437719339937500)*l^12 + (-196870267644930083981887500)*l^13 + (-1706956673443151466703750)*l^14 + (-27297265029098469973885625)*l^15 + (-4317831717927619945590125)*l^16 + (-435213824588405443324625)*l^17 + (-434230273788984217754425)*l^18 + (461352989951407793550135)*l^19 + (-7829995326932450621280)*l^20 + (80120998101017778509584)*l^21) * he
  · change _ = _ + l^(2*5+1)*(1+2*(3528310730994022037521062884479761123657226562)+l*_)
    linear_combination ((30323488488465955015271902084350585937500) + (-3503193628102962975390255451202392578125)*l^1 + (-1683154360738626564852893352508544921875)*l^2 + (1589708154677282436750829219818115234375)*l^3 + (-838980917433946160599589347839355468750)*l^4 + (349694603167081368155777454376220703125)*l^5 + (-122348840651684440672397613525390625000)*l^6 + (35353948005591519176959991455078125000)*l^7 + (-7389028470555786043405532836914062500)*l^8 + (246036076877498999238014221191406250)*l^9 + (816179227178799919784069061279296875)*l^10) * he

end Fermat523.D23

/- The powers of five clear denominators in the two integral vectors.
   The first identity proves the inverse and the second determines the local gap. -/
namespace Fermat523.D23
open NumberField

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 6000 in
theorem row6 : BasisGap 6 := by
  let l := lambda
  have he : l^23 = 2*5^14 := lambda_pow
  refine from_row
    ((390819)*(5^13*l^0) + (-102002)*(5^13*l^1) + (235127)*(5^12*l^2) + (-104246)*(5^12*l^3) + (72231)*(5^11*l^4) + (255398)*(5^10*l^5) + (-158245)*(5^10*l^6) + (228192)*(5^9*l^7) + (-60861)*(5^9*l^8) + (123134)*(5^8*l^9) + (-258548)*(5^7*l^10) + (76170)*(5^7*l^11) + (-12849)*(5^6*l^12) + (-59843)*(5^6*l^13) + (163149)*(5^5*l^14) + (-211933)*(5^4*l^15) + (47297)*(5^4*l^16) + (-124624)*(5^3*l^17) + (57548)*(5^3*l^18) + (-53050)*(5^2*l^19) + (-69870)*(5^1*l^20) + (67893)*(5^1*l^21) + (-139680)*(5^0*l^22))
    ((-76088468801)*(5^13*l^0) + (-25577120800)*(5^13*l^1) + (-29122695821)*(5^12*l^2) + (-1157792194)*(5^12*l^3) + (15720579448)*(5^11*l^4) + (52773237482)*(5^10*l^5) + (22420987628)*(5^10*l^6) + (34769725616)*(5^9*l^7) + (6767380448)*(5^9*l^8) + (-2007254276)*(5^8*l^9) + (-28700229111)*(5^7*l^10) + (-16534577892)*(5^7*l^11) + (-32421440592)*(5^6*l^12) + (-9211427289)*(5^6*l^13) + (-7158230687)*(5^5*l^14) + (8280414479)*(5^4*l^15) + (9904575156)*(5^4*l^16) + (25334539351)*(5^3*l^17) + (9199049371)*(5^3*l^18) + (11822169349)*(5^2*l^19) + (6277555084)*(5^1*l^20) + (-3936676899)*(5^1*l^21) + (-16418789967)*(5^0*l^22))
    ((7450580596923828125) + (7450580596923828125)*l^1 + (7450580596923828125)*l^2 + (7450580596923828125)*l^3 + (7450580596923828125)*l^4 + (7450580596923828125)*l^6)
    ((23184867359304917044937610626220703125) + (-6023498144713812507688999176025390625)*l^1 + (1344261590929818339645862579345703125)*l^2 + (-708405423210933804512023925781250000)*l^3 + (327122506860177963972091674804687500)*l^4 + (-60310867411317303776741027832031250)*l^5 + (-15886598703218623995780944824218750)*l^6 + (15437080946867354214191436767578125)*l^7 + (-6351910997182130813598632812500000)*l^8 + (1777234501787461340427398681640625)*l^9 + (-463860487798228859901428222656250)*l^10 + (213833118323236703872680664062500)*l^11 + (-94829374575056135654449462890625)*l^12 + (13116004993207752704620361328125)*l^13 + (9273135219700634479522705078125)*l^14 + (-5779656930826604366302490234375)*l^15 + (1642125425860285758972167968750)*l^16 + (-456464476883411407470703125000)*l^17 + (170088605955243110656738281250)*l^18 + (-84342318587005138397216796875)*l^19 + (22168387658894062042236328125)*l^20 + (-5295383743941783905029296875)*l^21)
    (-21260504468045837711542844772338867188) ?_ ?_ ?_ ?_
  · repeat' first | apply dvd_add | exact dvd_mul_of_dvd_right (scale_term _ _ (by decide)) _
  · repeat' first | apply dvd_add | exact dvd_mul_of_dvd_right (scale_term _ _ (by decide)) _
  · linear_combination ((3629982823283449707031250) + (272808688878857177734375)*l^1 + (396180880923635888671875)*l^2 + (-108304025096538134765625)*l^3 + (-37707378517893330078125)*l^4 + (2191928638058476562500)*l^5 + (-10824310262486404296875)*l^6 + (-270815176628667578125)*l^7 + (-607672317212372265625)*l^8 + (282638691389429765625)*l^9 + (-1904910943516718750)*l^10 + (50596470146991140625)*l^11 + (17256150023061493750)*l^12 + (-2649579997993646875)*l^13 + (1977232226313587500)*l^14 + (-536269492739405000)*l^15 + (-82697070189105875)*l^16 + (-163253880350300625)*l^17 + (-1976153616695700)*l^18 + (-5330160313289325)*l^19 + (-2824229389886055)*l^20 + (2293376582590560)*l^21) * he
  · change _ = _ + l^(2*6+1)*(1+2*(-21260504468045837711542844772338867188)+l*_)
    linear_combination ((-1777234501787461340427398681640625) + (463860487798228859901428222656250)*l^1 + (-213833118323236703872680664062500)*l^2 + (94829374575056135654449462890625)*l^3 + (-13116004993207752704620361328125)*l^4 + (-9273135219700634479522705078125)*l^5 + (5779656930826604366302490234375)*l^6 + (-1642125425860285758972167968750)*l^7 + (456464476883411407470703125000)*l^8 + (-170088605955243110656738281250)*l^9 + (84342318587005138397216796875)*l^10 + (-22168387658894062042236328125)*l^11 + (5295383743941783905029296875)*l^12) * he

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 6000 in
theorem row7 : BasisGap 7 := by
  let l := lambda
  have he : l^23 = 2*5^14 := lambda_pow
  refine from_row
    ((-1710363622782939)*(5^13*l^0) + (-293006470805628)*(5^13*l^1) + (1492363521311392)*(5^12*l^2) + (-169695394835296)*(5^12*l^3) + (-783236041171357)*(5^11*l^4) + (1518517546099554)*(5^10*l^5) + (149216741138717)*(5^10*l^6) + (-1189643409053678)*(5^9*l^7) + (191249068466841)*(5^9*l^8) + (556077112148344)*(5^8*l^9) + (-1312895465221225)*(5^7*l^10) + (-48651337191360)*(5^7*l^11) + (930524833510669)*(5^6*l^12) + (-194755201474888)*(5^6*l^13) + (-379859208605307)*(5^5*l^14) + (1109554329122089)*(5^4*l^15) + (-18664823325701)*(5^4*l^16) + (-713477017185774)*(5^3*l^17) + (186464578745936)*(5^3*l^18) + (245948788696962)*(5^2*l^19) + (-918690379346948)*(5^1*l^20) + (60950005223794)*(5^1*l^21) + (535239316248313)*(5^0*l^22))
    ((-11881325739397249)*(5^13*l^0) + (-11782689097356172)*(5^13*l^1) + (32637047409306988)*(5^12*l^2) + (-5894449353232688)*(5^12*l^3) + (-9273183716797469)*(5^11*l^4) + (39037501100211276)*(5^10*l^5) + (-10248859093361997)*(5^10*l^6) + (-4372412133202326)*(5^9*l^7) + (8637749210520716)*(5^9*l^8) + (-15244961464299382)*(5^8*l^9) + (3368894672011891)*(5^7*l^10) + (8700308568670088)*(5^7*l^11) + (-20513129160672815)*(5^6*l^12) + (2845751642934318)*(5^6*l^13) + (7633097157414076)*(5^5*l^14) + (-25477178571087913)*(5^4*l^15) + (5639604607776181)*(5^4*l^16) + (5057634546036188)*(5^3*l^17) + (-5867184137684606)*(5^3*l^18) + (8969849737215428)*(5^2*l^19) + (621887272010201)*(5^1*l^20) + (-6213234813982136)*(5^1*l^21) + (12640176122293967)*(5^0*l^22))
    ((7450580596923828125) + (7450580596923828125)*l^2 + (7450580596923828125)*l^3 + (7450580596923828125)*l^4 + (7450580596923828125)*l^5 + (7450580596923828125)*l^6 + (7450580596923828125)*l^7)
    ((-530486185132900800454081036150455474853515625) + (-4055647293545086995436577126383781433105468750)*l^1 + (1059928415235935972305014729499816894531250000)*l^2 + (279611400284195497079053893685340881347656250)*l^3 + (-208886008146452695655170828104019165039062500)*l^4 + (13858426706018235563533380627632141113281250)*l^5 + (24339866115420272763003595173358917236328125)*l^6 + (-7777833265131175721762701869010925292968750)*l^7 + (-1332439163914514210773631930351257324218750)*l^8 + (1357296715751892406842671334743499755859375)*l^9 + (-154337062517975937225855886936187744140625)*l^10 + (-142469805936604097951203584671020507812500)*l^11 + (55243346509052717010490596294403076171875)*l^12 + (5428473419236688641831278800964355468750)*l^13 + (-8655795020294521236792206764221191406250)*l^14 + (1391520115894061746075749397277832031250)*l^15 + (809198699614490033127367496490478515625)*l^16 + (-382102870294867898337543010711669921875)*l^17 + (-14159402709297137334942817687988281250)*l^18 + (54163673966907314024865627288818359375)*l^19 + (-11336244737679255194962024688720703125)*l^20 + (-4422143206418631598353385925292968750)*l^21)
    (15767715369777434375464508775621652603149414062) ?_ ?_ ?_ ?_
  · repeat' first | apply dvd_add | exact dvd_mul_of_dvd_right (scale_term _ _ (by decide)) _
  · repeat' first | apply dvd_add | exact dvd_mul_of_dvd_right (scale_term _ _ (by decide)) _
  · linear_combination ((-2480638102429157737982644132667236328125) + (-2885008317147460490130625594101562500000)*l^1 + (1374278686941747504257655428668457031250)*l^2 + (367408775833628305562739776102343750000)*l^3 + (-451687680831052946911287351857714843750)*l^4 + (94489027953492556229887535637841796875)*l^5 + (46849849474637072109796179746376953125)*l^6 + (-32540405043669550529679978895242187500)*l^7 + (4000954659453652489422561041451562500)*l^8 + (3522062804288664889994614562476250000)*l^9 + (-1768292765629312468416873071585156250)*l^10 + (98982102435360753784516234183703125)*l^11 + (203980393651072539595150244264415625)*l^12 + (-78066687182612937473471564753412500)*l^13 + (-784594731181293566145464331296250)*l^14 + (9522552375760582031688913489176250)*l^15 + (-2747469764636436026500210206412000)*l^16 + (-234886508631857987332168227734450)*l^17 + (341394883177457607088423511118500)*l^18 + (-65865165751962798754194729708615)*l^19 + (-12775743764212596049954155428850)*l^20 + (6765519224954875301461753827671)*l^21) * he
  · change _ = _ + l^(2*7+1)*(1+2*(15767715369777434375464508775621652603149414062)+l*_)
    linear_combination ((7777833265131175721762701869010925292968750) + (1332439163914514210773631930351257324218750)*l^1 + (-1357296715751892406842671334743499755859375)*l^2 + (154337062517975937225855886936187744140625)*l^3 + (142469805936604097951203584671020507812500)*l^4 + (-55243346509052717010490596294403076171875)*l^5 + (-5428473419236688641831278800964355468750)*l^6 + (8655795020294521236792206764221191406250)*l^7 + (-1391520115894061746075749397277832031250)*l^8 + (-809198699614490033127367496490478515625)*l^9 + (382102870294867898337543010711669921875)*l^10 + (14159402709297137334942817687988281250)*l^11 + (-54163673966907314024865627288818359375)*l^12 + (11336244737679255194962024688720703125)*l^13 + (4422143206418631598353385925292968750)*l^14) * he

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 6000 in
theorem row8 : BasisGap 8 := by
  let l := lambda
  have he : l^23 = 2*5^14 := lambda_pow
  refine from_row
    ((-114026337556782889)*(5^13*l^0) + (38827734245147364)*(5^13*l^1) + (-33569869661362229)*(5^12*l^2) + (-6985659234856064)*(5^12*l^3) + (42328957176525635)*(5^11*l^4) + (-96886406097044386)*(5^10*l^5) + (26740035566495248)*(5^10*l^6) + (-11235083365260984)*(5^9*l^7) + (-11476275067624476)*(5^9*l^8) + (40111978208248466)*(5^8*l^9) + (-75778052788769426)*(5^7*l^10) + (16394321767537530)*(5^7*l^11) + (3666274948382079)*(5^6*l^12) + (-12878631778084006)*(5^6*l^13) + (33922958958914786)*(5^5*l^14) + (-53232249436194680)*(5^4*l^15) + (7673522119036550)*(5^4*l^16) + (13401750394804815)*(5^3*l^17) + (-12565672069682501)*(5^3*l^18) + (26446711994544673)*(5^2*l^19) + (-32785624378965363)*(5^1*l^20) + (927877500860140)*(5^1*l^21) + (19141408552919542)*(5^0*l^22))
    ((1621128028235228971124663256081)*(5^13*l^0) + (402925096430260903252896233620)*(5^13*l^1) + (178444220223818453230882852637)*(5^12*l^2) + (-156275864632059484090550273624)*(5^12*l^3) + (-604830340352108802003400378304)*(5^11*l^4) + (-1364108824998892253024283818514)*(5^10*l^5) + (-447849090092149950961848857675)*(5^10*l^6) + (-488819513719740684511407099132)*(5^9*l^7) + (-7129448506569701690974856609)*(5^9*l^8) + (302164959791772124013853390202)*(5^8*l^9) + (964171346706760144445404368612)*(5^7*l^10) + (399713814498415399816327972604)*(5^7*l^11) + (604372224534421028196313480446)*(5^6*l^12) + (111003392811014010021309488290)*(5^6*l^13) + (-55522243450250303083559641285)*(5^5*l^14) + (-541099703966010697035838182962)*(5^4*l^15) + (-300003250759107960916439331753)*(5^4*l^16) + (-574742537085141045940409311507)*(5^3*l^17) + (-158721257673492979309516534140)*(5^3*l^18) + (-112664991945574593743120010723)*(5^2*l^19) + (175916567846225343837029580288)*(5^1*l^20) + (184270287567829318915558616189)*(5^1*l^21) + (456829680452917109642189231279)*(5^0*l^22))
    ((7450580596923828125) + (7450580596923828125)*l^1 + (7450580596923828125)*l^2 + (7450580596923828125)*l^6)
    ((-71427576072451876143531990237534046173095703125) + (30066430547941164377334644086658954620361328125)*l^1 + (-7454587916746587097804876975715160369873046875)*l^2 + (210974917731650748464744538068771362304687500)*l^3 + (870450483167566835618345066905021667480468750)*l^4 + (-518531749352327506130677647888660430908203125)*l^5 + (176568092889044064577319659292697906494140625)*l^6 + (-30531618596216725563863292336463928222656250)*l^7 + (-6353420062492727083736099302768707275390625)*l^8 + (7699592456724642033805139362812042236328125)*l^9 + (-3524706920763287998852320015430450439453125)*l^10 + (972796826917874495848082005977630615234375)*l^11 + (-81745990357465299894101917743682861328125)*l^12 + (-83500890960754812113009393215179443359375)*l^13 + (58370610652853015926666557788848876953125)*l^14 + (-22054316007057619863189756870269775390625)*l^15 + (4771375611755510908551514148712158203125)*l^16 + (213405289006416802294552326202392578125)*l^17 + (-749635031568119651637971401214599609375)*l^18 + (394915218452396639622747898101806640625)*l^19 + (-123940988993725460022687911987304687500)*l^20 + (17866310940674855373799800872802734375)*l^21)
    (38090065557994464029434311669319868087768554687) ?_ ?_ ?_ ?_
  · repeat' first | apply dvd_add | exact dvd_mul_of_dvd_right (scale_term _ _ (by decide)) _
  · repeat' first | apply dvd_add | exact dvd_mul_of_dvd_right (scale_term _ _ (by decide)) _
  · linear_combination ((22564854952430673942054257759850707051992919678955078125) + (-2075275293215453705447102668047894355194286169921875000)*l^1 + (-84349251023850465746053490202196774937446180615234375)*l^2 + (2505900850458952167290316286323341537193495117187500)*l^3 + (-425704211011636354967116901337760564876344407900390625)*l^4 + (13346531745731593689136050624649673454256814902343750)*l^5 + (-34890894853630986555680746641161775909195098181640625)*l^6 + (-4102730028456991135798330104823565711795153681250000)*l^7 + (4379689139493181101226162364791312137607245705468750)*l^8 + (-628093397111337143827109586442326808878474093828125)*l^9 + (937435856954445220064356069665580387999252433203125)*l^10 + (100376351475115103842094055562287958642679440625000)*l^11 + (6442401715621612171495698353883613956389267518750)*l^12 + (26784299662005016862647928595095893284585080021875)*l^13 + (-13566337538246308130477291342544489780541436061250)*l^14 + (-179432102608583018226861294890638747774829167500)*l^15 + (-1105828362696195322467073022997813750118138697625)*l^16 + (-645402923152743908016907499168812361990249448850)*l^17 + (101172223549670152447402706776754162671125915350)*l^18 + (-53776270712820215408921477695882021934499844405)*l^19 + (19755374203585903753420492652426869086339922490)*l^20 + (8744363552648968873875158916440754468116754218)*l^21) * he
  · change _ = _ + l^(2*8+1)*(1+2*(38090065557994464029434311669319868087768554687)+l*_)
    linear_combination ((518531749352327506130677647888660430908203125) + (-176568092889044064577319659292697906494140625)*l^1 + (30531618596216725563863292336463928222656250)*l^2 + (6353420062492727083736099302768707275390625)*l^3 + (-7699592456724642033805139362812042236328125)*l^4 + (3524706920763287998852320015430450439453125)*l^5 + (-972796826917874495848082005977630615234375)*l^6 + (81745990357465299894101917743682861328125)*l^7 + (83500890960754812113009393215179443359375)*l^8 + (-58370610652853015926666557788848876953125)*l^9 + (22054316007057619863189756870269775390625)*l^10 + (-4771375611755510908551514148712158203125)*l^11 + (-213405289006416802294552326202392578125)*l^12 + (749635031568119651637971401214599609375)*l^13 + (-394915218452396639622747898101806640625)*l^14 + (123940988993725460022687911987304687500)*l^15 + (-17866310940674855373799800872802734375)*l^16) * he

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 6000 in
theorem row10 : BasisGap 10 := by
  let l := lambda
  have he : l^23 = 2*5^14 := lambda_pow
  refine from_row
    ((818955676951174793694279)*(5^13*l^0) + (-791450615619368728544654)*(5^13*l^1) + (409180848759721986683520)*(5^12*l^2) + (417412361186964655816796)*(5^12*l^3) + (-749776317010397405809545)*(5^11*l^4) + (-531387609650963018047650)*(5^10*l^5) + (641217114411840504237746)*(5^10*l^6) + (-428740288443799407545470)*(5^9*l^7) + (-330707589333185172086515)*(5^9*l^8) + (715129073159806412254318)*(5^8*l^9) + (180575132733020479428714)*(5^7*l^10) + (-511639300592199780590924)*(5^7*l^11) + (514068352881983531197352)*(5^6*l^12) + (203972461997213761400076)*(5^6*l^13) + (-567855575589143572015632)*(5^5*l^14) + (-12894332908743579698994)*(5^4*l^15) + (381632522546707972511455)*(5^4*l^16) + (-442590933575856110300434)*(5^3*l^17) + (-154515580097647590165411)*(5^3*l^18) + (498808719827057433255652)*(5^2*l^19) + (-112103260001265696509016)*(5^1*l^20) + (-305493844402616286610113)*(5^1*l^21) + (463099936994588262599487)*(5^0*l^22))
    ((59102575300814001219)*(5^13*l^0) + (81082307757668405966)*(5^13*l^1) + (197955202150794503004)*(5^12*l^2) + (58270635302970865942)*(5^12*l^3) + (32363602247737816469)*(5^11*l^4) + (-99474780327843666340)*(5^10*l^5) + (-75106591152701716212)*(5^10*l^6) + (-142582175771328206664)*(5^9*l^7) + (-31900253050957371606)*(5^9*l^8) + (-3933119118047183466)*(5^8*l^9) + (72157158776932387626)*(5^7*l^10) + (36371021019315334044)*(5^7*l^11) + (51808987270033968791)*(5^6*l^12) + (8798791367176348588)*(5^6*l^13) + (3672589694884159190)*(5^5*l^14) + (6495181285853730564)*(5^4*l^15) + (6593308333936262096)*(5^4*l^16) + (12517189436341699652)*(5^3*l^17) + (-1729480730399556375)*(5^3*l^18) + (-24034199407823081960)*(5^2*l^19) + (-77718818365240406110)*(5^1*l^20) + (-29869659196298573039)*(5^1*l^21) + (-29288313303135444119)*(5^0*l^22))
    ((7450580596923828125) + (7450580596923828125)*l^2 + (7450580596923828125)*l^4 + (7450580596923828125)*l^8 + (7450580596923828125)*l^9)
    ((21059346954397745439541131418081931769847869873046875) + (3724179245869776394530517791281454265117645263671875)*l^1 + (-3599100708103691106519609093084000051021575927734375)*l^2 + (372147814013917001542276921099983155727386474609375)*l^3 + (379634330954072225555861223256215453147888183593750)*l^4 + (-136383517567155178005054040113463997840881347656250)*l^5 + (-19331768622613272529548339662142097949981689453125)*l^6 + (23327342729747779384979221504181623458862304687500)*l^7 + (-3119496166209860585116766742430627346038818359375)*l^8 + (-2406214402677034174036743934266269207000732421875)*l^9 + (1040649764996205940039461711421608924865722656250)*l^10 + (52554280477640125725145917385816574096679687500)*l^11 + (-148906634594371944148493348620831966400146484375)*l^12 + (29922716370899202944774995557963848114013671875)*l^13 + (11872759903618935568015207536518573760986328125)*l^14 + (-6610708958342945808726735413074493408203125000)*l^15 + (-30021958306300406574723310768604278564453125)*l^16 + (888557458637999302144930697977542877197265625)*l^17 + (-206097463879667282957436516880989074707031250)*l^18 + (-71951923937372676996065303683280944824218750)*l^19 + (46455182118998601404545083642005920410156250)*l^20 + (-2088085934543343195859640836715698242187500)*l^21)
    (-34730629113552855257025044011243153363466262817382813) ?_ ?_ ?_ ?_
  · repeat' first | apply dvd_add | exact dvd_mul_of_dvd_right (scale_term _ _ (by decide)) _
  · repeat' first | apply dvd_add | exact dvd_mul_of_dvd_right (scale_term _ _ (by decide)) _
  · linear_combination ((-5908494819950673045303139192170155837320080566406250) + (-2395757645498716157497083464177764869596592773437500)*l^1 + (3285230308699850217530337228008649272087495703125000)*l^2 + (1247637353763683233820791805721330898516605322265625)*l^3 + (-8897748670447332512334653389222280253388261718750)*l^4 + (12255728091267765055857350304856903189023505859375)*l^5 + (1497346488427188714207196199102898309907669921875)*l^6 + (-23098726249376420249125195293634207147332129687500)*l^7 + (-6222902537485454268176644265322112089644448437500)*l^8 + (958940705589151775333755072715045796609375468750)*l^9 + (12860964249505685862311795189725318232113046875)*l^10 + (-25455236188296394612590477043688678022713062500)*l^11 + (108486388073567791369539093506024747646261300000)*l^12 + (14222562552779779901808843228353550667857984375)*l^13 + (-10270220981711481604897909693081002355216501875)*l^14 + (928927692367516043041484270363469282175091875)*l^15 + (1050663319105238161722688991199052482964478750)*l^16 + (-261232700983632058229361889193531679977389000)*l^17 + (33790111993719975365650458253756335228623650)*l^18 + (64583603036746524932384924997062995613641845)*l^19 + (-24426189324062785179975718410411568108277730)*l^20 + (-13563416045359785413475399978071089166566953)*l^21) * he
  · change _ = _ + l^(2*10+1)*(1+2*(-34730629113552855257025044011243153363466262817382813)+l*_)
    linear_combination ((-3724179245869776394530517791281454265117645263671875) + (3599100708103691106519609093084000051021575927734375)*l^1 + (-372147814013917001542276921099983155727386474609375)*l^2 + (-379634330954072225555861223256215453147888183593750)*l^3 + (136383517567155178005054040113463997840881347656250)*l^4 + (19331768622613272529548339662142097949981689453125)*l^5 + (-23327342729747779384979221504181623458862304687500)*l^6 + (3119496166209860585116766742430627346038818359375)*l^7 + (2406214402677034174036743934266269207000732421875)*l^8 + (-1040649764996205940039461711421608924865722656250)*l^9 + (-52554280477640125725145917385816574096679687500)*l^10 + (148906634594371944148493348620831966400146484375)*l^11 + (-29922716370899202944774995557963848114013671875)*l^12 + (-11872759903618935568015207536518573760986328125)*l^13 + (6610708958342945808726735413074493408203125000)*l^14 + (30021958306300406574723310768604278564453125)*l^15 + (-888557458637999302144930697977542877197265625)*l^16 + (206097463879667282957436516880989074707031250)*l^17 + (71951923937372676996065303683280944824218750)*l^18 + (-46455182118998601404545083642005920410156250)*l^19 + (2088085934543343195859640836715698242187500)*l^20) * he

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 6000 in
theorem row11 : BasisGap 11 := by
  let l := lambda
  have he : l^23 = 2*5^14 := lambda_pow
  refine from_row
    ((-1)*(5^13*l^0) + (0)*(5^13*l^1) + (0)*(5^12*l^2) + (0)*(5^12*l^3) + (0)*(5^11*l^4) + (0)*(5^10*l^5) + (0)*(5^10*l^6) + (0)*(5^9*l^7) + (0)*(5^9*l^8) + (0)*(5^8*l^9) + (0)*(5^7*l^10) + (0)*(5^7*l^11) + (0)*(5^6*l^12) + (0)*(5^6*l^13) + (0)*(5^5*l^14) + (0)*(5^4*l^15) + (0)*(5^4*l^16) + (0)*(5^3*l^17) + (0)*(5^3*l^18) + (0)*(5^2*l^19) + (0)*(5^1*l^20) + (0)*(5^1*l^21) + (0)*(5^0*l^22))
    ((-1)*(5^13*l^0) + (0)*(5^13*l^1) + (0)*(5^12*l^2) + (0)*(5^12*l^3) + (0)*(5^11*l^4) + (0)*(5^10*l^5) + (0)*(5^10*l^6) + (0)*(5^9*l^7) + (0)*(5^9*l^8) + (0)*(5^8*l^9) + (0)*(5^7*l^10) + (0)*(5^7*l^11) + (0)*(5^6*l^12) + (0)*(5^6*l^13) + (0)*(5^5*l^14) + (0)*(5^4*l^15) + (0)*(5^4*l^16) + (0)*(5^3*l^17) + (0)*(5^3*l^18) + (0)*(5^2*l^19) + (0)*(5^1*l^20) + (0)*(5^1*l^21) + (0)*(5^0*l^22))
    ((7450580596923828125))
    (0)
    (-4547473508864641189575195313) ?_ ?_ ?_ ?_
  · repeat' first | apply dvd_add | exact dvd_mul_of_dvd_right (scale_term _ _ (by decide)) _
  · repeat' first | apply dvd_add | exact dvd_mul_of_dvd_right (scale_term _ _ (by decide)) _
  · linear_combination (0) * he
  · change _ = _ + l^(2*11+1)*(1+2*(-4547473508864641189575195313)+l*_)
    linear_combination ((9094947017729282379150390625)) * he

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 6000 in
theorem row13 : BasisGap 13 := by
  let l := lambda
  have he : l^23 = 2*5^14 := lambda_pow
  refine from_row
    ((2026528335333982141)*(5^13*l^0) + (744150292838663606)*(5^13*l^1) + (-2576831063178782402)*(5^12*l^2) + (22583248889281050)*(5^12*l^3) + (1503375014797833269)*(5^11*l^4) + (-2163856326949596512)*(5^10*l^5) + (-529704275814820797)*(5^10*l^6) + (2040359152206424466)*(5^9*l^7) + (-135702223575662117)*(5^9*l^8) + (-1123358664760772796)*(5^8*l^9) + (2013278969536992213)*(5^7*l^10) + (346208201129731564)*(5^7*l^11) + (-1563277471451086402)*(5^6*l^12) + (227433062373367640)*(5^6*l^13) + (896144854443336277)*(5^5*l^14) + (-1621009993058527760)*(5^4*l^15) + (-130443524699340204)*(5^4*l^16) + (1325193533395199444)*(5^3*l^17) + (-218903418155936749)*(5^3*l^18) + (-609594316509893504)*(5^2*l^19) + (1420064715934910446)*(5^1*l^20) + (21242847956190010)*(5^1*l^21) + (-1064099000129533769)*(5^0*l^22))
    ((5067487764392588621)*(5^13*l^0) + (755279600800251080)*(5^13*l^1) + (-2088115813517293386)*(5^12*l^2) + (-894275746189341072)*(5^12*l^3) + (-2588639647979480597)*(5^11*l^4) + (-5597473257788846398)*(5^10*l^5) + (-763713704962343071)*(5^10*l^6) + (-433855182782353764)*(5^9*l^7) + (315127164386094890)*(5^9*l^8) + (2279039459380404886)*(5^8*l^9) + (3665515405116287551)*(5^7*l^10) + (1100340870890172626)*(5^7*l^11) + (1878879224219851180)*(5^6*l^12) + (-152309930371306508)*(5^6*l^13) + (-1065559330748292944)*(5^5*l^14) + (-2224383765867261894)*(5^4*l^15) + (-1359073802426707520)*(5^4*l^16) + (-1712227790973264878)*(5^3*l^17) + (-149758809313901155)*(5^3*l^18) + (-51520112060043426)*(5^2*l^19) + (1804777603567479078)*(5^1*l^20) + (1019551618754432972)*(5^1*l^21) + (1291831749744373483)*(5^0*l^22))
    ((7450580596923828125) + (7450580596923828125)*l^2 + (7450580596923828125)*l^3 + (7450580596923828125)*l^4 + (7450580596923828125)*l^5 + (7450580596923828125)*l^7 + (7450580596923828125)*l^9 + (7450580596923828125)*l^11 + (7450580596923828125)*l^12)
    ((-78720634590339505375595763325691223144531250) + (-19270529294401828228728845715522766113281250)*l^1 + (14845566709165146428858861327171325683593750)*l^2 + (-987363626886974030639976263046264648437500)*l^3 + (-1634702006065041563124395906925201416015625)*l^4 + (585941297915107959997840225696563720703125)*l^5 + (100759847884077408234588801860809326171875)*l^6 + (-90994724971914847381412982940673828125000)*l^7 + (13238346575122276553884148597717285156250)*l^8 + (10432499163325432478450238704681396484375)*l^9 + (-3774208000549907470121979713439941406250)*l^10 + (-303712498189553045667707920074462890625)*l^11 + (617091326683605180121958255767822265625)*l^12 + (-101934847508200269192457199096679687500)*l^13 + (-56772894841390638984739780426025390625)*l^14 + (26450766538207031711935997009277343750)*l^15 + (395678867919533699750900268554687500)*l^16 + (-3964077686333048693835735321044921875)*l^17 + (754940625622838601469993591308593750)*l^18 + (277217582103473080694675445556640625)*l^19 + (-191988875208704353272914886474609375)*l^20 + (1682583159899789094924926757812500)*l^21)
    (136731161073642687733808998018503189086914062) ?_ ?_ ?_ ?_
  · repeat' first | apply dvd_add | exact dvd_mul_of_dvd_right (scale_term _ _ (by decide)) _
  · repeat' first | apply dvd_add | exact dvd_mul_of_dvd_right (scale_term _ _ (by decide)) _
  · linear_combination ((-1253589788024882240905543987692116401367187500) + (-647164064447087032917802621288865918701171875)*l^1 + (353502882484475361999143891624772819042968750)*l^2 + (126902703434210726271492250738600272900390625)*l^3 + (-22026416660015241886437350070759027753906250)*l^4 + (14625869693101214658110935054374639804687500)*l^5 + (6446628565322770922554388118385061460937500)*l^6 + (-3231636564249705736706637357143798880859375)*l^7 + (-421905655994352407156724159170505016406250)*l^8 + (159685277580030340564523806731790526015625)*l^9 + (-181874506831306976547413658924020247031250)*l^10 + (-31496043888691076231173585910895250000000)*l^11 + (17837491758459082268514900069309021268750)*l^12 + (-1357553540616526326487627151690299756250)*l^13 + (-39609114384852627120662133229677512500)*l^14 + (1260047365671102263648856521887833305000)*l^15 + (153592463578418008756662537891340429500)*l^16 + (-29181911693886204834882368979010245300)*l^17 + (18837427582331637429905306183478361350)*l^18 + (111567717137752996620816041925835180)*l^19 + (-5287308363261205531114623545837633190)*l^20 + (-1374636873238573914345070483796647427)*l^21) * he
  · change _ = _ + l^(2*13+1)*(1+2*(136731161073642687733808998018503189086914062)+l*_)
    linear_combination ((-9215583919894843984366161748766899108886718750) + (-3384003743297687860831501893699169158935546875)*l^1 + (2343614199325004312413511797785758972167968750)*l^2 + (-20539345213620472350157797336578369140625000)*l^3 + (-273462322147285375467617996037006378173828125)*l^4 + (78720634590339505375595763325691223144531250)*l^5 + (19270529294401828228728845715522766113281250)*l^6 + (-14845566709165146428858861327171325683593750)*l^7 + (987363626886974030639976263046264648437500)*l^8 + (1634702006065041563124395906925201416015625)*l^9 + (-585941297915107959997840225696563720703125)*l^10 + (-100759847884077408234588801860809326171875)*l^11 + (90994724971914847381412982940673828125000)*l^12 + (-13238346575122276553884148597717285156250)*l^13 + (-10432499163325432478450238704681396484375)*l^14 + (3774208000549907470121979713439941406250)*l^15 + (303712498189553045667707920074462890625)*l^16 + (-617091326683605180121958255767822265625)*l^17 + (101934847508200269192457199096679687500)*l^18 + (56772894841390638984739780426025390625)*l^19 + (-26450766538207031711935997009277343750)*l^20 + (-395678867919533699750900268554687500)*l^21 + (3964077686333048693835735321044921875)*l^22 + (-754940625622838601469993591308593750)*l^23 + (-277217582103473080694675445556640625)*l^24 + (191988875208704353272914886474609375)*l^25 + (-1682583159899789094924926757812500)*l^26) * he

end Fermat523.D23
