import Conjectures.Goldbach.Anon16Fermat5p13.A002
import Mathlib.Data.Fintype.Prod

/- Adapted from Conjectures.Goldbach.Anon16Fermat5p11.Part025.
   The degree-13 generators and identities are verified below formally. -/

section
namespace Fermat513.C13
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

end Fermat513.C13

namespace Fermat513.UnitCert
open Fermat513.C13

variable {R : Type*} [CommRing R] {b : R} {r : ℕ}
variable {I : Type*} [Fintype I]

theorem unit_not_dvd (hb : Prime b) (u : Rˣ) : ¬ b ∣ (u:R) :=
  fun hd => hb.not_isUnit (isUnit_of_dvd_unit hd u.isUnit)

def level (r : ℕ) := if r < 4 then r else if r < 6 then r+1 else 8

theorem level_lt {r i : ℕ} (hi : r+1 ≤ i) (hu : i ≤ 6) : level r < level i := by
  unfold level
  split_ifs <;> omega

theorem level_prop {r : ℕ} (hi : r ≤ 6) : level r ≤ 8 ∧ level r ≠ 4 ∧ level r ≠ 7 := by
  unfold level
  split_ifs <;> omega

def Family (b : R) (r : ℕ) (I : Type*) [Fintype I] : Prop :=
  Fintype.card I = 2 ^ (7-r) ∧ ∃ f : I → Rˣ, (∃ i, f i = 1) ∧
    ∀ i j, i ≠ j → ∃ n, r ≤ n ∧ n ≤ 6 ∧ Gap b (level n) ((f i:R)*(f j:R))

theorem family_empty (b : R) : Family b 7 Unit := by
  exact ⟨by simp,fun _ => 1,⟨(),rfl⟩,fun i j h => False.elim (h (Subsingleton.elim i j))⟩

theorem family_add (hb : Prime b) (hr : r ≤ 6)
    (h : ∃ u : Rˣ, Gap b (level r) (u:R)) (hf : Family b (r+1) I) : Family b r (Bool × I) := by
  obtain ⟨u,hu⟩ := h
  obtain ⟨hc,f,⟨i0,h0⟩,hs⟩ := hf
  have hh (i j : I) : Gap b (level r) ((u:R)*((f i:R)*(f j:R))) := by
    by_cases he : i = j
    · rw [he,←sq]
      exact hu.mul_square hb (unit_not_dvd hb (f j))
    obtain ⟨n,hn,hn6,g⟩ := hs i j he
    exact hu.mul_of_lt g hb (unit_not_dvd hb (f i*f j)) (level_lt hn hn6)
  refine ⟨?_,fun p => if p.1 then u * f p.2 else f p.2,⟨(false,i0),h0⟩,?_⟩
  · rw [Fintype.card_prod,Fintype.card_bool,hc,←pow_succ',show 7-(r+1)+1=7-r by omega]
  rintro ⟨a,i⟩ ⟨c,j⟩ hne
  cases a <;> cases c
  · obtain ⟨n,hn,hn',g⟩ := hs i j (by intro he;exact hne (by rw [he]))
    exact ⟨n,by omega,hn',g⟩
  · refine ⟨r,le_rfl,hr,?_⟩
    change Gap b (level r) ((f i:R)*((u:R)*(f j:R)))
    rw [mul_left_comm]
    exact hh i j
  · refine ⟨r,le_rfl,hr,?_⟩
    change Gap b (level r) ((u:R)*(f i:R)*(f j:R))
    rw [mul_assoc]
    exact hh i j
  · obtain ⟨n,hn,hn',g⟩ := hs i j (by intro he;exact hne (by rw [he]))
    refine ⟨n,by omega,hn',?_⟩
    change Gap b (level n) ((u:R)*(f i:R)*((u:R)*(f j:R)))
    rw [show (u:R)*(f i:R)*((u:R)*(f j:R))=(f i:R)*(f j:R)*(u:R)^2 by ring]
    exact g.mul_square hb (unit_not_dvd hb u)

end Fermat513.UnitCert

end

section
namespace Fermat513.UnitCert
open Fermat513.C13
variable {R : Type*} [CommRing R] {b : R}

theorem tail_not_dvd (hb : Prime b) (t : R) : ¬ b ∣ 1+b*t := by
  intro h
  have hd : b ∣ 1 := by simpa only [add_sub_cancel_right] using dvd_sub h (dvd_mul_right b t)
  exact hb.not_isUnit (isUnit_of_dvd_one hd)

set_option maxHeartbeats 3000000 in
theorem generator0 (hb : Prime b) (he : b^13=2) :
    ∃ u : Rˣ, Gap b 0 (u:R) := by
  let z := (b^7 + b + 1 : R)
  have hz : IsUnit z := by
    refine isUnit_iff_exists_inv.mpr ⟨b^12 - b^10 + b^8 - b^6 - b^5 + b^4 + b^3 - b^2 - b + 1,?_⟩
    unfold z
    linear_combination (b^6 - b^4 + b^2) * he
  refine ⟨hz.unit,1,1+b*(b^5),?_,tail_not_dvd hb _⟩
  rw [IsUnit.unit_spec]
  unfold z
  linear_combination (0) * he

set_option maxHeartbeats 3000000 in
theorem generator1 (hb : Prime b) (he : b^13=2) :
    ∃ u : Rˣ, Gap b 1 (u:R) := by
  let z := (-b^11 + b^4 + b^3 - b^2 + 1 : R)
  have hz : IsUnit z := by
    refine isUnit_iff_exists_inv.mpr ⟨b^11 + b^10 - b^9 - b^7 + 2*b^5 + b^3 - b^2 - 2*b + 1,?_⟩
    unfold z
    linear_combination (-b^9 - b^8 + b^7 + b^5 - 2*b^3 + b^2 + b) * he
  refine ⟨hz.unit,b + 1,1+b*(-b^11 - b^10 - b^7 + 1),?_,tail_not_dvd hb _⟩
  rw [IsUnit.unit_spec]
  unfold z
  linear_combination (b^2 + b) * he

set_option maxHeartbeats 3000000 in
theorem generator2 (hb : Prime b) (he : b^13=2) :
    ∃ u : Rˣ, Gap b 2 (u:R) := by
  let z := (-b^11 - b^10 - b^9 - b^8 + b^5 + 2*b^4 + 2*b^3 + 3*b^2 + 2*b + 1 : R)
  have hz : IsUnit z := by
    refine isUnit_iff_exists_inv.mpr ⟨b^12 - b^11 - b^10 + 2*b^9 - 2*b^7 + b^6 + b^5 - b^4 + b^2 - 2*b + 1,?_⟩
    unfold z
    linear_combination (-b^10 + b^8 - b^7 + b^5 + b^3) * he
  refine ⟨hz.unit,b + 1,1+b*(b^11 + b^10 + b^9 - b^5 - b^4 - b^3 - b^2),?_,tail_not_dvd hb _⟩
  rw [IsUnit.unit_spec]
  unfold z
  linear_combination (-b^4 - b^3 - b^2) * he

set_option maxHeartbeats 3000000 in
theorem generator3 (hb : Prime b) (he : b^13=2) :
    ∃ u : Rˣ, Gap b 3 (u:R) := by
  let z := (b^8 - b^7 + b^2 - 1 : R)
  have hz : IsUnit z := by
    refine isUnit_iff_exists_inv.mpr ⟨b^11 + b^10 + b^7 + b^6 - b^4 + b^2 - 1,?_⟩
    unfold z
    linear_combination (b^6 - b^4 + b^2) * he
  refine ⟨hz.unit,b + 1,1+b*(-b^12 - b^6 - b^5 + 1),?_,tail_not_dvd hb _⟩
  rw [IsUnit.unit_spec]
  unfold z
  linear_combination (b^7 + b + 1) * he

set_option maxHeartbeats 3000000 in
theorem generator4 (hb : Prime b) (he : b^13=2) :
    ∃ u : Rˣ, Gap b 5 (u:R) := by
  let z := (-b^11 + b^10 - b^6 + 2*b^5 - b^4 + 1 : R)
  have hz : IsUnit z := by
    refine isUnit_iff_exists_inv.mpr ⟨2*b^12 + 3*b^11 + 3*b^10 + 2*b^9 + b^8 - b^6 - 2*b^5 - 3*b^4 - 4*b^3 - 4*b^2 - 2*b + 1,?_⟩
    unfold z
    linear_combination (-2*b^10 - b^9 + b^7 + b^6 - b^5 + 2*b^4 + 2*b^3 + 2*b^2 + b) * he
  refine ⟨hz.unit,b^5 + b^3 + b^2 + 1,1+b*(-b^12 - b^9 - b^8 - b^7 - b^6 - b^5 - b^4 - b^3),?_,tail_not_dvd hb _⟩
  rw [IsUnit.unit_spec]
  unfold z
  linear_combination (b^11 + b^8 + b^7 + b^6 + b^5 + b^4 + b^3 + b^2) * he

set_option maxHeartbeats 3000000 in
theorem generator5 (hb : Prime b) (he : b^13=2) :
    ∃ u : Rˣ, Gap b 6 (u:R) := by
  let z := (-1 : R)
  have hz : IsUnit z := by
    refine isUnit_iff_exists_inv.mpr ⟨-1,?_⟩
    unfold z
    linear_combination (0) * he
  refine ⟨hz.unit,1,1+b*(-b^12),?_,tail_not_dvd hb _⟩
  rw [IsUnit.unit_spec]
  unfold z
  linear_combination (b^13 + 1) * he

set_option maxHeartbeats 3000000 in
theorem generator6 (hb : Prime b) (he : b^13=2) :
    ∃ u : Rˣ, Gap b 8 (u:R) := by
  let z := (-2*b^7 - b^6 - b^4 + 2*b^3 + 2*b^2 + 1 : R)
  have hz : IsUnit z := by
    refine isUnit_iff_exists_inv.mpr ⟨2*b^12 - 2*b^11 + 4*b^10 - 2*b^9 + 5*b^8 - 4*b^7 + 5*b^6 - 2*b^5 + 5*b^4 - 2*b^3 + 2*b^2 + 2*b + 1,?_⟩
    unfold z
    linear_combination (-4*b^6 + 2*b^5 - 6*b^4 - 2*b^3 - 2*b^2 - b) * he
  refine ⟨hz.unit,b^3 + b^2 + 1,1+b*(-b^12 - b^2 - b - 1),?_,tail_not_dvd hb _⟩
  rw [IsUnit.unit_spec]
  unfold z
  linear_combination (b^17 + b^7 + b^6 + b^5 + b^4) * he

abbrev Code := Bool × Bool × Bool × Bool × Bool × Bool × Bool × Unit

theorem family_full (hb : Prime b) (he : b^13=2) : Family b 0 Code := by
  apply family_add (r:=0) hb (by decide) (generator0 hb he)
  apply family_add (r:=1) hb (by decide) (generator1 hb he)
  apply family_add (r:=2) hb (by decide) (generator2 hb he)
  apply family_add (r:=3) hb (by decide) (generator3 hb he)
  apply family_add (r:=4) hb (by decide) (generator4 hb he)
  apply family_add (r:=5) hb (by decide) (generator5 hb he)
  apply family_add (r:=6) hb (by decide) (generator6 hb he)
  exact family_empty b

end Fermat513.UnitCert

end
