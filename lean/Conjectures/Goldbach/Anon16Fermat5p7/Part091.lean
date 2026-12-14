import Conjectures.Goldbach.Anon16Fermat5p7.Part090
import Mathlib.RingTheory.Nilpotent.Basic

namespace F57Cubic
variable {R S : Type*} [CommRing R] [CommRing S]

theorem odd_cast_one {a : ℤ} (ha : Odd a) (ht : (2:S) = 0) : (a:S) = 1 := by
  obtain ⟨x,rfl⟩ := ha
  rw [Int.cast_add,Int.cast_mul,Int.cast_ofNat,Int.cast_one,ht];ring

theorem cast_sq (a : ℤ) (ht : (2:S) = 0) : (a:S)^2 = a := by
  rcases Int.even_or_odd a with he|ho
  · obtain ⟨x,rfl⟩ := even_iff_two_dvd.mp he
    rw [Int.cast_mul,Int.cast_ofNat,ht];ring
  · rw [odd_cast_one ho ht];ring

theorem residue_poly (f : R →+* S) (ht : (2:S) = 0)
    {β : R} (hn : f β ^ 7 = 0) {a : ℤ} (ha : Odd a) (b c d : ℤ) (w : R) :
    let V := (a:R)+(b:R)*β^2+(c:R)*β^4+(d:R)*β^6+2*w
    IsUnit (f V) ∧ IsSquare (f V) := by
  dsimp
  simp only [map_add,map_mul,map_pow,map_intCast,map_ofNat,ht,zero_mul,add_zero,
    odd_cast_one ha ht]
  constructor
  · have nil : IsNilpotent (f β * (b*f β+c*f β^3+d*f β^5)) := by
      exact ⟨7,by rw [mul_pow,hn,zero_mul]⟩
    convert nil.isUnit_one_add using 1
    ring
  · have hsq (x y : S) : (x+y)^2=x^2+y^2 := by
      rw [add_sq,ht];ring
    refine (isSquare_iff_exists_sq _).mpr ⟨1+(b:S)*f β+(c:S)*f β^2+(d:S)*f β^3,?_⟩
    rw [hsq,hsq,hsq,mul_pow,mul_pow,mul_pow,cast_sq b ht,cast_sq c ht,cast_sq d ht]
    ring

theorem Capped.normalize (f : R →+* S) (ht : (2:S) = 0)
    {β : R} (hβ : β^7=2) {a b c d : ℤ} (hp : Capped a b c d) :
    ∃ (V : R) (j : ℕ), IsUnit (f V) ∧ IsSquare (f V) ∧
      (a:R)-b*β^2+c*β^4-d*β^6 = V*(β^j)^2 := by
  have hn : f β ^ 7 = 0 := by rw [← map_pow,hβ,map_ofNat,ht]
  rcases hp with ha|⟨⟨a,rfl⟩,hb|⟨⟨b,rfl⟩,hc|⟨⟨c,rfl⟩,hd⟩⟩⟩
  · have h := residue_poly f ht hn ha (-b) c (-d) 0
    refine ⟨_,0,h.1,h.2,?_⟩
    push_cast;ring
  · have h := residue_poly f ht hn hb.neg c (-d) 0 (a*β^5)
    refine ⟨_,1,h.1,h.2,?_⟩
    push_cast;linear_combination -2*a*hβ
  · have h := residue_poly f ht hn hc (-d) 0 0 (a*β^3-b*β^5)
    refine ⟨_,2,h.1,h.2,?_⟩
    push_cast;linear_combination (-2*a+2*b*β^2)*hβ
  · have h := residue_poly f ht hn hd.neg 0 0 0 (a*β-b*β^3+c*β^5)
    refine ⟨_,3,h.1,h.2,?_⟩
    push_cast;linear_combination (-2*a+2*b*β^2-2*c*β^4)*hβ

end F57Cubic
