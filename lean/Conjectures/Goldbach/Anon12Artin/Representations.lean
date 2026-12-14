import Conjectures.Goldbach.Anon12Artin.Box
import Conjectures.Goldbach.Anon12Artin.IdealBound

namespace Conjectures.Goldbach.Anon12Artin_aux.Selberg

open Finset Beal55Split

lemma positive_second {p x y : ℕ} (hp : p.Prime) (he : x^2+y^2 = p) : 0 < y := by
  by_contra! hn
  have hzero : y = 0 := by omega
  exact (Nat.prime_iff.mp hp).not_isSquare ⟨x, by simpa [hzero,sq] using he.symm⟩

lemma unique_odd {p x y u v : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (hx : Odd x) (hu : Odd u) (hxy : x^2+y^2 = p) (huv : u^2+v^2 = p) : x = u ∧ y = v := by
  have hy := positive_second hp hxy
  have hv := positive_second hp huv
  have hxe : 0 < x := by obtain ⟨_,he⟩ := hx; omega
  have hue : 0 < u := by obtain ⟨_,he⟩ := hu; omega
  have hye : Even y := by
    have ho := hp.odd_of_ne_two hp2.ne'
    rw [← hxy, Nat.odd_add] at ho
    by_contra hne
    exact Nat.not_even_iff_odd.mpr (Nat.not_even_iff_odd.mp hne).pow (ho.mp hx.pow)
  have hxy' : (x : ℤ)^2+y^2 = p := by exact_mod_cast hxy
  have huv' : (u : ℤ)^2+v^2 = p := by exact_mod_cast huv
  have hsum : (x : ℤ)*u+y*v ≤ p := by
    nlinarith only [hxy',huv',sq_nonneg ((x : ℤ)-u),sq_nonneg ((y : ℤ)-v)]
  have hd : (p : ℤ) ∣ ((x : ℤ)*u+y*v)*((x : ℤ)*u-y*v) := by
    refine ⟨(u : ℤ)^2-y^2, ?_⟩
    linear_combination (u : ℤ)^2 * hxy' - (y : ℤ)^2 * huv'
  rcases (Int.prime_iff_natAbs_prime.mpr (by simpa using hp) : Prime (p : ℤ)).dvd_or_dvd hd with
    hplus | hminus
  · have hge := Int.le_of_dvd (by positivity) hplus
    have he : ((x : ℤ)-u)^2 + ((y : ℤ)-v)^2 = 0 := by linarith only [hxy',huv',hsum,hge]
    have hx0 : ((x : ℤ)-u)^2 = 0 := by nlinarith only [he,sq_nonneg ((y : ℤ)-v),sq_nonneg ((x : ℤ)-u)]
    have hy0 : ((y : ℤ)-v)^2 = 0 := by linarith only [he,hx0]
    exact ⟨by exact_mod_cast sub_eq_zero.mp (sq_eq_zero_iff.mp hx0),
      by exact_mod_cast sub_eq_zero.mp (sq_eq_zero_iff.mp hy0)⟩
  · have hp₁ : (0 : ℤ) < x * (u : ℤ) := by positivity
    have hp₂ : (0 : ℤ) < y * (v : ℤ) := by positivity
    have he := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hminus (by omega)
    have hEq : x*u = y*v := by exact_mod_cast sub_eq_zero.mp he
    exact ((Nat.not_even_iff_odd.mpr (hx.mul hu)) (hEq.symm ▸ hye.mul_right v)).elim

def dyadic (X : ℕ) := primesUpTo X \ primesUpTo (X/2)

lemma mem_dyadic {X p : ℕ} : p ∈ dyadic X ↔ p.Prime ∧ X < 2*p ∧ p ≤ X := by
  simp only [dyadic, primesUpTo, mem_sdiff, mem_filter, mem_Icc]
  constructor
  · rintro ⟨⟨⟨hlo,hhi⟩,hp⟩,hn⟩
    have := mt (fun hh => And.intro (And.intro hlo hh) hp) hn
    exact ⟨hp,by omega,hhi⟩
  · rintro ⟨hp,hlo,hhi⟩
    exact ⟨⟨⟨hp.two_le,hhi⟩,hp⟩,fun h => by have := h.1.2; omega⟩

def detected (b : ℤ) (q d p : ℕ) : Prop :=
  offender b q p ∧ ∃ u v : ℕ, Odd u ∧ u^2+v^2 = p ∧ d ∣ u

lemma small_count {X : ℕ} (hx : 4 ≤ X) (b : ℤ) (q d : ℕ) :
    multiples (samples false b X q) (probe false) d = count (dyadic X) (detected b q d) := by
  classical
  unfold multiples count
  apply congrArg Nat.cast
  refine card_bij (fun pt _ => normPair pt) ?_ ?_ ?_
  · intro pt hpt
    obtain ⟨hpt,hd⟩ := mem_filter.mp hpt
    rw [samples,mem_filter] at hpt
    obtain ⟨_,hu,hlo,hhi,hp,hb⟩ := hpt
    exact mem_select.mpr ⟨mem_dyadic.mpr ⟨hp,hlo,hhi⟩,hb,pt.1,pt.2,hu,rfl,hd⟩
  · intro left hl right hr he
    rw [mem_filter, samples, mem_filter] at hl hr
    have hp2 : 2 < normPair left := by have := hl.1.2.2.1; omega
    exact Prod.ext_iff.mpr (unique_odd hl.1.2.2.2.2.1 hp2 hl.1.2.1 hr.1.2.1 rfl he.symm)
  · intro p hp
    obtain ⟨hd,hb,u,v,hu,he,hdu⟩ := mem_select.mp hp
    obtain ⟨hprime,hlo,hhi⟩ := mem_dyadic.mp hd
    have hheight {w : ℕ} (hw : w^2 ≤ X) : w ∈ range (height X+1) :=
      mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor (Real.le_sqrt_of_sq_le (by exact_mod_cast hw))))
    refine ⟨(u,v),mem_filter.mpr ⟨?_,hdu⟩,he⟩
    rw [samples, mem_filter]
    refine ⟨mem_product.mpr ⟨hheight (w := u) (by omega),hheight (w := v) (by omega)⟩, ?_⟩
    rw [conditions, show normPair (u,v) = p from he]
    exact ⟨hu,hlo,hhi,hprime,hb⟩

end Conjectures.Goldbach.Anon12Artin_aux.Selberg
