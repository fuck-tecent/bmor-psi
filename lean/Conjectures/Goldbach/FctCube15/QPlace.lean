import Mathlib

namespace FctCube15.Quintic
open Algebra

section
variable {O L : Type*} [CommRing O] [Field L]

theorem place (f : O →+* L) (hf : Function.Injective f) {p : O} (hp : Prime p) :
    ∃ B : ValuationSubring L, (∀ x : O, B.valuation (f x) ≤ 1) ∧ B.valuation (f p) < 1 := by
  let I := Ideal.span ({f.rangeRestrict p} : Set f.range)
  have hI : I ≠ ⊤ := by
    intro h
    obtain ⟨b,hb⟩ := isUnit_iff_exists_inv.mp (Ideal.span_singleton_eq_top.mp h)
    obtain ⟨x,hx⟩ := f.rangeRestrict_surjective b
    rw [←hx,←map_mul] at hb
    apply hp.not_isUnit
    refine isUnit_iff_exists_inv.mpr ⟨x,hf ?_⟩
    rw [map_one]
    exact congrArg Subtype.val hb
  obtain ⟨B,hB,hC⟩ := I.image_subset_nonunits_valuationSubring hI
  refine ⟨B,fun x => (B.valuation_le_one_iff _).mpr (hB ⟨x,rfl⟩),?_⟩
  exact B.mem_nonunits_iff.mp (hC ⟨f.rangeRestrict p,Ideal.subset_span (Set.mem_singleton _),rfl⟩)

variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] [IsDomain O] [IsPrincipalIdealRing O]
  {v : Valuation L Γ} {f : O →+* L} {p : O}

theorem val_one (hp : Prime p) (hv : ∀ x : O, v (f x) ≤ 1) (hpv : v (f p) < 1)
    {x : O} (h : ¬ p ∣ x) : v (f x) = 1 := by
  apply (hv x).eq_or_lt.resolve_right
  intro hx
  obtain ⟨a,b,hab⟩ := hp.coprime_iff_not_dvd.mpr h
  have hval := v.map_add (f (a*p)) (f (b*x))
  rw [←map_add,hab,map_one,map_one,map_mul,map_mul,map_mul,map_mul] at hval
  exact (not_lt_of_ge hval) (max_lt
    (lt_of_le_of_lt (mul_le_of_le_one_left' (hv a)) hpv)
    (lt_of_le_of_lt (mul_le_of_le_one_left' (hv b)) hx))

theorem val_pow (hp : Prime p) (hv : ∀ x : O, v (f x) ≤ 1) (hpv : v (f p) < 1)
    {x : O} (hx : x ≠ 0) : v (f x) = v (f p) ^ multiplicity p x := by
  obtain ⟨c,hc,h⟩ := (FiniteMultiplicity.of_prime_left hp hx).exists_eq_pow_mul_and_not_dvd
  conv => lhs; rw [hc,map_mul,map_pow,map_mul,map_pow,val_one hp hv hpv h,mul_one]

theorem val_power_even (hp : Prime p) (hf : Function.Injective f)
    (hv : ∀ x : O, v (f x) ≤ 1) (hpv : v (f p) < 1)
    {y a b : O} (hy : y ≠ 0) (hb : b ≠ 0)
    (he : v (f y) = (v (f a)/v (f b))^2) : Even (multiplicity p y) := by
  have hn (c : O) (hc : c ≠ 0) : v (f c) ≠ 0 :=
    v.ne_zero_iff.mpr (by intro h; apply hc; apply hf; rwa [map_zero])
  have ha : a ≠ 0 := by
    intro h
    apply hn y hy
    simpa [h] using he
  rw [div_pow,eq_div_iff (pow_ne_zero 2 (hn b hb)),val_pow hp hv hpv hy,
      val_pow hp hv hpv ha,val_pow hp hv hpv hb,←pow_mul,←pow_mul,←pow_add] at he
  have h := (pow_right_strictAnti₀ (lt_of_le_of_ne zero_le (hn p hp.ne_zero).symm) hpv).injective he
  rw [Nat.even_iff]
  omega
end

end FctCube15.Quintic
