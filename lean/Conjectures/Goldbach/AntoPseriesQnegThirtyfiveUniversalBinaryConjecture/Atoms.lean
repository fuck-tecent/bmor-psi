import Conjectures.Goldbach.AntoPseriesQnegThirtyfiveUniversalBinaryConjecture.ClassNumber

/-!
SPDX-License-Identifier: Apache-2.0
The sufficient conditions adapt Disc47.Atoms. The converse uses the order-two
class group. A product of two nonprincipal prime divisors is already principal.
-/

noncomputable section
namespace Disc35
namespace Atoms
variable {I J p q : Idl} {a b : R}

theorem one (hp : Prime p) (h : I*J = p) : I = 1 ∨ J = 1 :=
  (hp.irreducible.isUnit_or_isUnit h.symm).imp IsUnit.eq_one IsUnit.eq_one

theorem two_of_dvd (hp : Prime p) (hq : Prime q)
    (h : I*J = p*q) (hd : p ∣ I) : J = 1 ∨ J = q := by
  obtain ⟨K,hK⟩ := hd
  rw [hK,mul_assoc] at h
  have he := mul_left_cancel₀ hp.ne_zero h
  rcases one hq he with h₁|h₁
  · rw [h₁,one_mul] at he
    exact Or.inr he
  exact Or.inl h₁

theorem two (hp : Prime p) (hq : Prime q) (h : I*J = p*q) :
    I = 1 ∨ J = 1 ∨ I = p ∨ I = q := by
  have hd : p ∣ I*J := by rw [h];exact dvd_mul_right ..
  rcases hp.dvd_or_dvd hd with hi|hj
  · rcases two_of_dvd hp hq h hi with h₁|h₁
    · exact Or.inr (Or.inl h₁)
    rw [h₁] at h
    exact Or.inr (Or.inr (Or.inl (mul_right_cancel₀ hq.ne_zero h)))
  rcases two_of_dvd hp hq ((mul_comm ..).trans h) hj with h₁|h₁
  · exact Or.inl h₁
  exact Or.inr (Or.inr (Or.inr h₁))

theorem irred (hp : Prime p) (h : prin a = p*J)
    (hh : ∀ x y, prin x * prin y = p*J → IsUnit x ∨ IsUnit y) : Irreducible a := by
  constructor
  · intro ha
    rw [(prin_unit _).mpr ha] at h
    exact hp.not_isUnit (isUnit_iff_dvd_one.mpr ⟨J,h⟩)
  intro x y he
  exact hh x y (by rw [← prin_mul,← he,h])

theorem nonprincipal (hp : Prime p) (hi : J ≠ 0) (h : prin a = p*J)
    (hc : cl J ≠ 1) : cl p ≠ 1 := by
  intro he
  have hs := cl_mul hp.ne_zero hi
  rw [← h,prin,cl_span,he,one_mul] at hs
  exact hc hs.symm

theorem atom (hp : Prime p) (h : prin a = p) : Irreducible a := by
  refine irred hp (J:=1) (by rw [mul_one,h]) ?_
  intro x y he
  rw [mul_one] at he
  exact (one hp he).imp (prin_unit _).mp (prin_unit _).mp

theorem pair (hp : Prime p) (hq : Prime q) (h : prin a = p*q)
    (hc : cl q ≠ 1) : Irreducible a := by
  have hd := nonprincipal hp hq.ne_zero h hc
  refine irred hp h ?_
  intro x y he
  rcases two hp hq he with h₁|h₁|h₁|h₁
  · exact Or.inl ((prin_unit _).mp h₁)
  · exact Or.inr ((prin_unit _).mp h₁)
  · exact False.elim (hd ((cl_principal hp.ne_zero).mpr ⟨x,h₁.symm⟩))
  exact False.elim (hc ((cl_principal hq.ne_zero).mpr ⟨x,h₁.symm⟩))

theorem prime_factor (hn : I ≠ 0) (hu : I ≠ 1) :
    ∃ p : Idl, Prime p ∧ p ∣ I := by
  obtain ⟨p,hp,hd⟩ := WfDvdMonoid.exists_irreducible_factor
    (fun h => hu h.eq_one) hn
  exact ⟨p, UniqueFactorizationMonoid.irreducible_iff_prime.mp hp, hd⟩

theorem principal_divisor (ha : Irreducible a) (hd : I ∣ prin a) (hu : I ≠ 1)
    (hc : cl I = 1) : prin a = I := by
  have hi : I ≠ 0 := by
    rintro rfl
    exact prin_nz ha.ne_zero (zero_dvd_iff.mp hd)
  obtain ⟨x,rfl⟩ := (cl_principal hi).mp hc
  obtain ⟨y,he⟩ := prin_dvd.mp hd
  have hy := (ha.isUnit_or_isUnit he).resolve_left (fun h => hu ((prin_unit _).mpr h))
  rw [he,prin_mul,(prin_unit _).mpr hy,mul_one]

theorem cases_of_irreducible (ha : Irreducible a) :
    Prime (prin a) ∨
      ∃ p q : Idl, Prime p ∧ Prime q ∧ cl p ≠ 1 ∧ cl q ≠ 1 ∧ prin a = p*q := by
  obtain ⟨p,hp,hd⟩ := prime_factor (prin_nz ha.ne_zero)
    (fun h => ha.not_isUnit ((prin_unit _).mp h))
  have hp1 : p ≠ 1 := fun he => hp.not_isUnit (he.symm ▸ isUnit_one)
  by_cases h : cl p = 1
  · exact Or.inl ((principal_divisor ha hd hp1 h).symm ▸ hp)
  obtain ⟨J,hJ⟩ := hd
  have hj : J ≠ 0 := fun he => prin_nz ha.ne_zero (by rw [hJ,he,mul_zero])
  have hj1 : J ≠ 1 := by
    intro he
    rw [he,mul_one] at hJ
    exact h ((cl_principal hp.ne_zero).mpr ⟨a,hJ.symm⟩)
  obtain ⟨q,hq,hqd⟩ := prime_factor hj hj1
  have hprod : p*q ∣ prin a := by rw [hJ]; exact mul_dvd_mul_left _ hqd
  have hq1 : q ≠ 1 := fun he => hq.not_isUnit (he.symm ▸ isUnit_one)
  have hnq : cl q ≠ 1 := by
    intro he
    have heq := principal_divisor ha ((dvd_mul_left q p).trans hprod) hq1 he
    rw [heq] at hJ
    exact hp1 ((one hq hJ.symm).resolve_right hj1)
  have hu : p*q ≠ 1 := fun he => hp.not_isUnit (isUnit_iff_dvd_one.mpr ⟨q,he.symm⟩)
  exact Or.inr ⟨p,q,hp,hq,h,hnq,principal_divisor ha hprod hu
    (by rw [cl_mul hp.ne_zero hq.ne_zero]; exact nonprincipal_mul h hnq)⟩

end Atoms

theorem irreducible_iff (a : R35) :
    Irreducible a ↔ Prime (prin a) ∨
      ∃ p q : Idl, Prime p ∧ Prime q ∧ cl p ≠ 1 ∧ cl q ≠ 1 ∧ prin a = p*q := by
  refine ⟨Atoms.cases_of_irreducible, ?_⟩
  rintro (hp|⟨p,q,hp,hq,_,hc,h⟩)
  · exact Atoms.atom hp rfl
  exact Atoms.pair hp hq h hc

theorem pair_generator {p q : Idl} (hp : Prime p) (hq : Prime q)
    (hc : cl p ≠ 1) (hd : cl q ≠ 1) : ∃ a : R35, prin a = p*q ∧ Irreducible a := by
  have he : cl (p*q) = 1 := by
    rw [cl_mul hp.ne_zero hq.ne_zero]
    exact nonprincipal_mul hc hd
  obtain ⟨a,ha⟩ := (cl_principal (mul_ne_zero hp.ne_zero hq.ne_zero)).mp he
  exact ⟨a,ha.symm,Atoms.pair hp hq ha.symm hd⟩

end Disc35
end
