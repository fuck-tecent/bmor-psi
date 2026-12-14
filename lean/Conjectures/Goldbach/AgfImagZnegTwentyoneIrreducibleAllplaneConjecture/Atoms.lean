import Mathlib
import Conjectures.Goldbach.AgfImagZnegTwentyoneIrreducibleAllplaneConjecture.Pairs

-- Adapted for the field of discriminant -84 from andrewli06, ed5f9ad1f, Atoms.lean.
open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Irred21

open Mine41 Real Residues Sums MaynardFiniteRay

variable {I J p H F D : Idl} {B L X m n : ℝ} {a b z r : R} {u : Bool} {T : Finset Idl}


namespace Atoms

variable {q v : Idl}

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

theorem three_aux (hp : Prime p) (hq : Prime q) (hv : Prime v)
    (hc : cl p ≠ 1) (hd : cl q ≠ 1) (he : cl v ≠ 1)
    (h : prin a * prin b = p*(q*v)) (ha : p ∣ prin a) : IsUnit b := by
  obtain ⟨J,hJ⟩ := ha
  rw [hJ,mul_assoc,mul_comm J] at h
  have ht := mul_left_cancel₀ hp.ne_zero h
  rcases two hq hv ht with h₁|h₁|h₁|h₁
  · exact (prin_unit _).mp h₁
  · rw [h₁,mul_one] at hJ
    exact False.elim (hc ((cl_principal hp.ne_zero).mpr ⟨a,hJ.symm⟩))
  · exact False.elim (hd ((cl_principal hq.ne_zero).mpr ⟨b,h₁.symm⟩))
  exact False.elim (he ((cl_principal hv.ne_zero).mpr ⟨b,h₁.symm⟩))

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

theorem triple (hp : Prime p) (hq : Prime q) (hv : Prime v) (h : prin a = p*(q*v))
    (hc : cl q ≠ 1) (hd : cl v ≠ 1) (he : cl (q*v) ≠ 1) : Irreducible a := by
  have ht := nonprincipal hp (mul_ne_zero hq.ne_zero hv.ne_zero) h he
  refine irred hp h ?_
  intro x y hx
  have hu : p ∣ prin x * prin y := by rw [hx];exact dvd_mul_right ..
  rcases hp.dvd_or_dvd hu with hy|hy
  · exact Or.inr (three_aux hp hq hv ht hc hd hx hy)
  exact Or.inl (three_aux hp hq hv ht hc hd ((mul_comm ..).trans hx) hy)

theorem ram_cancel (hj : J ≠ 0) (hc : cl J ≠ cl ram) : cl (ram*J) ≠ 1 := by
  intro h
  have he := cl_mul ram_nz ram_nz
  rw [← sq,ram_sq,cl_span] at he
  rw [cl_mul ram_nz hj] at h
  exact hc (mul_left_cancel (h.trans he))

end Atoms

def Mode (u : Bool) (F : Idl) := F = 1 ∨ (u = false ∧ F = ram)

theorem favor_irred (hf : Mode u F) (hp : Prime p)
    (h : prin a = p*(F*J)) (hs : Favor u J) : Irreducible a := by
  rcases hf with rfl|⟨rfl,rfl⟩
  · rw [one_mul] at h
    rcases hs with rfl|⟨hj,hc,_⟩|⟨_,q,v,hq,hv,rfl,hc,hd,he⟩
    · rw [mul_one] at h
      exact Atoms.atom hp h
    · exact Atoms.pair hp hj h hc
    exact Atoms.triple hp hq hv h hc hd he
  rcases hs with rfl|⟨hj,hc,hd⟩|⟨he,_⟩
  · rw [mul_one] at h
    exact Atoms.pair hp ram_prime h ram_nonprincipal
  · exact Atoms.triple hp ram_prime hj h ram_nonprincipal hc
      (Atoms.ram_cancel hj.ne_zero (hd.resolve_left (by decide)))
  contradiction

end Irred21
