import Mathlib
import Conjectures.Goldbach.AgocImagQnegFortysevenAllplaneIrreducibleConjecture.Pairs

/-!
SPDX-License-Identifier: Apache-2.0
Adapted from andrewli06, AgfImagZnegFourteenIrreducibleAllplaneConjecture.Atoms.
Source revision ed5f9ad1fae47b9e47e3f3ddefb47291e498e689.
-/


open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Disc47

open Mine41 Real Residues Sums MaynardFiniteRay

variable {I J p H F D : Idl} {B L X m n : ℝ} {a b z r : R} {u : Cl} {T : Finset Idl}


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

lemma pair_divisors (hq : Prime q) (hv : Prime v) (h : I ∣ q*v) :
    I = 1 ∨ I = q ∨ I = v ∨ I = q*v := by
  obtain ⟨J,hJ⟩ := h
  rcases two hq hv hJ.symm with he|he|he|he
  · exact Or.inl he
  · rw [he,mul_one] at hJ
    exact Or.inr (Or.inr (Or.inr hJ.symm))
  · exact Or.inr (Or.inl he)
  exact Or.inr (Or.inr (Or.inl he))

lemma split_divisor (hf : Prime F) (h : I ∣ F*J) :
    I ∣ J ∨ ∃ T : Idl, I = F*T ∧ T ∣ J := by
  obtain ⟨D,hd⟩ := h
  have hh : F ∣ I*D := hd ▸ (dvd_mul_right F J)
  rcases hf.dvd_or_dvd hh with ⟨T,ht⟩|⟨T,ht⟩
  · rw [ht,mul_assoc] at hd
    exact Or.inr ⟨T,ht,D,mul_left_cancel₀ hf.ne_zero hd⟩
  rw [ht,mul_left_comm] at hd
  exact Or.inl ⟨T,mul_left_cancel₀ hf.ne_zero hd⟩

lemma outside (hf : F ≠ 0) (hj : J ≠ 0) (hc : cl J ∈ clear (cl F)⁻¹) :
    cl (F*J) ≠ 1 := by
  rw [cl_mul hf hj]
  exact fun h => (mem_clear.mp hc).1 (eq_inv_of_mul_eq_one_right h)

lemma small_divisor (hf : Prime F) (hq : Prime q) (hv : Prime v) (hn : cl F ≠ 1)
    (hc : cl q ∈ clear (cl F)⁻¹) (hd : cl v ∈ clear (cl F)⁻¹)
    (he : cl (q*v) ∈ clear (cl F)⁻¹) (hh : prin b ∣ F*(q*v)) : IsUnit b := by
  have hu : cl (prin b) = 1 := cl_span _
  rcases split_divisor hf hh with hh|⟨T,ht,hh⟩
  · rcases pair_divisors hq hv hh with hx|hx|hx|hx
    · exact (prin_unit b).mp hx
    · exact False.elim ((mem_clear.mp hc).2 (hx ▸ hu))
    · exact False.elim ((mem_clear.mp hd).2 (hx ▸ hu))
    exact False.elim ((mem_clear.mp he).2 (hx ▸ hu))
  rw [ht] at hu
  rcases pair_divisors hq hv hh with hx|hx|hx|hx
  · rw [hx,mul_one] at hu
    contradiction
  · rw [hx] at hu
    exact False.elim (outside hf.ne_zero hq.ne_zero hc hu)
  · rw [hx] at hu
    exact False.elim (outside hf.ne_zero hv.ne_zero hd hu)
  rw [hx] at hu
  exact False.elim (outside hf.ne_zero (mul_ne_zero hq.ne_zero hv.ne_zero) he hu)

theorem quartet (hp : Prime p) (hf : Prime F) (hq : Prime q) (hv : Prime v)
    (h : prin a = p*(F*(q*v))) (hn : cl F ≠ 1)
    (hc : cl q ∈ clear (cl F)⁻¹) (hd : cl v ∈ clear (cl F)⁻¹)
    (he : cl (q*v) ∈ clear (cl F)⁻¹) : Irreducible a := by
  refine irred hp h ?_
  intro x y hx
  have hu : p ∣ prin x * prin y := by rw [hx];exact dvd_mul_right ..
  rcases hp.dvd_or_dvd hu with ⟨T,hT⟩|⟨T,hT⟩
  · rw [hT,mul_assoc] at hx
    exact Or.inr (small_divisor hf hq hv hn hc hd he
      (show prin y ∣ F*(q*v) by rw [← mul_left_cancel₀ hp.ne_zero hx];exact dvd_mul_left ..))
  rw [mul_comm (prin x),hT,mul_assoc] at hx
  exact Or.inl (small_divisor hf hq hv hn hc hd he
    (show prin x ∣ F*(q*v) by rw [← mul_left_cancel₀ hp.ne_zero hx];exact dvd_mul_left ..))

end Atoms

def Mode (u : Cl) (F : Idl) :=
  F = 1 ∨ (Prime F ∧ cl F ≠ 1 ∧ u = (cl F)⁻¹ ∧ ell F ≤ 1)

theorem favor_irred (hf : Mode u F) (hp : Prime p)
    (h : prin a = p*(F*J)) (hs : Favor u J) : Irreducible a := by
  rcases hf with rfl|⟨hf,hn,rfl,_⟩
  · rw [one_mul] at h
    rcases hs with rfl|⟨hj,hc⟩|⟨q,v,hq,hv,rfl,hc,hd,he⟩
    · rw [mul_one] at h
      exact Atoms.atom hp h
    · exact Atoms.pair hp hj h (mem_clear.mp hc).2
    exact Atoms.triple hp hq hv h (mem_clear.mp hc).2 (mem_clear.mp hd).2 (mem_clear.mp he).2
  rcases hs with rfl|⟨hj,hc⟩|⟨q,v,hq,hv,rfl,hc,hd,he⟩
  · rw [mul_one] at h
    exact Atoms.pair hp hf h hn
  · exact Atoms.triple hp hf hj h hn (mem_clear.mp hc).2
      (Atoms.outside hf.ne_zero hj.ne_zero hc)
  exact Atoms.quartet hp hf hq hv h hn hc hd he

end Disc47
