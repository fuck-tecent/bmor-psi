import Conjectures.Goldbach.KcTargetThm12Existence.V26MinorContrP3
import Conjectures.Goldbach.KcTargetThm12Existence.DeterminantFrame

open scoped BigOperators

namespace KcThm26.CM.MomentParams

noncomputable section

open ChowlaRUON ChowlaRMC Classical

variable (P : MomentParams)

private theorem partProd_factors {u v : Vertex} (hH : 4 ≤ P.H) (ha : P.allowed u v)
    {I : Finset ℕ} (hI : I ⊆ P.Jp) :
    Squarefree (P.partProd u v I) ∧
      (P.partProd u v I).primeFactors = I.image (P.incomingFactor u v) := by
  have hactive : IsActiveProd P.lam P.H P.Jp (incoming u v) :=
    (Finset.mem_filter.mp ha.2.1).2
  have hf := (factors_spec hactive).1
  have h := ADPARAMS_sqfree_prod I (P.incomingFactor u v)
    (fun i hi => (hf i (hI hi)).1) ((factors_inj hH hactive).mono hI)
  exact ⟨h.1, h.2.1⟩

private theorem partProd_dvd_incoming {u v : Vertex} (ha : P.allowed u v)
    {I : Finset ℕ} (hI : I ⊆ P.Jp) :
    P.partProd u v I ∣ incoming u v := by
  have hactive : IsActiveProd P.lam P.H P.Jp (incoming u v) :=
    (Finset.mem_filter.mp ha.2.1).2
  calc
    _ ∣ ∏ i ∈ P.Jp, P.incomingFactor u v i := Finset.prod_dvd_prod_of_subset _ _ _ hI
    _ = _ := (factors_spec hactive).2.symm

/-- In a fixed raw row, matched returns of the same proper product give a single
position class modulo that product. -/
theorem matched_returns_residue (hH : 4 ≤ P.H) {u v v' : Vertex}
    (hu : u ∈ P.states) (hv : v ∈ P.states) (hv' : v' ∈ P.states)
    (ha : P.allowed u v) (ha' : P.allowed u v') (hr : rawDet u v) (hr' : rawDet u v')
    (z : P.Memory) {I : Finset ℕ} (hI : I ⊆ P.Jp) {Z : ℕ}
    (hZ : P.partProd u v I = Z) (hZ' : P.partProd u v' I = Z)
    (hmatches : ∀ i ∈ I, P.matchesLine u z v i) (hmatches' : ∀ i ∈ I, P.matchesLine u z v' i) :
    Squarefree Z ∧ Z.Coprime u.2 ∧
      Int.ModEq (Z : ℤ) v.1.1 v'.1.1 ∧ Int.ModEq (Z : ℤ) v.1.2 v'.1.2 := by
  have hparts := P.partProd_factors hH ha hI
  have hparts' := P.partProd_factors hH ha' hI
  rw [hZ] at hparts
  rw [hZ'] at hparts'
  have hdiv := P.partProd_dvd_incoming ha hI
  have hdiv' := P.partProd_dvd_incoming ha' hI
  rw [hZ] at hdiv
  rw [hZ'] at hdiv'
  have har := P.allowed_arithmetic hH hu hv ha
  have har' := P.allowed_arithmetic hH hu hv' ha'
  have hZco := har.2.2.1.coprime_dvd_left hdiv
  have hdivv : Z ∣ v.2 := har.2.2.2.1 ▸ hdiv.trans (dvd_mul_right _ _)
  have hdivv' : Z ∣ v'.2 := har'.2.2.2.1 ▸ hdiv'.trans (dvd_mul_right _ _)
  have hper (p : ℕ) (hp : p ∈ Z.primeFactors) : ¬ (p : ℤ) ∣ -(u.2 : ℤ) := by
    intro h
    have hpd : p ∣ u.2 := by exact_mod_cast dvd_neg.mp h
    exact (Nat.prime_of_mem_primeFactors hp).not_dvd_one
      (hZco ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp) hpd)
  have hline : (Z : ℤ) ∣ det v.1 v'.1 := by
    apply KCSevenMinor.primeFactors_dvd_int hparts.1
    intro p hp
    let : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
    obtain ⟨i, hi, hpi⟩ := Finset.mem_image.mp (hparts.2 ▸ hp)
    obtain ⟨i', hi', hpi'⟩ := Finset.mem_image.mp (hparts'.2 ▸ hp)
    change P.incomingFactor u v i = p at hpi
    change P.incomingFactor u v' i' = p at hpi'
    have hlin : P.atPrime z p = some (line p v.1) := by
      exact hpi ▸ hmatches i hi
    have hlin' : P.atPrime z p = some (line p v'.1) := by
      exact hpi' ▸ hmatches' i' hi'
    exact (line_eq_iff (P.state_props hv).1 (P.state_props hv').1).mp
      (Option.some.inj (hlin.symm.trans hlin'))
  have hdet : (Z : ℤ) ∣ det u.1 v.1 - -(u.2 : ℤ) := by
    change det u.1 v.1 = (v.2 : ℤ) - (u.2 : ℤ) at hr
    rw [hr, sub_neg_eq_add, sub_add_cancel]
    exact_mod_cast hdivv
  have hdet' : (Z : ℤ) ∣ det u.1 v'.1 - -(u.2 : ℤ) := by
    change det u.1 v'.1 = (v'.2 : ℤ) - (u.2 : ℤ) at hr'
    rw [hr', sub_neg_eq_add, sub_add_cancel]
    exact_mod_cast hdivv'
  exact ⟨hparts.1, hZco, KCSevenMinor.det_same_residue hparts.1 hper hdet hdet' hline⟩

end

end KcThm26.CM.MomentParams

namespace KCSevenMinor

open ChowlaRMC

/-- Passing to the lattice frame with second basis vector scaled by the cofactor
preserves position congruence at a coprime returning modulus. -/
theorem lattice_coords_modEq {u v v' : Point} {d Z : ℕ} (hZ : 0 < Z)
    (hco : Z.Coprime d) (hd : (d : ℤ) ∣ det u v) (hd' : (d : ℤ) ∣ det u v')
    (h1 : Int.ModEq (Z : ℤ) v.1 v'.1) (h2 : Int.ModEq (Z : ℤ) v.2 v'.2) :
    Int.ModEq (Z : ℤ) (det u v / (d : ℤ)) (det u v' / (d : ℤ)) ∧
      Int.ModEq (Z : ℤ) (coord u v) (coord u v') := by
  have hdet : Int.ModEq (Z : ℤ) (det u v) (det u v') :=
    (h2.mul_left u.1).sub (h1.mul_left u.2)
  have hdet' : Int.ModEq (Z : ℤ) ((det u v / (d : ℤ)) * (d : ℤ))
      ((det u v' / (d : ℤ)) * (d : ℤ)) := by
    rw [Int.ediv_mul_cancel hd, Int.ediv_mul_cancel hd']
    exact hdet
  have hZn : 0 < (Z : ℤ) := by exact_mod_cast hZ
  have hgcd : Int.gcd (Z : ℤ) (d : ℤ) = 1 := by
    simpa only [Int.gcd, Int.natAbs_natCast] using hco.gcd_eq_one
  refine ⟨?_, (h1.mul_right (ChowlaRUON.wstar u).2).sub
    (h2.mul_right (ChowlaRUON.wstar u).1)⟩
  simpa only [hgcd, Int.natCast_one, Int.ediv_one] using Int.ModEq.cancel_right_div_gcd hZn hdet'

end KCSevenMinor
