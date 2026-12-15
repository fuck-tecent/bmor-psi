import Mathlib
/- Adapted from Anon16Fermat5p13.BField. -/

noncomputable section
namespace F543Real
open Polynomial NumberField Module
open scoped NumberField

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def fZ : ℤ[X] := X^21-43*X^20+860*X^19-10621*X^18+90687*X^17-567987*X^16+2701776*X^15-9970840*X^14+28915436*X^13-66335412*X^12+120609840*X^11-173376645*X^10+195747825*X^9-171655785*X^8+115000920*X^7-57500460*X^6+20764055*X^5-5167525*X^4+826804*X^3-76153*X^2+3311*X-43
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def f : ℚ[X] := fZ.map (Int.castRingHom ℚ)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem fZ_mon : fZ.Monic := by unfold fZ; monicity!
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem fZ_deg : fZ.natDegree = 21 := by unfold fZ; compute_degree!
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem f_mon : f.Monic := fZ_mon.map _
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem f_deg : f.natDegree = 21 := (fZ_mon.natDegree_map _).trans fZ_deg
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem f_rat : f = X^21-43*X^20+860*X^19-10621*X^18+90687*X^17-567987*X^16+2701776*X^15-9970840*X^14+28915436*X^13-66335412*X^12+120609840*X^11-173376645*X^10+195747825*X^9-171655785*X^8+115000920*X^7-57500460*X^6+20764055*X^5-5167525*X^4+826804*X^3-76153*X^2+3311*X-43 := by
  unfold f fZ
  simp

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem p43 : Prime (43:ℤ) := Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 43)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem f_irred : Irreducible f := by
  unfold f
  rw [← IsPrimitive.Int.irreducible_iff_irreducible_map_cast fZ_mon.isPrimitive]
  apply irreducible_of_eisenstein_criterion (Ideal.isPrime_span_singleton_of_prime p43)
  · rw [fZ_mon.leadingCoeff,Ideal.mem_span_singleton]
    decide
  · intro n hn
    have hl := coe_lt_degree.mp hn
    rw [fZ_deg] at hl
    rw [Ideal.mem_span_singleton]
    interval_cases n <;> norm_num [fZ, coeff_add,coeff_sub,coeff_mul_X_pow,coeff_mul_X,coeff_X_pow,coeff_X]
  · rw [← natDegree_pos_iff_degree_pos,fZ_deg]
    decide
  · rw [Ideal.span_singleton_pow,Ideal.mem_span_singleton]
    norm_num [fZ]
  · exact fZ_mon.isPrimitive

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
instance hir : Fact (Irreducible f) := ⟨f_irred⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
abbrev K := AdjoinRoot f
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
abbrev R := 𝓞 K
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def L : K := AdjoinRoot.root f
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem degree : finrank ℚ K = 21 :=
  (AdjoinRoot.powerBasis f_mon.ne_zero).finrank.trans
    ((AdjoinRoot.powerBasis_dim f_mon.ne_zero).trans f_deg)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem L_eq : L^21-43*L^20+860*L^19-10621*L^18+90687*L^17-567987*L^16+2701776*L^15-9970840*L^14+28915436*L^13-66335412*L^12+120609840*L^11-173376645*L^10+195747825*L^9-171655785*L^8+115000920*L^7-57500460*L^6+20764055*L^5-5167525*L^4+826804*L^3-76153*L^2+3311*L-43=0 := by
  have h := (congrArg (AdjoinRoot.mk f) f_rat.symm).trans AdjoinRoot.mk_self
  simp only [map_add,map_sub,map_mul,map_pow,map_ofNat,AdjoinRoot.mk_X] at h
  exact h

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem L_int : IsIntegral ℤ L := by
  refine ⟨fZ, fZ_mon, ?_⟩
  simpa only [fZ,eval₂_add,eval₂_sub,eval₂_mul,eval₂_ofNat,eval₂_pow,eval₂_X] using L_eq

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def lam : R := ⟨L,L_int⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem lam_eq : lam^21-43*lam^20+860*lam^19-10621*lam^18+90687*lam^17-567987*lam^16+2701776*lam^15-9970840*lam^14+28915436*lam^13-66335412*lam^12+120609840*lam^11-173376645*lam^10+195747825*lam^9-171655785*lam^8+115000920*lam^7-57500460*lam^6+20764055*lam^5-5167525*lam^4+826804*lam^3-76153*lam^2+3311*lam-43=0 := by
  apply Subtype.ext
  exact L_eq

end F543Real
