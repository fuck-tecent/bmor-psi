import Mathlib

noncomputable section
namespace F513Real
open Polynomial NumberField Module
open scoped NumberField

def fZ : ℤ[X] := X^6-13*X^5+65*X^4-156*X^3+182*X^2-91*X+13
def f : ℚ[X] := fZ.map (Int.castRingHom ℚ)
theorem fZ_mon : fZ.Monic := by unfold fZ; monicity!
theorem fZ_deg : fZ.natDegree = 6 := by unfold fZ; compute_degree!
theorem f_mon : f.Monic := fZ_mon.map _
theorem f_deg : f.natDegree = 6 := (fZ_mon.natDegree_map _).trans fZ_deg
theorem f_rat : f = X^6-13*X^5+65*X^4-156*X^3+182*X^2-91*X+13 := by
  unfold f fZ
  simp

theorem p13 : Prime (13:ℤ) := Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 13)

theorem f_irred : Irreducible f := by
  unfold f
  rw [← IsPrimitive.Int.irreducible_iff_irreducible_map_cast fZ_mon.isPrimitive]
  apply irreducible_of_eisenstein_criterion (Ideal.isPrime_span_singleton_of_prime p13)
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

instance hir : Fact (Irreducible f) := ⟨f_irred⟩
abbrev K := AdjoinRoot f
abbrev R := 𝓞 K
def L : K := AdjoinRoot.root f
theorem degree : finrank ℚ K = 6 :=
  (AdjoinRoot.powerBasis f_mon.ne_zero).finrank.trans
    ((AdjoinRoot.powerBasis_dim f_mon.ne_zero).trans f_deg)

theorem L_eq : L^6-13*L^5+65*L^4-156*L^3+182*L^2-91*L+13=0 := by
  have h := (congrArg (AdjoinRoot.mk f) f_rat.symm).trans AdjoinRoot.mk_self
  simp only [map_add,map_sub,map_mul,map_pow,map_ofNat,AdjoinRoot.mk_X] at h
  exact h

theorem L_int : IsIntegral ℤ L := by
  refine ⟨fZ, fZ_mon, ?_⟩
  simpa only [fZ,eval₂_add,eval₂_sub,eval₂_mul,eval₂_ofNat,eval₂_pow,eval₂_X] using L_eq

def lam : R := ⟨L,L_int⟩
theorem lam_eq : lam^6-13*lam^5+65*lam^4-156*lam^3+182*lam^2-91*lam+13=0 := by
  apply Subtype.ext
  exact L_eq

end F513Real
