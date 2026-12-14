import Conjectures.Goldbach.Anon16Fermat5p11.Part074
import Mathlib.FieldTheory.Galois.Basic

section
noncomputable section
namespace F511Quintic
open F511Field F511Half Polynomial NumberField
local instance hirSplitting : Fact (Irreducible F511Half.f) := F511Quintic.hir

/- For t = zeta + zeta^(-1) the five roots correspond to
   the five pairs of nonzero residues modulo 11. -/
set_option maxHeartbeats 1300000 in
theorem real_factor {R : Type*} [CommRing R] (x t : R) (h : g t = 0) :
    g x = (x-t) * (x-(t^2-2)) * (x-(t^3-3*t)) * (x-(t^4-4*t^2+2)) *
      (x-(-t^4-t^3+3*t^2+2*t-1)) := by
  unfold g at *
  linear_combination
    ((t^3-2*t)*x^3 + (-t^6-t^5+5*t^4+4*t^3-7*t^2-3*t+1)*x^2 +
    (t^8+t^7-7*t^6-6*t^5+17*t^4+9*t^3-16*t^2-t+3)*x +
    (-t^9+8*t^7-21*t^5+19*t^3-3*t+1))*h

theorem g_splits : ((g (X:ℚ[X])).map (algebraMap ℚ K)).Splits := by
  have h : ((g (X:ℚ[X])).map (algebraMap ℚ K)) = g (X:K[X]) := by
    simp [g]
  have hT : g (C T) = 0 := by
    have hu := congrArg (C : K →+* K[X]) T_eq
    simpa only [g,map_add,map_sub,map_mul,map_pow,map_one,map_zero,map_ofNat] using hu
  rw [h,real_factor X _ hT]
  simp only [← map_pow, ← map_ofNat C, ← map_sub, ← map_add, ← map_neg, ← map_mul,
    ← map_one C]
  exact ((((Splits.X_sub_C _).mul (Splits.X_sub_C _)).mul (Splits.X_sub_C _)).mul
     (Splits.X_sub_C _)).mul (Splits.X_sub_C _)

theorem galois : IsGalois ℚ K := by
  have hn : (g (X : ℚ[X])) ≠ 0 := by
    have hm : (g (X : ℚ[X])).Monic := by unfold g; monicity!
    exact hm.ne_zero
  have hT : T ∈ (g (X:ℚ[X])).rootSet K := by
    rw [mem_rootSet_of_ne hn]
    simp only [g,map_add,map_sub,map_mul,map_pow,map_one,map_ofNat,aeval_X]
    exact T_eq
  have hsp : IsSplittingField ℚ K (g X) := by
    refine ⟨g_splits,top_unique ?_⟩
    rw [← adjoin_T]
    exact Algebra.adjoin_mono (Set.singleton_subset_iff.mpr hT)
  exact { to_isSeparable := inferInstance, to_normal := Normal.of_isSplittingField (g X) }

theorem splits : (f.map (algebraMap ℚ K)).Splits := by
  have := galois
  have hs := IsGalois.splits ℚ (AdjoinRoot.root f)
  erw [AdjoinRoot.minpoly_root f_monic.ne_zero, f_monic.leadingCoeff,inv_one,C_1,mul_one] at hs
  exact hs

end F511Quintic

end
end

section
noncomputable section
namespace F511Quintic
open F511Field F511Half Polynomial NumberField IsDedekindDomain
local instance hirGoodDerivative : Fact (Irreducible F511Half.f) := F511Quintic.hir

def quintic {R : Type*} [CommRing R] (x : R) :=
  x^5 + 3025*x^4 + 175*121^2*x^3 + 500*121^3*x^2 + 625*121^4*x + 3125*11^9
def dquintic {R : Type*} [CommRing R] (x : R) :=
  5*x^4 + 4*3025*x^3 + 3*175*121^2*x^2 + 2*500*121^3*x + 625*121^4

theorem derivative_bezout {R : Type*} [CommRing R] (x : R) (hx : quintic x = 0) :
    (5:R)^7*11^14 =
      (26*x^4 + 73931*x^3 + 53220035*x^2 + 13427627125*x + 1076666197750)*dquintic x := by
  unfold quintic at hx
  unfold dquintic
  linear_combination (-130*x^3 - 291005*x^2 - 147142050*x - 19571722775)*hx

theorem root_quintic {x : K} (hx : (f.map (algebraMap ℚ K)).eval x = 0) :
    quintic x = 0 := by
  simpa [f,quintic] using hx

theorem root_integral {x : K} (hx : (f.map (algebraMap ℚ K)).eval x = 0) :
    IsIntegral ℤ x := by
  refine ⟨fZ,fZ_monic,?_⟩
  simpa only [fZ,quintic,eval₂_add,eval₂_mul,eval₂_ofNat,eval₂_pow,eval₂_X]
    using root_quintic hx

theorem eval_derivative (x : K) :
    (derivative (f.map (algebraMap ℚ K))).eval x = dquintic x := by
  norm_num [f,dquintic,derivative_pow,derivative_mul,derivative_ofNat]
  <;> ring

theorem good_derivative (v : HeightOneSpectrum O) (h5 : (5:O) ∉ v.asIdeal)
    (h11 : (11:O) ∉ v.asIdeal) {x : K} (hx : (f.map (algebraMap ℚ K)).eval x = 0) :
    v.valuation K ((derivative (f.map (algebraMap ℚ K))).eval x) = 1 := by
  let y : O := ⟨x, root_integral hx⟩
  have hy : quintic y = 0 := by
    apply Subtype.ext
    exact root_quintic hx
  have he : dquintic x = algebraMap O K (dquintic y) := by
    change dquintic (algebraMap O K y) = _
    simp only [dquintic,map_add,map_mul,map_pow,map_ofNat]
  rw [eval_derivative, he,v.valuation_eq_one_iff_notMem]
  intro hc
  have h : (5:O)^7*11^14 ∈ v.asIdeal := by
    rw [derivative_bezout y hy]
    exact Ideal.mul_mem_left _ _ hc
  rcases v.isPrime.mem_or_mem h with h|h
  · exact h5 (v.isPrime.mem_of_pow_mem 7 h)
  · exact h11 (v.isPrime.mem_of_pow_mem 14 h)

end F511Quintic

end
end
