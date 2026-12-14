import Conjectures.Goldbach.Anon16Fermat5p11.Part065

noncomputable section
namespace F511Quintic
open F511Half Polynomial NumberField Module IsDedekindDomain
local instance hirForGoodDiff : Fact (Irreducible F511Half.f) := F511Quintic.hir

theorem root_sub_dvd_derivative {R : Type*} [CommRing R] [IsDomain R]
    {F : R[X]} {a b : R} (ha : F.eval a = 0) (hb : F.eval b = 0) (hne : a ≠ b) :
    a-b ∣ (derivative F).eval a := by
  obtain ⟨G,hG⟩ := dvd_iff_isRoot.mpr (show F.IsRoot a from ha)
  rw [hG,eval_mul,eval_sub,eval_X,eval_C] at hb
  obtain ⟨H,hH⟩ := dvd_iff_isRoot.mpr (show G.IsRoot b from
    (mul_eq_zero.mp hb).resolve_left (sub_ne_zero.mpr hne.symm))
  refine ⟨H.eval a,?_⟩
  rw [hG,derivative_mul,map_sub,derivative_X,derivative_C,sub_zero,one_mul,
    eval_add,eval_mul,eval_sub,eval_X,eval_C,sub_self,zero_mul,add_zero,
    hH,eval_mul,eval_sub,eval_X,eval_C]

def betaAt (σ : K →ₐ[ℚ] K) : O := ⟨σ B,B_int.map σ⟩

theorem betaAt_eval (σ : K →ₐ[ℚ] K) (P : ℤ[X]) :
    algebraMap O K (eval (betaAt σ) (P.map (algebraMap ℤ O))) = aeval (σ B) P := by
  rw [← eval₂_at_apply,← eval_map,map_map,
      ←IsScalarTower.algebraMap_eq ℤ O K,eval_map_algebraMap]
  rfl

theorem betaAt_zero (σ : K →ₐ[ℚ] K) :
    eval (betaAt σ) (fZ.map (algebraMap ℤ O)) = 0 := by
  apply IsFractionRing.injective O K
  rw [betaAt_eval,map_zero,←aeval_map_algebraMap ℚ,RingHom.ext_int (algebraMap ℤ ℚ) (Int.castRingHom ℚ),fZ_rat,aeval_algHom_apply]
  exact (congrArg σ (show aeval B f = 0 from
    (AdjoinRoot.aeval_eq f).trans AdjoinRoot.mk_self)).trans (map_zero σ)

theorem good_diff (P : HeightOneSpectrum O) (σ τ : K →ₐ[ℚ] K) (hne : σ ≠ τ)
    (hd : P.valuation K (aeval (σ B) (derivative f)) = 1) :
    P.valuation K (σ B - τ B) = 1 := by
  have hn : betaAt σ ≠ betaAt τ := by
    intro h
    exact hne (AdjoinRoot.algHom_ext (congrArg (algebraMap O K) h))
  obtain ⟨c,hc⟩ := root_sub_dvd_derivative (betaAt_zero σ) (betaAt_zero τ) hn
  have he := congrArg (algebraMap O K) hc
  rw [derivative_map,betaAt_eval,←aeval_map_algebraMap ℚ,←derivative_map,RingHom.ext_int (algebraMap ℤ ℚ) (Int.castRingHom ℚ),fZ_rat,
    map_mul,map_sub] at he
  rw [he,map_mul] at hd
  have hle : P.valuation K (σ B - τ B) ≤ 1 := by
    have hh := P.valuation_le_one (K:=K) (betaAt σ - betaAt τ)
    change P.valuation K (algebraMap O K (betaAt σ - betaAt τ)) ≤ 1 at hh
    rw [map_sub] at hh
    exact hh
  refine le_antisymm hle ?_
  change P.valuation K (σ B - τ B) * P.valuation K (algebraMap O K c) = 1 at hd
  have hc' : P.valuation K (algebraMap O K c) ≤ 1 := P.valuation_le_one c
  calc
    1 = _ := hd.symm
    _ ≤ P.valuation K (σ B - τ B) * 1 := by gcongr
    _ = _ := mul_one _
end F511Quintic
