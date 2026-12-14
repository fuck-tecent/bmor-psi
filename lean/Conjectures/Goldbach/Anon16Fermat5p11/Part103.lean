import Conjectures.Goldbach.Anon16Fermat5p11.Part100
import Conjectures.Goldbach.Anon16Fermat5p11.Part066

noncomputable section
namespace F511Quintic
open Polynomial NumberField IsDedekindDomain F511Half F511LocalVal
local instance hirForSignedEven : Fact (Irreducible F511Half.f) := F511Quintic.hir

theorem signed_even {A V : ℚ[X]} (hA : A.Monic) (hl : 1 ≤ A.natDegree)
    (hd : A.natDegree ≤ 2) (hv : A ∣ f-V^2) :
    EvenValuation (AdjoinRoot.mk f ((-1)^A.natDegree*A)) := by
  have hs := F511Norm.signed_norm_square f_monic hA hv
  intro v
  by_cases hbad : (5:O) ∈ v.asIdeal ∨ (11:O) ∈ v.asIdeal
  · exact bad_even hs v hbad
  obtain ⟨h5,h11⟩ := not_or.mp hbad
  have ha := small_mk_ne hA hd
  have hn (i : Fin 5) : (A.map (algebraMap ℚ K)).eval (betaIndex i) ≠ 0 := by
    rw [indexed_eval]
    exact (map_ne_zero_iff (galIndex i) (galIndex i).injective).mpr ha
  have hm : A.map (algebraMap ℚ K) ∣ f.map (algebraMap ℚ K) - (V.map (algebraMap ℚ K))^2 := by
    obtain ⟨R,hR⟩ := hv
    refine ⟨R.map (algebraMap ℚ K),?_⟩
    rw [← Polynomial.map_pow,← Polynomial.map_sub,hR,Polynomial.map_mul]
  have he := poly_parity (v.valuation K) betaIndex (indexed_int v) (indexed_diff v h5 h11)
    (quintic_vint v) (f_monic.map _) ((f_monic.natDegree_map _).trans f_deg)
    indexed_root (indexed_deriv v h5 h11) (hA.map _)
    (by rw [hA.natDegree_map];exact hl) (by rw [hA.natDegree_map];exact hd)
    hm hn (sum_even v ha hs) (galIndex.symm (1 : Gal(K/ℚ)))
  rw [indexed_eval,← signed_v,Equiv.apply_symm_apply] at he
  change Even (v.valuation K (AdjoinRoot.mk f ((-1)^A.natDegree*A))).log at he
  have hu : v.valuation K (AdjoinRoot.mk f ((-1)^A.natDegree*A)) ≠ 0 := by
    apply (v.valuation K).ne_zero_iff.mpr
    rw [map_mul,map_pow,map_neg,map_one]
    exact mul_ne_zero (by simp) ha
  obtain ⟨k,hk⟩ := he
  obtain ⟨z,hz⟩ := v.valuation_surjective K (WithZero.exp k)
  exact ⟨z,by rw [hz,pow_two,← WithZero.exp_add,← hk,WithZero.exp_log hu]⟩

end F511Quintic
