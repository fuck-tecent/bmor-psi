import Conjectures.Goldbach.Anon16Fermat5p11.Part010
import Conjectures.Goldbach.Anon16Fermat5p11.Part082
import Conjectures.Goldbach.Anon16Fermat5p11.Part075
import Conjectures.Goldbach.Anon16Fermat5p11.Part091
import Conjectures.Goldbach.Anon16Fermat5p11.Part050

noncomputable section
namespace F511Quintic
open Polynomial NumberField IsDedekindDomain F511Half F511LocalVal
local instance hirForSignedNorm : Fact (Irreducible F511Half.f) := F511Quintic.hir

theorem gal_card : Fintype.card Gal(K/ℚ) = 5 := by
  let _ := galois
  rw [← Nat.card_eq_fintype_card,IsGalois.card_aut_eq_finrank,degree]

def galIndex : Fin 5 ≃ Gal(K/ℚ) := (Fintype.equivFinOfCardEq gal_card).symm
def betaIndex (i : Fin 5) : K := galIndex i B

theorem indexed_eval (A : ℚ[X]) (i : Fin 5) :
    (A.map (algebraMap ℚ K)).eval (betaIndex i) = galIndex i (AdjoinRoot.mk f A) := by
  rw [betaIndex,eval_map_algebraMap,aeval_algHom_apply]
  exact congrArg (galIndex i) (AdjoinRoot.aeval_eq A)

theorem indexed_root (i : Fin 5) : (f.map (algebraMap ℚ K)).eval (betaIndex i) = 0 := by
  rw [indexed_eval,AdjoinRoot.mk_self,map_zero]

theorem indexed_deriv (v : HeightOneSpectrum O) (h5 : (5:O) ∉ v.asIdeal)
    (h11 : (11:O) ∉ v.asIdeal) (i : Fin 5) :
    v.valuation K ((derivative (f.map (algebraMap ℚ K))).eval (betaIndex i)) = 1 :=
  good_derivative v h5 h11 (indexed_root i)

theorem indexed_diff (v : HeightOneSpectrum O) (h5 : (5:O) ∉ v.asIdeal)
    (h11 : (11:O) ∉ v.asIdeal) (i j : Fin 5) (hne : i ≠ j) :
    v.valuation K (betaIndex i - betaIndex j) = 1 := by
  apply good_diff v (galIndex i).toAlgHom (galIndex j).toAlgHom
  · exact fun e => hne (galIndex.injective (AlgEquiv.coe_toAlgHom_injective e))
  · have h := indexed_deriv v h5 h11 i
    rw [derivative_map,eval_map_algebraMap] at h
    exact h

theorem indexed_int (v : HeightOneSpectrum O) (i : Fin 5) :
    v.valuation K (betaIndex i) ≤ 1 := v.valuation_le_one (betaAt (galIndex i).toAlgHom)

theorem quintic_vint (v : HeightOneSpectrum O) :
    VInt (v.valuation K) (f.map (algebraMap ℚ K)) := by
  have h : f.map (algebraMap ℚ K) =
      (fZ.map (algebraMap ℤ O)).map (algebraMap O K) := by
    rw [map_map,← IsScalarTower.algebraMap_eq ℤ O K,IsScalarTower.algebraMap_eq ℤ ℚ K,
        ← map_map,RingHom.ext_int (algebraMap ℤ ℚ) (Int.castRingHom ℚ),fZ_rat]
  intro n
  rw [h,coeff_map]
  exact v.valuation_le_one _

theorem small_mk_ne {A : ℚ[X]} (hA : A.Monic) (hd : A.natDegree ≤ 2) :
    AdjoinRoot.mk f A ≠ 0 := by
  intro he
  have hn := natDegree_le_of_dvd (AdjoinRoot.mk_eq_zero.mp he) hA.ne_zero
  rw [f_deg] at hn
  omega

theorem signed_v (v : HeightOneSpectrum O) (A : ℚ[X]) (σ : Gal(K/ℚ)) :
    v.valuation K (σ (AdjoinRoot.mk f ((-1)^A.natDegree*A))) =
      v.valuation K (σ (AdjoinRoot.mk f A)) := by
  simp only [map_mul,map_pow,map_neg,map_one,Valuation.map_neg,one_pow,one_mul]

private theorem log_sum (w : Fin 5 → Value) (hw : ∀ i, w i ≠ 0) (s : Finset (Fin 5)) :
    (∏ i ∈ s, w i).log = ∑ i ∈ s, (w i).log := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s h ih =>
    rw [Finset.prod_insert h,Finset.sum_insert h,WithZero.log_mul (hw i)
      (Finset.prod_ne_zero_iff.mpr fun j _ => hw j),ih]

theorem sum_even (v : HeightOneSpectrum O) {A : ℚ[X]} (ha : AdjoinRoot.mk f A ≠ 0)
    (h : IsSquare (Algebra.norm ℚ (AdjoinRoot.mk f ((-1)^A.natDegree*A)))) :
    Even (∑ i, (v.valuation K ((A.map (algebraMap ℚ K)).eval (betaIndex i))).log) := by
  let _ := galois
  let x := AdjoinRoot.mk f ((-1)^A.natDegree*A)
  have hx : x ≠ 0 := by
    unfold x
    rw [map_mul,map_pow,map_neg,map_one]
    exact mul_ne_zero (by simp) ha
  have hnorm : algebraMap ℚ K (Algebra.norm ℚ x) ≠ 0 :=
    map_ne_zero_of_mem_nonZeroDivisors _ (algebraMap ℚ K).injective
      (mem_nonZeroDivisors_iff_ne_zero.mpr (mt Algebra.norm_eq_zero_iff.mp hx))
  obtain ⟨c,hc⟩ := h
  have hs : Even (v.valuation K (algebraMap ℚ K (Algebra.norm ℚ x))).log := by
    apply log_even_of_square_value _ (b:=algebraMap ℚ K c) hnorm
    unfold x
    rw [hc,map_mul,map_mul,pow_two]
  have hprod := Algebra.norm_eq_prod_automorphisms ℚ x
  rw [← Fintype.prod_equiv galIndex (fun i => galIndex i x) (fun σ => σ x) (fun _ => rfl)] at hprod
  rw [hprod,map_prod,log_sum _ (fun i => (v.valuation K).ne_zero_iff.mpr
    (map_ne_zero_of_mem_nonZeroDivisors (galIndex i) (galIndex i).injective
     (mem_nonZeroDivisors_iff_ne_zero.mpr hx)))] at hs
  simp only [indexed_eval]
  simpa only [x,signed_v] using hs

end F511Quintic
