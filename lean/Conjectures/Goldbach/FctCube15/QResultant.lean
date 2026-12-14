import Conjectures.Goldbach.FctCube15.QTheta

open Polynomial Algebra NumberField Module

namespace FctCube15.Quintic

theorem norm_resultant {L : Type*} [Field L] [Algebra ℚ L] [FiniteDimensional ℚ L]
    (B : PowerBasis ℚ L) (U : ℚ[X]) :
    Algebra.norm ℚ (aeval B.gen U) = Polynomial.resultant (minpoly ℚ B.gen) U := by
  classical
  let φ := algebraMap ℚ ℂ
  have hm := minpoly.monic B.isIntegral_gen
  apply φ.injective
  rw [Algebra.norm_eq_prod_embeddings ℚ ℂ, ← resultant_map_map,← hm.natDegree_map φ,
    resultant_eq_prod_eval _ _ _ natDegree_map_le (IsAlgClosed.splits _),
    (hm.map φ).leadingCoeff,one_pow,one_mul]
  rw [Fintype.prod_equiv B.liftEquiv' (fun σ : L →ₐ[ℚ] ℂ => σ (aeval B.gen U))
    (fun x => (U.map φ).eval x) ?_]
  · rw [Finset.prod_mem_multiset _ _ (U.map φ).eval (fun _ => rfl),
      Finset.prod_eq_multiset_prod, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr]
    exact nodup_roots (.map (Algebra.IsSeparable.isSeparable ℚ B.gen))
  · intro σ
    rw [← aeval_algHom_apply,PowerBasis.liftEquiv'_apply_coe,aeval_def,eval_map]

theorem res_eq_of_dvd_sub {U f g : ℚ[X]} (hu : U.Monic) (h : U ∣ f-g) :
    resultant U f = resultant U g := by
  obtain ⟨p,hp⟩ := h
  let n := f.natDegree + g.natDegree + p.natDegree + U.natDegree
  have hh (W : ℚ[X]) (hw : W.natDegree ≤ n) :
      resultant U W = resultant U W U.natDegree n := by
    have e := resultant_add_right_deg U W U.natDegree W.natDegree (n-W.natDegree) le_rfl
    rw [Nat.add_sub_of_le hw,← leadingCoeff,hu.leadingCoeff,one_pow,one_mul] at e
    exact e.symm
  rw [hh f (by unfold n; omega),hh g (by unfold n; omega)]
  have e : f = g + U*p := by rw [← hp]; ring
  rw [e]
  exact resultant_add_mul_right U g p _ _ (by unfold n; omega) le_rfl

theorem norm_square {U V : ℚ[X]} (hu : U.Monic) (hd : U.natDegree = 2)
    (he : U ∣ V^2+CD.A*V-X^5) :
    aeval theta U ≠ 0 ∧ IsSquare (Algebra.norm ℚ (aeval theta U)) := by
  have hn : aeval theta U ≠ 0 := by
    intro h
    have hh := natDegree_le_of_dvd (minpoly.dvd ℚ theta h) hu.ne_zero
    rw [theta_degree,hd] at hh
    omega
  refine ⟨hn,?_⟩
  let W := 2*V+CD.A
  have hr : U ∣ CD.F-W^2 := by
    obtain ⟨p,hp⟩ := he
    refine ⟨-4*p,?_⟩
    unfold W CD.F
    linear_combination -4*hp
  have hres : resultant U CD.F = (resultant U W)^2 := by
    rw [res_eq_of_dvd_sub hu hr]
    by_cases hw : W = 0
    · rw [hw]
      norm_num [hd,resultant_zero_right]
    exact resultant_pow_right U W _ 2 le_rfl (pow_ne_zero _ (leadingCoeff_ne_zero.mpr hw))
  have hh := norm_resultant theta_pb U
  rw [theta_pb_gen,theta_degree,theta_min,resultant_C_mul_left,resultant_comm,hd] at hh
  have heq : resultant U CD.F 2 5 = (resultant U W)^2 := by
    simpa only [hd,curve_degree] using hres
  rw [hh,heq]
  apply (isSquare_iff_exists_sq _).mpr
  refine ⟨1/4 * resultant U W,?_⟩
  ring

end FctCube15.Quintic
