import Mathlib

open NumberField Polynomial Height Finset

namespace Ms19HeightPolynomialCore

variable {K : Type} [Field K] [NumberField K]

/- Integer pencil on the lattices O and (n,a). Evaluating at t gives the
norm of nt-a, divided by the signed index, not a power of the index. -/
set_option maxHeartbeats 1800000 in
private lemma pencil (n : ℕ) (hn : n ≠ 0) (a : 𝓞 K) :
    ∃ (P : ℤ[X]) (r : ℤ), r ≠ 0 ∧
      r.natAbs = (Ideal.span {(n : 𝓞 K),a}).absNorm ∧
      ∀ t : ℤ, r * P.eval t = Algebra.norm ℤ ((t : 𝓞 K) * n - a) := by
  classical
  let J := Ideal.span {(n : 𝓞 K),a}
  have h₁ : (n : 𝓞 K) ∈ J := Ideal.subset_span (by simp)
  have h₂ : a ∈ J := Ideal.subset_span (by simp)
  have hJ : J ≠ ⊥ := by
    intro h
    rw [h, Submodule.mem_bot] at h₁
    exact hn (by exact_mod_cast h₁)
  let b := RingOfIntegers.basis K
  let e : 𝓞 K ≃ₗ[ℤ] J := b.equiv (Ideal.selfBasis b J hJ) (Equiv.refl _)
  let B : 𝓞 K →ₗ[ℤ] 𝓞 K :=
    (Submodule.subtype J).restrictScalars ℤ ∘ₗ AddMonoidHom.toIntLinearMap (e : 𝓞 K →+ J)
  have hB : (LinearMap.det B).natAbs = J.absNorm := Ideal.natAbs_det_equiv J e
  let F := fun (c : 𝓞 K) (hc : c ∈ J) =>
    e.symm.toLinearMap.comp ((Algebra.lmul ℤ (𝓞 K) c).codRestrict
      (J.restrictScalars ℤ) (fun z => J.mul_mem_right z hc))
  have hF (c : 𝓞 K) (hc : c ∈ J) (z : 𝓞 K) : B (F c hc z) = c * z := by
    change (↑(e (e.symm ⟨c * z, J.mul_mem_right z hc⟩)) : 𝓞 K) = c * z
    rw [e.apply_symm_apply]
  let M := LinearMap.toMatrix b b (F n h₁)
  let N := LinearMap.toMatrix b b (F a h₂)
  let P : ℤ[X] := Matrix.det (Matrix.of fun i j => X * C (M i j) - C (N i j))
  refine ⟨P, LinearMap.det B, ?_, hB, ?_⟩
  · intro hz
    exact hJ (Ideal.absNorm_eq_zero_iff.mp (hB.symm.trans (by rw [hz]; rfl)))
  intro t
  have hd : P.eval t = LinearMap.det (t • F n h₁ - F a h₂) := by
    change (evalRingHom t) (Matrix.det _) = _
    rw [RingHom.map_det, ← LinearMap.det_toMatrix b, map_sub, map_smul]
    congr 1
    ext i j
    change eval t (X * C (M i j) - C (N i j)) = t * M i j - N i j
    rw [eval_sub, eval_mul, eval_X, eval_C, eval_C]
  rw [hd, ← LinearMap.det_comp, Algebra.norm_apply]
  congr 1
  apply LinearMap.ext
  intro z
  rw [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    map_sub, map_smul, hF _ h₁, hF _ h₂, zsmul_eq_mul]
  change (t : 𝓞 K) * (n * z) - a * z = ((t : 𝓞 K) * n - a) * z
  ring

private lemma prodnorm (c : 𝓞 K) :
    (Algebra.norm ℤ c : ℂ) = ∏ σ : K →+* ℂ, σ c := by
  rw [Fintype.prod_equiv (RingHom.equivRatAlgHom K ℂ) (fun σ => σ c)
    (fun φ => φ c) (fun _ => rfl), ← Algebra.norm_eq_prod_embeddings, ← Algebra.coe_norm_int]
  simp

private noncomputable def lin (n : ℕ) (a : 𝓞 K) (σ : K →+* ℂ) : ℂ[X] :=
  C (n : ℂ) * X + C (-(σ a))

private lemma interpolation (n : ℕ) (a : 𝓞 K) (r : ℤ) (P : ℤ[X])
    (h : ∀ t : ℤ, r * P.eval t = Algebra.norm ℤ ((t : 𝓞 K) * n - a)) :
    C (r : ℂ) * P.map (algebraMap ℤ ℂ) = ∏ σ : K →+* ℂ, lin n a σ := by
  classical
  refine Polynomial.eq_of_infinite_eval_eq _ _ ?_
  refine (Set.infinite_range_of_injective (Int.cast_injective (α := ℂ))).mono ?_
  rintro _ ⟨t,rfl⟩
  change eval (t : ℂ) _ = eval (t : ℂ) _
  rw [eval_mul, eval_C, eval_map, eval₂_at_intCast]
  change (r : ℂ) * ((P.eval t : ℤ) : ℂ) = _
  rw [← Int.cast_mul, h, prodnorm]
  change _ = (evalRingHom (t : ℂ)) _
  rw [map_prod]
  refine Finset.prod_congr rfl ?_
  intro σ _
  change σ (((t : 𝓞 K) * n - a : 𝓞 K) : K) = eval (t : ℂ) (lin n a σ)
  simp [lin, mul_comm, sub_eq_add_neg]

private lemma mahler_prod {ι : Type} (f : ι → ℂ[X]) (S : Finset ι) :
    (∏ i ∈ S, f i).mahlerMeasure = ∏ i ∈ S, (f i).mahlerMeasure := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [prod_insert hx, prod_insert hx, mahlerMeasure_mul, ih]

private lemma arch (n : ℕ) (a : 𝓞 K) :
    (∏ σ : K →+* ℂ, lin n a σ).mahlerMeasure =
      ∏ v : InfinitePlace K, (⨆ i, v (![(a : K),(n : K)] i)) ^ v.mult := by
  classical
  rw [mahler_prod, ← Finset.prod_fiberwise univ InfinitePlace.mk
    (fun σ => (lin n a σ).mahlerMeasure)]
  refine Finset.prod_congr rfl ?_
  intro v _
  have hm : (⨆ i, v (![(a : K),(n : K)] i)) = max (n : ℝ) (v a) := by
    apply eq_of_forall_ge_iff
    intro y
    simp [ciSup_le_iff, Fin.forall_fin_two, and_comm]
  rw [hm, ← InfinitePlace.card_filter_mk_eq, ← prod_const]
  refine Finset.prod_congr rfl ?_
  intro σ hσ
  rw [← (Finset.mem_filter.mp hσ).2, InfinitePlace.apply, lin,
    mahlerMeasure_C_mul_X_add_C, norm_neg, Complex.norm_natCast]

private lemma height_eq (x : K) (n : ℕ) (hn : n ≠ 0) (a : 𝓞 K) (h : (n : K) * x = a)
    (r : ℤ) (hr : r.natAbs = (Ideal.span {(n : 𝓞 K),a}).absNorm) :
    ‖(r : ℂ)‖ * mulHeight₁ x = (∏ σ : K →+* ℂ, lin n a σ).mahlerMeasure := by
  classical
  have hv (i : Fin 2) : (![a,n] i : K) = ![(a : K),n] i := by fin_cases i <;> rfl
  have hs : ‖(r : ℂ)‖ * ∏ᶠ w : FinitePlace K, ⨆ i, w (![(a : K),(n : K)] i) = 1 := by
    have hr' : ‖(r : ℂ)‖ = (r.natAbs : ℝ) := by
      rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs, Nat.cast_natAbs, Int.cast_abs]
    rw [hr', hr]
    simpa [hv] using NumberField.absNorm_mul_finprod_finitePlace_eq_one
      (show ![a,n] ≠ 0 by simp [hn])
  rw [← mul_div_cancel_left₀ x (by exact_mod_cast hn : (n : K) ≠ 0), h,
    mulHeight₁_div_eq_mulHeight, NumberField.mulHeight_eq (by simp [hn]), arch,
    mul_left_comm, hs, mul_one]

private lemma root (x : K) (n : ℕ) (a : 𝓞 K) (h : (n : K) * x = a)
    (P : ℤ[X]) (r : ℤ) (hr : r ≠ 0)
    (he : C (r : ℂ) * P.map (algebraMap ℤ ℂ) = ∏ σ : K →+* ℂ, lin n a σ) :
    aeval x P = 0 := by
  classical
  let σ := Classical.choice (inferInstance : Nonempty (K →+* ℂ))
  have hz : eval (σ x) (∏ τ : K →+* ℂ, lin n a τ) = 0 := by
    change (evalRingHom (σ x)) _ = 0
    rw [map_prod]
    refine Finset.prod_eq_zero (Finset.mem_univ σ) ?_
    change eval (σ x) (lin n a σ) = 0
    rw [lin, eval_add, eval_mul, eval_C, eval_X, eval_C, ← h, map_mul, map_natCast, add_neg_cancel]
  rw [← he, eval_mul, eval_C, eval_map_algebraMap] at hz
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr
  have hzero := (mul_eq_zero.mp hz).resolve_left hr'
  let f : K →ₐ[ℤ] ℂ := { toRingHom := σ, commutes' := by intro z; simp }
  apply f.injective
  rw [map_zero]
  exact (aeval_algHom_apply f x P).symm.trans hzero

private lemma degreeBound (n : ℕ) (a : 𝓞 K) (P : ℤ[X]) (r : ℤ) (hr : r ≠ 0)
    (he : C (r : ℂ) * P.map (algebraMap ℤ ℂ) = ∏ σ : K →+* ℂ, lin n a σ) :
    P.natDegree ≤ Module.finrank ℚ K := by
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr
  have hin : Function.Injective (algebraMap ℤ ℂ) := Int.cast_injective
  rw [← natDegree_map_eq_of_injective hin P, ← natDegree_C_mul hr', he]
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  calc
    _ ≤ ∑ _σ : K →+* ℂ, 1 := by
      refine Finset.sum_le_sum ?_
      intro σ _
      unfold lin
      exact natDegree_add_le_of_degree_le
        ((natDegree_C_mul_le _ _).trans (natDegree_X_le)) (by simp)
    _ = _ := by simp [NumberField.Embeddings.card]

end Ms19HeightPolynomialCore

set_option maxHeartbeats 1200000 in
theorem Conjectures.Erdos.Ms19HeightPolynomial : (
by
  classical
  exact
    ∀ (K : Type) [Field K] [NumberField K],
    ∀ D : ℕ, 1 ≤ D → Module.finrank ℚ K ≤ D →
    ∀ L : ℝ, 0 ≤ L → ∀ x : K,
    Height.logHeight₁ x / (Module.finrank ℚ K : ℝ) ≤ L →
    ∃ P : Polynomial ℤ, P ≠ 0 ∧ P.natDegree ≤ D ∧
      P.eval₂ (Int.castRingHom K) x = 0 ∧
      ∀ j : ℕ, |(P.coeff j : ℝ)| ≤ (2 : ℝ)^D * Real.exp (D * L)
) := by
  classical
  intro K _ _ D _ hD L hL x hx
  obtain ⟨n,hn,a,ha,_⟩ :=
    NumberField.exists_nat_ne_zero_exists_integer_mul_eq_and_absNorm_span_eq_pow x
  obtain ⟨P,r,hr,hJ,h⟩ := Ms19HeightPolynomialCore.pencil n hn a
  have he := Ms19HeightPolynomialCore.interpolation n a r P h
  have hP := (Ms19HeightPolynomialCore.degreeBound n a P r hr he).trans hD
  have hroot := Ms19HeightPolynomialCore.root x n a ha P r hr he
  have hM : (P.map (algebraMap ℤ ℂ)).mahlerMeasure = mulHeight₁ x := by
    have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr
    apply mul_left_cancel₀ (norm_ne_zero_iff.mpr hr')
    rw [Ms19HeightPolynomialCore.height_eq x n hn a ha r hJ, ← he, mahlerMeasure_mul,
      mahlerMeasure_const]
  have hp : P ≠ 0 := by
    intro h0
    rw [h0, Polynomial.map_zero, mahlerMeasure_zero] at hM
    exact (mulHeight₁_pos x).ne hM
  have hepos : 0 < (Module.finrank ℚ K : ℝ) := by
    exact_mod_cast (Module.finrank_pos : 0 < Module.finrank ℚ K)
  have hD' : (Module.finrank ℚ K : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  have hlog : logHeight₁ x ≤ (D : ℝ) * L := by
    calc
      _ ≤ L * (Module.finrank ℚ K : ℝ) := (div_le_iff₀ hepos).mp hx
      _ = (Module.finrank ℚ K : ℝ) * L := mul_comm _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right hD' hL
  have hB : mulHeight₁ x ≤ Real.exp ((D : ℝ) * L) := by
    rw [logHeight₁_eq_log_mulHeight₁] at hlog
    calc
      _ = Real.exp (Real.log (mulHeight₁ x)) := (Real.exp_log (mulHeight₁_pos x)).symm
      _ ≤ _ := Real.exp_le_exp.mpr hlog
  refine ⟨P, hp, hP, ?_, ?_⟩
  · rw [show (Int.castRingHom K : ℤ →+* K) = algebraMap ℤ K from Subsingleton.elim _ _]
    simpa only [Polynomial.aeval_def] using hroot
  intro j
  let Q := P.map (algebraMap ℤ ℂ)
  have hc : ‖Q.coeff j‖ = |(P.coeff j : ℝ)| := by
    unfold Q
    rw [coeff_map]
    change ‖((P.coeff j : ℤ) : ℂ)‖ = _
    rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
  have hc' : (Q.natDegree.choose j : ℝ) ≤ (2 : ℝ)^D := by
    exact_mod_cast (Nat.choose_le_two_pow Q.natDegree j).trans
      (Nat.pow_le_pow_right (by decide : 0 < 2) (natDegree_map_le.trans hP))
  rw [← hc]
  exact (norm_coeff_le_choose_mul_mahlerMeasure j Q).trans
    (mul_le_mul hc' (hM.le.trans hB) (mahlerMeasure_nonneg Q) (by positivity))
