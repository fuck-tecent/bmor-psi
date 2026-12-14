import Mathlib
import Conjectures.Erdos.Ms19QuadraticHalfHeightHornerLatticeAndDynatomic

namespace Ms19PrimDisc

open Polynomial NumberField

private lemma prod_embeddings_max_eq_mulHeight₁ (K : Type) [Field K] [NumberField K]
    (θ : K) (m : ℕ) (hm : m ≠ 0) (b : 𝓞 K) (hbm : (m : K) * θ = (b : K))
    (hnorm : (Ideal.span {(m : 𝓞 K), b}).absNorm = m ^ (Module.finrank ℚ K - 1)) :
    (m : ℝ) * (∏ φ : K →+* ℂ, max (1 : ℝ) ‖φ θ‖) = Height.mulHeight₁ θ := by
  classical
  have hmK : (m : K) ≠ 0 := Nat.cast_ne_zero.mpr hm
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
  have hdiv : (b : K) / (m : K) = θ := by
    rw [← hbm, mul_div_cancel_left₀ θ hmK]
  have hht : Height.mulHeight₁ θ = Height.mulHeight ![(b : K), (m : K)] := by
    rw [← hdiv, Height.mulHeight₁_div_eq_mulHeight]
  have hne : ![(b : K), (m : K)] ≠ 0 := by
    intro h0
    exact hmK (congrFun h0 1)
  have hneO : ![b, (m : 𝓞 K)] ≠ 0 := by
    intro h0
    have h1 := congrArg (algebraMap (𝓞 K) K) (congrFun h0 1)
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, map_natCast, Pi.zero_apply, map_zero] at h1
    exact hmK h1
  have hfin :
      (m : ℝ) ^ (Module.finrank ℚ K - 1) *
        (∏ᶠ v : FinitePlace K, ⨆ i : Fin 2, v (![(b : K), (m : K)] i)) = 1 := by
    have habs := NumberField.absNorm_mul_finprod_finitePlace_eq_one (K := K) hneO
    have hspan : Ideal.span (Set.range ![b, (m : 𝓞 K)]) = Ideal.span {(m : 𝓞 K), b} := by
      congr 1
      ext y
      simp [or_comm]
    have hv : ∀ (v : FinitePlace K),
        (⨆ i : Fin 2, v ((![b, (m : 𝓞 K)] i : 𝓞 K) : K)) =
          ⨆ i : Fin 2, v (![(b : K), (m : K)] i) := by
      intro v
      congr 1
      ext i
      fin_cases i <;> rfl
    rw [hspan, hnorm, Nat.cast_pow] at habs
    simpa [hv] using habs
  have hinf :
      (∏ φ : K →+* ℂ, max ‖(m : ℂ)‖ ‖φ (b : K)‖) =
        ∏ v : InfinitePlace K, (⨆ i : Fin 2, v (![(b : K), (m : K)] i)) ^ v.mult := by
    rw [← Finset.prod_fiberwise Finset.univ InfinitePlace.mk
      (fun φ : K →+* ℂ => max ‖(m : ℂ)‖ ‖φ (b : K)‖)]
    refine Finset.prod_congr rfl fun v _ => ?_
    have hfiber : ∀ φ ∈ Finset.univ.filter (fun φ : K →+* ℂ => InfinitePlace.mk φ = v),
        max ‖(m : ℂ)‖ ‖φ (b : K)‖ = ⨆ i : Fin 2, v (![(b : K), (m : K)] i) := by
      intro φ hφ
      have hmk : InfinitePlace.mk φ = v := (Finset.mem_filter.mp hφ).2
      have hvb : v (b : K) = ‖φ (b : K)‖ := by rw [← hmk]; rfl
      have hvm : v (m : K) = ‖(m : ℂ)‖ := by
        rw [← hmk]
        change ‖φ (m : K)‖ = ‖(m : ℂ)‖
        rw [map_natCast]
      have hsup : (⨆ i : Fin 2, v (![(b : K), (m : K)] i)) = max (v (b : K)) (v (m : K)) := by
        apply le_antisymm
        · refine ciSup_le fun i => ?_
          fin_cases i
          · exact le_max_left _ _
          · exact le_max_right _ _
        · exact max_le (Finite.le_ciSup_of_le 0 le_rfl) (Finite.le_ciSup_of_le 1 le_rfl)
      rw [hsup, hvb, hvm, max_comm]
    rw [Finset.prod_congr rfl hfiber, Finset.prod_const, InfinitePlace.card_filter_mk_eq]
  have hmul_ht :
      (∏ φ : K →+* ℂ, max ‖(m : ℂ)‖ ‖φ (b : K)‖) =
        (m : ℝ) ^ (Module.finrank ℚ K - 1) * Height.mulHeight₁ θ := by
    rw [hinf, hht, NumberField.mulHeight_eq hne]
    have hprod := congrArg (fun r : ℝ =>
      (∏ v : InfinitePlace K, (⨆ i : Fin 2, v (![(b : K), (m : K)] i)) ^ v.mult) * r) hfin
    rw [mul_one] at hprod
    linarith
  have hlhs_eq :
      (∏ φ : K →+* ℂ, max ‖(m : ℂ)‖ ‖φ (b : K)‖) =
        (m : ℝ) ^ (Module.finrank ℚ K) * (∏ φ : K →+* ℂ, max (1 : ℝ) ‖φ θ‖) := by
    have hfactor : ∀ φ : K →+* ℂ, max ‖(m : ℂ)‖ ‖φ (b : K)‖ = (m : ℝ) * max (1 : ℝ) ‖φ θ‖ := by
      intro φ
      have hφb : φ (b : K) = (m : ℂ) * φ θ := by
        rw [← hbm, map_mul, map_natCast]
      rw [hφb, norm_mul, Complex.norm_natCast, mul_max_of_nonneg _ _ hmR.le, mul_one]
    simp_rw [hfactor]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      NumberField.Embeddings.card K ℂ]
  have hd_pos : 1 ≤ Module.finrank ℚ K := Module.finrank_pos
  have hpow : (m : ℝ) ^ (Module.finrank ℚ K) = (m : ℝ) ^ (Module.finrank ℚ K - 1) * (m : ℝ) := by
    rw [← pow_succ, Nat.sub_add_cancel hd_pos]
  rw [hlhs_eq, hpow, mul_assoc] at hmul_ht
  exact mul_left_cancel₀ (pow_ne_zero _ hmR.ne') hmul_ht

private lemma exists_int_poly_for_element (K : Type) [Field K] [NumberField K]
    (θ : K) (m : ℕ) (hm : m ≠ 0) (b : 𝓞 K) (hbm : (m : K) * θ = (b : K))
    (hnorm : (Ideal.span {(m : 𝓞 K), b}).absNorm = m ^ (Module.finrank ℚ K - 1)) :
    ∃ P : Polynomial ℤ, P.natDegree = Module.finrank ℚ K ∧
      (P.coeff (Module.finrank ℚ K)).natAbs = m ∧
      ∀ φ : K →+* ℂ,
        (Finset.range (Module.finrank ℚ K + 1)).sum
          (fun s => ((P.coeff (Module.finrank ℚ K - s) : ℤ) : ℂ) * (φ θ) ^ (Module.finrank ℚ K - s)) = 0 := by
  classical
  let d := Module.finrank ℚ K
  let J : Ideal (𝓞 K) := Ideal.span {(m : 𝓞 K), b}
  let Jint : Submodule ℤ (𝓞 K) := J.restrictScalars ℤ
  let bO := RingOfIntegers.basis K
  let ι := Module.Free.ChooseBasisIndex ℤ (𝓞 K)
  have hcardι : Fintype.card ι = d := by
    rw [← Module.finrank_eq_card_basis bO, RingOfIntegers.rank]
  have hmJ : (m : 𝓞 K) ∈ J := Ideal.subset_span (Set.mem_insert _ _)
  have hbJ : b ∈ J := Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  let φm : 𝓞 K →ₗ[ℤ] Jint := {
    toFun := fun y => ⟨(m : 𝓞 K) * y, Ideal.mul_mem_right y J hmJ⟩
    map_add' := fun y1 y2 => Subtype.ext (mul_add _ y1 y2)
    map_smul' := fun c y => Subtype.ext (by
      change (m : 𝓞 K) * (c • y) = c • ((m : 𝓞 K) * y)
      rw [zsmul_eq_mul, zsmul_eq_mul]
      ring)
  }
  let φb : 𝓞 K →ₗ[ℤ] Jint := {
    toFun := fun y => ⟨b * y, Ideal.mul_mem_right y J hbJ⟩
    map_add' := fun y1 y2 => Subtype.ext (mul_add b y1 y2)
    map_smul' := fun c y => Subtype.ext (by
      change b * (c • y) = c • (b * y)
      rw [zsmul_eq_mul, zsmul_eq_mul]
      ring)
  }
  have hφm_inj : Function.Injective φm := by
    intro y1 y2 hy
    have hmul : (m : 𝓞 K) * y1 = (m : 𝓞 K) * y2 := congrArg Subtype.val hy
    have hmO : (m : 𝓞 K) ≠ 0 := Nat.cast_ne_zero.mpr hm
    exact mul_left_cancel₀ hmO hmul
  have hJ_rank : Module.finrank ℤ Jint = d := by
    have h1 : Module.finrank ℤ Jint ≤ Module.finrank ℤ (𝓞 K) :=
      LinearMap.finrank_le_finrank_of_injective Jint.injective_subtype
    have h2 : Module.finrank ℤ (𝓞 K) ≤ Module.finrank ℤ Jint :=
      LinearMap.finrank_le_finrank_of_injective hφm_inj
    rw [RingOfIntegers.rank] at h1 h2
    omega
  let bJ0 := Module.Free.chooseBasis ℤ Jint
  have hcardJ : Fintype.card (Module.Free.ChooseBasisIndex ℤ Jint) = Fintype.card ι := by
    rw [← Module.finrank_eq_card_basis bJ0, hJ_rank, hcardι]
  let bJ : Module.Basis ι ℤ Jint := bJ0.reindex (Fintype.equivOfCardEq hcardJ)
  let B : Matrix ι ι ℤ := LinearMap.toMatrix bJ bO Jint.subtype
  let C1 : Matrix ι ι ℤ := LinearMap.toMatrix bO bJ φm
  let C0 : Matrix ι ι ℤ := LinearMap.toMatrix bO bJ φb
  have hBdet_abs : B.det.natAbs = m ^ (d - 1) := by
    have h1 : B.det = bO.det ((↑) ∘ bJ) := by
      rw [Module.Basis.det_apply]
      congr 1
      ext i j
      dsimp only [B]
      rw [LinearMap.toMatrix_apply, Module.Basis.toMatrix_apply]
      rfl
    have h2 : (bO.det ((↑) ∘ bJ)).natAbs = Nat.card (𝓞 K ⧸ Jint) :=
      Submodule.natAbs_det_basis_change bO Jint bJ
    have h3 : Nat.card (𝓞 K ⧸ Jint) = J.absNorm := by
      rw [Ideal.absNorm_apply]
      rfl
    rw [h1, h2, h3, hnorm]
  have hBdet_ne0 : B.det ≠ 0 := by
    intro h0
    rw [h0, Int.natAbs_zero] at hBdet_abs
    exact pow_ne_zero (d - 1) hm hBdet_abs.symm
  have hBC1 : B * C1 = (m : ℤ) • (1 : Matrix ι ι ℤ) := by
    rw [← LinearMap.toMatrix_comp bO bJ bO Jint.subtype φm]
    have hcomp : Jint.subtype.comp φm = (m : ℤ) • LinearMap.id := by
      apply LinearMap.ext
      intro y
      change (m : 𝓞 K) * y = (m : ℤ) • y
      rw [zsmul_eq_mul, Int.cast_natCast]
    rw [hcomp, map_smul, LinearMap.toMatrix_id]
  let M : Matrix ι ι ℤ := Algebra.leftMulMatrix bO b
  have hBC0 : B * C0 = M := by
    rw [← LinearMap.toMatrix_comp bO bJ bO Jint.subtype φb]
    have hcomp : Jint.subtype.comp φb = Algebra.lmul ℤ (𝓞 K) b := by
      apply LinearMap.ext
      intro y; rfl
    rw [hcomp]
    rfl
  let Cmat : Matrix ι ι (Polynomial ℤ) :=
    Matrix.of fun i j => Polynomial.C (C1 i j) * Polynomial.X - Polynomial.C (C0 i j)
  let P : Polynomial ℤ := Cmat.det
  have hBC_mat :
      B.map Polynomial.C * Cmat =
        (Polynomial.C (m : ℤ) * Polynomial.X) • (1 : Matrix ι ι (Polynomial ℤ)) -
          M.map Polynomial.C := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.map_apply, Cmat, Matrix.of_apply, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    have hsum :
        (∑ k : ι, Polynomial.C (B i k) * (Polynomial.C (C1 k j) * Polynomial.X - Polynomial.C (C0 k j))) =
          Polynomial.C ((B * C1) i j) * Polynomial.X - Polynomial.C ((B * C0) i j) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← mul_assoc, ← map_mul, ← Finset.sum_mul, ← map_sum]
      rfl
    rw [hsum, hBC1, hBC0]
    simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs <;> simp
  have hdet_eq :
      Polynomial.C B.det * P =
        ((Polynomial.C (m : ℤ) * Polynomial.X) • (1 : Matrix ι ι (Polynomial ℤ)) -
          M.map Polynomial.C).det := by
    have h1 := congrArg Matrix.det hBC_mat
    rw [Matrix.det_mul] at h1
    have hmap : (B.map Polynomial.C).det = Polynomial.C B.det := by
      change ((Polynomial.C.mapMatrix) B).det = Polynomial.C B.det
      exact (RingHom.map_det Polynomial.C B).symm
    rw [hmap] at h1
    exact h1
  have hM_rat :
      M.map (algebraMap ℤ ℚ) = Algebra.leftMulMatrix (NumberField.integralBasis K) (b : K) := by
    ext i j
    rw [Matrix.map_apply]
    change algebraMap ℤ ℚ (LinearMap.toMatrix bO bO (Algebra.lmul ℤ _ b) i j) =
      LinearMap.toMatrix (NumberField.integralBasis K) (NumberField.integralBasis K)
        (Algebra.lmul ℚ K (b : K)) i j
    rw [LinearMap.toMatrix_apply, LinearMap.toMatrix_apply]
    change algebraMap ℤ ℚ (bO.repr (b * bO j) i) =
      (NumberField.integralBasis K).repr ((b : K) * NumberField.integralBasis K j) i
    rw [NumberField.integralBasis_apply]
    have hmul : (b : K) * algebraMap (𝓞 K) K (bO j) = algebraMap (𝓞 K) K (b * bO j) := by
      rw [map_mul]
    rw [hmul, NumberField.integralBasis_repr_apply]
  let Qprod : Polynomial ℂ :=
    ∏ φ : K →+* ℂ, (Polynomial.C (m : ℂ) * Polynomial.X - Polynomial.C (φ (b : K)))
  have hpoly_eq : (Polynomial.C B.det * P).map (Int.castRingHom ℂ) = Qprod := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine (Set.infinite_range_of_injective (Nat.cast_injective (R := ℂ))).mono ?_
    rintro _ ⟨k, rfl⟩
    change ((Polynomial.C B.det * P).map (Int.castRingHom ℂ)).eval (k : ℂ) = Qprod.eval (k : ℂ)
    rw [hdet_eq]
    let ev : Polynomial ℤ →+* ℂ :=
      (Polynomial.evalRingHom (k : ℂ)).comp (Polynomial.mapRingHom (Int.castRingHom ℂ))
    have hlhs :
        (((Polynomial.C (m : ℤ) * Polynomial.X) • (1 : Matrix ι ι (Polynomial ℤ)) -
          M.map Polynomial.C).det.map (Int.castRingHom ℂ)).eval (k : ℂ) =
        algebraMap ℚ ℂ ((((m : ℚ) * (k : ℚ)) • (1 : Matrix ι ι ℚ) -
          M.map (algebraMap ℤ ℚ)).det) := by
      change ev (((Polynomial.C (m : ℤ) * Polynomial.X) • (1 : Matrix ι ι (Polynomial ℤ)) -
        M.map Polynomial.C).det) = _
      rw [RingHom.map_det, RingHom.map_det]
      congr 1
      ext i j
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul, ev, RingHom.comp_apply, Polynomial.coe_mapRingHom,
        Polynomial.coe_evalRingHom]
      split_ifs <;> simp
    rw [hlhs, hM_rat]
    have hmat_norm :
        ((m : ℚ) * (k : ℚ)) • (1 : Matrix ι ι ℚ) -
          Algebra.leftMulMatrix (NumberField.integralBasis K) (b : K) =
        Algebra.leftMulMatrix (NumberField.integralBasis K) (((m : K) * (k : K)) - (b : K)) := by
      ext i j
      rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
        Algebra.leftMulMatrix_eq_repr_mul, Algebra.leftMulMatrix_eq_repr_mul]
      rw [sub_mul, map_sub, Finsupp.coe_sub, Pi.sub_apply]
      congr 1
      have hsc : ((m : K) * (k : K)) * NumberField.integralBasis K j =
          ((m : ℚ) * (k : ℚ)) • NumberField.integralBasis K j := by
        rw [Algebra.smul_def, map_mul, map_natCast, map_natCast]
      rw [hsc, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
        Module.Basis.repr_self, Finsupp.single_apply]
      by_cases hij : i = j
      · subst hij; simp
      · have hji : j ≠ i := Ne.symm hij
        simp [hij, hji]
    rw [hmat_norm, ← Algebra.norm_eq_matrix_det (NumberField.integralBasis K),
      Algebra.norm_eq_prod_embeddings ℚ ℂ]
    rw [← Fintype.prod_equiv (RingHom.equivRatAlgHom K ℂ)
      (fun φ : K →+* ℂ => φ ((m : K) * (k : K) - (b : K)))
      (fun ψ : K →ₐ[ℚ] ℂ => ψ ((m : K) * (k : K) - (b : K)))
      (fun _ => rfl)]
    simp only [Qprod, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_natCast, map_sub, map_mul, map_natCast]
  have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  have hlin_deg : ∀ φ : K →+* ℂ,
      (Polynomial.C (m : ℂ) * Polynomial.X - Polynomial.C (φ (b : K))).natDegree = 1 := by
    intro φ
    rw [sub_eq_add_neg, ← map_neg, Polynomial.natDegree_add_C, Polynomial.natDegree_C_mul_X _ hmC]
  have hlin_ne0 : ∀ φ : K →+* ℂ,
      Polynomial.C (m : ℂ) * Polynomial.X - Polynomial.C (φ (b : K)) ≠ 0 := by
    intro φ h0
    have := congrArg Polynomial.natDegree h0
    rw [hlin_deg φ, Polynomial.natDegree_zero] at this
    exact one_ne_zero this
  have hlin_lc : ∀ φ : K →+* ℂ,
      (Polynomial.C (m : ℂ) * Polynomial.X - Polynomial.C (φ (b : K))).leadingCoeff = (m : ℂ) := by
    intro φ
    rw [Polynomial.leadingCoeff, hlin_deg φ]
    simp
  have hQ_deg : Qprod.natDegree = d := by
    dsimp only [Qprod, d]
    rw [Polynomial.natDegree_prod _ _ (fun φ _ => hlin_ne0 φ)]
    simp only [hlin_deg, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one,
      NumberField.Embeddings.card K ℂ]
  have hQ_lc : Qprod.leadingCoeff = (m : ℂ) ^ d := by
    dsimp only [Qprod, d]
    rw [Polynomial.leadingCoeff_prod]
    simp only [hlin_lc, Finset.prod_const, Finset.card_univ, NumberField.Embeddings.card K ℂ]
  have hP_deg : P.natDegree = d := by
    have hmap_deg : ((Polynomial.C B.det * P).map (Int.castRingHom ℂ)).natDegree = P.natDegree := by
      rw [Polynomial.natDegree_map_eq_of_injective (Int.cast_injective (α := ℂ)),
        Polynomial.natDegree_C_mul hBdet_ne0]
    rw [← hmap_deg, hpoly_eq, hQ_deg]
  have hP_lc : (P.coeff d).natAbs = m := by
    have hc := congrArg (fun q : Polynomial ℂ => q.coeff d) hpoly_eq
    rw [Polynomial.coeff_map, Polynomial.coeff_C_mul, ← hQ_deg, ← Polynomial.leadingCoeff,
      hQ_lc, map_mul, eq_intCast, eq_intCast, hQ_deg] at hc
    have hZ : B.det * P.coeff d = (m : ℤ) ^ d := by
      exact_mod_cast hc
    have habs : B.det.natAbs * (P.coeff d).natAbs = m ^ d := by
      have h1 := congrArg Int.natAbs hZ
      rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] at h1
      exact h1
    have hd_pos : 1 ≤ d := Module.finrank_pos
    rw [hBdet_abs, show m ^ d = m ^ (d - 1) * m by rw [← pow_succ, Nat.sub_add_cancel hd_pos]] at habs
    exact Nat.eq_of_mul_eq_mul_left (pow_pos (Nat.pos_of_ne_zero hm) (d - 1)) habs
  refine ⟨P, hP_deg, hP_lc, ?_⟩
  intro φ
  have hQ0 : Qprod.eval (φ θ) = 0 := by
    dsimp only [Qprod]
    rw [Polynomial.eval_prod]
    refine Finset.prod_eq_zero (Finset.mem_univ φ) ?_
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    have hφb : φ (b : K) = (m : ℂ) * φ θ := by
      rw [← hbm, map_mul, map_natCast]
    rw [hφb, sub_self]
  have hP0 : (P.map (Int.castRingHom ℂ)).eval (φ θ) = 0 := by
    have h1 := congrArg (fun q : Polynomial ℂ => q.eval (φ θ)) hpoly_eq
    rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.eval_mul, Polynomial.eval_C, hQ0] at h1
    have hBneC : ((B.det : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hBdet_ne0
    exact (mul_eq_zero.mp h1).resolve_left hBneC
  rw [Polynomial.eval_eq_sum_range] at hP0
  have hdeg_map : (P.map (Int.castRingHom ℂ)).natDegree = d := by
    rw [Polynomial.natDegree_map_eq_of_injective (Int.cast_injective (α := ℂ)), hP_deg]
  rw [hdeg_map] at hP0
  rw [← hP0]
  refine Finset.sum_nbij' (fun s => d - s) (fun k => d - k) ?_ ?_ ?_ ?_ ?_
  · intro s hs; simp only [Finset.mem_range] at hs ⊢; omega
  · intro k hk; simp only [Finset.mem_range] at hk ⊢; omega
  · intro s hs; simp only [Finset.mem_range] at hs; omega
  · intro k hk; simp only [Finset.mem_range] at hk; omega
  · intro s _
    rw [Polynomial.coeff_map]
    rfl

private lemma norm_vandermonde_sq_le {d : ℕ} (v : Fin d → ℂ) :
    ‖(Matrix.vandermonde v).det‖ ^ 2 ≤
      (2 : ℝ) ^ (d * (d - 1)) * (∏ i : Fin d, max (1 : ℝ) ‖v i‖) ^ (2 * (d - 1)) := by
  classical
  have hpair : ∀ x y : ℂ, ‖x - y‖ ≤ 2 * max (1 : ℝ) ‖x‖ * max (1 : ℝ) ‖y‖ := by
    intro x y
    have h1 : ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
    have hmx1 : (1 : ℝ) ≤ max 1 ‖x‖ := le_max_left _ _
    have hmy1 : (1 : ℝ) ≤ max 1 ‖y‖ := le_max_left _ _
    have hmx2 : ‖x‖ ≤ max 1 ‖x‖ := le_max_right _ _
    have hmy2 : ‖y‖ ≤ max 1 ‖y‖ := le_max_right _ _
    nlinarith
  let S : Finset (Fin d × Fin d) := Finset.univ.filter (fun p => p.1 ≠ p.2)
  let Slt : Finset (Fin d × Fin d) := Finset.univ.filter (fun p => p.1 < p.2)
  let Sgt : Finset (Fin d × Fin d) := Finset.univ.filter (fun p => p.2 < p.1)
  have hdet_lt : ‖(Matrix.vandermonde v).det‖ = ∏ p ∈ Slt, ‖v p.2 - v p.1‖ := by
    rw [Matrix.det_vandermonde, norm_prod]
    simp_rw [norm_prod]
    rw [← Finset.prod_sigma Finset.univ (fun i : Fin d => Finset.Ioi i)
      (fun a : Sigma (fun _ : Fin d => Fin d) => ‖v a.2 - v a.1‖)]
    refine Finset.prod_bij (fun a _ => (a.1, a.2)) ?_ ?_ ?_ ?_
    · intro a ha
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Ioi, true_and] at ha
      simp [Slt, ha]
    · intro a1 _ a2 _ h
      cases a1; cases a2
      simp only [Prod.mk.injEq] at h
      exact Sigma.ext h.1 (heq_of_eq h.2)
    · intro p hp
      simp only [Slt, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      exact ⟨⟨p.1, p.2⟩, by simp [hp], rfl⟩
    · intro _ _; rfl
  have hprod_gt : (∏ p ∈ Sgt, ‖v p.2 - v p.1‖) = ∏ p ∈ Slt, ‖v p.2 - v p.1‖ := by
    refine Finset.prod_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Sgt, Slt, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact hp
    · intro p1 _ p2 _ h
      cases p1; cases p2
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.2 h.1
    · intro p hp
      simp only [Slt, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      exact ⟨(p.2, p.1), by simp [Sgt, hp], rfl⟩
    · intro p _
      exact norm_sub_rev (v p.2) (v p.1)
  have hS_union : S = Slt ∪ Sgt := by
    ext ⟨i, j⟩
    simp only [S, Slt, Sgt, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ne_iff_lt_or_gt
  have hS_disj : Disjoint Slt Sgt := by
    rw [Finset.disjoint_left]
    intro ⟨i, j⟩ h1 h2
    simp only [Slt, Sgt, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact (lt_asymm h1) h2
  have hsq_eq : ‖(Matrix.vandermonde v).det‖ ^ 2 = ∏ p ∈ S, ‖v p.2 - v p.1‖ := by
    rw [sq, hdet_lt, hS_union, Finset.prod_union hS_disj, hprod_gt]
  rw [hsq_eq]
  have hle : (∏ p ∈ S, ‖v p.2 - v p.1‖) ≤
      ∏ p ∈ S, ((2 : ℝ) * max (1 : ℝ) ‖v p.2‖ * max (1 : ℝ) ‖v p.1‖) := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      exact mul_le_mul (hpair (v a.2) (v a.1)) ih (Finset.prod_nonneg fun _ _ => norm_nonneg _)
        (by positivity)
  refine hle.trans_eq ?_
  have hS_eq : S = Finset.univ.biUnion (fun i : Fin d => (Finset.univ.erase i).image (fun j => (i, j))) := by
    ext ⟨i, j⟩
    simp [S, ne_comm]
  have hprod_S : ∀ f : Fin d × Fin d → ℝ,
      (∏ p ∈ S, f p) = ∏ i : Fin d, ∏ j ∈ Finset.univ.erase i, f (i, j) := by
    intro f
    rw [hS_eq, Finset.prod_biUnion]
    · refine Finset.prod_congr rfl fun i _ => ?_
      rw [Finset.prod_image]
      intro a _ b _ h
      exact (Prod.mk.inj h).2
    · intro i1 _ i2 _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      obtain ⟨j1, _, rfl⟩ := Finset.mem_image.mp hp1
      obtain ⟨j2, _, h2⟩ := Finset.mem_image.mp hp2
      exact hne (Prod.mk.inj h2).1.symm
  simp_rw [Finset.prod_mul_distrib]
  have hcardS : S.card = d * (d - 1) := by
    rw [hS_eq, Finset.card_biUnion]
    · simp only [Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).2),
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
        Finset.sum_const, smul_eq_mul]
    · intro i1 _ i2 _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      obtain ⟨j1, _, rfl⟩ := Finset.mem_image.mp hp1
      obtain ⟨j2, _, h2⟩ := Finset.mem_image.mp hp2
      exact hne (Prod.mk.inj h2).1.symm
  have h2_prod : (∏ _p ∈ S, (2 : ℝ)) = (2 : ℝ) ^ (d * (d - 1)) := by
    rw [Finset.prod_const, hcardS]
  have hp1_prod : (∏ p ∈ S, max (1 : ℝ) ‖v p.1‖) = (∏ i : Fin d, max (1 : ℝ) ‖v i‖) ^ (d - 1) := by
    rw [hprod_S]
    simp only [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin, Finset.prod_pow]
  have hp2_prod : (∏ p ∈ S, max (1 : ℝ) ‖v p.2‖) = (∏ i : Fin d, max (1 : ℝ) ‖v i‖) ^ (d - 1) := by
    have hswap : (∏ p ∈ S, max (1 : ℝ) ‖v p.2‖) = ∏ p ∈ S, max (1 : ℝ) ‖v p.1‖ := by
      refine Finset.prod_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        exact Ne.symm hp
      · intro p1 _ p2 _ h
        cases p1; cases p2
        simp only [Prod.mk.injEq] at h
        exact Prod.ext h.2 h.1
      · intro p hp
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        exact ⟨(p.2, p.1), by simp [S, Ne.symm hp], rfl⟩
      · intro _ _; rfl
    rw [hswap, hp1_prod]
  rw [h2_prod, hp1_prod, hp2_prod, mul_assoc, ← pow_add, show (d - 1) + (d - 1) = 2 * (d - 1) by omega]

private lemma discr_le_of_integral_family {K : Type} [Field K] [NumberField K]
    (s : Module.Free.ChooseBasisIndex ℤ (𝓞 K) → K)
    (hi : ∀ i, IsIntegral ℤ (s i))
    (e : Module.Free.ChooseBasisIndex ℤ (𝓞 K) ≃ (K →ₐ[ℚ] ℂ))
    (hdet_ne : (Algebra.embeddingsMatrixReindex ℚ ℂ s e).det ≠ 0) :
    |(NumberField.discr K : ℝ)| ≤ ‖(Algebra.embeddingsMatrixReindex ℚ ℂ s e).det‖ ^ 2 := by
  classical
  let I := Module.Free.ChooseBasisIndex ℤ (𝓞 K)
  let P : Matrix I I ℤ := fun i j => (RingOfIntegers.basis K).repr ⟨s i, hi i⟩ j
  let Q : Matrix I I ℚ := P.map (algebraMap ℤ ℚ)
  let B := NumberField.integralBasis K
  have hv : (Q.map (algebraMap ℚ K)).mulVec (B : I → K) = s := by
    funext i
    change (∑ j, algebraMap ℚ K (algebraMap ℤ ℚ (P i j)) * B j) = s i
    calc
      _ = ∑ j, B.repr (s i) j • B j := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Algebra.smul_def]
        exact congrArg (fun c : ℚ => algebraMap ℚ K c * B j)
          (NumberField.integralBasis_repr_apply K ⟨s i, hi i⟩ j).symm
      _ = _ := B.sum_repr (s i)
  have hc : Algebra.discr ℚ s = (P.det : ℚ) ^ 2 * (NumberField.discr K : ℚ) := by
    rw [NumberField.coe_discr, ← hv, Algebra.discr_of_matrix_mulVec]
    have he : Q.det = (P.det : ℚ) := ((algebraMap ℤ ℚ).map_det P).symm
    rw [he]
  have hd : Algebra.discr ℚ s ≠ 0 := by
    intro h0
    have hC : algebraMap ℚ ℂ (Algebra.discr ℚ s) = 0 := by rw [h0, map_zero]
    rw [Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two ℚ ℂ s e] at hC
    exact hdet_ne (sq_eq_zero_iff.mp hC)
  have hp : P.det ≠ 0 := by
    intro h
    exact hd (by rw [hc, h]; simp)
  have hpabs : (1 : ℤ) ≤ |P.det| := by
    rcases le_total 0 P.det with h | h
    · rw [abs_of_nonneg h]; omega
    · rw [abs_of_nonpos h]; omega
  have hpR : (1 : ℝ) ≤ |(P.det : ℝ)| := by exact_mod_cast hpabs
  have hp2 : (1 : ℝ) ≤ (P.det : ℝ) ^ 2 := by
    simpa using one_le_pow₀ hpR (n := 2)
  have hcR : (Algebra.discr ℚ s : ℝ) = (P.det : ℝ) ^ 2 * (NumberField.discr K : ℝ) := by
    rw [hc]; push_cast; rfl
  calc
    |(NumberField.discr K : ℝ)| ≤ (P.det : ℝ) ^ 2 * |(NumberField.discr K : ℝ)| :=
      le_mul_of_one_le_left (abs_nonneg _) hp2
    _ = |(Algebra.discr ℚ s : ℝ)| := by
      rw [hcR, abs_mul, abs_of_nonneg (sq_nonneg (P.det : ℝ))]
    _ = ‖algebraMap ℚ ℂ (Algebra.discr ℚ s)‖ := by
      change _ = ‖((Algebra.discr ℚ s : ℚ) : ℂ)‖
      rw [← Complex.ofReal_ratCast, Complex.norm_real, Real.norm_eq_abs]
    _ = ‖(Algebra.embeddingsMatrixReindex ℚ ℂ s e).det‖ ^ 2 := by
      rw [Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two ℚ ℂ s e, norm_pow]

end Ms19PrimDisc

theorem Conjectures.Erdos.Ms19PrimitiveDiscriminant : (
by
  classical
  exact
    ∀ (K : Type) [Field K] [NumberField K],
    ∀ θ : K, IntermediateField.adjoin ℚ ({θ} : Set K) = ⊤ →
    let e := (Module.finrank ℚ K : ℝ)
    Real.log |(NumberField.discr K : ℝ)| / e ≤
      (e-1) * (2 * (Height.logHeight₁ θ / e) + Real.log 2)
) := by
  classical
  intro K _ _ θ hprim e
  let d := Module.finrank ℚ K
  have hd_pos : 1 ≤ d := Module.finrank_pos
  have he_pos : (0 : ℝ) < e := Nat.cast_pos.mpr hd_pos
  have hdisc_pos : (0 : ℝ) < |(NumberField.discr K : ℝ)| :=
    abs_pos.mpr (Int.cast_ne_zero.mpr (NumberField.discr_ne_zero K))
  let I := Module.Free.ChooseBasisIndex ℤ (NumberField.RingOfIntegers K)
  have hcardI : Fintype.card I = d := (Module.finrank_eq_card_basis (NumberField.integralBasis K)).symm
  let eqI : I ≃ Fin d := Fintype.equivFinOfCardEq hcardI
  let e_emb : I ≃ (K →ₐ[ℚ] ℂ) := Fintype.equivOfCardEq (hcardI.trans (AlgHom.card ℚ K ℂ).symm)
  by_cases hd1 : d = 1
  · have hdet1 : (Algebra.embeddingsMatrixReindex ℚ ℂ (fun _ : I => (1 : K)) e_emb).det = 1 := by
      have : Unique I := (Fintype.card_eq_one_iff_nonempty_unique.mp (by rw [hcardI, hd1])).some
      rw [Matrix.det_unique]
      change e_emb default (1 : K) = 1
      exact map_one _
    have hle1 := Ms19PrimDisc.discr_le_of_integral_family (fun _ : I => (1 : K))
      (fun _ => isIntegral_one) e_emb (by rw [hdet1]; exact one_ne_zero)
    rw [hdet1, norm_one, one_pow] at hle1
    have hlog0 : Real.log |(NumberField.discr K : ℝ)| ≤ 0 := by
      simpa using Real.log_le_log hdisc_pos hle1
    have he1 : e = 1 := by
      dsimp only [e]
      exact_mod_cast hd1
    rw [he1]
    simp only [div_one, sub_self, zero_mul]
    exact hlog0
  · have hd2 : 2 ≤ d := by omega
    obtain ⟨m, hm, b, hbm, hnorm⟩ :=
      NumberField.exists_nat_ne_zero_exists_integer_mul_eq_and_absNorm_span_eq_pow θ
    obtain ⟨P, hP_deg, hP_lc, hP_eval⟩ :=
      Ms19PrimDisc.exists_int_poly_for_element K θ m hm b hbm hnorm
    have hht_eq := Ms19PrimDisc.prod_embeddings_max_eq_mulHeight₁ K θ m hm b hbm hnorm
    let a : ℕ → ℤ := fun s => P.coeff (d - s)
    have ha0_abs : (a 0).natAbs = m := by simpa [a] using hP_lc
    have ha0_ne : a 0 ≠ 0 := by
      intro h0
      rw [h0, Int.natAbs_zero] at ha0_abs
      exact hm ha0_abs.symm
    let u : Fin d → K := fun i =>
      if i.val = 0 then 1
      else (Finset.range i.val).sum (fun s => ((a s : ℤ) : K) * θ ^ (i.val - s))
    have hu_int : ∀ i : Fin d, IsIntegral ℤ (u i) := by
      let σ0 : K →ₐ[ℚ] ℂ := e_emb (eqI.symm ⟨0, by omega⟩)
      have hhorner := Conjectures.Erdos.Ms19QuadraticHalfHeightHornerLatticeAndDynatomic.2.1
        d a (σ0 θ) hd2 ha0_ne (hP_eval σ0.toRingHom)
      intro i
      have hσ_u : σ0 (u i) =
          (if i.val = 0 then (1 : ℂ)
           else (Finset.range i.val).sum (fun s => ((a s : ℤ) : ℂ) * (σ0 θ) ^ (i.val - s))) := by
        dsimp only [u]
        split_ifs
        · simp
        · simp [map_sum, map_mul, map_pow]
      have hintC : IsIntegral ℤ (σ0 (u i)) := by
        rw [hσ_u]
        exact hhorner i
      obtain ⟨q, hq_monic, hq_eval⟩ := hintC
      refine ⟨q, hq_monic, ?_⟩
      apply σ0.injective
      rw [map_zero]
      have hcomp : σ0.toRingHom (Polynomial.eval₂ (algebraMap ℤ K) (u i) q) =
          Polynomial.eval₂ (algebraMap ℤ ℂ) (σ0 (u i)) q := by
        rw [Polynomial.hom_eval₂]
        congr 1
        ext
        simp
      rw [hcomp]
      exact hq_eval
    let s : I → K := fun i => u (eqI i)
    let f_emb : Fin d ≃ (K →ₐ[ℚ] ℂ) := eqI.symm.trans e_emb
    let Mhorner : Matrix (Fin d) (Fin d) ℂ := Matrix.of fun r i =>
      if i.val = 0 then (1 : ℂ)
      else (Finset.range i.val).sum (fun t => ((a t : ℤ) : ℂ) * (f_emb r θ) ^ (i.val - t))
    have hMhorner_eq : Mhorner =
        ((Algebra.embeddingsMatrixReindex ℚ ℂ s e_emb).submatrix eqI.symm eqI.symm).transpose := by
      ext r i
      change (if i.val = 0 then (1 : ℂ)
        else (Finset.range i.val).sum (fun t => ((a t : ℤ) : ℂ) * (f_emb r θ) ^ (i.val - t))) =
        e_emb (eqI.symm r) (u (eqI (eqI.symm i)))
      rw [Equiv.apply_symm_apply]
      change _ = f_emb r (u i)
      dsimp only [u]
      split_ifs
      · simp
      · simp [map_sum, map_mul, map_pow]
    have hvdm_det := Conjectures.Erdos.Ms19QuadraticHalfHeightHornerLatticeAndDynatomic.2.2.1
      d (fun t => ((a t : ℤ) : ℂ)) (fun r => f_emb r θ) hd2
    have hdet_horner : Mhorner.det =
        (((a 0 : ℤ) : ℂ) ^ (d - 1)) * (Matrix.vandermonde (fun r => f_emb r θ)).det :=
      hvdm_det
    have hdet_norm_eq : ‖(Algebra.embeddingsMatrixReindex ℚ ℂ s e_emb).det‖ = ‖Mhorner.det‖ := by
      rw [hMhorner_eq, Matrix.det_transpose, Matrix.det_submatrix_equiv_self]
    have hθ_inj : Function.Injective (fun r : Fin d => f_emb r θ) := by
      intro r1 r2 heq
      apply f_emb.injective
      apply AlgHom.ext
      intro x
      have hx : x ∈ IntermediateField.adjoin ℚ ({θ} : Set K) := by
        rw [hprim]; trivial
      let E : IntermediateField ℚ K := {
        carrier := {y : K | f_emb r1 y = f_emb r2 y}
        mul_mem' := fun {a b} ha hb => by simp only [Set.mem_ofPred_eq, map_mul] at ha hb ⊢; rw [ha, hb]
        one_mem' := by simp
        zero_mem' := by simp
        inv_mem' := fun {a} ha => by simp only [Set.mem_ofPred_eq, map_inv₀] at ha ⊢; rw [ha]
        algebraMap_mem' := fun q => by simp, add_mem' := fun {a b} ha hb => by simp only [Set.mem_ofPred_eq, map_add] at ha hb ⊢; rw [ha, hb]
      }
      have hsub : IntermediateField.adjoin ℚ ({θ} : Set K) ≤ E :=
        IntermediateField.adjoin_le_iff.mpr (by
          intro y hy
          rw [Set.mem_singleton_iff] at hy
          subst hy
          exact heq)
      exact hsub hx
    have hvdm_ne0 : (Matrix.vandermonde (fun r => f_emb r θ)).det ≠ 0 := by
      rw [Matrix.det_vandermonde]
      refine Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun j hj => ?_
      rw [Finset.mem_Ioi] at hj
      exact sub_ne_zero.mpr (fun h => (ne_of_gt hj) (hθ_inj h))
    have hdet_ne0 : (Algebra.embeddingsMatrixReindex ℚ ℂ s e_emb).det ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hdet_norm_eq
      have hM0 : Mhorner.det = 0 := norm_eq_zero.mp hdet_norm_eq.symm
      rw [hdet_horner] at hM0
      have ha0C : ((a 0 : ℤ) : ℂ) ^ (d - 1) ≠ 0 := pow_ne_zero _ (Int.cast_ne_zero.mpr ha0_ne)
      exact hvdm_ne0 ((mul_eq_zero.mp hM0).resolve_left ha0C)
    have hdisc_le := Ms19PrimDisc.discr_le_of_integral_family s (fun i => hu_int (eqI i)) e_emb hdet_ne0
    have hprod_emb :
        (∏ r : Fin d, max (1 : ℝ) ‖f_emb r θ‖) = ∏ φ : K →+* ℂ, max (1 : ℝ) ‖φ θ‖ := by
      refine Fintype.prod_equiv (f_emb.trans (RingHom.equivRatAlgHom K ℂ).symm) _ _ ?_
      intro r
      rfl
    have hnorm_a0 : ‖((a 0 : ℤ) : ℂ)‖ = (m : ℝ) := by
      rw [Complex.norm_intCast, ← Int.cast_abs, ← Int.natCast_natAbs, ha0_abs, Int.cast_natCast]
    have hdisc_bound :
        |(NumberField.discr K : ℝ)| ≤
          (2 : ℝ) ^ (d * (d - 1)) * (Height.mulHeight₁ θ) ^ (2 * (d - 1)) := by
      calc
        |(NumberField.discr K : ℝ)| ≤ ‖Mhorner.det‖ ^ 2 := by
          rwa [← hdet_norm_eq]
        _ = (m : ℝ) ^ (2 * (d - 1)) * ‖(Matrix.vandermonde (fun r => f_emb r θ)).det‖ ^ 2 := by
          rw [hdet_horner, norm_mul, norm_pow, hnorm_a0, mul_pow, ← pow_mul, mul_comm (d - 1) 2]
        _ ≤ (m : ℝ) ^ (2 * (d - 1)) *
            ((2 : ℝ) ^ (d * (d - 1)) * (∏ r : Fin d, max (1 : ℝ) ‖f_emb r θ‖) ^ (2 * (d - 1))) := by
          exact mul_le_mul_of_nonneg_left (Ms19PrimDisc.norm_vandermonde_sq_le _) (by positivity)
        _ = (2 : ℝ) ^ (d * (d - 1)) * ((m : ℝ) * ∏ φ : K →+* ℂ, max (1 : ℝ) ‖φ θ‖) ^ (2 * (d - 1)) := by
          rw [hprod_emb, mul_pow]
          ring
        _ = (2 : ℝ) ^ (d * (d - 1)) * (Height.mulHeight₁ θ) ^ (2 * (d - 1)) := by
          rw [hht_eq]
    have hht_pos : (0 : ℝ) < Height.mulHeight₁ θ := Height.mulHeight₁_pos θ
    have hlog := Real.log_le_log hdisc_pos hdisc_bound
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at hlog
    have hlog_ht : Real.log (Height.mulHeight₁ θ) = Height.logHeight₁ θ :=
      (Height.logHeight₁_eq_log_mulHeight₁ θ).symm
    rw [hlog_ht] at hlog
    rw [div_le_iff₀ he_pos]
    have hcast1 : ((d - 1 : ℕ) : ℝ) = e - 1 := by
      dsimp only [e, d]
      rw [Nat.cast_sub hd_pos, Nat.cast_one]
    have hcast2 : ((d * (d - 1) : ℕ) : ℝ) = e * (e - 1) := by
      rw [Nat.cast_mul, hcast1]
    have hcast3 : ((2 * (d - 1) : ℕ) : ℝ) = 2 * (e - 1) := by
      rw [Nat.cast_mul, hcast1, Nat.cast_ofNat]
    rw [hcast2, hcast3] at hlog
    have hrhs : (e - 1) * (2 * (Height.logHeight₁ θ / e) + Real.log 2) * e =
        e * (e - 1) * Real.log 2 + 2 * (e - 1) * Height.logHeight₁ θ := by
      field_simp [he_pos.ne']
      ring
    linarith
