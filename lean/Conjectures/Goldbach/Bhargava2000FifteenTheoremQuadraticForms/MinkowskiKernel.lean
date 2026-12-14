import Mathlib

/- Adapted from the Conway–Schneeberger fifteen theorem formalization
by Kenta Kitamura. Copyright 2026 Kenta Kitamura.
Apache License, Version 2.0. Upstream revision 4fafb6bb0d8fb1129b11e348b7ede02330da8b5c.
Ported to the Goldbach toolchain. -/

/-! Minkowski’s convex body theorem applied to the inverse image of a ball gives a
nonzero integral vector satisfying the determinant-dependent quadratic bound. -/

namespace LeanEval.NumberTheory.ConwaySchneebergerFifteenProblem.Fifteen

open Matrix

open MeasureTheory in
theorem exists_int_point_of_det {M : Matrix (Fin 3) (Fin 3) ℝ} {lam : ℝ}
    (hlam : 0 < lam)
    (hdetne : LinearMap.det (Matrix.toLin' M) ≠ 0)
    (hvol : 8 * |LinearMap.det (Matrix.toLin' M)|
        < Real.sqrt lam ^ 3
          * (Real.sqrt Real.pi ^ 3 / Real.Gamma ((3 : ℝ) / 2 + 1))) :
    ∃ v : Fin 3 → ℤ, ¬(v 0 = 0 ∧ v 1 = 0 ∧ v 2 = 0) ∧
      (M.mulVec (fun i => (v i : ℝ)) 0) ^ 2
        + (M.mulVec (fun i => (v i : ℝ)) 1) ^ 2
        + (M.mulVec (fun i => (v i : ℝ)) 2) ^ 2 < lam := by
  classical
  have hrpos : (0 : ℝ) < Real.sqrt lam := Real.sqrt_pos.mpr hlam
  have habs : (0 : ℝ) < |LinearMap.det (Matrix.toLin' M)| := abs_pos.mpr hdetne
  have hs₀ball : {v : Fin 3 → ℝ | v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 < lam}
      = (WithLp.toLp 2 : (Fin 3 → ℝ) → EuclideanSpace ℝ (Fin 3)) ⁻¹'
          Metric.ball 0 (Real.sqrt lam) := by
    ext v
    simp only [Set.mem_setOf_eq, Set.mem_preimage, Metric.mem_ball, dist_zero_right]
    rw [EuclideanSpace.norm_eq]
    have hcoords : ∀ i : Fin 3,
        ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin 3)) i‖ = |v i| := fun i => rfl
    simp only [hcoords, Fin.sum_univ_three, sq_abs]
    rw [Real.sqrt_lt_sqrt_iff (by positivity)]
  have hs₀vol : volume {v : Fin 3 → ℝ | v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 < lam}
      = volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) (Real.sqrt lam)) := by
    rw [hs₀ball]
    exact (PiLp.volume_preserving_toLp (Fin 3)).measure_preimage
      measurableSet_ball.nullMeasurableSet
  have hs₀conv : Convex ℝ {v : Fin 3 → ℝ | v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 < lam} := by
    rw [hs₀ball]
    exact Convex.linear_preimage
      (f := (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toLinearMap)
      (convex_ball 0 _)
  set S : Set (Fin 3 → ℝ) :=
    ⇑(Matrix.toLin' M) ⁻¹'
      {v : Fin 3 → ℝ | v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 < lam} with hSdef
  have hSconv : Convex ℝ S := Convex.linear_preimage hs₀conv (Matrix.toLin' M)
  have hSsymm : ∀ x ∈ S, -x ∈ S := by
    intro x hx
    simp only [hSdef, Set.mem_preimage, map_neg, Set.mem_setOf_eq, Pi.neg_apply,
      neg_sq] at hx ⊢
    exact hx
  have hSvol : volume S
      = ENNReal.ofReal (|LinearMap.det (Matrix.toLin' M)|⁻¹)
        * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) (Real.sqrt lam)) := by
    rw [hSdef, Measure.addHaar_preimage_linearMap volume hdetne, hs₀vol, abs_inv]
  have hfund := ZSpan.isAddFundamentalDomain' (Pi.basisFun ℝ (Fin 3)) volume
  have hvolF : volume (ZSpan.fundamentalDomain (Pi.basisFun ℝ (Fin 3))) = 1 := by
    rw [ZSpan.volume_fundamentalDomain]
    have hone : (Matrix.of ⇑(Pi.basisFun ℝ (Fin 3)))
        = (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
      ext i j
      simp [Pi.basisFun_apply, Pi.single_apply, Matrix.one_apply, eq_comm]
    rw [hone, Matrix.det_one]
    simp
  have hballvol : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 3))
        (Real.sqrt lam))
      = ENNReal.ofReal (Real.sqrt lam ^ 3
          * (Real.sqrt Real.pi ^ 3 / Real.Gamma ((3 : ℝ) / 2 + 1))) := by
    rw [EuclideanSpace.volume_ball]
    rw [← ENNReal.ofReal_pow hrpos.le, ← ENNReal.ofReal_mul (by positivity)]
    norm_num [Fintype.card_fin]
  have hineq : volume (ZSpan.fundamentalDomain (Pi.basisFun ℝ (Fin 3)))
      * 2 ^ Module.finrank ℝ (Fin 3 → ℝ) < volume S := by
    rw [hvolF, one_mul, hSvol, hballvol, ← ENNReal.ofReal_mul (by positivity)]
    have hrank : Module.finrank ℝ (Fin 3 → ℝ) = 3 := by
      simp
    rw [hrank, show ((2 : ENNReal) ^ 3) = ENNReal.ofReal 8 by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, ENNReal.ofReal_pow (by norm_num)]
      norm_num]
    rw [ENNReal.ofReal_lt_ofReal_iff (by positivity)]
    rw [lt_inv_mul_iff₀ habs]
    linarith
  haveI : Countable
      ↥(Submodule.span ℤ (Set.range ⇑(Pi.basisFun ℝ (Fin 3)))).toAddSubgroup :=
    (inferInstance :
      Countable ↥(Submodule.span ℤ (Set.range ⇑(Pi.basisFun ℝ (Fin 3)))))
  obtain ⟨x, hx0, hxS⟩ :=
    exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure
      hfund hSsymm hSconv hineq
  have hxmem : (x : Fin 3 → ℝ)
      ∈ Submodule.span ℤ (Set.range ⇑(Pi.basisFun ℝ (Fin 3))) := by
    have := x.2
    rwa [Submodule.mem_toAddSubgroup] at this
  obtain ⟨v, hv⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hxmem
  have hxfun : ∀ j, (x : Fin 3 → ℝ) j = (v j : ℝ) := by
    intro j
    rw [← hv]
    simp [Pi.basisFun_apply, Pi.single_apply, zsmul_eq_mul]
  have hfuneq : (fun i => ((v i : ℤ) : ℝ)) = (x : Fin 3 → ℝ) := by
    funext j
    rw [hxfun j]
  refine ⟨v, ?_, ?_⟩
  · rintro ⟨h0, h1, h2⟩
    apply hx0
    have hcoe : (x : Fin 3 → ℝ) = 0 := by
      funext j
      rw [hxfun j]
      fin_cases j <;> simp [h0, h1, h2]
    exact (ZeroMemClass.coe_eq_zero).mp hcoe
  · have hxS' := hxS
    rw [hSdef, Set.mem_preimage, Matrix.toLin'_apply, Set.mem_setOf_eq] at hxS'
    rw [hfuneq]
    exact hxS'

end LeanEval.NumberTheory.ConwaySchneebergerFifteenProblem.Fifteen
