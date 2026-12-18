import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.ComplexCharacterConjugation
import Conjectures.EmberEdisonNumberTheory.OaiLargePrimeGapDensity.PrimeGaps.SiegelBounds

/-
Adapted from openai/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0.
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity
-/

namespace OAI

/-! # Bridges from the proved Siegel value bound to actual real zeros

The three reused character-analysis modules are the unchanged completed result
028 sources at f5371230bbb5024338caeeb3a6eaf46fb2cd4842. The derivative bridge
below specializes their regular Dirichlet-series bound near the line Re(s)=1.
-/

namespace Ostmann

open Filter Topology Complex

 theorem real_character_quadratic {q : ℕ} [NeZero q] (χ : DirichletCharacter ℝ q) :
    χ.IsQuadratic := by
  intro x
  by_cases hx : IsUnit x
  · obtain ⟨u, rfl⟩ := hx
    have hh := χ.unit_norm_eq_one u
    rw [Real.norm_eq_abs] at hh
    rcases abs_eq_abs.mp (hh.trans (abs_one.symm)) with h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  · exact Or.inl (χ.map_nonunit hx)

set_option maxHeartbeats 800000 in
 theorem character_deriv_small_power {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 2) :
    ∃ K : ℝ, 0 < K ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
      ∀ s : ℂ, 1 - η / 2 ≤ s.re →
      ‖deriv χ.LFunction s‖ ≤ K * (((q : ℝ) + 2) * (‖s‖ + 2)) ^ (2 * η) := by
  obtain ⟨K, hK, h⟩ := LargePrimeGaps.regularSeries_deriv_norm_small_power hη hη1
  refine ⟨K, hK, ?_⟩
  intro q _ χ hχ s hs
  have he : LargePrimeGaps.regularSeries
      (LargePrimeGaps.positiveCoefficients (fun n => χ (n : ZMod q))) 0 =ᶠ[𝓝 s] χ.LFunction := by
    filter_upwards [(continuous_re.tendsto s).eventually
      (lt_mem_nhds (by linarith : 0 < s.re))] with z hz
    exact LargePrimeGaps.regularSeries_character_eq hχ hz
  rw [← he.deriv_eq]
  have hb := h _ 0 (q + 1) (LargePrimeGaps.positiveCoefficients_zero _)
    (LargePrimeGaps.positiveCoefficients_norm_le (fun n => χ.norm_le_one _))
    (by simp) (by positivity) (fun t _ => LargePrimeGaps.discrepancy_character_bound hχ t) s hs
  convert hb using 1
  congr 3
  ring

set_option maxHeartbeats 800000 in
 theorem character_zero_value_bound {η K : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 2)
    (hK : 0 < K) (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    (hd : ∀ s : ℂ, 1 - η / 2 ≤ s.re →
      ‖deriv χ.LFunction s‖ ≤ K * (((q : ℝ) + 2) * (‖s‖ + 2)) ^ (2 * η))
    {β : ℝ} (hβ : 1 - η / 2 ≤ β) (hβ1 : β < 1) (hz : χ.LFunction (β : ℂ) = 0) :
    ‖χ.LFunction 1‖ ≤ (1 - β) * (K * 4 ^ (2 * η) * ((q : ℝ) + 2) ^ (2 * η)) := by
  have hbnd : ∀ s ∈ Metric.closedBall (1 : ℂ) (η / 2),
      ‖deriv χ.LFunction s‖ ≤ K * 4 ^ (2 * η) * ((q : ℝ) + 2) ^ (2 * η) := by
    intro s hs
    have hsD := Metric.mem_closedBall.mp hs
    have hsR : 1 - η / 2 ≤ s.re := by
      have hh := Complex.re_le_norm (1 - s)
      rw [Complex.sub_re, Complex.one_re, ← dist_eq_norm, dist_comm] at hh
      linarith
    have hsN : ‖s‖ ≤ 2 := by
      have hh : ‖s‖ ≤ dist s 1 + 1 := by simpa only [norm_one, sub_add_cancel, dist_eq_norm] using norm_add_le (s - 1) (1 : ℂ)
      linarith
    calc
      _ ≤ K * (((q : ℝ) + 2) * (‖s‖ + 2)) ^ (2 * η) := hd s hsR
      _ ≤ K * (((q : ℝ) + 2) * 4) ^ (2 * η) := by gcongr; nlinarith
      _ = _ := by rw [Real.mul_rpow (by positivity) (by norm_num)]; ring
  have hbetaMem : (β : ℂ) ∈ Metric.closedBall (1 : ℂ) (η / 2) := by
    rw [Metric.mem_closedBall, dist_eq_norm, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith : β - 1 < 0)]
    linarith
  have honeMem : (1 : ℂ) ∈ Metric.closedBall (1 : ℂ) (η / 2) := by
    simp only [Metric.mem_closedBall, dist_self]
    positivity
  have hh := (convex_closedBall (1 : ℂ) (η / 2)).norm_image_sub_le_of_norm_deriv_le
    (fun s _ => (DirichletCharacter.differentiable_LFunction hχ s)) hbnd hbetaMem honeMem
  rw [hz, sub_zero] at hh
  have hnorm : ‖(1 : ℂ) - (β : ℂ)‖ = 1 - β := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by linarith : 0 < 1 - β)]
  rw [hnorm] at hh
  nlinarith [hh]

end Ostmann

end OAI


namespace OAI

/-! # Siegel's bound for the actual primitive real zeros

The proved quadratic L-value estimate is combined with a small-power bound
for the derivative in a fixed strip. Constants may depend on the exponent.
-/

namespace Ostmann

open Complex

set_option maxHeartbeats 800000 in
theorem publishedSiegelBound : PublishedSiegelBound := by
  intro ε hε
  let η : ℝ := min (ε / 4) (1 / 4)
  have hη : 0 < η := lt_min (by positivity) (by norm_num)
  have hη4 : η ≤ 1 / 4 := min_le_right _ _
  have hηε : 3 * η ≤ ε := by have := min_le_left (ε / 4) (1 / 4); dsimp [η]; linarith
  obtain ⟨c, hc, hL⟩ := LargePrimeGaps.quadratic_siegel hη (by linarith : η ≤ 1)
  obtain ⟨K, hK, hd⟩ := character_deriv_small_power hη (by linarith : η ≤ 1 / 2)
  let D : ℝ := K * 4 ^ (2 * η)
  let C : ℝ := max (D * 3 ^ ε / c) (2 / η)
  have hD : 0 < D := mul_pos hK (Real.rpow_pos_of_pos (by norm_num) _)
  have hC : 0 < C := lt_max_of_lt_right (by positivity)
  refine ⟨C, hC, ?_⟩
  intro e
  let : NeZero e.modulus := ⟨e.positive.ne'⟩
  have hq : (1 : ℝ) ≤ e.modulus := by exact_mod_cast e.positive
  have hqpow : 1 ≤ (e.modulus : ℝ) ^ ε := Real.one_le_rpow hq hε.le
  have hgap : 0 < 1 - e.beta := sub_pos.mpr e.beta_lt_one
  by_cases hnear : 1 - η / 2 ≤ e.beta
  · let rc : PrimitiveRealCharacter := ⟨e.modulus, e.positive, e.character, e.primitive, e.nontrivial⟩
    let χ := rc.complexCharacter
    have hχ : χ ≠ 1 := rc.asComplex.nontrivial
    have hχprim : χ.IsPrimitive := rc.asComplex.primitive
    have hχquad : χ ^ 2 = 1 :=
      ((real_character_quadratic e.character).comp Complex.ofRealHom).sq_eq_one
    have hlow := hL e.modulus χ hχprim hχ hχquad
    have hzero : χ.LFunction (e.beta : ℂ) = 0 := e.zero
    have hu := character_zero_value_bound hη (by linarith) hK e.modulus χ hχ
      (hd e.modulus χ hχ) hnear e.beta_lt_one hzero
    let R : ℝ := e.modulus + 2
    have hR : 0 < R := by dsimp [R]; positivity
    have hR1 : 1 ≤ R := by dsimp [R]; linarith
    have hlowR : c * R ^ (-η) ≤ ‖χ.LFunction 1‖ := by
      apply le_trans ?_ hlow
      apply mul_le_mul_of_nonneg_left ?_ hc.le
      exact Real.rpow_le_rpow_of_nonpos (by positivity) (by dsimp [R]; linarith) (by linarith)
    have hm := mul_le_mul_of_nonneg_right (hlowR.trans hu) (Real.rpow_nonneg hR.le η)
    have he : R ^ (-η) * R ^ η = 1 := by rw [← Real.rpow_add hR]; simp
    have huR : c ≤ (1 - e.beta) * D * R ^ (3 * η) := by
      have hr : R ^ (2 * η) * R ^ η = R ^ (3 * η) := by
        rw [← Real.rpow_add hR]
        congr 1
        ring
      calc
        c = c * R ^ (-η) * R ^ η := by rw [mul_assoc c, he, mul_one]
        _ ≤ (1 - e.beta) * (D * R ^ (2 * η)) * R ^ η := hm
        _ = (1 - e.beta) * D * (R ^ (2 * η) * R ^ η) := by ring
        _ = _ := by rw [hr]
    have hpow : R ^ (3 * η) ≤ 3 ^ ε * (e.modulus : ℝ) ^ ε := by
      calc
        _ ≤ R ^ ε := Real.rpow_le_rpow_of_exponent_le hR1 hηε
        _ ≤ (3 * (e.modulus : ℝ)) ^ ε :=
          Real.rpow_le_rpow hR.le (by dsimp [R]; linarith) hε.le
        _ = _ := Real.mul_rpow (by norm_num) (by positivity)
    have hraw : c ≤ (1 - e.beta) * D * (3 ^ ε * (e.modulus : ℝ) ^ ε) :=
      huR.trans (mul_le_mul_of_nonneg_left hpow (mul_nonneg hgap.le hD.le))
    have hone : 1 ≤ (D * 3 ^ ε / c * (e.modulus : ℝ) ^ ε) * (1 - e.beta) := by
      calc
        1 = c / c := (div_self hc.ne').symm
        _ ≤ ((1 - e.beta) * D * (3 ^ ε * (e.modulus : ℝ) ^ ε)) / c :=
          div_le_div_of_nonneg_right hraw hc.le
        _ = _ := by ring
    have hbound : (1 - e.beta)⁻¹ ≤ D * 3 ^ ε / c * (e.modulus : ℝ) ^ ε := by
      rw [← one_div]
      exact (div_le_iff₀ hgap).mpr hone
    exact hbound.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · have hfar : (1 - e.beta)⁻¹ ≤ 2 / η := by
      have hh := one_div_le_one_div_of_le (by positivity : 0 < η / 2)
        (show η / 2 ≤ 1 - e.beta by linarith)
      simpa only [one_div, inv_div] using hh
    exact hfar.trans ((le_max_right _ _).trans (le_mul_of_one_le_right hC.le hqpow))

end Ostmann

end OAI
