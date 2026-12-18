import Conjectures.Erdos.P269.Part34
noncomputable section
/- Inlined local module SignDensityPointSymbol. -/
section




/-! Point-mass symbols and their exact multiplicative calculus. -/

namespace Erdos269Proof

open Polynomial Filter
open scoped Distributions Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

abbrev PointDirectionExpression (E : Type*) := List (ℝ × List E)

noncomputable def pointDirectionExpressionOperator (P : PointDirectionExpression E)
    (T : 𝓓'((⊤ : TopologicalSpace.Opens E), ℝ)) : 𝓓'((⊤ : TopologicalSpace.Opens E), ℝ) :=
  (P.map fun term => term.1 • distributionDirections term.2 T).sum

noncomputable def pointDirectionExpressionDistribution (P : PointDirectionExpression E) :
    𝓓'((⊤ : TopologicalSpace.Opens E), ℝ) :=
  pointDirectionExpressionOperator P (Distribution.delta 0)

noncomputable def signedDirectionSymbol (directions : List E) (a : E →L[ℝ] ℝ) : ℝ :=
  (directions.map (fun v => -a v)).prod

noncomputable def pointDirectionExpressionSymbol (P : PointDirectionExpression E)
    (a : E →L[ℝ] ℝ) : ℝ :=
  (P.map fun term => term.1 * signedDirectionSymbol term.2 a).sum

def HasNonzeroPointResolution (T : 𝓓'((⊤ : TopologicalSpace.Opens E), ℝ)) : Prop :=
  ∃ ds : List E, ∃ P : PointDirectionExpression E,
    distributionDirections ds T = pointDirectionExpressionDistribution P ∧
      ∃ a : E →L[ℝ] ℝ, pointDirectionExpressionSymbol P a ≠ 0

theorem signedDirectionSymbol_eq_unsigned (ds : List E) (a : E →L[ℝ] ℝ) :
    signedDirectionSymbol ds a = (-1 : ℝ) ^ ds.length * (ds.map a).prod := by
  induction ds with
  | nil => simp [signedDirectionSymbol]
  | cons d rest ih =>
    simp only [signedDirectionSymbol, List.length_cons, List.map_cons, List.prod_cons] at ih ⊢
    rw [ih, pow_succ]
    ring

theorem signedDirectionSymbol_append (xs ys : List E) (a : E →L[ℝ] ℝ) :
    signedDirectionSymbol (xs ++ ys) a = signedDirectionSymbol xs a * signedDirectionSymbol ys a :=
  by simp only [signedDirectionSymbol, List.map_append, List.prod_append]

theorem pointDirectionExpressionDistribution_eval (P : PointDirectionExpression E)
    (a : E →L[ℝ] ℝ) (φ : 𝓓((⊤ : TopologicalSpace.Opens E), ℝ))
    (hφ : (φ : E → ℝ) =ᶠ[𝓝 0] fun x => Real.exp (a x)) :
    pointDirectionExpressionDistribution P φ = pointDirectionExpressionSymbol P a := by
  induction P with
  | nil =>
    simp only [pointDirectionExpressionDistribution, pointDirectionExpressionOperator,
      pointDirectionExpressionSymbol, List.map_nil, List.sum_nil, zero_apply]
  | cons term rest ih =>
    simp only [pointDirectionExpressionDistribution, pointDirectionExpressionOperator,
      pointDirectionExpressionSymbol, List.map_cons, List.sum_cons, add_apply, smul_apply,
      smul_eq_mul] at ih ⊢
    rw [ih, signedDirectionSymbol_eq_unsigned]
    have hlocal : (φ : E → ℝ) =ᶠ[𝓝 0] fun x => (1 : ℝ) * Real.exp (a (x - 0)) :=
      by simpa only [sub_zero, one_mul] using hφ
    rw [pointDistribution_exponential_symbol a 0 term.2 1 φ hlocal, mul_one]

theorem exists_pointExponentialTest [FiniteDimensional ℝ E] (a : E →L[ℝ] ℝ) :
    ∃ φ : 𝓓((⊤ : TopologicalSpace.Opens E), ℝ),
      (φ : E → ℝ) =ᶠ[𝓝 0] fun x => Real.exp (a x) := by
  obtain ⟨ρ, _, hρ⟩ := exists_pointUnitBump (E := E)
  let φ : 𝓓((⊤ : TopologicalSpace.Opens E), ℝ) :=
    ⟨fun x => ρ x * Real.exp (a x), ρ.contDiff.mul a.contDiff.exp,
      ρ.hasCompactSupport.mul_right, by simp⟩
  refine ⟨φ, ?_⟩
  filter_upwards [hρ] with x hx
  change ρ x * Real.exp (a x) = _
  rw [hx, one_mul]

theorem pointDirectionExpressionSymbol_congr_distribution [FiniteDimensional ℝ E]
    {P Q : PointDirectionExpression E}
    (h : pointDirectionExpressionDistribution P = pointDirectionExpressionDistribution Q)
    (a : E →L[ℝ] ℝ) :
    pointDirectionExpressionSymbol P a = pointDirectionExpressionSymbol Q a := by
  obtain ⟨φ, hφ⟩ := exists_pointExponentialTest a
  rw [← pointDirectionExpressionDistribution_eval P a φ hφ,
    ← pointDirectionExpressionDistribution_eval Q a φ hφ, h]

theorem pointDirectionExpressionDistribution_family_derivative
    (P : PointDirectionExpression E) (ds : List E) :
    distributionDirections ds (pointDirectionExpressionDistribution P) =
      pointDirectionExpressionDistribution (P.map fun term => (term.1, term.2 ++ ds)) := by
  induction P with
  | nil => simp [pointDirectionExpressionDistribution, pointDirectionExpressionOperator]
  | cons term rest ih =>
    simp only [pointDirectionExpressionDistribution, pointDirectionExpressionOperator,
      List.map_cons, List.sum_cons, map_add, map_smul] at ih ⊢
    rw [ih, distributionDirections_append]

theorem pointDirectionExpressionSymbol_family_derivative (P : PointDirectionExpression E)
    (ds : List E) (a : E →L[ℝ] ℝ) :
    pointDirectionExpressionSymbol (P.map fun term => (term.1, term.2 ++ ds)) a =
      pointDirectionExpressionSymbol P a * signedDirectionSymbol ds a := by
  induction P with
  | nil => simp [pointDirectionExpressionSymbol]
  | cons term rest ih =>
    simp only [pointDirectionExpressionSymbol, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, signedDirectionSymbol_append]
    ring

theorem pointDirectionExpressionDistribution_scale (P : PointDirectionExpression E) (c : ℝ) :
    c • pointDirectionExpressionDistribution P =
      pointDirectionExpressionDistribution (P.map fun term => (c * term.1, term.2)) := by
  induction P with
  | nil => simp [pointDirectionExpressionDistribution, pointDirectionExpressionOperator]
  | cons term rest ih =>
    simp only [pointDirectionExpressionDistribution, pointDirectionExpressionOperator,
      List.map_cons, List.sum_cons, smul_add] at ih ⊢
    rw [ih, mul_smul]

theorem pointDirectionExpressionSymbol_scale (P : PointDirectionExpression E)
    (c : ℝ) (a : E →L[ℝ] ℝ) :
    pointDirectionExpressionSymbol (P.map fun term => (c * term.1, term.2)) a =
      c * pointDirectionExpressionSymbol P a := by
  induction P with
  | nil => simp [pointDirectionExpressionSymbol]
  | cons term rest ih =>
    simp only [pointDirectionExpressionSymbol, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    ring

theorem pointDirectionExpressionSymbol_project (P : PointDirectionExpression E)
    (p : E →L[ℝ] F) (a : F →L[ℝ] ℝ) :
    pointDirectionExpressionSymbol (P.map fun term => (term.1, term.2.map p)) a =
      pointDirectionExpressionSymbol P (a.comp p) := by
  simp only [pointDirectionExpressionSymbol, List.map_map, Function.comp_def,
    signedDirectionSymbol, ContinuousLinearMap.comp_apply]

private noncomputable def directionSymbolLinePoly (ds : List E) (a b : E →L[ℝ] ℝ) :
    ℝ[X] :=
  (ds.map fun v => C (-a v) + C (-(b v - a v)) * X).prod

private theorem directionSymbolLinePoly_eval (ds : List E) (a b : E →L[ℝ] ℝ) (t : ℝ) :
    (directionSymbolLinePoly ds a b).eval t = signedDirectionSymbol ds (a + t • (b - a)) := by
  induction ds with
  | nil => simp [directionSymbolLinePoly, signedDirectionSymbol]
  | cons v rest ih =>
    simp only [directionSymbolLinePoly, signedDirectionSymbol, List.map_cons, List.prod_cons,
      eval_mul, eval_add, eval_C, eval_X, add_apply, smul_apply, sub_apply, smul_eq_mul] at ih ⊢
    rw [ih]
    ring

private noncomputable def pointSymbolLinePoly (P : PointDirectionExpression E)
    (a b : E →L[ℝ] ℝ) : ℝ[X] :=
  (P.map fun term => C term.1 * directionSymbolLinePoly term.2 a b).sum

private theorem pointSymbolLinePoly_eval (P : PointDirectionExpression E)
    (a b : E →L[ℝ] ℝ) (t : ℝ) :
    (pointSymbolLinePoly P a b).eval t = pointDirectionExpressionSymbol P (a + t • (b - a)) := by
  induction P with
  | nil => simp [pointSymbolLinePoly, pointDirectionExpressionSymbol]
  | cons term rest ih =>
    simp only [pointSymbolLinePoly, pointDirectionExpressionSymbol, List.map_cons, List.sum_cons,
      eval_add, eval_mul, eval_C, directionSymbolLinePoly_eval] at ih ⊢
    rw [ih]

/-- Two nonzero point symbols are simultaneously nonzero at some covector. -/
theorem pointDirectionExpressionSymbol_simultaneously_nonzero
    (P Q : PointDirectionExpression E)
    (hP : ∃ a : E →L[ℝ] ℝ, pointDirectionExpressionSymbol P a ≠ 0)
    (hQ : ∃ b : E →L[ℝ] ℝ, pointDirectionExpressionSymbol Q b ≠ 0) :
    ∃ c : E →L[ℝ] ℝ, pointDirectionExpressionSymbol P c *
      pointDirectionExpressionSymbol Q c ≠ 0 := by
  obtain ⟨a, ha⟩ := hP
  obtain ⟨b, hb⟩ := hQ
  have hP₀ : pointSymbolLinePoly P a b ≠ 0 := by
    intro hz
    have h := pointSymbolLinePoly_eval P a b 0
    rw [hz, eval_zero, zero_smul, add_zero] at h
    exact ha h.symm
  have hQ₁ : pointSymbolLinePoly Q a b ≠ 0 := by
    intro hz
    have h := pointSymbolLinePoly_eval Q a b 1
    rw [hz, eval_zero, one_smul, show a + (b - a) = b by abel] at h
    exact hb h.symm
  by_contra! h
  apply mul_ne_zero hP₀ hQ₁
  apply Polynomial.funext
  intro t
  rw [eval_mul, eval_zero, pointSymbolLinePoly_eval, pointSymbolLinePoly_eval, h]

theorem exists_signedDirectionSymbol_ne_zero
    (ds : List E) (hds : ∀ v ∈ ds, v ≠ 0)
    (hsep : ∀ v : E, v ≠ 0 → ∃ a : E →L[ℝ] ℝ, a v ≠ 0) :
    ∃ a : E →L[ℝ] ℝ, signedDirectionSymbol ds a ≠ 0 := by
  induction ds with
  | nil => exact ⟨0, by simp [signedDirectionSymbol]⟩
  | cons v rest ih =>
    obtain ⟨a, ha⟩ := hsep v (hds v List.mem_cons_self)
    obtain ⟨b, hb⟩ := ih (fun w hw => hds w (List.mem_cons_of_mem v hw))
    obtain ⟨c, hc⟩ := pointDirectionExpressionSymbol_simultaneously_nonzero
      [(1, [v])] [(1, rest)]
      ⟨a, by simpa [pointDirectionExpressionSymbol, signedDirectionSymbol] using ha⟩
      ⟨b, by simpa [pointDirectionExpressionSymbol] using hb⟩
    exact ⟨c, by
      simpa only [pointDirectionExpressionSymbol, signedDirectionSymbol, List.map_cons,
        List.map_nil, List.sum_cons, List.sum_nil, List.prod_cons, List.prod_nil,
        one_mul, mul_one, add_zero] using hc⟩

end Erdos269Proof

end

/- Inlined local module SignDensityProjection. -/
section



/-! A transverse cone projection preserves exactly the residual point symbol. -/

namespace Erdos269Proof

open MeasureTheory
open scoped Distributions

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
theorem simplicialConeParameter_project {n : ℕ} (p : E →L[ℝ] F)
    (x : E) (ray : Fin n → E) (z : Fin n → ℝ) :
    p (simplicialConeParameter x ray z) =
      simplicialConeParameter (p x) (p ∘ ray) z := by
  simp [simplicialConeParameter, Fintype.linearCombination_apply, Function.comp_def]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem simplicialConeMeasure_project {n : ℕ} (p : E →L[ℝ] F)
    (x : E) (ray : Fin n → E) :
    Measure.map p (simplicialConeMeasure x ray) =
      simplicialConeMeasure (p x) (p ∘ ray) := by
  have hcont : Continuous (simplicialConeParameter x ray) :=
    continuous_const.add (Fintype.linearCombination ℝ ray).continuous_of_finiteDimensional
  unfold simplicialConeMeasure
  rw [Measure.map_map p.continuous.measurable hcont.measurable]
  congr 1
  funext z
  exact simplicialConeParameter_project p x ray z

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem projected_simplicialConeDistribution_apply {n : ℕ} (p : E →L[ℝ] F)
    (x : E) (ray : Fin n → E) (hlinear : LinearIndependent ℝ (p ∘ ray))
    (φ : 𝓓((⊤ : TopologicalSpace.Opens F), ℝ)) :
    simplicialConeDistribution (p x) (p ∘ ray) φ =
      ∫ z, φ (p (simplicialConeParameter x ray z)) ∂positiveOrthantMeasure n := by
  rw [simplicialConeDistribution_apply (p x) hlinear]
  simp only [simplicialConeParameter_project]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem projected_cone_sum_eq_of_test_integrals {J : Type*} (p : E →L[ℝ] F)
    (cones : Finset J) (dim : J → ℕ) (ray : ∀ j, Fin (dim j) → E) (weight : J → ℝ)
    (hlinear : ∀ j ∈ cones, LinearIndependent ℝ (p ∘ ray j))
    (jump : ℝ) (T : 𝓓'((⊤ : TopologicalSpace.Opens F), ℝ))
    (htest : ∀ φ : 𝓓((⊤ : TopologicalSpace.Opens F), ℝ),
      (∑ j ∈ cones, weight j *
        ∫ z, φ (p (simplicialConeParameter 0 (ray j) z)) ∂positiveOrthantMeasure (dim j)) =
          jump * T φ) :
    (∑ j ∈ cones, weight j • simplicialConeDistribution 0 (p ∘ ray j)) = jump • T := by
  ext φ
  simp only [sum_apply, smul_apply, smul_eq_mul]
  rw [← htest φ]
  apply Finset.sum_congr rfl
  intro j hj
  rw [← map_zero p, projected_simplicialConeDistribution_apply p 0 (ray j) (hlinear j hj)]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
theorem pointDirectionExpressionDistribution_of_finset {J : Type*}
    (cones : Finset J) (weight : J → ℝ) (rest : J → List E) :
    pointDirectionExpressionDistribution (cones.toList.map (fun j => (weight j, rest j))) =
      ∑ j ∈ cones, weight j •
        distributionDirections (rest j) (Distribution.delta 0 : 𝓓'((⊤ : TopologicalSpace.Opens E), ℝ)) := by
  simp only [pointDirectionExpressionDistribution, pointDirectionExpressionOperator,
    List.map_map, Function.comp_def, Finset.sum_map_toList]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
theorem pointDirectionExpressionSymbol_of_finset {J : Type*}
    (cones : Finset J) (weight : J → ℝ) (rest : J → List E) (a : E →L[ℝ] ℝ) :
    pointDirectionExpressionSymbol (cones.toList.map (fun j => (weight j, rest j))) a =
      ∑ j ∈ cones, weight j * signedDirectionSymbol (rest j) a := by
  simp only [pointDirectionExpressionSymbol, List.map_map, Function.comp_def, Finset.sum_map_toList]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace F] [BorelSpace F] in
theorem finite_dimensional_dual_separates (v : F) (hv : v ≠ 0) :
    ∃ a : F →L[ℝ] ℝ, a v ≠ 0 := by
  obtain ⟨a, ha⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℝ)
    (fun _ : Unit => v) (fun _ => hv)
  exact ⟨a.toContinuousLinearMap, ha ()⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Project the transverse walls before taking residual ray derivatives.
The exact projected density relation and the lower-dimensional point symbol
detect a nonzero point symbol in the original space. -/
theorem signDensity_projection_residual_nonzero {J : Type*}
    (p : E →L[ℝ] F) (cones : Finset J) (dim : J → ℕ)
    (ray : ∀ j, Fin (dim j) → E) (weight : J → ℝ)
    (directions : List E) (rest : J → List E)
    (hlinear : ∀ j ∈ cones, LinearIndependent ℝ (p ∘ ray j))
    (hperm : ∀ j ∈ cones, directions.Perm (List.ofFn (ray j) ++ rest j))
    (htransverse : ∀ v ∈ directions, p v ≠ 0)
    {jump : ℝ} (hjump : jump ≠ 0) (T₀ : 𝓓'((⊤ : TopologicalSpace.Opens F), ℝ))
    (hProjection :
      (∑ j ∈ cones, weight j • simplicialConeDistribution 0 (p ∘ ray j)) = jump • T₀)
    (hLower : HasNonzeroPointResolution T₀) :
    ∃ a : E →L[ℝ] ℝ,
      (∑ j ∈ cones, weight j * signedDirectionSymbol (rest j) a) ≠ 0 := by
  let P : PointDirectionExpression E := cones.toList.map (fun j => (weight j, rest j))
  let Q : PointDirectionExpression F := P.map (fun term => (term.1, term.2.map p))
  let vs := directions.map p
  have hperm₀ (j : J) (hj : j ∈ cones) :
      vs.Perm (List.ofFn (p ∘ ray j) ++ (rest j).map p) := by
    simpa only [vs, List.map_append, List.map_ofFn] using (hperm j hj).map (⇑p)
  have hQ : distributionDirections vs (jump • T₀) = pointDirectionExpressionDistribution Q := by
    rw [← hProjection,
      distributionDirections_cone_sum_to_points cones dim (fun _ => 0) (fun j => p ∘ ray j)
        weight vs (fun j => (rest j).map p) hlinear hperm₀]
    simpa only [P, Q, List.map_map, Function.comp_def] using
      (pointDirectionExpressionDistribution_of_finset cones weight (fun j => (rest j).map p)).symm
  obtain ⟨ds, R, hR, hnz⟩ := hLower
  have hcomm : distributionDirections ds (distributionDirections vs (jump • T₀)) =
      jump • distributionDirections vs (distributionDirections ds T₀) := by
    rw [← distributionDirections_append, distributionDirections_perm (List.perm_append_comm (l₁ := vs) (l₂ := ds)),
      distributionDirections_append, map_smul, map_smul]
  have hExpr : pointDirectionExpressionDistribution (Q.map (fun term => (term.1, term.2 ++ ds))) =
      pointDirectionExpressionDistribution ((R.map (fun term => (term.1, term.2 ++ vs))).map
        (fun term => (jump * term.1, term.2))) := by
    rw [← pointDirectionExpressionDistribution_family_derivative, ← hQ, hcomm, hR,
      pointDirectionExpressionDistribution_family_derivative, pointDirectionExpressionDistribution_scale]
  have hSymbols (a : F →L[ℝ] ℝ) :
      pointDirectionExpressionSymbol Q a * signedDirectionSymbol ds a =
        jump * (pointDirectionExpressionSymbol R a * signedDirectionSymbol vs a) := by
    simpa only [pointDirectionExpressionSymbol_family_derivative, pointDirectionExpressionSymbol_scale]
      using pointDirectionExpressionSymbol_congr_distribution hExpr a
  have hvs : ∀ v ∈ vs, v ≠ 0 := by
    intro v hv
    obtain ⟨v', hv', rfl⟩ := List.mem_map.mp hv
    exact htransverse v' hv'
  obtain ⟨b, hb⟩ := exists_signedDirectionSymbol_ne_zero vs hvs finite_dimensional_dual_separates
  obtain ⟨a, ha⟩ := pointDirectionExpressionSymbol_simultaneously_nonzero R [(1, vs)] hnz
    ⟨b, by simpa [pointDirectionExpressionSymbol] using hb⟩
  have ha' : pointDirectionExpressionSymbol R a * signedDirectionSymbol vs a ≠ 0 := by
    simpa [pointDirectionExpressionSymbol] using ha
  have hQa : pointDirectionExpressionSymbol Q a ≠ 0 := by
    intro h
    exact (mul_ne_zero hjump ha') (by simpa only [h, zero_mul] using (hSymbols a).symm)
  refine ⟨a.comp p, ?_⟩
  rw [show (∑ j ∈ cones, weight j * signedDirectionSymbol (rest j) (a.comp p)) =
    pointDirectionExpressionSymbol P (a.comp p) from
      (pointDirectionExpressionSymbol_of_finset cones weight rest (a.comp p)).symm]
  exact (pointDirectionExpressionSymbol_project P p a) ▸ hQa

theorem signDensity_projection_step {J : Type*}
    (p : E →L[ℝ] F) (cones : Finset J) (dim : J → ℕ)
    (ray : ∀ j, Fin (dim j) → E) (weight : J → ℝ)
    (directions : List E) (rest : J → List E)
    (hlinear : ∀ j ∈ cones, LinearIndependent ℝ (ray j))
    (hlinear₀ : ∀ j ∈ cones, LinearIndependent ℝ (p ∘ ray j))
    (hperm : ∀ j ∈ cones, directions.Perm (List.ofFn (ray j) ++ rest j))
    (htransverse : ∀ v ∈ directions, p v ≠ 0)
    (e : E) (T : 𝓓'((⊤ : TopologicalSpace.Opens E), ℝ))
    (hAmbient :
      Distribution.lineDerivCLM e T = ∑ j ∈ cones, weight j • simplicialConeDistribution 0 (ray j))
    {jump : ℝ} (hjump : jump ≠ 0) (T₀ : 𝓓'((⊤ : TopologicalSpace.Opens F), ℝ))
    (hProjection :
      (∑ j ∈ cones, weight j • simplicialConeDistribution 0 (p ∘ ray j)) = jump • T₀)
    (hLower : HasNonzeroPointResolution T₀) :
    HasNonzeroPointResolution T := by
  obtain ⟨a, ha⟩ := signDensity_projection_residual_nonzero p cones dim ray weight directions rest
    hlinear₀ hperm htransverse hjump T₀ hProjection hLower
  refine ⟨e :: directions, cones.toList.map (fun j => (weight j, rest j)), ?_, a, ?_⟩
  · rw [distributionDirections_cons, hAmbient,
      distributionDirections_cone_sum_to_points cones dim (fun _ => 0) ray weight directions rest
        hlinear hperm, pointDirectionExpressionDistribution_of_finset]
  · rwa [pointDirectionExpressionSymbol_of_finset]

end Erdos269Proof

end

/- Inlined local module OrdinaryWallHaarPushforward. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]



/-! The same weighted cone pairing after embedding or projecting the wall. -/

namespace Erdos269Proof

open Set Topology MeasureTheory MeasureTheory.Measure
open scoped Distributions ENNReal

variable {n d : ℕ} {V F : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [MeasurableSpace F] [BorelSpace F]

/-- The determinant weights do not change when the input wall measure is pushed forward. -/
theorem pullingHaar_map_restrict_eq_sum_cones
    (e : V →L[ℝ] F) (ray : Fin n → V) (ℓ : V →ₗ[ℝ] ℝ) (hℓ : ∀ i, 0 < ℓ (ray i))
    (b : Module.Basis (Fin d) ℝ V) (μ : Measure V) [IsAddHaarMeasure μ] :
    Measure.map e (μ.restrict (PointedCone.hull ℝ (Set.range ray) : Set V)) =
      ∑ S : pullingTopFaces ray d,
        ENNReal.ofReal (pullingTopFaceWeight ray b μ S) •
          simplicialConeMeasure 0 (e ∘ pullingFaceRayList ray S.val) := by
  rw [pullingHaar_restrict_eq_sum_cones ray ℓ hℓ b μ,
    Measure.map_finset_sum' e.continuous.measurable.aemeasurable]
  apply Finset.sum_congr rfl
  intro S _
  rw [Measure.map_smul _ e.continuous.measurable.aemeasurable, simplicialConeMeasure_project, map_zero]

theorem pullingHaar_map_restrict_finiteOnCompacts
    (e : V →L[ℝ] F) (he : Function.Injective e)
    (μ : Measure V) [IsAddHaarMeasure μ] (C : Set V) :
    IsFiniteMeasureOnCompacts (Measure.map e (μ.restrict C)) := by
  have hclosed : IsClosedEmbedding e :=
    LinearMap.isClosedEmbedding_of_injective (LinearMap.ker_eq_bot.mpr he)
  refine ⟨fun Q hQ => ?_⟩
  rw [Measure.map_apply e.continuous.measurable hQ.isClosed.measurableSet]
  exact lt_of_le_of_lt (Measure.restrict_le_self (s := C) (μ := μ) _)
    (hclosed.isProperMap.isCompact_preimage hQ).measure_lt_top

section Pairing

variable [FiniteDimensional ℝ F]

/-- Pairing of the embedded wall's restricted Haar measure with an ambient test function. -/
theorem pullingHaar_integral_eq_sum_cones
    (e : V →L[ℝ] F) (he : Function.Injective e)
    (ray : Fin n → V) (ℓ : V →ₗ[ℝ] ℝ) (hℓ : ∀ i, 0 < ℓ (ray i))
    (b : Module.Basis (Fin d) ℝ V) (μ : Measure V) [IsAddHaarMeasure μ]
    (φ : 𝓓((⊤ : TopologicalSpace.Opens F), ℝ)) :
    (∫ x in (PointedCone.hull ℝ (Set.range ray) : Set V), φ (e x) ∂μ) =
      ∑ S : pullingTopFaces ray d,
        pullingTopFaceWeight ray b μ S *
          simplicialConeDistribution 0 (e ∘ pullingFaceRayList ray S.val) φ := by
  have hEmb : MeasurableEmbedding e :=
    (LinearMap.isClosedEmbedding_of_injective (LinearMap.ker_eq_bot.mpr he)).measurableEmbedding
  rw [← hEmb.integral_map φ, pullingHaar_map_restrict_eq_sum_cones e ray ℓ hℓ b μ]
  have hli (S : pullingTopFaces ray d) :
      LinearIndependent ℝ (e ∘ pullingFaceRayList ray S.val) :=
    (pullingFaceRayList_linearIndependent ray (pullingTopFace_mem ray S)).map'
      e.toLinearMap (LinearMap.ker_eq_bot.mpr he)
  have hInt (S : pullingTopFaces ray d) : Integrable (φ : F → ℝ)
      (simplicialConeMeasure 0 (e ∘ pullingFaceRayList ray S.val)) := by
    let : IsFiniteMeasureOnCompacts (simplicialConeMeasure 0 (e ∘ pullingFaceRayList ray S.val)) :=
      simplicialConeMeasure_finiteOnCompacts 0 (hli S)
    exact φ.contDiff.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport
  rw [integral_finsetSum_measure (fun S _ => (hInt S).smul_measure ENNReal.ofReal_ne_top)]
  apply Finset.sum_congr rfl
  intro S _
  have hw : 0 ≤ pullingTopFaceWeight ray b μ S :=
    mul_nonneg (coneHaarConversion_pos b μ).le (abs_nonneg _)
  rw [integral_smul_measure, ENNReal.toReal_ofReal hw, smul_eq_mul,
    simplicialConeDistribution_apply 0 (hli S)]
  rw [simplicialConeMeasure, (simplicialConeParameter_isClosedEmbedding 0 (hli S)).measurableEmbedding.integral_map]

/-- Embedded cone density equals the finite determinant-weighted cone distribution sum. -/
theorem pullingHaar_distribution_eq_sum_cones
    (e : V →L[ℝ] F) (he : Function.Injective e)
    (ray : Fin n → V) (ℓ : V →ₗ[ℝ] ℝ) (hℓ : ∀ i, 0 < ℓ (ray i))
    (b : Module.Basis (Fin d) ℝ V) (μ : Measure V) [IsAddHaarMeasure μ] :
    Distribution.ofFun ⊤ (fun _ : F => (1 : ℝ))
      (Measure.map e (μ.restrict (PointedCone.hull ℝ (Set.range ray) : Set V))) ⊤ =
      ∑ S : pullingTopFaces ray d,
        pullingTopFaceWeight ray b μ S •
          simplicialConeDistribution 0 (e ∘ pullingFaceRayList ray S.val) := by
  let C := (PointedCone.hull ℝ (Set.range ray) : Set V)
  let ν := Measure.map e (μ.restrict C)
  let : IsFiniteMeasureOnCompacts ν := pullingHaar_map_restrict_finiteOnCompacts e he μ C
  have hl : LocallyIntegrableOn (fun _ : F => (1 : ℝ))
      (⊤ : TopologicalSpace.Opens F) ν := locallyIntegrableOn_const 1
  have hEmb : MeasurableEmbedding e :=
    (LinearMap.isClosedEmbedding_of_injective (LinearMap.ker_eq_bot.mpr he)).measurableEmbedding
  ext φ
  rw [Distribution.ofFun_apply hl]
  simp only [smul_eq_mul, mul_one, sum_apply, smul_apply]
  rw [hEmb.integral_map]
  exact pullingHaar_integral_eq_sum_cones e he ray ℓ hℓ b μ φ

end Pairing

end Erdos269Proof


end

/- Inlined local module OrdinaryWallHaarRational. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]


/-! Intrinsic wall measures of the rational coordinate sign cones and their open cells. -/

namespace Erdos269Proof

open Matrix Set MeasureTheory MeasureTheory.Measure
open scoped Distributions

def coordinateSignSet {r : ℕ} (W : Submodule ℝ (EuclideanSpace ℝ (Fin r))) (sign : Fin r → ℝ) :
    Set W :=
  W.subtype ⁻¹' coordinateSignCone W sign

/-- The intrinsic cone in a rational slice has the same polynomial-height integer generators,
with the signed coordinate section positive on every nonzero generator. -/
theorem bounded_coordinateSignSet_hull (m r : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ k : ℕ, ∀ (A : Matrix (Fin m) (Fin r) ℤ) (B : ℝ),
      1 ≤ B → (∀ i j, |(A i j : ℝ)| ≤ B) →
      ∀ (J : Finset (Fin r)) (sign : Fin r → ℝ), (∀ i, sign i ≠ 0) →
        let W := coordinateZeroSubspace (meshModeKernel A) J
        ∃ n ≤ 2 * 2 ^ r, ∃ z : Fin n → Fin r → ℤ, ∃ ray : Fin n → W,
          (∀ i, (ray i : EuclideanSpace ℝ (Fin r)) = integerEuclideanCast r (z i)) ∧
          (∀ i j, |(z i j : ℝ)| ≤ C * (B + 1) ^ k) ∧
          (∀ i, 1 ≤ ‖ray i‖ ∧ ‖ray i‖ ≤ Real.sqrt r * (C * (B + 1) ^ k)) ∧
          (∀ i, 0 < (coordinatePullingSection sign).comp W.subtype (ray i)) ∧
          coordinateSignSet W sign = (PointedCone.hull ℝ (Set.range ray) : Set W) := by
  obtain ⟨C, hC, k, H⟩ := bounded_coordinate_sign_cone_pulling m r
  refine ⟨C, hC, k, fun A B hB hA J sign hs => ?_⟩
  let W := coordinateZeroSubspace (meshModeKernel A) J
  let K := coordinateSignCone W sign
  obtain ⟨n, hn, z, hdata, _, hcover, _⟩ := H A B hB hA J sign hs
  let a (i : Fin n) := integerEuclideanCast r (z i)
  have haK (i : Fin n) : a i ∈ K := (hdata i).1
  have haℓ (i : Fin n) : 0 < coordinatePullingSection sign (a i) :=
    coordinatePullingSection_pos hs (haK i)
      (norm_pos_iff.mp (zero_lt_one.trans_le (hdata i).2.2.1))
  let ray (i : Fin n) : W := ⟨a i, (haK i).1⟩
  refine ⟨n, hn, z, ray, fun _ => rfl, fun i => (hdata i).2.1,
    fun i => (hdata i).2.2, haℓ, ?_⟩
  have hK : K = (PointedCone.hull ℝ (Set.range a) : Set _) :=
    hcover.trans (pullingFaces_cover a (coordinatePullingSection sign) haℓ).symm
  let f := W.subtype.restrictScalars (Nonneg ℝ)
  have hf : Submodule.map f (PointedCone.hull ℝ (Set.range ray)) =
      PointedCone.hull ℝ (Set.range a) := by
    unfold PointedCone.hull
    rw [Submodule.map_span, ← Set.range_comp]
    rfl
  ext x
  change ((x : W) : EuclideanSpace ℝ (Fin r)) ∈ K ↔ _
  rw [hK, SetLike.mem_coe, ← hf]
  constructor
  · rintro ⟨y, hy, hxy⟩
    have heq : y = x := Subtype.ext hxy
    exact heq ▸ hy
  · intro hx
    exact ⟨x, hx, rfl⟩

/-- On Haar measure, the closed sign cone and the strict sign cell have the same restriction.
The strict tests run over exactly the nonzero restricted coordinate forms. -/
theorem coordinateSignSet_ae_eq_strict {r : ℕ}
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin r))) (sign : Fin r → ℝ)
    (hs : ∀ i, sign i ≠ 0) (I : Finset (Fin r))
    (hzero : ∀ i ∉ I, ∀ x : W, (x : EuclideanSpace ℝ (Fin r)) i = 0)
    (hnz : ∀ i ∈ I, ∃ x : W, (x : EuclideanSpace ℝ (Fin r)) i ≠ 0)
    (μ : Measure W) [IsAddHaarMeasure μ] :
    coordinateSignSet W sign =ᵐ[μ]
      {x : W | ∀ i ∈ I, 0 < sign i * (x : EuclideanSpace ℝ (Fin r)) i} := by
  classical
  let coord (i : Fin r) := (PiLp.projₗ (𝕜 := ℝ) 2 (fun _ : Fin r => ℝ) i).comp W.subtype
  let boundary : Set W := ⋃ i : I, ((coord i).ker : Set W)
  have hb : μ boundary = 0 := by
    apply measure_iUnion_null
    intro i
    obtain ⟨x, hx⟩ := hnz i i.property
    apply Measure.addHaar_submodule μ
    intro h
    exact hx ((LinearMap.mem_ker).mp (h.symm ▸ (Submodule.mem_top : x ∈ ⊤)))
  have hAE : ∀ᵐ x ∂μ, x ∉ boundary := by rw [ae_iff]; simpa using hb
  filter_upwards [hAE] with x hx

  change ((x : EuclideanSpace ℝ (Fin r)) ∈ coordinateSignCone W sign) ↔ _
  constructor
  · intro h i hi
    have hne : (x : EuclideanSpace ℝ (Fin r)) i ≠ 0 := fun hzero' =>
      hx (Set.mem_iUnion.mpr ⟨⟨i, hi⟩, LinearMap.mem_ker.mpr hzero'⟩)
    exact lt_of_le_of_ne (h.2 i) (Ne.symm (mul_ne_zero (hs i) hne))
  · intro h
    refine ⟨x.property, fun i => ?_⟩
    by_cases hi : i ∈ I
    · exact (h i hi).le
    · rw [hzero i hi x, mul_zero]

/-- On the genuine coordinate slice, the embedded sign cone Haar distribution is exactly the
finite pulling sum in the chosen coordinate basis. -/
theorem coordinateSignSet_distribution_eq_sum_cones {r n d : ℕ}
    {W : Submodule ℝ (EuclideanSpace ℝ (Fin r))} {sign : Fin r → ℝ}
    (ray : Fin n → W)
    (hℓ : ∀ i, 0 < (coordinatePullingSection sign).comp W.subtype (ray i))
    (hK : coordinateSignSet W sign = (PointedCone.hull ℝ (Set.range ray) : Set W))
    (b : Module.Basis (Fin d) ℝ W) (μ : Measure W) [IsAddHaarMeasure μ]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F] (e : W →L[ℝ] F) (he : Function.Injective e) :
    Distribution.ofFun ⊤ (fun _ : F => (1 : ℝ))
      (Measure.map e (μ.restrict (coordinateSignSet W sign))) ⊤ =
      ∑ S : pullingTopFaces ray d, pullingTopFaceWeight ray b μ S •
        simplicialConeDistribution 0 (e ∘ pullingFaceRayList ray S.val) := by
  rw [hK]
  exact pullingHaar_distribution_eq_sum_cones e he ray _ hℓ b μ

end Erdos269Proof


end

/- Inlined local module OrdinaryWallClockGraphHaar. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]




/-! Exact Haar and simplicial cone formulas on the physical clock crossing graph. -/
namespace Erdos269Proof

open Set MeasureTheory MeasureTheory.Measure
open scoped Distributions

section ClockGraphHaar

variable {r : ℕ} {E : Type*} [NormedAddCommGroup E] [wallNormed : NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]

variable (W : Submodule ℝ (EuclideanSpace ℝ (Fin r))) (u : EuclideanSpace ℝ (Fin r))
  (ref : Fin r) (split : clockReferenceSection W ref ≃L[ℝ] E × ℝ)
  (p q : Fin r) (hu : u ∈ W) (hs : ∀ i, 0 < u i)
  (htrans : clockGraphSlope W u ref split p ≠ clockGraphSlope W u ref split q)
  (μ : Measure E)

/-- Base Haar transported to the intrinsic rational slice by the inverse graph chart. -/
noncomputable def clockWallGraphHaar : Measure (coordinateZeroSubspace W {p, q}) :=
  wallGraphPullback (clockWallGraphBaseEquiv W u ref split p q hu hs htrans) μ

theorem clockWallGraphHaar_isAddHaarMeasure [IsAddHaarMeasure μ] :
    IsAddHaarMeasure (clockWallGraphHaar W u ref split p q hu hs htrans μ) :=
  wallGraphPullback_isAddHaarMeasure _ _

theorem clockWallGraphHaar_map_graph :
    Measure.map (clockWallGraphLift W u ref split p q hu hs)
        (clockWallGraphHaar W u ref split p q hu hs htrans μ) =
      Measure.map (transverseGraphMap (clockWallGraph W u ref split p q)) μ :=
  wallGraphPullback_map_graph _ _ _ _ (clockWallGraphLift_eq_graph W u ref split p q hu hs htrans)

theorem clockWallGraphHaar_map_graph_restrict (C : Set (coordinateZeroSubspace W {p, q})) :
    Measure.map (clockWallGraphLift W u ref split p q hu hs)
        ((clockWallGraphHaar W u ref split p q hu hs htrans μ).restrict C) =
      Measure.map (transverseGraphMap (clockWallGraph W u ref split p q))
        (μ.restrict (clockWallGraphBaseEquiv W u ref split p q hu hs htrans '' C)) :=
  wallGraphPullback_map_graph_restrict _ _ _ _
    (clockWallGraphLift_eq_graph W u ref split p q hu hs htrans) C

omit [MeasurableSpace E] [BorelSpace E] in
/-- The signed slice cell and the signed phase-difference cell are the same in base coordinates. -/
theorem clockWallGraphBase_image_signSet (sign : Fin r → ℝ) :
    clockWallGraphBaseEquiv W u ref split p q hu hs htrans ''
      coordinateSignSet (coordinateZeroSubspace W {p, q}) sign =
    {y | ∀ i, 0 ≤ sign i *
      (clockWallGraphValue W u ref split p q y i - clockWallGraphValue W u ref split p q y p)} := by
  let e := clockWallGraphBaseEquiv W u ref split p q hu hs htrans
  ext y
  rw [show clockWallGraphBaseEquiv W u ref split p q hu hs htrans = e from rfl,
    e.image_eq_preimage_symm]
  change ((e.symm y : coordinateZeroSubspace W {p, q}) : EuclideanSpace ℝ (Fin r))
      ∈ coordinateSignCone (coordinateZeroSubspace W {p, q}) sign ↔
    ∀ i, 0 ≤ sign i *
      (clockWallGraphValue W u ref split p q y i - clockWallGraphValue W u ref split p q y p)
  constructor
  · intro h i
    rw [clockWallGraph_value_sub_anchor W u ref split p q hu hs htrans y i, ← mul_div_assoc]
    exact div_nonneg (h.2 i) (hs i).le
  · intro h
    refine ⟨(e.symm y).property, fun i => ?_⟩
    have hi := h i
    rw [clockWallGraph_value_sub_anchor W u ref split p q hu hs htrans y i, ← mul_div_assoc] at hi
    simpa only [zero_mul] using (le_div_iff₀ (hs i)).mp hi
theorem clockWallGraphHaar_conversion {d : ℕ}
    (b : Module.Basis (Fin d) ℝ (coordinateZeroSubspace W {p, q})) :
    coneHaarConversion b (clockWallGraphHaar W u ref split p q hu hs htrans μ) =
      coneHaarConversion
        (b.map (clockWallGraphBaseEquiv W u ref split p q hu hs htrans).toLinearEquiv) μ :=
  coneHaarConversion_wallGraphPullback _ _ _

/-- Exact graph distribution on a signed phase-difference cell with the finite pulling weights. -/
theorem clockWallGraph_sign_distribution_eq_sum_cones [FiniteDimensional ℝ E]
    [IsAddHaarMeasure μ] {n d : ℕ} (sign : Fin r → ℝ)
    (ray : Fin n → coordinateZeroSubspace W {p, q})
    (hℓ : ∀ i, 0 < (coordinatePullingSection sign).comp
      (coordinateZeroSubspace W {p, q}).subtype (ray i))
    (hK : coordinateSignSet (coordinateZeroSubspace W {p, q}) sign =
      (PointedCone.hull ℝ (Set.range ray) : Set (coordinateZeroSubspace W {p, q})))
    (b : Module.Basis (Fin d) ℝ (coordinateZeroSubspace W {p, q})) :
    Distribution.ofFun ⊤ (fun _ : E × ℝ => (1 : ℝ))
      (Measure.map (transverseGraphMap (clockWallGraph W u ref split p q))
        (μ.restrict {y | ∀ i, 0 ≤ sign i *
          (clockWallGraphValue W u ref split p q y i - clockWallGraphValue W u ref split p q y p)})) ⊤ =
      ∑ S : pullingTopFaces ray d, pullingTopFaceWeight ray b
        (clockWallGraphHaar W u ref split p q hu hs htrans μ) S •
        simplicialConeDistribution 0
          (clockWallGraphLift W u ref split p q hu hs ∘ pullingFaceRayList ray S.val) := by
  let : IsAddHaarMeasure (clockWallGraphHaar W u ref split p q hu hs htrans μ) :=
    clockWallGraphHaar_isAddHaarMeasure W u ref split p q hu hs htrans μ
  rw [← clockWallGraphBase_image_signSet W u ref split p q hu hs htrans sign,
      ← clockWallGraphHaar_map_graph_restrict W u ref split p q hu hs htrans μ]
  exact coordinateSignSet_distribution_eq_sum_cones ray hℓ hK b _ _
    (clockWallGraphLift_injective W u ref split p q hu hs)

include htrans in
omit [MeasurableSpace E] [BorelSpace E] in
/-- Every top-face ray list remains independent after projection to the graph base. -/
theorem clockWallGraph_projected_rays_independent {n d : ℕ}
    (ray : Fin n → coordinateZeroSubspace W {p, q}) (S : pullingTopFaces ray d) :
    LinearIndependent ℝ (Prod.fst ∘
      (clockWallGraphLift W u ref split p q hu hs ∘ pullingFaceRayList ray S.val)) := by
  let e := clockWallGraphBaseEquiv W u ref split p q hu hs htrans
  have h : Prod.fst ∘
      (clockWallGraphLift W u ref split p q hu hs ∘ pullingFaceRayList ray S.val) =
      e ∘ pullingFaceRayList ray S.val := by
    funext i
    let x := pullingFaceRayList ray S.val i
    change (clockWallGraphLift W u ref split p q hu hs x).1 = e x
    have hx : clockWallGraphLift W u ref split p q hu hs x =
        (e x, clockWallGraph W u ref split p q (e x)) :=
      clockWallGraphLift_eq_graph W u ref split p q hu hs htrans x
    rw [hx]
  rw [h]
  exact (pullingFaceRayList_linearIndependent ray (pullingTopFace_mem ray S)).map'
    e.toLinearEquiv.toLinearMap (LinearMap.ker_eq_bot.mpr e.injective)

end ClockGraphHaar

end Erdos269Proof





end

/- Inlined local module OrdinaryWallUnitNormalSplit. -/
section




/-! A volume-preserving product split along the unit normal to a linear wall. -/
namespace Erdos269Proof

open MeasureTheory
open scoped InnerProductSpace

section UnitSplit

variable {P : Type*} [NormedAddCommGroup P] [InnerProductSpace ℝ P]
  [FiniteDimensional ℝ P]

noncomputable def transverseWallUnitNormal (L : P →L[ℝ] ℝ) : P :=
  ‖L‖⁻¹ • (InnerProductSpace.toDual ℝ P).symm L

theorem transverseWallUnitNormal_norm (L : P →L[ℝ] ℝ) (hL : L ≠ 0) :
    ‖transverseWallUnitNormal L‖ = 1 := by
  have hnorm : 0 < ‖L‖ := norm_pos_iff.mpr hL
  rw [transverseWallUnitNormal, norm_smul, LinearIsometryEquiv.norm_map,
    norm_inv, norm_norm, inv_mul_cancel₀ hnorm.ne']

theorem transverseWallUnitNormal_apply (L : P →L[ℝ] ℝ) (hL : L ≠ 0) :
    L (transverseWallUnitNormal L) = ‖L‖ := by
  have hnorm : 0 < ‖L‖ := norm_pos_iff.mpr hL
  let z := (InnerProductSpace.toDual ℝ P).symm L
  have hz : L z = ‖L‖ ^ 2 := by
    rw [← InnerProductSpace.toDual_symm_apply, real_inner_self_eq_norm_sq,
      LinearIsometryEquiv.norm_map]
  rw [transverseWallUnitNormal, map_smul, smul_eq_mul, hz, pow_two,
    ← mul_assoc, inv_mul_cancel₀ hnorm.ne', one_mul]

theorem transverseWallUnitNormal_inner (L : P →L[ℝ] ℝ) (y : L.ker) :
    ⟪(y : P), transverseWallUnitNormal L⟫_ℝ = 0 := by
  have hy : L (y : P) = 0 := L.mem_ker.mp y.property
  rw [real_inner_comm (transverseWallUnitNormal L) (y : P),
    transverseWallUnitNormal, real_inner_smul_left, InnerProductSpace.toDual_symm_apply,
    hy, mul_zero]

private noncomputable def wallNormalLinearSplit (L : P →L[ℝ] ℝ) (hL : L ≠ 0) :
    P ≃ₗ[ℝ] L.ker × ℝ := by
  let n := transverseWallUnitNormal L
  have hn : L n ≠ 0 := (transverseWallUnitNormal_apply L hL).trans_ne (norm_ne_zero_iff.mpr hL)
  let t : P →ₗ[ℝ] ℝ := (L n)⁻¹ • L.toLinearMap
  let f : P →ₗ[ℝ] P := LinearMap.id - t.smulRight n
  let F := (f.codRestrict L.ker (fun x => by
    change L (x - ((L n)⁻¹ * L x) • n) = 0
    rw [map_sub, map_smul, smul_eq_mul, mul_right_comm, inv_mul_cancel₀ hn, one_mul, sub_self])).prod t
  let G : L.ker × ℝ →ₗ[ℝ] P := L.ker.subtype.coprod ((LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight n)
  refine LinearEquiv.ofLinearMap F G ?_ ?_
  · apply LinearMap.ext
    intro y
    rcases y with ⟨y, s⟩
    have hy : L (y : P) = 0 := L.mem_ker.mp y.property
    have hs : (L n)⁻¹ * L ((y : P) + s • n) = s := by
      rw [map_add, hy, zero_add, map_smul, smul_eq_mul,
        mul_left_comm, inv_mul_cancel₀ hn, mul_one]
    apply Prod.ext
    · apply Subtype.ext
      change (y : P) + s • n - ((L n)⁻¹ * L ((y : P) + s • n)) • n = y
      rw [hs, add_sub_cancel_right]
    · exact hs
  · apply LinearMap.ext
    intro x
    change x - ((L n)⁻¹ * L x) • n + ((L n)⁻¹ * L x) • n = x
    exact sub_add_cancel _ _

/-- The inverse split inserts the kernel and its unit normal as mutually orthogonal factors. -/
noncomputable def wallNormalIsometry (L : P →L[ℝ] ℝ) (hL : L ≠ 0) :
    WithLp 2 (L.ker × ℝ) ≃ₗᵢ[ℝ] P where
  toLinearEquiv := (WithLp.linearEquiv 2 ℝ (L.ker × ℝ)).trans (wallNormalLinearSplit L hL).symm
  norm_map' x := by
    change ‖(x.fst : P) + x.snd • transverseWallUnitNormal L‖ = ‖x‖
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      norm_add_sq_real, real_inner_smul_right, transverseWallUnitNormal_inner, mul_zero,
      mul_zero, add_zero, norm_smul, transverseWallUnitNormal_norm L hL, mul_one,
      WithLp.prod_norm_sq_eq_of_L2]
    rfl

noncomputable def wallNormalSplit (L : P →L[ℝ] ℝ) (hL : L ≠ 0) :
    P ≃L[ℝ] L.ker × ℝ :=
  (wallNormalIsometry L hL).symm.toContinuousLinearEquiv.trans
    (WithLp.prodContinuousLinearEquiv 2 ℝ L.ker ℝ)

theorem wallNormalSplit_symm_apply (L : P →L[ℝ] ℝ) (hL : L ≠ 0) (y : L.ker × ℝ) :
    (wallNormalSplit L hL).symm y = (y.1 : P) + y.2 • transverseWallUnitNormal L := rfl

theorem wallNormalSplit_apply_wall (L : P →L[ℝ] ℝ) (hL : L ≠ 0) (y : L.ker) :
    wallNormalSplit L hL (y : P) = (y, 0) := by
  apply (wallNormalSplit L hL).symm.injective
  simp [wallNormalSplit_symm_apply]

theorem wallNormalSplit_slope (L : P →L[ℝ] ℝ) (hL : L ≠ 0) :
    transverseWallSlope (wallNormalSplit L hL) L = ‖L‖ := by
  simp [transverseWallSlope, wallNormalSplit_symm_apply, transverseWallUnitNormal_apply L hL]

theorem wallNormalSplit_graph (L : P →L[ℝ] ℝ) (hL : L ≠ 0) :
    transverseWallGraph (wallNormalSplit L hL) L = 0 := by
  have hOffset : transverseWallOffset (wallNormalSplit L hL) L = 0 := by
    ext y
    change L ((wallNormalSplit L hL).symm (y, 0)) = 0
    simp [wallNormalSplit_symm_apply]
  simp [transverseWallGraph, hOffset]

theorem wallNormalSplit_measurePreserving [MeasurableSpace P] [BorelSpace P]
    (L : P →L[ℝ] ℝ) (hL : L ≠ 0) : MeasurePreserving (wallNormalSplit L hL) :=
  (WithLp.volume_preserving_ofLp L.ker ℝ).comp
    (wallNormalIsometry L hL).symm.measurePreserving

end UnitSplit

end Erdos269Proof



end

/- Inlined local module OrdinaryWallClockTargetSplit. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]



/-! Normalize the target clock wall so that its graph is horizontal and its base Haar is intrinsic. -/
namespace Erdos269Proof

open MeasureTheory



section ClockTargetSplit



variable {r : ℕ} (W : Submodule ℝ (EuclideanSpace ℝ (Fin r))) (u : EuclideanSpace ℝ (Fin r))
  (ref p q : Fin r)

noncomputable abbrev clockWallTargetForm : clockReferenceSection W ref →L[ℝ] ℝ :=
  (clockWallCovector u p q).comp (clockReferenceSection W ref).subtypeL

/-- The first factor of the orthogonal split is the intrinsic reference wall. -/
noncomputable abbrev clockWallTargetBase : Type := clockReferenceWall W u ref p q

variable (hwall : (clockWallTargetForm W u ref p q) ≠ 0)

/-- The actual clock phase split uses the target wall as its first factor. -/
noncomputable def clockWallTargetSplit :
    clockReferenceSection W ref ≃L[ℝ] (Erdos269Proof.clockWallTargetBase W u ref p q) × ℝ :=
  wallNormalSplit (clockWallTargetForm W u ref p q) hwall

theorem clockWallTargetSplit_measurePreserving :
    MeasurePreserving (clockWallTargetSplit W u ref p q hwall)
      (volume : Measure (clockReferenceSection W ref)) ((@volume (Erdos269Proof.clockWallTargetBase W u ref p q) _).prod (volume : Measure ℝ)) :=
  wallNormalSplit_measurePreserving (clockWallTargetForm W u ref p q) hwall

theorem clockWallTargetSplit_normal_norm :
    ‖(clockWallTargetSplit W u ref p q hwall).symm (0, 1)‖ = 1 := by
  let L := clockWallTargetForm W u ref p q
  change ‖(wallNormalSplit L hwall).symm (0, 1)‖ = 1
  rw [wallNormalSplit_symm_apply, Submodule.coe_zero, one_smul, zero_add]
  exact transverseWallUnitNormal_norm L hwall

theorem clockWallTargetSplit_normal_value :
    (clockWallTargetForm W u ref p q) ((clockWallTargetSplit W u ref p q hwall).symm (0, 1)) = ‖(clockWallTargetForm W u ref p q)‖ :=
  wallNormalSplit_slope (clockWallTargetForm W u ref p q) hwall

/-- The target covector is the vertical coordinate times the positive dual norm. -/
theorem clockWallTargetForm_eq_vertical (x : clockReferenceSection W ref) :
    clockWallTargetForm W u ref p q x = ‖clockWallTargetForm W u ref p q‖ *
      (clockWallTargetSplit W u ref p q hwall x).2 := by
  let L := clockWallTargetForm W u ref p q
  let e := clockWallTargetSplit W u ref p q hwall
  let y := e x
  let z : L.ker × ℝ := ((show L.ker from y.1), y.2)
  have hy : L z.1 = 0 := L.mem_ker.mp z.1.property
  calc
    L x = L (e.symm y) := congrArg L (e.symm_apply_apply x).symm
    _ = ‖L‖ * y.2 := by
      change L ((wallNormalSplit L hwall).symm z) = ‖L‖ * z.2
      rw [wallNormalSplit_symm_apply, map_add, hy, zero_add, map_smul,
        smul_eq_mul, transverseWallUnitNormal_apply L hwall, mul_comm]

theorem clockWallTargetForm_zero_iff_vertical (x : clockReferenceSection W ref) :
    clockWallTargetForm W u ref p q x = 0 ↔ (clockWallTargetSplit W u ref p q hwall x).2 = 0 := by
  have hn := (norm_ne_zero_iff (a := clockWallTargetForm W u ref p q)).mpr hwall
  rw [clockWallTargetForm_eq_vertical W u ref p q hwall, mul_eq_zero, or_iff_right hn]

theorem clockWallTargetSplit_slope_sub :
    clockGraphSlope (E := Erdos269Proof.clockWallTargetBase W u ref p q) (wallNormed := clockReferenceWallNormedSpace W u ref p q) W u ref (clockWallTargetSplit W u ref p q hwall) p -
      clockGraphSlope (E := Erdos269Proof.clockWallTargetBase W u ref p q) (wallNormed := clockReferenceWallNormedSpace W u ref p q) W u ref (clockWallTargetSplit W u ref p q hwall) q = ‖(clockWallTargetForm W u ref p q)‖ := by
  change clockReferencePhaseForm W u ref p ((clockWallTargetSplit W u ref p q hwall).symm (0, 1)) -
    clockReferencePhaseForm W u ref q ((clockWallTargetSplit W u ref p q hwall).symm (0, 1)) = ‖(clockWallTargetForm W u ref p q)‖
  rw [← sub_apply, clockReferencePhaseForm_sub]
  exact wallNormalSplit_slope (clockWallTargetForm W u ref p q) hwall

theorem clockWallTargetSplit_transverse :
    clockGraphSlope (E := Erdos269Proof.clockWallTargetBase W u ref p q) (wallNormed := clockReferenceWallNormedSpace W u ref p q) W u ref (clockWallTargetSplit W u ref p q hwall) p ≠
      clockGraphSlope (E := Erdos269Proof.clockWallTargetBase W u ref p q) (wallNormed := clockReferenceWallNormedSpace W u ref p q) W u ref (clockWallTargetSplit W u ref p q hwall) q := by
  apply sub_ne_zero.mp
  rw [clockWallTargetSplit_slope_sub]
  exact (norm_ne_zero_iff (a := clockWallTargetForm W u ref p q)).mpr hwall

theorem clockWallTargetGraph_eq_zero :
    clockWallGraph (E := Erdos269Proof.clockWallTargetBase W u ref p q) (wallNormed := clockReferenceWallNormedSpace W u ref p q) W u ref (clockWallTargetSplit W u ref p q hwall) p q = 0 :=
  wallNormalSplit_graph (clockWallTargetForm W u ref p q) hwall

variable (hu : u ∈ W) (hs : ∀ i, 0 < u i)

/-- Identify the integral slice with the named target base. -/
noncomputable def clockWallTargetSliceEquiv : coordinateZeroSubspace W {p, q} ≃L[ℝ] (Erdos269Proof.clockWallTargetBase W u ref p q) :=
  clockWallSliceToReference W u ref p q hu (hs ref).ne' (hs p).ne' (hs q).ne'

theorem clockWallTargetBaseEquiv_eq :
    clockWallGraphBaseEquiv (E := Erdos269Proof.clockWallTargetBase W u ref p q) (wallNormed := clockReferenceWallNormedSpace W u ref p q) W u ref (clockWallTargetSplit W u ref p q hwall) p q hu hs
        (clockWallTargetSplit_transverse W u ref p q hwall) =
      clockWallTargetSliceEquiv W u ref p q hu hs := by
  apply ContinuousLinearEquiv.ext
  funext x
  change ((wallNormalSplit (clockWallTargetForm W u ref p q) hwall)
    (clockWallSliceToReference W u ref p q hu (hs ref).ne' (hs p).ne' (hs q).ne' x : (clockWallTargetForm W u ref p q).ker)).1 =
    clockWallSliceToReference W u ref p q hu (hs ref).ne' (hs p).ne' (hs q).ne' x
  rw [wallNormalSplit_apply_wall]

theorem clockWallTargetGraphLift_eq_slice (x : coordinateZeroSubspace W {p, q}) :
    clockWallGraphLift (E := Erdos269Proof.clockWallTargetBase W u ref p q) (wallNormed := clockReferenceWallNormedSpace W u ref p q) W u ref (clockWallTargetSplit W u ref p q hwall) p q hu hs x =
      (clockWallSliceToReference W u ref p q hu (hs ref).ne' (hs p).ne' (hs q).ne' x, 0) := by
  exact wallNormalSplit_apply_wall (clockWallTargetForm W u ref p q) hwall
    (clockWallSliceToReference W u ref p q hu (hs ref).ne' (hs p).ne' (hs q).ne' x)

/-- In the orthogonal target split the pulled-back Haar is the transport of intrinsic wall volume. -/
theorem clockWallTargetHaar_eq_map :
    let μ := (@volume (Erdos269Proof.clockWallTargetBase W u ref p q) _)
    clockWallGraphHaar (E := Erdos269Proof.clockWallTargetBase W u ref p q) (wallNormed := clockReferenceWallNormedSpace W u ref p q) W u ref (clockWallTargetSplit W u ref p q hwall) p q hu hs
        (clockWallTargetSplit_transverse W u ref p q hwall) μ =
      Measure.map (clockWallTargetSliceEquiv W u ref p q hu hs).symm
        μ := by
  intro μ
  change Measure.map
      (clockWallGraphBaseEquiv (E := Erdos269Proof.clockWallTargetBase W u ref p q) (wallNormed := clockReferenceWallNormedSpace W u ref p q) W u ref
        (clockWallTargetSplit W u ref p q hwall) p q hu hs
        (clockWallTargetSplit_transverse W u ref p q hwall)).symm μ = _
  rw [clockWallTargetBaseEquiv_eq] <;> exact rfl

theorem clockWallTargetHaar_conversion {d : ℕ}
    (b : Module.Basis (Fin d) ℝ (coordinateZeroSubspace W {p, q})) :
    coneHaarConversion b
      (clockWallGraphHaar (E := Erdos269Proof.clockWallTargetBase W u ref p q) (wallNormed := clockReferenceWallNormedSpace W u ref p q) W u ref (clockWallTargetSplit W u ref p q hwall) p q hu hs
        (clockWallTargetSplit_transverse W u ref p q hwall) (@volume (Erdos269Proof.clockWallTargetBase W u ref p q) _)) =
      @coneHaarConversion d (Erdos269Proof.clockWallTargetBase W u ref p q)
        (inferInstance : NormedAddCommGroup (Erdos269Proof.clockWallTargetBase W u ref p q)) (clockReferenceWallNormedSpace W u ref p q) _
        (b.map (clockWallTargetSliceEquiv W u ref p q hu hs).toLinearEquiv)
        (@volume (Erdos269Proof.clockWallTargetBase W u ref p q) _) := by
  have heq := clockWallGraphHaar_conversion (E := Erdos269Proof.clockWallTargetBase W u ref p q) (wallNormed := clockReferenceWallNormedSpace W u ref p q) (d := d) W u ref (clockWallTargetSplit W u ref p q hwall) p q hu hs (clockWallTargetSplit_transverse W u ref p q hwall) (@volume (Erdos269Proof.clockWallTargetBase W u ref p q) _) b
  rwa [clockWallTargetBaseEquiv_eq] at heq

end ClockTargetSplit

end Erdos269Proof





end

/- Inlined local module OrdinaryWallQuantitativeJump. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]


/-! The ordinary wall gives a quantitative unit jump. -/
namespace Erdos269Proof

open Matrix MeasureTheory
open scoped RealInnerProductSpace

theorem exists_transverse_integer_basis_vector {r d : ℕ}
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin r))) (u : EuclideanSpace ℝ (Fin r))
    (ref p q : Fin r) (b : Module.Basis (Fin d) ℝ W)
    (A : Matrix (Fin r) (Fin d) ℤ)
    (hb : ∀ j, (b j : EuclideanSpace ℝ (Fin r)) = integerEuclideanCast r (A.col j))
    (hℓ : (clockWallCovector u p q).comp (clockReferenceSection W ref).subtypeL ≠ 0) :
    ∃ j, A p j ≠ 0 ∨ A q j ≠ 0 := by
  by_contra! h
  have hzero : (clockWallCovector u p q).toLinearMap.comp W.subtype = 0 := by
    apply b.ext
    intro j
    change clockWallCovector u p q (b j) = 0
    rw [hb, clockWallCovector_apply]
    change (A p j : ℝ) / u p - (A q j : ℝ) / u q = 0
    simp [(h j).1, (h j).2]
  apply hℓ
  ext y
  have hy := ((mem_coordinateZeroSubspace W {ref} _).mp y.property).1
  exact LinearMap.congr_fun hzero ⟨y, hy⟩

/-- An ordinary wall has a uniformly nonzero jump in a unit direction in the reference phase. -/
theorem exists_clockReferenceWall_normal_jump {r d : ℕ}
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin r))) (u : EuclideanSpace ℝ (Fin r))
    (ref p q : Fin r) (huW : u ∈ W) (hpq : p ≠ q) {prime : Fin r → ℕ}
    (hp : Nat.Prime (prime p)) (hq : Nat.Prime (prime q))
    (b : Module.Basis (Fin d) ℝ W) (A : Matrix (Fin r) (Fin d) ℤ)
    (hbasis : ∀ j, (b j : EuclideanSpace ℝ (Fin r)) = integerEuclideanCast r (A.col j))
    {c κ R bHeight δ m : ℝ} (hsep : PrimeLogSeparation prime c κ) (hc : 0 < c)
    (hκ : 0 ≤ κ) (hR : 1 ≤ R) (hb : 0 ≤ bHeight) (hm : 0 < m)
    (hu : ∀ i, m ≤ u i) (hv : ∀ i, m ≤ spectralReciprocals prime i)
    (hnear : ∀ i, |u i - spectralReciprocals prime i| ≤ δ)
    (hbudget : 2 * R ^ bHeight * (δ / m ^ 2) ≤ c * (R ^ bHeight) ^ (-κ) / 2)
    (hheight : ∀ i j, |(A i j : ℝ)| ≤ R ^ bHeight)
    (hℓ : (clockWallCovector u p q).comp (clockReferenceSection W ref).subtypeL ≠ 0) :
    let ℓ := (clockWallCovector u p q).comp (clockReferenceSection W ref).subtypeL
    let g := min 1 (c / 2) * R ^ (-(bHeight * κ))
    let G := g / ((1 + ‖u‖ / |u ref|) * (Real.sqrt r * R ^ bHeight))
    0 < G ∧ ∃ e : clockReferenceSection W ref,
      ‖e‖ = 1 ∧ (∀ x, ℓ x = 0 → ⟪e, x⟫ = 0) ∧
      G ≤ ((prime p : ℝ) - 1) * ((prime q : ℝ) - 1) * |ℓ e| := by
  let ℓ := (clockWallCovector u p q).comp (clockReferenceSection W ref).subtypeL
  let g := min 1 (c / 2) * R ^ (-(bHeight * κ))
  obtain ⟨j, hj⟩ := exists_transverse_integer_basis_vector W u ref p q b A hbasis hℓ
  let z := A.col j
  have hpair : z p ≠ 0 ∨ z q ≠ 0 := hj
  obtain ⟨hg, _, hzero, hgap⟩ := clockWallCovector_reference_integer_quantitative
    u hsep hc hκ hR hb hm hu hv hnear hbudget hpq ref z (hheight p j) (hheight q j)
  have hlower := hgap (fun h => hpair.elim (fun hp => hp (hzero.mp h).1)
    (fun hq => hq (hzero.mp h).2))
  have hzW : integerEuclideanCast r z ∈ W := by rw [← hbasis j]; exact (b j).property
  have hz := clockWallReferenceProjection_mem_section W u _ ref huW (hm.trans_le (hu ref)).ne' hzW
  have hpow : 0 < R ^ bHeight := Real.rpow_pos_of_pos (by linarith) _
  have hr : 0 < (r : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt p.isLt
  have hG : 0 < g / ((1 + ‖u‖ / |u ref|) * (Real.sqrt r * R ^ bHeight)) :=
    div_pos hg (mul_pos (by positivity) (mul_pos (Real.sqrt_pos.2 hr) hpow))
  have hnorm := clockWallCovector_norm_lower_of_reference_integer u p q ref z
    (clockReferenceSection W ref) hz hpow.le (fun i => hheight i j) hg hlower
  exact ⟨hG, exists_wall_unit_normal_jump ℓ
    (by exact_mod_cast hp.two_le) (by exact_mod_cast hq.two_le) hG hnorm⟩

end Erdos269Proof

end

/- Inlined local module OrdinaryWallQuantitativeCanonicalJump. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]


/-! A quantitative jump bound for any norm-attaining choice of unit normal. -/
namespace Erdos269Proof

theorem wall_jump_lower_of_norm_attaining_normal {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (ℓ : E →L[ℝ] ℝ)
    {p q g : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q) (e : E) (he : |ℓ e| = ‖ℓ‖)
    (h : ∃ e' : E, ‖e'‖ = 1 ∧ g ≤ (p - 1) * (q - 1) * |ℓ e'|) :
    g ≤ (p - 1) * (q - 1) * |ℓ e| := by
  obtain ⟨e', he', hlower⟩ := h
  have hnorm : |ℓ e'| ≤ ‖ℓ‖ := by simpa only [Real.norm_eq_abs, he', mul_one] using ℓ.le_opNorm e'
  rw [he]
  exact hlower.trans (mul_le_mul_of_nonneg_left hnorm (mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hq)))

end Erdos269Proof

end

/- Inlined local module OrdinaryWallQuantitativeIntegerChart. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]




/-! A bounded integral basis gives a uniformly conditioned real coordinate map. -/
namespace Erdos269Proof

open Matrix

noncomputable def wallIntegerBasisCoordinateBound (r d : ℕ) (H : ℝ) : ℝ :=
  (Nat.factorial d : ℝ) * (1 + r * H ^ 2) ^ d

theorem wallIntegerBasisCoordinateBound_pos (r d : ℕ) (H : ℝ) :
    0 < wallIntegerBasisCoordinateBound r d H := by
  unfold wallIntegerBasisCoordinateBound
  exact mul_pos (by exact_mod_cast Nat.factorial_pos d) (pow_pos (by positivity) _)

theorem wall_integer_basis_mulVec {r d : ℕ}
    {W : Submodule ℝ (EuclideanSpace ℝ (Fin r))} (b : Module.Basis (Fin d) ℝ W)
    (A : Matrix (Fin r) (Fin d) ℤ)
    (hb : ∀ j, (b j : EuclideanSpace ℝ (Fin r)) = integerEuclideanCast r (A.col j))
    (x : W) :
    (A.map (Int.castRingHom ℝ)) *ᵥ b.equivFunL x = fun i => (x : EuclideanSpace ℝ (Fin r)) i := by
  funext i
  let f : W →ₗ[ℝ] ℝ := (PiLp.projₗ (𝕜 := ℝ) 2 (fun _ : Fin r => ℝ) i).comp W.subtype
  have hx := congrArg f (b.sum_repr x)
  rw [map_sum] at hx
  simp only [map_smul, smul_eq_mul] at hx
  have hf (j : Fin d) : f (b j) = (A i j : ℝ) := by
    change (b j : EuclideanSpace ℝ (Fin r)) i = _
    rw [hb]
    rfl
  simp only [hf] at hx
  change (∑ j, (A i j : ℝ) * b.equivFunL x j) = f x
  simpa only [Module.Basis.equivFunL_apply, Module.Basis.equivFun_apply, mul_comm] using hx

private theorem wall_integer_basis_coordinates_of_norm_le_one {r d : ℕ}
    {W : Submodule ℝ (EuclideanSpace ℝ (Fin r))} (b : Module.Basis (Fin d) ℝ W)
    (A : Matrix (Fin r) (Fin d) ℤ) (hAinj : Function.Injective A.mulVec)
    (hb : ∀ j, (b j : EuclideanSpace ℝ (Fin r)) = integerEuclideanCast r (A.col j))
    {H : ℝ} (hH : 1 ≤ H) (hA : ∀ i j, |(A i j : ℝ)| ≤ H) (x : W) (hx : ‖x‖ ≤ 1) :
    ‖b.equivFunL x‖ ≤ wallIntegerBasisCoordinateBound r d H := by
  let G := Aᵀ * A
  let AR := A.map (Int.castRingHom ℝ)
  let xR : Fin r → ℝ := fun i => (x : EuclideanSpace ℝ (Fin r)) i
  have hsolve : (G.map (Int.castRingHom ℝ)) *ᵥ b.equivFunL x = ARᵀ *ᵥ xR := by
    change (Aᵀ * A).map (Int.castRingHom ℝ) *ᵥ b.equivFunL x = _
    rw [Matrix.map_mul]
    change (ARᵀ * AR) *ᵥ b.equivFunL x = _
    rw [← Matrix.mulVec_mulVec, wall_integer_basis_mulVec b A hb]
  have hG (i j : Fin d) : |(G i j : ℝ)| ≤ 1 + r * H ^ 2 := by
    have hh := integer_gram_entry_bound Aᵀ (fun i j => hA j i) i j
    simp only [Matrix.transpose_transpose, Fintype.card_fin] at hh
    exact hh.trans (by linarith)
  have hprod (i : Fin d) : |(ARᵀ *ᵥ xR) i| ≤ 1 + r * H ^ 2 := by
    have hp (j : Fin r) : |xR j| ≤ 1 := by
      have hh := PiLp.norm_apply_le (x : EuclideanSpace ℝ (Fin r)) j
      rw [Real.norm_eq_abs] at hh
      exact hh.trans hx
    change |∑ j, (A j i : ℝ) * xR j| ≤ _
    have hh := spectral_abs_sum_mul_bound (fun j => (A j i : ℝ)) xR
      (by linarith : (0 : ℝ) ≤ H) (fun j => hA j i) hp
    refine hh.trans ?_
    have hHsq : H ≤ H ^ 2 := by
      simpa only [one_mul, pow_two] using mul_le_mul_of_nonneg_right hH (zero_le_one.trans hH)
    simpa only [mul_one] using
      (mul_le_mul_of_nonneg_left hHsq (Nat.cast_nonneg r)).trans (by linarith : r * H ^ 2 ≤ _)
  have hdet := integer_matrix_det_abs_lower G (integer_injection_gram_det_ne_zero A hAinj)
  apply (pi_norm_le_iff_of_nonneg (wallIntegerBasisCoordinateBound_pos r d H).le).mpr
  intro i
  rw [Real.norm_eq_abs]
  simpa only [wallIntegerBasisCoordinateBound, Fintype.card_fin, div_one] using
    source_cramer_coordinate_bound (G.map (Int.castRingHom ℝ)) _ _ hsolve
      (by norm_num : (0 : ℝ) < 1) hdet hG hprod i

/-- The Gram determinant is a nonzero integer, so normalized real vectors have bounded coordinates. -/
theorem wall_integer_basis_coordinate_norm_le {r d : ℕ}
    {W : Submodule ℝ (EuclideanSpace ℝ (Fin r))} (b : Module.Basis (Fin d) ℝ W)
    (A : Matrix (Fin r) (Fin d) ℤ) (hAinj : Function.Injective A.mulVec)
    (hb : ∀ j, (b j : EuclideanSpace ℝ (Fin r)) = integerEuclideanCast r (A.col j))
    {H : ℝ} (hH : 1 ≤ H) (hA : ∀ i j, |(A i j : ℝ)| ≤ H) :
    ‖b.equivFunL.toContinuousLinearMap‖ ≤ wallIntegerBasisCoordinateBound r d H := by
  refine ContinuousLinearMap.opNorm_le_bound _ (wallIntegerBasisCoordinateBound_pos r d H).le ?_
  intro x
  by_cases hx : x = 0
  · simp [hx]
  have hnorm : 0 < ‖x‖ := norm_pos_iff.mpr hx
  let y := ‖x‖⁻¹ • x
  have hy : ‖y‖ = 1 := by
    rw [show ‖y‖ = ‖‖x‖⁻¹ • x‖ from rfl, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hnorm), inv_mul_cancel₀ hnorm.ne']
  have h := wall_integer_basis_coordinates_of_norm_le_one b A hAinj hb hH hA y hy.le
  have hxy : ‖x‖ • y = x := by rw [show y = ‖x‖⁻¹ • x from rfl, smul_smul,
    mul_inv_cancel₀ hnorm.ne', one_smul]
  change ‖b.equivFunL x‖ ≤ _
  conv_lhs => rw [← hxy]
  rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hnorm, mul_comm]
  exact mul_le_mul_of_nonneg_right h hnorm.le

end Erdos269Proof

end

/- Inlined local module OrdinaryWallQuantitativeVolume. -/
section




/-! Lower volume conversion for a well-conditioned real wall chart. -/
namespace Erdos269Proof

open MeasureTheory
open scoped ENNReal

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The reciprocal chart norm bounds the reciprocal determinant of its volume conversion. -/
theorem coneHaarConversion_volume_lower (b : Module.Basis (Fin d) ℝ E)
    {M : ℝ} (hM : 0 < M) (hchart : ‖b.equivFunL.toContinuousLinearMap‖ ≤ M) :
    ((Nat.factorial d : ℝ) * M ^ d)⁻¹ ≤ coneHaarConversion b (volume : Measure E) := by
  have hd : Module.finrank ℝ E = d := by simpa using Module.finrank_eq_card_basis b
  let o := (stdOrthonormalBasis ℝ E).reindex (finCongr hd)
  have hvol : coneHaarConversion b (volume : Measure E) = |o.toBasis.det b| := by
    rw [← o.addHaar_eq_volume, coneHaarConversion, Module.Basis.coe_parallelepiped,
      Measure.addHaar_parallelepiped, ENNReal.toReal_ofReal (abs_nonneg _)]
  have hb (i j : Fin d) : |b.toMatrix o.toBasis i j| ≤ M := by
    rw [Module.Basis.toMatrix_apply]
    change |b.equivFunL (o j) i| ≤ M
    have hnorm : ‖o j‖ = 1 := o.orthonormal.norm_eq_one j
    have hi := norm_le_pi_norm (b.equivFunL (o j)) i
    rw [Real.norm_eq_abs] at hi
    calc
      _ ≤ ‖b.equivFunL (o j)‖ := hi
      _ ≤ ‖b.equivFunL.toContinuousLinearMap‖ * ‖o j‖ :=
        b.equivFunL.toContinuousLinearMap.le_opNorm (o j)
      _ ≤ _ := by simpa only [hnorm, mul_one] using hchart
  have hdet : |b.det o.toBasis| ≤ (Nat.factorial d : ℝ) * M ^ d := by
    rw [Module.Basis.det_apply]
    simpa only [AbsoluteValue.abs_apply, Fintype.card_fin, nsmul_eq_mul] using
      Matrix.det_le (abv := AbsoluteValue.abs) hb
  have hone : |b.det o.toBasis| * |o.toBasis.det b| = 1 := by
    rw [← abs_mul, b.det_mul_det, b.det_self, abs_one]
  have hC : 0 < (Nat.factorial d : ℝ) * M ^ d :=
    mul_pos (by exact_mod_cast Nat.factorial_pos d) (pow_pos hM _)
  rw [hvol, inv_eq_one_div]
  apply (div_le_iff₀ hC).mpr
  rw [mul_comm]
  exact hone.ge.trans (mul_le_mul_of_nonneg_right hdet (abs_nonneg _))

/-- A positive lower bound for the jump and the chart norm bound yield the common scale. -/
theorem coneHaarConversion_mul_jump_lower (b : Module.Basis (Fin d) ℝ E)
    {M g jump : ℝ} (hM : 0 < M) (hchart : ‖b.equivFunL.toContinuousLinearMap‖ ≤ M)
    (hg : 0 < g) (hjump : g ≤ |jump|) :
    0 < ((Nat.factorial d : ℝ) * M ^ d)⁻¹ * g ∧
      ((Nat.factorial d : ℝ) * M ^ d)⁻¹ * g ≤
        |coneHaarConversion b (volume : Measure E) * jump| := by
  have hC : 0 < ((Nat.factorial d : ℝ) * M ^ d)⁻¹ :=
    inv_pos.mpr (mul_pos (by exact_mod_cast Nat.factorial_pos d) (pow_pos hM _))
  have hV := coneHaarConversion_volume_lower b hM hchart
  rw [abs_mul, abs_of_pos (hC.trans_le hV)]
  exact ⟨mul_pos hC hg, mul_le_mul hV hjump hg.le (hC.trans_le hV).le⟩

end Erdos269Proof

end

/- Inlined local module WallSymbolInterpolation. -/
section




/-! Exact integer-grid interpolation and the lower bound from a common denominator. -/

namespace Erdos269Proof

open scoped BigOperators

theorem exists_mvPolynomial_nonzero_integer_grid_eval {ι : Type*} [Finite ι]
    {K : Type*} [CommRing K] [IsDomain K] [CharZero K]
    {P : MvPolynomial ι K} (hP : P ≠ 0) {n : ℕ} (hdeg : P.totalDegree ≤ n) :
    ∃ x : ι → ℕ, (∀ i, x i ≤ n) ∧ MvPolynomial.eval (fun i => (x i : K)) P ≠ 0 := by
  classical
  let S := (Finset.range (n + 1)).image (fun i : ℕ => (i : K))
  have hcard : S.card = n + 1 := by
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
  by_contra! h
  apply hP
  apply MvPolynomial.eq_zero_of_eval_zero_at_prod_finset P (fun _ => S)
  · intro i
    rw [hcard]
    exact Nat.lt_succ_of_le ((P.degreeOf_le_totalDegree i).trans hdeg)
  · intro y hy
    have he (i : ι) : ∃ x : ℕ, x ≤ n ∧ (x : K) = y i := by
      obtain ⟨x, hx, hxy⟩ := Finset.mem_image.mp (hy i)
      exact ⟨x, Nat.le_of_lt_succ (Finset.mem_range.mp hx), hxy⟩
    choose x hx hxy using he
    rw [← funext hxy]
    exact h x hx

theorem abs_ratCast_ge_inv_of_cleared {q : ℚ} (hq : q ≠ 0)
    {D : ℕ} (hD : 0 < D) {U : ℝ} (hU : (D : ℝ) ≤ U)
    (hintegral : ∃ z : ℤ, (D : ℚ) * q = z) :
    1 / U ≤ |(q : ℝ)| := by
  obtain ⟨z, hz⟩ := hintegral
  have hDq : (D : ℚ) ≠ 0 := by exact_mod_cast hD.ne'
  have hz₀ : z ≠ 0 := by
    intro h
    rw [h, Int.cast_zero] at hz
    exact (mul_ne_zero hDq hq) hz
  have hzr : (D : ℝ) * (q : ℝ) = (z : ℝ) := by exact_mod_cast hz
  have hD₀ : (0 : ℝ) < D := by exact_mod_cast hD
  have hone : (1 : ℝ) ≤ |(z : ℝ)| := by
    have h : (1 : ℤ) ≤ |z| := by
      rcases lt_or_gt_of_ne hz₀ with hneg | hpos
      · rw [abs_of_neg hneg]
        omega
      · rw [abs_of_pos hpos]
        omega
    exact_mod_cast h
  rw [← hzr, abs_mul, abs_of_pos hD₀] at hone
  apply (div_le_iff₀ (hD₀.trans_le hU)).mpr
  exact hone.trans (by
    rw [mul_comm |(q : ℝ)|]
    exact mul_le_mul_of_nonneg_right hU (abs_nonneg _))

theorem rational_symbol_coefficient_lower_bound {ι : Type*} {P : MvPolynomial ι ℚ}
    {D : ℕ} (hD : 0 < D) {U : ℝ} (hU : (D : ℝ) ≤ U)
    {Z : MvPolynomial ι ℤ}
    (hclear : MvPolynomial.C (D : ℚ) * P = MvPolynomial.map (Int.castRingHom ℚ) Z)
    {α : ι →₀ ℕ} (hα : P.coeff α ≠ 0) :
    1 / U ≤ |(P.coeff α : ℝ)| := by
  apply abs_ratCast_ge_inv_of_cleared hα hD hU
  refine ⟨Z.coeff α, ?_⟩
  simpa only [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map, Int.coe_castRingHom] using
    congrArg (fun a : MvPolynomial ι ℚ => a.coeff α) hclear

theorem exists_rational_symbol_grid_lower_bound {ι : Type*} [Finite ι] {P : MvPolynomial ι ℚ}
    (hP : P ≠ 0) {n D : ℕ} (hdegree : P.totalDegree ≤ n)
    (hD : 0 < D) {U : ℝ} (hU : (D : ℝ) ≤ U)
    {Z : MvPolynomial ι ℤ}
    (hclear : MvPolynomial.C (D : ℚ) * P = MvPolynomial.map (Int.castRingHom ℚ) Z) :
    ∃ x : ι → ℕ, (∀ i, x i ≤ n) ∧
      1 / U ≤ |(MvPolynomial.eval (fun i => (x i : ℚ)) P : ℝ)| := by
  obtain ⟨x, hx, he⟩ := exists_mvPolynomial_nonzero_integer_grid_eval hP hdegree
  refine ⟨x, hx, abs_ratCast_ge_inv_of_cleared he hD hU ⟨MvPolynomial.eval (fun i => (x i : ℤ)) Z, ?_⟩⟩
  have h := congrArg (MvPolynomial.eval (fun i => (x i : ℚ))) hclear
  rw [map_mul, MvPolynomial.eval_C, MvPolynomial.eval_map] at h
  change _ = (Int.castRingHom ℚ) (MvPolynomial.eval (fun i => (x i : ℤ)) Z)
  rw [MvPolynomial.map_eval, MvPolynomial.eval_map]
  simpa only [Function.comp_def, Int.coe_castRingHom, Int.cast_natCast] using h

section Univariate

open Polynomial

noncomputable def wallInterpolationCost (n : ℕ) : ℝ :=
  1 + ∑ m ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (n + 1),
    |(Lagrange.basis (Finset.range (n + 1)) (fun t : ℕ => (t : ℝ)) i).coeff m|

theorem wallInterpolationCost_pos (n : ℕ) : 0 < wallInterpolationCost n := by
  unfold wallInterpolationCost
  exact add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _))

theorem exists_integer_node_eval_of_coefficient {Q : ℝ[X]} {n m : ℕ}
    (hdegree : Q.natDegree ≤ n) (hm : m ≤ n) :
    ∃ t : ℕ, t ≤ n ∧ |Q.coeff m| / wallInterpolationCost n ≤ |Q.eval (t : ℝ)| := by
  let s := Finset.range (n + 1)
  let v : ℕ → ℝ := fun t => (t : ℝ)
  have hs : s.Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos n)⟩
  obtain ⟨t, ht, htmax⟩ := Finset.exists_max_image s (fun t => |Q.eval (v t)|) hs
  have hdeg : Q.degree < (s.card : WithBot ℕ) := by
    rw [show s.card = n + 1 by simp [s]]
    by_cases hQ : Q = 0
    · simp [hQ]
    · exact (natDegree_lt_iff_degree_lt hQ).mp (Nat.lt_succ_of_le hdegree)
  have hQ : Q = Lagrange.interpolate s v (fun i => Q.eval (v i)) :=
    Lagrange.eq_interpolate (Nat.cast_injective : Function.Injective v).injOn hdeg
  have hc : Q.coeff m = ∑ i ∈ s, Q.eval (v i) * (Lagrange.basis s v i).coeff m := by
    simpa only [Lagrange.interpolate_apply, finsetSum_coeff, coeff_C_mul] using
      congrArg (fun p : ℝ[X] => p.coeff m) hQ
  have hsum : (∑ i ∈ s, |(Lagrange.basis s v i).coeff m|) ≤ wallInterpolationCost n := by
    unfold wallInterpolationCost
    apply (Finset.single_le_sum (f := fun m => ∑ i ∈ s, |(Lagrange.basis s v i).coeff m|)
      (fun _ _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _))
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))).trans
    exact le_add_of_nonneg_left zero_le_one
  refine ⟨t, Nat.le_of_lt_succ (Finset.mem_range.mp ht), (div_le_iff₀ (wallInterpolationCost_pos n)).mpr ?_⟩
  rw [hc]
  calc
    _ ≤ ∑ i ∈ s, |Q.eval (v i) * (Lagrange.basis s v i).coeff m| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ s, |Q.eval (v t)| * |(Lagrange.basis s v i).coeff m| := by
      apply Finset.sum_le_sum
      intro i hi
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (htmax i hi) (abs_nonneg _)
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hsum (abs_nonneg _)

end Univariate

end Erdos269Proof

end

/- Inlined local module WallSymbolRationalRoster. -/
section



/-! Common denominators for the rational coordinate symbol of a finite cone roster. -/

namespace Erdos269Proof

open scoped BigOperators

noncomputable def wallSymbolLinearForm {σ R : Type*} [Fintype σ] [CommSemiring R]
    (x : σ → R) : MvPolynomial σ R :=
  ∑ i, MvPolynomial.C (x i) * MvPolynomial.X i

noncomputable def wallRosterSymbol {σ R ι J : Type*} [Fintype σ] [CommSemiring R]
    [DecidableEq ι] (rays : Finset ι) (coordinate : ι → σ → R)
    (cones : Finset J) (coneRays : J → Finset ι) (weight : J → R) : MvPolynomial σ R :=
  ∑ c ∈ cones, MvPolynomial.C (weight c) * ∏ i ∈ rays \ coneRays c, wallSymbolLinearForm (coordinate i)

theorem wallSymbolLinearForm_totalDegree_le {σ R : Type*} [Fintype σ] [CommSemiring R]
    [Nontrivial R] (x : σ → R) : (wallSymbolLinearForm x).totalDegree ≤ 1 := by
  apply MvPolynomial.totalDegree_finsetSum_le
  intro i _
  exact (MvPolynomial.totalDegree_mul _ _).trans_eq (by simp)

theorem wallRosterSymbol_totalDegree_le {σ R ι J : Type*} [Fintype σ] [CommSemiring R]
    [Nontrivial R] [DecidableEq ι] (rays : Finset ι) (coordinate : ι → σ → R)
    (cones : Finset J) (coneRays : J → Finset ι) (weight : J → R)
    {k : ℕ} (hsize : ∀ c ∈ cones, (rays \ coneRays c).card ≤ k) :
    (wallRosterSymbol rays coordinate cones coneRays weight).totalDegree ≤ k := by
  unfold wallRosterSymbol
  apply MvPolynomial.totalDegree_finsetSum_le
  intro c hc
  apply (MvPolynomial.totalDegree_mul _ _).trans
  rw [MvPolynomial.totalDegree_C, zero_add]
  apply (MvPolynomial.totalDegree_finsetProd _ _).trans
  exact (Finset.sum_le_card_nsmul _ _ 1 (fun i _ => wallSymbolLinearForm_totalDegree_le (coordinate i))).trans
    (by simpa only [smul_eq_mul, mul_one] using hsize c hc)

theorem wallSymbolLinearForm_map {σ R S : Type*} [Fintype σ] [CommSemiring R] [CommSemiring S]
    (f : R →+* S) (x : σ → R) :
    MvPolynomial.map f (wallSymbolLinearForm x) = wallSymbolLinearForm (f ∘ x) := by
  simp [wallSymbolLinearForm]

theorem wallRosterSymbol_map {σ R S ι J : Type*} [Fintype σ] [CommSemiring R] [CommSemiring S]
    [DecidableEq ι] (f : R →+* S) (rays : Finset ι) (coordinate : ι → σ → R)
    (cones : Finset J) (coneRays : J → Finset ι) (weight : J → R) :
    MvPolynomial.map f (wallRosterSymbol rays coordinate cones coneRays weight) =
      wallRosterSymbol rays (fun i => f ∘ coordinate i) cones coneRays (f ∘ weight) := by
  simp [wallRosterSymbol, wallSymbolLinearForm_map, Function.comp_def]

theorem wallSymbolLinearForm_scale {σ R : Type*} [Fintype σ] [CommSemiring R]
    (D : R) (x : σ → R) :
    MvPolynomial.C D * wallSymbolLinearForm x = wallSymbolLinearForm (fun i => D * x i) := by
  unfold wallSymbolLinearForm
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← mul_assoc, ← map_mul]

theorem wallRosterSymbol_clear {σ ι J : Type*} [Fintype σ] [DecidableEq ι]
    (rays : Finset ι) (coordinate : ι → σ → ℚ)
    (cones : Finset J) (coneRays : J → Finset ι) (weight : J → ℚ)
    (z : ι → σ → ℤ) (w : J → ℤ) (D W k : ℕ)
    (hsize : ∀ c ∈ cones, (rays \ coneRays c).card = k)
    (hz : ∀ i ∈ rays, ∀ j, (D : ℚ) * coordinate i j = (z i j : ℚ))
    (hw : ∀ c ∈ cones, (W : ℚ) * weight c = (w c : ℚ)) :
    MvPolynomial.C ((W * D ^ k : ℕ) : ℚ) * wallRosterSymbol rays coordinate cones coneRays weight =
      MvPolynomial.map (Int.castRingHom ℚ) (wallRosterSymbol rays z cones coneRays w) := by
  rw [wallRosterSymbol_map]
  unfold wallRosterSymbol
  rw [Finset.mul_sum, Nat.cast_mul, Nat.cast_pow, map_mul, map_pow]
  apply Finset.sum_congr rfl
  intro c hc
  have hprod :
      ∏ i ∈ rays \ coneRays c, wallSymbolLinearForm ((Int.castRingHom ℚ) ∘ z i) =
      (MvPolynomial.C (D : ℚ)) ^ k * (∏ i ∈ rays \ coneRays c, wallSymbolLinearForm (coordinate i)) := by
    rw [← hsize c hc, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i hi
    rw [wallSymbolLinearForm_scale]
    congr 1
    funext j
    exact (hz i (Finset.mem_sdiff.mp hi).1 j).symm
  rw [hprod]
  have hweight : (MvPolynomial.C (((Int.castRingHom ℚ) ∘ w) c) : MvPolynomial σ ℚ) =
      MvPolynomial.C (W : ℚ) * MvPolynomial.C (weight c) := by
    rw [← map_mul, hw c hc]
    rfl
  rw [hweight]
  ac_rfl

theorem exists_wallRosterSymbol_integer_clear {σ ι J : Type*} [Fintype σ]
    [DecidableEq ι] (rays : Finset ι) (coordinate : ι → σ → ℚ)
    (cones : Finset J) (coneRays : J → Finset ι) (weight : J → ℚ)
    {k : ℕ} (hsize : ∀ c ∈ cones, (rays \ coneRays c).card = k)
    {H : ℝ} (hH : 1 ≤ H)
    (hcoordDen : ∀ i ∈ rays, ∀ j, ((coordinate i j).den : ℝ) ≤ H)
    (hcoord : ∀ i ∈ rays, ∀ j, |(coordinate i j : ℝ)| ≤ H)
    (hweightDen : ∀ c ∈ cones, ((weight c).den : ℝ) ≤ H)
    (hweight : ∀ c ∈ cones, |(weight c : ℝ)| ≤ H) :
    ∃ D : ℕ, 0 < D ∧ (D : ℝ) ≤ H ^ (cones.card + rays.card * Fintype.card σ * k) ∧
      ∃ Z : MvPolynomial σ ℤ,
        MvPolynomial.C (D : ℚ) * wallRosterSymbol rays coordinate cones coneRays weight =
          MvPolynomial.map (Int.castRingHom ℚ) Z := by
  classical
  obtain ⟨Da, hDa, hDaH, za, hza, _⟩ :=
    rational_family_integer_multiple (fun t : rays × σ => coordinate t.1 t.2)
      (zero_le_one.trans hH) (fun t => hcoordDen t.1 t.1.property t.2)
      (fun t => hcoord t.1 t.1.property t.2)
  obtain ⟨Dw, hDw, hDwH, zw, hzw, _⟩ :=
    rational_family_integer_multiple (fun t : cones => weight t)
      (zero_le_one.trans hH) (fun t => hweightDen t t.property)
      (fun t => hweight t t.property)
  let za' (i : ι) (j : σ) : ℤ := if hi : i ∈ rays then za (⟨i, hi⟩, j) else 0
  let zw' (c : J) : ℤ := if hc : c ∈ cones then zw ⟨c, hc⟩ else 0
  have ha (i : ι) (hi : i ∈ rays) (j : σ) : (Da : ℚ) * coordinate i j = (za' i j : ℚ) := by
    simp only [za', dite_eq_left hi]
    exact_mod_cast (hza (⟨i, hi⟩, j)).symm
  have hh (c : J) (hc : c ∈ cones) : (Dw : ℚ) * weight c = (zw' c : ℚ) := by
    simp only [zw', dite_eq_left hc]
    exact_mod_cast (hzw ⟨c, hc⟩).symm
  refine ⟨Dw * Da ^ k, Nat.mul_pos hDw (pow_pos hDa _), ?_,
    wallRosterSymbol rays za' cones coneRays zw', wallRosterSymbol_clear
      rays coordinate cones coneRays weight za' zw' Da Dw k hsize ha hh⟩
  rw [Nat.cast_mul, Nat.cast_pow, pow_add, pow_mul]
  simp only [Fintype.card_prod, Fintype.card_coe] at hDaH hDwH
  exact mul_le_mul hDwH (pow_le_pow_left₀ (Nat.cast_nonneg _) hDaH k) (by positivity) (by positivity)

theorem exists_wallRosterSymbol_grid_lower_bound
    {σ ι J : Type*} [Fintype σ] [DecidableEq ι]
    (rays : Finset ι) (coordinate : ι → σ → ℚ)
    (cones : Finset J) (coneRays : J → Finset ι) (weight : J → ℚ)
    {k : ℕ} (hsize : ∀ c ∈ cones, (rays \ coneRays c).card = k)
    (hne : wallRosterSymbol rays coordinate cones coneRays weight ≠ 0)
    {H : ℝ} (hH : 1 ≤ H)
    (hcoordDen : ∀ i ∈ rays, ∀ j, ((coordinate i j).den : ℝ) ≤ H)
    (hcoord : ∀ i ∈ rays, ∀ j, |(coordinate i j : ℝ)| ≤ H)
    (hweightDen : ∀ c ∈ cones, ((weight c).den : ℝ) ≤ H)
    (hweight : ∀ c ∈ cones, |(weight c : ℝ)| ≤ H) :
    ∃ x : σ → ℕ, (∀ i, x i ≤ k) ∧
      1 / H ^ (cones.card + rays.card * Fintype.card σ * k) ≤
        |(MvPolynomial.eval (fun i => (x i : ℚ)) (wallRosterSymbol rays coordinate cones coneRays weight) : ℝ)| := by
  obtain ⟨D, hD, hDH, Z, hz⟩ := exists_wallRosterSymbol_integer_clear
    rays coordinate cones coneRays weight hsize hH hcoordDen hcoord hweightDen hweight
  exact exists_rational_symbol_grid_lower_bound hne
    (wallRosterSymbol_totalDegree_le rays coordinate cones coneRays weight (fun c hc => (hsize c hc).le))
    hD hDH hz

end Erdos269Proof

end

/- Inlined local module WallSymbolAmbient. -/
section


/-! Bounding an ambient polynomial coefficient from a bounded-direction evaluation. -/

namespace Erdos269Proof

open scoped BigOperators

theorem wallSymbolLinearForm_eval {σ R : Type*} [Fintype σ] [CommSemiring R]
    (z x : σ → R) : MvPolynomial.eval x (wallSymbolLinearForm z) = ∑ i, z i * x i := by
  simp [wallSymbolLinearForm]

theorem wallRosterSymbol_eval {σ R ι J : Type*} [Fintype σ] [CommSemiring R]
    [DecidableEq ι] (rays : Finset ι) (coordinate : ι → σ → R)
    (cones : Finset J) (coneRays : J → Finset ι) (weight : J → R) (x : σ → R) :
    MvPolynomial.eval x (wallRosterSymbol rays coordinate cones coneRays weight) =
      ∑ c ∈ cones, weight c * ∏ i ∈ rays \ coneRays c, (∑ j, coordinate i j * x j) := by
  simp [wallRosterSymbol, wallSymbolLinearForm_eval]

private theorem wallSymbol_support_card_le {σ : Type*} [Fintype σ]
    (P : MvPolynomial σ ℝ) {k : ℕ} (hdegree : P.totalDegree ≤ k) :
    P.support.card ≤ (k + 1) ^ Fintype.card σ := by
  classical
  let s : Finset (σ → ℕ) := Fintype.piFinset (fun _ : σ => Finset.range (k + 1))
  have hs : s.card = (k + 1) ^ Fintype.card σ := by simp [s]
  rw [← hs]
  refine Finset.card_le_card_of_injOn (fun v : σ →₀ ℕ => (v : σ → ℕ)) ?_
    (fun _ _ _ _ h => Finsupp.ext (congrFun h))
  intro α hα
  refine Fintype.mem_piFinset.mpr (fun i => Finset.mem_range.mpr (Nat.lt_succ_of_le ?_))
  by_cases hi : α i = 0
  · simp [hi]
  · exact (Finset.single_le_sum (f := fun j => α j) (fun j _ => Nat.zero_le (α j))
      (Finsupp.mem_support_iff.mpr hi)).trans ((MvPolynomial.le_totalDegree hα).trans hdegree)

theorem wallSymbol_abs_eval_le {σ : Type*} [Fintype σ]
    (P : MvPolynomial σ ℝ) {k : ℕ} (hdegree : P.totalDegree ≤ k)
    {M T : ℝ} (hM : 0 ≤ M) (hT : 1 ≤ T)
    (hcoeff : ∀ α ∈ P.support, |P.coeff α| ≤ M)
    (x : σ → ℝ) (hx : ∀ i, |x i| ≤ T) :
    |MvPolynomial.eval x P| ≤ ((k + 1 : ℝ) ^ Fintype.card σ) * T ^ k * M := by
  have hT₀ := zero_le_one.trans hT
  have heval : MvPolynomial.eval x P = ∑ α ∈ P.support,
      (P.coeff α) * ∏ i ∈ α.support, x i ^ α i := by
    have he := congrArg (MvPolynomial.eval x) P.as_sum
    simpa only [map_sum, MvPolynomial.eval_monomial, Finsupp.prod] using he
  rw [heval]
  calc
    _ ≤ ∑ α ∈ P.support, |P.coeff α * ∏ i ∈ α.support, x i ^ α i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _α ∈ P.support, M * T ^ k := by
      apply Finset.sum_le_sum
      intro α hα
      simp only [abs_mul, Finset.abs_prod, abs_pow]
      apply mul_le_mul (hcoeff α hα) _ (by positivity) hM
      calc
        _ ≤ ∏ i ∈ α.support, T ^ α i := by
          apply Finset.prod_le_prod₀
          · exact fun i _ => pow_nonneg (abs_nonneg _) _
          · exact fun i _ => pow_le_pow_left₀ (abs_nonneg _) (hx i) _
        _ = T ^ (α.sum (fun _ m => m)) := by rw [Finsupp.sum, Finset.prod_pow_eq_pow_sum]
        _ ≤ T ^ k := pow_le_pow_right₀ hT ((MvPolynomial.le_totalDegree hα).trans hdegree)
    _ = (P.support.card : ℝ) * (M * T ^ k) := by simp
    _ ≤ ((k + 1 : ℝ) ^ Fintype.card σ) * (M * T ^ k) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast wallSymbol_support_card_le P hdegree
    _ = _ := by ring

theorem exists_wallSymbol_coefficient_of_large_eval {σ : Type*} [Fintype σ]
    {P : MvPolynomial σ ℝ} {k : ℕ} (hdegree : P.totalDegree ≤ k)
    {T b : ℝ} (hT : 1 ≤ T) (hb : 0 < b)
    (x : σ → ℝ) (hx : ∀ i, |x i| ≤ T)
    (heval : b ≤ |MvPolynomial.eval x P|) :
    ∃ α ∈ P.support,
      b / (((k + 1 : ℝ) ^ Fintype.card σ) * T ^ k) ≤ |P.coeff α| := by
  have hP : P ≠ 0 := by
    intro hp
    simp [hp] at heval
    linarith
  have hs : P.support.Nonempty := MvPolynomial.support_nonempty.mpr hP
  obtain ⟨α, hα, hmax⟩ := Finset.exists_max_image P.support (fun m => |P.coeff m|) hs
  refine ⟨α, hα, (div_le_iff₀ (by have : 0 < T := zero_lt_one.trans_le hT; positivity)).mpr ?_⟩
  rw [mul_comm]
  exact heval.trans (wallSymbol_abs_eval_le P hdegree (abs_nonneg _) hT hmax x hx)

end Erdos269Proof

end

/- Inlined local module PointSymbolIsolation. -/
section




/-! The leading normal-direction coefficient isolates cones in the target wall. -/

namespace Erdos269Proof

open Polynomial
open scoped Classical

theorem pointSymbol_product_degree {K ι : Type*} [CommSemiring K]
    (rays : Finset ι) (base normal : ι → K) :
    (∏ i ∈ rays, (C (base i) + C (normal i) * X)).natDegree ≤
      (rays.filter (fun i => normal i ≠ 0)).card := by
  calc
    _ ≤ ∑ i ∈ rays, (C (base i) + C (normal i) * X).natDegree :=
      natDegree_prod_le _ _
    _ = ∑ i ∈ rays, if normal i ≠ 0 then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro i hi
      by_cases h : normal i = 0
      · simp [h]
      · rw [add_comm, natDegree_add_C, natDegree_C_mul_X _ h, ite_eq_left h]
    _ = _ := by rw [← Finset.sum_filter]; simp

theorem pointSymbol_product_top_coeff {K ι : Type*} [CommSemiring K]
    (rays : Finset ι) (base normal : ι → K) :
    (∏ i ∈ rays, (C (base i) + C (normal i) * X)).coeff
        (rays.filter (fun i => normal i ≠ 0)).card =
      (∏ i ∈ rays with normal i = 0, base i) *
        ∏ i ∈ rays with normal i ≠ 0, normal i := by
  let f : ι → K[X] := fun i => C (base i) + C (normal i) * X
  let flat := rays.filter (fun i => normal i = 0)
  let cross := rays.filter (fun i => normal i ≠ 0)
  have hflat : (∏ i ∈ flat, f i) = C (∏ i ∈ flat, base i) := by
    rw [map_prod]
    apply Finset.prod_congr rfl
    intro i hi
    have hzero := (Finset.mem_filter.mp hi).2
    simp [f, hzero]
  have hcross : (∏ i ∈ cross, f i).coeff cross.card = ∏ i ∈ cross, normal i := by
    have hdegree : ∀ i ∈ cross, (f i).natDegree ≤ 1 := by
      intro i hi
      have hne := (Finset.mem_filter.mp hi).2
      simpa only [f, add_comm (C (base i)), natDegree_add_C, natDegree_C_mul_X _ hne]
        using (le_refl 1)
    simpa only [Nat.mul_one, f, coeff_add, coeff_C_succ, coeff_C_mul_X, ite_true,
      zero_add] using coeff_prod_of_natDegree_le (s := cross) f 1 hdegree
  change (∏ i ∈ rays, f i).coeff cross.card = (∏ i ∈ flat, base i) * ∏ i ∈ cross, normal i
  rw [← Finset.prod_filter_mul_prod_filter_not rays (fun i => normal i = 0) f]
  change ((∏ i ∈ flat, f i) * (∏ i ∈ cross, f i)).coeff cross.card = _
  rw [hflat, coeff_C_mul, hcross]

theorem pointSymbol_wall_isolation {K ι κ : Type*} [CommSemiring K] [DecidableEq ι]
    (rays : Finset ι) (cones : Finset κ) (coneRays : κ → Finset ι)
    (hsub : ∀ c ∈ cones, coneRays c ⊆ rays) (weight : κ → K) (base normal : ι → K) :
    (∑ c ∈ cones, C (weight c) *
      ∏ i ∈ rays \ coneRays c, (C (base i) + C (normal i) * X)).coeff
        (rays.filter (fun i => normal i ≠ 0)).card =
      (∏ i ∈ rays with normal i ≠ 0, normal i) *
        ∑ c ∈ cones with (∀ i ∈ coneRays c, normal i = 0),
          weight c * ∏ i ∈ rays \ coneRays c with normal i = 0, base i := by
  let off := rays.filter (fun i => normal i ≠ 0)
  let onWall (c : κ) : Prop := ∀ i ∈ coneRays c, normal i = 0
  have hterm (c : κ) (hc : c ∈ cones) :
      (C (weight c) * ∏ i ∈ rays \ coneRays c, (C (base i) + C (normal i) * X)).coeff off.card =
        if onWall c then (∏ i ∈ off, normal i) *
          (weight c * ∏ i ∈ rays \ coneRays c with normal i = 0, base i) else 0 := by
    let other := rays \ coneRays c
    let otherOff := other.filter (fun i => normal i ≠ 0)
    have hoffsub : otherOff ⊆ off := by
      intro i hi
      obtain ⟨hset, hnonzero⟩ := Finset.mem_filter.mp hi
      exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hset).1, hnonzero⟩
    by_cases hwall : onWall c
    · have hoff : otherOff = off := by
        apply Finset.Subset.antisymm hoffsub
        intro i hi
        obtain ⟨hray, hnonzero⟩ := Finset.mem_filter.mp hi
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_sdiff.mpr ⟨hray, fun hcone => hnonzero (hwall i hcone)⟩, hnonzero⟩
      have htop := pointSymbol_product_top_coeff other base normal
      change (∏ i ∈ other, (C (base i) + C (normal i) * X)).coeff otherOff.card =
        (∏ i ∈ other with normal i = 0, base i) * ∏ i ∈ otherOff, normal i at htop
      rw [hoff] at htop
      rw [ite_eq_left hwall, coeff_C_mul, htop]
      ac_rfl
    · change ¬ (∀ i ∈ coneRays c, normal i = 0) at hwall
      obtain ⟨i, hi⟩ := not_forall.mp hwall
      obtain ⟨hcone, hnonzero⟩ := not_imp.mp hi
      have hstrict : otherOff.card < off.card := by
        apply Finset.card_lt_card
        apply (Finset.ssubset_iff_of_subset hoffsub).mpr
        refine ⟨i, Finset.mem_filter.mpr ⟨hsub c hc hcone, hnonzero⟩, ?_⟩
        intro hi
        exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hi).1).2 hcone
      have hdegree := pointSymbol_product_degree other base normal
      rw [ite_eq_right hwall, coeff_C_mul,
        coeff_eq_zero_of_natDegree_lt (hdegree.trans_lt hstrict), mul_zero]
  rw [Polynomial.finsetSum_coeff]
  change (∑ c ∈ cones, (C (weight c) *
    ∏ i ∈ rays \ coneRays c, (C (base i) + C (normal i) * X)).coeff off.card) = _
  rw [Finset.mul_sum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro c hc
  exact hterm c hc

end Erdos269Proof

end

/- Inlined local module WallSymbolTransfer. -/
section



/-! Quantitative transfer from the ordinary-wall term to an ambient symbol coefficient. -/

namespace Erdos269Proof

open Polynomial
open scoped BigOperators Classical

noncomputable def wallSymbolLine {σ : Type*} (base normal : σ → ℝ) :
    MvPolynomial σ ℝ →+* ℝ[X] :=
  MvPolynomial.eval₂Hom C (fun i => C (base i) + C (normal i) * X)

theorem wallSymbolLinearForm_line {σ : Type*} [Fintype σ] (z base normal : σ → ℝ) :
    wallSymbolLine base normal (wallSymbolLinearForm z) =
      C (∑ i, z i * base i) + C (∑ i, z i * normal i) * X := by
  simp only [wallSymbolLinearForm, wallSymbolLine, map_sum, map_mul,
    MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X', mul_add, ← mul_assoc,
    Finset.sum_add_distrib, Finset.sum_mul]

theorem wallRosterSymbol_line {σ ι J : Type*} [Fintype σ] [DecidableEq ι]
    (rays : Finset ι) (coordinate : ι → σ → ℝ)
    (cones : Finset J) (coneRays : J → Finset ι) (weight : J → ℝ)
    (base normal : σ → ℝ) :
    wallSymbolLine base normal (wallRosterSymbol rays coordinate cones coneRays weight) =
      ∑ c ∈ cones, C (weight c) * ∏ i ∈ rays \ coneRays c,
        (C (∑ j, coordinate i j * base j) + C (∑ j, coordinate i j * normal j) * X) := by
  simp only [wallRosterSymbol, map_sum, map_mul, map_prod, wallSymbolLinearForm_line]
  simp only [wallSymbolLine, MvPolynomial.eval₂Hom_C]

theorem wallRosterSymbol_line_eval {σ ι J : Type*} [Fintype σ] [DecidableEq ι]
    (rays : Finset ι) (coordinate : ι → σ → ℝ)
    (cones : Finset J) (coneRays : J → Finset ι) (weight : J → ℝ)
    (base normal : σ → ℝ) (t : ℝ) :
    (wallSymbolLine base normal (wallRosterSymbol rays coordinate cones coneRays weight)).eval t =
      MvPolynomial.eval (fun i => base i + t * normal i)
        (wallRosterSymbol rays coordinate cones coneRays weight) := by
  rw [wallRosterSymbol_line, wallRosterSymbol_eval]
  simp only [eval_finsetSum, eval_mul, eval_prod, eval_C, eval_add, eval_X]
  apply Finset.sum_congr rfl
  intro c _
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  simp only [mul_add, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem wallRosterSymbol_line_natDegree_le {σ ι J : Type*} [Fintype σ] [DecidableEq ι]
    (rays : Finset ι) (coordinate : ι → σ → ℝ)
    (cones : Finset J) (coneRays : J → Finset ι) (weight : J → ℝ)
    (base normal : σ → ℝ) :
    (wallSymbolLine base normal (wallRosterSymbol rays coordinate cones coneRays weight)).natDegree ≤ rays.card := by
  rw [wallRosterSymbol_line]
  apply natDegree_sum_le_of_forall_le
  intro c _
  apply (natDegree_mul_le).trans
  rw [natDegree_C, zero_add]
  exact (pointSymbol_product_degree (rays \ coneRays c) _ _).trans
    ((Finset.card_filter_le _ _).trans (Finset.card_le_card Finset.sdiff_subset))

theorem wallRosterSymbol_line_top_coeff {σ ι J : Type*} [Fintype σ] [DecidableEq ι]
    (rays : Finset ι) (coordinate : ι → σ → ℝ)
    (cones : Finset J) (coneRays : J → Finset ι) (weight : J → ℝ)
    (hsub : ∀ c ∈ cones, coneRays c ⊆ rays) (base normal : σ → ℝ) :
    let a (i : ι) := ∑ j, coordinate i j * base j
    let b (i : ι) := ∑ j, coordinate i j * normal j
    (wallSymbolLine base normal (wallRosterSymbol rays coordinate cones coneRays weight)).coeff
      ((rays.filter (fun i => b i ≠ 0)).card) =
      (∏ i ∈ rays with b i ≠ 0, b i) *
        ∑ c ∈ cones with (∀ i ∈ coneRays c, b i = 0),
          weight c * ∏ i ∈ rays \ coneRays c with b i = 0, a i := by
  dsimp only
  rw [wallRosterSymbol_line]
  exact pointSymbol_wall_isolation rays cones coneRays hsub weight _ _

theorem exists_ambient_wall_coefficient_of_wall_value {σ ι J : Type*} [Fintype σ] [DecidableEq ι]
    (rays : Finset ι) (coordinate : ι → σ → ℝ)
    (cones : Finset J) (coneRays : J → Finset ι) (weight : J → ℝ)
    (hsub : ∀ c ∈ cones, coneRays c ⊆ rays) (base normal : σ → ℝ)
    {H δ B : ℝ} (hH : 1 ≤ H) (hbase : ∀ j, |base j| ≤ H)
    (hnormal : ∀ j, |normal j| ≤ H) (hδ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hgap : ∀ i ∈ rays, (∑ j, coordinate i j * normal j) ≠ 0 → δ ≤ |∑ j, coordinate i j * normal j|)
    (hB : 0 < B)
    (hwall : B ≤ |∑ c ∈ cones with (∀ i ∈ coneRays c, (∑ j, coordinate i j * normal j) = 0),
      weight c * ∏ i ∈ rays \ coneRays c with (∑ j, coordinate i j * normal j) = 0,
        (∑ j, coordinate i j * base j)|) :
    ∃ α ∈ (wallRosterSymbol rays coordinate cones coneRays weight).support,
      (B * δ ^ rays.card / wallInterpolationCost rays.card) /
        (((rays.card + 1 : ℝ) ^ Fintype.card σ) * (((rays.card + 1 : ℝ) * H) ^ rays.card)) ≤
      |(wallRosterSymbol rays coordinate cones coneRays weight).coeff α| := by
  let n := rays.card
  let P := wallRosterSymbol rays coordinate cones coneRays weight
  let Q := wallSymbolLine base normal P
  let b (i : ι) := ∑ j, coordinate i j * normal j
  let off := rays.filter (fun i => b i ≠ 0)
  have hcard : off.card ≤ n := Finset.card_filter_le _ _
  have hprod : δ ^ n ≤ |∏ i ∈ off, b i| := by
    rw [Finset.abs_prod]
    apply (pow_le_pow_of_le_one hδ.le hδ₁ hcard).trans
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ => hδ.le)
      (fun i hi => hgap i (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hi).2)
  have hcoeff : B * δ ^ n ≤ |Q.coeff off.card| := by
    rw [show Q.coeff off.card = (∏ i ∈ off, b i) *
      ∑ c ∈ cones with (∀ i ∈ coneRays c, b i = 0),
        weight c * ∏ i ∈ rays \ coneRays c with b i = 0, (∑ j, coordinate i j * base j)
      from wallRosterSymbol_line_top_coeff rays coordinate cones coneRays weight hsub base normal, abs_mul]
    rw [mul_comm B]
    exact mul_le_mul hprod hwall hB.le (abs_nonneg _)
  have hQdeg : Q.natDegree ≤ n :=
    wallRosterSymbol_line_natDegree_le rays coordinate cones coneRays weight base normal
  obtain ⟨t, ht, heval⟩ := exists_integer_node_eval_of_coefficient hQdeg hcard
  have hte : (t : ℝ) ≤ n := by exact_mod_cast ht
  have hcost := wallInterpolationCost_pos n
  have hbound := (div_le_div_of_nonneg_right hcoeff hcost.le).trans heval
  have hT : 1 ≤ ((n + 1 : ℝ) * H) :=
    one_le_mul_of_one_le_of_one_le (by exact le_add_of_nonneg_left (Nat.cast_nonneg _)) hH
  have hval (j : σ) : |base j + (t : ℝ) * normal j| ≤ (n + 1 : ℝ) * H := by
    calc
      _ ≤ |base j| + |(t : ℝ) * normal j| := abs_add_le _ _
      _ = |base j| + (t : ℝ) * |normal j| := by rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) t)]
      _ ≤ H + (n : ℝ) * H := add_le_add (hbase _) (mul_le_mul hte (hnormal _) (abs_nonneg _) (Nat.cast_nonneg _))
      _ = _ := by ring
  have hPdeg : P.totalDegree ≤ n := wallRosterSymbol_totalDegree_le rays coordinate cones coneRays weight
    (fun _ _ => Finset.card_le_card Finset.sdiff_subset)
  rw [show Q.eval (t : ℝ) =
    MvPolynomial.eval (fun j => base j + (t : ℝ) * normal j) P
    from wallRosterSymbol_line_eval rays coordinate cones coneRays weight base normal t] at hbound
  exact exists_wallSymbol_coefficient_of_large_eval hPdeg hT (by positivity) _ hval hbound

end Erdos269Proof

end

/- Inlined local module PointDerivativeBumpSymbol. -/
section




/-! The monomial probe extracts the usual coordinate coefficient of a product of directional symbols. -/

namespace Erdos269Proof

open Set Topology Filter Function
open scoped Distributions BigOperators ContDiff Topology

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Fintype ι] [DecidableEq ι]

noncomputable def pointDirectionProductSymbol {k : ℕ} (coord : E ≃L[ℝ] (ι → ℝ))
    (dirs : Fin k → E) : MvPolynomial ι ℝ :=
  ∏ t, ∑ i, MvPolynomial.C (coord (dirs t) i) * MvPolynomial.X i

private noncomputable def pointDirectionIndex {k : ℕ} (idx : Fin k → ι) : ι →₀ ℕ :=
  ∑ t, Finsupp.single (idx t) 1

omit [Fintype ι] in
private theorem pointDirectionIndex_apply {k : ℕ} (idx : Fin k → ι) (i : ι) :
    pointDirectionIndex idx i = (List.ofFn idx).count i := by
  induction k with
  | zero => simp [pointDirectionIndex]
  | succ k ih =>
    unfold pointDirectionIndex
    rw [Fin.sum_univ_succ, Finsupp.add_apply, List.ofFn_succ]
    have htail : (∑ t : Fin k, Finsupp.single (idx t.succ) (1 : ℕ)) i =
        (List.ofFn (fun t : Fin k => idx t.succ)).count i := ih _
    rw [htail]
    by_cases he : idx 0 = i
    · simp [he, Nat.add_comm]
    · simp [he]

omit [Fintype ι] [DecidableEq ι] in
private theorem pointDirection_index_monomial {k : ℕ} (idx : Fin k → ι) (a : Fin k → ℝ) :
    (∏ t, MvPolynomial.C (a t) * MvPolynomial.X (idx t)) =
      MvPolynomial.monomial (pointDirectionIndex idx) (∏ t, a t) := by
  induction k with
  | zero => simp [pointDirectionIndex, MvPolynomial.monomial_zero']
  | succ k ih =>
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ, MvPolynomial.C_mul_X_eq_monomial, ih,
      MvPolynomial.monomial_mul_monomial]
    have he : Finsupp.single (idx 0) 1 + pointDirectionIndex (fun i => idx i.succ) =
        pointDirectionIndex idx :=
      (Fin.sum_univ_succ (fun t => Finsupp.single (idx t) (1 : ℕ))).symm
    rw [he]

private theorem pointDirectionProductSymbol_coeff {k : ℕ} (coord : E ≃L[ℝ] (ι → ℝ))
    (dirs : Fin k → E) (α : ι →₀ ℕ) :
    (pointDirectionProductSymbol coord dirs).coeff α =
      ∑ idx : Fin k → ι, (∏ t, coord (dirs t) (idx t)) *
        (if (fun i => (List.ofFn idx).count i) = (α : ι → ℕ) then 1 else 0) := by
  classical
  unfold pointDirectionProductSymbol
  rw [Fintype.prod_sum, MvPolynomial.coeff_sum]
  apply Finset.sum_congr rfl
  intro idx _
  rw [pointDirection_index_monomial, MvPolynomial.coeff_monomial]
  have he : pointDirectionIndex idx = α ↔
      (fun i => (List.ofFn idx).count i) = (α : ι → ℕ) := by
    constructor
    · intro h
      funext i
      rw [← pointDirectionIndex_apply, h]
    · intro h
      ext i
      rw [pointDirectionIndex_apply]
      exact congrFun h i
  simp only [he]
  split <;> simp

private theorem pointDirections_eq_sum_coordinateDirections {k : ℕ}
    (coord : E ≃L[ℝ] (ι → ℝ)) (dirs : Fin k → E) :
    dirs = fun t => ∑ i, coord (dirs t) i • pointCoordinateDirection coord i := by
  funext t
  apply coord.injective
  ext j
  simp only [map_sum, map_smul, pointCoordinateDirection, ContinuousLinearEquiv.apply_symm_apply,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
  · simp
  · intro i _ h
    simp [Pi.single_eq_of_ne (Ne.symm h)]

theorem pointTestDirections_at_coordinate_coefficient {k : ℕ}
    (coord : E ≃L[ℝ] (ι → ℝ)) (dirs : Fin k → E) (α : ι →₀ ℕ)
    (φ : 𝓓((⊤ : TopologicalSpace.Opens E), ℝ))
    (hφ : (φ : E → ℝ) =ᶠ[𝓝 0] pointCoordinateMonomial coord α) :
    pointTestDirections (List.ofFn dirs) φ 0 = (pointDirectionProductSymbol coord dirs).coeff α := by
  classical
  rw [pointTestDirections_ofFn_apply, pointDirectionProductSymbol_coeff]
  let D := iteratedFDeriv ℝ k φ 0
  let g (t : Fin k) (i : ι) := coord (dirs t) i • pointCoordinateDirection coord i
  change D dirs = _
  have hsum : D dirs = ∑ idx : Fin k → ι, D (fun t => g t (idx t)) := by
    calc
      D dirs = D (fun t => ∑ i, g t i) :=
        congrArg D (pointDirections_eq_sum_coordinateDirections coord dirs)
      _ = _ := D.toMultilinearMap.map_sum g
  rw [hsum]
  apply Finset.sum_congr rfl
  intro idx _
  have hsmul : D (fun t => g t (idx t)) =
      (∏ t, coord (dirs t) (idx t)) * D (fun t => pointCoordinateDirection coord (idx t)) :=
    D.toMultilinearMap.map_smul_univ _ _
  rw [hsmul]
  congr 1
  dsimp [D]
  rw [← pointTestDirections_ofFn_apply]
  have hlist : List.ofFn (fun t => pointCoordinateDirection coord (idx t)) =
      (List.ofFn idx).map (pointCoordinateDirection coord) := by
    rw [List.map_ofFn]
    rfl
  rw [hlist, pointTestDirections_monomial_at_zero coord _ (List.ofFn idx) φ hφ]

noncomputable def pointDistributionCoordinateSymbol {J : Type*} {k : ℕ}
    (terms : Finset J) (amp : J → ℝ) (coord : E ≃L[ℝ] (ι → ℝ)) (dirs : J → Fin k → E) :
    MvPolynomial ι ℝ :=
  ∑ j ∈ terms, MvPolynomial.C (amp j) * pointDirectionProductSymbol coord (dirs j)

theorem pointDistributionCoordinateSymbol_coordinate_le {J : Type*} {k : ℕ}
    (terms : Finset J) (amp : J → ℝ) (coord : E ≃L[ℝ] (ι → ℝ)) (dirs : J → Fin k → E)
    (α : ι →₀ ℕ) (hnz : (pointDistributionCoordinateSymbol terms amp coord dirs).coeff α ≠ 0) :
    ∀ i, α i ≤ k := by
  classical
  intro i
  by_contra! hi
  apply hnz
  simp only [pointDistributionCoordinateSymbol, MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul,
    pointDirectionProductSymbol_coeff]
  apply Finset.sum_eq_zero
  intro j _
  apply mul_eq_zero_of_right
  apply Finset.sum_eq_zero
  intro idx _
  have hne : (fun u => (List.ofFn idx).count u) ≠ (α : ι → ℕ) := by
    intro he
    have hc := List.count_le_length (a := i) (l := List.ofFn idx)
    rw [List.length_ofFn, show (List.ofFn idx).count i = α i from congrFun he i] at hc
    exact (not_lt_of_ge hc) hi
  rw [if_neg hne, mul_zero]
theorem pointDistribution_scaled_symbol_coefficient {J : Type*} {k : ℕ}
    (terms : Finset J) (amp : J → ℝ) (coord : E ≃L[ℝ] (ι → ℝ)) (dirs : J → Fin k → E)
    (α : ι →₀ ℕ) (φ : 𝓓((⊤ : TopologicalSpace.Opens E), ℝ))
    (hφ : (φ : E → ℝ) =ᶠ[𝓝 0] pointCoordinateMonomial coord α)
    {w : ℝ} (hw : 0 < w) :
    |(∑ j ∈ terms, amp j • distributionDirections (List.ofFn (dirs j))
        (Distribution.delta 0 : 𝓓'((⊤ : TopologicalSpace.Opens E), ℝ))) (scalePointTest φ hw)| =
      |(pointDistributionCoordinateSymbol terms amp coord dirs).coeff α| * w ^ (-(k : ℝ)) := by
  classical
  have h : (∑ j ∈ terms, amp j • distributionDirections (List.ofFn (dirs j))
        (Distribution.delta 0 : 𝓓'((⊤ : TopologicalSpace.Opens E), ℝ))) (scalePointTest φ hw) =
      ((-1 : ℝ) ^ k * (w⁻¹) ^ k) * (pointDistributionCoordinateSymbol terms amp coord dirs).coeff α := by
    simp only [sum_apply, smul_apply, smul_eq_mul, distributionDirections_apply_pointTestDirections,
      Distribution.delta_apply, pointTestDirections_scale _ _ hw, smul_zero, List.length_ofFn,
      pointTestDirections_at_coordinate_coefficient _ _ _ _ hφ, pointDistributionCoordinateSymbol,
      MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  rw [h, abs_mul, abs_mul, abs_neg_one_pow, one_mul,
    abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hw.le) k), Real.rpow_neg hw.le,
    Real.rpow_natCast, inv_pow, mul_comm]

end Erdos269Proof

end

/- Inlined local module PointDerivativeBumpExtract. -/
section


/-! Extracting a value on the phase ball from an isolated distribution coefficient. -/

namespace Erdos269Proof

open MeasureTheory Set Topology Filter Function
open scoped Distributions BigOperators ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

noncomputable def pointHomogeneousOperator {J : Type*} {L : ℕ} (terms : Finset J)
    (amp : J → ℝ) (dirs : J → Fin L → E)
    (T : 𝓓'((⊤ : TopologicalSpace.Opens E), ℝ)) : 𝓓'((⊤ : TopologicalSpace.Opens E), ℝ) :=
  ∑ j ∈ terms, amp j • distributionDirections (List.ofFn (dirs j)) T

theorem pointHomogeneousOperator_apply {J : Type*} {L : ℕ} (terms : Finset J)
    (amp : J → ℝ) (dirs : J → Fin L → E)
    (T : 𝓓'((⊤ : TopologicalSpace.Opens E), ℝ)) (φ : 𝓓(⊤, ℝ)) :
    pointHomogeneousOperator terms amp dirs T φ = T (pointHomogeneousAdjoint terms amp dirs φ) := by
  simp only [pointHomogeneousOperator, pointHomogeneousAdjoint, sum_apply, smul_apply, smul_eq_mul,
    map_sum, map_smul, List.length_ofFn, distributionDirections_apply_pointTestDirections]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

/-- A direction list is the corresponding homogeneous tuple whenever its length is the order. -/
def pointDirectionTuple (L : ℕ) (xs : List E) : Fin L → E :=
  fun i => (xs[i.val]?).getD 0

omit [NormedSpace ℝ E] in
theorem ofFn_pointDirectionTuple {L : ℕ} {xs : List E} (h : xs.length = L) :
    List.ofFn (pointDirectionTuple L xs) = xs := by
  subst L
  calc
    _ = List.ofFn xs.get := by
      congr 1
      funext i
      simp [pointDirectionTuple, List.get_eq_getElem]
    _ = _ := List.ofFn_get xs

theorem pointHomogeneousOperator_eq_list_sum {J : Type*} {L : ℕ} (terms : Finset J)
    (amp : J → ℝ) (directions : J → List E)
    (hlength : ∀ j ∈ terms, (directions j).length = L)
    (T : 𝓓'((⊤ : TopologicalSpace.Opens E), ℝ)) :
    pointHomogeneousOperator terms amp (fun j => pointDirectionTuple L (directions j)) T =
      ∑ j ∈ terms, amp j • distributionDirections (directions j) T := by
  unfold pointHomogeneousOperator
  exact Finset.sum_congr rfl (fun j hj => by rw [ofFn_pointDirectionTuple (hlength j hj)])
section Haar

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  (μ : Measure E) [Measure.IsAddHaarMeasure μ]

omit [FiniteDimensional ℝ E] [Measure.IsAddHaarMeasure μ] in
theorem pointHomogeneousOperator_ofFun_apply {J : Type*} {L : ℕ} (terms : Finset J)
    (amp : J → ℝ) (dirs : J → Fin L → E) {f : E → ℝ}
    (hf : LocallyIntegrableOn f (⊤ : TopologicalSpace.Opens E) μ)
    (φ : 𝓓((⊤ : TopologicalSpace.Opens E), ℝ)) :
    pointHomogeneousOperator terms amp dirs (Distribution.ofFun ⊤ f μ ⊤) φ =
      ∫ x, f x * pointHomogeneousAdjoint terms amp dirs φ x ∂μ := by
  rw [pointHomogeneousOperator_apply, Distribution.ofFun_apply hf]
  simp only [smul_eq_mul, mul_comm]

theorem exists_ball_value_of_adjoint_pairing {J : Type*} {k L : ℕ}
    (hdegree : k + Module.finrank ℝ E + 1 = L)
    {w C M b : ℝ} (hw : 0 < w) (hC : 0 < C) (hM : 0 < M) (hb : 0 < b)
    (opTerms : Finset J) (opCoeff : J → ℝ) (dirs : J → Fin L → E)
    (hop : (∑ j ∈ opTerms, |opCoeff j| * ∏ i, ‖dirs j i‖) ≤ M)
    (probe : 𝓓((⊤ : TopologicalSpace.Opens E), ℝ))
    (hprobe : tsupport probe ⊆ Metric.closedBall 0 1)
    (hprobeNorm : (∫ x, ‖iteratedFDeriv ℝ L probe x‖ ∂μ) ≤ C)
    {f : E → ℝ} (hf : LocallyIntegrableOn f (⊤ : TopologicalSpace.Opens E) μ)
    (hpair : b * w ^ (-(k : ℝ)) ≤
      |pointHomogeneousOperator opTerms opCoeff dirs (Distribution.ofFun ⊤ f μ ⊤)
        (scalePointTest probe hw)|) :
    ∃ x ∈ Metric.closedBall (0 : E) w, b * w / (2 * M * C) ≤ |f x| := by
  let φ := scalePointTest probe hw
  let ψ := pointHomogeneousAdjoint opTerms opCoeff dirs φ
  let e := (Module.finrank ℝ E : ℝ) - (L : ℝ)
  have hφ : tsupport φ ⊆ Metric.closedBall 0 w := scalePointTest_tsupport_subset hw hprobe
  have hψ : tsupport ψ ⊆ Metric.closedBall 0 w :=
    (pointHomogeneousAdjoint_tsupport_subset opTerms opCoeff dirs φ).trans hφ
  have hlower : b * w ^ (-(k : ℝ)) ≤ |∫ x, f x * ψ x ∂μ| := by
    rw [pointHomogeneousOperator_ofFun_apply μ opTerms opCoeff dirs hf] at hpair
    exact hpair
  have hiψ : Integrable (fun x => |ψ x|) μ := by
    simpa only [Real.norm_eq_abs] using
      (ψ.continuous.integrable_of_hasCompactSupport ψ.hasCompactSupport (μ := μ)).norm
  have hL1 : (∫ x, |ψ x| ∂μ) ≤ w ^ e * M * C := by
    apply (pointHomogeneousAdjoint_l1_le μ opTerms opCoeff dirs probe hw).trans
    have hp : 0 ≤ w ^ e := Real.rpow_nonneg hw.le _
    have hprobepos : 0 ≤ ∫ x, ‖iteratedFDeriv ℝ L probe x‖ ∂μ :=
      integral_nonneg (fun _ => norm_nonneg _)
    exact mul_le_mul (mul_le_mul_of_nonneg_left hop hp) hprobeNorm hprobepos (by positivity)
  by_contra! h
  let height := b * w / (2 * M * C)
  have ht : 0 < height := by dsimp [height]; positivity
  have hpoint (x : E) : |f x * ψ x| ≤ height * |ψ x| := by
    by_cases hx : x ∈ Metric.closedBall (0 : E) w
    · rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (h x hx).le (abs_nonneg _)
    · have hz : ψ x = 0 := notMem_support.mp (fun hsup => hx (hψ (subset_tsupport ψ hsup)))
      simp [hz]
  have hup : |∫ x, f x * ψ x ∂μ| ≤ height * (w ^ e * M * C) := by
    calc
      _ ≤ ∫ x, |f x * ψ x| ∂μ := by
        simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ := μ) (fun x => f x * ψ x)
      _ ≤ ∫ x, height * |ψ x| ∂μ := integral_mono_of_nonneg
        (Eventually.of_forall (fun _ => abs_nonneg _)) (hiψ.const_mul height) (Eventually.of_forall hpoint)
      _ ≤ _ := by
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left hL1 ht.le
  have hpow : w ^ (-(k : ℝ)) = w * w ^ e := by
    have hd : (k : ℝ) + (Module.finrank ℝ E : ℝ) + 1 = L := by exact_mod_cast hdegree
    calc
      _ = w ^ (1 + e) := by
        congr 1
        dsimp [e]
        linarith only [hd]
      _ = _ := by rw [Real.rpow_add hw, Real.rpow_one]
  have hhalf : height * (w ^ e * M * C) = b * w ^ (-(k : ℝ)) / 2 := by
    dsimp [height]
    rw [hpow]
    field_simp
  rw [hhalf] at hup
  have hpos := mul_pos hb (Real.rpow_pos_of_pos hw (-(k : ℝ)))
  linarith only [hlower, hup, hpos]

/-- In fixed coordinates the unit test constant can be chosen before the operator and coefficient. -/
theorem exists_uniform_ball_value_of_point_symbol
    {ι J K : Type*} [Fintype ι] [DecidableEq ι] (coord : E ≃L[ℝ] (ι → ℝ)) {k L : ℕ}
    (hdegree : k + Module.finrank ℝ E + 1 = L) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {w M b : ℝ}, 0 < w → 0 < M → 0 < b →
      ∀ (opTerms : Finset J) (opCoeff : J → ℝ) (dirs : J → Fin L → E),
        (∑ j ∈ opTerms, |opCoeff j| * ∏ i, ‖dirs j i‖) ≤ M →
      ∀ (pointTerms : Finset K) (pointCoeff : K → ℝ) (pointDirs : K → Fin k → E) (α : ι →₀ ℕ),
        b ≤ |(pointDistributionCoordinateSymbol pointTerms pointCoeff coord pointDirs).coeff α| →
      ∀ {f : E → ℝ}, LocallyIntegrableOn f (⊤ : TopologicalSpace.Opens E) μ →
        (∀ φ : 𝓓((⊤ : TopologicalSpace.Opens E), ℝ),
          tsupport φ ⊆ Metric.closedBall 0 w →
          pointHomogeneousOperator opTerms opCoeff dirs (Distribution.ofFun ⊤ f μ ⊤) φ =
            pointHomogeneousOperator pointTerms pointCoeff pointDirs
              (Distribution.delta 0 : 𝓓'((⊤ : TopologicalSpace.Opens E), ℝ)) φ) →
        ∃ x ∈ Metric.closedBall (0 : E) w, b * w / (2 * M * C) ≤ |f x| := by
  obtain ⟨probe, C, hC, family⟩ := exists_pointCoordinateTestFamily μ coord k L
  refine ⟨C, hC, ?_⟩
  intro w M b hw hM hb opTerms opCoeff dirs hop pointTerms pointCoeff pointDirs α
    hcoeff f hf hlocal
  have hnz : (pointDistributionCoordinateSymbol pointTerms pointCoeff coord pointDirs).coeff α ≠ 0 := by
    intro hz
    rw [hz, abs_zero] at hcoeff
    exact (not_le_of_gt hb) hcoeff
  obtain ⟨hs, hg, hnorm⟩ := family α
    (pointDistributionCoordinateSymbol_coordinate_le pointTerms pointCoeff coord pointDirs α hnz)
  apply exists_ball_value_of_adjoint_pairing μ hdegree hw hC hM hb
    opTerms opCoeff dirs hop (probe α) hs hnorm hf
  rw [hlocal _ (scalePointTest_tsupport_subset hw hs), pointHomogeneousOperator,
    pointDistribution_scaled_symbol_coefficient pointTerms pointCoeff coord pointDirs α (probe α) hg hw]
  exact mul_le_mul_of_nonneg_right hcoeff (Real.rpow_nonneg hw.le _)
end Haar

end Erdos269Proof

end

/- Inlined local module WallSymbolProjected. -/
section



/-! The same cone occurrences in the rational wall chart and projected phase symbol. -/

namespace Erdos269Proof

open scoped BigOperators Classical

noncomputable def ordinarySymbolWallRays {σ ι : Type*} [Fintype σ]
    (rays : Finset ι) (coordinate : ι → σ → ℝ) (normal : σ → ℝ) : Finset ι :=
  rays.filter (fun i => (∑ j, coordinate i j * normal j) = 0)

noncomputable def ordinarySymbolWallCones {σ ι J : Type*} [Fintype σ]
    (cones : Finset J) (coneRays : J → Finset ι)
    (coordinate : ι → σ → ℝ) (normal : σ → ℝ) : Finset J :=
  cones.filter (fun c => ∀ i ∈ coneRays c, (∑ j, coordinate i j * normal j) = 0)

theorem ordinarySymbolWallRays_sdiff {σ ι : Type*} [Fintype σ] [DecidableEq ι]
    (rays other : Finset ι) (coordinate : ι → σ → ℝ) (normal : σ → ℝ) :
    ordinarySymbolWallRays rays coordinate normal \ other =
      (rays \ other).filter (fun i => (∑ j, coordinate i j * normal j) = 0) := by
  ext i
  simp only [ordinarySymbolWallRays, Finset.mem_sdiff, Finset.mem_filter]
  tauto

theorem wallRosterSymbol_ne_zero_of_real_eval {σ ι J : Type*} [Fintype σ] [DecidableEq ι]
    (rays : Finset ι) (coordinate : ι → σ → ℚ)
    (cones : Finset J) (coneRays : J → Finset ι) (weight : J → ℚ) (x : σ → ℝ)
    (hne : (∑ c ∈ cones, (weight c : ℝ) *
      ∏ i ∈ rays \ coneRays c, (∑ j, (coordinate i j : ℝ) * x j)) ≠ 0) :
    wallRosterSymbol rays coordinate cones coneRays weight ≠ 0 := by
  intro he
  have hz := congrArg (fun f : MvPolynomial σ ℚ => MvPolynomial.map (Rat.castHom ℝ) f) he
  rw [wallRosterSymbol_map, map_zero] at hz
  apply hne
  have h := congrArg (MvPolynomial.eval x) hz
  rw [wallRosterSymbol_eval, map_zero] at h
  exact h

theorem ordinarySymbolWall_value_eq_rational {σ τ ι J : Type*}
    [Fintype σ] [Fintype τ] [DecidableEq ι] (rays : Finset ι)
    (coordinate : ι → σ → ℝ) (cones : Finset J) (coneRays : J → Finset ι)
    (weight : J → ℝ) (base normal : σ → ℝ)
    (rationalCoordinate : ι → τ → ℚ) (rationalWeight : J → ℚ)
    (scale : ℝ) (x : τ → ℕ)
    (hweight : ∀ c ∈ ordinarySymbolWallCones cones coneRays coordinate normal,
      weight c = scale * (rationalWeight c : ℝ))
    (hcoordinate : ∀ i ∈ ordinarySymbolWallRays rays coordinate normal,
      (∑ j, coordinate i j * base j) = ((∑ j, rationalCoordinate i j * (x j : ℚ) : ℚ) : ℝ)) :
    (∑ c ∈ cones with (∀ i ∈ coneRays c, (∑ j, coordinate i j * normal j) = 0),
      weight c * ∏ i ∈ rays \ coneRays c with (∑ j, coordinate i j * normal j) = 0,
        (∑ j, coordinate i j * base j)) =
      scale * ((MvPolynomial.eval (fun j => (x j : ℚ)) (wallRosterSymbol
        (ordinarySymbolWallRays rays coordinate normal) rationalCoordinate
        (ordinarySymbolWallCones cones coneRays coordinate normal) coneRays rationalWeight)) : ℝ) := by
  rw [wallRosterSymbol_eval]
  push_cast
  rw [Finset.mul_sum]
  change (∑ c ∈ ordinarySymbolWallCones cones coneRays coordinate normal,
    weight c * ∏ i ∈ rays \ coneRays c with (∑ j, coordinate i j * normal j) = 0,
      (∑ j, coordinate i j * base j)) = _
  apply Finset.sum_congr rfl
  intro c hc
  rw [hweight c hc, ← mul_assoc]
  congr 1
  rw [← ordinarySymbolWallRays_sdiff]
  apply Finset.prod_congr rfl
  intro i hi
  have h := hcoordinate i (Finset.mem_sdiff.mp hi).1
  push_cast at h
  exact h

theorem exists_ambient_wall_coefficient_of_rational_slice {σ τ ι J : Type*}
    [Fintype σ] [Fintype τ] [DecidableEq ι] (rays : Finset ι)
    (coordinate : ι → σ → ℝ) (cones : Finset J) (coneRays : J → Finset ι)
    (weight : J → ℝ) (normal : σ → ℝ)
    (rationalCoordinate : ι → τ → ℚ) (rationalWeight : J → ℚ)
    (hsub : ∀ c ∈ cones, coneRays c ⊆ rays)
    {scale H A δ : ℝ} (hscale : scale ≠ 0) (hH : 1 ≤ H) (hA : 1 ≤ A)
    (hnormal : ∀ j, |normal j| ≤ A) (hδ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hgap : ∀ i ∈ rays, (∑ j, coordinate i j * normal j) ≠ 0 → δ ≤ |∑ j, coordinate i j * normal j|)
    {k : ℕ} :
    let wallRays := ordinarySymbolWallRays rays coordinate normal
    let wallCones := ordinarySymbolWallCones cones coneRays coordinate normal
    let wallSymbol := wallRosterSymbol wallRays rationalCoordinate wallCones coneRays rationalWeight
    (∀ c ∈ wallCones, (wallRays \ coneRays c).card = k) →
    wallSymbol ≠ 0 →
    (∀ i ∈ wallRays, ∀ j, ((rationalCoordinate i j).den : ℝ) ≤ H) →
    (∀ i ∈ wallRays, ∀ j, |(rationalCoordinate i j : ℝ)| ≤ H) →
    (∀ c ∈ wallCones, ((rationalWeight c).den : ℝ) ≤ H) →
    (∀ c ∈ wallCones, |(rationalWeight c : ℝ)| ≤ H) →
    (∀ c ∈ wallCones, weight c = scale * (rationalWeight c : ℝ)) →
    (∀ x : τ → ℕ, (∀ j, x j ≤ k) →
      ∃ base : σ → ℝ, (∀ j, |base j| ≤ A) ∧
        ∀ i ∈ wallRays,
          (∑ j, coordinate i j * base j) = ((∑ j, rationalCoordinate i j * (x j : ℚ) : ℚ) : ℝ)) →
    ∃ α ∈ (wallRosterSymbol rays coordinate cones coneRays weight).support,
      ((|scale| * (1 / H ^ (wallCones.card + wallRays.card * Fintype.card τ * k))) *
        δ ^ rays.card / wallInterpolationCost rays.card) /
        (((rays.card + 1 : ℝ) ^ Fintype.card σ) * (((rays.card + 1 : ℝ) * A) ^ rays.card)) ≤
      |(wallRosterSymbol rays coordinate cones coneRays weight).coeff α| := by
  intro wallRays wallCones wallSymbol hsize hwall hcoordDen hcoord hweightDen hweight hconvert hlift
  obtain ⟨x, hx, hvalue⟩ := exists_wallRosterSymbol_grid_lower_bound
    wallRays rationalCoordinate wallCones coneRays rationalWeight hsize hwall hH
    hcoordDen hcoord hweightDen hweight
  obtain ⟨base, hbase, hbaseEval⟩ := hlift x hx
  have hB : 0 < |scale| * (1 / H ^ (wallCones.card + wallRays.card * Fintype.card τ * k)) :=
    mul_pos (abs_pos.mpr hscale) (by have : 0 < H := zero_lt_one.trans_le hH; positivity)
  apply exists_ambient_wall_coefficient_of_wall_value rays coordinate cones coneRays weight
    hsub base normal hA hbase hnormal hδ hδ₁ hgap hB
  rw [ordinarySymbolWall_value_eq_rational rays coordinate cones coneRays weight
    base normal rationalCoordinate rationalWeight scale x hconvert hbaseEval, abs_mul]
  exact mul_le_mul_of_nonneg_left hvalue (abs_nonneg _)

section CoordinateSymbol

variable {E σ ι J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Fintype σ] [DecidableEq ι]

theorem pointDistributionCoordinateSymbol_eq_wallRosterSymbol
    (rays : Finset ι) (direction : ι → E) (cones : Finset J) (coneRays : J → Finset ι)
    (weight : J → ℝ) (chart : E ≃L[ℝ] (σ → ℝ)) {k : ℕ}
    (hsize : ∀ c ∈ cones, (rays \ coneRays c).card = k) :
    pointDistributionCoordinateSymbol cones weight chart
      (fun c => pointDirectionTuple k ((rays \ coneRays c).toList.map direction)) =
    wallRosterSymbol rays (fun i => chart (direction i)) cones coneRays weight := by
  simp only [pointDistributionCoordinateSymbol, wallRosterSymbol, pointDirectionProductSymbol]
  apply Finset.sum_congr rfl
  intro c hc
  congr 1
  let rest := (rays \ coneRays c).toList.map direction
  have hl : rest.length = k := by simp [rest, hsize c hc]
  let f : E → MvPolynomial σ ℝ := fun v => wallSymbolLinearForm (chart v)
  change (∏ t, f (pointDirectionTuple k rest t)) = ∏ i ∈ rays \ coneRays c, f (direction i)
  calc
    _ = ((List.ofFn (pointDirectionTuple k rest)).map f).prod := by simp only [List.map_ofFn, List.prod_ofFn, Function.comp_def]
    _ = _ := by
      rw [ofFn_pointDirectionTuple hl]
      simp [rest, List.map_map, Finset.prod_map_toList, Function.comp_def]

end CoordinateSymbol

end Erdos269Proof

end

/- Inlined local module WallSymbolDualLift. -/
section


/-! Bounded dual-coordinate lifts for the integer nodal grid. -/

namespace Erdos269Proof

open scoped BigOperators Classical

section Dual

variable {E σ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype σ]

noncomputable def wallCovectorCoordinates (chart : E ≃L[ℝ] (σ → ℝ))
    (a : E →L[ℝ] ℝ) (j : σ) : ℝ :=
  a (chart.symm (Pi.single j 1))

theorem wallCovectorCoordinates_eval (chart : E ≃L[ℝ] (σ → ℝ))
    (a : E →L[ℝ] ℝ) (v : E) :
    (∑ j, chart v j * wallCovectorCoordinates chart a j) = a v := by
  have he : (∑ j, (chart v j) • chart.symm (Pi.single j 1)) = v := by
    apply chart.injective
    ext i
    simp only [map_sum, map_smul, ContinuousLinearEquiv.apply_symm_apply,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
    · simp
    · intro j _ hj
      simp [Pi.single_eq_of_ne (Ne.symm hj)]
  exact (by simpa only [map_sum, map_smul, wallCovectorCoordinates, smul_eq_mul] using congrArg a he)

theorem wallCovectorCoordinates_abs_le (chart : E ≃L[ℝ] (σ → ℝ))
    (a : E →L[ℝ] ℝ) (i : σ) :
    |wallCovectorCoordinates chart a i| ≤ ‖a‖ * ‖chart.symm.toContinuousLinearMap‖ := by
  have hsingle : ‖(Pi.single i 1 : σ → ℝ)‖ ≤ 1 := by
    apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)).mpr
    intro j
    by_cases hj : j = i
    · simp [hj]
    · simp [Pi.single_eq_of_ne hj]
  have hdir := chart.symm.toContinuousLinearMap.le_opNorm (Pi.single i (1 : ℝ))
  calc
    _ = ‖a (chart.symm (Pi.single i 1))‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖a‖ * ‖chart.symm (Pi.single i 1)‖ := a.le_opNorm _
    _ ≤ ‖a‖ * (‖chart.symm.toContinuousLinearMap‖ * ‖(Pi.single i 1 : σ → ℝ)‖) :=
      mul_le_mul_of_nonneg_left hdir (norm_nonneg _)
    _ ≤ _ := by
      rw [← mul_assoc]
      exact mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hsingle

theorem exists_wall_grid_covector_lift {τ ι : Type*} [Fintype τ]
    (chart : E ≃L[ℝ] (σ → ℝ)) (extend : (τ → ℝ) →L[ℝ] (E →L[ℝ] ℝ))
    (rays : Finset ι) (v : ι → E) (rationalCoord : ι → τ → ℚ)
    (hcompat : ∀ i ∈ rays, ∀ y : τ → ℝ, extend y (v i) = ∑ j, (rationalCoord i j : ℝ) * y j)
    {k : ℕ} {A : ℝ}
    (hsize : ‖extend‖ * (k : ℝ) * ‖chart.symm.toContinuousLinearMap‖ ≤ A)
    (x : τ → ℕ) (hx : ∀ j, x j ≤ k) :
    ∃ base : σ → ℝ, (∀ j, |base j| ≤ A) ∧ ∀ i ∈ rays,
      (∑ j, chart (v i) j * base j) = ((∑ j, rationalCoord i j * (x j : ℚ) : ℚ) : ℝ) := by
  let xR : τ → ℝ := fun j => x j
  have hxR : ‖xR‖ ≤ (k : ℝ) := by
    apply (pi_norm_le_iff_of_nonneg (Nat.cast_nonneg _)).mpr
    intro j
    rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg (x j))]
    change (x j : ℝ) ≤ (k : ℝ)
    exact_mod_cast hx j
  let a := extend xR
  refine ⟨wallCovectorCoordinates chart a, ?_, ?_⟩
  · intro j
    apply (wallCovectorCoordinates_abs_le chart a j).trans
    apply le_trans _ hsize
    exact mul_le_mul_of_nonneg_right
      ((extend.le_opNorm xR).trans (mul_le_mul_of_nonneg_left hxR (norm_nonneg _))) (norm_nonneg _)
  · intro i hi
    rw [wallCovectorCoordinates_eval, hcompat i hi]
    push_cast
    rfl

end Dual

end Erdos269Proof

end
