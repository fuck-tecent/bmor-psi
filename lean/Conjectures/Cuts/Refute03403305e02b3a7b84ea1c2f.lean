import Mathlib

open MeasureTheory

set_option maxHeartbeats 1600000 in

theorem Conjectures.Cuts.Refute03403305e02b3a7b84ea1c2f : ¬ (by
  classical
  exact ∀ (B C T c N v r K : ℝ) (W : ℝ → ℝ)
    (D P : ℕ → MeasureTheory.Measure ℝ),
    1 ≤ B → 0 < C → 0 < c → 2 ≤ N → 0 ≤ v → 0 ≤ r → 0 ≤ K →
    6 * C^2 * T ≤ c * B → Measurable W →
    (∀ x, 0 ≤ x → 0 ≤ W x ∧ W x ≤ C * B) →
    (∀ x, 1 ≤ x → W x ≤ C / (B * Real.rpow x 2.04)) →
    (∀ k, MeasureTheory.IsFiniteMeasure (D k) ∧ MeasureTheory.IsFiniteMeasure (P k)) →
    let mass := fun (μ : ℕ → MeasureTheory.Measure ℝ) (k : ℕ) =>
      ∫ _ : ℝ in Set.Icc 0 (k : ℝ), (1 : ℝ) ∂(μ k)
    let m := fun j : ℕ =>
      (mass D (j+1) + mass P (j+1)) / Real.rpow ((j : ℝ) + 1) 2.04
    Summable m → (∑' j, m j) ≤ T →
    let L := Real.log N
    mass D 1 ≤ v * L^2 * r / N^2 + K * L^3 / Real.sqrt N →
    c * B ≤ (∫ x in Set.Icc (0 : ℝ) 1, W x * W (1-x) ∂(P 1)) →
    let J := fun (μ : ℕ → MeasureTheory.Measure ℝ) (τ : ℝ) (j : ℕ) =>
      let k := j + 1
      let a := Real.exp τ
      ∫ x in Set.Icc (0 : ℝ) (k : ℝ), a *
        (W (a*x) * W (a*((k : ℝ)-x)) -
          2 * W (2*a*x) * W (2*a*((k : ℝ)-x))) ∂(μ k)
    let U := fun μ τ => ∑' j, J μ τ j
    c * B / 2 ≤ U P 0 ∧
    U D 0 ≤ 3*C^2*T + C^2*B^2*(v*L^2*r/N^2 + K*L^3/Real.sqrt N) ∧
    (∀ τ : ℝ, 0 ≤ τ → Summable (J D τ) ∧ Summable (J P τ) ∧
      |U D τ| + |U P τ| ≤ 24*C^2*B^2*T*Real.exp (-1.04*τ))) := by
  classical
  intro h
  let W : ℝ → ℝ := fun x =>
    if x = 0.5 ∨ x = 0.99 then 100 else if x = 1.01 then 0.009 else 0
  let D : ℕ → Measure ℝ := fun k =>
    if k = 2 then (40 : ENNReal) • Measure.dirac (0.99 : ℝ) else 0
  let P : ℕ → Measure ℝ := fun k =>
    if k = 1 then Measure.dirac (0.5 : ℝ) else 0
  have hm : Measurable W := by
    exact Measurable.ite (by exact (measurableSet_singleton _).union (measurableSet_singleton _))
      measurable_const (Measurable.ite (measurableSet_singleton _) measurable_const measurable_const)
  have ht : ∀ x : ℝ, 1 ≤ x → W x ≤ 1 / (100 * Real.rpow x 2.04) := by
    intro x hx
    change W x ≤ 1 / (100 * x ^ (2.04 : ℝ))
    have hx' : 0 < x := by linarith
    simp only [W, ite_eq_right (show ¬ (x = 0.5 ∨ x = 0.99) by rintro (rfl|rfl) <;> norm_num at hx)]
    split
    · subst x
      apply (le_div_iff₀ (by positivity)).2
      have hu := Real.rpow_le_rpow_of_exponent_le (x := 1.01) (by norm_num)
        (show (2.04 : ℝ) ≤ (3 : ℕ) by norm_num)
      rw [Real.rpow_natCast] at hu
      linarith
    · positivity
  haveI : IsFiniteMeasure ((40 : ENNReal) • Measure.dirac (0.99 : ℝ)) :=
    ⟨by simp [Measure.smul_apply]⟩
  have hh := h 100 1 11 1 2 0 0 0 W D P (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) le_rfl le_rfl le_rfl (by norm_num) hm
    (by intro x _; unfold W; split_ifs <;> norm_num) ht (by
      intro k
      unfold D P
      split_ifs <;> constructor <;> infer_instance)
  let mass := fun (μ : ℕ → Measure ℝ) (k : ℕ) =>
    ∫ _ : ℝ in Set.Icc 0 (k : ℝ), (1 : ℝ) ∂(μ k)
  let m := fun j : ℕ =>
    (mass D (j+1) + mass P (j+1)) / Real.rpow ((j : ℝ) + 1) 2.04
  have hz : ∀ j ∉ ({0,1} : Finset ℕ), m j = 0 := by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    simp [m, mass, D, P, show j ≠ 1 by omega, show j ≠ 0 by omega]
  have hb : (∑' j, m j) ≤ 11 := by
    rw [tsum_eq_sum hz]
    have hl := Real.rpow_le_rpow_of_exponent_le (x := 2) (by norm_num)
      (show ((2 : ℕ) : ℝ) ≤ 2.04 by norm_num)
    rw [Real.rpow_natCast] at hl
    norm_num [m, mass, D, P, Measure.restrict_smul, integral_smul_measure,
      setIntegral_dirac, Set.mem_Icc, smul_eq_mul, Real.rpow_eq_pow]
    have hh' : 40 / (2 : ℝ) ^ (2.04 : ℝ) ≤ 10 :=
      (div_le_iff₀ (by positivity)).2 (by linarith)
    norm_num at hh'
    linarith
  have bad := (hh (summable_of_ne_finset_zero hz) hb
    (by norm_num [D]) (by norm_num [P, setIntegral_dirac, Set.mem_Icc, W])).2.1
  dsimp only at bad
  rw [tsum_eq_single 1] at bad
  · norm_num [D, Measure.restrict_smul, integral_smul_measure, setIntegral_dirac,
      Set.mem_Icc, W, smul_eq_mul] at bad
  · intro j hj
    simp [D, hj]
