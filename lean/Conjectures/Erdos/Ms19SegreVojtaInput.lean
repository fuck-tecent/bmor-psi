import Mathlib
import Conjectures.Erdos.Ms19VojtaProductCount

theorem Conjectures.Erdos.Ms19SegreVojtaInput : (by
  classical
  exact
    ∃ C B : ℕ × ℕ → ℕ, Computable C ∧ Computable B ∧
    ∀ m D : ℕ, 1 ≤ m → 1 ≤ D →
    ∃ Z : Finset (MvPolynomial (Fin m) ℚ), (∃ P ∈ Z, P ≠ 0) ∧
    (∀ P ∈ Z, P.totalDegree ≤ B (m,D)) ∧
    ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K ≤ D →
    ∀ t : Fin m → K, IntermediateField.adjoin ℚ (Set.range t) = ⊤ →
    (∀ i, t i ≠ 0 ∧ t i ≠ 1) → (∃ P ∈ Z, MvPolynomial.aeval t P ≠ 0) →
    ∃ S : Finset (NumberField.FinitePlace K),
    (∀ w, w ∈ S ↔ ∃ i, w (t i) ≠ 1 ∨ w (t i - 1) < 1) ∧
    Height.logHeight (fun b : Fin m → Fin 2 => ∏ i, ![t i, (1 : K)] (b i))
      / (Module.finrank ℚ K : ℝ) / 2 ≤
      (Real.log |(NumberField.discr K : ℝ)| + ∑ w ∈ S, Real.log (w.maximalIdeal.asIdeal.absNorm : ℝ))
      / (Module.finrank ℚ K : ℝ) + (C (m,D) : ℝ)) := by
  classical
  obtain ⟨C,B,hC,hB,h⟩ := Conjectures.Erdos.Ms19VojtaProductCount
  refine ⟨C,B,hC,hB,?_⟩
  intro m D hm hD
  obtain ⟨P,hP,hdeg,hcount⟩ := h m D hm hD
  refine ⟨{P}, ⟨P, Finset.mem_singleton_self _, hP⟩, ?_, ?_⟩
  · simpa only [Finset.mem_singleton, forall_eq] using hdeg
  intro K _ _ hK t _ ht hex
  obtain ⟨Q,hQ,hgood⟩ := hex
  obtain rfl := Finset.mem_singleton.mp hQ
  obtain ⟨S,hS,hbound⟩ := hcount K hK t ht hgood
  refine ⟨S, ?_, ?_⟩
  · intro w
    change w ∈ (S : Set _) ↔ _
    rw [hS]
    rfl
  have hn (i : Fin m) : ![t i,(1 : K)] ≠ 0 := by
    intro he
    exact (ht i).1 (congrFun he 0)
  have hh := Height.logHeight_fun_prod_eq (ι := fun _ : Fin m => Fin 2)
    (x := fun i => ![t i, (1 : K)]) hn
  rw [hh, add_div]
  simp only [← Finset.sum_div] at hbound
  exact hbound
