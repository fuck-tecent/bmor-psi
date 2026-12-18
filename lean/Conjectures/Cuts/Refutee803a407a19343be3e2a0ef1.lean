import Mathlib

theorem Conjectures.Cuts.Refutee803a407a19343be3e2a0ef1 : ¬ (by
  classical
  exact (
  (∀ (K : Type) [Field K] (y L l₁ l₂ : ℕ) (ξ : Fin y → K),
    1 ≤ y → (hl : l₁ + l₂ = y + 1) → L < min l₁ l₂ →
    (¬∃ (f₁ c₁ : Polynomial K), f₁.Monic ∧ f₁.natDegree ≤ L ∧ (c₁ = 0 ∨ c₁.natDegree < f₁.natDegree) ∧
      ∃ (seq : ℕ → K), (∀ k : ℕ, c₁.coeff k = ∑ j : Fin (L + 1), if j.1 ≤ k then f₁.coeff j.1 * seq (k - j.1) else 0) ∧
        (∀ r : ℕ, (hr : r < y - L) → ξ ⟨r, by omega⟩ = seq r)) →
    let Hmap : (Fin l₁ → K) →ₗ[K] (Fin l₂ → K) :=
      { toFun := fun u j => ∑ i : Fin l₁, u i * ξ ⟨i.1 + j.1, by have := i.isLt; have := j.isLt; omega⟩,
        map_add' := fun u v => by ext j; simp [add_mul, Finset.sum_add_distrib],
        map_smul' := fun c u => by ext j; simp [mul_assoc, Finset.mul_sum] };
    L < Module.finrank K (LinearMap.range Hmap)) ∧
  (∀ (K : Type) [Field K] (y : ℕ) (D : Polynomial K) (B : Matrix (Fin 2) (Fin 2) (Polynomial K)),
    D.Monic → 1 ≤ y → B.det = D →
    ∀ x₁ x₂ : Polynomial K × Polynomial K,
      let mulVec2 : (Polynomial K × Polynomial K) → Polynomial K × Polynomial K :=
        fun x => (B 0 0 * x.1 + B 0 1 * x.2, B 1 0 * x.1 + B 1 1 * x.2);
      let z₁ := mulVec2 x₁;
      let z₂ := mulVec2 x₂;
      (z₁.1 * z₂.2 - z₁.2 * z₂.1) = D * (x₁.1 * x₂.2 - x₁.2 * x₂.1))
)) := by
  classical
  intro h
  have h1 := h.1 (ZMod 3) 4 1 2 3 (fun i => if i.1 = 0 then 1 else 0)
    (by decide) (by decide) (by decide)
  have hno : ¬∃ (f₁ c₁ : Polynomial (ZMod 3)), f₁.Monic ∧ f₁.natDegree ≤ 1 ∧
      (c₁ = 0 ∨ c₁.natDegree < f₁.natDegree) ∧
      ∃ (seq : ℕ → ZMod 3),
        (∀ k : ℕ, c₁.coeff k = ∑ j : Fin 2, if j.1 ≤ k then f₁.coeff j.1 * seq (k - j.1) else 0) ∧
        (∀ r : ℕ, (hr : r < 4 - 1) → (if (⟨r, by omega⟩ : Fin 4).1 = 0 then (1 : ZMod 3) else 0) = seq r) := by
    rintro ⟨f₁, c₁, hf₁m, hf₁d, hc₁, seq, hseq, hξ⟩
    have hs0 : seq 0 = 1 := by simpa using (hξ 0 (by omega)).symm
    have hs1 : seq 1 = 0 := by simpa using (hξ 1 (by omega)).symm
    have hcases : f₁.natDegree = 0 ∨ f₁.natDegree = 1 := by omega
    rcases hcases with hd0 | hd1
    · have hc0 : c₁ = 0 := by
        rcases hc₁ with rfl | hlt
        · rfl
        · omega
      have hf0 : f₁.coeff 0 = 1 := by
        simpa [hd0] using hf₁m.coeff_natDegree
      have hk := hseq 0
      simp [hc0, hf0, hs0] at hk
    · have hc1_0 : c₁.coeff 1 = 0 := by
        rcases hc₁ with rfl | hlt
        · simp
        · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      have hf1 : f₁.coeff 1 = 1 := by
        simpa [hd1] using hf₁m.coeff_natDegree
      have hk := hseq 1
      simp [Fin.sum_univ_two, hc1_0, hf1, hs0, hs1] at hk
  have hrank := h1 hno
  dsimp only at hrank
  let H : (Fin 2 → ZMod 3) →ₗ[ZMod 3] (Fin 3 → ZMod 3) :=
    { toFun := fun u j => ∑ i : Fin 2, u i * (if (⟨i.1 + j.1, by have := i.isLt; have := j.isLt; omega⟩ : Fin 4).1 = 0 then (1 : ZMod 3) else 0),
      map_add' := fun u w => by ext j; fin_cases j <;> simp,
      map_smul' := fun c u => by ext j; fin_cases j <;> simp }
  change 1 < Module.finrank (ZMod 3) (LinearMap.range H) at hrank
  let v : Fin 3 → ZMod 3 := fun j => if j.1 = 0 then 1 else 0
  have hv : v ≠ 0 := by
    intro h0
    have := congr_fun h0 0
    simp [v] at this
  have hle : LinearMap.range H ≤ Submodule.span (ZMod 3) ({v} : Set (Fin 3 → ZMod 3)) := by
    rintro _ ⟨u, rfl⟩
    have heq : H u = u 0 • v := by
      ext j
      fin_cases j <;> simp [H, Fin.sum_univ_two, v]
    rw [heq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton v))
  have hfin : Module.finrank (ZMod 3) (LinearMap.range H) ≤ 1 := by
    calc Module.finrank (ZMod 3) (LinearMap.range H)
        ≤ Module.finrank (ZMod 3) (Submodule.span (ZMod 3) ({v} : Set (Fin 3 → ZMod 3))) :=
          Submodule.finrank_mono hle
      _ = 1 := finrank_span_singleton hv
  omega
