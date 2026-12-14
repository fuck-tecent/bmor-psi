import Conjectures.Cuts.Refute300048b4022f97f7b2833716.ABC124

-- The height obstruction uses OpenAI math (Apache-2.0), family 383, UniformFormsBound.
-- The incidence-basis rank gap and grid specialization are proved in the accompanying files.

theorem Conjectures.Cuts.Refute300048b4022f97f7b2833716 : ¬ (open Nat Set Finset in
let factorDifferenceSet (n : ℕ) : Set ℕ :=
  {d | ∃ a b : ℕ, n = a * b ∧ (d : ℤ) = |(a : ℤ) - b|};
∀ k ≥ 1,
    ∃ Ns : Finset ℕ,
      (∀ n ∈ Ns, 1 ≤ n) ∧
      Ns.card = k ∧
      (⋂ n ∈ Ns, factorDifferenceSet n).ncard ≥ k) := by
  obtain ⟨B,hB⟩ := SquareGrid.no_large
  intro h
  obtain ⟨Ns,hn,hnc,hd⟩ := h (B+1) (by omega)
  obtain ⟨D,hD,hf,hc⟩ := Set.exists_subset_ncard_eq hd
  rw [Set.ncard_eq_toFinset_card D hf] at hc
  let f : ℕ → ℚ := fun n => 4 * n
  let g : ℕ → ℚ := fun d => (d : ℚ)^2
  have fi : Function.Injective f := by
    intro n m e
    simp [f] at e
    exact e
  have gi : Function.Injective g := by
    intro n m e
    simp only [g] at e
    exact_mod_cast (sq_eq_sq₀ (Nat.cast_nonneg (α := ℚ) n) (Nat.cast_nonneg (α := ℚ) m)).mp e
  apply hB (Ns.image f) (hf.toFinset.image g)
  · rw [Finset.card_image_of_injective _ fi, hnc]; omega
  · rw [Finset.card_image_of_injective _ gi, hc]; omega
  intro r hr s hs
  obtain ⟨n,hn',rfl⟩ := Finset.mem_image.mp hr
  obtain ⟨d,hd',rfl⟩ := Finset.mem_image.mp hs
  obtain ⟨a,b,he,hdiff⟩ := Set.mem_iInter.mp
    (Set.mem_iInter.mp (hD (hf.mem_toFinset.mp hd')) n) hn'
  have pos : 0 < (n:ℚ) := by exact_mod_cast (hn n hn' : 0 < n)
  change 4 * (n:ℚ) + (d:ℚ)^2 ≠ 0 ∧ ∃ t : ℚ, 4 * (n:ℚ) + (d:ℚ)^2 = t^2
  refine ⟨by positivity, (a:ℚ) + b, ?_⟩
  have id : 4 * (n:ℤ) + (d:ℤ)^2 = ((a:ℤ) + b)^2 := by
    rw [he,Nat.cast_mul,hdiff,sq_abs]
    ring
  exact_mod_cast id
