import Mathlib

theorem Conjectures.Goldbach.AlpogeProbeOrbitAnnihilator : (by
  classical
  exact
    ∀ N : ℕ,
    let S := (Finset.range (N+1)).filter fun x => 2*x ≤ N ∧ x.Prime ∧ (N-x).Prime
    let u : ℕ → ℝ := fun x => (x:ℝ)*((N:ℝ)-x)
    let M : ℕ → ℝ := fun j => ∑ x ∈ S, (u x)^j
    (∀ P : Polynomial ℝ, P ≠ 0 → (∀ a ∈ S, P.eval (u a) = 0) → S.card ≤ P.natDegree)) := by
  classical
  intro N S u _ P hP hzero
  have hinj : Set.InjOn u (S : Set ℕ) := by
    intro x hx y hy hxy
    simp only [Finset.mem_coe, S, Finset.mem_filter] at hx hy
    have hdiff : ((y : ℝ) - (x : ℝ)) * ((N : ℝ) - (x : ℝ) - (y : ℝ)) = 0 := by
      dsimp only [u] at hxy; linarith
    rcases mul_eq_zero.mp hdiff with h1 | h2
    · have : (y : ℝ) = (x : ℝ) := sub_eq_zero.mp h1
      exact_mod_cast this.symm
    · have hle1 : (2 * x : ℝ) ≤ (N : ℝ) := by exact_mod_cast hx.2.1
      have hle2 : (2 * y : ℝ) ≤ (N : ℝ) := by exact_mod_cast hy.2.1
      have : (x : ℝ) = (y : ℝ) := by linarith
      exact_mod_cast this
  have hcard : (S.image u).card = S.card := Finset.card_image_of_injOn hinj
  have hsub : S.image u ⊆ P.roots.toFinset := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨a, ha, rfl⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP]
    exact hzero a ha
  calc S.card = (S.image u).card := hcard.symm
    _ ≤ P.roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ P.roots.card := Multiset.toFinset_card_le P.roots
    _ ≤ P.natDegree := Polynomial.card_roots' P
