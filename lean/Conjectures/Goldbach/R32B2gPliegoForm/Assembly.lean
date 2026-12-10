import Mathlib

/-!
From finite horizons to an infinite set (P9, compactness part).

If for every horizon `L` there is a finite set `B L` which is `B₂[g]`, represents every
`n ∈ [N, L]` and has density at least `c₀ x^θ` for `x ∈ [X, L]`, then a pointwise limit of a
subsequence of the `B L` (compactness of `ℕ → Bool`) has all three properties for all `n`, `x`.
-/

namespace PliegoAssembly

open Finset Filter Topology

theorem exists_limit (B : ℕ → Finset ℕ) :
    ∃ a : ℕ → Bool, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ M : ℕ, ∀ᶠ k in atTop, ∀ i ∈ Icc 0 M, (decide (i ∈ B (φ k))) = a i := by
  classical
  let f : ℕ → (ℕ → Bool) := fun L i => decide (i ∈ B L)
  obtain ⟨a, -, φ, hφ, hlim⟩ := (isCompact_univ (X := ℕ → Bool)).tendsto_subseq
    (x := f) (fun _ => Set.mem_univ _)
  refine ⟨a, φ, hφ, ?_⟩
  intro M
  rw [tendsto_pi_nhds] at hlim
  rw [Filter.eventually_all_finset]
  intro i _
  have := hlim i
  rw [nhds_discrete, tendsto_pure] at this
  exact this

theorem assemble (ε θ : ℝ) (g : ℕ) (c0 : ℝ) (hc0 : 0 < c0) (N X : ℕ) (B : ℕ → Finset ℕ)
    (h1 : ∀ L m, ((Icc 0 m ×ˢ Icc 0 m).filter
        (fun x : ℕ × ℕ => x.1 ≤ x.2 ∧ x.1 ∈ B L ∧ x.2 ∈ B L ∧ x.1 + x.2 = m)).card ≤ g)
    (h2 : ∀ L n, N ≤ n → n ≤ L → ∃ a₁ a₂ a₃ : ℕ, a₁ ∈ B L ∧ a₂ ∈ B L ∧ a₃ ∈ B L ∧
        n = a₁ + a₂ + a₃ ∧ (a₃ : ℝ) ≤ (n : ℝ) ^ ε)
    (h3 : ∀ L x, X ≤ x → x ≤ L → 1 ≤ x →
        c0 * (x : ℝ) ^ θ ≤ (((Icc 1 x).filter (fun y => y ∈ B L)).card : ℝ)) :
    ∃ A : Set ℕ,
      (∀ m : ℕ, ∀ inst : DecidablePred (fun x : ℕ × ℕ => x.1 ≤ x.2 ∧ x.1 ∈ A ∧ x.2 ∈ A ∧ x.1 + x.2 = m),
        (@Finset.filter _ (fun x : ℕ × ℕ => x.1 ≤ x.2 ∧ x.1 ∈ A ∧ x.2 ∈ A ∧ x.1 + x.2 = m) inst
          (Icc 0 m ×ˢ Icc 0 m)).card ≤ g) ∧
      (∀ n : ℕ, N ≤ n → ∃ a₁ a₂ a₃ : ℕ, a₁ ∈ A ∧ a₂ ∈ A ∧ a₃ ∈ A ∧
        n = a₁ + a₂ + a₃ ∧ (a₃ : ℝ) ≤ (n : ℝ) ^ ε) ∧
      (∀ x : ℕ, X ≤ x → 1 ≤ x → ∀ inst : DecidablePred (fun y : ℕ => y ∈ A),
        c0 * (x : ℝ) ^ θ ≤ ((@Finset.filter _ (fun y : ℕ => y ∈ A) inst (Icc 1 x)).card : ℝ)) := by
  classical
  obtain ⟨a, φ, hφ, hev⟩ := exists_limit B
  let A : Set ℕ := {i | a i = true}
  have hφk : ∀ k, k ≤ φ k := hφ.id_le
  -- agreement on an initial segment for some large index
  have hagree : ∀ M L0 : ℕ, ∃ k, L0 ≤ φ k ∧ ∀ i, i ≤ M → (i ∈ B (φ k) ↔ i ∈ A) := by
    intro M L0
    obtain ⟨k0, hk0⟩ := Filter.eventually_atTop.mp (hev M)
    refine ⟨max k0 L0, (le_max_right _ _).trans (hφk _), ?_⟩
    intro i hi
    have := hk0 (max k0 L0) (le_max_left _ _) i (Finset.mem_Icc.mpr ⟨Nat.zero_le _, hi⟩)
    simp only [A, Set.mem_setOf_eq]
    rw [← this]; simp
  refine ⟨A, ?_, ?_, ?_⟩
  · intro m inst
    obtain ⟨k, -, hk⟩ := hagree m 0
    refine le_of_eq_of_le ?_ (h1 (φ k) m)
    congr 1
    apply Finset.filter_congr
    intro x hx
    rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hx
    rw [hk x.1 hx.1.2, hk x.2 hx.2.2]
  · intro n hn
    obtain ⟨k, hkL, hk⟩ := hagree n n
    obtain ⟨a₁, a₂, a₃, h1', h2', h3', he, hle⟩ := h2 (φ k) n hn hkL
    refine ⟨a₁, a₂, a₃, (hk a₁ (by omega)).mp h1', (hk a₂ (by omega)).mp h2',
      (hk a₃ (by omega)).mp h3', he, hle⟩
  · intro x hx hx1 inst
    obtain ⟨k, hkL, hk⟩ := hagree x x
    refine (h3 (φ k) x hx hkL hx1).trans (le_of_eq ?_)
    congr 2
    apply Finset.filter_congr
    intro y hy
    rw [Finset.mem_Icc] at hy
    exact hk y hy.2

end PliegoAssembly
