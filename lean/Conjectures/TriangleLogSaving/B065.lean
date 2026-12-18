import Mathlib.Topology.Sequences
import Mathlib.Topology.Instances.Discrete

open Filter Topology

theorem Conjectures.TriangleLogSaving.B065 :
∀ (Pseq : ℕ → ℕ → Bool),
  ∃ (φ : ℕ → ℕ) (P : ℕ → Bool),
    StrictMono φ ∧
    ∀ m : ℕ, ∃ K : ℕ, ∀ k : ℕ, K ≤ k → ∀ n : ℕ, n ≤ m → Pseq (φ k) n = P n := by
  intro Pseq
  obtain ⟨P, φ, hφ, h⟩ := CompactSpace.tendsto_subseq Pseq
  refine ⟨φ, P, hφ, ?_⟩
  intro m
  have he : ∀ n : ℕ, ∀ᶠ k in atTop, Pseq (φ k) n = P n := by
    intro n
    exact (tendsto_pi_nhds.mp h n).eventually (show ∀ᶠ b in 𝓝 (P n), b = P n by simp [nhds_discrete])
  have hall : ∀ᶠ k in atTop, ∀ n : ℕ, n ≤ m → Pseq (φ k) n = P n :=
    (Set.finite_Iic m).eventually_all.mpr fun n _ => he n
  exact eventually_atTop.1 hall
