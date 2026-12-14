import Mathlib

/- Uses Finset.erdos_ko_rado from Mathlib.Combinatorics.SetFamily.KruskalKatona,
   pinned Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842. -/

theorem Conjectures.Goldbach.ErdosKoRado1961IntersectingFamilies : (letI := Classical.propDecidable;
∀ (n k : ℕ) (F : Finset (Finset (Fin n))),
  1 ≤ k → 2 * k ≤ n →
  (∀ A ∈ F, A.card = k) →
  (∀ A ∈ F, ∀ B ∈ F, (A ∩ B).Nonempty) →
  F.card ≤ Nat.choose (n - 1) (k - 1)) := by
  intro n k F hk hnk hs hi
  letI : DecidableEq (Fin n) := Classical.decEq _
  have hinter : (F : Set (Finset (Fin n))).Intersecting := by
    intro A hA B hB hdis
    exact (Finset.not_disjoint_iff_nonempty_inter.mpr (hi A hA B hB)) hdis
  have hsize : (F : Set (Finset (Fin n))).Sized k := by
    intro A hA
    exact hs A hA
  exact Finset.erdos_ko_rado hinter hsize (by omega)
