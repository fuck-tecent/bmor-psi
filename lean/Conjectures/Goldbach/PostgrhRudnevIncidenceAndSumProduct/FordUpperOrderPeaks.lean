import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Finset.Max
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod

namespace Conjectures.Goldbach.Ford.Order

open Finset Real MeasureTheory

noncomputable def height {k : ℕ} (v : ℕ) (x : Fin k → ℝ) (j : Fin (v+1)) : ℤ :=
  ((univ.filter (fun i => (v:ℝ) * x i ≤ j.val)).card : ℤ) - j.val

noncomputable def topLevel {v : ℕ} (h : Fin (v+1) → ℤ) : ℤ :=
  (univ.image h).max' (by simp)

noncomputable def lastAt {v : ℕ} (h : Fin (v+1) → ℤ) (a : ℤ) : Fin (v+1) :=
  let S := univ.filter (fun j => h j = a)
  if hs : S.Nonempty then S.max' hs else 0

noncomputable def peak {v : ℕ} (h : Fin (v+1) → ℤ) := lastAt h (topLevel h)

theorem le_top {v : ℕ} (h : Fin (v+1) → ℤ) (i : Fin (v+1)) : h i ≤ topLevel h :=
  le_max' _ _ (mem_image_of_mem _ (mem_univ _))

theorem top_attained {v : ℕ} (h : Fin (v+1) → ℤ) : ∃ i, h i = topLevel h := by
  obtain ⟨i, _, hi⟩ := mem_image.mp (max'_mem (univ.image h) (by simp))
  exact ⟨i,hi⟩

theorem lastAt_spec {v : ℕ} (h : Fin (v+1) → ℤ) {a : ℤ} {i : Fin (v+1)} (hi : h i = a) :
    h (lastAt h a) = a ∧ i ≤ lastAt h a := by
  let S := univ.filter (fun j => h j = a)
  have hm : i ∈ S := mem_filter.mpr ⟨mem_univ _, hi⟩
  have hs : S.Nonempty := ⟨i,hm⟩
  change h (if hh : S.Nonempty then S.max' hh else 0) = a ∧ _
  simp only [hs, ↓reduceDIte]
  refine ⟨(mem_filter.mp (max'_mem S hs)).2, ?_⟩
  change i ≤ (if hh : S.Nonempty then S.max' hh else 0)
  simp only [hs, ↓reduceDIte]
  exact le_max' S i hm

theorem peak_spec {v : ℕ} (h : Fin (v+1) → ℤ) : h (peak h) = topLevel h := by
  obtain ⟨_, hi⟩ := top_attained h
  exact (lastAt_spec h hi).1

/-- Raising a suffix by one leaves at most two possible locations for its last maximum. -/
theorem peak_after_mark {v : ℕ} (h g : Fin (v+1) → ℤ) (t : ℝ)
    (hg : ∀ j, g j = h j + if t ≤ (j.val:ℝ) then 1 else 0) :
    peak g = peak h ∨ peak g = lastAt h (topLevel h - 1) := by
  let J := peak g
  let A := peak h
  have hJ : g J = topLevel g := peak_spec g
  have hA : h A = topLevel h := peak_spec h
  have origin : topLevel h ≤ g J := by
    have hh := hg A
    have hGA := le_top g A
    split at hh <;> omega
  have hJle := le_top h J
  by_cases hJtop : h J = topLevel h
  · left
    have hJA : J ≤ A := (lastAt_spec h hJtop).2
    have hstep : g J ≤ g A := by
      rw [hg J, hg A, hJtop, hA]
      have hj : (J.val : ℝ) ≤ A.val := by exact_mod_cast hJA
      split_ifs <;> first | omega | linarith
    have hAJ : A ≤ J := (lastAt_spec g ((le_top g A).antisymm (hJ ▸ hstep))).2
    exact le_antisymm hJA hAJ
  · right
    have hq := hg J
    have hJt : t ≤ (J.val:ℝ) := by
      by_contra hh
      simp only [hh, ↓reduceIte] at hq
      omega
    simp only [hJt, ↓reduceIte] at hq
    have hj : h J = topLevel h - 1 := by omega
    let B := lastAt h (topLevel h - 1)
    obtain ⟨hB, hjB⟩ := lastAt_spec h hj
    have hJB : J ≤ B := hjB
    have hBt : t ≤ (B.val:ℝ) := hJt.trans (by exact_mod_cast hJB)
    have hGB : g B = topLevel g := by rw [hg B]; simp only [hBt, ↓reduceIte]; rw [hB, ← hj, ← hq, hJ]
    exact le_antisymm hJB (lastAt_spec g hGB).2

end Conjectures.Goldbach.Ford.Order
