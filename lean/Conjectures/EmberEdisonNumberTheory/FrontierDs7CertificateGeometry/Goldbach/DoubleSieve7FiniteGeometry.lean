import Conjectures.EmberEdisonNumberTheory.FrontierDs7CertificateGeometry.Goldbach.DoubleSieve7FiniteGridDefs
import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateD2ToD5.Goldbach.DoubleSieve6ScoreList

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.DoubleSieve7FiniteGeometry (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach.DS7

open Finset DS6
open DS6.Finite
open DS5Score (Lanes)
open scoped Classical

noncomputable section

private theorem bin_eq (g : Grid) (walls : List ℕ) (u : ℝ) :
    g.bin walls u = (walls.filter fun b : ℕ => decide ((b : ℝ) ≤ g.denominator * u)).length := by
  induction walls with
  | nil => rfl
  | cons wall rest ih =>
    change (List.filter _ ((wall : ℝ) :: (rest : List ℝ))).length = _
    by_cases h : (wall : ℝ) ≤ g.denominator * u <;> simpa [List.filter_cons, h, Grid.bin] using ih

private theorem binCode_eq (g : Grid) (below : ℕ → Bool) (walls : List ℕ) (u : ℝ)
    (h : ∀ b ∈ walls, below b = true ↔ g.denominator * u < (b : ℝ)) :
    binCode below walls = g.bin walls u := by
  rw [bin_eq, binCode]
  apply congrArg List.length
  apply List.filter_congr
  intro b hb
  apply Bool.eq_iff_iff.mpr
  have he := h b hb
  cases h : below b <;> simp_all

private theorem bin_monotone (g : Grid) (walls : List ℕ) : Monotone (g.bin walls) := by
  intro a b hab
  rw [bin_eq, bin_eq]
  induction walls with
  | nil => simp
  | cons v vs ih =>
    by_cases ha : (v : ℝ) ≤ g.denominator * a
    · have hb := ha.trans (mul_le_mul_of_nonneg_left hab (by positivity))
      simpa [List.filter_cons, ha, hb] using ih
    · by_cases hb : (v : ℝ) ≤ g.denominator * b
      · simp [ha, hb]
        exact ih.trans (Nat.le_succ _)
      · simpa [List.filter_cons, ha, hb] using ih

private theorem proper_of {k : ℕ} {s : Finset (Fin k)} (h : s.Nonempty)
    (hne : s ≠ univ) : s ∈ (DS5Plan.properGroups : Finset (Finset (Fin k))) := by
  simp [DS5Plan.properGroups, h, hne]

private theorem side_proper {k : ℕ} {i : Fin k} {s : Finset (Fin k)} (hs : s ∈ sides i) :
    s ∈ DS5Plan.properGroups ∧ univ.erase i \ s ∈ DS5Plan.properGroups := by
  have ⟨hsub, hn, hne⟩ : s ⊆ univ.erase i ∧ s.Nonempty ∧ s ≠ univ.erase i := by
    simpa [sides] using hs
  have hi : i ∉ s := fun h => (notMem_erase i univ) (hsub h)
  have hdiff : ((univ.erase i) \ s).Nonempty := by
    by_contra he
    apply hne
    apply Subset.antisymm hsub
    intro j hj
    by_contra hj'
    exact he ⟨j, mem_sdiff.mpr ⟨hj, hj'⟩⟩
  exact ⟨proper_of hn (fun eq => hi (eq ▸ mem_univ i)),
    proper_of hdiff (fun eq => notMem_erase i univ (mem_sdiff.mp (eq ▸ mem_univ i)).1)⟩

private theorem cellList_eq {k : ℕ} (s : Finset (Fin k)) (cell : Fin k → ℕ) :
    cellList s cell = (s.toList.map cell).insertionSort (· ≤ ·) := by
  classical
  have h : (((List.finRange k).filter fun i => i ∈ s) : List (Fin k)).Perm s.toList := by
    apply List.perm_of_nodup_nodup_toFinset_eq
    · exact (List.nodup_finRange k).filter _
    · exact nodup_toList s
    · ext i
      simp
  apply List.Perm.eq_of_pairwise' (r := (· ≤ ·))
  · exact List.pairwise_insertionSort _ _
  · exact List.pairwise_insertionSort _ _
  · exact (List.perm_insertionSort _ _).trans ((h.map _).trans (List.perm_insertionSort _ _).symm)

theorem eval_score_of_walls {k : ℕ} (g : DS6.Grid)
    (hTypeI : g.typeILimit ∈ g.groupKnots) (hAggregate : ∀ b ∈ g.aggregateKnots, b ∈ g.groupKnots)
    (hSide : ∀ b ∈ g.sideKnots, b ∈ g.groupKnots) (D : NatTable)
    (below : Finset (Fin k) → ℕ → Bool) (u : Fin k → ℝ) (h : Comparisons g below u) :
    ((eval g D below).value : ℝ) / (2 * D.scale) = D.table.score g (.composite k u) := by
  classical
  have hcell (i : Fin k) : binCode (below {i}) g.primeKnots - 1 = g.primeCell (u i) := by
    rw [Grid.primeCell, binCode_eq g _ _ (u i) fun b hb => h.singleton i b (List.mem_cons_of_mem _ hb)]
  have hmarked : (univ.filter fun i => below {i} g.shortLimit) =
      univ.filter (fun i => g.denominator * u i < (g.shortLimit : ℝ)) := by
    ext i
    simpa only [Finset.mem_filter, mem_univ, true_and] using h.singleton i g.shortLimit (by simp)
  let w := fun s : Finset (Fin k) => ∑ i ∈ s, u i
  have hbin (s : Finset (Fin k)) (hs : s ∈ DS5Plan.properGroups) (walls : List ℕ)
      (hw : ∀ b ∈ walls, b ∈ g.groupKnots) : binCode (below s) walls = g.bin walls (w s) :=
    binCode_eq g _ _ _ fun b hb => h.proper s hs b (hw b hb)
  have hOld : (∑ s ∈ DS5Plan.properGroups,
      (if below s g.typeILimit then
        D.coeff (.typeI (cellList s fun i => binCode (below {i}) g.primeKnots - 1)
          (if s.card = 1 ∨ g.aggregateKnots = [] then none else some (binCode (below s) g.aggregateKnots)))
        else ⟨0, 0⟩).value) =
      ∑ s ∈ DS5Plan.properGroups,
        if g.denominator * w s < (g.typeILimit : ℝ) then
          D.table.coeff (.typeI ((s.toList.map fun i => g.primeCell (u i)).insertionSort (· ≤ ·))
            (if s.card = 1 ∨ g.aggregateKnots = [] then none else some (g.bin g.aggregateKnots (w s))))
        else 0 := by
    apply sum_congr rfl
    intro s hs
    rw [hbin s hs _ hAggregate]
    have hp := h.proper s hs _ hTypeI
    change _ ↔ g.denominator * w s < (g.typeILimit : ℝ) at hp
    by_cases ha : below s g.typeILimit = true
    · simp [ha, hp.mp ha, hcell, cellList_eq]
    · simp [ha, mt hp.mpr ha, Lanes.value]
  let splitValue := fun (i : Fin k) (s : Finset (Fin k)) =>
    let a := w s
    let b := w (univ.erase i \ s)
    D.table.coeff (.split (g.primeCell (u i)) (g.bin g.sideKnots (min a b)) none) +
      D.table.coeff (.split (g.primeCell (u i)) (g.bin g.sideKnots (min a b))
        (some (g.bin g.sideKnots (max a b))))
  have hSplit (i : Fin k) (s : Finset (Fin k)) (hs : s ∈ sides i) :
      (splitTerm g D below (binCode (below {i}) g.primeKnots - 1) i s).value = splitValue i s := by
    simp only [splitTerm, splitValue, Lanes.value_add, hcell, coeff_value]
    rw [hbin s (side_proper hs).1 _ hSide, hbin _ (side_proper hs).2 _ hSide]
    rw [(bin_monotone g _).map_min, (bin_monotone g _).map_max]
  have hSplits : (∑ i ∈ univ.filter (fun i => g.denominator * u i < (g.shortLimit : ℝ)),
      ∑ s ∈ sides i, (splitTerm g D below (binCode (below {i}) g.primeKnots - 1) i s).value) =
      ∑ i ∈ univ.filter (fun i => g.denominator * u i < (g.shortLimit : ℝ)),
        ∑ s ∈ sides i, splitValue i s :=
    sum_congr rfl fun i _ => sum_congr rfl fun s hs => hSplit i s hs
  simp only [eval, Table.score, show D.table.scale = D.scale from rfl, Lanes.value_add, Lanes.value_scale,
    sumLanes_value, hmarked]
  rw [hOld, hSplits]
  simp only [hcell, coeff_value, sides, splitValue, w]
  push_cast
  ring

end
end Goldbach.DS7

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

theorem openType_typeIGrid {g : DS6.Grid} {t : ℚ} (hg : DS7.Grid.Valid g t)
    {x : RoughType} (hx : g.openType x) : (typeIGrid g).openType x := by
  cases x with
  | prime => trivial
  | composite k u =>
    have hrough : g.rough ∈ g.primeKnots := by
      have h := hg.first_prime
      cases hp : g.primeKnots with
      | nil => simp [hp] at h
      | cons a l => simp_all
    obtain ⟨hk, hm, hs, hr, hP, hG⟩ := hx
    refine ⟨hk, hm, hs, hr, fun i b hb => hP i b ?_, hG⟩
    simp only [typeIGrid, List.mem_cons] at hb ⊢
    exact Or.inr (hb.elim (fun h => h ▸ hrough) id)

theorem pointScore_sound {g : DS6.Grid} {t : ℚ} (hg : DS7.Grid.Valid g t)
    (hShort : g.shortLimit ∈ g.primeKnots) (D : NatTable) {k : ℕ}
    (p : Point k) (u : Fin k → ℝ) (h : Comparisons (typeIGrid g) p.below u) :
    ((evalPoint g D p).value : ℝ) / (2 * D.scale) = D.table.score g (.composite k u) := by
  rw [evalPoint_eq]
  apply eval_score_of_walls g hg.typeI_wall hg.aggregate_walls hg.side_walls
  refine ⟨fun i b hb => h.singleton i b ?_, fun s hs b hb => h.proper s hs b hb⟩
  rcases List.mem_cons.mp hb with rfl | hb
  · exact List.mem_cons_of_mem _ hShort
  · exact List.mem_cons_of_mem _ hb

end Goldbach.DS7.Finite
