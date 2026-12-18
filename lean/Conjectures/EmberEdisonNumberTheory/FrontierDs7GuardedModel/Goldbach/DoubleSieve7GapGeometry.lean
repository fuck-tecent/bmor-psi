import Conjectures.EmberEdisonNumberTheory.FrontierDs6GuardInput.Goldbach.DoubleSieve6PiecesColumns
import Conjectures.EmberEdisonNumberTheory.FrontierDs7PieceGridGeometry.Goldbach.DoubleSieve7PieceBins
import Conjectures.EmberEdisonNumberTheory.FrontierDs6GuardInput.Goldbach.DoubleSieve6ProfilesScore

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.DoubleSieve7GapGeometry (Migrated snapshot after v0.2.0).
Adapted for Goldbach Proofs.
-/

/-! Geometry grids retain the score walls and permit the DS6 profile lemmas.
The actual table is evaluated on its own grid. -/

namespace Goldbach.DS7

open Finset DS6
open DS6.Finite
open DS5Score (Lanes)
open scoped Classical

noncomputable section

private theorem binCode_eq (g : Grid) (below : ℕ → Bool) (walls : List ℕ) (u : ℝ)
    (h : ∀ b ∈ walls, below b = true ↔ g.denominator * u < (b : ℝ)) :
    binCode below walls = g.bin walls u := by
  rw [DS6.Pieces.bin_eq_filter, binCode]
  apply congrArg List.length
  apply List.filter_congr
  intro b hb
  apply Bool.eq_iff_iff.mpr
  have he := h b hb
  cases h : below b <;> simp_all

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

private theorem wall_singleton {k : ℕ} (g : Grid) (i : Fin k) {b : ℕ}
    (hb : b ∈ g.shortLimit :: g.primeKnots) : ({i}, b) ∈ g.wallTests k := by
  exact mem_union_right _ (mem_image.mpr ⟨(i, b), mem_product.mpr ⟨mem_univ _, List.mem_toFinset.mpr hb⟩, rfl⟩)

private theorem wall_proper {k : ℕ} (g : Grid) (S : Finset (Fin k)) (hS : S ∈ DS5Plan.properGroups)
    {b : ℕ} (hb : b ∈ g.groupKnots) : (S, b) ∈ g.wallTests k :=
  mem_union_left _ (mem_product.mpr ⟨hS, List.mem_toFinset.mpr hb⟩)

private def toNatTable (D : Table) : Finite.NatTable :=
  ⟨D.scale, D.entries.map fun (key, z) => (key, ⟨z.toNat, (-z).toNat⟩)⟩

private theorem toNatTable_table (D : Table) : (toNatTable D).table = D := by
  have hz (z : ℤ) : (z.toNat : ℤ) - ((-z).toNat : ℤ) = z := by omega
  cases D
  simp only [toNatTable, Finite.NatTable.table, List.map_map, Function.comp_def, DS5Score.Lanes.value, hz]
  simp

private def tagBelow {k : ℕ} (g : Grid) (tag : g.Wall k → Bool)
    (S : Finset (Fin k)) (b : ℕ) : Bool :=
  if h : (S, b) ∈ g.wallTests k then tag ⟨(S, b), h⟩ else false

private theorem tag_comparisons {k : ℕ} (g : Grid) (u : Fin k → ℝ) :
    Finite.Comparisons g (tagBelow g (g.chamberTag u)) u := by
  refine ⟨fun i b hb => ?_, fun S hS b hb => ?_⟩
  · simp [tagBelow, Grid.chamberTag, wall_singleton g i hb]
  · simp [tagBelow, Grid.chamberTag, wall_proper g S hS hb]

private theorem eval_score_of_walls {k : ℕ} (g : DS6.Grid)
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
    rw [(DS6.Pieces.bin_mono g _).map_min, (DS6.Pieces.bin_mono g _).map_max]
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


/-- A short gate above roughness is moved into the list of singleton walls.
The original roughness remains the first knot. -/
def geometryGrid (g : DS6.Grid) (z : ℕ) : DS6.Grid :=
  { g with
    shortLimit := min z g.rough
    primeKnots := g.rough :: ((insert z g.primeKnots.toFinset).filter (g.rough < ·)).sort }

private theorem rough_le_of_prime {g : DS6.Grid} {t : ℚ} (hg : Grid.Valid g t)
    {b : ℕ} (hb : b ∈ g.primeKnots) : g.rough ≤ b := by
  cases h : g.primeKnots with
  | nil => simp [h] at hb
  | cons a l =>
    have ha : a = g.rough := by simpa [h] using hg.first_prime
    have horder := List.pairwise_cons.mp (h ▸ hg.prime_order)
    rw [h, List.mem_cons] at hb
    rcases hb with rfl | hb
    · exact ha.ge
    · exact ha.ge.trans (horder.1 _ hb).le

theorem short_le_denominator {g : DS6.Grid} {t : ℚ} (hg : Grid.Valid g t) :
    g.shortLimit ≤ g.denominator := by
  have h : (0 : ℚ) < g.denominator := by exact_mod_cast hg.denominator_pos
  have hs := (div_le_iff₀ h).mp (hg.short.trans (by norm_num : (1 / 4 : ℚ) ≤ 1))
  exact_mod_cast (by simpa using hs : (g.shortLimit : ℚ) ≤ g.denominator)

theorem geometryGrid_valid {g : DS6.Grid} {t : ℚ} (hg : Grid.Valid g t)
    (ht : t ≤ 1 / 6) {z : ℕ} (hz : z ≤ g.denominator) : (geometryGrid g z).Valid t := by
  have hcut : ((min z g.rough : ℕ) : ℚ) / g.denominator ≤ 1 / 8 + t / 4 :=
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr (min_le_right _ _)) (by positivity)).trans
      (typeIGrid_valid hg ht).short
  refine ⟨hg.denominator_pos, hg.exponent_eq, hg.typeI, hcut, ?_, hg.group_order,
    hg.aggregate_order, hg.side_order, rfl, ?_, hg.typeI_wall, Or.inl (min_le_right _ _),
    hg.aggregate_walls, hg.side_walls⟩
  · let S := (insert z g.primeKnots.toFinset).filter (g.rough < ·)
    change (g.rough :: S.sort).Pairwise (· < ·)
    exact List.pairwise_cons.mpr
      ⟨fun b hb => (mem_filter.mp ((Finset.mem_sort (· ≤ ·)).mp hb)).2,
        (Finset.pairwise_sort S (· ≤ ·)).sortedLE.sortedLT_of_nodup (Finset.sort_nodup _ _) |>.pairwise⟩
  · intro b hb
    change b ∈ (g.rough :: _) ++ g.groupKnots at hb
    rcases List.mem_append.mp hb with hp | hGroup
    · rcases List.mem_cons.mp hp with rfl | hp
      · have hr : g.rough ∈ g.primeKnots := by
          cases hp : g.primeKnots with
          | nil => have h := hg.first_prime; simp [hp] at h
          | cons a l => simp [show a = g.rough by simpa [hp] using hg.first_prime]
        exact hg.knots_le _ (List.mem_append_left _ hr)
      · rcases mem_insert.mp (mem_filter.mp ((Finset.mem_sort (· ≤ ·)).mp hp)).1 with rfl | hp
        · exact hz
        · exact hg.knots_le _ (List.mem_append_left _ (List.mem_toFinset.mp hp))
    · exact hg.knots_le _ (List.mem_append_right _ hGroup)

theorem geometryGrid_prime_mem {g : DS6.Grid} {t : ℚ} (hg : Grid.Valid g t) (z : ℕ)
    {b : ℕ} (hb : b ∈ g.primeKnots) : b ∈ (geometryGrid g z).primeKnots := by
  rcases (rough_le_of_prime hg hb).eq_or_lt with he | hl
  · exact List.mem_cons.mpr (Or.inl he.symm)
  · exact List.mem_cons_of_mem _ ((Finset.mem_sort (· ≤ ·)).mpr
      (mem_filter.mpr ⟨mem_insert_of_mem (List.mem_toFinset.mpr hb), hl⟩))

theorem geometryGrid_singleton_mem (g : DS6.Grid) (z : ℕ) :
    z ∈ (geometryGrid g z).shortLimit :: (geometryGrid g z).primeKnots := by
  by_cases h : z ≤ g.rough
  · simp [geometryGrid, min_eq_left h]
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ((Finset.mem_sort (· ≤ ·)).mpr
      (mem_filter.mpr ⟨mem_insert_self _ _, lt_of_not_ge h⟩)))

theorem geometryGrid_openType {g : DS6.Grid} {t : ℚ} (hg : Grid.Valid g t)
    {u : RoughType} (hu : (geometryGrid g g.shortLimit).openType u) : g.openType u := by
  cases u with
  | prime => trivial
  | composite k v =>
    rcases hu with ⟨hk, hm, hs, hr, hp, hG⟩
    refine ⟨hk, hm, hs, hr, fun i b hb => hp i b ?_, hG⟩
    rcases List.mem_cons.mp hb with rfl | hb
    · exact geometryGrid_singleton_mem _ _
    · exact List.mem_cons_of_mem _ (geometryGrid_prime_mem hg _ hb)

private theorem table_chamberScore_of_gate {g : DS6.Grid} {t : ℚ} (hg : Grid.Valid g t)
    (z : ℕ) (D : Table) :
    ChamberScore (geometryGrid g z) (D.score { g with shortLimit := z }) := by
  intro k u v hTag
  let a : DS6.Grid := {g with shortLimit := z}
  let G := geometryGrid g z
  let b := tagBelow G (G.chamberTag u)
  have hu := tag_comparisons G u
  have hv := tag_comparisons G v
  rw [← hTag] at hv
  have transfer (w : Fin k → ℝ) (h : Comparisons G b w) : Comparisons a b w := by
    refine ⟨fun i c hc => h.singleton i c ?_, fun S hS c hc => h.proper S hS c hc⟩
    rcases List.mem_cons.mp hc with rfl | hc
    · exact geometryGrid_singleton_mem _ _
    · exact List.mem_cons_of_mem _ (geometryGrid_prime_mem hg _ hc)
  have hU := eval_score_of_walls a hg.typeI_wall hg.aggregate_walls hg.side_walls (toNatTable D) b u
    (transfer u hu)
  have hV := eval_score_of_walls a hg.typeI_wall hg.aggregate_walls hg.side_walls (toNatTable D) b v
    (transfer v hv)
  rw [toNatTable_table] at hU hV
  exact hU.symm.trans hV

theorem table_chamberScore {g : DS6.Grid} {t : ℚ} (hg : Grid.Valid g t) (D : Table) :
    ChamberScore (geometryGrid g g.shortLimit) (D.score g) := by
  cases g
  exact table_chamberScore_of_gate hg _ D

def trimGeometry (N : ℕ) (g : DS6.Grid) : DS6.Grid :=
  geometryGrid (scaleGrid N g) (trimGrid N g).shortLimit

theorem trimGeometry_valid {N : ℕ} (hN : 0 < N) {g : DS6.Grid} {t : ℚ}
    (hg : Grid.Valid g t) (ht : t ≤ 1 / 6) : (trimGeometry N g).Valid t := by
  have hS := scaleGrid_valid hN hg
  exact geometryGrid_valid hS ht ((Nat.sub_le _ _).trans (short_le_denominator hS))

theorem trimGrid_chamberScore {N : ℕ} (hN : 0 < N) {g : DS6.Grid} {t : ℚ}
    (hg : Grid.Valid g t) (D : Table) :
    ChamberScore (trimGeometry N g) (D.score (trimGrid N g)) :=
  table_chamberScore_of_gate (scaleGrid_valid hN hg) _ D

end

end Goldbach.DS7
