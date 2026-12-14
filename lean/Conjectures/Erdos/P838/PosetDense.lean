import Conjectures.Erdos.P838.PosetPartition
import Conjectures.Erdos.P838.PosetEntropy

noncomputable section
open Finset
open scoped Classical BigOperators

namespace Erdos838.Poset

variable {α : Type*}

def cellAt (s : Finset α) (π u v : α → ℝ) (m : ℕ) : α → ℕ × ℕ :=
  cell (midrank s π u) (midrank s π v) (gridBin m) (gridBin m)

def cellSet (s : Finset α) (π u v : α → ℝ) (m : ℕ) : Finset (ℕ × ℕ) :=
  s.image (cellAt s π u v m)

def labelOrder (s : Finset α) (π u v : α → ℝ) (m : ℕ) : α → α → Prop :=
  crossReversal (midrank s π u) (midrank s π v) (cellAt s π u v m)

structure DenseTest (s : Finset α) (π u v : α → ℝ) (m : ℕ) where
  cellWeight : ℕ × ℕ → ℝ
  cellChain : Finset (ℕ × ℕ) → ℝ
  labelWeight : α → ℝ
  labelChain : Finset α → ℝ
  cellLaw : OptimalLaw (cellSet s π u v m) cellOrder (pushLaw s π (cellAt s π u v m)) cellWeight cellChain
  labelLaw : OptimalLaw s (labelOrder s π u v m) π labelWeight labelChain

namespace DenseTest

variable {s : Finset α} {π u v : α → ℝ} {m : ℕ}

theorem nonempty (hπ : IsLaw s π) : Nonempty (DenseTest s π u v m) := by
  obtain ⟨a, q, ha⟩ := exists_optimalLaw (R := cellOrder) (hπ.project (cellAt s π u v m))
  obtain ⟨b, r, hb⟩ := exists_optimalLaw (R := labelOrder s π u v m) hπ
  have he : @Finset.image α (ℕ × ℕ) (Classical.decEq _) (cellAt s π u v m) s = cellSet s π u v m := by
    unfold cellSet
    ext j
    simp
  rw [he] at ha
  exact ⟨⟨a, q, b, r, ha, hb⟩⟩

def cellLeft (D : DenseTest s π u v m) : ℕ × ℕ → ℝ :=
  left (cellSet s π u v m) cellOrder D.cellWeight

def labelLeft (D : DenseTest s π u v m) : α → ℝ :=
  left s (labelOrder s π u v m) D.labelWeight

def cellCost (D : DenseTest s π u v m) : ℝ :=
  cost (cellSet s π u v m) (pushLaw s π (cellAt s π u v m)) D.cellWeight

def labelCost (D : DenseTest s π u v m) : ℝ := cost s π D.labelWeight

def cuts (D : DenseTest s π u v m) : Finset ℝ :=
  observationCuts (cellSet s π u v m) s D.cellLeft D.cellWeight D.labelLeft D.labelWeight

def symbol (D : DenseTest s π u v m) (y : ℝ) (i : α) : ℕ :=
  correctionSymbol (R := labelOrder s π u v m) s D.labelLeft D.labelWeight y i

def cellDensity (D : DenseTest s π u v m) (y : ℝ) (i : α) : ℝ :=
  let c := cellAt s π u v m i
  if y ∈ Set.Ico (D.cellLeft c) (D.cellLeft c + D.cellWeight c) then (D.cellWeight c)⁻¹ else 0

def symbolDensity (D : DenseTest s π u v m) (y : ℝ) (e : ℕ) : ℝ :=
  ∑ i ∈ s, if D.symbol y i = e then π i * D.cellDensity y i else 0

theorem cell_mem {i : α} (hi : i ∈ s) : cellAt s π u v m i ∈ cellSet s π u v m :=
  Finset.mem_image_of_mem _ hi

theorem labelIrrefl : StrictOn s (labelOrder s π u v m) :=
  crossReversal_strict (gridBin_monotone m) (gridBin_monotone m)

theorem cell_right_le {c : ℕ × ℕ} (D : DenseTest s π u v m) (hc : c ∈ cellSet s π u v m) :
    D.cellLeft c + D.cellWeight c ≤ 1 :=
  right_le_one (cellOrder_strict _) D.cellLaw.feasible hc

theorem label_right_le {i : α} (D : DenseTest s π u v m) (hi : i ∈ s) :
    D.labelLeft i + D.labelWeight i ≤ 1 :=
  right_le_one labelIrrefl D.labelLaw.feasible hi

theorem uniform (D : DenseTest s π u v m) {y : ℝ} (hy : y ∈ Set.Ico (0 : ℝ) 1) :
    ∑ i ∈ s, π i * D.cellDensity y i = 1 := by
  have hc := D.cellLaw.uniform (fun c hc => ⟨left_nonneg c, D.cell_right_le hc⟩)
    (fun _ hi _ hj h => right_le_left (cellOrder_strict _) hi hj h) hy
  let f := cellAt s π u v m
  let g : ℕ × ℕ → ℝ := fun c =>
    if y ∈ Set.Ico (D.cellLeft c) (D.cellLeft c + D.cellWeight c) then (D.cellWeight c)⁻¹ else 0
  change ∑ i ∈ s, π i * g (f i) = 1
  rw [← sum_pushLaw_mul]
  have he : @Finset.image α (ℕ × ℕ) (Classical.decEq _) f s = cellSet s π u v m := by
    unfold cellSet
    ext j
    simp [f]
  rw [he, ← hc]
  refine Finset.sum_congr rfl fun c _ => ?_
  change pushLaw s π f c * g c =
    (if y ∈ Set.Ico (D.cellLeft c) (D.cellLeft c + D.cellWeight c) then pushLaw s π f c / D.cellWeight c else 0)
  unfold g
  split_ifs <;> simp only [div_eq_mul_inv, mul_zero]

theorem reversed_same_symbol_same_cell (D : DenseTest s π u v m) (hπ : IsLaw s π)
    {i j : α} (hi : i ∈ s) (hj : j ∈ s) (hrev : reversal u v i j) {y : ℝ}
    (he : D.symbol y i = D.symbol y j) : cellAt s π u v m i = cellAt s π u v m j := by
  by_contra hn
  have h : labelOrder s π u v m i j :=
    ⟨⟨midrank_lt_of_lt hπ hi hj hrev.1, midrank_lt_of_lt hπ hj hi hrev.2⟩, hn⟩
  apply correctionSymbol_separates y labelIrrefl (fun _ hx _ hz h => right_le_left labelIrrefl hx hz h) hi hj h
  exact he

theorem cellDensity_atom (D : DenseTest s π u v m) {k : ℕ} (hk : k ∈ cutAtoms D.cuts)
    {t : ℝ} (ht : t ∈ Set.Ico (cutValue D.cuts k) (cutValue D.cuts (k + 1)))
    {i : α} (hi : i ∈ s) : D.cellDensity t i = D.cellDensity (cutValue D.cuts k) i := by
  unfold cellDensity
  dsimp only
  have hc : cellAt s π u v m i ∈ cellSet s π u v m := cell_mem hi
  have hl : D.cellLeft (cellAt s π u v m i) ∈ D.cuts :=
    Finset.mem_union_left _ (Finset.mem_union_right _ (intervalCuts_left_mem hc))
  have hr : D.cellLeft (cellAt s π u v m i) + D.cellWeight (cellAt s π u v m i) ∈ D.cuts :=
    Finset.mem_union_left _ (Finset.mem_union_right _ (intervalCuts_right_mem hc))
  simp only [atom_const_interval hl hr hk ht]

theorem symbol_atom (D : DenseTest s π u v m) {k : ℕ} (hk : k ∈ cutAtoms D.cuts)
    {t : ℝ} (ht : t ∈ Set.Ico (cutValue D.cuts k) (cutValue D.cuts (k + 1)))
    {i : α} (hi : i ∈ s) : D.symbol t i = D.symbol (cutValue D.cuts k) i := by
  unfold symbol correctionSymbol
  have hl : D.labelLeft i ∈ D.cuts := Finset.mem_union_right _ (intervalCuts_left_mem hi)
  have hr : D.labelLeft i + D.labelWeight i ∈ D.cuts := Finset.mem_union_right _ (intervalCuts_right_mem hi)
  simp only [atom_const_interval hl hr hk ht]

def supplementEntropy (D : DenseTest s π u v m) (H : ℕ) : ℝ :=
  ∑ k ∈ cutAtoms D.cuts, atomLength D.cuts k *
    ∑ e ∈ Finset.range (H + 1), Real.negMulLog (D.symbolDensity (cutValue D.cuts k) e)

end DenseTest
end Erdos838.Poset
