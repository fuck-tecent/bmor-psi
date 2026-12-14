import Conjectures.Erdos.P838.PosetGrid

noncomputable section
open Finset
open scoped Classical BigOperators

namespace Erdos838.Poset

variable {α β : Type*}

def cutValue (cuts : Finset ℝ) (i : ℕ) : ℝ :=
  if hi : i < cuts.card then cuts.orderEmbOfFin rfl ⟨i, hi⟩ else 0

def cutAtoms (cuts : Finset ℝ) : Finset ℕ := Finset.range (cuts.card - 1)

def atomLength (cuts : Finset ℝ) (i : ℕ) : ℝ := cutValue cuts (i + 1) - cutValue cuts i

theorem cutValue_mem {cuts : Finset ℝ} {i : ℕ} (hi : i < cuts.card) : cutValue cuts i ∈ cuts := by
  rw [cutValue, dite_eq_left hi]
  exact Finset.orderEmbOfFin_mem cuts rfl _

theorem cutValue_exists {cuts : Finset ℝ} {t : ℝ} (ht : t ∈ cuts) :
    ∃ i < cuts.card, cutValue cuts i = t := by
  let i := (cuts.orderIsoOfFin rfl).symm ⟨t, ht⟩
  exact ⟨i, i.isLt, (dite_eq_left i.isLt).trans (congrArg Subtype.val ((cuts.orderIsoOfFin rfl).apply_symm_apply _))⟩

theorem cutValue_lt_iff {cuts : Finset ℝ} {i j : ℕ} (hi : i < cuts.card) (hj : j < cuts.card) :
    cutValue cuts i < cutValue cuts j ↔ i < j := by
  rw [cutValue, dite_eq_left hi, cutValue, dite_eq_left hj, OrderEmbedding.lt_iff_lt]
  rfl

theorem cutValue_le_iff {cuts : Finset ℝ} {i j : ℕ} (hi : i < cuts.card) (hj : j < cuts.card) :
    cutValue cuts i ≤ cutValue cuts j ↔ i ≤ j := by
  rw [← not_lt, ← not_lt, cutValue_lt_iff hj hi]

theorem atomLength_pos {cuts : Finset ℝ} {i : ℕ} (hi : i ∈ cutAtoms cuts) : 0 < atomLength cuts i := by
  have hi' : i < cuts.card - 1 := Finset.mem_range.mp hi
  exact sub_pos.mpr ((cutValue_lt_iff (by omega) (by omega)).2 (by omega))

theorem sum_atomDifferences_interval (F : ℝ → ℝ) {cuts : Finset ℝ} {lo hi : ℝ} (hl : lo ∈ cuts) (hh : hi ∈ cuts)
    (h : lo ≤ hi) :
    ∑ i ∈ (cutAtoms cuts).filter (fun i => cutValue cuts i ∈ Set.Ico lo hi),
      (F (cutValue cuts (i + 1)) - F (cutValue cuts i)) = F hi - F lo := by
  obtain ⟨il, hil, rfl⟩ := cutValue_exists hl
  obtain ⟨ih, hih, rfl⟩ := cutValue_exists hh
  have hli := (cutValue_le_iff hil hih).mp h
  have he : (cutAtoms cuts).filter (fun i => cutValue cuts i ∈ Set.Ico (cutValue cuts il) (cutValue cuts ih)) =
      Finset.Ico il ih := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_Ico, cutAtoms, Finset.mem_range, Set.mem_Ico]
    constructor
    · intro hi
      have hie : i < cuts.card := by omega
      exact ⟨(cutValue_le_iff hil hie).mp hi.2.1, (cutValue_lt_iff hie hih).mp hi.2.2⟩
    · intro hi
      have hie : i < cuts.card := by omega
      exact ⟨by omega, (cutValue_le_iff hil hie).mpr hi.1, (cutValue_lt_iff hie hih).mpr hi.2⟩
  rw [he]
  exact Finset.sum_Ico_sub (F ∘ cutValue cuts) hli

theorem sum_atomLengths_interval {cuts : Finset ℝ} {lo hi : ℝ} (hl : lo ∈ cuts) (hh : hi ∈ cuts)
    (h : lo ≤ hi) :
    ∑ i ∈ (cutAtoms cuts).filter (fun i => cutValue cuts i ∈ Set.Ico lo hi), atomLength cuts i = hi - lo :=
  sum_atomDifferences_interval id hl hh h

theorem sum_atomLengths {cuts : Finset ℝ} {lo hi : ℝ} (hl : lo ∈ cuts) (hh : hi ∈ cuts)
    (hb : ∀ x ∈ cuts, lo ≤ x ∧ x ≤ hi) : ∑ i ∈ cutAtoms cuts, atomLength cuts i = hi - lo := by
  have h : lo ≤ hi := (hb lo hl).2
  have he : (cutAtoms cuts).filter (fun i => cutValue cuts i ∈ Set.Ico lo hi) = cutAtoms cuts := by
    refine Finset.filter_true_of_mem fun i hi => ?_
    have hi' : i < cuts.card - 1 := Finset.mem_range.mp hi
    refine ⟨(hb _ (cutValue_mem (by omega))).1, ?_⟩
    exact ((cutValue_lt_iff (by omega) (by omega)).2 (Nat.lt_succ_self i)).trans_le
      ((hb _ (cutValue_mem (by omega : i + 1 < cuts.card))).2)
  rw [← he]
  exact sum_atomLengths_interval hl hh h

theorem atom_const_interval {cuts : Finset ℝ} {lo hi : ℝ} (hl : lo ∈ cuts) (hh : hi ∈ cuts)
    {i : ℕ} (hi' : i ∈ cutAtoms cuts) {t : ℝ}
    (ht : t ∈ Set.Ico (cutValue cuts i) (cutValue cuts (i + 1))) :
    t ∈ Set.Ico lo hi ↔ cutValue cuts i ∈ Set.Ico lo hi := by
  obtain ⟨il, hil, rfl⟩ := cutValue_exists hl
  obtain ⟨ih, hih, rfl⟩ := cutValue_exists hh
  have hira : i < cuts.card - 1 := Finset.mem_range.mp hi'
  have hic : i < cuts.card := by omega
  have his : i + 1 < cuts.card := by omega
  constructor
  · intro hh'
    refine ⟨?_, lt_of_le_of_lt ht.1 hh'.2⟩
    by_contra h
    have hidx : i < il := (cutValue_lt_iff hic hil).mp (lt_of_not_ge h)
    have hcut := (cutValue_le_iff his hil).mpr (by omega : i + 1 ≤ il)
    exact (not_le_of_gt (ht.2.trans_le hcut)) hh'.1
  · intro hh'
    have hidx := (cutValue_lt_iff hic hih).mp hh'.2
    exact ⟨hh'.1.trans ht.1, ht.2.trans_le ((cutValue_le_iff his hih).mpr (by omega))⟩

def atomMid (cuts : Finset ℝ) (i : ℕ) : ℝ :=
  (cutValue cuts i + cutValue cuts (i + 1)) / 2

theorem atomMid_mem {cuts : Finset ℝ} {i : ℕ} (hi : i ∈ cutAtoms cuts) :
    atomMid cuts i ∈ Set.Ico (cutValue cuts i) (cutValue cuts (i + 1)) := by
  have h := atomLength_pos hi
  unfold atomLength at h
  exact ⟨by unfold atomMid; linarith, by unfold atomMid; linarith⟩

theorem atomMid_strictMono {cuts : Finset ℝ} : StrictMonoOn (atomMid cuts) (cutAtoms cuts : Set ℕ) := by
  intro i hi j hj hij
  have hi' : i < cuts.card - 1 := Finset.mem_range.mp hi
  have hj' : j < cuts.card - 1 := Finset.mem_range.mp hj
  exact (atomMid_mem hi).2.trans_le (((cutValue_le_iff (by omega) (by omega)).mpr hij).trans (atomMid_mem hj).1)

theorem sum_atomMoment_interval {cuts : Finset ℝ} {lo hi : ℝ} (hl : lo ∈ cuts) (hh : hi ∈ cuts)
    (h : lo ≤ hi) :
    ∑ i ∈ (cutAtoms cuts).filter (fun i => atomMid cuts i ∈ Set.Ico lo hi), atomLength cuts i * atomMid cuts i =
      hi ^ 2 / 2 - lo ^ 2 / 2 := by
  have he : (cutAtoms cuts).filter (fun i => atomMid cuts i ∈ Set.Ico lo hi) =
      (cutAtoms cuts).filter (fun i => cutValue cuts i ∈ Set.Ico lo hi) := by
    ext i
    simp only [Finset.mem_filter]
    exact and_congr_right fun hi' => atom_const_interval hl hh hi' (atomMid_mem hi')
  rw [he, ← sum_atomDifferences_interval (fun x => x ^ 2 / 2) hl hh h]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold atomLength atomMid
  ring

theorem sum_atomMoment {cuts : Finset ℝ} {lo hi : ℝ} (hl : lo ∈ cuts) (hh : hi ∈ cuts)
    (hb : ∀ x ∈ cuts, lo ≤ x ∧ x ≤ hi) :
    ∑ i ∈ cutAtoms cuts, atomLength cuts i * atomMid cuts i = hi ^ 2 / 2 - lo ^ 2 / 2 := by
  have h : lo ≤ hi := (hb lo hl).2
  have he : (cutAtoms cuts).filter (fun i => atomMid cuts i ∈ Set.Ico lo hi) = cutAtoms cuts := by
    refine Finset.filter_true_of_mem fun i hi => ?_
    have hi' : i < cuts.card - 1 := Finset.mem_range.mp hi
    exact ⟨(hb _ (cutValue_mem (by omega))).1.trans (atomMid_mem hi).1,
      (atomMid_mem hi).2.trans_le (hb _ (cutValue_mem (by omega))).2⟩
  rw [← he]
  exact sum_atomMoment_interval hl hh h

def intervalCuts (s : Finset α) (l a : α → ℝ) : Finset ℝ :=
  (s.image l) ∪ s.image (fun i => l i + a i)

def observationCuts (s : Finset α) (t : Finset β) (l a : α → ℝ) (m b : β → ℝ) : Finset ℝ :=
  {0, 1} ∪ intervalCuts s l a ∪ intervalCuts t m b

theorem intervalCuts_left_mem {s : Finset α} {l a : α → ℝ} {i : α} (hi : i ∈ s) :
    l i ∈ intervalCuts s l a := Finset.mem_union_left _ (Finset.mem_image_of_mem l hi)

theorem intervalCuts_right_mem {s : Finset α} {l a : α → ℝ} {i : α} (hi : i ∈ s) :
    l i + a i ∈ intervalCuts s l a := Finset.mem_union_right _ (Finset.mem_image_of_mem _ hi)

private theorem intervalCuts_bounds (w : Finset α) (L A : α → ℝ)
    (h : ∀ i ∈ w, 0 ≤ L i ∧ L i ≤ L i + A i ∧ L i + A i ≤ 1) :
    ∀ x ∈ intervalCuts w L A, 0 ≤ x ∧ x ≤ 1 := by
  intro y hy
  rcases Finset.mem_union.mp hy with hy | hy
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
    exact ⟨(h i hi).1, (h i hi).2.1.trans (h i hi).2.2⟩
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
    exact ⟨(h i hi).1.trans (h i hi).2.1, (h i hi).2.2⟩

theorem observationCuts_bounds {s : Finset α} {t : Finset β} {l a : α → ℝ} {m b : β → ℝ}
    (ha : ∀ i ∈ s, 0 ≤ l i ∧ l i ≤ l i + a i ∧ l i + a i ≤ 1)
    (hb : ∀ j ∈ t, 0 ≤ m j ∧ m j ≤ m j + b j ∧ m j + b j ≤ 1) :
    ∀ x ∈ observationCuts s t l a m b, 0 ≤ x ∧ x ≤ 1 := by
  intro x hx
  rcases Finset.mem_union.mp hx with hx | hx
  · rcases Finset.mem_union.mp hx with hx | hx
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> norm_num
    · exact intervalCuts_bounds s l a ha x hx
  · exact intervalCuts_bounds t m b hb x hx

end Erdos838.Poset
