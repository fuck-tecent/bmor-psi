import Conjectures.Erdos.P838.BandWeights

noncomputable section
open Finset
open scoped Classical BigOperators
namespace Erdos838

def capTotal (P : Finset Pt) : ℝ := Real.log (chains true P).card

def cupTotal (P : Finset Pt) : ℝ := Real.log (chains false P).card

def capCoord (P : Finset Pt) (v : Pt) (t : ℝ) : ℝ := endLog true P v t

def cupCoord (P : Finset Pt) (v : Pt) (t : ℝ) : ℝ := cupTotal P - endLog false P v (-t)

def coordSum (P : Finset Pt) (v : Pt) (t : ℝ) : ℝ := capCoord P v t + cupCoord P v t

theorem time_false_eq_neg_true (a b : Pt) : time false a b = -time true a b := by
  simp [time]

theorem capCoord_mono {P : Finset Pt} {v : Pt} (hv : v ∈ P) :
    Monotone (capCoord P v) :=
  endLog_mono true hv

theorem cupCoord_mono {P : Finset Pt} {v : Pt} (hv : v ∈ P) :
    Monotone (cupCoord P v) := by
  intro s t hst
  exact sub_le_sub_left (endLog_mono false hv (neg_le_neg hst)) _

theorem coordSum_mono {P : Finset Pt} {v : Pt} (hv : v ∈ P) :
    Monotone (coordSum P v) :=
  fun _ _ h => add_le_add (capCoord_mono hv h) (cupCoord_mono hv h)

def pathKnots (P : Finset Pt) (v : Pt) : Set (ℝ × ℝ) :=
  Set.range (fun t => (capCoord P v t, cupCoord P v t)) ∪ {(0, 0), (capTotal P, cupTotal P)}

theorem pathKnots_zero {P : Finset Pt} {v : Pt} : (0, 0) ∈ pathKnots P v := by
  simp [pathKnots]

theorem pathKnots_final {P : Finset Pt} {v : Pt} : (capTotal P, cupTotal P) ∈ pathKnots P v := by
  simp [pathKnots]

theorem pathKnots_event {P : Finset Pt} {v : Pt} (t : ℝ) :
    (capCoord P v t, cupCoord P v t) ∈ pathKnots P v :=
  Or.inl ⟨t, rfl⟩

theorem capCoord_bounds {P : Finset Pt} {v : Pt} (hv : v ∈ P) (t : ℝ) :
    0 ≤ capCoord P v t ∧ capCoord P v t ≤ capTotal P :=
  ⟨endLog_nonneg true hv t, endLog_le true hv t⟩

theorem cupCoord_bounds {P : Finset Pt} {v : Pt} (hv : v ∈ P) (t : ℝ) :
    0 ≤ cupCoord P v t ∧ cupCoord P v t ≤ cupTotal P :=
  ⟨sub_nonneg.mpr (endLog_le false hv (-t)),
    sub_le_self _ (endLog_nonneg false hv (-t))⟩

theorem pathKnots_bounds {P : Finset Pt} {v : Pt} (hv : v ∈ P) {k : ℝ × ℝ}
    (hk : k ∈ pathKnots P v) :
    (0 ≤ k.1 ∧ k.1 ≤ capTotal P) ∧ (0 ≤ k.2 ∧ k.2 ≤ cupTotal P) := by
  have ha := (capCoord_bounds hv 0).1.trans (capCoord_bounds hv 0).2
  have hb := (cupCoord_bounds hv 0).1.trans (cupCoord_bounds hv 0).2
  rcases hk with ⟨t, rfl⟩ | hk
  · exact ⟨capCoord_bounds hv t, cupCoord_bounds hv t⟩
  · rcases Set.mem_insert_iff.mp hk with rfl | hk
    · exact ⟨⟨le_rfl, ha⟩, ⟨le_rfl, hb⟩⟩
    · obtain rfl : k = (capTotal P, cupTotal P) := Set.mem_singleton_iff.mp hk
      exact ⟨⟨ha, le_rfl⟩, ⟨hb, le_rfl⟩⟩

theorem pathKnots_compare {P : Finset Pt} {v : Pt} (hv : v ∈ P) {k l : ℝ × ℝ}
    (hk : k ∈ pathKnots P v) (hl : l ∈ pathKnots P v) :
    (k.1 ≤ l.1 ∧ k.2 ≤ l.2) ∨ (l.1 ≤ k.1 ∧ l.2 ≤ k.2) := by
  have bk := pathKnots_bounds hv hk
  have bl := pathKnots_bounds hv hl
  rcases hk with ⟨s, rfl⟩ | hk
  · rcases hl with ⟨t, rfl⟩ | hl
    · rcases le_total s t with h | h
      · exact Or.inl ⟨capCoord_mono hv h, cupCoord_mono hv h⟩
      · exact Or.inr ⟨capCoord_mono hv h, cupCoord_mono hv h⟩
    · rcases Set.mem_insert_iff.mp hl with rfl | hl
      · exact Or.inr ⟨bk.1.1, bk.2.1⟩
      · obtain rfl : l = (capTotal P, cupTotal P) := Set.mem_singleton_iff.mp hl
        exact Or.inl ⟨bk.1.2, bk.2.2⟩
  · rcases Set.mem_insert_iff.mp hk with rfl | hk
    · exact Or.inl ⟨bl.1.1, bl.2.1⟩
    · obtain rfl : k = (capTotal P, cupTotal P) := Set.mem_singleton_iff.mp hk
      exact Or.inr ⟨bl.1.2, bl.2.2⟩

def pathValues (P : Finset Pt) (v : Pt) (u : ℝ) : Set ℝ :=
  (fun k : ℝ × ℝ => min k.1 (u - k.2)) '' pathKnots P v

def pathX (P : Finset Pt) (v : Pt) (u : ℝ) : ℝ := sSup (pathValues P v u)

def pathY (P : Finset Pt) (v : Pt) (u : ℝ) : ℝ := u - pathX P v u

theorem pathValues_nonempty (P : Finset Pt) (v : Pt) (u : ℝ) :
    (pathValues P v u).Nonempty :=
  ⟨min 0 (u - 0), ⟨(0, 0), pathKnots_zero, rfl⟩⟩

theorem pathValues_bdd {P : Finset Pt} {v : Pt} (hv : v ∈ P) (u : ℝ) :
    BddAbove (pathValues P v u) := by
  refine ⟨capTotal P, ?_⟩
  rintro _ ⟨k, hk, rfl⟩
  exact (min_le_left _ _).trans (pathKnots_bounds hv hk).1.2

theorem pathX_mono {P : Finset Pt} {v : Pt} (hv : v ∈ P) : Monotone (pathX P v) := by
  intro s t hst
  apply csSup_le (pathValues_nonempty P v s)
  rintro _ ⟨k, hk, rfl⟩
  exact (min_le_min_left _ (sub_le_sub_right hst _)).trans
    (le_csSup (pathValues_bdd hv t) ⟨k, hk, rfl⟩)

theorem pathX_add_bound {P : Finset Pt} {v : Pt} (hv : v ∈ P) {s t : ℝ} (hst : s ≤ t) :
    pathX P v t ≤ pathX P v s + (t - s) := by
  apply csSup_le (pathValues_nonempty P v t)
  rintro _ ⟨k, hk, rfl⟩
  have h₁ : k.1 ≤ k.1 + (t - s) := le_add_of_nonneg_right (sub_nonneg.mpr hst)
  have h₂ : t - k.2 ≤ (s - k.2) + (t - s) := by linarith
  have hx := le_csSup (pathValues_bdd hv s)
    (show min k.1 (s - k.2) ∈ pathValues P v s from ⟨k, hk, rfl⟩)
  calc
    min k.1 (t - k.2) ≤ min (k.1 + (t - s)) ((s - k.2) + (t - s)) :=
      min_le_min h₁ h₂
    _ = min k.1 (s - k.2) + (t - s) := by rw [min_add_add_right]
    _ ≤ pathX P v s + (t - s) := add_le_add_left hx _

theorem pathY_mono {P : Finset Pt} {v : Pt} (hv : v ∈ P) : Monotone (pathY P v) := by
  intro s t hst
  have h := pathX_add_bound hv hst
  unfold pathY
  linarith

theorem pathX_knot {P : Finset Pt} {v : Pt} (hv : v ∈ P) {k : ℝ × ℝ} (hk : k ∈ pathKnots P v) :
    pathX P v (k.1 + k.2) = k.1 := by
  refine le_antisymm (csSup_le (pathValues_nonempty P v _ ) ?_) ?_
  · rintro _ ⟨l, hl, rfl⟩
    rcases pathKnots_compare hv hk hl with h | h
    · exact (min_le_right _ _).trans (by linarith [h.2])
    · exact (min_le_left _ _).trans h.1
  · have h := le_csSup (pathValues_bdd hv (k.1 + k.2))
      (show min k.1 (k.1 + k.2 - k.2) ∈ pathValues P v (k.1 + k.2) from ⟨k, hk, rfl⟩)
    simpa [pathX] using h

theorem pathY_knot {P : Finset Pt} {v : Pt} (hv : v ∈ P) {k : ℝ × ℝ} (hk : k ∈ pathKnots P v) :
    pathY P v (k.1 + k.2) = k.2 := by
  rw [pathY, pathX_knot hv hk]
  ring

theorem pathX_zero {P : Finset Pt} {v : Pt} (hv : v ∈ P) : pathX P v 0 = 0 := by
  simpa using pathX_knot hv pathKnots_zero

theorem pathY_zero {P : Finset Pt} {v : Pt} (hv : v ∈ P) : pathY P v 0 = 0 := by
  simpa using pathY_knot hv pathKnots_zero

theorem pathX_final {P : Finset Pt} {v : Pt} (hv : v ∈ P) :
    pathX P v (capTotal P + cupTotal P) = capTotal P :=
  pathX_knot hv pathKnots_final

theorem pathY_final {P : Finset Pt} {v : Pt} (hv : v ∈ P) :
    pathY P v (capTotal P + cupTotal P) = cupTotal P :=
  pathY_knot hv (k := (capTotal P, cupTotal P)) pathKnots_final

theorem pathX_event {P : Finset Pt} {v : Pt} (hv : v ∈ P) (t : ℝ) :
    pathX P v (coordSum P v t) = capCoord P v t :=
  pathX_knot hv (pathKnots_event t)

theorem pathY_event {P : Finset Pt} {v : Pt} (hv : v ∈ P) (t : ℝ) :
    pathY P v (coordSum P v t) = cupCoord P v t :=
  pathY_knot hv (k := (capCoord P v t, cupCoord P v t)) (pathKnots_event t)

def eventTime (a b : Pt) : ℝ := if x a < x b then time true a b else time true b a

def incidentTimes (P : Finset Pt) (v : Pt) : Finset ℝ := (P.erase v).image (eventTime v)

theorem exists_cut_between (A B : Finset ℝ) (h : ∀ a ∈ A, ∀ b ∈ B, a < b) :
    ∃ c : ℝ, (∀ a ∈ A, a < c) ∧ (∀ b ∈ B, c < b) := by
  by_cases hA : A.Nonempty
  · let a := A.max' hA
    have ha : a ∈ A := max'_mem _ _
    have hamax : ∀ a' ∈ A, a' ≤ a := fun a' ha' => le_max' _ _ ha'
    by_cases hB : B.Nonempty
    · let b := B.min' hB
      have hb : b ∈ B := min'_mem _ _
      have hbmin : ∀ b' ∈ B, b ≤ b' := fun b' hb' => min'_le _ _ hb'
      have hab := h a ha b hb
      exact ⟨(a + b) / 2, fun a' ha' => (hamax a' ha').trans_lt (by linarith),
        fun b' hb' => (show (a + b) / 2 < b by linarith).trans_le (hbmin b' hb')⟩
    · refine ⟨a + 1, fun a' ha' => (hamax a' ha').trans_lt (by linarith), ?_⟩
      exact fun b hb => (hB ⟨b, hb⟩).elim
  · have hA' : ∀ a ∈ A, False := fun a ha => hA ⟨a, ha⟩
    by_cases hB : B.Nonempty
    · let b := B.min' hB
      have hbmin : ∀ b' ∈ B, b ≤ b' := fun b' hb' => min'_le _ _ hb'
      exact ⟨b - 1, fun a ha => (hA' a ha).elim,
        fun b' hb' => (show b - 1 < b by linarith).trans_le (hbmin b' hb')⟩
    · exact ⟨0, fun a ha => (hA' a ha).elim, fun b hb => (hB ⟨b, hb⟩).elim⟩

theorem exists_coord_cut {P : Finset Pt} {v : Pt} (hv : v ∈ P) (u : ℝ) :
    ∃ c : ℝ, ∀ t ∈ incidentTimes P v,
      (coordSum P v t < u → t < c) ∧ (u ≤ coordSum P v t → c < t) := by
  let A := (incidentTimes P v).filter (fun t => coordSum P v t < u)
  let B := (incidentTimes P v).filter (fun t => u ≤ coordSum P v t)
  have h : ∀ a ∈ A, ∀ b ∈ B, a < b := by
    intro a ha b hb
    by_contra! hba
    exact ((mem_filter.mp hb).2.not_gt ((coordSum_mono hv hba).trans_lt (mem_filter.mp ha).2))
  obtain ⟨c, hcA, hcB⟩ := exists_cut_between A B h
  exact ⟨c, fun t ht => ⟨fun h => hcA t (mem_filter.mpr ⟨ht, h⟩),
    fun h => hcB t (mem_filter.mpr ⟨ht, h⟩)⟩⟩

end Erdos838
