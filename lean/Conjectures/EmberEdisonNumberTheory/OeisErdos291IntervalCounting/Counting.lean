import Mathlib

/-!
# Interval counting for the Wu–Yan density argument

The ideal cells are contiguous half-open intervals, ordered by increasing endpoint.
Each cell has a corresponding interval on which the predicate being counted holds.
The count loses only points of an ideal cell that lie outside its corresponding interval.
-/

open scoped BigOperators

namespace Conjectures.EmberEdisonNumberTheory.WuYan

private theorem card_sdiff_Ico_le_card_ends {α : Type*} [LinearOrder α] [LocallyFiniteOrder α]
    (a b c d : α) :
    (Finset.Ico a b \ Finset.Ico c d).card ≤
      (Finset.Ico a c).card + (Finset.Ico d b).card := by
  have hsub : Finset.Ico a b \ Finset.Ico c d ⊆ Finset.Ico a c ∪ Finset.Ico d b := by
    intro n hn
    obtain ⟨hin, hout⟩ := Finset.mem_sdiff.mp hn
    obtain ⟨han, hnb⟩ := Finset.mem_Ico.mp hin
    apply Finset.mem_union.mpr
    by_cases hnc : n < c
    · exact Or.inl (Finset.mem_Ico.mpr ⟨han, hnc⟩)
    · have hcn : c ≤ n := le_of_not_gt hnc
      have hdn : d ≤ n := le_of_not_gt fun hnd => hout (Finset.mem_Ico.mpr ⟨hcn, hnd⟩)
      exact Or.inr (Finset.mem_Ico.mpr ⟨hdn, hnb⟩)
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

/-- Only a start moved right or an end moved left can remove points. -/
theorem card_sdiff_Ico_nat_le (a b c d : ℕ) :
    (Finset.Ico a b \ Finset.Ico c d).card ≤ (c - a) + (b - d) := by
  simpa only [Nat.card_Ico] using card_sdiff_Ico_le_card_ends a b c d

/-- The one-sided bound with integer endpoints, expressed as a natural count. -/
theorem card_sdiff_Ico_int_le (a b c d : ℤ) :
    (Finset.Ico a b \ Finset.Ico c d).card ≤ (c - a).toNat + (b - d).toNat := by
  simpa only [Int.card_Ico] using card_sdiff_Ico_le_card_ends a b c d

/-- The filtered count of a contiguous partition is the sum of the filtered cell counts. -/
theorem card_filter_Ico_eq_sum_range {α : Type*} [LinearOrder α] [LocallyFiniteOrder α]
    (P : α → Prop) [DecidablePred P] (a : ℕ → α) (m : ℕ)
    (ha : MonotoneOn a (Set.Iic m)) :
    ((Finset.Ico (a 0) (a m)).filter P).card =
      ∑ i ∈ Finset.range m, ((Finset.Ico (a i) (a (i + 1))).filter P).card := by
  induction m with
  | zero =>
    simp [Finset.Ico_self]
  | succ m ih =>
    have hprev : MonotoneOn a (Set.Iic m) := by
      intro i hi j hj hij
      exact ha (Set.mem_Iic.mpr ((Set.mem_Iic.mp hi).trans (Nat.le_succ m)))
        (Set.mem_Iic.mpr ((Set.mem_Iic.mp hj).trans (Nat.le_succ m))) hij
    have hstart : a 0 ≤ a m :=
      hprev (Set.mem_Iic.mpr (Nat.zero_le m)) (Set.mem_Iic.mpr le_rfl) (Nat.zero_le m)
    have hend : a m ≤ a (m + 1) :=
      ha (Set.mem_Iic.mpr (Nat.le_succ m)) (Set.mem_Iic.mpr le_rfl) (Nat.le_succ m)
    have hdisj : Disjoint ((Finset.Ico (a 0) (a m)).filter P)
        ((Finset.Ico (a m) (a (m + 1))).filter P) :=
      Finset.disjoint_filter_filter (Finset.Ico_disjoint_Ico_consecutive _ _ _)
    rw [← Finset.Ico_union_Ico_eq_Ico hstart hend, Finset.filter_union,
      Finset.card_union_of_disjoint hdisj, Finset.sum_range_succ, ih hprev]

/-- Coverage in each actual interval gives a count over the entire ideal interval.
The endpoint hypothesis is on `i ≤ m` and the coverage hypothesis is on `i < m`. -/
theorem card_filter_Ico_add_sum_endpoint_errors_ge
    (P : ℕ → Prop) [DecidablePred P] (a c d : ℕ → ℕ) (m : ℕ)
    (ha : MonotoneOn a (Set.Iic m))
    (hcover : ∀ i < m, ∀ n ∈ Finset.Ico (c i) (d i), P n) :
    a m - a 0 ≤ ((Finset.Ico (a 0) (a m)).filter P).card +
      ∑ i ∈ Finset.range m, ((c i - a i) + (a (i + 1) - d i)) := by
  have hcell (i : ℕ) (hi : i ∈ Finset.range m) :
      ((Finset.Ico (a i) (a (i + 1))).filter (fun n => ¬ P n)).card ≤
        (c i - a i) + (a (i + 1) - d i) := by
    have hsub : (Finset.Ico (a i) (a (i + 1))).filter (fun n => ¬ P n) ⊆
        Finset.Ico (a i) (a (i + 1)) \ Finset.Ico (c i) (d i) := by
      intro n hn
      obtain ⟨hn, hnP⟩ := Finset.mem_filter.mp hn
      exact Finset.mem_sdiff.mpr ⟨hn, fun hmem => hnP (hcover i (Finset.mem_range.mp hi) n hmem)⟩
    exact (Finset.card_le_card hsub).trans (card_sdiff_Ico_nat_le _ _ _ _)
  have hsum := Finset.sum_le_sum hcell
  have hsplit := Finset.card_filter_add_card_filter_not (s := Finset.Ico (a 0) (a m)) P
  rw [card_filter_Ico_eq_sum_range (fun n => ¬ P n) a m ha, Nat.card_Ico] at hsplit
  calc
    a m - a 0 = ((Finset.Ico (a 0) (a m)).filter P).card +
        ∑ i ∈ Finset.range m, ((Finset.Ico (a i) (a (i + 1))).filter (fun n => ¬ P n)).card :=
      hsplit.symm
    _ ≤ _ := Nat.add_le_add_left hsum _

/-- Natural ceilings encode a half-open real interval on natural-number inputs. -/
theorem mem_Ico_natCeil_iff {a b : ℝ} {n : ℕ} :
    n ∈ Finset.Ico ⌈a⌉₊ ⌈b⌉₊ ↔ a ≤ (n : ℝ) ∧ (n : ℝ) < b := by
  rw [Finset.mem_Ico, Nat.ceil_le, Nat.lt_ceil]

private theorem cast_endpoint_error_le {a b : ℝ} (hb : 0 ≤ b) (c d : ℕ) :
    (((c - ⌈a⌉₊) + (⌈b⌉₊ - d) : ℕ) : ℝ) ≤ |(c : ℝ) - a| + |b - (d : ℝ)| + 1 := by
  have hleft : ((c - ⌈a⌉₊ : ℕ) : ℝ) ≤ |(c : ℝ) - a| := by
    by_cases hc : ⌈a⌉₊ ≤ c
    · rw [Nat.cast_sub hc]
      linarith [Nat.le_ceil a, le_abs_self ((c : ℝ) - a)]
    · rw [Nat.sub_eq_zero_of_le (le_of_not_ge hc), Nat.cast_zero]
      exact abs_nonneg _
  have hright : ((⌈b⌉₊ - d : ℕ) : ℝ) ≤ |b - (d : ℝ)| + 1 := by
    by_cases hd : d ≤ ⌈b⌉₊
    · rw [Nat.cast_sub hd]
      linarith [Nat.ceil_lt_add_one hb, le_abs_self (b - (d : ℝ))]
    · rw [Nat.sub_eq_zero_of_le (le_of_not_ge hd), Nat.cast_zero]
      linarith [abs_nonneg (b - (d : ℝ))]
  rw [Nat.cast_add]
  linarith

/-- Real endpoint errors bound the count lost from a rounded half-open cell. -/
theorem card_sdiff_Ico_natCeil_le {a b : ℝ} (hb : 0 ≤ b) (c d : ℕ) :
    ((Finset.Ico ⌈a⌉₊ ⌈b⌉₊ \ Finset.Ico c d).card : ℝ) ≤
      |(c : ℝ) - a| + |b - (d : ℝ)| + 1 := by
  have hcard := (Nat.cast_le (α := ℝ)).mpr (card_sdiff_Ico_nat_le ⌈a⌉₊ ⌈b⌉₊ c d)
  exact hcard.trans (cast_endpoint_error_le hb c d)

/-- With nonnegative real ideal endpoints and natural actual endpoints, ceilings cost
at most one per cell in the error bound and at most one at the leftmost endpoint. -/
theorem card_filter_Ico_natCeil_add_sum_endpoint_errors_ge
    (P : ℕ → Prop) [DecidablePred P] (x : ℕ → ℝ) (c d : ℕ → ℕ) (m : ℕ)
    (hx : MonotoneOn x (Set.Iic m)) (hx₀ : 0 ≤ x 0)
    (hcover : ∀ i < m, ∀ n ∈ Finset.Ico (c i) (d i), P n) :
    x m - x 0 ≤ (((Finset.Ico ⌈x 0⌉₊ ⌈x m⌉₊).filter P).card : ℝ) +
      (∑ i ∈ Finset.range m, (|(c i : ℝ) - x i| + |x (i + 1) - (d i : ℝ)|)) + (m : ℝ) + 1 := by
  have hnonneg (i : ℕ) (hi : i ≤ m) : 0 ≤ x i :=
    hx₀.trans (hx (Set.mem_Iic.mpr (Nat.zero_le m)) (Set.mem_Iic.mpr hi) (Nat.zero_le i))
  have ha : MonotoneOn (fun i => ⌈x i⌉₊) (Set.Iic m) :=
    Nat.ceil_mono.comp_monotoneOn hx
  have hnat := card_filter_Ico_add_sum_endpoint_errors_ge P (fun i => ⌈x i⌉₊) c d m ha hcover
  have hcast := (Nat.cast_le (α := ℝ)).mpr hnat
  have hends : ⌈x 0⌉₊ ≤ ⌈x m⌉₊ :=
    ha (Set.mem_Iic.mpr (Nat.zero_le m)) (Set.mem_Iic.mpr le_rfl) (Nat.zero_le m)
  rw [Nat.cast_sub hends, Nat.cast_add, Nat.cast_sum] at hcast
  have hsum :
      (∑ i ∈ Finset.range m, (((c i - ⌈x i⌉₊) + (⌈x (i + 1)⌉₊ - d i) : ℕ) : ℝ)) ≤
      ∑ i ∈ Finset.range m, (|(c i : ℝ) - x i| + |x (i + 1) - (d i : ℝ)| + 1) := by
    apply Finset.sum_le_sum
    intro i hi
    exact cast_endpoint_error_le (hnonneg (i + 1) (Nat.succ_le_of_lt (Finset.mem_range.mp hi)))
      (c i) (d i)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hsum
  linarith [Nat.le_ceil (x m), Nat.ceil_lt_add_one hx₀]

end Conjectures.EmberEdisonNumberTheory.WuYan
