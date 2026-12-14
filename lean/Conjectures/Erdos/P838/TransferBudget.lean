import Conjectures.Erdos.P838.TransferData

noncomputable section
open Finset
open scoped Classical BigOperators
namespace Erdos838

theorem sum_ordered_intervals_le (J : Finset ℕ) (A B : ℕ → ℝ) (lo hi : ℝ)
    (hlo : lo ≤ hi) (hA : ∀ i ∈ J, lo ≤ A i) (hB : ∀ i ∈ J, B i ≤ hi)
    (hsep : ∀ i ∈ J, ∀ j ∈ J, i < j → B i ≤ A j) :
    (∑ i ∈ J, (B i - A i)) ≤ hi - lo := by
  induction J using Finset.induction_on_max generalizing hi with
  | empty => simp only [sum_empty]; linarith
  | insert j J hmax ih =>
    have hj : j ∈ insert j J := mem_insert_self _ _
    have hn : j ∉ J := fun h => (hmax j h).false
    have hs := ih (A j) (hA j hj) (fun i hi => hA i (mem_insert_of_mem hi))
      (fun i hi => hsep i (mem_insert_of_mem hi) j hj (hmax i hi))
      (fun i hi k hk h => hsep i (mem_insert_of_mem hi) k (mem_insert_of_mem hk) h)
    rw [sum_insert hn]
    linarith only [hs, hB j hj]

theorem interval_end_le_later_start {n : ℕ} {A B : ℕ → ℝ}
    (hAB : ∀ i < n, A i ≤ B i) (hBA : ∀ i, i + 1 < n → B i ≤ A (i + 1))
    {i j : ℕ} (hij : i < j) (hj : j < n) : B i ≤ A j := by
  induction j with
  | zero => omega
  | succ j ih =>
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hij) with hij' | he
    · exact ((ih hij' (by omega)).trans (hAB j (by omega))).trans (hBA j hj)
    · subst i
      exact hBA j hj

def chainBandBudget (cap : Bool) (P : Finset Pt) (p : Pt) (step w : ℝ) (r : ℕ) : ℝ :=
  if cap then capBudget P p (breakAt P step r) (breakAt P step (r + 1)) w
  else cupBudget P p (breakAt P step r) (breakAt P step (r + 1)) w

theorem sum_chainBandBudgets (P : Finset Pt) (p : Pt) (step w : ℝ) (J : Finset ℕ) :
    (∑ r ∈ J, chainBandBudget true P p step w r) +
      (∑ r ∈ J, chainBandBudget false P p step w r) = ∑ r ∈ J, bandBudget P step w r := by
  rw [← sum_add_distrib]
  exact sum_congr rfl (fun r _ => sum_band_budget P p _ _ w)

theorem BandData.walkCost_le_budget {P S T U : Finset Pt} {step ell w : ℝ} {cap : Bool}
    {a₀ : Pt} (d : BandData P S step ell w) (ha₀ : a₀ ∈ S) (hTS : T ⊆ S)
    (J : Finset ℕ) (hJ : J ⊆ range (bandCount P step))
    (hselected : ∀ a ∈ T, ∀ b ∈ T, x a < x b →
      ∃ r ∈ J, OnBand P (breakAt P step r) (breakAt P step (r + 1)) a b)
    (hU : U ∈ chains cap T) :
    walkCost (minGap P) (sortedVertices U) ≤ ∑ r ∈ J, chainBandBudget cap P a₀ step w r := by
  obtain ⟨hsub, _, hu⟩ := mem_filter.mp hU
  have hUT : U ⊆ T := mem_powerset.mp hsub
  let l := sortedVertices U
  let n := l.length - 1
  let f := fun i => l.getD i 0
  have hfU (i : ℕ) (hi : i < l.length) : f i ∈ U :=
    mem_sortedVertices.mp (by rw [show f i = l[i] from List.getD_eq_getElem l 0 hi]
                              exact List.getElem_mem _)
  have hfT (i : ℕ) (hi : i < l.length) : f i ∈ T := hUT (hfU i hi)
  have hfS (i : ℕ) (hi : i < l.length) : f i ∈ S := hTS (hfT i hi)
  have hfx (i j : ℕ) (hj : j < l.length) (hij : i < j) : x (f i) < x (f j) := by
    have hi := hij.trans hj
    have hsort := sortedVertices_pairwise (d.regularS.inj.mono (hUT.trans hTS))
    rw [show f i = l[i] from List.getD_eq_getElem l 0 hi,
      show f j = l[j] from List.getD_eq_getElem l 0 hj]
    exact List.pairwise_iff_getElem.mp hsort i j hi hj hij
  have hn (i : ℕ) (hi : i < n) : i + 1 < l.length := by dsimp [n] at hi; omega
  have hgaplower (i : ℕ) (hi : i < n) : ell ≤ minGap P (f i) (f (i + 1)) :=
    d.gap_lower (hfS i (by have := hn i hi; omega)) (hfS (i + 1) (hn i hi))
      (hfx i (i + 1) (hn i hi) (by omega))
  have hcap (i : ℕ) (hi : i < n) : w < gap true P (f i) (f (i + 1)) :=
    d.width_lt.trans_le ((hgaplower i hi).trans (min_le_left _ _))
  have hcup (i : ℕ) (hi : i < n) : w < gap false P (f i) (f (i + 1)) :=
    d.width_lt.trans_le ((hgaplower i hi).trans (min_le_right _ _))
  let τ := fun i => time cap (f i) (f (i + 1))
  let A := fun i => endLog cap P (f i) (τ i)
  let B := fun i => endLog cap P (f (i + 1)) (τ i)
  have hAB (i : ℕ) (hi : i < n) : A i ≤ B i := by
    have hh : 0 ≤ gap cap P (f i) (f (i + 1)) :=
      d.width_pos.le.trans (by cases cap; exact (hcup i hi).le; exact (hcap i hi).le)
    exact sub_nonneg.mp hh
  have hBA (i : ℕ) (hi : i + 1 < n) : B i ≤ A (i + 1) := by
    have hl := hn (i + 1) hi
    have ht : τ i ≤ τ (i + 1) :=
      (hu _ (hfU i (by omega)) _ (hfU (i + 1) (by omega)) _ (hfU (i + 2) (by omega))
        (hfx i (i + 1) (by omega) (by omega))
        (hfx (i + 1) (i + 2) (by omega) (by omega))).le
    exact endLog_mono cap (d.sub (hfS (i + 1) (by omega))) ht
  have hChoice (i : ℕ) :
      ∃ r, i < n → r ∈ J ∧ OnBand P (breakAt P step r) (breakAt P step (r + 1)) (f i) (f (i + 1)) := by
    by_cases hi : i < n
    · obtain ⟨r, hr, hb⟩ := hselected _ (hfT i (by have := hn i hi; omega))
        _ (hfT (i + 1) (hn i hi)) (hfx i (i + 1) (hn i hi) (by omega))
      exact ⟨r, fun _ => ⟨hr, hb⟩⟩
    · exact ⟨0, fun h => (hi h).elim⟩
  choose band hband using hChoice
  have hBin (r : ℕ) (hr : r ∈ J) :
      (∑ i ∈ range n with band i = r, (B i - A i)) ≤ chainBandBudget cap P a₀ step w r := by
    let E := (range n).filter fun i => band i = r
    let u := breakAt P step r
    let v := breakAt P step (r + 1)
    have hrq := mem_range.mp (hJ hr)
    have huv : u ≤ v := breakAt_mono P d.step_pos.le (Nat.le_succ r)
    have getWindow (i : ℕ) (hi : i ∈ E) :
        (pathX P a₀ u - w ≤ capCoord P (f i) (time true (f i) (f (i + 1)))) ∧
        (capCoord P (f (i + 1)) (time true (f i) (f (i + 1))) ≤ pathX P a₀ v + w) ∧
        (cupCoord P (f i) (time true (f i) (f (i + 1))) ≤ pathY P a₀ v + w) ∧
        (pathY P a₀ u - w ≤ cupCoord P (f (i + 1)) (time true (f i) (f (i + 1)))) := by
      obtain ⟨hiN, hiB⟩ := mem_filter.mp hi
      have hiN' := mem_range.mp hiN
      have hbr := (hband i hiN').2
      rw [hiB] at hbr
      have hi₀ := hfS i (by have := hn i hiN'; omega)
      have hi₁ := hfS (i + 1) (hn i hiN')
      obtain ⟨hu', hv'⟩ := onBand_right d.sub (d.width r hrq.le) (d.width (r + 1) hrq)
        hi₀ hi₁ hbr (hcap i hiN') (hcup i hiN')
      have hw₀ := event_coords_window d.sub (d.width r hrq.le) (d.width (r + 1) hrq)
        ha₀ hi₀ hbr.2.1 hbr.2.2
      have hw₁ := event_coords_window d.sub (d.width r hrq.le) (d.width (r + 1) hrq)
        ha₀ hi₁ hu' hv'
      exact ⟨hw₀.1.1, hw₁.1.2, hw₀.2.2, hw₁.2.1⟩
    have hsep (i : ℕ) (hi : i ∈ E) (j : ℕ) (hj : j ∈ E) (hij : i < j) : B i ≤ A j :=
      interval_end_le_later_start hAB hBA hij (mem_range.mp (mem_filter.mp hj).1)
    cases cap
    · let lo := cupTotal P - (pathY P a₀ v + w)
      let hi := cupTotal P - (pathY P a₀ u - w)
      have hlo : lo ≤ hi := by
        dsimp [lo, hi]
        linarith only [pathY_mono (d.sub ha₀) huv, d.width_pos]
      have hA' (i : ℕ) (hi : i ∈ E) : lo ≤ A i := by
        have h := (getWindow i hi).2.2.1
        unfold cupCoord at h
        rw [← time_false_eq_neg_true] at h
        change lo ≤ endLog false P (f i) (time false (f i) (f (i + 1)))
        dsimp [lo]
        linarith
      have hB' (i : ℕ) (hk : i ∈ E) : B i ≤ hi := by
        have h := (getWindow i hk).2.2.2
        unfold cupCoord at h
        rw [← time_false_eq_neg_true] at h
        change endLog false P (f (i + 1)) (time false (f i) (f (i + 1))) ≤ hi
        dsimp [hi]
        linarith
      have h := sum_ordered_intervals_le E A B lo hi hlo hA' hB' hsep
      refine h.trans_eq ?_
      change hi - lo = cupBudget P a₀ u v w
      unfold hi lo cupBudget
      ring
    · let lo := pathX P a₀ u - w
      let hi := pathX P a₀ v + w
      have hlo : lo ≤ hi := by
        dsimp [lo, hi]
        linarith only [pathX_mono (d.sub ha₀) huv, d.width_pos]
      have h := sum_ordered_intervals_le E A B lo hi hlo
        (fun i hi => (getWindow i hi).1) (fun i hi => (getWindow i hi).2.1) hsep
      refine h.trans_eq ?_
      change hi - lo = capBudget P a₀ u v w
      unfold hi lo capBudget
      ring
  have hMap : ∀ i ∈ range n, band i ∈ J := fun i hi => (hband i (mem_range.mp hi)).1
  rw [walkCost_eq_sum_range]
  change (∑ i ∈ range n, minGap P (f i) (f (i + 1))) ≤ _
  calc
    _ ≤ ∑ i ∈ range n, (B i - A i) := sum_le_sum (fun i _ => by
      change minGap P (f i) (f (i + 1)) ≤ gap cap P (f i) (f (i + 1))
      cases cap
      · exact min_le_right _ _
      · exact min_le_left _ _)
    _ = ∑ r ∈ J, ∑ i ∈ range n with band i = r, (B i - A i) :=
      (sum_fiberwise_of_maps_to hMap _).symm
    _ ≤ _ := sum_le_sum hBin

theorem walkCost_div (c : Pt → Pt → ℝ) (L : ℝ) (l : List Pt) :
    walkCost (fun a b => c a b / L) l = walkCost c l / L := by
  rw [walkCost_eq_sum_range, walkCost_eq_sum_range, sum_div]

end Erdos838
