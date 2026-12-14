import Mathlib

open Finset

private theorem splitTwo (t : ℕ → ℝ) (X Y : ℝ) (hx : 0 ≤ X) (hy : 0 ≤ Y)
    (B : Finset ℕ)
    (h : ∀ n ∈ B, (∑ i ∈ B.filter (fun l => l < n), t i) + 2*t n ≤ X+Y) :
    ∃ I ⊆ B, (∑ i ∈ I, t i) ≤ X ∧ (∑ i ∈ B, t i) - (∑ i ∈ I, t i) ≤ Y := by
  induction B using Finset.induction_on_max with
  | empty => exact ⟨∅, by simp, by simpa, by simpa⟩
  | insert n B hlt ih =>
    have hn : n ∉ B := fun h => lt_irrefl _ (hlt _ h)
    obtain ⟨I, hi, hix, hiy⟩ := ih (by
      intro j hj
      simpa [filter_insert, not_lt.mpr (hlt _ hj).le] using h j (mem_insert_of_mem hj))
    have ht := h n (mem_insert_self _ _)
    rw [filter_insert, ite_eq_right (lt_irrefl _), filter_true_of_mem hlt] at ht
    by_cases c : (∑ i ∈ I, t i) + t n ≤ X
    · refine ⟨insert n I, insert_subset_insert n hi, ?_, ?_⟩ <;>
        rw [sum_insert (fun h => hn (hi h))] <;> try rw [sum_insert hn]
      all_goals linarith
    · refine ⟨I, hi.trans (subset_insert _ _), hix, ?_⟩
      rw [sum_insert hn]
      linarith

set_option maxHeartbeats 1500000 in


theorem Conjectures.Goldbach.FixedEvenFourMarkPackingWithMiddleOverflow : (by
  classical
  exact ∀ (m : ℕ) (t : ℕ → ℝ) (p δ T : ℝ),
    0 < δ → δ ≤ 1/1000 → δ ≤ p → p ≤ 167/500 →
    1/2 < T → T ≤ 153/256 → Antitone t →
    let A := Finset.range m
    let w := fun B : Finset ℕ => ∑ h ∈ B, t h
    let pre := fun (B : Finset ℕ) (h : ℕ) => w (B.filter (fun l => l < h))
    let D := T - 4*δ
    let V := 2*T - 1
    let U := (57/32 - 2*T)/3
    (∀ h ∈ A, 0 ≤ t h ∧ pre A h + 2*t h ≤ D) →
    ((∃ C : Finset ℕ, C ⊆ A ∧ V ≤ w C ∧ w C ≤ U ∧
      ∀ h ∈ A \ C, w C + pre (A \ C) h + 2*t h ≤ D) ∨
      (3 ≤ m ∧ t 0 ≤ V ∧ 2*t 1 ≤ D - V ∧ t 2 ≤ U - V)) →
    ∃ I J : Finset ℕ, I ⊆ A ∧ J ⊆ A ∧ Disjoint I J ∧
      let i := w I
      let j := w J
      let k := w (A \ (I ∪ J))
      i+j+k ≤ D ∧ i+δ ≤ p ∧ 2*p+j+2*k+6*δ ≤ 1 ∧
        p+i+5*j+2*k+7*δ ≤ 57/32 ∧ 2*p+i+4*j+3*k+10*δ ≤ 2) := by
  intro m t p δ T hd hd' hp hp' ht ht' hanti A w pre D V U htest hcase
  let X := p - δ
  let Y := D - X
  have hx : 0 ≤ X := by unfold X; linarith
  have hyv : V ≤ Y := by unfold V Y D X; linarith
  have hvu : V ≤ U := by unfold V U; linarith
  have hpre (n : ℕ) (hn : n < m) : w (range n) + 2*t n ≤ D := by
    have he : A.filter (fun l => l < n) = range n := by
      ext i
      simp only [A, mem_filter, mem_range]
      omega
    simpa only [pre, he] using (htest n (mem_range.mpr hn)).2
  have finish : ∃ I J : Finset ℕ, I ⊆ A ∧ J ⊆ A ∧ Disjoint I J ∧
      w I ≤ X ∧ w J ≤ U ∧ w A - w I ≤ Y ∧ w A - w I - w J ≤ Y - V := by
    rcases hcase with ⟨C, hc, hv, hu, hrest⟩ | ⟨hm, h0, h1, h2⟩
    · by_cases hy : w C ≤ Y
      · obtain ⟨I, hi, hix, hiy⟩ := splitTwo t X (Y - w C) hx (sub_nonneg.mpr hy) (A \ C)
          (by
            intro n hn
            change pre (A \ C) n + 2*t n ≤ _
            unfold Y
            linarith [hrest n hn])
        have he : w (A \ C) + w C = w A := sum_sdiff hc
        change w (A \ C) - w I ≤ _ at hiy
        exact ⟨I, C, hi.trans sdiff_subset, hc, disjoint_left.mpr (fun _ h => (mem_sdiff.mp
          (hi h)).2), hix, hu, by linarith, by linarith⟩
      · obtain ⟨I, hi, hix, hiy⟩ := splitTwo t X Y hx (by unfold V at hyv; linarith) A
          (by
            intro n hn
            change pre A n + 2*t n ≤ _
            unfold Y
            linarith [(htest n hn).2])
        have he : w (A \ I) + w I = w A := sum_sdiff hi
        change w A - w I ≤ Y at hiy
        exact ⟨I, A \ I, hi, sdiff_subset, disjoint_left.mpr (fun _ h h' =>
          (mem_sdiff.mp h').2 h), hix, by linarith, hiy, by linarith⟩
    · have step (n : ℕ) (hn : n+1 ≤ m) :
          ∃ I J : Finset ℕ, I ⊆ range (n+1) ∧ J ⊆ range (n+1) ∧ Disjoint I J ∧
          w I ≤ X ∧ w J ≤ U ∧ w (range (n+1)) - w I ≤ Y ∧
          w (range (n+1)) - w I - w J ≤ Y - V ∧ t 0 ≤ w J ∧ 0 ≤ w I := by
        induction n with
        | zero =>
          refine ⟨∅, {0}, by simp, by simp, by simp, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
            simp [w] <;> linarith
        | succ n ih =>
          obtain ⟨I, J, hi, hj, hij, hiX, hjU, hY, hk, hj0, hi0⟩ := ih (by omega)
          have hbound := hpre (n+1) hn
          have hpos := (htest (n+1) (mem_range.mpr hn)).1
          have hi' : n+1 ∉ I := fun h => (notMem_range_self) (hi h)
          have hj' : n+1 ∉ J := fun h => (notMem_range_self) (hj h)
          have he : w (range (n+1+1)) = w (range (n+1)) + t (n+1) := sum_range_succ _ _
          have hs := range_subset_range.mpr (Nat.le_succ (n+1))
          by_cases c : w I + t (n+1) ≤ X
          · have hw : w (insert (n+1) I) = t (n+1) + w I := sum_insert hi'
            exact ⟨insert (n+1) I, J, insert_subset (mem_range.mpr (by omega)) (hi.trans hs),
              hj.trans hs, disjoint_insert_left.mpr ⟨hj', hij⟩, by linarith, hjU,
              by linarith, by linarith, hj0, by linarith⟩
          have hy : w (range (n+1+1)) - w I ≤ Y := by unfold Y; linarith
          by_cases ck : w (range (n+1+1)) - w I - w J ≤ Y - V
          · exact ⟨I, J, hi.trans hs, hj.trans hs, hij, hiX, hjU, hy, ck, hj0, hi0⟩
          have hv : w J < V := by linarith
          have hn2 : 2 ≤ n+1 := by
            by_contra! h
            have en : n = 0 := by omega
            subst n
            have hw : w (range (0+1)) = t 0 := by simp [w]
            unfold Y at ck
            linarith
          have ht2 : t (n+1) ≤ U - V := (hanti hn2).trans h2
          have hw : w (insert (n+1) J) = t (n+1) + w J := sum_insert hj'
          exact ⟨I, insert (n+1) J, hi.trans hs, insert_subset (mem_range.mpr (by omega))
            (hj.trans hs), disjoint_insert_right.mpr ⟨hi', hij⟩, hiX, by linarith, hy,
            by linarith, by linarith, hi0⟩
      obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
      obtain ⟨I,J,hi,hj,hij,hix,hju,hy,hk,_,_⟩ := step n le_rfl
      exact ⟨I,J,hi,hj,hij,hix,hju,hy,hk⟩
  obtain ⟨I,J,hi,hj,hij,hix,hju,hy,hk⟩ := finish
  have he : w (A \ (I ∪ J)) + (w I + w J) = w A := by
    unfold w
    rw [← sum_union hij, sum_sdiff (union_subset hi hj)]
  refine ⟨I,J,hi,hj,hij,?_⟩
  dsimp only
  unfold Y D X at hy hk
  unfold V at hk
  unfold X at hix
  unfold U at hju
  unfold D
  constructor
  · linarith
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith
