import Mathlib

open Finset

private lemma separateEnergy (A : ℕ → ℕ) (one : A 1 = 1)
    (recA : ∀ j, A (j+2) = 2 * A (j+1) + A j)
    (S T : Finset ℕ) (hs : S.Nonempty) (ht : T.Nonempty)
    (ps : ∀ i ∈ S, 1 ≤ i) (pt : ∀ i ∈ T, 1 ≤ i)
    (hd : Disjoint S T) : ∑ i ∈ S, A i ≠ ∑ i ∈ T, A i := by
  have bound (m : ℕ) : (∑ i ∈ range m, A (i+1)) < A (m+1) := by
    induction m with
    | zero => simp [one]
    | succ m ih =>
      rw [sum_range_succ, recA m]
      omega
  have lt (U W : Finset ℕ) (hu : U.Nonempty) (hw : W.Nonempty)
      (pu : ∀ i ∈ U, 1 ≤ i) (pw : ∀ i ∈ W, 1 ≤ i)
      (h : U.max' hu < W.max' hw) : ∑ i ∈ U, A i < ∑ i ∈ W, A i := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero
      (Nat.ne_of_gt (pw _ (max'_mem W hw)))
    have sub : U ⊆ (range m).image (fun i => i+1) := by
      intro i hi
      have := le_max' U i hi
      have := pu i hi
      exact mem_image.mpr ⟨i-1, mem_range.mpr (by omega), by omega⟩
    apply lt_of_le_of_lt (sum_le_sum_of_subset sub)
    rw [sum_image (by intro a _ b _ e; exact Nat.succ.inj e)]
    apply lt_of_lt_of_le (bound m)
    exact single_le_sum (f := A) (fun _ _ => Nat.zero_le _) (show m.succ ∈ W by rw [← hm]; exact max'_mem W hw)
  rcases lt_trichotomy (S.max' hs) (T.max' ht) with h|h|h
  · exact (lt S T hs ht ps pt h).ne
  · exact (Finset.disjoint_left.mp hd (max'_mem S hs) (h.symm ▸ max'_mem T ht)).elim
  · exact (lt T S ht hs pt ps h).ne'

private lemma energyPairs (I : Finset ℕ) (F : Finset (Finset ℕ))
    (sub : ∀ S ∈ F, S ⊆ I) (sz : ∀ S ∈ F, S.card = 5)
    (meet : ∀ S ∈ F, ∀ T ∈ F, ¬Disjoint S T) :
    F.card^2 + 4*F.card ≤ ∑ i ∈ I, (F.filter (fun S => i ∈ S)).card ^ 2 := by
  classical
  let b := fun (i : ℕ) (S : Finset ℕ) => if i ∈ S then 1 else 0
  have eq (i : ℕ) : (F.filter (fun S => i ∈ S)).card ^ 2 =
      ∑ S ∈ F, ∑ T ∈ F, b i S * b i T := by
    simp only [← mul_sum, ← sum_mul, b, ← sum_filter, sum_const, smul_eq_mul, mul_one, sq]
  simp_rw [eq]
  rw [sum_comm]
  calc
    _ = ∑ S ∈ F, ∑ T ∈ F, (1 + if S = T then 4 else 0) := by
      simp [sum_add_distrib, sum_ite_eq, sq, mul_comm]
    _ ≤ _ := by
      refine sum_le_sum fun S hs => ?_
      rw [sum_comm (s := I)]
      refine sum_le_sum fun T ht => ?_
      have e : (∑ i ∈ I, b i S * b i T) = (S ∩ T).card := by
        have ef : I.filter (fun i => i ∈ S ∩ T) = S ∩ T := by
          ext i
          exact mem_filter.trans (and_iff_right_of_imp fun hi => sub S hs (mem_inter.mp hi).1)
        rw [← ef, card_filter]
        refine sum_congr rfl fun i _ => ?_
        by_cases h : i ∈ S <;> simp [b,h]
      rw [e]
      by_cases h : S = T
      · subst T
        simp [sz S hs]
      · simpa [h] using (card_pos.mpr (not_disjoint_iff_nonempty_inter.mp (meet S hs T ht)))

theorem Conjectures.Goldbach.Gs06EnergyBridge : (by
  classical
  exact
    let A := fun i : ℕ => (Nat.rec (motive := fun _ => ℕ × ℕ) (1,1) (fun _ z => (z.2,2*z.2+z.1)) i).1
    let V := fun S : Finset ℕ => ∑ i ∈ S, A i
    let H := fun k n : ℕ => ((Finset.Icc 1 k).powersetCard 5).filter (fun S =>
      5≤V S ∧ V S<2^k/2 ∧ Nat.Prime (V S) ∧ Nat.Prime (n-V S))
    ∀ k n : ℕ,
      let F := H k n
      let d := fun i : ℕ => (F.filter (fun S => i∈S)).card
      (∑ i∈Finset.Icc 1 k,(d i)^2)<F.card^2+4*F.card → ∃ S∈F, ∃ T∈F, Disjoint S T ∧ V S≠V T) := by
  classical
  intro A V H k n F d h
  have info (S) (hs : S ∈ F) := mem_powersetCard.mp (mem_filter.mp hs).1
  have pos (S) (hs : S ∈ F) (i) (hi : i ∈ S) := (mem_Icc.mp ((info S hs).1 hi)).1
  have ne (S) (hs : S ∈ F) : S.Nonempty := card_pos.mp (by rw [(info S hs).2]; decide)
  by_contra no
  apply h.not_ge
  refine energyPairs _ F (fun S hs => (info S hs).1) (fun S hs => (info S hs).2) ?_
  intro S hs T ht hd
  exact no ⟨S, hs, T, ht, hd, separateEnergy A rfl (fun j => rfl) S T
    (ne S hs) (ne T ht) (pos S hs) (pos T ht) hd⟩
