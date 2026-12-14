import Mathlib

open Finset

theorem Conjectures.Goldbach.AlpogeProbeMarkedAbundantTail : (by
  classical
  exact
    ∀ N D : ℕ, 2 ≤ N → 2 ≤ D →
      ((Finset.Icc 1 (N-1)).filter fun x => ∃ d : ℕ, D ≤ d ∧ (d^2 ∣ x ∨ d^2 ∣ N-x)).card * (D-1) ≤ 2*N) := by
  classical
  intro N D hN hD
  let T := fun d : ℕ => (Finset.Icc 1 (N-1)).filter fun x => ∃ e : ℕ, d ≤ e ∧ e^2 ∣ x
  have bound : ∀ k d : ℕ, N < d + k → 2 ≤ d → (T d).card * (d-1) ≤ N := by
    intro k
    induction k with
    | zero =>
      intro d hk hd
      have hem : T d = ∅ := by
        apply Finset.eq_empty_of_forall_notMem
        intro x hx
        obtain ⟨hI, e, he, hdiv⟩ := Finset.mem_filter.mp hx
        have ⟨h1,h2⟩ := Finset.mem_Icc.mp hI
        have hex : e ≤ x := Nat.le_of_dvd h1 (dvd_trans (dvd_pow_self e (by decide : 2 ≠ 0)) hdiv)
        omega
      rw [hem, card_empty, zero_mul]
      exact Nat.zero_le _
    | succ k ih =>
      intro d hk hd
      have prev : (T (d+1)).card * d ≤ N := by
        simpa using ih (d+1) (by omega) (by omega)
      let S := (Finset.Icc 1 (N/d^2)).image (fun a => a*d^2)
      have hp : 0 < d^2 := by positivity
      have hsub : T d ⊆ S ∪ T (d+1) := by
        intro x hx
        obtain ⟨hI,e,he,hdiv⟩ := Finset.mem_filter.mp hx
        rcases eq_or_lt_of_le he with rfl | h
        · apply Finset.mem_union_left
          obtain ⟨h1,h2⟩ := Finset.mem_Icc.mp hI
          refine Finset.mem_image.mpr ⟨x / d^2, Finset.mem_Icc.mpr ⟨?_,?_⟩, Nat.div_mul_cancel hdiv⟩
          · exact Nat.div_pos (Nat.le_of_dvd h1 hdiv) hp
          · exact Nat.div_le_div_right (by omega : x ≤ N)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hI,e,h,hdiv⟩)
      have hS : S.card ≤ N/d^2 := by
        exact Finset.card_image_le.trans (by simp [Nat.card_Icc])
      have hcard : (T d).card ≤ N/d^2 + (T (d+1)).card :=
        (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_right hS _))
      have hmul : (T d).card * d^2 ≤ N * (d + 1) := by
        calc
          _ ≤ (N/d^2 + (T (d+1)).card) * d^2 := Nat.mul_le_mul_right _ hcard
          _ = d^2 * (N/d^2) + (T (d+1)).card * d * d := by ring
          _ ≤ N + N*d := Nat.add_le_add (Nat.mul_div_le _ _) (Nat.mul_le_mul_right _ prev)
          _ = _ := by ring
      apply Nat.le_of_mul_le_mul_right _ hp
      calc
        _ = (T d).card * d^2 * (d-1) := by ring
        _ ≤ N * (d + 1) * (d-1) := Nat.mul_le_mul_right _ hmul
        _ ≤ N * d^2 := by
          rw [Nat.mul_assoc]
          apply Nat.mul_le_mul_left
          have hd' : d-1+1 = d := by omega
          nlinarith [congrArg (fun z : ℕ => z*d) hd']
  have hT := bound N D (by omega) hD
  have sub : ((Finset.Icc 1 (N-1)).filter fun x => ∃ d : ℕ, D ≤ d ∧ (d^2 ∣ x ∨ d^2 ∣ N-x)) ⊆
      T D ∪ (T D).image (fun x => N-x) := by
    intro x hx
    obtain ⟨hI,d,hd,hdiv⟩ := Finset.mem_filter.mp hx
    obtain ⟨h1,h2⟩ := Finset.mem_Icc.mp hI
    rcases hdiv with h|h
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hI,d,hd,h⟩)
    · apply Finset.mem_union_right
      refine Finset.mem_image.mpr ⟨N-x, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ?_,d,hd,h⟩, ?_⟩ <;> omega
  calc
    _ ≤ ((T D).card + (T D).card) * (D-1) := Nat.mul_le_mul_right _
      ((Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans
        (Nat.add_le_add_left Finset.card_image_le _)))
    _ ≤ 2*N := by rw [Nat.add_mul, two_mul]; exact Nat.add_le_add hT hT
