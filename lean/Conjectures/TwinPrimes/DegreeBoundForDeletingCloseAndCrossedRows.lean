import Mathlib

theorem Conjectures.TwinPrimes.DegreeBoundForDeletingCloseAndCrossedRows : (by
  classical
  exact
    ∀ (s P U h : ℕ) (A : Finset (ℕ × ℕ)), 0 < P →
      (∀ a ∈ A, a.1.Prime ∧ 2 < a.1 ∧ P ≤ a.1 ∧ 1 ≤ a.2 ∧ a.2 ≤ U ∧
        2 < a.2*s ∧ a.1 ∣ a.2*s-2) →
      (∀ r : ℕ, (A.filter (fun b => b.2 = r)).card ≤ 7) →
      ∀ a ∈ A, (A.filter (fun b => Nat.dist a.2 b.2 ≤ h ∨ a.1 = b.1 ∨
        a.1 = b.2 ∨ a.2 = b.1)).card ≤ 7*(2*h+1)+7+2*(1+U/P)) := by
  classical
  intro s P U h A hP rows cap a _ha
  let F := fun p : ℕ => A.filter (fun b => b.1 = p)
  let R := fun r : ℕ => A.filter (fun b => b.2 = r)
  have sep (x y : ℕ × ℕ) (hx : x ∈ A) (hy : y ∈ A)
      (he : x.1 = y.1) (hlt : x.2 < y.2) : x.2 / P < y.2 / P := by
    obtain ⟨hp, ht, hl, _, _, hx2, dx⟩ := rows x hx
    obtain ⟨_, _, _, _, _, hy2, dy⟩ := rows y hy
    rw [← he] at dy
    have ns : ¬ x.1 ∣ s := by
      intro hs
      have hd := Nat.dvd_sub (hs.mul_left x.2) dx
      rw [show x.2 * s - (x.2 * s - 2) = 2 by omega] at hd
      exact (Nat.not_le_of_lt ht) (Nat.le_of_dvd (by decide) hd)
    have hd := Nat.dvd_sub dy dx
    rw [show y.2 * s - 2 - (x.2 * s - 2) = (y.2 - x.2) * s by
      rw [Nat.sub_mul]
      omega] at hd
    have gap := hl.trans (Nat.le_of_dvd (Nat.sub_pos_of_lt hlt)
      ((hp.dvd_mul.mp hd).resolve_right ns))
    change (x.2 / P).succ ≤ y.2 / P
    apply (Nat.le_div_iff_mul_le hP).mpr
    rw [Nat.succ_mul]
    have := Nat.div_mul_le_self x.2 P
    omega
  have first (p : ℕ) : (F p).card ≤ 1 + U / P := by
    rw [Nat.add_comm 1, ← Finset.card_range (U / P + 1)]
    apply Finset.card_le_card_of_injOn (fun b : ℕ × ℕ => b.2 / P)
    · intro b hb
      change b ∈ A.filter (fun z => z.1 = p) at hb
      have ub : b.2 ≤ U := (rows b (Finset.mem_filter.mp hb).1).2.2.2.2.1
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right ub))
    · intro x hx y hy eq
      change x ∈ A.filter (fun z => z.1 = p) at hx
      change y ∈ A.filter (fun z => z.1 = p) at hy
      obtain ⟨hxA, hxp⟩ := Finset.mem_filter.mp hx
      obtain ⟨hyA, hyp⟩ := Finset.mem_filter.mp hy
      have he : x.1 = y.1 := hxp.trans hyp.symm
      refine Prod.ext he (le_antisymm ?_ ?_)
      · exact le_of_not_gt fun lt => (sep y x hyA hxA he.symm lt).ne eq.symm
      · exact le_of_not_gt fun lt => (sep x y hxA hyA he lt).ne eq
  let I := Finset.range (2*h+1)
  let B := I.biUnion (fun i => R (a.2 + i - h))
  have near : B.card ≤ 7*(2*h+1) := by
    calc
      B.card ≤ ∑ i ∈ I, (R (a.2 + i - h)).card := Finset.card_biUnion_le
      _ ≤ ∑ _i ∈ I, (7 : ℕ) := Finset.sum_le_sum fun i _ => cap (a.2 + i - h)
      _ = _ := by simp [I, Nat.mul_comm]
  have cover : (A.filter (fun b => Nat.dist a.2 b.2 ≤ h ∨ a.1 = b.1 ∨
      a.1 = b.2 ∨ a.2 = b.1)) ⊆ (B ∪ R a.1) ∪ (F a.1 ∪ F a.2) := by
    intro b hb
    obtain ⟨hm, hd | he | he | he⟩ := Finset.mem_filter.mp hb
    · unfold Nat.dist at hd
      apply Finset.mem_union.mpr
      left
      apply Finset.mem_union.mpr
      left
      refine Finset.mem_biUnion.mpr ⟨b.2 + h - a.2, Finset.mem_range.mpr ?_, ?_⟩
      · omega
      · exact Finset.mem_filter.mpr ⟨hm, show b.2 = a.2 + (b.2 + h - a.2) - h by omega⟩
    · exact Finset.mem_union.mpr (.inr (Finset.mem_union.mpr
        (.inl (Finset.mem_filter.mpr ⟨hm, he.symm⟩))))
    · exact Finset.mem_union.mpr (.inl (Finset.mem_union.mpr
        (.inr (Finset.mem_filter.mpr ⟨hm, he.symm⟩))))
    · exact Finset.mem_union.mpr (.inr (Finset.mem_union.mpr
        (.inr (Finset.mem_filter.mpr ⟨hm, he.symm⟩))))
  refine (Finset.card_le_card cover).trans ((Finset.card_union_le _ _).trans ?_)
  rw [two_mul (1 + U / P)]
  exact Nat.add_le_add
    ((Finset.card_union_le _ _).trans (Nat.add_le_add near (cap a.1)))
    ((Finset.card_union_le _ _).trans (Nat.add_le_add (first a.1) (first a.2)))
