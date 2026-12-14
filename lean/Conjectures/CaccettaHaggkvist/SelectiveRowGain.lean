import Mathlib

theorem Conjectures.CaccettaHaggkvist.SelectiveRowGain : (by
  classical
  exact ∀ (k : ℕ) (V : Type) [Fintype V] [Nonempty V],
    let Rel : Type := V → V → Prop
    let Out : Rel → V → Finset V := fun A v => Finset.univ.filter (A v)
    let Vec : Type := V → ℚ
    let Mass : Vec → Finset V → ℚ := fun z S => ∑ i ∈ S, z i
    let Tot : Vec → ℚ := fun z => ∑ i, z i
    let Hit : Rel → Vec → V → ℚ := fun A z i => Mass z (Out A i)
    let Act : Rel → Vec → Vec := fun A z i => (k : ℚ) * Hit A z i - Tot z
    let Clone : Type := V × Fin (k+1)
    let Lex : Rel → Clone → Clone → Prop := fun A p q => A p.1 q.1 ∨ (p.1 = q.1 ∧ q.2.val = (p.2.val + 1) % (k+1))
    let Fib : Vec → Finset V → Finset Clone := fun z U => Finset.univ.filter (fun p => 0 < z p.1 ∧ (p.1 ∈ U → p.2.val = 0))
    let Share : Vec → Finset V → Clone → ℚ := fun z U p => if p.1 ∈ U then z p.1 else z p.1 / ((k : ℚ) + 1)
    (2 ≤ k → ∀ A, (∀ i, ¬ A i i) → ∀ z : Vec, (∀ i, 0 ≤ z i) → ∀ U, (∀ i, Act A z i = if i ∈ U then 1 else 0) → ∀ p ∈ Fib z U, (∑ q ∈ Fib z U, Share z U q) < (k : ℚ) * ∑ q ∈ (Fib z U).filter (Lex A p), Share z U q)) := by
  classical
  intro k V _ _ Rel Out Vec Mass Tot Hit Act Clone Lex Fib Share hk A hA z hz U hact p hp
  have hy (j : Fin (k + 1)) : j.val = 0 ↔ j = 0 := by
    exact ⟨fun h => Fin.ext h, fun h => by rw [h]; rfl⟩
  have acc : ∀ S : Finset V,
      (∑ q ∈ (Fib z U).filter (fun q => q.1 ∈ S), Share z U q) = Mass z S := by
    intro S
    unfold Fib Share Mass
    have hmass : (∑ i ∈ S, z i) = ∑ i : V, if i ∈ S then z i else 0 := by
      rw [Finset.sum_ite_mem, Finset.univ_inter]
    rw [Finset.filter_filter, Finset.sum_filter, Fintype.sum_prod_type, hmass]
    refine Finset.sum_congr rfl ?_
    intro v _
    by_cases hs : v ∈ S
    · by_cases h : 0 < z v
      · by_cases hu : v ∈ U
        · simp [hs, h, hu, hy]
        · simp [hs, h, hu]
          field_simp
      · have h0 := le_antisymm (le_of_not_gt h) (hz v)
        simp [h0]
    · simp [hs]
  have total : (∑ q ∈ Fib z U, Share z U q) = Tot z := by
    have h := acc Finset.univ
    rw [Finset.filter_true_of_mem (fun q _ => Finset.mem_univ q.1)] at h
    exact h
  let S := (Fib z U).filter (fun q => q.1 ∈ Out A p.1)
  let T := (Fib z U).filter (Lex A p)
  have sub : S ⊆ T := by
    intro q hq
    obtain ⟨hf, ho⟩ := Finset.mem_filter.mp hq
    exact Finset.mem_filter.mpr ⟨hf, .inl (Finset.mem_filter.mp ho).2⟩
  have paid : (∑ q ∈ S, Share z U q) = Hit A z p.1 := acc _
  have paid' : (∑ q ∈ T, Share z U q) =
      (∑ q ∈ T \ S, Share z U q) + Hit A z p.1 := by
    rw [← paid, Finset.sum_sdiff sub]
  have pos : ∀ q ∈ T \ S, 0 < Share z U q := by
    intro q hq
    have he := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hq).1).1
    have hv := (Finset.mem_filter.mp he).2.1
    dsimp only [Share]
    split
    · exact hv
    · exact div_pos hv (by positivity)
  rw [total, paid']
  have ha := hact p.1
  dsimp only [Act] at ha
  have hk' : 0 < (k : ℚ) := by exact_mod_cast (show 0 < k by omega)
  by_cases hpu : p.1 ∈ U
  · rw [ite_eq_left hpu] at ha
    have h0 := Finset.sum_nonneg (s := T \ S) (f := Share z U)
      (fun q hq => (pos q hq).le)
    linarith [mul_nonneg hk'.le h0]
  · rw [ite_eq_right hpu] at ha
    let q : Clone := (p.1, ⟨(p.2.val + 1) % (k+1), Nat.mod_lt _ (by omega)⟩)
    have hq : q ∈ T \ S := by
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨?_, .inr ⟨rfl, rfl⟩⟩, ?_⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2.1,
          fun h => False.elim (hpu h)⟩
      · intro h
        exact hA p.1 (Finset.mem_filter.mp (Finset.mem_filter.mp h).2).2
    have h0 := Finset.sum_pos' (s := T \ S) (f := Share z U)
      (fun q hq => (pos q hq).le) ⟨q, hq, pos q hq⟩
    linarith [mul_pos hk' h0]
