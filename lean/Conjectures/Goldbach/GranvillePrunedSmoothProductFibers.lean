import Mathlib

theorem Conjectures.Goldbach.GranvillePrunedSmoothProductFibers : (by
  classical
  exact ∀ (N c : ℝ) (y : ℕ) (P : Finset (ℕ × ℕ)) (F G : Finset ℕ),
    0 < N → 0 < c → Set.InjOn Prod.fst (P : Set (ℕ × ℕ)) →
    Set.InjOn Prod.snd (P : Set (ℕ × ℕ)) →
    (∀ z ∈ P, z.1 ∈ Nat.smoothNumbers y ∧ z.2 ∈ Nat.smoothNumbers y ∧
      N ^ 2 < (z.1 : ℝ) * z.2 ∧ (z.1 : ℝ) * z.2 ≤ N ^ 2 + c * N) →
    let R := P.filter (fun z => z.1 ∉ F ∧ z.2 ∉ G)
    let U := (Finset.Icc (⌊N ^ 2⌋₊ + 1) ⌊N ^ 2 + c * N⌋₊).filter
      (fun n : ℕ => n ∈ Nat.smoothNumbers y)
    P.card ≤ F.card + G.card + R.card ∧
    (∀ K : ℝ, 0 < K →
      (∀ r ∈ R.image (fun z => z.1 * z.2),
        (((R.filter (fun z => z.1 * z.2 = r)).card : ℝ)) ≤ K) →
      (P.card : ℝ) ≤ (F.card : ℝ) + (G.card : ℝ) + K * (U.card : ℝ))) := by
  classical
  intro N c y P F G _ _ h1 h2 hp R U
  let A := P.filter fun z => z.1 ∈ F
  let B := P.filter fun z => z.2 ∈ G
  have a : A.card ≤ F.card := by
    apply Finset.card_le_card_of_injOn Prod.fst
    · exact fun _ hz => (Finset.mem_filter.mp hz).2
    exact h1.mono (show (A : Set (ℕ × ℕ)) ⊆ P from fun _ h => (Finset.mem_filter.mp h).1)
  have b : B.card ≤ G.card := by
    apply Finset.card_le_card_of_injOn Prod.snd
    · exact fun _ hz => (Finset.mem_filter.mp hz).2
    exact h2.mono (show (B : Set (ℕ × ℕ)) ⊆ P from fun _ h => (Finset.mem_filter.mp h).1)
  have sub : P ⊆ A ∪ B ∪ R := by
    intro z hz
    simp only [A,B,R,Finset.mem_union,Finset.mem_filter,hz,true_and]
    tauto
  have m : P.card ≤ F.card + G.card + R.card := by
    exact (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_right ((Finset.card_union_le _ _).trans (Nat.add_le_add a b)) _))
  refine ⟨m,?_⟩
  intro K hK h
  let I := R.image fun z => z.1*z.2
  have inc : I ⊆ U := by
    intro r hr
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨s,t,l,u⟩ := hp z (Finset.mem_filter.mp hz).1
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_,?_⟩,Nat.mul_mem_smoothNumbers s t⟩
    · apply Nat.succ_le_of_lt
      apply (Nat.floor_lt (sq_nonneg N)).mpr
      simpa only [Nat.cast_mul] using l
    apply Nat.le_floor
    simpa only [Nat.cast_mul] using u
  have q : (R.card : ℝ) ≤ K * U.card := by
    rw [Finset.card_eq_sum_card_image (fun z : ℕ × ℕ => z.1*z.2) R,Nat.cast_sum]
    apply (Finset.sum_le_sum h).trans
    rw [Finset.sum_const,nsmul_eq_mul,mul_comm]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Finset.card_le_card inc)) hK.le
  exact le_trans (by exact_mod_cast m : (P.card:ℝ) ≤ F.card + (G.card:ℝ) + R.card)
    (add_le_add_right q _)
