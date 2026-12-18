import Conjectures.Cuts.Refuteef134a5ee38b1499f7090b13.Match

/- Counterexample at k = 23. The two bit tables are checked against
   Eratosthenes progressions in DoneX and DoneY. Count proves the
   exact 17-bit lane sum. Entries and cuts are checked in the kernel
   by the Proof modules. Algebra explains the covariance identity
   used to discard cuts before counting their joint events. -/
open Rev23

theorem Conjectures.Cuts.Refuteef134a5ee38b1499f7090b13 : ¬ (by
  classical
  exact
    ∀ k : ℕ, 20 ≤ k →
      let N : ℕ := 2 ^ k
      ∀ n : ℕ, N ≤ n → n < 2*N → Even n →
        let P := (Finset.Icc 5 (N/2)).filter (fun p => Nat.Prime p ∧ Nat.Prime (n-p))
        let cov := fun S : Finset ℕ => fun i j : ℕ =>
          let A := S.filter (fun p => Nat.Prime (p+6*i))
          let B := S.filter (fun p => Nat.Prime (n-p+6*j))
          (S.card : ℤ) * (A ∩ B).card - (A.card : ℤ) * B.card
        ∃ i j m c : ℕ, 1 ≤ i ∧ i ≤ 2*k ∧ 1 ≤ j ∧ j ≤ 2*k ∧
          4 ≤ m ∧ m ≤ k ∧ 0 < c ∧ c < m ∧
          0 < cov P i j ∧ cov (P.filter (fun p => p % m < c)) i j < 0 ∧
          cov (P.filter (fun p => c ≤ p % m)) i j < 0) := by
  intro h
  obtain ⟨i,j,m,c,hi,ha,hj,hb,hm,hu,hc,hl,t,p,q⟩ :=
    h 23 (by decide) 8408400 (by decide) (by decide) ⟨4204200,by decide⟩
  refine no_flip hm hu hc hl hi ha hj hb ?_ ?_ ?_
  · rw [actual _ hi hj]; exact t
  · rw [actual _ hi hj]; exact p
  · rw [actual _ hi hj]; exact q
