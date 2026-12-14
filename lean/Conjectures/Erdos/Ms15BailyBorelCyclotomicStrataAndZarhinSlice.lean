import Mathlib

theorem Conjectures.Erdos.Ms15BailyBorelCyclotomicStrataAndZarhinSlice : ((∀ (R : Type) [CommRing R] (n : ℕ) (m : R) (B C : Matrix (Fin n) (Fin n) R),
  C * B = (m - 1) • (1 : Matrix (Fin n) (Fin n) R) →
  let Q : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R :=
    Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) R) B C (m • (1 : Matrix (Fin n) (Fin n) R))
  let U : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R :=
    Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) R) (-B) 0 (1 : Matrix (Fin n) (Fin n) R)
  let L : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R :=
    Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) R) 0 (-C) (1 : Matrix (Fin n) (Fin n) R)
  L * Q * U = 1 ∧ Matrix.det U = 1 ∧ Matrix.det L = 1 ∧ Matrix.det Q = 1) ∧
(∀ (n M0 N1 N2 : ℕ),
  1 ≤ n → 1 ≤ M0 → N1 ≠ N2 →
  (∀ p : ℕ, Nat.Prime p → p ≠ N1 → p ^ (n.factorization p) ≤ M0) →
  (∀ p : ℕ, Nat.Prime p → p ≠ N2 → p ^ (n.factorization p) ≤ M0) →
  1 ≤ (Finset.Icc 1 M0).lcm id ∧
  n ∣ (Finset.Icc 1 M0).lcm id ∧
  n ≤ (Finset.Icc 1 M0).lcm id) ∧
(∀ (ιF P : Type) (fieldDeg : ιF → ℕ) (hasRootOfUnity : ℕ → ιF → Prop)
   (ppavPts : ℕ → ℕ → ιF → Set P),
  (∀ h N : ℕ, 1 ≤ h → Nat.Prime N → 12 * h < N →
    ∀ L : ιF, hasRootOfUnity N L → (ppavPts h N L).Finite) →
  (∀ N : ℕ, Nat.Prime N → ∀ L : ιF,
    hasRootOfUnity N L → ∃ e : ℕ, 1 ≤ e ∧ fieldDeg L = e * (N - 1)) →
  (∀ h N e : ℕ, 1 ≤ h → Nat.Prime N → 12 * h < N → 1 ≤ e →
    ∃ U_e : ℕ, ∀ L : ιF, fieldDeg L = e * (N - 1) → hasRootOfUnity N L →
      Nat.card (ppavPts h N L) ≤ U_e) →
  ∀ h N D : ℕ, 1 ≤ h → Nat.Prime N → 12 * h < N → 1 ≤ D →
    ∃ U : ℕ, 1 ≤ U ∧
      ∀ L : ιF, fieldDeg L ≤ D → hasRootOfUnity N L →
        (ppavPts h N L).Finite ∧ Nat.card (ppavPts h N L) ≤ U)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro R _ n m B C h Q U L
    have he : -(C * B) + m • (1 : Matrix (Fin n) (Fin n) R) = 1 := by
      rw [h, sub_smul, one_smul]
      abel
    have hq : L * Q * U = 1 := by
      dsimp only [L,Q,U]
      rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
      simp only [one_mul, mul_one, neg_mul, he, neg_add_cancel, zero_mul, mul_zero,
        zero_add, Matrix.fromBlocks_one]
      simp [Matrix.fromBlocks_one]
    have hu : U.det = 1 := by
      unfold U; rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul]
    have hl : L.det = 1 := by
      unfold L; rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul]
    refine ⟨hq,hu,hl,?_⟩
    simpa only [Matrix.det_mul, hu, hl, Matrix.det_one, one_mul, mul_one] using
      congrArg Matrix.det hq
  · intro n M a b hn hm hab ha hb
    let S := Finset.Icc 1 M
    have hpos : 0 < S.lcm id := Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr
      (fun x hx => Nat.ne_of_gt (Finset.mem_Icc.mp hx).1))
    have hd : n ∣ S.lcm id := by
      apply (Nat.factorization_prime_le_iff_dvd (Nat.ne_of_gt hn) hpos.ne').mp
      intro p hp
      apply (hp.pow_dvd_iff_le_factorization hpos.ne').mp
      have hle : p ^ n.factorization p ≤ M := by
        by_cases h : p = a
        · exact hb p hp (h.trans_ne hab)
        · exact ha p hp h
      have hmem : p ^ n.factorization p ∈ S :=
        Finset.mem_Icc.mpr ⟨Nat.one_le_of_lt (pow_pos hp.pos _), hle⟩
      exact Finset.dvd_lcm (f := id) hmem
    exact ⟨hpos, hd, Nat.le_of_dvd hpos hd⟩
  · intro F P deg root pts hf he hb h N D hh hp hn _
    choose u hu using fun k : ℕ => hb h N (k+1) hh hp hn (Nat.succ_pos k)
    refine ⟨1 + (Finset.range D).sup u, Nat.le_add_right _ _, ?_⟩
    intro L hL hr
    refine ⟨hf h N hh hp hn L hr, ?_⟩
    obtain ⟨e, he₁, he₂⟩ := he N hp L hr
    cases e with
    | zero => omega
    | succ k =>
      have ht : 1 ≤ N - 1 := by have := hp.two_le; omega
      have hd : k+1 ≤ D := (Nat.le_mul_of_pos_right (k+1) ht).trans (he₂ ▸ hL)
      exact (hu k L he₂ hr).trans ((Finset.le_sup (f := u)
        (Finset.mem_range.mpr hd)).trans (Nat.le_add_left _ _))
