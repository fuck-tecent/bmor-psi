import Mathlib

-- Independent proof. Original statement in
-- https://github.com/Nero-17/Improved-sieve-for-the-finite-range-of-the-1-plus-2-Goldbach-problem/blob/7403b9ed8d6842ffe3c2a7c703322b8fec0f0d6b/lean-section4-middle-high/src/ChenSections/LowerCounting.lean#L324

theorem Conjectures.Goldbach.PortOrdinarySieveDivisibilityScore : (by
  classical
  exact
    ∀ (complements : Finset ℕ) (weight : ℕ → ℝ) (M : ℕ) (z y : ℝ),
      (∀ m ∈ complements, 0 < m) → (∀ m ∈ complements, m ≤ M) →
      (∀ m ∈ complements, ∀ q ∈ m.primeFactors, z < (q : ℝ)) →
      let sievePrimes : (ℕ → Prop) → Finset ℕ := fun P =>
        (Finset.range (M + 1)).filter (fun q : ℕ => q.Prime ∧ z < (q : ℝ) ∧ P q)
      let divWeight : ℕ → ℝ := fun d => ∑ m ∈ complements, if d ∣ m then weight m else 0
      let coeff : ℕ → ℝ := fun m =>
        let medium := m.primeFactors.filter (fun q : ℕ => (q : ℝ) ≤ y)
        let large := m.primeFactors.filter (fun q : ℕ => ¬ (q : ℝ) ≤ y)
        1 - ((medium.card : ℝ) + (((medium.filter (fun q : ℕ => q*q ∣ m)).card : ℕ) : ℝ)) / 2 -
          (((large.filter (fun q : ℕ => q*q ∣ m)).card : ℕ) : ℝ)
      (∑ m ∈ complements, weight m * coeff m) =
        divWeight 1 -
        (∑ q ∈ sievePrimes (fun q => (q : ℝ) ≤ y), (divWeight q + divWeight (q*q))) / 2 -
        ∑ q ∈ sievePrimes (fun q => ¬ (q : ℝ) ≤ y), divWeight (q*q)) := by
  classical
  intro s w M z y hm hM hz P W coeff
  have hq (m : ℕ) (hs : m ∈ s) (f : ℕ → Prop) (q : ℕ) :
      (q ∈ P f ∧ q ∣ m) ↔ q ∈ m.primeFactors.filter f := by
    simp only [P, Finset.mem_filter, Finset.mem_range, Nat.mem_primeFactors]
    constructor
    · rintro ⟨⟨_,hp,_,hf⟩,hd⟩
      exact ⟨⟨hp, hd, (hm m hs).ne'⟩, hf⟩
    · rintro ⟨⟨hp, hd, hn⟩,hf⟩
      exact ⟨⟨Nat.lt_succ_of_le ((Nat.le_of_dvd (hm m hs) hd).trans (hM m hs)), hp,
        hz _ hs _ (Nat.mem_primeFactors.mpr ⟨hp,hd,hn⟩), hf⟩, hd⟩
  have reg (m : ℕ) (hs : m ∈ s) (f : ℕ → Prop) :
      (∑ q ∈ P f, if q ∣ m then w m else 0) =
      (m.primeFactors.filter f).card * w m := by
    have h : (P f).filter (fun q => q ∣ m) = m.primeFactors.filter f := by
      ext q
      rw [Finset.mem_filter, hq m hs]
    rw [← Finset.sum_filter, h, Finset.sum_const, nsmul_eq_mul]
  have sqr (m : ℕ) (hs : m ∈ s) (f : ℕ → Prop) :
      (∑ q ∈ P f, if q*q ∣ m then w m else 0) =
      ((m.primeFactors.filter f).filter (fun q => q*q ∣ m)).card * w m := by
    have h : (P f).filter (fun q => q*q ∣ m) =
        (m.primeFactors.filter f).filter (fun q => q*q ∣ m) := by
      ext q
      conv_lhs => rw [Finset.mem_filter]
      conv_rhs => rw [Finset.mem_filter, ← hq m hs]
      exact ⟨fun h => ⟨⟨h.1, (dvd_mul_right q q).trans h.2⟩, h.2⟩, fun h => ⟨h.1.1,h.2⟩⟩
    rw [← Finset.sum_filter, h, Finset.sum_const, nsmul_eq_mul]
  have full : W 1 = ∑ m ∈ s, w m := by simp [W]
  have foo (f : ℕ → Prop) :
      (∑ q ∈ P f, W q) = ∑ m ∈ s, (m.primeFactors.filter f).card * w m := by
    unfold W
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun m hm => reg m hm f)
  have bar (f : ℕ → Prop) :
      (∑ q ∈ P f, W (q*q)) = ∑ m ∈ s,
        ((m.primeFactors.filter f).filter (fun q => q*q ∣ m)).card * w m := by
    unfold W
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun m hm => sqr m hm f)
  rw [full, Finset.sum_add_distrib, foo, bar, bar, ← Finset.sum_add_distrib,
    Finset.sum_div, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro m _
  unfold coeff
  dsimp only
  ring_nf
  congr! 14
