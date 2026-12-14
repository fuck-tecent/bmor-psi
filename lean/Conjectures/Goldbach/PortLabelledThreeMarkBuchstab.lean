import Mathlib

theorem Conjectures.Goldbach.PortLabelledThreeMarkBuchstab : (by
  classical
  exact
    ∀ (α : Type) (source : Finset α) (value : α → ℕ)
        (primes : Finset ℕ) (h z : ℝ), h ≤ z →
      let survives := fun (w : ℝ) (n : ℕ) =>
        ∀ p ∈ primes, (p : ℝ) < w → ¬ p ∣ n
      let count := fun (s : Finset α) (w : ℝ) =>
        ∑ x ∈ s, if survives w (value x) then (1 : ℤ) else 0
      let interval := fun (w v : ℝ) => primes.filter (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < v)
      let mark := fun (s : Finset α) (p : ℕ) => s.filter (fun x => p ∣ value x)
      count source z = count source h -
        (∑ p ∈ interval h z, count (mark source p) h) +
        (∑ p ∈ interval h z, ∑ q ∈ interval h p, count (mark (mark source p) q) h) -
        ∑ p ∈ interval h z, ∑ q ∈ interval h p, ∑ r ∈ interval h q,
          count (mark (mark (mark source p) q) r) r) := by
  classical
  intro α source value primes h z hhz survives count interval mark
  have step : ∀ (s : Finset α) (w : ℝ), h ≤ w →
        count s w = count s h - ∑ p ∈ interval h w, count (mark s p) p := by
    intro s w hw
    dsimp only [count, mark]
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl ?_
    intro x _
    rw [eq_sub_iff_add_eq, add_comm, ← eq_sub_iff_add_eq]
    by_cases hwx : survives w (value x)
    · have hhx : survives h (value x) :=
        fun q hq hqh => hwx q hq (hqh.trans_le hw)
      rw [ite_eq_left hwx, ite_eq_left hhx, sub_self]
      refine Finset.sum_eq_zero ?_
      intro q hq
      exact ite_eq_right (hwx q (Finset.mem_filter.mp hq).1 (Finset.mem_filter.mp hq).2.2)
    rw [ite_eq_right hwx, sub_zero]
    by_cases hhx : survives h (value x)
    · rw [ite_eq_left hhx]
      have hit : ∃ q ∈ primes, (q : ℝ) < w ∧ q ∣ value x := by
        by_contra hn
        exact hwx fun q hq hqw hd => hn ⟨q, hq, hqw, hd⟩
      obtain ⟨b, hb, hbw, hbd⟩ := hit
      let hits := primes.filter fun q => q ∣ value x
      have hb' : b ∈ hits := Finset.mem_filter.mpr ⟨hb, hbd⟩
      have hn : hits.Nonempty := ⟨b, hb'⟩
      let p := hits.min' hn
      obtain ⟨hp, hd⟩ := Finset.mem_filter.mp (show p ∈ hits from hits.min'_mem hn)
      have least (q : ℕ) (hq : q ∈ primes) (hqd : q ∣ value x) : p ≤ q :=
        hits.min'_le q (Finset.mem_filter.mpr ⟨hq, hqd⟩)
      have hph : h ≤ (p : ℝ) := le_of_not_gt fun hlt => hhx p hp hlt hd
      have hpw : (p : ℝ) < w := lt_of_le_of_lt (Nat.cast_le.mpr (least b hb hbd)) hbw
      have hpi : p ∈ interval h w := Finset.mem_filter.mpr ⟨hp, hph, hpw⟩
      have hps : survives p (value x) := by
        intro q hq hlt hqd
        exact (not_lt_of_ge (Nat.cast_le.mpr (least q hq hqd))) hlt
      rw [Finset.sum_eq_single_of_mem p hpi]
      · rw [ite_eq_left hd, ite_eq_left hps]
      intro q hq hne
      by_cases hqd : q ∣ value x
      · have hpq : p < q := lt_of_le_of_ne (least q (Finset.mem_filter.mp hq).1 hqd) hne.symm
        have hqs : ¬ survives q (value x) := fun hs => hs p hp (Nat.cast_lt.mpr hpq) hd
        rw [ite_eq_left hqd, ite_eq_right hqs]
      exact ite_eq_right hqd
    rw [ite_eq_right hhx]
    refine Finset.sum_eq_zero ?_
    intro q hq
    have hqs : ¬ survives q (value x) := by
      intro hs
      exact hhx fun b hb hlt => hs b hb (hlt.trans_le (Finset.mem_filter.mp hq).2.1)
    simp only [ite_eq_right hqs, ite_self]
  have expand :
      (∑ p ∈ interval h z, count (mark source p) p) =
      (∑ p ∈ interval h z, count (mark source p) h) -
        ((∑ p ∈ interval h z, ∑ q ∈ interval h p, count (mark (mark source p) q) h) -
          ∑ p ∈ interval h z, ∑ q ∈ interval h p, ∑ r ∈ interval h q,
            count (mark (mark (mark source p) q) r) r) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl ?_
    intro p hp
    rw [step (mark source p) p (Finset.mem_filter.mp hp).2.1]
    congr 1
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl ?_
    intro q hq
    exact step (mark (mark source p) q) q (Finset.mem_filter.mp hq).2.1
  rw [step source z hhz, expand]
  abel
