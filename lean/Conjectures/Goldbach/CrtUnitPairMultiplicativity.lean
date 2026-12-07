import Mathlib

theorem Conjectures.Goldbach.CrtUnitPairMultiplicativity : (by
    classical
    exact ∀ (m n a : ℕ) [NeZero m] [NeZero n] [NeZero (m * n)],
      Nat.Coprime m n → 1 < m → 1 < n →
      (Finset.univ.filter (fun pq : ZMod (m * n) × ZMod (m * n) =>
        IsUnit pq.1 ∧ IsUnit pq.2 ∧ pq.1 + pq.2 = (a : ZMod (m * n)))).card =
      (Finset.univ.filter (fun pq : ZMod m × ZMod m =>
        IsUnit pq.1 ∧ IsUnit pq.2 ∧ pq.1 + pq.2 = (a : ZMod m))).card *
      (Finset.univ.filter (fun pq : ZMod n × ZMod n =>
        IsUnit pq.1 ∧ IsUnit pq.2 ∧ pq.1 + pq.2 = (a : ZMod n))).card) := by
  classical
  intro m n a _ _ _ hcop _ _
  let e : ZMod (m * n) ≃+* ZMod m × ZMod n := ZMod.chineseRemainder hcop
  have ha : e (a : ZMod (m * n)) = ((a : ZMod m), (a : ZMod n)) := by
    rw [map_natCast]
    rfl
  rw [← Finset.card_product]
  refine Finset.card_bij
    (fun pq _ => (((e pq.1).1, (e pq.2).1), ((e pq.1).2, (e pq.2).2))) ?_ ?_ ?_
  · intro pq hpq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hpq
    rcases hpq with ⟨hu1, hu2, hsum⟩
    have he1 : IsUnit (e pq.1) := hu1.map e.toRingHom
    have he2 : IsUnit (e pq.2) := hu2.map e.toRingHom
    rw [Prod.isUnit_iff] at he1 he2
    have hsum' : e pq.1 + e pq.2 = ((a : ZMod m), (a : ZMod n)) := by
      rw [← map_add, hsum, ha]
    have hsum1 : (e pq.1).1 + (e pq.2).1 = (a : ZMod m) := congrArg Prod.fst hsum'
    have hsum2 : (e pq.1).2 + (e pq.2).2 = (a : ZMod n) := congrArg Prod.snd hsum'
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨⟨he1.1, he2.1, hsum1⟩, ⟨he1.2, he2.2, hsum2⟩⟩
  · intro pq1 _ pq2 _ h
    have h11 : (e pq1.1).1 = (e pq2.1).1 := congrArg (fun t => t.1.1) h
    have h12 : (e pq1.1).2 = (e pq2.1).2 := congrArg (fun t => t.2.1) h
    have h21 : (e pq1.2).1 = (e pq2.2).1 := congrArg (fun t => t.1.2) h
    have h22 : (e pq1.2).2 = (e pq2.2).2 := congrArg (fun t => t.2.2) h
    have hp1 : pq1.1 = pq2.1 := e.injective (Prod.ext h11 h12)
    have hp2 : pq1.2 = pq2.2 := e.injective (Prod.ext h21 h22)
    exact Prod.ext hp1 hp2
  · intro b hb
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hb
    rcases hb with ⟨⟨hu11, hu12, hsum1⟩, ⟨hu21, hu22, hsum2⟩⟩
    refine ⟨(e.symm (b.1.1, b.2.1), e.symm (b.1.2, b.2.2)), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have h1 : IsUnit (b.1.1, b.2.1) := Prod.isUnit_iff.mpr ⟨hu11, hu21⟩
      have h2 : IsUnit (b.1.2, b.2.2) := Prod.isUnit_iff.mpr ⟨hu12, hu22⟩
      have hu1 : IsUnit (e.symm (b.1.1, b.2.1)) := h1.map e.symm.toRingHom
      have hu2 : IsUnit (e.symm (b.1.2, b.2.2)) := h2.map e.symm.toRingHom
      have hsum : e.symm (b.1.1, b.2.1) + e.symm (b.1.2, b.2.2) = (a : ZMod (m * n)) := by
        apply e.injective
        rw [map_add, e.apply_symm_apply, e.apply_symm_apply, ha]
        exact Prod.ext hsum1 hsum2
      exact ⟨hu1, hu2, hsum⟩
    · simp only [e.apply_symm_apply]
