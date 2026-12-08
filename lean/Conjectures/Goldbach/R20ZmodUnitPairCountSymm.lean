import Mathlib

theorem Conjectures.Goldbach.R20ZmodUnitPairCountSymm : (by
    classical
    exact ∀ (n : ℕ) [NeZero n] (c : ZMod n),
      ((Finset.univ : Finset (ZMod n × ZMod n)).filter
        (fun x => IsUnit x.1 ∧ IsUnit x.2 ∧ x.1 + x.2 = c)).card =
      ((Finset.univ : Finset (ZMod n × ZMod n)).filter
        (fun x => IsUnit x.1 ∧ IsUnit x.2 ∧ x.1 + x.2 = -c)).card) := by
  intro n _ c
  refine Finset.card_bij (fun p hp => (-p.1, -p.2)) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    refine ⟨hp.1.neg, hp.2.1.neg, ?_⟩
    rw [← neg_add, hp.2.2]
  · intro p1 hp1 p2 hp2 h
    simpa using congrArg (fun q : ZMod n × ZMod n => (-q.1, -q.2)) h
  · intro q hq
    refine ⟨(-q.1, -q.2), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
      refine ⟨hq.1.neg, hq.2.1.neg, ?_⟩
      rw [← neg_add, hq.2.2, neg_neg]
    · simp

