import Mathlib

namespace PortFiber

open Polynomial

noncomputable section

variable {K : Type} [Field K]

lemma deg_lt (p : K[X]) (n : ℕ) (h : p = 0 ∨ p.natDegree < n) : p.degree < n := by
  rcases eq_or_ne p 0 with h0 | h0
  · rw [h0, degree_zero]
    exact WithBot.bot_lt_coe _
  · rcases h with h | h
    · exact absurd h h0
    · exact (natDegree_lt_iff_degree_lt h0).mp h

lemma card_degreeLT [Fintype K] (n : ℕ) : Nat.card (degreeLT K n) = Fintype.card K ^ n := by
  classical
  rw [Nat.card_congr (degreeLTEquiv K n).toEquiv, Nat.card_eq_fintype_card, Fintype.card_fun,
    Fintype.card_fin]

theorem fiber [Fintype K] (D : K[X]) (k : ℕ) (hD : D.Monic) (hk : D.natDegree ≤ k)
    (c : K[X] ⧸ Ideal.span ({D} : Set K[X])) :
    Nat.card {w : degreeLT K k //
        Ideal.Quotient.mk (Ideal.span ({D} : Set K[X])) (w : K[X]) = c} =
      Fintype.card K ^ (k - D.natDegree) := by
  classical
  obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective c
  set r0 := p %ₘ D with hr0
  have hmk : Ideal.Quotient.mk (Ideal.span ({D} : Set K[X])) r0 = c := by
    rw [← hp, Ideal.Quotient.eq, Ideal.mem_span_singleton]
    refine ⟨-(p /ₘ D), ?_⟩
    have := modByMonic_add_div p D
    rw [hr0]
    linear_combination this
  have hr0d : r0.degree < k := by
    refine lt_of_lt_of_le (degree_modByMonic_lt p hD) ?_
    rw [degree_eq_natDegree hD.ne_zero]
    exact_mod_cast hk
  have hmem : ∀ q : K[X], q.degree < (k - D.natDegree : ℕ) → (r0 + D * q).degree < k := by
    intro q hq
    refine lt_of_le_of_lt (degree_add_le _ _) (max_lt hr0d ?_)
    apply deg_lt
    rcases eq_or_ne q 0 with h0 | h0
    · left; rw [h0, mul_zero]
    · right
      rw [natDegree_mul hD.ne_zero h0]
      have := (natDegree_lt_iff_degree_lt h0).mpr hq
      omega
  let f : degreeLT K (k - D.natDegree) → {w : degreeLT K k //
      Ideal.Quotient.mk (Ideal.span ({D} : Set K[X])) (w : K[X]) = c} := fun q =>
    ⟨⟨r0 + D * q.1, mem_degreeLT.mpr (hmem q.1 (mem_degreeLT.mp q.2))⟩, by
      show Ideal.Quotient.mk (Ideal.span ({D} : Set K[X])) (r0 + D * q.1) = c
      rw [← hmk, Ideal.Quotient.eq, Ideal.mem_span_singleton]
      exact ⟨q.1, by ring⟩⟩
  have hinj : Function.Injective f := by
    intro q q' h
    have h1 : r0 + D * q.1 = r0 + D * q'.1 := congrArg (fun w => ((w.1 : degreeLT K k) : K[X])) h
    have h2 : D * q.1 = D * q'.1 := add_left_cancel h1
    exact Subtype.ext (mul_left_cancel₀ hD.ne_zero h2)
  have hsurj : Function.Surjective f := by
    rintro ⟨⟨w, hw⟩, hwc⟩
    have hwc' : Ideal.Quotient.mk (Ideal.span ({D} : Set K[X])) w = c := hwc
    rw [← hmk, Ideal.Quotient.eq, Ideal.mem_span_singleton] at hwc'
    obtain ⟨q, hq⟩ := hwc'
    have hwd : (w - r0).degree < k :=
      lt_of_le_of_lt (degree_sub_le _ _) (max_lt (mem_degreeLT.mp hw) hr0d)
    have hqd : q.degree < (k - D.natDegree : ℕ) := by
      apply deg_lt
      rcases eq_or_ne q 0 with h0 | h0
      · exact Or.inl h0
      · right
        have hne : w - r0 ≠ 0 := by rw [hq]; exact mul_ne_zero hD.ne_zero h0
        have h1 := (natDegree_lt_iff_degree_lt hne).mpr hwd
        rw [hq, natDegree_mul hD.ne_zero h0] at h1
        omega
    refine ⟨⟨q, mem_degreeLT.mpr hqd⟩, ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    show r0 + D * q = w
    linear_combination -hq
  rw [← Nat.card_congr (Equiv.ofBijective f ⟨hinj, hsurj⟩), card_degreeLT]

end

end PortFiber

theorem Conjectures.Goldbach.PortPolynomialFrequencyFiberCardinality : (by
  classical
  exact
    ∀ (K : Type) [Field K] [Fintype K] (D : Polynomial K) (k : ℕ),
      D.Monic → D.natDegree ≤ k →
      ∀ c : Polynomial K ⧸ Ideal.span ({D} : Set (Polynomial K)),
        Nat.card {w : Polynomial.degreeLT K k //
            Ideal.Quotient.mk (Ideal.span ({D} : Set (Polynomial K))) (w : Polynomial K) = c} =
          Fintype.card K ^ (k - D.natDegree)) := by
  intro K _ _ D k hD hk c
  exact PortFiber.fiber D k hD hk c
