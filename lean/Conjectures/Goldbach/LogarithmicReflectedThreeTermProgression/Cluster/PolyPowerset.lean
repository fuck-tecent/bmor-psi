import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.Cluster.AtomSet

/- Derived from FixedDiameterClusterPowerExceptions.PolyPowerset in the same project. -/

/-! Change the index of a finite polynomial between sets of primes and
squarefree denominators, separating the empty product as the constant. -/

namespace FixedCluster

open Finset

variable {D Z : ℕ} {s t : Finset ℕ} {A : Finset ℤ} {C ε : ℝ} {f : ℤ → ℝ}

private theorem pf_prod (hs : ∀ p ∈ s, Nat.Prime p ∧ D < p) (ht : t ⊆ s) :
    (∏ p ∈ t, p).primeFactors = t :=
  Nat.primeFactors_prod (fun p hp => (hs p (ht hp)).1)

private theorem prod_mem_ds (hs : ∀ p ∈ s, Nat.Prime p ∧ D < p)
    (ht : t ⊆ s) (hne : t.Nonempty) (hz : ∏ p ∈ t, p ≤ Z) :
    ∏ p ∈ t, p ∈ ds D Z := by
  have hpf := pf_prod hs ht
  have h2 : 1 < ∏ p ∈ t, p := Nat.nonempty_primeFactors.mp (hpf.symm ▸ hne)
  have hsq := Nat.squarefree_prod_primeFactors (∏ p ∈ t, p)
  rw [hpf] at hsq
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨h2, hz⟩, hsq, ?_⟩
  rw [← Nat.disjoint_primeFactors hsq.ne_zero (primorial_ne_zero D),
    hpf, primeFactors_primorial]
  exact Finset.disjoint_left.mpr fun _ hp hl =>
    (hs _ (ht hp)).2.not_ge (Nat.le_of_mem_primesLE hl)

private theorem split_sum (hs : ∀ p ∈ s, Nat.Prime p ∧ D < p)
    (G : Finset ℕ → ℝ) (hz : ∀ d ⊆ s, Z < ∏ p ∈ d, p → G d = 0) :
    ∑ t ∈ s.powerset, G t =
      G ∅ + ∑ d ∈ ds D Z, if d.primeFactors ⊆ s then G d.primeFactors else 0 := by
  rw [← add_sum_erase _ G (mem_powerset.mpr (empty_subset s))]
  apply congrArg (G ∅ + ·)
  have sub {t : Finset ℕ} (ht : t ∈ s.powerset.erase ∅) : t ⊆ s :=
    mem_powerset.mp (mem_erase.mp ht).2
  refine sum_bij_ne_zero (fun t _ _ => ∏ p ∈ t, p) ?_ ?_ ?_ ?_
  · intro t ht ht0
    exact prod_mem_ds hs (sub ht) (nonempty_iff_ne_empty.mpr (mem_erase.mp ht).1)
      (le_of_not_gt fun h => ht0 (hz _ (sub ht) h))
  · intro t ht _ u hu _ he
    exact (pf_prod hs (sub ht)).symm.trans ((congrArg Nat.primeFactors he).trans
      (pf_prod hs (sub hu)))
  · intro d hd hd0
    by_cases h : d.primeFactors ⊆ s
    · rw [ite_eq_left h] at hd0
      obtain ⟨hdz, hsq, _⟩ := mem_filter.mp hd
      have hne := Nat.nonempty_primeFactors.mpr (show 1 < d from (mem_Icc.mp hdz).1)
      exact ⟨d.primeFactors, mem_erase.mpr ⟨hne.ne_empty, mem_powerset.mpr h⟩, hd0,
        Nat.prod_primeFactors_of_squarefree hsq⟩
    · exact (hd0 (ite_eq_right h)).elim
  · intro t ht _
    rw [pf_prod hs (sub ht), ite_eq_left (sub ht)]

theorem poly_of_powerset_nonempty {F : Finset ℕ → ℤ → ℝ}
    (hC : 0 ≤ C) (hs : ∀ p ∈ s, Nat.Prime p ∧ D < p)
    (hc : ∃ c, |c - 1| ≤ ε ∧ ∀ t, F ∅ t = c)
    (ha : ∀ d ⊆ s, d.Nonempty → AtomSet d A (C^d.card) (F d))
    (hz : ∀ d ⊆ s, Z < ∏ p ∈ d, p → ∀ t, F d t = 0)
    (hf : ∀ t, f t = ∑ d ∈ s.powerset, F d t) :
    Poly D Z A C ε f := by
  obtain ⟨c, hc, he⟩ := hc
  refine ⟨c, fun d t => if d.primeFactors ⊆ s then F d.primeFactors t else 0, hc, ?_, ?_⟩
  · intro d hd
    apply AtomSet.atomic
    by_cases h : d.primeFactors ⊆ s
    · have hne := Nat.nonempty_primeFactors.mpr (show 1 < d from
        (mem_Icc.mp (mem_filter.mp hd).1).1)
      simp only [ite_eq_left h]
      exact ha d.primeFactors h hne
    · simp only [ite_eq_right h]
      exact AtomSet.zero _ _ (pow_nonneg hC _)
  · intro t
    rw [hf, split_sum hs (fun d => F d t) (fun d hd h => hz d hd h t), he]

theorem poly_of_powerset {F : Finset ℕ → ℤ → ℝ}
    (hC : 0 ≤ C) (hs : ∀ p ∈ s, Nat.Prime p ∧ D < p)
    (hc : ∀ t : ℤ, |F ∅ t - 1| ≤ ε)
    (ha : ∀ d ⊆ s, AtomSet d A (if d = ∅ then 1+ε else C^d.card) (F d))
    (hz : ∀ d ⊆ s, Z < ∏ p ∈ d, p → ∀ t, F d t = 0)
    (hf : ∀ t, f t = ∑ d ∈ s.powerset, F d t) :
    Poly D Z A C ε f := by
  obtain ⟨c, _, he⟩ := AtomSet.empty_iff.mp (ha ∅ (empty_subset s))
  refine poly_of_powerset_nonempty hC hs ⟨c, ?_, he⟩ ?_ hz hf
  · exact he 0 ▸ hc 0
  · intro d hd hne
    simpa only [ite_eq_right hne.ne_empty] using ha d hd

theorem Poly.powerset {X : ℕ} (hf : Poly D Z A C ε f)
    (hz : 1 ≤ Z) (hx : Z ≤ X) (hC : 0 ≤ C) :
    ∃ F : Finset ℕ → ℤ → ℝ, (∀ n, |F ∅ n - 1| ≤ ε) ∧
    (∀ t ⊆ (Nat.primesLE X).filter (D < ·),
      AtomSet t A (if t = ∅ then 1 + ε else C ^ t.card) (F t)) ∧
    (∀ t ⊆ (Nat.primesLE X).filter (D < ·), Z < ∏ p ∈ t, p → ∀ n, F t n = 0) ∧
    (∀ n, f n = ∑ t ∈ ((Nat.primesLE X).filter (D < ·)).powerset, F t n) := by
  obtain ⟨c, G, hc, ha, he⟩ := hf
  let u := (Nat.primesLE X).filter (D < ·)
  have hu : ∀ p ∈ u, Nat.Prime p ∧ D < p := fun _ hp =>
    ⟨Nat.prime_of_mem_primesLE (mem_filter.mp hp).1, (mem_filter.mp hp).2⟩
  let F (t : Finset ℕ) : ℤ → ℝ :=
    if t = ∅ then fun _ => c else if ∏ p ∈ t, p ≤ Z then G (∏ p ∈ t, p) else fun _ => 0
  have hzero (t : Finset ℕ) (_ : t ⊆ u) (h : Z < ∏ p ∈ t, p) (n : ℤ) : F t n = 0 := by
    have hn : t ≠ ∅ := by
      rintro rfl
      rw [prod_empty] at h
      exact h.not_ge hz
    simp only [F, ite_eq_right hn, ite_eq_right h.not_ge]
  refine ⟨F, fun n => by simpa only [F, ite_true] using hc, ?_, hzero, ?_⟩
  · intro t ht
    by_cases hn : t = ∅
    · subst t
      simp only [F, ite_true]
      refine AtomSet.empty_iff.mpr ⟨c, ?_, fun _ => rfl⟩
      obtain ⟨h₁, h₂⟩ := abs_le.mp hc
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    simp only [F, ite_eq_right hn]
    split
    · rename_i hl
      have ht' := (ha _ (prod_mem_ds hu ht (nonempty_iff_ne_empty.mpr hn) hl)).atomSet
      rwa [pf_prod hu ht] at ht'
    · exact AtomSet.zero _ _ (pow_nonneg hC _)
  · intro n
    rw [he, split_sum hu (fun t => F t n) (fun t ht ht' => hzero t ht ht' n)]
    change c + _ = c + _
    apply congrArg (c + ·)
    refine sum_congr rfl fun d hd => ?_
    obtain ⟨hds, hsq, hdw⟩ := mem_filter.mp hd
    obtain ⟨hd2, hdz⟩ := mem_Icc.mp hds
    have hdsub : d.primeFactors ⊆ u := by
      intro p hp
      obtain ⟨hprime, hd, _⟩ := Nat.mem_primeFactors.mp hp
      refine mem_filter.mpr ⟨Nat.mem_primesLE.mpr
        ⟨(Nat.le_of_dvd (by omega : 0 < d) hd).trans (hdz.trans hx), hprime⟩, ?_⟩
      by_contra! hle
      refine disjoint_left.mp hdw.disjoint_primeFactors hp ?_
      rw [primeFactors_primorial]
      exact Nat.mem_primesLE.mpr ⟨hle, hprime⟩
    have hn := (Nat.nonempty_primeFactors.mpr (show 1 < d from hd2)).ne_empty
    simp only [ite_eq_left hdsub, F, ite_eq_right hn, Nat.prod_primeFactors_of_squarefree hsq,
      ite_eq_left hdz]

end FixedCluster
