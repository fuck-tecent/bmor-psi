import Mathlib

/-! Combinatorics of the set `A*` of the proof of Corollary 1.15: products `t 0 ⋯ t k'` of one
prime from each of `k' + 1` pairwise disjoint sets, the count of those in a reduced class, and
the injectivity of the product.  Owner KPC (block cor115). -/

namespace KcCor115.C115

open Finset

/-- The residue of the free prime: `p ≡ r` gives `p u ≡ b (mod m)`. -/
lemma exists_residue (u b m : ℕ) (hm : 0 < m) (hu : Nat.Coprime u m) (hb : Nat.Coprime b m) :
    ∃ r : ℕ, Nat.Coprime r m ∧ ∀ p : ℕ, p % m = r % m → (p * u) % m = b % m := by
  have : NeZero m := ⟨by omega⟩
  set U := ZMod.unitOfCoprime u hu with hU
  set z : ZMod m := (b : ZMod m) * ((U⁻¹ : (ZMod m)ˣ) : ZMod m) with hz
  refine ⟨z.val, ?_, ?_⟩
  · have hzu : IsUnit z := by
      have h1 : IsUnit (b : ZMod m) := (ZMod.isUnit_iff_coprime b m).mpr hb
      exact h1.mul (Units.isUnit _)
    have : ((z.val : ℕ) : ZMod m) = z := ZMod.natCast_zmod_val z
    rw [← this] at hzu
    exact (ZMod.isUnit_iff_coprime _ _).mp hzu
  · intro p hp
    have h1 : (p : ZMod m) = ((z.val : ℕ) : ZMod m) := (ZMod.natCast_eq_natCast_iff' _ _ _).mpr hp
    rw [ZMod.natCast_zmod_val] at h1
    apply (ZMod.natCast_eq_natCast_iff' _ _ _).mp
    have hUu : ((U : (ZMod m)ˣ) : ZMod m) = (u : ZMod m) := ZMod.coe_unitOfCoprime u hu
    push_cast
    rw [h1, hz, ← hUu, mul_assoc, Units.inv_mul, mul_one]

/-- Count of the products in a reduced class. -/
lemma count_class (k' : ℕ) (G : Fin (k' + 1) → Finset ℕ) (m b : ℕ) (hm : 0 < m)
    (hb : Nat.Coprime b m) (hcop : ∀ i, ∀ p ∈ G i, Nat.Coprime p m) (c : ℝ)
    (hG0 : ∀ r : ℕ, Nat.Coprime r m → c ≤ (((G 0).filter (fun p => p % m = r % m)).card : ℝ)) :
    c * ∏ i : Fin k', ((G i.succ).card : ℝ) ≤
      (((Fintype.piFinset G).filter (fun t => (∏ i, t i) % m = b % m)).card : ℝ) := by
  classical
  set G' : Fin k' → Finset ℕ := fun i => G i.succ with hG'
  -- the class of the free prime for given other primes
  have hres : ∀ t' : Fin k' → ℕ, ∃ r : ℕ, (t' ∈ Fintype.piFinset G' → Nat.Coprime r m ∧
      ∀ p : ℕ, p % m = r % m → (p * ∏ i, t' i) % m = b % m) := by
    intro t'
    by_cases ht : t' ∈ Fintype.piFinset G'
    · have hu : Nat.Coprime (∏ i, t' i) m := by
        apply Nat.Coprime.prod_left
        intro i _
        exact hcop i.succ (t' i) (Fintype.mem_piFinset.mp ht i)
      obtain ⟨r, hr1, hr2⟩ := exists_residue _ b m hm hu hb
      exact ⟨r, fun _ => ⟨hr1, hr2⟩⟩
    · exact ⟨0, fun h => absurd h ht⟩
  choose r hr using hres
  set fib : (Fin k' → ℕ) → Finset (Fin (k' + 1) → ℕ) := fun t' =>
    ((G 0).filter (fun p => p % m = r t' % m)).image (fun p => Fin.cons p t') with hfib
  have hsub : (Fintype.piFinset G').biUnion fib ⊆
      (Fintype.piFinset G).filter (fun t => (∏ i, t i) % m = b % m) := by
    intro t ht
    obtain ⟨t', ht', htt⟩ := Finset.mem_biUnion.mp ht
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp htt
    obtain ⟨hp0, hpc⟩ := Finset.mem_filter.mp hp
    rw [Finset.mem_filter, Fintype.mem_piFinset]
    refine ⟨fun i => ?_, ?_⟩
    · refine Fin.cases ?_ (fun j => ?_) i
      · simpa using hp0
      · simpa using (Fintype.mem_piFinset.mp ht' j)
    · rw [Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      exact ((hr t') ht').2 p hpc
  have hdisj : Set.PairwiseDisjoint (↑(Fintype.piFinset G')) fib := by
    intro t₁ _ t₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro t h1 h2
    obtain ⟨p₁, _, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨p₂, _, h⟩ := Finset.mem_image.mp h2
    apply hne
    have := congrArg Fin.tail h
    simpa using this.symm
  have hcard := Finset.card_biUnion hdisj
  have hle : ∀ t' ∈ Fintype.piFinset G', c ≤ ((fib t').card : ℝ) := by
    intro t' ht'
    rw [hfib, Finset.card_image_of_injective _ (fun p₁ p₂ h => by
      have := congrArg (fun t => t 0) h
      simpa using this)]
    exact hG0 _ ((hr t') ht').1
  have h1 : (((Fintype.piFinset G').biUnion fib).card : ℝ) ≥
      c * ∏ i : Fin k', ((G i.succ).card : ℝ) := by
    rw [hcard]
    push_cast
    have := Finset.sum_le_sum hle
    rw [Finset.sum_const, nsmul_eq_mul, Fintype.card_piFinset] at this
    push_cast at this
    linarith
  have h2 : (((Fintype.piFinset G').biUnion fib).card : ℝ) ≤
      (((Fintype.piFinset G).filter (fun t => (∏ i, t i) % m = b % m)).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  linarith

/-- The product of primes from pairwise disjoint sets determines the tuple. -/
lemma prod_injOn {k : ℕ} (G : Fin k → Finset ℕ) (hprime : ∀ i, ∀ p ∈ G i, p.Prime)
    (hdisj : ∀ i j : Fin k, ∀ p, p ∈ G i → p ∈ G j → i = j) :
    Set.InjOn (fun t : Fin k → ℕ => ∏ i, t i) ↑(Fintype.piFinset G) := by
  intro t ht t' ht' h
  have ht1 := Fintype.mem_piFinset.mp ht
  have ht2 := Fintype.mem_piFinset.mp ht'
  simp only at h
  funext i
  have hpi := hprime i (t i) (ht1 i)
  have hdvd : t i ∣ ∏ j, t' j := by
    rw [← h]; exact Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  obtain ⟨j, _, hj⟩ := (Nat.Prime.prime hpi).exists_mem_finset_dvd hdvd
  have hpj := hprime j (t' j) (ht2 j)
  have heq : t i = t' j := (Nat.prime_dvd_prime_iff_eq hpi hpj).mp hj
  have hij : i = j := hdisj i j (t i) (ht1 i) (heq ▸ ht2 j)
  rw [heq, hij]

/-- The primes of the tuple are distinct. -/
lemma tuple_injective {k : ℕ} (G : Fin k → Finset ℕ)
    (hdisj : ∀ i j : Fin k, ∀ p, p ∈ G i → p ∈ G j → i = j) (t : Fin k → ℕ)
    (ht : t ∈ Fintype.piFinset G) : Function.Injective t := by
  intro i j h
  have h1 := Fintype.mem_piFinset.mp ht
  exact hdisj i j (t i) (h1 i) (h ▸ h1 j)

/-- A product of distinct primes: squarefree, its prime factors are the primes of the tuple. -/
lemma primeFactors_tuple {k : ℕ} (t : Fin k → ℕ) (ht : ∀ i, (t i).Prime)
    (hinj : Function.Injective t) :
    (∏ i, t i).primeFactors = Finset.univ.image t ∧ Squarefree (∏ i, t i) := by
  classical
  have e : ∏ i, t i = ∏ p ∈ Finset.univ.image t, p := by
    rw [Finset.prod_image (fun i _ j _ h => hinj h)]
  have hs : ∀ p ∈ Finset.univ.image t, p.Prime := by
    intro p hp
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
    exact ht i
  have hpf := Nat.primeFactors_prod hs
  refine ⟨by rw [e, hpf], ?_⟩
  have := Nat.squarefree_prod_primeFactors (∏ p ∈ Finset.univ.image t, p)
  rw [hpf] at this
  rw [e]; exact this

end KcCor115.C115
