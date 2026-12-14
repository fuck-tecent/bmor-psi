import Mathlib

open Finset

private theorem truncated_binomial (S : Finset ℕ) (j : ℕ) (hj : 1 ≤ j) :
    |(∑ I ∈ S.powerset.filter (fun I => I.card < j), (-1 : ℝ)^I.card) -
        (if S.card = 0 then (1 : ℝ) else 0)| ≤ (S.card.choose j : ℝ) := by
  classical
  have hsum :
      (∑ I ∈ S.powerset.filter (fun I => I.card < j), (-1 : ℝ)^I.card) =
        ∑ k ∈ range j, (-1 : ℝ)^k * (S.card.choose k : ℝ) := by
    let T := S.powerset.filter (fun I => I.card < j)
    change (∑ I ∈ T, _) = _
    have hf : Set.MapsTo Finset.card (T : Set (Finset ℕ)) (range j : Set ℕ) := by
      intro I hi
      exact mem_range.2 ((mem_filter.1 hi).2)
    rw [← sum_fiberwise_of_maps_to hf]
    apply sum_congr rfl
    intro k hk
    have hfilter : T.filter (fun I => I.card = k) = S.powersetCard k := by
      ext I
      simp only [T, mem_filter, mem_powerset, mem_powersetCard]
      constructor
      · rintro ⟨⟨hsub,_⟩,hc⟩
        exact ⟨hsub,hc⟩
      · rintro ⟨hsub,rfl⟩
        exact ⟨⟨hsub, mem_range.1 hk⟩, rfl⟩
    rw [hfilter]
    rw [sum_congr rfl (fun I hI => by rw [(mem_powersetCard.1 hI).2])]
    simp [nsmul_eq_mul, mul_comm]
  rw [hsum]
  rcases j with _ | j
  · omega
  generalize hc : S.card = t
  cases t with
  | zero =>
    have h : (∑ k ∈ range (j+1), (-1 : ℝ)^k * ((0 : ℕ).choose k : ℝ)) = 1 := by
      rw [sum_eq_single 0]
      · simp
      · intro k _ hk
        rw [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hk)]
        simp
      · simp
    simp [h]
  | succ t =>
    simp only [Nat.succ_ne_zero, ite_false, sub_zero]
    have h : (∑ k ∈ range (j+1), (-1 : ℝ)^k * ((t+1).choose k : ℝ)) =
        (-1 : ℝ)^j * (t.choose j : ℝ) := by
      exact_mod_cast (Int.alternating_sum_range_choose_eq_choose (n := t) (m := j))
    simp only [h, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (by positivity : 0 ≤ (t.choose j : ℝ)), Nat.choose_succ_succ]
    exact_mod_cast (Nat.le_add_right (t.choose j) (t.choose (j+1)))

private theorem choose_divisors (PW : Finset ℕ) (hp : ∀ p ∈ PW, p.Prime)
    (n j : ℕ) (hn : n ≠ 0) :
    (PW.filter (fun p => p ∣ n)).card.choose j ≤ n.divisors.card := by
  classical
  let S := PW.filter (fun p => p ∣ n)
  change S.card.choose j ≤ _
  rw [← card_powersetCard]
  have hPrime (I : Finset ℕ) (hI : I ∈ S.powersetCard j) :
      ∀ p ∈ I, p.Prime := fun p h =>
    hp p (mem_filter.1 ((mem_powersetCard.1 hI).1 h)).1
  apply card_le_card_of_injOn (fun I : Finset ℕ => ∏ p ∈ I, p)
  · intro I hI
    refine Nat.mem_divisors.2 ⟨?_, hn⟩
    have hsub : I ⊆ n.primeFactors := by
      intro p h
      have h' := (mem_filter.1 ((mem_powersetCard.1 hI).1 h)).2
      exact Nat.mem_primeFactors.2 ⟨hPrime I hI p h,h',hn⟩
    exact (prod_dvd_prod_of_subset I n.primeFactors id hsub).trans (Nat.prod_primeFactors_dvd n)
  · intro I hI J hJ h
    simpa only [Nat.primeFactors_prod (hPrime I hI), Nat.primeFactors_prod (hPrime J hJ)] using
      congrArg Nat.primeFactors h

private theorem card_injective_pi (S : Finset ℕ) (k : ℕ) :
    ((Fintype.piFinset (fun _ : Fin k => S)).filter Function.Injective).card =
      k.factorial * S.card.choose k := by
  classical
  let e : (Fin k ↪ S) ↪ (Fin k → ℕ) :=
    ⟨fun f i => (f i : ℕ), by
      intro f g h
      ext i
      exact congrFun h i⟩
  have he : (Fintype.piFinset (fun _ : Fin k => S)).filter Function.Injective = univ.map e := by
    ext f
    constructor
    · intro hf
      obtain ⟨hf,hi⟩ := mem_filter.1 hf
      refine mem_map.2 ⟨⟨fun i => ⟨f i,Fintype.mem_piFinset.1 hf i⟩, ?_⟩,mem_univ _,rfl⟩
      intro i j h
      exact hi (congrArg Subtype.val h)
    · intro hf
      obtain ⟨g,_,rfl⟩ := mem_map.1 hf
      exact mem_filter.2 ⟨Fintype.mem_piFinset.2 (fun i => (g i).property),
        Subtype.val_injective.comp g.injective⟩
  rw [he, card_map, card_univ, Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_coe,
    Nat.descFactorial_eq_factorial_mul_choose]

private theorem distinct_products_dvd (PW : Finset ℕ) (hp : ∀ p ∈ PW, p.Prime)
    {k n : ℕ} (hn : n ≠ 0) (f : Fin k → ℕ) (hW : ∀ i, f i ∈ PW)
    (hf : Function.Injective f) (hd : ∀ i, f i ∣ n) : (∏ i, f i) ∣ n := by
  classical
  let e : Fin k ↪ ℕ := ⟨f, hf⟩
  let I := (univ : Finset (Fin k)).map e
  have hI : I ⊆ n.primeFactors := by
    intro p h
    obtain ⟨i,_,rfl⟩ := mem_map.1 h
    exact Nat.mem_primeFactors.2 ⟨hp _ (hW i),hd i,hn⟩
  have hprod := (prod_dvd_prod_of_subset I n.primeFactors id hI).trans (Nat.prod_primeFactors_dvd n)
  simpa [I,e] using hprod

private theorem multiple_card_le (X d : ℕ) :
    (((Icc 1 X).filter (fun n => d ∣ n)).card : ℝ) ≤ X / (d : ℝ) := by
  have h : (Icc 1 X).filter (fun n => d ∣ n) =
      (range (X+1)).filter (fun n => n ≠ 0 ∧ d ∣ n) := by
    ext n
    simp only [mem_filter, mem_Icc, mem_range]
    omega
  rw [h, Nat.card_multiples']
  exact Nat.cast_div_le

private theorem tail_count (PW : Finset ℕ) (hp : ∀ p ∈ PW, p.Prime) (k X : ℕ) :
    (∑ n ∈ Icc 1 X, ((PW.filter (fun p => p ∣ n)).card.choose k : ℝ)) *
      (k.factorial : ℝ) ≤ (X : ℝ) * (∑ p ∈ PW, 1 / (p : ℝ))^k := by
  classical
  let T := Fintype.piFinset (fun _ : Fin k => PW)
  let E := T.filter Function.Injective
  let S := fun n => PW.filter (fun p => p ∣ n)
  have hEq (n : ℕ) : (E.filter (fun f => ∀ i, f i ∣ n)).card = k.factorial * (S n).card.choose k := by
    rw [← card_injective_pi (S n) k]
    congr 1
    ext f
    simp only [E,T,S,mem_filter,Fintype.mem_piFinset,forall_and]
    tauto
  have hsum :
      (∑ n ∈ Icc 1 X, ((S n).card.choose k : ℝ)) * (k.factorial : ℝ) =
        ∑ f ∈ E, (( (Icc 1 X).filter (fun n => ∀ i, f i ∣ n)).card : ℝ) := by
    rw [sum_mul]
    calc
      _ = ∑ n ∈ Icc 1 X, ((E.filter (fun f => ∀ i, f i ∣ n)).card : ℝ) := by
        apply sum_congr rfl
        intro n _
        rw [hEq, Nat.cast_mul, mul_comm]
      _ = _ := by
        simp only [card_eq_sum_ones, Nat.cast_sum, sum_filter]
        exact sum_comm
  change (∑ n ∈ Icc 1 X, ((S n).card.choose k : ℝ)) * (k.factorial : ℝ) ≤ _
  rw [hsum, sum_pow']
  calc
    _ ≤ ∑ f ∈ E, (X : ℝ) * ∏ i, (1 / (f i : ℝ)) := by
      apply sum_le_sum
      intro f hf
      have ha := Fintype.mem_piFinset.1 (mem_filter.1 hf).1
      have hI := (mem_filter.1 hf).2
      let d := ∏ i, f i
      have hsub : ((Icc 1 X).filter (fun n => ∀ i, f i ∣ n)) ⊆
          ((Icc 1 X).filter (fun n => d ∣ n)) := by
        intro n hn
        obtain ⟨hn,hd⟩ := mem_filter.1 hn
        exact mem_filter.2 ⟨hn,
          distinct_products_dvd PW hp (by have := (mem_Icc.1 hn).1; omega) f ha hI hd⟩
      calc
        _ ≤ (((Icc 1 X).filter (fun n => d ∣ n)).card : ℝ) := by exact_mod_cast card_le_card hsub
        _ ≤ X / (d : ℝ) := multiple_card_le X d
        _ = _ := by simp [d, Nat.cast_prod, div_eq_mul_inv]
    _ ≤ ∑ f ∈ T, (X : ℝ) * ∏ i, (1 / (f i : ℝ)) := by
      apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      intro f _ _
      positivity
    _ = _ := by rw [mul_sum]


theorem Conjectures.Goldbach.Ms01InclusionExclusionDivisorEnvelopeAndTail : (letI := Classical.propDecidable;
∀ (PW : Finset ℕ) (j0 : ℕ),
  (∀ p ∈ PW, p.Prime) → 1 ≤ j0 →
  let S : ℕ → Finset ℕ := fun n => PW.filter (fun p => p ∣ n)
  let M_ie : ℕ → ℝ := fun n =>
    (((S n).powerset.filter (fun I => I.card < j0)).sum (fun I => (-1 : ℝ) ^ I.card))
  (∀ n : ℕ, 1 ≤ n →
    |M_ie n - (if (S n).card = 0 then (1 : ℝ) else 0)| ≤
      (Nat.choose (S n).card j0 : ℝ) ∧
    (Nat.choose (S n).card j0 : ℝ) ≤ ((Nat.divisors n).card : ℝ)) ∧
  (∀ X : ℕ, 1 ≤ X →
    ((Finset.Icc 1 X).sum (fun n => (Nat.choose (S n).card j0 : ℝ))) *
      (Nat.factorial j0 : ℝ) ≤
        (X : ℝ) * (PW.sum (fun p => 1 / (p : ℝ))) ^ j0)) := by
  classical
  dsimp only
  intro PW j hp hj
  have hd (n : ℕ) :
      @Finset.filter ℕ (fun p => p ∣ n) (fun p => Classical.propDecidable (p ∣ n)) PW =
        PW.filter (fun p => p ∣ n) :=
    Finset.filter_congr_decidable PW _ _
  have ht (T : Finset (Finset ℕ)) :
      @Finset.filter (Finset ℕ) (fun I => I.card < j)
          (fun I => Classical.propDecidable (I.card < j)) T =
        T.filter (fun I => I.card < j) :=
    Finset.filter_congr_decidable T _ _
  simp only [hd, ht]
  refine ⟨?_, ?_⟩
  · intro n hn
    exact ⟨truncated_binomial (PW.filter (fun p => p ∣ n)) j hj,
      by exact_mod_cast choose_divisors PW hp n j (by omega)⟩
  · intro X _
    exact tail_count PW hp j X
