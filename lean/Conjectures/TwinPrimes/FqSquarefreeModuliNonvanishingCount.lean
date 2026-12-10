import Mathlib

namespace Conjectures.TwinPrimes.FqSquarefreeModuliNonvanishingCountAux

private noncomputable def polyOf {F : Type} [Field F] {n : ℕ} (c : Fin n → F) : Polynomial F :=
  Polynomial.X ^ n + ∑ i : Fin n, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)

private lemma coeff_finset_sum {F : Type} [Field F] {ι : Type*} (s : Finset ι)
    (f : ι → Polynomial F) (m : ℕ) :
    (∑ i ∈ s, f i).coeff m = ∑ i ∈ s, (f i).coeff m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coeff_add, ih]

private lemma coeff_polyOf_lt {F : Type} [Field F] {n : ℕ} (c : Fin n → F) (i : Fin n) :
    (polyOf c).coeff (i : ℕ) = c i := by
  classical
  unfold polyOf
  rw [Polynomial.coeff_add, Polynomial.coeff_X_pow,
    ite_cond_eq_false _ _ (eq_false (ne_of_lt i.isLt)), zero_add, coeff_finset_sum]
  rw [Finset.sum_eq_single i]
  · rw [Polynomial.coeff_C_mul_X_pow, ite_cond_eq_true _ _ (eq_true rfl)]
  · intro j _ hji
    rw [Polynomial.coeff_C_mul_X_pow, ite_cond_eq_false _ _ (eq_false _)]
    intro h
    exact hji (Fin.ext h.symm)
  · intro hi
    exact absurd (Finset.mem_univ i) hi

private lemma coeff_polyOf_eq {F : Type} [Field F] {n : ℕ} (c : Fin n → F) :
    (polyOf c).coeff n = 1 := by
  classical
  unfold polyOf
  rw [Polynomial.coeff_add, Polynomial.coeff_X_pow,
    ite_cond_eq_true _ _ (eq_true rfl), coeff_finset_sum]
  have hzero :
      (∑ i : Fin n, (Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)).coeff n) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    rw [Polynomial.coeff_C_mul_X_pow, ite_cond_eq_false _ _ (eq_false (ne_of_gt i.isLt))]
  rw [hzero, add_zero]

private lemma coeff_polyOf_gt {F : Type} [Field F] {n : ℕ} (c : Fin n → F) {m : ℕ} (hm : n < m) :
    (polyOf c).coeff m = 0 := by
  classical
  unfold polyOf
  rw [Polynomial.coeff_add, Polynomial.coeff_X_pow,
    ite_cond_eq_false _ _ (eq_false (ne_of_gt hm)), zero_add, coeff_finset_sum]
  apply Finset.sum_eq_zero
  intro i _
  rw [Polynomial.coeff_C_mul_X_pow,
    ite_cond_eq_false _ _ (eq_false (ne_of_gt (lt_trans i.isLt hm)))]

private lemma natDegree_polyOf {F : Type} [Field F] {n : ℕ} (c : Fin n → F) :
    (polyOf c).natDegree = n := by
  apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro m hm
    exact coeff_polyOf_gt c hm
  · rw [coeff_polyOf_eq]
    exact one_ne_zero

private lemma monic_polyOf {F : Type} [Field F] {n : ℕ} (c : Fin n → F) :
    (polyOf c).Monic := by
  rw [Polynomial.Monic, Polynomial.leadingCoeff, natDegree_polyOf, coeff_polyOf_eq]

private lemma polyOf_eq_of_monic_natDegree {F : Type} [Field F] {n : ℕ}
    {f : Polynomial F} (hf : f.Monic) (hdeg : f.natDegree = n) :
    polyOf (fun i : Fin n => f.coeff (i : ℕ)) = f := by
  ext m
  rcases lt_trichotomy m n with hlt | rfl | hgt
  · exact coeff_polyOf_lt (fun i : Fin n => f.coeff (i : ℕ)) ⟨m, hlt⟩
  · rw [coeff_polyOf_eq, ← hdeg, ← Polynomial.leadingCoeff, hf.leadingCoeff]
  · rw [coeff_polyOf_gt _ hgt]
    exact (Polynomial.coeff_eq_zero_of_natDegree_lt (hdeg.symm ▸ hgt)).symm

private lemma polyOf_injective {F : Type} [Field F] {n : ℕ} :
    Function.Injective (polyOf (F := F) (n := n)) := by
  intro c₁ c₂ h
  funext i
  rw [← coeff_polyOf_lt c₁ i, ← coeff_polyOf_lt c₂ i, h]

private lemma card_dvd_polyOf {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {n : ℕ} (M : Polynomial F) (hM : M.Monic) (hd : M.natDegree ≤ n) :
    (@Finset.filter (Fin n → F) (fun c => M ∣ polyOf c) (Classical.decPred _) Finset.univ).card
      = (Fintype.card F) ^ (n - M.natDegree) := by
  classical
  let φ : (Fin (n - M.natDegree) → F) → (Fin n → F) :=
    fun b i => (M * polyOf b).coeff (i : ℕ)
  have hφ_poly : ∀ b, polyOf (φ b) = M * polyOf b := by
    intro b
    apply polyOf_eq_of_monic_natDegree
    · exact hM.mul (monic_polyOf b)
    · rw [Polynomial.natDegree_mul hM.ne_zero (monic_polyOf b).ne_zero, natDegree_polyOf,
        Nat.add_sub_of_le hd]
  have hφ_inj : Function.Injective φ := by
    intro b₁ b₂ h
    have h1 : M * polyOf b₁ = M * polyOf b₂ := by
      rw [← hφ_poly b₁, ← hφ_poly b₂, h]
    exact polyOf_injective (mul_left_cancel₀ hM.ne_zero h1)
  have hset :
      @Finset.filter (Fin n → F) (fun c => M ∣ polyOf c) (Classical.decPred _) Finset.univ
        = Finset.univ.image φ := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨g, hg⟩
      have hg_ne : g ≠ 0 := by
        intro hg0
        rw [hg0, mul_zero] at hg
        exact (monic_polyOf c).ne_zero hg
      have hg_monic : g.Monic := by
        have hlc : (polyOf c).leadingCoeff = M.leadingCoeff * g.leadingCoeff := by
          rw [hg, Polynomial.leadingCoeff_mul]
        rw [(monic_polyOf c).leadingCoeff, hM.leadingCoeff, one_mul] at hlc
        exact hlc.symm
      have hg_deg : g.natDegree = n - M.natDegree := by
        have hdeg : n = M.natDegree + g.natDegree := by
          rw [← natDegree_polyOf c, hg, Polynomial.natDegree_mul hM.ne_zero hg_ne]
        omega
      let b : Fin (n - M.natDegree) → F := fun i => g.coeff (i : ℕ)
      refine ⟨b, ?_⟩
      apply polyOf_injective
      rw [hφ_poly b, polyOf_eq_of_monic_natDegree hg_monic hg_deg, ← hg]
    · rintro ⟨b, rfl⟩
      rw [hφ_poly b]
      exact dvd_mul_right M _
  rw [hset, Finset.card_image_of_injective _ hφ_inj, Finset.card_univ,
    Fintype.card_fun, Fintype.card_fin]

private lemma sum_dvd_polyOf_int {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {n : ℕ} (M : Polynomial F) [DecidablePred (fun c : Fin n → F => M ∣ polyOf c)]
    (hM : M.Monic) (hd : M.natDegree ≤ n) :
    (∑ c : Fin n → F, if M ∣ polyOf c then (1 : ℤ) else 0)
      = (Fintype.card F : ℤ) ^ (n - M.natDegree) := by
  have h1 :
      (∑ c : Fin n → F, if M ∣ polyOf c then (1 : ℤ) else 0)
        = ((@Finset.filter (Fin n → F) (fun c => M ∣ polyOf c)
            (Classical.decPred _) Finset.univ).card : ℤ) := by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hflt :
        Finset.filter (fun c : Fin n → F => M ∣ polyOf c) Finset.univ
          = @Finset.filter (Fin n → F) (fun c => M ∣ polyOf c)
              (Classical.decPred _) Finset.univ := by
      ext c
      simp
    rw [hflt]
  rw [h1, card_dvd_polyOf M hM hd]
  push_cast
  rfl

end Conjectures.TwinPrimes.FqSquarefreeModuliNonvanishingCountAux

theorem Conjectures.TwinPrimes.FqSquarefreeModuliNonvanishingCount : (∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (k : ℕ) (P : Fin k → Polynomial F),
  (∀ i, (P i).Monic) → (∀ i j, i ≠ j → IsCoprime (P i) (P j)) →
  ∀ (n : ℕ), (∑ i : Fin k, (P i).natDegree) ≤ n →
  let polyOf : (Fin n → F) → Polynomial F := fun c =>
    Polynomial.X ^ n + ∑ i : Fin n, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)
  (∑ c ∈ @Finset.filter (Fin n → F) (fun c : Fin n → F => ∀ i : Fin k, ¬ (P i ∣ polyOf c))
      (Classical.decPred _) Finset.univ, (1 : ℤ))
    = (Fintype.card F : ℤ) ^ (n - ∑ i : Fin k, (P i).natDegree) *
      ∏ i : Fin k, ((Fintype.card F : ℤ) ^ (P i).natDegree - 1)) := by
  classical
  intro F _ _ _ k P hMonic hCoprime n hdeg
  dsimp only
  let q : ℤ := (Fintype.card F : ℤ)
  let D : ℕ := ∑ i : Fin k, (P i).natDegree
  have hlhs_ite :
      (∑ c ∈ @Finset.filter (Fin n → F)
          (fun c : Fin n → F => ∀ i : Fin k, ¬ (P i ∣ Conjectures.TwinPrimes.FqSquarefreeModuliNonvanishingCountAux.polyOf c))
          (Classical.decPred _) Finset.univ, (1 : ℤ))
        = ∑ c : Fin n → F,
            if ∀ i : Fin k, ¬ (P i ∣ Conjectures.TwinPrimes.FqSquarefreeModuliNonvanishingCountAux.polyOf c)
            then (1 : ℤ) else 0 := by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext c
    simp
  rw [show (∑ c ∈ @Finset.filter (Fin n → F)
        (fun c : Fin n → F => ∀ i : Fin k, ¬ (P i ∣ (Polynomial.X ^ n + ∑ i : Fin n, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ))))
        (Classical.decPred _) Finset.univ, (1 : ℤ))
      = ∑ c : Fin n → F,
          if ∀ i : Fin k, ¬ (P i ∣ Conjectures.TwinPrimes.FqSquarefreeModuliNonvanishingCountAux.polyOf c)
          then (1 : ℤ) else 0 from hlhs_ite]
  have hind : ∀ c : Fin n → F,
      (if ∀ i : Fin k, ¬ (P i ∣ Conjectures.TwinPrimes.FqSquarefreeModuliNonvanishingCountAux.polyOf c)
        then (1 : ℤ) else 0)
      = ∑ s ∈ (Finset.univ : Finset (Fin k)).powerset,
          (-1 : ℤ) ^ s.card *
            if (∏ i ∈ s, P i) ∣ Conjectures.TwinPrimes.FqSquarefreeModuliNonvanishingCountAux.polyOf c
            then (1 : ℤ) else 0 := by
    intro c
    have hprod1 :
        (if ∀ i : Fin k, ¬ (P i ∣ Conjectures.TwinPrimes.FqSquarefreeModuliNonvanishingCountAux.polyOf c)
          then (1 : ℤ) else 0)
        = ∏ i : Fin k,
            ((if P i ∣ Conjectures.TwinPrimes.FqSquarefreeModuliNonvanishingCountAux.polyOf c
              then (-1 : ℤ) else 0) + 1) := by
      by_cases hall : ∀ i : Fin k, ¬ (P i ∣ Conjectures.TwinPrimes.FqSquarefreeModuliNonvanishingCountAux.polyOf c)
      · rw [ite_cond_eq_true _ _ (eq_true hall)]
        symm
        apply Finset.prod_eq_one
        intro i _
        rw [ite_cond_eq_false _ _ (eq_false (hall i)), zero_add]
      · rw [ite_cond_eq_false _ _ (eq_false hall)]
        push Not at hall
        rcases hall with ⟨i₀, hi₀⟩
        symm
        apply Finset.prod_eq_zero (Finset.mem_univ i₀)
        rw [ite_cond_eq_true _ _ (eq_true hi₀)]
        ring
    rw [hprod1, Finset.prod_add]
    refine Finset.sum_congr rfl ?_
    intro s _
    rw [Finset.prod_const_one, mul_one]
    have hdiv_iff :
        (∀ i ∈ s, P i ∣ Conjectures.TwinPrimes.FqSquarefreeModuliNonvanishingCountAux.polyOf c) ↔
        (∏ i ∈ s, P i) ∣ Conjectures.TwinPrimes.FqSquarefreeModuliNonvanishingCountAux.polyOf c := by
      constructor
      · intro h
        exact Finset.prod_dvd_of_coprime (fun i _ j _ hij => hCoprime i j hij) h
      · intro h i hi
        exact dvd_trans (Finset.dvd_prod_of_mem P hi) h
    by_cases hs : ∀ i ∈ s, P i ∣ Conjectures.TwinPrimes.FqSquarefreeModuliNonvanishingCountAux.polyOf c
    · rw [ite_cond_eq_true _ _ (eq_true (hdiv_iff.mp hs)), mul_one]
      calc
        (∏ i ∈ s, if P i ∣ Conjectures.TwinPrimes.FqSquarefreeModuliNonvanishingCountAux.polyOf c
            then (-1 : ℤ) else 0)
            = ∏ _i ∈ s, (-1 : ℤ) := by
              refine Finset.prod_congr rfl ?_
              intro i hi
              rw [ite_cond_eq_true _ _ (eq_true (hs i hi))]
        _ = (-1 : ℤ) ^ s.card := by rw [Finset.prod_const]
    · rw [ite_cond_eq_false _ _ (eq_false (mt hdiv_iff.mpr hs)), mul_zero]
      push Not at hs
      rcases hs with ⟨i₀, hi₀s, hi₀nd⟩
      apply Finset.prod_eq_zero hi₀s
      rw [ite_cond_eq_false _ _ (eq_false hi₀nd)]
  simp_rw [hind]
  rw [Finset.sum_comm]
  have hterm : ∀ s ∈ (Finset.univ : Finset (Fin k)).powerset,
      (∑ c : Fin n → F,
        (-1 : ℤ) ^ s.card *
          if (∏ i ∈ s, P i) ∣ Conjectures.TwinPrimes.FqSquarefreeModuliNonvanishingCountAux.polyOf c
          then (1 : ℤ) else 0)
      = q ^ (n - D) *
          ((∏ _i ∈ s, (-1 : ℤ)) *
            (∏ i ∈ (Finset.univ : Finset (Fin k)) \ s, q ^ (P i).natDegree)) := by
    intro s _
    rw [← Finset.mul_sum]
    have hMs_monic : (∏ i ∈ s, P i).Monic :=
      Polynomial.monic_prod_of_monic s P (fun i _ => hMonic i)
    have hMs_deg : (∏ i ∈ s, P i).natDegree = ∑ i ∈ s, (P i).natDegree :=
      Polynomial.natDegree_prod_of_monic s P (fun i _ => hMonic i)
    have hsum_le : ∑ i ∈ s, (P i).natDegree ≤ D :=
      Finset.sum_le_univ_sum_of_nonneg (fun i => Nat.zero_le _)
    have hMs_le : (∏ i ∈ s, P i).natDegree ≤ n := by
      rw [hMs_deg]
      exact le_trans hsum_le hdeg
    rw [Conjectures.TwinPrimes.FqSquarefreeModuliNonvanishingCountAux.sum_dvd_polyOf_int
          (∏ i ∈ s, P i) hMs_monic hMs_le]
    rw [hMs_deg]
    have hD_split :
        (∑ i ∈ s, (P i).natDegree) + (∑ i ∈ (Finset.univ : Finset (Fin k)) \ s, (P i).natDegree) = D := by
      dsimp only [D]
      exact Finset.sum_add_sum_compl s (fun i => (P i).natDegree)
    have hexp :
        n - ∑ i ∈ s, (P i).natDegree
          = (n - D) + ∑ i ∈ (Finset.univ : Finset (Fin k)) \ s, (P i).natDegree := by
      omega
    rw [hexp, pow_add, Finset.prod_const, ← Finset.prod_pow_eq_pow_sum]
    dsimp only [q]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← Finset.prod_add]
  dsimp only [q, D]
  refine congrArg (fun x => (Fintype.card F : ℤ) ^ (n - ∑ i : Fin k, (P i).natDegree) * x) ?_
  refine Finset.prod_congr rfl ?_
  intro i _
  ring
