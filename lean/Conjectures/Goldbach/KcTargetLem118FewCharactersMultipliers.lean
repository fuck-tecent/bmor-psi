import Mathlib

namespace KcG

section Generic

variable {k : ℕ} (Pf : Fin k → Finset ℕ)

/-- the prime of `b` in the class `i` (product over a singleton, so no choice is needed) -/
private def sel (b : ℕ) (i : Fin k) : ℕ := ∏ ℓ ∈ b.primeFactors.filter (fun ℓ => ℓ ∈ Pf i), ℓ

private def Adm (b : ℕ) : Prop :=
  Squarefree b ∧ b.primeFactors.card = k ∧ ∀ i : Fin k, (b.primeFactors.filter (fun ℓ => ℓ ∈ Pf i)).card = 1

private def Lev (u n : ℕ) : Prop := u ≠ 0 ∧ ∀ i : Fin k, (u.primeFactors.filter (fun ℓ => ℓ ∈ Pf i)).card ≤ n

variable {Pf}

private theorem sel_mem {b : ℕ} (hb : Adm Pf b) (i : Fin k) :
    sel Pf b i ∈ Pf i ∧ sel Pf b i ∈ b.primeFactors := by
  obtain ⟨p, hp⟩ := Finset.card_eq_one.mp (hb.2.2 i)
  have hs : sel Pf b i = p := by
    unfold sel; rw [hp, Finset.prod_singleton]
  have hmem : p ∈ b.primeFactors.filter (fun ℓ => ℓ ∈ Pf i) := by rw [hp]; exact Finset.mem_singleton_self p
  rw [hs]
  exact ⟨(Finset.mem_filter.mp hmem).2, (Finset.mem_filter.mp hmem).1⟩

private theorem prod_sel (hdisj : ∀ i j : Fin k, i ≠ j → Disjoint (Pf i) (Pf j)) {b : ℕ} (hb : Adm Pf b) :
    ∏ i : Fin k, sel Pf b i = b := by
  have hpd : (↑(Finset.univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint
      (fun i => b.primeFactors.filter (fun ℓ => ℓ ∈ Pf i)) := by
    intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx hx'
    exact (Finset.disjoint_left.mp (hdisj i j hij)) (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hx').2
  have hsub : (Finset.univ : Finset (Fin k)).biUnion (fun i => b.primeFactors.filter (fun ℓ => ℓ ∈ Pf i))
      ⊆ b.primeFactors := by
    intro x hx
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hx
    exact (Finset.mem_filter.mp hi).1
  have hcard : ((Finset.univ : Finset (Fin k)).biUnion
      (fun i => b.primeFactors.filter (fun ℓ => ℓ ∈ Pf i))).card = k := by
    rw [Finset.card_biUnion hpd]
    simp [hb.2.2]
  have heq : (Finset.univ : Finset (Fin k)).biUnion (fun i => b.primeFactors.filter (fun ℓ => ℓ ∈ Pf i))
      = b.primeFactors :=
    Finset.eq_of_subset_of_card_le hsub (by rw [hcard, hb.2.1])
  have h1 : ∏ p ∈ b.primeFactors, p = b := Nat.prod_primeFactors_of_squarefree hb.1
  calc ∏ i : Fin k, sel Pf b i
      = ∏ p ∈ (Finset.univ : Finset (Fin k)).biUnion
          (fun i => b.primeFactors.filter (fun ℓ => ℓ ∈ Pf i)), p := by
        rw [Finset.prod_biUnion hpd]; rfl
    _ = b := by rw [heq, h1]

private theorem sel_inj (hdisj : ∀ i j : Fin k, i ≠ j → Disjoint (Pf i) (Pf j)) {b b' : ℕ}
    (hb : Adm Pf b) (hb' : Adm Pf b') (h : sel Pf b = sel Pf b') : b = b' := by
  rw [← prod_sel hdisj hb, ← prod_sel hdisj hb', h]

private theorem sum_inv_le (hdisj : ∀ i j : Fin k, i ≠ j → Disjoint (Pf i) (Pf j)) (A : Finset ℕ)
    (hA : ∀ b ∈ A, Adm Pf b) :
    ∑ b ∈ A, (1 : ℝ) / (b : ℝ) ≤ ∏ i : Fin k, ∑ ℓ ∈ Pf i, (1 : ℝ) / (ℓ : ℝ) := by
  classical
  rw [Finset.prod_univ_sum]
  have h1 : ∑ b ∈ A, (1 : ℝ) / (b : ℝ) = ∑ b ∈ A, ∏ i : Fin k, (1 : ℝ) / ((sel Pf b i : ℕ) : ℝ) := by
    apply Finset.sum_congr rfl
    intro b hb
    rw [Finset.prod_div_distrib, Finset.prod_const_one, ← Nat.cast_prod, prod_sel hdisj (hA b hb)]
  have hinj : Set.InjOn (sel Pf) (↑A : Set ℕ) := by
    intro b hb b' hb' h
    exact sel_inj hdisj (hA b hb) (hA b' hb') h
  have h2 : ∑ b ∈ A, ∏ i : Fin k, (1 : ℝ) / ((sel Pf b i : ℕ) : ℝ)
      = ∑ f ∈ A.image (sel Pf), ∏ i : Fin k, (1 : ℝ) / ((f i : ℕ) : ℝ) := by
    rw [Finset.sum_image hinj]
  rw [h1, h2]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro f hf
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hf
    rw [Fintype.mem_piFinset]
    intro i
    exact (sel_mem (hA b hb) i).1
  · intro f _ _
    apply Finset.prod_nonneg
    intro i _
    positivity

private theorem card_dvd_le (hdisj : ∀ i j : Fin k, i ≠ j → Disjoint (Pf i) (Pf j)) (A : Finset ℕ)
    (hA : ∀ b ∈ A, Adm Pf b) (u n : ℕ) (hu : Lev Pf u n) :
    (A.filter (fun b => b ∣ u)).card ≤ n ^ k := by
  classical
  have h1 : (A.filter (fun b => b ∣ u)).card ≤
      (Fintype.piFinset (fun i : Fin k => u.primeFactors.filter (fun ℓ => ℓ ∈ Pf i))).card := by
    apply Finset.card_le_card_of_injOn (sel Pf)
    · intro b hb
      have hb' := Finset.mem_filter.mp (Finset.mem_coe.mp hb)
      rw [Finset.mem_coe, Fintype.mem_piFinset]
      intro i
      have hs := sel_mem (hA b hb'.1) i
      rw [Finset.mem_filter]
      refine ⟨?_, hs.1⟩
      have hp := Nat.mem_primeFactors.mp hs.2
      exact Nat.mem_primeFactors.mpr ⟨hp.1, dvd_trans hp.2.1 hb'.2, hu.1⟩
    · intro b hb b' hb' h
      have hbm := Finset.mem_filter.mp (Finset.mem_coe.mp hb)
      have hbm' := Finset.mem_filter.mp (Finset.mem_coe.mp hb')
      exact sel_inj hdisj (hA b hbm.1) (hA b' hbm'.1) h
  rw [Fintype.card_piFinset] at h1
  have h2 : ∏ i : Fin k, (u.primeFactors.filter (fun ℓ => ℓ ∈ Pf i)).card ≤ n ^ k := by
    have := Finset.prod_le_pow_card (Finset.univ : Finset (Fin k))
      (fun i => (u.primeFactors.filter (fun ℓ => ℓ ∈ Pf i)).card) n (fun i _ => hu.2 i)
    simpa using this
  exact h1.trans h2

private theorem lev_one : Lev Pf 1 0 := by
  refine ⟨one_ne_zero, ?_⟩
  intro i
  simp

private theorem lev_mul {u n b : ℕ} (hu : Lev Pf u n) (hb : Adm Pf b) : Lev Pf (u * b) (n + 1) := by
  have hb0 : b ≠ 0 := hb.1.ne_zero
  refine ⟨mul_ne_zero hu.1 hb0, ?_⟩
  intro i
  rw [Nat.primeFactors_mul hu.1 hb0, Finset.filter_union]
  calc ((u.primeFactors.filter (fun ℓ => ℓ ∈ Pf i)) ∪ (b.primeFactors.filter (fun ℓ => ℓ ∈ Pf i))).card
      ≤ (u.primeFactors.filter (fun ℓ => ℓ ∈ Pf i)).card + (b.primeFactors.filter (fun ℓ => ℓ ∈ Pf i)).card :=
        Finset.card_union_le _ _
    _ ≤ n + 1 := by rw [hb.2.2 i]; exact Nat.add_le_add_right (hu.2 i) 1


/-- iterated Dirichlet convolution of `h` -/
private noncomputable def cn (h : ℕ → ℂ) : ℕ → (ℕ → ℂ)
  | 0 => LSeries.delta
  | (n + 1) => LSeries.convolution (cn h n) h

private theorem cn_zero (h : ℕ → ℂ) (u : ℕ) : cn h 0 u = if u = 1 then 1 else 0 := by
  show LSeries.delta u = _
  rfl

private theorem cn_succ (h : ℕ → ℂ) (n u : ℕ) :
    cn h (n + 1) u = ∑ p ∈ u.divisorsAntidiagonal, cn h n p.1 * h p.2 := by
  show LSeries.convolution (cn h n) h u = _
  rw [LSeries.convolution_def]

private theorem cn_lev (A : Finset ℕ) (hA : ∀ b ∈ A, Adm Pf b) (h : ℕ → ℂ) (hsupp : ∀ b, h b ≠ 0 → b ∈ A)
    (W : ℝ) (hW1 : 1 ≤ W) (hbW : ∀ b, h b ≠ 0 → (b : ℝ) ≤ W) :
    ∀ n u : ℕ, cn h n u ≠ 0 → Lev Pf u n ∧ 1 ≤ u ∧ (u : ℝ) ≤ W ^ n := by
  intro n
  induction n with
  | zero =>
    intro u hu
    rw [cn_zero] at hu
    have hu1 : u = 1 := by
      by_contra hne
      simp only [hne, ite_false] at hu
      exact hu rfl
    subst hu1
    exact ⟨lev_one, le_refl _, by simp⟩
  | succ n ih =>
    intro u hu
    rw [cn_succ] at hu
    obtain ⟨p, hp, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hu
    have hp' := Nat.mem_divisorsAntidiagonal.mp hp
    have h1 : cn h n p.1 ≠ 0 := left_ne_zero_of_mul hne
    have h2 : h p.2 ≠ 0 := right_ne_zero_of_mul hne
    obtain ⟨hl, h1le, hle⟩ := ih p.1 h1
    have hlev := lev_mul hl (hA _ (hsupp _ h2))
    rw [hp'.1] at hlev
    refine ⟨hlev, Nat.one_le_iff_ne_zero.mpr hp'.2, ?_⟩
    have hcast : (u : ℝ) = (p.1 : ℝ) * (p.2 : ℝ) := by
      rw [← hp'.1]; push_cast; ring
    rw [hcast, pow_succ]
    exact mul_le_mul hle (hbW _ h2) (Nat.cast_nonneg _) (pow_nonneg (by linarith) n)

private theorem cn_point (hdisj : ∀ i j : Fin k, i ≠ j → Disjoint (Pf i) (Pf j)) (A : Finset ℕ)
    (hA : ∀ b ∈ A, Adm Pf b) (h : ℕ → ℂ) (hsupp : ∀ b, h b ≠ 0 → b ∈ A)
    (W : ℝ) (hW1 : 1 ≤ W) (hbW : ∀ b, h b ≠ 0 → (b : ℝ) ≤ W) (n u : ℕ) :
    ‖cn h (n + 1) u‖ ^ 2 ≤ ((n + 1 : ℕ) : ℝ) ^ k *
      ∑ p ∈ u.divisorsAntidiagonal, ‖cn h n p.1‖ ^ 2 * ‖h p.2‖ ^ 2 := by
  classical
  have hnn : 0 ≤ ((n + 1 : ℕ) : ℝ) ^ k *
      ∑ p ∈ u.divisorsAntidiagonal, ‖cn h n p.1‖ ^ 2 * ‖h p.2‖ ^ 2 := by positivity
  by_cases h0 : cn h (n + 1) u = 0
  · rw [h0, norm_zero]; simpa using hnn
  have hlev := (cn_lev A hA h hsupp W hW1 hbW (n + 1) u h0).1
  set D := u.divisorsAntidiagonal.filter (fun p => p.2 ∈ A) with hD
  have hsum : cn h (n + 1) u = ∑ p ∈ D, cn h n p.1 * h p.2 := by
    rw [cn_succ, hD, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro p _
    by_cases hp : p.2 ∈ A
    · simp only [hp, ite_true]
    · simp only [hp, ite_false]
      have : h p.2 = 0 := by
        by_contra hne
        exact hp (hsupp _ hne)
      rw [this, mul_zero]
  have hcard : D.card ≤ (n + 1) ^ k := by
    have h1 : D.card ≤ (A.filter (fun b => b ∣ u)).card := by
      apply Finset.card_le_card_of_injOn (fun p => p.2)
      · intro p hp
        have hp' := Finset.mem_filter.mp (Finset.mem_coe.mp hp)
        have hpa := Nat.mem_divisorsAntidiagonal.mp hp'.1
        rw [Finset.mem_coe, Finset.mem_filter]
        exact ⟨hp'.2, Dvd.intro_left _ hpa.1⟩
      · intro p hp p' hp' heq
        have hpm := Nat.mem_divisorsAntidiagonal.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).1
        have hpm' := Nat.mem_divisorsAntidiagonal.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hp')).1
        have heq' : p.2 = p'.2 := heq
        have hp2 : p.2 ≠ 0 := by
          intro hz
          rw [hz, mul_zero] at hpm
          exact hpm.2 hpm.1.symm
        have h1 : p.1 * p.2 = p'.1 * p.2 := by rw [hpm.1, heq', hpm'.1]
        have h2 : p.1 = p'.1 := Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hp2) h1
        exact Prod.ext h2 heq'
    exact h1.trans (card_dvd_le hdisj A hA u (n + 1) hlev)
  have hcardR : (D.card : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ k := by exact_mod_cast hcard
  have hsub : ∑ p ∈ D, ‖cn h n p.1‖ ^ 2 * ‖h p.2‖ ^ 2 ≤
      ∑ p ∈ u.divisorsAntidiagonal, ‖cn h n p.1‖ ^ 2 * ‖h p.2‖ ^ 2 := by
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    intro p _ _
    positivity
  have hsn : 0 ≤ ∑ p ∈ D, ‖cn h n p.1‖ ^ 2 * ‖h p.2‖ ^ 2 := by positivity
  calc ‖cn h (n + 1) u‖ ^ 2 = ‖∑ p ∈ D, cn h n p.1 * h p.2‖ ^ 2 := by rw [hsum]
    _ ≤ (∑ p ∈ D, ‖cn h n p.1 * h p.2‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
    _ ≤ (D.card : ℝ) * ∑ p ∈ D, ‖cn h n p.1 * h p.2‖ ^ 2 := sq_sum_le_card_mul_sum_sq
    _ = (D.card : ℝ) * ∑ p ∈ D, ‖cn h n p.1‖ ^ 2 * ‖h p.2‖ ^ 2 := by
        congr 1
        apply Finset.sum_congr rfl
        intro p _
        rw [norm_mul, mul_pow]
    _ ≤ ((n + 1 : ℕ) : ℝ) ^ k * ∑ p ∈ D, ‖cn h n p.1‖ ^ 2 * ‖h p.2‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hcardR hsn
    _ ≤ ((n + 1 : ℕ) : ℝ) ^ k * ∑ p ∈ u.divisorsAntidiagonal, ‖cn h n p.1‖ ^ 2 * ‖h p.2‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hsub (by positivity)

private theorem cn_l2 (hdisj : ∀ i j : Fin k, i ≠ j → Disjoint (Pf i) (Pf j)) (A : Finset ℕ)
    (hA : ∀ b ∈ A, Adm Pf b) (h : ℕ → ℂ) (hsupp : ∀ b, h b ≠ 0 → b ∈ A)
    (W : ℝ) (hW1 : 1 ≤ W) (hbW : ∀ b, h b ≠ 0 → (b : ℝ) ≤ W)
    (Γ : ℝ) (hΓ : ∀ F : Finset ℕ, ∑ b ∈ F, ‖h b‖ ^ 2 ≤ Γ) :
    ∀ n : ℕ, ∀ F : Finset ℕ, ∑ u ∈ F, ‖cn h n u‖ ^ 2 ≤ ((n.factorial : ℝ)) ^ k * Γ ^ n := by
  classical
  have hΓ0 : 0 ≤ Γ := by simpa using hΓ ∅
  intro n
  induction n with
  | zero =>
    intro F
    have h1 : ∑ u ∈ F, ‖cn h 0 u‖ ^ 2 ≤ ∑ u ∈ F, (if u = 1 then (1 : ℝ) else 0) := by
      apply Finset.sum_le_sum
      intro u _
      rw [cn_zero]
      by_cases hu : u = 1
      · simp [hu]
      · simp [hu]
    have h2 : ∑ u ∈ F, (if u = 1 then (1 : ℝ) else 0) ≤ 1 := by
      rw [Finset.sum_ite_eq']
      split_ifs <;> norm_num
    simpa using h1.trans h2
  | succ n ih =>
    intro F
    have hpt : ∀ u ∈ F, ‖cn h (n + 1) u‖ ^ 2 ≤ ((n + 1 : ℕ) : ℝ) ^ k *
        ∑ p ∈ u.divisorsAntidiagonal, ‖cn h n p.1‖ ^ 2 * ‖h p.2‖ ^ 2 :=
      fun u _ => cn_point hdisj A hA h hsupp W hW1 hbW n u
    have hpd : (↑F : Set ℕ).PairwiseDisjoint (fun u : ℕ => u.divisorsAntidiagonal) := by
      intro u _ u' _ huu
      rw [Function.onFun, Finset.disjoint_left]
      intro p hp hp'
      have h1 := (Nat.mem_divisorsAntidiagonal.mp hp).1
      have h2 := (Nat.mem_divisorsAntidiagonal.mp hp').1
      exact huu (h1.symm.trans h2)
    set R := F.biUnion (fun u : ℕ => u.divisorsAntidiagonal) with hR
    have hdouble : ∑ u ∈ F, ∑ p ∈ u.divisorsAntidiagonal, ‖cn h n p.1‖ ^ 2 * ‖h p.2‖ ^ 2
        = ∑ p ∈ R, ‖cn h n p.1‖ ^ 2 * ‖h p.2‖ ^ 2 := by
      rw [hR, Finset.sum_biUnion hpd]
    have hprod : ∑ p ∈ R, ‖cn h n p.1‖ ^ 2 * ‖h p.2‖ ^ 2 ≤
        ∑ p ∈ (R.image Prod.fst) ×ˢ (R.image Prod.snd), ‖cn h n p.1‖ ^ 2 * ‖h p.2‖ ^ 2 := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro p hp
        rw [Finset.mem_product]
        exact ⟨Finset.mem_image_of_mem _ hp, Finset.mem_image_of_mem _ hp⟩
      · intro p _ _
        positivity
    have hsplit : ∑ p ∈ (R.image Prod.fst) ×ˢ (R.image Prod.snd), ‖cn h n p.1‖ ^ 2 * ‖h p.2‖ ^ 2
        = (∑ a ∈ R.image Prod.fst, ‖cn h n a‖ ^ 2) * (∑ b ∈ R.image Prod.snd, ‖h b‖ ^ 2) := by
      rw [Finset.sum_product, Finset.sum_mul_sum]
    have hI := ih (R.image Prod.fst)
    have hG := hΓ (R.image Prod.snd)
    have hfa : 0 ≤ ((n.factorial : ℝ)) ^ k * Γ ^ n := by positivity
    have hsn : 0 ≤ ∑ b ∈ R.image Prod.snd, ‖h b‖ ^ 2 := by positivity
    have hmain : ∑ u ∈ F, ∑ p ∈ u.divisorsAntidiagonal, ‖cn h n p.1‖ ^ 2 * ‖h p.2‖ ^ 2 ≤
        ((n.factorial : ℝ)) ^ k * Γ ^ n * Γ := by
      rw [hdouble]
      refine hprod.trans ?_
      rw [hsplit]
      exact mul_le_mul hI hG hsn hfa
    calc ∑ u ∈ F, ‖cn h (n + 1) u‖ ^ 2
        ≤ ∑ u ∈ F, ((n + 1 : ℕ) : ℝ) ^ k *
            ∑ p ∈ u.divisorsAntidiagonal, ‖cn h n p.1‖ ^ 2 * ‖h p.2‖ ^ 2 := Finset.sum_le_sum hpt
      _ = ((n + 1 : ℕ) : ℝ) ^ k *
            ∑ u ∈ F, ∑ p ∈ u.divisorsAntidiagonal, ‖cn h n p.1‖ ^ 2 * ‖h p.2‖ ^ 2 := by
          rw [Finset.mul_sum]
      _ ≤ ((n + 1 : ℕ) : ℝ) ^ k * (((n.factorial : ℝ)) ^ k * Γ ^ n * Γ) :=
          mul_le_mul_of_nonneg_left hmain (by positivity)
      _ = (((n + 1).factorial : ℝ)) ^ k * Γ ^ (n + 1) := by
          rw [Nat.factorial_succ, Nat.cast_mul, mul_pow, pow_succ]; ring


private theorem cn_supp_nat (h : ℕ → ℂ) (m : ℕ) (hm : ∀ b, h b ≠ 0 → b ∈ Finset.Icc 1 m) :
    ∀ n u : ℕ, cn h n u ≠ 0 → u ∈ Finset.Icc 1 (m ^ n) := by
  intro n
  induction n with
  | zero =>
    intro u hu
    rw [cn_zero] at hu
    have hu1 : u = 1 := by
      by_contra hne
      simp only [hne, ite_false] at hu
      exact hu rfl
    subst hu1
    simp
  | succ n ih =>
    intro u hu
    rw [cn_succ] at hu
    obtain ⟨p, hp, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hu
    have hp' := Nat.mem_divisorsAntidiagonal.mp hp
    have h1 := Finset.mem_Icc.mp (ih p.1 (left_ne_zero_of_mul hne))
    have h2 := Finset.mem_Icc.mp (hm p.2 (right_ne_zero_of_mul hne))
    rw [Finset.mem_Icc, ← hp'.1, pow_succ]
    exact ⟨Nat.one_le_iff_ne_zero.mpr (by rw [hp'.1]; exact hp'.2), Nat.mul_le_mul h1.2 h2.2⟩

private theorem LSeries_fin (f : ℕ → ℂ) (M : ℕ) (hf : ∀ u, f u ≠ 0 → u ∈ Finset.Icc 1 M) (τ : ℝ) :
    LSeriesSummable f (-(Complex.I * (τ : ℂ))) ∧
    LSeries f (-(Complex.I * (τ : ℂ))) =
      ∑ u ∈ Finset.Icc 1 M, f u * (u : ℂ) ^ (Complex.I * (τ : ℂ)) := by
  have hz : ∀ u, u ∉ Finset.Icc 1 M → LSeries.term f (-(Complex.I * (τ : ℂ))) u = 0 := by
    intro u hu
    have h0 : f u = 0 := by
      by_contra hne
      exact hu (hf u hne)
    rw [LSeries.term_def]
    split_ifs
    · rfl
    · rw [h0, zero_div]
  constructor
  · exact summable_of_ne_finset_zero hz
  · unfold LSeries
    rw [tsum_eq_sum hz]
    apply Finset.sum_congr rfl
    intro u hu
    have hu0 : u ≠ 0 := by
      have := (Finset.mem_Icc.mp hu).1
      omega
    rw [LSeries.term_of_ne_zero hu0, Complex.cpow_neg, div_inv_eq_mul]

private theorem pow_identity (q : ℕ) [NeZero q] (ψ : DirichletCharacter ℂ q) (h : ℕ → ℂ) (m : ℕ)
    (hm : ∀ b, h b ≠ 0 → b ∈ Finset.Icc 1 m) (τ : ℝ) :
    ∀ n : ℕ, LSeries (fun u : ℕ => ψ (u : ZMod q) * cn h n u) (-(Complex.I * (τ : ℂ))) =
      (LSeries (fun u : ℕ => ψ (u : ZMod q) * h u) (-(Complex.I * (τ : ℂ)))) ^ n := by
  intro n
  induction n with
  | zero =>
    have h1 : (fun u : ℕ => ψ (u : ZMod q) * cn h 0 u) = LSeries.delta := by
      funext u
      rw [cn_zero]
      by_cases hu : u = 1
      · subst hu
        simp [LSeries.delta]
      · simp [LSeries.delta, hu]
    rw [h1, pow_zero]
    exact congrFun LSeries_delta _
  | succ n ih =>
    have h1 : (fun u : ℕ => ψ (u : ZMod q) * cn h (n + 1) u) =
        LSeries.convolution (fun u : ℕ => ψ (u : ZMod q) * cn h n u) (fun u : ℕ => ψ (u : ZMod q) * h u) := by
      have := DirichletCharacter.mul_convolution_distrib ψ (cn h n) h
      exact this.symm
    have hs1 : LSeriesSummable (fun u : ℕ => ψ (u : ZMod q) * cn h n u) (-(Complex.I * (τ : ℂ))) := by
      refine (LSeries_fin _ (m ^ n) ?_ τ).1
      intro u hu
      exact cn_supp_nat h m hm n u (right_ne_zero_of_mul hu)
    have hs2 : LSeriesSummable (fun u : ℕ => ψ (u : ZMod q) * h u) (-(Complex.I * (τ : ℂ))) := by
      refine (LSeries_fin _ m ?_ τ).1
      intro u hu
      exact hm u (right_ne_zero_of_mul hu)
    rw [h1, LSeries_convolution' hs1 hs2, ih, pow_succ]

/-- The n-th power of a twisted Dirichlet polynomial with coefficients `h` is the twisted
Dirichlet polynomial with coefficients `cn h n`. -/
private theorem pow_poly (q : ℕ) [NeZero q] (ψ : DirichletCharacter ℂ q) (h : ℕ → ℂ) (m : ℕ)
    (hm : ∀ b, h b ≠ 0 → b ∈ Finset.Icc 1 m) (τ : ℝ) (n M : ℕ)
    (hM : ∀ u, cn h n u ≠ 0 → u ∈ Finset.Icc 1 M) :
    (∑ b ∈ Finset.Icc 1 m, (ψ (b : ZMod q) * h b) * (b : ℂ) ^ (Complex.I * (τ : ℂ))) ^ n =
      ∑ u ∈ Finset.Icc 1 M, cn h n u * ψ (u : ZMod q) * (u : ℂ) ^ (Complex.I * (τ : ℂ)) := by
  have h1 := (LSeries_fin (fun u : ℕ => ψ (u : ZMod q) * h u) m
    (fun u hu => hm u (right_ne_zero_of_mul hu)) τ).2
  have h2 := (LSeries_fin (fun u : ℕ => ψ (u : ZMod q) * cn h n u) M
    (fun u hu => hM u (right_ne_zero_of_mul hu)) τ).2
  rw [← h1, ← pow_identity q ψ h m hm τ n, h2]
  apply Finset.sum_congr rfl
  intro u _
  ring



private theorem gamma_bound (A : Finset ℕ) (Vv Y : ℝ) (hV : 0 < Vv) (hY : 0 < Y)
    (hsumA : ∑ b ∈ A, (1 : ℝ) / (b : ℝ) ≤ Vv) (h : ℕ → ℂ) (hsupp : ∀ b, h b ≠ 0 → b ∈ A)
    (hb : ∀ b, h b ≠ 0 → Y ≤ (b : ℝ) ∧ ‖h b‖ ≤ 4 / (Vv * (b : ℝ))) :
    ∀ F : Finset ℕ, ∑ b ∈ F, ‖h b‖ ^ 2 ≤ 16 / (Vv * Y) := by
  classical
  intro F
  have hc : 0 ≤ 16 / (Vv ^ 2 * Y) := by positivity
  have hpt : ∀ b ∈ F, ‖h b‖ ^ 2 ≤ if b ∈ A then 16 / (Vv ^ 2 * Y) * ((1 : ℝ) / (b : ℝ)) else 0 := by
    intro b _
    by_cases h0 : h b = 0
    · rw [h0, norm_zero]
      split_ifs
      · have : (0 : ℝ) ≤ (1 : ℝ) / (b : ℝ) := by positivity
        have := mul_nonneg hc this
        simpa using this
      · simp
    · have hbA := hsupp b h0
      obtain ⟨hYb, hn⟩ := hb b h0
      have hb0 : 0 < (b : ℝ) := lt_of_lt_of_le hY hYb
      simp only [hbA, ite_true]
      have h1 : ‖h b‖ ^ 2 ≤ (4 / (Vv * (b : ℝ))) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hn 2
      have h2 : (4 / (Vv * (b : ℝ))) ^ 2 ≤ 16 / (Vv ^ 2 * Y) * ((1 : ℝ) / (b : ℝ)) := by
        have e1 : (4 / (Vv * (b : ℝ))) ^ 2 = 16 / (Vv ^ 2 * ((b : ℝ) * (b : ℝ))) := by
          field_simp; ring
        have e2 : 16 / (Vv ^ 2 * Y) * ((1 : ℝ) / (b : ℝ)) = 16 / (Vv ^ 2 * (Y * (b : ℝ))) := by
          field_simp
        rw [e1, e2]
        apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hYb hb0.le) (by positivity)
      exact h1.trans h2
  calc ∑ b ∈ F, ‖h b‖ ^ 2
      ≤ ∑ b ∈ F, (if b ∈ A then 16 / (Vv ^ 2 * Y) * ((1 : ℝ) / (b : ℝ)) else 0) := Finset.sum_le_sum hpt
    _ = ∑ b ∈ F.filter (fun b => b ∈ A), 16 / (Vv ^ 2 * Y) * ((1 : ℝ) / (b : ℝ)) := by
        rw [Finset.sum_filter]
    _ ≤ ∑ b ∈ A, 16 / (Vv ^ 2 * Y) * ((1 : ℝ) / (b : ℝ)) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro b hb'
          exact (Finset.mem_filter.mp hb').2
        · intro b _ _
          have : (0 : ℝ) ≤ (1 : ℝ) / (b : ℝ) := by positivity
          exact mul_nonneg hc this
    _ = 16 / (Vv ^ 2 * Y) * ∑ b ∈ A, (1 : ℝ) / (b : ℝ) := by rw [Finset.mul_sum]
    _ ≤ 16 / (Vv ^ 2 * Y) * Vv := mul_le_mul_of_nonneg_left hsumA hc
    _ = 16 / (Vv * Y) := by field_simp

end Generic

end KcG

namespace KcLem118

open Finset

private theorem one_lt_log_three : (1 : ℝ) < Real.log 3 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have h := Real.exp_one_lt_d9
  linarith

private theorem pow_poly_zero {q : ℕ} [NeZero q] (psi : DirichletCharacter ℂ q) (h : ℕ → ℂ) (m : ℕ)
    (hm : ∀ b, h b ≠ 0 → b ∈ Finset.Icc 1 m) (n M : ℕ)
    (hM : ∀ u, KcG.cn h n u ≠ 0 → u ∈ Finset.Icc 1 M) :
    (∑ b ∈ Finset.Icc 1 m, psi (b : ZMod q) * h b) ^ n =
      ∑ u ∈ Finset.Icc 1 M, KcG.cn h n u * psi (u : ZMod q) := by
  have h0 := KcG.pow_poly q psi h m hm (0 : ℝ) n M hM
  simpa [Complex.cpow_zero] using h0

private theorem conj_apply_unit {q : ℕ} [NeZero q] (chi : DirichletCharacter ℂ q) (b : (ZMod q)ˣ) :
    (starRingEnd ℂ) (chi (b : ZMod q)) = chi ((b⁻¹ : (ZMod q)ˣ) : ZMod q) := by
  have h1 : ‖chi (b : ZMod q)‖ = 1 := chi.unit_norm_eq_one b
  have h2 : chi ((b⁻¹ : (ZMod q)ˣ) : ZMod q) * chi (b : ZMod q) = 1 := by
    rw [← map_mul, ← Units.val_mul]
    rw [show b⁻¹ * b = (1 : (ZMod q)ˣ) from inv_mul_cancel b]
    rw [Units.val_one, MulChar.map_one]
  have h3 : chi ((b⁻¹ : (ZMod q)ˣ) : ZMod q) = (chi (b : ZMod q))⁻¹ :=
    eq_inv_of_mul_eq_one_left h2
  rw [h3, ← Complex.inv_eq_conj h1]

private theorem chi_pair_unit {q : ℕ} [NeZero q] (u : (ZMod q)ˣ) (b : ZMod q) :
    ∑ chi : DirichletCharacter ℂ q, chi (u : ZMod q) * (starRingEnd ℂ) (chi b) =
      if (u : ZMod q) = b then (q.totient : ℂ) else 0 := by
  classical
  by_cases hb : IsUnit b
  · obtain ⟨v, rfl⟩ := hb
    have hstep : ∀ chi : DirichletCharacter ℂ q,
        chi (u : ZMod q) * (starRingEnd ℂ) (chi (v : ZMod q)) =
          chi (((u * v⁻¹ : (ZMod q)ˣ)) : ZMod q) := by
      intro chi
      rw [conj_apply_unit chi v, ← map_mul, ← Units.val_mul]
    have hcond : (((u * v⁻¹ : (ZMod q)ˣ)) : ZMod q) = 1 ↔ (u : ZMod q) = (v : ZMod q) := by
      constructor
      · intro h
        have h1 : (u * v⁻¹ : (ZMod q)ˣ) = 1 := Units.ext (by simpa using h)
        have h2 : u = v := mul_inv_eq_one.mp h1
        rw [h2]
      · intro h
        rw [Units.val_mul, ← ZMod.inv_coe_unit, h]
        exact ZMod.mul_inv_of_unit _ v.isUnit
    calc ∑ chi : DirichletCharacter ℂ q, chi (u : ZMod q) * (starRingEnd ℂ) (chi (v : ZMod q))
        = ∑ chi : DirichletCharacter ℂ q, chi (((u * v⁻¹ : (ZMod q)ˣ)) : ZMod q) :=
          Finset.sum_congr rfl fun chi _ => hstep chi
      _ = if (((u * v⁻¹ : (ZMod q)ˣ)) : ZMod q) = 1 then (q.totient : ℂ) else 0 :=
          DirichletCharacter.sum_characters_eq ℂ _
      _ = if (u : ZMod q) = (v : ZMod q) then (q.totient : ℂ) else 0 := by
          by_cases h : (((u * v⁻¹ : (ZMod q)ˣ)) : ZMod q) = 1
          · rw [if_pos h, if_pos (hcond.mp h)]
          · rw [if_neg h, if_neg (fun hh => h (hcond.mpr hh))]
  · have hb0 : ∀ chi : DirichletCharacter ℂ q, chi b = 0 := fun chi => chi.map_nonunit hb
    have hne : (u : ZMod q) ≠ b := by
      intro h
      exact hb (h ▸ u.isUnit)
    rw [if_neg hne]
    apply Finset.sum_eq_zero
    intro chi _
    rw [hb0 chi, map_zero, mul_zero]

private theorem chi_pair {q : ℕ} [NeZero q] (a b : ZMod q) :
    ∑ chi : DirichletCharacter ℂ q, chi a * (starRingEnd ℂ) (chi b) =
      if a = b then (if IsUnit a then (q.totient : ℂ) else 0) else 0 := by
  classical
  by_cases ha : IsUnit a
  · obtain ⟨u, rfl⟩ := ha
    rw [chi_pair_unit u b]
    by_cases h : (u : ZMod q) = b
    · rw [if_pos h, if_pos h, if_pos u.isUnit]
    · rw [if_neg h, if_neg h]
  · have ha0 : ∀ chi : DirichletCharacter ℂ q, chi a = 0 := fun chi => chi.map_nonunit ha
    have hR : (if a = b then (if IsUnit a then (q.totient : ℂ) else 0) else 0) = 0 := by
      by_cases hab : a = b
      · rw [if_pos hab, if_neg ha]
      · rw [if_neg hab]
    rw [hR]
    apply Finset.sum_eq_zero
    intro chi _
    rw [ha0 chi, zero_mul]

private theorem cast_eq_iff_of_le {q : ℕ} {a b : ℕ} (ha1 : 1 ≤ a) (hb1 : 1 ≤ b)
    (haq : a ≤ q) (hbq : b ≤ q) : ((a : ZMod q) = (b : ZMod q) ↔ a = b) := by
  have ha' : a - 1 < q := by omega
  have hb' : b - 1 < q := by omega
  constructor
  · intro h
    have h2 : ((a - 1 : ℕ) : ZMod q) = ((b - 1 : ℕ) : ZMod q) := by
      rw [Nat.cast_sub ha1, Nat.cast_sub hb1, Nat.cast_one]
      exact congrArg (fun z : ZMod q => z - 1) h
    rw [ZMod.natCast_eq_natCast_iff] at h2
    have h3 := Nat.ModEq.eq_of_lt_of_lt h2 ha' hb'
    omega
  · intro h
    rw [h]

private theorem char_l2 {q : ℕ} [NeZero q] (M : ℕ) (hMq : M ≤ q) (c : ℕ → ℂ) :
    ∑ chi : DirichletCharacter ℂ q, ‖∑ u ∈ Finset.Icc 1 M, c u * chi (u : ZMod q)‖ ^ 2
      ≤ (q.totient : ℝ) * ∑ u ∈ Finset.Icc 1 M, ‖c u‖ ^ 2 := by
  classical
  set s := Finset.Icc 1 M with hs
  have hpt : ∀ chi : DirichletCharacter ℂ q,
      ((‖∑ u ∈ s, c u * chi (u : ZMod q)‖ ^ 2 : ℝ) : ℂ)
        = ∑ a ∈ s, ∑ b ∈ s,
            (c a * (starRingEnd ℂ) (c b)) *
              (chi (a : ZMod q) * (starRingEnd ℂ) (chi (b : ZMod q))) := by
    intro chi
    have h1 : ((‖∑ u ∈ s, c u * chi (u : ZMod q)‖ ^ 2 : ℝ) : ℂ)
        = (∑ u ∈ s, c u * chi (u : ZMod q)) *
            (starRingEnd ℂ) (∑ u ∈ s, c u * chi (u : ZMod q)) := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self, mul_comm]
    rw [h1, map_sum, Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    rw [map_mul]
    ring
  have hswap : ∑ chi : DirichletCharacter ℂ q, ∑ a ∈ s, ∑ b ∈ s,
        (c a * (starRingEnd ℂ) (c b)) *
          (chi (a : ZMod q) * (starRingEnd ℂ) (chi (b : ZMod q)))
      = ∑ a ∈ s, ∑ b ∈ s, ∑ chi : DirichletCharacter ℂ q,
        (c a * (starRingEnd ℂ) (c b)) *
          (chi (a : ZMod q) * (starRingEnd ℂ) (chi (b : ZMod q))) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.sum_comm]
  have hmod : ∀ a ∈ s, ∀ b ∈ s, ((a : ZMod q) = (b : ZMod q) ↔ a = b) := by
    intro a ha b hb
    obtain ⟨ha1, haM⟩ := Finset.mem_Icc.mp ha
    obtain ⟨hb1, hbM⟩ := Finset.mem_Icc.mp hb
    exact cast_eq_iff_of_le ha1 hb1 (le_trans haM hMq) (le_trans hbM hMq)
  have hinner : ∀ a ∈ s, ∀ b ∈ s, ∑ chi : DirichletCharacter ℂ q,
        (c a * (starRingEnd ℂ) (c b)) *
          (chi (a : ZMod q) * (starRingEnd ℂ) (chi (b : ZMod q)))
      = (c a * (starRingEnd ℂ) (c b)) *
          (if (a : ZMod q) = (b : ZMod q) then
            (if IsUnit (a : ZMod q) then (q.totient : ℂ) else 0) else 0) := by
    intro a _ b _
    rw [← Finset.mul_sum, chi_pair]
  have hcollapse : ∀ a ∈ s,
      ∑ b ∈ s, (c a * (starRingEnd ℂ) (c b)) *
          (if (a : ZMod q) = (b : ZMod q) then
            (if IsUnit (a : ZMod q) then (q.totient : ℂ) else 0) else 0)
        = (c a * (starRingEnd ℂ) (c a)) *
            (if IsUnit (a : ZMod q) then (q.totient : ℂ) else 0) := by
    intro a ha
    have h1 : ∀ b ∈ s, (c a * (starRingEnd ℂ) (c b)) *
          (if (a : ZMod q) = (b : ZMod q) then
            (if IsUnit (a : ZMod q) then (q.totient : ℂ) else 0) else 0)
        = (if b = a then (c a * (starRingEnd ℂ) (c a)) *
            (if IsUnit (a : ZMod q) then (q.totient : ℂ) else 0) else 0) := by
      intro b hb
      have hiff := hmod a ha b hb
      by_cases h : b = a
      · subst h
        simp
      · rw [if_neg h, if_neg (fun hh => h (hiff.mp hh).symm)]
        simp
    rw [Finset.sum_congr rfl h1, Finset.sum_ite_eq']
    rw [if_pos ha]
  have hdiag : ∀ a ∈ s, (c a * (starRingEnd ℂ) (c a)) *
        (if IsUnit (a : ZMod q) then (q.totient : ℂ) else 0)
      = ((if IsUnit (a : ZMod q) then (q.totient : ℝ) * ‖c a‖ ^ 2 else 0 : ℝ) : ℂ) := by
    intro a _
    by_cases h : IsUnit (a : ZMod q)
    · rw [if_pos h, if_pos h, Complex.ofReal_mul, Complex.ofReal_natCast]
      have h2 : ((‖c a‖ ^ 2 : ℝ) : ℂ) = c a * (starRingEnd ℂ) (c a) := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self, mul_comm]
      rw [h2, mul_comm]
    · rw [if_neg h, if_neg h, Complex.ofReal_zero, mul_zero]
  have hmain : ((∑ chi : DirichletCharacter ℂ q,
        ‖∑ u ∈ s, c u * chi (u : ZMod q)‖ ^ 2 : ℝ) : ℂ)
      = ((∑ a ∈ s, (if IsUnit (a : ZMod q) then (q.totient : ℝ) * ‖c a‖ ^ 2 else 0) : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum, Complex.ofReal_sum]
    calc ∑ chi : DirichletCharacter ℂ q,
          ((‖∑ u ∈ s, c u * chi (u : ZMod q)‖ ^ 2 : ℝ) : ℂ)
        = ∑ chi : DirichletCharacter ℂ q, ∑ a ∈ s, ∑ b ∈ s,
            (c a * (starRingEnd ℂ) (c b)) *
              (chi (a : ZMod q) * (starRingEnd ℂ) (chi (b : ZMod q))) :=
          Finset.sum_congr rfl fun chi _ => hpt chi
      _ = ∑ a ∈ s, ∑ b ∈ s, ∑ chi : DirichletCharacter ℂ q,
            (c a * (starRingEnd ℂ) (c b)) *
              (chi (a : ZMod q) * (starRingEnd ℂ) (chi (b : ZMod q))) := hswap
      _ = ∑ a ∈ s, ∑ b ∈ s, (c a * (starRingEnd ℂ) (c b)) *
            (if (a : ZMod q) = (b : ZMod q) then
              (if IsUnit (a : ZMod q) then (q.totient : ℂ) else 0) else 0) := by
          apply Finset.sum_congr rfl
          intro a ha
          apply Finset.sum_congr rfl
          intro b hb
          exact hinner a ha b hb
      _ = ∑ a ∈ s, (c a * (starRingEnd ℂ) (c a)) *
            (if IsUnit (a : ZMod q) then (q.totient : ℂ) else 0) := by
          apply Finset.sum_congr rfl
          intro a ha
          exact hcollapse a ha
      _ = ∑ a ∈ s, ((if IsUnit (a : ZMod q) then (q.totient : ℝ) * ‖c a‖ ^ 2 else 0 : ℝ) : ℂ) :=
          Finset.sum_congr rfl hdiag
  have heq : ∑ chi : DirichletCharacter ℂ q, ‖∑ u ∈ s, c u * chi (u : ZMod q)‖ ^ 2
      = ∑ a ∈ s, (if IsUnit (a : ZMod q) then (q.totient : ℝ) * ‖c a‖ ^ 2 else 0) :=
    Complex.ofReal_injective hmain
  rw [heq]
  calc ∑ a ∈ s, (if IsUnit (a : ZMod q) then (q.totient : ℝ) * ‖c a‖ ^ 2 else 0)
      ≤ ∑ a ∈ s, (q.totient : ℝ) * ‖c a‖ ^ 2 := by
        apply Finset.sum_le_sum
        intro a _
        by_cases h : IsUnit (a : ZMod q)
        · rw [if_pos h]
        · rw [if_neg h]
          positivity
    _ = (q.totient : ℝ) * ∑ a ∈ s, ‖c a‖ ^ 2 := by rw [Finset.mul_sum]

end KcLem118

namespace KcLem118

open Finset

private theorem prime_dvd_finset_prod {p : ℕ} (hp : Nat.Prime p) {ι : Type*} (s : Finset ι)
    (g : ι → ℕ) : p ∣ ∏ i ∈ s, g i → ∃ i ∈ s, p ∣ g i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro h
    rw [Finset.prod_empty] at h
    have h1 : p ≤ 1 := Nat.le_of_dvd (by norm_num) h
    have h2 : 2 ≤ p := hp.two_le
    omega
  | insert a s ha ih =>
    intro h
    rw [Finset.prod_insert ha] at h
    rcases hp.dvd_mul.mp h with h1 | h1
    · exact ⟨a, Finset.mem_insert_self a s, h1⟩
    · obtain ⟨i, hi, h2⟩ := ih h1
      exact ⟨i, Finset.mem_insert_of_mem hi, h2⟩

private theorem adm_image {k : ℕ} (Pf : Fin k → Finset ℕ)
    (hdisj : ∀ i j : Fin k, i ≠ j → Disjoint (Pf i) (Pf j))
    (hprime : ∀ (i : Fin k) {p : ℕ}, p ∈ Pf i → Nat.Prime p)
    (f : Fin k → ℕ) (hf : ∀ i, f i ∈ Pf i) :
    KcG.Adm Pf (∏ i, f i) := by
  classical
  have hinj : Function.Injective f := by
    intro i j hij
    by_contra hne
    have h1 : f i ∈ Pf i := hf i
    have h2 : f i ∈ Pf j := hij.symm ▸ hf j
    exact Finset.disjoint_left.mp (hdisj i j hne) h1 h2
  have hbne : (∏ i, f i) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro i _
    exact (hprime i (hf i)).ne_zero
  have hpF : (∏ i, f i).primeFactors = Finset.univ.image f := by
    ext p
    rw [Nat.mem_primeFactors, Finset.mem_image]
    constructor
    · rintro ⟨hpp, hpdvd, -⟩
      obtain ⟨i, -, hidvd⟩ := prime_dvd_finset_prod hpp Finset.univ f hpdvd
      exact ⟨i, Finset.mem_univ i, ((Nat.prime_dvd_prime_iff_eq hpp (hprime i (hf i))).mp hidvd).symm⟩
    · rintro ⟨i, -, rfl⟩
      exact ⟨hprime i (hf i), Finset.dvd_prod_of_mem f (Finset.mem_univ i), hbne⟩
  have hprod_image : ∏ p ∈ Finset.univ.image f, p = ∏ i, f i := by
    rw [Finset.prod_image]
    intro x _ y _ hxy
    exact hinj hxy
  refine ⟨?_, ?_, ?_⟩
  · have h1 : Squarefree (∏ p ∈ (∏ i, f i).primeFactors, p) := Nat.squarefree_prod_primeFactors _
    rw [hpF, hprod_image] at h1
    exact h1
  · rw [hpF, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  · intro i
    have hset : (∏ i, f i).primeFactors.filter (fun l => l ∈ Pf i) = {f i} := by
      ext p
      rw [hpF, Finset.mem_filter, Finset.mem_image, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨j, -, rfl⟩, hpj⟩
        have hji : j = i := by
          by_contra hne
          exact Finset.disjoint_left.mp (hdisj j i hne) (hf j) hpj
        rw [hji]
      · rintro rfl
        exact ⟨⟨i, Finset.mem_univ i, rfl⟩, hf i⟩
    rw [hset, Finset.card_singleton]

end KcLem118

namespace KcLem118

open Finset

private theorem final_numerics (k n : ℕ) (qq N κ V Y ρ : ℝ) (hκ : 0 < κ) (hV : 0 < V)
    (hY : 0 < Y) (hρ : 0 < ρ) (hVk : (2 : ℝ) ^ (-(k : ℤ)) ≤ V)
    (hq : qq ≤ κ * N) (hn : N < (4 * Y) ^ (n + 1)) :
    (ρ ^ (2 * n))⁻¹ * (qq * ((Nat.factorial n : ℝ) ^ k * (16 / (V * Y)) ^ n))
      ≤ 4 * κ * Y * ((2 : ℝ) ^ (k + 6) * ρ ^ (-(2 : ℤ))) ^ n *
          (Nat.factorial n : ℝ) ^ k := by
  have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hz : (2 : ℝ) ^ (-(k : ℤ)) = ((2 : ℝ) ^ k)⁻¹ := by
    rw [zpow_neg, zpow_natCast]
  rw [hz] at hVk
  have hinvV : 1 / V ≤ (2 : ℝ) ^ k := by
    have hmul : ((2 : ℝ) ^ k)⁻¹ * (2 : ℝ) ^ k ≤ V * (2 : ℝ) ^ k :=
      mul_le_mul_of_nonneg_right hVk h2k.le
    rw [inv_mul_cancel₀ h2k.ne'] at hmul
    rw [div_le_iff₀ hV]
    linarith
  have hρn : (ρ ^ (2 * n))⁻¹ = ((ρ ^ 2)⁻¹) ^ n := by
    rw [pow_mul, inv_pow]
  have hρz : ρ ^ (-(2 : ℤ)) = (ρ ^ 2)⁻¹ := by
    simp [zpow_neg]
  have hbase : ((ρ ^ 2)⁻¹) * (4 * Y) * (16 / (V * Y)) ≤ (2 : ℝ) ^ (k + 6) * ρ ^ (-(2 : ℤ)) := by
    rw [hρz, show (2 : ℝ) ^ (k + 6) = (2 : ℝ) ^ k * 64 by rw [pow_add]; norm_num]
    have h64 : ((ρ ^ 2)⁻¹) * (4 * Y) * (16 / (V * Y)) = ((ρ ^ 2)⁻¹) * (64 * (1 / V)) := by
      field_simp
      ring
    rw [h64]
    have h0 : (0 : ℝ) ≤ (ρ ^ 2)⁻¹ := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hinvV h0]
  have hfac : (0 : ℝ) ≤ (Nat.factorial n : ℝ) ^ k := by positivity
  have hκY : (0 : ℝ) ≤ 4 * κ * Y := by positivity
  have hstep1 : ((ρ ^ 2)⁻¹) ^ n * (qq * ((Nat.factorial n : ℝ) ^ k * (16 / (V * Y)) ^ n))
      ≤ ((ρ ^ 2)⁻¹) ^ n * ((κ * N) * ((Nat.factorial n : ℝ) ^ k * (16 / (V * Y)) ^ n)) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply mul_le_mul_of_nonneg_right hq (by positivity)
  have hstep2 : ((ρ ^ 2)⁻¹) ^ n * ((κ * N) * ((Nat.factorial n : ℝ) ^ k * (16 / (V * Y)) ^ n))
      ≤ ((ρ ^ 2)⁻¹) ^ n * ((κ * (4 * Y) ^ (n + 1)) *
          ((Nat.factorial n : ℝ) ^ k * (16 / (V * Y)) ^ n)) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact mul_le_mul_of_nonneg_left hn.le hκ.le
  have hstep3 : ((ρ ^ 2)⁻¹) ^ n * ((κ * (4 * Y) ^ (n + 1)) *
        ((Nat.factorial n : ℝ) ^ k * (16 / (V * Y)) ^ n))
      = 4 * κ * Y * ((Nat.factorial n : ℝ) ^ k * (((ρ ^ 2)⁻¹) * (4 * Y) * (16 / (V * Y))) ^ n) := by
    rw [pow_succ, mul_pow, mul_pow]
    ring
  calc (ρ ^ (2 * n))⁻¹ * (qq * ((Nat.factorial n : ℝ) ^ k * (16 / (V * Y)) ^ n))
      = ((ρ ^ 2)⁻¹) ^ n * (qq * ((Nat.factorial n : ℝ) ^ k * (16 / (V * Y)) ^ n)) := by
        rw [hρn]
    _ ≤ ((ρ ^ 2)⁻¹) ^ n * ((κ * N) * ((Nat.factorial n : ℝ) ^ k * (16 / (V * Y)) ^ n)) := hstep1
    _ ≤ ((ρ ^ 2)⁻¹) ^ n * ((κ * (4 * Y) ^ (n + 1)) *
          ((Nat.factorial n : ℝ) ^ k * (16 / (V * Y)) ^ n)) := hstep2
    _ = 4 * κ * Y * ((Nat.factorial n : ℝ) ^ k *
          (((ρ ^ 2)⁻¹) * (4 * Y) * (16 / (V * Y))) ^ n) := hstep3
    _ ≤ 4 * κ * Y * ((Nat.factorial n : ℝ) ^ k *
          (((2 : ℝ) ^ (k + 6)) * ρ ^ (-(2 : ℤ))) ^ n) := by
        apply mul_le_mul_of_nonneg_left _ hκY
        apply mul_le_mul_of_nonneg_left _ hfac
        apply pow_le_pow_left₀ (by positivity) hbase
    _ = 4 * κ * Y * ((2 : ℝ) ^ (k + 6) * ρ ^ (-(2 : ℤ))) ^ n *
          (Nat.factorial n : ℝ) ^ k := by ring

end KcLem118

set_option maxHeartbeats 2000000 in
theorem Conjectures.Goldbach.KcTargetLem118FewCharactersMultipliers : (
∀ (k : ℕ) (B A₀ θ₂ : ℝ), 1 ≤ k → 2 ≤ B → 0 < A₀ → A₀ ≤ B → 0 < θ₂ → θ₂ < 1 →
  ∀ (N : ℕ), 3 ≤ N →
    let L := Real.log (N : ℝ);
    ∀ (lam : Fin k → ℝ), (∀ i : Fin k, B * Real.log L ≤ lam i) → (∀ i : Fin k, lam i ≤ L ^ θ₂) →
      (∀ i j : Fin k, i < j → 7 * lam i ≤ lam j) →
      ∀ (Nstar : ℕ), N ∣ Nstar → Nstar ≤ N ^ 2 →
        let P := fun i : Fin k => (Finset.Icc 1 (Nat.ceil (Real.exp (2 * lam i)))).filter
          (fun p : ℕ => p.Prime ∧ Real.exp (lam i) < (p : ℝ) ∧ (p : ℝ) ≤ Real.exp (2 * lam i) ∧
            ¬ (p ∣ Nstar));
        let V := ∏ i : Fin k, ∑ p ∈ P i, (1 : ℝ) / (p : ℝ);
        let A := (Fintype.piFinset P).image (fun f : Fin k → ℕ => ∏ i : Fin k, f i);
        ∀ (Y : ℝ), 0 < Y → (∃ j : ℤ, Y = (2 : ℝ) ^ j) → (∃ a ∈ A, Y ≤ (a : ℝ) ∧ (a : ℝ) ≤ 4 * Y) →
          (2 : ℝ) ^ (-(k : ℤ)) ≤ V →
          ∀ (g : ℕ → ℂ), (∀ b : ℕ, ‖g b‖ ≤ 4 ∧ (g b ≠ 0 → Y ≤ (b : ℝ) ∧ (b : ℝ) ≤ 4 * Y)) →
            ∀ κ : ℕ, 1 ≤ κ → (κ : ℝ) ≤ L ^ A₀ → ∀ [NeZero (N * κ)],
              ∀ ρ : ℝ, 0 < ρ →
                ∀ n₀ : ℕ, (4 * Y) ^ n₀ ≤ (N : ℝ) → (N : ℝ) < (4 * Y) ^ (n₀ + 1) →
                  (((Finset.univ : Finset (DirichletCharacter ℂ (N * κ))).filter
                    (fun χ : DirichletCharacter ℂ (N * κ) =>
                      ρ < ‖(∑ b ∈ A, g b * χ (b : ZMod (N * κ)) / (b : ℝ)) / V‖)).card : ℝ) ≤
                    4 * (κ : ℝ) * Y * ((2 : ℝ) ^ (k + 6) * ρ ^ (-(2 : ℤ))) ^ n₀ *
                      (Nat.factorial n₀ : ℝ) ^ k
) := by
  classical
  intro k B A₀ θ₂ hk hB hA₀pos hA₀B hθ₂pos hθ₂lt N hN3 L lam hlow hhigh hsep Nstar hNdvd hNSq P V A
  intro Y hYpos hYpow hAex hV2k g hg κ hκ1 hκL hNZ ρ hρ n₀ hn₀lo hn₀hi
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hN3' : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN3
  have hL1 : 1 < L := by
    have h1 : Real.log 3 ≤ L := Real.log_le_log (by norm_num) hN3'
    have h2 : (1 : ℝ) < Real.log 3 := KcLem118.one_lt_log_three
    linarith
  have hlogL : 0 < Real.log L := Real.log_pos hL1
  have hlam0 : ∀ i : Fin k, 0 < lam i := by
    intro i
    have h1 := hlow i
    nlinarith
  have hPprime : ∀ (i : Fin k) {p : ℕ}, p ∈ P i → Nat.Prime p := by
    intro i p hp
    exact ((Finset.mem_filter.mp hp).2).1
  have hPlow : ∀ (i : Fin k) {p : ℕ}, p ∈ P i → Real.exp (lam i) < (p : ℝ) := by
    intro i p hp
    exact ((Finset.mem_filter.mp hp).2).2.1
  have hPhigh : ∀ (i : Fin k) {p : ℕ}, p ∈ P i → (p : ℝ) ≤ Real.exp (2 * lam i) := by
    intro i p hp
    exact ((Finset.mem_filter.mp hp).2).2.2.1
  have hdisj : ∀ i j : Fin k, i ≠ j → Disjoint (P i) (P j) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro p hpi hpj
    rcases lt_or_gt_of_ne hij with h | h
    · have h2 : 2 * lam i < lam j := by
        have h7 := hsep i j h
        have h0 := hlam0 i
        linarith
      have h3 : Real.exp (2 * lam i) < Real.exp (lam j) := Real.exp_lt_exp.mpr h2
      linarith [hPhigh i hpi, hPlow j hpj]
    · have h2 : 2 * lam j < lam i := by
        have h7 := hsep j i h
        have h0 := hlam0 j
        linarith
      have h3 : Real.exp (2 * lam j) < Real.exp (lam i) := Real.exp_lt_exp.mpr h2
      linarith [hPhigh j hpj, hPlow i hpi]
  have hadm : ∀ b ∈ A, KcG.Adm P b := by
    intro b hb
    obtain ⟨f, hf, hfb⟩ := Finset.mem_image.mp
      (show b ∈ (Fintype.piFinset P).image (fun f : Fin k → ℕ => ∏ i : Fin k, f i) from hb)
    rw [← hfb]
    exact KcLem118.adm_image P hdisj (fun i p hp => hPprime i hp) f
      (fun i => Fintype.mem_piFinset.mp hf i)
  have hVpos : 0 < V := by
    have h1 : (0 : ℝ) < (2 : ℝ) ^ (-(k : ℤ)) := by
      rw [zpow_neg, zpow_natCast]
      positivity
    linarith
  have hsumA : ∑ b ∈ A, (1 : ℝ) / (b : ℝ) ≤ V := KcG.sum_inv_le hdisj A hadm
  set h : ℕ → ℂ := fun b => if b ∈ A then g b / (((b : ℝ) : ℂ)) / ((V : ℂ)) else 0 with hh
  have hsupp : ∀ b, h b ≠ 0 → b ∈ A := by
    intro b hb
    by_contra hne
    exact hb (by simp only [hh, if_neg hne])
  have hgne : ∀ b, h b ≠ 0 → g b ≠ 0 := by
    intro b hb hg0
    exact hb (by simp only [hh, hg0, zero_div, ite_self])
  have hrange : ∀ b, h b ≠ 0 → Y ≤ (b : ℝ) ∧ (b : ℝ) ≤ 4 * Y := by
    intro b hb
    exact (hg b).2 (hgne b hb)
  have hnorm : ∀ b, h b ≠ 0 → ‖h b‖ ≤ 4 / (V * (b : ℝ)) := by
    intro b hb
    have hbA := hsupp b hb
    have hb0 : (0 : ℝ) < (b : ℝ) := lt_of_lt_of_le hYpos (hrange b hb).1
    have h4 : ‖g b‖ ≤ 4 := (hg b).1
    calc ‖h b‖ = ‖g b‖ / (b : ℝ) / V := by
          simp only [hh, if_pos hbA]
          simp only [norm_div, Complex.norm_real, Real.norm_eq_abs]
          rw [abs_of_pos hb0, abs_of_pos hVpos]
      _ = ‖g b‖ / (V * (b : ℝ)) := by
          field_simp
      _ ≤ 4 / (V * (b : ℝ)) :=
          div_le_div_of_nonneg_right h4 (le_of_lt (mul_pos hVpos hb0))
  have hW1 : 1 ≤ 4 * Y := by
    have h1 : (1 : ℝ) ≤ (4 * Y) ^ (n₀ + 1) := by linarith [hn₀hi, hN3']
    by_contra hcon
    push_neg at hcon
    have h2 : (4 * Y) ^ (n₀ + 1) ≤ 1 := by
      have h3 : (4 * Y) ^ (n₀ + 1) ≤ (1 : ℝ) ^ (n₀ + 1) := pow_le_pow_left₀ (by linarith) hcon.le _
      simpa using h3
    linarith
  have hbW : ∀ b, h b ≠ 0 → (b : ℝ) ≤ 4 * Y := fun b hb => (hrange b hb).2
  have hΓ : ∀ F : Finset ℕ, ∑ b ∈ F, ‖h b‖ ^ 2 ≤ 16 / (V * Y) := by
    refine KcG.gamma_bound A V Y hVpos hYpos hsumA h hsupp ?_
    intro b hb
    exact ⟨(hrange b hb).1, hnorm b hb⟩
  have hVY : (0 : ℝ) < V * Y := mul_pos hVpos hYpos
  have hΓ0 : (0 : ℝ) ≤ 16 / (V * Y) := div_nonneg (by norm_num) hVY.le
  have hfac0 : (0 : ℝ) ≤ (Nat.factorial n₀ : ℝ) ^ k := by positivity
  have hrest0 : (0 : ℝ) ≤ ((Nat.factorial n₀ : ℝ)) ^ k * (16 / (V * Y)) ^ n₀ :=
    mul_nonneg hfac0 (pow_nonneg hΓ0 n₀)
  have hρpow : (0 : ℝ) < ρ ^ (2 * n₀) := pow_pos hρ _
  have hρinv : (0 : ℝ) ≤ (ρ ^ (2 * n₀))⁻¹ := (inv_pos.mpr hρpow).le
  have hl2 : ∀ F : Finset ℕ,
      ∑ u ∈ F, ‖KcG.cn h n₀ u‖ ^ 2 ≤ ((Nat.factorial n₀ : ℝ)) ^ k * (16 / (V * Y)) ^ n₀ :=
    KcG.cn_l2 hdisj A hadm h hsupp (4 * Y) hW1 hbW (16 / (V * Y)) hΓ n₀
  have hsuppM : ∀ u, KcG.cn h n₀ u ≠ 0 → u ∈ Finset.Icc 1 (Nat.floor ((4 * Y) ^ n₀)) := by
    intro u hu
    obtain ⟨-, h1, h2⟩ := KcG.cn_lev A hadm h hsupp (4 * Y) hW1 hbW n₀ u hu
    exact Finset.mem_Icc.mpr ⟨h1, Nat.le_floor h2⟩
  set m : ℕ := Nat.floor (4 * Y) with hm
  have hhm : ∀ b, h b ≠ 0 → b ∈ Finset.Icc 1 m := by
    intro b hb
    have hb0 : (0 : ℝ) < (b : ℝ) := lt_of_lt_of_le hYpos (hrange b hb).1
    have hb1 : 1 ≤ b := by
      have h0 : 0 < b := by exact_mod_cast hb0
      omega
    exact Finset.mem_Icc.mpr ⟨hb1, Nat.le_floor (hrange b hb).2⟩
  have hpow : ∀ chi : DirichletCharacter ℂ (N * κ),
      ((∑ b ∈ A, g b * chi (b : ZMod (N * κ)) / (b : ℝ)) / (V : ℂ)) ^ n₀
        = ∑ u ∈ Finset.Icc 1 (Nat.floor ((4 * Y) ^ n₀)),
            KcG.cn h n₀ u * chi (u : ZMod (N * κ)) := by
    intro chi
    have e1 : ((∑ b ∈ A, g b * chi (b : ZMod (N * κ)) / (b : ℝ)) / (V : ℂ))
        = ∑ b ∈ A, h b * chi (b : ZMod (N * κ)) := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro b hb
      simp only [hh, if_pos hb]
      ring
    have e2 : (∑ b ∈ A, h b * chi (b : ZMod (N * κ)))
        = ∑ b ∈ Finset.Icc 1 m, chi (b : ZMod (N * κ)) * h b := by
      have h1 : (∑ b ∈ A, h b * chi (b : ZMod (N * κ)))
          = ∑ b ∈ A ∪ Finset.Icc 1 m, h b * chi (b : ZMod (N * κ)) := by
        apply Finset.sum_subset Finset.subset_union_left
        intro b _ hbA
        have h0 : h b = 0 := by
          by_contra hne
          exact hbA (hsupp b hne)
        rw [h0, zero_mul]
      have h2 : (∑ b ∈ Finset.Icc 1 m, chi (b : ZMod (N * κ)) * h b)
          = ∑ b ∈ A ∪ Finset.Icc 1 m, chi (b : ZMod (N * κ)) * h b := by
        apply Finset.sum_subset Finset.subset_union_right
        intro b _ hbm
        have h0 : h b = 0 := by
          by_contra hne
          exact hbm (hhm b hne)
        rw [h0, mul_zero]
      rw [h1, h2]
      apply Finset.sum_congr rfl
      intro b _
      ring
    rw [e1, e2]
    exact KcLem118.pow_poly_zero chi h m hhm n₀ (Nat.floor ((4 * Y) ^ n₀)) hsuppM
  set T : DirichletCharacter ℂ (N * κ) → ℂ := fun chi =>
    ∑ u ∈ Finset.Icc 1 (Nat.floor ((4 * Y) ^ n₀)), KcG.cn h n₀ u * chi (u : ZMod (N * κ)) with hT
  set Sf : DirichletCharacter ℂ (N * κ) → ℝ := fun chi =>
    ‖(∑ b ∈ A, g b * chi (b : ZMod (N * κ)) / (b : ℝ)) / (V : ℂ)‖ with hSf
  set cnt : ℝ := ((((Finset.univ : Finset (DirichletCharacter ℂ (N * κ))).filter
    (fun chi => ρ < Sf chi)).card : ℕ) : ℝ) with hcnt
  have hMq : Nat.floor ((4 * Y) ^ n₀) ≤ N * κ := by
    have h1 : ((Nat.floor ((4 * Y) ^ n₀) : ℕ) : ℝ) ≤ (4 * Y) ^ n₀ := Nat.floor_le (by positivity)
    have h2 : (4 * Y) ^ n₀ ≤ (N : ℝ) := hn₀lo
    have h3 : (N : ℝ) ≤ ((N * κ : ℕ) : ℝ) := by
      have h5 : (1 : ℝ) ≤ (κ : ℝ) := by exact_mod_cast hκ1
      push_cast
      nlinarith [hN0.le]
    exact_mod_cast le_trans h1 (le_trans h2 h3)
  have hchar := KcLem118.char_l2 (q := N * κ) (Nat.floor ((4 * Y) ^ n₀)) hMq
    (fun u => KcG.cn h n₀ u)
  have hcn := hl2 (Finset.Icc 1 (Nat.floor ((4 * Y) ^ n₀)))
  have hmoment : ∑ chi : DirichletCharacter ℂ (N * κ), ‖T chi‖ ^ 2
      ≤ ((N * κ).totient : ℝ) * (((Nat.factorial n₀ : ℝ)) ^ k * (16 / (V * Y)) ^ n₀) := by
    calc ∑ chi : DirichletCharacter ℂ (N * κ), ‖T chi‖ ^ 2
        ≤ ((N * κ).totient : ℝ) *
            ∑ u ∈ Finset.Icc 1 (Nat.floor ((4 * Y) ^ n₀)), ‖KcG.cn h n₀ u‖ ^ 2 := hchar
      _ ≤ ((N * κ).totient : ℝ) *
            (((Nat.factorial n₀ : ℝ)) ^ k * (16 / (V * Y)) ^ n₀) :=
          mul_le_mul_of_nonneg_left hcn (Nat.cast_nonneg _)
  have hcount : cnt * ρ ^ (2 * n₀)
      ≤ ∑ chi : DirichletCharacter ℂ (N * κ), ‖T chi‖ ^ 2 := by
    have h1 : ∀ chi ∈ (Finset.univ : Finset (DirichletCharacter ℂ (N * κ))).filter
        (fun chi => ρ < Sf chi), ρ ^ (2 * n₀) ≤ ‖T chi‖ ^ 2 := by
      intro chi hchi
      have h2 := (Finset.mem_filter.mp hchi).2
      have h3 : ρ ^ (2 * n₀) ≤ Sf chi ^ (2 * n₀) := pow_le_pow_left₀ hρ.le h2.le (2 * n₀)
      have h4 : Sf chi ^ (2 * n₀) = ‖T chi‖ ^ 2 := by
        rw [show 2 * n₀ = n₀ * 2 by ring, pow_mul, ← norm_pow, hpow chi]
      linarith
    calc cnt * ρ ^ (2 * n₀)
        = ∑ chi ∈ (Finset.univ : Finset (DirichletCharacter ℂ (N * κ))).filter
            (fun chi => ρ < Sf chi), ρ ^ (2 * n₀) := by
          rw [hcnt, Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ chi ∈ (Finset.univ : Finset (DirichletCharacter ℂ (N * κ))).filter
            (fun chi => ρ < Sf chi), ‖T chi‖ ^ 2 := Finset.sum_le_sum h1
      _ ≤ ∑ chi : DirichletCharacter ℂ (N * κ), ‖T chi‖ ^ 2 := by
          apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          intro chi _ _
          positivity
  have hfin : ((N * κ).totient : ℝ) ≤ (κ : ℝ) * (N : ℝ) := by
    have h1 : ((N * κ).totient : ℝ) ≤ ((N * κ : ℕ) : ℝ) := by
      exact_mod_cast Nat.totient_le (N * κ)
    have h2 : ((N * κ : ℕ) : ℝ) = (N : ℝ) * (κ : ℝ) := by
      push_cast
      ring
    rw [h2] at h1
    linarith
  have hκ0 : (0 : ℝ) < (κ : ℝ) := by exact_mod_cast hκ1
  have hmain : cnt ≤ (ρ ^ (2 * n₀))⁻¹ * (((N * κ).totient : ℝ) *
      (((Nat.factorial n₀ : ℝ)) ^ k * (16 / (V * Y)) ^ n₀)) := by
    have hle := le_trans hcount hmoment
    calc cnt = (ρ ^ (2 * n₀))⁻¹ * (cnt * ρ ^ (2 * n₀)) := by
          field_simp
      _ ≤ (ρ ^ (2 * n₀))⁻¹ * (((N * κ).totient : ℝ) *
            (((Nat.factorial n₀ : ℝ)) ^ k * (16 / (V * Y)) ^ n₀)) :=
          mul_le_mul_of_nonneg_left hle hρinv
  have hgoal : cnt ≤ 4 * (κ : ℝ) * Y * ((2 : ℝ) ^ (k + 6) * ρ ^ (-(2 : ℤ))) ^ n₀ *
      (Nat.factorial n₀ : ℝ) ^ k := by
    refine le_trans hmain ?_
    exact KcLem118.final_numerics k n₀ ((N * κ).totient : ℝ) (N : ℝ) (κ : ℝ) V Y ρ
      hκ0 hVpos hYpos hρ hV2k hfin hn₀hi
  exact hgoal
