import Conjectures.Goldbach.Maynard2019LargeBaseRestrictedDigits57over80.Hyperbola

namespace LargeBaseDigits
noncomputable section
open Maynard2019PrimesMissingDecimalDigit Finset Filter
open scoped Classical

section PascalAndBlocks

lemma finset_prod_le_prod {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfs : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hga : 0 ≤ g a := le_trans (hf a (Finset.mem_insert_self a s)) (hfg a (Finset.mem_insert_self a s))
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)) (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
      hfs hga

lemma sum_alt_choose {k : ℕ} (hk : 1 ≤ k) (r : ℕ) :
    ∑ j ∈ Finset.range (r + 1), (-1 : ℝ) ^ j * (k.choose j : ℝ) =
      (-1 : ℝ) ^ r * ((k - 1).choose r : ℝ) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ, ih]
    have hch : k.choose (r + 1) = (k - 1).choose r + (k - 1).choose (r + 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hk]
      exact Nat.choose_succ_succ (k - 1) r
    rw [hch, Nat.cast_add, pow_succ (-1 : ℝ) r]
    ring

noncomputable def brunBlockU (S : Finset ℕ) (m : ℕ) : ℝ :=
  ∑ T ∈ S.powerset.filter (fun T => T.card ≤ 2 * m), (-1 : ℝ) ^ T.card

noncomputable def brunBlockE (S : Finset ℕ) (m : ℕ) : ℝ :=
  ∑ _T ∈ S.powersetCard (2 * m), (1 : ℝ)

lemma brunBlockU_eq_sum_choose (S : Finset ℕ) (m : ℕ) :
    brunBlockU S m = ∑ j ∈ Finset.range (2 * m + 1), (-1 : ℝ) ^ j * (S.card.choose j : ℝ) := by
  unfold brunBlockU
  have hmaps : ∀ T ∈ S.powerset.filter (fun T => T.card ≤ 2 * m), T.card ∈ Finset.range (2 * m + 1) := by
    intro T hT; exact Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hT).2; omega)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjle : j ≤ 2 * m := by have := Finset.mem_range.mp hj; omega
  have hfib : (S.powerset.filter (fun T => T.card ≤ 2 * m)).filter (fun T => T.card = j) =
      S.powersetCard j := by
    ext T; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard]
    constructor
    · rintro ⟨⟨hTS, _⟩, hcard⟩; exact ⟨hTS, hcard⟩
    · rintro ⟨hTS, hcard⟩; exact ⟨⟨hTS, by omega⟩, hcard⟩
  rw [hfib]
  calc ∑ T ∈ S.powersetCard j, (-1 : ℝ) ^ T.card
      = ∑ _T ∈ S.powersetCard j, (-1 : ℝ) ^ j :=
        Finset.sum_congr rfl fun T hT => by rw [(Finset.mem_powersetCard.mp hT).2]
    _ = ((S.powersetCard j).card : ℝ) * (-1 : ℝ) ^ j := by rw [Finset.sum_const, nsmul_eq_mul]
    _ = (-1 : ℝ) ^ j * (S.card.choose j : ℝ) := by rw [Finset.card_powersetCard]; ring

lemma brunBlockU_ge_ind (S : Finset ℕ) (m : ℕ) :
    (if S = ∅ then (1 : ℝ) else 0) ≤ brunBlockU S m := by
  rw [brunBlockU_eq_sum_choose]
  by_cases hS : S = ∅
  · subst hS
    simp only [↓reduceIte, Finset.card_empty]
    have h1 : ∑ j ∈ Finset.range (2 * m + 1), (-1 : ℝ) ^ j * ((0 : ℕ).choose j : ℝ) = 1 := by
      rw [Finset.sum_eq_single 0]
      · simp
      · intro j _ hj0
        cases j with
        | zero => contradiction
        | succ j' => simp
      · intro h0; exfalso; exact h0 (Finset.mem_range.mpr (by omega))
    linarith
  · simp only [hS, ↓reduceIte]
    have hpos : 1 ≤ S.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hS)
    rw [sum_alt_choose hpos (2 * m)]
    have hpow : (-1 : ℝ) ^ (2 * m) = 1 := by rw [pow_mul]; norm_num
    rw [hpow, one_mul]; exact Nat.cast_nonneg _

lemma brunBlockU_nonneg (S : Finset ℕ) (m : ℕ) : 0 ≤ brunBlockU S m := by
  have h1 := brunBlockU_ge_ind S m
  have h2 : (0 : ℝ) ≤ if S = ∅ then 1 else 0 := by split_ifs <;> norm_num
  linarith

lemma brunBlockE_nonneg (S : Finset ℕ) (m : ℕ) : 0 ≤ brunBlockE S m := by
  unfold brunBlockE; exact Finset.sum_nonneg fun _ _ => by norm_num

lemma brunBlockU_sub_ind_le (S : Finset ℕ) (m : ℕ) :
    brunBlockU S m - (if S = ∅ then (1 : ℝ) else 0) ≤ brunBlockE S m := by
  rw [brunBlockU_eq_sum_choose]
  unfold brunBlockE
  rw [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_powersetCard]
  by_cases hS : S = ∅
  · subst hS
    simp only [↓reduceIte, Finset.card_empty]
    have h1 : ∑ j ∈ Finset.range (2 * m + 1), (-1 : ℝ) ^ j * ((0 : ℕ).choose j : ℝ) = 1 := by
      rw [Finset.sum_eq_single 0]
      · simp
      · intro j _ hj0
        cases j with
        | zero => contradiction
        | succ j' => simp
      · intro h0; exfalso; exact h0 (Finset.mem_range.mpr (by omega))
    rw [h1, sub_self]; exact Nat.cast_nonneg _
  · simp only [hS, ↓reduceIte, sub_zero]
    have hpos : 1 ≤ S.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hS)
    rw [sum_alt_choose hpos (2 * m)]
    have hpow : (-1 : ℝ) ^ (2 * m) = 1 := by rw [pow_mul]; norm_num
    rw [hpow, one_mul]
    exact_mod_cast Nat.choose_le_choose (2 * m) (Nat.sub_le S.card 1)

lemma prod_sub_prod_le_sum_tail {J : ℕ} (a b : Fin J → ℝ)
    (ha0 : ∀ i, 0 ≤ a i) (ha1 : ∀ i, a i ≤ 1) (hab : ∀ i, a i ≤ b i) :
    (∏ i : Fin J, b i) - (∏ i : Fin J, a i) ≤
      ∑ j : Fin J, (b j - a j) * ∏ i ∈ Finset.univ.filter (fun i : Fin J => j < i), b i := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.sum_univ_succ]
    have hsplit : b 0 * (∏ i : Fin J, b i.succ) - a 0 * (∏ i : Fin J, a i.succ) =
        (b 0 - a 0) * (∏ i : Fin J, b i.succ) +
        a 0 * ((∏ i : Fin J, b i.succ) - (∏ i : Fin J, a i.succ)) := by ring
    rw [hsplit]
    have h0_eq : ∏ i ∈ Finset.univ.filter (fun i : Fin (J + 1) => (0 : Fin (J + 1)) < i), b i =
        ∏ i : Fin J, b i.succ := by
      refine Finset.prod_bij (fun i _ => i.pred (by
        have hi := (Finset.mem_filter.mp ‹_›).2; exact Fin.ne_of_gt hi)) ?_ ?_ ?_ ?_
      · intro i _; exact Finset.mem_univ _
      · intro i₁ hi₁ i₂ hi₂ heq
        have h1 : i₁ ≠ 0 := Fin.ne_of_gt (Finset.mem_filter.mp hi₁).2
        have h2 : i₂ ≠ 0 := Fin.ne_of_gt (Finset.mem_filter.mp hi₂).2
        have := congrArg Fin.succ heq
        rwa [Fin.succ_pred i₁ h1, Fin.succ_pred i₂ h2] at this
      · intro j _
        exact ⟨j.succ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.succ_pos j⟩, Fin.pred_succ j⟩
      · intro i hi
        have h1 : i ≠ 0 := Fin.ne_of_gt (Finset.mem_filter.mp hi).2
        rw [Fin.succ_pred i h1]
    have htail_eq : ∀ j : Fin J,
        ∏ i ∈ Finset.univ.filter (fun i : Fin (J + 1) => j.succ < i), b i =
        ∏ i ∈ Finset.univ.filter (fun i : Fin J => j < i), b i.succ := fun j => by
      refine Finset.prod_bij (fun i hi => i.pred (by
        have hlt := (Finset.mem_filter.mp hi).2
        exact Fin.ne_of_gt (lt_trans (Fin.succ_pos j) hlt))) ?_ ?_ ?_ ?_
      · intro i hi
        have hlt := (Finset.mem_filter.mp hi).2
        have hne : i ≠ 0 := Fin.ne_of_gt (lt_trans (Fin.succ_pos j) hlt)
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [← Fin.succ_lt_succ_iff, Fin.succ_pred i hne]; exact hlt
      · intro i₁ hi₁ i₂ hi₂ heq
        have h1 : i₁ ≠ 0 := Fin.ne_of_gt (lt_trans (Fin.succ_pos j) (Finset.mem_filter.mp hi₁).2)
        have h2 : i₂ ≠ 0 := Fin.ne_of_gt (lt_trans (Fin.succ_pos j) (Finset.mem_filter.mp hi₂).2)
        have := congrArg Fin.succ heq
        rwa [Fin.succ_pred i₁ h1, Fin.succ_pred i₂ h2] at this
      · intro i hi
        exact ⟨i.succ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.succ_lt_succ_iff.mpr (Finset.mem_filter.mp hi).2⟩,
          Fin.pred_succ i⟩
      · intro i hi
        have h1 : i ≠ 0 := Fin.ne_of_gt (lt_trans (Fin.succ_pos j) (Finset.mem_filter.mp hi).2)
        rw [Fin.succ_pred i h1]
    rw [h0_eq]
    refine add_le_add le_rfl ?_
    have hdiff_nn : 0 ≤ (∏ i : Fin J, b i.succ) - (∏ i : Fin J, a i.succ) := by
      have : ∏ i : Fin J, a i.succ ≤ ∏ i : Fin J, b i.succ :=
        finset_prod_le_prod (Finset.univ : Finset (Fin J)) (fun i => a i.succ) (fun i => b i.succ)
          (fun i _ => ha0 i.succ) (fun i _ => hab i.succ)
      linarith
    calc a 0 * ((∏ i : Fin J, b i.succ) - (∏ i : Fin J, a i.succ))
        ≤ 1 * ((∏ i : Fin J, b i.succ) - (∏ i : Fin J, a i.succ)) :=
          mul_le_mul_of_nonneg_right (ha1 0) hdiff_nn
      _ = (∏ i : Fin J, b i.succ) - (∏ i : Fin J, a i.succ) := one_mul _
      _ ≤ ∑ j : Fin J, (b j.succ - a j.succ) * ∏ i ∈ Finset.univ.filter (fun i : Fin J => j < i), b i.succ :=
          ih (fun i => a i.succ) (fun i => b i.succ) (fun i => ha0 i.succ) (fun i => ha1 i.succ) (fun i => hab i.succ)
      _ = ∑ j : Fin J, (b j.succ - a j.succ) * ∏ i ∈ Finset.univ.filter (fun i : Fin (J + 1) => j.succ < i), b i :=
          Finset.sum_congr rfl fun j _ => by rw [htail_eq j]

end PascalAndBlocks

section SubsetPartitionAndExpansion

def brunPrimes (z : ℕ) : Finset ℕ :=
  (Finset.Ico 2 z).filter Nat.Prime

lemma mem_brunPrimes {z p : ℕ} :
    p ∈ brunPrimes z ↔ 2 ≤ p ∧ p < z ∧ p.Prime := by
  unfold brunPrimes
  simp only [Finset.mem_filter, Finset.mem_Ico]
  tauto

lemma prod_primes_injOn {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    Set.InjOn (fun T : Finset ℕ => ∏ p ∈ T, p) (S.powerset : Set (Finset ℕ)) := by
  intro T₁ hT₁ T₂ hT₂ heq
  have hT₁' : T₁ ⊆ S := Finset.mem_powerset.mp hT₁
  have hT₂' : T₂ ⊆ S := Finset.mem_powerset.mp hT₂
  have hpf : ∀ T : Finset ℕ, T ⊆ S → (∏ p ∈ T, p).primeFactors = T := fun T hT => by
    induction T using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      have hap : a.Prime := hS a (hT (Finset.mem_insert_self a s))
      have hs : s ⊆ S := fun x hx => hT (Finset.mem_insert_of_mem hx)
      have hs0 : ∏ p ∈ s, p ≠ 0 := Finset.prod_ne_zero_iff.mpr fun x hx => (hS x (hs hx)).ne_zero
      rw [Finset.prod_insert ha, Nat.primeFactors_mul hap.ne_zero hs0, hap.primeFactors, ih hs]
      ext x; simp
  dsimp only at heq
  rw [← hpf T₁ hT₁', ← hpf T₂ hT₂', heq]

lemma prod_primes_dvd_iff {T : Finset ℕ} (hT : ∀ p ∈ T, p.Prime) {n : ℕ} :
    (∏ p ∈ T, p) ∣ n ↔ ∀ p ∈ T, p ∣ n := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hap : a.Prime := hT a (Finset.mem_insert_self a s)
    have hs : ∀ p ∈ s, p.Prime := fun p hp => hT p (Finset.mem_insert_of_mem hp)
    rw [Finset.prod_insert ha]
    have hcop : Nat.Coprime a (∏ p ∈ s, p) :=
      Nat.coprime_prod_right_iff.mpr fun p hp =>
        (Nat.coprime_primes hap (hs p hp)).mpr (fun heq => ha (heq ▸ hp))
    have hmul_iff : a * (∏ p ∈ s, p) ∣ n ↔ a ∣ n ∧ (∏ p ∈ s, p) ∣ n :=
      ⟨fun h => ⟨dvd_trans (dvd_mul_right _ _) h, dvd_trans (dvd_mul_left _ _) h⟩,
       fun ⟨h1, h2⟩ => hcop.mul_dvd_of_dvd_of_dvd h1 h2⟩
    rw [hmul_iff, ih hs]
    constructor
    · rintro ⟨ha_d, hs_d⟩ p hp
      rcases Finset.mem_insert.mp hp with rfl | hps
      · exact ha_d
      · exact hs_d p hps
    · intro h
      exact ⟨h a (Finset.mem_insert_self a s), fun p hp => h p (Finset.mem_insert_of_mem hp)⟩

lemma prod_sum_powerset_disjUnion {ι : Type*} [DecidableEq ι] (I : Finset ι)
    (P : ι → Finset ℕ) (hdisj : (I : Set ι).PairwiseDisjoint P)
    (pred : ι → Finset ℕ → Prop) [∀ i, DecidablePred (pred i)]
    (f : ℕ → ℝ) :
    ∏ i ∈ I, (∑ S ∈ (P i).powerset.filter (pred i), ∏ p ∈ S, f p) =
      ∑ T ∈ (I.biUnion P).powerset.filter (fun T => ∀ i ∈ I, pred i (T ∩ P i)), ∏ p ∈ T, f p := by
  induction I using Finset.induction_on with
  | empty => simp
  | insert a I ha ih =>
    have hdisj_I : (I : Set ι).PairwiseDisjoint P :=
      hdisj.subset (Finset.coe_subset.mpr (Finset.subset_insert a I))
    have hdisj_a : Disjoint (P a) (I.biUnion P) := by
      rw [Finset.disjoint_biUnion_right]
      intro i hi
      exact hdisj (Finset.mem_insert_self a I) (Finset.mem_insert_of_mem hi) (fun h => ha (h ▸ hi))
    rw [Finset.prod_insert ha, ih hdisj_I, Finset.sum_mul_sum, ← Finset.sum_product']
    set A := (P a).powerset.filter (pred a)
    set B := (I.biUnion P).powerset.filter (fun T => ∀ i ∈ I, pred i (T ∩ P i))
    set C := ((insert a I).biUnion P).powerset.filter (fun T => ∀ i ∈ insert a I, pred i (T ∩ P i))
    refine Finset.sum_bij (fun x _ => x.1 ∪ x.2) ?_ ?_ ?_ ?_
    · intro x hx
      rcases Finset.mem_product.mp hx with ⟨hx1, hx2⟩
      rcases Finset.mem_filter.mp hx1 with ⟨hx1_sub, hx1_p⟩
      rcases Finset.mem_filter.mp hx2 with ⟨hx2_sub, hx2_p⟩
      rw [Finset.mem_powerset] at hx1_sub hx2_sub
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_⟩
      · rw [Finset.biUnion_insert]; exact Finset.union_subset_union hx1_sub hx2_sub
      · intro i hi
        rcases Finset.mem_insert.mp hi with rfl | hiI
        · have hint : (x.1 ∪ x.2) ∩ P i = x.1 := by
            rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hx1_sub,
              Finset.disjoint_iff_inter_eq_empty.mp (Disjoint.mono hx2_sub le_rfl hdisj_a.symm),
              Finset.union_empty]
          rw [hint]; exact hx1_p
        · have hdisj_i : Disjoint (P a) (P i) :=
            hdisj (Finset.mem_insert_self a I) (Finset.mem_insert_of_mem hiI) (fun h => ha (h ▸ hiI))
          have hint : (x.1 ∪ x.2) ∩ P i = x.2 ∩ P i := by
            rw [Finset.union_inter_distrib_right,
              Finset.disjoint_iff_inter_eq_empty.mp (Disjoint.mono hx1_sub le_rfl hdisj_i),
              Finset.empty_union]
          rw [hint]; exact hx2_p i hiI
    · intro x₁ hx₁ x₂ hx₂ heq
      rcases Finset.mem_product.mp hx₁ with ⟨h11, h12⟩
      rcases Finset.mem_product.mp hx₂ with ⟨h21, h22⟩
      have hs11 : x₁.1 ⊆ P a := Finset.mem_powerset.mp (Finset.mem_filter.mp h11).1
      have hs12 : x₁.2 ⊆ I.biUnion P := Finset.mem_powerset.mp (Finset.mem_filter.mp h12).1
      have hs21 : x₂.1 ⊆ P a := Finset.mem_powerset.mp (Finset.mem_filter.mp h21).1
      have hs22 : x₂.2 ⊆ I.biUnion P := Finset.mem_powerset.mp (Finset.mem_filter.mp h22).1
      have h1 : x₁.1 = x₂.1 := by
        have := congrArg (· ∩ P a) heq
        simp only [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hs11,
          Finset.inter_eq_left.mpr hs21,
          Finset.disjoint_iff_inter_eq_empty.mp (Disjoint.mono hs12 le_rfl hdisj_a.symm),
          Finset.disjoint_iff_inter_eq_empty.mp (Disjoint.mono hs22 le_rfl hdisj_a.symm),
          Finset.union_empty] at this
        exact this
      have h2 : x₁.2 = x₂.2 := by
        have := congrArg (· ∩ I.biUnion P) heq
        simp only [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hs12,
          Finset.inter_eq_left.mpr hs22,
          Finset.disjoint_iff_inter_eq_empty.mp (Disjoint.mono hs11 le_rfl hdisj_a),
          Finset.disjoint_iff_inter_eq_empty.mp (Disjoint.mono hs21 le_rfl hdisj_a),
          Finset.empty_union] at this
        exact this
      exact Prod.ext h1 h2
    · intro T hT
      rcases Finset.mem_filter.mp hT with ⟨hT_sub, hT_p⟩
      rw [Finset.mem_powerset, Finset.biUnion_insert] at hT_sub
      refine ⟨(T ∩ P a, T ∩ I.biUnion P), Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right,
          hT_p a (Finset.mem_insert_self a I)⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right, fun i hi => ?_⟩
        have hPi_sub : P i ⊆ I.biUnion P := Finset.subset_biUnion_of_mem P hi
        have heq : (T ∩ I.biUnion P) ∩ P i = T ∩ P i := by
          rw [Finset.inter_assoc, Finset.inter_eq_right.mpr hPi_sub]
        rw [heq]; exact hT_p i (Finset.mem_insert_of_mem hi)
      · rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr hT_sub]
    · intro x hx
      rcases Finset.mem_product.mp hx with ⟨hx1, hx2⟩
      have hs1 : x.1 ⊆ P a := Finset.mem_powerset.mp (Finset.mem_filter.mp hx1).1
      have hs2 : x.2 ⊆ I.biUnion P := Finset.mem_powerset.mp (Finset.mem_filter.mp hx2).1
      rw [Finset.prod_union (Disjoint.mono hs1 hs2 hdisj_a)]

noncomputable def brunCut (z j : ℕ) : ℕ :=
  if j = 0 then z else ⌊(z : ℝ) ^ ((1 : ℝ) / ((2 ^ j : ℕ) : ℝ))⌋₊

lemma brunCut_zero (z : ℕ) : brunCut z 0 = z := by simp [brunCut]

lemma brunCut_anti {z : ℕ} (hz1 : 1 ≤ z) : Antitone (brunCut z) := by
  intro i j hij
  unfold brunCut
  split_ifs with hj hi hi
  · exact le_refl z
  · omega
  · have h1 : (z : ℝ) ^ ((1 : ℝ) / ((2 ^ j : ℕ) : ℝ)) ≤ (z : ℝ) := by
      have hzR : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz1
      calc (z : ℝ) ^ ((1 : ℝ) / ((2 ^ j : ℕ) : ℝ)) ≤ (z : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hzR (div_le_one_of_le₀
              (by exact_mod_cast Nat.one_le_pow j 2 (by norm_num)) (by positivity))
        _ = (z : ℝ) := Real.rpow_one _
    exact Nat.floor_le_of_le h1
  · refine Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hz1) ?_)
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.pow_le_pow_right (by norm_num) hij)

lemma brunCut_le_rpow {z : ℕ} (hz1 : 1 ≤ z) (j : ℕ) :
    (brunCut z j : ℝ) ≤ (z : ℝ) ^ ((1 : ℝ) / ((2 ^ j : ℕ) : ℝ)) := by
  unfold brunCut
  split_ifs with hj
  · subst hj; simp
  · exact Nat.floor_le (by positivity)

def brunNumBlocks (z : ℕ) : ℕ := Nat.log 2 (Nat.log 2 z + 2) + 2

lemma brunCut_last_le_two {z : ℕ} (hz2 : 2 ≤ z) : brunCut z (brunNumBlocks z) ≤ 2 := by
  set J := brunNumBlocks z
  have hJ_pos : J ≠ 0 := by dsimp [J, brunNumBlocks]; omega
  unfold brunCut; simp only [hJ_pos, ↓reduceIte]
  have hpow_gt : Nat.log 2 z + 2 < 2 ^ J := by
    dsimp [J, brunNumBlocks]
    have h1 := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (Nat.log 2 z + 2)
    have h2 : 2 ^ (Nat.log 2 (Nat.log 2 z + 2) + 1) ≤ 2 ^ (Nat.log 2 (Nat.log 2 z + 2) + 2) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hz_lt : (z : ℝ) < (2 : ℝ) ^ (2 ^ J : ℕ) := by
    have h1 : z < 2 ^ (Nat.log 2 z + 1) := Nat.lt_pow_succ_log_self (by norm_num) z
    have h2 : 2 ^ (Nat.log 2 z + 1) ≤ 2 ^ (2 ^ J) := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact_mod_cast lt_of_lt_of_le h1 h2
  have hrpow_lt : (z : ℝ) ^ ((1 : ℝ) / ((2 ^ J : ℕ) : ℝ)) < 2 := by
    have hpos : (0 : ℝ) < (1 : ℝ) / ((2 ^ J : ℕ) : ℝ) := by positivity
    calc (z : ℝ) ^ ((1 : ℝ) / ((2 ^ J : ℕ) : ℝ))
        < ((2 : ℝ) ^ (2 ^ J : ℕ)) ^ ((1 : ℝ) / ((2 ^ J : ℕ) : ℝ)) :=
          Real.rpow_lt_rpow (Nat.cast_nonneg z) hz_lt hpos
      _ = 2 := by
          rw [← Real.rpow_natCast (2 : ℝ) (2 ^ J), ← Real.rpow_mul (by norm_num),
            mul_one_div_cancel (by positivity : ((2 ^ J : ℕ) : ℝ) ≠ 0), Real.rpow_one]
  have : ⌊(z : ℝ) ^ ((1 : ℝ) / ((2 ^ J : ℕ) : ℝ))⌋₊ < 2 := (Nat.floor_lt (by positivity)).mpr hrpow_lt
  omega

def brunBaseBlock (C₀ z : ℕ) : Finset ℕ :=
  (brunPrimes z).filter (· < C₀)

noncomputable def brunDyadicBlock (C₀ z : ℕ) (j : ℕ) : Finset ℕ :=
  (brunPrimes z).filter (fun p =>
    max C₀ (brunCut z (j + 1)) ≤ p ∧ p < max C₀ (brunCut z j))

noncomputable def brunPartition (C₀ z : ℕ) (J : ℕ) : Option (Fin J) → Finset ℕ
  | none => brunBaseBlock C₀ z
  | some j => brunDyadicBlock C₀ z j.1

lemma brunPartition_pairwiseDisjoint (C₀ z J : ℕ) (hz1 : 1 ≤ z) :
    ((Finset.univ : Finset (Option (Fin J))) : Set (Option (Fin J))).PairwiseDisjoint (brunPartition C₀ z J) := by
  intro x _ y _ hxy
  change Disjoint _ _
  rw [Finset.disjoint_left]
  intro p hpx hpy
  cases x with
  | none =>
    cases y with
    | none => exact hxy rfl
    | some j =>
      have h1 : p < C₀ := (Finset.mem_filter.mp hpx).2
      have h2 : C₀ ≤ p := (le_max_left C₀ _).trans (Finset.mem_filter.mp hpy).2.1
      omega
  | some i =>
    cases y with
    | none =>
      have h1 : C₀ ≤ p := (le_max_left C₀ _).trans (Finset.mem_filter.mp hpx).2.1
      have h2 : p < C₀ := (Finset.mem_filter.mp hpy).2
      omega
    | some j =>
      have hij : i.1 ≠ j.1 := fun h => hxy (congrArg some (Fin.ext h))
      have hi := (Finset.mem_filter.mp hpx).2
      have hj := (Finset.mem_filter.mp hpy).2
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · have hle : brunCut z j.1 ≤ brunCut z (i.1 + 1) := brunCut_anti hz1 (by omega)
        have : max C₀ (brunCut z j.1) ≤ max C₀ (brunCut z (i.1 + 1)) := max_le_max le_rfl hle
        omega
      · have hle : brunCut z i.1 ≤ brunCut z (j.1 + 1) := brunCut_anti hz1 (by omega)
        have : max C₀ (brunCut z i.1) ≤ max C₀ (brunCut z (j.1 + 1)) := max_le_max le_rfl hle
        omega

lemma brunPartition_biUnion_eq {C₀ z : ℕ} (hC₀ : 2 ≤ C₀) (hz2 : 2 ≤ z) :
    (Finset.univ : Finset (Option (Fin (brunNumBlocks z)))).biUnion
        (brunPartition C₀ z (brunNumBlocks z)) = brunPrimes z := by
  set J := brunNumBlocks z
  ext p
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨x, hx⟩
    cases x with
    | none => exact (Finset.mem_filter.mp hx).1
    | some j => exact (Finset.mem_filter.mp hx).1
  · intro hp
    by_cases hpC : p < C₀
    · exact ⟨none, Finset.mem_filter.mpr ⟨hp, hpC⟩⟩
    · push Not at hpC
      have hp_lt_z : p < z := (mem_brunPrimes.mp hp).2.1

      have h0 : p < max C₀ (brunCut z 0) := by rw [brunCut_zero]; exact lt_of_lt_of_le hp_lt_z (le_max_right _ _)
      have hJ : ¬ (p < max C₀ (brunCut z J)) := by
        have hle := brunCut_last_le_two hz2
        have : max C₀ (brunCut z J) = C₀ := max_eq_left (hle.trans hC₀)
        omega

      let P : ℕ → Prop := fun k => ¬ (p < max C₀ (brunCut z k))
      have hex : ∃ k, P k := ⟨J, hJ⟩
      let k₀ := Nat.find hex
      have hk₀_P : P k₀ := Nat.find_spec hex
      have hk₀_le : k₀ ≤ J := Nat.find_min' hex hJ
      have hk₀_pos : 1 ≤ k₀ := by
        by_contra h0'; have hk0 : k₀ = 0 := by omega
        rw [hk0] at hk₀_P; exact hk₀_P h0
      have hk₀_prev : p < max C₀ (brunCut z (k₀ - 1)) := by
        by_contra hnot; exact Nat.find_min hex (by omega : k₀ - 1 < k₀) hnot
      refine ⟨some ⟨k₀ - 1, by omega⟩, Finset.mem_filter.mpr ⟨hp, ?_, hk₀_prev⟩⟩
      have hsucc : k₀ - 1 + 1 = k₀ := by omega
      rw [hsucc]; exact not_lt.mp hk₀_P

noncomputable def brunUpperPred (C₀ z b : ℕ) (T : Finset ℕ) : Prop :=
  ∀ j : Fin (brunNumBlocks z), (T ∩ brunDyadicBlock C₀ z j.1).card ≤ 2 * (b + j.1 + 1)

noncomputable def brunErrPred (C₀ z b : ℕ) (j₀ : Fin (brunNumBlocks z)) (T : Finset ℕ) : Prop :=
  (∀ i : Fin (brunNumBlocks z), i < j₀ → T ∩ brunDyadicBlock C₀ z i.1 = ∅) ∧
  (T ∩ brunDyadicBlock C₀ z j₀.1).card = 2 * (b + j₀.1 + 1) ∧
  (∀ i : Fin (brunNumBlocks z), j₀ < i → (T ∩ brunDyadicBlock C₀ z i.1).card ≤ 2 * (b + i.1 + 1))

noncomputable def brunUpperSets (C₀ z b : ℕ) : Finset (Finset ℕ) :=
  @Finset.filter _ (brunUpperPred C₀ z b) (fun _ => Classical.propDecidable _) (brunPrimes z).powerset

noncomputable def brunErrSets (C₀ z b : ℕ) (j₀ : Fin (brunNumBlocks z)) : Finset (Finset ℕ) :=
  @Finset.filter _ (brunErrPred C₀ z b j₀) (fun _ => Classical.propDecidable _) (brunPrimes z).powerset

lemma brunErrSets_pairwiseDisjoint (C₀ z b : ℕ) :
    ((Finset.univ : Finset (Fin (brunNumBlocks z))) : Set (Fin (brunNumBlocks z))).PairwiseDisjoint (brunErrSets C₀ z b) := by
  intro j₀ _ j₁ _ hne
  change Disjoint _ _
  rw [Finset.disjoint_left]
  intro T h0 h1
  have hp0 : brunErrPred C₀ z b j₀ T := (@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mp h0 |>.2
  have hp1 : brunErrPred C₀ z b j₁ T := (@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mp h1 |>.2
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hemp := hp1.1 j₀ hlt
    have hcard := hp0.2.1
    rw [hemp, Finset.card_empty] at hcard; omega
  · have hemp := hp0.1 j₁ hgt
    have hcard := hp1.2.1
    rw [hemp, Finset.card_empty] at hcard; omega

lemma sum_brun_exponents_le (b J : ℕ) :
    ∑ j ∈ Finset.range J, (2 * ((b + j + 1 : ℕ) : ℝ)) / ((2 ^ j : ℕ) : ℝ) ≤ 4 * (b : ℝ) + 8 := by
  have hhalf : ∀ n : ℕ, ∑ j ∈ Finset.range n, (1 : ℝ) / ((2 ^ j : ℕ) : ℝ) = 2 - 2 / ((2 ^ n : ℕ) : ℝ) := by
    intro n; induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, pow_succ, Nat.cast_mul, Nat.cast_ofNat]
      field_simp [(by positivity : ((2 ^ n : ℕ) : ℝ) ≠ 0)]; ring
  have hlin : ∀ n : ℕ, ∑ j ∈ Finset.range n, ((j + 1 : ℕ) : ℝ) / ((2 ^ j : ℕ) : ℝ) =
      4 - ((n + 2 : ℕ) : ℝ) * 2 / ((2 ^ n : ℕ) : ℝ) := by
    intro n; induction n with
    | zero => simp; norm_num
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, pow_succ, Nat.cast_mul, Nat.cast_ofNat]
      push_cast
      field_simp [(by positivity : ((2 ^ n : ℕ) : ℝ) ≠ 0)]; ring
  have hsplit : ∑ j ∈ Finset.range J, (2 * ((b + j + 1 : ℕ) : ℝ)) / ((2 ^ j : ℕ) : ℝ) =
      2 * (b : ℝ) * (∑ j ∈ Finset.range J, (1 : ℝ) / ((2 ^ j : ℕ) : ℝ)) +
      2 * (∑ j ∈ Finset.range J, ((j + 1 : ℕ) : ℝ) / ((2 ^ j : ℕ) : ℝ)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast; ring
  rw [hsplit, hhalf J, hlin J]
  have hnn1 : 0 ≤ 2 / ((2 ^ J : ℕ) : ℝ) := by positivity
  have hnn2 : 0 ≤ ((J + 2 : ℕ) : ℝ) * 2 / ((2 ^ J : ℕ) : ℝ) := by positivity
  nlinarith [Nat.cast_nonneg (α := ℝ) b]

lemma prod_le_of_card_blocks_le {C₀ z b : ℕ} (hC₀ : 2 ≤ C₀) (hz2 : 2 ≤ z)
    {T : Finset ℕ} (hT_sub : T ⊆ brunPrimes z)
    (hT_card : ∀ j : Fin (brunNumBlocks z), (T ∩ brunDyadicBlock C₀ z j.1).card ≤ 2 * (b + j.1 + 1)) :
    ((∏ p ∈ T, p : ℕ) : ℝ) ≤
      ((∏ p ∈ brunBaseBlock C₀ z, p : ℕ) : ℝ) * (z : ℝ) ^ (4 * b + 8) := by
  set J := brunNumBlocks z
  have hz1 : 1 ≤ z := by omega
  have hT_eq : T = (Finset.univ : Finset (Option (Fin J))).biUnion
      (fun x => T ∩ brunPartition C₀ z J x) := by
    rw [← Finset.inter_biUnion, brunPartition_biUnion_eq hC₀ hz2, Finset.inter_eq_left.mpr hT_sub]
  have hdisj : ((Finset.univ : Finset (Option (Fin J))) : Set (Option (Fin J))).PairwiseDisjoint
      (fun x => T ∩ brunPartition C₀ z J x) := fun x hx y hy hxy =>
    Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right
      (brunPartition_pairwiseDisjoint C₀ z J hz1 hx hy hxy)
  have hprod_split : ((∏ p ∈ T, p : ℕ) : ℝ) =
      ((∏ p ∈ T ∩ brunBaseBlock C₀ z, p : ℕ) : ℝ) *
        ∏ j : Fin J, ((∏ p ∈ T ∩ brunDyadicBlock C₀ z j.1, p : ℕ) : ℝ) := by
    conv_lhs => rw [hT_eq]
    rw [Finset.prod_biUnion hdisj, Nat.cast_prod, Fintype.prod_option]
    rfl
  rw [hprod_split]
  have hbase_le : ((∏ p ∈ T ∩ brunBaseBlock C₀ z, p : ℕ) : ℝ) ≤
      ((∏ p ∈ brunBaseBlock C₀ z, p : ℕ) : ℝ) := by
    exact_mod_cast Nat.le_of_dvd (Finset.prod_pos fun p hp => (mem_brunPrimes.mp (Finset.mem_filter.mp hp).1).2.2.pos)
      (Finset.prod_dvd_prod_of_subset _ _ _ Finset.inter_subset_right)
  have hdyad_le : ∀ j : Fin J,
      ((∏ p ∈ T ∩ brunDyadicBlock C₀ z j.1, p : ℕ) : ℝ) ≤
        (z : ℝ) ^ ((2 * ((b + j.1 + 1 : ℕ) : ℝ)) / ((2 ^ j.1 : ℕ) : ℝ)) := by
    intro j
    by_cases hemp : T ∩ brunDyadicBlock C₀ z j.1 = ∅
    · rw [hemp, Finset.prod_empty, Nat.cast_one]
      exact Real.one_le_rpow (by exact_mod_cast hz1) (by positivity)
    · have hcut_ge_C₀ : C₀ < brunCut z j.1 := by
        obtain ⟨p, hp⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
        have hblk := (Finset.mem_filter.mp (Finset.mem_inter.mp hp).2).2
        have h1 : C₀ ≤ p := (le_max_left C₀ _).trans hblk.1
        have h2 : p < max C₀ (brunCut z j.1) := hblk.2
        by_contra hle; push Not at hle
        rw [max_eq_left hle] at h2; omega
      have hpt : ∀ p ∈ T ∩ brunDyadicBlock C₀ z j.1,
          (p : ℝ) ≤ (z : ℝ) ^ ((1 : ℝ) / ((2 ^ j.1 : ℕ) : ℝ)) := by
        intro p hp
        have hblk := (Finset.mem_filter.mp (Finset.mem_inter.mp hp).2).2
        have hp_lt : p < brunCut z j.1 := by rw [max_eq_right hcut_ge_C₀.le] at hblk; exact hblk.2
        exact (by exact_mod_cast hp_lt.le : (p : ℝ) ≤ (brunCut z j.1 : ℝ)).trans (brunCut_le_rpow hz1 j.1)
      rw [Nat.cast_prod]
      calc ∏ p ∈ T ∩ brunDyadicBlock C₀ z j.1, (p : ℝ)
          ≤ ∏ _p ∈ T ∩ brunDyadicBlock C₀ z j.1, (z : ℝ) ^ ((1 : ℝ) / ((2 ^ j.1 : ℕ) : ℝ)) :=
            finset_prod_le_prod _ _ _ (fun _ _ => Nat.cast_nonneg _) hpt
        _ = ((z : ℝ) ^ ((1 : ℝ) / ((2 ^ j.1 : ℕ) : ℝ))) ^ (T ∩ brunDyadicBlock C₀ z j.1).card := by
            rw [Finset.prod_const]
        _ ≤ ((z : ℝ) ^ ((1 : ℝ) / ((2 ^ j.1 : ℕ) : ℝ))) ^ (2 * (b + j.1 + 1)) :=
            pow_le_pow_right₀ (Real.one_le_rpow (by exact_mod_cast hz1) (by positivity)) (hT_card j)
        _ = (z : ℝ) ^ ((2 * ((b + j.1 + 1 : ℕ) : ℝ)) / ((2 ^ j.1 : ℕ) : ℝ)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg z)]; congr 1; push_cast; ring
  have hprod_dyad : ∏ j : Fin J, ((∏ p ∈ T ∩ brunDyadicBlock C₀ z j.1, p : ℕ) : ℝ) ≤
      (z : ℝ) ^ (4 * b + 8) := by
    calc ∏ j : Fin J, ((∏ p ∈ T ∩ brunDyadicBlock C₀ z j.1, p : ℕ) : ℝ)
        ≤ ∏ j : Fin J, (z : ℝ) ^ ((2 * ((b + j.1 + 1 : ℕ) : ℝ)) / ((2 ^ j.1 : ℕ) : ℝ)) :=
          finset_prod_le_prod _ _ _ (fun _ _ => Nat.cast_nonneg _) (fun j _ => hdyad_le j)
      _ = ∏ j ∈ Finset.range J, (z : ℝ) ^ ((2 * ((b + j + 1 : ℕ) : ℝ)) / ((2 ^ j : ℕ) : ℝ)) := by
          rw [Fin.prod_univ_eq_prod_range (fun j => (z : ℝ) ^ ((2 * ((b + j + 1 : ℕ) : ℝ)) / ((2 ^ j : ℕ) : ℝ)))]
      _ = (z : ℝ) ^ (∑ j ∈ Finset.range J, (2 * ((b + j + 1 : ℕ) : ℝ)) / ((2 ^ j : ℕ) : ℝ)) := by
          rw [Real.rpow_sum_of_pos (by exact_mod_cast (show 0 < z by omega))]
      _ ≤ (z : ℝ) ^ ((4 * b + 8 : ℕ) : ℝ) := by
          refine Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hz1) ?_
          have hsb := sum_brun_exponents_le b J
          push_cast at hsb ⊢; exact hsb
      _ = (z : ℝ) ^ (4 * b + 8) := Real.rpow_natCast _ _
  exact mul_le_mul hbase_le hprod_dyad (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem brun_indicator_sandwich {C₀ z b n : ℕ} (hC₀ : 2 ≤ C₀) (hz2 : 2 ≤ z)
    :
    (∑ T ∈ brunUpperSets C₀ z b, if (∏ p ∈ T, p) ∣ n then (-1 : ℝ) ^ T.card else 0) -
      (∑ j₀ : Fin (brunNumBlocks z),
        ∑ T ∈ brunErrSets C₀ z b j₀,
          if (∏ p ∈ T, p) ∣ n then (-1 : ℝ) ^ ((T \ brunDyadicBlock C₀ z j₀.1).card) else 0) ≤
      (if isRough z n then (1 : ℝ) else 0) ∧
    (if isRough z n then (1 : ℝ) else 0) ≤
      ∑ T ∈ brunUpperSets C₀ z b, if (∏ p ∈ T, p) ∣ n then (-1 : ℝ) ^ T.card else 0 := by
  classical
  set J := brunNumBlocks z
  have hz1 : 1 ≤ z := by omega
  let S_base := (brunBaseBlock C₀ z).filter (· ∣ n)
  let S_blk : Fin J → Finset ℕ := fun j => (brunDyadicBlock C₀ z j.1).filter (· ∣ n)
  let I_base : ℝ := if S_base = ∅ then 1 else 0
  let I_blk : Fin J → ℝ := fun j => if S_blk j = ∅ then 1 else 0
  have hind_eq : (if isRough z n then (1 : ℝ) else 0) = I_base * ∏ j : Fin J, I_blk j := by
    have hiff : isRough z n ↔ S_base = ∅ ∧ ∀ j : Fin J, S_blk j = ∅ := by
      constructor
      · intro hr
        refine ⟨Finset.eq_empty_iff_forall_notMem.mpr fun p hp => ?_, fun j =>
          Finset.eq_empty_iff_forall_notMem.mpr fun p hp => ?_⟩
        · rcases Finset.mem_filter.mp hp with ⟨hpb, hpd⟩
          rcases mem_brunPrimes.mp (Finset.mem_filter.mp hpb).1 with ⟨_, hpz, hpp⟩
          have := hr p hpp hpd; omega
        · rcases Finset.mem_filter.mp hp with ⟨hpb, hpd⟩
          rcases mem_brunPrimes.mp (Finset.mem_filter.mp hpb).1 with ⟨_, hpz, hpp⟩
          have := hr p hpp hpd; omega
      · rintro ⟨hb, hbl⟩ p hpp hpd
        by_contra hlt; push Not at hlt
        have hpmem : p ∈ brunPrimes z := mem_brunPrimes.mpr ⟨hpp.two_le, hlt, hpp⟩
        rw [← brunPartition_biUnion_eq hC₀ hz2, Finset.mem_biUnion] at hpmem
        rcases hpmem with ⟨x, _, hpx⟩
        cases x with
        | none =>
          have : p ∈ S_base := Finset.mem_filter.mpr ⟨hpx, hpd⟩
          rw [hb] at this; exact Finset.notMem_empty p this
        | some j =>
          have : p ∈ S_blk j := Finset.mem_filter.mpr ⟨hpx, hpd⟩
          rw [hbl j] at this; exact Finset.notMem_empty p this
    by_cases hr : isRough z n
    · rw [ite_eq_left hr]
      rcases hiff.mp hr with ⟨hb, hbl⟩
      simp [I_base, I_blk, hb, hbl]
    · rw [ite_eq_right hr]
      have hnot : ¬ (S_base = ∅ ∧ ∀ j : Fin J, S_blk j = ∅) := fun h => hr (hiff.mpr h)
      by_cases hb : S_base = ∅
      · have hex : ∃ j : Fin J, S_blk j ≠ ∅ := by
          by_contra hall; push Not at hall; exact hnot ⟨hb, hall⟩
        rcases hex with ⟨j, hj⟩
        have hprod0 : ∏ i : Fin J, I_blk i = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ j) (by simp [I_blk, hj])
        rw [hprod0, mul_zero]
      · simp [I_base, hb]

  have hbase_exp : I_base =
      ∑ S ∈ (brunBaseBlock C₀ z).powerset, ∏ p ∈ S, (if p ∣ n then (-1 : ℝ) else 0) := by
    have h1 : ∀ S ∈ (brunBaseBlock C₀ z).powerset,
        (∏ p ∈ S, (if p ∣ n then (-1 : ℝ) else 0)) = if S ⊆ S_base then (-1 : ℝ) ^ S.card else 0 := by
      intro S hS
      by_cases hsub : S ⊆ S_base
      · rw [ite_eq_left hsub]
        calc ∏ p ∈ S, (if p ∣ n then (-1 : ℝ) else 0)
            = ∏ _p ∈ S, (-1 : ℝ) := Finset.prod_congr rfl fun p hp => by rw [ite_eq_left (Finset.mem_filter.mp (hsub hp)).2]
          _ = (-1 : ℝ) ^ S.card := by rw [Finset.prod_const]
      · rw [ite_eq_right hsub]
        have hex : ∃ p ∈ S, ¬ p ∣ n := by
          by_contra hall; push Not at hall
          exact hsub fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_powerset.mp hS hp, hall p hp⟩
        rcases hex with ⟨p, hpS, hpnd⟩
        exact Finset.prod_eq_zero hpS (ite_eq_right hpnd)
    rw [Finset.sum_congr rfl h1, ← Finset.sum_filter]
    have hfilt : (brunBaseBlock C₀ z).powerset.filter (fun S => S ⊆ S_base) = S_base.powerset := by
      ext S; simp only [Finset.mem_filter, Finset.mem_powerset]
      exact ⟨fun h => h.2, fun h => ⟨h.trans (Finset.filter_subset _ _), h⟩⟩
    rw [hfilt]
    have hprod_base : ∑ S ∈ S_base.powerset, (-1 : ℝ) ^ S.card = ∏ _p ∈ S_base, ((1 : ℝ) + (-1 : ℝ)) := by
      rw [Finset.prod_one_add]
      exact Finset.sum_congr rfl fun S _ => by simp
    rw [hprod_base]
    dsimp [I_base]
    by_cases hS : S_base = ∅
    · simp [hS]
    · rw [ite_eq_right hS]
      obtain ⟨p, hp⟩ := Finset.nonempty_iff_ne_empty.mpr hS
      exact (Finset.prod_eq_zero hp (by norm_num)).symm

  have hU_exp : ∀ j : Fin J,
      brunBlockU (S_blk j) (b + j.1 + 1) =
        ∑ S ∈ (brunDyadicBlock C₀ z j.1).powerset.filter (fun S => S.card ≤ 2 * (b + j.1 + 1)),
          ∏ p ∈ S, (if p ∣ n then (-1 : ℝ) else 0) := fun j => by
    unfold brunBlockU
    have h1 : ∀ S ∈ (brunDyadicBlock C₀ z j.1).powerset.filter (fun S => S.card ≤ 2 * (b + j.1 + 1)),
        (∏ p ∈ S, (if p ∣ n then (-1 : ℝ) else 0)) = if S ⊆ S_blk j then (-1 : ℝ) ^ S.card else 0 := by
      intro S hS
      have hSsub : S ⊆ brunDyadicBlock C₀ z j.1 := Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1
      by_cases hsub : S ⊆ S_blk j
      · rw [ite_eq_left hsub]
        calc ∏ p ∈ S, (if p ∣ n then (-1 : ℝ) else 0)
            = ∏ _p ∈ S, (-1 : ℝ) := Finset.prod_congr rfl fun p hp => by rw [ite_eq_left (Finset.mem_filter.mp (hsub hp)).2]
          _ = (-1 : ℝ) ^ S.card := by rw [Finset.prod_const]
      · rw [ite_eq_right hsub]
        have hex : ∃ p ∈ S, ¬ p ∣ n := by
          by_contra hall; push Not at hall
          exact hsub fun p hp => Finset.mem_filter.mpr ⟨hSsub hp, hall p hp⟩
        rcases hex with ⟨p, hpS, hpnd⟩
        exact Finset.prod_eq_zero hpS (ite_eq_right hpnd)
    rw [Finset.sum_congr rfl h1, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext S; simp only [Finset.mem_filter, Finset.mem_powerset]
    exact ⟨fun ⟨h1, h2⟩ => ⟨⟨h1.trans (Finset.filter_subset _ _), h2⟩, h1⟩, fun ⟨⟨_, h2⟩, h1⟩ => ⟨h1, h2⟩⟩
  have hE_exp : ∀ j : Fin J,
      brunBlockE (S_blk j) (b + j.1 + 1) =
        ∑ S ∈ (brunDyadicBlock C₀ z j.1).powerset.filter (fun S => S.card = 2 * (b + j.1 + 1)),
          ∏ p ∈ S, (if p ∣ n then (1 : ℝ) else 0) := fun j => by
    unfold brunBlockE
    have h1 : ∀ S ∈ (brunDyadicBlock C₀ z j.1).powerset.filter (fun S => S.card = 2 * (b + j.1 + 1)),
        (∏ p ∈ S, (if p ∣ n then (1 : ℝ) else 0)) = if S ⊆ S_blk j then (1 : ℝ) else 0 := by
      intro S hS
      have hSsub : S ⊆ brunDyadicBlock C₀ z j.1 := Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1
      by_cases hsub : S ⊆ S_blk j
      · rw [ite_eq_left hsub]
        calc ∏ p ∈ S, (if p ∣ n then (1 : ℝ) else 0)
            = ∏ _p ∈ S, (1 : ℝ) := Finset.prod_congr rfl fun p hp => by rw [ite_eq_left (Finset.mem_filter.mp (hsub hp)).2]
          _ = 1 := Finset.prod_const_one
      · rw [ite_eq_right hsub]
        have hex : ∃ p ∈ S, ¬ p ∣ n := by
          by_contra hall; push Not at hall
          exact hsub fun p hp => Finset.mem_filter.mpr ⟨hSsub hp, hall p hp⟩
        rcases hex with ⟨p, hpS, hpnd⟩
        exact Finset.prod_eq_zero hpS (ite_eq_right hpnd)
    rw [Finset.sum_congr rfl h1, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext S; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard]
    exact ⟨fun ⟨h1, h2⟩ => ⟨⟨h1.trans (Finset.filter_subset _ _), h2⟩, h1⟩, fun ⟨⟨_, h2⟩, h1⟩ => ⟨h1, h2⟩⟩

  have hUpper_eq : I_base * ∏ j : Fin J, brunBlockU (S_blk j) (b + j.1 + 1) =
      ∑ T ∈ brunUpperSets C₀ z b, if (∏ p ∈ T, p) ∣ n then (-1 : ℝ) ^ T.card else 0 := by
    let predU : Option (Fin J) → Finset ℕ → Prop
      | none, _ => True
      | some j, S => S.card ≤ 2 * (b + j.1 + 1)
    have hprod_opt : I_base * ∏ j : Fin J, brunBlockU (S_blk j) (b + j.1 + 1) =
        ∏ x : Option (Fin J), ∑ S ∈ (brunPartition C₀ z J x).powerset.filter (predU x),
          ∏ p ∈ S, (if p ∣ n then (-1 : ℝ) else 0) := by
      rw [Fintype.prod_option, hbase_exp]
      congr 1
      · refine Finset.sum_congr ?_ fun _ _ => rfl
        ext S; simp [brunPartition, predU]
      · refine Finset.prod_congr rfl fun j _ => (hU_exp j).trans (Finset.sum_congr ?_ fun _ _ => rfl)
        ext S; simp [brunPartition, predU]
    rw [hprod_opt, prod_sum_powerset_disjUnion Finset.univ (brunPartition C₀ z J)
      (brunPartition_pairwiseDisjoint C₀ z J hz1) predU (fun p => if p ∣ n then (-1 : ℝ) else 0),
      brunPartition_biUnion_eq hC₀ hz2]
    refine Finset.sum_congr ?_ fun T hT => ?_
    · ext T
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_univ, true_implies, brunUpperSets]
      refine and_congr_right fun _ => ⟨fun h j => h (some j), fun h x => ?_⟩
      cases x with
      | none => trivial
      | some j => exact h j
    · have hTsub : T ⊆ brunPrimes z := Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1
      have hTprime : ∀ p ∈ T, p.Prime := fun p hp => (mem_brunPrimes.mp (hTsub hp)).2.2
      by_cases hdvd : (∏ p ∈ T, p) ∣ n
      · rw [ite_eq_left hdvd]
        have hall := (prod_primes_dvd_iff hTprime).mp hdvd
        calc ∏ p ∈ T, (if p ∣ n then (-1 : ℝ) else 0) = ∏ _p ∈ T, (-1 : ℝ) :=
              Finset.prod_congr rfl fun p hp => ite_eq_left (hall p hp)
          _ = (-1 : ℝ) ^ T.card := by rw [Finset.prod_const]
      · rw [ite_eq_right hdvd]
        have hex : ∃ p ∈ T, ¬ p ∣ n := by
          by_contra hall; push Not at hall; exact hdvd ((prod_primes_dvd_iff hTprime).mpr hall)
        rcases hex with ⟨p, hpT, hpnd⟩
        exact Finset.prod_eq_zero hpT (ite_eq_right hpnd)

  have hErr_eq : ∀ j₀ : Fin J,
      I_base * (brunBlockE (S_blk j₀) (b + j₀.1 + 1) *
        ∏ i ∈ Finset.univ.filter (fun i : Fin J => j₀ < i), brunBlockU (S_blk i) (b + i.1 + 1)) =
      ∑ T ∈ brunErrSets C₀ z b j₀,
        if (∏ p ∈ T, p) ∣ n then (-1 : ℝ) ^ ((T \ brunDyadicBlock C₀ z j₀.1).card) else 0 := by
    intro j₀
    let predE : Option (Fin J) → Finset ℕ → Prop
      | none, _ => True
      | some i, S => if i < j₀ then S = ∅ else if i = j₀ then S.card = 2 * (b + j₀.1 + 1) else S.card ≤ 2 * (b + i.1 + 1)
    let fE : ℕ → ℝ := fun p =>
      if p ∈ brunDyadicBlock C₀ z j₀.1 then (if p ∣ n then (1 : ℝ) else 0) else (if p ∣ n then (-1 : ℝ) else 0)
    have hprod_opt :
        I_base * (brunBlockE (S_blk j₀) (b + j₀.1 + 1) *
          ∏ i ∈ Finset.univ.filter (fun i : Fin J => j₀ < i), brunBlockU (S_blk i) (b + i.1 + 1)) =
        ∏ x : Option (Fin J), ∑ S ∈ (brunPartition C₀ z J x).powerset.filter (predE x), ∏ p ∈ S, fE p := by
      rw [Fintype.prod_option]
      refine congrArg₂ (· * ·) ?_ ?_
      · rw [hbase_exp]
        refine Finset.sum_congr (by ext S; simp [brunPartition, predE]) fun S hS => Finset.prod_congr rfl fun p hp => ?_
        have hSsub : S ⊆ brunBaseBlock C₀ z := by
          simp only [Finset.mem_filter, Finset.mem_powerset, brunPartition] at hS; exact hS.1
        have hdisj := brunPartition_pairwiseDisjoint C₀ z J hz1 (Finset.mem_univ none) (Finset.mem_univ (some j₀)) (by simp)
        have hnot : p ∉ brunDyadicBlock C₀ z j₀.1 := Finset.disjoint_left.mp hdisj (hSsub hp)
        simp [fE, hnot]
      · have hsplit_fin : (Finset.univ : Finset (Fin J)) =
            insert j₀ ((Finset.univ.filter (fun i : Fin J => i < j₀)) ∪
              (Finset.univ.filter (fun i : Fin J => j₀ < i))) := by
          ext i; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
          rcases lt_trichotomy i j₀ with h | rfl | h
          · right; left; exact h
          · left; rfl
          · right; right; exact h
        have hnotmem : j₀ ∉ (Finset.univ.filter (fun i : Fin J => i < j₀)) ∪
            (Finset.univ.filter (fun i : Fin J => j₀ < i)) := by simp
        have hdisj_lg : Disjoint (Finset.univ.filter (fun i : Fin J => i < j₀))
            (Finset.univ.filter (fun i : Fin J => j₀ < i)) :=
          Finset.disjoint_filter.mpr fun i _ h1 h2 => lt_asymm h1 h2
        conv_rhs =>
          rw [hsplit_fin, Finset.prod_insert hnotmem, Finset.prod_union hdisj_lg]
          rw [Finset.prod_eq_one (fun i hi => by
            have hlt : i < j₀ := (Finset.mem_filter.mp hi).2
            exact (Finset.sum_congr (s₂ := {∅}) (by
              ext S; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton, predE, hlt, ↓reduceIte]
              exact ⟨fun h => h.2, fun h => ⟨h ▸ Finset.empty_subset _, h⟩⟩) fun _ _ => rfl).trans (by simp)), one_mul]
        refine congrArg₂ (· * ·) ?_ ?_
        · rw [hE_exp j₀]
          refine Finset.sum_congr (by ext S; simp [brunPartition, predE]) fun S hS => Finset.prod_congr rfl fun p hp => ?_
          have hmem : p ∈ brunDyadicBlock C₀ z j₀.1 := by
            simp only [Finset.mem_filter, Finset.mem_powerset, brunPartition] at hS; exact hS.1 hp
          simp [fE, hmem]
        · refine Finset.prod_congr rfl fun i hi => ?_
          have hgt : j₀ < i := (Finset.mem_filter.mp hi).2
          have hnot1 : ¬ i < j₀ := not_lt.mpr hgt.le
          have hnot2 : i ≠ j₀ := ne_of_gt hgt
          rw [hU_exp i]
          refine Finset.sum_congr (by ext S; simp [brunPartition, predE, hnot1, hnot2]) fun S hS => Finset.prod_congr rfl fun p hp => ?_
          have hSsub : S ⊆ brunDyadicBlock C₀ z i.1 := by
            simp only [Finset.mem_filter, Finset.mem_powerset, brunPartition] at hS; exact hS.1
          have hdisj := brunPartition_pairwiseDisjoint C₀ z J hz1 (Finset.mem_univ (some i)) (Finset.mem_univ (some j₀))
            (fun h => hnot2 (Option.some.inj h))
          have hnot : p ∉ brunDyadicBlock C₀ z j₀.1 := Finset.disjoint_left.mp hdisj (hSsub hp)
          simp [fE, hnot]
    rw [hprod_opt, prod_sum_powerset_disjUnion Finset.univ (brunPartition C₀ z J)
      (brunPartition_pairwiseDisjoint C₀ z J hz1) predE fE, brunPartition_biUnion_eq hC₀ hz2]
    refine Finset.sum_congr ?_ fun T hT => ?_
    · ext T
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_univ, true_implies, brunErrSets]
      refine and_congr_right fun _ => ⟨fun h => ⟨fun i hi => by
        have := h (some i); simpa [predE, brunPartition, hi] using this, by
        have := h (some j₀); simpa [predE, brunPartition] using this, fun i hi => by
        have := h (some i); simpa [predE, brunPartition, not_lt.mpr hi.le, ne_of_gt hi] using this⟩, fun ⟨h1, h2, h3⟩ x => ?_⟩
      cases x with
      | none => trivial
      | some i =>
        dsimp only [predE, brunPartition]
        split_ifs with hlt heq
        · exact h1 i hlt
        · subst heq; exact h2
        · exact h3 i (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq))
    · have hTsub : T ⊆ brunPrimes z := Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1
      have hTprime : ∀ p ∈ T, p.Prime := fun p hp => (mem_brunPrimes.mp (hTsub hp)).2.2
      by_cases hdvd : (∏ p ∈ T, p) ∣ n
      · rw [ite_eq_left hdvd]
        have hall := (prod_primes_dvd_iff hTprime).mp hdvd
        have hpart : T = (T ∩ brunDyadicBlock C₀ z j₀.1) ∪ (T \ brunDyadicBlock C₀ z j₀.1) := by
          ext p; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
        have hdj : Disjoint (T ∩ brunDyadicBlock C₀ z j₀.1) (T \ brunDyadicBlock C₀ z j₀.1) :=
          Finset.disjoint_left.mpr fun p hp1 hp2 => (Finset.mem_sdiff.mp hp2).2 (Finset.mem_inter.mp hp1).2
        conv_lhs => rw [hpart, Finset.prod_union hdj]
        have hp1 : ∏ p ∈ T ∩ brunDyadicBlock C₀ z j₀.1, fE p = 1 :=
          Finset.prod_eq_one fun p hp => by
            simp [fE, (Finset.mem_inter.mp hp).2, hall p (Finset.mem_inter.mp hp).1]
        have hp2 : ∏ p ∈ T \ brunDyadicBlock C₀ z j₀.1, fE p = (-1 : ℝ) ^ (T \ brunDyadicBlock C₀ z j₀.1).card := by
          calc ∏ p ∈ T \ brunDyadicBlock C₀ z j₀.1, fE p
              = ∏ _p ∈ T \ brunDyadicBlock C₀ z j₀.1, (-1 : ℝ) :=
                Finset.prod_congr rfl fun p hp => by
                  simp [fE, (Finset.mem_sdiff.mp hp).2, hall p (Finset.mem_sdiff.mp hp).1]
            _ = (-1 : ℝ) ^ (T \ brunDyadicBlock C₀ z j₀.1).card := by rw [Finset.prod_const]
        rw [hp1, one_mul, hp2]
      · rw [ite_eq_right hdvd]
        have hex : ∃ p ∈ T, ¬ p ∣ n := by
          by_contra hall; push Not at hall; exact hdvd ((prod_primes_dvd_iff hTprime).mpr hall)
        rcases hex with ⟨p, hpT, hpnd⟩
        exact Finset.prod_eq_zero hpT (by simp [fE, hpnd])

  rw [hind_eq, ← hUpper_eq]
  have hIbase_nn : 0 ≤ I_base := by dsimp [I_base]; split_ifs <;> norm_num
  have hIblk_nn : ∀ j : Fin J, 0 ≤ I_blk j := fun j => by dsimp [I_blk]; split_ifs <;> norm_num
  have hIblk_le1 : ∀ j : Fin J, I_blk j ≤ 1 := fun j => by dsimp [I_blk]; split_ifs <;> norm_num
  have hIblk_le_U : ∀ j : Fin J, I_blk j ≤ brunBlockU (S_blk j) (b + j.1 + 1) :=
    fun j => brunBlockU_ge_ind (S_blk j) (b + j.1 + 1)
  constructor
  · have hsub := prod_sub_prod_le_sum_tail I_blk (fun j => brunBlockU (S_blk j) (b + j.1 + 1))
      hIblk_nn hIblk_le1 hIblk_le_U
    have hsub2 : ∑ j : Fin J, (brunBlockU (S_blk j) (b + j.1 + 1) - I_blk j) *
          ∏ i ∈ Finset.univ.filter (fun i : Fin J => j < i), brunBlockU (S_blk i) (b + i.1 + 1) ≤
        ∑ j : Fin J, brunBlockE (S_blk j) (b + j.1 + 1) *
          ∏ i ∈ Finset.univ.filter (fun i : Fin J => j < i), brunBlockU (S_blk i) (b + i.1 + 1) :=
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right
        (brunBlockU_sub_ind_le (S_blk j) (b + j.1 + 1))
        (Finset.prod_nonneg fun i _ => brunBlockU_nonneg (S_blk i) (b + i.1 + 1))
    have hmul := mul_le_mul_of_nonneg_left (hsub.trans hsub2) hIbase_nn
    rw [mul_sub, Finset.mul_sum] at hmul
    have hsum_eq : ∑ j₀ : Fin J, I_base * (brunBlockE (S_blk j₀) (b + j₀.1 + 1) *
          ∏ i ∈ Finset.univ.filter (fun i : Fin J => j₀ < i), brunBlockU (S_blk i) (b + i.1 + 1)) =
        ∑ j₀ : Fin J, ∑ T ∈ brunErrSets C₀ z b j₀,
          if (∏ p ∈ T, p) ∣ n then (-1 : ℝ) ^ ((T \ brunDyadicBlock C₀ z j₀.1).card) else 0 :=
      Finset.sum_congr rfl fun j₀ _ => hErr_eq j₀
    rw [hsum_eq] at hmul
    linarith
  · exact mul_le_mul_of_nonneg_left (finset_prod_le_prod Finset.univ I_blk
      (fun j => brunBlockU (S_blk j) (b + j.1 + 1)) (fun j _ => hIblk_nn j) (fun j _ => hIblk_le_U j)) hIbase_nn

end SubsetPartitionAndExpansion

end
end LargeBaseDigits
