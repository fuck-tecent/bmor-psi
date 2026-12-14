import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai39
import Conjectures.Goldbach.GranvilleUniformHighTwistSmoothPairPrefixDecay.RetainedDefs
import Conjectures.Goldbach.GranvilleUniformHighTwistSmoothPairPrefixDecay.FullBin

/-!
Adapted from OpenAI math Family 007 (openai/math commit 231fff3d,
Apache License 2.0) via DyadicChowlaOai007H1BaseBridge.Oai39.
This version treats a pair of moving functions with a local dilation
identity, without a congruence gate.
-/

namespace DyadicChowlaOai007.TwoPointCorrelations.SmoothBridge

open Finset
open scoped Classical

noncomputable def tuplePartialProfile (f g : ℕ → ℂ) {J : ℕ} (P : Fin J → Finset ℕ)
    (I : Finset (Fin J)) (q : ℕ) (eligible : ℕ → ℕ → Prop)
    (h n : ℕ) : ℂ :=
  ∑ x : (j : Fin J) → P j,
    if eligible (∏ j, (x j).val) q then
      ((∏ i : I, (x i).val : ℕ) : ℂ)⁻¹ *
        (natDivisibilityIndicator (q * ∏ j : {j // j ∉ I}, (x j).val) n *
          (f n * g (n + h * (q * ∏ j, (x j).val))))
    else 0

lemma tuplePartialProfile_reindex (f g : ℕ → ℂ) {J : ℕ} (P : Fin J → Finset ℕ)
    (hprime : ∀ j, ∀ p ∈ P j, p.Prime)
    (hdisjoint : ∀ j k, k ≠ j → Disjoint (P j) (P k))
    (I : Finset (Fin J)) (q : ℕ) (eligible : ℕ → ℕ → Prop)
    (h n : ℕ) :
    tuplePartialProfile f g P I q eligible h n =
      ∑ y : (j : {j // j ∉ I}) → P j,
        partialPairProfile f g (q * ∏ j, (y j).val)
          ((primeTupleSlice P I).filter (fun z => eligible ((∏ j, (y j).val) * z) q)) h n := by
  let F : ℕ → ℕ → ℂ := fun t z =>
    if eligible (t * z) q then (z : ℂ)⁻¹ *
      (natDivisibilityIndicator (q * t) n *
        (f n * g (n + h * (q * t * z)))) else 0
  have hs := primeTupleSlice_split_sum P I hprime hdisjoint F
  have hleft : tuplePartialProfile f g P I q eligible h n =
      ∑ x : (j : Fin J) → P j,
        F (∏ j : {j // j ∉ I}, (x j).val) (∏ i : I, (x i).val) := by
    apply sum_congr rfl
    intro x _
    have he : (∏ j : {j // j ∉ I}, (x j).val) * (∏ i : I, (x i).val) =
        ∏ j, (x j).val := by
      have hI := prod_coe_sort I (fun j : Fin J => (x j).val)
      have hIc := (prod_subtype (p := fun j : Fin J => j ∉ I) (F := inferInstance) (univ \ I) (by simp) (fun j : Fin J => (x j).val)).symm
      rw [hI, hIc, ← prod_union sdiff_disjoint, sdiff_union_of_subset (subset_univ I)]
    dsimp only [F]
    simp only [mul_assoc, he]
  rw [hleft, hs]
  apply sum_congr rfl
  intro y _
  rw [partialPairProfile, mul_sum, sum_filter]
  apply sum_congr rfl
  intro z _
  dsimp only [F]
  split_ifs
  · simp only [mul_assoc]
    ring
  · simp

lemma tuplePartialProfile_prefix (f g : ℕ → ℂ) {J : ℕ} (P : Fin J → Finset ℕ)
    (hprime : ∀ j, ∀ p ∈ P j, p.Prime)
    (hdisjoint : ∀ j k, k ≠ j → Disjoint (P j) (P k))
    (I : Finset (Fin J)) (q : ℕ) (hq : 0 < q) (eligible : ℕ → ℕ → Prop)
    (h X : ℕ)
    (hdil : ∀ y : (j : {j // j ∉ I}) → P j,
      ((primeTupleSlice P I).filter (fun z => eligible ((∏ j, (y j).val) * z) q)).Nonempty →
      ∀ m n : ℕ, 0 < m → 0 < n →
        f ((q * ∏ j, (y j).val) * m) * g ((q * ∏ j, (y j).val) * n) = f m * g n) :
    positivePrefix (tuplePartialProfile f g P I q eligible h) X =
      ∑ y : (j : {j // j ∉ I}) → P j,
        positivePrefix (roughShiftProfile f g
          ((primeTupleSlice P I).filter (fun z => eligible ((∏ j, (y j).val) * z) q)) h)
          (X / (q * ∏ j, (y j).val)) := by
  simp only [positivePrefix, tuplePartialProfile_reindex f g P hprime hdisjoint]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  by_cases hy : ((primeTupleSlice P I).filter
      (fun z => eligible ((∏ j, (y j).val) * z) q)).Nonempty
  · exact partialPairProfile_prefix f g _ _ h X
      (Nat.mul_pos hq (prod_pos fun j _ => (hprime j _ (y j).property).pos)) (hdil y hy)
  · simp only [Finset.not_nonempty_iff_eq_empty.mp hy, partialPairProfile,
      roughShiftProfile, sum_empty, mul_zero, sum_const_zero]

lemma tuplePartialProfile_empty (f g : ℕ → ℂ) {J : ℕ} (P : Fin J → Finset ℕ)
    (q : ℕ) (eligible : ℕ → ℕ → Prop) (h n : ℕ) :
    tuplePartialProfile f g P ∅ q eligible h n =
      ∑ x : (j : Fin J) → P j,
        if eligible (∏ j, (x j).val) q then
          natDivisibilityIndicator (q * ∏ j, (x j).val) n *
            (f n * g (n + h * (q * ∏ j, (x j).val)))
        else 0 := by
  unfold tuplePartialProfile
  apply sum_congr rfl
  intro x _
  have he : (∏ j : {j // j ∉ (∅ : Finset (Fin J))}, (x j).val) =
      ∏ j, (x j).val := (prod_subtype univ (by simp) (fun j => (x j).val)).symm
  simp only [Fintype.prod_empty, Nat.cast_one, inv_one, one_mul, he]

noncomputable def tupleCenteredProfile (f g : ℕ → ℂ) {J : ℕ} (P : Fin J → Finset ℕ)
    (q : ℕ) (eligible : ℕ → ℕ → Prop) (h n : ℕ) : ℂ :=
  ∑ x : (j : Fin J) → P j,
    if eligible (∏ j, (x j).val) q then
      natDivisibilityIndicator q n *
        (centeredTuple (∏ j, (x j).val).primeFactors (n : ℤ) : ℂ) *
        (f n * g (n + h * (q * ∏ j, (x j).val)))
    else 0

lemma tupleCenteredProfile_expansion (f g : ℕ → ℂ) {J : ℕ} (P : Fin J → Finset ℕ)
    (hprime : ∀ j, ∀ p ∈ P j, p.Prime)
    (hdisjoint : ∀ j k, k ≠ j → Disjoint (P j) (P k))
    (q : ℕ) (hcop : ∀ j, ∀ p ∈ P j, q.Coprime p)
    (eligible : ℕ → ℕ → Prop) (h n : ℕ) :
    tupleCenteredProfile f g P q eligible h n =
      ∑ I ∈ (univ : Finset (Fin J)).powerset,
        (-1 : ℂ) ^ I.card * tuplePartialProfile f g P I q eligible h n := by
  simp only [tupleCenteredProfile, tuplePartialProfile, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  by_cases he : eligible (∏ j, (x j).val) q
  · simp only [he, ite_true]
    rw [centeredTuple_nat_eq P hprime hdisjoint]
    have hx := tuple_center_padding_expansion (fun j => (x j).val)
      (fun j => hprime j _ (x j).property) (selectedPrimeValues_injective x hdisjoint)
      q n (fun j => hcop j _ (x j).property)
      (f n * g (n + h * (q * ∏ j, (x j).val)))
    apply hx.trans
    apply sum_congr rfl
    intro I _
    ring
  · simp only [he, ite_false, mul_zero, sum_const_zero]

lemma tupleCenteredProfile_nonraw (f g : ℕ → ℂ) {J : ℕ} (P : Fin J → Finset ℕ)
    (hprime : ∀ j, ∀ p ∈ P j, p.Prime)
    (hdisjoint : ∀ j k, k ≠ j → Disjoint (P j) (P k))
    (q : ℕ) (hcop : ∀ j, ∀ p ∈ P j, q.Coprime p)
    (eligible : ℕ → ℕ → Prop) (h n : ℕ) :
    tupleCenteredProfile f g P q eligible h n - tuplePartialProfile f g P ∅ q eligible h n =
      ∑ I ∈ (univ : Finset (Fin J)).powerset.filter Finset.Nonempty,
        (-1 : ℂ) ^ I.card * tuplePartialProfile f g P I q eligible h n := by
  rw [tupleCenteredProfile_expansion f g P hprime hdisjoint q hcop eligible h n]
  let F : Finset (Fin J) → ℂ := fun I =>
    (-1 : ℂ) ^ I.card * tuplePartialProfile f g P I q eligible h n
  have he : (univ : Finset (Fin J)).powerset.filter Finset.Nonempty =
      (univ : Finset (Fin J)).powerset.erase ∅ := by
    ext I
    simp only [mem_filter, mem_erase, nonempty_iff_ne_empty]
    exact and_comm
  rw [he]
  change (∑ I ∈ (univ : Finset (Fin J)).powerset, F I) - _ =
    ∑ I ∈ (univ : Finset (Fin J)).powerset.erase ∅, F I
  rw [← sum_erase_add _ F (empty_mem_powerset _)]
  simp only [F, card_empty, pow_zero, one_mul, add_sub_cancel_right]

lemma tupleCenteredProfile_nonraw_prefix (f g : ℕ → ℂ) {J : ℕ} (P : Fin J → Finset ℕ)
    (hprime : ∀ j, ∀ p ∈ P j, p.Prime)
    (hdisjoint : ∀ j k, k ≠ j → Disjoint (P j) (P k))
    (q : ℕ) (hcop : ∀ j, ∀ p ∈ P j, q.Coprime p)
    (eligible : ℕ → ℕ → Prop) (h X : ℕ) :
    (positivePrefix (tupleCenteredProfile f g P q eligible h) X -
      positivePrefix (tuplePartialProfile f g P ∅ q eligible h) X) / (X : ℂ) =
      ∑ I ∈ (univ : Finset (Fin J)).powerset.filter Finset.Nonempty,
        (-1 : ℂ) ^ I.card *
          (positivePrefix (tuplePartialProfile f g P I q eligible h) X / (X : ℂ)) := by
  have hp : positivePrefix (fun n => tupleCenteredProfile f g P q eligible h n -
      tuplePartialProfile f g P ∅ q eligible h n) X =
      positivePrefix (tupleCenteredProfile f g P q eligible h) X -
        positivePrefix (tuplePartialProfile f g P ∅ q eligible h) X := by
    simp only [positivePrefix, sum_sub_distrib]
  rw [← hp]
  simp_rw [tupleCenteredProfile_nonraw f g P hprime hdisjoint q hcop eligible h]
  rw [positivePrefix_sum_finite, sum_div]
  apply sum_congr rfl
  intro I _
  rw [positivePrefix_const_mul]
  ring

lemma partial_centering_sum_bound (f g : ℕ → ℂ) {J : ℕ} (P : Fin J → Finset ℕ)
    (hprime : ∀ j, ∀ p ∈ P j, p.Prime)
    (hdisjoint : ∀ j k, k ≠ j → Disjoint (P j) (P k))
    (hmass : ∀ j, 1 ≤ primeHarmonicMass (P j))
    (Q : Finset ℕ) (weight : ℕ → ℝ) (hweight : ∀ q ∈ Q, 0 ≤ weight q)
    (hcop : ∀ q ∈ Q, ∀ j, ∀ p ∈ P j, q.Coprime p)
    (eligible : ℕ → ℕ → Prop) (h X : ℕ)
    (E : ℝ) (hE : 0 ≤ E)
    (hbound : ∀ q ∈ Q, ∀ I ∈ (univ : Finset (Fin J)).powerset.filter Finset.Nonempty,
      ‖positivePrefix (tuplePartialProfile f g P I q eligible h) X / (X : ℂ)‖ ≤
        E * ((1 / (q : ℝ)) * ∏ j : {j // j ∉ I}, primeHarmonicMass (P j))) :
    ‖∑ q ∈ Q, (weight q : ℂ) *
      ((positivePrefix (tupleCenteredProfile f g P q eligible h) X -
        positivePrefix (tuplePartialProfile f g P ∅ q eligible h) X) / (X : ℂ))‖ ≤
      E * (2 : ℝ) ^ J * (∑ q ∈ Q, weight q / (q : ℝ)) *
        ∏ j, primeHarmonicMass (P j) := by
  let V := ∏ j, primeHarmonicMass (P j)
  have hV : 0 ≤ V := prod_nonneg fun j _ => zero_le_one.trans (hmass j)
  have hc : (((univ : Finset (Fin J)).powerset.filter Finset.Nonempty).card : ℝ) ≤
      (2 : ℝ) ^ J := by
    have hn := card_le_card (filter_subset (s := (univ : Finset (Fin J)).powerset)
      (p := Finset.Nonempty))
    simpa only [card_powerset, card_univ, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat] using
      (show (((univ : Finset (Fin J)).powerset.filter Finset.Nonempty).card : ℝ) ≤
        ((univ : Finset (Fin J)).powerset.card : ℝ) by exact_mod_cast hn)
  calc
    _ ≤ ∑ q ∈ Q, ‖(weight q : ℂ) *
        ((positivePrefix (tupleCenteredProfile f g P q eligible h) X -
          positivePrefix (tuplePartialProfile f g P ∅ q eligible h) X) / (X : ℂ))‖ :=
      norm_sum_le _ _
    _ ≤ ∑ q ∈ Q, weight q * ((2 : ℝ) ^ J * (E * (1 / (q : ℝ)) * V)) := by
      apply sum_le_sum
      intro q hq
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hweight q hq),
        tupleCenteredProfile_nonraw_prefix f g P hprime hdisjoint q (hcop q hq)]
      apply mul_le_mul_of_nonneg_left _ (hweight q hq)
      calc
        _ ≤ ∑ I ∈ (univ : Finset (Fin J)).powerset.filter Finset.Nonempty,
            ‖(-1 : ℂ) ^ I.card *
              (positivePrefix (tuplePartialProfile f g P I q eligible h) X / (X : ℂ))‖ :=
          norm_sum_le _ _
        _ ≤ ∑ _I ∈ (univ : Finset (Fin J)).powerset.filter Finset.Nonempty,
            E * (1 / (q : ℝ)) * V := by
          apply sum_le_sum
          intro I hI
          simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
          apply (hbound q hq I hI).trans
          have hv := complement_product_le (fun j => primeHarmonicMass (P j)) hmass I
          dsimp only [V]
          calc
            _ = (E * (1 / (q : ℝ))) * ∏ j : {j // j ∉ I}, primeHarmonicMass (P j) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_left hv (by positivity)
        _ ≤ (2 : ℝ) ^ J * (E * (1 / (q : ℝ)) * V) := by
          simp only [sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right hc (by positivity)
    _ = _ := by
      rw [mul_sum, sum_mul]
      apply sum_congr rfl
      intro q _
      dsimp only [V]
      ring

noncomputable def tupleNonrawBin (f g : ℕ → ℂ) {J : ℕ} (P : Fin J → Finset ℕ)
    (R : Finset ℕ) (weight : ℕ → ℝ) (eligible : ℕ → ℕ → Prop)
    (h : ℕ) (T : ℝ) : ℂ :=
  ∑ q ∈ R, (weight q : ℂ) *
    ((positivePrefix (tupleCenteredProfile f g P q eligible h) ⌊T⌋₊ -
      positivePrefix (tuplePartialProfile f g P ∅ q eligible h) ⌊T⌋₊) / (T : ℂ))

lemma tupleNonrawBin_real_denominator (f g : ℕ → ℂ) {J : ℕ} (P : Fin J → Finset ℕ)
    (R : Finset ℕ) (weight : ℕ → ℝ) (eligible : ℕ → ℕ → Prop)
    (h : ℕ) (T : ℝ) (hT : 1 ≤ T) :
    ‖tupleNonrawBin f g P R weight eligible h T‖ ≤
      ‖∑ q ∈ R, (weight q : ℂ) *
        ((positivePrefix (tupleCenteredProfile f g P q eligible h) ⌊T⌋₊ -
          positivePrefix (tuplePartialProfile f g P ∅ q eligible h) ⌊T⌋₊) / (⌊T⌋₊ : ℂ))‖ := by
  let F : ℕ → ℂ := fun q => (weight q : ℂ) *
    (positivePrefix (tupleCenteredProfile f g P q eligible h) ⌊T⌋₊ -
      positivePrefix (tuplePartialProfile f g P ∅ q eligible h) ⌊T⌋₊)
  have hN : (0 : ℝ) < ⌊T⌋₊ := by exact_mod_cast Nat.floor_pos.mpr hT
  have he (c : ℂ) : (∑ q ∈ R, (weight q : ℂ) *
      ((positivePrefix (tupleCenteredProfile f g P q eligible h) ⌊T⌋₊ -
        positivePrefix (tuplePartialProfile f g P ∅ q eligible h) ⌊T⌋₊) / c)) =
        (∑ q ∈ R, F q) / c := by simp only [F, mul_div_assoc, sum_div]
  rw [tupleNonrawBin, he, he, norm_div, norm_div, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ T), Complex.norm_natCast]
  exact div_le_div_of_nonneg_left (norm_nonneg _) hN (Nat.floor_le (by linarith))

lemma uncutNumericalEdge_pair (f g : ℕ → ℂ) (R : Finset ℕ) (eligible : ℕ → ℕ → Prop)
    (h d q n : ℕ) (hqR : q ∈ R) :
    uncutNumericalEdge f g R eligible h d q n ((n : ℤ) + (h * q * d : ℕ)) =
      if eligible d q then
        (actualPaddingCoefficient q : ℂ) * natDivisibilityIndicator q n *
          (centeredTuple d.primeFactors (n : ℤ) : ℂ) * (f n * g (n + h * (q * d)))
      else 0 := by
  have hm : (n : ℤ) + (h * q * d : ℕ) = ((n + h * (q * d) : ℕ) : ℤ) := by
    push_cast
    ring
  simp only [uncutNumericalEdge, hqR, and_true, true_and, hm, Int.toNat_natCast,
    Int.natCast_dvd_natCast, Complex.ofReal_mul]
  unfold natDivisibilityIndicator
  split_ifs <;> simp_all
  ring

lemma uncutPrimePrefix_centered (f g : ℕ → ℂ) {J : ℕ} (P : Fin J → Finset ℕ)
    (hprime : ∀ j, ∀ p ∈ P j, p.Prime)
    (hdisjoint : ∀ j k, k ≠ j → Disjoint (P j) (P k))
    (R : Finset ℕ) (eligible : ℕ → ℕ → Prop)
    (h N : ℕ) :
    uncutPrimePrefix f g P R eligible h N =
      positivePrefix (fun n => ∑ q ∈ R, (actualPaddingCoefficient q : ℂ) *
        tupleCenteredProfile f g P q eligible h n) N / (N : ℂ) := by
  unfold uncutPrimePrefix
  congr 2
  funext n
  rw [primeTupleDivisors, sum_image]
  · rw [sum_comm]
    apply sum_congr rfl
    intro q hq
    simp only [tupleCenteredProfile, mul_sum]
    apply sum_congr rfl
    intro x _
    rw [uncutNumericalEdge_pair f g R eligible h _ q n hq]
    by_cases he : eligible (∏ j, (x j).val) q
    · simp only [he, ite_true]
      ring
    · simp only [he, ite_false, mul_zero]
  · intro x _ y _ hxy
    exact primeTuple_injective hprime hdisjoint hxy

lemma fullNumericalBin_tuple (f g : ℕ → ℂ) {J : ℕ} (P : Fin J → Finset ℕ)
    (hprime : ∀ j, ∀ p ∈ P j, p.Prime)
    (hdisjoint : ∀ j k, k ≠ j → Disjoint (P j) (P k))
    (R : Finset ℕ) (L η : ℝ) (j : ℤ)
    (h : ℕ) (T : ℝ) :
    fullNumericalBin (primeTupleDivisors P) R L η j f g h T =
      ∑ q ∈ R, (actualPaddingCoefficient q : ℂ) *
        (positivePrefix (tuplePartialProfile f g P ∅ q (numericalBinEligible L η j) h) ⌊T⌋₊ /
          (T : ℂ)) := by
  simp only [fullNumericalBin, numericalBinPairs, sum_filter, sum_product]
  rw [sum_comm]
  apply sum_congr rfl
  intro q _
  rw [primeTupleDivisors, sum_image]
  · have hprofile : tuplePartialProfile f g P ∅ q (numericalBinEligible L η j) h =
        fun n => ∑ x : (i : Fin J) → P i,
          if numericalBinEligible L η j (∏ i, (x i).val) q then
            fullPairProfile f g (q * ∏ i, (x i).val) h n else 0 := by
      funext n
      exact tuplePartialProfile_empty f g P q (numericalBinEligible L η j) h n
    rw [hprofile, positivePrefix_sum_finite, sum_div, mul_sum]
    simp_rw [positivePrefix_ite_const]
    apply sum_congr rfl
    intro x _
    split_ifs <;> simp_all only [zero_div, mul_zero]
  · intro x _ y _ hxy
    exact primeTuple_injective hprime hdisjoint hxy

lemma weighted_uncut_sub_full_bin {J : ℕ} (P : Fin J → Finset ℕ)
    (hprime : ∀ j, ∀ p ∈ P j, p.Prime)
    (hdisjoint : ∀ j k, k ≠ j → Disjoint (P j) (P k))
    (R : Finset ℕ) (_hR : ∀ q ∈ R, 0 < q) (L η : ℝ) (j : ℤ)
    (h : ℕ) (f g : ℕ → ℂ) (_hh : 0 < h) (T : ℝ) :
    ((⌊T⌋₊ : ℂ) / (T : ℂ)) *
        uncutPrimePrefix f g P R (numericalBinEligible L η j) h ⌊T⌋₊ -
      fullNumericalBin (primeTupleDivisors P) R L η j f g h T =
        tupleNonrawBin f g P R actualPaddingCoefficient (numericalBinEligible L η j)
          h T := by
  rw [uncutPrimePrefix_centered f g P hprime hdisjoint R _ h _,
    prefix_scalar_real_denominator, fullNumericalBin_tuple f g P hprime hdisjoint]
  rw [positivePrefix_sum_finite, sum_div]
  simp only [positivePrefix_const_mul, tupleNonrawBin, mul_div_assoc]
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro q _
  ring

end DyadicChowlaOai007.TwoPointCorrelations.SmoothBridge
