import Conjectures.Goldbach.GranvilleUniformHighTwistSmoothPairPrefixDecay.RetainedDefs

/-!
The finite two-endpoint comparison is adapted from OpenAI math Family 007
(commit 231fff3d, Apache License 2.0) via DyadicChowlaOai007H1BaseBridge.Oai37.
On positive endpoints we recover arbitrary bounded vertex weights by multiplying
each Liouville edge by a contraction. Both edges use the very same contraction.
-/

namespace DyadicChowlaOai007.TwoPointCorrelations.SmoothBridge
open Finset
open scoped Classical

variable (f g : ℕ → ℂ)

lemma retainedPrimeEdge_eq_numerical {J : ℕ} (P : Fin J → Finset ℕ)
    (Q Qp : Finset ℕ) (u : ℕ → ℝ) (eligible : ℕ → ℕ → Prop)
    (L K W : ℝ) (extra : ℕ → ℤ → Prop) (h : ℕ)
    (keep : ℤ → Prop)
    (e : ((j : Fin J) → P j) × Q) (n m : ℤ) :
    retainedPrimeEdge f g P Q Qp u eligible L K W extra h keep e n m =
      retainedNumericalEdge f g P Q Qp u eligible L K W extra h keep
        (∏ j, (e.1 j).val) e.2.val n m := rfl

lemma retained_tuple_sum_eq_numerical {J : ℕ} (P : Fin J → Finset ℕ)
    (hprime : ∀ j, ∀ p ∈ P j, p.Prime)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l))
    (Q Qp : Finset ℕ) (u : ℕ → ℝ) (eligible : ℕ → ℕ → Prop)
    (L K W : ℝ) (extra : ℕ → ℤ → Prop) (h : ℕ)
    (keep : ℤ → Prop) (n : ℤ) :
    (∑ e : ((j : Fin J) → P j) × Q,
      retainedPrimeEdge f g P Q Qp u eligible L K W extra h keep e n
        (n + (h * e.2.val * ∏ j, (e.1 j).val : ℕ))) =
      ∑ d ∈ primeTupleDivisors P, ∑ q ∈ Q,
        retainedNumericalEdge f g P Q Qp u eligible L K W extra h keep d q n
          (n + (h * q * d : ℕ)) := by
  rw [Fintype.sum_prod_type, primeTupleDivisors, sum_image]
  · apply sum_congr rfl
    intro d _
    simp only [retainedPrimeEdge_eq_numerical]
    exact sum_coe_sort Q (fun q => retainedNumericalEdge f g P Q Qp u eligible
      L K W extra h keep (∏ j, (d j).val) q n
      (n + (h * q * ∏ j, (d j).val : ℕ)))
  · intro d _ e _ hde
    exact primeTuple_injective hprime hdisjoint hde

theorem retainedPrimePrefix_eq_numerical {J : ℕ} (P : Fin J → Finset ℕ)
    (hprime : ∀ j, ∀ p ∈ P j, p.Prime)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l))
    (Q Qp : Finset ℕ) (u : ℕ → ℝ) (eligible : ℕ → ℕ → Prop)
    (L K W : ℝ) (extra : ℕ → ℤ → Prop) (h : ℕ)
    (keep : ℤ → Prop) (N : ℕ) :
    retainedPrimePrefix f g P Q Qp u eligible L K W extra h keep N =
      positivePrefix (fun n => ∑ d ∈ primeTupleDivisors P, ∑ q ∈ Q,
        retainedNumericalEdge f g P Q Qp u eligible L K W extra h keep d q n
          ((n : ℤ) + (h * q * d : ℕ))) N / (N : ℂ) := by
  unfold retainedPrimePrefix
  simp_rw [retained_tuple_sum_eq_numerical f g P hprime hdisjoint]

private lemma positive_difference_le (F G : ℕ → ℂ) (cost : ℕ → ℝ) (N : ℕ)
    (hb : ∀ n, 0 < n → ‖F n - G n‖ ≤ cost n) :
    ‖positivePrefix F N / (N : ℂ) - positivePrefix G N / (N : ℂ)‖ ≤
      uniformAverage (fun x : Fin N => cost (x.val + 1)) := by
  rw [← sub_div]
  have he : positivePrefix F N - positivePrefix G N = positivePrefix (fun n => F n - G n) N := by
    simp only [positivePrefix, sum_sub_distrib]
  rw [he, norm_div, Complex.norm_natCast]
  unfold positivePrefix uniformAverage
  rw [Fintype.card_fin, Fin.sum_univ_eq_sum_range (fun x => cost (x + 1)) N]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact (norm_sum_le _ _).trans (sum_le_sum (fun n _ => hb (n + 1) (Nat.succ_pos _)))

private lemma weighted_edge_le
    (hf : ∀ n, ‖f n‖ ≤ 1) (hg : ∀ n, ‖g n‖ ≤ 1)
    {J : ℕ} (P : Fin J → Finset ℕ)
    (R Q : Finset ℕ) (η : ℝ) (c : ℕ → ℝ) (L K W : ℝ)
    (eligible : ℤ → ℕ → ℕ → Prop) (active : ℕ → ℕ → Prop)
    (h : ℕ) (bad : ℤ → ℤ → Prop) (j : ℤ) (d q : ℕ) (n : ℕ)
    (hn : 0 < n) (hq : q ∈ R)
    (hact : ∀ r ∈ R, active d r ↔ eligible j d r)
    (hsub : ∀ r ∈ R, eligible j d r → actualPaddingBin η (c d) j r)
    (hd : d.primeFactors.card = J) :
    ‖uncutNumericalEdge f g R (eligible j) h d q n ((n : ℤ) + (h * q * d : ℕ)) -
      retainedNumericalEdge f g P R Q actualPaddingCoefficient active L K W
        (fun _ => actualPaddingDegreeCut Q L) h (fun z => ¬bad j z)
        d q n ((n : ℤ) + (h * q * d : ℕ))‖ ≤
      positiveDeletionAtom (primeTuplePool P) Q R η c L K W eligible bad j d q n +
      positiveDeletionAtom (primeTuplePool P) Q R η c L K W eligible bad j d q
        ((n : ℤ) + (h * q * d : ℕ)) := by
  let m := (n : ℤ) + (h * q * d : ℕ)
  let gate := fun (_ : ℕ) (_ _ : ℤ) => True
  let w := integerLiouville n * integerLiouville m * f (n : ℤ).toNat * g m.toNat
  have hw : ‖w‖ ≤ 1 := by
    dsimp only [w]
    simp only [norm_mul]
    calc
      _ ≤ (1 : ℝ) * 1 * 1 * 1 := by
        gcongr <;> first | exact integerLiouville_norm_le_one _ | exact hf _ | exact hg _
      _ = 1 := by norm_num
  have hw' (z : ℂ) : z * f (n : ℤ).toNat * g m.toNat =
      z * integerLiouville n * integerLiouville m * w := by
    have hn' : integerLiouville n ^ 2 = 1 := liouville_sq (by omega)
    have hm' : integerLiouville m ^ 2 = 1 := liouville_sq (by dsimp only [m]; omega)
    calc
      _ = z * (integerLiouville n ^ 2) * (integerLiouville m ^ 2) *
            f (n : ℤ).toNat * g m.toNat := by rw [hn', hm', mul_one, mul_one]
      _ = _ := by dsimp only [w]; ring
  have hu : uncutNumericalEdge f g R (eligible j) h d q n m =
      TwoPointCorrelations.uncutNumericalEdge R (eligible j) h gate d q n m * w := by
    simp only [uncutNumericalEdge, TwoPointCorrelations.uncutNumericalEdge, gate,
      true_and, hw', ite_mul, zero_mul]
  have hr : retainedNumericalEdge f g P R Q actualPaddingCoefficient active L K W
      (fun _ => actualPaddingDegreeCut Q L) h (fun z => ¬bad j z) d q n m =
      TwoPointCorrelations.retainedNumericalEdge P R Q actualPaddingCoefficient
      (eligible j) L K W (fun _ => actualPaddingDegreeCut Q L) h gate
      (fun z => ¬bad j z) d q n m * w := by
    rw [← retainedNumericalEdge_congr_eligible P R Q actualPaddingCoefficient
      active (eligible j) L K W (fun _ => actualPaddingDegreeCut Q L) h gate
      (fun z => ¬bad j z) d q n m hq hact]
    simp only [retainedNumericalEdge, TwoPointCorrelations.retainedNumericalEdge,
      retainedPairEdge, retainedLiouvilleEdge, gate, true_and, hw', ite_mul, zero_mul]
    split_ifs <;> rfl
  rw [hu, hr, ← sub_mul, norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) hw).trans
    (uncut_sub_retained_edge_le P R Q η c L K W eligible h gate bad j d q n hsub hd)

private theorem weighted_prefix_le
    (hf : ∀ n, ‖f n‖ ≤ 1) (hg : ∀ n, ‖g n‖ ≤ 1)
    {J : ℕ} (P : Fin J → Finset ℕ)
    (hprime : ∀ i, ∀ p ∈ P i, p.Prime)
    (hdisjoint : ∀ i k, k ≠ i → Disjoint (P i) (P k))
    (R Q : Finset ℕ) (η : ℝ) (c : ℕ → ℝ) (L K W : ℝ)
    (eligible : ℤ → ℕ → ℕ → Prop) (active : ℕ → ℕ → Prop) (h : ℕ)
    (bad : ℤ → ℤ → Prop) (j : ℤ) (N : ℕ)
    (hact : ∀ d ∈ primeTupleDivisors P, ∀ q ∈ R, active d q ↔ eligible j d q)
    (hsub : ∀ d ∈ primeTupleDivisors P, ∀ q ∈ R,
      eligible j d q → actualPaddingBin η (c d) j q) :
    ‖uncutPrimePrefix f g P R (eligible j) h N -
      retainedPrimePrefix f g P R Q actualPaddingCoefficient active L K W
        (fun _ => actualPaddingDegreeCut Q L) h (fun z => ¬bad j z) N‖ ≤
      (∑ d ∈ primeTupleDivisors P, ∑ q ∈ R,
        uniformAverage (fun x : Fin N => positiveDeletionAtom (primeTuplePool P) Q R
          η c L K W eligible bad j d q ((x.val + 1 : ℕ) : ℤ))) +
      (∑ d ∈ primeTupleDivisors P, ∑ q ∈ R,
        uniformAverage (fun x : Fin N => positiveDeletionAtom (primeTuplePool P) Q R
          η c L K W eligible bad j d q (((x.val + 1 : ℕ) : ℤ) + (h * q * d : ℕ)))) := by
  rw [retainedPrimePrefix_eq_numerical f g P hprime hdisjoint]
  unfold uncutPrimePrefix
  have hb (n : ℕ) (hn : 0 < n) :
      ‖(∑ d ∈ primeTupleDivisors P, ∑ q ∈ R,
        uncutNumericalEdge f g R (eligible j) h d q n ((n : ℤ) + (h * q * d : ℕ))) -
        (∑ d ∈ primeTupleDivisors P, ∑ q ∈ R,
        retainedNumericalEdge f g P R Q actualPaddingCoefficient active L K W
          (fun _ => actualPaddingDegreeCut Q L) h (fun z => ¬bad j z)
          d q n ((n : ℤ) + (h * q * d : ℕ)))‖ ≤
      ∑ d ∈ primeTupleDivisors P, ∑ q ∈ R,
        (positiveDeletionAtom (primeTuplePool P) Q R η c L K W eligible bad j d q n +
        positiveDeletionAtom (primeTuplePool P) Q R η c L K W eligible bad j d q
          ((n : ℤ) + (h * q * d : ℕ))) := by
    simp only [← sum_sub_distrib]
    apply (norm_sum_le _ _).trans
    apply sum_le_sum
    intro d hd
    apply (norm_sum_le _ _).trans
    apply sum_le_sum
    intro q hq
    exact weighted_edge_le f g hf hg P R Q η c L K W eligible active h bad j d q n hn hq
      (hact d hd)
      (hsub d hd) (primeTupleDivisors_arithmetic P hprime hdisjoint hd).2.1
  have hp := positive_difference_le _ _ _ N hb
  apply hp.trans_eq
  have hadd (f g : Fin N → ℝ) : uniformAverage (fun x => f x + g x) =
      uniformAverage f + uniformAverage g := by
    simp only [uniformAverage, sum_add_distrib, add_div]
  simp only [uniformAverage_finset_sum, hadd, sum_add_distrib]

lemma canonical_uncut_sub_retained_prefix
    (hf : ∀ n, ‖f n‖ ≤ 1) (hg : ∀ n, ‖g n‖ ≤ 1) (h : ℕ) (E : Finset ℕ)
    (W L η : ℝ) (hL : 1 ≤ L) (hW : 1 ≤ W)
    (hE : ∀ p, p.Prime → p ∣ h → p ∈ E)
    (c : ℕ → ℝ) (eligible : ℤ → ℕ → ℕ → Prop) (j : ℤ) (N : ℕ)
    (hbin : ∀ d q, eligible j d q → actualPaddingBin η (c d) j q) :
    let J := primeSupplyCount W L
    let P := centeredPrimeBands E (L ^ (199 / 200 : ℝ)) W J
    let Q := paddingPrimeSupply E L
    let R := boundedPaddingDivisors Q ⌊100 * Real.log L⌋₊
    let bad := fun k n => ProhibitedSite h ⌊L ^ (1 / 10 : ℝ)⌋₊
      (fun d q => (d, q) ∈ (canonicalTraceFamily h E W L (eligible k) hL hW hE).pairs) n
    ‖canonicalUncutPrefix f g h E W L (eligible j) N -
      canonicalRetainedPrefix f g h E W L (eligible j) hL hW hE N‖ ≤
      (∑ d ∈ primeTupleDivisors P, ∑ q ∈ R,
        uniformAverage (fun x : Fin N => positiveDeletionAtom (primeTuplePool P) Q R
          η c L (Real.exp (4 * J)) W eligible bad j d q ((x.val + 1 : ℕ) : ℤ))) +
      (∑ d ∈ primeTupleDivisors P, ∑ q ∈ R,
        uniformAverage (fun x : Fin N => positiveDeletionAtom (primeTuplePool P) Q R
          η c L (Real.exp (4 * J)) W eligible bad j d q
            (((x.val + 1 : ℕ) : ℤ) + (h * q * d : ℕ)))) := by
  dsimp only
  let J := primeSupplyCount W L
  let P := centeredPrimeBands E (L ^ (199 / 200 : ℝ)) W J
  let Q := paddingPrimeSupply E L
  let R := boundedPaddingDivisors Q ⌊100 * Real.log L⌋₊
  let bad := fun k n => ProhibitedSite h ⌊L ^ (1 / 10 : ℝ)⌋₊
    (fun d q => (d, q) ∈ (canonicalTraceFamily h E W L (eligible k) hL hW hE).pairs) n
  let active := fun d q => (d, q) ∈ (canonicalTraceFamily h E W L (eligible j) hL hW hE).pairs
  have hp : ∀ i, ∀ p ∈ P i, p.Prime := centeredPrimeBands_prime _ _ _ _
  have hd : ∀ i k, k ≠ i → Disjoint (P i) (P k) := centeredPrimeBands_disjoint _ _ _ _
    (Real.rpow_nonneg (zero_le_one.trans hL) _) (zero_le_one.trans hW)

  change ‖uncutPrimePrefix f g P R (eligible j) h N -
    retainedPrimePrefix f g P R Q actualPaddingCoefficient active L (Real.exp (4 * J)) W
      (fun _ => actualPaddingDegreeCut Q L) h
      (fun z => ¬bad j z) N‖ ≤ _
  exact weighted_prefix_le f g hf hg P hp hd R Q η c L (Real.exp (4 * J)) W
    eligible active h bad j N
    (fun d hd q hq => canonicalTraceFamily_pair_on_pool h E W L (eligible j) hL hW hE d q hd hq)
    (fun d _ q _ => hbin d q)

lemma canonical_weighted_correlation_deletion
    (hf : ∀ n, ‖f n‖ ≤ 1) (hg : ∀ n, ‖g n‖ ≤ 1) (h : ℕ) (E : Finset ℕ)
    (W L η : ℝ) (hL : 1 ≤ L) (hW : 1 ≤ W)
    (hE : ∀ p, p.Prime → p ∣ h → p ∈ E) (bins : Finset ℤ)
    (c : ℕ → ℝ) (eligible : ℤ → ℕ → ℕ → Prop) (N : ℤ → ℕ) (v : ℤ → ℂ)
    (hbin : ∀ j ∈ bins, ∀ d q, eligible j d q → actualPaddingBin η (c d) j q)
    (hv : ∀ j ∈ bins, ‖v j‖ ≤ 1) :
    ‖(∑ j ∈ bins, v j * canonicalUncutPrefix f g h E W L (eligible j) (N j)) -
      (∑ j ∈ bins, v j * canonicalRetainedPrefix f g h E W L (eligible j) hL hW hE (N j))‖ ≤
      canonicalShiftedSourceDeletion h E W L η (Real.exp (4 * primeSupplyCount W L))
        hL hW hE bins c eligible (fun _ _ _ => 0) (fun _ => 1) N +
      canonicalShiftedSourceDeletion h E W L η (Real.exp (4 * primeSupplyCount W L))
        hL hW hE bins c eligible (fun _ d q => (h * q * d : ℕ)) (fun _ => 1) N := by
  rw [← sum_sub_distrib]
  simp_rw [← mul_sub]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ j ∈ bins, ‖canonicalUncutPrefix f g h E W L (eligible j) (N j) -
        canonicalRetainedPrefix f g h E W L (eligible j) hL hW hE (N j)‖ := by
      apply sum_le_sum
      intro j hj
      rw [norm_mul]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (hv j hj) (norm_nonneg _)
    _ ≤ ∑ j ∈ bins, _ := sum_le_sum (fun j hj =>
      canonical_uncut_sub_retained_prefix f g hf hg h E W L η hL hW hE c eligible j (N j) (hbin j hj))
    _ = _ := by
      simp only [canonicalShiftedSourceDeletion, Nat.cast_one, prefix_start_one_add,
        sum_add_distrib, add_zero]

end DyadicChowlaOai007.TwoPointCorrelations.SmoothBridge
