import Conjectures.Goldbach.PcSphericalMeanSquare.BaseChenProgressionsNThirtieth2
import Conjectures.Goldbach.PcSphericalMeanSquare.BaseChenProgressionsNThirtieth4
import Conjectures.Goldbach.PcSphericalMeanSquare.BaseChenProgressionsNThirtieth1
import Conjectures.Goldbach.PcSphericalMeanSquare.BaseChenProgressionsNThirtieth3
import Mathlib.Tactic

namespace SphMS
/-!
# Finite-Terminating Linear Sieve Bounds

Combines pre-sieved Rosser–Iwaniec inclusion–exclusion (`presieve_rosser_iwaniec_lower`,
`presieve_rosser_iwaniec_upper`), modulus bounds (`riRemMinus_modulus_bounds`,
`riRemPlus_modulus_bounds`), `T_sum_le_fHat_add_E_bjs_of_lower_bound`, and Buchstab series
comparisons into `finite_fHat_lower_bound`, `finite_fHat_upper_bound`,
`finite_buchstab_lower_bound`, and `finite_buchstab_upper_bound`.
-/

namespace BuchstabSwitching

open MeasureTheory intervalIntegral Set Filter

noncomputable section

/-! ### 4. Finite-Terminating Linear Sieve Bounds -/

/-- Expansion of `sieveV g Q` as an alternating powerset sum. -/
theorem sieveV_eq_sum_powerset (g : ℕ → ℝ) (Q : Finset ℕ) :
    sieveV g Q = ∑ S ∈ Q.powerset, (-1 : ℝ) ^ S.card * ∏ q ∈ S, g q := by
  have h : sieveV g Q = ∏ q ∈ Q, (1 + (-g q)) := by
    refine Finset.prod_congr rfl fun q _ => by ring
  rw [h, Finset.prod_one_add]
  refine Finset.sum_congr rfl fun S _ => ?_
  simp only [Finset.prod_neg, mul_comm]

/-- Rosser–Iwaniec lower remainder sum over pre-sieved `Q` and `DMinus D` on `P'`. -/
def riRemMinus (I : Finset ℕ) (a g : ℕ → ℝ) (Q P' : Finset ℕ) (D : ℝ) : ℝ :=
  ∑ S ∈ Q.powerset, ∑ T ∈ P'.powerset.filter (DMinus D), |sieveRem I a g (∏ p ∈ S ∪ T, p)|

/-- Rosser–Iwaniec upper remainder sum over pre-sieved `Q` and `DPlus D` on `P'`. -/
def riRemPlus (I : Finset ℕ) (a g : ℕ → ℝ) (Q P' : Finset ℕ) (D : ℝ) : ℝ :=
  ∑ S ∈ Q.powerset, ∑ T ∈ P'.powerset.filter (DPlus D), |sieveRem I a g (∏ p ∈ S ∪ T, p)|

/-- For a set of primes `R`, `∀ p ∈ R, p ∣ n` iff `(∏ p ∈ R, p) ∣ n`. -/
theorem forall_dvd_iff_prod_dvd_of_prime {R : Finset ℕ} (hR : ∀ p ∈ R, p.Prime) (n : ℕ) :
    (∀ p ∈ R, p ∣ n) ↔ (∏ p ∈ R, p) ∣ n := by
  induction R using Finset.induction_on with
  | empty => simp
  | insert p s hps ih =>
    have hp : p.Prime := hR p (Finset.mem_insert_self p s)
    have hs : ∀ q ∈ s, q.Prime := fun q hq => hR q (Finset.mem_insert_of_mem hq)
    rw [Finset.prod_insert hps]
    have hcop : Nat.Coprime p (∏ q ∈ s, q) :=
      Nat.Coprime.prod_right fun q hq => (Nat.coprime_primes hp (hs q hq)).mpr (fun h => hps (h ▸ hq))
    constructor
    · intro hall
      exact hcop.mul_dvd_of_dvd_of_dvd (hall p (Finset.mem_insert_self p s))
        ((ih hs).mp fun q hq => hall q (Finset.mem_insert_of_mem hq))
    · intro hdvd q hq
      rcases Finset.mem_insert.mp hq with rfl | hqs
      · exact dvd_trans (dvd_mul_right q _) hdvd
      · exact (ih hs).mpr (dvd_trans (dvd_mul_left _ p) hdvd) q hqs

private lemma presieve_indicator_eq (Q : Finset ℕ) (n : ℕ) :
    (if ∀ q ∈ Q, ¬ q ∣ n then (1 : ℝ) else 0) =
      ∑ S ∈ Q.powerset, (-1 : ℝ) ^ S.card * (if ∀ q ∈ S, q ∣ n then 1 else 0) := by
  have hprod : (if ∀ q ∈ Q, ¬ q ∣ n then (1 : ℝ) else 0) =
      ∏ q ∈ Q, (1 + -(if q ∣ n then (1 : ℝ) else 0)) := by
    split_ifs with hQ
    · symm; exact Finset.prod_eq_one fun q hq => by simp [hQ q hq]
    · push Not at hQ
      rcases hQ with ⟨q, hqQ, hqn⟩
      symm
      refine Finset.prod_eq_zero hqQ ?_
      simp [hqn]
  rw [hprod, Finset.prod_one_add]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [Finset.prod_neg]
  split_ifs with hS
  · have hp1 : (∏ q ∈ S, if q ∣ n then (1 : ℝ) else 0) = 1 :=
      Finset.prod_eq_one fun q hq => by simp [hS q hq]
    rw [hp1, mul_one]
  · rw [mul_zero]
    push Not at hS
    rcases hS with ⟨q, hqS, hqn⟩
    have hz : ∏ r ∈ S, (if r ∣ n then (1 : ℝ) else 0) = 0 :=
      Finset.prod_eq_zero hqS (by simp [hqn])
    rw [hz, mul_zero]

private lemma presieve_rosser_iwaniec_split (I Q P' : Finset ℕ) (_hdisj : Disjoint Q P')
    (a g : ℕ → ℝ) (W : Finset ℕ → Prop) [DecidablePred W]
    (hdvd : ∀ n ∈ I, ∀ S ⊆ Q, ∀ T ⊆ P', (∀ p ∈ S ∪ T, p ∣ n) ↔ (∏ p ∈ S ∪ T, p) ∣ n)
    (hmul : ∀ S ⊆ Q, ∀ T ⊆ P', g (∏ p ∈ S ∪ T, p) = (∏ q ∈ S, g q) * (∏ p ∈ T, g p)) :
    ∑ n ∈ I, a n * ((if ∀ q ∈ Q, ¬ q ∣ n then (1 : ℝ) else 0) *
        ∑ T ∈ (P'.filter (fun p => p ∣ n)).powerset.filter W, (-1 : ℝ) ^ T.card) =
      sieveV g Q * (∑ T ∈ P'.powerset.filter W, (-1 : ℝ) ^ T.card * ∏ p ∈ T, g p) * sieveMass I a +
        ∑ S ∈ Q.powerset, ∑ T ∈ P'.powerset.filter W,
          (-1 : ℝ) ^ S.card * (-1 : ℝ) ^ T.card * sieveRem I a g (∏ p ∈ S ∪ T, p) := by
  have h1 : ∀ n ∈ I,
      a n * ((if ∀ q ∈ Q, ¬ q ∣ n then (1 : ℝ) else 0) *
        ∑ T ∈ (P'.filter (fun p => p ∣ n)).powerset.filter W, (-1 : ℝ) ^ T.card) =
      ∑ S ∈ Q.powerset, ∑ T ∈ P'.powerset.filter W,
        if ∀ p ∈ S ∪ T, p ∣ n then (-1 : ℝ) ^ S.card * (-1 : ℝ) ^ T.card * a n else 0 := by
    intro n _
    rw [presieve_indicator_eq Q n, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    have hsplit_T :
        ∑ T ∈ (P'.filter (fun p => p ∣ n)).powerset.filter W, (-1 : ℝ) ^ T.card =
          ∑ T ∈ P'.powerset.filter W, if ∀ p ∈ T, p ∣ n then (-1 : ℝ) ^ T.card else 0 := by
      have hsub : (P'.filter (fun p => p ∣ n)).powerset.filter W ⊆ P'.powerset.filter W :=
        Finset.filter_subset_filter W (Finset.powerset_mono.mpr (Finset.filter_subset _ _))
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun T hT => ?_
        have hT' : ∀ p ∈ T, p ∣ n := fun p hp =>
          (Finset.mem_filter.mp (Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1 hp)).2
        rw [ite_eq_left_of_eq_true _ _ (eq_true hT')]
      · intro T hT hnT
        split_ifs with hTdvd
        · exfalso; apply hnT
          rw [Finset.mem_filter, Finset.mem_powerset] at hT ⊢
          exact ⟨fun p hp => Finset.mem_filter.mpr ⟨hT.1 hp, hTdvd p hp⟩, hT.2⟩
        · rfl
    rw [hsplit_T, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun T _ => ?_
    by_cases hS : ∀ q ∈ S, q ∣ n <;> by_cases hT : ∀ p ∈ T, p ∣ n
    · have hST : ∀ p ∈ S ∪ T, p ∣ n := fun p hp => by
        rcases Finset.mem_union.mp hp with hp | hp; exacts [hS p hp, hT p hp]
      rw [ite_eq_left_of_eq_true _ _ (eq_true hS), ite_eq_left_of_eq_true _ _ (eq_true hT),
        ite_eq_left_of_eq_true _ _ (eq_true hST)]
      ring
    · have hST : ¬ ∀ p ∈ S ∪ T, p ∣ n := fun h => hT fun p hp => h p (Finset.mem_union_right S hp)
      rw [ite_eq_left_of_eq_true _ _ (eq_true hS), ite_eq_right_of_eq_false _ _ (eq_false hT),
        ite_eq_right_of_eq_false _ _ (eq_false hST)]
      ring
    · have hST : ¬ ∀ p ∈ S ∪ T, p ∣ n := fun h => hS fun q hq => h q (Finset.mem_union_left T hq)
      rw [ite_eq_right_of_eq_false _ _ (eq_false hS), ite_eq_left_of_eq_true _ _ (eq_true hT),
        ite_eq_right_of_eq_false _ _ (eq_false hST)]
      ring
    · have hST : ¬ ∀ p ∈ S ∪ T, p ∣ n := fun h => hS fun q hq => h q (Finset.mem_union_left T hq)
      rw [ite_eq_right_of_eq_false _ _ (eq_false hS), ite_eq_right_of_eq_false _ _ (eq_false hT),
        ite_eq_right_of_eq_false _ _ (eq_false hST)]
      ring
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  have h2 :
      ∑ S ∈ Q.powerset, ∑ n ∈ I, ∑ T ∈ P'.powerset.filter W,
        (if ∀ p ∈ S ∪ T, p ∣ n then (-1 : ℝ) ^ S.card * (-1 : ℝ) ^ T.card * a n else 0) =
      ∑ S ∈ Q.powerset, ∑ T ∈ P'.powerset.filter W,
        (-1 : ℝ) ^ S.card * (-1 : ℝ) ^ T.card *
          (g (∏ p ∈ S ∪ T, p) * sieveMass I a + sieveRem I a g (∏ p ∈ S ∪ T, p)) := by
    refine Finset.sum_congr rfl fun S hS => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun T hT => ?_
    have hSsub : S ⊆ Q := Finset.mem_powerset.mp hS
    have hTsub : T ⊆ P' := Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1
    have hsum_filt :
        ∑ n ∈ I, (if ∀ p ∈ S ∪ T, p ∣ n then (-1 : ℝ) ^ S.card * (-1 : ℝ) ^ T.card * a n else 0) =
          (-1 : ℝ) ^ S.card * (-1 : ℝ) ^ T.card * sieveDivMass I a (∏ p ∈ S ∪ T, p) := by
      rw [← Finset.sum_filter, sieveDivMass, Finset.mul_sum]
      have hflt : I.filter (fun n => ∀ p ∈ S ∪ T, p ∣ n) = I.filter (fun n => (∏ p ∈ S ∪ T, p) ∣ n) := by
        ext n; simp only [Finset.mem_filter]
        exact ⟨fun ⟨hnI, h⟩ => ⟨hnI, (hdvd n hnI S hSsub T hTsub).mp h⟩,
          fun ⟨hnI, h⟩ => ⟨hnI, (hdvd n hnI S hSsub T hTsub).mpr h⟩⟩
      rw [hflt]
    rw [hsum_filt, sieveDivMass_eq_main_add_rem]
  rw [h2]
  have hsplit :
      ∑ S ∈ Q.powerset, ∑ T ∈ P'.powerset.filter W,
        (-1 : ℝ) ^ S.card * (-1 : ℝ) ^ T.card *
          (g (∏ p ∈ S ∪ T, p) * sieveMass I a + sieveRem I a g (∏ p ∈ S ∪ T, p)) =
      (∑ S ∈ Q.powerset, ∑ T ∈ P'.powerset.filter W,
        (-1 : ℝ) ^ S.card * (-1 : ℝ) ^ T.card * g (∏ p ∈ S ∪ T, p) * sieveMass I a) +
      (∑ S ∈ Q.powerset, ∑ T ∈ P'.powerset.filter W,
        (-1 : ℝ) ^ S.card * (-1 : ℝ) ^ T.card * sieveRem I a g (∏ p ∈ S ∪ T, p)) := by
    simp_rw [mul_add, mul_assoc, Finset.sum_add_distrib]
  rw [hsplit]
  congr 1
  have hmain :
      ∑ S ∈ Q.powerset, ∑ T ∈ P'.powerset.filter W,
        (-1 : ℝ) ^ S.card * (-1 : ℝ) ^ T.card * g (∏ p ∈ S ∪ T, p) * sieveMass I a =
      (∑ S ∈ Q.powerset, (-1 : ℝ) ^ S.card * ∏ q ∈ S, g q) *
        (∑ T ∈ P'.powerset.filter W, (-1 : ℝ) ^ T.card * ∏ p ∈ T, g p) * sieveMass I a := by
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun S hS => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun T hT => ?_
    rw [hmul S (Finset.mem_powerset.mp hS) T (Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1)]
    ring
  rw [hmain, sieveV_eq_sum_powerset]

private lemma presieve_count_split (I Q P' : Finset ℕ) (a : ℕ → ℝ) :
    sieveCount I a (Q ∪ P') =
      ∑ n ∈ I, a n * ((if ∀ q ∈ Q, ¬ q ∣ n then (1 : ℝ) else 0) *
        (if P'.filter (fun p => p ∣ n) = ∅ then (1 : ℝ) else 0)) := by
  unfold sieveCount
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun n _ => ?_
  by_cases hQ : ∀ q ∈ Q, ¬ q ∣ n <;> by_cases hP : P'.filter (fun p => p ∣ n) = ∅
  · have hQP : ∀ p ∈ Q ∪ P', ¬ p ∣ n := fun p hp => by
      rcases Finset.mem_union.mp hp with hp | hp
      · exact hQ p hp
      · intro hpn; rw [Finset.eq_empty_iff_forall_notMem] at hP
        exact hP p (Finset.mem_filter.mpr ⟨hp, hpn⟩)
    rw [ite_eq_left_of_eq_true _ _ (eq_true hQP), ite_eq_left_of_eq_true _ _ (eq_true hQ),
      ite_eq_left_of_eq_true _ _ (eq_true hP)]
    ring
  · have hQP : ¬ ∀ p ∈ Q ∪ P', ¬ p ∣ n := fun h => by
      apply hP; rw [Finset.eq_empty_iff_forall_notMem]
      intro p hp; exact h p (Finset.mem_union_right Q (Finset.mem_filter.mp hp).1) (Finset.mem_filter.mp hp).2
    rw [ite_eq_right_of_eq_false _ _ (eq_false hQP), ite_eq_left_of_eq_true _ _ (eq_true hQ),
      ite_eq_right_of_eq_false _ _ (eq_false hP)]
    ring
  · have hQP : ¬ ∀ p ∈ Q ∪ P', ¬ p ∣ n := fun h => hQ fun q hq => h q (Finset.mem_union_left P' hq)
    rw [ite_eq_right_of_eq_false _ _ (eq_false hQP), ite_eq_right_of_eq_false _ _ (eq_false hQ),
      ite_eq_left_of_eq_true _ _ (eq_true hP)]
    ring
  · have hQP : ¬ ∀ p ∈ Q ∪ P', ¬ p ∣ n := fun h => hQ fun q hq => h q (Finset.mem_union_left P' hq)
    rw [ite_eq_right_of_eq_false _ _ (eq_false hQP), ite_eq_right_of_eq_false _ _ (eq_false hQ),
      ite_eq_right_of_eq_false _ _ (eq_false hP)]
    ring

/-- Pointwise pre-sieved Rosser–Iwaniec lower bound combining `presieve_inclusion_exclusion`,
`rosser_iwaniec_pointwise_lower`, and `ri_main_term_lower_eq`. -/
theorem presieve_rosser_iwaniec_lower (I Q P' : Finset ℕ) (hdisj : Disjoint Q P')
    (a g : ℕ → ℝ) (D : ℝ) (ha : ∀ n ∈ I, 0 ≤ a n)
    (hP' : ∀ p ∈ P', 1 ≤ p) (hD : 1 ≤ D)
    (hdvd : ∀ n ∈ I, ∀ S ⊆ Q, ∀ T ⊆ P', (∀ p ∈ S ∪ T, p ∣ n) ↔ (∏ p ∈ S ∪ T, p) ∣ n)
    (hmul : ∀ S ⊆ Q, ∀ T ⊆ P', g (∏ p ∈ S ∪ T, p) = (∏ q ∈ S, g q) * (∏ p ∈ T, g p)) :
    sieveV g Q * (sieveV g P' - ∑ k ∈ Finset.Icc 1 P'.card, T_sum g (2 * k) D P') * sieveMass I a -
        riRemMinus I a g Q P' D ≤
      sieveCount I a (Q ∪ P') := by
  have hcount := presieve_count_split I Q P' a
  have hpw :
      ∑ n ∈ I, a n * ((if ∀ q ∈ Q, ¬ q ∣ n then (1 : ℝ) else 0) *
        ∑ T ∈ (P'.filter (fun p => p ∣ n)).powerset.filter (DMinus D), (-1 : ℝ) ^ T.card) ≤
      sieveCount I a (Q ∪ P') := by
    rw [hcount]
    refine Finset.sum_le_sum fun n hn => ?_
    refine mul_le_mul_of_nonneg_left ?_ (ha n hn)
    by_cases hQ : ∀ q ∈ Q, ¬ q ∣ n
    · have hite : (if ∀ q ∈ Q, ¬ q ∣ n then (1 : ℝ) else 0) = 1 :=
        ite_eq_left_of_eq_true _ _ (eq_true hQ)
      rw [hite, one_mul, one_mul]
      have hri := rosser_iwaniec_pointwise_lower (P'.filter (fun p => p ∣ n)) D
        (fun p hp => hP' p (Finset.filter_subset _ P' hp)) hD
      have hcast : ((∑ T ∈ (P'.filter (fun p => p ∣ n)).powerset.filter (DMinus D), (-1 : ℤ) ^ T.card : ℤ) : ℝ) ≤
          ((if P'.filter (fun p => p ∣ n) = ∅ then (1 : ℤ) else 0 : ℤ) : ℝ) := Int.cast_le.mpr hri
      push_cast at hcast
      simpa [apply_ite (Int.cast : ℤ → ℝ)] using hcast
    · have hite : (if ∀ q ∈ Q, ¬ q ∣ n then (1 : ℝ) else 0) = 0 :=
        ite_eq_right_of_eq_false _ _ (eq_false hQ)
      rw [hite, zero_mul, zero_mul]
  have hsplit := presieve_rosser_iwaniec_split I Q P' hdisj a g (DMinus D) hdvd hmul
  rw [ri_main_term_lower_eq g D P' hP'] at hsplit
  have hrem : -riRemMinus I a g Q P' D ≤
      ∑ S ∈ Q.powerset, ∑ T ∈ P'.powerset.filter (DMinus D),
        (-1 : ℝ) ^ S.card * (-1 : ℝ) ^ T.card * sieveRem I a g (∏ p ∈ S ∪ T, p) := by
    rw [riRemMinus, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun S _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun T _ => ?_
    have hsign : |(-1 : ℝ) ^ S.card * (-1 : ℝ) ^ T.card * sieveRem I a g (∏ p ∈ S ∪ T, p)| =
        |sieveRem I a g (∏ p ∈ S ∪ T, p)| := by
      simp [abs_mul, abs_pow]
    linarith [neg_abs_le ((-1 : ℝ) ^ S.card * (-1 : ℝ) ^ T.card * sieveRem I a g (∏ p ∈ S ∪ T, p)), hsign]
  linarith

/-- Pointwise pre-sieved Rosser–Iwaniec upper bound combining `presieve_inclusion_exclusion`,
`rosser_iwaniec_pointwise_upper`, and `ri_main_term_upper_eq`. -/
theorem presieve_rosser_iwaniec_upper (I Q P' : Finset ℕ) (hdisj : Disjoint Q P')
    (a g : ℕ → ℝ) (D : ℝ) (ha : ∀ n ∈ I, 0 ≤ a n)
    (hP' : ∀ p ∈ P', 1 ≤ p) (hD : 1 ≤ D)
    (hdvd : ∀ n ∈ I, ∀ S ⊆ Q, ∀ T ⊆ P', (∀ p ∈ S ∪ T, p ∣ n) ↔ (∏ p ∈ S ∪ T, p) ∣ n)
    (hmul : ∀ S ⊆ Q, ∀ T ⊆ P', g (∏ p ∈ S ∪ T, p) = (∏ q ∈ S, g q) * (∏ p ∈ T, g p)) :
    sieveCount I a (Q ∪ P') ≤
      sieveV g Q * (sieveV g P' + ∑ k ∈ Finset.Icc 1 P'.card, T_sum g (2 * k - 1) D P') * sieveMass I a +
        riRemPlus I a g Q P' D := by
  have hcount := presieve_count_split I Q P' a
  have hpw :
      sieveCount I a (Q ∪ P') ≤
      ∑ n ∈ I, a n * ((if ∀ q ∈ Q, ¬ q ∣ n then (1 : ℝ) else 0) *
        ∑ T ∈ (P'.filter (fun p => p ∣ n)).powerset.filter (DPlus D), (-1 : ℝ) ^ T.card) := by
    rw [hcount]
    refine Finset.sum_le_sum fun n hn => ?_
    refine mul_le_mul_of_nonneg_left ?_ (ha n hn)
    by_cases hQ : ∀ q ∈ Q, ¬ q ∣ n
    · have hite : (if ∀ q ∈ Q, ¬ q ∣ n then (1 : ℝ) else 0) = 1 :=
        ite_eq_left_of_eq_true _ _ (eq_true hQ)
      rw [hite, one_mul, one_mul]
      exact rosser_iwaniec_pointwise_upper (P'.filter (fun p => p ∣ n)) D
        (fun p hp => hP' p (Finset.filter_subset _ P' hp)) hD
    · have hite : (if ∀ q ∈ Q, ¬ q ∣ n then (1 : ℝ) else 0) = 0 :=
        ite_eq_right_of_eq_false _ _ (eq_false hQ)
      rw [hite, zero_mul, zero_mul]
  have hsplit := presieve_rosser_iwaniec_split I Q P' hdisj a g (DPlus D) hdvd hmul
  rw [ri_main_term_upper_eq g D P' hP'] at hsplit
  have hrem :
      ∑ S ∈ Q.powerset, ∑ T ∈ P'.powerset.filter (DPlus D),
        (-1 : ℝ) ^ S.card * (-1 : ℝ) ^ T.card * sieveRem I a g (∏ p ∈ S ∪ T, p) ≤
      riRemPlus I a g Q P' D := by
    rw [riRemPlus]
    refine Finset.sum_le_sum fun S _ => Finset.sum_le_sum fun T _ => ?_
    have hsign : |(-1 : ℝ) ^ S.card * (-1 : ℝ) ^ T.card * sieveRem I a g (∏ p ∈ S ∪ T, p)| =
        |sieveRem I a g (∏ p ∈ S ∪ T, p)| := by
      simp [abs_mul, abs_pow]
    linarith [le_abs_self ((-1 : ℝ) ^ S.card * (-1 : ℝ) ^ T.card * sieveRem I a g (∏ p ∈ S ∪ T, p)), hsign]
  linarith

private lemma nat_prime_dvd_finset_prod {p : ℕ} (hp : Nat.Prime p) (R : Finset ℕ) (h : p ∣ ∏ q ∈ R, q) :
    ∃ q ∈ R, p ∣ q := by
  induction R using Finset.induction_on with
  | empty => simp only [Finset.prod_empty] at h; exact absurd h hp.not_dvd_one
  | insert a s has ih =>
    rw [Finset.prod_insert has] at h
    rcases hp.dvd_mul.mp h with hpa | hps
    · exact ⟨a, Finset.mem_insert_self a s, hpa⟩
    · obtain ⟨q, hqs, hpq⟩ := ih hps
      exact ⟨q, Finset.mem_insert_of_mem hqs, hpq⟩

private lemma squarefree_finset_prod_of_prime {R : Finset ℕ} (hR : ∀ p ∈ R, p.Prime) :
    Squarefree (∏ p ∈ R, p) := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hsq
  have hp_dvd : p ∣ ∏ q ∈ R, q := dvd_trans (dvd_mul_right p p) hsq
  obtain ⟨q, hq, hpq⟩ := nat_prime_dvd_finset_prod hp R hp_dvd
  have hq_prime : q.Prime := hR q hq
  have hp_eq : p = q := (Nat.prime_dvd_prime_iff_eq hp hq_prime).mp hpq
  subst hp_eq
  have hndvd : ¬ p ∣ ∏ r ∈ R.erase p, r := by
    intro h
    obtain ⟨r, hr, hpr⟩ := nat_prime_dvd_finset_prod hp (R.erase p) h
    have hr_prime : r.Prime := hR r (Finset.erase_subset p _ hr)
    exact (Finset.mem_erase.mp hr).1 ((Nat.prime_dvd_prime_iff_eq hp hr_prime).mp hpr).symm
  have hprod_eq : ∏ r ∈ R, r = p * ∏ r ∈ R.erase p, r :=
    (Finset.mul_prod_erase R id hq).symm
  rw [hprod_eq] at hsq
  exact hndvd ((Nat.mul_dvd_mul_iff_left hp.pos).mp hsq)

/-- Every modulus `∏ p ∈ S ∪ T, p` in `riRemMinus` is squarefree, divides `∏ p ∈ Q ∪ P', p`,
and is strictly less than `(∏ q ∈ Q, q) * D`. -/
theorem riRemMinus_modulus_bounds {Q P' : Finset ℕ} (hdisj : Disjoint Q P')
    (hprime : ∀ p ∈ Q ∪ P', p.Prime) {D : ℝ} (hD : 1 < D)
    (hP'_lt : ∀ p ∈ P', (p : ℝ) < D)
    {S T : Finset ℕ} (hS : S ∈ Q.powerset) (hT : T ∈ P'.powerset.filter (DMinus D)) :
    Squarefree (∏ p ∈ S ∪ T, p) ∧
      (∏ p ∈ S ∪ T, p) ∣ (∏ p ∈ Q ∪ P', p) ∧
      ((∏ p ∈ S ∪ T, p : ℕ) : ℝ) < (∏ q ∈ Q, (q : ℝ)) * D := by
  have hSsub : S ⊆ Q := Finset.mem_powerset.mp hS
  have hTmem := Finset.mem_filter.mp hT
  have hTsub : T ⊆ P' := Finset.mem_powerset.mp hTmem.1
  have hST_sub : S ∪ T ⊆ Q ∪ P' := Finset.union_subset_union hSsub hTsub
  have hST_prime : ∀ p ∈ S ∪ T, p.Prime := fun p hp => hprime p (hST_sub hp)
  have hsf : Squarefree (∏ p ∈ S ∪ T, p) := squarefree_finset_prod_of_prime hST_prime
  have hdvd : (∏ p ∈ S ∪ T, p) ∣ (∏ p ∈ Q ∪ P', p) :=
    Finset.prod_dvd_prod_of_subset _ _ _ hST_sub
  have hST_disj : Disjoint S T := Finset.disjoint_of_subset_left hSsub (Finset.disjoint_of_subset_right hTsub hdisj)
  have hprod_split : ((∏ p ∈ S ∪ T, p : ℕ) : ℝ) =
      (∏ q ∈ S, (q : ℝ)) * (∏ p ∈ T, (p : ℝ)) := by
    push_cast
    exact Finset.prod_union hST_disj
  have hS_le : (∏ q ∈ S, (q : ℝ)) ≤ ∏ q ∈ Q, (q : ℝ) := by
    refine Finset.prod_le_prod_of_subset_of_one_le₀ hSsub ?_ ?_
    · intro q hq
      exact_mod_cast (hprime q (Finset.mem_union_left P' (hSsub hq))).pos.le
    · intro q hq _
      have := (hprime q (Finset.mem_union_left P' hq)).one_lt
      exact_mod_cast this.le
  have hS_pos : 0 < ∏ q ∈ S, (q : ℝ) := by
    refine Finset.prod_pos fun q hq => ?_
    exact_mod_cast (hprime q (Finset.mem_union_left P' (hSsub hq))).pos
  have hT_lt : (∏ p ∈ T, (p : ℝ)) < D :=
    DMinus_prod_lt D T hD hTmem.2 (fun _ p hp => hP'_lt p (hTsub hp))
  have hprod_lt : ((∏ p ∈ S ∪ T, p : ℕ) : ℝ) < (∏ q ∈ Q, (q : ℝ)) * D := by
    rw [hprod_split]
    calc (∏ q ∈ S, (q : ℝ)) * (∏ p ∈ T, (p : ℝ))
        < (∏ q ∈ S, (q : ℝ)) * D := mul_lt_mul_of_pos_left hT_lt hS_pos
      _ ≤ (∏ q ∈ Q, (q : ℝ)) * D := mul_le_mul_of_nonneg_right hS_le (by linarith)
  exact ⟨hsf, hdvd, hprod_lt⟩

/-- Every modulus `∏ p ∈ S ∪ T, p` in `riRemPlus` is squarefree, divides `∏ p ∈ Q ∪ P', p`,
and is strictly less than `(∏ q ∈ Q, q) * D`. -/
theorem riRemPlus_modulus_bounds {Q P' : Finset ℕ} (hdisj : Disjoint Q P')
    (hprime : ∀ p ∈ Q ∪ P', p.Prime) {D : ℝ} (hD : 1 < D)
    {S T : Finset ℕ} (hS : S ∈ Q.powerset) (hT : T ∈ P'.powerset.filter (DPlus D)) :
    Squarefree (∏ p ∈ S ∪ T, p) ∧
      (∏ p ∈ S ∪ T, p) ∣ (∏ p ∈ Q ∪ P', p) ∧
      ((∏ p ∈ S ∪ T, p : ℕ) : ℝ) < (∏ q ∈ Q, (q : ℝ)) * D := by
  have hSsub : S ⊆ Q := Finset.mem_powerset.mp hS
  have hTmem := Finset.mem_filter.mp hT
  have hTsub : T ⊆ P' := Finset.mem_powerset.mp hTmem.1
  have hST_sub : S ∪ T ⊆ Q ∪ P' := Finset.union_subset_union hSsub hTsub
  have hST_prime : ∀ p ∈ S ∪ T, p.Prime := fun p hp => hprime p (hST_sub hp)
  have hsf : Squarefree (∏ p ∈ S ∪ T, p) := squarefree_finset_prod_of_prime hST_prime
  have hdvd : (∏ p ∈ S ∪ T, p) ∣ (∏ p ∈ Q ∪ P', p) :=
    Finset.prod_dvd_prod_of_subset _ _ _ hST_sub
  have hST_disj : Disjoint S T := Finset.disjoint_of_subset_left hSsub (Finset.disjoint_of_subset_right hTsub hdisj)
  have hprod_split : ((∏ p ∈ S ∪ T, p : ℕ) : ℝ) =
      (∏ q ∈ S, (q : ℝ)) * (∏ p ∈ T, (p : ℝ)) := by
    push_cast
    exact Finset.prod_union hST_disj
  have hS_le : (∏ q ∈ S, (q : ℝ)) ≤ ∏ q ∈ Q, (q : ℝ) := by
    refine Finset.prod_le_prod_of_subset_of_one_le₀ hSsub ?_ ?_
    · intro q hq
      exact_mod_cast (hprime q (Finset.mem_union_left P' (hSsub hq))).pos.le
    · intro q hq _
      have := (hprime q (Finset.mem_union_left P' hq)).one_lt
      exact_mod_cast this.le
  have hS_pos : 0 < ∏ q ∈ S, (q : ℝ) := by
    refine Finset.prod_pos fun q hq => ?_
    exact_mod_cast (hprime q (Finset.mem_union_left P' (hSsub hq))).pos
  have hT_lt : (∏ p ∈ T, (p : ℝ)) < D := DPlus_prod_lt D T hD hTmem.2
  have hprod_lt : ((∏ p ∈ S ∪ T, p : ℕ) : ℝ) < (∏ q ∈ Q, (q : ℝ)) * D := by
    rw [hprod_split]
    calc (∏ q ∈ S, (q : ℝ)) * (∏ p ∈ T, (p : ℝ))
        < (∏ q ∈ S, (q : ℝ)) * D := mul_lt_mul_of_pos_left hT_lt hS_pos
      _ ≤ (∏ q ∈ Q, (q : ℝ)) * D := mul_le_mul_of_nonneg_right hS_le (by linarith)
  exact ⟨hsf, hdvd, hprod_lt⟩

/-- **Finite-Terminating Linear Sieve Lower Bound** (in terms of `fHat` and `E_bjs`):
Unconditional finite-terminating lower bound combining `presieve_inclusion_exclusion`,
`rosser_iwaniec_pointwise_lower`, `ri_main_term_lower_eq`, `T_sum_eq_zero_of_prod_ge`,
and `T_sum_le_fHat_add_E_bjs` (supporting per-term `K_seq` and `u_seq`!). -/
theorem finite_fHat_lower_bound {I Q P' : Finset ℕ} (hdisj : Disjoint Q P')
    (a g : ℕ → ℝ) {z D : ℝ} (hz : 1 < z) (hDz : z ^ 2 ≤ D)
    (ha : ∀ n ∈ I, 0 ≤ a n)
    (hQ_V : 0 ≤ sieveV g Q)
    (hP' : ∀ p ∈ P', 2 ≤ p ∧ (p : ℝ) < z)
    (hg : ∀ p ∈ P', 0 ≤ g p ∧ g p ≤ 1)
    (hdvd : ∀ n ∈ I, ∀ S ⊆ Q, ∀ T ⊆ P', (∀ p ∈ S ∪ T, p ∣ n) ↔ (∏ p ∈ S ∪ T, p) ∣ n)
    (hmul : ∀ S ⊆ Q, ∀ T ⊆ P', g (∏ p ∈ S ∪ T, p) = (∏ q ∈ S, g q) * (∏ p ∈ T, g p))
    (K_even : ℕ) (hTerm : ∀ k, K_even < k → T_sum g (2 * k) D P' = 0)
    (K_seq : ℕ → ℝ) (u_seq : ℕ → ℝ)
    (hK_seq : ∀ k ∈ Finset.Icc 1 K_even, 1 ≤ K_seq (2 * k))
    (hu_seq : ∀ k ∈ Finset.Icc 1 K_even, 1 ≤ u_seq (2 * k) ∧ u_seq (2 * k) ≤ u_bjs (2 * k) D z)
    (hCond : ∀ k ∈ Finset.Icc 1 K_even, AllLevelsMertensCondFrom g P' (u_seq (2 * k)) (K_seq (2 * k))) :
    sieveV g (Q ∪ P') * sieveMass I a *
        ((1 - ∑ k ∈ Finset.Icc 1 K_even, fHat (2 * k) (Real.log D / Real.log z)) -
          ∑ k ∈ Finset.Icc 1 K_even, E_bjs (K_seq (2 * k)) (2 * k) (Real.log D / Real.log z)) -
        riRemMinus I a g Q P' D ≤
      sieveCount I a (Q ∪ P') := by
  have hP'_pos : ∀ p ∈ P', 1 ≤ p := fun p hp => by have := (hP' p hp).1; omega
  have hD_ge1 : 1 ≤ D := by nlinarith
  have hRI := presieve_rosser_iwaniec_lower I Q P' hdisj a g D ha hP'_pos hD_ge1 hdvd hmul
  have hT_split :
      ∑ k ∈ Finset.Icc 1 P'.card, T_sum g (2 * k) D P' =
        ∑ k ∈ Finset.Icc 1 K_even, T_sum g (2 * k) D P' := by
    rcases le_or_gt K_even P'.card with hKP | hPK
    · have hsub : Finset.Icc 1 K_even ⊆ Finset.Icc 1 P'.card :=
        Finset.Icc_subset_Icc_right hKP
      rw [← Finset.sum_subset hsub]
      intro k hk hnk
      rw [Finset.mem_Icc] at hk hnk
      exact hTerm k (by omega)
    · have hsub : Finset.Icc 1 P'.card ⊆ Finset.Icc 1 K_even :=
        Finset.Icc_subset_Icc_right hPK.le
      rw [Finset.sum_subset hsub]
      intro k hk hnk
      rw [Finset.mem_Icc] at hk hnk
      exact T_sum_eq_zero_of_card_lt (by omega)
  have hT_ub :
      ∑ k ∈ Finset.Icc 1 K_even, T_sum g (2 * k) D P' ≤
        sieveV g P' *
          (∑ k ∈ Finset.Icc 1 K_even, fHat (2 * k) (Real.log D / Real.log z) +
            ∑ k ∈ Finset.Icc 1 K_even, E_bjs (K_seq (2 * k)) (2 * k) (Real.log D / Real.log z)) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk => ?_
    have hk_ge1 : 1 ≤ 2 * k := by have := (Finset.mem_Icc.mp hk).1; omega
    have hev : (2 * k) % 2 = 0 := by omega
    have hDz' : if (2 * k) % 2 = 0 then z ^ 2 ≤ D else z ≤ D := by simp [hev, hDz]
    exact T_sum_le_fHat_add_E_bjs_of_lower_bound hk_ge1 hz hDz' hP' hg
      (hK_seq k hk) (hu_seq k hk).1 (hu_seq k hk).2 (hCond k hk)
  have hmass_nn : 0 ≤ sieveMass I a := Finset.sum_nonneg ha
  have hVP'_nn : 0 ≤ sieveV g P' := sieveV_nonneg fun p hp => (hg p hp).2
  have heuler : sieveV g (Q ∪ P') = sieveV g Q * sieveV g P' := by
    unfold sieveV
    exact Finset.prod_union hdisj
  have hmain_le :
      sieveV g (Q ∪ P') * sieveMass I a *
          ((1 - ∑ k ∈ Finset.Icc 1 K_even, fHat (2 * k) (Real.log D / Real.log z)) -
            ∑ k ∈ Finset.Icc 1 K_even, E_bjs (K_seq (2 * k)) (2 * k) (Real.log D / Real.log z)) ≤
        sieveV g Q * (sieveV g P' - ∑ k ∈ Finset.Icc 1 P'.card, T_sum g (2 * k) D P') * sieveMass I a := by
    rw [heuler, hT_split]
    have h1 : sieveV g P' *
        ((1 - ∑ k ∈ Finset.Icc 1 K_even, fHat (2 * k) (Real.log D / Real.log z)) -
          ∑ k ∈ Finset.Icc 1 K_even, E_bjs (K_seq (2 * k)) (2 * k) (Real.log D / Real.log z)) ≤
        sieveV g P' - ∑ k ∈ Finset.Icc 1 K_even, T_sum g (2 * k) D P' := by
      linarith
    have h2 : sieveV g Q * (sieveV g P' *
        ((1 - ∑ k ∈ Finset.Icc 1 K_even, fHat (2 * k) (Real.log D / Real.log z)) -
          ∑ k ∈ Finset.Icc 1 K_even, E_bjs (K_seq (2 * k)) (2 * k) (Real.log D / Real.log z))) ≤
        sieveV g Q * (sieveV g P' - ∑ k ∈ Finset.Icc 1 K_even, T_sum g (2 * k) D P') :=
      mul_le_mul_of_nonneg_left h1 hQ_V
    have h3 := mul_le_mul_of_nonneg_right h2 hmass_nn
    linarith
  linarith

/-- **Finite-Terminating Linear Sieve Upper Bound** (in terms of `fHat` and `E_bjs`):
Unconditional finite-terminating upper bound combining `presieve_inclusion_exclusion`,
`rosser_iwaniec_pointwise_upper`, `ri_main_term_upper_eq`, `T_sum_eq_zero_of_prod_ge`,
and `T_sum_le_fHat_add_E_bjs`. -/
theorem finite_fHat_upper_bound {I Q P' : Finset ℕ} (hdisj : Disjoint Q P')
    (a g : ℕ → ℝ) {z D : ℝ} (hz : 1 < z) (hDz : z ≤ D)
    (ha : ∀ n ∈ I, 0 ≤ a n)
    (hQ_V : 0 ≤ sieveV g Q)
    (hP' : ∀ p ∈ P', 2 ≤ p ∧ (p : ℝ) < z)
    (hg : ∀ p ∈ P', 0 ≤ g p ∧ g p ≤ 1)
    (hdvd : ∀ n ∈ I, ∀ S ⊆ Q, ∀ T ⊆ P', (∀ p ∈ S ∪ T, p ∣ n) ↔ (∏ p ∈ S ∪ T, p) ∣ n)
    (hmul : ∀ S ⊆ Q, ∀ T ⊆ P', g (∏ p ∈ S ∪ T, p) = (∏ q ∈ S, g q) * (∏ p ∈ T, g p))
    (K_odd : ℕ) (hTerm : ∀ k, K_odd ≤ k → T_sum g (2 * k + 1) D P' = 0)
    (K_seq : ℕ → ℝ) (u_seq : ℕ → ℝ)
    (hK_seq : ∀ k ∈ Finset.range K_odd, 1 ≤ K_seq (2 * k + 1))
    (hu_seq : ∀ k ∈ Finset.range K_odd, 1 ≤ u_seq (2 * k + 1) ∧ u_seq (2 * k + 1) ≤ u_bjs (2 * k + 1) D z)
    (hCond : ∀ k ∈ Finset.range K_odd, AllLevelsMertensCondFrom g P' (u_seq (2 * k + 1)) (K_seq (2 * k + 1))) :
    sieveCount I a (Q ∪ P') ≤
      sieveV g (Q ∪ P') * sieveMass I a *
        ((1 + ∑ k ∈ Finset.range K_odd, fHat (2 * k + 1) (Real.log D / Real.log z)) +
          ∑ k ∈ Finset.range K_odd, E_bjs (K_seq (2 * k + 1)) (2 * k + 1) (Real.log D / Real.log z)) +
        riRemPlus I a g Q P' D := by
  have hP'_pos : ∀ p ∈ P', 1 ≤ p := fun p hp => by have := (hP' p hp).1; omega
  have hD_ge1 : 1 ≤ D := (lt_of_lt_of_le hz hDz).le
  have hRI := presieve_rosser_iwaniec_upper I Q P' hdisj a g D ha hP'_pos hD_ge1 hdvd hmul
  have hT_Icc_eq :
      ∑ k ∈ Finset.Icc 1 P'.card, T_sum g (2 * k - 1) D P' =
        ∑ k ∈ Finset.range P'.card, T_sum g (2 * k + 1) D P' := by
    refine Finset.sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
    · intro k hk; rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
    · intro k₁ hk₁ k₂ hk₂ heq; rw [Finset.mem_Icc] at hk₁ hk₂; omega
    · intro k hk; rw [Finset.mem_range] at hk
      refine ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro k hk; rw [Finset.mem_Icc] at hk
      congr 1; omega
  have hT_split :
      ∑ k ∈ Finset.range P'.card, T_sum g (2 * k + 1) D P' =
        ∑ k ∈ Finset.range K_odd, T_sum g (2 * k + 1) D P' := by
    rcases le_or_gt K_odd P'.card with hKP | hPK
    · have hsub : Finset.range K_odd ⊆ Finset.range P'.card := Finset.range_mono hKP
      rw [← Finset.sum_subset hsub]
      intro k hk hnk
      rw [Finset.mem_range] at hk hnk
      exact hTerm k (by omega)
    · have hsub : Finset.range P'.card ⊆ Finset.range K_odd := Finset.range_mono hPK.le
      rw [Finset.sum_subset hsub]
      intro k hk hnk
      rw [Finset.mem_range] at hk hnk
      exact T_sum_eq_zero_of_card_lt (by omega)
  have hT_ub :
      ∑ k ∈ Finset.range K_odd, T_sum g (2 * k + 1) D P' ≤
        sieveV g P' *
          (∑ k ∈ Finset.range K_odd, fHat (2 * k + 1) (Real.log D / Real.log z) +
            ∑ k ∈ Finset.range K_odd, E_bjs (K_seq (2 * k + 1)) (2 * k + 1) (Real.log D / Real.log z)) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk => ?_
    have hk_ge1 : 1 ≤ 2 * k + 1 := by omega
    have hodd : (2 * k + 1) % 2 ≠ 0 := by omega
    have hDz' : if (2 * k + 1) % 2 = 0 then z ^ 2 ≤ D else z ≤ D := by
      simp only [hodd, ↓reduceIte]; exact hDz
    exact T_sum_le_fHat_add_E_bjs_of_lower_bound hk_ge1 hz hDz' hP' hg
      (hK_seq k hk) (hu_seq k hk).1 (hu_seq k hk).2 (hCond k hk)
  have hmass_nn : 0 ≤ sieveMass I a := Finset.sum_nonneg ha
  have heuler : sieveV g (Q ∪ P') = sieveV g Q * sieveV g P' := by
    unfold sieveV
    exact Finset.prod_union hdisj
  have hmain_le :
      sieveV g Q * (sieveV g P' + ∑ k ∈ Finset.Icc 1 P'.card, T_sum g (2 * k - 1) D P') * sieveMass I a ≤
        sieveV g (Q ∪ P') * sieveMass I a *
          ((1 + ∑ k ∈ Finset.range K_odd, fHat (2 * k + 1) (Real.log D / Real.log z)) +
            ∑ k ∈ Finset.range K_odd, E_bjs (K_seq (2 * k + 1)) (2 * k + 1) (Real.log D / Real.log z)) := by
    rw [heuler, hT_Icc_eq, hT_split]
    have h1 : sieveV g P' + ∑ k ∈ Finset.range K_odd, T_sum g (2 * k + 1) D P' ≤
        sieveV g P' *
          ((1 + ∑ k ∈ Finset.range K_odd, fHat (2 * k + 1) (Real.log D / Real.log z)) +
            ∑ k ∈ Finset.range K_odd, E_bjs (K_seq (2 * k + 1)) (2 * k + 1) (Real.log D / Real.log z)) := by
      linarith
    have h2 := mul_le_mul_of_nonneg_left h1 hQ_V
    have h3 := mul_le_mul_of_nonneg_right h2 hmass_nn
    linarith
  linarith

/-- Comparison between finite `fHat` sums and `buchstabf cBuchstab s` given the Buchstab series identity. -/
theorem buchstabf_le_one_sub_sum_fHat_of_hasSum {c s : ℝ} {K_even : ℕ}
    (hsum : HasSum (fun k : ℕ => fHat (2 * (k + 1)) s) (1 - buchstabf c s)) :
    buchstabf c s ≤ 1 - ∑ k ∈ Finset.Icc 1 K_even, fHat (2 * k) s := by
  have hpart : ∑ k ∈ Finset.range K_even, fHat (2 * (k + 1)) s ≤ 1 - buchstabf c s :=
    hsum.summable.sum_le_tsum (Finset.range K_even) (fun k _ => fHat_nonneg _ _) |>.trans_eq hsum.tsum_eq
  have hrew : ∑ k ∈ Finset.Icc 1 K_even, fHat (2 * k) s =
      ∑ k ∈ Finset.range K_even, fHat (2 * (k + 1)) s := by
    refine Finset.sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
    · intro k hk; rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
    · intro k₁ hk₁ k₂ hk₂ heq; rw [Finset.mem_Icc] at hk₁ hk₂; omega
    · intro k hk; rw [Finset.mem_range] at hk
      refine ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro k hk; rw [Finset.mem_Icc] at hk; congr 1; omega
  linarith

/-- Comparison between finite `fHat` sums and `buchstabF cBuchstab s` given the Buchstab series identity. -/
theorem one_add_sum_fHat_le_buchstabF_of_hasSum {c s : ℝ} {K_odd : ℕ}
    (hsum : HasSum (fun k : ℕ => fHat (2 * k + 1) s) (buchstabF c s - 1)) :
    1 + ∑ k ∈ Finset.range K_odd, fHat (2 * k + 1) s ≤ buchstabF c s := by
  have hpart : ∑ k ∈ Finset.range K_odd, fHat (2 * k + 1) s ≤ buchstabF c s - 1 :=
    hsum.summable.sum_le_tsum (Finset.range K_odd) (fun k _ => fHat_nonneg _ _) |>.trans_eq hsum.tsum_eq
  linarith

/-- **Finite-Terminating Buchstab Linear Sieve Lower Bound**:
Bridges `finite_fHat_lower_bound` with `buchstabf cBuchstab s` whenever
`buchstabf cBuchstab s ≤ 1 - ∑_{k=1}^{K_even} fHat (2k) s` (for instance from the
Nathanson/Jurkat–Richert series identity `buchstabf_le_one_sub_sum_fHat_of_hasSum`). -/
theorem finite_buchstab_lower_bound {I Q P' : Finset ℕ} (hdisj : Disjoint Q P')
    (a g : ℕ → ℝ) {z D : ℝ} (hz : 1 < z) (hDz : z ^ 2 ≤ D)
    (ha : ∀ n ∈ I, 0 ≤ a n)
    (hQ_V : 0 ≤ sieveV g Q)
    (hP' : ∀ p ∈ P', 2 ≤ p ∧ (p : ℝ) < z)
    (hg : ∀ p ∈ P', 0 ≤ g p ∧ g p ≤ 1)
    (hdvd : ∀ n ∈ I, ∀ S ⊆ Q, ∀ T ⊆ P', (∀ p ∈ S ∪ T, p ∣ n) ↔ (∏ p ∈ S ∪ T, p) ∣ n)
    (hmul : ∀ S ⊆ Q, ∀ T ⊆ P', g (∏ p ∈ S ∪ T, p) = (∏ q ∈ S, g q) * (∏ p ∈ T, g p))
    (K_even : ℕ) (hTerm : ∀ k, K_even < k → T_sum g (2 * k) D P' = 0)
    (K_seq : ℕ → ℝ) (u_seq : ℕ → ℝ)
    (hK_seq : ∀ k ∈ Finset.Icc 1 K_even, 1 ≤ K_seq (2 * k))
    (hu_seq : ∀ k ∈ Finset.Icc 1 K_even, 1 ≤ u_seq (2 * k) ∧ u_seq (2 * k) ≤ u_bjs (2 * k) D z)
    (hCond : ∀ k ∈ Finset.Icc 1 K_even, AllLevelsMertensCondFrom g P' (u_seq (2 * k)) (K_seq (2 * k)))
    (hf_bridge : buchstabf cBuchstab (Real.log D / Real.log z) ≤
      1 - ∑ k ∈ Finset.Icc 1 K_even, fHat (2 * k) (Real.log D / Real.log z)) :
    sieveV g (Q ∪ P') * sieveMass I a *
        (buchstabf cBuchstab (Real.log D / Real.log z) -
          ∑ k ∈ Finset.Icc 1 K_even, E_bjs (K_seq (2 * k)) (2 * k) (Real.log D / Real.log z)) -
        riRemMinus I a g Q P' D ≤
      sieveCount I a (Q ∪ P') := by
  have hbase := finite_fHat_lower_bound hdisj a g hz hDz ha hQ_V hP' hg hdvd hmul K_even hTerm
    K_seq u_seq hK_seq hu_seq hCond
  have hV_nn : 0 ≤ sieveV g (Q ∪ P') := by
    rw [show sieveV g (Q ∪ P') = sieveV g Q * sieveV g P' by
      unfold sieveV; exact Finset.prod_union hdisj]
    exact mul_nonneg hQ_V (sieveV_nonneg fun p hp => (hg p hp).2)
  have hmass_nn : 0 ≤ sieveMass I a := Finset.sum_nonneg ha
  have h1 : buchstabf cBuchstab (Real.log D / Real.log z) -
        ∑ k ∈ Finset.Icc 1 K_even, E_bjs (K_seq (2 * k)) (2 * k) (Real.log D / Real.log z) ≤
      (1 - ∑ k ∈ Finset.Icc 1 K_even, fHat (2 * k) (Real.log D / Real.log z)) -
        ∑ k ∈ Finset.Icc 1 K_even, E_bjs (K_seq (2 * k)) (2 * k) (Real.log D / Real.log z) := by
    linarith
  have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hV_nn hmass_nn)
  linarith

/-- **Finite-Terminating Buchstab Linear Sieve Upper Bound**:
Bridges `finite_fHat_upper_bound` with `buchstabF cBuchstab s` whenever
`1 + ∑_{k=0}^{K_odd-1} fHat (2k+1) s ≤ buchstabF cBuchstab s` (for instance from the
Nathanson/Jurkat–Richert series identity `one_add_sum_fHat_le_buchstabF_of_hasSum`). -/
theorem finite_buchstab_upper_bound {I Q P' : Finset ℕ} (hdisj : Disjoint Q P')
    (a g : ℕ → ℝ) {z D : ℝ} (hz : 1 < z) (hDz : z ≤ D)
    (ha : ∀ n ∈ I, 0 ≤ a n)
    (hQ_V : 0 ≤ sieveV g Q)
    (hP' : ∀ p ∈ P', 2 ≤ p ∧ (p : ℝ) < z)
    (hg : ∀ p ∈ P', 0 ≤ g p ∧ g p ≤ 1)
    (hdvd : ∀ n ∈ I, ∀ S ⊆ Q, ∀ T ⊆ P', (∀ p ∈ S ∪ T, p ∣ n) ↔ (∏ p ∈ S ∪ T, p) ∣ n)
    (hmul : ∀ S ⊆ Q, ∀ T ⊆ P', g (∏ p ∈ S ∪ T, p) = (∏ q ∈ S, g q) * (∏ p ∈ T, g p))
    (K_odd : ℕ) (hTerm : ∀ k, K_odd ≤ k → T_sum g (2 * k + 1) D P' = 0)
    (K_seq : ℕ → ℝ) (u_seq : ℕ → ℝ)
    (hK_seq : ∀ k ∈ Finset.range K_odd, 1 ≤ K_seq (2 * k + 1))
    (hu_seq : ∀ k ∈ Finset.range K_odd, 1 ≤ u_seq (2 * k + 1) ∧ u_seq (2 * k + 1) ≤ u_bjs (2 * k + 1) D z)
    (hCond : ∀ k ∈ Finset.range K_odd, AllLevelsMertensCondFrom g P' (u_seq (2 * k + 1)) (K_seq (2 * k + 1)))
    (hF_bridge : 1 + ∑ k ∈ Finset.range K_odd, fHat (2 * k + 1) (Real.log D / Real.log z) ≤
      buchstabF cBuchstab (Real.log D / Real.log z)) :
    sieveCount I a (Q ∪ P') ≤
      sieveV g (Q ∪ P') * sieveMass I a *
        (buchstabF cBuchstab (Real.log D / Real.log z) +
          ∑ k ∈ Finset.range K_odd, E_bjs (K_seq (2 * k + 1)) (2 * k + 1) (Real.log D / Real.log z)) +
        riRemPlus I a g Q P' D := by
  have hbase := finite_fHat_upper_bound hdisj a g hz hDz ha hQ_V hP' hg hdvd hmul K_odd hTerm
    K_seq u_seq hK_seq hu_seq hCond
  have hV_nn : 0 ≤ sieveV g (Q ∪ P') := by
    rw [show sieveV g (Q ∪ P') = sieveV g Q * sieveV g P' by
      unfold sieveV; exact Finset.prod_union hdisj]
    exact mul_nonneg hQ_V (sieveV_nonneg fun p hp => (hg p hp).2)
  have hmass_nn : 0 ≤ sieveMass I a := Finset.sum_nonneg ha
  have h1 : (1 + ∑ k ∈ Finset.range K_odd, fHat (2 * k + 1) (Real.log D / Real.log z)) +
        ∑ k ∈ Finset.range K_odd, E_bjs (K_seq (2 * k + 1)) (2 * k + 1) (Real.log D / Real.log z) ≤
      buchstabF cBuchstab (Real.log D / Real.log z) +
        ∑ k ∈ Finset.range K_odd, E_bjs (K_seq (2 * k + 1)) (2 * k + 1) (Real.log D / Real.log z) := by
    linarith
  have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hV_nn hmass_nn)
  linarith

end

end BuchstabSwitching
end SphMS

namespace SphMS
namespace BuchstabSwitching

open MeasureTheory intervalIntegral Set Filter

noncomputable section

/-! ### 1. Numerical Exponential Enclosures and `E₁(3)` Upper Bound -/

section ExpEnclosures

theorem exp_one_gt_d9' : (27182818283 / 10000000000 : ℝ) < Real.exp 1 := by
  linarith [Real.exp_one_gt_d9]

theorem exp_one_lt_d9' : Real.exp 1 < (27182818286 / 10000000000 : ℝ) := by
  linarith [Real.exp_one_lt_d9]

theorem exp_neg_one_gt : (10000000000 / 27182818286 : ℝ) < Real.exp (-1) := by
  rw [Real.exp_neg, ← one_div]
  have h1 : Real.exp 1 < (27182818286 / 10000000000 : ℝ) := exp_one_lt_d9'
  have h2 := one_div_lt_one_div_of_lt (Real.exp_pos 1) h1
  linarith

theorem exp_neg_one_lt : Real.exp (-1) < (10000000000 / 27182818283 : ℝ) := by
  rw [Real.exp_neg, ← one_div]
  have h1 : (27182818283 / 10000000000 : ℝ) < Real.exp 1 := exp_one_gt_d9'
  have h2 := one_div_lt_one_div_of_lt (by norm_num) h1
  linarith

theorem exp_neg_nat_eq (k : ℕ) : Real.exp (-(k : ℝ)) = (Real.exp (-1)) ^ k := by
  rw [← Real.exp_nat_mul]
  congr 1
  ring

theorem exp_one_fifth_gt : (12214027 / 10000000 : ℝ) < Real.exp (1 / 5 : ℝ) := by
  have hpow : ((12214027 / 10000000 : ℝ) ^ 5) < (Real.exp (1 / 5 : ℝ)) ^ 5 := by
    rw [← Real.exp_nat_mul]
    norm_num
    linarith [exp_one_gt_d9']
  exact lt_of_pow_lt_pow_left₀ 5 (Real.exp_pos _).le hpow

theorem exp_one_fifth_lt : Real.exp (1 / 5 : ℝ) < (12214028 / 10000000 : ℝ) := by
  have hpow : (Real.exp (1 / 5 : ℝ)) ^ 5 < (12214028 / 10000000 : ℝ) ^ 5 := by
    rw [← Real.exp_nat_mul]
    norm_num
    linarith [exp_one_lt_d9']
  exact lt_of_pow_lt_pow_left₀ 5 (by norm_num) hpow

theorem exp_two_fifths_lt : Real.exp (2 / 5 : ℝ) < (12214028 / 10000000 : ℝ) ^ 2 := by
  have h : Real.exp (2 / 5 : ℝ) = (Real.exp (1 / 5 : ℝ)) ^ 2 := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [h]
  exact pow_lt_pow_left₀ exp_one_fifth_lt (Real.exp_pos _).le (by norm_num)

theorem exp_three_fifths_lt : Real.exp (3 / 5 : ℝ) < (12214028 / 10000000 : ℝ) ^ 3 := by
  have h : Real.exp (3 / 5 : ℝ) = (Real.exp (1 / 5 : ℝ)) ^ 3 := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [h]
  exact pow_lt_pow_left₀ exp_one_fifth_lt (Real.exp_pos _).le (by norm_num)

theorem exp_four_fifths_lt : Real.exp (4 / 5 : ℝ) < (12214028 / 10000000 : ℝ) ^ 4 := by
  have h : Real.exp (4 / 5 : ℝ) = (Real.exp (1 / 5 : ℝ)) ^ 4 := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [h]
  exact pow_lt_pow_left₀ exp_one_fifth_lt (Real.exp_pos _).le (by norm_num)

theorem log_two_lt_seven_tenths : Real.log 2 < (7 / 10 : ℝ) := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have hpow : (2 : ℝ) ^ 10 < (Real.exp (7 / 10 : ℝ)) ^ 10 := by
    rw [← Real.exp_nat_mul]
    have h1 : (2.7 : ℝ) < Real.exp 1 := by linarith [exp_one_gt_d9']
    have h7 : (2.7 : ℝ) ^ 7 < (Real.exp 1) ^ 7 := pow_lt_pow_left₀ h1 (by norm_num) (by norm_num)
    rw [← Real.exp_nat_mul] at h7
    norm_num at h7 ⊢
    linarith
  exact lt_of_pow_lt_pow_left₀ 10 (Real.exp_pos _).le hpow

theorem log_three_lt_eleven_tenths : Real.log 3 < (11 / 10 : ℝ) := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have hpow : (3 : ℝ) ^ 10 < (Real.exp (11 / 10 : ℝ)) ^ 10 := by
    rw [← Real.exp_nat_mul]
    have h1 : (2.718 : ℝ) < Real.exp 1 := by linarith [exp_one_gt_d9']
    have h11 : (2.718 : ℝ) ^ 11 < (Real.exp 1) ^ 11 := pow_lt_pow_left₀ h1 (by norm_num) (by norm_num)
    rw [← Real.exp_nat_mul] at h11
    norm_num at h11 ⊢
    linarith
  exact lt_of_pow_lt_pow_left₀ 10 (Real.exp_pos _).le hpow

/-- Antiderivative of `(x - m)^j * exp (-x)`. -/
def expPowAntideriv (m : ℝ) : ℕ → ℝ → ℝ
  | 0, x => -Real.exp (-x)
  | j + 1, x => -(x - m) ^ (j + 1) * Real.exp (-x) + ((j : ℝ) + 1) * expPowAntideriv m j x

theorem hasDerivAt_expPowAntideriv (m : ℝ) :
    ∀ (j : ℕ) (t : ℝ), HasDerivAt (expPowAntideriv m j) ((t - m) ^ j * Real.exp (-t)) t := by
  intro j
  induction j with
  | zero =>
    intro t
    have hneg : HasDerivAt (fun x : ℝ => -x) (-1) t := (hasDerivAt_id t).neg
    have h1 : HasDerivAt (fun x : ℝ => -Real.exp (-x)) (Real.exp (-t)) t := by
      refine (hneg.exp.neg).congr_deriv ?_ |>.congr_of_eventuallyEq (Eventually.of_forall fun x => rfl)
      ring
    simpa [expPowAntideriv] using h1
  | succ j ih =>
    intro t
    have hsub : HasDerivAt (fun x : ℝ => x - m) 1 t := by
      refine ((hasDerivAt_id t).sub_const m).congr_of_eventuallyEq (Eventually.of_forall fun x => rfl)
    have hpow := hsub.pow (j + 1)
    simp only [Nat.cast_add, Nat.cast_one] at hpow
    have hpoly : HasDerivAt (fun x : ℝ => -(x - m) ^ (j + 1)) (-(((j : ℝ) + 1) * (t - m) ^ j * 1)) t :=
      hpow.neg
    have hneg : HasDerivAt (fun x : ℝ => -x) (-1) t := (hasDerivAt_id t).neg
    have hexp : HasDerivAt (fun x : ℝ => Real.exp (-x)) (Real.exp (-t) * (-1)) t := hneg.exp
    have hmul := hpoly.mul hexp
    have hterm := hmul.add ((ih t).const_mul ((j : ℝ) + 1))
    refine hterm.congr_deriv ?_ |>.congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
    · ring
    · simp [expPowAntideriv]

theorem integral_sub_pow_mul_exp_neg (m a b : ℝ) (j : ℕ) :
    ∫ x in a..b, (x - m) ^ j * Real.exp (-x) =
      expPowAntideriv m j b - expPowAntideriv m j a := by
  have hderiv : ∀ t ∈ uIcc a b,
      HasDerivAt (expPowAntideriv m j) ((t - m) ^ j * Real.exp (-t)) t :=
    fun t _ => hasDerivAt_expPowAntideriv m j t
  have hint : IntervalIntegrable (fun x => (x - m) ^ j * Real.exp (-x)) volume a b :=
    (((continuous_id.sub continuous_const).pow j).mul
      (Real.continuous_exp.comp continuous_neg)).intervalIntegrable a b
  exact integral_eq_sub_of_hasDerivAt hderiv hint

/-- Shifted-by-`e²` antiderivative helper: `exp 2 * (expPowAntideriv m j b - expPowAntideriv m j a)`.
Evaluated on `x ↦ Real.exp 2 * expPowAntideriv m j x` for integer `a, b`. -/
theorem inv_eq_taylor4_add_rem {x m : ℝ} (hx : x ≠ 0) (hm : m ≠ 0) :
    1 / x = 1 / m - (x - m) / m ^ 2 + (x - m) ^ 2 / m ^ 3 - (x - m) ^ 3 / m ^ 4 +
      (x - m) ^ 4 / (m ^ 4 * x) := by
  field_simp
  ring

theorem integral_exp_neg_div_le_taylor4 {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ x in a..b, Real.exp (-x) / x ≤
      let m := (a + b) / 2
      (1 / m) * (expPowAntideriv m 0 b - expPowAntideriv m 0 a) -
        (1 / m ^ 2) * (expPowAntideriv m 1 b - expPowAntideriv m 1 a) +
        (1 / m ^ 3) * (expPowAntideriv m 2 b - expPowAntideriv m 2 a) -
        (1 / m ^ 4) * (expPowAntideriv m 3 b - expPowAntideriv m 3 a) +
        (1 / (m ^ 4 * a)) * (expPowAntideriv m 4 b - expPowAntideriv m 4 a) := by
  set m : ℝ := (a + b) / 2
  have hm : 0 < m := by dsimp [m]; linarith
  let ub : ℝ → ℝ := fun x =>
    ((1 / m) * (x - m) ^ 0 - (1 / m ^ 2) * (x - m) ^ 1 + (1 / m ^ 3) * (x - m) ^ 2 -
      (1 / m ^ 4) * (x - m) ^ 3 + (1 / (m ^ 4 * a)) * (x - m) ^ 4) * Real.exp (-x)
  have hc1 : IntervalIntegrable (fun x => Real.exp (-x) / x) volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hab]
    exact (Real.continuous_exp.comp continuous_neg).continuousOn.div continuousOn_id
      fun x hx => ne_of_gt (lt_of_lt_of_le ha hx.1)
  have hc2 : IntervalIntegrable ub volume a b := by
    refine Continuous.intervalIntegrable ?_ _ _
    dsimp [ub]
    fun_prop
  have hmono : ∫ x in a..b, Real.exp (-x) / x ≤ ∫ x in a..b, ub x := by
    refine intervalIntegral.integral_mono_on hab hc1 hc2 fun x hx => ?_
    have hx_pos : 0 < x := lt_of_lt_of_le ha hx.1
    have hid := inv_eq_taylor4_add_rem hx_pos.ne' hm.ne'
    have hrem : (x - m) ^ 4 / (m ^ 4 * x) ≤ (x - m) ^ 4 / (m ^ 4 * a) := by
      have h4 : 0 ≤ (x - m) ^ 4 := by positivity
      exact div_le_div_of_nonneg_left h4 (by positivity) (mul_le_mul_of_nonneg_left hx.1 (by positivity))
    have hinv_le : 1 / x ≤ 1 / m - (x - m) / m ^ 2 + (x - m) ^ 2 / m ^ 3 - (x - m) ^ 3 / m ^ 4 +
        (x - m) ^ 4 / (m ^ 4 * a) := by linarith
    have hexp_nn : 0 ≤ Real.exp (-x) := (Real.exp_pos _).le
    calc Real.exp (-x) / x
        = (1 / x) * Real.exp (-x) := by ring
      _ ≤ (1 / m - (x - m) / m ^ 2 + (x - m) ^ 2 / m ^ 3 - (x - m) ^ 3 / m ^ 4 +
            (x - m) ^ 4 / (m ^ 4 * a)) * Real.exp (-x) :=
          mul_le_mul_of_nonneg_right hinv_le hexp_nn
      _ = ub x := by dsimp [ub]; ring
  have hint_j : ∀ j : ℕ, IntervalIntegrable (fun x => (x - m) ^ j * Real.exp (-x)) volume a b :=
    fun j => (((continuous_id.sub continuous_const).pow j).mul
      (Real.continuous_exp.comp continuous_neg)).intervalIntegrable a b
  have hub_eq : ∫ x in a..b, ub x =
      (1 / m) * (expPowAntideriv m 0 b - expPowAntideriv m 0 a) -
        (1 / m ^ 2) * (expPowAntideriv m 1 b - expPowAntideriv m 1 a) +
        (1 / m ^ 3) * (expPowAntideriv m 2 b - expPowAntideriv m 2 a) -
        (1 / m ^ 4) * (expPowAntideriv m 3 b - expPowAntideriv m 3 a) +
        (1 / (m ^ 4 * a)) * (expPowAntideriv m 4 b - expPowAntideriv m 4 a) := by
    have hsplit : ub = fun x =>
        (1 / m) * ((x - m) ^ 0 * Real.exp (-x)) +
        (-(1 / m ^ 2) * ((x - m) ^ 1 * Real.exp (-x))) +
        (1 / m ^ 3) * ((x - m) ^ 2 * Real.exp (-x)) +
        (-(1 / m ^ 4) * ((x - m) ^ 3 * Real.exp (-x))) +
        (1 / (m ^ 4 * a)) * ((x - m) ^ 4 * Real.exp (-x)) := by
      ext x; dsimp [ub]; ring
    rw [hsplit]
    rw [intervalIntegral.integral_add ((hint_j 0).const_mul _ |>.add ((hint_j 1).const_mul _) |>.add
        ((hint_j 2).const_mul _) |>.add ((hint_j 3).const_mul _)) ((hint_j 4).const_mul _),
      intervalIntegral.integral_add ((hint_j 0).const_mul _ |>.add ((hint_j 1).const_mul _) |>.add
        ((hint_j 2).const_mul _)) ((hint_j 3).const_mul _),
      intervalIntegral.integral_add ((hint_j 0).const_mul _ |>.add ((hint_j 1).const_mul _))
        ((hint_j 2).const_mul _),
      intervalIntegral.integral_add ((hint_j 0).const_mul _) ((hint_j 1).const_mul _)]
    simp_rw [intervalIntegral.integral_const_mul, integral_sub_pow_mul_exp_neg]
    ring
  linarith

theorem integral_exp_neg_div_tail_le {a M : ℝ} (ha : 0 < a) (haM : a ≤ M) :
    ∫ x in a..M, Real.exp (-x) / x ≤ (1 / a) * Real.exp (-a) := by
  have hc1 : IntervalIntegrable (fun x => Real.exp (-x) / x) volume a M := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le haM]
    exact (Real.continuous_exp.comp continuous_neg).continuousOn.div continuousOn_id
      fun x hx => ne_of_gt (lt_of_lt_of_le ha hx.1)
  have hc2 : IntervalIntegrable (fun x => (1 / a) * Real.exp (-x)) volume a M :=
    (continuous_const.mul (Real.continuous_exp.comp continuous_neg)).intervalIntegrable a M
  have h1 : ∫ x in a..M, Real.exp (-x) / x ≤ ∫ x in a..M, (1 / a) * Real.exp (-x) := by
    refine intervalIntegral.integral_mono_on haM hc1 hc2 fun x hx => ?_
    have hx_pos : 0 < x := lt_of_lt_of_le ha hx.1
    rw [show Real.exp (-x) / x = (1 / x) * Real.exp (-x) by ring]
    exact mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le ha hx.1) (Real.exp_pos _).le
  have h2 : ∫ x in a..M, (1 / a) * Real.exp (-x) = (1 / a) * (Real.exp (-a) - Real.exp (-M)) := by
    rw [intervalIntegral.integral_const_mul]
    have hd : ∀ t ∈ uIcc a M, HasDerivAt (fun x : ℝ => -Real.exp (-x)) (Real.exp (-t)) t := by
      intro t _
      have hneg : HasDerivAt (fun x : ℝ => -x) (-1) t := (hasDerivAt_id t).neg
      convert hneg.exp.neg using 1
      ring
    have hci : IntervalIntegrable (fun x => Real.exp (-x)) volume a M :=
      (Real.continuous_exp.comp continuous_neg).intervalIntegrable a M
    rw [integral_eq_sub_of_hasDerivAt hd hci]
    ring
  have h3 : (1 / a) * (Real.exp (-a) - Real.exp (-M)) ≤ (1 / a) * Real.exp (-a) := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    linarith [Real.exp_pos (-M)]
  linarith

private lemma expPowAntideriv_zero (m x : ℝ) :
    expPowAntideriv m 0 x = -Real.exp (-x) := rfl

private lemma expPowAntideriv_one (m x : ℝ) :
    expPowAntideriv m 1 x = -((x - m) + 1) * Real.exp (-x) := by
  simp [expPowAntideriv]; ring

private lemma expPowAntideriv_two (m x : ℝ) :
    expPowAntideriv m 2 x = -((x - m) ^ 2 + 2 * (x - m) + 2) * Real.exp (-x) := by
  simp [expPowAntideriv]; ring

private lemma expPowAntideriv_three (m x : ℝ) :
    expPowAntideriv m 3 x =
      -((x - m) ^ 3 + 3 * (x - m) ^ 2 + 6 * (x - m) + 6) * Real.exp (-x) := by
  simp [expPowAntideriv]; ring

private lemma expPowAntideriv_four (m x : ℝ) :
    expPowAntideriv m 4 x =
      -((x - m) ^ 4 + 4 * (x - m) ^ 3 + 12 * (x - m) ^ 2 + 24 * (x - m) + 24) * Real.exp (-x) := by
  simp [expPowAntideriv]; ring

private lemma integral_exp_div_3_4 :
    ∫ x in (3 : ℝ)..4, Real.exp (-x) / x ≤
      (2033 / 7203 : ℝ) * Real.exp (-3) - (627 / 2401 : ℝ) * Real.exp (-4) := by
  have h := integral_exp_neg_div_le_taylor4 (a := 3) (b := 4) (by norm_num) (by norm_num)
  dsimp only at h
  simp only [expPowAntideriv_zero, expPowAntideriv_one, expPowAntideriv_two,
    expPowAntideriv_three, expPowAntideriv_four] at h
  refine h.trans_eq ?_
  ring

private lemma integral_exp_div_4_6 :
    ∫ x in (4 : ℝ)..6, Real.exp (-x) / x ≤
      (521 / 2500 : ℝ) * Real.exp (-4) - (401 / 2500 : ℝ) * Real.exp (-6) := by
  have h := integral_exp_neg_div_le_taylor4 (a := 4) (b := 6) (by norm_num) (by norm_num)
  dsimp only at h
  simp only [expPowAntideriv_zero, expPowAntideriv_one, expPowAntideriv_two,
    expPowAntideriv_three, expPowAntideriv_four] at h
  refine h.trans_eq ?_
  ring

private lemma integral_exp_div_6_9 :
    ∫ x in (6 : ℝ)..9, Real.exp (-x) / x ≤
      (14723 / 101250 : ℝ) * Real.exp (-6) - (10499 / 101250 : ℝ) * Real.exp (-9) := by
  have h := integral_exp_neg_div_le_taylor4 (a := 6) (b := 9) (by norm_num) (by norm_num)
  dsimp only at h
  simp only [expPowAntideriv_zero, expPowAntideriv_one, expPowAntideriv_two,
    expPowAntideriv_three, expPowAntideriv_four] at h
  refine h.trans_eq ?_
  ring

private lemma integral_exp_div_9_14 :
    ∫ x in (9 : ℝ)..14, Real.exp (-x) / x ≤
      (84683 / 839523 : ℝ) * Real.exp (-9) - (170489 / 2518569 : ℝ) * Real.exp (-14) := by
  have h := integral_exp_neg_div_le_taylor4 (a := 9) (b := 14) (by norm_num) (by norm_num)
  dsimp only at h
  simp only [expPowAntideriv_zero, expPowAntideriv_one, expPowAntideriv_two,
    expPowAntideriv_three, expPowAntideriv_four] at h
  refine h.trans_eq ?_
  ring

private lemma integral_h_bjs_sub_one_at_three_mul_exp_two_le_aux {M' : ℝ} (h15 : 15 ≤ M') :
    Real.exp 2 * ∫ t in (3 : ℝ)..M', h_bjs (t - 1) ≤ (921371 / 1000000 : ℝ) := by
  have hcont : Continuous (fun t => h_bjs (t - 1)) :=
    h_bjs_continuous.comp (continuous_id.sub continuous_const)
  have hsplit1 : ∫ t in (3 : ℝ)..M', h_bjs (t - 1) =
      (∫ t in (3 : ℝ)..4, h_bjs (t - 1)) + ∫ t in (4 : ℝ)..M', h_bjs (t - 1) :=
    (integral_add_adjacent_intervals (hcont.intervalIntegrable (μ := volume) (3 : ℝ) 4)
      (hcont.intervalIntegrable (μ := volume) (4 : ℝ) M')).symm
  have h34 : ∫ t in (3 : ℝ)..4, h_bjs (t - 1) = Real.exp (-2) - Real.exp (-3) := by
    have hEq : EqOn (fun t => h_bjs (t - 1)) (fun t => Real.exp (-(t - 1))) (uIcc (3 : ℝ) 4) := by
      intro t ht
      rw [uIcc_of_le (by norm_num)] at ht
      exact h_bjs_of_two_to_three (by linarith [ht.1]) (by linarith [ht.2])
    rw [integral_congr hEq, integral_exp_neg_sub_one]
    norm_num
  have h4M' : ∫ t in (4 : ℝ)..M', h_bjs (t - 1) = 3 * ∫ x in (3 : ℝ)..(M' - 1), Real.exp (-x) / x := by
    have hEq : EqOn (fun t => h_bjs (t - 1)) (fun t => 3 * (Real.exp (-(t - 1)) / (t - 1)))
        (uIcc (4 : ℝ) M') := by
      intro t ht
      rw [uIcc_of_le (by linarith)] at ht
      dsimp only
      rw [h_bjs_of_three_le (by linarith [ht.1])]
      ring
    rw [integral_congr hEq, intervalIntegral.integral_const_mul]
    congr 1
    have hcomp := intervalIntegral.integral_comp_sub_right (fun x => Real.exp (-x) / x) (1 : ℝ)
      (a := (4 : ℝ)) (b := M')
    rw [show (4 : ℝ) - 1 = 3 by norm_num] at hcomp
    simpa [sub_eq_add_neg] using hcomp
  have hc_div : ∀ a b : ℝ, 3 ≤ a → a ≤ b →
      IntervalIntegrable (fun x => Real.exp (-x) / x) volume a b := by
    intro a b ha hab
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hab]
    exact (Real.continuous_exp.comp continuous_neg).continuousOn.div continuousOn_id
      fun x hx => ne_of_gt (by linarith [hx.1])
  have hsplit_E : ∫ x in (3 : ℝ)..(M' - 1), Real.exp (-x) / x =
      (∫ x in (3 : ℝ)..4, Real.exp (-x) / x) +
      (∫ x in (4 : ℝ)..6, Real.exp (-x) / x) +
      (∫ x in (6 : ℝ)..9, Real.exp (-x) / x) +
      (∫ x in (9 : ℝ)..14, Real.exp (-x) / x) +
      (∫ x in (14 : ℝ)..(M' - 1), Real.exp (-x) / x) := by
    have h1 := (integral_add_adjacent_intervals (hc_div 3 4 (by norm_num) (by norm_num))
      (hc_div 4 (M' - 1) (by norm_num) (by linarith))).symm
    have h2 := (integral_add_adjacent_intervals (hc_div 4 6 (by norm_num) (by norm_num))
      (hc_div 6 (M' - 1) (by norm_num) (by linarith))).symm
    have h3 := (integral_add_adjacent_intervals (hc_div 6 9 (by norm_num) (by norm_num))
      (hc_div 9 (M' - 1) (by norm_num) (by linarith))).symm
    have h4 := (integral_add_adjacent_intervals (hc_div 9 14 (by norm_num) (by norm_num))
      (hc_div 14 (M' - 1) (by norm_num) (by linarith))).symm
    linarith
  have b1 := integral_exp_div_3_4
  have b2 := integral_exp_div_4_6
  have b3 := integral_exp_div_6_9
  have b4 := integral_exp_div_9_14
  have b5 := integral_exp_neg_div_tail_le (a := 14) (M := M' - 1) (by norm_num) (by linarith)
  have hsum_bd : ∫ t in (3 : ℝ)..M', h_bjs (t - 1) ≤
      Real.exp (-2) - Real.exp (-3) +
        3 * ((2033 / 7203 : ℝ) * Real.exp (-3) - (627 / 2401 : ℝ) * Real.exp (-4) +
             ((521 / 2500 : ℝ) * Real.exp (-4) - (401 / 2500 : ℝ) * Real.exp (-6)) +
             ((14723 / 101250 : ℝ) * Real.exp (-6) - (10499 / 101250 : ℝ) * Real.exp (-9)) +
             ((84683 / 839523 : ℝ) * Real.exp (-9) - (170489 / 2518569 : ℝ) * Real.exp (-14)) +
             (1 / 14 : ℝ) * Real.exp (-14)) := by
    rw [hsplit1, h34, h4M', hsplit_E]
    linarith
  have h2m2 : Real.exp 2 * Real.exp (-2) = 1 := by rw [← Real.exp_add]; norm_num
  have h2m3 : Real.exp 2 * Real.exp (-3) = Real.exp (-1) := by rw [← Real.exp_add]; norm_num
  have h2m4 : Real.exp 2 * Real.exp (-4) = Real.exp (-2) := by rw [← Real.exp_add]; norm_num
  have h2m6 : Real.exp 2 * Real.exp (-6) = Real.exp (-4) := by rw [← Real.exp_add]; norm_num
  have h2m9 : Real.exp 2 * Real.exp (-9) = Real.exp (-7) := by rw [← Real.exp_add]; norm_num
  have h2m14 : Real.exp 2 * Real.exp (-14) = Real.exp (-12) := by rw [← Real.exp_add]; norm_num
  have hcomb : Real.exp 2 * ∫ t in (3 : ℝ)..M', h_bjs (t - 1) ≤
      1 - Real.exp (-1) +
        (2033 / 2401 : ℝ) * Real.exp (-1) -
        (949737 / 6002500 : ℝ) * Real.exp (-2) -
        (607 / 13500 : ℝ) * Real.exp (-4) -
        (79999409 / 9444633750 : ℝ) * Real.exp (-7) +
        (131723 / 11753322 : ℝ) * Real.exp (-12) := by
    have hmul := mul_le_mul_of_nonneg_left hsum_bd (Real.exp_pos 2).le
    have hexp_eq :
        Real.exp 2 * (Real.exp (-2) - Real.exp (-3) +
          3 * ((2033 / 7203 : ℝ) * Real.exp (-3) - (627 / 2401 : ℝ) * Real.exp (-4) +
               ((521 / 2500 : ℝ) * Real.exp (-4) - (401 / 2500 : ℝ) * Real.exp (-6)) +
               ((14723 / 101250 : ℝ) * Real.exp (-6) - (10499 / 101250 : ℝ) * Real.exp (-9)) +
               ((84683 / 839523 : ℝ) * Real.exp (-9) - (170489 / 2518569 : ℝ) * Real.exp (-14)) +
               (1 / 14 : ℝ) * Real.exp (-14))) =
          1 - Real.exp (-1) +
            (2033 / 2401 : ℝ) * Real.exp (-1) -
            (949737 / 6002500 : ℝ) * Real.exp (-2) -
            (607 / 13500 : ℝ) * Real.exp (-4) -
            (79999409 / 9444633750 : ℝ) * Real.exp (-7) +
            (131723 / 11753322 : ℝ) * Real.exp (-12) := by
      ring_nf
      rw [h2m2, h2m3, h2m4, h2m6, h2m9, h2m14]
      ring
    linarith
  have h1 : Real.exp (-1) ≤ (10000000000 / 27182818283 : ℝ) := exp_neg_one_lt.le
  have h1_lo : (10000000000 / 27182818286 : ℝ) ≤ Real.exp (-1) := exp_neg_one_gt.le
  have he_nn : 0 ≤ Real.exp (-1) := (Real.exp_pos _).le
  have h2_lo : (10000000000 / 27182818286 : ℝ) ^ 2 ≤ Real.exp (-2) := by
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, exp_neg_nat_eq 2]
    exact pow_le_pow_left₀ (by norm_num) h1_lo 2
  have h4_lo : (10000000000 / 27182818286 : ℝ) ^ 4 ≤ Real.exp (-4) := by
    rw [show (-4 : ℝ) = -((4 : ℕ) : ℝ) by norm_num, exp_neg_nat_eq 4]
    exact pow_le_pow_left₀ (by norm_num) h1_lo 4
  have h7_lo : (10000000000 / 27182818286 : ℝ) ^ 7 ≤ Real.exp (-7) := by
    rw [show (-7 : ℝ) = -((7 : ℕ) : ℝ) by norm_num, exp_neg_nat_eq 7]
    exact pow_le_pow_left₀ (by norm_num) h1_lo 7
  have h12_hi : Real.exp (-12) ≤ (10000000000 / 27182818283 : ℝ) ^ 12 := by
    rw [show (-12 : ℝ) = -((12 : ℕ) : ℝ) by norm_num, exp_neg_nat_eq 12]
    exact pow_le_pow_left₀ he_nn h1 12
  have hnum : 1 - (10000000000 / 27182818286 : ℝ) +
        (2033 / 2401 : ℝ) * (10000000000 / 27182818283 : ℝ) -
        (949737 / 6002500 : ℝ) * (10000000000 / 27182818286 : ℝ) ^ 2 -
        (607 / 13500 : ℝ) * (10000000000 / 27182818286 : ℝ) ^ 4 -
        (79999409 / 9444633750 : ℝ) * (10000000000 / 27182818286 : ℝ) ^ 7 +
        (131723 / 11753322 : ℝ) * (10000000000 / 27182818283 : ℝ) ^ 12 ≤
      (921371 / 1000000 : ℝ) := by norm_num
  linarith

theorem integral_h_bjs_sub_one_at_three_mul_exp_two_le {M : ℝ} (_hM : 3 ≤ M) :
    Real.exp 2 * ∫ t in (3 : ℝ)..M, h_bjs (t - 1) ≤ (921371 / 1000000 : ℝ) := by
  have hcont : Continuous (fun t => h_bjs (t - 1)) :=
    h_bjs_continuous.comp (continuous_id.sub continuous_const)
  by_cases hM15 : M ≤ 15
  · have hadd := integral_add_adjacent_intervals (hcont.intervalIntegrable (μ := volume) (3 : ℝ) M)
      (hcont.intervalIntegrable (μ := volume) M (15 : ℝ))
    have hnn : 0 ≤ ∫ t in M..(15 : ℝ), h_bjs (t - 1) :=
      intervalIntegral.integral_nonneg hM15 fun t _ => h_bjs_nonneg _
    have hle : ∫ t in (3 : ℝ)..M, h_bjs (t - 1) ≤ ∫ t in (3 : ℝ)..15, h_bjs (t - 1) := by linarith
    have hstep := mul_le_mul_of_nonneg_left hle (Real.exp_pos 2).le
    exact hstep.trans (integral_h_bjs_sub_one_at_three_mul_exp_two_le_aux (by norm_num))
  · exact integral_h_bjs_sub_one_at_three_mul_exp_two_le_aux (le_of_not_ge hM15)

end ExpEnclosures

end

end BuchstabSwitching
end SphMS

namespace SphMS
namespace BuchstabSwitching

open MeasureTheory intervalIntegral Set Filter

noncomputable section

/-! ### 2. Contraction of `h_bjs` (BJS v6 Lemmas 9 & 10) -/

section ContractionBounds

/-- Piecewise contraction factors `κ_{s₀}` and `\tilde{κ}` from BJS v6 Lemma 10. -/
def kappa2 : ℝ := 9607 / 10000
def kappa22 : ℝ := 9557 / 10000
def kappa24 : ℝ := 9457 / 10000
def kappa26 : ℝ := 9261 / 10000
def kappa28 : ℝ := 8914 / 10000
def kappa3 : ℝ := 8349 / 10000
def kappaTilde : ℝ := 9214 / 10000

/-- Shift contraction factor `γ_{s₀}` on `[s₀, s₀ + 0.2]` (`γ_{s₀} = exp (s₀ + 0.2 - 2)`)
and `γ_3 = 4 * exp 1 / 3` on `[3, ∞)`. -/
def gammaBJS (s₀ : ℝ) : ℝ :=
  if s₀ ≤ 14 / 5 then Real.exp (s₀ + 1 / 5 - 2) else 4 * Real.exp 1 / 3

theorem gammaBJS_two : gammaBJS 2 = Real.exp (1 / 5 : ℝ) := by
  have hle : (2 : ℝ) ≤ 14 / 5 := by norm_num
  simp only [gammaBJS, hle, ↓reduceIte]
  congr 1; norm_num

theorem gammaBJS_three : gammaBJS 3 = 4 * Real.exp 1 / 3 := by
  have hnot : ¬ (3 : ℝ) ≤ 14 / 5 := by norm_num
  simp only [gammaBJS, hnot, ↓reduceIte]

theorem h_bjs_sub_one_le_of_le {s s₀ : ℝ} (hs2 : 2 ≤ s) (hss₀ : s ≤ s₀) (hs₀3 : s₀ ≤ 3) :
    h_bjs (s - 1) ≤ Real.exp (s₀ - 2) * h_bjs s := by
  rw [h_bjs_of_le_two (by linarith), h_bjs_of_two_to_three hs2 (hss₀.trans hs₀3)]
  have hexp : Real.exp (-2) = Real.exp (s - 2) * Real.exp (-s) := by
    rw [← Real.exp_add]; ring_nf
  rw [hexp]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le

theorem h_bjs_sub_one_le_step {s s₀ : ℝ} (hs2 : 2 ≤ s) (hss₀ : s ≤ s₀ + 1 / 5)
    (hs₀ : s₀ ≤ 14 / 5) :
    h_bjs (s - 1) ≤ Real.exp (s₀ + 1 / 5 - 2) * h_bjs s :=
  h_bjs_sub_one_le_of_le hs2 hss₀ (by linarith)

theorem h_bjs_sub_one_le_ge_three {s : ℝ} (hs3 : 3 ≤ s) :
    h_bjs (s - 1) ≤ (4 * Real.exp 1 / 3) * h_bjs s := by
  rw [h_bjs_of_three_le hs3]
  have hexp : Real.exp (-(s - 1)) = Real.exp 1 * Real.exp (-s) := by
    rw [← Real.exp_add]; ring_nf
  by_cases hs4 : s ≤ 4
  · rw [h_bjs_of_two_to_three (by linarith) (by linarith), hexp]
    have h4 : (1 : ℝ) ≤ (4 / s) := by
      rw [one_le_div (by linarith)]; exact hs4
    calc Real.exp 1 * Real.exp (-s)
        ≤ (4 / s) * (Real.exp 1 * Real.exp (-s)) :=
          le_mul_of_one_le_left (by positivity) h4
      _ = (4 * Real.exp 1 / 3) * ((3 / s) * Real.exp (-s)) := by
          have hs0 : s ≠ 0 := by linarith
          field_simp [hs0]
  · have hs4' : 4 ≤ s := le_of_not_ge hs4
    rw [h_bjs_of_three_le (by linarith), hexp]
    have hfrac : 3 / (s - 1) ≤ 4 / s := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      linarith
    calc (3 / (s - 1)) * (Real.exp 1 * Real.exp (-s))
        ≤ (4 / s) * (Real.exp 1 * Real.exp (-s)) :=
          mul_le_mul_of_nonneg_right hfrac (by positivity)
      _ = (4 * Real.exp 1 / 3) * ((3 / s) * Real.exp (-s)) := by
          have hs0 : s ≠ 0 := by linarith
          field_simp [hs0]

/-- **BJS v6 Lemma 9**: contraction of `h_bjs (s - 1)` relative to `h_bjs s` on `[2, s₀ + 0.2]`
and `[3, ∞)`, plus `(3 / s) * h_bjs 2 ≤ 3 * h_bjs s` on `[1, 3]`. -/
theorem h_bjs_sub_one_le :
    (∀ {s₀ s : ℝ}, s₀ ≤ 14 / 5 → 2 ≤ s → s ≤ s₀ + 1 / 5 →
      h_bjs (s - 1) ≤ gammaBJS s₀ * h_bjs s) ∧
    (∀ {s : ℝ}, 3 ≤ s → h_bjs (s - 1) ≤ gammaBJS 3 * h_bjs s) ∧
    (∀ {s : ℝ}, 1 ≤ s → s ≤ 3 → (3 / s) * h_bjs 2 ≤ 3 * h_bjs s) := by
  refine ⟨fun {s₀ s} hs₀ hs2 hss₀ => ?_, fun {s} hs3 => ?_, fun {s} hs1 hs3 => ?_⟩
  · simp only [gammaBJS, hs₀, ↓reduceIte]
    exact h_bjs_sub_one_le_step hs2 hss₀ hs₀
  · rw [gammaBJS_three]
    exact h_bjs_sub_one_le_ge_three hs3
  · rw [h_bjs_of_le_two (le_refl 2)]
    by_cases hs2 : s ≤ 2
    · rw [h_bjs_of_le_two hs2]
      have h3s : 3 / s ≤ 3 := div_le_self (by norm_num) hs1
      exact mul_le_mul_of_nonneg_right h3s (Real.exp_pos _).le
    · have hs2' : 2 ≤ s := le_of_not_ge hs2
      rw [h_bjs_of_two_to_three hs2' hs3]
      have h3e : Real.exp 1 ≤ 3 := exp_one_lt_d9'.le.trans (by norm_num)
      have hdec : (1 : ℝ) ≤ s * Real.exp (-(s - 2)) := by
        let w : ℝ → ℝ := fun t => t * Real.exp (-(t - 2))
        have hw_deriv : ∀ t ∈ uIcc s 3, HasDerivAt w ((1 - t) * Real.exp (-(t - 2))) t := by
          intro t _
          have hsub : HasDerivAt (fun x : ℝ => -(x - 2)) (-1) t := by
            refine ((hasDerivAt_id t).sub_const (2 : ℝ)).neg.congr_of_eventuallyEq
              (Eventually.of_forall fun _ => rfl) |>.congr_deriv (by ring)
          have hm := (hasDerivAt_id t).mul hsub.exp
          refine hm.congr_deriv ?_ |>.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
          simp only [id_eq]
          ring
        have hcont_d : Continuous (fun t : ℝ => (1 - t) * Real.exp (-(t - 2))) := by fun_prop
        have hFTC := integral_eq_sub_of_hasDerivAt hw_deriv (hcont_d.intervalIntegrable s 3)
        have hnonpos : ∫ t in s..3, (1 - t) * Real.exp (-(t - 2)) ≤ 0 := by
          have hpos : 0 ≤ -∫ t in s..3, (1 - t) * Real.exp (-(t - 2)) := by
            rw [← intervalIntegral.integral_neg]
            refine intervalIntegral.integral_nonneg hs3 fun t ht => ?_
            have ht1 : 0 ≤ t - 1 := by linarith [ht.1]
            have hexp_nn : 0 ≤ Real.exp (-(t - 2)) := (Real.exp_pos _).le
            nlinarith
          linarith
        have hw3 : 1 ≤ w 3 := by
          dsimp [w]
          rw [show -(3 - 2 : ℝ) = -1 by norm_num, Real.exp_neg]
          have h1 : (1 : ℝ) / 3 ≤ (Real.exp 1)⁻¹ := by
            rw [one_div]
            exact inv_anti₀ (Real.exp_pos 1) h3e
          linarith
        linarith
      have hs0 : 0 < s := by linarith
      have hexp_le : Real.exp (s - 2) ≤ s := by
        have := mul_le_mul_of_nonneg_left hdec (Real.exp_pos (s - 2)).le
        rw [← mul_assoc, mul_comm (Real.exp (s - 2)) s, mul_assoc, ← Real.exp_add] at this
        simpa using this
      calc (3 / s) * Real.exp (-2)
          = (3 / s) * Real.exp (s - 2) * Real.exp (-s) := by
            rw [mul_assoc, ← Real.exp_add]; ring_nf
        _ ≤ (3 / s) * s * Real.exp (-s) := by
            refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
            exact mul_le_mul_of_nonneg_left hexp_le (by positivity)
        _ = 3 * Real.exp (-s) := by field_simp [hs0.ne']

theorem three_div_mul_h_bjs_two_le {s : ℝ} (hs1 : 1 ≤ s) (hs3 : s ≤ 3) :
    (3 / s) * h_bjs 2 ≤ 3 * h_bjs s :=
  h_bjs_sub_one_le.2.2 hs1 hs3

private lemma H_bjs_le_from_endpoint {s₀ κ : ℝ} (hs₀2 : 2 ≤ s₀) (hs₀3 : s₀ ≤ 3)
    (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hend : ∀ M : ℝ, 3 ≤ M → ∫ t in s₀..M, h_bjs (t - 1) ≤ κ * s₀ * h_bjs s₀)
    {s M : ℝ} (hs : s₀ ≤ s) (hs3 : s ≤ 3) (_hM : s ≤ M) :
    ∫ t in s..M, h_bjs (t - 1) ≤ κ * s * h_bjs s := by
  have hcont : Continuous (fun t => h_bjs (t - 1)) :=
    h_bjs_continuous.comp (continuous_id.sub continuous_const)
  set M₁ : ℝ := max M 3
  have hle_M₁ : ∫ t in s..M, h_bjs (t - 1) ≤ ∫ t in s..M₁, h_bjs (t - 1) := by
    by_cases hM3 : M ≤ 3
    · have hM₁ : M₁ = 3 := max_eq_right hM3
      rw [hM₁]
      have hadd := integral_add_adjacent_intervals (hcont.intervalIntegrable (μ := volume) s M)
        (hcont.intervalIntegrable (μ := volume) M (3 : ℝ))
      have hnn : 0 ≤ ∫ t in M..(3 : ℝ), h_bjs (t - 1) :=
        intervalIntegral.integral_nonneg hM3 fun t _ => h_bjs_nonneg _
      linarith
    · have hM₁ : M₁ = M := max_eq_left (le_of_not_ge hM3)
      rw [hM₁]
  have h3M₁ : 3 ≤ M₁ := le_max_right M 3
  have hs₀M₁ : ∫ t in s₀..M₁, h_bjs (t - 1) =
      (∫ t in s₀..s, h_bjs (t - 1)) + ∫ t in s..M₁, h_bjs (t - 1) :=
    (integral_add_adjacent_intervals (hcont.intervalIntegrable (μ := volume) s₀ s)
      (hcont.intervalIntegrable (μ := volume) s M₁)).symm
  have hs₀s : ∫ t in s₀..s, h_bjs (t - 1) = (s - s₀) * Real.exp (-2) := by
    have hEq : EqOn (fun t => h_bjs (t - 1)) (fun _ => Real.exp (-2)) (uIcc s₀ s) := by
      intro t ht
      rw [uIcc_of_le hs] at ht
      exact h_bjs_of_le_two (by linarith [ht.2, hs3])
    rw [integral_congr hEq, intervalIntegral.integral_const, smul_eq_mul]
  let w : ℝ → ℝ := fun t => -t * Real.exp (-2) - κ * t * Real.exp (-t)
  have hw_deriv : ∀ t ∈ uIcc s₀ s,
      HasDerivAt w (κ * (t - 1) * Real.exp (-t) - Real.exp (-2)) t := by
    intro t _
    have h1 : HasDerivAt (fun x : ℝ => -x * Real.exp (-2)) (-Real.exp (-2)) t := by
      refine ((hasDerivAt_id t).neg.mul_const (Real.exp (-2))).congr_deriv ?_
      ring
    have hneg : HasDerivAt (fun x : ℝ => -x) (-1) t := (hasDerivAt_id t).neg
    have h2 : HasDerivAt (fun x : ℝ => (κ * x) * Real.exp (-x))
        (κ * Real.exp (-t) + (κ * t) * (-Real.exp (-t))) t := by
      have hkx : HasDerivAt (fun x : ℝ => κ * x) κ t := by
        simpa using (hasDerivAt_id t).const_mul κ
      have he := hneg.exp
      convert hkx.mul he using 1
      ring
    have hsub := h1.sub h2
    refine hsub.congr_deriv ?_ |>.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
    ring
  have hw_anti : w s ≤ w s₀ := by
    have hcont_d : Continuous (fun t => κ * (t - 1) * Real.exp (-t) - Real.exp (-2)) := by fun_prop
    have hFTC := integral_eq_sub_of_hasDerivAt hw_deriv (hcont_d.intervalIntegrable s₀ s)
    have hnonpos : ∫ t in s₀..s, (κ * (t - 1) * Real.exp (-t) - Real.exp (-2)) ≤ 0 := by
      have hpos : 0 ≤ -∫ t in s₀..s, (κ * (t - 1) * Real.exp (-t) - Real.exp (-2)) := by
        rw [← intervalIntegral.integral_neg]
        refine intervalIntegral.integral_nonneg hs fun t ht => ?_
        have ht2 : 2 ≤ t := by linarith [hs₀2, ht.1]
        have h1 : t - 1 ≤ Real.exp (t - 2) := by
          have := Real.add_one_le_exp (t - 2)
          linarith
        have h2 : (t - 1) * Real.exp (-t) ≤ Real.exp (-2) := by
          have := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-t)).le
          rw [← Real.exp_add] at this
          simpa [show t - 2 + -t = -2 by ring] using this
        have h3 : κ * (t - 1) * Real.exp (-t) ≤ 1 * Real.exp (-2) := by
          have hexp_nn : 0 ≤ Real.exp (-2) := (Real.exp_pos (-2 : ℝ)).le
          have h12 : κ * (t - 1) * Real.exp (-t) ≤ κ * Real.exp (-2) := by
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left h2 hκ0
          have h23 : κ * Real.exp (-2) ≤ 1 * Real.exp (-2) :=
            mul_le_mul_of_nonneg_right hκ1 hexp_nn
          exact h12.trans h23
        linarith
      linarith
    linarith
  have hend_M₁ := hend M₁ h3M₁
  rw [h_bjs_of_two_to_three hs₀2 hs₀3] at hend_M₁
  rw [h_bjs_of_two_to_three (hs₀2.trans hs) hs3]
  have hdiff_s : ∫ t in s..M₁, h_bjs (t - 1) ≤
      κ * s₀ * Real.exp (-s₀) - (s - s₀) * Real.exp (-2) := by linarith
  have hw_ineq : -s * Real.exp (-2) - κ * s * Real.exp (-s) ≤
      -s₀ * Real.exp (-2) - κ * s₀ * Real.exp (-s₀) := hw_anti
  linarith

theorem H_bjs_le_three {s M : ℝ} (hs : 3 ≤ s) (hM : s ≤ M) :
    ∫ t in s..M, h_bjs (t - 1) ≤ kappa3 * s * h_bjs s := by
  have hcont : Continuous (fun t => h_bjs (t - 1)) :=
    h_bjs_continuous.comp (continuous_id.sub continuous_const)
  rw [h_bjs_of_three_le hs]
  have hrhs_eq : kappa3 * s * ((3 / s) * Real.exp (-s)) = 3 * kappa3 * Real.exp (-s) := by
    have hs0 : s ≠ 0 := by linarith
    field_simp [hs0]
  rw [hrhs_eq]
  rcases le_or_gt s 4 with hs4 | hs4
  · -- `3 ≤ s ≤ 4`
    set M₁ : ℝ := max M 4
    have hle_M₁ : ∫ t in s..M, h_bjs (t - 1) ≤ ∫ t in s..M₁, h_bjs (t - 1) := by
      by_cases hM4 : M ≤ 4
      · have hM₁ : M₁ = 4 := max_eq_right hM4
        rw [hM₁]
        have hadd := integral_add_adjacent_intervals (hcont.intervalIntegrable (μ := volume) s M)
          (hcont.intervalIntegrable (μ := volume) M (4 : ℝ))
        have hnn : 0 ≤ ∫ t in M..(4 : ℝ), h_bjs (t - 1) :=
          intervalIntegral.integral_nonneg hM4 fun t _ => h_bjs_nonneg _
        linarith
      · have hM₁ : M₁ = M := max_eq_left (le_of_not_ge hM4)
        rw [hM₁]
    have h4M₁ : 4 ≤ M₁ := le_max_right M 4
    have hsplit : ∫ t in (3 : ℝ)..M₁, h_bjs (t - 1) =
        (∫ t in (3 : ℝ)..s, h_bjs (t - 1)) + ∫ t in s..M₁, h_bjs (t - 1) :=
      (integral_add_adjacent_intervals (hcont.intervalIntegrable (μ := volume) (3 : ℝ) s)
        (hcont.intervalIntegrable (μ := volume) s M₁)).symm
    have h3s : ∫ t in (3 : ℝ)..s, h_bjs (t - 1) = Real.exp (-2) - Real.exp (-(s - 1)) := by
      have hEq : EqOn (fun t => h_bjs (t - 1)) (fun t => Real.exp (-(t - 1))) (uIcc (3 : ℝ) s) := by
        intro t ht
        rw [uIcc_of_le hs] at ht
        exact h_bjs_of_two_to_three (by linarith [ht.1]) (by linarith [ht.2])
      rw [integral_congr hEq, integral_exp_neg_sub_one]
      norm_num
    have h3M₁ := integral_h_bjs_sub_one_at_three_mul_exp_two_le (by linarith : 3 ≤ M₁)
    have h3M₁' : ∫ t in (3 : ℝ)..M₁, h_bjs (t - 1) ≤ (921371 / 1000000 : ℝ) * Real.exp (-2) := by
      have h1 := mul_le_mul_of_nonneg_left h3M₁ (Real.exp_pos (-2)).le
      rw [← mul_assoc, ← Real.exp_add] at h1
      simpa [mul_comm] using h1
    have h_diff : ∫ t in s..M, h_bjs (t - 1) ≤
        Real.exp (-(s - 1)) - (78629 / 1000000 : ℝ) * Real.exp (-2) := by linarith
    have hexp_s1 : Real.exp (-(s - 1)) = Real.exp 1 * Real.exp (-s) := by
      rw [← Real.exp_add]; ring_nf
    have hexp_2 : Real.exp (-2) = Real.exp (s - 2) * Real.exp (-s) := by
      rw [← Real.exp_add]; ring_nf
    have hs2_ge : Real.exp 1 ≤ Real.exp (s - 2) := Real.exp_le_exp.mpr (by linarith)
    rw [hexp_s1, hexp_2] at h_diff
    have h1 : Real.exp 1 * Real.exp (-s) - (78629 / 1000000 : ℝ) * (Real.exp (s - 2) * Real.exp (-s)) ≤
        (Real.exp 1 * (1 - 78629 / 1000000 : ℝ)) * Real.exp (-s) := by
      have hmul : (78629 / 1000000 : ℝ) * Real.exp 1 * Real.exp (-s) ≤
          (78629 / 1000000 : ℝ) * (Real.exp (s - 2) * Real.exp (-s)) := by
        nlinarith [Real.exp_pos (-s)]
      linarith
    have hcoeff : Real.exp 1 * (1 - 78629 / 1000000 : ℝ) ≤ 3 * kappa3 := by
      have he := exp_one_lt_d9'
      unfold kappa3
      linarith
    calc ∫ t in s..M, h_bjs (t - 1)
        ≤ (Real.exp 1 * (1 - 78629 / 1000000 : ℝ)) * Real.exp (-s) := by linarith
      _ ≤ (3 * kappa3) * Real.exp (-s) := mul_le_mul_of_nonneg_right hcoeff (Real.exp_pos _).le
  · have hs4' : 4 ≤ s := hs4.le
    rcases le_or_gt (426 / 100 : ℝ) s with hs426 | hs426
    · -- `4.26 ≤ s`: use `inv_mul_intervalIntegral_h_bjs_le_of_ge_four`
      have h4 := inv_mul_intervalIntegral_h_bjs_le_of_ge_four hs4' hM
      rw [h_bjs_of_three_le hs] at h4
      have hs0 : 0 < s := by linarith
      have hs1 : 0 < s - 1 := by linarith
      have hdiv : Real.exp 1 / (s - 1) ≤ kappa3 := by
        have h1 : Real.exp 1 / (s - 1) ≤ (27182818286 / 10000000000 : ℝ) / (326 / 100 : ℝ) :=
          div_le_div₀ (by positivity) exp_one_lt_d9'.le (by norm_num) (by linarith)
        unfold kappa3
        linarith
      have hmul := mul_le_mul_of_nonneg_left h4 hs0.le
      have hlhs : s * ((1 / s) * ∫ t in s..M, h_bjs (t - 1)) = ∫ t in s..M, h_bjs (t - 1) := by
        field_simp [hs0.ne']
      rw [hlhs] at hmul
      calc ∫ t in s..M, h_bjs (t - 1)
          ≤ s * ((Real.exp 1 / (s - 1)) * ((3 / s) * Real.exp (-s))) := hmul
        _ = (Real.exp 1 / (s - 1)) * (3 * Real.exp (-s)) := by field_simp [hs0.ne']
        _ ≤ kappa3 * (3 * Real.exp (-s)) := mul_le_mul_of_nonneg_right hdiv (by positivity)
        _ = 3 * kappa3 * Real.exp (-s) := by ring
    · -- `4 < s < 4.26`
      have hsplit : ∫ t in (3 : ℝ)..M, h_bjs (t - 1) =
          (∫ t in (3 : ℝ)..4, h_bjs (t - 1)) + (∫ t in (4 : ℝ)..s, h_bjs (t - 1)) +
            ∫ t in s..M, h_bjs (t - 1) := by
        have h1 := (integral_add_adjacent_intervals (hcont.intervalIntegrable (μ := volume) (3 : ℝ) 4)
          (hcont.intervalIntegrable (μ := volume) (4 : ℝ) M)).symm
        have h2 := (integral_add_adjacent_intervals (hcont.intervalIntegrable (μ := volume) (4 : ℝ) s)
          (hcont.intervalIntegrable (μ := volume) s M)).symm
        linarith
      have h34 : ∫ t in (3 : ℝ)..4, h_bjs (t - 1) = Real.exp (-2) - Real.exp (-3) := by
        have hEq : EqOn (fun t => h_bjs (t - 1)) (fun t => Real.exp (-(t - 1))) (uIcc (3 : ℝ) 4) := by
          intro t ht
          rw [uIcc_of_le (by norm_num)] at ht
          exact h_bjs_of_two_to_three (by linarith [ht.1]) (by linarith [ht.2])
        rw [integral_congr hEq, integral_exp_neg_sub_one]
        norm_num
      have h4s_lb : (3 / (326 / 100 : ℝ)) * (Real.exp (-3) - Real.exp (-(s - 1))) ≤
          ∫ t in (4 : ℝ)..s, h_bjs (t - 1) := by
        have hc1 : IntervalIntegrable (fun t => (3 / (326 / 100 : ℝ)) * Real.exp (-(t - 1))) volume 4 s :=
          (continuous_const.mul (Real.continuous_exp.comp (continuous_id.sub continuous_const).neg)).intervalIntegrable 4 s
        have hc2 := hcont.intervalIntegrable (μ := volume) (4 : ℝ) s
        have hmono : ∫ t in (4 : ℝ)..s, (3 / (326 / 100 : ℝ)) * Real.exp (-(t - 1)) ≤
            ∫ t in (4 : ℝ)..s, h_bjs (t - 1) := by
          refine intervalIntegral.integral_mono_on hs4' hc1 hc2 fun t ht => ?_
          rw [h_bjs_of_three_le (by linarith [ht.1])]
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
          exact div_le_div_of_nonneg_left (by norm_num) (by linarith [ht.1]) (by linarith [ht.2, hs426])
        rw [intervalIntegral.integral_const_mul, integral_exp_neg_sub_one] at hmono
        simpa [show (-(4 - 1) : ℝ) = -3 by norm_num] using hmono
      have h3M := integral_h_bjs_sub_one_at_three_mul_exp_two_le (by linarith : 3 ≤ M)
      have h3M' : ∫ t in (3 : ℝ)..M, h_bjs (t - 1) ≤ (921371 / 1000000 : ℝ) * Real.exp (-2) := by
        have h1 := mul_le_mul_of_nonneg_left h3M (Real.exp_pos (-2)).le
        rw [← mul_assoc, ← Real.exp_add] at h1
        simpa [mul_comm] using h1
      have h_ub : ∫ t in s..M, h_bjs (t - 1) ≤
          (Real.exp (-3) - (78629 / 1000000 : ℝ) * Real.exp (-2)) -
            (3 / (326 / 100 : ℝ)) * (Real.exp (-3) - Real.exp (-(s - 1))) := by linarith
      have h_coef_neg :
          (Real.exp (-3) - (78629 / 1000000 : ℝ) * Real.exp (-2)) -
            (3 / (326 / 100 : ℝ)) * Real.exp (-3) ≤ 0 := by
        have h3m2 : Real.exp (-3) = Real.exp (-1) * Real.exp (-2) := by rw [← Real.exp_add]; ring_nf
        rw [h3m2]
        have h_c : (1 - 3 / (326 / 100 : ℝ)) * Real.exp (-1) - 78629 / 1000000 ≤ 0 := by
          have := exp_neg_one_lt
          linarith
        nlinarith [Real.exp_pos (-2 : ℝ)]
      have h_es_ge : Real.exp 4 ≤ Real.exp s := Real.exp_le_exp.mpr hs4'
      have hmul_es :
          ((Real.exp (-3) - (78629 / 1000000 : ℝ) * Real.exp (-2)) -
            (3 / (326 / 100 : ℝ)) * Real.exp (-3)) * Real.exp s ≤
          ((Real.exp (-3) - (78629 / 1000000 : ℝ) * Real.exp (-2)) -
            (3 / (326 / 100 : ℝ)) * Real.exp (-3)) * Real.exp 4 :=
        mul_le_mul_of_nonpos_left h_es_ge h_coef_neg
      have h_eq4 :
          ((Real.exp (-3) - (78629 / 1000000 : ℝ) * Real.exp (-2)) -
            (3 / (326 / 100 : ℝ)) * Real.exp (-3)) * Real.exp 4 +
            (3 / (326 / 100 : ℝ)) * Real.exp 1 =
          Real.exp 1 - (78629 / 1000000 : ℝ) * Real.exp 2 := by
        have h1 : Real.exp (-3) * Real.exp 4 = Real.exp 1 := by rw [← Real.exp_add]; norm_num
        have h2 : Real.exp (-2) * Real.exp 4 = Real.exp 2 := by rw [← Real.exp_add]; norm_num
        ring_nf
        rw [h1, h2]
        ring
      have h_e12 : Real.exp 1 - (78629 / 1000000 : ℝ) * Real.exp 2 ≤ 3 * kappa3 := by
        have h2_gt : (27182818283 / 10000000000 : ℝ) ^ 2 ≤ Real.exp 2 := by
          have hsq : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
          rw [hsq]
          exact pow_le_pow_left₀ (by norm_num) exp_one_gt_d9'.le 2
        have he1 := exp_one_lt_d9'
        unfold kappa3
        linarith
      have hmul_es2 :
          ((Real.exp (-3) - (78629 / 1000000 : ℝ) * Real.exp (-2)) -
            (3 / (326 / 100 : ℝ)) * Real.exp (-3)) * Real.exp s +
            (3 / (326 / 100 : ℝ)) * Real.exp 1 ≤ 3 * kappa3 := by linarith
      have h_fin := mul_le_mul_of_nonneg_right hmul_es2 (Real.exp_pos (-s)).le
      have h_e_simp :
          (((Real.exp (-3) - (78629 / 1000000 : ℝ) * Real.exp (-2)) -
            (3 / (326 / 100 : ℝ)) * Real.exp (-3)) * Real.exp s +
            (3 / (326 / 100 : ℝ)) * Real.exp 1) * Real.exp (-s) =
          (Real.exp (-3) - (78629 / 1000000 : ℝ) * Real.exp (-2)) -
            (3 / (326 / 100 : ℝ)) * (Real.exp (-3) - Real.exp (-(s - 1))) := by
        have h1 : Real.exp (-3) * Real.exp s * Real.exp (-s) = Real.exp (-3) := by
          rw [mul_assoc, ← Real.exp_add]; simp
        have h2 : Real.exp (-2) * Real.exp s * Real.exp (-s) = Real.exp (-2) := by
          rw [mul_assoc, ← Real.exp_add]; simp
        have h3 : Real.exp 1 * Real.exp (-s) = Real.exp (-(s - 1)) := by
          rw [← Real.exp_add]; ring_nf
        ring_nf
        rw [show Real.exp (-3) * Real.exp s * Real.exp (-s) = Real.exp (-3) from h1,
          show Real.exp (-2) * Real.exp s * Real.exp (-s) = Real.exp (-2) from h2,
          show Real.exp 1 * Real.exp (-s) = Real.exp (1 - s) from by simpa [sub_eq_add_neg] using h3]
      linarith

private lemma H_bjs_le_at_two_point_aux {s₀ κ : ℝ} (hs₀2 : 2 ≤ s₀) (hs₀3 : s₀ ≤ 3)
    (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) (hκ3 : kappa3 ≤ κ)
    (hend : (3 - s₀ + 921371 / 1000000 : ℝ) * Real.exp (s₀ - 2) ≤ κ * s₀)
    {s M : ℝ} (hs : s₀ ≤ s) (hM : s ≤ M) :
    ∫ t in s..M, h_bjs (t - 1) ≤ κ * s * h_bjs s := by
  by_cases hs3 : s ≤ 3
  · refine H_bjs_le_from_endpoint hs₀2 hs₀3 hκ0 hκ1 ?_ hs hs3 hM
    intro M' hM'3
    have hcont : Continuous (fun t => h_bjs (t - 1)) :=
      h_bjs_continuous.comp (continuous_id.sub continuous_const)
    have hsplit : ∫ t in s₀..M', h_bjs (t - 1) =
        (∫ t in s₀..3, h_bjs (t - 1)) + ∫ t in (3 : ℝ)..M', h_bjs (t - 1) :=
      (integral_add_adjacent_intervals (hcont.intervalIntegrable (μ := volume) s₀ (3 : ℝ))
        (hcont.intervalIntegrable (μ := volume) (3 : ℝ) M')).symm
    have h1 : ∫ t in s₀..3, h_bjs (t - 1) = (3 - s₀) * Real.exp (-2) := by
      have hEq : EqOn (fun t => h_bjs (t - 1)) (fun _ => Real.exp (-2)) (uIcc s₀ 3) := by
        intro t ht
        rw [uIcc_of_le hs₀3] at ht
        exact h_bjs_of_le_two (by linarith [ht.2])
      rw [integral_congr hEq, intervalIntegral.integral_const, smul_eq_mul]
    have h2 : ∫ t in (3 : ℝ)..M', h_bjs (t - 1) ≤ (921371 / 1000000 : ℝ) * Real.exp (-2) := by
      have h3M := integral_h_bjs_sub_one_at_three_mul_exp_two_le hM'3
      have hmul := mul_le_mul_of_nonneg_left h3M (Real.exp_pos (-2)).le
      rw [← mul_assoc, ← Real.exp_add] at hmul
      simpa [mul_comm] using hmul
    rw [h_bjs_of_two_to_three hs₀2 hs₀3]
    have hsum : ∫ t in s₀..M', h_bjs (t - 1) ≤ (3 - s₀ + 921371 / 1000000 : ℝ) * Real.exp (-2) := by
      linarith
    have hexp2 : Real.exp (-2) = Real.exp (s₀ - 2) * Real.exp (-s₀) := by
      rw [← Real.exp_add]; ring_nf
    rw [hexp2] at hsum
    have hmul : (3 - s₀ + 921371 / 1000000 : ℝ) * Real.exp (s₀ - 2) * Real.exp (-s₀) ≤
        κ * s₀ * Real.exp (-s₀) :=
      mul_le_mul_of_nonneg_right hend (Real.exp_pos (-s₀)).le
    linarith
  · have hs3' : 3 ≤ s := le_of_not_ge hs3
    have h3 := H_bjs_le_three hs3' hM
    have hmul : kappa3 * s * h_bjs s ≤ κ * s * h_bjs s :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hκ3 (by linarith)) (h_bjs_nonneg s)
    exact h3.trans hmul

theorem H_bjs_le_two {s M : ℝ} (hs : 2 ≤ s) (hM : s ≤ M) :
    ∫ t in s..M, h_bjs (t - 1) ≤ kappa2 * s * h_bjs s := by
  refine H_bjs_le_at_two_point_aux (by norm_num) (by norm_num) (by unfold kappa2; norm_num)
    (by unfold kappa2; norm_num) (by unfold kappa3 kappa2; norm_num) ?_ hs hM
  unfold kappa2; norm_num

theorem H_bjs_le_two_two {s M : ℝ} (hs : 22 / 10 ≤ s) (hM : s ≤ M) :
    ∫ t in s..M, h_bjs (t - 1) ≤ kappa22 * s * h_bjs s := by
  refine H_bjs_le_at_two_point_aux (by norm_num) (by norm_num) (by unfold kappa22; norm_num)
    (by unfold kappa22; norm_num) (by unfold kappa3 kappa22; norm_num) ?_ hs hM
  rw [show (22 / 10 : ℝ) - 2 = 1 / 5 by norm_num]
  have h1 := exp_one_fifth_lt
  unfold kappa22
  linarith

theorem H_bjs_le_two_four {s M : ℝ} (hs : 24 / 10 ≤ s) (hM : s ≤ M) :
    ∫ t in s..M, h_bjs (t - 1) ≤ kappa24 * s * h_bjs s := by
  refine H_bjs_le_at_two_point_aux (by norm_num) (by norm_num) (by unfold kappa24; norm_num)
    (by unfold kappa24; norm_num) (by unfold kappa3 kappa24; norm_num) ?_ hs hM
  rw [show (24 / 10 : ℝ) - 2 = 2 / 5 by norm_num]
  have h1 := exp_two_fifths_lt
  unfold kappa24
  nlinarith

theorem H_bjs_le_two_six {s M : ℝ} (hs : 26 / 10 ≤ s) (hM : s ≤ M) :
    ∫ t in s..M, h_bjs (t - 1) ≤ kappa26 * s * h_bjs s := by
  refine H_bjs_le_at_two_point_aux (by norm_num) (by norm_num) (by unfold kappa26; norm_num)
    (by unfold kappa26; norm_num) (by unfold kappa3 kappa26; norm_num) ?_ hs hM
  rw [show (26 / 10 : ℝ) - 2 = 3 / 5 by norm_num]
  have h1 := exp_three_fifths_lt
  unfold kappa26
  nlinarith

theorem H_bjs_le_two_eight {s M : ℝ} (hs : 28 / 10 ≤ s) (hM : s ≤ M) :
    ∫ t in s..M, h_bjs (t - 1) ≤ kappa28 * s * h_bjs s := by
  refine H_bjs_le_at_two_point_aux (by norm_num) (by norm_num) (by unfold kappa28; norm_num)
    (by unfold kappa28; norm_num) (by unfold kappa3 kappa28; norm_num) ?_ hs hM
  rw [show (28 / 10 : ℝ) - 2 = 4 / 5 by norm_num]
  have h1 := exp_four_fifths_lt
  unfold kappa28
  nlinarith

theorem H_bjs_three_le_tilde {s M : ℝ} (hs1 : 1 ≤ s) (hs3 : s ≤ 3) (hM : 3 ≤ M) :
    ∫ t in (3 : ℝ)..M, h_bjs (t - 1) ≤ kappaTilde * s * h_bjs s := by
  have h3M := integral_h_bjs_sub_one_at_three_mul_exp_two_le hM
  have hle : ∫ t in (3 : ℝ)..M, h_bjs (t - 1) ≤ kappaTilde * Real.exp (-2) := by
    have h1 := mul_le_mul_of_nonneg_left h3M (Real.exp_pos (-2)).le
    rw [← mul_assoc, ← Real.exp_add] at h1
    have h2 : ∫ t in (3 : ℝ)..M, h_bjs (t - 1) ≤ (921371 / 1000000 : ℝ) * Real.exp (-2) := by
      simpa [mul_comm] using h1
    have h3 : (921371 / 1000000 : ℝ) ≤ kappaTilde := by unfold kappaTilde; norm_num
    exact h2.trans (mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le)
  by_cases hs2 : s ≤ 2
  · rw [h_bjs_of_le_two hs2]
    have hmul : kappaTilde * Real.exp (-2) ≤ kappaTilde * s * Real.exp (-2) := by
      have hk : 0 ≤ kappaTilde := by unfold kappaTilde; norm_num
      have h1 : Real.exp (-2) ≤ s * Real.exp (-2) := by nlinarith [Real.exp_pos (-2 : ℝ)]
      calc kappaTilde * Real.exp (-2) ≤ kappaTilde * (s * Real.exp (-2)) :=
            mul_le_mul_of_nonneg_left h1 hk
        _ = kappaTilde * s * Real.exp (-2) := by ring
    exact hle.trans hmul
  · have hs2' : 2 ≤ s := le_of_not_ge hs2
    have h3 := H_bjs_le_three (le_refl 3) hM
    rw [h_bjs_of_three_le (le_refl 3), show kappa3 * 3 * ((3 / 3) * Real.exp (-3)) = 3 * kappa3 * Real.exp (-3) by ring] at h3
    rw [h_bjs_of_two_to_three hs2' hs3]
    -- On `[2, 3]`, `s * exp (-s)` is antitone, so `3 * exp (-3) ≤ s * exp (-s)`
    have hmono : 3 * Real.exp (-3) ≤ s * Real.exp (-s) := by
      let w : ℝ → ℝ := fun t => t * Real.exp (-t)
      have hw_deriv : ∀ t ∈ uIcc s 3, HasDerivAt w ((1 - t) * Real.exp (-t)) t := by
        intro t _
        have hneg : HasDerivAt (fun x : ℝ => -x) (-1) t := (hasDerivAt_id t).neg
        have hm := (hasDerivAt_id t).mul hneg.exp
        refine hm.congr_deriv ?_ |>.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
        simp only [id_eq]; ring
      have hcont_d : Continuous (fun t : ℝ => (1 - t) * Real.exp (-t)) := by fun_prop
      have hFTC := integral_eq_sub_of_hasDerivAt hw_deriv (hcont_d.intervalIntegrable s 3)
      have hnonpos : ∫ t in s..3, (1 - t) * Real.exp (-t) ≤ 0 := by
        have hpos : 0 ≤ -∫ t in s..3, (1 - t) * Real.exp (-t) := by
          rw [← intervalIntegral.integral_neg]
          refine intervalIntegral.integral_nonneg hs3 fun t ht => ?_
          have ht1 : 0 ≤ t - 1 := by linarith [ht.1]
          nlinarith [Real.exp_pos (-t)]
        linarith
      linarith
    have hk_le : kappa3 ≤ kappaTilde := by unfold kappa3 kappaTilde; norm_num
    calc ∫ t in (3 : ℝ)..M, h_bjs (t - 1)
        ≤ 3 * kappa3 * Real.exp (-3) := h3
      _ = kappa3 * (3 * Real.exp (-3)) := by ring
      _ ≤ kappaTilde * (s * Real.exp (-s)) := by
          refine mul_le_mul hk_le hmono (by positivity) (by unfold kappaTilde; norm_num)
      _ = kappaTilde * s * Real.exp (-s) := by ring

/-- **BJS v6 Lemma 10**: piecewise bounds `∫ t in s..M, h_bjs (t - 1) ≤ κ_{s₀} * s * h_bjs s`
for `s₀ ∈ {2, 2.2, 2.4, 2.6, 2.8, 3}` and `H(3) ≤ 0.9214 * s * h_bjs s` on `[1, 3]`. -/
theorem H_bjs_le :
    (∀ {s M : ℝ}, 2 ≤ s → s ≤ M → ∫ t in s..M, h_bjs (t - 1) ≤ (9607 / 10000 : ℝ) * s * h_bjs s) ∧
    (∀ {s M : ℝ}, 22 / 10 ≤ s → s ≤ M → ∫ t in s..M, h_bjs (t - 1) ≤ (9557 / 10000 : ℝ) * s * h_bjs s) ∧
    (∀ {s M : ℝ}, 24 / 10 ≤ s → s ≤ M → ∫ t in s..M, h_bjs (t - 1) ≤ (9457 / 10000 : ℝ) * s * h_bjs s) ∧
    (∀ {s M : ℝ}, 26 / 10 ≤ s → s ≤ M → ∫ t in s..M, h_bjs (t - 1) ≤ (9261 / 10000 : ℝ) * s * h_bjs s) ∧
    (∀ {s M : ℝ}, 28 / 10 ≤ s → s ≤ M → ∫ t in s..M, h_bjs (t - 1) ≤ (8914 / 10000 : ℝ) * s * h_bjs s) ∧
    (∀ {s M : ℝ}, 3 ≤ s → s ≤ M → ∫ t in s..M, h_bjs (t - 1) ≤ (8349 / 10000 : ℝ) * s * h_bjs s) ∧
    (∀ {s M : ℝ}, 1 ≤ s → s ≤ 3 → 3 ≤ M →
      ∫ t in (3 : ℝ)..M, h_bjs (t - 1) ≤ (9214 / 10000 : ℝ) * s * h_bjs s) :=
  ⟨fun hs hM => H_bjs_le_two hs hM,
   fun hs hM => H_bjs_le_two_two hs hM,
   fun hs hM => H_bjs_le_two_four hs hM,
   fun hs hM => H_bjs_le_two_six hs hM,
   fun hs hM => H_bjs_le_two_eight hs hM,
   fun hs hM => H_bjs_le_three hs hM,
   fun hs1 hs3 hM => H_bjs_three_le_tilde hs1 hs3 hM⟩

end ContractionBounds

end

end BuchstabSwitching
end SphMS

namespace SphMS
namespace BuchstabSwitching

open MeasureTheory intervalIntegral Set Filter

noncomputable section

/-! ### 3. Universal Exponential Decay of `fHat` (BJS v6 Lemma 8 / Nathanson Lemma 9.7) -/

section FHatDecay

/-- Valid decay sequence for `fHat n s ≤ 2 * e^2 * c_n^{n-1} * h_bjs s`. -/
def ValidDecaySeq (c_seq : ℕ → ℝ) : Prop :=
  (∀ n, 1 ≤ n → 0 < c_seq n ∧ c_seq n ≤ 9607 / 10000) ∧
    (∀ n s, 1 ≤ n → 1 ≤ s → fHat n s ≤ 2 * Real.exp 2 * (c_seq n) ^ (n - 1) * h_bjs s)

theorem fHat_two_eq_of_Icc {s : ℝ} (hs2 : 2 ≤ s) (hs4 : s ≤ 4) :
    fHat 2 s = (3 * Real.log (3 / (s - 1)) - (4 - s)) / s := by
  have htail := (fHat_tail_integral 1 le_rfl (s := s) (M := 4) (by norm_num)).1
    (by decide) hs2
  rw [htail]
  have hEq : EqOn (fun t => fHat 1 (t - 1)) (fun t => 3 * (1 / (t - 1)) - 1) (uIcc s 4) := by
    intro t ht
    rw [uIcc_of_le hs4] at ht
    dsimp only
    rw [fHat_one_of_Icc (by linarith [ht.1]) (by linarith [ht.2])]
    have ht1 : t - 1 ≠ 0 := by linarith [ht.1]
    field_simp [ht1]
  rw [integral_congr hEq]
  have hint1 : IntervalIntegrable (fun t => 3 * (1 / (t - 1))) volume s 4 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hs4]
    refine continuousOn_const.mul (continuousOn_const.div (continuousOn_id.sub continuousOn_const) ?_)
    intro t ht
    show t - 1 ≠ 0
    linarith [ht.1]
  have hint2 : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume s 4 := intervalIntegrable_const
  rw [intervalIntegral.integral_sub hint1 hint2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, smul_eq_mul, mul_one]
  have hlog_int : ∫ t in s..4, 1 / (t - 1) = Real.log 3 - Real.log (s - 1) := by
    have hd : ∀ t ∈ uIcc s 4, HasDerivAt (fun x : ℝ => Real.log (x - 1)) (1 / (t - 1)) t := by
      intro t ht
      rw [uIcc_of_le hs4] at ht
      have hsub : HasDerivAt (fun x : ℝ => x - 1) 1 t := by
        refine ((hasDerivAt_id t).sub_const (1 : ℝ)).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
      have ht1 : t - 1 ≠ 0 := by linarith [ht.1]
      simpa [one_div] using hsub.log ht1
    have hint : IntervalIntegrable (fun t => 1 / (t - 1)) volume s 4 := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hs4]
      exact continuousOn_const.div (continuousOn_id.sub continuousOn_const) fun t ht => by
        show t - 1 ≠ 0; linarith [ht.1]
    rw [integral_eq_sub_of_hasDerivAt hd hint]
    norm_num
  rw [hlog_int, Real.log_div (by norm_num) (by linarith)]
  ring

theorem fHat_two_le_exp_two_mul {s : ℝ} (hs2 : 2 ≤ s) :
    fHat 2 s ≤ Real.exp 2 * (9607 / 10000 : ℝ) * h_bjs s := by
  by_cases hs4 : 4 ≤ s
  · rw [fHat_support 2 (by omega) (by norm_num; exact hs4)]
    exact mul_nonneg (by positivity) (h_bjs_nonneg s)
  · have hs4' : s ≤ 4 := le_of_not_ge hs4
    have hanti := fHat_antitone 2 (by omega)
    have h2m : Real.exp 2 * Real.exp (-2) = 1 := by rw [← Real.exp_add]; norm_num
    have h2m3 : Real.exp 2 * Real.exp (-3) = Real.exp (-1) := by rw [← Real.exp_add]; norm_num
    by_cases hs22 : s ≤ 22 / 10
    · have hf : fHat 2 s ≤ fHat 2 2 :=
        hanti (by simp only [Set.mem_Ici]; norm_num) (by simp only [Set.mem_Ici]; linarith) hs2
      rw [fHat_two_eq_of_Icc (le_refl 2) (by norm_num), show (3 : ℝ) / (2 - 1) = 3 by norm_num] at hf
      have hf' : fHat 2 s ≤ 65 / 100 := by
        have := log_three_lt_eleven_tenths
        linarith
      rw [h_bjs_of_two_to_three hs2 (by linarith)]
      have hexp : Real.exp (-22 / 10 : ℝ) ≤ Real.exp (-s) := Real.exp_le_exp.mpr (by linarith)
      have h_rhs : (65 / 100 : ℝ) ≤ Real.exp 2 * (9607 / 10000 : ℝ) * Real.exp (-22 / 10 : ℝ) := by
        have hcomb : Real.exp 2 * Real.exp (-22 / 10 : ℝ) = Real.exp (-(1 / 5 : ℝ)) := by
          rw [← Real.exp_add]; ring_nf
        rw [mul_comm (Real.exp 2) _, mul_assoc, hcomb, Real.exp_neg, ← one_div]
        have hinv : (10000000 / 12214028 : ℝ) ≤ 1 / Real.exp (1 / 5 : ℝ) := by
          rw [le_div_iff₀ (Real.exp_pos _)]
          linarith [exp_one_fifth_lt]
        nlinarith
      calc fHat 2 s ≤ 65 / 100 := hf'
        _ ≤ Real.exp 2 * (9607 / 10000 : ℝ) * Real.exp (-22 / 10 : ℝ) := h_rhs
        _ ≤ Real.exp 2 * (9607 / 10000 : ℝ) * Real.exp (-s) :=
            mul_le_mul_of_nonneg_left hexp (by positivity)
    · have hs22' : 22 / 10 ≤ s := le_of_not_ge hs22
      by_cases hs25 : s ≤ 25 / 10
      · have hf : fHat 2 s ≤ fHat 2 (22 / 10) :=
          hanti (by simp only [Set.mem_Ici]; norm_num) (by simp only [Set.mem_Ici]; linarith) hs22'
        rw [fHat_two_eq_of_Icc (s := 22 / 10) (by norm_num) (by norm_num),
          show (3 : ℝ) / (22 / 10 - 1) = 5 / 2 by norm_num] at hf
        have hlog52 : Real.log (5 / 2 : ℝ) < 11 / 12 := by
          rw [Real.log_lt_iff_lt_exp (by norm_num)]
          have hpow : (5 / 2 : ℝ) ^ 12 < (Real.exp (11 / 12 : ℝ)) ^ 12 := by
            rw [← Real.exp_nat_mul]
            have h1 : (2.718 : ℝ) < Real.exp 1 := by linarith [exp_one_gt_d9']
            have h11 : (2.718 : ℝ) ^ 11 < (Real.exp 1) ^ 11 := pow_lt_pow_left₀ h1 (by norm_num) (by norm_num)
            rw [← Real.exp_nat_mul] at h11
            norm_num at h11 ⊢
            linarith
          exact lt_of_pow_lt_pow_left₀ 12 (Real.exp_pos _).le hpow
        have hf' : fHat 2 s ≤ 45 / 100 := by linarith
        rw [h_bjs_of_two_to_three (by linarith) (by linarith)]
        have hexp : Real.exp (-25 / 10 : ℝ) ≤ Real.exp (-s) := Real.exp_le_exp.mpr (by linarith)
        have h_rhs : (45 / 100 : ℝ) ≤ Real.exp 2 * (9607 / 10000 : ℝ) * Real.exp (-25 / 10 : ℝ) := by
          have hcomb : Real.exp 2 * Real.exp (-25 / 10 : ℝ) = Real.exp (-(1 / 2 : ℝ)) := by
            rw [← Real.exp_add]; ring_nf
          rw [mul_comm (Real.exp 2) _, mul_assoc, hcomb, Real.exp_neg, ← one_div]
          have hhalf : Real.exp (1 / 2 : ℝ) ≤ 165 / 100 := by
            have hpow : (Real.exp (1 / 2 : ℝ)) ^ 2 < (165 / 100 : ℝ) ^ 2 := by
              rw [← Real.exp_nat_mul]; norm_num
              linarith [exp_one_lt_d9']
            exact (lt_of_pow_lt_pow_left₀ 2 (by norm_num) hpow).le
          have hinv : (100 / 165 : ℝ) ≤ 1 / Real.exp (1 / 2 : ℝ) := by
            rw [le_div_iff₀ (Real.exp_pos _)]
            linarith
          nlinarith
        calc fHat 2 s ≤ 45 / 100 := hf'
          _ ≤ Real.exp 2 * (9607 / 10000 : ℝ) * Real.exp (-25 / 10 : ℝ) := h_rhs
          _ ≤ Real.exp 2 * (9607 / 10000 : ℝ) * Real.exp (-s) :=
              mul_le_mul_of_nonneg_left hexp (by positivity)
      · have hs25' : 25 / 10 ≤ s := le_of_not_ge hs25
        by_cases hs3 : s ≤ 3
        · have hf : fHat 2 s ≤ fHat 2 (25 / 10) :=
            hanti (by simp only [Set.mem_Ici]; norm_num) (by simp only [Set.mem_Ici]; linarith) hs25'
          rw [fHat_two_eq_of_Icc (s := 25 / 10) (by norm_num) (by norm_num),
            show (3 : ℝ) / (25 / 10 - 1) = 2 by norm_num] at hf
          have hf' : fHat 2 s ≤ 24 / 100 := by
            have := log_two_lt_seven_tenths
            linarith
          rw [h_bjs_of_two_to_three (by linarith) hs3]
          have hexp : Real.exp (-3 : ℝ) ≤ Real.exp (-s) := Real.exp_le_exp.mpr (by linarith)
          have h_rhs : (24 / 100 : ℝ) ≤ Real.exp 2 * (9607 / 10000 : ℝ) * Real.exp (-3 : ℝ) := by
            rw [mul_comm (Real.exp 2) _, mul_assoc, h2m3]
            have := exp_neg_one_gt
            nlinarith
          calc fHat 2 s ≤ 24 / 100 := hf'
            _ ≤ Real.exp 2 * (9607 / 10000 : ℝ) * Real.exp (-3 : ℝ) := h_rhs
            _ ≤ Real.exp 2 * (9607 / 10000 : ℝ) * Real.exp (-s) :=
                mul_le_mul_of_nonneg_left hexp (by positivity)
        · have hs3' : 3 ≤ s := le_of_not_ge hs3
          rw [fHat_two_eq_of_Icc (by linarith) hs4', h_bjs_of_three_le hs3']
          have hlog : Real.log (3 / (s - 1)) ≤ 3 / (s - 1) - 1 :=
            Real.log_le_sub_one_of_pos (div_pos (by norm_num) (by linarith))
          have hf_bd : (3 * Real.log (3 / (s - 1)) - (4 - s)) / s ≤ (4 - s) ^ 2 / (s * (s - 1)) := by
            have hs0 : 0 < s := by linarith
            have hs1 : 0 < s - 1 := by linarith
            have hid : (3 * (3 / (s - 1) - 1) - (4 - s)) / s = (4 - s) ^ 2 / (s * (s - 1)) := by
              field_simp [hs0.ne', hs1.ne']
              ring
            rw [← hid]
            exact div_le_div_of_nonneg_right (by linarith) hs0.le
          by_cases hs35 : s ≤ 35 / 10
          · have hf' : fHat 2 s ≤ 1 / 6 := by
              rw [fHat_two_eq_of_Icc (by linarith) hs4']
              have hnum : (4 - s) ^ 2 ≤ 1 := by nlinarith
              have hden : (6 : ℝ) ≤ s * (s - 1) := by nlinarith
              have h1 : (4 - s) ^ 2 / (s * (s - 1)) ≤ 1 / 6 :=
                div_le_div₀ (by norm_num) hnum (by norm_num) hden
              linarith
            have h_rhs : (1 / 6 : ℝ) ≤ Real.exp 2 * (9607 / 10000 : ℝ) * ((3 / s) * Real.exp (-s)) := by
              have h3s : (3 / (35 / 10) : ℝ) ≤ 3 / s :=
                div_le_div_of_nonneg_left (by norm_num) (by linarith) hs35
              have hexp : Real.exp (-35 / 10 : ℝ) ≤ Real.exp (-s) := Real.exp_le_exp.mpr (by linarith)
              have hcomb : Real.exp 2 * Real.exp (-35 / 10 : ℝ) = Real.exp (-3 / 2 : ℝ) := by
                rw [← Real.exp_add]; ring_nf
              have he32 : Real.exp (3 / 2 : ℝ) ≤ 45 / 10 := by
                have hpow : (Real.exp (3 / 2 : ℝ)) ^ 2 < (45 / 10 : ℝ) ^ 2 := by
                  rw [← Real.exp_nat_mul]; norm_num
                  have h3 : (Real.exp 1) ^ 3 < (27182818286 / 10000000000 : ℝ) ^ 3 :=
                    pow_lt_pow_left₀ exp_one_lt_d9' (Real.exp_pos 1).le (by norm_num)
                  rw [← Real.exp_nat_mul] at h3
                  norm_num at h3 ⊢
                  linarith
                exact (lt_of_pow_lt_pow_left₀ 2 (by norm_num) hpow).le
              have hinv : (10 / 45 : ℝ) ≤ Real.exp (-3 / 2 : ℝ) := by
                rw [show (-3 / 2 : ℝ) = -(3 / 2 : ℝ) by ring, Real.exp_neg, ← one_div,
                  le_div_iff₀ (Real.exp_pos _)]
                linarith
              have hprod : (1 / 6 : ℝ) ≤ (9607 / 10000 : ℝ) * (3 / (35 / 10)) * Real.exp (-3 / 2 : ℝ) := by
                nlinarith
              calc (1 / 6 : ℝ)
                  ≤ (9607 / 10000 : ℝ) * (3 / (35 / 10)) * Real.exp (-3 / 2 : ℝ) := hprod
                _ = Real.exp 2 * (9607 / 10000 : ℝ) * ((3 / (35 / 10)) * Real.exp (-35 / 10 : ℝ)) := by
                    rw [← hcomb]; ring
                _ ≤ Real.exp 2 * (9607 / 10000 : ℝ) * ((3 / s) * Real.exp (-s)) := by
                    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                    exact mul_le_mul h3s hexp (Real.exp_pos _).le (by positivity)
            have hf_le : fHat 2 s ≤ 1 / 6 := hf'
            rw [fHat_two_eq_of_Icc (by linarith) hs4'] at hf_le
            exact hf_le.trans h_rhs
          · have hs35' : 35 / 10 ≤ s := le_of_not_ge hs35
            have hf' : (4 - s) ^ 2 / (s * (s - 1)) ≤ 1 / 35 := by
              have hnum : (4 - s) ^ 2 ≤ 1 / 4 := by nlinarith
              have hden : (35 / 4 : ℝ) ≤ s * (s - 1) := by nlinarith
              have h1 : (4 - s) ^ 2 / (s * (s - 1)) ≤ (1 / 4) / (35 / 4) :=
                div_le_div₀ (by norm_num) hnum (by norm_num) hden
              linarith
            have h_rhs : (1 / 35 : ℝ) ≤ Real.exp 2 * (9607 / 10000 : ℝ) * ((3 / s) * Real.exp (-s)) := by
              have h3s : (3 / 4 : ℝ) ≤ 3 / s :=
                div_le_div_of_nonneg_left (by norm_num) (by linarith) hs4'
              have hexp : Real.exp (-4 : ℝ) ≤ Real.exp (-s) := Real.exp_le_exp.mpr (by linarith)
              have hcomb : Real.exp 2 * Real.exp (-4 : ℝ) = Real.exp (-2 : ℝ) := by
                rw [← Real.exp_add]; ring_nf
              have he2 : (10000000000 / 27182818286 : ℝ) ^ 2 ≤ Real.exp (-2 : ℝ) := by
                rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, exp_neg_nat_eq 2]
                exact pow_le_pow_left₀ (by norm_num) exp_neg_one_gt.le 2
              have hprod : (1 / 35 : ℝ) ≤ (9607 / 10000 : ℝ) * (3 / 4) * Real.exp (-2 : ℝ) := by
                nlinarith
              calc (1 / 35 : ℝ)
                  ≤ (9607 / 10000 : ℝ) * (3 / 4) * Real.exp (-2 : ℝ) := hprod
                _ = Real.exp 2 * (9607 / 10000 : ℝ) * ((3 / 4) * Real.exp (-4 : ℝ)) := by
                    rw [← hcomb]; ring
                _ ≤ Real.exp 2 * (9607 / 10000 : ℝ) * ((3 / s) * Real.exp (-s)) := by
                    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                    exact mul_le_mul h3s hexp (Real.exp_pos _).le (by positivity)
            linarith

private lemma fHat_le_bjs_strong :
    ∀ (n : ℕ), 2 ≤ n → ∀ {s : ℝ}, (Even n → 2 ≤ s) → (Odd n → 1 ≤ s) →
      fHat n s ≤ Real.exp 2 * (9607 / 10000 : ℝ) ^ (n - 1) * h_bjs s := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    intro s hev _
    simpa using fHat_two_le_exp_two_mul (hev (by decide))
  | succ m hm ih =>
    intro s hev hodd
    have hs1 : 1 ≤ s := by
      by_cases hm_ev : Even (m + 1)
      · exact (by norm_num : (1 : ℝ) ≤ 2).trans (hev hm_ev)
      · exact hodd (Nat.not_even_iff_odd.mp hm_ev)
    have hnot1 : ¬ s < 1 := not_lt.mpr hs1
    by_cases hs_supp : (m : ℝ) + 3 ≤ s
    · rw [fHat_support (m + 1) (by omega) (by push_cast; linarith)]
      exact mul_nonneg (by positivity) (h_bjs_nonneg s)
    · have hs_lt : s < (m : ℝ) + 3 := lt_of_not_ge hs_supp
      have hcont : Continuous (fun t => h_bjs (t - 1)) :=
        h_bjs_continuous.comp (continuous_id.sub continuous_const)
      have hf_cont : ContinuousOn (fun t => fHat m (t - 1)) (Set.Ici 2) :=
        (fHat_continuousOn m (by omega)).comp (continuousOn_id.sub continuousOn_const) fun t ht => by
          simp only [Set.mem_Ici] at ht ⊢; linarith
      set C : ℝ := Real.exp 2 * (9607 / 10000 : ℝ) ^ (m - 1)
      have hC_nn : 0 ≤ C := by positivity
      have hint_bound : ∀ u : ℝ, (Even m → 3 ≤ u) → (Odd m → 2 ≤ u) → u ≤ (m : ℝ) + 3 →
          ∫ t in u..((m : ℝ) + 3), fHat m (t - 1) ≤ C * ∫ t in u..((m : ℝ) + 3), h_bjs (t - 1) := by
        intro u hu_ev hu_odd hu_le
        have hi1 : IntervalIntegrable (fun t => fHat m (t - 1)) volume u ((m : ℝ) + 3) := by
          refine (hf_cont.mono fun t ht => ?_).intervalIntegrable
          rw [Set.mem_uIcc] at ht
          rcases ht with ⟨h1, _⟩ | ⟨h1, _⟩ <;> simp only [Set.mem_Ici]
          · have : 2 ≤ u := by
              by_cases hm_ev : Even m
              · linarith [hu_ev hm_ev]
              · exact hu_odd (Nat.not_even_iff_odd.mp hm_ev)
            linarith
          · linarith
        have hi2 : IntervalIntegrable (fun t => C * h_bjs (t - 1)) volume u ((m : ℝ) + 3) :=
          (continuous_const.mul hcont).intervalIntegrable _ _
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_mono_on hu_le hi1 hi2 fun t ht => ?_
        exact ih (fun hm_ev => by linarith [hu_ev hm_ev, ht.1])
          (fun hm_odd => by linarith [hu_odd hm_odd, ht.1])
      have hpow : Real.exp 2 * (9607 / 10000 : ℝ) ^ m = C * (9607 / 10000 : ℝ) := by
        dsimp [C]
        rw [show m = (m - 1) + 1 by omega, pow_succ]
        simp only [Nat.add_sub_cancel]
        ring
      by_cases hsucc_ev : Even (m + 1)
      · have hs2 : 2 ≤ s := hev hsucc_ev
        have hm_odd : Odd m := Nat.not_even_iff_odd.mp (Nat.even_add_one.mp hsucc_ev)
        have htail := (fHat_tail_integral m (by omega) (s := s) (M := (m : ℝ) + 3)
          le_rfl).1 hsucc_ev hs2
        rw [htail]
        have hI := hint_bound s (fun hm_ev => absurd hm_ev (Nat.not_even_iff_odd.mpr hm_odd))
          (fun _ => hs2) hs_lt.le
        have hH := H_bjs_le_two hs2 hs_lt.le
        have hs0 : 0 < s := by linarith
        calc (1 / s) * ∫ t in s..((m : ℝ) + 3), fHat m (t - 1)
            ≤ (1 / s) * (C * ∫ t in s..((m : ℝ) + 3), h_bjs (t - 1)) :=
              mul_le_mul_of_nonneg_left hI (by positivity)
          _ ≤ (1 / s) * (C * (kappa2 * s * h_bjs s)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hH hC_nn) (by positivity)
          _ = C * (9607 / 10000 : ℝ) * h_bjs s := by unfold kappa2; field_simp [hs0.ne']
          _ = Real.exp 2 * (9607 / 10000 : ℝ) ^ (m + 1 - 1) * h_bjs s := by
              rw [Nat.add_sub_cancel, hpow]
      · have hsucc_odd : Odd (m + 1) := Nat.not_even_iff_odd.mp hsucc_ev
        have hm_ev : Even m := Nat.not_odd_iff_even.mp (Nat.odd_add_one.mp hsucc_odd)
        by_cases hs3 : 3 ≤ s
        · have htail := (fHat_tail_integral m (by omega) (s := s) (M := (m : ℝ) + 3)
            le_rfl).2 hsucc_odd hs3
          rw [htail]
          have hI := hint_bound s (fun _ => hs3) (fun hm_odd => absurd hm_ev (Nat.not_even_iff_odd.mpr hm_odd)) hs_lt.le
          have hH := H_bjs_le_three hs3 hs_lt.le
          have hk3 : kappa3 ≤ (9607 / 10000 : ℝ) := by unfold kappa3; norm_num
          have hs0 : 0 < s := by linarith
          calc (1 / s) * ∫ t in s..((m : ℝ) + 3), fHat m (t - 1)
              ≤ (1 / s) * (C * ∫ t in s..((m : ℝ) + 3), h_bjs (t - 1)) :=
                mul_le_mul_of_nonneg_left hI (by positivity)
            _ ≤ (1 / s) * (C * (kappa3 * s * h_bjs s)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hH hC_nn) (by positivity)
            _ = C * kappa3 * h_bjs s := by field_simp [hs0.ne']
            _ ≤ C * (9607 / 10000 : ℝ) * h_bjs s :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk3 hC_nn) (h_bjs_nonneg s)
            _ = Real.exp 2 * (9607 / 10000 : ℝ) ^ (m + 1 - 1) * h_bjs s := by
                rw [Nat.add_sub_cancel, hpow]
        · have hs3' : s ≤ 3 := le_of_not_ge hs3
          obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
          have hmod : (k + 2) % 2 ≠ 0 := by
            intro h0; exact hsucc_ev (Nat.even_iff.mpr (by simpa [Nat.add_assoc] using h0))
          have hmax : max 3 s = 3 := max_eq_left hs3'
          have hdef : fHat (k + 2) s = (1 / s) * ∫ t in (3 : ℝ)..((k : ℝ) + 4), fHat (k + 1) (t - 1) := by
            rw [fHat]
            simp only [hnot1, ↓reduceIte, hmod, hmax]
          have hcast3 : ((k + 1 : ℕ) : ℝ) + 3 = (k : ℝ) + 4 := by push_cast; ring
          have hk3_le : (3 : ℝ) ≤ (k : ℝ) + 4 := by linarith
          have hI := hint_bound 3 (fun _ => le_refl 3)
            (fun hm_odd => absurd hm_ev (Nat.not_even_iff_odd.mpr hm_odd))
            (by push_cast; linarith)
          rw [hcast3] at hI
          have hH := H_bjs_three_le_tilde hs1 hs3' (M := (k : ℝ) + 4) hk3_le
          have hkt : kappaTilde ≤ (9607 / 10000 : ℝ) := by unfold kappaTilde; norm_num
          have hs0 : 0 < s := by linarith
          calc fHat (k + 1 + 1) s
              = (1 / s) * ∫ t in (3 : ℝ)..((k : ℝ) + 4), fHat (k + 1) (t - 1) := hdef
            _ ≤ (1 / s) * (C * ∫ t in (3 : ℝ)..((k : ℝ) + 4), h_bjs (t - 1)) :=
                mul_le_mul_of_nonneg_left hI (by positivity)
            _ ≤ (1 / s) * (C * (kappaTilde * s * h_bjs s)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hH hC_nn) (by positivity)
            _ = C * kappaTilde * h_bjs s := by field_simp [hs0.ne']
            _ ≤ C * (9607 / 10000 : ℝ) * h_bjs s :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hkt hC_nn) (h_bjs_nonneg s)
            _ = Real.exp 2 * (9607 / 10000 : ℝ) ^ (k + 1 + 1 - 1) * h_bjs s := by
                rw [Nat.add_sub_cancel, hpow]

/-- **BJS v6 Lemma 8 (Nathanson Lemma 9.7)**:
`fHat n s ≤ 2 * e^2 * (9607 / 10000) ^ (n - 1) * h_bjs s` for all `n ≥ 1` and `s ≥ 1`. -/
theorem fHat_le_bjs_universal :
    ∀ (n : ℕ) (s : ℝ), 1 ≤ n → 1 ≤ s →
      fHat n s ≤ 2 * Real.exp 2 * (9607 / 10000 : ℝ) ^ (n - 1) * h_bjs s := by
  intro n s hn hs1
  rcases eq_or_lt_of_le hn with rfl | hn2
  · simpa using fHat_one_le_h_bjs hs1
  · by_cases hev : Even n
    · by_cases hs2 : 2 ≤ s
      · have h := fHat_le_bjs_strong n hn2 (fun _ => hs2) (fun hodd => absurd hev (Nat.not_even_iff_odd.mpr hodd))
        have hnn : 0 ≤ Real.exp 2 * (9607 / 10000 : ℝ) ^ (n - 1) * h_bjs s := by
          have : 0 ≤ h_bjs s := h_bjs_nonneg s
          positivity
        linarith
      · have hs2' : s ≤ 2 := le_of_not_ge hs2
        obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
        have hnot1 : ¬ s < 1 := not_lt.mpr hs1
        have hnot21 : ¬ (2 : ℝ) < 1 := by norm_num
        have hmod : (m + 2) % 2 = 0 := Nat.even_iff.mp hev
        have hmax : max 2 s = 2 := max_eq_left hs2'
        have hs_def : fHat (m + 2) s = (1 / s) * ∫ t in (2 : ℝ)..((m : ℝ) + 4), fHat (m + 1) (t - 1) := by
          rw [fHat]; simp only [hnot1, ↓reduceIte, hmod, hmax]
        have h2_def : fHat (m + 2) 2 = (1 / 2) * ∫ t in (2 : ℝ)..((m : ℝ) + 4), fHat (m + 1) (t - 1) := by
          rw [fHat]; simp only [hnot21, ↓reduceIte, hmod, max_self]
        have hs0 : 0 < s := by linarith
        have hf_eq : fHat (m + 2) s = (2 / s) * fHat (m + 2) 2 := by
          rw [hs_def, h2_def]; field_simp [hs0.ne']
        have h2s : 2 / s ≤ 2 := div_le_self (by norm_num) hs1
        have hstrong := fHat_le_bjs_strong (m + 2) hn2 (fun _ => le_refl 2)
          (fun hodd => absurd hev (Nat.not_even_iff_odd.mpr hodd))
        have hh : h_bjs 2 = h_bjs s := by rw [h_bjs_of_le_two (le_refl 2), h_bjs_of_le_two hs2']
        rw [hf_eq]
        calc (2 / s) * fHat (m + 2) 2
            ≤ 2 * fHat (m + 2) 2 := mul_le_mul_of_nonneg_right h2s (fHat_nonneg _ _)
          _ ≤ 2 * (Real.exp 2 * (9607 / 10000 : ℝ) ^ (m + 2 - 1) * h_bjs 2) :=
              mul_le_mul_of_nonneg_left hstrong (by norm_num)
          _ = 2 * Real.exp 2 * (9607 / 10000 : ℝ) ^ (m + 2 - 1) * h_bjs s := by rw [hh]; ring
    · have h := fHat_le_bjs_strong n hn2 (fun hev' => absurd hev' hev) (fun _ => hs1)
      have hnn : 0 ≤ Real.exp 2 * (9607 / 10000 : ℝ) ^ (n - 1) * h_bjs s := by
        have : 0 ≤ h_bjs s := h_bjs_nonneg s
        positivity
      linarith

/-- Constant universal decay sequence `c_n = 9607 / 10000` (BJS v6 Lemma 8). -/
def constDecaySeq : ℕ → ℝ := fun _ => (9607 / 10000 : ℝ)

theorem validDecaySeq_const : ValidDecaySeq constDecaySeq := by
  refine ⟨fun n _ => ⟨by unfold constDecaySeq; norm_num, by unfold constDecaySeq; norm_num⟩, ?_⟩
  intro n s hn hs
  exact fHat_le_bjs_universal n s hn hs

end FHatDecay

end

end BuchstabSwitching
end SphMS
