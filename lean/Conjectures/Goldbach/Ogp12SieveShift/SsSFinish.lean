import Conjectures.Goldbach.Ogp12SieveShift.SsRough
import Conjectures.Goldbach.Ogp12SieveShift.SsSConstants

/- Richert weighting for the shifted sequence. The argument adapts the
   squarefree penalty count in Conjectures.QuadraticPrimes.FiSwitchedP6AndLargestPrime,
   using the cutoffs 1/56 and 0.289 and the index p of the shifted integer. -/
namespace Conjectures.Goldbach.Ogp12SieveShift_aux
open Finset Filter Topology Ogp12ErdosTotal_aux
open Ogp12FiPrimes_aux (primeIntegral)
open scoped Classical
noncomputable section

lemma ss_richert_one {X p : ℕ} {c : ℤ} (hx : 1 < X)
    (hl : 100000 * Real.log 2 ≤ Real.log X)
    (hp : p ∈ ssRough c X) (hs : Squarefree (ssN c p))
    (h7 : 6 < (ssN c p).primeFactorsList.length) :
    (3.5397:ℝ) ≤ ∑ q ∈ ssBlock X (1/56) 0.289 with q ∣ ssN c p, ssWeight X q := by
  let n := ssN c p
  have hX : (1:ℝ) < X := Nat.one_lt_cast.mpr hx
  have hX0 : (0:ℝ) < X := by linarith only [hX]
  have ha := (ssRough_mem.mp hp).1
  have hn : n ≤ 2 * X := by
    have h1 := ssN_le ha
    have h2 := ssA_mem.mp ha
    unfold n
    omega
  have hlog : Real.log n / Real.log X / 0.289 ≤ 3.4603 := by
    have h1 := Real.log_le_log (show 0 < (n:ℝ) by exact_mod_cast ssN_pos ha)
      (show (n:ℝ) ≤ 2 * X by exact_mod_cast hn)
    rw [Real.log_mul (by norm_num) hX0.ne'] at h1
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < 0.289), div_le_iff₀ (Real.log_pos hX)]
    linarith only [h1,hl,Real.log_pos hX]
  have hcard : n.primeFactorsList.length = n.primeFactors.card := by
    rw [← ArithmeticFunction.cardFactors_apply]
    exact ((ArithmeticFunction.cardDistinctFactors_eq_cardFactors_iff_squarefree
      hs.ne_zero).mpr hs).symm.trans ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors
  have hnum : 7 ≤ (n.primeFactors.card:ℝ) := by
    rw [← hcard]
    exact_mod_cast Nat.succ_le_of_lt h7
  have hsum : (∑ q ∈ n.primeFactors, Real.log (q:ℝ)) = Real.log n := by
    rw [← Real.log_prod (s := n.primeFactors) (f := fun q => (q : ℝ))
      (fun q hq => Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hq).ne_zero),
      ← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hs]
  rw [ssBlock_rough hp, sum_filter]
  calc
    (3.5397:ℝ) ≤ (n.primeFactors.card:ℝ) - Real.log n / Real.log X / 0.289 := by
      linarith only [hnum,hlog]
    _ = ∑ q ∈ n.primeFactors, ssWeight X q := by
      unfold ssWeight ssT
      rw [sum_sub_distrib, ← sum_div, ← sum_div, hsum, sum_const, nsmul_eq_mul, mul_one]
    _ ≤ _ := by
      refine sum_le_sum fun q _ => ?_
      split_ifs with hq
      · exact le_rfl
      · have hge : (X:ℝ)^(0.289:ℝ) ≤ q := le_of_not_gt hq
        have hh := Real.log_le_log (Real.rpow_pos_of_pos hX0 _) hge
        rw [Real.log_rpow hX0] at hh
        exact sub_nonpos.mpr ((one_le_div (by norm_num : (0:ℝ)<0.289)).mpr
          ((le_div_iff₀ (Real.log_pos hX)).mpr hh))

def ssRichBad (c : ℤ) (X : ℕ) :=
  (ssRough c X).filter fun p => Squarefree (ssN c p) ∧ 6 < (ssN c p).primeFactorsList.length

lemma ss_richert_total {X : ℕ} (c : ℤ) (hx : 1 < X)
    (hl : 100000 * Real.log 2 ≤ Real.log X) :
    3.5397 * ((ssRichBad c X).card:ℝ) ≤ ssPenalty c X (ssRough c X) (1/56) 0.289 := by
  rw [ssSwap]
  calc
    _ = ∑ _ ∈ ssRichBad c X, (3.5397:ℝ) := by rw [sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ p ∈ ssRichBad c X, ∑ q ∈ ssBlock X (1/56) 0.289 with q ∣ ssN c p, ssWeight X q := by
      refine sum_le_sum fun p hp => ?_
      obtain ⟨h1,h2,h3⟩ := mem_filter.mp hp
      exact ss_richert_one hx hl h1 h2 h3
    _ ≤ _ := by
      refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun p _ _ => ?_
      exact sum_nonneg fun q hq => (ssWeight_mem hx (mem_filter.mp hq).1 (by norm_num) le_rfl).1

lemma ss_richert_count (c : ℤ) (X : ℕ) :
    ((ssRough c X).card : ℝ) ≤
      (((ssRough c X).filter fun p => Squarefree (ssN c p) ∧
        (ssN c p).primeFactorsList.length ≤ 6).card:ℝ) +
      ((((ssRough c X).filter fun p => ¬ Squarefree (ssN c p)).card:ℝ) + (ssRichBad c X).card) := by
  let good := (ssRough c X).filter fun p => Squarefree (ssN c p) ∧
    (ssN c p).primeFactorsList.length ≤ 6
  let ns := (ssRough c X).filter fun p => ¬ Squarefree (ssN c p)
  have hu : ssRough c X ⊆ good ∪ (ns ∪ ssRichBad c X) := by
    intro p hp
    rw [mem_union,mem_union]
    by_cases hs : Squarefree (ssN c p)
    · rcases le_or_gt (ssN c p).primeFactorsList.length 6 with h|h
      · exact .inl (mem_filter.mpr ⟨hp,hs,h⟩)
      · exact .inr (.inr (mem_filter.mpr ⟨hp,hs,h⟩))
    · exact .inr (.inl (mem_filter.mpr ⟨hp,hs⟩))
  have he := (card_le_card hu).trans ((card_union_le _ _).trans
    (Nat.add_le_add (le_refl good.card) (card_union_le ns (ssRichBad c X))))
  exact_mod_cast he

lemma ss_richert_scale (h : SsVolume) {c : ℤ} (hc : c ≠ 0) :
    ∀ᶠ X : ℕ in atTop,
      5.27 * ssS c * psi 1 * primeIntegral X / Real.log X ≤ 0.1682 * ssScale c X := by
  have hs := (ssRatio_lim hc).1
  have hv : 31.35 * ssS c < 56 * (Real.exp (-Real.eulerMascheroniConstant) * ssS c) := by
    linarith only [hs, mul_le_mul_of_nonneg_right ss_exp_neg_gamma hs.le]
  filter_upwards [(tendsto_order.mp (ssV_scaled hc)).1 _ hv, ssBase_pos h,
    ssLog.eventually (eventually_gt_atTop 0)] with X hvX hb hl
  change 31.35 * ssS c < Real.log X * ssV c (ssZ X) at hvX
  rw [div_le_iff₀ hl, mul_assoc (5.27 * ssS c), ← ssBase, ssScale]
  linarith only [mul_le_mul_of_nonneg_right hvX.le hb.le, mul_pos hs hb]

theorem ss_finish (h : SsVolume) {c : ℤ} (hc : c ≠ 0)
    (hdata : ∀ᶠ X : ℕ in atTop,
      0.9994 * ssScale c X ≤ ((ssRough c X).card:ℝ) ∧
      ssPenalty c X (ssRough c X) (1/56) 0.102 ≤ 1.6462 * ssScale c X ∧
      ssPenalty c X (ssRough c X) 0.102 0.289 ≤ 1.2955 * ssScale c X ∧
      (((ssRough c X).filter (fun p => ¬ Squarefree (ssN c p))).card:ℝ) ≤ 0.00005 * ssScale c X) :
    ∀ᶠ X : ℕ in atTop, 5.27 * ssS c * psi 1 * primeIntegral X / Real.log X ≤
      (((ssRough c X).filter fun p => Squarefree (ssN c p) ∧
        (ssN c p).primeFactorsList.length ≤ 6).card:ℝ) := by
  filter_upwards [hdata, ss_richert_scale h hc, ssScale_pos h c, eventually_gt_atTop 1,
    ssLog.eventually (eventually_ge_atTop (100000 * Real.log 2))] with X hd hs hm hx hl
  obtain ⟨h1,h2,h3,h4⟩ := hd
  have hb := ss_richert_total c hx hl
  rw [ssWeight_split] at hb
  exact hs.trans (by linarith only [hm, h1,h2,h3,h4,hb,ss_richert_count c X])

end
end Conjectures.Goldbach.Ogp12SieveShift_aux
