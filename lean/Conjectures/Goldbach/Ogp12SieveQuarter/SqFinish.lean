import Conjectures.Goldbach.Ogp12SieveQuarter.SqRough
import Conjectures.Goldbach.Ogp12SieveShift.SsSFinish
import Conjectures.Goldbach.Ogp12SieveShift.SsSConstants

/- Richert weighting for the shifted sequence. The argument adapts the
   squarefree penalty count in Conjectures.QuadraticPrimes.FiSwitchedP6AndLargestPrime,
   using the cutoffs 1/56 and 0.289 and the index p of the shifted integer. -/
namespace Conjectures.Goldbach.Ogp12SieveQuarter_aux
open Conjectures.Goldbach.Ogp12SieveShift_aux
open Finset Filter Topology Ogp12ErdosTotal_aux
open Ogp12FiPrimes_aux (primeIntegral)
open scoped Classical
noncomputable section

lemma sq_richert_one {X p : ℕ} (hx : 1 < X)
    (hl : 100000 * Real.log 2 ≤ Real.log X)
    (hp : p ∈ sqRough X) (hs : Squarefree (sqN p))
    (h7 : 6 < (sqN p).primeFactorsList.length) :
    (3.5397:ℝ) ≤ ∑ q ∈ ssBlock X (1/56) 0.289 with q ∣ sqN p, ssWeight X q := by
  let n := sqN p
  have hX : (1:ℝ) < X := Nat.one_lt_cast.mpr hx
  have hX0 : (0:ℝ) < X := by linarith only [hX]
  have ha := (sqRough_mem.mp hp).1
  have hn : n ≤ 2 * X := by
    have h1 := sqN_le ha
    have h2 := sqA_mem.mp ha
    unfold n
    omega
  have hlog : Real.log n / Real.log X / 0.289 ≤ 3.4603 := by
    have h1 := Real.log_le_log (show 0 < (n:ℝ) by exact_mod_cast sqN_pos ha)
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
  rw [sqBlock_rough hp, sum_filter]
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

def sqRichBad (X : ℕ) :=
  (sqRough X).filter fun p => Squarefree (sqN p) ∧ 6 < (sqN p).primeFactorsList.length

lemma sq_richert_total {X : ℕ} (hx : 1 < X)
    (hl : 100000 * Real.log 2 ≤ Real.log X) :
    3.5397 * ((sqRichBad X).card:ℝ) ≤ sqPenalty X (sqRough X) (1/56) 0.289 := by
  rw [sqSwap]
  calc
    _ = ∑ _ ∈ sqRichBad X, (3.5397:ℝ) := by rw [sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ p ∈ sqRichBad X, ∑ q ∈ ssBlock X (1/56) 0.289 with q ∣ sqN p, ssWeight X q := by
      refine sum_le_sum fun p hp => ?_
      obtain ⟨h1,h2,h3⟩ := mem_filter.mp hp
      exact sq_richert_one hx hl h1 h2 h3
    _ ≤ _ := by
      refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun p _ _ => ?_
      exact sum_nonneg fun q hq => (ssWeight_mem hx (mem_filter.mp hq).1 (by norm_num) le_rfl).1

lemma sq_richert_count (X : ℕ) :
    ((sqRough X).card : ℝ) ≤
      (((sqRough X).filter fun p => Squarefree (sqN p) ∧
        (sqN p).primeFactorsList.length ≤ 6).card:ℝ) +
      ((((sqRough X).filter fun p => ¬ Squarefree (sqN p)).card:ℝ) + (sqRichBad X).card) := by
  let good := (sqRough X).filter fun p => Squarefree (sqN p) ∧
    (sqN p).primeFactorsList.length ≤ 6
  let ns := (sqRough X).filter fun p => ¬ Squarefree (sqN p)
  have hu : sqRough X ⊆ good ∪ (ns ∪ sqRichBad X) := by
    intro p hp
    rw [mem_union,mem_union]
    by_cases hs : Squarefree (sqN p)
    · rcases le_or_gt (sqN p).primeFactorsList.length 6 with h|h
      · exact .inl (mem_filter.mpr ⟨hp,hs,h⟩)
      · exact .inr (.inr (mem_filter.mpr ⟨hp,hs,h⟩))
    · exact .inr (.inl (mem_filter.mpr ⟨hp,hs⟩))
  have he := (card_le_card hu).trans ((card_union_le _ _).trans
    (Nat.add_le_add (le_refl good.card) (card_union_le ns (sqRichBad X))))
  exact_mod_cast he

theorem sq_finish (h : SsVolume)
    (hdata : ∀ᶠ X : ℕ in atTop,
      0.9994 * sqScale X ≤ ((sqRough X).card:ℝ) ∧
      sqPenalty X (sqRough X) (1/56) 0.102 ≤ 1.6462 * sqScale X ∧
      sqPenalty X (sqRough X) 0.102 0.289 ≤ 1.2955 * sqScale X ∧
      (((sqRough X).filter (fun p => ¬ Squarefree (sqN p))).card:ℝ) ≤ 0.00005 * sqScale X) :
    ∀ᶠ X : ℕ in atTop, 5.27 * ssS 1 * psi 1 * primeIntegral X / (2 * Real.log X) ≤
      (((sqRough X).filter fun p => Squarefree (sqN p) ∧
        (sqN p).primeFactorsList.length ≤ 6).card:ℝ) := by
  filter_upwards [hdata, ss_richert_scale h (by decide : (1:ℤ) ≠ 0), sqScale_pos h, eventually_gt_atTop 1,
    ssLog.eventually (eventually_ge_atTop (100000 * Real.log 2))] with X hd hs hm hx hl
  obtain ⟨h1,h2,h3,h4⟩ := hd
  have hb := sq_richert_total hx hl
  rw [sqWeight_split] at hb
  have hlow : 5.27 * ssS 1 * psi 1 * primeIntegral X / (2 * Real.log X) ≤
      0.1682 * sqScale X := by
    rw [sqScale, mul_comm 2, ← div_div]
    linarith
  exact hlow.trans (by linarith only [hm, h1,h2,h3,h4,hb,sq_richert_count X])

end
end Conjectures.Goldbach.Ogp12SieveQuarter_aux
