import Conjectures.Goldbach.Ogp12FactorPrimes.FpAFirst
import Conjectures.Goldbach.Ogp12FactorPrimes.FpPSecond
import Conjectures.Goldbach.Ogp12FiPrimes.Core

/- The loss from the first logarithmic weight is bounded before taking
   the modulus sum. This lets us reuse the averaged boundary estimate. -/
namespace Conjectures.Goldbach.Ogp12FactorPrimes_aux

open Conjectures.Goldbach.Ogp12FiWeighted_aux
open Conjectures.Goldbach.Ogp12FiPrimes_aux
open Conjectures.Goldbach.Ogp12FactorWeighted_aux
open Finset Filter ArithmeticFunction MeasureTheory Topology
noncomputable section

def FpEndpoint1 (θ σ : ℝ) : Prop := ∀ j : ℕ, ∀ᶠ X : ℝ in atTop, ∀ c : ℕ,
  ∑ q ∈ fwModuli X θ σ, unweightedErr X q c ≤ X / Real.log X ^ j

lemma fp_loss (X : ℝ) (q c : ℕ) :
    |unweightedMass X q c - ∑ z ∈ fwPrimitivePairs X q c, unweightedWeight z| ≤
    2 * |mass X q c - ∑ z ∈ fwPrimitivePairs X q c, weight z| := by
  have hs : fwPrimitivePairs X q c ⊆ pairs X q c :=
    (show fwPrimitivePairs X q c ⊆ fwRetained X q c from filter_subset _ _).trans (filter_subset _ _)
  rw [unweightedMass,mass,← sum_sdiff_eq_sub hs,← sum_sdiff_eq_sub hs,
    abs_of_nonneg (sum_nonneg fun z _ => unweightedWeight_nonneg z),
    abs_of_nonneg (sum_nonneg fun z _ => weight_nonneg z),mul_sum]
  exact sum_le_sum fun z _ => unweightedWeight_le_two_weight z

theorem fpPrimitive_split {X α β : ℝ} (hx : 1 ≤ X) (hb' : β ≤ 7/16) (ha : 0 ≤ α) (hb : 0 ≤ β) (q c : ℕ) :
    ∑ z ∈ fwPrimitivePairs X q c, unweightedWeight z = fpFirstSum X α β q c + fpSecondSum X α β q c := by
  have hu : 1 ≤ fwSmallCut X β := Nat.le_floor (by simpa using Real.one_le_rpow hx hb)
  have hv : 1 ≤ fwLargeCut X α := Nat.le_floor (by simpa using Real.one_le_rpow hx ha)
  rw [fpFirstSum, fpSecondSum, ← sum_add_distrib]
  refine sum_congr rfl fun z hz => ?_
  have hr := (mem_filter.mp hz).1
  rw [unweightedWeight, ite_eq_left (mem_filter.mp hr).2.1,
    vaughan hu hv (fwRetained_size hx hb' hr)]

lemma fp_nonunit {X θ : ℝ} (hx : 4 ≤ X) (hl : 1 ≤ Real.log X) (hθ : θ ≤ 1 / 2)
    {q c : ℕ} (hq : q ∈ moduli X θ) (hc : ¬ c.Coprime q) : unweightedErr X q c ≤ 2 * fwLoss X := by
  have hx1 : 1 ≤ X := by linarith
  have hq' := (mem_moduli hx1).mp hq
  have hqx : (q : ℝ) ≤ Real.sqrt X := by
    rw [Real.sqrt_eq_rpow]
    exact hq'.2.trans (Real.rpow_le_rpow_of_exponent_le hx1 hθ)
  rw [unweightedErr, unweightedMain, density, ite_eq_right hc, zero_mul, sub_zero, abs_of_nonneg (unweightedMass_nonneg _ _ _)]
  exact (unweightedMass_le_two_mass X q c).trans (mul_le_mul_of_nonneg_left
    (nonunit_mass hx hl hq'.1 hqx hc) (by norm_num))

theorem fp_budget {X θ σ α β : ℝ} (hx : 4 ≤ X) (hl : 1 ≤ Real.log X)
    (hθ : θ ≤ 1 / 2) (ha : 0 ≤ α) (hb : 0 ≤ β) (hb' : β ≤ 7/16) (c : ℕ) :
    ∑ q ∈ fwModuli X θ σ, unweightedErr X q c ≤
      2 * ((∑ q ∈ moduli X θ, |mass X q c - fwTrimmed X q c|) +
        ∑ _q ∈ moduli X θ, fwLoss X) +
      ((∑ q ∈ unitModuli X θ (fun _ => c), |fpFirstSum X α β q c - unweightedMain X q c|) +
        ∑ q ∈ fwUnits X θ σ c, |fpSecondSum X α β q c|) := by
  have hx' : 1 ≤ X := by linarith
  have hl' : 0 < Real.log X := by linarith
  have hL : 0 ≤ fwLoss X := by unfold fwLoss; positivity
  have hs : fwModuli X θ σ ⊆ moduli X θ := fw_all hx'
  have hsu : fwUnits X θ σ c ⊆ unitModuli X θ (fun _ => c) :=
    fun _ hq => mem_filter.mpr ⟨hs (mem_filter.mp hq).1,(mem_filter.mp hq).2⟩
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left (add_le_add (sum_le_sum_of_subset_of_nonneg hs
    (fun _ _ _ => abs_nonneg _)) (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => hL))) (by norm_num))
    (add_le_add (sum_le_sum_of_subset_of_nonneg hsu (fun _ _ _ => abs_nonneg _)) le_rfl))
  rw [← sum_add_distrib, ← sum_add_distrib, mul_sum, fwUnits, sum_filter, ← sum_add_distrib]
  refine sum_le_sum fun q hq => ?_
  split
  next =>
    have hh : |fwTrimmed X q c - ∑ z ∈ fwPrimitivePairs X q c, weight z| ≤ fwLoss X := by
      refine (fwPrimitive_error hx hl q c).trans ?_
      unfold fwLoss
      gcongr
      norm_num
    refine (abs_sub_le _ (fpFirstSum X α β q c + fpSecondSum X α β q c) _).trans
      (add_le_add ?_ ?_)
    · rw [← fpPrimitive_split hx' hb' ha hb q c]
      refine (fp_loss X q c).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
      exact (abs_sub_le _ (fwTrimmed X q c) _).trans (add_le_add le_rfl hh)
    rw [add_sub_right_comm]
    exact abs_add_le _ _
  next hc =>
    rw [add_zero]
    exact (fp_nonunit hx hl hθ (hs hq) hc).trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (abs_nonneg _)) (by norm_num))

theorem fp_endpoint1 {θ σ α β : ℝ} (h : Region θ σ)
    (ha : 9/16 < α) (hb : 0 < β) (hb' : θ + β < 7/48)
    (ht : FwTrim θ) (hi : UnitEstimate θ fun X q c => fpFirstSum X α β q c - unweightedMain X q c)
    (hii : FpTypeII θ σ α β) : FpEndpoint1 θ σ := by
  have hθ : θ < 1/2 := by linarith [h.right]
  intro j
  filter_upwards [eventually_ge_atTop 4, log_large 6, fw_loss_negligible hθ (j + 1),
    ht (j + 1), hi (j + 1), hii (j + 1)] with X hx hl he ht' hi' hii'
  intro c
  have hx0 : 0 < X := by linarith
  have hl0 : 0 < Real.log X := by linarith
  refine (fp_budget hx (by linarith) hθ.le (show 0 ≤ α by linarith) hb.le
    (by linarith [h.left]) c).trans ((add_le_add (mul_le_mul_of_nonneg_left (add_le_add (ht' (fun _ => c)) he) (by norm_num))
    (add_le_add (hi' (fun _ => c)) (hii' c))).trans ?_)
  rw [pow_succ]
  field_simp
  linarith

end
end Conjectures.Goldbach.Ogp12FactorPrimes_aux
