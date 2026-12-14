import Conjectures.Goldbach.Ogp12FactorPrimes.FpTrivial
import Conjectures.Goldbach.Ogp12FactorPrimes.FpMesh

namespace Conjectures.Goldbach.Ogp12FactorPrimes_aux

open Conjectures.Goldbach.Ogp12FiWeighted_aux
open Conjectures.Goldbach.Ogp12FiPrimes_aux
open Conjectures.Goldbach.Ogp12FactorWeighted_aux
open Finset Filter ArithmeticFunction MeasureTheory Topology
noncomputable section

set_option maxRecDepth 4096 in
set_option maxHeartbeats 950000 in
theorem fp_prime_endpoint {θ σ : ℝ} (hs : Region θ σ)
    (hp : ∀ ξ γ, Region ξ γ → FpEndpoint1 ξ γ) : FpEndpoint θ σ := by
  have hθ : 0 ≤ θ := by linarith [hs.left]
  have hθ' := hs.right
  obtain ⟨η,ξ,γ,hη,hη',hξ,ha,hb⟩ := hs.enlarge
  intro j
  let m := j + 18
  filter_upwards [eventually_ge_atTop 4, log_large (trivialConst + 10),
    (tendsto_rpow_atTop hη).eventually (eventually_ge_atTop 3),
    power_saving hη' 1 m 0,
    power_saving (by linarith : θ < 1) 16 2 (j + 2),
    power_saving (by linarith : 1 / 2 + θ < 1) 68 3 (j + 2),
    fp_endpoint1_transfer hη hξ ha hb (hp ξ γ hξ) (j + 2)]
    with X hx hl hη3 hpow hth1 hth2 htr
  intro c
  have hx0 : 0 < X := by linarith
  have hx1 : 1 ≤ X := by linarith
  have htc := trivialConst_pos
  have hsub : fwModuli X θ σ ⊆ moduli X θ := fw_all hx1
  have hl1 : 1 ≤ Real.log X := by linarith
  have hlog0 : 0 < Real.log X := by linarith
  let Y := X / Real.log X ^ m
  have hY_ge_eta : X ^ η ≤ Y := by
    rw [one_mul, pow_zero, div_one] at hpow
    exact (le_div_iff₀ (by positivity)).mpr (by linarith [hpow])
  have h3Y : 3 ≤ Y := hη3.trans hY_ge_eta
  have hYX : Y ≤ X := div_le_self hx0.le (one_le_pow₀ hl1)
  have h3X : 3 ≤ X := h3Y.trans hYX
  have hstep1 : ∑ q ∈ fwModuli X θ σ, |deweightedMass X q c - 2 * primeMain X q c| ≤
      (∑ q ∈ fwModuli X θ σ, unweightedErr X q c) / Real.log X +
        ∫ t in (3 : ℝ)..X, (∑ q ∈ fwModuli X θ σ, unweightedErr t q c) / (t * Real.log t ^ 2) := by
    have hhi : ∀ q ∈ fwModuli X θ σ, IntervalIntegrable
        (fun t : ℝ => unweightedErr t q c / (t * Real.log t ^ 2)) volume 3 X :=
      fun q hq => intervalIntegrable_unweightedErr le_rfl h3X (mem_Icc.mp (fw_all hx1 hq)).1 c
    calc
      _ ≤ ∑ q ∈ fwModuli X θ σ, (unweightedErr X q c / Real.log X +
            ∫ t in (3 : ℝ)..X, unweightedErr t q c / (t * Real.log t ^ 2)) :=
        sum_le_sum fun q hq => deweighted_sub_two_primeMain_le hx (mem_Icc.mp (fw_all hx1 hq)).1 c
      _ = (∑ q ∈ fwModuli X θ σ, unweightedErr X q c) / Real.log X +
            ∫ t in (3 : ℝ)..X, ∑ q ∈ fwModuli X θ σ, unweightedErr t q c / (t * Real.log t ^ 2) := by
        rw [sum_add_distrib, ← sum_div, intervalIntegral.integral_finsetSum hhi]
      _ = _ := by
        congr 1
        refine intervalIntegral.integral_congr fun t _ => (sum_div _ _ _).symm
  have hint_all : ∀ a b : ℝ, 3 ≤ a → a ≤ b → b ≤ X →
      IntervalIntegrable (fun t : ℝ => (∑ q ∈ fwModuli X θ σ, unweightedErr t q c) / (t * Real.log t ^ 2))
        volume a b := by
    intro a b ha hab _
    have hsum : IntervalIntegrable
        (fun t : ℝ => ∑ q ∈ fwModuli X θ σ, unweightedErr t q c / (t * Real.log t ^ 2)) volume a b := by
      have hfun : (∑ q ∈ fwModuli X θ σ, fun t : ℝ => unweightedErr t q c / (t * Real.log t ^ 2)) =
          (fun t : ℝ => ∑ q ∈ fwModuli X θ σ, unweightedErr t q c / (t * Real.log t ^ 2)) := by
        funext t; exact Finset.sum_apply t _ _
      rw [← hfun]
      exact IntervalIntegrable.sum (fwModuli X θ σ)
        fun q hq => intervalIntegrable_unweightedErr ha hab (mem_Icc.mp (fw_all hx1 hq)).1 c
    exact hsum.congr fun t _ => (sum_div _ _ _).symm
  have hsplit_int :
      (∫ t in (3 : ℝ)..X, (∑ q ∈ fwModuli X θ σ, unweightedErr t q c) / (t * Real.log t ^ 2)) =
      (∫ t in (3 : ℝ)..Y, (∑ q ∈ fwModuli X θ σ, unweightedErr t q c) / (t * Real.log t ^ 2)) +
      (∫ t in Y..X, (∑ q ∈ fwModuli X θ σ, unweightedErr t q c) / (t * Real.log t ^ 2)) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hint_all 3 Y le_rfl h3Y hYX) (hint_all Y X h3Y hYX le_rfl)).symm
  have hlow_int :
      (∫ t in (3 : ℝ)..Y, (∑ q ∈ fwModuli X θ σ, unweightedErr t q c) / (t * Real.log t ^ 2)) ≤
      trivialConst * Y * Real.log X ^ 16 + 16 * X ^ θ * Real.log X ^ 2 := by
    have hg1 : IntervalIntegrable (fun _ : ℝ => trivialConst * Real.log X ^ 16) volume 3 Y :=
      intervalIntegrable_const
    have hg2 : IntervalIntegrable (fun t : ℝ => (16 * X ^ θ * Real.log X ^ 2) * (1 / (t * Real.log t ^ 2)))
        volume 3 Y := by
      have hcont : ContinuousOn (fun t : ℝ => 1 / (t * Real.log t ^ 2)) (Set.uIcc 3 Y) := by
        rw [Set.uIcc_of_le h3Y]
        intro t ht
        have ht1 : 1 < t := by linarith [ht.1]
        exact (continuousAt_const.div
          (continuousAt_id.mul ((Real.continuousAt_log (by linarith)).pow 2))
          (mul_ne_zero (by linarith) (pow_ne_zero 2 (Real.log_pos ht1).ne'))).continuousWithinAt
      exact hcont.intervalIntegrable.const_mul _
    have hmono := intervalIntegral.integral_mono_on h3Y (hint_all 3 Y le_rfl h3Y hYX) (hg1.add hg2)
      (fun t ht => by
        have ht3 : 3 ≤ t := ht.1
        have htX : t ≤ X := ht.2.trans hYX
        have hlt : 1 ≤ Real.log t := one_le_log_three.trans (Real.log_le_log (by norm_num) ht3)
        have hden : 0 < t * Real.log t ^ 2 := by positivity
        have htriv : ∑ q ∈ fwModuli X θ σ, unweightedErr t q c ≤
            trivialConst * t * Real.log X ^ 16 + 16 * X ^ θ * Real.log X ^ 2 :=
          (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => abs_nonneg _)).trans
            (fp_trivial hx hl1 hθ hθ' ht3 htX (fun _ => c))
        refine (div_le_div_of_nonneg_right htriv hden.le).trans ?_
        rw [add_div]
        refine add_le_add ?_ (le_of_eq (by ring))
        rw [div_le_iff₀ hden]
        nlinarith [one_le_pow₀ hlt (n := 2), show 0 ≤ trivialConst * t * Real.log X ^ 16 by positivity])
    rw [intervalIntegral.integral_add hg1 hg2, intervalIntegral.integral_const, smul_eq_mul,
      intervalIntegral.integral_const_mul] at hmono
    have hinv : ∫ t in (3 : ℝ)..Y, 1 / (t * Real.log t ^ 2) ≤ 1 := by
      refine (integral_inv_t_log_sq_le (by norm_num : (2 : ℝ) ≤ 3) h3Y).trans ?_
      rw [div_le_one (by linarith [one_le_log_three])]
      exact one_le_log_three
    have hYsub : Y - 3 ≤ Y := by linarith
    refine hmono.trans (add_le_add ?_ ?_)
    · nlinarith [mul_le_mul_of_nonneg_right hYsub (show 0 ≤ trivialConst * Real.log X ^ 16 by positivity)]
    · exact mul_le_of_le_one_right (by positivity) hinv
  have hhigh_int :
      (∫ t in Y..X, (∑ q ∈ fwModuli X θ σ, unweightedErr t q c) / (t * Real.log t ^ 2)) ≤
      X / Real.log X ^ (j + 2) := by
    have hg : IntervalIntegrable (fun t : ℝ => (X / Real.log X ^ (j + 2)) * (1 / (t * Real.log t ^ 2)))
        volume Y X := by
      have hcont : ContinuousOn (fun t : ℝ => 1 / (t * Real.log t ^ 2)) (Set.uIcc Y X) := by
        rw [Set.uIcc_of_le hYX]
        intro t ht
        have ht1 : 1 < t := by linarith [ht.1]
        exact (continuousAt_const.div
          (continuousAt_id.mul ((Real.continuousAt_log (by linarith)).pow 2))
          (mul_ne_zero (by linarith) (pow_ne_zero 2 (Real.log_pos ht1).ne'))).continuousWithinAt
      exact hcont.intervalIntegrable.const_mul _
    have hmono := intervalIntegral.integral_mono_on hYX (hint_all Y X h3Y hYX le_rfl) hg
      (fun t ht => by
        have ht3 : 3 ≤ t := h3Y.trans ht.1
        have hlt : 1 ≤ Real.log t := one_le_log_three.trans (Real.log_le_log (by norm_num) ht3)
        have hden : 0 < t * Real.log t ^ 2 := by positivity
        rw [mul_one_div]
        exact div_le_div_of_nonneg_right (htr t (hY_ge_eta.trans ht.1) ht.2 c) hden.le)
    rw [intervalIntegral.integral_const_mul] at hmono
    have hinv : ∫ t in Y..X, 1 / (t * Real.log t ^ 2) ≤ 1 := by
      refine (integral_inv_t_log_sq_le (by linarith : (2 : ℝ) ≤ Y) hYX).trans ?_
      have hlY : 1 ≤ Real.log Y := one_le_log_three.trans (Real.log_le_log (by norm_num) h3Y)
      rw [div_le_one (by linarith)]
      exact hlY
    exact hmono.trans (mul_le_of_le_one_right (by positivity) hinv)
  have hend : (∑ q ∈ fwModuli X θ σ, unweightedErr X q c) / Real.log X ≤ X / Real.log X ^ (j + 2) := by
    exact (div_le_self (sum_nonneg fun _ _ => abs_nonneg _) hl1).trans
      (htr X (hY_ge_eta.trans hYX) le_rfl c)
  have hYterm : trivialConst * Y * Real.log X ^ 16 ≤ trivialConst * (X / Real.log X ^ (j + 2)) := by
    unfold Y m
    rw [show j + 18 = (j + 2) + 16 by omega, pow_add]
    field_simp; rfl
  have hdedup : ∑ q ∈ fwModuli X θ σ, |primeMass X q c - deweightedMass X q c / 2| ≤
      68 * Real.log X ^ 3 * X ^ (1 / 2 + θ) := by
    have hcard : ((fwModuli X θ σ).card : ℝ) ≤ X ^ θ := by
      refine le_trans (Nat.cast_le.mpr (card_le_card hsub)) ?_
      rw [moduli, Nat.card_Icc, Nat.add_sub_cancel]
      exact Nat.floor_le (by positivity)
    have hsqrt1 : 1 ≤ Real.sqrt X := (Real.le_sqrt (by norm_num) hx0.le).mpr (by linarith)
    have hper (q : ℕ) : |primeMass X q c - deweightedMass X q c / 2| ≤
        68 * Real.log X ^ 3 * Real.sqrt X := by
      have h1 := primeMass_sub_half_pairCount hx0.le q c
      have h2 := deweightedMass_sub_pairCount_le hx hl1 q c
      have htri := abs_sub_le (primeMass X q c) (pairCount X q c / 2)
        (deweightedMass X q c / 2)
      have hdiv2 : |pairCount X q c / 2 - deweightedMass X q c / 2| =
          |deweightedMass X q c - pairCount X q c| / 2 := by
        rw [← sub_div, abs_div, abs_sub_comm, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      rw [hdiv2] at htri
      have hlog3 : 1 ≤ Real.log X ^ 3 := one_le_pow₀ hl1
      nlinarith [htri, h1, h2, hsqrt1, hlog3]
    calc
      _ ≤ ∑ _q ∈ fwModuli X θ σ, 68 * Real.log X ^ 3 * Real.sqrt X := sum_le_sum fun q _ => hper q
      _ = ((fwModuli X θ σ).card : ℝ) * (68 * Real.log X ^ 3 * Real.sqrt X) := by
        rw [sum_const, nsmul_eq_mul]
      _ ≤ X ^ θ * (68 * Real.log X ^ 3 * Real.sqrt X) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = _ := by rw [Real.sqrt_eq_rpow, Real.rpow_add hx0]; ring
  have hcombine : ∑ q ∈ fwModuli X θ σ, primeErr X q c ≤
      (∑ q ∈ fwModuli X θ σ, |primeMass X q c - deweightedMass X q c / 2|) +
        (∑ q ∈ fwModuli X θ σ, |deweightedMass X q c - 2 * primeMain X q c|) / 2 := by
    rw [sum_div, ← sum_add_distrib]
    refine sum_le_sum fun q _ => ?_
    unfold primeErr
    refine (abs_sub_le _ (deweightedMass X q c / 2) _).trans (add_le_add le_rfl ?_)
    have heq : deweightedMass X q c / 2 - primeMain X q c =
        (deweightedMass X q c - 2 * primeMain X q c) / 2 := by ring
    rw [heq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hmain_sum : ∑ q ∈ fwModuli X θ σ, |deweightedMass X q c - 2 * primeMain X q c| ≤
      (trivialConst + 3) * (X / Real.log X ^ (j + 2)) := by
    rw [hsplit_int] at hstep1
    have h16 : 16 * X ^ θ * Real.log X ^ 2 ≤ X / Real.log X ^ (j + 2) := by
      have : 16 * Real.log X ^ 2 * X ^ θ ≤ X / Real.log X ^ (j + 2) := hth1
      linarith
    linarith [hstep1, hend, hlow_int, hhigh_int, hYterm, h16]
  have htot : ∑ q ∈ fwModuli X θ σ, primeErr X q c ≤
      (trivialConst + 10) * (X / Real.log X ^ (j + 2)) := by
    have hcoeff : ((trivialConst + 3) / 2 + 1) * (X / Real.log X ^ (j + 2)) ≤
        (trivialConst + 10) * (X / Real.log X ^ (j + 2)) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith [hcombine, hdedup, hth2, hmain_sum, hcoeff]
  calc
    _ ≤ (trivialConst + 10) * (X / Real.log X ^ (j + 2)) := htot
    _ ≤ Real.log X * (X / Real.log X ^ (j + 2)) :=
      mul_le_mul_of_nonneg_right hl (by positivity)
    _ ≤ Real.log X ^ 2 * (X / Real.log X ^ (j + 2)) :=
      mul_le_mul_of_nonneg_right (le_self_pow₀ hl1 (by decide : 2 ≠ 0)) (by positivity)
    _ = X / Real.log X ^ j := by rw [pow_add]; field_simp


end
end Conjectures.Goldbach.Ogp12FactorPrimes_aux
