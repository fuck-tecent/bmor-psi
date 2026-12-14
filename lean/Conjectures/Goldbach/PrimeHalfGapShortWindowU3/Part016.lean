import Conjectures.Goldbach.PrimeHalfGapShortWindowU3.Part006
import Conjectures.Goldbach.PrimeHalfGapShortWindowU3.Part007
import Conjectures.Goldbach.PrimeHalfGapShortWindowU3.Part012
import Conjectures.Goldbach.PrimeHalfGapShortWindowU3.Part015
import Mathlib

/- SieveLossScale.  -/
section
open Filter
open scoped Topology
namespace PrimeHalfGap.MovingScale

noncomputable def divisorBudget (B X : ℕ) : ℕ := (cutoff B X)^(depth X)

private theorem log_sqrt_ratio {u:ℝ} (hu:0<u) :
    ∀ᶠ X : ℕ in atTop, Real.log (Real.log (X:ℝ)) ≤ u * Real.sqrt (Real.log (X:ℝ)) := by
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have h := (isLittleO_log_rpow_atTop (by norm_num : 0 < (1/2:ℝ))).bound hu
  filter_upwards [hlog.eventually h, hlog.eventually_ge_atTop 1] with X hx hlarge
  change 1 ≤ Real.log (X:ℝ) at hlarge
  change ‖Real.log (Real.log X)‖ ≤ u * ‖(Real.log X)^(1/2:ℝ)‖ at hx
  simpa only [← Real.sqrt_eq_rpow,Real.norm_of_nonneg (Real.log_nonneg hlarge),
    Real.norm_of_nonneg (Real.sqrt_nonneg _)] using hx

theorem divisor_log_subpower (B a b : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ X : ℕ in atTop, (divisorBudget B X : ℝ)^a * (Real.log X)^b ≤ (X:ℝ)^δ := by
  let C := (B:ℝ)*a+b+1
  have hC : 0 < C := by dsimp [C]; positivity
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [log_sqrt_ratio (div_pos hδ hC), hlog.eventually_ge_atTop 1,
    eventually_ge_atTop (1:ℕ)] with X hsmall hlarge hX
  let y := Real.log (X:ℝ)
  have hy : 1 ≤ y := hlarge
  have hy0 : 0 < y := zero_lt_one.trans_le hy
  have hx : 0 < (X:ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hs : 1 ≤ Real.sqrt y := Real.le_sqrt_of_sq_le (by simpa using hy)
  have hcut : (cutoff B X : ℝ) ≤ y^B := Nat.floor_le (by positivity)
  have hk : (depth X:ℝ) ≤ Real.sqrt y := Nat.floor_le (Real.sqrt_nonneg _)
  have hconst : (B:ℝ)*(depth X*a)+b ≤ Real.sqrt y*C := by
    have h1 := mul_le_mul_of_nonneg_right hk (by positivity : 0 ≤ (B:ℝ)*a)
    have h2 := mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ (b:ℝ))
    dsimp only [C]
    nlinarith only [h1,h2,Real.sqrt_nonneg y]
  have hlogsmall : C * Real.log y ≤ δ * Real.sqrt y := by
    calc
      _ ≤ C * ((δ/C)*Real.sqrt y) := mul_le_mul_of_nonneg_left hsmall hC.le
      _ = _ := by field_simp
  have rate : ((B:ℝ)*(depth X*a)+b)*Real.log y ≤ δ*y := by
    calc
      _ ≤ (Real.sqrt y*C)*Real.log y := mul_le_mul_of_nonneg_right hconst (Real.log_nonneg hy)
      _ = Real.sqrt y*(C*Real.log y) := by ring
      _ ≤ Real.sqrt y*(δ*Real.sqrt y) := mul_le_mul_of_nonneg_left hlogsmall (Real.sqrt_nonneg _)
      _ = _ := by calc Real.sqrt y*(δ*Real.sqrt y) = δ*(Real.sqrt y)^2 := by ring
                    _ = δ*y := by rw [Real.sq_sqrt hy0.le]
  calc
    _ ≤ ((y^B)^(depth X))^a * y^b := by
      unfold divisorBudget
      push_cast
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by positivity) hcut _) _) (by positivity)
    _ = y^(B*(depth X*a)+b) := by rw [pow_add,pow_mul,pow_mul]
    _ = Real.exp ((((B*(depth X*a)+b:ℕ):ℝ))*Real.log y) := by rw [Real.exp_nat_mul,Real.exp_log hy0]
    _ ≤ Real.exp (δ*y) := Real.exp_le_exp.mpr (by exact_mod_cast rate)
    _ = _ := by rw [Real.rpow_def_of_pos hx]; dsimp only [y]; rw [mul_comm]

theorem divisor_log_over_power (B a b : ℕ) {δ : ℝ} (hδ : 0<δ) :
    Tendsto (fun X : ℕ => (divisorBudget B X:ℝ)^a * (Real.log X)^b / (X:ℝ)^δ)
      atTop (𝓝 0) := by
  have hhalf : 0 < δ/2 := by positivity
  have hlimit := (tendsto_rpow_neg_atTop hhalf).comp tendsto_natCast_atTop_atTop
  refine squeeze_zero' (Eventually.of_forall (fun X => by positivity)) ?_ hlimit
  filter_upwards [divisor_log_subpower B a b hhalf, eventually_ge_atTop (1:ℕ)] with X h hX
  have hx : 0 < (X:ℝ) := by exact_mod_cast (show 0<X by omega)
  calc
    _ ≤ (X:ℝ)^(δ/2)/(X:ℝ)^δ := div_le_div_of_nonneg_right h (by positivity)
    _ = (X:ℝ)^(-(δ/2)) := by rw [←Real.rpow_sub hx]; congr 1; ring

theorem grh_loss_over_width (B a b : ℕ) :
    Tendsto (fun X : ℕ => (divisorBudget B X:ℝ)^a * (Real.log X)^b *
      (Real.sqrt X * Real.sqrt (PhaseTransfer.dirichletDenominator X : ℝ)) /
      (width X:ℝ)) atTop (𝓝 0) := by
  have hlimit := (divisor_log_over_power B a b (by norm_num : (0:ℝ)<1/60)).const_mul 2
  have hheight := (tendsto_rpow_atTop (by norm_num : 0<(11/20:ℝ))).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  refine squeeze_zero' (Eventually.of_forall (fun X => by positivity)) ?_ (by simpa only [mul_zero] using hlimit)
  filter_upwards [hheight.eventually_ge_atTop 2,eventually_ge_atTop (1:ℕ)] with X hg hX
  let V := (divisorBudget B X:ℝ)^a * (Real.log X)^b
  let Q := PhaseTransfer.dirichletDenominator X
  have hx1 : 1 ≤ (X:ℝ) := by exact_mod_cast hX
  have hx : 0 < (X:ℝ) := lt_of_lt_of_le zero_lt_one hx1
  have hQ := (PhaseTransfer.denominator_bounds hx1).2.1
  have hwide : (X:ℝ)^(11/20:ℝ)/2 ≤ (width X:ℝ) := by
    change 2 ≤ (X:ℝ)^(11/20:ℝ) at hg
    dsimp [width]
    linarith only [hg,Nat.lt_floor_add_one ((X:ℝ)^(11/20:ℝ))]
  have hV : 0 ≤ V := by dsimp only [V]; positivity
  have root := PhaseTransfer.width_parameters hx |>.2
  change V*(Real.sqrt X * Real.sqrt (Q:ℝ)) / (width X:ℝ) ≤
    2*(V/(X:ℝ)^(1/60:ℝ))
  calc
    _ ≤ V*(Real.sqrt X * Real.sqrt ((X:ℝ)^(1/15:ℝ))) / ((X:ℝ)^(11/20:ℝ)/2) := by
      apply div_le_div₀ (by positivity) _ (by positivity) hwide
      apply mul_le_mul_of_nonneg_left _ hV
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hQ) (Real.sqrt_nonneg _)
    _ = 2*(V*((Real.sqrt X * Real.sqrt ((X:ℝ)^(1/15:ℝ))) / (X:ℝ)^(11/20:ℝ))) := by ring
    _ = _ := by rw [root, Real.rpow_neg hx.le]; ring

end PrimeHalfGap.MovingScale
end

/- PairDivisorCost.  -/
section
open Finset Filter
namespace PrimeHalfGap

theorem partial_product_bounds {z k : ℕ} {T : Finset ℕ} (hz : 1 ≤ z) (ht : T ∈ pairSubsets z k) :
    0 < ∏ p ∈ T,p ∧ (∏ p ∈ T,p) ≤ z^k := by
  obtain ⟨hT,hk⟩ := mem_filter.mp ht
  have hs := mem_powerset.mp hT
  exact ⟨prod_pos (fun p hp => (mem_filter.mp (hs hp)).2.pos),
    (prod_le_prod (fun p hp => (mem_Icc.mp (mem_filter.mp (hs hp)).1).2)).trans
      (by simpa only [prod_const] using (Nat.pow_le_pow_right hz hk.le : z^T.card ≤ z^k))⟩

theorem pairSubsets_card (z k : ℕ) (hz : 1 ≤ z) : (pairSubsets z k).card ≤ z^k := by
  let S := pairSubsets z k
  let f := fun T : Finset ℕ => ∏ p ∈ T,p
  have hi : Set.InjOn f (S: Set _) := by
    intro T hT U hU e
    have pf (V : Finset ℕ) (hV : V ∈ S) : (f V).primeFactors=V :=
      Nat.primeFactors_prod (fun p hp => (mem_filter.mp (mem_powerset.mp (mem_filter.mp hV).1 hp)).2)
    rw [← pf T hT, ← pf U hU, e]
  have hs : S.image f ⊆ Ioc 0 (z^k) := by
    intro n hn
    obtain ⟨T,hT,rfl⟩ := mem_image.mp hn
    exact mem_Ioc.mpr (partial_product_bounds hz hT)
  simpa [S,card_image_of_injOn hi] using (card_le_card hs)

theorem divisor_cost_bound {z k : ℕ} (hz : 2 ≤ z) {A D : ℝ} (hA : 0 ≤ A) (hD : 0 ≤ D) :
    (∑ T ∈ pairSubsets z k, (A/((∏ p ∈ T,p:ℕ).totient:ℝ)+D)) ≤
      A*(1+Real.log (z:ℝ))^12 + (z:ℝ)^k*D := by
  have hs : pairSubsets z k ⊆ (Wheel.primes z).powerset := filter_subset _ _
  have hsum := (sum_le_sum_of_subset_of_nonneg hs (fun T _ _ =>
    (by positivity : (0:ℝ) ≤ 1/((∏ p ∈ T,p:ℕ).totient:ℝ)))).trans (Wheel.inverse_totient_sum_polylog z hz)
  have hcard : ((pairSubsets z k).card : ℝ) ≤ (z:ℝ)^k := by
    exact_mod_cast pairSubsets_card z k (by omega)
  simp only [div_eq_mul_one_div A, sum_add_distrib, ← mul_sum,sum_const,nsmul_eq_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left hsum hA) (mul_le_mul_of_nonneg_right hcard hD)

theorem pair_cost_mean_square {B X M : ℕ} {A D : ℝ} (hA : 0 ≤ A) (hD : 0 ≤ D) :
    let z := MovingScale.cutoff B X
    let k := MovingScale.depth X
    2 ≤ z →
    (∀ T ∈ pairSubsets z k, let t := ∏ p ∈ T,p
      meanSquare M (width X) (divisorPairContribution z (width X) t) ≤ (A/(t.totient:ℝ)+D)^2) →
    meanSquare M (width X) (truncatedShiftedPrimePairs B X M) ≤
      (Wheel.normalizer z*(A*(1+Real.log (z:ℝ))^12 + (z:ℝ)^k*D))^2 := by
  intro z k hz h
  let e := fun t : ℕ => A/(t.totient:ℝ)+D
  have he (t : ℕ) : 0 ≤ e t := by dsimp [e]; positivity
  refine (truncated_pairs_mean_square e (fun T _ => he _) h).trans ?_
  apply pow_le_pow_left₀
  · exact mul_nonneg (Wheel.Rough.normalizer_nonneg z) (sum_nonneg fun T _ => he _)
  · exact mul_le_mul_of_nonneg_left (divisor_cost_bound hz hA hD) (Wheel.Rough.normalizer_nonneg z)

end PrimeHalfGap
end

/- PairGlobalRates.  -/
section
open Filter Finset
open scoped Topology
namespace PrimeHalfGap

theorem pair_cost_normalized {B X M : ℕ} {a e : ℝ} (ha : 0 ≤ a) (he : 0 ≤ e) :
    let H := width X
    let z := MovingScale.cutoff B X
    let k := MovingScale.depth X
    2 ≤ z →
    (∀ T ∈ pairSubsets z k, let t := ∏ p ∈ T,p
      meanSquare M H (divisorPairContribution z H t) ≤ (H:ℝ)^3*(a/(t.totient:ℝ)+e)^2) →
    meanSquare M H (truncatedShiftedPrimePairs B X M) ≤
      (H:ℝ)^3 * (Wheel.normalizer z*(a*(1+Real.log (z:ℝ))^12 + (z:ℝ)^k*e))^2 := by
  intro H z k hz h
  let V := (H:ℝ)*Real.sqrt H
  have hV : 0 ≤ V := by dsimp [V]; positivity
  have V2 : V^2=(H:ℝ)^3 := by dsimp [V]; rw [mul_pow,Real.sq_sqrt (by positivity)]; ring
  have b := pair_cost_mean_square (B:=B) (X:=X) (M:=M) (mul_nonneg hV ha) (mul_nonneg hV he) hz (fun T ht => by
    have hs := h T ht
    change _ ≤ (H:ℝ)^3*(a/((∏ p ∈ T,p).totient:ℝ)+e)^2 at hs
    rw [← V2,← mul_pow] at hs
    exact hs.trans_eq (by ring))
  refine b.trans_eq ?_
  change _ = (H:ℝ)^3*(Wheel.normalizer z*(a*(1+Real.log (z:ℝ))^12 + (z:ℝ)^k*e))^2
  rw [← V2]; ring

theorem global_truncated_of_divisor_rates {B : ℕ} (hB : 1 ≤ B) (a e : ℕ → ℝ)
    (hpos : ∀ᶠ X in atTop, 0 ≤ a X ∧ 0 ≤ e X)
    (hs : Tendsto (fun X : ℕ => let z := MovingScale.cutoff B X
      Wheel.normalizer z * (a X*(1+Real.log (z:ℝ))^12 + (z:ℝ)^(MovingScale.depth X)*e X)) atTop (𝓝 0))
    (hlocal : ∀ᶠ X : ℕ in atTop, ∀ M : ℕ, X ≤ M → M ≤ 2*X →
      ∀ T ∈ pairSubsets (MovingScale.cutoff B X) (MovingScale.depth X), let t := ∏ p ∈ T,p
      meanSquare M (width X) (divisorPairContribution (MovingScale.cutoff B X) (width X) t) ≤
        (width X:ℝ)^3*(a X/(t.totient:ℝ)+e X)^2) : globalSmall (truncatedShiftedPrimePairs B) := by
  intro ε hε
  have hsq := hs.pow 2
  rw [zero_pow (by decide : (2:ℕ) ≠ 0)] at hsq
  filter_upwards [hpos,hlocal,(cutoff_growth hB).1.eventually_ge_atTop 2,hsq.eventually (gt_mem_nhds hε)]
    with X hp hloc hz hx
  intro M hM hMX
  exact (pair_cost_normalized hp.1 hp.2 hz (hloc M hM hMX)).trans
    ((mul_le_mul_of_nonneg_left hx.le (by positivity : 0 ≤ (width X:ℝ)^3)).trans_eq (mul_comm _ _))

end PrimeHalfGap
end

/- PairLocalCost.  -/
section
namespace PrimeHalfGap

theorem local_cost_split {H V L t φ δ A W K : ℝ} (hH : 0<H) (hV : 0<V) (hL : 0≤L)
    (hφ : 0<φ) (htφ : φ≤t) (hK : 0≤K) (hA : 0≤A) (hW : 0≤W)
    (hδ : δ ≤ H*K*A/φ + K*W) :
    16*V*δ*(3*L)/H + 32*(3*L)^2/(t*V) ≤
      (48*K+288)*(V*L*A+L^2/V)/φ + (48*K+288)*V*L*W/H := by
  have ht := hφ.trans_le htφ
  calc
    _ ≤ 16*V*(H*K*A/φ+K*W)*(3*L)/H + 32*(3*L)^2/(φ*V) := by gcongr
    _ = (48*K*(V*L*A)+288*(L^2/V))/φ + (48*K)*V*L*W/H := by field_simp; ring
    _ ≤ ((48*K+288)*(V*L*A)+(48*K+288)*(L^2/V))/φ + (48*K+288)*V*L*W/H := by
      gcongr <;> linarith
    _ = _ := by ring

end PrimeHalfGap
end

/- PairDivisorRateLimits.  -/
section
open Filter
open scoped Topology
namespace PrimeHalfGap.MovingScale

theorem divisor_power_over_width (B a n : ℕ) {e : ℝ} (he : e < 11/20) :
    Tendsto (fun X : ℕ => (divisorBudget B X:ℝ)^a * (Real.log X)^n *
      (X:ℝ)^e / (width X:ℝ)) atTop (𝓝 0) := by
  have hlimit := (divisor_log_over_power B a n (sub_pos.mpr he)).const_mul 2
  have hheight := (tendsto_rpow_atTop (by norm_num : 0<(11/20:ℝ))).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  refine squeeze_zero' (Eventually.of_forall (fun X => by positivity)) ?_
    (by simpa only [mul_zero] using hlimit)
  filter_upwards [hheight.eventually_ge_atTop 2, eventually_ge_atTop (1:ℕ)] with X hlarge hX
  let V := (divisorBudget B X:ℝ)^a * (Real.log X)^n
  have hx : 0 < (X:ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hwide : (X:ℝ)^(11/20:ℝ)/2 ≤ (width X:ℝ) := by
    change 2 ≤ (X:ℝ)^(11/20:ℝ) at hlarge
    dsimp [width]
    linarith only [hlarge,Nat.lt_floor_add_one ((X:ℝ)^(11/20:ℝ))]
  change V*(X:ℝ)^e/(width X:ℝ) ≤ 2*(V/(X:ℝ)^((11/20:ℝ)-e))
  calc
    _ ≤ V*(X:ℝ)^e/((X:ℝ)^(11/20:ℝ)/2) :=
      div_le_div_of_nonneg_left (by dsimp only [V]; positivity) (by positivity) hwide
    _ = _ := by rw [Real.rpow_sub hx]; field_simp

theorem divisor_eight_fifteenths_over_width (a n : ℕ) :
    Tendsto (fun X : ℕ => (divisorBudget 192 X:ℝ)^a * (Real.log X)^n *
      (X:ℝ)^(8/15:ℝ) / (width X:ℝ)) atTop (𝓝 0) :=
  divisor_power_over_width 192 a n (by norm_num)

theorem divisor_cutoff_fits_width (B A : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∀ t ≤ divisorBudget B X, t*cutoff A X ≤ width X := by
  filter_upwards [divisor_log_subpower B 1 A (by norm_num : 0<(11/20:ℝ))] with X h
  intro t ht
  apply Nat.le_floor
  rw [Nat.cast_mul]
  apply le_trans _ h
  rw [pow_one]
  exact mul_le_mul (Nat.cast_le.mpr ht) (Nat.floor_le (by positivity : 0 ≤ (Real.log (X:ℝ))^A))
    (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem small_block_cutoff_loss :
    Tendsto (fun X : ℕ => (Real.log (X:ℝ))^15 / (cutoff 32 X:ℝ)) atTop (𝓝 0) :=
  log_pow_over_cutoff (by decide)

theorem large_sieve_cutoff_loss :
    Tendsto (fun X : ℕ => (Real.log (X:ℝ))^46 / (cutoff 192 X:ℝ)) atTop (𝓝 0) :=
  log_pow_over_cutoff (by decide)

end PrimeHalfGap.MovingScale
end

/- WheelNormCutoff.  -/
section
open Filter
open PrimeHalfGap.MovingScale

namespace PrimeHalfGap.Wheel

theorem normalizer_cutoff_eventually
    (hn : ∀ z : ℕ, 2 ≤ z → normalizer z ≤ (1 + Real.log (z : ℝ))^6)
    {B : ℕ} (hB : 1 ≤ B) :
    ∀ᶠ X : ℕ in atTop, normalizer (cutoff B X) ≤ Real.log (X : ℝ) := by
  have hl : Tendsto (fun X : ℕ => Real.log (X : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hll := Real.tendsto_log_atTop.comp hl
  let C : ℝ := (1 + (B : ℝ))^6
  have hC : 0 < C := by dsimp [C]; positivity
  have hs := (isLittleO_log_rpow_rpow_atTop (6 : ℝ) (by norm_num : (0 : ℝ) < 1)).bound
    (show 0 < 1/C by positivity)
  filter_upwards [hl.eventually hs, hl.eventually_ge_atTop 2, hll.eventually_ge_atTop 1]
    with X hsmall hlarge hlog
  let y := Real.log (X : ℝ)
  change 2 ≤ y at hlarge
  change 1 ≤ Real.log y at hlog
  change ‖Real.log y ^ (6 : ℝ)‖ ≤ 1/C * ‖y ^ (1 : ℝ)‖ at hsmall
  rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.rpow_one,
    Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by linarith : 0 ≤ y)] at hsmall
  have hpow : (2 : ℝ) ≤ y^B := calc
    (2 : ℝ) ≤ y^1 := by simpa using hlarge
    _ ≤ y^B := pow_le_pow_right₀ (by linarith) hB
  have hz : 2 ≤ cutoff B X := Nat.le_floor (by exact_mod_cast hpow)
  have hfloor : (cutoff B X : ℝ) ≤ y^B := Nat.floor_le (by linarith)
  have hpos : (0 : ℝ) < cutoff B X := by exact_mod_cast (show 0 < cutoff B X by omega)
  have hlogz := Real.log_le_log hpos hfloor
  rw [Real.log_pow] at hlogz
  calc
    normalizer (cutoff B X) ≤ (1 + Real.log (cutoff B X : ℝ))^6 := hn _ hz
    _ ≤ ((1 + (B : ℝ))*Real.log y)^6 := by
      apply pow_le_pow_left₀ (add_nonneg zero_le_one (Real.log_natCast_nonneg _))
      linarith
    _ = C * (Real.log y)^6 := by rw [mul_pow]
    _ ≤ y := by
      calc
        _ ≤ C * ((1/C)*y) := mul_le_mul_of_nonneg_left hsmall hC.le
        _ = y := by field_simp

theorem normalizer_cutoff_le_log (B : ℕ) (hB : 1 ≤ B) :
    ∀ᶠ X : ℕ in atTop, normalizer (MovingScale.cutoff B X) ≤ Real.log X :=
  normalizer_cutoff_eventually normalizer_polylog_bound hB

end PrimeHalfGap.Wheel
end

/- PairRateLocalBounds.  -/
section
open Filter
namespace PrimeHalfGap.MovingScale

theorem pair_rate_local_bounds : ∀ᶠ X : ℕ in atTop,
    1 ≤ Real.log (X:ℝ) ∧ 1 ≤ cutoff 32 X ∧ 1 ≤ divisorBudget 192 X ∧
    0 ≤ Wheel.normalizer (cutoff 192 X) ∧
    Wheel.normalizer (cutoff 192 X) ≤ Real.log X ∧
    1 + Real.log (cutoff 192 X:ℝ) ≤ 2*Real.log X ∧
    1 + Real.log (2*(X:ℝ)) ≤ 3*Real.log X := by
  have hlog : Tendsto (fun X : ℕ => Real.log (X:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨hc,hcX⟩ := cutoff_growth (by decide : 1 ≤ 192)
  filter_upwards [hlog.eventually_ge_atTop 1,
    (cutoff_growth (by decide : 1 ≤ 32)).1.eventually_ge_atTop 1,
    hc.eventually_ge_atTop 2,hcX,Wheel.normalizer_cutoff_le_log 192 (by decide)]
    with X hX h32 h192 hcutNorm hnorm
  have hpos : 0 < (cutoff 192 X:ℝ) := by exact_mod_cast (show 0 < cutoff 192 X by omega)
  have hposX := hpos.trans_le (Nat.cast_le.mpr hcutNorm)
  have hlogZ := Real.log_le_log hpos (Nat.cast_le.mpr hcutNorm)
  refine ⟨hX,h32,Nat.one_le_pow _ _ (by omega),
    (Wheel.normalizer_bounds (z:=cutoff 192 X) (by omega)).1,hnorm,by linarith,?_⟩
  rw [Real.log_mul (by norm_num) hposX.ne']
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

end PrimeHalfGap.MovingScale
end

/- PairRateErrorAlgebra.  -/
section
namespace PrimeHalfGap.MovingScale

theorem pair_rate_error_algebra {K L V D c Y H J : ℝ}
    (hK : 0 ≤ K) (hL : 1 ≤ L) (hV : 0 ≤ V) (hVL : V ≤ L^32) (hD : 1 ≤ D)
    (hc : 0 ≤ c) (hcL : c ≤ L) (hY : 0 ≤ Y) (hH : 0 ≤ H)
    (hJ : 0 ≤ J) (hJL : J ≤ 3*L) :
    c*(D*(K*V*L*(1+c)*(1+D)*Y*J^2/H)) ≤ (36*K)*(D^2*L^37*Y/H) := by
  have hDL : 0 ≤ D := zero_le_one.trans hD
  have hLL : 0 ≤ L := zero_le_one.trans hL
  have h1c : 1+c ≤ 2*L := by linarith
  have h1D : 1+D ≤ 2*D := by linarith
  calc
    _ ≤ L*(D*(K*L^32*L*(2*L)*(2*D)*Y*(3*L)^2/H)) := by
      gcongr
    _ = _ := by ring

end PrimeHalfGap.MovingScale
end

/- PairAllRateLimits.  -/
section
open Filter
open scoped Topology
namespace PrimeHalfGap.MovingScale

noncomputable def pairRateA (K : ℝ) (X : ℕ) : ℝ :=
  let L := Real.log (X:ℝ)
  let V : ℝ := cutoff 32 X
  let z : ℝ := cutoff 192 X
  let τ := (z+1)^6/(2:ℝ)^depth X
  K * (V*L*(Wheel.normalizer (cutoff 192 X)*τ + 1/z) + L^2/V)

noncomputable def pairRateE (K : ℝ) (X : ℕ) : ℝ :=
  let L := Real.log (X:ℝ)
  let V : ℝ := cutoff 32 X
  let c := Wheel.normalizer (cutoff 192 X)
  let D : ℝ := divisorBudget 192 X
  K*V*L*(1+c)*(1+D)*(X:ℝ)^(8/15:ℝ)*(1+Real.log (2*(X:ℝ)))^2/(width X:ℝ)

private theorem main_algebra {K L V z c τ J : ℝ} (hK:0≤K) (hL:1≤L)
    (hV:0≤V) (hv:V≤L^32) (hz:0≤z) (hc:0≤c) (hcL:c≤L)
    (hτ:0≤τ) (hJ:0≤J) (hJ':J≤2*L) :
    c*(K*(V*L*(c*τ+1/z)+L^2/V)*J^12) ≤
      (4096*K)*(τ*L^47+L^46/z+L^15/V) := by
  have hL' : 0≤L := zero_le_one.trans hL
  calc
    _ ≤ L*(K*(L^32*L*(L*τ+1/z)+L^2/V)*(2*L)^12) := by gcongr
    _ = _ := by ring

theorem pair_all_rate_limits (K : ℝ) (hK : 0 ≤ K) :
    Tendsto (fun X : ℕ => Wheel.normalizer (cutoff 192 X) *
      (pairRateA K X * (1+Real.log (cutoff 192 X:ℝ))^12 +
       (divisorBudget 192 X:ℝ)*pairRateE K X)) atTop (𝓝 0) := by
  let L (X:ℕ) := Real.log (X:ℝ)
  let V (X:ℕ) : ℝ := cutoff 32 X
  let z (X:ℕ) : ℝ := cutoff 192 X
  let τ (X:ℕ) := (z X+1)^6/(2:ℝ)^depth X
  let c (X:ℕ) := Wheel.normalizer (cutoff 192 X)
  let D (X:ℕ) : ℝ := divisorBudget 192 X
  let U (X:ℕ) := (4096*K)*(τ X*L X^47+L X^46/z X+L X^15/V X) +
    (36*K)*(D X^2*L X^37*(X:ℝ)^(8/15:ℝ)/(width X:ℝ))
  have hbound : ∀ᶠ X:ℕ in atTop, c X *
      (pairRateA K X * (1+Real.log (z X))^12 + D X*pairRateE K X) ≤ U X := by
    filter_upwards [pair_rate_local_bounds] with X hs
    obtain ⟨hL,_,hD,hc,hc',hJ,hJ'⟩ := hs
    have hV : V X ≤ (L X)^32 := Nat.floor_le (by positivity)
    have ht : 0 ≤ τ X := by dsimp [τ,z]; positivity
    have hlog : 0 ≤ 1+Real.log (2*(X:ℝ)) := by
      have : (0:ℝ) ≤ Real.log (2*(X:ℝ)) := by
        simpa only [Nat.cast_mul,Nat.cast_ofNat] using Real.log_natCast_nonneg (2*X)
      linarith
    unfold U
    rw [mul_add]
    apply add_le_add
    · exact main_algebra hK hL (by positivity) hV (by positivity)
        hc hc' ht (by positivity) hJ
    · exact pair_rate_error_algebra hK hL (by positivity) hV
        (by change (1:ℝ) ≤ (divisorBudget 192 X:ℝ); exact_mod_cast hD) hc hc' (by positivity) (by positivity) hlog hJ'
  have hU : Tendsto U atTop (𝓝 0) := by
    have h := (((((polylog_tail_tendsto_zero 192 47).add large_sieve_cutoff_loss).add
      small_block_cutoff_loss).const_mul (4096*K)).add
      ((divisor_eight_fifteenths_over_width 2 37).const_mul (36*K)))
    simpa only [add_zero,mul_zero] using h
  refine squeeze_zero' ?_ hbound hU
  filter_upwards [pair_rate_local_bounds] with X hs
  have hn : 0 ≤ Wheel.normalizer (cutoff 192 X) := hs.2.2.2.1
  dsimp only [pairRateA,pairRateE]
  positivity

end PrimeHalfGap.MovingScale
end

/- PairLargeGeometry.  -/
section
open Filter Finset
open PrimeHalfGap.MovingScale PrimeHalfGap.PhaseTransfer
namespace PrimeHalfGap

theorem pair_large_geometry : ∀ᶠ X : ℕ in atTop,
    2 ≤ X ∧ 0 < width X ∧ 32*width X ≤ X ∧ 1 ≤ cutoff 32 X ∧ 2 ≤ cutoff 192 X ∧
    Wheel.normalizer (cutoff 192 X) ≤ 3*Real.log X ∧ Real.log (4*(X:ℝ)) ≤ 3*Real.log X ∧
    ∀ T ∈ pairSubsets (cutoff 192 X) (depth X), let t := ∏ p ∈ T,p
      0 < t ∧ t*cutoff 32 X ≤ width X ∧ 2*(t*dirichletDenominator X) ≤ X ∧
        t.primeFactors ⊆ Wheel.primes (cutoff 192 X) := by
  have hpow : Tendsto (fun X : ℕ => (X:ℝ)^(9/20:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : 0 < (9/20:ℝ))).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (4:ℕ), (cutoff_growth (by decide : 1 ≤ 32)).1.eventually_ge_atTop 1,
    (cutoff_growth (by decide : 1 ≤ 192)).1.eventually_ge_atTop 2,
    Wheel.normalizer_cutoff_le_log 192 (by decide), divisor_cutoff_fits_width 192 32,
    divisor_log_subpower 192 1 0 (by norm_num : 0 < (29/60:ℝ)), hpow.eventually_ge_atTop 32]
    with X hX hV hz hn hfits hD hbig
  have hx : 4 ≤ (X:ℝ) := by exact_mod_cast hX
  have h₀ : 0 < (X:ℝ) := by linarith
  have hx₁ : 1 ≤ (X:ℝ) := by linarith
  have hw : (width X:ℝ) ≤ (X:ℝ)^(11/20:ℝ) := Nat.floor_le (by positivity)
  have hp : 1 ≤ width X := Nat.le_floor (by simpa using Real.one_le_rpow hx₁ (by norm_num : 0 ≤ (11/20:ℝ)))
  have prodpow : (X:ℝ)^(9/20:ℝ)*(X:ℝ)^(11/20:ℝ) = X := by
    rw [← Real.rpow_add h₀,show (9/20+11/20:ℝ)=1 by norm_num,Real.rpow_one]
  have hwide : (32:ℝ)*(width X:ℝ) ≤ X := (mul_le_mul hbig hw (by positivity) (by positivity)).trans_eq prodpow
  have hlog : Real.log 4 ≤ Real.log (X:ℝ) := Real.log_le_log (by norm_num) hx
  have lognonneg := Real.log_nonneg hx₁
  refine ⟨by omega,hp,by exact_mod_cast hwide,hV,hz,by linarith,?_,?_⟩
  · rw [Real.log_mul (by norm_num) h₀.ne']
    linarith
  · intro T hT t
    obtain ⟨ht,hDt⟩ := partial_product_bounds (by omega : 1 ≤ cutoff 192 X) hT
    have hbudget : t ≤ divisorBudget 192 X := hDt
    have htr : (t:ℝ) ≤ (X:ℝ)^(29/60:ℝ) :=
      (Nat.cast_le.mpr hbudget).trans (by simpa using hD)
    have hQ := (denominator_bounds hx₁).2.1
    have hpro : (t:ℝ)*(dirichletDenominator X :ℝ) ≤ (X:ℝ)^(11/20:ℝ) := calc
      _ ≤ (X:ℝ)^(29/60:ℝ)*(X:ℝ)^(1/15:ℝ) := mul_le_mul htr hQ (by positivity) (by positivity)
      _ = _ := by rw [← Real.rpow_add h₀]; norm_num
    have hmod : (2:ℝ)*((t:ℝ)*(dirichletDenominator X:ℝ)) ≤ X :=
      (mul_le_mul ((by norm_num : (2:ℝ) ≤ 32).trans hbig) hpro (by positivity) (by positivity)).trans_eq prodpow
    have hsub := mem_powerset.mp (mem_filter.mp hT).1
    have hpf : t.primeFactors = T := Nat.primeFactors_prod (fun p hp => (mem_filter.mp (hsub hp)).2)
    exact ⟨ht,hfits t hbudget,by exact_mod_cast hmod,hpf ▸ hsub⟩

end PrimeHalfGap
end

/- ShiftedPairsProved.  -/
section
open Filter Finset
open scoped Topology
namespace PrimeHalfGap
open MovingScale PairProgressions TruePrimeWindow

theorem shifted_prime_pairs_proved : globalSmall (shiftedPrimePairs 192) := by
  classical
  obtain ⟨C,hC,actual⟩ := actual_prime_divisor_mean_square
  obtain ⟨K,hK,comp⟩ := pair_comparison_error_bound hC.le (by positivity : 0 ≤ 2*Real.pi)
  let J := 48*K+288
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  apply (shifted_pairs_iff_truncated (by decide : 1 ≤ 192)).2
  apply global_truncated_of_divisor_rates (by decide : 1 ≤ 192) (pairRateA J) (pairRateE J)
  · filter_upwards [eventually_ge_atTop (1:ℕ)] with X hX
    have hn := Wheel.Rough.normalizer_nonneg (cutoff 192 X)
    have hL := Real.log_nonneg (by exact_mod_cast hX : 1 ≤ (X:ℝ))
    unfold pairRateA pairRateE
    constructor <;> positivity
  · simpa only [divisorBudget,Nat.cast_pow] using pair_all_rate_limits J hJ
  filter_upwards [pair_large_geometry] with X hg
  obtain ⟨hX,hH,hHX,hV,hz,hnorm,hlog,hsets⟩ := hg
  intro M hXM hMX T hT
  let H := width X
  let z := cutoff 192 X
  let k := depth X
  let V := cutoff 32 X
  let t := ∏ p ∈ T,p
  let N := cyclicLength H t V
  let L := Real.log (X:ℝ)
  let c := Wheel.normalizer z
  let A := c*(((z:ℝ)+1)^6/(2:ℝ)^k)+1/(z:ℝ)
  let W := (1+c)*(1+(z:ℝ)^k)*(X:ℝ)^(8/15:ℝ)*(1+Real.log (2*(X:ℝ)))^2
  let δ := comparisonError C (2*Real.pi) X z k t N
  obtain ⟨ht,hfit,hmod,hcover⟩ := hsets T hT
  have hN : t*N ≤ 7*H := (divisor_block_parameters ht hV hfit M).2.2.2.1
  have hh : (H:ℝ) ≤ (X:ℝ)^(11/20:ℝ) := Nat.floor_le (by positivity)
  have hmean := actual X M H z k t V (3*L) hX hHX hXM hMX ht hV hfit hh hmod (by omega) hcover hnorm hlog
  have hc : 0 ≤ c := Wheel.Rough.normalizer_nonneg z
  have ha : 0 ≤ A := by dsimp [A]; positivity
  have hw : 0 ≤ W := by dsimp [W]; positivity
  have hd : δ ≤ (H:ℝ)*K*A/t.totient + K*W := by
    have h := comp X z k t N (by omega) ht hN
    exact h.trans_eq (by change _ = (width X:ℝ)*K*A/t.totient + K*W; dsimp only [A,W,c]; ring)
  have hL : 0 ≤ L := Real.log_nonneg (by exact_mod_cast (show 1 ≤ X by omega))
  have htφ := Nat.totient_pos.mpr ht
  have hb := local_cost_split (H:=(H:ℝ)) (V:=(V:ℝ)) (L:=L) (t:=(t:ℝ)) (φ:=(t.totient:ℝ))
    (by exact_mod_cast hH) (by exact_mod_cast hV) hL (by exact_mod_cast htφ)
    (by exact_mod_cast Nat.totient_le t) hK.le ha hw hd
  have hδ : 0 ≤ δ := by unfold δ comparisonError; have := Wheel.Rough.normalizer_nonneg z; positivity
  refine hmean.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (hb.trans_eq ?_) 2) (by positivity))
  dsimp only [J,pairRateA,pairRateE,divisorBudget,A,W,L,c,V,z,k,H]
  push_cast
  ring

end PrimeHalfGap
end
