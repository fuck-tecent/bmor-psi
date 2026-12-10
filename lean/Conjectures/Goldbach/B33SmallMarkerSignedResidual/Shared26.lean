import Conjectures.Goldbach.B33SmallMarkerSignedResidual.Shared13
import Conjectures.Goldbach.B33SmallMarkerSignedResidual.Shared14
import Conjectures.Goldbach.B33SmallMarkerSignedResidual.Shared25
import Conjectures.Goldbach.B33SmallMarkerSignedResidual.Shared4
import Mathlib

section

namespace B33TauDominatedTails

open Finset Filter Real B33BoundaryAssemble B33RankinGeometrySource
open B33AbsoluteTailScales B33FrozenData B33DivisorMoment B33MovingBoundaryMass
open B33RankinOriginalN B33RankinSmoothGeometry B33SmoothRankin
open B33RHKernelMain (L)
open scoped Classical
noncomputable section

theorem collision_log_saving (a : ℕ) :
    ∀ᶠ n : ℕ in atTop,∀ (P : Finset ℕ) (mask : Mask) (W : ℕ → ℝ),
      (∀ a,0 < a → |W a| ≤ tau a) → (∀ p ∈ P,0 < p) →
      onShell n (B33CenteredMixed.smallPrimes n) P (fun _ => 0) (fun _ => (n:ℤ)) mask →
      |B33TauDominatedSource.centered n (B33CenteredMixed.smallPrimes n) P
        (badMask n (B33CollisionDivisors.products (B33SmoothRankinBudget.smoothCut n)
          (U n) (primeMesh a n)) mask) W| ≤ (n:ℝ)/(L n)^a := by
  filter_upwards [eventual_scales a] with n hs
  intro P mask W hW hp hMask
  apply B33TauDominatedSource.original_bad_log_of_mass a n hs.hn hs.hL P _ mask W hW hp
    (fun d hd => (B33CollisionDivisors.product_bounds _ _ _ d hd).1) hMask
  · have hh := B33CollisionDivisors.product_reciprocal
      (B33SmoothRankinBudget.smoothCut n) (U n) (primeMesh a n)
      (lt_of_lt_of_le (by norm_num : 0 < 2) hs.hH)
    have hHU : (harmonic (U n):ℝ) ≤ L n :=
      (real_harmonic_mono (B33ScaleLoss.U_le hs.hn)).trans (harmonic_le_one_add_log n)
    exact hh.trans ((add_le_add (div_le_div_of_nonneg_right hHU (Nat.cast_nonneg _)) le_rfl).trans
      hs.collision)
  · have hc : ((B33CollisionDivisors.products (B33SmoothRankinBudget.smoothCut n)
        (U n) (primeMesh a n)).card:ℝ) ≤ ((U n)^2:ℕ) := by
      exact_mod_cast B33CollisionDivisors.product_card (B33SmoothRankinBudget.smoothCut n)
        (U n) (primeMesh a n)
    exact (mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (small n))).trans hs.endpoint

theorem threshold_log_saving (a : ℕ) :
    ∀ᶠ n : ℕ in atTop,∀ (P : Finset ℕ) (mask : Mask) (W : ℕ → ℝ),
      (∀ a,0 < a → |W a| ≤ tau a) → (∀ p ∈ P,0 < p) →
      onShell n (B33CenteredMixed.smallPrimes n) P (fun _ => 0) (fun _ => (n:ℤ)) mask →
      |B33TauDominatedSource.centered n (B33CenteredMixed.smallPrimes n) P
        (badMask n (B33ThresholdDivisors.edgeDivisors (U n) (primeMesh a n)) mask) W| ≤
          (n:ℝ)/(L n)^a := by
  filter_upwards [eventual_scales a] with n hs
  intro P mask W hW hp hMask
  apply B33TauDominatedSource.original_bad_log_of_mass a n hs.hn hs.hL P _ mask W hW hp
    (fun d hd => B33ThresholdDivisors.edge_positive _ _ d hd) hMask
  · exact (B33ThresholdDivisors.edge_reciprocal (U n) (primeMesh a n) hs.hU).trans hs.edge
  · have hcNat : (B33ThresholdDivisors.edgeDivisors (U n) (primeMesh a n)).card ≤ (U n)^2 :=
      (B33ThresholdDivisors.edge_card _ _).trans ((Nat.div_le_self _ _).trans
        (by nlinarith only [hs.hU]))
    have hc : ((B33ThresholdDivisors.edgeDivisors (U n) (primeMesh a n)).card:ℝ) ≤ ((U n)^2:ℕ) :=
      by exact_mod_cast hcNat
    exact (mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (small n))).trans hs.endpoint

theorem target_prime_log_saving (a : ℕ) :
    ∀ᶠ n : ℕ in atTop,∀ (P : Finset ℕ) (mask : Mask) (W : ℕ → ℝ),
      (∀ a,0 < a → |W a| ≤ tau a) → (∀ p ∈ P,0 < p) →
      onShell n (B33CenteredMixed.smallPrimes n) P (fun _ => 0) (fun _ => (n:ℤ)) mask →
      |B33TauDominatedSource.centered n (B33CenteredMixed.smallPrimes n) P
        (badMask n (B33ExceptionalPrimeDivisors.badPrimes n
          (B33SmoothRankinBudget.smoothCut n) (U n)) mask) W| ≤ (n:ℝ)/(L n)^a := by
  filter_upwards [eventual_scales a] with n hs
  intro P mask W hW hp hMask
  apply B33TauDominatedSource.original_bad_log_of_mass a n hs.hn hs.hL P _ mask W hW hp
    (fun d hd => B33ExceptionalPrimeDivisors.bad_prime_positive _ _ _ d hd) hMask
  · exact (B33ExceptionalPrimeDivisors.bad_prime_reciprocal n
      (B33SmoothRankinBudget.smoothCut n) (U n) hs.hn hs.hD).trans hs.prime
  · have hc : ((B33ExceptionalPrimeDivisors.badPrimes n
        (B33SmoothRankinBudget.smoothCut n) (U n)).card:ℝ) ≤ ((U n)^2:ℕ) :=
      (B33ExceptionalPrimeDivisors.bad_prime_card n _ _ hs.hn).trans hs.primeCard
    exact (mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (small n))).trans hs.endpoint

private theorem eventual_endpoint_error (a : ℕ) :
    ∀ᶠ n : ℕ in atTop,(small n:ℝ)*(cofactorMax n:ℝ) ≤ (n:ℝ)/(L n^(a+40))^2 := by
  filter_upwards [B33LogPower.eventually_log_le_rpow (2*(a+40))
    (s:=497/4096) (c:=1) (by norm_num) (by norm_num),eventually_ge_atTop (1:ℕ)]
      with n hlog hn
  have hn₀ : (0:ℝ) < n := by exact_mod_cast hn
  have hL : 0 < L n := by unfold L; linarith [Real.log_natCast_nonneg n]
  have hE : (small n:ℝ)*(cofactorMax n:ℝ) ≤ (n:ℝ)^(3599/4096:ℝ) := by
    have hs : (small n:ℝ) ≤ (n:ℝ)^(7/16:ℝ) := Nat.floor_le (by positivity)
    have ha : (cofactorMax n:ℝ) ≤ (n:ℝ)^(7/16+15/4096:ℝ) := Nat.floor_le (by positivity)
    exact (mul_le_mul hs ha (by positivity) (by positivity)).trans_eq
      (by rw [←Real.rpow_add hn₀]; norm_num)
  apply (le_div_iff₀ (by positivity : 0 < (L n^(a+40))^2)).mpr
  have hlog' : (L n^(a+40))^2 ≤ (n:ℝ)^(497/4096:ℝ) := by
    simpa only [←pow_mul,mul_comm (a+40) 2,one_mul] using hlog
  exact (mul_le_mul hE hlog' (sq_nonneg _) (by positivity)).trans_eq
    (by rw [←Real.rpow_add hn₀]; norm_num)

theorem rankin_log_saving (a : ℕ) :
    ∀ᶠ n : ℕ in atTop,∀ (P : Finset ℕ) (mask : Mask) (W : ℕ → ℝ),
      (∀ a,0 < a → |W a| ≤ tau a) → (∀ p ∈ P,0 < p) →
      onShell n (B33CenteredMixed.smallPrimes n) P (fun _ => 0) (fun _ => (n:ℤ)) mask →
      |B33TauDominatedSource.centered n (B33CenteredMixed.smallPrimes n) P
        (badMask n (badDivisors (U n) (cofactorMax n) (B33SmoothRankinBudget.smoothCut n)) mask) W| ≤
          (n:ℝ)/(L n)^a := by
  filter_upwards [B33SmoothRankinBudget.smooth_tail_original_log_saving
      ((2*(a+40):ℕ):ℝ) (by positivity),eventual_endpoint_error a,
    eventual_scales a] with n ht hE hs
  intro P mask W hW hp hMask
  apply B33TauDominatedSource.original_bad_log_of_mass a n hs.hn hs.hL P _ mask W hW hp
    (fun s hs => bad_divisor_positive _ _ _ s hs) hMask
  · have hbad := bad_divisor_reciprocal (U n) (cofactorMax n)
      (B33SmoothRankinBudget.smoothCut n) (cofactorMax n) le_rfl
    have hh := ht (cofactorMax n)
    change smoothTail (U n) (cofactorMax n) (B33SmoothRankinBudget.smoothCut n) ≤
      (L n)^(-((2*(a+40):ℕ):ℝ)) at hh
    rw [Real.rpow_neg (by linarith [hs.hL] : 0 ≤ L n),Real.rpow_natCast] at hh
    have hpow : (L n)^(2*(a+40))=((L n)^(a+40))^2 := by
      rw [show 2*(a+40)=(a+40)*2 by omega,pow_mul]
    rw [hpow] at hh
    exact hbad.trans (by simpa only [one_div] using hh)
  · have hc : ((badDivisors (U n) (cofactorMax n) (B33SmoothRankinBudget.smoothCut n)).card:ℝ)
        ≤ cofactorMax n := by
      have hsub : badDivisors (U n) (cofactorMax n) (B33SmoothRankinBudget.smoothCut n) ⊆
          Ioc 0 (cofactorMax n) := fun s hs =>
        mem_Ioc.mpr ⟨(Nat.zero_le _).trans_lt (mem_Ioc.mp (mem_filter.mp hs).1).1,
          (mem_Ioc.mp (mem_filter.mp hs).1).2⟩
      exact_mod_cast (card_le_card hsub).trans_eq (by simp only [Nat.card_Ioc,Nat.sub_zero])
    exact (mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (small n))).trans hE

end
end B33TauDominatedTails

end

section

namespace B33ThinBoundaryN

open Finset Filter Real B33OriginalThinBoundary B33FrozenData B33MovingBoundaryMass
open B33RankinOriginalN B33RankinGeometrySource B33BoundaryAssemble
open B33RHKernelMain (L)
open scoped Classical
noncomputable section

set_option maxRecDepth 4096 in
private theorem finite_mass {l f b : ℝ} (hl : 2 ≤ l)
    (hf : 432*l^153 ≤ f) (hb : 432*l^153 ≤ b) :
    36*l^71*(1/(f-1)+2/f+2/b) ≤ 1/(l^41)^2 := by
  have hl₀ : 0 < l := by linarith
  have hp : 1 ≤ l^153 := one_le_pow₀ (by linarith : 1 ≤ l)
  have hpf : 0 < l^153 := by positivity
  have hf₀ : 0 < f := by nlinarith only [hf,hp]
  have hb₀ : 0 < b := by nlinarith only [hb,hp]
  have hf₁ : 0 < f-1 := by nlinarith only [hf,hp]
  have h₁ : 1/(f-1) ≤ 1/(108*l^153) := one_div_le_one_div_of_le
    (by positivity) (by nlinarith only [hf,hp])
  have h₂ : 2/f ≤ 1/(108*l^153) := (div_le_div_iff₀ hf₀ (by positivity)).mpr
    (by nlinarith only [hf,hp])
  have h₃ : 2/b ≤ 1/(108*l^153) := (div_le_div_iff₀ hb₀ (by positivity)).mpr
    (by nlinarith only [hb,hp])
  have hpow : l^153=l^71*(l^41)^2 := by
    rw [show (153:ℕ)=71+41*2 by decide,pow_add,pow_mul]
  calc
    _ ≤ 36*l^71*(3/(108*l^153)) := mul_le_mul_of_nonneg_left
      ((add_le_add (add_le_add h₁ h₂) h₃).trans_eq (by ring)) (by positivity)
    _ = _ := by rw [hpow]; field_simp <;> ring

set_option maxRecDepth 4096 in
private theorem fine_mesh_lower (n : ℕ) (hl : 2 ≤ L n) :
    432*(L n)^153 ≤ (fineMesh n:ℝ) := by
  have hL : 1 ≤ L n := by linarith
  have h129 : (54:ℝ) ≤ (L n)^129 := by
    apply le_trans (by norm_num : (54:ℝ) ≤ 2^129)
    exact pow_le_pow_left₀ (by norm_num) hl 129
  have hh : 432*(L n)^153 ≤ 8*(L n)^282 := by
    rw [show (282:ℕ)=153+129 by decide,pow_add]
    nlinarith only [mul_le_mul_of_nonneg_left h129 (pow_nonneg (by linarith : 0 ≤ L n) 153)]
  exact hh.trans (Nat.le_ceil _)

set_option maxRecDepth 4096 in
private theorem eventually_B2_large :
    ∀ᶠ n : ℕ in atTop,432*(L n)^153 ≤ (B2 n:ℝ) := by
  filter_upwards [B33LogPower.eventually_log_le_rpow 153 (s:=1/3) (c:=1/864)
      (by norm_num) (by norm_num)] with n hn
  have hL : 1 ≤ L n := by unfold L; linarith [Real.log_natCast_nonneg n]
  have hp : 1 ≤ (L n)^153 := one_le_pow₀ hL
  have hf := Nat.lt_floor_add_one ((n:ℝ)^(1/3:ℝ))
  change (n:ℝ)^(1/3:ℝ) < (B2 n:ℝ)+1 at hf
  nlinarith only [hn,hf,hp]

set_option maxRecDepth 4096 in
private theorem eventual_endpoint_error :
    ∀ᶠ n : ℕ in atTop,(small n:ℝ)*(cofactorMax n:ℝ) ≤ (n:ℝ)/(L n^41)^2 := by
  filter_upwards [B33LogPower.eventually_log_le_rpow 82 (s:=497/4096) (c:=1)
      (by norm_num) (by norm_num),eventually_ge_atTop (1:ℕ)] with n hlog hn
  have hn₀ : (0:ℝ) < n := by exact_mod_cast hn
  have hL : 0 < L n := by unfold L; linarith [Real.log_natCast_nonneg n]
  have hE : (small n:ℝ)*(cofactorMax n:ℝ) ≤ (n:ℝ)^(3599/4096:ℝ) := by
    have hs : (small n:ℝ) ≤ (n:ℝ)^(7/16:ℝ) := Nat.floor_le (by positivity)
    have ha : (cofactorMax n:ℝ) ≤ (n:ℝ)^(7/16+15/4096:ℝ) := Nat.floor_le (by positivity)
    exact (mul_le_mul hs ha (by positivity) (by positivity)).trans_eq
      (by rw [←Real.rpow_add hn₀]; norm_num)
  apply (le_div_iff₀ (by positivity : 0 < (L n^41)^2)).mpr
  have hlog' : (L n^41)^2 ≤ (n:ℝ)^(497/4096:ℝ) := by
    simpa only [←pow_mul,one_mul] using hlog
  exact (mul_le_mul hE hlog' (sq_nonneg _) (by positivity)).trans_eq
    (by rw [←Real.rpow_add hn₀]; norm_num)

set_option maxRecDepth 4096 in
theorem thin_log_saving :
    ∀ᶠ n : ℕ in atTop,∀ (P : Finset ℕ) (mask : Mask) (W : ℕ → ℝ),
      (∀ a,0 < a → |W a| ≤ tau a) → (∀ p ∈ P,0 < p) →
      onShell n (B33CenteredMixed.smallPrimes n) P (fun _ => 0) (fun _ => (n:ℤ)) mask →
      |B33TauDominatedSource.centered n (B33CenteredMixed.smallPrimes n) P
        (badMask n (thinDivisors n) mask) W| ≤ (n:ℝ)/L n := by
  filter_upwards [B33AbsoluteTailScales.eventual_scales 1,eventually_B2_large,eventual_endpoint_error]
    with n hs hB hE
  intro P mask W hW hp hMask
  have hF := fine_mesh_lower n hs.hL
  have hpL : 1 ≤ (L n)^153 := one_le_pow₀ (by linarith [hs.hL])
  have hB₀ : 0 < B2 n := by
    have hh : (0:ℝ) < B2 n := by nlinarith only [hB,hpL]
    exact_mod_cast hh
  have hF₂ : 2 ≤ fineMesh n := by
    have hh : (2:ℝ) ≤ fineMesh n := by nlinarith only [hF,hpL]
    exact_mod_cast hh
  have hmass : (∑ d ∈ thinDivisors n,1/(d:ℝ)) ≤ 1/(L n^41)^2 := by
    apply (thin_reciprocal n hs.hn hB₀ hF₂).trans
    have hf₁ : 1 ≤ fineMesh n := by omega
    rw [Nat.cast_sub hf₁,Nat.cast_one]
    exact finite_mass hs.hL hF hB
  have herror : (small n:ℝ)*((thinDivisors n).card:ℝ) ≤ (n:ℝ)/(L n^41)^2 :=
    (mul_le_mul_of_nonneg_left (by exact_mod_cast thin_card n :
      ((thinDivisors n).card:ℝ) ≤ cofactorMax n) (Nat.cast_nonneg (small n))).trans hE
  simpa only [pow_one] using B33TauDominatedSource.original_bad_log_of_mass 1 n hs.hn hs.hL P
    (thinDivisors n) mask W hW hp (thin_positive n) hMask hmass herror

end
end B33ThinBoundaryN

end

section

namespace B33HighRankinReduction

open Finset Filter Real B33SelectorMaskSource B33RankinOriginalN B33RankinSmoothGeometry
open B33RankinGeometrySource B33SmoothRankin B33MixedConductorForm B33FrozenData
open B33CenteredMixed B33FrozenGridReduction B33FrozenGridMasks B33BoundaryAssemble
open B33MiddleHighReduction B33DyadicSelectorSource B33DyadicCoarseTotal B33TargetBridge
open B33RHKernelMain (L)
open scoped Classical
noncomputable section

def rankinDivisors (n : ℕ) : Finset ℕ :=
  badDivisors (U n) (cofactorMax n) (B33SmoothRankinBudget.smoothCut n)

def baseMask (n : ℕ) : Mask := selectedMask n (mesh n) (highChoice n 70)

def goodMask (n : ℕ) : Mask := fun q e p u =>
  baseMask n q e p u ∧ ¬ divisorBad (rankinDivisors n) (common n e*u)

def goodHigh (n : ℕ) : ℂ :=
  (2:ℂ)*(centered n (smallPrimes n) (largePrimes n) (goodMask n):ℂ)

theorem high_centered_partition (n : ℕ) :
    highCentered n=goodHigh n+
      (2:ℂ)*(centered n (smallPrimes n) (largePrimes n)
        (badMask n (rankinDivisors n) (baseMask n)):ℂ) := by
  have hs := centered_partition n (smallPrimes n) (largePrimes n) (baseMask n)
    (goodMask n) (badMask n (rankinDivisors n) (baseMask n))
    (fun _ _ _ _ _ _ _ h => sharp_lt (grid_sharp h.1))
    (fun q e p u => by
      dsimp only [goodMask,badMask]
      by_cases h : divisorBad (rankinDivisors n) (common n e*u) <;> simp only [h,and_true,and_false,
        not_true_eq_false,not_false_eq_true,or_false,false_or])
    (fun q e p u hgood hbad => hgood.2 hbad.2)
  unfold highCentered goodHigh
  change (2:ℂ)*(centered n (smallPrimes n) (largePrimes n) (baseMask n):ℂ)=_
  rw [hs,Complex.ofReal_add,mul_add]

theorem high_centered_minus_good (a : ℕ) :
    ∀ᶠ n : ℕ in atTop,‖highCentered n-goodHigh n‖ ≤ 2*(n:ℝ)/(L n)^a := by
  filter_upwards [original_rankin_log_saving a] with n hn
  have hwindow := grid_submask_window n (mesh n) (smallPrimes n) (largePrimes n) (baseMask n)
    (fun p hp => (large_specs hp).1.pos) (fun _ _ _ _ h => h.1)
  have hb := hn (largePrimes n) (baseMask n) (fun p hp => (large_specs hp).1.pos) hwindow
  rw [high_centered_partition,add_sub_cancel_left,norm_mul,
    show ‖(2:ℂ)‖=2 by norm_num,Complex.norm_real,Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

theorem high_fine_minus_good (hGRH : TwistedGRH.GRHH) :
    ∃ C : ℝ,0 < C ∧ ∀ᶠ n : ℕ in atTop,
      ‖highRemainder n-goodHigh n‖ ≤
        2*(n:ℝ)/L n+C*(n:ℝ)^(507/512:ℝ)*(L n)^79 := by
  obtain ⟨C,hC,hcoarse⟩ := selector_coarse_power hGRH
  refine ⟨C,hC,?_⟩
  filter_upwards [hcoarse,high_centered_minus_good 1] with n hc hg
  have hsel (ip j : ℕ) : ‖highSelector n 70 ip j‖ ≤ 1 := by
    unfold highSelector
    split_ifs <;> norm_num
  have hb := hc (highSelector n 70) (fun ip _ j _ => hsel ip j)
  have he : highRemainder n-goodHigh n=(highCentered n-goodHigh n)-
      selectorCoarse n (highSelector n 70) := by rw [high_source_split]; ring
  rw [he]
  simpa only [pow_one] using (norm_sub_le _ _).trans (add_le_add hg hb)

theorem frozen_iff_good_high (hRH : RiemannHypothesis) (hGRH : TwistedGRH.GRHH) :
    FrozenTarget ↔ lowerSmall goodHigh := by
  apply (frozen_iff_high hRH hGRH).trans
  apply lowerSmall_transfer
  intro ε hε
  obtain ⟨C,hC,hError⟩ := high_fine_minus_good hGRH
  have hlog : ∀ᶠ n : ℕ in atTop,4/ε ≤ Real.log (n:ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (4/ε)
  filter_upwards [hError,hlog,B33LogPower.eventually_log_le_rpow 79
    (s:=5/512) (c:=ε/(2*C)) (by norm_num) (by positivity),eventually_ge_atTop (1:ℕ)]
      with n he hl hc hn
  have hn₀ : (0:ℝ) < n := by exact_mod_cast hn
  have hL : 0 < L n := by unfold L; linarith [Real.log_natCast_nonneg n]
  have hsmall : 2*(n:ℝ)/L n ≤ (ε/2)*(n:ℝ) := by
    have hLn : 4/ε ≤ L n := by unfold L; linarith only [hl]
    have hh := (div_le_iff₀ hε).1 hLn
    apply (div_le_iff₀ hL).mpr
    nlinarith only [mul_le_mul_of_nonneg_right hh hn₀.le]
  have hpower : C*(n:ℝ)^(507/512:ℝ)*(L n)^79 ≤ (ε/2)*(n:ℝ) := calc
    _ ≤ C*(n:ℝ)^(507/512:ℝ)*(ε/(2*C)*(n:ℝ)^(5/512:ℝ)) :=
      mul_le_mul_of_nonneg_left hc (by positivity)
    _ = (ε/2)*((n:ℝ)^(507/512:ℝ)*(n:ℝ)^(5/512:ℝ)) := by field_simp
    _ = _ := by rw [←Real.rpow_add hn₀]; norm_num
  exact he.trans (by linarith only [hsmall,hpower])

end
end B33HighRankinReduction

end

section

namespace B33MediumPrime

open Finset ArithmeticFunction
open scoped Classical
noncomputable section

private theorem trunc_divisors {a : ℕ} (ha : 0 < a) (U : ℕ) :
    B33TrueShift.trunc U (a : ℤ) =
      ∑ d ∈ a.divisors, if d ≤ U then (moebius d : ℝ) else 0 := by
  unfold B33TrueShift.trunc
  simp only [Int.natCast_dvd_natCast]
  rw [← sum_filter, ← sum_filter]
  congr 1
  ext d
  simp only [mem_filter, mem_Ioc]
  exact ⟨fun h => ⟨Nat.mem_divisors.mpr ⟨h.2,ha.ne'⟩,h.1.2⟩,
    fun h => ⟨⟨Nat.pos_of_mem_divisors h.1,h.2⟩,Nat.dvd_of_mem_divisors h.1⟩⟩

theorem trunc_mul_prime {r a : ℕ} (hr : r.Prime) (ha : 0 < a) (hra : r.Coprime a)
    (U : ℕ) :
    B33TrueShift.trunc U ((r*a : ℕ) : ℤ) =
      B33TrueShift.trunc U (a : ℤ) - B33TrueShift.trunc (U/r) (a : ℤ) := by
  have hcop : ∀ d ∈ a.divisors, d.Coprime r := fun d hd =>
    hra.symm.coprime_dvd_left (Nat.dvd_of_mem_divisors hd)
  have hfirst :
      (∑ d ∈ a.divisors, if d.Coprime r ∧ 1*d ≤ U then (moebius d : ℝ) else 0) =
        B33TrueShift.trunc U (a : ℤ) := by
    rw [trunc_divisors ha]
    apply sum_congr rfl
    intro d hd
    rw [one_mul]
    by_cases h : d ≤ U
    · rw [ite_eq_left ⟨hcop d hd,h⟩,ite_eq_left h]
    · rw [ite_eq_right (fun hh => h hh.2),ite_eq_right h]
  have hsecond :
      (∑ d ∈ a.divisors, if d.Coprime r ∧ r*d ≤ U then (moebius d : ℝ) else 0) =
        B33TrueShift.trunc (U/r) (a : ℤ) := by
    rw [trunc_divisors ha]
    apply sum_congr rfl
    intro d hd
    have hcut : d ≤ U/r ↔ r*d ≤ U := by
      rw [Nat.le_div_iff_mul_le hr.pos,mul_comm r d]
    by_cases h : d ≤ U/r
    · rw [ite_eq_left ⟨hcop d hd,hcut.mp h⟩,ite_eq_left h]
    · rw [ite_eq_right (fun hh => h (hcut.mpr hh.2)),ite_eq_right h]
  rw [B33ShortFactorSplit.trunc_mul hr.pos ha U,hr.divisors,
    sum_insert (by simpa using hr.ne_one.symm),sum_singleton,hfirst,hsecond,
    moebius_apply_prime hr,moebius_apply_one]
  norm_num
  ring

theorem shared_progression_divisor {m r x y c d : ℕ} (hd : d ∣ c)
    (hc : m.Coprime c) (hy : (c : ℤ) ∣ (m : ℤ)*y-r) :
    (d : ℤ) ∣ (m : ℤ)*x-r ↔ (d : ℤ) ∣ (x : ℤ)-y := by
  have hdy : (d : ℤ) ∣ (m : ℤ)*y-r :=
    (Int.natCast_dvd_natCast.mpr hd).trans hy
  have hcop : IsCoprime (d : ℤ) (m : ℤ) :=
    Nat.isCoprime_iff_coprime.mpr (hc.coprime_dvd_right hd).symm
  constructor
  · intro hx
    apply hcop.dvd_of_dvd_mul_left
    simpa only [mul_sub,sub_sub_sub_cancel_right] using dvd_sub hx hdy
  · intro h
    simpa only [mul_sub,sub_add_sub_cancel] using dvd_add (dvd_mul_of_dvd_right h (m : ℤ)) hdy

end
end B33MediumPrime

end

section

namespace B33OriginalTruncFreezing

open Finset B33RankinGeometrySource B33ThresholdDivisors B33CollisionDivisors
open B33MovingBoundaryGrid
open scoped Classical
noncomputable section

theorem cell_left_positive (T H r : ℕ) (hT : 0 < T) (hTr : T ≤ r) :
    0 < left T H (cell T H r) := by
  have hW : cellWidth T H ≤ T := max_le hT (Nat.div_le_self _ _)
  have hW₀ : 0 < cellWidth T H := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  exact Nat.mul_pos (Nat.div_pos (hW.trans hTr) hW₀) hW₀

theorem trunc_cut_freeze (U H T r b : ℕ) (hH : 2 ≤ H) (hT : 0 < T)
    (hTr : T ≤ r) (hrU : r ≤ U)
    (hgood : ¬ divisorBad (edgeDivisors U H) (r*b)) :
    B33TrueShift.trunc (U/r) (b:ℤ)=
      B33TrueShift.trunc (U/left T H (cell T H r)) (b:ℤ) := by
  let r0 := left T H (cell T H r)
  have hr0 : 0 < r0 := cell_left_positive T H r hT hTr
  have hr : 0 < r := hT.trans_le hTr
  have hrl : r0 ≤ r := (anchors T H r).1
  have hsub : Ioc 0 (U/r) ⊆ Ioc 0 (U/r0) := by
    intro d hd
    obtain ⟨hd₀,hdU⟩ := mem_Ioc.mp hd
    have hprod := (Nat.le_div_iff_mul_le hr).mp hdU
    exact mem_Ioc.mpr ⟨hd₀,(Nat.le_div_iff_mul_le hr0).mpr
      ((Nat.mul_le_mul_left d hrl).trans hprod)⟩
  unfold B33TrueShift.trunc
  apply sum_subset hsub
  intro d hd hnot
  by_cases hdiv : (d:ℤ) ∣ (b:ℤ)
  · have hdb : d ∣ b := by exact_mod_cast hdiv
    have hd₀ := (mem_Ioc.mp hd).1
    have hleft : r0*d ≤ U := by
      simpa only [mul_comm] using (Nat.le_div_iff_mul_le hr0).mp (mem_Ioc.mp hd).2
    have hright : U < r*d := by
      have hnotD : ¬ d ≤ U/r := fun h => hnot (mem_Ioc.mpr ⟨hd₀,h⟩)
      have hh := (Nat.le_div_iff_mul_le hr).not.mp hnotD
      simpa only [mul_comm] using lt_of_not_ge hh
    have hex := cell_threshold_change U H T r d (r*b) hH hT hTr hrU hd₀ hleft hright
      (Nat.mul_dvd_mul_left r hdb)
    exact (hgood ⟨r*d,hex.2.1,hex.2.2⟩).elim
  · simp only [hdiv,ite_false]

theorem prime_trunc_freeze_good (D U H T r b : ℕ) (hr : r.Prime) (hb : 0 < b)
    (hH : 2 ≤ H) (hT : 0 < T) (hTr : T ≤ r) (hrI : r ∈ Ioc D U)
    (hcollision : ¬ divisorBad (products D U H) (r*b))
    (hedge : ¬ divisorBad (edgeDivisors U H) (r*b)) :
    B33TrueShift.trunc U ((r*b:ℕ):ℤ)=B33TrueShift.trunc U (b:ℤ)-
      B33TrueShift.trunc (U/left T H (cell T H r)) (b:ℤ) := by
  have hcop : r.Coprime b := by
    apply hr.coprime_iff_not_dvd.mpr
    intro hdiv
    have hprod := same_cell_product D U H r r r hrI hrI le_rfl le_rfl rfl
    exact hcollision ⟨r*r,hprod,Nat.mul_dvd_mul_left r hdiv⟩
  rw [B33MediumPrime.trunc_mul_prime hr hb hcop U]
  rw [trunc_cut_freeze U H T r b hH hT hTr (mem_Ioc.mp hrI).2 hedge]

end
end B33OriginalTruncFreezing

end

section

namespace B33HighCleanReduction

open Finset Filter Real B33BoundaryAssemble B33MixedConductorForm B33FrozenData
open B33CenteredMixed B33FrozenGridReduction B33RankinGeometrySource
open B33HighRankinReduction B33OriginalAbsoluteTails B33AbsoluteTailScales
open B33TargetBridge B33HighRankinSupport
open B33RHKernelMain (L)
open scoped Classical
noncomputable section

def collisionD (n : ℕ) : Finset ℕ := B33CollisionDivisors.products
  (B33SmoothRankinBudget.smoothCut n) (U n) (primeMesh 1 n)

def edgeD (n : ℕ) : Finset ℕ := B33ThresholdDivisors.edgeDivisors (U n) (primeMesh 1 n)

def targetD (n : ℕ) : Finset ℕ := B33ExceptionalPrimeDivisors.badPrimes n
  (B33SmoothRankinBudget.smoothCut n) (U n)

def dropMask (n : ℕ) (D : Finset ℕ) (mask : Mask) : Mask := fun q e p u =>
  mask q e p u ∧ ¬ divisorBad D (common n e*u)

def collisionGood (n : ℕ) : Mask := dropMask n (collisionD n) (goodMask n)
def edgeGood (n : ℕ) : Mask := dropMask n (edgeD n) (collisionGood n)
def cleanMask (n : ℕ) : Mask := dropMask n (targetD n) (edgeGood n)

def source (n : ℕ) (mask : Mask) : ℂ :=
  (2:ℂ)*(centered n (smallPrimes n) (largePrimes n) mask:ℂ)

def cleanHigh (n : ℕ) : ℂ := source n (cleanMask n)

private theorem drop_window (n : ℕ) (D : Finset ℕ) (mask : Mask)
    (h : onShell n (smallPrimes n) (largePrimes n) (fun _ => 0) (fun _ => (n:ℤ)) mask) :
    onShell n (smallPrimes n) (largePrimes n) (fun _ => 0) (fun _ => (n:ℤ)) (dropMask n D mask) :=
  fun q hq e he p hp u hu => h q hq e he p hp u hu.1

private theorem drop_error (n : ℕ) (D : Finset ℕ) (mask : Mask) (B : ℝ)
    (h : onShell n (smallPrimes n) (largePrimes n) (fun _ => 0) (fun _ => (n:ℤ)) mask)
    (hb : |centered n (smallPrimes n) (largePrimes n) (badMask n D mask)| ≤ B) :
    ‖source n mask-source n (dropMask n D mask)‖ ≤ 2*B := by
  have hs := centered_partition n (smallPrimes n) (largePrimes n) mask (dropMask n D mask)
    (badMask n D mask) (fun q hq e he p hp u hu => (h q hq e he p hp u hu).1)
    (fun q e p u => by
      dsimp only [dropMask,badMask]
      by_cases hh : divisorBad D (common n e*u) <;>
        simp only [hh,and_true,and_false,not_true_eq_false,not_false_eq_true,or_false,false_or])
    (fun _ _ _ _ hgood hbad => hgood.2 hbad.2)
  have he : source n mask-source n (dropMask n D mask)=
      (2:ℂ)*(centered n (smallPrimes n) (largePrimes n) (badMask n D mask):ℂ) := by
    unfold source
    rw [hs,Complex.ofReal_add,mul_add,add_sub_cancel_left]
  rw [he,norm_mul,show ‖(2:ℂ)‖=2 by norm_num,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left hb (by norm_num)

private theorem telescopic_norm (z0 z1 z2 z3 : ℂ) :
    ‖z0-z3‖ ≤ ‖z0-z1‖+‖z1-z2‖+‖z2-z3‖ := by
  rw [show z0-z3=(z0-z1)+(z1-z2)+(z2-z3) by ring]
  exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)

theorem good_minus_clean :
    ∀ᶠ n : ℕ in atTop,‖goodHigh n-cleanHigh n‖ ≤ 6*(n:ℝ)/L n := by
  filter_upwards [collision_log_saving 1,threshold_log_saving 1,target_prime_log_saving 1]
    with n hc he hp
  have hP (p : ℕ) (hp : p ∈ largePrimes n) : 0 < p := (large_specs hp).1.pos
  have h0 := grid_submask_window n (mesh n) (smallPrimes n) (largePrimes n) (goodMask n) hP
    (fun _ _ _ _ h => h.1.1)
  have h1 := drop_window n (collisionD n) (goodMask n) h0
  have h2 := drop_window n (edgeD n) (collisionGood n) h1
  have hb0 := drop_error n (collisionD n) (goodMask n) ((n:ℝ)/L n) h0
    (by simpa only [pow_one,collisionD] using hc (largePrimes n) (goodMask n) hP h0)
  have hb1 := drop_error n (edgeD n) (collisionGood n) ((n:ℝ)/L n) h1
    (by simpa only [pow_one,edgeD] using he (largePrimes n) (collisionGood n) hP h1)
  have hb2 := drop_error n (targetD n) (edgeGood n) ((n:ℝ)/L n) h2
    (by simpa only [pow_one,targetD] using hp (largePrimes n) (edgeGood n) hP h2)
  have hh := telescopic_norm (source n (goodMask n)) (source n (collisionGood n))
    (source n (edgeGood n)) (source n (cleanMask n))
  change ‖source n (goodMask n)-source n (cleanMask n)‖ ≤ _
  have hsum := (add_le_add (add_le_add hb0 hb1) hb2).trans_eq (show
    2*((n:ℝ)/L n)+2*((n:ℝ)/L n)+2*((n:ℝ)/L n)=6*(n:ℝ)/L n by ring)
  exact hh.trans (by simpa only [collisionGood,edgeGood,cleanMask] using hsum)

theorem clean_smooth_part (n q e p u : ℕ) (hn : 1 ≤ n) (he : 0 < e)
    (hp : p ∈ largePrimes n) (h : cleanMask n q e p u) :
    smoothPart (B33SmoothRankinBudget.smoothCut n) (common n e*u) ≤ U n := by
  have hh : goodMask n q e p u := h.1.1.1
  exact high_good_smooth_part n q e p u hn he hp hh.1 hh.2

theorem clean_short_target_coprime (n q e p u r : ℕ) (hn : 1 ≤ n)
    (hr : r.Prime) (hDr : B33SmoothRankinBudget.smoothCut n < r) (hrU : r ≤ U n)
    (hra : r ∣ common n e*u) (h : cleanMask n q e p u) : r.Coprime (n/common n e) := by
  by_contra hnot
  exact h.2 (B33ExceptionalPrimeDivisors.bad_target_prime n (common n e)
    (B33SmoothRankinBudget.smoothCut n) (U n) (common n e*u) r hn
    (Nat.gcd_dvd_left n e) hr hDr hrU hra hnot)

theorem frozen_iff_clean_high (hRH : RiemannHypothesis) (hGRH : TwistedGRH.GRHH) :
    FrozenTarget ↔ lowerSmall cleanHigh := by
  apply (frozen_iff_good_high hRH hGRH).trans
  apply lowerSmall_transfer
  intro ε hε
  have hlog : ∀ᶠ n : ℕ in atTop,6/ε ≤ log (n:ℝ) :=
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (6/ε)
  filter_upwards [good_minus_clean,hlog,eventually_ge_atTop (1:ℕ)] with n he hl hn
  have hn₀ : (0:ℝ) < n := by exact_mod_cast hn
  have hL : 0 < L n := by unfold L; linarith [log_natCast_nonneg n]
  have hLn : 6/ε ≤ L n := by unfold L; linarith only [hl]
  have hh := (div_le_iff₀ hε).mp hLn
  apply he.trans
  apply (div_le_iff₀ hL).mpr
  nlinarith only [mul_le_mul_of_nonneg_right hh hn₀.le]

end
end B33HighCleanReduction

end

section

namespace B33GlobalRamare

open Finset B33MovingBoundaryMass B33RankinGeometrySource
open scoped Classical
noncomputable section

def dividing (I : Finset ℕ) (a : ℕ) : Finset ℕ := I.filter (fun r => r ∣ a)
def weight (I : Finset ℕ) (b : ℕ) : ℝ := 1/(1+((dividing I b).card:ℝ))

theorem weight_nonneg (I : Finset ℕ) (b : ℕ) : 0 ≤ weight I b := by unfold weight; positivity

theorem erase_subset (I : Finset ℕ) (a r : ℕ) (hI : ∀ p ∈ I,p.Prime)
    (hr : r ∈ dividing I a) : (dividing I a).erase r ⊆ dividing I (a/r) := by
  intro p hp
  obtain ⟨hpr,hp⟩ := mem_erase.mp hp
  obtain ⟨hpI,hpdiv⟩ := mem_filter.mp hp
  obtain ⟨hrI,hrdiv⟩ := mem_filter.mp hr
  have hc := (Nat.coprime_primes (hI p hpI) (hI r hrI)).mpr hpr
  apply mem_filter.mpr
  refine ⟨hpI,hc.dvd_mul_left.mp ?_⟩
  rwa [Nat.mul_div_cancel' hrdiv]

theorem mass_le_one (I : Finset ℕ) (a : ℕ) (hI : ∀ p ∈ I,p.Prime) :
    (∑ r ∈ dividing I a,weight I (a/r)) ≤ 1 := by
  by_cases hS : (dividing I a).Nonempty
  · have hc₀ : (0:ℝ) < (dividing I a).card := by exact_mod_cast card_pos.mpr hS
    calc
      _ ≤ ∑ _r ∈ dividing I a,1/((dividing I a).card:ℝ) := by
        apply sum_le_sum
        intro r hr
        have he := card_erase_add_one hr
        have hc := card_le_card (erase_subset I a r hI hr)
        have hn : (dividing I a).card ≤ 1+(dividing I (a/r)).card := by omega
        apply one_div_le_one_div_of_le hc₀
        exact_mod_cast hn
      _ = 1 := by rw [sum_const,nsmul_eq_mul,mul_one_div,div_self hc₀.ne']
  · have he : dividing I a=∅ := not_nonempty_iff_eq_empty.mp hS
    rw [he,sum_empty]
    norm_num

theorem mass_eq_one (I : Finset ℕ) (a : ℕ) (hI : ∀ p ∈ I,p.Prime)
    (hS : (dividing I a).Nonempty) (hno : ∀ r ∈ dividing I a,¬ r ∣ a/r) :
    (∑ r ∈ dividing I a,weight I (a/r))=1 := by
  have hc₀ : (0:ℝ) < (dividing I a).card := by exact_mod_cast card_pos.mpr hS
  have hw (r : ℕ) (hr : r ∈ dividing I a) : weight I (a/r)=1/((dividing I a).card:ℝ) := by
    have he : (dividing I a).erase r=dividing I (a/r) := by
      apply subset_antisymm (erase_subset I a r hI hr)
      intro p hp
      obtain ⟨hpI,hpdiv⟩ := mem_filter.mp hp
      apply mem_erase.mpr
      refine ⟨?_,mem_filter.mpr ⟨hpI,hpdiv.trans (Nat.div_dvd_of_dvd (mem_filter.mp hr).2)⟩⟩
      intro hpr
      subst p
      exact hno r hr hpdiv
    have hc := card_erase_add_one hr
    rw [he] at hc
    have hden : (1:ℝ)+((dividing I (a/r)).card:ℝ)=((dividing I a).card:ℝ) := by
      exact_mod_cast (show 1+(dividing I (a/r)).card=(dividing I a).card by omega)
    unfold weight
    rw [hden]
  rw [sum_congr rfl hw,sum_const,nsmul_eq_mul,mul_one_div,div_self hc₀.ne']

theorem mass_eq_one_of_good (I : Finset ℕ) (a D U H : ℕ) (hI : ∀ p ∈ I,p.Prime)
    (hIU : I ⊆ Ioc D U) (hS : (dividing I a).Nonempty)
    (hgood : ¬ divisorBad (B33CollisionDivisors.products D U H) a) :
    (∑ r ∈ dividing I a,weight I (a/r))=1 := by
  apply mass_eq_one I a hI hS
  intro r hr hdiv
  have hrI := (mem_filter.mp hr).1
  have hrr := B33CollisionDivisors.same_cell_product D U H r r r (hIU hrI) (hIU hrI)
    le_rfl le_rfl rfl
  have hmul : r*r ∣ a := by
    have hh := Nat.mul_dvd_mul_left r hdiv
    rwa [Nat.mul_div_cancel' (mem_filter.mp hr).2] at hh
  exact hgood ⟨r*r,hrr,hmul⟩

theorem weighted_tau_bound (I : Finset ℕ) (a : ℕ) (hI : ∀ p ∈ I,p.Prime)
    (ha : 0 < a) (C : ℝ) (hC : 0 ≤ C) (F : ℕ → ℂ)
    (hF : ∀ r ∈ dividing I a,‖F r‖ ≤ C*tau (a/r)) :
    ‖∑ r ∈ dividing I a,(weight I (a/r):ℂ)*F r‖ ≤ C*tau a := by
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ r ∈ dividing I a,weight I (a/r)*(C*tau a) := by
      apply sum_le_sum
      intro r hr
      have hdiv := Nat.div_dvd_of_dvd (mem_filter.mp hr).2
      have ht : tau (a/r) ≤ tau a := by
        unfold tau
        exact_mod_cast card_le_card (Nat.divisors_subset_of_dvd ha.ne' hdiv)
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (weight_nonneg I (a/r))]
      exact mul_le_mul_of_nonneg_left ((hF r hr).trans (mul_le_mul_of_nonneg_left ht hC))
        (weight_nonneg I (a/r))
    _ = (∑ r ∈ dividing I a,weight I (a/r))*(C*tau a) := by rw [sum_mul]
    _ ≤ 1*(C*tau a) := mul_le_mul_of_nonneg_right (mass_le_one I a hI)
      (by unfold tau; positivity)
    _ = _ := one_mul _

private theorem trunc_abs (V b : ℕ) (hb : 0 < b) : |B33TrueShift.trunc V (b:ℤ)| ≤ tau b := by
  have h := B33PrincipalBoundary.scaled_trunc_abs (g:=1) (u:=b) (U:=V) (by norm_num) hb
  simpa only [one_mul,tau,Nat.divisors_one,card_singleton,Nat.cast_one,one_mul] using h

theorem frozen_difference_bound (I : Finset ℕ) (a V : ℕ) (hI : ∀ p ∈ I,p.Prime)
    (ha : 0 < a) (cut : ℕ → ℕ) (w : ℕ → ℂ) (hw : ∀ r ∈ dividing I a,‖w r‖ ≤ 1) :
    ‖∑ r ∈ dividing I a,(weight I (a/r):ℂ)*
      (((B33TrueShift.trunc V ((a/r:ℕ):ℤ)-B33TrueShift.trunc (cut r) ((a/r:ℕ):ℤ):ℝ):ℂ)*w r)‖ ≤
        2*tau a := by
  apply weighted_tau_bound I a hI ha 2 (by norm_num)
  intro r hr
  have hrI := (mem_filter.mp hr).1
  have hrdiv := (mem_filter.mp hr).2
  have hb := Nat.div_pos (Nat.le_of_dvd ha hrdiv) (hI r hrI).pos
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  have hAbs : |B33TrueShift.trunc V ((a/r:ℕ):ℤ)-
      B33TrueShift.trunc (cut r) ((a/r:ℕ):ℤ)| ≤ 2*tau (a/r) := by
    exact ((abs_sub _ _).trans (add_le_add (trunc_abs V (a/r) hb)
      (trunc_abs (cut r) (a/r) hb))).trans_eq (by ring)
  exact (mul_le_mul hAbs (hw r hr) (norm_nonneg _) (by unfold tau; positivity)).trans_eq
    (by ring)

end
end B33GlobalRamare

end

section

namespace B33RamareTrunc

open Finset B33GlobalRamare B33RankinGeometrySource B33MovingBoundaryMass
open B33MovingBoundaryGrid B33OriginalTruncFreezing
open scoped Classical
noncomputable section

def primes (D U : ℕ) : Finset ℕ := (Ioc D U).filter Nat.Prime

def primeScale (r : ℕ) : ℕ := 2^r.log2

def frozenCut (U H r : ℕ) : ℕ := U/left (primeScale r) H (cell (primeScale r) H r)

def frozen (D U H a : ℕ) : ℝ :=
  ∑ r ∈ dividing (primes D U) a,weight (primes D U) (a/r)*
    (B33TrueShift.trunc U ((a/r:ℕ):ℤ)-B33TrueShift.trunc (frozenCut U H r) ((a/r:ℕ):ℤ))

def rough (D U a : ℕ) : ℝ :=
  if dividing (primes D U) a=∅ then B33TrueShift.trunc U (a:ℤ) else 0

theorem primes_prime (D U : ℕ) : ∀ r ∈ primes D U,r.Prime :=
  fun _ hr => (mem_filter.mp hr).2

theorem frozen_term (D U H a r : ℕ) (ha : 0 < a) (hH : 2 ≤ H)
    (hr : r ∈ dividing (primes D U) a)
    (hc : ¬ divisorBad (B33CollisionDivisors.products D U H) a)
    (he : ¬ divisorBad (B33ThresholdDivisors.edgeDivisors U H) a) :
    B33TrueShift.trunc U (a:ℤ)=
      B33TrueShift.trunc U ((a/r:ℕ):ℤ)-
        B33TrueShift.trunc (frozenCut U H r) ((a/r:ℕ):ℤ) := by
  obtain ⟨hrI,hrdiv⟩ := mem_filter.mp hr
  have hp := primes_prime D U r hrI
  have hb := Nat.div_pos (Nat.le_of_dvd ha hrdiv) hp.pos
  have hEq : r*(a/r)=a := Nat.mul_div_cancel' hrdiv
  have hh := prime_trunc_freeze_good D U H (primeScale r) r (a/r) hp hb hH
    (by unfold primeScale; positivity) (Nat.log2_self_le hp.ne_zero) (mem_filter.mp hrI).1
    (by rwa [hEq]) (by rwa [hEq])
  simpa only [hEq,frozenCut] using hh

theorem trunc_decomposition (D U H a : ℕ) (ha : 0 < a) (hH : 2 ≤ H)
    (hc : ¬ divisorBad (B33CollisionDivisors.products D U H) a)
    (he : ¬ divisorBad (B33ThresholdDivisors.edgeDivisors U H) a) :
    B33TrueShift.trunc U (a:ℤ)=rough D U a+frozen D U H a := by
  by_cases hS : dividing (primes D U) a=∅
  · simp only [rough,frozen,hS,ite_true,sum_empty,add_zero]
  · have hne : (dividing (primes D U) a).Nonempty := nonempty_iff_ne_empty.mpr hS
    have hm := mass_eq_one_of_good (primes D U) a D U H (primes_prime D U)
      (filter_subset _ _) hne hc
    simp only [rough,hS,ite_false,zero_add,frozen]
    calc
      _ = ∑ r ∈ dividing (primes D U) a,weight (primes D U) (a/r)*
          B33TrueShift.trunc U (a:ℤ) := by rw [←sum_mul,hm,one_mul]
      _ = _ := sum_congr rfl (fun r hr => by rw [frozen_term D U H a r ha hH hr hc he])

theorem frozen_bound (D U H a : ℕ) (ha : 0 < a) :
    |frozen D U H a| ≤ 2*tau a := by
  have h := frozen_difference_bound (primes D U) a U (primes_prime D U) ha
    (frozenCut U H) (fun _ => 1) (fun _ _ => by norm_num)
  have hEq : (frozen D U H a:ℂ)=
      ∑ r ∈ dividing (primes D U) a,(weight (primes D U) (a/r):ℂ)*
        (((B33TrueShift.trunc U ((a/r:ℕ):ℤ)-
          B33TrueShift.trunc (frozenCut U H r) ((a/r:ℕ):ℤ):ℝ):ℂ)*1) := by
    simp only [frozen,Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_sub,mul_one]
  rw [←hEq,Complex.norm_real,Real.norm_eq_abs] at h
  exact h

theorem rough_bound (D U a : ℕ) (ha : 0 < a) : |rough D U a| ≤ tau a := by
  unfold rough
  split_ifs
  · have h := B33PrincipalBoundary.scaled_trunc_abs (g:=1) (u:=a) (U:=U) (by norm_num) ha
    simpa only [one_mul,tau,Nat.divisors_one,card_singleton,Nat.cast_one,one_mul] using h
  · simp only [abs_zero]
    unfold tau
    positivity

def error (D U H a : ℕ) : ℝ :=
  B33TrueShift.trunc U (a:ℤ)-(rough D U a+frozen D U H a)

theorem error_bound (D U H a : ℕ) (ha : 0 < a) : |error D U H a| ≤ 4*tau a := by
  have ht := B33PrincipalBoundary.scaled_trunc_abs (g:=1) (u:=a) (U:=U) (by norm_num) ha
  have ht' : |B33TrueShift.trunc U (a:ℤ)| ≤ tau a := by
    simpa only [one_mul,tau,Nat.divisors_one,card_singleton,Nat.cast_one,one_mul] using ht
  exact ((abs_sub _ _).trans (add_le_add ht'
    ((abs_add_le _ _).trans (add_le_add (rough_bound D U a ha) (frozen_bound D U H a ha))))).trans_eq
      (by ring)

theorem error_zero (D U H a : ℕ) (ha : 0 < a) (hH : 2 ≤ H)
    (hc : ¬ divisorBad (B33CollisionDivisors.products D U H) a)
    (he : ¬ divisorBad (B33ThresholdDivisors.edgeDivisors U H) a) : error D U H a=0 := by
  unfold error
  rw [trunc_decomposition D U H a ha hH hc he,sub_self]

end
end B33RamareTrunc

end

section

namespace B33RamareSource

open Finset Filter B33BoundaryAssemble B33FrozenData B33CenteredMixed
open B33MixedConductorForm B33HighCleanReduction B33AbsoluteTailScales
open B33TargetBridge
open scoped Classical
noncomputable section

def roughWeight (n a : ℕ) : ℝ := B33RamareTrunc.rough (B33SmoothRankinBudget.smoothCut n) (U n) a

def frozenWeight (n a : ℕ) : ℝ := B33RamareTrunc.frozen (B33SmoothRankinBudget.smoothCut n)
  (U n) (primeMesh 1 n) a

def roughHigh (n : ℕ) : ℂ := (2:ℂ)*
  (B33TauDominatedSource.centered n (smallPrimes n) (largePrimes n) (cleanMask n) (roughWeight n):ℂ)

def frozenHigh (n : ℕ) : ℂ := (2:ℂ)*
  (B33TauDominatedSource.centered n (smallPrimes n) (largePrimes n) (cleanMask n) (frozenWeight n):ℂ)

def splitHigh (n : ℕ) : ℂ := roughHigh n+frozenHigh n

theorem clean_decomposition (n : ℕ) (hH : 2 ≤ primeMesh 1 n) :
    cleanHigh n=roughHigh n+frozenHigh n := by
  have hpoint := B33TauDominatedSource.centered_congr n (smallPrimes n) (largePrimes n)
    (cleanMask n) (fun a => B33TrueShift.trunc (U n) (a:ℤ))
    (fun a => roughWeight n a+frozenWeight n a) (by
      intro q hq e he p hp u hu hm
      have ha : 0 < common n e*u := Nat.mul_pos
        (Nat.gcd_pos_of_pos_right n (mem_Ioc.mp he).1) (mem_Ioc.mp hu).1
      exact B33RamareTrunc.trunc_decomposition (B33SmoothRankinBudget.smoothCut n)
        (U n) (primeMesh 1 n) (common n e*u) ha hH
        (by simpa only [collisionD] using hm.1.1.2)
        (by simpa only [edgeD] using hm.1.2))
  unfold cleanHigh source roughHigh frozenHigh
  rw [←B33TauDominatedSource.original_weight,hpoint,B33TauDominatedSource.centered_add,
    Complex.ofReal_add,mul_add]

theorem eventual_clean_decomposition : ∀ᶠ n : ℕ in atTop,cleanHigh n=splitHigh n := by
  filter_upwards [eventual_scales 1] with n hn
  exact clean_decomposition n hn.hH

theorem frozen_iff_split_high (hRH : RiemannHypothesis) (hGRH : TwistedGRH.GRHH) :
    FrozenTarget ↔ lowerSmall splitHigh := by
  apply (frozen_iff_clean_high hRH hGRH).trans
  apply lowerSmall_transfer
  intro ε hε
  filter_upwards [eventual_clean_decomposition] with n hn
  rw [hn,sub_self,norm_zero]
  exact mul_nonneg hε.le (Nat.cast_nonneg n)

end
end B33RamareSource

end

section

namespace B33RamareWindowLoss

open Finset B33FrozenData B33FrozenGridReduction B33FrozenRectangles B33MovingBoundaryGrid
open B33FineAtCommonRectangle B33OriginalThinBoundary B33OriginalProductWindow B33ProductWindowShrink
open B33GlobalRamare B33RamareTrunc B33RamareSource B33RankinGeometrySource B33MovingBoundaryMass
open scoped Classical
noncomputable section

def globalPrimes (n : ℕ) : Finset ℕ := primes (B33SmoothRankinBudget.smoothCut n) (U n)
def boxIndex (n a : ℕ) : ℕ×ℕ := (a.log2,cell (2^a.log2) (mesh n) a)
def primeLeft (n r : ℕ) : ℕ := left (primeScale r) (fineMesh n) (cell (primeScale r) (fineMesh n) r)
def primeRight (n r : ℕ) : ℕ := right (primeScale r) (fineMesh n) (cell (primeScale r) (fineMesh n) r)

def retained (n a r : ℕ) : Prop := shrunk (endpoints n (boxIndex n a)).1
  (endpoints n (boxIndex n a)).2 (primeLeft n r) (primeRight n r) (a/r)

def rowValue (n a r : ℕ) : ℝ := B33TrueShift.trunc (U n) ((a/r:ℕ):ℤ)-
  B33TrueShift.trunc (frozenCut (U n) (B33AbsoluteTailScales.primeMesh 1 n) r) ((a/r:ℕ):ℤ)

def keptWeight (n a : ℕ) : ℝ := ∑ r ∈ dividing (globalPrimes n) a,
  weight (globalPrimes n) (a/r)*rowValue n a r*(if retained n a r then 1 else 0)

def lossWeight (n a : ℕ) : ℝ := ∑ r ∈ dividing (globalPrimes n) a,
  weight (globalPrimes n) (a/r)*rowValue n a r*(if retained n a r then 0 else 1)

theorem frozen_partition (n a : ℕ) : frozenWeight n a=keptWeight n a+lossWeight n a := by
  unfold frozenWeight B33RamareTrunc.frozen keptWeight lossWeight rowValue globalPrimes
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro r _
  by_cases h : retained n a r <;>
    simp only [h,ite_true,ite_false,mul_one,mul_zero,zero_add,add_zero]

private theorem finite_weight_bound (n a : ℕ) (ha : 0 < a) (w : ℕ → ℝ)
    (hw : ∀ r ∈ dividing (globalPrimes n) a,|w r| ≤ 1) :
    |∑ r ∈ dividing (globalPrimes n) a,weight (globalPrimes n) (a/r)*rowValue n a r*w r| ≤ 2*tau a := by
  have h := frozen_difference_bound (globalPrimes n) a (U n)
    (primes_prime (B33SmoothRankinBudget.smoothCut n) (U n)) ha
    (frozenCut (U n) (B33AbsoluteTailScales.primeMesh 1 n)) (fun r => (w r:ℂ))
    (fun r hr => by rw [Complex.norm_real,Real.norm_eq_abs]; exact hw r hr)
  have heq : ((∑ r ∈ dividing (globalPrimes n) a,
      weight (globalPrimes n) (a/r)*rowValue n a r*w r:ℝ):ℂ)=
      ∑ r ∈ dividing (globalPrimes n) a,(weight (globalPrimes n) (a/r):ℂ)*
        (((B33TrueShift.trunc (U n) ((a/r:ℕ):ℤ)-
          B33TrueShift.trunc (frozenCut (U n) (B33AbsoluteTailScales.primeMesh 1 n) r) ((a/r:ℕ):ℤ):ℝ):ℂ)*
          (w r:ℂ)) := by
    simp only [Complex.ofReal_sum,Complex.ofReal_mul,rowValue,Complex.ofReal_sub,mul_assoc]
  rw [←heq,Complex.norm_real,Real.norm_eq_abs] at h
  exact h

theorem loss_bound (n a : ℕ) (ha : 0 < a) : |lossWeight n a| ≤ 2*tau a := by
  apply finite_weight_bound n a ha
  intro r _
  split_ifs <;> norm_num

theorem kept_bound (n a : ℕ) (ha : 0 < a) : |keptWeight n a| ≤ 2*tau a := by
  apply finite_weight_bound n a ha
  intro r _
  split_ifs <;> norm_num

theorem actual_box_index (n a : ℕ) (hband : a ∈ Ioc (B2 n) (B3 n)) (hmesh : 0 < mesh n) :
    (boxIndex n a).1 ∈ dyadicRange n ∧ (boxIndex n a).2 ∈ range (4*mesh n) ∧
      a ∈ cofactorBox n 1 (mesh n) (boxIndex n a).1 (boxIndex n a).2 := by
  have ha : 0 < a := (Nat.zero_le _).trans_lt (mem_Ioc.mp hband).1
  have hB : 0 < B3 n := ha.trans_le (mem_Ioc.mp hband).2
  have hj : a.log2 ∈ dyadicRange n := mem_range.mpr (Nat.lt_succ_of_le
    ((Nat.le_log2 hB.ne').mpr ((Nat.log2_self_le ha.ne').trans (mem_Ioc.mp hband).2)))
  have hpow : a < 2*(2^a.log2) := by
    simpa only [pow_succ,mul_comm] using (Nat.lt_log2_self (n:=a))
  have hk := mem_range.mpr (cell_lt hmesh hpow)
  refine ⟨hj,hk,?_⟩
  simp only [cofactorBox,mem_filter,mem_Ioc,Nat.div_one,one_mul,boxIndex]
  simpa using mem_Ioc.mp hband

theorem lost_label_bad (n a r : ℕ) (hband : a ∈ Ioc (B2 n) (B3 n))
    (hA : a ≤ B33RankinOriginalN.cofactorMax n) (hmesh : 0 < mesh n) (hF : 2 ≤ fineMesh n)
    (hr : r ∈ dividing (globalPrimes n) a) (hnot : ¬ retained n a r) :
    divisorBad (thinDivisors n) a := by
  have ha : 0 < a := (Nat.zero_le _).trans_lt (mem_Ioc.mp hband).1
  have hprime := primes_prime (B33SmoothRankinBudget.smoothCut n) (U n) r (mem_filter.mp hr).1
  have hT : primeScale r ≤ r := Nat.log2_self_le hprime.ne_zero
  have hT₀ : 0 < primeScale r := by unfold primeScale; positivity
  have hL : 0 < primeLeft n r := B33OriginalTruncFreezing.cell_left_positive
    (primeScale r) (fineMesh n) r hT₀ hT
  have hR : 0 < primeRight n r := hprime.pos.trans_le (anchors (primeScale r) (fineMesh n) r).2
  have hmul : r*(a/r)=a := Nat.mul_div_cancel' (mem_filter.mp hr).2
  obtain ⟨hj,hk,hbox⟩ := actual_box_index n a hband hmesh
  have hv : a/r ∉ longInterval (endpoints n (boxIndex n a)).1 (endpoints n (boxIndex n a)).2
      1 (primeLeft n r) (primeRight n r) := by
    intro hv
    apply hnot
    simpa only [one_mul,retained] using (long_interval_iff _ _ 1 _ _ (a/r) (by norm_num) hL hR).mp hv
  have hh := actual_loss_bad n 1 (boxIndex n a).1 (boxIndex n a).2
    (primeLeft n r) (primeRight n r) r (a/r) (by norm_num) hj hk hF hL hR
    (anchors (primeScale r) (fineMesh n) r).1 (anchors (primeScale r) (fineMesh n) r).2
    (anchor_width hT) (by simpa only [hmul] using hbox) (by simpa only [one_mul,hmul] using hA) hv
  simpa only [one_mul,hmul] using hh

theorem loss_zero_outside (n a : ℕ) (hband : a ∈ Ioc (B2 n) (B3 n))
    (hA : a ≤ B33RankinOriginalN.cofactorMax n) (hmesh : 0 < mesh n) (hF : 2 ≤ fineMesh n)
    (hgood : ¬ divisorBad (thinDivisors n) a) : lossWeight n a=0 := by
  unfold lossWeight
  apply sum_eq_zero
  intro r hr
  have hret : retained n a r := by
    by_contra hh
    exact hgood (lost_label_bad n a r hband hA hmesh hF hr hh)
  simp only [hret,ite_true,mul_zero]

end
end B33RamareWindowLoss

end

section

namespace B33TauMaskPartition

open Finset B33BoundaryAssemble B33BoundaryReindex B33MixedConductorForm B33FrozenData
open scoped Classical
noncomputable section

private theorem filter_partition (S : Finset ℕ) (D D₁ D₂ : ℕ → Prop) (W : ℕ → ℝ)
    (h : ∀ u,D u ↔ D₁ u ∨ D₂ u) (hd : ∀ u,D₁ u → ¬D₂ u) :
    (∑ u ∈ S.filter D,W u)=(∑ u ∈ S.filter D₁,W u)+(∑ u ∈ S.filter D₂,W u) := by
  simp only [sum_filter]
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro u _
  by_cases h₁ : D₁ u
  · simp only [h u,h₁,hd u h₁,true_or,ite_true,ite_false,add_zero]
  · by_cases h₂ : D₂ u <;>
      simp only [h u,h₁,h₂,false_or,ite_true,ite_false,zero_add,add_zero]

theorem centered_partition (n : ℕ) (Q P : Finset ℕ) (D D₁ D₂ : Mask) (W : ℕ → ℝ)
    (h : ∀ q e p u,D q e p u ↔ D₁ q e p u ∨ D₂ q e p u)
    (hd : ∀ q e p u,D₁ q e p u → ¬D₂ q e p u) :
    B33TauDominatedSource.centered n Q P D W=
      B33TauDominatedSource.centered n Q P D₁ W+B33TauDominatedSource.centered n Q P D₂ W := by
  have hgeo (q e p : ℕ) :
      (∑ u ∈ geoTerms n q e p (D q e p),W (common n e*u))=
        (∑ u ∈ geoTerms n q e p (D₁ q e p),W (common n e*u))+
        (∑ u ∈ geoTerms n q e p (D₂ q e p),W (common n e*u)) := by
    unfold geoTerms
    simp only [sum_filter]
    rw [←sum_add_distrib]
    apply sum_congr rfl
    intro u _
    by_cases h₁ : D₁ q e p u
    · simp [h q e p u,h₁,hd q e p u h₁]
    · by_cases h₂ : D₂ q e p u <;> simp [h q e p u,h₁,h₂]
  have hpr (q e p : ℕ) :
      (∑ u ∈ (cofactors n e).filter (principalMask n q e D p),W (common n e*u))=
        (∑ u ∈ (cofactors n e).filter (principalMask n q e D₁ p),W (common n e*u))+
        (∑ u ∈ (cofactors n e).filter (principalMask n q e D₂ p),W (common n e*u)) := by
    apply filter_partition
    · intro u
      dsimp only [principalMask]
      have hh := h q e p u
      tauto
    · intro u hu₁ hu₂
      exact hd q e p u hu₁.1 hu₂.1
  unfold B33TauDominatedSource.centered B33TauDominatedGeometry.geometry B33TauDominatedPrincipal.principal
  simp_rw [hgeo,hpr]
  simp only [sum_add_distrib,mul_add,add_div]
  ring

end
end B33TauMaskPartition

end

section

namespace B33FrozenPadding

open Finset Filter B33BoundaryAssemble B33MixedConductorForm B33FrozenData B33CenteredMixed
open B33HighCleanReduction B33HighRankinReduction B33RamareSource B33RankinGeometrySource
open B33TauDominatedTails B33TargetBridge
open B33RHKernelMain (L)
open scoped Classical
noncomputable section

def normalized (n a : ℕ) : ℝ := frozenWeight n a/2

def paddedMask (n : ℕ) : Mask := dropMask n (targetD n) (baseMask n)
def rankinMask (n : ℕ) : Mask := dropMask n (rankinDivisors n) (paddedMask n)
def collisionMask (n : ℕ) : Mask := dropMask n (collisionD n) (rankinMask n)
def edgeMask (n : ℕ) : Mask := dropMask n (edgeD n) (collisionMask n)

def weightedSource (n : ℕ) (mask : Mask) : ℂ := (2:ℂ)*
  (B33TauDominatedSource.centered n (smallPrimes n) (largePrimes n) mask (frozenWeight n):ℂ)

def paddedFrozen (n : ℕ) : ℂ := weightedSource n (paddedMask n)
def paddedSplitHigh (n : ℕ) : ℂ := roughHigh n+paddedFrozen n

theorem normalized_bound (n a : ℕ) (ha : 0 < a) :
    |normalized n a| ≤ B33MovingBoundaryMass.tau a := by
  have h := B33RamareTrunc.frozen_bound (B33SmoothRankinBudget.smoothCut n)
    (U n) (B33AbsoluteTailScales.primeMesh 1 n) a ha
  change |frozenWeight n a| ≤ 2*B33MovingBoundaryMass.tau a at h
  unfold normalized
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mpr (by linarith only [h])

private theorem centered_scale (n : ℕ) (mask : Mask) :
    B33TauDominatedSource.centered n (smallPrimes n) (largePrimes n) mask (frozenWeight n)=
      2*B33TauDominatedSource.centered n (smallPrimes n) (largePrimes n) mask (normalized n) := by
  have hw : (fun a => 2*normalized n a)=frozenWeight n := by
    funext a
    unfold normalized
    ring
  have h := B33TauDominatedSource.centered_mul n (smallPrimes n) (largePrimes n) mask (normalized n) 2
  rwa [hw] at h

private theorem drop_error (n : ℕ) (D : Finset ℕ) (mask : Mask) (B : ℝ)
    (hb : |B33TauDominatedSource.centered n (smallPrimes n) (largePrimes n)
      (badMask n D mask) (normalized n)| ≤ B) :
    ‖weightedSource n mask-weightedSource n (dropMask n D mask)‖ ≤ 4*B := by
  have hs := B33TauMaskPartition.centered_partition n (smallPrimes n) (largePrimes n)
    mask (dropMask n D mask) (badMask n D mask) (frozenWeight n)
    (fun q e p u => by
      dsimp only [dropMask,badMask]
      tauto)
    (fun _ _ _ _ hg hb => hg.2 hb.2)
  have hEq : weightedSource n mask-weightedSource n (dropMask n D mask)=
      (4:ℂ)*(B33TauDominatedSource.centered n (smallPrimes n) (largePrimes n)
        (badMask n D mask) (normalized n):ℂ) := by
    unfold weightedSource
    rw [hs,centered_scale n (badMask n D mask),Complex.ofReal_add,Complex.ofReal_mul]
    push_cast
    ring
  rw [hEq,norm_mul,show ‖(4:ℂ)‖=4 by norm_num,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left hb (by norm_num)

private theorem same_final_mask (n : ℕ) : edgeMask n=cleanMask n := by
  funext q e p u
  apply propext
  dsimp only [edgeMask,collisionMask,rankinMask,paddedMask,cleanMask,edgeGood,collisionGood,
    dropMask,goodMask]
  tauto

private theorem drop_window (n : ℕ) (D : Finset ℕ) (mask : Mask)
    (h : onShell n (smallPrimes n) (largePrimes n) (fun _ => 0) (fun _ => (n:ℤ)) mask) :
    onShell n (smallPrimes n) (largePrimes n) (fun _ => 0) (fun _ => (n:ℤ)) (dropMask n D mask) :=
  fun q hq e he p hp u hu => h q hq e he p hp u hu.1

theorem frozen_minus_padded :
    ∀ᶠ n : ℕ in atTop,‖frozenHigh n-paddedFrozen n‖ ≤ 12*(n:ℝ)/L n := by
  filter_upwards [rankin_log_saving 1,collision_log_saving 1,threshold_log_saving 1]
    with n hr hc he
  have hP (p : ℕ) (hp : p ∈ largePrimes n) : 0 < p := (B33FrozenGridReduction.large_specs hp).1.pos
  have hb := grid_submask_window n (B33FrozenGridReduction.mesh n) (smallPrimes n) (largePrimes n)
    (baseMask n) hP (fun _ _ _ _ h => h.1)
  have h0 := drop_window n (targetD n) (baseMask n) hb
  have h1 := drop_window n (rankinDivisors n) (paddedMask n) h0
  have h2 := drop_window n (collisionD n) (rankinMask n) h1
  have hh0 := drop_error n (rankinDivisors n) (paddedMask n) ((n:ℝ)/L n)
    (by simpa only [pow_one,rankinDivisors] using (hr (largePrimes n) (paddedMask n)
      (normalized n) (normalized_bound n) hP h0))
  have hh1 := drop_error n (collisionD n) (rankinMask n) ((n:ℝ)/L n)
    (by simpa only [pow_one,collisionD] using (hc (largePrimes n) (rankinMask n)
      (normalized n) (normalized_bound n) hP h1))
  have hh2 := drop_error n (edgeD n) (collisionMask n) ((n:ℝ)/L n)
    (by simpa only [pow_one,edgeD] using (he (largePrimes n) (collisionMask n)
      (normalized n) (normalized_bound n) hP h2))
  have htri : ‖weightedSource n (paddedMask n)-weightedSource n (edgeMask n)‖ ≤
      ‖weightedSource n (paddedMask n)-weightedSource n (rankinMask n)‖+
      ‖weightedSource n (rankinMask n)-weightedSource n (collisionMask n)‖+
      ‖weightedSource n (collisionMask n)-weightedSource n (edgeMask n)‖ := by
    rw [show weightedSource n (paddedMask n)-weightedSource n (edgeMask n)=
      (weightedSource n (paddedMask n)-weightedSource n (rankinMask n))+
      (weightedSource n (rankinMask n)-weightedSource n (collisionMask n))+
      (weightedSource n (collisionMask n)-weightedSource n (edgeMask n)) by ring]
    exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  have hsum := (add_le_add (add_le_add hh0 hh1) hh2).trans_eq (show
    4*((n:ℝ)/L n)+4*((n:ℝ)/L n)+4*((n:ℝ)/L n)=12*(n:ℝ)/L n by ring)
  have hfinal : weightedSource n (edgeMask n)=frozenHigh n := by rw [same_final_mask]; rfl
  rw [norm_sub_rev]
  change ‖weightedSource n (paddedMask n)-frozenHigh n‖ ≤ _
  rw [←hfinal]
  exact htri.trans (by simpa only [rankinMask,collisionMask,edgeMask] using hsum)

theorem frozen_iff_padded_split (hRH : RiemannHypothesis) (hGRH : TwistedGRH.GRHH) :
    FrozenTarget ↔ lowerSmall paddedSplitHigh := by
  apply (B33RamareSource.frozen_iff_split_high hRH hGRH).trans
  apply lowerSmall_transfer
  intro ε hε
  have hlog : ∀ᶠ n : ℕ in atTop,12/ε ≤ Real.log (n:ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (12/ε)
  filter_upwards [frozen_minus_padded,hlog,eventually_ge_atTop (1:ℕ)] with n he hl hn
  have hn₀ : (0:ℝ) < n := by exact_mod_cast hn
  have hL : 0 < L n := by unfold L; linarith [Real.log_natCast_nonneg n]
  have hLn : 12/ε ≤ L n := by unfold L; linarith only [hl]
  have hh := (div_le_iff₀ hε).mp hLn
  have hEq : splitHigh n-paddedSplitHigh n=frozenHigh n-paddedFrozen n := by
    unfold splitHigh paddedSplitHigh
    ring
  rw [hEq]
  apply he.trans
  apply (div_le_iff₀ hL).mpr
  nlinarith only [mul_le_mul_of_nonneg_right hh hn₀.le]

end
end B33FrozenPadding

end

section

namespace B33ShrunkFrozenReduction

open Finset Filter B33BoundaryAssemble B33FrozenData B33FrozenGridReduction B33CenteredMixed
open B33MixedConductorForm B33HighRankinSupport B33RamareSource B33FrozenPadding
open B33RankinGeometrySource B33OriginalThinBoundary B33RamareWindowLoss
open B33TargetBridge
open B33RHKernelMain (L)
open scoped Classical
noncomputable section

def normalizedLoss (n a : ℕ) : ℝ := lossWeight n a/2
def shrunkFrozen (n : ℕ) : ℂ := (2:ℂ)*
  (B33TauDominatedSource.centered n (smallPrimes n) (largePrimes n) (paddedMask n) (keptWeight n):ℂ)
def shrunkSplitHigh (n : ℕ) : ℂ := roughHigh n+shrunkFrozen n

theorem normalized_loss_bound (n a : ℕ) (ha : 0 < a) :
    |normalizedLoss n a| ≤ B33MovingBoundaryMass.tau a := by
  have h := loss_bound n a ha
  unfold normalizedLoss
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mpr (by linarith only [h])

private theorem point_geometry (n q e p u : ℕ) (hn : 1 ≤ n) (he : 0 < e)
    (hp : p ∈ largePrimes n) (hm : paddedMask n q e p u) :
    common n e*u ∈ Ioc (B2 n) (B3 n) ∧ common n e*u ≤ B33RankinOriginalN.cofactorMax n := by
  have hg : 0 < common n e := Nat.gcd_pos_of_pos_right n he
  have hband := mem_Ioc.mp hm.1.1.1
  have hlo := (Nat.div_lt_iff_lt_mul hg).mp hband.1
  have hhi := (Nat.le_div_iff_mul_le hg).mp hband.2
  refine ⟨mem_Ioc.mpr ⟨by simpa only [mul_comm] using hlo,by simpa only [mul_comm] using hhi⟩,?_⟩
  exact high_cofactor_upper n q e p u hn hp hm.1

private theorem zero_weight (n : ℕ) (mask : Mask) :
    B33TauDominatedSource.centered n (smallPrimes n) (largePrimes n) mask (fun _ => 0)=0 := by
  simp only [B33TauDominatedSource.centered,B33TauDominatedGeometry.geometry,
    B33TauDominatedPrincipal.principal,sum_const_zero,mul_zero,zero_div,sub_self]

private theorem loss_restrict (n : ℕ) (hn : 1 ≤ n) (hmesh : 0 < mesh n) (hF : 2 ≤ fineMesh n) :
    B33TauDominatedSource.centered n (smallPrimes n) (largePrimes n) (paddedMask n) (normalizedLoss n)=
      B33TauDominatedSource.centered n (smallPrimes n) (largePrimes n)
        (badMask n (thinDivisors n) (paddedMask n)) (normalizedLoss n) := by
  have hs := B33TauMaskPartition.centered_partition n (smallPrimes n) (largePrimes n)
    (paddedMask n) (badMask n (thinDivisors n) (paddedMask n))
    (B33HighCleanReduction.dropMask n (thinDivisors n) (paddedMask n)) (normalizedLoss n)
    (fun q e p u => by dsimp only [badMask,B33HighCleanReduction.dropMask]; tauto)
    (fun _ _ _ _ hb hg => hg.2 hb.2)
  have hzero : B33TauDominatedSource.centered n (smallPrimes n) (largePrimes n)
      (B33HighCleanReduction.dropMask n (thinDivisors n) (paddedMask n)) (normalizedLoss n)=0 := by
    apply Eq.trans (B33TauDominatedSource.centered_congr n (smallPrimes n) (largePrimes n)
      (B33HighCleanReduction.dropMask n (thinDivisors n) (paddedMask n)) (normalizedLoss n) (fun _ => 0) ?_)
      (zero_weight n _)
    intro q hq e he p hp u hu hm
    have hgeo := point_geometry n q e p u hn (mem_Ioc.mp he).1 hp hm.1
    unfold normalizedLoss
    rw [loss_zero_outside n (common n e*u) hgeo.1 hgeo.2 hmesh hF hm.2,zero_div]
  rwa [hzero,add_zero] at hs

theorem padded_minus_shrunk :
    ∀ᶠ n : ℕ in atTop,‖paddedFrozen n-shrunkFrozen n‖ ≤ 4*(n:ℝ)/L n := by
  filter_upwards [B33ThinBoundaryN.thin_log_saving,B33AbsoluteTailScales.eventual_scales 100]
    with n htail hs
  have hmesh : 0 < mesh n := by
    have hL : 0 < L n := by linarith [hs.hL]
    have hc : 2*(L n)^70 ≤ (mesh n:ℝ) := Nat.le_ceil _
    exact_mod_cast (lt_of_lt_of_le (by positivity : (0:ℝ) < 2*(L n)^70) hc)
  have hF : 2 ≤ fineMesh n := hs.hH
  have hwindow := grid_submask_window n (mesh n) (smallPrimes n) (largePrimes n)
    (paddedMask n) (fun p hp => (large_specs hp).1.pos) (fun _ _ _ _ hm => hm.1.1)
  have hb := htail (largePrimes n) (paddedMask n) (normalizedLoss n) (normalized_loss_bound n)
    (fun p hp => (large_specs hp).1.pos) hwindow
  have hpart : frozenWeight n=fun a => keptWeight n a+lossWeight n a :=
    funext (frozen_partition n)
  have hscale : (fun a => 2*normalizedLoss n a)=lossWeight n := by
    funext a
    unfold normalizedLoss
    ring
  have heq : paddedFrozen n-shrunkFrozen n=
      (4:ℂ)*(B33TauDominatedSource.centered n (smallPrimes n) (largePrimes n)
        (badMask n (thinDivisors n) (paddedMask n)) (normalizedLoss n):ℂ) := by
    unfold paddedFrozen weightedSource shrunkFrozen
    rw [hpart,B33TauDominatedSource.centered_add,Complex.ofReal_add]
    have hh := B33TauDominatedSource.centered_mul n (smallPrimes n) (largePrimes n)
      (paddedMask n) (normalizedLoss n) 2
    rw [hscale,loss_restrict n hs.hn hmesh hF] at hh
    rw [hh,Complex.ofReal_mul]
    push_cast
    ring
  rw [heq,norm_mul,show ‖(4:ℂ)‖=4 by norm_num,Complex.norm_real,Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 4)).trans_eq (by ring)

theorem frozen_iff_shrunk_split (hRH : RiemannHypothesis) (hGRH : TwistedGRH.GRHH) :
    FrozenTarget ↔ lowerSmall shrunkSplitHigh := by
  apply (B33FrozenPadding.frozen_iff_padded_split hRH hGRH).trans
  apply lowerSmall_transfer
  intro ε hε
  have hlog : ∀ᶠ n : ℕ in atTop,4/ε ≤ Real.log (n:ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (4/ε)
  filter_upwards [padded_minus_shrunk,hlog,eventually_ge_atTop (1:ℕ)] with n he hl hn
  have hn₀ : (0:ℝ) < n := by exact_mod_cast hn
  have hL : 0 < L n := by unfold L; linarith [Real.log_natCast_nonneg n]
  have hLn : 4/ε ≤ L n := by unfold L; linarith only [hl]
  have hh := (div_le_iff₀ hε).mp hLn
  have hEq : paddedSplitHigh n-shrunkSplitHigh n=paddedFrozen n-shrunkFrozen n := by
    unfold paddedSplitHigh shrunkSplitHigh
    ring
  rw [hEq]
  apply he.trans
  apply (div_le_iff₀ hL).mpr
  nlinarith only [mul_le_mul_of_nonneg_right hh hn₀.le]

end
end B33ShrunkFrozenReduction

end

section

namespace B33FrozenNormAssembly
open Filter B33TargetBridge B33ShrunkFrozenReduction B33RamareSource
noncomputable section

theorem frozen_of_norm_bounds (hRH : RiemannHypothesis) (hGRH : TwistedGRH.GRHH)
    (hR : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      ‖roughHigh n‖ ≤ ε*(n : ℝ))
    (hMP : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      ‖shrunkFrozen n‖ ≤ ε*(n : ℝ)) : FrozenTarget := by
  apply (frozen_iff_shrunk_split hRH hGRH).mpr
  intro ε hε
  have hfull : ∀ᶠ n : ℕ in atTop,
      ‖shrunkSplitHigh n‖ ≤ ε*(n : ℝ) := by
    filter_upwards [hR (ε/2) (by positivity),hMP (ε/2) (by positivity)] with n hr hm
    exact (norm_add_le (roughHigh n) (shrunkFrozen n)).trans (by linarith only [hr,hm])
  obtain ⟨N,hN⟩ := eventually_atTop.mp hfull
  refine ⟨N,?_⟩
  intro n hn _
  have hh := hN n hn
  have hre := Complex.abs_re_le_norm (shrunkSplitHigh n)
  exact (abs_le.mp (hre.trans hh)).1

end
end B33FrozenNormAssembly

end

section

namespace B33HighPrimeDispersion

open Finset
open scoped Classical
noncomputable section

def hit (a : ℤ) (c m n : ℕ) : ℂ := if (c:ℤ) ∣ (m:ℤ)*n-a then 1 else 0

def mean (c m n : ℕ) : ℂ :=
  if (m*n).Coprime c then (c.totient:ℂ)⁻¹ else 0

def hitRow (C I : Finset ℕ) (lam beta : ℕ → ℂ) (a : ℤ) (m : ℕ) : ℂ :=
  ∑ c ∈ C,lam c*∑ n ∈ I,beta n*hit a c m n

def meanRow (C I : Finset ℕ) (lam beta : ℕ → ℂ) (m : ℕ) : ℂ :=
  ∑ c ∈ C,lam c*∑ n ∈ I,beta n*mean c m n

def sourceRow (C I : Finset ℕ) (lam beta : ℕ → ℂ) (a : ℤ) (m : ℕ) : ℂ :=
  ∑ c ∈ C,lam c*∑ n ∈ I,beta n*(hit a c m n-mean c m n)

theorem sourceRow_eq (C I : Finset ℕ) (lam beta : ℕ → ℂ) (a : ℤ) (m : ℕ) :
    sourceRow C I lam beta a m=hitRow C I lam beta a m-meanRow C I lam beta m := by
  simp only [sourceRow,hitRow,meanRow,mul_sub,sum_sub_distrib]

def W (B C I : Finset ℕ) (lam beta : ℕ → ℂ) (a : ℤ) (psi : ℕ → ℝ) : ℝ :=
  ∑ m ∈ B,psi m*‖hitRow C I lam beta a m‖^2

def U (B C I : Finset ℕ) (lam beta : ℕ → ℂ) (psi : ℕ → ℝ) : ℝ :=
  ∑ m ∈ B,psi m*‖meanRow C I lam beta m‖^2

def V (B C I : Finset ℕ) (lam beta : ℕ → ℂ) (a : ℤ) (psi : ℕ → ℝ) : ℝ :=
  ∑ m ∈ B,psi m*(hitRow C I lam beta a m*star (meanRow C I lam beta m)).re

theorem norm_sub_sq (z w : ℂ) :
    ‖z-w‖^2=‖z‖^2-2*(z*star w).re+‖w‖^2 := by
  change ‖z-w‖^2=‖z‖^2-2*(z*(starRingEnd ℂ) w).re+‖w‖^2
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    Complex.mul_re,Complex.conj_re,Complex.conj_im]
  ring

theorem variance_eq (B C I : Finset ℕ) (lam beta : ℕ → ℂ) (a : ℤ) (psi : ℕ → ℝ) :
    ∑ m ∈ B,psi m*‖sourceRow C I lam beta a m‖^2=
      W B C I lam beta a psi-2*V B C I lam beta a psi+U B C I lam beta psi := by
  simp only [sourceRow_eq,norm_sub_sq,mul_add,mul_sub,sum_add_distrib,sum_sub_distrib,W,U,V,mul_sum]
  congr 2
  apply sum_congr rfl
  intro m hm
  ring

theorem first_cauchy (A B C I : Finset ℕ) (alpha lam beta : ℕ → ℂ)
    (a : ℤ) (psi : ℕ → ℝ) (hAB : A ⊆ B)
    (hpsi : ∀ m ∈ B,0 ≤ psi m) (hpsiA : ∀ m ∈ A,1 ≤ psi m) :
    ‖∑ m ∈ A,alpha m*sourceRow C I lam beta a m‖^2 ≤
      (∑ m ∈ A,‖alpha m‖^2)*
        (W B C I lam beta a psi-2*V B C I lam beta a psi+U B C I lam beta psi) := by
  rw [←variance_eq]
  exact B33FiniteCauchy.smooth_cauchy A B alpha (sourceRow C I lam beta a) psi hAB hpsi hpsiA

end
end B33HighPrimeDispersion

end

section

namespace B33RoughRow

open Finset ArithmeticFunction
open scoped Classical
noncomputable section

theorem unique_large_prime {n m p r : ℕ} (hm : 0 < m) (hmn : m ≤ n)
    (hp : p.Prime) (hr : r.Prime) (hp' : n < p^2) (hr' : n < r^2)
    (hdp : p ∣ m) (hdr : r ∣ m) : p = r := by
  by_contra hne
  have hcop : p.Coprime r := (Nat.coprime_primes hp hr).mpr hne
  have hpr := Nat.le_of_dvd hm (hcop.mul_dvd_of_dvd_of_dvd hdp hdr)
  rcases le_total p r with h | h
  · have hle := Nat.mul_le_mul_left p h
    rw [pow_two] at hp'
    omega
  · have hle := Nat.mul_le_mul_right r h
    rw [pow_two] at hr'
    omega

theorem trunc_eq_indicator {U s t : ℕ} (hs : 0 < s) (ht : 0 < t) (hsU : s ≤ U)
    (hrough : ∀ d, d ∣ t → d ≤ U → d = 1) :
    B33TrueShift.trunc U ((s * t : ℕ) : ℤ) = if s = 1 then 1 else 0 := by
  rw [B33ShortFactorSplit.trunc_mul hs ht]
  have hinner (c : ℕ) (hc : c ∈ s.divisors) :
      (∑ d ∈ t.divisors, if d.Coprime s ∧ c*d ≤ U then (moebius d:ℝ) else 0) = 1 := by
    have hcpos := Nat.pos_of_mem_divisors hc
    have hcU := (Nat.le_of_dvd hs (Nat.dvd_of_mem_divisors hc)).trans hsU
    calc
      _ = (if (1 : ℕ).Coprime s ∧ c*1 ≤ U then (moebius 1:ℝ) else 0) := by
        apply sum_eq_single 1
        · intro d hd hne
          have hnot : ¬ (d.Coprime s ∧ c*d ≤ U) := by
            intro h
            have hle := Nat.mul_le_mul_right d (Nat.one_le_iff_ne_zero.mpr hcpos.ne')
            exact hne (hrough d (Nat.dvd_of_mem_divisors hd) (by simpa using hle.trans h.2))
          simp [hnot]
        · intro hnot
          exact (hnot (Nat.mem_divisors.mpr ⟨one_dvd _,ht.ne'⟩)).elim
      _ = 1 := by simp [hcU]
  trans ∑ c ∈ s.divisors, (moebius c:ℝ)
  · apply sum_congr rfl
    intro c hc
    rw [hinner c hc,mul_one]
  have hsum := congrArg (fun f : ArithmeticFunction ℝ => f s)
    (coe_moebius_mul_coe_zeta (R := ℝ))
  rw [coe_mul_zeta_apply] at hsum
  exact hsum.trans ArithmeticFunction.one_apply

end
end B33RoughRow

end

section

namespace B33RamareRoughSupport

open Finset B33HighRankinSupport B33SmoothRankin B33RamareTrunc B33GlobalRamare
open B33FrozenData B33CenteredMixed B33MixedConductorForm B33HighCleanReduction B33RamareSource
open scoped Classical
noncomputable section

def roughPart (D a : ℕ) : ℕ :=
  (a.primeFactorsList.filter (fun p => p ∉ generatorPrimes D)).prod

theorem parts_mul (D a : ℕ) (ha : 0 < a) : smoothPart D a*roughPart D a=a := by
  have h := List.prod_map_filter_mul_prod_map_filter_not (fun p : ℕ => p ∈ generatorPrimes D)
    (fun p => p) a.primeFactorsList
  simpa only [List.map_id',smoothPart,roughPart,Nat.prod_primeFactorsList ha.ne'] using h

private theorem prime_mem_of_dvd (r : ℕ) (hr : r.Prime) (l : List ℕ)
    (hl : ∀ p ∈ l,p.Prime) (hdiv : r ∣ l.prod) : r ∈ l := by
  induction l with
  | nil => exact (hr.not_dvd_one (by simpa only [List.prod_nil] using hdiv)).elim
  | cons p l ih =>
    rw [List.prod_cons] at hdiv
    rcases hr.dvd_mul.mp hdiv with hp | htail
    · exact List.mem_cons.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq hr (hl p List.mem_cons_self)).mp hp))
    · exact List.mem_cons.mpr (Or.inr (ih (fun p hp => hl p (List.mem_cons_of_mem _ hp)) htail))

theorem rough_part_prime_large (D U a r : ℕ) (hr : r.Prime)
    (hS : dividing (primes D U) a=∅) (hdiv : r ∣ roughPart D a) : U < r := by
  have hm := prime_mem_of_dvd r hr (a.primeFactorsList.filter (fun p => p ∉ generatorPrimes D))
    (fun p hp => Nat.prime_of_mem_primeFactorsList (List.mem_filter.mp hp).1) hdiv
  obtain ⟨hm,hnot'⟩ := List.mem_filter.mp hm
  have hnot : r ∉ generatorPrimes D := of_decide_eq_true hnot'
  by_contra hnotU
  have hrU : r ≤ U := Nat.le_of_not_gt hnotU
  have hDr : D < r := by
    by_contra hnotD
    apply hnot
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hr.two_le,Nat.le_of_not_gt hnotD⟩,hr⟩
  have hmem : r ∈ dividing (primes D U) a := mem_filter.mpr
    ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨hDr,hrU⟩,hr⟩,Nat.dvd_of_mem_primeFactorsList hm⟩
  rw [hS] at hmem
  simpa using hmem

theorem rough_part_small_divisor (D U a : ℕ) (ha : 0 < a)
    (hS : dividing (primes D U) a=∅) :
    ∀ d,d ∣ roughPart D a → d ≤ U → d=1 := by
  have ht : 0 < roughPart D a :=
    Nat.pos_of_mul_pos_left (show 0 < smoothPart D a*roughPart D a by rwa [parts_mul D a ha])
  intro d hdiv hdU
  by_contra hd1
  have hd : 0 < d := by
    by_contra hd0
    have heq : d=0 := by omega
    subst d
    exact ht.ne' (Nat.zero_dvd.mp hdiv)
  obtain ⟨r,hr,hrd⟩ := Nat.exists_prime_and_dvd hd1
  exact (not_le_of_gt (rough_part_prime_large D U a r hr hS (hrd.trans hdiv)))
    ((Nat.le_of_dvd hd hrd).trans hdU)

theorem trunc_no_intermediate (D U a : ℕ) (ha : 0 < a)
    (hS : dividing (primes D U) a=∅) (hsU : smoothPart D a ≤ U) :
    B33TrueShift.trunc U (a:ℤ)=if smoothPart D a=1 then 1 else 0 := by
  have hprod := parts_mul D a ha
  have hpos : 0 < smoothPart D a*roughPart D a := by rwa [hprod]
  have h := B33RoughRow.trunc_eq_indicator (Nat.pos_of_mul_pos_right hpos)
    (Nat.pos_of_mul_pos_left hpos) hsU (rough_part_small_divisor D U a ha hS)
  rwa [hprod] at h

theorem rough_nonzero_prime_support (D U a : ℕ) (ha : 0 < a)
    (hsU : smoothPart D a ≤ U) (hW : B33RamareTrunc.rough D U a ≠ 0) :
    ∀ r,r.Prime → r ≤ U → ¬ r ∣ a := by
  have hS : dividing (primes D U) a=∅ := by
    by_contra hnot
    exact hW (by simp only [B33RamareTrunc.rough,hnot,ite_false])
  have hs : smoothPart D a=1 := by
    by_contra hs
    apply hW
    simp only [B33RamareTrunc.rough,hS,ite_true,trunc_no_intermediate D U a ha hS hsU,hs,ite_false]
  have ht : roughPart D a=a := by simpa only [hs,one_mul] using parts_mul D a ha
  intro r hr hrU hrdiv
  have heq := rough_part_small_divisor D U a ha hS r (by rwa [ht]) hrU
  exact hr.ne_one heq

theorem actual_shifted_rough_support (n q e p u : ℕ) (hn : 1 ≤ n) (he : 0 < e)
    (hp : p ∈ largePrimes n) (hm : cleanMask n q e p u)
    (hW : roughWeight n (common n e*u) ≠ 0) :
    ∀ r,r.Prime → r ≤ U n → ¬ r ∣ p*(common n e*u) := by
  have hsharp := B33FrozenGridMasks.grid_sharp hm.1.1.1.1.1
  have ha : 0 < common n e*u := Nat.mul_pos (Nat.gcd_pos_of_pos_right n he)
    ((Nat.zero_le _).trans_lt (mem_Ioc.mp hsharp.1).1)
  have hrough := rough_nonzero_prime_support (B33SmoothRankinBudget.smoothCut n) (U n)
    (common n e*u) ha (clean_smooth_part n q e p u hn he hp hm) hW
  intro r hr hrU hdiv
  rcases hr.dvd_mul.mp hdiv with hdp | hda
  · have heq := (Nat.prime_dvd_prime_iff_eq hr (B33FrozenGridReduction.large_specs hp).1).mp hdp
    exact (not_le_of_gt (B33FrozenGridReduction.large_specs hp).2.1) (heq ▸ hrU)
  · exact hrough r hr hrU hda

end
end B33RamareRoughSupport

end

section

namespace B33RoughCommonOne

open Finset B33RamareSource B33HighCleanReduction B33MixedConductorForm B33FrozenData
open B33CenteredMixed B33FrozenGridReduction
open scoped Classical
noncomputable section

def primeRough (U a : ℕ) : Prop := ∀ r,r.Prime → r ≤ U → ¬ r ∣ a

theorem small_divisor_one (U a d : ℕ) (hrough : primeRough U a)
    (hd : 0 < d) (hdiv : d ∣ a) (hdU : d ≤ U) : d=1 := by
  by_contra hd1
  obtain ⟨r,hr,hrd⟩ := Nat.exists_prime_and_dvd hd1
  exact hrough r hr ((Nat.le_of_dvd hd hrd).trans hdU) (hrd.trans hdiv)

theorem actual_common_one (n q e p u : ℕ) (hn : 1 ≤ n) (he : e ∈ Ioc 0 (U n))
    (hp : p ∈ largePrimes n) (hm : cleanMask n q e p u)
    (hW : roughWeight n (common n e*u) ≠ 0) : common n e=1 := by
  have hrough := B33RamareRoughSupport.actual_shifted_rough_support n q e p u hn
    (mem_Ioc.mp he).1 hp hm hW
  have hg : 0 < common n e := Nat.gcd_pos_of_pos_right n (mem_Ioc.mp he).1
  have hgU : common n e ≤ U n :=
    (Nat.gcd_le_right n (mem_Ioc.mp he).1).trans (mem_Ioc.mp he).2
  exact small_divisor_one (U n) (p*(common n e*u)) (common n e) hrough hg
    ((dvd_mul_right (common n e) u).trans (dvd_mul_left (common n e*u) p)) hgU

theorem small_coprime (U a e : ℕ) (hrough : primeRough U a) (he : 0 < e) (heU : e ≤ U) :
    e.Coprime a := by
  apply Nat.coprime_iff_gcd_eq_one.mpr
  exact small_divisor_one U a (e.gcd a) hrough (Nat.gcd_pos_of_pos_left a he)
    (Nat.gcd_dvd_right e a) ((Nat.gcd_le_left a he).trans heU)

theorem other_row_coprime (N q b m U e : ℕ) (hN : q*b+m=N)
    (hrough : primeRough U m) (he : 0 < e) (heU : e ≤ U) (heb : e ∣ b) : e.Coprime N := by
  have hm : N-q*b=m := by omega
  have hdiv : e.gcd N ∣ m := by
    have hd := Nat.dvd_sub (Nat.gcd_dvd_right e N)
      (((Nat.gcd_dvd_left e N).trans heb).trans (dvd_mul_left b q))
    rwa [hm] at hd
  apply Nat.coprime_iff_gcd_eq_one.mpr
  exact small_divisor_one U m (e.gcd N) hrough (Nat.gcd_pos_of_pos_left N he)
    hdiv ((Nat.gcd_le_left N he).trans heU)

theorem complete_other_trunc (N q b m U : ℕ) (hN : q*b+m=N) (hrough : primeRough U m) :
    (∑ e ∈ Ioc 0 U,if e ∣ b ∧ e.Coprime N then (ArithmeticFunction.moebius e:ℝ) else 0)=
      B33TrueShift.trunc U (b:ℤ) := by
  unfold B33TrueShift.trunc
  apply sum_congr rfl
  intro e he
  simp only [Int.natCast_dvd_natCast]
  by_cases hd : e ∣ b
  · rw [if_pos ⟨hd,other_row_coprime N q b m U e hN hrough (mem_Ioc.mp he).1
      (mem_Ioc.mp he).2 hd⟩,if_pos hd]
  · simp only [hd,false_and,ite_false]

end
end B33RoughCommonOne

end
