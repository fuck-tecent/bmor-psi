import Conjectures.Goldbach.B22BalancedShortFactorResidual.MarkedParameters

section

open Finset Filter
open scoped Classical Topology

namespace B22BalancedMarkedBadPositionBudget

noncomputable section

open B22BalancedMarkedExceptions B22BalancedMarkedParameters B22BalancedMarkedScaleBudgets
open B22BalancedMarkedPositionCuts B22BalancedMarkedBoundaryMass B22BalancedMarkedSquareError
open B22BalancedMarkedFullRatioStrip B22BalancedMarkedRanges B22BalancedExpandedPositionMass
open Conjectures.Goldbach.B22BalancedShortFactorResidual_aux

private theorem card_union_real_le (S T : Finset ℕ) :
    (((S∪T).card:ℕ):ℝ)≤(S.card:ℝ)+(T.card:ℝ) := by exact_mod_cast (card_union_le S T)

theorem endpointPositions_card (n : ℕ) {δ : ℝ} (hδ : 0≤ δ) :
    ((endpointPositions n δ).card:ℝ)≤2*δ*(n:ℝ) := by
  let A := (Ioo 0 n).filter (fun x : ℕ => (x:ℝ)< δ*(n:ℝ))
  let B := (Ioo 0 n).filter (fun x : ℕ => ((n-x:ℕ):ℝ)< δ*(n:ℝ))
  have he : endpointPositions n δ=A∪B := by
    ext a
    simp only [endpointPositions,A,B,mem_filter,mem_union,and_or_left]
  have hA : (A.card:ℝ)≤δ*(n:ℝ) := by
    have hSub : A⊆ Ioc 0 ⌊δ*(n:ℝ)⌋₊ := by
      intro x hx
      exact mem_Ioc.mpr ⟨(mem_Ioo.mp (mem_filter.mp hx).1).1,Nat.le_floor (mem_filter.mp hx).2.le⟩
    have h := card_le_card hSub
    rw [Nat.card_Ioc,Nat.sub_zero] at h
    exact (show (A.card:ℝ)≤ (⌊δ*(n:ℝ)⌋₊:ℝ) by exact_mod_cast h).trans (Nat.floor_le (by positivity))
  have hB : (B.card:ℝ)≤ A.card := by
    apply Nat.cast_le.mpr
    apply card_le_card_of_injOn (n-·)
    · intro x hx
      obtain ⟨⟨hx₀,hxn⟩,hB⟩ := (mem_filter.mp hx).imp_left mem_Ioo.mp
      change n-x∈A
      have hy : n-x∈Ioo 0 n := mem_Ioo.mpr ⟨Nat.sub_pos_of_lt hxn,by omega⟩
      exact mem_filter.mpr ⟨hy,hB⟩
    · intro x hx y hy he
      change n-x=n-y at he
      have hx' := (mem_Ioo.mp (mem_filter.mp (show x∈B from hx)).1).2
      have hy' := (mem_Ioo.mp (mem_filter.mp (show y∈B from hy)).1).2
      omega
  rw [he]
  exact (card_union_real_le _ _).trans (by linarith only [hA,hB])

theorem square_positions_log_card {ε D : ℝ} (hε : 0< ε) (hε' : ε<1) :
    ∀ᶠ n : ℕ in atTop, ((squarePositions n ⌊Real.exp ((Real.log (n:ℝ))^(ε/8))⌋₊).card:ℝ)≤
      2*(n:ℝ)*bulkWidth D n := by
  have hε₀ : 0< ε/8 := by positivity
  have hLog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hLog.eventually (eventually_ge_atTop (1:ℝ)),
    stretched_exp_inverse_beats_logs hε₀ 0 D,eventually_ge_atTop (2:ℕ)] with n hL hb hn
  let L := Real.log (n:ℝ)
  let X := Real.exp (L^(ε/8))
  let Z := ⌊X⌋₊
  have hX : 2≤ X := by
    have hp : 1≤ L^(ε/8) := Real.one_le_rpow hL hε₀.le
    change 2≤Real.exp (L^(ε/8))
    linarith only [hp,Real.add_one_le_exp (L^(ε/8))]
  have hN : (0:ℝ)< n := by exact_mod_cast (show 0< n by omega)
  have hZn : Z≤ n := by
    apply Nat.floor_le_of_le
    rw [← Real.exp_log hN]
    exact Real.exp_le_exp.mpr
      ((Real.rpow_le_rpow_of_exponent_le hL (show ε/8≤1 by linarith)).trans_eq (Real.rpow_one L))
  have hZ : X/2≤(Z:ℝ) := floor_at_least_half hX
  have hZ₀ : 0< Z := by exact_mod_cast (show (0:ℝ)< Z from (by positivity : 0<X/2).trans_le hZ)
  have hInv : 1/(Z:ℝ)≤2*Real.exp (-(L^(ε/8))) := by
    refine (one_div_le_one_div_of_le (by positivity : 0<X/2) hZ).trans_eq ?_
    rw [one_div_div,Real.exp_neg,div_eq_mul_inv]
  have hb' : Real.exp (-(L^(ε/8)))≤bulkWidth D n := by
    change Real.exp (-((Real.log (n:ℝ))^(ε/8)))≤(Real.log (n:ℝ))^(-D)
    simpa only [Real.rpow_zero,one_mul] using hb
  calc
    _ ≤ (n:ℝ)/(Z:ℝ) := squarePositions_card hZ₀ hZn
    _ ≤ (n:ℝ)*(2*Real.exp (-(L^(ε/8)))) := by rw [← mul_one_div]; exact mul_le_mul_of_nonneg_left hInv (by positivity)
    _ = (2*(n:ℝ))*Real.exp (-(L^(ε/8))) := by ring
    _ ≤ 2*(n:ℝ)*bulkWidth D n := mul_le_mul_of_nonneg_left hb' (by positivity)

theorem endpoint_center_lower_eventually :
    ∀ᶠ n : ℕ in atTop, 2≤(n:ℝ)^(1/16:ℝ) := by
  have h := log_power_eventually_below_rpow (show (0:ℝ)<1/16 by norm_num) 0 2
  simpa only [Real.rpow_zero,mul_one] using h

set_option maxHeartbeats 2800000 in
theorem allMarkedDivisorStrips_eventual {D : ℝ} (_hD : 1≤ D) :
    ∀ᶠ n : ℕ in atTop, ∀ i : ℕ × ℕ,
      (markedShortWindow n i.1).Nonempty → (markedShortWindow n i.2).Nonempty →
      MarkedScaleBounds 1 D n →
      ((allMarkedDivisorStrips n i (2*guardWidth D n)).card:ℝ) ≤ 17000*(n:ℝ)*bulkWidth D n := by
  have hh := log_power_eventually_below_rpow (show (0:ℝ)<1/16 by norm_num) D 1
  filter_upwards [endpoint_center_lower_eventually,hh,eventually_ge_atTop (1:ℕ)] with n hn₁ hh hn
  intro i hi₁ hi₂ hScale
  let x : ℝ := n
  let L := Real.log x
  let δ := bulkWidth D n
  let E := guardWidth D n
  have hx : 0< x := by dsimp only [x]; exact_mod_cast (show 0< n by omega)
  have hL : 0< L := by linarith only [hScale.log_large]
  have hδ : 0< δ := hScale.δ_pos
  have hE₀ : 0≤ E := hScale.E_nonneg
  have hE : E≤106*δ :=
    (le_mul_of_one_le_right hE₀ (one_le_logScale _)).trans hScale.E_mul_log
  have hcut : x^(1/16:ℝ)/2≤ (cutoff n:ℝ) := floor_at_least_half hn₁
  obtain ⟨h₁,h₂⟩ := comparison_center_within hn hn₁ hi₁
  obtain ⟨h₃,h₄⟩ := comparison_center_within hn hn₁ hi₂
  have hCenter (d : ℕ) (hd : d∈markedComparisonCenters n i) :
      x^(1/16:ℝ)/2≤ (d:ℝ) := by
    simp only [markedComparisonCenters,mem_insert,mem_singleton] at hd
    rcases hd with h | h | h | h | h
    · rw [h]; exact h₁
    · rw [h]; exact h₂
    · rw [h]; exact h₃
    · rw [h]; exact h₄
    · rw [h]; exact hcut
  have hPow : L^D≤ x^(1/16:ℝ) := by simpa only [one_mul] using hh
  have hInv (d : ℕ) (hd : d∈markedComparisonCenters n i) : 2/(d:ℝ)≤4*δ := by
    have ha : 0< x^(1/16:ℝ)/2 := by positivity
    have h := one_div_le_one_div_of_le ha (hCenter d hd)
    have he : 1/x^(1/16:ℝ)≤δ := by
      change 1/x^(1/16:ℝ)≤L^(-D)
      rw [Real.rpow_neg hL.le,← one_div]
      exact one_div_le_one_div_of_le (by positivity) hPow
    calc
      _ = 2*(1/(d:ℝ)) := by ring
      _ ≤ 2*(1/(x^(1/16:ℝ)/2)) := mul_le_mul_of_nonneg_left h (by norm_num)
      _ = 4*(1/x^(1/16:ℝ)) := by rw [one_div_div]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left he (by norm_num)
  have hEach (d : ℕ) (hd : d∈markedComparisonCenters n i) :
      ((logDivisorPositions n d (2*E)).card:ℝ)≤3400*x*δ := by
    have hd₀ : 0< d := by
      exact_mod_cast (show (0:ℝ)< d from (by positivity : 0<x^(1/16:ℝ)/2).trans_le (hCenter d hd))
    calc
      _ ≤ 2*x*(8*(2*E)+2/(d:ℝ)) := logDivisorPositions_card n d hd₀ (by positivity) hScale.E_small
      _ ≤ _ := by
        have hb : 8*(2*E)+2/(d:ℝ)≤1700*δ := by linarith only [hE,hInv d hd]
        exact (mul_le_mul_of_nonneg_left hb (by positivity : 0≤2*x)).trans_eq (by ring)
  have hCard : ((markedComparisonCenters n i).card:ℝ)≤5 := by
    have h : (markedComparisonCenters n i).card≤5 := by
      unfold markedComparisonCenters
      calc
        _ ≤ ( {markShortHi n i.1,markShortLo n i.2,markShortHi n i.2,cutoff n} : Finset ℕ).card+1 := card_insert_le _ _
        _ ≤ (({markShortLo n i.2,markShortHi n i.2,cutoff n} : Finset ℕ).card+1)+1 :=
          Nat.add_le_add_right (card_insert_le _ _) _
        _ ≤ ((({markShortHi n i.2,cutoff n} : Finset ℕ).card+1)+1)+1 :=
          Nat.add_le_add_right (Nat.add_le_add_right (card_insert_le _ _) _) _
        _ ≤ 5 := by have ht := card_insert_le (markShortHi n i.2) ({cutoff n} : Finset ℕ); simp only [card_singleton] at ht; omega
    exact_mod_cast h
  unfold allMarkedDivisorStrips
  calc
    _ ≤ ∑ d ∈ markedComparisonCenters n i, ((logDivisorPositions n d (2*E)).card:ℝ) := by
      rw [← Nat.cast_sum]
      exact_mod_cast card_biUnion_le
    _ ≤ ∑ _d ∈ markedComparisonCenters n i, 3400*x*δ := sum_le_sum hEach
    _ = ((markedComparisonCenters n i).card:ℝ)*(3400*x*δ) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ _ := (mul_le_mul_of_nonneg_right hCard (by positivity)).trans_eq (by ring)

set_option maxHeartbeats 3000000 in
theorem marked_bad_positions_any_saving {ε D : ℝ} (hε : 0< ε) (hε' : ε<1) (hD : 1≤ D) :
    ∃ B > (0:ℝ), ∃ C > (0:ℝ), ∀ᶠ n : ℕ in atTop, ∀ i : ℕ × ℕ,
      (markedShortWindow n i.1).Nonempty → (markedShortWindow n i.2).Nonempty →
      ((markedBadPositions ε n i (bulkWidth D n) (guardWidth D n) B).card:ℝ)≤
        C*(n:ℝ)*bulkWidth D n := by
  obtain ⟨B,hB,Cc,hCc,hCoef⟩ := largeCoefficientPositions_any_saving D
  obtain ⟨Cs,hCs,hSmooth⟩ := large_smooth_position_count
  obtain ⟨Cr,hCr,hRatio⟩ := fullRatioStrip_card
  have h₂ : 0< Real.log 2 := Real.log_pos (by norm_num)
  let C := 2+Cs+2/Real.log 2+Cc+2+17000+2*(10176+Cr)
  refine ⟨B,hB,C,by dsimp only [C]; positivity,?_⟩
  have hS := stretched_exp_inverse_beats_logs (show (0:ℝ)<3/20 by norm_num) (3*Real.exp 1) D
  have hP := stretched_exp_inverse_beats_logs (show (0:ℝ)<3/4 by norm_num) 1 D
  have hA := log_power_eventually_below_rpow (show (0:ℝ)<1/5 by norm_num) D 1
  have hW := ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<3/4)).comp
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))).eventually (eventually_ge_atTop (2:ℝ))
  filter_upwards [marked_scale_bounds_eventually hε hD,marked_scale_bounds_eventually one_pos hD,
    square_positions_log_card (D := D) hε hε',allMarkedDivisorStrips_eventual hD,
    hS,hP,hA,hW,eventually_ge_atTop (2:ℕ)] with n hScale hScale1 hSq hStrip hS hP hA hW hn
  intro i hi₁ hi₂
  let x : ℝ := n
  let L := Real.log x
  let δ := bulkWidth D n
  let E := guardWidth D n
  let κ := (logScale n)^(3/50:ℝ)
  have hx : 0< x := by dsimp only [x]; exact_mod_cast (show 0< n by omega)
  have hL : 0< L := by linarith only [hScale.log_large]
  have hδ : 0< δ := hScale.δ_pos
  have hE : 0≤ E := hScale.E_nonneg
  let S₀ := endpointPositions n δ
  let S₁ := divisorPositions n (largeSmoothDivisors n (L^(3/4:ℝ)) (L^(9/10:ℝ)))
  let S₂ := commonLargePrimePositions n
  let S₃ := (largeCoefficientPositions n B).image (fun a => n-a)
  let S₄ := squarePositions n ⌊Real.exp (L^(ε/8))⌋₊
  let S₅ := allMarkedDivisorStrips n i (2*E)
  let S₆ := fullRatioStrip n i (2*E) κ
  let S₇ := fullRatioStrip n i (2*E) (-κ)
  have h₀ : (S₀.card:ℝ)≤ 2*x*δ := (endpointPositions_card n hδ.le).trans_eq (by ring)
  have h₁ : (S₁.card:ℝ)≤ Cs*x*δ := by
    have hPow : (L^(3/4:ℝ))^(4*Real.exp 1)=L^(3*Real.exp 1) := by
      rw [← Real.rpow_mul hL.le]
      congr 1
      ring
    have hDiv : L^(9/10:ℝ)/L^(3/4:ℝ)=L^(3/20:ℝ) := by
      rw [← Real.rpow_sub hL]
      norm_num
    have hW' : 2≤ L^(3/4:ℝ) := hW
    refine (hSmooth n (L^(3/4:ℝ)) (L^(9/10:ℝ)) hW').trans ?_
    rw [hPow,neg_div,hDiv,mul_assoc]
    exact mul_le_mul_of_nonneg_left hS (by positivity)
  have h₂' : (S₂.card:ℝ)≤(2/Real.log 2)*x*δ := by
    refine (target_large_prime_position_count (show 0< n by omega) (L^(3/4:ℝ))).trans ?_
    change 2*x*(L/Real.log 2)*Real.exp (-(L^(3/4:ℝ)))≤_
    rw [show 2*x*(L/Real.log 2)*Real.exp (-(L^(3/4:ℝ)))=
      (2/Real.log 2)*x*(L^(1:ℝ)*Real.exp (-(L^(3/4:ℝ)))) by rw [Real.rpow_one]; ring]
    exact mul_le_mul_of_nonneg_left hP (by positivity)
  have h₃ : (S₃.card:ℝ)≤Cc*x*δ := by
    have hImg : (S₃.card:ℝ)≤(largeCoefficientPositions n B).card := by exact_mod_cast card_image_le
    refine hImg.trans ((hCoef n hn).trans ?_)
    have hLog : L≤logScale n := by unfold logScale; change L≤1+L; linarith
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact Real.rpow_le_rpow_of_nonpos hL hLog (by linarith)
  have h₄ : (S₄.card:ℝ)≤2*x*δ := hSq
  have h₅ : (S₅.card:ℝ)≤17000*x*δ := hStrip i hi₁ hi₂ hScale1
  have hPower : x^(4/5:ℝ)≤x*δ := by
    change x^(4/5:ℝ)≤x*L^(-D)
    rw [Real.rpow_neg hL.le,← div_eq_mul_inv,le_div_iff₀ (Real.rpow_pos_of_pos hL _)]
    have hA' : L^D≤ x^(1/5:ℝ) := by simpa only [one_mul] using hA
    exact (mul_le_mul_of_nonneg_left hA' (by positivity)).trans_eq (by
      rw [← Real.rpow_add hx]
      norm_num)
  have hRatio' (κ : ℝ) : ((fullRatioStrip n i (2*E) κ).card:ℝ)≤(10176+Cr)*x*δ := by
    refine (hRatio n (by omega) i (2*E) κ (by positivity) hi₁ hi₂).trans ?_
    change 48*(2*E)*x*logScale n+Cr*x^(4/5:ℝ)≤_
    rw [show 48*(2*E)*x*logScale n=(96*x)*(E*logScale n) by ring]
    exact (add_le_add (mul_le_mul_of_nonneg_left hScale.E_mul_log (by positivity))
      (mul_le_mul_of_nonneg_left hPower hCr.le)).trans_eq (by ring)
  have h₆ : (S₆.card:ℝ)≤(10176+Cr)*x*δ := hRatio' κ
  have h₇ : (S₇.card:ℝ)≤(10176+Cr)*x*δ := hRatio' (-κ)
  change (((Ioo 0 n ∩ (S₀∪S₁∪S₂∪S₃∪S₄∪S₅∪S₆∪S₇)).card:ℕ):ℝ)≤C*x*δ
  have hInt : (((Ioo 0 n ∩ (S₀∪S₁∪S₂∪S₃∪S₄∪S₅∪S₆∪S₇)).card:ℕ):ℝ)≤
      (((S₀∪S₁∪S₂∪S₃∪S₄∪S₅∪S₆∪S₇).card:ℕ):ℝ) := by exact_mod_cast card_le_card inter_subset_right
  have hU₁ := (card_union_real_le S₀ S₁).trans (add_le_add h₀ h₁)
  have hU₂ := (card_union_real_le (S₀∪S₁) S₂).trans (add_le_add hU₁ h₂')
  have hU₃ := (card_union_real_le (S₀∪S₁∪S₂) S₃).trans (add_le_add hU₂ h₃)
  have hU₄ := (card_union_real_le (S₀∪S₁∪S₂∪S₃) S₄).trans (add_le_add hU₃ h₄)
  have hU₅ := (card_union_real_le (S₀∪S₁∪S₂∪S₃∪S₄) S₅).trans (add_le_add hU₄ h₅)
  have hU₆ := (card_union_real_le (S₀∪S₁∪S₂∪S₃∪S₄∪S₅) S₆).trans (add_le_add hU₅ h₆)
  have hU₇ := (card_union_real_le (S₀∪S₁∪S₂∪S₃∪S₄∪S₅∪S₆) S₇).trans (add_le_add hU₆ h₇)
  exact hInt.trans (hU₇.trans_eq (by dsimp only [C]; ring))

end
end B22BalancedMarkedBadPositionBudget

end

section

open Finset Filter
open scoped Classical Topology

namespace B22BalancedMarkedLabelCount

noncomputable section

open B22BalancedMarkedGrid
open Conjectures.Goldbach.B22BalancedShortFactorResidual_aux

def markedPatternLabels (ε : ℝ) (k n : ℕ) : Finset (Σ _ : Finset ℕ, Finset ℕ) :=
  ((range (markIndexCount (Real.log (n:ℝ)) ε)).powersetCard (2*k)).sigma (fun J => J.powerset)

/-- Choosing the two marking index sets costs at most one logarithmic power.
The exponent is uniform in the fixed marking size chosen by Chowla. -/
theorem marked_pattern_labels_eventually {ε : ℝ} (hε : 0< ε) (hε' : ε<1) (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, ((markedPatternLabels ε k n).card:ℝ)≤ Real.log (n:ℝ) := by
  let τ : ℝ := 1/(4*((k:ℝ)+1))
  have hτ : 0< τ := by dsimp only [τ]; positivity
  have h₂ : 0< Real.log 2 := Real.log_pos (by norm_num)
  let D := 1/(τ*Real.log 2)
  have hD : 0< D := by dsimp only [D]; positivity
  let C : ℝ := (2:ℝ)^(2*k)*D^(2*k)
  have hL := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hRoot := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/2)).comp hL
  filter_upwards [hRoot.eventually (eventually_ge_atTop C),hL.eventually (eventually_ge_atTop (1:ℝ))] with n hC hL
  let L := Real.log (n:ℝ)
  let B := markIndexCount L ε
  have hL₀ : 0< L := zero_lt_one.trans_le hL
  have hBt : (B:ℝ)≤ D*L^τ := by
    have hγ : 0≤1/2-ε/4 := by linarith
    have hB : (B:ℝ)≤(1/2-ε/4)*Real.log L/Real.log 2 :=
      Nat.floor_le (div_nonneg (mul_nonneg hγ (Real.log_nonneg hL)) h₂.le)
    have hLog := Real.log_le_rpow_div hL₀.le hτ
    calc
      _ ≤ Real.log L/Real.log 2 := hB.trans (div_le_div_of_nonneg_right
        (mul_le_of_le_one_left (Real.log_nonneg hL) (by linarith only [hε])) h₂.le)
      _ ≤ (L^τ/τ)/Real.log 2 := div_le_div_of_nonneg_right hLog h₂.le
      _ = _ := by dsimp only [D]; ring
  have hNat : (markedPatternLabels ε k n).card = Nat.choose B (2*k)*2^(2*k) := by
    unfold markedPatternLabels
    rw [card_sigma]
    have he (J : Finset ℕ) (hJ : J∈(range B).powersetCard (2*k)) :
        J.powerset.card=2^(2*k) := by rw [card_powerset,(mem_powersetCard.mp hJ).2]
    rw [sum_congr rfl he,sum_const,nsmul_eq_mul,card_powersetCard,card_range]
    norm_cast
  have hExp : τ*((2*k:ℕ):ℝ)≤1/2 := by
    push_cast
    dsimp only [τ]
    have hK : (0:ℝ)≤ k := Nat.cast_nonneg _
    have hden : 0<(4:ℝ)*((k:ℝ)+1) := by positivity
    field_simp
    linarith
  calc
    _ ≤ (B:ℝ)^(2*k)*(2:ℝ)^(2*k) := by
      rw [hNat]
      push_cast
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.choose_le_pow B (2*k)) (by positivity)
    _ ≤ (D*L^τ)^(2*k)*(2:ℝ)^(2*k) := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hBt _) (by positivity)
    _ = C*L^(τ*((2*k:ℕ):ℝ)) := by
      rw [mul_pow,← Real.rpow_mul_natCast hL₀.le]
      dsimp only [C]
      ring
    _ ≤ C*L^(1/2 : ℝ) := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL hExp) (by dsimp only [C]; positivity)
    _ ≤ (L^(1/2 : ℝ))^2 := by
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right hC (by positivity)
    _ = _ := by
      change (L^(1/2 : ℝ))^2=L
      rw [← Real.rpow_mul_natCast hL₀.le]
      norm_num

def markedLogGridSize (n : ℕ) (η : ℝ) : ℕ := ⌊Real.log (n:ℝ)/η⌋₊+1

theorem markedLogGridSize_bound {n : ℕ} {η L : ℝ} (hη : 0< η) (hη₁ : η≤1) (hL : 1≤ L)
    (hLL : L=Real.log (n:ℝ)) :
    (markedLogGridSize n η:ℝ)≤2*(L/η) := by
  have hn : 0≤ Real.log (n:ℝ)/η := div_nonneg (Real.log_natCast_nonneg _) hη.le
  have h₁ : 1≤ L/η := (le_div_iff₀ hη).mpr (by linarith only [hη₁,hL])
  unfold markedLogGridSize
  rw [Nat.cast_add,Nat.cast_one,← hLL]
  have h := Nat.floor_le hn
  rw [← hLL] at h
  linarith only [h,h₁]

theorem log_grid_card_power {n : ℕ} {η L ρ : ℝ} (hL : 1≤ L) (hLL : L=Real.log (n:ℝ))
    (hρ : 0≤ ρ) (hη : η=L^(-ρ)) :
    (Fintype.card (Fin 8 → Fin (markedLogGridSize n η)):ℝ)≤2^8*L^(8*(1+ρ)) := by
  have hL₀ := zero_lt_one.trans_le hL
  have hη₀ : 0< η := by rw [hη]; positivity
  have hη₁ : η≤1 := by rw [hη,← Real.rpow_zero L]; exact Real.rpow_le_rpow_of_exponent_le hL (by linarith)
  have h := markedLogGridSize_bound hη₀ hη₁ hL hLL
  have he : L/η = L^(1+ρ) := by
    rw [hη,Real.rpow_neg hL₀.le,div_inv_eq_mul]
    nth_rw 1 [← Real.rpow_one L]
    rw [← Real.rpow_add hL₀]
  rw [he] at h
  simp only [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]
  refine (pow_le_pow_left₀ (Nat.cast_nonneg _) h 8).trans_eq ?_
  rw [mul_pow,← Real.rpow_mul_natCast hL₀.le]
  congr 2 <;> ring

end
end B22BalancedMarkedLabelCount

end

section

open Finset
open scoped Classical

namespace B22BalancedMarkedRectangleCount

noncomputable section

open B22BalancedMarkedRectangularCover B22BalancedMarkedFrozenRecords B22BalancedMarkedGrid
open B22BalancedMarkedLabelCount B22BalancedMarkedRecordPool B22BalancedMarkedReindex
open B22BalancedMarkedCoefficients B22BalancedMarkedLeftRecords B22BalancedMarkedBoundaryMass
open Conjectures.Goldbach.B22BalancedShortFactorResidual_aux

def gridCoordinates (p : MarkGridLabel) : Fin 8 → ℕ :=
  ![p.mCell,p.vCell,p.qCell,p.leftCell,p.cutMarkCell,p.cutDivCell,p.smoothCell,p.rightCell]

theorem gridCoordinates_injective : Function.Injective gridCoordinates := by
  intro p q h
  have h₀ : p.mCell=q.mCell := congrFun h (0:Fin 8)
  have h₁ : p.vCell=q.vCell := congrFun h (1:Fin 8)
  have h₂ : p.qCell=q.qCell := congrFun h (2:Fin 8)
  have h₃ : p.leftCell=q.leftCell := congrFun h (3:Fin 8)
  have h₄ : p.cutMarkCell=q.cutMarkCell := congrFun h (4:Fin 8)
  have h₅ : p.cutDivCell=q.cutDivCell := congrFun h (5:Fin 8)
  have h₆ : p.smoothCell=q.smoothCell := congrFun h (6:Fin 8)
  have h₇ : p.rightCell=q.rightCell := congrFun h (7:Fin 8)
  cases p
  cases q
  simp only [MarkGridLabel.mk.injEq] at *
  exact ⟨h₀,h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩

private theorem logCell_le_of_le {η : ℝ} (hη : 0< η) {n a : ℕ} (ha : 0< a) (han : a≤ n) :
    logCell η a∈range (markedLogGridSize n η) := by
  apply mem_range.mpr
  unfold markedLogGridSize logCell
  exact Nat.lt_succ_of_le (Nat.floor_mono (div_le_div_of_nonneg_right
    (Real.log_le_log (by exact_mod_cast ha) (by exact_mod_cast han)) hη.le))

set_option maxHeartbeats 1400000 in
theorem usableRectangleLabels_card {ε ρ : ℝ} {k n : ℕ} (J : MarkPattern ε k n) (i : ℕ × ℕ)
    (side : Bool) (hρ : 0≤ ρ) (hn : 0< n) (hL : 1≤ Real.log (n:ℝ)) (δ Cβ : ℝ) :
    let L := Real.log (n:ℝ)
    let η := L^(-ρ)
    ((usableRectangleLabels J i side η δ Cβ).card:ℝ)≤
      ((1+1/Real.log 2)*2^8)*L^(1+8*(1+ρ)) := by
  intro L η
  let N := markedLogGridSize n η
  let R := usableRectangleLabels J i side η δ Cβ
  let F := range (Nat.log 2 n+1) ×ˢ Fintype.piFinset (fun _ : Fin 8 => range N)
  let key (p : MarkRectangleLabel) := (p.1,gridCoordinates p.2)
  have hη : 0< η := by dsimp only [η]; positivity
  have hR : R.card≤ F.card := by
    apply card_le_card_of_injOn key
    · intro p hp
      change p∈usableRectangleLabels J i side η δ Cβ at hp
      obtain ⟨⟨z,j⟩,hm,rfl⟩ := mem_image.mp hp
      obtain ⟨hz,hj⟩ := mem_product.mp (mem_filter.mp hm).1
      have hz' := (mem_filter.mp (mem_filter.mp hz).1).1
      obtain ⟨⟨_,hl⟩,⟨hm,hr⟩⟩ := (mem_product.mp hz').imp mem_product.mp mem_product.mp
      have hLP := mem_filter.mp hl
      have hRP := mem_filter.mp hr
      have hl' := (boundedLeftFactors_iff n z.1.2).mp hLP.1
      have hr' := (boundedRightFactors_iff n z.2.2).mp hRP.1
      have hm' := mem_Ioc.mp (mem_filter.mp hm).1
      have hq' := mem_Icc.mp hLP.2.1
      have hv' := mem_Icc.mp hRP.2.1
      have hD := mem_Ioc.mp hl'.2.2.1
      let P := inactiveCutoffProduct ε n z.1.2.inactiveProduct (J.cutoffPart \ J.active)
      have hp₀ : 0< P := prod_pos fun p hp =>
        (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).pos
      have hpN : P≤ n := (Nat.le_of_dvd hD.1 inactive_cutoff_dvd).trans hD.2
      refine mem_product.mpr ⟨hj,Fintype.mem_piFinset.mpr ?_⟩
      intro a
      fin_cases a
      · exact logCell_le_of_le hη hm'.1 hm'.2
      · exact logCell_le_of_le hη hv'.1 hv'.2
      · exact logCell_le_of_le hη hq'.1 hq'.2
      · exact logCell_le_of_le hη (mem_Ioc.mp hl'.1).1 (mem_Ioc.mp hl'.1).2
      · exact logCell_le_of_le hη hp₀ hpN
      · exact logCell_le_of_le hη (mem_Ioc.mp hl'.2.2.2).1 (mem_Ioc.mp hl'.2.2.2).2
      · exact logCell_le_of_le hη (mem_Ioc.mp hr'.1).1 (mem_Ioc.mp hr'.1).2
      · exact logCell_le_of_le hη (mem_Ioc.mp hr'.2.1).1 (mem_Ioc.mp hr'.2.1).2
    · intro p _ q _ he
      have h₁ : p.1=q.1 := congrArg (fun r : ℕ × (Fin 8 → ℕ) => r.1) he
      have h₂ : gridCoordinates p.2=gridCoordinates q.2 := congrArg (fun r : ℕ × (Fin 8 → ℕ) => r.2) he
      exact Prod.ext h₁ (gridCoordinates_injective h₂)
  have h₂ : 0< Real.log 2 := Real.log_pos (by norm_num)
  have hLen : ((Nat.log 2 n+1:ℕ):ℝ)≤(1+1/Real.log 2)*L := by
    have hp := Nat.pow_log_le_self 2 hn.ne'
    have hlog := Real.log_le_log (show 0< (2:ℝ)^(Nat.log 2 n) by positivity)
      (by exact_mod_cast hp : (2:ℝ)^(Nat.log 2 n)≤n)
    rw [Real.log_pow] at hlog
    have h := (le_div_iff₀ h₂).mpr hlog
    push_cast
    have he : (1+1/Real.log 2)*L=L+L/Real.log 2 := by ring
    rw [he]
    linarith only [h,hL]
  have hN : (N:ℝ)^8≤2^8*L^(8*(1+ρ)) := by
    have h := log_grid_card_power (n := n) hL rfl hρ (show η=L^(-ρ) from rfl)
    simpa only [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow] using h
  calc
    (R.card:ℝ) ≤ (F.card:ℝ) := by exact_mod_cast hR
    _ = ((Nat.log 2 n+1:ℕ):ℝ)*(N:ℝ)^8 := by
      simp only [F,card_product,card_range,Fintype.card_piFinset_const,Nat.cast_mul,Nat.cast_pow]
    _ ≤ ((1+1/Real.log 2)*L)*(2^8*L^(8*(1+ρ))) :=
      mul_le_mul hLen hN (by positivity) (by positivity)
    _ = _ := by
      have hL₀ : 0< L := zero_lt_one.trans_le hL
      calc
        _ = ((1+1/Real.log 2)*2^8)*(L^(1:ℝ)*L^(8*(1+ρ))) := by rw [Real.rpow_one]; ring
        _ = _ := by rw [← Real.rpow_add hL₀]

end
end B22BalancedMarkedRectangleCount

end

section

open scoped Classical

namespace B22BalancedMarkedFinalBounds

noncomputable section

open B22BalancedMarkedParameters
open Conjectures.Goldbach.B22BalancedShortFactorResidual_aux

theorem marked_error_from_squared {n K : ℕ} {D A C X : ℝ} (hL : 1≤ Real.log (n:ℝ))
    (hD : (K:ℝ)+24≤ D) (hA : 0< A) (hC : 0< C) (hX₀ : 0≤ X)
    (hX : X^2≤(logScale n)^4*(A*(n:ℝ)*bulkWidth D n)*(C*(n:ℝ)*(logScale n)^K)) :
    X≤ Real.sqrt (A*C*2^(K+4))*(n:ℝ)*(Real.log (n:ℝ))^(-10:ℝ) := by
  let L := Real.log (n:ℝ)
  let x : ℝ := n
  let J : ℕ := K+4
  have hx : 0≤ x := Nat.cast_nonneg _
  have hL₀ : 0< L := zero_lt_one.trans_le hL
  have hS : 0≤ logScale n := zero_le_one.trans (one_le_logScale n)
  have hp : (logScale n)^J≤(2*L)^J := pow_le_pow_left₀ hS (logScale_le_twice_log hL) _
  have hExp : (J:ℝ)-D≤ -20 := by
    dsimp only [J]
    push_cast
    linarith only [hD]
  have hEq : L^J*L^(-D)=L^((J:ℝ)-D) := by
    rw [← Real.rpow_natCast L J,← Real.rpow_add hL₀,← sub_eq_add_neg]
  apply (sq_le_sq₀ hX₀ (by positivity)).mp
  calc
    X^2 ≤ (A*C)*x^2*((logScale n)^J)*(L^(-D)) := hX.trans_eq (by
      change (logScale n)^4*(A*x*L^(-D))*(C*x*(logScale n)^K)=_
      rw [show J=K+4 from rfl,pow_add]
      ring)
    _ ≤ (A*C)*x^2*((2*L)^J)*(L^(-D)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp (by positivity)) (by positivity)
    _ = (A*C*2^J)*x^2*L^((J:ℝ)-D) := by rw [mul_pow,← hEq]; ring
    _ ≤ (A*C*2^J)*x^2*L^(-20:ℝ) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL hExp) (by positivity)
    _ = _ := by
      rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity),← Real.rpow_mul_natCast hL₀.le]
      congr 1 <;> norm_num

theorem log_inverse_two_le_four_scale {n : ℕ} (hL : 1≤ Real.log (n:ℝ)) :
    (Real.log (n:ℝ))^(-2:ℝ)≤4*(logScale n)^(-2:ℝ) := by
  let L := Real.log (n:ℝ)
  have hL₀ : 0< L := zero_lt_one.trans_le hL
  have hS : 0< logScale n := zero_lt_one.trans_le (one_le_logScale n)
  calc
    _ = 4*(2*L)^(-2:ℝ) := by
      change L^(-2:ℝ)=_
      rw [Real.mul_rpow (by norm_num : (0:ℝ)≤2) hL₀.le]
      norm_num <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hS (logScale_le_twice_log hL) (by norm_num)) (by norm_num)

end
end B22BalancedMarkedFinalBounds

end

section

open Finset
open scoped Classical

namespace B22BalancedMarkedCoefficientBounds

noncomputable section

open B22BalancedMarkedLeftRecords B22BalancedMarkedCoefficients B22BalancedMarkedRecordPool
open Conjectures.Goldbach.B22BalancedShortFactorResidual_aux

private theorem inv_natCast_le_one (a : ℕ) : (a:ℝ)⁻¹≤1 := by
  cases a with
  | zero => simp
  | succ a =>
    exact (inv_le_one₀ (by positivity : (0:ℝ)<(a+1:ℕ))).mpr (by exact_mod_cast Nat.succ_pos a)

private theorem abs_moebius (a : ℕ) : |(ArithmeticFunction.moebius a:ℝ)|≤1 := by
  exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := a))

theorem markedLeftPool_support {ε : ℝ} {k n : ℕ} {J : MarkPattern ε k n}
    {l : LeftFactors} (hl : l∈markedLeftPool J) :
    leftKey l∈Icc 1 n ∧ 0< l.longPrime ∧ l.inactiveProduct∣l.shortRemainder ∧
      l.cutoffDivisor∣l.shortRemainder := by
  obtain ⟨_,hq,hp,_,_,hd,hh,_⟩ := mem_filter.mp hl
  have he : l.shortRemainder/l.inactiveProduct∣l.shortRemainder :=
    ⟨l.inactiveProduct,by rw [mul_comm,Nat.mul_div_cancel' hd]⟩
  exact ⟨hq,hp.pos,hd,hh.trans he⟩

theorem markedRightPool_support {ε : ℝ} {k n : ℕ} {side : Bool} {r : RightFactors}
    (hr : r∈markedRightPool ε k n side) :
    0< r.smoothDivisor ∧ 0< r.complementaryRemainder := by
  obtain ⟨hd,hb,_⟩ := (boundedRightFactors_iff n r).mp (mem_filter.mp hr).1
  exact ⟨(mem_Ioc.mp hd).1,(mem_Ioc.mp hb).1⟩

set_option maxHeartbeats 1400000 in
theorem markedLeftCoefficient_norm_le {ε : ℝ} {k n : ℕ} {J : MarkPattern ε k n}
    {l : LeftFactors} (hl : l∈markedLeftPool J) :
    ‖markedLeftCoefficient J l‖≤ Real.log (n:ℝ) := by
  have hp := (boundedLeftFactors_iff n l).mp (mem_filter.mp hl).1
  have hlog : Real.log (l.longPrime:ℝ)≤ Real.log (n:ℝ) := Real.log_le_log
    (by exact_mod_cast (mem_Ioc.mp hp.2.1).1) (by exact_mod_cast (mem_Ioc.mp hp.2.1).2)
  let U : ℝ := (remainderChoiceCount ε n J.selected J.active l.shortRemainder:ℝ)⁻¹
  let S : ℝ := (-1:ℝ)^J.cutoffPart.card
  let M : ℝ := -(ArithmeticFunction.moebius l.cutoffDivisor:ℝ)
  have hU : |U|≤1 := by
    have hU₀ : 0≤U := by dsimp only [U]; positivity
    rw [abs_of_nonneg hU₀]
    exact inv_natCast_le_one (remainderChoiceCount ε n J.selected J.active l.shortRemainder)
  have hS : |S|=1 := by dsimp only [S]; rw [abs_pow,abs_neg,abs_one,one_pow]
  have hM : |M|≤1 := by dsimp only [M]; rw [abs_neg]; exact abs_moebius l.cutoffDivisor
  change ‖((U*(S*M)*Real.log (l.longPrime:ℝ):ℝ):ℂ)‖≤_
  rw [Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_mul,abs_mul,hS,one_mul,
    abs_of_nonneg (Real.log_natCast_nonneg _)]
  have hUM := (mul_le_of_le_one_left (abs_nonneg M) hU).trans hM
  exact (mul_le_of_le_one_left (Real.log_natCast_nonneg _) hUM).trans hlog

theorem markedRightCoefficient_norm_le {ε : ℝ} {k n : ℕ} {side : Bool} {r : RightFactors}
    (hr : r∈markedRightPool ε k n side) : ‖markedRightCoefficient r‖≤ Real.log (n:ℝ) := by
  have hp := (boundedRightFactors_iff n r).mp (mem_filter.mp hr).1
  have hlog : Real.log (r.longPrime:ℝ)≤ Real.log (n:ℝ) := Real.log_le_log
    (by exact_mod_cast (mem_Ioc.mp hp.2.2).1) (by exact_mod_cast (mem_Ioc.mp hp.2.2).2)
  unfold markedRightCoefficient
  rw [Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_nonneg (Real.log_natCast_nonneg _)]
  exact (mul_le_of_le_one_left (Real.log_natCast_nonneg _) (abs_moebius _)).trans hlog

end
end B22BalancedMarkedCoefficientBounds

end

section

open Finset
open scoped Classical

namespace B22BalancedMarkedSparseErrors

noncomputable section

open B22BalancedMarkedCoefficients B22BalancedExpandedPositionMass B22BalancedDivisorMoments
open Conjectures.Goldbach.B22BalancedShortFactorResidual_aux

abbrev ExpandedLeft := ℕ × LeftFactors
abbrev ExpandedRight := ℕ × RightFactors

def sparseExpandedRecords (n : ℕ) (A : Finset ℕ)
    (s : Finset ExpandedLeft) (t : Finset ExpandedRight) (P : ExpandedLeft × ExpandedRight → Prop) :
    Finset (ExpandedLeft × ExpandedRight) :=
  (s ×ˢ t).filter fun p => expandedLeftPhysical p.1+expandedRightPhysical p.2=n ∧
    expandedLeftPhysical p.1∈A ∧ P p

/-- Sparse physical positions remain negligible after opening both original
short weights. The fixed divisor moment pays for the expanded records. -/
theorem expanded_sparse_error_square :
    ∃ C > (0:ℝ), ∃ K : ℕ, ∀ n : ℕ, 2≤ n → ∀ A⊆ Ioo 0 n,
      ∀ (s : Finset ExpandedLeft) (t : Finset ExpandedRight),
      (∀ r ∈ s, 0< r.1 ∧ 0< r.2.longPrime ∧ r.2.inactiveProduct∣r.2.shortRemainder ∧
        r.2.cutoffDivisor∣r.2.shortRemainder) →
      (∀ r ∈ t, 0< r.1 ∧ 0< r.2.smoothDivisor ∧ 0< r.2.complementaryRemainder) →
      ∀ P : ExpandedLeft × ExpandedRight → Prop, ∀ w : ExpandedLeft × ExpandedRight → ℂ, ∀ B≥(0:ℝ),
      (∀ p ∈ sparseExpandedRecords n A s t P, ‖w p‖≤ B) →
      ‖∑ p ∈ sparseExpandedRecords n A s t P, w p‖^2≤
        B^2*(A.card:ℝ)*(C*(n:ℝ)*(logScale n)^K) := by
  obtain ⟨C,hC,K,hMoment⟩ := sparse_positions_squared 4
  refine ⟨C,hC,K,fun n hn A hA s t hs ht P w B hB hw => ?_⟩
  let R := sparseExpandedRecords n A s t P
  let key (p : ExpandedLeft × ExpandedRight) := expandedLeftPhysical p.1
  let G (x : ℕ) := ∑ p ∈ R.filter (fun p => key p=x), w p
  have hKey (p : ExpandedLeft × ExpandedRight) (hp : p∈R) : key p∈A := (mem_filter.mp hp).2.2.1
  have he : (∑ p ∈ R, w p) = ∑ x ∈ A, G x := (sum_fiberwise_of_maps_to hKey w).symm
  have hG (x : ℕ) (hx : x∈A) : ‖G x‖≤ B*((x.divisors.card:ℝ)^4*(((n-x).divisors.card:ℝ)^4)) := by
    let Rₓ := R.filter (fun p => key p=x)
    let Sₓ := s.filter (fun p => expandedLeftPhysical p=x)
    let Tₓ := t.filter (fun p => expandedRightPhysical p=n-x)
    obtain ⟨hx₀,hxn⟩ := mem_Ioo.mp (hA hx)
    have hx' : 0< n-x := Nat.sub_pos_of_lt hxn
    have hSub : Rₓ⊆ Sₓ ×ˢ Tₓ := by
      intro p hp
      obtain ⟨⟨⟨ha,hb⟩,he,_,_⟩,he'⟩ := (mem_filter.mp hp).imp_left
        (fun h => (mem_filter.mp h).imp_left mem_product.mp)
      change expandedLeftPhysical p.1=x at he'
      have hright : expandedRightPhysical p.2=n-x := by omega
      exact mem_product.mpr ⟨mem_filter.mpr ⟨ha,he'⟩,mem_filter.mpr ⟨hb,hright⟩⟩
    have hCard : (Rₓ.card:ℝ)≤(x.divisors.card:ℝ)^4*(((n-x).divisors.card:ℝ)^4) := by
      have hc := card_le_card hSub
      rw [card_product] at hc
      have h1 := left_expanded_fibre_le hx₀ hs
      have h2 := right_expanded_fibre_le hx' ht
      have h3 : 1≤(n-x).divisors.card := card_pos.mpr
        ⟨1,Nat.mem_divisors.mpr ⟨one_dvd _,hx'.ne'⟩⟩
      have h4 : (n-x).divisors.card^3≤(n-x).divisors.card^4 := by
        exact pow_le_pow_right₀ h3 (by decide)
      exact_mod_cast hc.trans (Nat.mul_le_mul h1 (h2.trans h4))
    calc
      _ ≤ ∑ p ∈ Rₓ, ‖w p‖ := norm_sum_le _ _
      _ ≤ ∑ _p ∈ Rₓ, B := sum_le_sum fun p hp => hw p (mem_filter.mp hp).1
      _ = (Rₓ.card:ℝ)*B := by rw [sum_const,nsmul_eq_mul]
      _ ≤ _ := by rw [mul_comm B]; exact mul_le_mul_of_nonneg_right hCard hB
  rw [he]
  exact hMoment n hn A hA G B hB hG

end
end B22BalancedMarkedSparseErrors

end

section

open Finset
open scoped Classical

namespace B22BalancedMarkedCoverSum

noncomputable section

open B22BalancedMarked B22BalancedMarkedGrouping B22BalancedMarkedReindex
open B22BalancedMarkedRectangularCover B22BalancedMarkedRectangleTerms B22BalancedMarkedCoverBalance
open B22BalancedMarkedFrozenRecords B22BalancedMarkedGrid B22BalancedMarkedCutoffGuards
open B22BalancedMarkedRecordPool B22BalancedMarkedLeftRecords B22BalancedMarkedRanges
open B22BalancedMarkedCoefficients B22BalancedMarkedCoefficientBounds B22BalancedMarkedSparseErrors
open Conjectures.Goldbach.B22BalancedShortFactorResidual_aux

theorem label_index_mem {ε : ℝ} {k n : ℕ} (J : MarkPattern ε k n) (i : ℕ × ℕ) (side : Bool)
    (η δ Cβ : ℝ) {p : MarkRectangleLabel} (hp : p∈usableRectangleLabels J i side η δ Cβ) :
    p.1∈range (Nat.log 2 n+1) := by
  obtain ⟨⟨z,j⟩,hm,rfl⟩ := mem_image.mp hp
  exact (mem_product.mp (mem_filter.mp hm).1).2

theorem oneLabelRecordWeight_eq {ε : ℝ} {k n : ℕ} (J : MarkPattern ε k n) (j : ℕ) (z : PairRecord) :
    oneLabelRecordWeight J (2^j) z =
      ((markBump ((z.1.1:ℝ)/(2:ℝ)^j):ℝ):ℂ)*rawMarkedRecordWeight J z := by
  unfold oneLabelRecordWeight rawMarkedRecordWeight
  push_cast
  ring

def markedRectangleTotal {ε : ℝ} {k n : ℕ} (J : MarkPattern ε k n) (i : ℕ × ℕ) (side : Bool)
    (η δ Cβ E : ℝ) : ℂ :=
  ∑ p ∈ goodRectangleLabels J i side η δ Cβ E,
    ∑ z ∈ labelCandidateRecords J side η Cβ p, oneLabelRecordWeight J (2^p.1) z

/-- Every accepted label supplies the same bump as in the record allocation. -/
theorem markedRectangleTotal_as_allocations {ε : ℝ} {k n : ℕ} (J : MarkPattern ε k n)
    (i : ℕ × ℕ) (side : Bool) (η δ Cβ E : ℝ) :
    markedRectangleTotal J i side η δ Cβ E =
      ∑ z ∈ allCandidateRecords J side,
        ((markAllocation J i side η δ Cβ E z:ℝ):ℂ)*rawMarkedRecordWeight J z := by
  let S := goodRectangleLabels J i side η δ Cβ E
  let A := allCandidateRecords J side
  let R (p : MarkRectangleLabel) := labelCandidateRecords J side η Cβ p
  let w (p : MarkRectangleLabel) (z : PairRecord) := oneLabelRecordWeight J (2^p.1) z
  have hInner (p : MarkRectangleLabel) :
      (∑ z ∈ R p, w p z) = ∑ z ∈ A, if z∈R p then w p z else 0 := by
    symm
    rw [← sum_filter]
    congr 1
    ext z
    simp only [mem_filter]
    exact ⟨And.right,fun h => ⟨(mem_filter.mp h).1,h⟩⟩
  change (∑ p ∈ S, ∑ z ∈ R p, w p z) = _
  simp_rw [hInner]
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  rw [← sum_filter]
  let G (j : ℕ) := recordRectangleLabel J η z j∈S ∧ z∈R (recordRectangleLabel J η z j)
  let T := (range (Nat.log 2 n+1)).filter G
  have hBump :
      (∑ p ∈ S.filter (fun p => z∈R p), w p z) =
        ∑ j ∈ T, ((markBump ((z.1.1:ℝ)/(2:ℝ)^j):ℝ):ℂ)*rawMarkedRecordWeight J z := by
    refine sum_nbij' Prod.fst (recordRectangleLabel J η z) ?_ ?_ ?_ ?_ ?_
    · intro p hp
      obtain ⟨hp,hz⟩ := mem_filter.mp hp
      have hEq := (mem_filter.mp hz).2.1
      have hRange := label_index_mem J i side η δ Cβ (mem_filter.mp hp).1
      exact mem_filter.mpr ⟨hRange,by dsimp only [G]; rw [hEq]; exact ⟨hp,hz⟩⟩
    · intro j hj
      exact mem_filter.mpr (mem_filter.mp hj).2
    · intro p hp
      exact (mem_filter.mp (mem_filter.mp hp).2).2.1
    · intro j _
      rfl
    · intro p _
      exact oneLabelRecordWeight_eq J p.1 z
  rw [hBump,← sum_mul]
  congr 1
  change (∑ j ∈ T, ((markBump ((z.1.1:ℝ)/(2:ℝ)^j):ℝ):ℂ)) = _
  unfold markAllocation
  rw [sum_filter,Complex.ofReal_sum]
  refine sum_congr rfl fun j _ => ?_
  change (if G j then (markBump ((z.1.1:ℝ)/(2:ℝ)^j):ℂ) else 0) =
    ((if G j then markBump ((z.1.1:ℝ)/(2:ℝ)^j) else 0 : ℝ):ℂ)
  by_cases h : G j <;> simp only [h,ite_true,ite_false,Complex.ofReal_zero]

set_option maxHeartbeats 1500000 in
/-- The geometric witness controls the sharp tests throughout a candidate rectangle. -/
theorem frozen_guard_of_rectangle {ε : ℝ} {k n : ℕ} (J : MarkPattern ε k n) (i : ℕ × ℕ)
    (side : Bool) {η δ σ Cβ E : ℝ} (hn : 0< n) (hη : 0< η) (hδ : 0< δ)
    (hσ : 0≤ σ) (hE : 5*η+6*σ/δ≤ E)
    (hl₀ : 0< markShortLo n i.1) (hl₁ : 0< markShortHi n i.1)
    (hr₀ : 0< markShortLo n i.2) (hr₁ : 0< markShortHi n i.2) (hU : 0< cutoff n)
    (p : MarkRectangleLabel) (W : B22BalancedCertifiedRectangle.ChowlaBox ε k n)
    (hAct : W.active=J.active) (hY : W.Y=2^p.1)
    (hM : W.M=rectangleLowerM η p) (hM₂ : W.maxM=rectangleUpperM η p)
    (hV : W.V=rectangleLowerV η p) (hV₂ : W.maxV=rectangleUpperV η p)
    (hMove : ∀ m ∈ Ioc W.M W.maxM, ∀ v ∈ Ioc W.V W.maxV,
      δ*(n:ℝ)/2≤(n:ℝ)-(m:ℝ)*v ∧ |(m:ℝ)*v-(W.M:ℝ)*(W.V:ℝ)|≤3*σ*(n:ℝ))
    (z : PairRecord) (hz : z∈labelCandidateRecords J side η Cβ p) :
      let keep := frozenMarkedComparisons (recordBoundaries n i) (frozenRecordReadings J η p.2) E
      (keep → recordSharp J i z.1.1 z.2.1 z.1.2 z.2.2) ∧
      (recordSharp J i z.1.1 z.2.1 z.1.2 z.2.2 → ¬keep →
        markedThresholdStrip (recordBoundaries n i) (exactRecordReadings J z.1.1 z.2.1 z.1.2 z.2.2) (2*E)) := by
  rcases z with ⟨⟨u,l⟩,⟨m,r⟩⟩
  have hTerms := (rectangle_term_records_eq J side hη p W hAct hY hM hM₂ hV hV₂).symm ▸ hz
  obtain ⟨⟨⟨hu,hl⟩,⟨hm,hr⟩⟩,hTarget⟩ :=
    (mem_filter.mp hTerms).imp_left (fun h => (mem_product.mp h).imp mem_product.mp mem_product.mp)
  have hGrid := congrArg Prod.snd (mem_filter.mp hz).2.1
  change recordGridLabel J η m l r=p.2 at hGrid
  have hmI : m∈Ioc W.M W.maxM := (mem_filter.mp hm).1
  have hu₀ : 0< u := W.Y_pos.trans_le (mem_Icc.mp (active_choice_mem_box.mp hu).1).1
  have hm₀ : 0< m := (Nat.zero_le _).trans_lt (mem_Ioc.mp hmI).1
  have hlPool : l∈markedLeftPool J := (mem_filter.mp hl).1
  have hrPool : r∈markedRightPool ε k n side := (mem_filter.mp hr).1
  have hq₀ : 0< leftKey l := (mem_Icc.mp (mem_filter.mp hlPool).2.1).1
  have hv₀ : 0< rightKey r := (mem_Icc.mp (mem_filter.mp hrPool).2.1).1
  have hlPos := (boundedLeftFactors_iff n l).mp (mem_filter.mp hlPool).1
  have hrPos := (boundedRightFactors_iff n r).mp (mem_filter.mp hrPool).1
  have hvI : rightKey r∈Ioc W.V W.maxV := by
    rw [hV,hV₂,rectangleLowerV,rectangleUpperV,← congrArg MarkGridLabel.vCell hGrid]
    exact (logCell_spec hη hv₀).1 rfl
  obtain ⟨hEdge,hProd⟩ := hMove m hmI (rightKey r) hvI
  have hBase : (W.M:ℝ)*(W.V:ℝ)≤(m:ℝ)*(rightKey r:ℝ) :=
    mul_le_mul (by exact_mod_cast (mem_Ioc.mp hmI).1.le)
      (by exact_mod_cast (mem_Ioc.mp hvI).1.le) (by positivity) (by positivity)
  have hEdge' : δ*(n:ℝ)/2≤(n:ℝ)-(W.M:ℝ)*(W.V:ℝ) := by linarith only [hEdge,hBase]
  have hmEq : W.M=logCellEndpoint η (logCell η m) := by
    rw [hM,rectangleLowerM,← congrArg MarkGridLabel.mCell hGrid]; rfl
  have hvEq : W.V=logCellEndpoint η (logCell η (rightKey r)) := by
    rw [hV,rectangleLowerV,← congrArg MarkGridLabel.vCell hGrid]; rfl
  rw [hmEq,hvEq] at hEdge' hProd
  rw [← hGrid]
  exact frozen_record_guard J i u m l r hn hη hδ hσ hE hu₀ hm₀ hq₀ hv₀
    (mem_Ioc.mp hlPos.1).1 (mem_Ioc.mp hlPos.2.2.2).1 (mem_Ioc.mp hrPos.1).1 (mem_Ioc.mp hrPos.2.1).1
    hl₀ hl₁ hr₀ hr₁ hU hTarget hEdge' hEdge hProd

end
end B22BalancedMarkedCoverSum

end

section

open Finset Filter
open scoped Classical Topology

namespace B22BalancedMarkedPatterns

noncomputable section

open B22BalancedMarkedRecordPool B22BalancedMarkedLabelCount B22BalancedMarkSelectionReading
open Conjectures.Goldbach.B22BalancedShortFactorResidual_aux

def separatedPatternLabels (ε : ℝ) (k n : ℕ) :=
  (markedPatternLabels ε k n).filter
    (fun p => ∀ i ∈ p.1, ∀ j ∈ p.1, i< j → i+3≤ j)

private def labelToMarkPattern {ε : ℝ} {k n : ℕ}
    (r : {r // r∈separatedPatternLabels ε k n}) : MarkPattern ε k n :=
  let h := mem_filter.mp r.2
  let h' := mem_sigma.mp h.1
  let hJ := mem_powersetCard.mp h'.1
  ⟨r.1.1,r.1.2,hJ.2,mem_powerset.mp h'.2,hJ.1,h.2⟩

def allMarkPatterns (ε : ℝ) (k n : ℕ) : Finset (MarkPattern ε k n) :=
  (separatedPatternLabels ε k n).attach.image labelToMarkPattern

theorem everyMarkPattern_mem {ε : ℝ} {k n : ℕ} (J : MarkPattern ε k n) :
    J∈allMarkPatterns ε k n := by
  let r : Σ _ : Finset ℕ, Finset ℕ := ⟨J.selected,J.cutoffPart⟩
  have hr : r∈separatedPatternLabels ε k n := mem_filter.mpr
    ⟨mem_sigma.mpr ⟨mem_powersetCard.mpr ⟨J.in_intervals,J.set_size⟩,mem_powerset.mpr J.cutoff_subset⟩,
      J.separated⟩
  refine mem_image.mpr ⟨⟨r,hr⟩,mem_attach _ _,?_⟩
  cases J
  rfl

theorem allMarkPatterns_card_eventually {ε : ℝ} (hε : 0< ε) (hε' : ε<1) (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, ((allMarkPatterns ε k n).card:ℝ)≤ Real.log (n:ℝ) := by
  filter_upwards [marked_pattern_labels_eventually hε hε' k] with n hn
  refine le_trans ?_ hn
  exact_mod_cast (card_image_le.trans ((by rw [card_attach] :
    (separatedPatternLabels ε k n).attach.card ≤ (separatedPatternLabels ε k n).card).trans
    (card_filter_le _ _)))

abbrev chosenSubpattern {ε : ℝ} {k n : ℕ} (J T : Finset ℕ)
    (hJ : admissibleMarkGroup (range (markIndexCount (Real.log (n:ℝ)) ε)) k J)
    (hT : T⊆ J) : MarkPattern ε k n :=
  ⟨J,T,hJ.2.1,hT,hJ.1,hJ.2.2⟩

theorem chosenGroup_admissible_in_range {ε : ℝ} {k n a : ℕ} (h : ¬shortUnmarked ε k n a) :
    admissibleMarkGroup (range (markIndexCount (Real.log (n:ℝ)) ε)) k
      (chosenMarkGroup (shortMarkIndices ε n a) k) := by
  obtain ⟨hJ,hK,hS⟩ := chosenMarkGroup_spec (has_admissibleGroup h)
  exact ⟨hJ.trans (filter_subset _ _),hK,hS⟩

theorem same_markPattern_of_selected_cutoff {ε : ℝ} {k n : ℕ} {J K : MarkPattern ε k n}
    (hJ : J.selected=K.selected) (hT : J.cutoffPart=K.cutoffPart) : J=K := by
  cases J
  cases K
  simp_all

/-- Once the selected group is fixed, the pattern sum is precisely the
original sum over its cutoff subsets. -/
theorem sum_for_selected_group {ε : ℝ} {k n : ℕ} {ι : Type*} [AddCommMonoid ι]
    (J : Finset ℕ)
    (hJ : admissibleMarkGroup (range (markIndexCount (Real.log (n:ℝ)) ε)) k J)
    (w : MarkPattern ε k n → ι) :
    (∑ P ∈ (allMarkPatterns ε k n).filter (fun P => P.selected=J), w P) =
      ∑ t ∈ J.powerset.attach, w (chosenSubpattern J t.1 hJ (mem_powerset.mp t.2)) := by
  symm
  apply sum_nbij (fun t : {t // t∈J.powerset} => chosenSubpattern J t.1 hJ (mem_powerset.mp t.2))
  · intro t _
    exact mem_filter.mpr ⟨everyMarkPattern_mem _,rfl⟩
  · intro t _ u _ he
    exact Subtype.ext (congrArg MarkPattern.cutoffPart he)
  · intro P hP
    have he : P.selected=J := (mem_filter.mp hP).2
    have hT : P.cutoffPart⊆ J := he ▸ P.cutoff_subset
    refine ⟨⟨P.cutoffPart,mem_powerset.mpr hT⟩,mem_attach _ _,?_⟩
    exact same_markPattern_of_selected_cutoff he.symm rfl
  · intro _ _
    rfl

end
end B22BalancedMarkedPatterns

end

section

open Finset
open scoped Classical

namespace B22BalancedMarkedExpansionAssembly

noncomputable section

open B22BalancedMarkedBlockReduction B22BalancedMarkedOriginalRecords B22BalancedMarkedReindex B22BalancedMarkedForward
open B22BalancedMarkSelectionReading B22BalancedMarkChoices B22BalancedMarkExpansion B22BalancedMarkReading B22BalancedActiveSelection
open B22BalancedMarkedLeftExpansion B22BalancedMarkedRecordPool B22BalancedMarkedPatterns
open B22BalancedMarkedRightExpansion B22BalancedMarkedRanges
open Conjectures.Goldbach.B22BalancedShortFactorResidual_aux

def markedGoodPhysical (ε : ℝ) (k n : ℕ) (i : ℕ × ℕ) (side : Bool) (a b : ProductRow) : Prop :=
  physical a+physical b=n ∧ a.1∈markedShortWindow n i.1 ∧ b.1∈markedShortWindow n i.2 ∧
    comparable n a.1 b.1 ∧ ¬shortUnmarked ε k n a.1 ∧ noLargePrimeSquare ε n a.1 ∧
      (side=true → shortUnmarked ε k n b.1)

def goodMarkedBlock (ε : ℝ) (k n : ℕ) (i : ℕ × ℕ) (side : Bool) : ℂ :=
  ∑ a ∈ primeProducts n, ∑ b ∈ primeProducts n,
    if markedGoodPhysical ε k n i side a b then rowWeight n a*rowWeight n b else 0

def patternPairKernel {ε : ℝ} {k n : ℕ} (J : MarkPattern ε k n) (i : ℕ × ℕ) (side : Bool)
    (a b : ProductRow) : ℂ :=
  if markedGoodPhysical ε k n i side a b ∧
      chosenMarkGroup (shortMarkIndices ε n a.1) k=J.selected then
    ∑ f : MarkChoice ε n a.1 J.selected, ∑ h ∈ (a.1/markIndexProduct f J.selected).divisors,
      ∑ d ∈ rightComplementFactors ⌊Real.exp ((Real.log (n:ℝ))^(3/4 : ℝ))⌋₊ (cutoff n) b.1,
        if markIndexProduct f J.cutoffPart*h≤ cutoff n
        then originalLeftRecordWeight J ⟨a,f,h⟩*originalRightRecordWeight ⟨b,d⟩ else 0
  else 0

set_option maxHeartbeats 2200000 in
theorem pattern_bin_to_physical_rows {ε : ℝ} {k n : ℕ} (J : MarkPattern ε k n) (i : ℕ × ℕ) (side : Bool) :
    (∑ z ∈ originalExpandedBin J i side, originalLeftRecordWeight J z.1*originalRightRecordWeight z.2) =
      ∑ a ∈ primeProducts n, ∑ b ∈ primeProducts n, patternPairKernel J i side a b := by
  unfold originalExpandedBin
  rw [sum_filter,sum_product]
  unfold originalLeftRecords originalRightRecords
  simp only [sum_sigma]
  rw [sum_filter]
  refine sum_congr rfl fun a ha => ?_
  by_cases hGroup : ¬shortUnmarked ε k n a.1 ∧ chosenMarkGroup (shortMarkIndices ε n a.1) k=J.selected
  · rw [ite_eq_left hGroup]
    let F := (univ : Finset (MarkChoice ε n a.1 J.selected)).sigma
      (fun f => (a.1/markIndexProduct f J.selected).divisors)
    let Z := ⌊Real.exp ((Real.log (n:ℝ))^(3/4 : ℝ))⌋₊
    let U (f : Σ _ : MarkChoice ε n a.1 J.selected, ℕ) (b : ProductRow) :=
      ∑ d ∈ rightComplementFactors Z (cutoff n) b.1,
        if originalRecordCondition J i side ⟨a,f⟩ ⟨b,d⟩ then
          originalLeftRecordWeight J ⟨a,f⟩*originalRightRecordWeight ⟨b,d⟩ else 0
    change (∑ f : MarkChoice ε n a.1 J.selected,
        ∑ h ∈ (a.1/markIndexProduct f J.selected).divisors, ∑ b ∈ primeProducts n, U ⟨f,h⟩ b) = _
    rw [sum_sigma',sum_comm]
    dsimp only [U]
    refine sum_congr rfl fun b _ => ?_
    rw [patternPairKernel]
    by_cases h : markedGoodPhysical ε k n i side a b ∧
        chosenMarkGroup (shortMarkIndices ε n a.1) k=J.selected
    · rw [ite_eq_left h,sum_sigma]
      refine sum_congr rfl fun f _ => sum_congr rfl fun v _ => sum_congr rfl fun d _ => ?_
      have hGood := h.1
      simp only [markedGoodPhysical] at hGood
      have he : originalRecordCondition J i side ⟨a,f,v⟩ ⟨b,d⟩ ↔ markIndexProduct f J.cutoffPart*v≤cutoff n :=
        ⟨fun h => h.2.2.2.2.1,
          fun hc => ⟨hGood.1,hGood.2.1,hGood.2.2.1,hGood.2.2.2.1,hc,hGood.2.2.2.2.2.1,hGood.2.2.2.2.2.2⟩⟩
      by_cases hc : markIndexProduct f J.cutoffPart*v≤cutoff n
      · rw [ite_eq_left (he.mpr hc),ite_eq_left hc]
      · rw [ite_eq_right (fun hn => hc (he.mp hn)),ite_eq_right hc]
    · rw [ite_eq_right h]
      refine sum_eq_zero fun f _ => sum_eq_zero fun d _ => ite_eq_right ?_
      intro hp
      exact h ⟨⟨hp.1,hp.2.1,hp.2.2.1,hp.2.2.2.1,hGroup.1,hp.2.2.2.2.2.1,hp.2.2.2.2.2.2⟩,hGroup.2⟩
  · rw [ite_eq_right hGroup]
    symm
    refine sum_eq_zero fun b _ => ?_
    unfold patternPairKernel
    apply ite_eq_right
    intro hh
    exact hGroup ⟨hh.1.2.2.2.2.1,hh.2⟩

private theorem original_left_weight_sum {ε : ℝ} {k n : ℕ} {J : Finset ℕ} (T : Finset ℕ)
    (hJ : admissibleMarkGroup (range (markIndexCount (Real.log (n:ℝ)) ε)) k J)
    (hT : T⊆ J) (a : ProductRow) :
    let P := chosenSubpattern J T hJ hT
    (∑ f : MarkChoice ε n a.1 J, ∑ h ∈ (a.1/markIndexProduct f J).divisors,
      if markIndexProduct f T*h≤ cutoff n then originalLeftRecordWeight P (⟨a,f,h⟩ : OriginalLeftRecord ε n J) else 0) =
      (∑ f : MarkChoice ε n a.1 J,
        (((∏ j : {j : ℕ // j∈J}, (markingPrimes ε n j.1 a.1).card : ℕ):ℝ)⁻¹*
          selectedActiveTerm f T k : ℝ) : ℂ)* (Real.log (a.2:ℝ):ℂ) := by
  intro P
  rw [sum_mul]
  refine sum_congr rfl fun f _ => ?_
  let K := activeMarkIndices J T k
  let a₀ := a.1/markIndexProduct f K
  let P₀ := markIndexProduct f (J \ K)
  have hK := (activeMarkIndices_spec J T k hJ.2.1.ge).1
  have he : markIndexProduct f J=markIndexProduct f K*P₀ := by
    rw [mul_comm]
    exact (prod_sdiff (f := markAt f) hK).symm
  have hC := cutoff_prod_active f hT hJ.2.1.ge
  have hDen : a.1/markIndexProduct f J=a₀/P₀ := by
    rw [he,← Nat.div_div_eq_div_mul]
  rw [hDen,selectedActiveTerm]
  push_cast
  rw [mul_sum,mul_sum,sum_mul]
  refine sum_congr rfl fun h _ => ?_
  by_cases hh : markIndexProduct f T*h≤ cutoff n
  · rw [ite_eq_left hh]
    have hp : (if K⊆ T then markIndexProduct f K else 1)*markIndexProduct f (T \ K)*h≤ cutoff n := by
      exact hC ▸ hh
    have hp' :
        (if activeMarkIndices J T k⊆ T then markIndexProduct f (activeMarkIndices J T k) else 1)*
          markIndexProduct f (T \ activeMarkIndices J T k)*h≤ cutoff n := hp
    rw [ite_eq_left hp']
    unfold originalLeftRecordWeight
    push_cast
    ring
  · rw [ite_eq_right hh]
    have hp : ¬(if K⊆ T then markIndexProduct f K else 1)*markIndexProduct f (T \ K)*h≤ cutoff n := hC ▸ hh
    have hp' :
        ¬(if activeMarkIndices J T k⊆ T then markIndexProduct f (activeMarkIndices J T k) else 1)*
          markIndexProduct f (T \ activeMarkIndices J T k)*h≤ cutoff n := hp
    simp only [ite_eq_right hp',Complex.ofReal_zero,mul_zero,zero_mul]

theorem markedGoodBlock_as_original_bins {ε : ℝ} {k n : ℕ} (i : ℕ × ℕ) (side : Bool) (hn : 1≤ n) :
    goodMarkedBlock ε k n i side =
      ∑ P ∈ allMarkPatterns ε k n,
        ∑ z ∈ originalExpandedBin P i side, originalLeftRecordWeight P z.1*originalRightRecordWeight z.2 := by
  simp_rw [pattern_bin_to_physical_rows]
  rw [sum_comm]
  unfold goodMarkedBlock
  refine sum_congr rfl fun a ha => ?_
  rw [sum_comm]
  refine sum_congr rfl fun b hb => ?_
  by_cases hGood : markedGoodPhysical ε k n i side a b
  · rw [ite_eq_left hGood]
    let J := chosenMarkGroup (shortMarkIndices ε n a.1) k
    have hM := hGood.2.2.2.2.1
    have hJ := chosenGroup_admissible_in_range hM
    have haJ := chosenMarkGroup_spec (has_admissibleGroup hM)
    have hSq := hGood.2.2.2.2.2.1
    have hpa := (mem_filter.mp ha).2
    have hpb := (mem_filter.mp hb).2
    have hInfoA := products_info (mem_filter.mp ha).1
    have hInfoB := products_info (mem_filter.mp hb).1
    have hb1 : b.1≠1 := by
      have hLo : 1≤ shortLower n := Nat.le_floor (Real.one_le_rpow (by exact_mod_cast hn : (1:ℝ)≤ n) (by norm_num))
      exact ne_of_gt (hLo.trans_lt (mem_Ioc.mp (mem_sigma.mp (mem_filter.mp hb).1).1).1)
    have hRights :
      (∑ d ∈ rightComplementFactors ⌊Real.exp ((Real.log (n:ℝ))^(3/4 : ℝ))⌋₊ (cutoff n) b.1,
        originalRightRecordWeight ⟨b,d⟩) = rowWeight n b := by
      unfold originalRightRecordWeight rowWeight productWeight
      rw [ArithmeticFunction.vonMangoldt_apply_prime hpb,Complex.ofReal_mul,original_marked_right_expansion n _ b.1 hInfoB.1 hb1,
        Complex.ofReal_sum,sum_mul]
      refine sum_congr rfl fun d _ => ?_
      simp only [Complex.ofReal_mul]
    have hLeft := original_marked_left_expansion hInfoA.1 J haJ.1 haJ.2.1.ge (noLargePrimeSquare_marks hSq)
    have hRhs :
      (∑ P ∈ allMarkPatterns ε k n, patternPairKernel P i side a b) =
        ∑ t ∈ J.powerset.attach,
          (∑ f : MarkChoice ε n a.1 J, ∑ h ∈ (a.1/markIndexProduct f J).divisors,
            if markIndexProduct f t.1*h≤ cutoff n then
              originalLeftRecordWeight (chosenSubpattern J t.1 hJ (mem_powerset.mp t.2)) ⟨a,f,h⟩ else 0)*
            rowWeight n b := by
      unfold patternPairKernel
      simp only [hGood,true_and]
      rw [← sum_filter]
      have hFilter :
          (allMarkPatterns ε k n).filter (fun P => chosenMarkGroup (shortMarkIndices ε n a.1) k=P.selected) =
            (allMarkPatterns ε k n).filter (fun P => P.selected=J) := by
        ext P
        simp only [mem_filter]
        exact and_congr_right fun _ => eq_comm
      rw [hFilter,sum_for_selected_group J hJ]
      refine sum_congr rfl fun t _ => ?_
      rw [sum_mul]
      refine sum_congr rfl fun f _ => ?_
      rw [sum_mul]
      refine sum_congr rfl fun h _ => ?_
      by_cases hh : markIndexProduct f t.1*h≤ cutoff n
      · simp only [hh,ite_true,← mul_sum]
        rw [hRights]
      · simp [hh]
    rw [hRhs]
    let W (f : MarkChoice ε n a.1 J) (T : Finset ℕ) : ℝ :=
      (((∏ j : {j : ℕ // j∈J}, (markingPrimes ε n j.1 a.1).card : ℕ):ℝ)⁻¹ *
        selectedActiveTerm f T k)
    let A : ℂ := (Real.log (a.2:ℝ):ℂ)
    let B := rowWeight n b
    have hTerm (t : {t // t∈J.powerset}) :
        (∑ f : MarkChoice ε n a.1 J, ∑ h ∈ (a.1/markIndexProduct f J).divisors,
          if markIndexProduct f t.1*h≤cutoff n then
            originalLeftRecordWeight (chosenSubpattern J t.1 hJ (mem_powerset.mp t.2)) ⟨a,f,h⟩ else 0)*B =
        ((∑ f : MarkChoice ε n a.1 J, (W f t.1:ℂ))*A)*B :=
      congrArg (·*B) (original_left_weight_sum t.1 hJ (mem_powerset.mp t.2) a)
    have hAll :
        (∑ T ∈ J.powerset, ∑ f : MarkChoice ε n a.1 J, (W f T:ℂ)) = (shortWeight n a.1:ℂ) := by
      have hsum : (∑ f : MarkChoice ε n a.1 J, ∑ T ∈ J.powerset, W f T)=shortWeight n a.1 := by
        rw [hLeft]
        refine sum_congr rfl fun f _ => ?_
        rw [mul_sum]
      rw [sum_comm,← hsum]
      simp only [Complex.ofReal_sum]
    symm
    calc
      _ = ∑ t ∈ J.powerset.attach, ((∑ f : MarkChoice ε n a.1 J, (W f t.1:ℂ))*A)*B :=
        sum_congr rfl fun t _ => hTerm t
      _ = ((∑ T ∈ J.powerset, ∑ f : MarkChoice ε n a.1 J, (W f T:ℂ))*A)*B := by
        rw [← sum_mul,← sum_mul]
        exact congrArg (fun z : ℂ => z*A*B)
          (Finset.sum_attach J.powerset (fun T => ∑ f : MarkChoice ε n a.1 J, (W f T:ℂ)))
      _ = _ := by
        rw [hAll]
        have ha' : rowWeight n a=(shortWeight n a.1:ℂ)*A := by
          unfold rowWeight productWeight
          rw [ArithmeticFunction.vonMangoldt_apply_prime hpa,Complex.ofReal_mul]
        rw [ha']
  · rw [ite_eq_right hGood]
    symm
    exact sum_eq_zero fun P _ => ite_eq_right (fun h => hGood h.1)

end
end B22BalancedMarkedExpansionAssembly

end

section

open Finset
open scoped Classical

namespace B22BalancedMarkedErrorAssembly

noncomputable section

open B22BalancedMarkedRectangularCover B22BalancedMarkedRectangleTerms B22BalancedMarkedReindex
open B22BalancedMarkedCoverBalance B22BalancedMarkedCoverSum B22BalancedMarkedCoefficientBounds
open B22BalancedMarkedSparseErrors B22BalancedExpandedPositionMass B22BalancedMarkedRecordPool
open B22BalancedMarkedExceptions B22BalancedMarkedRanges B22BalancedMarkedExpansionAssembly
open B22BalancedMarkedBlockReduction B22BalancedMarkedOriginalRecords B22BalancedMarkedSquareError
open B22BalancedMarkedPatterns
open Conjectures.Goldbach.B22BalancedShortFactorResidual_aux

def separatedMarkedSum {ε : ℝ} {k n : ℕ} (J : MarkPattern ε k n) (i : ℕ × ℕ) (side : Bool) : ℂ :=
  ∑ z ∈ separatedExpandedBin J i side, rawMarkedRecordWeight J z

def markDiscrepancy {ε : ℝ} {k n : ℕ} (J : MarkPattern ε k n) (i : ℕ × ℕ) (side : Bool)
    (η δ Cβ E : ℝ) (z : PairRecord) : ℂ :=
  (((if z∈separatedExpandedBin J i side then 1 else 0)-markAllocation J i side η δ Cβ E z:ℝ):ℂ)*
    rawMarkedRecordWeight J z

theorem markDiscrepancy_norm {ε : ℝ} {k n : ℕ} (J : MarkPattern ε k n) (i : ℕ × ℕ) (side : Bool)
    (hk : 1≤ k) (η δ Cβ E : ℝ) {z : PairRecord} (hz : z∈allCandidateRecords J side) :
    ‖markDiscrepancy J i side η δ Cβ E z‖≤ (Real.log (n:ℝ))^2 := by
  obtain ⟨⟨hu,hl⟩,⟨_,hr⟩⟩ := (mem_product.mp hz).imp mem_product.mp mem_product.mp
  obtain ⟨hAlloc₀,hAlloc₁⟩ := allocation_bounds J i hk side η δ Cβ E z hu
  have hAlloc : |(if z∈separatedExpandedBin J i side then 1 else 0)-markAllocation J i side η δ Cβ E z|≤(1:ℝ) := by
    apply abs_le.mpr
    split_ifs <;> constructor <;> linarith only [hAlloc₀,hAlloc₁]
  have hμ : ‖(ArithmeticFunction.moebius z.2.1:ℂ)‖≤1 := by
    rw [← Complex.ofReal_intCast,Complex.norm_real,Real.norm_eq_abs]
    exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := z.2.1))
  have hL : 0≤ Real.log (n:ℝ) := Real.log_natCast_nonneg _
  unfold markDiscrepancy rawMarkedRecordWeight
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,norm_mul,norm_mul]
  have hR := (mul_le_of_le_one_left (norm_nonneg (markedRightCoefficient z.2.2)) hμ).trans
    (markedRightCoefficient_norm_le hr)
  exact (mul_le_of_le_one_left (by positivity) hAlloc).trans
    ((mul_le_mul (markedLeftCoefficient_norm_le hl) hR (by positivity) hL).trans_eq (by ring))

theorem markAllocation_zero_off_target {ε : ℝ} {k n : ℕ} (J : MarkPattern ε k n) (i : ℕ × ℕ)
    (side : Bool) (η δ Cβ E : ℝ) (z : PairRecord) (h : leftPhysical z+rightPhysical z≠n) :
    markAllocation J i side η δ Cβ E z=0 := by
  unfold markAllocation
  refine sum_eq_zero fun j _ => ite_eq_right ?_
  intro hIn
  obtain ⟨_,_,_,_,_,_,hT⟩ := mem_filter.mp hIn.2
  exact h hT

private theorem separatedMarkedSum_as_all_candidates {ε : ℝ} {k n : ℕ} (J : MarkPattern ε k n)
    (i : ℕ × ℕ) (side : Bool) :
    separatedMarkedSum J i side = ∑ z ∈ allCandidateRecords J side,
      if z∈separatedExpandedBin J i side then rawMarkedRecordWeight J z else 0 := by
  unfold separatedMarkedSum
  rw [← sum_filter]
  congr 1
  ext z
  simp only [mem_filter]
  exact ⟨fun h => ⟨(mem_filter.mp h).1,h⟩,And.right⟩

/-- The total freezing discrepancy is a weighted sum supported on bad physical
positions, with no loss from the number of rectangles. -/
theorem cover_difference_as_sparse {ε : ℝ} {k n : ℕ} (J : MarkPattern ε k n) (i : ℕ × ℕ)
    (side : Bool) (hk : 1≤ k) (η δ Cβ E : ℝ) (A : Finset ℕ)
    (hOutside : ∀ z∈allCandidateRecords J side, leftPhysical z+rightPhysical z=n →
      exceptionalRecord J i δ Cβ E z → leftPhysical z∈A)
    (hGuard : ∀ (z : PairRecord) (p : MarkRectangleLabel),
      p∈usableRectangleLabels J i side η δ Cβ → z∈labelCandidateRecords J side η Cβ p →
      let keep := B22BalancedMarkedCutoffGuards.frozenMarkedComparisons (recordBoundaries n i)
        (B22BalancedMarkedFrozenRecords.frozenRecordReadings J η p.2) E
      (keep → recordSharp J i z.1.1 z.2.1 z.1.2 z.2.2) ∧
      (recordSharp J i z.1.1 z.2.1 z.1.2 z.2.2 → ¬keep →
        B22BalancedMarkedCutoffGuards.markedThresholdStrip (recordBoundaries n i)
          (exactRecordReadings J z.1.1 z.2.1 z.1.2 z.2.2) (2*E))) :
    separatedMarkedSum J i side-markedRectangleTotal J i side η δ Cβ E =
      ∑ z ∈ sparseExpandedRecords n A (activeRecordChoices J ×ˢ markedLeftPool J)
        (roughRecordChoices n ×ˢ markedRightPool ε k n side) (fun _ => True),
        markDiscrepancy J i side η δ Cβ E z := by
  rw [separatedMarkedSum_as_all_candidates,markedRectangleTotal_as_allocations,← sum_sub_distrib]
  unfold sparseExpandedRecords
  rw [sum_filter]
  refine sum_congr rfl fun z hz => ?_
  change z∈allCandidateRecords J side at hz
  have hExpT : expandedLeftPhysical z.1+expandedRightPhysical z.2=n ↔ leftPhysical z+rightPhysical z=n := Iff.rfl
  have hExpA : expandedLeftPhysical z.1∈A ↔ leftPhysical z∈A := Iff.rfl
  simp only [hExpT,hExpA,and_true]
  have hEq : (if z∈separatedExpandedBin J i side then rawMarkedRecordWeight J z else 0) -
      (markAllocation J i side η δ Cβ E z:ℂ)*rawMarkedRecordWeight J z =
      markDiscrepancy J i side η δ Cβ E z := by
    unfold markDiscrepancy
    rw [Complex.ofReal_sub,sub_mul]
    by_cases h : z∈separatedExpandedBin J i side <;>
      simp only [h,ite_true,ite_false,Complex.ofReal_one,Complex.ofReal_zero,one_mul,zero_mul]
  rw [hEq]
  by_cases hT : leftPhysical z+rightPhysical z=n
  · by_cases hA : leftPhysical z∈A
    · simp only [hT,hA,and_self,ite_true]
    · have hExc : ¬exceptionalRecord J i δ Cβ E z := fun h => hA (hOutside z hz hT h)
      have hAlloc := allocation_agrees_on_good J i hk side η δ Cβ E z hz hT hExc (hGuard z)
      simp only [hT,hA,false_and,and_false,ite_false,markDiscrepancy,hAlloc,sub_self,
        Complex.ofReal_zero,zero_mul]
  · have hN : z∉separatedExpandedBin J i side := fun h => hT (mem_filter.mp h).2.1
    have h0 := markAllocation_zero_off_target J i side η δ Cβ E z hT
    simp only [hT,false_and,ite_false,markDiscrepancy,h0,hN,sub_zero,Complex.ofReal_zero,zero_mul]

theorem markedGoodBlock_as_separated_sums {ε : ℝ} {k n : ℕ} (i : ℕ × ℕ)
    (side : Bool) (hn : 1≤ n) (hL : 1≤ Real.log (n:ℝ)) (hε : 0< ε) (hε' : ε<1) :
    goodMarkedBlock ε k n i side = ∑ J ∈ allMarkPatterns ε k n, separatedMarkedSum J i side := by
  rw [markedGoodBlock_as_original_bins i side hn]
  exact sum_congr rfl fun J _ => original_expanded_sum_eq_separated J i side hL hε hε'

theorem originalMarkedBlock_eq_good_add_square {ε : ℝ} {k n : ℕ}
    (i : ℕ × ℕ) (side : Bool) :
    originalMarkedBlock ε k side n i = goodMarkedBlock ε k n i side +
      exactMasked n (primeProducts n) (primeProducts n) (fun a b =>
        (blockMask n i a b ∧ ¬shortUnmarked ε k n a.1 ∧
          (side=true → shortUnmarked ε k n b.1)) ∧ ¬noLargePrimeSquare ε n a.1) := by
  unfold originalMarkedBlock goodMarkedBlock exactMasked
  rw [← sum_add_distrib]
  refine sum_congr rfl fun a ha => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun b hb => ?_
  have haS := (mem_sigma.mp (mem_filter.mp ha).1).1
  have hbS := (mem_sigma.mp (mem_filter.mp hb).1).1
  have haW := markedShortWindow_iff (n := n) ((Nat.zero_le _).trans_lt (mem_Ioc.mp haS).1) (i := i.1)
  have hbW := markedShortWindow_iff (n := n) ((Nat.zero_le _).trans_lt (mem_Ioc.mp hbS).1) (i := i.2)
  let P := blockMask n i a b ∧ ¬shortUnmarked ε k n a.1 ∧ (side=true → shortUnmarked ε k n b.1)
  let T := physical a+physical b=n
  let S := noLargePrimeSquare ε n a.1
  have he : markedGoodPhysical ε k n i side a b ↔ T ∧ P ∧ S := by
    unfold markedGoodPhysical T P S blockMask
    rw [haW,hbW]
    rcases i with ⟨i₁,i₂⟩
    simp only [Prod.fst,Prod.snd,Prod.mk.injEq]
    tauto
  by_cases h : T∧P
  · rw [ite_eq_left h]
    by_cases hs : S
    · have hg : markedGoodPhysical ε k n i side a b := he.mpr ⟨h.1,h.2,hs⟩
      have hb : ¬(T∧P∧¬S) := fun hb => hb.2.2 hs
      rw [ite_eq_left hg,ite_eq_right hb,add_zero]
    · have hg : ¬markedGoodPhysical ε k n i side a b := fun hg => hs (he.mp hg).2.2
      have hb : T∧P∧¬S := ⟨h.1,h.2,hs⟩
      rw [ite_eq_right hg,ite_eq_left hb,zero_add]
  · have hg : ¬markedGoodPhysical ε k n i side a b := fun hg => h ⟨(he.mp hg).1,(he.mp hg).2.1⟩
    have hb : ¬(T∧P∧¬S) := fun hb => h ⟨hb.1,hb.2.1⟩
    rw [ite_eq_right h,ite_eq_right hg,ite_eq_right hb,add_zero]

theorem original_square_mask_can_restrict_positions {ε : ℝ} {k n : ℕ} (i : ℕ × ℕ) (side : Bool) :
    let M := fun a b : ProductRow => (blockMask n i a b ∧ ¬shortUnmarked ε k n a.1 ∧
        (side=true → shortUnmarked ε k n b.1)) ∧ ¬noLargePrimeSquare ε n a.1
    exactMasked n (primeProducts n) (primeProducts n) M =
      exactMasked n (primeProducts n) (primeProducts n)
        (fun a b => M a b ∧ physical a∈squarePositions n ⌊Real.exp ((Real.log (n:ℝ))^(ε/8))⌋₊) := by
  intro M
  unfold exactMasked
  refine sum_congr rfl fun a ha => sum_congr rfl fun b hb => ?_
  by_cases h : physical a+physical b=n ∧ M a b
  · have ha₁ := (mem_Ioc.mp (mem_sigma.mp (mem_filter.mp ha).1).1).1
    have hb₁ := (mem_Ioc.mp (mem_sigma.mp (mem_filter.mp hb).1).1).1
    have ha₀ : 0< physical a :=
      Nat.mul_pos ((Nat.zero_le _).trans_lt ha₁) (mem_filter.mp ha).2.pos
    have hb₀ : 0< physical b :=
      Nat.mul_pos ((Nat.zero_le _).trans_lt hb₁) (mem_filter.mp hb).2.pos
    have hn := h.1
    have hA : physical a∈squarePositions n ⌊Real.exp ((Real.log (n:ℝ))^(ε/8))⌋₊ :=
      badSquare_covers_original (mem_Ioo.mpr ⟨ha₀,by omega⟩) (dvd_mul_right _ _) h.2.2
    rw [ite_eq_left h,ite_eq_left ⟨h.1,h.2,hA⟩]
  · rw [ite_eq_right h,ite_eq_right (fun hh => h ⟨hh.1,hh.2.1⟩)]

theorem empty_window_original_marked_zero {ε : ℝ} {k n : ℕ} (i : ℕ × ℕ) (side : Bool)
    (h : ¬(markedShortWindow n i.1).Nonempty ∨ ¬(markedShortWindow n i.2).Nonempty) :
    originalMarkedBlock ε k side n i=0 := by
  unfold originalMarkedBlock exactMasked
  refine sum_eq_zero fun a ha => sum_eq_zero fun b hb => ite_eq_right ?_
  rintro ⟨_,⟨_,hi⟩,_,_⟩
  have haS := (mem_sigma.mp (mem_filter.mp ha).1).1
  have hbS := (mem_sigma.mp (mem_filter.mp hb).1).1
  have haW := markedShortWindow_iff (n := n) ((Nat.zero_le _).trans_lt (mem_Ioc.mp haS).1) (i := i.1)
  have hbW := markedShortWindow_iff (n := n) ((Nat.zero_le _).trans_lt (mem_Ioc.mp hbS).1) (i := i.2)
  exact h.elim (fun hn => hn ⟨a.1,haW.mpr ⟨haS,congrArg Prod.fst hi⟩⟩)
    (fun hn => hn ⟨b.1,hbW.mpr ⟨hbS,congrArg Prod.snd hi⟩⟩)

end
end B22BalancedMarkedErrorAssembly

end

section

open Finset
open scoped Classical

namespace B22BalancedMarkedAssembledErrors

noncomputable section

open B22BalancedMarkedRectangularCover B22BalancedMarkedRectangleTerms B22BalancedMarkedReindex
open B22BalancedMarkedErrorAssembly B22BalancedMarkedCoefficientBounds B22BalancedMarkedRecordPool
open B22BalancedMarkedSparseErrors B22BalancedMarkedOriginalRecords B22BalancedMarkedSquareError
open Conjectures.Goldbach.B22BalancedShortFactorResidual_aux

theorem uniform_sparse_marked_discrepancy :
    ∃ C > (0:ℝ), ∃ K : ℕ, ∀ {ε : ℝ} {k n : ℕ} (hn : 2≤ n) (hk : 1≤ k)
      (J : MarkPattern ε k n) (i : ℕ × ℕ) (side : Bool) (η δ Cβ E : ℝ) (A : Finset ℕ) (hA : A⊆ Ioo 0 n),
      ‖∑ z ∈ sparseExpandedRecords n A (activeRecordChoices J ×ˢ markedLeftPool J)
        (roughRecordChoices n ×ˢ markedRightPool ε k n side) (fun _ => True),
        markDiscrepancy J i side η δ Cβ E z‖^2≤(logScale n)^4*(A.card:ℝ)*(C*(n:ℝ)*(logScale n)^K) := by
  obtain ⟨C,hC,K,h⟩ := expanded_sparse_error_square
  refine ⟨C,hC,K,?_⟩
  intro ε k n hn hk J i side η δ Cβ E A hA
  let L := Real.log (n:ℝ)
  have hLeft (r : ExpandedLeft) (hr : r∈activeRecordChoices J ×ˢ markedLeftPool J) :
      0< r.1 ∧ 0< r.2.longPrime ∧ r.2.inactiveProduct∣r.2.shortRemainder ∧ r.2.cutoffDivisor∣r.2.shortRemainder := by
    obtain ⟨hu,hl⟩ := mem_product.mp hr
    exact ⟨(mem_Ioc.mp (mem_filter.mp hu).1).1,(markedLeftPool_support hl).2⟩
  have hRight (r : ExpandedRight) (hr : r∈roughRecordChoices n ×ˢ markedRightPool ε k n side) :
      0< r.1 ∧ 0< r.2.smoothDivisor ∧ 0< r.2.complementaryRemainder := by
    obtain ⟨hm,hr⟩ := mem_product.mp hr
    exact ⟨(mem_Ioc.mp (mem_filter.mp hm).1).1,markedRightPool_support hr⟩
  have hp : (L^2)^2≤(logScale n)^4 := by
    rw [← pow_mul]
    exact pow_le_pow_left₀ (Real.log_natCast_nonneg n) (by unfold logScale; change L≤1+L; linarith) _
  have hRecords (P : PairRecord → Prop) :
      sparseExpandedRecords n A (activeRecordChoices J ×ˢ markedLeftPool J)
        (roughRecordChoices n ×ˢ markedRightPool ε k n side) P⊆allCandidateRecords J side := filter_subset _ _
  have hMain := h n hn A hA _ _ hLeft hRight (fun _ => True) (markDiscrepancy J i side η δ Cβ E) (L^2)
    (sq_nonneg _) (fun z hz => markDiscrepancy_norm J i side hk η δ Cβ E (hRecords (fun _ => True) hz))
  have hc : 0≤ C*(n:ℝ)*(logScale n)^K :=
    mul_nonneg (by positivity) (pow_nonneg (zero_le_one.trans (one_le_logScale n)) _)
  exact hMain.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg _)) hc)

end
end B22BalancedMarkedAssembledErrors

end

section

open Finset
open scoped Classical

namespace B22BalancedMarkedFinish

noncomputable section

open B22BalancedMarkedPatterns B22BalancedMarkedRecordPool B22BalancedMarkedErrorAssembly
open B22BalancedMarkedExpansionAssembly B22BalancedMarkedBlockReduction
open B22BalancedMarkedSquareError B22BalancedMarkedOriginalRecords
open B22BalancedMarkedParameters B22BalancedMarkedFinalBounds
open Conjectures.Goldbach.B22BalancedShortFactorResidual_aux

set_option maxHeartbeats 900000 in
theorem marked_pattern_total {L x C M : ℝ} {V R : ℂ}
    (hL : 1≤ L) (hx : 0≤ x) (hC : 0≤ C)
    (he : ‖V-R‖≤C*x*L^(-10:ℝ)) (hr : ‖R‖≤M*x*L^(-5:ℝ)) :
    ‖V‖≤ (C+M)*x*L^(-5:ℝ) := by
  have hp : L^(-10:ℝ)≤L^(-5:ℝ) := Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
  have hTriangle : ‖V‖≤ ‖R‖+‖V-R‖ := norm_le_norm_add_norm_sub' V R
  have hDiff : ‖V-R‖≤ C*x*L^(-5:ℝ) := he.trans (mul_le_mul_of_nonneg_left hp (mul_nonneg hC hx))
  have hEqual : M*x*L^(-5:ℝ)+C*x*L^(-5:ℝ)=(C+M)*x*L^(-5:ℝ) := by
    rw [← add_mul,← add_mul,add_comm M C]
  exact (hTriangle.trans (add_le_add hr hDiff)).trans_eq hEqual

set_option maxHeartbeats 900000 in
theorem marked_good_total {ε C : ℝ} {k n : ℕ} (i : ℕ × ℕ) (side : Bool)
    (hn : 1≤ n) (hL : 1≤ Real.log (n:ℝ)) (hε : 0< ε) (hε' : ε<1) (hC : 0≤ C)
    (hPatterns : ((allMarkPatterns ε k n).card:ℝ)≤ Real.log (n:ℝ))
    (hRoom : ∀ J : MarkPattern ε k n,
      ‖separatedMarkedSum J i side‖≤ C*(n:ℝ)*(Real.log (n:ℝ))^(-5:ℝ)) :
    ‖goodMarkedBlock ε k n i side‖≤ C*(n:ℝ)*(Real.log (n:ℝ))^(-4:ℝ) := by
  let L := Real.log (n:ℝ)
  have hL₀ : 0< L := zero_lt_one.trans_le hL
  let t : ℝ := C*(n:ℝ)*L^(-5:ℝ)
  have hSum : (∑ J ∈ allMarkPatterns ε k n, ‖separatedMarkedSum J i side‖)≤
      ∑ _J ∈ allMarkPatterns ε k n, t := sum_le_sum fun J _ => hRoom J
  have hConst : (∑ _J ∈ allMarkPatterns ε k n, t)=((allMarkPatterns ε k n).card:ℝ)*t := by
    rw [sum_const,nsmul_eq_mul]
  have hCount : ((allMarkPatterns ε k n).card:ℝ)*t≤L*t :=
    mul_le_mul_of_nonneg_right hPatterns (by dsimp only [t]; positivity)
  have hPower : L*L^(-5:ℝ)=L^(-4:ℝ) := by
    nth_rw 1 [← Real.rpow_one L]
    rw [← Real.rpow_add hL₀]
    norm_num
  have hEqual : L*t=C*(n:ℝ)*L^(-4:ℝ) := by
    change L*(C*(n:ℝ)*L^(-5:ℝ))=_
    rw [← mul_assoc,mul_comm L (C*(n:ℝ)),mul_assoc,hPower]
  rw [markedGoodBlock_as_separated_sums i side hn hL hε hε']
  exact (norm_sum_le _ _).trans ((hSum.trans_eq hConst).trans (hCount.trans_eq hEqual))

set_option maxHeartbeats 900000 in
theorem original_block_with_squares {ε : ℝ} {k n : ℕ} (i : ℕ × ℕ) (side : Bool) :
    originalMarkedBlock ε k side n i =
      goodMarkedBlock ε k n i side +
      exactMasked n (primeProducts n) (primeProducts n) (fun a b =>
        ((blockMask n i a b ∧ ¬shortUnmarked ε k n a.1 ∧
          (side=true → shortUnmarked ε k n b.1)) ∧ ¬noLargePrimeSquare ε n a.1) ∧
        physical a∈squarePositions n ⌊Real.exp ((Real.log (n:ℝ))^(ε/8))⌋₊) := by
  rw [originalMarkedBlock_eq_good_add_square i side]
  exact congrArg (fun a => goodMarkedBlock ε k n i side+a)
    (original_square_mask_can_restrict_positions i side)

set_option maxHeartbeats 900000 in
theorem marked_finish_bound {n : ℕ} {C₀ C₁ : ℝ} {P Q : ℂ} (hL : 1≤ Real.log (n:ℝ))
    (hC₀ : 0≤ C₀) (hC₁ : 0≤ C₁)
    (hP : ‖P‖≤ C₁*(n:ℝ)*(Real.log (n:ℝ))^(-4:ℝ))
    (hQ : ‖Q‖≤ C₀*(n:ℝ)*(Real.log (n:ℝ))^(-10:ℝ)) :
    ‖P+Q‖≤ (4*(C₀+C₁))*(n:ℝ)*(logScale n)^(-2:ℝ) := by
  let L := Real.log (n:ℝ)
  let x : ℝ := n
  have h₁ : L^(-4:ℝ)≤L^(-2:ℝ) := Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
  have h₂ : L^(-10:ℝ)≤L^(-2:ℝ) := Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
  have hx : 0≤ x := Nat.cast_nonneg _
  have hp : ‖P‖≤ C₁*x*L^(-2:ℝ) := hP.trans (mul_le_mul_of_nonneg_left h₁ (mul_nonneg hC₁ hx))
  have hq : ‖Q‖≤ C₀*x*L^(-2:ℝ) := hQ.trans (mul_le_mul_of_nonneg_left h₂ (mul_nonneg hC₀ hx))
  have he : C₁*x*L^(-2:ℝ)+C₀*x*L^(-2:ℝ)=(C₀+C₁)*x*L^(-2:ℝ) := by
    rw [← add_mul,← add_mul,add_comm C₁ C₀]
  have hc : (C₀+C₁)*x*L^(-2:ℝ)≤(C₀+C₁)*x*(4*(logScale n)^(-2:ℝ)) :=
    mul_le_mul_of_nonneg_left (log_inverse_two_le_four_scale hL) (mul_nonneg (add_nonneg hC₀ hC₁) hx)
  have hs : (C₀+C₁)*x*(4*(logScale n)^(-2:ℝ))=(4*(C₀+C₁))*x*(logScale n)^(-2:ℝ) := by ring
  exact (norm_add_le P Q).trans (((add_le_add hp hq).trans_eq he).trans (hc.trans_eq hs))

end
end B22BalancedMarkedFinish

end
