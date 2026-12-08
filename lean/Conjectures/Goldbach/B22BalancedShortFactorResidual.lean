import Conjectures.Goldbach.B22BalancedShortFactorResidual.MarkedFinish

/-! ## The complete marked estimate with either opposite-side selector -/

section

open Finset Filter
open scoped Classical Topology

namespace B22BalancedMarkedGlobal

noncomputable section

open B22BalancedMarkedRectangularCover B22BalancedMarkedRectangleTerms B22BalancedMarkedReindex
open B22BalancedMarkedCoverBalance B22BalancedMarkedCoverSum B22BalancedMarkedErrorAssembly
open B22BalancedMarkedCoefficientBounds B22BalancedMarkedCoefficients B22BalancedCertifiedRectangle
open B22BalancedMarkedSparseErrors B22BalancedMarkedRecordPool B22BalancedMarkedGrid
open B22BalancedMarkedExceptions B22BalancedMarkedBadPositionBudget B22BalancedMarkedParameters
open B22BalancedMarkedFinalBounds B22BalancedMarkedScaleBudgets B22BalancedMarkedRectangleCount
open B22BalancedMarkedSquareError B22BalancedMarkedRanges B22BalancedMarkedExpansionAssembly
open B22BalancedMarkedBlockReduction B22BalancedMarkedOriginalRecords B22BalancedMarkedPatterns
open B22BalancedExactBlocks B22BalancedMarkedAssembledErrors B22BalancedMarkedFinish
open Conjectures.Goldbach.B22BalancedShortFactorResidual_aux

set_option maxHeartbeats 6600000 in
/-- The marked deletion, with either choice of the opposite-side filter, has
a logarithmic saving on the exact original signed sum. -/
theorem verified_original_marked_blocks {ε : ℝ} (hε : 0< ε) (hε' : ε<1) :
    ∃ k : ℕ, ∀ side : Bool, uniformBlockBound (-2) (originalMarkedBlock ε k side) := by
  obtain ⟨Ce,hCe,Ke,hExpand⟩ := uniform_sparse_marked_discrepancy
  obtain ⟨Co,hCo,Ko,hOrig⟩ := exact_positions_squared
  let D : ℝ := (Ke:ℝ)+(Ko:ℝ)+24
  have hD : 1≤ D := by dsimp only [D]; linarith only [Nat.cast_nonneg (α := ℝ) Ke,Nat.cast_nonneg (α := ℝ) Ko]
  have hDe : (Ke:ℝ)+24≤ D := by
    dsimp only [D]
    linarith only [Nat.cast_nonneg (α := ℝ) Ko]
  have hDo : (Ko:ℝ)+24≤ D := by
    dsimp only [D]
    linarith only [Nat.cast_nonneg (α := ℝ) Ke]
  let ρ := meshExponent D
  have hρ : 0< ρ := by unfold ρ meshExponent; linarith only [hD]
  obtain ⟨B,hB,Cb,hCb,hBad⟩ := marked_bad_positions_any_saving hε hε' hD
  let Cβ := 1+4*B
  have hCβ : 0< Cβ := by dsimp only [Cβ]; positivity
  let JExp := 1+8*(1+ρ)
  let G := JExp+5
  have hG : 0< G := by dsimp only [G,JExp]; positivity
  obtain ⟨k,hk,Cr,hCr,N,hStation⟩ := marked_rectangle_uniform hε hε' hCβ hG
  let C₀ := Real.sqrt (2*Co*2^(Ko+4))
  let C₁ := Real.sqrt (Cb*Ce*2^(Ke+4))
  have hC₀ : 0< C₀ := by dsimp only [C₀]; positivity
  have hC₁ : 0< C₁ := by dsimp only [C₁]; positivity
  let Cg : ℝ := (1+1/Real.log 2)*2^8
  have hLog2 : 0< Real.log 2 := Real.log_pos (by norm_num)
  have hCg : 0< Cg := by dsimp only [Cg]; positivity
  let C := C₀+(C₁+Cg*Cr)
  have hC : 0< C := by dsimp only [C,C₀,C₁]; positivity
  have hHeight := usable_records_eventual_rectangle_height (ε := ε) (Cβ := Cβ)
    (zero_lt_one.trans_le hD) hρ
  have hSizes := marked_scale_bounds_eventually hε hD
  have hSquare := square_positions_log_card (D := D) hε hε'
  have hPatternCount := allMarkPatterns_card_eventually hε hε' k
  have hFinal : ∀ᶠ n : ℕ in atTop, Even n → ∀ (side : Bool) (i : ℕ × ℕ),
      ‖originalMarkedBlock ε k side n i‖≤ (4*C)*(n:ℝ)*(logScale n)^(-2:ℝ) := by
    filter_upwards [hHeight,hSizes,hBad,hSquare,hPatternCount,endpoint_center_lower_eventually,
      eventually_ge_atTop N,eventually_ge_atTop (2:ℕ)] with n hHeight hSizes hBad hSq hPattern hCenter hnN hn
    intro hEven side i
    have hS₀ : 0≤ logScale n := zero_le_one.trans (one_le_logScale n)
    have hRhs : 0≤ (4*C)*(n:ℝ)*(logScale n)^(-2:ℝ) :=
      mul_nonneg (mul_nonneg (by positivity) (Nat.cast_nonneg n)) (Real.rpow_nonneg hS₀ _)
    by_cases hWin₁ : (markedShortWindow n i.1).Nonempty
    swap
    · rw [empty_window_original_marked_zero i side (Or.inl hWin₁),norm_zero]
      exact hRhs
    by_cases hWin₂ : (markedShortWindow n i.2).Nonempty
    swap
    · rw [empty_window_original_marked_zero i side (Or.inr hWin₂),norm_zero]
      exact hRhs
    let x : ℝ := n
    let L := Real.log x
    let η := meshWidth D n
    let δ := bulkWidth D n
    let σ := motionWidth D n
    let E := guardWidth D n
    let A := markedBadPositions ε n i δ E B
    have hn₁ : 1≤ n := by omega
    have hn₀ : 0< n := by omega
    have hx : 0≤ x := Nat.cast_nonneg _
    have hL : 1≤ L := (by norm_num : (1:ℝ)≤2).trans hSizes.log_large
    have hL₀ : 0< L := zero_lt_one.trans_le hL
    have hA : A⊆ Ioo 0 n := inter_subset_left
    have hACard : (A.card:ℝ)≤Cb*x*δ := hBad i hWin₁ hWin₂
    have hCap : L*((logScale n)^B)^2≤L^Cβ := left_right_coefficient_envelope hB.le hSizes.log_large
    have hc : x^(1/16:ℝ)/2≤(cutoff n:ℝ) := floor_at_least_half hCenter
    obtain ⟨h₁,h₂⟩ := comparison_center_within hn₁ hCenter hWin₁
    obtain ⟨h₃,h₄⟩ := comparison_center_within hn₁ hCenter hWin₂
    have hx₀ : 0< x := Nat.cast_pos.mpr hn₀
    have hp : 0<x^(1/16:ℝ)/2 := div_pos (Real.rpow_pos_of_pos hx₀ _) (by norm_num)
    have hlo₁ : 0< markShortLo n i.1 := by exact_mod_cast hp.trans_le h₁
    have hhi₁ : 0< markShortHi n i.1 := by exact_mod_cast hp.trans_le h₂
    have hlo₂ : 0< markShortLo n i.2 := by exact_mod_cast hp.trans_le h₃
    have hhi₂ : 0< markShortHi n i.2 := by exact_mod_cast hp.trans_le h₄
    have hcut : 0< cutoff n := by exact_mod_cast hp.trans_le hc
    have hGeo (J : MarkPattern ε k n) (p : MarkRectangleLabel)
        (hp : p∈usableRectangleLabels J i side η δ Cβ) :
        ∃ W : ChowlaBox ε k n, W.active=J.active ∧ W.Y=2^p.1 ∧
          W.M=rectangleLowerM η p ∧ W.maxM=rectangleUpperM η p ∧
          W.V=rectangleLowerV η p ∧ W.maxV=rectangleUpperV η p ∧
          (∀ m ∈ Ioc W.M W.maxM, ∀ v ∈ Ioc W.V W.maxV,
            δ*x/2≤x-(m:ℝ)*v ∧ |(m:ℝ)*v-(W.M:ℝ)*(W.V:ℝ)|≤3*σ*x) :=
      usable_rectangle_geometry J i side hn₀ hk hε hε' hL hSizes.η_pos hSizes.δ_pos hSizes.δ_le_one
        hSizes.σ_nonneg hSizes.σ_small hSizes.η_exp_small hSizes.active_lower (hHeight J i side hSizes.η_exp_two) p hp
    have hRectangle (J : MarkPattern ε k n) (p : MarkRectangleLabel)
        (hp : p∈goodRectangleLabels J i side η δ Cβ E) :
        ‖∑ z ∈ labelCandidateRecords J side η Cβ p, oneLabelRecordWeight J (2^p.1) z‖≤ Cr*x*L^(-G) := by
      obtain ⟨W,hAct,hY,hM,hM₂,hV,hV₂,_⟩ := hGeo J p (mem_filter.mp hp).1
      rw [← separatedMarkedValue_as_label_records J side hSizes.η_pos p W hAct hY hM hM₂ hV hV₂]
      apply hStation n hnN hEven W
      · intro l hl
        obtain ⟨hl,hq,_⟩ := mem_filter.mp hl
        exact ⟨(markedLeftPool_support hl).1,hY.symm ▸ hq⟩
      · intro r hr
        obtain ⟨hr,_,_,hv,_,_⟩ := mem_filter.mp hr
        have hv₀ : 0< rightKey r := (mem_Icc.mp (mem_filter.mp hr).2.1).1
        rw [hV,hV₂,rectangleLowerV,rectangleUpperV]
        exact (logCell_spec hSizes.η_pos hv₀).mp hv
      · intro l hl
        exact (markedLeftPool_support (mem_filter.mp hl).1).2
      · exact fun r hr => markedRightPool_support (mem_filter.mp hr).1
      · exact fun l hl => markedLeftCoefficient_norm_le (mem_filter.mp hl).1
      · exact fun r hr => markedRightCoefficient_norm_le (mem_filter.mp hr).1
      · exact fun r hr => (mem_filter.mp hr).2.2.1
    have hRectangleSum (J : MarkPattern ε k n) :
        ‖markedRectangleTotal J i side η δ Cβ E‖≤ (Cg*Cr)*x*L^(-5:ℝ) := by
      let F := goodRectangleLabels J i side η δ Cβ E
      have hCard : (F.card:ℝ)≤ Cg*L^JExp := by
        have hc : (F.card:ℝ)≤ (usableRectangleLabels J i side η δ Cβ).card := by
          exact_mod_cast card_filter_le _ _
        exact hc.trans (usableRectangleLabels_card J i side hρ.le hn₀ hL δ Cβ)
      have hPower : L^JExp*L^(-G)=L^(-5:ℝ) := by
        rw [← Real.rpow_add hL₀]
        congr 1
        dsimp only [G]
        ring
      calc
        _ ≤ ∑ p ∈ F, ‖∑ z ∈ labelCandidateRecords J side η Cβ p, oneLabelRecordWeight J (2^p.1) z‖ := norm_sum_le _ _
        _ ≤ ∑ _p ∈ F, Cr*x*L^(-G) := sum_le_sum (hRectangle J)
        _ = (F.card:ℝ)*(Cr*x*L^(-G)) := by rw [sum_const,nsmul_eq_mul]
        _ ≤ (Cg*L^JExp)*(Cr*x*L^(-G)) := mul_le_mul_of_nonneg_right hCard (by positivity)
        _ = _ := by
          rw [show (Cg*L^JExp)*(Cr*x*L^(-G))=(Cg*Cr)*x*(L^JExp*L^(-G)) by ring,hPower]
    have hError (J : MarkPattern ε k n) :
        ‖separatedMarkedSum J i side-markedRectangleTotal J i side η δ Cβ E‖≤ C₁*x*L^(-10:ℝ) := by
      have he := cover_difference_as_sparse J i side hk η δ Cβ E A
        (fun z hz hT hEx => exceptionalRecord_mem_badPositions J i side z hn₀ hSizes.E_small hCap
          hlo₁ hhi₁ hlo₂ hhi₂ hcut hz hT hEx) (by
          intro z p hp hz
          obtain ⟨W,hAct,hY,hM,hM₂,hV,hV₂,hMove⟩ := hGeo J p hp
          exact frozen_guard_of_rectangle J i side hn₀ hSizes.η_pos hSizes.δ_pos hSizes.σ_nonneg
            le_rfl hlo₁ hhi₁ hlo₂ hhi₂ hcut p W hAct hY hM hM₂ hV hV₂ hMove z hz)
      have hExp := hExpand hn hk J i side η δ Cβ E A hA
      have hCeScale : 0≤ Ce*x*(logScale n)^Ke := mul_nonneg (mul_nonneg hCe.le hx) (pow_nonneg hS₀ _)
      have hSquare : ‖separatedMarkedSum J i side-markedRectangleTotal J i side η δ Cβ E‖^2≤
          (logScale n)^4*(Cb*x*δ)*(Ce*x*(logScale n)^Ke) := by
        rw [he]
        exact hExp.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hACard (pow_nonneg hS₀ _)) hCeScale)
      exact marked_error_from_squared hL hDe hCb hCe (norm_nonneg _) hSquare
    have hCM : 0≤ C₁+Cg*Cr := add_nonneg hC₁.le (mul_nonneg hCg.le hCr.le)
    have hGood : ‖goodMarkedBlock ε k n i side‖≤(C₁+Cg*Cr)*x*L^(-4:ℝ) :=
      marked_good_total i side hn₁ hL hε hε' hCM hPattern
        (fun J => marked_pattern_total hL hx hC₁.le (hError J) (hRectangleSum J))
    let Z := ⌊Real.exp (L^(ε/8))⌋₊
    let M := fun a b : ProductRow => (blockMask n i a b ∧ ¬shortUnmarked ε k n a.1 ∧
      (side=true → shortUnmarked ε k n b.1)) ∧ ¬noLargePrimeSquare ε n a.1
    let S := exactMasked n (primeProducts n) (primeProducts n) (fun a b =>
      M a b ∧ physical a∈squarePositions n Z)
    have hS : ‖S‖≤C₀*x*L^(-10:ℝ) := by
      have h := hOrig n hn (squarePositions n Z) (filter_subset _ _) (primeProducts n) (primeProducts n)
        (filter_subset _ _) (filter_subset _ _) M
      have hCoScale : 0≤ Co*x*(logScale n)^Ko := mul_nonneg (mul_nonneg hCo.le hx) (pow_nonneg hS₀ _)
      have hSquare : ‖S‖^2 ≤ (logScale n)^4*(2*x*δ)*(Co*x*(logScale n)^Ko) :=
        h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hSq (pow_nonneg hS₀ _)) hCoScale)
      exact marked_error_from_squared hL hDo (by norm_num : (0:ℝ)<2) hCo (norm_nonneg _) hSquare
    have hOriginal : originalMarkedBlock ε k side n i=goodMarkedBlock ε k n i side+S :=
      original_block_with_squares i side
    rw [hOriginal]
    exact marked_finish_bound hL hC₀.le hCM hGood hS
  obtain ⟨T,hT⟩ := eventually_atTop.mp hFinal
  exact ⟨k,fun side => ⟨4*C,by positivity,T,fun n hn hEven i _ => hT n hn hEven side i⟩⟩

theorem verified_marked_global (ε : ℝ) (hε : 0< ε) (hε' : ε<1) :
    ∃ k : ℕ, uniformBlockBound (-2) (leftMarkedBlock (shortUnmarked ε k)) ∧
      uniformBlockBound (-2) (rightMarkedBlock (shortUnmarked ε k)) := by
  obtain ⟨k,hk⟩ := verified_original_marked_blocks hε hε'
  exact ⟨k,marked_estimates_of_original_blocks hk⟩

end
end B22BalancedMarkedGlobal

end

/-- The frozen deep minor arc estimate with the original signed divisor weights. -/
theorem Conjectures.Goldbach.B22BalancedShortFactorResidual : (by
  classical
  exact
    let E := fun t : ℝ => Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)
    let U := fun n : ℕ => ⌊(n : ℝ) ^ (1 / 16 : ℝ)⌋₊
    let B₁ := fun n : ℕ => ⌊(n : ℝ) ^ (1 / 4 : ℝ)⌋₊
    let B₂ := fun n : ℕ => ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊
    let B₃ := fun n : ℕ => ⌊(n : ℝ) ^ (2 / 3 : ℝ)⌋₊
    let H : ℕ → ℕ := fun n => 256 * B₂ n * (Nat.log 2 (n + 2)) ^ 2
    let W := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ B₂ n ∧ a ≤ q ∧
      Nat.Coprime a q ∧ |t - (a : ℝ) / (q : ℝ)| ≤ (H n : ℝ) / ((q : ℝ) * (n : ℝ))}
    let Λ := fun k : ℕ => ArithmeticFunction.vonMangoldt k
    let μ := fun d : ℕ => ((ArithmeticFunction.moebius d : ℤ) : ℝ)
    let A := fun (n lo hi : ℕ) => (Finset.range (n + 1)).sigma fun m =>
      (m.divisors.filter (fun a => lo < a ∧ a ≤ hi ∧ U n < m / a)).sigma fun a =>
        a.divisors.filter fun d => d ≤ U n
    let I := fun (n : ℕ) (h : ℤ) =>
      intervalIntegral (fun t => (W n)ᶜ.indicator (fun x => E ((h : ℝ) * x)) t)
        (0 : ℝ) 1 MeasureTheory.volume
    let weight := fun (r : Σ _ : ℕ, Σ _ : ℕ, ℕ) => -μ r.2.2 * Λ (r.1 / r.2.1)
    let selected := fun (n : ℕ) (r t : Σ _ : ℕ, Σ _ : ℕ, ℕ) => (max r.2.1 t.2.1 : ℝ) ≤ Real.exp ((1 + Real.log n) ^ (3 / 50 : ℝ)) * (min r.2.1 t.2.1 : ℝ)
    let F := fun n : ℕ =>
      ∑ r ∈ A n (B₁ n) (B₂ n), ∑ t ∈ A n (B₁ n) (B₂ n),
        if selected n r t then
          (weight r : ℂ) * (weight t : ℂ) * I n ((r.1 : ℤ) + t.1 - n)
        else 0
    ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
      ‖F n‖ ≤ e * (n : ℝ)) := by
  exact frozen_from_marked_only B22BalancedMarkedGlobal.verified_marked_global
