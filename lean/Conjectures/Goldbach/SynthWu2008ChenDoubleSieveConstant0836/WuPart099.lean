import Mathlib
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart098

-- Adapted from subfish-zhou/goldbach-lean, Apache-2.0.

section

-- Source: HighConsumerBox

namespace HighConsumer

open Finset Real Wu2008DoubleSieve HighTheta HighBoxRecovery

open scoped Classical

noncomputable section

theorem original_closed_lower {δ ε : ℝ} (hδ : 0 < δ)
    (hδhi : δ ≤ 50*highEta) (hε : 0 < ε) :
    ∃ T : ℕ, 512 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N → ∀ Δ : ℝ,
      1+log (N : ℝ)^(-4 : ℝ) ≤ Δ → Δ < 1+2*log (N : ℝ)^(-4 : ℝ) →
      ∀ V : Fin 2 → ℝ, (∀ j, (N : ℝ)^(100/1327 : ℝ) ≤ V j) → OriginalRectangles N V →
      ∀ s : ℝ, 2 ≤ s → s ≤ 29/10 →
      0 < boxTheta N ((N : ℝ)^(1/2-δ)) (convolutionWuWindows N Δ V) ∧
      (log (s-1)+(1/10000)*log (2/(s-1))-ε)*
        boxTheta N ((N : ℝ)^(1/2-δ)) (convolutionWuWindows N Δ V) ≤
        wuBoxPhiLE N δ (convolutionWuWindows N Δ V) s := by
  obtain ⟨T1,_,h1⟩ := PositiveH.original_lower hδ hδhi (half_pos hε)
  obtain ⟨T2,_,h2⟩ := original_and_inserted_phi_endpoint hδ hδhi (half_pos hε)
  refine ⟨max 512 (max T1 T2),le_max_left _ _,?_⟩
  intro N hN he Δ hlo hhi V hV hr s hs hsmax
  obtain ⟨hθ,hp⟩ := h1 N (by omega) he Δ hlo hhi V hV hr s hs hsmax
  have hend := (h2 N (by omega) he Δ hlo hhi V hV hr s (by linarith) (by linarith)).1
  refine ⟨hθ,?_⟩
  dsimp [PhiEndpointPaid] at hend
  nlinarith only [hp,hend.2]

theorem source_parameter_exact (δ x y : ℝ) :
    truncatedSixthLowerS δ x y = QuarterTrim.u x y - δ/QuarterTrim.alpha := by
  unfold truncatedSixthLowerS truncatedSixthLowerC QuarterTrim.u
  change (1/2-δ-x-y)/QuarterTrim.alpha = _
  ring

theorem high_source_bounds {δ x y : ℝ} (hδ : 0 ≤ δ)
    (hr : truncatedSixthLowerRegion δ x y) (hy : 1/4 < y) :
    2 ≤ truncatedSixthLowerS δ x y ∧ truncatedSixthLowerS δ x y ≤ 29/10 := by
  refine ⟨(truncatedSixthLower_region_bounds hδ hr).2.2.2.1,?_⟩
  apply (div_le_iff₀ truncatedSixthLower_parameters.1).mpr
  have hx := hr.1
  norm_num [truncatedSixthLowerAlpha, truncatedSixthLowerC] at hx ⊢
  linarith

theorem high_original_rectangles {N : ℕ} {δ x y : ℝ}
    (hN : 1 < N) (hδ : 0 ≤ δ)
    (hr : truncatedSixthLowerRegion δ x y) (hy : 1/4 < y) :
    OriginalRectangles N ![(N : ℝ)^x,(N : ℝ)^y] := by
  apply Or.inr
  have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN.le
  constructor
  · apply rpow_le_rpow_of_exponent_le hNR
    have hx := hr.2.2.2.2
    norm_num [truncatedSixthLowerC,truncatedSixthLowerAlpha] at hx ⊢
    linarith
  · exact rpow_le_rpow_of_exponent_le hNR hr.2.2.2.1

theorem high_box_count {δ ε : ℝ} (hδ : 0 < δ)
    (hδhi : δ ≤ 50*highEta) (hε : 0 < ε) :
    ∃ T : ℕ, 512 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N → ∀ Δ x y : ℝ,
      1+log (N : ℝ)^(-4 : ℝ) ≤ Δ → Δ < 1+2*log (N : ℝ)^(-4 : ℝ) →
      truncatedSixthLowerRegion δ x y → 1/4 < y →
      (N : ℝ)^truncatedSixthLowerAlpha ≤ (N : ℝ)^x/Δ →
      (N : ℝ)^truncatedSixthLowerAlpha ≤ (N : ℝ)^y/Δ →
      ∀ s : ℝ, 2 ≤ s → s ≤ 29/10 → s ≤ truncatedSixthLowerS δ x y →
      (log (s-1)+(1/10000)*log (2/(s-1))-ε)*
        boxTheta N ((N : ℝ)^(1/2-δ))
          (convolutionWuWindows N Δ ![(N : ℝ)^x,(N : ℝ)^y]) ≤
      ∑ b ∈ truncatedSixthLowerBoxPairs N Δ x y,
        (sieveCount N (b.1*b.2) N ((N : ℝ)^truncatedSixthLowerAlpha) : ℝ) := by
  obtain ⟨T,hT,hbound⟩ := original_closed_lower hδ hδhi hε
  refine ⟨T,hT,?_⟩
  intro N hN he Δ x y hlo hhi hr hy hplo hqlo s hs hsmax hsource
  have hN1 : 1 < N := by omega
  have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN1.le
  have hV : ∀ j : Fin 2, (N : ℝ)^(100/1327 : ℝ) ≤ ![(N : ℝ)^x,(N : ℝ)^y] j := by
    intro j
    refine Fin.cases ?_ (fun j => ?_) j
    · exact rpow_le_rpow_of_exponent_le hNR hr.1
    · have hj : j = 0 := Subsingleton.elim _ _
      subst j
      exact rpow_le_rpow_of_exponent_le hNR
        (truncatedSixthLower_parameters.2.1.le.trans hr.2.2.1)
  have hc := (hbound N hN he Δ hlo hhi _ hV
    (high_original_rectangles hN1 hδ.le hr hy) s hs hsmax).2
  have hswap : s ≤ truncatedSixthLowerS δ y x := by
    convert hsource using 1
    unfold truncatedSixthLowerS
    congr 1
    ring
  have hphys := truncatedSixthLower_box_phi_le hN1 (show 0 < s by linarith) hqlo hplo hswap
  exact hc.trans ((wuBoxPhiLE_le_strict N δ _ s).trans hphys)

end

end HighConsumer

end

section

-- Source: HighConsumerPacking

namespace HighConsumer

open Finset Real Wu2008DoubleSieve HighTheta HighBoxRecovery

open scoped Classical

noncomputable section

theorem retained_box_subset {N : ℕ} {δ Δ x y : ℝ}
    (hN : 1 < N) (hr : truncatedSixthLowerRegion δ x y)
    (hp : (N : ℝ)^truncatedSixthLowerAlpha ≤ (N : ℝ)^x/Δ)
    (hq : (N : ℝ)^truncatedSixthLowerBeta ≤ (N : ℝ)^y/Δ) :
    truncatedSixthLowerBoxPairs N Δ x y ⊆ truncatedSixthLowerPairs N δ := by
  intro b hb
  obtain ⟨hp',hq'⟩ := mem_product.mp hb
  have hpv := mem_primeWindow.mp hp'
  have hqv := mem_primeWindow.mp hq'
  have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN.le
  have hN0 : (0 : ℝ) < N := by linarith
  apply mem_filter.mpr
  refine ⟨mem_product.mpr ⟨?_,?_⟩,?_⟩
  · exact mem_primeWindow.mpr ⟨hpv.1,hpv.2.1,hp.trans hpv.2.2.1,
      hpv.2.2.2.trans_le (rpow_le_rpow_of_exponent_le hNR hr.2.1)⟩
  · exact mem_primeWindow.mpr ⟨hqv.1,hqv.2.1,hq.trans hqv.2.2.1,
      hqv.2.2.2.trans_le (rpow_le_rpow_of_exponent_le hNR hr.2.2.2.1)⟩
  · calc
      (b.1 : ℝ)*b.2 ≤ (N : ℝ)^x*(N : ℝ)^y :=
        mul_le_mul hpv.2.2.2.le hqv.2.2.2.le (Nat.cast_nonneg _) (rpow_nonneg hN0.le _)
      _ = (N : ℝ)^(x+y) := (rpow_add hN0 x y).symm
      _ ≤ _ := rpow_le_rpow_of_exponent_le hNR hr.2.2.2.2

theorem low_high_disjoint {N : ℕ} {δ Δ x y X Y : ℝ}
    (hN : 1 < N) (hδ : 0 ≤ δ)
    (hl : truncatedSixthLowerAdmissibleRegion δ x y)
    (hh : (N : ℝ)^(1/4 : ℝ) ≤ (N : ℝ)^Y/Δ) :
    Disjoint (truncatedSixthLowerBoxPairs N Δ x y)
      (truncatedSixthLowerBoxPairs N Δ X Y) := by
  apply disjoint_left.mpr
  intro b hb hc
  have hlow := (mem_primeWindow.mp (mem_product.mp hb).2).2.2.2
  have hhigh := hh.trans (mem_primeWindow.mp (mem_product.mp hc).2).2.2.1
  have hy : y ≤ (1:ℝ)/4 := by
    have := hl.2
    unfold truncatedSixthLowerC at this
    linarith
  have hpow := rpow_le_rpow_of_exponent_le (by exact_mod_cast hN.le : (1 : ℝ) ≤ N) hy
  exact (not_lt_of_ge hhigh) (hlow.trans_le hpow)

theorem mixed_packing_actual {δ η ε : ℝ} (hδ : 0 < δ)
    (hδhi : δ ≤ 50*highEta) (hd : δ < 1/100) (hη : 0 < η) (hηhi : η ≤ 1) (hε : 0 < ε)
    (G : Finset ℝ) (hG : ∀ s ∈ G, 2 ≤ s ∧ s ≤ 5) :
    ∃ T : ℕ, 512 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N → ∀ Δ : ℝ,
      1+log (N : ℝ)^(-4 : ℝ) ≤ Δ → Δ < 1+2*log (N : ℝ)^(-4 : ℝ) →
      ∀ (I J : Finset ℕ) (x y s X Y t : ℕ → ℝ),
      (∀ i ∈ I, truncatedSixthLowerAdmissibleRegion δ (x i) (y i)) →
      (∀ i ∈ I, (N : ℝ)^truncatedSixthLowerAlpha ≤ (N : ℝ)^(x i)/Δ) →
      (∀ i ∈ I, (N : ℝ)^truncatedSixthLowerBeta ≤ (N : ℝ)^(y i)/Δ) →
      (∀ i ∈ I, s i ∈ G ∧ s i ≤ truncatedSixthLowerS δ (x i) (y i)) →
      (Set.PairwiseDisjoint (I : Set ℕ) (fun i => truncatedSixthLowerBoxPairs N Δ (x i) (y i))) →
      (∀ j ∈ J, truncatedSixthLowerRegion δ (X j) (Y j) ∧ 1/4 < Y j) →
      (∀ j ∈ J, (N : ℝ)^truncatedSixthLowerAlpha ≤ (N : ℝ)^(X j)/Δ) →
      (∀ j ∈ J, (N : ℝ)^(1/4 : ℝ) ≤ (N : ℝ)^(Y j)/Δ) →
      (∀ j ∈ J, 2 ≤ t j ∧ t j ≤ 29/10 ∧ t j ≤ truncatedSixthLowerS δ (X j) (Y j)) →
      (Set.PairwiseDisjoint (J : Set ℕ) (fun j => truncatedSixthLowerBoxPairs N Δ (X j) (Y j))) →
      let L := I.biUnion (fun i => truncatedSixthLowerBoxPairs N Δ (x i) (y i))
      let H := J.biUnion (fun j => truncatedSixthLowerBoxPairs N Δ (X j) (Y j))
      truncatedSixthLowerNormalizedMain N δ η (truncatedSixthLowerPairs N δ \ (L ∪ H)) +
        (∑ i ∈ I, (wuLowerCoefficient (s i)+wuImprovementLimit false δ (s i)-η)*
          boxTheta N ((N : ℝ)^(1/2-δ))
            (convolutionWuWindows N Δ ![(N : ℝ)^(y i),(N : ℝ)^(x i)])) +
        (∑ j ∈ J, (log (t j-1)+(1/10000)*log (2/(t j-1))-η)*
          boxTheta N ((N : ℝ)^(1/2-δ))
            (convolutionWuWindows N Δ ![(N : ℝ)^(X j),(N : ℝ)^(Y j)])) -
        ε*wuSingularSeries N*N/log N^(2 : ℕ) ≤
      (truncatedSixthMass N ((N : ℝ)^truncatedSixthLowerAlpha)
        ((N : ℝ)^truncatedSixthLowerBeta) ((N : ℝ)^truncatedSixthLowerSigma)
        ((N : ℝ)^truncatedSixthLowerLambda) : ℝ) := by
  obtain ⟨Tc,_,hc⟩ := truncatedSixthLower_normalized_masked_relative hδ hη hηhi hε
  obtain ⟨Tl,_,hl⟩ := truncatedSixthLower_finite_grid_gain hδ hd hη G hG
  obtain ⟨Th,_,hh⟩ := high_box_count hδ hδhi hη
  refine ⟨max 512 (max Tc (max Tl Th)),le_max_left _ _,?_⟩
  intro N hN he Δ hlo hhi I J x y s X Y t hlow hp hq hs hld hhigh hP hQ ht hhd L H
  have hN1 : 1 < N := by omega
  have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN1.le
  let F := fun b : ℕ × ℕ => (sieveCount N (b.1*b.2) N ((N : ℝ)^truncatedSixthLowerAlpha) : ℝ)
  have hQb : ∀ j ∈ J, (N : ℝ)^truncatedSixthLowerBeta ≤ (N : ℝ)^(Y j)/Δ := by
    intro j hj
    exact (rpow_le_rpow_of_exponent_le hNR (by norm_num [truncatedSixthLowerBeta])).trans (hQ j hj)
  have hLa : L ⊆ truncatedSixthLowerPairs N δ := by
    intro b hb
    obtain ⟨i,hi,hb⟩ := mem_biUnion.mp hb
    exact retained_box_subset hN1 (hlow i hi).1 (hp i hi) (hq i hi) hb
  have hHa : H ⊆ truncatedSixthLowerPairs N δ := by
    intro b hb
    obtain ⟨j,hj,hb⟩ := mem_biUnion.mp hb
    exact retained_box_subset hN1 (hhigh j hj).1 (hP j hj) (hQb j hj) hb
  have hLH : Disjoint L H := by
    apply disjoint_left.mpr
    intro b hb hb'
    obtain ⟨i,hi,hb⟩ := mem_biUnion.mp hb
    obtain ⟨j,hj,hb'⟩ := mem_biUnion.mp hb'
    exact disjoint_left.mp (low_high_disjoint hN1 hδ.le (hlow i hi) (hQ j hj)) hb hb'
  have hcl := hc N (by omega) he (truncatedSixthLowerPairs N δ \ (L ∪ H)) sdiff_subset
  have hls : (∑ i ∈ I, (wuLowerCoefficient (s i)+wuImprovementLimit false δ (s i)-η)*
      boxTheta N ((N : ℝ)^(1/2-δ))
        (convolutionWuWindows N Δ ![(N : ℝ)^(y i),(N : ℝ)^(x i)])) ≤ ∑ b ∈ L, F b := by
    dsimp [L]
    rw [sum_biUnion hld]
    apply sum_le_sum
    intro i hi
    have hqa := (rpow_le_rpow_of_exponent_le hNR truncatedSixthLower_parameters.2.1.le).trans (hq i hi)
    have hv := hl N (by omega) he Δ (x i) (y i) hlo hhi (hlow i hi) (hp i hi) hqa (s i) (hs i hi).1 (hs i hi).2
    have heq : (∑ b ∈ truncatedSixthLowerBoxPairs N Δ (x i) (y i), F b) =
        ∑ b ∈ primeWindow N ((N : ℝ)^(y i)/Δ) ((N : ℝ)^(y i)) ×ˢ
          primeWindow N ((N : ℝ)^(x i)/Δ) ((N : ℝ)^(x i)),
          (sieveCount N (b.1*b.2) N ((N : ℝ)^truncatedSixthLowerAlpha) : ℝ) := by
      dsimp [truncatedSixthLowerBoxPairs,F]
      rw [sum_product,sum_product,sum_comm]
      apply sum_congr rfl
      intro p _
      apply sum_congr rfl
      intro q _
      rw [mul_comm p q]
    rw [heq]
    exact hv
  have hhs : (∑ j ∈ J, (log (t j-1)+(1/10000)*log (2/(t j-1))-η)*
      boxTheta N ((N : ℝ)^(1/2-δ))
        (convolutionWuWindows N Δ ![(N : ℝ)^(X j),(N : ℝ)^(Y j)])) ≤ ∑ b ∈ H, F b := by
    dsimp [H]
    rw [sum_biUnion hhd]
    apply sum_le_sum
    intro j hj
    have hqa := (rpow_le_rpow_of_exponent_le hNR truncatedSixthLower_parameters.2.1.le).trans (hQb j hj)
    exact hh N (by omega) he Δ (X j) (Y j) hlo hhi (hhigh j hj).1 (hhigh j hj).2
      (hP j hj) hqa (t j) (ht j hj).1 (ht j hj).2.1 (ht j hj).2.2
  have htotal := truncatedSixthLower_mask_mass_le hN1 hδ (truncatedSixthLowerPairs N δ) Subset.rfl
  have heq : (∑ b ∈ truncatedSixthLowerPairs N δ, F b) =
      (∑ b ∈ truncatedSixthLowerPairs N δ \ (L ∪ H), F b) +
      (∑ b ∈ L, F b) + (∑ b ∈ H, F b) := by
    rw [add_assoc, ← sum_union hLH, ← sum_union sdiff_disjoint,
      sdiff_union_of_subset (union_subset hLa hHa)]
  change (∑ b ∈ truncatedSixthLowerPairs N δ, F b) ≤ _ at htotal
  rw [heq] at htotal
  change _ ≤ ∑ b ∈ truncatedSixthLowerPairs N δ \ (L ∪ H), F b at hcl
  linarith only [hcl,hls,hhs,htotal]

end

end HighConsumer

end

section

-- Source: HighConsumerProfile

namespace HighConsumer

open Real Set MeasureTheory QuarterTrim Wu08G6High Wu2008DoubleSieve

open scoped Classical

noncomputable section

theorem logarithm_shift_loss {s u : ℝ} (hs : 2 ≤ s) (hsu : s ≤ u) :
    log (u-1) - log (s-1) ≤ u-s := by
  have hs0 : 0 < s-1 := by linarith
  have hu0 : 0 < u-1 := by linarith
  have hl := log_le_sub_one_of_pos (div_pos hu0 hs0)
  rw [log_div hu0.ne' hs0.ne'] at hl
  have hd : (u-1)/(s-1)-1 ≤ u-s := by
    apply (sub_le_iff_le_add).mpr
    apply (div_le_iff₀ hs0).mpr
    nlinarith only [mul_nonneg (show 0 ≤ u-s by linarith) (show 0 ≤ s-2 by linarith)]
  exact hl.trans hd

theorem correction_antitone {s u : ℝ} (hs : 1 < s) (hsu : s ≤ u) :
    PositiveH.lowerCorrection u ≤ PositiveH.lowerCorrection s := by
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 1/20000)
  apply log_le_log (div_pos (by norm_num) (by linarith))
  exact div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)

theorem original_high_parameters {x y : ℝ} (h : (x,y) ∈ highDomain) :
    2 ≤ u x y ∧ u x y ≤ 29/10 := by
  have hr : truncatedSixthLowerRegion 0 x y := by
    obtain ⟨⟨ha,hb,hc,hd⟩,hy⟩ := h
    refine ⟨ha,hb,hc,?_,?_⟩
    · change y ≤ 1/2-3*alpha
      linarith
    · change x+y ≤ 1/2-0-2*alpha
      linarith
  simpa only [source_parameter_exact,zero_div,sub_zero] using high_source_bounds (δ := 0) le_rfl hr h.2

def highGainKernel (v : ℝ × ℝ) : ℝ :=
  highDomain.indicator (fun v => PositiveH.lowerCorrection (u v.1 v.2) /
    (v.1*v.2*(1/2-v.1-v.2))) v

def highGain : ℝ := 4 * ∫ v : ℝ × ℝ, highGainKernel v

private theorem wu1990_correction_continuousOn : ContinuousOn
    (fun v : ℝ × ℝ => PositiveH.lowerCorrection (u v.1 v.2)/
      (v.1*v.2*(1/2-v.1-v.2)))
    (Icc alpha (1/4-2*alpha) ×ˢ Icc (1/4) (1/2-3*alpha)) := by
  apply ContinuousOn.div
  · apply ContinuousOn.const_mul
    apply ContinuousOn.log
    · apply ContinuousOn.div continuousOn_const
      · exact ((continuous_const.sub continuous_fst).sub continuous_snd).div_const alpha |>.sub continuous_const |>.continuousOn
      · intro v hv
        apply ne_of_gt
        dsimp [u]
        apply sub_pos.mpr
        apply (lt_div_iff₀ alpha_pos).mpr
        have hx := hv.1.2
        have hy := hv.2.2
        have hbound : v.1 ≤ (527 : ℝ) / 5308 := by
          have he : (1:ℝ)/4-2*alpha = 527/5308 := by norm_num [alpha]
          exact he ▸ hx
        have hbound' : v.2 ≤ (727 : ℝ) / 2654 := by
          have he : (1:ℝ)/2-3*alpha = 727/2654 := by norm_num [alpha]
          exact he ▸ hy
        have hpositive : 1 * alpha < (1 / 2 : ℝ) - v.1 - v.2 := by
          unfold alpha
          linarith only [hbound, hbound']
        exact hpositive
    · intro v hv
      have hu : 0 < u v.1 v.2-1 := by
        dsimp [u]
        apply sub_pos.mpr
        apply (lt_div_iff₀ alpha_pos).mpr
        have hx := hv.1.2
        have hy := hv.2.2
        norm_num [alpha] at hx hy ⊢
        linarith
      exact (div_pos (by norm_num) hu).ne'
  · exact ((continuous_fst.mul continuous_snd).mul ((continuous_const.sub continuous_fst).sub continuous_snd)).continuousOn
  · intro v hv
    have hx := alpha_pos.trans_le hv.1.1
    have hy : 0 < v.2 := lt_of_lt_of_le (by norm_num) hv.2.1
    have hz : 0 < 1/2-v.1-v.2 := by
      have hxx := hv.1.2
      have hyy := hv.2.2
      norm_num [alpha] at hxx hyy ⊢
      linarith
    exact (mul_pos (mul_pos hx hy) hz).ne'

theorem highGain_integrable : Integrable highGainKernel := by
  have hsub : highDomain ⊆ Icc alpha (1/4-2*alpha) ×ˢ Icc (1/4) (1/2-3*alpha) := by
    intro v hv
    obtain ⟨hx,hy⟩ := (high_iff v.1 v.2).mp hv
    exact ⟨hx,hy.1.le,by linarith [hy.2,hx.1]⟩
  apply (integrable_indicator_iff high_measurable).mpr
  exact (wu1990_correction_continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set hsub

end

end HighConsumer

end

section

-- Source: W15HighB

namespace WuTarget.W15

open Real Set MeasureTheory QuarterTrim Wu08G6High Wu2008DoubleSieve

open scoped Classical

noncomputable section

def highDensityFloor : ℝ :=
  (546 / (1327 * 20000)) / (alpha * (1/4 - 2*alpha) / 2)

def highFloor : ℝ := 2 * highDensityFloor * (1/4 - 3*alpha)^2

theorem high_parameter_upper {x y : ℝ} (h : (x,y) ∈ highDomain) :
    u x y ≤ 927/400 := by
  have hx := ((high_iff x y).mp h).1.1
  have hy := ((high_iff x y).mp h).2.1
  norm_num [u, alpha] at hx ⊢
  linarith

theorem high_denominator_upper {x y : ℝ} (h : (x,y) ∈ highDomain) :
    x*y*(1/2-x-y) ≤ alpha * (1/4-2*alpha) / 2 := by
  obtain ⟨hx,hy⟩ := (high_iff x y).mp h
  have hx0 : 0 ≤ x := alpha_pos.le.trans hx.1
  have hfirst : y*(1/2-x-y) ≤ (1/4)*(1/4-x) := by
    nlinarith only [mul_nonneg (by linarith [hy.1] : 0 ≤ y-1/4)
      (by linarith [hy.1] : 0 ≤ x+y-1/4)]
  have hsecond : x*(1/4-x) ≤ (1/4-2*alpha)*(2*alpha) := by
    have hb : 0 ≤ 1/4-(1/4-2*alpha)-x := by
      norm_num [alpha] at hx ⊢
      linarith [hx.2]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hx.2) hb]
  nlinarith only [mul_le_mul_of_nonneg_left hfirst hx0, hsecond]

theorem high_correction_lower {x y : ℝ} (h : (x,y) ∈ highDomain) :
    546 / (1327 * 20000) ≤ PositiveH.lowerCorrection (u x y) := by
  have hu := (HighConsumer.original_high_parameters h).1
  have hm := HighConsumer.correction_antitone (by linarith : 1 < u x y)
    (high_parameter_upper h)
  have hl := HighSixPhase5.log_lower (by norm_num : (1 : ℝ) ≤ 800/527)
  norm_num [PositiveH.lowerCorrection] at hm hl ⊢
  linarith only [hm,hl]

theorem high_kernel_lower (v : ℝ × ℝ) :
    highDomain.indicator (fun _ => highDensityFloor) v ≤ HighConsumer.highGainKernel v := by
  by_cases hv : v ∈ highDomain
  · rw [indicator_of_mem hv, HighConsumer.highGainKernel, indicator_of_mem hv]
    have hd := (published_denominator hv.1).1
    apply le_trans _ (div_le_div_of_nonneg_right (high_correction_lower hv) hd.le)
    exact div_le_div_of_nonneg_left (by norm_num) hd (high_denominator_upper hv)
  · simp only [indicator_of_notMem hv, HighConsumer.highGainKernel]
    exact le_rfl

theorem high_constant_integrable (c : ℝ) :
    Integrable (highDomain.indicator (fun _ => c)) := by
  have hsub : highDomain ⊆
      Icc alpha (1/4-2*alpha) ×ˢ Icc (1/4) (1/2-3*alpha) := by
    intro v hv
    obtain ⟨hx,hy⟩ := (high_iff v.1 v.2).mp hv
    exact ⟨hx,hy.1.le,by linarith [hy.2,hx.1]⟩
  apply (integrable_indicator_iff high_measurable).mpr
  exact (continuousOn_const.integrableOn_compact
    (isCompact_Icc.prod isCompact_Icc)).mono_set hsub

theorem high_constant_integral (c : ℝ) :
    (∫ v : ℝ × ℝ, highDomain.indicator (fun _ => c) v) =
      c * (1/4-3*alpha)^2 / 2 := by
  rw [show (∫ v : ℝ × ℝ, highDomain.indicator (fun _ => c) v) =
      ∫ x, ∫ y, highDomain.indicator (fun _ => c) (x,y) from
    integral_prod _ (high_constant_integrable c)]
  have hs : Function.support (fun x => ∫ y, highDomain.indicator (fun _ => c) (x,y)) ⊆
      Icc alpha (1/4-2*alpha) := by
    intro x hx
    by_contra hn
    apply hx
    have he : (fun y => highDomain.indicator (fun _ => c) (x,y)) = 0 := by
      funext y
      exact indicator_of_notMem (fun hv => hn ((high_iff x y).mp hv).1) _
    change (∫ y, highDomain.indicator (fun _ => c) (x,y)) = 0
    rw [he]
    simp
  rw [truncatedSixthMass_integral_eq_interval high_x_bounds hs]
  have he : (∫ x in alpha..(1/4-2*alpha),
      ∫ y, highDomain.indicator (fun _ => c) (x,y)) =
      ∫ x in alpha..(1/4-2*alpha), ((1/4-2*alpha)-x)*c := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le high_x_bounds] at hx
    have hf : (fun y => highDomain.indicator (fun _ => c) (x,y)) =
        (Ioc (1/4) (1/2-2*alpha-x)).indicator (fun _ => c) := by
      funext y
      simp only [indicator, high_iff, hx, true_and]
    change (∫ y, highDomain.indicator (fun _ => c) (x,y)) = ((1/4-2*alpha)-x)*c
    rw [hf, integral_indicator measurableSet_Ioc,
      ← intervalIntegral.integral_of_le (by linarith [hx.2]),
      intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [he]
  have hd (x : ℝ) : HasDerivAt
      (fun t : ℝ => ((1/4-2*alpha)*t-t^2/2)*c) (((1/4-2*alpha)-x)*c) x := by
    convert (((hasDerivAt_id x).const_mul (1/4-2*alpha)).sub
      (((hasDerivAt_id x).pow 2).div_const 2)).mul_const c using 1 <;>
      first | rfl | (dsimp; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    ((by fun_prop : Continuous (fun x : ℝ => ((1/4-2*alpha)-x)*c)).intervalIntegrable _ _)]
  ring

theorem highGain_lower : highFloor ≤ HighConsumer.highGain := by
  have h := integral_mono (high_constant_integrable highDensityFloor)
    HighConsumer.highGain_integrable high_kernel_lower
  rw [high_constant_integral] at h
  unfold highFloor HighConsumer.highGain
  linarith only [h]

end

end WuTarget.W15

end

section

-- Source: W15Budget

namespace WuTarget.W15

open Real QuarterTrim Wu2008DoubleSieve

noncomputable section

def psiFloor : ℝ :=
  (3629895479136046171/1363514967405501300000) *
    ((HighSix.right-HighSix.left)/(HighSix.left*(1/2-HighSix.left)))

def independentFloor : ℝ := 4*psiFloor + 4*(285/1000000) + highFloor

theorem rawPsi_lower : psiFloor ≤ Phase20.rawPsi := by
  have h := mul_le_mul HighSixPhase5.psi_lower PsiG18Strength.prime_integral_bounds.1
    (by norm_num [HighSix.left,HighSix.right]) HighSixPhase5.psi_positive.le
  simpa only [psiFloor, Phase20.rawPsi, HighSix.s, HighSix.S] using h

theorem g18_lower : (285/1000000 : ℝ) < Phase18.g18 :=
  PsiG18Strength.g18_bounds.1

theorem psiFloor_exact :
    psiFloor = (4816871300813533268917/14304635523051114138300000 : ℝ) := by
  norm_num [psiFloor, HighSix.left, HighSix.right]

theorem highFloor_exact : highFloor = (4403217/699329000000 : ℝ) := by
  norm_num [highFloor, highDensityFloor, alpha]

theorem independentFloor_exact :
    independentFloor =
      (14671443843245999147312340283/5884497915117536823072471000000 : ℝ) := by
  norm_num [independentFloor, psiFloor_exact, highFloor_exact]

theorem independentFloor_rounded : (2493/1000000 : ℝ) < independentFloor := by
  rw [independentFloor_exact]
  norm_num

theorem independent_lower :
    independentFloor < 4*Phase20.rawPsi + 4*Phase18.g18 + HighConsumer.highGain := by
  unfold independentFloor
  linarith only [rawPsi_lower, g18_lower, highGain_lower]

theorem independent_rational :
    (2493/1000000 : ℝ) < 4*Phase20.rawPsi + 4*Phase18.g18 + HighConsumer.highGain :=
  independentFloor_rounded.trans independent_lower

end

end WuTarget.W15

end

section

-- Source: FirstFeedbackCells

namespace FirstFeedbackIntegrals

open Wu2008DoubleSieve NodeExtension ActualNineFeedback Real Set MeasureTheory

open scoped Interval BigOperators

noncomputable section

def cellLeft (a : ℝ) (k : Fin 9) : ℝ := if k.val=0 then a else upperLeft k

theorem cell_bounds {a : ℝ} (ha : 1≤a) (ha2 : a≤upperNode 0) (k : Fin 9) :
    a≤cellLeft a k ∧ cellLeft a k≤upperNode k ∧ upperNode k≤3 ∧
      upperLeft k≤cellLeft a k := by
  have hk0 : (0:ℝ)≤k.val := Nat.cast_nonneg _
  have hk8 : (k.val:ℝ)≤8 := by exact_mod_cast (show k.val≤8 by omega)
  by_cases hk : k.val=0
  · have hke : k=(0:Fin 9) := Fin.ext hk
    subst k
    norm_num [cellLeft,upperLeft,upperNode] at ha2 ⊢
    exact ⟨ha2,ha⟩
  · have hk1 : (1:ℝ)≤k.val := by exact_mod_cast (show 1≤k.val by omega)
    simp only [cellLeft,upperLeft,ite_eq_right hk,upperNode] at *
    norm_num at ha2
    constructor
    · linarith
    constructor
    · linarith
    exact ⟨by linarith,le_rfl⟩

theorem profile_cell_integral (z : Fin 9 → ℝ) (w : ℝ → ℝ) {a : ℝ}
    (ha : 1≤a) (ha2 : a≤upperNode 0) (k : Fin 9) :
    (∫ t in cellLeft a k..upperNode k, nineProfile z t*w t)=
      z k*(∫ t in cellLeft a k..upperNode k,w t) := by
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr_uIoo
  intro t ht
  rw [uIoo_of_le (cell_bounds ha ha2 k).2.1] at ht
  dsimp only
  rw [nineProfile_cell z (i := k)
    ⟨lt_of_le_of_lt (cell_bounds ha ha2 k).2.2.2 ht.1,ht.2.le⟩]

theorem profile_integral_cells (z : Fin 9 → ℝ) {w : ℝ → ℝ} {a : ℝ}
    (ha : 1≤a) (ha2 : a≤upperNode 0) (hw : ContinuousOn w (uIcc a 3)) :
    (∫ t in a..3,nineProfile z t*w t)=
      ∑ k : Fin 9,z k*(∫ t in cellLeft a k..upperNode k,w t) := by
  have ha3 : a≤3 := ha2.trans (upperNode_bounds 0).2
  have hi := (profile_subinterval (nineProfile_integrable z) ha ha3).mul_continuousOn hw
  let x : ℕ → ℝ := fun n => if n=0 then a else (21+(n:ℝ))/10
  have hx (k : Fin 9) : x k.val=cellLeft a k ∧ x (k.val+1)=upperNode k := by
    constructor
    · simp only [x,cellLeft,upperLeft]
      split_ifs <;> rfl
    · simp [x,upperNode,Nat.cast_add]
      ring
  have hic (k : ℕ) (hk : k<9) :
      IntervalIntegrable (fun t => nineProfile z t*w t) volume (x k) (x (k+1)) := by
    have h := cell_bounds ha ha2 (⟨k,hk⟩ : Fin 9)
    rw [(hx ⟨k,hk⟩).1,(hx ⟨k,hk⟩).2]
    apply hi.mono_set
    rw [uIcc_of_le h.2.1,uIcc_of_le ha3]
    exact Icc_subset_Icc h.1 h.2.2.1
  have ht := intervalIntegral.sum_integral_adjacent_intervals hic
  have hsum : (∑ k : Fin 9,∫ t in x k.val..x (k.val+1),nineProfile z t*w t)=
      ∫ t in a..3,nineProfile z t*w t := by
    rw [Fin.sum_univ_eq_sum_range (fun k => ∫ t in x k..x (k+1),nineProfile z t*w t) 9]
    norm_num [x] at ht ⊢
    exact ht
  rw [← hsum]
  apply Finset.sum_congr rfl
  intro k _
  rw [(hx k).1,(hx k).2]
  exact profile_cell_integral z w ha ha2 k

end

end FirstFeedbackIntegrals

end

section

-- Source: FiniteEndpointCells

namespace FiniteEndpointPayment

open Wu2008DoubleSieve NodeExtension ActualNineFeedback Real Set MeasureTheory

open scoped Interval BigOperators

noncomputable section

def clip (a b x : ℝ) : ℝ := min b (max a x)

def left (a b : ℝ) (k : Fin 9) : ℝ := clip a b (upperLeft k)

def right (a b : ℝ) (k : Fin 9) : ℝ := clip a b (upperNode k)

end

end FiniteEndpointPayment

end

section

-- Source: FiniteEndpointE

namespace FiniteEndpointPayment

open Wu2008DoubleSieve NodeExtension ActualNineFeedback Real Set MeasureTheory

open FirstFeedbackIntegrals

open scoped Interval BigOperators

noncomputable section

def tail (z : Fin 9 → ℝ) (a : ℝ) : ℝ :=
  ∑ k : Fin 9,z k*log (right a 3 k/left a 3 k)

end

end FiniteEndpointPayment

end

section

-- Source: FiniteEndpointPrimitive

namespace FiniteEndpointPayment

open Wu2008DoubleSieve Real SharpLogRecurrence Set MeasureTheory

open scoped Interval

noncomputable section

def pa (q v : ℝ) : ℝ := 8/3-4*v/q+2*v^2/q^2-2*v^3/(3*q^3)

def pb (q v : ℝ) : ℝ := 4*v/q-2*v^2/q^2+2*v^3/(3*q^3)

def pc (q v : ℝ) : ℝ := -2*v^2/q+2*v^3/(3*q^2)

def pd (q v : ℝ) : ℝ := 2*v^3/(3*q)

def primitive (q v t : ℝ) : ℝ :=
  pa q v*log t+pb q v*log (t+q)-pc q v/(t+q)-pd q v/(2*(t+q)^2)

def rationalKernel (q v t : ℝ) : ℝ :=
  (2*(1-v/(t+q))+2/3*(1-v/(t+q))^3)/t

end

end FiniteEndpointPayment

end

section

-- Source: FiniteEndpointJ

namespace FiniteEndpointPayment

open Wu2008DoubleSieve NodeExtension ActualNineFeedback Real Set MeasureTheory

open SharpLogRecurrence CoupledIntegralRecovery

open scoped Interval BigOperators

noncomputable section

def jKernel (S A u : ℝ) : ℝ :=
  rationalKernel (1+A) (2*A) u-rationalKernel (-(2*S-A-1)) (-2*(S-A)) u

def jPrimitive (S A u : ℝ) : ℝ :=
  primitive (1+A) (2*A) u-primitive (-(2*S-A-1)) (-2*(S-A)) u

def j (z : Fin 9 → ℝ) (s S : ℝ) : ℝ :=
  (aProfile (nineProfile z)+tail z (S-2))*log ((S-1)/(s-1))+
    ∑ k : Fin 9,z k*(jPrimitive S (jStart s S) (right (jStart s S-1) (S-2) k)-
      jPrimitive S (jStart s S) (left (jStart s S-1) (S-2) k))

end

end FiniteEndpointPayment

end

section

-- Source: OriginalSigmaKernelPayment

namespace OriginalProfileSigmaPayment

open Real Set MeasureTheory NodeExtension

open scoped Interval BigOperators

noncomputable section

def sigmaFloor (t : ℝ) : ℝ := (t-1)^2/(2*(t+1)*(t+2))

def sigmaWeight (t : ℝ) : ℝ := (t-1)^2/(2*t*(t+1)*(t+2))

end

end OriginalProfileSigmaPayment

end

section

-- Source: W14FifthGainV3

noncomputable section

open Real Set MeasureTheory Wu2008DoubleSieve

open SharpMassBalance

namespace WuTarget.W14

def fifthSeed : ℝ := (11/2-FifthClassicalShape.q)^3/70875

def fifthDenominator : ℝ := b^2*(1/2-2*b)

def fifthGainLower : ℝ := 2*(b-a)^2*fifthSeed/fifthDenominator

theorem fifth_seed_nonneg : 0 ≤ fifthSeed := by
  norm_num [fifthSeed, FifthClassicalShape.q, a, truncatedSixthLowerAlpha]

theorem fifth_profile_lower {v : ℝ × ℝ} (hv : v ∈ fifthPairRegion) :
    fifthSeed ≤ PositiveCoreResume.fifthProfile v := by
  have hq := (FifthActualIntegralRecovery.parameter_range hv.1 hv.2.1 hv.2.2).2
  have hm : max 4 (truncatedSixthLowerS 0 v.1 v.2) ≤ FifthClassicalShape.q :=
    max_le (by norm_num [FifthClassicalShape.q, a, truncatedSixthLowerAlpha]) hq
  have hp := pow_le_pow_left₀
    (by norm_num [FifthClassicalShape.q, a, truncatedSixthLowerAlpha] :
      (0 : ℝ) ≤ 11/2-FifthClassicalShape.q)
    (show 11/2-FifthClassicalShape.q ≤
      11/2-max 4 (truncatedSixthLowerS 0 v.1 v.2) by linarith only [hm]) 3
  exact div_le_div_of_nonneg_right hp (by norm_num)

theorem fifth_denominator_upper {v : ℝ × ℝ} (hv : v ∈ fifthPairRegion) :
    v.1*v.2*(truncatedSixthLowerC 0-v.1-v.2) ≤ fifthDenominator := by
  have hb := fifthPair_region_bounds (δ := 0) le_rfl (by norm_num) hv
  have h := ClassicalPositiveBounds.denominator_box hb.1.le hb.2.1.le
    (hv.2.1.trans hv.2.2) hv.2.2
    (show b+2*b ≤ 1/2 by norm_num [b, truncatedSixthLowerBeta]) le_rfl
  simp only [fifthDenominator, truncatedSixthLowerC, sub_zero]
  calc
    _ ≤ b*b*(1/2-b-b) := h
    _ = b^2*(1/2-2*b) := by ring

theorem fifth_gain_lower : fifthGainLower ≤ PositiveCoreResume.fifthGain := by
  have hi : Integrable (fifthPairRegion.indicator
      (fun _ : ℝ × ℝ => fifthSeed/fifthDenominator)) :=
    (integrableOn_const fifthPair_region_compact.measure_lt_top.ne).integrable_indicator
      fifthPair_region_compact.measurableSet
  have hm := integral_mono hi PositiveCoreResume.minorant_integrable (fun v => by
    by_cases hv : v ∈ fifthPairRegion
    · rw [indicator_of_mem hv, PositiveCoreResume.fifthMinorant, indicator_of_mem hv]
      have hb := fifthPair_region_bounds (δ := 0) le_rfl (by norm_num) hv
      have hd : 0 < v.1*v.2*(truncatedSixthLowerC 0-v.1-v.2) :=
        mul_pos (mul_pos hb.1 hb.2.1)
          (by linarith [hb.2.2.1, truncatedSixthLower_parameters.1])
      exact (div_le_div_of_nonneg_left fifth_seed_nonneg hd
        (fifth_denominator_upper hv)).trans
        (div_le_div_of_nonneg_right (fifth_profile_lower hv) hd.le)
    · simp [PositiveCoreResume.fifthMinorant, hv])
  rw [fifthH_triangle_constant] at hm
  unfold fifthGainLower PositiveCoreResume.fifthGain
  calc
    _ = 4*(fifthSeed/fifthDenominator*
        (truncatedSixthLowerBeta-truncatedSixthLowerAlpha)^2/2) := by
      dsimp only [a, b]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hm (by norm_num)

theorem fifth_gain_lower_exact :
    fifthGainLower = 134930927046659/13229419344750000000 := by
  norm_num [fifthGainLower, fifthSeed, fifthDenominator, FifthClassicalShape.q,
    a, b, truncatedSixthLowerAlpha, truncatedSixthLowerBeta]

end WuTarget.W14

end

end

section

-- Source: W12WeightedDebit

noncomputable section

open Real Wu2008DoubleSieve

open scoped Interval

namespace WuTarget.W12

def weightedDebit : ℝ :=
  2 * Wu08TerminalAlignment.seventhMain +
    Wu08TerminalAlignment.eighthMain + Wu08TerminalAlignment.ninthMain

theorem weightedDebit_eq_J :
    weightedDebit = JFourRemainingMagnitude.actualJ -
      8 * (U8CanonicalMother.L - U8CanonicalMother.I) := by
  unfold weightedDebit Wu08TerminalAlignment.seventhMain
    Wu08TerminalAlignment.eighthMain Wu08TerminalAlignment.ninthMain
    JFourRemainingMagnitude.actualJ
  ring

def analyticUpper : ℝ :=
  (3/5) * JJointEnvelope.upperMass +
    (2/5) * JFourRemainingMagnitude.jLowerReal -
    8 * (U8CanonicalMother.L - U8CanonicalMother.I)

def rationalJUpper : ℝ :=
  UnroundedPayments.weightedJUpper -
    SignedTotalCorrelation.jTwo * (SharpLogRecurrence.upperLog 2 -
      (JointLogTotalComparison.V (4/3) + JointLogTotalComparison.V (3/2))) -
    JointJLossStrength.fixedRecovery - 4 * JJointPayment.gain

def rationalUpper : ℝ := rationalJUpper - 4 * U8ActualThreshold.gainLower

theorem weightedDebit_le_analyticUpper : weightedDebit ≤ analyticUpper := by
  rw [weightedDebit_eq_J]
  exact sub_le_sub_right JJointEnvelope.complete_mixture _

theorem mixture_le_rationalJUpper :
    (3/5) * JJointEnvelope.upperMass +
      (2/5) * JFourRemainingMagnitude.jLowerReal ≤ rationalJUpper := by
  have hp : JJointPayment.gain ≤
      (JJointEnvelope.newJLower - JointJLossStrength.fixedRecovery)/4 := by
    rw [JJointEnvelope.gain_packet_identity]
    exact JJointPayment.lower_payment
  have hlog : log 2 ≤
      JointLogTotalComparison.V (4/3) + JointLogTotalComparison.V (3/2) := by
    rw [GlobalSignedActualComparison.log_two]
    exact add_le_add
      (JointLogTotalComparison.log_le_V (by norm_num : (1 : ℝ) ≤ 4/3))
      (JointLogTotalComparison.log_le_V (by norm_num : (1 : ℝ) ≤ 3/2))
  have hj : 0 ≤ SignedTotalCorrelation.jTwo := by
    norm_num [SignedTotalCorrelation.jTwo, SharpJBalance.ninthA,
      SharpJBalance.s, SeventhEighth.sigma, SeventhEighth.alpha]
  have hpay := mul_le_mul_of_nonneg_left hlog hj
  unfold JJointEnvelope.newJLower SignedTotalCorrelation.d2
    SignedTotalCorrelation.e2 at hp
  unfold rationalJUpper
  linarith only [hp, hpay]

theorem analyticUpper_le_rationalUpper : analyticUpper ≤ rationalUpper := by
  have hj := mixture_le_rationalJUpper
  have hs := U8ActualThreshold.exact_weight_gain_bounds.1
  unfold analyticUpper rationalUpper
  linarith only [hj, hs]

end WuTarget.W12

end

end

section

-- Source: W12RationalPayment

noncomputable section

open Wu2008DoubleSieve

namespace WuTarget.W12

def paymentEndpoint : ℝ :=
  UnroundedPayments.weightedJUpper -
    SignedTotalCorrelation.jTwo * (SharpLogRecurrence.upperLog 2 -
      (JointLogTotalComparison.V (4/3) + JointLogTotalComparison.V (3/2))) -
    JointJLossStrength.fixedRecovery -
    4 * (2639/1000000) - 4 * U8ActualThreshold.gainLower

theorem rationalUpper_lt_paymentEndpoint : rationalUpper < paymentEndpoint := by
  have hg := JJointPayment.gain_bounds.1
  unfold rationalUpper rationalJUpper paymentEndpoint
  linarith only [hg]

theorem paymentEndpoint_exact : paymentEndpoint =
    (86206188551737982192947084628927108867054131274783231387631573486194410386523346017995658020008875411242056978453 /
      7290191673927056469150900117984060996314540999119243133694141128123071337756211785149931744997097068391183875000 : ℝ) := by
  unfold paymentEndpoint
  rw [U8ActualThreshold.gainLower_exact]
  norm_num [UnroundedPayments.weightedJUpper, UnroundedPayments.j7Upper,
    UnroundedPayments.j8Upper, UnroundedPayments.j9Upper,
    SignedTotalCorrelation.jTwo, JointJLossStrength.fixedRecovery,
    JointJLossStrength.massPayment, SharpJBalance.ninthA, SharpJBalance.s,
    SharpJBalance.b, SeventhEighth.sigma, SeventhEighth.alpha, ninthProfileK2,
    SharpLogRecurrence.upperLog, SharpLogRecurrence.lowerLog,
    JointLogTotalComparison.V]

def debitCeiling : ℝ := 11824956/1000000

theorem paymentEndpoint_lt_debitCeiling : paymentEndpoint < debitCeiling := by
  rw [paymentEndpoint_exact]
  norm_num [debitCeiling]

theorem rationalUpper_lt_debitCeiling : rationalUpper < debitCeiling :=
  rationalUpper_lt_paymentEndpoint.trans paymentEndpoint_lt_debitCeiling

end WuTarget.W12

end

end

section

-- Source: HighConsumerMother

namespace HighConsumer

open Finset Real Wu2008DoubleSieve HighTheta HighBoxRecovery

open PositiveTwoPayment PositiveCoreResume PositiveSecondPayment

open scoped Classical

noncomputable section

def PackingGeometry (N : ℕ) (δ Δ : ℝ) (I J : Finset ℕ)
    (x y s X Y t : ℕ → ℝ) (G : Finset ℝ) : Prop :=
  (∀ i ∈ I, truncatedSixthLowerAdmissibleRegion δ (x i) (y i)) ∧
  (∀ i ∈ I, (N : ℝ)^truncatedSixthLowerAlpha ≤ (N : ℝ)^(x i)/Δ) ∧
  (∀ i ∈ I, (N : ℝ)^truncatedSixthLowerBeta ≤ (N : ℝ)^(y i)/Δ) ∧
  (∀ i ∈ I, s i ∈ G ∧ s i ≤ truncatedSixthLowerS δ (x i) (y i)) ∧
  (Set.PairwiseDisjoint (I : Set ℕ) (fun i => truncatedSixthLowerBoxPairs N Δ (x i) (y i))) ∧
  (∀ j ∈ J, truncatedSixthLowerRegion δ (X j) (Y j) ∧ 1/4 < Y j) ∧
  (∀ j ∈ J, (N : ℝ)^truncatedSixthLowerAlpha ≤ (N : ℝ)^(X j)/Δ) ∧
  (∀ j ∈ J, (N : ℝ)^(1/4 : ℝ) ≤ (N : ℝ)^(Y j)/Δ) ∧
  (∀ j ∈ J, 2 ≤ t j ∧ t j ≤ 29/10 ∧ t j ≤ truncatedSixthLowerS δ (X j) (Y j)) ∧
  (Set.PairwiseDisjoint (J : Set ℕ) (fun j => truncatedSixthLowerBoxPairs N Δ (X j) (Y j)))

def mixedMain (N : ℕ) (δ Δ η : ℝ) (I J : Finset ℕ) (x y s X Y t : ℕ → ℝ) : ℝ :=
  let L := I.biUnion (fun i => truncatedSixthLowerBoxPairs N Δ (x i) (y i))
  let H := J.biUnion (fun j => truncatedSixthLowerBoxPairs N Δ (X j) (Y j))
  truncatedSixthLowerNormalizedMain N δ η (truncatedSixthLowerPairs N δ \ (L ∪ H)) +
    (∑ i ∈ I, (wuLowerCoefficient (s i)+wuImprovementLimit false δ (s i)-η)*
      boxTheta N ((N : ℝ)^(1/2-δ))
        (convolutionWuWindows N Δ ![(N : ℝ)^(y i),(N : ℝ)^(x i)])) +
    (∑ j ∈ J, (log (t j-1)+(1/10000)*log (2/(t j-1))-η)*
      boxTheta N ((N : ℝ)^(1/2-δ))
        (convolutionWuWindows N Δ ![(N : ℝ)^(X j),(N : ℝ)^(Y j)]))

theorem mixed_count {δ η ε : ℝ} (hδ : 0 < δ) (hδhi : δ ≤ 50*highEta)
    (hd : δ < 1/100) (hη : 0 < η) (hηhi : η ≤ 1) (hε : 0 < ε)
    (G : Finset ℝ) (hG : ∀ s ∈ G, 2 ≤ s ∧ s ≤ 5) :
    ∃ T : ℕ, 512 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N → ∀ Δ : ℝ,
      1+log (N : ℝ)^(-4 : ℝ) ≤ Δ → Δ < 1+2*log (N : ℝ)^(-4 : ℝ) →
      ∀ (I J : Finset ℕ) (x y s X Y t : ℕ → ℝ),
      PackingGeometry N δ Δ I J x y s X Y t G →
      mixedMain N δ Δ η I J x y s X Y t - ε*U8CanonicalMother.M N ≤ SixthSlotCore.sixth N := by
  obtain ⟨T,hT,hcount⟩ := mixed_packing_actual hδ hδhi hd hη hηhi hε G hG
  refine ⟨T,hT,?_⟩
  intro N hN he Δ hlo hhi I J x y s X Y t hg
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩ := hg
  simpa only [mixedMain,U8CanonicalMother.M,SixthSlotCore.sixth,mul_div_assoc,mul_assoc] using
    hcount N hN he Δ hlo hhi I J x y s X Y t h1 h2 h3 h4 h5 h6 h7 h8 h9 h10

theorem signed_mixed {δ η ε σ : ℝ} (pair : Wu08FourMother.PairUpper σ)
    (hδ : 0 < δ) (hδhi : δ ≤ 50*highEta) (hd : δ < 1/100)
    (hη : 0 < η) (hηhi : η ≤ 1) (hε : 0 < ε)
    (G : Finset ℝ) (hG : ∀ s ∈ G, 2 ≤ s ∧ s ≤ 5) :
    ∃ T : ℕ, 512 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N → ∀ Δ : ℝ,
      1+log (N : ℝ)^(-4 : ℝ) ≤ Δ → Δ < 1+2*log (N : ℝ)^(-4 : ℝ) →
      ∀ (I J : Finset ℕ) (x y s X Y t : ℕ → ℝ),
      PackingGeometry N δ Δ I J x y s X Y t G →
      (FullLogMother.psiCoefficient δ-truncatedSixthLowerF6lin-FullSourceLog.GammaLog6+
        increment secondGain fifthGain+Wu08FourMother.restoredDebit+8*U8CanonicalMother.L-
        8*U8CanonicalMother.I-σ-ε)*U8CanonicalMother.M N+
        mixedMain N δ Δ η I J x y s X Y t ≤
      4*((MathlibNt.Wu2008DoubleSieve.wuPrimeComplements N).card : ℝ) := by
  have heps : 0 < ε/3 := by positivity
  obtain ⟨Tr,_,hr⟩ := Wu08FourMother.ordinary_rebuilt pair hδ hd.le heps
  obtain ⟨T6,_,h6⟩ := mixed_count hδ hδhi hd hη hηhi heps G hG
  obtain ⟨Ts,hs⟩ := OriginalU8.Weighted.physicalSmall_original_integral (ε/3) heps
  refine ⟨max 512 (max Tr (max T6 Ts)),le_max_left _ _,?_⟩
  intro N hN he Δ hlo hhi I J x y s X Y t hg
  have hrN := hr N (by omega) he
  have h6N := h6 N (by omega) he Δ hlo hhi I J x y s X Y t hg
  have hsN := hs N (by omega) he
  have hnorm := U8CanonicalMother.scale_eq_liu (show 0 < N by omega)
  rw [← U8CanonicalMother.small_eq_physicalSmall] at hsN
  have hsM : ((U8MotherInsertion.small N).card : ℝ) ≤
      (8*U8CanonicalMother.I+ε/3)*U8CanonicalMother.M N := by
    rw [hnorm]
    convert hsN using 1
    ring
  unfold SixthSlotCore.remainderCoefficient at hrN
  rw [← U8CanonicalMother.L_eq_oldSmallIntegral] at hrN
  dsimp [U8CanonicalMother.M] at hsM h6N ⊢
  ring_nf at hrN h6N hsM ⊢
  linarith only [hrN,h6N,hsM]

end

end HighConsumer

end

section

-- Source: MixedSixthGrid

namespace MixedSixth

open Finset Real Wu2008DoubleSieve

open scoped Classical

noncomputable section

def coarse (i : ℕ) : ℕ × ℕ := Nat.unpair i

def loX (n i : ℕ) : ℝ := truncatedSixthClosureLo n (coarse i).1

def hiX (n i : ℕ) : ℝ := truncatedSixthClosureHi n (coarse i).1

def loY (n i : ℕ) : ℝ := truncatedSixthClosureLo n (coarse i).2

def hiY (n i : ℕ) : ℝ := truncatedSixthClosureHi n (coarse i).2

def lowCells (δ : ℝ) (n : ℕ) : Finset ℕ :=
  (truncatedSixthClosureInner true δ n).image (fun j => Nat.pair j.1 j.2)

def highCells (δ : ℝ) (n : ℕ) : Finset ℕ :=
  ((truncatedSixthClosureCells n).filter (fun j =>
    truncatedSixthLowerAlpha ≤ truncatedSixthClosureLo n j.1 ∧
    (1:ℝ)/4 ≤ truncatedSixthClosureLo n j.2 ∧
    truncatedSixthLowerRegion δ (truncatedSixthClosureHi n j.1)
      (truncatedSixthClosureHi n j.2))).image (fun j => Nat.pair j.1 j.2)

def fineCells (N n i : ℕ) : Finset ℕ :=
  (truncatedSixthMassPacking N (loX n i) (hiX n i) (loY n i) (hiY n i)).image
    (fun j => Nat.pair j.1 j.2)

def packing (N n : ℕ) (K : Finset ℕ) : Finset ℕ :=
  K.biUnion (fun i => (fineCells N n i).image (Nat.pair i))

def outer (k : ℕ) : ℕ := (Nat.unpair k).1

def inner (k : ℕ) : ℕ × ℕ := Nat.unpair (Nat.unpair k).2

def x (N n k : ℕ) : ℝ :=
  truncatedSixthMassGridPoint N (loX n (outer k)) ((inner k).1+1)

def y (N n k : ℕ) : ℝ :=
  truncatedSixthMassGridPoint N (loY n (outer k)) ((inner k).2+1)

def sourceS (δ : ℝ) (n k : ℕ) : ℝ :=
  truncatedSixthLowerS δ (hiX n (outer k)) (hiY n (outer k))

def lowNodes (δ : ℝ) (n : ℕ) : Finset ℝ :=
  (lowCells δ n).image (fun i => truncatedSixthLowerS δ (hiX n i) (hiY n i))

theorem packing_mem {N n k : ℕ} {K : Finset ℕ} (hk : k ∈ packing N n K) :
    outer k ∈ K ∧ inner k ∈
      truncatedSixthMassPacking N (loX n (outer k)) (hiX n (outer k))
        (loY n (outer k)) (hiY n (outer k)) := by
  obtain ⟨i,hi,hk⟩ := mem_biUnion.mp hk
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hk
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hj
  simpa only [outer,inner,Nat.unpair_pair] using And.intro hi hp

theorem low_geometry {δ : ℝ} {n i : ℕ} (hi : i ∈ lowCells δ n) :
    truncatedSixthLowerAlpha ≤ loX n i ∧
    truncatedSixthLowerBeta ≤ loY n i ∧
    truncatedSixthLowerAdmissibleRegion δ (hiX n i) (hiY n i) := by
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
  have hg := truncatedSixthClosure_inner_geometry hj
  have hu : truncatedSixthLowerAdmissibleRegion δ
      (truncatedSixthClosureHi n j.1) (truncatedSixthClosureHi n j.2) :=
    (mem_filter.mp hj).2.2
  simpa only [loX,loY,hiX,hiY,coarse,Nat.unpair_pair] using ⟨hg.1,hg.2.1,hu⟩

theorem high_geometry {δ : ℝ} {n i : ℕ} (hi : i ∈ highCells δ n) :
    truncatedSixthLowerAlpha ≤ loX n i ∧ (1:ℝ)/4 ≤ loY n i ∧
      truncatedSixthLowerRegion δ (hiX n i) (hiY n i) := by
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
  simpa only [loX,loY,hiX,hiY,coarse,Nat.unpair_pair] using (mem_filter.mp hj).2

theorem fine_bounds {N n k : ℕ} {K : Finset ℕ} (hN : 1 < N)
    (hk : k ∈ packing N n K) :
    loX n (outer k) < x N n k ∧ x N n k ≤ hiX n (outer k) ∧
    loY n (outer k) < y N n k ∧ y N n k ≤ hiY n (outer k) := by
  have h := (packing_mem hk).2
  obtain ⟨hx,hy⟩ := mem_product.mp h
  have hbx := truncatedSixthMass_grid_point_bounds hN
    (truncatedSixthClosure_lo_lt_hi n (coarse (outer k)).1).le (mem_range.mp hx)
  have hby := truncatedSixthMass_grid_point_bounds hN
    (truncatedSixthClosure_lo_lt_hi n (coarse (outer k)).2).le (mem_range.mp hy)
  exact ⟨hbx.1.trans_lt (truncatedSixthMass_grid_point_mono hN _ (Nat.lt_succ_self _)),
    hbx.2,hby.1.trans_lt (truncatedSixthMass_grid_point_mono hN _ (Nat.lt_succ_self _)),hby.2⟩

theorem fine_lower_endpoints {N n k : ℕ} {K : Finset ℕ} (hN : 1 < N)
    (hk : k ∈ packing N n K) :
    (N:ℝ)^(loX n (outer k)) ≤ (N:ℝ)^(x N n k)/truncatedSixthMassDelta N ∧
    (N:ℝ)^(loY n (outer k)) ≤ (N:ℝ)^(y N n k)/truncatedSixthMassDelta N := by
  obtain ⟨hx,hy⟩ := mem_product.mp (packing_mem hk).2
  have hbx := truncatedSixthMass_grid_point_bounds hN
    (truncatedSixthClosure_lo_lt_hi n (coarse (outer k)).1).le (mem_range.mp hx)
  have hby := truncatedSixthMass_grid_point_bounds hN
    (truncatedSixthClosure_lo_lt_hi n (coarse (outer k)).2).le (mem_range.mp hy)
  dsimp only [x,y]
  rw [truncatedSixthMass_grid_lower_endpoint hN,truncatedSixthMass_grid_lower_endpoint hN]
  exact ⟨rpow_le_rpow_of_exponent_le (by exact_mod_cast hN.le) hbx.1,
    rpow_le_rpow_of_exponent_le (by exact_mod_cast hN.le) hby.1⟩

theorem physical_box_eq (N n k : ℕ) :
    truncatedSixthLowerBoxPairs N (truncatedSixthMassDelta N) (x N n k) (y N n k) =
      truncatedSixthMassPackingBox N (loX n (outer k)) (loY n (outer k)) (inner k) := rfl

theorem physical_box_subset {N n k : ℕ} {K : Finset ℕ} (hN : 1 < N)
    (hk : k ∈ packing N n K) :
    truncatedSixthLowerBoxPairs N (truncatedSixthMassDelta N) (x N n k) (y N n k) ⊆
      truncatedSixthClosurePairs N (loX n (outer k)) (hiX n (outer k))
        (loY n (outer k)) (hiY n (outer k)) :=
  truncatedSixthMass_packing_box_subset hN
    (truncatedSixthClosure_lo_lt_hi n (coarse (outer k)).1).le
    (truncatedSixthClosure_lo_lt_hi n (coarse (outer k)).2).le (packing_mem hk).2

theorem physical_pairwise {N n : ℕ} (hN : 1 < N) (K : Finset ℕ) :
    Set.PairwiseDisjoint (packing N n K : Set ℕ) (fun k =>
      truncatedSixthLowerBoxPairs N (truncatedSixthMassDelta N) (x N n k) (y N n k)) := by
  intro i hi j hj hij
  change Disjoint (truncatedSixthLowerBoxPairs N (truncatedSixthMassDelta N) (x N n i) (y N n i))
    (truncatedSixthLowerBoxPairs N (truncatedSixthMassDelta N) (x N n j) (y N n j))
  by_cases ho : outer i = outer j
  · have hn : inner i ≠ inner j := by
      intro he
      apply hij
      apply Nat.pairEquiv.symm.injective
      apply Prod.ext ho
      exact Nat.pairEquiv.symm.injective he
    rw [physical_box_eq,physical_box_eq,ho]
    exact truncatedSixthMass_packing_disjoint hN _ _ hn
  · have hc : coarse (outer i) ≠ coarse (outer j) :=
      fun h => ho (Nat.pairEquiv.symm.injective h)
    exact (truncatedSixthClosure_grid_pairs_disjoint hN hc).mono
      (physical_box_subset hN hi) (physical_box_subset hN hj)

theorem lowNodes_bounds {δ : ℝ} (hδ : 0 ≤ δ) (n : ℕ) :
    ∀ s ∈ lowNodes δ n, 2 ≤ s ∧ s ≤ 5 := by
  intro s hs
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hs
  exact (truncatedSixthLower_region_bounds hδ (low_geometry hi).2.2.1).2.2.2

theorem actual_geometry {N : ℕ} {δ : ℝ} (hN : 1 < N) (hδ : 0 ≤ δ) (n : ℕ) :
    HighConsumer.PackingGeometry N δ (truncatedSixthMassDelta N)
      (packing N n (lowCells δ n)) (packing N n (highCells δ n))
      (x N n) (y N n) (sourceS δ n) (x N n) (y N n) (sourceS δ n) (lowNodes δ n) := by
  have hNR : (1:ℝ) ≤ N := by exact_mod_cast hN.le
  have hlow (k : ℕ) (hk : k ∈ packing N n (lowCells δ n)) :=
    truncatedSixthMass_packing_admissible hN
      (truncatedSixthClosure_lo_lt_hi n (coarse (outer k)).1).le
      (truncatedSixthClosure_lo_lt_hi n (coarse (outer k)).2).le
      (low_geometry (packing_mem hk).1).1 (low_geometry (packing_mem hk).1).2.1
      (low_geometry (packing_mem hk).1).2.2 (packing_mem hk).2
  have hs (K : Finset ℕ) (k : ℕ) (hk : k ∈ packing N n K) :
      sourceS δ n k ≤ truncatedSixthLowerS δ (x N n k) (y N n k) := by
    exact truncatedSixthClosure_s_order (δ := δ)
      (l := (x N n k,y N n k)) (u := (hiX n (outer k),hiY n (outer k)))
      ⟨(fine_bounds hN hk).2.1,(fine_bounds hN hk).2.2.2⟩
  refine ⟨fun k hk => (hlow k hk).1,fun k hk => (hlow k hk).2.1,
    fun k hk => (hlow k hk).2.2,?_,physical_pairwise hN _,?_,?_,?_,?_,physical_pairwise hN _⟩
  · intro k hk
    exact ⟨mem_image.mpr ⟨outer k,(packing_mem hk).1,rfl⟩,hs _ k hk⟩
  · intro k hk
    have hg := high_geometry (packing_mem hk).1
    have hb := fine_bounds hN hk
    refine ⟨⟨hg.1.trans hb.1.le,hb.2.1.trans hg.2.2.2.1,?_,
      hb.2.2.2.trans hg.2.2.2.2.2.1,
      (add_le_add hb.2.1 hb.2.2.2).trans hg.2.2.2.2.2.2⟩,hg.2.1.trans_lt hb.2.2.1⟩
    exact (show truncatedSixthLowerBeta ≤ (1:ℝ)/4 by norm_num [truncatedSixthLowerBeta]).trans
      (hg.2.1.trans hb.2.2.1.le)
  · intro k hk
    exact (rpow_le_rpow_of_exponent_le hNR (high_geometry (packing_mem hk).1).1).trans
      (fine_lower_endpoints hN hk).1
  · intro k hk
    exact (rpow_le_rpow_of_exponent_le hNR (high_geometry (packing_mem hk).1).2.1).trans
      (fine_lower_endpoints hN hk).2
  · intro k hk
    have hg := high_geometry (packing_mem hk).1
    have hy : (1:ℝ)/4 < hiY n (outer k) := hg.2.1.trans_lt
      (truncatedSixthClosure_lo_lt_hi n (coarse (outer k)).2)
    exact ⟨(HighConsumer.high_source_bounds hδ hg.2.2 hy).1,
      (HighConsumer.high_source_bounds hδ hg.2.2 hy).2,hs _ k hk⟩

end

end MixedSixth

end

section

-- Source: MixedSixthFlatten

namespace MixedSixth

open Finset Real Wu2008DoubleSieve Filter

open scoped Classical Topology

noncomputable section

theorem sum_packing (N n : ℕ) (K : Finset ℕ) (f : ℕ → ℝ) :
    (∑ k ∈ packing N n K, f k) = ∑ i ∈ K,
      ∑ j ∈ truncatedSixthMassPacking N (loX n i) (hiX n i) (loY n i) (hiY n i),
        f (Nat.pair i (Nat.pair j.1 j.2)) := by
  unfold packing
  rw [sum_biUnion]
  · apply sum_congr rfl
    intro i _
    rw [sum_image]
    · unfold fineCells
      rw [sum_image]
      intro a _ b _ h
      exact Nat.pairEquiv.injective h
    · intro a _ b _ h
      exact (Nat.pair_eq_pair.mp h).2
  · intro i _ j _ hij
    apply disjoint_left.mpr
    intro k hk hk'
    obtain ⟨a,_,ha⟩ := mem_image.mp hk
    obtain ⟨b,_,hb⟩ := mem_image.mp hk'
    exact hij (Nat.pair_eq_pair.mp (ha.trans hb.symm)).1

def main (N n : ℕ) (δ η : ℝ) : ℝ :=
  HighConsumer.mixedMain N δ (truncatedSixthMassDelta N) η
    (packing N n (lowCells δ n)) (packing N n (highCells δ n))
    (x N n) (y N n) (sourceS δ n) (x N n) (y N n) (sourceS δ n)

end

end MixedSixth

end

section

-- Source: MixedSixthTheta

namespace MixedSixth

open Finset Real Wu2008DoubleSieve Filter

open scoped Classical Topology

open AnalyticNumberTheory.LargeSieve.Bombieri1965Richert418

noncomputable section

theorem fine_sum {N : ℕ} (hN : 1 < N) (a b c d : ℝ) (f : ℕ × ℕ → ℝ) :
    (∑ j ∈ truncatedSixthMassPacking N a b c d,
      ∑ p ∈ truncatedSixthMassPackingBox N a c j, f p) =
      ∑ p ∈ truncatedSixthClosurePairs N a (truncatedSixthMassTerminal N a b)
        c (truncatedSixthMassTerminal N c d), f p := by
  unfold truncatedSixthMassPacking truncatedSixthMassPackingBox
    truncatedSixthLowerBoxPairs truncatedSixthClosurePairs
  simp only [sum_product]
  rw [truncatedSixthMass_grid_sum hN a b]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro p _
  exact (truncatedSixthMass_grid_sum hN c d (fun q => f (p,q))).symm

theorem theta_dominates_classical {N : ℕ} {δ Δ X Y : ℝ}
    (hN : 4 ≤ N) (hδ : 0 ≤ δ) (hr : truncatedSixthLowerRegion δ X Y)
    (hp : (N:ℝ)^truncatedSixthLowerAlpha ≤ (N:ℝ)^X/Δ)
    (hq : (N:ℝ)^truncatedSixthLowerBeta ≤ (N:ℝ)^Y/Δ) :
    (∑ p ∈ truncatedSixthLowerBoxPairs N Δ X Y, truncatedSixthLowerClassicalTheta N δ p) ≤
      boxTheta N ((N:ℝ)^truncatedSixthLowerC δ)
        (convolutionWuWindows N Δ ![(N:ℝ)^X,(N:ℝ)^Y]) := by
  have hN1 : 1 < N := by omega
  have hN0 : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hW : convolutionWuWindows N Δ ![(N:ℝ)^X,(N:ℝ)^Y] =
      ![primeWindow N ((N:ℝ)^X/Δ) ((N:ℝ)^X),primeWindow N ((N:ℝ)^Y/Δ) ((N:ℝ)^Y)] := by
    funext j
    exact Fin.cases rfl (fun k => Fin.cases rfl (fun z => Fin.elim0 z) k) j
  rw [boxTheta,hW]
  simp only [mul_div_assoc]
  rw [truncatedSixthLower_two_window_sum,mul_sum]
  apply sum_le_sum
  intro p hmem
  have hsub := HighConsumer.retained_box_subset hN1 hr hp hq hmem
  have hs := (truncatedSixthLower_prime_s_bounds hN1 hδ hsub).1
  have hz : 0 < log ((N:ℝ)^truncatedSixthLowerAlpha) := by
    rw [log_rpow hN0]
    exact mul_pos truncatedSixthLower_parameters.1 (log_pos (by exact_mod_cast hN1))
  have hl : 0 < log ((N:ℝ)^truncatedSixthLowerC δ / (p.1*p.2:ℕ)) := by
    have h := (le_div_iff₀ hz).mp hs
    linarith
  have hp0 := (mem_primeWindow.mp (mem_product.mp hmem).1).1.pos
  have hq0 := (mem_primeWindow.mp (mem_product.mp hmem).2).1.pos
  have hd0 := Nat.mul_pos hp0 hq0
  have ht0 : (0:ℝ) < Nat.totient (p.1*p.2) := by exact_mod_cast Nat.totient_pos.mpr hd0
  have hli : 0 ≤ logarithmicIntegral N :=
    (show (0:ℝ) ≤ N/(2*log N) by positivity).trans (box_trueLi_lower hN)
  have hC := wuSingularSeries_le_mul (N := N) (d := p.1*p.2) (by omega) hd0
  change 4*logarithmicIntegral N*wuSingularSeries N /
      ((Nat.totient (p.1*p.2):ℝ)*log ((N:ℝ)^truncatedSixthLowerC δ/(p.1*p.2:ℕ))) ≤ _
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right hC (mul_pos ht0 hl).le) (by positivity)

def rectangleTheta (N : ℕ) (δ a b c d : ℝ) : ℝ :=
  ∑ j ∈ truncatedSixthMassPacking N a b c d,
    boxTheta N ((N:ℝ)^truncatedSixthLowerC δ)
      (convolutionWuWindows N (truncatedSixthMassDelta N)
        ![(N:ℝ)^truncatedSixthMassGridPoint N a (j.1+1),
          (N:ℝ)^truncatedSixthMassGridPoint N c (j.2+1)])

theorem rectangle_theta_lower {N : ℕ} {δ a b c d : ℝ}
    (hN : 4 ≤ N) (hδ : 0 ≤ δ) (hab : a ≤ b) (hcd : c ≤ d)
    (ha : truncatedSixthLowerAlpha ≤ a) (hc : truncatedSixthLowerBeta ≤ c)
    (hr : truncatedSixthLowerRegion δ b d) :
    (4*logarithmicIntegral N*wuSingularSeries N /
      ((truncatedSixthLowerC δ-a-c)*log N))*
      truncatedSixthMassPackingReciprocal N a b c d ≤ rectangleTheta N δ a b c d := by
  have hN1 : 1 < N := by omega
  have hNR : (1:ℝ) ≤ N := by exact_mod_cast hN1.le
  have hbetween {X Y : ℝ} (hx : a ≤ X ∧ X ≤ b) (hy : c ≤ Y ∧ Y ≤ d) :
      truncatedSixthLowerRegion δ X Y :=
    ⟨ha.trans hx.1,hx.2.trans hr.2.1,hc.trans hy.1,hy.2.trans hr.2.2.2.1,
      (add_le_add hx.2 hy.2).trans hr.2.2.2.2⟩
  have hterm := hbetween
    ⟨(truncatedSixthMass_grid_terminal_bounds hN1 hab).1,
      (truncatedSixthMass_grid_terminal_bounds hN1 hab).2.1⟩
    ⟨(truncatedSixthMass_grid_terminal_bounds hN1 hcd).1,
      (truncatedSixthMass_grid_terminal_bounds hN1 hcd).2.1⟩
  have hbase := truncatedSixthClosure_classical_theta_lower (a := a) (c := c) hN hterm
  rw [← fine_sum hN1 a b c d,← fine_sum hN1 a b c d] at hbase
  apply hbase.trans
  apply sum_le_sum
  intro j hj
  obtain ⟨hj1,hj2⟩ := mem_product.mp hj
  have hx := truncatedSixthMass_grid_point_bounds hN1 hab (mem_range.mp hj1)
  have hy := truncatedSixthMass_grid_point_bounds hN1 hcd (mem_range.mp hj2)
  apply theta_dominates_classical hN hδ (hbetween
    ⟨hx.1.trans ((truncatedSixthMass_grid_point_mono hN1 a).monotone (Nat.le_succ _)),hx.2⟩
    ⟨hy.1.trans ((truncatedSixthMass_grid_point_mono hN1 c).monotone (Nat.le_succ _)),hy.2⟩)
  · rw [truncatedSixthMass_grid_lower_endpoint hN1]
    exact rpow_le_rpow_of_exponent_le hNR (ha.trans hx.1)
  · rw [truncatedSixthMass_grid_lower_endpoint hN1]
    exact rpow_le_rpow_of_exponent_le hNR (hc.trans hy.1)

end

end MixedSixth

end

section

-- Source: MixedSixthSharp

namespace MixedSixth

open Finset Real Wu2008DoubleSieve Filter

open scoped Classical Topology

open AnalyticNumberTheory.LargeSieve.Bombieri1965Richert418

noncomputable section

theorem rectangle_theta_sharp {δ a b c d ε : ℝ}
    (hδ : 0 ≤ δ) (hab : a ≤ b) (hcd : c ≤ d)
    (ha : truncatedSixthLowerAlpha ≤ a) (hc : truncatedSixthLowerBeta ≤ c)
    (hr : truncatedSixthLowerRegion δ b d) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      (truncatedSixthMassRectangleCoefficient δ a b c d-ε)*truncatedSixthMassScale N ≤
        rectangleTheta N δ a b c d := by
  let D := truncatedSixthLowerC δ-a-c
  have hD : 0 < D := by
    have h := truncatedSixthLower_parameters.1
    dsimp [D]
    linarith [hr.2.2.2.2]
  have hp := truncatedSixthMass_packing_reciprocal_tendsto
    (truncatedSixthLower_parameters.1.trans_le ha) hab
    ((truncatedSixthLower_parameters.1.trans truncatedSixthLower_parameters.2.1).trans_le hc) hcd
  have hsmall : Tendsto (fun N : ℕ => (2:ℝ)/N) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun N : ℕ => (4/D)*truncatedSixthMassPackingReciprocal N a b c d*
      (1-2/(N:ℝ))) atTop (𝓝 (truncatedSixthMassRectangleCoefficient δ a b c d)) := by
    have h := (hp.const_mul (4/D)).mul ((tendsto_const_nhds (x := (1:ℝ))).sub hsmall)
    convert h using 1
    simp [truncatedSixthMassRectangleCoefficient,D]
    ring
  filter_upwards [hlim.eventually_const_lt (sub_lt_self _ hε),eventually_ge_atTop (4:ℕ)] with N hmass hN
  have hN0 : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hlog : 0 < log (N:ℝ) := log_pos (by exact_mod_cast (show 1 < N by omega))
  have hC := (wuSingularSeries_pos N (show 0 < N by omega)).le
  have hP : 0 ≤ truncatedSixthMassPackingReciprocal N a b c d :=
    sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => by positivity))
  have hli := box_trueLi_sub_lower (le_refl (2:ℝ))
    (show (2:ℝ) ≤ N by exact_mod_cast (show 2 ≤ N by omega))
  have htwo : logarithmicIntegral 2 = 0 := by
    simp [logarithmicIntegral,MathlibNt.SieveTheory.LiuWeight.liuLogarithmicIntegral]
  rw [htwo,sub_zero] at hli
  have hscaled := mul_le_mul_of_nonneg_left hli
    (show 0 ≤ 4*wuSingularSeries N/(D*log N)*truncatedSixthMassPackingReciprocal N a b c d by positivity)
  have heq : ((4/D)*truncatedSixthMassPackingReciprocal N a b c d*(1-2/(N:ℝ)))*
      truncatedSixthMassScale N =
      (4*wuSingularSeries N/(D*log N)*truncatedSixthMassPackingReciprocal N a b c d)*
        (((N:ℝ)-2)/log N) := by
    unfold truncatedSixthMassScale
    field_simp
  have heq' : (4*wuSingularSeries N/(D*log N)*truncatedSixthMassPackingReciprocal N a b c d)*
      logarithmicIntegral N =
      (4*logarithmicIntegral N*wuSingularSeries N/((truncatedSixthLowerC δ-a-c)*log N))*
        truncatedSixthMassPackingReciprocal N a b c d := by dsimp [D]; ring
  exact (mul_le_mul_of_nonneg_right hmass.le (truncatedSixthClosure_scale_nonneg hN)).trans
    (heq.le.trans (hscaled.trans (heq'.le.trans (rectangle_theta_lower hN hδ hab hcd ha hc hr))))

def highCoefficient (δ : ℝ) (n i : ℕ) : ℝ :=
  let s := truncatedSixthLowerS δ (hiX n i) (hiY n i)
  log (s-1)+(1/10000)*log (2/(s-1))

end

end MixedSixth

end

section

-- Source: Wu04CurveCost

namespace Wu04CurveCost

open Wu2008DoubleSieve Set MeasureTheory

open SecondFunctionalParameters SecondFunctionalPositive SecondFunctionalFourSevenths

open SecondFunctionalGeometricMass SecondFunctionalJointTail

open ActualNineFeedback NodeExtension Wu08OriginalPsiRecovery

open scoped BigOperators

noncomputable section

def costCap : ℝ := Wu04RecoverComplete.costCap-Wu04CurveMass.gain

def jointCap : ℝ := Wu04RecoverCost.jointCap-Wu04CurveMass.gain

theorem lower_sum {phi : ℝ} (hphi : 2≤phi) :
    (∑ j : Fin 6, LowerTripleContinuous.K (1/row1.S) (1/row1.kappa1) (1/row1.kappa2)
      (1/row1.kappa3) (1/row1.s) j phi) ≤
      Wu04MainTail.cap*(∑ j : Fin 6, lowerMass row1 j)-Wu04ThreeMass.gain-
        Wu04RecoverRectangle.gain-Wu04CurveMass.gain := by
  classical
  have hp (j : Fin 6) : LowerTripleContinuous.K (1/row1.S) (1/row1.kappa1)
      (1/row1.kappa2) (1/row1.kappa3) (1/row1.s) j phi ≤
      Wu04MainTail.cap*lowerMass row1 j - (if j=2 then Wu04ThreeMass.gain else 0) -
        (if j=3 then Wu04RecoverRectangle.gain+Wu04CurveMass.gain else 0) := by
    by_cases hj : j=3
    · subst j
      simp only [show (3:Fin 6)≠2 by decide,ite_false,ite_true,sub_zero]
      linarith only [Wu04CurveMass.fourth_kernel hphi]
    · by_cases ht : j=2
      · subst j
        simp only [ite_true,show (2:Fin 6)≠3 by decide,ite_false,sub_zero]
        have hk := Wu04ThreeMass.third_kernel hphi
        have hm := mul_le_mul_of_nonneg_left Wu04ThreeMass.third_mass_paid
          (sub_nonneg.mpr Wu04ThreeTail.cap_lt_main.le)
        unfold Wu04ThreeMass.gain
        nlinarith only [hk,hm]
      · simpa only [hj,ht,ite_false,sub_zero] using Wu04MainCost.first_lower_mass j hphi
  have hs := Finset.sum_le_sum (fun j (_ : j∈(Finset.univ : Finset (Fin 6))) => hp j)
  simp only [Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true] at hs
  linarith only [hs]

theorem joint_paid {phi : ℝ} (hphi : 2≤phi) : SecondFunctionalCoupled.kernel row1 phi≤jointCap := by
  have hl := lower_sum hphi
  have hf := Finset.sum_le_sum (fun j (_ : j∈(Finset.univ : Finset (Fin 4))) =>
    four_mass_bound row1 (original_mother 0) (original_s_ge_two 0) phi j)
  have hh := Wu04CoupledCostProducer.original_high_le_U20 0 phi
  change Wu04HighCoupledSupport.highKernel row1 phi≤Wu04HighCoupledSupport.U20 row1 at hh
  unfold SecondFunctionalCoupled.kernel jointCap Wu04RecoverCost.jointCap
    Wu04ThreeCost.jointCap Wu04MainProducer.jointCap Wu04HighCoupledSupport.highKernel at *
  linarith only [hl,hf,hh]

theorem complete_cost_paid : coupledCostMass row1≤costCap := by
  have hp : coupledCostMass row1 ≤
      (Wu04MainProducer.omegaCap-Wu04RecoverGammaMass.gain)+jointCap := by
    apply original_cost_of_pointwise
    · intro phi hphi
      exact Wu04RecoverGammaMass.first_omega hphi
    · intro phi hphi
      exact joint_paid hphi
  have he := Wu04MainProducer.complete_cap_identity
  have hb := Wu04WholeCostPaid.complete_cap_paid
  unfold costCap jointCap Wu04RecoverComplete.costCap Wu04RecoverCost.costCap
    Wu04RecoverCost.jointCap Wu04ThreeCost.costCap Wu04ThreeCost.jointCap at *
  linarith only [hp,he,hb]

end

end Wu04CurveCost

end

section

-- Source: Wu04CurvePaid

namespace Wu04CurvePaid

open Wu2008DoubleSieve SecondFunctionalParameters

open ActualNineFeedback NodeExtension Wu08OriginalPsiRecovery

open SharpLogRecurrence JointLogTotalComparison Wu04CurveCost

noncomputable section

def publication : ℝ := 15826357/1000000000

def slack : ℝ := 239555/1000000-2*costCap-5*publication

theorem slack_exact : slack =
    (30025778365423505329324936643900717340958341359093729258724467702577878026766591836228366841431231451593064769568589830338701838060871728561477295446144931001 : ℝ)/
    4985821164989758721571953693053034043771248064928523375293595597887523258406365538762575643822890983180999496071171584192607345877708459025759187569941356800000000 := by
  rw [slack,costCap,Wu04CurveMass.gain_exact]
  norm_num [publication,Wu04RecoverComplete.costCap,Wu04RecoverCost.costCap,Wu04ThreeCost.costCap,
    Wu04RecoverRectangle.gain,Wu04RecoverRectangle.massLower,
    Wu04RecoverRectangle.a,Wu04RecoverRectangle.b,Wu04RecoverRectangle.c,
    Wu04RecoverRectangle.f,Wu04RecoverRectangle.r,
    Wu04RecoverGammaMass.gain,Wu04RecoverGammaMass.massLower,
    Wu04RecoverGamma.d,Wu04RecoverGamma.lo,Wu04RecoverGamma.hi,Wu04RecoverGamma.r,
    Wu04WholeCostPaid.costCap,Wu04WholeCostPaid.tripleCap,Wu04WholeCostPaid.fourCap,
    Wu04WholeCostPaid.lx,Wu04WholeCostPaid.ux,Wu04WholeCostPaid.ly,Wu04WholeCostPaid.uy,
    Wu04WholeCostPaid.lz,Wu04WholeCostPaid.uz,Wu04WholeCostPaid.lw,Wu04WholeCostPaid.uw,
    Wu04ThreeMass.gain,Wu04ThreeMass.massLower,Wu04MainTail.cap,Wu04ThreeTail.cap,row1,
    Wu04FactorEnvelopes.lower,Wu04FactorEnvelopes.upper,
    Wu04FactorEnvelopes.leftFactor,Wu04FactorEnvelopes.rightFactor,V,lowerLog,upperLog]

theorem slack_pos : 0<slack := by rw [slack_exact]; norm_num

def deltaDebit (δ : ℝ) : ℝ := 4*δ*costCap/(5*(1-2*δ))

theorem actual_with_slack {δ : ℝ} (hd : 0<δ) (hh : δ≤1/10) :
    publication+slack/5-deltaDebit δ+coupledFeedback row1 (actualNine δ) ≤
      wuImprovementLimit true δ row1.s := by
  have h := original_logs_actual_lower (coupledRow_geometry 0) hd hh
  change classicalNumerator row1/5-2*coupledCostMass row1/(5*(1-2*δ))+
    coupledFeedback row1 (actualNine δ)≤wuImprovementLimit true δ row1.s at h
  have hc := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left complete_cost_paid (by norm_num : (0:ℝ)≤2))
    (show 0≤5*(1-2*δ) by linarith)
  have hb := Wu04WholeReversePaid.first_classical
  have he : publication+slack/5-deltaDebit δ =
      (239555:ℝ)/5000000-2*costCap/(5*(1-2*δ)) := by
    unfold slack deltaDebit
    have hn : 1-2*δ ≠ 0 := by linarith
    field_simp
    ring
  rw [he]
  linarith only [h,hc,hb]

end

end Wu04CurvePaid

end

section

-- Source: Wu04RemainingCore

namespace Wu04RemainingCore

open Wu2008DoubleSieve ActualNineFeedback NodeExtension Wu08OriginalPsiRecovery

open SecondFunctionalParameters

noncomputable section

def row (i : Fin 3) : SecondFunctionalParameters := coupledRow i.succ

def publication (i : Fin 3) : ℝ :=
  if i = 0 then 15247971/1000000000 else
  if i = 1 then 13898757/1000000000 else 11776059/1000000000

def classicalCore (p : SecondFunctionalParameters) : ℝ :=
  Wu04FactorJPrimitive.lowerJ p.s p.S +
  Wu04FactorJPrimitive.lowerJ p.kappa3 p.kappa1 -
  2*Wu04FactorLPrimitive.upperL p.S -
  2*Wu04FactorLPrimitive.upperL p.kappa1 - Wu04FactorLPrimitive.upperL p.kappa2

theorem classical_core_paid {p : SecondFunctionalParameters}
    (hs : 2<p.s) (hsS : p.s≤p.S)
    (ha : 1<Wu04MainClassical.a p.s p.S) (ha3 : Wu04MainClassical.a p.s p.S≠3)
    (hk : 2<p.kappa3) (hk1 : p.kappa3≤p.kappa1)
    (hb : 1<Wu04MainClassical.a p.kappa3 p.kappa1)
    (hb3 : Wu04MainClassical.a p.kappa3 p.kappa1≠3)
    (hS : 3≤p.S) (h1 : 3≤p.kappa1) (h2 : 2<p.kappa2) (h23 : p.kappa2≤3) :
    classicalCore p ≤ classicalNumerator p := by
  have hj := Wu04FactorJPrimitive.actual_lower hs hsS ha ha3
  have hjk := Wu04FactorJPrimitive.actual_lower hk hk1 hb hb3
  have hl := Wu04FactorLPrimitive.actual_upper hS
  have hlk := Wu04FactorLPrimitive.actual_upper h1
  have hlr := Wu04WholeReverseL.actual_upper_small h2 h23
  unfold classicalCore classicalNumerator
  linarith only [hj,hjk,hl,hlk,hlr]

theorem remaining_classical (i : Fin 3) : classicalCore (row i)≤classicalNumerator (row i) := by
  have hall : ∀ i : Fin 3, classicalCore (row i)≤classicalNumerator (row i) := by
    simp only [row, coupledRow, SecondFunctionalPositive.parameters,
      Fin.forall_fin_succ, Fin.forall_fin_zero, and_true,
      Matrix.cons_val_zero, Matrix.cons_val_succ]
    refine ⟨?_, ?_, ?_⟩
    all_goals apply classical_core_paid
    all_goals norm_num [row,coupledRow,SecondFunctionalPositive.parameters,
      row1,row2,row3,row4,Wu04MainClassical.a]
  exact hall i

theorem actual_of_paid {p : SecondFunctionalParameters} (hp : CoupledGeometry p)
    {B C δ : ℝ} (hB : B≤classicalNumerator p) (hC : coupledCostMass p≤C)
    (hd : 0<δ) (hh : δ≤1/10) :
    B/5-2*C/(5*(1-2*δ))+coupledFeedback p (actualNine δ)≤wuImprovementLimit true δ p.s := by
  have h := original_logs_actual_lower hp hd hh
  have hc := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hC (by norm_num : (0:ℝ)≤2))
    (show 0≤5*(1-2*δ) by linarith)
  linarith only [h,hc,hB]

end

end Wu04RemainingCore

end

section

-- Source: Wu04RemainingLower

namespace Wu04RemainingLower

open Wu2008DoubleSieve Set MeasureTheory Wu04RemainingCore Wu04MainTail

open SecondFunctionalParameters SecondFunctionalGeometricMass SecondFunctionalJointTail

open SecondFunctionalFourSevenths

open scoped BigOperators

noncomputable section

theorem original_gate (i : Fin 3) (j : Fin 6) {t : Fin 3 → ℝ}
    (ht : t∈LowerTripleContinuous.D (1/(row i).S) (1/(row i).kappa1)
      (1/(row i).kappa2) (1/(row i).kappa3) (1/(row i).s) j) :
    t 0+(1+1/cap)*t 1+t 2≤2 := by
  have all : ∀ i : Fin 3, ∀ j : Fin 6,
      t∈LowerTripleContinuous.D (1/(row i).S) (1/(row i).kappa1)
        (1/(row i).kappa2) (1/(row i).kappa3) (1/(row i).s) j →
      t 0+(1+1/cap)*t 1+t 2≤2 := by
    simp only [row,ActualNineFeedback.coupledRow,SecondFunctionalPositive.parameters,
      Fin.forall_fin_succ,Fin.forall_fin_zero,and_true,
      LowerTripleContinuous.D,LowerTripleGrouped.bands,Matrix.cons_val_zero,Matrix.cons_val_succ]
    repeat' constructor
    all_goals rintro ⟨_,h0,_,h1,_,h2,_,_⟩
    all_goals norm_num only [row2,row3,row4,cap] at *
    all_goals linarith only [h0,h1,h2]
  exact all i j ht

theorem lower_paid (i : Fin 3) (j : Fin 6) {φ : ℝ} (hφ : 2≤φ) :
    LowerTripleContinuous.K (1/(row i).S) (1/(row i).kappa1) (1/(row i).kappa2)
      (1/(row i).kappa3) (1/(row i).s) j φ≤cap*lowerMass (row i) j := by
  have hd := LowerTripleContinuous.D_subset_cube (original_compact i.succ) j
  have hi := LowerTripleContinuous.K_integrable (original_compact i.succ) j φ
  have hw := geometricWeight_integrable 1 hd
  change (∫ t in _, LowerTripleContinuous.G φ t*continuousDensity t)≤
    cap*(∫ t in _,geometricWeight 1 t)
  rw [← integral_const_mul]
  refine setIntegral_mono_on hi (hw.const_mul cap) (LowerTripleContinuous.D_measurable _ _ _ _ _ j) ?_
  intro t ht
  have ht' := hd ht
  have hpos : 0<t 1 := lt_of_lt_of_le (by norm_num : (0:ℝ)<1/10) (ht' 1 (mem_univ 1)).1
  have gate := original_gate i j ht
  have harg : 1/cap≤(φ-(t 0+t 1+t 2))/t 1 := by
    apply (le_div_iff₀ hpos).mpr
    linarith only [gate,hφ]
  have hcap : 0<cap := by norm_num [cap]
  have hu : 1≤cap*((φ-(t 0+t 1+t 2))/t 1) := by
    have hm := mul_le_mul_of_nonneg_left harg hcap.le
    rwa [mul_one_div_cancel hcap.ne'] at hm
  have hω := buchstab_le hu
  rw [LowerTripleContinuous.G_cube_literal hφ ht']
  have hpoint := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hω hpos.le)
    (continuousDensity_nonneg ht')
  convert hpoint using 1
  simp only [geometricWeight]
  ring

theorem six_paid (i : Fin 3) {φ : ℝ} (hφ : 2≤φ) :
    (∑ j : Fin 6, LowerTripleContinuous.K (1/(row i).S) (1/(row i).kappa1)
      (1/(row i).kappa2) (1/(row i).kappa3) (1/(row i).s) j φ)≤
    cap*(∑ j : Fin 6,lowerMass (row i) j) := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum (fun j _ => lower_paid i j hφ)

end

end Wu04RemainingLower

end

section

-- Source: Wu04RemainingGamma

namespace Wu04RemainingGamma

open Wu2008DoubleSieve Set MeasureTheory Wu04RemainingCore Wu04MainTail

open SecondFunctionalGeometricMass

noncomputable section

theorem kernel_paid {φ h a b c : ℝ} (hφ : 2≤φ)
    (hg : (3+1/cap)*h≤2) (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (hah : a≤h) (hbh : b≤h) (hch : c≤h) :
    omega3XIntegralKernel φ a b c≤cap*((1:ℝ)/(a*b^2*c)) := by
  have cp : 0<cap := by norm_num [cap]
  have hb' := mul_le_mul_of_nonneg_left hbh (show 0≤1+1/cap by positivity)
  have gate : a+(1+1/cap)*b+c≤2 := by nlinarith only [hg,hah,hb',hch]
  have arg : 1/cap≤(φ-a-b-c)/b := by
    apply (le_div_iff₀ hb).mpr
    linarith only [gate,hφ]
  have hu : 1≤cap*((φ-a-b-c)/b) := by
    have hm := mul_le_mul_of_nonneg_left arg cp.le
    rwa [mul_one_div_cancel cp.ne'] at hm
  have paid := div_le_div_of_nonneg_right (buchstab_le hu)
    (show 0≤a*b^2*c by positivity)
  simpa only [omega3XIntegralKernel,mul_one_div] using paid

theorem integral_paid {lo hi φ : ℝ} (hl : (1:ℝ)/10≤lo) (hlh : lo≤hi)
    (hg : (3+1/cap)*hi≤2) (hφ : 2≤φ) :
    (∫ a in lo..hi, ∫ b in a..hi, ∫ c in b..hi,omega3XIntegralKernel φ a b c)≤
    cap*Elementary.elementaryMomentOne 1 lo hi := by
  have hp : 0<lo := lt_of_lt_of_le (by norm_num) hl
  have point (a b c : ℝ) (ha : a∈Icc lo hi) (hb : b∈Icc a hi) (hc : c∈Icc b hi) :=
    kernel_paid hφ hg (hp.trans_le ha.1) ((hp.trans_le ha.1).trans_le hb.1)
      (((hp.trans_le ha.1).trans_le hb.1).trans_le hc.1) ha.2 hb.2 hc.2
  have inner (a b : ℝ) (ha : a∈Icc lo hi) (hb : b∈Icc a hi) :
      (∫ c in b..hi,omega3XIntegralKernel φ a b c)≤
      cap*(∫ c in b..hi,(1:ℝ)/(a*b^2*c)) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on hb.2
      (omega3XIntegralKernel_intervalIntegrable (hl.trans ha.1) ((hl.trans ha.1).trans hb.1) hb.2)
      ((Omega3ElementaryRegularity.kernel_integrable (hl.trans ha.1)
        ((hl.trans ha.1).trans hb.1) hb.2).const_mul cap) (fun c hc => point a b c ha hb hc)
  have middle (a : ℝ) (ha : a∈Icc lo hi) :
      (∫ b in a..hi,∫ c in b..hi,omega3XIntegralKernel φ a b c)≤
      cap*(∫ b in a..hi,∫ c in b..hi,(1:ℝ)/(a*b^2*c)) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on ha.2
      (omega3XIntegral_inner_intervalIntegrable (hl.trans ha.1) ha.2)
      ((Omega3ElementaryRegularity.inner_integrable (hl.trans ha.1) ha.2).const_mul cap)
      (fun b hb => inner a b ha hb)
  rw [← Omega3ElementaryMass.nested_eq_elementary hp hlh,← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_mono_on hlh
    (omega3XIntegral_middle_intervalIntegrable hl hlh)
    ((Omega3ElementaryRegularity.middle_integrable hl hlh).const_mul cap) middle

theorem original_gates (i : Fin 3) :
    (1:ℝ)/10≤1/(row i).kappa1 ∧ 1/(row i).kappa1≤1/(row i).kappa3 ∧
    (3+1/cap)*(1/(row i).kappa3)≤2 := by
  revert i
  simp only [row,ActualNineFeedback.coupledRow,SecondFunctionalPositive.parameters,
    Fin.forall_fin_succ,Fin.forall_fin_zero,and_true,Matrix.cons_val_zero,Matrix.cons_val_succ]
  norm_num [SecondFunctionalParameters.row2,SecondFunctionalParameters.row3,SecondFunctionalParameters.row4,cap]

theorem remaining_omega (i : Fin 3) {φ : ℝ} (hφ : 2≤φ) :
    omega3XIntegral (row i).kappa3 (row i).kappa1 φ≤
    cap*Elementary.elementaryMomentOne 1 (1/(row i).kappa1) (1/(row i).kappa3) := by
  obtain ⟨hl,hh,hg⟩ := original_gates i
  exact integral_paid hl hh hg hφ

end

end Wu04RemainingGamma

end

section

-- Source: Wu04RemainingCost

namespace Wu04RemainingCost

open Wu2008DoubleSieve ActualNineFeedback NodeExtension Wu08OriginalPsiRecovery

open Wu04RemainingCore Wu04MainTail Wu04FullPsiMass

open SecondFunctionalGeometricMass SecondFunctionalJointTail SecondFunctionalFourSevenths

open scoped BigOperators

noncomputable section

def costCore (p : SecondFunctionalParameters) : ℝ :=
  cap*triplePolynomial p+fourPolynomial p+Wu04HighCoupledSupport.U20 p

def jointCore (p : SecondFunctionalParameters) : ℝ :=
  cap*(∑ j : Fin 6,lowerMass p j)+(∑ j : Fin 4,fourMass p j)+Wu04HighCoupledSupport.U20 p

theorem complete_identity (p : SecondFunctionalParameters) (hp : p.MotherAdmissible) (hs : 2≤p.s) :
    cap*Elementary.elementaryMomentOne 1 (1/p.kappa1) (1/p.kappa3)+jointCore p=costCore p := by
  have ht := Wu04MainProducer.triple_mass_eq p hp hs
  have hf := full_cost_polynomial p hp hs
  unfold Omega3ElementaryFeedback.omegaCost Wu04CoupledCostProducer.kernelCap
    fullCostPolynomial at hf
  unfold jointCore costCore
  linarith only [hf,congrArg (fun x : ℝ => cap*x) ht,ht]

theorem joint_paid (i : Fin 3) {φ : ℝ} (hφ : 2≤φ) :
    SecondFunctionalCoupled.kernel (row i) φ≤jointCore (row i) := by
  have hl := Wu04RemainingLower.six_paid i hφ
  have hf := Finset.sum_le_sum (fun j (_ : j∈(Finset.univ : Finset (Fin 4))) =>
    four_mass_bound (row i) (original_mother i.succ) (original_s_ge_two i.succ) φ j)
  have hh := Wu04CoupledCostProducer.original_high_le_U20 i.succ φ
  change Wu04HighCoupledSupport.highKernel (row i) φ≤Wu04HighCoupledSupport.U20 (row i) at hh
  unfold SecondFunctionalCoupled.kernel jointCore Wu04HighCoupledSupport.highKernel at *
  linarith only [hl,hf,hh]

theorem complete_paid (i : Fin 3) : coupledCostMass (row i)≤costCore (row i) := by
  rw [← complete_identity (row i) (original_mother i.succ) (original_s_ge_two i.succ)]
  exact original_cost_of_pointwise (fun _ hφ => Wu04RemainingGamma.remaining_omega i hφ)
    (fun _ hφ => joint_paid i hφ)

theorem actual_remaining (i : Fin 3) {δ : ℝ} (hd : 0<δ) (hh : δ≤1/10) :
    classicalCore (row i)/5-2*costCore (row i)/(5*(1-2*δ))+
      coupledFeedback (row i) (actualNine δ)≤wuImprovementLimit true δ (row i).s :=
  actual_of_paid (coupledRow_geometry i.succ) (remaining_classical i) (complete_paid i) hd hh

end

end Wu04RemainingCost

end

section

-- Source: Wu04RemainingClassical

namespace Wu04RemainingClassical

open Wu2008DoubleSieve Real Wu04RemainingCore

open Wu04FactorEnvelopes Wu04FactorJPrimitive Wu04WholeCollection

noncomputable section

def jCertificate (B A : ℝ) : ℝ :=
  Wu04WholePayment.paidJ B A (lower (A/B)) (lower ((A-1)/(B-1)))

theorem lower_nonneg {x : ℝ} (hx : 1≤x) : 0≤lower x := by
  have h1 := (factors hx).1
  have h2 := (factors hx).2.1
  unfold lower SharpLogRecurrence.lowerLog
  positivity

theorem jCertificate_paid {B A : ℝ} (hB : 1<B) (hBA : B≤A)
    (ha : 1≤Wu04MainClassical.a B A)
    (hl1 : 0<yl B A (3*Wu04MainClassical.a B A-1))
    (hu1 : 0<yu A A (3*Wu04MainClassical.a B A-1))
    (hl2 : 0<yl B (3*A) (Wu04MainClassical.a B A-3))
    (hu2 : 0<yu A (3*A) (Wu04MainClassical.a B A-3))
    (hc1 : 0≤c1 1 (-4*Wu04MainClassical.a B A) A (3*Wu04MainClassical.a B A-1))
    (hc2 : 0≤c1 (1/3) (-4*Wu04MainClassical.a B A/3) (3*A) (Wu04MainClassical.a B A-3)) :
    jCertificate B A≤lowerJ B A := by
  have hp : 1≤A/B := (le_div_iff₀ (by linarith : 0<B)).mpr (by linarith)
  have hq : 1≤(A-1)/(B-1) := (le_div_iff₀ (by linarith : 0<B-1)).mpr (by linarith)
  exact Wu04WholePayment.pay_j hB (hB.trans_le hBA) ha hl1 hu1 hl2 hu2 hc1 hc2
    (lower_le_log hp) (lower_le_log hq) (lower_nonneg hq)

def lCertificate (A : ℝ) : ℝ := Wu04WholePayment.paidL A (low (A-2)) (up ((A-1)/2))

theorem lCertificate_paid {A : ℝ} (hA : 2<A) :
    Wu04FactorLPrimitive.upperL A≤lCertificate A := by
  rw [Wu04WholeReverseL.collected_small hA]
  have h1 := (bounds (show 0<(A+1)/4 by linarith)).2
  have h2 := (bounds (show 0<(3*A-5)/(A+1) from div_pos (by linarith) (by linarith))).1
  have h3 := (bounds (show 0<A-2 by linarith)).1
  have h4 := (bounds (show 0<(A-1)/2 by linarith)).2
  unfold lCertificate Wu04WholePayment.paidL
  linarith only [h1,h2,h3,h4]

def certificate (p : SecondFunctionalParameters) : ℝ :=
  jCertificate p.s p.S+jCertificate p.kappa3 p.kappa1-
  2*lCertificate p.S-2*lCertificate p.kappa1-lCertificate p.kappa2

theorem remaining_j (i : Fin 3) :
    jCertificate (row i).s (row i).S≤lowerJ (row i).s (row i).S ∧
    jCertificate (row i).kappa3 (row i).kappa1≤lowerJ (row i).kappa3 (row i).kappa1 := by
  revert i
  simp only [row,ActualNineFeedback.coupledRow,SecondFunctionalPositive.parameters,
    Fin.forall_fin_succ,Fin.forall_fin_zero,and_true,Matrix.cons_val_zero,Matrix.cons_val_succ]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  all_goals apply jCertificate_paid
  all_goals norm_num [SecondFunctionalParameters.row2,SecondFunctionalParameters.row3,
    SecondFunctionalParameters.row4,Wu04MainClassical.a,yl,yu,c1,cubic]

end

end Wu04RemainingClassical

end

section

-- Source: Wu04RemainingEnvelope

namespace Wu04RemainingEnvelope

open Wu2008DoubleSieve Real Wu04RemainingCore Wu04RemainingCost Wu04FactorEnvelopes Wu04FullPsiMass

noncomputable section

def lx (p : SecondFunctionalParameters) : ℝ := lower ((1/p.kappa1)/(1/p.S))

def ux (p : SecondFunctionalParameters) : ℝ := upper ((1/p.kappa1)/(1/p.S))

def ly (p : SecondFunctionalParameters) : ℝ := lower ((1/p.kappa2)/(1/p.kappa1))

def uy (p : SecondFunctionalParameters) : ℝ := upper ((1/p.kappa2)/(1/p.kappa1))

def lz (p : SecondFunctionalParameters) : ℝ := lower ((1/p.kappa3)/(1/p.kappa2))

def uz (p : SecondFunctionalParameters) : ℝ := upper ((1/p.kappa3)/(1/p.kappa2))

def lw (p : SecondFunctionalParameters) : ℝ := lower ((1/p.s)/(1/p.kappa3))

def uw (p : SecondFunctionalParameters) : ℝ := upper ((1/p.s)/(1/p.kappa3))

theorem log_bounds (i : Fin 3) :
    lx (row i)≤x (row i) ∧ x (row i)≤ux (row i) ∧
    ly (row i)≤y (row i) ∧ y (row i)≤uy (row i) ∧
    lz (row i)≤z (row i) ∧ z (row i)≤uz (row i) ∧
    lw (row i)≤w (row i) ∧ w (row i)≤uw (row i) ∧
    0≤lx (row i) ∧ 0≤ly (row i) ∧ 0≤lz (row i) ∧ 0≤lw (row i) := by
  obtain ⟨ha,hab,hbc,hcd,hde,_⟩ := LowerTripleContinuous.mother_compact_parameters (row i)
    (SecondFunctionalFourSevenths.original_mother i.succ) (SecondFunctionalFourSevenths.original_s_ge_two i.succ)
  have ha0 : 0<1/(row i).S := by linarith
  have hb0 := ha0.trans_le hab
  have hc0 := hb0.trans_le hbc
  have hd0 := hc0.trans_le hcd
  have hx := (one_le_div ha0).mpr hab
  have hy := (one_le_div hb0).mpr hbc
  have hz := (one_le_div hc0).mpr hcd
  have hw := (one_le_div hd0).mpr hde
  exact ⟨lower_le_log hx,log_le_upper hx,lower_le_log hy,log_le_upper hy,
    lower_le_log hz,log_le_upper hz,lower_le_log hw,log_le_upper hw,
    Wu04RemainingClassical.lower_nonneg hx,Wu04RemainingClassical.lower_nonneg hy,
    Wu04RemainingClassical.lower_nonneg hz,Wu04RemainingClassical.lower_nonneg hw⟩

def tripleCap (p : SecondFunctionalParameters) : ℝ :=
  (p.kappa1-p.kappa2+2*p.kappa3)*uy p+(2*p.kappa1-p.kappa2+p.kappa3)*uz p+
  (p.S-p.kappa2)*uw p-p.kappa3*ly p*lw p+p.kappa1*ux p*uz p+
  (p.s-p.kappa2)*lx p-2*(p.kappa1-p.kappa3)

def fourCap (p : SecondFunctionalParameters) : ℝ :=
  (p.kappa2+2*p.kappa3)*uz p+(p.kappa2-p.kappa3)*uw p-p.kappa3*lz p*lw p+
  (p.s/2)*(uz p)^2-3*(p.kappa2-p.kappa3)+(p.kappa3+p.s)*uy p*uw p-
  2*(p.kappa3-p.s)*ly p

def highCap (p : SecondFunctionalParameters) : ℝ := uz p*(uw p)^3/(24*(1/p.kappa3))

def costCap (p : SecondFunctionalParameters) : ℝ := Wu04MainTail.cap*tripleCap p+fourCap p+highCap p

theorem polynomials_paid (i : Fin 3) : triplePolynomial (row i)≤tripleCap (row i) ∧
    fourPolynomial (row i)≤fourCap (row i) := by
  obtain ⟨hx,hX,hy,hY,hz,hZ,hw,hW,hx0,hy0,hz0,hw0⟩ := log_bounds i
  have yw := mul_le_mul hy hw hw0 (hy0.trans hy)
  have xz := mul_le_mul hX hZ (hz0.trans hz) (hx0.trans (hx.trans hX))
  have zw := mul_le_mul hz hw hw0 (hz0.trans hz)
  have YW := mul_le_mul hY hW (hw0.trans hw) (hy0.trans (hy.trans hY))
  have zz := pow_le_pow_left₀ (hz0.trans hz) hZ 2
  have g : MotherPair.AnalyticParameters (row i) := (ActualNineFeedback.coupledRow_geometry i.succ).1
  have h3 : 0≤(row i).kappa3 := (by linarith [g.two_lt_s,g.mother.s_le_kappa3])
  have h1 : 0≤(row i).kappa1 := h3.trans (g.mother.kappa3_lt_kappa2.le.trans g.mother.kappa2_lt_kappa1.le)
  have hs : 0≤(row i).s := by linarith [g.two_lt_s]
  have k32 := g.mother.kappa3_lt_kappa2.le
  have k21 := g.mother.kappa2_lt_kappa1.le
  have s3 := g.mother.s_le_kappa3
  have kS := g.mother.kappa1_le_S
  have a := mul_le_mul_of_nonneg_left hY (show 0≤(row i).kappa1-(row i).kappa2+2*(row i).kappa3 by linarith)
  have b := mul_le_mul_of_nonneg_left hZ (show 0≤2*(row i).kappa1-(row i).kappa2+(row i).kappa3 by linarith)
  have c := mul_le_mul_of_nonneg_left hW (show 0≤(row i).S-(row i).kappa2 by linarith)
  have d := mul_le_mul_of_nonneg_left yw h3
  have e := mul_le_mul_of_nonneg_left xz h1
  have f := mul_le_mul_of_nonpos_left hx (show (row i).s-(row i).kappa2≤0 by linarith)
  have a' := mul_le_mul_of_nonneg_left hZ (show 0≤(row i).kappa2+2*(row i).kappa3 by linarith)
  have b' := mul_le_mul_of_nonneg_left hW (show 0≤(row i).kappa2-(row i).kappa3 by linarith)
  have c' := mul_le_mul_of_nonneg_left zw h3
  have d' := mul_le_mul_of_nonneg_left zz (div_nonneg hs (by norm_num : (0:ℝ)≤2))
  have e' := mul_le_mul_of_nonneg_left YW (add_nonneg h3 hs)
  have f' := mul_le_mul_of_nonneg_left hy (show 0≤2*((row i).kappa3-(row i).s) by linarith)
  constructor
  · unfold triplePolynomial tripleCap
    nlinarith only [a,b,c,d,e,f]
  · unfold fourPolynomial fourCap
    nlinarith only [a',b',c',d',e',f']

theorem high_paid (i : Fin 3) : Wu04HighCoupledSupport.U20 (row i)≤highCap (row i) := by
  obtain ⟨_,_,_,_,hz,hZ,hw,hW,_,_,hz0,hw0⟩ := log_bounds i
  have hm := mul_le_mul hZ (pow_le_pow_left₀ (hw0.trans hw) hW 3)
    (pow_nonneg (hw0.trans hw) 3) (hz0.trans (hz.trans hZ))
  have hden : 0≤24*(1/(row i).kappa3) := by
    have hg : MotherPair.AnalyticParameters (row i) := (ActualNineFeedback.coupledRow_geometry i.succ).1
    have h3 : 0<(row i).kappa3 := by linarith [hg.two_lt_s,hg.mother.s_le_kappa3]
    positivity
  exact div_le_div_of_nonneg_right hm hden

theorem complete_paid (i : Fin 3) : ActualNineFeedback.coupledCostMass (row i)≤costCap (row i) := by
  have hc := Wu04RemainingCost.complete_paid i
  have ht := mul_le_mul_of_nonneg_left (polynomials_paid i).1
    (show 0≤Wu04MainTail.cap by norm_num [Wu04MainTail.cap])
  have hf := (polynomials_paid i).2
  have hh := high_paid i
  unfold costCore costCap at *
  linarith only [hc,ht,hf,hh]

end

end Wu04RemainingEnvelope

end

section

-- Source: Wu04RemainingTail

namespace Wu04RemainingTail

open Wu2008DoubleSieve Set MeasureTheory Wu04RemainingCore

open SecondFunctionalJointTail SecondFunctionalGeometricMass SecondFunctionalFourSevenths

noncomputable section

theorem lower_point (i : Fin 3) (j : Fin 6) {φ : ℝ} (hφ : 2≤φ) {t : Fin 3 → ℝ}
    (ht : t∈LowerTripleContinuous.D (1/(row i).S) (1/(row i).kappa1)
      (1/(row i).kappa2) (1/(row i).kappa3) (1/(row i).s) j) :
    LowerTripleContinuous.G φ t*continuousDensity t≤Wu04MainTail.cap*geometricWeight 1 t := by
  have cube := LowerTripleContinuous.D_subset_cube (original_compact i.succ) j ht
  have hp : 0<t 1 := by linarith [(cube 1 (mem_univ 1)).1]
  have gate := Wu04RemainingLower.original_gate i j ht
  have arg : 1/Wu04MainTail.cap≤(φ-(t 0+t 1+t 2))/t 1 := by
    apply (le_div_iff₀ hp).mpr
    linarith only [gate,hφ]
  have cp : 0<Wu04MainTail.cap := by norm_num [Wu04MainTail.cap]
  have hu : 1≤Wu04MainTail.cap*((φ-(t 0+t 1+t 2))/t 1) := by
    have hm := mul_le_mul_of_nonneg_left arg cp.le
    rwa [mul_one_div_cancel cp.ne'] at hm
  rw [LowerTripleContinuous.G_cube_literal hφ cube]
  have h := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (Wu04MainTail.buchstab_le hu) hp.le)
    (continuousDensity_nonneg cube)
  convert h using 1
  unfold geometricWeight
  ring

theorem subdomain_paid (i : Fin 3) (j : Fin 6) {E : Set (Fin 3 → ℝ)}
    (hE : MeasurableSet E)
    (hsub : E⊆LowerTripleContinuous.D (1/(row i).S) (1/(row i).kappa1)
      (1/(row i).kappa2) (1/(row i).kappa3) (1/(row i).s) j)
    {φ : ℝ} (hφ : 2≤φ) (harg : ∀ t∈E,3≤(φ-(t 0+t 1+t 2))/t 1) :
    LowerTripleContinuous.K (1/(row i).S) (1/(row i).kappa1) (1/(row i).kappa2)
      (1/(row i).kappa3) (1/(row i).s) j φ≤Wu04MainTail.cap*lowerMass (row i) j-
      (Wu04MainTail.cap-Wu04ThreeTail.cap)*geometricMass 1 E := by
  classical
  have hc := LowerTripleContinuous.D_subset_cube (original_compact i.succ) j
  have hw := geometricWeight_integrable 1 hc
  have hi := (hw.const_mul Wu04MainTail.cap).sub
    ((hw.indicator hE).const_mul (Wu04MainTail.cap-Wu04ThreeTail.cap))
  have hpoint : ∀ t∈LowerTripleContinuous.D (1/(row i).S) (1/(row i).kappa1)
      (1/(row i).kappa2) (1/(row i).kappa3) (1/(row i).s) j,
      LowerTripleContinuous.G φ t*continuousDensity t≤
      Wu04MainTail.cap*geometricWeight 1 t-
        (Wu04MainTail.cap-Wu04ThreeTail.cap)*E.indicator (geometricWeight 1) t := by
    intro t ht
    by_cases he : t∈E
    · rw [indicator_of_mem he]
      have cube := hc ht
      have hp : 0<t 1 := by linarith [(cube 1 (mem_univ 1)).1]
      have h := mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (Wu04ThreeTail.buchstab_le (harg t he)) hp.le)
        (continuousDensity_nonneg cube)
      rw [LowerTripleContinuous.G_cube_literal hφ cube]
      convert h using 1
      unfold geometricWeight
      ring
    · rw [indicator_of_notMem he,mul_zero,sub_zero]
      exact lower_point i j hφ ht
  have hm := setIntegral_mono_on (LowerTripleContinuous.K_integrable (original_compact i.succ) j φ)
    hi (LowerTripleContinuous.D_measurable _ _ _ _ _ j) hpoint
  change E⊆LowerTripleContinuous.D (1/(SecondFunctionalPositive.parameters i.succ).S)
    (1/(SecondFunctionalPositive.parameters i.succ).kappa1) (1/(SecondFunctionalPositive.parameters i.succ).kappa2)
    (1/(SecondFunctionalPositive.parameters i.succ).kappa3) (1/(SecondFunctionalPositive.parameters i.succ).s) j at hsub
  simp only [Pi.sub_apply] at hm
  rw [integral_sub (hw.const_mul _) ((hw.indicator hE).const_mul _),
    integral_const_mul,integral_const_mul,setIntegral_indicator hE,inter_eq_right.mpr hsub] at hm
  exact hm

end

end Wu04RemainingTail

end

section

-- Source: Wu04RemainingStrongClassical

namespace Wu04RemainingStrongClassical

open Wu2008DoubleSieve Real Wu04RemainingCore

open Wu04WholeCollection Wu04WholePayment Wu04FactorEnvelopes Wu04FactorJPrimitive

noncomputable section

def chainLow (xs : List ℝ) (x : ℝ) : ℝ := pay xs + low (x/xs.prod)

def chainUp (xs : List ℝ) (x : ℝ) : ℝ := upperPay xs + up (x/xs.prod)

theorem chain_bounds (xs : List ℝ) (hx : ∀ t∈xs, (1:ℝ)≤t) {x : ℝ} (hp : 0<x) :
    chainLow xs x≤log x ∧ log x≤chainUp xs x := by
  have hprod : 0<xs.prod := List.prod_pos (fun t ht => lt_of_lt_of_le (by norm_num) (hx t ht))
  have hb := product_bounds xs hx
  have hc := bounds (div_pos hp hprod)
  rw [log_div hp.ne' hprod.ne'] at hc
  unfold chainLow chainUp
  constructor <;> linarith only [hb.2.1,hb.2.2,hc.1,hc.2]

def jS (p : SecondFunctionalParameters) : ℝ :=
  paidJ p.s p.S (chainLow Wu04MainPayment.pS (p.S/p.s))
    (chainLow Wu04MainPayment.qS ((p.S-1)/(p.s-1)))

def jK (p : SecondFunctionalParameters) : ℝ :=
  paidJ p.kappa3 p.kappa1 (chainLow Wu04MainPayment.pK (p.kappa1/p.kappa3))
    (chainLow Wu04MainPayment.qK ((p.kappa1-1)/(p.kappa3-1)))

def lS (p : SecondFunctionalParameters) : ℝ :=
  paidL p.S (chainLow Wu04MainPayment.lS (p.S-2))
    (chainUp Wu04MainPayment.uS ((p.S-1)/2))

def lK (p : SecondFunctionalParameters) : ℝ :=
  paidL p.kappa1 (chainLow Wu04MainPayment.lK (p.kappa1-2))
    (chainUp Wu04MainPayment.uK ((p.kappa1-1)/2))

def certificate (p : SecondFunctionalParameters) : ℝ :=
  jS p+jK p-2*lS p-2*lK p-Wu04RemainingClassical.lCertificate p.kappa2

theorem remaining_j (i : Fin 3) : jS (row i)≤lowerJ (row i).s (row i).S ∧
    jK (row i)≤lowerJ (row i).kappa3 (row i).kappa1 := by
  have hgen {B A : ℝ} (xs ys : List ℝ) (hx : ∀ t∈xs,(1:ℝ)≤t)
      (hy : ∀ t∈ys,(1:ℝ)≤t) (hB : 1<B) (hA : 1<A)
      (ha : 1≤Wu04MainClassical.a B A)
      (hl1 : 0<yl B A (3*Wu04MainClassical.a B A-1))
      (hu1 : 0<yu A A (3*Wu04MainClassical.a B A-1))
      (hl2 : 0<yl B (3*A) (Wu04MainClassical.a B A-3))
      (hu2 : 0<yu A (3*A) (Wu04MainClassical.a B A-3))
      (hc1 : 0≤c1 1 (-4*Wu04MainClassical.a B A) A (3*Wu04MainClassical.a B A-1))
      (hc2 : 0≤c1 (1/3) (-4*Wu04MainClassical.a B A/3) (3*A) (Wu04MainClassical.a B A-3))
      (hq : 0≤chainLow ys ((A-1)/(B-1))) :
      paidJ B A (chainLow xs (A/B)) (chainLow ys ((A-1)/(B-1)))≤lowerJ B A :=
    pay_j hB hA ha hl1 hu1 hl2 hu2 hc1 hc2
      (chain_bounds xs hx (div_pos (by linarith) (by linarith))).1
      (chain_bounds ys hy (div_pos (by linarith) (by linarith))).1 hq
  revert i
  simp only [row,ActualNineFeedback.coupledRow,SecondFunctionalPositive.parameters,
    Fin.forall_fin_succ,Fin.forall_fin_zero,and_true,Matrix.cons_val_zero,Matrix.cons_val_succ]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  all_goals simp only [jS,jK]
  all_goals apply hgen
  all_goals norm_num [Wu04MainPayment.pS,Wu04MainPayment.qS,Wu04MainPayment.pK,Wu04MainPayment.qK,
    SecondFunctionalParameters.row2,SecondFunctionalParameters.row3,SecondFunctionalParameters.row4,
    Wu04MainClassical.a,yl,yu,c1,cubic,chainLow,pay,low,lower,upper,leftFactor,rightFactor,
    SharpLogRecurrence.lowerLog,SharpLogRecurrence.upperLog,JointLogTotalComparison.V]

theorem remaining_l (i : Fin 3) : Wu04FactorLPrimitive.upperL (row i).S≤lS (row i) ∧
    Wu04FactorLPrimitive.upperL (row i).kappa1≤lK (row i) := by
  have g := ActualNineFeedback.coupledRow_geometry i.succ
  have hS : 3≤(row i).S := g.1.three_le_S
  have hK : 3≤(row i).kappa1 := g.2.1
  constructor
  · exact pay_l hS
      (chain_bounds Wu04MainPayment.lS (by norm_num [Wu04MainPayment.lS]) (by linarith)).1
      (chain_bounds Wu04MainPayment.uS (by norm_num [Wu04MainPayment.uS]) (by linarith)).2
  · exact pay_l hK
      (chain_bounds Wu04MainPayment.lK (by norm_num [Wu04MainPayment.lK]) (by linarith)).1
      (chain_bounds Wu04MainPayment.uK (by norm_num [Wu04MainPayment.uK]) (by linarith)).2

theorem complete_paid (i : Fin 3) : certificate (row i)≤Wu08OriginalPsiRecovery.classicalNumerator (row i) := by
  have hj := remaining_j i
  have hl := remaining_l i
  have g := (ActualNineFeedback.coupledRow_geometry i.succ).1
  have h2 : 2<(row i).kappa2 := g.two_lt_s.trans_le (g.mother.s_le_kappa3.trans g.mother.kappa3_lt_kappa2.le)
  have hr := Wu04RemainingClassical.lCertificate_paid h2
  have hc := remaining_classical i
  unfold certificate classicalCore at *
  linarith only [hj.1,hj.2,hl.1,hl.2,hr,hc]

end

end Wu04RemainingStrongClassical

end

section

-- Source: Wu04RemainingStrongThird

namespace Wu04RemainingStrongThird

open Wu2008DoubleSieve Real Set MeasureTheory Wu04RemainingCore

open SecondFunctionalFourSevenths SecondFunctionalGeometricMass SecondFunctionalJointTail

open SecondFunctionalGeometricMass.Elementary Wu04RemainingEnvelope Wu04FullPsiMass

noncomputable section

theorem endpoint_gate (i : Fin 3) : 5/(row i).kappa1+1/(row i).s≤2 := by
  revert i
  simp only [row,ActualNineFeedback.coupledRow,SecondFunctionalPositive.parameters,
    Fin.forall_fin_succ,Fin.forall_fin_zero,and_true,Matrix.cons_val_zero,Matrix.cons_val_succ]
  norm_num [SecondFunctionalParameters.row2,SecondFunctionalParameters.row3,SecondFunctionalParameters.row4]

theorem argument (i : Fin 3) {φ : ℝ} (hφ : 2≤φ) {t : Fin 3 → ℝ}
    (ht : t∈LowerTripleContinuous.D (1/(row i).S) (1/(row i).kappa1)
      (1/(row i).kappa2) (1/(row i).kappa3) (1/(row i).s) 2) :
    3≤(φ-(t 0+t 1+t 2))/t 1 := by
  have hc := LowerTripleContinuous.D_subset_cube (original_compact i.succ) 2 ht
  have hp : 0<t 1 := by linarith [(hc 1 (mem_univ 1)).1]
  change 1/(row i).S≤t 0 ∧ t 0≤1/(row i).kappa1 ∧ 1/(row i).S≤t 1 ∧
    t 1≤1/(row i).kappa1 ∧ 1/(row i).kappa3≤t 2 ∧ t 2≤1/(row i).s ∧ t 0≤t 1 ∧ t 1≤t 2 at ht
  apply (le_div_iff₀ hp).mpr
  have hg : 5*(1/(row i).kappa1)+1/(row i).s≤2 := by
    convert endpoint_gate i using 1
    ring
  linarith only [hφ,hg,ht.2.1,ht.2.2.2.1,ht.2.2.2.2.2.1]

theorem mass_exact (i : Fin 3) : lowerMass (row i) 2 =
    w (row i)*((row i).S-(row i).kappa1*(1+x (row i))) := by
  obtain ⟨ha,hab,_,_,_,_⟩ := LowerTripleContinuous.mother_compact_parameters (row i)
    (original_mother i.succ) (original_s_ge_two i.succ)
  have hp : 0<1/(row i).S := by linarith
  rw [OriginalBlocks.lowerMass_two_blocks (row i) (original_mother i.succ) (original_s_ge_two i.succ),
    FullReduction.selectedOrderedMass_eq_log (1:Fin 2) hp hab]
  norm_num only [Fin.val_one,Nat.factorial,Nat.cast_one,one_mul,div_one]
  rw [logMoment_zero_eq 1 hp hab]
  unfold elementaryMomentZero x w
  simp only [momentPolynomial,Nat.factorial,Nat.cast_one,mul_one,one_div_one_div]
  simp only [one_div,div_inv_eq_mul]
  ring

def massLower (p : SecondFunctionalParameters) : ℝ := lw p*(p.S-p.kappa1*(1+ux p))

def gain (p : SecondFunctionalParameters) : ℝ := (Wu04MainTail.cap-Wu04ThreeTail.cap)*massLower p

theorem factor_nonneg (i : Fin 3) : 0≤(row i).S-(row i).kappa1*(1+ux (row i)) := by
  revert i
  simp only [row,ActualNineFeedback.coupledRow,SecondFunctionalPositive.parameters,
    Fin.forall_fin_succ,Fin.forall_fin_zero,and_true,Matrix.cons_val_zero,Matrix.cons_val_succ]
  norm_num [ux,SecondFunctionalParameters.row2,SecondFunctionalParameters.row3,SecondFunctionalParameters.row4,
    Wu04FactorEnvelopes.upper,Wu04FactorEnvelopes.leftFactor,Wu04FactorEnvelopes.rightFactor,
    SharpLogRecurrence.lowerLog,SharpLogRecurrence.upperLog,JointLogTotalComparison.V]

theorem mass_paid (i : Fin 3) : massLower (row i)≤lowerMass (row i) 2 := by
  rw [mass_exact]
  have hl := log_bounds i
  have g : MotherPair.AnalyticParameters (row i) := (ActualNineFeedback.coupledRow_geometry i.succ).1
  have hk : 0≤(row i).kappa1 := by linarith [g.two_lt_s,g.mother.s_le_kappa3,g.mother.kappa3_lt_kappa2,g.mother.kappa2_lt_kappa1]
  have hm := mul_le_mul_of_nonneg_left hl.2.1 hk
  apply mul_le_mul hl.2.2.2.2.2.2.1 _ (factor_nonneg i)
    (hl.2.2.2.2.2.2.2.2.2.2.2.trans hl.2.2.2.2.2.2.1)
  linarith only [hm]

theorem kernel_paid (i : Fin 3) {φ : ℝ} (hφ : 2≤φ) :
    LowerTripleContinuous.K (1/(row i).S) (1/(row i).kappa1) (1/(row i).kappa2)
      (1/(row i).kappa3) (1/(row i).s) 2 φ≤Wu04MainTail.cap*lowerMass (row i) 2-gain (row i) := by
  have h := Wu04RemainingTail.subdomain_paid i 2 (LowerTripleContinuous.D_measurable _ _ _ _ _ 2)
    (Subset.refl _) hφ (fun _ ht => argument i hφ ht)
  have hm := mul_le_mul_of_nonneg_left (mass_paid i) (sub_nonneg.mpr Wu04ThreeTail.cap_lt_main.le)
  unfold gain
  change _≤Wu04MainTail.cap*lowerMass (row i) 2-
    (Wu04MainTail.cap-Wu04ThreeTail.cap)*lowerMass (row i) 2 at h
  linarith only [h,hm]

end

end Wu04RemainingStrongThird

end

section

-- Source: Wu04RemainingStrongPrefixCost

namespace Wu04RemainingStrongPrefixCost

open Wu2008DoubleSieve ActualNineFeedback NodeExtension Wu08OriginalPsiRecovery

open Wu04RemainingCore SecondFunctionalFourSevenths SecondFunctionalJointTail

open SecondFunctionalGeometricMass

open scoped BigOperators

noncomputable section

def costCap (p : SecondFunctionalParameters) : ℝ :=
  Wu04RemainingEnvelope.costCap p-Wu04RemainingStrongThird.gain p

theorem six_paid (i : Fin 3) {φ : ℝ} (hφ : 2≤φ) :
    (∑ j : Fin 6, LowerTripleContinuous.K (1/(row i).S) (1/(row i).kappa1)
      (1/(row i).kappa2) (1/(row i).kappa3) (1/(row i).s) j φ) ≤
    Wu04MainTail.cap*(∑ j : Fin 6, lowerMass (row i) j)-Wu04RemainingStrongThird.gain (row i) := by
  have hp (j : Fin 6) : LowerTripleContinuous.K (1/(row i).S) (1/(row i).kappa1)
      (1/(row i).kappa2) (1/(row i).kappa3) (1/(row i).s) j φ ≤
      Wu04MainTail.cap*lowerMass (row i) j-
        (if j=2 then Wu04RemainingStrongThird.gain (row i) else 0) := by
    by_cases hj : j=2
    · subst j
      simpa only [ite_true] using Wu04RemainingStrongThird.kernel_paid i hφ
    · simpa only [hj,ite_false,sub_zero] using Wu04RemainingLower.lower_paid i j hφ
  have hs := Finset.sum_le_sum (fun j (_ : j∈(Finset.univ : Finset (Fin 6))) => hp j)
  simpa only [Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true] using hs

theorem joint_paid (i : Fin 3) {φ : ℝ} (hφ : 2≤φ) :
    SecondFunctionalCoupled.kernel (row i) φ ≤
      Wu04RemainingCost.jointCore (row i)-Wu04RemainingStrongThird.gain (row i) := by
  have hl := six_paid i hφ
  have hf := Finset.sum_le_sum (fun j (_ : j∈(Finset.univ : Finset (Fin 4))) =>
    four_mass_bound (row i) (original_mother i.succ) (original_s_ge_two i.succ) φ j)
  have hh := Wu04CoupledCostProducer.original_high_le_U20 i.succ φ
  change Wu04HighCoupledSupport.highKernel (row i) φ≤Wu04HighCoupledSupport.U20 (row i) at hh
  unfold SecondFunctionalCoupled.kernel Wu04RemainingCost.jointCore
    Wu04HighCoupledSupport.highKernel at *
  linarith only [hl,hf,hh]

theorem complete_paid (i : Fin 3) : coupledCostMass (row i)≤costCap (row i) := by
  have hc := original_cost_of_pointwise (fun _ hφ => Wu04RemainingGamma.remaining_omega i hφ)
    (fun _ hφ => joint_paid i hφ)
  have he := Wu04RemainingCost.complete_identity (row i) (original_mother i.succ)
    (original_s_ge_two i.succ)
  have ht := mul_le_mul_of_nonneg_left (Wu04RemainingEnvelope.polynomials_paid i).1
    (show 0≤Wu04MainTail.cap by norm_num [Wu04MainTail.cap])
  have hf := (Wu04RemainingEnvelope.polynomials_paid i).2
  have hh := Wu04RemainingEnvelope.high_paid i
  have hb : Wu04RemainingCost.costCore (row i)≤Wu04RemainingEnvelope.costCap (row i) := by
    unfold Wu04RemainingCost.costCore Wu04RemainingEnvelope.costCap
    linarith only [ht,hf,hh]
  unfold costCap
  linarith only [hc,he,hb]

theorem actual_remaining (i : Fin 3) {δ : ℝ} (hd : 0<δ) (hh : δ≤1/10) :
    Wu04RemainingStrongClassical.certificate (row i)/5-2*costCap (row i)/(5*(1-2*δ))+
      coupledFeedback (row i) (actualNine δ)≤wuImprovementLimit true δ (row i).s :=
  actual_of_paid (coupledRow_geometry i.succ) (Wu04RemainingStrongClassical.complete_paid i)
    (complete_paid i) hd hh

end

end Wu04RemainingStrongPrefixCost

end

section

-- Source: Wu04RemainingStrongGamma

namespace Wu04RemainingStrongGamma

open Wu2008DoubleSieve Set MeasureTheory Real Wu04RemainingCore

open SecondFunctionalGeometricMass SecondFunctionalJointTail

noncomputable section

def lo (i : Fin 3) : ℝ := 1/(row i).kappa1

def hi (i : Fin 3) : ℝ := 1/(row i).kappa3

def cut (i : Fin 3) : ℝ := (2-hi i)/5

theorem geometry (i : Fin 3) : 1/10≤lo i ∧ 0<lo i ∧ lo i<cut i ∧ cut i<hi i := by
  revert i
  simp only [lo,hi,cut,row,ActualNineFeedback.coupledRow,SecondFunctionalPositive.parameters,
    Fin.forall_fin_succ,Fin.forall_fin_zero,and_true,Matrix.cons_val_zero,Matrix.cons_val_succ]
  norm_num [SecondFunctionalParameters.row2,SecondFunctionalParameters.row3,SecondFunctionalParameters.row4]

theorem deficit_nonneg (i : Fin 3) {φ a b c : ℝ} (hφ : 2≤φ)
    (ha : a∈Icc (lo i) (hi i)) (hb : b∈Icc (lo i) (hi i))
    (hc : c∈Icc (lo i) (hi i)) : 0≤Wu04RecoverGamma.D φ a b c := by
  have g := geometry i
  have hk := Wu04RemainingGamma.kernel_paid hφ (Wu04RemainingGamma.original_gates i).2.2
    (g.2.1.trans_le ha.1) (g.2.1.trans_le hb.1) (g.2.1.trans_le hc.1) ha.2 hb.2 hc.2
  unfold Wu04RecoverGamma.D Wu04RecoverGamma.W
  rw [Omega3ElementaryRegularity.extension_eq (g.1.trans ha.1) (g.1.trans hb.1) (g.1.trans hc.1),
    omega3XIntegralKernelExtension_eq (g.1.trans ha.1) (g.1.trans hb.1) (g.1.trans hc.1)]
  linarith only [hk]

theorem deficit_small (i : Fin 3) {φ a b c : ℝ} (hφ : 2≤φ)
    (ha : a∈Icc (lo i) (cut i)) (hb : b∈Icc a (cut i))
    (hc : c∈Icc (cut i) (hi i)) :
    Wu04RecoverGamma.d*Wu04RecoverGamma.W a b c≤Wu04RecoverGamma.D φ a b c := by
  have g := geometry i
  have hb0 := (g.2.1.trans_le ha.1).trans_le hb.1
  have hu : 3≤(φ-a-b-c)/b := by
    apply (le_div_iff₀ hb0).mpr
    have hr := hb.2
    unfold cut at hr
    linarith only [hφ,hb.1,hr,hc.2]
  have hd := div_le_div_of_nonneg_right (Wu04ThreeTail.buchstab_le hu)
    (show 0≤a*b^2*c by
      have ha0 := g.2.1.trans_le ha.1
      have hc0 := (g.2.1.trans g.2.2.1).trans_le hc.1
      positivity)
  unfold Wu04RecoverGamma.D Wu04RecoverGamma.W Wu04RecoverGamma.d
  rw [Omega3ElementaryRegularity.extension_eq (g.1.trans ha.1)
      ((g.1.trans ha.1).trans hb.1) ((g.1.trans g.2.2.1.le).trans hc.1),
    omega3XIntegralKernelExtension_eq (g.1.trans ha.1)
      ((g.1.trans ha.1).trans hb.1) ((g.1.trans g.2.2.1.le).trans hc.1)]
  unfold omega3XIntegralKernel
  simp only [div_eq_mul_inv] at hd ⊢
  nlinarith only [hd]

private theorem wu1397_continuous_slice {G : ℝ × ℝ → ℝ} (h : Continuous G) (a : ℝ) :
    Continuous (fun b : ℝ => G (a,b)) := by
  simpa only [Function.comp_def] using
    (Continuous.comp (g := G) (f := fun b : ℝ => (a,b)) h
      (continuous_const.prodMk continuous_id))

private theorem wu1397_continuous_last {G : ℝ → ℝ → ℝ → ℝ}
    (h : Continuous (fun p : ℝ × ℝ × ℝ => G p.1 p.2.1 p.2.2)) (a b : ℝ) :
    Continuous (G a b) := by
  simpa only [Function.comp_def, Prod.fst, Prod.snd] using
    (Continuous.comp (g := fun p : ℝ × ℝ × ℝ => G p.1 p.2.1 p.2.2)
      (f := fun c : ℝ => (a,b,c)) h
      (continuous_const.prodMk (continuous_const.prodMk continuous_id)))

private theorem wu1397_continuous_reassoc {G : ℝ → ℝ → ℝ → ℝ}
    (h : Continuous (fun p : ℝ × ℝ × ℝ => G p.1 p.2.1 p.2.2)) :
    Continuous (fun p : (ℝ × ℝ) × ℝ => G p.1.1 p.1.2 p.2) := by
  simpa only [Function.comp_def, Prod.fst, Prod.snd] using
    (Continuous.comp (g := fun p : ℝ × ℝ × ℝ => G p.1 p.2.1 p.2.2)
      (f := fun p : (ℝ × ℝ) × ℝ => (p.1.1,p.1.2,p.2)) h
      (continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd)))

theorem ordered_restrict {l r h : ℝ} (hlr : l≤r) (hrh : r≤h)
    {F : ℝ→ℝ→ℝ→ℝ} (hF : Continuous (fun p : ℝ×ℝ×ℝ => F p.1 p.2.1 p.2.2))
    (hn : ∀ a∈Icc l h,∀ b∈Icc a h,∀ c∈Icc b h,0≤F a b c) :
    (∫ a in l..r, ∫ b in a..r, ∫ c in r..h, F a b c)≤
    ∫ a in l..h, ∫ b in a..h, ∫ c in b..h, F a b c := by
  have ci (a b : ℝ) : Continuous (F a b) := wu1397_continuous_last (G := F) hF a b
  have cm : Continuous (fun p : ℝ×ℝ => ∫ c in p.2..h, F p.1 p.2 c) :=
    Omega3ElementaryRegularity.continuous_moving
      (wu1397_continuous_reassoc (G := F) hF)
      continuous_snd continuous_const
  have cb : Continuous (fun p : ℝ×ℝ => ∫ c in r..h, F p.1 p.2 c) :=
    Omega3ElementaryRegularity.continuous_moving
      (wu1397_continuous_reassoc (G := F) hF)
      continuous_const continuous_const
  have co : Continuous (fun a => ∫ b in a..h, ∫ c in b..h, F a b c) :=
    Omega3ElementaryRegularity.continuous_moving cm continuous_id continuous_const
  have cr : Continuous (fun a => ∫ b in a..r, ∫ c in r..h, F a b c) :=
    Omega3ElementaryRegularity.continuous_moving cb continuous_id continuous_const
  have inner (a b : ℝ) (ha : a∈Icc l r) (hb : b∈Icc a r) :
      (∫ c in r..h,F a b c)≤∫ c in b..h,F a b c :=
    Wu04RecoverGamma.subinterval hb.2 hrh le_rfl
      (fun _ hc => hn a ⟨ha.1,ha.2.trans hrh⟩ b ⟨hb.1,hb.2.trans hrh⟩ _ hc)
      ((ci a b).intervalIntegrable _ _)
  have middle (a : ℝ) (ha : a∈Icc l r) :
      (∫ b in a..r,∫ c in r..h,F a b c)≤∫ b in a..h,∫ c in b..h,F a b c := by
    have cb' : Continuous (fun b => ∫ c in r..h,F a b c) := wu1397_continuous_slice cb a
    have cm' : Continuous (fun b => ∫ c in b..h,F a b c) := wu1397_continuous_slice cm a
    exact (intervalIntegral.integral_mono_on ha.2 (cb'.intervalIntegrable _ _)
      (cm'.intervalIntegrable _ _) (fun _ hb => inner a _ ha hb)).trans
      (Wu04RecoverGamma.subinterval le_rfl ha.2 hrh
        (fun b hb => intervalIntegral.integral_nonneg hb.2
          (fun c hc => hn a ⟨ha.1,ha.2.trans hrh⟩ b hb c hc)) (cm'.intervalIntegrable _ _))
  exact (intervalIntegral.integral_mono_on hlr (cr.intervalIntegrable _ _)
    (co.intervalIntegrable _ _) middle).trans
    (Wu04RecoverGamma.subinterval le_rfl hlr hrh
      (fun a ha => intervalIntegral.integral_nonneg ha.2
        (fun b hb => intervalIntegral.integral_nonneg hb.2 (fun c hc => hn a ha b hb c hc)))
      (co.intervalIntegrable _ _))

theorem deficit_paid (i : Fin 3) {φ : ℝ} (hφ : 2≤φ) :
    Wu04RecoverGamma.d*(∫ a in lo i..cut i, ∫ b in a..cut i,
      ∫ c in cut i..hi i,Wu04RecoverGamma.W a b c) ≤
    ∫ a in lo i..hi i,∫ b in a..hi i,∫ c in b..hi i,Wu04RecoverGamma.D φ a b c := by
  let F := Wu04RecoverGamma.D φ
  let W := Wu04RecoverGamma.W
  have g := geometry i
  have cmD : Continuous (fun p : ℝ×ℝ => ∫ c in cut i..hi i,F p.1 p.2 c) :=
    Omega3ElementaryRegularity.continuous_moving
      (wu1397_continuous_reassoc (G := F) (Wu04RecoverGamma.D_cont φ)) continuous_const continuous_const
  have cmW : Continuous (fun p : ℝ×ℝ => ∫ c in cut i..hi i,W p.1 p.2 c) :=
    Omega3ElementaryRegularity.continuous_moving
      (wu1397_continuous_reassoc (G := W) Wu04RecoverGamma.W_cont) continuous_const continuous_const
  have coD : Continuous (fun a => ∫ b in a..cut i, ∫ c in cut i..hi i,F a b c) := Omega3ElementaryRegularity.continuous_moving cmD continuous_id (continuous_const (y:=cut i))
  have coW : Continuous (fun a => ∫ b in a..cut i, ∫ c in cut i..hi i,W a b c) := Omega3ElementaryRegularity.continuous_moving cmW continuous_id (continuous_const (y:=cut i))
  have inner (a b : ℝ) (ha : a∈Icc (lo i) (cut i)) (hb : b∈Icc a (cut i)) :
      Wu04RecoverGamma.d*(∫ c in cut i..hi i,W a b c)≤∫ c in cut i..hi i,F a b c := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on g.2.2.2.le
      (((wu1397_continuous_last (G := W) (Wu04RecoverGamma.W_cont) a b).const_mul _).intervalIntegrable _ _)
      ((wu1397_continuous_last (G := F) (Wu04RecoverGamma.D_cont φ) a b).intervalIntegrable _ _)
      (fun c hc => deficit_small i hφ ha hb hc)
  have middle (a : ℝ) (ha : a∈Icc (lo i) (cut i)) :
      Wu04RecoverGamma.d*(∫ b in a..cut i,∫ c in cut i..hi i,W a b c)≤
      ∫ b in a..cut i,∫ c in cut i..hi i,F a b c := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on ha.2
      (((wu1397_continuous_slice cmW a).const_mul _).intervalIntegrable _ _)
      ((wu1397_continuous_slice cmD a).intervalIntegrable _ _) (fun b hb => inner a b ha hb)
  have hsmall : Wu04RecoverGamma.d*(∫ a in lo i..cut i,∫ b in a..cut i,
      ∫ c in cut i..hi i,W a b c)≤∫ a in lo i..cut i,∫ b in a..cut i,
      ∫ c in cut i..hi i,F a b c := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on g.2.2.1.le
      ((coW.const_mul _).intervalIntegrable _ _) (coD.intervalIntegrable _ _) middle
  exact hsmall.trans (ordered_restrict g.2.2.1.le g.2.2.2.le (Wu04RecoverGamma.D_cont φ)
    (fun a ha b hb c hc => deficit_nonneg i hφ ha ⟨ha.1.trans hb.1,hb.2⟩
      ⟨(ha.1.trans hb.1).trans hc.1,hc.2⟩))

end

end Wu04RemainingStrongGamma

end
