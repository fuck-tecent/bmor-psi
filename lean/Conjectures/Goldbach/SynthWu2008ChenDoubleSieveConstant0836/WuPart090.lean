import Mathlib
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart088
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart089

-- Adapted from subfish-zhou/goldbach-lean, Apache-2.0.

section

-- Source: MathlibNt.Wu2008DoubleSieve.TruncatedElevenSeventhEighthClassicalLower

namespace Wu2008DoubleSieve.TruncatedElevenSeventhEighthClassicalLower

open Finset Real SingleUpperCounts SingleUpperClassicalLimit

open scoped Classical

theorem truncated_fixed_seventh_eighth_classical_lower {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℕ, 512 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      (24*wuLowerCoefficient (1/(2*truncatedSixthLowerAlpha)) +
        8*wuLowerCoefficient (1/(2*truncatedSixthLowerBeta)) + fifthPairFlin +
        truncatedSixthLowerF6lin + 47/481250 -
        Glin (1/3) - Glin truncatedSixthLowerSigma - 8*J9 -
        16*SeventhEighth.J7 - 8*SeventhEighth.J8 - ε)*
          wuSingularSeries N*N/log N^(2 : ℕ) -
        ((TruncatedFourPhysical.Physical10 N).card : ℝ) -
        ((TruncatedFourPhysical.Physical11 N).card : ℝ) ≤
      (truncatedSixthFixedExpression N : ℝ) := by
  obtain ⟨T1, hT1, h1⟩ :=
    TruncatedElevenAllPhysicalLower.truncated_fixed_all_physical_lower (half_pos hε)
  obtain ⟨T2, _, h2⟩ := SeventhEighth.seventh_eighth_weighted_classical_upper (half_pos hε)
  refine ⟨max T1 T2, hT1.trans (le_max_left _ _), ?_⟩
  intro N hN he
  have ha := h1 N ((le_max_left T1 T2).trans hN) he
  have hb := h2 N ((le_max_right T1 T2).trans hN) he
  ring_nf at ha hb ⊢
  linarith only [ha, hb]

end Wu2008DoubleSieve.TruncatedElevenSeventhEighthClassicalLower

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.HighSixPsiIntegral

namespace Wu2008DoubleSieve.HighSix

open Real

theorem C6_psi_integral_upper {δ ε : ℝ} (hδ : 0 < δ) (hδhi : δ ≤ 1/100)
    (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      C6 N ≤ (4*(1-firstFunctionalGainPsi δ s S)*
        (∫ t in left..right, 1/(t*(1/2-δ-t))))*truncatedSixthMassScale N+
          ε*truncatedSixthMassScale N := by
  let c := 1-firstFunctionalGainPsi δ s S
  let η := ε/(2*(|c|+1))
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨T1,hT14,hT1⟩ := C6_psi_B6_upper hδ hδhi (half_pos hε)
  obtain ⟨T2,_,hT2⟩ := B6_integral_error hδ hδhi hη
  refine ⟨max T1 T2,hT14.trans (le_max_left _ _),?_⟩
  intro N hN he
  have hc := hT1 N (by omega) he
  have hb := hT2 N (by omega) he
  have hs : 0 ≤ truncatedSixthMassScale N := by
    unfold truncatedSixthMassScale
    have := (wuSingularSeries_pos N (show 0 < N by omega)).le
    positivity
  have hpay : |c| *η ≤ ε/2 := by
    have heq : 2*(|c|+1)*η = ε := by dsimp [η]; field_simp
    nlinarith only [heq,hη.le]
  have hdiff : c*(B6 N δ-4*primeIntegral δ*truncatedSixthMassScale N) ≤
      (ε/2)*truncatedSixthMassScale N := by
    calc
      _ ≤ |c*(B6 N δ-4*primeIntegral δ*truncatedSixthMassScale N)| := le_abs_self _
      _ = |c| *|B6 N δ-4*primeIntegral δ*truncatedSixthMassScale N| := abs_mul _ _
      _ ≤ |c| *(η*truncatedSixthMassScale N) := mul_le_mul_of_nonneg_left hb (abs_nonneg c)
      _ = (|c| *η)*truncatedSixthMassScale N := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hpay hs
  change C6 N ≤ c*B6 N δ+(ε/2)*truncatedSixthMassScale N at hc
  change C6 N ≤ (4*c*primeIntegral δ)*truncatedSixthMassScale N+ε*truncatedSixthMassScale N
  nlinarith only [hc,hdiff]

end Wu2008DoubleSieve.HighSix

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.HighSixU3Splice

namespace Wu2008DoubleSieve.HighSix

open Finset Real

open scoped Classical

noncomputable def U3tailCount (N : ℕ) : ℝ :=
  ∑ p ∈ primeWindow N ((N : ℝ)^right) ((N : ℝ)^(1/3 : ℝ)),
    (sieveCount N p N ((N : ℝ)^alpha) : ℝ)

theorem highPrimes_window {N : ℕ} {δ : ℝ} (hN : 2 ≤ N) (hδhi : δ ≤ 1/100) (r : ℝ) :
    SingleUpperSplice.highPrimes N δ r =
      primeWindow N ((N : ℝ)^((1/2-δ)/2)) ((N : ℝ)^r) := by
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hc : (N : ℝ)^truncatedSixthLowerAlpha ≤ (N : ℝ)^((1/2-δ)/2) :=
    rpow_le_rpow_of_exponent_le hNr (by norm_num [truncatedSixthLowerAlpha]; linarith)
  ext p
  simp only [SingleUpperSplice.highPrimes,mem_filter,mem_primeWindow]
  constructor
  · rintro ⟨⟨hpp,hcop,_ha,hr⟩,hl⟩
    exact ⟨hpp,hcop,hl,hr⟩
  · rintro ⟨hpp,hcop,hl,hr⟩
    exact ⟨⟨hpp,hcop,hc.trans hl,hr⟩,hl⟩

theorem U3_high_split_j6 {N : ℕ} {δ : ℝ} (hN : 2 ≤ N) (hδ : 0 < δ)
    (hδhi : δ ≤ 1/100) :
    SingleUpperHighQuadrature.highCount N δ (1/3) =
      SingleUpperHighQuadrature.highCount N δ left+C6 N+U3tailCount N := by
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hcl : (N : ℝ)^((1/2-δ)/2) ≤ (N : ℝ)^left :=
    rpow_le_rpow_of_exponent_le hNr (by norm_num [left]; linarith)
  have hlr : (N : ℝ)^left ≤ (N : ℝ)^right :=
    rpow_le_rpow_of_exponent_le hNr (by norm_num [left,right])
  have hr3 : (N : ℝ)^right ≤ (N : ℝ)^(1/3 : ℝ) :=
    rpow_le_rpow_of_exponent_le hNr (by norm_num [right])
  have h1 := sum_primeWindow_split N hcl (hlr.trans hr3)
    (fun p => sieveCount N p N ((N : ℝ)^alpha))
  have h2 := sum_primeWindow_split N hlr hr3
    (fun p => sieveCount N p N ((N : ℝ)^alpha))
  rw [h2] at h1
  have hR := congrArg (fun x : ℤ => (x : ℝ)) h1
  push_cast at hR
  unfold SingleUpperHighQuadrature.highCount C6 U3tailCount P
  rw [highPrimes_window hN hδhi,highPrimes_window hN hδhi]
  have ha : truncatedSixthLowerAlpha = alpha := by norm_num [truncatedSixthLowerAlpha,alpha]
  rw [ha]
  linarith only [hR]

theorem U3_high_j6_inserted {δ ε : ℝ} (hδ : 0 < δ) (hδhi : δ ≤ 1/100) (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      SingleUpperHighQuadrature.highCount N δ (1/3) ≤
        (4*(∫ t in ((1/2-δ)/2)..left, SingleUpperQuadrature.weight δ t/t)+
          4*(1-firstFunctionalGainPsi δ s S)*primeIntegral δ+ε)*truncatedSixthMassScale N+
            U3tailCount N := by
  obtain ⟨T1,hT14,hT1⟩ := SingleUpperHighQuadrature.actual_high_classical_upper hδ hδhi (half_pos hε)
  obtain ⟨T2,_,hT2⟩ := C6_psi_integral_upper hδ hδhi (half_pos hε)
  refine ⟨max T1 T2,hT14.trans (le_max_left _ _),?_⟩
  intro N hN he
  have hlow := hT1 N (by omega) he left (by norm_num [left]; linarith) (by norm_num [left])
  have hj6 := hT2 N (by omega) he
  change C6 N ≤ (4*(1-firstFunctionalGainPsi δ s S)*primeIntegral δ)*truncatedSixthMassScale N+
    (ε/2)*truncatedSixthMassScale N at hj6
  rw [U3_high_split_j6 (by omega) hδ hδhi]
  nlinarith only [hlow,hj6]

end Wu2008DoubleSieve.HighSix

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.HighSixTailDensity

namespace Wu2008DoubleSieve.HighSixTail

open Finset Set Real Filter MeasureTheory LiLiuPrereqBuchstab

open SingleUpperCounts SingleUpperSplice SingleUpperNormalization

open SingleUpperQuadrature SingleUpperPrimePayment SingleUpperHighQuadrature

open scoped Classical Topology

open AnalyticNumberTheory.LargeSieve.Bombieri1965Richert418

open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne

noncomputable def tailPrimes (N : ℕ) : Finset ℕ :=
  primeWindow N ((N : ℝ)^HighSix.right) ((N : ℝ)^(1/3 : ℝ))

theorem tail_high {N p : ℕ} {δ : ℝ} (hN : 2 ≤ N) (hδ : 0 ≤ δ)
    (hp : p ∈ tailPrimes N) : p ∈ highPrimes N δ (1/3) := by
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  obtain ⟨hpp,hcop,hl,hr⟩ := mem_primeWindow.mp hp
  apply mem_filter.mpr
  constructor
  · exact mem_primeWindow.mpr ⟨hpp,hcop,
      (rpow_le_rpow_of_exponent_le hn (by norm_num [truncatedSixthLowerAlpha,HighSix.right])).trans hl,hr⟩
  · exact (rpow_le_rpow_of_exponent_le hn (by norm_num [HighSix.right]; linarith)).trans hl

noncomputable def tailDensityMass (N : ℕ) (δ ρ : ℝ) : ℝ :=
  ∑ p ∈ tailPrimes N,
    (logarithmicIntegral N / (Nat.totient p : ℝ)) *
      ((jr1965F (((1/2-δ)-log (p : ℝ)/log (N : ℝ))/truncatedSixthLowerAlpha)+ρ) *
        localSieveProduct N ((N : ℝ)^truncatedSixthLowerAlpha))

theorem tail_finite_upper {N : ℕ} {δ : ℝ}
    (hN : 2 ≤ N) (hδ : 0 ≤ δ) (hδhi : δ ≤ 1/100) :
    HighSix.U3tailCount N ≤
    (∑ p ∈ tailPrimes N,
      (logarithmicIntegral N / (Nat.totient p : ℝ)) *
        ordinaryRosserMainSum true N p (wuVariableRosserLevel N δ p)
          ((N : ℝ)^truncatedSixthLowerAlpha)) +
    ∑ p ∈ tailPrimes N,
      ordinaryRosserRemainder true N p (wuVariableRosserLevel N δ p)
        ((N : ℝ)^truncatedSixthLowerAlpha) := by
  have ha : HighSix.alpha = truncatedSixthLowerAlpha := by
    norm_num [HighSix.alpha,truncatedSixthLowerAlpha]
  unfold HighSix.U3tailCount
  rw [ha, ← sum_add_distrib]
  apply sum_le_sum
  intro p hp
  have hpw := (mem_filter.mp (tail_high hN hδ hp)).1
  have hg := full_level_geometry hN hδhi (le_refl (1/3 : ℝ)) hpw
  rw [← source_count (mem_primeWindow.mp hpw).1 (mem_primeWindow.mp hpw).2.2.1]
  exact ordinaryRosser_upper_finite hg.1 hg.2.2

theorem actual_tail_density {δ ρ ε : ℝ} (hδ : 0 < δ)
    (hδhi : δ ≤ 1/100) (hρ : 0 < ρ) (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      HighSix.U3tailCount N ≤ tailDensityMass N δ ρ + ε * truncatedSixthMassScale N := by
  obtain ⟨TB,hTB4,hBV⟩ := masked_remainder_small hδ hε
  obtain ⟨TD,_,hD⟩ := high_prime_density hδ.le hδhi hρ
  refine ⟨max TB TD,hTB4.trans (le_max_left _ _),?_⟩
  intro N hN he
  have hNB : TB ≤ N := (le_max_left _ _).trans hN
  have hND : TD ≤ N := (le_max_right _ _).trans hN
  have hN4 := hTB4.trans hNB
  have hli : 0 ≤ logarithmicIntegral N :=
    MathlibNt.SieveTheory.LiuWeight.liuLogarithmicIntegral_nonneg 0 le_rfl
      (by exact_mod_cast (show 2 ≤ N by omega))
  have hmain : (∑ p ∈ tailPrimes N,
      (logarithmicIntegral N / (Nat.totient p : ℝ)) *
        ordinaryRosserMainSum true N p (wuVariableRosserLevel N δ p)
          ((N : ℝ)^truncatedSixthLowerAlpha)) ≤ tailDensityMass N δ ρ := by
    apply sum_le_sum
    intro p hp
    have hh := mem_filter.mp (tail_high (by omega) hδ.le hp)
    exact mul_le_mul_of_nonneg_left (hD N hND he (1/3) le_rfl p hh.1 hh.2)
      (div_nonneg hli (Nat.cast_nonneg _))
  have hrem := hBV N hNB (tailPrimes N) (fun p hp => by
    have hw := mem_primeWindow.mp (mem_filter.mp (tail_high (by omega) hδ.le hp)).1
    exact ⟨hw.1,hw.2.1,hw.2.2.1⟩)
  have hf := tail_finite_upper (δ := δ) (by omega : 2 ≤ N) hδ.le hδhi
  linarith [le_abs_self (∑ p ∈ tailPrimes N,
    ordinaryRosserRemainder true N p (wuVariableRosserLevel N δ p)
      ((N : ℝ)^truncatedSixthLowerAlpha))]

end Wu2008DoubleSieve.HighSixTail

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.HighSixTailNormalization

namespace Wu2008DoubleSieve.HighSixTail

open Finset Set Real Filter MeasureTheory LiLiuPrereqBuchstab

open SingleUpperCounts SingleUpperSplice SingleUpperNormalization

open SingleUpperQuadrature SingleUpperPrimePayment SingleUpperHighQuadrature

open scoped Classical Topology

open AnalyticNumberTheory.LargeSieve.Bombieri1965Richert418

open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne

theorem tail_density_normalized {δ τ : ℝ} (hδ : 0 ≤ δ)
    (hδhi : δ ≤ 1/100) (hτ : 0 < τ) (hτ1 : τ ≤ 1) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      tailDensityMass N δ (exp eulerMascheroniConstant*τ/2) ≤
        (4*logarithmicIntegral N*wuSingularSeries N/log N) *
          ∑ p ∈ tailPrimes N,
            (wuUpperCoefficient (((1/2-δ)-log (p : ℝ)/log N)/truncatedSixthLowerAlpha)+6*τ) /
              ((Nat.totient p : ℝ)*((1/2-δ)-log (p : ℝ)/log N)) := by
  obtain ⟨T, hT4, hT⟩ := local_product_upper hτ
  refine ⟨T, hT4, ?_⟩
  intro N hN he
  have hN4 := hT4.trans hN
  have hNr : (1 : ℝ) < N := by exact_mod_cast (show 2 ≤ N by omega)
  have hN0 : (0 : ℝ) < N := by linarith
  have hlog : 0 < log (N : ℝ) := log_pos hNr
  have ha : 0 < truncatedSixthLowerAlpha := by norm_num [truncatedSixthLowerAlpha]
  have hC : 0 ≤ wuSingularSeries N := (wuSingularSeries_pos N (by omega)).le
  have hli : 0 ≤ logarithmicIntegral N :=
    MathlibNt.SieveTheory.LiuWeight.liuLogarithmicIntegral_nonneg 0 le_rfl
      (by exact_mod_cast (show 2 ≤ N by omega))
  unfold tailDensityMass
  rw [mul_sum]
  apply sum_le_sum
  intro p hp
  have hhigh := mem_filter.mp (tail_high (by omega) hδ hp)
  have hpw := hhigh.1
  have hp0 := (mem_primeWindow.mp hpw).1.pos
  have hpr : (0 : ℝ) < p := by exact_mod_cast hp0
  have hs := high_prime_s_bounds (by omega) hδ hδhi (le_refl (1/3 : ℝ)) hpw hhigh.2
  have hs0 : 0 < ((1/2-δ)-log (p : ℝ)/log N)/truncatedSixthLowerAlpha := by linarith
  have hc : 0 < (1/2-δ)-log (p : ℝ)/log N := (div_pos_iff_of_pos_right ha).mp hs0
  have hleq : log ((N : ℝ)^(1/2-δ)/(p : ℝ)) =
      ((1/2-δ)-log (p : ℝ)/log N)*log N := by
    rw [log_div (rpow_pos_of_pos hN0 _).ne' hpr.ne', log_rpow hN0]
    field_simp
  have hlp : 0 < log ((N : ℝ)^(1/2-δ)/(p : ℝ)) := by rw [hleq]; positivity
  have hloc := hT N hN he
  rw [local_normalization_identity (by omega) hp0 hs0] at hloc
  have hF : 0 ≤ jr1965F (((1/2-δ)-log (p : ℝ)/log N)/truncatedSixthLowerAlpha) +
      exp eulerMascheroniConstant*τ/2 := by
    have := jr1965F_pos hs0
    positivity
  have hb := (mul_le_mul_of_nonneg_left hloc hF).trans
    (canonical_upper_extended_normalization_budget (by linarith : 1 ≤
      ((1/2-δ)-log (p : ℝ)/log N)/truncatedSixthLowerAlpha) hs.2 hC hlp hτ.le hτ1)
  have hh := mul_le_mul_of_nonneg_left hb (div_nonneg hli (Nat.cast_nonneg (Nat.totient p)))
  change _ ≤ (logarithmicIntegral N / (Nat.totient p : ℝ))*
    ((wuUpperCoefficient (((1/2-δ)-log (p : ℝ)/log N)/truncatedSixthLowerAlpha)+6*τ)*
      (4*wuSingularSeries N/log ((N : ℝ)^(1/2-δ)/(p : ℝ)))) at hh
  rw [hleq] at hh
  convert hh using 1
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

end Wu2008DoubleSieve.HighSixTail

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.HighSixTailPayment

namespace Wu2008DoubleSieve.HighSixTail

open Finset Set Real Filter MeasureTheory LiLiuPrereqBuchstab

open SingleUpperCounts SingleUpperSplice SingleUpperNormalization

open SingleUpperQuadrature SingleUpperPrimePayment SingleUpperHighQuadrature

open scoped Classical Topology

open AnalyticNumberTheory.LargeSieve.Bombieri1965Richert418

open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne

theorem tail_subset_closed {N : ℕ} :
    tailPrimes N ⊆ primesIcc ((N : ℝ)^HighSix.right) ((N : ℝ)^(1/3 : ℝ)) := by
  intro p hp
  obtain ⟨hpp,_,hlo,hhi⟩ := mem_primeWindow.mp hp
  exact (mem_primesIcc (rpow_nonneg (Nat.cast_nonneg N) _)).mpr ⟨hpp,hlo,hhi.le⟩

theorem tail_weight_sum_upper {δ τ : ℝ} (hδ : 0 ≤ δ)
    (hδhi : δ ≤ 1/100) (hτ : 0 < τ) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N →
      (∑ p ∈ tailPrimes N,
        (wuUpperCoefficient (((1/2-δ)-log (p : ℝ)/log N)/truncatedSixthLowerAlpha)+6*τ) /
          ((Nat.totient p : ℝ)*((1/2-δ)-log (p : ℝ)/log N))) ≤
        (1+τ)*((∑ p ∈ primesIcc ((N : ℝ)^(HighSix.right)) ((N : ℝ)^(1/3 : ℝ)),
          weight δ (log p/log N)/(p : ℝ)) + 300*τ) := by
  obtain ⟨TD,hTD4,hD⟩ := denominator_payment hτ
  obtain ⟨TM,_hTM4,hM⟩ := reciprocal_mass_bound
  refine ⟨max TD TM, hTD4.trans (le_max_left _ _), ?_⟩
  intro N hN
  have hrlo : HighSix.right ≤ (1/3 : ℝ) := by norm_num [HighSix.right]
  have hrhi : (1/3 : ℝ) ≤ 1/3 := le_rfl
  have hND : TD ≤ N := (le_max_left _ _).trans hN
  have hNM : TM ≤ N := (le_max_right _ _).trans hN
  have hN4 := hTD4.trans hND
  have hN1 : (1 : ℝ) < N := by exact_mod_cast (show 2 ≤ N by omega)
  have hb : (1/15 : ℝ) ≤ HighSix.right := by norm_num [HighSix.right]
  let P := primesIcc ((N : ℝ)^(HighSix.right)) ((N : ℝ)^(1/3 : ℝ))
  have hcoord (p : ℕ) (hp : p ∈ P) : log (p : ℝ)/log N ∈ Icc (1/15 : ℝ) (1/3) := by
    have h := closed_coordinate (by omega : 2 ≤ N) hp
    exact ⟨hb.trans h.1,h.2.trans hrhi⟩
  have hterm (p : ℕ) (hp : p ∈ tailPrimes N) :
      (wuUpperCoefficient (((1/2-δ)-log (p : ℝ)/log N)/truncatedSixthLowerAlpha)+6*τ) /
        ((Nat.totient p : ℝ)*((1/2-δ)-log (p : ℝ)/log N)) ≤
      (1+τ)*(weight δ (log p/log N)/(p : ℝ)+60*τ/(p : ℝ)) := by
    have hpP := tail_subset_closed hp
    have hpp := (mem_primesIcc (rpow_nonneg (Nat.cast_nonneg N) _)).mp hpP
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.1.pos
    have ht := hcoord p hpP
    have hc : (1/10 : ℝ) ≤ (1/2-δ)-log (p : ℝ)/log N := by linarith [ht.2]
    have hc0 : 0 < (1/2-δ)-log (p : ℝ)/log N := by linarith
    have hw := weight_nonneg hδ hδhi ht
    have hden := (hD N hND p hpp.1
      ((rpow_le_rpow_of_exponent_le hN1.le hb).trans hpp.2.1)).2.2
    have herr : 6*τ/((1/2-δ)-log (p : ℝ)/log N) ≤ 60*τ := by
      apply (div_le_iff₀ hc0).mpr
      have h := mul_le_mul_of_nonneg_left hc (show 0 ≤ 60*τ by positivity)
      nlinarith
    have heq :
        (wuUpperCoefficient (((1/2-δ)-log (p : ℝ)/log N)/truncatedSixthLowerAlpha)+6*τ) /
          ((Nat.totient p : ℝ)*((1/2-δ)-log (p : ℝ)/log N)) =
        (weight δ (log p/log N)+6*τ/((1/2-δ)-log (p : ℝ)/log N)) *
          (1/(Nat.totient p : ℝ)) := by
      unfold weight
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    rw [heq]
    calc
      _ ≤ (weight δ (log p/log N)+6*τ/((1/2-δ)-log (p : ℝ)/log N))*((1+τ)/p) :=
        mul_le_mul_of_nonneg_left hden (add_nonneg hw (by positivity))
      _ ≤ (weight δ (log p/log N)+60*τ)*((1+τ)/p) :=
        mul_le_mul_of_nonneg_right (add_le_add le_rfl herr) (by positivity)
      _ = _ := by ring
  calc
    _ ≤ ∑ p ∈ tailPrimes N,
        (1+τ)*(weight δ (log p/log N)/(p : ℝ)+60*τ/(p : ℝ)) := sum_le_sum hterm
    _ ≤ ∑ p ∈ P, (1+τ)*(weight δ (log p/log N)/(p : ℝ)+60*τ/(p : ℝ)) := by
      apply sum_le_sum_of_subset_of_nonneg tail_subset_closed
      intro p hp _
      have hw := weight_nonneg hδ hδhi (hcoord p hp)
      positivity
    _ = (1+τ)*((∑ p ∈ P, weight δ (log p/log N)/(p : ℝ)) +
        60*τ*(∑ p ∈ P, 1/(p : ℝ))) := by
      rw [← mul_sum, sum_add_distrib, mul_sum]
      congr 2
      apply sum_congr rfl
      intro p _
      ring
    _ ≤ _ := by
      have hh := hM N hNM (HighSix.right) (1/3 : ℝ) hb hrlo hrhi
      have hm := mul_le_mul_of_nonneg_left hh (show 0 ≤ 60*τ by positivity)
      apply mul_le_mul_of_nonneg_left _ (by positivity : 0 ≤ 1+τ)
      dsimp [P] at *
      linarith

end Wu2008DoubleSieve.HighSixTail

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.HighSixTailIntegral

namespace Wu2008DoubleSieve.HighSixTail

open Finset Set Real Filter MeasureTheory LiLiuPrereqBuchstab

open SingleUpperCounts SingleUpperSplice SingleUpperNormalization

open SingleUpperQuadrature SingleUpperPrimePayment SingleUpperHighQuadrature

open scoped Classical Topology

open AnalyticNumberTheory.LargeSieve.Bombieri1965Richert418

open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne

theorem tail_integral_nonneg {δ : ℝ} (hδ : 0 ≤ δ) (hδhi : δ ≤ 1/100) :
    0 ≤ ∫ t in HighSix.right..(1/3 : ℝ), weight δ t/t := by
  apply intervalIntegral.integral_nonneg (by norm_num [HighSix.right])
  intro t ht
  have ht' : t ∈ Icc (1/15 : ℝ) (1/3) :=
    ⟨by norm_num [HighSix.right] at ht ⊢; linarith [ht.1],ht.2⟩
  exact div_nonneg (weight_nonneg hδ hδhi ht') (by linarith [ht'.1])

theorem actual_tail_with_tau {δ τ : ℝ} (hδ : 0 < δ)
    (hδhi : δ ≤ 1/100) (hτ : 0 < τ) (hτ1 : τ ≤ 1) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      HighSix.U3tailCount N ≤
        (4*(1+τ)^2*((∫ t in (HighSix.right)..(1/3 : ℝ), weight δ t/t)+301*τ)+τ) *
          truncatedSixthMassScale N := by
  obtain ⟨TA,hTA4,hA⟩ := actual_tail_density hδ hδhi
    (show 0 < exp eulerMascheroniConstant*τ/2 by positivity) hτ
  obtain ⟨TD,_hTD4,hD⟩ := tail_density_normalized hδ.le hδhi hτ hτ1
  obtain ⟨TS,_hTS4,hS⟩ := tail_weight_sum_upper hδ.le hδhi hτ
  obtain ⟨TQ,_hTQ4,hQ⟩ := weighted_prime_quadrature hτ
  obtain ⟨TL,_hTL4,hL⟩ := trueLi_upper hτ
  refine ⟨max TA (max TD (max TS (max TQ TL))),
    hTA4.trans (le_max_left _ _), ?_⟩
  intro N hN he
  have hrlo : HighSix.right ≤ (1/3 : ℝ) := by norm_num [HighSix.right]
  have hrhi : (1/3 : ℝ) ≤ 1/3 := le_rfl
  have hNA : TA ≤ N := (le_max_left _ _).trans hN
  have hND : TD ≤ N := (le_max_left _ _).trans ((le_max_right _ _).trans hN)
  have hNS : TS ≤ N := (le_max_left _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans hN))
  have hNQ : TQ ≤ N := (le_max_left _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hN)))
  have hNL : TL ≤ N := (le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hN)))
  have hN4 := hTA4.trans hNA
  have hlog : 0 < log (N : ℝ) := log_pos (by exact_mod_cast (show 1 < N by omega))
  have hC : 0 ≤ wuSingularSeries N := (wuSingularSeries_pos N (by omega)).le
  have hli : 0 ≤ logarithmicIntegral N :=
    MathlibNt.SieveTheory.LiuWeight.liuLogarithmicIntegral_nonneg 0 le_rfl
      (by exact_mod_cast (show 2 ≤ N by omega))
  have hcoef : 0 ≤ 4*logarithmicIntegral N*wuSingularSeries N/log N := by positivity
  let I := ∫ t in (HighSix.right)..(1/3 : ℝ), weight δ t/t
  have hI : 0 ≤ I := tail_integral_nonneg hδ.le hδhi
  have hquad := (abs_lt.mp (hQ N hNQ δ (HighSix.right) (1/3 : ℝ) hδ.le hδhi
    (by norm_num [HighSix.right]) hrlo hrhi)).2
  have hsum := (hS N hNS).trans
    (mul_le_mul_of_nonneg_left
      (show (∑ p ∈ primesIcc ((N : ℝ)^(HighSix.right)) ((N : ℝ)^(1/3 : ℝ)),
        weight δ (log p/log N)/(p : ℝ)) + 300*τ ≤ I+301*τ by dsimp [I]; linarith)
      (show 0 ≤ 1+τ by positivity))
  have hcoeff : 4*logarithmicIntegral N*wuSingularSeries N/log N ≤
      4*(1+τ)*truncatedSixthMassScale N := by
    calc
      _ ≤ 4*((1+τ)*(N : ℝ)/log N)*wuSingularSeries N/log N := by
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hL N hNL) (by norm_num)) hC)
          hlog.le
      _ = _ := by unfold truncatedSixthMassScale; ring
  have hdensity := (hD N hND he).trans (mul_le_mul_of_nonneg_left hsum hcoef)
  have hpaid := hdensity.trans (mul_le_mul_of_nonneg_right hcoeff
    (show 0 ≤ (1+τ)*(I+301*τ) by positivity))
  have hactual := (hA N hNA he).trans (add_le_add hpaid le_rfl)
  convert hactual using 1; ring

theorem actual_tail_classical_upper {δ ε : ℝ} (hδ : 0 < δ)
    (hδhi : δ ≤ 1/100) (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      HighSix.U3tailCount N ≤
        (4*(∫ t in HighSix.right..(1/3 : ℝ), weight δ t/t)+ε)*truncatedSixthMassScale N := by
  let I := ∫ t in HighSix.right..(1/3 : ℝ), weight δ t/t
  obtain ⟨τ,hτ,hτ1,hbudget⟩ := polynomial_budget
    (show 0 < |I|+1 by positivity) hε
  obtain ⟨T,hT4,hT⟩ := actual_tail_with_tau hδ hδhi hτ hτ1
  refine ⟨T,hT4,?_⟩
  intro N hN he
  have hN4 := hT4.trans hN
  have hC : 0 ≤ wuSingularSeries N := (wuSingularSeries_pos N (by omega)).le
  have hscale : 0 ≤ truncatedSixthMassScale N := by unfold truncatedSixthMassScale; positivity
  exact (hT N hN he).trans (mul_le_mul_of_nonneg_right
    (hbudget I ((le_abs_self I).trans (by linarith))) hscale)

end Wu2008DoubleSieve.HighSixTail

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.HighSixFullU3

namespace Wu2008DoubleSieve.HighSix

open Real Set

open SingleUpperQuadrature SingleUpperHighQuadrature

open SingleUpperCounts SingleUpperSplice SingleUpperClassicalLimit

open SingleUpperClassicalAssembly SingleUpperLowEndpoint

theorem high_integral_split_j6 {δ : ℝ} (hδ : 0 ≤ δ) (hδhi : δ ≤ 1/100) :
    (∫ t in ((1/2-δ)/2)..left, weight δ t/t) + primeIntegral δ +
      (∫ t in right..(1/3 : ℝ), weight δ t/t) =
      ∫ t in ((1/2-δ)/2)..(1/3 : ℝ), weight δ t/t := by
  have hc : (1/15 : ℝ) ≤ (1/2-δ)/2 := by linarith
  have hcl : (1/2-δ)/2 ≤ left := by norm_num [left]; linarith
  have hlr : left ≤ right := by norm_num [left,right]
  have hr3 : right ≤ (1/3 : ℝ) := by norm_num [right]
  have hi1 := density_integrable hδ hδhi hc hcl (hlr.trans hr3)
  have hi2 := density_integrable hδ hδhi (hc.trans hcl) hlr hr3
  have hi3 := density_integrable hδ hδhi ((hc.trans hcl).trans hlr) hr3 le_rfl
  have he : (∫ t in left..right, weight δ t/t) = primeIntegral δ := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hlr] at ht
    dsimp only
    rw [primeWeight_eq_single hδ hδhi ht]
    simp only [primeWeight,div_eq_mul_inv,mul_inv_rev,one_mul]
  rw [← he, intervalIntegral.integral_add_adjacent_intervals hi1 hi2,
    intervalIntegral.integral_add_adjacent_intervals (hi1.trans hi2) hi3]

theorem U3_high_psi_integral_upper {δ ε : ℝ} (hδ : 0 < δ)
    (hδhi : δ ≤ 1/100) (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      highCount N δ (1/3) ≤
        (4*(∫ t in ((1/2-δ)/2)..(1/3 : ℝ), weight δ t/t) -
          4*firstFunctionalGainPsi δ s S*primeIntegral δ+ε)*truncatedSixthMassScale N := by
  obtain ⟨TA,hTA4,hA⟩ := U3_high_j6_inserted hδ hδhi (half_pos hε)
  obtain ⟨TB,_,hB⟩ := HighSixTail.actual_tail_classical_upper hδ hδhi (half_pos hε)
  refine ⟨max TA TB,hTA4.trans (le_max_left _ _),?_⟩
  intro N hN he
  have ha := hA N (by omega) he
  have hb := hB N (by omega) he
  have hs := high_integral_split_j6 hδ.le hδhi
  rw [← hs]
  nlinarith only [ha,hb]

end Wu2008DoubleSieve.HighSix

end

section

-- Source: Wu08FirstPrimeFourGeometry

noncomputable section

open Finset Real

open scoped Classical

open Wu2008DoubleSieve

open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

namespace Wu08FirstPrimeFour

abbrev Long := ℕ × ℕ × ℕ × ℕ

abbrev Physical := TruncatedFourPhysical.Label

def longProduct (t : Long) : ℕ := t.1*t.2.1*t.2.2.1*t.2.2.2

def longPart (x : Physical) : Long := (x.1.2.1,x.1.2.2.1,x.1.2.2.2,x.2)

def shortPart (x : Physical) : ℕ := x.1.1

def firstSwitch (x : Physical) : Long × ℕ := (longPart x,shortPart x)

theorem firstSwitch_injective : Function.Injective firstSwitch := by
  rintro ⟨⟨a,b,c,d⟩,n⟩ ⟨⟨a',b',c',d'⟩,n'⟩ h
  have hlong := congrArg Prod.fst h
  have ha := congrArg Prod.snd h
  have hb := congrArg Prod.fst hlong
  have hc := congrArg (fun t : Long => t.2.1) hlong
  have hd := congrArg (fun t : Long => t.2.2.1) hlong
  have hn := congrArg (fun t : Long => t.2.2.2) hlong
  dsimp only [firstSwitch,longPart,shortPart] at ha hb hc hd hn
  subst a'; subst b'; subst c'; subst d'; subst n'
  rfl

theorem firstProduct (x : Physical) :
    longProduct (longPart x)*shortPart x = fourModulusProduct x.1*x.2 := by
  rcases x with ⟨⟨a,b,c,d⟩,n⟩
  simp only [longProduct,longPart,shortPart,fourModulusProduct]
  ring

def longLabels (N : ℕ) (e : Bool) : Finset Long :=
  ((range (N+1)) ×ˢ (range (N+1)) ×ˢ (range (N+1)) ×ˢ (range (N+1))).filter
    fun t => t.1.Prime ∧ t.1.Coprime N ∧
      t.2.1.Prime ∧ t.2.1.Coprime N ∧ t.2.2.1.Prime ∧ t.2.2.1.Coprime N ∧
      t.1 < t.2.1 ∧ t.2.1 < t.2.2.1 ∧ (t.2.1 : ℝ) < LastPrimeFour.w N ∧
      (e = true → LastPrimeFour.w N ≤ t.2.2.1) ∧
      (t.2.2.1 : ℝ) < (if e then LastPrimeFour.v N / t.2.1 else LastPrimeFour.w N) ∧
      1 < t.2.2.2 ∧ LiLiuPrereqBuchstab.Rough (t.1 : ℝ) t.2.2.2

theorem longLabels_positive {N : ℕ} {e : Bool} {t : Long}
    (ht : t ∈ longLabels N e) :
    0 < t.1 ∧ 0 < t.2.1 ∧ 0 < t.2.2.1 ∧ 0 < t.2.2.2 := by
  obtain ⟨_,hb,_,hc,_,hd,_,_,_,_,_,_,hn,_⟩ := mem_filter.mp ht
  exact ⟨hb.pos,hc.pos,hd.pos,by omega⟩

theorem original_long_mem {N : ℕ} {e : Bool} {x : Physical}
    (hx : x ∈ LastPrimeFour.original N e) : longPart x ∈ longLabels N e := by
  rcases x with ⟨⟨a,b,c,d⟩,n⟩
  obtain ⟨ha,_,_,hb,hbN,hc,hcN,hab,hbc,hcw,hn,hr,hd,hdN,hcd,hwd,hcap,hs,_⟩ :=
    LastPrimeFour.original_data hx
  have hprod : b*c*d*n*a < N := by
    change a*b*c*n*d < N at hs
    nlinarith only [hs]
  have hbpos := hb.pos
  have hcpos := hc.pos
  have hdpos := hd.pos
  have hnpos : 0 < n := by omega
  have hm : 0 < b*c*d*n := by positivity
  have hmN : b*c*d*n ≤ N := (Nat.le_mul_of_pos_right _ ha.pos).trans hprod.le
  have hbN' : b ≤ N := (Nat.le_mul_of_pos_right _ (show 0 < c*d*n by positivity)).trans
    (by simpa only [Nat.mul_assoc] using hmN)
  have hcN' : c ≤ N := (Nat.le_mul_of_pos_right _ (show 0 < b*d*n by positivity)).trans
    (by nlinarith only [hmN])
  have hdN' : d ≤ N := (Nat.le_mul_of_pos_right _ (show 0 < b*c*n by positivity)).trans
    (by nlinarith only [hmN])
  have hnN : n ≤ N := (Nat.le_mul_of_pos_left _ (show 0 < b*c*d by positivity)).trans hmN
  apply mem_filter.mpr
  refine ⟨?_,hb,hbN,hc,hcN,hd,hdN,hbc,hcd,hcw,hwd,hcap,hn,hr⟩
  simp only [longPart,mem_product,mem_range]
  omega

def products (L : Finset Long) : Finset ℕ := L.image longProduct

def alpha (L : Finset Long) (m : ℕ) : ℝ := ((L.filter fun t => longProduct t=m).card : ℝ)

theorem alpha_nonneg (L : Finset Long) (m : ℕ) : 0 ≤ alpha L m := by
  unfold alpha
  positivity

theorem alpha_sum (L : Finset Long) (F : ℕ → ℝ) :
    (∑ t ∈ L, F (longProduct t)) = ∑ m ∈ products L, alpha L m*F m := by
  have h := sum_fiberwise_of_maps_to (s := L) (t := products L) (g := longProduct)
    (fun t ht => mem_image_of_mem _ ht) (fun t => F (longProduct t))
  rw [← h]
  apply sum_congr rfl
  intro m _
  calc
    _ = ∑ _t ∈ L.filter (fun t => longProduct t=m), F m := by
      apply sum_congr rfl
      intro t ht
      rw [(mem_filter.mp ht).2]
    _ = _ := by simp only [sum_const,nsmul_eq_mul,alpha]

theorem alpha_order_eight (L : Finset Long)
    (hL : ∀ t ∈ L, 0 < t.1 ∧ 0 < t.2.1 ∧ 0 < t.2.2.1 ∧ 0 < t.2.2.2) (m : ℕ) :
    |alpha L m| ≤ (fouvryTau 8 m : ℝ) := by
  rw [abs_of_nonneg (alpha_nonneg L m)]
  have hc : (L.filter (fun t => longProduct t=m)).card ≤
      (m.divisors ×ˢ m.divisors ×ˢ m.divisors).card := by
    apply card_le_card_of_injOn (fun t : Long => (t.1,t.2.1,t.2.2.1))
    · intro t ht
      obtain ⟨ht,he⟩ := mem_filter.mp ht
      obtain ⟨hb,hc,hd,hn⟩ := hL t ht
      have hm : m ≠ 0 := by rw [← he]; unfold longProduct; positivity
      have hbD : t.1 ∣ m := by
        rw [← he]
        exact (dvd_mul_right t.1 t.2.1).trans
          ((dvd_mul_right (t.1*t.2.1) t.2.2.1).trans (dvd_mul_right _ t.2.2.2))
      have hcD : t.2.1 ∣ m := by
        rw [← he]
        exact (dvd_mul_left t.2.1 t.1).trans
          ((dvd_mul_right (t.1*t.2.1) t.2.2.1).trans (dvd_mul_right _ t.2.2.2))
      have hdD : t.2.2.1 ∣ m := by
        rw [← he]
        exact (dvd_mul_left t.2.2.1 (t.1*t.2.1)).trans (dvd_mul_right _ t.2.2.2)
      exact mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hbD,hm⟩,
        mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hcD,hm⟩,Nat.mem_divisors.mpr ⟨hdD,hm⟩⟩⟩
    · rintro ⟨b,c,d,n⟩ hx ⟨b',c',d',n'⟩ hy h
      obtain ⟨hx,hxprod⟩ := mem_filter.mp hx
      obtain ⟨_,hyprod⟩ := mem_filter.mp hy
      have hb : b=b' := congrArg Prod.fst h
      have hc : c=c' := congrArg (fun t : ℕ × ℕ × ℕ => t.2.1) h
      have hd : d=d' := congrArg (fun t : ℕ × ℕ × ℕ => t.2.2) h
      subst b'; subst c'; subst d'
      have hp : 0 < b*c*d := by
        obtain ⟨hb,hc,hd,_⟩ := hL _ hx
        positivity
      have hn : n=n' := Nat.eq_of_mul_eq_mul_left hp (hxprod.trans hyprod.symm)
      subst n'
      rfl
  have hpow : m.divisors.card^3 ≤ fouvryTau 8 m := by
    by_cases hm : m=0
    · subst m; simp
    · simpa only [fouvryTau_two,show 2^3=8 by norm_num] using fouvryTau_pow_le 2 3 hm
  have hc' : (L.filter (fun t => longProduct t=m)).card ≤ m.divisors.card^3 := by
    simpa only [card_product,pow_succ,pow_zero,mul_one,one_mul,Nat.mul_assoc] using hc
  unfold alpha
  exact_mod_cast hc'.trans hpow

def box (N : ℕ) (e : Bool) (L : Finset Long) (V : Finset ℕ) : Finset Physical :=
  (LastPrimeFour.original N e).filter fun x => longPart x ∈ L ∧ shortPart x ∈ V

def small (N : ℕ) (e : Bool) : Finset Physical :=
  (LastPrimeFour.original N e).filter fun x => (shortPart x : ℝ) ≤ (N : ℝ)^(1/10 : ℝ)

def large (N : ℕ) (e : Bool) : Finset Physical :=
  (LastPrimeFour.original N e).filter fun x => ¬(shortPart x : ℝ) ≤ (N : ℝ)^(1/10 : ℝ)

theorem original_card_split (N : ℕ) (e : Bool) :
    (small N e).card+(large N e).card = (LastPrimeFour.original N e).card :=
  card_filter_add_card_filter_not _

theorem box_maps {N : ℕ} {e : Bool} {L : Finset Long} {V : Finset ℕ} :
    Set.MapsTo firstSwitch (box N e L V) (L ×ˢ V) := by
  intro x hx
  exact (mem_filter.mp hx).2

end Wu08FirstPrimeFour

end

end

section

-- Source: Wu08FirstPrimeFourSieve

noncomputable section

open Finset Real Filter

open scoped Classical

open Wu2008DoubleSieve

open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

open MathlibNt.SieveTheory.LiLiuPrereqWF

namespace Wu08FirstPrimeFour

def beta (N a : ℕ) : ℝ := if a.Coprime N then primeSWBeta a else 0

def output (N m a : ℕ) : ℕ := ((N : ℤ)-(m : ℤ)*a).natAbs

theorem beta_nonneg (N a : ℕ) : 0 ≤ beta N a := by
  unfold beta primeSWBeta
  split_ifs <;> norm_num

def primeRectangle (N : ℕ) (L : Finset Long) (V : Finset ℕ) : ℝ :=
  ∑ m ∈ products L, ∑ a ∈ V, alpha L m*beta N a*
    (if (output N m a).Prime then 1 else 0)

def lowRectangle (N : ℕ) (L : Finset Long) (V : Finset ℕ) (z : ℝ) : ℝ :=
  ∑ m ∈ products L, ∑ a ∈ V, alpha L m*beta N a*
    (if (output N m a : ℝ) < z then 1 else 0)

def siftedRectangle (N : ℕ) (L : Finset Long) (V P : Finset ℕ) : ℝ :=
  weightedSequenceSifted (products L ×ˢ V)
    (fun p => output N p.1 p.2) (fun p => alpha L p.1*beta N p.2) P

theorem primeRectangle_labels (N : ℕ) (L : Finset Long) (V : Finset ℕ) :
    primeRectangle N L V = ∑ p ∈ L ×ˢ V,
      beta N p.2*(if (output N (longProduct p.1) p.2).Prime then 1 else 0) := by
  unfold primeRectangle
  rw [sum_product]
  dsimp only
  rw [alpha_sum L (fun m => ∑ a ∈ V, beta N a*(if (output N m a).Prime then 1 else 0))]
  apply sum_congr rfl
  intro m _
  rw [mul_sum]
  apply sum_congr rfl
  intro a _
  ring

theorem box_le_primeRectangle (N : ℕ) (e : Bool) (L : Finset Long) (V : Finset ℕ) :
    ((box N e L V).card : ℝ) ≤ primeRectangle N L V := by
  let W : Long × ℕ → ℝ := fun p =>
    beta N p.2*(if (output N (longProduct p.1) p.2).Prime then 1 else 0)
  have hw : ∀ p, 0 ≤ W p := by
    intro p
    dsimp only [W]
    exact mul_nonneg (beta_nonneg _ _) (by split_ifs <;> norm_num)
  have hone : ∀ x ∈ box N e L V, W (firstSwitch x) = 1 := by
    rintro ⟨⟨a,b,c,d⟩,n⟩ hx
    have hmem := (mem_filter.mp hx).1
    obtain ⟨ha,haN,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hs,hp⟩ :=
      LastPrimeFour.original_data hmem
    have hid : longProduct (b,c,d,n)*a = LastPrimeFour.cofactor (a,b,c,n)*d := by
      simp only [longProduct,LastPrimeFour.cofactor]
      ring
    have hout : output N (longProduct (b,c,d,n)) a =
        N-LastPrimeFour.cofactor (a,b,c,n)*d := by
      unfold output
      rw [g9IntegerFibre_original N _ _ (hid.symm ▸ hs.le),hid]
    change beta N a*(if (output N (longProduct (b,c,d,n)) a).Prime then 1 else 0)=1
    rw [hout,ite_eq_left hp]
    simp [beta,primeSWBeta,haN,ha]
  have hsub : (box N e L V).image firstSwitch ⊆ L ×ˢ V := by
    intro p hp
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
    exact mem_product.mpr (box_maps hx)
  calc
    _ = ∑ x ∈ box N e L V, W (firstSwitch x) := by
      calc
        _ = ∑ _x ∈ box N e L V, (1 : ℝ) := by simp
        _ = _ := sum_congr rfl (fun x hx => (hone x hx).symm)
    _ = ∑ p ∈ (box N e L V).image firstSwitch, W p :=
      (sum_image (fun _ _ _ _ h => firstSwitch_injective h)).symm
    _ ≤ ∑ p ∈ L ×ˢ V, W p :=
      sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => hw p)
    _ = _ := (primeRectangle_labels N L V).symm

theorem prime_indicator_le_sifted_low (P : Finset ℕ) (z : ℝ)
    (hP : ∀ p ∈ P, p.Prime) (hcut : ∀ p ∈ P, (p : ℝ) < z) (r : ℕ) :
    (if r.Prime then (1 : ℝ) else 0) ≤
      (if r.Coprime (P.prod id) then 1 else 0) + (if (r : ℝ) < z then 1 else 0) := by
  by_cases hp : r.Prime
  · by_cases hr : (r : ℝ) < z
    · simp only [ite_eq_left hp,ite_eq_left hr]
      split_ifs <;> norm_num
    · have hc : r.Coprime (P.prod id) := by
        apply Nat.coprime_prod_right_iff.mpr
        intro p hpP
        apply Nat.Coprime.symm
        apply (hP p hpP).coprime_iff_not_dvd.mpr
        intro hpr
        have he : p=r := (Nat.dvd_prime hp).mp hpr |>.resolve_left (hP p hpP).ne_one
        subst p
        exact hr (hcut r hpP)
      simp only [ite_eq_left hp,ite_eq_right hr,ite_eq_left hc,add_zero,le_refl]
  · simp only [ite_eq_right hp]
    split_ifs <;> norm_num

theorem primeRectangle_le_sifted_low (N : ℕ) (L : Finset Long) (V P : Finset ℕ)
    (z : ℝ) (hP : ∀ p ∈ P, p.Prime) (hcut : ∀ p ∈ P, (p : ℝ) < z) :
    primeRectangle N L V ≤ siftedRectangle N L V P+lowRectangle N L V z := by
  unfold primeRectangle siftedRectangle lowRectangle weightedSequenceSifted
  rw [sum_product,← sum_add_distrib]
  apply sum_le_sum
  intro m _
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro a _
  have h := mul_le_mul_of_nonneg_left (prime_indicator_le_sifted_low P z hP hcut (output N m a))
    (mul_nonneg (alpha_nonneg L m) (beta_nonneg N a))
  simpa only [mul_add] using h

theorem rectangle_weighted_upper (N : ℕ) (L : Finset Long) (V P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) {D η z : ℝ}
    (hD : 2 ≤ D) (hη : 0 < η) (hηu : η < 1/8) (hcut : ∀ p ∈ P, (p : ℝ) < z) :
    siftedRectangle N L V P ≤
      (∑ t ∈ outerTags true P D η z, ∑ d ∈ (P.prod id).divisors,
        outerTerm true P D η z t d*g9IntegerFibreCenter (products L) V (alpha L) (beta N) d) +
      (∑ t ∈ outerTags true P D η z, ∑ d ∈ (P.prod id).divisors,
        outerTerm true P D η z t d*bilinearDiscrepancy (products L) V (alpha L) (beta N) N d) := by
  have h := outerFamily_weighted_sequence_sieve_centered P hP hD hη hηu hcut
    (products L ×ˢ V) (fun p => output N p.1 p.2) (fun p => alpha L p.1*beta N p.2)
    (fun p _ => mul_nonneg (alpha_nonneg L p.1) (beta_nonneg N p.2))
    (g9IntegerFibreCenter (products L) V (alpha L) (beta N))
  have heq : ∀ d, weightedDivCount (products L ×ˢ V) (fun p => output N p.1 p.2)
      (fun p => alpha L p.1*beta N p.2) d-
      g9IntegerFibreCenter (products L) V (alpha L) (beta N) d =
      bilinearDiscrepancy (products L) V (alpha L) (beta N) N d :=
    fun d => g9IntegerFibre_centered_eq _ _ _ _ _ d
  simp only [heq] at h
  exact h

theorem rectangle_C2 (j A : ℕ) {Cscale ε : ℝ} (hCscale : 1 ≤ Cscale) (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, ∀ z : PrimeC2Interval, ∀ M ν : ℝ,
      1 ≤ M → 4*M*z.scale=x → ε ≤ ν → ν ≤ 1/10+ε/10 → z.scale=x^ν →
      ∀ N : ℕ, 0 < N → (N : ℝ) ≤ Cscale*x → ∀ L : Finset Long,
      (∀ t ∈ L, 0 < t.1 ∧ 0 < t.2.1 ∧ 0 < t.2.2.1 ∧ 0 < t.2.2.2) →
      (∀ t ∈ L, M ≤ (longProduct t : ℝ) ∧ (longProduct t : ℝ) ≤ 2*M) →
      ∀ c : ℕ → ℝ, SignedWellFactorable j (x^((5-5*ν)/9-ε)) c →
      |signedError (products L) (primeSWInterval z.lower z.upper)
        (Ioc 0 ⌊x^((5-5*ν)/9-ε)⌋₊) (alpha L) (beta N) c N| ≤ x/log x^A := by
  filter_upwards [primeC2_goldbach_rectangle_kscale 8 j A hCscale hε] with x hx
  intro z M ν hM hMT hεν hν hT N hN hNx L hL hscale c hc
  exact hx z M ν hM hMT hεν hν hT N hN hNx (products L)
    (fun m hm => by obtain ⟨t,ht,rfl⟩ := mem_image.mp hm; exact hscale t ht)
    (alpha L) c (fun m _ => alpha_order_eight L hL m) hc

theorem box_weighted_upper (N : ℕ) (e : Bool) (L : Finset Long) (V P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) {D η z : ℝ}
    (hD : 2 ≤ D) (hη : 0 < η) (hηu : η < 1/8) (hcut : ∀ p ∈ P, (p : ℝ) < z) :
    ((box N e L V).card : ℝ) ≤
      (∑ t ∈ outerTags true P D η z, ∑ d ∈ (P.prod id).divisors,
        outerTerm true P D η z t d*g9IntegerFibreCenter (products L) V (alpha L) (beta N) d) +
      (∑ t ∈ outerTags true P D η z, ∑ d ∈ (P.prod id).divisors,
        outerTerm true P D η z t d*bilinearDiscrepancy (products L) V (alpha L) (beta N) N d) +
      lowRectangle N L V z :=
  (box_le_primeRectangle N e L V).trans
    ((primeRectangle_le_sifted_low N L V P z hP hcut).trans
      (add_le_add (rectangle_weighted_upper N L V P hP hD hη hηu hcut) le_rfl))

end Wu08FirstPrimeFour

end

end

section

-- Source: Wu08FirstPrimeFourC2

noncomputable section

open Finset Real Filter

open scoped Classical

open Wu2008DoubleSieve

open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

open MathlibNt.SieveTheory.LiLiuPrereqWF

namespace Wu08FirstPrimeFour

def exceptional (N : ℕ) (L : Finset Long) (V P : Finset ℕ)
    (Q η z : ℝ) (t : List ℕ) : ℝ :=
  ∑ d ∈ (Icc 1 ⌊Q⌋₊).filter (fun d => ¬ d ∣ P.prod id),
    outerTerm true P (outerInternalLevel Q η) η z t d*
      bilinearDiscrepancy (products L) V (alpha L) (beta N) N d

theorem primorial_error_eq (N : ℕ) (L : Finset Long) (V P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (hPN : ∀ p ∈ P, p.Coprime N)
    {Q η z : ℝ} (hQ : 0 ≤ Q) (hD : 2 ≤ outerInternalLevel Q η)
    (hη : 0 < η) (hηu : η < 1/8) (t : List ℕ)
    (ht : t ∈ outerTags true P (outerInternalLevel Q η) η z) :
    (∑ d ∈ (P.prod id).divisors,
      outerTerm true P (outerInternalLevel Q η) η z t d*
        bilinearDiscrepancy (products L) V (alpha L) (beta N) N d) =
      signedError (products L) V (Ioc 0 ⌊Q⌋₊) (alpha L) (beta N)
        (fun d => outerTerm true P (outerInternalLevel Q η) η z t d) N -
      exceptional N L V P Q η z t := by
  have h := outerTerm_full_sum_split true P hP z hD hη hηu t ht
    (bilinearDiscrepancy (products L) V (alpha L) (beta N) N)
  rw [outerInternalLevel_level hQ hη hηu] at h
  have he := outerTerm_full_eq_signedError true P (outerInternalLevel Q η)
    η z t N hPN (products L) V (alpha L) (beta N) Q
  change _ = _+exceptional N L V P Q η z t at h
  rw [he] at h
  linarith

end Wu08FirstPrimeFour

end

end

section

-- Source: Wu08FirstPrimeFourGrid

noncomputable section

open Finset Real Filter

open scoped Classical

open Wu2008DoubleSieve

open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

open MathlibNt.SieveTheory.LiLiuPrereqWF

open MathlibNt.SieveTheory.LiLiuOnePlusOneNine.GoldbachBig

namespace Wu08FirstPrimeFour

abbrev Key := ℕ × ℕ

def key (ρ : ℝ) (x : Physical) : Key :=
  (fouvryG9GridIndex ρ (shortPart x), fouvryG9GridIndex ρ (longProduct (longPart x)))

def positivePart (N : ℕ) (e : Bool) (ξ : ℝ) : Finset Physical :=
  (small N e).filter fun x => ξ*N < (longProduct (longPart x)*shortPart x : ℕ)

def smallPrefix (N : ℕ) (e : Bool) (ξ : ℝ) : Finset Physical :=
  (small N e).filter fun x => ¬ξ*N < (longProduct (longPart x)*shortPart x : ℕ)

def occupied (N : ℕ) (e : Bool) (ξ ρ : ℝ) : Finset Key :=
  (positivePart N e ξ).image (key ρ)

def longCell (N : ℕ) (e : Bool) (ξ ρ : ℝ) (k : Key) : Finset Long :=
  (longLabels N e).filter fun t =>
    ρ^k.2 ≤ (longProduct t : ℝ) ∧ (longProduct t : ℝ) < ρ^(k.2+1) ∧
    LastPrimeFour.z N ≤ t.1 ∧ ρ^k.1 < (t.1 : ℝ) ∧
    ρ^k.1*(longProduct t : ℝ) < N ∧ ξ*N < ρ^(k.1+1)*(longProduct t : ℝ)

def shortCell (ρ : ℝ) (k : Key) : Finset ℕ :=
  primeSWInterval ((⌈ρ^k.1⌉ : ℝ)-1) ((⌈ρ^(k.1+1)⌉ : ℝ)-1)

def level (N : ℕ) (ρ δ : ℝ) (k : Key) : ℝ :=
  (N : ℝ)^(5/9-δ)/(((2/3 : ℝ)*ρ^k.1)^(5/9 : ℝ))

theorem small_card_smallPrefix (N : ℕ) (e : Bool) (ξ : ℝ) :
    (positivePart N e ξ).card+(smallPrefix N e ξ).card=(small N e).card :=
  card_filter_add_card_filter_not _

theorem positive_data {N : ℕ} {e : Bool} {ξ : ℝ} {x : Physical}
    (hx : x ∈ positivePart N e ξ) :
    x ∈ LastPrimeFour.original N e ∧ (shortPart x).Prime ∧
    LastPrimeFour.z N ≤ shortPart x ∧ (shortPart x : ℝ) ≤ (N : ℝ)^(1/10 : ℝ) ∧
    0 < longProduct (longPart x) ∧
    ξ*N < (longProduct (longPart x)*shortPart x : ℕ) ∧
    longProduct (longPart x)*shortPart x < N := by
  obtain ⟨hx,hlo⟩ := mem_filter.mp hx
  obtain ⟨hx,hhi⟩ := mem_filter.mp hx
  rcases x with ⟨⟨a,b,c,d⟩,n⟩
  obtain ⟨ha,_,hza,hb,_,hc,_,_,_,_,hn,_,hd,_,_,_,_,hs,_⟩ := LastPrimeFour.original_data hx
  have hb0 := hb.pos
  have hc0 := hc.pos
  have hd0 := hd.pos
  have hn0 : 0 < n := by omega
  refine ⟨hx,ha,hza,hhi,?_,hlo,?_⟩
  · dsimp only [longPart,longProduct]
    positivity
  · change b*c*d*n*a < N
    change a*b*c*n*d < N at hs
    nlinarith only [hs]

theorem grid_bounds {N : ℕ} {e : Bool} {ξ ρ : ℝ} (hρ : 1 < ρ)
    {x : Physical} (hx : x ∈ positivePart N e ξ) :
    ρ^(key ρ x).1 ≤ (shortPart x : ℝ) ∧ (shortPart x : ℝ) < ρ^((key ρ x).1+1) ∧
    ρ^(key ρ x).2 ≤ (longProduct (longPart x) : ℝ) ∧
      (longProduct (longPart x) : ℝ) < ρ^((key ρ x).2+1) := by
  obtain ⟨_,ha,_,_,hm,_⟩ := positive_data hx
  exact ⟨(fouvryG9GridIndex_bounds hρ (by exact_mod_cast ha.one_le)).1,
    (fouvryG9GridIndex_bounds hρ (by exact_mod_cast ha.one_le)).2,
    fouvryG9GridIndex_bounds hρ (by exact_mod_cast hm)⟩

theorem occupied_geometry {N : ℕ} {e : Bool} {ξ ρ : ℝ}
    (hξ : 0 < ξ) (hρ : 1 < ρ) (hρu : ρ ≤ 5/4)
    {k : Key} (hk : k ∈ occupied N e ξ ρ) :
    let T := (2/3 : ℝ)*ρ^k.1
    let M := ρ^k.2
    1 ≤ M ∧ (N : ℝ)/(2/ξ) ≤ 4*M*T ∧ 4*M*T ≤ 4*N ∧
      (N : ℝ)^truncatedSixthLowerAlpha/2 ≤ T ∧ T ≤ (N : ℝ)^(1/10 : ℝ) := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hk
  obtain ⟨_,_,hza,haSmall,hm,hlo,hhi⟩ := positive_data hx
  obtain ⟨hal,hau,hml,hmu⟩ := grid_bounds hρ hx
  have hP : 0 < ρ^(key ρ x).1 := pow_pos (by linarith) _
  have hM : 0 < ρ^(key ρ x).2 := pow_pos (by linarith) _
  have ha0 : 0 ≤ (shortPart x : ℝ) := Nat.cast_nonneg _
  have hm0 : 0 ≤ (longProduct (longPart x) : ℝ) := Nat.cast_nonneg _
  have haU : (shortPart x : ℝ) ≤ (5/4 : ℝ)*ρ^(key ρ x).1 := by
    rw [pow_succ] at hau
    nlinarith
  have hmU : (longProduct (longPart x) : ℝ) ≤ (5/4 : ℝ)*ρ^(key ρ x).2 := by
    rw [pow_succ] at hmu
    nlinarith
  have hp := mul_le_mul hal hml hM.le ha0
  have hp' := mul_le_mul haU hmU hm0 (by positivity : (0 : ℝ) ≤ (5/4)*ρ^(key ρ x).1)
  have hhi' : (shortPart x : ℝ)*(longProduct (longPart x) : ℝ) ≤ N := by
    exact_mod_cast (show shortPart x*longProduct (longPart x) ≤ N by nlinarith only [hhi])
  have hlo' : ξ*N < (shortPart x : ℝ)*(longProduct (longPart x) : ℝ) := by
    simpa only [Nat.cast_mul,mul_comm] using hlo
  have he : (N : ℝ)/(2/ξ)=ξ*N/2 := by field_simp
  dsimp only
  refine ⟨one_le_pow₀ hρ.le,?_,?_,?_,?_⟩
  · rw [he]
    nlinarith only [hp',hlo',mul_pos hP hM]
  · nlinarith only [hp,hhi']
  · change (N : ℝ)^truncatedSixthLowerAlpha ≤ shortPart x at hza
    linarith
  · nlinarith only [hal,haSmall,hP]

def cellInterval {ρ : ℝ} (hρ : 1 < ρ) (hρu : ρ ≤ 5/4)
    (k : Key) (hbig : 3 ≤ ρ^k.1) : PrimeC2Interval :=
  g9PrimeHalfOpenInterval (ρ^k.1) (ρ^k.1) (ρ^(k.1+1)) hbig le_rfl
    (by rw [pow_succ]; nlinarith [pow_pos (by linarith : 0 < ρ) k.1])
    (by rw [pow_succ]; nlinarith [pow_pos (by linarith : 0 < ρ) k.1])

theorem shortCell_mem {ρ : ℝ} (hρ : 1 < ρ) (hρu : ρ ≤ 5/4)
    (k : Key) (hbig : 3 ≤ ρ^k.1) (a : ℕ) :
    a ∈ shortCell ρ k ↔ ρ^k.1 ≤ (a : ℝ) ∧ (a : ℝ) < ρ^(k.1+1) :=
  mem_g9PrimeHalfOpenInterval _ _ _ hbig le_rfl
    (by rw [pow_succ]; nlinarith [pow_pos (by linarith : 0 < ρ) k.1])
    (by rw [pow_succ]; nlinarith [pow_pos (by linarith : 0 < ρ) k.1]) a

theorem longCell_bounds {N : ℕ} {e : Bool} {ξ ρ : ℝ} (hρ : 1 < ρ) (hρu : ρ ≤ 5/4)
    {k : Key} {t : Long} (ht : t ∈ longCell N e ξ ρ k) :
    ρ^k.2 ≤ (longProduct t : ℝ) ∧ (longProduct t : ℝ) ≤ 2*ρ^k.2 := by
  obtain ⟨_,hl,hu,_⟩ := mem_filter.mp ht
  refine ⟨hl,?_⟩
  rw [pow_succ] at hu
  nlinarith [pow_pos (by linarith : 0 < ρ) k.2]

theorem positive_mem_box {N : ℕ} {e : Bool} {ξ ρ : ℝ}
    (hρ : 1 < ρ) (hρu : ρ ≤ 5/4) {x : Physical}
    (hx : x ∈ positivePart N e ξ) (hbig : 3 ≤ ρ^(key ρ x).1) :
    x ∈ box N e (longCell N e ξ ρ (key ρ x)) (shortCell ρ (key ρ x)) := by
  obtain ⟨horig,_,_,_,hm,hlo,hhi⟩ := positive_data hx
  obtain ⟨hal,hau,hml,hmu⟩ := grid_bounds hρ hx
  apply mem_filter.mpr
  refine ⟨horig,?_,(shortCell_mem hρ hρu _ hbig _).mpr ⟨hal,hau⟩⟩
  apply mem_filter.mpr
  refine ⟨original_long_mem horig,hml,hmu,?_,?_,?_,?_⟩
  · rcases x with ⟨⟨a,b,c,d⟩,n⟩
    obtain ⟨_,_,hza,_,_,_,_,hab,_⟩ := LastPrimeFour.original_data horig
    exact hza.trans (by exact_mod_cast hab.le)
  · rcases x with ⟨⟨a,b,c,d⟩,n⟩
    have hab := (LastPrimeFour.original_data horig).2.2.2.2.2.2.2.1
    exact hal.trans_lt (by exact_mod_cast hab)
  · have hh : (shortPart x : ℝ)*(longProduct (longPart x) : ℝ) < N := by
      simpa only [Nat.cast_mul,mul_comm] using (show (longProduct (longPart x)*shortPart x : ℝ) < N by exact_mod_cast hhi)
    exact (mul_le_mul_of_nonneg_right hal (Nat.cast_nonneg _)).trans_lt hh
  · have hh : ξ*N < (shortPart x : ℝ)*(longProduct (longPart x) : ℝ) := by
      simpa only [Nat.cast_mul,mul_comm] using hlo
    exact hh.trans (mul_lt_mul_of_pos_right hau (by exact_mod_cast hm))

end Wu08FirstPrimeFour

end

end

section

-- Source: Wu08FirstPrimeFourGlobal

noncomputable section

open Finset Real Filter

open scoped Classical

open Wu2008DoubleSieve

open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

open MathlibNt.SieveTheory.LiLiuPrereqWF

namespace Wu08FirstPrimeFour

theorem global_cell_C2 (j A : ℕ) {ξ ε δ : ℝ}
    (hξ : 0 < ξ) (hξ1 : ξ ≤ 1) (hε : 0 < ε)
    (hεa : ε < truncatedSixthLowerAlpha) (hεδ : ε < δ) (hδ : δ ≤ 1/2) :
    ∃ N₀ : ℝ, ∀ N : ℕ, N₀ ≤ (N : ℝ) → ∀ e : Bool, ∀ ρ : ℝ,
      1 < ρ → ρ ≤ 5/4 → ∀ k ∈ occupied N e ξ ρ, ∀ c : ℕ → ℝ,
      SignedWellFactorable j (level N ρ δ k) c →
      let x := 4*ρ^k.2*((2/3 : ℝ)*ρ^k.1)
      |signedError (products (longCell N e ξ ρ k)) (shortCell ρ k)
        (Ioc 0 ⌊level N ρ δ k⌋₊) (alpha (longCell N e ξ ρ k)) (beta N) c N| ≤ x/log x^A := by
  have hK : 1 ≤ 2/ξ := (le_div_iff₀ hξ).mpr (by linarith)
  have hK0 : 0 < 2/ξ := by positivity
  obtain ⟨Ns,hs⟩ := g9Scale_exists_threshold_local_global_and_level
    (2/ξ) ε truncatedSixthLowerAlpha δ hK hε hεa
    (by norm_num [truncatedSixthLowerAlpha]) hεδ
  obtain ⟨Nb,hb⟩ := eventually_atTop.mp
    (g9Scale_eventually_const_mul_rpow_le 6 0 truncatedSixthLowerAlpha
      (by norm_num [truncatedSixthLowerAlpha]))
  obtain ⟨xc,hc2⟩ := eventually_atTop.mp (rectangle_C2 j A hK hε)
  refine ⟨max (max Ns Nb) (max ((2/ξ)*xc) 1),?_⟩
  intro N hN e ρ hρ hρu k hk c hc
  have hNs := (le_max_left _ _).trans ((le_max_left _ _).trans hN)
  have hNb := (le_max_right _ _).trans ((le_max_left _ _).trans hN)
  have hNxc := (le_max_left _ _).trans ((le_max_right _ _).trans hN)
  have hN1 : (1 : ℝ) ≤ N := (le_max_right _ _).trans ((le_max_right _ _).trans hN)
  obtain ⟨hM,hNx,hxN,hNT,hTN⟩ := occupied_geometry hξ hρ hρu hk
  let T := (2/3 : ℝ)*ρ^k.1
  let M := ρ^k.2
  let x := 4*M*T
  let ν := log T/log x
  obtain ⟨hx,hT,hid,hεν,hν,hNK,hlevel⟩ := hs N hNs x T hNx hxN hNT hTN
  have h6 : (6 : ℝ) ≤ (N : ℝ)^truncatedSixthLowerAlpha := by simpa using hb N hNb
  have hbig : 3 ≤ ρ^k.1 := by nlinarith
  let J := cellInterval hρ hρu k hbig
  have hxc : xc ≤ x := le_of_mul_le_mul_left (hNxc.trans hNK) hK0
  have hglobal1 : 1 ≤ level N ρ δ k := g9Scale_global_level_ge_one hN1 hT hTN hδ
  have hlocal := hc.level_mono hglobal1 hlevel
  have hlocal1 : 1 ≤ x^((5-5*ν)/9-ε) := by
    apply Real.one_le_rpow hx.le
    have ha : truncatedSixthLowerAlpha < (1/10 : ℝ) := by norm_num [truncatedSixthLowerAlpha]
    linarith
  have hbound := hc2 x hxc J M ν hM rfl hεν hν hid N
    (by exact_mod_cast (show (0 : ℝ) < N by linarith)) hNK
    (longCell N e ξ ρ k)
    (fun t ht => longLabels_positive (mem_filter.mp ht).1)
    (fun t ht => longCell_bounds hρ hρu ht) c hlocal
  have heq := signedError_levels_eq_of_support (products (longCell N e ξ ρ k))
    (shortCell ρ k) (alpha (longCell N e ξ ρ k)) (beta N) c N
    (hc.factorSupported hglobal1) (hlocal.factorSupported hlocal1)
  dsimp only
  rw [heq]
  exact hbound

theorem small_card_le_boxes {N : ℕ} (e : Bool) {ξ ρ : ℝ}
    (hρ : 1 < ρ) (hρu : ρ ≤ 5/4)
    (hbig : ∀ k ∈ occupied N e ξ ρ, 3 ≤ ρ^k.1) :
    (small N e).card ≤ (smallPrefix N e ξ).card+
      ∑ k ∈ occupied N e ξ ρ, (box N e (longCell N e ξ ρ k) (shortCell ρ k)).card := by
  let f : Physical → Σ _ : Key, Physical := fun x => ⟨key ρ x,x⟩
  have hf : Set.MapsTo f (positivePart N e ξ)
      ((occupied N e ξ ρ).sigma fun k => box N e (longCell N e ξ ρ k) (shortCell ρ k)) := by
    intro x hx
    have hk : key ρ x ∈ occupied N e ξ ρ := mem_image_of_mem _ hx
    exact mem_sigma.mpr ⟨hk,positive_mem_box hρ hρu hx (hbig _ hk)⟩
  have hi : Set.InjOn f (positivePart N e ξ) := by
    intro x _ y _ he
    exact congrArg (fun p : Σ _ : Key, Physical => p.2) he
  have hcard := card_le_card_of_injOn f hf hi
  rw [card_sigma] at hcard
  have hs := small_card_smallPrefix N e ξ
  omega

def cellAmount (N : ℕ) (e : Bool) (ξ ρ δ η z : ℝ) (A : ℕ)
    (P : Finset ℕ) (k : Key) : ℝ :=
  let L := longCell N e ξ ρ k
  let V := shortCell ρ k
  let Q := level N ρ δ k
  let D := outerInternalLevel Q η
  let S := outerTags true P D η z
  let x := 4*ρ^k.2*((2/3 : ℝ)*ρ^k.1)
  (∑ t ∈ S, ∑ d ∈ (P.prod id).divisors,
    outerTerm true P D η z t d*g9IntegerFibreCenter (products L) V (alpha L) (beta N) d) +
  (S.card : ℝ)*(x/log x^A) - (∑ t ∈ S, exceptional N L V P Q η z t) + lowRectangle N L V z

theorem small_global_level_upper (A : ℕ) {ξ ε δ η : ℝ}
    (hξ : 0 < ξ) (hξ1 : ξ ≤ 1) (hε : 0 < ε)
    (hεa : ε < truncatedSixthLowerAlpha) (hεδ : ε < δ) (hδ : δ < 1/2)
    (hη : 0 < η) (hηu : η < 1/8) :
    ∃ N₀ : ℝ, ∀ N : ℕ, N₀ ≤ (N : ℝ) → ∀ e : Bool, ∀ ρ : ℝ,
      1 < ρ → ρ ≤ 5/4 → ∀ P : Key → Finset ℕ, ∀ z : Key → ℝ,
      (∀ k ∈ occupied N e ξ ρ, ∀ p ∈ P k, p.Prime) →
      (∀ k ∈ occupied N e ξ ρ, ∀ p ∈ P k, p.Coprime N) →
      (∀ k ∈ occupied N e ξ ρ, ∀ p ∈ P k, (p : ℝ) < z k) →
      ((small N e).card : ℝ) ≤ (smallPrefix N e ξ).card+
        ∑ k ∈ occupied N e ξ ρ, cellAmount N e ξ ρ δ η (z k) A (P k) k := by
  obtain ⟨Nc,hc⟩ := global_cell_C2 1 A hξ hξ1 hε hεa hεδ hδ.le
  obtain ⟨Ng,hg⟩ := g9WF_exists_internal_level_gate (hε.le.trans hεδ.le) hδ hη 2
  obtain ⟨Nb,hb⟩ := eventually_atTop.mp
    (g9Scale_eventually_const_mul_rpow_le 6 0 truncatedSixthLowerAlpha
      (by norm_num [truncatedSixthLowerAlpha]))
  refine ⟨max Nc (max Ng Nb),?_⟩
  intro N hN e ρ hρ hρu P z hP hPN hcut
  have hNc := (le_max_left _ _).trans hN
  have hNg := (le_max_left _ _).trans ((le_max_right _ _).trans hN)
  have hNb := (le_max_right _ _).trans ((le_max_right _ _).trans hN)
  have h6 : (6 : ℝ) ≤ (N : ℝ)^truncatedSixthLowerAlpha := by simpa using hb N hNb
  have hgeom : ∀ k ∈ occupied N e ξ ρ, 3 ≤ ρ^k.1 ∧
      1 ≤ level N ρ δ k ∧ 2 ≤ outerInternalLevel (level N ρ δ k) η := by
    intro k hk
    obtain ⟨_,_,_,hNT,hTN⟩ := occupied_geometry hξ hρ hρu hk
    have hbig : 3 ≤ ρ^k.1 := by nlinarith
    have hT : 1 ≤ (2/3 : ℝ)*ρ^k.1 := by linarith
    have hh := hg N ((2/3 : ℝ)*ρ^k.1) hNg hT hTN
    exact ⟨hbig,hh.2.1,hh.2.2.2.1⟩
  have hfinite := small_card_le_boxes e hρ hρu (fun k hk => (hgeom k hk).1)
  have hfiniteR : ((small N e).card : ℝ) ≤ (smallPrefix N e ξ).card+
      ∑ k ∈ occupied N e ξ ρ, ((box N e (longCell N e ξ ρ k) (shortCell ρ k)).card : ℝ) := by
    exact_mod_cast hfinite
  apply hfiniteR.trans
  apply add_le_add le_rfl
  apply sum_le_sum
  intro k hk
  let L := longCell N e ξ ρ k
  let V := shortCell ρ k
  let Q := level N ρ δ k
  let D := outerInternalLevel Q η
  let S := outerTags true (P k) D η (z k)
  let x := 4*ρ^k.2*((2/3 : ℝ)*ρ^k.1)
  have hQ : 0 ≤ Q := (hgeom k hk).2.1.trans' (by norm_num)
  have hD := (hgeom k hk).2.2
  have hu := box_weighted_upper N e L V (P k) (hP k hk) hD hη hηu (hcut k hk)
  have he : (∑ t ∈ S, ∑ d ∈ ((P k).prod id).divisors,
      outerTerm true (P k) D η (z k) t d*bilinearDiscrepancy (products L) V (alpha L) (beta N) N d) ≤
      (S.card : ℝ)*(x/log x^A) - ∑ t ∈ S, exceptional N L V (P k) Q η (z k) t := by
    calc
      _ = ∑ t ∈ S,
          (signedError (products L) V (Ioc 0 ⌊Q⌋₊) (alpha L) (beta N)
            (fun d => outerTerm true (P k) D η (z k) t d) N - exceptional N L V (P k) Q η (z k) t) := by
        apply sum_congr rfl
        intro t ht
        exact primorial_error_eq N L V (P k) (hP k hk) (hPN k hk) hQ hD hη hηu t ht
      _ ≤ ∑ t ∈ S, (x/log x^A-exceptional N L V (P k) Q η (z k) t) := by
        apply sum_le_sum
        intro t ht
        apply sub_le_sub_right
        exact (le_abs_self _).trans (hc N hNc e ρ hρ hρu k hk _
          (outerTerm_signedWellFactorable true (P k) (z k) t hQ hD hη hηu ht))
      _ = _ := by rw [sum_sub_distrib]; simp only [sum_const,nsmul_eq_mul]
  change ((box N e L V).card : ℝ) ≤ _
  unfold cellAmount
  dsimp only
  linarith only [hu,he]

end Wu08FirstPrimeFour

end

end

section

-- Source: Wu08FourNormalizationGridCost

noncomputable section

open Finset Real Filter

open scoped Classical

open Wu2008DoubleSieve

open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

open MathlibNt.SieveTheory.LiLiuOnePlusOneNine.GoldbachBig

open MathlibNt.SieveTheory.LiLiuPrereqWF

namespace Wu08FirstPrimeFour.Normalization

theorem occupied_card_nat {N : ℕ} {e : Bool} {ξ ρ : ℝ} (hρ : 1 < ρ) :
    (occupied N e ξ ρ).card ≤ (fouvryG9GridIndex ρ N+1)^2 := by
  let I := range (fouvryG9GridIndex ρ N+1)
  have hsub : occupied N e ξ ρ ⊆ I ×ˢ I := by
    intro k hk
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hk
    obtain ⟨_,ha,_,_,hm,_,hp⟩ := positive_data hx
    have haN : shortPart x ≤ N := (Nat.le_mul_of_pos_right _ hm).trans (by nlinarith only [hp])
    have hmN : longProduct (longPart x) ≤ N :=
      (Nat.le_mul_of_pos_right _ ha.pos).trans hp.le
    have hi := fouvryG9GridIndex_mono hρ (show (1 : ℝ) ≤ shortPart x by exact_mod_cast ha.one_le)
      (show (shortPart x : ℝ) ≤ N by exact_mod_cast haN)
    have hj := fouvryG9GridIndex_mono hρ (show (1 : ℝ) ≤ longProduct (longPart x) by exact_mod_cast hm)
      (show (longProduct (longPart x) : ℝ) ≤ N by exact_mod_cast hmN)
    simpa only [I,key,mem_product,mem_range,Nat.lt_succ_iff] using And.intro hi hj
  have hc := card_le_card hsub
  simpa only [I,card_product,card_range,pow_two] using hc

theorem occupied_card {N : ℕ} {e : Bool} {ξ ρ : ℝ}
    (hρ : 1 < ρ) (hl : 1 ≤ log (N : ℝ)) :
    ((occupied N e ξ ρ).card : ℝ) ≤ (1/log ρ+1)^3*log (N : ℝ)^3 := by
  have hr : 0 < log ρ := log_pos hρ
  have hf : (fouvryG9GridIndex ρ N : ℝ) ≤ log (N : ℝ)/log ρ :=
    Nat.floor_le (div_nonneg (by linarith) hr.le)
  have hh : (fouvryG9GridIndex ρ N : ℝ)+1 ≤ (1/log ρ+1)*log (N : ℝ) := by
    calc
      _ ≤ log (N : ℝ)/log ρ+log (N : ℝ) := add_le_add hf hl
      _ = _ := by ring
  have hc : ((occupied N e ξ ρ).card : ℝ) ≤ ((fouvryG9GridIndex ρ N : ℝ)+1)^2 := by
    exact_mod_cast occupied_card_nat (N := N) (e := e) (ξ := ξ) hρ
  have hbase : 1 ≤ (fouvryG9GridIndex ρ N : ℝ)+1 := by have hh := Nat.cast_nonneg (α := ℝ) (fouvryG9GridIndex ρ N); linarith
  calc
    _ ≤ ((fouvryG9GridIndex ρ N : ℝ)+1)^2 := hc
    _ ≤ ((fouvryG9GridIndex ρ N : ℝ)+1)^3 := by
      have hh := mul_le_mul_of_nonneg_left hbase (sq_nonneg ((fouvryG9GridIndex ρ N : ℝ)+1))
      nlinarith only [hh]
    _ ≤ ((1/log ρ+1)*log (N : ℝ))^3 := pow_le_pow_left₀ (by positivity) hh 3
    _ = _ := by ring

theorem tag_error_total (A : ℕ) {ξ ρ δ η : ℝ}
    (hξ : 0 < ξ) (hξ1 : ξ ≤ 1) (hρ : 1 < ρ) (hρu : ρ ≤ 5/4)
    (hδ : 0 ≤ δ) (hδu : δ < 1/2) (hη : 0 < η) (hηu : η < 1/8) :
    ∃ N₀ : ℝ, ∀ N : ℕ, N₀ ≤ (N : ℝ) → ∀ e : Bool,
      ∀ P : Key → Finset ℕ, ∀ z : Key → ℝ,
      (∑ k ∈ occupied N e ξ ρ,
        ((outerTags true (P k) (outerInternalLevel (level N ρ δ k) η) η (z k)).card : ℝ)*
        ((4*ρ^k.2*((2/3 : ℝ)*ρ^k.1))/log (4*ρ^k.2*((2/3 : ℝ)*ρ^k.1))^(A+4))) ≤
      (N : ℝ)/log (N : ℝ)^A := by
  let G : ℝ := (1/log ρ+1)^3
  let H : ℝ := exp (8*(η⁻¹)^3)
  let C : ℝ := H*(4*2^(A+4))
  let K : ℝ := 2/ξ
  have hK : 1 ≤ K := (le_div_iff₀ hξ).mpr (by linarith)
  obtain ⟨Nw,hw⟩ := g9WF_exists_internal_level_gate hδ hδu hη 0
  obtain ⟨Nb,hb⟩ := eventually_atTop.mp (g9Scale_eventually_const_mul_rpow_le 6 0
    truncatedSixthLowerAlpha (by norm_num [truncatedSixthLowerAlpha]))
  let L : ℝ := max 1 (max (2*log K) (G*C))
  refine ⟨max Nw (max Nb (exp L)),?_⟩
  intro N hN e P z
  have hnw := (le_max_left _ _).trans hN
  have hnb := (le_max_left _ _).trans ((le_max_right _ _).trans hN)
  have hnexp := (le_max_right _ _).trans ((le_max_right _ _).trans hN)
  have hn : 0 < (N : ℝ) := (exp_pos L).trans_le hnexp
  have hL : L ≤ log (N : ℝ) := (le_log_iff_exp_le hn).mpr hnexp
  have hl : 1 ≤ log (N : ℝ) := (le_max_left _ _).trans hL
  have hlarge : 2*log K ≤ log (N : ℝ) := (le_max_left _ _).trans ((le_max_right _ _).trans hL)
  have hGC : G*C ≤ log (N : ℝ) := (le_max_right _ _).trans ((le_max_right _ _).trans hL)
  have hsix : (6 : ℝ) ≤ (N : ℝ)^truncatedSixthLowerAlpha := by simpa using hb N hnb
  have hlocal : ∀ k ∈ occupied N e ξ ρ,
      ((outerTags true (P k) (outerInternalLevel (level N ρ δ k) η) η (z k)).card : ℝ)*
      ((4*ρ^k.2*((2/3 : ℝ)*ρ^k.1))/log (4*ρ^k.2*((2/3 : ℝ)*ρ^k.1))^(A+4)) ≤
      C*N/log (N : ℝ)^(A+4) := by
    intro k hk
    obtain ⟨_,hxlo,hxhi,hTlo,hThi⟩ := occupied_geometry hξ hρ hρu hk
    have hT : 1 ≤ (2/3 : ℝ)*ρ^k.1 := by linarith
    have hd := (hw N _ hnw hT hThi).2.2.2.1
    have hcard := (outerTags_card_and_wellFactorable true (P k) (z k) hd hη hηu).1.le
    let x := 4*ρ^k.2*((2/3 : ℝ)*ρ^k.1)
    have hx0 : 0 ≤ x/log x^(A+4) := div_nonneg (by dsimp [x]; positivity)
      (pow_nonneg (by have hh := (fouvryG9GridCost_log_window hK hn hlarge hxlo).2; linarith) _)
    have hone := fouvryG9GridCost_one A hK hn hl hlarge hxlo hxhi
      (show |x/log x^(A+4)| ≤ x/log x^(A+4) by rw [abs_of_nonneg hx0])
    rw [abs_of_nonneg hx0] at hone
    calc
      _ ≤ H*(x/log x^(A+4)) := mul_le_mul_of_nonneg_right hcard hx0
      _ ≤ H*((4*2^(A+4))*N/log (N : ℝ)^(A+4)) :=
        mul_le_mul_of_nonneg_left hone (exp_pos _).le
      _ = _ := by dsimp [C]; ring
  calc
    _ ≤ ∑ _k ∈ occupied N e ξ ρ, C*N/log (N : ℝ)^(A+4) := sum_le_sum hlocal
    _ = ((occupied N e ξ ρ).card : ℝ)*(C*N/log (N : ℝ)^(A+4)) := by simp
    _ ≤ (G*log (N : ℝ)^3)*(C*N/log (N : ℝ)^(A+4)) :=
      mul_le_mul_of_nonneg_right (occupied_card hρ hl) (by dsimp [C,H]; positivity)
    _ ≤ _ := fouvryG9GridCost_scalar A hn.le (by linarith) hGC

end Wu08FirstPrimeFour.Normalization

end

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.LastPrimeFourSmallOutput

namespace Wu2008DoubleSieve.LastPrimeFour

open Finset Real

open scoped Classical

abbrev OriginalLabel := TruncatedFourPhysical.Label

def fourOutput (N : ℕ) (x : OriginalLabel) : ℕ := N - fourModulusProduct x.1*x.2

def fourComplement (x : OriginalLabel) : ℕ := fourModulusProduct x.1*x.2

def fourSlots (x : OriginalLabel) : Fin 4 → ℕ := ![x.1.1,x.1.2.1,x.1.2.2.1,x.1.2.2.2]

noncomputable def fourSmallLabels (N : ℕ) (e : Bool) (Z : ℝ) : Finset OriginalLabel :=
  (original N e).filter fun x => (fourOutput N x : ℝ) < Z

noncomputable def fourSmallBudget (Z : ℝ) : ℝ :=
  (1 / alpha)^4 * (⌊max Z 0⌋₊ + 1 : ℕ)

theorem fourOriginal_complement {N : ℕ} {e : Bool} {x : OriginalLabel}
    (hx : x ∈ original N e) :
    0 < fourComplement x ∧ fourComplement x < N ∧
      N - fourOutput N x = fourComplement x := by
  rcases x with ⟨⟨a,b,c,d⟩,n⟩
  obtain ⟨ha,_,_,hb,_,hc,_,_,_,_,hn,_,hd,_,_,_,_,hs,_⟩ := original_data hx
  have hid : fourModulusProduct (a,b,c,d)*n = cofactor (a,b,c,n)*d := by
    simp only [fourModulusProduct, cofactor]; ring
  have hp : 0 < fourComplement ⟨(a,b,c,d),n⟩ :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos ha.pos hb.pos) hc.pos) hd.pos) (show 0 < n by omega)
  have hlt : fourComplement ⟨(a,b,c,d),n⟩ < N := by
    change fourModulusProduct (a,b,c,d)*n < N
    rw [hid]; exact hs
  exact ⟨hp,hlt,Nat.sub_sub_self hlt.le⟩

theorem fourOriginal_slots {N : ℕ} {e : Bool} {x : OriginalLabel}
    (hx : x ∈ original N e) : ∀ j : Fin 4,
    (fourSlots x j).Prime ∧ fourSlots x j ∣ fourComplement x ∧
      (N : ℝ)^alpha ≤ fourSlots x j := by
  rcases x with ⟨⟨a,b,c,d⟩,n⟩
  obtain ⟨ha,_,hza,hb,_,hc,_,hab,hbc,_,_,_,hd,_,hcd,_⟩ := original_data hx
  have hzb : (N : ℝ)^alpha ≤ b := hza.trans (by exact_mod_cast hab.le)
  have hzc : (N : ℝ)^alpha ≤ c := hzb.trans (by exact_mod_cast hbc.le)
  have hzd : (N : ℝ)^alpha ≤ d := hzc.trans (by exact_mod_cast hcd.le)
  have hda : a ∣ fourComplement ⟨(a,b,c,d),n⟩ :=
    (dvd_mul_right a b).trans ((dvd_mul_right _ c).trans
      ((dvd_mul_right _ d).trans (dvd_mul_right _ n)))
  have hdb : b ∣ fourComplement ⟨(a,b,c,d),n⟩ :=
    (dvd_mul_left b a).trans ((dvd_mul_right _ c).trans
      ((dvd_mul_right _ d).trans (dvd_mul_right _ n)))
  have hdc : c ∣ fourComplement ⟨(a,b,c,d),n⟩ :=
    (dvd_mul_left c (a*b)).trans ((dvd_mul_right _ d).trans (dvd_mul_right _ n))
  have hdd : d ∣ fourComplement ⟨(a,b,c,d),n⟩ :=
    (dvd_mul_left d (a*b*c)).trans (dvd_mul_right _ n)
  simp only [fourSlots, Fin.forall_fin_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
    Fin.forall_fin_zero, and_true]
  exact ⟨⟨ha,hda,hza⟩,⟨hb,hdb,hzb⟩,⟨hc,hdc,hzc⟩,hd,hdd,hzd⟩

theorem fourResidual_recovery {N : ℕ} {e : Bool} {x : OriginalLabel}
    (hx : x ∈ original N e) :
    x.2 = (N - fourOutput N x) / fourModulusProduct x.1 := by
  rw [(fourOriginal_complement hx).2.2]
  have hD : 0 < fourModulusProduct x.1 :=
    Nat.pos_of_mul_pos_right (fourOriginal_complement hx).1
  exact (Nat.mul_div_right x.2 hD).symm

theorem fourOutput_slots_injective {N : ℕ} {e : Bool} :
    Set.InjOn (fun x : OriginalLabel => (fourOutput N x, fourSlots x)) (original N e) := by
  rintro ⟨⟨a,b,c,d⟩,n⟩ hx ⟨⟨a',b',c',d'⟩,n'⟩ hy h
  have hs := congrArg Prod.snd h
  have ha : a = a' := congrFun hs 0
  have hb : b = b' := congrFun hs 1
  have hc : c = c' := congrFun hs 2
  have hd : d = d' := congrFun hs 3
  subst a'; subst b'; subst c'; subst d'
  have hout := congrArg Prod.fst h
  have hn : n = n' := (fourResidual_recovery hx).trans
    ((congrArg (fun r => (N-r)/fourModulusProduct (a,b,c,d)) hout).trans
      (fourResidual_recovery hy).symm)
  subst n'; rfl

theorem fourComplement_slots_injective {N : ℕ} {e : Bool} :
    Set.InjOn (fun x : OriginalLabel => (fourComplement x, fourSlots x)) (original N e) := by
  intro x hx y hy h
  have hc : fourComplement x = fourComplement y := congrArg Prod.fst h
  have hs : fourSlots x = fourSlots y := congrArg Prod.snd h
  have ho : fourOutput N x = fourOutput N y := congrArg (fun m => N-m) hc
  exact fourOutput_slots_injective hx hy (Prod.ext ho hs)

theorem fourSmallLabels_card_le {N : ℕ} (hN : 1 < N) (e : Bool) (Z : ℝ) :
    ((fourSmallLabels N e Z).card : ℝ) ≤ fourSmallBudget Z := by
  let E := (range (⌊max Z 0⌋₊+1)).image (fun r => N-r)
  have h := omega3_labels_card_le_outputs (fourSmallLabels N e Z) fourComplement fourSlots E
    (fourComplement_slots_injective.mono (filter_subset _ _))
    (by
      intro x hx
      obtain ⟨hx,hZ⟩ := mem_filter.mp hx
      exact mem_image.mpr ⟨fourOutput N x, mem_range.mpr (Nat.lt_succ_of_le
        (Nat.le_floor (hZ.le.trans (le_max_left _ _)))), (fourOriginal_complement hx).2.2⟩)
    hN (by norm_num [alpha, truncatedSixthLowerAlpha] : 0 < alpha)
    (fun x hx => ⟨(fourOriginal_complement (mem_filter.mp hx).1).1,
      (fourOriginal_complement (mem_filter.mp hx).1).2.1.le⟩)
    (fun x hx => fourOriginal_slots (mem_filter.mp hx).1)
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact_mod_cast (card_image_le.trans_eq (card_range _) : E.card ≤ ⌊max Z 0⌋₊+1)

theorem fourOriginal_large_le_sifted (N : ℕ) (e : Bool) (Z : ℝ) :
    (((original N e).filter (fun x => ¬(fourOutput N x : ℝ) < Z)).card : ℝ) ≤
      fourSifted N e Z := by
  let G := (labels N e).sigma (fun t =>
    (omega3ProfilePrimes N (lower N e t) (upper N e t)).filter
      (fun d => Sifted N (N-cofactor t*d) Z))
  have hm : Set.MapsTo switch
      ((original N e).filter (fun x => ¬(fourOutput N x : ℝ) < Z)) G := by
    rintro ⟨⟨a,b,c,d⟩,n⟩ hx
    obtain ⟨hx,hZ⟩ := mem_filter.mp hx
    obtain ⟨ht,hd⟩ := mem_sigma.mp (original_maps hx)
    obtain ⟨hd,hprime⟩ := mem_filter.mp hd
    have hid : fourOutput N ⟨(a,b,c,d),n⟩ = N-cofactor (a,b,c,n)*d := by
      unfold fourOutput fourModulusProduct cofactor
      congr 1; ring
    rw [hid] at hZ
    exact mem_sigma.mpr ⟨ht,mem_filter.mpr ⟨hd,ninth_prime_sifted hprime (le_of_not_gt hZ)⟩⟩
  have hc := card_le_card_of_injOn switch hm switch_injective.injOn
  have heq : (G.card : ℝ) = fourSifted N e Z := by
    simp only [G, card_sigma, Nat.cast_sum, fourSifted]
  exact (show (_ : ℝ) ≤ (G.card : ℝ) by exact_mod_cast hc).trans_eq heq

theorem fourPhysical_upper_finite {N D : ℕ} (hN : 1 < N) (e : Bool)
    (he : Even N) (Z : ℝ) (hD : 1 < D) (hZ : Z ≤ (D : ℝ)) :
    ((original N e).card : ℝ) ≤
      fourMass N e * ordinaryRosserMainSum true N 1 D Z +
        signedR1 N e D Z + fourR2 N e D Z + fourSmallBudget Z := by
  have hsplit := card_filter_add_card_filter_not (s := original N e)
    (fun x => (fourOutput N x : ℝ) < Z)
  have hsplitR : ((fourSmallLabels N e Z).card : ℝ) +
      (((original N e).filter (fun x => ¬(fourOutput N x : ℝ) < Z)).card : ℝ) =
      (original N e).card := by exact_mod_cast hsplit
  have hs := fourSmallLabels_card_le hN e Z
  have hl := fourOriginal_large_le_sifted N e Z
  have hu := four_sifted_upper_finite (e := e) he Z hD hZ
  linarith

theorem fourSmallBudget_source_bound {N : ℕ} (hN : 512 ≤ N) {δ : ℝ} (hδ : 0 < δ) :
    fourSmallBudget (sqrt ((N : ℝ) ^ (1 / 2 - δ))) ≤
      (2 * (1 / alpha)^4) * (N : ℝ) ^ (1 / 4 : ℝ) := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hZ : sqrt ((N : ℝ) ^ (1 / 2 - δ)) ≤ (N : ℝ) ^ (1 / 4 : ℝ) := by
    rw [sqrt_eq_rpow, ← rpow_mul (Nat.cast_nonneg N)]
    exact rpow_le_rpow_of_exponent_le hN1 (by linarith)
  have h1 : (1 : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) := by
    simpa only [rpow_zero] using
      rpow_le_rpow_of_exponent_le hN1 (show (0 : ℝ) ≤ 1 / 4 by norm_num)
  have hfloor := Nat.floor_le (sqrt_nonneg ((N : ℝ) ^ (1 / 2 - δ)))
  unfold fourSmallBudget
  rw [max_eq_left (sqrt_nonneg _), Nat.cast_add, Nat.cast_one]
  calc
    _ ≤ ((1 / alpha)^4) * (2 * (N : ℝ) ^ (1 / 4 : ℝ)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith
    _ = _ := by ring

theorem fourSmall_error_paid {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℕ, 512 ≤ T ∧ ∀ N : ℕ, T ≤ N → ∀ δ : ℝ, 0 < δ →
      fourSmallBudget (sqrt ((N : ℝ) ^ (1 / 2 - δ))) ≤ ε * N / log N ^ 2 := by
  have hk : 0 < alpha := by norm_num [alpha, truncatedSixthLowerAlpha]
  obtain ⟨T, hT, hp⟩ := ninth_power_log_error_budget 0
    (show 0 < 2 * (1 / alpha)^4 by positivity) (show (0 : ℝ) < 3 / 4 by norm_num) hε
  refine ⟨T, hT, ?_⟩
  intro N hN δ hδ
  have hNR : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  calc
    _ ≤ (2 * (1 / alpha)^4) * (N : ℝ) ^ (1 / 4 : ℝ) :=
      fourSmallBudget_source_bound (hT.trans hN) hδ
    _ = (2 * (1 / alpha)^4) * N * log N ^ (0 : ℕ) / (N : ℝ) ^ (3 / 4 : ℝ) := by
      rw [show (1 / 4 : ℝ) = 1 - 3 / 4 by norm_num, rpow_sub hNR, rpow_one, pow_zero]
      ring
    _ ≤ _ := hp N hN

end Wu2008DoubleSieve.LastPrimeFour

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.LastPrimeFourPhysicalSieveEndpoint

namespace Wu2008DoubleSieve.LastPrimeFour

open Finset Real Filter

open scoped Classical Topology

noncomputable def fourDensityCoefficient (δ ρ : ℝ) : ℝ :=
  (1 + ρ) * (1 + ρ * exp (-eulerMascheroniConstant)) * (8 / (1 - 2 * δ))

theorem fourR1_error_paid {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ T : ℕ, 512 ≤ T ∧ ∀ N : ℕ, T ≤ N → ∀ e : Bool, ∀ Z : ℝ,
      signedR1 N e (⌊(N : ℝ) ^ (1 / 2 - δ)⌋₊ + 1) Z ≤
        ε * N / log N ^ (2 : ℕ) := by
  obtain ⟨C₀, hC₀, T1, _, hR⟩ := both_signed_aggregate_distribution 3 (by norm_num) hδ
  let C : ℝ := ((layerBound : ℝ)+1)*C₀
  have hC : 0 < C := by positivity
  have hR1 := hR
  obtain ⟨T2, hT2, hpay⟩ := ninth_log_cube_error_budget hC hε
  refine ⟨max T1 T2, hT2.trans (le_max_right _ _), ?_⟩
  intro N hN e Z
  have h := hR1 N ((le_max_left _ _).trans hN) e Z
  rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, rpow_natCast] at h
  exact h.trans (hpay N ((le_max_right _ _).trans hN))

theorem four_all_errors_paid {δ ε : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1 / 2) (hε : 0 < ε) :
    ∃ T : ℕ, 512 ≤ T ∧ ∀ N : ℕ, T ≤ N → ∀ e : Bool,
      signedR1 N e (⌊(N : ℝ) ^ (1 / 2 - δ)⌋₊ + 1)
          (sqrt ((N : ℝ) ^ (1 / 2 - δ))) +
        fourR2 N e (⌊(N : ℝ) ^ (1 / 2 - δ)⌋₊ + 1)
          (sqrt ((N : ℝ) ^ (1 / 2 - δ))) +
        fourSmallBudget (sqrt ((N : ℝ) ^ (1 / 2 - δ))) ≤
          ε * N / log N ^ (2 : ℕ) := by
  obtain ⟨T1, hT1, h1⟩ := fourR1_error_paid hδ (show 0 < ε / 3 by positivity)
  obtain ⟨T2, _, h2⟩ := fourR2_error_paid (show 0 < ε / 3 by positivity)
  obtain ⟨T3, _, h3⟩ := fourSmall_error_paid (show 0 < ε / 3 by positivity)
  refine ⟨max T1 (max T2 T3), hT1.trans (le_max_left _ _), ?_⟩
  intro N hN e
  have hp1 := h1 N ((le_max_left _ _).trans hN) e (sqrt ((N : ℝ) ^ (1 / 2 - δ)))
  have hp2 := h2 N ((le_max_left T2 T3).trans ((le_max_right _ _).trans hN)) e δ hδ hδhi
  have hp3 := h3 N ((le_max_right T2 T3).trans ((le_max_right _ _).trans hN)) δ hδ
  calc
    _ ≤ ε / 3 * N / log N ^ 2 + ε / 3 * N / log N ^ 2 +
        ε / 3 * N / log N ^ 2 := add_le_add (add_le_add hp1 hp2) hp3
    _ = _ := by ring

theorem fourPhysical_source_density {δ ρ : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1 / 2) (hρ : 0 < ρ) :
    ∃ T : ℕ, 512 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      ∀ e : Bool,
      ((original N e).card : ℝ) ≤
        (fourDensityCoefficient δ ρ * wuSingularSeries N / log N) * fourMass N e +
        signedR1 N e (⌊(N : ℝ) ^ (1 / 2 - δ)⌋₊ + 1)
          (sqrt ((N : ℝ) ^ (1 / 2 - δ))) +
        fourR2 N e (⌊(N : ℝ) ^ (1 / 2 - δ)⌋₊ + 1)
          (sqrt ((N : ℝ) ^ (1 / 2 - δ))) +
        fourSmallBudget (sqrt ((N : ℝ) ^ (1 / 2 - δ))) := by
  obtain ⟨T, _, hT⟩ := omega3_source_rosser_density hδ hδhi hρ
  refine ⟨max T 512, le_max_right _ _, ?_⟩
  intro N hN he e
  have hN512 := (le_max_right T 512).trans hN
  have hg := omega3_source_sieve_geometry (by omega : 2 ≤ N) hδ hδhi
  have hf := fourPhysical_upper_finite (by omega) e he
    (sqrt ((N : ℝ) ^ (1 / 2 - δ))) hg.2.2.2.2.1 hg.2.2.2.2.2.1
  have hd := mul_le_mul_of_nonneg_left
    (hT N ((le_max_left _ _).trans hN) he) (fourMass_nonneg N e)
  change fourMass N e * _ ≤ fourMass N e *
    (fourDensityCoefficient δ ρ * wuSingularSeries N / log N) at hd
  calc
    _ ≤ fourMass N e *
        (fourDensityCoefficient δ ρ * wuSingularSeries N / log N) +
        signedR1 N e (⌊(N : ℝ) ^ (1 / 2 - δ)⌋₊ + 1)
          (sqrt ((N : ℝ) ^ (1 / 2 - δ))) +
        fourR2 N e (⌊(N : ℝ) ^ (1 / 2 - δ)⌋₊ + 1)
          (sqrt ((N : ℝ) ^ (1 / 2 - δ))) +
        fourSmallBudget (sqrt ((N : ℝ) ^ (1 / 2 - δ))) := by linarith
    _ = _ := by ring

theorem fourPhysical_source_error_paid {δ ρ ε : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1 / 2) (hρ : 0 < ρ) (hε : 0 < ε) :
    ∃ T : ℕ, 512 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      ∀ e : Bool,
      ((original N e).card : ℝ) ≤
        (fourDensityCoefficient δ ρ * wuSingularSeries N / log N) * fourMass N e +
          ε * N / log N ^ (2 : ℕ) := by
  obtain ⟨T1, hT1, hu⟩ := fourPhysical_source_density hδ hδhi hρ
  obtain ⟨T2, _, he⟩ := four_all_errors_paid hδ hδhi hε
  refine ⟨max T1 T2, hT1.trans (le_max_left _ _), ?_⟩
  intro N hN heven e
  have hupper := hu N ((le_max_left _ _).trans hN) heven e
  have herror := he N ((le_max_right _ _).trans hN) e
  linarith

theorem four_density_parameters {ε : ℝ} (hε : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ d < 1 / 2 ∧ fourDensityCoefficient d d ≤ 8 + ε := by
  have hf : ContinuousAt (fun d => fourDensityCoefficient d d) 0 := by
    unfold fourDensityCoefficient
    fun_prop (disch := norm_num)
  obtain ⟨r, hr, hfr⟩ := Metric.continuousAt_iff.mp hf ε hε
  let d := min (r / 2) (1 / 20)
  have hd : 0 < d := lt_min (by positivity) (by norm_num)
  have hdr : d < r := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hd20 : d ≤ 1 / 20 := min_le_right _ _
  have hdist : dist d 0 < r := by simpa only [Real.dist_eq, sub_zero, abs_of_pos hd] using hdr
  have h := (abs_lt.mp (show |fourDensityCoefficient d d - fourDensityCoefficient 0 0| < ε by
    simpa only [Real.dist_eq] using hfr hdist)).2
  refine ⟨d, hd, by linarith, ?_⟩
  norm_num [fourDensityCoefficient] at h
  unfold fourDensityCoefficient
  linarith

theorem fourPhysical_upper_coefficient_eight {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℕ, 512 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      ∀ e : Bool,
      ((original N e).card : ℝ) ≤
        ((8 + ε) * wuSingularSeries N / log N) * fourMass N e +
          ε * wuSingularSeries N * N / log N ^ (2 : ℕ) := by
  have hc : 0 < wuSingularSeries 1 := wuSingularSeries_pos 1 (by norm_num)
  obtain ⟨d, hd, hdhi, hcoef⟩ := four_density_parameters hε
  obtain ⟨T, hT, hupper⟩ := fourPhysical_source_error_paid hd hdhi hd
    (show 0 < ε * wuSingularSeries 1 by positivity)
  refine ⟨T, hT, ?_⟩
  intro N hN he e
  have hNp : 0 < N := by omega
  have hlog : 0 < log (N : ℝ) := log_pos (by exact_mod_cast (show 1 < N by omega))
  have hC := wuSingularSeries_pos N hNp
  have hClow := wuSingularSeries_le_of_dvd (by norm_num : 0 < (1 : ℕ)) hNp (one_dvd N)
  have hmain :
      (fourDensityCoefficient d d * wuSingularSeries N / log N) * fourMass N e ≤
      ((8 + ε) * wuSingularSeries N / log N) * fourMass N e := by
    apply mul_le_mul_of_nonneg_right _ (fourMass_nonneg N e)
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef hC.le) hlog.le
  have herr : (ε * wuSingularSeries 1) * N / log N ^ (2 : ℕ) ≤
      ε * wuSingularSeries N * N / log N ^ (2 : ℕ) := by gcongr
  exact (hupper N hN he e).trans (add_le_add hmain herr)

theorem fourPhysical_upper_rawMass {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℕ, 512 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N → ∀ e : Bool,
      ((original N e).card : ℝ) ≤
        ((8 + ε) * wuSingularSeries N / log N) * fourRawMass N e +
          ε * wuSingularSeries N * N / log N ^ (2 : ℕ) := by
  obtain ⟨T,hT,hu⟩ := fourPhysical_upper_coefficient_eight hε
  refine ⟨T,hT,?_⟩
  intro N hN he e
  have hNp : 0 < N := by omega
  have hlog : 0 < log (N : ℝ) := log_pos (by exact_mod_cast (show 1 < N by omega))
  have hC := wuSingularSeries_pos N hNp
  have hcoef : 0 ≤ (8 + ε) * wuSingularSeries N / log N := by positivity
  exact (hu N hN he e).trans (add_le_add
    (mul_le_mul_of_nonneg_left (fourMass_le_rawMass N e) hcoef) le_rfl)

theorem physical10_physical11_upper_rawMass {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℕ, 512 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      ((TruncatedFourPhysical.Physical10 N).card : ℝ) ≤
        ((8 + ε) * wuSingularSeries N / log N) * FourRoughClosedMass.rawMass10 N +
          ε * wuSingularSeries N * N / log N ^ (2 : ℕ) ∧
      ((TruncatedFourPhysical.Physical11 N).card : ℝ) ≤
        ((8 + ε) * wuSingularSeries N / log N) * FourRoughClosedMass.rawMass11 N +
          ε * wuSingularSeries N * N / log N ^ (2 : ℕ) := by
  obtain ⟨T,hT,hu⟩ := fourPhysical_upper_rawMass hε
  exact ⟨T,hT,fun N hN he => ⟨hu N hN he false,hu N hN he true⟩⟩

end Wu2008DoubleSieve.LastPrimeFour

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.FourRoughNestedQuadrature

namespace Wu2008DoubleSieve.FourRoughClosedMass

open Finset Set Real MeasureTheory LiLiuPrereqBuchstab

open scoped Classical

noncomputable section

def Q3 (N : ℕ) (e : Bool) (x y z : ℝ) : ℝ :=
  primeOrderedClosedSum N (lower e z) (upper e z) (F x y z)

def Q2 (N : ℕ) (e : Bool) (x y : ℝ) : ℝ :=
  primeOrderedClosedSum N (cap y) beta (Q3 N e x y)

def Q1 (N : ℕ) (e : Bool) (x : ℝ) : ℝ :=
  primeOrderedClosedSum N (cap x) beta (Q2 N e x)

def Q0 (N : ℕ) (e : Bool) : ℝ :=
  primeOrderedClosedSum N alpha beta (Q1 N e)

theorem closed_coord {N p : ℕ} {a b : ℝ} (hN : 1 < N)
    (hp : p ∈ primesIcc ((N : ℝ)^a) ((N : ℝ)^b)) : coord N p ∈ Icc a b := by
  obtain ⟨hpp,hlo,hhi⟩ := (mem_primesIcc (rpow_nonneg (Nat.cast_nonneg N) b)).mp hp
  exact coord_bounds hN hpp.pos hlo hhi

theorem subwindow_mass {N : ℕ} {a b : ℝ} (hN : 1 < N)
    (ha : a ∈ low) (hb : b ∈ low) (hm : windowMass N ≤ 5) :
    (∑ p ∈ primesIcc ((N : ℝ)^a) ((N : ℝ)^b), 1/(p : ℝ)) ≤ 5 := by
  apply (sum_le_sum_of_subset_of_nonneg (s := primesIcc ((N : ℝ)^a) ((N : ℝ)^b))
    (t := window N) ?_ (by intros; positivity)).trans hm
  intro p hp
  have hc := closed_coord hN hp
  have hprime := ((mem_primesIcc (rpow_nonneg (Nat.cast_nonneg N) b)).mp hp).1
  exact mem_window_of_coord hN hprime ⟨ha.1.trans hc.1,hc.2.trans hb.2⟩

theorem closed_replace {N : ℕ} {a b eta : ℝ} {f g : ℝ → ℝ}
    (hN : 1 < N) (ha : a ∈ low) (hb : b ∈ low) (hm : windowMass N ≤ 5)
    (he : 0 ≤ eta) (hd : ∀ t ∈ low, |f t-g t| ≤ eta) :
    |primeOrderedClosedSum N a b f-primeOrderedClosedSum N a b g| ≤ 5*eta := by
  have hs : |primeOrderedClosedSum N a b f-primeOrderedClosedSum N a b g| ≤
      eta*(∑ p ∈ primesIcc ((N : ℝ)^a) ((N : ℝ)^b), 1/(p : ℝ)) := by
    simp only [primeOrderedClosedSum, ← sum_sub_distrib, mul_sum]
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro p hp
    have hc := closed_coord hN hp
    have hpc : coord N p ∈ low := ⟨ha.1.trans hc.1,hc.2.trans hb.2⟩
    rw [← sub_div, abs_div, abs_of_nonneg (Nat.cast_nonneg p : (0 : ℝ) ≤ p)]
    exact (div_le_div_of_nonneg_right (hd _ hpc) (Nat.cast_nonneg p)).trans_eq
      (by rw [mul_one_div])
  have hm' := mul_le_mul_of_nonneg_left (subwindow_mass hN ha hb hm) he
  linarith only [hs,hm']

theorem Q0_uniform {epsilon : ℝ} (he : 0 < epsilon) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → ∀ e : Bool, |Q0 N e-J0 e| < epsilon := by
  let eta := epsilon/157
  have heta : 0 < eta := by dsimp [eta]; positivity
  obtain ⟨T0,hT0,hmass⟩ := windowMass_uniform
  obtain ⟨T1,hT1,h1⟩ := SeventhEighth.classical_low_weighted_uniform 15 7200 eta
    (by norm_num) (by norm_num) heta
  obtain ⟨T2,hT2,h2⟩ := SeventhEighth.classical_low_weighted_uniform 60 29250 eta
    (by norm_num) (by norm_num) heta
  obtain ⟨T3,hT3,h3⟩ := SeventhEighth.classical_low_weighted_uniform 240 116100 eta
    (by norm_num) (by norm_num) heta
  obtain ⟨T4,hT4,h4⟩ := SeventhEighth.classical_low_weighted_uniform 960 464400 eta
    (by norm_num) (by norm_num) heta
  refine ⟨max T0 (max T1 (max T2 (max T3 T4))), by omega, ?_⟩
  intro N hN e
  have hN1 : 1 < N := by omega
  have hm := hmass N (by omega)
  have hin (x y z : ℝ) (hx : x ∈ low) (hy : y ∈ low) (hz : z ∈ low) :
      |Q3 N e x y z-J3 e x y z| ≤ eta := by
    exact (h1 N (by omega) (F x y z) (lower e z) (upper e z)
      (low_continuous (F_fourth hx hy hz)) (fun t _ => F_bound x y z t)
      (F_fourth hx hy hz) (lower_low e z).1 (lower_le_upper e z) (upper_low e z).2).le
  have hmid (x y : ℝ) (hx : x ∈ low) (hy : y ∈ low) :
      |Q2 N e x y-J2 e x y| ≤ 6*eta := by
    have hr := closed_replace hN1 (cap_low y) beta_low hm heta.le
      (fun z hz => hin x y z hx hy hz)
    have hq := (h2 N (by omega) (J3 e x y) (cap y) beta
      (low_continuous (J3_third e hx hy)) (fun z _ => J3_bound e x y z)
      (J3_third e hx hy) (cap_low y).1 (cap_mem y).2 beta_low.2).le
    have ht := abs_sub_le (Q2 N e x y)
      (primeOrderedClosedSum N (cap y) beta (J3 e x y)) (J2 e x y)
    change |Q2 N e x y-primeOrderedClosedSum N (cap y) beta (J3 e x y)| ≤ _ at hr
    change |primeOrderedClosedSum N (cap y) beta (J3 e x y)-J2 e x y| ≤ _ at hq
    linarith only [hr,hq,ht]
  have hout (x : ℝ) (hx : x ∈ low) : |Q1 N e x-J1 e x| ≤ 31*eta := by
    have hr := closed_replace hN1 (cap_low x) beta_low hm
      (show 0 ≤ 6*eta by positivity) (fun y hy => hmid x y hx hy)
    have hq := (h3 N (by omega) (J2 e x) (cap x) beta
      (low_continuous (J2_second e hx)) (fun y _ => J2_bound e x y)
      (J2_second e hx) (cap_low x).1 (cap_mem x).2 beta_low.2).le
    have ht := abs_sub_le (Q1 N e x)
      (primeOrderedClosedSum N (cap x) beta (J2 e x)) (J1 e x)
    change |Q1 N e x-primeOrderedClosedSum N (cap x) beta (J2 e x)| ≤ _ at hr
    change |primeOrderedClosedSum N (cap x) beta (J2 e x)-J1 e x| ≤ _ at hq
    linarith only [hr,hq,ht]
  have hr := closed_replace hN1 alpha_low beta_low hm
    (show 0 ≤ 31*eta by positivity) hout
  have hq := (h4 N (by omega) (J1 e) alpha beta
    (low_continuous (J1_lip e)) (fun x _ => J1_bound e x)
    (J1_lip e) alpha_low.1 fixed_geometry.2.2.1 beta_low.2).le
  have ht := abs_sub_le (Q0 N e) (primeOrderedClosedSum N alpha beta (J1 e)) (J0 e)
  change |Q0 N e-primeOrderedClosedSum N alpha beta (J1 e)| ≤ _ at hr
  change |primeOrderedClosedSum N alpha beta (J1 e)-J0 e| ≤ _ at hq
  dsimp [eta] at hr hq
  linarith only [hr,hq,ht,he]

end

end Wu2008DoubleSieve.FourRoughClosedMass

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.FourRoughOriginalIdentification

namespace Wu2008DoubleSieve.FourRoughClosedMass

open Finset Set Real MeasureTheory LiLiuPrereqBuchstab TruncatedFourPhysical

open scoped Classical

noncomputable section

def labelSet (N : ℕ) (e : Bool) : Finset Quad :=
  labels N (fun c => if e then (N : ℝ)^beta else c)
    (fun c => if e then (N : ℝ)^lam/c else (N : ℝ)^beta)

theorem labelSet_eq (N : ℕ) (e : Bool) :
    labelSet N e = if e then labels11 N else labels10 N := by
  cases e <;> rfl

theorem mainMass_nested (N : ℕ) (l u : ℕ → ℝ) :
    mainMass N (labels N l u) =
      ∑ a ∈ primesIcc ((N : ℝ)^alpha) ((N : ℝ)^beta),
      ∑ b ∈ primesIcc a ((N : ℝ)^beta),
      ∑ c ∈ primesIcc b ((N : ℝ)^beta),
      ∑ d ∈ primesIcc (l c) (u c),
        density (coord N a) (coord N b) (coord N c) (coord N d)/(a*b*c*d : ℝ) := by
  simp only [mainMass, labels, sum_map, sum_sigma, mainTerm, fourModulusProduct, Nat.cast_mul]
  rfl

theorem rpow_coord {N p : ℕ} (hN : 1 < N) (hp : 0 < p) :
    (N : ℝ)^(coord N p) = p := by
  have hn : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hp' : 0 < (p : ℝ) := by exact_mod_cast hp
  have hl : log (N : ℝ) ≠ 0 := (log_pos (by exact_mod_cast hN)).ne'
  rw [rpow_def_of_pos hn]
  have he : log (N : ℝ)*coord N p = log p := by unfold coord; field_simp
  rw [he,exp_log hp']

theorem prime_row_coord {N p q : ℕ} (hN : 1 < N)
    (hp : coord N p ∈ Icc alpha beta) (hpp : 0 < p)
    (hq : q ∈ primesIcc p ((N : ℝ)^beta)) : coord N q ∈ Icc alpha beta := by
  rw [← rpow_coord hN hpp] at hq
  have hc := closed_coord hN hq
  exact ⟨hp.1.trans hc.1,hc.2⟩

theorem last_windows {N c : ℕ} (hN : 1 < N) (hc : 0 < c)
    (hcoord : coord N c ∈ Icc alpha beta) (e : Bool) :
    (N : ℝ)^(lower e (coord N c)) = (if e then (N : ℝ)^beta else c) ∧
    (N : ℝ)^(upper e (coord N c)) = (if e then (N : ℝ)^lam/c else (N : ℝ)^beta) := by
  have hn : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  cases e
  · simp only [lower,upper,Bool.false_eq_true,↓reduceIte,cap_eq hcoord]
    exact ⟨rpow_coord hN hc, trivial⟩
  · simp only [lower,upper,↓reduceIte,cap_eq hcoord]
    exact ⟨trivial, by rw [rpow_sub hn, rpow_coord hN hc]⟩

theorem F_actual {N a b c d : ℕ} (hN : 1 < N) (e : Bool)
    (hq : (a,b,c,d) ∈ labelSet N e) :
    F (coord N a) (coord N b) (coord N c) (coord N d) =
      density (coord N a) (coord N b) (coord N c) (coord N d) := by
  rw [labelSet_eq] at hq
  cases e
  · change (a,b,c,d) ∈ labels10 N at hq
    obtain ⟨ha,hab,hbc,hcd,hd⟩ := ten_coordinates hN hq
    rw [F,cap_eq ⟨ha,hab.trans (hbc.trans (hcd.trans hd))⟩,
      cap_eq ⟨ha.trans hab,hbc.trans (hcd.trans hd)⟩,
      cap_eq ⟨ha.trans (hab.trans hbc),hcd.trans hd⟩]
    exact ten_clip_identity ha hab hbc hcd hd
  · change (a,b,c,d) ∈ labels11 N at hq
    obtain ⟨ha,hab,hbc,hc,_,hd⟩ := eleven_coordinates hN hq
    rw [F,cap_eq ⟨ha,hab.trans (hbc.trans hc)⟩,
      cap_eq ⟨ha.trans hab,hbc.trans hc⟩,
      cap_eq ⟨ha.trans (hab.trans hbc),hc⟩]
    exact eleven_clip_identity ha hab hbc hc hd

theorem coord_eq_log (N p : ℕ) : coord N p = log (p : ℝ) / log (N : ℝ) := rfl

theorem mainMass_eq_Q0 {N : ℕ} (hN : 1 < N) (e : Bool) :
    mainMass N (labelSet N e) = Q0 N e := by
  rw [labelSet, mainMass_nested]
  unfold Q0 primeOrderedClosedSum
  apply sum_congr rfl
  intro a ha
  have hca := closed_coord hN ha
  have hpa := ((mem_primesIcc (rpow_nonneg (Nat.cast_nonneg N) beta)).mp ha).1
  unfold Q1 primeOrderedClosedSum
  simp only [← coord_eq_log]
  rw [cap_eq hca,rpow_coord hN hpa.pos,sum_div]
  apply sum_congr rfl
  intro b hb
  have hcb := prime_row_coord hN hca hpa.pos hb
  have hpb := ((mem_primesIcc (rpow_nonneg (Nat.cast_nonneg N) beta)).mp hb).1
  unfold Q2 primeOrderedClosedSum
  simp only [← coord_eq_log]
  rw [cap_eq hcb,rpow_coord hN hpb.pos,sum_div,sum_div]
  apply sum_congr rfl
  intro c hc
  have hcc := prime_row_coord hN hcb hpb.pos hc
  have hpc := ((mem_primesIcc (rpow_nonneg (Nat.cast_nonneg N) beta)).mp hc).1
  unfold Q3 primeOrderedClosedSum
  simp only [← coord_eq_log]
  obtain ⟨hl,hu⟩ := last_windows hN hpc.pos hcc e
  rw [hl,hu,sum_div,sum_div,sum_div]
  apply sum_congr rfl
  intro d hd
  have hq : (a,b,c,d) ∈ labelSet N e := mem_labels.mpr ⟨ha,hb,hc,hd⟩
  rw [F_actual hN e hq]
  ring

theorem J0_eq_I10 : J0 false = I10 := by
  unfold J0 J1 J2 J3 I10
  simp_rw [← intervalIntegral.integral_div]
  apply intervalIntegral.integral_congr
  intro x hx
  dsimp only
  rw [uIcc_of_le fixed_geometry.2.2.1] at hx
  rw [cap_eq hx]
  apply intervalIntegral.integral_congr
  intro y hy
  dsimp only
  rw [uIcc_of_le hx.2] at hy
  have hy' : y ∈ Icc alpha beta := ⟨hx.1.trans hy.1,hy.2⟩
  rw [cap_eq hy']
  apply intervalIntegral.integral_congr
  intro z hz
  dsimp only
  rw [uIcc_of_le hy.2] at hz
  have hz' : z ∈ Icc alpha beta := ⟨hy'.1.trans hz.1,hz.2⟩
  simp only [lower,upper,Bool.false_eq_true,↓reduceIte,cap_eq hz']
  apply intervalIntegral.integral_congr
  intro t ht
  dsimp only
  rw [uIcc_of_le hz.2] at ht
  rw [F,cap_eq hx,cap_eq hy',cap_eq hz',ten_clip_identity hx.1 hy.1 hz.1 ht.1 ht.2]
  rw [← kernel_identity]
  ring

theorem J0_eq_I11 : J0 true = I11 := by
  unfold J0 J1 J2 J3 I11
  simp_rw [← intervalIntegral.integral_div]
  apply intervalIntegral.integral_congr
  intro x hx
  dsimp only
  rw [uIcc_of_le fixed_geometry.2.2.1] at hx
  rw [cap_eq hx]
  apply intervalIntegral.integral_congr
  intro y hy
  dsimp only
  rw [uIcc_of_le hx.2] at hy
  have hy' : y ∈ Icc alpha beta := ⟨hx.1.trans hy.1,hy.2⟩
  rw [cap_eq hy']
  apply intervalIntegral.integral_congr
  intro z hz
  dsimp only
  rw [uIcc_of_le hy.2] at hz
  have hz' : z ∈ Icc alpha beta := ⟨hy'.1.trans hz.1,hz.2⟩
  simp only [lower,upper,↓reduceIte,cap_eq hz']
  apply intervalIntegral.integral_congr
  intro t ht
  dsimp only
  have hb : beta ≤ lam-z := by linarith [fixed_geometry.2.2.2.2.2.2.1,hz.2]
  rw [uIcc_of_le hb] at ht
  rw [F,cap_eq hx,cap_eq hy',cap_eq hz',eleven_clip_identity hx.1 hy.1 hz.1 hz.2 ht.2]
  rw [← kernel_identity]
  ring

end

end Wu2008DoubleSieve.FourRoughClosedMass

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.FourRoughClassicalSharpMass

namespace Wu2008DoubleSieve.FourRoughClosedMass

open Real

noncomputable section

theorem mainMass_integral_uniform {epsilon : ℝ} (he : 0 < epsilon) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N →
      |mainMass N (labels10 N) - I10| < epsilon ∧
      |mainMass N (labels11 N) - I11| < epsilon := by
  obtain ⟨T,hT,hq⟩ := Q0_uniform he
  refine ⟨T,hT,?_⟩
  intro N hN
  have hN1 : 1 < N := by omega
  have h10 := hq N hN false
  have h11 := hq N hN true
  rw [← mainMass_eq_Q0 hN1 false, J0_eq_I10] at h10
  rw [← mainMass_eq_Q0 hN1 true, J0_eq_I11] at h11
  simpa only [labelSet_eq, Bool.false_eq_true, ↓reduceIte] using And.intro h10 h11

theorem rawMass_integral_sharp_bounds {epsilon : ℝ} (he : 0 < epsilon) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N →
      rawMass10 N ≤ (I10 + epsilon) * ((N : ℝ) / log (N : ℝ)) ∧
      rawMass11 N ≤ (I11 + epsilon) * ((N : ℝ) / log (N : ℝ)) := by
  have hh : 0 < epsilon / 2 := by positivity
  obtain ⟨T1,hT1,hmain⟩ := mainMass_integral_uniform hh
  obtain ⟨T2,hT2,hraw⟩ := rawMass_main_epsilon hh
  refine ⟨max T1 T2, by omega, ?_⟩
  intro N hN
  have hlog : 0 < log (N : ℝ) := log_pos (by exact_mod_cast (show 1 < N by omega))
  have hscale : 0 ≤ (N : ℝ) / log (N : ℝ) := by positivity
  obtain ⟨hm10,hm11⟩ := hmain N (by omega)
  obtain ⟨hr10,hr11⟩ := hraw N (by omega)
  have hp10 : mainMass N (labels10 N) + epsilon / 2 ≤ I10 + epsilon := by
    have h := (abs_lt.mp hm10).2
    linarith only [h]
  have hp11 : mainMass N (labels11 N) + epsilon / 2 ≤ I11 + epsilon := by
    have h := (abs_lt.mp hm11).2
    linarith only [h]
  exact ⟨hr10.trans (mul_le_mul_of_nonneg_right hp10 hscale),
    hr11.trans (mul_le_mul_of_nonneg_right hp11 hscale)⟩

end

end Wu2008DoubleSieve.FourRoughClosedMass

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.FourClassicalCoefficient

namespace Wu2008DoubleSieve.FourClassical

open Real FourRoughClosedMass

theorem physical10_physical11_classical_upper {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℕ, 512 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      ((TruncatedFourPhysical.Physical10 N).card : ℝ) ≤ (8 * I10 + ε) * wuSingularSeries N * N / log N ^ (2 : ℕ) ∧
      ((TruncatedFourPhysical.Physical11 N).card : ℝ) ≤ (8 * I11 + ε) * wuSingularSeries N * N / log N ^ (2 : ℕ) := by
  let η := min 1 (ε / (I10 + I11 + 10))
  have h7 := integrals_nonneg.1
  have h8 := integrals_nonneg.2
  have hη : 0 < η := lt_min (by norm_num) (div_pos hε (by linarith))
  have hη1 : η ≤ 1 := min_le_left _ _
  have hηε : η * (I10 + I11 + 10) ≤ ε :=
    (le_div_iff₀ (by linarith : 0 < I10 + I11 + 10)).mp (min_le_right _ _)
  have hc7 : (8 + η) * (I10 + η) + η ≤ 8 * I10 + ε := by
    nlinarith [mul_le_mul_of_nonneg_left hη1 hη.le, mul_nonneg hη.le h8]
  have hc8 : (8 + η) * (I11 + η) + η ≤ 8 * I11 + ε := by
    nlinarith [mul_le_mul_of_nonneg_left hη1 hη.le, mul_nonneg hη.le h7]
  obtain ⟨Ts, hTs, hs⟩ := LastPrimeFour.physical10_physical11_upper_rawMass hη
  obtain ⟨Tm, _, hm⟩ := rawMass_integral_sharp_bounds hη
  refine ⟨max Ts Tm, hTs.trans (le_max_left _ _), ?_⟩
  intro N hN he
  have hNs := (le_max_left Ts Tm).trans hN
  have hNm := (le_max_right Ts Tm).trans hN
  have h512 := hTs.trans hNs
  have hNpos : 0 < N := by omega
  have hlog : 0 < log (N : ℝ) := log_pos (by exact_mod_cast (show 1 < N by omega))
  have hC := (wuSingularSeries_pos N hNpos).le
  obtain ⟨hs7, hs8⟩ := hs N hNs he
  obtain ⟨hm7, hm8⟩ := hm N hNm
  have transfer (X M J : ℝ)
      (hx : X ≤ ((8 + η) * wuSingularSeries N / log N) * M +
        η * wuSingularSeries N * N / log N ^ (2 : ℕ))
      (hmass : M ≤ (J + η) * (N / log N))
      (hc : (8 + η) * (J + η) + η ≤ 8 * J + ε) :
      X ≤ (8 * J + ε) * wuSingularSeries N * N / log N ^ (2 : ℕ) := by
    calc
      X ≤ ((8 + η) * wuSingularSeries N / log N) * ((J + η) * (N / log N)) +
          η * wuSingularSeries N * N / log N ^ (2 : ℕ) :=
        hx.trans (add_le_add
          (mul_le_mul_of_nonneg_left hmass
            (show 0 ≤ (8 + η) * wuSingularSeries N / log N by positivity)) le_rfl)
      _ = ((8 + η) * (J + η) + η) * wuSingularSeries N * N / log N ^ (2 : ℕ) := by
        field_simp
      _ ≤ _ := by gcongr
  exact ⟨transfer _ _ _ hs7 hm7 hc7, transfer _ _ _ hs8 hm8 hc8⟩

theorem physical10_physical11_sum_classical_upper {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℕ, 512 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      ((TruncatedFourPhysical.Physical10 N).card : ℝ) + ((TruncatedFourPhysical.Physical11 N).card : ℝ) ≤
        (8 * I10 + 8 * I11 + ε) * wuSingularSeries N * N / log N ^ (2 : ℕ) := by
  obtain ⟨T, hT, hu⟩ := physical10_physical11_classical_upper (show 0 < ε / 2 by positivity)
  refine ⟨T, hT, ?_⟩
  intro N hN he
  obtain ⟨h7, h8⟩ := hu N hN he
  ring_nf at h7 h8 ⊢
  linarith only [h7, h8]

end Wu2008DoubleSieve.FourClassical

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.TruncatedElevenClassicalLower

namespace Wu2008DoubleSieve.TruncatedElevenClassicalLower

open Finset Real SingleUpperCounts SingleUpperClassicalLimit

open scoped Classical

theorem truncated_fixed_classical_lower {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℕ, 512 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      (24*wuLowerCoefficient (1/(2*truncatedSixthLowerAlpha)) +
        8*wuLowerCoefficient (1/(2*truncatedSixthLowerBeta)) + fifthPairFlin +
        truncatedSixthLowerF6lin + 47/481250 -
        Glin (1/3) - Glin truncatedSixthLowerSigma - 8*J9 -
        16*SeventhEighth.J7 - 8*SeventhEighth.J8 -
        8*FourRoughClosedMass.I10 - 8*FourRoughClosedMass.I11 - ε)*
          wuSingularSeries N*N/log N^(2 : ℕ) ≤
      (truncatedSixthFixedExpression N : ℝ) := by
  obtain ⟨T1, hT1, h1⟩ :=
    TruncatedElevenSeventhEighthClassicalLower.truncated_fixed_seventh_eighth_classical_lower
      (half_pos hε)
  obtain ⟨T2, _, h2⟩ := FourClassical.physical10_physical11_sum_classical_upper (half_pos hε)
  refine ⟨max T1 T2, hT1.trans (le_max_left _ _), ?_⟩
  intro N hN he
  have ha := h1 N ((le_max_left T1 T2).trans hN) he
  have hb := h2 N ((le_max_right T1 T2).trans hN) he
  ring_nf at ha hb ⊢
  linarith only [ha, hb]

end Wu2008DoubleSieve.TruncatedElevenClassicalLower

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.TruncatedElevenClassicalCountLower

namespace Wu2008DoubleSieve.TruncatedElevenClassicalCountLower

open Finset Real Filter SingleUpperCounts SingleUpperClassicalLimit

open scoped Classical Topology

noncomputable def classicalCoefficient : ℝ :=
  24*wuLowerCoefficient (1/(2*truncatedSixthLowerAlpha)) +
    8*wuLowerCoefficient (1/(2*truncatedSixthLowerBeta)) + fifthPairFlin +
    truncatedSixthLowerF6lin + 47/481250 -
    Glin (1/3) - Glin truncatedSixthLowerSigma - 8*J9 -
    16*SeventhEighth.J7 - 8*SeventhEighth.J8 -
    8*FourRoughClosedMass.I10 - 8*FourRoughClosedMass.I11

theorem fixed_cutoff_eventually_admissible :
    ∃ T : ℕ, 512 ≤ T ∧ ∀ N : ℕ, T ≤ N →
      2 ≤ (N : ℝ) ^ (100 / 1327 : ℝ) := by
  obtain ⟨T, hT⟩ := eventually_atTop.mp
    (((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 100 / 1327)).comp
      tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop (2 : ℝ)))
  exact ⟨max T 512, le_max_right _ _, fun N hN =>
    hT N ((le_max_left _ _).trans hN)⟩

theorem exceptional_power_error_paid {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℕ, 512 ≤ T ∧ ∀ N : ℕ, T ≤ N →
      truncatedSixthErrorConstant * (N : ℝ) ^ (1 - (100 / 1327 : ℝ)) ≤
        ε * wuSingularSeries N * N / log N ^ (2 : ℕ) := by
  have hc : 0 < wuSingularSeries 1 := wuSingularSeries_pos 1 (by norm_num)
  obtain ⟨T, hT, hpay⟩ := ninth_power_log_error_budget 0
    truncatedSixthErrorConstant_pos (by norm_num : (0 : ℝ) < 100 / 1327)
    (show 0 < ε * wuSingularSeries 1 by positivity)
  refine ⟨T, hT, ?_⟩
  intro N hN
  have hNp : 0 < N := by omega
  have hNR : (0 : ℝ) < N := by exact_mod_cast hNp
  have hClow := wuSingularSeries_le_of_dvd (by norm_num : 0 < (1 : ℕ))
    hNp (one_dvd N)
  have hscale := mul_le_mul_of_nonneg_left hClow
    (show 0 ≤ ε * N / log N ^ (2 : ℕ) by positivity)
  calc
    _ = truncatedSixthErrorConstant * N * log N ^ (0 : ℕ) /
        (N : ℝ) ^ (100 / 1327 : ℝ) := by
      rw [rpow_sub hNR, rpow_one, pow_zero]
      ring
    _ ≤ (ε * wuSingularSeries 1) * N / log N ^ (2 : ℕ) := hpay N hN
    _ = (ε * N / log N ^ (2 : ℕ)) * wuSingularSeries 1 := by ring
    _ ≤ (ε * N / log N ^ (2 : ℕ)) * wuSingularSeries N := hscale
    _ = _ := by ring

end Wu2008DoubleSieve.TruncatedElevenClassicalCountLower

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.ClassicalAnalyticLeaves

namespace Wu2008DoubleSieve.ClassicalAnalyticLeaves

open Real Set MeasureTheory

open scoped Interval

open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne

theorem lower_nonneg {s : ℝ} (hs : 0 < s) : 0 ≤ wuLowerCoefficient s := by
  exact div_nonneg (mul_nonneg hs.le (jr1965f_nonneg hs)) (by positivity)

theorem upper_mono {s t : ℝ} (hs : 2 ≤ s) (hst : s ≤ t) :
    wuUpperCoefficient s ≤ wuUpperCoefficient t := by
  have h := wuUpperCoefficient_sub_eq_integral hs hst
  have hi : 0 ≤ ∫ u in (s-1)..(t-1), wuLowerCoefficient u / u := by
    apply intervalIntegral.integral_nonneg (by linarith)
    intro u hu
    have hu0 : 0 < u := by linarith [hu.1]
    exact div_nonneg (lower_nonneg hu0) hu0.le
  linarith

theorem upper_ge_one {s : ℝ} (hs : 1 ≤ s) : 1 ≤ wuUpperCoefficient s := by
  by_cases h3 : s ≤ 3
  · exact le_of_eq (jr1965F_normalized_initial (by linarith) h3).symm
  · have h := upper_mono (by norm_num : (2 : ℝ) ≤ 3) (le_of_not_ge h3)
    have hinit : wuUpperCoefficient 3 = 1 := jr1965F_normalized_initial (by norm_num) le_rfl
    linarith

theorem integral_reciprocal {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∫ u in a..b, 1/u) = log b - log a := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro u hu
    rw [uIcc_of_le hab] at hu
    simpa only [one_div] using hasDerivAt_log (ha.trans_le hu.1).ne'
  · apply ContinuousOn.intervalIntegrable
    exact continuousOn_const.div continuousOn_id (fun u hu => by
      rw [uIcc_of_le hab] at hu
      exact (ha.trans_le hu.1).ne')

theorem lower_ge_log {s : ℝ} (hs : 2 ≤ s) : log (s-1) ≤ wuLowerCoefficient s := by
  have hrec := wuLowerCoefficient_sub_eq_integral (le_rfl : (2 : ℝ) ≤ 2) hs
  have hz : wuLowerCoefficient 2 = 0 := by
    simp [wuLowerCoefficient, jr1965f_initial le_rfl]
  have hi : (∫ u in (1 : ℝ)..(s-1), 1/u) ≤
      ∫ u in (1 : ℝ)..(s-1), wuUpperCoefficient u/u := by
    apply intervalIntegral.integral_mono_on (by linarith)
    · exact (continuousOn_const.div continuousOn_id (fun u hu => by
        rw [uIcc_of_le (by linarith : (1 : ℝ) ≤ s-1)] at hu
        change u ≠ 0
        linarith [hu.1])).intervalIntegrable
    · exact wuUpperCoefficient_div_intervalIntegrable (by norm_num) (by linarith)
    · intro u hu
      exact div_le_div_of_nonneg_right (upper_ge_one hu.1) (by linarith [hu.1])
  rw [integral_reciprocal (by norm_num) (by linarith), log_one, sub_zero] at hi
  norm_num only [show (2 : ℝ)-1=1 by norm_num, hz, sub_zero] at hrec
  linarith

end Wu2008DoubleSieve.ClassicalAnalyticLeaves

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.ClassicalFourBounds

namespace Wu2008DoubleSieve.ClassicalFourBounds

open Real Set MeasureTheory FourRoughClosedMass

open scoped Interval

theorem integral_power_tail (C a b : ℝ) (n : ℕ) :
    (∫ x in a..b, C*(b-x)^n) = C*(b-a)^(n+1)/(n+1) := by
  have hd (x : ℝ) : HasDerivAt (fun x => -C*(b-x)^(n+1)/(n+1))
      (C*(b-x)^n) x := by
    have h := ((((hasDerivAt_const x b).sub (hasDerivAt_id x)).pow (n+1)).const_mul (-C)).div_const (n+1)
    have hn : (n : ℝ)+1 ≠ 0 := by positivity
    convert h using 1 <;> first | rfl | (simp; field_simp)
  have hi : IntervalIntegrable (fun x : ℝ => C*(b-x)^n) volume a b :=
    (by fun_prop : Continuous (fun x : ℝ => C*(b-x)^n)).intervalIntegrable a b
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) hi
  rw [he]
  simp only [sub_self, zero_pow (Nat.succ_ne_zero n), mul_zero, zero_div, zero_sub]
  ring

theorem integral_le_power {f : ℝ → ℝ} {a b C : ℝ} (hf : Continuous f) (hab : a ≤ b)
    (n : ℕ) (hb : ∀ x ∈ Icc a b, f x ≤ C*(b-x)^n) :
    (∫ x in a..b, f x) ≤ C*(b-a)^(n+1)/(n+1) := by
  rw [← integral_power_tail]
  exact intervalIntegral.integral_mono_on hab (hf.intervalIntegrable a b)
    ((by fun_prop : Continuous (fun x : ℝ => C*(b-x)^n)).intervalIntegrable a b) hb

noncomputable def cap : ℝ := 4/(7*alpha^5)

noncomputable def longCap : ℝ := cap*(lam-alpha-beta)

theorem cap_pos : 0 < cap := by
  unfold cap
  exact div_pos (by norm_num) (mul_pos (by norm_num) (pow_pos fixed_geometry.2.1 _))

theorem regular_le_cap (x y z t : ℝ) : regularKernel x y z t ≤ cap := by
  have hb := SecondFunctionalFourSevenths.buchstab_le_four_sevenths
    (show (7/4 : ℝ) ≤ max 2 (parameter (clip x) (clip y) (clip z) (clip t)) from
      le_trans (by norm_num) (le_max_left _ _))
  have hden : alpha^5 ≤ clip x * clip y^2 * clip z * clip t := by
    have h2 : alpha^2 ≤ clip y^2 := pow_le_pow_left₀ fixed_geometry.2.1.le (le_max_left _ _) 2
    have h := mul_le_mul (mul_le_mul (mul_le_mul (le_max_left alpha x) h2
      (sq_nonneg alpha) (clip_pos x).le) (le_max_left alpha z)
      fixed_geometry.2.1.le (mul_nonneg (clip_pos x).le (sq_nonneg _))) (le_max_left alpha t)
      fixed_geometry.2.1.le
      (mul_nonneg (mul_nonneg (clip_pos x).le (sq_nonneg _)) (clip_pos z).le)
    change alpha^5 ≤ clip x * clip y^2 * clip z * clip t
    calc
      alpha^5 = alpha * alpha^2 * alpha * alpha := by ring
      _ ≤ _ := h
  have hd : 0 < clip x * clip y^2 * clip z * clip t :=
    mul_pos (mul_pos (mul_pos (clip_pos x) (sq_pos_of_pos (clip_pos y))) (clip_pos z)) (clip_pos t)
  calc
    _ ≤ (4/7)/(clip x * clip y^2 * clip z * clip t) :=
      div_le_div_of_nonneg_right hb hd.le
    _ ≤ (4/7)/alpha^5 := div_le_div_of_nonneg_left (by norm_num)
      (pow_pos fixed_geometry.2.1 _) hden
    _ = cap := by unfold cap; ring

theorem inner10_upper {x y z : ℝ} (hz : z ≤ beta) : regularInner10 x y z ≤ cap*(beta-z) := by
  have h := integral_le_power (f := fun t => regularKernel x y z t)
    (regularKernel_continuous.comp (f := fun t : ℝ => (x,y,z,t)) (by fun_prop)) hz 0 (by intro t _ht; simpa using regular_le_cap x y z t)
  simpa [regularInner10] using h

theorem middle10_upper {x y : ℝ} (hy : y ≤ beta) :
    regularMiddle10 x y ≤ cap/2*(beta-y)^2 := by
  have h := integral_le_power (f := fun z => regularInner10 x y z)
    (regularInner10_continuous.comp (f := fun z : ℝ => (x,y,z)) (by fun_prop)) hy 1 (by
      intro z hz; simpa using inner10_upper (x := x) (y := y) hz.2)
  change regularMiddle10 x y ≤ _ at h
  convert h using 1
  ring

theorem outer10_upper {x : ℝ} (hx : x ≤ beta) :
    regularOuter10 x ≤ cap/6*(beta-x)^3 := by
  have h := integral_le_power (f := fun y => regularMiddle10 x y)
    (regularMiddle10_continuous.comp (f := fun y : ℝ => (x,y)) (by fun_prop)) hx 2 (by
      intro y hy; exact middle10_upper hy.2)
  change regularOuter10 x ≤ _ at h
  convert h using 1
  ring

theorem inner11_upper {x y z : ℝ} (ha : alpha ≤ z) (hz : z ≤ beta) :
    regularInner11 x y z ≤ longCap := by
  have horder : beta ≤ lam-z := by linarith [fixed_geometry.2.2.2.2.2.2.1]
  have h := integral_le_power (f := fun t => regularKernel x y z t)
    (regularKernel_continuous.comp (f := fun t : ℝ => (x,y,z,t)) (by fun_prop)) horder 0
    (by intro t _ht; simpa using regular_le_cap x y z t)
  change regularInner11 x y z ≤ _ at h
  norm_num only [pow_zero, Nat.cast_zero, zero_add, div_one, pow_one] at h
  unfold longCap
  nlinarith [cap_pos]

theorem middle11_upper {x y : ℝ} (ha : alpha ≤ y) (hy : y ≤ beta) :
    regularMiddle11 x y ≤ longCap*(beta-y) := by
  have h := integral_le_power (f := fun z => regularInner11 x y z)
    (regularInner11_continuous.comp (f := fun z : ℝ => (x,y,z)) (by fun_prop)) hy 0 (by
      intro z hz; simpa using inner11_upper (x := x) (y := y) (ha.trans hz.1) hz.2)
  simpa [regularMiddle11] using h

theorem outer11_upper {x : ℝ} (ha : alpha ≤ x) (hx : x ≤ beta) :
    regularOuter11 x ≤ longCap/2*(beta-x)^2 := by
  have h := integral_le_power (f := fun y => regularMiddle11 x y)
    (regularMiddle11_continuous.comp (f := fun y : ℝ => (x,y)) (by fun_prop)) hx 1 (by
      intro y hy; simpa using middle11_upper (x := x) (ha.trans hy.1) hy.2)
  change regularOuter11 x ≤ _ at h
  convert h using 1
  ring

end Wu2008DoubleSieve.ClassicalFourBounds

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.TruncatedElevenHPackedCount

namespace Wu2008DoubleSieve.TruncatedElevenHPackedCount

open Finset Real SingleUpperCounts SingleUpperClassicalLimit SingleUpperHAssembly

open scoped Classical

noncomputable def otherCoefficient : ℝ :=
  24*wuLowerCoefficient (1/(2*truncatedSixthLowerAlpha)) +
    8*wuLowerCoefficient (1/(2*truncatedSixthLowerBeta)) + fifthPairFlin +
    truncatedSixthLowerF6lin + 47/481250 - 8*J9 -
    16*SeventhEighth.J7 - 8*SeventhEighth.J8 -
    8*FourRoughClosedMass.I10 - 8*FourRoughClosedMass.I11

end Wu2008DoubleSieve.TruncatedElevenHPackedCount

end
