import Mathlib
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart070
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart074
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart078

-- Adapted from subfish-zhou/goldbach-lean, Apache-2.0.

section

-- Source: HighO2TerminalFinite

namespace HighO2Terminal

open Finset Real Filter Wu2008DoubleSieve HighTheta HighBoxRecovery HighOmega2

open scoped Classical Topology

open AnalyticNumberTheory.LargeSieve.Bombieri1965Richert418

noncomputable section

theorem original_prime_lower {δ ε : ℝ}
    (hδ : 0 ≤ δ) (hδhi : δ ≤ 50*highEta) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N → ∀ Δ : ℝ, 0 < Δ →
      ∀ V : Fin 2 → ℝ, (∀ j, (N : ℝ)^(100/1327 : ℝ) ≤ V j) → OriginalRectangles N V →
      ∀ s t : ℝ, 2 ≤ s → s ≤ t → 3 ≤ t → t ≤ 5 → 2 ≤ t-t/s →
      reboxingPrimeSum true N δ s t (convolutionWuWindows N Δ V)
        (fun d p => logCoefficient ε (ratio N d p δ t)) -
      convolutionAPError N (convolutionModulusCutoff N δ)
        (Fin.cons (apPrimeCover N) (convolutionWuWindows N Δ V)) ≤
      wuOmega2Sum N δ s t (convolutionWuWindows N Δ V) := by
  obtain ⟨T,hT4,hT⟩ := InsertedO2.prime_lower hδ hε hε1
  refine ⟨T,hT4,?_⟩
  intro N hN he Δ hΔ V hV hr s t hs _hst ht ht5 hc
  have hN2 : 2 ≤ N := by omega
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hη : 0 < highEta := by norm_num [highEta]
  have hexp : 1/2-100*highEta ≤ 1/2-δ-10*highEta := by linarith
  exact hT N hN he 2 (convolutionWuWindows N Δ V)
    (fun j p hp => (mem_convolutionWuWindows.mp hp).1)
    (fun d hd => (original_support hN2 hδ hδhi hΔ hV hr hd).2.2.1.trans
      (rpow_le_rpow_of_exponent_le hN1 hexp))
    s t hs ht ht5 hc

theorem original_AP_paid {δ : ℝ} (hδ : 0 < δ) (hδhi : δ ≤ 50*highEta) :
    ∃ C : ℝ, 0 < C ∧ ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → ∀ Δ : ℝ,
      1+log (N : ℝ)^(-4 : ℝ) ≤ Δ → Δ < 1+2*log (N : ℝ)^(-4 : ℝ) →
      ∀ V : Fin 2 → ℝ, (∀ j, (N : ℝ)^(100/1327 : ℝ) ≤ V j) → OriginalRectangles N V →
      convolutionAPError N (convolutionModulusCutoff N δ)
        (Fin.cons (apPrimeCover N) (convolutionWuWindows N Δ V)) ≤ C*N/log (N : ℝ)^(18 : ℝ) := by
  have hη : 0 < highEta := by norm_num [highEta]
  obtain ⟨C,hC,T0,hBV⟩ := convolution_bombieri_vinogradov 3 hη hδ (show (0 : ℝ) < 18 by norm_num)
  obtain ⟨T1,hsmall⟩ := eventually_atTop.mp delta_eventually_small
  refine ⟨C,hC,max 4 (max T0 T1),le_max_left _ _,?_⟩
  intro N hN Δ hlo hhi V hV hr
  have hN4 : 4 ≤ N := (le_max_left _ _).trans hN
  obtain ⟨hΔ,hΔhi⟩ := hsmall N ((le_max_right T0 T1).trans ((le_max_right _ _).trans hN)) Δ hlo hhi
  have hg := original_box_geometry (show 2 ≤ N by omega) hδhi hΔ hΔhi hV hr
  apply hBV N ((le_max_left T0 T1).trans ((le_max_right _ _).trans hN)) 3 le_rfl
  intro j p hp
  revert hp
  refine Fin.cases ?_ (fun j => ?_) j
  · intro hp
    have hh := mem_primeWindow.mp hp
    exact ⟨hh.1,hh.2.1,hh.2.2.1⟩
  · intro hp
    exact ⟨(hg.1 j p hp).1,(mem_convolutionWuWindows.mp hp).2.1,(hg.1 j p hp).2⟩

end

end HighO2Terminal

end

section

-- Source: HighO2TerminalQuadrature

namespace HighO2Terminal

open Finset Real Filter Wu2008DoubleSieve HighTheta HighBoxRecovery HighOmega2

open scoped Classical Topology Interval

open AnalyticNumberTheory.LargeSieve.Bombieri1965Richert418

noncomputable section

theorem original_selected_integral {δ ε : ℝ}
    (hδ : 0 ≤ δ) (hδhi : δ ≤ 50*highEta) (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → ∀ Δ : ℝ, 0 < Δ →
      ∀ V : Fin 2 → ℝ, (∀ j, (N : ℝ)^(100/1327 : ℝ) ≤ V j) → OriginalRectangles N V →
      ∀ f : ℝ → ℝ, MonotoneOn f (Set.Icc 1 10) →
      (∀ u ∈ Set.Icc (1 : ℝ) 10, |f u| ≤ 11) →
      ∀ s t : ℝ, 2 ≤ s → s ≤ t → 3 ≤ t → t ≤ 5 →
      |reboxingPrimeSum true N δ s t (convolutionWuWindows N Δ V)
          (fun d p => f (ratio N d p δ t)) -
        (∫ u in (1-1/s)..(1-1/t), f (t*u)/(u*(1-u))) *
          boxTheta N ((N : ℝ)^(1/2-δ)) (convolutionWuWindows N Δ V)| ≤
      ε * boxTheta N ((N : ℝ)^(1/2-δ)) (convolutionWuWindows N Δ V) := by
  obtain ⟨T,hT4,hT⟩ := InsertedO2.selected_integral hδ hε
  refine ⟨T,hT4,?_⟩
  intro N hN Δ hΔ V hV hr f hf hfb s t hs hst ht ht5
  have hN2 : 2 ≤ N := by omega
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hη : 0 < highEta := by norm_num [highEta]
  have hexp : 1/2-100*highEta ≤ 1/2-δ-10*highEta := by linarith
  exact hT N hN 2 (convolutionWuWindows N Δ V)
    (fun j p hp => (mem_convolutionWuWindows.mp hp).1)
    (fun d hd => (original_support hN2 hδ hδhi hΔ hV hr hd).2.2.1.trans
      (rpow_le_rpow_of_exponent_le hN1 hexp))
    f hf hfb s t hs hst ht ht5

end

end HighO2Terminal

end

section

-- Source: HighO2TerminalPayment

namespace HighO2Terminal

open Finset Real Filter Wu2008DoubleSieve HighTheta HighBoxRecovery HighOmega2

open scoped Classical Topology

open MathlibNt.SieveTheory.SingularSeries

noncomputable section

theorem original_AP_relative {δ ε : ℝ}
    (hδ : 0 < δ) (hδhi : δ ≤ 50*highEta) (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → ∀ Δ : ℝ,
      1+log (N : ℝ)^(-4 : ℝ) ≤ Δ → Δ < 1+2*log (N : ℝ)^(-4 : ℝ) →
      ∀ V : Fin 2 → ℝ, (∀ j, (N : ℝ)^(100/1327 : ℝ) ≤ V j) → OriginalRectangles N V →
      0 ≤ boxTheta N ((N : ℝ)^(1/2-δ)) (convolutionWuWindows N Δ V) ∧
      convolutionAPError N (convolutionModulusCutoff N δ)
        (Fin.cons (apPrimeCover N) (convolutionWuWindows N Δ V)) ≤
      ε*boxTheta N ((N : ℝ)^(1/2-δ)) (convolutionWuWindows N Δ V) := by
  have hη : 0 < highEta := by norm_num [highEta]
  obtain ⟨C,_,T0,hT04,hAP⟩ := original_AP_paid hδ hδhi
  obtain ⟨T1,_,hpay⟩ := InsertedGain.supported_remainder_relative C hδ.le hη hε
  obtain ⟨T2,hsmall⟩ := eventually_atTop.mp delta_eventually_small
  refine ⟨max T0 (max T1 T2),hT04.trans (le_max_left _ _),?_⟩
  intro N hN Δ hlo hhi V hV hr
  have hN0 : T0 ≤ N := by omega
  have hN1 : T1 ≤ N := by omega
  have hN2 : T2 ≤ N := by omega
  obtain ⟨hΔ,hΔhi⟩ := hsmall N hN2 Δ hlo hhi
  have hg := original_box_geometry (show 2 ≤ N by omega) hδhi hΔ hΔhi hV hr
  have hend := original_endpoints (show 2 ≤ N by omega) hV hr
  obtain ⟨hθ,hrem⟩ := hpay N hN1 Δ hlo hhi 2 (by norm_num) V hend.1 hend.2
    (fun j p hp => (hg.1 j p hp).1) hg.2
  exact ⟨hθ.le,(hAP N hN0 Δ hlo hhi V hV hr).trans hrem⟩

end

end HighO2Terminal

end

section

-- Source: HighO2TerminalFinal

namespace HighO2Terminal

open Finset Real Filter Wu2008DoubleSieve HighTheta HighBoxRecovery HighOmega2

open scoped Classical Topology Interval

noncomputable section

theorem original_log_integral_lower {δ ε : ℝ}
    (hδ : 0 < δ) (hδhi : δ ≤ 50*highEta) (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N → ∀ Δ : ℝ,
      1+log (N : ℝ)^(-4 : ℝ) ≤ Δ → Δ < 1+2*log (N : ℝ)^(-4 : ℝ) →
      ∀ V : Fin 2 → ℝ, (∀ j, (N : ℝ)^(100/1327 : ℝ) ≤ V j) → OriginalRectangles N V →
      ∀ s t : ℝ, 2 ≤ s → s ≤ t → 3 ≤ t → t ≤ 5 → 2 ≤ t-t/s →
      ((∫ u in (1-1/s)..(1-1/t), log (t*u-1)/(u*(1-u)))-ε)*
        boxTheta N ((N : ℝ)^(1/2-δ)) (convolutionWuWindows N Δ V) ≤
      wuOmega2Sum N δ s t (convolutionWuWindows N Δ V) := by
  let e : ℝ := min 1 (ε/42)
  have he : 0 < e := lt_min (by norm_num) (by positivity)
  have he1 : e ≤ 1 := min_le_left _ _
  have heb : 42*e ≤ ε := by
    have := min_le_right (1 : ℝ) (ε/42)
    dsimp [e]
    linarith
  obtain ⟨T0,hT04,hcount⟩ := original_prime_lower hδ.le hδhi he he1
  obtain ⟨T1,_,hquad⟩ := original_selected_integral hδ.le hδhi he
  obtain ⟨T2,_,hAP⟩ := original_AP_relative hδ hδhi he
  refine ⟨max T0 (max T1 T2),hT04.trans (le_max_left _ _),?_⟩
  intro N hN hEven Δ hlo hhi V hV hr s t hs hst ht ht5 hc
  have hN0 : T0 ≤ N := by omega
  have hN1 : T1 ≤ N := by omega
  have hN2 : T2 ≤ N := by omega
  have hΔ : 0 < Δ := by
    have hlog : 0 ≤ log (N : ℝ) := log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
    have := rpow_nonneg hlog (-4 : ℝ)
    linarith
  have hfinite := hcount N hN0 hEven Δ hΔ V hV hr s t hs hst ht ht5 hc
  have hquadrature := hquad N hN1 Δ hΔ V hV hr (logCoefficient e)
    ((logCoefficient_monotone e).monotoneOn _) (logCoefficient_bounded he.le he1)
    s t hs hst ht ht5
  have hap := hAP N hN2 Δ hlo hhi V hV hr
  have hlocal := mul_le_mul_of_nonneg_right
    (log_integral_slack he.le hs hst ht ht5 hc) hap.1
  have hbudget := mul_le_mul_of_nonneg_right heb hap.1
  have hq := (abs_le.mp hquadrature).1
  nlinarith only [hfinite,hap.2,hlocal,hbudget,hq]

end

end HighO2Terminal

end

section

-- Source: HighOriginalMother

namespace HighOriginal

open Finset Real Filter Wu2008DoubleSieve HighTheta HighBoxRecovery

open scoped Classical Topology Interval

noncomputable section

theorem log_integral_mother {δ ρ τ ε : ℝ}
    (hδ : 0 < δ) (hδhi : δ ≤ 50*highEta)
    (hρ : 0 < ρ) (hτ : 0 < τ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N → ∀ Δ : ℝ,
      1+log (N : ℝ)^(-4 : ℝ) ≤ Δ → Δ < 1+2*log (N : ℝ)^(-4 : ℝ) →
      ∀ V : Fin 2 → ℝ, (∀ j, (N : ℝ)^(100/1327 : ℝ) ≤ V j) → OriginalRectangles N V →
      ∀ s t : ℝ, 2 ≤ s → s ≤ t → 3 ≤ t → t ≤ 5 → 2 ≤ t-t/s →
      wuBoxPhi N δ (convolutionWuWindows N Δ V) s ≤
        (wuUpperCoefficient t-
          (∫ u in (1-1/s)..(1-1/t), log (t*u-1)/(u*(1-u)))/2+
          (1+τ)*HighO3.densityFactor δ ρ/8*omega3XIntegralEnvelope s t+ε)*
          boxTheta N ((N : ℝ)^(1/2-δ)) (convolutionWuWindows N Δ V)+
        C*N/log (N : ℝ)^(18 : ℝ) := by
  obtain ⟨C,hC,T0,hT04,hupper⟩ := HighFull.original_inserted_mother
    hδ hδhi hρ hτ (half_pos hε)
  obtain ⟨T1,_,hlower⟩ := HighO2Terminal.original_log_integral_lower hδ hδhi hε
  refine ⟨C,hC,max T0 T1,hT04.trans (le_max_left _ _),?_⟩
  intro N hN he Δ hlo hhi V hV hr s t hs hst ht ht5 hc
  have hu := (hupper N ((le_max_left _ _).trans hN) he Δ hlo hhi V hV hr
    s t hs hst (by linarith)).1
  have hl := hlower N ((le_max_right _ _).trans hN) he Δ hlo hhi V hV hr
    s t hs hst ht ht5 hc
  nlinarith only [hu,hl]

end

end HighOriginal

end

section

-- Source: ActualLogGainFinal

namespace ActualLogGain

open Real Wu2008DoubleSieve HighBoxRecovery

noncomputable section

theorem original_upper_fixed_parameters {δ ρ τ : ℝ}
    (hδ : 0 < δ) (hδhi : δ ≤ 50*highEta)
    (hρ : 0 < ρ) (hρhi : ρ ≤ 1/100)
    (hρexp : ρ*exp (-eulerMascheroniConstant) ≤ 1/100)
    (hτ : 0 < τ) (hτhi : τ ≤ 1/100) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N → ∀ Δ : ℝ,
      1+log (N : ℝ)^(-4 : ℝ) ≤ Δ → Δ < 1+2*log (N : ℝ)^(-4 : ℝ) →
      ∀ V : Fin 2 → ℝ, (∀ j, (N : ℝ)^(100/1327 : ℝ) ≤ V j) → OriginalRectangles N V →
      0 < boxTheta N ((N : ℝ)^(1/2-δ)) (convolutionWuWindows N Δ V) ∧
      wuBoxPhi N δ (convolutionWuWindows N Δ V) (29/10) ≤
        (wuUpperCoefficient (29/10)-1/10000)*
          boxTheta N ((N : ℝ)^(1/2-δ)) (convolutionWuWindows N Δ V) ∧
      wuBoxPhi N δ (convolutionWuWindows N Δ V) (29/10) <
        wuUpperCoefficient (29/10)*
          boxTheta N ((N : ℝ)^(1/2-δ)) (convolutionWuWindows N Δ V) := by
  have hd : δ ≤ 1/10 := by norm_num [highEta] at hδhi; linarith
  obtain ⟨C,_,T0,hT04,hmother⟩ := HighOriginal.log_integral_mother hδ hδhi hρ hτ
    (by norm_num : (0:ℝ)<1/40000)
  obtain ⟨T1,_,hpay⟩ := original_remainder_relative C hδ hδhi
    (by norm_num : (0:ℝ)<1/40000)
  refine ⟨max T0 T1,hT04.trans (le_max_left _ _),?_⟩
  intro N hN he Δ hlo hhi V hV hr
  have hm := hmother N ((le_max_left _ _).trans hN) he Δ hlo hhi V hV hr
    (29/10) (31/10) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  obtain ⟨hθ,hrem⟩ := hpay N ((le_max_right _ _).trans hN) Δ hlo hhi V hV hr
  have hc := mul_le_mul_of_nonneg_right
    (coefficient_gain hd hρ.le hρhi hρexp hτ.le hτhi) hθ.le
  have hupper : wuBoxPhi N δ (convolutionWuWindows N Δ V) (29/10) ≤
      (wuUpperCoefficient (29/10)-1/10000)*
        boxTheta N ((N : ℝ)^(1/2-δ)) (convolutionWuWindows N Δ V) := by
    nlinarith only [hm,hrem,hc]
  refine ⟨hθ,hupper,?_⟩
  nlinarith only [hupper,hθ]

theorem original_upper {δ : ℝ} (hδ : 0 < δ) (hδhi : δ ≤ 50*highEta) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N → ∀ Δ : ℝ,
      1+log (N : ℝ)^(-4 : ℝ) ≤ Δ → Δ < 1+2*log (N : ℝ)^(-4 : ℝ) →
      ∀ V : Fin 2 → ℝ, (∀ j, (N : ℝ)^(100/1327 : ℝ) ≤ V j) → OriginalRectangles N V →
      0 < boxTheta N ((N : ℝ)^(1/2-δ)) (convolutionWuWindows N Δ V) ∧
      wuBoxPhi N δ (convolutionWuWindows N Δ V) (29/10) ≤
        (wuUpperCoefficient (29/10)-1/10000)*
          boxTheta N ((N : ℝ)^(1/2-δ)) (convolutionWuWindows N Δ V) ∧
      wuBoxPhi N δ (convolutionWuWindows N Δ V) (29/10) <
        wuUpperCoefficient (29/10)*
          boxTheta N ((N : ℝ)^(1/2-δ)) (convolutionWuWindows N Δ V) :=
  original_upper_fixed_parameters hδ hδhi rho_bounds.1 rho_bounds.2.1 rho_bounds.2.2
    (by norm_num : (0:ℝ)<1/100) le_rfl

end

end ActualLogGain

end
