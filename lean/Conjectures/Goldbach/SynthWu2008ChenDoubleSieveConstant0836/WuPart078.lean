import Mathlib
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart072
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart074
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart075

-- Adapted from subfish-zhou/goldbach-lean, Apache-2.0.

section

-- Source: ActualLogGainScalar

namespace ActualLogGain

open Real Wu2008DoubleSieve

noncomputable section

theorem fixed_seed {δ : ℝ} (hδ : δ ≤ 1/10) :
    (1/5000 : ℝ) ≤ wuUpperCoefficient (29/10)-wuUpperCoefficient (31/10)+
      (∫ u in (1-1/(29/10 : ℝ))..(1-1/(31/10 : ℝ)),
        log ((31/10)*u-1)/(u*(1-u)))/2-
      omega3XIntegralEnvelope (29/10) (31/10)/(1-2*δ) := by
  rw [firstFunctionalGain_coefficient_eq_log (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)]
  convert positiveGain_explicit_seed hδ using 1
  norm_num
  ring

theorem envelope_div_bound {δ : ℝ} (hδ : δ ≤ 1/10) :
    0 ≤ omega3XIntegralEnvelope (29/10) (31/10)/(1-2*δ) ∧
    omega3XIntegralEnvelope (29/10) (31/10)/(1-2*δ) ≤ 31/146334 := by
  have hE := (omega3XIntegralEnvelope_bounds
    (by norm_num : (2:ℝ)≤29/10) (by norm_num : (29/10:ℝ)≤31/10)
    (by norm_num : (31/10:ℝ)≤10)).1
  have hI := positiveGain_envelope_le_simplex
    (by norm_num : (2:ℝ)≤29/10) (by norm_num : (29/10:ℝ)≤31/10)
    (by norm_num : (31/10:ℝ)≤10)
  norm_num at hI
  refine ⟨div_nonneg hE (by linarith), ?_⟩
  apply (div_le_iff₀ (show 0 < 1-2*δ by linarith)).mpr
  linarith

theorem density_debit {δ ρ τ : ℝ} (hδ : δ ≤ 1/10)
    (hρ : 0 ≤ ρ) (hρhi : ρ ≤ 1/100)
    (hρexp : ρ*exp (-eulerMascheroniConstant) ≤ 1/100)
    (_hτ : 0 ≤ τ) (hτhi : τ ≤ 1/100) :
    (1+τ)*HighO3.densityFactor δ ρ/8*omega3XIntegralEnvelope (29/10) (31/10) ≤
      omega3XIntegralEnvelope (29/10) (31/10)/(1-2*δ)+1/20000 := by
  have hfactor : (1+τ)*(1+ρ)*(1+ρ*exp (-eulerMascheroniConstant)) ≤ (6/5:ℝ) := by
    have hh : (1+τ)*(1+ρ)*(1+ρ*exp (-eulerMascheroniConstant)) ≤
        (101/100:ℝ)*(101/100)*(101/100) := by
      gcongr <;> linarith
    linarith only [hh]
  obtain ⟨hE,hI⟩ := envelope_div_bound hδ
  have hp := mul_le_mul_of_nonneg_right hfactor hE
  have he : (1+τ)*HighO3.densityFactor δ ρ/8*omega3XIntegralEnvelope (29/10) (31/10) =
      ((1+τ)*(1+ρ)*(1+ρ*exp (-eulerMascheroniConstant)))*
        (omega3XIntegralEnvelope (29/10) (31/10)/(1-2*δ)) := by
    unfold HighO3.densityFactor
    ring
  rw [he]
  linarith only [hp,hI]

theorem coefficient_gain {δ ρ τ : ℝ} (hδ : δ ≤ 1/10)
    (hρ : 0 ≤ ρ) (hρhi : ρ ≤ 1/100)
    (hρexp : ρ*exp (-eulerMascheroniConstant) ≤ 1/100)
    (hτ : 0 ≤ τ) (hτhi : τ ≤ 1/100) :
    wuUpperCoefficient (31/10)-
      (∫ u in (1-1/(29/10 : ℝ))..(1-1/(31/10 : ℝ)),
        log ((31/10)*u-1)/(u*(1-u)))/2+
      (1+τ)*HighO3.densityFactor δ ρ/8*omega3XIntegralEnvelope (29/10) (31/10) ≤
        wuUpperCoefficient (29/10)-3/20000 := by
  have hs := fixed_seed hδ
  have hd := density_debit hδ hρ hρhi hρexp hτ hτhi
  linarith only [hs,hd]

def rho : ℝ := 1/(100*(1+exp (-eulerMascheroniConstant)))

theorem rho_bounds : 0 < rho ∧ rho ≤ 1/100 ∧
    rho*exp (-eulerMascheroniConstant) ≤ 1/100 := by
  have he := exp_pos (-eulerMascheroniConstant)
  have hd : 0 < 100*(1+exp (-eulerMascheroniConstant)) := by positivity
  refine ⟨by unfold rho; positivity, ?_, ?_⟩
  · unfold rho
    apply (div_le_iff₀ hd).mpr
    linarith
  · unfold rho
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ hd).mpr
    linarith

end

end ActualLogGain

end

section

-- Source: InsertedGainMass

namespace InsertedGain

open Finset Real Filter Wu2008DoubleSieve HighTheta HighBoxRecovery

open scoped Classical Topology

open MathlibNt.SieveTheory.SingularSeries

noncomputable section

theorem supported_remainder_relative {δ η ε : ℝ} (C : ℝ)
    (hδ : 0 ≤ δ) (hη : 0 < η) (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → ∀ Δ : ℝ,
      1+log (N : ℝ)^(-4 : ℝ) ≤ Δ → Δ < 1+2*log (N : ℝ)^(-4 : ℝ) →
      ∀ i : ℕ, i ≤ 3 → ∀ V : Fin i → ℝ,
      (∀ j, (N : ℝ)^η ≤ V j) → (∀ j, V j ≤ N) →
      (∀ j p, p ∈ convolutionWuWindows N Δ V j → p.Prime) →
      (∀ d ∈ boxConvolutionSupport (convolutionWuWindows N Δ V),
        (d : ℝ) ≤ (N : ℝ)^(1/2-δ-10*η)) →
      0 < boxTheta N ((N : ℝ)^(1/2-δ)) (convolutionWuWindows N Δ V) ∧
      C*N/log (N : ℝ)^(18 : ℝ) ≤
        ε*boxTheta N ((N : ℝ)^(1/2-δ)) (convolutionWuWindows N Δ V) := by
  obtain ⟨T0,hmass⟩ := wu_boxConvolution_mass_bounds 3 hη
  let c : ℝ := 2*liuUniversalProduct*(1/12 : ℝ)^3
  have hc : 0 < c := by dsimp [c]; have := liuUniversalProduct_pos; positivity
  obtain ⟨T1,hlogBudget⟩ := eventually_atTop.mp
    ((tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (max 1 (C/(ε*c)))))
  refine ⟨max 4 (max T0 T1),le_max_left _ _,?_⟩
  intro N hN Δ hlo hhi i hi V hV hVN hW hsize
  have hN4 : 4 ≤ N := by omega
  have hN0 : T0 ≤ N := by omega
  have hN1 : T1 ≤ N := by omega
  have hlog : 0 < log (N : ℝ) := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1)
    ((le_max_left _ _).trans (hlogBudget N hN1))
  have hm := (hmass N hN0 i hi Δ hlo hhi V hV hVN).1
  have hw := mul_le_mul_of_nonneg_left hm
    (show 0 ≤ 2*liuUniversalProduct*N/log N^2 by have := liuUniversalProduct_pos; positivity)
  have ht := theta_from_actual_support _ hN4 hδ hη hW hsize
  have htheta : c*N/log N^17 ≤ boxTheta N ((N : ℝ)^(1/2-δ)) (convolutionWuWindows N Δ V) := by
    calc
      _ = 2*liuUniversalProduct*N/log N^2*((1/12 : ℝ)^3/log N^(5*3)) := by dsimp [c]; ring
      _ ≤ _ := hw.trans ht
  have hb : C/log N ≤ ε*c := by
    apply (div_le_iff₀ hlog).mpr
    have hh := (div_le_iff₀ (show 0 < ε*c by positivity)).mp
      ((le_max_right _ _).trans (hlogBudget N hN1))
    dsimp only [Function.comp_apply] at hh
    nlinarith
  have hNr : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  refine ⟨(by positivity : 0 < c*N/log N^17).trans_le htheta,?_⟩
  calc
    _ = (C/log N)*((N : ℝ)/log N^17) := by norm_num; ring
    _ ≤ (ε*c)*((N : ℝ)/log N^17) := mul_le_mul_of_nonneg_right hb (by positivity)
    _ = ε*(c*N/log N^17) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left htheta hε.le

end

end InsertedGain

end

section

-- Source: InsertedGainActual

namespace InsertedGain

open Finset Real Filter Wu2008DoubleSieve HighTheta HighBoxRecovery

open scoped Classical Topology

noncomputable section

theorem inserted_upper {δ : ℝ} (hδ : 0 < δ) (hδhi : δ ≤ 50*highEta) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N → ∀ Δ : ℝ,
      1+log (N : ℝ)^(-4 : ℝ) ≤ Δ → Δ < 1+2*log (N : ℝ)^(-4 : ℝ) →
      ∀ V : Fin 2 → ℝ, (∀ j, (N : ℝ)^(100/1327 : ℝ) ≤ V j) → OriginalRectangles N V →
      ∀ U : ℝ, ActualInsertion N δ Δ U V →
      0 < boxTheta N ((N : ℝ)^(1/2-δ)) (convolutionWuWindows N Δ (Fin.cons U V)) ∧
      wuBoxPhi N δ (convolutionWuWindows N Δ (Fin.cons U V)) (29/10) ≤
        (wuUpperCoefficient (29/10)-1/10000)*
          boxTheta N ((N : ℝ)^(1/2-δ)) (convolutionWuWindows N Δ (Fin.cons U V)) ∧
      wuBoxPhi N δ (convolutionWuWindows N Δ (Fin.cons U V)) (29/10) <
        wuUpperCoefficient (29/10)*
          boxTheta N ((N : ℝ)^(1/2-δ)) (convolutionWuWindows N Δ (Fin.cons U V)) := by
  have hη : 0 < highEta := by norm_num [highEta]
  have hd : δ ≤ 1/10 := by norm_num [highEta] at hδhi; linarith
  obtain ⟨C,_,T0,hT04,hmother⟩ := InsertedO2.inserted_log_integral_mother
    hδ hδhi ActualLogGain.rho_bounds.1 (by norm_num : (0 : ℝ) < 1/100)
    (by norm_num : (0 : ℝ) < 1/40000)
  obtain ⟨T1,_,hpay⟩ := supported_remainder_relative C hδ.le hη
    (by norm_num : (0 : ℝ) < 1/40000)
  obtain ⟨T2,hsmall⟩ := eventually_atTop.mp delta_eventually_small
  refine ⟨max T0 (max T1 T2),hT04.trans (le_max_left _ _),?_⟩
  intro N hN he Δ hlo hhi V hV hr U hU
  have hN0 : T0 ≤ N := by omega
  have hN1 : T1 ≤ N := by omega
  have hN2 : T2 ≤ N := by omega
  have hN4 := hT04.trans hN0
  obtain ⟨hΔ,hΔhi⟩ := hsmall N hN2 Δ hlo hhi
  have hg := inserted_box_geometry (show 2 ≤ N by omega) hδhi hΔ hΔhi hV hr hU
  have hend := inserted_endpoints (show 2 ≤ N by omega) hδ.le hδhi hΔ hΔhi hV hr hU
  obtain ⟨hθ,hrem⟩ := hpay N hN1 Δ hlo hhi 3 le_rfl (Fin.cons U V) hend.1 hend.2
    (fun j p hp => (hg.1 j p hp).1) hg.2
  have hm := hmother N hN0 he Δ hlo hhi V hV hr U hU (29/10) (31/10)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc := mul_le_mul_of_nonneg_right
    (ActualLogGain.coefficient_gain hd ActualLogGain.rho_bounds.1.le
      ActualLogGain.rho_bounds.2.1 ActualLogGain.rho_bounds.2.2
      (by norm_num : (0 : ℝ) ≤ 1/100) le_rfl) hθ.le
  have hu : wuBoxPhi N δ (convolutionWuWindows N Δ (Fin.cons U V)) (29/10) ≤
      (wuUpperCoefficient (29/10)-1/10000)*
        boxTheta N ((N : ℝ)^(1/2-δ)) (convolutionWuWindows N Δ (Fin.cons U V)) := by
    nlinarith only [hm,hrem,hc]
  refine ⟨hθ,hu,?_⟩
  nlinarith only [hu,hθ]

end

end InsertedGain

end

section

-- Source: InsertedGainRange

namespace InsertedGain

open Finset Real Filter Wu2008DoubleSieve HighTheta HighBoxRecovery

open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne

open scoped Classical Topology

noncomputable section

theorem inserted_initial_range {δ : ℝ} (hδ : 0 < δ) (hδhi : δ ≤ 50*highEta) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N → ∀ Δ : ℝ,
      1+log (N : ℝ)^(-4 : ℝ) ≤ Δ → Δ < 1+2*log (N : ℝ)^(-4 : ℝ) →
      ∀ V : Fin 2 → ℝ, (∀ j, (N : ℝ)^(100/1327 : ℝ) ≤ V j) → OriginalRectangles N V →
      ∀ U : ℝ, ActualInsertion N δ Δ U V → ∀ s : ℝ, 0 < s → s ≤ 29/10 →
      0 < boxTheta N ((N : ℝ)^(1/2-δ)) (convolutionWuWindows N Δ (Fin.cons U V)) ∧
      wuBoxPhi N δ (convolutionWuWindows N Δ (Fin.cons U V)) s ≤
        (1-1/10000)*boxTheta N ((N : ℝ)^(1/2-δ)) (convolutionWuWindows N Δ (Fin.cons U V)) := by
  have ha : wuUpperCoefficient (29/10) = 1 := by
    unfold wuUpperCoefficient
    rw [jr1965F_eq_of_le_three (by norm_num)]
    field_simp
  obtain ⟨T0,hT04,hupper⟩ := inserted_upper hδ hδhi
  obtain ⟨T1,hsmall⟩ := eventually_atTop.mp delta_eventually_small
  refine ⟨max T0 T1,hT04.trans (le_max_left _ _),?_⟩
  intro N hN he Δ hlo hhi V hV hr U hU s hs hst
  have hN0 : T0 ≤ N := by omega
  have hN1 : T1 ≤ N := by omega
  have hN4 := hT04.trans hN0
  obtain ⟨hθ,hu,_⟩ := hupper N hN0 he Δ hlo hhi V hV hr U hU
  obtain ⟨hΔ,hΔhi⟩ := hsmall N hN1 Δ hlo hhi
  have hg := inserted_box_geometry (show 2 ≤ N by omega) hδhi hΔ hΔhi hV hr hU
  have hq := (HighCross.support_admission _ (show 2 ≤ N by omega)
    (show 0 < highEta by norm_num [highEta]) (fun j p hp => (hg.1 j p hp).1) hg.2).2
  rw [ha] at hu
  exact ⟨hθ,(wuBoxPhi_mono_parameter _ (fun d hd => (hq d hd).le) hs hst).trans hu⟩

end

end InsertedGain

end

section

-- Source: InsertedGainCover

namespace InsertedGain

open Finset Real Wu2008DoubleSieve HighBoxRecovery

open scoped Classical

noncomputable section

def occupiedCells (N : ℕ) (δ Δ : ℝ) (V : Fin 2 → ℝ) (s : ℝ) (r : ℕ) : Finset ℕ :=
  (range (r+2)).filter fun j =>
    ∃ d ∈ boxConvolutionSupport (convolutionWuWindows N Δ V),
    ∃ p ∈ primeWindow N (wuLocalCutoff N δ d 3) (wuLocalCutoff N δ d s),
      p ∈ HighOmega2.cell N ((N : ℝ)^(1/2-δ)/(∏ l, V l)) Δ 3 j

def coverTheta (N : ℕ) (δ Δ : ℝ) (V : Fin 2 → ℝ) (s : ℝ) (r : ℕ) : ℝ :=
  ∑ j ∈ occupiedCells N δ Δ V s r,
    boxTheta N ((N : ℝ)^(1/2-δ))
      (convolutionWuWindows N Δ
        (Fin.cons (reboxingAlpha ((N : ℝ)^(1/2-δ)/(∏ l, V l)) Δ 3 (j+1)) V))

end

end InsertedGain

end

section

-- Source: CoverMassSelected

namespace CoverMass

open Finset Real Filter Wu2008DoubleSieve HighTheta HighBoxRecovery

open scoped Classical Topology Interval

noncomputable section

theorem kernel_exact {s t : ℝ} (hs : 2 ≤ s) (hst : s ≤ t) :
    (∫ u in (1-1/s)..(1-1/t), (1 : ℝ)/(u*(1-u))) = log ((t-1)/(s-1)) := by
  rw [← omega2_integral_substitution (fun _ => (1 : ℝ)) hs hst]
  exact integral_one_div_of_pos (by linarith) (by linarith)

end

end CoverMass

end

section

-- Source: CoverMassGeometry

namespace CoverMass

open Finset Real Wu2008DoubleSieve HighBoxRecovery

open scoped Classical

noncomputable section

theorem complete_endpoint_bounds {q D Δ s : ℝ} {r : ℕ}
    (hq : 1 < q) (hΔ : 1 < Δ) (hDlo : q ≤ D) (hDhi : D ≤ q*Δ^2)
    (hs : 2 ≤ s) (hs3 : s ≤ 3)
    (hrlo : reboxingAlpha q Δ 3 r ≤ q^(1/s))
    (hrhi : q^(1/s) < reboxingAlpha q Δ 3 (r+1)) :
    q^(1/3 : ℝ) ≤ D^(1/3 : ℝ) ∧ D^(1/3 : ℝ) ≤ D^(1/s) ∧
    D^(1/s) ≤ reboxingAlpha q Δ 3 (r+2) ∧
    reboxingAlpha q Δ 3 (r+2) ≤ q^(1/s)*Δ^2 := by
  have hq0 : 0 < q := by linarith
  have hD : 1 < D := hq.trans_le hDlo
  have hΔ0 : 0 < Δ := by linarith
  have hsp : 0 < s := by linarith
  refine ⟨rpow_le_rpow hq0.le hDlo (by norm_num),
    rpow_le_rpow_of_exponent_le hD.le (one_div_le_one_div_of_le hsp hs3),?_,?_⟩
  · have hpow : (q*Δ^2)^(1/s) ≤ q^(1/s)*Δ := by
      rw [mul_rpow hq0.le (sq_nonneg Δ),← rpow_natCast_mul hΔ0.le]
      apply mul_le_mul_of_nonneg_left _ (rpow_nonneg hq0.le _)
      calc
        _ ≤ Δ^(1 : ℝ) := rpow_le_rpow_of_exponent_le hΔ.le (by
          rw [Nat.cast_ofNat,mul_one_div]; exact (div_le_one hsp).mpr hs)
        _ = Δ := rpow_one _
    calc
      _ ≤ (q*Δ^2)^(1/s) := rpow_le_rpow (by linarith) hDhi (by positivity)
      _ ≤ q^(1/s)*Δ := hpow
      _ ≤ reboxingAlpha q Δ 3 (r+1)*Δ := mul_le_mul_of_nonneg_right hrhi.le hΔ0.le
      _ = _ := by rw [← reboxingAlpha_step hΔ0]; congr 1; ring
  · calc
      _ = reboxingAlpha q Δ 3 r*Δ^2 := by
        rw [show (r : ℝ)+2=((r : ℝ)+1)+1 by ring,reboxingAlpha_step hΔ0,reboxingAlpha_step hΔ0]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hrlo (sq_nonneg Δ)

theorem endpoint_log_widths {q D Δ s b : ℝ}
    (hq : 1 < q) (hΔ : 1 < Δ) (hDlo : q ≤ D) (hDhi : D ≤ q*Δ^2)
    (hs : 2 ≤ s) (hb : 0 < b) (hbu : b ≤ q^(1/s)*Δ^2) :
    log (D^(1/3 : ℝ)/q^(1/3 : ℝ)) ≤ 2*log Δ ∧
    log (b/D^(1/s)) ≤ 2*log Δ := by
  have hq0 : 0 < q := by linarith
  have hD0 : 0 < D := hq0.trans_le hDlo
  have hΔ0 : 0 < Δ := by linarith
  have hLD : log D ≤ log q+2*log Δ := by
    have h := log_le_log hD0 hDhi
    simpa [log_mul hq0.ne' (pow_pos hΔ0 2).ne',log_pow] using h
  have hLq : log q ≤ log D := log_le_log hq0 hDlo
  have hLΔ : 0 ≤ log Δ := (log_pos hΔ).le
  constructor
  · rw [log_div (rpow_pos_of_pos hD0 _).ne' (rpow_pos_of_pos hq0 _).ne',
      log_rpow hD0,log_rpow hq0]
    linarith
  · have hlog := log_le_log hb hbu
    rw [log_mul (rpow_pos_of_pos hq0 _).ne' (pow_pos hΔ0 2).ne',log_rpow hq0,log_pow] at hlog
    rw [log_div hb.ne' (rpow_pos_of_pos hD0 _).ne',log_rpow hD0]
    have := mul_le_mul_of_nonneg_left hLq (show 0 ≤ 1/s by positivity)
    linarith

theorem enlarged_kernel_bound {q D Δ s p : ℝ}
    (hq : 1 < q) (hΔ : 1 < Δ) (hDlo : q ≤ D) (hs : 2 ≤ s)
    (hmesh : 8*log Δ ≤ log q) (hp4 : 4 ≤ p)
    (hp : p ≤ q^(1/s)*Δ^2) :
    1/4 ≤ 1-log p/log D ∧
    0 ≤ 1/((p-2)*(1-log p/log D)) ∧
    1/((p-2)*(1-log p/log D)) ≤ 8/p := by
  have hq0 : 0 < q := by linarith
  have hD : 1 < D := hq.trans_le hDlo
  have hLD : 0 < log D := log_pos hD
  have hLq : 0 < log q := log_pos hq
  have hlog := log_le_log (by linarith : 0 < p) hp
  rw [log_mul (rpow_pos_of_pos hq0 _).ne' (pow_pos (by linarith : 0 < Δ) 2).ne',
    log_rpow hq0,log_pow] at hlog
  have hsi := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hs
  have hterm := mul_le_mul_of_nonneg_right hsi hLq.le
  have hqD := log_le_log hq0 hDlo
  have hfrac : log p/log D ≤ 3/4 := (div_le_iff₀ hLD).mpr (by linarith)
  have hgap : 1/4 ≤ 1-log p/log D := by linarith
  have hp2 : 0 < p-2 := by linarith
  have hg0 : 0 < 1-log p/log D := by linarith
  refine ⟨hgap,by positivity,?_⟩
  apply (div_le_div_iff₀ (by positivity : 0 < (p-2)*(1-log p/log D)) (by linarith : 0 < p)).mpr
  nlinarith [mul_nonneg (by linarith : 0 ≤ p-2) (by linarith : 0 ≤ 1-log p/log D-1/4)]

end

end CoverMass

end

section

-- Source: CoverMassFibre

namespace CoverMass

open Finset Real Wu2008DoubleSieve HighBoxRecovery

open scoped Classical

noncomputable section

private theorem wu1972_sum_window_split (N : ℕ) {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (f : ℕ → ℝ) :
    (∑ p ∈ primeWindow N a c, f p) =
    (∑ p ∈ primeWindow N a b, f p)+(∑ p ∈ primeWindow N b c, f p) := by
  have he : primeWindow N a c = primeWindow N a b ∪ primeWindow N b c := by
    ext p
    simp only [mem_union,mem_primeWindow]
    constructor
    · rintro ⟨hp,hN,ha,hc⟩
      by_cases h : (p : ℝ) < b
      · exact Or.inl ⟨hp,hN,ha,h⟩
      · exact Or.inr ⟨hp,hN,le_of_not_gt h,hc⟩
    · rintro (⟨hp,hN,ha,hb⟩ | ⟨hp,hN,hb,hc⟩)
      · exact ⟨hp,hN,ha,hb.trans_le hbc⟩
      · exact ⟨hp,hN,hab.trans hb,hc⟩
  rw [he,sum_union]
  exact disjoint_left.mpr (fun p hp hq =>
    (not_lt_of_ge (mem_primeWindow.mp hq).2.2.1) (mem_primeWindow.mp hp).2.2.2)

theorem kernel_window_split {N : ℕ} {a c e b D : ℝ}
    (hac : a ≤ c) (hce : c ≤ e) (heb : e ≤ b)
    (hK : ∀ p ∈ primeWindow 1 a b,
      0 ≤ 1/(((p : ℝ)-2)*(1-log (p : ℝ)/log D)) ∧
      1/(((p : ℝ)-2)*(1-log (p : ℝ)/log D)) ≤ 8/(p : ℝ)) :
    (∑ p ∈ primeWindow N a b, 1/(((p : ℝ)-2)*(1-log (p : ℝ)/log D))) ≤
      (∑ p ∈ primeWindow 1 c e, 1/(((p : ℝ)-2)*(1-log (p : ℝ)/log D))) +
      8*((∑ p ∈ primeWindow N a c, (1 : ℝ)/p)+(∑ p ∈ primeWindow N e b, (1 : ℝ)/p)) := by
  let K := fun p : ℕ => 1/(((p : ℝ)-2)*(1-log (p : ℝ)/log D))
  have lift {M : ℕ} {u v : ℝ} (hu : a ≤ u) (hv : v ≤ b)
      {p : ℕ} (hp : p ∈ primeWindow M u v) : p ∈ primeWindow 1 a b := by
    obtain ⟨hpp,_,hpu,hpv⟩ := mem_primeWindow.mp hp
    exact mem_primeWindow.mpr ⟨hpp,Nat.coprime_one_right p,hu.trans hpu,hpv.trans_le hv⟩
  have hmid : (∑ p ∈ primeWindow N c e, K p) ≤ ∑ p ∈ primeWindow 1 c e, K p := by
    apply sum_le_sum_of_subset_of_nonneg
    · intro p hp
      obtain ⟨hpp,_,hpu,hpv⟩ := mem_primeWindow.mp hp
      exact mem_primeWindow.mpr ⟨hpp,Nat.coprime_one_right p,hpu,hpv⟩
    · intro p hp _
      exact (hK p (lift hac heb hp)).1
  have hband {u v : ℝ} (hu : a ≤ u) (hv : v ≤ b) :
      (∑ p ∈ primeWindow N u v, K p) ≤ 8*∑ p ∈ primeWindow N u v, (1 : ℝ)/p := by
    rw [mul_sum]
    apply sum_le_sum
    intro p hp
    simpa only [mul_one_div] using (hK p (lift hu hv hp)).2
  have hlo := hband (u := a) (v := c) le_rfl (hce.trans heb)
  have hhi := hband (u := e) (v := b) (hac.trans hce) le_rfl
  change (∑ p ∈ primeWindow N a b, K p) ≤ _
  rw [wu1972_sum_window_split N hac (hce.trans heb),wu1972_sum_window_split N hce heb]
  dsimp [K] at hmid hlo hhi ⊢
  linarith

theorem inserted_fibre_kernel {N d : ℕ} {Q : ℝ} (P : Finset ℕ)
    (hN : 0 < N) (hd : 0 < d) (hQ : 1 < Q/d)
    (hP : ∀ p ∈ P, p.Prime ∧ 2 < p ∧ p.Coprime N ∧ 0 < 1-log (p : ℝ)/log (Q/d)) :
    (∑ p ∈ P, wuSingularSeries ((d*p)*N)/((Nat.totient (d*p) : ℝ)*log (Q/((d : ℝ)*p)))) ≤
      (wuSingularSeries (d*N)/((Nat.totient d : ℝ)*log (Q/d))) *
      ∑ p ∈ P, 1/(((p : ℝ)-2)*(1-log (p : ℝ)/log (Q/d))) := by
  rw [mul_sum]
  apply sum_le_sum
  intro p hp
  obtain ⟨hpp,hp2,hpN,hgap⟩ := hP p hp
  have hp2r : (2 : ℝ) < p := by exact_mod_cast hp2
  have ha : 0 ≤ wuSingularSeries (d*N)/((Nat.totient d : ℝ)*log (Q/d)) :=
    div_nonneg (wuSingularSeries_pos _ (Nat.mul_pos hd hN)).le
      (mul_nonneg (Nat.cast_nonneg _) (log_pos hQ).le)
  rw [wu_inserted_theta_weight hN hd hpp hp2 hpN hQ]
  apply mul_le_mul_of_nonneg_left _ ha
  rw [← div_div]
  apply div_le_div_of_nonneg_right _ hgap.le
  split_ifs
  · exact one_div_le_one_div_of_le (by linarith) (by linarith)
  · exact le_rfl

theorem inserted_theta_nonneg {i N : ℕ} {Q : ℝ} (W : Fin i → Finset ℕ) (P : Finset ℕ)
    (hN : 4 ≤ N)
    (hd : ∀ d ∈ boxConvolutionSupport W, 0 < d)
    (hp : ∀ p ∈ P, 0 < p)
    (hgap : ∀ d ∈ boxConvolutionSupport W, ∀ p ∈ P, 1 < Q/((d : ℝ)*p)) :
    0 ≤ boxTheta N Q (Fin.cons P W) := by
  rw [boxTheta_cons]
  have hli := box_trueLi_lower hN
  have hli0 : 0 ≤ AnalyticNumberTheory.LargeSieve.Bombieri1965Richert418.logarithmicIntegral N :=
    (by positivity : (0 : ℝ) ≤ N/(2*log N)).trans hli
  apply mul_nonneg (by positivity)
  apply sum_nonneg
  intro d hdm
  apply mul_nonneg (Nat.cast_nonneg _)
  apply sum_nonneg
  intro p hpm
  exact div_nonneg (wuSingularSeries_pos _ (Nat.mul_pos (Nat.mul_pos (hd d hdm) (hp p hpm)) (by omega))).le
    (mul_nonneg (Nat.cast_nonneg _) (log_pos (hgap d hdm p hpm)).le)

end

end CoverMass

end

section

-- Source: CoverMassPayment

namespace CoverMass

open Finset Real Filter Wu2008DoubleSieve HighBoxRecovery

open scoped Classical Topology Interval

noncomputable section

theorem delta_log_bound {N : ℕ} {Δ : ℝ} (hL : 0 < log (N : ℝ))
    (hlo : 1+log (N : ℝ)^(-4 : ℝ) ≤ Δ)
    (hhi : Δ < 1+2*log (N : ℝ)^(-4 : ℝ)) :
    1 < Δ ∧ log Δ ≤ 2/log (N : ℝ)^4 := by
  have hΔ : 1 < Δ := by have := rpow_pos_of_pos hL (-4 : ℝ); linarith
  have he : log (N : ℝ)^(-4 : ℝ) = 1/log (N : ℝ)^(4 : ℕ) := by
    rw [rpow_neg hL.le]; norm_num
  refine ⟨hΔ,?_⟩
  have hl := log_le_sub_one_of_pos (show 0 < Δ by linarith)
  rw [he,mul_one_div] at hhi
  linarith

theorem full_grid_kernel {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → ∀ Δ : ℝ,
      1+log (N : ℝ)^(-4 : ℝ) ≤ Δ → Δ < 1+2*log (N : ℝ)^(-4 : ℝ) →
      ∀ d : ℕ, 0 < d → d ≤ N → ∀ q D : ℝ,
      (N : ℝ)^(10*highEta) ≤ q → q ≤ D → D ≤ q*Δ^2 →
      ∀ s : ℝ, 2 ≤ s → s ≤ 29/10 → ∀ r : ℕ,
      reboxingAlpha q Δ 3 r ≤ q^(1/s) → q^(1/s) < reboxingAlpha q Δ 3 (r+1) →
      1 < Δ ∧ 1 < q ∧
      (∀ p ∈ primeWindow 1 (q^(1/3 : ℝ)) (reboxingAlpha q Δ 3 (r+2)),
        4 ≤ (p : ℝ) ∧ 1/4 ≤ 1-log (p : ℝ)/log D) ∧
      (∑ p ∈ primeWindow N (q^(1/3 : ℝ)) (reboxingAlpha q Δ 3 (r+2)),
        1/(((p : ℝ)-2)*(1-log (p : ℝ)/log D))) ≤ log (2/(s-1))+ε := by
  have hη : 0 < highEta := by norm_num [highEta]
  obtain ⟨Tq,hTq4,hquad⟩ := HighO2Terminal.selected_fibre_integral (show 0 < ε/3 by positivity)
  obtain ⟨Td,hdelete⟩ := primeCoefficient_all_to_coprime_uniform
    (show 0 < highEta/2 by positivity) (show (0 : ℝ) ≤ 1 by norm_num) (show 0 < ε/3 by positivity)
  obtain ⟨Tb,hband⟩ := reboxing_short_prime_mass hη (show (0 : ℝ) < 4 by norm_num)
  have hlogt := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨Tl,hloglarge⟩ := eventually_atTop.mp
    (hlogt.eventually (eventually_ge_atTop (max 1 (16/(10*highEta)))))
  obtain ⟨Tp,hpowlarge⟩ := eventually_atTop.mp
    (((tendsto_pow_atTop (by decide : 5 ≠ 0)).comp hlogt).eventually
      (eventually_ge_atTop (48*(8/highEta+2)/ε)))
  obtain ⟨Th,hheight⟩ := eventually_atTop.mp
    (((tendsto_rpow_atTop hη).comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (4 : ℝ)))
  refine ⟨max 4 (max Tq (max Td (max Tb (max Tl (max Tp Th))))),le_max_left _ _,?_⟩
  intro N hN Δ hlo hhi d hd hdN q D hqlo hDlo hDhi s hs hs3 r hrlo hrhi
  have hN4 : 4 ≤ N := by omega
  have hNq : Tq ≤ N := by omega
  have hNd : Td ≤ N := by omega
  have hNb : Tb ≤ N := by omega
  have hNl : Tl ≤ N := by omega
  have hNp : Tp ≤ N := by omega
  have hNh : Th ≤ N := by omega
  have hNr : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hN0 : (0 : ℝ) < N := by linarith
  have hL1 : 1 ≤ log (N : ℝ) := (le_max_left _ _).trans (hloglarge N hNl)
  have hL : 0 < log (N : ℝ) := by linarith
  obtain ⟨hΔ,hΔlog⟩ := delta_log_bound hL hlo hhi
  have hq : 1 < q := (one_lt_rpow hNr (show 0 < 10*highEta by positivity)).trans_le hqlo
  have hq0 : 0 < q := by linarith
  have hD : 1 < D := hq.trans_le hDlo
  have hD0 : 0 < D := by linarith
  have hLq : 10*highEta*log (N : ℝ) ≤ log q := by
    have h := log_le_log (rpow_pos_of_pos hN0 _) hqlo
    simpa only [log_rpow hN0] using h
  have hL4 : 1 ≤ log (N : ℝ)^(4 : ℕ) := one_le_pow₀ hL1
  have hΔ2 : log Δ ≤ 2 := hΔlog.trans ((div_le_iff₀ (by positivity)).mpr (by linarith))
  have hmesh : 8*log Δ ≤ log q := by
    have h := (div_le_iff₀ (show 0 < 10*highEta by positivity)).mp
      ((le_max_right _ _).trans (hloglarge N hNl))
    dsimp only [Function.comp_apply] at h
    nlinarith
  have hg := complete_endpoint_bounds hq hΔ hDlo hDhi hs (by linarith) hrlo hrhi
  let a := q^(1/3 : ℝ)
  let c := D^(1/3 : ℝ)
  let e := D^(1/s)
  let b := reboxingAlpha q Δ 3 (r+2)
  have haheight : (N : ℝ)^highEta ≤ a := by
    calc
      _ ≤ (N : ℝ)^((10*highEta)*(1/3)) := rpow_le_rpow_of_exponent_le hNr.le (by linarith)
      _ = ((N : ℝ)^(10*highEta))^(1/3 : ℝ) := rpow_mul hN0.le _ _
      _ ≤ _ := rpow_le_rpow (by positivity) hqlo (by norm_num)
  have hb0 : 0 < b := (rpow_pos_of_pos hD0 (1/s)).trans_le hg.2.2.1
  have hK : ∀ p ∈ primeWindow 1 a b,
      0 ≤ 1/(((p : ℝ)-2)*(1-log (p : ℝ)/log D)) ∧
      1/(((p : ℝ)-2)*(1-log (p : ℝ)/log D)) ≤ 8/(p : ℝ) := by
    intro p hp
    have hh := mem_primeWindow.mp hp
    exact (enlarged_kernel_bound hq hΔ hDlo hs hmesh
      ((hheight N hNh).trans (haheight.trans hh.2.2.1)) (hh.2.2.2.le.trans hg.2.2.2)).2
  refine ⟨hΔ,hq,?_,?_⟩
  · intro p hp
    have hh := mem_primeWindow.mp hp
    have hp4 := (hheight N hNh).trans (haheight.trans hh.2.2.1)
    exact ⟨hp4,(enlarged_kernel_bound hq hΔ hDlo hs hmesh hp4 (hh.2.2.2.le.trans hg.2.2.2)).1⟩
  have hwidth := endpoint_log_widths hq hΔ hDlo hDhi hs hb0 hg.2.2.2
  have hwidth4 : 2*log Δ ≤ 4/log (N : ℝ)^4 := by
    calc
      _ ≤ 2*(2/log (N : ℝ)^4) := mul_le_mul_of_nonneg_left hΔlog (by norm_num)
      _ = _ := by ring
  have hlower := hband N hNb a c haheight hg.1 (hwidth.1.trans hwidth4)
  have hupper := hband N hNb e b (haheight.trans (hg.1.trans hg.2.1)) hg.2.2.1
    (hwidth.2.trans hwidth4)
  have hsplit := kernel_window_split hg.1 hg.2.1 hg.2.2.1 hK (N := N)
  have hquad' := hquad N hNq d hd hdN D (hqlo.trans hDlo) (fun _ => (1 : ℝ))
    (fun _ _ _ _ _ => le_rfl) (by intro u hu; norm_num) s 3 hs (by linarith) (by norm_num) (by norm_num)
  rw [kernel_exact hs (by linarith)] at hquad'
  norm_num only [show (3 : ℝ)-1=2 by norm_num] at hquad'
  have hdelheight : ((d*N : ℕ) : ℝ)^(highEta/2) ≤ c := by
    calc
      _ ≤ ((N : ℝ)^2)^(highEta/2) := by
        apply rpow_le_rpow (Nat.cast_nonneg _)
        · rw [Nat.cast_mul,pow_two]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hdN) (Nat.cast_nonneg N)
        · positivity
      _ = (N : ℝ)^highEta := by
        rw [← rpow_two,← rpow_mul (Nat.cast_nonneg N)]; congr 1; ring
      _ ≤ _ := haheight.trans hg.1
  have hdelete' := hdelete (d*N) (hNd.trans (by nlinarith)) D c e (fun _ => (1 : ℝ)) hD hdelheight
    (rpow_le_rpow_of_exponent_le hD.le (one_div_le_one_div_of_le (by norm_num) hs))
    (by intro p hp; norm_num)
  have hmid : (∑ p ∈ primeWindow 1 c e, 1/(((p : ℝ)-2)*(1-log (p : ℝ)/log D))) ≤
      log (2/(s-1))+2*(ε/3) := by
    have h1 := (abs_le.mp hquad').2
    have h2 := (abs_le.mp hdelete').2
    dsimp [c,e] at h2 ⊢
    linarith
  have hpay : 16*((8/highEta+2)/log (N : ℝ)^5) ≤ ε/3 := by
    have h := (div_le_iff₀ hε).mp (hpowlarge N hNp)
    dsimp only [Function.comp_apply] at h
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith
  have hbandpay : 8*((∑ p ∈ primeWindow N a c, (1 : ℝ)/p)+
      (∑ p ∈ primeWindow N e b, (1 : ℝ)/p)) ≤ ε/3 := by
    have hl : (∑ p ∈ primeWindow N a c, (1 : ℝ)/p) ≤ (8/highEta+2)/log (N : ℝ)^5 := by
      simpa only [show (2 : ℝ)*4=8 by norm_num] using hlower
    have hu : (∑ p ∈ primeWindow N e b, (1 : ℝ)/p) ≤ (8/highEta+2)/log (N : ℝ)^5 := by
      simpa only [show (2 : ℝ)*4=8 by norm_num] using hupper
    linarith
  exact hsplit.trans (by linarith [hmid,hbandpay])

end

end CoverMass

end

section

-- Source: BuchstabCountCutoff

namespace BuchstabCount

open Finset Real Wu2008DoubleSieve HighBoxRecovery

open scoped Classical

noncomputable section

theorem inserted_cutoff_le_prime {N d p : ℕ} {δ : ℝ}
    (hp : p.Prime) (hlo : wuLocalCutoff N δ d 3 ≤ (p : ℝ)) :
    wuLocalCutoff N δ (d*p) (29/10) ≤ (p : ℝ) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  have hbase : 0 ≤ (N : ℝ)^(1/2-δ)/(d : ℝ) := by positivity
  have hcube := rpow_le_rpow (rpow_nonneg hbase (1/3)) hlo (by norm_num : (0 : ℝ) ≤ 3)
  change (((N : ℝ)^(1/2-δ)/(d : ℝ))^(1/(3 : ℝ)))^(3 : ℝ) ≤ (p : ℝ)^(3 : ℝ) at hcube
  rw [← rpow_mul hbase] at hcube
  norm_num at hcube
  have hquot : (N : ℝ)^(1/2-δ)/(d : ℝ)/(p : ℝ) ≤ (p : ℝ)^2 := by
    apply (div_le_iff₀ hp0).mpr
    nlinarith only [hcube]
  change ((N : ℝ)^(1/2-δ)/(d*p : ℕ))^(1/(29/10 : ℝ)) ≤ _
  rw [Nat.cast_mul, ← div_div]
  calc
    _ ≤ ((p : ℝ)^2)^(1/(29/10 : ℝ)) := rpow_le_rpow (by positivity) hquot (by norm_num)
    _ = (p : ℝ)^((2 : ℝ)*(1/(29/10 : ℝ))) := by
      rw [← rpow_natCast, ← rpow_mul hp0.le]
      norm_num
    _ ≤ (p : ℝ)^(1 : ℝ) := rpow_le_rpow_of_exponent_le hp1 (by norm_num)
    _ = _ := rpow_one _

theorem selected_prime_window_subset (N d : ℕ) (z w : ℝ) :
    primeWindow (d*N) z w ⊆ primeWindow N z w := by
  intro p hp
  obtain ⟨hpp,hpc,hlo,hhi⟩ := mem_primeWindow.mp hp
  exact mem_primeWindow.mpr ⟨hpp,(Nat.coprime_mul_iff_right.mp hpc).2,hlo,hhi⟩

end

end BuchstabCount

end

section

-- Source: CoverMassFinal

namespace CoverMass

open Finset Real Wu2008DoubleSieve HighTheta HighBoxRecovery HighOmega2

open scoped Classical

open AnalyticNumberTheory.LargeSieve.Bombieri1965Richert418

noncomputable section

theorem original_cover_upper {δ ε : ℝ}
    (hδ : 0 < δ) (hδhi : δ ≤ 50*highEta) (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → ∀ Δ : ℝ,
      1+log (N : ℝ)^(-4 : ℝ) ≤ Δ → Δ < 1+2*log (N : ℝ)^(-4 : ℝ) →
      ∀ V : Fin 2 → ℝ, (∀ j, (N : ℝ)^(100/1327 : ℝ) ≤ V j) → OriginalRectangles N V →
      ∀ s : ℝ, 2 ≤ s → s ≤ 29/10 → ∀ r : ℕ,
      reboxingAlpha ((N : ℝ)^(1/2-δ)/(∏ j, V j)) Δ 3 r ≤
        ((N : ℝ)^(1/2-δ)/(∏ j, V j))^(1/s) →
      ((N : ℝ)^(1/2-δ)/(∏ j, V j))^(1/s) <
        reboxingAlpha ((N : ℝ)^(1/2-δ)/(∏ j, V j)) Δ 3 (r+1) →
      InsertedGain.coverTheta N δ Δ V s r ≤
        (log (2/(s-1))+ε)*boxTheta N ((N : ℝ)^(1/2-δ)) (convolutionWuWindows N Δ V) := by
  obtain ⟨T,hT4,hT⟩ := full_grid_kernel hε
  refine ⟨T,hT4,?_⟩
  intro N hN Δ hlo hhi V hV hrect s hs hs3 r hrlo hrhi
  have hN4 := hT4.trans hN
  have hNr : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hN0 : (0 : ℝ) < N := by linarith
  have hΔ := (delta_log_bound (log_pos hNr) hlo hhi).1
  have hΔ0 : 0 < Δ := by linarith
  let W := convolutionWuWindows N Δ V
  let Q := (N : ℝ)^(1/2-δ)
  let q := Q/(∏ j, V j)
  let P := primeWindow N (q^(1/3 : ℝ)) (reboxingAlpha q Δ 3 (r+2))
  let C := log (2/(s-1))+ε
  have hVp : ∀ j, 0 < V j := fun j => (rpow_pos_of_pos hN0 _).trans_le (hV j)
  have hQ0 : 0 < Q := rpow_pos_of_pos hN0 _
  have hqbase := (original_base_gap (show 2 ≤ N by omega) hδ.le hδhi hV hrect).1
  have hq : 1 < q := (one_lt_rpow hNr (show 0 < 10*highEta by norm_num [highEta])).trans_le hqbase
  have hq0 : 0 < q := by linarith
  have hg := fun d hd => HighO2Terminal.original_support (show 2 ≤ N by omega)
    hδ.le hδhi hΔ0 hV hrect (d := d) hd
  have hlevels := fun d hd => reboxing_support_level_bounds hQ0.le hΔ0 hVp (N := N) (d := d) hd
  have hf := fun d hd => hT N hN Δ hlo hhi d (hg d hd).1 (hg d hd).2.1 q (Q/d)
    hqbase (hlevels d hd).1 (hlevels d hd).2 s hs hs3 r hrlo hrhi
  have hPall {p : ℕ} (hp : p ∈ P) :
      p ∈ primeWindow 1 (q^(1/3 : ℝ)) (reboxingAlpha q Δ 3 (r+2)) := by
    obtain ⟨hpp,_,hpa,hpb⟩ := mem_primeWindow.mp hp
    exact mem_primeWindow.mpr ⟨hpp,Nat.coprime_one_right p,hpa,hpb⟩
  have hgap : ∀ d ∈ boxConvolutionSupport W, ∀ p ∈ P, 1 < Q/((d : ℝ)*p) := by
    intro d hd p hp
    have hh := (hf d hd).2.2.1 p (hPall hp)
    have hD : 1 < Q/d := (hg d hd).2.2.2.2
    have hp0 : (0 : ℝ) < p := by linarith [hh.1]
    have hlog : 0 < log ((Q/d)/(p : ℝ)) := by
      rw [reboxing_log_denominator hD hp0]
      exact mul_pos (log_pos hD) (by linarith [hh.2])
    have hpos : 0 < (Q/d)/(p : ℝ) := div_pos (by linarith) hp0
    have hlt : 1 < (Q/d)/(p : ℝ) := by
      by_contra h
      have := log_nonpos hpos.le (le_of_not_gt h)
      linarith
    convert hlt using 1; ring
  have hcellsub : ∀ j ∈ range (r+2), cell N q Δ 3 j ⊆ P := by
    intro j hj p hp
    obtain ⟨hpp,hpN,hpl,hpu⟩ := mem_primeWindow.mp hp
    have hm := (reboxingAlpha_strictMono hq0 hΔ (t := (3 : ℝ))).monotone
    refine mem_primeWindow.mpr ⟨hpp,hpN,?_,?_⟩
    · have h0 := hm (show (0 : ℝ) ≤ (j : ℝ) by positivity)
      have h0' : q^(1/3 : ℝ) ≤ reboxingAlpha q Δ 3 (j : ℝ) := by
        simpa only [reboxingAlpha_zero] using h0
      exact h0'.trans hpl
    · have hjr : (j : ℝ)+1 ≤ (r : ℝ)+2 := by exact_mod_cast (show j+1 ≤ r+2 by have := mem_range.mp hj; omega)
      exact hpu.trans_le (hm hjr)
  have hcell0 : ∀ j ∈ range (r+2), 0 ≤ boxTheta N Q (Fin.cons (cell N q Δ 3 j) W) := by
    intro j hj
    exact inserted_theta_nonneg W _ hN4 (fun d hd => (hg d hd).1)
      (fun p hp => (mem_primeWindow.mp hp).1.pos)
      (fun d hd p hp => hgap d hd p (hcellsub j hj hp))
  have heq : ∀ j : ℕ,
      convolutionWuWindows N Δ (Fin.cons (reboxingAlpha q Δ 3 (j+1)) V) =
        Fin.cons (cell N q Δ 3 j) W := by
    intro j
    rw [convolutionWuWindows_cons]
    have hend : reboxingAlpha q Δ 3 (j+1)/Δ = reboxingAlpha q Δ 3 j := by
      rw [reboxingAlpha_step hΔ0,mul_div_cancel_right₀ _ hΔ0.ne']
    rw [hend]
    rfl
  have hcover : InsertedGain.coverTheta N δ Δ V s r ≤ boxTheta N Q (Fin.cons P W) := by
    calc
      _ = ∑ j ∈ InsertedGain.occupiedCells N δ Δ V s r, boxTheta N Q (Fin.cons (cell N q Δ 3 j) W) := by
        unfold InsertedGain.coverTheta
        apply sum_congr rfl
        intro j hj
        rw [heq]
      _ ≤ ∑ j ∈ range (r+2), boxTheta N Q (Fin.cons (cell N q Δ 3 j) W) := by
        apply sum_le_sum_of_subset_of_nonneg
        · exact filter_subset _ _
        · intro j hj _
          exact hcell0 j hj
      _ = _ := by
        rw [theta_grid_exact W hq0 hΔ]
        simp only [reboxingAlpha_zero,Nat.cast_add,Nat.cast_ofNat]
        rfl
  apply hcover.trans
  have hli0 : 0 ≤ logarithmicIntegral N :=
    (by positivity : (0 : ℝ) ≤ N/(2*log N)).trans (box_trueLi_lower hN4)
  have hpoint : ∀ d ∈ boxConvolutionSupport W,
      (∑ p ∈ P, wuSingularSeries ((d*p)*N)/((Nat.totient (d*p) : ℝ)*log (Q/((d : ℝ)*p)))) ≤
      C*(wuSingularSeries (d*N)/((Nat.totient d : ℝ)*log (Q/d))) := by
    intro d hd
    have hD : 1 < Q/d := (hg d hd).2.2.2.2
    have ha : 0 ≤ wuSingularSeries (d*N)/((Nat.totient d : ℝ)*log (Q/d)) :=
      div_nonneg (wuSingularSeries_pos _ (Nat.mul_pos (hg d hd).1 (by omega))).le
        (mul_nonneg (Nat.cast_nonneg _) (log_pos hD).le)
    have hatom := inserted_fibre_kernel P (show 0 < N by omega) (hg d hd).1 hD (by
      intro p hp
      have hh := (hf d hd).2.2.1 p (hPall hp)
      have hp2 : 2 < p := by exact_mod_cast (show (2 : ℝ) < p by linarith [hh.1])
      exact ⟨(mem_primeWindow.mp hp).1,hp2,(mem_primeWindow.mp hp).2.1,by linarith [hh.2]⟩)
    exact hatom.trans (by simpa only [mul_comm] using mul_le_mul_of_nonneg_left (hf d hd).2.2.2 ha)
  change boxTheta N Q (Fin.cons P W) ≤ C*boxTheta N Q W
  rw [boxTheta_cons]
  unfold boxTheta
  rw [mul_left_comm C]
  apply mul_le_mul_of_nonneg_left _ (by positivity : 0 ≤ 4*logarithmicIntegral N)
  rw [mul_sum]
  apply sum_le_sum
  intro d hd
  have hh := mul_le_mul_of_nonneg_left (hpoint d hd) (Nat.cast_nonneg (convolutionCoeff W d))
  convert hh using 1; ring

end

end CoverMass

end

section

-- Source: BuchstabCountGrid

namespace BuchstabCount

open Finset Real Wu2008DoubleSieve HighBoxRecovery

open scoped Classical

noncomputable section

theorem buchstab_occupied_exact {N r : ℕ} {δ Δ s : ℝ} {V : Fin 2 → ℝ}
    (hN : 0 < N) (hΔ : 1 < Δ) (hV : ∀ j, 0 < V j)
    (hQ : ∀ d ∈ boxConvolutionSupport (convolutionWuWindows N Δ V),
      1 ≤ (N : ℝ)^(1/2-δ)/d)
    (hs : 2 ≤ s) (hs3 : s ≤ 3)
    (hrhi : ((N : ℝ)^(1/2-δ)/(∏ l, V l))^(1/s) <
      reboxingAlpha ((N : ℝ)^(1/2-δ)/(∏ l, V l)) Δ 3 (r+1)) :
    wuBoxPhi N δ (convolutionWuWindows N Δ V) 3 =
      wuBoxPhi N δ (convolutionWuWindows N Δ V) s +
      ∑ j ∈ InsertedGain.occupiedCells N δ Δ V s r,
        ∑ d ∈ boxConvolutionSupport (convolutionWuWindows N Δ V),
          (convolutionCoeff (convolutionWuWindows N Δ V) d : ℝ) *
          ∑ p ∈ primeWindow (d*N) (wuLocalCutoff N δ d 3) (wuLocalCutoff N δ d s) ∩
            HighOmega2.cell N ((N : ℝ)^(1/2-δ)/(∏ l, V l)) Δ 3 j,
            (sourceSieveCount N (d*p) ((d*p)*N) (p : ℝ) : ℝ) := by
  rw [wuBoxPhi_buchstab _ hQ (by linarith) hs3]
  congr 1
  let J := InsertedGain.occupiedCells N δ Δ V s r
  let P := fun d => primeWindow (d*N) (wuLocalCutoff N δ d 3) (wuLocalCutoff N δ d s)
  let C := HighOmega2.cell N ((N : ℝ)^(1/2-δ)/(∏ l, V l)) Δ 3
  let F := fun d p => (sourceSieveCount N (d*p) ((d*p)*N) (p : ℝ) : ℝ)
  have split (d : ℕ) (hd : d ∈ boxConvolutionSupport (convolutionWuWindows N Δ V)) :
      ∑ p ∈ P d, F d p = ∑ j ∈ J, ∑ p ∈ P d ∩ C j, F d p := by
    calc
      _ = ∑ p ∈ P d, ∑ j ∈ J, if p ∈ C j then F d p else 0 := by
        apply sum_congr rfl
        intro p hp
        have hpN := selected_prime_window_subset N d _ _ hp
        obtain ⟨j,hj,hunique⟩ := HighOmega2.complete_cover hN hΔ hV hs hs3 hrhi d hd p hpN
        have hjJ : j ∈ J := mem_filter.mpr ⟨mem_range.mpr hj.1,d,hd,p,hpN,hj.2⟩
        symm
        rw [sum_eq_single_of_mem j hjJ]
        · simp only [C, ite_eq_left hj.2]
        · intro k hk hkj
          have hk0 : k < r+2 := mem_range.mp (mem_filter.mp hk).1
          have hn : p ∉ C k := fun hpk => hkj (hunique k ⟨hk0,hpk⟩)
          simp only [ite_eq_right hn]
      _ = ∑ j ∈ J, ∑ p ∈ P d, if p ∈ C j then F d p else 0 := sum_comm
      _ = _ := by
        apply sum_congr rfl
        intro j _
        rw [← sum_filter]
        congr 1
  calc
    _ = ∑ d ∈ boxConvolutionSupport (convolutionWuWindows N Δ V),
        (convolutionCoeff (convolutionWuWindows N Δ V) d : ℝ) *
          ∑ j ∈ J, ∑ p ∈ P d ∩ C j, F d p := by
      apply sum_congr rfl
      intro d hd
      rw [split d hd]
    _ = _ := by
      simp only [mul_sum]
      exact sum_comm

theorem clipped_cell_le_phi (N j : ℕ) (δ Δ s : ℝ) (V : Fin 2 → ℝ)
    (hΔ : 0 < Δ) :
    (∑ d ∈ boxConvolutionSupport (convolutionWuWindows N Δ V),
      (convolutionCoeff (convolutionWuWindows N Δ V) d : ℝ) *
      ∑ p ∈ primeWindow (d*N) (wuLocalCutoff N δ d 3) (wuLocalCutoff N δ d s) ∩
        HighOmega2.cell N ((N : ℝ)^(1/2-δ)/(∏ l, V l)) Δ 3 j,
        (sourceSieveCount N (d*p) ((d*p)*N) (p : ℝ) : ℝ)) ≤
      wuBoxPhi N δ (convolutionWuWindows N Δ
        (Fin.cons (reboxingAlpha ((N : ℝ)^(1/2-δ)/(∏ l, V l)) Δ 3 (j+1)) V)) (29/10) := by
  rw [convolutionWuWindows_cons, ← HighOmega2.cell_as_window N j _ Δ 3 hΔ, wuBoxPhi_cons]
  apply sum_le_sum
  intro d _
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply le_trans (sum_le_sum (fun p hp => ?_))
  · apply sum_le_sum_of_subset_of_nonneg inter_subset_right
    intro p _ _
    unfold sourceSieveCount
    positivity
  · have hp' := mem_primeWindow.mp (mem_inter.mp hp).1
    exact_mod_cast sourceSieveCount_antitone N (d*p) ((d*p)*N)
      (inserted_cutoff_le_prime hp'.1 hp'.2.2.1)

end

end BuchstabCount

end

section

-- Source: BuchstabCountActual

namespace BuchstabCount

open Finset Real Filter Wu2008DoubleSieve HighTheta HighBoxRecovery

open scoped Classical Topology

noncomputable section

theorem occupied_tail_paid {δ : ℝ} (hδ : 0 < δ) (hδhi : δ ≤ 50*highEta) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N → ∀ Δ : ℝ,
      1+log (N : ℝ)^(-4 : ℝ) ≤ Δ → Δ < 1+2*log (N : ℝ)^(-4 : ℝ) →
      ∀ V : Fin 2 → ℝ, (∀ j, (N : ℝ)^(100/1327 : ℝ) ≤ V j) → OriginalRectangles N V →
      ∀ s : ℝ, 2 ≤ s → s ≤ 29/10 → ∀ r : ℕ,
      ((N : ℝ)^(1/2-δ)/(∏ l, V l))^(1/s) <
        reboxingAlpha ((N : ℝ)^(1/2-δ)/(∏ l, V l)) Δ 3 (r+1) →
      wuBoxPhi N δ (convolutionWuWindows N Δ V) 3 -
        (1-1/10000)*InsertedGain.coverTheta N δ Δ V s r ≤
          wuBoxPhi N δ (convolutionWuWindows N Δ V) s := by
  obtain ⟨T0,hT04,hpaid⟩ := InsertedGain.inserted_initial_range hδ hδhi
  obtain ⟨T1,hsmall⟩ := eventually_atTop.mp delta_eventually_small
  refine ⟨max T0 T1,hT04.trans (le_max_left _ _),?_⟩
  intro N hN he Δ hlo hhi V hV hrect s hs hsmax r hrhi
  have hN0 : T0 ≤ N := by omega
  have hN1 : T1 ≤ N := by omega
  have hN4 := hT04.trans hN0
  have hNr : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hVp : ∀ l, 0 < V l := fun l => (rpow_pos_of_pos hNr _).trans_le (hV l)
  have hlog : 0 < log (N : ℝ) := log_pos (by exact_mod_cast (show 1 < N by omega))
  have hΔ : 1 < Δ := by
    have hh := rpow_pos_of_pos hlog (-4 : ℝ)
    linarith only [hh,hlo]
  obtain ⟨_,hΔhi⟩ := hsmall N hN1 Δ hlo hhi
  have hg := original_box_geometry (show 2 ≤ N by omega) hδhi hΔ.le hΔhi hV hrect
  have hQ := (HighCross.support_admission _ (show 2 ≤ N by omega)
    (show 0 < highEta by norm_num [highEta]) (fun l p hp => (hg.1 l p hp).1) hg.2).2
  have hsplit := buchstab_occupied_exact (show 0 < N by omega) hΔ hVp
    (fun d hd => (hQ d hd).le) hs (show s ≤ 3 by linarith) hrhi
  have hsum :
      (∑ j ∈ InsertedGain.occupiedCells N δ Δ V s r,
        ∑ d ∈ boxConvolutionSupport (convolutionWuWindows N Δ V),
          (convolutionCoeff (convolutionWuWindows N Δ V) d : ℝ) *
          ∑ p ∈ primeWindow (d*N) (wuLocalCutoff N δ d 3) (wuLocalCutoff N δ d s) ∩
            HighOmega2.cell N ((N : ℝ)^(1/2-δ)/(∏ l, V l)) Δ 3 j,
            (sourceSieveCount N (d*p) ((d*p)*N) (p : ℝ) : ℝ)) ≤
        (1-1/10000)*InsertedGain.coverTheta N δ Δ V s r := by
    rw [InsertedGain.coverTheta, mul_sum]
    apply sum_le_sum
    intro j hj
    obtain ⟨d,hd,p,hp,hcell⟩ := (mem_filter.mp hj).2
    have hactual := HighOmega2.occupied_cell hΔ hs (show s ≤ 3 by linarith)
      (by norm_num : (3 : ℝ) ≤ 10) hd (mem_inter.mpr ⟨hp,hcell⟩)
    exact (clipped_cell_le_phi N j δ Δ s V (by linarith)).trans
      (hpaid N hN0 he Δ hlo hhi V hV hrect _ hactual (29/10) (by norm_num) le_rfl).2
  linarith only [hsplit,hsum]

end

end BuchstabCount

end

section

-- Source: BuchstabCountFinal

namespace BuchstabCount

open Finset Real Wu2008DoubleSieve HighBoxRecovery

open scoped Classical

noncomputable section

theorem classical_three_lower {δ ε : ℝ}
    (hδ : 0 < δ) (hδhi : δ ≤ 50*highEta) (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N → ∀ Δ : ℝ,
      1+log (N : ℝ)^(-4 : ℝ) ≤ Δ → Δ < 1+2*log (N : ℝ)^(-4 : ℝ) →
      ∀ V : Fin 2 → ℝ, (∀ j, (N : ℝ)^(100/1327 : ℝ) ≤ V j) → OriginalRectangles N V →
      (log 2-ε)*boxTheta N ((N : ℝ)^(1/2-δ)) (convolutionWuWindows N Δ V) ≤
        wuBoxPhi N δ (convolutionWuWindows N Δ V) 3 := by
  let e : ℝ := min 1 (ε/8)
  have he : 0 < e := lt_min (by norm_num) (by positivity)
  have he1 : e ≤ 1 := min_le_left _ _
  have heε : e ≤ ε/8 := min_le_right _ _
  obtain ⟨C,_,T0,hT04,hlower⟩ := HighOmega2.original_inserted_lower hδ hδhi he he1
  obtain ⟨T1,_,hpay⟩ := ActualLogGain.original_remainder_relative C hδ hδhi
    (show 0 < ε/2 by positivity)
  refine ⟨max T0 T1,hT04.trans (le_max_left _ _),?_⟩
  intro N hN heven Δ hlo hhi V hV hrect
  have hN0 : T0 ≤ N := by omega
  have hN1 : T1 ≤ N := by omega
  have hl := (hlower N hN0 heven Δ hlo hhi V hV hrect 3 (by norm_num) (by norm_num)).1.1
  obtain ⟨hθ,hr⟩ := hpay N hN1 Δ hlo hhi V hV hrect
  norm_num only [show (3 : ℝ)-1=2 by norm_num] at hl
  have heBudget : (4*e+ε/2)*boxTheta N ((N : ℝ)^(1/2-δ)) (convolutionWuWindows N Δ V) ≤
      ε*boxTheta N ((N : ℝ)^(1/2-δ)) (convolutionWuWindows N Δ V) :=
    mul_le_mul_of_nonneg_right (by linarith only [heε]) hθ.le
  nlinarith only [hl,hr,heBudget]

theorem original_lower {δ ε : ℝ}
    (hδ : 0 < δ) (hδhi : δ ≤ 50*highEta) (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N → ∀ Δ : ℝ,
      1+log (N : ℝ)^(-4 : ℝ) ≤ Δ → Δ < 1+2*log (N : ℝ)^(-4 : ℝ) →
      ∀ V : Fin 2 → ℝ, (∀ j, (N : ℝ)^(100/1327 : ℝ) ≤ V j) → OriginalRectangles N V →
      ∀ s : ℝ, 2 ≤ s → s ≤ 29/10 → ∀ r : ℕ,
      (reboxingAlpha ((N : ℝ)^(1/2-δ)/(∏ l, V l)) Δ 3 r ≤
        ((N : ℝ)^(1/2-δ)/(∏ l, V l))^(1/s) ∧
      ((N : ℝ)^(1/2-δ)/(∏ l, V l))^(1/s) <
        reboxingAlpha ((N : ℝ)^(1/2-δ)/(∏ l, V l)) Δ 3 (r+1)) →
      (log 2-ε)*boxTheta N ((N : ℝ)^(1/2-δ)) (convolutionWuWindows N Δ V) -
        (1-1/10000)*InsertedGain.coverTheta N δ Δ V s r ≤
          wuBoxPhi N δ (convolutionWuWindows N Δ V) s := by
  obtain ⟨T0,hT04,hclassical⟩ := classical_three_lower hδ hδhi hε
  obtain ⟨T1,_,htail⟩ := occupied_tail_paid hδ hδhi
  refine ⟨max T0 T1,hT04.trans (le_max_left _ _),?_⟩
  intro N hN he Δ hlo hhi V hV hrect s hs hsmax r hr
  have hN0 : T0 ≤ N := by omega
  have hN1 : T1 ≤ N := by omega
  have hc := hclassical N hN0 he Δ hlo hhi V hV hrect
  have ht := htail N hN1 he Δ hlo hhi V hV hrect s hs hsmax r hr.2
  linarith only [hc,ht]

end

end BuchstabCount

end

section

-- Source: PositiveHActual

namespace PositiveH

open Finset Real Wu2008DoubleSieve HighTheta HighBoxRecovery

open scoped Classical

noncomputable section

theorem original_lower {δ ε : ℝ} (hδ : 0 < δ) (hδhi : δ ≤ 50*highEta) (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N → ∀ Δ : ℝ,
      1+log (N : ℝ)^(-4 : ℝ) ≤ Δ → Δ < 1+2*log (N : ℝ)^(-4 : ℝ) →
      ∀ V : Fin 2 → ℝ, (∀ j, (N : ℝ)^(100/1327 : ℝ) ≤ V j) → OriginalRectangles N V →
      ∀ s : ℝ, 2 ≤ s → s ≤ 29/10 →
      0 < boxTheta N ((N : ℝ)^(1/2-δ)) (convolutionWuWindows N Δ V) ∧
      (log (s-1)+(1/10000)*log (2/(s-1))-ε)*
        boxTheta N ((N : ℝ)^(1/2-δ)) (convolutionWuWindows N Δ V) ≤
        wuBoxPhi N δ (convolutionWuWindows N Δ V) s := by
  obtain ⟨T0,hT04,hcount⟩ := BuchstabCount.original_lower hδ hδhi (show 0 < ε/2 by positivity)
  obtain ⟨T1,_,hmass⟩ := CoverMass.original_cover_upper hδ hδhi (show 0 < ε/2 by positivity)
  obtain ⟨T2,_,htheta⟩ := ActualLogGain.original_remainder_relative 0 hδ hδhi
    (by norm_num : (0 : ℝ) < 1)
  refine ⟨max T0 (max T1 T2),hT04.trans (le_max_left _ _),?_⟩
  intro N hN he Δ hlo hhi V hV hrect s hs hsmax
  have hN0 : T0 ≤ N := by omega
  have hN1 : T1 ≤ N := by omega
  have hN2 : T2 ≤ N := by omega
  have hN4 := hT04.trans hN0
  obtain ⟨hθ,_⟩ := htheta N hN2 Δ hlo hhi V hV hrect
  have hΔ := (CoverMass.delta_log_bound
    (log_pos (show (1 : ℝ) < N by exact_mod_cast (show 1 < N by omega))) hlo hhi).1
  obtain ⟨_,r,hr,_⟩ := HighOmega2.original_terminal (show 2 ≤ N by omega)
    hδhi hΔ hV hrect hs (show s ≤ 3 by linarith)
  have hc := hcount N hN0 he Δ hlo hhi V hV hrect s hs hsmax r hr
  have hm := hmass N hN1 Δ hlo hhi V hV hrect s hs hsmax r hr.1 hr.2
  have hp := mul_le_mul_of_nonneg_left hm (by norm_num : (0 : ℝ) ≤ 1-1/10000)
  refine ⟨hθ,?_⟩
  rw [log_div (by norm_num : (2 : ℝ) ≠ 0) (by linarith : s-1 ≠ 0)] at hp ⊢
  nlinarith only [hc,hp,mul_nonneg hε.le hθ.le]

end

end PositiveH

end

section

-- Source: PositiveHStrict

namespace PositiveH

open Finset Real Wu2008DoubleSieve HighTheta HighBoxRecovery

open scoped Classical

noncomputable section

def lowerCorrection (s : ℝ) : ℝ := (1/20000)*log (2/(s-1))

theorem lowerCorrection_pos {s : ℝ} (hs : 1 < s) (hs3 : s < 3) :
    0 < lowerCorrection s := by
  apply mul_pos (by norm_num)
  exact log_pos ((one_lt_div (by linarith)).mpr (by linarith))

end

end PositiveH

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalLowerTripleGrouped

namespace Wu2008DoubleSieve.LowerTripleGrouped

open Finset

open scoped Classical

abbrev Label := ℕ × ℕ × ℕ × ℕ

abbrev Source := Σ _ : ℕ, Σ _ : ℕ × ℕ × ℕ, ℕ

def cofactor (x : Label) : ℕ := x.1 * x.2.1 * x.2.2.1 * x.2.2.2

noncomputable def lower (lo : ℕ → ℝ) (x : Label) : ℝ := max x.2.2.1 (lo x.1 - 1)

noncomputable def upper (N : ℕ) (hi : ℕ → ℝ) (x : Label) : ℝ :=
  min (hi x.1) ((N : ℝ) / cofactor x)

noncomputable def labels {i : ℕ} (N : ℕ) (W : Fin i → Finset ℕ)
    (a f lo hi : ℕ → ℝ) (pre : ℕ → ℕ → ℕ → Prop) : Finset Label :=
  ((boxConvolutionSupport W).sigma fun d =>
    (primeWindow N (a d) (f d)).product
      ((primeWindow N (a d) (f d)).product (range (N+1)))).image
        (fun x => (x.1, x.2)) |>.filter fun x =>
    x.2.1 < x.2.2.1 ∧ pre x.1 x.2.1 x.2.2.1 ∧ 0 < x.2.2.2 ∧
    Sifted (x.1*x.2.1*N) (cofactor x) x.2.2.1 ∧ lower lo x ≤ upper N hi x

variable {i N : ℕ} {W : Fin i → Finset ℕ} {a f lo hi : ℕ → ℝ}
  {pre : ℕ → ℕ → ℕ → Prop}

theorem mem_labels (x : Label) : x ∈ labels N W a f lo hi pre ↔
    x.1 ∈ boxConvolutionSupport W ∧ x.2.1 ∈ primeWindow N (a x.1) (f x.1) ∧
    x.2.2.1 ∈ primeWindow N (a x.1) (f x.1) ∧ x.2.2.2 < N+1 ∧
    x.2.1 < x.2.2.1 ∧ pre x.1 x.2.1 x.2.2.1 ∧ 0 < x.2.2.2 ∧
    Sifted (x.1*x.2.1*N) (cofactor x) x.2.2.1 ∧ lower lo x ≤ upper N hi x := by
  rcases x with ⟨d,p,q,n⟩
  simp [labels, mem_sigma, mem_product, and_assoc]

theorem cofactor_pos (hd : ∀ d ∈ boxConvolutionSupport W, 0 < d)
    {x : Label} (hx : x ∈ labels N W a f lo hi pre) : 0 < cofactor x := by
  obtain ⟨hxd,hp,hq,_,_,_,hn,_⟩ := (mem_labels x).mp hx
  exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (hd _ hxd)
    (mem_primeWindow.mp hp).1.pos) (mem_primeWindow.mp hq).1.pos) hn

theorem physical_cap (x : Label) (hx : 0 < cofactor x) :
    (cofactor x : ℝ) * upper N hi x ≤ N := by
  have hxR : (0 : ℝ) < cofactor x := by exact_mod_cast hx
  exact (mul_comm _ _).trans_le ((le_div_iff₀ hxR).mp (min_le_right _ _))

noncomputable def family (N : ℕ) (W : Fin i → Finset ℕ)
    (a f lo hi : ℕ → ℝ) (pre : ℕ → ℕ → ℕ → Prop)
    (hd : ∀ d ∈ boxConvolutionSupport W, 0 < d) : LabelledPhysical.Family Label N where
  labels := labels N W a f lo hi pre
  weight := fun x => (convolutionCoeff W x.1 : ℝ)
  cofactor := cofactor
  lower := lower lo
  upper := upper N hi
  weight_nonneg := fun _ _ => Nat.cast_nonneg _
  geometry := by
    intro x hx
    obtain ⟨_,_,hq,_,_,_,_,_,hf⟩ := (mem_labels x).mp hx
    have hpos := cofactor_pos hd hx
    exact ⟨hpos, (show (2 : ℝ) ≤ x.2.2.1 by exact_mod_cast
      (mem_primeWindow.mp hq).1.two_le).trans (le_max_left _ _), hf, physical_cap x hpos⟩

noncomputable def sources (N : ℕ) (W : Fin i → Finset ℕ)
    (a f lo hi : ℕ → ℝ) (pre : ℕ → ℕ → ℕ → Prop) : Finset Source :=
  (boxConvolutionSupport W).sigma fun d =>
    ((orderedTriples (primeWindow N (a d) (f d))).filter fun t =>
      pre d t.1 t.2.1 ∧ lo d ≤ (t.2.2 : ℝ) ∧ (t.2.2 : ℝ) < hi d).sigma fun t =>
        sourceSieveCarrier N (d*t.1*t.2.1*t.2.2) (d*t.1*N) t.2.1

def encode (N : ℕ) (x : Source) : Σ _ : Label, ℕ :=
  ⟨(x.1,x.2.1.1,x.2.1.2.1,(N-x.2.2)/(x.1*x.2.1.1*x.2.1.2.1*x.2.1.2.2)),x.2.1.2.2⟩

theorem source_data {d p q r ell : ℕ}
    (hx : (⟨d,(p,q,r),ell⟩ : Source) ∈ sources N W a f lo hi pre) :
    d ∈ boxConvolutionSupport W ∧ p ∈ primeWindow N (a d) (f d) ∧
    q ∈ primeWindow N (a d) (f d) ∧ r ∈ primeWindow N (a d) (f d) ∧
    p < q ∧ q < r ∧ pre d p q ∧ lo d ≤ (r : ℝ) ∧ (r : ℝ) < hi d ∧
    ell ≤ N ∧ ell.Prime ∧ d*p*q*r ∣ N-ell ∧ Sifted (d*p*N) (N-ell) q := by
  simpa only [sources, mem_sigma, mem_filter, orderedTriples, mem_product,
    sourceSieveCarrier, mem_range, Nat.lt_succ_iff, and_assoc] using hx

theorem encode_injOn : Set.InjOn (encode N) (sources N W a f lo hi pre) := by
  rintro ⟨d,⟨p,q,r⟩,ell⟩ hx ⟨d',⟨p',q',r'⟩,ell'⟩ hy he
  have hd : d = d' := congrArg (fun x : Σ _ : Label, ℕ => x.1.1) he
  have hp : p = p' := congrArg (fun x : Σ _ : Label, ℕ => x.1.2.1) he
  have hq : q = q' := congrArg (fun x : Σ _ : Label, ℕ => x.1.2.2.1) he
  have hr : r = r' := congrArg (fun x : Σ _ : Label, ℕ => x.2) he
  subst d'; subst p'; subst q'; subst r'
  have hn : (N-ell)/(d*p*q*r) = (N-ell')/(d*p*q*r) :=
    congrArg (fun x : Σ _ : Label, ℕ => x.1.2.2.2) he
  obtain ⟨_,_,_,_,_,_,_,_,_,hle,_,hdv,_⟩ := source_data hx
  obtain ⟨_,_,_,_,_,_,_,_,_,hle',_,hdv',_⟩ := source_data hy
  have hv := Nat.mul_div_cancel' hdv
  have hv' := Nat.mul_div_cancel' hdv'
  rw [hn] at hv
  have heq : ell = ell' := by omega
  subst ell'
  rfl

theorem source_quotient {d p q r ell : ℕ} (hN : 4 ≤ N) (he : Even N)
    (hd : 0 < d) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hle : ell ≤ N) (hell : ell.Prime) (hdv : d*p*q*r ∣ N-ell) :
    0 < (N-ell)/(d*p*q*r) ∧ (N-ell)/(d*p*q*r) ≤ N ∧
    cofactor (d,p,q,(N-ell)/(d*p*q*r)) * r = N-ell := by
  have hlt : ell < N := by
    have hne : ell ≠ N := by
      intro hh
      subst ell
      have := hell.even_iff.mp he
      omega
    omega
  have hpos : 0 < d*p*q*r := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hd hp.pos) hq.pos) hr.pos
  refine ⟨Nat.div_pos (Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) hdv) hpos,
    (Nat.div_le_self _ _).trans (Nat.sub_le _ _), ?_⟩
  simpa only [cofactor, mul_assoc, mul_comm, mul_left_comm] using Nat.mul_div_cancel' hdv

theorem inclusion (hd : ∀ d ∈ boxConvolutionSupport W, 0 < d)
    (hN : 4 ≤ N) (he : Even N) :
    (sources N W a f lo hi pre).image (encode N) ⊆
      (family N W a f lo hi pre hd).labels.sigma (fun x =>
        ((family N W a f lo hi pre hd).primes x).filter
          (fun r => (N-cofactor x*r).Prime)) := by
  intro y hy
  obtain ⟨⟨d,⟨p,q,r⟩,ell⟩,hx,rfl⟩ := mem_image.mp hy
  obtain ⟨hxd,hp,hq,hr,hpq,hqr,hpre,hlo,hhi,hle,hell,hdv,hs⟩ := source_data hx
  let n := (N-ell)/(d*p*q*r)
  have hpP := (mem_primeWindow.mp hp).1
  have hqP := (mem_primeWindow.mp hq).1
  have hrP := (mem_primeWindow.mp hr).1
  obtain ⟨hn,hnN,hprod⟩ := source_quotient hN he (hd _ hxd) hpP hqP hrP hle hell hdv
  have hpos : 0 < cofactor (d,p,q,n) :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (hd _ hxd) hpP.pos) hqP.pos) hn
  have hcap : cofactor (d,p,q,n)*r ≤ N := hprod.trans_le (Nat.sub_le _ _)
  have hmask : Sifted (d*p*N) (cofactor (d,p,q,n)) q := by
    rw [← hprod] at hs
    exact (sifted_mul_iff _ _ _ _).mp hs |>.1
  have hl : lower lo (d,p,q,n) < r := by
    apply max_lt_iff.mpr
    exact ⟨by exact_mod_cast hqr, by dsimp at hlo ⊢; linarith⟩
  have hu : (r : ℝ) ≤ upper N hi (d,p,q,n) := by
    have hpR : (0 : ℝ) < cofactor (d,p,q,n) := by exact_mod_cast hpos
    exact le_min hhi.le ((le_div_iff₀ hpR).mpr (by
      rw [mul_comm]; exact_mod_cast hcap))
  apply mem_sigma.mpr
  refine ⟨(mem_labels _).mpr ⟨hxd,hp,hq,Nat.lt_succ_of_le hnN,hpq,hpre,hn,hmask,hl.le.trans hu⟩, ?_⟩
  apply mem_filter.mpr
  refine ⟨mem_filter.mpr ⟨mem_range.mpr ?_,hrP,hl,hu⟩, ?_⟩
  · exact Nat.lt_succ_of_le ((Nat.le_mul_of_pos_left r hpos).trans hcap)
  · change (N-cofactor (d,p,q,n)*r).Prime
    rw [hprod, Nat.sub_sub_self hle]
    exact hell

theorem test_transport (hd : ∀ d ∈ boxConvolutionSupport W, 0 < d)
    (hN : 4 ≤ N) (he : Even N) (test : (Σ _ : Label, ℕ) → ℝ)
    (ht : ∀ y, 0 ≤ test y) :
    (∑ x ∈ sources N W a f lo hi pre, test (encode N x)) ≤
      ∑ x ∈ (family N W a f lo hi pre hd).labels,
        ∑ r ∈ ((family N W a f lo hi pre hd).primes x).filter
          (fun r => (N-cofactor x*r).Prime), test ⟨x,r⟩ := by
  rw [← sum_image encode_injOn, ← sum_sigma]
  exact sum_le_sum_of_subset_of_nonneg (inclusion hd hN he) (fun y _ _ => ht y)

noncomputable def sourceMass (N : ℕ) (W : Fin i → Finset ℕ)
    (a f lo hi : ℕ → ℝ) (pre : ℕ → ℕ → ℕ → Prop) : ℝ :=
  ∑ d ∈ boxConvolutionSupport W, (convolutionCoeff W d : ℝ) *
    ∑ t ∈ (orderedTriples (primeWindow N (a d) (f d))).filter
      (fun t => pre d t.1 t.2.1 ∧ lo d ≤ (t.2.2 : ℝ) ∧ (t.2.2 : ℝ) < hi d),
        (sourceSieveCount N (d*t.1*t.2.1*t.2.2) (d*t.1*N) t.2.1 : ℝ)

theorem source_upper (hd : ∀ d ∈ boxConvolutionSupport W, 0 < d)
    (hN : 4 ≤ N) (he : Even N) :
    sourceMass N W a f lo hi pre ≤ (family N W a f lo hi pre hd).primeMass := by
  have h := test_transport (a := a) (f := f) (lo := lo) (hi := hi) (pre := pre) hd hN he (fun y => (convolutionCoeff W y.1.1 : ℝ))
    (fun _ => Nat.cast_nonneg _)
  simpa only [sources, sum_sigma, encode, sum_const, nsmul_eq_mul, sourceMass,
    sourceSieveCount, Int.cast_natCast, mul_sum, LabelledPhysical.Family.primeMass,
    family, card_sigma, Nat.cast_sum, mul_sum, mul_comm] using h

theorem cofactor_divisors (x : Label) : x.1 ∣ cofactor x ∧ x.2.1 ∣ cofactor x ∧
    x.2.2.1 ∣ cofactor x := by
  unfold cofactor
  exact ⟨dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _,
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _,
    dvd_mul_of_dvd_left (dvd_mul_left _ _) _⟩

theorem recover_n {x : Label} (hx : 0 < cofactor x) :
    cofactor x / (x.1*x.2.1*x.2.2.1) = x.2.2.2 := by
  have hb : 0 < x.1*x.2.1*x.2.2.1 := by
    change 0 < (x.1*x.2.1*x.2.2.1)*x.2.2.2 at hx
    exact Nat.pos_of_mul_pos_right hx
  exact Nat.mul_div_cancel_left _ hb

theorem fixedE_projection_injective {E : ℕ} (hE : 0 < E) :
    Set.InjOn (fun x : Label => (x.1,x.2.1,x.2.2.1)) {x | cofactor x = E} := by
  rintro ⟨d,p,q,n⟩ hx ⟨d',p',q',n'⟩ hy he
  have he' : d = d' ∧ p = p' ∧ q = q' := by simpa only [Prod.mk.injEq] using he
  rcases he' with ⟨hd,hp,hq⟩
  subst d'; subst p'; subst q'
  change cofactor (d,p,q,n) = E at hx
  change cofactor (d,p,q,n') = E at hy
  have hnx := recover_n (x := (d,p,q,n)) (by rw [hx]; exact hE)
  have hny := recover_n (x := (d,p,q,n')) (by rw [hy]; exact hE)
  rw [hx] at hnx
  rw [hy] at hny
  have : n = n' := hnx.symm.trans hny
  subst n'
  rfl

end Wu2008DoubleSieve.LowerTripleGrouped

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalLowerTripleGroupedActual

namespace Wu2008DoubleSieve.LowerTripleGrouped

open Finset

open scoped Classical

noncomputable def bands (a b c e f : ℝ) (j : Fin 6) : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ :=
  ![(b,c,b,c,c,f), (b,c,c,e,c,e), (a,b,a,b,e,f),
    (a,b,b,c,c,f), (a,b,c,f,c,f), (b,c,c,e,e,f)] j

noncomputable def actualBands (N : ℕ) (δ : ℝ) (P : SecondFunctionalParameters)
    (j : Fin 6) (d : ℕ) : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ :=
  bands (wuLocalCutoff N δ d P.S) (wuLocalCutoff N δ d P.kappa1)
    (wuLocalCutoff N δ d P.kappa2) (wuLocalCutoff N δ d P.kappa3)
    (wuLocalCutoff N δ d P.s) j

noncomputable def actualPre (N : ℕ) (δ : ℝ) (P : SecondFunctionalParameters)
    (j : Fin 6) (d p q : ℕ) : Prop :=
  (actualBands N δ P j d).1 ≤ (p : ℝ) ∧ (p : ℝ) < (actualBands N δ P j d).2.1 ∧
  (actualBands N δ P j d).2.2.1 ≤ (q : ℝ) ∧ (q : ℝ) < (actualBands N δ P j d).2.2.2.1

noncomputable def sourceFamily {i : ℕ} (N : ℕ) (δ Δ : ℝ) (V : Fin i → ℝ)
    (P : SecondFunctionalParameters) (j : Fin 6) : LabelledPhysical.Family Label N :=
  family N (convolutionWuWindows N Δ V) (fun d => wuLocalCutoff N δ d P.S)
    (fun d => wuLocalCutoff N δ d P.s) (fun d => (actualBands N δ P j d).2.2.2.2.1)
    (fun d => (actualBands N δ P j d).2.2.2.2.2) (actualPre N δ P j)
    (fun _ hd => boxConvolutionSupport_pos
      (fun _ _ hq => (mem_convolutionWuWindows.mp hq).1.pos) hd)

noncomputable def actualSourceMass {i : ℕ} (N : ℕ) (δ Δ : ℝ) (V : Fin i → ℝ)
    (P : SecondFunctionalParameters) (j : Fin 6) : ℝ :=
  sourceMass N (convolutionWuWindows N Δ V) (fun d => wuLocalCutoff N δ d P.S)
    (fun d => wuLocalCutoff N δ d P.s) (fun d => (actualBands N δ P j d).2.2.2.2.1)
    (fun d => (actualBands N δ P j d).2.2.2.2.2) (actualPre N δ P j)

structure PhysicalGeometry (N : ℕ) (η : ℝ) (L : LabelledPhysical.Family Label N)
    (x : Label) : Prop where
  positive : 0 < L.cofactor x
  le_N : L.cofactor x ≤ N
  power_lower : (N : ℝ)^η ≤ L.cofactor x
  power_upper : (L.cofactor x : ℝ) ≤ (N : ℝ)^(1-η)
  lower_two : 2 ≤ L.lower x
  lower_large : (N : ℝ)^η ≤ L.lower x
  feasible : L.lower x ≤ L.upper x
  physical : (L.cofactor x : ℝ) * L.upper x ≤ N

theorem source_geometry {k i N : ℕ} {δ Δ : ℝ} {V : Fin i → ℝ}
    (hN : 2 ≤ N) (hδ : 0 < δ) (hδhi : δ < 1/2)
    (hb : wuSourceBox k δ N i Δ V) (P : SecondFunctionalParameters)
    (hP : P.MotherAdmissible) (j : Fin 6) {x : Label}
    (hx : x ∈ (sourceFamily N δ Δ V P j).labels) :
    PhysicalGeometry N (wuLocalExponent k δ / 10) (sourceFamily N δ Δ V P j) x := by
  obtain ⟨hd,_,hq,_⟩ := (mem_labels x).mp hx
  have hlarge := HighNonunit.mother_window_lower hN hδ hδhi hb P hP hd hq
  have hg := (sourceFamily N δ Δ V P j).geometry x hx
  have hpos : 0 < cofactor x := hg.1
  have hqu : (x.2.2.1 : ℝ) ≤ (sourceFamily N δ Δ V P j).upper x :=
    (le_max_left _ _).trans hg.2.2.1
  have hcap : cofactor x * x.2.2.1 ≤ N := by
    exact_mod_cast (mul_le_mul_of_nonneg_left hqu (Nat.cast_nonneg (cofactor x))).trans hg.2.2.2
  have hle : cofactor x ≤ N :=
    (Nat.le_mul_of_pos_right _ hlarge.1.pos).trans hcap
  have hpow : (N : ℝ)^(wuLocalExponent k δ / 10) ≤ cofactor x :=
    hlarge.2.trans (by exact_mod_cast Nat.le_of_dvd hpos (cofactor_divisors x).2.2)
  exact ⟨hpos,hle,hpow,omega3_cofactor_power_gap (by omega) hlarge.2 hcap,
    hg.2.1,hlarge.2.trans (le_max_left _ _),hg.2.2.1,hg.2.2.2⟩

theorem source_mask {i N : ℕ} {δ Δ : ℝ} {V : Fin i → ℝ}
    (P : SecondFunctionalParameters) (j : Fin 6) {x : Label}
    (hx : x ∈ (sourceFamily N δ Δ V P j).labels) :
    0 < x.2.2.2 ∧ Sifted (x.1*x.2.1*N) (cofactor x) x.2.2.1 := by
  obtain ⟨_,_,_,_,_,_,hn,hs,_⟩ := (mem_labels x).mp hx
  exact ⟨hn,hs⟩

theorem gamma10_dictionary {k i N : ℕ} {δ Δ : ℝ} {V : Fin i → ℝ}
    (hN : 2 ≤ N) (hδ : 0 < δ) (hδhi : δ < 1/2)
    (hb : wuSourceBox k δ N i Δ V) (P : SecondFunctionalParameters)
    (hP : P.MotherAdmissible) :
    secondFunctionalMotherGammaSum P N δ (convolutionWuWindows N Δ V) 10 =
      actualSourceMass N δ Δ V P 0 := by
  rw [secondFunctionalMother_gamma10_weighted_ordered_source P hP hN hδ hδhi hb]
  simp [actualSourceMass, sourceMass, actualPre, actualBands, bands, and_assoc]

theorem gamma11_dictionary {k i N : ℕ} {δ Δ : ℝ} {V : Fin i → ℝ}
    (hN : 2 ≤ N) (hδ : 0 < δ) (hδhi : δ < 1/2)
    (hb : wuSourceBox k δ N i Δ V) (P : SecondFunctionalParameters)
    (hP : P.MotherAdmissible) :
    secondFunctionalMotherGammaSum P N δ (convolutionWuWindows N Δ V) 11 =
      actualSourceMass N δ Δ V P 1 := by
  rw [secondFunctionalMother_gamma11_weighted_ordered_source P hP hN hδ hδhi hb]
  simp [actualSourceMass, sourceMass, actualPre, actualBands, bands, and_assoc]

theorem gamma12_dictionary {k i N : ℕ} {δ Δ : ℝ} {V : Fin i → ℝ}
    (hN : 2 ≤ N) (hδ : 0 < δ) (hδhi : δ < 1/2)
    (hb : wuSourceBox k δ N i Δ V) (P : SecondFunctionalParameters)
    (hP : P.MotherAdmissible) :
    secondFunctionalMotherGammaSum P N δ (convolutionWuWindows N Δ V) 12 =
      actualSourceMass N δ Δ V P 2 := by
  rw [secondFunctionalMother_gamma12_weighted_ordered_source P hP hN hδ hδhi hb]
  simp [actualSourceMass, sourceMass, actualPre, actualBands, bands, and_assoc]

theorem gamma13_dictionary {k i N : ℕ} {δ Δ : ℝ} {V : Fin i → ℝ}
    (hN : 2 ≤ N) (hδ : 0 < δ) (hδhi : δ < 1/2)
    (hb : wuSourceBox k δ N i Δ V) (P : SecondFunctionalParameters)
    (hP : P.MotherAdmissible) :
    secondFunctionalMotherGammaSum P N δ (convolutionWuWindows N Δ V) 13 =
      actualSourceMass N δ Δ V P 3 := by
  rw [secondFunctionalMother_gamma13_weighted_ordered_source P hP hN hδ hδhi hb]
  simp [actualSourceMass, sourceMass, actualPre, actualBands, bands, and_assoc]

theorem gamma14_dictionary {k i N : ℕ} {δ Δ : ℝ} {V : Fin i → ℝ}
    (hN : 2 ≤ N) (hδ : 0 < δ) (hδhi : δ < 1/2)
    (hb : wuSourceBox k δ N i Δ V) (P : SecondFunctionalParameters)
    (hP : P.MotherAdmissible) :
    secondFunctionalMotherGammaSum P N δ (convolutionWuWindows N Δ V) 14 =
      actualSourceMass N δ Δ V P 4 := by
  rw [secondFunctionalMother_gamma14_weighted_ordered_source P hP hN hδ hδhi hb]
  simp [actualSourceMass, sourceMass, actualPre, actualBands, bands, and_assoc]

theorem gamma15_dictionary {k i N : ℕ} {δ Δ : ℝ} {V : Fin i → ℝ}
    (hN : 2 ≤ N) (hδ : 0 < δ) (hδhi : δ < 1/2)
    (hb : wuSourceBox k δ N i Δ V) (P : SecondFunctionalParameters)
    (hP : P.MotherAdmissible) :
    secondFunctionalMotherGammaSum P N δ (convolutionWuWindows N Δ V) 15 =
      actualSourceMass N δ Δ V P 5 := by
  rw [secondFunctionalMother_gamma15_weighted_ordered_source P hP hN hδ hδhi hb]
  simp [actualSourceMass, sourceMass, actualPre, actualBands, bands, and_assoc]

theorem actual_source_upper {i N : ℕ} {δ Δ : ℝ} {V : Fin i → ℝ}
    (hN : 4 ≤ N) (he : Even N) (P : SecondFunctionalParameters) (j : Fin 6) :
    actualSourceMass N δ Δ V P j ≤ (sourceFamily N δ Δ V P j).primeMass :=
  source_upper _ hN he

theorem gamma10_source_upper {k i N : ℕ} {δ Δ : ℝ} {V : Fin i → ℝ}
    (hN : 4 ≤ N) (he : Even N) (hδ : 0 < δ) (hδhi : δ < 1/2)
    (hb : wuSourceBox k δ N i Δ V) (P : SecondFunctionalParameters)
    (hP : P.MotherAdmissible) :
    secondFunctionalMotherGammaSum P N δ (convolutionWuWindows N Δ V) 10 ≤
      (sourceFamily N δ Δ V P 0).primeMass := by
  rw [gamma10_dictionary (by omega) hδ hδhi hb P hP]
  exact actual_source_upper hN he P 0

theorem gamma11_source_upper {k i N : ℕ} {δ Δ : ℝ} {V : Fin i → ℝ}
    (hN : 4 ≤ N) (he : Even N) (hδ : 0 < δ) (hδhi : δ < 1/2)
    (hb : wuSourceBox k δ N i Δ V) (P : SecondFunctionalParameters)
    (hP : P.MotherAdmissible) :
    secondFunctionalMotherGammaSum P N δ (convolutionWuWindows N Δ V) 11 ≤
      (sourceFamily N δ Δ V P 1).primeMass := by
  rw [gamma11_dictionary (by omega) hδ hδhi hb P hP]
  exact actual_source_upper hN he P 1

theorem gamma12_source_upper {k i N : ℕ} {δ Δ : ℝ} {V : Fin i → ℝ}
    (hN : 4 ≤ N) (he : Even N) (hδ : 0 < δ) (hδhi : δ < 1/2)
    (hb : wuSourceBox k δ N i Δ V) (P : SecondFunctionalParameters)
    (hP : P.MotherAdmissible) :
    secondFunctionalMotherGammaSum P N δ (convolutionWuWindows N Δ V) 12 ≤
      (sourceFamily N δ Δ V P 2).primeMass := by
  rw [gamma12_dictionary (by omega) hδ hδhi hb P hP]
  exact actual_source_upper hN he P 2

theorem gamma13_source_upper {k i N : ℕ} {δ Δ : ℝ} {V : Fin i → ℝ}
    (hN : 4 ≤ N) (he : Even N) (hδ : 0 < δ) (hδhi : δ < 1/2)
    (hb : wuSourceBox k δ N i Δ V) (P : SecondFunctionalParameters)
    (hP : P.MotherAdmissible) :
    secondFunctionalMotherGammaSum P N δ (convolutionWuWindows N Δ V) 13 ≤
      (sourceFamily N δ Δ V P 3).primeMass := by
  rw [gamma13_dictionary (by omega) hδ hδhi hb P hP]
  exact actual_source_upper hN he P 3

theorem gamma14_source_upper {k i N : ℕ} {δ Δ : ℝ} {V : Fin i → ℝ}
    (hN : 4 ≤ N) (he : Even N) (hδ : 0 < δ) (hδhi : δ < 1/2)
    (hb : wuSourceBox k δ N i Δ V) (P : SecondFunctionalParameters)
    (hP : P.MotherAdmissible) :
    secondFunctionalMotherGammaSum P N δ (convolutionWuWindows N Δ V) 14 ≤
      (sourceFamily N δ Δ V P 4).primeMass := by
  rw [gamma14_dictionary (by omega) hδ hδhi hb P hP]
  exact actual_source_upper hN he P 4

theorem gamma15_source_upper {k i N : ℕ} {δ Δ : ℝ} {V : Fin i → ℝ}
    (hN : 4 ≤ N) (he : Even N) (hδ : 0 < δ) (hδhi : δ < 1/2)
    (hb : wuSourceBox k δ N i Δ V) (P : SecondFunctionalParameters)
    (hP : P.MotherAdmissible) :
    secondFunctionalMotherGammaSum P N δ (convolutionWuWindows N Δ V) 15 ≤
      (sourceFamily N δ Δ V P 5).primeMass := by
  rw [gamma15_dictionary (by omega) hδ hδhi hb P hP]
  exact actual_source_upper hN he P 5

end Wu2008DoubleSieve.LowerTripleGrouped

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalLowerTripleFixedOutput

open scoped BigOperators Classical

namespace Wu2008DoubleSieve.LowerTripleGroupedOutput

open Finset LowerTripleGrouped

def selected (a : Σ _ : Label, ℕ) : Fin 3 → ℕ := ![a.1.2.1, a.1.2.2.1, a.2]

noncomputable def outputFibre {i : ℕ} (N : ℕ) (δ Δ : ℝ) (V : Fin i → ℝ)
    (P : SecondFunctionalParameters) (j : Fin 6) (x : Label) : Finset ℕ :=
  ((sourceFamily N δ Δ V P j).primes x).filter (fun r => (N-cofactor x*r).Prime)

theorem label_prime_data {k i N : ℕ} {δ Δ : ℝ} {V : Fin i → ℝ}
    (hN : 2 ≤ N) (hδ : 0 < δ) (hδhi : δ < 1/2)
    (hb : wuSourceBox k δ N i Δ V) (P : SecondFunctionalParameters)
    (hP : P.MotherAdmissible) (j : Fin 6) {x : Label}
    (hx : x ∈ (sourceFamily N δ Δ V P j).labels) :
    (x.2.1.Prime ∧ (N : ℝ)^(wuLocalExponent k δ / 10) ≤ (x.2.1 : ℝ)) ∧
    (x.2.2.1.Prime ∧ (N : ℝ)^(wuLocalExponent k δ / 10) ≤ (x.2.2.1 : ℝ)) := by
  obtain ⟨hd,hp,hq,_⟩ := (mem_labels x).mp hx
  exact ⟨HighNonunit.mother_window_lower hN hδ hδhi hb P hP hd hp,
    HighNonunit.mother_window_lower hN hδ hδhi hb P hP hd hq⟩

theorem actual_fixed_output {k i N : ℕ} {δ Δ : ℝ} {V : Fin i → ℝ}
    (hN : 2 ≤ N) (hδ : 0 < δ) (hδhi : δ < 1/2)
    (hb : wuSourceBox k δ N i Δ V) (P : SecondFunctionalParameters)
    (hP : P.MotherAdmissible) (j : Fin 6)
    (hW : ∀ s q, q ∈ convolutionWuWindows N Δ V s →
      q.Prime ∧ (N : ℝ)^(wuLocalExponent k δ / 10) ≤ (q : ℝ)) (ell : ℕ) :
    (∑ x ∈ (sourceFamily N δ Δ V P j).labels,
      (convolutionCoeff (convolutionWuWindows N Δ V) x.1 : ℝ) *
        ((outputFibre N δ Δ V P j x).filter (fun r => N-cofactor x*r = ell)).card) ≤
      (max 1 (1/(wuLocalExponent k δ / 10)))^(k+3) := by
  let L := sourceFamily N δ Δ V P j
  let S := L.labels.sigma fun x =>
    (outputFibre N δ Δ V P j x).filter (fun r => N-cofactor x*r = ell)
  have data (a : Σ _ : Label, ℕ) (ha : a ∈ S) :
      a.1 ∈ L.labels ∧ a.2.Prime ∧
      (N : ℝ)^(wuLocalExponent k δ / 10) ≤ (a.2 : ℝ) ∧
      cofactor a.1*a.2 = N-ell := by
    obtain ⟨hx,hr,he⟩ := mem_sigma.mp ha |>.imp_right mem_filter.mp
    have hp := (mem_filter.mp hr).1
    obtain ⟨_,hpr,hlo,_⟩ := mem_filter.mp hp
    have hg := source_geometry hN hδ hδhi hb P hP j hx
    have hcap := L.output_le hx hp
    refine ⟨hx,hpr,hg.lower_large.trans hlo.le,?_⟩
    change cofactor a.1*a.2 ≤ N at hcap
    omega
  have heq : (∑ a ∈ S, (convolutionCoeff (convolutionWuWindows N Δ V) a.1.1 : ℝ)) =
      ∑ x ∈ L.labels, (convolutionCoeff (convolutionWuWindows N Δ V) x.1 : ℝ) *
        ((outputFibre N δ Δ V P j x).filter (fun r => N-cofactor x*r = ell)).card := by
    simp only [S, sum_sigma, sum_const, nsmul_eq_mul, mul_comm]
  rw [← heq]
  by_cases hs : S.Nonempty
  · obtain ⟨a,ha⟩ := hs
    have da := data a ha
    have ga := source_geometry hN hδ hδhi hb P hP j da.1
    have hepos : 0 < N-ell := da.2.2.2 ▸ Nat.mul_pos ga.positive da.2.1.pos
    apply HighNonunit.weighted_labels_le (convolutionWuWindows N Δ V) S
      (fun a => a.1.1) selected hb.1 (by omega) hepos (Nat.sub_le N ell)
      (div_pos (wuLocalExponent_pos k hδ hδhi) (by norm_num)) hW
    · intro a ha
      rw [← (data a ha).2.2.2]
      exact (cofactor_divisors a.1).1.trans (dvd_mul_right _ _)
    · intro a ha s
      have da := data a ha
      have gp := label_prime_data hN hδ hδhi hb P hP j da.1
      have dp : a.1.2.1 ∣ N-ell := by
        rw [← da.2.2.2]
        exact (cofactor_divisors a.1).2.1.trans (dvd_mul_right _ _)
      have dq : a.1.2.2.1 ∣ N-ell := by
        rw [← da.2.2.2]
        exact (cofactor_divisors a.1).2.2.trans (dvd_mul_right _ _)
      have dr : a.2 ∣ N-ell := by rw [← da.2.2.2]; exact dvd_mul_left _ _
      refine Fin.cases ?_ (fun t => Fin.cases ?_ (fun u => Fin.cases ?_ (fun z => Fin.elim0 z) u) t) s
      · exact ⟨gp.1.1,dp,gp.1.2⟩
      · exact ⟨gp.2.1,dq,gp.2.2⟩
      · exact ⟨da.2.1,dr,da.2.2.1⟩
    · intro a ha b hb' hd ht
      have da := data a ha
      have db := data b hb'
      have hp : a.1.2.1 = b.1.2.1 := congr_fun ht 0
      have hq : a.1.2.2.1 = b.1.2.2.1 := congr_fun ht 1
      have hr : a.2 = b.2 := congr_fun ht 2
      have hE : cofactor a.1 = cofactor b.1 := by
        apply Nat.eq_of_mul_eq_mul_right da.2.1.pos
        exact da.2.2.2.trans (by simpa only [← hr] using db.2.2.2.symm)
      have gx := source_geometry hN hδ hδhi hb P hP j da.1
      have hx : a.1 = b.1 := fixedE_projection_injective gx.positive rfl hE.symm
        (by simp only [hd,hp,hq])
      exact Sigma.ext hx (heq_of_eq hr)
  · rw [not_nonempty_iff_eq_empty.mp hs, sum_empty]
    positivity

theorem source_output_multiplicity (k : ℕ) {δ : ℝ} (hδ : 0 < δ) (hδhi : δ < 1/2) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
      ∀ P : SecondFunctionalParameters, P.MotherAdmissible → ∀ j : Fin 6, ∀ ell : ℕ,
      (∑ x ∈ (sourceFamily N δ Δ V P j).labels,
        (convolutionCoeff (convolutionWuWindows N Δ V) x.1 : ℝ) *
          ((outputFibre N δ Δ V P j x).filter (fun r => N-cofactor x*r = ell)).card) ≤
        (max 1 (1/(wuLocalExponent k δ / 10)))^(k+3) := by
  obtain ⟨T,hT,hw⟩ := omega3_source_window_lower k hδ hδhi
  refine ⟨T,hT,?_⟩
  intro N hN i Δ V hb P hP j ell
  apply actual_fixed_output (by omega) hδ hδhi hb P hP j _ ell
  intro s q hq
  have h := hw N hN i Δ V hb s q hq
  exact ⟨h.1,h.2.2⟩

end Wu2008DoubleSieve.LowerTripleGroupedOutput

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalLowerTripleSieveSmall

open scoped BigOperators Classical

namespace Wu2008DoubleSieve.LowerTripleGroupedOutput

open Finset LowerTripleGrouped

noncomputable def closedSmall {i : ℕ} (N : ℕ) (δ Δ : ℝ) (V : Fin i → ℝ)
    (P : SecondFunctionalParameters) (j : Fin 6) (Z : ℝ) : ℝ :=
  ∑ x ∈ (sourceFamily N δ Δ V P j).labels,
    (convolutionCoeff (convolutionWuWindows N Δ V) x.1 : ℝ) *
      ((outputFibre N δ Δ V P j x).filter
        (fun r => ((N-cofactor x*r : ℕ) : ℝ) ≤ Z)).card

theorem small_card_disintegration {i : ℕ} (N Z : ℕ) (δ Δ : ℝ) (V : Fin i → ℝ)
    (P : SecondFunctionalParameters) (j : Fin 6) (x : Label) :
    (∑ ell ∈ Icc 1 Z, ((outputFibre N δ Δ V P j x).filter
      (fun r => N-cofactor x*r = ell)).card) =
      ((outputFibre N δ Δ V P j x).filter (fun r => N-cofactor x*r ≤ Z)).card := by
  rw [sum_card_fiberwise_eq_card_filter]
  congr 1
  ext r
  simp only [mem_filter, mem_Icc]
  constructor
  · exact fun h => ⟨h.1,h.2.2⟩
  · intro h
    have hp : (N-cofactor x*r).Prime := (mem_filter.mp h.1).2
    exact ⟨h.1,hp.pos,h.2⟩

theorem closedSmall_disintegration {i : ℕ} (N : ℕ) (δ Δ : ℝ) (V : Fin i → ℝ)
    (P : SecondFunctionalParameters) (j : Fin 6) {Z : ℝ} (hZ : 0 ≤ Z) :
    closedSmall N δ Δ V P j Z =
      ∑ ell ∈ Icc 1 ⌊Z⌋₊, ∑ x ∈ (sourceFamily N δ Δ V P j).labels,
        (convolutionCoeff (convolutionWuWindows N Δ V) x.1 : ℝ) *
          ((outputFibre N δ Δ V P j x).filter (fun r => N-cofactor x*r = ell)).card := by
  rw [sum_comm]
  unfold closedSmall
  apply sum_congr rfl
  intro x _
  rw [← mul_sum, ← Nat.cast_sum, small_card_disintegration]
  simp only [Nat.le_floor_iff hZ]

theorem closedSmall_le_of_output_bound {i N : ℕ} {δ Δ C Z : ℝ} (V : Fin i → ℝ)
    (P : SecondFunctionalParameters) (j : Fin 6) (hZ : 0 ≤ Z) (hC : 0 ≤ C)
    (h : ∀ ell, (∑ x ∈ (sourceFamily N δ Δ V P j).labels,
      (convolutionCoeff (convolutionWuWindows N Δ V) x.1 : ℝ) *
        ((outputFibre N δ Δ V P j x).filter (fun r => N-cofactor x*r = ell)).card) ≤ C) :
    closedSmall N δ Δ V P j Z ≤ C*Z := by
  rw [closedSmall_disintegration N δ Δ V P j hZ]
  calc
    _ ≤ ∑ _ell ∈ Icc 1 ⌊Z⌋₊, C := sum_le_sum (fun ell _ => h ell)
    _ = C*(⌊Z⌋₊ : ℝ) := by simp [mul_comm]
    _ ≤ C*Z := mul_le_mul_of_nonneg_left (Nat.floor_le hZ) hC

theorem source_small_le_closed {i : ℕ} (N : ℕ) (δ Δ : ℝ) (V : Fin i → ℝ)
    (P : SecondFunctionalParameters) (j : Fin 6) (Z : ℝ) :
    (sourceFamily N δ Δ V P j).small Z ≤ closedSmall N δ Δ V P j Z := by
  apply sum_le_sum
  intro x _
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro r hr
  obtain ⟨hr,hprime,hlt⟩ := mem_filter.mp hr
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨hr,hprime⟩,hlt.le⟩

theorem source_all_small (k : ℕ) {δ : ℝ} (hδ : 0 < δ) (hδhi : δ < 1/2) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
      ∀ P : SecondFunctionalParameters, P.MotherAdmissible →
      let H := max 1 (1/(wuLocalExponent k δ / 10))
      (∀ j : Fin 6,
        (∀ ell, (∑ x ∈ (sourceFamily N δ Δ V P j).labels,
          (convolutionCoeff (convolutionWuWindows N Δ V) x.1 : ℝ) *
            ((outputFibre N δ Δ V P j x).filter (fun r => N-cofactor x*r = ell)).card) ≤ H^(k+3)) ∧
        (∀ Z : ℝ, 0 ≤ Z → closedSmall N δ Δ V P j Z ≤ H^(k+3)*Z) ∧
        (∀ Z : ℝ, 0 ≤ Z → (sourceFamily N δ Δ V P j).small Z ≤ H^(k+3)*Z)) ∧
      (∀ Z : ℝ, 0 ≤ Z → (∑ j : Fin 6, closedSmall N δ Δ V P j Z) ≤ 6*H^(k+3)*Z) ∧
      (∀ Z : ℝ, 0 ≤ Z → (∑ j : Fin 6, (sourceFamily N δ Δ V P j).small Z) ≤ 6*H^(k+3)*Z) := by
  obtain ⟨T,hT,hm⟩ := source_output_multiplicity k hδ hδhi
  refine ⟨T,hT,?_⟩
  intro N hN i Δ V hb P hP
  let H := max 1 (1/(wuLocalExponent k δ / 10))
  have hf (j : Fin 6) := hm N hN i Δ V hb P hP j
  have hc (j : Fin 6) (Z : ℝ) (hZ : 0 ≤ Z) :
      closedSmall N δ Δ V P j Z ≤ H^(k+3)*Z :=
    closedSmall_le_of_output_bound V P j hZ (by dsimp [H]; positivity) (hf j)
  have hs (j : Fin 6) (Z : ℝ) (hZ : 0 ≤ Z) :
      (sourceFamily N δ Δ V P j).small Z ≤ H^(k+3)*Z :=
    (source_small_le_closed N δ Δ V P j Z).trans (hc j Z hZ)
  refine ⟨fun j => ⟨hf j,hc j,hs j⟩, ?_, ?_⟩
  · intro Z hZ
    calc
      _ ≤ ∑ _j : Fin 6, H^(k+3)*Z := sum_le_sum (fun j _ => hc j Z hZ)
      _ = _ := by simp [H]; ring
  · intro Z hZ
    calc
      _ ≤ ∑ _j : Fin 6, H^(k+3)*Z := sum_le_sum (fun j _ => hs j Z hZ)
      _ = _ := by simp [H]; ring

end Wu2008DoubleSieve.LowerTripleGroupedOutput

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalLowerTripleContinuousKernel

namespace Wu2008DoubleSieve.LowerTripleContinuous

open Set MeasureTheory

open scoped BigOperators

abbrev Point := Fin 3 → ℝ

def CompactParameters (a b c e f : ℝ) : Prop :=
  1 / 10 ≤ a ∧ a ≤ b ∧ b ≤ c ∧ c ≤ e ∧ e ≤ f ∧ f ≤ 1 / 2

noncomputable def D (a b c e f : ℝ) (j : Fin 6) : Set Point :=
  let v := LowerTripleGrouped.bands a b c e f j
  {t | v.1 ≤ t 0 ∧ t 0 ≤ v.2.1 ∧ v.2.2.1 ≤ t 1 ∧ t 1 ≤ v.2.2.2.1 ∧
    v.2.2.2.2.1 ≤ t 2 ∧ t 2 ≤ v.2.2.2.2.2 ∧ t 0 ≤ t 1 ∧ t 1 ≤ t 2}

noncomputable abbrev G (phi : ℝ) : Point → ℝ := HighNonunitLegal.G 1 phi

theorem D_closed (a b c e f : ℝ) (j : Fin 6) : IsClosed (D a b c e f j) := by
  unfold D
  simp only [ofPred_and]
  repeat' apply IsClosed.inter
  all_goals apply isClosed_le <;> fun_prop

theorem D_measurable (a b c e f : ℝ) (j : Fin 6) : MeasurableSet (D a b c e f j) :=
  (D_closed a b c e f j).measurableSet

theorem bands_outer_bounds {a b c e f : ℝ} (hp : CompactParameters a b c e f)
    (j : Fin 6) : a ≤ (LowerTripleGrouped.bands a b c e f j).1 ∧
      (LowerTripleGrouped.bands a b c e f j).2.2.2.2.2 ≤ f := by
  rcases hp with ⟨ha, hab, hbc, hce, hef, hf⟩
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_
    (Fin.cases ?_ (Fin.cases ?_ (fun i => Fin.elim0 i)))))) j
  all_goals simp only [LowerTripleGrouped.bands, Matrix.cons_val_zero, Matrix.cons_val_succ]
  all_goals constructor <;> linarith

theorem D_subset_cube {a b c e f : ℝ} (hp : CompactParameters a b c e f)
    (j : Fin 6) : D a b c e f j ⊆ continuousCube 3 := by
  intro t ht
  obtain ⟨hlo, hhi⟩ := bands_outer_bounds hp j
  rcases hp with ⟨ha, hab, hbc, hce, hef, hf⟩
  rcases ht with ⟨h0, h1, h2, h3, h4, h5, h01, h12⟩
  simp only [continuousCube, mem_pi, mem_univ, forall_const, Fin.forall_fin_succ,
    Fin.forall_fin_zero, and_true, mem_Icc]
  change ((1 / 10 : ℝ) ≤ t 0 ∧ t 0 ≤ 1 / 2) ∧
    ((1 / 10 : ℝ) ≤ t 1 ∧ t 1 ≤ 1 / 2) ∧
    ((1 / 10 : ℝ) ≤ t 2 ∧ t 2 ≤ 1 / 2)
  exact ⟨⟨by linarith, by linarith⟩,
    ⟨by linarith, by linarith⟩,
    ⟨by linarith, by linarith⟩⟩

theorem sum_literal (t : Point) : (∑ i, t i) = t 0 + t 1 + t 2 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  change t 0 + (t 1 + t 2) = _
  ring

theorem cube_legal {phi : ℝ} (hphi : 2 ≤ phi) :
    continuousCube 3 ⊆ HighNonunitLegal.legal 1 phi := by
  intro t ht
  have h0 := (ht 0 (mem_univ _)).2
  have h1 := (ht 1 (mem_univ _)).2
  have h2 := (ht 2 (mem_univ _)).2
  change (∑ i, t i) + t 1 ≤ phi
  rw [sum_literal]
  linarith

theorem G_cube_literal {phi : ℝ} (hphi : 2 ≤ phi) {t : Point}
    (ht : t ∈ continuousCube 3) :
    G phi t = LiLiuPrereqBuchstab.buchstab ((phi - (t 0 + t 1 + t 2)) / t 1) / t 1 := by
  change HighNonunitLegal.G (1 : Fin 3) phi t = _
  rw [HighNonunitLegal.G_of_legal (cube_legal hphi ht), sum_literal]

noncomputable def K (a b c e f : ℝ) (j : Fin 6) (phi : ℝ) : ℝ :=
  ∫ t in D a b c e f j, G phi t * continuousDensity t

theorem K_integrable {a b c e f : ℝ} (hp : CompactParameters a b c e f)
    (j : Fin 6) (phi : ℝ) :
    IntegrableOn (fun t => G phi t * continuousDensity t) (D a b c e f j) :=
  HighNonunitLegal.weighted_integrable_on 1 phi (D_subset_cube hp j)

theorem K_bounds {a b c e f : ℝ} (hp : CompactParameters a b c e f)
    (j : Fin 6) (phi : ℝ) :
    0 ≤ K a b c e f j phi ∧ K a b c e f j phi ≤ 10 * (4 : ℝ) ^ 3 :=
  HighNonunitLegal.integral_bounds 1 phi (D_measurable a b c e f j) (D_subset_cube hp j)

theorem mother_compact_parameters (p : SecondFunctionalParameters)
    (hp : p.MotherAdmissible) (hs : 2 ≤ p.s) :
    CompactParameters (1/p.S) (1/p.kappa1) (1/p.kappa2) (1/p.kappa3) (1/p.s) := by
  have hs0 : 0 < p.s := lt_of_lt_of_le zero_lt_one hp.one_le_s
  have he : 0 < p.kappa3 := hs0.trans_le hp.s_le_kappa3
  have hc : 0 < p.kappa2 := he.trans hp.kappa3_lt_kappa2
  have hb : 0 < p.kappa1 := hc.trans hp.kappa2_lt_kappa1
  have ha : 0 < p.S := hb.trans_le hp.kappa1_le_S
  exact ⟨one_div_le_one_div_of_le ha hp.S_le_ten,
    one_div_le_one_div_of_le hb hp.kappa1_le_S,
    one_div_le_one_div_of_le hc hp.kappa2_lt_kappa1.le,
    one_div_le_one_div_of_le he hp.kappa3_lt_kappa2.le,
    one_div_le_one_div_of_le hs0 hp.s_le_kappa3,
    one_div_le_one_div_of_le (by norm_num) hs⟩

theorem D_six_literal (a b c e f : ℝ) :
    D a b c e f 0 = {t | b ≤ t 0 ∧ t 0 ≤ c ∧ b ≤ t 1 ∧ t 1 ≤ c ∧
      c ≤ t 2 ∧ t 2 ≤ f ∧ t 0 ≤ t 1 ∧ t 1 ≤ t 2} ∧
    D a b c e f 1 = {t | b ≤ t 0 ∧ t 0 ≤ c ∧ c ≤ t 1 ∧ t 1 ≤ e ∧
      c ≤ t 2 ∧ t 2 ≤ e ∧ t 0 ≤ t 1 ∧ t 1 ≤ t 2} ∧
    D a b c e f 2 = {t | a ≤ t 0 ∧ t 0 ≤ b ∧ a ≤ t 1 ∧ t 1 ≤ b ∧
      e ≤ t 2 ∧ t 2 ≤ f ∧ t 0 ≤ t 1 ∧ t 1 ≤ t 2} ∧
    D a b c e f 3 = {t | a ≤ t 0 ∧ t 0 ≤ b ∧ b ≤ t 1 ∧ t 1 ≤ c ∧
      c ≤ t 2 ∧ t 2 ≤ f ∧ t 0 ≤ t 1 ∧ t 1 ≤ t 2} ∧
    D a b c e f 4 = {t | a ≤ t 0 ∧ t 0 ≤ b ∧ c ≤ t 1 ∧ t 1 ≤ f ∧
      c ≤ t 2 ∧ t 2 ≤ f ∧ t 0 ≤ t 1 ∧ t 1 ≤ t 2} ∧
    D a b c e f 5 = {t | b ≤ t 0 ∧ t 0 ≤ c ∧ c ≤ t 1 ∧ t 1 ≤ e ∧
      e ≤ t 2 ∧ t 2 ≤ f ∧ t 0 ≤ t 1 ∧ t 1 ≤ t 2} :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

end Wu2008DoubleSieve.LowerTripleContinuous

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalLowerTripleFixedCofactor

open scoped BigOperators Classical

namespace Wu2008DoubleSieve.LowerTripleGrouped

open Finset

def fixedCofactorSelected (x : Label) : Fin 2 → ℕ :=
  Fin.cases x.2.1 (fun _ => x.2.2.1)

theorem source_weight_one_le {i N : ℕ} {δ Δ : ℝ} {V : Fin i → ℝ}
    (p : SecondFunctionalParameters) (j : Fin 6) {x : Label}
    (hx : x ∈ (sourceFamily N δ Δ V p j).labels) :
    1 ≤ (sourceFamily N δ Δ V p j).weight x := by
  have hd := (mem_labels x).mp hx |>.1
  change (1 : ℝ) ≤ (convolutionCoeff (convolutionWuWindows N Δ V) x.1 : ℝ)
  exact_mod_cast mem_boxConvolutionSupport.mp hd

theorem source_fixed_cofactor_bound {k i N : ℕ} {δ Δ : ℝ} {V : Fin i → ℝ}
    (hN : 2 ≤ N) (hδ : 0 < δ) (hδhi : δ < 1/2)
    (hb : wuSourceBox k δ N i Δ V) (p : SecondFunctionalParameters)
    (hp : p.MotherAdmissible) (j : Fin 6)
    (hW : ∀ t q, q ∈ convolutionWuWindows N Δ V t →
      q.Prime ∧ (N : ℝ)^(wuLocalExponent k δ / 10) ≤ (q : ℝ)) (E : ℕ) :
    (∑ x ∈ (sourceFamily N δ Δ V p j).layerFibre E,
      (sourceFamily N δ Δ V p j).weight x) ≤
      (max 1 (1/(wuLocalExponent k δ / 10)))^(k+2) := by
  let S := (sourceFamily N δ Δ V p j).layerFibre E
  by_cases hs : S.Nonempty
  · obtain ⟨x,hx⟩ := hs
    have hg := source_geometry hN hδ hδhi hb p hp j (mem_filter.mp hx).1
    have he : cofactor x = E := (mem_filter.mp hx).2
    have hE : 0 < E := he ▸ hg.positive
    change (∑ x ∈ S, (convolutionCoeff (convolutionWuWindows N Δ V) x.1 : ℝ)) ≤ _
    apply HighNonunit.weighted_labels_le _ S (fun x => x.1) fixedCofactorSelected
      hb.1 (by omega) hE (he ▸ hg.le_N)
      (div_pos (wuLocalExponent_pos k hδ hδhi) (by norm_num)) hW
    · intro a ha
      rw [← (show cofactor a = E from (mem_filter.mp ha).2)]
      exact (cofactor_divisors a).1
    · intro a ha t
      have ham := (mem_filter.mp ha).1
      have hae : cofactor a = E := (mem_filter.mp ha).2
      obtain ⟨hd,hp',hq',_⟩ := (mem_labels a).mp ham
      have hpl := HighNonunit.mother_window_lower hN hδ hδhi hb p hp hd hp'
      have hql := HighNonunit.mother_window_lower hN hδ hδhi hb p hp hd hq'
      have hpd : a.2.1 ∣ E := hae ▸ (cofactor_divisors a).2.1
      have hqd : a.2.2.1 ∣ E := hae ▸ (cofactor_divisors a).2.2
      refine Fin.cases ?_ (fun t => ?_) t
      · exact ⟨hpl.1,hpd,hpl.2⟩
      · exact ⟨hql.1,hqd,hql.2⟩
    · intro a ha b hb' hd ht
      apply fixedE_projection_injective hE (mem_filter.mp ha).2 (mem_filter.mp hb').2
      have hp' : a.2.1 = b.2.1 := congr_fun ht 0
      have hq' : a.2.2.1 = b.2.2.1 := congr_fun ht 1
      exact Prod.ext hd (Prod.ext hp' hq')
  · change (∑ x ∈ S, _) ≤ _
    rw [not_nonempty_iff_eq_empty.mp hs, sum_empty]
    positivity

theorem source_fixed_cofactor_uniform (k : ℕ) {δ : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1/2) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
      ∀ p : SecondFunctionalParameters, p.MotherAdmissible → ∀ j : Fin 6, ∀ E : ℕ,
      (∑ x ∈ (sourceFamily N δ Δ V p j).layerFibre E,
        (sourceFamily N δ Δ V p j).weight x) ≤
        (max 1 (1/(wuLocalExponent k δ / 10)))^(k+2) := by
  obtain ⟨T,hT,hw⟩ := omega3_source_window_lower k hδ hδhi
  refine ⟨T,hT,?_⟩
  intro N hN i Δ V hb p hp j E
  apply source_fixed_cofactor_bound (by omega) hδ hδhi hb p hp j _ E
  intro t q hq
  have h := hw N hN i Δ V hb t q hq
  exact ⟨h.1,h.2.2⟩

end Wu2008DoubleSieve.LowerTripleGrouped

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalLowerTripleErrorInputs

namespace Wu2008DoubleSieve.LowerTripleGrouped

open Finset Real

open scoped Classical

theorem source_relative_rough {k i N : ℕ} {δ Δ : ℝ} {V : Fin i → ℝ}
    (hN : 2 ≤ N) (hδ : 0 < δ) (hδhi : δ < 1/2)
    (hb : wuSourceBox k δ N i Δ V) (p : SecondFunctionalParameters)
    (hp : p.MotherAdmissible) (j : Fin 6)
    (hW : ∀ a q, q ∈ convolutionWuWindows N Δ V a →
      q.Prime ∧ (N : ℝ)^(wuLocalExponent k δ / 10) ≤ (q : ℝ))
    {x : Label} (hx : x ∈ (sourceFamily N δ Δ V p j).labels) :
    ∀ r, r.Prime → r ∣ cofactor x → r.Coprime N →
      (N : ℝ)^(wuLocalExponent k δ / 10) ≤ (r : ℝ) := by
  obtain ⟨hd,hp',hq',_⟩ := (mem_labels x).mp hx
  have hpl := HighNonunit.mother_window_lower hN hδ hδhi hb p hp hd hp'
  have hql := HighNonunit.mother_window_lower hN hδ hδhi hb p hp hd hq'
  apply RelativeRoughness.of_sifted (source_mask p j hx).2 hql.2
  intro r hr hrd hc
  rcases hr.dvd_mul.mp hrd with hdp | hNr
  · rcases hr.dvd_mul.mp hdp with hdv | hpv
    · exact omega3_support_prime_lower _ hW hd hr hdv
    · have he : r = x.2.1 := ((Nat.dvd_prime hpl.1).mp hpv).resolve_left hr.ne_one
      simpa only [he] using hpl.2
  · exact (hr.coprime_iff_not_dvd.mp hc hNr).elim

theorem source_error_inputs (k : ℕ) {δ : ℝ} (hδ : 0 < δ) (hδhi : δ < 1/2) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
      ∀ p : SecondFunctionalParameters, p.MotherAdmissible →
      let η := wuLocalExponent k δ / 10
      let H := max 1 (1/η)
      (∀ j : Fin 6,
        let L := sourceFamily N δ Δ V p j
        (∀ x ∈ L.labels, ∀ q, q.Prime → q ∣ L.cofactor x → q.Coprime N →
          (N : ℝ)^η ≤ (q : ℝ)) ∧
        (∀ e, (∑ x ∈ L.labels.filter (fun x => L.cofactor x = e), L.weight x) ≤ H^(k+2))) ∧
      (∀ Z : ℝ, 0 ≤ Z →
        (∑ j : Fin 6, LowerTripleGroupedOutput.closedSmall N δ Δ V p j Z) ≤ 6*H^(k+3)*Z) := by
  obtain ⟨T0,hT0,hm⟩ := source_fixed_cofactor_uniform k hδ hδhi
  obtain ⟨T1,_,hs⟩ := LowerTripleGroupedOutput.source_all_small k hδ hδhi
  obtain ⟨T2,_,hw⟩ := omega3_source_window_lower k hδ hδhi
  refine ⟨max T0 (max T1 T2),hT0.trans (le_max_left _ _),?_⟩
  intro N hN i Δ V hb p hp
  have h0 := (le_max_left T0 (max T1 T2)).trans hN
  have h1 := (le_max_left T1 T2).trans ((le_max_right T0 (max T1 T2)).trans hN)
  have h2 := (le_max_right T1 T2).trans ((le_max_right T0 (max T1 T2)).trans hN)
  have hW : ∀ a q, q ∈ convolutionWuWindows N Δ V a →
      q.Prime ∧ (N : ℝ)^(wuLocalExponent k δ / 10) ≤ (q : ℝ) :=
    fun a q hq => ⟨(hw N h2 i Δ V hb a q hq).1, (hw N h2 i Δ V hb a q hq).2.2⟩
  refine ⟨?_, (hs N h1 i Δ V hb p hp).2.1⟩
  intro j
  exact ⟨fun x hx => source_relative_rough (by omega) hδ hδhi hb p hp j hW hx,
    hm N h0 i Δ V hb p hp j⟩

end Wu2008DoubleSieve.LowerTripleGrouped

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalLowerTripleClosedQuadrature

namespace Wu2008DoubleSieve.LowerTripleContinuous

open Set MeasureTheory

open scoped BigOperators Classical

abbrev Row := Fin 2 ⊕ (Fin 3 × Bool)

noncomputable def C : Row → Point
  | .inl k => fun i => gridFaceCoeff k.castSucc i - gridFaceCoeff k.succ i
  | .inr (k, false) => fun i => -gridFaceCoeff k i
  | .inr (k, true) => gridFaceCoeff k

def gamma (lo hi : Point) : Row → ℝ
  | .inl _ => 0
  | .inr (k, false) => -lo k
  | .inr (k, true) => hi k

theorem C_nonzero (q : Row) : ∃ i, 1 ≤ |C q i| := by
  cases q with
  | inl k =>
    refine ⟨k.castSucc, ?_⟩
    have h : k.castSucc ≠ k.succ := by
      intro he
      have hv := congrArg Fin.val he
      exact Nat.ne_add_one k.val hv
    simp [C, gridFaceCoeff, h]
  | inr p =>
    rcases p with ⟨k, b⟩
    cases b <;> exact ⟨k, by simp [C, gridFaceCoeff]⟩

theorem C_adjacent (k : Fin 2) (t : Point) :
    (∑ i, C (.inl k) i * t i) = t k.castSucc - t k.succ := by
  simp only [C, sub_mul, Finset.sum_sub_distrib, gridFaceCoeff_sum]

theorem rows_iff (lo hi t : Point) :
    (∀ q, (∑ i, C q i * t i) ≤ gamma lo hi q) ↔
      (∀ k : Fin 2, t k.castSucc ≤ t k.succ) ∧
      ∀ k, lo k ≤ t k ∧ t k ≤ hi k := by
  simp only [Sum.forall, C_adjacent, gamma, sub_nonpos, Prod.forall, Bool.forall_bool]
  simp [C, Finset.sum_neg_distrib, gridFaceCoeff_sum]

def vec (a b c : ℝ) : Point := Fin.cases a (Fin.cases b (fun _ => c))

noncomputable def bandGamma (a b c e f : ℝ) (j : Fin 6) : Row → ℝ :=
  let v := LowerTripleGrouped.bands a b c e f j
  gamma (vec v.1 v.2.2.1 v.2.2.2.2.1) (vec v.2.1 v.2.2.2.1 v.2.2.2.2.2)

theorem D_eq_rows (a b c e f : ℝ) (j : Fin 6) :
    D a b c e f j = {t | ∀ q, (∑ i, C q i * t i) ≤ bandGamma a b c e f j q} := by
  ext t
  simp only [bandGamma, rows_iff, D, mem_ofPred_eq,
    Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
  norm_num [vec, Fin.cases]
  tauto

noncomputable def closedPrimeK (s : Set Point) (R phi : ℝ) : ℝ :=
  ∑ p : Fin 3 → primeSlabPrimes R,
    primeSlabWeight R p * s.indicator (G phi) (gridCoordinates R p)

theorem integral_mask_literal (s : Set Point) (hs : MeasurableSet s)
    (hsub : s ⊆ continuousCube 3) (phi : ℝ) :
    (∫ t in s, G phi t * continuousDensity t) =
      ∫ t in continuousCube 3, s.indicator (G phi) t * continuousDensity t := by
  have h := setIntegral_indicator (μ := volume) (s := continuousCube 3)
    (f := fun t => G phi t * continuousDensity t) hs
  rw [inter_eq_right.mpr hsub] at h
  rw [← h]
  apply integral_congr_ae
  filter_upwards [] with t
  by_cases ht : t ∈ s <;> simp [ht]

theorem closedPrimeK_rows (g : Row → ℝ) (R phi : ℝ) :
    closedPrimeK {t | ∀ q, (∑ i, C q i * t i) ≤ g q} R phi =
      ∑ p : Fin 3 → primeSlabPrimes R, primeSlabWeight R p *
        (if ∀ q, (∑ i, C q i * gridCoordinates R p i) ≤ g q
          then HighNonunitLegal.G 1 phi (gridCoordinates R p) else 0) := by
  simp only [closedPrimeK, Set.indicator_apply, mem_ofPred_eq, G]

noncomputable def closedPrimeKj (R a b c e f : ℝ) (j : Fin 6) (phi : ℝ) : ℝ :=
  closedPrimeK (D a b c e f j) R phi

theorem K_mask_literal {a b c e f : ℝ} (hp : CompactParameters a b c e f)
    (j : Fin 6) (phi : ℝ) :
    K a b c e f j phi = ∫ t in continuousCube 3,
      (if ∀ q, (∑ i, C q i * t i) ≤ bandGamma a b c e f j q
        then HighNonunitLegal.G 1 phi t else 0) * continuousDensity t := by
  rw [K, integral_mask_literal _ (D_measurable a b c e f j) (D_subset_cube hp j), D_eq_rows]
  simp only [Set.indicator_apply, mem_ofPred_eq, G]

theorem closedPrimeK_six_uniform (Phi : ℝ) (hPhi : 2 ≤ Phi)
    (epsilon : ℝ) (he : 0 < epsilon) :
    ∃ T : ℝ, 1 < T ∧ ∀ R : ℝ, T ≤ R → ∀ phi : ℝ, phi ∈ Icc 2 Phi →
      ∀ a b c e f : ℝ, CompactParameters a b c e f → ∀ j : Fin 6,
        |closedPrimeKj R a b c e f j phi - K a b c e f j phi| < epsilon := by
  obtain ⟨T, hT, h⟩ := HighNonunitMasked.uniform_finite_rows 2 1 C C_nonzero
    Phi hPhi epsilon he
  refine ⟨T, hT, ?_⟩
  intro R hR phi hphi a b c e f hp j
  rw [closedPrimeKj, D_eq_rows, closedPrimeK_rows, K_mask_literal hp]
  exact h R hR phi hphi (bandGamma a b c e f j)

end Wu2008DoubleSieve.LowerTripleContinuous

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalLowerTripleR1Payment

namespace Wu2008DoubleSieve.LowerTripleGrouped

open Finset

open scoped BigOperators Classical

theorem source_restricted_R1_theta (k : ℕ) {δ ε : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1/2) (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
      ∀ p : SecondFunctionalParameters, p.MotherAdmissible → ∀ j : Fin 6,
      ∀ P : Label → Prop, ∀ Z : ℝ,
      ((sourceFamily N δ Δ V p j).restrictLabels P).R1
        (⌊(N:ℝ)^(1/2-δ)⌋₊+1) Z ≤
        ε * boxTheta N ((N:ℝ)^(1/2-δ)) (convolutionWuWindows N Δ V) := by
  let η := wuLocalExponent k δ / 10
  let H := max 1 (1/η)
  have hη : 0 < η := div_pos (wuLocalExponent_pos k hδ hδhi) (by norm_num)
  obtain ⟨T1,hT1,hr⟩ := LabelledPhysical.Family.R1_theta_relative k hδ hδhi hε hη
    (show 0 ≤ H^(k+2) by dsimp [H]; positivity)
  obtain ⟨T2,_,hm⟩ := source_fixed_cofactor_uniform k hδ hδhi
  refine ⟨max T1 T2,hT1.trans (le_max_left _ _),?_⟩
  intro N hN i Δ V hb p hp j P Z
  have hN1 := (le_max_left T1 T2).trans hN
  have hN2 := (le_max_right T1 T2).trans hN
  have hNtwo : 2 ≤ N := by have := hT1.trans hN1; omega
  apply hr N hN1 i Δ V hb Label ((sourceFamily N δ Δ V p j).restrictLabels P)
    _ _ _ Z
  · intro x hx
    have hg := source_geometry hNtwo hδ hδhi hb p hp j (mem_filter.mp hx).1
    exact ⟨hg.power_lower,hg.power_upper⟩
  · intro x hx
    exact source_weight_one_le p j (mem_filter.mp hx).1
  · intro E
    exact ((sourceFamily N δ Δ V p j).restrictLabels_fibre_le P E).trans
      (hm N hN2 i Δ V hb p hp j E)

theorem source_restricted_R1_six_theta (k : ℕ) {δ ε : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1/2) (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
      ∀ p : SecondFunctionalParameters, p.MotherAdmissible →
      ∀ P : Fin 6 → Label → Prop, ∀ Z : Fin 6 → ℝ,
      (∑ j : Fin 6, ((sourceFamily N δ Δ V p j).restrictLabels (P j)).R1
        (⌊(N:ℝ)^(1/2-δ)⌋₊+1) (Z j)) ≤
        ε * boxTheta N ((N:ℝ)^(1/2-δ)) (convolutionWuWindows N Δ V) := by
  obtain ⟨T,hT,hr⟩ := source_restricted_R1_theta k hδ hδhi
    (show 0 < ε/6 by positivity)
  refine ⟨T,hT,?_⟩
  intro N hN i Δ V hb p hp P Z
  calc
    _ ≤ ∑ _j : Fin 6, (ε/6) *
        boxTheta N ((N:ℝ)^(1/2-δ)) (convolutionWuWindows N Δ V) :=
      sum_le_sum (fun j _ => hr N hN i Δ V hb p hp j (P j) (Z j))
    _ = _ := by simp; ring

end Wu2008DoubleSieve.LowerTripleGrouped

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalLowerTripleErrorPayment

namespace Wu2008DoubleSieve.LowerTripleGrouped

open Finset Real Filter

open scoped Classical

theorem source_R2_small_payment (k : ℕ) {δ ε : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1/2) (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
      ∀ p : SecondFunctionalParameters, p.MotherAdmissible →
      let W := convolutionWuWindows N Δ V
      let Q := (N : ℝ)^(1/2-δ)
      let D := ⌊Q⌋₊+1
      let Z := sqrt Q
      let L := sourceFamily N δ Δ V p
      let E := ∑ j : Fin 6, (L j).R2 D Z
      let S := ∑ j : Fin 6, LowerTripleGroupedOutput.closedSmall N δ Δ V p j Z
      1 < D ∧ Z ≤ (D : ℝ) ∧ Z ≤ N ∧
      (∀ q ∈ omega3SieveModuli N D Z, q ≤ N) ∧
      E ≤ (ε/2)*boxTheta N Q W ∧ S ≤ (ε/2)*boxTheta N Q W ∧
      E + S ≤ ε*boxTheta N Q W ∧
      E + (∑ j : Fin 6, (L j).small Z) ≤ ε*boxTheta N Q W ∧
      ∀ P : Fin 6 → Label → Prop,
        let LP := fun j => (L j).restrictLabels (P j)
        (∑ j : Fin 6, (LP j).R2 D Z) ≤ (ε/2)*boxTheta N Q W ∧
        (∑ j : Fin 6, (LP j).small Z) ≤ (ε/2)*boxTheta N Q W ∧
        (∑ j : Fin 6, (LP j).R2 D Z) + (∑ j : Fin 6, (LP j).small Z) ≤
          ε*boxTheta N Q W := by
  let η := wuLocalExponent k δ / 10
  let H := max 1 (1/η)
  let F := H^(k+2)
  let G := H^(k+3)
  let β := (1/2-δ)/2
  have hη : 0 < η := div_pos (wuLocalExponent_pos k hδ hδhi) (by norm_num)
  have hH : 1 ≤ H := le_max_left _ _
  have hF : 0 < F := pow_pos (lt_of_lt_of_le zero_lt_one hH) _
  have hG : 0 < G := pow_pos (lt_of_lt_of_le zero_lt_one hH) _
  have hρ : 0 < 1-β := by dsimp [β]; linarith
  have heps : 0 < ε/2 := by positivity
  obtain ⟨C,hC,hEuler⟩ := LabelledPhysical.Family.R2_euler_relative.{0}
  obtain ⟨T0,hT04,hT0⟩ := source_error_inputs k hδ hδhi
  obtain ⟨T1,_,hT1⟩ := omega3_absolute_power_log_relative k 5 hδ hδhi heps
    (show 0 < 12*C*F/log 2 by positivity) hη
  obtain ⟨T2,_,hT2⟩ := omega3_absolute_power_log_relative k 0 hδ hδhi heps
    (show 0 < 6*G by positivity) hρ
  have hlogTop : Tendsto (fun N : ℕ => log (N : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨T3,hT3⟩ := eventually_atTop.mp
    (hlogTop.eventually (eventually_ge_atTop (1 : ℝ)))
  let T := max T0 (max T1 (max T2 T3))
  have hT4 : 4 ≤ T := hT04.trans (le_max_left _ _)
  refine ⟨T,hT4,?_⟩
  intro N hN i Δ V hb p hp
  have hN0 : T0 ≤ N := (le_max_left _ _).trans hN
  have hN1 : T1 ≤ N := (le_max_left _ _).trans ((le_max_right _ _).trans hN)
  have hN2' : T2 ≤ N := (le_max_left _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans hN))
  have hN3 : T3 ≤ N := (le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans hN))
  have hN4 : 4 ≤ N := hT4.trans hN
  have hN2 : 2 ≤ N := by omega
  have hNr : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hlog1 := hT3 N hN3
  have hgeom := omega3_source_sieve_geometry hN2 hδ hδhi
  have hpow := HighUnitSieve.source_small_power hN2 hδ hδhi
  have hin := hT0 N hN0 i Δ V hb p hp
  let W := convolutionWuWindows N Δ V
  let Q := (N : ℝ)^(1/2-δ)
  let D := ⌊Q⌋₊+1
  let Z := sqrt Q
  let L := sourceFamily N δ Δ V p
  have hmod : ∀ q ∈ omega3SieveModuli N D Z, q ≤ N := by
    intro q hq
    have hqd := (omega3SieveModuli_properties hq).2.2.2
    have hDN := hgeom.2.2.2.2.2.2.1
    dsimp only [D,Q] at hqd
    omega
  have hrj (j : Fin 6) := hEuler N (by omega) _ (L j) D Z ((N : ℝ)^η) F
    hgeom.2.2.2.1 (rpow_pos_of_pos hNr _) hF.le hmod
    (hin.1 j).1 (hin.1 j).2
  have hr : (∑ j : Fin 6, (L j).R2 D Z) ≤ (ε/2)*boxTheta N Q W := by
    calc
      _ ≤ ∑ _j : Fin 6, C*F*N*((1+log N)*log N^4/((N : ℝ)^η*log 2)) :=
        sum_le_sum (fun j _ => hrj j)
      _ = 6*C*F*N*((1+log N)*log N^4/((N : ℝ)^η*log 2)) := by simp; ring
      _ ≤ 6*C*F*N*((2*log N)*log N^4/((N : ℝ)^η*log 2)) := by
        gcongr
        linarith
      _ = (12*C*F/log 2)*N*log N^5/(N : ℝ)^η := by ring
      _ ≤ _ := hT1 N hN1 i Δ V hb
  have hs : (∑ j : Fin 6, LowerTripleGroupedOutput.closedSmall N δ Δ V p j Z) ≤
      (ε/2)*boxTheta N Q W := by
    calc
      _ ≤ 6*G*Z := hin.2 Z hpow.2.2.2.1
      _ = (6*G)*N*log N^(0 : ℕ)/(N : ℝ)^(1-β) := hpow.2.2.2.2.2 (6*G)
      _ ≤ _ := hT2 N hN2' i Δ V hb
  have hsc : (∑ j : Fin 6, (L j).small Z) ≤
      ∑ j : Fin 6, LowerTripleGroupedOutput.closedSmall N δ Δ V p j Z :=
    sum_le_sum (fun j _ => LowerTripleGroupedOutput.source_small_le_closed N δ Δ V p j Z)
  refine ⟨hgeom.2.2.2.2.1, hgeom.2.2.2.2.2.1, hgeom.2.2.2.1, hmod,
    hr, hs, by linarith, by linarith, ?_⟩
  intro P
  have hrP : (∑ j : Fin 6, ((L j).restrictLabels (P j)).R2 D Z) ≤
      ∑ j : Fin 6, (L j).R2 D Z :=
    sum_le_sum (fun j _ => (L j).restrictLabels_R2_le (P j) D Z)
  have hsP : (∑ j : Fin 6, ((L j).restrictLabels (P j)).small Z) ≤
      ∑ j : Fin 6, (L j).small Z :=
    sum_le_sum (fun j _ => (L j).restrictLabels_small_le (P j) Z)
  exact ⟨hrP.trans hr, (hsP.trans hsc).trans hs, by dsimp only; linarith⟩

theorem source_restricted_R2_small_payment (k : ℕ) {δ ε : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1/2) (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
      ∀ p : SecondFunctionalParameters, p.MotherAdmissible →
      ∀ P : Fin 6 → Label → Prop,
      let W := convolutionWuWindows N Δ V
      let Q := (N : ℝ)^(1/2-δ)
      let D := ⌊Q⌋₊+1
      let Z := sqrt Q
      let L := fun j => (sourceFamily N δ Δ V p j).restrictLabels (P j)
      1 < D ∧ Z ≤ (D : ℝ) ∧ Z ≤ N ∧
      (∀ q ∈ omega3SieveModuli N D Z, q ≤ N) ∧
      (∑ j : Fin 6, (L j).R2 D Z) ≤ (ε/2)*boxTheta N Q W ∧
      (∑ j : Fin 6, (L j).small Z) ≤ (ε/2)*boxTheta N Q W ∧
      (∑ j : Fin 6, (L j).R2 D Z) + (∑ j : Fin 6, (L j).small Z) ≤
        ε*boxTheta N Q W := by
  obtain ⟨T,hT,h⟩ := source_R2_small_payment k hδ hδhi hε
  refine ⟨T,hT,?_⟩
  intro N hN i Δ V hb p hp P
  have h' := h N hN i Δ V hb p hp
  exact ⟨h'.1,h'.2.1,h'.2.2.1,h'.2.2.2.1,h'.2.2.2.2.2.2.2.2 P⟩

end Wu2008DoubleSieve.LowerTripleGrouped

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalLowerTripleRawDensity

namespace Wu2008DoubleSieve.LowerTripleGrouped

open Finset Real

open scoped Classical

theorem source_restricted_prime_six_paid (k : ℕ) {δ ε : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1/2) (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
      ∀ p : SecondFunctionalParameters, p.MotherAdmissible →
      ∀ P : Fin 6 → Label → Prop,
      let Q := (N : ℝ)^(1/2-δ)
      let L := fun j => (sourceFamily N δ Δ V p j).restrictLabels (P j)
      (∑ j : Fin 6, (L j).primeMass) ≤
        (∑ j : Fin 6, (L j).mass) * ordinaryRosserMainSum true N 1 (⌊Q⌋₊+1) (sqrt Q) +
          ε * boxTheta N Q (convolutionWuWindows N Δ V) := by
  obtain ⟨T0,hT0,hr⟩ := source_restricted_R1_six_theta k hδ hδhi (half_pos hε)
  obtain ⟨T1,_,he⟩ := source_restricted_R2_small_payment k hδ hδhi (half_pos hε)
  refine ⟨max T0 T1,hT0.trans (le_max_left _ _),?_⟩
  intro N hN hn i Δ V hb p hp P
  have hN0 := (le_max_left T0 T1).trans hN
  have hN1 := (le_max_right T0 T1).trans hN
  let Q := (N : ℝ)^(1/2-δ)
  let D := ⌊Q⌋₊+1
  let Z := sqrt Q
  let L := fun j => (sourceFamily N δ Δ V p j).restrictLabels (P j)
  obtain ⟨hD,hZD,_,_,_,_,herr⟩ := he N hN1 i Δ V hb p hp P
  have hR1 := hr N hN0 i Δ V hb p hp P (fun _ => Z)
  have hf := sum_le_sum (s := (univ : Finset (Fin 6)))
    (fun j _ => (L j).prime_upper_finite hn D Z hD hZD)
  simp only [sum_add_distrib, ← sum_mul] at hf
  change (∑ j : Fin 6, (L j).R1 D Z) ≤
    (ε/2)*boxTheta N Q (convolutionWuWindows N Δ V) at hR1
  change (∑ j : Fin 6, (L j).R2 D Z) + (∑ j : Fin 6, (L j).small Z) ≤
    (ε/2)*boxTheta N Q (convolutionWuWindows N Δ V) at herr
  dsimp only at hf ⊢
  linarith only [hf,hR1,herr]

theorem source_restricted_prime_six_density (k : ℕ) {δ ρ ε : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1/2) (hρ : 0 < ρ) (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
      ∀ p : SecondFunctionalParameters, p.MotherAdmissible →
      ∀ P : Fin 6 → Label → Prop,
      let L := fun j => (sourceFamily N δ Δ V p j).restrictLabels (P j)
      (∑ j : Fin 6, (L j).primeMass) ≤ (∑ j : Fin 6, (L j).mass) *
        ((1+ρ)*(1+ρ*exp (-eulerMascheroniConstant))*(8/(1-2*δ))*wuSingularSeries N/log N) +
        ε * boxTheta N ((N:ℝ)^(1/2-δ)) (convolutionWuWindows N Δ V) := by
  obtain ⟨T0,hT0,hf⟩ := source_restricted_prime_six_paid k hδ hδhi hε
  obtain ⟨T1,_,hd⟩ := omega3_source_rosser_density hδ hδhi hρ
  refine ⟨max T0 T1,hT0.trans (le_max_left _ _),?_⟩
  intro N hN hn i Δ V hb p hp P
  have hf' := hf N ((le_max_left _ _).trans hN) hn i Δ V hb p hp P
  have hd' := hd N ((le_max_right _ _).trans hN) hn
  have hm : 0 ≤ ∑ j : Fin 6, ((sourceFamily N δ Δ V p j).restrictLabels (P j)).mass := by
    apply sum_nonneg
    intro j _
    exact sum_nonneg (fun x hx => mul_nonneg
      (((sourceFamily N δ Δ V p j).restrictLabels (P j)).weight_nonneg x hx) (Nat.cast_nonneg _))
  exact hf'.trans (add_le_add (mul_le_mul_of_nonneg_left hd' hm) le_rfl)

theorem sum_single_label_filter {N : ℕ} (L : Fin 6 → LabelledPhysical.Family Label N)
    (j : Fin 6) (P : Label → Prop) (F : LabelledPhysical.Family Label N → ℝ)
    (hz : ∀ M : LabelledPhysical.Family Label N,
      F (M.restrictLabels (fun _ => False)) = 0) :
    (∑ a : Fin 6, F ((L a).restrictLabels (fun x => a=j ∧ P x))) = F ((L j).restrictLabels P) := by
  rw [sum_eq_single j]
  · simp
  · intro a _ ha
    have he : (fun x => a=j ∧ P x) = (fun _ => False) := by funext x; simp [ha]
    rw [he]
    exact hz (L a)
  · simp

theorem source_restricted_prime_density (k : ℕ) {δ ρ ε : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1/2) (hρ : 0 < ρ) (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
      ∀ p : SecondFunctionalParameters, p.MotherAdmissible → ∀ j : Fin 6,
      ∀ P : Label → Prop,
      let L := (sourceFamily N δ Δ V p j).restrictLabels P
      L.primeMass ≤ L.mass *
        ((1+ρ)*(1+ρ*exp (-eulerMascheroniConstant))*(8/(1-2*δ))*wuSingularSeries N/log N) +
        ε * boxTheta N ((N:ℝ)^(1/2-δ)) (convolutionWuWindows N Δ V) := by
  obtain ⟨T,hT,hd⟩ := source_restricted_prime_six_density k hδ hδhi hρ hε
  refine ⟨T,hT,?_⟩
  intro N hN hn i Δ V hb p hp j P
  have h := hd N hN hn i Δ V hb p hp (fun a x => a=j ∧ P x)
  have he := sum_single_label_filter (sourceFamily N δ Δ V p) j P (fun M => M.primeMass)
    (by intro M; simp [LabelledPhysical.Family.primeMass,LabelledPhysical.Family.restrictLabels])
  have hm := sum_single_label_filter (sourceFamily N δ Δ V p) j P (fun M => M.mass)
    (by intro M; simp [LabelledPhysical.Family.mass,LabelledPhysical.Family.restrictLabels])
  dsimp only at h
  rw [he,hm] at h
  exact h

end Wu2008DoubleSieve.LowerTripleGrouped

end
