import Mathlib
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart064
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart065
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart066

-- Adapted from subfish-zhou/goldbach-lean, Apache-2.0.

section

-- Source: U8SingleLineageJoin

noncomputable section

open Finset

open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

open MathlibNt.SieveTheory.LiLiuPrereqWF

namespace U8Literal.Join

theorem longLabels_eq (N : ℕ) (ρ : ℝ) (k : Key) :
    longLabels N ρ k = OriginalU8.labels N ρ k := by
  ext z
  obtain ⟨p,r⟩ := z
  rw [OriginalU8.labels_mem]
  simp only [longLabels, mem_filter, mem_product, mem_range, Nat.lt_succ_iff]
  tauto

theorem longProducts_eq (N : ℕ) (ρ : ℝ) (k : Key) :
    longProducts N ρ k = OriginalU8.products (OriginalU8.labels N ρ k) := by
  unfold longProducts OriginalU8.products
  rw [longLabels_eq]

theorem longAlpha_eq (N : ℕ) (ρ : ℝ) (k : Key) (m : ℕ) :
    longAlpha N ρ k m = OriginalU8.alpha (OriginalU8.labels N ρ k) m := by
  unfold longAlpha OriginalU8.alpha
  rw [longLabels_eq]

theorem wholeInterval_eq (N : ℕ) (ρ : ℝ) (k : Key) :
    shortPrimeSupport N ρ k = OriginalU8.primeSupport N ρ k := rfl

theorem beta_eq (N n : ℕ) : rectangleBeta N n = OriginalU8.beta N n := rfl

theorem sifted_eq (N : ℕ) (ρ : ℝ) (k : Key) (P : Finset ℕ) :
    rectangleSifted N ρ k P = OriginalU8.sifted N ρ k P := by
  unfold rectangleSifted OriginalU8.sifted
  simp only [longProducts_eq, wholeInterval_eq, longAlpha_eq, beta_eq]
  rfl

theorem occupied_to_original {N : ℕ} (hN : 1 ≤ N) {e ρ : ℝ} (hρ : 1 < ρ)
    {k : Key} (hk : k ∈ occupied N e ρ) : OriginalU8.Occupied N e ρ k := by
  obtain ⟨x,hx,hkey⟩ := mem_image.mp hk
  have hs := (mem_filter.mp hx).1
  have he := (mem_filter.mp hx).2
  have hc : x ∈ cell N e ρ k := mem_filter.mpr ⟨hx,hkey⟩
  obtain ⟨hn,hl⟩ := cell_rectangle hN hρ hc
  have hd := physicalSmall_data hs
  have hb := (mem_shortPrimeSupport hN hρ k _).mp hn
  refine ⟨x.1.1,(x.1.2,x.2),?_,hd.1,hd.2.2.2.1,?_,?_,?_,?_⟩
  · rwa [← longLabels_eq]
  · exact max_le hb.1 hb.2.1
  · exact lt_min hb.2.2.1 hb.2.2.2
  · simpa only [Nat.cast_mul,mul_assoc] using he
  · have hp := hd.2.2.2.2.2.2.2.2.2.2.2.2.1
    exact_mod_cast (show x.1.1*(x.1.2*x.2) < N by simpa only [Nat.mul_assoc] using hp)

end U8Literal.Join

end

end

section

-- Source: MathlibNt.SieveTheory.LiLiuFouvryG9TransportPayment

noncomputable section

open Filter

open scoped BigOperators

namespace MathlibNt.SieveTheory.LiLiuPrereqWF

open MathlibNt.SieveTheory.LiLiuOnePlusOneNine.GoldbachBig

def g9TransportMu (δ η : ℝ) : ℝ := ((1/2-δ)*η^2)/4

theorem g9TransportMu_pos {δ η : ℝ} (hδ : δ < 1/2) (hη : 0 < η) :
    0 < g9TransportMu δ η := by unfold g9TransportMu; positivity

theorem g9Transport_internal_power {N T δ η : ℝ} (hN : 1 ≤ N)
    (hT : 1 ≤ T) (hTup : T ≤ N^(1/10 : ℝ)) (hδ : 0 ≤ δ)
    (hδu : δ < 1/2) (hη : 0 < η) (hηu : η < 1/8) :
    N^(2*g9TransportMu δ η) ≤
      (outerInternalLevel (N^(5/9-δ)/T^(5/9 : ℝ)) η)^(η^2) := by
  have hN0 : 0 < N := by linarith
  have hb : 0 < 1+η+η^9 := by positivity
  have hbu : 1+η+η^9 ≤ 2 := by
    linarith [(outer_dilation_bounds hη hηu).2.2]
  have hinv : (1/2 : ℝ) ≤ (1+η+η^9)⁻¹ := by
    rw [inv_eq_one_div]
    apply (le_div_iff₀ hb).2
    linarith
  have hexp : 2*g9TransportMu δ η ≤ (1/2-δ)*((1+η+η^9)⁻¹)*(η^2) := by
    have hh := mul_le_mul_of_nonneg_left hinv
      (show 0 ≤ (1/2-δ)*η^2 by positivity)
    dsimp [g9TransportMu]
    nlinarith
  calc
    _ ≤ N^((1/2-δ)*((1+η+η^9)⁻¹)*(η^2)) :=
      Real.rpow_le_rpow_of_exponent_le hN hexp
    _ = ((N^(1/2-δ))^((1+η+η^9)⁻¹))^(η^2) := by
      rw [Real.rpow_mul hN0.le, Real.rpow_mul hN0.le]
    _ ≤ _ := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _)
      (Real.rpow_le_rpow (by positivity) (g9WF_level_window hN hT hTup hδ).1
        (inv_nonneg.mpr hb.le)) (sq_nonneg η)

theorem g9Transport_one {N : ℕ} {T δ η C : ℝ}
    (hN : 1 ≤ (N : ℝ)) (hlog : 1 ≤ Real.log (N : ℝ))
    (hT : 1 ≤ T) (hTup : T ≤ (N : ℝ)^(1/10 : ℝ))
    (hδ : 0 ≤ δ) (hδu : δ < 1/2) (hη : 0 < η) (hηu : η < 1/8)
    (hC : 0 ≤ C) :
    let Q := (N : ℝ)^(5/9-δ)/T^(5/9 : ℝ)
    Real.exp (8*(η⁻¹)^3) * (C*(N : ℝ)^(1+g9TransportMu δ η)) *
      (4/(outerInternalLevel Q η)^(η^2)) * (1+Real.log (⌊Q⌋₊ : ℝ))^2 ≤
      (16*Real.exp (8*(η⁻¹)^3)*C) * (N : ℝ)^(1-g9TransportMu δ η) *
        Real.log (N : ℝ)^2 := by
  dsimp only
  let Q := (N : ℝ)^(5/9-δ)/T^(5/9 : ℝ)
  let μ := g9TransportMu δ η
  have hN0 : 0 < (N : ℝ) := by linarith
  have hsave := g9Transport_internal_power hN hT hTup hδ hδu hη hηu
  have hp0 : 0 < (N : ℝ)^(2*μ) := Real.rpow_pos_of_pos hN0 _
  have hdiv : 4/(outerInternalLevel Q η)^(η^2) ≤ 4/(N : ℝ)^(2*μ) :=
    div_le_div_of_nonneg_left (by norm_num) hp0 hsave
  obtain ⟨hl0, hl⟩ := TransportAbsorption.floor_log_bound
    (g9WF_level_window hN hT hTup hδ).2 hlog
  have hsq : (1+Real.log (⌊Q⌋₊ : ℝ))^2 ≤ 4*Real.log (N : ℝ)^2 := by
    nlinarith [sq_nonneg (1+Real.log (⌊Q⌋₊ : ℝ)-2*Real.log (N : ℝ))]
  have heq : (N : ℝ)^(1+μ)/(N : ℝ)^(2*μ) = (N : ℝ)^(1-μ) := by
    rw [← Real.rpow_sub hN0]; congr 1; ring
  calc
    _ ≤ (Real.exp (8*(η⁻¹)^3)*(C*(N : ℝ)^(1+μ)) *
        (4/(N : ℝ)^(2*μ))) * (4*Real.log (N : ℝ)^2) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left hdiv (by positivity)) hsq
        (sq_nonneg _) (by positivity)
    _ = _ := by
      calc
        _ = (16*Real.exp (8*(η⁻¹)^3)*C) *
            ((N : ℝ)^(1+μ)/(N : ℝ)^(2*μ)) * Real.log (N : ℝ)^2 := by ring
        _ = _ := by rw [heq]

theorem g9Transport_eventually_envelope (K : ℝ) (A : ℕ) {μ : ℝ} (hμ : 0 < μ) :
    ∀ᶠ x : ℝ in atTop, 1 ≤ x ∧ 1 ≤ Real.log x ∧
      K*x^(1-μ)*Real.log x^5 ≤ x/Real.log x^A := by
  filter_upwards [eventually_ge_atTop (Real.exp 1),
    TransportAbsorption.eventually_log_power_budget K ((A+5 : ℕ) : ℝ) hμ]
    with x hx hb
  have hx0 : 0 < x := (Real.exp_pos 1).trans_le hx
  have hx1 : 1 ≤ x := (Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 1)).trans hx
  have hl : 1 ≤ Real.log x := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hx
  have hl0 : 0 < Real.log x := by linarith
  rw [Real.rpow_natCast] at hb
  refine ⟨hx1, hl, (le_div_iff₀ (pow_pos hl0 A)).2 ?_⟩
  calc
    _ = (K*Real.log x^(A+5))*x^(1-μ) := by rw [pow_add]; ring
    _ ≤ x^μ*x^(1-μ) := mul_le_mul_of_nonneg_right hb (by positivity)
    _ = x := by rw [← Real.rpow_add hx0, show μ+(1-μ) = 1 by ring, Real.rpow_one]

end MathlibNt.SieveTheory.LiLiuPrereqWF

end

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.Omega3XPrimeQuadratureSource

namespace Wu2008DoubleSieve

open Finset Real Filter

open scoped Classical Topology

noncomputable def omega3XIntegralMain {i : ℕ} (N : ℕ) (δ s t : ℝ)
    (W : Fin i → Finset ℕ) : ℝ :=
  (N : ℝ) * ∑ d ∈ boxConvolutionSupport W,
    (convolutionCoeff W d : ℝ) /
      ((d : ℝ) * log ((N : ℝ) ^ (1 / 2 - δ) / d)) *
        omega3XIntegral s t (omega3XPhi N d δ)

theorem omega3X_ordered_quadrature_uniform (k : ℕ) {δ ε : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1 / 2) (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
      ∀ d ∈ boxConvolutionSupport (convolutionWuWindows N Δ V),
      ∀ s t : ℝ, 2 ≤ s → s ≤ t → t ≤ 10 →
        let R := (N : ℝ) ^ (1 / 2 - δ) / d
        |primeOrderedTripleSum R (1 / t) (1 / s)
            (primeOrderedBuchstabWeight (omega3XPhi N d δ)) -
          omega3XIntegral s t (omega3XPhi N d δ)| < ε := by
  let P := max 2 (1 / wuLocalExponent k δ)
  obtain ⟨R0, hR0⟩ := eventually_atTop.mp
    (primeOrdered_buchstab_uniform P ε (le_max_left _ _) hε)
  have hη := wuLocalExponent_pos k hδ hδhi
  obtain ⟨T, hT⟩ := eventually_atTop.mp
    (((tendsto_rpow_atTop hη).comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop R0))
  refine ⟨max 4 T, le_max_left _ _, ?_⟩
  intro N hN i Δ V hb d hd s t hs hst ht
  have hN4 : 4 ≤ N := (le_max_left _ _).trans hN
  have hg := omega3XPhi_source_bounds (by omega) hδ hδhi hb hd
  have hφ : 2 ≤ omega3XPhi N d δ := by
    have := hg.2.2.1
    have : 0 < 2 * δ / (1 / 2 - δ) := by positivity
    linarith
  have hlarge := (hT N ((le_max_right _ _).trans hN)).trans hg.1
  exact hR0 _ hlarge _ _ _ hφ (hg.2.2.2.trans (le_max_right _ _))
    (one_div_le_one_div_of_le (by linarith) ht)
    (one_div_le_one_div_of_le (by linarith) hst)
    (one_div_le_one_div_of_le (by norm_num) hs)

theorem omega3X_log_scale_error_le {i k N d : ℕ} {δ Δ ε : ℝ}
    {V : Fin i → ℝ} (hN : 2 ≤ N) (hδ : 0 < δ) (hδhi : δ < 1 / 2)
    (hb : wuSourceBox k δ N i Δ V)
    (hd : d ∈ boxConvolutionSupport (convolutionWuWindows N Δ V))
    (hε : 0 ≤ ε) :
    (N : ℝ) / ((d : ℝ) * log ((N : ℝ) ^ (1 / 2 - δ) / d)) *
        (ε * wuLocalExponent k δ) ≤ ε * ((N : ℝ) / log N) / d := by
  have hη := wuLocalExponent_pos k hδ hδhi
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hlogN := log_pos (show (1 : ℝ) < N by exact_mod_cast (show 1 < N by omega))
  have hg := omega3XPhi_source_bounds hN hδ hδhi hb hd
  have hl := log_le_log (rpow_pos_of_pos hN0 _) hg.1
  rw [log_rpow hN0] at hl
  calc
    _ = (ε * wuLocalExponent k δ * ((N : ℝ) / d)) /
        log ((N : ℝ) ^ (1 / 2 - δ) / d) := by ring
    _ ≤ (ε * wuLocalExponent k δ * ((N : ℝ) / d)) /
        (wuLocalExponent k δ * log N) :=
      div_le_div_of_nonneg_left (by positivity) (mul_pos hη hlogN) hl
    _ = _ := by field_simp

theorem omega3XBuchstabMain_le_integral_paid (k : ℕ) {δ ε : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1 / 2) (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
      ∀ s t : ℝ, 2 ≤ s → s ≤ t → t ≤ 10 →
        let W := convolutionWuWindows N Δ V
        omega3XBuchstabMain N δ s t W ≤ omega3XIntegralMain N δ s t W +
          ε * ((N : ℝ) / log N) * boxConvolutionReciprocalMass W := by
  have hη := wuLocalExponent_pos k hδ hδhi
  obtain ⟨T, hT4, hT⟩ := omega3X_ordered_quadrature_uniform k hδ hδhi (mul_pos hε hη)
  refine ⟨T, hT4, ?_⟩
  intro N hN i Δ V hb s t hs hst ht
  have hN2 : 2 ≤ N := by omega
  dsimp only
  unfold omega3XBuchstabMain omega3XIntegralMain boxConvolutionReciprocalMass
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro d hd
  have hg := omega3XPhi_source_bounds hN2 hδ hδhi hb hd
  have hlog := log_pos hg.2.1
  have hcoef : 0 ≤ (N : ℝ) / ((d : ℝ) * log ((N : ℝ) ^ (1 / 2 - δ) / d)) :=
    by positivity
  have hdisc := le_of_lt ((le_abs_self _).trans_lt (hT N hN i Δ V hb d hd s t hs hst ht))
  have hsum := omega3XPrime_buchstab_le_ordered hN2 hδ hδhi hb hd hs hst ht
  dsimp only at hsum hdisc
  have herr := omega3X_log_scale_error_le hN2 hδ hδhi hb hd hε.le
  have hmul := mul_le_mul_of_nonneg_left hdisc hcoef
  have hpoint :
      (∑ p ∈ omega3XPrimes N δ s t d,
        let x := omega3XScale N d p.1 p.2.1 p.2.2
        x * LiLiuPrereqBuchstab.buchstab (log x / log p.2.1) / log p.2.1) ≤
      (N : ℝ) / ((d : ℝ) * log ((N : ℝ) ^ (1 / 2 - δ) / d)) *
        omega3XIntegral s t (omega3XPhi N d δ) + ε * ((N : ℝ) / log N) / d := by
    nlinarith only [hsum, hmul, herr]
  have hw := mul_le_mul_of_nonneg_left hpoint
    (Nat.cast_nonneg (convolutionCoeff (convolutionWuWindows N Δ V) d) : (0 : ℝ) ≤ _)
  convert hw using 1
  ring

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.Omega3XIntegralNormalization

namespace Wu2008DoubleSieve

open Finset Real Filter

open scoped Classical Topology

open AnalyticNumberTheory.LargeSieve.Bombieri1965Richert418

theorem omega3X_trueLi_sharp_lower {τ : ℝ} (hτ : 0 < τ) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N →
      (N : ℝ) / log N ≤ (1 + τ) * logarithmicIntegral N := by
  obtain ⟨T, hT⟩ := exists_nat_ge (2 * (1 + τ) / τ)
  refine ⟨max 4 T, le_max_left _ _, ?_⟩
  intro N hN
  have hN4 : 4 ≤ N := (le_max_left _ _).trans hN
  have hlarge : 2 * (1 + τ) / τ ≤ (N : ℝ) :=
    hT.trans (by exact_mod_cast (le_max_right 4 T).trans hN)
  have hpay := (div_le_iff₀ hτ).mp hlarge
  have hlog := log_pos (show (1 : ℝ) < N by exact_mod_cast (show 1 < N by omega))
  have hbase := box_trueLi_sub_lower (le_refl (2 : ℝ))
    (show (2 : ℝ) ≤ N by exact_mod_cast (show 2 ≤ N by omega))
  have htwo : logarithmicIntegral 2 = 0 := by
    simp [logarithmicIntegral, MathlibNt.SieveTheory.LiuWeight.liuLogarithmicIntegral]
  rw [htwo, sub_zero] at hbase
  calc
    _ ≤ ((1 + τ) * ((N : ℝ) - 2)) / log N :=
      div_le_div_of_nonneg_right (by nlinarith) hlog.le
    _ = (1 + τ) * (((N : ℝ) - 2) / log N) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hbase (by linarith)

theorem omega3XIntegralMain_le_envelope {i k N : ℕ} {δ Δ s t : ℝ}
    {V : Fin i → ℝ} (hN : 2 ≤ N) (hδ : 0 < δ) (hδhi : δ < 1 / 2)
    (hb : wuSourceBox k δ N i Δ V)
    (hs : 2 ≤ s) (hst : s ≤ t) (ht : t ≤ 10) :
    let W := convolutionWuWindows N Δ V
    omega3XIntegralMain N δ s t W ≤
      (N : ℝ) * omega3XIntegralEnvelope s t *
        ∑ d ∈ boxConvolutionSupport W,
          (convolutionCoeff W d : ℝ) /
            ((d : ℝ) * log ((N : ℝ) ^ (1 / 2 - δ) / d)) := by
  dsimp only
  unfold omega3XIntegralMain
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg N)
  rw [mul_sum]
  apply sum_le_sum
  intro d hd
  have hg := omega3XPhi_source_bounds hN hδ hδhi hb hd
  have hl := log_pos hg.2.1
  have he := (omega3XIntegral_source_le_envelope hN hδ hδhi hb hd hs hst ht).2
  simpa only [mul_comm] using mul_le_mul_of_nonneg_left he
    (show 0 ≤ (convolutionCoeff (convolutionWuWindows N Δ V) d : ℝ) /
      ((d : ℝ) * log ((N : ℝ) ^ (1 / 2 - δ) / d)) by positivity)

theorem omega3XIntegralMain_scaled_le {i k N : ℕ} {δ Δ s t K τ : ℝ}
    {V : Fin i → ℝ} (hN : 4 ≤ N) (hδ : 0 < δ) (hδhi : δ < 1 / 2)
    (hb : wuSourceBox k δ N i Δ V)
    (hs : 2 ≤ s) (hst : s ≤ t) (ht : t ≤ 10)
    (hK : 0 ≤ K)
    (hli : (N : ℝ) / log N ≤ (1 + τ) * logarithmicIntegral N) :
    let W := convolutionWuWindows N Δ V
    let Q := (N : ℝ) ^ (1 / 2 - δ)
    omega3XIntegralMain N δ s t W * (K * wuSingularSeries N / log N) ≤
      ((1 + τ) * K / 4 * omega3XIntegralEnvelope s t) * boxTheta N Q W := by
  let W := convolutionWuWindows N Δ V
  let Q := (N : ℝ) ^ (1 / 2 - δ)
  let E := omega3XIntegralEnvelope s t
  let A := ∑ d ∈ boxConvolutionSupport W,
    (convolutionCoeff W d : ℝ) / ((d : ℝ) * log (Q / d))
  let U := ∑ d ∈ boxConvolutionSupport W,
    (convolutionCoeff W d : ℝ) * wuSingularSeries (d * N) /
      ((Nat.totient d : ℝ) * log (Q / d))
  have hN0 : 0 < N := by omega
  have hC0 := wuSingularSeries_pos N hN0
  have hlog := log_pos (show (1 : ℝ) < N by exact_mod_cast (show 1 < N by omega))
  have hE : 0 ≤ E := (omega3XIntegralEnvelope_bounds hs hst ht).1
  have hA : 0 ≤ A := sum_nonneg fun d hd => by
    have hl := log_pos (omega3XPhi_source_bounds (by omega) hδ hδhi hb hd).2.1
    dsimp [Q]
    positivity
  have hS : wuSingularSeries N * A ≤ U := by
    dsimp [A, U]
    rw [mul_sum]
    apply sum_le_sum
    intro d hd
    have hd0 := boxConvolutionSupport_pos
      (fun j p hp => (mem_convolutionWuWindows.mp hp).1.pos) hd
    have hdpos : (0 : ℝ) < d := by exact_mod_cast hd0
    have htpos : (0 : ℝ) < Nat.totient d := by exact_mod_cast Nat.totient_pos.mpr hd0
    have htot : (Nat.totient d : ℝ) ≤ d := by exact_mod_cast Nat.totient_le d
    have hl := log_pos (omega3XPhi_source_bounds (by omega) hδ hδhi hb hd).2.1
    have hC := wuSingularSeries_le_mul hN0 hd0
    have hCd := hC0.trans_le hC
    calc
      _ = (convolutionCoeff W d : ℝ) * wuSingularSeries N /
          ((d : ℝ) * log (Q / d)) := by ring
      _ ≤ _ := by dsimp [Q]; gcongr
  have hU : 0 ≤ U := (mul_nonneg hC0.le hA).trans hS
  have hli0 : 0 ≤ logarithmicIntegral N :=
    (show (0 : ℝ) ≤ N / (2 * log N) by positivity).trans (box_trueLi_lower hN)
  have he := omega3XIntegralMain_le_envelope (by omega) hδ hδhi hb hs hst ht
  change omega3XIntegralMain N δ s t W ≤ (N : ℝ) * E * A at he
  calc
    _ ≤ ((N : ℝ) * E * A) * (K * wuSingularSeries N / log N) :=
      mul_le_mul_of_nonneg_right he (by positivity)
    _ = (E * K) * ((N : ℝ) / log N) * (wuSingularSeries N * A) := by ring
    _ ≤ (E * K) * ((N : ℝ) / log N) * U :=
      mul_le_mul_of_nonneg_left hS (by positivity)
    _ ≤ (E * K) * ((1 + τ) * logarithmicIntegral N) * U := by gcongr
    _ = _ := by dsimp [boxTheta, E, U, Q, W]; ring

theorem omega3XIntegralMain_scaled_uniform (k : ℕ) {δ K τ : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1 / 2) (hK : 0 ≤ K) (hτ : 0 < τ) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
      ∀ s t : ℝ, 2 ≤ s → s ≤ t → t ≤ 10 →
        let W := convolutionWuWindows N Δ V
        let Q := (N : ℝ) ^ (1 / 2 - δ)
        omega3XIntegralMain N δ s t W * (K * wuSingularSeries N / log N) ≤
          ((1 + τ) * K / 4 * omega3XIntegralEnvelope s t) * boxTheta N Q W := by
  obtain ⟨T, hT4, hT⟩ := omega3X_trueLi_sharp_lower hτ
  refine ⟨T, hT4, ?_⟩
  intro N hN i Δ V hb s t hs hst ht
  exact omega3XIntegralMain_scaled_le (hT4.trans hN) hδ hδhi hb hs hst ht hK (hT N hN)

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.TruncatedSixthMassPacking

namespace Wu2008DoubleSieve

open Finset Real Filter

open scoped Classical Topology

open AnalyticNumberTheory.LargeSieve.Bombieri1965Richert418

noncomputable def truncatedSixthMassPacking (N : ℕ) (a b c d : ℝ) : Finset (ℕ × ℕ) :=
  range (truncatedSixthMassGridSize N a b) ×ˢ range (truncatedSixthMassGridSize N c d)

noncomputable def truncatedSixthMassPackingBox (N : ℕ) (a c : ℝ) (j : ℕ × ℕ) :
    Finset (ℕ × ℕ) :=
  truncatedSixthLowerBoxPairs N (truncatedSixthMassDelta N)
    (truncatedSixthMassGridPoint N a (j.1 + 1))
    (truncatedSixthMassGridPoint N c (j.2 + 1))

noncomputable def truncatedSixthMassPackingReciprocal (N : ℕ) (a b c d : ℝ) : ℝ :=
  ∑ j ∈ truncatedSixthMassPacking N a b c d,
    ∑ t ∈ truncatedSixthMassPackingBox N a c j, 1 / ((t.1 : ℝ) * t.2)

noncomputable def truncatedSixthMassPackingTheta (N : ℕ) (δ a b c d : ℝ) : ℝ :=
  ∑ j ∈ truncatedSixthMassPacking N a b c d,
    boxTheta N ((N : ℝ) ^ truncatedSixthLowerC δ)
      (convolutionWuWindows N (truncatedSixthMassDelta N)
        ![(N : ℝ) ^ truncatedSixthMassGridPoint N c (j.2 + 1),
          (N : ℝ) ^ truncatedSixthMassGridPoint N a (j.1 + 1)])

theorem truncatedSixthMass_packing_disjoint {N : ℕ} (hN : 1 < N) (a c : ℝ) :
    Pairwise (fun i j => Disjoint (truncatedSixthMassPackingBox N a c i)
      (truncatedSixthMassPackingBox N a c j)) := by
  intro i j hij
  apply Finset.disjoint_left.mpr
  intro p hi hj
  obtain ⟨hi1, hi2⟩ := mem_product.mp hi
  obtain ⟨hj1, hj2⟩ := mem_product.mp hj
  by_cases he : i.1 = j.1
  · have hne : i.2 ≠ j.2 := fun h => hij (Prod.ext he h)
    exact Finset.disjoint_left.mp (truncatedSixthMass_grid_disjoint hN c hne) hi2 hj2
  · exact Finset.disjoint_left.mp (truncatedSixthMass_grid_disjoint hN a he) hi1 hj1

theorem truncatedSixthMass_packing_reciprocal_eq {N : ℕ} (hN : 1 < N) (a b c d : ℝ) :
    truncatedSixthMassPackingReciprocal N a b c d =
      truncatedSixthMassPrimeSum N a (truncatedSixthMassTerminal N a b) *
        truncatedSixthMassPrimeSum N c (truncatedSixthMassTerminal N c d) := by
  unfold truncatedSixthMassPackingReciprocal truncatedSixthMassPacking
    truncatedSixthMassPackingBox truncatedSixthLowerBoxPairs truncatedSixthMassPrimeSum
  rw [truncatedSixthMass_grid_sum hN a b, truncatedSixthMass_grid_sum hN c d]
  simp only [sum_product, sum_mul, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [sum_comm]
  apply sum_congr rfl
  intro p _
  apply sum_congr rfl
  intro q _
  ring

theorem truncatedSixthMass_packing_reciprocal_tendsto {a b c d : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hc : 0 < c) (hcd : c ≤ d) :
    Tendsto (fun N => truncatedSixthMassPackingReciprocal N a b c d)
      atTop (𝓝 (log (b / a) * log (d / c))) := by
  apply ((truncatedSixthMass_trimmed_prime_tendsto ha hab).mul
    (truncatedSixthMass_trimmed_prime_tendsto hc hcd)).congr'
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with N hN
  exact (truncatedSixthMass_packing_reciprocal_eq (by omega) a b c d).symm

theorem truncatedSixthMass_packing_admissible {N : ℕ} {δ a b c d : ℝ}
    (hN : 1 < N) (hab : a ≤ b) (hcd : c ≤ d)
    (ha : truncatedSixthLowerAlpha ≤ a) (hc : truncatedSixthLowerBeta ≤ c)
    (hbd : truncatedSixthLowerAdmissibleRegion δ b d)
    {j : ℕ × ℕ} (hj : j ∈ truncatedSixthMassPacking N a b c d) :
    truncatedSixthLowerAdmissibleRegion δ
        (truncatedSixthMassGridPoint N a (j.1 + 1))
        (truncatedSixthMassGridPoint N c (j.2 + 1)) ∧
      (N : ℝ) ^ truncatedSixthLowerAlpha ≤
        (N : ℝ) ^ truncatedSixthMassGridPoint N a (j.1 + 1) / truncatedSixthMassDelta N ∧
      (N : ℝ) ^ truncatedSixthLowerBeta ≤
        (N : ℝ) ^ truncatedSixthMassGridPoint N c (j.2 + 1) / truncatedSixthMassDelta N := by
  obtain ⟨hj1, hj2⟩ := mem_product.mp hj
  have hx := truncatedSixthMass_grid_point_bounds hN hab (mem_range.mp hj1)
  have hy := truncatedSixthMass_grid_point_bounds hN hcd (mem_range.mp hj2)
  have hmonoA := (truncatedSixthMass_grid_point_mono hN a).monotone (Nat.le_succ j.1)
  have hmonoC := (truncatedSixthMass_grid_point_mono hN c).monotone (Nat.le_succ j.2)
  refine ⟨⟨⟨ha.trans (hx.1.trans hmonoA), hx.2.trans hbd.1.2.1,
    hc.trans (hy.1.trans hmonoC), hy.2.trans hbd.1.2.2.2.1,
    (add_le_add hx.2 hy.2).trans hbd.1.2.2.2.2⟩, hy.2.trans hbd.2⟩, ?_, ?_⟩
  · rw [truncatedSixthMass_grid_lower_endpoint hN]
    exact rpow_le_rpow_of_exponent_le (by exact_mod_cast hN.le) (ha.trans hx.1)
  · rw [truncatedSixthMass_grid_lower_endpoint hN]
    exact rpow_le_rpow_of_exponent_le (by exact_mod_cast hN.le) (hc.trans hy.1)

theorem truncatedSixthMass_box_theta_lower {N : ℕ} {δ a c x y Δ : ℝ}
    (hN : 4 ≤ N)
    (hxy : truncatedSixthLowerAdmissibleRegion δ x y)
    (ha : (N : ℝ) ^ a ≤ (N : ℝ) ^ x / Δ)
    (hc : (N : ℝ) ^ c ≤ (N : ℝ) ^ y / Δ) :
    (4 * logarithmicIntegral N * wuSingularSeries N /
        ((truncatedSixthLowerC δ - a - c) * log N)) *
      (∑ p ∈ truncatedSixthLowerBoxPairs N Δ x y, 1 / ((p.1 : ℝ) * p.2)) ≤
      boxTheta N ((N : ℝ) ^ truncatedSixthLowerC δ)
        (convolutionWuWindows N Δ ![(N : ℝ) ^ y, (N : ℝ) ^ x]) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hNR : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hlog := log_pos hNR
  have hC := wuSingularSeries_pos N (by omega)
  have hli : 0 ≤ logarithmicIntegral N :=
    (show (0 : ℝ) ≤ N / (2 * log N) by positivity).trans (box_trueLi_lower hN)
  have hW : convolutionWuWindows N Δ ![(N : ℝ) ^ y, (N : ℝ) ^ x] =
      ![primeWindow N ((N : ℝ) ^ y / Δ) ((N : ℝ) ^ y),
        primeWindow N ((N : ℝ) ^ x / Δ) ((N : ℝ) ^ x)] := by
    funext j
    fin_cases j <;> rfl
  unfold boxTheta
  rw [hW]
  have hsum :
      wuSingularSeries N / ((truncatedSixthLowerC δ - a - c) * log N) *
        (∑ p ∈ truncatedSixthLowerBoxPairs N Δ x y, 1 / ((p.1 : ℝ) * p.2)) ≤
      ∑ e ∈ boxConvolutionSupport
        ![primeWindow N ((N : ℝ) ^ y / Δ) ((N : ℝ) ^ y),
          primeWindow N ((N : ℝ) ^ x / Δ) ((N : ℝ) ^ x)],
        (convolutionCoeff
          ![primeWindow N ((N : ℝ) ^ y / Δ) ((N : ℝ) ^ y),
            primeWindow N ((N : ℝ) ^ x / Δ) ((N : ℝ) ^ x)] e : ℝ) *
          (wuSingularSeries (e * N) / ((Nat.totient e : ℝ) *
            log ((N : ℝ) ^ truncatedSixthLowerC δ / e))) := by
    rw [truncatedSixthLower_two_window_sum]
    unfold truncatedSixthLowerBoxPairs
    rw [mul_sum, sum_product, sum_product, sum_comm]
    apply sum_le_sum
    intro q hq
    apply sum_le_sum
    intro p hp
    have hp' := mem_primeWindow.mp hp
    have hq' := mem_primeWindow.mp hq
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp'.1.pos
    have hq0 : (0 : ℝ) < q := by exact_mod_cast hq'.1.pos
    have he0 : 0 < q * p := mul_pos hq'.1.pos hp'.1.pos
    have heR : (0 : ℝ) < (q * p : ℕ) := by exact_mod_cast he0
    have hlo : (N : ℝ) ^ (a + c) ≤ (q * p : ℕ) := by
      rw [Nat.cast_mul, rpow_add hN0, mul_comm (q : ℝ)]
      exact mul_le_mul (ha.trans hp'.2.2.1) (hc.trans hq'.2.2.1)
        (rpow_nonneg hN0.le _) hp0.le
    have hup : (q * p : ℕ) < (N : ℝ) ^ truncatedSixthLowerC δ := by
      have hprod : (q * p : ℕ) ≤ (N : ℝ) ^ (x + y) := by
        rw [Nat.cast_mul, rpow_add hN0, mul_comm (q : ℝ)]
        exact mul_le_mul hp'.2.2.2.le hq'.2.2.2.le hq0.le (rpow_nonneg hN0.le _)
      apply hprod.trans_lt (rpow_lt_rpow_of_exponent_lt hNR ?_)
      have hα := truncatedSixthLower_parameters.1
      linarith [hxy.1.2.2.2.2]
    have hlpos : 0 < log ((N : ℝ) ^ truncatedSixthLowerC δ / (q * p : ℕ)) :=
      log_pos ((one_lt_div heR).mpr hup)
    have hlup : log ((N : ℝ) ^ truncatedSixthLowerC δ / (q * p : ℕ)) ≤
        (truncatedSixthLowerC δ - a - c) * log N := by
      have hlogprod := log_le_log (rpow_pos_of_pos hN0 _) hlo
      rw [log_rpow hN0] at hlogprod
      rw [log_div (rpow_pos_of_pos hN0 _).ne' heR.ne', log_rpow hN0]
      nlinarith
    have htpos : (0 : ℝ) < Nat.totient (q * p) := by exact_mod_cast Nat.totient_pos.mpr he0
    have htot : (Nat.totient (q * p) : ℝ) ≤ (q * p : ℕ) := by exact_mod_cast Nat.totient_le (q * p)
    have hCmul := wuSingularSeries_le_mul (N := N) (d := q * p) (by omega) he0
    have hCmul0 : 0 ≤ wuSingularSeries (q * p * N) := (hC.trans_le hCmul).le
    calc
      _ = wuSingularSeries N / ((q * p : ℕ) *
          ((truncatedSixthLowerC δ - a - c) * log N)) := by
            push_cast
            simp only [div_eq_mul_inv, mul_inv]
            ring
      _ ≤ _ := by
        change _ ≤ wuSingularSeries (q * p * N) /
          ((Nat.totient (q * p) : ℝ) * log ((N : ℝ) ^ truncatedSixthLowerC δ / (q * p : ℕ)))
        gcongr
  have h := mul_le_mul_of_nonneg_left hsum (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hli)
  simpa only [div_eq_mul_inv, mul_assoc] using h

theorem truncatedSixthMass_packing_theta_lower {N : ℕ} {δ a b c d : ℝ}
    (hN : 4 ≤ N) (hab : a ≤ b) (hcd : c ≤ d)
    (ha : truncatedSixthLowerAlpha ≤ a) (hc : truncatedSixthLowerBeta ≤ c)
    (hbd : truncatedSixthLowerAdmissibleRegion δ b d) :
    (4 * logarithmicIntegral N * wuSingularSeries N /
      ((truncatedSixthLowerC δ - a - c) * log N)) *
        truncatedSixthMassPackingReciprocal N a b c d ≤
      truncatedSixthMassPackingTheta N δ a b c d := by
  unfold truncatedSixthMassPackingReciprocal truncatedSixthMassPackingTheta
  rw [mul_sum]
  apply sum_le_sum
  intro j hj
  have hgeom := truncatedSixthMass_packing_admissible (by omega) hab hcd ha hc hbd hj
  obtain ⟨hj1, hj2⟩ := mem_product.mp hj
  have hx := truncatedSixthMass_grid_point_bounds (by omega) hab (mem_range.mp hj1)
  have hy := truncatedSixthMass_grid_point_bounds (by omega) hcd (mem_range.mp hj2)
  apply truncatedSixthMass_box_theta_lower hN hgeom.1
  · rw [truncatedSixthMass_grid_lower_endpoint (by omega)]
    exact rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ N by omega)) hx.1
  · rw [truncatedSixthMass_grid_lower_endpoint (by omega)]
    exact rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ N by omega)) hy.1

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.TruncatedSixthMassRectangle

namespace Wu2008DoubleSieve

open Finset Real Filter

open scoped Classical Topology

open AnalyticNumberTheory.LargeSieve.Bombieri1965Richert418

noncomputable def truncatedSixthMassScale (N : ℕ) : ℝ :=
  wuSingularSeries N * N / log N ^ (2 : ℕ)

noncomputable def truncatedSixthMassRectangleCoefficient (δ a b c d : ℝ) : ℝ :=
  4 * (log (b / a) * log (d / c)) / (truncatedSixthLowerC δ - a - c)

theorem truncatedSixthMass_packing_theta_sharp {δ a b c d ε : ℝ}
    (hab : a ≤ b) (hcd : c ≤ d)
    (ha : truncatedSixthLowerAlpha ≤ a) (hc : truncatedSixthLowerBeta ≤ c)
    (hbd : truncatedSixthLowerAdmissibleRegion δ b d) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      (truncatedSixthMassRectangleCoefficient δ a b c d - ε) * truncatedSixthMassScale N ≤
        truncatedSixthMassPackingTheta N δ a b c d := by
  have ha0 := truncatedSixthLower_parameters.1.trans_le ha
  have hc0 := (truncatedSixthLower_parameters.1.trans
    truncatedSixthLower_parameters.2.1).trans_le hc
  have hL1 : 0 ≤ log (b / a) := log_nonneg ((one_le_div ha0).mpr hab)
  have hL2 : 0 ≤ log (d / c) := log_nonneg ((one_le_div hc0).mpr hcd)
  have hD : 0 < truncatedSixthLowerC δ - a - c := by
    have hα := truncatedSixthLower_parameters.1
    linarith [hbd.1.2.2.2.2]
  let K := truncatedSixthMassRectangleCoefficient δ a b c d
  have hK : 0 ≤ K := by dsimp [K, truncatedSixthMassRectangleCoefficient]; positivity
  let τ := ε / (4 * (K + 1))
  have hτ : 0 < τ := by dsimp [τ]; positivity
  have hτeq : τ * (4 * (K + 1)) = ε := div_mul_cancel₀ _ (by positivity)
  have hKτ : K * τ < ε / 2 := by nlinarith
  have hrat : K - ε / 2 < K / (1 + τ) := by
    apply (lt_div_iff₀ (by positivity : 0 < 1 + τ)).mpr
    nlinarith
  obtain ⟨T, hT4, hli⟩ := omega3X_trueLi_sharp_lower hτ
  have hmass := (truncatedSixthMass_packing_reciprocal_tendsto ha0 hab hc0 hcd).const_mul
    (4 / ((1 + τ) * (truncatedSixthLowerC δ - a - c)))
  have hlimit : 4 / ((1 + τ) * (truncatedSixthLowerC δ - a - c)) *
      (log (b / a) * log (d / c)) = K / (1 + τ) := by
    dsimp [K, truncatedSixthMassRectangleCoefficient]
    simp only [div_eq_mul_inv, mul_inv]
    ring
  rw [hlimit] at hmass
  have he := hmass.eventually (lt_mem_nhds (show K - ε < K / (1 + τ) by linarith))
  filter_upwards [he, eventually_ge_atTop T] with N hm hN
  have hN4 := hT4.trans hN
  have hNR : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hlog : 0 < log (N : ℝ) := log_pos (by exact_mod_cast (show 1 < N by omega))
  have hC := wuSingularSeries_pos N (by omega)
  have hR : 0 ≤ truncatedSixthMassPackingReciprocal N a b c d := by
    unfold truncatedSixthMassPackingReciprocal
    exact sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => by positivity))
  have hscale : 0 ≤ truncatedSixthMassScale N := by
    unfold truncatedSixthMassScale
    positivity
  change K - ε < 4 / ((1 + τ) * (truncatedSixthLowerC δ - a - c)) *
    truncatedSixthMassPackingReciprocal N a b c d at hm
  calc
    _ ≤ (4 / ((1 + τ) * (truncatedSixthLowerC δ - a - c)) *
        truncatedSixthMassPackingReciprocal N a b c d) * truncatedSixthMassScale N :=
      mul_le_mul_of_nonneg_right hm.le hscale
    _ = (4 * wuSingularSeries N /
        ((1 + τ) * (truncatedSixthLowerC δ - a - c) * log N) *
        truncatedSixthMassPackingReciprocal N a b c d) * ((N : ℝ) / log N) := by
      dsimp [truncatedSixthMassScale]
      simp only [div_eq_mul_inv, mul_inv]
      ring
    _ ≤ (4 * wuSingularSeries N /
        ((1 + τ) * (truncatedSixthLowerC δ - a - c) * log N) *
        truncatedSixthMassPackingReciprocal N a b c d) * ((1 + τ) * logarithmicIntegral N) :=
      mul_le_mul_of_nonneg_left (hli N hN) (by positivity)
    _ = (4 * logarithmicIntegral N * wuSingularSeries N /
        ((truncatedSixthLowerC δ - a - c) * log N)) *
        truncatedSixthMassPackingReciprocal N a b c d := by field_simp
    _ ≤ _ := truncatedSixthMass_packing_theta_lower hN4 hab hcd ha hc hbd

theorem truncatedSixthMass_packing_grid_parameter {N : ℕ} {δ a b c d s : ℝ}
    (hN : 1 < N) (hab : a ≤ b) (hcd : c ≤ d)
    (hs : s ≤ truncatedSixthLowerS δ b d)
    {j : ℕ × ℕ} (hj : j ∈ truncatedSixthMassPacking N a b c d) :
    s ≤ truncatedSixthLowerS δ
      (truncatedSixthMassGridPoint N a (j.1 + 1))
      (truncatedSixthMassGridPoint N c (j.2 + 1)) := by
  obtain ⟨hj1, hj2⟩ := mem_product.mp hj
  have hx := (truncatedSixthMass_grid_point_bounds hN hab (mem_range.mp hj1)).2
  have hy := (truncatedSixthMass_grid_point_bounds hN hcd (mem_range.mp hj2)).2
  apply hs.trans
  unfold truncatedSixthLowerS
  exact div_le_div_of_nonneg_right (by linarith) truncatedSixthLower_parameters.1.le

theorem truncatedSixthMass_packing_gain_count {δ η a b c d s : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1 / 100) (hη : 0 < η)
    (hab : a ≤ b) (hcd : c ≤ d)
    (ha : truncatedSixthLowerAlpha ≤ a) (hc : truncatedSixthLowerBeta ≤ c)
    (hbd : truncatedSixthLowerAdmissibleRegion δ b d)
    (hs2 : 2 ≤ s) (hs5 : s ≤ 5) (hs : s ≤ truncatedSixthLowerS δ b d) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      (wuLowerCoefficient s + wuImprovementLimit false δ s - η) *
        truncatedSixthMassPackingTheta N δ a b c d ≤
        ∑ j ∈ truncatedSixthMassPacking N a b c d,
          ∑ p ∈ truncatedSixthMassPackingBox N a c j,
            (sieveCount N (p.1 * p.2) N ((N : ℝ) ^ truncatedSixthLowerAlpha) : ℝ) := by
  obtain ⟨T, hT, hgain⟩ := truncatedSixthLower_finite_grid_gain hδ hδhi hη {s}
    (by intro t ht; simpa using Finset.mem_singleton.mp ht ▸ And.intro hs2 hs5)
  refine ⟨T, hT, ?_⟩
  intro N hN he
  have hN4 := hT.trans hN
  have hN1 : 1 < N := by omega
  unfold truncatedSixthMassPackingTheta
  rw [mul_sum]
  apply sum_le_sum
  intro j hj
  have hg := truncatedSixthMass_packing_admissible hN1 hab hcd ha hc hbd hj
  have hqlo : (N : ℝ) ^ truncatedSixthLowerAlpha ≤
      (N : ℝ) ^ truncatedSixthMassGridPoint N c (j.2 + 1) / truncatedSixthMassDelta N :=
    (rpow_le_rpow_of_exponent_le (by exact_mod_cast hN1.le)
      truncatedSixthLower_parameters.2.1.le).trans hg.2.2
  have h := hgain N hN he (truncatedSixthMassDelta N)
    (truncatedSixthMassGridPoint N a (j.1 + 1))
    (truncatedSixthMassGridPoint N c (j.2 + 1))
    (truncatedSixthMass_delta_legal hN1).2.1 (truncatedSixthMass_delta_legal hN1).2.2
    hg.1 hg.2.1 hqlo s (Finset.mem_singleton_self s)
    (truncatedSixthMass_packing_grid_parameter hN1 hab hcd hs hj)
  change _ ≤ _ at h
  apply h.trans_eq
  dsimp [truncatedSixthMassPackingBox, truncatedSixthLowerBoxPairs]
  rw [sum_product, sum_product, sum_comm]
  apply sum_congr rfl
  intro p _
  apply sum_congr rfl
  intro q _
  rw [mul_comm p q]

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.TruncatedSixthMassIntegrability

namespace Wu2008DoubleSieve

open Set Real Filter MeasureTheory

open scoped Classical Topology

open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne

noncomputable def truncatedSixthMassClip (s : ℝ) : ℝ := max 2 (min 5 s)

noncomputable def truncatedSixthMassEffective (δ s : ℝ) : ℝ :=
  wuLowerCoefficient (truncatedSixthMassClip s) +
    wuImprovementLimit false δ (truncatedSixthMassClip s)

noncomputable def truncatedSixthMassAKernel (δ : ℝ) (v : ℝ × ℝ) : ℝ :=
  if truncatedSixthLowerRegion δ v.1 v.2 then
    wuLowerCoefficient (truncatedSixthLowerS δ v.1 v.2) /
      (v.1 * v.2 * (truncatedSixthLowerC δ - v.1 - v.2)) else 0

noncomputable def truncatedSixthMassHKernel (δ : ℝ) (v : ℝ × ℝ) : ℝ :=
  if truncatedSixthLowerAdmissibleRegion δ v.1 v.2 then
    wuImprovementLimit false δ (truncatedSixthLowerS δ v.1 v.2) /
      (v.1 * v.2 * (truncatedSixthLowerC δ - v.1 - v.2)) else 0

noncomputable def truncatedSixthMassKernelBound : ℝ :=
  10 / (truncatedSixthLowerAlpha * truncatedSixthLowerBeta * (2 * truncatedSixthLowerAlpha))

theorem truncatedSixthMass_clip_bounds (s : ℝ) :
    truncatedSixthMassClip s ∈ Icc 2 5 := by
  exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

theorem truncatedSixthMass_clip_eq {s : ℝ} (hs : s ∈ Icc 2 5) :
    truncatedSixthMassClip s = s := by
  simp only [truncatedSixthMassClip, min_eq_right hs.2, max_eq_right hs.1]

theorem truncatedSixthMass_effective_monotone {δ : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1 / 100) :
    Monotone (truncatedSixthMassEffective δ) := by
  intro s t hst
  exact truncatedSixthLower_effective_monotone hδ hδhi
    (truncatedSixthMass_clip_bounds s) (truncatedSixthMass_clip_bounds t)
    (max_le_max_left 2 (min_le_min_left 5 hst))

theorem truncatedSixthMass_clipped_classical_continuous :
    Continuous (fun s => wuLowerCoefficient (truncatedSixthMassClip s)) := by
  apply continuousOn_wuLowerCoefficient.comp_continuous
    (show Continuous truncatedSixthMassClip by unfold truncatedSixthMassClip; fun_prop)
  intro s
  have h := (truncatedSixthMass_clip_bounds s).1
  exact (by linarith : 0 < truncatedSixthMassClip s)

theorem truncatedSixthMass_regions_measurable (δ : ℝ) :
    MeasurableSet {v : ℝ × ℝ | truncatedSixthLowerRegion δ v.1 v.2} ∧
      MeasurableSet {v : ℝ × ℝ | truncatedSixthLowerAdmissibleRegion δ v.1 v.2} := by
  have hR : MeasurableSet {v : ℝ × ℝ | truncatedSixthLowerRegion δ v.1 v.2} := by
    unfold truncatedSixthLowerRegion
    exact (measurableSet_le measurable_const measurable_fst).inter
      ((measurableSet_le measurable_fst measurable_const).inter
      ((measurableSet_le measurable_const measurable_snd).inter
      ((measurableSet_le measurable_snd measurable_const).inter
        (measurableSet_le (measurable_fst.add measurable_snd) measurable_const))))
  exact ⟨hR, hR.inter (measurableSet_le measurable_snd measurable_const)⟩

theorem truncatedSixthMass_kernels_measurable {δ : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1 / 100) :
    Measurable (truncatedSixthMassAKernel δ) ∧ Measurable (truncatedSixthMassHKernel δ) := by
  classical
  have hs : Measurable (fun v : ℝ × ℝ => truncatedSixthLowerS δ v.1 v.2) := by
    unfold truncatedSixthLowerS
    fun_prop
  have hd : Measurable (fun v : ℝ × ℝ =>
      v.1 * v.2 * (truncatedSixthLowerC δ - v.1 - v.2)) := by fun_prop
  have ha := truncatedSixthMass_clipped_classical_continuous.measurable.comp hs
  have he := (truncatedSixthMass_effective_monotone hδ hδhi).measurable.comp hs
  have hma : Measurable (fun v : ℝ × ℝ =>
      if truncatedSixthLowerRegion δ v.1 v.2 then
        wuLowerCoefficient (truncatedSixthMassClip (truncatedSixthLowerS δ v.1 v.2)) /
          (v.1 * v.2 * (truncatedSixthLowerC δ - v.1 - v.2)) else 0) :=
    (ha.div hd).ite (truncatedSixthMass_regions_measurable δ).1 measurable_const
  have hmh : Measurable (fun v : ℝ × ℝ =>
      if truncatedSixthLowerAdmissibleRegion δ v.1 v.2 then
        (truncatedSixthMassEffective δ (truncatedSixthLowerS δ v.1 v.2) -
          wuLowerCoefficient (truncatedSixthMassClip (truncatedSixthLowerS δ v.1 v.2))) /
          (v.1 * v.2 * (truncatedSixthLowerC δ - v.1 - v.2)) else 0) :=
    ((he.sub ha).div hd).ite (truncatedSixthMass_regions_measurable δ).2 measurable_const
  constructor
  · convert hma using 1
    funext v
    dsimp [truncatedSixthMassAKernel]
    split_ifs with hv
    · rw [truncatedSixthMass_clip_eq
        (truncatedSixthLower_region_bounds hδ.le hv).2.2.2]
    · rfl
  · convert hmh using 1
    funext v
    dsimp [truncatedSixthMassHKernel, truncatedSixthMassEffective]
    split_ifs with hv
    · rw [truncatedSixthMass_clip_eq
        (truncatedSixthLower_region_bounds hδ.le hv.1).2.2.2]
      ring
    · rfl

theorem truncatedSixthMass_kernels_bounds {δ : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1 / 100) (v : ℝ × ℝ) :
    (0 ≤ truncatedSixthMassAKernel δ v ∧
      truncatedSixthMassAKernel δ v ≤ truncatedSixthMassKernelBound) ∧
    (0 ≤ truncatedSixthMassHKernel δ v ∧
      truncatedSixthMassHKernel δ v ≤ truncatedSixthMassKernelBound) := by
  have hα := truncatedSixthLower_parameters.1
  have hβ := hα.trans truncatedSixthLower_parameters.2.1
  have hK : 0 ≤ truncatedSixthMassKernelBound := by
    unfold truncatedSixthMassKernelBound
    positivity
  have hpoint (hr : truncatedSixthLowerRegion δ v.1 v.2) :
      0 ≤ wuLowerCoefficient (truncatedSixthLowerS δ v.1 v.2) ∧
      wuLowerCoefficient (truncatedSixthLowerS δ v.1 v.2) ≤ 10 ∧
      0 ≤ wuImprovementLimit false δ (truncatedSixthLowerS δ v.1 v.2) ∧
      wuImprovementLimit false δ (truncatedSixthLowerS δ v.1 v.2) ≤ 10 ∧
      0 < v.1 * v.2 * (truncatedSixthLowerC δ - v.1 - v.2) ∧
      truncatedSixthLowerAlpha * truncatedSixthLowerBeta * (2 * truncatedSixthLowerAlpha) ≤
        v.1 * v.2 * (truncatedSixthLowerC δ - v.1 - v.2) := by
    have hb := truncatedSixthLower_region_bounds hδ.le hr
    have hs0 : 0 ≤ truncatedSixthLowerS δ v.1 v.2 := by linarith [hb.2.2.2.1]
    have hf := jr1965f_nonneg (show 0 < truncatedSixthLowerS δ v.1 v.2 by linarith [hb.2.2.2.1])
    have ha0 : 0 ≤ wuLowerCoefficient (truncatedSixthLowerS δ v.1 v.2) := by
      unfold wuLowerCoefficient
      positivity
    have hh := wuImprovementLimit_nonneg false (s := truncatedSixthLowerS δ v.1 v.2) hδ (by linarith)
      (by linarith [hb.2.2.2.1]) (by linarith [hb.2.2.2.2])
    have he := (truncatedSixthLower_effective_bounds hδ hδhi hb.2.2.2).2
    refine ⟨ha0, by linarith, hh, by linarith, ?_, ?_⟩
    · exact mul_pos (mul_pos hb.1 hb.2.1) ((by positivity : 0 < 2 * truncatedSixthLowerAlpha).trans_le hb.2.2.1)
    · exact mul_le_mul (mul_le_mul hr.1 hr.2.2.1 hβ.le hb.1.le)
        hb.2.2.1 (by positivity) (mul_nonneg hb.1.le hb.2.1.le)
  constructor
  · unfold truncatedSixthMassAKernel
    split_ifs with hv
    · obtain ⟨ha0, ha10, _, _, hd0, hd⟩ := hpoint hv
      refine ⟨div_nonneg ha0 hd0.le, ?_⟩
      exact div_le_div₀ (by norm_num) ha10 (by positivity) hd
    · exact ⟨le_rfl, hK⟩
  · unfold truncatedSixthMassHKernel
    split_ifs with hv
    · obtain ⟨_, _, hh0, hh10, hd0, hd⟩ := hpoint hv.1
      refine ⟨div_nonneg hh0 hd0.le, ?_⟩
      exact div_le_div₀ (by norm_num) hh10 (by positivity) hd
    · exact ⟨le_rfl, hK⟩

theorem truncatedSixthMass_kernels_integrable {δ : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1 / 100) :
    Integrable (truncatedSixthMassAKernel δ) ∧ Integrable (truncatedSixthMassHKernel δ) := by
  let R : Set (ℝ × ℝ) := Icc truncatedSixthLowerAlpha truncatedSixthLowerBeta ×ˢ
    Icc truncatedSixthLowerBeta truncatedSixthLowerSigma
  have hfin : volume R ≠ ⊤ := (isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne
  have hsubA : Function.support (truncatedSixthMassAKernel δ) ⊆ R := by
    intro v hv
    by_cases h : truncatedSixthLowerRegion δ v.1 v.2
    · exact ⟨⟨h.1, h.2.1⟩, ⟨h.2.2.1, h.2.2.2.1⟩⟩
    · exact False.elim (hv (by simp [truncatedSixthMassAKernel, h]))
  have hsubH : Function.support (truncatedSixthMassHKernel δ) ⊆ R := by
    intro v hv
    by_cases h : truncatedSixthLowerAdmissibleRegion δ v.1 v.2
    · exact ⟨⟨h.1.1, h.1.2.1⟩, ⟨h.1.2.2.1, h.1.2.2.2.1⟩⟩
    · exact False.elim (hv (by simp [truncatedSixthMassHKernel, h]))
  have hm := truncatedSixthMass_kernels_measurable hδ hδhi
  constructor
  · apply (integrableOn_iff_integrable_of_support_subset hsubA).mp
    apply Measure.integrableOn_of_bounded hfin hm.1.aestronglyMeasurable
    filter_upwards [] with v
    simpa only [Real.norm_eq_abs, abs_of_nonneg (truncatedSixthMass_kernels_bounds hδ hδhi v).1.1]
      using (truncatedSixthMass_kernels_bounds hδ hδhi v).1.2
  · apply (integrableOn_iff_integrable_of_support_subset hsubH).mp
    apply Measure.integrableOn_of_bounded hfin hm.2.aestronglyMeasurable
    filter_upwards [] with v
    simpa only [Real.norm_eq_abs, abs_of_nonneg (truncatedSixthMass_kernels_bounds hδ hδhi v).2.1]
      using (truncatedSixthMass_kernels_bounds hδ hδhi v).2.2

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.TruncatedSixthMassIntegral

namespace Wu2008DoubleSieve

open Set Real Filter MeasureTheory

open scoped Classical Topology

noncomputable def truncatedSixthMassWedgeKernel (δ : ℝ) : (ℝ × ℝ) → ℝ :=
  {v | truncatedSixthLowerWedge δ v.1 v.2}.indicator (truncatedSixthMassAKernel δ)

noncomputable def truncatedSixthMassAdmissibleKernel (δ : ℝ) : (ℝ × ℝ) → ℝ :=
  {v | truncatedSixthLowerAdmissibleRegion δ v.1 v.2}.indicator
    (fun v => truncatedSixthMassAKernel δ v + truncatedSixthMassHKernel δ v)

theorem truncatedSixthMass_integral_eq_interval {f : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hs : Function.support f ⊆ Icc a b) :
    (∫ x, f x) = ∫ x in a..b, f x := by
  rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc]
  apply (setIntegral_eq_integral_of_forall_compl_eq_zero ?_).symm
  intro x hx
  by_contra h
  exact hx (hs h)

theorem truncatedSixthMass_literal_integrals {δ : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1 / 100) :
    truncatedSixthLowerFdelta δ = 4 * ∫ v : ℝ × ℝ, truncatedSixthMassAKernel δ v ∧
      truncatedSixthLowerHadmdelta δ = 4 * ∫ v : ℝ × ℝ, truncatedSixthMassHKernel δ v := by
  have hp := truncatedSixthLower_parameters
  have hA : Integrable (truncatedSixthMassAKernel δ) :=
    (truncatedSixthMass_kernels_integrable hδ hδhi).1
  have hH : Integrable (truncatedSixthMassHKernel δ) :=
    (truncatedSixthMass_kernels_integrable hδ hδhi).2
  have hinnerA (x : ℝ) : Function.support (fun y => truncatedSixthMassAKernel δ (x, y)) ⊆
      Icc truncatedSixthLowerBeta truncatedSixthLowerSigma := by
    intro y hy
    by_cases h : truncatedSixthLowerRegion δ x y
    · exact ⟨h.2.2.1, h.2.2.2.1⟩
    · exact False.elim (hy (by simp [truncatedSixthMassAKernel, h]))
  have hinnerH (x : ℝ) : Function.support (fun y => truncatedSixthMassHKernel δ (x, y)) ⊆
      Icc truncatedSixthLowerBeta truncatedSixthLowerSigma := by
    intro y hy
    by_cases h : truncatedSixthLowerAdmissibleRegion δ x y
    · exact ⟨h.1.2.2.1, h.1.2.2.2.1⟩
    · exact False.elim (hy (by simp [truncatedSixthMassHKernel, h]))
  have houterA : Function.support (fun x => ∫ y, truncatedSixthMassAKernel δ (x, y)) ⊆
      Icc truncatedSixthLowerAlpha truncatedSixthLowerBeta := by
    intro x hx
    by_contra h
    apply hx
    change (∫ y, truncatedSixthMassAKernel δ (x, y)) = 0
    have he : (fun y => truncatedSixthMassAKernel δ (x, y)) = 0 := by
      funext y
      have hn : ¬truncatedSixthLowerRegion δ x y := fun hr => h ⟨hr.1, hr.2.1⟩
      simp [truncatedSixthMassAKernel, hn]
    rw [he]
    simp
  have houterH : Function.support (fun x => ∫ y, truncatedSixthMassHKernel δ (x, y)) ⊆
      Icc truncatedSixthLowerAlpha truncatedSixthLowerBeta := by
    intro x hx
    by_contra h
    apply hx
    change (∫ y, truncatedSixthMassHKernel δ (x, y)) = 0
    have he : (fun y => truncatedSixthMassHKernel δ (x, y)) = 0 := by
      funext y
      have hn : ¬truncatedSixthLowerAdmissibleRegion δ x y := fun hr => h ⟨hr.1.1, hr.1.2.1⟩
      simp [truncatedSixthMassHKernel, hn]
    rw [he]
    simp
  constructor
  · rw [show (∫ v : ℝ × ℝ, truncatedSixthMassAKernel δ v) =
        ∫ x, ∫ y, truncatedSixthMassAKernel δ (x, y) from integral_prod _ hA,
      truncatedSixthMass_integral_eq_interval hp.2.1.le houterA]
    simp_rw [truncatedSixthMass_integral_eq_interval hp.2.2.1.le (hinnerA _)]
    rfl
  · rw [show (∫ v : ℝ × ℝ, truncatedSixthMassHKernel δ v) =
        ∫ x, ∫ y, truncatedSixthMassHKernel δ (x, y) from integral_prod _ hH,
      truncatedSixthMass_integral_eq_interval hp.2.1.le houterH]
    simp_rw [truncatedSixthMass_integral_eq_interval hp.2.2.1.le (hinnerH _)]
    rfl

theorem truncatedSixthMass_disjoint_kernel_identity (δ : ℝ) (v : ℝ × ℝ) :
    truncatedSixthMassAKernel δ v + truncatedSixthMassHKernel δ v =
      truncatedSixthMassWedgeKernel δ v + truncatedSixthMassAdmissibleKernel δ v := by
  by_cases hr : truncatedSixthLowerRegion δ v.1 v.2
  · by_cases hy : v.2 ≤ truncatedSixthLowerC δ / 2
    · have ha : truncatedSixthLowerAdmissibleRegion δ v.1 v.2 := ⟨hr, hy⟩
      have hw : ¬truncatedSixthLowerWedge δ v.1 v.2 := fun h => (not_lt_of_ge hy) h.2
      simp [truncatedSixthMassWedgeKernel, truncatedSixthMassAdmissibleKernel, ha, hw]
    · have hw : truncatedSixthLowerWedge δ v.1 v.2 := ⟨hr, lt_of_not_ge hy⟩
      have ha : ¬truncatedSixthLowerAdmissibleRegion δ v.1 v.2 := fun h => hy h.2
      simp [truncatedSixthMassWedgeKernel, truncatedSixthMassAdmissibleKernel,
        truncatedSixthMassHKernel, ha, hw]
  · have ha : ¬truncatedSixthLowerAdmissibleRegion δ v.1 v.2 := fun h => hr h.1
    have hw : ¬truncatedSixthLowerWedge δ v.1 v.2 := fun h => hr h.1
    simp [truncatedSixthMassWedgeKernel, truncatedSixthMassAdmissibleKernel,
      truncatedSixthMassAKernel, truncatedSixthMassHKernel, hr, ha, hw]

theorem truncatedSixthMass_disjoint_integrable {δ : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1 / 100) :
    Integrable (truncatedSixthMassWedgeKernel δ) ∧
      Integrable (truncatedSixthMassAdmissibleKernel δ) := by
  have hi := truncatedSixthMass_kernels_integrable hδ hδhi
  have hm := truncatedSixthMass_regions_measurable δ
  exact ⟨hi.1.indicator (hm.1.inter (measurableSet_lt measurable_const measurable_snd)),
    (hi.1.add hi.2).indicator hm.2⟩

theorem truncatedSixthMass_literal_disjoint_integral {δ : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1 / 100) :
    truncatedSixthLowerFdelta δ + truncatedSixthLowerHadmdelta δ =
      4 * (∫ v : ℝ × ℝ, truncatedSixthMassWedgeKernel δ v) +
      4 * (∫ v : ℝ × ℝ, truncatedSixthMassAdmissibleKernel δ v) := by
  have hi := truncatedSixthMass_kernels_integrable hδ hδhi
  have hj := truncatedSixthMass_disjoint_integrable hδ hδhi
  rw [(truncatedSixthMass_literal_integrals hδ hδhi).1,
    (truncatedSixthMass_literal_integrals hδ hδhi).2, ← mul_add, ← integral_add hi.1 hi.2]
  simp_rw [truncatedSixthMass_disjoint_kernel_identity]
  rw [integral_add hj.1 hj.2, mul_add]

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.TruncatedSixthMassContinuity

namespace Wu2008DoubleSieve

open Set Real Filter MeasureTheory

open scoped Classical Topology

noncomputable def truncatedSixthMassDenominator (δ : ℝ) (v : ℝ × ℝ) : ℝ :=
  max truncatedSixthLowerAlpha v.1 * max truncatedSixthLowerBeta v.2 *
    max (2 * truncatedSixthLowerAlpha) (truncatedSixthLowerC δ - v.1 - v.2)

theorem truncatedSixthMass_denominator_pos (δ : ℝ) (v : ℝ × ℝ) :
    0 < truncatedSixthMassDenominator δ v := by
  have hα := truncatedSixthLower_parameters.1
  have hβ := hα.trans truncatedSixthLower_parameters.2.1
  exact mul_pos (mul_pos (hα.trans_le (le_max_left _ _)) (hβ.trans_le (le_max_left _ _)))
    ((mul_pos (by norm_num : (0 : ℝ) < 2) hα).trans_le (le_max_left _ _))

theorem truncatedSixthMass_denominator_eq {δ : ℝ} {v : ℝ × ℝ}
    (hδ : 0 ≤ δ) (hv : truncatedSixthLowerRegion δ v.1 v.2) :
    truncatedSixthMassDenominator δ v =
      v.1 * v.2 * (truncatedSixthLowerC δ - v.1 - v.2) := by
  simp only [truncatedSixthMassDenominator, max_eq_right hv.1,
    max_eq_right hv.2.2.1,
    max_eq_right (truncatedSixthLower_region_bounds hδ hv).2.2.1]

theorem truncatedSixthMass_regions_convex (δ : ℝ) :
    Convex ℝ {v : ℝ × ℝ | truncatedSixthLowerRegion δ v.1 v.2} ∧
      Convex ℝ {v : ℝ × ℝ | truncatedSixthLowerAdmissibleRegion δ v.1 v.2} := by
  have hR : Convex ℝ {v : ℝ × ℝ | truncatedSixthLowerRegion δ v.1 v.2} := by
    intro v hv w hw A B hA hB hsum
    have hlo {l x y : ℝ} (hx : l ≤ x) (hy : l ≤ y) : l ≤ A * x + B * y := by
      calc
        l = A * l + B * l := by rw [← add_mul, hsum, one_mul]
        _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hx hA) (mul_le_mul_of_nonneg_left hy hB)
    have hhi {u x y : ℝ} (hx : x ≤ u) (hy : y ≤ u) : A * x + B * y ≤ u := by
      calc
        _ ≤ A * u + B * u := by
          exact add_le_add (mul_le_mul_of_nonneg_left hx hA) (mul_le_mul_of_nonneg_left hy hB)
        _ = u := by rw [← add_mul, hsum, one_mul]
    change truncatedSixthLowerRegion δ (A * v.1 + B * w.1) (A * v.2 + B * w.2)
    refine ⟨hlo hv.1 hw.1, hhi hv.2.1 hw.2.1, hlo hv.2.2.1 hw.2.2.1,
      hhi hv.2.2.2.1 hw.2.2.2.1, ?_⟩
    nlinarith [hhi hv.2.2.2.2 hw.2.2.2.2]
  refine ⟨hR, ?_⟩
  intro v hv w hw A B hA hB hsum
  refine ⟨hR hv.1 hw.1 hA hB hsum, ?_⟩
  change A * v.2 + B * w.2 ≤ truncatedSixthLowerC δ / 2
  calc
    _ ≤ A * (truncatedSixthLowerC δ / 2) + B * (truncatedSixthLowerC δ / 2) := by
      exact add_le_add (mul_le_mul_of_nonneg_left hv.2 hA) (mul_le_mul_of_nonneg_left hw.2 hB)
    _ = _ := by rw [← add_mul, hsum, one_mul]

theorem truncatedSixthMass_monotone_affine_ae {g : ℝ → ℝ} (hg : Monotone g)
    (c α : ℝ) (hα : α ≠ 0) :
    ∀ᵐ v : ℝ × ℝ, ContinuousAt g ((c - v.1 - v.2) / α) := by
  have hcount : {s : ℝ | ¬ ContinuousAt g s}.Countable := hg.countable_not_continuousAt
  have hs : Measurable (fun v : ℝ × ℝ => (c - v.1 - v.2) / α) := by
    fun_prop
  have hm : MeasurableSet {v : ℝ × ℝ |
      ContinuousAt g ((c - v.1 - v.2) / α)} :=
    (measurableSet_of_continuousAt g).preimage hs
  change ∀ᵐ v : ℝ × ℝ ∂(volume.prod volume),
    ContinuousAt g ((c - v.1 - v.2) / α)
  rw [Measure.ae_prod_iff_ae_ae hm]
  apply Eventually.of_forall
  intro x
  have hinj : Function.Injective (fun y : ℝ => (c - x - y) / α) := by
    intro u v huv
    have h := (div_left_inj₀ hα).mp huv
    linarith
  have hc : {y : ℝ | ¬ ContinuousAt g ((c - x - y) / α)}.Countable :=
    hcount.preimage (f := fun y : ℝ => (c - x - y) / α) hinj
  exact ae_iff.mpr (hc.measure_zero volume)

theorem truncatedSixthMass_effective_pullback_ae {δ : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1 / 100) :
    ∀ᵐ v : ℝ × ℝ,
      ContinuousAt (truncatedSixthMassEffective δ) (truncatedSixthLowerS δ v.1 v.2) :=
  truncatedSixthMass_monotone_affine_ae (truncatedSixthMass_effective_monotone hδ hδhi)
    _ _ truncatedSixthLower_parameters.1.ne'

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.Gamma5GainRectangleIntegral

namespace Wu2008DoubleSieve

open Set Real Filter MeasureTheory

open scoped Classical Topology Interval

theorem gamma5Gain_moving_integral {X : Type*} [TopologicalSpace X]
    {f : X → ℝ → ℝ} {l h : X → ℝ}
    (hf : Continuous f.uncurry) (hl : Continuous l) (hh : Continuous h) :
    Continuous (fun x => ∫ v in l x..h x, f x v) := by
  have hhi := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (μ := volume) (a₀ := 0) hf hh
  have hlo := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (μ := volume) (a₀ := 0) hf hl
  convert hhi.sub hlo using 1
  ext x
  exact (intervalIntegral.integral_interval_sub_left
    ((hf.uncurry_left x).intervalIntegrable 0 (h x))
    ((hf.uncurry_left x).intervalIntegrable 0 (l x))).symm

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.Gamma5GainMass

namespace Wu2008DoubleSieve

open Finset Set Real Filter

open scoped Classical Topology

open AnalyticNumberTheory.LargeSieve.Bombieri1965Richert418

theorem gamma5Gain_coordinate_window {N p : ℕ} {R A B : ℝ}
    (hR : 1 < R) (hp : p.Prime) (hpN : p.Coprime N)
    (hA : A ≤ gamma5MassCoordinate R p) (hB : gamma5MassCoordinate R p < B) :
    p ∈ primeWindow N (R ^ A) (R ^ B) := by
  have hR0 : 0 < R := by linarith
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  refine mem_primeWindow.mpr ⟨hp, hpN, ?_, ?_⟩
  · apply (log_le_log_iff (rpow_pos_of_pos hR0 _) hp0).mp
    rw [log_rpow hR0]
    exact (le_div_iff₀ (log_pos hR)).mp hA
  · apply (log_lt_log_iff hp0 (rpow_pos_of_pos hR0 _)).mp
    rw [log_rpow hR0]
    exact (div_lt_iff₀ (log_pos hR)).mp hB

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.TruncatedSixthMassFamily

namespace Wu2008DoubleSieve

open Finset Real Filter

open scoped Classical Topology

theorem truncatedSixthMass_grid_window_subset {N j : ℕ} {a b : ℝ}
    (hN : 1 < N) (hab : a ≤ b) (hj : j < truncatedSixthMassGridSize N a b) :
    primeWindow N
        ((N : ℝ) ^ truncatedSixthMassGridPoint N a (j + 1) / truncatedSixthMassDelta N)
        ((N : ℝ) ^ truncatedSixthMassGridPoint N a (j + 1)) ⊆
      primeWindow N ((N : ℝ) ^ a) ((N : ℝ) ^ b) := by
  intro p hp
  obtain ⟨hp0, hpc, hlo, hhi⟩ := mem_primeWindow.mp hp
  have hg := truncatedSixthMass_grid_point_bounds hN hab hj
  rw [truncatedSixthMass_grid_lower_endpoint hN] at hlo
  refine mem_primeWindow.mpr ⟨hp0, hpc, ?_, ?_⟩
  · exact (rpow_le_rpow_of_exponent_le (by exact_mod_cast hN.le) hg.1).trans hlo
  · exact hhi.trans_le (rpow_le_rpow_of_exponent_le (by exact_mod_cast hN.le) hg.2)

theorem truncatedSixthMass_packing_box_subset {N : ℕ} {a b c d : ℝ}
    (hN : 1 < N) (hab : a ≤ b) (hcd : c ≤ d) {j : ℕ × ℕ}
    (hj : j ∈ truncatedSixthMassPacking N a b c d) :
    truncatedSixthMassPackingBox N a c j ⊆
      primeWindow N ((N : ℝ) ^ a) ((N : ℝ) ^ b) ×ˢ
        primeWindow N ((N : ℝ) ^ c) ((N : ℝ) ^ d) := by
  obtain ⟨hj1, hj2⟩ := mem_product.mp hj
  intro p hp
  obtain ⟨hp1, hp2⟩ := mem_product.mp hp
  exact mem_product.mpr
    ⟨truncatedSixthMass_grid_window_subset hN hab (mem_range.mp hj1) hp1,
      truncatedSixthMass_grid_window_subset hN hcd (mem_range.mp hj2) hp2⟩

theorem truncatedSixthMass_rectangle_disjoint {N : ℕ} {a b c d a' b' c' d' : ℝ}
    (hN : 1 < N) (hsep : b ≤ a' ∨ b' ≤ a ∨ d ≤ c' ∨ d' ≤ c) :
    Disjoint
      (primeWindow N ((N : ℝ) ^ a) ((N : ℝ) ^ b) ×ˢ
        primeWindow N ((N : ℝ) ^ c) ((N : ℝ) ^ d))
      (primeWindow N ((N : ℝ) ^ a') ((N : ℝ) ^ b') ×ˢ
        primeWindow N ((N : ℝ) ^ c') ((N : ℝ) ^ d')) := by
  apply Finset.disjoint_left.mpr
  intro p hp hq
  obtain ⟨hp1, hp2⟩ := mem_product.mp hp
  obtain ⟨hq1, hq2⟩ := mem_product.mp hq
  have hcontra {u v : ℝ} {p : ℕ} (huv : u ≤ v)
      (hu : (p : ℝ) < (N : ℝ) ^ u) (hv : (N : ℝ) ^ v ≤ p) : False :=
    (not_lt_of_ge (hv.trans' (rpow_le_rpow_of_exponent_le (by exact_mod_cast hN.le) huv))) hu
  rcases hsep with h | h | h | h
  · exact hcontra h (mem_primeWindow.mp hp1).2.2.2 (mem_primeWindow.mp hq1).2.2.1
  · exact hcontra h (mem_primeWindow.mp hq1).2.2.2 (mem_primeWindow.mp hp1).2.2.1
  · exact hcontra h (mem_primeWindow.mp hp2).2.2.2 (mem_primeWindow.mp hq2).2.2.1
  · exact hcontra h (mem_primeWindow.mp hq2).2.2.2 (mem_primeWindow.mp hp2).2.2.1

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.TruncatedSixthMassFamilySharp

namespace Wu2008DoubleSieve

open Finset Real Filter

open scoped Classical Topology

theorem truncatedSixthMass_family_theta_sharp {δ ε : ℝ}
    (hε : 0 < ε) (K : Finset ℕ) (a b c d w : ℕ → ℝ)
    (hg : ∀ k ∈ K, a k ≤ b k ∧ c k ≤ d k ∧
      truncatedSixthLowerAlpha ≤ a k ∧ truncatedSixthLowerBeta ≤ c k ∧
      truncatedSixthLowerAdmissibleRegion δ (b k) (d k))
    (hw : ∀ k ∈ K, 0 ≤ w k) :
    ∀ᶠ N : ℕ in atTop,
      ((∑ k ∈ K, w k * truncatedSixthMassRectangleCoefficient δ (a k) (b k) (c k) (d k)) - ε) *
        truncatedSixthMassScale N ≤
      ∑ k ∈ K, w k * truncatedSixthMassPackingTheta N δ (a k) (b k) (c k) (d k) := by
  let e := ε / (K.card + 1 : ℝ)
  have he : 0 < e := by dsimp [e]; positivity
  have hpoint (k : ℕ) (hk : k ∈ K) : ∀ᶠ N : ℕ in atTop,
      (w k * truncatedSixthMassRectangleCoefficient δ (a k) (b k) (c k) (d k) - e) *
          truncatedSixthMassScale N ≤
        w k * truncatedSixthMassPackingTheta N δ (a k) (b k) (c k) (d k) := by
    have hw0 := hw k hk
    have hwp : 0 < w k + 1 := by linarith
    have hgeom := hg k hk
    filter_upwards [truncatedSixthMass_packing_theta_sharp hgeom.1 hgeom.2.1 hgeom.2.2.1
      hgeom.2.2.2.1 hgeom.2.2.2.2 (div_pos he hwp), eventually_ge_atTop (4 : ℕ)] with N hmass hN
    have hB : 0 ≤ truncatedSixthMassScale N := by
      unfold truncatedSixthMassScale
      exact div_nonneg (mul_nonneg (wuSingularSeries_pos N (by omega)).le (Nat.cast_nonneg N))
        (sq_nonneg _)
    have hpay : w k * (e / (w k + 1)) ≤ e := by
      rw [← mul_div_assoc, div_le_iff₀ hwp]
      nlinarith
    have hscaled := mul_le_mul_of_nonneg_left hmass hw0
    have hpaid := mul_le_mul_of_nonneg_right hpay hB
    nlinarith
  filter_upwards [(eventually_all_finset K).mpr hpoint, eventually_ge_atTop (4 : ℕ)] with N hall hN
  have hB : 0 ≤ truncatedSixthMassScale N := by
    unfold truncatedSixthMassScale
    exact div_nonneg (mul_nonneg (wuSingularSeries_pos N (by omega)).le (Nat.cast_nonneg N))
      (sq_nonneg _)
  have hsum := sum_le_sum (fun k hk => hall k hk)
  rw [← sum_mul, sum_sub_distrib, sum_const, nsmul_eq_mul] at hsum
  have hpay : (K.card : ℝ) * e ≤ ε := by
    dsimp [e]
    rw [← mul_div_assoc, div_le_iff₀ (by positivity : (0 : ℝ) < K.card + 1)]
    nlinarith
  exact (mul_le_mul_of_nonneg_right (by linarith) hB).trans hsum

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.TruncatedSixthClosureGrid

namespace Wu2008DoubleSieve

open Finset Set Real Filter MeasureTheory

open scoped Classical Topology

noncomputable def truncatedSixthClosureLo (n i : ℕ) : ℝ := i / (n + 1 : ℕ)

noncomputable def truncatedSixthClosureHi (n i : ℕ) : ℝ := (i + 1 : ℕ) / (n + 1 : ℕ)

noncomputable def truncatedSixthClosureIndex (n : ℕ) (x : ℝ) : ℕ := ⌊(n + 1 : ℕ) * x⌋₊

noncomputable def truncatedSixthClosureCells (n : ℕ) : Finset (ℕ × ℕ) :=
  range (n + 1) ×ˢ range (n + 1)

noncomputable def truncatedSixthClosureCell (n : ℕ) (j : ℕ × ℕ) : Set (ℝ × ℝ) :=
  Set.Ico (truncatedSixthClosureLo n j.1) (truncatedSixthClosureHi n j.1) ×ˢ
    Set.Ico (truncatedSixthClosureLo n j.2) (truncatedSixthClosureHi n j.2)

noncomputable def truncatedSixthClosureLower (n : ℕ) (j : ℕ × ℕ) : ℝ × ℝ :=
  (truncatedSixthClosureLo n j.1, truncatedSixthClosureLo n j.2)

noncomputable def truncatedSixthClosureUpper (n : ℕ) (j : ℕ × ℕ) : ℝ × ℝ :=
  (truncatedSixthClosureHi n j.1, truncatedSixthClosureHi n j.2)

theorem truncatedSixthClosure_lo_lt_hi (n i : ℕ) :
    truncatedSixthClosureLo n i < truncatedSixthClosureHi n i := by
  unfold truncatedSixthClosureLo truncatedSixthClosureHi
  apply div_lt_div_of_pos_right _ (by positivity)
  exact_mod_cast Nat.lt_succ_self i

theorem truncatedSixthClosure_index_bounds (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    truncatedSixthClosureLo n (truncatedSixthClosureIndex n x) ≤ x ∧
      x < truncatedSixthClosureHi n (truncatedSixthClosureIndex n x) := by
  have hm : (0 : ℝ) < (n + 1 : ℕ) := by positivity
  constructor
  · exact (div_le_iff₀ hm).mpr (by
      simpa [truncatedSixthClosureIndex, mul_comm] using Nat.floor_le (mul_nonneg hm.le hx))
  · apply (lt_div_iff₀ hm).mpr
    simpa [truncatedSixthClosureIndex, Nat.cast_add, Nat.cast_one, mul_comm] using
      Nat.lt_floor_add_one ((n + 1 : ℕ) * x)

theorem truncatedSixthClosure_index_lt (n : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx : x < 1) :
    truncatedSixthClosureIndex n x < n + 1 := by
  apply (Nat.floor_lt (mul_nonneg (by positivity) hx0)).mpr
  nlinarith [show (0 : ℝ) < (n + 1 : ℕ) by positivity]

theorem truncatedSixthClosure_cell_unique {n : ℕ} {j k : ℕ × ℕ} {v : ℝ × ℝ}
    (hj : v ∈ truncatedSixthClosureCell n j) (hk : v ∈ truncatedSixthClosureCell n k) :
    j = k := by
  have hcoord {i l : ℕ} {x : ℝ}
      (hi : x ∈ Set.Ico (truncatedSixthClosureLo n i) (truncatedSixthClosureHi n i))
      (hl : x ∈ Set.Ico (truncatedSixthClosureLo n l) (truncatedSixthClosureHi n l)) : i = l := by
    have hm : (0 : ℝ) < (n + 1 : ℕ) := by positivity
    have h1 := (div_le_iff₀ hm).mp hi.1
    have h2 := (lt_div_iff₀ hm).mp hi.2
    have h3 := (div_le_iff₀ hm).mp hl.1
    have h4 := (lt_div_iff₀ hm).mp hl.2
    have hil : (i : ℝ) < l + 1 := by simpa using h1.trans_lt h4
    have hli : (l : ℝ) < i + 1 := by simpa using h3.trans_lt h2
    have : i < l + 1 := by exact_mod_cast hil
    have : l < i + 1 := by exact_mod_cast hli
    omega
  exact Prod.ext (hcoord hj.1 hk.1) (hcoord hj.2 hk.2)

theorem truncatedSixthClosure_cell_mem {n : ℕ} {j : ℕ × ℕ}
    (hj : j ∈ truncatedSixthClosureCells n) {v : ℝ × ℝ}
    (hv : v ∈ truncatedSixthClosureCell n j) :
    v ∈ Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1 := by
  have hupper {i : ℕ} (hi : i < n + 1) : truncatedSixthClosureHi n i ≤ 1 := by
    apply (div_le_one (by positivity : (0 : ℝ) < (n + 1 : ℕ))).mpr
    exact_mod_cast (show i + 1 ≤ n + 1 by omega)
  have hj' := Finset.mem_product.mp hj
  have hlo (i : ℕ) : 0 ≤ truncatedSixthClosureLo n i := by
    unfold truncatedSixthClosureLo
    positivity
  exact ⟨⟨(hlo _).trans hv.1.1,
      hv.1.2.trans_le (hupper (mem_range.mp hj'.1))⟩,
    ⟨(hlo _).trans hv.2.1,
      hv.2.2.trans_le (hupper (mem_range.mp hj'.2))⟩⟩

theorem truncatedSixthClosure_corner_tendsto {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun n => truncatedSixthClosureLo n (truncatedSixthClosureIndex n x))
      atTop (𝓝 x) ∧
    Tendsto (fun n => truncatedSixthClosureHi n (truncatedSixthClosureIndex n x))
      atTop (𝓝 x) := by
  have hmesh : Tendsto (fun n : ℕ => 1 / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 (0 : ℝ)) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  have hdiff (n i : ℕ) : truncatedSixthClosureHi n i =
      truncatedSixthClosureLo n i + 1 / ((n + 1 : ℕ) : ℝ) := by
    simp [truncatedSixthClosureHi, truncatedSixthClosureLo, add_div]
  have hlo : Tendsto (fun n => truncatedSixthClosureLo n (truncatedSixthClosureIndex n x))
      atTop (𝓝 x) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le
      (show Tendsto (fun n => x - 1 / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 x) by
        simpa using tendsto_const_nhds.sub hmesh) tendsto_const_nhds
    · intro n
      have h := (truncatedSixthClosure_index_bounds n hx).2
      rw [hdiff] at h
      linarith
    · exact fun n => (truncatedSixthClosure_index_bounds n hx).1
  refine ⟨hlo, ?_⟩
  simp_rw [hdiff]
  simpa using hlo.add hmesh

theorem truncatedSixthClosure_cell_measurable (n : ℕ) (j : ℕ × ℕ) :
    MeasurableSet (truncatedSixthClosureCell n j) :=
  measurableSet_Ico.prod measurableSet_Ico

theorem truncatedSixthClosure_cell_volume (n : ℕ) (j : ℕ × ℕ) :
    volume.real (truncatedSixthClosureCell n j) =
      (truncatedSixthClosureHi n j.1 - truncatedSixthClosureLo n j.1) *
      (truncatedSixthClosureHi n j.2 - truncatedSixthClosureLo n j.2) := by
  change ((volume.prod volume) _).toReal = _
  rw [truncatedSixthClosureCell,
    Measure.prod_prod, ENNReal.toReal_mul, Real.volume_Ico, Real.volume_Ico,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (truncatedSixthClosure_lo_lt_hi _ _).le),
    ENNReal.toReal_ofReal (sub_nonneg.mpr (truncatedSixthClosure_lo_lt_hi _ _).le)]

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.Gamma5GainApproximation

namespace Wu2008DoubleSieve

open Finset Set Real Filter MeasureTheory

open scoped Classical Topology

theorem gamma5Gain_affine_ne_ae (a b c : ℝ) (hb : b ≠ 0) :
    ∀ᵐ v : ℝ × ℝ, a * v.1 + b * v.2 ≠ c := by
  have hm : MeasurableSet {v : ℝ × ℝ | a * v.1 + b * v.2 ≠ c} :=
    (measurableSet_eq_fun (by fun_prop) measurable_const).compl
  change ∀ᵐ v : ℝ × ℝ ∂(volume.prod volume), a * v.1 + b * v.2 ≠ c
  rw [Measure.ae_prod_iff_ae_ae hm]
  apply Eventually.of_forall
  intro t
  have hinj : Function.Injective (fun u : ℝ => a * t + b * u) := by
    intro x y h
    exact mul_left_cancel₀ hb (add_left_cancel h)
  exact ae_iff.mpr (by simpa only [Set.preimage, Set.mem_singleton_iff, not_not] using
    ((Set.countable_singleton c).preimage hinj).measure_zero volume)

theorem gamma5Gain_vertical_ne_ae (a : ℝ) : ∀ᵐ v : ℝ × ℝ, v.1 ≠ a := by
  have hm : MeasurableSet {v : ℝ × ℝ | v.1 ≠ a} :=
    (measurableSet_eq_fun measurable_fst measurable_const).compl
  change ∀ᵐ v : ℝ × ℝ ∂(volume.prod volume), v.1 ≠ a
  rw [Measure.ae_prod_iff_ae_ae hm]
  filter_upwards [show ∀ᵐ t : ℝ, t ≠ a from ae_iff.mpr (by simp)]
    with t ht
  exact Eventually.of_forall (fun _ => ht)

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.Gamma5GainAssembly

namespace Wu2008DoubleSieve

open Finset Set Real Filter MeasureTheory

open scoped Classical Topology

theorem gamma5Gain_partition_sum {α : Type*} [Fintype α]
    (L : Finset Gamma5ClassicalLabel) (P : α → Finset Gamma5ClassicalLabel)
    (hd : Pairwise (fun j l => Disjoint (P j) (P l))) (hs : ∀ j, P j ⊆ L)
    (f : Gamma5ClassicalLabel → ℝ) :
    (∑ x ∈ L, f x) = (∑ x ∈ L \ univ.biUnion P, f x) + ∑ j, ∑ x ∈ P j, f x := by
  have hsub : univ.biUnion P ⊆ L := by
    intro x hx
    obtain ⟨j, _, hj⟩ := mem_biUnion.mp hx
    exact hs j hj
  rw [← sum_biUnion (fun j _ l _ hjl => hd hjl)]
  exact (sum_sdiff hsub).symm

theorem gamma5Gain_main_mass_partition {α : Type*} [Fintype α] {i : ℕ}
    (N : ℕ) (δ : ℝ) (W : Fin i → Finset ℕ)
    (L : Finset Gamma5ClassicalLabel) (P : α → Finset Gamma5ClassicalLabel)
    (hd : Pairwise (fun j l => Disjoint (P j) (P l))) (hs : ∀ j, P j ⊆ L) :
    gamma5ClassicalMainMass N δ W L =
      gamma5ClassicalMainMass N δ W (L \ univ.biUnion P) +
        ∑ j, gamma5ClassicalMainMass N δ W (P j) := by
  simp only [gamma5ClassicalMainMass]
  rw [gamma5Gain_partition_sum L P hd hs, mul_add]
  simp only [mul_sum]

theorem gamma5Gain_finite_upper {α : Type*} [Fintype α]
    {C C₀ M M₀ Θ ρ : ℝ} {c m H : α → ℝ}
    (hρ : 0 ≤ ρ) (hc : C = C₀ + ∑ j, c j) (hm : M = M₀ + ∑ j, m j)
    (hm0 : ∀ j, 0 ≤ m j)
    (hC₀ : C₀ ≤ (1 + ρ) ^ 2 * M₀ + ρ * Θ)
    (hcell : ∀ j, c j ≤ (1 - H j + ρ) * m j) :
    C ≤ (1 + ρ) ^ 2 * M - ∑ j, H j * m j + ρ * Θ := by
  have hh : ∀ j, c j ≤ (1 + ρ) ^ 2 * m j - H j * m j := by
    intro j
    have hmul := mul_nonneg (show 0 ≤ ρ + ρ ^ 2 by positivity) (hm0 j)
    nlinarith [hcell j]
  have hs := sum_le_sum (fun j (_ : j ∈ (univ : Finset α)) => hh j)
  rw [sum_sub_distrib, ← mul_sum] at hs
  rw [hc, hm]
  nlinarith

theorem gamma5Gain_weighted_transport {α : Type*} [Fintype α]
    {Θ ρ ζ G : ℝ} {m H J : α → ℝ} (hΘ : 0 ≤ Θ) (hζ : 0 ≤ ζ)
    (hH : ∀ j, 0 ≤ H j ∧ H j ≤ 1)
    (hm : ∀ j, (J j - ζ) * Θ ≤ m j)
    (hζρ : (Fintype.card α : ℝ) * ζ ≤ ρ)
    (hs : G - ρ ≤ ∑ j, H j * J j) :
    (G - 2 * ρ) * Θ ≤ ∑ j, H j * m j := by
  have hpoint (j : α) : (H j * J j - ζ) * Θ ≤ H j * m j := by
    have h1 := mul_le_mul_of_nonneg_left (hm j) (hH j).1
    have h2 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hH j).2 hζ) hΘ
    nlinarith
  have hsum := sum_le_sum (fun j (_ : j ∈ (univ : Finset α)) => hpoint j)
  simp only [← sum_mul, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul] at hsum
  have hcoef : G - 2 * ρ ≤ (∑ j, H j * J j) - (Fintype.card α : ℝ) * ζ := by linarith
  exact (mul_le_mul_of_nonneg_right hcoef hΘ).trans hsum

theorem gamma5Gain_budget {C G ρ ε : ℝ} (hC : 0 ≤ C) (hρ : 0 ≤ ρ)
    (hρ1 : ρ ≤ 1) (hε : 16 * (C + 1) * ρ ≤ ε) :
    (1 + ρ) ^ 2 * (C + ρ) - (G - 2 * ρ) + ρ ≤ C - G + ε := by
  have hsq : (1 + ρ) ^ 2 ≤ 1 + 3 * ρ := by nlinarith
  have hfour : (1 + ρ) ^ 2 ≤ 4 := by nlinarith
  have h1 := mul_le_mul_of_nonneg_right hsq hC
  have h2 := mul_le_mul_of_nonneg_right hfour hρ
  have h3 := mul_nonneg hC hρ
  nlinarith

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.Gamma5FeedbackKernel

namespace Wu2008DoubleSieve

open Real Set MeasureTheory

open scoped Classical Topology Interval

noncomputable def gamma5FeedbackW (v : ℝ) : ℝ := 1 - v / gamma5ClassicalS

theorem gamma5Feedback_mask_interval (f : ℝ → ℝ) {A B : ℝ} (hAB : A ≤ B) :
    (∫ t : ℝ, if A ≤ t ∧ t ≤ B then f t else 0) = ∫ t in A..B, f t := by
  have heq : (fun t => if A ≤ t ∧ t ≤ B then f t else 0) = (Icc A B).indicator f := by
    funext t
    by_cases h : A ≤ t ∧ t ≤ B
    · rw [ite_eq_left h, indicator_of_mem (show t ∈ Icc A B from h)]
    · rw [ite_eq_right h, indicator_of_notMem (show t ∉ Icc A B from h)]
  rw [heq]
  rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    intervalIntegral.integral_of_le hAB]

theorem gamma5Feedback_mask_zero (f : ℝ → ℝ) {A B : ℝ} (hBA : B ≤ A) :
    (∫ t : ℝ, if A ≤ t ∧ t ≤ B then f t else 0) = 0 := by
  rcases hBA.eq_or_lt with he | he
  · subst B
    rw [gamma5Feedback_mask_interval f le_rfl, intervalIntegral.integral_same]
  · have hh (t : ℝ) : ¬(A ≤ t ∧ t ≤ B) := by intro h; linarith [h.1, h.2]
    simp only [ite_eq_right (hh _), integral_zero]

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.Gamma678FeedbackGeometry

namespace Wu2008DoubleSieve.Gamma678Feedback

open Real Set MeasureTheory

open scoped Classical Topology Interval

inductive Kind where
  | six | seven | eight
  deriving DecidableEq

noncomputable def a : ℝ := 25 / 103

noncomputable def b : ℝ := 25 / 89

noncomputable def c : ℝ := 100 / 291

noncomputable def f : ℝ := 2 / 5

noncomputable def S : ℝ := 103 / 25

noncomputable def lo : Kind → ℝ → ℝ
  | .six, _ => c
  | .seven, t => t
  | .eight, _ => b

noncomputable def hi : Kind → ℝ
  | .six => f
  | .seven => b
  | .eight => c

def region (j : Kind) (t u : ℝ) : Prop :=
  t ∈ Icc a b ∧ u ∈ Icc (lo j t) (hi j)

noncomputable def V : Kind → ℝ → ℝ → ℝ
  | .six, t, u => S * (1 - t - u)
  | .seven, t, u => (1 - t - u) / t
  | .eight, t, u => (1 - t - u) / t

noncomputable def invU : Kind → ℝ → ℝ → ℝ
  | .six, v, t => gamma5FeedbackW v - t
  | .seven, v, t => 1 - (v + 1) * t
  | .eight, v, t => 1 - (v + 1) * t

def slice (j : Kind) (v t : ℝ) : Prop := region j t (invU j v t)

noncomputable def L : Kind → ℝ → ℝ
  | .six, v => max a (gamma5FeedbackW v - f)
  | .seven, v => max a ((1 - b) / (v + 1))
  | .eight, v => max a ((1 - c) / (v + 1))

noncomputable def U : Kind → ℝ → ℝ
  | .six, v => min b (gamma5FeedbackW v - c)
  | .seven, v => min b (1 / (v + 2))
  | .eight, v => min b ((1 - b) / (v + 1))

noncomputable def vLo : Kind → ℝ
  | .six => S * (1 - b - f)
  | .seven => (1 - 2 * b) / b
  | .eight => (1 - b - c) / b

noncomputable def vHi : Kind → ℝ
  | .six => S * (1 - a - c)
  | .seven => (1 - 2 * a) / a
  | .eight => (1 - a - b) / a

theorem constants : 0 < a ∧ a < b ∧ b < c ∧ c < f ∧
    1 / 10 ≤ a ∧ b < 3 / 10 ∧ f < 1 / 2 ∧ b + f < 3 / 4 := by
  norm_num [a, b, c, f]

theorem image_constants (j : Kind) : 1 < vLo j ∧ vHi j < 3 := by
  cases j <;> norm_num [vLo, vHi, S, a, b, c, f]

theorem region_bounds {j : Kind} {t u : ℝ} (h : region j t u) :
    t ∈ Icc a b ∧ u ∈ Icc a f ∧ 1 / 4 < 1 - t - u := by
  rcases h with ⟨ht, hu⟩
  have hu' : u ∈ Icc a f := by
    cases j <;> simp only [lo, hi, mem_Icc] at hu
    · exact ⟨constants.2.1.le.trans (constants.2.2.1.le.trans hu.1), hu.2⟩
    · exact ⟨ht.1.trans hu.1, hu.2.trans (constants.2.2.1.le.trans constants.2.2.2.1.le)⟩
    · exact ⟨constants.2.1.le.trans hu.1, hu.2.trans constants.2.2.2.1.le⟩
  exact ⟨ht, hu', by linarith [ht.2, hu'.2, constants.2.2.2.2.2.2.2]⟩

theorem region_image {j : Kind} {t u : ℝ} (h : region j t u) :
    V j t u ∈ Icc (vLo j) (vHi j) := by
  have ht0 : 0 < t := constants.1.trans_le h.1.1
  rcases h with ⟨⟨hta, htb⟩, ⟨hul, huh⟩⟩
  cases j <;> simp only [V, vLo, vHi, lo, hi, mem_Icc] at *
  · norm_num [S, a, b, c, f] at *
    constructor <;> linarith
  · constructor
    · apply (le_div_iff₀ ht0).mpr
      norm_num [a, b] at *
      linarith
    · apply (div_le_iff₀ ht0).mpr
      norm_num [a, b] at *
      linarith
  · constructor
    · apply (le_div_iff₀ ht0).mpr
      norm_num [a, b, c] at *
      linarith
    · apply (div_le_iff₀ ht0).mpr
      norm_num [a, b, c] at *
      linarith

theorem V_inv (j : Kind) {t : ℝ} (ht : 0 < t) (v : ℝ) :
    V j t (invU j v t) = v := by
  cases j
  · dsimp [invU, V, gamma5FeedbackW, S, gamma5ClassicalS]
    ring
  · dsimp [invU, V]; field_simp; ring
  · dsimp [invU, V]; field_simp; ring

theorem slice_bounds {j : Kind} {v t : ℝ} (h : slice j v t) :
    v ∈ Icc (vLo j) (vHi j) ∧ t ∈ Icc a b ∧ invU j v t ∈ Icc a f := by
  have hb := region_bounds h
  have hv := region_image h
  rw [V_inv j (constants.1.trans_le hb.1.1)] at hv
  exact ⟨hv, hb.1, hb.2.1⟩

theorem slice_unit {j : Kind} {v t : ℝ} (h : slice j v t) : v ∈ Icc (1 : ℝ) 3 :=
  ⟨(image_constants j).1.le.trans (slice_bounds h).1.1,
    (slice_bounds h).1.2.trans (image_constants j).2.le⟩

end Wu2008DoubleSieve.Gamma678Feedback

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.Gamma678FeedbackKernel

namespace Wu2008DoubleSieve.Gamma678Feedback

open Real Set MeasureTheory

open scoped Classical Topology Interval

noncomputable def density (j : Kind) (v t : ℝ) : ℝ := 1 / (v * t * invU j v t)

noncomputable def masked (j : Kind) (v t : ℝ) : ℝ :=
  if slice j v t then density j v t else 0

noncomputable def pref : Kind → ℝ → ℝ
  | .six, v => 1 / (v * gamma5FeedbackW v)
  | .seven, v => 1 / v
  | .eight, v => 1 / v

noncomputable def Q (j : Kind) (v : ℝ) : ℝ :=
  pref j v * log (U j v * invU j v (L j v) / (L j v * invU j v (U j v)))

noncomputable def K (j : Kind) (v : ℝ) : ℝ :=
  if 1 ≤ v ∧ v ≤ 3 ∧ L j v < U j v then Q j v else 0

end Wu2008DoubleSieve.Gamma678Feedback

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.Gamma678FeedbackIntegrability

namespace Wu2008DoubleSieve.Gamma678Feedback

open Real Set MeasureTheory

open scoped Classical Topology Interval

noncomputable def D (t u : ℝ) : ℝ := 1 / (t * u * (1 - t - u))

noncomputable def source (j : Kind) (H : ℝ → ℝ) (t u : ℝ) : ℝ :=
  if region j t u then H (V j t u) * D t u else 0

noncomputable def I (j : Kind) (H : ℝ → ℝ) : ℝ :=
  ∫ t in a..b, ∫ u in lo j t..hi j, H (V j t u) * D t u

theorem density_bound {j : Kind} {v t : ℝ} (h : slice j v t) :
    0 < density j v t ∧ density j v t ≤ 100 := by
  have hv : 1 ≤ v := (slice_unit h).1
  have ht : 1 / 10 ≤ t := constants.2.2.2.2.1.trans (slice_bounds h).2.1.1
  have hu : 1 / 10 ≤ invU j v t := constants.2.2.2.2.1.trans (slice_bounds h).2.2.1
  have htu := mul_le_mul ht hu (by norm_num) (by linarith : 0 ≤ t)
  have hd := mul_le_mul hv htu (by norm_num : (0 : ℝ) ≤ 1 / 10 * (1 / 10)) (by linarith)
  have hp : 0 < v * t * invU j v t := by nlinarith [hd]
  exact ⟨div_pos (by norm_num) hp, (div_le_iff₀ hp).mpr (by nlinarith [hd])⟩

theorem masked_bounds (j : Kind) (v t : ℝ) : 0 ≤ masked j v t ∧ masked j v t ≤ 100 := by
  by_cases h : slice j v t
  · rw [masked, ite_eq_left h]
    exact ⟨(density_bound h).1.le, (density_bound h).2⟩
  · simp only [masked, ite_eq_right h]
    norm_num

theorem weighted_bound (j : Kind) {H : ℝ → ℝ} {M : ℝ}
    (hM : 0 ≤ M) (hb : ∀ v, |H v| ≤ M) (v t : ℝ) : ‖H v * masked j v t‖ ≤ 100 * M := by
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (masked_bounds j v t).1]
  exact (mul_le_mul (hb _) (masked_bounds j v t).2 (masked_bounds j v t).1 hM).trans_eq (by ring)

end Wu2008DoubleSieve.Gamma678Feedback

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.Gamma78GainFinite

namespace Wu2008DoubleSieve

open Finset Set Real Filter

open scoped Classical Topology Interval

noncomputable def gamma78GainV (t u : ℝ) : ℝ := (1 - t - u) / t

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.Gamma78GainCell

namespace Wu2008DoubleSieve

open Finset Set Real Filter

open scoped Classical Topology

open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne

theorem gamma78Gain_ratio_coordinates {R p q : ℝ} (hR : 1 < R) (hp : 1 < p) (hq : 0 < q) :
    log (R/(p*q)) / log p = gamma78GainV (log p/log R) (log q/log R) := by
  have hR0 : 0 < R := by linarith
  have hp0 : 0 < p := by linarith
  rw [log_div hR0.ne' (mul_pos hp0 hq).ne', log_mul hp0.ne' hq.ne']
  unfold gamma78GainV
  field_simp [(log_pos hR).ne', (log_pos hp).ne']
  ring

theorem gamma78Gain_cutoff_le {R p q s : ℝ}
    (hR : 1 < R) (hp : 1 < p) (hq : 0 < q) (hs : 0 < s)
    (hv : gamma78GainV (log p/log R) (log q/log R) ≤ s) :
    (R/(p*q))^(1/s) ≤ p := by
  have hL : 0 < R/(p*q) := div_pos (by linarith) (mul_pos (by linarith) hq)
  rw [← gamma78Gain_ratio_coordinates hR hp hq] at hv
  have hh := (div_le_iff₀ (log_pos hp)).mp hv
  apply (log_le_log_iff (rpow_pos_of_pos hL _) (by linarith)).mp
  rw [log_rpow hL, one_div_mul_eq_div]
  exact (div_le_iff₀ hs).mpr (by linarith)

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.Gamma78GainIntegral

namespace Wu2008DoubleSieve

open Set Real Filter MeasureTheory

open scoped Classical Topology Interval

theorem gamma78Gain_ratio_level_line {t u r : ℝ} (ht : t ≠ 0) :
    gamma78GainV t u = r ↔ (r+1)*t+u=1 := by
  rw [gamma78GainV,div_eq_iff ht]
  constructor <;> intro h <;> nlinarith

theorem gamma78Gain_ratio_ne_ae (r : ℝ) :
    ∀ᵐ v : ℝ × ℝ, gamma78GainV v.1 v.2 ≠ r := by
  filter_upwards [gamma5Gain_vertical_ne_ae 0,
    gamma5Gain_affine_ne_ae (r+1) 1 1 (by norm_num)] with v ht hv
  intro he
  exact hv (by simpa only [one_mul] using (gamma78Gain_ratio_level_line ht).mp he)

theorem gamma78Gain_H_pullback_ae {δ : ℝ} (hδ : 0 < δ) (hδhi : δ < 1/2) :
    ∀ᵐ v : ℝ × ℝ, ContinuousAt (gamma5GainH δ) (gamma78GainV v.1 v.2) := by
  let g := fun s => -gamma5GainH δ s
  have hg : Monotone g := (gamma5Gain_H_antitone hδ hδhi).neg
  have hcount := hg.countable_not_continuousAt
  let : Countable {s : ℝ // ¬ ContinuousAt g s} := hcount.to_subtype
  have havoid : ∀ᵐ v : ℝ × ℝ, ∀ r : {s : ℝ // ¬ ContinuousAt g s},
      gamma78GainV v.1 v.2 ≠ r.val :=
    ae_all_iff.mpr (fun r => gamma78Gain_ratio_ne_ae r.val)
  have hae : ∀ᵐ v : ℝ × ℝ, ContinuousAt g (gamma78GainV v.1 v.2) := by
    filter_upwards [havoid] with v hv
    by_contra hn
    exact hv ⟨gamma78GainV v.1 v.2,hn⟩ rfl
  filter_upwards [hae] with v hc
  have hh := hc.neg
  have he : -g = gamma5GainH δ := by funext s; exact neg_neg _
  rwa [he] at hh

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.ImprovementCrossLower

namespace Wu2008DoubleSieve

open Finset Filter Real

open scoped Classical Topology Interval

theorem reboxingRawPrimeSum_lower_integral (k : ℕ) {δ ε : ℝ}
    (hδ : 0 < δ) (hδhi : δ ≤ 1 / 10) (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N0 : ℕ, T ≤ N0 → ∀ N : ℕ, N0 ≤ N → Even N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
      ∀ s t : ℝ, 2 ≤ s → s ≤ t → t ≤ 10 →
        ((∫ u in (s - 1)..(t - 1), wuEffectiveCoefficient false (k + 1) δ N0 u / u) -
          ε) * boxTheta N ((N : ℝ) ^ (1 / 2 - δ)) (convolutionWuWindows N Δ V) ≤
        reboxingRawPrimeSum true N δ s t (convolutionWuWindows N Δ V) := by
  obtain ⟨T1, hT14, hT1⟩ := reboxingRawPrimeSum_lower_prime k hδ hδhi (half_pos hε)
  obtain ⟨T2, _, hT2⟩ := wu_reboxing_prime_integral_relative false k hδ
    (by linarith : δ < 1 / 2) (half_pos hε)
  refine ⟨max T1 T2, hT14.trans (le_max_left _ _), ?_⟩
  intro N0 hN0 N hN he i Δ V hb s t hs hst ht
  have h1 := hT1 N0 ((le_max_left _ _).trans hN0) N hN he i Δ V hb s t hs hst ht
  have h2 := (abs_le.mp
    (hT2 N0 ((le_max_right _ _).trans hN0) N hN i Δ V hb s t hs hst ht)).1
  nlinarith

theorem wuImprovementAt_upper_cross_eventually (k : ℕ) (hk : 1 ≤ k)
    {δ s t ε : ℝ} (hδ : 0 < δ) (hδhi : δ ≤ 1 / 10)
    (hs : 2 ≤ s) (hst : s ≤ t) (ht : t ≤ 10) (hε : 0 < ε) :
    ∀ᶠ N0 : ℕ in atTop,
      wuImprovementAt true k δ t N0 +
        (∫ u in (s - 1)..(t - 1), wuImprovementAt false (k + 1) δ u N0 / u) - ε ≤
      wuImprovementAt true k δ s N0 := by
  have hδhalf : δ < 1 / 2 := by linarith
  obtain ⟨T, _, hT⟩ := reboxingRawPrimeSum_lower_integral k hδ hδhi hε
  filter_upwards [eventually_ge_atTop T,
    wuImprovementAt_eventually_attained true k hk hδ hδhalf (by linarith) ht,
    wuEffectiveCoefficient_integral_eventually false (k + 1) (by omega)
      hδ hδhalf hs hst ht] with N0 hN0 hatt hint
  have hmem : wuImprovementAt true k δ t N0 +
        (∫ u in (s - 1)..(t - 1), wuImprovementAt false (k + 1) δ u N0 / u) - ε ∈
      wuAdmissibleImprovements true k δ s N0 := by
    intro N hN hN4 he i Δ V hb
    have hraw := hT N0 hN0 N hN he i Δ V hb s t hs hst ht
    rw [hint] at hraw
    simp only [Bool.false_eq_true, ite_false] at hraw
    have hbase := hatt.2 N hN hN4 he i Δ V hb
    have hbuch := wuBoxPhi_buchstab (convolutionWuWindows N Δ V)
      (fun d hd => (wu_buchstab_prime_window_bounds (by omega) hδ hδhalf
        hb hs hst ht hd).2.2.1.le) (by linarith : 0 < s) hst
    change wuBoxPhi N δ (convolutionWuWindows N Δ V) t =
      wuBoxPhi N δ (convolutionWuWindows N Δ V) s +
        reboxingRawPrimeSum true N δ s t (convolutionWuWindows N Δ V) at hbuch
    change _ ≤ (wuUpperCoefficient t - wuImprovementAt true k δ t N0) *
      boxTheta N ((N : ℝ) ^ (1 / 2 - δ)) (convolutionWuWindows N Δ V) at hbase
    change _ ≤ (wuUpperCoefficient s - _) *
      boxTheta N ((N : ℝ) ^ (1 / 2 - δ)) (convolutionWuWindows N Δ V)
    nlinarith
  have hsub : wuAdmissibleImprovements true k δ s N0 ⊆
      wuEventualImprovements true k δ s := fun _ hh => ⟨N0, hh⟩
  exact le_csSup ((wuEventualImprovements_bddAbove true k hδ hδhalf
    (by linarith : 1 ≤ s) (hst.trans ht)).mono hsub) hmem

theorem wuImprovementAtInfinity_upper_cross (k : ℕ) (hk : 1 ≤ k)
    {δ s t : ℝ} (hδ : 0 < δ) (hδhi : δ ≤ 1 / 10)
    (hs : 2 ≤ s) (hst : s ≤ t) (ht : t ≤ 10) :
    wuImprovementAtInfinity true k δ t +
      (∫ u in (s - 1)..(t - 1), wuImprovementAtInfinity false (k + 1) δ u / u) ≤
    wuImprovementAtInfinity true k δ s := by
  have hδhalf : δ < 1 / 2 := by linarith
  have hsconv := wuImprovementAt_tendsto true k hk hδ hδhalf
    (show 1 ≤ s by linarith) (hst.trans ht)
  have htconv := wuImprovementAt_tendsto true k hk hδ hδhalf
    (show 1 ≤ t by linarith) ht
  have hiconv := wuImprovement_integral_threshold_limit false (k + 1) (by omega)
    hδ hδhalf (show 1 ≤ s - 1 by linarith)
    (show s - 1 ≤ t - 1 by linarith) (show t - 1 ≤ 10 by linarith)
  apply le_of_forall_pos_le_add
  intro ε hε
  have h := le_of_tendsto_of_tendsto ((htconv.add hiconv).sub_const ε) hsconv
    (wuImprovementAt_upper_cross_eventually k hk hδ hδhi hs hst ht hε)
  linarith

theorem wuImprovementLimit_upper_cross {δ s t : ℝ}
    (hδ : 0 < δ) (hδhi : δ ≤ 1 / 10)
    (hs : 2 ≤ s) (hst : s ≤ t) (ht : t ≤ 10) :
    wuImprovementLimit true δ t +
      (∫ u in (s - 1)..(t - 1), wuImprovementLimit false δ u / u) ≤
    wuImprovementLimit true δ s := by
  have hδhalf : δ < 1 / 2 := by linarith
  have hsconv := wuImprovementAtInfinity_tendsto true hδ hδhalf
    (show 1 ≤ s by linarith) (hst.trans ht)
  have htconv := wuImprovementAtInfinity_tendsto true hδ hδhalf
    (show 1 ≤ t by linarith) ht
  have hiconv := (wuImprovement_integral_depth_limit false hδ hδhalf
    (show 1 ≤ s - 1 by linarith) (show s - 1 ≤ t - 1 by linarith)
    (show t - 1 ≤ 10 by linarith)).comp (tendsto_add_atTop_nat 1)
  exact le_of_tendsto_of_tendsto (htconv.add hiconv) hsconv
    (Eventually.of_forall fun k =>
      wuImprovementAtInfinity_upper_cross (k + 1) (by omega) hδ hδhi hs hst ht)

theorem wuImprovementLimit_upper_antitone {δ : ℝ}
    (hδ : 0 < δ) (hδhi : δ ≤ 1 / 10) :
    AntitoneOn (wuImprovementLimit true δ) (Set.Icc 1 10) := by
  have hfinal : AntitoneOn (wuImprovementLimit true δ) (Set.Icc 2 10) := by
    intro s hs t ht hst
    have hcross := wuImprovementLimit_upper_cross hδ hδhi hs.1 hst ht.2
    have hi : 0 ≤ ∫ u in (s - 1)..(t - 1), wuImprovementLimit false δ u / u := by
      apply intervalIntegral.integral_nonneg (by linarith)
      intro u hu
      have hu1 : 1 ≤ u := by linarith [hs.1, hu.1]
      exact div_nonneg (wuImprovementLimit_nonneg false hδ (by linarith : δ < 1 / 2)
        hu1 (by linarith [hu.2, ht.2])) (by linarith)
    linarith
  have hinitial := wuImprovementLimit_upper_antitone_initial hδ (by linarith : δ < 1 / 2)
  intro s hs t ht hst
  by_cases hs2 : 2 ≤ s
  · exact hfinal ⟨hs2, hs.2⟩ ⟨hs2.trans hst, ht.2⟩ hst
  · by_cases ht2 : t ≤ 2
    · exact hinitial ⟨hs.1, by linarith⟩ ⟨ht.1, by linarith⟩ hst
    · exact (hfinal ⟨le_rfl, by norm_num⟩ ⟨by linarith, ht.2⟩ (by linarith)).trans
        (hinitial ⟨hs.1, by linarith⟩ ⟨by norm_num, by norm_num⟩ (by linarith))

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.OmegaSwitchedDistributionCombined

namespace Wu2008DoubleSieve

open Real

open scoped Interval

theorem omega3_switched_upper_remainders_paid (k : ℕ) {δ ρ ε : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1 / 2) (hρ : 0 < ρ) (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
      ∀ s t : ℝ, 2 ≤ s → s ≤ t → t ≤ 10 →
        let W := convolutionWuWindows N Δ V
        let Q := (N : ℝ) ^ (1 / 2 - δ)
        omega3SwitchedSiftedCount N δ s t (sqrt Q) W ≤
          omega3SieveX N δ s t W *
            (((1 + ρ) * (1 + ρ * exp (-eulerMascheroniConstant)) *
              (8 / (1 - 2 * δ))) * wuSingularSeries N / log N) +
            ε * boxTheta N Q W := by
  obtain ⟨T1, hT14, hT1⟩ :=
    omega3_switched_upper_R2_paid k hδ hδhi hρ (half_pos hε)
  obtain ⟨T2, _, hT2⟩ := omega3_sieve_R1_relative k hδ hδhi (half_pos hε)
  refine ⟨max T1 T2, hT14.trans (le_max_left _ _), ?_⟩
  intro N hN he i Δ V hb s t hs hst ht
  have h1 := hT1 N ((le_max_left _ _).trans hN) he i Δ V hb s t hs hst ht
  have h2 := hT2 N ((le_max_right _ _).trans hN) i Δ V hb s t hs hst ht
  dsimp only at h1 h2 ⊢
  linarith

theorem wu04_first_weighted_switched_distribution (k : ℕ) (hk : 1 ≤ k) {δ ρ ε : ℝ}
    (hδ : 0 < δ) (hδhi : δ ≤ 1 / 10) (hρ : 0 < ρ) (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N0 : ℕ, T ≤ N0 → ∀ N : ℕ, N0 ≤ N → Even N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
      ∀ s t : ℝ, 2 ≤ s → s ≤ 3 → 3 ≤ t → t ≤ 5 → 2 ≤ t - t / s →
        let W := convolutionWuWindows N Δ V
        let Q := (N : ℝ) ^ (1 / 2 - δ)
        2 * wuBoxPhi N δ W s ≤
          (2 * (wuUpperCoefficient t - wuImprovementAt true k δ t N0) -
            (∫ u in (1 - 1 / s)..(1 - 1 / t),
              (log (t * u - 1) + wuImprovementAt false (k + 1) δ (t * u) N0) /
                (u * (1 - u))) + ε) * boxTheta N Q W +
          omega3SieveX N δ s t W *
            (((1 + ρ) * (1 + ρ * exp (-eulerMascheroniConstant)) *
              (8 / (1 - 2 * δ))) * wuSingularSeries N / log N) := by
  obtain ⟨T1, hT14, hT1⟩ :=
    wu04_first_weighted_switched_sieve k hk hδ hδhi hρ (half_pos hε)
  obtain ⟨T2, _, hT2⟩ := omega3_sieve_R1_relative k hδ
    (show δ < 1 / 2 by linarith) (half_pos hε)
  refine ⟨max T1 T2, hT14.trans (le_max_left _ _), ?_⟩
  intro N0 hN0 N hN he i Δ V hb s t hs hs3 ht ht5 hratio
  have h1 := hT1 N0 ((le_max_left _ _).trans hN0) N hN he
    i Δ V hb s t hs hs3 ht ht5 hratio
  have h2 := hT2 N (((le_max_right _ _).trans hN0).trans hN)
    i Δ V hb s t hs (by linarith) (by linarith)
  dsimp only at h1 h2 ⊢
  nlinarith

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.OmegaSwitchedBuchstab

namespace Wu2008DoubleSieve

open Real

open scoped Interval

theorem omega3X_buchstab_scaled (k : ℕ) {δ K ε : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1 / 2) (hK : 0 < K) (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
      ∀ s t : ℝ, 2 ≤ s → s ≤ t → t ≤ 10 →
        let W := convolutionWuWindows N Δ V
        omega3SieveX N δ s t W * (K * wuSingularSeries N / log N) ≤
          omega3XBuchstabMain N δ s t W * (K * wuSingularSeries N / log N) +
            ε * boxTheta N ((N : ℝ) ^ (1 / 2 - δ)) W := by
  have he : 0 < 2 * ε / K := by positivity
  obtain ⟨T, hT4, hT⟩ := omega3SieveX_le_buchstab_paid k hδ hδhi he
  refine ⟨T, hT4, ?_⟩
  intro N hN i Δ V hb s t hs hst ht
  have hN4 := hT4.trans hN
  have hC := wuSingularSeries_pos N (by omega : 0 < N)
  have hlog := log_pos (show (1 : ℝ) < N by exact_mod_cast (show 1 < N by omega))
  have hf : 0 ≤ K * wuSingularSeries N / log N := by positivity
  have hraw := mul_le_mul_of_nonneg_right (hT N hN i Δ V hb s t hs hst ht) hf
  have hpaid := omega3X_scaled_error_le hN4 hδ hδhi hb he.le hK.le
  have hcancel : (2 * ε / K) * K / 2 = ε := by field_simp
  rw [hcancel] at hpaid
  dsimp only at hraw ⊢
  rw [add_mul] at hraw
  exact hraw.trans (add_le_add le_rfl hpaid)

theorem omega3_switched_upper_buchstab (k : ℕ) {δ ρ ε : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1 / 2) (hρ : 0 < ρ) (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
      ∀ s t : ℝ, 2 ≤ s → s ≤ t → t ≤ 10 →
        let W := convolutionWuWindows N Δ V
        let Q := (N : ℝ) ^ (1 / 2 - δ)
        omega3SwitchedSiftedCount N δ s t (sqrt Q) W ≤
          omega3XBuchstabMain N δ s t W *
            (((1 + ρ) * (1 + ρ * exp (-eulerMascheroniConstant)) *
              (8 / (1 - 2 * δ))) * wuSingularSeries N / log N) +
            ε * boxTheta N Q W := by
  obtain ⟨T1, hT14, hT1⟩ :=
    omega3_switched_upper_remainders_paid k hδ hδhi hρ (half_pos hε)
  obtain ⟨T2, _, hT2⟩ := omega3X_buchstab_scaled k hδ hδhi
    (omega3X_fixed_density_factor_pos hδhi hρ) (half_pos hε)
  refine ⟨max T1 T2, hT14.trans (le_max_left _ _), ?_⟩
  intro N hN he i Δ V hb s t hs hst ht
  have h1 := hT1 N ((le_max_left _ _).trans hN) he i Δ V hb s t hs hst ht
  have h2 := hT2 N ((le_max_right _ _).trans hN) i Δ V hb s t hs hst ht
  dsimp only at h1 h2 ⊢
  linarith

theorem wu04_first_weighted_switched_buchstab (k : ℕ) (hk : 1 ≤ k) {δ ρ ε : ℝ}
    (hδ : 0 < δ) (hδhi : δ ≤ 1 / 10) (hρ : 0 < ρ) (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N0 : ℕ, T ≤ N0 → ∀ N : ℕ, N0 ≤ N → Even N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
      ∀ s t : ℝ, 2 ≤ s → s ≤ 3 → 3 ≤ t → t ≤ 5 → 2 ≤ t - t / s →
        let W := convolutionWuWindows N Δ V
        let Q := (N : ℝ) ^ (1 / 2 - δ)
        2 * wuBoxPhi N δ W s ≤
          (2 * (wuUpperCoefficient t - wuImprovementAt true k δ t N0) -
            (∫ u in (1 - 1 / s)..(1 - 1 / t),
              (log (t * u - 1) + wuImprovementAt false (k + 1) δ (t * u) N0) /
                (u * (1 - u))) + ε) * boxTheta N Q W +
          omega3XBuchstabMain N δ s t W *
            (((1 + ρ) * (1 + ρ * exp (-eulerMascheroniConstant)) *
              (8 / (1 - 2 * δ))) * wuSingularSeries N / log N) := by
  obtain ⟨T1, hT14, hT1⟩ :=
    wu04_first_weighted_switched_distribution k hk hδ hδhi hρ (half_pos hε)
  have hδhalf : δ < 1 / 2 := by linarith
  obtain ⟨T2, _, hT2⟩ := omega3X_buchstab_scaled k hδ hδhalf
    (omega3X_fixed_density_factor_pos hδhalf hρ) (half_pos hε)
  refine ⟨max T1 T2, hT14.trans (le_max_left _ _), ?_⟩
  intro N0 hN0 N hN he i Δ V hb s t hs hs3 ht ht5 hratio
  have h1 := hT1 N0 ((le_max_left _ _).trans hN0) N hN he
    i Δ V hb s t hs hs3 ht ht5 hratio
  have h2 := hT2 N (((le_max_right _ _).trans hN0).trans hN)
    i Δ V hb s t hs (by linarith) (by linarith)
  dsimp only at h1 h2 ⊢
  nlinarith

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.OmegaSwitchedIntegral

namespace Wu2008DoubleSieve

open Real

open scoped Interval

theorem omega3XBuchstabMain_scaled_integral (k : ℕ) {δ K ε : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1 / 2) (hK : 0 < K) (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
      ∀ s t : ℝ, 2 ≤ s → s ≤ t → t ≤ 10 →
        let W := convolutionWuWindows N Δ V
        omega3XBuchstabMain N δ s t W * (K * wuSingularSeries N / log N) ≤
          omega3XIntegralMain N δ s t W * (K * wuSingularSeries N / log N) +
            ε * boxTheta N ((N : ℝ) ^ (1 / 2 - δ)) W := by
  have he : 0 < 2 * ε / K := by positivity
  obtain ⟨T, hT4, hT⟩ := omega3XBuchstabMain_le_integral_paid k hδ hδhi he
  refine ⟨T, hT4, ?_⟩
  intro N hN i Δ V hb s t hs hst ht
  have hN4 := hT4.trans hN
  have hC := wuSingularSeries_pos N (by omega : 0 < N)
  have hlog := log_pos (show (1 : ℝ) < N by exact_mod_cast (show 1 < N by omega))
  have hf : 0 ≤ K * wuSingularSeries N / log N := by positivity
  have hraw := mul_le_mul_of_nonneg_right (hT N hN i Δ V hb s t hs hst ht) hf
  have hpaid := omega3X_scaled_error_le hN4 hδ hδhi hb he.le hK.le
  have hcancel : (2 * ε / K) * K / 2 = ε := by field_simp
  rw [hcancel] at hpaid
  dsimp only at hraw ⊢
  rw [add_mul] at hraw
  exact hraw.trans (add_le_add le_rfl hpaid)

theorem omega3_switched_upper_integral (k : ℕ) {δ ρ ε : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1 / 2) (hρ : 0 < ρ) (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
      ∀ s t : ℝ, 2 ≤ s → s ≤ t → t ≤ 10 →
        let W := convolutionWuWindows N Δ V
        let Q := (N : ℝ) ^ (1 / 2 - δ)
        omega3SwitchedSiftedCount N δ s t (sqrt Q) W ≤
          omega3XIntegralMain N δ s t W *
            (((1 + ρ) * (1 + ρ * exp (-eulerMascheroniConstant)) *
              (8 / (1 - 2 * δ))) * wuSingularSeries N / log N) +
            ε * boxTheta N Q W := by
  obtain ⟨T1, hT14, hT1⟩ :=
    omega3_switched_upper_buchstab k hδ hδhi hρ (half_pos hε)
  obtain ⟨T2, _, hT2⟩ := omega3XBuchstabMain_scaled_integral k hδ hδhi
    (omega3X_fixed_density_factor_pos hδhi hρ) (half_pos hε)
  refine ⟨max T1 T2, hT14.trans (le_max_left _ _), ?_⟩
  intro N hN he i Δ V hb s t hs hst ht
  have h1 := hT1 N ((le_max_left _ _).trans hN) he i Δ V hb s t hs hst ht
  have h2 := hT2 N ((le_max_right _ _).trans hN) i Δ V hb s t hs hst ht
  dsimp only at h1 h2 ⊢
  linarith

theorem wu04_first_weighted_switched_integral (k : ℕ) (hk : 1 ≤ k) {δ ρ ε : ℝ}
    (hδ : 0 < δ) (hδhi : δ ≤ 1 / 10) (hρ : 0 < ρ) (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N0 : ℕ, T ≤ N0 → ∀ N : ℕ, N0 ≤ N → Even N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
      ∀ s t : ℝ, 2 ≤ s → s ≤ 3 → 3 ≤ t → t ≤ 5 → 2 ≤ t - t / s →
        let W := convolutionWuWindows N Δ V
        let Q := (N : ℝ) ^ (1 / 2 - δ)
        2 * wuBoxPhi N δ W s ≤
          (2 * (wuUpperCoefficient t - wuImprovementAt true k δ t N0) -
            (∫ u in (1 - 1 / s)..(1 - 1 / t),
              (log (t * u - 1) + wuImprovementAt false (k + 1) δ (t * u) N0) /
                (u * (1 - u))) + ε) * boxTheta N Q W +
          omega3XIntegralMain N δ s t W *
            (((1 + ρ) * (1 + ρ * exp (-eulerMascheroniConstant)) *
              (8 / (1 - 2 * δ))) * wuSingularSeries N / log N) := by
  obtain ⟨T1, hT14, hT1⟩ :=
    wu04_first_weighted_switched_buchstab k hk hδ hδhi hρ (half_pos hε)
  have hδhalf : δ < 1 / 2 := by linarith
  obtain ⟨T2, _, hT2⟩ := omega3XBuchstabMain_scaled_integral k hδ hδhalf
    (omega3X_fixed_density_factor_pos hδhalf hρ) (half_pos hε)
  refine ⟨max T1 T2, hT14.trans (le_max_left _ _), ?_⟩
  intro N0 hN0 N hN he i Δ V hb s t hs hs3 ht ht5 hratio
  have h1 := hT1 N0 ((le_max_left _ _).trans hN0) N hN he
    i Δ V hb s t hs hs3 ht ht5 hratio
  have h2 := hT2 N (((le_max_right _ _).trans hN0).trans hN)
    i Δ V hb s t hs (by linarith) (by linarith)
  dsimp only at h1 h2 ⊢
  nlinarith

theorem omega3_switched_upper_envelope (k : ℕ) {δ ρ τ ε : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1 / 2) (hρ : 0 < ρ) (hτ : 0 < τ) (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
      ∀ s t : ℝ, 2 ≤ s → s ≤ t → t ≤ 10 →
        let W := convolutionWuWindows N Δ V
        let Q := (N : ℝ) ^ (1 / 2 - δ)
        omega3SwitchedSiftedCount N δ s t (sqrt Q) W ≤
          ((1 + τ) * ((1 + ρ) * (1 + ρ * exp (-eulerMascheroniConstant)) *
            (8 / (1 - 2 * δ))) / 4 * omega3XIntegralEnvelope s t + ε) *
              boxTheta N Q W := by
  obtain ⟨T1, hT14, hT1⟩ := omega3_switched_upper_integral k hδ hδhi hρ hε
  obtain ⟨T2, _, hT2⟩ := omega3XIntegralMain_scaled_uniform k hδ hδhi
    (omega3X_fixed_density_factor_pos hδhi hρ).le hτ
  refine ⟨max T1 T2, hT14.trans (le_max_left _ _), ?_⟩
  intro N hN he i Δ V hb s t hs hst ht
  have h1 := hT1 N ((le_max_left _ _).trans hN) he i Δ V hb s t hs hst ht
  have h2 := hT2 N ((le_max_right _ _).trans hN) i Δ V hb s t hs hst ht
  dsimp only at h1 h2 ⊢
  nlinarith

theorem wu04_first_weighted_switched_envelope (k : ℕ) (hk : 1 ≤ k) {δ ρ τ ε : ℝ}
    (hδ : 0 < δ) (hδhi : δ ≤ 1 / 10) (hρ : 0 < ρ) (hτ : 0 < τ) (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N0 : ℕ, T ≤ N0 → ∀ N : ℕ, N0 ≤ N → Even N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
      ∀ s t : ℝ, 2 ≤ s → s ≤ 3 → 3 ≤ t → t ≤ 5 → 2 ≤ t - t / s →
        let W := convolutionWuWindows N Δ V
        let Q := (N : ℝ) ^ (1 / 2 - δ)
        2 * wuBoxPhi N δ W s ≤
          (2 * (wuUpperCoefficient t - wuImprovementAt true k δ t N0) -
            (∫ u in (1 - 1 / s)..(1 - 1 / t),
              (log (t * u - 1) + wuImprovementAt false (k + 1) δ (t * u) N0) /
                (u * (1 - u))) +
            (1 + τ) * ((1 + ρ) * (1 + ρ * exp (-eulerMascheroniConstant)) *
              (8 / (1 - 2 * δ))) / 4 * omega3XIntegralEnvelope s t + ε) *
                boxTheta N Q W := by
  obtain ⟨T1, hT14, hT1⟩ :=
    wu04_first_weighted_switched_integral k hk hδ hδhi hρ hε
  have hδhalf : δ < 1 / 2 := by linarith
  obtain ⟨T2, _, hT2⟩ := omega3XIntegralMain_scaled_uniform k hδ hδhalf
    (omega3X_fixed_density_factor_pos hδhalf hρ).le hτ
  refine ⟨max T1 T2, hT14.trans (le_max_left _ _), ?_⟩
  intro N0 hN0 N hN he i Δ V hb s t hs hs3 ht ht5 hratio
  have h1 := hT1 N0 ((le_max_left _ _).trans hN0) N hN he
    i Δ V hb s t hs hs3 ht ht5 hratio
  have h2 := hT2 N (((le_max_right _ _).trans hN0).trans hN)
    i Δ V hb s t hs (by linarith) (by linarith)
  dsimp only at h1 h2 ⊢
  nlinarith

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.FirstFunctionalGainFinite

namespace Wu2008DoubleSieve

open Filter Real

open scoped Topology Interval

noncomputable def firstFunctionalGainPsiSlack (δ ρ τ s t : ℝ) : ℝ :=
  wuUpperCoefficient s - wuUpperCoefficient t +
    (1 / 2) * (∫ u in (1 - 1 / s)..(1 - 1 / t),
      log (t * u - 1) / (u * (1 - u))) -
    (1 + τ) * ((1 + ρ) * (1 + ρ * exp (-eulerMascheroniConstant)) *
      (8 / (1 - 2 * δ))) / 8 * omega3XIntegralEnvelope s t

noncomputable def firstFunctionalGainPsi (δ s t : ℝ) : ℝ :=
  wuUpperCoefficient s - wuUpperCoefficient t +
    (1 / 2) * (∫ u in (1 - 1 / s)..(1 - 1 / t),
      log (t * u - 1) / (u * (1 - u))) -
    omega3XIntegralEnvelope s t / (1 - 2 * δ)

theorem firstFunctionalGainPsiSlack_zero (δ s t : ℝ) :
    firstFunctionalGainPsiSlack δ 0 0 s t = firstFunctionalGainPsi δ s t := by
  simp only [firstFunctionalGainPsiSlack, firstFunctionalGainPsi, add_zero,
    zero_mul, mul_one, one_mul]
  ring

theorem firstFunctionalGain_admissible_eventually (k : ℕ) (hk : 1 ≤ k)
    {δ ρ τ ε s t : ℝ} (hδ : 0 < δ) (hδhi : δ ≤ 1 / 10)
    (hρ : 0 < ρ) (hτ : 0 < τ) (hε : 0 < ε)
    (hs : 2 ≤ s) (hs3 : s ≤ 3) (ht : 3 ≤ t) (ht5 : t ≤ 5)
    (hratio : 2 ≤ t - t / s) :
    ∀ᶠ N0 : ℕ in atTop,
      firstFunctionalGainPsiSlack δ ρ τ s t + wuImprovementAt true k δ t N0 +
        (1 / 2) * (∫ u in (1 - 1 / s)..(1 - 1 / t),
          wuImprovementAt false (k + 1) δ (t * u) N0 / (u * (1 - u))) - ε ∈
        wuAdmissibleImprovements true k δ s N0 := by
  have hδhalf : δ < 1 / 2 := by linarith
  obtain ⟨T, _, hT⟩ :=
    wu04_first_weighted_switched_envelope k hk hδ hδhi hρ hτ (mul_pos two_pos hε)
  filter_upwards [eventually_ge_atTop T,
    firstFunctionalGain_integral_eventually_split (k + 1) (by omega)
      hδ hδhalf hs hs3 ht ht5 hratio] with N0 hN0 hsplit
  intro N hN _hN4 he i Δ V hb
  have hphysical := hT N0 hN0 N hN he i Δ V hb s t hs hs3 ht ht5 hratio
  dsimp only at hphysical
  rw [hsplit] at hphysical
  change wuBoxPhi N δ (convolutionWuWindows N Δ V) s ≤
    (wuUpperCoefficient s - _) *
      boxTheta N ((N : ℝ) ^ (1 / 2 - δ)) (convolutionWuWindows N Δ V)
  unfold firstFunctionalGainPsiSlack
  nlinarith

theorem wuImprovementAt_firstFunctionalGain_eventually (k : ℕ) (hk : 1 ≤ k)
    {δ ρ τ ε s t : ℝ} (hδ : 0 < δ) (hδhi : δ ≤ 1 / 10)
    (hρ : 0 < ρ) (hτ : 0 < τ) (hε : 0 < ε)
    (hs : 2 ≤ s) (hs3 : s ≤ 3) (ht : 3 ≤ t) (ht5 : t ≤ 5)
    (hratio : 2 ≤ t - t / s) :
    ∀ᶠ N0 : ℕ in atTop,
      firstFunctionalGainPsiSlack δ ρ τ s t + wuImprovementAt true k δ t N0 +
        (1 / 2) * (∫ u in (1 - 1 / s)..(1 - 1 / t),
          wuImprovementAt false (k + 1) δ (t * u) N0 / (u * (1 - u))) - ε ≤
        wuImprovementAt true k δ s N0 := by
  filter_upwards [firstFunctionalGain_admissible_eventually k hk hδ hδhi hρ hτ hε
    hs hs3 ht ht5 hratio] with N0 hmem
  have hsub : wuAdmissibleImprovements true k δ s N0 ⊆ wuEventualImprovements true k δ s :=
    fun _ hh => ⟨N0, hh⟩
  exact le_csSup ((wuEventualImprovements_bddAbove true k hδ (by linarith)
    (by linarith) (by linarith)).mono hsub) hmem

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.FirstFunctionalGainLimits

namespace Wu2008DoubleSieve

open Filter Real

open scoped Topology Interval

theorem wuImprovementAtInfinity_firstFunctionalGain_slack (k : ℕ) (hk : 1 ≤ k)
    {δ ρ τ s t : ℝ} (hδ : 0 < δ) (hδhi : δ ≤ 1 / 10)
    (hρ : 0 < ρ) (hτ : 0 < τ)
    (hs : 2 ≤ s) (hs3 : s ≤ 3) (ht : 3 ≤ t) (ht5 : t ≤ 5)
    (hratio : 2 ≤ t - t / s) :
    firstFunctionalGainPsiSlack δ ρ τ s t + wuImprovementAtInfinity true k δ t +
      (1 / 2) * (∫ u in (1 - 1 / s)..(1 - 1 / t),
        wuImprovementAtInfinity false (k + 1) δ (t * u) / (u * (1 - u))) ≤
      wuImprovementAtInfinity true k δ s := by
  have hδhalf : δ < 1 / 2 := by linarith
  have hsconv := wuImprovementAt_tendsto true k hk hδ hδhalf
    (show 1 ≤ s by linarith) (show s ≤ 10 by linarith)
  have htconv := wuImprovementAt_tendsto true k hk hδ hδhalf
    (show 1 ≤ t by linarith) (show t ≤ 10 by linarith)
  have hiconv := firstFunctionalGain_integral_threshold_limit (k + 1) (by omega)
    hδ hδhalf hs (hs3.trans ht) ht ht5
  apply le_of_forall_pos_le_add
  intro ε hε
  have h := le_of_tendsto_of_tendsto
    (((htconv.const_add (firstFunctionalGainPsiSlack δ ρ τ s t)).add
      (hiconv.const_mul (1 / 2))).sub_const ε) hsconv
    (wuImprovementAt_firstFunctionalGain_eventually k hk hδ hδhi hρ hτ hε
      hs hs3 ht ht5 hratio)
  linarith

theorem firstFunctionalGainPsiSlack_tendsto (δ s t : ℝ) :
    Tendsto (fun r : ℝ => firstFunctionalGainPsiSlack δ r r s t)
      (𝓝[>] (0 : ℝ)) (𝓝 (firstFunctionalGainPsi δ s t)) := by
  have hc : Continuous (fun r : ℝ => firstFunctionalGainPsiSlack δ r r s t) := by
    unfold firstFunctionalGainPsiSlack
    fun_prop
  have h : Tendsto (fun r : ℝ => firstFunctionalGainPsiSlack δ r r s t)
      (𝓝[>] (0 : ℝ)) (𝓝 (firstFunctionalGainPsiSlack δ 0 0 s t)) :=
    hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  simpa only [firstFunctionalGainPsiSlack_zero] using h

theorem wuImprovementAtInfinity_firstFunctionalGain (k : ℕ) (hk : 1 ≤ k)
    {δ s t : ℝ} (hδ : 0 < δ) (hδhi : δ ≤ 1 / 10)
    (hs : 2 ≤ s) (hs3 : s ≤ 3) (ht : 3 ≤ t) (ht5 : t ≤ 5)
    (hratio : 2 ≤ t - t / s) :
    firstFunctionalGainPsi δ s t + wuImprovementAtInfinity true k δ t +
      (1 / 2) * (∫ u in (1 - 1 / s)..(1 - 1 / t),
        wuImprovementAtInfinity false (k + 1) δ (t * u) / (u * (1 - u))) ≤
      wuImprovementAtInfinity true k δ s := by
  apply le_of_tendsto
    (((firstFunctionalGainPsiSlack_tendsto δ s t).add_const
      (wuImprovementAtInfinity true k δ t)).add_const _)
  exact eventually_nhdsWithin_of_forall fun r hr =>
    wuImprovementAtInfinity_firstFunctionalGain_slack k hk hδ hδhi hr hr
      hs hs3 ht ht5 hratio

theorem wuImprovementLimit_firstFunctionalGain
    {δ s t : ℝ} (hδ : 0 < δ) (hδhi : δ ≤ 1 / 10)
    (hs : 2 ≤ s) (hs3 : s ≤ 3) (ht : 3 ≤ t) (ht5 : t ≤ 5)
    (hratio : 2 ≤ t - t / s) :
    firstFunctionalGainPsi δ s t + wuImprovementLimit true δ t +
      (1 / 2) * (∫ u in (1 - 1 / s)..(1 - 1 / t),
        wuImprovementLimit false δ (t * u) / (u * (1 - u))) ≤
      wuImprovementLimit true δ s := by
  have hδhalf : δ < 1 / 2 := by linarith
  have hsconv := wuImprovementAtInfinity_tendsto true hδ hδhalf
    (show 1 ≤ s by linarith) (show s ≤ 10 by linarith)
  have htconv := wuImprovementAtInfinity_tendsto true hδ hδhalf
    (show 1 ≤ t by linarith) (show t ≤ 10 by linarith)
  have hiconv := (firstFunctionalGain_integral_depth_limit hδ hδhalf
    hs (hs3.trans ht) ht ht5).comp (tendsto_add_atTop_nat 1)
  exact le_of_tendsto_of_tendsto
    ((htconv.const_add (firstFunctionalGainPsi δ s t)).add (hiconv.const_mul (1 / 2)))
    hsconv (Eventually.of_forall fun k =>
      wuImprovementAtInfinity_firstFunctionalGain (k + 1) (by omega) hδ hδhi
        hs hs3 ht ht5 hratio)

end Wu2008DoubleSieve

end
