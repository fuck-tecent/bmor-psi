import Mathlib
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart058
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart059
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart060

-- Adapted from subfish-zhou/goldbach-lean, Apache-2.0.

section

-- Source: MathlibNt.Wu2008DoubleSieve.Omega3ErrorBudget

namespace Wu2008DoubleSieve

open Finset Real Filter

open scoped Classical Topology

open MathlibNt.SieveTheory.SingularSeries

noncomputable def omega3ExceptionalOutputs (N : ℕ) (δ : ℝ) : Finset ℕ :=
  range ⌈sqrt ((N : ℝ) ^ (1 / 2 - δ))⌉₊ ∪ N.primeFactors

theorem mem_omega3ExceptionalOutputs {N l : ℕ} {δ : ℝ}
    (hN : N ≠ 0) (hl : l.Prime)
    (hbad : (l : ℝ) < sqrt ((N : ℝ) ^ (1 / 2 - δ)) ∨ l ∣ N) :
    l ∈ omega3ExceptionalOutputs N δ := by
  rcases hbad with hs | hd
  · exact mem_union_left _ (mem_range.mpr (Nat.lt_ceil.mpr hs))
  · exact mem_union_right _ (Nat.mem_primeFactors.mpr ⟨hl, hd, hN⟩)

theorem omega3ExceptionalOutputs_card_le {N : ℕ} {δ : ℝ}
    (hN : 1 ≤ N) (hδ : 0 ≤ δ) :
    ((omega3ExceptionalOutputs N δ).card : ℝ) ≤ 4 * sqrt N := by
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hQ : (N : ℝ) ^ (1 / 2 - δ) ≤ N := by
    simpa only [rpow_one] using
      rpow_le_rpow_of_exponent_le hNr (show 1 / 2 - δ ≤ 1 by linarith)
  have hroot := sqrt_le_sqrt hQ
  have hroot1 : 1 ≤ sqrt (N : ℝ) := by
    simpa only [sqrt_one] using sqrt_le_sqrt hNr
  have hc := Nat.ceil_lt_add_one (sqrt_nonneg ((N : ℝ) ^ (1 / 2 - δ)))
  have hp := primeFactors_card_le_sqrt_add_one N
  have hu : ((omega3ExceptionalOutputs N δ).card : ℝ) ≤
      (⌈sqrt ((N : ℝ) ^ (1 / 2 - δ))⌉₊ : ℝ) + (N.primeFactors.card : ℝ) := by
    have hh := card_union_le (range ⌈sqrt ((N : ℝ) ^ (1 / 2 - δ))⌉₊) N.primeFactors
    rw [card_range] at hh
    exact_mod_cast hh
  linarith

theorem omega3_exceptional_weight_le {i k N : ℕ} {δ Δ C : ℝ} {V : Fin i → ℝ}
    (hN : 2 ≤ N) (hδ : 0 < δ) (hδhi : δ < 1 / 2)
    (hb : wuSourceBox k δ N i Δ V) (hC : 0 ≤ C) :
    (∑ d ∈ boxConvolutionSupport (convolutionWuWindows N Δ V),
      (convolutionCoeff (convolutionWuWindows N Δ V) d : ℝ) *
        (C * ((omega3ExceptionalOutputs N δ).card : ℝ))) ≤
      (4 * C * ((N : ℝ) / (N : ℝ) ^ δ)) *
        boxConvolutionReciprocalMass (convolutionWuWindows N Δ V) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hmass :
      (∑ d ∈ boxConvolutionSupport (convolutionWuWindows N Δ V),
        (convolutionCoeff (convolutionWuWindows N Δ V) d : ℝ)) ≤
      (N : ℝ) ^ (1 / 2 - δ) *
        boxConvolutionReciprocalMass (convolutionWuWindows N Δ V) := by
    unfold boxConvolutionReciprocalMass
    rw [mul_sum]
    apply sum_le_sum
    intro d hd
    have hd' := omega3_source_support_le_Q hN hδ hδhi hb hd
    have hd0 : (0 : ℝ) < d := by exact_mod_cast hd'.1
    rw [← mul_div_assoc]
    apply (le_div_iff₀ hd0).mpr
    simpa only [mul_comm] using mul_le_mul_of_nonneg_left hd'.2
      (Nat.cast_nonneg (convolutionCoeff (convolutionWuWindows N Δ V) d))
  have hrec : 0 ≤ boxConvolutionReciprocalMass (convolutionWuWindows N Δ V) :=
    sum_nonneg fun d _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg d)
  have hpow : sqrt (N : ℝ) * (N : ℝ) ^ (1 / 2 - δ) =
      (N : ℝ) / (N : ℝ) ^ δ := by
    rw [sqrt_eq_rpow, ← rpow_add hNr]
    calc
      _ = (N : ℝ) ^ (1 - δ) := by congr 1; ring
      _ = _ := by rw [rpow_sub hNr, rpow_one]
  calc
    _ = (C * ((omega3ExceptionalOutputs N δ).card : ℝ)) *
        ∑ d ∈ boxConvolutionSupport (convolutionWuWindows N Δ V),
          (convolutionCoeff (convolutionWuWindows N Δ V) d : ℝ) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro d _
      ring
    _ ≤ (C * (4 * sqrt (N : ℝ))) *
        ((N : ℝ) ^ (1 / 2 - δ) *
          boxConvolutionReciprocalMass (convolutionWuWindows N Δ V)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left
        (omega3ExceptionalOutputs_card_le (by omega) hδ.le) hC) hmass
        (sum_nonneg fun d _ => Nat.cast_nonneg _) (by positivity)
    _ = _ := by rw [← hpow]; ring

theorem omega3_power_mass_relative (k : ℕ) {δ ε C ρ : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1 / 2) (hε : 0 < ε)
    (hC : 0 < C) (hρ : 0 < ρ) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
        (C * ((N : ℝ) / (N : ℝ) ^ ρ)) *
          boxConvolutionReciprocalMass (convolutionWuWindows N Δ V) ≤
        ε * boxTheta N ((N : ℝ) ^ (1 / 2 - δ)) (convolutionWuWindows N Δ V) := by
  have hU := liuUniversalProduct_pos
  obtain ⟨T, hT⟩ := eventually_atTop.mp
    (box_eventually_log_power_budget 2
      (show 0 < C / (2 * ε * liuUniversalProduct) by positivity) hρ)
  refine ⟨max 4 T, le_max_left _ _, ?_⟩
  intro N hN i Δ V hb
  have hN4 : 4 ≤ N := (le_max_left _ _).trans hN
  have hpay := hT N ((le_max_right _ _).trans hN)
  have hlog : 0 < log (N : ℝ) := log_pos (by exact_mod_cast (show 1 < N by omega))
  have hcoef : C * ((N : ℝ) / (N : ℝ) ^ ρ) ≤
      ε * (2 * liuUniversalProduct * (N : ℝ) / log N ^ 2) := by
    calc
      _ ≤ C * ((N : ℝ) /
          ((C / (2 * ε * liuUniversalProduct)) * log (N : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_left (Nat.cast_nonneg N) (by positivity) hpay) hC.le
      _ = _ := by field_simp
  have hmass : 0 ≤ boxConvolutionReciprocalMass (convolutionWuWindows N Δ V) :=
    sum_nonneg fun d _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg d)
  calc
    _ ≤ (ε * (2 * liuUniversalProduct * (N : ℝ) / log N ^ 2)) *
        boxConvolutionReciprocalMass (convolutionWuWindows N Δ V) :=
      mul_le_mul_of_nonneg_right hcoef hmass
    _ = ε * ((2 * liuUniversalProduct * (N : ℝ) / log N ^ 2) *
        boxConvolutionReciprocalMass (convolutionWuWindows N Δ V)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (omega3_source_theta_lower hN4 hδ hδhi hb) hε.le

theorem omega3_exceptional_weight_relative (k : ℕ) {δ ε C : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1 / 2) (hε : 0 < ε) (hC : 0 < C) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
        (∑ d ∈ boxConvolutionSupport (convolutionWuWindows N Δ V),
          (convolutionCoeff (convolutionWuWindows N Δ V) d : ℝ) *
            (C * ((omega3ExceptionalOutputs N δ).card : ℝ))) ≤
          ε * boxTheta N ((N : ℝ) ^ (1 / 2 - δ)) (convolutionWuWindows N Δ V) := by
  obtain ⟨T, hT4, hT⟩ := omega3_power_mass_relative k hδ hδhi hε
    (show 0 < 4 * C by positivity) hδ
  refine ⟨T, hT4, ?_⟩
  intro N hN i Δ V hb
  exact (omega3_exceptional_weight_le (show 2 ≤ N by omega) hδ hδhi hb hC.le).trans
    (hT N hN i Δ V hb)

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.Omega3SwitchingExceptional

namespace Wu2008DoubleSieve

open Finset Real

open scoped Classical

noncomputable def omega3ExceptionalOutputFibre (N d p1 p2 p3 : ℕ) (δ : ℝ) : Finset ℕ :=
  (sourceSieveCarrier N (d * p1 * p2 * p3) (d * p1 * N) (p2 : ℝ)).filter
    fun ell => ell ∈ omega3ExceptionalOutputs N δ

noncomputable def omega3ExceptionalOutputCount {i : ℕ} (N : ℕ) (δ s t : ℝ)
    (W : Fin i → Finset ℕ) : ℝ :=
  omega3LabelSum N δ s t W fun d p1 p2 p3 =>
    (omega3ExceptionalOutputFibre N d p1 p2 p3 δ).card

theorem omega3_fibre_switching_exceptional_bound {N d p1 p2 p3 : ℕ} {δ : ℝ}
    (hN : 4 ≤ N) (heven : Even N) (hd : 0 < d)
    (h1 : p1.Prime) (h1N : p1.Coprime N) (h2N : p2.Coprime N) :
    (sourceSieveCarrier N (d * p1 * p2 * p3) (d * p1 * N) (p2 : ℝ)).card ≤
      (omega3SiftedSwitchedFibre N d p1 p2 p3 (sqrt ((N : ℝ) ^ (1 / 2 - δ)))).card +
      (omega3BadDFibre N d p1 p2 p3).card +
      (omega3ExceptionalOutputFibre N d p1 p2 p3 δ).card := by
  let Z := sqrt ((N : ℝ) ^ (1 / 2 - δ))
  have hcover :
      sourceSieveCarrier N (d * p1 * p2 * p3) (d * p1 * N) (p2 : ℝ) ⊆
        (omega3GoodOriginalFibre N d p1 p2 p3 Z ∪ omega3BadDFibre N d p1 p2 p3) ∪
          omega3ExceptionalOutputFibre N d p1 p2 p3 δ := by
    intro ell hell
    by_cases hd' : Omega3BadD N d ell
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hell, hd'⟩))
    by_cases he : ell ∈ omega3ExceptionalOutputs N δ
    · exact mem_union_right _ (mem_filter.mpr ⟨hell, he⟩)
    have hp := (mem_filter.mp hell).2.1
    have hdiv : ¬ell ∣ N := fun h =>
      he (mem_omega3ExceptionalOutputs (by omega) hp (Or.inr h))
    have hlarge : Z ≤ (ell : ℝ) := by
      by_contra hl
      exact he (mem_omega3ExceptionalOutputs (by omega) hp (Or.inl (lt_of_not_ge hl)))
    exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hell, hd', hdiv, hlarge⟩))
  have hc := card_le_card hcover
  have h01 := card_union_le (omega3GoodOriginalFibre N d p1 p2 p3 Z)
    (omega3BadDFibre N d p1 p2 p3)
  have h012 := card_union_le
    (omega3GoodOriginalFibre N d p1 p2 p3 Z ∪ omega3BadDFibre N d p1 p2 p3)
    (omega3ExceptionalOutputFibre N d p1 p2 p3 δ)
  have hg := omega3_good_original_injects (p3 := p3) (Z := Z) hN heven hd h1 h1N h2N
  dsimp only [Z] at hc h01 h012 hg
  omega

theorem wuOmega3Sum_le_switched_add_badD_add_exceptional {i N : ℕ} {δ s t : ℝ}
    {W : Fin i → Finset ℕ} (hN : 4 ≤ N) (heven : Even N)
    (hd : ∀ d ∈ boxConvolutionSupport W, 0 < d) :
    wuOmega3Sum N δ s t W ≤
      omega3SwitchedSiftedCount N δ s t (sqrt ((N : ℝ) ^ (1 / 2 - δ))) W +
      omega3BadDCount N δ s t W +
      omega3ExceptionalOutputCount N δ s t W := by
  rw [wuOmega3Sum_eq_original_label_count]
  unfold omega3SwitchedSiftedCount omega3BadDCount omega3ExceptionalOutputCount
  rw [← omega3LabelSum_add, ← omega3LabelSum_add]
  apply omega3LabelSum_mono
  intro d hd' p3 _ p2 h2 p1 h1
  have h := omega3_fibre_switching_exceptional_bound (p3 := p3) (δ := δ) hN heven (hd d hd')
    (mem_primeWindow.mp h1).1 (mem_primeWindow.mp h1).2.1 (mem_primeWindow.mp h2).2.1
  exact_mod_cast h

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.Omega3Relative

namespace Wu2008DoubleSieve

open Finset Real

open scoped Classical

theorem omega3_badD_relative (k : ℕ) {δ ε : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1 / 2) (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
      ∀ s t : ℝ, 2 ≤ s → s ≤ t → t ≤ 10 →
        omega3BadDCount N δ s t (convolutionWuWindows N Δ V) ≤
          ε * boxTheta N ((N : ℝ) ^ (1 / 2 - δ)) (convolutionWuWindows N Δ V) := by
  let η := wuLocalExponent k δ / 10
  have hη : 0 < η := div_pos (wuLocalExponent_pos k hδ hδhi) (by norm_num)
  obtain ⟨T0, hT04, hT0⟩ := omega3_source_window_lower k hδ hδhi
  obtain ⟨T1, _, hT1⟩ := omega3_power_mass_relative k hδ hδhi hε
    (show 0 < (1 / η) ^ 4 by positivity) hη
  refine ⟨max T0 T1, hT04.trans (le_max_left _ _), ?_⟩
  intro N hN he i Δ V hb s t hs hst ht
  have hN0 := (le_max_left T0 T1).trans hN
  have hN4 := hT04.trans hN0
  have hsp := fun d hd => wu_buchstab_prime_window_bounds (d := d)
    (show 2 ≤ N by omega) hδ hδhi hb hs hst ht hd
  have hf := omega3_badDCount_le_reciprocal_mass (s := s) (convolutionWuWindows N Δ V)
    hN4 he hη (fun d hd => ⟨(hsp d hd).1, (hsp d hd).2.1⟩)
    (fun d hd => (hsp d hd).2.2.2.1) (by
      intro d hd q hq
      have hq' := Nat.mem_primeFactors.mp hq
      exact omega3_support_prime_lower _ (fun j p hp =>
        ⟨(hT0 N hN0 i Δ V hb j p hp).1, (hT0 N hN0 i Δ V hb j p hp).2.2⟩)
        hd hq'.1 hq'.2.1)
  exact hf.trans (hT1 N ((le_max_right _ _).trans hN) i Δ V hb)

theorem omega3_exceptional_count_le {i N : ℕ} {δ s t η : ℝ}
    (W : Fin i → Finset ℕ) (hN : 4 ≤ N) (he : Even N) (hη : 0 < η)
    (hlow : ∀ d ∈ boxConvolutionSupport W, (N : ℝ) ^ η ≤ wuLocalCutoff N δ d t) :
    omega3ExceptionalOutputCount N δ s t W ≤
      ∑ d ∈ boxConvolutionSupport W, (convolutionCoeff W d : ℝ) *
        ((1 / η) ^ 3 * ((omega3ExceptionalOutputs N δ).card : ℝ)) := by
  unfold omega3ExceptionalOutputCount omega3LabelSum omega3ExceptionalOutputFibre
  apply sum_le_sum
  intro d hd
  exact mul_le_mul_of_nonneg_left
    (omega3_source_filter_sum_le_outputs (fun ell => ell ∈ omega3ExceptionalOutputs N δ)
      (omega3ExceptionalOutputs N δ) hN he hη (hlow d hd) (fun _ _ _ h => h))
    (Nat.cast_nonneg _)

theorem omega3_exceptional_relative (k : ℕ) {δ ε : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1 / 2) (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
      ∀ s t : ℝ, 2 ≤ s → s ≤ t → t ≤ 10 →
        omega3ExceptionalOutputCount N δ s t (convolutionWuWindows N Δ V) ≤
          ε * boxTheta N ((N : ℝ) ^ (1 / 2 - δ)) (convolutionWuWindows N Δ V) := by
  let η := wuLocalExponent k δ / 10
  have hη : 0 < η := div_pos (wuLocalExponent_pos k hδ hδhi) (by norm_num)
  obtain ⟨T, hT4, hT⟩ := omega3_exceptional_weight_relative k hδ hδhi hε
    (show 0 < (1 / η) ^ 3 by positivity)
  refine ⟨T, hT4, ?_⟩
  intro N hN he i Δ V hb s t hs hst ht
  have hN4 := hT4.trans hN
  have hf := omega3_exceptional_count_le (s := s) (convolutionWuWindows N Δ V) hN4 he hη
    (fun d hd => (wu_buchstab_prime_window_bounds (d := d) (show 2 ≤ N by omega)
      hδ hδhi hb hs hst ht hd).2.2.2.1)
  exact hf.trans (hT N hN i Δ V hb)

theorem wu04_54 (k : ℕ) {δ ε : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1 / 2) (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N0 : ℕ, T ≤ N0 → ∀ N : ℕ, N0 ≤ N → Even N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
      ∀ s t : ℝ, 2 ≤ s → s ≤ t → t ≤ 10 →
        wuOmega3Sum N δ s t (convolutionWuWindows N Δ V) ≤
          omega3SwitchedSiftedCount N δ s t (sqrt ((N : ℝ) ^ (1 / 2 - δ)))
            (convolutionWuWindows N Δ V) +
          ε * boxTheta N ((N : ℝ) ^ (1 / 2 - δ)) (convolutionWuWindows N Δ V) := by
  obtain ⟨T1, hT14, hT1⟩ := omega3_badD_relative k hδ hδhi (half_pos hε)
  obtain ⟨T2, _, hT2⟩ := omega3_exceptional_relative k hδ hδhi (half_pos hε)
  refine ⟨max T1 T2, hT14.trans (le_max_left _ _), ?_⟩
  intro N0 hN0 N hN he i Δ V hb s t hs hst ht
  have hN1 := (le_max_left T1 T2).trans (hN0.trans hN)
  have hN4 := hT14.trans hN1
  have h1 := hT1 N hN1 he i Δ V hb s t hs hst ht
  have h2 := hT2 N ((le_max_right _ _).trans (hN0.trans hN)) he i Δ V hb s t hs hst ht
  have hf := wuOmega3Sum_le_switched_add_badD_add_exceptional (δ := δ) (s := s) (t := t)
    (W := convolutionWuWindows N Δ V) hN4 he (fun d hd =>
      (omega3_source_support_le_Q (by omega) hδ hδhi hb hd).1)
  linarith

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.OmegaWeighted

namespace Wu2008DoubleSieve

open Finset Real

open scoped Classical

theorem omega_source_single_carrier (N d : ℕ) {p : ℕ} {z : ℝ}
    (hp : p.Prime) (hz : z ≤ (p : ℝ)) :
    sourceSieveCarrier N (d * p) (d * N) z =
      sieveCarrier N (d * p) (d * N) z := by
  rw [sourceSieveCarrier_eq_ite, ite_eq_left]
  exact (sifted_mul_iff _ _ _ _).mpr
    ⟨fun q hq hcop hqz =>
      siftedLE_of_dvd_modulus (dvd_mul_right d N) z q hq hcop hqz.le,
      sifted_prime_of_le hp hz⟩

theorem omega_source_triple_carrier (N d a : ℕ) {b c : ℕ}
    (hb : b.Prime) (hc : c.Prime) (hbc : b ≤ c) :
    sourceSieveCarrier N (d * a * b * c) (d * a * N) (b : ℝ) =
      sieveCarrier N (d * a * b * c) (d * a * N) (b : ℝ) := by
  simpa only [Nat.mul_comm N (d * a)] using
    (source_strict_triple_carrier (N := N) (a := d * a) hb hc hbc)

theorem omega_selected_weight (N d : ℕ) {z w : ℝ} (hzw : z ≤ w) :
    2 * (sourceSieveCount N d (d * N) w : ℝ) ≤
      2 * (sourceSieveCount N d (d * N) z : ℝ) -
        (∑ p ∈ primeWindow (d * N) z w,
          (sourceSieveCount N (d * p) (d * N) z : ℝ)) +
        ∑ t ∈ orderedTriples (primeWindow (d * N) z w),
          (sourceSieveCount N (d * t.1 * t.2.1 * t.2.2)
            (d * t.1 * N) (t.2.1 : ℝ) : ℝ) := by
  have h := goldbach_three_prime_upper_weight N d (d * N) hzw
  have hbase (v : ℝ) : sieveCount N d (d * N) v =
      sourceSieveCount N d (d * N) v := by
    unfold sieveCount sourceSieveCount
    rw [sourceSieveCarrier_of_dvd_modulus N (dvd_mul_right d N)]
  have hsingle :
      (∑ p ∈ primeWindow (d * N) z w, sieveCount N (d * p) (d * N) z) =
        ∑ p ∈ primeWindow (d * N) z w, sourceSieveCount N (d * p) (d * N) z := by
    apply sum_congr rfl
    intro p hp
    unfold sieveCount sourceSieveCount
    rw [omega_source_single_carrier N d (mem_primeWindow.mp hp).1
      (mem_primeWindow.mp hp).2.2.1]
  have htriple :
      (∑ t ∈ orderedTriples (primeWindow (d * N) z w),
        sieveCount N (d * (t.1 * t.2.1 * t.2.2)) (d * N * t.1) (t.2.1 : ℝ)) =
      ∑ t ∈ orderedTriples (primeWindow (d * N) z w),
        sourceSieveCount N (d * t.1 * t.2.1 * t.2.2)
          (d * t.1 * N) (t.2.1 : ℝ) := by
    apply sum_congr rfl
    intro t ht
    obtain ⟨_, _, _, hb, _, hc, _, _, _, hbc⟩ := mem_s3_ordered_triples.mp ht
    simpa only [sieveCount, sourceSieveCount, mul_assoc, mul_comm, mul_left_comm] using
      (congrArg (fun A : Finset ℕ => (A.card : ℤ))
        (omega_source_triple_carrier N d t.1 hb hc hbc.le)).symm
  rw [hbase w, hbase z, hsingle, htriple] at h
  exact_mod_cast h

noncomputable def wuOmegaRepeated (N d : ℕ) (δ s t : ℝ) : ℝ :=
  ∑ p ∈ (primeWindow N (wuLocalCutoff N δ d t)
      (wuLocalCutoff N δ d s)).filter (fun p => p ∣ d),
    (sourceSieveCount N (d * p) (d * N) (wuLocalCutoff N δ d t) : ℝ)

noncomputable def wuOmegaRepeatedSum {i : ℕ} (N : ℕ) (δ s t : ℝ)
    (W : Fin i → Finset ℕ) : ℝ :=
  ∑ d ∈ boxConvolutionSupport W,
    (convolutionCoeff W d : ℝ) * wuOmegaRepeated N d δ s t

theorem omega_triple_sum_eq (N d : ℕ) (δ s t : ℝ) :
    (∑ v ∈ orderedTriples (primeWindow N (wuLocalCutoff N δ d t)
        (wuLocalCutoff N δ d s)),
      (sourceSieveCount N (d * v.1 * v.2.1 * v.2.2)
        (d * v.1 * N) (v.2.1 : ℝ) : ℝ)) = wuOmega3 N d δ s t := by
  have h := sum_s3_orderedTriples_descending N (wuLocalCutoff N δ d t)
    (wuLocalCutoff N δ d s)
    (fun v => sourceSieveCount N (d * v.1 * v.2.1 * v.2.2)
      (d * v.1 * N) (v.2.1 : ℝ))
  unfold wuOmega3
  exact_mod_cast h

noncomputable def wuOmegaSelectedTriple (N d : ℕ) (δ s t : ℝ) : ℝ :=
  ∑ v ∈ orderedTriples (primeWindow (d * N) (wuLocalCutoff N δ d t)
      (wuLocalCutoff N δ d s)),
    (sourceSieveCount N (d * v.1 * v.2.1 * v.2.2)
      (d * v.1 * N) (v.2.1 : ℝ) : ℝ)

noncomputable def wuOmegaSelectedSlack (N d : ℕ) (δ s t : ℝ) : ℝ :=
  2 * (sourceSieveCount N d (d * N) (wuLocalCutoff N δ d t) : ℝ) -
    (∑ p ∈ primeWindow (d * N) (wuLocalCutoff N δ d t) (wuLocalCutoff N δ d s),
      (sourceSieveCount N (d * p) (d * N) (wuLocalCutoff N δ d t) : ℝ)) +
    wuOmegaSelectedTriple N d δ s t -
    2 * (sourceSieveCount N d (d * N) (wuLocalCutoff N δ d s) : ℝ)

noncomputable def wuOmegaTripleWindowGain (N d : ℕ) (δ s t : ℝ) : ℝ :=
  wuOmega3 N d δ s t - wuOmegaSelectedTriple N d δ s t

theorem wuOmegaSelectedSlack_nonneg (N d : ℕ) {δ s t : ℝ}
    (hcut : wuLocalCutoff N δ d t ≤ wuLocalCutoff N δ d s) :
    0 ≤ wuOmegaSelectedSlack N d δ s t := by
  exact sub_nonneg.mpr (omega_selected_weight N d hcut)

theorem wuOmegaTripleWindowGain_nonneg (N d : ℕ) (δ s t : ℝ) :
    0 ≤ wuOmegaTripleWindowGain N d δ s t := by
  have hsub : orderedTriples (primeWindow (d * N)
      (wuLocalCutoff N δ d t) (wuLocalCutoff N δ d s)) ⊆
      orderedTriples (primeWindow N
        (wuLocalCutoff N δ d t) (wuLocalCutoff N δ d s)) := by
    intro v hv
    obtain ⟨hv, hab, hbc⟩ := mem_filter.mp hv
    obtain ⟨ha, hbc'⟩ := mem_product.mp hv
    obtain ⟨hb, hc⟩ := mem_product.mp hbc'
    have hw : primeWindow (d * N) (wuLocalCutoff N δ d t)
        (wuLocalCutoff N δ d s) ⊆ primeWindow N
        (wuLocalCutoff N δ d t) (wuLocalCutoff N δ d s) := by
      rw [primeWindow_mul_eq_filter]
      exact filter_subset _ _
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hw ha, mem_product.mpr ⟨hw hb, hw hc⟩⟩,
      hab, hbc⟩
  have htr := sum_le_sum_of_subset_of_nonneg hsub
    (fun v _ _ => (show (0 : ℝ) ≤
      (sourceSieveCount N (d * v.1 * v.2.1 * v.2.2)
        (d * v.1 * N) (v.2.1 : ℝ) : ℝ) by unfold sourceSieveCount; positivity))
  rw [omega_triple_sum_eq] at htr
  exact sub_nonneg.mpr htr

theorem wu_omega_weighted_decomposition (N d : ℕ) (δ s t : ℝ) :
    wuOmega1 N d δ t - wuOmega2 N d δ s t + wuOmega3 N d δ s t +
        wuOmegaRepeated N d δ s t =
      2 * (sourceSieveCount N d (d * N) (wuLocalCutoff N δ d s) : ℝ) +
        wuOmegaSelectedSlack N d δ s t + wuOmegaTripleWindowGain N d δ s t := by
  have hdiff := primeWindow_modulus_sum_difference N d
    (wuLocalCutoff N δ d t) (wuLocalCutoff N δ d s)
    (fun p => (sourceSieveCount N (d * p) (d * N) (wuLocalCutoff N δ d t) : ℝ))
  dsimp only [wuOmega1, wuOmegaRepeated, wuOmega2, wuOmegaSelectedSlack,
    wuOmegaTripleWindowGain]
  linarith

theorem wu_omega_weighted_finite (N d : ℕ) {δ s t : ℝ}
    (hcut : wuLocalCutoff N δ d t ≤ wuLocalCutoff N δ d s) :
    2 * (sourceSieveCount N d (d * N) (wuLocalCutoff N δ d s) : ℝ) ≤
      wuOmega1 N d δ t - wuOmega2 N d δ s t + wuOmega3 N d δ s t +
        wuOmegaRepeated N d δ s t := by
  rw [wu_omega_weighted_decomposition]
  have hs := wuOmegaSelectedSlack_nonneg N d hcut
  have hg := wuOmegaTripleWindowGain_nonneg N d δ s t
  linarith

theorem wu_omega_weighted_box {i N : ℕ} {δ s t : ℝ} (W : Fin i → Finset ℕ)
    (hcut : ∀ d ∈ boxConvolutionSupport W,
      wuLocalCutoff N δ d t ≤ wuLocalCutoff N δ d s) :
    2 * wuBoxPhi N δ W s ≤ wuOmega1Sum N δ t W - wuOmega2Sum N δ s t W +
      wuOmega3Sum N δ s t W + wuOmegaRepeatedSum N δ s t W := by
  have h := sum_le_sum (fun d hd => mul_le_mul_of_nonneg_left
    (wu_omega_weighted_finite N d (hcut d hd))
    (Nat.cast_nonneg (convolutionCoeff W d) : (0 : ℝ) ≤ _))
  simpa only [wuBoxPhi, convolutionSieveCount, wuOmega1Sum, wuOmega2Sum,
    wuOmega3Sum, wuOmegaRepeatedSum, mul_add, mul_sub, sum_add_distrib,
    sum_sub_distrib, mul_left_comm (convolutionCoeff W _ : ℝ) 2,
    ← mul_sum, boxConvolutionSupport] using h

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.ImprovementEffectiveIntegrals

namespace Wu2008DoubleSieve

open Filter Real MeasureTheory

open scoped Topology Interval

theorem wuEffectiveCoefficient_integral_eventually (upper : Bool) (k : ℕ) (hk : 1 ≤ k)
    {δ s t : ℝ} (hδ : 0 < δ) (hδhi : δ < 1 / 2)
    (hs : 2 ≤ s) (hst : s ≤ t) (ht : t ≤ 10) :
    ∀ᶠ N0 : ℕ in atTop,
      (∫ u in (s - 1)..(t - 1), wuEffectiveCoefficient upper k δ N0 u / u) =
        if upper then
          wuLowerCoefficient t - wuLowerCoefficient s -
            ∫ u in (s - 1)..(t - 1), wuImprovementAt true k δ u N0 / u
        else
          wuUpperCoefficient t - wuUpperCoefficient s +
            ∫ u in (s - 1)..(t - 1), wuImprovementAt false k δ u N0 / u := by
  have h1 : 1 ≤ s - 1 := by linarith
  have hst' : s - 1 ≤ t - 1 := by linarith
  have ht' : t - 1 ≤ 10 := by linarith
  filter_upwards [wuImprovementAt_eventually_intervalIntegrable upper k hk hδ hδhi
    h1 hst' ht'] with N0 hi
  cases upper
  · simp only [wuEffectiveCoefficient, Bool.false_eq_true, ite_false, add_div]
    rw [intervalIntegral.integral_add
      (wuLowerCoefficient_div_intervalIntegrable (by linarith) hst') hi,
      ← wuUpperCoefficient_sub_eq_integral hs hst]
  · simp only [wuEffectiveCoefficient, ite_true, sub_div]
    rw [intervalIntegral.integral_sub
      (wuUpperCoefficient_div_intervalIntegrable (by linarith) hst') hi,
      ← wuLowerCoefficient_sub_eq_integral hs hst]

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.Omega3SharedPrimeRoughness

namespace Wu2008DoubleSieve

open Finset Real

open scoped Classical

theorem omega3_shared_prime_non_coprime_reciprocal_le (N q : ℕ) (E : Finset ℕ)
    {Y : ℝ} (hY : 0 < Y) (hq : 0 < q) (hqN : q ≤ N)
    (hE : ∀ e ∈ E, 0 < e ∧ e ≤ N)
    (hrough : ∀ e ∈ E, ∀ p : ℕ, p.Prime → p ∣ e → p ∣ q → Y ≤ p) :
    (∑ e ∈ E.filter (fun e => ¬ e.Coprime q), 1 / (e : ℝ)) ≤
      (1 + log N) * log N / (Y * log 2) := by
  let P := q.primeFactors.filter (fun p : ℕ => Y ≤ (p : ℝ))
  have hlog : 0 ≤ log (N : ℝ) := log_natCast_nonneg N
  have hsum :
      (∑ e ∈ E.filter (fun e => ¬ e.Coprime q), 1 / (e : ℝ)) ≤
        ∑ p ∈ P, ∑ e ∈ (Icc 1 N).filter (fun e => p ∣ e), 1 / (e : ℝ) := by
    calc
      _ ≤ ∑ e ∈ E.filter (fun e => ¬ e.Coprime q),
          ∑ p ∈ P, if p ∣ e then 1 / (e : ℝ) else 0 := by
        apply sum_le_sum
        intro e he
        obtain ⟨he, hbad⟩ := mem_filter.mp he
        obtain ⟨p, hp, hpe, hpq⟩ := Nat.Prime.not_coprime_iff_dvd.mp hbad
        have hpP : p ∈ P := mem_filter.mpr
          ⟨Nat.mem_primeFactors.mpr ⟨hp, hpq, Nat.ne_of_gt hq⟩, hrough e he p hp hpe hpq⟩
        simpa only [ite_eq_left hpe] using
          (single_le_sum (f := fun r : ℕ => if r ∣ e then 1 / (e : ℝ) else 0)
            (fun r _ => by positivity) hpP :
            (if p ∣ e then 1 / (e : ℝ) else 0) ≤
              ∑ r ∈ P, if r ∣ e then 1 / (e : ℝ) else 0)
      _ = ∑ p ∈ P, ∑ e ∈ E.filter (fun e => ¬ e.Coprime q),
          if p ∣ e then 1 / (e : ℝ) else 0 := sum_comm
      _ ≤ _ := by
        apply sum_le_sum
        intro p _
        rw [← sum_filter]
        apply sum_le_sum_of_subset_of_nonneg
        · intro e he
          obtain ⟨he, hp⟩ := mem_filter.mp he
          have heE := (mem_filter.mp he).1
          exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(hE e heE).1, (hE e heE).2⟩, hp⟩
        · intro e _ _
          positivity
  have hcard : (P.card : ℝ) ≤ log N / log 2 := by
    have hω := primeFactors_card_mul_log_two_le q hq
    have hl : log (q : ℝ) ≤ log N :=
      log_le_log (by exact_mod_cast hq) (by exact_mod_cast hqN)
    apply (le_div_iff₀ (log_pos (by norm_num : (1 : ℝ) < 2))).mpr
    have hc : (P.card : ℝ) ≤ q.primeFactors.card := by
      exact_mod_cast card_le_card (filter_subset _ _)
    nlinarith [log_pos (by norm_num : (1 : ℝ) < 2)]
  calc
    _ ≤ ∑ p ∈ P, ∑ e ∈ (Icc 1 N).filter (fun e => p ∣ e), 1 / (e : ℝ) := hsum
    _ ≤ ∑ _p ∈ P, (1 + log N) / Y := by
      apply sum_le_sum
      intro p hp
      obtain ⟨hp, hYp⟩ := mem_filter.mp hp
      exact (omega3_reciprocal_multiples_le N p
        (Nat.prime_of_mem_primeFactors hp).pos).trans
          (div_le_div_of_nonneg_left (by positivity) hY hYp)
    _ = (P.card : ℝ) * ((1 + log N) / Y) := by simp
    _ ≤ (log N / log 2) * ((1 + log N) / Y) :=
      mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = _ := by ring

theorem omega3_relative_rough_non_coprime_reciprocal_le (N q : ℕ) (E : Finset ℕ)
    {Y : ℝ} (hY : 0 < Y) (hq : 0 < q) (hqN : q ≤ N) (hcop : q.Coprime N)
    (hE : ∀ e ∈ E, 0 < e ∧ e ≤ N)
    (hrough : ∀ e ∈ E, ∀ p : ℕ, p.Prime → p ∣ e → p.Coprime N → Y ≤ p) :
    (∑ e ∈ E.filter (fun e => ¬ e.Coprime q), 1 / (e : ℝ)) ≤
      (1 + log N) * log N / (Y * log 2) := by
  apply omega3_shared_prime_non_coprime_reciprocal_le N q E hY hq hqN hE
  intro e he p hp hpe hpq
  exact hrough e he p hp hpe (hcop.of_dvd_left hpq)

namespace RelativeRoughness

theorem of_sifted {M N n : ℕ} {Y z : ℝ} (hs : Sifted M n z) (hYz : Y ≤ z)
    (hM : ∀ p : ℕ, p.Prime → p ∣ M → p.Coprime N → Y ≤ (p : ℝ)) :
    ∀ p : ℕ, p.Prime → p ∣ n → p.Coprime N → Y ≤ (p : ℝ) := by
  intro p hp hpn hcop
  by_cases hpm : p ∣ M
  · exact hM p hp hpm hcop
  · by_contra hy
    exact hs p hp (hp.coprime_iff_not_dvd.mpr hpm) ((lt_of_not_ge hy).trans_le hYz) hpn

theorem mul {N a b : ℕ} {Y : ℝ}
    (ha : ∀ p : ℕ, p.Prime → p ∣ a → p.Coprime N → Y ≤ (p : ℝ))
    (hb : ∀ p : ℕ, p.Prime → p ∣ b → p.Coprime N → Y ≤ (p : ℝ)) :
    ∀ p : ℕ, p.Prime → p ∣ a * b → p.Coprime N → Y ≤ (p : ℝ) := by
  intro p hp hd hc
  exact (hp.dvd_mul.mp hd).elim (fun h => ha p hp h hc) (fun h => hb p hp h hc)

theorem prefix_prod (pre : List ℕ) {Y : ℝ}
    (hpre : ∀ r ∈ pre, r.Prime ∧ Y ≤ (r : ℝ)) :
    ∀ p : ℕ, p.Prime → p ∣ pre.prod → Y ≤ (p : ℝ) := by
  induction pre with
  | nil =>
    intro p hp hd
    exact (hp.ne_one (Nat.dvd_one.mp hd)).elim
  | cons r pre ih =>
    intro p hp hd
    have hr := hpre r (by simp)
    have htail := ih (fun s hs => hpre s (by simp [hs]))
    rcases hp.dvd_mul.mp (show p ∣ r * pre.prod from hd) with h | h
    · have he : p = r := (Nat.dvd_prime hr.1).mp h |>.resolve_left hp.ne_one
      simpa only [he] using hr.2
    · exact htail p hp h

theorem masked_prefix {N d n : ℕ} (pre : List ℕ) {Y z : ℝ}
    (hs : Sifted (d * pre.prod * N) n z) (hYz : Y ≤ z)
    (hd : ∀ p : ℕ, p.Prime → p ∣ d → Y ≤ (p : ℝ))
    (hpre : ∀ r ∈ pre, r.Prime ∧ Y ≤ (r : ℝ)) :
    ∀ p : ℕ, p.Prime → p ∣ d * pre.prod * n → p.Coprime N → Y ≤ (p : ℝ) := by
  have hdp : ∀ p : ℕ, p.Prime → p ∣ d * pre.prod → p.Coprime N → Y ≤ (p : ℝ) :=
    mul (fun p hp h _ => hd p hp h) (fun p hp h _ => prefix_prod pre hpre p hp h)
  have hn := of_sifted hs hYz (N := N) (fun p hp h hc => by
    rcases hp.dvd_mul.mp h with h | h
    · exact hdp p hp h hc
    · exact (hp.coprime_iff_not_dvd.mp hc h).elim)
  exact mul hdp hn

end RelativeRoughness

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.SieveTheory.LiLiuPrereqWFFamilyDensity

namespace MathlibNt.SieveTheory.LiLiuPrereqWF

open Finset ArithmeticFunction SmallRosser

open JurkatRichert1965ChenGammaOneQOne

open scoped Classical

theorem roughSignedDensity_abs_le_euler (upper : Bool) (b c : ℕ → ℝ)
    (D : ℝ) (R : Finset ℕ) (g : ℕ → ℝ) (hg : ∀ p ∈ R, 0 ≤ g p) :
    |roughSignedDensity upper b c D R g| ≤ ∏ p ∈ R, (1 + g p) := by
  rw [roughSignedDensity, prod_one_add]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro s hs
  have hp : 0 ≤ ∏ p ∈ s, g p := prod_nonneg (fun p hp => hg p (mem_powerset.mp hs hp))
  have hc : |normalizedSignedSet upper b c D s| ≤ 1 := by
    cases upper <;> simp only [normalizedSignedSet, normalizedUpperSet, normalizedLowerSet,
      Bool.false_eq_true, ite_true, ite_false] <;> split_ifs <;> norm_num
  rw [abs_mul, abs_of_nonneg hp]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hc hp

private theorem wu1753_euler_partition (P : Finset ℕ) (D ε : ℝ) (g : ℕ → ℝ) :
    (∏ p ∈ geometricSmallPrimes P D ε, (1 - g p)) *
      (∏ p ∈ P \ geometricSmallPrimes P D ε, (1 - g p)) =
        ∏ p ∈ P, (1 - g p) := by
  have hB : geometricSmallPrimes P D ε ⊆ P := filter_subset _ _
  rw [mul_comm, ← prod_union sdiff_disjoint,
    sdiff_union_of_subset hB]

theorem exists_signedFamilyDensity_coarse_comparison_target :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε < 1 / 8 →
      ∃ D₀ : ℝ, 2 ≤ D₀ ∧ ∀ D : ℝ, D₀ ≤ D →
        ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) →
          (∀ p ∈ P \ geometricSmallPrimes P D ε, (p : ℝ) < Real.sqrt D) →
          ∀ ω : ArithmeticFunction ℝ, ω.IsMultiplicative →
            (∀ p ∈ P, 0 ≤ ω p / (p : ℝ) ∧ ω p / (p : ℝ) < 1) →
            ∀ K : ℝ, 0 ≤ K → DimensionOneProductBound P (primeDensity ω) K →
              ∀ upper : Bool,
                let B := geometricSmallPrimes P D ε
                let g := primeDensity ω
                |signedFamilyDensity upper P D ε (geometricSieveLabel D ε) g -
                    (∏ p ∈ B, (1 - g p)) * roughOrdinaryDensity upper D (P \ B) g| ≤
                  (∏ p ∈ P, (1 - g p)) * C *
                    (ε + (ε ^ 8)⁻¹ * Real.exp (6 * K + 2) *
                      Real.log D ^ (-(1 / 3 : ℝ))) := by
  obtain ⟨Cr, hCr, hr⟩ := exists_signedFamilyDensity_replacement_target
  obtain ⟨Cs, hCs, hs⟩ := exists_smallWeight_source_fundamental_density
  refine ⟨Cr + 120 * Cs + 20, by positivity, ?_⟩
  intro ε hε hεsmall
  obtain ⟨Dr, hDr, hr⟩ := hr ε hε hεsmall
  obtain ⟨Ds, hDs, hs⟩ := hs ε hε hεsmall
  refine ⟨max (max Dr Ds) (Real.exp (1 / ε ^ 2)),
    hDr.trans ((le_max_left _ _).trans (le_max_left _ _)), ?_⟩
  intro D hD P hP hcut ω hω hg K hK hdim upper
  have hDbase : max Dr Ds ≤ D := (le_max_left _ _).trans hD
  have hDrD : Dr ≤ D := (le_max_left _ _).trans hDbase
  have hDsD : Ds ≤ D := (le_max_right _ _).trans hDbase
  have hD2 : 2 ≤ D := hDr.trans hDrD
  have hlog : 0 < Real.log D := Real.log_pos (by linarith)
  have hlarge : 1 ≤ ε ^ 2 * Real.log D := by
    have hh := Real.log_le_log (Real.exp_pos (1 / ε ^ 2))
      ((le_max_right _ _).trans hD)
    rw [Real.log_exp] at hh
    exact (div_le_iff₀ (sq_pos_of_pos hε)).mp hh |>.trans_eq (mul_comm _ _)
  let B := geometricSmallPrimes P D ε
  let R := P \ B
  let g := primeDensity ω
  let b := fun p => geometricLower D ε (ε ^ 9) (geometricSieveLabel D ε p)
  let c := fun p => b p ^ (1 + ε ^ 9)
  let VB := ∏ p ∈ B, (1 - g p)
  let VR := ∏ p ∈ R, (1 - g p)
  let V := ∏ p ∈ P, (1 - g p)
  let E := Real.exp (-(1 / ε)) + Real.exp (Real.sqrt K - 1 / ε) *
    (ε * Real.log D) ^ (-(1 / 3 : ℝ))
  let T := ε + (ε ^ 8)⁻¹ * Real.exp (6 * K + 2) * Real.log D ^ (-(1 / 3 : ℝ))
  let A := (1 + K / (ε ^ 2 * Real.log D)) / ε ^ 2
  let rho := roughSignedDensity upper b c D R g
  let ordinary := roughOrdinaryDensity upper D R g
  let small := smallWeightDensity upper P D ε g
  let density := signedFamilyDensity upper P D ε (geometricSieveLabel D ε) g
  have hg' : ∀ p ∈ P, 0 ≤ g p ∧ g p < 1 := hg
  have hVB : 0 ≤ VB := prod_nonneg (fun p hp =>
    sub_nonneg.mpr (hg' p (mem_filter.mp hp).1).2.le)
  have hVR : 0 ≤ VR := prod_nonneg (fun p hp =>
    sub_nonneg.mpr (hg' p (mem_sdiff.mp hp).1).2.le)
  have hV : 0 ≤ V := prod_nonneg (fun p hp => sub_nonneg.mpr (hg' p hp).2.le)
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hpartition : VB * VR = V := wu1753_euler_partition P D ε g
  have hrepl : |density - small * rho| ≤ V * Cr * T := by
    exact (hr D hDrD P hP hcut ω hω hg K hK hdim upper).2
  have hsmall : |small - VB| ≤ VB * (Cs * E) := by
    have hh := hs D hDsD P ω hω
      (fun p hp => hg p (mem_filter.mp hp).1) K hK hdim
    cases upper
    · simpa only [small, smallWeightDensity, Bool.false_eq_true, ite_false,
        VB, B, g, primeDensity_apply, E] using hh.1
    · simpa only [small, smallWeightDensity, ite_true,
        VB, B, g, primeDensity_apply, E] using hh.2
  have hrho : |rho| ≤ ∏ p ∈ R, (1 + g p) :=
    roughSignedDensity_abs_le_euler upper b c D R g
      (fun p hp => (hg' p (mem_sdiff.mp hp).1).1)
  have heuler : (∏ p ∈ R, (1 + g p)) ≤ VR * A ^ 2 :=
    roughEulerProduct_le_normalized P hP hD2 hε hεsmall hlarge hcut hg' hdim
  have hscalar : E / ε ^ 4 * (1 + K / (ε ^ 2 * Real.log D)) ^ 2 ≤ 120 * T :=
    roughEuler_replacement_scalar hε (by linarith) hlog hK hlarge
  have hsmallrho : |(small - VB) * rho| ≤ V * (120 * Cs) * T := by
    rw [abs_mul]
    calc
      _ ≤ (VB * (Cs * E)) * (∏ p ∈ R, (1 + g p)) :=
        mul_le_mul hsmall hrho (abs_nonneg _) (by positivity)
      _ ≤ (VB * (Cs * E)) * (VR * A ^ 2) :=
        mul_le_mul_of_nonneg_left heuler (by positivity)
      _ = V * Cs * (E / ε ^ 4 * (1 + K / (ε ^ 2 * Real.log D)) ^ 2) := by
        rw [← hpartition]
        dsimp [A]
        ring
      _ ≤ V * Cs * (120 * T) :=
        mul_le_mul_of_nonneg_left hscalar (mul_nonneg hV hCs.le)
      _ = _ := by ring
  have hrough : |rho - ordinary| ≤ 20 * VR * T :=
    roughSignedDensity_abs_sub_le_target upper P hP hD2 hε hεsmall hlarge hK hcut hg' hdim
  have hroughV : |VB * (rho - ordinary)| ≤ V * 20 * T := by
    rw [abs_mul, abs_of_nonneg hVB]
    calc
      _ ≤ VB * (20 * VR * T) := mul_le_mul_of_nonneg_left hrough hVB
      _ = _ := by rw [← hpartition]; ring
  change |density - VB * ordinary| ≤ V * (Cr + 120 * Cs + 20) * T
  have hid : density - VB * ordinary =
      (density - small * rho) + (small - VB) * rho + VB * (rho - ordinary) := by ring
  rw [hid]
  calc
    _ ≤ |density - small * rho| + |(small - VB) * rho| +
        |VB * (rho - ordinary)| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ V * Cr * T + V * (120 * Cs) * T + V * 20 * T := by
      exact add_le_add (add_le_add hrepl hsmallrho) hroughV
    _ = _ := by ring

theorem exists_signedFamilyDensity_ff :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε < 1 / 8 →
      ∃ D₀ : ℝ, 2 ≤ D₀ ∧ ∀ D : ℝ, D₀ ≤ D →
        ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) →
          ∀ ω : ArithmeticFunction ℝ, ω.IsMultiplicative →
            (∀ p ∈ P, 0 ≤ ω p / (p : ℝ) ∧ ω p / (p : ℝ) < 1) →
            ∀ z : ℝ, 2 ≤ z → z ≤ Real.sqrt D →
              (∀ p ∈ P \ geometricSmallPrimes P D ε, (p : ℝ) < z) →
              ∀ K : ℝ, 0 ≤ K → DimensionOneProductBound P (primeDensity ω) K →
                let V := ∏ p ∈ P, (1 - ω p / (p : ℝ))
                let E := C * (ε + (ε ^ 8)⁻¹ * Real.exp (6 * K + 2) *
                  Real.log D ^ (-(1 / 3 : ℝ)))
                V * (jr1965f (Real.log D / Real.log z) - E) ≤
                    signedFamilyDensity false P D ε (geometricSieveLabel D ε) (primeDensity ω) ∧
                  signedFamilyDensity true P D ε (geometricSieveLabel D ε) (primeDensity ω) ≤
                    V * (jr1965F (Real.log D / Real.log z) + E) := by
  obtain ⟨Ca, hCa, ha⟩ := exists_signedFamilyDensity_coarse_comparison_target
  obtain ⟨Cf, hCf, hf⟩ := CoarseDensity.exists_roughOrdinaryDensity_ff_target
  refine ⟨Ca + Cf, by positivity, ?_⟩
  intro ε hε hεsmall
  obtain ⟨Da, hDa, ha⟩ := ha ε hε hεsmall
  obtain ⟨Df, hDf, hf⟩ := hf ε hε hεsmall
  refine ⟨max Da Df, hDa.trans (le_max_left _ _), ?_⟩
  intro D hD P hP ω hω hg z hz hzD hcut K hK hdim
  have hDaD := (le_max_left _ _).trans hD
  have hDfD := (le_max_right _ _).trans hD
  have hrough : ∀ p ∈ P \ geometricSmallPrimes P D ε, (p : ℝ) < Real.sqrt D :=
    fun p hp => (hcut p hp).trans_le hzD
  let g := primeDensity ω
  let B := geometricSmallPrimes P D ε
  let VB := ∏ p ∈ B, (1 - g p)
  let VR := ∏ p ∈ P \ B, (1 - g p)
  let V := ∏ p ∈ P, (1 - g p)
  let T := ε + (ε ^ 8)⁻¹ * Real.exp (6 * K + 2) * Real.log D ^ (-(1 / 3 : ℝ))
  let tail := (ε ^ 8)⁻¹ * Real.exp (6 * K + 2) * Real.log D ^ (-(1 / 3 : ℝ))
  have hVB : 0 ≤ VB := prod_nonneg (fun p hp =>
    sub_nonneg.mpr (hg p (mem_filter.mp hp).1).2.le)
  have hV : 0 ≤ V := prod_nonneg (fun p hp => sub_nonneg.mpr (hg p hp).2.le)
  have hpart : VB * VR = V := wu1753_euler_partition P D ε g
  have hlow := (abs_le.mp (ha D hDaD P hP hrough ω hω hg K hK hdim false)).1
  have hupp := (abs_le.mp (ha D hDaD P hP hrough ω hω hg K hK hdim true)).2
  have hff := hf D hDfD P hP g (primeDensity_isMultiplicative hω) hg z hz hzD hcut K hK hdim
  have hl := mul_le_mul_of_nonneg_left hff.1 hVB
  have hu := mul_le_mul_of_nonneg_left hff.2 hVB
  dsimp only at hl hu hlow hupp ⊢
  change -(V * Ca * T) ≤
    signedFamilyDensity false P D ε (geometricSieveLabel D ε) g -
      VB * roughOrdinaryDensity false D (P \ B) g at hlow
  change signedFamilyDensity true P D ε (geometricSieveLabel D ε) g -
      VB * roughOrdinaryDensity true D (P \ B) g ≤ V * Ca * T at hupp
  have hidl : VB * (VR * (jr1965f (Real.log D / Real.log z) - Cf * tail)) =
      V * (jr1965f (Real.log D / Real.log z) - Cf * tail) := by rw [← mul_assoc, hpart]
  have hidu : VB * (VR * (jr1965F (Real.log D / Real.log z) + Cf * tail)) =
      V * (jr1965F (Real.log D / Real.log z) + Cf * tail) := by rw [← mul_assoc, hpart]
  change VB * (VR * (jr1965f (Real.log D / Real.log z) - _)) ≤
      VB * roughOrdinaryDensity false D (P \ B) g at hl
  change VB * roughOrdinaryDensity true D (P \ B) g ≤
      VB * (VR * (jr1965F (Real.log D / Real.log z) + _)) at hu
  have htailEq : Cf * (ε ^ 8)⁻¹ * Real.exp (6 * K + 2) *
      Real.log D ^ (-(1 / 3 : ℝ)) = Cf * tail := by dsimp [tail]; ring
  rw [htailEq, hidl] at hl
  rw [htailEq, hidu] at hu
  have htail : tail ≤ T := by dsimp [tail, T]; linarith
  have hpay := mul_le_mul_of_nonneg_left htail (mul_nonneg hV hCf.le)
  change V * (jr1965f (Real.log D / Real.log z) - (Ca + Cf) * T) ≤ _ ∧
    _ ≤ V * (jr1965F (Real.log D / Real.log z) + (Ca + Cf) * T)
  constructor <;> nlinarith

end MathlibNt.SieveTheory.LiLiuPrereqWF

end

section

-- Source: MathlibNt.SieveTheory.LiLiuPrereqWFEdgeDensityBounds

namespace MathlibNt.SieveTheory.LiLiuPrereqWF.EdgeDensity

open Finset ArithmeticFunction SmallRosser

open scoped Classical

theorem euler_truncation_ratio (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    {g : ℕ → ℝ} (hg : ∀ p ∈ P, 0 ≤ g p ∧ g p < 1)
    {w z K : ℝ} (hw : 2 ≤ w) (hwz : w < z)
    (hcut : ∀ p ∈ P, (p : ℝ) < z)
    (hdim : DimensionOneProductBound P g K) :
    (∏ p ∈ P.filter (fun p : ℕ => (p : ℝ) < w), (1 - g p)) /
        (∏ p ∈ P, (1 - g p)) ≤
      Real.log z / Real.log w * (1 + K / Real.log w) := by
  let B := P.filter (fun p : ℕ => (p : ℝ) < w)
  have hB : B ⊆ P := filter_subset _ _
  have hVB : (∏ p ∈ B, (1 - g p)) ≠ 0 :=
    ne_of_gt (prod_pos (fun p hp => sub_pos.mpr (hg p (hB hp)).2))
  have hpart : (∏ p ∈ P, (1 - g p)) =
      (∏ p ∈ B, (1 - g p)) * (∏ p ∈ P \ B, (1 - g p)) := by
    rw [mul_comm, ← prod_union sdiff_disjoint, sdiff_union_of_subset hB]
  have heq : P \ B =
      P.filter (fun p : ℕ => p.Prime ∧ w ≤ (p : ℝ) ∧ (p : ℝ) < z) := by
    ext p
    simp only [mem_sdiff, mem_filter, B]
    constructor
    · rintro ⟨hp, hn⟩
      exact ⟨hp, hP p hp, le_of_not_gt (fun h => hn ⟨hp, h⟩), hcut p hp⟩
    · rintro ⟨hp, _, hw, _⟩
      exact ⟨hp, fun h => (not_lt_of_ge hw) h.2⟩
  change (∏ p ∈ B, (1 - g p)) / _ ≤ _
  rw [hpart, div_mul_eq_div_div, div_self hVB, one_div, ← prod_inv_distrib, heq]
  exact hdim w z hw hwz

theorem signedFamilyDensity_abs_le_plusProduct (upper : Bool) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) {D ε : ℝ} (hD : 2 ≤ D) (hε : 0 < ε)
    (hcut : ∀ p ∈ P \ geometricSmallPrimes P D ε, (p : ℝ) < Real.sqrt D)
    {g : ArithmeticFunction ℝ} (hgm : g.IsMultiplicative)
    (hg : ∀ p ∈ P, 0 ≤ g p) :
    |signedFamilyDensity upper P D ε (geometricSieveLabel D ε) g| ≤
      ∏ p ∈ P, (1 + g p) := by
  have hpf : (P.prod id).primeFactors = P := Nat.primeFactors_prod hP
  rw [signedFamilyDensity, sum_divisors_eq_sum_powerset (primeProduct_squarefree P hP),
    hpf, prod_one_add]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro s hs
  have hsP := mem_powerset.mp hs
  have hsp : ∀ p ∈ s, p.Prime := fun p hp => hP p (hsP hp)
  have hspf : (s.prod id).primeFactors = s := Nat.primeFactors_prod hsp
  have hgs : g (s.prod id) = ∏ p ∈ s, g p :=
    hgm.map_prod_of_subset_primeFactors (P.prod id) s (by simpa only [hpf] using hsP)
  have hcoef : |signedFamilyAggregate upper P D ε (geometricSieveLabel D ε)
      (s.prod id)| ≤ 1 := by
    rw [signedFamilyAggregate_squarefree_normalized upper P (geometricSieveLabel D ε)
      hD hε (geometricSieveLabel_mem P hP (by linarith) hε)
      (geometricSieveLabel_head_lt P hP (by linarith) hε hcut)
      (primeProduct_squarefree s hsp) (by simpa only [hspf] using hsP), abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _) ?_).trans ?_
    · cases upper <;>
        simp only [normalizedSignedSet, normalizedUpperSet, normalizedLowerSet,
          Bool.false_eq_true, ite_true, ite_false] <;> split_ifs <;> norm_num
    · unfold signedSmallWeight
      split_ifs
      · exact upperSmallWeight_boundedOne P D ε _
      · exact lowerSmallWeight_boundedOne P D ε _
  rw [abs_mul, hgs, abs_of_nonneg (prod_nonneg (fun p hp => hg p (hsP hp)))]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hcoef
    (prod_nonneg (fun p hp => hg p (hsP hp)))

theorem plusProduct_le_full_euler (P B : Finset ℕ) (hBP : B ⊆ P)
    (hP : ∀ p ∈ P, p.Prime) {g : ℕ → ℝ}
    (hg : ∀ p ∈ P, 0 ≤ g p ∧ g p < 1)
    {z K : ℝ} (hz : 2 < z) (hcut : ∀ p ∈ P, (p : ℝ) < z)
    (hdim : DimensionOneProductBound P g K) :
    (∏ p ∈ B, (1 + g p)) ≤ (∏ p ∈ P, (1 - g p)) *
      (Real.log z / Real.log 2 * (1 + K / Real.log 2)) ^ 2 := by
  let V := ∏ p ∈ P, (1 - g p)
  let A := Real.log z / Real.log 2 * (1 + K / Real.log 2)
  have hV : 0 < V := prod_pos (fun p hp => sub_pos.mpr (hg p hp).2)
  have hfilter : P.filter
      (fun p : ℕ => p.Prime ∧ (2 : ℝ) ≤ p ∧ (p : ℝ) < z) = P := by
    apply filter_eq_self.mpr
    intro p hp
    exact ⟨hP p hp, by exact_mod_cast (hP p hp).two_le, hcut p hp⟩
  have hA : V⁻¹ ≤ A := by
    have h := hdim 2 z le_rfl hz
    rw [hfilter, prod_inv_distrib] at h
    exact h
  have hplus : (∏ p ∈ B, (1 + g p)) ≤ ∏ p ∈ P, (1 + g p) := by
    apply prod_le_prod_of_subset_of_one_le₀ hBP
    · intro p hp
      linarith [(hg p (hBP hp)).1]
    · intro p hp _
      linarith [(hg p hp).1]
  have hprod : (∏ p ∈ P, (1 + g p)) * V ≤ 1 := by
    rw [show V = ∏ p ∈ P, (1 - g p) from rfl, ← prod_mul_distrib]
    exact prod_le_one₀
      (fun p hp => mul_nonneg (by linarith [(hg p hp).1])
        (sub_nonneg.mpr (hg p hp).2.le))
      (fun p _ => by nlinarith [sq_nonneg (g p)])
  have hAV : 1 ≤ A * V := (inv_le_iff_one_le_mul₀ hV).mp hA
  have hpow : 1 ≤ (A * V) ^ 2 := one_le_pow₀ hAV
  apply hplus.trans
  apply (mul_le_mul_iff_left₀ hV).mp
  nlinarith [show (A * V) ^ 2 = V * (V * A ^ 2) by ring]

end MathlibNt.SieveTheory.LiLiuPrereqWF.EdgeDensity

end

section

-- Source: MathlibNt.SieveTheory.LiLiuPrereqWFEdgeDensityScalar

namespace MathlibNt.SieveTheory.LiLiuPrereqWF.EdgeDensity

theorem dimension_quotient_le_target {ε x K : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hx : 1 ≤ x) (hK : 0 ≤ K) :
    K / x ≤ (ε ^ 8)⁻¹ * Real.exp (6 * K + 2) * x ^ (-(1 / 3 : ℝ)) := by
  have hx0 : 0 < x := by linarith
  have hi : x⁻¹ ≤ x ^ (-(1 / 3 : ℝ)) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
  have he : K ≤ Real.exp (6 * K + 2) := by
    linarith [Real.add_one_le_exp (6 * K + 2)]
  have heps : 1 ≤ (ε ^ 8)⁻¹ :=
    (one_le_inv₀ (pow_pos hε 8)).mpr (pow_le_one₀ hε.le hε1)
  have hE : Real.exp (6 * K + 2) ≤ (ε ^ 8)⁻¹ * Real.exp (6 * K + 2) := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right heps (Real.exp_pos _).le
  rw [div_eq_mul_inv]
  exact (mul_le_mul he hi (inv_nonneg.mpr hx0.le) (Real.exp_pos _).le).trans
    (mul_le_mul_of_nonneg_right hE (Real.rpow_nonneg hx0.le _))

theorem large_dimension_square_le_target {a ε x y K : ℝ}
    (ha : 0 < a) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hx : 1 ≤ x) (hy : 0 ≤ y) (hyx : y ≤ x) (hxK : x ≤ K) :
    (y / a * (1 + K / a)) ^ 2 ≤
      ((1 / a) * (1 + 1 / a)) ^ 2 *
        ((ε ^ 8)⁻¹ * Real.exp (6 * K + 2) * x ^ (-(1 / 3 : ℝ))) := by
  let b := (1 / a) * (1 + 1 / a)
  let r := x ^ (-(1 / 3 : ℝ))
  have hx0 : 0 < x := by linarith
  have hK : 0 ≤ K := by linarith
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hr : 0 ≤ r := Real.rpow_nonneg hx0.le _
  have hi : x⁻¹ ≤ r := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
  have hunit : 1 ≤ (1 + K) * r := by
    have h := mul_le_mul_of_nonneg_left hi hx0.le
    rw [mul_inv_cancel₀ hx0.ne'] at h
    have h' := mul_le_mul_of_nonneg_right (show x ≤ 1 + K by linarith) hr
    exact h.trans h'
  have hya : y / a ≤ (1 + K) / a :=
    div_le_div_of_nonneg_right (by linarith) ha.le
  have hka : 1 + K / a ≤ (1 + 1 / a) * (1 + K) := by
    have hia : 0 ≤ 1 / a := by positivity
    simp only [div_eq_mul_inv, one_mul] at hia ⊢
    nlinarith
  have hm : y / a * (1 + K / a) ≤ b * (1 + K) ^ 2 := by
    have h := mul_le_mul hya hka (by positivity) (by positivity)
    exact h.trans_eq (by dsimp [b]; ring)
  have hm2 : (y / a * (1 + K / a)) ^ 2 ≤ b ^ 2 * (1 + K) ^ 4 := by
    have h := pow_le_pow_left₀ (by positivity : 0 ≤ y / a * (1 + K / a)) hm 2
    exact h.trans_eq (by ring)
  have he : 1 + K ≤ Real.exp K := by linarith [Real.add_one_le_exp K]
  have he5 : (1 + K) ^ 5 ≤ Real.exp (5 * K) := by
    calc
      _ ≤ Real.exp K ^ 5 := pow_le_pow_left₀ (by positivity) he 5
      _ = _ := by rw [← Real.exp_nat_mul]; norm_num
  have hexp : Real.exp (5 * K) ≤ Real.exp (6 * K + 2) :=
    Real.exp_le_exp.mpr (by linarith)
  have heps : 1 ≤ (ε ^ 8)⁻¹ :=
    (one_le_inv₀ (pow_pos hε 8)).mpr (pow_le_one₀ hε.le hε1)
  have hH : (1 + K) ^ 5 ≤ (ε ^ 8)⁻¹ * Real.exp (6 * K + 2) := by
    apply (he5.trans hexp).trans
    simpa only [one_mul] using mul_le_mul_of_nonneg_right heps (Real.exp_pos _).le
  calc
    _ ≤ b ^ 2 * (1 + K) ^ 4 := hm2
    _ ≤ b ^ 2 * (1 + K) ^ 5 * r := by
      have h := mul_le_mul_of_nonneg_left hunit
        (show 0 ≤ b ^ 2 * (1 + K) ^ 4 by positivity)
      nlinarith
    _ ≤ b ^ 2 * ((ε ^ 8)⁻¹ * Real.exp (6 * K + 2)) * r :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hH (sq_nonneg b)) hr
    _ = _ := by dsimp [b, r]; ring

end MathlibNt.SieveTheory.LiLiuPrereqWF.EdgeDensity

end

section

-- Source: MathlibNt.SieveTheory.LiLiuPrereqWFEdgeDensity

namespace MathlibNt.SieveTheory.LiLiuPrereqWF.EdgeDensity

open Finset ArithmeticFunction SmallRosser

open JurkatRichert1965ChenGammaOneQOne

open scoped Classical

private theorem wu1789_small_dimension_edge_scalar {ε L K C r s : ℝ}
    (hε : 0 < ε) (hε8 : ε < 1 / 8) (hL : 1 ≤ L)
    (hK : 0 ≤ K) (hKL : K ≤ L) (hC : 0 ≤ C)
    (hr : 0 ≤ r) (hr2 : r ≤ 2)
    (hs : 2 ≤ s) (hsc : s ≤ 2 * (1 + ε + ε ^ 9))
    (hid : jr1965F 2 * r = jr1965F s * (1 + ε + ε ^ 9)) :
    (jr1965F 2 + C * (ε + (ε ^ 8)⁻¹ * Real.exp (6 * K + 2) *
        L ^ (-(1 / 3 : ℝ)))) * r * (1 + 2 * K / L) ≤
      jr1965F s + (6 * C + 6 * jr1965DelayConstant) *
        (ε + (ε ^ 8)⁻¹ * Real.exp (6 * K + 2) * L ^ (-(1 / 3 : ℝ))) := by
  let A := (ε ^ 8)⁻¹ * Real.exp (6 * K + 2) * L ^ (-(1 / 3 : ℝ))
  let T := ε + A
  let M := jr1965DelayConstant
  have hM : 0 ≤ M := CoordinateShift.delayConstant_pos.le
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hL0 : 0 < L := by linarith
  have ht0 : 0 ≤ K / L := div_nonneg hK hL0.le
  have ht1 : K / L ≤ 1 := (div_le_one hL0).mpr hKL
  have htA : K / L ≤ A := dimension_quotient_le_target hε (by linarith) hL hK
  have hc := CoordinateShift.scale_bounds hε hε8
  have hF : 0 ≤ jr1965F s := by
    rw [jr1965F_eq_of_le_three (by linarith [hc.2.2])]
    positivity
  have hFM : jr1965F s ≤ M := jr1965F_le_delayConstant (by linarith)
  have hmain : jr1965F 2 * r ≤ jr1965F s + 2 * M * ε := by
    rw [hid]
    have h := mul_le_mul_of_nonneg_left hc.2.1 hF
    have h' := mul_le_mul_of_nonneg_right hFM hε.le
    nlinarith
  have hmain2 : jr1965F 2 * r ≤ 2 * M := by
    rw [hid]
    have h := mul_le_mul_of_nonneg_left
      (show 1 + ε + ε ^ 9 ≤ 2 by linarith [hc.2.2]) hF
    nlinarith
  have hratio : r * (1 + 2 * K / L) ≤ 6 := by
    rw [mul_div_assoc]
    nlinarith
  have hpaid := mul_le_mul_of_nonneg_left htA (show 0 ≤ 4 * M by positivity)
  have hcross := mul_le_mul_of_nonneg_right hmain2 (show 0 ≤ 2 * (K / L) by positivity)
  have herr := mul_le_mul_of_nonneg_left hratio (mul_nonneg hC hT)
  change (jr1965F 2 + C * T) * r * (1 + 2 * K / L) ≤
    jr1965F s + (6 * C + 6 * M) * T
  rw [mul_div_assoc] at herr ⊢
  dsimp [T] at herr ⊢
  nlinarith [mul_nonneg hM hA, mul_nonneg hM hε.le]

theorem exists_signedFamilyDensity_upper_edge :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε < 1 / 8 →
      ∃ D₀ : ℝ, 4 ≤ D₀ ∧ ∀ D : ℝ, D₀ ≤ D →
        ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) →
          ∀ ω : ArithmeticFunction ℝ, ω.IsMultiplicative →
            (∀ p ∈ P, 0 ≤ ω p / (p : ℝ) ∧ ω p / (p : ℝ) < 1) →
            ∀ K : ℝ, 0 ≤ K → DimensionOneProductBound P (primeDensity ω) K →
              ∀ z : ℝ, Real.sqrt D < z →
                z ≤ Real.sqrt (D ^ (1 + ε + ε ^ 9)) →
                (∀ p ∈ P, (p : ℝ) < z) →
                signedFamilyDensity true (P.filter (fun p : ℕ => (p : ℝ) < Real.sqrt D))
                    D ε (geometricSieveLabel D ε) (primeDensity ω) ≤
                  (∏ p ∈ P, (1 - ω p / (p : ℝ))) *
                    (jr1965F (Real.log (D ^ (1 + ε + ε ^ 9)) / Real.log z) +
                      C * (ε + (ε ^ 8)⁻¹ * Real.exp (6 * K + 2) *
                        Real.log D ^ (-(1 / 3 : ℝ)))) := by
  obtain ⟨Ci, hCi, hi⟩ := exists_signedFamilyDensity_ff
  let B := ((1 / Real.log 2) * (1 + 1 / Real.log 2)) ^ 2
  let C := 6 * Ci + 6 * jr1965DelayConstant + B + 1
  have hB : 0 ≤ B := sq_nonneg _
  have hM := CoordinateShift.delayConstant_pos
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro ε hε hε8
  obtain ⟨Di, hDi, hi⟩ := hi ε hε hε8
  refine ⟨max (max Di 4) (Real.exp 1),
    (le_max_right Di 4).trans (le_max_left _ _), ?_⟩
  intro D hD P hP ω hω hg K hK hdim z hz hzQ hcut
  have hD4 : 4 ≤ D := ((le_max_right Di 4).trans (le_max_left _ _)).trans hD
  have hDiD : Di ≤ D := ((le_max_left Di 4).trans (le_max_left _ _)).trans hD
  have hD0 : 0 < D := by linarith
  have hL : 1 ≤ Real.log D := by
    have h := Real.log_le_log (Real.exp_pos 1) ((le_max_right _ _).trans hD)
    simpa only [Real.log_exp] using h
  have hL0 : 0 < Real.log D := by linarith
  have hsqrt : 2 ≤ Real.sqrt D := by
    nlinarith [Real.sq_sqrt hD0.le, Real.sqrt_nonneg D]
  have hz2 : 2 < z := hsqrt.trans_lt hz
  have hy0 : 0 < Real.log z := Real.log_pos (by linarith)
  let c := 1 + ε + ε ^ 9
  let s := Real.log (D ^ c) / Real.log z
  let r := Real.log z / Real.log (Real.sqrt D)
  let P₀ := P.filter (fun p : ℕ => (p : ℝ) < Real.sqrt D)
  let g := primeDensity ω
  let V := ∏ p ∈ P, (1 - g p)
  let V₀ := ∏ p ∈ P₀, (1 - g p)
  let T := ε + (ε ^ 8)⁻¹ * Real.exp (6 * K + 2) *
    Real.log D ^ (-(1 / 3 : ℝ))
  have hc := CoordinateShift.scale_bounds hε hε8
  have hlogQ : Real.log (D ^ c) = c * Real.log D := Real.log_rpow hD0 c
  have hlogroot : Real.log (Real.sqrt D) = Real.log D / 2 := Real.log_sqrt hD0.le
  have hylow : Real.log D / 2 < Real.log z := by
    simpa only [hlogroot] using Real.log_lt_log (by linarith : 0 < Real.sqrt D) hz
  have hyhigh : Real.log z ≤ c * Real.log D / 2 := by
    have h := Real.log_le_log (by linarith : 0 < z) hzQ
    rw [Real.log_sqrt (Real.rpow_nonneg hD0.le c), hlogQ] at h
    exact h
  have hc2 : c ≤ 2 := by dsimp [c]; linarith [hc.2.2]
  have hyL : Real.log z ≤ Real.log D := by nlinarith
  have hs : 2 ≤ s := by
    dsimp [s]
    rw [hlogQ]
    exact (le_div_iff₀ hy0).mpr (by linarith)
  have hsc : s ≤ 2 * c := by
    dsimp [s]
    rw [hlogQ]
    apply (div_le_iff₀ hy0).mpr
    have hc0 : 0 ≤ c := by dsimp [c]; positivity
    nlinarith
  have hr : 0 ≤ r := by dsimp [r]; rw [hlogroot]; positivity
  have hr2 : r ≤ 2 := by
    dsimp [r]
    rw [hlogroot]
    exact (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hid : jr1965F 2 * r = jr1965F s * c := by
    have hre : r = 2 * c / s := by
      dsimp [r, s]
      rw [hlogroot, hlogQ]
      have hc0 : c ≠ 0 := by dsimp [c]; positivity
      field_simp
    rw [hre]
    exact CoordinateShift.upper_edge_exact hs hsc hc.2.2
  have hP₀ : P₀ ⊆ P := filter_subset _ _
  have hprime₀ : ∀ p ∈ P₀, p.Prime := fun p hp => hP p (hP₀ hp)
  have hg₀ : ∀ p ∈ P₀, 0 ≤ ω p / (p : ℝ) ∧ ω p / (p : ℝ) < 1 :=
    fun p hp => hg p (hP₀ hp)
  have hcut₀ : ∀ p ∈ P₀ \ geometricSmallPrimes P₀ D ε, (p : ℝ) < Real.sqrt D :=
    fun p hp => (mem_filter.mp (mem_sdiff.mp hp).1).2
  have hV : 0 < V := prod_pos (fun p hp => sub_pos.mpr (hg p hp).2)
  have hV₀ : 0 ≤ V₀ := prod_nonneg (fun p hp => sub_nonneg.mpr (hg₀ p hp).2.le)
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hF : 0 ≤ jr1965F s := by
    rw [jr1965F_eq_of_le_three (by dsimp [c] at hsc; linarith [hc.2.2])]
    positivity
  change signedFamilyDensity true P₀ D ε (geometricSieveLabel D ε) g ≤
    V * (jr1965F s + C * T)
  by_cases hKL : K ≤ Real.log D
  · have hdim₀ := CoarseDensity.dimensionOneProductBound_subset hP₀ hg hdim
    have hinternal := (hi D hDiD P₀ hprime₀ ω hω hg₀ (Real.sqrt D)
      hsqrt le_rfl hcut₀ K hK hdim₀).2
    have hcoord : Real.log D / Real.log (Real.sqrt D) = 2 := by
      rw [hlogroot]
      field_simp
    change signedFamilyDensity true P₀ D ε (geometricSieveLabel D ε) g ≤
      V₀ * (jr1965F (Real.log D / Real.log (Real.sqrt D)) + Ci * T) at hinternal
    rw [hcoord] at hinternal
    have hratio := euler_truncation_ratio P hP hg hsqrt hz hcut hdim
    change V₀ / V ≤ r * (1 + K / Real.log (Real.sqrt D)) at hratio
    rw [hlogroot] at hratio
    have hquot : K / (Real.log D / 2) = 2 * K / Real.log D := by ring
    rw [hquot] at hratio
    have hratio' : V₀ ≤ V * (r * (1 + 2 * K / Real.log D)) := by
      have h := (div_le_iff₀ hV).mp hratio
      simpa only [mul_comm] using h
    have hF2 : 0 ≤ jr1965F 2 := by
      rw [jr1965F_eq_of_le_three (by norm_num)]
      positivity
    have hscalar := wu1789_small_dimension_edge_scalar hε hε8 hL hK hKL hCi.le
      hr hr2 hs hsc hid
    have hconst : 6 * Ci + 6 * jr1965DelayConstant ≤ C := by dsimp [C]; linarith
    calc
      _ ≤ V₀ * (jr1965F 2 + Ci * T) := hinternal
      _ ≤ (V * (r * (1 + 2 * K / Real.log D))) *
          (jr1965F 2 + Ci * T) :=
        mul_le_mul_of_nonneg_right hratio' (by positivity)
      _ = V * ((jr1965F 2 + Ci * T) * r * (1 + 2 * K / Real.log D)) := by ring
      _ ≤ V * (jr1965F s + (6 * Ci + 6 * jr1965DelayConstant) * T) :=
        mul_le_mul_of_nonneg_left hscalar hV.le
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (add_le_add le_rfl (mul_le_mul_of_nonneg_right hconst hT)) hV.le
  · have habs := signedFamilyDensity_abs_le_plusProduct true P₀ hprime₀
      (show 2 ≤ D by linarith) hε hcut₀ (primeDensity_isMultiplicative hω)
      (fun p hp => (hg₀ p hp).1)
    have hplus := plusProduct_le_full_euler P P₀ hP₀ hP hg hz2 hcut hdim
    have hscalar := large_dimension_square_le_target
      (show 0 < Real.log 2 from Real.log_pos (by norm_num)) hε (by linarith)
      hL hy0.le hyL (le_of_not_ge hKL)
    have hscalar' : (Real.log z / Real.log 2 * (1 + K / Real.log 2)) ^ 2 ≤ B * T := by
      apply hscalar.trans
      apply mul_le_mul_of_nonneg_left _ hB
      dsimp [T]
      linarith
    have hconst : B ≤ C := by dsimp [C]; linarith
    calc
      _ ≤ |signedFamilyDensity true P₀ D ε (geometricSieveLabel D ε) g| := le_abs_self _
      _ ≤ ∏ p ∈ P₀, (1 + g p) := habs
      _ ≤ V * (Real.log z / Real.log 2 * (1 + K / Real.log 2)) ^ 2 := hplus
      _ ≤ V * (B * T) := mul_le_mul_of_nonneg_left hscalar' hV.le
      _ ≤ V * (jr1965F s + C * T) := by
        apply mul_le_mul_of_nonneg_left _ hV.le
        linarith [mul_le_mul_of_nonneg_right hconst hT]

end MathlibNt.SieveTheory.LiLiuPrereqWF.EdgeDensity

end

section

-- Source: MathlibNt.SieveTheory.LiLiuFouvryG9ExtendedUpperScalar

namespace MathlibNt.SieveTheory.LiLiuPrereqWF.G9ExtendedUpper

open JurkatRichert1965ChenGammaOneQOne

open EdgeDensity

theorem upper_bounded {s : ℝ} (hs : (1 / 2 : ℝ) ≤ s) (hs3 : s ≤ 3) :
    0 ≤ jr1965F s ∧ jr1965F s ≤ 2 * jr1965DelayConstant := by
  rw [jr1965F_eq_of_le_three hs3]
  have hM := CoordinateShift.delayConstant_pos
  unfold jr1965DelayConstant at hM ⊢
  have hs0 : 0 < s := by linarith
  constructor
  · positivity
  · apply (div_le_iff₀ hs0).mpr
    nlinarith

theorem small_dimension_scalar {ε L K C r s : ℝ}
    (hε : 0 < ε) (hε8 : ε < 1 / 8) (hL : 1 ≤ L)
    (hK : 0 ≤ K) (hKL : K ≤ L) (hC : 0 ≤ C)
    (hr : 0 ≤ r) (hr8 : r ≤ 8)
    (hs : (1 / 2 : ℝ) ≤ s) (hsc : s ≤ 2 * (1 + ε + ε ^ 9))
    (hid : jr1965F 2 * r = jr1965F s * (1 + ε + ε ^ 9)) :
    (jr1965F 2 + C * (ε + (ε ^ 8)⁻¹ * Real.exp (6 * K + 2) *
        L ^ (-(1 / 3 : ℝ)))) * r * (1 + 2 * K / L) ≤
      jr1965F s + (24 * C + 12 * jr1965DelayConstant) *
        (ε + (ε ^ 8)⁻¹ * Real.exp (6 * K + 2) * L ^ (-(1 / 3 : ℝ))) := by
  let A := (ε ^ 8)⁻¹ * Real.exp (6 * K + 2) * L ^ (-(1 / 3 : ℝ))
  let T := ε + A
  let M := jr1965DelayConstant
  have hM : 0 ≤ M := CoordinateShift.delayConstant_pos.le
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hL0 : 0 < L := by linarith
  have ht0 : 0 ≤ K / L := div_nonneg hK hL0.le
  have ht1 : K / L ≤ 1 := (div_le_one hL0).mpr hKL
  have htA : K / L ≤ A := dimension_quotient_le_target hε (by linarith) hL hK
  have hc := CoordinateShift.scale_bounds hε hε8
  obtain ⟨hF, hFM⟩ := upper_bounded hs (by linarith [hc.2.2])
  change jr1965F s ≤ 2 * M at hFM
  have hmain : jr1965F 2 * r ≤ jr1965F s + 4 * M * ε := by
    rw [hid]
    have h := mul_le_mul_of_nonneg_left hc.2.1 hF
    have h' := mul_le_mul_of_nonneg_right hFM hε.le
    nlinarith
  have hmain2 : jr1965F 2 * r ≤ 4 * M := by
    rw [hid]
    have h := mul_le_mul_of_nonneg_left
      (show 1 + ε + ε ^ 9 ≤ 2 by linarith [hc.2.2]) hF
    nlinarith
  have hratio : r * (1 + 2 * K / L) ≤ 24 := by
    rw [mul_div_assoc]
    nlinarith
  have hpaid := mul_le_mul_of_nonneg_left htA (show 0 ≤ 8 * M by positivity)
  have hcross := mul_le_mul_of_nonneg_right hmain2 (show 0 ≤ 2 * (K / L) by positivity)
  have herr := mul_le_mul_of_nonneg_left hratio (mul_nonneg hC hT)
  change (jr1965F 2 + C * T) * r * (1 + 2 * K / L) ≤
    jr1965F s + (24 * C + 12 * M) * T
  rw [mul_div_assoc] at herr ⊢
  dsimp [T] at herr ⊢
  nlinarith [mul_nonneg hM hA, mul_nonneg hM hε.le]

theorem large_dimension_scalar {a ε x y K : ℝ}
    (ha : 0 < a) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hx : 1 ≤ x) (hy : 0 ≤ y) (hyx : y ≤ 4 * x) (hxK : x ≤ K) :
    (y / a * (1 + K / a)) ^ 2 ≤
      (16 * ((1 / a) * (1 + 1 / a)) ^ 2) *
        ((ε ^ 8)⁻¹ * Real.exp (6 * K + 2) * x ^ (-(1 / 3 : ℝ))) := by
  have h := large_dimension_square_le_target ha hε hε1 hx
    (show 0 ≤ y / 4 by positivity) (show y / 4 ≤ x by linarith) hxK
  have h' := mul_le_mul_of_nonneg_left h (show (0 : ℝ) ≤ 16 by norm_num)
  calc
    _ = 16 * (y / 4 / a * (1 + K / a)) ^ 2 := by ring
    _ ≤ _ := by simpa only [mul_assoc] using h'

end MathlibNt.SieveTheory.LiLiuPrereqWF.G9ExtendedUpper

end

section

-- Source: MathlibNt.SieveTheory.LiLiuFouvryG9ExtendedUpperEdge

namespace MathlibNt.SieveTheory.LiLiuPrereqWF.G9ExtendedUpper

open Finset ArithmeticFunction SmallRosser EdgeDensity

open JurkatRichert1965ChenGammaOneQOne

open scoped Classical

theorem exists_signedFamilyDensity_upper_extended :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε < 1 / 8 →
      ∃ D₀ : ℝ, 4 ≤ D₀ ∧ ∀ D : ℝ, D₀ ≤ D →
        ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) →
          ∀ ω : ArithmeticFunction ℝ, ω.IsMultiplicative →
            (∀ p ∈ P, 0 ≤ ω p / (p : ℝ) ∧ ω p / (p : ℝ) < 1) →
            ∀ K : ℝ, 0 ≤ K → DimensionOneProductBound P (primeDensity ω) K →
              ∀ z : ℝ, Real.sqrt D < z →
                z ≤ (D ^ (1 + ε + ε ^ 9)) ^ (2 : ℕ) →
                (∀ p ∈ P, (p : ℝ) < z) →
                signedFamilyDensity true (P.filter (fun p : ℕ => (p : ℝ) < Real.sqrt D))
                    D ε (geometricSieveLabel D ε) (primeDensity ω) ≤
                  (∏ p ∈ P, (1 - ω p / (p : ℝ))) *
                    (jr1965F (Real.log (D ^ (1 + ε + ε ^ 9)) / Real.log z) +
                      C * (ε + (ε ^ 8)⁻¹ * Real.exp (6 * K + 2) *
                        Real.log D ^ (-(1 / 3 : ℝ)))) := by
  obtain ⟨Ci, hCi, hi⟩ := exists_signedFamilyDensity_ff
  let B := 16 * ((1 / Real.log 2) * (1 + 1 / Real.log 2)) ^ 2
  let C := 24 * Ci + 12 * jr1965DelayConstant + B + 1
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hM := CoordinateShift.delayConstant_pos
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro ε hε hε8
  obtain ⟨Di, hDi, hi⟩ := hi ε hε hε8
  refine ⟨max (max Di 4) (Real.exp 1),
    (le_max_right Di 4).trans (le_max_left _ _), ?_⟩
  intro D hD P hP ω hω hg K hK hdim z hz hzQ hcut
  have hD4 : 4 ≤ D := ((le_max_right Di 4).trans (le_max_left _ _)).trans hD
  have hDiD : Di ≤ D := ((le_max_left Di 4).trans (le_max_left _ _)).trans hD
  have hD0 : 0 < D := by linarith
  have hL : 1 ≤ Real.log D := by
    have h := Real.log_le_log (Real.exp_pos 1) ((le_max_right _ _).trans hD)
    simpa only [Real.log_exp] using h
  have hL0 : 0 < Real.log D := by linarith
  have hsqrt : 2 ≤ Real.sqrt D := by
    nlinarith [Real.sq_sqrt hD0.le, Real.sqrt_nonneg D]
  have hz2 : 2 < z := hsqrt.trans_lt hz
  have hy0 : 0 < Real.log z := Real.log_pos (by linarith)
  let c := 1 + ε + ε ^ 9
  let s := Real.log (D ^ c) / Real.log z
  let r := Real.log z / Real.log (Real.sqrt D)
  let P₀ := P.filter (fun p : ℕ => (p : ℝ) < Real.sqrt D)
  let g := primeDensity ω
  let V := ∏ p ∈ P, (1 - g p)
  let V₀ := ∏ p ∈ P₀, (1 - g p)
  let T := ε + (ε ^ 8)⁻¹ * Real.exp (6 * K + 2) *
    Real.log D ^ (-(1 / 3 : ℝ))
  have hc := CoordinateShift.scale_bounds hε hε8
  have hlogQ : Real.log (D ^ c) = c * Real.log D := Real.log_rpow hD0 c
  have hlogroot : Real.log (Real.sqrt D) = Real.log D / 2 := Real.log_sqrt hD0.le
  have hylow : Real.log D / 2 < Real.log z := by
    simpa only [hlogroot] using Real.log_lt_log (by linarith : 0 < Real.sqrt D) hz
  have hyhigh : Real.log z ≤ 2 * (c * Real.log D) := by
    have h := Real.log_le_log (by linarith : 0 < z) hzQ
    rw [Real.log_pow, hlogQ] at h
    simpa only [Nat.cast_ofNat] using h
  have hc2 : c ≤ 2 := by dsimp [c]; linarith [hc.2.2]
  have hyL : Real.log z ≤ 4 * Real.log D := by nlinarith
  have hs : (1 / 2 : ℝ) ≤ s := by
    dsimp [s]
    rw [hlogQ]
    exact (le_div_iff₀ hy0).mpr (by linarith)
  have hsc : s ≤ 2 * c := by
    dsimp [s]
    rw [hlogQ]
    apply (div_le_iff₀ hy0).mpr
    have hc0 : 0 ≤ c := by dsimp [c]; positivity
    nlinarith
  have hr : 0 ≤ r := by dsimp [r]; rw [hlogroot]; positivity
  have hr8 : r ≤ 8 := by
    dsimp [r]
    rw [hlogroot]
    exact (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hid : jr1965F 2 * r = jr1965F s * c := by
    have hre : r = 2 * c / s := by
      dsimp [r, s]
      rw [hlogroot, hlogQ]
      have hc0 : c ≠ 0 := by dsimp [c]; positivity
      field_simp
    rw [hre]
    rw [jr1965F_eq_of_le_three (by norm_num),
      jr1965F_eq_of_le_three (by dsimp [c] at hsc; linarith [hc.2.2])]
    ring
  have hP₀ : P₀ ⊆ P := filter_subset _ _
  have hprime₀ : ∀ p ∈ P₀, p.Prime := fun p hp => hP p (hP₀ hp)
  have hg₀ : ∀ p ∈ P₀, 0 ≤ ω p / (p : ℝ) ∧ ω p / (p : ℝ) < 1 :=
    fun p hp => hg p (hP₀ hp)
  have hcut₀ : ∀ p ∈ P₀ \ geometricSmallPrimes P₀ D ε, (p : ℝ) < Real.sqrt D :=
    fun p hp => (mem_filter.mp (mem_sdiff.mp hp).1).2
  have hV : 0 < V := prod_pos (fun p hp => sub_pos.mpr (hg p hp).2)
  have hV₀ : 0 ≤ V₀ := prod_nonneg (fun p hp => sub_nonneg.mpr (hg₀ p hp).2.le)
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hF : 0 ≤ jr1965F s := by
    rw [jr1965F_eq_of_le_three (by dsimp [c] at hsc; linarith [hc.2.2])]
    positivity
  change signedFamilyDensity true P₀ D ε (geometricSieveLabel D ε) g ≤
    V * (jr1965F s + C * T)
  by_cases hKL : K ≤ Real.log D
  · have hdim₀ := CoarseDensity.dimensionOneProductBound_subset hP₀ hg hdim
    have hinternal := (hi D hDiD P₀ hprime₀ ω hω hg₀ (Real.sqrt D)
      hsqrt le_rfl hcut₀ K hK hdim₀).2
    have hcoord : Real.log D / Real.log (Real.sqrt D) = 2 := by
      rw [hlogroot]
      field_simp
    change signedFamilyDensity true P₀ D ε (geometricSieveLabel D ε) g ≤
      V₀ * (jr1965F (Real.log D / Real.log (Real.sqrt D)) + Ci * T) at hinternal
    rw [hcoord] at hinternal
    have hratio := euler_truncation_ratio P hP hg hsqrt hz hcut hdim
    change V₀ / V ≤ r * (1 + K / Real.log (Real.sqrt D)) at hratio
    rw [hlogroot] at hratio
    have hquot : K / (Real.log D / 2) = 2 * K / Real.log D := by ring
    rw [hquot] at hratio
    have hratio' : V₀ ≤ V * (r * (1 + 2 * K / Real.log D)) := by
      have h := (div_le_iff₀ hV).mp hratio
      simpa only [mul_comm] using h
    have hF2 : 0 ≤ jr1965F 2 := by
      rw [jr1965F_eq_of_le_three (by norm_num)]
      positivity
    have hscalar := small_dimension_scalar hε hε8 hL hK hKL hCi.le
      hr hr8 hs hsc hid
    have hconst : 24 * Ci + 12 * jr1965DelayConstant ≤ C := by dsimp [C]; linarith
    calc
      _ ≤ V₀ * (jr1965F 2 + Ci * T) := hinternal
      _ ≤ (V * (r * (1 + 2 * K / Real.log D))) *
          (jr1965F 2 + Ci * T) :=
        mul_le_mul_of_nonneg_right hratio' (by positivity)
      _ = V * ((jr1965F 2 + Ci * T) * r * (1 + 2 * K / Real.log D)) := by ring
      _ ≤ V * (jr1965F s + (24 * Ci + 12 * jr1965DelayConstant) * T) :=
        mul_le_mul_of_nonneg_left hscalar hV.le
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (add_le_add le_rfl (mul_le_mul_of_nonneg_right hconst hT)) hV.le
  · have habs := signedFamilyDensity_abs_le_plusProduct true P₀ hprime₀
      (show 2 ≤ D by linarith) hε hcut₀ (primeDensity_isMultiplicative hω)
      (fun p hp => (hg₀ p hp).1)
    have hplus := plusProduct_le_full_euler P P₀ hP₀ hP hg hz2 hcut hdim
    have hscalar := large_dimension_scalar
      (show 0 < Real.log 2 from Real.log_pos (by norm_num)) hε (by linarith)
      hL hy0.le hyL (le_of_not_ge hKL)
    have hscalar' : (Real.log z / Real.log 2 * (1 + K / Real.log 2)) ^ 2 ≤ B * T := by
      apply hscalar.trans
      apply mul_le_mul_of_nonneg_left _ hB
      dsimp [T]
      linarith
    have hconst : B ≤ C := by dsimp [C]; linarith
    calc
      _ ≤ |signedFamilyDensity true P₀ D ε (geometricSieveLabel D ε) g| := le_abs_self _
      _ ≤ ∏ p ∈ P₀, (1 + g p) := habs
      _ ≤ V * (Real.log z / Real.log 2 * (1 + K / Real.log 2)) ^ 2 := hplus
      _ ≤ V * (B * T) := mul_le_mul_of_nonneg_left hscalar' hV.le
      _ ≤ V * (jr1965F s + C * T) := by
        apply mul_le_mul_of_nonneg_left _ hV.le
        linarith [mul_le_mul_of_nonneg_right hconst hT]

end MathlibNt.SieveTheory.LiLiuPrereqWF.G9ExtendedUpper

end

section

-- Source: MathlibNt.SieveTheory.LiLiuPrereqWFUnmaskedRemainder

namespace MathlibNt.SieveTheory.LiLiuPrereqWF

open Finset ArithmeticFunction

open scoped Classical

variable {ι : Type*}

noncomputable def progressionDensity (a : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun d => if d.Coprime a then (d.totient : ℝ)⁻¹ else 0, by simp⟩

theorem supported_sum_split_primorial {f : ArithmeticFunction ℝ} {Q : ℝ}
    (hQ : 0 ≤ Q) (hf : SupportedAt f Q) {M : ℕ} (hM : M ≠ 0) (r : ℕ → ℝ) :
    (∑ d ∈ Icc 1 ⌊Q⌋₊, f d * r d) =
      (∑ d ∈ M.divisors, f d * r d) +
        ∑ d ∈ (Icc 1 ⌊Q⌋₊).filter (fun d => ¬ d ∣ M), f d * r d := by
  have heq :
      (∑ d ∈ (Icc 1 ⌊Q⌋₊).filter (fun d => d ∣ M), f d * r d) =
        ∑ d ∈ M.divisors, f d * r d := by
    apply sum_subset
    · intro d hd
      exact Nat.mem_divisors.mpr ⟨(mem_filter.mp hd).2, hM⟩
    · intro d hd hnot
      have hzero : f d = 0 := by
        by_contra hn
        have hd0 : 0 < d := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hd)
          (Nat.pos_of_ne_zero hM)
        exact hnot (mem_filter.mpr ⟨mem_Icc.mpr
          ⟨hd0, (Nat.le_floor_iff hQ).mpr (hf d hn)⟩, Nat.dvd_of_mem_divisors hd⟩)
      simp [hzero]
  rw [← heq, sum_filter, sum_filter, ← sum_add_distrib]
  apply sum_congr rfl
  intro d _
  split_ifs <;> simp

end MathlibNt.SieveTheory.LiLiuPrereqWF

end

section

-- Source: MathlibNt.SieveTheory.LiLiuPrereqWFExternalFamily

namespace MathlibNt.SieveTheory.LiLiuPrereqWF

open Finset ArithmeticFunction SmallRosser

open scoped Classical

noncomputable def outerEdgePrimes (P : Finset ℕ) (D : ℝ) : Finset ℕ :=
  P.filter (fun p => (p : ℝ) < Real.sqrt D)

noncomputable def outerTags (upper : Bool) (P : Finset ℕ) (D ε z : ℝ) :
    Finset (List ℕ) :=
  if z ≤ Real.sqrt D then signedTags upper P D ε (geometricSieveLabel D ε)
  else if upper then
    signedTags true (outerEdgePrimes P D) D ε (geometricSieveLabel D ε)
  else {[]}

noncomputable def outerTerm (upper : Bool) (P : Finset ℕ) (D ε z : ℝ)
    (t : List ℕ) : ArithmeticFunction ℝ :=
  if z ≤ Real.sqrt D then signedFamilyTerm upper P D ε t
  else if upper then signedFamilyTerm true (outerEdgePrimes P D) D ε t else 0

noncomputable def outerDensity (upper : Bool) (P : Finset ℕ) (D ε z : ℝ)
    (g : ArithmeticFunction ℝ) : ℝ :=
  ∑ t ∈ outerTags upper P D ε z, ∑ d ∈ (P.prod id).divisors,
    outerTerm upper P D ε z t d * g d

noncomputable def outerRemainder {ι : Type*} (upper : Bool) (P : Finset ℕ)
    (D ε z : ℝ) (I : Finset ι) (a : ι → ℕ) (X : ℝ) (g : ArithmeticFunction ℝ) : ℝ :=
  ∑ t ∈ outerTags upper P D ε z, ∑ d ∈ (P.prod id).divisors,
    outerTerm upper P D ε z t d * sequenceRemainder I a X g d

theorem sequenceSifted_nonneg {ι : Type*} (I : Finset ι) (a : ι → ℕ)
    (P : Finset ℕ) : 0 ≤ sequenceSifted I a P := by
  apply sum_nonneg
  intro i _
  split_ifs <;> norm_num

theorem sequenceSifted_antitone {ι : Type*} (I : Finset ι) (a : ι → ℕ)
    {B P : Finset ℕ} (hBP : B ⊆ P) :
    sequenceSifted I a P ≤ sequenceSifted I a B := by
  apply sum_le_sum
  intro i _
  have hdiv := prod_dvd_prod_of_subset B P id hBP
  by_cases h : (a i).Coprime (P.prod id)
  · simp only [ite_eq_left h, ite_eq_left (Nat.Coprime.of_dvd_right hdiv h), le_refl]
  · simp only [ite_eq_right h]
    split_ifs <;> norm_num

theorem signedFamilyTerm_sum_subcarrier (upper : Bool) {B P : Finset ℕ}
    (hBP : B ⊆ P) (hP : ∀ p ∈ P, p.Prime) (D ε : ℝ) (t : List ℕ) (r : ℕ → ℝ) :
    (∑ d ∈ (P.prod id).divisors, signedFamilyTerm upper B D ε t d * r d) =
      ∑ d ∈ (B.prod id).divisors, signedFamilyTerm upper B D ε t d * r d := by
  have hP0 : P.prod id ≠ 0 := prod_ne_zero_iff.mpr (fun p hp => (hP p hp).ne_zero)
  have hB0 : B.prod id ≠ 0 := prod_ne_zero_iff.mpr
    (fun p hp => (hP p (hBP hp)).ne_zero)
  have hdiv := prod_dvd_prod_of_subset B P id hBP
  symm
  apply sum_subset
  · intro d hd
    exact Nat.mem_divisors.mpr ⟨(Nat.dvd_of_mem_divisors hd).trans hdiv, hP0⟩
  · intro d hd hnot
    have hz : signedFamilyTerm upper B D ε t d = 0 := by
      by_contra hn
      have hsf : Squarefree d := fun x hx =>
        primeProduct_squarefree P hP x (hx.trans (Nat.dvd_of_mem_divisors hd))
      exact hnot (Nat.mem_divisors.mpr
        ⟨signedFamilyTerm_squarefree_dvd_primorial upper B D ε t hn hsf, hB0⟩)
    simp only [hz, zero_mul]

theorem signedFamilyDensity_eq_member_sum (upper : Bool) (P : Finset ℕ)
    (D ε : ℝ) (label : ℕ → ℕ) (g : ArithmeticFunction ℝ) :
    signedFamilyDensity upper P D ε label g =
      ∑ t ∈ signedTags upper P D ε label, ∑ d ∈ (P.prod id).divisors,
        signedFamilyTerm upper P D ε t d * g d := by
  rw [signedFamilyDensity, sum_comm]
  apply sum_congr rfl
  intro d _
  rw [signedFamilyAggregate_apply, sum_mul]

theorem outerDensity_eq (upper : Bool) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (D ε z : ℝ) (g : ArithmeticFunction ℝ) :
    outerDensity upper P D ε z g =
      if z ≤ Real.sqrt D then
        signedFamilyDensity upper P D ε (geometricSieveLabel D ε) g
      else if upper then signedFamilyDensity true (outerEdgePrimes P D) D ε
        (geometricSieveLabel D ε) g else 0 := by
  unfold outerDensity outerTags outerTerm
  split_ifs with hz hu
  · simp only [signedFamilyDensity_eq_member_sum]
  · rw [signedFamilyDensity_eq_member_sum]
    apply sum_congr rfl
    intro t _
    exact signedFamilyTerm_sum_subcarrier true (filter_subset _ _) hP D ε t g
  · simp

theorem outerRemainder_eq {ι : Type*} (upper : Bool) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (D ε z : ℝ) (I : Finset ι) (a : ι → ℕ)
    (X : ℝ) (g : ArithmeticFunction ℝ) :
    outerRemainder upper P D ε z I a X g =
      if z ≤ Real.sqrt D then
        signedFamilyRemainder upper P D ε (geometricSieveLabel D ε) I a X g
      else if upper then signedFamilyRemainder true (outerEdgePrimes P D) D ε
        (geometricSieveLabel D ε) I a X g else 0 := by
  unfold outerRemainder outerTags outerTerm
  split_ifs with hz hu
  · rfl
  · unfold signedFamilyRemainder
    apply sum_congr rfl
    intro t _
    exact signedFamilyTerm_sum_subcarrier true (filter_subset _ _) hP D ε t _
  · simp

theorem zero_wellFactorable {Q : ℝ} (hQ : 1 ≤ Q) :
    WellFactorable (0 : ArithmeticFunction ℝ) Q := by
  refine ⟨hQ, ?_, ?_, ?_⟩
  · simp [BoundedOne]
  · simp [SupportedAt]
  · intro A B _ _ _
    exact ⟨0, 0, by simp [BoundedOne], by simp [SupportedAt],
      by simp [BoundedOne], by simp [SupportedAt], by simp⟩

theorem outerTags_card_and_wellFactorable (upper : Bool) (P : Finset ℕ)
    {D ε : ℝ} (z : ℝ) (hD : 2 ≤ D) (hε : 0 < ε) (hεsmall : ε < 1 / 8) :
    ((outerTags upper P D ε z).card : ℝ) < Real.exp (8 * (ε⁻¹) ^ 3) ∧
      ∀ t ∈ outerTags upper P D ε z,
        WellFactorable (outerTerm upper P D ε z t) (D ^ (1 + ε + ε ^ 9)) := by
  unfold outerTags outerTerm
  split_ifs with hz hu
  · exact ⟨signedTags_card_lt_exp_source upper P _ hD hε hεsmall,
      signedTags_common_wellFactorable upper P _ hD hε hεsmall⟩
  · exact ⟨signedTags_card_lt_exp_source true _ _ hD hε hεsmall,
      signedTags_common_wellFactorable true _ _ hD hε hεsmall⟩
  · constructor
    · simp only [card_singleton, Nat.cast_one]
      exact Real.one_lt_exp_iff.mpr (by positivity)
    · intro t _
      apply zero_wellFactorable
      exact Real.one_le_rpow (by linarith) (by
        linarith [(outer_dilation_bounds hε hεsmall).1])

theorem outerFamily_sequence_sieve {ι : Type*} (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) {D ε z : ℝ}
    (hD : 2 ≤ D) (hε : 0 < ε) (hεsmall : ε < 1 / 8)
    (hcut : ∀ p ∈ P, (p : ℝ) < z) (I : Finset ι) (a : ι → ℕ)
    (X : ℝ) (g : ArithmeticFunction ℝ) :
    X * outerDensity false P D ε z g + outerRemainder false P D ε z I a X g ≤
        sequenceSifted I a P ∧
      sequenceSifted I a P ≤
        X * outerDensity true P D ε z g + outerRemainder true P D ε z I a X g := by
  rw [outerDensity_eq false P hP, outerDensity_eq true P hP,
    outerRemainder_eq false P hP, outerRemainder_eq true P hP]
  by_cases hz : z ≤ Real.sqrt D
  · simp only [hz, ite_true]
    exact signedFamily_sequence_sieve P hP hD hε hεsmall
      (fun p hp => (hcut p (mem_sdiff.mp hp).1).trans_le hz) I a X g
  · simp only [hz, ite_false, Bool.false_eq_true, ite_true, mul_zero, add_zero]
    refine ⟨sequenceSifted_nonneg I a P, ?_⟩
    have hB : outerEdgePrimes P D ⊆ P := filter_subset _ _
    exact (sequenceSifted_antitone I a hB).trans
      (signedFamily_sequence_sieve _ (fun p hp => hP p (hB hp)) hD hε hεsmall
        (fun p hp => (mem_filter.mp (mem_sdiff.mp hp).1).2) I a X g).2

end MathlibNt.SieveTheory.LiLiuPrereqWF

end

section

-- Source: MathlibNt.SieveTheory.LiLiuFouvryG9WeightedSieve

namespace MathlibNt.SieveTheory.LiLiuPrereqWF

open Finset ArithmeticFunction

open scoped Classical

variable {ι : Type*}

noncomputable def weightedDivCount (I : Finset ι) (a : ι → ℕ)
    (w : ι → ℝ) (d : ℕ) : ℝ :=
  ∑ i ∈ I, if d ∣ a i then w i else 0

noncomputable def weightedSequenceSifted (I : Finset ι) (a : ι → ℕ)
    (w : ι → ℝ) (P : Finset ℕ) : ℝ :=
  ∑ i ∈ I, w i * (if (a i).Coprime (P.prod id) then 1 else 0)

noncomputable def weightedExternalUpper (P : Finset ℕ) (D ε z : ℝ)
    (I : Finset ι) (a : ι → ℕ) (w : ι → ℝ) : ℝ :=
  ∑ t ∈ outerTags true P D ε z, ∑ d ∈ (P.prod id).divisors,
    outerTerm true P D ε z t d * weightedDivCount I a w d

theorem outerFamily_pointwise_upper (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) {D ε z : ℝ}
    (hD : 2 ≤ D) (hε : 0 < ε) (hεsmall : ε < 1 / 8)
    (hcut : ∀ p ∈ P, (p : ℝ) < z) (n : ℕ) :
    (if n.Coprime (P.prod id) then (1 : ℝ) else 0) ≤
      ∑ t ∈ outerTags true P D ε z, ∑ d ∈ (P.prod id).divisors,
        outerTerm true P D ε z t d * (if d ∣ n then 1 else 0) := by
  have h := (outerFamily_sequence_sieve P hP hD hε hεsmall hcut
    ({()} : Finset Unit) (fun _ => n) 0 (0 : ArithmeticFunction ℝ)).2
  simpa only [sequenceSifted, outerRemainder, sequenceRemainder,
    sequenceDivisibility, sum_singleton, zero_mul, zero_add, sub_zero] using h

theorem weightedExternalUpper_eq_sum_points (P : Finset ℕ) (D ε z : ℝ)
    (I : Finset ι) (a : ι → ℕ) (w : ι → ℝ) :
    weightedExternalUpper P D ε z I a w =
      ∑ i ∈ I, w i *
        (∑ t ∈ outerTags true P D ε z, ∑ d ∈ (P.prod id).divisors,
          outerTerm true P D ε z t d * (if d ∣ a i then 1 else 0)) := by
  unfold weightedExternalUpper weightedDivCount
  simp only [mul_sum]
  rw [sum_comm (s := I)]
  apply sum_congr rfl
  intro t _
  rw [sum_comm (s := I)]
  apply sum_congr rfl
  intro d _
  apply sum_congr rfl
  intro i _
  split_ifs <;> simp [mul_comm]

theorem outerFamily_weighted_sequence_sieve (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) {D ε z : ℝ}
    (hD : 2 ≤ D) (hε : 0 < ε) (hεsmall : ε < 1 / 8)
    (hcut : ∀ p ∈ P, (p : ℝ) < z)
    (I : Finset ι) (a : ι → ℕ) (w : ι → ℝ) (hw : ∀ i ∈ I, 0 ≤ w i) :
    (∑ i ∈ I, w i * (if (a i).Coprime (P.prod id) then 1 else 0)) ≤
      ∑ t ∈ outerTags true P D ε z, ∑ d ∈ (P.prod id).divisors,
        outerTerm true P D ε z t d * (∑ i ∈ I, if d ∣ a i then w i else 0) := by
  change weightedSequenceSifted I a w P ≤ weightedExternalUpper P D ε z I a w
  rw [weightedExternalUpper_eq_sum_points]
  exact sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left
    (outerFamily_pointwise_upper P hP hD hε hεsmall hcut (a i)) (hw i hi))

theorem weightedExternalUpper_centering (P : Finset ℕ) (D ε z : ℝ)
    (I : Finset ι) (a : ι → ℕ) (w : ι → ℝ) (H : ℕ → ℝ) :
    weightedExternalUpper P D ε z I a w =
      (∑ t ∈ outerTags true P D ε z, ∑ d ∈ (P.prod id).divisors,
        outerTerm true P D ε z t d * H d) +
      (∑ t ∈ outerTags true P D ε z, ∑ d ∈ (P.prod id).divisors,
        outerTerm true P D ε z t d * (weightedDivCount I a w d - H d)) := by
  unfold weightedExternalUpper
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro t _
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro d _
  ring

theorem outerFamily_weighted_sequence_sieve_centered (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) {D ε z : ℝ}
    (hD : 2 ≤ D) (hε : 0 < ε) (hεsmall : ε < 1 / 8)
    (hcut : ∀ p ∈ P, (p : ℝ) < z)
    (I : Finset ι) (a : ι → ℕ) (w : ι → ℝ) (hw : ∀ i ∈ I, 0 ≤ w i)
    (H : ℕ → ℝ) :
    weightedSequenceSifted I a w P ≤
      (∑ t ∈ outerTags true P D ε z, ∑ d ∈ (P.prod id).divisors,
        outerTerm true P D ε z t d * H d) +
      (∑ t ∈ outerTags true P D ε z, ∑ d ∈ (P.prod id).divisors,
        outerTerm true P D ε z t d * (weightedDivCount I a w d - H d)) := by
  rw [← weightedExternalUpper_centering]
  exact outerFamily_weighted_sequence_sieve P hP hD hε hεsmall hcut I a w hw

end MathlibNt.SieveTheory.LiLiuPrereqWF

end

section

-- Source: MathlibNt.SieveTheory.LiLiuFouvryG9ProductFibre

open Finset

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

theorem fouvryTau_two_one_convolution (v : ℕ) :
    (∑ p ∈ v.divisorsAntidiagonal,
      (fouvryTau 2 p.1 : ℝ) * (fouvryTau 1 p.2 : ℝ)) = (fouvryTau 3 v : ℝ) := by
  norm_cast
  rw [← ArithmeticFunction.mul_apply]
  congr 1
  simp only [fouvryTau, ← pow_add]

theorem fouvryG9_weighted_product_fibre_le
    (U V : Finset ℕ) (α β : ℕ → ℝ) (v : ℕ)
    (hα : ∀ m ∈ U, 0 ≤ α m ∧ α m ≤ (fouvryTau 2 m : ℝ))
    (hβ : ∀ n ∈ V, 0 ≤ β n ∧ β n ≤ (fouvryTau 1 n : ℝ)) :
    (∑ p ∈ U ×ˢ V, if p.1 * p.2 = v then α p.1 * β p.2 else 0) ≤
      (fouvryTau 3 v : ℝ) := by
  classical
  by_cases hv : v = 0
  · subst v
    have hz : ∀ p ∈ U ×ˢ V,
        (if p.1 * p.2 = 0 then α p.1 * β p.2 else 0) = 0 := by
      intro p hp
      obtain ⟨hm, hn⟩ := mem_product.mp hp
      split_ifs with h
      · rcases Nat.mul_eq_zero.mp h with h | h
        · have ha := hα p.1 hm
          have ha0 : α p.1 = 0 := le_antisymm (by simpa [h] using ha.2) ha.1
          simp [ha0]
        · have hb := hβ p.2 hn
          have hb0 : β p.2 = 0 := le_antisymm (by simpa [h] using hb.2) hb.1
          simp [hb0]
      · rfl
    rw [Finset.sum_congr rfl hz]
    simp
  · rw [← Finset.sum_filter]
    calc
      (∑ p ∈ (U ×ˢ V).filter (fun p => p.1 * p.2 = v), α p.1 * β p.2) ≤
          ∑ p ∈ (U ×ˢ V).filter (fun p => p.1 * p.2 = v),
            (fouvryTau 2 p.1 : ℝ) * (fouvryTau 1 p.2 : ℝ) := by
        apply Finset.sum_le_sum
        intro p hp
        obtain ⟨hm, hn⟩ := mem_product.mp (mem_filter.mp hp).1
        exact mul_le_mul (hα p.1 hm).2 (hβ p.2 hn).2 (hβ p.2 hn).1
          (Nat.cast_nonneg _)
      _ ≤ ∑ p ∈ v.divisorsAntidiagonal,
            (fouvryTau 2 p.1 : ℝ) * (fouvryTau 1 p.2 : ℝ) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro p hp
          exact Nat.mem_divisorsAntidiagonal.mpr ⟨(mem_filter.mp hp).2, hv⟩
        · intro p _ _
          positivity
      _ = _ := fouvryTau_two_one_convolution v

theorem fouvryG9_natAbs_product_values (N m n r : ℕ)
    (h : ((N : ℤ) - (m : ℤ) * n).natAbs = r) :
    m * n = N + r ∨ m * n = N - r := by
  rw [← Nat.cast_mul] at h
  rcases Int.natAbs_eq_iff.mp h with h | h
  · right
    omega
  · left
    omega

theorem fouvryG9_weighted_natAbs_fibre_le
    (U V : Finset ℕ) (α β : ℕ → ℝ) (N r : ℕ)
    (hα : ∀ m ∈ U, 0 ≤ α m ∧ α m ≤ (fouvryTau 2 m : ℝ))
    (hβ : ∀ n ∈ V, 0 ≤ β n ∧ β n ≤ (fouvryTau 1 n : ℝ)) :
    (∑ p ∈ U ×ˢ V,
      if ((N : ℤ) - (p.1 : ℤ) * p.2).natAbs = r then α p.1 * β p.2 else 0) ≤
      (fouvryTau 3 (N + r) : ℝ) + (fouvryTau 3 (N - r) : ℝ) := by
  classical
  calc
    _ ≤ ∑ p ∈ U ×ˢ V,
        ((if p.1 * p.2 = N + r then α p.1 * β p.2 else 0) +
         (if p.1 * p.2 = N - r then α p.1 * β p.2 else 0)) := by
      apply Finset.sum_le_sum
      intro p hp
      obtain ⟨hm, hn⟩ := mem_product.mp hp
      have hw : 0 ≤ α p.1 * β p.2 := mul_nonneg (hα p.1 hm).1 (hβ p.2 hn).1
      by_cases h : ((N : ℤ) - (p.1 : ℤ) * p.2).natAbs = r
      · obtain hplus | hminus := fouvryG9_natAbs_product_values N p.1 p.2 r h
        · simp only [h, hplus, ite_true]
          split_ifs <;> linarith
        · simp only [h, hminus, ite_true]
          split_ifs <;> linarith
      · simp only [h, ite_false]
        split_ifs <;> linarith
    _ = _ := Finset.sum_add_distrib
    _ ≤ _ := add_le_add (fouvryG9_weighted_product_fibre_le U V α β (N + r) hα hβ)
      (fouvryG9_weighted_product_fibre_le U V α β (N - r) hα hβ)

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

section

-- Source: MathlibNt.SieveTheory.LiLiuFouvryG9ExternalExceptional

namespace MathlibNt.SieveTheory.LiLiuPrereqWF

open Finset ArithmeticFunction

open scoped Classical

theorem outerUpperTerm_exceptional_mass_le (P : Finset ℕ) {D η : ℝ}
    (z : ℝ) (t : List ℕ) (hD : 2 ≤ D) (hη : 0 < η) (hηsmall : η < 1 / 8)
    (ht : t ∈ outerTags true P D η z) (T : ℕ) :
    (∑ d ∈ (Icc 1 T).filter (fun d => ¬ d ∣ P.prod id),
      |outerTerm true P D η z t d| * (d.totient : ℝ)⁻¹) ≤
        (4 / D ^ (η ^ 2)) * (1 + Real.log T) ^ 2 := by
  by_cases hz : z ≤ Real.sqrt D
  · simp only [outerTags, hz, ite_true] at ht
    simpa only [outerTerm, hz, ite_true] using
      signedFamilyTerm_exceptional_mass_le true P (geometricSieveLabel D η)
        t hD hη hηsmall ht T
  · simp only [outerTags, hz, ite_false, ite_true] at ht
    simp only [outerTerm, hz, ite_false, ite_true]
    have hsub : outerEdgePrimes P D ⊆ P := filter_subset _ _
    have hprod : (outerEdgePrimes P D).prod id ∣ P.prod id :=
      prod_dvd_prod_of_subset _ _ id hsub
    calc
      _ ≤ ∑ d ∈ (Icc 1 T).filter
          (fun d => ¬ d ∣ (outerEdgePrimes P D).prod id),
          |signedFamilyTerm true (outerEdgePrimes P D) D η t d| *
            (d.totient : ℝ)⁻¹ := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro d hd
          exact mem_filter.mpr ⟨(mem_filter.mp hd).1,
            fun hdvd => (mem_filter.mp hd).2 (hdvd.trans hprod)⟩
        · intro d _ _
          positivity
      _ ≤ _ := signedFamilyTerm_exceptional_mass_le true (outerEdgePrimes P D)
        (geometricSieveLabel D η) t hD hη hηsmall ht T

theorem outerUpperTerm_exceptional_remainder_le (P : Finset ℕ) {D η : ℝ}
    (z : ℝ) (t : List ℕ) (hD : 2 ≤ D) (hη : 0 < η) (hηsmall : η < 1 / 8)
    (ht : t ∈ outerTags true P D η z) (T : ℕ) (r : ℕ → ℝ)
    (H : ℝ) (hH : 0 ≤ H) (hr : ∀ d ∈ Icc 1 T, |r d| ≤ H / d.totient) :
    |∑ d ∈ (Icc 1 T).filter (fun d => ¬ d ∣ P.prod id),
      outerTerm true P D η z t d * r d| ≤
        H * ((4 / D ^ (η ^ 2)) * (1 + Real.log T) ^ 2) := by
  calc
    _ ≤ ∑ d ∈ (Icc 1 T).filter (fun d => ¬ d ∣ P.prod id),
        |outerTerm true P D η z t d * r d| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ (Icc 1 T).filter (fun d => ¬ d ∣ P.prod id),
        H * (|outerTerm true P D η z t d| * (d.totient : ℝ)⁻¹) := by
      apply sum_le_sum
      intro d hd
      rw [abs_mul]
      have hb := mul_le_mul_of_nonneg_left (hr d (mem_filter.mp hd).1)
        (abs_nonneg (outerTerm true P D η z t d))
      convert hb using 1
      ring
    _ = H * ∑ d ∈ (Icc 1 T).filter (fun d => ¬ d ∣ P.prod id),
        |outerTerm true P D η z t d| * (d.totient : ℝ)⁻¹ := (mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (outerUpperTerm_exceptional_mass_le P z t hD hη hηsmall ht T) hH

theorem outerUpperFamily_exceptional_remainder_budget (P : Finset ℕ) {D η : ℝ}
    (z : ℝ) (hD : 2 ≤ D) (hη : 0 < η) (hηsmall : η < 1 / 8)
    (T : ℕ) (r : ℕ → ℝ) (H : ℝ) (hH : 0 ≤ H)
    (hr : ∀ d ∈ Icc 1 T, |r d| ≤ H / d.totient) :
    (∑ t ∈ outerTags true P D η z,
      |∑ d ∈ (Icc 1 T).filter (fun d => ¬ d ∣ P.prod id),
        outerTerm true P D η z t d * r d|) ≤
      ((outerTags true P D η z).card : ℝ) * H *
        (4 / D ^ (η ^ 2)) * (1 + Real.log T) ^ 2 := by
  calc
    _ ≤ ∑ _t ∈ outerTags true P D η z,
        H * ((4 / D ^ (η ^ 2)) * (1 + Real.log T) ^ 2) :=
      sum_le_sum fun t ht =>
        outerUpperTerm_exceptional_remainder_le P z t hD hη hηsmall ht T r H hH hr
    _ = _ := by simp only [sum_const, nsmul_eq_mul]; ring

theorem outerTerm_full_sum_split (upper : Bool) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) {D η : ℝ} (z : ℝ)
    (hD : 2 ≤ D) (hη : 0 < η) (hηsmall : η < 1 / 8)
    (t : List ℕ) (ht : t ∈ outerTags upper P D η z) (r : ℕ → ℝ) :
    (∑ d ∈ Icc 1 ⌊D ^ (1 + η + η ^ 9)⌋₊, outerTerm upper P D η z t d * r d) =
      (∑ d ∈ (P.prod id).divisors, outerTerm upper P D η z t d * r d) +
        ∑ d ∈ (Icc 1 ⌊D ^ (1 + η + η ^ 9)⌋₊).filter (fun d => ¬ d ∣ P.prod id),
          outerTerm upper P D η z t d * r d := by
  have hf := (outerTags_card_and_wellFactorable upper P z hD hη hηsmall).2 t ht
  exact supported_sum_split_primorial (by linarith [hf.1]) hf.2.2.1
    (prod_ne_zero_iff.mpr fun p hp => (hP p hp).ne_zero) r

end MathlibNt.SieveTheory.LiLiuPrereqWF

end

section

-- Source: MathlibNt.SieveTheory.LiLiuFouvryG9ReducedWeights

noncomputable section

open Finset

namespace MathlibNt.SieveTheory.LiLiuPrereqWF

open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

theorem outerTerm_primeSupported (upper : Bool) (P : Finset ℕ) (D η z : ℝ)
    (t : List ℕ) : PrimeSupported P (outerTerm upper P D η z t) := by
  unfold outerTerm
  split_ifs
  · exact signedFamilyTerm_primeSupported upper P D η t
  · exact primeSupported_mono (signedFamilyTerm_primeSupported true _ D η t)
      (filter_subset _ _)
  · intro n hn
    simp at hn

theorem outerTerm_coprime_of_ne_zero (upper : Bool) (P : Finset ℕ) (D η z : ℝ)
    (t : List ℕ) (N d : ℕ) (hPN : ∀ p ∈ P, p.Coprime N)
    (hd : outerTerm upper P D η z t d ≠ 0) : d.Coprime N := by
  have hd0 : d ≠ 0 := by intro h; subst d; simp at hd
  apply Nat.coprime_of_dvd
  intro p hp hpd
  have hpP := outerTerm_primeSupported upper P D η z t d hd
    (Nat.mem_primeFactors.mpr ⟨hp,hpd,hd0⟩)
  exact hp.coprime_iff_not_dvd.mp (hPN p hpP)

theorem outerTerm_sum_eq_reduced (upper : Bool) (P : Finset ℕ) (D η z : ℝ)
    (t : List ℕ) (N : ℕ) (hPN : ∀ p ∈ P, p.Coprime N)
    (Q : Finset ℕ) (r : ℕ → ℝ) :
    (∑ d ∈ Q, outerTerm upper P D η z t d*r d) =
      ∑ d ∈ reducedModuli Q N, outerTerm upper P D η z t d*r d := by
  unfold reducedModuli
  rw [sum_filter]
  apply sum_congr rfl
  intro d _
  by_cases h : Int.gcd (N : ℤ) d = 1
  · simp [h]
  · have hz : outerTerm upper P D η z t d = 0 := by
      by_contra hd
      have hc := outerTerm_coprime_of_ne_zero upper P D η z t N d hPN hd
      exact h (by simpa using hc.symm.gcd_eq_one)
    simp [hz]

theorem outerTerm_full_eq_signedError (upper : Bool) (P : Finset ℕ) (D η z : ℝ)
    (t : List ℕ) (N : ℕ) (hPN : ∀ p ∈ P, p.Coprime N)
    (U V : Finset ℕ) (α β : ℕ → ℝ) (Q : ℝ) :
    (∑ d ∈ Icc 1 ⌊Q⌋₊, outerTerm upper P D η z t d *
      bilinearDiscrepancy U V α β N d) =
      signedError U V (Ioc 0 ⌊Q⌋₊) α β (fun d => outerTerm upper P D η z t d) N := by
  have hi : Icc 1 ⌊Q⌋₊ = Ioc 0 ⌊Q⌋₊ := by
    ext d
    simp only [mem_Icc,mem_Ioc]
    omega
  rw [hi, outerTerm_sum_eq_reduced upper P D η z t N hPN]
  rfl

end MathlibNt.SieveTheory.LiLiuPrereqWF

end

end

section

-- Source: MathlibNt.SieveTheory.LiLiuPrereqWFTransportAbsorption

namespace MathlibNt.SieveTheory.LiLiuPrereqWF

open scoped Classical

namespace TransportAbsorption

theorem log_nat_le {T N : ℕ} (hTN : T ≤ N) :
    Real.log (T : ℝ) ≤ Real.log (N : ℝ) := by
  by_cases hT : T = 0
  · simpa [hT] using Real.log_natCast_nonneg N
  · exact Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hT)
      (by exact_mod_cast hTN)

theorem floor_log_bound {Q : ℝ} {N : ℕ} (hQ : Q ≤ N)
    (hN : 1 ≤ Real.log (N : ℝ)) :
    0 ≤ 1 + Real.log (⌊Q⌋₊ : ℝ) ∧
      1 + Real.log (⌊Q⌋₊ : ℝ) ≤ 2 * Real.log (N : ℝ) := by
  have hf : ⌊Q⌋₊ ≤ N := Nat.floor_le_of_le hQ
  have hl := log_nat_le hf
  constructor
  · linarith [Real.log_natCast_nonneg ⌊Q⌋₊]
  · linarith

theorem eventually_log_power_budget (C A : ℝ) {s : ℝ} (hs : 0 < s) :
    ∀ᶠ x : ℝ in Filter.atTop, C * Real.log x ^ A ≤ x ^ s := by
  have h := ((isLittleO_log_rpow_rpow_atTop A hs).const_mul_left C).bound
    (by norm_num : (0 : ℝ) < 1)
  filter_upwards [h, Filter.eventually_ge_atTop (0 : ℝ)] with x hx hx0
  have habs : C * Real.log x ^ A ≤ |C * Real.log x ^ A| := le_abs_self _
  simpa only [Real.norm_eq_abs, one_mul,
    abs_of_nonneg (Real.rpow_nonneg hx0 s)] using habs.trans hx

end TransportAbsorption

end MathlibNt.SieveTheory.LiLiuPrereqWF

end

section

-- Source: MathlibNt.SieveTheory.LiLiuFouvryG9WFBridge

noncomputable section

namespace MathlibNt.SieveTheory.LiLiuPrereqWF

open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

theorem boundedOne_fouvryTau {f : ArithmeticFunction ℝ} (hf : BoundedOne f) :
    ∀ n, |f n| ≤ (fouvryTau 1 n : ℝ) := by
  intro n
  by_cases hn : n = 0
  · subst n
    simp [fouvryTau]
  · simpa [fouvryTau, ArithmeticFunction.zeta_apply, hn] using hf n

theorem wellFactorable_to_signed {f : ArithmeticFunction ℝ} {Q : ℝ}
    (hf : WellFactorable f Q) : SignedWellFactorable 1 Q (fun n => f n) := by
  refine ⟨boundedOne_fouvryTau hf.2.1, ?_⟩
  intro R S hR hS hRS
  obtain ⟨a,b,ha,haR,hb,hbS,hab⟩ := hf.2.2.2 R S hR hS hRS
  refine ⟨(fun n => a n), (fun n => b n), ?_, ?_,
    boundedOne_fouvryTau ha, boundedOne_fouvryTau hb, ?_⟩
  · intro n hn
    exact ⟨Nat.pos_of_ne_zero (by intro hz; subst n; simp at hn), haR n hn⟩
  · intro n hn
    exact ⟨Nat.pos_of_ne_zero (by intro hz; subst n; simp at hn), hbS n hn⟩
  · funext n
    rw [hab, ArithmeticFunction.mul_apply]
    rfl

theorem outerTerm_signedWellFactorable (upper : Bool) (P : Finset ℕ)
    {Q η : ℝ} (z : ℝ) (t : List ℕ) (hQ : 0 ≤ Q)
    (hD : 2 ≤ outerInternalLevel Q η) (hη : 0 < η) (hηsmall : η < 1/8)
    (ht : t ∈ outerTags upper P (outerInternalLevel Q η) η z) :
    SignedWellFactorable 1 Q
      (fun n => outerTerm upper P (outerInternalLevel Q η) η z t n) := by
  have h := (outerTags_card_and_wellFactorable upper P z hD hη hηsmall).2 t ht
  rw [outerInternalLevel_level hQ hη hηsmall] at h
  exact wellFactorable_to_signed h

end MathlibNt.SieveTheory.LiLiuPrereqWF

end

end

section

-- Source: MathlibNt.SieveTheory.LiLiuFouvryG9WFLevel

noncomputable section

open Filter

namespace MathlibNt.SieveTheory.LiLiuPrereqWF

open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

theorem g9WF_level_window {N T δ : ℝ} (hN : 1 ≤ N) (hT : 1 ≤ T)
    (hTup : T ≤ N^(1/10 : ℝ)) (hδ : 0 ≤ δ) :
    N^(1/2-δ) ≤ N^(5/9-δ)/T^(5/9 : ℝ) ∧ N^(5/9-δ)/T^(5/9 : ℝ) ≤ N := by
  have hN0 : 0 < N := by linarith
  have hT0 : 0 < T := by linarith
  have hp : T^(5/9 : ℝ) ≤ N^(1/18 : ℝ) := by
    have h := Real.rpow_le_rpow hT0.le hTup (show (0 : ℝ) ≤ 5/9 by norm_num)
    norm_num [← Real.rpow_mul hN0.le] at h ⊢
    exact h
  constructor
  · apply (le_div_iff₀ (Real.rpow_pos_of_pos hT0 _)).2
    calc
      _ ≤ N^(1/2-δ)*N^(1/18 : ℝ) :=
        mul_le_mul_of_nonneg_left hp (Real.rpow_nonneg hN0.le _)
      _ = _ := by rw [← Real.rpow_add hN0]; congr 1; ring
  · have hd : 1 ≤ T^(5/9 : ℝ) := Real.one_le_rpow hT (by norm_num)
    have hn : N^(5/9-δ) ≤ N := by
      calc
        _ ≤ N^(1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN (by linarith)
        _ = N := Real.rpow_one N
    exact (div_le_self (Real.rpow_nonneg hN0.le _) hd).trans hn

theorem g9WF_exists_internal_level_gate {δ η : ℝ} (hδ : 0 ≤ δ) (hδu : δ < 1/2)
    (hη : 0 < η) (Q₀ : ℝ) :
    ∃ N₀ : ℝ, ∀ N T : ℝ, N₀ ≤ N → 1 ≤ T → T ≤ N^(1/10 : ℝ) →
      let Q := N^(5/9-δ)/T^(5/9 : ℝ)
      1 ≤ N ∧ 1 ≤ Q ∧ Q₀ ≤ Q ∧ 2 ≤ outerInternalLevel Q η ∧ Q ≤ N := by
  let b : ℝ := 1+η+η^9
  have hb : 0 < b := by dsimp [b]; positivity
  let C : ℝ := max Q₀ (2^b)
  obtain ⟨N₁,h₁⟩ := eventually_atTop.mp
    (g9Scale_eventually_const_mul_rpow_le C 0 (1/2-δ) (by linarith))
  refine ⟨max 1 N₁, ?_⟩
  intro N T hN hT hTup
  have hN1 : 1 ≤ N := (le_max_left _ _).trans hN
  have hC : C ≤ N^(1/2-δ) := by simpa using h₁ N ((le_max_right _ _).trans hN)
  obtain ⟨hlo,hhi⟩ := g9WF_level_window hN1 hT hTup hδ
  have hQ1 : 1 ≤ N^(5/9-δ)/T^(5/9 : ℝ) :=
    (Real.one_le_rpow hN1 (by linarith : 0 ≤ 1/2-δ)).trans hlo
  refine ⟨hN1,hQ1,(le_max_left _ _).trans (hC.trans hlo),?_,hhi⟩
  unfold outerInternalLevel
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) b)
    ((le_max_right _ _).trans (hC.trans hlo)) (inv_nonneg.mpr hb.le)
  have heq : ((2 : ℝ)^b)^(b⁻¹) = 2 := by
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_inv_cancel₀ hb.ne', Real.rpow_one]
  simpa only [heq] using hpow

end MathlibNt.SieveTheory.LiLiuPrereqWF

end

end

section

-- Source: OriginalSieve

noncomputable section

open Finset

open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

open MathlibNt.SieveTheory.LiLiuPrereqWF

namespace OriginalU8

def sifted (N : ℕ) (ρ : ℝ) (k : ℕ × ℕ × ℕ) (P : Finset ℕ) : ℝ :=
  weightedSequenceSifted (products (labels N ρ k) ×ˢ primeSupport N ρ k)
    (fun p => ((N : ℤ)-(p.1 : ℤ)*p.2).natAbs)
    (fun p => alpha (labels N ρ k) p.1*beta N p.2) P

def center (N : ℕ) (ρ : ℝ) (k : ℕ × ℕ × ℕ) (d : ℕ) : ℝ :=
  g9IntegerFibreCenter (products (labels N ρ k)) (primeSupport N ρ k)
    (alpha (labels N ρ k)) (beta N) d

def discrepancy (N : ℕ) (ρ : ℝ) (k : ℕ × ℕ × ℕ) (d : ℕ) : ℝ :=
  bilinearDiscrepancy (products (labels N ρ k)) (primeSupport N ρ k)
    (alpha (labels N ρ k)) (beta N) N d

def exceptional (N : ℕ) (ρ δ : ℝ) (k : ℕ × ℕ × ℕ) (P : Finset ℕ)
    (η z : ℝ) (t : List ℕ) : ℝ :=
  ∑ d ∈ (Icc 1 ⌊level N ρ δ k⌋₊).filter (fun d => ¬ d ∣ P.prod id),
    outerTerm true P (outerInternalLevel (level N ρ δ k) η) η z t d *
      discrepancy N ρ k d

theorem weighted_upper (N : ℕ) (ρ : ℝ) (k : ℕ × ℕ × ℕ)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) {D η z : ℝ}
    (hD : 2 ≤ D) (hη : 0 < η) (hηu : η < 1/8)
    (hcut : ∀ p ∈ P, (p : ℝ) < z) :
    sifted N ρ k P ≤
      (∑ t ∈ outerTags true P D η z, ∑ d ∈ (P.prod id).divisors,
        outerTerm true P D η z t d * center N ρ k d) +
      (∑ t ∈ outerTags true P D η z, ∑ d ∈ (P.prod id).divisors,
        outerTerm true P D η z t d * discrepancy N ρ k d) := by
  let U := products (labels N ρ k)
  let V := primeSupport N ρ k
  let α := alpha (labels N ρ k)
  let β := beta N
  let a := fun p : ℕ × ℕ => ((N : ℤ)-(p.1 : ℤ)*p.2).natAbs
  let w := fun p : ℕ × ℕ => α p.1*β p.2
  have hw : ∀ p ∈ U ×ˢ V, 0 ≤ w p := by
    intro p _
    apply mul_nonneg (alpha_nonneg _ _)
    dsimp [β,beta,primeSWBeta]
    split_ifs <;> norm_num
  have hc := outerFamily_weighted_sequence_sieve_centered P hP hD hη hηu hcut
    (U ×ˢ V) a w hw (g9IntegerFibreCenter U V α β)
  have heq : ∀ d, weightedDivCount (U ×ˢ V) a w d-g9IntegerFibreCenter U V α β d =
      bilinearDiscrepancy U V α β N d :=
    fun d => g9IntegerFibre_centered_eq U V α β N d
  simp only [heq] at hc
  exact hc

theorem primorial_error_eq (N : ℕ) (ρ δ : ℝ) (k : ℕ × ℕ × ℕ)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (hPN : ∀ p ∈ P, p.Coprime N)
    {η z : ℝ} (hQ : 0 ≤ level N ρ δ k)
    (hD : 2 ≤ outerInternalLevel (level N ρ δ k) η)
    (hη : 0 < η) (hηu : η < 1/8) (t : List ℕ)
    (ht : t ∈ outerTags true P (outerInternalLevel (level N ρ δ k) η) η z) :
    (∑ d ∈ (P.prod id).divisors,
      outerTerm true P (outerInternalLevel (level N ρ δ k) η) η z t d *
        discrepancy N ρ k d) =
      error N ρ δ k (fun d => outerTerm true P
        (outerInternalLevel (level N ρ δ k) η) η z t d) -
        exceptional N ρ δ k P η z t := by
  have h := outerTerm_full_sum_split true P hP z hD hη hηu t ht
    (discrepancy N ρ k)
  rw [outerInternalLevel_level hQ hη hηu] at h
  have he := outerTerm_full_eq_signedError true P
    (outerInternalLevel (level N ρ δ k) η) η z t N hPN
    (products (labels N ρ k)) (primeSupport N ρ k)
    (alpha (labels N ρ k)) (beta N) (level N ρ δ k)
  change (∑ d ∈ Icc 1 ⌊level N ρ δ k⌋₊,
    outerTerm true P (outerInternalLevel (level N ρ δ k) η) η z t d *
      discrepancy N ρ k d) = error N ρ δ k _ at he
  change _ = _ + exceptional N ρ δ k P η z t at h
  rw [he] at h
  linarith

theorem sieve_uniform (A : ℕ) {e ε δ : ℝ}
    (he : 0 < e) (he1 : e ≤ 1) (hε : 0 < ε) (hεa : ε < 100/1327)
    (hεδ : ε < δ) (hδ : δ ≤ 1/2) :
    ∃ N₀ : ℝ, ∀ N : ℕ, N₀ ≤ (N : ℝ) →
      ∀ ρ : ℝ, 1 < ρ → ρ ≤ 5/4 → ∀ k : ℕ × ℕ × ℕ,
      Occupied N e ρ k → ∀ P : Finset ℕ,
      (∀ p ∈ P, p.Prime) → (∀ p ∈ P, p.Coprime N) →
      ∀ η z : ℝ, 0 < η → η < 1/8 → (∀ p ∈ P, (p : ℝ) < z) →
      0 ≤ level N ρ δ k → 2 ≤ outerInternalLevel (level N ρ δ k) η →
      let D := outerInternalLevel (level N ρ δ k) η
      let S := outerTags true P D η z
      let x := 4*ρ^(k.2.1+k.2.2)*((2/3 : ℝ)*ρ^k.1)
      sifted N ρ k P ≤
        (∑ t ∈ S, ∑ d ∈ (P.prod id).divisors,
          outerTerm true P D η z t d * center N ρ k d) +
        (S.card : ℝ)*(x/Real.log x^A) -
        ∑ t ∈ S, exceptional N ρ δ k P η z t := by
  obtain ⟨N₀,hC2⟩ := error_uniform 1 A he he1 hε hεa hεδ hδ
  refine ⟨N₀,?_⟩
  intro N hN ρ hρ hρu k hne P hP hPN η z hη hηu hcut hQ hD
  dsimp only
  have hu := weighted_upper N ρ k P hP hD hη hηu hcut
  have hb : (∑ t ∈ outerTags true P (outerInternalLevel (level N ρ δ k) η) η z,
      ∑ d ∈ (P.prod id).divisors,
        outerTerm true P (outerInternalLevel (level N ρ δ k) η) η z t d *
          discrepancy N ρ k d) ≤
      (∑ _t ∈ outerTags true P (outerInternalLevel (level N ρ δ k) η) η z,
        (4*ρ^(k.2.1+k.2.2)*((2/3 : ℝ)*ρ^k.1))/
          Real.log (4*ρ^(k.2.1+k.2.2)*((2/3 : ℝ)*ρ^k.1))^A) -
      ∑ t ∈ outerTags true P (outerInternalLevel (level N ρ δ k) η) η z,
        exceptional N ρ δ k P η z t := by
    rw [← sum_sub_distrib]
    apply sum_le_sum
    intro t ht
    rw [primorial_error_eq N ρ δ k P hP hPN hQ hD hη hηu t ht]
    apply sub_le_sub_right
    exact (le_abs_self _).trans (hC2 N hN ρ hρ hρu k hne _
      (outerTerm_signedWellFactorable true P z t hQ hD hη hηu ht))
  simp only [sum_const,nsmul_eq_mul] at hb
  linarith

theorem exceptional_budget (N : ℕ) (ρ δ : ℝ) (k : ℕ × ℕ × ℕ) (P : Finset ℕ)
    {η z H : ℝ} (hD : 2 ≤ outerInternalLevel (level N ρ δ k) η)
    (hη : 0 < η) (hηu : η < 1/8) (hH : 0 ≤ H)
    (hr : ∀ d ∈ Icc 1 ⌊level N ρ δ k⌋₊, |discrepancy N ρ k d| ≤ H/d.totient) :
    (∑ t ∈ outerTags true P (outerInternalLevel (level N ρ δ k) η) η z,
      |exceptional N ρ δ k P η z t|) ≤
      ((outerTags true P (outerInternalLevel (level N ρ δ k) η) η z).card : ℝ)*H*
        (4/(outerInternalLevel (level N ρ δ k) η)^(η^2))*
        (1+Real.log (⌊level N ρ δ k⌋₊ : ℕ))^2 :=
  outerUpperFamily_exceptional_remainder_budget P z hD hη hηu _
    (discrepancy N ρ k) H hH hr

theorem sieve_fixed_eta (A : ℕ) {e ε δ η : ℝ}
    (he : 0 < e) (he1 : e ≤ 1) (hε : 0 < ε) (hεa : ε < 100/1327)
    (hεδ : ε < δ) (hδ : δ < 1/2) (hη : 0 < η) (hηu : η < 1/8) :
    ∃ N₀ : ℝ, ∀ N : ℕ, N₀ ≤ (N : ℝ) →
      ∀ ρ : ℝ, 1 < ρ → ρ ≤ 5/4 → ∀ k : ℕ × ℕ × ℕ,
      Occupied N e ρ k → ∀ P : Finset ℕ,
      (∀ p ∈ P, p.Prime) → (∀ p ∈ P, p.Coprime N) →
      ∀ z : ℝ, (∀ p ∈ P, (p : ℝ) < z) →
      let D := outerInternalLevel (level N ρ δ k) η
      let S := outerTags true P D η z
      let x := 4*ρ^(k.2.1+k.2.2)*((2/3 : ℝ)*ρ^k.1)
      sifted N ρ k P ≤
        (∑ t ∈ S, ∑ d ∈ (P.prod id).divisors,
          outerTerm true P D η z t d * center N ρ k d) +
        (S.card : ℝ)*(x/Real.log x^A) -
        ∑ t ∈ S, exceptional N ρ δ k P η z t := by
  obtain ⟨N₁,hS⟩ := sieve_uniform A he he1 hε hεa hεδ hδ.le
  obtain ⟨N₂,hparams⟩ := parameters he he1 hε hεa hεδ hδ.le
  obtain ⟨N₃,hgate⟩ := g9WF_exists_internal_level_gate
    (show 0 ≤ δ by linarith) hδ hη 1
  refine ⟨max N₁ (max N₂ N₃),?_⟩
  intro N hN ρ hρ hρu k hne P hP hPN z hcut
  have h₂ := (le_max_left N₂ N₃).trans ((le_max_right _ _).trans hN)
  have h₃ := (le_max_right N₂ N₃).trans ((le_max_right _ _).trans hN)
  have hp := hparams N h₂ ρ hρ hρu k hne
  have hg := geometry he hρ hρu hne
  obtain ⟨_,hQ,_,hD,_⟩ := hgate N ((2/3 : ℝ)*ρ^k.1) h₃ hp.2.2.1 hg.2.2.2.2
  exact hS N ((le_max_left _ _).trans hN) ρ hρ hρu k hne P hP hPN η z
    hη hηu hcut (le_trans zero_le_one hQ) hD

end OriginalU8

end

end

section

-- Source: MathlibNt.SieveTheory.LiLiuFouvryG9MainNormalization

noncomputable section

open Finset

open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

namespace MathlibNt.SieveTheory.LiLiuPrereqWF

theorem g9IntegerFibreCenter_eq_progressionDensity (U V : Finset ℕ)
    (α β : ℕ → ℝ) (d : ℕ) :
    g9IntegerFibreCenter U V α β d =
      ∑ m ∈ U, ∑ n ∈ V, α m*β n*progressionDensity (m*n) d := by
  unfold g9IntegerFibreCenter
  rw [sum_div]
  apply sum_congr rfl
  intro m _
  rw [sum_div]
  apply sum_congr rfl
  intro n _
  change (if (m*n).Coprime d then α m*β n else 0)/(d.totient : ℝ) =
    α m*β n*(if d.Coprime (m*n) then (d.totient : ℝ)⁻¹ else 0)
  by_cases h : (m*n).Coprime d
  · rw [ite_eq_left h, ite_eq_left h.symm]
    ring
  · have h' : ¬d.Coprime (m*n) := fun hh => h hh.symm
    rw [ite_eq_right h, ite_eq_right h']
    simp

theorem g9IntegerFibreCenter_outerDensity (upper : Bool) (P : Finset ℕ)
    (D η z : ℝ) (U V : Finset ℕ) (α β : ℕ → ℝ) :
    (∑ t ∈ outerTags upper P D η z, ∑ d ∈ (P.prod id).divisors,
      outerTerm upper P D η z t d*g9IntegerFibreCenter U V α β d) =
    ∑ m ∈ U, ∑ n ∈ V, α m*β n*
      outerDensity upper P D η z (progressionDensity (m*n)) := by
  simp only [g9IntegerFibreCenter_eq_progressionDensity,outerDensity,mul_sum]
  simp_rw [sum_comm (s := (P.prod id).divisors) (t := U)]
  rw [sum_comm (s := outerTags upper P D η z) (t := U)]
  simp_rw [sum_comm (s := (P.prod id).divisors) (t := V)]
  simp_rw [sum_comm (s := outerTags upper P D η z) (t := V)]
  apply sum_congr rfl
  intro m _
  apply sum_congr rfl
  intro n _
  apply sum_congr rfl
  intro t _
  apply sum_congr rfl
  intro d _
  ring

end MathlibNt.SieveTheory.LiLiuPrereqWF

end

end
