import Mathlib
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart067
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart068

-- Adapted from subfish-zhou/goldbach-lean, Apache-2.0.

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalMotherPairGeometry

namespace Wu2008DoubleSieve.MotherPair

open Real Set Finset

open scoped Classical

theorem parameter_order {p : SecondFunctionalParameters} (h : AnalyticParameters p) :
    (1/5:ℝ) ≤ 1/p.S ∧ 1/p.S ≤ 1/p.kappa1 ∧
    1/p.kappa1 < 1/p.kappa2 ∧ 1/p.kappa2 < 1/p.kappa3 ∧
    1/p.kappa3 ≤ 1/p.s ∧ 1/p.s < 1/2 := by
  have hs : 0 < p.s := by linarith [h.two_lt_s]
  have he := hs.trans_le h.mother.s_le_kappa3
  have hc := he.trans h.mother.kappa3_lt_kappa2
  have hb := hc.trans h.mother.kappa2_lt_kappa1
  have ha := hb.trans_le h.mother.kappa1_le_S
  exact ⟨by simpa using one_div_le_one_div_of_le ha h.S_le_five,
    one_div_le_one_div_of_le hb h.mother.kappa1_le_S,
    (one_div_lt_one_div hb hc).mpr h.mother.kappa2_lt_kappa1,
    (one_div_lt_one_div hc he).mpr h.mother.kappa3_lt_kappa2,
    one_div_le_one_div_of_le hs h.mother.s_le_kappa3,
    (one_div_lt_one_div hs (by norm_num : (0:ℝ) < 2)).mpr h.two_lt_s⟩

theorem fullH_domain {p : SecondFunctionalParameters} (h : FullHParameters p)
    {t u : ℝ} (ht : 1/p.S ≤ t) (htb : t ≤ 1/p.kappa1)
    (htu : t ≤ u) (hue : u ≤ 1/p.kappa3) :
    0 < t ∧ 0 < u ∧ 2*u < 1 ∧ u+2*t < 1 ∧ 0 < 1-t-u ∧
    (1 ≤ p.S*(1-t-u) ∧ p.S*(1-t-u) ≤ 3) ∧
    (1 ≤ (1-t-u)/t ∧ (1-t-u)/t ≤ 3) := by
  obtain ⟨ha, _, _, _, hef, hf⟩ := parameter_order h.toAnalyticParameters
  have ht0 : 0 < t := by linarith
  have hu0 : 0 < u := ht0.trans_le htu
  have hu2 : 2*u < 1 := by linarith
  have hgap := h.insertion_gap
  rw [div_eq_mul_one_div 2] at hgap
  have hut : u+2*t < 1 := by linarith
  have hden : 0 < 1-t-u := by linarith
  have hS : 0 < p.S := by linarith [h.three_le_S]
  have hSt : 1 ≤ p.S*t := by
    have := (div_le_iff₀ hS).mp ht
    nlinarith
  have hSu : 1 ≤ p.S*u := hSt.trans (mul_le_mul_of_nonneg_left htu hS.le)
  refine ⟨ht0,hu0,hu2,hut,hden,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · nlinarith [mul_pos hS (show 0 < 1-u-2*t by linarith)]
  · nlinarith [h.S_le_five]
  · apply (le_div_iff₀ ht0).mpr
    linarith
  · apply (div_le_iff₀ ht0).mpr
    linarith

theorem legal_domain {S t u : ℝ} (hS3 : 3 ≤ S) (hS5 : S ≤ 5)
    (ht : 1/S ≤ t) (htu : t ≤ u) (_hu : 2*u ≤ 1) (hut : u+2*t ≤ 1) :
    0 < t ∧ 0 < u ∧ 0 < 1-t-u ∧
    (1 ≤ S*(1-t-u) ∧ S*(1-t-u) ≤ 3) ∧
    (1 ≤ (1-t-u)/t ∧ (1-t-u)/t ≤ 3) := by
  have hS : 0 < S := by linarith
  have ha : (1/5:ℝ) ≤ 1/S := by
    simpa using one_div_le_one_div_of_le hS hS5
  have ht0 : 0 < t := by linarith
  have hu0 : 0 < u := ht0.trans_le htu
  have hSt : 1 ≤ S*t := by nlinarith [(div_le_iff₀ hS).mp ht]
  have hSu : 1 ≤ S*u := hSt.trans (mul_le_mul_of_nonneg_left htu hS.le)
  refine ⟨ht0,hu0,by linarith,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · nlinarith [mul_nonneg hS.le (show 0 ≤ 1-u-2*t by linarith)]
  · nlinarith
  · apply (le_div_iff₀ ht0).mpr
    linarith
  · apply (div_le_iff₀ ht0).mpr
    linarith

theorem sorted_rpow_admission {R S t u : ℝ} (hR : 1 < R)
    (hS : 0 < S) (hS5 : S ≤ 5) (ht : 1/S ≤ t) (htu : t ≤ u)
    (hu : 2*u ≤ 1) (hut : u+2*t ≤ 1) :
    R^(1/10:ℝ) ≤ R^u ∧ R^u ≤ R^(1/2:ℝ) ∧
    (R/R^u)^(1/10:ℝ) ≤ R^t ∧ R^t ≤ (R/R^u)^(1/2:ℝ) := by
  have ha : (1/5:ℝ) ≤ 1/S := by
    simpa using one_div_le_one_div_of_le hS hS5
  have hR0 : 0 < R := by linarith
  have he : R/R^u = R^(1-u) := by rw [rpow_sub hR0, rpow_one]
  rw [he, ← rpow_mul hR0.le, ← rpow_mul hR0.le]
  refine ⟨rpow_le_rpow_of_exponent_le hR.le ?_,
    rpow_le_rpow_of_exponent_le hR.le ?_,
    rpow_le_rpow_of_exponent_le hR.le ?_,
    rpow_le_rpow_of_exponent_le hR.le ?_⟩ <;> linarith

def PairRegion (p : SecondFunctionalParameters) : Term → ℝ → ℝ → Prop
  | .gammaFive, t, u => 1/p.S ≤ t ∧ t ≤ 1/p.kappa2 ∧ t ≤ u ∧ u ≤ 1/p.kappa2
  | .gammaSix, t, u => 1/p.S ≤ t ∧ t ≤ 1/p.kappa1 ∧ 1/p.kappa2 ≤ u ∧ u ≤ 1/p.kappa3
  | .gammaSeven, t, u => 1/p.S ≤ t ∧ t ≤ 1/p.kappa1 ∧ t ≤ u ∧ u ≤ 1/p.kappa1
  | .gammaEight, t, u => 1/p.S ≤ t ∧ t ≤ 1/p.kappa1 ∧ 1/p.kappa1 ≤ u ∧ u ≤ 1/p.kappa2

noncomputable def Hratio (p : SecondFunctionalParameters) : Term → ℝ → ℝ → ℝ
  | .gammaFive, t, u => p.S*(1-t-u)
  | .gammaSix, t, u => p.S*(1-t-u)
  | .gammaSeven, t, u => (1-t-u)/t
  | .gammaEight, t, u => (1-t-u)/t

open SecondFunctionalParameters
 theorem row1_fullH : FullHParameters row1 := by
  refine ⟨⟨row1_motherAdmissible, ?_, ?_, ?_, ?_⟩, ?_⟩ <;> norm_num [row1]
 theorem row2_fullH : FullHParameters row2 := by
  refine ⟨⟨row2_motherAdmissible, ?_, ?_, ?_, ?_⟩, ?_⟩ <;> norm_num [row2]
 theorem row3_fullH : FullHParameters row3 := by
  refine ⟨⟨row3_motherAdmissible, ?_, ?_, ?_, ?_⟩, ?_⟩ <;> norm_num [row3]
 theorem row4_fullH : FullHParameters row4 := by
  refine ⟨⟨row4_motherAdmissible, ?_, ?_, ?_, ?_⟩, ?_⟩ <;> norm_num [row4]

end Wu2008DoubleSieve.MotherPair

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.MotherPairGainData

namespace Wu2008DoubleSieve.MotherPair

open Set Real

open scoped Classical

noncomputable def upperP (p : SecondFunctionalParameters) : Term → ℝ
  | .gammaFive => 1/p.kappa2
  | _ => 1/p.kappa1

noncomputable def lowerQ (p : SecondFunctionalParameters) : Term → ℝ
  | .gammaSix => 1/p.kappa2
  | .gammaEight => 1/p.kappa1
  | _ => 1/p.S

noncomputable def upperQ (p : SecondFunctionalParameters) : Term → ℝ
  | .gammaSix => 1/p.kappa3
  | .gammaSeven => 1/p.kappa1
  | _ => 1/p.kappa2

def gainRegion (p : SecondFunctionalParameters) (j : Term) : Set (ℝ × ℝ) :=
  {v | PairRegion p j v.1 v.2 ∧ gamma5GainLegal v.1 v.2}

noncomputable def gainLiteral (p : SecondFunctionalParameters) (j : Term)
    (δ t u : ℝ) : ℝ :=
  if gamma5GainLegal t u then
    wuImprovementLimit true δ (Hratio p j t u)/(t*u*(1-t-u)) else 0

noncomputable def gainIntegral (p : SecondFunctionalParameters) (j : Term) (δ : ℝ) : ℝ :=
  ∫ t in (1/p.S)..(upperP p j),
    ∫ u in (min (upperQ p j) (max (lowerQ p j) t))..(upperQ p j), gainLiteral p j δ t u

noncomputable def gainKernel (p : SecondFunctionalParameters) (j : Term)
    (δ : ℝ) (v : ℝ × ℝ) : ℝ :=
  if v ∈ gainRegion p j then
    gamma5GainH δ (Hratio p j v.1 v.2)/(v.1*v.2*(1-v.1-v.2)) else 0

structure GainRectangle (p : SecondFunctionalParameters) (j : Term) where
  A : ℝ
  B : ℝ
  C : ℝ
  D : ℝ
  sample : ℝ
  lowerP_lt_A : 1/p.S < A
  A_lt_B : A < B
  B_lt_C : B < C
  C_lt_D : C < D
  B_lt_upperP : B < upperP p j
  lowerQ_lt_C : lowerQ p j < C
  D_lt_upperQ : D < upperQ p j
  twiceD_lt_one : 2*D < 1
  D_twiceB_lt_one : D+2*B < 1
  sample_lower : 1 < sample
  sample_upper : sample < 3
  ratio_lt_sample : Hratio p j A C < sample

end Wu2008DoubleSieve.MotherPair

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.MotherPairGainComparison

namespace Wu2008DoubleSieve.MotherPair

open Finset Set Real Filter

open scoped Classical Topology

open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne

theorem fixed_cutoff_le {R p q S s : ℝ} (hR : 1 < R) (hp : 0 < p)
    (hq : 0 < q) (hS : 0 < S) (hs : 0 < s)
    (hv : S * (1 - log p / log R - log q / log R) ≤ s) :
    (R / (p*q))^(1/s) ≤ R^(1/S) := by
  have hR0 : 0 < R := by linarith
  have hL : 0 < R/(p*q) := div_pos hR0 (mul_pos hp hq)
  have hr : log (R/(p*q)) = log R * (1-log p/log R-log q/log R) := by
    rw [log_div hR0.ne' (mul_pos hp hq).ne', log_mul hp.ne' hq.ne']
    field_simp [(log_pos hR).ne']
    ring
  apply (log_le_log_iff (rpow_pos_of_pos hL _) (rpow_pos_of_pos hR0 _)).mp
  rw [log_rpow hL, log_rpow hR0, hr]
  have hh := mul_le_mul_of_nonneg_left hv (log_pos hR).le
  apply (le_of_mul_le_mul_left ?_ (mul_pos hs hS))
  field_simp at *
  nlinarith

theorem termLabels_eq_rect {i : ℕ} (p : SecondFunctionalParameters) (j : Term)
    (N : ℕ) (δ : ℝ) (W : Fin i → Finset ℕ) :
    termLabels p j N δ W = rectLabels N δ W (1/p.S) (upperP p j)
      (lowerQ p j) (upperQ p j) := by
  cases j <;> rfl

noncomputable def termCutoff (p : SecondFunctionalParameters) (j : Term)
    (N : ℕ) (δ : ℝ) (x : Gamma5ClassicalLabel) : ℝ :=
  match j with
  | .gammaFive | .gammaSix => wuLocalCutoff N δ x.1 p.S
  | .gammaSeven | .gammaEight => x.2.1

theorem termCount_eq_sum {i : ℕ} (p : SecondFunctionalParameters) (j : Term)
    (N : ℕ) (δ : ℝ) (W : Fin i → Finset ℕ) (X : Finset Gamma5ClassicalLabel) :
    termCount p j N δ W X = ∑ x ∈ X, (convolutionCoeff W x.1 : ℝ) *
      (sourceSieveCount N (gamma5ClassicalProduct x) (x.1*N)
        (termCutoff p j N δ x) : ℝ) := by
  cases j <;> rfl

theorem term_cutoff_le_selected {i : ℕ} (p : SecondFunctionalParameters) (j : Term)
    (N : ℕ) (δ : ℝ) (W : Fin i → Finset ℕ) {x : Gamma5ClassicalLabel}
    (hx : x ∈ termLabels p j N δ W) : termCutoff p j N δ x ≤ x.2.1 := by
  rw [termLabels_eq_rect] at hx
  have h := (mem_filter.mp hx).2.2.2.2.2.1
  cases j with
  | gammaFive => exact h
  | gammaSix => exact h
  | gammaSeven => exact le_rfl
  | gammaEight => exact le_rfl

theorem term_cutoff_comparison (p : SecondFunctionalParameters) (h : AnalyticParameters p)
    (j : Term) {N : ℕ} {δ s : ℝ} {x : Gamma5ClassicalLabel}
    (hR : 1 < (N:ℝ)^(1/2-δ)/x.1) (hp : x.2.1.Prime) (hq : x.2.2.Prime)
    (hs : 0 < s)
    (hv : Hratio p j (gamma5MassCoordinate ((N:ℝ)^(1/2-δ)/x.1) x.2.1)
      (gamma5MassCoordinate ((N:ℝ)^(1/2-δ)/x.1) x.2.2) ≤ s) :
    wuLocalCutoff N δ (gamma5ClassicalProduct x) s ≤ termCutoff p j N δ x := by
  have he : ((N:ℝ)^(1/2-δ)/x.1) / ((x.2.1:ℝ)*x.2.2) =
      (N:ℝ)^(1/2-δ)/gamma5ClassicalProduct x := by
    simp only [gamma5ClassicalProduct, Nat.cast_mul]
    ring
  have hf := fixed_cutoff_le (p := (x.2.1:ℝ)) (q := (x.2.2:ℝ)) hR (by exact_mod_cast hp.pos)
    (by exact_mod_cast hq.pos) (by linarith [h.three_le_S] : 0 < p.S) hs
  have hvv := gamma78Gain_cutoff_le (p := (x.2.1:ℝ)) (q := (x.2.2:ℝ)) hR (by exact_mod_cast hp.one_lt)
    (by exact_mod_cast hq.pos) hs
  cases j with
  | gammaFive => simpa only [termCutoff, wuLocalCutoff, he] using hf hv
  | gammaSix => simpa only [termCutoff, wuLocalCutoff, he] using hf hv
  | gammaSeven => simpa only [termCutoff, wuLocalCutoff, he] using hvv hv
  | gammaEight => simpa only [termCutoff, wuLocalCutoff, he] using hvv hv

theorem cell_count_le_phi (p : SecondFunctionalParameters) (h : AnalyticParameters p)
    (j : Term) {i k N : ℕ} {δ Δ P Q s : ℝ}
    {V : Fin i → ℝ} {U : Fin (i+2) → ℝ}
    (hN : 2 ≤ N) (hδ : 0 < δ) (hδhi : δ < 1/2)
    (hb : wuSourceBox k δ N i Δ V) (hs : 0 < s)
    (hsub : gamma5GainCell N Δ P Q (convolutionWuWindows N Δ V) ⊆
      termLabels p j N δ (convolutionWuWindows N Δ V))
    (hv : ∀ x ∈ gamma5GainCell N Δ P Q (convolutionWuWindows N Δ V),
      Hratio p j (gamma5MassCoordinate ((N:ℝ)^(1/2-δ)/x.1) x.2.1)
        (gamma5MassCoordinate ((N:ℝ)^(1/2-δ)/x.1) x.2.2) ≤ s)
    (hU : ∀ F : ℕ → ℝ,
      (∑ m ∈ boxConvolutionSupport (convolutionWuWindows N Δ U),
        (convolutionCoeff (convolutionWuWindows N Δ U) m : ℝ)*F m) =
      ∑ x ∈ gamma5GainCell N Δ P Q (convolutionWuWindows N Δ V),
        (convolutionCoeff (convolutionWuWindows N Δ V) x.1 : ℝ)*F (gamma5ClassicalProduct x)) :
    termCount p j N δ (convolutionWuWindows N Δ V)
      (gamma5GainCell N Δ P Q (convolutionWuWindows N Δ V)) ≤
      wuBoxPhi N δ (convolutionWuWindows N Δ U) s := by
  rw [termCount_eq_sum]
  change _ ≤ ∑ m ∈ boxConvolutionSupport (convolutionWuWindows N Δ U),
    (convolutionCoeff (convolutionWuWindows N Δ U) m : ℝ) *
      (sourceSieveCount N m (m*N) (wuLocalCutoff N δ m s) : ℝ)
  rw [hU]
  apply sum_le_sum
  intro x hx
  have hxl := hsub hx
  rw [termLabels_eq_rect] at hxl
  obtain ⟨hmem,hp,hq,_hpN,_hqN,_hpa,_hpb,_hqa,_hqb,hpq⟩ := mem_filter.mp hxl
  have hd := (mem_product.mp hmem).1
  have hR := (gamma5Mass_support_geometry hN hδ hδhi hb hd).2.2.1
  have hc := term_cutoff_comparison p h j hR hp hq hs (hv x hx)
  have hz := term_cutoff_le_selected p j N δ _ (hsub hx)
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  change (sourceSieveCount N (x.1*x.2.1*x.2.2) (x.1*N) _ : ℝ) ≤ _
  rw [gamma5Classical_source_count_eq hp hq hz (hz.trans (by exact_mod_cast hpq.le))]
  exact gamma5Classical_source_count_antitone _ _ _ hc

theorem gain_grid_comparison (p : SecondFunctionalParameters) (h : AnalyticParameters p)
    (j : Term) (k : ℕ) {δ η : ℝ}
    (hδ : 0 < δ) (hδhi : δ ≤ 1/10) (hη : 0 < η)
    (s : ℝ) (hs : s ∈ Icc (1:ℝ) 3) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      ∀ i : ℕ, ∀ Δ P Q : ℝ, ∀ V : Fin i → ℝ,
      wuSourceBox k δ N i Δ V →
      ((N:ℝ)^(1/2-δ)/(∏ a, V a))^(1/10:ℝ) ≤ Q →
      Q ≤ ((N:ℝ)^(1/2-δ)/(∏ a, V a))^(1/2:ℝ) →
      ((N:ℝ)^(1/2-δ)/((∏ a, V a)*Q))^(1/10:ℝ) ≤ P →
      P ≤ ((N:ℝ)^(1/2-δ)/((∏ a, V a)*Q))^(1/2:ℝ) →
      gamma5GainCell N Δ P Q (convolutionWuWindows N Δ V) ⊆
        termLabels p j N δ (convolutionWuWindows N Δ V) →
      (∀ x ∈ gamma5GainCell N Δ P Q (convolutionWuWindows N Δ V),
        Hratio p j (gamma5MassCoordinate ((N:ℝ)^(1/2-δ)/x.1) x.2.1)
          (gamma5MassCoordinate ((N:ℝ)^(1/2-δ)/x.1) x.2.2) ≤ s) →
      termCount p j N δ (convolutionWuWindows N Δ V)
        (gamma5GainCell N Δ P Q (convolutionWuWindows N Δ V)) ≤
      (1-wuImprovementLimit true δ s+η)*gamma5ClassicalMainMass N δ
        (convolutionWuWindows N Δ V) (gamma5GainCell N Δ P Q (convolutionWuWindows N Δ V)) := by
  obtain ⟨T,hT⟩ := wuImprovementLimit_sub_mem true (k+1) hδ (by linarith)
    hs.1 (by linarith [hs.2]) hη
  refine ⟨max 4 T,le_max_left _ _,?_⟩
  intro N hN he i Δ P Q V hb hQlo hQhi hPlo hPhi hsub hv
  have hN4 : 4 ≤ N := (le_max_left _ _).trans hN
  obtain ⟨U,hUbox,hU⟩ := gamma5Gain_sorted_two (by omega) hδ hδhi hb hQlo hQhi hPlo hPhi
  have hc := hT N ((le_max_right _ _).trans hN) hN4 he (i+2) Δ U hUbox
  change wuBoxPhi N δ (convolutionWuWindows N Δ U) s ≤
    (wuUpperCoefficient s-(wuImprovementLimit true δ s-η))*_ at hc
  rw [show wuUpperCoefficient s = 1 from jr1965F_normalized_initial
    (by linarith [hs.1]) hs.2, gamma5Gain_cell_theta hU] at hc
  have hp := cell_count_le_phi p h j (by omega) hδ (by linarith) hb
    (by linarith [hs.1]) hsub hv hU
  convert hp.trans hc using 1
  ring

end Wu2008DoubleSieve.MotherPair

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.MotherPairGainGeometry

namespace Wu2008DoubleSieve.MotherPair

open Finset Set Real Filter

open scoped Classical Topology

theorem ratio_margin (p : SecondFunctionalParameters) (h : AnalyticParameters p)
    (j : Term) (r : GainRectangle p j) :
    ∃ e : ℝ, 0 < e ∧ ∀ t u : ℝ, r.A-e ≤ t → r.C-e ≤ u →
      Hratio p j t u ≤ r.sample := by
  have hS : 0 < p.S := by linarith [h.three_le_S]
  have hA : 0 < r.A := (one_div_pos.mpr hS).trans r.lowerP_lt_A
  have hs : 0 < r.sample := by linarith [r.sample_lower]
  have hf {A C s : ℝ} (hg : p.S*(1-A-C) < s) :
      ∃ e : ℝ, 0 < e ∧ ∀ t u : ℝ, A-e ≤ t → C-e ≤ u → p.S*(1-t-u) ≤ s := by
    let e := (s-p.S*(1-A-C))/(2*p.S)
    have he : 0 < e := div_pos (sub_pos.mpr hg) (by positivity)
    have heq : e*(2*p.S) = s-p.S*(1-A-C) := div_mul_cancel₀ _ (by positivity)
    refine ⟨e,he,?_⟩
    intro t u ht hu
    nlinarith [mul_le_mul_of_nonneg_left ht hS.le,
      mul_le_mul_of_nonneg_left hu hS.le]
  have hv {A C s : ℝ} (hA : 0 < A) (hs : 0 < s) (hg : (1-A-C)/A < s) :
      ∃ e : ℝ, 0 < e ∧ ∀ t u : ℝ, A-e ≤ t → C-e ≤ u → (1-t-u)/t ≤ s := by
    have hg' := (div_lt_iff₀ hA).mp hg
    let e := min (A/2) ((s*A-(1-A-C))/(s+2))
    have he : 0 < e := lt_min (half_pos hA) (div_pos (by linarith) (by linarith))
    have heA : e ≤ A/2 := min_le_left _ _
    have heg : e*(s+2) ≤ s*A-(1-A-C) :=
      (le_div_iff₀ (by linarith : 0 < s+2)).mp (min_le_right _ _)
    refine ⟨e,he,?_⟩
    intro t u ht hu
    have ht0 : 0 < t := by linarith
    apply (div_le_iff₀ ht0).mpr
    nlinarith [mul_le_mul_of_nonneg_left ht hs.le]
  cases j with
  | gammaFive => exact hf r.ratio_lt_sample
  | gammaSix => exact hf r.ratio_lt_sample
  | gammaSeven => exact hv hA hs r.ratio_lt_sample
  | gammaEight => exact hv hA hs r.ratio_lt_sample

theorem endpoint_coordinates {R P A B : ℝ} (hR : 1 < R)
    (hP : R^A ≤ P) (hPB : P ≤ R^B) :
    0 < P ∧ A ≤ log P/log R ∧ log P/log R ≤ B ∧ R^(log P/log R) = P := by
  have hR0 : 0 < R := by linarith
  have hp : 0 < P := (rpow_pos_of_pos hR0 _).trans_le hP
  refine ⟨hp,?_,?_,?_⟩
  · apply (le_div_iff₀ (log_pos hR)).mpr
    simpa only [log_rpow hR0] using log_le_log (rpow_pos_of_pos hR0 _) hP
  · apply (div_le_iff₀ (log_pos hR)).mpr
    simpa only [log_rpow hR0] using log_le_log hp hPB
  · rw [rpow_def_of_pos hR0]
    rw [mul_div_cancel₀ _ (log_pos hR).ne', exp_log hp]

theorem rectangle_sorted_slots (p : SecondFunctionalParameters) (h : AnalyticParameters p)
    (j : Term) (r : GainRectangle p j) {R P Q : ℝ} (hR : 1 < R)
    (hPA : R^r.A ≤ P) (hPB : P ≤ R^r.B) (hQC : R^r.C ≤ Q) (hQD : Q ≤ R^r.D) :
    R^(1/10:ℝ) ≤ Q ∧ Q ≤ R^(1/2:ℝ) ∧
      (R/Q)^(1/10:ℝ) ≤ P ∧ P ≤ (R/Q)^(1/2:ℝ) := by
  obtain ⟨_,htA,htB,heP⟩ := endpoint_coordinates hR hPA hPB
  obtain ⟨_,huC,huD,heQ⟩ := endpoint_coordinates hR hQC hQD
  have hz := sorted_rpow_admission hR (by linarith [h.three_le_S] : 0 < p.S)
    h.S_le_five (r.lowerP_lt_A.le.trans htA)
    (htB.trans (r.B_lt_C.le.trans huC))
    (by linarith [r.twiceD_lt_one] : 2*(log Q/log R) ≤ 1)
    (by linarith [r.D_twiceB_lt_one] : log Q/log R+2*(log P/log R) ≤ 1)
  simpa only [heP,heQ] using hz

theorem micro_coordinate {N a : ℕ} {R Δ P A B : ℝ}
    (hR : 1 < R) (hΔ : 0 < Δ) (hPA : R^A ≤ P) (hPB : P ≤ R^B)
    (ha : a ∈ primeWindow N (P/Δ) P) :
    A-log Δ/log R ≤ gamma5MassCoordinate R a ∧ gamma5MassCoordinate R a < B := by
  have hp := (rpow_pos_of_pos (by linarith : 0 < R) A).trans_le hPA
  have ha' := mem_primeWindow.mp ha
  have ha0 : (0:ℝ) < a := by exact_mod_cast ha'.1.pos
  have hlo := log_le_log (div_pos hp hΔ) ha'.2.2.1
  rw [log_div hp.ne' hΔ.ne'] at hlo
  have he := endpoint_coordinates hR hPA hPB
  constructor
  · have hdiv := div_le_div_of_nonneg_right hlo (log_pos hR).le
    dsimp [gamma5MassCoordinate]
    rw [sub_div] at hdiv
    linarith [he.2.1]
  · apply (div_lt_iff₀ (log_pos hR)).mpr
    have hh := log_lt_log ha0 (ha'.2.2.2.trans_le hPB)
    simpa only [log_rpow (by linarith : 0 < R)] using hh

theorem micro_source_coordinate {i k N a : ℕ} {δ Δ P A B : ℝ} {V : Fin i → ℝ}
    (hN : 2 ≤ N) (hδ : 0 < δ) (hδhi : δ ≤ 1/10)
    (hb : wuSourceBox k δ N i Δ V) (hR : 1 < gamma5GainScale N δ V) (hΔ : 1 < Δ)
    (hB : B ≤ 1) (hPA : (gamma5GainScale N δ V)^A ≤ P)
    (hPB : P ≤ (gamma5GainScale N δ V)^B)
    {d : ℕ} (hd : d ∈ boxConvolutionSupport (convolutionWuWindows N Δ V))
    (ha : a ∈ primeWindow N (P/Δ) P) :
    A-(((k:ℝ)+1)*log Δ/log (gamma5GainScale N δ V)) ≤
      gamma5MassCoordinate ((N:ℝ)^(1/2-δ)/d) a ∧
      gamma5MassCoordinate ((N:ℝ)^(1/2-δ)/d) a < B := by
  have hm := micro_coordinate hR (by linarith : 0 < Δ) hPA hPB ha
  have hV : ∀ b, 0 < V b := fun b =>
    (rpow_pos_of_pos (by exact_mod_cast (show 0 < N by omega)) _).trans_le (hb.2.2.2.2.1 b)
  have hlev := (reboxing_support_level_bounds (Q := (N:ℝ)^(1/2-δ))
    (rpow_nonneg (Nat.cast_nonneg N) _) (by linarith : 0 < Δ) hV hd).1
  have ha' := mem_primeWindow.mp ha
  have haR : (a:ℝ) ≤ (N:ℝ)^(1/2-δ)/d := by
    apply ((ha'.2.2.2.le.trans hPB).trans ?_).trans hlev
    simpa only [rpow_one, gamma5GainScale] using rpow_le_rpow_of_exponent_le hR.le hB
  have hdri := gamma5Gain_coordinate_drift hN hδ hδhi hb hd ha'.1.one_le haR
  have hik : (i:ℝ) ≤ k := by exact_mod_cast hb.1
  have hmul := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hik (log_pos hΔ).le) (log_pos hR).le
  have he : ((k:ℝ)+1)*log Δ/log (gamma5GainScale N δ V) =
      (k:ℝ)*log Δ/log (gamma5GainScale N δ V)+log Δ/log (gamma5GainScale N δ V) := by ring
  constructor <;> linarith

end Wu2008DoubleSieve.MotherPair

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.MotherPairGainKernel

namespace Wu2008DoubleSieve.MotherPair

open Set Real Filter MeasureTheory

open scoped Classical Topology Interval

theorem gain_endpoint_order {p : SecondFunctionalParameters} (h : AnalyticParameters p)
    (j : Term) :
    (1/5:ℝ) ≤ 1/p.S ∧ 1/p.S ≤ upperP p j ∧ upperP p j ≤ 1/p.kappa3 ∧
    1/p.S ≤ lowerQ p j ∧ lowerQ p j ≤ upperQ p j ∧
    upperQ p j ≤ 1/p.kappa3 ∧ 1/p.kappa3 < 1/2 := by
  obtain ⟨ha, hab, hbc, hce, hef, hf⟩ := parameter_order h
  have he := hef.trans_lt hf
  cases j <;> simp only [upperP, lowerQ, upperQ] <;>
    exact ⟨ha, by linarith, by linarith, by linarith, by linarith, by linarith, he⟩

theorem pairRegion_bounds {p : SecondFunctionalParameters} (h : AnalyticParameters p)
    (j : Term) {t u : ℝ} (hv : PairRegion p j t u) :
    1/p.S ≤ t ∧ t ≤ 1/p.kappa3 ∧ t ≤ u ∧ u ≤ 1/p.kappa3 := by
  obtain ⟨_, _, hbc, hce, _, _⟩ := parameter_order h
  cases j <;> simp only [PairRegion] at hv <;>
    exact ⟨hv.1, by linarith [hv.2.1], by linarith [hv.2.1, hv.2.2.1],
      by linarith [hv.2.2.2]⟩

theorem gain_ratio_mem {p : SecondFunctionalParameters} (h : AnalyticParameters p)
    (j : Term) {t u : ℝ} (hv : (t,u) ∈ gainRegion p j) :
    Hratio p j t u ∈ Icc 1 3 := by
  have hb := pairRegion_bounds h j hv.1
  have hd := legal_domain h.three_le_S h.S_le_five hb.1 hb.2.2.1 hv.2.1 hv.2.2
  cases j <;> simp only [Hratio] <;> first | exact hd.2.2.2.1 | exact hd.2.2.2.2

theorem gain_clip_eq {p : SecondFunctionalParameters} (h : AnalyticParameters p)
    (j : Term) {t u δ : ℝ} (hv : (t,u) ∈ gainRegion p j) :
    gamma5GainH δ (Hratio p j t u) = wuImprovementLimit true δ (Hratio p j t u) := by
  exact congrArg (wuImprovementLimit true δ) (gamma5Gain_clip_eq (gain_ratio_mem h j hv))

theorem gain_region_measurable (p : SecondFunctionalParameters) (j : Term) :
    MeasurableSet (gainRegion p j) := by
  have hpair : MeasurableSet {v : ℝ × ℝ | PairRegion p j v.1 v.2} := by
    have hlo : MeasurableSet {v : ℝ × ℝ | 1 / p.S ≤ v.1} :=
      measurableSet_le measurable_const measurable_fst
    have hfst (x : ℝ) : MeasurableSet {v : ℝ × ℝ | v.1 ≤ x} :=
      measurableSet_le measurable_fst measurable_const
    have hsnd (x : ℝ) : MeasurableSet {v : ℝ × ℝ | v.2 ≤ x} :=
      measurableSet_le measurable_snd measurable_const
    have hlsnd (x : ℝ) : MeasurableSet {v : ℝ × ℝ | x ≤ v.2} :=
      measurableSet_le measurable_const measurable_snd
    have hdiag : MeasurableSet {v : ℝ × ℝ | v.1 ≤ v.2} :=
      measurableSet_le measurable_fst measurable_snd
    cases j
    · exact hlo.inter ((hfst (1 / p.kappa2)).inter (hdiag.inter (hsnd (1 / p.kappa2))))
    · exact hlo.inter ((hfst (1 / p.kappa1)).inter
        ((hlsnd (1 / p.kappa2)).inter (hsnd (1 / p.kappa3))))
    · exact hlo.inter ((hfst (1 / p.kappa1)).inter (hdiag.inter (hsnd (1 / p.kappa1))))
    · exact hlo.inter ((hfst (1 / p.kappa1)).inter
        ((hlsnd (1 / p.kappa1)).inter (hsnd (1 / p.kappa2))))
  exact hpair.inter ((measurableSet_le (measurable_const.mul measurable_snd)
    measurable_const).inter (measurableSet_le
      (measurable_snd.add (measurable_const.mul measurable_fst)) measurable_const))

theorem gain_ratio_measurable (p : SecondFunctionalParameters) (j : Term) :
    Measurable (fun v : ℝ × ℝ => Hratio p j v.1 v.2) := by
  cases j <;> simp only [Hratio] <;> fun_prop

theorem gain_kernel_measurable (p : SecondFunctionalParameters) (j : Term)
    {δ : ℝ} (hδ : 0 < δ) (hδhi : δ < 1/2) : Measurable (gainKernel p j δ) := by
  exact (((gamma5Gain_H_antitone hδ hδhi).measurable.comp (gain_ratio_measurable p j)).div
    (by fun_prop)).ite (gain_region_measurable p j) measurable_const

theorem pair_denominator_bound {p : SecondFunctionalParameters} (h : AnalyticParameters p)
    (j : Term) {t u : ℝ} (hv : PairRegion p j t u) :
    0 < t*u*(1-t-u) ∧ (1/25:ℝ)*(1-2*(1/p.kappa3)) ≤ t*u*(1-t-u) := by
  obtain ⟨ha, _, _, _, _, _, hU⟩ := gain_endpoint_order h j
  obtain ⟨ht, htU, htu, huU⟩ := pairRegion_bounds h j hv
  have ht5 : (1/5:ℝ) ≤ t := ha.trans ht
  have hu5 : (1/5:ℝ) ≤ u := ht5.trans htu
  have hg : 0 < 1-2*(1/p.kappa3) := by linarith
  have hd : 1-2*(1/p.kappa3) ≤ 1-t-u := by linarith
  have hprod : (1/25:ℝ) ≤ t*u := by nlinarith [mul_le_mul ht5 hu5 (by norm_num) (by linarith)]
  exact ⟨mul_pos (by nlinarith) (hg.trans_le hd),
    mul_le_mul hprod hd hg.le (by nlinarith)⟩

theorem gain_kernel_bounds {p : SecondFunctionalParameters} (h : AnalyticParameters p)
    (j : Term) {δ : ℝ} (hδ : 0 < δ) (hδhi : δ < 1/2) (v : ℝ × ℝ) :
    0 ≤ gainKernel p j δ v ∧ gainKernel p j δ v ≤ 25/(1-2*(1/p.kappa3)) := by
  have hg : 0 < 1-2*(1/p.kappa3) := by
    have := (gain_endpoint_order h j).2.2.2.2.2.2
    linarith
  unfold gainKernel
  split_ifs with hv
  · have hd := pair_denominator_bound h j hv.1
    have hh := gamma5Gain_H_bounds hδ hδhi (Hratio p j v.1 v.2)
    refine ⟨div_nonneg hh.1 hd.1.le, ?_⟩
    exact (div_le_div₀ (by norm_num) hh.2 (mul_pos (by norm_num) hg) hd.2).trans_eq
      (by field_simp)
  · exact ⟨le_rfl, by positivity⟩

theorem gain_kernel_support {p : SecondFunctionalParameters} (h : AnalyticParameters p)
    (j : Term) (δ : ℝ) : Function.support (gainKernel p j δ) ⊆
    Icc (1/p.S) (1/p.kappa3) ×ˢ Icc (1/p.S) (1/p.kappa3) := by
  intro v hv
  by_cases hr : v ∈ gainRegion p j
  · obtain ⟨ht, htU, htu, huU⟩ := pairRegion_bounds h j hr.1
    exact ⟨⟨ht,htU⟩,⟨ht.trans htu,huU⟩⟩
  · exact False.elim (hv (by simp [gainKernel, hr]))

theorem gain_kernel_integrable {p : SecondFunctionalParameters} (h : AnalyticParameters p)
    (j : Term) {δ : ℝ} (hδ : 0 < δ) (hδhi : δ < 1/2) :
    Integrable (gainKernel p j δ) := by
  apply (integrableOn_iff_integrable_of_support_subset (gain_kernel_support h j δ)).mp
  apply Measure.integrableOn_of_bounded
    (isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne
    (gain_kernel_measurable p j hδ hδhi).aestronglyMeasurable
  exact Eventually.of_forall (fun v => by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (gain_kernel_bounds h j hδ hδhi v).1]
      using (gain_kernel_bounds h j hδ hδhi v).2)

theorem gain_kernel_eq_literal {p : SecondFunctionalParameters} (h : AnalyticParameters p)
    (j : Term) {δ t u : ℝ} (hv : PairRegion p j t u) :
    gainKernel p j δ (t,u) = gainLiteral p j δ t u := by
  by_cases hl : gamma5GainLegal t u
  · have hh := gain_clip_eq h j (δ := δ) ⟨hv,hl⟩
    simp only [gainKernel, gainRegion, mem_ofPred_eq, hv, hl, and_self, ite_true,
      gainLiteral, hh]
  · simp [gainKernel, gainRegion, gainLiteral, hl]

end Wu2008DoubleSieve.MotherPair

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.MotherPairGainIntegral

namespace Wu2008DoubleSieve.MotherPair

open Set Real Filter MeasureTheory

open scoped Classical Topology Interval

theorem gain_upperP_le_upperQ {p : SecondFunctionalParameters} (h : AnalyticParameters p)
    (j : Term) : upperP p j ≤ upperQ p j := by
  obtain ⟨_, _, hbc, hce, _, _⟩ := parameter_order h
  cases j <;> simp only [upperP,upperQ] <;> linarith

theorem pairRegion_iff {p : SecondFunctionalParameters} (h : AnalyticParameters p)
    (j : Term) (t u : ℝ) : PairRegion p j t u ↔
    t ∈ Icc (1/p.S) (upperP p j) ∧ u ∈ Icc (max (lowerQ p j) t) (upperQ p j) := by
  obtain ⟨_, hab, hbc, _, _, _⟩ := parameter_order h
  cases j <;> simp only [PairRegion,upperP,lowerQ,upperQ,mem_Icc,max_le_iff]
  all_goals
    constructor
    · rintro ⟨ht,htB,huL,huD⟩
      exact ⟨⟨ht,htB⟩,⟨⟨by linarith,by linarith⟩,huD⟩⟩
    · rintro ⟨⟨ht,htB⟩,⟨⟨hCu,htu⟩,huD⟩⟩
      exact ⟨ht,htB,by linarith,huD⟩

theorem gain_start_bounds {p : SecondFunctionalParameters} (h : AnalyticParameters p)
    (j : Term) {t : ℝ} (ht : t ∈ Icc (1/p.S) (upperP p j)) :
    lowerQ p j ≤ min (upperQ p j) (max (lowerQ p j) t) ∧
    t ≤ min (upperQ p j) (max (lowerQ p j) t) ∧
    min (upperQ p j) (max (lowerQ p j) t) ≤ upperQ p j := by
  have hCD := (gain_endpoint_order h j).2.2.2.2.1
  have htD := ht.2.trans (gain_upperP_le_upperQ h j)
  rw [min_eq_right (max_le hCD htD)]
  exact ⟨le_max_left _ _,le_max_right _ _,max_le hCD htD⟩

theorem pairRegion_iff_slice {p : SecondFunctionalParameters} (h : AnalyticParameters p)
    (j : Term) {t : ℝ} (ht : t ∈ Icc (1/p.S) (upperP p j)) (u : ℝ) :
    PairRegion p j t u ↔ u ∈ Icc (min (upperQ p j) (max (lowerQ p j) t)) (upperQ p j) := by
  rw [pairRegion_iff h j, and_iff_right ht,
    min_eq_right (max_le (gain_endpoint_order h j).2.2.2.2.1
      (ht.2.trans (gain_upperP_le_upperQ h j)))]

theorem gain_slice_support {p : SecondFunctionalParameters} (h : AnalyticParameters p)
    (j : Term) (δ t : ℝ) : Function.support (fun u => gainKernel p j δ (t,u)) ⊆
    Icc (min (upperQ p j) (max (lowerQ p j) t)) (upperQ p j) := by
  intro u hu
  by_cases hv : (t,u) ∈ gainRegion p j
  · have hr := (pairRegion_iff h j t u).mp hv.1
    exact ⟨(min_le_right _ _).trans hr.2.1,hr.2.2⟩
  · exact False.elim (hu (by simp [gainKernel,hv]))

theorem gain_inner_eq {p : SecondFunctionalParameters} (h : AnalyticParameters p)
    (j : Term) {δ t : ℝ} (ht : t ∈ Icc (1/p.S) (upperP p j)) :
    (∫ u, gainKernel p j δ (t,u)) =
    ∫ u in (min (upperQ p j) (max (lowerQ p j) t))..(upperQ p j), gainLiteral p j δ t u := by
  rw [truncatedSixthMass_integral_eq_interval (min_le_left _ _)
    (gain_slice_support h j δ t)]
  apply intervalIntegral.integral_congr
  intro u hu
  apply gain_kernel_eq_literal h j
  apply (pairRegion_iff_slice h j ht u).mpr
  simpa only [uIcc_of_le (gain_start_bounds h j ht).2.2] using hu

theorem gain_integral_eq {p : SecondFunctionalParameters} (h : AnalyticParameters p)
    (j : Term) {δ : ℝ} (hδ : 0 < δ) (hδhi : δ < 1/2) :
    gainIntegral p j δ = ∫ v : ℝ × ℝ, gainKernel p j δ v := by
  have hs : Function.support (fun t => ∫ u, gainKernel p j δ (t,u)) ⊆
      Icc (1/p.S) (upperP p j) := by
    intro t ht
    by_contra hn
    apply ht
    change (∫ u, gainKernel p j δ (t,u)) = 0
    have he : (fun u => gainKernel p j δ (t,u)) = 0 := by
      funext u
      have hh : (t,u) ∉ gainRegion p j := fun hv => hn ((pairRegion_iff h j t u).mp hv.1).1
      simp [gainKernel,hh]
    rw [he]
    simp
  rw [show (∫ v : ℝ × ℝ, gainKernel p j δ v) = ∫ t, ∫ u, gainKernel p j δ (t,u) from
    integral_prod _ (gain_kernel_integrable h j hδ hδhi),
    truncatedSixthMass_integral_eq_interval (gain_endpoint_order h j).2.1 hs]
  symm
  apply intervalIntegral.integral_congr
  intro t ht
  exact gain_inner_eq h j (by simpa only [uIcc_of_le (gain_endpoint_order h j).2.1] using ht)

end Wu2008DoubleSieve.MotherPair

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalMotherPairSource

namespace Wu2008DoubleSieve.MotherPair

open Finset Real

open scoped Classical

theorem prefix_pair_carrier (N d p q : ℕ) :
    secondFunctionalMotherPrefixCarrier N d [p,q] =
      sourceSieveCarrier N (d*p*q) (d*N) p := by
  simp [fourthRowMotherPrefixCarrier, mul_assoc]

theorem tuple_pairs (P : Finset ℕ) :
    secondFunctionalMotherTuples P 2 =
      ((P ×ˢ P).filter fun x => x.1 < x.2).image (fun x => [x.1,x.2]) := by
  ext l
  rw [secondFunctionalMother_tuple_mem]
  constructor
  · rintro ⟨hl, hp, hm⟩
    obtain ⟨a,b,rfl⟩ := List.length_eq_two.mp hl
    simp at hp
    exact mem_image.mpr ⟨(a,b), mem_filter.mpr
      ⟨mem_product.mpr ⟨hm a (by simp), hm b (by simp)⟩, hp⟩, rfl⟩
  · rintro hl
    obtain ⟨⟨a,b⟩, hx, rfl⟩ := mem_image.mp hl
    obtain ⟨hx,hab⟩ := mem_filter.mp hx
    obtain ⟨ha,hb⟩ := mem_product.mp hx
    simpa using (show [a,b].length = 2 ∧ [a,b].Pairwise (· < ·) ∧
      ∀ q ∈ [a,b], q ∈ P from ⟨rfl, by simpa using hab, by simpa using And.intro ha hb⟩)

theorem prefix_pair_sum (N d M : ℕ) (a b c e f : ℝ) (v w : ℕ) :
    secondFunctionalMotherPrefixTerm N d M a b c e f [v,w] =
    ∑ p ∈ primeWindow M a f, ∑ q ∈ primeWindow M a f,
      if p < q ∧ secondFunctionalMotherColour b c e p = v ∧
        secondFunctionalMotherColour b c e q = w then
        (sourceSieveCount N (d*p*q) (d*N) p : ℝ) else 0 := by
  unfold secondFunctionalMotherPrefixTerm
  rw [show [v,w].length = 2 from rfl, tuple_pairs,
    sum_image (by
      intro x _ y _ h
      have hh : x.1 = y.1 ∧ x.2 = y.2 := by simpa using h
      exact Prod.ext hh.1 hh.2)]
  simp only [sum_filter, sum_product, List.map_cons, List.map_nil,
    List.cons.injEq, and_true, prefix_pair_carrier, sourceSieveCount]
  apply sum_congr rfl
  intro p _
  apply sum_congr rfl
  intro q _
  split_ifs <;> simp_all

theorem colour_zero (b c e : ℝ) (p : ℕ) :
    secondFunctionalMotherColour b c e p = 0 ↔ (p:ℝ) < b := by
  unfold secondFunctionalMotherColour
  split_ifs <;> simp_all <;> intro h <;> linarith

theorem colour_one (b c e : ℝ) (p : ℕ) :
    secondFunctionalMotherColour b c e p = 1 ↔ b ≤ (p:ℝ) ∧ (p:ℝ) < c := by
  unfold secondFunctionalMotherColour
  split_ifs <;> simp_all <;> intro h <;> linarith

theorem prefix_pair_restrict (N d M : ℕ) (a b c e f : ℝ) (v w : ℕ) :
    secondFunctionalMotherPrefixTerm N d M a b c e f [v,w] =
    ∑ p ∈ (primeWindow M a f).filter (fun p => secondFunctionalMotherColour b c e p = v),
      ∑ q ∈ (primeWindow M a f).filter (fun q => secondFunctionalMotherColour b c e q = w),
        if p < q then (sourceSieveCount N (d*p*q) (d*N) p : ℝ) else 0 := by
  rw [prefix_pair_sum]
  simp only [sum_filter]
  apply sum_congr rfl
  intro p _
  by_cases hp : secondFunctionalMotherColour b c e p = v
  · simp only [hp, ite_true, true_and]
    apply sum_congr rfl
    intro q _
    split_ifs <;> simp_all
  · simp [hp]

theorem colour_zero_window (M : ℕ) {a b c e f : ℝ} (hbf : b ≤ f) :
    (primeWindow M a f).filter (fun p => secondFunctionalMotherColour b c e p = 0) =
      primeWindow M a b := by
  ext p
  simp only [mem_filter, mem_primeWindow, colour_zero]
  constructor
  · tauto
  · rintro ⟨hp,hM,ha,hb⟩
    exact ⟨⟨hp,hM,ha,hb.trans_le hbf⟩,hb⟩

theorem colour_one_window (M : ℕ) {a b c e f : ℝ} (hab : a ≤ b) (hcf : c ≤ f) :
    (primeWindow M a f).filter (fun p => secondFunctionalMotherColour b c e p = 1) =
      primeWindow M b c := by
  ext p
  simp only [mem_filter, mem_primeWindow, colour_one]
  constructor
  · tauto
  · rintro ⟨hp,hM,hb,hc⟩
    exact ⟨⟨hp,hM,hab.trans hb,hc.trans_le hcf⟩,hb,hc⟩

theorem raw_seven (N d M : ℕ) {a b c e f : ℝ} (hbf : b ≤ f) :
    secondFunctionalMotherGamma N d M a b c e f 7 =
      ∑ p ∈ primeWindow M a b, ∑ q ∈ primeWindow M a b,
        if p < q then (sourceSieveCount N (d*p*q) (d*N) p : ℝ) else 0 := by
  simp only [secondFunctionalMotherGamma, secondFunctionalMotherGammaWords,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rw [prefix_pair_restrict, colour_zero_window M hbf]

theorem raw_eight (N d M : ℕ) {a b c e f : ℝ}
    (hab : a ≤ b) (hbf : b ≤ f) (hcf : c ≤ f) :
    secondFunctionalMotherGamma N d M a b c e f 8 =
      ∑ p ∈ primeWindow M a b, ∑ q ∈ primeWindow M b c,
        if p < q then (sourceSieveCount N (d*p*q) (d*N) p : ℝ) else 0 := by
  simp only [secondFunctionalMotherGamma, secondFunctionalMotherGammaWords,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rw [prefix_pair_restrict, colour_zero_window M hbf, colour_one_window M hab hcf]

theorem window_range (N : ℕ) {A B : ℝ} (hB : B ≤ N) :
    primeWindow N A B = (range (N+1)).filter
      (fun p : ℕ => p.Prime ∧ p.Coprime N ∧ A ≤ (p:ℝ) ∧ (p:ℝ) < B) := by
  ext p
  simp only [mem_primeWindow, mem_filter, mem_range]
  constructor
  · intro hp
    have hn : p ≤ N := by exact_mod_cast hp.2.2.2.le.trans hB
    exact ⟨by omega,hp⟩
  · tauto

theorem rect_sum {i : ℕ} (N : ℕ) (δ : ℝ) (W : Fin i → Finset ℕ)
    (A B C D : ℝ) (F : Gamma5ClassicalLabel → ℝ)
    (hB : ∀ d ∈ boxConvolutionSupport W, ((N:ℝ)^(1/2-δ)/d)^B ≤ N)
    (hD : ∀ d ∈ boxConvolutionSupport W, ((N:ℝ)^(1/2-δ)/d)^D ≤ N) :
    (∑ x ∈ rectLabels N δ W A B C D, F x) =
    ∑ d ∈ boxConvolutionSupport W,
      ∑ p ∈ primeWindow N (((N:ℝ)^(1/2-δ)/d)^A) (((N:ℝ)^(1/2-δ)/d)^B),
      ∑ q ∈ primeWindow N (((N:ℝ)^(1/2-δ)/d)^C) (((N:ℝ)^(1/2-δ)/d)^D),
        if p < q then F (d,p,q) else 0 := by
  simp only [rectLabels, sum_filter, sum_product]
  apply sum_congr rfl
  intro d hd
  rw [window_range N (hB d hd), window_range N (hD d hd)]
  simp only [sum_filter]
  apply sum_congr rfl
  intro p _
  by_cases hp : p.Prime ∧ p.Coprime N ∧
      ((N:ℝ)^(1/2-δ)/d)^A ≤ (p:ℝ) ∧ (p:ℝ) < ((N:ℝ)^(1/2-δ)/d)^B
  · rw [ite_eq_left hp]
    apply sum_congr rfl
    intro q _
    split_ifs <;> first | rfl | (exfalso; tauto)
  · rw [ite_eq_right hp]
    apply sum_eq_zero
    intro q _
    split_ifs with h
    · exact False.elim (hp ⟨h.1,h.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1⟩)
    · rfl

theorem cutoff_le_N {i k N : ℕ} {δ Δ x : ℝ} {V : Fin i → ℝ}
    (hN : 2 ≤ N) (hδ : 0 < δ) (hδhi : δ < 1/2)
    (hb : wuSourceBox k δ N i Δ V) (hx : x ≤ 1)
    {d : ℕ} (hd : d ∈ boxConvolutionSupport (convolutionWuWindows N Δ V)) :
    ((N:ℝ)^(1/2-δ)/d)^x ≤ N := by
  have hg := gamma5Mass_support_geometry hN hδ hδhi hb hd
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hg.1
  have hQN : (N:ℝ)^(1/2-δ) ≤ N := by
    simpa only [rpow_one] using rpow_le_rpow_of_exponent_le hN1
      (show 1/2-δ ≤ 1 by linarith)
  have hRN : (N:ℝ)^(1/2-δ)/d ≤ N := by
    apply (div_le_iff₀ (by linarith : (0:ℝ) < d)).mpr
    nlinarith
  have hp : ((N:ℝ)^(1/2-δ)/d)^x ≤ (N:ℝ)^(1/2-δ)/d := by
    simpa only [rpow_one] using rpow_le_rpow_of_exponent_le hg.2.2.1.le hx
  exact hp.trans hRN

theorem termCount_eq_original (P : SecondFunctionalParameters) (hP : AnalyticParameters P)
    (j : Term) {i k N : ℕ} {δ Δ : ℝ} {V : Fin i → ℝ}
    (hN : 2 ≤ N) (hδ : 0 < δ) (hδhi : δ < 1/2)
    (hb : wuSourceBox k δ N i Δ V) :
    termCount P j N δ (convolutionWuWindows N Δ V)
      (termLabels P j N δ (convolutionWuWindows N Δ V)) =
    secondFunctionalMotherGammaSum P N δ (convolutionWuWindows N Δ V) j.index := by
  obtain ⟨_,_,hbc,hce,hef,hf⟩ := parameter_order hP
  have hb1 : 1/P.kappa1 ≤ 1 := by linarith
  have hc1 : 1/P.kappa2 ≤ 1 := by linarith
  have he1 : 1/P.kappa3 ≤ 1 := by linarith
  have hB := fun d hd => cutoff_le_N hN hδ hδhi hb hb1 (d := d) hd
  have hC := fun d hd => cutoff_le_N hN hδ hδhi hb hc1 (d := d) hd
  have hE := fun d hd => cutoff_le_N hN hδ hδhi hb he1 (d := d) hd
  cases j with
  | gammaFive =>
    simp only [termCount, termLabels, fixedCount, Term.index]
    rw [rect_sum N δ _ _ _ _ _ _ hC hC]
    unfold secondFunctionalMotherGammaSum
    apply sum_congr rfl
    intro d _
    rw [secondFunctionalMotherGamma, fourthRowMotherPair, sum_comm]
    simp only [mul_sum, mul_ite, mul_zero, wuLocalCutoff, gamma5ClassicalProduct]
  | gammaSix =>
    simp only [termCount, termLabels, fixedCount, Term.index]
    rw [rect_sum N δ _ _ _ _ _ _ hB hE]
    unfold secondFunctionalMotherGammaSum
    apply sum_congr rfl
    intro d _
    rw [secondFunctionalMotherGamma, fourthRowMotherPair, sum_comm]
    simp only [mul_sum, mul_ite, mul_zero, wuLocalCutoff, gamma5ClassicalProduct]
  | gammaSeven =>
    simp only [termCount, termLabels, Term.index]
    rw [rect_sum N δ _ _ _ _ _ _ hB hB]
    unfold secondFunctionalMotherGammaSum
    apply sum_congr rfl
    intro d hd
    obtain ⟨_,_,_,hbc,hce,hef⟩ := secondFunctionalMother_source_cutoffs P hP.mother
      hN hδ hδhi hb hd
    rw [raw_seven N d N (hbc.trans (hce.trans hef))]
    simp only [mul_sum, mul_ite, mul_zero, wuLocalCutoff, gamma5ClassicalProduct]
  | gammaEight =>
    simp only [termCount, termLabels, Term.index]
    rw [rect_sum N δ _ _ _ _ _ _ hB hC]
    unfold secondFunctionalMotherGammaSum
    apply sum_congr rfl
    intro d hd
    obtain ⟨_,_,hab,hbc,hce,hef⟩ := secondFunctionalMother_source_cutoffs P hP.mother
      hN hδ hδhi hb hd
    rw [raw_eight N d N hab (hbc.trans (hce.trans hef)) (hce.trans hef)]
    simp only [mul_sum, mul_ite, mul_zero, wuLocalCutoff, gamma5ClassicalProduct]

end Wu2008DoubleSieve.MotherPair

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.MotherPairGainAdmission

namespace Wu2008DoubleSieve.MotherPair

open Finset Set Real Filter

open scoped Classical Topology

theorem rectangle_admission (p : SecondFunctionalParameters) (h : AnalyticParameters p)
    (j : Term) (r : GainRectangle p j) (k : ℕ) {δ : ℝ}
    (hδ : 0 < δ) (hδhi : δ ≤ 1/10) :
    ∀ᶠ N : ℕ in atTop, ∀ i : ℕ, ∀ Δ : ℝ, ∀ V : Fin i → ℝ,
      wuSourceBox k δ N i Δ V →
      1 < gamma5GainScale N δ V ∧ ∀ P Q : ℝ,
      (gamma5GainScale N δ V)^r.A ≤ P → P ≤ (gamma5GainScale N δ V)^r.B →
      (gamma5GainScale N δ V)^r.C ≤ Q → Q ≤ (gamma5GainScale N δ V)^r.D →
      gamma5GainCell N Δ P Q (convolutionWuWindows N Δ V) ⊆
        termLabels p j N δ (convolutionWuWindows N Δ V) ∧
      ∀ x ∈ gamma5GainCell N Δ P Q (convolutionWuWindows N Δ V),
        Hratio p j (gamma5MassCoordinate ((N:ℝ)^(1/2-δ)/x.1) x.2.1)
          (gamma5MassCoordinate ((N:ℝ)^(1/2-δ)/x.1) x.2.2) ≤ r.sample := by
  obtain ⟨e,he,hratio⟩ := ratio_margin p h j r
  let ε := min e (min (r.A-1/p.S) (min (r.C-lowerQ p j) (r.C-r.B)))
  have hε : 0 < ε := lt_min he (lt_min (sub_pos.mpr r.lowerP_lt_A)
    (lt_min (sub_pos.mpr r.lowerQ_lt_C) (sub_pos.mpr r.B_lt_C)))
  have hεe : ε ≤ e := min_le_left _ _
  have hεA : ε ≤ r.A-1/p.S := (min_le_right _ _).trans (min_le_left _ _)
  have hεC : ε ≤ r.C-lowerQ p j :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hεgap : ε ≤ r.C-r.B :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hD : r.D ≤ 1 := by linarith [r.twiceD_lt_one]
  have hB : r.B ≤ 1 := by linarith [r.B_lt_C,r.C_lt_D]
  filter_upwards [gamma5Gain_mesh_eventually k hδ hδhi hε,
    eventually_ge_atTop (2:ℕ)] with N hm hN
  intro i Δ V hb
  obtain ⟨hΔ,hR,hmesh⟩ := hm i Δ V hb
  refine ⟨hR,?_⟩
  intro P Q hPA hPB hQC hQD
  have point (x : Gamma5ClassicalLabel)
      (hx : x ∈ gamma5GainCell N Δ P Q (convolutionWuWindows N Δ V)) :
      x ∈ termLabels p j N δ (convolutionWuWindows N Δ V) ∧
      Hratio p j (gamma5MassCoordinate ((N:ℝ)^(1/2-δ)/x.1) x.2.1)
        (gamma5MassCoordinate ((N:ℝ)^(1/2-δ)/x.1) x.2.2) ≤ r.sample := by
    obtain ⟨hd,hpq⟩ := mem_product.mp hx
    obtain ⟨hp,hq⟩ := mem_product.mp hpq
    have hpc := micro_source_coordinate hN hδ hδhi hb hR hΔ hB hPA hPB hd hp
    have hqc := micro_source_coordinate hN hδ hδhi hb hR hΔ hD hQC hQD hd hq
    have hp' := mem_primeWindow.mp hp
    have hq' := mem_primeWindow.mp hq
    have hRd := (gamma5Mass_support_geometry hN hδ (by linarith) hb hd).2.2.1
    have hpa : 1/p.S ≤ gamma5MassCoordinate ((N:ℝ)^(1/2-δ)/x.1) x.2.1 := by
      linarith [hpc.1]
    have hqa : lowerQ p j ≤ gamma5MassCoordinate ((N:ℝ)^(1/2-δ)/x.1) x.2.2 := by
      linarith [hqc.1]
    have hpw := mem_primeWindow.mp (gamma5Gain_coordinate_window hRd hp'.1 hp'.2.1 hpa hpc.2)
    have hqw := mem_primeWindow.mp (gamma5Gain_coordinate_window hRd hq'.1 hq'.2.1 hqa hqc.2)
    have hpN : x.2.1 < N+1 := by
      have hz := cutoff_le_N hN hδ (by linarith) hb hB hd
      have hh : (x.2.1:ℝ) ≤ N := hpw.2.2.2.le.trans hz
      have hn : x.2.1 ≤ N := by exact_mod_cast hh
      omega
    have hqN : x.2.2 < N+1 := by
      have hz := cutoff_le_N hN hδ (by linarith) hb hD hd
      have hh : (x.2.2:ℝ) ≤ N := hqw.2.2.2.le.trans hz
      have hn : x.2.2 ≤ N := by exact_mod_cast hh
      omega
    have hpq' : x.2.1 < x.2.2 := by
      by_contra hn
      have hn' : (x.2.2:ℝ) ≤ x.2.1 := by exact_mod_cast (not_lt.mp hn)
      have hl := div_le_div_of_nonneg_right
        (log_le_log (by exact_mod_cast hq'.1.pos) hn') (log_pos hRd).le
      change gamma5MassCoordinate ((N:ℝ)^(1/2-δ)/x.1) x.2.2 ≤
        gamma5MassCoordinate ((N:ℝ)^(1/2-δ)/x.1) x.2.1 at hl
      linarith [hpc.2,hqc.1]
    constructor
    · rw [termLabels_eq_rect]
      apply mem_filter.mpr
      refine ⟨mem_product.mpr ⟨hd,mem_product.mpr ⟨mem_range.mpr hpN,mem_range.mpr hqN⟩⟩,
        hp'.1,hq'.1,hp'.2.1,hq'.2.1,hpw.2.2.1,?_,hqw.2.2.1,?_,hpq'⟩
      · exact hpw.2.2.2.trans_le (rpow_le_rpow_of_exponent_le hRd.le r.B_lt_upperP.le)
      · exact hqw.2.2.2.trans_le (rpow_le_rpow_of_exponent_le hRd.le r.D_lt_upperQ.le)
    · apply hratio
      · linarith [hpc.1]
      · linarith [hqc.1]
  exact ⟨fun x hx => (point x hx).1, fun x hx => (point x hx).2⟩

end Wu2008DoubleSieve.MotherPair

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.MotherPairGainCell

namespace Wu2008DoubleSieve.MotherPair

open Finset Set Real Filter

open scoped Classical Topology

theorem rectangle_cell_upper (p : SecondFunctionalParameters) (h : AnalyticParameters p)
    (j : Term) (r : GainRectangle p j) (k : ℕ) {δ η : ℝ}
    (hδ : 0 < δ) (hδhi : δ ≤ 1/10) (hη : 0 < η) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      ∀ i : ℕ, ∀ Δ : ℝ, ∀ V : Fin i → ℝ,
      wuSourceBox k δ N i Δ V → ∀ P Q : ℝ,
      ((N:ℝ)^(1/2-δ)/(∏ a, V a))^r.A ≤ P →
      P ≤ ((N:ℝ)^(1/2-δ)/(∏ a, V a))^r.B →
      ((N:ℝ)^(1/2-δ)/(∏ a, V a))^r.C ≤ Q →
      Q ≤ ((N:ℝ)^(1/2-δ)/(∏ a, V a))^r.D →
      gamma5GainCell N Δ P Q (convolutionWuWindows N Δ V) ⊆
        termLabels p j N δ (convolutionWuWindows N Δ V) ∧
      termCount p j N δ (convolutionWuWindows N Δ V)
        (gamma5GainCell N Δ P Q (convolutionWuWindows N Δ V)) ≤
      (1-wuImprovementLimit true δ r.sample+η)*gamma5ClassicalMainMass N δ
        (convolutionWuWindows N Δ V) (gamma5GainCell N Δ P Q (convolutionWuWindows N Δ V)) := by
  obtain ⟨T,hT4,hT⟩ := gain_grid_comparison p h j k hδ hδhi hη r.sample
    ⟨r.sample_lower.le,r.sample_upper.le⟩
  obtain ⟨Tg,hTg⟩ := eventually_atTop.mp (rectangle_admission p h j r k hδ hδhi)
  refine ⟨max T Tg,hT4.trans (le_max_left _ _),?_⟩
  intro N hN he i Δ V hb P Q hPA hPB hQC hQD
  have hg := hTg N ((le_max_right _ _).trans hN) i Δ V hb
  obtain ⟨hsub,hRatio⟩ := hg.2 P Q hPA hPB hQC hQD
  have hslots := rectangle_sorted_slots p h j r hg.1 hPA hPB hQC hQD
  have heq : gamma5GainScale N δ V/Q = (N:ℝ)^(1/2-δ)/((∏ a, V a)*Q) := by
    unfold gamma5GainScale
    ring
  rw [heq] at hslots
  exact ⟨hsub,hT N ((le_max_left _ _).trans hN) he i Δ P Q V hb
    hslots.1 hslots.2.1 hslots.2.2.1 hslots.2.2.2 hsub hRatio⟩

end Wu2008DoubleSieve.MotherPair

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.MotherPairGainPacking

namespace Wu2008DoubleSieve.MotherPair

open Finset Set Real Filter

open scoped Classical Topology

noncomputable def packing {i : ℕ} (N : ℕ) (δ Δ : ℝ) (V : Fin i → ℝ)
    {p : SecondFunctionalParameters} {j : Term} (r : GainRectangle p j) : Finset Gamma5ClassicalLabel :=
  boxConvolutionSupport (convolutionWuWindows N Δ V) ×ˢ
    (primeWindow N ((gamma5GainScale N δ V) ^ r.A)
      ((gamma5GainScale N δ V) ^ gamma5GainTerminal (gamma5GainScale N δ V) Δ r.A r.B) ×ˢ
    primeWindow N ((gamma5GainScale N δ V) ^ r.C)
      ((gamma5GainScale N δ V) ^ gamma5GainTerminal (gamma5GainScale N δ V) Δ r.C r.D))

theorem packing_sum {i N : ℕ} {δ Δ : ℝ} {V : Fin i → ℝ}
    (hR : 1 < gamma5GainScale N δ V) (hΔ : 1 < Δ) {p : SecondFunctionalParameters} {j : Term} (r : GainRectangle p j)
    (f : Gamma5ClassicalLabel → ℝ) :
    (∑ x ∈ packing N δ Δ V r, f x) =
      ∑ j ∈ range (gamma5GainSize (gamma5GainScale N δ V) Δ r.A r.B),
        ∑ l ∈ range (gamma5GainSize (gamma5GainScale N δ V) Δ r.C r.D),
          ∑ x ∈ gamma5GainCell N Δ
            (gamma5GainEnd (gamma5GainScale N δ V) Δ r.A j)
            (gamma5GainEnd (gamma5GainScale N δ V) Δ r.C l)
            (convolutionWuWindows N Δ V), f x := by
  unfold packing gamma5GainCell
  simp_rw [sum_product]
  simp_rw [gamma5Gain_grid_sum hR hΔ]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  trans ∑ d ∈ boxConvolutionSupport (convolutionWuWindows N Δ V),
    ∑ l ∈ range (gamma5GainSize (gamma5GainScale N δ V) Δ r.C r.D),
      ∑ p ∈ primeWindow N (gamma5GainEnd (gamma5GainScale N δ V) Δ r.A j / Δ)
        (gamma5GainEnd (gamma5GainScale N δ V) Δ r.A j),
        ∑ q ∈ primeWindow N (gamma5GainEnd (gamma5GainScale N δ V) Δ r.C l / Δ)
          (gamma5GainEnd (gamma5GainScale N δ V) Δ r.C l), f (d, p, q)
  · apply sum_congr rfl
    intro d _
    exact sum_comm
  · exact sum_comm

theorem packing_subset_of_cells {i N : ℕ} {δ Δ : ℝ} {V : Fin i → ℝ}
    {p : SecondFunctionalParameters} {j : Term} (r : GainRectangle p j)
    (hR : 1 < gamma5GainScale N δ V) (hΔ : 1 < Δ)
    {X : Finset Gamma5ClassicalLabel}
    (hc : ∀ a ∈ range (gamma5GainSize (gamma5GainScale N δ V) Δ r.A r.B),
      ∀ b ∈ range (gamma5GainSize (gamma5GainScale N δ V) Δ r.C r.D),
      gamma5GainCell N Δ (gamma5GainEnd (gamma5GainScale N δ V) Δ r.A a)
        (gamma5GainEnd (gamma5GainScale N δ V) Δ r.C b)
        (convolutionWuWindows N Δ V) ⊆ X) : packing N δ Δ V r ⊆ X := by
  intro x hx
  by_contra hn
  have hz : (∑ y ∈ packing N δ Δ V r, if y = x then (1 : ℝ) else 0) = 0 := by
    rw [packing_sum hR hΔ]
    apply sum_eq_zero
    intro a ha
    apply sum_eq_zero
    intro b hb
    apply sum_eq_zero
    intro y hy
    have hyx : y ≠ x := by
      intro he
      subst y
      exact hn (hc a ha b hb hy)
    simp only [ite_eq_right hyx]
  simp [hx] at hz

theorem packing_actual (p : SecondFunctionalParameters) (h : AnalyticParameters p)
    (j : Term) (r : GainRectangle p j) (k : ℕ) {δ η : ℝ}
    (hδ : 0 < δ) (hδhi : δ ≤ 1/10) (hη : 0 < η) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      ∀ i : ℕ, ∀ Δ : ℝ, ∀ V : Fin i → ℝ, wuSourceBox k δ N i Δ V →
      packing N δ Δ V r ⊆ termLabels p j N δ (convolutionWuWindows N Δ V) ∧
      termCount p j N δ (convolutionWuWindows N Δ V) (packing N δ Δ V r) ≤
        (1-wuImprovementLimit true δ r.sample+η)*gamma5ClassicalMainMass N δ
          (convolutionWuWindows N Δ V) (packing N δ Δ V r) := by
  obtain ⟨TC,hTC,hc⟩ := rectangle_cell_upper p h j r k hδ hδhi hη
  obtain ⟨TG,hg⟩ := eventually_atTop.mp (gamma5Gain_mesh_eventually k hδ hδhi (by norm_num : (0:ℝ)<1))
  refine ⟨max TC TG,hTC.trans (le_max_left _ _),?_⟩
  intro N hN he i Δ V hb
  obtain ⟨hΔ,hR,_⟩ := hg N ((le_max_right _ _).trans hN) i Δ V hb
  have cell (a : ℕ) (ha : a ∈ range (gamma5GainSize (gamma5GainScale N δ V) Δ r.A r.B))
      (b : ℕ) (hb' : b ∈ range (gamma5GainSize (gamma5GainScale N δ V) Δ r.C r.D)) := by
    have hp := gamma5Gain_point_bounds hR hΔ r.A_lt_B.le (mem_range.mp ha)
    have hq := gamma5Gain_point_bounds hR hΔ r.C_lt_D.le (mem_range.mp hb')
    have hpm := (gamma5Gain_point_strictMono hR hΔ r.A).monotone (Nat.le_succ a)
    have hqm := (gamma5Gain_point_strictMono hR hΔ r.C).monotone (Nat.le_succ b)
    exact hc N ((le_max_left _ _).trans hN) he i Δ V hb
      (gamma5GainEnd (gamma5GainScale N δ V) Δ r.A a)
      (gamma5GainEnd (gamma5GainScale N δ V) Δ r.C b)
      (rpow_le_rpow_of_exponent_le hR.le (hp.1.trans hpm))
      (rpow_le_rpow_of_exponent_le hR.le hp.2)
      (rpow_le_rpow_of_exponent_le hR.le (hq.1.trans hqm))
      (rpow_le_rpow_of_exponent_le hR.le hq.2)
  refine ⟨packing_subset_of_cells r hR hΔ (fun a ha b hb' => (cell a ha b hb').1),?_⟩
  cases j <;>
    simp only [termCount, fixedCount, gamma5ClassicalMainMass] at cell ⊢ <;>
    rw [packing_sum hR hΔ, packing_sum hR hΔ] <;>
    simp only [mul_sum] <;>
    apply sum_le_sum <;> intro a ha <;>
    apply sum_le_sum <;> intro b hb' <;>
    simpa only [mul_sum] using (cell a ha b hb').2

theorem packing_coarse {i N : ℕ} {δ Δ : ℝ} {V : Fin i → ℝ}
    {p : SecondFunctionalParameters} {j : Term} (r : GainRectangle p j)
    (hR : 1 < gamma5GainScale N δ V) (hΔ : 1 < Δ) :
    packing N δ Δ V r ⊆ boxConvolutionSupport (convolutionWuWindows N Δ V) ×ˢ
      (primeWindow N ((gamma5GainScale N δ V)^r.A) ((gamma5GainScale N δ V)^r.B) ×ˢ
       primeWindow N ((gamma5GainScale N δ V)^r.C) ((gamma5GainScale N δ V)^r.D)) := by
  intro x hx
  obtain ⟨hd,hpq⟩ := mem_product.mp hx
  obtain ⟨hp,hq⟩ := mem_product.mp hpq
  exact mem_product.mpr ⟨hd,mem_product.mpr ⟨
    gamma5Gain_window_mono N le_rfl (rpow_le_rpow_of_exponent_le hR.le
      (gamma5Gain_terminal_bounds hR hΔ r.A_lt_B.le).2.1) hp,
    gamma5Gain_window_mono N le_rfl (rpow_le_rpow_of_exponent_le hR.le
      (gamma5Gain_terminal_bounds hR hΔ r.C_lt_D.le).2.1) hq⟩⟩

theorem packing_coordinates {i N : ℕ} {δ Δ : ℝ} {V : Fin i → ℝ}
    {p : SecondFunctionalParameters} {j : Term} (r : GainRectangle p j)
    (hR : 1 < gamma5GainScale N δ V) (hΔ : 1 < Δ)
    {x : Gamma5ClassicalLabel} (hx : x ∈ packing N δ Δ V r) :
    (gamma5MassCoordinate (gamma5GainScale N δ V) x.2.1,
      gamma5MassCoordinate (gamma5GainScale N δ V) x.2.2) ∈
      Set.Ico r.A r.B ×ˢ Set.Ico r.C r.D := by
  obtain ⟨_,hpq⟩ := mem_product.mp (packing_coarse r hR hΔ hx)
  obtain ⟨hp,hq⟩ := mem_product.mp hpq
  have coord {a : ℕ} {A B : ℝ}
      (ha : a ∈ primeWindow N ((gamma5GainScale N δ V)^A) ((gamma5GainScale N δ V)^B)) :
      gamma5MassCoordinate (gamma5GainScale N δ V) a ∈ Set.Ico A B := by
    obtain ⟨hp,_,hl,hu⟩ := mem_primeWindow.mp ha
    have hpos : (0:ℝ)<a := by exact_mod_cast hp.pos
    have hR0 : 0<gamma5GainScale N δ V := by linarith
    constructor
    · apply (le_div_iff₀ (log_pos hR)).mpr
      simpa only [log_rpow hR0] using log_le_log (rpow_pos_of_pos hR0 A) hl
    · apply (div_lt_iff₀ (log_pos hR)).mpr
      simpa only [log_rpow hR0] using log_lt_log hpos hu
  exact ⟨coord hp,coord hq⟩

theorem packing_disjoint {i N : ℕ} {δ Δ : ℝ} {V : Fin i → ℝ}
    {p : SecondFunctionalParameters} {j : Term} {r s : GainRectangle p j}
    (hR : 1 < gamma5GainScale N δ V) (hΔ : 1 < Δ)
    (hrs : Disjoint (Set.Ico r.A r.B ×ˢ Set.Ico r.C r.D)
      (Set.Ico s.A s.B ×ˢ Set.Ico s.C s.D)) :
    Disjoint (packing N δ Δ V r) (packing N δ Δ V s) := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  exact Set.disjoint_left.mp hrs (packing_coordinates r hR hΔ hx)
    (packing_coordinates s hR hΔ hy)

theorem packing_admission (p : SecondFunctionalParameters) (h : AnalyticParameters p)
    (j : Term) (r : GainRectangle p j) (k : ℕ) {δ : ℝ}
    (hδ : 0 < δ) (hδhi : δ ≤ 1/10) :
    ∀ᶠ N : ℕ in atTop, ∀ i : ℕ, ∀ Δ : ℝ, ∀ V : Fin i → ℝ,
      wuSourceBox k δ N i Δ V →
      packing N δ Δ V r ⊆ termLabels p j N δ (convolutionWuWindows N Δ V) := by
  filter_upwards [rectangle_admission p h j r k hδ hδhi,
    gamma5Gain_mesh_eventually k hδ hδhi (by norm_num : (0:ℝ)<1)] with N ha hm
  intro i Δ V hb
  obtain ⟨hΔ,hR,_⟩ := hm i Δ V hb
  apply packing_subset_of_cells r hR hΔ
  intro a ha' b hb'
  have hp := gamma5Gain_point_bounds hR hΔ r.A_lt_B.le (mem_range.mp ha')
  have hq := gamma5Gain_point_bounds hR hΔ r.C_lt_D.le (mem_range.mp hb')
  have hpm := (gamma5Gain_point_strictMono hR hΔ r.A).monotone (Nat.le_succ a)
  have hqm := (gamma5Gain_point_strictMono hR hΔ r.C).monotone (Nat.le_succ b)
  exact ((ha i Δ V hb).2 _ _
    (rpow_le_rpow_of_exponent_le hR.le (hp.1.trans hpm))
    (rpow_le_rpow_of_exponent_le hR.le hp.2)
    (rpow_le_rpow_of_exponent_le hR.le (hq.1.trans hqm))
    (rpow_le_rpow_of_exponent_le hR.le hq.2)).1

end Wu2008DoubleSieve.MotherPair

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.MotherPairGainSmooth

namespace Wu2008DoubleSieve.MotherPair

open Set Real Filter MeasureTheory

open scoped Classical Topology Interval

noncomputable def gainSmooth (p : SecondFunctionalParameters) (v : ℝ × ℝ) : ℝ :=
  1 / (max (1/p.S) v.1 * max (1/p.S) v.2 *
    max (1-2*(1/p.kappa3)) (1-v.1-v.2))

theorem gain_smooth_den_pos {p : SecondFunctionalParameters} (h : AnalyticParameters p)
    (v : ℝ × ℝ) : 0 < max (1/p.S) v.1 * max (1/p.S) v.2 *
    max (1-2*(1/p.kappa3)) (1-v.1-v.2) := by
  have he := gain_endpoint_order h .gammaFive
  have ha : 0 < 1/p.S := by linarith [he.1]
  have hg : 0 < 1-2*(1/p.kappa3) := by linarith [he.2.2.2.2.2.2]
  exact mul_pos (mul_pos (ha.trans_le (le_max_left _ _))
    (ha.trans_le (le_max_left _ _))) (hg.trans_le (le_max_left _ _))

theorem gain_smooth_continuous {p : SecondFunctionalParameters} (h : AnalyticParameters p) :
    Continuous (gainSmooth p) := by
  have hx : Continuous (fun v : ℝ × ℝ => max (1/p.S) v.1) :=
    continuous_const.max continuous_fst
  have hy : Continuous (fun v : ℝ × ℝ => max (1/p.S) v.2) :=
    continuous_const.max continuous_snd
  have hz : Continuous (fun v : ℝ × ℝ => max (1-2*(1/p.kappa3)) (1-v.1-v.2)) :=
    continuous_const.max ((continuous_const.sub continuous_fst).sub continuous_snd)
  exact continuous_const.div ((hx.mul hy).mul hz) (fun v => (gain_smooth_den_pos h v).ne')

theorem gain_smooth_bounds {p : SecondFunctionalParameters} (h : AnalyticParameters p)
    (v : ℝ × ℝ) : 0 ≤ gainSmooth p v ∧ gainSmooth p v ≤ 25/(1-2*(1/p.kappa3)) := by
  have he := gain_endpoint_order h .gammaFive
  have hx : (1/5:ℝ) ≤ max (1/p.S) v.1 := he.1.trans (le_max_left _ _)
  have hy : (1/5:ℝ) ≤ max (1/p.S) v.2 := he.1.trans (le_max_left _ _)
  have hg : 0 < 1-2*(1/p.kappa3) := by linarith [he.2.2.2.2.2.2]
  have hp : (1/25:ℝ) ≤ max (1/p.S) v.1 * max (1/p.S) v.2 := by
    nlinarith [mul_le_mul hx hy (by norm_num) (by linarith)]
  have hd := mul_le_mul hp (le_max_left (1-2*(1/p.kappa3)) (1-v.1-v.2))
    hg.le (by positivity : 0 ≤ max (1/p.S) v.1 * max (1/p.S) v.2)
  refine ⟨(one_div_pos.mpr (gain_smooth_den_pos h v)).le, ?_⟩
  exact (one_div_le_one_div_of_le (mul_pos (by norm_num) hg) hd).trans_eq (by field_simp)

theorem gain_smooth_eq {p : SecondFunctionalParameters} {t u : ℝ}
    (ht : t ∈ Icc (1/p.S) (1/p.kappa3)) (hu : u ∈ Icc (1/p.S) (1/p.kappa3)) :
    gainSmooth p (t,u) = 1/(t*u*(1-t-u)) := by
  simp only [gainSmooth, max_eq_right ht.1, max_eq_right hu.1,
    max_eq_right (show 1-2*(1/p.kappa3) ≤ 1-t-u by linarith [ht.2,hu.2])]

theorem gain_smooth_rectangle {p : SecondFunctionalParameters} (h : AnalyticParameters p)
    {j : Term} (r : GainRectangle p j) :
    (∫ t in r.A..r.B, ∫ u in r.C..r.D, gainSmooth p (t,u)) =
      rectIntegral r.A r.B r.C r.D := by
  unfold rectIntegral
  apply intervalIntegral.integral_congr
  intro t ht
  have ht' : t ∈ Icc r.A r.B := by simpa only [uIcc_of_le r.A_lt_B.le] using ht
  dsimp only
  rw [max_eq_left (ht'.2.trans r.B_lt_C.le), min_eq_right r.C_lt_D.le]
  apply intervalIntegral.integral_congr
  intro u hu
  have hu' : u ∈ Icc r.C r.D := by simpa only [uIcc_of_le r.C_lt_D.le] using hu
  have he := gain_endpoint_order h j
  exact gain_smooth_eq
    ⟨r.lowerP_lt_A.le.trans ht'.1,ht'.2.trans (r.B_lt_upperP.le.trans he.2.2.1)⟩
    ⟨he.2.2.2.1.trans (r.lowerQ_lt_C.le.trans hu'.1),
      hu'.2.trans (r.D_lt_upperQ.le.trans he.2.2.2.2.2.1)⟩

theorem gain_smooth_indicator {p : SecondFunctionalParameters} (h : AnalyticParameters p)
    {j : Term} (r : GainRectangle p j) :
    (∫ v : ℝ × ℝ, (Ico r.A r.B ×ˢ Ico r.C r.D).indicator (gainSmooth p) v) =
      rectIntegral r.A r.B r.C r.D := by
  have hi : IntegrableOn (gainSmooth p) (Ico r.A r.B ×ˢ Ico r.C r.D) :=
    ((gain_smooth_continuous h).continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ico_subset_Icc_self Ico_subset_Icc_self)
  rw [integral_indicator (measurableSet_Ico.prod measurableSet_Ico)]
  rw [show (∫ v in Ico r.A r.B ×ˢ Ico r.C r.D, gainSmooth p v) =
      ∫ t in Ico r.A r.B, ∫ u in Ico r.C r.D, gainSmooth p (t,u) from setIntegral_prod _ hi]
  simp_rw [integral_Ico_eq_integral_Ioc]
  simp_rw [← intervalIntegral.integral_of_le r.C_lt_D.le]
  rw [← intervalIntegral.integral_of_le r.A_lt_B.le]
  exact gain_smooth_rectangle h r

end Wu2008DoubleSieve.MotherPair

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.MotherPairGainRegularity

namespace Wu2008DoubleSieve.MotherPair

open Set Real Filter MeasureTheory

open scoped Classical Topology

theorem gain_ratio_continuousAt (p : SecondFunctionalParameters) (j : Term)
    {v : ℝ × ℝ} (hv : v.1 ≠ 0) :
    ContinuousAt (fun v : ℝ × ℝ => Hratio p j v.1 v.2) v := by
  cases j <;> unfold Hratio <;> fun_prop

theorem gain_ratio_ne_ae {p : SecondFunctionalParameters} (h : AnalyticParameters p)
    (j : Term) (c : ℝ) : ∀ᵐ v : ℝ × ℝ, Hratio p j v.1 v.2 ≠ c := by
  have hS : p.S ≠ 0 := ne_of_gt (by linarith [h.three_le_S])
  have hf : ∀ᵐ v : ℝ × ℝ, p.S*(1-v.1-v.2) ≠ c := by
    filter_upwards [gamma5Gain_affine_ne_ae (-p.S) (-p.S) (c-p.S) (neg_ne_zero.mpr hS)]
      with v hv
    intro he
    apply hv
    linarith
  cases j with
  | gammaFive => exact hf
  | gammaSix => exact hf
  | gammaSeven => exact gamma78Gain_ratio_ne_ae c
  | gammaEight => exact gamma78Gain_ratio_ne_ae c

theorem gain_H_pullback_ae {p : SecondFunctionalParameters} (h : AnalyticParameters p)
    (j : Term) {δ : ℝ} (hδ : 0 < δ) (hδhi : δ < 1/2) :
    ∀ᵐ v : ℝ × ℝ, ContinuousAt (gamma5GainH δ) (Hratio p j v.1 v.2) := by
  have hf : ∀ᵐ v : ℝ × ℝ, ContinuousAt (gamma5GainH δ) (p.S*(1-v.1-v.2)) := by
    have hm : Monotone (fun s => -gamma5GainH δ s) := (gamma5Gain_H_antitone hδ hδhi).neg
    have hh := truncatedSixthMass_monotone_affine_ae hm 1 (1/p.S)
      (one_div_ne_zero (ne_of_gt (by linarith [h.three_le_S])))
    filter_upwards [hh] with v hv
    have he : (1-v.1-v.2)/(1/p.S) = p.S*(1-v.1-v.2) := by
      simp only [div_eq_mul_inv,one_mul,inv_inv]
      ring
    rw [he] at hv
    have hn := hv.neg
    have heq : (-(fun s => -gamma5GainH δ s)) = gamma5GainH δ := by
      funext s
      exact neg_neg _
    rwa [heq] at hn
  cases j with
  | gammaFive => exact hf
  | gammaSix => exact hf
  | gammaSeven => exact gamma78Gain_H_pullback_ae hδ hδhi
  | gammaEight => exact gamma78Gain_H_pullback_ae hδ hδhi

theorem gain_strict_ae {p : SecondFunctionalParameters} (h : AnalyticParameters p) (j : Term) :
    ∀ᵐ v : ℝ × ℝ, v ∈ gainRegion p j →
      1/p.S < v.1 ∧ v.1 < upperP p j ∧ lowerQ p j < v.2 ∧ v.2 < upperQ p j ∧
      v.1 < v.2 ∧ 2*v.2 < 1 ∧ v.2+2*v.1 < 1 ∧
      1 < Hratio p j v.1 v.2 ∧ Hratio p j v.1 v.2 < 3 := by
  filter_upwards [gamma5Gain_vertical_ne_ae (1/p.S),
    gamma5Gain_vertical_ne_ae (upperP p j),
    gamma5Gain_affine_ne_ae 0 1 (lowerQ p j) (by norm_num),
    gamma5Gain_affine_ne_ae 0 1 (upperQ p j) (by norm_num),
    gamma5Gain_affine_ne_ae 1 (-1) 0 (by norm_num),
    gamma5Gain_affine_ne_ae 0 2 1 (by norm_num),
    gamma5Gain_affine_ne_ae 2 1 1 (by norm_num),
    gain_ratio_ne_ae h j 1, gain_ratio_ne_ae h j 3] with v ha hb hc hd he hf hg hi hk
  intro hv
  have hr := (pairRegion_iff h j v.1 v.2).mp hv.1
  have hratio := gain_ratio_mem h j hv
  simp only [zero_mul,one_mul,zero_add] at hc hd hf hg
  refine ⟨lt_of_le_of_ne hr.1.1 ha.symm,lt_of_le_of_ne hr.1.2 hb,
    lt_of_le_of_ne ((le_max_left _ _).trans hr.2.1) hc.symm,
    lt_of_le_of_ne hr.2.2 hd, ?_,lt_of_le_of_ne hv.2.1 hf, ?_,
    lt_of_le_of_ne hratio.1 hi.symm,lt_of_le_of_ne hratio.2 hk⟩
  · have hle := (le_max_right _ _).trans hr.2.1
    apply lt_of_le_of_ne hle
    intro heq
    apply he
    rw [heq]
    ring
  · apply lt_of_le_of_ne hv.2.2
    intro heq
    exact hg (by linarith)

end Wu2008DoubleSieve.MotherPair

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.MotherPairGainApproximation

namespace Wu2008DoubleSieve.MotherPair

open Finset Set Real Filter MeasureTheory

open scoped Classical Topology

noncomputable def gridSample (p : SecondFunctionalParameters) (j : Term)
    (n : ℕ) (i : ℕ × ℕ) : ℝ :=
  Hratio p j (truncatedSixthClosureLo n i.1) (truncatedSixthClosureLo n i.2) +
    1 / (n + 1 : ℕ)

noncomputable def gridInner (p : SecondFunctionalParameters) (j : Term) (n : ℕ) :
    Finset (ℕ × ℕ) :=
  (truncatedSixthClosureCells n).filter (fun i =>
    1/p.S < truncatedSixthClosureLo n i.1 ∧
    truncatedSixthClosureHi n i.1 < truncatedSixthClosureLo n i.2 ∧
    truncatedSixthClosureHi n i.1 < upperP p j ∧
    lowerQ p j < truncatedSixthClosureLo n i.2 ∧
    truncatedSixthClosureHi n i.2 < upperQ p j ∧
    2*truncatedSixthClosureHi n i.2 < 1 ∧
    truncatedSixthClosureHi n i.2 + 2*truncatedSixthClosureHi n i.1 < 1 ∧
    1 < gridSample p j n i ∧ gridSample p j n i < 3)

noncomputable def gridRectangle (p : SecondFunctionalParameters) (j : Term)
    (n : ℕ) (i : {i // i ∈ gridInner p j n}) : GainRectangle p j where
  A := truncatedSixthClosureLo n i.val.1
  B := truncatedSixthClosureHi n i.val.1
  C := truncatedSixthClosureLo n i.val.2
  D := truncatedSixthClosureHi n i.val.2
  sample := gridSample p j n i.val
  lowerP_lt_A := (mem_filter.mp i.property).2.1
  A_lt_B := truncatedSixthClosure_lo_lt_hi _ _
  B_lt_C := (mem_filter.mp i.property).2.2.1
  C_lt_D := truncatedSixthClosure_lo_lt_hi _ _
  B_lt_upperP := (mem_filter.mp i.property).2.2.2.1
  lowerQ_lt_C := (mem_filter.mp i.property).2.2.2.2.1
  D_lt_upperQ := (mem_filter.mp i.property).2.2.2.2.2.1
  twiceD_lt_one := (mem_filter.mp i.property).2.2.2.2.2.2.1
  D_twiceB_lt_one := (mem_filter.mp i.property).2.2.2.2.2.2.2.1
  sample_lower := (mem_filter.mp i.property).2.2.2.2.2.2.2.2.1
  sample_upper := (mem_filter.mp i.property).2.2.2.2.2.2.2.2.2
  ratio_lt_sample := lt_add_of_pos_right _ (by positivity)

noncomputable def gridFamily (p : SecondFunctionalParameters) (j : Term) (n : ℕ) :
    Finset (GainRectangle p j) :=
  Finset.univ.image (gridRectangle p j n)

theorem grid_inner_subset {p : SecondFunctionalParameters} (h : AnalyticParameters p)
    {j : Term} {n : ℕ} {i : ℕ × ℕ} (hi : i ∈ gridInner p j n) :
    truncatedSixthClosureCell n i ⊆ gainRegion p j := by
  let r := gridRectangle p j n ⟨i,hi⟩
  intro v hv
  change v.1 ∈ Ico r.A r.B ∧ v.2 ∈ Ico r.C r.D at hv
  refine ⟨(pairRegion_iff h j v.1 v.2).mpr ?_, ?_⟩
  · exact ⟨⟨r.lowerP_lt_A.le.trans hv.1.1,hv.1.2.le.trans r.B_lt_upperP.le⟩,
      ⟨max_le (r.lowerQ_lt_C.le.trans hv.2.1)
        (hv.1.2.le.trans (r.B_lt_C.le.trans hv.2.1)),
        hv.2.2.le.trans r.D_lt_upperQ.le⟩⟩
  · exact ⟨by linarith [r.twiceD_lt_one,hv.2.2],
      by linarith [r.D_twiceB_lt_one,hv.1.2,hv.2.2]⟩

theorem grid_family_pairwise (p : SecondFunctionalParameters) (j : Term) (n : ℕ) :
    (↑(gridFamily p j n) : Set (GainRectangle p j)).Pairwise (fun r s =>
      Disjoint (Ico r.A r.B ×ˢ Ico r.C r.D) (Ico s.A s.B ×ˢ Ico s.C s.D)) := by
  intro r hr s hs hrs
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hr
  obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hs
  apply Set.disjoint_left.mpr
  intro v hv hw
  have he : i.val = k.val := truncatedSixthClosure_cell_unique hv hw
  exact hrs (congrArg (gridRectangle p j n) (Subtype.ext he))

theorem grid_rectangle_injective (p : SecondFunctionalParameters) (j : Term) (n : ℕ) :
    Function.Injective (gridRectangle p j n) := by
  intro i k he
  apply Subtype.ext
  have hA := congrArg GainRectangle.A he
  have hC := congrArg GainRectangle.C he
  change truncatedSixthClosureLo n i.val.1 = truncatedSixthClosureLo n k.val.1 at hA
  change truncatedSixthClosureLo n i.val.2 = truncatedSixthClosureLo n k.val.2 at hC
  apply Prod.ext
  · exact_mod_cast (div_left_inj₀ (by positivity : ((n+1:ℕ):ℝ) ≠ 0)).mp hA
  · exact_mod_cast (div_left_inj₀ (by positivity : ((n+1:ℕ):ℝ) ≠ 0)).mp hC

noncomputable def gridApprox (p : SecondFunctionalParameters) (j : Term)
    (δ : ℝ) (n : ℕ) (v : ℝ × ℝ) : ℝ :=
  ∑ i ∈ gridInner p j n, (truncatedSixthClosureCell n i).indicator
    (fun v => gamma5GainH δ (gridSample p j n i) * gainSmooth p v) v

theorem grid_approx_at_cell {p : SecondFunctionalParameters} {j : Term}
    {δ : ℝ} {n : ℕ} {i : ℕ × ℕ} {v : ℝ × ℝ}
    (hi : i ∈ gridInner p j n) (hv : v ∈ truncatedSixthClosureCell n i) :
    gridApprox p j δ n v = gamma5GainH δ (gridSample p j n i) * gainSmooth p v := by
  unfold gridApprox
  rw [sum_eq_single i]
  · exact Set.indicator_of_mem hv _
  · intro k _ hki
    exact Set.indicator_of_notMem (fun hk => hki (truncatedSixthClosure_cell_unique hk hv)) _
  · exact fun hn => False.elim (hn hi)

theorem grid_approx_zero {p : SecondFunctionalParameters} {j : Term}
    {δ : ℝ} {n : ℕ} {v : ℝ × ℝ}
    (h : ∀ i ∈ gridInner p j n, v ∉ truncatedSixthClosureCell n i) :
    gridApprox p j δ n v = 0 :=
  sum_eq_zero (fun i hi => Set.indicator_of_notMem (h i hi) _)

theorem grid_approx_measurable {p : SecondFunctionalParameters} (h : AnalyticParameters p)
    (j : Term) (δ : ℝ) (n : ℕ) : Measurable (gridApprox p j δ n) := by
  apply Finset.measurable_sum
  intro i _
  exact (measurable_const.mul (gain_smooth_continuous h).measurable).indicator
    (truncatedSixthClosure_cell_measurable n i)

theorem grid_approx_bound {p : SecondFunctionalParameters} (h : AnalyticParameters p)
    (j : Term) {δ : ℝ} (hδ : 0 < δ) (hδhi : δ < 1/2) (n : ℕ) (v : ℝ × ℝ) :
    ‖gridApprox p j δ n v‖ ≤ (Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1).indicator
      (fun _ => 25/(1-2*(1/p.kappa3))) v := by
  by_cases hex : ∃ i ∈ gridInner p j n, v ∈ truncatedSixthClosureCell n i
  · obtain ⟨i,hi,hv⟩ := hex
    have hu := truncatedSixthClosure_cell_mem (mem_filter.mp hi).1 hv
    rw [grid_approx_at_cell hi hv, Set.indicator_of_mem
      (show v ∈ Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1 from
        ⟨⟨hu.1.1,hu.1.2.le⟩,⟨hu.2.1,hu.2.2.le⟩⟩)]
    have hh := gamma5Gain_H_bounds hδ hδhi (gridSample p j n i)
    have hk := gain_smooth_bounds h v
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hh.1 hk.1)]
    exact (mul_le_of_le_one_left hk.1 hh.2).trans hk.2
  · rw [grid_approx_zero (by simpa only [not_exists,not_and] using hex),norm_zero]
    exact Set.indicator_nonneg (fun _ _ => (gain_smooth_bounds h v).1.trans
      (gain_smooth_bounds h v).2) _

theorem grid_sample_tendsto (p : SecondFunctionalParameters) (j : Term) {v : ℝ × ℝ}
    (hx : 0 < v.1) (hy : 0 ≤ v.2) :
    Tendsto (fun n => gridSample p j n
      (truncatedSixthClosureIndex n v.1,truncatedSixthClosureIndex n v.2))
      atTop (𝓝 (Hratio p j v.1 v.2)) := by
  have hm : Tendsto (fun n : ℕ => 1 / ((n+1:ℕ):ℝ)) atTop (𝓝 (0:ℝ)) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  have hx' := (truncatedSixthClosure_corner_tendsto hx.le).1
  have hy' := (truncatedSixthClosure_corner_tendsto hy).1
  have hc := (gain_ratio_continuousAt p j hx.ne').tendsto.comp (hx'.prodMk_nhds hy')
  simpa only [gridSample,Function.comp_def,add_zero] using hc.add hm

theorem grid_approx_tendsto {p : SecondFunctionalParameters} (h : AnalyticParameters p)
    (j : Term) {δ : ℝ} {v : ℝ × ℝ}
    (hs : v ∈ gainRegion p j →
      1/p.S < v.1 ∧ v.1 < upperP p j ∧ lowerQ p j < v.2 ∧ v.2 < upperQ p j ∧
      v.1 < v.2 ∧ 2*v.2 < 1 ∧ v.2+2*v.1 < 1 ∧
      1 < Hratio p j v.1 v.2 ∧ Hratio p j v.1 v.2 < 3)
    (hc : ContinuousAt (gamma5GainH δ) (Hratio p j v.1 v.2)) :
    Tendsto (fun n => gridApprox p j δ n v) atTop (𝓝 (gainKernel p j δ v)) := by
  by_cases hv : v ∈ gainRegion p j
  · have hs := hs hv
    have hb := pairRegion_bounds h j hv.1
    have he := gain_endpoint_order h j
    have hx0 : 0 < v.1 := by linarith [he.1,hb.1]
    have hy0 : 0 ≤ v.2 := hx0.le.trans hb.2.2.1
    have hx := truncatedSixthClosure_corner_tendsto hx0.le
    have hy := truncatedSixthClosure_corner_tendsto hy0
    have hsample := grid_sample_tendsto p j hx0 hy0
    have h1 := hx.1.eventually (lt_mem_nhds hs.1)
    have h2 := Filter.Tendsto.eventually_lt hx.2 hy.1 hs.2.2.2.2.1
    have h3 := hx.2.eventually (gt_mem_nhds hs.2.1)
    have h4 := hy.1.eventually (lt_mem_nhds hs.2.2.1)
    have h5 := hy.2.eventually (gt_mem_nhds hs.2.2.2.1)
    have h6 := (hy.2.const_mul 2).eventually (gt_mem_nhds hs.2.2.2.2.2.1)
    have h7 := (hy.2.add (hx.2.const_mul 2)).eventually (gt_mem_nhds hs.2.2.2.2.2.2.1)
    have h8 := hsample.eventually (lt_mem_nhds hs.2.2.2.2.2.2.2.1)
    have h9 := hsample.eventually (gt_mem_nhds hs.2.2.2.2.2.2.2.2)
    have hlim := (hc.tendsto.comp hsample).mul_const (gainSmooth p v)
    have heq : gainKernel p j δ v = gamma5GainH δ (Hratio p j v.1 v.2)*gainSmooth p v := by
      rw [gainKernel,ite_eq_left hv,gain_smooth_eq ⟨hb.1,hb.2.1⟩ ⟨hb.1.trans hb.2.2.1,hb.2.2.2⟩]
      exact div_eq_mul_one_div _ _
    rw [heq]
    apply hlim.congr'
    filter_upwards [h1,h2,h3,h4,h5,h6,h7,h8,h9] with n hn1 hn2 hn3 hn4 hn5 hn6 hn7 hn8 hn9
    have hi : (truncatedSixthClosureIndex n v.1,truncatedSixthClosureIndex n v.2) ∈
        gridInner p j n := by
      exact mem_filter.mpr ⟨mem_product.mpr
        ⟨mem_range.mpr (truncatedSixthClosure_index_lt n hx0.le (by linarith [hb.2.1,he.2.2.2.2.2.2])),
          mem_range.mpr (truncatedSixthClosure_index_lt n hy0 (by linarith [hb.2.2.2,he.2.2.2.2.2.2]))⟩,
        hn1,hn2,hn3,hn4,hn5,hn6,hn7,hn8,hn9⟩
    exact (grid_approx_at_cell hi
      ⟨truncatedSixthClosure_index_bounds n hx0.le,truncatedSixthClosure_index_bounds n hy0⟩).symm
  · have hz (n : ℕ) : gridApprox p j δ n v = 0 :=
      grid_approx_zero (fun i hi hiv => hv (grid_inner_subset h hi hiv))
    simp only [hz,gainKernel,ite_eq_right hv]
    exact tendsto_const_nhds

theorem grid_integral_tendsto {p : SecondFunctionalParameters} (h : AnalyticParameters p)
    (j : Term) {δ : ℝ} (hδ : 0 < δ) (hδhi : δ < 1/2) :
    Tendsto (fun n => ∫ v : ℝ × ℝ, gridApprox p j δ n v) atTop (𝓝 (gainIntegral p j δ)) := by
  rw [gain_integral_eq h j hδ hδhi]
  apply tendsto_integral_of_dominated_convergence
    ((Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1).indicator (fun _ => 25/(1-2*(1/p.kappa3))))
  · exact fun n => (grid_approx_measurable h j δ n).aestronglyMeasurable
  · exact (integrableOn_const (isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne).integrable_indicator
      (measurableSet_Icc.prod measurableSet_Icc)
  · exact fun n => Eventually.of_forall (grid_approx_bound h j hδ hδhi n)
  · filter_upwards [gain_strict_ae h j,gain_H_pullback_ae h j hδ hδhi] with v hs hc
    exact grid_approx_tendsto h j hs hc

end Wu2008DoubleSieve.MotherPair

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.MotherPairGainSufficiency

namespace Wu2008DoubleSieve.MotherPair

open Finset Set Real Filter MeasureTheory

open scoped Classical Topology

theorem gain_rectangle_H {p : SecondFunctionalParameters} {j : Term}
    (δ : ℝ) (r : GainRectangle p j) :
    gamma5GainH δ r.sample = wuImprovementLimit true δ r.sample :=
  congrArg (wuImprovementLimit true δ) (gamma5Gain_clip_eq ⟨r.sample_lower.le,r.sample_upper.le⟩)

theorem grid_summand_integrable {p : SecondFunctionalParameters} (h : AnalyticParameters p)
    (j : Term) (δ : ℝ) (n : ℕ) (i : ℕ × ℕ) :
    Integrable ((truncatedSixthClosureCell n i).indicator
      (fun v => gamma5GainH δ (gridSample p j n i) * gainSmooth p v)) := by
  apply IntegrableOn.integrable_indicator _ (truncatedSixthClosure_cell_measurable n i)
  exact (((continuous_const.mul (gain_smooth_continuous h)).continuousOn.integrableOn_compact
    (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ico_subset_Icc_self Ico_subset_Icc_self))

theorem grid_integral_sum {p : SecondFunctionalParameters} (h : AnalyticParameters p)
    (j : Term) (δ : ℝ) (n : ℕ) :
    (∫ v : ℝ × ℝ, gridApprox p j δ n v) =
      ∑ r ∈ gridFamily p j n, wuImprovementLimit true δ r.sample *
        rectIntegral r.A r.B r.C r.D := by
  unfold gridFamily
  rw [Finset.sum_image (grid_rectangle_injective p j n).injOn]
  unfold gridApprox
  rw [integral_finsetSum _ (fun i _ => grid_summand_integrable h j δ n i)]
  rw [← Finset.sum_attach]
  change (∑ i : {i // i ∈ gridInner p j n}, _) = _
  apply sum_congr rfl
  intro i _
  let r := gridRectangle p j n i
  have heq : (truncatedSixthClosureCell n i.val).indicator
      (fun v => gamma5GainH δ (gridSample p j n i.val) * gainSmooth p v) =
      fun v => gamma5GainH δ r.sample *
        (Ico r.A r.B ×ˢ Ico r.C r.D).indicator (gainSmooth p) v := by
    funext v
    change (truncatedSixthClosureCell n i.val).indicator
      (fun v => gamma5GainH δ r.sample * gainSmooth p v) v =
        gamma5GainH δ r.sample * (truncatedSixthClosureCell n i.val).indicator (gainSmooth p) v
    by_cases hv : v ∈ truncatedSixthClosureCell n i.val
    · simp only [Set.indicator_of_mem hv]
    · simp only [Set.indicator_of_notMem hv,mul_zero]
  rw [heq,integral_const_mul,gain_smooth_indicator h r,gain_rectangle_H]

theorem sufficient_grid {p : SecondFunctionalParameters} (h : AnalyticParameters p)
    (j : Term) {δ ε : ℝ} (hδ : 0 < δ) (hδhi : δ < 1/2) (hε : 0 < ε) :
    ∃ n : ℕ, gainIntegral p j δ - ε <
      ∑ r ∈ gridFamily p j n, wuImprovementLimit true δ r.sample *
        rectIntegral r.A r.B r.C r.D := by
  obtain ⟨n,hn⟩ := ((grid_integral_tendsto h j hδ hδhi).eventually
    (lt_mem_nhds (sub_lt_self _ hε))).exists
  exact ⟨n,by rwa [grid_integral_sum h j δ n] at hn⟩

theorem sufficient_family {p : SecondFunctionalParameters} (h : AnalyticParameters p)
    (j : Term) {δ ε : ℝ} (hδ : 0 < δ) (hδhi : δ < 1/2) (hε : 0 < ε) :
    ∃ F : Finset (GainRectangle p j),
      (↑F : Set (GainRectangle p j)).Pairwise (fun r s =>
        Disjoint (Ico r.A r.B ×ˢ Ico r.C r.D) (Ico s.A s.B ×ˢ Ico s.C s.D)) ∧
      gainIntegral p j δ - ε < ∑ r ∈ F,
        wuImprovementLimit true δ r.sample * rectIntegral r.A r.B r.C r.D := by
  obtain ⟨n,hn⟩ := sufficient_grid h j hδ hδhi hε
  exact ⟨gridFamily p j n,grid_family_pairwise p j n,hn⟩

end Wu2008DoubleSieve.MotherPair

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.HighNonunitMaskedSample

open scoped BigOperators Classical Topology

namespace Wu2008DoubleSieve.HighNonunitMasked

open Set MeasureTheory Filter HighNonunitLegal

variable {m r : ℕ}

def mask (C : Fin r → Fin (m+1) → ℝ) (gamma : Fin r → ℝ) (t : Fin (m+1) → ℝ) : Prop :=
  ∀ q, (∑ i, C q i * t i) ≤ gamma q

noncomputable def F (j : Fin (m+1)) (phi : ℝ) (C : Fin r → Fin (m+1) → ℝ)
    (gamma : Fin r → ℝ) (t : Fin (m+1) → ℝ) : ℝ :=
  if mask C gamma t then G j phi t else 0

noncomputable def slope (m : ℕ) (Phi : ℝ) : ℝ :=
  100 * ((m+1 : ℝ) + 1) + 1000 * Phi

noncomputable def envelope (j : Fin (m+1)) (Phi h phi : ℝ)
    (C : Fin r → Fin (m+1) → ℝ) (gamma : Fin r → ℝ) (t : Fin (m+1) → ℝ) : ℝ :=
  slope m Phi*h +
  (if |(∑ i, coefficients j i*t i)-phi| ≤ (m+2 : ℝ)*h then 10 else 0) +
  ∑ q, (if |(∑ i, C q i*t i)-gamma q| ≤ (∑ i, |C q i|)*h then 10 else 0)

theorem F_bounds (j : Fin (m+1)) (phi : ℝ) (C : Fin r → Fin (m+1) → ℝ)
    (gamma : Fin r → ℝ) {t : Fin (m+1) → ℝ} (ht : t ∈ continuousCube (m+1)) :
    0 ≤ F j phi C gamma t ∧ F j phi C gamma t ≤ 10 := by
  unfold F
  split_ifs
  · exact G_bounds j phi ht
  · norm_num

theorem F_measurable (j : Fin (m+1)) (phi : ℝ) (C : Fin r → Fin (m+1) → ℝ)
    (gamma : Fin r → ℝ) : Measurable (F j phi C gamma) := by
  have hm : MeasurableSet {t | mask C gamma t} := by
    simp only [mask, ofPred_forall]
    apply MeasurableSet.iInter
    intro q
    apply measurableSet_le _ measurable_const
    fun_prop
  exact Measurable.ite hm (G_measurable j phi) measurable_const

theorem F_integrable (j : Fin (m+1)) (phi : ℝ) (C : Fin r → Fin (m+1) → ℝ)
    (gamma : Fin r → ℝ) :
    IntegrableOn (fun t => F j phi C gamma t * continuousDensity t) (continuousCube (m+1)) := by
  apply continuousDensity_mul_integrable (F_measurable j phi C gamma) (K := 10)
  intro t ht
  rw [Real.norm_eq_abs, abs_of_nonneg (F_bounds j phi C gamma ht).1]
  exact (F_bounds j phi C gamma ht).2

theorem oscillation (j : Fin (m+1)) {Phi phi h : ℝ} (hPhi : 2 ≤ Phi)
    (hphi : phi ∈ Icc 2 Phi) (C : Fin r → Fin (m+1) → ℝ) (gamma : Fin r → ℝ)
    {x y : Fin (m+1) → ℝ} (hh : 0 ≤ h)
    (hx : x ∈ continuousCube (m+1)) (hy : y ∈ continuousCube (m+1))
    (hxy : ∀ i, |x i-y i| ≤ h) :
    |F j phi C gamma x - F j phi C gamma y| ≤ envelope j Phi h phi C gamma x := by
  have hb : 0 ≤ slope m Phi*h := by unfold slope; positivity
  have hl0 : 0 ≤ (if |(∑ i, coefficients j i*x i)-phi| ≤ (m+2 : ℝ)*h then (10 : ℝ) else 0) := by
    split_ifs <;> norm_num
  have hq0 (q : Fin r) : 0 ≤ (if |(∑ i, C q i*x i)-gamma q| ≤ (∑ i, |C q i|)*h then (10 : ℝ) else 0) := by
    split_ifs <;> norm_num
  have hs0 := Finset.sum_nonneg (fun q (_ : q ∈ Finset.univ) => hq0 q)
  have hjump : |F j phi C gamma x - F j phi C gamma y| ≤ 10 := by
    have ha := F_bounds j phi C gamma hx
    have hb' := F_bounds j phi C gamma hy
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  unfold envelope
  by_cases hl : |(∑ i, coefficients j i*x i)-phi| ≤ (m+2 : ℝ)*h
  · rw [ite_eq_left hl]; linarith
  by_cases hr : ∃ q, |(∑ i, C q i*x i)-gamma q| ≤ (∑ i, |C q i|)*h
  · obtain ⟨q,hq⟩ := hr
    have hs := Finset.single_le_sum (fun q (_ : q ∈ Finset.univ) => hq0 q) (Finset.mem_univ q)
    rw [ite_eq_left hq] at hs
    linarith
  have hs : ∀ q, ¬ |(∑ i, C q i*x i)-gamma q| ≤ (∑ i, |C q i|)*h := by simpa using hr
  rw [ite_eq_right hl]
  simp only [ite_eq_right (hs _), Finset.sum_const_zero, add_zero]
  have hlEq : x ∈ legal j phi ↔ y ∈ legal j phi := by
    rw [legal_eq_affine]
    by_contra hc
    have hh' := SecondFunctionalUnitKernel.affine_change_band false (coefficients j) x y phi hxy hc
    apply hl
    simpa only [continuousBand, Set.mem_ofPred_eq, SecondFunctionalUnitKernel.dot, coefficients_l1, Nat.cast_add, Nat.cast_one,
      show (m : ℝ)+1+1 = m+2 by ring] using hh'
  have hmEq : mask C gamma x ↔ mask C gamma y := by
    apply forall_congr'
    intro q
    by_contra hc
    exact hs q (SecondFunctionalUnitKernel.affine_change_band false (C q) x y (gamma q) hxy hc)
  unfold F
  by_cases hm : mask C gamma x
  · rw [ite_eq_left hm, ite_eq_left (hmEq.mp hm)]
    by_cases ha : x ∈ legal j phi
    · simpa only [slope, Nat.cast_add, Nat.cast_one] using
        G_oscillation hPhi hphi hx hy ha (hlEq.mp ha) hxy
    · rw [G_of_illegal ha, G_of_illegal (fun hy' => ha (hlEq.mpr hy')), sub_self, abs_zero]
      exact hb
  · rw [ite_eq_right hm, ite_eq_right (fun hy' => hm (hmEq.mpr hy')), sub_self, abs_zero]
    exact hb

noncomputable def sample (j : Fin (m+1)) (k : ℕ) (phi : ℝ)
    (C : Fin r → Fin (m+1) → ℝ) (gamma : Fin r → ℝ) (a : GridIndex (m+1) k) : ℝ :=
  F j phi C gamma (gridCenter a)

noncomputable def primeSum (j : Fin (m+1)) (R phi : ℝ)
    (C : Fin r → Fin (m+1) → ℝ) (gamma : Fin r → ℝ) : ℝ :=
  ∑ f : Fin (m+1) → primeSlabPrimes R, primeSlabWeight R f * F j phi C gamma (gridCoordinates R f)

noncomputable def integral (j : Fin (m+1)) (phi : ℝ)
    (C : Fin r → Fin (m+1) → ℝ) (gamma : Fin r → ℝ) : ℝ :=
  ∫ t in continuousCube (m+1), F j phi C gamma t * continuousDensity t

theorem sample_bound (j : Fin (m+1)) (k : ℕ) (phi : ℝ)
    (C : Fin r → Fin (m+1) → ℝ) (gamma : Fin r → ℝ) (a : GridIndex (m+1) k) :
    |sample j k phi C gamma a| ≤ 10 := by
  have hr := F_bounds j phi C gamma (gridClosed_subset_cube a (gridCell_subset_closed a (gridCenter_mem a)))
  exact (abs_of_nonneg hr.1).trans_le hr.2

theorem sampling_pointwise (j : Fin (m+1)) (k : ℕ) {Phi phi : ℝ}
    (hPhi : 2 ≤ Phi) (hphi : phi ∈ Icc 2 Phi)
    (C : Fin r → Fin (m+1) → ℝ) (gamma : Fin r → ℝ)
    {t : Fin (m+1) → ℝ} (ht : t ∈ continuousCube (m+1)) :
    |F j phi C gamma t - gridStep (sample j k phi C gamma) t| ≤
      envelope j Phi (gridWidth k) phi C gamma t := by
  obtain ⟨a,ha,_⟩ := (gridCell_partition (k := k)).mp ht
  rw [gridStep_on_cell _ a ha]
  exact oscillation j hPhi hphi C gamma (gridWidth_pos k).le ht
    (gridClosed_subset_cube a (gridCell_subset_closed a (gridCenter_mem a)))
    (gridCell_oscillation ha (gridCenter_mem a))

end Wu2008DoubleSieve.HighNonunitMasked

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.HighNonunitMaskedPayment

open scoped BigOperators Classical Topology

namespace Wu2008DoubleSieve.HighNonunitMasked

open Set MeasureTheory Filter HighNonunitLegal

open SecondFunctionalUnitMasked (jumpDensity jumpDensity_integrable jumpDensity_integral)

variable {m r : ℕ}

noncomputable def budget (C : Fin r → Fin (m+1) → ℝ) (Phi a h e : ℝ) : ℝ :=
  slope m Phi*h*a^(m+1) + 10*(a^m*(20*((m+2 : ℝ)*h)+e)) +
  ∑ q, 10*(a^m*(20*((∑ i, |C q i|)*h)+e))

theorem prime_envelope_identity (j : Fin (m+1)) (R Phi h phi : ℝ)
    (C : Fin r → Fin (m+1) → ℝ) (gamma : Fin r → ℝ) :
    (∑ f : Fin (m+1) → primeSlabPrimes R,
      primeSlabWeight R f * envelope j Phi h phi C gamma (gridCoordinates R f)) =
    slope m Phi*h*(∑ f : Fin (m+1) → primeSlabPrimes R, primeSlabWeight R f) +
    10*primeSlabMass R (coefficients j) phi ((m+2 : ℝ)*h) +
    ∑ q, 10*primeSlabMass R (C q) (gamma q) ((∑ i, |C q i|)*h) := by
  simp only [envelope, mul_add, Finset.mul_sum, Finset.sum_add_distrib]
  congr 1
  · congr 1
    · rw [← Finset.sum_mul, mul_comm, Finset.mul_sum]
    · simp only [primeSlabMass, Finset.mul_sum, gridCoordinates, mul_ite, zero_mul, mul_comm]
  · rw [Finset.sum_comm]
    simp only [primeSlabMass, Finset.mul_sum, gridCoordinates, mul_ite, zero_mul, mul_comm]

theorem prime_sampling_eventually (j : Fin (m+1)) (Phi : ℝ) (hPhi : 2 ≤ Phi)
    (C : Fin r → Fin (m+1) → ℝ) (hC : ∀ q, ∃ i, 1 ≤ |C q i|) :
    ∀ᶠ R : ℝ in atTop, ∀ (k : ℕ) (phi : ℝ), phi ∈ Icc 2 Phi → ∀ (gamma : Fin r → ℝ),
      |primeSum j R phi C gamma - gridPrimeSum R (sample j k phi C gamma)| ≤
        budget C Phi 5 (gridWidth k) (primeOrderedDiscrepancy R) := by
  filter_upwards [eventually_gt_atTop (1 : ℝ), SecondFunctionalUnitFiniteKernel.mass_eventually,
    primeSlab_eventually_uniform] with R hR hm hs
  intro k phi hphi gamma
  have hh := (gridWidth_pos k).le
  have hl : primeSlabMass R (coefficients j) phi ((m+2 : ℝ)*gridWidth k) ≤
      5^m*(20*((m+2 : ℝ)*gridWidth k)+primeOrderedDiscrepancy R) := by
    simpa only [Nat.add_sub_cancel] using
      hs (m+1) (coefficients j) phi ((m+2 : ℝ)*gridWidth k) (by positivity) j (coefficients_selected j)
  have hq (q : Fin r) : primeSlabMass R (C q) (gamma q) ((∑ i, |C q i|)*gridWidth k) ≤
      5^m*(20*((∑ i, |C q i|)*gridWidth k)+primeOrderedDiscrepancy R) := by
    obtain ⟨i,hi⟩ := hC q
    simpa only [Nat.add_sub_cancel] using
      hs (m+1) (C q) (gamma q) ((∑ i, |C q i|)*gridWidth k) (by positivity) i hi
  calc
    _ ≤ ∑ f : Fin (m+1) → primeSlabPrimes R,
        primeSlabWeight R f * envelope j Phi (gridWidth k) phi C gamma (gridCoordinates R f) := by
      unfold primeSum gridPrimeSum
      rw [← Finset.sum_sub_distrib]
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      apply Finset.sum_le_sum
      intro f _
      rw [← mul_sub, abs_mul, abs_of_nonneg (gridWeight_nonneg R f)]
      exact mul_le_mul_of_nonneg_left
        (sampling_pointwise j k hPhi hphi C gamma (gridCoordinates_mem hR f)) (gridWeight_nonneg R f)
    _ ≤ _ := by
      rw [prime_envelope_identity]
      exact add_le_add (add_le_add
        (mul_le_mul_of_nonneg_left (hm (m+1) Finset.univ) (by unfold slope; positivity))
        (mul_le_mul_of_nonneg_left hl (by norm_num)))
        (Finset.sum_le_sum (fun q _ => mul_le_mul_of_nonneg_left (hq q) (by norm_num)))

theorem envelope_density_identity (j : Fin (m+1)) (Phi h phi : ℝ)
    (C : Fin r → Fin (m+1) → ℝ) (gamma : Fin r → ℝ) (t : Fin (m+1) → ℝ) :
    envelope j Phi h phi C gamma t * continuousDensity t =
    slope m Phi*h*continuousDensity t +
    jumpDensity (continuousBand (coefficients j) phi ((m+2 : ℝ)*h)) t +
    ∑ q, jumpDensity (continuousBand (C q) (gamma q) ((∑ i, |C q i|)*h)) t := by
  simp only [envelope, add_mul, Finset.sum_mul, jumpDensity, continuousBand, Set.mem_ofPred_eq]

theorem envelope_integrable (j : Fin (m+1)) (Phi h phi : ℝ)
    (C : Fin r → Fin (m+1) → ℝ) (gamma : Fin r → ℝ) :
    IntegrableOn (fun t => envelope j Phi h phi C gamma t * continuousDensity t)
      (continuousCube (m+1)) := by
  simp_rw [envelope_density_identity]
  exact (((continuousDensity_integrable (m+1)).const_mul _).add
    (jumpDensity_integrable (continuousBand_measurable _ _ _))).add
    (integrable_finsetSum _ (fun q _ => jumpDensity_integrable (continuousBand_measurable _ _ _)))

theorem continuous_envelope_bound (j : Fin (m+1)) (Phi : ℝ) (hPhi : 2 ≤ Phi)
    (C : Fin r → Fin (m+1) → ℝ) (hC : ∀ q, ∃ i, 1 ≤ |C q i|)
    (h phi : ℝ) (hh : 0 ≤ h) (gamma : Fin r → ℝ) :
    (∫ t in continuousCube (m+1), envelope j Phi h phi C gamma t * continuousDensity t) ≤
      budget C Phi 4 h 0 := by
  have hL := continuousBand_measurable (coefficients j) phi ((m+2 : ℝ)*h)
  have hQ (q : Fin r) := continuousBand_measurable (C q) (gamma q) ((∑ i, |C q i|)*h)
  have h0 : IntegrableOn (fun t : Fin (m+1) → ℝ => slope m Phi*h*continuousDensity t)
      (continuousCube (m+1)) := (continuousDensity_integrable (m+1)).const_mul _
  have h1 := jumpDensity_integrable hL
  have h2 : IntegrableOn
      (fun t => ∑ q, jumpDensity (continuousBand (C q) (gamma q) ((∑ i, |C q i|)*h)) t)
      (continuousCube (m+1)) :=
    integrable_finsetSum _ (fun q _ => jumpDensity_integrable (hQ q))
  simp_rw [envelope_density_identity]
  have hi2 := integral_add (h0.add h1) h2
  have hi1 := integral_add h0 h1
  simp only [Pi.add_apply] at hi2 hi1
  rw [hi2, hi1, integral_const_mul, jumpDensity_integral hL,
    integral_finsetSum Finset.univ (fun q _ => jumpDensity_integrable (hQ q))]
  simp_rw [jumpDensity_integral (hQ _)]
  unfold budget
  simp only [add_zero]
  apply add_le_add
  · exact add_le_add
      (mul_le_mul_of_nonneg_left (continuousCube_integral_bounds (m+1)).2 (by unfold slope; positivity))
      (mul_le_mul_of_nonneg_left
        (by simpa only [Nat.add_sub_cancel] using (legal_slab_bounds j phi _ (by positivity)).2) (by norm_num))
  · apply Finset.sum_le_sum
    intro q _
    obtain ⟨i,hi⟩ := hC q
    exact mul_le_mul_of_nonneg_left
      (by simpa only [Nat.add_sub_cancel] using
        (continuousSlab_bounds i (C q) (gamma q) _ hi (by positivity)).2) (by norm_num)

theorem continuous_sampling_bound (j : Fin (m+1)) {Phi phi : ℝ}
    (hPhi : 2 ≤ Phi) (hphi : phi ∈ Icc 2 Phi)
    (C : Fin r → Fin (m+1) → ℝ) (hC : ∀ q, ∃ i, 1 ≤ |C q i|)
    (k : ℕ) (gamma : Fin r → ℝ) :
    |integral j phi C gamma - gridIntegral (sample j k phi C gamma)| ≤
      budget C Phi 4 (gridWidth k) 0 := by
  have hG := F_integrable j phi C gamma
  have hS := gridStep_integrable (sample j k phi C gamma)
  have hE := envelope_integrable j Phi (gridWidth k) phi C gamma
  unfold integral gridIntegral
  rw [← integral_sub hG hS]
  apply (abs_integral_le_integral_abs).trans
  apply le_trans _ (continuous_envelope_bound j Phi hPhi C hC (gridWidth k) phi (gridWidth_pos k).le gamma)
  apply integral_mono_ae (hG.sub hS).abs hE
  filter_upwards [ae_restrict_mem (continuousCube_measurable (m+1))] with t ht
  dsimp only [Pi.sub_apply]
  rw [← sub_mul, abs_mul, abs_of_nonneg (continuousDensity_nonneg ht)]
  exact mul_le_mul_of_nonneg_right (sampling_pointwise j k hPhi hphi C gamma ht)
    (continuousDensity_nonneg ht)

theorem integral_bounds (j : Fin (m+1)) (phi : ℝ)
    (C : Fin r → Fin (m+1) → ℝ) (gamma : Fin r → ℝ) :
    0 ≤ integral j phi C gamma ∧ integral j phi C gamma ≤ 10*4^(m+1) := by
  constructor
  · apply setIntegral_nonneg (continuousCube_measurable _)
    intro t ht
    exact mul_nonneg (F_bounds j phi C gamma ht).1 (continuousDensity_nonneg ht)
  · calc
      _ ≤ ∫ t in continuousCube (m+1), 10*continuousDensity t := by
        apply setIntegral_mono_on (F_integrable j phi C gamma)
          ((continuousDensity_integrable _).const_mul 10) (continuousCube_measurable _)
        intro t ht
        exact mul_le_mul_of_nonneg_right (F_bounds j phi C gamma ht).2 (continuousDensity_nonneg ht)
      _ = 10*(∫ t in continuousCube (m+1), continuousDensity t) := integral_const_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (continuousCube_integral_bounds _).2 (by norm_num)

end Wu2008DoubleSieve.HighNonunitMasked

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.HighNonunitMaskedUniform

open scoped BigOperators Classical Topology

namespace Wu2008DoubleSieve.HighNonunitMasked

open Set MeasureTheory Filter HighNonunitLegal

variable {m r : ℕ}

noncomputable def widthCost (C : Fin r → Fin (m+1) → ℝ) (Phi a : ℝ) : ℝ :=
  slope m Phi*a^(m+1) + 200*a^m*(m+2 : ℝ) + ∑ q, 200*a^m*(∑ i, |C q i|)

noncomputable def atomCost (m r : ℕ) (a : ℝ) : ℝ := 10*a^m*(1+r : ℝ)

theorem budget_linear (C : Fin r → Fin (m+1) → ℝ) (Phi a h e : ℝ) :
    budget C Phi a h e = widthCost C Phi a*h + atomCost m r a*e := by
  have hq : (∑ q, 10*(a^m*(20*((∑ i, |C q i|)*h)+e))) =
      (∑ q, 200*a^m*(∑ i, |C q i|))*h + (r : ℝ)*(10*a^m*e) := by
    have hc : (r : ℝ)*(10*a^m*e) = ∑ _q : Fin r, 10*a^m*e := by simp
    rw [Finset.sum_mul, hc, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro q _
    ring
  unfold budget widthCost atomCost
  rw [hq]
  ring

theorem widthCost_nonneg (C : Fin r → Fin (m+1) → ℝ) {Phi a : ℝ}
    (hPhi : 2 ≤ Phi) (ha : 0 ≤ a) : 0 ≤ widthCost C Phi a := by
  unfold widthCost slope
  positivity

theorem uniform (m r : ℕ) (j : Fin (m+1)) (C : Fin r → Fin (m+1) → ℝ)
    (hC : ∀ q, ∃ i, 1 ≤ |C q i|) (Phi : ℝ) (hPhi : 2 ≤ Phi)
    (epsilon : ℝ) (he : 0 < epsilon) :
    ∃ T : ℝ, 1 < T ∧ ∀ R : ℝ, T ≤ R → ∀ phi : ℝ, phi ∈ Icc 2 Phi →
      ∀ gamma : Fin r → ℝ, |primeSum j R phi C gamma - integral j phi C gamma| < epsilon := by
  let D := widthCost C Phi 5 + widthCost C Phi 4
  let E := atomCost m r 5
  have hD : 0 ≤ D := add_nonneg (widthCost_nonneg C hPhi (by norm_num))
    (widthCost_nonneg C hPhi (by norm_num))
  obtain ⟨k,hk⟩ := gridWidth_arbitrarily_small (div_pos he (show 0 < 4*(D+1) by positivity))
  have hmesh : D*gridWidth k < epsilon/4 := by
    have hh := (lt_div_iff₀ (show 0 < 4*(D+1) by positivity)).mp hk
    have hw := gridWidth_pos k
    nlinarith
  obtain ⟨Tg,_hTg,hgrid⟩ := gridStep_uniform_epsilon (m+1) k 10 (epsilon/2) (by norm_num) (by positivity)
  have hlim : Tendsto (fun R : ℝ => E*primeOrderedDiscrepancy R) atTop (nhds 0) := by
    simpa only [mul_zero] using primeOrderedDiscrepancy_tendsto.const_mul E
  have hall : ∀ᶠ R : ℝ in atTop, ∀ phi : ℝ, phi ∈ Icc 2 Phi → ∀ gamma : Fin r → ℝ,
      |primeSum j R phi C gamma - integral j phi C gamma| < epsilon := by
    filter_upwards [prime_sampling_eventually j Phi hPhi C hC,
      hlim.eventually (gt_mem_nhds (show (0 : ℝ) < epsilon/4 by positivity)),
      eventually_ge_atTop Tg] with R hp ha hR
    intro phi hphi gamma
    have h1 := hp k phi hphi gamma
    have h2 := hgrid R hR (sample j k phi C gamma) (sample_bound j k phi C gamma)
    have h3 := continuous_sampling_bound j hPhi hphi C hC k gamma
    rw [budget_linear] at h1 h3
    simp only [mul_zero, add_zero] at h3
    have ht := abs_sub_le (primeSum j R phi C gamma)
      (gridPrimeSum R (sample j k phi C gamma)) (integral j phi C gamma)
    have ht' := abs_sub_le (gridPrimeSum R (sample j k phi C gamma))
      (gridIntegral (sample j k phi C gamma)) (integral j phi C gamma)
    rw [abs_sub_comm (gridIntegral _)] at ht'
    dsimp only [D, E] at hmesh ha
    nlinarith
  obtain ⟨T,hT⟩ := eventually_atTop.mp hall
  refine ⟨max T 2, lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2) (le_max_right _ _), ?_⟩
  intro R hR
  exact hT R ((le_max_left _ _).trans hR)

end Wu2008DoubleSieve.HighNonunitMasked

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalHighNonunitClosedQuadrature

open scoped BigOperators Classical

namespace Wu2008DoubleSieve.HighNonunitMasked

open Set MeasureTheory

private theorem wu894_sum_fintype_congr {A : Type*} (I J : Fintype A) (f g : A → ℝ)
    (h : ∀ a, f a = g a) :
    @Finset.sum A ℝ _ (@Finset.univ A I) f = @Finset.sum A ℝ _ (@Finset.univ A J) g := by
  have he : I = J := Subsingleton.elim _ _
  subst J
  exact Finset.sum_congr rfl (fun a _ => h a)

theorem uniform_finite_rows (m : ℕ) {Q : Type*} [Fintype Q] (j : Fin (m+1))
    (C : Q → Fin (m+1) → ℝ) (hC : ∀ q, ∃ i, 1 ≤ |C q i|)
    (Phi : ℝ) (hPhi : 2 ≤ Phi) (epsilon : ℝ) (he : 0 < epsilon) :
    ∃ T : ℝ, 1 < T ∧ ∀ R : ℝ, T ≤ R → ∀ phi : ℝ, phi ∈ Icc 2 Phi →
      ∀ gamma : Q → ℝ,
      |(∑ f : Fin (m+1) → primeSlabPrimes R, primeSlabWeight R f *
          (if ∀ q, (∑ i, C q i*gridCoordinates R f i) ≤ gamma q
            then HighNonunitLegal.G j phi (gridCoordinates R f) else 0)) -
        (∫ t in continuousCube (m+1),
          (if ∀ q, (∑ i, C q i*t i) ≤ gamma q then HighNonunitLegal.G j phi t else 0) *
            continuousDensity t)| < epsilon := by
  let e := Fintype.equivFin Q
  let C' := fun q => C (e.symm q)
  obtain ⟨T,hT,h⟩ := uniform m (Fintype.card Q) j C'
    (fun q => hC (e.symm q)) Phi hPhi epsilon he
  refine ⟨T,hT,fun R hR phi hphi gamma => ?_⟩
  let gamma' := fun q => gamma (e.symm q)
  have hF (t : Fin (m+1) → ℝ) : F j phi C' gamma' t =
      (if ∀ q, (∑ i, C q i*t i) ≤ gamma q then HighNonunitLegal.G j phi t else 0) := by
    have hp : (∀ q, (∑ i, C' q i*t i) ≤ gamma' q) ↔
        ∀ q, (∑ i, C q i*t i) ≤ gamma q := by
      constructor
      · intro hq q
        simpa only [C', gamma', Equiv.symm_apply_apply] using hq (e q)
      · intro hq q
        exact hq (e.symm q)
    unfold F mask
    split_ifs with h1 h2 h2
    · rfl
    · exact False.elim (h2 (hp.mp h1))
    · exact False.elim (h1 (hp.mpr h2))
    · rfl
  simpa only [primeSum, integral, hF] using h R hR phi hphi gamma'

end Wu2008DoubleSieve.HighNonunitMasked

namespace Wu2008DoubleSieve.HighNonunitLegal

open Set MeasureTheory

theorem closedPrimeK20_uniform (Phi : ℝ) (hPhi : 2 ≤ Phi)
    (epsilon : ℝ) (he : 0 < epsilon) :
    ∃ T : ℝ, 1 < T ∧ ∀ R : ℝ, T ≤ R → ∀ phi : ℝ, phi ∈ Icc 2 Phi →
      ∀ a2 a3 b : ℝ, 1/10 ≤ a2 → b ≤ 1/2 →
        |closedPrimeK20 R a2 a3 b phi - K20 a2 a3 b phi| < epsilon := by
  obtain ⟨T,hT,h⟩ := HighNonunitMasked.uniform_finite_rows 4 3 C20 C20_nonzero
    Phi hPhi epsilon he
  refine ⟨T,hT,fun R hR phi hphi a2 a3 b ha hb => ?_⟩
  rw [closedPrimeK20_literal, K20_closed_mask_literal ha hb]
  convert h R hR phi hphi (gamma20 a2 a3 b) using 1
  apply congrArg abs
  apply congrArg₂ (fun x y : ℝ => x-y)
  · apply HighNonunitMasked.wu894_sum_fintype_congr
    intro f
    split_ifs <;> rfl
  · congr 1
    funext t
    split_ifs <;> rfl

theorem closedPrimeK21_uniform (Phi : ℝ) (hPhi : 2 ≤ Phi)
    (epsilon : ℝ) (he : 0 < epsilon) :
    ∃ T : ℝ, 1 < T ∧ ∀ R : ℝ, T ≤ R → ∀ phi : ℝ, phi ∈ Icc 2 Phi →
      ∀ a3 b : ℝ, 1/10 ≤ a3 → b ≤ 1/2 →
        |closedPrimeK21 R a3 b phi - K21 a3 b phi| < epsilon := by
  obtain ⟨T,hT,h⟩ := HighNonunitMasked.uniform_finite_rows 5 4 C21 C21_nonzero
    Phi hPhi epsilon he
  refine ⟨T,hT,fun R hR phi hphi a3 b ha hb => ?_⟩
  rw [closedPrimeK21_literal, K21_closed_mask_literal ha hb]
  convert h R hR phi hphi (gamma21 a3 b) using 1
  apply congrArg abs
  apply congrArg₂ (fun x y : ℝ => x-y)
  · apply HighNonunitMasked.wu894_sum_fintype_congr
    intro f
    split_ifs <;> rfl
  · congr 1
    funext t
    split_ifs <;> rfl

theorem closedPrimeK_pair_uniform (Phi : ℝ) (hPhi : 2 ≤ Phi)
    (epsilon : ℝ) (he : 0 < epsilon) :
    ∃ T : ℝ, 1 < T ∧ ∀ R : ℝ, T ≤ R → ∀ phi : ℝ, phi ∈ Icc 2 Phi →
      ∀ a2 a3 b : ℝ, 1/10 ≤ a2 → a2 ≤ a3 → b ≤ 1/2 →
        |(closedPrimeK20 R a2 a3 b phi + closedPrimeK21 R a3 b phi) -
          (K20 a2 a3 b phi + K21 a3 b phi)| < epsilon := by
  obtain ⟨T0,hT0,h0⟩ := closedPrimeK20_uniform Phi hPhi (epsilon/2) (half_pos he)
  obtain ⟨T1,_,h1⟩ := closedPrimeK21_uniform Phi hPhi (epsilon/2) (half_pos he)
  refine ⟨max T0 T1, hT0.trans_le (le_max_left _ _), ?_⟩
  intro R hR phi hphi a2 a3 b ha h23 hb
  have h20 := h0 R ((le_max_left _ _).trans hR) phi hphi a2 a3 b ha hb
  have h21 := h1 R ((le_max_right _ _).trans hR) phi hphi a3 b (ha.trans h23) hb
  have ht := abs_add_le (closedPrimeK20 R a2 a3 b phi - K20 a2 a3 b phi)
    (closedPrimeK21 R a3 b phi - K21 a3 b phi)
  rw [show (closedPrimeK20 R a2 a3 b phi - K20 a2 a3 b phi) +
    (closedPrimeK21 R a3 b phi - K21 a3 b phi) =
    (closedPrimeK20 R a2 a3 b phi + closedPrimeK21 R a3 b phi) -
      (K20 a2 a3 b phi + K21 a3 b phi) by ring] at ht
  linarith

end Wu2008DoubleSieve.HighNonunitLegal

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalFourPrimeClosedQuadrature

namespace Wu2008DoubleSieve.FourPrimeContinuous

open Set MeasureTheory

open scoped BigOperators Classical

abbrev Row := Fin 3 ⊕ (Fin 4 × Bool)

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

theorem C_adjacent (k : Fin 3) (t : Point) :
    (∑ i, C (.inl k) i * t i) = t k.castSucc - t k.succ := by
  simp only [C, sub_mul, Finset.sum_sub_distrib, gridFaceCoeff_sum]

theorem rows_iff (lo hi t : Point) :
    (∀ q, (∑ i, C q i * t i) ≤ gamma lo hi q) ↔
      (∀ k : Fin 3, t k.castSucc ≤ t k.succ) ∧
      ∀ k, lo k ≤ t k ∧ t k ≤ hi k := by
  simp only [Sum.forall, C_adjacent, gamma, sub_nonpos, Prod.forall, Bool.forall_bool]
  simp [C, Finset.sum_neg_distrib, gridFaceCoeff_sum]

def vec (a b c d : ℝ) : Point :=
  Fin.cases a (Fin.cases b (Fin.cases c (fun _ => d)))

def gamma16 (c e : ℝ) : Row → ℝ := gamma (vec c c c c) (vec e e e e)

theorem D16_eq_rows (c e : ℝ) :
    D16 c e = {t | ∀ q, (∑ i, C q i * t i) ≤ gamma16 c e q} := by
  ext t
  simp only [gamma16, rows_iff, D16, mem_ofPred_eq,
    Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
  norm_num [vec, Fin.cases]
  constructor
  · intro h
    rcases h with ⟨h0, h1, h2, h3, h4⟩
    repeat' apply And.intro
    all_goals linarith
  · rintro ⟨⟨h01, h12, h23⟩, h0, h1, h2, h3⟩
    rcases h0 with ⟨hl0, hu0⟩
    rcases h1 with ⟨hl1, hu1⟩
    rcases h2 with ⟨hl2, hu2⟩
    rcases h3 with ⟨hl3, hu3⟩
    repeat' apply And.intro
    all_goals linarith

def gamma17 (c e f : ℝ) : Row → ℝ := gamma (vec c c c e) (vec e e e f)

theorem D17_eq_rows (c e f : ℝ) :
    D17 c e f = {t | ∀ q, (∑ i, C q i * t i) ≤ gamma17 c e f q} := by
  ext t
  simp only [gamma17, rows_iff, D17, mem_ofPred_eq,
    Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
  norm_num [vec, Fin.cases]
  constructor
  · intro h
    rcases h with ⟨h0, h1, h2, h3, h4, h5⟩
    repeat' apply And.intro
    all_goals linarith
  · rintro ⟨⟨h01, h12, h23⟩, h0, h1, h2, h3⟩
    rcases h0 with ⟨hl0, hu0⟩
    rcases h1 with ⟨hl1, hu1⟩
    rcases h2 with ⟨hl2, hu2⟩
    rcases h3 with ⟨hl3, hu3⟩
    repeat' apply And.intro
    all_goals linarith

def gamma18 (c e f : ℝ) : Row → ℝ := gamma (vec c c e e) (vec e e f f)

theorem D18_eq_rows (c e f : ℝ) :
    D18 c e f = {t | ∀ q, (∑ i, C q i * t i) ≤ gamma18 c e f q} := by
  ext t
  simp only [gamma18, rows_iff, D18, mem_ofPred_eq,
    Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
  norm_num [vec, Fin.cases]
  constructor
  · intro h
    rcases h with ⟨h0, h1, h2, h3, h4, h5⟩
    repeat' apply And.intro
    all_goals linarith
  · rintro ⟨⟨h01, h12, h23⟩, h0, h1, h2, h3⟩
    rcases h0 with ⟨hl0, hu0⟩
    rcases h1 with ⟨hl1, hu1⟩
    rcases h2 with ⟨hl2, hu2⟩
    rcases h3 with ⟨hl3, hu3⟩
    repeat' apply And.intro
    all_goals linarith

def gamma19 (b c e f : ℝ) : Row → ℝ := gamma (vec b e e e) (vec c f f f)

theorem D19_eq_rows (b c e f : ℝ) (hce : c ≤ e) :
    D19 b c e f = {t | ∀ q, (∑ i, C q i * t i) ≤ gamma19 b c e f q} := by
  ext t
  simp only [gamma19, rows_iff, D19, mem_ofPred_eq,
    Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
  norm_num [vec, Fin.cases]
  constructor
  · intro h
    rcases h with ⟨h0, h1, h2, h3, h4, h5, h6⟩
    repeat' apply And.intro
    all_goals linarith
  · rintro ⟨⟨h01, h12, h23⟩, h0, h1, h2, h3⟩
    rcases h0 with ⟨hl0, hu0⟩
    rcases h1 with ⟨hl1, hu1⟩
    rcases h2 with ⟨hl2, hu2⟩
    rcases h3 with ⟨hl3, hu3⟩
    repeat' apply And.intro
    all_goals linarith

noncomputable def closedPrimeK (s : Set Point) (R phi : ℝ) : ℝ :=
  ∑ p : Fin 4 → primeSlabPrimes R,
    primeSlabWeight R p * s.indicator (G phi) (gridCoordinates R p)

theorem integral_mask_literal (s : Set Point) (hs : MeasurableSet s)
    (hsub : s ⊆ continuousCube 4) (phi : ℝ) :
    (∫ t in s, G phi t * continuousDensity t) =
      ∫ t in continuousCube 4, s.indicator (G phi) t * continuousDensity t := by
  have h := setIntegral_indicator (μ := volume) (s := continuousCube 4)
    (f := fun t => G phi t * continuousDensity t) hs
  rw [inter_eq_right.mpr hsub] at h
  rw [← h]
  apply integral_congr_ae
  filter_upwards [] with t
  by_cases ht : t ∈ s <;> simp [ht]

theorem closedPrimeK_rows (g : Row → ℝ) (R phi : ℝ) :
    closedPrimeK {t | ∀ q, (∑ i, C q i * t i) ≤ g q} R phi =
      ∑ p : Fin 4 → primeSlabPrimes R, primeSlabWeight R p *
        (if ∀ q, (∑ i, C q i * gridCoordinates R p i) ≤ g q
          then HighNonunitLegal.G 2 phi (gridCoordinates R p) else 0) := by
  simp only [closedPrimeK, Set.indicator_apply, mem_ofPred_eq, G]

noncomputable def closedPrimeK16 (R c e phi : ℝ) : ℝ :=
  closedPrimeK (D16 c e) R phi

theorem K16_mask_literal {b c e f : ℝ} (hp : CompactParameters b c e f) (phi : ℝ) :
    K16 c e phi = ∫ t in continuousCube 4,
      (if ∀ q, (∑ i, C q i * t i) ≤ gamma16 c e q
        then HighNonunitLegal.G 2 phi t else 0) * continuousDensity t := by
  rw [K16, integral_mask_literal _ (D16_measurable c e) (D16_subset_cube hp),
    D16_eq_rows c e]
  simp only [Set.indicator_apply, mem_ofPred_eq, G]

noncomputable def closedPrimeK17 (R c e f phi : ℝ) : ℝ :=
  closedPrimeK (D17 c e f) R phi

theorem K17_mask_literal {b c e f : ℝ} (hp : CompactParameters b c e f) (phi : ℝ) :
    K17 c e f phi = ∫ t in continuousCube 4,
      (if ∀ q, (∑ i, C q i * t i) ≤ gamma17 c e f q
        then HighNonunitLegal.G 2 phi t else 0) * continuousDensity t := by
  rw [K17, integral_mask_literal _ (D17_measurable c e f) (D17_subset_cube hp),
    D17_eq_rows c e f]
  simp only [Set.indicator_apply, mem_ofPred_eq, G]

noncomputable def closedPrimeK18 (R c e f phi : ℝ) : ℝ :=
  closedPrimeK (D18 c e f) R phi

theorem K18_mask_literal {b c e f : ℝ} (hp : CompactParameters b c e f) (phi : ℝ) :
    K18 c e f phi = ∫ t in continuousCube 4,
      (if ∀ q, (∑ i, C q i * t i) ≤ gamma18 c e f q
        then HighNonunitLegal.G 2 phi t else 0) * continuousDensity t := by
  rw [K18, integral_mask_literal _ (D18_measurable c e f) (D18_subset_cube hp),
    D18_eq_rows c e f]
  simp only [Set.indicator_apply, mem_ofPred_eq, G]

noncomputable def closedPrimeK19 (R b c e f phi : ℝ) : ℝ :=
  closedPrimeK (D19 b c e f) R phi

theorem K19_mask_literal {b c e f : ℝ} (hp : CompactParameters b c e f) (phi : ℝ) :
    K19 b c e f phi = ∫ t in continuousCube 4,
      (if ∀ q, (∑ i, C q i * t i) ≤ gamma19 b c e f q
        then HighNonunitLegal.G 2 phi t else 0) * continuousDensity t := by
  rw [K19, integral_mask_literal _ (D19_measurable b c e f) (D19_subset_cube hp),
    D19_eq_rows b c e f hp.2.2.1]
  simp only [Set.indicator_apply, mem_ofPred_eq, G]

theorem closedPrimeK_four_uniform (Phi : ℝ) (hPhi : 2 ≤ Phi)
    (epsilon : ℝ) (he : 0 < epsilon) :
    ∃ T : ℝ, 1 < T ∧ ∀ R : ℝ, T ≤ R → ∀ phi : ℝ, phi ∈ Icc 2 Phi →
      ∀ b c e f : ℝ, CompactParameters b c e f →
        |closedPrimeK16 R c e phi - K16 c e phi| < epsilon ∧
        |closedPrimeK17 R c e f phi - K17 c e f phi| < epsilon ∧
        |closedPrimeK18 R c e f phi - K18 c e f phi| < epsilon ∧
        |closedPrimeK19 R b c e f phi - K19 b c e f phi| < epsilon := by
  obtain ⟨T, hT, h⟩ := HighNonunitMasked.uniform_finite_rows 3 2 C C_nonzero
    Phi hPhi epsilon he
  refine ⟨T, hT, ?_⟩
  intro R hR phi hphi b c e f hp
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [closedPrimeK16, D16_eq_rows c e,
      closedPrimeK_rows, K16_mask_literal hp]
    exact h R hR phi hphi (gamma16 c e)
  · rw [closedPrimeK17, D17_eq_rows c e f,
      closedPrimeK_rows, K17_mask_literal hp]
    exact h R hR phi hphi (gamma17 c e f)
  · rw [closedPrimeK18, D18_eq_rows c e f,
      closedPrimeK_rows, K18_mask_literal hp]
    exact h R hR phi hphi (gamma18 c e f)
  · rw [closedPrimeK19, D19_eq_rows b c e f hp.2.2.1,
      closedPrimeK_rows, K19_mask_literal hp]
    exact h R hR phi hphi (gamma19 b c e f)

end Wu2008DoubleSieve.FourPrimeContinuous

end
