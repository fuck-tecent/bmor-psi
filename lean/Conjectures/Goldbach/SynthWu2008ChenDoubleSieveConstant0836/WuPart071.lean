import Mathlib
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart067
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart068

-- Adapted from subfish-zhou/goldbach-lean, Apache-2.0.

section

-- Source: MathlibNt.Wu2008DoubleSieve.FirstFunctionalGainSource

namespace Wu2008DoubleSieve

open Set Real

open scoped Interval

open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne

theorem firstFunctionalGain_coefficient_eq_log {s t : ℝ}
    (hs : 2 ≤ s) (hs3 : s ≤ 3) (ht : 3 ≤ t) (ht5 : t ≤ 5) :
    wuUpperCoefficient s - wuUpperCoefficient t =
      -(∫ v in (2 : ℝ)..(t - 1), log (v - 1) / v) := by
  have hinitial (u : ℝ) (hu : 0 < u) (hu3 : u ≤ 3) : wuUpperCoefficient u = 1 := by
    unfold wuUpperCoefficient
    rw [jr1965F_eq_of_le_three hu3]
    field_simp [hu.ne', (exp_pos eulerMascheroniConstant).ne']
  have hrec := wuUpperCoefficient_sub_eq_integral (s := 3) (by norm_num) ht
  norm_num at hrec
  have hi : (∫ v in (2 : ℝ)..(t - 1), wuLowerCoefficient v / v) =
      ∫ v in (2 : ℝ)..(t - 1), log (v - 1) / v := by
    apply intervalIntegral.integral_congr
    intro v hv
    rw [uIcc_of_le (by linarith : (2 : ℝ) ≤ t - 1)] at hv
    have ha : wuLowerCoefficient v = log (v - 1) :=
      jr1965f_normalized_firstInterval hv.1 (by linarith [hv.2])
    change wuLowerCoefficient v / v = log (v - 1) / v
    rw [ha]
  rw [hi, hinitial 3 (by norm_num) le_rfl] at hrec
  rw [hinitial s (by linarith) hs3]
  linarith

noncomputable def firstFunctionalGainPsiOne (s t : ℝ) : ℝ :=
  -(∫ v in (2 : ℝ)..(t - 1), log (v - 1) / v) +
    (1 / 2) * (∫ u in (1 - 1 / s)..(1 - 1 / t),
      log (t * u - 1) / (u * (1 - u))) - omega3XIntegralEnvelope s t

theorem firstFunctionalGainPsi_eq_log (δ : ℝ) {s t : ℝ}
    (hs : 2 ≤ s) (hs3 : s ≤ 3) (ht : 3 ≤ t) (ht5 : t ≤ 5) :
    firstFunctionalGainPsi δ s t =
      -(∫ v in (2 : ℝ)..(t - 1), log (v - 1) / v) +
        (1 / 2) * (∫ u in (1 - 1 / s)..(1 - 1 / t),
          log (t * u - 1) / (u * (1 - u))) -
        omega3XIntegralEnvelope s t / (1 - 2 * δ) := by
  unfold firstFunctionalGainPsi
  rw [firstFunctionalGain_coefficient_eq_log hs hs3 ht ht5]

theorem firstFunctionalGainPsi_eq_source_sub_penalty {δ s t : ℝ}
    (hδhi : δ < 1 / 2)
    (hs : 2 ≤ s) (hs3 : s ≤ 3) (ht : 3 ≤ t) (ht5 : t ≤ 5) :
    firstFunctionalGainPsi δ s t = firstFunctionalGainPsiOne s t -
      (2 * δ / (1 - 2 * δ)) * omega3XIntegralEnvelope s t := by
  rw [firstFunctionalGainPsi_eq_log δ hs hs3 ht ht5]
  unfold firstFunctionalGainPsiOne
  field_simp [show 1 - 2 * δ ≠ 0 by linarith]
  ring

theorem wuImprovementLimit_firstFunctionalGain_source {δ s t : ℝ}
    (hδ : 0 < δ) (hδhi : δ ≤ 1 / 10)
    (hs : 2 ≤ s) (hs3 : s ≤ 3) (ht : 3 ≤ t) (ht5 : t ≤ 5)
    (hratio : 2 ≤ t - t / s) :
    firstFunctionalGainPsiOne s t -
        (2 * δ / (1 - 2 * δ)) * omega3XIntegralEnvelope s t +
      wuImprovementLimit true δ t +
      (1 / 2) * (∫ u in (1 - 1 / s)..(1 - 1 / t),
        wuImprovementLimit false δ (t * u) / (u * (1 - u))) ≤
      wuImprovementLimit true δ s := by
  rw [← firstFunctionalGainPsi_eq_source_sub_penalty (by linarith) hs hs3 ht ht5]
  exact wuImprovementLimit_firstFunctionalGain hδ hδhi hs hs3 ht ht5 hratio

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalUnitFinite

namespace Wu2008DoubleSieve

open Finset Real

open scoped Classical

set_option maxHeartbeats 800000 in

def secondFunctionalUnitEncode (x : Sigma fun _ : Gamma16Profile => ℕ) :
    Sigma fun _ : ℕ => ℕ × ℕ × ℕ × ℕ :=
  ⟨x.1.1, x.1.2.1, x.1.2.2.1, x.1.2.2.2.1, x.2⟩

set_option maxHeartbeats 800000 in

theorem secondFunctionalUnitEncode_injOn :
    Set.InjOn secondFunctionalUnitEncode {x | x.1.2.2.2.2 = 1} := by
  rintro ⟨⟨d, p3, p2, p1, n⟩, p4⟩ hn ⟨⟨e, q3, q2, q1, m⟩, q4⟩ hm he
  change n = 1 at hn
  change m = 1 at hm
  have hd := congrArg Sigma.fst he
  have hp := congrArg (fun x : Sigma fun _ : ℕ => ℕ × ℕ × ℕ × ℕ => x.2) he
  change d = e at hd
  simp only [secondFunctionalUnitEncode, Prod.mk.injEq] at hp
  rcases hp with ⟨h3, h2, h1, h4⟩
  subst e; subst q3; subst q2; subst q1; subst q4; subst n; subst m
  rfl

set_option maxHeartbeats 800000 in

theorem secondFunctionalUnit_weighted_cube {i : ℕ} (W : Fin i → Finset ℕ)
    (P : Finset Gamma16Profile) (F : Gamma16Profile → Finset ℕ) (H : ℕ → ℝ)
    (hP : ∀ c ∈ P, c.2.2.2.2 = 1 →
      c.1 ∈ boxConvolutionSupport W ∧
      (0 < c.2.1 ∧ (c.2.1 : ℝ) ≤ H c.1) ∧
      (0 < c.2.2.1 ∧ (c.2.2.1 : ℝ) ≤ H c.1) ∧
      (0 < c.2.2.2.1 ∧ (c.2.2.2.1 : ℝ) ≤ H c.1))
    (hF : ∀ c ∈ P, c.2.2.2.2 = 1 → ∀ p ∈ F c, 0 < p ∧ (p : ℝ) ≤ H c.1) :
    (∑ c ∈ P.filter (fun c => c.2.2.2.2 = 1),
      (convolutionCoeff W c.1 : ℝ) * (F c).card) ≤
      ∑ d ∈ boxConvolutionSupport W, (convolutionCoeff W d : ℝ) * (⌊H d⌋₊ : ℝ) ^ 4 := by
  let A := (P.filter (fun c => c.2.2.2.2 = 1)).sigma F
  let J := fun d => Icc 1 ⌊H d⌋₊
  let B := (boxConvolutionSupport W).sigma fun d => J d ×ˢ (J d ×ˢ (J d ×ˢ J d))
  have hsub : A.image secondFunctionalUnitEncode ⊆ B := by
    intro y hy
    obtain ⟨⟨c, p⟩, hx, rfl⟩ := mem_image.mp hy
    obtain ⟨hc, hp⟩ := mem_sigma.mp hx
    obtain ⟨hc, hn⟩ := mem_filter.mp hc
    obtain ⟨hd, h3, h2, h1⟩ := hP c hc hn
    have h4 := hF c hc hn p hp
    exact mem_sigma.mpr ⟨hd, mem_product.mpr
      ⟨mem_Icc.mpr ⟨h3.1, Nat.le_floor h3.2⟩, mem_product.mpr
      ⟨mem_Icc.mpr ⟨h2.1, Nat.le_floor h2.2⟩, mem_product.mpr
      ⟨mem_Icc.mpr ⟨h1.1, Nat.le_floor h1.2⟩,
       mem_Icc.mpr ⟨h4.1, Nat.le_floor h4.2⟩⟩⟩⟩⟩
  have hinj : Set.InjOn secondFunctionalUnitEncode A := by
    intro x hx y hy he
    exact secondFunctionalUnitEncode_injOn
      (mem_filter.mp (mem_sigma.mp hx).1).2
      (mem_filter.mp (mem_sigma.mp hy).1).2 he
  calc
    _ = ∑ x ∈ A, (convolutionCoeff W x.1.1 : ℝ) := by
      simp only [A, sum_sigma, sum_const, nsmul_eq_mul]
      apply sum_congr rfl
      intro c _
      ring
    _ = ∑ y ∈ A.image secondFunctionalUnitEncode, (convolutionCoeff W y.1 : ℝ) :=
      by
        rw [sum_image hinj]
        rfl
    _ ≤ ∑ y ∈ B, (convolutionCoeff W y.1 : ℝ) :=
      sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.cast_nonneg _)
    _ = _ := by
      simp only [B, J, sum_sigma, sum_const, nsmul_eq_mul, card_product,
        Nat.card_Icc, Nat.add_sub_cancel, Nat.cast_mul]
      apply sum_congr rfl
      intro d _
      ring

set_option maxHeartbeats 800000 in

theorem secondFunctionalUnit_cube_rpow {Q s : ℝ} (hQ : 0 ≤ Q)
    (hs : 0 < s) (hs4 : s ≤ 4) {d : ℕ} (hd : 0 < d) :
    (⌊(Q / d) ^ (1 / s)⌋₊ : ℝ) ^ 4 ≤ Q ^ (4 / s) / d := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have ha : 1 ≤ 4 / s := (le_div_iff₀ hs).mpr (by linarith)
  calc
    _ ≤ ((Q / d) ^ (1 / s)) ^ (4 : ℕ) := by
      gcongr
      exact Nat.floor_le (rpow_nonneg (div_nonneg hQ hd0.le) _)
    _ = (Q / d) ^ (4 / s) := by
      rw [← rpow_natCast, ← rpow_mul (div_nonneg hQ hd0.le)]
      congr 1
      norm_num
      ring
    _ = Q ^ (4 / s) / (d : ℝ) ^ (4 / s) := div_rpow hQ hd0.le _
    _ ≤ _ := by
      apply div_le_div_of_nonneg_left (rpow_nonneg hQ _) hd0
      simpa only [rpow_one] using rpow_le_rpow_of_exponent_le hd1 ha

set_option maxHeartbeats 800000 in

theorem secondFunctionalUnit_mass_le {i : ℕ} (W : Fin i → Finset ℕ)
    (P : Finset Gamma16Profile) (F : Gamma16Profile → Finset ℕ) {Q s : ℝ}
    (hQ : 0 ≤ Q) (hs : 2 < s) (hs3 : s ≤ 3)
    (hd : ∀ d ∈ boxConvolutionSupport W, 0 < d)
    (hP : ∀ c ∈ P, c.2.2.2.2 = 1 →
      c.1 ∈ boxConvolutionSupport W ∧
      (0 < c.2.1 ∧ (c.2.1 : ℝ) ≤ (Q / c.1) ^ (1 / s)) ∧
      (0 < c.2.2.1 ∧ (c.2.2.1 : ℝ) ≤ (Q / c.1) ^ (1 / s)) ∧
      (0 < c.2.2.2.1 ∧ (c.2.2.2.1 : ℝ) ≤ (Q / c.1) ^ (1 / s)))
    (hF : ∀ c ∈ P, c.2.2.2.2 = 1 → ∀ p ∈ F c,
      0 < p ∧ (p : ℝ) ≤ (Q / c.1) ^ (1 / s)) :
    (∑ c ∈ P.filter (fun c => c.2.2.2.2 = 1),
      (convolutionCoeff W c.1 : ℝ) * (F c).card) ≤
      Q ^ (4 / s) * boxConvolutionReciprocalMass W := by
  refine (secondFunctionalUnit_weighted_cube W P F (fun d => (Q / d) ^ (1 / s)) hP hF).trans ?_
  unfold boxConvolutionReciprocalMass
  rw [mul_sum]
  apply sum_le_sum
  intro d hdm
  calc
    _ ≤ (convolutionCoeff W d : ℝ) * (Q ^ (4 / s) / d) :=
      mul_le_mul_of_nonneg_left
        (secondFunctionalUnit_cube_rpow hQ (by linarith) (by linarith) (hd d hdm))
        (Nat.cast_nonneg _)
    _ = _ := by ring

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalUnitPayment

namespace Wu2008DoubleSieve

open Finset Real Filter

open scoped Classical

theorem secondFunctionalUnit_beta_pos {δ s : ℝ} (hδ : 0 < δ) (hs : 2 < s) :
    0 < 1 - 4 * (1 / 2 - δ) / s := by
  have hs0 : 0 < s := by linarith
  have h : 4 * (1 / 2 - δ) / s < 1 := (div_lt_one hs0).mpr (by linarith)
  linarith

theorem secondFunctionalUnit_envelope_eq {N : ℕ} (hN : 0 < N) (δ s : ℝ) :
    ((N : ℝ) ^ (1 / 2 - δ)) ^ (4 / s) =
      (N : ℝ) / (N : ℝ) ^ (1 - 4 * (1 / 2 - δ) / s) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  rw [← rpow_mul hN0.le]
  calc
    _ = (N : ℝ) ^ (1 - (1 - 4 * (1 / 2 - δ) / s)) := by congr 1; ring
    _ = _ := by rw [rpow_sub hN0, rpow_one]

theorem secondFunctionalUnit_log_budget {δ s η : ℝ}
    (hδ : 0 < δ) (hs : 2 < s) (hη : 0 < η) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N →
      ((N : ℝ) ^ (1 / 2 - δ)) ^ (4 / s) ≤ η * ((N : ℝ) / log N) := by
  have hb := secondFunctionalUnit_beta_pos hδ hs
  obtain ⟨T, hT⟩ := eventually_atTop.mp (box_eventually_log_power_budget 1 (inv_pos.mpr hη) hb)
  refine ⟨max 4 T, le_max_left _ _, ?_⟩
  intro N hN
  have hN4 : 4 ≤ N := (le_max_left _ _).trans hN
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hlog : 0 < log (N : ℝ) := log_pos (by exact_mod_cast (show 1 < N by omega))
  have hpay := hT N ((le_max_right _ _).trans hN)
  simp only [pow_one] at hpay
  have hden : log (N : ℝ) ≤ η * (N : ℝ) ^ (1 - 4 * (1 / 2 - δ) / s) := by
    calc
      _ = η * (η⁻¹ * log (N : ℝ)) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hpay hη.le
  rw [secondFunctionalUnit_envelope_eq (by omega) δ s]
  apply (div_le_iff₀ (rpow_pos_of_pos hN0 _)).mpr
  apply (le_of_eq (show (N : ℝ) = ((N : ℝ) / log N) * log N by field_simp)).trans
  calc
    _ ≤ ((N : ℝ) / log N) * (η * (N : ℝ) ^ (1 - 4 * (1 / 2 - δ) / s)) :=
      mul_le_mul_of_nonneg_left hden (div_nonneg hN0.le hlog.le)
    _ = _ := by ring

theorem secondFunctionalUnit_common_payment (k : ℕ) {δ s K ε : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1 / 2) (hs : 2 < s)
    (hK : 0 ≤ K) (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → ∀ i : ℕ, ∀ Δ : ℝ, ∀ V : Fin i → ℝ,
      wuSourceBox k δ N i Δ V →
      let W := convolutionWuWindows N Δ V
      let E := ((N : ℝ) ^ (1 / 2 - δ)) ^ (4 / s) * boxConvolutionReciprocalMass W
      E ≤ ε * ((N : ℝ) / log N) * boxConvolutionReciprocalMass W ∧
      E * (K * wuSingularSeries N / log N) ≤
        ε * boxTheta N ((N : ℝ) ^ (1 / 2 - δ)) W ∧
      E ≤ ε * boxTheta N ((N : ℝ) ^ (1 / 2 - δ)) W := by
  let η := ε / (K + 1)
  have hη : 0 < η := div_pos hε (by linarith)
  have hηε : η ≤ ε := div_le_self hε.le (by linarith)
  have hηK : η * K / 2 ≤ ε := by
    have h : η * K ≤ ε := by
      apply (le_of_eq (show η * K = ε * (K / (K + 1)) by dsimp [η]; ring)).trans
      exact mul_le_of_le_one_right hε.le ((div_le_one (by linarith)).mpr (by linarith))
    linarith
  obtain ⟨T₁, hT₁4, hT₁⟩ := secondFunctionalUnit_log_budget hδ hs hη
  obtain ⟨T₂, hT₂4, hT₂⟩ := omega3_power_mass_relative k hδ hδhi hε
    (show (0 : ℝ) < 1 by norm_num) (secondFunctionalUnit_beta_pos hδ hs)
  refine ⟨max T₁ T₂, hT₁4.trans (le_max_left _ _), ?_⟩
  intro N hN i Δ V hb
  dsimp only
  have hN4 : 4 ≤ N := hT₂4.trans ((le_max_right _ _).trans hN)
  have hmass : 0 ≤ boxConvolutionReciprocalMass (convolutionWuWindows N Δ V) :=
    sum_nonneg fun d _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg d)
  have hlog : 0 < log (N : ℝ) := log_pos (by exact_mod_cast (show 1 < N by omega))
  have hdens : 0 ≤ K * wuSingularSeries N / log N :=
    div_nonneg (mul_nonneg hK (wuSingularSeries_pos N (by omega)).le) hlog.le
  have hsmall := mul_le_mul_of_nonneg_right (hT₁ N ((le_max_left _ _).trans hN)) hmass
  have hC0 := (wuSingularSeries_pos N (show 0 < N by omega)).le
  have htheta0 : 0 ≤ boxTheta N ((N : ℝ) ^ (1 / 2 - δ)) (convolutionWuWindows N Δ V) :=
    (by positivity : (0 : ℝ) ≤ 2 * wuSingularSeries N * (N : ℝ) / log N ^ 2 *
      boxConvolutionReciprocalMass (convolutionWuWindows N Δ V)).trans
        (omega3_source_theta_lower_singular hN4 hδ hδhi hb)
  refine ⟨hsmall.trans ?_, (mul_le_mul_of_nonneg_right hsmall hdens).trans ?_, ?_⟩
  · gcongr
  · exact (omega3X_scaled_error_le hN4 hδ hδhi hb hη.le hK).trans
      (mul_le_mul_of_nonneg_right hηK htheta0)
  · have hh := hT₂ N ((le_max_right _ _).trans hN) i Δ V hb
    rw [secondFunctionalUnit_envelope_eq (by omega) δ s]
    simpa only [one_mul] using hh

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalFourPrimeUnitFinite

namespace Wu2008DoubleSieve

open Finset

open scoped Classical

noncomputable def secondFunctionalFourPrimeUnitCarrier (N d : ℕ) (l : List ℕ) : Finset ℕ :=
  (secondFunctionalMotherPrefixCarrier N d l).filter fun ell => N - ell = d * l.prod

noncomputable def secondFunctionalFourPrimeNonunitCarrier (N d : ℕ) (l : List ℕ) : Finset ℕ :=
  (secondFunctionalMotherPrefixCarrier N d l).filter fun ell => N - ell ≠ d * l.prod

theorem secondFunctionalFourPrimeUnit_partition (N d : ℕ) (l : List ℕ) :
    (secondFunctionalFourPrimeUnitCarrier N d l).card +
      (secondFunctionalFourPrimeNonunitCarrier N d l).card =
      (secondFunctionalMotherPrefixCarrier N d l).card := by
  exact Finset.card_filter_add_card_filter_not _

theorem secondFunctionalFourPrimeUnit_unique {N d ell ell' : ℕ} {l : List ℕ}
    (h : ell ∈ secondFunctionalFourPrimeUnitCarrier N d l)
    (h' : ell' ∈ secondFunctionalFourPrimeUnitCarrier N d l)
    (hle : ell ≤ N) (hle' : ell' ≤ N) : ell = ell' := by
  have he := (mem_filter.mp h).2
  have he' := (mem_filter.mp h').2
  omega

namespace FourPrimeUnit

def word (j : Fin 4) : List ℕ :=
  match j with
  | ⟨0, _⟩ => [2,2,2,2]
  | ⟨1, _⟩ => [2,2,2,3]
  | ⟨2, _⟩ => [2,2,3,3]
  | ⟨3, _⟩ => [1,3,3,3]

theorem word_length (j : Fin 4) : (word j).length = 4 := by
  fin_cases j <;> rfl

theorem word_last (j : Fin 4) : (word j).getD 3 0 = 2 ∨ (word j).getD 3 0 = 3 := by
  fin_cases j <;> simp [word]

noncomputable def prefixTerm (unit : Bool) (N d : ℕ)
    (a b c e f : ℝ) (cs : List ℕ) : ℝ :=
  ∑ l ∈ secondFunctionalMotherTuples (primeWindow N a f) cs.length,
    if l.map (secondFunctionalMotherColour b c e) = cs then
      (if unit then (secondFunctionalFourPrimeUnitCarrier N d l).card
        else (secondFunctionalFourPrimeNonunitCarrier N d l).card : ℕ) else 0

theorem prefix_partition (N d : ℕ) (a b c e f : ℝ) (cs : List ℕ) :
    prefixTerm true N d a b c e f cs + prefixTerm false N d a b c e f cs =
      secondFunctionalMotherPrefixTerm N d N a b c e f cs := by
  unfold prefixTerm secondFunctionalMotherPrefixTerm
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro l _
  by_cases h : l.map (secondFunctionalMotherColour b c e) = cs
  · simp only [h, ite_true, Bool.false_eq_true, ite_false]
    exact_mod_cast secondFunctionalFourPrimeUnit_partition N d l
  · simp [h]

theorem gamma_partition (N d : ℕ) (a b c e f : ℝ) (j : Fin 4) :
    prefixTerm true N d a b c e f (word j) +
      prefixTerm false N d a b c e f (word j) =
      secondFunctionalMotherGamma N d N a b c e f (16 + j.val) := by
  rw [prefix_partition]
  fin_cases j <;> simp [word, secondFunctionalMotherGamma, secondFunctionalMotherGammaWords]

noncomputable def labels {i : ℕ} (N : ℕ) (W : Fin i → Finset ℕ)
    (a b c e f : ℕ → ℝ) (cs : List ℕ) : Finset (Σ _ : ℕ, Σ _ : List ℕ, ℕ) :=
  (boxConvolutionSupport W).sigma fun d =>
    ((secondFunctionalMotherTuples (primeWindow N (a d) (f d)) cs.length).filter
      fun l => l.map (secondFunctionalMotherColour (b d) (c d) (e d)) = cs).sigma
      (secondFunctionalFourPrimeUnitCarrier N d)

def encode (x : Σ _ : ℕ, Σ _ : List ℕ, ℕ) : Σ _ : Gamma16Profile, ℕ :=
  ⟨⟨x.1, x.2.1.getD 2 0, x.2.1.getD 1 0, x.2.1.getD 0 0, 1⟩,
    x.2.1.getD 3 0⟩

theorem carrier_le {N d ell : ℕ} {l : List ℕ}
    (h : ell ∈ secondFunctionalFourPrimeUnitCarrier N d l) : ell ≤ N := by
  have h' := (mem_filter.mp (mem_filter.mp h).1).1
  exact Nat.le_of_lt_succ (mem_range.mp h')

theorem encode_injOn {i N : ℕ} {W : Fin i → Finset ℕ}
    {a b c e f : ℕ → ℝ} {cs : List ℕ} (hlen : cs.length = 4) :
    Set.InjOn encode (labels N W a b c e f cs) := by
  rintro ⟨d,l,ell⟩ hx ⟨d',l',ell'⟩ hy he
  obtain ⟨_, hx⟩ := mem_sigma.mp hx
  obtain ⟨hl, hell⟩ := mem_sigma.mp hx
  obtain ⟨_, hy⟩ := mem_sigma.mp hy
  obtain ⟨hl', hell'⟩ := mem_sigma.mp hy
  have len := ((secondFunctionalMother_tuple_mem _ _ _).mp (mem_filter.mp hl).1).1
  have len' := ((secondFunctionalMother_tuple_mem _ _ _).mp (mem_filter.mp hl').1).1
  rw [hlen] at len len'
  obtain ⟨p,q,r,t,rfl⟩ := List.length_eq_four.mp len
  obtain ⟨p',q',r',t',rfl⟩ := List.length_eq_four.mp len'
  have hd : d = d' := congrArg (fun x : Σ _ : Gamma16Profile, ℕ => x.1.1) he
  have hp : p = p' := congrArg (fun x : Σ _ : Gamma16Profile, ℕ => x.1.2.2.2.1) he
  have hq : q = q' := congrArg (fun x : Σ _ : Gamma16Profile, ℕ => x.1.2.2.1) he
  have hr : r = r' := congrArg (fun x : Σ _ : Gamma16Profile, ℕ => x.1.2.1) he
  have ht : t = t' := congrArg (fun x : Σ _ : Gamma16Profile, ℕ => x.2) he
  subst d'; subst p'; subst q'; subst r'; subst t'
  have heq := secondFunctionalFourPrimeUnit_unique hell hell' (carrier_le hell) (carrier_le hell')
  change ell = ell' at heq
  subst ell'
  rfl

noncomputable def profiles {i : ℕ} (N : ℕ) (W : Fin i → Finset ℕ)
    (a b c e f : ℕ → ℝ) (cs : List ℕ) : Finset Gamma16Profile :=
  (boxConvolutionSupport W).sigma fun d =>
    (primeWindow N (a d) (f d)).sigma fun p3 =>
    (primeWindow N (a d) (f d)).sigma fun p2 =>
    (primeWindow N (a d) (f d)).sigma fun p1 =>
    ({1} : Finset ℕ).filter fun n => p1 < p2 ∧ p2 < p3 ∧
      [p1,p2,p3].map (secondFunctionalMotherColour (b d) (c d) (e d)) = cs.take 3 ∧
      gamma16Cofactor ⟨d,p3,p2,p1,n⟩ * p3 ≤ N

noncomputable def fibre (N : ℕ) (c e f : ℕ → ℝ) (cs : List ℕ)
    (x : Gamma16Profile) : Finset ℕ :=
  (range (N+1)).filter fun p => p.Prime ∧ x.2.1 < p ∧
    (if cs.getD 3 0 = 2 then c x.1 else e x.1) ≤ (p : ℝ) ∧
    (p : ℝ) ≤ (if cs.getD 3 0 = 2 then e x.1 else f x.1) ∧
    gamma16Cofactor x * p ≤ N

theorem mem_profiles {i N d p1 p2 p3 n : ℕ} {W : Fin i → Finset ℕ}
    {a b c e f : ℕ → ℝ} {cs : List ℕ} :
    (⟨d,p3,p2,p1,n⟩ : Gamma16Profile) ∈ profiles N W a b c e f cs ↔
    d ∈ boxConvolutionSupport W ∧ p3 ∈ primeWindow N (a d) (f d) ∧
    p2 ∈ primeWindow N (a d) (f d) ∧ p1 ∈ primeWindow N (a d) (f d) ∧
    n = 1 ∧ p1 < p2 ∧ p2 < p3 ∧
    [p1,p2,p3].map (secondFunctionalMotherColour (b d) (c d) (e d)) = cs.take 3 ∧
    gamma16Cofactor ⟨d,p3,p2,p1,n⟩ * p3 ≤ N := by
  simp only [profiles, mem_sigma, mem_filter, mem_singleton]

theorem inclusion {i N : ℕ} {W : Fin i → Finset ℕ}
    {a b c e f : ℕ → ℝ} (hdpos : ∀ d ∈ boxConvolutionSupport W, 0 < d)
    (j : Fin 4) :
    (labels N W a b c e f (word j)).image encode ⊆
      (profiles N W a b c e f (word j)).sigma (fibre N c e f (word j)) := by
  intro y hy
  obtain ⟨⟨d,l,ell⟩, hx, rfl⟩ := mem_image.mp hy
  obtain ⟨hd, hx⟩ := mem_sigma.mp hx
  obtain ⟨hl, hell⟩ := mem_sigma.mp hx
  obtain ⟨htup,hcol⟩ := mem_filter.mp hl
  obtain ⟨hlen,hord,hm⟩ := (secondFunctionalMother_tuple_mem _ _ _).mp htup
  rw [word_length] at hlen
  obtain ⟨p1,p2,p3,p4,rfl⟩ := List.length_eq_four.mp hlen
  have h1 := hm p1 (by simp)
  have h2 := hm p2 (by simp)
  have h3 := hm p3 (by simp)
  have h4 := hm p4 (by simp)
  have ho : p1 < p2 ∧ p2 < p3 ∧ p3 < p4 := by
    simp [List.pairwise_cons] at hord
    exact ⟨hord.1.1, hord.2.1.1, hord.2.2⟩
  have hprod : gamma16Cofactor ⟨d,p3,p2,p1,1⟩ * p4 = N-ell := by
    have heq := (mem_filter.mp hell).2
    simpa [gamma16Cofactor, mul_assoc] using heq.symm
  have hcap : gamma16Cofactor ⟨d,p3,p2,p1,1⟩ * p4 ≤ N := by
    rw [hprod]
    exact Nat.sub_le _ _
  have hpref : [p1,p2,p3].map (secondFunctionalMotherColour (b d) (c d) (e d)) =
      (word j).take 3 := by
    rw [← hcol]
    rfl
  have hlast : secondFunctionalMotherColour (b d) (c d) (e d) p4 =
      (word j).getD 3 0 := by rw [← hcol]; rfl
  have hlower : (if (word j).getD 3 0 = 2 then c d else e d) ≤ (p4 : ℝ) := by
    rcases word_last j with h | h <;> rw [h] at hlast ⊢
    · simp only [ite_true]
      unfold secondFunctionalMotherColour at hlast
      split_ifs at hlast <;> first | omega | linarith
    · simp only [show (3 : ℕ) ≠ 2 by omega, ite_false]
      unfold secondFunctionalMotherColour at hlast
      split_ifs at hlast <;> first | omega | linarith
  have hupper : (p4 : ℝ) ≤ (if (word j).getD 3 0 = 2 then e d else f d) := by
    split_ifs with hh
    · rw [hh] at hlast
      unfold secondFunctionalMotherColour at hlast
      split_ifs at hlast <;> first | omega | linarith
    · exact (mem_primeWindow.mp h4).2.2.2.le
  apply mem_sigma.mpr
  refine ⟨mem_profiles.mpr ⟨hd,h3,h2,h1,rfl,ho.1,ho.2.1,hpref,?_⟩, ?_⟩
  · exact (Nat.mul_le_mul_left _ ho.2.2.le).trans hcap
  · apply mem_filter.mpr
    refine ⟨mem_range.mpr ?_, (mem_primeWindow.mp h4).1, ho.2.2, hlower,hupper,hcap⟩
    have hco : 0 < gamma16Cofactor ⟨d,p3,p2,p1,1⟩ := by
      simp only [gamma16Cofactor, mul_one]
      exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (hdpos d hd)
        (mem_primeWindow.mp h1).1.pos) (mem_primeWindow.mp h2).1.pos)
        (mem_primeWindow.mp h3).1.pos
    exact Nat.lt_succ_of_le ((Nat.le_mul_of_pos_left _ hco).trans hcap)

noncomputable def source {i : ℕ} (N : ℕ) (W : Fin i → Finset ℕ)
    (a b c e f : ℕ → ℝ) (cs : List ℕ) : ℝ :=
  ∑ d ∈ boxConvolutionSupport W, (convolutionCoeff W d : ℝ) *
    prefixTerm true N d (a d) (b d) (c d) (e d) (f d) cs

noncomputable def envelope {i : ℕ} (N : ℕ) (W : Fin i → Finset ℕ)
    (a b c e f : ℕ → ℝ) (cs : List ℕ) : ℝ :=
  ∑ x ∈ profiles N W a b c e f cs,
    (convolutionCoeff W x.1 : ℝ) * (fibre N c e f cs x).card

theorem source_labels {i : ℕ} (N : ℕ) (W : Fin i → Finset ℕ)
    (a b c e f : ℕ → ℝ) (cs : List ℕ) :
    source N W a b c e f cs =
      ∑ x ∈ labels N W a b c e f cs, (convolutionCoeff W x.1 : ℝ) := by
  simp only [source, labels, sum_sigma]
  simp only [prefixTerm, sum_const, nsmul_eq_mul, ite_true, sum_filter, mul_sum]
  apply sum_congr rfl
  intro d _
  apply sum_congr rfl
  intro l _
  split_ifs <;> ring

theorem source_le_envelope {i N : ℕ} {W : Fin i → Finset ℕ}
    {a b c e f : ℕ → ℝ} (hdpos : ∀ d ∈ boxConvolutionSupport W, 0 < d)
    (j : Fin 4) : source N W a b c e f (word j) ≤ envelope N W a b c e f (word j) := by
  rw [source_labels]
  calc
    _ = ∑ y ∈ (labels N W a b c e f (word j)).image encode,
        (convolutionCoeff W y.1.1 : ℝ) := by
      rw [sum_image (encode_injOn (word_length j))]
      rfl
    _ ≤ ∑ y ∈ (profiles N W a b c e f (word j)).sigma (fibre N c e f (word j)),
        (convolutionCoeff W y.1.1 : ℝ) :=
      sum_le_sum_of_subset_of_nonneg (inclusion hdpos j) (fun _ _ _ => Nat.cast_nonneg _)
    _ = _ := by
      simp only [sum_sigma, sum_const, nsmul_eq_mul, envelope]
      apply sum_congr rfl
      intro x _
      ring

theorem profiles_unit {i N : ℕ} {W : Fin i → Finset ℕ}
    {a b c e f : ℕ → ℝ} {cs : List ℕ} {x : Gamma16Profile}
    (hx : x ∈ profiles N W a b c e f cs) : x.2.2.2.2 = 1 := by
  rcases x with ⟨d,p3,p2,p1,n⟩
  exact (mem_profiles.mp hx).2.2.2.2.1

theorem profiles_filter {i : ℕ} (N : ℕ) (W : Fin i → Finset ℕ)
    (a b c e f : ℕ → ℝ) (cs : List ℕ) :
    (profiles N W a b c e f cs).filter (fun x => x.2.2.2.2 = 1) =
      profiles N W a b c e f cs := filter_eq_self.mpr (fun _ hx => profiles_unit hx)

theorem profiles_geometry {i N : ℕ} {W : Fin i → Finset ℕ}
    {a b c e f : ℕ → ℝ} {cs : List ℕ} {x : Gamma16Profile}
    (hx : x ∈ profiles N W a b c e f cs) :
    x.1 ∈ boxConvolutionSupport W ∧
    (0 < x.2.1 ∧ (x.2.1 : ℝ) ≤ f x.1) ∧
    (0 < x.2.2.1 ∧ (x.2.2.1 : ℝ) ≤ f x.1) ∧
    (0 < x.2.2.2.1 ∧ (x.2.2.2.1 : ℝ) ≤ f x.1) := by
  rcases x with ⟨d,p3,p2,p1,n⟩
  obtain ⟨hd,h3,h2,h1,_⟩ := mem_profiles.mp hx
  exact ⟨hd, ⟨(mem_primeWindow.mp h3).1.pos, (mem_primeWindow.mp h3).2.2.2.le⟩,
    ⟨(mem_primeWindow.mp h2).1.pos, (mem_primeWindow.mp h2).2.2.2.le⟩,
    ⟨(mem_primeWindow.mp h1).1.pos, (mem_primeWindow.mp h1).2.2.2.le⟩⟩

theorem fibre_geometry {N : ℕ} {c e f : ℕ → ℝ} {cs : List ℕ}
    {x : Gamma16Profile} {p : ℕ} (hef : e x.1 ≤ f x.1)
    (hp : p ∈ fibre N c e f cs x) : 0 < p ∧ (p : ℝ) ≤ f x.1 := by
  obtain ⟨_,hprime,_,_,hhi,_⟩ := mem_filter.mp hp
  refine ⟨hprime.pos, ?_⟩
  split_ifs at hhi
  · exact hhi.trans hef
  · exact hhi

end FourPrimeUnit

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalHighUnitSourceCore

open scoped BigOperators Classical

namespace Wu2008DoubleSieve.HighUnitSource

open Finset SecondFunctionalUnitPrimeFibre LiLiuPrereqBuchstab

def word20 : List ℕ := [2,3,3,3,3]

def word21 : List ℕ := [3,3,3,3,3,3]

theorem partition20 (N d : ℕ) (a B c e f : ℝ) :
    FourPrimeUnit.prefixTerm true N d a B c e f word20 +
      FourPrimeUnit.prefixTerm false N d a B c e f word20 =
      secondFunctionalMotherGamma N d N a B c e f 20 := by
  rw [FourPrimeUnit.prefix_partition]
  simp [secondFunctionalMotherGamma, secondFunctionalMotherGammaWords, word20]

theorem partition21 (N d : ℕ) (a B c e f : ℝ) :
    FourPrimeUnit.prefixTerm true N d a B c e f word21 +
      FourPrimeUnit.prefixTerm false N d a B c e f word21 =
      secondFunctionalMotherGamma N d N a B c e f 21 := by
  rw [FourPrimeUnit.prefix_partition]
  simp [secondFunctionalMotherGamma, secondFunctionalMotherGammaWords, word21]

noncomputable def atoms (N d : ℕ) (a B c e f : ℝ) (cs : List ℕ) :
    Finset (Σ _ : List ℕ, ℕ) :=
  ((secondFunctionalMotherTuples (primeWindow N a f) cs.length).filter
    fun l => l.map (secondFunctionalMotherColour B c e) = cs).sigma
    (secondFunctionalFourPrimeUnitCarrier N d)

theorem atoms_card (N d : ℕ) (a B c e f : ℝ) (cs : List ℕ) :
    ((atoms N d a B c e f cs).card : ℝ) =
      FourPrimeUnit.prefixTerm true N d a B c e f cs := by
  simp [atoms, card_sigma, sum_filter, FourPrimeUnit.prefixTerm]

def fullList {n : ℕ} {R : ℝ} (y : Σ _ : Fin n → primeSlabPrimes R, ℕ) : List ℕ :=
  List.ofFn (fun j => (y.1 j).val) ++ [y.2]

theorem atoms_unique {N d : ℕ} {a B c e f : ℝ} {cs : List ℕ}
    {x x' : Σ _ : List ℕ, ℕ}
    (hx : x ∈ atoms N d a B c e f cs) (hx' : x' ∈ atoms N d a B c e f cs)
    (hl : x.1 = x'.1) : x = x' := by
  rcases x with ⟨l,ell⟩
  rcases x' with ⟨l',ell'⟩
  dsimp at hl
  subst l'
  have h := (mem_sigma.mp hx).2
  have h' := (mem_sigma.mp hx').2
  have he := secondFunctionalFourPrimeUnit_unique h h'
    (FourPrimeUnit.carrier_le h) (FourPrimeUnit.carrier_le h')
  change ell = ell' at he
  subst ell'
  rfl

theorem injection_of_geometry {N d n : ℕ} {a B c e f R : ℝ} {cs : List ℕ}
    (S : Finset (Fin n → primeSlabPrimes R)) (j : Fin n)
    (geometry : ∀ x ∈ atoms N d a B c e f cs,
      ∃ y ∈ S.sigma (fun g => physical (prefixProduct g) ((N : ℝ)/d) (g j).val f),
        fullList y = x.1) :
    ∃ E : (atoms N d a B c e f cs) ↪
        (S.sigma (fun g => physical (prefixProduct g) ((N : ℝ)/d) (g j).val f)),
      ∀ x, fullList (E x).val = x.val.1 := by
  let T := S.sigma (fun g => physical (prefixProduct g) ((N : ℝ)/d) (g j).val f)
  let chooseY (x : atoms N d a B c e f cs) : T :=
    ⟨(geometry x.val x.property).choose, (geometry x.val x.property).choose_spec.1⟩
  have hlist (x : atoms N d a B c e f cs) : fullList (chooseY x).val = x.val.1 :=
    (geometry x.val x.property).choose_spec.2
  have hinj : Function.Injective chooseY := by
    intro x x' he
    apply Subtype.ext
    apply atoms_unique x.property x'.property
    exact (hlist x).symm.trans ((congrArg (fun y : T => fullList y.val) he).trans (hlist x'))
  exact ⟨⟨chooseY,hinj⟩,hlist⟩

theorem count_of_geometry {N d n : ℕ} {a B c e f R : ℝ} {cs : List ℕ}
    (S : Finset (Fin n → primeSlabPrimes R)) (j : Fin n)
    (geometry : ∀ x ∈ atoms N d a B c e f cs,
      ∃ y ∈ S.sigma (fun g => physical (prefixProduct g) ((N : ℝ)/d) (g j).val f),
        fullList y = x.1) :
    FourPrimeUnit.prefixTerm true N d a B c e f cs ≤
      ∑ g ∈ S, ((physical (prefixProduct g) ((N : ℝ)/d) (g j).val f).card : ℝ) := by
  obtain ⟨E,_⟩ := injection_of_geometry S j geometry
  have hc := Fintype.card_le_of_injective E E.injective
  simp only [Fintype.card_coe] at hc
  rw [← atoms_card]
  have hc' : ((atoms N d a B c e f cs).card : ℝ) ≤
      (S.sigma (fun g => physical (prefixProduct g) ((N : ℝ)/d) (g j).val f)).card :=
    by exact_mod_cast hc
  simpa [card_sigma] using hc'

theorem colour_two {B c e : ℝ} {p : ℕ}
    (h : secondFunctionalMotherColour B c e p = 2) : c ≤ (p : ℝ) ∧ (p : ℝ) < e := by
  unfold secondFunctionalMotherColour at h
  split_ifs at h <;> first | omega | constructor <;> linarith

theorem colour_three {B c e : ℝ} {p : ℕ}
    (h : secondFunctionalMotherColour B c e p = 3) : e ≤ (p : ℝ) := by
  unfold secondFunctionalMotherColour at h
  split_ifs at h <;> first | omega | linarith

theorem slab_of_window {N p : ℕ} {R a t b : ℝ}
    (hR : 1 < R) (ht : 1/10 ≤ t) (hb : b ≤ 1/2)
    (hp : p ∈ primeWindow N a (R^b)) (hl : R^t ≤ (p : ℝ)) :
    p ∈ primeSlabPrimes R := by
  have hR0 : 0 ≤ R := le_trans (by norm_num) hR.le
  apply (mem_primesIcc (Real.rpow_nonneg hR0 _)).mpr
  exact ⟨(mem_primeWindow.mp hp).1,
    (Real.rpow_le_rpow_of_exponent_le hR.le ht).trans hl,
    (mem_primeWindow.mp hp).2.2.2.le.trans (Real.rpow_le_rpow_of_exponent_le hR.le hb)⟩

theorem physical_of_unit {N d ell n q : ℕ} {R H : ℝ}
    (hd : 0 < d) (hH : 0 ≤ H) (g : Fin n → primeSlabPrimes R) (j : Fin n)
    (hp : q.Prime) (hq : (g j).val < q) (hcap : (q : ℝ) ≤ H)
    (hu : ell ∈ secondFunctionalFourPrimeUnitCarrier N d (fullList ⟨g,q⟩)) :
    q ∈ physical (prefixProduct g) ((N : ℝ)/d) (g j).val H := by
  have he := (mem_filter.mp hu).2
  have hn : d * (fullList ⟨g,q⟩).prod ≤ N := he.symm.trans_le (Nat.sub_le _ _)
  have hr : (d : ℝ) * ((fullList ⟨g,q⟩).prod : ℝ) ≤ N := by exact_mod_cast hn
  have hprod : ((fullList ⟨g,q⟩).prod : ℝ) = prefixProduct g * q := by
    simp [fullList, List.prod_ofFn, prefixProduct, Nat.cast_prod]
  rw [hprod] at hr
  apply mem_filter.mpr
  refine ⟨(mem_primesIcc hH).mpr ⟨hp, Nat.cast_nonneg _, hcap⟩, ?_, ?_⟩
  · exact_mod_cast hq
  · apply (le_div_iff₀ (show (0 : ℝ) < d by exact_mod_cast hd)).mpr
    simpa [mul_comm] using hr

end Wu2008DoubleSieve.HighUnitSource

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalHighUnitSourceGeometry

open scoped BigOperators Classical

namespace Wu2008DoubleSieve.HighUnitSource

open Finset SecondFunctionalUnitPrimeFibre

theorem length_five {l : List ℕ} (h : l.length = 5) :
    ∃ p q r s t, l = [p,q,r,s,t] := by
  cases l with
  | nil => simp at h
  | cons p l =>
    have hl : l.length = 4 := by simpa using h
    obtain ⟨q,r,s,t,rfl⟩ := List.length_eq_four.mp hl
    exact ⟨p,q,r,s,t,rfl⟩

theorem length_six {l : List ℕ} (h : l.length = 6) :
    ∃ p q r s t u, l = [p,q,r,s,t,u] := by
  cases l with
  | nil => simp at h
  | cons p l =>
    have hl : l.length = 5 := by simpa using h
    obtain ⟨q,r,s,t,u,rfl⟩ := length_five hl
    exact ⟨p,q,r,s,t,u,rfl⟩

theorem geometry20 {N d : ℕ} {R a0 a1 a2 a3 b : ℝ}
    (hd : 0 < d) (hR : 1 < R) (hlow : 1/10 ≤ a2) (hb : b ≤ 1/2)
    (x : Σ _ : List ℕ, ℕ)
    (hx : x ∈ atoms N d (R^a0) (R^a1) (R^a2) (R^a3) (R^b) word20) :
    ∃ y ∈ (HighUnit.primePrefix20 R a2 a3 b).sigma
        (fun g => physical (prefixProduct g) ((N : ℝ)/d) (g (Fin.last 3)).val (R^b)),
      fullList y = x.1 := by
  rcases x with ⟨l,ell⟩
  obtain ⟨hl,hell⟩ := mem_sigma.mp hx
  obtain ⟨htup,hcol⟩ := mem_filter.mp hl
  obtain ⟨hlen,hord,hm⟩ := (secondFunctionalMother_tuple_mem _ _ _).mp htup
  change l.length = 5 at hlen
  obtain ⟨p0,p1,p2,p3,p4,rfl⟩ := length_five hlen
  have hc : secondFunctionalMotherColour (R^a1) (R^a2) (R^a3) p0 = 2 ∧ secondFunctionalMotherColour (R^a1) (R^a2) (R^a3) p1 = 3 ∧ secondFunctionalMotherColour (R^a1) (R^a2) (R^a3) p2 = 3 ∧ secondFunctionalMotherColour (R^a1) (R^a2) (R^a3) p3 = 3 ∧ secondFunctionalMotherColour (R^a1) (R^a2) (R^a3) p4 = 3 := by
    simpa [word20] using hcol
  have ho : p0 < p1 ∧ p1 < p2 ∧ p2 < p3 ∧ p3 < p4 := by
    simp [List.pairwise_cons] at hord
    exact ⟨hord.1.1,hord.2.1.1,hord.2.2.1.1,hord.2.2.2⟩
  have hlo : R^a2 ≤ (p0 : ℝ) := (colour_two hc.1).1
  have hw0 := hm p0 (by simp)
  have hs0 : p0 ∈ primeSlabPrimes R := by
    apply slab_of_window hR hlow hb hw0
    apply hlo.trans
    exact_mod_cast (show p0 ≤ p0 by omega)
  let z0 : primeSlabPrimes R := ⟨p0,hs0⟩
  have hw1 := hm p1 (by simp)
  have hs1 : p1 ∈ primeSlabPrimes R := by
    apply slab_of_window hR hlow hb hw1
    apply hlo.trans
    exact_mod_cast (show p0 ≤ p1 by omega)
  let z1 : primeSlabPrimes R := ⟨p1,hs1⟩
  have hw2 := hm p2 (by simp)
  have hs2 : p2 ∈ primeSlabPrimes R := by
    apply slab_of_window hR hlow hb hw2
    apply hlo.trans
    exact_mod_cast (show p0 ≤ p2 by omega)
  let z2 : primeSlabPrimes R := ⟨p2,hs2⟩
  have hw3 := hm p3 (by simp)
  have hs3 : p3 ∈ primeSlabPrimes R := by
    apply slab_of_window hR hlow hb hw3
    apply hlo.trans
    exact_mod_cast (show p0 ≤ p3 by omega)
  let z3 : primeSlabPrimes R := ⟨p3,hs3⟩
  let g : Fin 4 → primeSlabPrimes R := ![z0,z1,z2,z3]
  have hg : g ∈ HighUnit.primePrefix20 R a2 a3 b := by
    simp only [HighUnit.primePrefix20, mem_filter, mem_univ, true_and]
    change R^a2 ≤ (p0 : ℝ) ∧ (p0 : ℝ) < R^a3 ∧ R^a3 ≤ (p1 : ℝ) ∧ p1 < p2 ∧ p2 < p3 ∧ (p3 : ℝ) < R^b
    exact ⟨hlo,(colour_two hc.1).2,colour_three hc.2.1,ho.2.1,ho.2.2.1,
      (mem_primeWindow.mp hw3).2.2.2⟩
  have hfull : fullList ⟨g,p4⟩ = [p0,p1,p2,p3,p4] := by
    simp [fullList, g, List.ofFn_succ, z0, z1, z2, z3]
  have hwlast := mem_primeWindow.mp (hm p4 (by simp))
  refine ⟨⟨g,p4⟩, mem_sigma.mpr ⟨hg, ?_⟩, hfull⟩
  apply physical_of_unit hd (Real.rpow_nonneg (by linarith) _) g (Fin.last 3)
    hwlast.1 (show p3 < p4 from ho.2.2.2) hwlast.2.2.2.le
  simpa only [hfull] using hell

theorem prefix_le20 {N d : ℕ} {R a0 a1 a2 a3 b : ℝ}
    (hd : 0 < d) (hR : 1 < R) (hlow : 1/10 ≤ a2) (hb : b ≤ 1/2) :
    FourPrimeUnit.prefixTerm true N d (R^a0) (R^a1) (R^a2) (R^a3) (R^b) word20 ≤
      ∑ g ∈ HighUnit.primePrefix20 R a2 a3 b,
        ((physical (prefixProduct g) ((N : ℝ)/d) (g (Fin.last 3)).val (R^b)).card : ℝ) :=
  count_of_geometry _ _ (geometry20 hd hR hlow hb)

theorem geometry21 {N d : ℕ} {R a0 a1 a2 a3 b : ℝ}
    (hd : 0 < d) (hR : 1 < R) (hlow : 1/10 ≤ a3) (hb : b ≤ 1/2)
    (x : Σ _ : List ℕ, ℕ)
    (hx : x ∈ atoms N d (R^a0) (R^a1) (R^a2) (R^a3) (R^b) word21) :
    ∃ y ∈ (HighUnit.primePrefix21 R a3 b).sigma
        (fun g => physical (prefixProduct g) ((N : ℝ)/d) (g (Fin.last 4)).val (R^b)),
      fullList y = x.1 := by
  rcases x with ⟨l,ell⟩
  obtain ⟨hl,hell⟩ := mem_sigma.mp hx
  obtain ⟨htup,hcol⟩ := mem_filter.mp hl
  obtain ⟨hlen,hord,hm⟩ := (secondFunctionalMother_tuple_mem _ _ _).mp htup
  change l.length = 6 at hlen
  obtain ⟨p0,p1,p2,p3,p4,p5,rfl⟩ := length_six hlen
  have hc : secondFunctionalMotherColour (R^a1) (R^a2) (R^a3) p0 = 3 ∧ secondFunctionalMotherColour (R^a1) (R^a2) (R^a3) p1 = 3 ∧ secondFunctionalMotherColour (R^a1) (R^a2) (R^a3) p2 = 3 ∧ secondFunctionalMotherColour (R^a1) (R^a2) (R^a3) p3 = 3 ∧ secondFunctionalMotherColour (R^a1) (R^a2) (R^a3) p4 = 3 ∧ secondFunctionalMotherColour (R^a1) (R^a2) (R^a3) p5 = 3 := by
    simpa [word21] using hcol
  have ho : p0 < p1 ∧ p1 < p2 ∧ p2 < p3 ∧ p3 < p4 ∧ p4 < p5 := by
    simp [List.pairwise_cons] at hord
    exact ⟨hord.1.1,hord.2.1.1,hord.2.2.1.1,hord.2.2.2.1.1,hord.2.2.2.2⟩
  have hlo : R^a3 ≤ (p0 : ℝ) := colour_three hc.1
  have hw0 := hm p0 (by simp)
  have hs0 : p0 ∈ primeSlabPrimes R := by
    apply slab_of_window hR hlow hb hw0
    apply hlo.trans
    exact_mod_cast (show p0 ≤ p0 by omega)
  let z0 : primeSlabPrimes R := ⟨p0,hs0⟩
  have hw1 := hm p1 (by simp)
  have hs1 : p1 ∈ primeSlabPrimes R := by
    apply slab_of_window hR hlow hb hw1
    apply hlo.trans
    exact_mod_cast (show p0 ≤ p1 by omega)
  let z1 : primeSlabPrimes R := ⟨p1,hs1⟩
  have hw2 := hm p2 (by simp)
  have hs2 : p2 ∈ primeSlabPrimes R := by
    apply slab_of_window hR hlow hb hw2
    apply hlo.trans
    exact_mod_cast (show p0 ≤ p2 by omega)
  let z2 : primeSlabPrimes R := ⟨p2,hs2⟩
  have hw3 := hm p3 (by simp)
  have hs3 : p3 ∈ primeSlabPrimes R := by
    apply slab_of_window hR hlow hb hw3
    apply hlo.trans
    exact_mod_cast (show p0 ≤ p3 by omega)
  let z3 : primeSlabPrimes R := ⟨p3,hs3⟩
  have hw4 := hm p4 (by simp)
  have hs4 : p4 ∈ primeSlabPrimes R := by
    apply slab_of_window hR hlow hb hw4
    apply hlo.trans
    exact_mod_cast (show p0 ≤ p4 by omega)
  let z4 : primeSlabPrimes R := ⟨p4,hs4⟩
  let g : Fin 5 → primeSlabPrimes R := ![z0,z1,z2,z3,z4]
  have hg : g ∈ HighUnit.primePrefix21 R a3 b := by
    simp only [HighUnit.primePrefix21, mem_filter, mem_univ, true_and]
    change R^a3 ≤ (p0 : ℝ) ∧ p0 < p1 ∧ p1 < p2 ∧ p2 < p3 ∧ p3 < p4 ∧ (p4 : ℝ) < R^b
    exact ⟨hlo,ho.1,ho.2.1,ho.2.2.1,ho.2.2.2.1,
      (mem_primeWindow.mp hw4).2.2.2⟩
  have hfull : fullList ⟨g,p5⟩ = [p0,p1,p2,p3,p4,p5] := by
    simp [fullList, g, List.ofFn_succ, z0, z1, z2, z3, z4]
  have hwlast := mem_primeWindow.mp (hm p5 (by simp))
  refine ⟨⟨g,p5⟩, mem_sigma.mpr ⟨hg, ?_⟩, hfull⟩
  apply physical_of_unit hd (Real.rpow_nonneg (by linarith) _) g (Fin.last 4)
    hwlast.1 (show p4 < p5 from ho.2.2.2.2) hwlast.2.2.2.le
  simpa only [hfull] using hell

theorem prefix_le21 {N d : ℕ} {R a0 a1 a2 a3 b : ℝ}
    (hd : 0 < d) (hR : 1 < R) (hlow : 1/10 ≤ a3) (hb : b ≤ 1/2) :
    FourPrimeUnit.prefixTerm true N d (R^a0) (R^a1) (R^a2) (R^a3) (R^b) word21 ≤
      ∑ g ∈ HighUnit.primePrefix21 R a3 b,
        ((physical (prefixProduct g) ((N : ℝ)/d) (g (Fin.last 4)).val (R^b)).card : ℝ) :=
  count_of_geometry _ _ (geometry21 hd hR hlow hb)

end Wu2008DoubleSieve.HighUnitSource

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalFourPrimeNonunitCore

namespace Wu2008DoubleSieve.FourPrimeNonunit

open Finset

open scoped Classical

theorem quotient_core {N ell m : ℕ} (hell : ell < N) (hm : 0 < m)
    (hdiv : m ∣ N - ell) (hne : N - ell ≠ m) :
    2 ≤ (N - ell) / m ∧ (N - ell) / m ≤ N ∧
      m * ((N - ell) / m) = N - ell ∧
      N - m * ((N - ell) / m) = ell := by
  have heq := Nat.mul_div_cancel' hdiv
  have hpos : 0 < (N - ell) / m := by
    apply Nat.pos_of_ne_zero
    intro hz
    rw [hz, mul_zero] at heq
    omega
  have hnot : (N - ell) / m ≠ 1 := by
    intro h
    rw [h, mul_one] at heq
    exact hne heq.symm
  refine ⟨by omega, (Nat.le_mul_of_pos_left _ hm).trans (heq.le.trans (Nat.sub_le _ _)), heq, ?_⟩
  rw [heq]
  omega

theorem carrier_data {N d ell : ℕ} {l : List ℕ}
    (h : ell ∈ secondFunctionalFourPrimeNonunitCarrier N d l) :
    ell ≤ N ∧ ell.Prime ∧ d * l.prod ∣ N - ell ∧ N - ell ≠ d * l.prod := by
  obtain ⟨hs, hn⟩ := mem_filter.mp h
  obtain ⟨hr, hp, hd, _⟩ := mem_filter.mp hs
  exact ⟨Nat.le_of_lt_succ (mem_range.mp hr), hp, hd, hn⟩

theorem carrier_quotient {N d ell : ℕ} {l : List ℕ}
    (hN : 4 ≤ N) (he : Even N) (hm : 0 < d * l.prod)
    (h : ell ∈ secondFunctionalFourPrimeNonunitCarrier N d l) :
    2 ≤ (N - ell) / (d * l.prod) ∧ (N - ell) / (d * l.prod) ≤ N ∧
      d * l.prod * ((N - ell) / (d * l.prod)) = N - ell ∧
      N - d * l.prod * ((N - ell) / (d * l.prod)) = ell := by
  obtain ⟨hle, hp, hd, hn⟩ := carrier_data h
  exact quotient_core (omega3_prime_output_lt hN he hp hle) hm hd hn

theorem carrier_mask {N d ell p1 p2 p3 p4 : ℕ}
    (h : ell ∈ secondFunctionalFourPrimeNonunitCarrier N d [p1,p2,p3,p4]) :
    Sifted (d * p1 * p2 * N) ((N-ell) / (d * [p1,p2,p3,p4].prod)) p3 := by
  have hs := (mem_filter.mp h).1
  change ell ∈ sourceSieveCarrier N (d * [p1,p2,p3,p4].prod)
    (d * ([p1,p2,p3,p4].take (4-2)).prod * N) p3 at hs
  obtain ⟨_,_,hd,hz⟩ := mem_filter.mp hs
  have heq := Nat.mul_div_cancel' hd
  rw [← heq] at hz
  simpa only [List.take_succ_cons, List.take_zero, List.prod_cons, List.prod_nil,
    mul_one, mul_assoc] using (sifted_mul_iff _ _ _ _).mp hz |>.2

end Wu2008DoubleSieve.FourPrimeNonunit

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalHighUnitSourceWeighted

open scoped BigOperators Classical

namespace Wu2008DoubleSieve.HighUnitSource

open Finset SecondFunctionalUnitPrimeFibre

theorem source_le20 {i N : ℕ} {W : Fin i → Finset ℕ}
    {R a0 a1 a2 a3 b : ℕ → ℝ}
    (hdpos : ∀ d ∈ boxConvolutionSupport W, 0 < d)
    (hR : ∀ d ∈ boxConvolutionSupport W, 1 < R d)
    (hlow : ∀ d ∈ boxConvolutionSupport W, 1/10 ≤ a2 d)
    (hb : ∀ d ∈ boxConvolutionSupport W, b d ≤ 1/2) :
    FourPrimeUnit.source N W (fun d => R d^a0 d) (fun d => R d^a1 d)
      (fun d => R d^a2 d) (fun d => R d^a3 d) (fun d => R d^b d) word20 ≤
      ∑ d ∈ boxConvolutionSupport W, (convolutionCoeff W d : ℝ) *
        ∑ g ∈ HighUnit.primePrefix20 (R d) (a2 d) (a3 d) (b d),
          ((physical (prefixProduct g) ((N : ℝ)/d) (g (Fin.last 3)).val (R d^b d)).card : ℝ) := by
  unfold FourPrimeUnit.source
  apply sum_le_sum
  intro d hd
  exact mul_le_mul_of_nonneg_left (prefix_le20 (hdpos d hd) (hR d hd)
    (hlow d hd) (hb d hd)) (Nat.cast_nonneg _)

theorem weighted_partition20 {i : ℕ} (N : ℕ) (W : Fin i → Finset ℕ)
    (a B c e f : ℕ → ℝ) :
    FourPrimeUnit.source N W a B c e f word20 +
      (∑ d ∈ boxConvolutionSupport W, (convolutionCoeff W d : ℝ) *
        FourPrimeUnit.prefixTerm false N d (a d) (B d) (c d) (e d) (f d) word20) =
      ∑ d ∈ boxConvolutionSupport W, (convolutionCoeff W d : ℝ) *
        secondFunctionalMotherGamma N d N (a d) (B d) (c d) (e d) (f d) 20 := by
  unfold FourPrimeUnit.source
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro d _
  rw [← mul_add, partition20]

theorem source_le21 {i N : ℕ} {W : Fin i → Finset ℕ}
    {R a0 a1 a2 a3 b : ℕ → ℝ}
    (hdpos : ∀ d ∈ boxConvolutionSupport W, 0 < d)
    (hR : ∀ d ∈ boxConvolutionSupport W, 1 < R d)
    (hlow : ∀ d ∈ boxConvolutionSupport W, 1/10 ≤ a3 d)
    (hb : ∀ d ∈ boxConvolutionSupport W, b d ≤ 1/2) :
    FourPrimeUnit.source N W (fun d => R d^a0 d) (fun d => R d^a1 d)
      (fun d => R d^a2 d) (fun d => R d^a3 d) (fun d => R d^b d) word21 ≤
      ∑ d ∈ boxConvolutionSupport W, (convolutionCoeff W d : ℝ) *
        ∑ g ∈ HighUnit.primePrefix21 (R d) (a3 d) (b d),
          ((physical (prefixProduct g) ((N : ℝ)/d) (g (Fin.last 4)).val (R d^b d)).card : ℝ) := by
  unfold FourPrimeUnit.source
  apply sum_le_sum
  intro d hd
  exact mul_le_mul_of_nonneg_left (prefix_le21 (hdpos d hd) (hR d hd)
    (hlow d hd) (hb d hd)) (Nat.cast_nonneg _)

theorem weighted_partition21 {i : ℕ} (N : ℕ) (W : Fin i → Finset ℕ)
    (a B c e f : ℕ → ℝ) :
    FourPrimeUnit.source N W a B c e f word21 +
      (∑ d ∈ boxConvolutionSupport W, (convolutionCoeff W d : ℝ) *
        FourPrimeUnit.prefixTerm false N d (a d) (B d) (c d) (e d) (f d) word21) =
      ∑ d ∈ boxConvolutionSupport W, (convolutionCoeff W d : ℝ) *
        secondFunctionalMotherGamma N d N (a d) (B d) (c d) (e d) (f d) 21 := by
  unfold FourPrimeUnit.source
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro d _
  rw [← mul_add, partition21]

end Wu2008DoubleSieve.HighUnitSource

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalFourPrimeNonunitFinite

namespace Wu2008DoubleSieve.FourPrimeNonunit

open Finset

open scoped Classical

open FourPrimeUnit (word word_length word_last)

noncomputable def labels {i : ℕ} (N : ℕ) (W : Fin i → Finset ℕ)
    (a b c e f : ℕ → ℝ) (cs : List ℕ) : Finset (Σ _ : ℕ, Σ _ : List ℕ, ℕ) :=
  (boxConvolutionSupport W).sigma fun d =>
    ((secondFunctionalMotherTuples (primeWindow N (a d) (f d)) cs.length).filter
      fun l => l.map (secondFunctionalMotherColour (b d) (c d) (e d)) = cs).sigma
      (secondFunctionalFourPrimeNonunitCarrier N d)

def encode (N : ℕ) (x : Σ _ : ℕ, Σ _ : List ℕ, ℕ) : Σ _ : Gamma16Profile, ℕ :=
  ⟨⟨x.1, x.2.1.getD 2 0, x.2.1.getD 1 0, x.2.1.getD 0 0, (N-x.2.2)/(x.1*x.2.1.prod)⟩,
    x.2.1.getD 3 0⟩

theorem encode_injOn {i N : ℕ} {W : Fin i → Finset ℕ}
    {a b c e f : ℕ → ℝ} {cs : List ℕ} (hlen : cs.length = 4) :
    Set.InjOn (encode N) (labels N W a b c e f cs) := by
  rintro ⟨d,l,ell⟩ hx ⟨d',l',ell'⟩ hy he
  obtain ⟨_, hx⟩ := mem_sigma.mp hx
  obtain ⟨hl, hell⟩ := mem_sigma.mp hx
  obtain ⟨_, hy⟩ := mem_sigma.mp hy
  obtain ⟨hl', hell'⟩ := mem_sigma.mp hy
  have len := ((secondFunctionalMother_tuple_mem _ _ _).mp (mem_filter.mp hl).1).1
  have len' := ((secondFunctionalMother_tuple_mem _ _ _).mp (mem_filter.mp hl').1).1
  rw [hlen] at len len'
  obtain ⟨p,q,r,t,rfl⟩ := List.length_eq_four.mp len
  obtain ⟨p',q',r',t',rfl⟩ := List.length_eq_four.mp len'
  have hd : d = d' := congrArg (fun x : Σ _ : Gamma16Profile, ℕ => x.1.1) he
  have hp : p = p' := congrArg (fun x : Σ _ : Gamma16Profile, ℕ => x.1.2.2.2.1) he
  have hq : q = q' := congrArg (fun x : Σ _ : Gamma16Profile, ℕ => x.1.2.2.1) he
  have hr : r = r' := congrArg (fun x : Σ _ : Gamma16Profile, ℕ => x.1.2.1) he
  have ht : t = t' := congrArg (fun x : Σ _ : Gamma16Profile, ℕ => x.2) he
  subst d'; subst p'; subst q'; subst r'; subst t'
  have hn : (N-ell)/(d*[p,q,r,t].prod) = (N-ell')/(d*[p,q,r,t].prod) :=
    congrArg (fun x : Σ _ : Gamma16Profile, ℕ => x.1.2.2.2.2) he
  obtain ⟨hle,_,hdv,_⟩ := carrier_data hell
  obtain ⟨hle',_,hdv',_⟩ := carrier_data hell'
  dsimp only at hle hle' hdv hdv'
  have hv := Nat.mul_div_cancel' hdv
  have hv' := Nat.mul_div_cancel' hdv'
  rw [hn] at hv
  have heq : ell = ell' := by omega
  subst ell'

  rfl

noncomputable def profiles {i : ℕ} (N : ℕ) (W : Fin i → Finset ℕ)
    (a b c e f : ℕ → ℝ) (cs : List ℕ) : Finset Gamma16Profile :=
  (boxConvolutionSupport W).sigma fun d =>
    (primeWindow N (a d) (f d)).sigma fun p3 =>
    (primeWindow N (a d) (f d)).sigma fun p2 =>
    (primeWindow N (a d) (f d)).sigma fun p1 =>
    (range (N+1)).filter fun n => 2 ≤ n ∧
      Sifted (d*p1*p2*N) n p3 ∧ p1 < p2 ∧ p2 < p3 ∧
      [p1,p2,p3].map (secondFunctionalMotherColour (b d) (c d) (e d)) = cs.take 3 ∧
      gamma16Cofactor ⟨d,p3,p2,p1,n⟩ * p3 ≤ N

noncomputable def fibre (N : ℕ) (c e f : ℕ → ℝ) (cs : List ℕ)
    (x : Gamma16Profile) : Finset ℕ :=
  (range (N+1)).filter fun p => p.Prime ∧ x.2.1 < p ∧
    (if cs.getD 3 0 = 2 then c x.1 else e x.1) ≤ (p : ℝ) ∧
    (p : ℝ) ≤ (if cs.getD 3 0 = 2 then e x.1 else f x.1) ∧
    gamma16Cofactor x * p ≤ N ∧ (N-gamma16Cofactor x*p).Prime

theorem mem_profiles {i N d p1 p2 p3 n : ℕ} {W : Fin i → Finset ℕ}
    {a b c e f : ℕ → ℝ} {cs : List ℕ} :
    (⟨d,p3,p2,p1,n⟩ : Gamma16Profile) ∈ profiles N W a b c e f cs ↔
    d ∈ boxConvolutionSupport W ∧ p3 ∈ primeWindow N (a d) (f d) ∧
    p2 ∈ primeWindow N (a d) (f d) ∧ p1 ∈ primeWindow N (a d) (f d) ∧
    n < N+1 ∧ 2 ≤ n ∧ Sifted (d*p1*p2*N) n p3 ∧ p1 < p2 ∧ p2 < p3 ∧
    [p1,p2,p3].map (secondFunctionalMotherColour (b d) (c d) (e d)) = cs.take 3 ∧
    gamma16Cofactor ⟨d,p3,p2,p1,n⟩ * p3 ≤ N := by
  simp only [profiles, mem_sigma, mem_filter, mem_range]

theorem inclusion {i N : ℕ} {W : Fin i → Finset ℕ}
    {a b c e f : ℕ → ℝ} (hdpos : ∀ d ∈ boxConvolutionSupport W, 0 < d)
    (hN : 4 ≤ N) (heven : Even N) (j : Fin 4) :
    (labels N W a b c e f (word j)).image (encode N) ⊆
      (profiles N W a b c e f (word j)).sigma (fibre N c e f (word j)) := by
  intro y hy
  obtain ⟨⟨d,l,ell⟩, hx, rfl⟩ := mem_image.mp hy
  obtain ⟨hd, hx⟩ := mem_sigma.mp hx
  obtain ⟨hl, hell⟩ := mem_sigma.mp hx
  obtain ⟨htup,hcol⟩ := mem_filter.mp hl
  obtain ⟨hlen,hord,hm⟩ := (secondFunctionalMother_tuple_mem _ _ _).mp htup
  rw [word_length] at hlen
  obtain ⟨p1,p2,p3,p4,rfl⟩ := List.length_eq_four.mp hlen
  have h1 := hm p1 (by simp)
  have h2 := hm p2 (by simp)
  have h3 := hm p3 (by simp)
  have h4 := hm p4 (by simp)
  have ho : p1 < p2 ∧ p2 < p3 ∧ p3 < p4 := by
    simp [List.pairwise_cons] at hord
    exact ⟨hord.1.1, hord.2.1.1, hord.2.2⟩
  let n := (N-ell)/(d*[p1,p2,p3,p4].prod)
  have hmpos : 0 < d * [p1,p2,p3,p4].prod := by
    simp only [List.prod_cons, List.prod_nil, mul_one]
    exact Nat.mul_pos (hdpos d hd) (Nat.mul_pos (mem_primeWindow.mp h1).1.pos
      (Nat.mul_pos (mem_primeWindow.mp h2).1.pos
        (Nat.mul_pos (mem_primeWindow.mp h3).1.pos (mem_primeWindow.mp h4).1.pos)))
  obtain ⟨hn2,hnN,hprod0,hrecover⟩ := carrier_quotient hN heven hmpos hell
  have hprod : gamma16Cofactor ⟨d,p3,p2,p1,n⟩ * p4 = N-ell := by
    simpa [gamma16Cofactor, n, mul_assoc, mul_left_comm, mul_comm] using hprod0
  have hcap : gamma16Cofactor ⟨d,p3,p2,p1,n⟩ * p4 ≤ N := by
    rw [hprod]
    exact Nat.sub_le _ _
  have hout : (N-gamma16Cofactor ⟨d,p3,p2,p1,n⟩*p4).Prime := by
    rw [hprod, Nat.sub_sub_self (carrier_data hell).1]
    exact (carrier_data hell).2.1
  have hmask : Sifted (d*p1*p2*N) n p3 := carrier_mask hell
  have hpref : [p1,p2,p3].map (secondFunctionalMotherColour (b d) (c d) (e d)) =
      (word j).take 3 := by
    rw [← hcol]
    rfl
  have hlast : secondFunctionalMotherColour (b d) (c d) (e d) p4 =
      (word j).getD 3 0 := by rw [← hcol]; rfl
  have hlower : (if (word j).getD 3 0 = 2 then c d else e d) ≤ (p4 : ℝ) := by
    rcases word_last j with h | h <;> rw [h] at hlast ⊢
    · simp only [ite_true]
      unfold secondFunctionalMotherColour at hlast
      split_ifs at hlast <;> first | omega | linarith
    · simp only [show (3 : ℕ) ≠ 2 by omega, ite_false]
      unfold secondFunctionalMotherColour at hlast
      split_ifs at hlast <;> first | omega | linarith
  have hupper : (p4 : ℝ) ≤ (if (word j).getD 3 0 = 2 then e d else f d) := by
    split_ifs with hh
    · rw [hh] at hlast
      unfold secondFunctionalMotherColour at hlast
      split_ifs at hlast <;> first | omega | linarith
    · exact (mem_primeWindow.mp h4).2.2.2.le
  apply mem_sigma.mpr
  refine ⟨mem_profiles.mpr ⟨hd,h3,h2,h1,Nat.lt_succ_of_le hnN,hn2,hmask,ho.1,ho.2.1,hpref,?_⟩, ?_⟩
  · exact (Nat.mul_le_mul_left _ ho.2.2.le).trans hcap
  · apply mem_filter.mpr
    refine ⟨mem_range.mpr ?_, (mem_primeWindow.mp h4).1, ho.2.2, hlower,hupper,hcap,hout⟩
    have hco : 0 < gamma16Cofactor ⟨d,p3,p2,p1,n⟩ := by
      change 0 < d*n*p1*p2*p3
      exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (hdpos d hd) (lt_of_lt_of_le (by decide : 0 < 2) hn2))
        (mem_primeWindow.mp h1).1.pos) (mem_primeWindow.mp h2).1.pos)
        (mem_primeWindow.mp h3).1.pos
    exact Nat.lt_succ_of_le ((Nat.le_mul_of_pos_left _ hco).trans hcap)

noncomputable def source {i : ℕ} (N : ℕ) (W : Fin i → Finset ℕ)
    (a b c e f : ℕ → ℝ) (cs : List ℕ) : ℝ :=
  ∑ d ∈ boxConvolutionSupport W, (convolutionCoeff W d : ℝ) *
    FourPrimeUnit.prefixTerm false N d (a d) (b d) (c d) (e d) (f d) cs

noncomputable def envelope {i : ℕ} (N : ℕ) (W : Fin i → Finset ℕ)
    (a b c e f : ℕ → ℝ) (cs : List ℕ) : ℝ :=
  ∑ x ∈ profiles N W a b c e f cs,
    (convolutionCoeff W x.1 : ℝ) * (fibre N c e f cs x).card

theorem source_labels {i : ℕ} (N : ℕ) (W : Fin i → Finset ℕ)
    (a b c e f : ℕ → ℝ) (cs : List ℕ) :
    source N W a b c e f cs =
      ∑ x ∈ labels N W a b c e f cs, (convolutionCoeff W x.1 : ℝ) := by
  simp only [source, labels, sum_sigma]
  simp only [FourPrimeUnit.prefixTerm, sum_const, nsmul_eq_mul, Bool.false_eq_true, ite_false, sum_filter, mul_sum]
  apply sum_congr rfl
  intro d _
  apply sum_congr rfl
  intro l _
  split_ifs <;> ring

theorem source_le_envelope {i N : ℕ} {W : Fin i → Finset ℕ}
    {a b c e f : ℕ → ℝ} (hdpos : ∀ d ∈ boxConvolutionSupport W, 0 < d)
    (hN : 4 ≤ N) (heven : Even N) (j : Fin 4) : source N W a b c e f (word j) ≤ envelope N W a b c e f (word j) := by
  rw [source_labels]
  calc
    _ = ∑ y ∈ (labels N W a b c e f (word j)).image (encode N),
        (convolutionCoeff W y.1.1 : ℝ) := by
      rw [sum_image (encode_injOn (word_length j))]
      rfl
    _ ≤ ∑ y ∈ (profiles N W a b c e f (word j)).sigma (fibre N c e f (word j)),
        (convolutionCoeff W y.1.1 : ℝ) :=
      sum_le_sum_of_subset_of_nonneg (inclusion hdpos hN heven j) (fun _ _ _ => Nat.cast_nonneg _)
    _ = _ := by
      simp only [sum_sigma, sum_const, nsmul_eq_mul, envelope]
      apply sum_congr rfl
      intro x _
      ring

theorem mem_labels {i N d ell : ℕ} {W : Fin i → Finset ℕ}
    {a b c e f : ℕ → ℝ} {cs l : List ℕ} :
    (⟨d,l,ell⟩ : Σ _ : ℕ, Σ _ : List ℕ, ℕ) ∈ labels N W a b c e f cs ↔
      d ∈ boxConvolutionSupport W ∧
      (l ∈ secondFunctionalMotherTuples (primeWindow N (a d) (f d)) cs.length ∧
        l.map (secondFunctionalMotherColour (b d) (c d) (e d)) = cs) ∧
      ell ∈ secondFunctionalFourPrimeNonunitCarrier N d l := by
  simp only [labels, mem_sigma, mem_filter]

theorem sigma_labels_le {i N : ℕ} {W : Fin i → Finset ℕ}
    {a b c e f : ℕ → ℝ} (hdpos : ∀ d ∈ boxConvolutionSupport W, 0 < d)
    (hN : 4 ≤ N) (he : Even N) (j : Fin 4)
    (σ : ℕ → ℝ) (hσ : ∀ d, 0 ≤ σ d) :
    (∑ x ∈ labels N W a b c e f (word j), σ x.1) ≤
      ∑ x ∈ profiles N W a b c e f (word j), σ x.1 * (fibre N c e f (word j) x).card := by
  calc
    _ = ∑ y ∈ (labels N W a b c e f (word j)).image (encode N), σ y.1.1 := by
      rw [sum_image (encode_injOn (word_length j))]
      rfl
    _ ≤ ∑ y ∈ (profiles N W a b c e f (word j)).sigma (fibre N c e f (word j)), σ y.1.1 :=
      sum_le_sum_of_subset_of_nonneg (inclusion hdpos hN he j) (fun y _ _ => hσ y.1.1)
    _ = _ := by
      simp only [sum_sigma, sum_const, nsmul_eq_mul]
      apply sum_congr rfl
      intro x _
      ring

end Wu2008DoubleSieve.FourPrimeNonunit

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalUnitPrimeOutput

open scoped BigOperators Classical

namespace Wu2008DoubleSieve.HighUnitPrimeOutput

open Finset HighUnitSource SecondFunctionalUnitPrimeFibre

theorem unit_prime {N d ell : ℕ} {l : List ℕ}
    (h : ell ∈ secondFunctionalFourPrimeUnitCarrier N d l) : ell.Prime := by
  exact (mem_filter.mp (mem_filter.mp h).1).2.1

theorem unit_complement {N d ell : ℕ} {l : List ℕ}
    (h : ell ∈ secondFunctionalFourPrimeUnitCarrier N d l) :
    ell = N - d * l.prod := by
  have he := (mem_filter.mp h).2
  have hle := FourPrimeUnit.carrier_le h
  omega

def freeProduct {n : ℕ} {R : ℝ} (g : Fin n → primeSlabPrimes R) : ℕ :=
  ∏ j, (g j).val

theorem freeProduct_cast {n : ℕ} {R : ℝ} (g : Fin n → primeSlabPrimes R) :
    (freeProduct g : ℝ) = prefixProduct g := by
  simp [freeProduct, prefixProduct, Nat.cast_prod]

theorem fullList_prod {n : ℕ} {R : ℝ} (g : Fin n → primeSlabPrimes R) (q : ℕ) :
    (fullList ⟨g,q⟩).prod = freeProduct g * q := by
  simp [fullList, freeProduct, List.prod_ofFn]

noncomputable def filteredPhysical {n : ℕ} {R : ℝ} (N d : ℕ)
    (g : Fin n → primeSlabPrimes R) (j : Fin n) (H : ℝ) : Finset ℕ :=
  (physical (prefixProduct g) ((N : ℝ)/d) (g j).val H).filter
    fun q => (N - d * freeProduct g * q).Prime

theorem injection_filtered {N d n : ℕ} {a B c e f R : ℝ} {cs : List ℕ}
    (S : Finset (Fin n → primeSlabPrimes R)) (j : Fin n)
    (geometry : ∀ x ∈ atoms N d a B c e f cs,
      ∃ y ∈ S.sigma (fun g => physical (prefixProduct g) ((N : ℝ)/d) (g j).val f),
        fullList y = x.1) :
    ∃ E : (atoms N d a B c e f cs) ↪
        (S.sigma (fun g => filteredPhysical N d g j f)),
      ∀ x, fullList (E x).val = x.val.1 := by
  obtain ⟨E,hE⟩ := injection_of_geometry S j geometry
  have hmem (x : atoms N d a B c e f cs) :
      (E x).val ∈ S.sigma (fun g => filteredPhysical N d g j f) := by
    obtain ⟨hg,hq⟩ := mem_sigma.mp (E x).property
    refine mem_sigma.mpr ⟨hg, mem_filter.mpr ⟨hq, ?_⟩⟩
    have hu := (mem_sigma.mp x.property).2
    have he := unit_complement hu
    rw [← hE x, fullList_prod, ← mul_assoc] at he
    exact he ▸ unit_prime hu
  let F (x : atoms N d a B c e f cs) : S.sigma (fun g => filteredPhysical N d g j f) :=
    ⟨(E x).val, hmem x⟩
  refine ⟨⟨F, ?_⟩, hE⟩
  intro x x' h
  apply E.injective
  apply Subtype.ext
  exact congrArg (fun z : S.sigma (fun g => filteredPhysical N d g j f) => z.val) h

theorem count_filtered {N d n : ℕ} {a B c e f R : ℝ} {cs : List ℕ}
    (S : Finset (Fin n → primeSlabPrimes R)) (j : Fin n)
    (geometry : ∀ x ∈ atoms N d a B c e f cs,
      ∃ y ∈ S.sigma (fun g => physical (prefixProduct g) ((N : ℝ)/d) (g j).val f),
        fullList y = x.1) :
    FourPrimeUnit.prefixTerm true N d a B c e f cs ≤
      ∑ g ∈ S, ((filteredPhysical N d g j f).card : ℝ) := by
  obtain ⟨E,_⟩ := injection_filtered S j geometry
  have hc := Fintype.card_le_of_injective E E.injective
  simp only [Fintype.card_coe] at hc
  rw [← atoms_card]
  have hc' : ((atoms N d a B c e f cs).card : ℝ) ≤
      (S.sigma (fun g => filteredPhysical N d g j f)).card := by exact_mod_cast hc
  simpa only [card_sigma, Nat.cast_sum] using hc'

end Wu2008DoubleSieve.HighUnitPrimeOutput

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalHighNonunitCore

namespace Wu2008DoubleSieve.HighNonunit

open Finset

open scoped Classical

abbrev Profile := Σ _ : ℕ, Σ _ : List ℕ, ℕ × ℕ

def cofactor (x : Profile) : ℕ := x.1 * x.2.2.2 * (x.2.1 ++ [x.2.2.1]).prod

theorem take_penultimate (pre : List ℕ) (p q : ℕ) :
    (pre ++ [p,q]).take ((pre ++ [p,q]).length - 2) = pre := by simp

theorem get_penultimate (pre : List ℕ) (p q : ℕ) :
    (pre ++ [p,q]).getD ((pre ++ [p,q]).length - 2) 0 = p := by
  simp

theorem prefix_carrier (N d : ℕ) (pre : List ℕ) (p q : ℕ) :
    secondFunctionalMotherPrefixCarrier N d (pre ++ [p,q]) =
      sourceSieveCarrier N (d * (pre ++ [p,q]).prod) (d * pre.prod * N) p := by
  simp only [secondFunctionalMotherPrefixCarrier, fourthRowMotherPrefixCarrier,
    take_penultimate, get_penultimate]

theorem carrier_mask {N d ell p q : ℕ} {pre : List ℕ}
    (h : ell ∈ secondFunctionalFourPrimeNonunitCarrier N d (pre ++ [p,q])) :
    Sifted (d * pre.prod * N) ((N-ell)/(d*(pre ++ [p,q]).prod)) p := by
  have hs := (mem_filter.mp h).1
  rw [prefix_carrier] at hs
  obtain ⟨_,_,hd,hz⟩ := mem_filter.mp hs
  rw [← Nat.mul_div_cancel' hd] at hz
  exact ((sifted_mul_iff _ _ _ _).mp hz).2

theorem split_last_two {l : List ℕ} (h : 2 ≤ l.length) :
    ∃ pre p q, l = pre ++ [p,q] := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    cases l with
    | nil => simp at h
    | cons b t =>
      cases t with
      | nil => exact ⟨[],a,b,rfl⟩
      | cons c t =>
        obtain ⟨pre,p,q,he⟩ := ih (by simp)
        exact ⟨a :: pre,p,q,by simp [he]⟩

def encode (N : ℕ) (x : Σ _ : ℕ, Σ _ : List ℕ, ℕ) : Σ _ : Profile, ℕ :=
  ⟨⟨x.1, x.2.1.take (x.2.1.length-2),
    x.2.1.getD (x.2.1.length-2) 0, (N-x.2.2)/(x.1*x.2.1.prod)⟩,
    x.2.1.getD (x.2.1.length-1) 0⟩

theorem encode_append (N d ell p q : ℕ) (pre : List ℕ) :
    encode N ⟨d,pre ++ [p,q],ell⟩ =
      ⟨⟨d,pre,p,(N-ell)/(d*(pre ++ [p,q]).prod)⟩,q⟩ := by
  simp [encode]

theorem encode_injOn {i N : ℕ} {W : Fin i → Finset ℕ}
    {a b c e f : ℕ → ℝ} {cs : List ℕ} (hlen : 2 ≤ cs.length) :
    Set.InjOn (encode N) (FourPrimeNonunit.labels N W a b c e f cs) := by
  rintro ⟨d,l,ell⟩ hx ⟨d',l',ell'⟩ hy he
  obtain ⟨_,⟨ht,_⟩,hell⟩ := FourPrimeNonunit.mem_labels.mp hx
  obtain ⟨_,⟨ht',_⟩,hell'⟩ := FourPrimeNonunit.mem_labels.mp hy
  have hl := ((secondFunctionalMother_tuple_mem _ _ _).mp ht).1
  have hl' := ((secondFunctionalMother_tuple_mem _ _ _).mp ht').1
  obtain ⟨pre,p,q,rfl⟩ := split_last_two (hl.symm ▸ hlen)
  obtain ⟨pre',p',q',rfl⟩ := split_last_two (hl'.symm ▸ hlen)
  simp only [encode_append] at he
  have hd : d = d' := congrArg (fun x : Σ _ : Profile, ℕ => x.1.1) he
  have hpre : pre = pre' := congrArg (fun x : Σ _ : Profile, ℕ => x.1.2.1) he
  have hp : p = p' := congrArg (fun x : Σ _ : Profile, ℕ => x.1.2.2.1) he
  have hq : q = q' := congrArg (fun x : Σ _ : Profile, ℕ => x.2) he
  subst d'; subst pre'; subst p'; subst q'
  have hn : (N-ell)/(d*(pre ++ [p,q]).prod) = (N-ell')/(d*(pre ++ [p,q]).prod) :=
    congrArg (fun x : Σ _ : Profile, ℕ => x.1.2.2.2) he
  obtain ⟨hle,_,hdv,_⟩ := FourPrimeNonunit.carrier_data hell
  obtain ⟨hle',_,hdv',_⟩ := FourPrimeNonunit.carrier_data hell'
  have hv := Nat.mul_div_cancel' hdv
  have hv' := Nat.mul_div_cancel' hdv'
  rw [hn] at hv
  have heq : ell = ell' := by omega
  subst ell'
  rfl

noncomputable def profiles {i : ℕ} (N : ℕ) (W : Fin i → Finset ℕ)
    (a b c e f : ℕ → ℝ) (cs : List ℕ) : Finset Profile :=
  (boxConvolutionSupport W).sigma fun d =>
    (secondFunctionalMotherTuples (primeWindow N (a d) (f d)) (cs.length-2)).sigma fun pre =>
      ((primeWindow N (a d) (f d)).product (range (N+1))).filter fun pn =>
        2 ≤ pn.2 ∧ Sifted (d*pre.prod*N) pn.2 pn.1 ∧
        (pre ++ [pn.1]).Pairwise (· < ·) ∧
        (pre ++ [pn.1]).map (secondFunctionalMotherColour (b d) (c d) (e d)) =
          cs.take (cs.length-1) ∧ cofactor ⟨d,pre,pn⟩ * pn.1 ≤ N

noncomputable def fibre (N : ℕ) (e f : ℕ → ℝ) (x : Profile) : Finset ℕ :=
  (range (N+1)).filter fun q => q.Prime ∧ x.2.2.1 < q ∧
    e x.1 ≤ (q : ℝ) ∧ (q : ℝ) ≤ f x.1 ∧
    cofactor x * q ≤ N ∧ (N-cofactor x*q).Prime

theorem inclusion {i N : ℕ} {W : Fin i → Finset ℕ}
    {a b c e f : ℕ → ℝ} {cs : List ℕ}
    (hdpos : ∀ d ∈ boxConvolutionSupport W, 0 < d)
    (hN : 4 ≤ N) (he : Even N) (hcs : 2 ≤ cs.length)
    (hlast : cs.getD (cs.length-1) 0 = 3) :
    (FourPrimeNonunit.labels N W a b c e f cs).image (encode N) ⊆
      (profiles N W a b c e f cs).sigma (fibre N e f) := by
  intro y hy
  obtain ⟨⟨d,l,ell⟩,hx,rfl⟩ := mem_image.mp hy
  obtain ⟨hd,⟨ht,hcol⟩,hell⟩ := FourPrimeNonunit.mem_labels.mp hx
  obtain ⟨hlen,hord,hm⟩ := (secondFunctionalMother_tuple_mem _ _ _).mp ht
  obtain ⟨pre,p,q,rfl⟩ := split_last_two (hlen.symm ▸ hcs)
  rw [encode_append]
  have hp := hm p (by simp)
  have hq := hm q (by simp)
  have ho := List.pairwise_append.mp hord
  have hpq : p < q := by simpa using ho.2.1
  have hpreord := ho.1
  have hpreford : (pre ++ [p]).Pairwise (· < ·) := by
    apply List.pairwise_append.mpr
    refine ⟨hpreord, by simp, ?_⟩
    intro t ht u hu
    have hu' : u = p := by simpa using hu
    subst u
    exact ho.2.2 t ht p (by simp)
  have hpre : pre ∈ secondFunctionalMotherTuples (primeWindow N (a d) (f d))
      (cs.length-2) := by
    apply (secondFunctionalMother_tuple_mem _ _ _).mpr
    refine ⟨by simp [← hlen], hpreord, ?_⟩
    intro t ht
    exact hm t (List.mem_append_left _ ht)
  have hprefixcol : (pre ++ [p]).map (secondFunctionalMotherColour (b d) (c d) (e d)) =
      cs.take (cs.length-1) := by
    rw [← hcol]
    simp [List.take_append]
  have hqcol : secondFunctionalMotherColour (b d) (c d) (e d) q = 3 := by
    rw [← hcol] at hlast
    simpa using hlast
  have hprodpos : 0 < (pre ++ [p,q]).prod := by
    apply List.prod_pos
    intro t ht
    exact (mem_primeWindow.mp (hm t ht)).1.pos
  have hmpos : 0 < d * (pre ++ [p,q]).prod := Nat.mul_pos (hdpos d hd) hprodpos
  let n := (N-ell)/(d*(pre ++ [p,q]).prod)
  obtain ⟨hn2,hnN,hprod0,_⟩ := FourPrimeNonunit.carrier_quotient hN he hmpos hell
  have hprod : cofactor ⟨d,pre,p,n⟩ * q = N-ell := by
    simpa [cofactor, n, List.prod_append, mul_assoc, mul_left_comm, mul_comm] using hprod0
  have hcap : cofactor ⟨d,pre,p,n⟩ * q ≤ N := hprod.le.trans (Nat.sub_le _ _)
  have hout : (N-cofactor ⟨d,pre,p,n⟩*q).Prime := by
    rw [hprod, Nat.sub_sub_self (FourPrimeNonunit.carrier_data hell).1]
    exact (FourPrimeNonunit.carrier_data hell).2.1
  have hco : 0 < cofactor ⟨d,pre,p,n⟩ := by
    have hdiff : 0 < N-ell := by
      have hlt := omega3_prime_output_lt hN he (FourPrimeNonunit.carrier_data hell).2.1
        (FourPrimeNonunit.carrier_data hell).1
      omega
    exact Nat.pos_of_mul_pos_right (hprod.symm ▸ hdiff)
  apply mem_sigma.mpr
  constructor
  · apply mem_sigma.mpr
    refine ⟨hd,mem_sigma.mpr ⟨hpre,mem_filter.mpr ⟨?_,hn2,carrier_mask hell,
      hpreford,hprefixcol,?_⟩⟩⟩
    · exact mem_product.mpr ⟨hp,mem_range.mpr (Nat.lt_succ_of_le hnN)⟩
    · exact (Nat.mul_le_mul_left _ hpq.le).trans hcap
  · apply mem_filter.mpr
    exact ⟨mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_mul_of_pos_left _ hco).trans hcap)),
      (mem_primeWindow.mp hq).1,hpq,HighUnitSource.colour_three hqcol,
      (mem_primeWindow.mp hq).2.2.2.le,hcap,hout⟩

end Wu2008DoubleSieve.HighNonunit

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalFourPrimeUnitPayment

namespace Wu2008DoubleSieve.FourPrimeUnit

open Finset Real

open scoped Classical

noncomputable def actualProfiles {i : ℕ} (N : ℕ) (δ : ℝ) (p : SecondFunctionalParameters)
    (W : Fin i → Finset ℕ) (j : Fin 4) : Finset Gamma16Profile :=
  profiles N W (fun d => wuLocalCutoff N δ d p.S)
    (fun d => wuLocalCutoff N δ d p.kappa1) (fun d => wuLocalCutoff N δ d p.kappa2)
    (fun d => wuLocalCutoff N δ d p.kappa3) (fun d => wuLocalCutoff N δ d p.s) (word j)

noncomputable def actualFibre (N : ℕ) (δ : ℝ) (p : SecondFunctionalParameters)
    (j : Fin 4) : Gamma16Profile → Finset ℕ :=
  fibre N (fun d => wuLocalCutoff N δ d p.kappa2)
    (fun d => wuLocalCutoff N δ d p.kappa3) (fun d => wuLocalCutoff N δ d p.s) (word j)

noncomputable def actualSource {i : ℕ} (N : ℕ) (δ : ℝ) (p : SecondFunctionalParameters)
    (W : Fin i → Finset ℕ) (j : Fin 4) : ℝ :=
  source N W (fun d => wuLocalCutoff N δ d p.S)
    (fun d => wuLocalCutoff N δ d p.kappa1) (fun d => wuLocalCutoff N δ d p.kappa2)
    (fun d => wuLocalCutoff N δ d p.kappa3) (fun d => wuLocalCutoff N δ d p.s) (word j)

noncomputable def actualEnvelope {i : ℕ} (N : ℕ) (δ : ℝ) (p : SecondFunctionalParameters)
    (W : Fin i → Finset ℕ) (j : Fin 4) : ℝ :=
  envelope N W (fun d => wuLocalCutoff N δ d p.S)
    (fun d => wuLocalCutoff N δ d p.kappa1) (fun d => wuLocalCutoff N δ d p.kappa2)
    (fun d => wuLocalCutoff N δ d p.kappa3) (fun d => wuLocalCutoff N δ d p.s) (word j)

theorem actual_envelope_eq {i : ℕ} (N : ℕ) (δ : ℝ) (p : SecondFunctionalParameters)
    (W : Fin i → Finset ℕ) (j : Fin 4) : actualEnvelope N δ p W j =
    ∑ x ∈ (actualProfiles N δ p W j).filter (fun x => x.2.2.2.2 = 1),
      (convolutionCoeff W x.1 : ℝ) * (actualFibre N δ p j x).card := by
  simp only [actualProfiles, profiles_filter]
  rfl

theorem actual_profiles_geometry {i N : ℕ} {δ : ℝ} {p : SecondFunctionalParameters}
    {W : Fin i → Finset ℕ} {j : Fin 4} {x : Gamma16Profile}
    (hx : x ∈ actualProfiles N δ p W j) :
    x.1 ∈ boxConvolutionSupport W ∧
    (0 < x.2.1 ∧ (x.2.1 : ℝ) ≤ wuLocalCutoff N δ x.1 p.s) ∧
    (0 < x.2.2.1 ∧ (x.2.2.1 : ℝ) ≤ wuLocalCutoff N δ x.1 p.s) ∧
    (0 < x.2.2.2.1 ∧ (x.2.2.2.1 : ℝ) ≤ wuLocalCutoff N δ x.1 p.s) :=
  profiles_geometry hx

theorem actual_last_cuts {i k N d : ℕ} {δ Δ : ℝ} {V : Fin i → ℝ}
    {p : SecondFunctionalParameters} (hp : p.MotherAdmissible)
    (hN : 2 ≤ N) (hδ : 0 < δ) (hδhi : δ < 1/2)
    (hb : wuSourceBox k δ N i Δ V)
    (hd : d ∈ boxConvolutionSupport (convolutionWuWindows N Δ V)) :
    wuLocalCutoff N δ d p.kappa3 ≤ wuLocalCutoff N δ d p.s := by
  obtain ⟨hdpos,hdQ⟩ := omega3_source_support_le_Q hN hδ hδhi hb hd
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hdpos
  unfold wuLocalCutoff
  apply rpow_le_rpow_of_exponent_le
  · exact (le_div_iff₀ hd0).mpr (by simpa using hdQ)
  · exact one_div_le_one_div_of_le (by linarith [hp.one_le_s]) hp.s_le_kappa3

theorem actual_fibre_geometry {i k N : ℕ} {δ Δ : ℝ} {V : Fin i → ℝ}
    {p : SecondFunctionalParameters} (hp : p.MotherAdmissible)
    (hN : 2 ≤ N) (hδ : 0 < δ) (hδhi : δ < 1/2)
    (hb : wuSourceBox k δ N i Δ V) {j : Fin 4} {x : Gamma16Profile}
    (hx : x ∈ actualProfiles N δ p (convolutionWuWindows N Δ V) j)
    {q : ℕ} (hq : q ∈ actualFibre N δ p j x) :
    0 < q ∧ (q : ℝ) ≤ wuLocalCutoff N δ x.1 p.s :=
  fibre_geometry (actual_last_cuts hp hN hδ hδhi hb (actual_profiles_geometry hx).1) hq

theorem actual_source_le {i k N : ℕ} {δ Δ : ℝ} {V : Fin i → ℝ}
    (p : SecondFunctionalParameters) (hN : 2 ≤ N) (hδ : 0 < δ) (hδhi : δ < 1/2)
    (hb : wuSourceBox k δ N i Δ V) (j : Fin 4) :
    actualSource N δ p (convolutionWuWindows N Δ V) j ≤
      actualEnvelope N δ p (convolutionWuWindows N Δ V) j :=
  source_le_envelope (fun _ hd => (omega3_source_support_le_Q hN hδ hδhi hb hd).1) j

theorem actual_envelope_mass {i k N : ℕ} {δ Δ : ℝ} {V : Fin i → ℝ}
    {p : SecondFunctionalParameters} (hp : p.MotherAdmissible)
    (hs : 2 < p.s) (hs3 : p.s ≤ 3)
    (hN : 2 ≤ N) (hδ : 0 < δ) (hδhi : δ < 1/2)
    (hb : wuSourceBox k δ N i Δ V) (j : Fin 4) :
    actualEnvelope N δ p (convolutionWuWindows N Δ V) j ≤
      ((N : ℝ) ^ (1/2-δ)) ^ (4/p.s) *
        boxConvolutionReciprocalMass (convolutionWuWindows N Δ V) := by
  rw [actual_envelope_eq]
  exact secondFunctionalUnit_mass_le _ _ _ (rpow_nonneg (Nat.cast_nonneg N) _) hs hs3
    (fun d hd => (omega3_source_support_le_Q hN hδ hδhi hb hd).1)
    (fun _ hx _ => actual_profiles_geometry hx)
    (fun _ hx _ _ hq => actual_fibre_geometry hp hN hδ hδhi hb hx hq)

def Paid {i : ℕ} (N : ℕ) (δ K ε : ℝ) (W : Fin i → Finset ℕ) (X : ℝ) : Prop :=
  X ≤ ε * ((N : ℝ) / log N) * boxConvolutionReciprocalMass W ∧
  X * (K * wuSingularSeries N / log N) ≤ ε * boxTheta N ((N : ℝ)^(1/2-δ)) W ∧
  X ≤ ε * boxTheta N ((N : ℝ)^(1/2-δ)) W

theorem paid_mono {i N : ℕ} {δ K ε X Y : ℝ} {W : Fin i → Finset ℕ}
    (hXY : X ≤ Y) (hd : 0 ≤ K * wuSingularSeries N / log N)
    (h : Paid N δ K ε W Y) : Paid N δ K ε W X :=
  ⟨hXY.trans h.1, (mul_le_mul_of_nonneg_right hXY hd).trans h.2.1, hXY.trans h.2.2⟩

theorem paid_sum_four {i N : ℕ} {δ K ε : ℝ} {W : Fin i → Finset ℕ}
    (X : Fin 4 → ℝ) (h : ∀ j, Paid N δ K (ε/4) W (X j)) :
    Paid N δ K ε W (∑ j, X j) := by
  have h1 := sum_le_sum (s := (univ : Finset (Fin 4))) (fun j _ => (h j).1)
  have h2 := sum_le_sum (s := (univ : Finset (Fin 4))) (fun j _ => (h j).2.1)
  have h3 := sum_le_sum (s := (univ : Finset (Fin 4))) (fun j _ => (h j).2.2)
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← sum_mul] at h1 h2 h3
  unfold Paid
  constructor
  · nlinarith only [h1]
  constructor <;> nlinarith only [h2, h3]

theorem common_payment (p : SecondFunctionalParameters) (hp : p.MotherAdmissible)
    (hs : 2 < p.s) (hs3 : p.s ≤ 3) (k : ℕ) {δ K ε : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1/2) (hK : 0 ≤ K) (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → ∀ i : ℕ, ∀ Δ : ℝ, ∀ V : Fin i → ℝ,
      wuSourceBox k δ N i Δ V →
      let W := convolutionWuWindows N Δ V
      (∀ j : Fin 4, actualSource N δ p W j ≤ actualEnvelope N δ p W j ∧
        Paid N δ K (ε/4) W (actualSource N δ p W j) ∧
        Paid N δ K (ε/4) W (actualEnvelope N δ p W j)) ∧
      Paid N δ K ε W (∑ j : Fin 4, actualSource N δ p W j) ∧
      Paid N δ K ε W (∑ j : Fin 4, actualEnvelope N δ p W j) := by
  obtain ⟨T,hT4,hT⟩ := secondFunctionalUnit_common_payment k hδ hδhi hs hK
    (show 0 < ε/4 by positivity)
  refine ⟨T,hT4,?_⟩
  intro N hN i Δ V hb
  dsimp only
  have hN4 : 4 ≤ N := hT4.trans hN
  have hdens : 0 ≤ K * wuSingularSeries N / log N :=
    div_nonneg (mul_nonneg hK (wuSingularSeries_pos N (by omega)).le)
      (log_pos (by exact_mod_cast (show 1 < N by omega))).le
  have hbase := hT N hN i Δ V hb
  have hE : ∀ j : Fin 4, Paid N δ K (ε/4) (convolutionWuWindows N Δ V)
      (actualEnvelope N δ p (convolutionWuWindows N Δ V) j) := by
    intro j
    exact paid_mono (actual_envelope_mass hp hs hs3 (by omega) hδ hδhi hb j) hdens hbase
  have hSE := fun j => actual_source_le p (by omega) hδ hδhi hb j
  have hS : ∀ j : Fin 4, Paid N δ K (ε/4) (convolutionWuWindows N Δ V)
      (actualSource N δ p (convolutionWuWindows N Δ V) j) :=
    fun j => paid_mono (hSE j) hdens (hE j)
  exact ⟨fun j => ⟨hSE j,hS j,hE j⟩, paid_sum_four _ hS, paid_sum_four _ hE⟩

end Wu2008DoubleSieve.FourPrimeUnit

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalFourPrimeUnit

namespace Wu2008DoubleSieve.FourPrimeUnit

open Finset Real

open scoped Classical

theorem actual_gamma_partition {i : ℕ} (N : ℕ) (δ : ℝ) (p : SecondFunctionalParameters)
    (W : Fin i → Finset ℕ) (j : Fin 4) :
    actualSource N δ p W j +
      (∑ d ∈ boxConvolutionSupport W, (convolutionCoeff W d : ℝ) *
        prefixTerm false N d (wuLocalCutoff N δ d p.S)
          (wuLocalCutoff N δ d p.kappa1) (wuLocalCutoff N δ d p.kappa2)
          (wuLocalCutoff N δ d p.kappa3) (wuLocalCutoff N δ d p.s) (word j)) =
      ∑ d ∈ boxConvolutionSupport W, (convolutionCoeff W d : ℝ) *
        secondFunctionalMotherGamma N d N (wuLocalCutoff N δ d p.S)
          (wuLocalCutoff N δ d p.kappa1) (wuLocalCutoff N δ d p.kappa2)
          (wuLocalCutoff N δ d p.kappa3) (wuLocalCutoff N δ d p.s) (16+j.val) := by
  unfold actualSource source
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro d _
  rw [← mul_add, gamma_partition]

end Wu2008DoubleSieve.FourPrimeUnit

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalUnitJoinedSource

namespace Wu2008DoubleSieve

open Finset FourthRowPhiOmega2

open scoped Classical

noncomputable def secondFunctionalFourPrimeNonunitSum (p : SecondFunctionalParameters)
    {i : ℕ} (N : ℕ) (δ : ℝ) (W : Fin i → Finset ℕ) (j : Fin 4) : ℝ :=
  ∑ d ∈ boxConvolutionSupport W, (convolutionCoeff W d : ℝ) *
    FourPrimeUnit.prefixTerm false N d (wuLocalCutoff N δ d p.S)
      (wuLocalCutoff N δ d p.kappa1) (wuLocalCutoff N δ d p.kappa2)
      (wuLocalCutoff N δ d p.kappa3) (wuLocalCutoff N δ d p.s) (FourPrimeUnit.word j)

noncomputable def secondFunctionalNonunitGammaLedger (p : SecondFunctionalParameters)
    {i : ℕ} (N : ℕ) (δ : ℝ) (W : Fin i → Finset ℕ) : ℝ :=
  (∑ j ∈ Icc 5 15, secondFunctionalMotherGammaSum p N δ W j) +
    (∑ j : Fin 4, secondFunctionalFourPrimeNonunitSum p N δ W j) +
    secondFunctionalMotherGammaSum p N δ W 20 + secondFunctionalMotherGammaSum p N δ W 21

theorem secondFunctional_gamma_sum_split (F : ℕ → ℝ) :
    (∑ j ∈ Icc 5 21, F j) = (∑ j ∈ Icc 5 15, F j) +
      (∑ j : Fin 4, F (16 + j.val)) + F 20 + F 21 := by
  rw [sum_Icc_succ_top (a := 5) (b := 20) (by omega) F,
    sum_Icc_succ_top (a := 5) (b := 19) (by omega) F,
    sum_Icc_succ_top (a := 5) (b := 18) (by omega) F,
    sum_Icc_succ_top (a := 5) (b := 17) (by omega) F,
    sum_Icc_succ_top (a := 5) (b := 16) (by omega) F,
    sum_Icc_succ_top (a := 5) (b := 15) (by omega) F]
  simp [Fin.sum_univ_succ]
  ring

theorem secondFunctional_gamma_unit_partition (p : SecondFunctionalParameters)
    {i : ℕ} (N : ℕ) (δ : ℝ) (W : Fin i → Finset ℕ) :
    (∑ j ∈ Icc 5 21, secondFunctionalMotherGammaSum p N δ W j) =
      secondFunctionalNonunitGammaLedger p N δ W +
        ∑ j : Fin 4, FourPrimeUnit.actualSource N δ p W j := by
  have hsum : (∑ j : Fin 4, secondFunctionalMotherGammaSum p N δ W (16 + j.val)) =
      (∑ j : Fin 4, FourPrimeUnit.actualSource N δ p W j) +
      (∑ j : Fin 4, secondFunctionalFourPrimeNonunitSum p N δ W j) := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    exact (FourPrimeUnit.actual_gamma_partition N δ p W j).symm
  rw [secondFunctional_gamma_sum_split, hsum]
  unfold secondFunctionalNonunitGammaLedger
  ring

theorem secondFunctional_unit_joined_source
    (p : SecondFunctionalParameters) (hp : p.MotherAdmissible)
    (hs : 2 < p.s) (hs3 : p.s ≤ 3) (hS : 3 ≤ p.S) (hS5 : p.S ≤ 5)
    (k : ℕ) (hk : 1 ≤ k) {δ ε : ℝ}
    (hδ : 0 < δ) (hδhi : δ ≤ 1 / 10) (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
        5 * wuBoxPhi N δ (convolutionWuWindows N Δ V) p.s ≤
          (4 * wuUpperCoefficient p.S + wuUpperCoefficient p.kappa1 -
            4 * wuImprovementLimit true δ p.S - wuImprovementLimit true δ p.kappa1 -
            J δ p.s p.S - J δ p.kappa2 p.S - J δ p.kappa3 p.S + ε) *
              boxTheta N ((N : ℝ) ^ (1 / 2 - δ)) (convolutionWuWindows N Δ V) +
          secondFunctionalNonunitGammaLedger p N δ (convolutionWuWindows N Δ V) := by
  have hδhalf : δ < 1 / 2 := by linarith
  have heps : 0 < ε / 2 := by positivity
  obtain ⟨A, hA4, hA⟩ := secondFunctional_joined_source p hp hs.le hS hS5
    k hk hδ hδhi heps
  obtain ⟨B, _, hB⟩ := FourPrimeUnit.common_payment p hp hs hs3 k hδ hδhalf
    (K := 0) (by norm_num) heps
  refine ⟨max A B, hA4.trans (le_max_left _ _), ?_⟩
  intro N hN he i Δ V hb
  have ha := hA N ((le_max_left _ _).trans hN) he i Δ V hb
  have hu := (hB N ((le_max_right _ _).trans hN) i Δ V hb).2.1.2.2
  rw [secondFunctional_gamma_unit_partition] at ha
  nlinarith only [ha, hu]

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalFourPrimeNonunit

namespace Wu2008DoubleSieve

open Finset FourthRowPhiOmega2

open scoped Classical

namespace FourPrimeNonunit

open FourPrimeUnit (word)

noncomputable def actualProfiles {i : ℕ} (N : ℕ) (δ : ℝ) (p : SecondFunctionalParameters)
    (W : Fin i → Finset ℕ) (j : Fin 4) : Finset Gamma16Profile :=
  profiles N W (fun d => wuLocalCutoff N δ d p.S)
    (fun d => wuLocalCutoff N δ d p.kappa1) (fun d => wuLocalCutoff N δ d p.kappa2)
    (fun d => wuLocalCutoff N δ d p.kappa3) (fun d => wuLocalCutoff N δ d p.s) (word j)

noncomputable def actualFibre (N : ℕ) (δ : ℝ) (p : SecondFunctionalParameters)
    (j : Fin 4) : Gamma16Profile → Finset ℕ :=
  fibre N (fun d => wuLocalCutoff N δ d p.kappa2)
    (fun d => wuLocalCutoff N δ d p.kappa3) (fun d => wuLocalCutoff N δ d p.s) (word j)

noncomputable def actualSource {i : ℕ} (N : ℕ) (δ : ℝ) (p : SecondFunctionalParameters)
    (W : Fin i → Finset ℕ) (j : Fin 4) : ℝ :=
  source N W (fun d => wuLocalCutoff N δ d p.S)
    (fun d => wuLocalCutoff N δ d p.kappa1) (fun d => wuLocalCutoff N δ d p.kappa2)
    (fun d => wuLocalCutoff N δ d p.kappa3) (fun d => wuLocalCutoff N δ d p.s) (word j)

noncomputable def actualEnvelope {i : ℕ} (N : ℕ) (δ : ℝ) (p : SecondFunctionalParameters)
    (W : Fin i → Finset ℕ) (j : Fin 4) : ℝ :=
  envelope N W (fun d => wuLocalCutoff N δ d p.S)
    (fun d => wuLocalCutoff N δ d p.kappa1) (fun d => wuLocalCutoff N δ d p.kappa2)
    (fun d => wuLocalCutoff N δ d p.kappa3) (fun d => wuLocalCutoff N δ d p.s) (word j)

theorem actual_source_le {i N : ℕ} {δ : ℝ} (p : SecondFunctionalParameters)
    (W : Fin i → Finset ℕ) (hdpos : ∀ d ∈ boxConvolutionSupport W, 0 < d)
    (hN : 4 ≤ N) (he : Even N) (j : Fin 4) :
    secondFunctionalFourPrimeNonunitSum p N δ W j ≤ actualEnvelope N δ p W j :=
  source_le_envelope hdpos hN he j

end FourPrimeNonunit

noncomputable def secondFunctionalSwitchedGammaLedger (p : SecondFunctionalParameters)
    {i : ℕ} (N : ℕ) (δ : ℝ) (W : Fin i → Finset ℕ) : ℝ :=
  (∑ j ∈ Icc 5 15, secondFunctionalMotherGammaSum p N δ W j) +
    (∑ j : Fin 4, FourPrimeNonunit.actualEnvelope N δ p W j) +
    secondFunctionalMotherGammaSum p N δ W 20 + secondFunctionalMotherGammaSum p N δ W 21

theorem secondFunctional_nonunit_ledger_le (p : SecondFunctionalParameters)
    {i N : ℕ} {δ : ℝ} (W : Fin i → Finset ℕ)
    (hdpos : ∀ d ∈ boxConvolutionSupport W, 0 < d) (hN : 4 ≤ N) (he : Even N) :
    secondFunctionalNonunitGammaLedger p N δ W ≤ secondFunctionalSwitchedGammaLedger p N δ W := by
  have hsum := sum_le_sum (s := (univ : Finset (Fin 4)))
    (fun j _ => FourPrimeNonunit.actual_source_le p W hdpos hN he j (δ := δ))
  unfold secondFunctionalNonunitGammaLedger secondFunctionalSwitchedGammaLedger
  linarith only [hsum]

theorem secondFunctional_fourprime_nonunit_joined_source
    (p : SecondFunctionalParameters) (hp : p.MotherAdmissible)
    (hs : 2 < p.s) (hs3 : p.s ≤ 3) (hS : 3 ≤ p.S) (hS5 : p.S ≤ 5)
    (k : ℕ) (hk : 1 ≤ k) {δ ε : ℝ}
    (hδ : 0 < δ) (hδhi : δ ≤ 1 / 10) (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
        5 * wuBoxPhi N δ (convolutionWuWindows N Δ V) p.s ≤
          (4 * wuUpperCoefficient p.S + wuUpperCoefficient p.kappa1 -
            4 * wuImprovementLimit true δ p.S - wuImprovementLimit true δ p.kappa1 -
            J δ p.s p.S - J δ p.kappa2 p.S - J δ p.kappa3 p.S + ε) *
              boxTheta N ((N : ℝ) ^ (1 / 2 - δ)) (convolutionWuWindows N Δ V) +
          secondFunctionalSwitchedGammaLedger p N δ (convolutionWuWindows N Δ V) := by
  obtain ⟨T,hT4,hT⟩ := secondFunctional_unit_joined_source p hp hs hs3 hS hS5
    k hk hδ hδhi hε
  refine ⟨T,hT4,?_⟩
  intro N hN he i Δ V hb
  have hN4 := hT4.trans hN
  have hδhalf : δ < 1/2 := by linarith
  exact (hT N hN he i Δ V hb).trans (add_le_add le_rfl
    (secondFunctional_nonunit_ledger_le p (convolutionWuWindows N Δ V)
      (fun _ hd => (omega3_source_support_le_Q (by omega) hδ hδhalf hb hd).1) hN4 he))

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalHighNonunitFinite

namespace Wu2008DoubleSieve.HighNonunit

open Finset

open scoped Classical

open HighUnitSource (word20 word21)

def word (high : Bool) : List ℕ := if high then word21 else word20

theorem word_length (high : Bool) : 2 ≤ (word high).length := by
  cases high <;> decide

theorem word_last (high : Bool) :
    (word high).getD ((word high).length-1) 0 = 3 := by
  cases high <;> rfl

theorem sigma_labels_le {i N : ℕ} {W : Fin i → Finset ℕ}
    {a b c e f : ℕ → ℝ} {cs : List ℕ}
    (hdpos : ∀ d ∈ boxConvolutionSupport W, 0 < d)
    (hN : 4 ≤ N) (he : Even N) (hcs : 2 ≤ cs.length)
    (hlast : cs.getD (cs.length-1) 0 = 3)
    (σ : ℕ → ℝ) (hσ : ∀ d, 0 ≤ σ d) :
    (∑ x ∈ FourPrimeNonunit.labels N W a b c e f cs, σ x.1) ≤
      ∑ x ∈ profiles N W a b c e f cs, σ x.1 * (fibre N e f x).card := by
  calc
    _ = ∑ y ∈ (FourPrimeNonunit.labels N W a b c e f cs).image (encode N), σ y.1.1 := by
      rw [sum_image (encode_injOn hcs)]
      rfl
    _ ≤ ∑ y ∈ (profiles N W a b c e f cs).sigma (fibre N e f), σ y.1.1 :=
      sum_le_sum_of_subset_of_nonneg (inclusion hdpos hN he hcs hlast)
        (fun y _ _ => hσ y.1.1)
    _ = _ := by
      simp only [sum_sigma, sum_const, nsmul_eq_mul]
      apply sum_congr rfl
      intro x _
      ring

noncomputable def envelope {i : ℕ} (N : ℕ) (W : Fin i → Finset ℕ)
    (a b c e f : ℕ → ℝ) (cs : List ℕ) : ℝ :=
  ∑ x ∈ profiles N W a b c e f cs,
    (convolutionCoeff W x.1 : ℝ) * (fibre N e f x).card

theorem source_le_envelope {i N : ℕ} {W : Fin i → Finset ℕ}
    {a b c e f : ℕ → ℝ} {cs : List ℕ}
    (hdpos : ∀ d ∈ boxConvolutionSupport W, 0 < d)
    (hN : 4 ≤ N) (he : Even N) (hcs : 2 ≤ cs.length)
    (hlast : cs.getD (cs.length-1) 0 = 3) :
    FourPrimeNonunit.source N W a b c e f cs ≤ envelope N W a b c e f cs := by
  rw [FourPrimeNonunit.source_labels]
  exact sigma_labels_le hdpos hN he hcs hlast _ (fun _ => Nat.cast_nonneg _)

noncomputable def actualProfiles {i : ℕ} (N : ℕ) (δ : ℝ) (p : SecondFunctionalParameters)
    (W : Fin i → Finset ℕ) (high : Bool) : Finset Profile :=
  profiles N W (fun d => wuLocalCutoff N δ d p.S)
    (fun d => wuLocalCutoff N δ d p.kappa1) (fun d => wuLocalCutoff N δ d p.kappa2)
    (fun d => wuLocalCutoff N δ d p.kappa3) (fun d => wuLocalCutoff N δ d p.s) (word high)

noncomputable def actualFibre (N : ℕ) (δ : ℝ) (p : SecondFunctionalParameters) :
    Profile → Finset ℕ :=
  fibre N (fun d => wuLocalCutoff N δ d p.kappa3) (fun d => wuLocalCutoff N δ d p.s)

noncomputable def actualSource {i : ℕ} (N : ℕ) (δ : ℝ) (p : SecondFunctionalParameters)
    (W : Fin i → Finset ℕ) (high : Bool) : ℝ :=
  FourPrimeNonunit.source N W (fun d => wuLocalCutoff N δ d p.S)
    (fun d => wuLocalCutoff N δ d p.kappa1) (fun d => wuLocalCutoff N δ d p.kappa2)
    (fun d => wuLocalCutoff N δ d p.kappa3) (fun d => wuLocalCutoff N δ d p.s) (word high)

noncomputable def actualEnvelope {i : ℕ} (N : ℕ) (δ : ℝ) (p : SecondFunctionalParameters)
    (W : Fin i → Finset ℕ) (high : Bool) : ℝ :=
  ∑ x ∈ actualProfiles N δ p W high,
    (convolutionCoeff W x.1 : ℝ) * (actualFibre N δ p x).card

theorem mother_source_le (p : SecondFunctionalParameters) (_hp : p.MotherAdmissible)
    (_hs : 2 ≤ p.s) {k i N : ℕ} {δ Δ : ℝ} {V : Fin i → ℝ}
    (hN : 4 ≤ N) (he : Even N) (hδ : 0 < δ) (hδhi : δ < 1/2)
    (hb : wuSourceBox k δ N i Δ V) (high : Bool) :
    actualSource N δ p (convolutionWuWindows N Δ V) high ≤
      actualEnvelope N δ p (convolutionWuWindows N Δ V) high :=
  source_le_envelope
    (fun _ hd => (omega3_source_support_le_Q (by omega) hδ hδhi hb hd).1)
    hN he (word_length high) (word_last high)

end Wu2008DoubleSieve.HighNonunit

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalHighUnitBoxedLimit

open scoped BigOperators Classical Topology

namespace Wu2008DoubleSieve.HighUnit

open Real Filter SecondFunctionalUnitPrimeFibre

noncomputable def boxed20 (N d : ℕ) (δ a2 a3 b : ℝ) : ℝ :=
  let R := (N : ℝ) ^ (1 / 2 - δ) / d
  ∑ f ∈ primePrefix20 R a2 a3 b,
    ((physical (prefixProduct f) ((N : ℝ) / d) (f (Fin.last 3)).val (R^b)).card : ℝ)

noncomputable def boxed21 (N d : ℕ) (δ a3 b : ℝ) : ℝ :=
  let R := (N : ℝ) ^ (1 / 2 - δ) / d
  ∑ f ∈ primePrefix21 R a3 b,
    ((physical (prefixProduct f) ((N : ℝ) / d) (f (Fin.last 4)).val (R^b)).card : ℝ)

theorem boxed_scale_identity {N d : ℕ} {δ : ℝ}
    (hN : 0 < N) (hd : 0 < d)
    (hR : 1 < (N : ℝ) ^ (1 / 2 - δ) / d) :
    ((N : ℝ) ^ (1 / 2 - δ) / d) ^ omega3XPhi N d δ = (N : ℝ) / d := by
  have hX : 0 < (N : ℝ) / d := div_pos (by exact_mod_cast hN) (by exact_mod_cast hd)
  rw [omega3XPhi, rpow_def_of_pos (lt_trans zero_lt_one hR)]
  rw [mul_div_cancel₀ _ (log_pos hR).ne', exp_log hX]

theorem boxed_pair_uniform (k : ℕ) {δ epsilon : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1 / 2) (he : 0 < epsilon) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
      ∀ d ∈ boxConvolutionSupport (convolutionWuWindows N Δ V),
      ∀ a2 a3 b : ℝ, 1/10 ≤ a2 → 1/10 ≤ a3 → b ≤ 1/2 →
        let R := (N : ℝ) ^ (1 / 2 - δ) / d
        (|log R / ((N : ℝ) / d) * boxed20 N d δ a2 a3 b -
          J20 a2 a3 b (omega3XPhi N d δ)| < epsilon) ∧
        (|log R / ((N : ℝ) / d) * boxed21 N d δ a3 b -
          J21 a3 b (omega3XPhi N d δ)| < epsilon) := by
  obtain ⟨R0, _, hp⟩ := physical_pair_uniform epsilon he
  have hη := wuLocalExponent_pos k hδ hδhi
  obtain ⟨T, hT⟩ := eventually_atTop.mp
    (((tendsto_rpow_atTop hη).comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop R0))
  refine ⟨max 4 T, le_max_left _ _, ?_⟩
  intro N hN i Δ V hb d hd a2 a3 b ha2 ha3 hb'
  have hN4 : 4 ≤ N := (le_max_left _ _).trans hN
  have hg := omega3XPhi_source_bounds (by omega) hδ hδhi hb hd
  have hd0 := boxConvolutionSupport_pos
    (fun j p hp => (mem_convolutionWuWindows.mp hp).1.pos) hd
  have hs := boxed_scale_identity (by omega : 0 < N) hd0 hg.2.1
  have hlarge := (hT N ((le_max_right _ _).trans hN)).trans hg.1
  have h := hp _ hlarge a2 a3 b (omega3XPhi N d δ) ha2 ha3 hb'
  simpa only [hs, boxed20, boxed21] using h

theorem unnormalize {N d : ℕ} {R E J epsilon : ℝ}
    (hN : 0 < N) (hd : 0 < d) (hR : 1 < R)
    (h : |log R / ((N : ℝ) / d) * E - J| < epsilon) :
    |E - (N : ℝ) / ((d : ℝ) * log R) * J| <
      (N : ℝ) / ((d : ℝ) * log R) * epsilon := by
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hl := log_pos hR
  have hc : 0 < (N : ℝ) / ((d : ℝ) * log R) := by positivity
  have heq : E - (N : ℝ) / ((d : ℝ) * log R) * J =
      (N : ℝ) / ((d : ℝ) * log R) * (log R / ((N : ℝ) / d) * E - J) := by
    field_simp
  rw [heq, abs_mul, abs_of_pos hc]
  exact mul_lt_mul_of_pos_left h hc

theorem boxed_pair_unnormalized (k : ℕ) {δ epsilon : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1 / 2) (he : 0 < epsilon) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
      ∀ d ∈ boxConvolutionSupport (convolutionWuWindows N Δ V),
      ∀ a2 a3 b : ℝ, 1/10 ≤ a2 → 1/10 ≤ a3 → b ≤ 1/2 →
        let R := (N : ℝ) ^ (1 / 2 - δ) / d
        (|boxed20 N d δ a2 a3 b - (N : ℝ) / ((d : ℝ) * log R) *
          J20 a2 a3 b (omega3XPhi N d δ)| <
            (N : ℝ) / ((d : ℝ) * log R) * epsilon) ∧
        (|boxed21 N d δ a3 b - (N : ℝ) / ((d : ℝ) * log R) *
          J21 a3 b (omega3XPhi N d δ)| <
            (N : ℝ) / ((d : ℝ) * log R) * epsilon) := by
  obtain ⟨T, hT4, hT⟩ := boxed_pair_uniform k hδ hδhi he
  refine ⟨T, hT4, ?_⟩
  intro N hN i Δ V hb d hd a2 a3 b ha2 ha3 hb'
  have hN4 : 4 ≤ N := hT4.trans hN
  have hg := omega3XPhi_source_bounds (by omega) hδ hδhi hb hd
  have hd0 := boxConvolutionSupport_pos
    (fun j p hp => (mem_convolutionWuWindows.mp hp).1.pos) hd
  obtain ⟨h20, h21⟩ := hT N hN i Δ V hb d hd a2 a3 b ha2 ha3 hb'
  exact ⟨unnormalize (by omega) hd0 hg.2.1 h20,
    unnormalize (by omega) hd0 hg.2.1 h21⟩

end Wu2008DoubleSieve.HighUnit

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalHighUnitBoxedSigma

open scoped BigOperators Classical

namespace Wu2008DoubleSieve.HighUnit

open Real Finset

noncomputable def boxedSigma20 {i : ℕ} (N : ℕ) (δ : ℝ)
    (W : Fin i → Finset ℕ) (a2 a3 b : ℕ → ℝ) : ℝ :=
  ∑ d ∈ boxConvolutionSupport W, (convolutionCoeff W d : ℝ) *
    boxed20 N d δ (a2 d) (a3 d) (b d)

noncomputable def boxedSigma21 {i : ℕ} (N : ℕ) (δ : ℝ)
    (W : Fin i → Finset ℕ) (a3 b : ℕ → ℝ) : ℝ :=
  ∑ d ∈ boxConvolutionSupport W, (convolutionCoeff W d : ℝ) *
    boxed21 N d δ (a3 d) (b d)

noncomputable def boxedIntegral20 {i : ℕ} (N : ℕ) (δ : ℝ)
    (W : Fin i → Finset ℕ) (a2 a3 b : ℕ → ℝ) : ℝ :=
  (N : ℝ) * ∑ d ∈ boxConvolutionSupport W,
    (convolutionCoeff W d : ℝ) /
      ((d : ℝ) * log ((N : ℝ) ^ (1 / 2 - δ) / d)) *
        J20 (a2 d) (a3 d) (b d) (omega3XPhi N d δ)

noncomputable def boxedIntegral21 {i : ℕ} (N : ℕ) (δ : ℝ)
    (W : Fin i → Finset ℕ) (a3 b : ℕ → ℝ) : ℝ :=
  (N : ℝ) * ∑ d ∈ boxConvolutionSupport W,
    (convolutionCoeff W d : ℝ) /
      ((d : ℝ) * log ((N : ℝ) ^ (1 / 2 - δ) / d)) *
        J21 (a3 d) (b d) (omega3XPhi N d δ)

theorem sigma_abs_error {i N : ℕ} {δ B : ℝ} (W : Fin i → Finset ℕ)
    (E J : ℕ → ℝ)
    (hError : ∀ d ∈ boxConvolutionSupport W,
      |E d - (N : ℝ) / ((d : ℝ) * log ((N : ℝ) ^ (1 / 2 - δ) / d)) * J d| ≤ B / d) :
    |(∑ d ∈ boxConvolutionSupport W, (convolutionCoeff W d : ℝ) * E d) -
      (N : ℝ) * ∑ d ∈ boxConvolutionSupport W,
        (convolutionCoeff W d : ℝ) /
          ((d : ℝ) * log ((N : ℝ) ^ (1 / 2 - δ) / d)) * J d| ≤
      B * boxConvolutionReciprocalMass W := by
  rw [mul_sum, ← sum_sub_distrib]
  calc
    _ ≤ ∑ d ∈ boxConvolutionSupport W,
        |(convolutionCoeff W d : ℝ) * E d - (N : ℝ) *
          ((convolutionCoeff W d : ℝ) /
            ((d : ℝ) * log ((N : ℝ) ^ (1 / 2 - δ) / d)) * J d)| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ boxConvolutionSupport W, B * ((convolutionCoeff W d : ℝ) / d) := by
      apply sum_le_sum
      intro d hd
      have heq : (convolutionCoeff W d : ℝ) * E d - (N : ℝ) *
          ((convolutionCoeff W d : ℝ) /
            ((d : ℝ) * log ((N : ℝ) ^ (1 / 2 - δ) / d)) * J d) =
          (convolutionCoeff W d : ℝ) *
            (E d - (N : ℝ) / ((d : ℝ) * log ((N : ℝ) ^ (1 / 2 - δ) / d)) * J d) := by ring
      rw [heq, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      convert mul_le_mul_of_nonneg_left (hError d hd)
        (Nat.cast_nonneg (convolutionCoeff W d) : (0 : ℝ) ≤ _) using 1
      ring
    _ = _ := by rw [boxConvolutionReciprocalMass, mul_sum]

theorem boxed_sigma_pair_uniform (k : ℕ) {δ epsilon : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1 / 2) (he : 0 < epsilon) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
      ∀ a2 a3 b : ℕ → ℝ,
      (∀ d ∈ boxConvolutionSupport (convolutionWuWindows N Δ V),
        1/10 ≤ a2 d ∧ 1/10 ≤ a3 d ∧ b d ≤ 1/2) →
      let W := convolutionWuWindows N Δ V
      (|boxedSigma20 N δ W a2 a3 b - boxedIntegral20 N δ W a2 a3 b| ≤
        epsilon * ((N : ℝ) / log N) * boxConvolutionReciprocalMass W) ∧
      (|boxedSigma21 N δ W a3 b - boxedIntegral21 N δ W a3 b| ≤
        epsilon * ((N : ℝ) / log N) * boxConvolutionReciprocalMass W) := by
  have hη := wuLocalExponent_pos k hδ hδhi
  obtain ⟨T, hT4, hT⟩ := boxed_pair_unnormalized k hδ hδhi (mul_pos he hη)
  refine ⟨T, hT4, ?_⟩
  intro N hN i Δ V hb a2 a3 b hw
  have hN2 : 2 ≤ N := by omega
  have hpoint : ∀ d ∈ boxConvolutionSupport (convolutionWuWindows N Δ V),
      (|boxed20 N d δ (a2 d) (a3 d) (b d) -
        (N : ℝ) / ((d : ℝ) * log ((N : ℝ) ^ (1 / 2 - δ) / d)) *
          J20 (a2 d) (a3 d) (b d) (omega3XPhi N d δ)| ≤
        epsilon * ((N : ℝ) / log N) / d) ∧
      (|boxed21 N d δ (a3 d) (b d) -
        (N : ℝ) / ((d : ℝ) * log ((N : ℝ) ^ (1 / 2 - δ) / d)) *
          J21 (a3 d) (b d) (omega3XPhi N d δ)| ≤
        epsilon * ((N : ℝ) / log N) / d) := by
    intro d hd
    obtain ⟨ha2, ha3, hb'⟩ := hw d hd
    obtain ⟨h20, h21⟩ := hT N hN i Δ V hb d hd (a2 d) (a3 d) (b d) ha2 ha3 hb'
    have hpay := omega3X_log_scale_error_le hN2 hδ hδhi hb hd he.le
    exact ⟨h20.le.trans hpay, h21.le.trans hpay⟩
  exact ⟨sigma_abs_error _ _ _ (fun d hd => (hpoint d hd).1),
    sigma_abs_error _ _ _ (fun d hd => (hpoint d hd).2)⟩

theorem boxed_sigma_pair_combined (k : ℕ) {δ epsilon : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1 / 2) (he : 0 < epsilon) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
      ∀ a2 a3 b : ℕ → ℝ,
      (∀ d ∈ boxConvolutionSupport (convolutionWuWindows N Δ V),
        1/10 ≤ a2 d ∧ 1/10 ≤ a3 d ∧ b d ≤ 1/2) →
      let W := convolutionWuWindows N Δ V
      (|boxedSigma20 N δ W a2 a3 b - boxedIntegral20 N δ W a2 a3 b| ≤
        (epsilon / 2) * ((N : ℝ) / log N) * boxConvolutionReciprocalMass W) ∧
      (|boxedSigma21 N δ W a3 b - boxedIntegral21 N δ W a3 b| ≤
        (epsilon / 2) * ((N : ℝ) / log N) * boxConvolutionReciprocalMass W) ∧
      (|boxedSigma20 N δ W a2 a3 b + boxedSigma21 N δ W a3 b -
        (boxedIntegral20 N δ W a2 a3 b + boxedIntegral21 N δ W a3 b)| ≤
        epsilon * ((N : ℝ) / log N) * boxConvolutionReciprocalMass W) := by
  obtain ⟨T, hT4, hT⟩ := boxed_sigma_pair_uniform k hδ hδhi (half_pos he)
  refine ⟨T, hT4, ?_⟩
  intro N hN i Δ V hb a2 a3 b hw
  obtain ⟨h20, h21⟩ := hT N hN i Δ V hb a2 a3 b hw
  dsimp only at h20 h21 ⊢
  refine ⟨h20, h21, ?_⟩
  have ht := abs_add_le
    (boxedSigma20 N δ (convolutionWuWindows N Δ V) a2 a3 b -
      boxedIntegral20 N δ (convolutionWuWindows N Δ V) a2 a3 b)
    (boxedSigma21 N δ (convolutionWuWindows N Δ V) a3 b -
      boxedIntegral21 N δ (convolutionWuWindows N Δ V) a3 b)
  rw [show ∀ x y z w : ℝ, x - y + (z - w) = x + z - (y + w) by intros; ring] at ht
  linarith

end Wu2008DoubleSieve.HighUnit

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalHighUnitSourceIntegral

open scoped BigOperators Classical

namespace Wu2008DoubleSieve.HighUnitSource

open HighUnit

theorem parameter_outer_bounds {p : SecondFunctionalParameters}
    (hp : p.MotherAdmissible) (hs : 2 ≤ p.s) :
    1/10 ≤ 1/p.kappa2 ∧ 1/10 ≤ 1/p.kappa3 ∧ 1/p.s ≤ 1/2 := by
  have hk3 : 0 < p.kappa3 := by linarith [hp.s_le_kappa3]
  have hk2 : 0 < p.kappa2 := hk3.trans hp.kappa3_lt_kappa2
  have h2 : p.kappa2 ≤ 10 :=
    hp.kappa2_lt_kappa1.le.trans (hp.kappa1_le_S.trans hp.S_le_ten)
  have h3 : p.kappa3 ≤ 10 := hp.kappa3_lt_kappa2.le.trans h2
  exact ⟨one_div_le_one_div_of_le hk2 h2, one_div_le_one_div_of_le hk3 h3,
    one_div_le_one_div_of_le (by norm_num) hs⟩

end Wu2008DoubleSieve.HighUnitSource

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalHighUnitPrimeOutput

open scoped BigOperators Classical

namespace Wu2008DoubleSieve.HighUnitPrimeOutput

open Finset HighUnitSource SecondFunctionalUnitPrimeFibre

theorem prefix_le20 {N d : ℕ} {R a0 a1 a2 a3 b : ℝ}
    (hd : 0 < d) (hR : 1 < R) (hlow : 1/10 ≤ a2) (hb : b ≤ 1/2) :
    FourPrimeUnit.prefixTerm true N d (R^a0) (R^a1) (R^a2) (R^a3) (R^b) word20 ≤
      ∑ g ∈ HighUnit.primePrefix20 R a2 a3 b,
        ((filteredPhysical N d g (Fin.last 3) (R^b)).card : ℝ) :=
  count_filtered _ _ (geometry20 hd hR hlow hb)

noncomputable def envelope20 {i : ℕ} (N : ℕ) (W : Fin i → Finset ℕ)
    (R a2 a3 b : ℕ → ℝ) : ℝ :=
  ∑ d ∈ boxConvolutionSupport W, (convolutionCoeff W d : ℝ) *
    ∑ g ∈ HighUnit.primePrefix20 (R d) (a2 d) (a3 d) (b d),
      ((filteredPhysical N d g (Fin.last 3) (R d^b d)).card : ℝ)

theorem source_le20 {i N : ℕ} {W : Fin i → Finset ℕ}
    {R a0 a1 a2 a3 b : ℕ → ℝ}
    (hdpos : ∀ d ∈ boxConvolutionSupport W, 0 < d)
    (hR : ∀ d ∈ boxConvolutionSupport W, 1 < R d)
    (hlow : ∀ d ∈ boxConvolutionSupport W, 1/10 ≤ a2 d)
    (hb : ∀ d ∈ boxConvolutionSupport W, b d ≤ 1/2) :
    FourPrimeUnit.source N W (fun d => R d^a0 d) (fun d => R d^a1 d)
      (fun d => R d^a2 d) (fun d => R d^a3 d) (fun d => R d^b d) word20 ≤
      envelope20 N W R a2 a3 b := by
  unfold FourPrimeUnit.source envelope20
  apply sum_le_sum
  intro d hd
  exact mul_le_mul_of_nonneg_left (prefix_le20 (hdpos d hd) (hR d hd)
    (hlow d hd) (hb d hd)) (Nat.cast_nonneg _)

theorem prefix_le21 {N d : ℕ} {R a0 a1 a2 a3 b : ℝ}
    (hd : 0 < d) (hR : 1 < R) (hlow : 1/10 ≤ a3) (hb : b ≤ 1/2) :
    FourPrimeUnit.prefixTerm true N d (R^a0) (R^a1) (R^a2) (R^a3) (R^b) word21 ≤
      ∑ g ∈ HighUnit.primePrefix21 R a3 b,
        ((filteredPhysical N d g (Fin.last 4) (R^b)).card : ℝ) :=
  count_filtered _ _ (geometry21 hd hR hlow hb)

noncomputable def envelope21 {i : ℕ} (N : ℕ) (W : Fin i → Finset ℕ)
    (R a3 b : ℕ → ℝ) : ℝ :=
  ∑ d ∈ boxConvolutionSupport W, (convolutionCoeff W d : ℝ) *
    ∑ g ∈ HighUnit.primePrefix21 (R d) (a3 d) (b d),
      ((filteredPhysical N d g (Fin.last 4) (R d^b d)).card : ℝ)

theorem source_le21 {i N : ℕ} {W : Fin i → Finset ℕ}
    {R a0 a1 a2 a3 b : ℕ → ℝ}
    (hdpos : ∀ d ∈ boxConvolutionSupport W, 0 < d)
    (hR : ∀ d ∈ boxConvolutionSupport W, 1 < R d)
    (hlow : ∀ d ∈ boxConvolutionSupport W, 1/10 ≤ a3 d)
    (hb : ∀ d ∈ boxConvolutionSupport W, b d ≤ 1/2) :
    FourPrimeUnit.source N W (fun d => R d^a0 d) (fun d => R d^a1 d)
      (fun d => R d^a2 d) (fun d => R d^a3 d) (fun d => R d^b d) word21 ≤
      envelope21 N W R a3 b := by
  unfold FourPrimeUnit.source envelope21
  apply sum_le_sum
  intro d hd
  exact mul_le_mul_of_nonneg_left (prefix_le21 (hdpos d hd) (hR d hd)
    (hlow d hd) (hb d hd)) (Nat.cast_nonneg _)

theorem mother_unit_pair_filtered {i k N : ℕ} {δ Δ : ℝ} {V : Fin i → ℝ}
    (hN : 2 ≤ N) (hδ : 0 < δ) (hδhi : δ < 1/2)
    (hbox : wuSourceBox k δ N i Δ V) (p : SecondFunctionalParameters)
    (hp : p.MotherAdmissible) (hs : 2 ≤ p.s) :
    let W := convolutionWuWindows N Δ V
    let R := fun d : ℕ => (N : ℝ) ^ (1/2-δ) / d
    let a0 := fun d => wuLocalCutoff N δ d p.S
    let a1 := fun d => wuLocalCutoff N δ d p.kappa1
    let a2 := fun d => wuLocalCutoff N δ d p.kappa2
    let a3 := fun d => wuLocalCutoff N δ d p.kappa3
    let b := fun d => wuLocalCutoff N δ d p.s
    FourPrimeUnit.source N W a0 a1 a2 a3 b word20 +
      FourPrimeUnit.source N W a0 a1 a2 a3 b word21 ≤
      envelope20 N W R (fun _ => 1/p.kappa2) (fun _ => 1/p.kappa3) (fun _ => 1/p.s) +
      envelope21 N W R (fun _ => 1/p.kappa3) (fun _ => 1/p.s) := by
  have hdpos : ∀ d ∈ boxConvolutionSupport (convolutionWuWindows N Δ V), 0 < d :=
    fun _ hd => boxConvolutionSupport_pos
      (fun j q hq => (mem_convolutionWuWindows.mp hq).1.pos) hd
  have hR : ∀ d ∈ boxConvolutionSupport (convolutionWuWindows N Δ V),
      1 < (N : ℝ) ^ (1/2-δ) / d :=
    fun _ hd => (omega3XPhi_source_bounds hN hδ hδhi hbox hd).2.1
  obtain ⟨h2,h3,hb⟩ := parameter_outer_bounds hp hs
  have h20 := source_le20 (N := N) (a0 := fun _ => 1/p.S) (a1 := fun _ => 1/p.kappa1)
    (a2 := fun _ => 1/p.kappa2) (a3 := fun _ => 1/p.kappa3) (b := fun _ => 1/p.s)
    hdpos hR (fun _ _ => h2) (fun _ _ => hb)
  have h21 := source_le21 (N := N) (a0 := fun _ => 1/p.S) (a1 := fun _ => 1/p.kappa1)
    (a2 := fun _ => 1/p.kappa2) (a3 := fun _ => 1/p.kappa3) (b := fun _ => 1/p.s)
    hdpos hR (fun _ _ => h3) (fun _ _ => hb)
  simpa only [wuLocalCutoff] using add_le_add h20 h21

end Wu2008DoubleSieve.HighUnitPrimeOutput

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalUnitChamberIntegral

open scoped BigOperators Classical

open MeasureTheory Set

namespace Wu2008DoubleSieve.HighUnit

theorem free_tie_ae {n : ℕ} (i j : Fin n) (hij : i ≠ j) :
    ∀ᵐ t ∂volume, t ∈ continuousCube n → t i ≠ t j := by
  let c : Fin n → ℝ := fun k => (if k = i then 1 else 0) - (if k = j then 1 else 0)
  have hc : 1 ≤ |c i| := by simp [c, hij]
  have hn := (measure_eq_zero_iff_ae_notMem).mp (continuousHyperplane_null i c 0 hc)
  filter_upwards [hn] with t ht hcube heq
  apply ht
  refine ⟨hcube, ?_⟩
  simp [c, sub_mul, Finset.sum_sub_distrib, heq]

theorem omitted_tie_ae {n : ℕ} (phi : ℝ) (j : Fin n) :
    ∀ᵐ t ∂volume, t ∈ continuousCube n → t j ≠ phi - ∑ k, t k := by
  let c : Fin n → ℝ := fun k => 1 + (if k = j then 1 else 0)
  have hc : 1 ≤ |c j| := by norm_num [c]
  have hn := (measure_eq_zero_iff_ae_notMem).mp (continuousHyperplane_null j c phi hc)
  filter_upwards [hn] with t ht hcube heq
  apply ht
  refine ⟨hcube, ?_⟩
  change ∑ k, c k * t k = phi
  simp only [c, add_mul, one_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  linarith

theorem append_injective_ae {n : ℕ} (phi : ℝ) :
    ∀ᵐ t ∂volume, t ∈ continuousCube n → Function.Injective (append phi t) := by
  have hf : ∀ᵐ t ∂volume, ∀ i j : Fin n, i ≠ j →
      t ∈ continuousCube n → t i ≠ t j := by
    apply ae_all_iff.mpr
    intro i
    apply ae_all_iff.mpr
    intro j
    by_cases h : i = j
    · exact Filter.Eventually.of_forall (by simp [h])
    · exact (free_tie_ae i j h).mono (fun _ ht _ => ht)
  have hl := ae_all_iff.mpr (fun j : Fin n => omitted_tie_ae phi j)
  filter_upwards [hf, hl] with t ht hs hc
  intro i j he
  revert he
  refine Fin.lastCases ?_ (fun k => ?_) i
  · refine Fin.lastCases ?_ (fun l => ?_) j
    · intro _; rfl
    · intro he
      exact (hs l hc (by simpa [append] using he.symm)).elim
  · refine Fin.lastCases ?_ (fun l => ?_) j
    · intro he
      exact (hs k hc (by simpa [append] using he)).elim
    · intro he
      have hkl : k = l := by
        by_contra hne
        exact ht k l hne hc (by simpa [append] using he)
      exact congrArg Fin.castSucc hkl

theorem unique_sorting {r : ℕ} (x : Fin r → ℝ) (hx : Function.Injective x) :
    ∃! p : Equiv.Perm (Fin r), Monotone (x ∘ p) := by
  refine ⟨Tuple.sort x, Tuple.monotone_sort x, ?_⟩
  intro p hp
  apply Equiv.ext
  intro i
  apply hx
  exact congrFun (Tuple.unique_monotone hp (Tuple.monotone_sort x)) i

theorem weighted_sorting_partition {r : ℕ} (x : Fin r → ℝ) (hx : Function.Injective x) (w : ℝ) :
    (∑ p : Equiv.Perm (Fin r), if Monotone (x ∘ p) then w else 0) = w := by
  obtain ⟨p, hp, hu⟩ := unique_sorting x hx
  rw [Finset.sum_eq_single p]
  · simp [hp]
  · intro q _ hqp
    exact ite_eq_right (fun hq => hqp (hu q hq))
  · simp

theorem D21_box_monotone (a b : ℝ) (x : Fin 6 → ℝ) :
    D21 a b x ↔ (∀ i, a ≤ x i ∧ x i ≤ b) ∧ Monotone x := by
  constructor
  · rintro ⟨h0,h1,h2,h3,h4,h5,h6⟩
    have hm : Monotone x := by
      rw [Fin.monotone_iff_le_succ]
      simpa [Fin.forall_fin_succ] using And.intro h1 ⟨h2,h3,h4,h5⟩
    exact ⟨fun i => ⟨h0.trans (hm (Fin.zero_le i)), (hm (Fin.le_last i)).trans h6⟩, hm⟩
  · rintro ⟨hb,hm⟩
    exact ⟨(hb 0).1, hm (by decide), hm (by decide), hm (by decide),
      hm (by decide), hm (by decide), (hb 5).2⟩

theorem D20_box_monotone (a2 a b : ℝ) (x : Fin 5 → ℝ) :
    D20 a2 a b x ↔ (∀ i : Fin 5, (Fin.cons a2 (fun _ => a) : Fin 5 → ℝ) i ≤ x i ∧
      x i ≤ (Fin.cons a (fun _ => b) : Fin 5 → ℝ) i) ∧ Monotone (fun j : Fin 4 => x j.succ) := by
  constructor
  · rintro ⟨h0,h1,h2,h3,h4,h5,h6⟩
    have hm : Monotone (fun j : Fin 4 => x j.succ) := by
      rw [Fin.monotone_iff_le_succ]
      simpa [Fin.forall_fin_succ] using And.intro h3 ⟨h4,h5⟩
    refine ⟨?_,hm⟩
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact ⟨h0,h1⟩
    · exact ⟨h2.trans (hm (Fin.zero_le j)), (hm (Fin.le_last j)).trans h6⟩
  · rintro ⟨hb,hm⟩
    exact ⟨(hb 0).1, (hb 0).2, (hb 1).1, hm (show (0 : Fin 4) ≤ 1 by decide),
      hm (show (1 : Fin 4) ≤ 2 by decide), hm (show (2 : Fin 4) ≤ 3 by decide), (hb 4).2⟩

theorem section21_chamber (a b phi : ℝ) (t : Fin 5 → ℝ) :
    section21 a b phi t =
      if Monotone (append phi t) then graphWeight (fun _ => a) (fun _ => b) phi t else 0 := by
  unfold section21 graphWeight
  rw [D21_box_monotone]
  have hp : (∏ i, append phi t i) = (∏ i, t i) * (phi - ∑ i, t i) := by
    rw [Fin.prod_univ_castSucc]
    simp only [append, Fin.snoc_castSucc, Fin.snoc_last]
  rw [hp]
  unfold graphBox
  split_ifs <;> simp_all

theorem section20_chamber (a2 a b phi : ℝ) (t : Fin 4 → ℝ) :
    section20 a2 a b phi t =
      if Monotone (fun j : Fin 4 => append phi t j.succ) then
        graphWeight (Fin.cons a2 (fun _ => a)) (Fin.cons a (fun _ => b)) phi t else 0 := by
  unfold section20 graphWeight
  rw [D20_box_monotone]
  have hp : (∏ i, append phi t i) = (∏ i, t i) * (phi - ∑ i, t i) := by
    rw [Fin.prod_univ_castSucc]
    simp only [append, Fin.snoc_castSucc, Fin.snoc_last]
  rw [hp]
  unfold graphBox
  split_ifs <;> simp_all

end Wu2008DoubleSieve.HighUnit

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalClassicalAlgebra

namespace Wu2008DoubleSieve

namespace SecondFunctionalClassicalAlgebra

theorem coefficient_eq {s S B c e : ℝ}
    (hs : 2 ≤ s) (hs3 : s ≤ 3) (hB : 3 ≤ B) (hBS : B ≤ S) (hS5 : S ≤ 5)
    (hc : 2 < c) (hcS : c ≤ S) (he : 2 < e) (heB : e ≤ B) :
    (5 * wuUpperCoefficient s - 4 * wuUpperCoefficient S - wuUpperCoefficient B +
      fourthRowClassicalJ s S + fourthRowClassicalJ c S + fourthRowClassicalJ e S -
      fourthRowClassicalTriangle S c -
      (fourthRowClassicalTriangle S e - fourthRowClassicalTriangle B e)) / 5 =
      -(2 / 5) * fourthRowClassicalL S - (2 / 5) * fourthRowClassicalL B -
      (1 / 5) * fourthRowClassicalL c + (1 / 5) * fourthRowClassicalJ s S +
      (1 / 5) * fourthRowClassicalJ e B := by
  have hAS := firstFunctionalGain_coefficient_eq_log hs hs3 (hB.trans hBS) hS5
  have hAB := firstFunctionalGain_coefficient_eq_log hs hs3 hB (hBS.trans hS5)
  change wuUpperCoefficient s - wuUpperCoefficient S = -fourthRowClassicalL S at hAS
  change wuUpperCoefficient s - wuUpperCoefficient B = -fourthRowClassicalL B at hAB
  rw [fourthRowClassical_triangle_eq_log hcS hc,
    fourthRowClassical_triangle_eq_log (heB.trans hBS) he,
    fourthRowClassical_triangle_eq_log heB he]
  linarith

end SecondFunctionalClassicalAlgebra

end Wu2008DoubleSieve

end
