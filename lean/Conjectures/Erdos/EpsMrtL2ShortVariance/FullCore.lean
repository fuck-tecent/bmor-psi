import Conjectures.Erdos.EpsMrtL2ShortVariance.FarTransfer
import Conjectures.Erdos.EpsMrtL2ShortVariance.FrequencyAssembly
import Conjectures.Erdos.EpsMrtL2ShortVariance.LargeDistance

namespace MrtShortVariance

open Filter Finset MeasureTheory OAI.JointDickman OAI.TwoPointCorrelations
open scoped Classical Topology ComplexConjugate

noncomputable section

private theorem phase_distance_at_center (t : ℝ) (N : ℕ) :
    distanceSquared (fun n => halaszPowerPhase (-t) n) N t = 0 := by
  unfold distanceSquared squaredDistance
  apply sum_eq_zero
  intro p _
  have he : halaszPowerPhase (-t) p = mrtArchimedeanTwist t p := by
    simp only [halaszPowerPhase, mrtArchimedeanTwist, neg_neg]
  change (1 - (halaszPowerPhase (-t) p * conj (mrtArchimedeanTwist t p)).re) / (p : ℝ) = 0
  rw [he, Complex.mul_conj', mrtArchimedeanTwist_norm]
  norm_num

private theorem phase_coefficient_multiplicative (t : ℝ) :
    Multiplicative (fun n : ℕ => halaszPowerPhase (-t) n) := by
  intro a b ha hb _
  change halaszPowerPhase (-t) ((a * b : ℕ) : ℝ) = halaszPowerPhase (-t) a * halaszPowerPhase (-t) b
  rw [Nat.cast_mul]
  exact halasz_power_phase_mul (-t) a b (by exact_mod_cast ha) (by exact_mod_cast hb)

private theorem centered_polynomial_energy (S : Finset ℕ) (f : ℕ → ℂ) (t : ℝ) (c : ℂ)
    {E : Set ℝ} {T : ℝ} (hT : 0 ≤ T) (hE : E ⊆ Set.Ioc (-T) T) :
    let F := angularMellinPolynomial S f
    let G := angularMellinPolynomial S (fun n => halaszPowerPhase (-t) n)
    (∫ u in E, ‖angularMellinPolynomial S (centeredCoefficient f t c) u‖ ^ 2) ≤
      2 * (∫ u in E, ‖F u‖ ^ 2) + 2 * ‖c‖ ^ 2 * (∫ u in E, ‖G u‖ ^ 2) := by
  dsimp only
  let F := angularMellinPolynomial S f
  let G := angularMellinPolynomial S (fun n => halaszPowerPhase (-t) n)
  have he (u : ℝ) : angularMellinPolynomial S (centeredCoefficient f t c) u = (F u - c * G u) / 3 := by
    unfold F G angularMellinPolynomial centeredCoefficient
    rw [mul_sum, ← sum_sub_distrib, sum_div]
    apply sum_congr rfl
    intro n _
    ring
  have hF : Continuous F := angularMellinPolynomial_continuous _ _
  have hG : Continuous G := angularMellinPolynomial_continuous _ _
  have hiF := mrt_continuous_square_integrable hF hT hE
  have hiG := mrt_continuous_square_integrable hG hT hE
  calc
    _ ≤ ∫ u in E, 2 * ‖F u‖ ^ 2 + (2 * ‖c‖ ^ 2) * ‖G u‖ ^ 2 := by
      apply setIntegral_mono_of_nonneg (fun _ _ => sq_nonneg _) _
        ((hiF.const_mul 2).add (hiG.const_mul (2 * ‖c‖ ^ 2)))
      intro u _
      change ‖angularMellinPolynomial S (centeredCoefficient f t c) u‖ ^ 2 ≤
        2 * ‖F u‖ ^ 2 + (2 * ‖c‖ ^ 2) * ‖G u‖ ^ 2
      rw [he, norm_div, show ‖(3 : ℂ)‖ = 3 by norm_num]
      have hp := (div_le_self (norm_nonneg (F u - c * G u)) (by norm_num : (1 : ℝ) ≤ 3)).trans
        ((norm_sub_le _ _).trans_eq (by rw [norm_mul]))
      have hs := pow_le_pow_left₀ (by positivity) hp 2
      nlinarith only [hs, sq_nonneg (‖F u‖ - ‖c‖ * ‖G u‖)]
    _ = _ := by rw [integral_add (hiF.const_mul 2) (hiG.const_mul _), integral_const_mul, integral_const_mul]

set_option maxHeartbeats 1800000 in
theorem farAffineCore : FarAffineCore := by
  obtain ⟨C, H₀, hC, hH₀, hfar⟩ := uncentered_far_energy
  obtain ⟨D, hD, hlarge⟩ := large_distance_center_small
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp (hfar.and hlarge)
  let R := max H₀ X₀
  let K := 10 * C + 288 * Real.exp 1 * D
  refine ⟨2 * K, R, by unfold K; positivity, hH₀.trans (le_max_left _ _), ?_⟩
  intro X H hRH hHX f hf₁ hf hfm
  have hHH₀ : H₀ ≤ H := (le_max_left _ _).trans hRH
  have hH₁ : 10 ≤ H := hH₀.trans hHH₀
  have hH : 0 < H := by linarith
  have hX : 0 < X := Real.sqrt_pos.mp (hH.trans_le hHX)
  have hHX' : H ≤ X := by
    have hh := (Real.le_sqrt hH.le hX.le).mp hHX
    nlinarith only [hh, hH₁, mul_nonneg (show 0 ≤ H - 1 by linarith) hH.le]
  have hXX₀ : X₀ ≤ X := (le_max_right _ _).trans (hRH.trans hHX')
  have hfar := (hX₀ X hXX₀).1 H hHH₀
  have hlarge := (hX₀ X hXX₀).2 f hf₁ hf hfm
  obtain ⟨t₀, ht₀, hmin⟩ := exists_distance_minimizer f ⌊4 * X⌋₊ hX.le
  let b := errorRate X H
  have hb : 0 ≤ b := (errorRate_pos (H := H) (hH₁.trans hHX')).le
  have hK : 0 ≤ K := by unfold K; positivity
  have hgoal :
      ∃ t : ℝ, |t| ≤ X ∧
        let c := shortMean (fun n => f n * halaszPowerPhase t n) X X
        ∀ T : ℝ, 1 ≤ T → T ≤ X / 2 →
        (∫ u in Set.Ioc (-T) T ∩ awayFrequencySet X f t,
          ‖angularMellinPolynomial (Ioc ⌊X⌋₊ ⌊4 * X⌋₊) (centeredCoefficient f t c) u‖ ^ 2) ≤
          K * (1 + T * H / X) * b := by
    let S := Ioc ⌊X⌋₊ ⌊4 * X⌋₊
    by_cases hh : Real.log (Real.log (4 * X)) / 8 ≤ distanceSquared f ⌊4 * X⌋₊ t₀
    · have hh' (v : ℝ) (hv : |v| ≤ X) :
          Real.log (Real.log (4 * X)) / 8 ≤ distanceSquared f ⌊4 * X⌋₊ v := hh.trans (hmin v hv)
      refine ⟨0, by simpa using hX.le, ?_⟩
      let c := shortMean (fun n => f n * halaszPowerPhase 0 n) X X
      have heq : c = shortMean f X X := by simp [c, halaszPowerPhase]
      dsimp only
      intro T hT hTX
      let E := Set.Ioc (-T) T ∩ awayFrequencySet X f 0
      have hET : E ⊆ Set.Ioc (-T) T := Set.inter_subset_left
      have hEm : MeasurableSet E := measurableSet_Ioc.inter (measurable_awayFrequencySet X f 0)
      have hT₀ : 0 < T := by linarith
      have hF := hfar f hf₁ hf hfm t₀ ht₀ hmin E T hEm hT₀ hTX hET (fun _ _ => Or.inl hh)
      change _ ≤ C * (1 + T * H / X) * b at hF
      let G := angularMellinPolynomial S (fun n => halaszPowerPhase (-0) n)
      have hG : (∫ u in E, ‖G u‖ ^ 2) ≤ 144 * Real.exp 1 := by
        have hG₁ : OneBounded (fun n => halaszPowerPhase (-0) n) := fun n _ => (halasz_power_phase_norm _ _).le
        have hU := full_frequency_energy _ hG₁ hX hT₀
        have hdiv : T / X ≤ 1 / 2 := (div_le_iff₀ hX).mpr (by linarith)
        have hGc : Continuous G := angularMellinPolynomial_continuous _ _
        have hGint := mrt_restricted_square_le_interval hGc hT₀.le hET
        exact hGint.trans (hU.trans (by nlinarith only [mul_le_mul_of_nonneg_left hdiv (Real.exp_pos 1).le]))
      have hc : ‖c‖ ^ 2 ≤ D * b := by
        rw [heq]
        exact (hlarge hh').trans (by
          rw [div_eq_mul_one_div]
          exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _)) hD.le)
      have hcent := centered_polynomial_energy S f 0 c hT₀.le hET
      have hG₀ : 0 ≤ ∫ u in E, ‖G u‖ ^ 2 := setIntegral_nonneg hEm (fun _ _ => sq_nonneg _)
      have hcost := mul_le_mul (mul_le_mul_of_nonneg_left hc (by norm_num : (0 : ℝ) ≤ 2)) hG hG₀
        (by positivity : 0 ≤ 2 * (D * b))
      have hk : 1 ≤ 1 + T * H / X := le_add_of_nonneg_right (by positivity)
      have hb' : b ≤ (1 + T * H / X) * b := le_mul_of_one_le_left hb hk
      change (∫ u in E, ‖angularMellinPolynomial S (centeredCoefficient f 0 c) u‖ ^ 2) ≤ _
      apply hcent.trans
      apply (add_le_add (mul_le_mul_of_nonneg_left hF (by norm_num : (0 : ℝ) ≤ 2)) hcost).trans
      unfold K
      have hh₁ := mul_le_mul_of_nonneg_left hb' (show 0 ≤ 288 * Real.exp 1 * D by positivity)
      have hh₂ : 0 ≤ 8 * C * ((1 + T * H / X) * b) := by positivity
      nlinarith only [hh₁, hh₂]
    · refine ⟨t₀, ht₀, ?_⟩
      let c := shortMean (fun n => f n * halaszPowerPhase t₀ n) X X
      let g := fun n : ℕ => halaszPowerPhase (-t₀) n
      have hg : OneBounded g := fun n _ => (halasz_power_phase_norm _ _).le
      have hg₁ : g 1 = 1 := by simp [g, halaszPowerPhase]
      have hgg := phase_coefficient_multiplicative t₀
      have hminG (u : ℝ) (_hu : |u| ≤ X) :
          distanceSquared g ⌊4 * X⌋₊ t₀ ≤ distanceSquared g ⌊4 * X⌋₊ u := by
        rw [show distanceSquared g ⌊4 * X⌋₊ t₀ = 0 from phase_distance_at_center t₀ _]
        exact halasz_distance_nonneg g hg _ _
      have hTwist : OneBounded (fun n => f n * halaszPowerPhase t₀ n) := by
        intro n hn
        simpa only [norm_mul, halasz_power_phase_norm, mul_one] using hf n hn
      have hc : ‖c‖ ≤ 2 := (norm_shortMean_le _ hTwist hX.le hX).trans
        ((div_le_iff₀ hX).mpr (by linarith))
      dsimp only
      intro T hT hTX
      let E := Set.Ioc (-T) T ∩ awayFrequencySet X f t₀
      have hET : E ⊆ Set.Ioc (-T) T := Set.inter_subset_left
      have hEm : MeasurableSet E := measurableSet_Ioc.inter (measurable_awayFrequencySet X f t₀)
      have hT₀ : 0 < T := by linarith
      have hsep (u : ℝ) (hu : u ∈ E) : nearFrequencyRadius X ≤ |u - t₀| := hu.2.resolve_right hh
      have h₁ := hfar f hf₁ hf hfm t₀ ht₀ hmin E T hEm hT₀ hTX hET (fun u hu => Or.inr (hsep u hu))
      have h₂ := hfar g hg₁ hg hgg t₀ ht₀ hminG E T hEm hT₀ hTX hET (fun u hu => Or.inr (hsep u hu))
      change _ ≤ C * (1 + T * H / X) * b at h₁ h₂
      have hG₀ : 0 ≤ ∫ u in E, ‖angularMellinPolynomial S g u‖ ^ 2 :=
        setIntegral_nonneg hEm (fun _ _ => sq_nonneg _)
      have hc' : 2 * ‖c‖ ^ 2 ≤ 8 := by nlinarith only [pow_le_pow_left₀ (norm_nonneg _) hc 2]
      have hG := mul_le_mul hc' h₂ hG₀ (by norm_num : (0 : ℝ) ≤ 8)
      change (∫ u in E, ‖angularMellinPolynomial S (centeredCoefficient f t₀ c) u‖ ^ 2) ≤ _
      apply (centered_polynomial_energy S f t₀ c hT₀.le hET).trans
      apply (add_le_add (mul_le_mul_of_nonneg_left h₁ (by norm_num : (0 : ℝ) ≤ 2)) hG).trans
      have hh₁ : 0 ≤ 288 * Real.exp 1 * D * ((1 + T * H / X) * b) := by positivity
      unfold K
      nlinarith only [hh₁]
  obtain ⟨t, ht, ht'⟩ := hgoal
  refine ⟨t, ht, K * b, K * b * H / X, by positivity, by positivity, ?_, ?_⟩
  · change K * b + K * b * H / X * X / H ≤ 2 * K * b
    have he : K * b + K * b * H / X * X / H = 2 * K * b := by field_simp; ring
    exact he.le
  intro T hT hTX
  exact (ht' T hT hTX).trans_eq (by ring)

theorem centeredAffineCore : CenteredAffineCore :=
  centeredAffine_of_far farAffineCore

end

end MrtShortVariance
