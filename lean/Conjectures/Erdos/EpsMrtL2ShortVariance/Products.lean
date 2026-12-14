import Conjectures.Erdos.EpsMrtL2ShortVariance.PrimeSamples
import Conjectures.Erdos.EpsMrtL2ShortVariance.LargeValues

namespace MrtShortVariance

open Filter Finset MeasureTheory OAI.JointDickman OAI.TwoPointCorrelations
open scoped Classical Topology

noncomputable section

theorem weighted_integral_sum_sq {ι : Type*} (K : Finset ι) (F : ι → ℝ → ℂ) (w : ι → ℝ)
    (hw : ∀ k ∈ K, 0 < w k) (hF : ∀ k ∈ K, Continuous (F k))
    {T : ℝ} (hT : 0 ≤ T) {E : Set ℝ} (hE : E ⊆ Set.Ioc (-T) T) :
    (∫ t in E, ‖∑ k ∈ K, F k t‖ ^ 2) ≤
      (∑ k ∈ K, w k) * ∑ k ∈ K, (∫ t in E, ‖F k t‖ ^ 2) / w k := by
  have hi (k : ι) (hk : k ∈ K) : IntegrableOn (fun t => ‖F k t‖ ^ 2 / w k) E :=
    (mrt_continuous_square_integrable (hF k hk) hT hE).div_const (w k)
  calc
    _ ≤ ∫ t in E, (∑ k ∈ K, w k) * ∑ k ∈ K, ‖F k t‖ ^ 2 / w k := by
      apply setIntegral_mono_of_nonneg (fun _ _ => sq_nonneg _) _
        ((integrable_finsetSum K hi).const_mul _)
      intro t _
      have hs := sum_sq_le_sum_mul_sum_of_sq_le_mul K (r := fun k => ‖F k t‖)
        (f := w) (g := fun k => ‖F k t‖ ^ 2 / w k) (fun k hk => (hw k hk).le)
        (fun k hk => div_nonneg (sq_nonneg _) (hw k hk).le)
        (fun k hk => (by field_simp [(hw k hk).ne']; exact le_rfl :
          ‖F k t‖ ^ 2 ≤ w k * (‖F k t‖ ^ 2 / w k)))
      exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le K (fun k => F k t)) 2).trans hs
    _ = _ := by
      rw [integral_const_mul, integral_finsetSum K hi]
      congr 1
      apply sum_congr rfl
      intro k _
      simp only [div_eq_mul_inv, integral_mul_const]

theorem wide_product_integral :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop, ∀ (a : ℝ) (N : ℕ),
      Real.exp ((Real.log X) ^ (9 / 10 : ℝ)) ≤ a → a ≤ X ^ (1 / 10 : ℝ) →
      2 ≤ (N : ℝ) / a →
      ∀ (P Q : Finset ℕ) (F f : ℕ → ℂ), OneBounded F → OneBounded f →
      (∀ p ∈ Q, p.Prime ∧ a ≤ (p : ℝ) ∧ (p : ℝ) ≤ 2 * a) →
      ∀ (E : Set ℝ) (T b K : ℝ), MeasurableSet E → 0 ≤ T → T ≤ X →
      E ⊆ Set.Ioc (-T) T →
      (∀ U : Finset ℝ, (∀ t ∈ U, t ∈ E) →
        (∀ x ∈ U, ∀ y ∈ U, x ≠ y → 1 ≤ |x - y|) → (U.card : ℝ) ≤ K) →
      (∀ t ∈ E, ‖mrtCofactorPolynomial P F N a t‖ ≤ b) →
      (∫ t in E,
        ‖mrtExponentialPolynomial Q (fun p => f p / (p : ℂ))
          (fun p => -Real.log (p : ℝ)) t * mrtCofactorPolynomial P F N a t‖ ^ 2) ≤
        2 * (((Real.log X) ^ 10)⁻¹ ^ 2 *
          (48000 * (2 * (1 + Real.log (2 * T + 1)) + K * Real.sqrt (2 * T) * a / N)) +
            b ^ 2 * (C * (Real.log X) ^ 2 / (Real.log a) ^ 3) * ∑ p ∈ Q, 1 / (p : ℝ)) := by
  obtain ⟨C, hC, hprime⟩ := wide_prime_sampling
  have hXlarge : ∀ᶠ X : ℝ in atTop, 3 * X ^ (1 / 10 : ℝ) ≤ X := by
    have hh := (tendsto_rpow_atTop (show (0 : ℝ) < 9 / 10 by norm_num)).eventually_ge_atTop 3
    filter_upwards [hh, eventually_gt_atTop (0 : ℝ)] with X hh hX
    have h := mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ X ^ (1 / 10 : ℝ))
    rw [← Real.rpow_add hX, show (1 / 10 : ℝ) + 9 / 10 = 1 by norm_num, Real.rpow_one] at h
    simpa only [mul_comm] using h
  refine ⟨C, hC, ?_⟩
  filter_upwards [hprime, sparse_large_prime_values, hXlarge, eventually_ge_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop 2] with X hprime hlarge hXlarge hX₁ hlog
  intro a N ha haX hNa P Q F f hF hf hQ E T b K hEm hT hTX hE hcard hb
  let Qf := mrtExponentialPolynomial Q (fun p => f p / (p : ℂ)) (fun p => -Real.log (p : ℝ))
  let Rf := mrtCofactorPolynomial P F N a
  let L := Real.log X
  let τ := (L ^ 10)⁻¹
  let M := ⌈2 * a⌉₊
  have hL : 0 < L := by linarith
  have ha0 : 0 < a := (Real.exp_pos _).trans_le ha
  have ha1 : 1 ≤ a := (Real.one_le_exp (by positivity)).trans ha
  have hMlo : 2 * a ≤ (M : ℝ) := Nat.le_ceil _
  have hMhi : (M : ℝ) ≤ 3 * a := by
    have hh := Nat.ceil_lt_add_one (show 0 ≤ 2 * a by positivity)
    change (M : ℝ) < 2 * a + 1 at hh
    linarith
  have hMX : (M : ℝ) ≤ X := hMhi.trans
    ((mul_le_mul_of_nonneg_left haX (by norm_num : (0 : ℝ) ≤ 3)).trans hXlarge)
  have hMlarge : Real.exp (L ^ (9 / 10 : ℝ)) ≤ (M : ℝ) := ha.trans (by linarith)
  have hQm (p : ℕ) (hp : p ∈ Q) : p.Prime ∧ (M : ℝ) / 3 ≤ (p : ℝ) ∧ p ≤ M :=
    ⟨(hQ p hp).1, by linarith [(hQ p hp).2.1], by exact_mod_cast (hQ p hp).2.2.trans hMlo⟩
  apply bounded_integral_le_twice_samples E hEm _
    (((mrtExponentialPolynomial_continuous _ _ _).mul
      (mrtCofactorPolynomial_continuous P F N a)).norm.pow 2)
    (fun _ _ => sq_nonneg _) hT hE
  intro U hUE hsep
  have hU (t : ℝ) (ht : t ∈ U) : |t| ≤ X := by
    obtain ⟨hlo, hhi⟩ := hE (hUE t ht)
    exact (abs_le.mpr ⟨hlo.le, hhi⟩).trans hTX
  have hdiam (s : ℝ) (hs : s ∈ U) (t : ℝ) (ht : t ∈ U) : |s - t| ≤ 2 * T := by
    obtain ⟨hs₁, hs₂⟩ := hE (hUE s hs)
    obtain ⟨ht₁, ht₂⟩ := hE (hUE t ht)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  let S := U.filter (fun t => τ < ‖Qf t‖)
  have hS : S ⊆ U := filter_subset _ _
  have hsepS (s : ℝ) (hs : s ∈ S) (t : ℝ) (ht : t ∈ S) (hne : s ≠ t) :
      1 ≤ |s - t| := hsep s (hS hs) t (hS ht) hne
  have hlargeS : (S.card : ℝ) ≤ Real.exp (L ^ (1 / 5 : ℝ)) :=
    hlarge M hMlarge hMX Q hQm f hf S (fun t ht => hU t (hS ht)) hsepS
      (fun t ht => (mem_filter.mp ht).2.le)
  have hq := hprime a ha (haX.trans
    (Real.rpow_le_self_of_one_le hX₁ (by norm_num))) Q S (fun p => f p / (p : ℂ)) hQ
    (fun s hs t ht => (hdiam s (hS hs) t (hS ht)).trans (by linarith)) hsepS hlargeS
  have hmass : (∑ p ∈ Q, ‖f p / (p : ℂ)‖ ^ 2) ≤ (1 / a) * ∑ p ∈ Q, 1 / (p : ℝ) := by
    rw [mul_sum]
    apply sum_le_sum
    intro p hp
    have hp0 : 0 < (p : ℝ) := ha0.trans_le (hQ p hp).2.1
    have hnorm := hf p (hQ p hp).1.pos
    rw [norm_div, Complex.norm_natCast]
    calc
      _ ≤ (1 / (p : ℝ)) ^ 2 := by gcongr
      _ ≤ (1 / a) * (1 / (p : ℝ)) := by
        rw [sq]
        exact mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le ha0 (hQ p hp).2.1)
          (by positivity)
  have hprimeE : (∑ t ∈ S, ‖Qf t‖ ^ 2) ≤
      (C * L ^ 2 / (Real.log a) ^ 3) * ∑ p ∈ Q, 1 / (p : ℝ) := by
    apply hq.trans
    have halog : 0 < Real.log a := Real.log_pos (lt_of_lt_of_le (Real.one_lt_exp_iff.mpr
      (Real.rpow_pos_of_pos hL _)) ha)
    have hh := mul_le_mul_of_nonneg_left hmass (show 0 ≤ C * a * L ^ 2 / (Real.log a) ^ 3 by positivity)
    exact hh.trans_eq (by field_simp)
  have hcof := sparse_ramare_cofactor_sampling P F hF N ha1 hNa U hsep
    (show 0 ≤ 2 * T by positivity) hdiam
  have hcof' : (∑ t ∈ U, ‖Rf t‖ ^ 2) ≤
      48000 * (2 * (1 + Real.log (2 * T + 1)) + K * Real.sqrt (2 * T) * a / N) := by
    apply hcof.trans
    have hh := hcard U hUE hsep
    gcongr
  have hh := mellin_product_sample_split U Qf Rf (τ := τ) (by unfold τ; positivity)
    (fun t ht _ => hb t (hUE t ht))
  apply hh.trans
  calc
    _ ≤ τ ^ 2 * (48000 * (2 * (1 + Real.log (2 * T + 1)) + K * Real.sqrt (2 * T) * a / N)) +
        b ^ 2 * ((C * L ^ 2 / (Real.log a) ^ 3) * ∑ p ∈ Q, 1 / (p : ℝ)) := by
      exact add_le_add (mul_le_mul_of_nonneg_left hcof' (sq_nonneg _))
        (mul_le_mul_of_nonneg_left hprimeE (sq_nonneg _))
    _ = _ := by ring

set_option maxHeartbeats 800000 in
theorem weighted_ramare_energy {ι κ : Type*}
    (J : Finset ι) (P : ι → Finset ℕ) (hP : ∀ j ∈ J, ∀ p ∈ P j, p.Prime)
    (hdis : Set.PairwiseDisjoint (J : Set ι) P) {j : ι} (hj : j ∈ J)
    (K : Finset κ) (bin : ℕ → κ) (lower w : κ → ℝ) (hw : ∀ k ∈ K, 0 < w k)
    (hbin : ∀ p ∈ P j, bin p ∈ K) {N : ℕ} (hN : 0 < N)
    {δ : ℝ} (hδ : 1 ≤ δ) (hδ₂ : δ ≤ 2)
    (hL : ∀ p ∈ P j, lower (bin p) ≤ p ∧ (p : ℝ) ≤ δ * lower (bin p))
    (f : ℕ → ℂ) (hf : Multiplicative f) (hf₁ : OneBounded f)
    {T : ℝ} (hT : 0 < T) {E : Set ℝ} (hE : E ⊆ Set.Ioc (-T) T) :
    let F := mrtTypicalCoefficient (J.erase j) P f
    let G := fun k t => mrtExponentialPolynomial ((P j).filter (fun p => bin p = k))
      (fun p => f p / (p : ℂ)) (fun p => -Real.log (p : ℝ)) t *
        mrtCofactorPolynomial (P j) F N (lower k) t
    (∫ t in E, ‖angularMellinPolynomial (Ioc N (2 * N))
        (mrtTypicalCoefficient J P f) t‖ ^ 2) ≤
      2816 * Real.exp 1 * (T / N + 1) *
        ((∑ p ∈ P j, 1 / (p : ℝ) ^ 2) + (∑ p ∈ P j, 1 / (p : ℝ) ^ 2) ^ 2 + (δ - 1)) +
      2 * ((∑ k ∈ K, w k) * ∑ k ∈ K, (∫ t in E, ‖G k t‖ ^ 2) / w k) := by
  dsimp only
  let F := mrtTypicalCoefficient (J.erase j) P f
  let G := fun k t => mrtExponentialPolynomial ((P j).filter (fun p => bin p = k))
    (fun p => f p / (p : ℂ)) (fun p => -Real.log (p : ℝ)) t *
      mrtCofactorPolynomial (P j) F N (lower k) t
  let B := angularMellinPolynomial (Ioc N (2 * N)) (mrtTypicalCoefficient J P f)
  have hG (k : κ) : Continuous (G k) :=
    (mrtExponentialPolynomial_continuous _ _ _).mul (mrtCofactorPolynomial_continuous _ _ _ _)
  have hsum := weighted_integral_sum_sq K G w hw (fun k _ => hG k) hT.le hE
  have herr := mrt_typical_general_prime_mean_square J P hP hdis hj (fun p => lower (bin p))
    hN hδ hδ₂ hL f hf hf₁ hT
  have he (t : ℝ) : (∑ p ∈ P j, mrtDirichletAtom f p t *
      mrtCofactorPolynomial (P j) F N (lower (bin p)) t) = ∑ k ∈ K, G k t :=
    mrt_extracted_prime_bins K (P j) bin hbin lower N f F t
  change (∫ t in -T..T, ‖B t - ∑ p ∈ P j, mrtDirichletAtom f p t *
      mrtCofactorPolynomial (P j) F N (lower (bin p)) t‖ ^ 2) ≤ _ at herr
  simp_rw [he] at herr
  have hB : Continuous B := angularMellinPolynomial_continuous _ _
  have hs := mrt_restricted_energy_split B (fun t => ∑ k ∈ K, G k t)
    hB (continuous_finsetSum K (fun k _ => hG k)) hT.le hE
  change (∫ t in E, ‖B t‖ ^ 2) ≤ _
  exact hs.trans ((add_le_add (mul_le_mul_of_nonneg_left herr (by norm_num))
    (mul_le_mul_of_nonneg_left hsum (by norm_num))).trans_eq (by ring))

end

end MrtShortVariance
