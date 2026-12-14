import Mathlib
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart064
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart065

-- Adapted from subfish-zhou/goldbach-lean, Apache-2.0.

section

-- Source: MathlibNt.Wu2008DoubleSieve.SeventhEighthClassicalIntegral

namespace Wu2008DoubleSieve.SeventhEighth

open Set Real MeasureTheory

open scoped Interval

noncomputable def classicalKernel (t v : ℝ) : ℝ := 1 / (t * v * (1 - t - v))

noncomputable def J7 : ℝ :=
  ∫ t in sigma..(1 / 3), log ((1 - 2 * t) / t) / (t * (1 - t))

noncomputable def J8 : ℝ :=
  ∫ t in alpha..(1 / 3), log (2 - 3 * t) / (t * (1 - t))

theorem classical_parameters :
    0 < alpha ∧ alpha < sigma ∧ sigma < 1 / 3 := by
  norm_num [alpha, sigma]

theorem classical_slice_integral {t l : ℝ}
    (ht : 0 < t) (hl : 0 < l) (hlo : l ≤ (1 - t) / 2) :
    (∫ v in l..((1 - t) / 2), classicalKernel t v) =
      log ((1 - t - l) / l) / (t * (1 - t)) := by
  have ht1 : 0 < 1 - t := by linarith
  have hdl : 0 < 1 - t - l := by linarith
  have hd : ∀ v ∈ uIcc l ((1 - t) / 2),
      HasDerivAt (fun v => (log v - log (1 - t - v)) / (1 - t))
        (1 / (1 - t - v) / v) v := by
    intro v hv
    rw [uIcc_of_le hlo] at hv
    have hv0 : 0 < v := hl.trans_le hv.1
    have hvd : 0 < 1 - t - v := by linarith [hv.2]
    have h := ((hasDerivAt_log hv0.ne').sub
      (((hasDerivAt_const v (1 - t)).sub (hasDerivAt_id v)).log hvd.ne')).div_const (1 - t)
    dsimp only [Pi.sub_apply, id_eq] at h
    convert h using 1
    field_simp
    ring
  have hc : ContinuousOn (fun v => 1 / (1 - t - v) / v)
      (Icc l ((1 - t) / 2)) := by
    apply ContinuousOn.div
    · apply continuousOn_const.div
      · exact continuousOn_const.sub continuousOn_id
      · intro v hv
        have : 0 < 1 - t - v := by linarith [hv.2]
        exact this.ne'
    · exact continuousOn_id
    · intro v hv
      exact (hl.trans_le hv.1).ne'
  have hi : IntervalIntegrable (fun v => 1 / (1 - t - v) / v) volume
      l ((1 - t) / 2) := by
    apply ContinuousOn.intervalIntegrable
    simpa only [uIcc_of_le hlo] using hc
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  have heq : (fun v => classicalKernel t v) =
      (fun v => (1 / (1 - t - v) / v) / t) := by
    funext v
    unfold classicalKernel
    simp only [div_div]
    congr 1
    ring
  rw [heq, intervalIntegral.integral_div, he]
  rw [show 1 - t - (1 - t) / 2 = (1 - t) / 2 by ring,
    sub_self, zero_div, zero_sub, log_div hdl.ne' hl.ne']
  field_simp
  ring

theorem seventh_slice {t : ℝ} (ht : t ∈ Icc sigma (1 / 3 : ℝ)) :
    (∫ v in t..((1 - t) / 2), classicalKernel t v) =
      log ((1 - 2 * t) / t) / (t * (1 - t)) := by
  have ht0 : 0 < t := (classical_parameters.1.trans classical_parameters.2.1).trans_le ht.1
  simpa only [show 1 - t - t = 1 - 2 * t by ring] using
    classical_slice_integral ht0 ht0 (by linarith [ht.2])

theorem eighth_slice {t : ℝ} (ht : t ∈ Icc alpha (1 / 3 : ℝ)) :
    (∫ v in (1 / 3 : ℝ)..((1 - t) / 2), classicalKernel t v) =
      log (2 - 3 * t) / (t * (1 - t)) := by
  have ht0 : 0 < t := classical_parameters.1.trans_le ht.1
  simpa only [show (1 - t - (1 / 3 : ℝ)) / (1 / 3) = 2 - 3 * t by ring] using
    classical_slice_integral ht0 (by norm_num : (0 : ℝ) < 1 / 3) (by linarith [ht.2])

theorem J7_eq_triangle_integral :
    J7 = ∫ t in sigma..(1 / 3),
      ∫ v in t..((1 - t) / 2), classicalKernel t v := by
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le classical_parameters.2.2.le] at ht
  exact (seventh_slice ht).symm

theorem J8_eq_triangle_integral :
    J8 = ∫ t in alpha..(1 / 3),
      ∫ v in (1 / 3 : ℝ)..((1 - t) / 2), classicalKernel t v := by
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le (classical_parameters.2.1.le.trans classical_parameters.2.2.le)] at ht
  exact (eighth_slice ht).symm

theorem seventh_integrand_continuous :
    ContinuousOn (fun t => log ((1 - 2 * t) / t) / (t * (1 - t)))
      (Icc sigma (1 / 3 : ℝ)) := by
  apply ContinuousOn.div
  · apply ContinuousOn.log
    · exact (continuousOn_const.sub (continuousOn_const.mul continuousOn_id)).div
        continuousOn_id (fun t ht =>
          ((classical_parameters.1.trans classical_parameters.2.1).trans_le ht.1).ne')
    · intro t ht
      have ht0 : 0 < t := (classical_parameters.1.trans classical_parameters.2.1).trans_le ht.1
      exact (div_pos (by linarith [ht.2] : 0 < 1 - 2 * t) ht0).ne'
  · exact continuousOn_id.mul (continuousOn_const.sub continuousOn_id)
  · intro t ht
    exact mul_ne_zero
      ((classical_parameters.1.trans classical_parameters.2.1).trans_le ht.1).ne'
      (show 1 - t ≠ 0 from (sub_pos.mpr (lt_of_le_of_lt ht.2 (by norm_num))).ne')

theorem eighth_integrand_continuous :
    ContinuousOn (fun t => log (2 - 3 * t) / (t * (1 - t)))
      (Icc alpha (1 / 3 : ℝ)) := by
  apply ContinuousOn.div
  · apply ContinuousOn.log
    · exact continuousOn_const.sub (continuousOn_const.mul continuousOn_id)
    · intro t ht
      have : 0 < 2 - 3 * t := by linarith [ht.2]
      exact this.ne'
  · exact continuousOn_id.mul (continuousOn_const.sub continuousOn_id)
  · intro t ht
    exact mul_ne_zero (classical_parameters.1.trans_le ht.1).ne' (show 1 - t ≠ 0 from (sub_pos.mpr (lt_of_le_of_lt ht.2 (by norm_num))).ne')

theorem J7_integrable :
    IntervalIntegrable (fun t => log ((1 - 2 * t) / t) / (t * (1 - t)))
      volume sigma (1 / 3) := by
  apply ContinuousOn.intervalIntegrable
  simpa only [uIcc_of_le classical_parameters.2.2.le] using seventh_integrand_continuous

theorem J8_integrable :
    IntervalIntegrable (fun t => log (2 - 3 * t) / (t * (1 - t)))
      volume alpha (1 / 3) := by
  apply ContinuousOn.intervalIntegrable
  simpa only [uIcc_of_le (classical_parameters.2.1.le.trans classical_parameters.2.2.le)] using
    eighth_integrand_continuous

theorem J7_nonneg : 0 ≤ J7 := by
  apply intervalIntegral.integral_nonneg classical_parameters.2.2.le
  intro t ht
  have ht0 : 0 < t := (classical_parameters.1.trans classical_parameters.2.1).trans_le ht.1
  have hr : 1 ≤ (1 - 2 * t) / t := (le_div_iff₀ ht0).mpr (by linarith [ht.2])
  exact div_nonneg (log_nonneg hr) (mul_nonneg ht0.le (by linarith [ht.2]))

theorem J8_nonneg : 0 ≤ J8 := by
  apply intervalIntegral.integral_nonneg
    (classical_parameters.2.1.le.trans classical_parameters.2.2.le)
  intro t ht
  have ht0 : 0 < t := classical_parameters.1.trans_le ht.1
  exact div_nonneg (log_nonneg (by linarith [ht.2] : 1 ≤ 2 - 3 * t))
    (mul_nonneg ht0.le (by linarith [ht.2]))

end Wu2008DoubleSieve.SeventhEighth

end

section

-- Source: HighBoxRecoveryProfiles

namespace HighBoxRecovery

open Finset Real Wu2008DoubleSieve

open scoped Classical

noncomputable section

theorem cutoff_lower {N d : ℕ} {δ η t : ℝ}
    (hN : 2 ≤ N) (hd : 0 < d) (hη : 0 < η) (ht : 0 < t) (htop : t ≤ 10)
    (hsize : (d : ℝ) ≤ (N : ℝ) ^ (1/2-δ-10*η)) :
    (N : ℝ)^η ≤ wuLocalCutoff N δ d t := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd
  have hbase : (N : ℝ)^(10*η) ≤ (N : ℝ)^(1/2-δ) / d := by
    apply (le_div_iff₀ hdr).mpr
    calc
      _ ≤ (N : ℝ)^(10*η) * (N : ℝ)^(1/2-δ-10*η) :=
        mul_le_mul_of_nonneg_left hsize (by positivity)
      _ = (N : ℝ)^(1/2-δ) := by rw [← rpow_add hNr]; congr 1; ring
  unfold wuLocalCutoff
  calc
    (N : ℝ)^η ≤ (N : ℝ)^((10*η)*(1/t)) := by
      apply rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ N by omega))
      rw [mul_one_div]
      apply (le_div_iff₀ ht).mpr
      nlinarith
    _ = ((N : ℝ)^(10*η))^(1/t) := rpow_mul hNr.le _ _
    _ ≤ _ := rpow_le_rpow (by positivity) hbase (by positivity)

theorem actual_profile {i N : ℕ} {δ η s t : ℝ} (W : Fin i → Finset ℕ)
    (hN : 2 ≤ N)
    (hW : ∀ j p, p ∈ W j → p.Prime)
    (hcut : ∀ d ∈ boxConvolutionSupport W, (N : ℝ)^η ≤ wuLocalCutoff N δ d t)
    {c : Omega3CofactorIndex} (hc : c ∈ omega3CofactorLabels N δ s t W) :
    0 < omega3CofactorValue c ∧ omega3CofactorValue c ≤ N ∧
    (N : ℝ)^η ≤ omega3CofactorValue c ∧
    (omega3CofactorValue c : ℝ) ≤ (N : ℝ)^(1-η) ∧
    2 ≤ (c.2.1 : ℝ) ∧
    (c.2.1 : ℝ) ≤ min ((N : ℝ)/omega3CofactorValue c) (wuLocalCutoff N δ c.1 s) ∧
    (omega3CofactorValue c : ℝ) *
      min ((N : ℝ)/omega3CofactorValue c) (wuLocalCutoff N δ c.1 s) ≤ N := by
  rcases c with ⟨d,p2,p1,n⟩
  obtain ⟨hd,h2,h1,_,hn,hsize,_⟩ := mem_omega3CofactorLabels.mp hc
  have hdpos := boxConvolutionSupport_pos (fun j p hp => (hW j p hp).pos) hd
  have hp1 := (mem_primeWindow.mp h1).1.pos
  have hp2 := (mem_primeWindow.mp h2).1.pos
  have hepos : 0 < omega3CofactorValue ⟨d,p2,p1,n⟩ :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hdpos hn) hp1) hp2
  have her : (0 : ℝ) < omega3CofactorValue ⟨d,p2,p1,n⟩ := by exact_mod_cast hepos
  have heN : omega3CofactorValue ⟨d,p2,p1,n⟩ ≤ N :=
    (Nat.le_mul_of_pos_right _ hp2).trans hsize
  have hp2e : p2 ≤ omega3CofactorValue ⟨d,p2,p1,n⟩ :=
    Nat.le_mul_of_pos_left p2 (Nat.mul_pos (Nat.mul_pos hdpos hn) hp1)
  have hp2lower := (hcut d hd).trans (mem_primeWindow.mp h2).2.2.1
  have hsizeR : (omega3CofactorValue ⟨d,p2,p1,n⟩ : ℝ)*p2 ≤ N := by exact_mod_cast hsize
  refine ⟨hepos,heN,hp2lower.trans (by exact_mod_cast hp2e),
    omega3_cofactor_power_gap (by omega) hp2lower hsize,
    by exact_mod_cast (mem_primeWindow.mp h2).1.two_le, ?_, ?_⟩
  · exact le_min ((le_div_iff₀ her).mpr (by simpa only [mul_comm] using hsizeR))
      (mem_primeWindow.mp h2).2.2.2.le
  · have hu := (le_div_iff₀ her).mp
      (min_le_left ((N : ℝ)/omega3CofactorValue ⟨d,p2,p1,n⟩) (wuLocalCutoff N δ d s))
    simpa only [mul_comm] using hu

theorem actual_fibre_weight {i k N : ℕ} {δ η s t : ℝ} (W : Fin i → Finset ℕ)
    (hik : i ≤ k) (hN : 2 ≤ N) (hη : 0 < η)
    (hW : ∀ j p, p ∈ W j → p.Prime ∧ (N : ℝ)^η ≤ p)
    (hcut : ∀ d ∈ boxConvolutionSupport W, (N : ℝ)^η ≤ wuLocalCutoff N δ d t)
    (e : ℕ) :
    (∑ c ∈ omega3LayerFibre (omega3CofactorLabels N δ s t W) e,
      (convolutionCoeff W c.1 : ℝ)) ≤ (max 1 (1/η))^(k+2) := by
  by_cases hne : (omega3LayerFibre (omega3CofactorLabels N δ s t W) e).Nonempty
  · obtain ⟨c,hc⟩ := hne
    obtain ⟨hc,he⟩ := mem_filter.mp hc
    have hg := actual_profile W hN (fun j p hp => (hW j p hp).1) hcut hc
    exact omega3_cofactor_subcarrier_weight_le W _ _ _
      (omega3_cofactor_labels_subset N δ s t W e) hik (by omega)
      (he ▸ hg.1) (he ▸ hg.2.1) hη hW hcut
  · rw [not_nonempty_iff_eq_empty.mp hne, sum_empty]
    positivity

theorem actual_prime_lower {i N : ℕ} {δ η s t : ℝ} (W : Fin i → Finset ℕ)
    (hW : ∀ j p, p ∈ W j → p.Prime ∧ (N : ℝ)^η ≤ p)
    (hcut : ∀ d ∈ boxConvolutionSupport W, (N : ℝ)^η ≤ wuLocalCutoff N δ d t)
    {c : Omega3CofactorIndex} (hc : c ∈ omega3CofactorLabels N δ s t W)
    {r : ℕ} (hr : r.Prime) (hrc : r ∣ omega3CofactorValue c) :
    (N : ℝ)^η ≤ r := by
  rcases c with ⟨d,p2,p1,n⟩
  obtain ⟨hd,h2,h1,_,_,_,hgood⟩ := mem_omega3CofactorLabels.mp hc
  exact omega3_cofactor_prime_lower (mem_primeWindow.mp h1).1 (mem_primeWindow.mp h2).1
    (fun r hr hrd => omega3_support_prime_lower W hW hd hr hrd)
    ((hcut d hd).trans (mem_primeWindow.mp h1).2.2.1)
    ((hcut d hd).trans (mem_primeWindow.mp h2).2.2.1) hgood.2.2 hr hrc

end

end HighBoxRecovery

end

section

-- Source: HighBoxRecoveryRemainders

namespace HighBoxRecovery

open Finset Real Wu2008DoubleSieve

open scoped Classical

noncomputable section

theorem R1_total_slack (k : ℕ) {δ η A : ℝ}
    (hδ : 0 < δ) (hη : 0 < η) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N →
      ∀ i : ℕ, i ≤ k → ∀ W : Fin i → Finset ℕ,
      (∀ j p, p ∈ W j → p.Prime ∧ (N : ℝ)^η ≤ p) →
      (∀ d ∈ boxConvolutionSupport W, (d : ℝ) ≤ (N : ℝ)^(1/2-δ-10*η)) →
      ∀ s t : ℝ, 2 ≤ s → s ≤ t → t ≤ 10 → ∀ Z : ℝ,
      omega3SieveR1 N (⌊(N : ℝ)^(1/2-δ)⌋₊+1) δ s t Z W ≤
        C * N / log (N : ℝ)^A := by
  let F : ℝ := (max 1 (1/η))^(k+2)
  let B : ℕ := ⌈F⌉₊
  have hF : 0 ≤ F := by dsimp [F]; positivity
  obtain ⟨C,hC,T,hT4,hT⟩ := omega3_balanced_interval_distribution A η F hA hη hF hδ
  refine ⟨((B : ℝ)+1)*C,by positivity,T,hT4,?_⟩
  intro N hN i hik W hW hsize s t hs hst ht Z
  have hN4 := hT4.trans hN
  have hcut : ∀ d ∈ boxConvolutionSupport W, (N : ℝ)^η ≤ wuLocalCutoff N δ d t := by
    intro d hd
    exact cutoff_lower (by omega)
      (boxConvolutionSupport_pos (fun j p hp => (hW j p hp).1.pos) hd)
      hη (by linarith) ht (hsize d hd)
  let L := omega3CofactorLabels N δ s t W
  have hweight : ∀ e, (∑ c ∈ omega3LayerFibre L e, (convolutionCoeff W c.1 : ℝ)) ≤ F :=
    actual_fibre_weight W hik (by omega) hη hW hcut
  have hcard : ∀ e, (omega3LayerFibre L e).card ≤ B := by
    intro e
    exact_mod_cast (omega3_cofactor_fibre_card_le_weight N δ s t W e).trans
      ((hweight e).trans (Nat.le_ceil F))
  have hgeom := fun {c : Omega3CofactorIndex} (hc : c ∈ L) =>
    actual_profile W (show 2 ≤ N by omega) (fun j p hp => (hW j p hp).1) hcut hc
  have hbound : ∀ j : ℕ,
      (∑ q ∈ omega3SieveModuli N (⌊(N : ℝ)^(1/2-δ)⌋₊+1) Z,
        (3 : ℝ)^q.primeFactors.card *
          |∑ e ∈ (omega3LayerSupport L j).filter (fun e => e.Coprime q),
            omega3LayerCoefficient W L j e * omega3ProfileError N q e
              (omega3LayerLower L j e) (omega3LayerUpper N δ s L j e)|) ≤
        C*N/log (N : ℝ)^A := by
    intro j
    apply hT N hN (omega3LayerSupport L j) (omega3LayerCoefficient W L j)
      (omega3LayerLower L j) (omega3LayerUpper N δ s L j)
    · intro e he
      have hl := omega3LayerLabel_mem he
      have hg := hgeom hl.1
      exact hl.2 ▸ ⟨hg.2.2.1,hg.2.2.2.1⟩
    · intro e _
      rw [abs_of_nonneg (omega3LayerCoefficient_nonneg W L j e)]
      exact omega3LayerCoefficient_le W L j e hF (hweight e)
    · intro e he
      have hl := omega3LayerLabel_mem he
      have hg := hgeom hl.1
      change 2 ≤ ((omega3LayerLabel L j e).2.1 : ℝ) ∧
        ((omega3LayerLabel L j e).2.1 : ℝ) ≤
          min ((N : ℝ)/e) (wuLocalCutoff N δ (omega3LayerLabel L j e).1 s) ∧
        (e : ℝ)*min ((N : ℝ)/e) (wuLocalCutoff N δ (omega3LayerLabel L j e).1 s) ≤ N
      simpa only [hl.2] using hg.2.2.2.2
  have hlog : 0 < log (N : ℝ) := log_pos (by exact_mod_cast (show 1 < N by omega))
  calc
    _ ≤ ∑ j ∈ range B, ∑ q ∈ omega3SieveModuli N (⌊(N : ℝ)^(1/2-δ)⌋₊+1) Z,
        (3 : ℝ)^q.primeFactors.card *
          |∑ e ∈ (omega3LayerSupport L j).filter (fun e => e.Coprime q),
            omega3LayerCoefficient W L j e * omega3ProfileError N q e
              (omega3LayerLower L j e) (omega3LayerUpper N δ s L j e)| :=
      omega3SieveR1_le_layers W hcard (fun c hc => (hgeom hc).1)
    _ ≤ ∑ _j ∈ range B, C*N/log (N : ℝ)^A := sum_le_sum (fun j _ => hbound j)
    _ = (B : ℝ)*(C*N/log (N : ℝ)^A) := by simp
    _ ≤ ((B : ℝ)+1)*C*N/log (N : ℝ)^A := by
      calc
        _ ≤ ((B : ℝ)+1)*(C*N/log (N : ℝ)^A) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = _ := by ring

theorem R2_total_slack (k : ℕ) {δ η : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1/2) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 4 ≤ N →
      ∀ i : ℕ, i ≤ k → ∀ W : Fin i → Finset ℕ,
      (∀ j p, p ∈ W j → p.Prime ∧ (N : ℝ)^η ≤ p) →
      (∀ d ∈ boxConvolutionSupport W, (d : ℝ) ≤ (N : ℝ)^(1/2-δ-10*η)) →
      ∀ s t : ℝ, 2 ≤ s → s ≤ t → t ≤ 10 →
      let Q := (N : ℝ)^(1/2-δ)
      omega3SieveR2 N (⌊Q⌋₊+1) δ s t (sqrt Q) W ≤
        C * (max 1 (1/η))^(k+2) * N *
          ((1+log N)*log N^4 / ((N : ℝ)^η * log 2)) := by
  obtain ⟨C,hC,hEuler⟩ := omega3_non_coprime_euler_bound
  refine ⟨C,hC,?_⟩
  intro N hN i hik W hW hsize s t hs hst ht Q
  have hcut : ∀ d ∈ boxConvolutionSupport W, (N : ℝ)^η ≤ wuLocalCutoff N δ d t := by
    intro d hd
    exact cutoff_lower (by omega)
      (boxConvolutionSupport_pos (fun j p hp => (hW j p hp).1.pos) hd)
      hη (by linarith) ht (hsize d hd)
  have hg := omega3_source_sieve_geometry (show 2 ≤ N by omega) hδ hδhi
  apply hEuler N (by omega) i δ s t (sqrt Q) ((N : ℝ)^η)
    ((max 1 (1/η))^(k+2)) W _ hg.2.2.2.1 (by positivity) (by positivity)
    (filter_subset _ _)
  · intro q hq
    have hqd := (omega3SieveModuli_properties hq).2.2.2
    have hDN := hg.2.2.2.2.2.2.1
    dsimp [Q] at hqd
    omega
  · intro c hc
    have hp := actual_profile W (show 2 ≤ N by omega) (fun j p hp => (hW j p hp).1) hcut hc
    exact ⟨hp.1,hp.2.1,fun p hprime hpc => actual_prime_lower W hW hcut hc hprime hpc⟩
  · exact actual_fibre_weight W hik (by omega) hη hW hcut

end

end HighBoxRecovery

end

section

-- Source: HighBoxRecoveryInsertionGeometry

namespace HighBoxRecovery

open Finset Real Wu2008DoubleSieve Filter

open scoped Classical Topology

noncomputable section

def highEta : ℝ := 1/1327

theorem original_rectangles_product {N : ℕ} {V : Fin 2 → ℝ} (hN : 2 ≤ N)
    (hV : ∀ j, 0 ≤ V j)
    (hrect : (V 0 ≤ (N : ℝ)^(25/206 : ℝ) ∧
        V 1 ≤ (N : ℝ)^(1/2-2*(25/206 : ℝ))) ∨
      (V 0 ≤ (N : ℝ)^(3*(100/1327 : ℝ)/2) ∧
        V 1 ≤ (N : ℝ)^(1/2-3*(100/1327 : ℝ)))) :
    (∏ j, V j) ≤ (N : ℝ)^(1/2-100*highEta) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  rw [Fin.prod_univ_two]
  rcases hrect with h | h
  · calc
      _ ≤ (N : ℝ)^(25/206 : ℝ) * (N : ℝ)^(1/2-2*(25/206 : ℝ)) :=
        mul_le_mul h.1 h.2 (hV 1) (by positivity)
      _ = (N : ℝ)^((25/206 : ℝ)+(1/2-2*(25/206 : ℝ))) := (rpow_add hNr _ _).symm
      _ ≤ _ := rpow_le_rpow_of_exponent_le hN1 (by norm_num [highEta])
  · calc
      _ ≤ (N : ℝ)^(3*(100/1327 : ℝ)/2) * (N : ℝ)^(1/2-3*(100/1327 : ℝ)) :=
        mul_le_mul h.1 h.2 (hV 1) (by positivity)
      _ = (N : ℝ)^((3*(100/1327 : ℝ)/2)+(1/2-3*(100/1327 : ℝ))) :=
        (rpow_add hNr _ _).symm
      _ ≤ _ := rpow_le_rpow_of_exponent_le hN1 (by norm_num [highEta])

theorem delta_eventually_small : ∀ᶠ N : ℕ in atTop, ∀ Δ : ℝ,
    1+log (N : ℝ)^(-4 : ℝ) ≤ Δ →
    Δ < 1+2*log (N : ℝ)^(-4 : ℝ) →
    1 ≤ Δ ∧ Δ ≤ (N : ℝ)^highEta := by
  have hpow : ∀ᶠ N : ℕ in atTop, (3 : ℝ) ≤ (N : ℝ)^highEta :=
    ((tendsto_rpow_atTop (show 0 < highEta by norm_num [highEta])).comp
      tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 3)
  have hlog : ∀ᶠ N : ℕ in atTop, 1 ≤ log (N : ℝ) :=
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 1)
  filter_upwards [hpow,hlog] with N hp hl
  intro Δ hlo hhi
  have hn : 0 ≤ log (N : ℝ)^(-4 : ℝ) := rpow_nonneg (by linarith) _
  have hle : log (N : ℝ)^(-4 : ℝ) ≤ 1 := rpow_le_one_of_one_le_of_nonpos hl (by norm_num)
  constructor <;> linarith

theorem occupied_insertion_product {N : ℕ} {δ D U Δ d p : ℝ}
    (hN : 2 ≤ N) (hδhi : δ ≤ 50*highEta)
    (hD : 0 < D) (hU : 0 ≤ U) (hΔ : 1 ≤ Δ) (hΔhi : Δ ≤ (N : ℝ)^highEta)

    (hbase : D ≤ (N : ℝ)^(1/2-100*highEta))
    (hlabel : D ≤ Δ^2*d) (hinsert : d*p^2 ≤ (N : ℝ)^(1/2-δ))
    (hbox : U ≤ Δ*p) :
    D*U ≤ (N : ℝ)^(1/2-δ-10*highEta) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hQ : 0 ≤ (N : ℝ)^(1/2-δ) := by positivity
  have hΔ0 : 0 ≤ Δ := by linarith
  have hU2 : U^2 ≤ Δ^2*p^2 := by nlinarith
  have hstep : D*U^2 ≤ Δ^4*(N : ℝ)^(1/2-δ) := by
    calc
      _ ≤ D*(Δ^2*p^2) := mul_le_mul_of_nonneg_left hU2 hD.le
      _ ≤ (Δ^2*d)*(Δ^2*p^2) := mul_le_mul_of_nonneg_right hlabel (by positivity)
      _ = Δ^4*(d*p^2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hinsert (by positivity)
  have hsquare : (D*U)^2 ≤ D*Δ^4*(N : ℝ)^(1/2-δ) := by nlinarith
  have hΔ4 : Δ^4 ≤ (N : ℝ)^(4*highEta) := by
    calc
      _ ≤ ((N : ℝ)^highEta)^4 := pow_le_pow_left₀ hΔ0 hΔhi 4
      _ = (N : ℝ)^(4*highEta) := by rw [← rpow_natCast, ← rpow_mul hNr.le]; congr 1; ring
  have hbound : D*Δ^4*(N : ℝ)^(1/2-δ) ≤
      (N : ℝ)^((1/2-δ-10*highEta)*2) := by
    calc
      _ ≤ ((N : ℝ)^(1/2-100*highEta)*(N : ℝ)^(4*highEta)) * (N : ℝ)^(1/2-δ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul hbase hΔ4 (by positivity) (by positivity)) hQ
      _ = (N : ℝ)^((1/2-100*highEta)+4*highEta+(1/2-δ)) := by
        rw [← rpow_add hNr, ← rpow_add hNr]
      _ ≤ _ := rpow_le_rpow_of_exponent_le hN1 (by
        have hηpos : 0 < highEta := by norm_num [highEta]
        linarith)
  have heq : ((N : ℝ)^(1/2-δ-10*highEta))^2 =
      (N : ℝ)^((1/2-δ-10*highEta)*2) := by rw [← rpow_two, ← rpow_mul hNr.le]
  have hout := hsquare.trans hbound
  rw [← heq] at hout
  have ht : 0 ≤ (N : ℝ)^(1/2-δ-10*highEta) := by positivity
  nlinarith

theorem inserted_prime_square {N d p : ℕ} {δ s : ℝ} (hd : 0 < d)
    (hR : 1 ≤ (N : ℝ)^(1/2-δ)/d) (hs : 2 ≤ s)
    (hp : (p : ℝ) ≤ wuLocalCutoff N δ d s) :
    (d : ℝ)*(p : ℝ)^2 ≤ (N : ℝ)^(1/2-δ) := by
  have hR0 : 0 ≤ (N : ℝ)^(1/2-δ)/d := by positivity
  have hcap : (p : ℝ) ≤ ((N : ℝ)^(1/2-δ)/d)^(1/2 : ℝ) := by
    apply hp.trans
    apply rpow_le_rpow_of_exponent_le hR
    exact one_div_le_one_div_of_le (show (0 : ℝ) < 2 by norm_num) hs
  have hsquare : (p : ℝ)^2 ≤ (N : ℝ)^(1/2-δ)/d := by
    have heq : (((N : ℝ)^(1/2-δ)/d)^(1/2 : ℝ))^2 = (N : ℝ)^(1/2-δ)/d := by
      rw [← rpow_two, ← rpow_mul hR0]; norm_num
    have hnonneg := rpow_nonneg hR0 (1/2 : ℝ)
    nlinarith [show (0 : ℝ) ≤ p from Nat.cast_nonneg p]
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd
  have h := (le_div_iff₀ hdr).mp hsquare
  simpa only [mul_comm] using h

end

end HighBoxRecovery

end

section

-- Source: HighBoxRecoveryActualBoxes

namespace HighBoxRecovery

open Finset Real Wu2008DoubleSieve

open scoped Classical

noncomputable section

def OriginalRectangles (N : ℕ) (V : Fin 2 → ℝ) : Prop :=
  (V 0 ≤ (N : ℝ)^(25/206 : ℝ) ∧ V 1 ≤ (N : ℝ)^(1/2-2*(25/206 : ℝ))) ∨
  (V 0 ≤ (N : ℝ)^(3*(100/1327 : ℝ)/2) ∧ V 1 ≤ (N : ℝ)^(1/2-3*(100/1327 : ℝ)))

def ActualInsertion (N : ℕ) (δ Δ U : ℝ) (V : Fin 2 → ℝ) : Prop :=
  ∃ (v : Fin 2 → ℕ) (p : ℕ) (a b : ℝ),
    (∀ j, v j ∈ convolutionWuWindows N Δ V j) ∧
    2 ≤ a ∧ a ≤ b ∧ b ≤ 10 ∧
    p ∈ primeWindow N (wuLocalCutoff N δ (∏ j, v j) b)
      (wuLocalCutoff N δ (∏ j, v j) a) ∧
    p ∈ primeWindow N (U/Δ) U

theorem window_prime_lower {N p : ℕ} {Δ U : ℝ}
    (hN : 2 ≤ N) (hΔ : 1 ≤ Δ) (hΔhi : Δ ≤ (N : ℝ)^highEta)
    (hU : (N : ℝ)^(2*highEta) ≤ U) (hp : p ∈ primeWindow N (U/Δ) U) :
    p.Prime ∧ (N : ℝ)^highEta ≤ p := by
  refine ⟨(mem_primeWindow.mp hp).1, ?_⟩
  apply le_trans _ (mem_primeWindow.mp hp).2.2.1
  apply (le_div_iff₀ (show 0 < Δ by linarith)).mpr
  have hNr : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  calc
    _ ≤ (N : ℝ)^highEta * (N : ℝ)^highEta := mul_le_mul_of_nonneg_left hΔhi (by positivity)
    _ = (N : ℝ)^(2*highEta) := by rw [← rpow_add hNr]; congr 1; ring
    _ ≤ U := hU

theorem original_box_geometry {N : ℕ} {δ Δ : ℝ} {V : Fin 2 → ℝ}
    (hN : 2 ≤ N) (hδhi : δ ≤ 50*highEta)
    (hΔ : 1 ≤ Δ) (hΔhi : Δ ≤ (N : ℝ)^highEta)
    (hV : ∀ j, (N : ℝ)^(100/1327 : ℝ) ≤ V j) (hrect : OriginalRectangles N V) :
    (∀ j p, p ∈ convolutionWuWindows N Δ V j → p.Prime ∧ (N : ℝ)^highEta ≤ p) ∧
    (∀ d ∈ boxConvolutionSupport (convolutionWuWindows N Δ V),
      (d : ℝ) ≤ (N : ℝ)^(1/2-δ-10*highEta)) := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hV0 : ∀ j, 0 ≤ V j := fun j => (rpow_nonneg (Nat.cast_nonneg N) _).trans (hV j)
  have hbase := original_rectangles_product hN hV0 hrect
  refine ⟨?_, ?_⟩
  · intro j p hp
    apply window_prime_lower hN hΔ hΔhi _ hp
    exact (rpow_le_rpow_of_exponent_le hN1 (by norm_num [highEta])).trans (hV j)
  · intro d hd
    apply (boxConvolutionSupport_le_product
      (fun j p hp => (mem_convolutionWuWindows.mp hp).2.2.2.le) hd).trans
    apply hbase.trans
    exact rpow_le_rpow_of_exponent_le hN1 (by
      have hηpos : 0 < highEta := by norm_num [highEta]
      linarith)

theorem inserted_box_geometry {N : ℕ} {δ Δ U : ℝ} {V : Fin 2 → ℝ}
    (hN : 2 ≤ N) (hδhi : δ ≤ 50*highEta)
    (hΔ : 1 ≤ Δ) (hΔhi : Δ ≤ (N : ℝ)^highEta)
    (hV : ∀ j, (N : ℝ)^(100/1327 : ℝ) ≤ V j) (hrect : OriginalRectangles N V)
    (hw : ActualInsertion N δ Δ U V) :
    (∀ j p, p ∈ convolutionWuWindows N Δ (Fin.cons U V) j →
      p.Prime ∧ (N : ℝ)^highEta ≤ p) ∧
    (∀ d ∈ boxConvolutionSupport (convolutionWuWindows N Δ (Fin.cons U V)),
      (d : ℝ) ≤ (N : ℝ)^(1/2-δ-10*highEta)) := by
  obtain ⟨v,p,a,b,hv,ha,hab,hb,hp,hpU⟩ := hw
  let d : ℕ := ∏ j, v j
  let D : ℝ := ∏ j, V j
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hNr : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hηpos : 0 < highEta := by norm_num [highEta]
  have hΔpos : 0 < Δ := by linarith
  have hVpos : ∀ j, 0 < V j := fun j => (rpow_pos_of_pos hNr _).trans_le (hV j)
  have hDpos : 0 < D := prod_pos (fun j _ => hVpos j)
  have hdpos : 0 < d := prod_pos (fun j _ => (mem_convolutionWuWindows.mp (hv j)).1.pos)
  have hdr : (0 : ℝ) < d := by exact_mod_cast hdpos
  have hdD : (d : ℝ) ≤ D := by
    dsimp [d,D]
    push_cast
    exact prod_le_prod₀ (fun j _ => Nat.cast_nonneg _) (fun j _ => (mem_convolutionWuWindows.mp (hv j)).2.2.2.le)
  have hbase : D ≤ (N : ℝ)^(1/2-100*highEta) :=
    original_rectangles_product hN (fun j => (hVpos j).le) hrect
  have hdsize : (d : ℝ) ≤ (N : ℝ)^(1/2-δ-10*(5*highEta)) :=
    hdD.trans (hbase.trans (rpow_le_rpow_of_exponent_le hN1 (by linarith)))
  have hcut := cutoff_lower hN hdpos (show 0 < 5*highEta by positivity)
    (show 0 < b by linarith) hb hdsize
  have hpLow : (N : ℝ)^(5*highEta) ≤ p := hcut.trans (mem_primeWindow.mp hp).2.2.1
  have hULow : (N : ℝ)^(2*highEta) ≤ U :=
    (rpow_le_rpow_of_exponent_le hN1 (by linarith)).trans
      (hpLow.trans (mem_primeWindow.mp hpU).2.2.2.le)
  have hR : 1 ≤ (N : ℝ)^(1/2-δ)/d := by
    apply (le_div_iff₀ hdr).mpr
    simp only [one_mul]
    exact hdD.trans (hbase.trans (rpow_le_rpow_of_exponent_le hN1 (by linarith)))
  have hInsert := inserted_prime_square hdpos hR ha (mem_primeWindow.mp hp).2.2.2.le
  have hlabel : D ≤ Δ^2*d := by
    have hvBound : ∀ j, V j ≤ Δ*(v j : ℝ) := by
      intro j
      have h := (div_le_iff₀ hΔpos).mp (mem_convolutionWuWindows.mp (hv j)).2.2.1
      simpa only [mul_comm] using h
    have hm := mul_le_mul (hvBound 0) (hvBound 1) (hVpos 1).le
      (mul_nonneg hΔpos.le (Nat.cast_nonneg (v 0)))
    dsimp [D,d]
    simp only [Fin.prod_univ_two, Nat.cast_mul]
    nlinarith
  have hUbox : U ≤ Δ*(p : ℝ) := by
    have h := (div_le_iff₀ hΔpos).mp (mem_primeWindow.mp hpU).2.2.1
    simpa only [mul_comm] using h
  have hprod := occupied_insertion_product hN hδhi hDpos
    ((rpow_nonneg hNr.le _).trans hULow) hΔ hΔhi hbase hlabel hInsert hUbox
  have hnewprod : (∏ j, Fin.cons U V j) ≤ (N : ℝ)^(1/2-δ-10*highEta) := by
    simpa only [D, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, mul_comm] using hprod
  refine ⟨?_, ?_⟩
  · intro j q hq
    apply window_prime_lower hN hΔ hΔhi _ hq
    refine Fin.cases hULow (fun j => ?_) j
    exact (rpow_le_rpow_of_exponent_le hN1 (by norm_num [highEta])).trans (hV j)
  · intro e he
    exact (boxConvolutionSupport_le_product
      (fun j q hq => (mem_convolutionWuWindows.mp hq).2.2.2.le) he).trans hnewprod

end

end HighBoxRecovery

end

section

-- Source: HighBoxRecoveryRelative

namespace HighBoxRecovery

open Finset Real Wu2008DoubleSieve Filter

open scoped Classical Topology

open MathlibNt.SieveTheory.SingularSeries

noncomputable section

theorem theta_from_actual_support {i N : ℕ} {δ η : ℝ} (W : Fin i → Finset ℕ)
    (hN : 4 ≤ N) (hδ : 0 ≤ δ) (hη : 0 < η)
    (hW : ∀ j p, p ∈ W j → p.Prime)
    (hsize : ∀ d ∈ boxConvolutionSupport W, (d : ℝ) ≤ (N : ℝ)^(1/2-δ-10*η)) :
    2*liuUniversalProduct*N/log N^2 * boxConvolutionReciprocalMass W ≤
      boxTheta N ((N : ℝ)^(1/2-δ)) W := by
  apply boxTheta_lower_of_support W hN
  · intro d hd
    exact boxConvolutionSupport_pos (fun j p hp => (hW j p hp).pos) hd
  · intro d hd
    have hdpos := boxConvolutionSupport_pos (fun j p hp => (hW j p hp).pos) hd
    have hdr : (0 : ℝ) < d := by exact_mod_cast hdpos
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hdpos
    have hN1 : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
    have hdQ : (d : ℝ) < (N : ℝ)^(1/2-δ) :=
      (hsize d hd).trans_lt (rpow_lt_rpow_of_exponent_lt hN1 (by linarith))
    refine ⟨(one_lt_div hdr).mpr hdQ, ?_⟩
    apply (div_le_self (by positivity) hd1).trans
    simpa only [rpow_one] using rpow_le_rpow_of_exponent_le hN1.le
      (show (1/2 : ℝ)-δ ≤ 1 by linarith)

theorem remainders_relative {δ η ε : ℝ}
    (hδ : 0 < δ) (hδhalf : δ < 1/2) (hη : 0 < η) (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → ∀ i : ℕ, i ≤ 3 → ∀ Δ : ℝ,
      1+log (N : ℝ)^(-4 : ℝ) ≤ Δ → Δ < 1+2*log (N : ℝ)^(-4 : ℝ) →
      ∀ V : Fin i → ℝ, (∀ j, (N : ℝ)^η ≤ V j) → (∀ j, V j ≤ N) →
      (∀ j p, p ∈ convolutionWuWindows N Δ V j → p.Prime ∧ (N : ℝ)^η ≤ p) →
      (∀ d ∈ boxConvolutionSupport (convolutionWuWindows N Δ V),
        (d : ℝ) ≤ (N : ℝ)^(1/2-δ-10*η)) →
      ∀ s t : ℝ, 2 ≤ s → s ≤ t → t ≤ 10 →
      let W := convolutionWuWindows N Δ V
      let Q := (N : ℝ)^(1/2-δ)
      omega3SieveR1 N (⌊Q⌋₊+1) δ s t (sqrt Q) W +
        omega3SieveR2 N (⌊Q⌋₊+1) δ s t (sqrt Q) W ≤ ε*boxTheta N Q W := by
  obtain ⟨C,hC,T1,hT14,hR1⟩ := R1_total_slack 3 hδ hη (show (0 : ℝ) < 18 by norm_num)
  obtain ⟨K,hK,hR2⟩ := R2_total_slack 3 hδ hδhalf hη
  obtain ⟨T2,hmass⟩ := wu_boxConvolution_mass_bounds 3 hη
  let c : ℝ := 2*liuUniversalProduct*(1/12 : ℝ)^3
  let F : ℝ := (max 1 (1/η))^(3+2)
  let P : ℝ := 2*K*F/log 2
  have hc : 0 < c := by dsimp [c]; have := liuUniversalProduct_pos; positivity
  have hF : 0 < F := by dsimp [F]; positivity
  have hP : 0 < P := by dsimp [P]; positivity
  have he : 0 < ε/2*c := by positivity
  have hlogTop : Tendsto (fun N : ℕ => log (N : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨T3,hlogBudget⟩ := eventually_atTop.mp
    (hlogTop.eventually (eventually_ge_atTop (max 1 (C/(ε/2*c)))))
  obtain ⟨T4,hpowBudget⟩ := eventually_atTop.mp
    (box_eventually_log_power_budget 22 (show 0 < P/(ε/2*c) by positivity) hη)
  refine ⟨max T1 (max T2 (max T3 T4)),hT14.trans (le_max_left _ _),?_⟩
  intro N hN i hi Δ hlo hhi V hV hVN hW hsize s t hs hst ht W Q
  have hN1 := (le_max_left T1 _).trans hN
  have hN2 := (le_max_left T2 _).trans ((le_max_right T1 _).trans hN)
  have hN3 := (le_max_left T3 _).trans ((le_max_right T2 _).trans ((le_max_right T1 _).trans hN))
  have hN4 := (le_max_right T3 _).trans ((le_max_right T2 _).trans ((le_max_right T1 _).trans hN))
  have hNfour := hT14.trans hN1
  have hlog1 : 1 ≤ log (N : ℝ) := (le_max_left _ _).trans (hlogBudget N hN3)
  have hlog : 0 < log (N : ℝ) := by linarith
  have htheta : c*N/log N^17 ≤ boxTheta N Q W := by
    have hm := (hmass N hN2 i hi Δ hlo hhi V hV hVN).1
    have hprod := mul_le_mul_of_nonneg_left hm
      (show 0 ≤ 2*liuUniversalProduct*N/log N^2 by have := liuUniversalProduct_pos; positivity)
    have ht' := theta_from_actual_support W hNfour hδ.le hη (fun j p hp => (hW j p hp).1) hsize
    calc
      _ = 2*liuUniversalProduct*N/log N^2 * ((1/12 : ℝ)^3/log N^(5*3)) := by dsimp [c]; ring
      _ ≤ _ := hprod.trans ht'
  have hb1 : omega3SieveR1 N (⌊Q⌋₊+1) δ s t (sqrt Q) W ≤ ε/2*boxTheta N Q W := by
    have hr := hR1 N hN1 i hi W hW hsize s t hs hst ht (sqrt Q)
    have hbudget : C/log N ≤ ε/2*c := by
      apply (div_le_iff₀ hlog).mpr
      have hb := (div_le_iff₀ he).mp ((le_max_right _ _).trans (hlogBudget N hN3))
      nlinarith
    calc
      _ ≤ C*N/log (N : ℝ)^(18 : ℝ) := hr
      _ = (C/log N)*((N : ℝ)/log N^17) := by norm_num; ring
      _ ≤ (ε/2*c)*((N : ℝ)/log N^17) := mul_le_mul_of_nonneg_right hbudget (by positivity)
      _ = ε/2*(c*N/log N^17) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left htheta (by positivity)
  have hb2 : omega3SieveR2 N (⌊Q⌋₊+1) δ s t (sqrt Q) W ≤ ε/2*boxTheta N Q W := by
    have hr := hR2 N hNfour i hi W hW hsize s t hs hst ht
    calc
      _ ≤ K*F*N*((1+log N)*log N^4/((N : ℝ)^η*log 2)) := hr
      _ ≤ K*F*N*((2*log N)*log N^4/((N : ℝ)^η*log 2)) := by gcongr; linarith
      _ = P*N*log N^5/(N : ℝ)^η := by dsimp [P]; ring
      _ ≤ P*N*log N^5/((P/(ε/2*c))*log N^22) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (hpowBudget N hN4)
      _ = ε/2*(c*N/log N^17) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left htheta (by positivity)
  linarith

end

end HighBoxRecovery

end

section

-- Source: HighThetaEndpoints

namespace HighTheta

open Finset Real Wu2008DoubleSieve HighBoxRecovery

open scoped Classical

noncomputable section

theorem original_endpoints {N : ℕ} {V : Fin 2 → ℝ} (hN : 2 ≤ N)
    (hV : ∀ j, (N : ℝ)^(100/1327 : ℝ) ≤ V j) (hrect : OriginalRectangles N V) :
    (∀ j, (N : ℝ)^highEta ≤ V j) ∧ (∀ j, V j ≤ N) := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  refine ⟨fun j => (rpow_le_rpow_of_exponent_le hN1 (by norm_num [highEta])).trans (hV j), ?_⟩
  have hpow : ∀ a : ℝ, a ≤ 1 → (N : ℝ)^a ≤ N := by
    intro a ha
    simpa only [rpow_one] using rpow_le_rpow_of_exponent_le hN1 ha
  rcases hrect with h | h
  · intro j
    refine Fin.cases (h.1.trans (hpow _ (by norm_num))) (fun j => ?_) j
    have hj : j = 0 := Fin.eq_zero j
    subst j
    exact h.2.trans (hpow _ (by norm_num))
  · intro j
    refine Fin.cases (h.1.trans (hpow _ (by norm_num))) (fun j => ?_) j
    have hj : j = 0 := Fin.eq_zero j
    subst j
    exact h.2.trans (hpow _ (by norm_num))

theorem inserted_endpoint {N : ℕ} {δ Δ U : ℝ} {V : Fin 2 → ℝ}
    (hN : 2 ≤ N) (hδ : 0 ≤ δ) (hδhi : δ ≤ 50*highEta)
    (hΔ : 1 ≤ Δ) (hΔhi : Δ ≤ (N : ℝ)^highEta)
    (hV : ∀ j, (N : ℝ)^(100/1327 : ℝ) ≤ V j) (hrect : OriginalRectangles N V)
    (hw : ActualInsertion N δ Δ U V) : (N : ℝ)^highEta ≤ U ∧ U ≤ N := by
  obtain ⟨v,p,a,b,hv,ha,hab,hb,hp,hpU⟩ := hw
  let d : ℕ := ∏ j, v j
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hNr : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hη : 0 < highEta := by norm_num [highEta]
  have hΔpos : 0 < Δ := by linarith
  have hdpos : 0 < d := prod_pos (fun j _ => (mem_convolutionWuWindows.mp (hv j)).1.pos)
  have hdr : (0 : ℝ) < d := by exact_mod_cast hdpos
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hdpos
  have hdD : (d : ℝ) ≤ ∏ j, V j := by
    dsimp [d]
    push_cast
    exact prod_le_prod₀ (fun j _ => Nat.cast_nonneg _) (fun j _ => (mem_convolutionWuWindows.mp (hv j)).2.2.2.le)
  have hbase := original_rectangles_product hN
    (fun j => (rpow_nonneg (Nat.cast_nonneg N) _).trans (hV j)) hrect
  have hdsize : (d : ℝ) ≤ (N : ℝ)^(1/2-δ-10*(5*highEta)) :=
    hdD.trans (hbase.trans (rpow_le_rpow_of_exponent_le hN1 (by linarith)))
  have hcut := cutoff_lower hN hdpos (show 0 < 5*highEta by positivity)
    (show 0 < b by linarith) hb hdsize
  have hpLow : (N : ℝ)^(5*highEta) ≤ p := hcut.trans (mem_primeWindow.mp hp).2.2.1
  refine ⟨(rpow_le_rpow_of_exponent_le hN1 (by linarith)).trans
    (hpLow.trans (mem_primeWindow.mp hpU).2.2.2.le), ?_⟩
  have hR : 1 ≤ (N : ℝ)^(1/2-δ)/d := by
    apply (le_div_iff₀ hdr).mpr
    simp only [one_mul]
    exact hdD.trans (hbase.trans (rpow_le_rpow_of_exponent_le hN1 (by linarith)))
  have hsquare := inserted_prime_square hdpos hR ha (mem_primeWindow.mp hp).2.2.2.le
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (mem_primeWindow.mp hp).1.one_le
  have hpQ : (p : ℝ) ≤ (N : ℝ)^(1/2-δ) := by
    have hsq : (p : ℝ)^2 ≤ (d : ℝ)*(p : ℝ)^2 := le_mul_of_one_le_left (sq_nonneg _) hd1
    nlinarith
  have hUbox : U ≤ Δ*(p : ℝ) := by
    have h := (div_le_iff₀ hΔpos).mp (mem_primeWindow.mp hpU).2.2.1
    simpa only [mul_comm] using h
  calc
    U ≤ Δ*(p : ℝ) := hUbox
    _ ≤ (N : ℝ)^highEta * (N : ℝ)^(1/2-δ) :=
      mul_le_mul hΔhi hpQ (Nat.cast_nonneg _) (by positivity)
    _ = (N : ℝ)^(highEta+(1/2-δ)) := (rpow_add hNr _ _).symm
    _ ≤ N := by
      simpa only [rpow_one] using rpow_le_rpow_of_exponent_le hN1
        (show highEta+(1/2-δ) ≤ 1 by norm_num [highEta] at *; linarith)

theorem inserted_endpoints {N : ℕ} {δ Δ U : ℝ} {V : Fin 2 → ℝ}
    (hN : 2 ≤ N) (hδ : 0 ≤ δ) (hδhi : δ ≤ 50*highEta)
    (hΔ : 1 ≤ Δ) (hΔhi : Δ ≤ (N : ℝ)^highEta)
    (hV : ∀ j, (N : ℝ)^(100/1327 : ℝ) ≤ V j) (hrect : OriginalRectangles N V)
    (hw : ActualInsertion N δ Δ U V) :
    (∀ j : Fin 3, (N : ℝ)^highEta ≤ (Fin.cons U V : Fin 3 → ℝ) j) ∧
      (∀ j : Fin 3, (Fin.cons U V : Fin 3 → ℝ) j ≤ (N : ℝ)) := by
  have ho := original_endpoints hN hV hrect
  have hu := inserted_endpoint hN hδ hδhi hΔ hΔhi hV hrect hw
  exact ⟨fun j => Fin.cases hu.1 ho.1 j, fun j => Fin.cases hu.2 ho.2 j⟩

end

end HighTheta

end

section

-- Source: HighThetaJoint

namespace HighTheta

open Finset Real Wu2008DoubleSieve HighBoxRecovery Filter

open scoped Classical Topology

noncomputable section

def RelativeRemainders {i : ℕ} (N : ℕ) (δ ε s t : ℝ) (W : Fin i → Finset ℕ) : Prop :=
  let Q := (N : ℝ)^(1/2-δ)
  omega3SieveR1 N (⌊Q⌋₊+1) δ s t (sqrt Q) W +
    omega3SieveR2 N (⌊Q⌋₊+1) δ s t (sqrt Q) W ≤ ε*boxTheta N Q W

theorem original_and_inserted_relative {δ ε : ℝ}
    (hδ : 0 < δ) (hδhi : δ ≤ 50*highEta) (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → ∀ Δ : ℝ,
      1+log (N : ℝ)^(-4 : ℝ) ≤ Δ → Δ < 1+2*log (N : ℝ)^(-4 : ℝ) →
      ∀ V : Fin 2 → ℝ, (∀ j, (N : ℝ)^(100/1327 : ℝ) ≤ V j) → OriginalRectangles N V →
      ∀ s t : ℝ, 2 ≤ s → s ≤ t → t ≤ 10 →
        RelativeRemainders N δ ε s t (convolutionWuWindows N Δ V) ∧
        ∀ U : ℝ, ActualInsertion N δ Δ U V →
          RelativeRemainders N δ ε s t (convolutionWuWindows N Δ (Fin.cons U V)) := by
  have hη : 0 < highEta := by norm_num [highEta]
  have hδhalf : δ < 1/2 := lt_of_le_of_lt hδhi (by norm_num [highEta])
  obtain ⟨T1,hT14,hpay⟩ := remainders_relative hδ hδhalf hη hε
  obtain ⟨T2,hsmall⟩ := eventually_atTop.mp delta_eventually_small
  refine ⟨max T1 T2,hT14.trans (le_max_left _ _),?_⟩
  intro N hN Δ hlo hhi V hV hrect s t hs hst ht
  have hN1 := (le_max_left T1 T2).trans hN
  have hN2 := (le_max_right T1 T2).trans hN
  have hN4 := hT14.trans hN1
  obtain ⟨hΔ,hΔhi⟩ := hsmall N hN2 Δ hlo hhi
  have he := original_endpoints (show 2 ≤ N by omega) hV hrect
  have hg := original_box_geometry (show 2 ≤ N by omega) hδhi hΔ hΔhi hV hrect
  refine ⟨hpay N hN1 2 (by norm_num) Δ hlo hhi V he.1 he.2 hg.1 hg.2 s t hs hst ht, ?_⟩
  intro U hw
  have hie := inserted_endpoints (show 2 ≤ N by omega) hδ.le hδhi hΔ hΔhi hV hrect hw
  have hig := inserted_box_geometry (show 2 ≤ N by omega) hδhi hΔ hΔhi hV hrect hw
  exact hpay N hN1 3 le_rfl Δ hlo hhi (Fin.cons U V) hie.1 hie.2 hig.1 hig.2 s t hs hst ht

end

end HighTheta

end

section

-- Source: HighThetaPhiEndpoint

namespace HighTheta

open Finset Real Wu2008DoubleSieve HighBoxRecovery Filter

open scoped Classical Topology

open MathlibNt.SieveTheory.SingularSeries

noncomputable section

theorem phi_endpoint_from_support {δ η ε : ℝ}
    (hδ : 0 ≤ δ) (hη : 0 < η) (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      ∀ (i : ℕ) (W : Fin i → Finset ℕ),
      (∀ j p, p ∈ W j → p.Prime) →
      (∀ d ∈ boxConvolutionSupport W, (d : ℝ) ≤ (N : ℝ)^(1/2-δ-10*η)) →
      ∀ s : ℝ, 1 ≤ s → s ≤ 10 →
        0 ≤ wuBoxPhi N δ W s - wuBoxPhiLE N δ W s ∧
        wuBoxPhi N δ W s - wuBoxPhiLE N δ W s ≤
          ε*boxTheta N ((N : ℝ)^(1/2-δ)) W := by
  let c : ℝ := 2*liuUniversalProduct
  have hc : 0 < c := by dsimp [c]; have := liuUniversalProduct_pos; positivity
  obtain ⟨T1,hbudget⟩ := eventually_atTop.mp
    (box_eventually_log_power_budget 2 (show 0 < 1/(ε*c) by positivity) hη)
  refine ⟨max 4 T1,le_max_left _ _,?_⟩
  intro N hN he i W hW hsize s hs ht
  have hN4 : 4 ≤ N := (le_max_left _ _).trans hN
  have hN1 : T1 ≤ N := (le_max_right _ _).trans hN
  have hNr : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hlog : 0 < log (N : ℝ) := log_pos (by exact_mod_cast (show 1 < N by omega))
  have hd : ∀ d ∈ boxConvolutionSupport W, 0 < d :=
    fun d hd => boxConvolutionSupport_pos (fun j p hp => (hW j p hp).pos) hd
  have hcut : ∀ d ∈ boxConvolutionSupport W, (N : ℝ)^η ≤ wuLocalCutoff N δ d s :=
    fun d hd' => cutoff_lower (show 2 ≤ N by omega) (hd d hd') hη
    (show 0 < s by linarith) ht (hsize d hd')
  have hfinite := wuBoxPhi_endpoint_le_mass W hN4 he
    (rpow_pos_of_pos hNr η) hd hcut
  have htheta := theta_from_actual_support W hN4 hδ hη hW hsize
  have hM : 0 ≤ boxConvolutionReciprocalMass W := by
    unfold boxConvolutionReciprocalMass
    exact sum_nonneg (fun d _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  refine ⟨sub_nonneg.mpr (wuBoxPhiLE_le_strict N δ W s), ?_⟩
  calc
    _ ≤ (N : ℝ)/(N : ℝ)^η*boxConvolutionReciprocalMass W := hfinite
    _ ≤ (N : ℝ)/((1/(ε*c))*log N^2)*boxConvolutionReciprocalMass W :=
      mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_left hNr.le (by positivity) (hbudget N hN1)) hM
    _ = ε*(c*N/log N^2*boxConvolutionReciprocalMass W) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left htheta hε.le

def PhiEndpointPaid {i : ℕ} (N : ℕ) (δ ε s : ℝ) (W : Fin i → Finset ℕ) : Prop :=
  0 ≤ wuBoxPhi N δ W s - wuBoxPhiLE N δ W s ∧
    wuBoxPhi N δ W s - wuBoxPhiLE N δ W s ≤ ε*boxTheta N ((N : ℝ)^(1/2-δ)) W

theorem original_and_inserted_phi_endpoint {δ ε : ℝ}
    (hδ : 0 < δ) (hδhi : δ ≤ 50*highEta) (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N → ∀ Δ : ℝ,
      1+log (N : ℝ)^(-4 : ℝ) ≤ Δ → Δ < 1+2*log (N : ℝ)^(-4 : ℝ) →
      ∀ V : Fin 2 → ℝ, (∀ j, (N : ℝ)^(100/1327 : ℝ) ≤ V j) → OriginalRectangles N V →
      ∀ s : ℝ, 1 ≤ s → s ≤ 10 →
        PhiEndpointPaid N δ ε s (convolutionWuWindows N Δ V) ∧
        ∀ U : ℝ, ActualInsertion N δ Δ U V →
          PhiEndpointPaid N δ ε s (convolutionWuWindows N Δ (Fin.cons U V)) := by
  obtain ⟨T1,hT14,hpay⟩ := phi_endpoint_from_support hδ.le
    (show 0 < highEta by norm_num [highEta]) hε
  obtain ⟨T2,hsmall⟩ := eventually_atTop.mp delta_eventually_small
  refine ⟨max T1 T2,hT14.trans (le_max_left _ _),?_⟩
  intro N hN he Δ hlo hhi V hV hrect s hs ht
  have hN1 := (le_max_left T1 T2).trans hN
  have hN2 := (le_max_right T1 T2).trans hN
  have hN4 := hT14.trans hN1
  obtain ⟨hΔ,hΔhi⟩ := hsmall N hN2 Δ hlo hhi
  have hg := original_box_geometry (show 2 ≤ N by omega) hδhi hΔ hΔhi hV hrect
  refine ⟨hpay N hN1 he 2 _ (fun j p hp => (hg.1 j p hp).1) hg.2 s hs ht, ?_⟩
  intro U hw
  have hig := inserted_box_geometry (show 2 ≤ N by omega) hδhi hΔ hΔhi hV hrect hw
  exact hpay N hN1 he 3 _ (fun j p hp => (hig.1 j p hp).1) hig.2 s hs ht

end

end HighTheta

end

section

-- Source: HighThetaLowerSource

namespace HighTheta

open Finset Real Wu2008DoubleSieve HighBoxRecovery Filter

open scoped Classical Topology

noncomputable section

theorem lower_on_actual_support {i N : ℕ} {δ η s : ℝ} (W : Fin i → Finset ℕ)
    (hN : 2 ≤ N) (hη : 0 < η)
    (hW : ∀ j p, p ∈ W j → p.Prime)
    (hsize : ∀ d ∈ boxConvolutionSupport W, (d : ℝ) ≤ (N : ℝ)^(1/2-δ-10*η))
    (hs : 1 ≤ s) :
    convolutionRosserMain N W false (wuVariableRosserLevel N δ) (fun d => wuLocalCutoff N δ d s) -
      convolutionAPError N (convolutionModulusCutoff N δ) W ≤ wuBoxPhi N δ W s := by
  apply convolution_lower_sieve_with_AP_error W (wuVariableRosserLevel N δ) (fun d => wuLocalCutoff N δ d s)
  intro d hd
  have hd0 := boxConvolutionSupport_pos (fun j p hp => (hW j p hp).pos) hd
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd0
  have hN1 : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hdQ : (d : ℝ) < (N : ℝ)^(1/2-δ) :=
    (hsize d hd).trans_lt (rpow_lt_rpow_of_exponent_lt hN1 (by linarith))
  have hq : 1 < (N : ℝ)^(1/2-δ)/d := (one_lt_div hdr).mpr hdQ
  have hg := variableRosser_geometry hq hs
  exact ⟨hg.2.1,(wuVariableRosserLevel_eq_combined N d δ).le⟩

def LowerSourcePaid {i : ℕ} (N : ℕ) (δ ε C s : ℝ) (W : Fin i → Finset ℕ) : Prop :=
  let M := convolutionRosserMain N W false (wuVariableRosserLevel N δ) (fun d => wuLocalCutoff N δ d s)
  let E := C*N/log (N : ℝ)^(18 : ℝ)
  M-E-ε*boxTheta N ((N : ℝ)^(1/2-δ)) W ≤ wuBoxPhiLE N δ W s ∧
    M-E ≤ wuBoxPhi N δ W s

theorem original_and_inserted_lower_source {δ ε : ℝ}
    (hδ : 0 < δ) (hδhi : δ ≤ 50*highEta) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N → ∀ Δ : ℝ,
      1+log (N : ℝ)^(-4 : ℝ) ≤ Δ → Δ < 1+2*log (N : ℝ)^(-4 : ℝ) →
      ∀ V : Fin 2 → ℝ, (∀ j, (N : ℝ)^(100/1327 : ℝ) ≤ V j) → OriginalRectangles N V →
      ∀ s : ℝ, 1 ≤ s → s ≤ 10 →
        LowerSourcePaid N δ ε C s (convolutionWuWindows N Δ V) ∧
        ∀ U : ℝ, ActualInsertion N δ Δ U V →
          LowerSourcePaid N δ ε C s (convolutionWuWindows N Δ (Fin.cons U V)) := by
  have hη : 0 < highEta := by norm_num [highEta]
  obtain ⟨C,hC,T1,hBV⟩ := convolution_bombieri_vinogradov 3 hη hδ (show (0 : ℝ)<18 by norm_num)
  obtain ⟨T2,hT24,hend⟩ := original_and_inserted_phi_endpoint hδ hδhi hε
  obtain ⟨T3,hsmall⟩ := eventually_atTop.mp delta_eventually_small
  refine ⟨C,hC,max T2 (max T1 T3),hT24.trans (le_max_left _ _),?_⟩
  intro N hN he Δ hlo hhi V hV hrect s hs ht
  have hN2 := (le_max_left T2 _).trans hN
  have hN1 := (le_max_left T1 T3).trans ((le_max_right T2 _).trans hN)
  have hN3 := (le_max_right T1 T3).trans ((le_max_right T2 _).trans hN)
  have hN4 := hT24.trans hN2
  obtain ⟨hΔ,hΔhi⟩ := hsmall N hN3 Δ hlo hhi
  have heps := hend N hN2 he Δ hlo hhi V hV hrect s hs ht
  have hconsume : ∀ {i : ℕ} (W : Fin i → Finset ℕ), i ≤ 3 →
      (∀ j p, p ∈ W j → p.Prime ∧ p.Coprime N ∧ (N : ℝ)^highEta ≤ p) →
      (∀ d ∈ boxConvolutionSupport W, (d : ℝ) ≤ (N : ℝ)^(1/2-δ-10*highEta)) →
      PhiEndpointPaid N δ ε s W → LowerSourcePaid N δ ε C s W := by
    intro i W hi hW hsize hp
    have hfinite := lower_on_actual_support W (show 2 ≤ N by omega) hη (fun j p hp => (hW j p hp).1) hsize hs
    have hb := hBV N hN1 i hi W hW
    dsimp [LowerSourcePaid]
    constructor <;> linarith [hp.2]
  have hg := original_box_geometry (show 2 ≤ N by omega) hδhi hΔ hΔhi hV hrect
  refine ⟨hconsume _ (by norm_num)
    (fun j p hp => ⟨(hg.1 j p hp).1,(mem_convolutionWuWindows.mp hp).2.1,(hg.1 j p hp).2⟩)
    hg.2 heps.1,?_⟩
  intro U hw
  have hig := inserted_box_geometry (show 2 ≤ N by omega) hδhi hΔ hΔhi hV hrect hw
  exact hconsume _ le_rfl
    (fun j p hp => ⟨(hig.1 j p hp).1,(mem_convolutionWuWindows.mp hp).2.1,(hig.1 j p hp).2⟩)
    hig.2 (heps.2 U hw)

end

end HighTheta

end

section

-- Source: HighCrossFinite

namespace HighCross

open Finset Real Wu2008DoubleSieve HighTheta HighBoxRecovery

open scoped Classical

noncomputable section

def rosserUpper {i : ℕ} (N : ℕ) (δ s : ℝ) (W : Fin i → Finset ℕ) : ℝ :=
  convolutionRosserMain N W true (wuVariableRosserLevel N δ)
    (fun d => wuLocalCutoff N δ d s) +
    convolutionAPError N (convolutionModulusCutoff N δ) W

def switchingLoss {i : ℕ} (N : ℕ) (δ s t : ℝ) (W : Fin i → Finset ℕ) : ℝ :=
  omega3BadDCount N δ s t W + omega3ExceptionalOutputCount N δ s t W +
    wuOmegaRepeatedSum N δ s t W

theorem rosser_upper {i N : ℕ} {δ s : ℝ} (W : Fin i → Finset ℕ)
    (hQ : ∀ d ∈ boxConvolutionSupport W, 1 < (N : ℝ)^(1/2-δ)/d)
    (hs : 1 ≤ s) : wuBoxPhi N δ W s ≤ rosserUpper N δ s W := by
  apply convolution_upper_sieve_with_AP_error
  intro d hd
  have hg := variableRosser_geometry (hQ d hd) hs
  exact ⟨hg.1, hg.2.1, (wuVariableRosserLevel_eq_combined N d δ).le⟩

theorem omega1_eq_twice_phi {i : ℕ} (N : ℕ) (δ t : ℝ) (W : Fin i → Finset ℕ) :
    wuOmega1Sum N δ t W = 2 * wuBoxPhi N δ W t := by
  simp only [wuOmega1Sum, wuOmega1, wuBoxPhi, convolutionSieveCount,
    boxConvolutionSupport, mul_left_comm (convolutionCoeff W _ : ℝ) 2, mul_sum]

theorem support_admission {i N : ℕ} {δ η : ℝ} (W : Fin i → Finset ℕ)
    (hN : 2 ≤ N) (hη : 0 < η) (hW : ∀ j p, p ∈ W j → p.Prime)
    (hsize : ∀ d ∈ boxConvolutionSupport W, (d : ℝ) ≤ (N : ℝ)^(1/2-δ-10*η)) :
    (∀ d ∈ boxConvolutionSupport W, 0 < d) ∧
      (∀ d ∈ boxConvolutionSupport W, 1 < (N : ℝ)^(1/2-δ)/d) := by
  have hd : ∀ d ∈ boxConvolutionSupport W, 0 < d :=
    fun d hd => boxConvolutionSupport_pos (fun j p hp => (hW j p hp).pos) hd
  refine ⟨hd, ?_⟩
  intro d hd'
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd d hd'
  apply (one_lt_div hdr).mpr
  exact (hsize d hd').trans_lt
    (rpow_lt_rpow_of_exponent_lt (by exact_mod_cast (show 1 < N by omega)) (by linarith))

end

end HighCross

end

section

-- Source: HighOmega2Local

namespace HighOmega2

open Finset Real Filter Wu2008DoubleSieve HighTheta HighBoxRecovery

open scoped Classical Topology

noncomputable section

theorem local_normalization {δ η ε : ℝ} (hδ : 0 ≤ δ) (hη : 0 < η) (hε : 0 < ε) :
    ∃ T : ℕ, 2 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N → ∀ d : ℕ, 0 < d →
      (d : ℝ) ≤ (N : ℝ)^(1/2-δ-10*η) → ∀ s : ℝ, 1 ≤ s → s ≤ 10 →
      |localSieveProduct (d*N) (wuLocalCutoff N δ d s) /
        (2*s*wuSingularSeries (d*N) /
          (exp eulerMascheroniConstant * log ((N : ℝ)^(1/2-δ)/d))) - 1| ≤ ε := by
  obtain ⟨Z,hZ⟩ := eventually_atTop.mp
    (eventually_localSieveProduct_relative (2/η) ε (by positivity) hε)
  obtain ⟨T,hT⟩ := eventually_atTop.mp
    (((tendsto_rpow_atTop hη).comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (max Z 3)))
  refine ⟨max 2 T,le_max_left _ _,?_⟩
  intro N hN he d hd hsize s hs hs10
  have hN2 : 2 ≤ N := (le_max_left _ _).trans hN
  have hNr : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hcut := cutoff_lower hN2 hd hη (show 0 < s by linarith) hs10 hsize
  have hlarge := (hT N ((le_max_right _ _).trans hN)).trans hcut
  have hdN : (d : ℝ) ≤ N := by
    apply hsize.trans
    calc
      _ ≤ (N : ℝ)^(1 : ℝ) := rpow_le_rpow_of_exponent_le hN1 (by linarith)
      _ = _ := rpow_one _
  have hpoly : ((d*N : ℕ) : ℝ) ≤ (wuLocalCutoff N δ d s)^(2/η) := by
    calc
      _ ≤ (N : ℝ)^(2 : ℝ) := by
        rw [Nat.cast_mul,rpow_two,pow_two]
        exact mul_le_mul_of_nonneg_right hdN hNr.le
      _ = ((N : ℝ)^η)^(2/η) := by
        rw [← rpow_mul hNr.le]
        congr 1
        field_simp
      _ ≤ _ := rpow_le_rpow (by positivity) hcut (by positivity)
  have hr := hZ _ ((le_max_left _ _).trans hlarge) (d*N)
    (Nat.mul_pos hd (by omega)) (he.mul_left d) hpoly
  have hq : 0 < (N : ℝ)^(1/2-δ)/d := div_pos (rpow_pos_of_pos hNr _) (by exact_mod_cast hd)
  have hlog : log (wuLocalCutoff N δ d s) = (1/s)*log ((N : ℝ)^(1/2-δ)/d) := log_rpow hq _
  have hs0 : s ≠ 0 := by linarith
  have hmain : 2*exp (-eulerMascheroniConstant)*wuSingularSeries (d*N) /
      log (wuLocalCutoff N δ d s) = 2*s*wuSingularSeries (d*N) /
        (exp eulerMascheroniConstant*log ((N : ℝ)^(1/2-δ)/d)) := by
    rw [hlog,exp_neg]
    field_simp
  rwa [hmain] at hr

theorem main_normalization {δ η ε : ℝ}
    (hδ : 0 ≤ δ) (hη : 0 < η) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ T : ℕ, 2 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N → ∀ i : ℕ,
      ∀ W : Fin i → Finset ℕ, (∀ j p, p ∈ W j → p.Prime) →
      (∀ d ∈ boxConvolutionSupport W, (d : ℝ) ≤ (N : ℝ)^(1/2-δ-10*η)) →
      (∀ s : ℝ, 2 ≤ s → s ≤ 4 →
        (log (s-1)-4*ε)*boxTheta N ((N : ℝ)^(1/2-δ)) W ≤
          convolutionRosserMain N W false (wuVariableRosserLevel N δ)
            (fun d => wuLocalCutoff N δ d s)) ∧
      (∀ s : ℝ, 3/2 ≤ s → s ≤ 3 →
        convolutionRosserMain N W true (wuVariableRosserLevel N δ)
          (fun d => wuLocalCutoff N δ d s) ≤
            (1+ε)^2*boxTheta N ((N : ℝ)^(1/2-δ)) W) := by
  obtain ⟨ZL,hL⟩ := ordinaryRosser_lower_density_canonical_local
    (show 0 < exp eulerMascheroniConstant*ε/2 by positivity)
  obtain ⟨ZU,hU⟩ := ordinaryRosser_upper_density_canonical
    (show 0 < 2*exp eulerMascheroniConstant*ε/3 by positivity)
  obtain ⟨T0,hT02,hlocal⟩ := local_normalization hδ hη hε
  obtain ⟨T1,hT1⟩ := eventually_atTop.mp
    (((tendsto_rpow_atTop hη).comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (max 2 (max ZL ZU))))
  refine ⟨max T0 T1,hT02.trans (le_max_left _ _),?_⟩
  intro N hN he i W hW hsize
  have hN0 := (le_max_left T0 T1).trans hN
  have hN2 := hT02.trans hN0
  have hNr : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hli : 0 ≤ AnalyticNumberTheory.LargeSieve.Bombieri1965Richert418.logarithmicIntegral N :=
    MathlibNt.SieveTheory.LiuWeight.liuLogarithmicIntegral_nonneg 0 (by norm_num) (by exact_mod_cast hN2)
  have hg : ∀ d ∈ boxConvolutionSupport W, 0 < d ∧ 1 < (N : ℝ)^(1/2-δ)/d := by
    intro d hd
    have hd0 := boxConvolutionSupport_pos (fun j p hp => (hW j p hp).pos) hd
    refine ⟨hd0,(one_lt_div (by exact_mod_cast hd0)).mpr ?_⟩
    exact (hsize d hd).trans_lt (rpow_lt_rpow_of_exponent_lt hNr (by linarith))
  have hz : ∀ d ∈ boxConvolutionSupport W, ∀ s : ℝ, 1 ≤ s → s ≤ 10 →
      max 2 (max ZL ZU) ≤ wuLocalCutoff N δ d s := by
    intro d hd s hs hs10
    exact (hT1 N ((le_max_right _ _).trans hN)).trans
      (cutoff_lower hN2 (hg d hd).1 hη (by linarith) hs10 (hsize d hd))
  constructor
  · intro s hs hs4
    have hp : ∀ d ∈ boxConvolutionSupport W,
        (log (s-1)-4*ε)*(4*wuSingularSeries (d*N)/log ((N : ℝ)^(1/2-δ)/d)) ≤
          ordinaryRosserMainSum false N d (wuVariableRosserLevel N δ d) (wuLocalCutoff N δ d s) := by
      intro d hd
      have hq := (hg d hd).2
      have hz' := hz d hd s (by linarith) (by linarith)
      have hl := hL N d he _ _ s
        ((le_max_left ZL ZU).trans ((le_max_right _ _).trans hz'))
        ((le_max_left _ _).trans hz') (by linarith)
        (log_div_log_rpow_eq hq (by linarith)).symm hs hs4
      exact (canonical_lower_normalization_budget hs hs4
        (wuSingularSeries_pos _ (Nat.mul_pos (hg d hd).1 (by omega)))
        (log_pos hq) hε.le hε1
        (hlocal N hN0 he d (hg d hd).1 (hsize d hd) s (by linarith) (by linarith))).trans hl
    unfold boxTheta convolutionRosserMain
    rw [mul_sum,mul_sum]
    apply sum_le_sum
    intro d hd
    have h := mul_le_mul_of_nonneg_left (hp d hd)
      (mul_nonneg (Nat.cast_nonneg (convolutionCoeff W d)) (div_nonneg hli (Nat.cast_nonneg (Nat.totient d))))
    convert h using 1 <;> ring
  · intro s hs hs3
    have hp : ∀ d ∈ boxConvolutionSupport W,
        ordinaryRosserMainSum true N d (wuVariableRosserLevel N δ d) (wuLocalCutoff N δ d s) ≤
          (1+ε)^2*(4*wuSingularSeries (d*N)/log ((N : ℝ)^(1/2-δ)/d)) := by
      intro d hd
      have hq := (hg d hd).2
      have hz' := hz d hd s (by linarith) (by linarith)
      have hu := hU N d he _ _ s
        ((le_max_right ZL ZU).trans ((le_max_right _ _).trans hz'))
        ((le_max_left _ _).trans hz') (by linarith)
        (log_div_log_rpow_eq hq (by linarith)).symm hs hs3
      have heuler : (∏ p ∈ primeWindow (d*N) 0 (wuLocalCutoff N δ d s),
          (1-1/((p : ℝ)-1))) = localSieveProduct (d*N) (wuLocalCutoff N δ d s) := by
        rw [localSieveProduct,localSievePrimes_eq_primeWindow]
      rw [heuler] at hu
      have hn := hlocal N hN0 he d (hg d hd).1 (hsize d hd) s (by linarith) (by linarith)
      have hC := wuSingularSeries_pos _ (Nat.mul_pos (hg d hd).1 (show 0 < N by omega))
      have hM : 0 < 2*s*wuSingularSeries (d*N)/(exp eulerMascheroniConstant*log ((N : ℝ)^(1/2-δ)/d)) := by
        have := log_pos hq
        have hs0 : 0 < s := by linarith
        positivity
      have hv : localSieveProduct (d*N) (wuLocalCutoff N δ d s) ≤
          (1+ε)*(2*s*wuSingularSeries (d*N)/(exp eulerMascheroniConstant*log ((N : ℝ)^(1/2-δ)/d))) := by
        apply (div_le_iff₀ hM).mp
        linarith [(abs_le.mp hn).2]
      have hF : 0 ≤ MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne.jr1965F s +
          2*exp eulerMascheroniConstant*ε/3 := by
        rw [MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne.jr1965F_eq_of_le_three hs3]
        have hs0 : 0 < s := by linarith
        positivity
      exact hu.trans ((mul_le_mul_of_nonneg_left hv hF).trans
        (canonical_upper_normalization_budget (by linarith) hs3 hC.le (log_pos hq) hε.le))
    unfold convolutionRosserMain boxTheta
    rw [mul_sum,mul_sum]
    apply sum_le_sum
    intro d hd
    have h := mul_le_mul_of_nonneg_left (hp d hd)
      (mul_nonneg (Nat.cast_nonneg (convolutionCoeff W d)) (div_nonneg hli (Nat.cast_nonneg (Nat.totient d))))
    convert h using 1 <;> ring

end

end HighOmega2

end

section

-- Source: HighOmega2Actual

namespace HighOmega2

open Finset Real Wu2008DoubleSieve HighTheta HighBoxRecovery Filter

open scoped Classical Topology

noncomputable section

theorem original_inserted_main {δ ε : ℝ}
    (hδ : 0 < δ) (hδhi : δ ≤ 50*highEta) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N → ∀ Δ : ℝ,
      1+log (N : ℝ)^(-4 : ℝ) ≤ Δ → Δ < 1+2*log (N : ℝ)^(-4 : ℝ) →
      ∀ V : Fin 2 → ℝ, (∀ j, (N : ℝ)^(100/1327 : ℝ) ≤ V j) → OriginalRectangles N V →
      let claim := fun {i : ℕ} (W : Fin i → Finset ℕ) =>
        (∀ s : ℝ, 2 ≤ s → s ≤ 4 →
          (log (s-1)-4*ε)*boxTheta N ((N : ℝ)^(1/2-δ)) W ≤
            convolutionRosserMain N W false (wuVariableRosserLevel N δ)
              (fun d => wuLocalCutoff N δ d s)) ∧
        (∀ s : ℝ, 3/2 ≤ s → s ≤ 3 →
          convolutionRosserMain N W true (wuVariableRosserLevel N δ)
            (fun d => wuLocalCutoff N δ d s) ≤
              (1+ε)^2*boxTheta N ((N : ℝ)^(1/2-δ)) W)
      claim (convolutionWuWindows N Δ V) ∧
        ∀ U : ℝ, ActualInsertion N δ Δ U V → claim (convolutionWuWindows N Δ (Fin.cons U V)) := by
  obtain ⟨T0,_,hm⟩ := main_normalization hδ.le (show 0 < highEta by norm_num [highEta]) hε hε1
  obtain ⟨T1,hsmall⟩ := eventually_atTop.mp delta_eventually_small
  refine ⟨max 4 (max T0 T1),le_max_left _ _,?_⟩
  intro N hN he Δ hlo hhi V hV hr
  have hN4 : 4 ≤ N := (le_max_left _ _).trans hN
  have hN0 := (le_max_left T0 T1).trans ((le_max_right 4 _).trans hN)
  have hN1 := (le_max_right T0 T1).trans ((le_max_right 4 _).trans hN)
  obtain ⟨hΔ,hΔhi⟩ := hsmall N hN1 Δ hlo hhi
  have hg := original_box_geometry (show 2 ≤ N by omega) hδhi hΔ hΔhi hV hr
  refine ⟨hm N hN0 he 2 _ (fun j p hp => (hg.1 j p hp).1) hg.2,?_⟩
  intro U hu
  have hg' := inserted_box_geometry (show 2 ≤ N by omega) hδhi hΔ hΔhi hV hr hu
  exact hm N hN0 he 3 _ (fun j p hp => (hg'.1 j p hp).1) hg'.2

theorem original_inserted_lower {δ ε : ℝ}
    (hδ : 0 < δ) (hδhi : δ ≤ 50*highEta) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N → ∀ Δ : ℝ,
      1+log (N : ℝ)^(-4 : ℝ) ≤ Δ → Δ < 1+2*log (N : ℝ)^(-4 : ℝ) →
      ∀ V : Fin 2 → ℝ, (∀ j, (N : ℝ)^(100/1327 : ℝ) ≤ V j) → OriginalRectangles N V →
      ∀ s : ℝ, 2 ≤ s → s ≤ 4 →
      let claim := fun {i : ℕ} (W : Fin i → Finset ℕ) =>
        (log (s-1)-4*ε)*boxTheta N ((N : ℝ)^(1/2-δ)) W - C*N/log (N : ℝ)^(18 : ℝ) ≤ wuBoxPhi N δ W s ∧
        (log (s-1)-5*ε)*boxTheta N ((N : ℝ)^(1/2-δ)) W - C*N/log (N : ℝ)^(18 : ℝ) ≤ wuBoxPhiLE N δ W s
      claim (convolutionWuWindows N Δ V) ∧
        ∀ U : ℝ, ActualInsertion N δ Δ U V → claim (convolutionWuWindows N Δ (Fin.cons U V)) := by
  obtain ⟨T0,hT04,hm⟩ := original_inserted_main hδ hδhi hε hε1
  obtain ⟨C,hC,T1,_,hl⟩ := original_and_inserted_lower_source hδ hδhi hε
  refine ⟨C,hC,max T0 T1,hT04.trans (le_max_left _ _),?_⟩
  intro N hN he Δ hlo hhi V hV hr s hs hs4
  have hm' := hm N ((le_max_left _ _).trans hN) he Δ hlo hhi V hV hr
  have hl' := hl N ((le_max_right _ _).trans hN) he Δ hlo hhi V hV hr s (by linarith) (by linarith)
  have consume : ∀ {i : ℕ} (W : Fin i → Finset ℕ),
      (log (s-1)-4*ε)*boxTheta N ((N : ℝ)^(1/2-δ)) W ≤
        convolutionRosserMain N W false (wuVariableRosserLevel N δ) (fun d => wuLocalCutoff N δ d s) →
      LowerSourcePaid N δ ε C s W →
      (log (s-1)-4*ε)*boxTheta N ((N : ℝ)^(1/2-δ)) W - C*N/log (N : ℝ)^(18 : ℝ) ≤ wuBoxPhi N δ W s ∧
      (log (s-1)-5*ε)*boxTheta N ((N : ℝ)^(1/2-δ)) W - C*N/log (N : ℝ)^(18 : ℝ) ≤ wuBoxPhiLE N δ W s := by
    intro i W hx hy
    dsimp [LowerSourcePaid] at hy
    constructor <;> nlinarith [hy.1,hy.2]
  exact ⟨consume _ (hm'.1.1 s hs hs4) hl'.1,
    fun U hu => consume _ ((hm'.2 U hu).1 s hs hs4) (hl'.2 U hu)⟩

end

end HighOmega2

end

section

-- Source: HighOmega2Grid

namespace HighOmega2

open Finset Real Wu2008DoubleSieve HighTheta HighBoxRecovery

open scoped Classical

noncomputable section

def cell (N : ℕ) (q Δ t : ℝ) (j : ℕ) : Finset ℕ :=
  primeWindow N (reboxingAlpha q Δ t j) (reboxingAlpha q Δ t (j+1))

theorem complete_cover {N r : ℕ} {δ Δ s t : ℝ} {V : Fin 2 → ℝ}
    (hN : 0 < N) (hΔ : 1 < Δ) (hV : ∀ j, 0 < V j)
    (hs : 2 ≤ s) (hst : s ≤ t)
    (hr : ((N : ℝ)^(1/2-δ)/(∏ j, V j))^(1/s) <
      reboxingAlpha ((N : ℝ)^(1/2-δ)/(∏ j, V j)) Δ t (r+1)) :
    ∀ d ∈ boxConvolutionSupport (convolutionWuWindows N Δ V),
      ∀ p ∈ primeWindow N (wuLocalCutoff N δ d t) (wuLocalCutoff N δ d s),
      ∃! j : ℕ, j < r+2 ∧ p ∈ cell N ((N : ℝ)^(1/2-δ)/(∏ l, V l)) Δ t j := by
  let q := (N : ℝ)^(1/2-δ)/(∏ j, V j)
  have hQ : 0 < (N : ℝ)^(1/2-δ) := rpow_pos_of_pos (by exact_mod_cast hN) _
  have hq : 0 < q := div_pos hQ (prod_pos (fun j _ => hV j))
  have hΔ0 : 0 < Δ := by linarith
  intro d hd p hp
  obtain ⟨hpp,hpc,hplo,hphi⟩ := mem_primeWindow.mp hp
  have hlo := (reboxing_support_cutoff_bounds hQ.le hΔ0 hV (show 0 < t by linarith) hd).1
  have hhi := (reboxing_support_cutoff_bounds hQ.le hΔ0 hV (show 0 < s by linarith) hd).2
  have hwidth : Δ^((2 : ℝ)/s) ≤ Δ := by
    calc
      _ ≤ Δ^(1 : ℝ) := rpow_le_rpow_of_exponent_le hΔ.le ((div_le_one (by linarith)).mpr hs)
      _ = _ := rpow_one _
  have hupper : (p : ℝ) < reboxingAlpha q Δ t (r+2) := by
    calc
      _ < q^(1/s)*Δ^((2 : ℝ)/s) := hphi.trans_le hhi
      _ ≤ q^(1/s)*Δ := mul_le_mul_of_nonneg_left hwidth (rpow_nonneg hq.le _)
      _ < reboxingAlpha q Δ t (r+1)*Δ := mul_lt_mul_of_pos_right hr hΔ0
      _ = _ := by
        rw [← reboxingAlpha_step hΔ0]
        congr 1
        ring
  obtain ⟨j,hj,huniq⟩ := (reboxingAlpha_partition hq hΔ (r+2)).mp
    ⟨by simpa only [reboxingAlpha_zero] using hlo.trans hplo,
      by simpa only [Nat.cast_add,Nat.cast_ofNat] using hupper⟩
  refine ⟨j,⟨hj.1,mem_primeWindow.mpr ⟨hpp,hpc,hj.2.1,hj.2.2⟩⟩,?_⟩
  intro k hk
  have hk' := mem_primeWindow.mp hk.2
  exact huniq k ⟨hk.1,hk'.2.2.1,hk'.2.2.2⟩

theorem occupied_cell {N d p j : ℕ} {δ Δ s t : ℝ} {V : Fin 2 → ℝ}
    (hΔ : 1 < Δ) (hs : 2 ≤ s) (hst : s ≤ t) (ht : t ≤ 10)
    (hd : d ∈ boxConvolutionSupport (convolutionWuWindows N Δ V))
    (hp : p ∈ primeWindow N (wuLocalCutoff N δ d t) (wuLocalCutoff N δ d s) ∩
      cell N ((N : ℝ)^(1/2-δ)/(∏ l, V l)) Δ t j) :
    ActualInsertion N δ Δ (reboxingAlpha ((N : ℝ)^(1/2-δ)/(∏ l, V l)) Δ t (j+1)) V := by
  obtain ⟨v,hv,heq⟩ := mem_image.mp hd
  have hp0 := (mem_inter.mp hp).1
  have hp1 := (mem_inter.mp hp).2
  refine ⟨v,p,s,t,Fintype.mem_piFinset.mp hv,hs,hst,ht,?_,?_⟩
  · simpa only [heq] using hp0
  · have hend : reboxingAlpha ((N : ℝ)^(1/2-δ)/(∏ l, V l)) Δ t (j+1) / Δ =
        reboxingAlpha ((N : ℝ)^(1/2-δ)/(∏ l, V l)) Δ t j := by
      rw [reboxingAlpha_step (show 0 < Δ by linarith),mul_div_cancel_right₀ _ (by linarith : Δ ≠ 0)]
    simpa only [hend,cell,Nat.cast_add,Nat.cast_one] using hp1

theorem theta_grid_exact {N r : ℕ} {Q q Δ t : ℝ} {i : ℕ}
    (W : Fin i → Finset ℕ) (hq : 0 < q) (hΔ : 1 < Δ) :
    (∑ j ∈ range r, boxTheta N Q (Fin.cons (cell N q Δ t j) W)) =
      boxTheta N Q (Fin.cons (primeWindow N (reboxingAlpha q Δ t 0) (reboxingAlpha q Δ t r)) W) := by
  simp_rw [boxTheta_cons]
  rw [← mul_sum]
  congr 1
  exact (reboxingAlpha_convolution_sum_partition hq hΔ N r W
    (fun d p => wuSingularSeries ((d*p)*N)/((Nat.totient (d*p) : ℝ)*log (Q/((d : ℝ)*p))))).symm

end

end HighOmega2

end

section

-- Source: HighOmega2Interior

namespace HighOmega2

open Finset Real Wu2008DoubleSieve HighTheta HighBoxRecovery

open scoped Classical

noncomputable section

theorem original_terminal {N : ℕ} {δ Δ s t : ℝ} {V : Fin 2 → ℝ}
    (hN : 2 ≤ N) (hδ : δ ≤ 50*highEta) (hΔ : 1 < Δ)
    (hV : ∀ j, (N : ℝ)^(100/1327 : ℝ) ≤ V j) (hr : OriginalRectangles N V)
    (hs : 2 ≤ s) (hst : s ≤ t) :
    let q := (N : ℝ)^(1/2-δ)/(∏ j, V j)
    1 < q ∧ ∃! r : ℕ, reboxingAlpha q Δ t r ≤ q^(1/s) ∧ q^(1/s) < reboxingAlpha q Δ t (r+1) := by
  have hN1 : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hVp : ∀ j, 0 < V j := fun j => (rpow_pos_of_pos (by linarith : (0 : ℝ) < N) _).trans_le (hV j)
  have hprod := original_rectangles_product hN (fun j => (hVp j).le) hr
  have hη : 0 < highEta := by norm_num [highEta]
  have hq : 1 < (N : ℝ)^(1/2-δ)/(∏ j, V j) := by
    apply (one_lt_div (prod_pos (fun j _ => hVp j))).mpr
    exact hprod.trans_lt (rpow_lt_rpow_of_exponent_lt hN1 (by linarith))
  refine ⟨hq,?_⟩
  obtain ⟨r,hr'⟩ := reboxingAlpha_exists_terminal hq.le hΔ (show 0 < s by linarith) hst
  exact ⟨r,hr',fun n hn => reboxingAlpha_terminal_unique (by linarith) hΔ hn hr'⟩

end

end HighOmega2

end

section

-- Source: HighOmega2Theta

namespace HighOmega2

open Finset Real Wu2008DoubleSieve HighTheta HighBoxRecovery

open scoped Classical

open AnalyticNumberTheory.LargeSieve.Bombieri1965Richert418

noncomputable section

theorem original_base_gap {N : ℕ} {δ : ℝ} {V : Fin 2 → ℝ}
    (hN : 2 ≤ N) (hδ : 0 ≤ δ) (hδhi : δ ≤ 50*highEta)
    (hV : ∀ j, (N : ℝ)^(100/1327 : ℝ) ≤ V j) (hr : OriginalRectangles N V) :
    (N : ℝ)^(10*highEta) ≤ (N : ℝ)^(1/2-δ)/(∏ j, V j) ∧
      (N : ℝ)^(1/2-δ)/(∏ j, V j) ≤ N := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hNp : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hv : ∀ j, 1 ≤ V j := fun j =>
    (one_le_rpow hN1 (by norm_num : (0 : ℝ) ≤ 100/1327)).trans (hV j)
  have hprod1 : 1 ≤ ∏ j, V j := one_le_prod₀ (fun j _ => hv j)
  have hprod := original_rectangles_product hN (fun j => (by linarith [hv j] : 0 ≤ V j)) hr
  constructor
  · apply (le_div_iff₀ (by linarith : 0 < ∏ j, V j)).mpr
    calc
      _ ≤ (N : ℝ)^(10*highEta)*(N : ℝ)^(1/2-100*highEta) :=
        mul_le_mul_of_nonneg_left hprod (by positivity)
      _ = (N : ℝ)^(1/2-90*highEta) := by rw [← rpow_add hNp]; congr 1; ring
      _ ≤ _ := rpow_le_rpow_of_exponent_le hN1 (by
        have he : 0 < highEta := by norm_num [highEta]
        linarith)
  · apply (div_le_self (by positivity) hprod1).trans
    simpa only [rpow_one] using rpow_le_rpow_of_exponent_le hN1 (show 1/2-δ ≤ (1 : ℝ) by linarith)

end

end HighOmega2

end

section

-- Source: HighOmega2Finite

namespace HighOmega2

open Finset Real Wu2008DoubleSieve HighTheta HighBoxRecovery

open scoped Classical

noncomputable section

theorem cell_as_window (N j : ℕ) (q Δ t : ℝ) (hΔ : 0 < Δ) :
    cell N q Δ t j = primeWindow N (reboxingAlpha q Δ t (j+1)/Δ) (reboxingAlpha q Δ t (j+1)) := by
  simp only [cell,reboxingAlpha_step hΔ,mul_div_cancel_right₀ _ hΔ.ne']

end

end HighOmega2

end

section

-- Source: HighO2TerminalGeometry

namespace HighO2Terminal

open Finset Real Wu2008DoubleSieve HighTheta HighBoxRecovery HighOmega2

open scoped Classical

noncomputable section

def ratio (N d p : ℕ) (δ t : ℝ) : ℝ :=
  t * (1 - log (p : ℝ) / log ((N : ℝ)^(1/2-δ)/d))

theorem original_support {N d : ℕ} {δ Δ : ℝ} {V : Fin 2 → ℝ}
    (hN : 2 ≤ N) (hδ : 0 ≤ δ) (hδhi : δ ≤ 50*highEta) (hΔ : 0 < Δ)
    (hV : ∀ j, (N : ℝ)^(100/1327 : ℝ) ≤ V j) (hr : OriginalRectangles N V)
    (hd : d ∈ boxConvolutionSupport (convolutionWuWindows N Δ V)) :
    0 < d ∧ d ≤ N ∧ (d : ℝ) ≤ (N : ℝ)^(1/2-100*highEta) ∧
      (N : ℝ)^(10*highEta) ≤ (N : ℝ)^(1/2-δ)/d ∧
      1 < (N : ℝ)^(1/2-δ)/d := by
  have hNr : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have he : 0 < highEta := by norm_num [highEta]
  have hVp : ∀ j, 0 < V j := fun j => (rpow_pos_of_pos (by linarith : (0 : ℝ) < N) _).trans_le (hV j)
  have hb := reboxing_support_product_bounds hΔ (fun j => (hVp j).le) hd
  have hsize := hb.2.2.trans (original_rectangles_product hN (fun j => (hVp j).le) hr)
  have hlevel := (original_base_gap hN hδ hδhi hV hr).1.trans
    (reboxing_support_level_bounds (rpow_nonneg (Nat.cast_nonneg N) _) hΔ hVp hd).1
  refine ⟨hb.1,?_,hsize,hlevel,?_⟩
  · exact_mod_cast hsize.trans (show (N : ℝ)^(1/2-100*highEta) ≤ N by
      simpa only [rpow_one] using rpow_le_rpow_of_exponent_le hNr.le (show 1/2-100*highEta ≤ (1 : ℝ) by linarith))
  · exact (one_lt_rpow hNr (by positivity : 0 < 10*highEta)).trans_le hlevel

theorem ratio_domain {N d p : ℕ} {δ s t : ℝ}
    (hq : 1 < (N : ℝ)^(1/2-δ)/d) (hs : 2 ≤ s) (ht : 3 ≤ t) (ht5 : t ≤ 5)
    (hc : 2 ≤ t-t/s)
    (hp : p ∈ primeWindow N (wuLocalCutoff N δ d t) (wuLocalCutoff N δ d s)) :
    2 ≤ ratio N d p δ t ∧ ratio N d p δ t ≤ 4 := by
  have h := omega2_fixed_cutoff_domain hq hs ht hc
    (mem_primeWindow.mp hp).2.2.1 (mem_primeWindow.mp hp).2.2.2.le
  exact ⟨h.1,h.2.trans (by linarith)⟩

theorem ratio_cutoff {N d p : ℕ} {δ t : ℝ}
    (hq : 1 < (N : ℝ)^(1/2-δ)/d) (hp : 0 < p) (ht : 0 < t)
    (hu : 0 < ratio N d p δ t) :
    wuLocalCutoff N δ (d*p) (ratio N d p δ t) = wuLocalCutoff N δ d t := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  have hq0 : 0 < (N : ℝ)^(1/2-δ)/d := by linarith
  have h := omega2_fixed_cutoff_ratio hq hp0 ht
  have hz : 0 < log (((N : ℝ)^(1/2-δ)/d)^(1/t)) :=
    log_pos (one_lt_rpow hq (by positivity))
  unfold wuLocalCutoff
  rw [Nat.cast_mul,← div_div]
  refine Real.log_injOn_pos
    (x₁ := (((N : ℝ)^(1/2-δ)/d)/p) ^ (1 / ratio N d p δ t))
    (x₂ := ((N : ℝ)^(1/2-δ)/d) ^ (1 / t))
    (rpow_pos_of_pos (div_pos hq0 hp0) _) (rpow_pos_of_pos hq0 _) ?_
  rw [Real.log_rpow (div_pos hq0 hp0), one_div_mul_eq_div]
  apply (div_eq_iff hu.ne').mpr
  have hx := (div_eq_iff hz.ne').mp h
  change _ = _ * ratio N d p δ t
  simpa only [ratio,mul_comm] using hx

end

end HighO2Terminal

end

section

-- Source: HighO2TerminalLocal

namespace HighO2Terminal

open Finset Real Filter Wu2008DoubleSieve HighTheta HighBoxRecovery HighOmega2

open scoped Classical Topology

open AnalyticNumberTheory.LargeSieve.Bombieri1965Richert418

noncomputable section

def logCoefficient (ε x : ℝ) : ℝ := log (max 2 x - 1)-4*ε

def apAtom (N Q d : ℕ) : ℝ :=
  ∑ q ∈ (Icc 1 (Q/d)).filter (fun q => q.Coprime (d*N)), |primeAPError N (d*q) N|

theorem apAtom_nonneg (N Q d : ℕ) : 0 ≤ apAtom N Q d :=
  sum_nonneg (fun _ _ => abs_nonneg _)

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

theorem selected_fibre_integral {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → ∀ d : ℕ, 0 < d → d ≤ N →
      ∀ q : ℝ, (N : ℝ)^(10*highEta) ≤ q → ∀ f : ℝ → ℝ,
      MonotoneOn f (Set.Icc 1 10) → (∀ u ∈ Set.Icc (1 : ℝ) 10, |f u| ≤ 11) →
      ∀ s t : ℝ, 2 ≤ s → s ≤ t → 3 ≤ t → t ≤ 5 →
      |(∑ p ∈ primeWindow (d*N) (q^(1/t)) (q^(1/s)),
          f (t*(1-log (p : ℝ)/log q))/(((p : ℝ)-2)*(1-log (p : ℝ)/log q))) -
        ∫ u in (1-1/s)..(1-1/t), f (t*u)/(u*(1-u))| ≤ ε := by
  have hη : 0 < highEta := by norm_num [highEta]
  obtain ⟨Q0,_,hquad⟩ := omega2_source_prime_integral_uniform
    (show (0 : ℝ) ≤ 11 by norm_num) (half_pos hε)
  obtain ⟨T0,hdelete⟩ := primeCoefficient_all_to_coprime_uniform
    (show 0 < highEta/2 by positivity) (show (0 : ℝ) ≤ 11 by norm_num) (half_pos hε)
  obtain ⟨T1,hgrow⟩ := eventually_atTop.mp
    ((((tendsto_rpow_atTop (show 0 < 10*highEta by positivity)).comp tendsto_natCast_atTop_atTop)).eventually
      (eventually_ge_atTop Q0))
  refine ⟨max 4 (max T0 T1),le_max_left _ _,?_⟩
  intro N hN d hd hdN q hq f hf hfb s t hs hst ht ht5
  have hN4 : 4 ≤ N := (le_max_left _ _).trans hN
  have hNr : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hNq : 1 < q := (one_lt_rpow hNr (by positivity : 0 < 10*highEta)).trans_le hq
  have hN0 : T0 ≤ N := (le_max_left T0 T1).trans ((le_max_right _ _).trans hN)
  have hN1 : T1 ≤ N := (le_max_right T0 T1).trans ((le_max_right _ _).trans hN)
  have hlow : ((d*N : ℕ) : ℝ)^(highEta/2) ≤ q^(1/t) := by
    calc
      _ ≤ ((N : ℝ)^2)^(highEta/2) := by
        apply rpow_le_rpow (Nat.cast_nonneg _)
        · rw [Nat.cast_mul,pow_two]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hdN) (Nat.cast_nonneg N)
        · positivity
      _ = (N : ℝ)^highEta := by
        rw [← rpow_two,← rpow_mul (Nat.cast_nonneg N)]
        congr 1
        ring
      _ ≤ (N : ℝ)^((10*highEta)*(1/t)) := rpow_le_rpow_of_exponent_le hNr.le (by
        rw [mul_one_div]; apply (le_div_iff₀ (show 0 < t by linarith)).mpr; nlinarith)
      _ = ((N : ℝ)^(10*highEta))^(1/t) := rpow_mul (Nat.cast_nonneg N) _ _
      _ ≤ _ := rpow_le_rpow (by positivity) hq (by positivity)
  have hparam : ∀ M p, p ∈ primeWindow M (q^(1/t)) (q^(1/s)) →
      |f (t*(1-log (p : ℝ)/log q))| ≤ 11 := by
    intro M p hp
    have hh := mem_primeWindow.mp hp
    exact hfb _ (omega2_window_parameter_mem hNq (by exact_mod_cast hh.1.one_lt)
      hs hst ht ht5 hh.2.2.1 hh.2.2.2)
  have hdel := hdelete (d*N) (hN0.trans (by nlinarith)) q (q^(1/t)) (q^(1/s))
    (fun p => f (t*(1-log (p : ℝ)/log q))) hNq hlow
    (rpow_le_rpow_of_exponent_le hNq.le (one_div_le_one_div_of_le (by norm_num) hs))
    (hparam 1)
  have hpr := hquad q ((hgrow N hN1).trans hq) f hf hfb s t hs hst ht ht5
  rw [abs_sub_comm] at hdel
  exact (abs_sub_le _ _ _).trans ((add_le_add hdel hpr).trans_eq (by ring))

end

end HighO2Terminal

end

section

-- Source: HighO2TerminalFinite

namespace HighO2Terminal

open Finset Real Filter Wu2008DoubleSieve HighTheta HighBoxRecovery HighOmega2

open scoped Classical Topology

open AnalyticNumberTheory.LargeSieve.Bombieri1965Richert418

noncomputable section

def apPrimeCover (N : ℕ) : Finset ℕ := primeWindow N ((N : ℝ)^highEta) ((N : ℝ)+1)

theorem selected_subset_original (N d : ℕ) (z w : ℝ) :
    primeWindow (d*N) z w ⊆ primeWindow N z w := by
  intro p hp
  obtain ⟨hpp,hpc,hlo,hhi⟩ := mem_primeWindow.mp hp
  exact mem_primeWindow.mpr ⟨hpp,(Nat.coprime_mul_iff_right.mp hpc).2,hlo,hhi⟩

end

end HighO2Terminal

end

section

-- Source: InsertedO2Geometry

namespace InsertedO2

open Finset Real Filter Wu2008DoubleSieve HighTheta HighBoxRecovery HighOmega2 HighO2Terminal

open scoped Classical Topology

noncomputable section

theorem residual_level {N d : ℕ} {δ : ℝ} (hN : 2 ≤ N) (hδ : 0 ≤ δ)
    (hd : 0 < d) (hsize : (d : ℝ) ≤ (N : ℝ)^(1/2-δ-10*highEta)) :
    d ≤ N ∧ (N : ℝ)^(10*highEta) ≤ (N : ℝ)^(1/2-δ)/d ∧
      1 < (N : ℝ)^(1/2-δ)/d := by
  have hn : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hn0 : (0 : ℝ) < N := by linarith
  have he : 0 < highEta := by norm_num [highEta]
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hlevel : (N : ℝ)^(10*highEta) ≤ (N : ℝ)^(1/2-δ)/d := by
    apply (le_div_iff₀ hd0).mpr
    calc
      _ ≤ (N : ℝ)^(10*highEta)*(N : ℝ)^(1/2-δ-10*highEta) :=
        mul_le_mul_of_nonneg_left hsize (by positivity)
      _ = _ := by rw [← rpow_add hn0]; congr 1; ring
  refine ⟨?_,hlevel,(one_lt_rpow hn (by positivity : 0 < 10*highEta)).trans_le hlevel⟩
  exact_mod_cast hsize.trans (show (N : ℝ)^(1/2-δ-10*highEta) ≤ N by
    simpa only [rpow_one] using rpow_le_rpow_of_exponent_le hn.le
      (show 1/2-δ-10*highEta ≤ (1 : ℝ) by linarith))

theorem full_prime_half_gap {N d p : ℕ} {δ s t : ℝ}
    (hN : 2 ≤ N) (hδ : 0 ≤ δ) (hd : 0 < d)
    (hsize : (d : ℝ) ≤ (N : ℝ)^(1/2-δ-10*highEta))
    (hs : 2 ≤ s) (ht : 3 ≤ t) (ht5 : t ≤ 5)
    (hp : p ∈ primeWindow N (wuLocalCutoff N δ d t) (wuLocalCutoff N δ d s)) :
    (N : ℝ)^highEta ≤ p ∧ (p : ℝ) ≤ N ∧
      ((d*p : ℕ) : ℝ) ≤ (N : ℝ)^(1/2-δ-10*(highEta/2)) := by
  have hn : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hn0 : (0 : ℝ) < N := by linarith
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have he : 0 < highEta := by norm_num [highEta]
  have hg := residual_level hN hδ hd hsize
  have hp' := mem_primeWindow.mp hp
  have hhalf : (p : ℝ) ≤ ((N : ℝ)^(1/2-δ)/d)^(1/2 : ℝ) :=
    hp'.2.2.2.le.trans (rpow_le_rpow_of_exponent_le hg.2.2.le
      (one_div_le_one_div_of_le (by norm_num) hs))
  have hq0 : 0 < (N : ℝ)^(1/2-δ)/d := by linarith [hg.2.2]
  have hsq : (p : ℝ)^2 ≤ (N : ℝ)^(1/2-δ)/d := by
    have hh := pow_le_pow_left₀ (Nat.cast_nonneg p : (0 : ℝ) ≤ p) hhalf 2
    have heq : (((N : ℝ)^(1/2-δ)/d)^(1/2 : ℝ))^2 = (N : ℝ)^(1/2-δ)/d := by
      rw [← rpow_two,← rpow_mul hq0.le]; norm_num
    rwa [heq] at hh
  have hpow : (N : ℝ)^(1/2-δ)*d ≤ ((N : ℝ)^(1/2-δ-10*(highEta/2)))^2 := by
    calc
      _ ≤ (N : ℝ)^(1/2-δ)*(N : ℝ)^(1/2-δ-10*highEta) :=
        mul_le_mul_of_nonneg_left hsize (by positivity)
      _ = _ := by rw [← rpow_add hn0,← rpow_two,← rpow_mul hn0.le]; congr 1; ring
  have hdp : ((d*p : ℕ) : ℝ) ≤ (N : ℝ)^(1/2-δ-10*(highEta/2)) := by
    have hh := mul_le_mul_of_nonneg_right ((le_div_iff₀ hd0).mp hsq) hd0.le
    rw [Nat.cast_mul]
    nlinarith [rpow_nonneg hn0.le (1/2-δ-10*(highEta/2))]
  refine ⟨?_,?_,hdp⟩
  · apply le_trans _ hp'.2.2.1
    change (N : ℝ)^highEta ≤ ((N : ℝ)^(1/2-δ)/d)^(1/t)
    calc
      _ ≤ (N : ℝ)^((10*highEta)*(1/t)) := rpow_le_rpow_of_exponent_le hn.le (by
        rw [mul_one_div]; apply (le_div_iff₀ (show 0 < t by linarith)).mpr; nlinarith)
      _ = ((N : ℝ)^(10*highEta))^(1/t) := rpow_mul hn0.le _ _
      _ ≤ _ := rpow_le_rpow (by positivity) hg.2.1 (by positivity)
  · have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have hpdp : (p : ℝ) ≤ d*p := by nlinarith [Nat.cast_nonneg (α := ℝ) p]
    rw [Nat.cast_mul] at hdp
    apply hpdp.trans (hdp.trans ?_)
    simpa only [rpow_one] using rpow_le_rpow_of_exponent_le hn.le
      (show 1/2-δ-10*(highEta/2) ≤ (1 : ℝ) by linarith)

end

end InsertedO2

end

section

-- Source: InsertedO2Local

namespace InsertedO2

open Finset Real Filter Wu2008DoubleSieve HighTheta HighBoxRecovery HighOmega2 HighO2Terminal

open scoped Classical Topology

open AnalyticNumberTheory.LargeSieve.Bombieri1965Richert418

noncomputable section

theorem local_count {δ η ε : ℝ}
    (hδ : 0 ≤ δ) (hη : 0 < η) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N → ∀ d : ℕ, 0 < d →
      (d : ℝ) ≤ (N : ℝ)^(1/2-δ-10*η) → ∀ s : ℝ, 2 ≤ s → s ≤ 4 →
      (log (s-1)-4*ε)*(4*logarithmicIntegral N *
        (wuSingularSeries (d*N)/((Nat.totient d : ℝ)*log ((N : ℝ)^(1/2-δ)/d)))) -
        apAtom N (convolutionModulusCutoff N δ) d ≤
      (sourceSieveCount N d (d*N) (wuLocalCutoff N δ d s) : ℝ) := by
  obtain ⟨Z,hL⟩ := ordinaryRosser_lower_density_canonical_local
    (show 0 < exp eulerMascheroniConstant*ε/2 by positivity)
  obtain ⟨T0,_,hlocal⟩ := local_normalization hδ hη hε
  obtain ⟨T1,hgrow⟩ := eventually_atTop.mp
    ((((tendsto_rpow_atTop hη).comp tendsto_natCast_atTop_atTop)).eventually
      (eventually_ge_atTop (max 2 Z)))
  refine ⟨max 4 (max T0 T1),le_max_left _ _,?_⟩
  intro N hN he d hd hsize s hs hs4
  have hN4 : 4 ≤ N := by omega
  have hN0 : T0 ≤ N := by omega
  have hN1 : T1 ≤ N := by omega
  have hNr : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hq : 1 < (N : ℝ)^(1/2-δ)/d := (one_lt_div (by exact_mod_cast hd)).mpr
    (hsize.trans_lt (rpow_lt_rpow_of_exponent_lt hNr (by linarith)))
  have hz := (hgrow N hN1).trans (cutoff_lower (show 2 ≤ N by omega) hd hη
    (show 0 < s by linarith) (show s ≤ 10 by linarith) hsize)
  have hmain := (canonical_lower_normalization_budget hs hs4
    (wuSingularSeries_pos _ (Nat.mul_pos hd (by omega))) (log_pos hq) hε.le hε1
    (hlocal N hN0 he d hd hsize s (by linarith) (by linarith))).trans
      (hL N d he _ _ s ((le_max_right _ _).trans hz) ((le_max_left _ _).trans hz)
        (by linarith) (log_div_log_rpow_eq hq (by linarith)).symm hs hs4)
  have hli : 0 ≤ logarithmicIntegral N :=
    (by positivity : (0 : ℝ) ≤ N/(2*log N)).trans (box_trueLi_lower hN4)
  have hw := mul_le_mul_of_nonneg_left hmain
    (div_nonneg hli (Nat.cast_nonneg (Nat.totient d)))
  have hf := ordinaryRosser_lower_finite (N := N) (d := d)
    (variableRosser_geometry hq (show 1 ≤ s by linarith)).2.1
  have ha := ordinaryRosserRemainder_le_AP (upper := false) (N := N)
    (d := d) (wuLocalCutoff N δ d s) (wuVariableRosserLevel_eq_combined N d δ).le
  change |ordinaryRosserRemainder false N d (wuVariableRosserLevel N δ d)
    (wuLocalCutoff N δ d s)| ≤ apAtom N (convolutionModulusCutoff N δ) d at ha
  have hw' : (log (s-1)-4*ε)*(4*logarithmicIntegral N *
      (wuSingularSeries (d*N)/((Nat.totient d : ℝ)*log ((N : ℝ)^(1/2-δ)/d)))) ≤
    logarithmicIntegral N/(Nat.totient d : ℝ)*
      ordinaryRosserMainSum false N d (wuVariableRosserLevel N δ d) (wuLocalCutoff N δ d s) := by
    calc
      _ = (logarithmicIntegral N/(Nat.totient d : ℝ))*
        ((log (s-1)-4*ε)*(4*wuSingularSeries (d*N)/log ((N : ℝ)^(1/2-δ)/d))) := by ring
      _ ≤ _ := hw
  dsimp only [wuVariableRosserLevel,wuLocalCutoff] at ha hw' ⊢
  linarith [(abs_le.mp ha).1]

theorem selected_atom {δ ε : ℝ} (hδ : 0 ≤ δ) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N → ∀ d : ℕ, 0 < d →
      (d : ℝ) ≤ (N : ℝ)^(1/2-δ-10*highEta) →
      ∀ s t : ℝ, 2 ≤ s → 3 ≤ t → t ≤ 5 → 2 ≤ t-t/s →
      ∀ p ∈ primeWindow (d*N) (wuLocalCutoff N δ d t) (wuLocalCutoff N δ d s),
      (4*logarithmicIntegral N)*(wuSingularSeries (d*N)/((Nat.totient d : ℝ)*
          log ((N : ℝ)^(1/2-δ)/d))) *
        (logCoefficient ε (ratio N d p δ t)/(((p : ℝ)-2)*
          (1-log (p : ℝ)/log ((N : ℝ)^(1/2-δ)/d)))) -
        apAtom N (convolutionModulusCutoff N δ) (d*p) ≤
        (sourceSieveCount N (d*p) (d*N) (wuLocalCutoff N δ d t) : ℝ) := by
  have he : 0 < highEta := by norm_num [highEta]
  obtain ⟨T0,hT04,hcount⟩ := local_count hδ (half_pos he) hε hε1
  obtain ⟨T1,hgrow⟩ := eventually_atTop.mp
    ((((tendsto_rpow_atTop he).comp tendsto_natCast_atTop_atTop)).eventually
      (eventually_ge_atTop (4 : ℝ)))
  refine ⟨max T0 T1,hT04.trans (le_max_left _ _),?_⟩
  intro N hN hEven d hd hsize s t hs ht ht5 hc p hp
  have hN0 : T0 ≤ N := by omega
  have hN4 := hT04.trans hN0
  have hh := mem_primeWindow.mp hp
  have hpN := selected_subset_original N d _ _ hp
  have hg := full_prime_half_gap (show 2 ≤ N by omega) hδ hd hsize hs ht ht5 hpN
  have hq := (residual_level (show 2 ≤ N by omega) hδ hd hsize).2.2
  have hu := ratio_domain hq hs ht ht5 hc hpN
  have hl := hcount N hN0 hEven (d*p) (Nat.mul_pos hd hh.1.pos) hg.2.2
    (ratio N d p δ t) hu.1 hu.2
  rw [ratio_cutoff hq hh.1.pos (by linarith) (by linarith [hu.1]),
    omega2_source_count_prime_modulus_eq N d hh.1 hh.2.2.1] at hl
  have hp4 : (4 : ℝ) ≤ p := (hgrow N ((le_max_right _ _).trans hN)).trans hg.1
  have hpd : ¬p ∣ d := hh.1.coprime_iff_not_dvd.mp (Nat.coprime_mul_iff_right.mp hh.2.1).1
  have hw := wu_inserted_theta_weight (show 0 < N by omega) hd hh.1
    (show 2 < p by exact_mod_cast (show (2 : ℝ) < p by linarith))
    (Nat.coprime_mul_iff_right.mp hh.2.1).2 hq
  simp only [ite_eq_right hpd] at hw
  rw [Nat.cast_mul,hw] at hl
  convert hl using 1
  dsimp [logCoefficient]
  rw [max_eq_right hu.1]
  simp only [div_mul_eq_div_div]
  ring

end

end InsertedO2

end

section

-- Source: InsertedO2Finite

namespace InsertedO2

open Finset Real Filter Wu2008DoubleSieve HighTheta HighBoxRecovery HighOmega2 HighO2Terminal

open scoped Classical Topology

open AnalyticNumberTheory.LargeSieve.Bombieri1965Richert418

noncomputable section

theorem selected_ap {i N Q : ℕ} {δ s t : ℝ} (W : Fin i → Finset ℕ)
    (hN : 2 ≤ N) (hδ : 0 ≤ δ)
    (hW : ∀ j p, p ∈ W j → p.Prime)
    (hsize : ∀ d ∈ boxConvolutionSupport W, (d : ℝ) ≤ (N : ℝ)^(1/2-δ-10*highEta))
    (hs : 2 ≤ s) (ht : 3 ≤ t) (ht5 : t ≤ 5) :
    (∑ d ∈ boxConvolutionSupport W, (convolutionCoeff W d : ℝ)*
      ∑ p ∈ primeWindow (d*N) (wuLocalCutoff N δ d t) (wuLocalCutoff N δ d s), apAtom N Q (d*p)) ≤
    convolutionAPError N Q (Fin.cons (apPrimeCover N) W) := by
  rw [convolutionAPError_eq_support_sum]
  change _ ≤ ∑ m ∈ boxConvolutionSupport (Fin.cons (apPrimeCover N) W),
    (convolutionCoeff (Fin.cons (apPrimeCover N) W) m : ℝ)*apAtom N Q m
  rw [boxConvolution_sum_cons]
  apply sum_le_sum
  intro d hd
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply sum_le_sum_of_subset_of_nonneg
  · intro p hp
    have hpN := selected_subset_original N d _ _ hp
    have hd0 := boxConvolutionSupport_pos (fun j q hq => (hW j q hq).pos) hd
    have hg := full_prime_half_gap hN hδ hd0 (hsize d hd) hs ht ht5 hpN
    have hh := mem_primeWindow.mp hpN
    exact mem_primeWindow.mpr ⟨hh.1,hh.2.1,hg.1,by linarith [hg.2.1]⟩
  · intro p _ _
    exact apAtom_nonneg _ _ _

theorem prime_lower {δ ε : ℝ} (hδ : 0 ≤ δ) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N → ∀ i : ℕ,
      ∀ W : Fin i → Finset ℕ, (∀ j p, p ∈ W j → p.Prime) →
      (∀ d ∈ boxConvolutionSupport W, (d : ℝ) ≤ (N : ℝ)^(1/2-δ-10*highEta)) →
      ∀ s t : ℝ, 2 ≤ s → 3 ≤ t → t ≤ 5 → 2 ≤ t-t/s →
      reboxingPrimeSum true N δ s t W (fun d p => logCoefficient ε (ratio N d p δ t)) -
        convolutionAPError N (convolutionModulusCutoff N δ) (Fin.cons (apPrimeCover N) W) ≤
      wuOmega2Sum N δ s t W := by
  obtain ⟨T,hT4,hcount⟩ := selected_atom hδ hε hε1
  refine ⟨T,hT4,?_⟩
  intro N hN he i W hW hsize s t hs ht ht5 hc
  let P := fun d => primeWindow (d*N) (wuLocalCutoff N δ d t) (wuLocalCutoff N δ d s)
  let A := fun d p : ℕ => (4*logarithmicIntegral N)*(wuSingularSeries (d*N)/((Nat.totient d : ℝ)*
    log ((N : ℝ)^(1/2-δ)/d)))*(logCoefficient ε (ratio N d p δ t)/
    (((p : ℝ)-2)*(1-log (p : ℝ)/log ((N : ℝ)^(1/2-δ)/d))))
  let E := fun d p : ℕ => apAtom N (convolutionModulusCutoff N δ) (d*p)
  have ha : ∀ d ∈ boxConvolutionSupport W, ∀ p ∈ P d,
      A d p-E d p ≤ (sourceSieveCount N (d*p) (d*N) (wuLocalCutoff N δ d t) : ℝ) := by
    intro d hd
    exact hcount N hN he d (boxConvolutionSupport_pos (fun j q hq => (hW j q hq).pos) hd)
      (hsize d hd) s t hs ht ht5 hc
  have hsum : (∑ d ∈ boxConvolutionSupport W, (convolutionCoeff W d : ℝ)*
      ∑ p ∈ P d, (A d p-E d p)) ≤ wuOmega2Sum N δ s t W := by
    apply sum_le_sum
    intro d hd
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    apply le_trans (sum_le_sum (ha d hd))
    apply sum_le_sum_of_subset_of_nonneg (selected_subset_original N d _ _)
    intro p _ _
    exact Nat.cast_nonneg _
  have hmain : reboxingPrimeSum true N δ s t W (fun d p => logCoefficient ε (ratio N d p δ t)) =
      ∑ d ∈ boxConvolutionSupport W, (convolutionCoeff W d : ℝ)*∑ p ∈ P d, A d p := by
    unfold reboxingPrimeSum
    simp only [ite_true,mul_sum]
    apply sum_congr rfl
    intro d hd
    apply sum_congr rfl
    intro p hp
    dsimp [A]
    ring
  have hap := selected_ap (Q := convolutionModulusCutoff N δ) W
    (show 2 ≤ N by have := hT4.trans hN; omega) hδ hW hsize hs ht ht5
  rw [hmain]
  apply le_trans (sub_le_sub_left hap _)
  simpa only [sum_sub_distrib,mul_sub] using hsum

theorem inserted_AP_paid {δ : ℝ} (hδ : 0 < δ) (hδhi : δ ≤ 50*highEta) :
    ∃ C : ℝ, 0 < C ∧ ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → ∀ Δ : ℝ,
      1+log (N : ℝ)^(-4 : ℝ) ≤ Δ → Δ < 1+2*log (N : ℝ)^(-4 : ℝ) →
      ∀ V : Fin 2 → ℝ, (∀ j, (N : ℝ)^(100/1327 : ℝ) ≤ V j) → OriginalRectangles N V →
      ∀ U : ℝ, ActualInsertion N δ Δ U V →
      convolutionAPError N (convolutionModulusCutoff N δ)
        (Fin.cons (apPrimeCover N) (convolutionWuWindows N Δ (Fin.cons U V))) ≤
        C*N/log (N : ℝ)^(18 : ℝ) := by
  have hη : 0 < highEta := by norm_num [highEta]
  obtain ⟨C,hC,T0,hBV⟩ := convolution_bombieri_vinogradov 4 hη hδ (show (0 : ℝ) < 18 by norm_num)
  obtain ⟨T1,hsmall⟩ := eventually_atTop.mp delta_eventually_small
  refine ⟨C,hC,max 4 (max T0 T1),le_max_left _ _,?_⟩
  intro N hN Δ hlo hhi V hV hr U hU
  have hN4 : 4 ≤ N := by omega
  have hN0 : T0 ≤ N := by omega
  have hN1 : T1 ≤ N := by omega
  obtain ⟨hΔ,hΔhi⟩ := hsmall N hN1 Δ hlo hhi
  have hg := inserted_box_geometry (show 2 ≤ N by omega) hδhi hΔ hΔhi hV hr hU
  apply hBV N hN0 4 le_rfl
  intro j p hp
  revert hp
  refine Fin.cases ?_ (fun j => ?_) j
  · intro hp
    have hh := mem_primeWindow.mp hp
    exact ⟨hh.1,hh.2.1,hh.2.2.1⟩
  · intro hp
    exact ⟨(hg.1 j p hp).1,(mem_convolutionWuWindows.mp hp).2.1,(hg.1 j p hp).2⟩

end

end InsertedO2

end

section

-- Source: HighFullLocal

namespace HighFull

open Finset Real Filter Wu2008DoubleSieve HighTheta HighBoxRecovery

open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne

open scoped Classical Topology

noncomputable section

theorem main_upper {δ η ε : ℝ} (hδ : 0 ≤ δ) (hη : 0 < η) (hε : 0 < ε) :
    ∃ T : ℕ, 2 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N → ∀ i : ℕ,
      ∀ W : Fin i → Finset ℕ, (∀ j p, p ∈ W j → p.Prime) →
      (∀ d ∈ boxConvolutionSupport W, (d : ℝ) ≤ (N : ℝ)^(1/2-δ-10*η)) →
      ∀ s : ℝ, 3/2 ≤ s → s ≤ 10 →
        convolutionRosserMain N W true (wuVariableRosserLevel N δ)
          (fun d => wuLocalCutoff N δ d s) ≤
        (wuUpperCoefficient s+ε)*boxTheta N ((N : ℝ)^(1/2-δ)) W := by
  let e := min 1 (ε/15)
  have he0 : 0 < e := lt_min (by norm_num) (by positivity)
  have he1 : e ≤ 1 := min_le_left _ _
  have heε : 15*e ≤ ε := by have := min_le_right (1 : ℝ) (ε/15); dsimp [e]; linarith
  obtain ⟨Z,hU⟩ := ordinaryRosser_upper_density_canonical_bounded_local
    (show 0 < exp eulerMascheroniConstant*e/2 by positivity)
  obtain ⟨T0,hT02,hlocal⟩ := HighOmega2.local_normalization hδ hη he0
  obtain ⟨T1,hT1⟩ := eventually_atTop.mp
    (((tendsto_rpow_atTop hη).comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (max 2 Z)))
  refine ⟨max T0 T1,hT02.trans (le_max_left _ _),?_⟩
  intro N hN he i W hW hsize s hs hs10
  have hN0 := (le_max_left T0 T1).trans hN
  have hN2 := hT02.trans hN0
  have hg := HighCross.support_admission W hN2 hη hW hsize
  have hli : 0 ≤ AnalyticNumberTheory.LargeSieve.Bombieri1965Richert418.logarithmicIntegral N :=
    MathlibNt.SieveTheory.LiuWeight.liuLogarithmicIntegral_nonneg 0 (by norm_num) (by exact_mod_cast hN2)
  have hp : ∀ d ∈ boxConvolutionSupport W,
      ordinaryRosserMainSum true N d (wuVariableRosserLevel N δ d) (wuLocalCutoff N δ d s) ≤
      (wuUpperCoefficient s+ε)*(4*wuSingularSeries (d*N)/log ((N : ℝ)^(1/2-δ)/d)) := by
    intro d hd
    have hq := hg.2 d hd
    have hz := (hT1 N ((le_max_right _ _).trans hN)).trans
      (cutoff_lower hN2 (hg.1 d hd) hη (by linarith) hs10 (hsize d hd))
    have hu := hU N d he _ _ s ((le_max_right _ _).trans hz)
      ((le_max_left _ _).trans hz) (by linarith)
      (log_div_log_rpow_eq hq (by linarith)).symm hs hs10
    have hn := hlocal N hN0 he d (hg.1 d hd) (hsize d hd) s (by linarith) hs10
    have hC := wuSingularSeries_pos _ (Nat.mul_pos (hg.1 d hd) (show 0 < N by omega))
    have hl := log_pos hq
    have hs0 : 0 < s := by linarith
    have hM : 0 < 2*s*wuSingularSeries (d*N)/(exp eulerMascheroniConstant*log ((N : ℝ)^(1/2-δ)/d)) := by
      positivity
    have hv : localSieveProduct (d*N) (wuLocalCutoff N δ d s) ≤
        (1+e)*(2*s*wuSingularSeries (d*N)/(exp eulerMascheroniConstant*log ((N : ℝ)^(1/2-δ)/d))) := by
      apply (div_le_iff₀ hM).mp
      linarith [(abs_le.mp hn).2]
    have hF : 0 ≤ jr1965F s+exp eulerMascheroniConstant*e/2 := by
      exact add_nonneg (jr1965F_pos hs0).le (by positivity)
    have hb := canonical_upper_bounded_normalization_budget (by linarith : 1 ≤ s) hs10 hC.le hl he0.le he1
    change _ ≤ (wuUpperCoefficient s+15*e)*(4*wuSingularSeries (d*N)/log ((N : ℝ)^(1/2-δ)/d)) at hb
    exact hu.trans ((mul_le_mul_of_nonneg_left hv hF).trans (hb.trans
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity))))
  unfold convolutionRosserMain boxTheta
  rw [mul_sum,mul_sum]
  apply sum_le_sum
  intro d hd
  have h := mul_le_mul_of_nonneg_left (hp d hd)
    (mul_nonneg (Nat.cast_nonneg (convolutionCoeff W d)) (div_nonneg hli (Nat.cast_nonneg (Nat.totient d))))
  convert h using 1 <;> ring

end

end HighFull

end

section

-- Source: HighFullActual

namespace HighFull

open Finset Real Filter Wu2008DoubleSieve HighTheta HighBoxRecovery

open scoped Classical Topology

noncomputable section

theorem original_inserted_upper {δ ε : ℝ}
    (hδ : 0 < δ) (hδhi : δ ≤ 50*highEta) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N → ∀ Δ : ℝ,
      1+log (N : ℝ)^(-4 : ℝ) ≤ Δ → Δ < 1+2*log (N : ℝ)^(-4 : ℝ) →
      ∀ V : Fin 2 → ℝ, (∀ j, (N : ℝ)^(100/1327 : ℝ) ≤ V j) → OriginalRectangles N V →
      ∀ s : ℝ, 3/2 ≤ s → s ≤ 10 →
      let claim := fun {i : ℕ} (W : Fin i → Finset ℕ) =>
        HighCross.rosserUpper N δ s W ≤
          (wuUpperCoefficient s+ε)*boxTheta N ((N : ℝ)^(1/2-δ)) W+C*N/log (N : ℝ)^(18 : ℝ) ∧
        wuBoxPhi N δ W s ≤
          (wuUpperCoefficient s+ε)*boxTheta N ((N : ℝ)^(1/2-δ)) W+C*N/log (N : ℝ)^(18 : ℝ)
      claim (convolutionWuWindows N Δ V) ∧
        ∀ U : ℝ, ActualInsertion N δ Δ U V → claim (convolutionWuWindows N Δ (Fin.cons U V)) := by
  have hη : 0 < highEta := by norm_num [highEta]
  obtain ⟨T0,_,hm⟩ := main_upper hδ.le hη hε
  obtain ⟨C,hC,T1,hBV⟩ := convolution_bombieri_vinogradov 3 hη hδ (show (0 : ℝ)<18 by norm_num)
  obtain ⟨T2,hsmall⟩ := eventually_atTop.mp delta_eventually_small
  refine ⟨C,hC,max 4 (max T0 (max T1 T2)),le_max_left _ _,?_⟩
  intro N hN he Δ hlo hhi V hV hr s hs hs10
  have hN4 : 4 ≤ N := (le_max_left _ _).trans hN
  have hN0 := (le_max_left T0 _).trans ((le_max_right 4 _).trans hN)
  have hN12 := (le_max_right T0 _).trans ((le_max_right 4 _).trans hN)
  have hN1 := (le_max_left T1 T2).trans hN12
  have hN2 := (le_max_right T1 T2).trans hN12
  obtain ⟨hΔ,hΔhi⟩ := hsmall N hN2 Δ hlo hhi
  have consume : ∀ {i : ℕ} (W : Fin i → Finset ℕ), i ≤ 3 →
      (∀ j p, p ∈ W j → p.Prime ∧ p.Coprime N ∧ (N : ℝ)^highEta ≤ p) →
      (∀ d ∈ boxConvolutionSupport W, (d : ℝ) ≤ (N : ℝ)^(1/2-δ-10*highEta)) →
      HighCross.rosserUpper N δ s W ≤
        (wuUpperCoefficient s+ε)*boxTheta N ((N : ℝ)^(1/2-δ)) W+C*N/log (N : ℝ)^(18 : ℝ) ∧
      wuBoxPhi N δ W s ≤
        (wuUpperCoefficient s+ε)*boxTheta N ((N : ℝ)^(1/2-δ)) W+C*N/log (N : ℝ)^(18 : ℝ) := by
    intro i W hi hW hsize
    have hmain := hm N hN0 he i W (fun j p hp => (hW j p hp).1) hsize s hs hs10
    have hAP := hBV N hN1 i hi W hW
    have hR : HighCross.rosserUpper N δ s W ≤
        (wuUpperCoefficient s+ε)*boxTheta N ((N : ℝ)^(1/2-δ)) W+C*N/log (N : ℝ)^(18 : ℝ) := by
      exact add_le_add hmain hAP
    have hg := HighCross.support_admission W (show 2 ≤ N by omega) hη
      (fun j p hp => (hW j p hp).1) hsize
    exact ⟨hR,(HighCross.rosser_upper W hg.2 (by linarith)).trans hR⟩
  have hg := original_box_geometry (show 2 ≤ N by omega) hδhi hΔ hΔhi hV hr
  refine ⟨consume _ (by norm_num)
    (fun j p hp => ⟨(hg.1 j p hp).1,(mem_convolutionWuWindows.mp hp).2.1,(hg.1 j p hp).2⟩) hg.2,?_⟩
  intro U hu
  have hig := inserted_box_geometry (show 2 ≤ N by omega) hδhi hΔ hΔhi hV hr hu
  exact consume _ le_rfl
    (fun j p hp => ⟨(hig.1 j p hp).1,(mem_convolutionWuWindows.mp hp).2.1,(hig.1 j p hp).2⟩) hig.2

end

end HighFull

end

section

-- Source: InsertedO2Payment

namespace InsertedO2

open Finset Real Filter Wu2008DoubleSieve HighTheta HighBoxRecovery HighOmega2 HighO2Terminal

open scoped Classical Topology

open MathlibNt.SieveTheory.SingularSeries

noncomputable section

theorem inserted_AP_relative {δ ε : ℝ}
    (hδ : 0 < δ) (hδhi : δ ≤ 50*highEta) (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → ∀ Δ : ℝ,
      1+log (N : ℝ)^(-4 : ℝ) ≤ Δ → Δ < 1+2*log (N : ℝ)^(-4 : ℝ) →
      ∀ V : Fin 2 → ℝ, (∀ j, (N : ℝ)^(100/1327 : ℝ) ≤ V j) → OriginalRectangles N V →
      ∀ U : ℝ, ActualInsertion N δ Δ U V →
      0 ≤ boxTheta N ((N : ℝ)^(1/2-δ)) (convolutionWuWindows N Δ (Fin.cons U V)) ∧
      convolutionAPError N (convolutionModulusCutoff N δ)
        (Fin.cons (apPrimeCover N) (convolutionWuWindows N Δ (Fin.cons U V))) ≤
      ε*boxTheta N ((N : ℝ)^(1/2-δ)) (convolutionWuWindows N Δ (Fin.cons U V)) := by
  have hη : 0 < highEta := by norm_num [highEta]
  obtain ⟨C,hC,T0,hT04,hAP⟩ := inserted_AP_paid hδ hδhi
  obtain ⟨T1,hmass⟩ := wu_boxConvolution_mass_bounds 3 hη
  obtain ⟨T2,hsmall⟩ := eventually_atTop.mp delta_eventually_small
  let c : ℝ := 2*liuUniversalProduct*(1/12 : ℝ)^3
  have hc : 0 < c := by dsimp [c]; have := liuUniversalProduct_pos; positivity
  obtain ⟨T3,hlogBudget⟩ := eventually_atTop.mp
    ((tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (max 1 (C/(ε*c)))))
  refine ⟨max T0 (max T1 (max T2 T3)),hT04.trans (le_max_left _ _),?_⟩
  intro N hN Δ hlo hhi V hV hr U hU
  have hN0 : T0 ≤ N := by omega
  have hN1 : T1 ≤ N := by omega
  have hN2 : T2 ≤ N := by omega
  have hN3 : T3 ≤ N := by omega
  have hN4 := hT04.trans hN0
  obtain ⟨hΔ,hΔhi⟩ := hsmall N hN2 Δ hlo hhi
  have hg := inserted_box_geometry (show 2 ≤ N by omega) hδhi hΔ hΔhi hV hr hU
  have hend := inserted_endpoints (show 2 ≤ N by omega) hδ.le hδhi hΔ hΔhi hV hr hU
  have hlog : 0 < log (N : ℝ) := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1)
    ((le_max_left _ _).trans (hlogBudget N hN3))
  have htheta : c*N/log N^17 ≤
      boxTheta N ((N : ℝ)^(1/2-δ)) (convolutionWuWindows N Δ (Fin.cons U V)) := by
    have hm := (hmass N hN1 3 le_rfl Δ hlo hhi (Fin.cons U V) hend.1 hend.2).1
    have hw := mul_le_mul_of_nonneg_left hm
      (show 0 ≤ 2*liuUniversalProduct*N/log N^2 by have := liuUniversalProduct_pos; positivity)
    have ht := theta_from_actual_support _ hN4 hδ.le hη (fun j p hp => (hg.1 j p hp).1) hg.2
    calc
      _ = 2*liuUniversalProduct*N/log N^2*((1/12 : ℝ)^3/log N^(5*3)) := by dsimp [c]; ring
      _ ≤ _ := hw.trans ht
  have hb : C/log N ≤ ε*c := by
    apply (div_le_iff₀ hlog).mpr
    have hh := (div_le_iff₀ (show 0 < ε*c by positivity)).mp
      ((le_max_right _ _).trans (hlogBudget N hN3))
    dsimp only [Function.comp_apply] at hh
    nlinarith
  refine ⟨(by positivity : 0 ≤ c*N/log N^17).trans htheta,?_⟩
  calc
    _ ≤ C*N/log (N : ℝ)^(18 : ℝ) := hAP N hN0 Δ hlo hhi V hV hr U hU
    _ = (C/log N)*((N : ℝ)/log N^17) := by norm_num; ring
    _ ≤ (ε*c)*((N : ℝ)/log N^17) := mul_le_mul_of_nonneg_right hb (by positivity)
    _ = ε*(c*N/log N^17) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left htheta hε.le

end

end InsertedO2

end

section

-- Source: HighO2TerminalScalar

namespace HighO2Terminal

open Real Wu2008DoubleSieve

open scoped Interval

noncomputable section

theorem logCoefficient_monotone (ε : ℝ) : Monotone (logCoefficient ε) := by
  intro x y hxy
  dsimp [logCoefficient]
  apply sub_le_sub_right
  exact log_le_log (by have := le_max_left (2 : ℝ) x; linarith)
    (sub_le_sub_right (max_le_max_left 2 hxy) 1)

theorem logCoefficient_bounded {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1) :
    ∀ u ∈ Set.Icc (1 : ℝ) 10, |logCoefficient ε u| ≤ 11 := by
  intro u hu
  have hmlo : 2 ≤ max 2 u := le_max_left _ _
  have hmhi : max 2 u ≤ 10 := max_le (by norm_num) hu.2
  have hlog0 : 0 ≤ log (max 2 u-1) := log_nonneg (by linarith)
  have hloghi := log_le_sub_one_of_pos (show 0 < max 2 u-1 by linarith)
  dsimp [logCoefficient]
  rw [abs_le]
  constructor <;> linarith

theorem kernel_integral_le {s t : ℝ}
    (hs : 2 ≤ s) (hst : s ≤ t) (ht : 3 ≤ t) (ht5 : t ≤ 5) :
    (∫ u in (1-1/s)..(1-1/t), (1 : ℝ)/(u*(1-u))) ≤ 10 := by
  have hab : 1-1/s ≤ 1-1/t :=
    sub_le_sub_left (one_div_le_one_div_of_le (by linarith) hst) 1
  have hint := omega2_integral_intervalIntegrable
    (f := fun _ => (1 : ℝ)) (fun _ _ _ _ _ => le_rfl) hs hst ht ht5
  have hm : (∫ u in (1-1/s)..(1-1/t), (1 : ℝ)/(u*(1-u))) ≤
      ∫ _u in (1-1/s)..(1-1/t), (10 : ℝ) := by
    apply intervalIntegral.integral_mono_on hab hint intervalIntegrable_const
    intro u hu
    have hh := omega2_integral_domain hs hst ht ht5 (by rwa [Set.uIcc_of_le hab])
    have hden : 1/10 ≤ u*(1-u) := by
      have := mul_le_mul hh.1 (show (1 : ℝ)/5 ≤ 1-u by linarith [hh.2.1])
        (by norm_num : (0 : ℝ) ≤ 1/5) (by linarith [hh.1] : 0 ≤ u)
      nlinarith
    exact (div_le_iff₀ (show 0 < u*(1-u) by linarith)).mpr (by linarith)
  rw [intervalIntegral.integral_const] at hm
  simp only [smul_eq_mul] at hm
  have hsi : 1/s ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) hs
  have hti : 0 ≤ 1/t := by positivity
  linarith

theorem log_integral_slack {ε s t : ℝ} (hε : 0 ≤ ε)
    (hs : 2 ≤ s) (hst : s ≤ t) (ht : 3 ≤ t) (ht5 : t ≤ 5) (hc : 2 ≤ t-t/s) :
    (∫ u in (1-1/s)..(1-1/t), log (t*u-1)/(u*(1-u))) - 40*ε ≤
      ∫ u in (1-1/s)..(1-1/t), logCoefficient ε (t*u)/(u*(1-u)) := by
  have hf := omega2_integral_intervalIntegrable ((logCoefficient_monotone 0).monotoneOn _) hs hst ht ht5
  have hk := omega2_integral_intervalIntegrable
    (f := fun _ => (1 : ℝ)) (fun _ _ _ _ _ => le_rfl) hs hst ht ht5
  have heq : (∫ u in (1-1/s)..(1-1/t), logCoefficient ε (t*u)/(u*(1-u))) =
      (∫ u in (1-1/s)..(1-1/t), logCoefficient 0 (t*u)/(u*(1-u))) -
      4*ε*(∫ u in (1-1/s)..(1-1/t), (1 : ℝ)/(u*(1-u))) := by
    rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_sub hf (hk.const_mul (4*ε))]
    apply intervalIntegral.integral_congr
    intro u _
    dsimp [logCoefficient]
    ring
  have hlog : (∫ u in (1-1/s)..(1-1/t), logCoefficient 0 (t*u)/(u*(1-u))) =
      ∫ u in (1-1/s)..(1-1/t), log (t*u-1)/(u*(1-u)) := by
    apply intervalIntegral.integral_congr
    intro u hu
    have hp := omega2_canonical_parameter_mem hs hst ht5 hc hu
    simp only [logCoefficient,max_eq_right hp.1,mul_zero,sub_zero]
  rw [heq,hlog]
  nlinarith [mul_le_mul_of_nonneg_left (kernel_integral_le hs hst ht ht5) (show 0 ≤ 4*ε by positivity)]

end

end HighO2Terminal

end

section

-- Source: InsertedO2Quadrature

namespace InsertedO2

open Finset Real Filter Wu2008DoubleSieve HighTheta HighBoxRecovery HighOmega2 HighO2Terminal

open scoped Classical Topology Interval

open AnalyticNumberTheory.LargeSieve.Bombieri1965Richert418

noncomputable section

theorem selected_integral {δ ε : ℝ} (hδ : 0 ≤ δ) (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → ∀ i : ℕ,
      ∀ W : Fin i → Finset ℕ, (∀ j p, p ∈ W j → p.Prime) →
      (∀ d ∈ boxConvolutionSupport W, (d : ℝ) ≤ (N : ℝ)^(1/2-δ-10*highEta)) →
      ∀ f : ℝ → ℝ, MonotoneOn f (Set.Icc 1 10) →
      (∀ u ∈ Set.Icc (1 : ℝ) 10, |f u| ≤ 11) →
      ∀ s t : ℝ, 2 ≤ s → s ≤ t → 3 ≤ t → t ≤ 5 →
      |reboxingPrimeSum true N δ s t W (fun d p => f (ratio N d p δ t)) -
        (∫ u in (1-1/s)..(1-1/t), f (t*u)/(u*(1-u))) *
          boxTheta N ((N : ℝ)^(1/2-δ)) W| ≤
      ε * boxTheta N ((N : ℝ)^(1/2-δ)) W := by
  obtain ⟨T,hT4,hfibre⟩ := selected_fibre_integral hε
  refine ⟨T,hT4,?_⟩
  intro N hN i W hW hsize f hf hfb s t hs hst ht ht5
  have hN4 := hT4.trans hN
  let Q := (N : ℝ)^(1/2-δ)
  let I := ∫ u in (1-1/s)..(1-1/t), f (t*u)/(u*(1-u))
  let w := fun d : ℕ => (convolutionCoeff W d : ℝ)*wuSingularSeries (d*N)/((Nat.totient d : ℝ)*log (Q/d))
  have hpos : ∀ d ∈ boxConvolutionSupport W, 0 < d :=
    fun d hd => boxConvolutionSupport_pos (fun j p hp => (hW j p hp).pos) hd
  have hg := fun d hd => residual_level (show 2 ≤ N by omega) hδ (hpos d hd) (hsize d hd)
  have hpoint : ∀ d ∈ boxConvolutionSupport W,
      |(∑ p ∈ primeWindow (d*N) (wuLocalCutoff N δ d t) (wuLocalCutoff N δ d s),
        f (ratio N d p δ t)/(((p : ℝ)-2)*(1-log (p : ℝ)/log (Q/d)))) - I| ≤ ε := by
    intro d hd
    exact hfibre N hN d (hpos d hd) (hg d hd).1 (Q/d) (hg d hd).2.1 f hf hfb s t hs hst ht ht5
  have hw : ∀ d ∈ boxConvolutionSupport W, 0 ≤ w d := by
    intro d hd
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (wuSingularSeries_pos _ (Nat.mul_pos (hpos d hd) (by omega))).le)
      (mul_nonneg (Nat.cast_nonneg _) (log_pos (hg d hd).2.2).le)
  have hli : 0 ≤ 4*logarithmicIntegral N := mul_nonneg (by norm_num)
    ((by positivity : (0 : ℝ) ≤ N/(2*log N)).trans (box_trueLi_lower hN4))
  change |4*logarithmicIntegral N*(∑ d ∈ boxConvolutionSupport W, w d *
      ∑ p ∈ primeWindow (d*N) (wuLocalCutoff N δ d t) (wuLocalCutoff N δ d s),
        f (ratio N d p δ t)/(((p : ℝ)-2)*(1-log (p : ℝ)/log (Q/d)))) -
      I*(4*logarithmicIntegral N*∑ d ∈ boxConvolutionSupport W, w d)| ≤
    ε*(4*logarithmicIntegral N*∑ d ∈ boxConvolutionSupport W, w d)
  rw [mul_left_comm I,← mul_sub,abs_mul,abs_of_nonneg hli,mul_left_comm ε]
  apply mul_le_mul_of_nonneg_left _ hli
  rw [mul_comm I,sum_mul,← sum_sub_distrib]
  simp only [← mul_sub]
  calc
    _ ≤ ∑ d ∈ boxConvolutionSupport W, |w d*((∑ p ∈ primeWindow (d*N)
        (wuLocalCutoff N δ d t) (wuLocalCutoff N δ d s),
        f (ratio N d p δ t)/(((p : ℝ)-2)*(1-log (p : ℝ)/log (Q/d))))-I)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ boxConvolutionSupport W, w d*ε := by
      apply sum_le_sum
      intro d hd
      rw [abs_mul,abs_of_nonneg (hw d hd)]
      exact mul_le_mul_of_nonneg_left (hpoint d hd) (hw d hd)
    _ = _ := by rw [← sum_mul,mul_comm]

end

end InsertedO2

end
