import Conjectures.Tfc.Tf052.Prior041Profiles
import Conjectures.Tfc.Tf039.CriticalProfileAttainment
import Conjectures.Tfc.Tf039.CriticalProfileFiniteAlpha

-- Adapted from Tf039.CriticalProfileMovingNear, using a fixed finite-near
-- comparison profile in place of the ball and no ground-state hypothesis.
open MeasureTheory Filter Topology Set TfcTf000 AlphaZero CriticalProfile
namespace TF45
private theorem nearCompare {N : ℕ} (hN : 1 ≤ N)
    {p : ℝ} (hp : 1 < p) {f : Profile N} (hf : IsGlobalMaximizer N (2/p) f) :
    ∃ C : ℝ, ∀ᶠ alpha : ℝ in 𝓝[>] (0 : ℝ), ∀ rho : Profile N,
      DensityClass N (2/p) rho → rieszDensityEnergy N alpha f ≤ rieszDensityEnergy N alpha rho →
        AlphaZero.nearTranslationIntegral alpha rho ≤ C := by
  let S := AlphaZero.sphereCoefficient N
  let a := AlphaZero.alphaZeroWindow N p
  let c0 := 1 / (2 * S)
  let lower := c0 / 2
  let upper := 1 / S + 1
  let B := |AlphaZero.criticalTailCost N p a 1| + 1
  let L := AlphaZero.criticalForm f - 1
  let A := AlphaZero.firstCoefficient N + 1
  have hS : 0 < S := AlphaZero.sphereCoefficient_pos hN
  have ha : 0 < a := AlphaZero.alphaZeroWindow_pos hN hp
  have hc0 : 0 < c0 := one_div_pos.mpr (mul_pos two_pos hS)
  have hlower : 0 < lower := half_pos hc0
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hcoef := AlphaZero.rieszConstant_div_alpha_tendsto hN
  have hnearcoef : Tendsto (fun alpha : ℝ => rieszConstant N alpha / (2 * alpha))
      (𝓝[>] (0 : ℝ)) (𝓝 c0) := by
    convert hcoef.div_const 2 using 1
    · funext alpha
      ring
    · dsimp only [c0, S]
      ring
  have hnearSmall : ∀ᶠ alpha : ℝ in 𝓝[>] (0 : ℝ),
      lower < rieszConstant N alpha / (2 * alpha) :=
    hnearcoef.eventually (lt_mem_nhds (half_lt_self hc0))
  have hfarSmall : ∀ᶠ alpha : ℝ in 𝓝[>] (0 : ℝ), rieszConstant N alpha / alpha < upper :=
    hcoef.eventually (gt_mem_nhds (lt_add_one (1 / S)))
  have hmassSmall : ∀ᶠ alpha : ℝ in 𝓝[>] (0 : ℝ),
      (AlphaZero.kernelMassFactor N alpha - 1) / alpha < A :=
    (AlphaZero.kernelMassFactor_first_order hN).eventually
      (gt_mem_nhds (lt_add_one (AlphaZero.firstCoefficient N)))
  have hballSmall : ∀ᶠ alpha : ℝ in 𝓝[>] (0 : ℝ),
      L < (AlphaZero.pairEnergy (rieszKernel N alpha) f
        f - 1) / alpha :=
    (full_class_pairEnergy_first_order_tendsto hN hp hf.1 hf.2.1).eventually
      (lt_mem_nhds (sub_lt_self (AlphaZero.criticalForm f) zero_lt_one))
  have hwindow : ∀ᶠ alpha : ℝ in 𝓝[>] (0 : ℝ), alpha < a :=
    (gt_mem_nhds ha).filter_mono nhdsWithin_le_nhds
  refine ⟨(A + upper * B - L) / lower, ?_⟩
  filter_upwards [self_mem_nhdsWithin, hwindow, hnearSmall, hfarSmall,
    hmassSmall, hballSmall] with alpha halpha hwindow hnearSmall hfarSmall hmassSmall hballSmall
  intro rho hclass hcompare
  have hparams := zeroParameters_isAdmissible hN hp (le_refl (2*p)) halpha hwindow.le
  have hDlower : L < (pairEnergy (rieszKernel N alpha) rho rho - 1) / alpha :=
    hballSmall.trans_le (div_le_div_of_nonneg_right (sub_le_sub_right hcompare 1) halpha.le)
  have hidentity := (pairEnergy_first_order_identity hN halpha hparams.alpha_lt_N
    hclass.memLp_two (hclass.riesz_pair_integrable hparams)).2
  rw [hclass.moment_two,mul_one] at hidentity
  have hfarAbs := (full_class_far_tail_bound hN hp hclass ha
    (AlphaZero.alphaZeroWindow_lt_N hN hp) (AlphaZero.alphaZeroWindow_lt_critical hN hp)
    hwindow.le (le_rfl : (1 : ℝ) ≤ 1)).2
  rw [criticalTailKernel_one] at hfarAbs
  have hfar : AlphaZero.farCorrelationIntegral alpha rho ≤ B :=
    (le_abs_self _).trans (hfarAbs.trans
      ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)))
  have hcoefPos : 0 < rieszConstant N alpha / alpha :=
    div_pos (rieszConstant_pos halpha hparams.alpha_lt_N) halpha
  have hfarProduct : (rieszConstant N alpha / alpha) * AlphaZero.farCorrelationIntegral alpha rho ≤
      upper * B :=
    (mul_le_mul_of_nonneg_left hfar hcoefPos.le).trans
      (mul_le_mul_of_nonneg_right hfarSmall.le hB)
  have hnear0 := AlphaZero.nearTranslationIntegral_nonneg alpha rho
  have hnearProduct : lower * AlphaZero.nearTranslationIntegral alpha rho ≤
      (rieszConstant N alpha / (2 * alpha)) * AlphaZero.nearTranslationIntegral alpha rho :=
    mul_le_mul_of_nonneg_right hnearSmall.le hnear0
  apply (le_div_iff₀ hlower).2
  linarith


theorem valueCompact {N : ℕ} (hN : 1 ≤ N) {p : ℝ} (hp : 1 < p) (_hp2 : p < 2)
    {f : Profile N} (hf : IsGlobalMaximizer N (2 / p) f)
    {α : ℕ → ℝ} {g : ℕ → Profile N} (ha : Tendsto α atTop (𝓝 (0 : ℝ)))
    (hpos : ∀ n, 0 < α n) (haN : ∀ n, α n < (N : ℝ))
    (hac : ∀ n, α n < (N : ℝ) * (p-1))
    (hc : ∀ n, DensityClass N (2/p) (g n)) (hr : ∀ n, CenteredRadial (g n))
    (he : ∀ n, rieszDensityEnergy N (α n) f ≤ rieszDensityEnergy N (α n) (g n)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ u : Profile N, CenteredRadial u ∧
      IsGlobalMaximizer N (2/p) u ∧ Tendsto (fun n => massL2 (g (σ n) - u)) atTop (𝓝 0) := by
  have hp0 := zero_lt_one.trans hp
  have hm : 2 / p < 2 := (div_lt_iff₀ hp0).mpr (by linarith)
  obtain ⟨σ,hσ,u,hur,hun,_,_,hum,hml,hu2,hml2,hext⟩ :=
    centered_density_sequence_exterior_subsequence hN (div_pos two_pos hp0) hm hc hr
  have ha' := ha.comp hσ.tendsto_atTop
  have hr' : Tendsto (α ∘ σ) atTop (𝓝[>] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨ha',Eventually.of_forall fun n => hpos (σ n)⟩
  obtain ⟨C,hC⟩ := nearCompare hN hp hf
  have hb : ∀ᶠ n in atTop, nearTranslationIntegral (α (σ n)) (g (σ n)) ≤ C := by
    filter_upwards [hr'.eventually hC] with n hn
    exact hn _ (hc (σ n)) (he (σ n))
  obtain ⟨hM,hs,hi,_⟩ := unit_density_no_concentration (f:=g ∘ σ) hN ha'
    (fun n => hpos (σ n)) (fun n => haN (σ n))
    (fun n => (hc (σ n)).memLp_two) (fun n => (hc (σ n)).moment_two) hu2 hml2 hext hb
  have hupp := unit_class_first_order_eventual_upper (f:=g ∘ σ) hN hp ha'
    (fun n => criticalParameters_isAdmissible hN hp (hpos (σ n)) (haN (σ n)) (hac (σ n)))
    (fun n => hc (σ n)) hu2 hM hun hi hs
  have hcomp : criticalForm f ≤ criticalForm u := by
    by_contra! hlt
    obtain ⟨z,hl,hh⟩ := exists_between hlt
    have hlim := (full_class_pairEnergy_first_order_tendsto hN hp hf.1 hf.2.1).comp hr'
    obtain ⟨i,h1,h2⟩ := ((hlim.eventually (lt_mem_nhds hh)).and
      (hupp (z-criticalForm u) (sub_pos.mpr hl))).exists
    rw [add_sub_cancel] at h2
    exact (not_lt_of_ge (div_le_div_of_nonneg_right
      (sub_le_sub_right (he (σ i)) 1) (hpos (σ i)).le)) (h2.trans h1)
  have hmp := partial_moment_pos hp0 hun hum hu2 hM
  have raw : Tf52Prior041.Selection033.Raw p u := ⟨hun,hum,hu2,hmp,by rw [hM]; norm_num,hi⟩
  have hc' := raw.compare hN hp hf
  rw [hM,div_one,Real.log_one] at hc'
  have hmeq : localLq (2/p) u = 1 := by
    refine le_antisymm hml ?_
    by_contra! hlt
    have hn : (0:ℝ) < N := by exact_mod_cast hN
    have hgain := div_pos (sub_pos.mpr (mul_neg_of_pos_of_neg hp0 (Real.log_neg hmp hlt)))
      (mul_pos hn (sub_pos.mpr hp))
    linarith
  refine ⟨σ,hσ,u,hur,⟨⟨hun,hum,hu2,hmeq,hM⟩,hi,?_⟩,hs⟩
  intro w hw
  refine (hf.2.2 w hw).trans ?_
  rw [extendedEnergy_eq_coe hf.2.1, extendedEnergy_eq_coe hi]
  exact_mod_cast hcomp

end TF45
