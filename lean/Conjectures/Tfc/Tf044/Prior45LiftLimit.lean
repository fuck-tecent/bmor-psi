import Conjectures.Tfc.Tf044.Prior041Profiles
import Conjectures.Tfc.Tf039.CriticalProfileAttainment
import Conjectures.Tfc.Tf039.CriticalProfileFiniteAlpha
import Conjectures.Tfc.Tf039.CriticalProfileDensityEuler
import Conjectures.Tfc.Tf039.CriticalProfileConcentration

-- Adapted from Goldbach Proofs Tf045.LiftCompact (Apache-2.0).
section Prior45LiftCompact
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
  have raw : Tf44Prior041.Selection033.Raw p u := ⟨hun,hum,hu2,hmp,by rw [hM]; norm_num,hi⟩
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
end Prior45LiftCompact

-- Adapted from Goldbach Proofs Tf045.LiftCore (Apache-2.0).
section Prior45LiftCore
open TfcTf000 TfcTf000.CriticalProfile MeasureTheory Filter Topology

namespace TF45
variable {N : ℕ} {p α r : ℝ} {f g : Profile N}

private theorem liftPairSub (f g u : Profile N) (hf : MemLp f 2 (lebesgue N))
    (hg : MemLp g 2 (lebesgue N)) (hu : MemLp u 2 (lebesgue N)) :
    l2Pairing (g - u) f = l2Pairing g f - l2Pairing u f := by
  have hg' : Integrable (fun x => g x * f x) (lebesgue N) := by
    simpa only [Pi.sub_apply, sub_zero] using AlphaZero.crossCorrelation_integrable hg hf (0 : Space N)
  have hu' : Integrable (fun x => u x * f x) (lebesgue N) := by
    simpa only [Pi.sub_apply, sub_zero] using AlphaZero.crossCorrelation_integrable hu hf (0 : Space N)
  simp only [l2Pairing, Pi.sub_apply, sub_mul, integral_sub hg' hu']

theorem liftPairSelf {m : ℝ} (hf : DensityClass N m f) : l2Pairing f f = 1 := by
  simpa only [l2Pairing, massL2, sq_abs, ← pow_two] using hf.moment_two

theorem liftPairMass {m : ℝ} (hf : DensityClass N m f) (hg : DensityClass N m g) :
    massL2 (g - f) = 2 - 2 * l2Pairing g f := by
  rw [massL2_sub_eq_error_pairing hg.memLp_two hf.memLp_two, hg.moment_two, hf.moment_two,
    liftPairSub f g f hf.memLp_two hg.memLp_two hf.memLp_two, liftPairSelf hf]
  ring

private theorem liftPairLimit (hN : 1 ≤ N) {m : ℝ} {u : Profile N} {v : ℕ → Profile N}
    (hf : DensityClass N m f) (hc : ∀ n, DensityClass N m (v n))
    (hu : MemLp u 2 (lebesgue N)) (hM : massL2 u ≤ 1)
    (hExt : ∀ d : ℝ, 0 < d → Tendsto (fun n => exteriorL2Error d (v n) u) atTop (𝓝 0)) :
    Tendsto (fun n => l2Pairing (v n) f) atTop (𝓝 (l2Pairing u f)) := by
  have h := (density_error_pairing_tendsto_zero hN (fun n => (hc n).memLp_two)
    (fun n => (hc n).moment_two) hu hM hf.memLp_two hExt).add_const (l2Pairing u f)
  rw [zero_add] at h
  exact h.congr' (Eventually.of_forall fun n => by
    rw [liftPairSub f (v n) u hf.memLp_two (hc n).memLp_two hu, sub_add_cancel])

private theorem liftDomains (hN : 1 ≤ N) (hp : 1 < p) :
    ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < a ∧ a < (N : ℝ) ∧ a < (N : ℝ)*(p-1) := by
  have hn : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N from hN)
  exact eventually_mem_nhdsWithin.and
    (((gt_mem_nhds hn).filter_mono nhdsWithin_le_nhds).and
      ((gt_mem_nhds (mul_pos hn (sub_pos.mpr hp))).filter_mono nhdsWithin_le_nhds))

theorem liftGap (hN : 1 ≤ N) (hp : 1 < p) (hp2 : p < 2)
    (hf : IsGlobalMaximizer N (2 / p) f)
    (hi : ∀ u : Profile N, CenteredRadial u →
      IsGlobalMaximizer N (2/p) u → massL2 (u-f) ≤ 2*r → u =ᵐ[lebesgue N] f)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ v : Profile N, DensityClass N (2/p) v → CenteredRadial v →
      1-r < l2Pairing v f → rieszDensityEnergy N a f ≤ rieszDensityEnergy N a v →
      1-δ < l2Pairing v f := by
  classical
  by_contra! bad
  obtain ⟨a, ha, hv⟩ := exists_seq_forall_of_frequently (bad.and_eventually (liftDomains hN hp))
  choose v hc hr hb he hd using fun n => (hv n).1
  obtain ⟨σ, hσ, u, hu, hmu, hs⟩ := valueCompact hN hp hp2 hf (ha.mono_right nhdsWithin_le_nhds)
    (fun n => (hv n).2.1) (fun n => (hv n).2.2.1) (fun n => (hv n).2.2.2) hc hr he
  have ext (d : ℝ) (_hd : 0 < d) :
      Tendsto (fun n => exteriorL2Error d (v (σ n)) u) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs
      (fun n => massL2_nonneg _) (fun n => ?_)
    exact massL2_indicator_le ((hc (σ n)).memLp_two.sub hmu.1.memLp_two) (exteriorSet_measurable N d)
  have lim := liftPairLimit hN hf.1 (fun n => hc (σ n)) hmu.1.memLp_two hmu.1.moment_two.le ext
  have low := ge_of_tendsto' lim (fun n => (hb (σ n)).le)
  have high := le_of_tendsto' lim (fun n => hd (σ n))
  have hEq := hi u hu hmu (by rw [liftPairMass hf.1 hmu.1]; linarith)
  have hh : l2Pairing u f = l2Pairing f f :=
    integral_congr_ae (hEq.mono fun x hx => congrArg (· * f x) hx)
  rw [hh, liftPairSelf hf.1] at high
  linarith

-- The restoration argument adapts TF039 CriticalProfileDensityGauge to the relative maximum.
private theorem liftRestore (hN : 1 ≤ N) (hp : 1 < p) (ha : 0 < α)
    (haN : α < (N : ℝ)) (hac : α < (N : ℝ) * (p-1)) {rho : Profile N}
    (hnn : NonnegativeAE rho) (hm : MemLp rho (ENNReal.ofReal (2/p)) (lebesgue N))
    (hA : localLq (2/p) rho ≤ 1) (h2 : MemLp rho 2 (lebesgue N)) (hB : massL2 rho ≤ 1)
    (hD : 0 < rieszDensityEnergy N α rho)
    (hcomp : DensityClass N (2/p) (densityGauge p α rho) →
      rieszDensityEnergy N α (densityGauge p α rho) ≤ rieszDensityEnergy N α rho) :
    DensityClass N (2/p) rho := by
  obtain ⟨hApos, hBpos, htau, hrestored⟩ := densityGauge_data hN hp ha haN hac hnn hm h2 hD
  have hbound := hcomp htau
  rw [hrestored] at hbound
  suffices localLq (2/p) rho = 1 ∧ massL2 rho = 1 from ⟨hnn, hm, h2, this.1, this.2⟩
  have hdenpos := AlphaZero.criticalTrialDenominator_pos N p hApos hBpos α
  have hdenge : 1 ≤ AlphaZero.criticalTrialDenominator N p (localLq (2 / p) rho) (massL2 rho) α := by
    have hmul := (div_le_iff₀ hdenpos).mp hbound
    nlinarith
  have hparams := criticalParameters_isAdmissible hN hp ha haN hac
  have heA : 0 < p * α / ((N : ℝ) * (p - 1)) := by
    rw [← AlphaZero.critical_massExponent hN hp α]
    exact AlphaZero.massExponent_pos hparams
  have heB : 0 < 1 - α / ((N : ℝ) * (p - 1)) := by
    rw [← AlphaZero.critical_localExponent hN hp α]
    exact AlphaZero.localExponent_pos hparams
  have hAle := Real.rpow_le_one hApos.le hA heA.le
  have hBle := Real.rpow_le_one hBpos.le hB heB.le
  constructor
  · apply le_antisymm hA
    by_contra hnot
    have hAlt : localLq (2 / p) rho < 1 := lt_of_not_ge hnot
    have hpowlt := Real.rpow_lt_one hApos.le hAlt heA
    have hdenlt : AlphaZero.criticalTrialDenominator N p (localLq (2 / p) rho) (massL2 rho) α < 1 := by
      calc
        _ ≤ localLq (2 / p) rho ^ (p * α / ((N : ℝ) * (p - 1))) * 1 :=
          mul_le_mul_of_nonneg_left hBle (Real.rpow_nonneg hApos.le _)
        _ < 1 := by simpa only [mul_one] using hpowlt
    exact hdenlt.not_ge hdenge
  · apply le_antisymm hB
    by_contra hnot
    have hBlt : massL2 rho < 1 := lt_of_not_ge hnot
    have hpowlt := Real.rpow_lt_one hBpos.le hBlt heB
    have hdenlt : AlphaZero.criticalTrialDenominator N p (localLq (2 / p) rho) (massL2 rho) α < 1 := by
      calc
        _ ≤ 1 * massL2 rho ^ (1 - α / ((N : ℝ) * (p - 1))) :=
          mul_le_mul_of_nonneg_right hAle (Real.rpow_nonneg hBpos.le _)
        _ < 1 := by simpa only [one_mul] using hpowlt
    exact hdenlt.not_ge hdenge

private theorem liftSequence (hN : 1 ≤ N) (hp : 1 < p) (ha : 0 < α)
    (haN : α < (N : ℝ)) (hac : α < (N : ℝ)*(p-1))
    (hf : DensityClass N (2/p) f) (hr : CenteredRadial f) (hr0 : 0 < r)
    (improve : ∀ {g : Profile N}, DensityClass N (2/p) g → 1-r < l2Pairing g f →
      ∀ {ε : ℝ}, 0 < ε → ∃ u : Profile N, DensityClass N (2/p) u ∧ CenteredRadial u ∧
        1-r < l2Pairing u f ∧ rieszDensityEnergy N α g - ε < rieszDensityEnergy N α u) :
    ∃ L : ℝ, (∀ v : Profile N, DensityClass N (2/p) v → 1-r < l2Pairing v f →
      rieszDensityEnergy N α v ≤ L) ∧ ∃ g : ℕ → Profile N,
      (∀ n, DensityClass N (2/p) (g n)) ∧ (∀ n, CenteredRadial (g n)) ∧
      (∀ n, 1-r < l2Pairing (g n) f) ∧
      (∀ n, rieszDensityEnergy N α f ≤ rieszDensityEnergy N α (g n)) ∧
      Tendsto (fun n => rieszDensityEnergy N α (g n)) atTop (𝓝 L) := by
  let D := rieszDensityEnergy N α
  let S := {d : ℝ | ∃ v : Profile N, DensityClass N (2/p) v ∧ 1-r < l2Pairing v f ∧ D v = d}
  have hff : 1-r < l2Pairing f f := by rw [liftPairSelf hf]; linarith
  have hne : S.Nonempty := ⟨D f, f, hf, hff, rfl⟩
  have hb : BddAbove S := (unit_density_energy_values_bddAbove hN hp ha haN hac).mono
    (by rintro d ⟨v, hv, _, rfl⟩; exact ⟨v, hv, rfl⟩)
  have hu (v : Profile N) (hv : DensityClass N (2/p) v) (h : 1-r < l2Pairing v f) :
      D v ≤ sSup S := le_csSup hb ⟨v, hv, h, rfl⟩
  have trial (n : ℕ) : ∃ u : Profile N, DensityClass N (2/p) u ∧ CenteredRadial u ∧
      1-r < l2Pairing u f ∧ D f ≤ D u ∧ sSup S - 1 / ((n : ℝ) + 1) ≤ D u := by
    let t := sSup S - 1 / ((n : ℝ) + 1)
    have ht : t < sSup S := sub_lt_self _ (by positivity)
    obtain ⟨d, ⟨v, hv, hvb, rfl⟩, hd⟩ := (lt_csSup_iff hb hne).mp ht
    obtain ⟨u, hc, hur, hub, huD⟩ := improve hv hvb (sub_pos.mpr hd)
    change D v - (D v - t) < D u at huD
    by_cases h : D f ≤ D u
    · exact ⟨u, hc, hur, hub, h, (show t ≤ D u by linarith)⟩
    · exact ⟨f, hf, hr, hff, le_rfl, (show t ≤ D f by linarith)⟩
  choose g hc hrad hball he hlow using trial
  refine ⟨sSup S, hu, g, hc, hrad, hball, he, ?_⟩
  have hl : Tendsto (fun n : ℕ => sSup S - 1 / ((n : ℝ) + 1)) atTop (𝓝 (sSup S)) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds hlow
    (fun n => hu (g n) (hc n) (hball n))

theorem localLiftCore {N : ℕ} (hN : 1 ≤ N) {p : ℝ} (hp : 1 < p) (hp2 : p < 2)
    {f : Profile N} (hf : IsGlobalMaximizer N (2 / p) f) (hr : CenteredRadial f)
    {r : ℝ} (hr0 : 0 < r) (hi : ∀ u : Profile N, CenteredRadial u →
      IsGlobalMaximizer N (2/p) u → massL2 (u-f) ≤ 2*r → u =ᵐ[lebesgue N] f)
    (restore : ∃ δ : ℝ, 0 < δ ∧ ∀ (α : ℝ), 0 < α → α < (N : ℝ) → α < (N : ℝ) * (p-1) →
      ∀ g : Profile N, NonnegativeAE g → MemLp g (ENNReal.ofReal (2/p)) (lebesgue N) →
      MemLp g 2 (lebesgue N) → 0 < rieszDensityEnergy N α g → localLq (2/p) g ≤ 1 →
      massL2 g ≤ 1 → 1 - δ ≤ l2Pairing g f → 1 - r < l2Pairing (densityGauge p α g) f)
    (improve : ∀ {α : ℝ}, 0 < α → α < (N : ℝ) → α < (N : ℝ)*(p-1) →
      ∀ {g : Profile N}, DensityClass N (2/p) g → 1-r < l2Pairing g f →
      ∀ {ε : ℝ}, 0 < ε → ∃ u : Profile N, DensityClass N (2/p) u ∧ CenteredRadial u ∧
        1-r < l2Pairing u f ∧ rieszDensityEnergy N α g - ε < rieszDensityEnergy N α u) :
    ∀ᶠ α : ℝ in 𝓝[>] 0, ∃ g : Profile N, Measurable g ∧ (∀ x, 0 ≤ g x) ∧
      DensityClass N (2/p) g ∧ CenteredRadial g ∧ 1-r < l2Pairing g f ∧
      ∀ v : Profile N, DensityClass N (2/p) v → 1-r < l2Pairing v f →
        rieszDensityEnergy N α v ≤ rieszDensityEnergy N α g := by
  obtain ⟨δ,hδ,hrestore⟩ := restore
  let t := min δ (r/2)
  have ht : 0 < t := lt_min hδ (half_pos hr0)
  have htr : t < r := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hr0)
  have htd : t ≤ δ := min_le_left _ _
  filter_upwards [liftDomains hN hp, liftGap hN hp hp2 hf hi ht] with α hα hgap
  obtain ⟨ha,haN,hac⟩ := hα
  obtain ⟨L,hup,v,hc,hv,hb,he,hlim⟩ :=
    liftSequence hN hp ha haN hac hf.1 hr hr0 (improve ha haN hac)
  have hL : 0 < L := lt_of_lt_of_le (hf.1.rieszDensityEnergy_pos hN hp ha haN hac)
    (hup f hf.1 (by rw [liftPairSelf hf.1]; linarith))
  have hp0 := zero_lt_one.trans hp
  have hm : 2 / p < 2 := (div_lt_iff₀ hp0).mpr (by linarith)
  obtain ⟨σ,hσ,u,hur,hun,_,_,hum,hml,hu2,hml2,hext⟩ :=
    centered_density_sequence_exterior_subsequence hN (div_pos two_pos hp0) hm hc hv
  have hD := full_class_fixed_alpha_energy_tendsto_of_exterior hN hp ha haN hac
    (fun n => hc (σ n)) hun hum hu2 hml2 hext
  have hE : rieszDensityEnergy N α u = L :=
    tendsto_nhds_unique hD (hlim.comp hσ.tendsto_atTop)
  have hpos : 0 < rieszDensityEnergy N α u := hE.symm ▸ hL
  have lim := liftPairLimit hN hf.1 (fun n => hc (σ n)) hu2 hml2 hext
  have hclose : 1-t ≤ l2Pairing u f := ge_of_tendsto' lim fun n =>
    (hgap _ (hc (σ n)) (hv (σ n)) (hb (σ n)) (he (σ n))).le
  have hgauge := hrestore α ha haN hac u hun hum hu2 hpos hml hml2 (by linarith)
  have classU := liftRestore hN hp ha haN hac hun hum hml hu2 hml2 hpos
    (fun htau => (hup _ htau hgauge).trans hE.ge)
  obtain ⟨g,hgm,hgn,hgc,hug,hge⟩ := classU.exists_measurable_nonnegative_representative
  obtain ⟨U,hU,hUn,hUu⟩ := hur
  refine ⟨g,hgm,hgn,hgc,⟨U,hU,hUn,hug.symm.trans hUu⟩,?_,?_⟩
  · have hpair : l2Pairing u f = l2Pairing g f :=
      integral_congr_ae (hug.mono fun x hx => congrArg (· * f x) hx)
    linarith
  · intro w hw hbw
    rw [hge α, hE]
    exact hup w hw hbw

end TF45
end Prior45LiftCore

-- Adapted from Goldbach Proofs Tf045.LiftLimit (Apache-2.0).
section Prior45LiftLimit
open TfcTf000 TfcTf000.CriticalProfile MeasureTheory Filter Topology

namespace TF45

theorem localLiftLimit {N : ℕ} (hN : 1 ≤ N) {p : ℝ} (hp : 1 < p) (hp2 : p < 2)
    {f : Profile N} (hf : IsGlobalMaximizer N (2 / p) f)
    {r : ℝ} (hi : ∀ u : Profile N, CenteredRadial u →
      IsGlobalMaximizer N (2/p) u → massL2 (u-f) ≤ 2*r → u =ᵐ[lebesgue N] f)
    {α : ℕ → ℝ} {g : ℕ → Profile N} (ha : Tendsto α atTop (𝓝[>] 0))
    (hclass : ∀ᶠ n in atTop, DensityClass N (2/p) (g n) ∧ CenteredRadial (g n) ∧
      1-r < l2Pairing (g n) f ∧ rieszDensityEnergy N (α n) f ≤ rieszDensityEnergy N (α n) (g n)) :
    Tendsto (fun n => massL2 (g n - f)) atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun b hb => Eventually.of_forall fun n =>
    hb.trans_le (massL2_nonneg _), ?_⟩
  intro b hb
  filter_upwards [ha.eventually (liftGap hN hp hp2 hf hi (half_pos hb)), hclass] with n hn hc
  have hl := hn (g n) hc.1 hc.2.1 hc.2.2.1 hc.2.2.2
  rw [liftPairMass hf.1 hc.1]
  linarith

end TF45
end Prior45LiftLimit
