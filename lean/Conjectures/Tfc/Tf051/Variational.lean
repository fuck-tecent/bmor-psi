import Conjectures.Tfc.Tf051.Bounds

section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile
open scoped ENNReal
noncomputable section
namespace Tf051Proof

def CenterTrial {N : ℕ} (p n : ℝ) (f : Profile N) :=
    DensityClass N (2/p) f ∧ CenteredRadial f ∧ MemLp f (ENNReal.ofReal n) (lebesgue N)
end Tf051Proof
end
end

section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile
open scoped ENNReal
noncomputable section
namespace Tf051Proof


variable {N : ℕ} {p α n : ℝ} {f : Profile N}

theorem power_pos {r : ℝ} (hr : 0 < r) (hf : MemLp f (ENNReal.ofReal r) (lebesgue N))
    (hb : 0 < massL2 f) : 0 < localLq r f := by
  refine lt_of_le_of_ne (localLq_nonneg _ _) ?_
  intro hz
  have hh := (integral_eq_zero_iff_of_nonneg (fun x => Real.rpow_nonneg (abs_nonneg _) _)
    (finite_power_integrable hr hf)).mp hz.symm
  apply hb.ne'
  apply integral_eq_zero_of_ae
  filter_upwards [hh] with x hx
  have he := abs_eq_zero.mp ((Real.rpow_eq_zero (abs_nonneg (f x)) hr.ne').mp hx)
  simp [he]

theorem Raw.trunc_intK (hf : Raw p f)
    (hpar : (zeroParameters N p (2*p) α).IsAdmissible) :
    Tendsto (fun j => intK α (densityTruncation f j)) atTop (𝓝 (intK α f)) := by
  let _ : SFinite (lebesgue N) := by unfold lebesgue; infer_instance
  have hm j r := bounded_compact_memLp
    (densityTruncation_measurable hf.l2.aestronglyMeasurable j)
    (densityTruncation_bounds f j) (densityTruncation_zero_exterior f j) r
  have hn j : NonnegativeAE (densityTruncation f j) :=
    .of_forall fun x => (densityTruncation_bounds f j x).1
  have hi := partial_density_riesz_pair_integrable hpar hf.nn hf.lm hf.l2
  have hj j := partial_density_riesz_pair_integrable hpar (hn j) (hm j _) (hm j _)
  have he j := intK_pair hpar (hn j) (hm j _) (hm j _)
  have hfst := (Measure.quasiMeasurePreserving_fst
    (μ := lebesgue N) (ν := lebesgue N)).ae hf.nn
  have hsnd := (Measure.quasiMeasurePreserving_snd
    (μ := lebesgue N) (ν := lebesgue N)).ae hf.nn
  simp_rw [he,intK_pair hpar hf.nn hf.lm hf.l2]
  refine tendsto_integral_of_dominated_convergence _
    (fun j => (hj j).aestronglyMeasurable) hi ?_ ?_
  · intro j
    filter_upwards [hfst,hsnd] with z hz hz'
    have hk : 0 ≤ rieszKernel N α (z.1-z.2) := rieszKernel_nonneg hpar.alpha_pos hpar.alpha_lt_N _
    have h₁ := (densityTruncation_bounds f j z.1).1
    have h₂ := (densityTruncation_bounds f j z.2).1
    rw [pairIntegrand,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (mul_nonneg h₁ hk) h₂)]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (densityTruncation_le hz j) hk)
      (densityTruncation_le hz' j) h₂ (mul_nonneg hz hk)
  · filter_upwards [hfst,hsnd] with z hz hz'
    exact ((densityTruncation_point_tendsto hz).mul_const
      (rieszKernel N α (z.1-z.2))).mul (densityTruncation_point_tendsto hz')

theorem ratio_limit_of_three {F : ℕ → Profile N}
    (hA : 0 < localLq (2/p) f) (hB : 0 < localLq n f)
    (ha : Tendsto (fun j => localLq (2/p) (F j)) atTop (𝓝 (localLq (2/p) f)))
    (hb : Tendsto (fun j => localLq n (F j)) atTop (𝓝 (localLq n f)))
    (hc : Tendsto (fun j => intK α (F j)) atTop (𝓝 (intK α f))) :
    Tendsto (fun j => ratio (2/p) α n (F j)) atTop (𝓝 (ratio (2/p) α n f)) :=
  hc.div ((ha.rpow_const (.inl hA.ne')).mul (hb.rpow_const (.inl hB.ne')))
    (mul_pos (Real.rpow_pos_of_pos hA _) (Real.rpow_pos_of_pos hB _)).ne'

theorem Raw.compact_approx (hf : Raw p f) (hl : MemLp f (ENNReal.ofReal n) (lebesgue N))
    (hpar : (zeroParameters N p (2*p) α).IsAdmissible) (hn : 2 ≤ n) {r : ℝ}
    (hr : r < ratio (2/p) α n f) :
    ∃ (g : Profile N) (K : NNReal) (B R : ℝ), 0 ≤ R ∧ LipschitzWith K g ∧
      (∀ x, 0 ≤ g x ∧ g x ≤ B) ∧ (∀ x, R < ‖x‖ → g x = 0) ∧ r < ratio (2/p) α n g := by
  have hp : 0 < p := hpar.p_pos
  have hn' : 0 < n := by linarith
  have hm : 0 < 2/p := by positivity
  have hB := power_pos hn' hl hf.sq_pos
  have hA := densityTruncation_power_tendsto hm hf.nn hf.lm
  have hB' := densityTruncation_power_tendsto hn' hf.nn hl
  have ht := ratio_limit_of_three hf.mass_pos hB hA hB' (hf.trunc_intK hpar)
  obtain ⟨j,hj,hjA,hjB⟩ := ((ht.eventually_const_lt hr).and
    ((hA.eventually_const_lt hf.mass_pos).and (hB'.eventually_const_lt hB))).exists
  obtain ⟨G,hG,hb,hs,hl',_,he⟩ :=
    exists_bounded_compact_tests_moments_energy hpar.1 hpar.alpha_pos hpar.alpha_lt_N
      (by positivity : 0 ≤ (j:ℝ)+1) (by positivity : 0 ≤ (j:ℝ)+1)
      (densityTruncation_measurable hf.l2.aestronglyMeasurable j)
      (densityTruncation_bounds f j) (densityTruncation_zero_exterior f j)
  have hmem k e := compact_test_memLp (hG k).choose_spec.continuous (hs k) e
  have htr e := bounded_compact_memLp
    (densityTruncation_measurable hf.l2.aestronglyMeasurable j)
    (densityTruncation_bounds f j) (densityTruncation_zero_exterior f j) e
  have hi : Tendsto (fun k => intK α (G k)) atTop
      (𝓝 (intK α (densityTruncation f j))) := by
    rw [intK_pair hpar (.of_forall fun x => (densityTruncation_bounds f j x).1)
      (htr _) (htr _)]
    apply he.congr'
    filter_upwards with k
    exact (intK_pair hpar (.of_forall fun x => (hb k x).1) (hmem k _) (hmem k _)).symm
  have ht' := ratio_limit_of_three hjA hjB (hl' _ hm) (hl' _ hn') hi
  obtain ⟨k,hk⟩ := (ht'.eventually_const_lt hj).exists
  exact ⟨G k,(hG k).choose,(j:ℝ)+1,(j:ℝ)+1+2,by positivity,(hG k).choose_spec,hb k,hs k,hk⟩

end Tf051Proof
end
end

section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile
open scoped ENNReal
noncomputable section
namespace Tf051Proof


structure Window (N : ℕ) (p α t : ℝ) : Prop where
  hN : 2 ≤ N
  hp : 1 < p
  hp2 : p < 2
  ht : 0 ≤ t
  ha : 0 < α
  hw : α ≤ alphaZeroWindow N p

variable {N : ℕ} {p α t : ℝ} {f : Profile N}

theorem Window.hn (h : Window N p α t) : 1 ≤ N := le_trans (by decide : 1 ≤ 2) h.hN
theorem Window.hp0 (h : Window N p α t) : 0 < p := zero_lt_one.trans h.hp
theorem Window.hm (h : Window N p α t) : 0 < 2/p := div_pos two_pos h.hp0
theorem Window.hu (h : Window N p α t) : 2 ≤ 2+α*t :=
  le_add_of_nonneg_right (mul_nonneg h.ha.le h.ht)
theorem Window.haN (h : Window N p α t) : α < N := h.hw.trans_lt (alphaZeroWindow_lt_N h.hn h.hp)
theorem Window.hac (h : Window N p α t) : α < N*(p-1) :=
  h.hw.trans_lt (alphaZeroWindow_lt_critical h.hn h.hp)
theorem Window.crit (h : Window N p α t) :
    (zeroParameters N p (2*p) α).IsAdmissible :=
  zeroParameters_isAdmissible h.hn h.hp le_rfl h.ha h.hw

theorem Window.b_pos (h : Window N p α t) : 0 < bExp N (2/p) α (2+α*t) := by
  have hp' := h.hp0
  have hN' : 0 < (N:ℝ) := h.crit.N_pos_real
  have ht := h.hac
  have hu : 1+α/N < p := by
    rw [← lt_sub_iff_add_lt',div_lt_iff₀ hN']
    nlinarith
  apply div_pos (sub_pos.mpr _) (sub_pos.mpr (lt_of_lt_of_le _ h.hu))
  · rw [div_mul_eq_mul_div,div_lt_iff₀ hp']
    linarith
  · exact (div_lt_iff₀ hp').mpr (by linarith [h.hp])

theorem Window.ball (h : Window N p α t) : CenterTrial p (2+α*t) (ballTrial N) := by
  refine ⟨ball_density_class h.hn h.hm,centered_to_radial h.hn ?_ (ballTrial_nonnegativeAE N),
    ballTrial_memLp _ _⟩
  refine ⟨fun r => if r < unitRadius N then 1 else 0,?_,?_⟩
  · intro a _ b _ hab
    dsimp only
    split_ifs <;> linarith
  · filter_upwards with x
    simp only [ballTrial,TfcTf000.ballIndicator,Set.indicator,Metric.mem_ball,dist_zero_right]

theorem Window.ball_eq (h : Window N p α t) :
    ratio (2/p) α (2+α*t) (ballTrial N) = ballScore N α := by
  rw [ratio,h.ball.1.moment_m,ballTrial_localLq h.hn (zero_lt_two.trans_le h.hu),
    Real.one_rpow,Real.one_rpow,one_mul,div_one,
    intK_pair h.crit h.ball.1.nonnegative h.ball.1.memLp_m h.ball.1.memLp_two]
  rfl

theorem Window.moment (h : Window N p α t) (hf : CenterTrial p (2+α*t) f) :
    1 ≤ localLq (2+α*t) f := by
  have hp := h.hp
  have hq : 2*p ≤ p*(2+α*t) := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left h.hu h.hp0.le
  have hg := zeroParameters_isAdmissible h.hn hp hq h.ha h.hw
  have hcls : cls (2/p) (2+α*t) f := by
    refine ⟨hf.1.nonnegative,hf.1.memLp_m,hf.2.2,?_⟩
    intro hz
    have hx : massL2 f = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [hz] with x hx
      simp [hx]
    exact zero_ne_one (hx.symm.trans hf.1.moment_two)
  obtain ⟨v,hv,_,heq⟩ := cls_witness (α := α) hp h.hu hcls
  have he : f =ᵐ[lebesgue N] absPow p v := heq
  have ha := hf.1.moment_m
  have hb := hf.1.moment_two
  rw [localLq_congr_ae he,density_m_moment h.hp0] at ha
  rw [massL2_congr_ae he,density_massL2] at hb
  have hi := power_moment_interpolation hg hv (by linarith : 2 ≤ 2*p) hq
  change localLq (2*p) v ≤ interpolationWeight (p*(2+α*t)) (2*p)*massL2 v +
    (1-interpolationWeight (p*(2+α*t)) (2*p))*localLq (p*(2+α*t)) v at hi
  rw [ha,hb] at hi
  have hx : interpolationWeight (p*(2+α*t)) (2*p) < 1 := by
    rw [interpolationWeight,div_lt_one (sub_pos.mpr (show 2 < p*(2+α*t) from hg.q_gt_two))]
    linarith
  have hm : localLq (2+α*t) f = localLq (p*(2+α*t)) v := by
    rw [localLq_congr_ae he]
    apply integral_congr_ae
    filter_upwards with x
    simp only [absPow,abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
      ← Real.rpow_mul (abs_nonneg _)]
  rw [hm]
  by_contra! hlt
  nlinarith only [hi,mul_pos (sub_pos.mpr hx) (sub_pos.mpr hlt)]

theorem Window.factor (h : Window N p α t) (hf : CenterTrial p (2+α*t) f) :
    ratio (2/p) α (2+α*t) f * localLq (2+α*t) f ^ bExp N (2/p) α (2+α*t) = intK α f := by
  rw [ratio,hf.1.moment_m,Real.one_rpow,one_mul]
  exact div_mul_cancel₀ _ (Real.rpow_pos_of_pos (zero_lt_one.trans_le (h.moment hf)) _).ne'

theorem Window.range (h : Window N p α t) (hf : CenterTrial p (2+α*t) f) :
    0 < ratio (2/p) α (2+α*t) f ∧ ratio (2/p) α (2+α*t) f ≤ intK α f ∧
    intK α f ≤ kernelMassFactor N α + rieszConstant N α * farCost N p α := by
  have he : intK α f = rieszDensityEnergy N α f :=
    intK_pair h.crit hf.1.nonnegative hf.1.memLp_m hf.1.memLp_two
  have hpos : 0 < intK α f := he.symm ▸ hf.1.rieszDensityEnergy_pos h.hn h.hp h.ha h.haN h.hac
  have hR : 0 < ratio (2/p) α (2+α*t) f := by
    rw [ratio,hf.1.moment_m,Real.one_rpow,one_mul]
    exact div_pos hpos (Real.rpow_pos_of_pos (zero_lt_one.trans_le (h.moment hf)) _)
  refine ⟨hR,?_,he.trans_le (hf.1.rieszDensityEnergy_le h.hn h.hp h.ha h.haN h.hac)⟩
  rw [← h.factor hf]
  exact le_mul_of_one_le_right hR.le (Real.one_le_rpow (h.moment hf) h.b_pos.le)

theorem Window.identity (h : Window N p α t) (hf : CenterTrial p (2+α*t) f) :
    (intK α f - 1)/α = (kernelMassFactor N α - 1)/α +
      (rieszConstant N α/α)*(farCorrelationIntegral α f - nearTranslationIntegral α f/2) := by
  have hp := h.crit
  have hi := (pairEnergy_first_order_identity h.hn h.ha h.haN hf.1.memLp_two
    (hf.1.riesz_pair_integrable hp)).2
  rw [hf.1.moment_two] at hi
  rw [intK_pair hp hf.1.nonnegative hf.1.memLp_m hf.1.memLp_two,hi]
  ring

end Tf051Proof
end
end

section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile
open scoped ENNReal
noncomputable section
namespace Tf051Proof


def testValue {N : ℕ} (p α t : ℝ) (f : Profile N) :=
  Real.log (ratio (2/p) α (2+α*t) f)/α

structure Chosen {N : ℕ} (p α t : ℝ) (f : Profile N) : Prop where
  trial : CenterTrial p (2+α*t) f
  ball : ballScore N α ≤ ratio (2/p) α (2+α*t) f
  best : ∀ g : Profile N, CenterTrial p (2+α*t) g → testValue p α t g ≤ testValue p α t f + α

variable {N : ℕ} {p α t : ℝ} {f : Profile N}

theorem Window.choose (h : Window N p α t) : ∃ f : Profile N, Chosen p α t f := by
  let S : Set ℝ := {r | ∃ f : Profile N, CenterTrial p (2+α*t) f ∧
    ballScore N α ≤ ratio (2/p) α (2+α*t) f ∧ r = testValue p α t f}
  have hn : S.Nonempty := ⟨_,ballTrial N,h.ball,h.ball_eq.ge,rfl⟩
  have hb : BddAbove S := by
    refine ⟨(kernelMassFactor N α + rieszConstant N α * farCost N p α-1)/α,?_⟩
    rintro _ ⟨g,hg,_,rfl⟩
    obtain ⟨hr,hs,hi⟩ := h.range hg
    exact div_le_div_of_nonneg_right ((Real.log_le_sub_one_of_pos hr).trans
      (sub_le_sub (hs.trans hi) le_rfl)) h.ha.le
  obtain ⟨r,⟨f,hf,hf',rfl⟩,hr⟩ :=
    exists_lt_of_lt_csSup hn (sub_lt_self (sSup S) h.ha)
  refine ⟨f,hf,hf',?_⟩
  intro g hg
  rcases le_total (ballScore N α) (ratio (2/p) α (2+α*t) g) with h₁|h₁
  · exact (le_csSup hb (show testValue p α t g ∈ S from ⟨g,hg,h₁,rfl⟩)).trans
      (by linarith only [hr])
  · exact (div_le_div_of_nonneg_right
      (Real.log_le_log (h.range hg).1 (h₁.trans hf')) h.ha.le).trans (le_add_of_nonneg_right h.ha.le)

theorem Window.jet (h : Window N p α t) (hf : CenterTrial p (2+α*t) f) :
    testValue p α t f = Real.log (intK α f)/α - penalty p α t f := by
  have hm := zero_lt_one.trans_le (h.moment hf)
  rw [testValue,penalty,← h.factor hf,Real.log_mul (h.range hf).1.ne'
    (Real.rpow_pos_of_pos hm _).ne',Real.log_rpow hm]
  ring

structure TrialBudget {N : ℕ} (p α t : ℝ) (f : Profile N) : Prop where
  interaction_bound : |(intK α f-1)/α| ≤ budget N p
  penalty_bound : penalty p α t f ≤ 3*budget N p
  near_bound : nearTranslationIntegral α f ≤ 2*budget N p/(1/sphereCoefficient N/4)

theorem trial_bounds {N : ℕ} {p : ℝ} (hN : 2 ≤ N) (hp : 1 < p) :
    ∀ᶠ α in 𝓝[>] (0:ℝ), ∀ (t : ℝ) (f : Profile N),
      Window N p α t → Chosen p α t f → TrialBudget p α t f := by
  have hn : 1 ≤ N := by omega
  have hσ := sphereCoefficient_pos hn
  have hB := budget_pos hN p
  have hleft := (ballTrial_pairEnergy_first_order_tendsto hn).eventually_const_lt
    (show -budget N p < criticalForm (ballTrial N) by
      unfold budget
      have hx : 0 ≤ (1/sphereCoefficient N+1)*|tailBound N p 1| := by positivity
      linarith only [hx,neg_abs_le (criticalForm (ballTrial N)),abs_nonneg (firstCoefficient N)])
  have hright := (kernelMassFactor_first_order hn).eventually_lt_const
    (show firstCoefficient N < |firstCoefficient N|+1 by linarith [le_abs_self (firstCoefficient N)])
  have hlo := (rieszConstant_div_alpha_tendsto hn).eventually_const_lt
    (show 1/sphereCoefficient N/2 < 1/sphereCoefficient N from half_lt_self (by positivity))
  have hhi := (rieszConstant_div_alpha_tendsto hn).eventually_lt_const
    (show 1/sphereCoefficient N < 1/sphereCoefficient N + 1 by linarith)
  have small {b : ℝ} (hb : 0 < b) : ∀ᶠ α in 𝓝[>] (0:ℝ), α ≤ b :=
    (eventually_le_nhds hb).filter_mono nhdsWithin_le_nhds
  filter_upwards [hleft,hright,hlo,hhi,small (by positivity : 0 < 1/(2*budget N p))]
    with α hball hmass hrlo hrhi hα'
  intro t f h hf
  obtain ⟨hpos,hle,_⟩ := h.range hf.trial
  have hfar := farBound_upper hN hp h.hp2 hf.trial.1.memLp_m hf.trial.1.moment_m h.hw
  have hnear := nearTranslationIntegral_nonneg α f
  have hpen : 0 ≤ penalty p α t f :=
    div_nonneg (mul_nonneg h.b_pos.le (Real.log_nonneg (h.moment hf.trial))) h.ha.le
  have hl : -budget N p ≤ (ratio (2/p) α (2+α*t) f-1)/α :=
    hball.le.trans (div_le_div_of_nonneg_right (sub_le_sub hf.ball le_rfl) h.ha.le)
  have hu : (intK α f-1)/α ≤ budget N p -
      (1/sphereCoefficient N/4)*nearTranslationIntegral α f := by
    have hρ : 0 ≤ rieszConstant N α/α := le_trans (by positivity) hrlo.le
    have hF : farCorrelationIntegral α f ≤ |tailBound N p 1| :=
      (le_abs_self _).trans (hfar.trans (le_abs_self _))
    have hx := (mul_le_mul_of_nonneg_left hF hρ).trans
      (mul_le_mul_of_nonneg_right hrhi.le (abs_nonneg (tailBound N p 1)))
    have hy := mul_le_mul_of_nonneg_right hrlo.le hnear
    rw [h.identity hf.trial]
    unfold budget
    linarith only [hx,hy,hmass,abs_nonneg (criticalForm (ballTrial N))]
  obtain ⟨_,b,_,d,e⟩ := scalar_budget hB (by positivity : 0 < 1/sphereCoefficient N/4)
    h.ha hα' hpos hle hl hnear hpen hu (h.jet hf.trial)
  exact ⟨b,d,e⟩

end Tf051Proof
end
end

section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile
open scoped ENNReal
noncomputable section
namespace Tf051Proof
variable {N : ℕ} {p t M : ℝ} {g : Profile N}

def cap (M : ℝ) (g : Profile N) (x : Space N) := min (g x) M

theorem cap_nn (hg : NonnegativeAE g) (hM : 1 ≤ M) : NonnegativeAE (cap M g) := by
  filter_upwards [hg] with x hx
  exact le_min hx (zero_le_one.trans hM)

theorem cap_abs_le (g : Profile N) (hM : 1 ≤ M) (x : Space N) : |cap M g x| ≤ |g x| := by
  rcases le_total (g x) M with h|h
  · rw [cap, min_eq_left h]
  · rw [cap, min_eq_right h, abs_of_nonneg (zero_le_one.trans hM)]
    exact h.trans (le_abs_self _)

theorem cap_mem {r : ℝ≥0∞} (hg : MemLp g r (lebesgue N)) (hM : 1 ≤ M) :
    MemLp (cap M g) r (lebesgue N) := by
  apply hg.mono (hg.aestronglyMeasurable.inf aestronglyMeasurable_const)
  filter_upwards with x
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  exact cap_abs_le g hM x

theorem cap_inc (a b M : ℝ) : |min a M - min b M| ≤ |a - b| := by
  have h₁ := le_abs_self (a-b)
  have h₂ := neg_le_abs (a-b)
  rcases le_total a M with ha|ha <;> rcases le_total b M with hb|hb
  · rw [min_eq_left ha, min_eq_left hb]
  · rw [min_eq_left ha, min_eq_right hb, abs_of_nonpos (sub_nonpos.mpr ha)]
    linarith
  · rw [min_eq_right ha, min_eq_left hb, abs_of_nonneg (sub_nonneg.mpr hb)]
    linarith
  · simp [min_eq_right ha, min_eq_right hb]

theorem cap_sq_int (hg : MemLp g 2 (lebesgue N)) :
    Integrable (fun x => |g x| ^ (2:ℕ)) (lebesgue N) := by
  simpa only [Real.norm_eq_abs] using hg.norm.integrable_sq

theorem cap_translation_le (hg : MemLp g 2 (lebesgue N)) (hM : 1 ≤ M) (z : Space N) :
    translationError (cap M g) z ≤ translationError g z := by
  have hc := cap_mem hg hM
  apply integral_mono (cap_sq_int (hc.sub (memLp_translate hc z)))
    (cap_sq_int (hg.sub (memLp_translate hg z)))
  intro x
  exact pow_le_pow_left₀ (abs_nonneg _) (cap_inc (g x) (g (x-z)) M) 2

theorem nearK_nn (N : ℕ) (z : Space N) : 0 ≤ criticalNearKernel N 0 z := by
  unfold criticalNearKernel
  exact Set.indicator_nonneg (fun x _ => Real.rpow_nonneg (norm_nonneg _) _) _

theorem cap_near (hg : MemLp g 2 (lebesgue N)) (hn : FiniteNearForm g) (hM : 1 ≤ M) :
    FiniteNearForm (cap M g) := by
  have hk : Measurable (criticalNearKernel N 0) :=
    (measurable_norm.pow_const _).indicator measurableSet_ball
  apply (show Integrable (nearIntegrand g) (lebesgue N) from hn).mono'
    (hk.mul (continuous_translationError (cap_mem hg hM)).measurable).aestronglyMeasurable
  filter_upwards with z
  change ‖criticalNearKernel N 0 z * translationError (cap M g) z‖ ≤ _
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (nearK_nn N z)
    (show 0 ≤ translationError (cap M g) z from massL2_nonneg _))]
  exact mul_le_mul_of_nonneg_left (cap_translation_le hg hM z) (nearK_nn N z)

theorem cap_int {r : ℝ} (hr : 0 < r) (hg : MemLp g (ENNReal.ofReal r) (lebesgue N)) :
    Integrable (absPow r g) (lebesgue N) := by
  unfold absPow
  simpa only [ENNReal.toReal_ofReal hr.le, Real.norm_eq_abs] using
    hg.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hr).ne' ENNReal.ofReal_ne_top

theorem cap_moment_pos {r : ℝ} (hr : 0 < r) (hg : MemLp g (ENNReal.ofReal r) (lebesgue N))
    (hn : 0 < massL2 g) (hM : 1 ≤ M) : 0 < localLq r (cap M g) := by
  refine lt_of_le_of_ne (localLq_nonneg _ _) ?_
  intro hz
  have he := (integral_eq_zero_iff_of_nonneg (fun x => Real.rpow_nonneg (abs_nonneg _) _)
    (cap_int hr (cap_mem hg hM))).mp hz.symm
  have hm : massL2 g = ∫ _x : Space N, (0:ℝ) ∂lebesgue N := by
    apply integral_congr_ae
    filter_upwards [he] with x hx
    have h := abs_eq_zero.mp ((Real.rpow_eq_zero (abs_nonneg (cap M g x)) hr.ne').mp hx)
    unfold cap at h
    rcases le_total (g x) M with hh|hh
    · rw [min_eq_left hh] at h
      simp [h]
    · rw [min_eq_right hh] at h
      linarith
  simp only [integral_zero] at hm
  exact hn.ne' hm

theorem Raw.cap_raw (hg : Raw p g) (hp : 1 < p) (hM : 1 ≤ M) : Raw p (cap M g) := by
  have hp' := zero_lt_one.trans hp
  refine ⟨cap_nn hg.nn hM, cap_mem hg.lm hM, cap_mem hg.l2 hM,
    cap_moment_pos (by positivity) hg.lm hg.sq_pos hM, ?_, cap_near hg.l2 hg.near hM⟩
  simpa only [localLq, absPow, Real.rpow_two, massL2] using
    cap_moment_pos (by norm_num : (0:ℝ) < 2) (by simpa using hg.l2) hg.sq_pos hM

theorem cap_ent (hM : 1 ≤ M) (a : ℝ) :
    ent (min a M) ≤ ent a ∧ |ent (min a M)| ≤ |ent a| := by
  rcases le_total a M with h|h
  · simp [min_eq_left h]
  · rw [min_eq_right h]
    have h₁ := zero_lt_one.trans_le hM
    have h₂ := Real.log_nonneg hM
    have he : ent M ≤ ent a := mul_le_mul (pow_le_pow_left₀ h₁.le h 2)
      (Real.log_le_log h₁ h) h₂ (sq_nonneg _)
    exact ⟨he, by rw [abs_of_nonneg (show 0 ≤ ent M from mul_nonneg (sq_nonneg _) h₂)]
                  exact he.trans (le_abs_self _)⟩

theorem Proper.cap_proper (h : Proper t g) (hg : MemLp g 2 (lebesgue N)) (hM : 1 ≤ M) :
    Proper t (cap M g) := by
  intro ht
  have hm := (cap_mem hg hM).aemeasurable
  apply (h ht).mono ((hm.pow_const (2:ℕ)).mul hm.log).aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  exact (cap_ent hM (g x)).2
end Tf051Proof
end
end

section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile
open scoped ENNReal
noncomputable section
namespace Tf051Proof
variable {N : ℕ} {p t M : ℝ} {g : Profile N}

def deficit (M a : ℝ) := |a| ^ (2:ℕ) - |min a M| ^ (2:ℕ)
def loss (M : ℝ) (g : Profile N) := massL2 g - massL2 (cap M g)

theorem deficit_bound (hM : 1 ≤ M) (a : ℝ) : M * (a - min a M) ≤ deficit M a := by
  simp only [deficit, sq_abs]
  rcases le_total a M with h|h
  · simp [min_eq_left h]
  · rw [min_eq_right h]
    have ha : 0 ≤ a := (zero_le_one.trans hM).trans h
    nlinarith only [mul_nonneg ha (sub_nonneg.mpr h)]

theorem deficit_nn (hM : 1 ≤ M) (a : ℝ) : 0 ≤ deficit M a :=
  (mul_nonneg (zero_le_one.trans hM) (sub_nonneg.mpr (min_le_left a M))).trans
    (deficit_bound hM a)

theorem deficit_pair (hM : 1 ≤ M) {a b u : ℝ} (hu : 0 ≤ u) (huM : u ≤ M)
    (hl : a ≤ u ∨ b ≤ u) :
    M * (a*b - min a M * min b M) ≤ u * (deficit M a + deficit M b) := by
  have hm := zero_le_one.trans hM
  rcases hl with ha|hb
  · rw [min_eq_left (ha.trans huM)]
    calc
      _ = a * (M * (b - min b M)) := by ring
      _ ≤ u * deficit M b := mul_le_mul ha (deficit_bound hM b)
        (mul_nonneg hm (sub_nonneg.mpr (min_le_left _ _))) hu
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (deficit_nn hM a)) hu
  · rw [min_eq_left (hb.trans huM)]
    calc
      _ = b * (M * (a - min a M)) := by ring
      _ ≤ u * deficit M a := mul_le_mul hb (deficit_bound hM a)
        (mul_nonneg hm (sub_nonneg.mpr (min_le_left _ _))) hu
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (deficit_nn hM b)) hu

theorem deficit_int (hg : MemLp g 2 (lebesgue N)) (hM : 1 ≤ M) :
    Integrable (fun x => deficit M (g x)) (lebesgue N) :=
  (cap_sq_int hg).sub (cap_sq_int (cap_mem hg hM))

theorem deficit_eq (hg : MemLp g 2 (lebesgue N)) (hM : 1 ≤ M) :
    (∫ x, deficit M (g x) ∂lebesgue N) = loss M g :=
  integral_sub (cap_sq_int hg) (cap_sq_int (cap_mem hg hM))

theorem loss_nn (hg : MemLp g 2 (lebesgue N)) (hM : 1 ≤ M) : 0 ≤ loss M g := by
  rw [← deficit_eq hg hM]
  exact integral_nonneg fun x => deficit_nn hM (g x)

theorem zero_loss (hg : MemLp g 2 (lebesgue N)) (hM : 1 ≤ M) (hzero : loss M g = 0) :
    ∀ᵐ x ∂lebesgue N, g x ≤ M := by
  have he := (integral_eq_zero_iff_of_nonneg (fun x => deficit_nn hM (g x))
    (deficit_int hg hM)).mp ((deficit_eq hg hM).trans hzero)
  filter_upwards [he] with x hx
  by_contra! hh
  have h := deficit_bound hM (g x)
  rw [min_eq_right hh.le] at h
  exact (mul_pos (zero_lt_one.trans_le hM) (sub_pos.mpr hh)).not_ge (h.trans (le_of_eq hx))

structure RadialInfo (g : Profile N) (U : ℝ → ℝ) : Prop where
  anti : AntitoneOn U (Ioi 0)
  nn : ∀ r : ℝ, 0 < r → 0 ≤ U r
  rep : ∀ᵐ x ∂lebesgue N, 0 < ‖x‖ ∧ g x = U ‖x‖

theorem radial_info (hN : 1 ≤ N) (hr : CenteredRadial g) : ∃ U : ℝ → ℝ, RadialInfo g U := by
  obtain ⟨U,ha,hn,he⟩ := hr
  let _ : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  have hne : ∀ᵐ x ∂lebesgue N, x ≠ (0 : Space N) := by
    simpa only [lebesgue] using (volume : Measure (Space N)).ae_ne (0 : Space N)
  refine ⟨U,ha,hn,?_⟩
  filter_upwards [he,hne] with x hx hx'
  exact ⟨norm_pos_iff.mpr hx', by simpa only [OriginalRearrangement.radialRepresentative, ite_eq_right hx'] using hx⟩

variable {U : ℝ → ℝ}
theorem RadialInfo.centered_of_bound (hr : RadialInfo g U)
    (hbound : ∀ᵐ x ∂lebesgue N, g x ≤ M) : centered g := by
  let V := fun r : ℝ => if r = 0 then M else min (U r) M
  refine ⟨V, ?_, ?_⟩
  · intro x hx y hy hxy
    have hx' : 0 ≤ x := hx
    by_cases h : x = 0
    · by_cases h' : y = 0
      · simp [V, h, h']
      · simpa only [V, h, ite_eq_right h', ite_true] using min_le_right (U y) M
    · have h₁ : 0 < x := lt_of_le_of_ne hx' (Ne.symm h)
      have h₂ := h₁.trans_le hxy
      simp only [V, ite_eq_right h, ite_eq_right h₂.ne']
      exact min_le_min (hr.anti h₁ h₂ hxy) le_rfl
  · change ∀ᵐ x ∂lebesgue N, g x = V ‖x‖
    filter_upwards [hr.rep,hbound] with x hx hb
    rw [show V ‖x‖ = min (U ‖x‖) M by simp only [V, ite_eq_right hx.1.ne'],
      ← hx.2, min_eq_left hb]

theorem RadialInfo.pair (hr : RadialInfo g U) {z : Space N} (hz : 0 < ‖z‖) :
    ∀ᵐ x ∂lebesgue N, g x ≤ U (‖z‖/2) ∨ g (x-z) ≤ U (‖z‖/2) := by
  filter_upwards [hr.rep, (measurePreserving_translate z).quasiMeasurePreserving.ae hr.rep] with x hx hy
  have h : ‖z‖ ≤ ‖x‖ + ‖x-z‖ := by
    simpa only [sub_sub_cancel] using norm_sub_le x (x-z)
  change 0 < ‖x-z‖ ∧ g (x-z) = U ‖x-z‖ at hy
  rw [hx.2, hy.2]
  have hhalf : 0 < ‖z‖/2 := half_pos hz
  rcases le_total (‖z‖/2) ‖x‖ with hl|hl
  · exact Or.inl (hr.anti hhalf hx.1 hl)
  · have hh : ‖z‖ / 2 ≤ ‖x-z‖ := by linarith only [h,hl]
    exact Or.inr (hr.anti hhalf hy.1 hh)
end Tf051Proof
end
end

section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile
open scoped ENNReal
noncomputable section
namespace Tf051Proof
variable {N : ℕ} {p t M : ℝ} {g : Profile N}

variable {U : ℝ → ℝ}

theorem deficit_translate (hg : MemLp g 2 (lebesgue N)) (hM : 1 ≤ M) (z : Space N) :
    (∫ x, deficit M (g (x-z)) ∂lebesgue N) = loss M g := by
  have h := deficit_eq (memLp_translate hg z) hM
  have he : cap M (TfcTf000.translate z g) = TfcTf000.translate z (cap M g) := rfl
  rw [loss, he, massL2_translate, massL2_translate] at h
  exact h

theorem RadialInfo.corr_bound (hr : RadialInfo g U) (hg : MemLp g 2 (lebesgue N))
    (hM : 1 ≤ M) {z : Space N} (hz : 0 < ‖z‖) (hum : U (‖z‖/2) ≤ M) :
    M * (correlation g z - correlation (cap M g) z) ≤ U (‖z‖/2) * (loss M g + loss M g) := by
  have h₂ : Integrable (fun x => deficit M (g (x-z))) (lebesgue N) :=
    deficit_int (memLp_translate hg z) hM
  have h₁ := deficit_int hg hM
  have hi := correlation_integrable hg z
  have hj := correlation_integrable (cap_mem hg hM) z
  have hh : (∫ x, M * (g x * g (x-z) - cap M g x * cap M g (x-z)) ∂lebesgue N) ≤
      ∫ x, U (‖z‖/2) * (deficit M (g x) + deficit M (g (x-z))) ∂lebesgue N := by
    apply integral_mono_ae ((hi.sub hj).const_mul _) ((h₁.add h₂).const_mul _)
    filter_upwards [hr.pair hz] with x hx
    exact deficit_pair hM (hr.nn _ (half_pos hz)) hum hx
  rw [integral_const_mul, integral_const_mul, integral_sub hi hj, integral_add h₁ h₂,
    deficit_eq hg hM, deficit_translate hg hM] at hh
  exact hh

theorem RadialInfo.translation_gap (hr : RadialInfo g U) (hg : MemLp g 2 (lebesgue N))
    (hM : 1 ≤ M) {z : Space N} (hz : 0 < ‖z‖) (hum : 4 * U (‖z‖/2) ≤ M) :
    loss M g ≤ translationError g z - translationError (cap M g) z := by
  have hu := hr.nn _ (half_pos hz)
  have hc := hr.corr_bound hg hM hz (by linarith)
  have hlt : 2 * (correlation g z - correlation (cap M g) z) ≤ loss M g := by
    apply le_of_mul_le_mul_left _ (zero_lt_one.trans_le hM)
    nlinarith only [hc, mul_le_mul_of_nonneg_right hum (loss_nn hg hM)]
  rw [translationError_eq hg, translationError_eq (cap_mem hg hM)]
  unfold loss at *
  linarith only [hlt]

theorem cap_corr_nn (hg : MemLp g 2 (lebesgue N)) (hn : NonnegativeAE g)
    (hM : 1 ≤ M) (z : Space N) : 0 ≤ correlation (cap M g) z ∧
    correlation (cap M g) z ≤ correlation g z := by
  have hc := cap_nn hn hM
  have hc' := (measurePreserving_translate z).quasiMeasurePreserving.ae hc
  constructor
  · apply integral_nonneg_of_ae
    filter_upwards [hc,hc'] with x hx hy
    exact mul_nonneg hx hy
  · apply integral_mono_ae (correlation_integrable (cap_mem hg hM) z)
      (correlation_integrable hg z)
    filter_upwards [hn,hc'] with x hx hy
    exact mul_le_mul (min_le_left _ _) (min_le_left _ _) hy hx

theorem cap_corr_cont (hg : MemLp g 2 (lebesgue N)) : Continuous (correlation g) := by
  have he : correlation g = fun z => massL2 g - translationError g z / 2 :=
    funext (correlation_eq_error hg)
  rw [he]
  exact continuous_const.sub ((continuous_translationError hg).div_const _)

theorem cap_far_int (hN : 1 ≤ N) (hp : 1 < p) (hg : Base p g)
    (hm : localLq (2/p) g = 1) (hM : 1 ≤ M) :
    Integrable (fun z => criticalFarKernel N 0 z * correlation (cap M g) z) (lebesgue N) := by
  have hclass : DensityClass N (2/p) g := ⟨hg.nn,hg.lm,hg.l2,hm,hg.unit⟩
  refine (full_class_far_integrable hN hp hclass).mono'
    ((criticalFarKernel_measurable N 0).mul (cap_corr_cont (cap_mem hg.l2 hM)).measurable).aestronglyMeasurable ?_
  filter_upwards with z
  obtain ⟨h₁,h₂⟩ := cap_corr_nn hg.l2 hg.nn hM z
  have hk := criticalFarKernel_nonneg N 0 z
  change ‖criticalFarKernel N 0 z * correlation (cap M g) z‖ ≤ _
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hk h₁)]
  exact mul_le_mul_of_nonneg_left h₂ hk
end Tf051Proof
end
end

section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile
open scoped ENNReal
noncomputable section
namespace Tf051Proof


variable {N : ℕ} {p t : ℝ} {g : Profile N} {w : ℕ → ℝ}

abbrev trunc (j : ℕ) (g : Profile N) := cap ((j:ℝ)+1) g

theorem trunc_ge (j : ℕ) : 1 ≤ (j:ℝ)+1 := by simp

theorem trunc_point (g : Profile N) (x : Space N) :
    ∀ᶠ j in atTop, trunc j g x = g x := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (g x))] with j hj
  exact min_eq_left (hj.trans (le_add_of_nonneg_right zero_le_one))

theorem trunc_power {r : ℝ} (hr : 0 < r) (hf : MemLp g (ENNReal.ofReal r) (lebesgue N)) :
    Tendsto (fun j => localLq r (trunc j g)) atTop (𝓝 (localLq r g)) := by
  refine tendsto_integral_of_dominated_convergence _
    (fun j => (cap_int hr (cap_mem hf (trunc_ge j))).aestronglyMeasurable)
    (cap_int hr hf) ?_ ?_
  · intro j
    filter_upwards with x
    rw [Real.norm_eq_abs,absPow,abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    exact Real.rpow_le_rpow (abs_nonneg _) (cap_abs_le g (trunc_ge j) x) hr.le
  · filter_upwards with x
    apply tendsto_const_nhds.congr'
    filter_upwards [trunc_point g x] with j hj
    simp only [absPow,hj]

theorem trunc_mass (hf : MemLp g 2 (lebesgue N)) :
    Tendsto (fun j => massL2 (trunc j g)) atTop (𝓝 (massL2 g)) := by
  have h := trunc_power (by norm_num : (0:ℝ)<2) (g := g) (by simpa using hf)
  simp only [localLq,absPow,Real.rpow_two] at h
  exact h

theorem trunc_entropy (hf : MemLp g 2 (lebesgue N)) (ht : Proper t g) :
    Tendsto (fun j => t*entropy (trunc j g)) atTop (𝓝 (t*entropy g)) := by
  by_cases he : t = 0
  · simp [he]
  apply Tendsto.const_mul
  refine tendsto_integral_of_dominated_convergence _
    (fun j => (ht.cap_proper hf (trunc_ge j) he).aestronglyMeasurable)
    (ht he).abs ?_ ?_
  · intro j
    filter_upwards with x
    rw [Real.norm_eq_abs]
    exact (cap_ent (trunc_ge j) (g x)).2
  · filter_upwards with x
    apply tendsto_const_nhds.congr'
    filter_upwards [trunc_point g x] with j hj
    rw [hj]

theorem trunc_corr (hf : MemLp g 2 (lebesgue N)) (hn : NonnegativeAE g) (z : Space N) :
    Tendsto (fun j => correlation (trunc j g) z) atTop (𝓝 (correlation g z)) := by
  refine tendsto_integral_of_dominated_convergence _
    (fun j => (correlation_integrable (cap_mem hf (trunc_ge j)) z).aestronglyMeasurable)
    (correlation_integrable hf z) ?_ ?_
  · intro j
    have hh := cap_nn hn (trunc_ge j)
    filter_upwards [hn,hh,(nonnegativeAE_translate_iff z _).mpr hh] with x hx hx' hy'
    change 0 ≤ trunc j g x at hx'
    change 0 ≤ trunc j g (x-z) at hy'
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hx' hy')]
    exact mul_le_mul (min_le_left _ _) (min_le_left _ _) hy' hx
  · filter_upwards with x
    apply tendsto_const_nhds.congr'
    filter_upwards [trunc_point g x,trunc_point g (x-z)] with j hj hj'
    rw [hj,hj']

theorem Raw.trunc_near (hg : Raw p g) :
    Tendsto (fun j => nearTranslationIntegral 0 (trunc j g)) atTop
      (𝓝 (nearTranslationIntegral 0 g)) := by
  have hn j : Integrable (nearIntegrand (trunc j g)) (lebesgue N) :=
    cap_near hg.l2 hg.near (trunc_ge j)
  refine tendsto_integral_of_dominated_convergence _ (fun j => (hn j).aestronglyMeasurable)
    (show Integrable (nearIntegrand g) (lebesgue N) from hg.near) ?_ ?_
  · intro j
    filter_upwards with z
    rw [nearIntegrand,Real.norm_eq_abs,abs_of_nonneg (criticalNearIntegrand_nonneg 0 _ _)]
    exact mul_le_mul_of_nonneg_left (cap_translation_le hg.l2 (trunc_ge j) z) (nearK_nn N z)
  · filter_upwards with z
    have he := ((trunc_mass hg.l2).const_mul 2).sub ((trunc_corr hg.l2 hg.nn z).const_mul 2)
    have hx := he.const_mul (criticalNearKernel N 0 z)
    simp only [translationError_eq hg.l2 z]
    apply hx.congr'
    filter_upwards with j
    rw [translationError_eq (cap_mem hg.l2 (trunc_ge j)) z]

theorem Raw.trunc_far (hg : Raw p g) (hN : 1 ≤ N) (hp : 1 < p) :
    Tendsto (fun j => farCorrelationIntegral 0 (trunc j g)) atTop
      (𝓝 (farCorrelationIntegral 0 g)) := by
  refine tendsto_integral_of_dominated_convergence _
    (fun j => ((hg.cap_raw hp (trunc_ge j)).far_zero hN hp).aestronglyMeasurable)
    (hg.far_zero hN hp) ?_ ?_
  · intro j
    filter_upwards with z
    obtain ⟨h₁,h₂⟩ := cap_corr_nn hg.l2 hg.nn (trunc_ge j) z
    have hk := criticalFarKernel_nonneg N 0 z
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hk h₁)]
    exact mul_le_mul_of_nonneg_left h₂ hk
  · exact .of_forall fun z => (trunc_corr hg.l2 hg.nn z).const_mul _

theorem Raw.trunc_objective (hg : Raw p g) (hN : 1 ≤ N) (hp : 1 < p) (ht : Proper t g) :
    Tendsto (fun j => objective p t (trunc j g)) atTop (𝓝 (objective p t g)) := by
  have hm := trunc_power (div_pos two_pos (zero_lt_one.trans hp)) hg.lm
  have hb := trunc_mass hg.l2
  have hc := ((hb.const_mul (firstCoefficient N)).sub
    (hg.trunc_near.div_const (2*sphereCoefficient N))).add
    ((hg.trunc_far hN hp).div_const (sphereCoefficient N))
  have hJ := hc.sub (trunc_entropy hg.l2 ht)
  exact ((hJ.div hb hg.sq_pos.ne').sub ((hm.log hg.mass_pos.ne').const_mul
    (liftA N p t))).sub ((hb.log hg.sq_pos.ne').const_mul (liftB N p t))

theorem LowerTest.all (h : LowerTest N p t w) (hN : 1 ≤ N) (hp : 1 < p) :
    LowerAll N p t w := by
  intro g hg ht r hr
  obtain ⟨j,hj⟩ := ((hg.trunc_objective hN hp ht).eventually_const_lt hr).exists
  exact h (trunc j g) (hg.cap_raw hp (trunc_ge j)) _ ⟨trunc_ge j,
    .of_forall fun _ => min_le_right _ _⟩ r hj

end Tf051Proof
end
end

section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile
open scoped ENNReal
noncomputable section
namespace Tf051Proof
variable {N : ℕ} {p t M : ℝ} {g : Profile N}

variable {U : ℝ → ℝ}

def farBudget (g : Profile N) := ∫ z, criticalFarKernel N 0 z * dilate 2 g z ∂lebesgue N

theorem farBudget_int (hN : 1 ≤ N) (hg : MemLp g 2 (lebesgue N)) :
    Integrable (fun z => criticalFarKernel N 0 z * dilate 2 g z) (lebesgue N) := by
  have hn : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hk := criticalFarKernel_memLp (a := (N : ℝ)/4) (t := 2)
    hN (by positivity) (by linarith) (by norm_num) (by linarith)
  have h₀ := criticalTailKernel_memLp (R := 1) (alpha := 0) hk (by positivity)
  rw [criticalTailKernel_one, ENNReal.ofReal_ofNat] at h₀
  exact h₀.integrable_mul (memLp_dilate hg (by norm_num : (0:ℝ) < 2))

theorem RadialInfo.dilate_two (hr : RadialInfo g U) :
    ∀ᵐ z ∂lebesgue N, dilate 2 g z = U (‖z‖ / 2) := by
  have he : ∀ᵐ x ∂(volume : Measure (Space N)), 0 < ‖x‖ ∧ g x = U ‖x‖ := hr.rep
  have hd := (Measure.quasiMeasurePreserving_smul volume
    (show (2:ℝ)⁻¹ ≠ 0 by norm_num)).ae he
  change ∀ᵐ z ∂(volume : Measure (Space N)), g ((2:ℝ)⁻¹ • z) = U (‖z‖ / 2)
  filter_upwards [hd] with z hz
  change 0 < ‖(2:ℝ)⁻¹ • z‖ ∧ g ((2:ℝ)⁻¹ • z) = U ‖(2:ℝ)⁻¹ • z‖ at hz
  rw [hz.2, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ) < 2⁻¹),
    div_eq_mul_inv, mul_comm]

theorem RadialInfo.far_bound (hr : RadialInfo g U) (hN : 1 ≤ N) (hp : 1 < p)
    (hg : Base p g) (hm : localLq (2/p) g = 1) (hM : 1 ≤ M) (hbig : U (1/2) ≤ M) :
    farCorrelationIntegral 0 g - farCorrelationIntegral 0 (cap M g) ≤
      2 * farBudget g * loss M g := by
  have hi := full_class_far_integrable hN hp (show DensityClass N (2/p) g from
    ⟨hg.nn, hg.lm, hg.l2, hm, hg.unit⟩)
  have hj := cap_far_int hN hp hg hm hM
  have H : farCorrelationIntegral 0 g - farCorrelationIntegral 0 (cap M g) ≤
      farBudget g * (loss M g + loss M g) := by
    unfold farCorrelationIntegral farBudget
    rw [← integral_sub hi hj, ← integral_mul_const]
    apply integral_mono_ae (hi.sub hj) ((farBudget_int hN hg.l2).mul_const _)
    filter_upwards [hr.dilate_two] with z hz
    change criticalFarKernel N 0 z * correlation g z -
      criticalFarKernel N 0 z * correlation (cap M g) z ≤
      criticalFarKernel N 0 z * dilate 2 g z * _
    rw [← mul_sub, mul_assoc, hz]
    by_cases hb : z ∈ (Metric.ball (0 : Space N) 1)ᶜ
    · have hz₁ : 1 ≤ ‖z‖ := by
        simpa only [mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt] using hb
      have hz₀ := zero_lt_one.trans_le hz₁
      have hbig' : U (‖z‖ / 2) ≤ M :=
        (hr.anti (show 0 < (1:ℝ)/2 by norm_num) (half_pos hz₀)
          (show 1/2 ≤ ‖z‖/2 by linarith)).trans hbig
      have hΔ := (cap_corr_nn hg.l2 hg.nn hM z).2
      have hle := hr.corr_bound hg.l2 hM hz₀ hbig'
      exact mul_le_mul_of_nonneg_left
        ((le_mul_of_one_le_left (sub_nonneg.mpr hΔ) hM).trans hle)
        (criticalFarKernel_nonneg _ _ _)
    · simp [criticalFarKernel, indicator_of_notMem hb]
  linarith only [H]
end Tf051Proof
end
end

section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile
open scoped ENNReal
noncomputable section
namespace Tf051Proof
variable {N : ℕ} {p t M : ℝ} {g : Profile N}

variable {U : ℝ → ℝ}

theorem cap_moment_le (hp : 1 < p) (hg : Base p g) (hM : 1 ≤ M) :
    localLq (2/p) (cap M g) ≤ localLq (2/p) g := by
  have hp₀ := zero_lt_one.trans hp
  have hr : 0 < 2/p := by positivity
  apply integral_mono (cap_int hr (cap_mem hg.lm hM)) (cap_int hr hg.lm)
  exact fun x => Real.rpow_le_rpow (abs_nonneg _) (cap_abs_le g hM x) hr.le

theorem cap_entropy_le (ht : 0 ≤ t) (hg : MemLp g 2 (lebesgue N))
    (hproper : Proper t g) (hM : 1 ≤ M) :
    t * entropy (cap M g) ≤ t * entropy g := by
  by_cases h : t = 0
  · simp [h]
  · exact mul_le_mul_of_nonneg_left
      (integral_mono (hproper.cap_proper hg hM h) (hproper h)
        (fun x => (cap_ent hM (g x)).1)) ht

theorem log_mass_loss {B : ℝ} (hB : 0 < B) (hb : B ≤ 1) :
    |Real.log B * B| ≤ 1-B := by
  have h := mul_le_mul_of_nonneg_right
    (Real.log_le_sub_one_of_pos (inv_pos.mpr hB)) hB.le
  rw [Real.log_inv, sub_mul, inv_mul_cancel₀ hB.ne', one_mul] at h
  rw [abs_mul, abs_of_nonpos (Real.log_nonpos hB.le hb), abs_of_pos hB]
  exact h

theorem winner_loss {A B L R Y Y' : ℝ} (hA : 0 < A) (ha : A ≤ 1) (hB : 0 < B) (hb : B ≤ 1)
    (hL : 0 ≤ L) (h : Y' / B - L * Real.log A - R * Real.log B ≤ Y) :
    Y' - Y ≤ (|Y| + |R|) * (1-B) := by
  have hh : Y' / B ≤ Y + R * Real.log B := by
    linarith only [h, mul_nonpos_of_nonneg_of_nonpos hL (Real.log_nonpos hA.le ha)]
  have h₁ := (div_le_iff₀ hB).mp hh
  have h₂ := mul_le_mul_of_nonneg_right (neg_le_abs Y) (sub_nonneg.mpr hb)
  have h₃ : R * (Real.log B * B) ≤ |R| * (1-B) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (log_mass_loss hB hb) (abs_nonneg _)
  linarith only [h₁,h₂,h₃]

theorem cap_winner (hp : 1 < p) (ht : 0 ≤ t) (hg : Base p g) (hm : localLq (2/p) g = 1)
    (hproper : Proper t g) (hopt : Winner p t g) (hM : 1 ≤ M) :
    J t (cap M g) - J t g ≤ (|J t g| + |liftB N p t|) * loss M g := by
  have hc := (hg.raw hp).cap_raw hp hM
  have hh := hopt _ hc (hproper.cap_proper hg.l2 hM)
  have hp₀ := zero_lt_one.trans hp
  have hden : 0 < 2-2/p := sub_pos.mpr ((div_lt_iff₀ hp₀).mpr (by linarith))
  have hL : 0 ≤ liftA N p t := by unfold liftA; positivity
  have hB : massL2 (cap M g) ≤ 1 := (sub_nonneg.mp (loss_nn hg.l2 hM)).trans_eq hg.unit
  have hA := (cap_moment_le hp hg hM).trans_eq hm
  rw [loss, hg.unit]
  exact winner_loss hc.mass_pos hA hc.sq_pos hB hL hh

def capCost (p t : ℝ) (g : Profile N) : ℝ :=
  2 * sphereCoefficient N * (firstCoefficient N + (|J t g| + |liftB N p t|)) + 4 * farBudget g

theorem near_loss_algebra {S G D E F c d A B X Y : ℝ} (hS : 0 < S)
    (he : X ≤ Y)
    (hfar : E - F ≤ 2*d*G)
    (hj : (c*(1-G) - A/(2*S) + F/S - X) - (c*1 - B/(2*S) + E/S - Y) ≤ D*G) :
    B - A ≤ (2*S*(c+D) + 4*d) * G := by
  have hl := mul_le_mul_of_nonneg_left hj (show 0 ≤ 2*S by positivity)
  have he' := mul_le_mul_of_nonneg_left he (show 0 ≤ 2*S by positivity)
  field_simp at hl
  linarith only [hl, he', hfar]

theorem RadialInfo.near_bound (hr : RadialInfo g U) (hN : 1 ≤ N) (hp : 1 < p)
    (ht : 0 ≤ t) (hg : Base p g) (hm : localLq (2/p) g = 1) (hproper : Proper t g)
    (hopt : Winner p t g) (hM : 1 ≤ M) (hbig : U (1/2) ≤ M) :
    nearTranslationIntegral 0 g - nearTranslationIntegral 0 (cap M g) ≤ capCost p t g * loss M g := by
  have hB : massL2 (cap M g) = 1 - loss M g := by rw [loss, hg.unit]; ring
  have hcost := cap_winner hp ht hg hm hproper hopt hM
  generalize hD : (|J t g| + |liftB N p t|) = D at hcost
  unfold J criticalForm at hcost
  rw [hB, hg.unit] at hcost
  unfold capCost
  rw [hD]
  exact near_loss_algebra (sphereCoefficient_pos hN) (cap_entropy_le ht hg.l2 hproper hM)
    (hr.far_bound hN hp hg hm hM hbig) hcost
end Tf051Proof
end
end

section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile
open scoped ENNReal
noncomputable section
namespace Tf051Proof
variable {N : ℕ} {p t M : ℝ} {g : Profile N}

variable {U : ℝ → ℝ}

/-- A Fatou comparison requiring only an eventual pointwise lower bound. -/
theorem dominated_lower_limit {Y : Type} [MeasurableSpace Y] {ν : Measure Y}
    {K : Y → ℝ} {F : ℕ → Y → ℝ} {C : ℝ}
    (hm : Measurable K) (hk : ∀ y, 0 ≤ K y)
    (hi : ∀ j, Integrable (F j) ν) (hn : ∀ j y, 0 ≤ F j y)
    (hl : ∀ᵐ y ∂ν, ∀ᶠ j in atTop, K y ≤ F j y)
    (hb : ∀ᶠ j in atTop, (∫ y, F j y ∂ν) ≤ C) :
    Integrable K ν := by
  refine ⟨hm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (.of_forall hk)).2 ?_⟩
  let G := fun j y => ENNReal.ofReal (F j y)
  have hmG (j : ℕ) : AEMeasurable (G j) ν := (hi j).aemeasurable.ennreal_ofReal
  have h : (∫⁻ y, ENNReal.ofReal (K y) ∂ν) ≤ ∫⁻ y, liminf (fun j => G j y) atTop ∂ν := by
    apply lintegral_mono_ae
    filter_upwards [hl] with y hy
    have H : ∀ᶠ j in atTop, ENNReal.ofReal (K y) ≤ G j y :=
      hy.mono (fun _ h' => ENNReal.ofReal_le_ofReal h')
    simpa only [liminf_const] using liminf_le_liminf H
  have h₁ : ∀ᶠ j in atTop, (∫⁻ y, G j y ∂ν) ≤ ENNReal.ofReal C := by
    filter_upwards [hb] with j hj
    unfold G
    rw [← ofReal_integral_eq_lintegral_ofReal (hi j) (.of_forall (hn j))]
    exact ENNReal.ofReal_le_ofReal hj
  have h₂ : liminf (fun j => ∫⁻ y, G j y ∂ν) atTop ≤ ENNReal.ofReal C := by
    simpa only [liminf_const] using liminf_le_liminf h₁
  exact (h.trans ((lintegral_liminf_le' hmG).trans h₂)).trans_lt ENNReal.ofReal_lt_top

def nearRatio (M : ℝ) (g : Profile N) (z : Space N) : ℝ :=
  (nearIntegrand g z - nearIntegrand (cap M g) z) / loss M g

theorem ratio_int (hg : Base p g) (hM : 1 ≤ M) :
    Integrable (nearRatio M g) (lebesgue N) := by
  have hi : Integrable (nearIntegrand g) (lebesgue N) := hg.near
  exact (hi.sub (cap_near hg.l2 hg.near hM)).div_const _

theorem ratio_nn (hg : Base p g) (hM : 1 ≤ M) (z : Space N) :
    0 ≤ nearRatio M g z := by
  exact div_nonneg (sub_nonneg.mpr (mul_le_mul_of_nonneg_left
    (cap_translation_le hg.l2 hM z) (nearK_nn N z))) (loss_nn hg.l2 hM)

theorem RadialInfo.ratio_ge (hr : RadialInfo g U) (hg : Base p g)
    (hM : 1 ≤ M) (hL : 0 < loss M g)
    {z : Space N} (hz : 0 < ‖z‖) (hbig : 4 * U (‖z‖/2) ≤ M) :
    criticalNearKernel N 0 z ≤ nearRatio M g z := by
  unfold nearRatio nearIntegrand
  rw [le_div_iff₀ hL, ← mul_sub]
  exact mul_le_mul_of_nonneg_left (hr.translation_gap hg.l2 hM hz hbig) (nearK_nn N z)

theorem RadialInfo.ratio_bound (hr : RadialInfo g U) (hN : 1 ≤ N) (hp : 1 < p)
    (ht : 0 ≤ t) (hg : Base p g) (hm : localLq (2/p) g = 1) (hproper : Proper t g)
    (hopt : Winner p t g) (hM : 1 ≤ M) (hbig : U (1/2) ≤ M) (hL : 0 < loss M g) :
    (∫ z, nearRatio M g z ∂lebesgue N) ≤ capCost p t g := by
  have hi : Integrable (nearIntegrand g) (lebesgue N) := hg.near
  have hj : Integrable (nearIntegrand (cap M g)) (lebesgue N) := cap_near hg.l2 hg.near hM
  unfold nearRatio
  rw [integral_div, integral_sub hi hj, div_le_iff₀ hL]
  exact hr.near_bound hN hp ht hg hm hproper hopt hM hbig

/-- The maximizing comparison prevents an unbounded peak:
    after clipping, the near gain divided by discarded mass would
    dominate the nonintegrable bare kernel, contradicting Fatou. -/
theorem optimizer_centered (hN : 2 ≤ N) (hp : 1 < p) (ht : 0 ≤ t)
    (hg : Base p g) (hm : localLq (2/p) g = 1) (hproper : Proper t g)
    (hr : CenteredRadial g) (hopt : Winner p t g) : centered g := by
  have hn : 1 ≤ N := by omega
  obtain ⟨U,hu⟩ := radial_info hn hr
  by_contra h
  let m := fun j : ℕ => (j:ℝ) + 1
  have hm₁ (j : ℕ) : 1 ≤ m j := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hlim : Tendsto m atTop atTop :=
    tendsto_atTop_mono (fun j => le_add_of_nonneg_right zero_le_one)
      (tendsto_natCast_atTop_atTop : Tendsto (fun j : ℕ => (j:ℝ)) atTop atTop)
  have hL (j : ℕ) : 0 < loss (m j) g := by
    refine (loss_nn hg.l2 (hm₁ j)).lt_of_ne ?_
    intro hz
    exact h (hu.centered_of_bound (zero_loss hg.l2 (hm₁ j) hz.symm))
  apply criticalNearKernel_zero_not_integrable hn
  refine dominated_lower_limit (F := fun j => nearRatio (m j) g) (C := capCost p t g)
    ((measurable_norm.pow_const _).indicator measurableSet_ball) (nearK_nn N)
    (fun j => ratio_int hg (hm₁ j)) (fun j => ratio_nn hg (hm₁ j)) ?_ ?_
  · filter_upwards [hu.rep] with z hz
    filter_upwards [hlim.eventually (eventually_ge_atTop (4 * U (‖z‖/2)))] with j hj
    exact hu.ratio_ge hg (hm₁ j) (hL j) hz.1 hj
  · filter_upwards [hlim.eventually (eventually_ge_atTop (U (1/2)))] with j hj
    exact hu.ratio_bound hn hp ht hg hm hproper hopt (hm₁ j) hj (hL j)

end Tf051Proof
end
end

section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile
open scoped ENNReal
noncomputable section
namespace Tf051Proof


structure Champion {N : ℕ} (p t : ℝ) (f : Profile N) : Prop extends Base p f where
  mass : localLq (2/p) f = 1
  proper : Proper t f
  center : centered f
  win : Winner p t f

variable {N : ℕ} {p t : ℝ} {a s w : ℕ → ℝ} {g : Profile N}
    {u : ℕ → Profile N} {y : ℕ → Space N} {f : ℕ → Profile N}

theorem LowerAll.winner (h : LowerAll N p t w) {j : ℕ → ℕ} (hj : StrictMono j)
    (hu : ∀ r, J t g < r → ∀ᶠ k in atTop, w (j k) < r) : Winner p t g := by
  intro v hv ht
  by_contra! hneg
  obtain ⟨r,hr,hr'⟩ := exists_between hneg
  obtain ⟨n,h₁,h₂⟩ := ((hj.tendsto_atTop.eventually (h v hv ht r hr')).and (hu r hr)).exists
  exact h₁.not_ge h₂.le

theorem Partial.recover (h : Partial p f g) (hN : 2 ≤ N) (hp : 1 < p)
    (ht : 0 ≤ t) (hpr : Proper t g) (hw : Winner p t g) : Champion p t g := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hm : 2/p < 2 := (div_lt_iff₀ hp0).mpr (by linarith)
  have hl : 0 < liftA N p t := div_pos (by positivity) (sub_pos.mpr hm)
  have he : localLq (2/p) g = 1 := by
    apply le_antisymm h.mass_le
    by_contra! hn'
    have hg := h.toBase.raw hp
    have hc := hw _ hg hpr
    rw [objective,h.unit,div_one,Real.log_one,mul_zero,sub_zero] at hc
    linarith only [hc,mul_neg_of_pos_of_neg hl (Real.log_neg hg.mass_pos hn')]
  exact ⟨h.toBase,he,hpr,optimizer_centered hN hp ht h.toBase he hpr h.rad hw,hw⟩

theorem Champion.le (h : Champion p t g) (hp : 1 < p) {v : Profile N}
    (hv : Champion p t v) : J t v ≤ J t g := by
  have hx := h.win v (hv.toBase.raw hp) hv.proper
  rwa [hv.toBase.objective_unit hv.mass] at hx

theorem Series.optimal_sub (z : Series p t a s u y) (ht : 0 ≤ t) :
    ∃ (j : ℕ → ℕ) (v : Profile N), StrictMono j ∧ Champion p t v ∧
      strong (2/p) (family p u y ∘ j) v ∧ strong 2 (family p u y ∘ j) v ∧
      ∀ r, J t v < r → ∀ᶠ k in atTop, valSeq N p a s (j k) < r := by
  obtain ⟨j,v,hj,h⟩ := z.extract
  obtain ⟨hpr,hu⟩ := (z.restrict hj).upper h ht
  have hw := (z.lower_test.all (z.critical 0).1 z.hp).winner hj hu
  have hc := h.recover z.hN z.hp ht hpr hw
  obtain ⟨hm,h₂⟩ := h.strong_of_mass z.hp (fun k => z.classicalData (j k)) hc.mass
  exact ⟨j,v,hj,hc,hm,h₂,hu⟩

theorem Series.converges (z : Series p t a s u y) (ht : 0 ≤ t) :
    ∃ (j : ℕ → ℕ) (v : Profile N), StrictMono j ∧ Champion p t v ∧
      strong (2/p) (family p u y ∘ j) v ∧ strong 2 (family p u y ∘ j) v ∧
      Tendsto (valSeq N p a s) atTop (𝓝 (J t v)) := by
  obtain ⟨j,v,hj,hc,hm,h₂,_⟩ := z.optimal_sub ht
  refine ⟨j,v,hj,hc,hm,h₂,tendsto_order.mpr ⟨?_,?_⟩⟩
  · intro r hr
    have hlo := z.lower_test.all (z.critical 0).1 z.hp v (hc.toBase.raw z.hp) hc.proper r
    rw [hc.toBase.objective_unit hc.mass] at hlo
    exact hlo hr
  · intro r hr
    by_contra h
    obtain ⟨k,hk,hbad⟩ := extraction_of_frequently_atTop (not_eventually.mp h)
    obtain ⟨l,v',_,hc',_,_,hu⟩ := (z.restrict hk).optimal_sub ht
    obtain ⟨n,hn⟩ := (hu r ((hc.le z.hp hc').trans_lt hr)).exists
    exact hbad (l n) hn

end Tf051Proof
end
end

section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile
open scoped ENNReal
noncomputable section
namespace Tf051Proof


structure Free {N : ℕ} (p t : ℝ) (a : ℕ → ℝ) (f : ℕ → Profile N) : Prop where
  ha : Tendsto a atTop (𝓝 0)
  win : ∀ j, Window N p (a j) t
  chosen : ∀ j, Chosen p (a j) t (f j)

def freeValue {N : ℕ} (p t : ℝ) (a : ℕ → ℝ) (f : ℕ → Profile N) :=
  fun j => testValue p (a j) t (f j)

variable {N : ℕ} {p t : ℝ} {a : ℕ → ℝ} {f : ℕ → Profile N} {g : Profile N}

theorem free_exists (hN : 2 ≤ N) (hp : 1 < p) (hp2 : p < 2) (ht : 0 ≤ t) :
    ∃ (a : ℕ → ℝ) (f : ℕ → Profile N), Free p t a f := by
  let a := fun j : ℕ => alphaZeroWindow N p * (1/((j:ℝ)+1))
  have h0 := alphaZeroWindow_pos (N := N) (by omega) hp
  have h j : Window N p (a j) t := by
    refine ⟨hN,hp,hp2,ht,by unfold a; positivity,?_⟩
    exact mul_le_of_le_one_right h0.le ((div_le_one (by positivity)).mpr (by simp))
  choose f hf using fun j => (h j).choose
  refine ⟨a,f,?_,h,hf⟩
  simpa only [a,mul_zero] using
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (alphaZeroWindow N p)

theorem Free.restrict (z : Free p t a f) {j : ℕ → ℕ} (hj : StrictMono j) :
    Free p t (a ∘ j) (f ∘ j) :=
  ⟨z.ha.comp hj.tendsto_atTop,fun n => z.win (j n),fun n => z.chosen (j n)⟩

theorem Free.bounds (z : Free p t a f) :
    ∀ᶠ j in atTop, TrialBudget p (a j) t (f j) := by
  have hr : Tendsto a atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨z.ha,.of_forall (fun n => (z.win n).ha)⟩
  filter_upwards [hr.eventually (trial_bounds (z.win 0).hN (z.win 0).hp)] with j hj
  exact hj _ _ (z.win j) (z.chosen j)

theorem Free.extract (z : Free p t a f) :
    ∃ (j : ℕ → ℕ) (g : Profile N), StrictMono j ∧ Partial p (f ∘ j) g :=
  compact_extraction (z.win 0).hN (z.win 0).hp z.ha (fun j => (z.win j).ha)
    (fun j => (z.win j).haN) (fun j => (z.chosen j).trial.1)
    (fun j => (z.chosen j).trial.2.1) (z.bounds.mono fun _ h => h.near_bound)

theorem Free.remainder (z : Free p t a f) :
    (∀ᶠ j in atTop, denJet (a j) t (f j) ≤ 3*budget N p+1) ∧
    Tendsto (fun j => freeValue p t a f j - ((intK (a j) (f j)-1)/a j -
      denJet (a j) t (f j))) atTop (𝓝 0) := by
  have hp := fun j => (z.win j).ha
  have hI := z.bounds.mono fun _ hj => hj.interaction_bound
  have hs : Tendsto (fun _ : ℕ => t) atTop (𝓝 t) := tendsto_const_nhds
  have hE := (exp_remainder z.ha hp (fun j => (z.win j).moment (z.chosen j).trial)
    (b_tendsto (N := N) (z.win 0).hp z.ha hs)
    (z.bounds.mono fun _ hj => hj.penalty_bound)).2
  constructor
  · filter_upwards [z.bounds,hE.eventually_const_lt (by norm_num : (-1:ℝ) < 0)] with j hj he
    have h := hj.penalty_bound
    change -1 < penalty p (a j) t (f j) - denJet (a j) t (f j) at he
    linarith only [he,h]
  have hlim := (log_remainder z.ha hp hI).sub hE
  rw [sub_zero] at hlim
  apply hlim.congr'
  filter_upwards with j
  simp only [denJet,freeValue,(z.win j).jet (z.chosen j).trial,penalty]
  ring

theorem Free.den_lower (z : Free p t a f) (h : Partial p f g) :
    Proper t g ∧ ∀ r : ℝ, r < t*entropy g → ∀ᶠ j in atTop, r < denJet (a j) t (f j) := by
  rcases (z.win 0).ht.eq_or_lt with he|ht
  · subst t
    refine ⟨fun hh => False.elim (hh rfl),?_⟩
    intro r hr
    rw [zero_mul] at hr
    filter_upwards with j
    exact hr.trans_le (div_nonneg (sub_nonneg.mpr ((z.win j).moment (z.chosen j).trial))
      (z.win j).ha.le)
  exact entropy_lsc (z.win 0).hp ht tendsto_const_nhds (fun _ => ht.le)
    (fun j => (z.chosen j).trial.1.nonnegative) h.toBase h.point z.remainder.1
    (fun _ _ hc j => cost_jet (z.win j).hm (z.win j).ha ht.le hc
      (z.chosen j).trial.1 (z.chosen j).trial.2.2)

theorem Free.int_upper (z : Free p t a f) (h : Partial p f g) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, (intK (a j) (f j)-1)/a j < criticalForm g + ε := by
  filter_upwards [unit_class_first_order_eventual_upper (z.win 0).hn (z.win 0).hp z.ha
    (fun j => (z.win j).crit) (fun j => (z.chosen j).trial.1) h.l2 h.unit h.nn h.near h.sq ε hε]
    with j hj
  have hc := (z.chosen j).trial.1
  rw [intK_pair (z.win j).crit hc.nonnegative hc.memLp_m hc.memLp_two]
  exact hj

theorem Free.upper (z : Free p t a f) (h : Partial p f g) :
    Proper t g ∧ ∀ r : ℝ, J t g < r → ∀ᶠ j in atTop, freeValue p t a f j < r := by
  obtain ⟨hpr,hd⟩ := z.den_lower h
  refine ⟨hpr,?_⟩
  intro r hr
  let ε := (r-J t g)/4
  have hε : 0 < ε := div_pos (sub_pos.mpr hr) (by norm_num)
  filter_upwards [z.int_upper h hε,hd _ (sub_lt_self (t*entropy g) hε),
    z.remainder.2.eventually_lt_const hε] with j hi hj hk
  unfold ε J at hi hj hk
  unfold J at hr
  linarith only [hi,hj,hk,hr]

end Tf051Proof
end
end

section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile
open scoped ENNReal
noncomputable section
namespace Tf051Proof
variable {N : ℕ} {p α n : ℝ} {g : Profile N}

theorem trial_params (hN : 1 ≤ N) (hp : 1 < p) (ha : 0 < α)
    (haN : α < (N:ℝ)) (hac : α < (N:ℝ)*(p-1)) (hn : 2 ≤ n) :
    (params N α p n).IsAdmissible := by
  have h₀ := criticalParameters_isAdmissible hN hp ha haN hac
  refine ⟨hN,ha,haN,h₀.2.2.2.1,?_⟩
  change 2 * (N:ℝ) * p / (N + α) < p * n
  exact lt_of_lt_of_le h₀.2.2.2.2
    ((mul_comm 2 p).le.trans (mul_le_mul_of_nonneg_left hn (zero_le_one.trans hp.le)))

theorem gauge_ratio (hN : 2 ≤ N) (hp : 1 < p) (ha : 0 < α)
    (haN : α < (N:ℝ)) (hac : α < (N:ℝ)*(p-1)) (hn : 2 ≤ n)
    (hnn : NonnegativeAE g)
    (hm : MemLp g (ENNReal.ofReal (2/p)) (lebesgue N))
    (h2 : MemLp g 2 (lebesgue N))
    (hn' : MemLp g (ENNReal.ofReal n) (lebesgue N))
    (hD : 0 < rieszDensityEnergy N α g) :
    MemLp (densityGauge p α g) (ENNReal.ofReal n) (lebesgue N) ∧
    ratio (2/p) α n (densityGauge p α g) = ratio (2/p) α n g := by
  have h₁ : 1 ≤ N := by omega
  have hp' := zero_lt_one.trans hp
  have hP := trial_params h₁ hp ha haN hac hn
  have h₀ := criticalParameters_isAdmissible h₁ hp ha haN hac
  have hz := partial_root_nonzero_of_rieszDensityEnergy_pos h₀ hnn hm h2 hD
  have hv := partial_root_admissible hp' hm h2 α
  have hₙ : MemLp (densityRoot p g) (ENNReal.ofReal (p*n)) (lebesgue N) := by
    rw [densityRoot, one_div]
    exact root_lp hp' (by linarith) hn'
  have hfull : AdmissibleFunction (params N α p n) (densityRoot p g) := ⟨hv.1,hₙ⟩
  let c := normalizingAmplitude (zeroParameters N p (2*p) α) (densityRoot p g)
  let d := (normalizingRadius (zeroParameters N p (2*p) α) (densityRoot p g))⁻¹
  have hc : 0 < c := normalizingAmplitude_pos h₀ hv hz
  have hd : 0 < d := inv_pos.mpr (normalizingRadius_pos h₀ hv hz)
  let w := P2Mass.amplitude c (dilate d (densityRoot p g))
  have hw : AdmissibleFunction (params N α p n) w :=
    P2Mass.amplitude_admissible (hfull.dilate hd) _
  have hgw : densityGauge p α g = absPow p w := rfl
  rw [hgw]
  constructor
  · exact hw.density_memLp hP (by linarith) hP.q_gt_two.le le_rfl
  · rw [ratio_abs hN hp hn,
      quotient_amplitude_dilate hP hfull hz hc hd, ← ratio_abs hN hp hn]
    exact ratio_congr (densityRoot_density_ae hp' hnn)

theorem compact_centered (hN : 2 ≤ N) (hp : 1 < p) (ha : 0 < α) (haN : α < (N:ℝ))
    (hac : α < (N:ℝ)*(p-1)) (hn : 2 ≤ n) {f : Profile N} {K : NNReal} {B R : ℝ}
    (hR : 0 ≤ R) (hf : LipschitzWith K f) (hB : ∀ x, 0 ≤ f x ∧ f x ≤ B)
    (hsupport : ∀ x, R < ‖x‖ → f x = 0) {r : ℝ} (hr : 0 < r)
    (hrt : r < ratio (2/p) α n f) :
    ∃ g : Profile N, CenterTrial p n g ∧ r < ratio (2/p) α n g := by
  have h₁ : 1 ≤ N := by omega
  have hp' := zero_lt_one.trans hp
  have hm : 0 < 2/p := by positivity
  have hn' : 0 < n := by linarith
  have h₀ := criticalParameters_isAdmissible h₁ hp ha haN hac
  let g := OriginalRearrangement.schwarzRearrangement (N := N) f
  have hmem (e : ENNReal) := compact_test_memLp hf.continuous hsupport e
  have hf' : NonnegativeAE f := .of_forall fun x => (hB x).1
  have hrepr : OriginalRearrangement.IsSymmetricDecreasingRearrangement f g :=
    schwarzRearrangement_spec_of_nonnegative_memLp_two h₁ (hmem 2) hf'
  have hgn : NonnegativeAE g := .of_forall hrepr.target_nonnegative
  have hgm := hrepr.memLp hm (hmem _)
  have hg₂ : MemLp g 2 (lebesgue N) := by
    simpa only [ENNReal.ofReal_ofNat] using
      hrepr.memLp (by norm_num : (0 : ℝ) < 2) (hmem _)
  have hgn' := hrepr.memLp hn' (hmem _)
  have hcmp : rieszDensityEnergy N α f ≤ rieszDensityEnergy N α g :=
    (compact_test_schwarz_riesz_data h₁ ha haN hR hf hB hsupport).2
  have he₁ : intK α f = rieszDensityEnergy N α f := intK_pair h₀ hf' (hmem _) (hmem _)
  have he₂ : intK α g = rieszDensityEnergy N α g := intK_pair h₀ hgn hgm hg₂
  have hden : 0 ≤ localLq (2/p) f ^ aExp N (2/p) α n * localLq n f ^ bExp N (2/p) α n :=
    mul_nonneg (Real.rpow_nonneg (localLq_nonneg _ _) _) (Real.rpow_nonneg (localLq_nonneg _ _) _)
  have hD : 0 < rieszDensityEnergy N α g := by
    apply lt_of_lt_of_le _ hcmp
    rw [← he₁]
    by_contra! h
    exact (hr.trans hrt).not_ge (div_nonpos_of_nonpos_of_nonneg h hden)
  have hclass := (densityGauge_data h₁ hp ha haN hac hgn hgm hg₂ hD).2.2.1
  have hrad := densityGauge_centered_of_rearrangement h₁ hp ha haN hac hrepr hgm hg₂ hD
  obtain ⟨hreg,hratio⟩ := gauge_ratio hN hp ha haN hac hn hgn hgm hg₂ hgn' hD
  refine ⟨densityGauge p α g, ⟨hclass,hrad,hreg⟩, ?_⟩
  rw [hratio]
  apply hrt.trans_le
  unfold ratio
  rw [hrepr.localLq_eq hm (hmem _), hrepr.localLq_eq hn' (hmem _), he₁, he₂]
  exact div_le_div_of_nonneg_right hcmp hden

end Tf051Proof
end
end

section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile
open scoped ENNReal
noncomputable section
namespace Tf051Proof


variable {N : ℕ} {p α t : ℝ} {a : ℕ → ℝ} {f : ℕ → Profile N} {g v : Profile N}

theorem Window.comparison (h : Window N p α t) (hv : Chosen p α t v)
    (hg : Raw p g) {K : ℝ} (hb : Height g K) (hpos : 0 < ratio (2/p) α (2+α*t) g) :
    testValue p α t g ≤ testValue p α t v + α := by
  by_contra! hbad
  unfold testValue at hbad
  have hx := (Real.lt_log_iff_exp_lt hpos).mp ((lt_div_iff₀ h.ha).mp hbad)
  have hr := Real.exp_pos ((testValue p α t v+α)*α)
  obtain ⟨w,L,B,R,hR,hw,hB,hS,hrw⟩ := hg.compact_approx (hg.higher hb h.hu) h.crit h.hu hx
  obtain ⟨u,hu,hru⟩ := compact_centered h.hN h.hp h.ha h.haN h.hac h.hu hR hw hB hS hr hrw
  have hlog := (Real.lt_log_iff_exp_lt (h.range hu).1).mpr hru
  exact (hv.best u hu).not_gt ((lt_div_iff₀ h.ha).mpr hlog)

theorem Free.lower_test (z : Free p t a f) : LowerTest N p t (freeValue p t a f) := by
  intro g hg K hb r hr
  obtain ⟨hpos,hlim⟩ := hg.ratio_limit (z.win 0).hn (z.win 0).hp hb z.ha
    (fun j => (z.win j).ha) (tendsto_const_nhds (x := t)) (fun j => (z.win j).ht)
  have hlim' := hlim.sub z.ha
  rw [sub_zero] at hlim'
  filter_upwards [hpos,hlim'.eventually_const_lt hr] with j hj hj'
  have h := (z.win j).comparison (z.chosen j) hg hb hj
  exact hj'.trans_le (sub_le_iff_le_add.mpr h)

theorem champion_exists {N : ℕ} {p t : ℝ} (hN : 2 ≤ N) (hp : 1 < p) (hp2 : p < 2)
    (ht : 0 ≤ t) : ∃ g : Profile N, Champion p t g := by
  obtain ⟨a,f,h⟩ := free_exists hN hp hp2 ht
  obtain ⟨j,g,hj,hg⟩ := h.extract
  obtain ⟨hpr,hu⟩ := (h.restrict hj).upper hg
  have hw := (h.lower_test.all (h.win 0).hn hp).winner hj hu
  exact ⟨g,hg.recover hN hp ht hpr hw⟩

end Tf051Proof
end
end
