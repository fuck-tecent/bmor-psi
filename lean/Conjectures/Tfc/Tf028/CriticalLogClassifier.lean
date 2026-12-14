import Conjectures.Tfc.Tf028.CriticalLogCenteredClassifier

noncomputable section
open Set MeasureTheory Filter
open scoped Topology
namespace TfcTf000.CriticalLog
open NewtonRepresentation NewtonAngular

theorem exists_unique_centered_log_profile_whole_limit
    {N : ℕ} (hN : 1 ≤ N) {q : ℝ} (hq : 2 < q) :
    ∃ rho : Profile N,
      IsGlobalMaximizer N (q / 2) rho ∧ CenteredRadial rho ∧
      RegularRadialData N (q / 2) rho ∧
      (∀ f : Profile N, IsGlobalMaximizer N (q / 2) f →
        CenteredRadial f → f =ᵐ[lebesgue N] rho) ∧
      ∀ (alpha : ℕ → ℝ) (u : ℕ → Profile N),
        (∀ n : ℕ, 0 < alpha n ∧ alpha n < (N : ℝ)) →
        Tendsto alpha atTop (𝓝 (N : ℝ)) →
        (∀ n : ℕ,
          IsGroundState (AlphaZero.zeroParameters N 2 q (alpha n)) (u n)) →
        Tendsto (fun n => eLpNorm
          (normalizedDensity N q (alpha n) (u n) - rho)
          1 (lebesgue N)) atTop (𝓝 (0 : ENNReal)) ∧
        Tendsto (fun n => eLpNorm
          (normalizedDensity N q (alpha n) (u n) - rho)
          (ENNReal.ofReal (q / 2)) (lebesgue N)) atTop (𝓝 (0 : ENNReal)) ∧
        Tendsto (fun n => eLpNorm
          (normalizedRoot N q (alpha n) (u n) - densityRoot rho)
          2 (lebesgue N)) atTop (𝓝 (0 : ENNReal)) ∧
        Tendsto (fun n => eLpNorm
          (normalizedRoot N q (alpha n) (u n) - densityRoot rho)
          (ENNReal.ofReal q) (lebesgue N)) atTop (𝓝 (0 : ENNReal)) := by
  have hb : 1 < q / 2 := by linarith
  have h2b : 2 * (q / 2) = q := by ring
  obtain ⟨rho0, hmax0, hrad0, hheight0⟩ := exists_centered_log_maximizer hN hb
  let rho : Profile N := logContinuousRepresentative N (q / 2) rho0
  have hdata := hmax0.logContinuousRepresentative_data hN hb
  have hmax : IsGlobalMaximizer N (q / 2) rho := hdata.2.1
  have hrad : CenteredRadial rho := hrad0.logContinuousRepresentative hN hb hmax0
  have hregular : RegularRadialData N (q / 2) rho :=
    hmax0.logContinuousRepresentative_regular hN hb hrad0
  have hunique : ∀ f : Profile N, IsGlobalMaximizer N (q / 2) f →
      CenteredRadial f → f =ᵐ[lebesgue N] rho :=
    fun f hf hfr => hf.centered_log_eq_ae hN hb hfr hmax hrad
  refine ⟨rho, hmax, hrad, hregular, hunique, ?_⟩
  intro alpha u halpha hlim hu
  let D1 : ℕ → ENNReal := fun n =>
    eLpNorm (normalizedDensity N q (alpha n) (u n) - rho) 1 (lebesgue N)
  let Db : ℕ → ENNReal := fun n =>
    eLpNorm (normalizedDensity N q (alpha n) (u n) - rho)
      (ENNReal.ofReal (q / 2)) (lebesgue N)
  let R2 : ℕ → ENNReal := fun n =>
    eLpNorm (normalizedRoot N q (alpha n) (u n) - densityRoot rho) 2 (lebesgue N)
  let Rq : ℕ → ENNReal := fun n =>
    eLpNorm (normalizedRoot N q (alpha n) (u n) - densityRoot rho)
      (ENNReal.ofReal q) (lebesgue N)
  have hsub : ∀ ns : ℕ → ℕ, Tendsto ns atTop atTop →
      ∃ ms : ℕ → ℕ,
        Tendsto (fun n => D1 (ns (ms n))) atTop (𝓝 (0 : ENNReal)) ∧
        Tendsto (fun n => Db (ns (ms n))) atTop (𝓝 (0 : ENNReal)) ∧
        Tendsto (fun n => R2 (ns (ms n))) atTop (𝓝 (0 : ENNReal)) ∧
        Tendsto (fun n => Rq (ns (ms n))) atTop (𝓝 (0 : ENNReal)) := by
    intro ns hns
    let epsilon : ℕ → ℝ := fun n => (N : ℝ) - alpha (ns n)
    have he : ∀ n : ℕ, 0 < epsilon n :=
      fun n => sub_pos.mpr (halpha (ns n)).2
    have heLim : Tendsto epsilon atTop (𝓝 (0 : ℝ)) := by
      have h : Tendsto (fun n : ℕ => (N : ℝ) - alpha (ns n)) atTop
          (𝓝 ((N : ℝ) - (N : ℝ))) :=
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (N : ℝ)) atTop
          (𝓝 (N : ℝ))).sub (hlim.comp hns)
      simpa only [sub_self, Pi.sub_apply, Function.comp_def, epsilon] using h
    have huSub : ∀ n : ℕ,
        IsGroundState (AlphaZero.zeroParameters N 2 (2 * (q / 2))
          ((N : ℝ) - epsilon n)) (u (ns n)) := by
      intro n
      have hAlpha : (N : ℝ) - epsilon n = alpha (ns n) := by
        dsimp only [epsilon]
        ring
      change IsGroundState (⟨N, (N : ℝ) - epsilon n, 2, 2 * (q / 2)⟩ : Parameters) (u (ns n))
      rw [hAlpha, h2b]
      exact hu (ns n)
    obtain ⟨ms, hms, eta, hmaxEta, hradEta, hheightEta, hae, hD1, hDb, hR2, hRq⟩ :=
      every_original_log_maximizing_subsequence hN hb he heLim huSub
    have hEq : eta =ᵐ[lebesgue N] rho := hunique eta hmaxEta hradEta
    have hRootEq : densityRoot eta =ᵐ[lebesgue N] densityRoot rho := by
      filter_upwards [hEq] with x hx
      change |eta x| ^ (1 / 2 : ℝ) = |rho x| ^ (1 / 2 : ℝ)
      rw [hx]
    simp only [h2b, epsilon, sub_sub_cancel] at hD1 hDb hR2 hRq
    have hDensityNorm : ∀ n : ℕ, ∀ p : ENNReal,
        eLpNorm (normalizedDensity N q (alpha (ns (ms n))) (u (ns (ms n))) - eta)
            p (lebesgue N) =
          eLpNorm (normalizedDensity N q (alpha (ns (ms n))) (u (ns (ms n))) - rho)
            p (lebesgue N) := by
      intro n p
      apply eLpNorm_congr_ae
      filter_upwards [hEq] with x hx
      change normalizedDensity N q (alpha (ns (ms n))) (u (ns (ms n))) x - eta x =
        normalizedDensity N q (alpha (ns (ms n))) (u (ns (ms n))) x - rho x
      rw [hx]
    have hRootNorm : ∀ n : ℕ, ∀ p : ENNReal,
        eLpNorm (normalizedRoot N q (alpha (ns (ms n))) (u (ns (ms n))) - densityRoot eta)
            p (lebesgue N) =
          eLpNorm (normalizedRoot N q (alpha (ns (ms n))) (u (ns (ms n))) - densityRoot rho)
            p (lebesgue N) := by
      intro n p
      apply eLpNorm_congr_ae
      filter_upwards [hRootEq] with x hx
      change normalizedRoot N q (alpha (ns (ms n))) (u (ns (ms n))) x - densityRoot eta x =
        normalizedRoot N q (alpha (ns (ms n))) (u (ns (ms n))) x - densityRoot rho x
      rw [hx]
    refine ⟨ms, hD1.congr' (Eventually.of_forall (fun n => hDensityNorm n 1)),
      hDb.congr' (Eventually.of_forall (fun n => hDensityNorm n (ENNReal.ofReal (q / 2)))),
      hR2.congr' (Eventually.of_forall (fun n => hRootNorm n 2)),
      hRq.congr' (Eventually.of_forall (fun n => hRootNorm n (ENNReal.ofReal q)))⟩
  exact ⟨Filter.tendsto_of_subseq_tendsto (fun ns hns => by
      obtain ⟨ms, h1, hb, h2, hq⟩ := hsub ns hns
      exact ⟨ms, h1⟩),
    Filter.tendsto_of_subseq_tendsto (fun ns hns => by
      obtain ⟨ms, h1, hb, h2, hq⟩ := hsub ns hns
      exact ⟨ms, hb⟩),
    Filter.tendsto_of_subseq_tendsto (fun ns hns => by
      obtain ⟨ms, h1, hb, h2, hq⟩ := hsub ns hns
      exact ⟨ms, h2⟩),
    Filter.tendsto_of_subseq_tendsto (fun ns hns => by
      obtain ⟨ms, h1, hb, h2, hq⟩ := hsub ns hns
      exact ⟨ms, hq⟩)⟩

end TfcTf000.CriticalLog
