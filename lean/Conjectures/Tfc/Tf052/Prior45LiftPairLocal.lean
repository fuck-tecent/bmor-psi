import Conjectures.Tfc.Tf052.Prior45LiftPairEvent
import Conjectures.Tfc.Tf052.Prior45LocalDefs
noncomputable section
namespace TF45
open MeasureTheory TfcTf000 TfcTf000.CriticalProfile TfcTf000.AlphaZero Filter Topology

private lemma pairingLim {N : ℕ} {f g : Profile N} {v : ℕ → Profile N}
    (hf : MemLp f 2 (lebesgue N)) (hg : MemLp g 2 (lebesgue N))
    (hv : ∀ i, MemLp (v i) 2 (lebesgue N))
    (ht : Tendsto (fun i => massL2 (v i-g)) atTop (𝓝 0)) :
    Tendsto (fun i => l2Pairing (v i) f) atTop (𝓝 (l2Pairing g f)) := by
  have hh := ht.sqrt.mul_const (Real.sqrt (massL2 f))
  rw [Real.sqrt_zero,zero_mul] at hh
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh (fun _=> norm_nonneg _) ?_
  intro i
  have e : l2Pairing (v i-g) f = l2Pairing (v i) f - l2Pairing g f := by
    simp only [l2Pairing,Pi.sub_apply,sub_mul]
    exact integral_sub ((hv i).integrable_mul hf) (hg.integrable_mul hf)
  dsimp only
  rw [Real.norm_eq_abs,← e]
  exact liftPairCS hf ((hv i).sub hg)

theorem localQ {N : ℕ} (hN : 1 ≤ N) {p α : ℝ} (hp : 1 < p) (_hp2 : p < 2)
    (ha : 0 < α) (haN : α < (N : ℝ)) (hac : α < (N:ℝ)*(p-1))
    {f g : Profile N} {r : ℝ} (hf : DensityClass N (2/p) f) (hr : CenteredRadial f)
    (hg : DensityClass N (2/p) g) (hpair : 1-r < l2Pairing g f)
    (hmax : ∀ v : Profile N, DensityClass N (2/p) v → 1-r < l2Pairing v f →
      rieszDensityEnergy N α v ≤ rieszDensityEnergy N α g) : LocalQ p α g := by
  unfold LocalQ
  by_contra! hn
  let e i := 1 / ((i:ℕ) + 1 : ℝ)
  have te : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose v hv hm hv2 h0 h1 hbad using fun i => hn (e i) (by unfold e; positivity)
  have t0 : Tendsto (fun i => massL2 (v i-g)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds te
      (fun _ => integral_nonneg fun _ => sq_nonneg _) (fun i => (h0 i).le)
  have t1 : Tendsto (fun i => localLq (2/p) (v i)) atTop (𝓝 1) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds te (fun _ => norm_nonneg _)
        (fun i => by rw [Real.norm_eq_abs]; exact (h1 i).le))
  have t2 : Tendsto (fun i => massL2 (v i)) atTop (𝓝 1) := by
    have h := (t0.add ((pairingLim hg.memLp_two hg.memLp_two hv2 t0).const_mul 2)).sub_const 1
    have e' : l2Pairing g g = massL2 g := by simp only [l2Pairing,massL2,pow_two,abs_mul_abs_self]
    rw [e',hg.moment_two,show (0:ℝ)+2*1-1=1 by norm_num] at h
    refine h.congr' (Eventually.of_forall fun i => ?_)
    dsimp only
    linarith only [liftSub hg.memLp_two (hv2 i),hg.moment_two]
  obtain ⟨B,hb,hB⟩ := exists_between hpair
  have ev := gaugeEventual hN hp hf hr hb (a:=fun _ => α) t1 t2 (by
    filter_upwards [(pairingLim hf.memLp_two hg.memLp_two hv2 t0).eventually
      (lt_mem_nhds hB)] with i hi using ⟨hv i,hv2 i,hi.le⟩)
  obtain ⟨i,hi,hm1,hm2⟩ := (ev.and ((t1.eventually (lt_mem_nhds zero_lt_one)).and
    (t2.eventually (lt_mem_nhds zero_lt_one)))).exists
  have e' : densityRestoringQuotient p g α = rieszDensityEnergy N α g := by
    simp [densityRestoringQuotient,criticalTrialDenominator,hg.moment_m,hg.moment_two,rieszDensityEnergy]
  have hq := hbad i
  rw [e'] at hq
  have he : 0 < rieszDensityEnergy N α (v i) := by
    have ht := (hg.rieszDensityEnergy_pos hN hp ha haN hac).trans hq
    have ht0 := (lt_div_iff₀ (criticalTrialDenominator_pos N p hm1 hm2 α)).mp ht
    simpa only [zero_mul] using! ht0
  obtain ⟨_,_,hd,heq⟩ := densityGauge_data hN hp ha haN hac (hv i) (hm i) (hv2 i) he
  have hle := hmax _ hd hi
  rw [heq] at hle
  exact hq.not_ge hle
end TF45
