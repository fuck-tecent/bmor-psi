import Conjectures.Tfc.Tf022Part01.CriticalTrialAmplitude
import Conjectures.Tfc.Tf022Part01.CappedRecovery
import Conjectures.Tfc.Tf039.AlphaZeroQuotient
open TfcTf000 HardCap MeasureTheory Filter Topology
namespace CriticalScale
theorem restored_cost_tendsto {ι : Type*} {L : Filter ι} {n α p D a : ℝ} (hn : 0<n) (ha : 0<α)
    (hp : 0<p) (hD : 0<D) (h : 0<a) {C : ι → ℝ} (hc : Tendsto C L (𝓝 a)) :
    Tendsto (fun i => Restoration.restoredEnergy n α p (C i) D) L (𝓝 (Restoration.restoredEnergy n α p a D)) :=
  (hc.const_mul _).mul (((hc.const_mul _).div_const _).rpow_const (Or.inl (Restoration.restoringRatio_pos hn ha hp h hD).ne'))
theorem trial_comparison {N : ℕ} {α p r : ℝ} (hn : 1≤N) (ha : 0<α) (hp : 0<p) (hr2 : 2<r)
    (hr : r=2*N*p/((N:ℝ)+α)) {q : ℕ → ℝ} (hq : Tendsto q atTop (𝓝 r)) (hqr : ∀ n, r<q n)
    {u : ℕ → Profile N} (hg : ∀ n, IsGroundState ⟨N,α,p,q n⟩ (u n))
    {e : ℝ} (he : Tendsto (fun n => energy ⟨N,α,p,q n⟩ (u n)) atTop (𝓝 e))
    (v : Profile N) (h2 : MemLp v 2 (lebesgue N)) (hv : ∀ᵐ x ∂lebesgue N, |v x|≤1)
    (hnz : NonzeroAE v) (hB : 0<localLq r v) (hD : 0 < interaction ⟨N,α,p,0⟩ v) :
    e≤Restoration.restoredEnergy N α p (localLq r v/r) (interaction ⟨N,α,p,0⟩ v) := by
  let A := massL2 v
  let B := localLq r v
  let D := interaction ⟨N,α,p,0⟩ v
  have hn0 : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hr0 : 0<r := by linarith
  have hA : 0≤A := integral_nonneg fun _ => sq_nonneg _
  have hqv : Tendsto (fun n => localLq (q n) v) atTop (𝓝 B) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun x => |v x|^2)
    · exact Eventually.of_forall fun n => (h2.aestronglyMeasurable.aemeasurable.abs.pow_const _).aestronglyMeasurable
    · exact Eventually.of_forall fun n => hv.mono fun x h => by
        change ‖|v x|^(q n)‖≤|v x|^2
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),←Real.rpow_two]
        exact Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg _) h (by norm_num) (hr2.trans (hqr n)).le
    · exact h2.integrable_norm_pow (by norm_num : (2:ℕ)≠0)
    · exact ae_of_all _ fun x => tendsto_const_nhds.rpow hq (Or.inr hr0)
  have bound (c : ℝ) (hc : 0<c) :
      e≤Restoration.restoredEnergy N α p (c^(2-r)*A/2+B/r) D := by
    rw [←critical_amplitude_restoration ha hn0 hr hc hp hA hB hD]
    have hC : 0<c^(2:ℝ)*A/2+c^r*B/r := by positivity
    have hD' : 0<c^(2*p)*D := mul_pos (Real.rpow_pos_of_pos hc _) hD
    have ht := ((tendsto_const_nhds.rpow hq (Or.inl hc.ne')).mul hqv).div hq hr0.ne'
    apply le_of_tendsto_of_tendsto he (restored_cost_tendsto hn0 ha hp hD' hC (ht.const_add _))
    apply Eventually.of_forall
    intro n
    let a : Parameters := ⟨N,α,p,q n⟩
    have had : AdmissibleFunction a v := ⟨h2,(capped_power h2 hv (hr2.trans (hqr n)).le).1⟩
    have had' := P2Mass.amplitude_admissible had c
    have hnz' := P2Mass.amplitude_nonzero hnz hc.ne'
    have hi : interaction a (P2Mass.amplitude c v)=c^(2*p)*D := AlphaZero.interaction_amplitude a v hc
    have hh := ground_le_restored_energy (hg n) _ had' hnz' (had'.localEnergy_pos (hg n).isAdmissible hnz') (hi ▸ hD')
    change energy (a) (u n) ≤ Restoration.restoredEnergy N α p (localEnergy a (P2Mass.amplitude c v)) (interaction a (P2Mass.amplitude c v)) at hh
    rw [hi] at hh
    simpa only [a,Pi.div_apply,localEnergy,P2Mass.massL2_amplitude,P2Mass.localLq_amplitude _ _ hc.le,Real.rpow_two,A] using hh
  have hz := tendsto_rpow_neg_atTop (sub_pos.mpr hr2)
  have ht : Tendsto (fun c : ℝ => c^(2-r)*A/2+B/r) atTop (𝓝 (B/r)) := by
    simpa only [neg_sub,zero_mul,zero_div,zero_add] using (((hz.mul_const A).div_const 2).add_const (B/r))
  exact ge_of_tendsto (restored_cost_tendsto hn0 ha hp hD (div_pos hB hr0) ht)
    ((eventually_gt_atTop (0:ℝ)).mono fun c h => bound c h)
end CriticalScale
