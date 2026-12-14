import Conjectures.Tfc.Tf022Part01.CriticalTrialComparison
open TfcTf000 HardCap MeasureTheory Filter Topology
namespace CriticalScale

theorem interaction_le_of_equal_cost {N α p r B D e : ℝ}
    (hn : 0<N) (ha : 0<α) (hp : 0<p) (hb : 0<B) (hd : 0<D)
    (hr : r=2*N*p/(N+α)) (he : (2*p*N/α)*e=B)
    (h : e ≤ Restoration.restoredEnergy N α p (B/r) D) : D≤B := by
  have hna := add_pos hn ha
  have hr0 : 0<r := hr ▸ div_pos (by positivity) hna
  have hratio : Restoration.restoringRatio N α p (B/r) D = B/D := by
    unfold Restoration.restoringRatio
    rw [hr]
    field_simp <;> ring
  have hc : α/(N+α)*(B/r)=e := by
    rw [←he,hr]
    field_simp <;> ring
  have hepos : 0<e := by
    rw [←hc]
    positivity
  rw [Restoration.restoredEnergy, hratio, hc] at h
  by_contra! hlt
  have hpow := Real.rpow_lt_one (div_nonneg hb.le hd.le) ((div_lt_one hd).mpr hlt) (div_pos hn ha)
  nlinarith [mul_pos hepos (sub_pos.mpr hpow)]

theorem equal_mass_trial_optimal {N : ℕ} {α p r e J : ℝ}
    (hn : 1≤N) (ha : 0<α) (hp : 0<p) (hr2 : 2<r)
    (hr : r=2*N*p/((N:ℝ)+α)) {q : ℕ → ℝ} (hq : Tendsto q atTop (𝓝 r))
    (hqr : ∀ n, r<q n) {u : ℕ → Profile N} (hg : ∀ n, IsGroundState ⟨N,α,p,q n⟩ (u n))
    (he : Tendsto (fun n => energy ⟨N,α,p,q n⟩ (u n)) atTop (𝓝 e))
    (hcost : (2*p*N/α)*e=J) (v : Profile N) (h2 : MemLp v 2 (lebesgue N))
    (hv : ∀ᵐ x ∂lebesgue N, |v x|≤1) (hnz : NonzeroAE v) (hJ : 0<J)
    (hm : localLq r v=J) : interaction ⟨N,α,p,0⟩ v ≤ J := by
  by_cases hd : 0 < interaction ⟨N,α,p,0⟩ v
  · have h := trial_comparison hn ha hp hr2 hr hq hqr hg he v h2 hv hnz (hm ▸ hJ) hd
    rw [hm] at h
    exact interaction_le_of_equal_cost (by exact_mod_cast (show 0<N by omega)) ha hp hJ hd hr hcost h
  · exact (le_of_not_gt hd).trans hJ.le
end CriticalScale
