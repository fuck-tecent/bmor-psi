import Conjectures.Tfc.Tf022Part01.CriticalTrialComparison
import Conjectures.Tfc.Tf022Part01.CutoffCost
open TfcTf000 MeasureTheory Filter Topology HardCap
namespace CriticalScale
theorem energy_ceiling {N : ℕ} {α p r : ℝ} (hn : 1≤N) (ha : 0<α) (han : α<N) (hp : 0<p) (hr2 : 2<r)
    (hr : r=2*N*p/((N:ℝ)+α)) {q : ℕ → ℝ} (hq : Tendsto q atTop (𝓝 r)) (hqr : ∀ n, r<q n)
    {u : ℕ → Profile N} (hg : ∀ n, IsGroundState ⟨N,α,p,q n⟩ (u n))
    {e : ℝ} (he : Tendsto (fun n => energy ⟨N,α,p,q n⟩ (u n)) atTop (𝓝 e))
    {b : Profile N} (hm : AEStronglyMeasurable b (lebesgue N)) (hb : ∀ x, |b x|≤1)
    (hI : Integrable (absPow r b) (lebesgue N)) (hJ : 0<localLq r b)
    (hrow : ∀ x, Integrable (fun y => rieszKernel N α (x-y)*absPow p b y) (lebesgue N))
    (hbal : ∀ x, potential ⟨N,α,p,0⟩ b x*absPow p b x=absPow r b x) :
    e≤α/(2*N*p)*localLq r b := by
  let J := localLq r b
  let B := fun n => localLq r (ballCut n b)
  let D := fun n => interaction ⟨N,α,p,0⟩ (ballCut n b)
  have hn0 : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hr0 : 0<r := by linarith
  have hBB : Tendsto B atTop (𝓝 J) := cutoff_cost hm hr0 hI
  have hDD : Tendsto D atTop (𝓝 J) := by
    have heq := funext hbal
    have h := cutoff_interaction ha han hp b hm hrow (heq ▸ hI)
    change Tendsto D atTop (𝓝 (∫ x, potential ⟨N,α,p,0⟩ b x*absPow p b x ∂lebesgue N)) at h
    rwa [heq] at h
  have hX : 2*p*N*(J/r)/(((N:ℝ)+α)*J)=1 := by
    have : J≠0 := hJ.ne'
    rw [hr]; field_simp <;> ring
  have hratio : Tendsto (fun n => Restoration.restoringRatio N α p (B n/r) (D n)) atTop (𝓝 1) := by
    rw [←hX]
    exact ((hBB.div_const r).const_mul _).div (hDD.const_mul _) (mul_pos (add_pos hn0 ha) hJ).ne'
  have hcost := ((hBB.div_const r).const_mul (α/((N:ℝ)+α))).mul (hratio.rpow_const (p:=(N:ℝ)/α) (Or.inl one_ne_zero))
  have he0 : e≤α/((N:ℝ)+α)*(J/r)*(1:ℝ)^((N:ℝ)/α) := by
    apply ge_of_tendsto hcost
    filter_upwards [hBB.eventually (lt_mem_nhds hJ),hDD.eventually (lt_mem_nhds hJ)] with n hnB hnD
    have hcap x : |ballCut n b x|≤1 := by
      by_cases h : x∈Metric.ball (0:Space N) (n:ℝ)
      · simpa [ballCut,h] using hb x
      · simp [ballCut,h]
    have hnz : NonzeroAE (ballCut n b) := by
      intro hh
      have hz : absPow r (ballCut n b) =ᵐ[lebesgue N] 0 := hh.mono fun x hx => by
        change |ballCut n b x|^r=0
        change ballCut n b x=0 at hx
        simp [hx,hr0.ne']
      have hzero := integral_congr_ae hz
      change 0<∫ x, absPow r (ballCut n b) x ∂lebesgue N at hnB
      simpa [hzero] using hnB
    exact trial_comparison hn ha hp hr2 hr hq hqr hg he _ (cutoff_mem_two hm hb n) (ae_of_all _ hcap) hnz hnB hnD
  rw [Real.one_rpow,mul_one,hr] at he0
  convert he0 using 1
  field_simp <;> ring
end CriticalScale
