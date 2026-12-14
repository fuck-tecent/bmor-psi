import Conjectures.Tfc.Tf024.LimitMinimality
import Conjectures.Tfc.Tf024.LimitInteraction
open TfcTf000 MeasureTheory Filter RadialBoundary
open scoped Topology
namespace HardCap
set_option maxHeartbeats 850000 in
theorem limit_energy {N : ℕ} {α p : ℝ} (hn : 1≤N) (ha : 0<α) (han : α<N)
    (hp : 1+α/N<p) (hp2 : p<2) {q : ℕ → ℝ} (hq : Tendsto q atTop atTop)
    {v : ℕ → Profile N} (hg : ∀ j, IsGroundState ⟨N,α,p,q j⟩ (v j))
    (hw : ∀ j, Nonempty (WeakRadialWitness (v j))) (hc : ∀ j, Continuous (v j))
    {u V : Profile N} (hu : Continuous u) (hV : Continuous V) (hzero : u 0=1)
    (hv : TendstoUniformly v u atTop) (hf : TendstoUniformly (fun j => potential ⟨N,α,p,q j⟩ (v j)) V atTop)
    (hnn : ∀ x, 0≤V x) (hl : ∀ x, u x=min ((V x)^(1/(2-p))) 1 ∧ V x=potential ⟨N,α,p,0⟩ u x) :
    let A := massL2 u
    let D := interaction ⟨N,α,p,0⟩ u
    let J := ∫ x, max (V x-1) 0 ∂lebesgue N
    Tendsto (fun j => localLq (q j) (v j)) atTop (𝓝 J) ∧ 0<J ∧
    J=((N:ℝ)*(p-1)-α)/((N:ℝ)+α)*A ∧
    Tendsto (fun j => interaction ⟨N,α,p,q j⟩ (v j)) atTop (𝓝 D) ∧ D=(N:ℝ)*p/((N:ℝ)+α)*A ∧
    MemLp u 2 (lebesgue N) ∧ NonzeroAE u ∧ (N:ℝ)*A/2-((N:ℝ)+α)*D/(2*p)=0 ∧
    (∀ w : Profile N, MemLp w 2 (lebesgue N) → (∀ᵐ x ∂lebesgue N, |w x|≤1) → NonzeroAE w →
      (N:ℝ)*massL2 w/2-((N:ℝ)+α)*interaction ⟨N,α,p,0⟩ w/(2*p)=0 →
      A/2-D/(2*p) ≤ massL2 w/2-interaction ⟨N,α,p,0⟩ w/(2*p)) := by
  intro A D J
  have hVeq : V=potential ⟨N,α,p,0⟩ u := funext fun x => (hl x).2
  obtain ⟨hiD,hiA,hd⟩ := limit_interaction hn ha han hp hp2 hq hg hw hc hu hV hv hf
  obtain ⟨hA,hB,hd'⟩ := limit_moments hn ha han hp hp2 hq hg hw hc (ae_of_all _ fun x => hv.tendsto_at x)
  have hDI : (∫ x, V x*|u x|^p ∂lebesgue N)=D := by rw [hVeq]; rfl
  rw [hDI] at hd
  have hD := tendsto_nhds_unique hd hd'
  have hJ : J=D-A := (integral_excess hp2 hnn (fun x => (hl x).1) hiD hiA).trans (by rw [hDI]; rfl)
  have hn0 : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hs := add_pos hn0 ha
  have hp0 : 0<p := by linarith [div_pos ha hn0]
  have hr : J=((N:ℝ)*(p-1)-α)/((N:ℝ)+α)*A := by
    rw [hJ,hD]; dsimp [A]; field_simp [hs.ne']; ring
  have hu2 : MemLp u 2 (lebesgue N) := (integrable_norm_rpow_iff hu.aestronglyMeasurable two_ne_zero ENNReal.ofNat_ne_top).1
    (by simpa [Real.norm_eq_abs,Real.rpow_two] using hiA)
  have hnz : NonzeroAE u := by
    intro hz
    have hh := congrFun (Measure.eq_of_ae_eq (μ:=(volume : Measure (Space N))) hz hu (continuous_const (y:=(0:ℝ)))) 0
    simp [hzero] at hh
  have hAd : AdmissibleFunction ⟨N,α,p,2⟩ u := ⟨hu2,by simpa using hu2⟩
  have hmass := hAd.massL2_pos hnz
  have hnum : 0<(N:ℝ)*(p-1)-α := by
    have hh := (div_lt_iff₀ hn0).1 (show α/N<p-1 by linarith)
    nlinarith
  have hbal : (N:ℝ)*A/2-((N:ℝ)+α)*D/(2*p)=0 := by
    rw [hD]; dsimp [A]; field_simp [hs.ne',hp0.ne']; ring
  have hBj : Tendsto (fun j => localLq (q j) (v j)) atTop (𝓝 J) := by rw [hr]; exact hB
  refine ⟨hBj,hr ▸ mul_pos (div_pos hnum hs) hmass,hr,hd,hD,hu2,hnz,hbal,?_⟩
  have hcost := (hA.div_const 2).add (hBj.div_atTop hq)
  have hE : Tendsto (fun j => energy ⟨N,α,p,q j⟩ (v j)) atTop (𝓝 (A/2-D/(2*p))) := by
    simpa only [energy,localEnergy,add_zero] using hcost.sub (hd.div_const (2*p))
  exact fun _ => limit_minimality hq hg hE
end HardCap
