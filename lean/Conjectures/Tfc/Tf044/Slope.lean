import Conjectures.Tfc.Tf044.Jump
import Conjectures.Tfc.Tf044.Derivative
import Conjectures.Tfc.Tf044.Riesz
import Conjectures.Tfc.Tf044.Near
import Conjectures.Tfc.Tf044.Flux
noncomputable section
open MeasureTheory TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile Filter Set Topology
open scoped ENNReal
namespace TF44
variable {N : ℕ} {m α : ℝ} {f h : Profile N} {v : ℝ → ℝ}

def base (N : ℕ) := Real.log 2+deriv Real.Gamma ((N:ℝ)/4)/Real.Gamma ((N:ℝ)/4)
def part (h : Profile N) := (∫ x,Real.log ‖x‖*h x^2)-base N*massL2 h
def jj (N : ℕ) (v : ℝ→ℝ) (a : ℝ) := ∫ p, jump N a v p ∂dv N
def diff (N : ℕ) (v : ℝ→ℝ) (a : ℝ) :=
  (kappa N a*(∫ x, ‖x‖^a*(pull N v x)^2)-massL2 (pull N v))/a

lemma asymptotic (hn : 1 ≤ N) (hv : Measurable v)
    (hh : MemLp (pull N v) 2 volume)
    (hi : Integrable (fun x=>Real.log ‖x‖*(pull N v x)^2) volume)
    {ε : ℝ} (hp : 0<ε) (he : Integrable (fun x=>‖x‖^ε*(pull N v x)^2) volume) :
    Tendsto (diff N v) (𝓝[>] 0) (𝓝 (part (pull N v))) ∧
    ∀ᶠ a : ℝ in 𝓝[>] 0, Integrable (jump N a v) (dv N) ∧
      Dot042.slopeQ a (pull N v) = diff N v a - (rieszConstant N a/a/2)*jj N v a := by
  obtain ⟨e,t⟩ := massSlope hn hh hi hp he
  refine ⟨t,?_⟩
  have hn' : (0:ℝ) < N := by exact_mod_cast hn
  filter_upwards [e,self_mem_nhdsWithin,(gt_mem_nhds (half_pos hn')).filter_mono nhdsWithin_le_nhds]
    with a ha ha' hN
  have ap : 0<a := ha'
  obtain ⟨_,hj,eq⟩ := groundPair hn hv (riesz hn ap hN) ha ap (hN.trans (half_lt_self hn'))
  refine ⟨hj,?_⟩
  unfold Dot042.slopeQ rieszDensityEnergy diff jj
  rw [eq]
  ring

lemma kineticOfNear (hn : 1 ≤ N) (hm : 0 < m) (hu : m < 2) (hv : Measurable v)
    (hl : MemLp v 2 volume) (hh : Dot042.Domain m (pull N v))
    (hi : Integrable (fun x=>Real.log ‖x‖*(pull N v x)^2) volume)
    {ε : ℝ} (hp : 0<ε) (he : Integrable (fun x=>‖x‖^ε*(pull N v x)^2) volume) :
    Integrable (kinetic ((N:ℝ)/2) v) volume := by
  obtain ⟨t,e⟩ := asymptotic hn hv hh.l2 hi hp he
  have hs := Dot042.slope_tendsto hn hm hu hh
  have hk : 0 < 1/sphereCoefficient N/2 := half_pos (one_div_pos.mpr (sphereCoefficient_pos hn))
  have ht := (t.sub hs).div ((rieszConstant_div_alpha_tendsto hn).div_const 2) hk.ne'
  apply (flux hn hv hl).1.mp
  refine jumpFinite hv (e.mono fun _ h => h.1) (ht.congr' ?_)
  have hn' : (0:ℝ) < N := by exact_mod_cast hn
  filter_upwards [e,self_mem_nhdsWithin,(gt_mem_nhds hn').filter_mono nhdsWithin_le_nhds]
    with a h ha hN
  have hp' : 0 < rieszConstant N a/a/2 := half_pos (div_pos (rieszConstant_pos ha hN) ha)
  change (diff N v a - Dot042.slopeQ a (pull N v))/(rieszConstant N a/a/2) = jj N v a
  rw [h.2,sub_sub_cancel,mul_div_cancel_left₀ _ hp'.ne']

lemma formOfKinetic (hn : 1 ≤ N) (hm : 0 < m) (hu : m < 2) (hv : Measurable v)
    (hl : MemLp v 2 volume) (hf : MemLp (pull N v) (ENNReal.ofReal m) volume)
    (hh : MemLp (pull N v) 2 volume)
    (hi : Integrable (fun x=>Real.log ‖x‖*(pull N v x)^2) volume)
    {ε : ℝ} (hp : 0<ε) (he : Integrable (fun x=>‖x‖^ε*(pull N v x)^2) volume)
    (hk : Integrable (kinetic ((N:ℝ)/2) v) volume) :
    FiniteNearForm (pull N v) ∧ criticalForm (pull N v) =
      part (pull N v)-sphereCoefficient N/2*(∫ ξ,kinetic ((N:ℝ)/2) v ξ) := by
  obtain ⟨t,e⟩ := asymptotic hn hv hh hi hp he
  obtain ⟨hij,eq⟩ := flux hn hv hl
  have tj := jumpConv hv (hij.mpr hk) (e.mono fun _ h => h.1)
  have ts := t.sub (((rieszConstant_div_alpha_tendsto hn).div_const 2).mul tj)
  rw [eq,show 1/sphereCoefficient N/2*((sphereCoefficient N)^2*(∫ ξ,kinetic ((N:ℝ)/2) v ξ)) =
      sphereCoefficient N/2*(∫ ξ,kinetic ((N:ℝ)/2) v ξ) by
        have := sphereCoefficient_pos hn
        field_simp] at ts
  exact near hn hm hu hf hh (ts.congr' (e.mono fun _ h => h.2.symm))
end TF44
