import Conjectures.Tfc.Tf052.Prior45MorsePull
import Conjectures.Tfc.Tf052.Prior45LocalPhys

namespace TF45
open TfcTf000 TfcTf000.CriticalProfile MeasureTheory MeasureTheory.Measure Filter Topology
variable {N : ℕ} {p α : ℝ} {g : Profile N}

theorem physicalMorseQ (d : TF45Base.Domain N α p (2*p))
    (dg : DensityClass N (2/p) g) (hg : LocalQ p α g)
    {w : Profile N} (he : w =ᵐ[volume] phys p α g) :
    MorseQ p α (absPow p w) := by
  obtain ⟨hc,ht,_⟩ := physData d dg
  have hp : 1 < p := d.adm.p_gt_one
  refine scaledMorseQ (N := N) d.adm.1 hp d.adm hc ht dg hg ?_
  let t := physScale p α g
  let c := criticalPhysicalAmplitude N p α
  have hr : ∀ᵐ x ∂(volume : Measure (Space N)), absPow p (densityRoot p g) x = g x :=
    densityRoot_density_ae (zero_lt_one.trans hp) dg.nonnegative
  filter_upwards [he, (quasiMeasurePreserving_smul (volume : Measure (Space N))
    (inv_ne_zero ht.ne')).ae hr] with x hx hx'
  change absPow p w x = c^p * g (t⁻¹ • x)
  change absPow p (densityRoot p g) (t⁻¹ • x) = g (t⁻¹ • x) at hx'
  change w x = c * densityRoot p g (t⁻¹ • x) at hx
  rw [← hx']
  change |w x| ^ p = _
  rw [hx]
  exact P2Mass.absPow_amplitude p (densityRoot p g) hc.le (t⁻¹ • x)

theorem liftDomain (hN : 1 ≤ N) (hp : 1 < p) (hp2 : p < 2) :
    ∀ᶠ a : ℝ in 𝓝[>] 0, TF45Base.Domain N a p (2*p) := by
  have hn : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N from hN)
  filter_upwards [eventually_mem_nhdsWithin,
    (gt_mem_nhds (lt_min two_pos hn)).filter_mono nhdsWithin_le_nhds,
    (gt_mem_nhds (mul_pos hn (sub_pos.mpr hp))).filter_mono nhdsWithin_le_nhds]
    with a ha hlow hac
  exact ⟨criticalParameters_isAdmissible hN hp ha (lt_min_iff.mp hlow).2 hac,
    hlow, hp2, le_rfl⟩

end TF45
