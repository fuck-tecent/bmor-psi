import Conjectures.Tfc.Tf052.Prior45LocalRep
noncomputable section
open MeasureTheory Filter Set TfcTf000 TfcTf000.CriticalProfile
open scoped Topology ENNReal
namespace TF45

open TfcTf000.RadialBoundary TfcTf000.BoundaryScalar
variable {N:ℕ} {p α:ℝ} {g h:Profile N}

def phys (p α : ℝ) (g : Profile N) := criticalPhysicalProfile N p α (densityRoot (N:=N) p g)
def physPot (p α : ℝ) (g : Profile N) := potential (AlphaZero.zeroParameters N p (2*p) α) (phys p α g)
def physScale (p α : ℝ) (g : Profile N) := originalRestoringScale (AlphaZero.zeroParameters N p (2*p) α)
  (P2Mass.amplitude (criticalPhysicalAmplitude N p α) (densityRoot (N:=N) p g))

lemma physHac (d : TF45Base.Domain N α p (2*p)) : α < N*(p-1) := by
  have hn : (0:ℝ)<N := d.adm.N_pos_real
  have ha : ((N:ℝ)+α)/N<p := d.adm.2.2.2.1
  linarith [(div_lt_iff₀ hn).mp ha]

lemma physData (d : TF45Base.Domain N α p (2*p)) (dg : DensityClass N (2/p) g) :
    0<criticalPhysicalAmplitude N p α ∧ 0<physScale p α g ∧
    massL2 (phys p α g) = (physScale p α g)^N*(criticalPhysicalAmplitude N p α)^2 := by
  have hp : 1 < p := d.adm.p_gt_one
  have hp0 := zero_lt_one.trans hp
  have hc := (criticalPhysicalAmplitude_data (N:=N) d.adm.1 hp d.adm.2.1 d.adm.2.2.1 (physHac d)).1
  have ht : 0<physScale p α g :=
    (P2Mass.amplitude_admissible (dg.root_admissible hp0 α) _).restoringScale_pos
      d.adm (P2Mass.amplitude_nonzero (dg.root_nonzero hp0) hc.ne')
  refine ⟨hc,ht,?_⟩
  change massL2 (dilate (physScale p α g) (P2Mass.amplitude (criticalPhysicalAmplitude N p α)
    (densityRoot (N:=N) p g))) = _
  rw [massL2_dilate _ ht,P2Mass.massL2_amplitude,dg.root_massL2 hp0,mul_one]

lemma physRadial (d : TF45Base.Domain N α p (2*p)) (dg : DensityClass N (2/p) g)
    (rg : CenteredRadial g) (hg : ∀ᵐ x ∂volume,0<g x) :
    (∀ᵐ x ∂volume,0<phys p α g x) ∧ Nonempty (WeakRadialWitness (phys p α g)) := by
  let : NeZero N := ⟨Nat.ne_of_gt d.adm.1⟩
  have hp : 0<p := zero_lt_one.trans d.adm.p_gt_one
  let t := (physScale p α g)⁻¹
  let c := criticalPhysicalAmplitude N p α
  obtain ⟨hc,ht',_⟩ := physData d dg
  have ht : 0<t := inv_pos.mpr ht'
  have hsm := Measure.quasiMeasurePreserving_smul (volume:Measure (Space N)) ht.ne'
  constructor
  · filter_upwards [hsm.ae hg] with x hx
    exact mul_pos hc (Real.rpow_pos_of_pos (abs_pos.mpr (ne_of_gt hx)) (1/p))
  obtain ⟨U,hU,hn,he⟩ := rg
  refine ⟨⟨fun r=>c*(U (t*r))^(1/p),?_,?_,?_⟩⟩
  · intro i hi j hj hij
    have hin := mul_pos ht (show 0 < i from hi)
    have hjn := mul_pos ht (show 0 < j from hj)
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hn _ hjn)
      (hU hin hjn (mul_le_mul_of_nonneg_left hij ht.le)) (by positivity)) hc.le
  · exact fun r hr => mul_nonneg hc.le (Real.rpow_nonneg (hn _ (mul_pos ht hr)) _)
  change ∀ᵐ x ∂volume,c*|g (t • x)|^(1/p) = c*(U (t*‖x‖))^(1/p)
  have h' : ∀ᵐ y ∂volume, g y = OriginalRearrangement.radialRepresentative (N:=N) U y := he
  filter_upwards [hsm.ae h',(volume:Measure (Space N)).ae_ne 0] with x hx hx'
  change g (t • x) = _ at hx
  rw [hx,OriginalRearrangement.radialRepresentative,ite_eq_right (smul_ne_zero ht.ne' hx'),
    norm_smul,Real.norm_of_nonneg ht.le,abs_of_nonneg (hn _ (mul_pos ht (norm_pos_iff.mpr hx')))]
end TF45
