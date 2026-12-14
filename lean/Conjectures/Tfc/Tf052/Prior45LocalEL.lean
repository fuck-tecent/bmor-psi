import Conjectures.Tfc.Tf052.Prior45LocalZero
noncomputable section
open MeasureTheory Filter Set TfcTf000 TfcTf000.CriticalProfile
open scoped Topology ENNReal
namespace TF45


theorem localPositive {N:ℕ} (hN:1≤N) {p alpha:ℝ} (hp:1<p) (hp':p<2) (ha:0<alpha) (haN:alpha<N)
    (hac:alpha<N*(p-1)) {rho:Profile N} (hrho:DensityClass N (2/p) rho) (hmeas:Measurable rho)
    (hmax:LocalQ p alpha rho) : ∀ᵐ x ∂volume, 0<rho x := by
  have hp0 := zero_lt_one.trans hp
  have : NeZero N := ⟨by omega⟩
  have : IsFiniteMeasureOnCompacts (lebesgue N) := by unfold lebesgue; infer_instance
  let U := SmallSetInteraction.densityPotential N alpha rho
  have hu : ∀ᵐ x ∂lebesgue N, 0<U x := by
    filter_upwards [hrho.root_potential_integrable_ae hN hp ha haN hac] with x hx
    unfold U
    rw [← densityRoot_potential_eq hp0 hrho.nonnegative alpha x]
    let G := fun y:Space N => rieszKernel N alpha (x-y)*absPow (N:=N) p (densityRoot (N:=N) p rho) y
    change 0 < ∫ y, G y ∂lebesgue N
    have hgn (y:Space N) : 0≤G y := mul_nonneg (rieszKernel_nonneg ha haN _) (Real.rpow_nonneg (abs_nonneg _) _)
    refine lt_of_le_of_ne (integral_nonneg hgn) ?_
    intro he
    have hh : G =ᵐ[lebesgue N] 0 := (integral_eq_zero_iff_of_nonneg_ae (.of_forall hgn) hx).mp he.symm
    apply hrho.root_nonzero hp0
    have haw:∀ᵐ y ∂lebesgue N, y≠x := (volume : Measure (Space N)).ae_ne x
    filter_upwards [hh,haw] with y hy hne
    change densityRoot (N:=N) p rho y = 0
    by_contra hn
    exact (mul_pos (rieszKernel_pos_of_ne_zero ha haN (sub_ne_zero.mpr hne.symm)) (Real.rpow_pos_of_pos (abs_pos.mpr hn) p)).ne' hy
  have hball (n:ℕ) : ∀ᵐ x ∂lebesgue N, x ∈ Metric.ball (0:Space N) (n:ℝ) → rho x ≠ 0 := by
    let S := Metric.ball (0:Space N) (n:ℝ) ∩ {x|rho x=0}
    have hS : MeasurableSet S := measurableSet_ball.inter (hmeas (measurableSet_singleton _))
    have hSf : lebesgue N S ≠ ∞ := ((measure_mono (show S ⊆ Metric.ball (0:Space N) (n:ℝ) from inter_subset_left)).trans_lt measure_ball_lt_top).ne
    have hI:IntegrableOn U S (lebesgue N) := (indicator_mixed_pair_eq_setPotential
      (criticalParameters_isAdmissible hN hp ha haN hac) hrho.nonnegative hrho.memLp_m hrho.memLp_two hS hSf).1
    have hn : ∀ᵐ x ∂(lebesgue N).restrict S, 0≤U x := ae_restrict_of_ae (hu.mono fun _ h=>h.le)
    have h0 : U =ᵐ[(lebesgue N).restrict S] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae hn hI).mp (le_antisymm
        (zeroResidual hN hp hp' ha haN hac hrho hmax hS hSf (fun _ hx=>hx.2)) (integral_nonneg_of_ae hn))
    filter_upwards [hu,(ae_restrict_iff' hS).mp h0] with x hx hh
    exact fun h1 h2 => hx.ne' (hh ⟨h1,h2⟩)
  change ∀ᵐ x ∂lebesgue N, 0<rho x
  filter_upwards [ae_all_iff.mpr hball,hrho.nonnegative] with x hx hn
  obtain ⟨n,hn'⟩ := exists_nat_gt ‖x‖
  exact lt_of_le_of_ne hn (hx n (by simpa only [Metric.mem_ball, dist_zero_right] using hn')).symm

theorem localEL {N:ℕ} (hN:1≤N) {p alpha:ℝ} (hp:1<p) (hp':p<2) (ha:0<alpha) (haN:alpha<N)
    (hac:alpha<N*(p-1)) {rho:Profile N} (hrho:DensityClass N (2/p) rho) (hmeas:Measurable rho)
    (hmax:LocalQ p alpha rho) :
    let w := densityRoot (N:=N) p rho
    let params := AlphaZero.zeroParameters N p (2*p) alpha
    let u := criticalPhysicalProfile N p alpha w
    (∀ᵐ x ∂volume, 0<rho x) ∧ IsSolution params u ∧ IsPohozaevCompetitor params u ∧
    AlphaZero.quotient params u = AlphaZero.quotient params w ∧
    p * AlphaZero.localExponent params * massL2 u = AlphaZero.massExponent params * localLq (N:=N) (2*p) u := by
  have hp0:=zero_lt_one.trans hp
  exact ⟨localPositive hN hp hp' ha haN hac hrho hmeas hmax,
     criticalPhysicalProfile_data hN hp ha haN hac (hrho.root_admissible hp0 alpha)
       (densityRoot_nonnegative p rho) (hrho.root_nonzero hp0)
       (hrho.root_massL2 hp0) (hrho.root_localLq hp0)
       (local_root_euler hN hp ha haN hac hrho hmeas hmax)⟩

end TF45
