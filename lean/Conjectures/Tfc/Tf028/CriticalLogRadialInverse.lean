import Conjectures.Tfc.Tf028.CriticalLogRadialMass
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Logic.Equiv.Set
import Mathlib.Topology.Order.MonotoneContinuity

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

noncomputable section
open Set Filter
open scoped Topology

namespace TfcTf000.CriticalLog

/-- The actual compact-mass inverse; no assertion uses its off-range defaults. -/
def radialMassTransport (N : ℕ) (R2 : ℝ) (U1 U2 : ℝ → ℝ) (r : ℝ) : ℝ :=
  Function.invFunOn (radialMass N U2) (Icc (0 : ℝ) R2) (radialMass N U1 r)

private theorem interval_mass_inverse_continuousOn {f : ℝ → ℝ} {R : ℝ}
    (hmono : StrictMonoOn f (Icc (0 : ℝ) R))
    (hbij : BijOn f (Icc (0 : ℝ) R) (Icc (0 : ℝ) 1)) :
    ContinuousOn (Function.invFunOn f (Icc (0 : ℝ) R)) (Icc (0 : ℝ) 1) := by
  let e : Icc (0 : ℝ) R ≃o Icc (0 : ℝ) 1 :=
    { toEquiv := hbij.equiv f
      map_rel_iff' := by
        intro a b
        exact hmono.le_iff_le a.property b.property }
  have hc : Continuous (fun y : Icc (0 : ℝ) 1 => (e.symm y : ℝ)) :=
    continuous_subtype_val.comp e.symm.continuous
  have hval (y : Icc (0 : ℝ) 1) :
      Function.invFunOn f (Icc (0 : ℝ) R) (y : ℝ) = (e.symm y : ℝ) := by
    apply hbij.injOn (Function.invFunOn_mem (hbij.surjOn y.property)) (e.symm y).property
    have he : f (e.symm y : ℝ) = (y : ℝ) :=
      congrArg Subtype.val (e.apply_symm_apply y)
    exact (Function.invFunOn_eq (hbij.surjOn y.property)).trans he.symm
  apply continuousOn_iff_continuous_restrict.mpr
  change Continuous (fun y : Icc (0 : ℝ) 1 => Function.invFunOn f (Icc (0 : ℝ) R) y)
  have hfun : (fun y : Icc (0 : ℝ) 1 => Function.invFunOn f (Icc (0 : ℝ) R) y) =
      (fun y : Icc (0 : ℝ) 1 => (e.symm y : ℝ)) := by
    funext y
    exact hval y
  rw [hfun]
  exact hc

/-- The true compact inverse has the source interior derivative (6.1).
The center and outer one-sided jets are deliberately separate outputs. -/
theorem radialMassTransport_data {N : ℕ} (hN : 1 ≤ N)
    {R1 R2 : ℝ} (hR1 : 0 < R1) (hR2 : 0 < R2)
    {U1 U2 : ℝ → ℝ}
    (hU1 : ContinuousOn U1 (Icc (0 : ℝ) R1))
    (hU2 : ContinuousOn U2 (Icc (0 : ℝ) R2))
    (hp1 : ∀ r ∈ Ico (0 : ℝ) R1, 0 < U1 r)
    (hp2 : ∀ r ∈ Ico (0 : ℝ) R2, 0 < U2 r)
    (hm1 : radialMass N U1 R1 = 1)
    (hm2 : radialMass N U2 R2 = 1) :
    let tau := radialMassTransport N R2 U1 U2
    tau 0 = 0 ∧ tau R1 = R2 ∧
    ContinuousOn tau (Icc (0 : ℝ) R1) ∧
    StrictMonoOn tau (Icc (0 : ℝ) R1) ∧
    BijOn tau (Icc (0 : ℝ) R1) (Icc (0 : ℝ) R2) ∧
    (∀ r ∈ Icc (0 : ℝ) R1, radialMass N U2 (tau r) = radialMass N U1 r) ∧
    (∀ r ∈ Ioo (0 : ℝ) R1, tau r ∈ Ioo (0 : ℝ) R2 ∧
      HasDerivAt tau
        (r ^ (N - 1) * U1 r / ((tau r) ^ (N - 1) * U2 (tau r))) r ∧
      0 < r ^ (N - 1) * U1 r / ((tau r) ^ (N - 1) * U2 (tau r))) := by
  let m1 : ℝ → ℝ := radialMass N U1
  let m2 : ℝ → ℝ := radialMass N U2
  let tau : ℝ → ℝ := radialMassTransport N R2 U1 U2
  have hm10 : m1 0 = 0 := radialMass_zero N U1
  have hm20 : m2 0 = 0 := radialMass_zero N U2
  have hm1R : m1 R1 = 1 := hm1
  have hm2R : m2 R2 = 1 := hm2
  have hmc1 : ContinuousOn m1 (Icc (0 : ℝ) R1) := radialMass_continuousOn hU1
  have hmc2 : ContinuousOn m2 (Icc (0 : ℝ) R2) := radialMass_continuousOn hU2
  have hmono1 : StrictMonoOn m1 (Icc (0 : ℝ) R1) :=
    radialMass_strictMonoOn hN hR1 hU1 hp1
  have hmono2 : StrictMonoOn m2 (Icc (0 : ℝ) R2) :=
    radialMass_strictMonoOn hN hR2 hU2 hp2
  have himage1 : m1 '' Icc (0 : ℝ) R1 = Icc (0 : ℝ) 1 := by
    simpa only [hm10, hm1R] using hmc1.image_Icc_of_monotoneOn hR1.le hmono1.monotoneOn
  have himage2 : m2 '' Icc (0 : ℝ) R2 = Icc (0 : ℝ) 1 := by
    simpa only [hm20, hm2R] using hmc2.image_Icc_of_monotoneOn hR2.le hmono2.monotoneOn
  have hbij1 : BijOn m1 (Icc (0 : ℝ) R1) (Icc (0 : ℝ) 1) := by
    rw [← himage1]
    exact hmono1.injOn.bijOn_image
  have hbij2 : BijOn m2 (Icc (0 : ℝ) R2) (Icc (0 : ℝ) 1) := by
    rw [← himage2]
    exact hmono2.injOn.bijOn_image
  have hmaps : MapsTo tau (Icc (0 : ℝ) R1) (Icc (0 : ℝ) R2) :=
    hbij2.surjOn.mapsTo_invFunOn.comp hbij1.mapsTo
  have hmass (r : ℝ) (hr : r ∈ Icc (0 : ℝ) R1) : m2 (tau r) = m1 r :=
    hbij2.surjOn.rightInvOn_invFunOn (hbij1.mapsTo hr)
  have ht0 : tau 0 = 0 := by
    change Function.invFunOn m2 (Icc (0 : ℝ) R2) (m1 0) = 0
    rw [hm10.trans hm20.symm]
    exact hbij2.injOn.leftInvOn_invFunOn ⟨le_rfl, hR2.le⟩
  have htR : tau R1 = R2 := by
    change Function.invFunOn m2 (Icc (0 : ℝ) R2) (m1 R1) = R2
    rw [hm1R.trans hm2R.symm]
    exact hbij2.injOn.leftInvOn_invFunOn ⟨hR2.le, le_rfl⟩
  have hct : ContinuousOn tau (Icc (0 : ℝ) R1) :=
    (interval_mass_inverse_continuousOn hmono2 hbij2).comp' hmc1 hbij1.mapsTo
  have hmt : StrictMonoOn tau (Icc (0 : ℝ) R1) := by
    intro a ha b hb hab
    apply (hmono2.lt_iff_lt (hmaps ha) (hmaps hb)).mp
    rw [hmass a ha, hmass b hb]
    exact hmono1 ha hb hab
  have hst : SurjOn tau (Icc (0 : ℝ) R1) (Icc (0 : ℝ) R2) := by
    intro s hs
    obtain ⟨r, hr, hmr⟩ := hbij1.surjOn (hbij2.mapsTo hs)
    refine ⟨r, hr, ?_⟩
    apply hbij2.injOn (hmaps hr) hs
    exact (hmass r hr).trans hmr
  have hjets : ∀ r ∈ Ioo (0 : ℝ) R1, tau r ∈ Ioo (0 : ℝ) R2 ∧
      HasDerivAt tau
        (r ^ (N - 1) * U1 r / ((tau r) ^ (N - 1) * U2 (tau r))) r ∧
      0 < r ^ (N - 1) * U1 r / ((tau r) ^ (N - 1) * U2 (tau r)) := by
    intro r hr
    have hrc : r ∈ Icc (0 : ℝ) R1 := ⟨hr.1.le, hr.2.le⟩
    have htr : tau r ∈ Ioo (0 : ℝ) R2 := by
      constructor
      · simpa only [ht0] using hmt (show (0 : ℝ) ∈ Icc 0 R1 from ⟨le_rfl, hR1.le⟩) hrc hr.1
      · simpa only [htR] using hmt hrc (show R1 ∈ Icc (0 : ℝ) R1 from ⟨hR1.le, le_rfl⟩) hr.2
    have hc : ContinuousAt tau r := (hct r hrc).continuousAt (Icc_mem_nhds hr.1 hr.2)
    have hd1 : HasDerivAt m1 (AlphaZero.sphereCoefficient N * U1 r * r ^ (N - 1)) r :=
      radialMass_hasDerivAt hU1 hr
    have hd2 : HasDerivAt m2
        (AlphaZero.sphereCoefficient N * U2 (tau r) * (tau r) ^ (N - 1)) (tau r) :=
      radialMass_hasDerivAt hU2 htr
    have hS : 0 < AlphaZero.sphereCoefficient N := AlphaZero.sphereCoefficient_pos hN
    have hnum : 0 < r ^ (N - 1) * U1 r :=
      mul_pos (pow_pos hr.1 _) (hp1 r ⟨hr.1.le, hr.2⟩)
    have hden : 0 < (tau r) ^ (N - 1) * U2 (tau r) :=
      mul_pos (pow_pos htr.1 _) (hp2 (tau r) ⟨htr.1.le, htr.2⟩)
    have hnz : AlphaZero.sphereCoefficient N * U2 (tau r) * (tau r) ^ (N - 1) ≠ 0 :=
      (mul_pos (mul_pos hS (hp2 (tau r) ⟨htr.1.le, htr.2⟩)) (pow_pos htr.1 _)).ne'
    have hcomp : m2 ∘ tau =ᶠ[𝓝 r] m1 := by
      filter_upwards [Icc_mem_nhds hr.1 hr.2] with s hs
      exact hmass s hs
    have hd : HasDerivAt tau
        ((AlphaZero.sphereCoefficient N * U1 r * r ^ (N - 1)) /
          (AlphaZero.sphereCoefficient N * U2 (tau r) * (tau r) ^ (N - 1))) r :=
      HasDerivAt.of_comp_left hc hd2 hd1 hnz hcomp
    have hvalue :
        (AlphaZero.sphereCoefficient N * U1 r * r ^ (N - 1)) /
          (AlphaZero.sphereCoefficient N * U2 (tau r) * (tau r) ^ (N - 1)) =
        r ^ (N - 1) * U1 r / ((tau r) ^ (N - 1) * U2 (tau r)) := by
      field_simp [hS.ne', (pow_pos htr.1 (N - 1)).ne',
        (hp2 (tau r) ⟨htr.1.le, htr.2⟩).ne'] <;> ring
    exact ⟨htr, hd.congr_deriv hvalue, div_pos hnum hden⟩
  exact ⟨ht0, htR, hct, hmt, ⟨hmaps, hmt.injOn, hst⟩, hmass, hjets⟩

/-- Any two original centered GLOBAL maximizers provide every actual scalar
input; neither a chosen profile branch nor a transport oracle is a premise. -/
theorem IsGlobalMaximizer.logRadialTransport_data
    {N : ℕ} (hN : 1 ≤ N) {beta : ℝ} (hb : 1 < beta)
    {rho1 rho2 : Profile N}
    (hmax1 : IsGlobalMaximizer N beta rho1) (hrad1 : CenteredRadial rho1)
    (hmax2 : IsGlobalMaximizer N beta rho2) (hrad2 : CenteredRadial rho2) :
    let eta1 := logContinuousRepresentative N beta rho1
    let eta2 := logContinuousRepresentative N beta rho2
    ∃ e1 : Space N, ‖e1‖ = 1 ∧ ∃ e2 : Space N, ‖e2‖ = 1 ∧
      ∃ R1 : ℝ, 0 < R1 ∧ ∃ R2 : ℝ, 0 < R2 ∧
      let U1 : ℝ → ℝ := fun r => eta1 (r • e1)
      let U2 : ℝ → ℝ := fun r => eta2 (r • e2)
      let tau := radialMassTransport N R2 U1 U2
      (∀ x : Space N, eta1 x = U1 ‖x‖) ∧
      (∀ x : Space N, eta2 x = U2 ‖x‖) ∧
      ContinuousOn U1 (Icc (0 : ℝ) R1) ∧
      ContinuousOn U2 (Icc (0 : ℝ) R2) ∧
      (∀ r ∈ Ico (0 : ℝ) R1, 0 < U1 r) ∧
      (∀ r ∈ Ico (0 : ℝ) R2, 0 < U2 r) ∧
      (∀ r : ℝ, R1 ≤ r → U1 r = 0) ∧
      (∀ r : ℝ, R2 ≤ r → U2 r = 0) ∧
      radialMass N U1 R1 = 1 ∧ radialMass N U2 R2 = 1 ∧
      tau 0 = 0 ∧ tau R1 = R2 ∧
      ContinuousOn tau (Icc (0 : ℝ) R1) ∧
      StrictMonoOn tau (Icc (0 : ℝ) R1) ∧
      BijOn tau (Icc (0 : ℝ) R1) (Icc (0 : ℝ) R2) ∧
      (∀ r ∈ Icc (0 : ℝ) R1, radialMass N U2 (tau r) = radialMass N U1 r) ∧
      (∀ r ∈ Ioo (0 : ℝ) R1, tau r ∈ Ioo (0 : ℝ) R2 ∧
        HasDerivAt tau
          (r ^ (N - 1) * U1 r / ((tau r) ^ (N - 1) * U2 (tau r))) r ∧
        0 < r ^ (N - 1) * U1 r / ((tau r) ^ (N - 1) * U2 (tau r))) := by
  obtain ⟨e1, he1, R1, hR1, hrepr1, hU1, hp1, hz1, _hm10, hm1, _hmc1, _hmono1, _hbij1⟩ :=
    hmax1.logRadialMass_data hN hb hrad1
  obtain ⟨e2, he2, R2, hR2, hrepr2, hU2, hp2, hz2, _hm20, hm2, _hmc2, _hmono2, _hbij2⟩ :=
    hmax2.logRadialMass_data hN hb hrad2
  obtain ⟨ht0, htR, hct, hmt, hbt, hmass, hjets⟩ :=
    radialMassTransport_data hN hR1 hR2 hU1 hU2 hp1 hp2 hm1 hm2
  exact ⟨e1, he1, e2, he2, R1, hR1, R2, hR2, hrepr1, hrepr2, hU1, hU2,
    hp1, hp2, hz1, hz2, hm1, hm2, ht0, htR, hct, hmt, hbt, hmass, hjets⟩

end TfcTf000.CriticalLog
