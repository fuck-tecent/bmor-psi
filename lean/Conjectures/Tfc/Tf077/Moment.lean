import Conjectures.Tfc.Tf077.Joint
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic

open MeasureTheory Filter TfcRoute251 TfcTf000
open scoped Topology

namespace Tf77
noncomputable section

private def vField : Field := ⟨vI, by unfold vI; fun_prop⟩

private def massMoment (z : Field) : ℝ :=
  (250 * Real.pi ^ 2) * cfCLM 0 (vField * NormedSpace.exp ((4 : ℝ) • z))

private theorem exp_field_apply (z : Field) (t : I) :
    NormedSpace.exp ((4 : ℝ) • z) t = Real.exp (4 * z t) := by
  rw [NormedSpace.exp_continuousMap_eq, Real.exp_eq_exp_ℝ]
  rfl

private theorem massMoment_eq {u : X3 → ℝ} {z : Field}
    (hu : ∀ᵐ x ∂volume, u x = (vfFun x * Real.exp (z (tpFun x))) ^ 2) :
    massL2 u = massMoment z := by
  let F : Field := vField * NormedSpace.exp ((4 : ℝ) • z)
  have hF : ∀ t : I, F t = vI t * Real.exp (4 * z t) := by
    intro t
    change vI t * NormedSpace.exp ((4 : ℝ) • z) t = _
    rw [exp_field_apply]
  have hpull := (Route254Helpers.integral_vf3_comp_tp F.continuous).2
  have hρ : massL2 u = ∫ x : X3, vfFun x ^ 3 * F (tpFun x) := by
    unfold massL2 lebesgue
    apply integral_congr_ae
    filter_upwards [hu] with x hx
    rw [hx, hF, Tf076GroundEmbed.v_tp, abs_of_nonneg (sq_nonneg _),
      show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul]
    ring
  have hcoef : cfCLM 0 F = ∫ t : I, F t ∂μI := by
    rw [cfCLM_apply, cf]
    have hU (t : I) : UFun 0 t = 1 := by simp [UFun]
    simp_rw [hU, mul_one]
  rw [hρ]
  change _ = 250 * Real.pi ^ 2 * cfCLM 0 F
  rw [hcoef]
  exact hpull

private theorem analytic_massMoment {f : ℝ → Field} (hf : AnalyticAt ℝ f 4) :
    AnalyticAt ℝ (fun q => massMoment (f q)) 4 := by
  have h4 : AnalyticAt ℝ (fun q => (4 : ℝ) • f q) 4 := hf.const_smul (c := (4 : ℝ))
  have hExp : AnalyticAt ℝ (fun q => NormedSpace.exp ((4 : ℝ) • f q)) 4 :=
    AnalyticAt.fun_comp_of_eq (NormedSpace.exp_analytic (𝕂 := ℝ) ((4 : ℝ) • f 4)) h4 rfl
  have hC : AnalyticAt ℝ (fun q => vField * NormedSpace.exp ((4 : ℝ) • f q)) 4 :=
    analyticAt_const.fun_mul hExp
  have hI : AnalyticAt ℝ (fun q => cfCLM 0 (vField * NormedSpace.exp ((4 : ℝ) • f q))) 4 :=
    AnalyticAt.fun_comp_of_eq ((cfCLM 0).analyticAt _) hC rfl
  exact analyticAt_const.fun_mul hI

private theorem energy_eq_massL2 {q : ℝ} {u : X3 → ℝ} (hu : Nearby.State q u)
    (hden : 8 * q - 18 ≠ 0) :
    energy (Nearby.par q) u = (massL2 u / 2 + massL2 u / (8*q-18)) / 4 := by
  let A := massL2 u
  let B := localLq q u
  have hq : 0 < q := hu.isAdmissible.q_pos
  have hn := hu.isSolution.nehari hu.isAdmissible
  have hp := hu.isPohozaevCompetitor.cost_balance
  rw [hn] at hp
  change (3 : ℝ) * (A / 2 + B / q) = (3 + 1) * (A + B) / (2 * (3/2)) at hp
  have hB : (B / q) * (8*q-18) = A := by
    field_simp [hq.ne'] at hp ⊢
    linarith only [hp]
  have hB' : B / q = A / (8*q-18) := (eq_div_iff hden).mpr hB
  rw [hu.isPohozaevCompetitor.energy_eq_local hu.isAdmissible]
  change 1 / (3 + 1 : ℝ) * (A / 2 + B / q) = (A / 2 + A / (8*q-18)) / 4
  rw [hB']
  ring

/-- Near the quartic parameter, the ground energy is analytic along an
analytic logarithmic amplitude branch. -/
theorem analytic_energy {f : ℝ → Field} {g : ℝ → ℝ} (hf : AnalyticAt ℝ f 4)
    (hg : ∀ᶠ q : ℝ in 𝓝 4, ∃ u : X3 → ℝ, Nearby.State q u ∧
      (∀ᵐ x ∂volume, u x = (vfFun x * Real.exp (f q (tpFun x)))^2) ∧
      g q = energy (Nearby.par q) u) :
    AnalyticAt ℝ g 4 := by
  let A := fun q => massMoment (f q)
  let d : ℝ → ℝ := fun q => 8*q-18
  let E : ℝ → ℝ := fun q => (A q / 2 + A q / d q) / 4
  have ha : AnalyticAt ℝ A 4 := analytic_massMoment hf
  have hd : AnalyticAt ℝ d 4 := by unfold d; fun_prop
  have hd₀ : d 4 ≠ 0 := by norm_num [d]
  have he : AnalyticAt ℝ E 4 :=
    (ha.div_const.add (ha.fun_div hd hd₀)).div_const
  have hn : ∀ᶠ q : ℝ in 𝓝 4, d q ≠ 0 :=
    hd.continuousAt.eventually_ne hd₀
  apply (analyticAt_congr (g := E) ?_).mpr he
  filter_upwards [hg, hn] with q hq hden
  obtain ⟨u, hu, hrep, henergy⟩ := hq
  rw [henergy, energy_eq_massL2 hu hden, massMoment_eq hrep]

end
end Tf77
