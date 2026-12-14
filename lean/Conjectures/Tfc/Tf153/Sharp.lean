import Conjectures.Tfc.Tf153.Base
import Conjectures.Tfc.Tf153.Existence

open TF153Prior TF153Prior.TfcTf000 MeasureTheory Filter Topology
open TF153Prior.TfcTf000.Window32Profile TF153Prior.Tf031Proof.Direct057

namespace Gap153

private theorem critical_energy_bound {b d : ℝ} (hd : 0 < d)
    (h : J / 24 ≤ Restoration.restoredEnergy 3 1 4 (b / 6) d) :
    J * d ^ 3 ≤ b ^ 4 := by
  have hratio : Restoration.restoringRatio 3 1 4 (b / 6) d = b / d := by
    unfold Restoration.restoringRatio
    field_simp
    ring
  rw [Restoration.restoredEnergy, hratio, div_one, Real.rpow_ofNat] at h
  field_simp at h
  linarith

-- Following the trial comparison in team109's Conjectures.Tfc.Tf022Part01.BoundedProfileOptimal
-- (Apache-2.0), retaining the ratios of the moments at arbitrary cost.
private theorem capped_sharp (h : Critical) (v : Profile 3)
    (hv : AdmissibleFunction ⟨3,1,4,6⟩ v) (hb : ∀ x, |v x| ≤ 1) :
    J * interaction ⟨3,1,4,0⟩ v ^ 3 ≤ localLq 6 v ^ 4 := by
  by_cases hd : 0 < interaction ⟨3,1,4,0⟩ v
  · have hnz : NonzeroAE v := by
      intro hz
      apply hd.ne'
      apply integral_eq_zero_of_ae
      filter_upwards [hz] with x hx
      change v x = 0 at hx
      simp [absPow, hx]
    have hB := P2Mass.localLq_pos (params:=⟨3,1,4,6⟩) (u:=v) hv (by norm_num) hnz
    obtain ⟨q,u,hq,hqr,hg,he⟩ := h
    have hc := CriticalScale.trial_comparison (N:=3) (α:=1) (p:=4) (r:=6)
      (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hq hqr hg he v hv.1 (ae_of_all _ hb) hnz hB hd
    apply critical_energy_bound hd
    simpa only [Nat.cast_ofNat] using hc
  · have hm : interaction ⟨3,1,4,0⟩ v ≤ 0 := le_of_not_gt hd
    have hj : 0 ≤ J := by unfold J; positivity
    rw [pow_succ _ 2]
    exact (mul_nonpos_of_nonneg_of_nonpos hj
      (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hm)).trans (by positivity)

private theorem bounded_sharp (h : Critical) (v : Profile 3) {M : ℝ} (hM : 0 < M)
    (hv : AdmissibleFunction ⟨3,1,4,6⟩ v) (hb : ∀ x, |v x| ≤ M) :
    J * interaction ⟨3,1,4,0⟩ v ^ 3 ≤ localLq 6 v ^ 4 := by
  have hc := inv_pos.mpr hM
  have hcap (x) : |P2Mass.amplitude M⁻¹ v x| ≤ 1 := by
    rw [P2Mass.amplitude, abs_mul, abs_of_pos hc, inv_mul_le_iff₀ hM, mul_one]
    exact hb x
  have hs := capped_sharp h _ (P2Mass.amplitude_admissible hv M⁻¹) hcap
  rw [AlphaZero.interaction_amplitude _ _ hc, P2Mass.localLq_amplitude _ _ hc.le,
    show 2 * (Parameters.mk 3 1 4 0).p = 8 by norm_num, Real.rpow_ofNat, Real.rpow_ofNat] at hs
  apply (mul_le_mul_iff_right₀ (pow_pos hc 24)).mp
  convert hs using 1 <;> ring

private theorem compact_density_sharp (h : Critical) (g : Profile 3) {K R : ℝ}
    (hK : 0 < K) (hm : AEStronglyMeasurable g (lebesgue 3))
    (hb : ∀ x, 0 ≤ g x ∧ g x ≤ K) (hs : ∀ x, R < ‖x‖ → g x = 0) :
    J * rieszDensityEnergy 3 1 g ^ 3 ≤ localLq (3 / 2) g ^ 4 := by
  let v := densityRoot 4 g
  have hvm : AEStronglyMeasurable v (lebesgue 3) :=
    (hm.aemeasurable.abs.pow_const ((1:ℝ)/4)).aestronglyMeasurable
  have hvb (x) : 0 ≤ v x ∧ v x ≤ K ^ ((1:ℝ)/4) := by
    change 0 ≤ |g x| ^ ((1:ℝ)/4) ∧ |g x| ^ ((1:ℝ)/4) ≤ _
    rw [abs_of_nonneg (hb x).1]
    exact ⟨Real.rpow_nonneg (hb x).1 _, Real.rpow_le_rpow (hb x).1 (hb x).2 (by norm_num)⟩
  have hvs (x) (hx : R < ‖x‖) : v x = 0 := by
    simp [v, densityRoot, absPow, hs x hx]
  have hmem := bounded_compact_memLp hvm hvb hvs
  have hh := bounded_sharp h v (Real.rpow_pos_of_pos hK ((1:ℝ)/4))
    ⟨hmem _, hmem _⟩ (fun x => (abs_of_nonneg (hvb x).1).trans_le (hvb x).2)
  have had : (Parameters.mk 3 1 4 7).IsAdmissible := by norm_num [Parameters.IsAdmissible]
  have hi : interaction ⟨3,1,4,0⟩ v = rieszDensityEnergy 3 1 g := by
    change interaction ⟨3,1,4,7⟩ v = _
    rw [AlphaZero.interaction_eq_pairEnergy had ⟨hmem _, hmem _⟩]
    exact integral_congr_ae (window32_pairIntegrand_congr_ae
      (densityRoot_density_ae (by norm_num : 0 < (4:ℝ)) (ae_of_all _ fun x => (hb x).1))
      (rieszKernel 3 1))
  rw [hi, show localLq 6 v = localLq (3 / 2) g by
    rw [show v = densityRoot 4 g from rfl, schwarz_root_moment]
    norm_num] at hh
  exact hh

-- The truncation and domination step follows kamyururi, Conjectures.Tfc.Tf031.Existence
-- (712124b5f, Apache-2.0), Direct057.transfer_density.
theorem sharp (h : Critical) : Sharp := by
  intro u hu
  let g := absPow A.p u
  have hn : NonnegativeAE g := ae_of_all _ fun x => Real.rpow_nonneg (abs_nonneg _) _
  have hm : MemLp g (ENNReal.ofReal (3/2)) (lebesgue 3) :=
    hu.density_memLp adm (by norm_num) (by norm_num [A]) (by norm_num [A])
  have hmeas := densityTruncation_measurable hm.aestronglyMeasurable
  have hmem (j : ℕ) := bounded_compact_memLp (hmeas j) (densityTruncation_bounds g j)
    (densityTruncation_zero_exterior g j)
  have hp (j : ℕ) : NonnegativeAE (densityTruncation g j) :=
    ae_of_all _ fun x => (densityTruncation_bounds g j x).1
  have hpair (j : ℕ) := riesz_pair_integrable_of_memLp_one_two adm.1 adm.alpha_pos adm.alpha_lt_N
    (hp j) (hmem j 1) (hmem j 2)
  have hd := dominated_pair adm (f:=densityTruncation g) (g:=g) hpair (pair_int adm hu)
    (fun j => hn.mono fun x hx => ⟨(densityTruncation_bounds g j x).1, densityTruncation_le hx j⟩)
    (hn.mono fun _ hx => densityTruncation_point_tendsto hx)
  have hb := densityTruncation_power_tendsto (by norm_num : 0 < (3:ℝ)/2) hn hm
  have hB : B u = localLq (3/2) g := by
    unfold B localLq
    rw [show (3:ℝ)/2 = (9/4)/A.p by norm_num [A], show g = absPow A.p u from rfl,
      power_restore adm.p_pos]
  have hD : D u = rieszDensityEnergy 3 1 g := AlphaZero.interaction_eq_pairEnergy adm hu
  rw [hD, hB]
  exact le_of_tendsto_of_tendsto ((hd.pow 3).const_mul J) (hb.pow 4)
    (Eventually.of_forall fun j => compact_density_sharp h _ (K:=(j:ℝ)+1) (by positivity)
      (hmeas j) (densityTruncation_bounds g j) (densityTruncation_zero_exterior g j))

end Gap153
