import Conjectures.Tfc.Tf047.BallDeficit

/- The volume and L² argument follows Tf039.AlphaZeroBallDifference
and Tf039.AlphaZeroInteriorTrial, with radiality imposed on the density. -/
namespace TF47
open MeasureTheory Filter Set Topology TfcTf000 TfcTf000.AlphaZero TfcTf000.RadialBoundary
noncomputable section
private theorem massL2_add_le {N : ℕ} {f g : Profile N}
    (hf : MemLp f 2 (lebesgue N)) (hg : MemLp g 2 (lebesgue N)) :
    massL2 (f + g) ≤ 2 * massL2 f + 2 * massL2 g := by
  have hIf : Integrable (fun x => |f x| ^ 2) (lebesgue N) := by
    simpa only [Real.norm_eq_abs] using hf.integrable_norm_pow (p := 2) (by decide : (2 : ℕ) ≠ 0)
  have hIg : Integrable (fun x => |g x| ^ 2) (lebesgue N) := by
    simpa only [Real.norm_eq_abs] using hg.integrable_norm_pow (p := 2) (by decide : (2 : ℕ) ≠ 0)
  have hIs : Integrable (fun x => |(f + g) x| ^ 2) (lebesgue N) := by
    simpa only [Real.norm_eq_abs] using (hf.add hg).integrable_norm_pow (p := 2) (by decide : (2 : ℕ) ≠ 0)
  have hmajor : Integrable (fun x => 2 * |f x| ^ 2 + 2 * |g x| ^ 2) (lebesgue N) :=
    ((hIf.const_mul 2).add (hIg.const_mul 2)).congr (Eventually.of_forall fun x => rfl)
  have hle := integral_mono_ae hIs hmajor (Eventually.of_forall fun x => by
    simp only [Pi.add_apply, sq_abs]
    nlinarith [sq_nonneg (f x - g x)])
  rw [integral_add (hIf.const_mul 2) (hIg.const_mul 2), integral_const_mul, integral_const_mul] at hle
  exact hle


private theorem phaseEq {N : ℕ} {w : Profile N} (hN : 1 ≤ N)
    (hw : MemLp w 2 (lebesgue N)) (h : WeakRadialWitness w) :
    massL2 (phaseProfile w - ballTrial N) = |massL2 (phaseProfile w) - 1| := by
  obtain ⟨R,_,hphase⟩ := weakRadial_phase_exists_ball hN h hw
  let r : ℝ := 2
  have hr : 0 < r := two_pos
  rw [show massL2 (phaseProfile w - ballTrial N) = localLq r (phaseProfile w - ballTrial N)
    by simp only [localLq,r,absPow,Real.rpow_two,massL2]]
  have hdiff : phaseProfile w - ballTrial N =ᵐ[lebesgue N]
      TfcTf000.ballIndicator N R - TfcTf000.ballIndicator N (unitRadius N) := by
    filter_upwards [hphase] with x hx
    change phaseProfile w x - ballTrial N x =
      TfcTf000.ballIndicator N R x - TfcTf000.ballIndicator N (unitRadius N) x
    rw [hx]
    rfl
  have hmass := massL2_congr_ae hphase
  rw [ballIndicator_massL2] at hmass
  rw [localLq_congr_ae hdiff r, ballIndicator_difference_localLq hr]
  change |(lebesgue N).real (Metric.ball (0 : Space N) R) -
    (lebesgue N).real (volumeOneBall N)| = _
  rw [volumeOneBall_real hN, ← hmass]

namespace State
variable {N : ℕ} {p q₀ : ℝ} {s : Family N p q₀} {C : ℕ → ℝ} (a : State s C)

lemma rootMonotone (i : ℕ) (x y : Space N) (h : ‖x‖ ≤ ‖y‖) :
    |a.root i y| ≤ |a.root i x| := by
  have hm := a.anti i x y h
  rw [a.norm] at hm
  by_contra! ht
  exact (Real.rpow_lt_rpow (abs_nonneg _) ht (zero_lt_one.trans s.hp)).not_ge hm

lemma rootRadial (i : ℕ) : Nonempty (WeakRadialWitness (a.root i)) := by
  let : Nonempty (Fin N) := ⟨⟨0,by have := s.hN;omega⟩⟩
  obtain ⟨e,he⟩ := exists_norm_eq (Space N) (show (0:ℝ) ≤ 1 by norm_num)
  have hn (t : ℝ) (ht : 0 ≤ t) : ‖t • e‖ = t := by
    rw [norm_smul,Real.norm_of_nonneg ht,he,mul_one]
  refine ⟨⟨fun r => |a.root i (r • e)|,?_,fun _ _ => abs_nonneg _,?_⟩⟩
  · intro x hx y hy h
    exact a.rootMonotone i _ _ (by rw [hn _ (le_of_lt hx),hn _ (le_of_lt hy)]; exact h)
  · filter_upwards [(a.rootData i).2.1] with x hx
    have hn' := hn ‖x‖ (norm_nonneg x)
    exact (abs_of_nonneg hx).symm.trans (le_antisymm
      (a.rootMonotone i _ _ hn'.le) (a.rootMonotone i _ _ hn'.ge))

theorem rootMass :
    Tendsto (fun i => massL2 (a.root i - ballTrial N)) atTop (𝓝 0) := by
  have hm (i : ℕ) : MemLp (a.root i) 2 (lebesgue N) := (a.rootData i).1.1
  have hp : Tendsto (fun i => massL2 (phaseProfile (a.root i)-ballTrial N)) atTop (𝓝 0) := by
    have hroot := (a.rootPhase.rpow_const_nhds_zero
      (by norm_num : (0:ℝ)<1/2)).mul_const ((10:ℝ)^((1:ℝ)/2))
    rw [zero_mul] at hroot
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hroot
      (fun _ => massL2_nonneg _) ?_
    intro i
    obtain ⟨h⟩ := a.rootRadial i
    dsimp only
    rw [phaseEq (by have := s.hN;omega) (hm i) h]
    exact phase_mass_difference_bound (hm i) (a.rootData i).2.2.1
  have h := (a.rootPhase.const_mul 2).add (hp.const_mul 2)
  rw [mul_zero,add_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => massL2_nonneg _) ?_
  intro i
  have hv := phaseProfile_memLp (hm i)
  have hle := massL2_add_le ((hm i).sub hv) (hv.sub (ballTrial_memLp N 2))
  rw [sub_add_sub_cancel] at hle
  exact hle

end State
end
end TF47
