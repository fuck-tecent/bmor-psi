import Conjectures.Tfc.Tf000.FixedCostInteraction
import Conjectures.Tfc.Tf000.OriginalSymmetry
import Conjectures.Tfc.Tf009.NewtonUniqueness
import Conjectures.Tfc.Tf009.P2FractionalGroundPotential
import Conjectures.Tfc.Tf009.P2NearNewtonLocalBranch
import Conjectures.Tfc.Tf009.P2NearNewtonPotentialConvergence
import Mathlib.Tactic

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

section

/-!
# Full-real original Newton minimum for a p2 near-Newton ground limit

F046 / TF009, all-ground compactness Section8 (8.2). The same original
subsequence now pays the literal own-P condition and minimum over EVERY
signed nonzero real competitor. The accepted generic normalization and
restored energy inequalities are imported unchanged. Only the restricted
low-p parameter/common-moment/potential consumers are replaced by their
actual p2 producers; no low-p ground theorem, existence or minimum premise
is used. Same-center identification and every-ground capture remain later.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace TfcTf000.P2NearNewtonLimitGround
open TfcTf000.NearNewtonParameters TfcTf000.NearNewtonGroundMoments TfcTf000.AlphaZero TfcTf000.RadialBoundary

set_option maxHeartbeats 800000 in
private theorem momentProduct_continuousAt_two {N : ℕ} {q : ℝ}
    (hp2 : (nearParameters N 2 q 2).IsAdmissible)
    {w : Profile N} (hw : AdmissibleFunction (nearParameters N 2 q 2) w)
    (hnz : NonzeroAE w) :
    ContinuousAt (fun alpha : ℝ => momentProduct (nearParameters N 2 q alpha) w) 2 := by
  have hA : 0 < massL2 w := hw.massL2_pos hnz
  have hB : 0 < localLq q w := P2Mass.localLq_pos (params := nearParameters N 2 q 2) (u := w) hw hp2.q_pos hnz
  have ha : ContinuousAt (fun alpha : ℝ => massExponent (nearParameters N (2 : ℝ) q alpha)) 2 := by
    change ContinuousAt (fun alpha : ℝ =>
      (q*((N : ℝ)+alpha)-2*(N : ℝ)*(2 : ℝ))/((N : ℝ)*(q-2))) 2
    fun_prop
  have hb : ContinuousAt (fun alpha : ℝ => localExponent (nearParameters N (2 : ℝ) q alpha)) 2 := by
    change ContinuousAt (fun alpha : ℝ =>
      2*((N : ℝ)*((2 : ℝ)-1)-alpha)/((N : ℝ)*(q-2))) 2
    fun_prop
  have hAc : ContinuousAt (fun _ : ℝ => massL2 w) 2 := continuousAt_const
  have hBc : ContinuousAt (fun _ : ℝ => localLq q w) 2 := continuousAt_const
  change ContinuousAt (fun alpha : ℝ => massL2 w ^ massExponent (nearParameters N (2 : ℝ) q alpha) *
    localLq q w ^ localExponent (nearParameters N (2 : ℝ) q alpha)) 2
  exact (hAc.rpow ha (Or.inl hA.ne')).mul (hBc.rpow hb (Or.inl hB.ne'))

private theorem original_ground_energy_tendsto {N : ℕ} {q : ℝ}
    (hN : 3 ≤ N) (hqLower : 4*(N : ℝ)/((N : ℝ)+2) < q) (hqUpper : q < 4)
    {alpha : ℕ → ℝ} {u : ℕ → Profile N} {v : Profile N}
    (halpha : Tendsto alpha atTop (𝓝 (2 : ℝ)))
    (hu : ∀ n, IsGroundState (nearParameters N 2 q (alpha n)) (u n))
    (hA : massL2 v = commonMass N 2 q 2)
    (hB : localLq q v = commonLocal N 2 q 2)
    (hD : interaction (nearParameters N 2 q 2) v = commonInteraction N 2 q 2) :
    Tendsto (fun n => energy (nearParameters N 2 q (alpha n)) (u n))
      atTop (𝓝 (energy (nearParameters N 2 q 2) v)) := by
  obtain ⟨hAc, hBc, hDc⟩ := TfcTf000.P2NearNewtonMoments.common_moments_continuousAt_two hN hqLower hqUpper
  have hAt : Tendsto (fun n => commonMass N (2 : ℝ) q (alpha n))
      atTop (𝓝 (commonMass N (2 : ℝ) q 2)) := hAc.tendsto.comp halpha
  have hBt : Tendsto (fun n => commonLocal N (2 : ℝ) q (alpha n))
      atTop (𝓝 (commonLocal N (2 : ℝ) q 2)) := hBc.tendsto.comp halpha
  have hDt : Tendsto (fun n => commonInteraction N (2 : ℝ) q (alpha n))
      atTop (𝓝 (commonInteraction N (2 : ℝ) q 2)) := hDc.tendsto.comp halpha
  have hEt : Tendsto (fun n => commonMass N (2 : ℝ) q (alpha n)/2 +
      commonLocal N (2 : ℝ) q (alpha n)/q - commonInteraction N (2 : ℝ) q (alpha n)/(2*(2 : ℝ)))
      atTop (𝓝 (commonMass N (2 : ℝ) q 2/2 + commonLocal N (2 : ℝ) q 2/q -
        commonInteraction N (2 : ℝ) q 2/(2*(2 : ℝ)))) :=
    ((hAt.div_const 2).add (hBt.div_const q)).sub (hDt.div_const (2*(2 : ℝ)))
  have hE (n : ℕ) : energy (nearParameters N (2 : ℝ) q (alpha n)) (u n) =
      commonMass N (2 : ℝ) q (alpha n)/2 + commonLocal N (2 : ℝ) q (alpha n)/q -
        commonInteraction N (2 : ℝ) q (alpha n)/(2*(2 : ℝ)) := by
    obtain ⟨hnA, hnB, hnD⟩ := ground_moments_eq_common (hu n)
    change massL2 (u n)/2 + localLq q (u n)/q -
      interaction (nearParameters N (2 : ℝ) q (alpha n)) (u n)/(2*(2 : ℝ)) = _
    rw [hnA, hnB, hnD]
  have hE2 : energy (nearParameters N (2 : ℝ) q 2) v =
      commonMass N (2 : ℝ) q 2/2 + commonLocal N (2 : ℝ) q 2/q - commonInteraction N (2 : ℝ) q 2/(2*(2 : ℝ)) := by
    change massL2 v/2 + localLq q v/q - interaction (nearParameters N (2 : ℝ) q 2) v/(2*(2 : ℝ)) = _
    rw [hA, hB, hD]
  simpa only [hE2] using
    hEt.congr' (Eventually.of_forall fun n => (hE n).symm)

theorem admissible_interaction_continuousAt_two {N : ℕ} {q : ℝ}
    (hN : 3 ≤ N) (hqLower : 4*(N : ℝ)/((N : ℝ)+2) < q) (hqUpper : q < 4)
    {w : Profile N} (hw : AdmissibleFunction (nearParameters N 2 q 2) w) :
    ContinuousAt (fun alpha : ℝ => interaction (nearParameters N 2 q alpha) w) 2 := by
  obtain ⟨epsilon0, weight0, hepsilon0, hweight0, hweightN, hadm0⟩ :=
    TfcTf000.P2NearNewtonParameters.exists_fixed_weight_window hN hqLower
  have hp2 : (nearParameters N 2 q 2).IsAdmissible :=
    (hadm0 2 (by simpa only [sub_self, abs_zero] using hepsilon0)).1
  by_cases hnz : NonzeroAE w
  · let U : Profile N := normalizedProfile (nearParameters N (2 : ℝ) q 2) w
    have hUad : AdmissibleFunction (nearParameters N (2 : ℝ) q 2) U :=
      normalizedProfile_admissible hp2 hw hnz
    have hU2 : massL2 U = 1 := normalizedProfile_massL2 hp2 hw hnz
    have hUq : localLq q U = 1 := normalizedProfile_localLq hp2 hw hnz
    obtain ⟨epsilon, L, hepsilon, hL, hadm, hbound⟩ :=
      TfcTf000.P2NearNewtonMoments.exists_normalized_interaction_lipschitz_window hN hqLower hqUpper
    have htwo : |(2 : ℝ)-2| < epsilon := by
      simpa only [sub_self, abs_zero] using hepsilon
    have hnear : ∀ᶠ alpha : ℝ in 𝓝 2, |alpha-2| < epsilon := by
      have hball : ∀ᶠ alpha : ℝ in 𝓝 2, alpha ∈ Metric.ball 2 epsilon :=
        Metric.ball_mem_nhds (2 : ℝ) hepsilon
      exact hball.mono fun alpha halpha => by
        simpa only [Metric.mem_ball, Real.dist_eq] using halpha
    have hUcont : ContinuousAt (fun alpha : ℝ =>
        interaction (nearParameters N (2 : ℝ) q alpha) U) 2 := by
      change Tendsto (fun alpha : ℝ => interaction (nearParameters N (2 : ℝ) q alpha) U)
        (𝓝 2) (𝓝 (interaction (nearParameters N (2 : ℝ) q 2) U))
      apply tendsto_iff_norm_sub_tendsto_zero.mpr
      have hestimate : ∀ᶠ alpha : ℝ in 𝓝 2,
          |interaction (nearParameters N (2 : ℝ) q alpha) U - interaction (nearParameters N (2 : ℝ) q 2) U| ≤
            L*|alpha-2| :=
        hnear.mono fun alpha halpha => hbound alpha 2 halpha htwo U hUad hU2 hUq
      have hmajor : Tendsto (fun alpha : ℝ => L*|alpha-2|) (𝓝 2) (𝓝 (0 : ℝ)) := by
        simpa only [id_eq, sub_self, abs_zero, mul_zero] using
          ((tendsto_id : Tendsto (fun alpha : ℝ => alpha) (𝓝 2) (𝓝 (2 : ℝ))).sub
            (tendsto_const_nhds : Tendsto (fun _ : ℝ => (2 : ℝ)) (𝓝 2) (𝓝 2))).abs.const_mul L
      have habs := squeeze_zero' (Eventually.of_forall fun alpha => abs_nonneg _) hestimate hmajor
      simpa only [Real.norm_eq_abs] using habs
    have hprod := momentProduct_continuousAt_two hp2 hw hnz
    apply (hUcont.mul hprod).congr
    filter_upwards [hnear] with alpha halpha
    have hwalpha : AdmissibleFunction (nearParameters N (2 : ℝ) q alpha) w := hw
    have hUalpha : normalizedProfile (nearParameters N (2 : ℝ) q alpha) w = U := rfl
    have hQ : interaction (nearParameters N (2 : ℝ) q alpha) U =
        interaction (nearParameters N (2 : ℝ) q alpha) w / momentProduct (nearParameters N (2 : ℝ) q alpha) w := by
      simpa only [hUalpha, quotient] using
        normalizedProfile_interaction_eq_quotient (hadm alpha halpha) hwalpha hnz
    have hMP := momentProduct_pos hwalpha (hadm alpha halpha).q_pos hnz
    exact ((div_eq_iff hMP.ne').mp hQ.symm).symm
  · have hz : w =ᵐ[lebesgue N] 0 := by simpa only [NonzeroAE, not_not] using hnz
    have hzero (alpha : ℝ) : interaction (nearParameters N (2 : ℝ) q alpha) w = 0 :=
      P2Mass.interaction_eq_zero_of_ae_zero hp2.p_pos hz
    exact (continuousAt_const : ContinuousAt (fun _ : ℝ => (0 : ℝ)) 2).congr
      (Eventually.of_forall fun alpha => (hzero alpha).symm)

private theorem restored_energy_continuousAt_two {N : ℕ} {q : ℝ}
    (hN : 3 ≤ N) (hqLower : 4*(N : ℝ)/((N : ℝ)+2) < q) (hqUpper : q < 4)
    {w : Profile N} (hw : AdmissibleFunction (nearParameters N 2 q 2) w)
    (hnz : NonzeroAE w) :
    ContinuousAt (fun alpha : ℝ => Restoration.restoredEnergy (N : ℝ) alpha 2
      (localEnergy (nearParameters N 2 q alpha) w)
      (interaction (nearParameters N 2 q alpha) w)) 2 := by
  obtain ⟨epsilon0, weight0, hepsilon0, hweight0, hweightN, hadm0⟩ :=
    TfcTf000.P2NearNewtonParameters.exists_fixed_weight_window hN hqLower
  have hp2 : (nearParameters N 2 q 2).IsAdmissible :=
    (hadm0 2 (by simpa only [sub_self, abs_zero] using hepsilon0)).1
  let C : ℝ := localEnergy (nearParameters N (2 : ℝ) q 2) w
  have hC : 0 < C := hw.localEnergy_pos hp2 hnz
  have hD : 0 < interaction (nearParameters N (2 : ℝ) q 2) w := hw.interaction_pos hp2 hnz
  have hN0 : 0 < (N : ℝ) := by exact_mod_cast hp2.N_pos
  have hNp : (N : ℝ)+2 ≠ 0 := hp2.N_add_alpha_pos.ne'
  have hDc := admissible_interaction_continuousAt_two hN hqLower hqUpper hw
  have hden : ContinuousAt (fun alpha : ℝ =>
      ((N : ℝ)+alpha)*interaction (nearParameters N (2 : ℝ) q alpha) w) 2 :=
    (continuousAt_const.add continuousAt_id).mul hDc
  have hratio : ContinuousAt (fun alpha : ℝ =>
      Restoration.restoringRatio (N : ℝ) alpha (2 : ℝ) C (interaction (nearParameters N (2 : ℝ) q alpha) w)) 2 := by
    change ContinuousAt (fun alpha : ℝ =>
      2*(2 : ℝ)*(N : ℝ)*C/(((N : ℝ)+alpha)*interaction (nearParameters N (2 : ℝ) q alpha) w)) 2
    exact continuousAt_const.div hden (mul_ne_zero hNp hD.ne')
  have hratioPos : 0 < Restoration.restoringRatio (N : ℝ) 2 (2 : ℝ) C
      (interaction (nearParameters N (2 : ℝ) q 2) w) :=
    Restoration.restoringRatio_pos hN0 (by norm_num) hp2.p_pos hC hD
  have hexponent : ContinuousAt (fun alpha : ℝ => (N : ℝ)/alpha) 2 :=
    continuousAt_const.div continuousAt_id (by norm_num)
  have hfront : ContinuousAt (fun alpha : ℝ => alpha/((N : ℝ)+alpha)*C) 2 :=
    (continuousAt_id.div (continuousAt_const.add continuousAt_id) hNp).mul continuousAt_const
  change ContinuousAt (fun alpha : ℝ => alpha/((N : ℝ)+alpha)*C *
    Restoration.restoringRatio (N : ℝ) alpha (2 : ℝ) C (interaction (nearParameters N (2 : ℝ) q alpha) w) ^
      ((N : ℝ)/alpha)) 2
  exact hfront.mul (hratio.rpow hexponent (Or.inl hratioPos.ne'))

theorem original_ground_newton_limit_isGroundState {N : ℕ} {q : ℝ}
    (hN : 3 ≤ N) (hqLower : 4*(N : ℝ)/((N : ℝ)+2) < q) (hqUpper : q < 4)
    {alpha : ℕ → ℝ} {u : ℕ → Profile N} {v : Profile N}
    (halpha : Tendsto alpha atTop (𝓝 (2 : ℝ)))
    (hu : ∀ n, IsGroundState (nearParameters N 2 q (alpha n)) (u n))
    (hv : IsSolution (nearParameters N 2 q 2) v)
    (hA : massL2 v = commonMass N 2 q 2)
    (hB : localLq q v = commonLocal N 2 q 2)
    (hD : interaction (nearParameters N 2 q 2) v = commonInteraction N 2 q 2) :
    IsGroundState (nearParameters N 2 q 2) v := by
  obtain ⟨epsilon0, weight0, hepsilon0, hweight0, hweightN, hadm0⟩ :=
    TfcTf000.P2NearNewtonParameters.exists_fixed_weight_window hN hqLower
  have hp2 : (nearParameters N 2 q 2).IsAdmissible :=
    (hadm0 2 (by simpa only [sub_self, abs_zero] using hepsilon0)).1
  obtain ⟨hAc, hBc, hDc⟩ := TfcTf000.P2NearNewtonMoments.common_moments_continuousAt_two hN hqLower hqUpper
  have hAt : Tendsto (fun n => commonMass N (2 : ℝ) q (alpha n))
      atTop (𝓝 (commonMass N (2 : ℝ) q 2)) := hAc.tendsto.comp halpha
  have hBt : Tendsto (fun n => commonLocal N (2 : ℝ) q (alpha n))
      atTop (𝓝 (commonLocal N (2 : ℝ) q 2)) := hBc.tendsto.comp halpha
  have hDt : Tendsto (fun n => commonInteraction N (2 : ℝ) q (alpha n))
      atTop (𝓝 (commonInteraction N (2 : ℝ) q 2)) := hDc.tendsto.comp halpha
  have hNt : Tendsto (fun _ : ℕ => (N : ℝ)) atTop (𝓝 (N : ℝ)) := tendsto_const_nhds
  have hPt : Tendsto (fun n => (N : ℝ)*commonMass N (2 : ℝ) q (alpha n)/2 +
      (N : ℝ)*commonLocal N (2 : ℝ) q (alpha n)/q -
        ((N : ℝ)+alpha n)*commonInteraction N (2 : ℝ) q (alpha n)/(2*(2 : ℝ))) atTop
      (𝓝 ((N : ℝ)*commonMass N (2 : ℝ) q 2/2 + (N : ℝ)*commonLocal N (2 : ℝ) q 2/q -
        ((N : ℝ)+2)*commonInteraction N (2 : ℝ) q 2/(2*(2 : ℝ)))) :=
    (((hAt.const_mul (N : ℝ)).div_const 2).add
      ((hBt.const_mul (N : ℝ)).div_const q)).sub
        (((hNt.add halpha).mul hDt).div_const (2*(2 : ℝ)))
  have hP (n : ℕ) : pohozaev (nearParameters N (2 : ℝ) q (alpha n)) (u n) =
      (N : ℝ)*commonMass N (2 : ℝ) q (alpha n)/2 + (N : ℝ)*commonLocal N (2 : ℝ) q (alpha n)/q -
        ((N : ℝ)+alpha n)*commonInteraction N (2 : ℝ) q (alpha n)/(2*(2 : ℝ)) := by
    obtain ⟨hnA, hnB, hnD⟩ := ground_moments_eq_common (hu n)
    change (N : ℝ)*massL2 (u n)/2 + (N : ℝ)*localLq q (u n)/q -
      ((N : ℝ)+alpha n)*interaction (nearParameters N (2 : ℝ) q (alpha n)) (u n)/(2*(2 : ℝ)) = _
    rw [hnA, hnB, hnD]
  have hPactual : Tendsto (fun n => pohozaev (nearParameters N (2 : ℝ) q (alpha n)) (u n))
      atTop (𝓝 (pohozaev (nearParameters N (2 : ℝ) q 2) v)) := by
    have hP2 : pohozaev (nearParameters N (2 : ℝ) q 2) v =
        (N : ℝ)*commonMass N (2 : ℝ) q 2/2 + (N : ℝ)*commonLocal N (2 : ℝ) q 2/q -
          ((N : ℝ)+2)*commonInteraction N (2 : ℝ) q 2/(2*(2 : ℝ)) := by
      change (N : ℝ)*massL2 v/2 + (N : ℝ)*localLq q v/q -
        ((N : ℝ)+2)*interaction (nearParameters N (2 : ℝ) q 2) v/(2*(2 : ℝ)) = _
      rw [hA, hB, hD]
    simpa only [hP2] using
      hPt.congr' (Eventually.of_forall fun n => (hP n).symm)
  have hPzero : Tendsto (fun n => pohozaev (nearParameters N (2 : ℝ) q (alpha n)) (u n))
      atTop (𝓝 (0 : ℝ)) :=
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0)).congr'
      (Eventually.of_forall fun n => (hu n).isPohozaevCompetitor.2.2.symm)
  have hvP : pohozaev (nearParameters N (2 : ℝ) q 2) v = 0 :=
    tendsto_nhds_unique hPactual hPzero
  refine ⟨hp2, hv, ⟨hv.1, hv.2.2.1, hvP⟩, ?_⟩
  intro w hw
  have hEt := original_ground_energy_tendsto hN hqLower hqUpper halpha hu hA hB hD
  have hRestore : Tendsto (fun n => Restoration.restoredEnergy (N : ℝ) (alpha n) (2 : ℝ)
      (localEnergy (nearParameters N (2 : ℝ) q (alpha n)) w)
      (interaction (nearParameters N (2 : ℝ) q (alpha n)) w)) atTop
      (𝓝 (energy (nearParameters N (2 : ℝ) q 2) w)) := by
    have ht := (restored_energy_continuousAt_two hN hqLower hqUpper hw.1 hw.2.1).tendsto.comp halpha
    change Tendsto (fun n => Restoration.restoredEnergy (N : ℝ) (alpha n) (2 : ℝ)
      (localEnergy (nearParameters N (2 : ℝ) q (alpha n)) w)
      (interaction (nearParameters N (2 : ℝ) q (alpha n)) w)) atTop
      (𝓝 (Restoration.restoredEnergy (N : ℝ) 2 (2 : ℝ)
        (localEnergy (nearParameters N (2 : ℝ) q 2) w) (interaction (nearParameters N (2 : ℝ) q 2) w))) at ht
    have hcost : Restoration.restoredEnergy (N : ℝ) 2 (2 : ℝ)
        (localEnergy (nearParameters N (2 : ℝ) q 2) w) (interaction (nearParameters N (2 : ℝ) q 2) w) =
          energy (nearParameters N (2 : ℝ) q 2) w := hw.restoredEnergy_eq_energy hp2
    exact hcost ▸ ht
  apply le_of_tendsto_of_tendsto hEt hRestore
  exact Eventually.of_forall fun n => (hu n).le_restored_energy
    (show AdmissibleFunction (nearParameters N (2 : ℝ) q (alpha n)) w from hw.1) hw.2.1

theorem original_ground_newton_limit_subsequence {N : ℕ} {q : ℝ}
    (hN : 3 ≤ N) (hqLower : 4*(N : ℝ)/((N : ℝ)+2) < q) (hqUpper : q < 4)
    {alpha : ℕ → ℝ} {u : ℕ → Profile N}
    (halpha : Tendsto alpha atTop (𝓝 (2 : ℝ)))
    (hu : ∀ n, IsGroundState (nearParameters N 2 q (alpha n)) (u n))
    (w : ∀ n, WeakRadialWitness (u n)) :
    ∃ sigma : ℕ → ℕ, StrictMono sigma ∧ ∃ v : Profile N,
      ∃ wv : WeakRadialWitness v,
        IsGroundState (nearParameters N 2 q 2) v ∧
        ∀ s : ℝ, 0 ≤ s → s < (N : ℝ)-2 →
          NearNewtonSpace.PhysicalClass s (potential (nearParameters N 2 q 2) v) ∧
          ∀ eta > 0, ∀ᶠ n in atTop, ∀ x : Space N,
            NearNewtonSpace.weight s x *
              |potential (nearParameters N 2 q (alpha (sigma n))) (u (sigma n)) x -
                potential (nearParameters N 2 q 2) v x| < eta := by
  obtain ⟨sigma, hsigma, v, wv, hv, hpoint, hA, hB, hD, h2, hqerr,
      hLp2, hLpq, hrhoInt, hL1, hUni, hTail, hWeighted⟩ :=
    TfcTf000.P2NearNewtonPotentialConvergence.original_ground_potential_convergence_subsequence
      hN hqLower hqUpper halpha hu w
  have hvGround := original_ground_newton_limit_isGroundState hN hqLower hqUpper
    (halpha.comp hsigma.tendsto_atTop) (fun n => hu (sigma n)) hv hA hB hD
  exact ⟨sigma, hsigma, v, wv, hvGround, hWeighted⟩

end TfcTf000.P2NearNewtonLimitGround
end
end


section

/-!
# Parameter-only capture of every original centered p2 ground

F046 / TF009, original all-ground Section8 and local-branch Section4.
The actual full-real Newton minimum and all-p Newton centered uniqueness
pay EVERY-ground capture. The moving-threshold fixed-point and its compact
Newton Fredholm inverse are reused only through the passed p2 producers.
Raw AE equality follows from the all-alpha global quadratic inverse.
No source cap/support, low-p inverse or k*sigma>N premise is inserted.
The conditional anchor is removed by the separate final theorem.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal BoundedContinuousFunction
namespace TfcTf000.P2NearNewtonCapture
open TfcTf000.NearNewtonParameters TfcTf000.NearNewtonSpace TfcTf000.RadialBoundary

private theorem physicalClass_of_weighted_close {N : ℕ} {s C : ℝ}
    (hC : 0 ≤ C) {f W : Profile N}
    (hf : Continuous f)
    (hr : ∀ x y : Space N, ‖x‖ = ‖y‖ → f x = f y)
    (hW : PhysicalClass s W)
    (hclose : ∀ x : Space N, weight s x * |f x-W x| ≤ C) :
    PhysicalClass s f := by
  obtain ⟨hWc, hWr, K, hK, hbound⟩ := hW
  refine ⟨hf, hr, C+K, add_nonneg hC hK, ?_⟩
  intro x
  have htri : |f x| ≤ |f x-W x| + |W x| := by
    calc
      |f x| = |(f x-W x)+W x| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
  calc
    weight s x * |f x| ≤ weight s x * (|f x-W x|+|W x|) :=
      mul_le_mul_of_nonneg_left htri (weight_pos s x).le
    _ = weight s x * |f x-W x| + weight s x * |W x| := mul_add _ _ _
    _ ≤ C+K := add_le_add (hclose x) (hbound x)

private theorem norm_sub_le_of_physical_close {N : ℕ} {s C : ℝ}
    (hC : 0 ≤ C) (V W : WeightedRadial N s)
    (hclose : ∀ x : Space N,
      weight s x * |physical s V x-physical s W x| ≤ C) :
    ‖V-W‖ ≤ C := by
  apply (norm_le_iff_weighted s (V-W) hC).mpr
  intro x
  have hsub : physical s (V-W) x = physical s V x-physical s W x := by
    change ((V : Space N →ᵇ ℝ) x-(W : Space N →ᵇ ℝ) x) / weight s x =
      (V : Space N →ᵇ ℝ) x / weight s x-(W : Space N →ᵇ ℝ) x / weight s x
    exact sub_div _ _ _
  rw [hsub]
  exact hclose x

private theorem capture_sequence_contradiction {N : ℕ} {q : ℝ}
    (hN : 3 ≤ N) (hqLower : 4*(N : ℝ)/((N : ℝ)+2) < q) (hqUpper : q < 4)
    {v : Profile N} (hv : IsGroundState (nearParameters N 2 q 2) v)
    (wv : WeakRadialWitness v) {s : ℝ} (hs : 0 ≤ s) (hsN : s < (N : ℝ)-2)
    {alpha : ℕ → ℝ} {u : ℕ → Profile N}
    (halpha : Tendsto alpha atTop (𝓝 (2 : ℝ)))
    (hu : ∀ n, IsGroundState (nearParameters N 2 q (alpha n)) (u n))
    (w : ∀ n, WeakRadialWitness (u n)) {eta : ℝ} (heta : 0 < eta)
    (x : ℕ → Space N)
    (hbad : ∀ n, eta ≤ weight s (x n) *
      |potential (nearParameters N 2 q (alpha n)) (u n) (x n)-
        potential (nearParameters N 2 q 2) v (x n)|) : False := by
  obtain ⟨sigma, hsigma, v0, w0, hv0, hweighted⟩ :=
    TfcTf000.P2NearNewtonLimitGround.original_ground_newton_limit_subsequence
      hN hqLower hqUpper halpha hu w
  have heq : v0 =ᵐ[lebesgue N] v :=
    @NewtonUniqueness.ground_eq_ae_weakRadial (nearParameters N (2 : ℝ) q 2)
      v0 v hv0 hv hN rfl w0 wv
  have hpot : potential (nearParameters N (2 : ℝ) q 2) v0 =
      potential (nearParameters N (2 : ℝ) q 2) v := by
    funext y
    exact @potential_congr_ae (nearParameters N (2 : ℝ) q 2) v0 v heq y
  have hlimit : ∀ᶠ n in atTop, ∀ y : Space N,
      weight s y * |potential (nearParameters N (2 : ℝ) q (alpha (sigma n))) (u (sigma n)) y-
        potential (nearParameters N (2 : ℝ) q 2) v0 y| < eta := (hweighted s hs hsN).2 eta heta
  obtain ⟨n, hn⟩ := hlimit.exists
  have hless : weight s (x (sigma n)) *
      |potential (nearParameters N (2 : ℝ) q (alpha (sigma n))) (u (sigma n)) (x (sigma n))-
        potential (nearParameters N (2 : ℝ) q 2) v (x (sigma n))| < eta := by
    rw [← hpot]
    exact hn (x (sigma n))
  exact (not_lt_of_ge (hbad (sigma n))) hless

theorem original_ground_newton_capture {N : ℕ} {q : ℝ}
    (hN : 3 ≤ N) (hqLower : 4*(N : ℝ)/((N : ℝ)+2) < q) (hqUpper : q < 4)
    {v : Profile N} (hv : IsGroundState (nearParameters N 2 q 2) v)
    (wv : WeakRadialWitness v) {s : ℝ} (hs : 0 ≤ s) (hsN : s < (N : ℝ)-2) :
    ∀ eta > 0, ∃ epsilon > 0,
      ∀ alpha : ℝ, |alpha-2| < epsilon →
      ∀ u : Profile N, IsGroundState (nearParameters N 2 q alpha) u →
      ∀ w : WeakRadialWitness u, ∀ x : Space N,
        weight s x * |potential (nearParameters N 2 q alpha) u x -
          potential (nearParameters N 2 q 2) v x| < eta := by
  classical
  intro eta heta
  by_contra hExists
  push_neg at hExists
  have hcounter : ∀ n : ℕ, ∃ alpha : ℝ,
      |alpha-2| < ((1 : ℝ)/2)^n ∧ ∃ u : Profile N,
        IsGroundState (nearParameters N (2 : ℝ) q alpha) u ∧
        ∃ w : WeakRadialWitness u, ∃ x : Space N,
          eta ≤ weight s x * |potential (nearParameters N (2 : ℝ) q alpha) u x-
            potential (nearParameters N (2 : ℝ) q 2) v x| := by
    intro n
    exact hExists (((1 : ℝ)/2)^n) (pow_pos (by norm_num) n)
  choose alpha hdist u hu w x hbad using hcounter
  have hdelta : Tendsto (fun n : ℕ => ((1 : ℝ)/2)^n) atTop (𝓝 (0 : ℝ)) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have halpha : Tendsto alpha atTop (𝓝 (2 : ℝ)) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simpa only [Real.norm_eq_abs] using
      squeeze_zero' (Eventually.of_forall fun n => abs_nonneg (alpha n-2))
        (Eventually.of_forall fun n => (hdist n).le) hdelta
  exact capture_sequence_contradiction hN hqLower hqUpper hv wv hs hsN
    halpha hu w heta x hbad

private theorem parameter_map_physical {N : ℕ} {q : ℝ}
    (hN : 1 ≤ N) (hq : 2 < q) (hqUpper : q < 4)
    (s : ℝ) (hs : 0 < s) (d : ℝ) {a c e b : ℝ}
    (ha : 0 < a) (hac : a < c) (heb : e < b) (hbN : b < (N : ℝ))
    (hd : (N : ℝ) < d) (hsb : s+b ≤ (N : ℝ))
    (alpha : Icc c e) (V : WeightedRadial N s) :
    physical s (TfcTf000.P2NearNewtonNonlinearMap.parameterNonlinearMap
      (N := N) (q := q) hN hq hqUpper s hs d ha hac heb hbN hd hsb alpha V) =
      TfcTf000.SmallSetInteraction.densityPotential N alpha.1
        (fun x => TfcTf000.P2NearNewtonScalar.threshold q (physical s V x)) := by
  unfold TfcTf000.P2NearNewtonNonlinearMap.parameterNonlinearMap
    TfcTf000.NearNewtonNonlinearMap.parameterRieszMap
    TfcTf000.NearNewtonRieszParameter.intervalRieszMap
  rw [TfcTf000.NearNewtonRieszMap.physical_rieszMap]
  congr 1
  funext x
  exact TfcTf000.P2NearNewtonNemytskii.physical_thresholdMap hq hqUpper s hs d V x

private theorem parameter_fixedPoint_of_original_ground {N : ℕ} {q : ℝ}
    (hp2 : (nearParameters N 2 q 2).IsAdmissible) (hqUpper : q < 4)
    (s : ℝ) (hs : 0 < s) (d : ℝ) {a c e b : ℝ}
    (ha : 0 < a) (hac : a < c) (heb : e < b) (hbN : b < (N : ℝ))
    (hd : (N : ℝ) < d) (hsb : s+b ≤ (N : ℝ))
    (alpha : Icc c e) {u : Profile N}
    (hu : IsGroundState (nearParameters N 2 q alpha.1) u)
    (w : WeakRadialWitness u) (V : WeightedRadial N s)
    (hV : physical s V = potential (nearParameters N 2 q alpha.1) u) :
    TfcTf000.P2NearNewtonNonlinearMap.parameterNonlinearMap hp2.1 hp2.q_gt_two hqUpper s hs d
      ha hac heb hbN hd hsb alpha V = V := by
  have hN1 : 1 ≤ N := hp2.1
  have hq2 : 2 < q := hp2.q_gt_two
  change TfcTf000.P2NearNewtonNonlinearMap.parameterNonlinearMap
    (N := N) (q := q) hN1 hq2 hqUpper s hs d ha hac heb hbN hd hsb alpha V = V
  apply physical_injective s
  rw [parameter_map_physical hN1 hq2 hqUpper s hs d ha hac heb hbN hd hsb alpha V, hV]
  funext x
  change (∫ y, rieszKernel N alpha.1 (x-y) *
    TfcTf000.P2NearNewtonScalar.threshold q (potential (nearParameters N 2 q alpha.1) u y)
      ∂lebesgue N) =
    ∫ y, rieszKernel N alpha.1 (x-y) * absPow (2 : ℝ) u y ∂lebesgue N
  apply integral_congr_ae
  have hDensity := TfcTf000.P2NearNewtonScalar.ground_density_ae_threshold w hu rfl
  dsimp only [nearParameters] at hDensity
  filter_upwards [hDensity] with y hy
  rw [hy]
  rfl


private theorem original_pair_eq_of_captured_branch {params : Parameters}
    (hp2 : params.p = 2) (s : ℝ) (radius : ℝ) (hradius : 0 < radius)
    (F : WeightedRadial params.N s → WeightedRadial params.N s)
    (V2 : WeightedRadial params.N s)
    (hphysical : ∀ V : WeightedRadial params.N s,
      physical s (F V) = TfcTf000.SmallSetInteraction.densityPotential params.N params.alpha
        (fun x => TfcTf000.P2NearNewtonScalar.threshold params.q (physical s V x)))
    (hbranch : ∃! V : WeightedRadial params.N s, ‖V-V2‖ ≤ radius ∧ F V = V)
    {u1 u2 : Profile params.N}
    (hu1 : IsGroundState params u1) (hu2 : IsGroundState params u2)
    (w1 : WeakRadialWitness u1) (w2 : WeakRadialWitness u2)
    (hclose1 : ∀ x : Space params.N, weight s x * |potential params u1 x-physical s V2 x| ≤ radius)
    (hclose2 : ∀ x : Space params.N, weight s x * |potential params u2 x-physical s V2 x| ≤ radius) :
    u1 =ᵐ[lebesgue params.N] u2 := by
  have hV2class : PhysicalClass s (physical s V2) :=
    (exists_physical_iff (N := params.N) s _).mp ⟨V2, rfl⟩
  have hclass (u : Profile params.N) (hu : IsGroundState params u)
      (w : WeakRadialWitness u)
      (hclose : ∀ x : Space params.N, weight s x * |potential params u x-physical s V2 x| ≤ radius) :
      PhysicalClass s (potential params u) := by
    apply physicalClass_of_weighted_close hradius.le
      (hu.isSolution.potential_continuous hu.isAdmissible)
      (fun x y hxy => NearNewtonAnchor.solution_potential_radial
        hu.isSolution hu.isAdmissible w hxy) hV2class
    exact hclose
  obtain ⟨V1, hV1⟩ := (exists_physical_iff (N := params.N) s _).mpr
    (hclass u1 hu1 w1 hclose1)
  obtain ⟨Vother, hVother⟩ := (exists_physical_iff (N := params.N) s _).mpr
    (hclass u2 hu2 w2 hclose2)
  have hball (u : Profile params.N) (V : WeightedRadial params.N s)
      (hV : physical s V = potential params u)
      (hclose : ∀ x : Space params.N, weight s x * |potential params u x-physical s V2 x| ≤ radius) :
      ‖V-V2‖ ≤ radius :=
    norm_sub_le_of_physical_close hradius.le V V2 (fun x => by
      rw [hV]
      exact hclose x)
  have hFixed (u : Profile params.N) (hu : IsGroundState params u)
      (w : WeakRadialWitness u) (V : WeightedRadial params.N s)
      (hV : physical s V = potential params u) : F V = V := by
    apply physical_injective s
    rw [hphysical, hV]
    funext x
    unfold TfcTf000.SmallSetInteraction.densityPotential potential
    apply integral_congr_ae
    filter_upwards [TfcTf000.P2NearNewtonScalar.ground_density_ae_threshold w hu hp2] with y hy
    rw [hy]
    simp only [potential]
  obtain ⟨Vstar, hstar, huniq⟩ := hbranch
  have h1 : V1 = Vstar := huniq V1
    ⟨hball u1 V1 hV1 hclose1, hFixed u1 hu1 w1 V1 hV1⟩
  have hother : Vother = Vstar := huniq Vother
    ⟨hball u2 Vother hVother hclose2, hFixed u2 hu2 w2 Vother hVother⟩
  have hpot : potential params u1 = potential params u2 := by
    rw [← hV1, ← hVother, h1, hother]
  have hInverse1 : u1 =ᵐ[lebesgue params.N] fun x : Space params.N =>
      TfcTf000.OriginalPositiveInverse.quadraticInverse params.q (potential params u1 x) :=
    TfcTf000.P2Fractional.ground_ae_global_inverse w1 hu1 hp2
  have hInverse2 : u2 =ᵐ[lebesgue params.N] fun x : Space params.N =>
      TfcTf000.OriginalPositiveInverse.quadraticInverse params.q (potential params u2 x) :=
    TfcTf000.P2Fractional.ground_ae_global_inverse w2 hu2 hp2
  filter_upwards [hInverse1, hInverse2] with x hx1 hx2
  rw [hx1, hx2, hpot]


theorem ground_newton_nearby_weakRadial_uniqueness {N : ℕ} {q : ℝ}
    (hN : 3 ≤ N) (hqLower : 4*(N : ℝ)/((N : ℝ)+2) < q) (hqUpper : q < 4)
    {v : Profile N} (hv : IsGroundState (nearParameters N 2 q 2) v)
    (wv : WeakRadialWitness v) :
    ∃ epsilon > 0, ∀ alpha : ℝ, |alpha-2| < epsilon →
      (nearParameters N 2 q alpha).IsAdmissible ∧
      ∀ u1 u2 : Profile N,
        IsGroundState (nearParameters N 2 q alpha) u1 →
        IsGroundState (nearParameters N 2 q alpha) u2 →
        ∀ w1 : WeakRadialWitness u1, ∀ w2 : WeakRadialWitness u2,
          u1 =ᵐ[lebesgue N] u2 := by
  classical
  obtain ⟨epsilon0, s, hepsilon0, hs, hsN, hwindow⟩ :=
    TfcTf000.P2NearNewtonParameters.exists_fixed_weight_window hN hqLower
  have h2near : |(2 : ℝ)-2| < epsilon0 := by simpa only [sub_self, abs_zero] using hepsilon0
  obtain ⟨hp2, hs2⟩ := hwindow 2 h2near
  let densityWeight : ℝ := (N : ℝ)+1
  have hDensityWeight : (N : ℝ) < densityWeight := by
    dsimp only [densityWeight]
    linarith
  let d : ℝ := min ((1 : ℝ)/4) (((N : ℝ)-s-2)/4)
  have hgap : 0 < (N : ℝ)-s-2 := by linarith
  have hd0 : 0 < d := lt_min (by norm_num) (div_pos hgap (by norm_num))
  have hdsmall : d ≤ (1 : ℝ)/4 := min_le_left _ _
  have hdgap : d ≤ ((N : ℝ)-s-2)/4 := min_le_right _ _
  let a : ℝ := 2-3*d
  let c : ℝ := 2-d
  let e : ℝ := 2+d
  let b : ℝ := 2+3*d
  have ha : 0 < a := by dsimp only [a]; linarith
  have hac : a < c := by dsimp only [a, c]; linarith
  have hc2 : c < 2 := by dsimp only [c]; linarith
  have h2e : 2 < e := by dsimp only [e]; linarith
  have heb : e < b := by dsimp only [e, b]; linarith
  have hbN : b < (N : ℝ) := by dsimp only [b]; linarith
  have hsb : s+b ≤ (N : ℝ) := by dsimp only [b]; linarith
  have hlocal : ∃ V2 : WeightedRadial N s,
      physical s V2 = potential (nearParameters N (2 : ℝ) q 2) v ∧
      ∃ delta radius : ℝ, 0 < delta ∧ 0 < radius ∧ radius < ‖V2‖/2 ∧
        ∀ alpha : Icc c e, |alpha.1-2| < delta →
          ∃! V : WeightedRadial N s, ‖V-V2‖ ≤ radius ∧
            TfcTf000.P2NearNewtonNonlinearMap.parameterNonlinearMap
              (N := N) (q := q) hv.isAdmissible.1 hv.isAdmissible.q_gt_two
              hqUpper s hs densityWeight ha hac heb hbN hDensityWeight hsb alpha V = V := by
    have hraw := TfcTf000.P2NearNewtonLocalBranch.ground_newton_local_integral_branch
      hv hN rfl wv rfl hqUpper s hs densityWeight
      ha hac hc2 h2e heb hbN hDensityWeight hsb
    dsimp only [nearParameters] at hraw
    exact hraw
  obtain ⟨V2, hV2, delta, radius, hdelta, hradius, hnonzero, hbranch⟩ := hlocal
  obtain ⟨epsilonCap, hepsilonCap, hcapture⟩ :=
    original_ground_newton_capture hN hqLower hqUpper hv wv hs.le hsN
      (radius/2) (by positivity)
  let epsilon : ℝ := min epsilon0 (min epsilonCap (min delta d))
  have hepsilon : 0 < epsilon := lt_min hepsilon0 (lt_min hepsilonCap (lt_min hdelta hd0))
  refine ⟨epsilon, hepsilon, ?_⟩
  intro alpha halpha
  have ha0 : |alpha-2| < epsilon0 := halpha.trans_le (min_le_left _ _)
  have haCap : |alpha-2| < epsilonCap :=
    halpha.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have haDelta : |alpha-2| < delta :=
    halpha.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have haD : |alpha-2| < d :=
    halpha.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hpalpha := (hwindow alpha ha0).1
  have hinterval : alpha ∈ Icc c e := by
    obtain ⟨hlo, hhi⟩ := abs_lt.mp haD
    constructor <;> dsimp only [c, e] <;> linarith
  let alpha' : Icc c e := ⟨alpha, hinterval⟩
  refine ⟨hpalpha, ?_⟩
  intro u1 u2 hu1 hu2 w1 w2
  let F : WeightedRadial N s → WeightedRadial N s :=
    TfcTf000.P2NearNewtonNonlinearMap.parameterNonlinearMap
      (N := N) (q := q) hv.isAdmissible.1 hv.isAdmissible.q_gt_two
      hqUpper s hs densityWeight ha hac heb hbN hDensityWeight hsb alpha'
  have hphysical : ∀ V : WeightedRadial N s, physical s (F V) =
      TfcTf000.SmallSetInteraction.densityPotential N alpha
        (fun x => TfcTf000.P2NearNewtonScalar.threshold q (physical s V x)) := by
    intro V
    exact parameter_map_physical hv.isAdmissible.1 hv.isAdmissible.q_gt_two
      hqUpper s hs densityWeight ha hac heb hbN hDensityWeight hsb alpha' V
  have hFbranch : ∃! V : WeightedRadial N s, ‖V-V2‖ ≤ radius ∧ F V = V :=
    hbranch alpha' haDelta
  have hV2data := hV2
  dsimp only [nearParameters] at hV2data
  have hclose1 : ∀ x : Space N, weight s x *
      |potential (nearParameters N 2 q alpha) u1 x-physical s V2 x| ≤ radius := by
    have hcap1 := hcapture alpha haCap u1 hu1 w1
    dsimp only [nearParameters] at hcap1
    dsimp only [nearParameters]
    intro x
    rw [hV2data]
    exact (hcap1 x).le.trans (by linarith)
  have hclose2 : ∀ x : Space N, weight s x *
      |potential (nearParameters N 2 q alpha) u2 x-physical s V2 x| ≤ radius := by
    have hcap2 := hcapture alpha haCap u2 hu2 w2
    dsimp only [nearParameters] at hcap2
    dsimp only [nearParameters]
    intro x
    rw [hV2data]
    exact (hcap2 x).le.trans (by linarith)
  exact original_pair_eq_of_captured_branch
    (params := nearParameters N (2 : ℝ) q alpha) rfl s radius hradius F V2
    (by simpa only [nearParameters] using hphysical) hFbranch hu1 hu2 w1 w2
    (by simpa only [nearParameters] using hclose1)
    (by simpa only [nearParameters] using hclose2)

end TfcTf000.P2NearNewtonCapture
end
end


section

/-!
# Original p2 two-sided near-Newton uniqueness at fixed coefficients

F046 / TF009, literal corrected statement02. One parameter-only window
precedes EVERY original full-real own-P ground pair. The actual compactness
and minimum theorem proves the Newton-anchor or empty-window dichotomy;
no existence or anchor is supplied. Actual p2 all-ground capture/local
uniqueness and the accepted original centering/translation algebra then
pay the translation-only conclusion and fixed-center radial corollary.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace TfcTf000.P2NearNewtonUniqueness
open TfcTf000.NearNewtonParameters TfcTf000.NearNewtonSpace TfcTf000.RadialBoundary

private theorem newton_ground_exists_or_nearby_ground_empty {N : ℕ} {q : ℝ}
    (hN : 3 ≤ N) (hqLower : 4*(N : ℝ)/((N : ℝ)+2) < q) (hqUpper : q < 4) :
    (∃ v : Profile N, IsGroundState (nearParameters N 2 q 2) v ∧
      Nonempty (WeakRadialWitness v)) ∨
    (∃ epsilon > 0, ∀ alpha : ℝ, |alpha-2| < epsilon →
      ∀ u : Profile N, ¬ IsGroundState (nearParameters N 2 q alpha) u) := by
  classical
  by_cases hex : ∃ v : Profile N, IsGroundState (nearParameters N (2 : ℝ) q 2) v ∧
      Nonempty (WeakRadialWitness v)
  · exact Or.inl hex
  · right
    by_contra hnear
    push_neg at hnear
    have hcounter : ∀ n : ℕ, ∃ alpha : ℝ,
        |alpha-2| < ((1 : ℝ)/2)^n ∧ ∃ u : Profile N,
          IsGroundState (nearParameters N (2 : ℝ) q alpha) u := by
      intro n
      exact hnear (((1 : ℝ)/2)^n) (pow_pos (by norm_num) n)
    choose alpha hdist u hu using hcounter
    have hdelta : Tendsto (fun n : ℕ => ((1 : ℝ)/2)^n) atTop (𝓝 (0 : ℝ)) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have halpha : Tendsto alpha atTop (𝓝 (2 : ℝ)) := by
      apply tendsto_iff_norm_sub_tendsto_zero.mpr
      simpa only [Real.norm_eq_abs] using
        squeeze_zero' (Eventually.of_forall fun n => abs_nonneg (alpha n-2))
          (Eventually.of_forall fun n => (hdist n).le) hdelta
    have hcenter : ∀ n : ℕ, ∃ v : Profile N,
        IsGroundState (nearParameters N (2 : ℝ) q (alpha n)) v ∧ Nonempty (WeakRadialWitness v) := by
      intro n
      obtain ⟨v, hv, htrans, hw⟩ := OriginalSymmetry.original_ground_has_translated_weakRadialWitness (hu n)
      exact ⟨v, hv, hw⟩
    choose v hv hw using hcenter
    let w : ∀ n, WeakRadialWitness (v n) := fun n => Classical.choice (hw n)
    obtain ⟨sigma, hsigma, v0, w0, hv0, hweighted⟩ :=
      TfcTf000.P2NearNewtonLimitGround.original_ground_newton_limit_subsequence
        hN hqLower hqUpper halpha hv w
    exact hex ⟨v0, hv0, ⟨w0⟩⟩

theorem near_newton_groundStateUniqueness {N : ℕ} {q : ℝ}
    (hN : 3 ≤ N) (hqLower : 4*(N : ℝ)/((N : ℝ)+2) < q) (hqUpper : q < 4) :
    ∃ epsilon > 0, ∀ alpha : ℝ, |alpha-2| < epsilon →
      (nearParameters N 2 q alpha).IsAdmissible ∧
      GroundStateUniqueness (nearParameters N 2 q alpha) ∧
      RadialGroundStateUniqueness (nearParameters N 2 q alpha) := by
  classical
  rcases newton_ground_exists_or_nearby_ground_empty hN hqLower hqUpper with
    ⟨v, hv, hwv⟩ | ⟨epsilonEmpty, hepsilonEmpty, hempty⟩
  · obtain ⟨wv⟩ := hwv
    obtain ⟨epsilon, hepsilon, hnear⟩ :=
      TfcTf000.P2NearNewtonCapture.ground_newton_nearby_weakRadial_uniqueness hN hqLower hqUpper hv wv
    refine ⟨epsilon, hepsilon, ?_⟩
    intro alpha halpha
    obtain ⟨hpalpha, huniq⟩ := hnear alpha halpha
    refine ⟨hpalpha, ?_, ?_⟩
    · intro u1 u2 hu1 hu2
      obtain ⟨v1, hv1, htrans1, hw1⟩ := OriginalSymmetry.original_ground_has_translated_weakRadialWitness hu1
      obtain ⟨v2, hv2, htrans2, hw2⟩ := OriginalSymmetry.original_ground_has_translated_weakRadialWitness hu2
      obtain ⟨w1⟩ := hw1
      obtain ⟨w2⟩ := hw2
      have hae : v1 =ᵐ[lebesgue N] v2 := huniq v1 v2 hv1 hv2 w1 w2
      have htrans : TranslationEquivalent v1 v2 := by
        refine ⟨(0 : Space (nearParameters N (2 : ℝ) q alpha).N), ?_⟩
        rw [translate_zero]
        exact hae
      exact htrans1.trans (htrans.trans htrans2.symm)
    · intro u1 u2 hu1 hu2 hr1 hr2
      obtain ⟨w1⟩ := exists_weakRadialWitness_of_radialNonincreasingAtOrigin hr1 hu1.isSolution.2.1
      obtain ⟨w2⟩ := exists_weakRadialWitness_of_radialNonincreasingAtOrigin hr2 hu2.isSolution.2.1
      exact huniq u1 u2 hu1 hu2 w1 w2
  · obtain ⟨epsilonAd, weightAd, hepsilonAd, hweightAd, hweightN, had⟩ :=
      TfcTf000.P2NearNewtonParameters.exists_fixed_weight_window hN hqLower
    let epsilon : ℝ := min epsilonEmpty epsilonAd
    refine ⟨epsilon, lt_min hepsilonEmpty hepsilonAd, ?_⟩
    intro alpha halpha
    have haEmpty : |alpha-2| < epsilonEmpty := halpha.trans_le (min_le_left _ _)
    have haAd : |alpha-2| < epsilonAd := halpha.trans_le (min_le_right _ _)
    refine ⟨(had alpha haAd).1, ?_, ?_⟩
    · intro u1 u2 hu1 hu2
      exact (hempty alpha haEmpty u1 hu1).elim
    · intro u1 u2 hu1 hu2 hr1 hr2
      exact (hempty alpha haEmpty u1 hu1).elim

end TfcTf000.P2NearNewtonUniqueness
end
end
