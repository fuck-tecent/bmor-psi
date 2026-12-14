import Conjectures.Tfc.Tf000.FixedCostInteraction
import Mathlib.Tactic
import Conjectures.Tfc.Tf008.Pack45

-- Ported from the official TFC Apache-2.0 4.32.1 reference archive
-- (commit 243c7a8980cd5688cb28803d8a461ec88d290945) to the 4.36.0 toolchain.

noncomputable section

section S01
/-!
# Actual original Newton minimum of every extracted near-Newton limit

F043 / TF008, original all-ground-state-compactness Section9. The true
signed admissible interaction is continuous at two by the frozen normalized
comparison and the actual two-moment normalization. Every original full-real
Pohozaev competitor is then restored at the varying alpha before passing
the original ground-state inequality to the limit. No separate existence
producer or Newton minimum premise is used.
-/

open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace TfcTf000.NearNewtonLimitGround
open TfcTf000.NearNewtonParameters TfcTf000.NearNewtonGroundMoments TfcTf000.AlphaZero TfcTf000.RadialBoundary

private theorem momentProduct_continuousAt_two {N : ℕ} {p q : ℝ}
    (hN : 3 ≤ N) (hpLower : 1+2/(N : ℝ) < p)
    (hq : 2*(N : ℝ)*p/((N : ℝ)+2) < q)
    {w : Profile N} (hw : AdmissibleFunction (nearParameters N p q 2) w)
    (hnz : NonzeroAE w) :
    ContinuousAt (fun alpha : ℝ => momentProduct (nearParameters N p q alpha) w) 2 := by
  have hp2 := newton_admissible hN hpLower hq
  have hA : 0 < massL2 w := hw.massL2_pos hnz
  have hB : 0 < localLq q w :=
    P2Mass.localLq_pos (params := nearParameters N p q 2) hw hp2.q_pos hnz
  have ha : ContinuousAt (fun alpha : ℝ => massExponent (nearParameters N p q alpha)) 2 := by
    change ContinuousAt (fun alpha : ℝ =>
      (q*((N : ℝ)+alpha)-2*(N : ℝ)*p)/((N : ℝ)*(q-2))) 2
    fun_prop
  have hb : ContinuousAt (fun alpha : ℝ => localExponent (nearParameters N p q alpha)) 2 := by
    change ContinuousAt (fun alpha : ℝ =>
      2*((N : ℝ)*(p-1)-alpha)/((N : ℝ)*(q-2))) 2
    fun_prop
  have hAc : ContinuousAt (fun _ : ℝ => massL2 w) 2 := continuousAt_const
  have hBc : ContinuousAt (fun _ : ℝ => localLq q w) 2 := continuousAt_const
  change ContinuousAt (fun alpha : ℝ => massL2 w ^ massExponent (nearParameters N p q alpha) *
    localLq q w ^ localExponent (nearParameters N p q alpha)) 2
  exact (hAc.rpow ha (Or.inl hA.ne')).mul (hBc.rpow hb (Or.inl hB.ne'))

private theorem original_ground_energy_tendsto {N : ℕ} {p q : ℝ}
    (hN : 3 ≤ N) (hpLower : 1+2/(N : ℝ) < p) (hpUpper : p < 2)
    (hq : 2*(N : ℝ)*p/((N : ℝ)+2) < q)
    {alpha : ℕ → ℝ} {u : ℕ → Profile N} {v : Profile N}
    (halpha : Tendsto alpha atTop (𝓝 (2 : ℝ)))
    (hu : ∀ n, IsGroundState (nearParameters N p q (alpha n)) (u n))
    (hA : massL2 v = commonMass N p q 2)
    (hB : localLq q v = commonLocal N p q 2)
    (hD : interaction (nearParameters N p q 2) v = commonInteraction N p q 2) :
    Tendsto (fun n => energy (nearParameters N p q (alpha n)) (u n))
      atTop (𝓝 (energy (nearParameters N p q 2) v)) := by
  obtain ⟨hAc, hBc, hDc⟩ := common_moments_continuousAt_two hN hpLower hpUpper hq
  have hAt : Tendsto (fun n => commonMass N p q (alpha n))
      atTop (𝓝 (commonMass N p q 2)) := hAc.tendsto.comp halpha
  have hBt : Tendsto (fun n => commonLocal N p q (alpha n))
      atTop (𝓝 (commonLocal N p q 2)) := hBc.tendsto.comp halpha
  have hDt : Tendsto (fun n => commonInteraction N p q (alpha n))
      atTop (𝓝 (commonInteraction N p q 2)) := hDc.tendsto.comp halpha
  have hEt : Tendsto (fun n => commonMass N p q (alpha n)/2 +
      commonLocal N p q (alpha n)/q - commonInteraction N p q (alpha n)/(2*p))
      atTop (𝓝 (commonMass N p q 2/2 + commonLocal N p q 2/q -
        commonInteraction N p q 2/(2*p))) :=
    ((hAt.div_const 2).add (hBt.div_const q)).sub (hDt.div_const (2*p))
  have hE (n : ℕ) : energy (nearParameters N p q (alpha n)) (u n) =
      commonMass N p q (alpha n)/2 + commonLocal N p q (alpha n)/q -
        commonInteraction N p q (alpha n)/(2*p) := by
    obtain ⟨hnA, hnB, hnD⟩ := ground_moments_eq_common (hu n)
    change massL2 (u n)/2 + localLq q (u n)/q -
      interaction (nearParameters N p q (alpha n)) (u n)/(2*p) = _
    rw [hnA, hnB, hnD]
  have hE2 : energy (nearParameters N p q 2) v =
      commonMass N p q 2/2 + commonLocal N p q 2/q - commonInteraction N p q 2/(2*p) := by
    change massL2 v/2 + localLq q v/q - interaction (nearParameters N p q 2) v/(2*p) = _
    rw [hA, hB, hD]
  simpa only [hE2] using
    hEt.congr' (Eventually.of_forall fun n => (hE n).symm)

/-- Every real original admissible competitor is included, with zero a.e.
handled separately and nonzero profiles reduced to the paid normalized class. -/
theorem admissible_interaction_continuousAt_two {N : ℕ} {p q : ℝ}
    (hN : 3 ≤ N) (hpLower : 1+2/(N : ℝ) < p) (hpUpper : p < 2)
    (hq : 2*(N : ℝ)*p/((N : ℝ)+2) < q)
    {w : Profile N} (hw : AdmissibleFunction (nearParameters N p q 2) w) :
    ContinuousAt (fun alpha : ℝ => interaction (nearParameters N p q alpha) w) 2 := by
  have hp2 := newton_admissible hN hpLower hq
  by_cases hnz : NonzeroAE w
  · let U : Profile N := normalizedProfile (nearParameters N p q 2) w
    have hUad : AdmissibleFunction (nearParameters N p q 2) U :=
      normalizedProfile_admissible hp2 hw hnz
    have hU2 : massL2 U = 1 := normalizedProfile_massL2 hp2 hw hnz
    have hUq : localLq q U = 1 := normalizedProfile_localLq hp2 hw hnz
    obtain ⟨epsilon, L, hepsilon, hL, hadm, hbound⟩ :=
      NearNewtonInteraction.exists_normalized_interaction_lipschitz_window hN hpLower hpUpper hq
    have htwo : |(2 : ℝ)-2| < epsilon := by
      simpa only [sub_self, abs_zero] using hepsilon
    have hnear : ∀ᶠ alpha : ℝ in 𝓝 2, |alpha-2| < epsilon := by
      have hball : ∀ᶠ alpha : ℝ in 𝓝 2, alpha ∈ Metric.ball 2 epsilon :=
        Metric.ball_mem_nhds (2 : ℝ) hepsilon
      exact hball.mono fun alpha halpha => by
        simpa only [Metric.mem_ball, Real.dist_eq] using halpha
    have hUcont : ContinuousAt (fun alpha : ℝ =>
        interaction (nearParameters N p q alpha) U) 2 := by
      change Tendsto (fun alpha : ℝ => interaction (nearParameters N p q alpha) U)
        (𝓝 2) (𝓝 (interaction (nearParameters N p q 2) U))
      apply tendsto_iff_norm_sub_tendsto_zero.mpr
      have hestimate : ∀ᶠ alpha : ℝ in 𝓝 2,
          |interaction (nearParameters N p q alpha) U - interaction (nearParameters N p q 2) U| ≤
            L*|alpha-2| :=
        hnear.mono fun alpha halpha => hbound alpha 2 halpha htwo U hUad hU2 hUq
      have hmajor : Tendsto (fun alpha : ℝ => L*|alpha-2|) (𝓝 2) (𝓝 (0 : ℝ)) := by
        simpa only [id_eq, sub_self, abs_zero, mul_zero] using
          ((tendsto_id : Tendsto (fun alpha : ℝ => alpha) (𝓝 2) (𝓝 (2 : ℝ))).sub
            (tendsto_const_nhds : Tendsto (fun _ : ℝ => (2 : ℝ)) (𝓝 2) (𝓝 2))).abs.const_mul L
      have habs := squeeze_zero' (Eventually.of_forall fun alpha => abs_nonneg _) hestimate hmajor
      simpa only [Real.norm_eq_abs] using habs
    have hprod := momentProduct_continuousAt_two hN hpLower hq hw hnz
    apply (hUcont.mul hprod).congr
    filter_upwards [hnear] with alpha halpha
    have hwalpha : AdmissibleFunction (nearParameters N p q alpha) w := hw
    have hUalpha : normalizedProfile (nearParameters N p q alpha) w = U := rfl
    have hQ : interaction (nearParameters N p q alpha) U =
        interaction (nearParameters N p q alpha) w / momentProduct (nearParameters N p q alpha) w := by
      simpa only [hUalpha, quotient] using
        normalizedProfile_interaction_eq_quotient (hadm alpha halpha) hwalpha hnz
    have hMP := momentProduct_pos hwalpha (hadm alpha halpha).q_pos hnz
    exact ((div_eq_iff hMP.ne').mp hQ.symm).symm
  · have hz : w =ᵐ[lebesgue N] 0 := by simpa only [NonzeroAE, not_not] using hnz
    have hzero (alpha : ℝ) : interaction (nearParameters N p q alpha) w = 0 :=
      P2Mass.interaction_eq_zero_of_ae_zero hp2.p_pos hz
    exact (continuousAt_const : ContinuousAt (fun _ : ℝ => (0 : ℝ)) 2).congr
      (Eventually.of_forall fun alpha => (hzero alpha).symm)

private theorem restored_energy_continuousAt_two {N : ℕ} {p q : ℝ}
    (hN : 3 ≤ N) (hpLower : 1+2/(N : ℝ) < p) (hpUpper : p < 2)
    (hq : 2*(N : ℝ)*p/((N : ℝ)+2) < q)
    {w : Profile N} (hw : AdmissibleFunction (nearParameters N p q 2) w)
    (hnz : NonzeroAE w) :
    ContinuousAt (fun alpha : ℝ => Restoration.restoredEnergy (N : ℝ) alpha p
      (localEnergy (nearParameters N p q alpha) w)
      (interaction (nearParameters N p q alpha) w)) 2 := by
  have hp2 := newton_admissible hN hpLower hq
  let C : ℝ := localEnergy (nearParameters N p q 2) w
  have hC : 0 < C := hw.localEnergy_pos hp2 hnz
  have hD : 0 < interaction (nearParameters N p q 2) w := hw.interaction_pos hp2 hnz
  have hN0 : 0 < (N : ℝ) := by exact_mod_cast hp2.N_pos
  have hNp : (N : ℝ)+2 ≠ 0 := hp2.N_add_alpha_pos.ne'
  have hDc := admissible_interaction_continuousAt_two hN hpLower hpUpper hq hw
  have hden : ContinuousAt (fun alpha : ℝ =>
      ((N : ℝ)+alpha)*interaction (nearParameters N p q alpha) w) 2 :=
    (continuousAt_const.add continuousAt_id).mul hDc
  have hratio : ContinuousAt (fun alpha : ℝ =>
      Restoration.restoringRatio (N : ℝ) alpha p C (interaction (nearParameters N p q alpha) w)) 2 := by
    change ContinuousAt (fun alpha : ℝ =>
      2*p*(N : ℝ)*C/(((N : ℝ)+alpha)*interaction (nearParameters N p q alpha) w)) 2
    exact continuousAt_const.div hden (mul_ne_zero hNp hD.ne')
  have hratioPos : 0 < Restoration.restoringRatio (N : ℝ) 2 p C
      (interaction (nearParameters N p q 2) w) :=
    Restoration.restoringRatio_pos hN0 (by norm_num) hp2.p_pos hC hD
  have hexponent : ContinuousAt (fun alpha : ℝ => (N : ℝ)/alpha) 2 :=
    continuousAt_const.div continuousAt_id (by norm_num)
  have hfront : ContinuousAt (fun alpha : ℝ => alpha/((N : ℝ)+alpha)*C) 2 :=
    (continuousAt_id.div (continuousAt_const.add continuousAt_id) hNp).mul continuousAt_const
  change ContinuousAt (fun alpha : ℝ => alpha/((N : ℝ)+alpha)*C *
    Restoration.restoringRatio (N : ℝ) alpha p C (interaction (nearParameters N p q alpha) w) ^
      ((N : ℝ)/alpha)) 2
  exact hfront.mul (hratio.rpow hexponent (Or.inl hratioPos.ne'))

/-- The limit is an actual original ground state, minimizing over every
full-real Newton own-P competitor by the original restored inequalities. -/
theorem original_ground_newton_limit_isGroundState {N : ℕ} {p q : ℝ}
    (hN : 3 ≤ N) (hpLower : 1+2/(N : ℝ) < p) (hpUpper : p < 2)
    (hq : 2*(N : ℝ)*p/((N : ℝ)+2) < q)
    {alpha : ℕ → ℝ} {u : ℕ → Profile N} {v : Profile N}
    (halpha : Tendsto alpha atTop (𝓝 (2 : ℝ)))
    (hu : ∀ n, IsGroundState (nearParameters N p q (alpha n)) (u n))
    (hv : IsSolution (nearParameters N p q 2) v)
    (hA : massL2 v = commonMass N p q 2)
    (hB : localLq q v = commonLocal N p q 2)
    (hD : interaction (nearParameters N p q 2) v = commonInteraction N p q 2) :
    IsGroundState (nearParameters N p q 2) v := by
  have hp2 := newton_admissible hN hpLower hq
  obtain ⟨hAc, hBc, hDc⟩ := common_moments_continuousAt_two hN hpLower hpUpper hq
  have hAt : Tendsto (fun n => commonMass N p q (alpha n))
      atTop (𝓝 (commonMass N p q 2)) := hAc.tendsto.comp halpha
  have hBt : Tendsto (fun n => commonLocal N p q (alpha n))
      atTop (𝓝 (commonLocal N p q 2)) := hBc.tendsto.comp halpha
  have hDt : Tendsto (fun n => commonInteraction N p q (alpha n))
      atTop (𝓝 (commonInteraction N p q 2)) := hDc.tendsto.comp halpha
  have hNt : Tendsto (fun _ : ℕ => (N : ℝ)) atTop (𝓝 (N : ℝ)) := tendsto_const_nhds
  have hPt : Tendsto (fun n => (N : ℝ)*commonMass N p q (alpha n)/2 +
      (N : ℝ)*commonLocal N p q (alpha n)/q -
        ((N : ℝ)+alpha n)*commonInteraction N p q (alpha n)/(2*p)) atTop
      (𝓝 ((N : ℝ)*commonMass N p q 2/2 + (N : ℝ)*commonLocal N p q 2/q -
        ((N : ℝ)+2)*commonInteraction N p q 2/(2*p))) :=
    (((hAt.const_mul (N : ℝ)).div_const 2).add
      ((hBt.const_mul (N : ℝ)).div_const q)).sub
        (((hNt.add halpha).mul hDt).div_const (2*p))
  have hP (n : ℕ) : pohozaev (nearParameters N p q (alpha n)) (u n) =
      (N : ℝ)*commonMass N p q (alpha n)/2 + (N : ℝ)*commonLocal N p q (alpha n)/q -
        ((N : ℝ)+alpha n)*commonInteraction N p q (alpha n)/(2*p) := by
    obtain ⟨hnA, hnB, hnD⟩ := ground_moments_eq_common (hu n)
    change (N : ℝ)*massL2 (u n)/2 + (N : ℝ)*localLq q (u n)/q -
      ((N : ℝ)+alpha n)*interaction (nearParameters N p q (alpha n)) (u n)/(2*p) = _
    rw [hnA, hnB, hnD]
  have hPactual : Tendsto (fun n => pohozaev (nearParameters N p q (alpha n)) (u n))
      atTop (𝓝 (pohozaev (nearParameters N p q 2) v)) := by
    have hP2 : pohozaev (nearParameters N p q 2) v =
        (N : ℝ)*commonMass N p q 2/2 + (N : ℝ)*commonLocal N p q 2/q -
          ((N : ℝ)+2)*commonInteraction N p q 2/(2*p) := by
      change (N : ℝ)*massL2 v/2 + (N : ℝ)*localLq q v/q -
        ((N : ℝ)+2)*interaction (nearParameters N p q 2) v/(2*p) = _
      rw [hA, hB, hD]
    simpa only [hP2] using
      hPt.congr' (Eventually.of_forall fun n => (hP n).symm)
  have hPzero : Tendsto (fun n => pohozaev (nearParameters N p q (alpha n)) (u n))
      atTop (𝓝 (0 : ℝ)) :=
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0)).congr'
      (Eventually.of_forall fun n => (hu n).isPohozaevCompetitor.2.2.symm)
  have hvP : pohozaev (nearParameters N p q 2) v = 0 :=
    tendsto_nhds_unique hPactual hPzero
  refine ⟨hp2, hv, ⟨hv.1, hv.2.2.1, hvP⟩, ?_⟩
  intro w hw
  have hEt := original_ground_energy_tendsto hN hpLower hpUpper hq halpha hu hA hB hD
  have hRestore : Tendsto (fun n => Restoration.restoredEnergy (N : ℝ) (alpha n) p
      (localEnergy (nearParameters N p q (alpha n)) w)
      (interaction (nearParameters N p q (alpha n)) w)) atTop
      (𝓝 (energy (nearParameters N p q 2) w)) := by
    have ht := (restored_energy_continuousAt_two hN hpLower hpUpper hq hw.1 hw.2.1).tendsto.comp halpha
    change Tendsto (fun n => Restoration.restoredEnergy (N : ℝ) (alpha n) p
      (localEnergy (nearParameters N p q (alpha n)) w)
      (interaction (nearParameters N p q (alpha n)) w)) atTop
      (𝓝 (Restoration.restoredEnergy (N : ℝ) 2 p
        (localEnergy (nearParameters N p q 2) w) (interaction (nearParameters N p q 2) w))) at ht
    have hcost : Restoration.restoredEnergy (N : ℝ) 2 p
        (localEnergy (nearParameters N p q 2) w) (interaction (nearParameters N p q 2) w) =
          energy (nearParameters N p q 2) w := hw.restoredEnergy_eq_energy hp2
    exact hcost ▸ ht
  apply le_of_tendsto_of_tendsto hEt hRestore
  exact Eventually.of_forall fun n => (hu n).le_restored_energy
    (show AdmissibleFunction (nearParameters N p q (alpha n)) w from hw.1) hw.2.1

/-- One arbitrary original-ground subsequence supplies a genuine Newton
ground limit and all weaker weighted-potential limits before choosing a weight. -/
theorem original_ground_newton_limit_subsequence {N : ℕ} {p q : ℝ}
    (hN : 3 ≤ N) (hpLower : 1+2/(N : ℝ) < p) (hpUpper : p < 2)
    (hq : 2*(N : ℝ)*p/((N : ℝ)+2) < q)
    {alpha : ℕ → ℝ} {u : ℕ → Profile N}
    (halpha : Tendsto alpha atTop (𝓝 (2 : ℝ)))
    (hu : ∀ n, IsGroundState (nearParameters N p q (alpha n)) (u n))
    (w : ∀ n, WeakRadialWitness (u n)) :
    ∃ sigma : ℕ → ℕ, StrictMono sigma ∧ ∃ v : Profile N,
      ∃ wv : WeakRadialWitness v,
        IsGroundState (nearParameters N p q 2) v ∧
        ∀ s : ℝ, 0 ≤ s → s < (N : ℝ)-2 →
          NearNewtonSpace.PhysicalClass s (potential (nearParameters N p q 2) v) ∧
          ∀ eta > 0, ∀ᶠ n in atTop, ∀ x : Space N,
            NearNewtonSpace.weight s x *
              |potential (nearParameters N p q (alpha (sigma n))) (u (sigma n)) x -
                potential (nearParameters N p q 2) v x| < eta := by
  obtain ⟨sigma, hsigma, v, wv, hv, hpoint, hA, hB, hD, h2, hqerr,
      hLp2, hLpq, hrhoInt, hL1, hUni, hTail, hWeighted⟩ :=
    NearNewtonPotentialConvergence.original_ground_potential_convergence_subsequence
      hN hpLower hpUpper hq halpha hu w
  have hvGround := original_ground_newton_limit_isGroundState hN hpLower hpUpper hq
    (halpha.comp hsigma.tendsto_atTop) (fun n => hu (sigma n)) hv hA hB hD
  exact ⟨sigma, hsigma, v, wv, hvGround, hWeighted⟩

end TfcTf000.NearNewtonLimitGround
end S01
