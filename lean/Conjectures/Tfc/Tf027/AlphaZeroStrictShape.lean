import Conjectures.Tfc.Tf027.AlphaZeroBallDifference
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Tactic.Ring

-- Ported from the official TFC Apache-2.0 4.32.1 reference archive
-- (commit 243c7a8980cd5688cb28803d8a461ec88d290945) to the 4.36.0 toolchain.

/-!
# Original strict alpha-zero shape convergence for the whole family

F040 / TF027, strict shape-proof Section 2, fixed N>=1, p>1 and q>2p.
Every limit input below is paid from the original full-real own-P ground
class in the preceding modules. The genuine radial threshold and volume
limits combine through an actual Lr triangle bound. The final arbitrary-
original-family consumer pays radial centering with the already-proved
original symmetry theorem; no radiality, compactness, selected ground
branch, fixed original mass, convergence or state existence is assumed.
The two literal integral errors tending to zero are precisely strong L2
and Lq convergence. At the critical face q=2p no conclusion is asserted.
-/

noncomputable section
open MeasureTheory Filter
open scoped Topology ENNReal

namespace TfcTf000.AlphaZero
open RadialBoundary OriginalSymmetry

private theorem absPow_integrable_of_memLp {N : ℕ} {r : ℝ} (hr : 0 < r)
    {f : Profile N} (hf : MemLp f (ENNReal.ofReal r) (lebesgue N)) :
    Integrable (absPow r f) (lebesgue N) := by
  change Integrable (fun x : Space N => |f x| ^ r) (lebesgue N)
  simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal hr.le] using
    hf.integrable_norm_rpow (ENNReal.ofReal_ne_zero_iff.mpr hr) ENNReal.ofReal_ne_top

/-- The actual infinite-space triangle cost is derived from convex powers
and original Lr integrability, rather than inserted as a target estimate. -/
theorem localLq_add_bound {N : ℕ} {r : ℝ} (hr : 1 ≤ r)
    {f g : Profile N} (hf : MemLp f (ENNReal.ofReal r) (lebesgue N))
    (hg : MemLp g (ENNReal.ofReal r) (lebesgue N)) :
    localLq r (f + g) ≤ (2 : ℝ) ^ (r - 1) * (localLq r f + localLq r g) := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hIf := absPow_integrable_of_memLp hr0 hf
  have hIg := absPow_integrable_of_memLp hr0 hg
  have hIsum := absPow_integrable_of_memLp hr0 (hf.add hg)
  have hmajor : Integrable (fun x => (2 : ℝ) ^ (r - 1) * (absPow r f x + absPow r g x))
      (lebesgue N) :=
    ((hIf.add hIg).const_mul ((2 : ℝ) ^ (r - 1))).congr (Eventually.of_forall fun x => rfl)
  have hbound : ∀ᵐ x ∂lebesgue N,
      absPow r (f + g) x ≤ (2 : ℝ) ^ (r - 1) * (absPow r f x + absPow r g x) := by
    exact Eventually.of_forall fun x => by
      have hnn := NNReal.rpow_add_le_mul_rpow_add_rpow
        (⟨|f x|, abs_nonneg _⟩ : NNReal) (⟨|g x|, abs_nonneg _⟩ : NNReal) hr
      have hreal : (|f x| + |g x|) ^ r ≤
          (2 : ℝ) ^ (r - 1) * (|f x| ^ r + |g x| ^ r) := by exact_mod_cast hnn
      have habs : |f x + g x| ≤ |f x| + |g x| := by
        simpa only [Real.norm_eq_abs] using norm_add_le (f x) (g x)
      exact (Real.rpow_le_rpow (abs_nonneg (f x + g x)) habs hr0.le).trans hreal
  have hle := integral_mono_ae hIsum hmajor hbound
  rw [integral_const_mul, integral_add hIf hIg] at hle
  exact hle

private theorem to_ball_tendsto_from_phase {ι : Type*} {l : Filter ι}
    {N : ℕ} {r : ℝ} (hr : 1 ≤ r) {w : ι → Profile N}
    (hw : ∀ᶠ i in l, MemLp (w i) (ENNReal.ofReal r) (lebesgue N))
    (hE : Tendsto (fun i => localLq r (w i - phaseProfile (w i))) l (𝓝 (0 : ℝ)))
    (hP : Tendsto (fun i => localLq r (phaseProfile (w i) - ballTrial N)) l (𝓝 (0 : ℝ))) :
    Tendsto (fun i => localLq r (w i - ballTrial N)) l (𝓝 (0 : ℝ)) := by
  have hupper : Tendsto (fun i => (2 : ℝ) ^ (r - 1) *
      (localLq r (w i - phaseProfile (w i)) + localLq r (phaseProfile (w i) - ballTrial N)))
      l (𝓝 (0 : ℝ)) := by
    simpa only [add_zero, mul_zero] using (hE.add hP).const_mul ((2 : ℝ) ^ (r - 1))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (Eventually.of_forall fun _ => localLq_nonneg r _) ?_
  filter_upwards [hw] with i hi
  have hphase := phaseProfile_memLp hi
  have hbound := localLq_add_bound hr (hi.sub hphase)
    (hphase.sub (ballTrial_memLp N (ENNReal.ofReal r)))
  have hdecomp : (w i - phaseProfile (w i)) + (phaseProfile (w i) - ballTrial N) = w i - ballTrial N := by
    funext x
    change (w i x - phaseProfile (w i) x) + (phaseProfile (w i) x - ballTrial N x) = w i x - ballTrial N x
    ring
  rw [hdecomp] at hbound
  exact hbound

/-- Actual centered original-family strong Lq convergence, with only its
paid weak radial representation. No desired profile limit is a hypothesis. -/
theorem ground_normalized_ball_localLq_tendsto {ι : Type*} {l : Filter ι}
    {N : ℕ} (hN : 1 ≤ N) {p q : ℝ} (hp : 1 < p) (hq : 2 * p < q)
    {alpha : ι → ℝ} {u : ι → Profile N}
    (ha : Tendsto alpha l (𝓝 (0 : ℝ))) (hpos : ∀ᶠ i in l, 0 < alpha i)
    (hu : ∀ᶠ i in l, IsGroundState (zeroParameters N p q (alpha i)) (u i))
    (hw : ∀ᶠ i in l, Nonempty (WeakRadialWitness (u i))) :
    Tendsto (fun i => localLq q
      ((fun x : Space N => normalizedProfile (zeroParameters N p q (alpha i)) (u i) x) - ballTrial N)) l (𝓝 (0 : ℝ)) := by
  have hq1 : 1 ≤ q := by linarith
  apply to_ball_tendsto_from_phase hq1
  · filter_upwards [hu] with i hui
    exact (normalizedProfile_admissible hui.isAdmissible
      hui.isPohozaevCompetitor.1 hui.isPohozaevCompetitor.2.1).2
  · exact ground_normalized_phase_localLq_tendsto hN hp hq ha hpos hu
  · exact ground_phase_ball_localLq_tendsto hN hp hq ha hpos hu hw (by linarith : 0 < q)

/-- Actual centered original-family strong L2 convergence. -/
theorem ground_normalized_ball_massL2_tendsto {ι : Type*} {l : Filter ι}
    {N : ℕ} (hN : 1 ≤ N) {p q : ℝ} (hp : 1 < p) (hq : 2 * p < q)
    {alpha : ι → ℝ} {u : ι → Profile N}
    (ha : Tendsto alpha l (𝓝 (0 : ℝ))) (hpos : ∀ᶠ i in l, 0 < alpha i)
    (hu : ∀ᶠ i in l, IsGroundState (zeroParameters N p q (alpha i)) (u i))
    (hw : ∀ᶠ i in l, Nonempty (WeakRadialWitness (u i))) :
    Tendsto (fun i => massL2
      ((fun x : Space N => normalizedProfile (zeroParameters N p q (alpha i)) (u i) x) - ballTrial N)) l (𝓝 (0 : ℝ)) := by
  have hW : ∀ᶠ i in l, MemLp
      ((fun x : Space N => normalizedProfile (zeroParameters N p q (alpha i)) (u i) x)) (ENNReal.ofReal (2 : ℝ)) (lebesgue N) := by
    filter_upwards [hu] with i hui
    have hraw := (normalizedProfile_admissible hui.isAdmissible
      hui.isPohozaevCompetitor.1 hui.isPohozaevCompetitor.2.1).1
    have hrawN : MemLp
        (fun x : Space N => normalizedProfile (zeroParameters N p q (alpha i)) (u i) x)
        2 (lebesgue N) := by
      exact Eq.mp (by rfl) hraw
    simpa only [ENNReal.ofReal_ofNat] using hrawN
  have hE : Tendsto (fun i => localLq (2 : ℝ)
      ((fun x : Space N => normalizedProfile (zeroParameters N p q (alpha i)) (u i) x) -
        phaseProfile ((fun x : Space N => normalizedProfile (zeroParameters N p q (alpha i)) (u i) x)))) l (𝓝 (0 : ℝ)) := by
    have hraw := ground_normalized_phase_massL2_tendsto hN hp hq ha hpos hu
    have hmassN : Tendsto (fun i => massL2 (N := N)
        ((fun x : Space N => normalizedProfile (zeroParameters N p q (alpha i)) (u i) x) -
          phaseProfile (N := N)
            (fun x : Space N => normalizedProfile (zeroParameters N p q (alpha i)) (u i) x)))
        l (𝓝 (0 : ℝ)) := by
      apply hraw.congr'
      exact Eventually.of_forall fun i => by rfl
    simpa only [localLq, absPow, Real.rpow_two, massL2] using hmassN
  have hP := ground_phase_ball_localLq_tendsto hN hp hq ha hpos hu hw (by norm_num : (0 : ℝ) < 2)
  simpa only [localLq, absPow, Real.rpow_two, massL2] using
    to_ball_tendsto_from_phase (by norm_num : (1 : ℝ) ≤ 2) hW hE hP

/-- Whole-family, fixed-parameter strict convergence. This is the actual
source centered result; no subsequence or assumed compactness appears. -/
theorem ground_normalized_ball_tendsto {ι : Type*} {l : Filter ι}
    {N : ℕ} (hN : 1 ≤ N) {p q : ℝ} (hp : 1 < p) (hq : 2 * p < q)
    {alpha : ι → ℝ} {u : ι → Profile N}
    (ha : Tendsto alpha l (𝓝 (0 : ℝ))) (hpos : ∀ᶠ i in l, 0 < alpha i)
    (hu : ∀ᶠ i in l, IsGroundState (zeroParameters N p q (alpha i)) (u i))
    (hw : ∀ᶠ i in l, Nonempty (WeakRadialWitness (u i))) :
    Tendsto (fun i => massL2 ((fun x : Space N => normalizedProfile (zeroParameters N p q (alpha i)) (u i) x) - ballTrial N))
      l (𝓝 (0 : ℝ)) ∧
    Tendsto (fun i => localLq q ((fun x : Space N => normalizedProfile (zeroParameters N p q (alpha i)) (u i) x) - ballTrial N))
      l (𝓝 (0 : ℝ)) :=
  ⟨ground_normalized_ball_massL2_tendsto hN hp hq ha hpos hu hw,
    ground_normalized_ball_localLq_tendsto hN hp hq ha hpos hu hw⟩

/-- The final original consumer derives centering for EVERY supplied
original family. Translation alone precedes the endpoint gauge; neither
symmetry nor original fixed mass nor branch selection is a premise. -/
theorem every_original_ground_family_strict_ball_limit {ι : Type*} {l : Filter ι}
    {N : ℕ} (hN : 1 ≤ N) {p q : ℝ} (hp : 1 < p) (hq : 2 * p < q)
    {alpha : ι → ℝ} {u : ι → Profile N}
    (ha : Tendsto alpha l (𝓝 (0 : ℝ)))
    (hu : ∀ i, IsGroundState (zeroParameters N p q (alpha i)) (u i)) :
    ∃ v : ι → Profile N,
      (∀ i, IsGroundState (zeroParameters N p q (alpha i)) (v i) ∧
        TranslationEquivalent (u i) (v i) ∧ Nonempty (WeakRadialWitness (v i))) ∧
      Tendsto (fun i => massL2 ((fun x : Space N => normalizedProfile (zeroParameters N p q (alpha i)) (v i) x) - ballTrial N))
        l (𝓝 (0 : ℝ)) ∧
      Tendsto (fun i => localLq q ((fun x : Space N => normalizedProfile (zeroParameters N p q (alpha i)) (v i) x) - ballTrial N))
        l (𝓝 (0 : ℝ)) := by
  classical
  have hchoice : ∀ i, ∃ v : Profile N,
      IsGroundState (zeroParameters N p q (alpha i)) v ∧ TranslationEquivalent (u i) v ∧
        Nonempty (WeakRadialWitness v) := fun i => original_ground_has_translated_weakRadialWitness (hu i)
  choose v hv ht hw using hchoice
  have hpos : ∀ᶠ i in l, 0 < alpha i := Eventually.of_forall fun i => (hu i).isAdmissible.alpha_pos
  have hlimit := ground_normalized_ball_tendsto hN hp hq ha hpos
    (Eventually.of_forall hv) (Eventually.of_forall hw)
  exact ⟨v, (fun i => ⟨hv i, ht i, hw i⟩), hlimit⟩

end TfcTf000.AlphaZero
