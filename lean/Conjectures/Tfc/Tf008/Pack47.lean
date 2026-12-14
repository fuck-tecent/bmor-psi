import Conjectures.Tfc.Tf004.OriginalInverse
import Mathlib.Tactic
import Conjectures.Tfc.Tf008.Pack39
import Conjectures.Tfc.Tf008.Pack42
import Conjectures.Tfc.Tf008.Pack46

-- Ported from the official TFC Apache-2.0 4.32.1 reference archive
-- (commit 243c7a8980cd5688cb28803d8a461ec88d290945) to the 4.36.0 toolchain.

noncomputable section

section S01
/-!
# Every original centered ground enters the paid Newton branch

F043 / TF008, original all-ground Section9 and the weighted-map composite.
The actual original limit-ground theorem and frozen Newton uniqueness pay
uniform capture by contradiction. The actual potential is then represented
in the same weighted space and satisfies the paid signed Gamma map. The
local branch compares every nearby original pair at the fixed coefficients.
No existence, capture, fixed-point, norm bound or inverse premise is added.
-/

open MeasureTheory Set Filter
open scoped Topology ENNReal BoundedContinuousFunction
namespace TfcTf000.NearNewtonCapture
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

private theorem capture_sequence_contradiction {N : ℕ} {p q : ℝ}
    (hN : 3 ≤ N) (hpLower : 1+2/(N : ℝ) < p) (hpUpper : p < 2)
    (hq : 2*(N : ℝ)*p/((N : ℝ)+2) < q)
    {v : Profile N} (hv : IsGroundState (nearParameters N p q 2) v)
    (wv : WeakRadialWitness v) {s : ℝ} (hs : 0 ≤ s) (hsN : s < (N : ℝ)-2)
    {alpha : ℕ → ℝ} {u : ℕ → Profile N}
    (halpha : Tendsto alpha atTop (𝓝 (2 : ℝ)))
    (hu : ∀ n, IsGroundState (nearParameters N p q (alpha n)) (u n))
    (w : ∀ n, WeakRadialWitness (u n)) {eta : ℝ} (heta : 0 < eta)
    (x : ℕ → Space N)
    (hbad : ∀ n, eta ≤ weight s (x n) *
      |potential (nearParameters N p q (alpha n)) (u n) (x n)-
        potential (nearParameters N p q 2) v (x n)|) : False := by
  obtain ⟨sigma, hsigma, v0, w0, hv0, hweighted⟩ :=
    NearNewtonLimitGround.original_ground_newton_limit_subsequence
      hN hpLower hpUpper hq halpha hu w
  have heq : v0 =ᵐ[lebesgue N] v :=
    @NewtonUniqueness.ground_eq_ae_weakRadial (nearParameters N p q 2)
      v0 v hv0 hv hN rfl w0 wv
  have hpot : potential (nearParameters N p q 2) v0 =
      potential (nearParameters N p q 2) v := by
    funext y
    exact @potential_congr_ae (nearParameters N p q 2) v0 v heq y
  have hlimit : ∀ᶠ n in atTop, ∀ y : Space N,
      weight s y * |potential (nearParameters N p q (alpha (sigma n))) (u (sigma n)) y-
        potential (nearParameters N p q 2) v0 y| < eta := (hweighted s hs hsN).2 eta heta
  obtain ⟨n, hn⟩ := hlimit.exists
  have hless : weight s (x (sigma n)) *
      |potential (nearParameters N p q (alpha (sigma n))) (u (sigma n)) (x (sigma n))-
        potential (nearParameters N p q 2) v (x (sigma n))| < eta := by
    rw [← hpot]
    exact hn (x (sigma n))
  exact (not_lt_of_ge (hbad (sigma n))) hless

/-- One alpha window captures EVERY original centered ground, after choosing
only the source parameters, the fixed Newton ground and the requested weight. -/
theorem original_ground_newton_capture {N : ℕ} {p q : ℝ}
    (hN : 3 ≤ N) (hpLower : 1+2/(N : ℝ) < p) (hpUpper : p < 2)
    (hq : 2*(N : ℝ)*p/((N : ℝ)+2) < q)
    {v : Profile N} (hv : IsGroundState (nearParameters N p q 2) v)
    (wv : WeakRadialWitness v) {s : ℝ} (hs : 0 ≤ s) (hsN : s < (N : ℝ)-2) :
    ∀ eta > 0, ∃ epsilon > 0,
      ∀ alpha : ℝ, |alpha-2| < epsilon →
      ∀ u : Profile N, IsGroundState (nearParameters N p q alpha) u →
      ∀ w : WeakRadialWitness u, ∀ x : Space N,
        weight s x * |potential (nearParameters N p q alpha) u x -
          potential (nearParameters N p q 2) v x| < eta := by
  classical
  intro eta heta
  by_contra hExists
  push_neg at hExists
  have hcounter : ∀ n : ℕ, ∃ alpha : ℝ,
      |alpha-2| < ((1 : ℝ)/2)^n ∧ ∃ u : Profile N,
        IsGroundState (nearParameters N p q alpha) u ∧
        ∃ w : WeakRadialWitness u, ∃ x : Space N,
          eta ≤ weight s x * |potential (nearParameters N p q alpha) u x-
            potential (nearParameters N p q 2) v x| := by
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
  exact capture_sequence_contradiction hN hpLower hpUpper hq hv wv hs hsN
    halpha hu w heta x hbad

private theorem parameter_fixedPoint_of_original_ground {N : ℕ} {p q : ℝ}
    (hp2 : (nearParameters N p q 2).IsAdmissible) (hpUpper : p < 2)
    (s : ℝ) (hs : 0 ≤ s) {a c e b : ℝ}
    (ha : 0 < a) (hac : a < c) (heb : e < b) (hbN : b < (N : ℝ))
    (hd : (N : ℝ) < NewtonSourceAsymptotics.sourceDensityExponent
      (nearParameters N p q 2) * s) (hsb : s+b ≤ (N : ℝ))
    (alpha : Icc c e) {u : Profile N}
    (hu : IsGroundState (nearParameters N p q alpha.1) u)
    (w : WeakRadialWitness u) (V : WeightedRadial N s)
    (hV : physical s V = potential (nearParameters N p q alpha.1) u) :
    NearNewtonNonlinearMap.parameterNonlinearMap hp2 hpUpper s hs
      ha hac heb hbN hd hsb alpha V = V := by
  have hpalpha : (nearParameters N p q alpha.1).IsAdmissible := hu.isAdmissible
  have hsa : s+alpha.1 ≤ (N : ℝ) :=
    (add_le_add (le_refl s) (alpha.property.2.trans heb.le)).trans hsb
  have hda : (N : ℝ) < NewtonSourceAsymptotics.sourceDensityExponent
      (nearParameters N p q alpha.1) * s := hd
  have hactual : NearNewtonNonlinearMap.nonlinearMap hpalpha hpUpper s hs
      hpalpha.alpha_pos hpalpha.alpha_lt_N hda hsa V = V :=
    NearNewtonAnchor.ground_potential_isFixedPoint hu w hpUpper s hs hda hsa V hV
  have hphys := NearNewtonNonlinearMap.physical_nonlinearMap
    (params := nearParameters N p q alpha.1)
    hpalpha hpUpper s hs hpalpha.alpha_pos hpalpha.alpha_lt_N hda hsa V
  have hphysical : SmallSetInteraction.densityPotential N alpha.1
      (fun x => NearNewtonScalar.signedReaction (nearParameters N p q alpha.1) (physical s V x)) =
      physical s V := by
    have h := congrArg (physical s) hactual
    rw [hphys] at h
    exact h
  have hreaction : NearNewtonScalar.signedReaction (nearParameters N p q alpha.1) =
      NearNewtonScalar.signedReaction (nearParameters N p q 2) := by
    unfold NearNewtonScalar.signedReaction NewtonReaction.sourceReaction
    rfl
  apply physical_injective s
  change physical s (NearNewtonNonlinearMap.nonlinearMap
    (params := nearParameters N p q 2) hp2 hpUpper s hs
    (show 0 < alpha.1 from hpalpha.alpha_pos)
    (show alpha.1 < (N : ℝ) from hpalpha.alpha_lt_N) hd hsa V) = physical s V
  rw [NearNewtonNonlinearMap.physical_nonlinearMap
    (params := nearParameters N p q 2) hp2 hpUpper s hs
    (show 0 < alpha.1 from hpalpha.alpha_pos)
    (show alpha.1 < (N : ℝ) from hpalpha.alpha_lt_N) hd hsa V]
  rw [← hreaction]
  exact hphysical

/-- Actual original ground potentials enter the SAME paid integral branch.
The original canonical inverse then returns equality of the raw AE profiles. -/
theorem ground_newton_nearby_weakRadial_uniqueness {N : ℕ} {p q : ℝ}
    (hN : 3 ≤ N) (hpLower : 1+2/(N : ℝ) < p) (hpUpper : p < 2)
    (hq : 2*(N : ℝ)*p/((N : ℝ)+2) < q)
    {v : Profile N} (hv : IsGroundState (nearParameters N p q 2) v)
    (wv : WeakRadialWitness v) :
    ∃ epsilon > 0, ∀ alpha : ℝ, |alpha-2| < epsilon →
      (nearParameters N p q alpha).IsAdmissible ∧
      ∀ u1 u2 : Profile N,
        IsGroundState (nearParameters N p q alpha) u1 →
        IsGroundState (nearParameters N p q alpha) u2 →
        ∀ w1 : WeakRadialWitness u1, ∀ w2 : WeakRadialWitness u2,
          u1 =ᵐ[lebesgue N] u2 := by
  classical
  obtain ⟨epsilon0, s, hepsilon0, hs, hsN, hgamma, hwindow⟩ :=
    exists_fixed_weight_window hN hpLower hpUpper hq
  have h2near : |(2 : ℝ)-2| < epsilon0 := by simpa only [sub_self, abs_zero] using hepsilon0
  obtain ⟨hp2, hds, hs2⟩ := hwindow 2 h2near
  have hd : (N : ℝ) < NewtonSourceAsymptotics.sourceDensityExponent
      (nearParameters N p q 2) * s := by linarith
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
      physical s V2 = potential (nearParameters N p q 2) v ∧
      ∃ delta radius : ℝ, 0 < delta ∧ 0 < radius ∧ radius < ‖V2‖/2 ∧
        ∀ alpha : Icc c e, |alpha.1-2| < delta →
          ∃! V : WeightedRadial N s, ‖V-V2‖ ≤ radius ∧
            NearNewtonNonlinearMap.parameterNonlinearMap hv.isAdmissible hpUpper s hs.le
              ha hac heb hbN hd hsb alpha V = V :=
    NearNewtonLocalBranch.ground_newton_local_integral_branch hv hN rfl wv
      hpUpper s hs ha hac hc2 h2e heb hbN hd hsb
  obtain ⟨V2, hV2, delta, radius, hdelta, hradius, hnonzero, hbranch⟩ := hlocal
  obtain ⟨epsilonCap, hepsilonCap, hcapture⟩ :=
    original_ground_newton_capture hN hpLower hpUpper hq hv wv hs.le hsN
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
  have hV2class : PhysicalClass s (potential (nearParameters N p q 2) v) :=
    (exists_physical_iff (N := N) s _).mp ⟨V2, hV2⟩
  have hclass (u : Profile N) (hu : IsGroundState (nearParameters N p q alpha) u)
      (w : WeakRadialWitness u) : PhysicalClass s (potential (nearParameters N p q alpha) u) := by
    apply physicalClass_of_weighted_close (show 0 ≤ radius/2 by positivity)
      (hu.isSolution.potential_continuous hu.isAdmissible)
      (fun x y hxy => NearNewtonAnchor.solution_potential_radial
        hu.isSolution hu.isAdmissible w hxy) hV2class
    intro x
    exact (hcapture alpha haCap u hu w x).le
  obtain ⟨V1, hV1⟩ := (exists_physical_iff (N := N) s _).mpr (hclass u1 hu1 w1)
  obtain ⟨Vother, hVother⟩ := (exists_physical_iff (N := N) s _).mpr (hclass u2 hu2 w2)
  have hball (u : Profile N) (hu : IsGroundState (nearParameters N p q alpha) u)
      (w : WeakRadialWitness u) (V : WeightedRadial N s)
      (hV : physical s V = potential (nearParameters N p q alpha) u) : ‖V-V2‖ ≤ radius := by
    have hnorm : ‖V-V2‖ ≤ radius/2 :=
      norm_sub_le_of_physical_close (show 0 ≤ radius/2 by positivity) V V2 (fun x => by
        rw [hV, hV2]
        exact (hcapture alpha haCap u hu w x).le)
    exact hnorm.trans (by linarith)
  have hFixed (u : Profile N) (hu : IsGroundState (nearParameters N p q alpha) u)
      (w : WeakRadialWitness u) (V : WeightedRadial N s)
      (hV : physical s V = potential (nearParameters N p q alpha) u) :
      NearNewtonNonlinearMap.parameterNonlinearMap hv.isAdmissible hpUpper s hs.le
        ha hac heb hbN hd hsb alpha' V = V := by
    exact parameter_fixedPoint_of_original_ground hv.isAdmissible hpUpper s hs.le
      ha hac heb hbN hd hsb alpha' hu w V hV
  obtain ⟨Vstar, hstar, huniq⟩ := hbranch alpha' haDelta
  have h1 : V1 = Vstar := huniq V1 ⟨hball u1 hu1 w1 V1 hV1, hFixed u1 hu1 w1 V1 hV1⟩
  have hother : Vother = Vstar := huniq Vother
    ⟨hball u2 hu2 w2 Vother hVother, hFixed u2 hu2 w2 Vother hVother⟩
  have hpot : potential (nearParameters N p q alpha) u1 =
      potential (nearParameters N p q alpha) u2 := by
    rw [← hV1, ← hVother, h1, hother]
  have hcanonical : OriginalPositiveInverse.positiveGroundRepresentative
      (nearParameters N p q alpha) u1 =
      OriginalPositiveInverse.positiveGroundRepresentative (nearParameters N p q alpha) u2 := by
    unfold OriginalPositiveInverse.positiveGroundRepresentative
    rw [hpot]
  have hae1 := (OriginalPositiveInverse.ground_canonical_p_lt_two w1 hu1 hpUpper).1
  have hae2 := (OriginalPositiveInverse.ground_canonical_p_lt_two w2 hu2 hpUpper).1
  exact hae1.trans ((Filter.EventuallyEq.of_eq hcanonical).trans hae2.symm)

end TfcTf000.NearNewtonCapture
end S01
