import Conjectures.EmberEdisonNumberTheory.BuchstabK2Ray.BuchstabSwitchingK2.Core.ShiftedPrimesK2
import Conjectures.EmberEdisonNumberTheory.BuchstabK2Ray.BuchstabSwitchingK2.Sieve.SelbergL1Cancellation
import Conjectures.EmberEdisonNumberTheory.BuchstabK2Ray.BuchstabSwitchingK2.Sieve.WeightedSmoothedSwitching
import Conjectures.EmberEdisonNumberTheory.BuchstabK2Ray.BuchstabSwitchingK2.Certificates.Soundness
import Conjectures.EmberEdisonNumberTheory.BuchstabK2Ray.BuchstabSwitchingK2.External.FiniteVerification.SmallEven
import Conjectures.EmberEdisonNumberTheory.BuchstabK2Ray.BuchstabSwitchingK2.External.CharacterSums.DirichletGRH
import Conjectures.EmberEdisonNumberTheory.BuchstabK2Ray.BuchstabSwitchingK2.External.LargeSieve.MultiplicativeLargeSieve
import Conjectures.EmberEdisonNumberTheory.BuchstabK2Ray.BuchstabSwitchingK2.External.SmoothedBilinearDispersion
import Conjectures.EmberEdisonNumberTheory.BuchstabK2Ray.BuchstabSwitchingK2.Main
import Mathlib.Analysis.Calculus.ContDiff.Defs

/-
Proof by Zhengwang Luo, Xidan Song and contributors to Buchstab Switching.
https://github.com/Visio-Vanitas/buchstab-switching/blob/9cd39507d69a9b9029674950f834f6fdfc7be926/k2/BuchstabSwitchingK2/External/TranscendentSmoothBridgeK2.lean
Directory layout and source formatting adapted for Goldbach Proofs.
-/

namespace BuchstabSwitchingK2.External

open scoped BigOperators

structure SmoothedKernelAdmissible (Φ : ℝ → ℝ) (δ : ℝ) : Prop where
  delta_pos : 0 < δ
  delta_lt_half : δ < 1 / 2
  nonneg : ∀ u : ℝ, 0 ≤ Φ u
  supp_lo : ∀ u : ℝ, u < δ → Φ u = 0
  supp_hi : ∀ u : ℝ, 1 - δ < u → Φ u = 0
  contDiff_two : ContDiff ℝ 2 Φ
  l1_pos : 0 < ∫ u in (0 : ℝ)..1, Φ u

noncomputable def smoothedPrimeWeight (Φ : ℝ → ℝ) (N n : ℕ) : ℝ :=
  Real.log (n : ℝ) * Φ ((n : ℝ) / (N : ℝ))

theorem smoothedPrimeWeight_nonneg {Φ : ℝ → ℝ} {δ : ℝ}
    (hΦ : SmoothedKernelAdmissible Φ δ) (N n : ℕ) :
    0 ≤ smoothedPrimeWeight Φ N n := by
  unfold smoothedPrimeWeight
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn0
    exact mul_nonneg (Real.log_nonneg hn1) (hΦ.nonneg _)

theorem smoothed_weight_eq_zero_below_y {Φ : ℝ → ℝ} {δ : ℝ}
    (hΦ : SmoothedKernelAdmissible Φ δ) {N y p : ℕ}
    (hN : 0 < N) (hy : (y : ℝ) ≤ δ * (N : ℝ)) (hp : p < y) :
    Real.log (p : ℝ) * Φ ((p : ℝ) / (N : ℝ)) = 0 := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hp_lt_y : (p : ℝ) < (y : ℝ) := Nat.cast_lt.mpr hp
  have hdiv_lt : (p : ℝ) / (N : ℝ) < δ := by
    rw [div_lt_iff₀ hN_pos]
    exact lt_of_lt_of_le hp_lt_y hy
  rw [hΦ.supp_lo _ hdiv_lt, mul_zero]

noncomputable def smoothedThetaAP (Φ : ℝ → ℝ) (x : ℝ) (d a : ℕ) : ℝ :=
  ∑ p ∈ (Finset.range (Nat.floor x + 1)).filter (fun p => p.Prime ∧ Nat.ModEq d p a),
    Real.log (p : ℝ) * Φ ((p : ℝ) / x)

noncomputable def smoothedRemAP (Φ : ℝ → ℝ) (x : ℝ) (d a : ℕ) : ℝ :=
  smoothedThetaAP Φ x d a - (∫ u in (0 : ℝ)..1, Φ u) * x / (Nat.totient d : ℝ)

def SmoothExplicitFormulaPremise (Φ : ℝ → ℝ) (X₀ κ₁ κ₀ : ℝ) : Prop :=
  DirichletLNonvanishingRightOfHalf →
    ∀ x : ℝ, X₀ ≤ x → ∀ d a : ℕ, 1 ≤ d → (d : ℝ) ≤ Real.sqrt x → Nat.Coprime a d →
      |smoothedRemAP Φ x d a| ≤ (κ₁ * Real.log (d : ℝ) + κ₀) * Real.sqrt x

def WeightedSlabListEnclosurePremiseK2 (slabs : List BuchstabSwitchingK2.SlabCert) : Prop :=
  DirichletLNonvanishingRightOfHalf →
    ∀ c ∈ slabs, ∀ N : ℕ,
      Even N → c.X_lo ≤ N → N < c.X_hi →
      ∃ (w : ℕ → ℚ) (w_cut : ℕ) (scale : ℚ),
        w_cut ≤ c.y ∧ (∀ n : ℕ, 0 ≤ w n) ∧ 0 < scale ∧
        w (N - 1) + (c.main_lb - c.err_ub) * scale ≤
          BuchstabSwitchingK2.weightedSwitchingBalance1p2WithS4 w N c.z c.y w_cut

def WeightedRayEnclosurePremiseK2 (r : BuchstabSwitchingK2.RayCert) : Prop :=
  DirichletLNonvanishingRightOfHalf →
    ∀ N : ℕ, Even N → r.X_LS ≤ N →
      ∃ (w : ℕ → ℚ) (z y w_cut : ℕ) (scale : ℚ),
        2 ≤ z ∧ z ≤ y ∧ w_cut ≤ y ∧ N ≤ y ^ 3 ∧ (∀ n : ℕ, 0 ≤ w n) ∧ 0 < scale ∧
        w (N - 1) + (r.main_lb - r.err_ub) * scale ≤
          BuchstabSwitchingK2.weightedSwitchingBalance1p2WithS4 w N z y w_cut

theorem WeightedRayEnclosurePremiseK2.ofAsymptoticRay
    (hRay : AsymptoticRayEnclosurePremiseK2) :
    WeightedRayEnclosurePremiseK2 BuchstabSwitchingK2.asymptoticCert := by
  intro hGRH N hEven hN
  rcases hRay hGRH N hEven hN with ⟨z, y, scale, hz2, hzy, hy3, hscale_pos, hbal⟩
  refine ⟨fun _ => 1, z, y, z, scale, hz2, hzy, hzy, hy3, fun _ => zero_le_one, hscale_pos, ?_⟩
  rw [BuchstabSwitchingK2.weightedSwitchingBalance1p2WithS4_eq_of_le _ N z y z le_rfl,
    BuchstabSwitchingK2.weightedSwitchingBalance1p2_eq_unweighted]
  exact hbal

def SmoothedSwitchingRayOrChainPremise (Φ : ℝ → ℝ) (X₀ κ₁ κ₀ : ℝ) : Prop :=
  DirichletLNonvanishingRightOfHalf →
  SmoothExplicitFormulaPremise Φ X₀ κ₁ κ₀ →
  SmoothedBilinearDispersionPremise →
    ∀ N : ℕ, Even N → finiteCutoff ≤ N →
      ∃ (w : ℕ → ℚ) (z y w_cut : ℕ) (scale margin : ℚ),
        2 ≤ z ∧ z ≤ y ∧ w_cut ≤ y ∧ N ≤ y ^ 3 ∧ (∀ n : ℕ, 0 ≤ w n) ∧
        0 < margin ∧ 0 < scale ∧
        w (N - 1) + margin * scale ≤
          BuchstabSwitchingK2.weightedSwitchingBalance1p2WithS4 w N z y w_cut

theorem SmoothedSwitchingRayOrChainPremise.ofSingleRay
    {Φ : ℝ → ℝ} {X₀ κ₁ κ₀ : ℝ} {r : BuchstabSwitchingK2.RayCert}
    (hr_valid : r.valid = true)
    (hr_start : r.X_LS ≤ finiteCutoff)
    (hRay :
      SmoothExplicitFormulaPremise Φ X₀ κ₁ κ₀ →
      SmoothedBilinearDispersionPremise →
        WeightedRayEnclosurePremiseK2 r) :
    SmoothedSwitchingRayOrChainPremise Φ X₀ κ₁ κ₀ := by
  intro hGRH hEF hDisp N hEven hN
  rcases BuchstabSwitchingK2.RayCert.valid_sound hr_valid with ⟨_, hnet_pos, hnet_le⟩
  rcases hRay hEF hDisp hGRH N hEven (hr_start.trans hN) with
    ⟨w, z, y, w_cut, scale, hz2, hzy, hwy, hy3, hw, hscale_pos, hbal⟩
  exact ⟨w, z, y, w_cut, scale, r.main_lb - r.err_ub,
    hz2, hzy, hwy, hy3, hw, lt_of_lt_of_le hnet_pos hnet_le, hscale_pos, hbal⟩

theorem SmoothedSwitchingRayOrChainPremise.ofChainAndRay
    {Φ : ℝ → ℝ} {X₀ κ₁ κ₀ : ℝ}
    {r : BuchstabSwitchingK2.RayCert} {slabs : List BuchstabSwitchingK2.SlabCert}
    (hr_valid : r.valid = true)
    (hchain : BuchstabSwitchingK2.checkSlabChain finiteCutoff r.X_LS slabs = true)
    (hSlabs :
      SmoothExplicitFormulaPremise Φ X₀ κ₁ κ₀ →
      SmoothedBilinearDispersionPremise →
        WeightedSlabListEnclosurePremiseK2 slabs)
    (hRay :
      SmoothExplicitFormulaPremise Φ X₀ κ₁ κ₀ →
      SmoothedBilinearDispersionPremise →
        WeightedRayEnclosurePremiseK2 r) :
    SmoothedSwitchingRayOrChainPremise Φ X₀ κ₁ κ₀ := by
  intro hGRH hEF hDisp N hEven hN
  by_cases hlt : N < r.X_LS
  · have hmem := BuchstabSwitchingK2.checkSlabChainAux_mem_valid slabs finiteCutoff r.X_LS hchain
    rcases hmem.2 N hN hlt with ⟨c, hc_mem, hc_lo, hc_hi⟩
    rcases BuchstabSwitchingK2.SlabCert.valid_sound (hmem.1 c hc_mem) with
      ⟨_, hz2, hzy, hy3, hnet_pos, hnet_le⟩
    rcases hSlabs hEF hDisp hGRH c hc_mem N hEven hc_lo hc_hi with
      ⟨w, w_cut, scale, hwy, hw, hscale_pos, hbal⟩
    exact ⟨w, c.z, c.y, w_cut, scale, c.main_lb - c.err_ub,
      hz2, hzy, hwy, Nat.le_of_lt (lt_of_lt_of_le hc_hi hy3),
      hw, lt_of_lt_of_le hnet_pos hnet_le, hscale_pos, hbal⟩
  · rcases BuchstabSwitchingK2.RayCert.valid_sound hr_valid with ⟨_, hnet_pos, hnet_le⟩
    rcases hRay hEF hDisp hGRH N hEven (le_of_not_gt hlt) with
      ⟨w, z, y, w_cut, scale, hz2, hzy, hwy, hy3, hw, hscale_pos, hbal⟩
    exact ⟨w, z, y, w_cut, scale, r.main_lb - r.err_ub,
      hz2, hzy, hwy, hy3, hw, lt_of_lt_of_le hnet_pos hnet_le, hscale_pos, hbal⟩

structure SmoothPositivityPremisesK2 (Φ : ℝ → ℝ) (X₀ κ₁ κ₀ : ℝ) : Prop where
  small_even : SmallEvenPremise
  smooth_explicit : SmoothExplicitFormulaPremise Φ X₀ κ₁ κ₀
  ray_or_chain : SmoothedSwitchingRayOrChainPremise Φ X₀ κ₁ κ₀

theorem even_eq_prime_add_omegaMult_le_two_of_smooth_positivity
    {Φ : ℝ → ℝ} {X₀ κ₁ κ₀ : ℝ}
    (hGRH : DirichletLNonvanishingRightOfHalf)
    (hSmooth : SmoothPositivityPremisesK2 Φ X₀ κ₁ κ₀)
    (N : ℕ) (hEven : Even N) (hN : 4 ≤ N) :
    ∃ p m : ℕ, Nat.Prime p ∧ 1 < m ∧ BuchstabSwitchingK2.omegaMult m ≤ 2 ∧ p + m = N := by
  by_cases hlt : N < finiteCutoff
  · rcases hSmooth.small_even N hEven hN hlt with ⟨p, q, hp, hq, hpq⟩
    refine ⟨p, q, hp, hq.one_lt, ?_, hpq⟩
    rw [BuchstabSwitchingK2.omegaMult_prime hq]
    decide
  · rcases hSmooth.ray_or_chain hGRH hSmooth.smooth_explicit smoothedBilinearDispersion
      N hEven (le_of_not_gt hlt) with
      ⟨w, z, y, w_cut, scale, margin, hz2, hzy, hwy, hy3, hw, hmargin_pos, hscale_pos, hbal⟩
    have hgt : w (N - 1) < BuchstabSwitchingK2.weightedSwitchingBalance1p2WithS4 w N z y w_cut := by
      have hm : (0 : ℚ) < margin * scale := mul_pos hmargin_pos hscale_pos
      linarith
    exact BuchstabSwitchingK2.exists_prime_add_one_lt_omegaMult_le_two_of_weighted_switchingWithS4_gt_last
      w N z y w_cut hz2 hzy hwy hy3 hw hgt

open scoped ArithmeticFunction.Omega in

theorem all_even_one_plus_two_of_smooth_positivity
    {Φ : ℝ → ℝ} {X₀ κ₁ κ₀ : ℝ}
    (hGRH : DirichletLNonvanishingRightOfHalf)
    (hSmooth : SmoothPositivityPremisesK2 Φ X₀ κ₁ κ₀) :
    BuchstabSwitchingK2.AllEvenPrimePlusAlmostPrime 2 := by
  intro N hN hEven
  rcases even_eq_prime_add_omegaMult_le_two_of_smooth_positivity hGRH hSmooth N hEven hN with
    ⟨p, m, hp, hm1, hm, hpN⟩
  refine ⟨p, m, hp, hm1, hpN.symm, ?_⟩
  simpa [ArithmeticFunction.cardFactors_apply, BuchstabSwitchingK2.omegaMult] using hm

end BuchstabSwitchingK2.External
