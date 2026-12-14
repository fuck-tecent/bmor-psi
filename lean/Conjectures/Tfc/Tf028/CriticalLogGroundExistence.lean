import Conjectures.Tfc.Tf000.InteractionPositivity
import Conjectures.Tfc.Tf028.CriticalLogPhysicalNormalization
import Conjectures.Tfc.Tf028.CriticalLogSharpQuotient
import Conjectures.Tfc.Tf028.CriticalProfileSharpQuotient
import Mathlib.Analysis.MeanInequalities

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

section

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.
-- Archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.


/-!
# Original critical sharp quotient implies the full-real own-P minimum

F042 / TF029, original Section 1 after (1.6). The literal sharp inequality
on EVERY real original profile was already proved from the full density
supremum. This missing source consumer applies the existing Mathlib weighted
AM-GM at the optimal original moment ratio, and the existing original own-P
cost identities. No assumed ground/global minimum, radial competitor,
fixed mass or nonnegative restriction is inserted. The separate physical
producer supplies the sharp quotient and optimal ratio before composition.
See optimizer-ground-reuse-v2.md for the exact reuse and permitted delta.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace TfcTf000.CriticalProfile

/-- Literal source weighted moment allocation, expressed relative to the
actual optimal moments. This is a consumer of Mathlib's weighted AM-GM,
not a new assumed sharp-HLS or quotient inequality. -/
theorem critical_moment_product_ratio_le {p a b A B A₀ B₀ : ℝ}
    (hp : 0 < p) (ha : 0 < a) (hb : 0 < b) (hA : 0 < A) (hB : 0 < B)
    (hA₀ : 0 < A₀) (hB₀ : 0 < B₀) (hopt : p * b * A₀ = a * B₀) :
    (A ^ a * B ^ b) / (A₀ ^ a * B₀ ^ b) ≤
      ((A / 2 + B / (2 * p)) / (A₀ / 2 + B₀ / (2 * p))) ^ (a + b) := by
  let C : ℝ := A / 2 + B / (2 * p)
  let C₀ : ℝ := A₀ / 2 + B₀ / (2 * p)
  let s : ℝ := a + b
  have hC₀ : 0 < C₀ := by dsimp [C₀]; positivity
  have hs : 0 < s := add_pos ha hb
  have hab : a * B₀ / p = b * A₀ := by
    apply (div_eq_iff hp.ne').mpr
    calc
      a * B₀ = p * b * A₀ := hopt.symm
      _ = (b * A₀) * p := by ring
  have hweightA : a / s = A₀ / (2 * C₀) := by
    apply (div_eq_div_iff hs.ne' (mul_pos two_pos hC₀).ne').mpr
    calc
      a * (2 * C₀) = a * A₀ + a * B₀ / p := by
        dsimp [C₀]
        field_simp [hp.ne'] <;> ring
      _ = A₀ * s := by rw [hab]; dsimp [s]; ring
  have hweightB : b / s = B₀ / (2 * p * C₀) := by
    apply (div_eq_div_iff hs.ne' (mul_pos (mul_pos two_pos hp) hC₀).ne').mpr
    calc
      b * (2 * p * C₀) = p * b * A₀ + b * B₀ := by
        dsimp [C₀]
        field_simp [hp.ne'] <;> ring
      _ = B₀ * s := by rw [hopt]; dsimp [s]; ring
  have hweights : a / s + b / s = 1 := by
    rw [← add_div]
    exact div_self hs.ne'
  have hmean : a / s * (A / A₀) + b / s * (B / B₀) = C / C₀ := by
    rw [hweightA, hweightB]
    dsimp [C]
    field_simp [hA₀.ne', hB₀.ne', hp.ne', hC₀.ne'] <;> ring
  have hgm := Real.geom_mean_le_arith_mean2_weighted
    (div_nonneg ha.le hs.le) (div_nonneg hb.le hs.le)
    (div_nonneg hA.le hA₀.le) (div_nonneg hB.le hB₀.le) hweights
  rw [hmean] at hgm
  have hpow := Real.rpow_le_rpow
    (mul_nonneg (Real.rpow_nonneg (div_nonneg hA.le hA₀.le) _)
      (Real.rpow_nonneg (div_nonneg hB.le hB₀.le) _)) hgm hs.le
  have hleft : ((A / A₀) ^ (a / s) * (B / B₀) ^ (b / s)) ^ s =
      (A / A₀) ^ a * (B / B₀) ^ b := by
    rw [Real.mul_rpow (Real.rpow_nonneg (div_nonneg hA.le hA₀.le) _)
      (Real.rpow_nonneg (div_nonneg hB.le hB₀.le) _),
      ← Real.rpow_mul (div_nonneg hA.le hA₀.le),
      ← Real.rpow_mul (div_nonneg hB.le hB₀.le),
      div_mul_cancel₀ a hs.ne', div_mul_cancel₀ b hs.ne']
  rw [hleft] at hpow
  have hquotient : (A ^ a * B ^ b) / (A₀ ^ a * B₀ ^ b) =
      (A / A₀) ^ a * (B / B₀) ^ b := by
    rw [Real.div_rpow hA.le hA₀.le, Real.div_rpow hB.le hB₀.le,
      div_mul_div_comm]
  exact hquotient.trans_le hpow

set_option maxHeartbeats 1000000 in
/-- Every original real own-P competitor is compared. Sharp quotient and
source optimal moments are actual properties of u paid by the physical
producer, not a minimum/ground hypothesis or an extra competitor premise. -/
theorem critical_minimizes_of_sharp_quotient {N : ℕ} (hN : 1 ≤ N)
    {p alpha : ℝ} (hp : 1 < p) (ha : 0 < alpha) (haN : alpha < (N : ℝ))
    (hac : alpha < (N : ℝ) * (p - 1)) {u : Profile N}
    (hu : IsPohozaevCompetitor (AlphaZero.zeroParameters N p (2 * p) alpha) u)
    (hQ : AlphaZero.quotient (AlphaZero.zeroParameters N p (2 * p) alpha) u =
      unitDensitySupremum N p alpha)
    (hopt : p * AlphaZero.localExponent (AlphaZero.zeroParameters N p (2 * p) alpha) * massL2 u =
      AlphaZero.massExponent (AlphaZero.zeroParameters N p (2 * p) alpha) * localLq (N := N) (2 * p) u) :
    ∀ v : Profile N, IsPohozaevCompetitor (AlphaZero.zeroParameters N p (2 * p) alpha) v →
      energy (AlphaZero.zeroParameters N p (2 * p) alpha) u ≤
        energy (AlphaZero.zeroParameters N p (2 * p) alpha) v := by
  let params : Parameters := AlphaZero.zeroParameters N p (2 * p) alpha
  let a : ℝ := AlphaZero.massExponent params
  let b : ℝ := AlphaZero.localExponent params
  let s : ℝ := a + b
  have hparams : params.IsAdmissible := criticalParameters_isAdmissible hN hp ha haN hac
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hapos : 0 < a := AlphaZero.massExponent_pos hparams
  have hbpos : 0 < b := AlphaZero.localExponent_pos hparams
  have hspos : 0 < s := add_pos hapos hbpos
  have hsone : 1 < s := by
    have hd : (N : ℝ) * s = (N : ℝ) + alpha := AlphaZero.exponents_dilation hparams
    nlinarith [hparams.N_pos_real]
  have hAu : 0 < massL2 u := hu.1.massL2_pos hu.2.1
  have hBu : 0 < localLq (N := N) (2 * p) u := P2Mass.localLq_pos (params := params) (u := u) hu.1 hparams.q_pos hu.2.1
  have hCu : 0 < localEnergy params u := hu.localEnergy_pos hparams
  have hDu : 0 < interaction params u := hu.interaction_pos hparams
  have hPu : 0 < AlphaZero.momentProduct params u :=
    AlphaZero.momentProduct_pos hu.1 hparams.q_pos hu.2.1
  have hDuSharp : interaction params u = unitDensitySupremum N p alpha * AlphaZero.momentProduct params u := by
    exact (div_eq_iff hPu.ne').mp hQ
  have huBalance : ((N : ℝ) + alpha) * interaction params u =
      2 * p * (N : ℝ) * localEnergy params u := by
    have h := (eq_div_iff (mul_pos two_pos hp0).ne').mp hu.cost_balance
    change (N : ℝ) * localEnergy params u * (2 * p) =
      ((N : ℝ) + alpha) * interaction params u at h
    nlinarith only [h]
  intro v hv
  have hAv : 0 < massL2 v := hv.1.massL2_pos hv.2.1
  have hBv : 0 < localLq (N := N) (2 * p) v := P2Mass.localLq_pos (params := params) (u := v) hv.1 hparams.q_pos hv.2.1
  have hCv : 0 < localEnergy params v := hv.localEnergy_pos hparams
  have hvBalance : ((N : ℝ) + alpha) * interaction params v =
      2 * p * (N : ℝ) * localEnergy params v := by
    have h := (eq_div_iff (mul_pos two_pos hp0).ne').mp hv.cost_balance
    change (N : ℝ) * localEnergy params v * (2 * p) =
      ((N : ℝ) + alpha) * interaction params v at h
    nlinarith only [h]
  have hcostRatio : interaction params v / interaction params u =
      localEnergy params v / localEnergy params u := by
    apply (div_eq_div_iff hDu.ne' hCu.ne').mpr
    apply mul_left_cancel₀ hparams.N_add_alpha_pos.ne'
    calc
      ((N : ℝ) + alpha) * (interaction params v * localEnergy params u) =
          (((N : ℝ) + alpha) * interaction params v) * localEnergy params u := by ring
      _ = (2 * p * (N : ℝ) * localEnergy params v) * localEnergy params u := by rw [hvBalance]
      _ = localEnergy params v * (2 * p * (N : ℝ) * localEnergy params u) := by ring
      _ = ((N : ℝ) + alpha) * (localEnergy params v * interaction params u) := by rw [← huBalance]; ring
  have hsharp : interaction params v ≤
      unitDensitySupremum N p alpha * AlphaZero.momentProduct params v :=
    admissible_interaction_le_unitDensitySupremum hN hp ha haN hac hv.1
  have hquotientRatio : interaction params v / interaction params u ≤
      AlphaZero.momentProduct params v / AlphaZero.momentProduct params u := by
    apply (div_le_div_iff₀ hDu hPu).mpr
    calc
      interaction params v * AlphaZero.momentProduct params u ≤
          (unitDensitySupremum N p alpha * AlphaZero.momentProduct params v) *
            AlphaZero.momentProduct params u := mul_le_mul_of_nonneg_right hsharp hPu.le
      _ = AlphaZero.momentProduct params v * interaction params u := by rw [hDuSharp]; ring
  have hmomentRatio : AlphaZero.momentProduct params v / AlphaZero.momentProduct params u ≤
      (localEnergy params v / localEnergy params u) ^ s := by
    exact critical_moment_product_ratio_le hp0 hapos hbpos hAv hBv hAu hBu hopt
  have hlocal : localEnergy params u ≤ localEnergy params v := by
    by_contra! hsmall
    have hratio : 0 < localEnergy params v / localEnergy params u := div_pos hCv hCu
    have hratioOne : localEnergy params v / localEnergy params u < 1 := (div_lt_one hCu).mpr hsmall
    have hstrict := Real.rpow_lt_self_of_lt_one hratio hratioOne hsone
    have hchain : localEnergy params v / localEnergy params u ≤
        (localEnergy params v / localEnergy params u) ^ s := by
      calc
        _ = interaction params v / interaction params u := hcostRatio.symm
        _ ≤ AlphaZero.momentProduct params v / AlphaZero.momentProduct params u := hquotientRatio
        _ ≤ _ := hmomentRatio
    exact (not_lt_of_ge hchain) hstrict
  rw [hu.energy_eq_local hparams, hv.energy_eq_local hparams]
  exact mul_le_mul_of_nonneg_left hlocal (div_pos ha hparams.N_add_alpha_pos).le

end TfcTf000.CriticalProfile
end
end


section

/-!
# Original p2 arbitrary-q sharp quotient implies the full-real own-P minimum

F045 / TF028, source Section 1. The actual full-real sharp bound and
original own-P cost identities are reused. The frozen generic scalar
moment-product ratio theorem is specialized with its scalar p=beta,
while PHYSICAL p remains 2 and the interaction denominator remains four.
No weighted AM-GM, scaling or integral proof is duplicated. The physical
producer pays sharpness and the optimal moment ratio before ground
composition. No sign, radial, fixed-mass or H1 restriction is imposed on
the original real competitors. See the exact prebody reuse/interfaces map.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace TfcTf000.CriticalLog

set_option maxHeartbeats 800000 in
/-- The full original real own-P manifold is compared at p=2, every q>2. -/
theorem p2_minimizes_of_sharp_quotient {N : ℕ} (hN : 1 ≤ N)
    {beta epsilon : ℝ} (hb : 1 < beta) (he : 0 < epsilon)
    (hedual : epsilon * dualExponent beta < (N : ℝ)) {u : Profile N}
    (hu : IsPohozaevCompetitor
      (AlphaZero.zeroParameters N 2 (2 * beta) ((N : ℝ) - epsilon)) u)
    (hQ : AlphaZero.quotient
      (AlphaZero.zeroParameters N 2 (2 * beta) ((N : ℝ) - epsilon)) u =
      rieszConstant N ((N : ℝ) - epsilon) * unitDensitySupremum N beta epsilon)
    (hopt : beta * AlphaZero.localExponent
        (AlphaZero.zeroParameters N 2 (2 * beta) ((N : ℝ) - epsilon)) * massL2 u =
      AlphaZero.massExponent
        (AlphaZero.zeroParameters N 2 (2 * beta) ((N : ℝ) - epsilon)) *
        localLq (N := N) (2 * beta) u) :
    ∀ v : Profile N, IsPohozaevCompetitor
      (AlphaZero.zeroParameters N 2 (2 * beta) ((N : ℝ) - epsilon)) v →
      energy (AlphaZero.zeroParameters N 2 (2 * beta) ((N : ℝ) - epsilon)) u ≤
        energy (AlphaZero.zeroParameters N 2 (2 * beta) ((N : ℝ) - epsilon)) v := by
  let params : Parameters := AlphaZero.zeroParameters N 2 (2 * beta) ((N : ℝ) - epsilon)
  let alpha : ℝ := (N : ℝ) - epsilon
  let a : ℝ := AlphaZero.massExponent params
  let b : ℝ := AlphaZero.localExponent params
  let s : ℝ := a + b
  let H : ℝ := rieszConstant N alpha * unitDensitySupremum N beta epsilon
  have hparams : params.IsAdmissible := p2_parameters_admissible hN hb he
    (epsilon_lt_dimension_of_dual hb he hedual) hedual
  have hb0 : 0 < beta := zero_lt_one.trans hb
  have hapos : 0 < a := AlphaZero.massExponent_pos hparams
  have hbpos : 0 < b := AlphaZero.localExponent_pos hparams
  have hsone : 1 < s := by
    have hd : (N : ℝ) * s = (N : ℝ) + alpha := AlphaZero.exponents_dilation hparams
    have ha : 0 < alpha := hparams.alpha_pos
    have hlt : (N : ℝ) * 1 < (N : ℝ) * s := by
      rw [mul_one, hd]
      exact lt_add_of_pos_right (N : ℝ) ha
    exact lt_of_mul_lt_mul_left hlt hparams.N_pos_real.le
  have hAu : 0 < massL2 u := hu.1.massL2_pos hu.2.1
  have hBu : 0 < localLq (N := N) (2 * beta) u := P2Mass.localLq_pos (params := params) (u := u) hu.1 hparams.q_pos hu.2.1
  have hCu : 0 < localEnergy params u := hu.localEnergy_pos hparams
  have hDu : 0 < interaction params u := hu.interaction_pos hparams
  have hPu : 0 < AlphaZero.momentProduct params u :=
    AlphaZero.momentProduct_pos hu.1 hparams.q_pos hu.2.1
  have hDuSharp : interaction params u = H * AlphaZero.momentProduct params u :=
    (div_eq_iff hPu.ne').mp hQ
  have huBalance : ((N : ℝ) + alpha) * interaction params u =
      4 * (N : ℝ) * localEnergy params u := by
    have h := (eq_div_iff (mul_pos two_pos hparams.p_pos).ne').mp hu.cost_balance
    change (N : ℝ) * localEnergy params u * (2 * (2 : ℝ)) =
      ((N : ℝ) + alpha) * interaction params u at h
    nlinarith only [h]
  intro v hv
  have hAv : 0 < massL2 v := hv.1.massL2_pos hv.2.1
  have hBv : 0 < localLq (N := N) (2 * beta) v := P2Mass.localLq_pos (params := params) (u := v) hv.1 hparams.q_pos hv.2.1
  have hCv : 0 < localEnergy params v := hv.localEnergy_pos hparams
  have hvBalance : ((N : ℝ) + alpha) * interaction params v =
      4 * (N : ℝ) * localEnergy params v := by
    have h := (eq_div_iff (mul_pos two_pos hparams.p_pos).ne').mp hv.cost_balance
    change (N : ℝ) * localEnergy params v * (2 * (2 : ℝ)) =
      ((N : ℝ) + alpha) * interaction params v at h
    nlinarith only [h]
  have hcostRatio : interaction params v / interaction params u =
      localEnergy params v / localEnergy params u := by
    apply (div_eq_div_iff hDu.ne' hCu.ne').mpr
    apply mul_left_cancel₀ hparams.N_add_alpha_pos.ne'
    calc
      ((N : ℝ) + alpha) * (interaction params v * localEnergy params u) =
          (((N : ℝ) + alpha) * interaction params v) * localEnergy params u := by ring
      _ = (4 * (N : ℝ) * localEnergy params v) * localEnergy params u := by rw [hvBalance]
      _ = localEnergy params v * (4 * (N : ℝ) * localEnergy params u) := by ring
      _ = ((N : ℝ) + alpha) * (localEnergy params v * interaction params u) := by rw [← huBalance]; ring
  have hsharp : interaction params v ≤ H * AlphaZero.momentProduct params v :=
    admissible_interaction_le_unitDensitySupremum hN hb he hedual hv.1
  have hquotientRatio : interaction params v / interaction params u ≤
      AlphaZero.momentProduct params v / AlphaZero.momentProduct params u := by
    apply (div_le_div_iff₀ hDu hPu).mpr
    calc
      interaction params v * AlphaZero.momentProduct params u ≤
          (H * AlphaZero.momentProduct params v) * AlphaZero.momentProduct params u :=
        mul_le_mul_of_nonneg_right hsharp hPu.le
      _ = AlphaZero.momentProduct params v * interaction params u := by rw [hDuSharp]; ring
  have hmomentRatio : AlphaZero.momentProduct params v / AlphaZero.momentProduct params u ≤
      (localEnergy params v / localEnergy params u) ^ s := by
    exact CriticalProfile.critical_moment_product_ratio_le hb0 hapos hbpos hAv hBv hAu hBu hopt
  have hlocal : localEnergy params u ≤ localEnergy params v := by
    by_contra! hsmall
    have hratio : 0 < localEnergy params v / localEnergy params u := div_pos hCv hCu
    have hratioOne : localEnergy params v / localEnergy params u < 1 := (div_lt_one hCu).mpr hsmall
    have hstrict := Real.rpow_lt_self_of_lt_one hratio hratioOne hsone
    have hchain : localEnergy params v / localEnergy params u ≤
        (localEnergy params v / localEnergy params u) ^ s := by
      calc
        _ = interaction params v / interaction params u := hcostRatio.symm
        _ ≤ AlphaZero.momentProduct params v / AlphaZero.momentProduct params u := hquotientRatio
        _ ≤ _ := hmomentRatio
    exact (not_lt_of_ge hchain) hstrict
  rw [hu.energy_eq_local hparams, hv.energy_eq_local hparams]
  exact mul_le_mul_of_nonneg_left hlocal (div_pos hparams.alpha_pos hparams.N_add_alpha_pos).le

end TfcTf000.CriticalLog
end
end


section

/-!
# Genuine original p2 arbitrary-q eventual ground existence

F045 / TF028, source Section 1. The produced density maximizer supplies
the actual root Euler law; the original physical normalization supplies
the unit equation, own-P constraint, sharp quotient and optimal moment
ratio; the full-real own-P minimum is then composed into the literal
original ground predicate. None of these conclusions is a final premise.
The previously proved eventual admissible interval is only narrowed to
meet the explicit sufficient fixed-alpha producer input. Every fixed
N>=1, q>2 is retained, with no beta>=2, radiality, fixed mass or H1 input.
See own-p-ground-reuse-interfaces-v2.md; no false stronger conclusion
is drawn from the original parameter admissibility inequality alone.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace TfcTf000.CriticalLog

/-- Unconditional original ground production in the explicit source
near-endpoint interval. Every real original own-P competitor is compared. -/
theorem original_ground_exists {N : ℕ} (hN : 1 ≤ N)
    {beta epsilon : ℝ} (hb : 1 < beta) (he : 0 < epsilon)
    (hedual : epsilon * dualExponent beta < (N : ℝ)) :
    ∃ u : Profile N,
      IsGroundState (AlphaZero.zeroParameters N 2 (2 * beta) ((N : ℝ) - epsilon)) u := by
  obtain ⟨u, hsolution, hP, hQ, hopt⟩ := exists_sharp_physical_solution hN hb he hedual
  have hparams := p2_parameters_admissible hN hb he
    (epsilon_lt_dimension_of_dual hb he hedual) hedual
  exact ⟨u, hparams, hsolution, hP,
    p2_minimizes_of_sharp_quotient hN hb he hedual hP hQ hopt⟩

/-- The original eventual existence statement at every fixed q>2. This
is a genuine produced original ground, not an assumed ground family. -/
theorem eventual_original_ground_exists {N : ℕ} (hN : 1 ≤ N)
    {q : ℝ} (hq : 2 < q) :
    ∃ delta : ℝ, 0 < delta ∧ delta < (N : ℝ) ∧
      ∀ alpha : ℝ, (N : ℝ) - delta < alpha → alpha < (N : ℝ) →
        ∃ u : Profile N, IsGroundState (AlphaZero.zeroParameters N 2 q alpha) u := by
  obtain ⟨delta0, hd0, hd0N, hdom⟩ := eventual_p2_parameters_admissible hN hq
  let beta : ℝ := q / 2
  have hb : 1 < beta := by dsimp only [beta]; linarith
  have hn : (0 : ℝ) < N := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hN
  have ht : 0 < dualExponent beta := div_pos (zero_lt_one.trans hb) (sub_pos.mpr hb)
  let delta : ℝ := min delta0 ((N : ℝ) / dualExponent beta)
  have hd : 0 < delta := lt_min hd0 (div_pos hn ht)
  have hdN : delta < (N : ℝ) := (min_le_left _ _).trans_lt hd0N
  refine ⟨delta, hd, hdN, ?_⟩
  intro alpha ha haN
  have ha0 : (N : ℝ) - delta0 < alpha := by
    have hdd : delta ≤ delta0 := min_le_left _ _
    linarith only [hdd, ha]
  let epsilon : ℝ := (N : ℝ) - alpha
  have he : 0 < epsilon := sub_pos.mpr haN
  have hed : epsilon < delta := by dsimp only [epsilon]; linarith only [ha]
  have hedual : epsilon * dualExponent beta < (N : ℝ) := by
    apply (lt_div_iff₀ ht).mp
    exact hed.trans_le (min_le_right _ _)
  have hq2 : 2 * beta = q := by dsimp only [beta]; ring
  have halpha : (N : ℝ) - epsilon = alpha := by dsimp only [epsilon]; ring
  obtain ⟨u, hu⟩ := original_ground_exists (N := N) (beta := beta) (epsilon := epsilon) hN hb he hedual
  have hspecial : IsGroundState (AlphaZero.zeroParameters N 2 q alpha) u := by
    let G : ℝ → ℝ → Prop := fun q0 alpha0 =>
      IsGroundState (AlphaZero.zeroParameters N 2 q0 alpha0) (u : Profile N)
    have hsource : G (2 * beta) ((N : ℝ) - epsilon) := hu
    exact Eq.mp (congrArg₂ G hq2 halpha) hsource
  exact ⟨u, hdom alpha ha0 haN, hspecial.2⟩

end TfcTf000.CriticalLog
end
end
