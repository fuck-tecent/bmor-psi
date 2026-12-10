import Conjectures.Goldbach.AlpogeRouteRatiosRegularizedModelExplicitCoarse.Core
import Conjectures.Goldbach.AlpogeRouteRatiosRegularizedModelExplicitCoarse.Upstream.AlpogeRouteRatiosPoleSubtractedZetaEnvelope
import Conjectures.Goldbach.AlpogeRouteRatiosRegularizedModelExplicitCoarse.Upstream.AlpogeRouteRatiosReflectionGammaRatioEnvelope

/- The analytic inputs are the public Goldbach-Proofs declarations
AlpogeRouteRatiosPoleSubtractedZetaEnvelope and AlpogeRouteRatiosReflectionGammaRatioEnvelope,
in their identically named files under Conjectures/Goldbach at revision e2cca9593.
The Euler factor argument follows GouEulerSmall.factor_le_two in
GouRatiosPointwiseContinuation/EulerSmall.lean at that revision. -/

open scoped Classical
open RegularizedModelCoarseSource.GouMainAnalytic RegularizedModelCoarseSource.GouReciprocalKernel
namespace RatioZH

private theorem euler_bound {q : ℕ} [NeZero q] {z : ℂ} (hz : 0 ≤ z.re) :
    ‖finiteEuler q z‖ ≤ (q : ℝ) := by
  rw [finiteEuler, norm_prod]
  calc
    _ ≤ ∏ p ∈ q.primeFactors, (p : ℝ) := by
      apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
      intro p hp
      have h := Nat.prime_of_mem_primeFactors hp
      have hn : ‖(p : ℂ)^(-z)‖ ≤ 1 := by
        rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos (by exact_mod_cast h.pos),
          Complex.neg_re]
        exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast h.one_le) (neg_nonpos.mpr hz)
      have hsub := norm_sub_le (1 : ℂ) ((p : ℂ)^(-z))
      rw [norm_one] at hsub
      have hp₂ : (2 : ℝ) ≤ p := by exact_mod_cast h.two_le
      linarith
    _ ≤ _ := by
      rw [← Nat.cast_prod]
      exact_mod_cast Nat.le_of_dvd (NeZero.pos q) (Nat.prod_primeFactors_dvd q)

theorem zreg_bound {q : ℕ} [NeZero q] {z : ℂ} {T : ℝ} (hT : 0 ≤ T)
    (hlo : 1/2 ≤ z.re) (hhi : z.re ≤ 3/2) (hi : |z.im| ≤ 2*T+1/2) :
    ‖R q z‖ ≤ 2*(q : ℝ)*(4+4*T)^2 := by
  let g : ℂ → ℂ := fun s => if s = 1 then 1 else (s-1)*riemannZeta s
  have hz : 0 < z.re := by linarith
  have heq : R q z = g z * finiteEuler q z := by
    rfl
  have hg : ‖g z‖ ≤ ‖z‖ + ‖z‖*‖z-1‖/z.re :=
    RegularizedModelCoarseSource.AlpogeRouteRatiosPoleSubtractedZetaEnvelope.2 z hz
  let Y := 4+4*T
  have hY : 4 ≤ Y := by dsimp [Y]; linarith
  have hzn : ‖z‖ ≤ Y/2 := by
    have h := Complex.norm_le_abs_re_add_abs_im z
    rw [abs_of_pos hz] at h
    dsimp [Y]; linarith
  have hdiff : ‖z-1‖ ≤ Y/2 := by
    have h := Complex.norm_le_abs_re_add_abs_im (z-1)
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero] at h
    have hh : |z.re-1| ≤ 1/2 := abs_le.mpr ⟨by linarith, by linarith⟩
    dsimp [Y]; linarith
  have hmul := mul_le_mul hzn hdiff (norm_nonneg _) (by linarith)
  have hdiv : ‖z‖*‖z-1‖ / z.re ≤ 2*(‖z‖*‖z-1‖) := by
    apply (div_le_iff₀ hz).mpr
    nlinarith only [mul_nonneg (mul_nonneg (norm_nonneg z) (norm_nonneg (z-1)))
      (show 0 ≤ 2*z.re-1 by linarith)]
  have hbound : ‖g z‖ ≤ 2*Y^2 := by
    nlinarith only [hg, hzn, hmul, hdiv, mul_nonneg (show 0 ≤ Y by linarith) (show 0 ≤ Y-1 by linarith)]
  rw [heq, norm_mul]
  calc
    _ ≤ (2*Y^2) * (q : ℝ) := mul_le_mul hbound (euler_bound hz.le) (norm_nonneg _) (by positivity)
    _ = _ := by dsimp [Y]; ring

private theorem conductor {q : ℕ} (hq : 3 ≤ q) {σ : ℝ} (hlo : 1/4 ≤ σ) (hhi : σ ≤ 3/4) :
    ((q : ℝ)/Real.pi) ^ (1/2-σ) ≤ Real.sqrt q := by
  have hq₃ : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have hq₀ : 0 < (q : ℝ) := by linarith
  have hqp := div_pos hq₀ Real.pi_pos
  rw [Real.sqrt_eq_rpow]
  by_cases hb : 1 ≤ (q : ℝ)/Real.pi
  · calc
      _ ≤ ((q : ℝ)/Real.pi) ^ (1/2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hb (by linarith)
      _ ≤ _ := Real.rpow_le_rpow hqp.le (div_le_self hq₀.le (by linarith [Real.pi_gt_three])) (by norm_num)
  · calc
      _ ≤ ((q : ℝ)/Real.pi) ^ (-(1/2) : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge hqp (le_of_not_ge hb) (by linarith)
      _ = (Real.pi/(q : ℝ)) ^ (1/2 : ℝ) := by rw [Real.rpow_neg_eq_inv_rpow, inv_div]
      _ ≤ _ := by
        apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
        apply (div_le_iff₀ hq₀).mpr
        nlinarith [Real.pi_lt_four, mul_nonneg (show (0 : ℝ) ≤ q-3 by linarith) hq₀.le]

theorem h_bound {q : ℕ} [NeZero q] {a b : ℂ} {T : ℝ} (hq : 3 ≤ q) (hT : 0 ≤ T)
    (ha₁ : 1/4 ≤ a.re) (ha₂ : a.re ≤ 3/4) (hb₁ : 1/4 ≤ b.re) (hb₂ : b.re ≤ 3/4)
    (hai : |a.im| ≤ 2*T+1/2) (hbi : |b.im| ≤ 2*T+1/2) :
    ‖H q a b‖ ≤ 2*72^2*(q : ℝ)^2*(4+4*T)^2 := by
  let Y := 4+4*T
  have hY : 0 ≤ Y := by dsimp [Y]; linarith
  have hX (e : ℕ) (he : e ≤ 1) (x : ℂ) (hx₁ : 1/4 ≤ x.re) (hx₂ : x.re ≤ 3/4)
      (hxI : |x.im| ≤ 2*T+1/2) : ‖X q e x‖ ≤ 72*Real.sqrt q*Y := by
    apply (RegularizedModelCoarseSource.AlpogeRouteRatiosReflectionGammaRatioEnvelope q e
      (NeZero.pos q) he x hx₁ hx₂).trans
    gcongr 72 * ?_ * ?_
    · exact conductor hq hx₁ hx₂
    · dsimp [Y]; linarith
  have hM (e : ℕ) : (Me q e : ℝ) ≤ q := by
    have hm : Me q e ≤ (P q).card := Finset.card_filter_le _ _
    have hc : (P q).card ≤ Fintype.card (DirichletCharacter ℂ q) := Finset.card_le_univ _
    rw [← Nat.card_eq_fintype_card, DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity] at hc
    exact_mod_cast hm.trans (hc.trans (Nat.totient_le q))
  have hterm (e : ℕ) (he : e ≤ 1) :
      ‖(Me q e : ℂ) * X q e a * X q e b‖ ≤ (q : ℝ)*(72*Real.sqrt q*Y)*(72*Real.sqrt q*Y) := by
    simp only [norm_mul, Complex.norm_natCast]
    apply mul_le_mul _ (hX e he b hb₁ hb₂ hbi) (norm_nonneg _) (by positivity)
    exact mul_le_mul (hM e) (hX e he a ha₁ ha₂ hai) (norm_nonneg _) (by positivity)
  unfold H
  apply (norm_add_le _ _).trans
  refine (add_le_add (hterm 0 (by decide)) (hterm 1 (by decide))).trans_eq ?_
  dsimp [Y]
  linear_combination 2 * 72^2 * (q : ℝ) * (4 + 4*T)^2 * Real.sq_sqrt (Nat.cast_nonneg q)

end RatioZH
