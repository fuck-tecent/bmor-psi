import Conjectures.Tfc.Tf076.CertChecker
import Conjectures.Tfc.Tf076.KroneckerSound
import Conjectures.Tfc.Q4ReferenceInertiaEndpoints
import Conjectures.Tfc.Q4ReferenceSchurInterval

namespace Tf076RefBallSound

open MeasureTheory Real Set Filter Topology
open scoped ENNReal BigOperators InnerProductSpace
open Route255Helpers Route255Banach Route255CertData Route255Cert Route255Linearize
open Tf076CertChecker Tf076RefBoostData Tf076RefBoost Tf076HighBlock Tf076KroneckerSound

private lemma nat_pow_eq (a b : Nat) : Nat.pow a b = a ^ b := rfl

/-! ### Section 1: Sharp Second-Order Taylor Remainder for nsFun -/

lemma abs_phi''_le_two (c : ℝ) : |phi'' c| ≤ 2 := by
  dsimp only [phi'']
  set u := wFun c
  set x := |u|
  have hx : 0 ≤ x := abs_nonneg u
  have hden_pos : 0 < 1 + 5 * u ^ 4 := by positivity
  have hu4 : u ^ 4 = x ^ 4 := by
    have hsq : u ^ 2 = x ^ 2 := (sq_abs u).symm
    calc u ^ 4 = (u ^ 2) ^ 2 := by ring
      _ = (x ^ 2) ^ 2 := by rw [hsq]
      _ = x ^ 4 := by ring
  rw [abs_div, abs_pow, abs_of_pos hden_pos, div_le_iff₀ (pow_pos hden_pos 3)]
  rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6), hu4]
  change 6 * x * |1 - 5 * x ^ 4| ≤ 2 * (1 + 5 * x ^ 4) ^ 3
  have h1 : 3 * x * (1 - 5 * x ^ 4) ≤ (1 + 5 * x ^ 4) ^ 3 := by
    have hq1 : 0 ≤ 15 * (x ^ 2 - 1 / 5) ^ 2 + 6 * (x - 1 / 4) ^ 2 + 1 / 40 := by positivity
    have hq2 : 0 ≤ 15 * x ^ 5 + 75 * x ^ 8 + 125 * x ^ 12 := by positivity
    linarith [show (1 + 5 * x ^ 4) ^ 3 - 3 * x * (1 - 5 * x ^ 4) =
      (15 * (x ^ 2 - 1 / 5) ^ 2 + 6 * (x - 1 / 4) ^ 2 + 1 / 40) +
      (15 * x ^ 5 + 75 * x ^ 8 + 125 * x ^ 12) by ring]
  have h2 : 3 * x * (5 * x ^ 4 - 1) ≤ (1 + 5 * x ^ 4) ^ 3 := by
    have hq1 : 0 ≤ 5 * (x ^ 2 - 1 / 5) ^ 2 + 2 * (x - 1 / 4) ^ 2 + 27 / 40 := by positivity
    have hq2 : 0 ≤ 15 * x ^ 4 * (5 * (x ^ 2 - 1 / 5) ^ 2 + 2 * (x - 1 / 4) ^ 2 + 27 / 40) := by positivity
    have hq3 : 0 ≤ 1 + 3 * x + 125 * x ^ 12 := by positivity
    linarith [show (1 + 5 * x ^ 4) ^ 3 - 3 * x * (5 * x ^ 4 - 1) =
      (1 + 3 * x + 125 * x ^ 12) +
      15 * x ^ 4 * (5 * (x ^ 2 - 1 / 5) ^ 2 + 2 * (x - 1 / 4) ^ 2 + 27 / 40) by ring]
  rcases le_total 0 (1 - 5 * x ^ 4) with hpos | hneg
  · rw [abs_of_nonneg hpos]; linarith
  · rw [abs_of_nonpos hneg]; linarith

lemma phi'_lip_two (a b : ℝ) : |phi' a - phi' b| ≤ 2 * |a - b| := by
  rcases eq_or_ne a b with rfl | hne
  · simp
  · rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hcont : ContinuousOn phi' (Set.Icc a b) :=
        fun x _ => (hasDerivAt_phi' x).continuousAt.continuousWithinAt
      obtain ⟨ξ, _, hξ⟩ := exists_hasDerivAt_eq_slope phi' phi'' hlt hcont
        (fun x _ => hasDerivAt_phi' x)
      have hba : b - a ≠ 0 := sub_ne_zero.mpr hlt.ne'
      have heq : phi' b - phi' a = phi'' ξ * (b - a) := ((eq_div_iff hba).mp hξ).symm
      rw [← abs_neg, neg_sub, heq, abs_mul, ← abs_neg (a - b), neg_sub]
      exact mul_le_mul_of_nonneg_right (abs_phi''_le_two ξ) (abs_nonneg _)
    · have hcont : ContinuousOn phi' (Set.Icc b a) :=
        fun x _ => (hasDerivAt_phi' x).continuousAt.continuousWithinAt
      obtain ⟨ξ, _, hξ⟩ := exists_hasDerivAt_eq_slope phi' phi'' hlt hcont
        (fun x _ => hasDerivAt_phi' x)
      have hab : a - b ≠ 0 := sub_ne_zero.mpr hlt.ne'
      have heq : phi' a - phi' b = phi'' ξ * (a - b) := ((eq_div_iff hab).mp hξ).symm
      rw [heq, abs_mul]
      exact mul_le_mul_of_nonneg_right (abs_phi''_le_two ξ) (abs_nonneg _)

lemma phi_taylor_rem_one (a b : ℝ) :
    |phi b - phi a - phi' a * (b - a)| ≤ (b - a) ^ 2 := by
  let u := b - a
  let R := fun t : ℝ => phi (a + t * u) - phi' a * (t * u)
  let R' := fun t : ℝ => (phi' (a + t * u) - phi' a) * u
  have hR : ∀ t, HasDerivAt R (R' t) t := by
    intro t
    dsimp only [R, R']
    have hm := (hasDerivAt_id' t).mul_const u
    rw [sub_mul]
    simpa using! ((hasDerivAt_phi _).comp t (hm.const_add a)).sub (hm.const_mul (phi' a))
  have hd (t : ℝ) (ht : 0 ≤ t) : |R' t| ≤ 2 * t * u ^ 2 := by
    have hh := mul_le_mul_of_nonneg_right (phi'_lip_two (a + t * u) a) (abs_nonneg u)
    dsimp only [R']
    rw [abs_mul]
    rw [add_sub_cancel_left, abs_mul, abs_of_nonneg ht] at hh
    exact hh.trans_eq (by rw [← sq_abs u]; ring)
  have hle (e : ℝ) (he : |e| = 1) : e * (R 1 - R 0) ≤ u ^ 2 := by
    let G := fun t : ℝ => t ^ 2 * u ^ 2 - e * R t
    have hG : ∀ t, HasDerivAt G (2 * t * u ^ 2 - e * R' t) t := by
      intro t
      convert (((hasDerivAt_id' t).pow 2).mul_const (u ^ 2)).sub ((hR t).const_mul e) using 1
      ring
    have hmono : MonotoneOn G (Set.Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici _)
        (fun t _ => (hG t).continuousAt.continuousWithinAt)
        (fun t _ => (hG t).differentiableAt.differentiableWithinAt) ?_
      intro t ht
      rw [(hG t).deriv]
      have he' := le_abs_self (e * R' t)
      rw [abs_mul, he, one_mul] at he'
      exact sub_nonneg.mpr (he'.trans (hd t (interior_subset ht)))
    have h := hmono (show (0 : ℝ) ∈ Set.Ici 0 by simp) (show (1 : ℝ) ∈ Set.Ici 0 by simp) zero_le_one
    dsimp only [G] at h
    linarith only [h]
  have h1 := hle 1 (by norm_num)
  have h2 := hle (-1) (by norm_num)
  simp only [R, u, one_mul, zero_mul, mul_zero, add_zero, sub_zero, add_sub_cancel] at h1 h2
  rw [abs_le]
  constructor <;> linarith only [h1, h2]

lemma nsFun_taylor_rem_five (W : FieldT)
    (hW : ∀ t : ISet, |vFun t * W t| ≤ 3 ∧ |(1 - vFun t) * W t| ≤ 12 / 25) (t : ISet) :
    |nsFun W t - nsFun WStarField t - phiStar t * (W t - WStarField t)| ≤
      5 * (W t - WStarField t) ^ 2 := by
  dsimp only [nsFun]
  obtain ⟨h1, h2⟩ := hW t
  obtain ⟨hs1, hs2⟩ := WStar_box t
  rw [srcFun_untrimmed t (W t) h1 h2, srcFun_untrimmed t (WStarField t) (by linarith) (by linarith)]
  by_cases hv0 : vFun t = 0
  · simp [hv0, phiStar]; positivity
  · rw [ite_eq_right hv0, ite_eq_right hv0]
    have hphi_eq : phiStar t = (5 / vFun t) * phi' (vFun t * WStarField t) := by
      dsimp only [phiStar, phi']
      rw [wFun_v_WStar t]
      have hden1 : 1 + 5 * (vFun t) ^ 4 * (yStarField t) ^ 4 ≠ 0 := by positivity
      have hden2 : 1 + 5 * (vFun t * yStarField t) ^ 4 ≠ 0 := by positivity
      field_simp [hv0, hden1, hden2]; ring
    rw [hphi_eq]
    have hfac : 5 / (vFun t) ^ 2 * (wFun (vFun t * W t)) ^ 3 -
        5 / (vFun t) ^ 2 * (wFun (vFun t * WStarField t)) ^ 3 -
        5 / vFun t * phi' (vFun t * WStarField t) * (W t - WStarField t) =
        (5 / (vFun t) ^ 2) * (phi (vFun t * W t) - phi (vFun t * WStarField t) -
          phi' (vFun t * WStarField t) * (vFun t * W t - vFun t * WStarField t)) := by
      dsimp only [phi]; field_simp [hv0]
    rw [hfac, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 5 / (vFun t) ^ 2)]
    have htay := phi_taylor_rem_one (vFun t * WStarField t) (vFun t * W t)
    have hmul := mul_le_mul_of_nonneg_left htay (by positivity : (0 : ℝ) ≤ 5 / (vFun t) ^ 2)
    have hsimp : 5 / (vFun t) ^ 2 * (vFun t * W t - vFun t * WStarField t) ^ 2 =
        5 * (W t - WStarField t) ^ 2 := by
      have hv2 : (vFun t) ^ 2 ≠ 0 := pow_ne_zero 2 hv0
      rw [← mul_sub, mul_pow,
        show 5 / (vFun t) ^ 2 * ((vFun t) ^ 2 * (W t - WStarField t) ^ 2) =
          (vFun t) ^ 2 / (vFun t) ^ 2 * (5 * (W t - WStarField t) ^ 2) by ring,
        div_self hv2, one_mul]
    linarith

/-! ### Section 2: Singularity-Free Hardy + Agmon L4 Bound -/

private lemma continuous_sum_finset {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun θ => ∑ i ∈ s, f i θ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp; exact continuous_const
  | @insert x s hx ih =>
    have h1 : (fun θ => ∑ i ∈ insert x s, f i θ) = fun θ => f x θ + ∑ i ∈ s, f i θ := by
      ext θ; exact Finset.sum_insert hx
    rw [h1]
    exact (hf x (Finset.mem_insert_self x s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma intervalIntegral_finset_sum_cont {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Continuous (f i)) (a b : ℝ) :
    (∫ θ in a..b, ∑ i ∈ s, f i θ) = ∑ i ∈ s, ∫ θ in a..b, f i θ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    have h1 : (fun θ => ∑ i ∈ insert x s, f i θ) = fun θ => f x θ + ∑ i ∈ s, f i θ := by
      ext θ; exact Finset.sum_insert hx
    have hcx : Continuous (f x) := hf x (Finset.mem_insert_self x s)
    have hcs : Continuous (fun θ => ∑ i ∈ s, f i θ) :=
      continuous_sum_finset s f fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [h1, intervalIntegral.integral_add (hcx.intervalIntegrable a b) (hcs.intervalIntegrable a b),
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)), Finset.sum_insert hx]

private lemma intervalIntegral_sq_sin_sum (c : ℕ → ℝ) (M : ℕ) :
    ∫ θ in (0 : ℝ)..Real.pi, (∑ k ∈ Finset.range M, c k * Real.sin (((k : ℝ) + 1) * θ)) ^ 2 =
      (Real.pi / 2) * ∑ k ∈ Finset.range M, (c k) ^ 2 := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hrew : (fun θ : ℝ => (∑ k ∈ Finset.range M, c k * Real.sin (((k : ℝ) + 1) * θ)) ^ 2) =
      fun θ => ∑ k ∈ Finset.range M, ∑ j ∈ Finset.range M,
        (c k * c j) * (Real.sin (((k : ℝ) + 1) * θ) * Real.sin (((j : ℝ) + 1) * θ)) := by
    ext θ; rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
  rw [hrew, intervalIntegral_finset_sum_cont _ _ (fun k _ => by fun_prop)]
  have hinner (k : ℕ) :
      (∫ θ in (0 : ℝ)..Real.pi, ∑ j ∈ Finset.range M,
        (c k * c j) * (Real.sin (((k : ℝ) + 1) * θ) * Real.sin (((j : ℝ) + 1) * θ))) =
      ∑ j ∈ Finset.range M, (c k * c j) *
        ∫ θ in (0 : ℝ)..Real.pi, Real.sin (((k : ℝ) + 1) * θ) * Real.sin (((j : ℝ) + 1) * θ) := by
    rw [intervalIntegral_finset_sum_cont _ _ (fun j _ => by fun_prop)]
    refine Finset.sum_congr rfl fun j _ => intervalIntegral.integral_const_mul _ _
  simp_rw [hinner]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hterm (j : ℕ) :
      (∫ θ in (0 : ℝ)..Real.pi, Real.sin (((k : ℝ) + 1) * θ) * Real.sin (((j : ℝ) + 1) * θ)) =
      if k = j then Real.pi / 2 else 0 := by
    have h := integral_sin_mul_sin k j
    split_ifs with hkj
    · rw [ite_eq_left hkj] at h
      have hmul := congrArg (Real.pi / 2 * ·) h
      rw [← mul_assoc, show Real.pi / 2 * (2 / Real.pi) = 1 by field_simp [hpi], one_mul, mul_one] at hmul
      exact hmul
    · rw [ite_eq_right hkj] at h
      have hpos : (2 / Real.pi) ≠ 0 := by positivity
      exact (mul_eq_zero.mp h).resolve_left hpos
  simp_rw [hterm]
  rw [Finset.sum_eq_single k]
  · simp [sq]; ring
  · intro j _ hjk; rw [ite_eq_right hjk.symm, mul_zero]
  · intro hnot; exact absurd hk hnot

private lemma intervalIntegral_sq_cos_sum (a : ℕ → ℝ) (M : ℕ) :
    ∫ θ in (0 : ℝ)..Real.pi, (∑ k ∈ Finset.range M, a k * Real.cos (((k : ℝ) + 1) * θ)) ^ 2 =
      (Real.pi / 2) * ∑ k ∈ Finset.range M, (a k) ^ 2 := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hrew : (fun θ : ℝ => (∑ k ∈ Finset.range M, a k * Real.cos (((k : ℝ) + 1) * θ)) ^ 2) =
      fun θ => ∑ k ∈ Finset.range M, ∑ j ∈ Finset.range M,
        (a k * a j) * (Real.cos (((k : ℝ) + 1) * θ) * Real.cos (((j : ℝ) + 1) * θ)) := by
    ext θ; rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
  rw [hrew, intervalIntegral_finset_sum_cont _ _ (fun k _ => by fun_prop)]
  have hinner (k : ℕ) :
      (∫ θ in (0 : ℝ)..Real.pi, ∑ j ∈ Finset.range M,
        (a k * a j) * (Real.cos (((k : ℝ) + 1) * θ) * Real.cos (((j : ℝ) + 1) * θ))) =
      ∑ j ∈ Finset.range M, (a k * a j) *
        ∫ θ in (0 : ℝ)..Real.pi, Real.cos (((k : ℝ) + 1) * θ) * Real.cos (((j : ℝ) + 1) * θ) := by
    rw [intervalIntegral_finset_sum_cont _ _ (fun j _ => by fun_prop)]
    refine Finset.sum_congr rfl fun j _ => intervalIntegral.integral_const_mul _ _
  simp_rw [hinner]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hterm (j : ℕ) :
      (∫ θ in (0 : ℝ)..Real.pi, Real.cos (((k : ℝ) + 1) * θ) * Real.cos (((j : ℝ) + 1) * θ)) =
      if k = j then Real.pi / 2 else 0 := by
    have h := integral_cos_mul_cos k j
    split_ifs with hkj
    · rw [ite_eq_left hkj] at h
      have hmul := congrArg (Real.pi / 2 * ·) h
      rw [← mul_assoc, show Real.pi / 2 * (2 / Real.pi) = 1 by field_simp [hpi], one_mul, mul_one] at hmul
      exact hmul
    · rw [ite_eq_right hkj] at h
      have hpos : (2 / Real.pi) ≠ 0 := by positivity
      exact (mul_eq_zero.mp h).resolve_left hpos
  simp_rw [hterm]
  rw [Finset.sum_eq_single k]
  · simp [sq]; ring
  · intro j _ hjk; rw [ite_eq_right hjk.symm, mul_zero]
  · intro hnot; exact absurd hk hnot

private lemma intervalIntegral_cs {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    (∫ θ in (0 : ℝ)..Real.pi, |f θ| * |g θ|) ^ 2 ≤
      (∫ θ in (0 : ℝ)..Real.pi, (f θ) ^ 2) * (∫ θ in (0 : ℝ)..Real.pi, (g θ) ^ 2) := by
  have hquad : ∀ t : ℝ, 0 ≤ (∫ θ in (0 : ℝ)..Real.pi, (f θ) ^ 2) * (t * t) +
      (2 * ∫ θ in (0 : ℝ)..Real.pi, |f θ| * |g θ|) * t +
      (∫ θ in (0 : ℝ)..Real.pi, (g θ) ^ 2) := by
    intro t
    have hnn : 0 ≤ ∫ θ in (0 : ℝ)..Real.pi, (t * |f θ| + |g θ|) ^ 2 :=
      intervalIntegral.integral_nonneg Real.pi_pos.le fun θ _ => sq_nonneg _
    have hrew : (fun θ : ℝ => (t * |f θ| + |g θ|) ^ 2) =
        fun θ => ((t * t) * (f θ) ^ 2 + (2 * t) * (|f θ| * |g θ|)) + (g θ) ^ 2 := by
      ext θ; rw [add_sq, mul_pow, sq_abs, sq_abs]; ring
    rw [hrew,
      intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hnn
    linarith
  have hd := discrim_le_zero hquad
  unfold discrim at hd
  linarith

set_option maxHeartbeats 1600000 in
private lemma finite_poly_l4_bound (c : ℕ → ℝ) (M : ℕ) :
    let uM : ℝ → ℝ := fun θ => ∑ k ∈ Finset.range M, c k * UFun k (cosI θ)
    let A0M : ℝ := ∑ k ∈ Finset.range M, (c k) ^ 2
    let A2M : ℝ := ∑ k ∈ Finset.range M, ((k : ℝ) + 1) ^ 2 * (c k) ^ 2
    (2 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, (uM θ) ^ 4 * (Real.sin θ) ^ 2 ≤
      2 * Real.pi * Real.sqrt (A0M * A2M) * A2M := by
  intro uM A0M A2M
  let gM : ℝ → ℝ := fun θ => ∑ k ∈ Finset.range M, c k * Real.sin (((k : ℝ) + 1) * θ)
  let gM' : ℝ → ℝ := fun θ => ∑ k ∈ Finset.range M, ((k : ℝ) + 1) * c k * Real.cos (((k : ℝ) + 1) * θ)
  let uM' : ℝ → ℝ := fun θ => ∑ k ∈ Finset.range M,
    c k * ((Polynomial.derivative (Polynomial.Chebyshev.U ℝ (k : ℤ))).eval (Real.cos θ) * (-Real.sin θ))
  have hgM_eq (θ : ℝ) : gM θ = uM θ * Real.sin θ := by
    dsimp only [gM, uM]; rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_assoc, U_cos_mul_sin]
  have hgM_deriv (θ : ℝ) : HasDerivAt gM (gM' θ) θ := by
    dsimp only [gM, gM']
    have hsum := HasDerivAt.fun_sum (u := Finset.range M)
      (A := fun k θ => c k * Real.sin (((k : ℝ) + 1) * θ))
      (A' := fun k => ((k : ℝ) + 1) * c k * Real.cos (((k : ℝ) + 1) * θ))
      (x := θ) fun k _ => by
        have hlin : HasDerivAt (fun t : ℝ => ((k : ℝ) + 1) * t) ((k : ℝ) + 1) θ := by
          simpa using (hasDerivAt_id θ).const_mul ((k : ℝ) + 1)
        have hsin := (Real.hasDerivAt_sin (((k : ℝ) + 1) * θ)).comp θ hlin
        exact (hsin.const_mul (c k)).congr_deriv (by ring)
    exact hsum
  have huM_deriv (θ : ℝ) : HasDerivAt uM (uM' θ) θ := by
    dsimp only [uM, uM']
    have hsum := HasDerivAt.fun_sum (u := Finset.range M)
      (A := fun k θ => c k * UFun k (cosI θ))
      (A' := fun k => c k * ((Polynomial.derivative (Polynomial.Chebyshev.U ℝ (k : ℤ))).eval (Real.cos θ) * (-Real.sin θ)))
      (x := θ) fun k _ => by
        have hp := (Polynomial.Chebyshev.U ℝ (k : ℤ)).hasDerivAt (Real.cos θ)
        have hcomp := hp.comp θ (Real.hasDerivAt_cos θ)
        exact hcomp.const_mul (c k)
    exact hsum
  have hgM'_eq (θ : ℝ) : gM' θ = uM' θ * Real.sin θ + uM θ * Real.cos θ := by
    have hprod : HasDerivAt (fun t => uM t * Real.sin t) (uM' θ * Real.sin θ + uM θ * Real.cos θ) θ :=
      (huM_deriv θ).mul (Real.hasDerivAt_sin θ)
    have hfun : gM = fun t => uM t * Real.sin t := funext hgM_eq
    rw [← hfun] at hprod
    exact (hgM_deriv θ).unique hprod
  have hgM_zero : gM 0 = 0 := by dsimp only [gM]; simp
  have hgM_pi : gM Real.pi = 0 := by
    dsimp only [gM]
    refine Finset.sum_eq_zero fun k _ => ?_
    have h1 : ((k : ℝ) + 1) * Real.pi = ((k + 1 : ℕ) : ℝ) * Real.pi := by push_cast; ring
    rw [h1, Real.sin_nat_mul_pi, mul_zero]
  have hcont_gM : Continuous gM := by dsimp only [gM]; fun_prop
  have hcont_gM' : Continuous gM' := by dsimp only [gM']; fun_prop
  have hcont_uM : Continuous uM := by
    dsimp only [uM]
    have h1 : ∀ k : ℕ, Continuous (fun θ : ℝ => c k * UFun k (cosI θ)) :=
      fun k => continuous_const.mul ((continuous_U k).comp continuous_cosI)
    fun_prop
  have hcont_uM' : Continuous uM' := by
    dsimp only [uM']
    have h1 : ∀ k : ℕ, Continuous (fun θ : ℝ =>
        c k * ((Polynomial.derivative (Polynomial.Chebyshev.U ℝ (k : ℤ))).eval (Real.cos θ) * (-Real.sin θ))) :=
      fun k => continuous_const.mul (((Polynomial.continuous _).comp Real.continuous_cos).mul Real.continuous_sin.neg)
    fun_prop
  -- Agmon bound: (gM θ)^2 ≤ (π / 2) * sqrt (A0M * A2M) for θ ∈ [0, π]
  have hgM_sq_int : (∫ θ in (0 : ℝ)..Real.pi, (gM θ) ^ 2) = (Real.pi / 2) * A0M :=
    intervalIntegral_sq_sin_sum c M
  have hgM'_sq_int : (∫ θ in (0 : ℝ)..Real.pi, (gM' θ) ^ 2) = (Real.pi / 2) * A2M := by
    have h := intervalIntegral_sq_cos_sum (fun k => ((k : ℝ) + 1) * c k) M
    convert h using 2
    refine Finset.sum_congr rfl fun k _ => by ring
  have hAgmon (θ : ℝ) (hθ : θ ∈ Set.Icc 0 Real.pi) :
      (gM θ) ^ 2 ≤ (Real.pi / 2) * Real.sqrt (A0M * A2M) := by
    have hsq_deriv (t : ℝ) : HasDerivAt (fun s => (gM s) ^ 2) (2 * gM t * gM' t) t := by
      convert (hgM_deriv t).pow 2 using 1; ring
    have hL : (gM θ) ^ 2 = ∫ t in (0 : ℝ)..θ, 2 * gM t * gM' t := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hsq_deriv t)
        (Continuous.intervalIntegrable (by fun_prop) _ _), hgM_zero]; ring
    have hR : -(gM θ) ^ 2 = ∫ t in θ..Real.pi, 2 * gM t * gM' t := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hsq_deriv t)
        (Continuous.intervalIntegrable (by fun_prop) _ _), hgM_pi]; ring
    have hL_le : (gM θ) ^ 2 ≤ ∫ t in (0 : ℝ)..θ, 2 * (|gM t| * |gM' t|) := by
      rw [hL]
      refine intervalIntegral.integral_mono_on hθ.1
        (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _) fun t _ => ?_
      have h1 := le_abs_self (gM t * gM' t)
      rw [abs_mul] at h1; linarith
    have hR_le : (gM θ) ^ 2 ≤ ∫ t in θ..Real.pi, 2 * (|gM t| * |gM' t|) := by
      have hneg : (gM θ) ^ 2 = ∫ t in θ..Real.pi, -(2 * gM t * gM' t) := by
        rw [intervalIntegral.integral_neg, ← hR]; ring
      rw [hneg]
      refine intervalIntegral.integral_mono_on hθ.2
        (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _) fun t _ => ?_
      have h1 := neg_le_abs (gM t * gM' t)
      rw [abs_mul] at h1; linarith
    have hcabs : Continuous (fun t : ℝ => 2 * (|gM t| * |gM' t|)) := by fun_prop
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (a := (0 : ℝ)) (b := θ) (c := Real.pi)
      (hcabs.intervalIntegrable (μ := volume) 0 θ) (hcabs.intervalIntegrable (μ := volume) θ Real.pi)
    simp_rw [intervalIntegral.integral_const_mul] at hadd hL_le hR_le
    have hcomb : (gM θ) ^ 2 ≤ ∫ t in (0 : ℝ)..Real.pi, |gM t| * |gM' t| := by linarith only [hadd, hL_le, hR_le]
    have hcs := intervalIntegral_cs hcont_gM hcont_gM'
    rw [hgM_sq_int, hgM'_sq_int] at hcs
    have hA0_nn : 0 ≤ A0M := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hA2_nn : 0 ≤ A2M := Finset.sum_nonneg fun _ _ => by positivity
    have hsq_le : (∫ t in (0 : ℝ)..Real.pi, |gM t| * |gM' t|) ^ 2 ≤
        ((Real.pi / 2) * Real.sqrt (A0M * A2M)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (mul_nonneg hA0_nn hA2_nn)]
      linarith
    have hint_nn : 0 ≤ ∫ t in (0 : ℝ)..Real.pi, |gM t| * |gM' t| :=
      intervalIntegral.integral_nonneg Real.pi_pos.le fun t _ => by positivity
    have hrhs_nn : 0 ≤ (Real.pi / 2) * Real.sqrt (A0M * A2M) := by positivity
    nlinarith
  -- Singularity-free Hardy bound: (2 / π) * ∫_0^π uM^2 ≤ 4 * A2M
  have hHardy : (2 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, (uM θ) ^ 2 ≤ 4 * A2M := by
    let FM : ℝ → ℝ := fun θ => (uM θ) ^ 2 * Real.sin θ * Real.cos θ
    let FM' : ℝ → ℝ := fun θ => 2 * uM θ * uM' θ * Real.sin θ * Real.cos θ +
      (uM θ) ^ 2 * (Real.cos θ) ^ 2 - (uM θ) ^ 2 * (Real.sin θ) ^ 2
    have hFM_deriv (θ : ℝ) : HasDerivAt FM (FM' θ) θ := by
      dsimp only [FM, FM']
      have h1 := ((huM_deriv θ).pow 2).mul (Real.hasDerivAt_sin θ)
      have h2 := h1.mul (Real.hasDerivAt_cos θ)
      exact h2.congr_deriv (by simp only [Pi.pow_apply, Pi.mul_apply]; ring)
    have hFM_int : (∫ θ in (0 : ℝ)..Real.pi, FM' θ) = 0 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hFM_deriv θ)
        (Continuous.intervalIntegrable (by dsimp only [FM']; fun_prop) _ _)]
      dsimp only [FM]; simp [Real.sin_zero, Real.sin_pi]
    have hpt (θ : ℝ) : (uM θ) ^ 2 ≤ 4 * (gM' θ) ^ 2 - 2 * FM' θ := by
      rw [hgM'_eq θ]
      dsimp only [FM']
      have hsc : (Real.sin θ) ^ 2 + (Real.cos θ) ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
      have hsq1 : 0 ≤ (2 * uM' θ * Real.sin θ + uM θ * Real.cos θ) ^ 2 := sq_nonneg _
      have hsq2 : 0 ≤ (uM θ) ^ 2 * (Real.sin θ) ^ 2 := by positivity
      have hid : 4 * (uM' θ * Real.sin θ + uM θ * Real.cos θ) ^ 2 -
          2 * (2 * uM θ * uM' θ * Real.sin θ * Real.cos θ +
            (uM θ) ^ 2 * (Real.cos θ) ^ 2 - (uM θ) ^ 2 * (Real.sin θ) ^ 2) - (uM θ) ^ 2 =
          (2 * uM' θ * Real.sin θ + uM θ * Real.cos θ) ^ 2 + (uM θ) ^ 2 * (Real.sin θ) ^ 2 +
            (uM θ) ^ 2 * (((Real.sin θ) ^ 2 + (Real.cos θ) ^ 2) - 1) := by ring
      rw [hsc] at hid; linarith
    have hcu2 : Continuous (fun θ : ℝ => (uM θ) ^ 2) := by fun_prop
    have hcrhs : Continuous (fun θ : ℝ => 4 * (gM' θ) ^ 2 - 2 * FM' θ) := by dsimp only [FM']; fun_prop
    have hint := intervalIntegral.integral_mono_on Real.pi_pos.le
      (hcu2.intervalIntegrable (μ := volume) 0 Real.pi)
      (hcrhs.intervalIntegrable (μ := volume) 0 Real.pi) fun θ _ => hpt θ
    rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by dsimp only [FM']; fun_prop) _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      hgM'_sq_int, hFM_int] at hint
    have hmul := mul_le_mul_of_nonneg_left hint (by positivity : (0 : ℝ) ≤ 2 / Real.pi)
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hsimp : (2 / Real.pi) * (4 * (Real.pi / 2 * A2M) - 2 * 0) = 4 * A2M := by
      field_simp [hpi]; ring
    linarith
  -- Combine Agmon and Hardy
  have hpt4 (θ : ℝ) (hθ : θ ∈ Set.Icc 0 Real.pi) :
      (uM θ) ^ 4 * (Real.sin θ) ^ 2 ≤ ((Real.pi / 2) * Real.sqrt (A0M * A2M)) * (uM θ) ^ 2 := by
    have heq : (uM θ) ^ 4 * (Real.sin θ) ^ 2 = (gM θ) ^ 2 * (uM θ) ^ 2 := by
      rw [hgM_eq θ]; ring
    rw [heq]
    exact mul_le_mul_of_nonneg_right (hAgmon θ hθ) (sq_nonneg _)
  have hc_lhs : Continuous (fun θ : ℝ => (uM θ) ^ 4 * (Real.sin θ) ^ 2) := by fun_prop
  have hc_rhs : Continuous (fun θ : ℝ => ((Real.pi / 2) * Real.sqrt (A0M * A2M)) * (uM θ) ^ 2) := by fun_prop
  have hint4 := intervalIntegral.integral_mono_on Real.pi_pos.le
    (hc_lhs.intervalIntegrable (μ := volume) 0 Real.pi)
    (hc_rhs.intervalIntegrable (μ := volume) 0 Real.pi) hpt4
  rw [intervalIntegral.integral_const_mul] at hint4
  have hmul := mul_le_mul_of_nonneg_left hint4 (by positivity : (0 : ℝ) ≤ 2 / Real.pi)
  have hprod : (2 / Real.pi) * ((Real.pi / 2 * Real.sqrt (A0M * A2M)) * ∫ θ in (0 : ℝ)..Real.pi, (uM θ) ^ 2) =
      (Real.pi / 2 * Real.sqrt (A0M * A2M)) * ((2 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, (uM θ) ^ 2) := by ring
  rw [hprod] at hmul
  have hle2 := mul_le_mul_of_nonneg_left hHardy (by positivity : (0 : ℝ) ≤ Real.pi / 2 * Real.sqrt (A0M * A2M))
  exact le_trans hmul (le_trans hle2 (le_of_eq (by ring)))

set_option maxHeartbeats 1600000 in
lemma field_l4_bound (h : FieldT)
    (hc2 : Summable (fun k : ℕ => ((k : ℝ) + 1) ^ 2 * (cfFun h k) ^ 2))
    (hA2 : (∑' k : ℕ, ((k : ℝ) + 1) ^ 2 * (cfFun h k) ^ 2) ≤ 36 * (∫ t : ISet, (h t) ^ 2 ∂mu)) :
    (∫ t : ISet, (h t) ^ 4 ∂mu) ≤ 1360 * (∫ t : ISet, (h t) ^ 2 ∂mu) ^ 2 := by
  set c : ℕ → ℝ := fun k => cfFun h k
  set A0 : ℝ := ∫ t : ISet, (h t) ^ 2 ∂mu
  set A2 : ℝ := ∑' k : ℕ, ((k : ℝ) + 1) ^ 2 * (c k) ^ 2
  have hA0_nn : 0 ≤ A0 := integral_nonneg fun _ => sq_nonneg _
  have hA2_nn : 0 ≤ A2 := tsum_nonneg fun _ => by positivity
  have hP := parseval_field h
  have hA0_eq : (∑' k : ℕ, (c k) ^ 2) = A0 := hP.2
  have hsum_abs : Summable (fun k : ℕ => |c k|) := by
    have hinv2 : Summable (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1) ^ 2) := by
      have h1 : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) :=
        Real.summable_one_div_nat_pow.mpr one_lt_two
      have hsh := (summable_nat_add_iff 1).mpr h1
      refine hsh.congr fun n => ?_; push_cast; rfl
    refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun k => ?_) ((hc2.add hinv2).mul_left (1 / 2))
    have hpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hsq : 0 ≤ (((k : ℝ) + 1) * |c k| - 1 / ((k : ℝ) + 1)) ^ 2 := sq_nonneg _
    have hmul : ((k : ℝ) + 1) * |c k| * (1 / ((k : ℝ) + 1)) = |c k| := by field_simp [hpos.ne']
    have hexp : (((k : ℝ) + 1) * |c k| - 1 / ((k : ℝ) + 1)) ^ 2 =
        ((k : ℝ) + 1) ^ 2 * (c k) ^ 2 - 2 * |c k| + 1 / ((k : ℝ) + 1) ^ 2 := by
      rw [sub_sq, mul_pow, sq_abs, one_div_pow]; linarith [hmul]
    linarith
  let gM : ℕ → ℝ → ℝ := fun M θ => ∑ k ∈ Finset.range M, c k * Real.sin (((k : ℝ) + 1) * θ)
  let uM : ℕ → ℝ → ℝ := fun M θ => ∑ k ∈ Finset.range M, c k * UFun k (cosI θ)
  let gInf : ℝ → ℝ := fun θ => ∑' k : ℕ, c k * Real.sin (((k : ℝ) + 1) * θ)
  have hgM_tend (θ : ℝ) : Tendsto (fun M => gM M θ) atTop (nhds (gInf θ)) := by
    have hsum : Summable (fun k : ℕ => c k * Real.sin (((k : ℝ) + 1) * θ)) := by
      refine Summable.of_norm_bounded hsum_abs fun k => ?_
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
    exact hsum.hasSum.tendsto_sum_nat
  have hgM_bd (M : ℕ) (θ : ℝ) : |gM M θ| ≤ ∑' k : ℕ, |c k| := by
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    refine le_trans (Finset.sum_le_sum fun k _ => ?_) (hsum_abs.sum_le_tsum (Finset.range M) fun _ _ => abs_nonneg _)
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
  -- Show gInf θ = h (cosI θ) * sin θ for a.e. θ ∈ Ioc 0 π via dominated convergence
  have hl2_zero : (∫ θ in Set.Ioc (0 : ℝ) Real.pi, (gInf θ - h (cosI θ) * Real.sin θ) ^ 2) = 0 := by
    let B : ℝ := (∑' k : ℕ, |c k|) + ‖h‖
    have hB_nn : 0 ≤ B := add_nonneg (tsum_nonneg fun _ => abs_nonneg _) (norm_nonneg h)
    have htend_int : Tendsto (fun M => ∫ θ in (0 : ℝ)..Real.pi, (gM M θ - h (cosI θ) * Real.sin θ) ^ 2)
        atTop (nhds (∫ θ in (0 : ℝ)..Real.pi, (gInf θ - h (cosI θ) * Real.sin θ) ^ 2)) := by
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => B ^ 2)
        (Filter.Eventually.of_forall fun M => (Continuous.aestronglyMeasurable (by
          have hc1 : Continuous (gM M) := by dsimp only [gM]; fun_prop
          have hc2' : Continuous (fun θ => h (cosI θ) * Real.sin θ) :=
            (h.continuous.comp continuous_cosI).mul Real.continuous_sin
          exact (hc1.sub hc2').pow 2)))
        (Filter.Eventually.of_forall fun M => Filter.Eventually.of_forall fun θ _ => ?_)
        intervalIntegrable_const
        (Filter.Eventually.of_forall fun θ _ => ((hgM_tend θ).sub tendsto_const_nhds).pow 2)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have h1 : |gM M θ - h (cosI θ) * Real.sin θ| ≤ B := by
        have hh : |h (cosI θ) * Real.sin θ| ≤ ‖h‖ := by
          rw [abs_mul]
          have hle := ContinuousMap.norm_coe_le_norm h (cosI θ)
          rw [Real.norm_eq_abs] at hle
          exact le_trans (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)) hle
        exact le_trans (abs_sub _ _) (add_le_add (hgM_bd M θ) hh)
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    have htend_zero : Tendsto (fun M => ∫ θ in (0 : ℝ)..Real.pi, (gM M θ - h (cosI θ) * Real.sin θ) ^ 2)
        atTop (nhds 0) := by
      have heq_M (M : ℕ) : (∫ θ in (0 : ℝ)..Real.pi, (gM M θ - h (cosI θ) * Real.sin θ) ^ 2) =
          (Real.pi / 2) * (A0 - ∑ k ∈ Finset.range M, (c k) ^ 2) := by
        have hmu := integral_mu_eq (fun t : ISet => (h t - ∑ k ∈ Finset.range M, c k * UFun k t) ^ 2)
          (by
            have hc_sum : Continuous (fun t : ISet => ∑ k ∈ Finset.range M, c k * UFun k t) := by
              have h1 : ∀ k : ℕ, Continuous (fun t : ISet => c k * UFun k t) :=
                fun k => continuous_const.mul (continuous_U k)
              fun_prop
            exact (h.continuous.sub hc_sum).pow 2)
        rw [l2_sub_partial_sum h h.continuous M] at hmu
        have hrew : (fun θ : ℝ => (gM M θ - h (cosI θ) * Real.sin θ) ^ 2) =
            fun θ => (h (cosI θ) - ∑ k ∈ Finset.range M, c k * UFun k (cosI θ)) ^ 2 * (Real.sin θ) ^ 2 := by
          ext θ
          have hg_eq : gM M θ = (∑ k ∈ Finset.range M, c k * UFun k (cosI θ)) * Real.sin θ := by
            dsimp only [gM]; rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun k _ => by rw [mul_assoc, U_cos_mul_sin]
          rw [hg_eq]; ring
        rw [hrew]
        have hpi := Real.pi_ne_zero
        have hmul := congrArg (Real.pi / 2 * ·) hmu.symm
        field_simp [hpi] at hmul ⊢
        linarith
      simp_rw [heq_M]
      have hts := hP.1.hasSum.tendsto_sum_nat
      rw [hP.2] at hts
      have hsub := (tendsto_const_nhds (x := A0)).sub hts
      rw [sub_self] at hsub
      simpa using hsub.const_mul (Real.pi / 2)
    have h0 := tendsto_nhds_unique htend_int htend_zero
    rwa [intervalIntegral.integral_of_le Real.pi_pos.le] at h0
  have hae_eq : ∀ᵐ θ ∂volume.restrict (Set.Ioc (0 : ℝ) Real.pi), gInf θ = h (cosI θ) * Real.sin θ := by
    have hmeas_gInf : Measurable gInf := by
      have hm : ∀ M, Measurable (gM M) := fun M =>
        (by dsimp only [gM]; fun_prop : Continuous (gM M)).measurable
      exact measurable_of_tendsto_metrizable hm (tendsto_pi_nhds.mpr hgM_tend)
    have hbd_inf (θ : ℝ) : |gInf θ| ≤ ∑' k : ℕ, |c k| :=
      le_of_tendsto (hgM_tend θ).abs (Filter.Eventually.of_forall fun M => hgM_bd M θ)
    let B : ℝ := (∑' k : ℕ, |c k|) + ‖h‖
    have hint_sq : IntegrableOn (fun θ : ℝ => (gInf θ - h (cosI θ) * Real.sin θ) ^ 2) (Set.Ioc 0 Real.pi) volume := by
      refine Integrable.mono' (integrableOn_const (C := B ^ 2) (by simp : volume (Set.Ioc (0 : ℝ) Real.pi) ≠ ∞))
        ((hmeas_gInf.sub ((h.continuous.comp continuous_cosI).mul Real.continuous_sin).measurable).pow_const 2).aestronglyMeasurable
        (Filter.Eventually.of_forall fun θ => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have h1 : |gInf θ - h (cosI θ) * Real.sin θ| ≤ B := by
        have hh : |h (cosI θ) * Real.sin θ| ≤ ‖h‖ := by
          rw [abs_mul]
          have hle := ContinuousMap.norm_coe_le_norm h (cosI θ)
          rw [Real.norm_eq_abs] at hle
          exact le_trans (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)) hle
        exact le_trans (abs_sub _ _) (add_le_add (hbd_inf θ) hh)
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    have hae0 := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hint_sq).mp hl2_zero
    filter_upwards [hae0] with θ hθ
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hθ)
  -- Pointwise a.e. convergence uM M θ → h (cosI θ) on Ioc 0 π
  have hae_uM : ∀ᵐ θ ∂volume.restrict (Set.Ioc (0 : ℝ) Real.pi),
      Tendsto (fun M => ENNReal.ofReal ((uM M θ) ^ 4 * (Real.sin θ) ^ 2)) atTop
        (nhds (ENNReal.ofReal ((h (cosI θ)) ^ 4 * (Real.sin θ) ^ 2))) := by
    have hae_sin : ∀ᵐ θ ∂volume.restrict (Set.Ioc (0 : ℝ) Real.pi), Real.sin θ ≠ 0 := by
      rw [ae_restrict_iff' measurableSet_Ioc]
      have hpi_null : volume ({Real.pi} : Set ℝ) = 0 := volume_singleton
      filter_upwards [compl_mem_ae_iff.mpr hpi_null] with θ hne hmem
      have hlt : θ < Real.pi := lt_of_le_of_ne hmem.2 hne
      exact (Real.sin_pos_of_pos_of_lt_pi hmem.1 hlt).ne'
    filter_upwards [hae_eq, hae_sin] with θ hθ hsin
    have hu_tend : Tendsto (fun M => uM M θ) atTop (nhds (h (cosI θ))) := by
      have heqM (M : ℕ) : uM M θ = gM M θ / Real.sin θ := by
        have hg_eq : gM M θ = uM M θ * Real.sin θ := by
          dsimp only [gM, uM]; rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun k _ => by rw [mul_assoc, U_cos_mul_sin]
        rw [hg_eq, mul_div_cancel_right₀ _ hsin]
      simp_rw [heqM]
      have hlim : gInf θ / Real.sin θ = h (cosI θ) := by rw [hθ, mul_div_cancel_right₀ _ hsin]
      rw [← hlim]
      exact (hgM_tend θ).div_const (Real.sin θ)
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp ((hu_tend.pow 4).mul_const ((Real.sin θ) ^ 2))
  -- Apply Fatou's lemma on Ioc 0 π
  set C : ℝ := 432 * Real.pi * A0 ^ 2
  have hC_nn : 0 ≤ C := by positivity
  have hbound_M (M : ℕ) :
      (∫⁻ θ in Set.Ioc (0 : ℝ) Real.pi, ENNReal.ofReal ((uM M θ) ^ 4 * (Real.sin θ) ^ 2)) ≤
        ENNReal.ofReal ((Real.pi / 2) * C) := by
    have hcontM : Continuous (fun θ => (uM M θ) ^ 4 * (Real.sin θ) ^ 2) := by
      have hcu : Continuous (uM M) := by
        dsimp only [uM]
        have h1 : ∀ k : ℕ, Continuous (fun θ : ℝ => c k * UFun k (cosI θ)) :=
          fun k => continuous_const.mul ((continuous_U k).comp continuous_cosI)
        fun_prop
      exact (hcu.pow 4).mul (Real.continuous_sin.pow 2)
    have hintM : IntegrableOn (fun θ => (uM M θ) ^ 4 * (Real.sin θ) ^ 2) (Set.Ioc 0 Real.pi) volume :=
      (hcontM.intervalIntegrable 0 Real.pi).1
    rw [← ofReal_integral_eq_lintegral_ofReal hintM (Filter.Eventually.of_forall fun _ => by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← intervalIntegral.integral_of_le Real.pi_pos.le]
    have hfin := finite_poly_l4_bound c M
    have hA0M : (∑ k ∈ Finset.range M, (c k) ^ 2) ≤ A0 := by
      rw [← hA0_eq]; exact hP.1.sum_le_tsum (Finset.range M) fun _ _ => sq_nonneg _
    have hA2M : (∑ k ∈ Finset.range M, ((k : ℝ) + 1) ^ 2 * (c k) ^ 2) ≤ A2 :=
      hc2.sum_le_tsum (Finset.range M) fun _ _ => by positivity
    have hsqrt : Real.sqrt ((∑ k ∈ Finset.range M, (c k) ^ 2) *
        (∑ k ∈ Finset.range M, ((k : ℝ) + 1) ^ 2 * (c k) ^ 2)) ≤ 6 * A0 := by
      have hprod : (∑ k ∈ Finset.range M, (c k) ^ 2) *
          (∑ k ∈ Finset.range M, ((k : ℝ) + 1) ^ 2 * (c k) ^ 2) ≤ (6 * A0) ^ 2 := by
        have h1 := mul_le_mul hA0M hA2M (Finset.sum_nonneg fun _ _ => by positivity) hA0_nn
        nlinarith
      calc Real.sqrt _ ≤ Real.sqrt ((6 * A0) ^ 2) := Real.sqrt_le_sqrt hprod
        _ = 6 * A0 := Real.sqrt_sq (by positivity)
    have hC_ge : 2 * Real.pi * Real.sqrt ((∑ k ∈ Finset.range M, (c k) ^ 2) *
        (∑ k ∈ Finset.range M, ((k : ℝ) + 1) ^ 2 * (c k) ^ 2)) *
        (∑ k ∈ Finset.range M, ((k : ℝ) + 1) ^ 2 * (c k) ^ 2) ≤ C := by
      have h1 := mul_le_mul hsqrt (le_trans hA2M hA2) (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
      dsimp only [C]; linarith
    have hmul := mul_le_mul_of_nonneg_left (le_trans hfin hC_ge) (by positivity : (0 : ℝ) ≤ Real.pi / 2)
    have hpi := Real.pi_ne_zero
    have hcancel : (Real.pi / 2) * ((2 / Real.pi) *
        ∫ θ in (0 : ℝ)..Real.pi, (uM M θ) ^ 4 * (Real.sin θ) ^ 2) =
        ∫ θ in (0 : ℝ)..Real.pi, (uM M θ) ^ 4 * (Real.sin θ) ^ 2 := by field_simp [hpi]
    linarith
  have hfatou : (∫⁻ θ in Set.Ioc (0 : ℝ) Real.pi, ENNReal.ofReal ((h (cosI θ)) ^ 4 * (Real.sin θ) ^ 2)) ≤
      ENNReal.ofReal ((Real.pi / 2) * C) := by
    have hliminf_eq : (∫⁻ θ in Set.Ioc (0 : ℝ) Real.pi, ENNReal.ofReal ((h (cosI θ)) ^ 4 * (Real.sin θ) ^ 2)) =
        ∫⁻ θ in Set.Ioc (0 : ℝ) Real.pi,
          liminf (fun M => ENNReal.ofReal ((uM M θ) ^ 4 * (Real.sin θ) ^ 2)) atTop := by
      refine lintegral_congr_ae ?_
      filter_upwards [hae_uM] with θ hθ
      exact hθ.liminf_eq.symm
    rw [hliminf_eq]
    have hmeas (M : ℕ) : Measurable (fun θ : ℝ => ENNReal.ofReal ((uM M θ) ^ 4 * (Real.sin θ) ^ 2)) := by
      have hcu : Continuous (uM M) := by
        dsimp only [uM]
        have h1 : ∀ k : ℕ, Continuous (fun θ : ℝ => c k * UFun k (cosI θ)) :=
          fun k => continuous_const.mul ((continuous_U k).comp continuous_cosI)
        fun_prop
      exact (ENNReal.continuous_ofReal.comp ((hcu.pow 4).mul (Real.continuous_sin.pow 2))).measurable
    refine le_trans (lintegral_liminf_le hmeas) ?_
    exact liminf_le_of_frequently_le' (Filter.Frequently.of_forall hbound_M)
  have hcont_h4 : Continuous (fun θ : ℝ => (h (cosI θ)) ^ 4 * (Real.sin θ) ^ 2) :=
    ((h.continuous.comp continuous_cosI).pow 4).mul (Real.continuous_sin.pow 2)
  have hint_h4 : IntegrableOn (fun θ : ℝ => (h (cosI θ)) ^ 4 * (Real.sin θ) ^ 2) (Set.Ioc 0 Real.pi) volume :=
    (hcont_h4.intervalIntegrable 0 Real.pi).1
  rw [← ofReal_integral_eq_lintegral_ofReal hint_h4 (Filter.Eventually.of_forall fun _ => by positivity)] at hfatou
  have hle_R : (∫ θ in Set.Ioc (0 : ℝ) Real.pi, (h (cosI θ)) ^ 4 * (Real.sin θ) ^ 2) ≤ (Real.pi / 2) * C :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hfatou
  rw [← intervalIntegral.integral_of_le Real.pi_pos.le] at hle_R
  rw [integral_mu_eq (fun t : ISet => (h t) ^ 4) (h.continuous.pow 4)]
  have hle_C : (2 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, (h (cosI θ)) ^ 4 * (Real.sin θ) ^ 2 ≤ C := by
    have hmul := mul_le_mul_of_nonneg_left hle_R (by positivity : (0 : ℝ) ≤ 2 / Real.pi)
    have hpi := Real.pi_ne_zero
    have hcancel : (2 / Real.pi) * ((Real.pi / 2) * C) = C := by field_simp [hpi]
    linarith
  have hpi_lt : Real.pi < 3.1416 := Real.pi_lt_d4
  have hC_le : C ≤ 1360 * A0 ^ 2 := by
    dsimp only [C]; nlinarith [sq_nonneg A0]
  linarith

/-! ### Section 3: Spectral Lower Bound E / 10 ≤ L via Finite-Dimensional Truncation -/

noncomputable def MStarEntry (i j : ℕ) : ℝ :=
  ∫ t : ISet, phiStar t * UFun i t * UFun j t ∂mu

noncomputable def TStarEntry (i j : ℕ) : ℝ :=
  (if i = j then 1 else 0) - MStarEntry i j / (Real.sqrt ((i : ℝ) + 1) * Real.sqrt ((j : ℝ) + 1))

noncomputable def TmMat (m : ℕ) : Matrix (Fin (64 + m)) (Fin (64 + m)) ℝ :=
  Matrix.of fun i j => TStarEntry i.val j.val

private lemma MStarEntry_eq_inner (i j : ℕ) :
    MStarEntry i j = ⟪U_Lp i, mulPhiLp (U_Lp j)⟫_ℝ := by
  have h1 : mulPhiLp (U_Lp j) = toLpC (⟨phiStar, continuous_phiStar⟩ * UField j) := mulPhiLp_toLpC (UField j)
  rw [h1, U_Lp, inner_toLpC]
  dsimp only [MStarEntry]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  change phiStar t * UFun i t * UFun j t = UFun i t * (phiStar t * UFun j t)
  ring

private lemma MStarEntry_symm (i j : ℕ) : MStarEntry i j = MStarEntry j i := by
  dsimp only [MStarEntry]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => by ring)

private lemma TmMat_isHermitian (m : ℕ) : (TmMat m).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, star_trivial, TmMat, Matrix.of_apply, TStarEntry]
  rw [MStarEntry_symm j.val i.val, mul_comm (Real.sqrt ((j.val : ℝ) + 1))]
  by_cases h : i.val = j.val
  · rw [ite_eq_left h, ite_eq_left h.symm]
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]

private lemma inner_mulPhiLp_symm (V W : L2Mu) :
    ⟪V, mulPhiLp W⟫_ℝ = ⟪mulPhiLp V, W⟫_ℝ := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_mulPhiLp V, coeFn_mulPhiLp W] with t hV hW
  rw [hV, hW]; simp only [RCLike.inner_apply, conj_trivial]; ring

private lemma inner_mulPhiLp_le_17_3 (V : L2Mu) :
    ⟪V, mulPhiLp V⟫_ℝ ≤ (17 / 3 : ℝ) * ‖V‖ ^ 2 := by
  have h1 := real_inner_le_norm V (mulPhiLp V)
  have h2 := norm_mulPhiLp_le V
  nlinarith [norm_nonneg V]

private lemma norm_mulPhiLp_sub_shift_le (V : L2Mu) :
    ‖mulPhiLp V - (17 / 6 : ℝ) • V‖ ≤ (17 / 6 : ℝ) * ‖V‖ := by
  have hsq : ‖mulPhiLp V - (17 / 6 : ℝ) • V‖ ^ 2 ≤ ((17 / 6 : ℝ) * ‖V‖) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def, mul_pow, ← real_inner_self_eq_norm_sq, L2.inner_def]
    rw [← integral_const_mul]
    have hi1 : Integrable (fun t : ISet => inner ℝ ((mulPhiLp V - (17 / 6 : ℝ) • V : L2Mu) t)
        ((mulPhiLp V - (17 / 6 : ℝ) • V : L2Mu) t)) mu :=
      L2.integrable_inner _ _
    have hi2 : Integrable (fun t : ISet => (17 / 6 : ℝ) ^ 2 * inner ℝ (V t) (V t)) mu :=
      (L2.integrable_inner V V).const_mul _
    refine integral_mono_ae hi1 hi2 ?_
    filter_upwards [Lp.coeFn_sub (mulPhiLp V) ((17 / 6 : ℝ) • V),
      coeFn_mulPhiLp V, Lp.coeFn_smul (17 / 6 : ℝ) V] with t hsub hphi hsmul
    rw [hsub, Pi.sub_apply, hphi, hsmul, Pi.smul_apply, smul_eq_mul]
    simp only [RCLike.inner_apply, conj_trivial]
    have hbd := phiStar_bounds t
    have habs : (phiStar t - 17 / 6) ^ 2 ≤ (17 / 6 : ℝ) ^ 2 := by nlinarith
    have heq : (phiStar t * V t - 17 / 6 * V t) * (phiStar t * V t - 17 / 6 * V t) =
        (phiStar t - 17 / 6) ^ 2 * (V t * V t) := by ring
    rw [heq]
    exact mul_le_mul_of_nonneg_right habs (mul_self_nonneg (V t))
  nlinarith [norm_nonneg (mulPhiLp V - (17 / 6 : ℝ) • V), norm_nonneg V]

private lemma getListI_eq_getD (L : List Int) (k : ℕ) : getListI L k = L.getD k 0 := by
  dsimp only [getListI]; rw [List.getD_eq_getElem?_getD]

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 6000 in
private lemma TmMat_shift_ker_zero (m : ℕ) (s : ℝ) (hs : s ∈ Set.Icc (-(1 / 10) : ℝ) (1 / 10))
    (w : Fin (64 + m) → ℝ) (hw : (TmMat m + s • (1 : Matrix (Fin (64 + m)) (Fin (64 + m)) ℝ)).mulVec w = 0) :
    w = 0 := by
  let X := EuclideanSpace ℝ (Fin m)
  -- Build Alo, Ahi from Q4ReferenceInertiaEndpoints (matching cPhi!)
  let fC : ℕ → ℝ := fun d => (cPhi.getD d 0 : ℝ) / (10 : ℝ) ^ 10
  let MC : Fin 64 → Fin 64 → ℝ := fun i j => fC (i.val - j.val + (j.val - i.val)) - fC (i.val + j.val + 2)
  let Alo : Matrix (Fin 64) (Fin 64) ℝ := Matrix.of fun i j =>
    (if i = j then (9 / 10 : ℝ) * ((i.val : ℝ) + 1) + (-(1 / (10 : ℝ) ^ 6) - 289 / 1902) else 0) - MC i j
  let Ahi : Matrix (Fin 64) (Fin 64) ℝ := Matrix.of fun i j =>
    (if i = j then (11 / 10 : ℝ) * ((i.val : ℝ) + 1) + 1 / (10 : ℝ) ^ 6 else 0) - MC i j
  let Afun : ℝ → Matrix (Fin 64) (Fin 64) ℝ := fun t => Matrix.of fun i j =>
    (if i = j then (1 + t) * ((i.val : ℝ) + 1) else 0) - MStarEntry i.val j.val
  have hMC_symm (i j : Fin 64) : MC i j = MC j i := by
    dsimp only [MC]
    rw [Nat.add_comm (i.val - j.val), Nat.add_comm i.val j.val]
  have hAlo_H : Alo.IsHermitian := by
    ext i j; simp only [Matrix.conjTranspose_apply, star_trivial, Alo, Matrix.of_apply]
    rw [hMC_symm j i]; by_cases h : i = j <;> simp [h, eq_comm]
  have hAhi_H : Ahi.IsHermitian := by
    ext i j; simp only [Matrix.conjTranspose_apply, star_trivial, Ahi, Matrix.of_apply]
    rw [hMC_symm j i]; by_cases h : i = j <;> simp [h, eq_comm]
  have hphiCert_eq (i j : Fin 64) :
      (∫ t : ISet, phiCertFun t * UFun i.val t * UFun j.val t ∂mu) = MC i j := by
    rw [phiCert_matrix_entry i.val j.val, getListI_eq_getD, getListI_eq_getD]
  have hInertia := Conjectures.Tfc.Q4ReferenceInertiaEndpoints
  have hAlo_in : ∃ L : (Fin 64 → ℝ) ≃ₗ[ℝ] (Fin 64 → ℝ), ∀ z,
      Finset.univ.sum (fun i => z i * (Alo.mulVec z) i) =
        -((L z 0) ^ 2) + Finset.univ.sum (fun i : Fin 63 => (L z i.succ) ^ 2) := by
    obtain ⟨L, hL⟩ := hInertia 0
    refine ⟨L, fun z => ?_⟩
    rw [← hL z]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, Alo, Matrix.of_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hc_eq : (cPhi : List ℤ) = [12011956785, 9061696900, 3253350907, -992253503, -2360438595, -1660371648, -350811088, 525860507, 682260472, 371451576, -10813580, -212776167, -200683853, -77956473, 35399961, 78301100, 57087437, 12085532, -20373787, -27000515, -15135376, 402264, 9055766, 8768043, 3521364, -1537865, -3561363, -2664141, -600816, 941454, 1288820, 742652, -5276, -436859, -434406, -180885, 71813, 177483, 136124, 32950, -46469, -65927, -39031, -622, 22236, 22718, 9806, -3463, -9239, -7264, -1884, 2372, 3496, 2125, 84, -1166, -1224, -547, 169, 493, 398, 110, -123, -189, -118, -7, 62, 67, 31, -8, -27, -22, -7, 7, 10, 7, 1, -3, -4, -2, 0, 1, 1, 0, 0, -1] := rfl
    dsimp only [MC, fC]; rw [hc_eq]; simp only [↓reduceIte]; ring
  have hAhi_in : ∃ L : (Fin 64 → ℝ) ≃ₗ[ℝ] (Fin 64 → ℝ), ∀ z,
      Finset.univ.sum (fun i => z i * (Ahi.mulVec z) i) =
        -((L z 0) ^ 2) + Finset.univ.sum (fun i : Fin 63 => (L z i.succ) ^ 2) := by
    obtain ⟨L, hL⟩ := hInertia 1
    refine ⟨L, fun z => ?_⟩
    rw [← hL z]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, Ahi, Matrix.of_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hc_eq : (cPhi : List ℤ) = [12011956785, 9061696900, 3253350907, -992253503, -2360438595, -1660371648, -350811088, 525860507, 682260472, 371451576, -10813580, -212776167, -200683853, -77956473, 35399961, 78301100, 57087437, 12085532, -20373787, -27000515, -15135376, 402264, 9055766, 8768043, 3521364, -1537865, -3561363, -2664141, -600816, 941454, 1288820, 742652, -5276, -436859, -434406, -180885, 71813, 177483, 136124, 32950, -46469, -65927, -39031, -622, 22236, 22718, 9806, -3463, -9239, -7264, -1884, 2372, 3496, 2125, 84, -1166, -1224, -547, 169, 493, 398, 110, -123, -189, -118, -7, 62, 67, 31, -8, -27, -22, -7, 7, 10, 7, 1, -3, -4, -2, 0, 1, 1, 0, 0, -1] := rfl
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    dsimp only [MC, fC]; rw [hc_eq]; simp only [h10, ↓reduceIte]; ring
  -- Define R and B on X = EuclideanSpace ℝ (Fin m)
  let scaleH : Fin m → ℝ := fun n => Real.sqrt (65 / ((64 + n.val : ℝ) + 1))
  have hscaleH_le (n : Fin m) : scaleH n ^ 2 ≤ 1 := by
    dsimp only [scaleH]
    rw [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 65 / ((64 + n.val : ℝ) + 1))]
    rw [div_le_one (by positivity : (0 : ℝ) < (64 + n.val : ℝ) + 1)]
    linarith [Nat.cast_nonneg (α := ℝ) n.val]
  let Rmat : Matrix (Fin m) (Fin 64) ℝ := Matrix.of fun n i =>
    -scaleH n * MStarEntry (64 + n.val) i.val
  let Rfun : ℝ → (Fin 64 → ℝ) →ₗ[ℝ] X := fun _ =>
    (EuclideanSpace.equiv (Fin m) ℝ).symm.toLinearMap.comp (Matrix.mulVecLin Rmat)
  let Bmat : ℝ → Matrix (Fin m) (Fin m) ℝ := fun t => Matrix.of fun n k =>
    (if n = k then (1 + t) * 65 else 0) - scaleH n * scaleH k * MStarEntry (64 + n.val) (64 + k.val)
  let Bfun : ℝ → X →L[ℝ] X := fun t =>
    (((EuclideanSpace.equiv (Fin m) ℝ).symm.toLinearMap.comp
      (Matrix.mulVecLin (Bmat t))).comp (EuclideanSpace.equiv (Fin m) ℝ).toLinearMap).toContinuousLinearMap
  have hinner_X (x y : X) : inner ℝ x y = ∑ n : Fin m, x n * y n := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, star_trivial]
    refine Finset.sum_congr rfl fun n _ => mul_comm _ _
  have hnorm_X_sq (x : X) : ‖x‖ ^ 2 = ∑ n : Fin m, (x n) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, hinner_X]
    refine Finset.sum_congr rfl fun n _ => (sq (x n)).symm
  have hR_apply (t : ℝ) (z : Fin 64 → ℝ) (n : Fin m) :
      Rfun t z n = -scaleH n * ∑ i : Fin 64, MStarEntry (64 + n.val) i.val * z i := by
    dsimp only [Rfun, Rmat]
    change (Rmat.mulVec z) n = _
    simp only [Matrix.mulVec, dotProduct, Rmat, Matrix.of_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hB_apply (t : ℝ) (y : X) (n : Fin m) :
      Bfun t y n = (1 + t) * 65 * y n -
        scaleH n * ∑ k : Fin m, scaleH k * MStarEntry (64 + n.val) (64 + k.val) * y k := by
    dsimp only [Bfun]
    change (Bmat t).mulVec (fun k => y k) n = _
    simp only [Matrix.mulVec, dotProduct, Bmat, Matrix.of_apply, sub_mul, Finset.sum_sub_distrib,
      ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun k _ => by ring
  have hhall : ∀ t ∈ Set.Icc (-(1 / 10) : ℝ) (1 / 10), (Afun t).IsHermitian ∧ IsSelfAdjoint (Bfun t) ∧
      (∀ h : X, (317 / 6 : ℝ) * ‖h‖ ^ 2 ≤ inner ℝ h (Bfun t h)) ∧
      (∀ z : Fin 64 → ℝ, ‖Rfun t z‖ ^ 2 ≤ (17 / 6 : ℝ) ^ 2 * Finset.univ.sum (fun i => (z i) ^ 2)) ∧
      (∀ z : Fin 64 → ℝ,
        Finset.univ.sum (fun i => z i * (Alo.mulVec z) i) + (289 / 1902 : ℝ) * Finset.univ.sum (fun i => (z i) ^ 2) ≤
          Finset.univ.sum (fun i => z i * ((Afun t).mulVec z) i) ∧
        Finset.univ.sum (fun i => z i * ((Afun t).mulVec z) i) ≤
          Finset.univ.sum (fun i => z i * (Ahi.mulVec z) i)) := by
    intro t ht
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · -- Afun t IsHermitian
      ext i j; simp only [Matrix.conjTranspose_apply, star_trivial, Afun, Matrix.of_apply]
      rw [MStarEntry_symm j.val i.val]; by_cases h : i = j <;> simp [h, eq_comm]
    · -- IsSelfAdjoint (Bfun t)
      rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint]
      ext1 x
      apply ext_inner_right ℝ
      intro y
      rw [ContinuousLinearMap.adjoint_inner_left, hinner_X, hinner_X]
      simp_rw [hB_apply]
      simp only [mul_sub, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
      congr 1
      · refine Finset.sum_congr rfl fun n _ => by ring
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun k _ => ?_
        rw [MStarEntry_symm (64 + k.val) (64 + n.val)]; ring
    · -- Coercivity of Bfun t
      intro y
      let fHi : L2Mu := ∑ k : Fin m, (scaleH k * y k) • U_Lp (64 + k.val)
      have hfHi_norm : ‖fHi‖ ^ 2 = ∑ k : Fin m, (scaleH k * y k) ^ 2 := by
        rw [← real_inner_self_eq_norm_sq]
        dsimp only [fHi]; rw [sum_inner]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [inner_smul_left, inner_sum]
        simp_rw [inner_smul_right, (orthonormal_iff_ite.mp orthonormal_U_Lp) (64 + n.val), conj_trivial]
        rw [Finset.sum_eq_single n]
        · simp [sq]
        · intro k _ hkn
          have hne : 64 + n.val ≠ 64 + k.val := fun he => hkn (Fin.ext (by omega))
          rw [ite_eq_right hne, mul_zero]
        · intro hnot; exact absurd (Finset.mem_univ n) hnot
      have hfHi_quad : ⟪fHi, mulPhiLp fHi⟫_ℝ =
          ∑ n : Fin m, y n * (scaleH n * ∑ k : Fin m, scaleH k * MStarEntry (64 + n.val) (64 + k.val) * y k) := by
        have hmul : mulPhiLp fHi = ∑ k : Fin m, (scaleH k * y k) • mulPhiLp (U_Lp (64 + k.val)) := by
          dsimp only [fHi]
          induction (Finset.univ : Finset (Fin m)) using Finset.induction_on with
          | empty =>
            simp only [Finset.sum_empty]
            have h0 : mulPhiLp 0 = 0 := by
              have := mulPhiLp_smul 0 (0 : L2Mu); simpa using this
            exact h0
          | @insert a S ha ih =>
            rw [Finset.sum_insert ha, mulPhiLp_add, mulPhiLp_smul, ih, Finset.sum_insert ha]
        rw [hmul]
        dsimp only [fHi]
        rw [sum_inner]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [inner_smul_left, inner_sum, conj_trivial, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [inner_smul_right, ← MStarEntry_eq_inner (64 + n.val) (64 + k.val)]; ring
      have hquad_eq : inner ℝ y (Bfun t y) = (1 + t) * 65 * ‖y‖ ^ 2 - ⟪fHi, mulPhiLp fHi⟫_ℝ := by
        rw [hinner_X, hnorm_X_sq, hfHi_quad, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [hB_apply]; ring
      rw [hquad_eq]
      have hphi_le := inner_mulPhiLp_le_17_3 fHi
      have hfHi_le : ‖fHi‖ ^ 2 ≤ ‖y‖ ^ 2 := by
        rw [hfHi_norm, hnorm_X_sq]
        refine Finset.sum_le_sum fun k _ => ?_
        rw [mul_pow]
        exact mul_le_of_le_one_left (sq_nonneg _) (hscaleH_le k)
      have ht_ge : 9 / 10 ≤ 1 + t := by linarith [ht.1]
      nlinarith [sq_nonneg ‖y‖]
    · -- Bound on Rfun t
      intro z
      let fLo : L2Mu := ∑ i : Fin 64, z i • U_Lp i.val
      have hfLo_norm : ‖fLo‖ ^ 2 = ∑ i : Fin 64, (z i) ^ 2 := by
        rw [← real_inner_self_eq_norm_sq]
        dsimp only [fLo]; rw [sum_inner]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [inner_smul_left, inner_sum]
        simp_rw [inner_smul_right, (orthonormal_iff_ite.mp orthonormal_U_Lp) i.val, conj_trivial]
        rw [Finset.sum_eq_single i]
        · simp [sq]
        · intro j _ hji
          have hne : i.val ≠ j.val := fun he => hji (Fin.ext he.symm)
          rw [ite_eq_right hne, mul_zero]
        · intro hnot; exact absurd (Finset.mem_univ i) hnot
      have hmul_lo : mulPhiLp fLo = ∑ i : Fin 64, z i • mulPhiLp (U_Lp i.val) := by
        dsimp only [fLo]
        induction (Finset.univ : Finset (Fin 64)) using Finset.induction_on with
        | empty =>
          simp only [Finset.sum_empty]
          have := mulPhiLp_smul 0 (0 : L2Mu); simpa using this
        | @insert a S ha ih =>
          rw [Finset.sum_insert ha, mulPhiLp_add, mulPhiLp_smul, ih, Finset.sum_insert ha]
      have hRn (n : Fin m) : (Rfun t z n) ^ 2 ≤ (⟪U_Lp (64 + n.val), mulPhiLp fLo - (17 / 6 : ℝ) • fLo⟫_ℝ) ^ 2 := by
        rw [hR_apply t z n]
        have hsum_eq : ∑ i : Fin 64, MStarEntry (64 + n.val) i.val * z i = ⟪U_Lp (64 + n.val), mulPhiLp fLo⟫_ℝ := by
          rw [hmul_lo, inner_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [inner_smul_right, ← MStarEntry_eq_inner (64 + n.val) i.val]; ring
        have horth : ⟪U_Lp (64 + n.val), fLo⟫_ℝ = 0 := by
          dsimp only [fLo]; rw [inner_sum]
          refine Finset.sum_eq_zero fun i _ => ?_
          rw [inner_smul_right, (orthonormal_iff_ite.mp orthonormal_U_Lp) (64 + n.val) i.val,
            ite_eq_right (by omega : 64 + n.val ≠ i.val), mul_zero]
        rw [hsum_eq, inner_sub_right, inner_smul_right, horth, mul_zero, sub_zero, mul_pow, neg_sq]
        exact mul_le_of_le_one_left (sq_nonneg _) (hscaleH_le n)
      rw [hnorm_X_sq]
      calc ∑ n : Fin m, (Rfun t z n) ^ 2
          ≤ ∑ n : Fin m, (⟪U_Lp (64 + n.val), mulPhiLp fLo - (17 / 6 : ℝ) • fLo⟫_ℝ) ^ 2 :=
            Finset.sum_le_sum fun n _ => hRn n
        _ = ∑ k ∈ (Finset.univ : Finset (Fin m)).image (fun n : Fin m => 64 + n.val),
              ‖⟪U_Lp k, mulPhiLp fLo - (17 / 6 : ℝ) • fLo⟫_ℝ‖ ^ 2 := by
            rw [Finset.sum_image (fun a _ b _ hab => Fin.ext (by omega))]
            refine Finset.sum_congr rfl fun n _ => by rw [Real.norm_eq_abs, sq_abs]
        _ ≤ ‖mulPhiLp fLo - (17 / 6 : ℝ) • fLo‖ ^ 2 :=
            orthonormal_U_Lp.sum_inner_products_le _
        _ ≤ ((17 / 6 : ℝ) * ‖fLo‖) ^ 2 := by
            have hle := norm_mulPhiLp_sub_shift_le fLo
            exact pow_le_pow_left₀ (norm_nonneg _) hle 2
        _ = (17 / 6 : ℝ) ^ 2 * ∑ i : Fin 64, (z i) ^ 2 := by rw [mul_pow, hfLo_norm]
    · -- Sandwich q Alo z + 289/1902 ∑ z^2 ≤ q (Afun t) z ≤ q Ahi z
      intro z
      let gField : FieldT := ⟨fun τ => ∑ i : Fin 64, z i * UFun i.val τ, by
        have hc : ∀ i : Fin 64, Continuous (fun τ : ISet => z i * UFun i.val τ) :=
          fun i => continuous_const.mul (continuous_U i.val)
        fun_prop⟩
      have hg_l2 : (∫ τ : ISet, (gField τ) ^ 2 ∂mu) = ∑ i : Fin 64, (z i) ^ 2 := by
        have h1 : (∫ τ : ISet, (gField τ) ^ 2 ∂mu) = ‖toLpC gField‖ ^ 2 := (norm_toLpC_sq gField).symm
        have hmem : (∑ i : Fin 64, z i • U_Lp i.val) ∈ L2H :=
          Submodule.sum_mem _ fun i _ =>
            Submodule.smul_mem _ _ (Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨i.val, rfl⟩))
        have hlp : toLpC gField = ∑ i : Fin 64, z i • U_Lp i.val := by
          have hH : toH gField = ⟨∑ i : Fin 64, z i • U_Lp i.val, hmem⟩ := by
            apply hBasis.repr.injective
            ext k
            rw [hBasis_repr_apply, hBasis_repr_apply]
            change ⟪U_Lp k, toLpC gField⟫_ℝ = ⟪U_Lp k, ∑ i : Fin 64, z i • U_Lp i.val⟫_ℝ
            rw [inner_sum]
            simp_rw [inner_smul_right, (orthonormal_iff_ite.mp orthonormal_U_Lp) k]
            rw [inner_toLpC_U]
            dsimp only [cfFun]
            have hrew : (fun τ : ISet => gField τ * UFun k τ) =
                fun τ => ∑ i : Fin 64, z i * (UFun i.val τ * UFun k τ) := by
              ext τ; change (∑ i : Fin 64, z i * UFun i.val τ) * UFun k τ = _
              rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring
            rw [hrew, integral_finsetSum (f := fun (i : Fin 64) (τ : ISet) => z i * (UFun i.val τ * UFun k τ))
              Finset.univ fun i _ =>
                integrable_mu_of_continuous (by have := continuous_U i.val; have := continuous_U k; fun_prop)]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [integral_const_mul]
            have hcf := cf_U i.val k
            change (∫ τ : ISet, UFun i.val τ * UFun k τ ∂mu) = if k = i.val then 1 else 0 at hcf
            rw [hcf]
          exact congrArg Subtype.val hH
        rw [h1, hlp, ← real_inner_self_eq_norm_sq, sum_inner]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [inner_smul_left, inner_sum]
        simp_rw [inner_smul_right, (orthonormal_iff_ite.mp orthonormal_U_Lp) i.val, conj_trivial]
        rw [Finset.sum_eq_single i]
        · simp [sq]
        · intro j _ hji
          have hne : i.val ≠ j.val := fun he => hji (Fin.ext he.symm)
          rw [ite_eq_right hne, mul_zero]
        · intro hnot; exact absurd (Finset.mem_univ i) hnot
      have hpc : Continuous phiCertFun := by
        unfold phiCertFun
        have hct : ∀ d : ℕ, Continuous (fun t : ISet => (Polynomial.Chebyshev.T ℝ (d : ℤ)).eval t.val) :=
          fun d => (Polynomial.continuous _).comp continuous_subtype_val
        fun_prop
      have hdiff_phi : |∑ i : Fin 64, ∑ j : Fin 64, z i * (MStarEntry i.val j.val - MC i j) * z j| ≤
          (1 / (10 : ℝ) ^ 6) * ∑ i : Fin 64, (z i) ^ 2 := by
        have hsum_int : (∑ i : Fin 64, ∑ j : Fin 64, z i * (MStarEntry i.val j.val - MC i j) * z j) =
            ∫ τ : ISet, (phiStar τ - phiCertFun τ) * (gField τ) ^ 2 ∂mu := by
          have hrew : (fun τ : ISet => (phiStar τ - phiCertFun τ) * (gField τ) ^ 2) =
              fun τ => ∑ i : Fin 64, ∑ j : Fin 64,
                (z i * z j) * ((phiStar τ - phiCertFun τ) * UFun i.val τ * UFun j.val τ) := by
            ext τ; change (phiStar τ - phiCertFun τ) * (∑ i : Fin 64, z i * UFun i.val τ) ^ 2 = _
            rw [sq, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
          rw [hrew, integral_finsetSum (f := fun (i : Fin 64) (τ : ISet) =>
            ∑ j : Fin 64, (z i * z j) * ((phiStar τ - phiCertFun τ) * UFun i.val τ * UFun j.val τ))
            Finset.univ fun i _ => integrable_mu_of_continuous (by
              have : ∀ j : Fin 64, Continuous (fun τ : ISet =>
                  (z i * z j) * ((phiStar τ - phiCertFun τ) * UFun i.val τ * UFun j.val τ)) := fun j =>
                continuous_const.mul (((continuous_phiStar.sub hpc).mul (continuous_U i.val)).mul (continuous_U j.val))
              fun_prop)]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [integral_finsetSum (f := fun (j : Fin 64) (τ : ISet) =>
            (z i * z j) * ((phiStar τ - phiCertFun τ) * UFun i.val τ * UFun j.val τ))
            Finset.univ fun j _ => integrable_mu_of_continuous (by
              have := continuous_phiStar; have := continuous_U i.val; have := continuous_U j.val; fun_prop)]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [integral_const_mul]
          have hsub_int : (∫ τ : ISet, (phiStar τ - phiCertFun τ) * UFun i.val τ * UFun j.val τ ∂mu) =
              MStarEntry i.val j.val - MC i j := by
            rw [← hphiCert_eq i j]
            dsimp only [MStarEntry]
            have h1 : (fun τ : ISet => (phiStar τ - phiCertFun τ) * UFun i.val τ * UFun j.val τ) =
                fun τ => phiStar τ * UFun i.val τ * UFun j.val τ - phiCertFun τ * UFun i.val τ * UFun j.val τ := by
              ext τ; ring
            have hi1 : Integrable (fun τ : ISet => phiStar τ * UFun i.val τ * UFun j.val τ) mu :=
              integrable_mu_of_continuous (by have := continuous_phiStar; have := continuous_U i.val; have := continuous_U j.val; fun_prop)
            have hi2 : Integrable (fun τ : ISet => phiCertFun τ * UFun i.val τ * UFun j.val τ) mu :=
              integrable_mu_of_continuous (by have := continuous_U i.val; have := continuous_U j.val; fun_prop)
            rw [h1, integral_sub hi1 hi2]
          rw [hsub_int]; ring
        rw [hsum_int, ← hg_l2, ← integral_const_mul]
        refine le_trans abs_integral_le_integral_abs ?_
        refine integral_mono
          (integrable_mu_of_continuous (by have := continuous_phiStar; have := gField.continuous; fun_prop))
          (integrable_mu_of_continuous (by have := gField.continuous; fun_prop)) fun τ => ?_
        rw [abs_mul, abs_of_nonneg (sq_nonneg (gField τ))]
        exact mul_le_mul_of_nonneg_right ((phiStar_sub_phiCert_lt τ).le.trans_eq (by norm_num)) (sq_nonneg _)
      have habs_b := abs_le.mp hdiff_phi
      have hq_sub (M₁ M₂ : Matrix (Fin 64) (Fin 64) ℝ) :
          (∑ i : Fin 64, z i * (M₁.mulVec z) i) - (∑ i : Fin 64, z i * (M₂.mulVec z) i) =
            ∑ i : Fin 64, ∑ j : Fin 64, z i * (M₁ i j - M₂ i j) * z j := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      constructor
      · have hdiff := hq_sub (Afun t) Alo
        have hrew : (∑ i : Fin 64, ∑ j : Fin 64, z i * (Afun t i j - Alo i j) * z j) =
            (∑ i : Fin 64, ((1 + t - 9 / 10) * ((i.val : ℝ) + 1) + 1 / (10 : ℝ) ^ 6 + 289 / 1902) * (z i) ^ 2) -
            (∑ i : Fin 64, ∑ j : Fin 64, z i * (MStarEntry i.val j.val - MC i j) * z j) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [Afun, Alo, Matrix.of_apply]
          have hsplit : (∑ j : Fin 64, z i *
              (((if i = j then (1 + t) * ((i.val : ℝ) + 1) else 0) - MStarEntry i.val j.val) -
               ((if i = j then (9 / 10 : ℝ) * ((i.val : ℝ) + 1) + (-(1 / (10 : ℝ) ^ 6) - 289 / 1902) else 0) - MC i j)) * z j) =
              (∑ j : Fin 64, if i = j then ((1 + t - 9 / 10) * ((i.val : ℝ) + 1) + 1 / (10 : ℝ) ^ 6 + 289 / 1902) * (z i) ^ 2 else 0) -
              (∑ j : Fin 64, z i * (MStarEntry i.val j.val - MC i j) * z j) := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun j _ => ?_
            by_cases hij : i = j
            · subst hij; simp only [↓reduceIte]; ring
            · simp only [hij, ↓reduceIte]; ring
          rw [hsplit, Finset.sum_ite_eq]; simp
        have hdiag_ge : (1 / (10 : ℝ) ^ 6 + 289 / 1902) * ∑ i : Fin 64, (z i) ^ 2 ≤
            ∑ i : Fin 64, ((1 + t - 9 / 10) * ((i.val : ℝ) + 1) + 1 / (10 : ℝ) ^ 6 + 289 / 1902) * (z i) ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun i _ => ?_
          have h1 : 0 ≤ (1 + t - 9 / 10) * ((i.val : ℝ) + 1) :=
            mul_nonneg (by linarith [ht.1]) (by positivity)
          nlinarith [sq_nonneg (z i)]
        linarith
      · have hdiff := hq_sub Ahi (Afun t)
        have hrew : (∑ i : Fin 64, ∑ j : Fin 64, z i * (Ahi i j - Afun t i j) * z j) =
            (∑ i : Fin 64, ((11 / 10 - (1 + t)) * ((i.val : ℝ) + 1) + 1 / (10 : ℝ) ^ 6) * (z i) ^ 2) +
            (∑ i : Fin 64, ∑ j : Fin 64, z i * (MStarEntry i.val j.val - MC i j) * z j) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [Afun, Ahi, Matrix.of_apply]
          have hsplit : (∑ j : Fin 64, z i *
              (((if i = j then (11 / 10 : ℝ) * ((i.val : ℝ) + 1) + 1 / (10 : ℝ) ^ 6 else 0) - MC i j) -
               ((if i = j then (1 + t) * ((i.val : ℝ) + 1) else 0) - MStarEntry i.val j.val)) * z j) =
              (∑ j : Fin 64, if i = j then ((11 / 10 - (1 + t)) * ((i.val : ℝ) + 1) + 1 / (10 : ℝ) ^ 6) * (z i) ^ 2 else 0) +
              (∑ j : Fin 64, z i * (MStarEntry i.val j.val - MC i j) * z j) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ => ?_
            by_cases hij : i = j
            · subst hij; simp only [↓reduceIte]; ring
            · simp only [hij, ↓reduceIte]; ring
          rw [hsplit, Finset.sum_ite_eq]; simp
        have hdiag_ge : (1 / (10 : ℝ) ^ 6) * ∑ i : Fin 64, (z i) ^ 2 ≤
            ∑ i : Fin 64, ((11 / 10 - (1 + t)) * ((i.val : ℝ) + 1) + 1 / (10 : ℝ) ^ 6) * (z i) ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun i _ => ?_
          have h1 : 0 ≤ (11 / 10 - (1 + t)) * ((i.val : ℝ) + 1) :=
            mul_nonneg (by linarith [ht.2]) (by positivity)
          nlinarith [sq_nonneg (z i)]
        linarith
  -- Map w into (z, y) and apply Q4ReferenceSchurInterval!
  let z : Fin 64 → ℝ := fun i => w ⟨i.val, by omega⟩ / Real.sqrt ((i.val : ℝ) + 1)
  let y : X := (EuclideanSpace.equiv (Fin m) ℝ).symm (fun n => w ⟨64 + n.val, by omega⟩ / Real.sqrt 65)
  have hy_eq (n : Fin m) : y n = w ⟨64 + n.val, by omega⟩ / Real.sqrt 65 := rfl
  have hw_row (r : Fin (64 + m)) :
      (1 + s) * w r -
        ((∑ j : Fin 64, MStarEntry r.val j.val * z j) +
         (∑ k : Fin m, scaleH k * MStarEntry r.val (64 + k.val) * y k)) / Real.sqrt ((r.val : ℝ) + 1) = 0 := by
    have hr := congrFun hw r
    simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Pi.zero_apply] at hr
    have htm : ((TmMat m).mulVec w) r = w r -
        (∑ j : Fin (64 + m), MStarEntry r.val j.val * (w j / Real.sqrt ((j.val : ℝ) + 1))) /
          Real.sqrt ((r.val : ℝ) + 1) := by
      simp only [Matrix.mulVec, dotProduct, TmMat, Matrix.of_apply, TStarEntry, sub_mul,
        Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul]
      have hdiag : (∑ x : Fin (64 + m), if r.val = x.val then w x else 0) = w r := by
        rw [Finset.sum_eq_single r]
        · simp
        · intro x _ hxr; rw [ite_eq_right (fun h => hxr (Fin.ext h.symm))]
        · intro hnot; exact absurd (Finset.mem_univ r) hnot
      rw [hdiag, Finset.sum_div]
      congr 1; refine Finset.sum_congr rfl fun j _ => by ring
    rw [htm] at hr
    have hsplit : (∑ j : Fin (64 + m), MStarEntry r.val j.val * (w j / Real.sqrt ((j.val : ℝ) + 1))) =
        (∑ j : Fin 64, MStarEntry r.val j.val * z j) +
        (∑ k : Fin m, scaleH k * MStarEntry r.val (64 + k.val) * y k) := by
      rw [Fin.sum_univ_add]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hy_eq k]
      dsimp only [scaleH]
      have h65 : (0 : ℝ) < 65 := by norm_num
      have h64k : (0 : ℝ) < (64 + k.val : ℝ) + 1 := by positivity
      have hcast : (((Fin.natAdd 64 k).val : ℝ) + 1) = (64 + k.val : ℝ) + 1 := by simp
      have hidx : Fin.natAdd 64 k = ⟨64 + k.val, by omega⟩ := rfl
      rw [hcast, hidx, Real.sqrt_div h65.le]
      field_simp [(Real.sqrt_pos.mpr h65).ne', (Real.sqrt_pos.mpr h64k).ne']
    rw [hsplit] at hr
    linarith
  have htail : Bfun s y + Rfun s z = 0 := by
    ext n
    change ((Bfun s) y).ofLp n + ((Rfun s) z).ofLp n = 0
    rw [hB_apply s y n, hR_apply s z n, hy_eq n]
    have hrow := hw_row ⟨64 + n.val, by omega⟩
    have h65 : (0 : ℝ) < 65 := by norm_num
    have h64n : (0 : ℝ) < (64 + n.val : ℝ) + 1 := by positivity
    have hmul := congrArg (Real.sqrt 65 * ·) hrow
    have hs65 : Real.sqrt 65 * Real.sqrt 65 = 65 := Real.mul_self_sqrt h65.le
    have hsc_eq : scaleH n = Real.sqrt 65 / Real.sqrt ((64 + n.val : ℝ) + 1) := by
      dsimp only [scaleH]; exact Real.sqrt_div h65.le _
    rw [hsc_eq]
    have hcast : ((⟨64 + n.val, by omega⟩ : Fin (64 + m)).val : ℝ) + 1 = (64 + n.val : ℝ) + 1 := by
      simp
    rw [hcast] at hmul
    field_simp [(Real.sqrt_pos.mpr h65).ne', (Real.sqrt_pos.mpr h64n).ne'] at hmul ⊢
    rw [Real.sq_sqrt h65.le]
    linear_combination 65 * hmul
  have hlow : ∀ u : Fin 64 → ℝ, Finset.univ.sum (fun i => u i * ((Afun s).mulVec z) i) + inner ℝ (Rfun s u) y = 0 := by
    intro u
    rw [hinner_X]
    simp_rw [hR_apply s u]
    have hswap : (∑ n : Fin m, (-scaleH n * ∑ i : Fin 64, MStarEntry (64 + n.val) i.val * u i) * y n) =
        ∑ i : Fin 64, u i * (-∑ n : Fin m, scaleH n * MStarEntry i.val (64 + n.val) * y n) := by
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [MStarEntry_symm (64 + n.val) i.val]; ring
    rw [hswap, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hrow := hw_row ⟨i.val, by omega⟩
    have hi : (0 : ℝ) < (i.val : ℝ) + 1 := by positivity
    have hmul := congrArg (Real.sqrt ((i.val : ℝ) + 1) * ·) hrow
    have hsi : Real.sqrt ((i.val : ℝ) + 1) * Real.sqrt ((i.val : ℝ) + 1) = (i.val : ℝ) + 1 :=
      Real.mul_self_sqrt hi.le
    have hAz : ((Afun s).mulVec z) i =
        (1 + s) * ((i.val : ℝ) + 1) * z i - ∑ j : Fin 64, MStarEntry i.val j.val * z j := by
      simp only [Matrix.mulVec, dotProduct, Afun, Matrix.of_apply, sub_mul, Finset.sum_sub_distrib,
        ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [hAz]
    have hzi : w ⟨i.val, by omega⟩ = Real.sqrt ((i.val : ℝ) + 1) * z i := by
      dsimp only [z]; field_simp [(Real.sqrt_pos.mpr hi).ne']
    have hzero_i : (1 + s) * ((i.val : ℝ) + 1) * z i -
        (∑ j : Fin 64, MStarEntry i.val j.val * z j) -
        (∑ n : Fin m, scaleH n * MStarEntry i.val (64 + n.val) * y n) = 0 := by
      field_simp [(Real.sqrt_pos.mpr hi).ne'] at hmul
      rw [hzi] at hmul
      have hrew : Real.sqrt ((i.val : ℝ) + 1) * (1 + s) * (Real.sqrt ((i.val : ℝ) + 1) * z i) =
          (1 + s) * (Real.sqrt ((i.val : ℝ) + 1) * Real.sqrt ((i.val : ℝ) + 1)) * z i := by ring
      rw [hrew, hsi] at hmul
      linarith only [hmul]
    linear_combination u i * hzero_i
  obtain ⟨hz0, hy0⟩ := Conjectures.Tfc.Q4ReferenceSchurInterval X Alo Ahi Afun Rfun Bfun
    hAlo_H hAhi_H hAlo_in hAhi_in hhall s hs z y htail hlow
  ext r
  by_cases hr : r.val < 64
  · have hzi := congrFun hz0 ⟨r.val, hr⟩
    dsimp only [z] at hzi
    have hpos : Real.sqrt ((r.val : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hw0 : w ⟨r.val, by omega⟩ = 0 := (div_eq_zero_iff.mp hzi).resolve_right hpos
    exact hw0
  · have hyn : y ⟨r.val - 64, by omega⟩ = 0 := by rw [hy0]; rfl
    rw [hy_eq] at hyn
    have hpos : Real.sqrt 65 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hw0 : w ⟨64 + (r.val - 64), by omega⟩ = 0 := (div_eq_zero_iff.mp hyn).resolve_right hpos
    have hidx : (⟨64 + (r.val - 64), by omega⟩ : Fin (64 + m)) = r := Fin.ext (by dsimp; omega)
    rwa [hidx] at hw0

private lemma TmMat_lower_bound (m : ℕ) (w : Fin (64 + m) → ℝ) :
    (1 / 100 : ℝ) * ∑ i : Fin (64 + m), (w i) ^ 2 ≤
      ∑ i : Fin (64 + m), ((TmMat m).mulVec w i) ^ 2 := by
  have hH := TmMat_isHermitian m
  let eB := hH.eigenvectorBasis
  let ev := hH.eigenvalues
  have hev_gt (k : Fin (64 + m)) : (1 / 10 : ℝ) < |ev k| := by
    by_contra hle
    push Not at hle
    have hs : -ev k ∈ Set.Icc (-(1 / 10) : ℝ) (1 / 10) := by
      have habs := abs_le.mp hle
      exact ⟨by linarith, by linarith⟩
    have hker : (TmMat m + (-ev k) • (1 : Matrix (Fin (64 + m)) (Fin (64 + m)) ℝ)).mulVec ⇑(eB k) = 0 := by
      rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hH.mulVec_eigenvectorBasis k]
      ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]; ring
    have hu0 := TmMat_shift_ker_zero m (-ev k) hs ⇑(eB k) hker
    have hnorm1 : ‖eB k‖ = 1 := eB.orthonormal.1 k
    have hnorm0 : ‖eB k‖ = 0 := by
      have : eB k = 0 := by ext i; exact congrFun hu0 i
      rw [this, norm_zero]
    linarith
  let wE : EuclideanSpace ℝ (Fin (64 + m)) := (EuclideanSpace.equiv (Fin (64 + m)) ℝ).symm w
  let TwE : EuclideanSpace ℝ (Fin (64 + m)) := (EuclideanSpace.equiv (Fin (64 + m)) ℝ).symm ((TmMat m).mulVec w)
  have hw_norm : ∑ i : Fin (64 + m), (w i) ^ 2 = ‖wE‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, star_trivial]; refine Finset.sum_congr rfl fun i _ => sq (w i)
  have hTw_norm : ∑ i : Fin (64 + m), ((TmMat m).mulVec w i) ^ 2 = ‖TwE‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, star_trivial]; refine Finset.sum_congr rfl fun i _ => sq _
  have hcoord (k : Fin (64 + m)) : eB.repr TwE k = ev k * eB.repr wE k := by
    rw [eB.repr_apply_apply, eB.repr_apply_apply]
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, star_trivial]
    have hsym : ∀ u v : Fin (64 + m) → ℝ,
        (∑ i, u i * ((TmMat m).mulVec v) i) = ∑ i, ((TmMat m).mulVec u) i * v i := by
      intro u v
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have hji := congrFun (congrFun hH.eq i) j
      simp only [Matrix.conjTranspose_apply, star_trivial] at hji
      rw [← hji]; ring
    have h1 := hsym ⇑(eB k) w
    rw [hH.mulVec_eigenvectorBasis k] at h1
    change (∑ i, ((TmMat m).mulVec w) i * ⇑(eB k) i) = ev k * ∑ i, w i * ⇑(eB k) i
    rw [Finset.mul_sum]
    have h2 : (∑ i, ((TmMat m).mulVec w) i * ⇑(eB k) i) = ∑ i, ⇑(eB k) i * ((TmMat m).mulVec w) i :=
      Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [h2, h1]
    refine Finset.sum_congr rfl fun i _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
  have hnorm_repr (x : EuclideanSpace ℝ (Fin (64 + m))) : ‖x‖ ^ 2 = ∑ k : Fin (64 + m), (eB.repr x k) ^ 2 := by
    rw [← eB.repr.norm_map x, ← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, star_trivial]; refine Finset.sum_congr rfl fun k _ => (sq _).symm
  rw [hw_norm, hTw_norm, hnorm_repr wE, hnorm_repr TwE, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [hcoord k, mul_pow]
  have hgt := hev_gt k
  have hsq_gt : (1 / 100 : ℝ) ≤ (ev k) ^ 2 := by
    rw [← sq_abs (ev k)]; nlinarith
  exact mul_le_mul_of_nonneg_right hsq_gt (sq_nonneg _)

set_option maxHeartbeats 1600000 in
lemma spectral_lower_bound (h : FieldT) (r : FieldT)
    (heq : ∀ k : ℕ, ((k : ℝ) + 1) * cfFun h k - cfFun (fun t => phiStar t * h t) k = cfFun r k)
    (hsum_e : Summable (fun k : ℕ => ((k : ℝ) + 1) * (cfFun h k) ^ 2)) :
    (1 / 10 : ℝ) * Real.sqrt (∑' k : ℕ, ((k : ℝ) + 1) * (cfFun h k) ^ 2) ≤
      Real.sqrt (∑' k : ℕ, (cfFun r k) ^ 2 / ((k : ℝ) + 1)) := by
  have hsum_r : Summable (fun k : ℕ => (cfFun r k) ^ 2 / ((k : ℝ) + 1)) := by
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_) (parseval_field r).1
    exact div_le_self (sq_nonneg _) (by linarith [Nat.cast_nonneg (α := ℝ) k])
  set E : ℝ := Real.sqrt (∑' k : ℕ, ((k : ℝ) + 1) * (cfFun h k) ^ 2)
  set L : ℝ := Real.sqrt (∑' k : ℕ, (cfFun r k) ^ 2 / ((k : ℝ) + 1))
  have hL_nn : 0 ≤ L := Real.sqrt_nonneg _
  -- For every m, bound (1/10) * sqrt(∑_{i < 64+m} (i+1) * c_i^2) ≤ L + (17/3) * ‖h_tail m‖
  let hTail : ℕ → L2Mu := fun m => toLpC h - ∑ j ∈ Finset.range (64 + m), cfFun h j • U_Lp j
  have hstep (m : ℕ) :
      (1 / 10 : ℝ) * Real.sqrt (∑ k ∈ Finset.range (64 + m), ((k : ℝ) + 1) * (cfFun h k) ^ 2) ≤
        L + (17 / 3 : ℝ) * ‖hTail m‖ := by
    let wm : Fin (64 + m) → ℝ := fun i => Real.sqrt ((i.val : ℝ) + 1) * cfFun h i.val
    let rm : Fin (64 + m) → ℝ := fun i => cfFun r i.val / Real.sqrt ((i.val : ℝ) + 1)
    let em : Fin (64 + m) → ℝ := fun i => ⟪U_Lp i.val, mulPhiLp (hTail m)⟫_ℝ / Real.sqrt ((i.val : ℝ) + 1)
    have hmul_eq (i : Fin (64 + m)) : ((TmMat m).mulVec wm) i = rm i + em i := by
      have hi : (0 : ℝ) < (i.val : ℝ) + 1 := by positivity
      have hsi : Real.sqrt ((i.val : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.mpr hi).ne'
      have hphi_lp : cfFun (fun t => phiStar t * h t) i.val = ⟪U_Lp i.val, mulPhiLp (toLpC h)⟫_ℝ := by
        rw [mulPhiLp_toLpC h, inner_toLpC_U]; rfl
      have hsum_phi : (∑ j ∈ Finset.range (64 + m), cfFun h j * MStarEntry i.val j) =
          ⟪U_Lp i.val, mulPhiLp (∑ j ∈ Finset.range (64 + m), cfFun h j • U_Lp j)⟫_ℝ := by
        have hlin : mulPhiLp (∑ j ∈ Finset.range (64 + m), cfFun h j • U_Lp j) =
            ∑ j ∈ Finset.range (64 + m), cfFun h j • mulPhiLp (U_Lp j) := by
          induction (Finset.range (64 + m)) using Finset.induction_on with
          | empty =>
            simp only [Finset.sum_empty]
            have := mulPhiLp_smul 0 (0 : L2Mu); simpa using this
          | @insert a S ha ih =>
            rw [Finset.sum_insert ha, mulPhiLp_add, mulPhiLp_smul, ih, Finset.sum_insert ha]
        rw [hlin, inner_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [inner_smul_right, MStarEntry_eq_inner]
      have htm : ((TmMat m).mulVec wm) i =
          wm i - (∑ j ∈ Finset.range (64 + m), cfFun h j * MStarEntry i.val j) / Real.sqrt ((i.val : ℝ) + 1) := by
        simp only [Matrix.mulVec, dotProduct, TmMat, Matrix.of_apply, TStarEntry, sub_mul,
          Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul]
        have hdiag : (∑ x : Fin (64 + m), if i.val = x.val then wm x else 0) = wm i := by
          rw [Finset.sum_eq_single i]
          · simp
          · intro x _ hxi; rw [ite_eq_right (fun h => hxi (Fin.ext h.symm))]
          · intro hnot; exact absurd (Finset.mem_univ i) hnot
        rw [hdiag, Finset.sum_div, ← Fin.sum_univ_eq_sum_range]
        congr 1; refine Finset.sum_congr rfl fun j _ => ?_
        dsimp only [wm]
        have hsj : Real.sqrt ((j.val : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
        field_simp [hsi, hsj]
      rw [htm, hsum_phi]
      dsimp only [wm, rm, em, hTail]
      rw [mulPhiLp_sub, inner_sub_right, ← hphi_lp, ← heq i.val]
      have hsq : Real.sqrt ((i.val : ℝ) + 1) ^ 2 = (i.val : ℝ) + 1 :=
        Real.sq_sqrt hi.le
      field_simp [hsi]
      rw [hsq]; ring
    have hlow := TmMat_lower_bound m wm
    have hwm_sq : (∑ i : Fin (64 + m), (wm i) ^ 2) =
        ∑ k ∈ Finset.range (64 + m), ((k : ℝ) + 1) * (cfFun h k) ^ 2 := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [wm]; rw [mul_pow, Real.sq_sqrt (by positivity)]
    have hrm_sq : (∑ i : Fin (64 + m), (rm i) ^ 2) ≤ L ^ 2 := by
      rw [Real.sq_sqrt (tsum_nonneg fun _ => by positivity)]
      have heq1 : (∑ i : Fin (64 + m), (rm i) ^ 2) =
          ∑ k ∈ Finset.range (64 + m), (cfFun r k) ^ 2 / ((k : ℝ) + 1) := by
        rw [← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun i _ => ?_
        dsimp only [rm]; rw [div_pow, Real.sq_sqrt (by positivity)]
      rw [heq1]
      exact hsum_r.sum_le_tsum (Finset.range (64 + m)) fun _ _ => by positivity
    have hem_sq : (∑ i : Fin (64 + m), (em i) ^ 2) ≤ ((17 / 3 : ℝ) * ‖hTail m‖) ^ 2 := by
      calc ∑ i : Fin (64 + m), (em i) ^ 2
          ≤ ∑ i : Fin (64 + m), (⟪U_Lp i.val, mulPhiLp (hTail m)⟫_ℝ) ^ 2 := by
            refine Finset.sum_le_sum fun i _ => ?_
            dsimp only [em]; rw [div_pow, Real.sq_sqrt (by positivity)]
            exact div_le_self (sq_nonneg _) (by linarith [Nat.cast_nonneg (α := ℝ) i.val])
        _ = ∑ k ∈ Finset.range (64 + m), ‖⟪U_Lp k, mulPhiLp (hTail m)⟫_ℝ‖ ^ 2 := by
            rw [← Fin.sum_univ_eq_sum_range]
            refine Finset.sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq_abs]
        _ ≤ ‖mulPhiLp (hTail m)‖ ^ 2 := orthonormal_U_Lp.sum_inner_products_le _
        _ ≤ ((17 / 3 : ℝ) * ‖hTail m‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (norm_mulPhiLp_le _) 2
    -- Triangle inequality in EuclideanSpace ℝ (Fin (64 + m))
    let rmE : EuclideanSpace ℝ (Fin (64 + m)) := (EuclideanSpace.equiv (Fin (64 + m)) ℝ).symm rm
    let emE : EuclideanSpace ℝ (Fin (64 + m)) := (EuclideanSpace.equiv (Fin (64 + m)) ℝ).symm em
    have hnorm_sum : ‖rmE + emE‖ ≤ ‖rmE‖ + ‖emE‖ := norm_add_le rmE emE
    have hnorm_sq_E (v : Fin (64 + m) → ℝ) :
        ‖(EuclideanSpace.equiv (Fin (64 + m)) ℝ).symm v‖ ^ 2 = ∑ i : Fin (64 + m), (v i) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
      simp only [dotProduct, star_trivial]; refine Finset.sum_congr rfl fun i _ => (sq (v i)).symm
    have h1 : ‖rmE‖ ≤ L := by
      have hsq : ‖rmE‖ ^ 2 ≤ L ^ 2 := by rw [hnorm_sq_E]; exact hrm_sq
      nlinarith [norm_nonneg rmE, hL_nn]
    have h2 : ‖emE‖ ≤ (17 / 3 : ℝ) * ‖hTail m‖ := by
      have hsq : ‖emE‖ ^ 2 ≤ ((17 / 3 : ℝ) * ‖hTail m‖) ^ 2 := by rw [hnorm_sq_E]; exact hem_sq
      nlinarith [norm_nonneg emE, norm_nonneg (hTail m)]
    have h3 : (1 / 10 : ℝ) * Real.sqrt (∑ k ∈ Finset.range (64 + m), ((k : ℝ) + 1) * (cfFun h k) ^ 2) ≤
        ‖rmE + emE‖ := by
      have hsq : ((1 / 10 : ℝ) * Real.sqrt (∑ k ∈ Finset.range (64 + m), ((k : ℝ) + 1) * (cfFun h k) ^ 2)) ^ 2 ≤
          ‖rmE + emE‖ ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => by positivity)]
        have hsum_eq : ‖rmE + emE‖ ^ 2 = ∑ i : Fin (64 + m), ((TmMat m).mulVec wm i) ^ 2 := by
          have heqE : rmE + emE = (EuclideanSpace.equiv (Fin (64 + m)) ℝ).symm (fun i => (TmMat m).mulVec wm i) := by
            ext i; exact (hmul_eq i).symm
          rw [heqE, hnorm_sq_E]
        rw [hsum_eq, ← hwm_sq]
        linarith [show ((1 / 10 : ℝ) ^ 2) = 1 / 100 by norm_num]
      nlinarith [norm_nonneg (rmE + emE), Real.sqrt_nonneg (∑ k ∈ Finset.range (64 + m), ((k : ℝ) + 1) * (cfFun h k) ^ 2)]
    linarith
  -- Send m → ∞
  have hLHS_tend : Tendsto (fun m => (1 / 10 : ℝ) *
      Real.sqrt (∑ k ∈ Finset.range (64 + m), ((k : ℝ) + 1) * (cfFun h k) ^ 2))
      atTop (nhds ((1 / 10 : ℝ) * E)) := by
    have ht1 : Tendsto (fun N => ∑ k ∈ Finset.range N, ((k : ℝ) + 1) * (cfFun h k) ^ 2)
        atTop (nhds (∑' k : ℕ, ((k : ℝ) + 1) * (cfFun h k) ^ 2)) :=
      hsum_e.hasSum.tendsto_sum_nat
    have ht2 := ht1.comp (tendsto_add_atTop_nat 64)
    have ht2' : Tendsto (fun m => ∑ k ∈ Finset.range (64 + m), ((k : ℝ) + 1) * (cfFun h k) ^ 2)
        atTop (nhds (∑' k : ℕ, ((k : ℝ) + 1) * (cfFun h k) ^ 2)) := by
      refine ht2.congr fun m => by dsimp only [Function.comp_apply]; rw [Nat.add_comm]
    exact (Real.continuous_sqrt.continuousAt.tendsto.comp ht2').const_mul (1 / 10)
  have htail_tend : Tendsto (fun m => ‖hTail m‖) atTop (nhds 0) := by
    have hsq_eq (m : ℕ) : ‖hTail m‖ ^ 2 = (∫ t : ISet, (h t) ^ 2 ∂mu) -
        ∑ j ∈ Finset.range (64 + m), (cfFun h j) ^ 2 := by
      let p : FieldT := ∑ j ∈ Finset.range (64 + m), cfFun h j • UField j
      have hp_lp : toLpC p = ∑ j ∈ Finset.range (64 + m), cfFun h j • U_Lp j := by
        dsimp only [p, toLpC, U_Lp]; rw [map_sum]
        refine Finset.sum_congr rfl fun j _ => map_smul (ContinuousMap.toLp 2 mu ℝ) _ _
      have hrew : hTail m = toLpC (h - p) := by rw [toLpC_sub, hp_lp]
      rw [hrew, norm_toLpC_sq]
      have hfun : (fun t : ISet => ((h - p) t) ^ 2) =
          fun t => (h t - ∑ j ∈ Finset.range (64 + m), cfFun h j * UFun j t) ^ 2 := by
        ext t
        have hp_ev : p t = ∑ j ∈ Finset.range (64 + m), cfFun h j * UFun j t := by
          dsimp only [p]; rw [ContinuousMap.coe_sum, Finset.sum_apply]
          refine Finset.sum_congr rfl fun j _ => rfl
        change (h t - p t) ^ 2 = _; rw [hp_ev]
      rw [hfun]
      exact l2_sub_partial_sum h h.continuous (64 + m)
    have hP := parseval_field h
    have ht1 := hP.1.hasSum.tendsto_sum_nat
    rw [hP.2] at ht1
    have ht2 : Tendsto (fun m : ℕ => ‖hTail m‖ ^ 2) atTop (nhds 0) := by
      have hsub := (tendsto_const_nhds (x := ∫ t : ISet, (h t) ^ 2 ∂mu)).sub
        (ht1.comp (tendsto_add_atTop_nat 64))
      rw [sub_self] at hsub
      refine hsub.congr fun m => ?_
      dsimp only [Function.comp_apply]; rw [Nat.add_comm m 64, ← hsq_eq m]
    have hrt := Real.continuous_sqrt.continuousAt.tendsto.comp ht2
    rw [Real.sqrt_zero] at hrt
    exact hrt.congr fun m => Real.sqrt_sq (norm_nonneg (hTail m))
  have hRHS_tend : Tendsto (fun m => L + (17 / 3 : ℝ) * ‖hTail m‖) atTop (nhds L) := by
    simpa using (tendsto_const_nhds (x := L)).add (htail_tend.const_mul (17 / 3))
  exact le_of_tendsto_of_tendsto hLHS_tend hRHS_tend (Filter.Eventually.of_forall hstep)

/-! ### Section 4: checkRefBall Soundness -/

private lemma sq_sub_le_max_corners (L U X r : ℝ) (hL : L ≤ X) (hU : X ≤ U) :
    ∃ b : Bool, (X - r) ^ 2 ≤ ((if b then U else L) - r) ^ 2 := by
  have hquad : 0 ≤ (U - X) * (X - L) := mul_nonneg (sub_nonneg.mpr hU) (sub_nonneg.mpr hL)
  rcases le_total (L + U) (2 * r) with hle | hge
  · refine ⟨false, ?_⟩; simp only [Bool.false_eq_true, ↓reduceIte]
    have h1 : 0 ≤ (2 * r - L - U) * (X - L) := mul_nonneg (by linarith) (sub_nonneg.mpr hL)
    linarith [show (L - r) ^ 2 - (X - r) ^ 2 = (2 * r - L - U) * (X - L) + (U - X) * (X - L) by ring]
  · refine ⟨true, ?_⟩; simp only [↓reduceIte]
    have h1 : 0 ≤ (L + U - 2 * r) * (U - X) := mul_nonneg (by linarith) (sub_nonneg.mpr hU)
    linarith [show (U - r) ^ 2 - (X - r) ^ 2 = (L + U - 2 * r) * (U - X) + (U - X) * (X - L) by ring]

private lemma checkRefBall_dist (b : Box) (hchk : checkRefBall b = true)
    (x : Fin 3 → ℝ) (hmem : inBox b x) :
    (x 0 - refApprox 0) ^ 2 + (x 1 - refApprox 1) ^ 2 + (x 2 - refApprox 2) ^ 2 < 9 / 100000000 := by
  set sm := max b.s0 (max b.s1 b.s2)
  set S : Int := Int.ofNat (Nat.pow 2 sm)
  set L0 : Int := b.l0 * Int.ofNat (Nat.pow 2 (sm - b.s0))
  set U0 : Int := b.u0 * Int.ofNat (Nat.pow 2 (sm - b.s0))
  set L1 : Int := b.l1 * Int.ofNat (Nat.pow 2 (sm - b.s1))
  set U1 : Int := b.u1 * Int.ofNat (Nat.pow 2 (sm - b.s1))
  set L2 : Int := b.l2 * Int.ofNat (Nat.pow 2 (sm - b.s2))
  set U2 : Int := b.u2 * Int.ofNat (Nat.pow 2 (sm - b.s2))
  set sd : Int := S * refDen
  set rhs : Int := 9 * sd * sd
  have hS_pos : (0 : ℝ) < (S : ℝ) := by
    dsimp only [S]; rw [Int.ofNat_eq_natCast, nat_pow_eq]; positivity
  have hpow_eq (s : Nat) (hs : s ≤ sm) : (2 : ℝ) ^ s * ((Int.ofNat (Nat.pow 2 (sm - s)) : Int) : ℝ) = (S : ℝ) := by
    dsimp only [S]; rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast, nat_pow_eq, nat_pow_eq]
    push_cast; rw [← pow_add, show s + (sm - s) = sm by omega]
  set x0 := x 0
  set x1 := x 1
  set x2 := x 2
  obtain ⟨hl0, hu0, hl1, hu1, hl2, hu2⟩ := hmem
  have hX0 : (L0 : ℝ) ≤ (S : ℝ) * x0 ∧ (S : ℝ) * x0 ≤ (U0 : ℝ) := by
    have hp := hpow_eq b.s0 (le_max_left _ _)
    have h2 : (0 : ℝ) < (2 : ℝ) ^ b.s0 := by positivity
    have hf0 : (0 : ℝ) < ((Int.ofNat (Nat.pow 2 (sm - b.s0)) : Int) : ℝ) := by
      rw [Int.ofNat_eq_natCast, nat_pow_eq]; positivity
    dsimp only [L0, U0]; rw [Int.cast_mul, Int.cast_mul, ← hp]
    constructor
    · have := mul_le_mul_of_nonneg_right ((div_le_iff₀ h2).mp hl0) hf0.le; linarith only [this]
    · have := mul_le_mul_of_nonneg_right ((le_div_iff₀ h2).mp hu0) hf0.le; linarith only [this]
  have hX1 : (L1 : ℝ) ≤ (S : ℝ) * x1 ∧ (S : ℝ) * x1 ≤ (U1 : ℝ) := by
    have hp := hpow_eq b.s1 (le_trans (le_max_left _ _) (le_max_right _ _))
    have h2 : (0 : ℝ) < (2 : ℝ) ^ b.s1 := by positivity
    have hf1 : (0 : ℝ) < ((Int.ofNat (Nat.pow 2 (sm - b.s1)) : Int) : ℝ) := by
      rw [Int.ofNat_eq_natCast, nat_pow_eq]; positivity
    dsimp only [L1, U1]; rw [Int.cast_mul, Int.cast_mul, ← hp]
    constructor
    · have := mul_le_mul_of_nonneg_right ((div_le_iff₀ h2).mp hl1) hf1.le; linarith only [this]
    · have := mul_le_mul_of_nonneg_right ((le_div_iff₀ h2).mp hu1) hf1.le; linarith only [this]
  have hX2 : (L2 : ℝ) ≤ (S : ℝ) * x2 ∧ (S : ℝ) * x2 ≤ (U2 : ℝ) := by
    have hp := hpow_eq b.s2 (le_trans (le_max_right _ _) (le_max_right _ _))
    have h2 : (0 : ℝ) < (2 : ℝ) ^ b.s2 := by positivity
    have hf2 : (0 : ℝ) < ((Int.ofNat (Nat.pow 2 (sm - b.s2)) : Int) : ℝ) := by
      rw [Int.ofNat_eq_natCast, nat_pow_eq]; positivity
    dsimp only [L2, U2]; rw [Int.cast_mul, Int.cast_mul, ← hp]
    constructor
    · have := mul_le_mul_of_nonneg_right ((div_le_iff₀ h2).mp hl2) hf2.le; linarith only [this]
    · have := mul_le_mul_of_nonneg_right ((le_div_iff₀ h2).mp hu2) hf2.le; linarith only [this]
  have hrefDen_pos : (0 : ℝ) < (refDen : ℝ) := by dsimp only [refDen]; norm_num
  obtain ⟨b0, hb0⟩ := sq_sub_le_max_corners ((L0 : ℝ) * (refDen : ℝ)) ((U0 : ℝ) * (refDen : ℝ))
    ((S : ℝ) * x0 * (refDen : ℝ)) ((refN0 : ℝ) * (S : ℝ)) (by nlinarith only [hX0.1, hrefDen_pos]) (by nlinarith only [hX0.2, hrefDen_pos])
  obtain ⟨b1, hb1⟩ := sq_sub_le_max_corners ((L1 : ℝ) * (refDen : ℝ)) ((U1 : ℝ) * (refDen : ℝ))
    ((S : ℝ) * x1 * (refDen : ℝ)) ((refN1 : ℝ) * (S : ℝ)) (by nlinarith only [hX1.1, hrefDen_pos]) (by nlinarith only [hX1.2, hrefDen_pos])
  obtain ⟨b2, hb2⟩ := sq_sub_le_max_corners ((L2 : ℝ) * (refDen : ℝ)) ((U2 : ℝ) * (refDen : ℝ))
    ((S : ℝ) * x2 * (refDen : ℝ)) ((refN2 : ℝ) * (S : ℝ)) (by nlinarith only [hX2.1, hrefDen_pos]) (by nlinarith only [hX2.2, hrefDen_pos])
  dsimp only [checkRefBall] at hchk
  simp only [Bool.and_eq_true] at hchk
  have hcorner : checkRefCorner L0 U0 L1 U1 L2 U2 S rhs b0 b1 b2 = true := by
    cases b0 <;> cases b1 <;> cases b2
    · exact hchk.1.1.1.1.1.1.1
    · exact hchk.1.1.1.1.1.1.2
    · exact hchk.1.1.1.1.1.2
    · exact hchk.1.1.1.1.2
    · exact hchk.1.1.1.2
    · exact hchk.1.1.2
    · exact hchk.1.2
    · exact hchk.2
  dsimp only [checkRefCorner] at hcorner
  simp only [decide_eq_true_eq] at hcorner
  have hcornerR : 100000000 *
      ((((if b0 then U0 else L0 : Int) : ℝ) * (refDen : ℝ) - (refN0 : ℝ) * (S : ℝ)) ^ 2 +
       2 * (((if b1 then U1 else L1 : Int) : ℝ) * (refDen : ℝ) - (refN1 : ℝ) * (S : ℝ)) ^ 2 +
       3 * (((if b2 then U2 else L2 : Int) : ℝ) * (refDen : ℝ) - (refN2 : ℝ) * (S : ℝ)) ^ 2) <
      9 * ((S : ℝ) * (refDen : ℝ)) ^ 2 := by
    have hcastR : ((100000000 * (((if b0 then U0 else L0) * refDen - refN0 * S) *
        ((if b0 then U0 else L0) * refDen - refN0 * S) +
        2 * ((if b1 then U1 else L1) * refDen - refN1 * S) *
          ((if b1 then U1 else L1) * refDen - refN1 * S) +
        3 * ((if b2 then U2 else L2) * refDen - refN2 * S) *
          ((if b2 then U2 else L2) * refDen - refN2 * S)) : Int) : ℝ) <
        ((9 * (S * refDen) * (S * refDen) : Int) : ℝ) := by exact_mod_cast hcorner
    simp only [Int.cast_mul, Int.cast_add, Int.cast_sub, Int.cast_ofNat] at hcastR
    linarith only [hcastR, show (((if b0 then U0 else L0 : Int) : ℝ) * (refDen : ℝ) - (refN0 : ℝ) * (S : ℝ)) ^ 2 =
        (((if b0 then U0 else L0 : Int) : ℝ) * (refDen : ℝ) - (refN0 : ℝ) * (S : ℝ)) *
        (((if b0 then U0 else L0 : Int) : ℝ) * (refDen : ℝ) - (refN0 : ℝ) * (S : ℝ)) by ring,
      show 2 * (((if b1 then U1 else L1 : Int) : ℝ) * (refDen : ℝ) - (refN1 : ℝ) * (S : ℝ)) ^ 2 =
        2 * (((if b1 then U1 else L1 : Int) : ℝ) * (refDen : ℝ) - (refN1 : ℝ) * (S : ℝ)) *
        (((if b1 then U1 else L1 : Int) : ℝ) * (refDen : ℝ) - (refN1 : ℝ) * (S : ℝ)) by ring,
      show 3 * (((if b2 then U2 else L2 : Int) : ℝ) * (refDen : ℝ) - (refN2 : ℝ) * (S : ℝ)) ^ 2 =
        3 * (((if b2 then U2 else L2 : Int) : ℝ) * (refDen : ℝ) - (refN2 : ℝ) * (S : ℝ)) *
        (((if b2 then U2 else L2 : Int) : ℝ) * (refDen : ℝ) - (refN2 : ℝ) * (S : ℝ)) by ring,
      show 9 * ((S : ℝ) * (refDen : ℝ)) ^ 2 = 9 * ((S : ℝ) * (refDen : ℝ)) * ((S : ℝ) * (refDen : ℝ)) by ring]
  have hcast_if (bt : Bool) (a1 a2 : Int) :
      ((if bt then a1 else a2 : Int) : ℝ) * (refDen : ℝ) =
        if bt then (a1 : ℝ) * (refDen : ℝ) else (a2 : ℝ) * (refDen : ℝ) := by
    cases bt <;> simp
  rw [hcast_if b0 U0 L0, hcast_if b1 U1 L1, hcast_if b2 U2 L2] at hcornerR
  have hlt_scaled : 100000000 *
      (((S : ℝ) * x0 * (refDen : ℝ) - (refN0 : ℝ) * (S : ℝ)) ^ 2 +
       ((S : ℝ) * x1 * (refDen : ℝ) - (refN1 : ℝ) * (S : ℝ)) ^ 2 +
       ((S : ℝ) * x2 * (refDen : ℝ) - (refN2 : ℝ) * (S : ℝ)) ^ 2) <
      9 * ((S : ℝ) * (refDen : ℝ)) ^ 2 := by
    have h1 := sq_nonneg ((S : ℝ) * x1 * (refDen : ℝ) - (refN1 : ℝ) * (S : ℝ))
    have h2 := sq_nonneg ((S : ℝ) * x2 * (refDen : ℝ) - (refN2 : ℝ) * (S : ℝ))
    linarith only [hcornerR, hb0, hb1, hb2, h1, h2]
  have hsd_pos : 0 < ((S : ℝ) * (refDen : ℝ)) ^ 2 := sq_pos_of_pos (mul_pos hS_pos hrefDen_pos)
  have hfac : ((S : ℝ) * x0 * (refDen : ℝ) - (refN0 : ℝ) * (S : ℝ)) ^ 2 +
      ((S : ℝ) * x1 * (refDen : ℝ) - (refN1 : ℝ) * (S : ℝ)) ^ 2 +
      ((S : ℝ) * x2 * (refDen : ℝ) - (refN2 : ℝ) * (S : ℝ)) ^ 2 =
      ((S : ℝ) * (refDen : ℝ)) ^ 2 *
        ((x0 - refApprox 0) ^ 2 + (x1 - refApprox 1) ^ 2 + (x2 - refApprox 2) ^ 2) := by
    dsimp only [refApprox, refN0, refN1, refN2, refDen]; norm_num; ring
  rw [hfac] at hlt_scaled
  have hlt2 : 100000000 * ((x0 - refApprox 0) ^ 2 + (x1 - refApprox 1) ^ 2 + (x2 - refApprox 2) ^ 2) < 9 :=
    lt_of_mul_lt_mul_left (by linarith only [hlt_scaled]) hsd_pos.le
  linarith only [hlt2]

set_option maxHeartbeats 1600000 in
theorem checkRefBall_sound (b : Box) (hchk : checkRefBall b = true)
    {c : Fin 5 → ℝ} (hc : c ∈ Tf076GroundEmbed.candSet)
    (hmem : inBox b (fun i : Fin 3 => cfFun (field5 c) i.val)) :
    c = cStar := by
  set W : FieldT := field5 c
  set x0 := cfFun W 0
  set x1 := cfFun W 1
  set x2 := cfFun W 2
  have hdist_approx : (x0 - refApprox 0) ^ 2 + (x1 - refApprox 1) ^ 2 + (x2 - refApprox 2) ^ 2 < 9 / 100000000 :=
    checkRefBall_dist b hchk (fun i : Fin 3 => cfFun W i.val) hmem
  -- Step 2: Set up h = W - WStarField and derive low3Sq < (1 / 1610)^2
  set h : FieldT := W - WStarField
  have hmodes_W (k : ℕ) : ((k : ℝ) + 1) * cfFun W k = cfFun (nsFun W) k := by
    have hspec := field5_spec c
    by_cases hk : k < 5
    · have hres := congrFun hc.1.1.2.1 ⟨k, hk⟩
      change cfFun (nsFun W) k / ((k : ℝ) + 1) - c ⟨k, hk⟩ = 0 at hres
      rw [hspec.1 ⟨k, hk⟩]
      have hpos : ((k : ℝ) + 1) ≠ 0 := by positivity
      have hdiv : cfFun (nsFun W) k / ((k : ℝ) + 1) = c ⟨k, hk⟩ := sub_eq_zero.mp hres
      rw [← hdiv]; field_simp [hpos]
    · exact hspec.2 k (not_lt.mp hk)
  have hmodes_S (k : ℕ) : ((k : ℝ) + 1) * cfFun WStarField k = cfFun (nsFun WStarField) k := by
    have hspec := field5_spec cStar
    rw [field5_cStar] at hspec
    by_cases hk : k < 5
    · have hres := congrFun residual5_cStar ⟨k, hk⟩
      change cfFun (nsFun (field5 cStar)) k / ((k : ℝ) + 1) - cStar ⟨k, hk⟩ = 0 at hres
      rw [field5_cStar] at hres
      rw [hspec.1 ⟨k, hk⟩]
      have hpos : ((k : ℝ) + 1) ≠ 0 := by positivity
      have hdiv : cfFun (nsFun WStarField) k / ((k : ℝ) + 1) = cStar ⟨k, hk⟩ := sub_eq_zero.mp hres
      rw [← hdiv]; field_simp [hpos]
    · exact hspec.2 k (not_lt.mp hk)
  have hcf_S0 : cfFun WStarField 0 = cStar 0 := by
    have hspec := (field5_spec cStar).1 0; rw [field5_cStar] at hspec; exact hspec
  have hcf_S1 : cfFun WStarField 1 = cStar 1 := by
    have hspec := (field5_spec cStar).1 1; rw [field5_cStar] at hspec; exact hspec
  have hcf_S2 : cfFun WStarField 2 = cStar 2 := by
    have hspec := (field5_spec cStar).1 2; rw [field5_cStar] at hspec; exact hspec
  have hlow3_lt : (cfFun h 0) ^ 2 + (cfFun h 1) ^ 2 + (cfFun h 2) ^ 2 < 2 / 10000000 := by
    have h0_eq : cfFun h 0 = x0 - cStar 0 := by
      have hsub := cf_sub W.continuous WStarField.continuous 0
      change cfFun h 0 = x0 - cfFun WStarField 0 at hsub
      rw [hsub, hcf_S0]
    have h1_eq : cfFun h 1 = x1 - cStar 1 := by
      have hsub := cf_sub W.continuous WStarField.continuous 1
      change cfFun h 1 = x1 - cfFun WStarField 1 at hsub
      rw [hsub, hcf_S1]
    have h2_eq : cfFun h 2 = x2 - cStar 2 := by
      have hsub := cf_sub W.continuous WStarField.continuous 2
      change cfFun h 2 = x2 - cfFun WStarField 2 at hsub
      rw [hsub, hcf_S2]
    have ha0 : -(1 / 1000000 : ℝ) ≤ cStar 0 - refApprox 0 ∧ cStar 0 - refApprox 0 ≤ 1 / 1000000 :=
      abs_le.mp (cStar_low3_approx 0)
    have ha1 : -(1 / 1000000 : ℝ) ≤ cStar 1 - refApprox 1 ∧ cStar 1 - refApprox 1 ≤ 1 / 1000000 :=
      abs_le.mp (cStar_low3_approx 1)
    have ha2 : -(1 / 1000000 : ℝ) ≤ cStar 2 - refApprox 2 ∧ cStar 2 - refApprox 2 ≤ 1 / 1000000 :=
      abs_le.mp (cStar_low3_approx 2)
    have hs0 : (x0 - cStar 0) ^ 2 ≤ 2 * (x0 - refApprox 0) ^ 2 + 2 * (cStar 0 - refApprox 0) ^ 2 := by
      nlinarith only [sq_nonneg ((x0 - refApprox 0) + (cStar 0 - refApprox 0))]
    have hs1 : (x1 - cStar 1) ^ 2 ≤ 2 * (x1 - refApprox 1) ^ 2 + 2 * (cStar 1 - refApprox 1) ^ 2 := by
      nlinarith only [sq_nonneg ((x1 - refApprox 1) + (cStar 1 - refApprox 1))]
    have hs2 : (x2 - cStar 2) ^ 2 ≤ 2 * (x2 - refApprox 2) ^ 2 + 2 * (cStar 2 - refApprox 2) ^ 2 := by
      nlinarith only [sq_nonneg ((x2 - refApprox 2) + (cStar 2 - refApprox 2))]
    have he0 : (cStar 0 - refApprox 0) ^ 2 ≤ (1 / 1000000 : ℝ) ^ 2 := by nlinarith only [ha0.1, ha0.2]
    have he1 : (cStar 1 - refApprox 1) ^ 2 ≤ (1 / 1000000 : ℝ) ^ 2 := by nlinarith only [ha1.1, ha1.2]
    have he2 : (cStar 2 - refApprox 2) ^ 2 ≤ (1 / 1000000 : ℝ) ^ 2 := by nlinarith only [ha2.1, ha2.2]
    rw [h0_eq, h1_eq, h2_eq]
    linarith only [hdist_approx, hs0, hs1, hs2, he0, he1, he2]
  -- Step 3: Suppose c ≠ cStar, get E > 0, and derive contradiction
  by_contra hne
  obtain ⟨hsum_e, _, hA0_le⟩ := Tf076HighBlock.diff_l2_sq_le_seven_thirds_low3_mul_eNorm W WStarField hmodes_W hmodes_S
  set A0 : ℝ := ∫ t : ISet, (h t) ^ 2 ∂mu
  set E : ℝ := Real.sqrt (∑' k : ℕ, ((k : ℝ) + 1) * (cfFun h k) ^ 2)
  have hE_pos : 0 < E := by
    have hE_nn : 0 ≤ ∑' k : ℕ, ((k : ℝ) + 1) * (cfFun h k) ^ 2 := tsum_nonneg fun _ => by positivity
    refine Real.sqrt_pos.mpr (lt_of_le_of_ne hE_nn ?_)
    intro hzero
    apply hne
    funext i
    have hle : ((i.val : ℝ) + 1) * (cfFun h i.val) ^ 2 ≤ ∑' k : ℕ, ((k : ℝ) + 1) * (cfFun h k) ^ 2 :=
      hsum_e.le_tsum i.val fun _ _ => by positivity
    rw [← hzero] at hle
    have hcf0 : cfFun h i.val = 0 :=
      sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (cfFun h i.val), (by positivity : (0 : ℝ) < (i.val : ℝ) + 1)])
    have hsub := cf_sub W.continuous WStarField.continuous i.val
    change cfFun h i.val = cfFun W i.val - cfFun WStarField i.val at hsub
    rw [hsub, (field5_spec c).1 i] at hcf0
    have hspecS := (field5_spec cStar).1 i
    rw [field5_cStar] at hspecS
    rw [hspecS] at hcf0
    linarith
  -- Bound A2 ≤ 36 * A0 via src_lip + Parseval on nsFun W - nsFun WStarField
  let dNS : FieldT := ⟨fun t => nsFun W t - nsFun WStarField t, (continuous_ns W).sub (continuous_ns WStarField)⟩
  have hdNS_cf (k : ℕ) : cfFun dNS k = ((k : ℝ) + 1) * cfFun h k := by
    have h1 : cfFun dNS k = cfFun (nsFun W) k - cfFun (nsFun WStarField) k :=
      cf_sub (continuous_ns W) (continuous_ns WStarField) k
    have h2 : cfFun h k = cfFun W k - cfFun WStarField k := cf_sub W.continuous WStarField.continuous k
    rw [h1, ← hmodes_W k, ← hmodes_S k, h2]; ring
  have hdNS_parse := parseval_field dNS
  have hc2 : Summable (fun k : ℕ => ((k : ℝ) + 1) ^ 2 * (cfFun h k) ^ 2) := by
    refine hdNS_parse.1.congr fun k => ?_
    rw [hdNS_cf k, mul_pow]
  have hA2_le : (∑' k : ℕ, ((k : ℝ) + 1) ^ 2 * (cfFun h k) ^ 2) ≤ 36 * A0 := by
    have heq1 : (∑' k : ℕ, ((k : ℝ) + 1) ^ 2 * (cfFun h k) ^ 2) = ∫ t : ISet, (dNS t) ^ 2 ∂mu := by
      rw [← hdNS_parse.2]
      refine tsum_congr fun k => by rw [hdNS_cf k, mul_pow]
    rw [heq1]
    dsimp only [A0]; rw [← integral_const_mul]
    refine integral_mono (integrable_mu_of_continuous (dNS.continuous.pow 2))
      (integrable_mu_of_continuous (continuous_const.mul (h.continuous.pow 2))) fun t => ?_
    have hlip := src_lip t (W t) (WStarField t)
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hlip 2
    rw [sq_abs, mul_pow, sq_abs] at hsq
    change (nsFun W t - nsFun WStarField t) ^ 2 ≤ 36 * (W t - WStarField t) ^ 2
    nlinarith only [hsq, sq_nonneg (W t - WStarField t)]
  have hl4 := field_l4_bound h hc2 hA2_le
  -- Set up remainder field r and bound L ≤ 69 * A0
  let r : FieldT := ⟨fun t => nsFun W t - nsFun WStarField t - phiStar t * h t,
    ((continuous_ns W).sub (continuous_ns WStarField)).sub (continuous_phiStar.mul h.continuous)⟩
  have hW_box (t : ISet) : |vFun t * W t| ≤ 3 ∧ |(1 - vFun t) * W t| ≤ 12 / 25 := by
    obtain ⟨hnn, h1, h2⟩ := hc.1.1.2.2.1 t
    have hv0 := (vFun_bounds t).1
    have hv1 := (vFun_bounds t).2
    exact ⟨by rw [abs_of_nonneg (mul_nonneg hv0 hnn)]; exact h1,
      by rw [abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hv1) hnn)]; exact h2⟩
  have hr_pt (t : ISet) : |r t| ≤ 5 * (h t) ^ 2 := nsFun_taylor_rem_five W hW_box t
  have hr_cf_eq (k : ℕ) : ((k : ℝ) + 1) * cfFun h k - cfFun (fun t => phiStar t * h t) k = cfFun r k := by
    have h1 : cfFun r k = cfFun dNS k - cfFun (fun t => phiStar t * h t) k :=
      cf_sub dNS.continuous (continuous_phiStar.mul h.continuous) k
    rw [h1, hdNS_cf k]
  have hspec_low := spectral_lower_bound h r hr_cf_eq hsum_e
  -- Bound L^2 = ∑' (cfFun r k)^2 / (k + 1) ≤ (69 * A0)^2 by splitting at N = 8
  have hsum_r : Summable (fun k : ℕ => (cfFun r k) ^ 2 / ((k : ℝ) + 1)) := by
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_) (parseval_field r).1
    exact div_le_self (sq_nonneg _) (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have hL_sq_le : (∑' k : ℕ, (cfFun r k) ^ 2 / ((k : ℝ) + 1)) ≤ (69 * A0) ^ 2 := by
    rw [← hsum_r.sum_add_tsum_nat_add 8]
    have hhead : (∑ k ∈ Finset.range 8, (cfFun r k) ^ 2 / ((k : ℝ) + 1)) ≤ 900 * A0 ^ 2 := by
      have hterm (k : ℕ) : (cfFun r k) ^ 2 / ((k : ℝ) + 1) ≤ 25 * ((k : ℝ) + 1) * A0 ^ 2 := by
        have hcf_le : |cfFun r k| ≤ 5 * ((k : ℝ) + 1) * A0 := by
          dsimp only [cfFun, A0]
          rw [← integral_const_mul]
          refine le_trans abs_integral_le_integral_abs ?_
          refine integral_mono (integrable_mu_of_continuous ((r.continuous.mul (continuous_U k)).abs))
            (integrable_mu_of_continuous (continuous_const.mul (h.continuous.pow 2))) fun t => ?_
          rw [abs_mul]
          have h1 := mul_le_mul (hr_pt t) (abs_U_le k t) (abs_nonneg _) (by positivity)
          linarith
        have hsq : (cfFun r k) ^ 2 ≤ (5 * ((k : ℝ) + 1) * A0) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hcf_le 2
        have hkpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        rw [div_le_iff₀ hkpos]
        linarith [show (5 * ((k : ℝ) + 1) * A0) ^ 2 = 25 * ((k : ℝ) + 1) * A0 ^ 2 * ((k : ℝ) + 1) by ring]
      calc ∑ k ∈ Finset.range 8, (cfFun r k) ^ 2 / ((k : ℝ) + 1)
          ≤ ∑ k ∈ Finset.range 8, 25 * ((k : ℝ) + 1) * A0 ^ 2 := Finset.sum_le_sum fun k _ => hterm k
        _ = 900 * A0 ^ 2 := by
            simp only [Finset.sum_range_succ, Finset.sum_range_zero]; ring
    have htail : (∑' n : ℕ, (cfFun r (n + 8)) ^ 2 / (((n + 8 : ℕ) : ℝ) + 1)) ≤ (34000 / 9 : ℝ) * A0 ^ 2 := by
      have hP_r := parseval_field r
      have h1 : (∑' n : ℕ, (cfFun r (n + 8)) ^ 2 / (((n + 8 : ℕ) : ℝ) + 1)) ≤
          ∑' n : ℕ, (1 / 9 : ℝ) * (cfFun r (n + 8)) ^ 2 := by
        refine ((summable_nat_add_iff 8).mpr hsum_r).tsum_le_tsum (fun n => ?_)
          (((summable_nat_add_iff 8).mpr hP_r.1).mul_left (1 / 9))
        have hge9 : (9 : ℝ) ≤ ((n + 8 : ℕ) : ℝ) + 1 := by exact_mod_cast (by omega : 9 ≤ n + 8 + 1)
        rw [div_eq_mul_inv, mul_comm (1 / 9 : ℝ)]
        exact mul_le_mul_of_nonneg_left (by rw [one_div]; exact inv_anti₀ (by norm_num) hge9) (sq_nonneg _)
      have h2 : (∑' n : ℕ, (1 / 9 : ℝ) * (cfFun r (n + 8)) ^ 2) ≤ (1 / 9 : ℝ) * (∫ t : ISet, (r t) ^ 2 ∂mu) := by
        rw [tsum_mul_left, ← hP_r.2]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hsp := hP_r.1.sum_add_tsum_nat_add 8
        have hnn : 0 ≤ ∑ k ∈ Finset.range 8, (cfFun r k) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
        linarith
      have h3 : (∫ t : ISet, (r t) ^ 2 ∂mu) ≤ 25 * ∫ t : ISet, (h t) ^ 4 ∂mu := by
        rw [← integral_const_mul]
        refine integral_mono (integrable_mu_of_continuous (r.continuous.pow 2))
          (integrable_mu_of_continuous (continuous_const.mul (h.continuous.pow 4))) fun t => ?_
        have hsq := pow_le_pow_left₀ (abs_nonneg _) (hr_pt t) 2
        rw [sq_abs] at hsq
        linarith [show (5 * (h t) ^ 2) ^ 2 = 25 * (h t) ^ 4 by ring]
      linarith
    linarith [sq_nonneg A0]
  have hA0_nn : 0 ≤ A0 := integral_nonneg fun _ => sq_nonneg _
  have hL_le : Real.sqrt (∑' k : ℕ, (cfFun r k) ^ 2 / ((k : ℝ) + 1)) ≤ 69 * A0 := by
    calc Real.sqrt _ ≤ Real.sqrt ((69 * A0) ^ 2) := Real.sqrt_le_sqrt hL_sq_le
      _ = 69 * A0 := Real.sqrt_sq (by positivity)
  have hE_chain : (1 / 10 : ℝ) * E ≤ 161 * Real.sqrt ((cfFun h 0) ^ 2 + (cfFun h 1) ^ 2 + (cfFun h 2) ^ 2) * E := by
    have h1 : (1 / 10 : ℝ) * E ≤ 69 * A0 := le_trans hspec_low hL_le
    have h2 : 69 * A0 ≤ 69 * ((7 / 3 : ℝ) * Real.sqrt ((cfFun h 0) ^ 2 + (cfFun h 1) ^ 2 + (cfFun h 2) ^ 2) * E) :=
      mul_le_mul_of_nonneg_left hA0_le (by norm_num)
    linarith
  have hsqrt_ge : (1 / 10 : ℝ) ≤ 161 * Real.sqrt ((cfFun h 0) ^ 2 + (cfFun h 1) ^ 2 + (cfFun h 2) ^ 2) :=
    le_of_mul_le_mul_right hE_chain hE_pos
  have hsq_ge : (1 / 1610 : ℝ) ^ 2 ≤ (cfFun h 0) ^ 2 + (cfFun h 1) ^ 2 + (cfFun h 2) ^ 2 := by
    have h1 : (1 / 1610 : ℝ) ≤ Real.sqrt ((cfFun h 0) ^ 2 + (cfFun h 1) ^ 2 + (cfFun h 2) ^ 2) := by linarith
    have h2 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 1610) h1 2
    rwa [Real.sq_sqrt (by positivity)] at h2
  norm_num at hsq_ge
  linarith

end Tf076RefBallSound
