import Mathlib
import Conjectures.Goldbach.CosetLograngeAp
import Conjectures.Goldbach.AntParamBanerjeeRahamanZneg2Chen.Zneg2Arithmetic
import Conjectures.Goldbach.AntParamBanerjeeRahamanZneg2Chen.Zneg2Characters
import Conjectures.Goldbach.AntParamBanerjeeRahamanZneg2Chen.Zneg2LargeSieve
import Conjectures.Goldbach.AntParamBanerjeeRahamanZneg2Chen.Zneg2PNT

/-!
# Unified Gaussian Bilinear Bombieri–Vinogradov Theorem

This module proves a unified bilinear Bombieri–Vinogradov theorem over `ℤ[i]` (`gaussian_bilinear_bv`)
that simultaneously handles:
1. Type II sums in Gaussian Vaughan's identity (`α = a_U`, `β = Λ`), and
2. Chen's bilinear triple-prime set `B̃` (`α` = semiprime multiplicity `≤ 2`, `β` = prime indicator).

Main ingredients:
- `sum_gTau_pow_div_gnorm_le`: `k`-th moment of the Gaussian divisor function over `gPrimaryBall X`,
- `card_gPrimaryBall_annulus_le`: lattice-point count in a thin norm annulus `X / (1 + Δ) < N(z) ≤ X`,
- `dyadic_bilinear_large_sieve` and `dyadic_linear_large_sieve`: dyadic corollaries of `gaussian_large_sieve`,
- `gMu_coprime_indicator` and `sum_inv_gPhi_common_multiples`: reduction from imprimitive characters
  mod `d` to primitive characters mod `c ∣ d` via Möbius expansion of `IsCoprime m (d / c)`,
- Fine-box separation `(1 + Δ)^j` with `Δ = (log X)^{-(4 A + 600)}`, bounding the boundary strip
  directly via `dyadic_linear_large_sieve` + 8th moment of `gTau`, large conductors via
  `dyadic_bilinear_large_sieve`, and small conductors via Siegel–Walfisz on `β`.
-/

namespace Zneg2Chen

open scoped BigOperators
open Finset Complex Real Classical

noncomputable section

lemma card_gPrimaryBall_le_20 (X : ℕ) :
    ((gPrimaryBall X).card : ℝ) ≤ 20 * (X : ℝ) := by
  by_cases hX : X = 0
  · subst hX
    have hemp : gPrimaryBall 0 = ∅ := by
      ext z; simp only [mem_gPrimaryBall, notMem_empty, iff_false]
      intro ⟨hzp, hz0⟩; have := (gnorm_pos_iff z).2 (isPrimary_ne_zero hzp); omega
    simp [hemp]
  · exact card_gPrimaryBall_le_twenty (Nat.pos_of_ne_zero hX)

private lemma sum_le_sum_of_injOn_nonneg {α β : Type*} [DecidableEq β] {s : Finset α} {t : Finset β}
    {f : β → ℝ} (i : α → β) (hmaps : ∀ a ∈ s, i a ∈ t)
    (hinj : ∀ a1 ∈ s, ∀ a2 ∈ s, i a1 = i a2 → a1 = a2)
    (hf : ∀ b ∈ t, 0 ≤ f b) :
    ∑ a ∈ s, f (i a) ≤ ∑ b ∈ t, f b := by
  calc ∑ a ∈ s, f (i a)
      = ∑ b ∈ s.image i, f b := (Finset.sum_image hinj).symm
    _ ≤ ∑ b ∈ t, f b :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.2 hmaps) fun b hb _ => hf b hb

private lemma ne_zero_of_associated {a b : ZInt} (h : Associated a b) (hb : b ≠ 0) : a ≠ 0 :=
  fun ha => hb ((associated_zero_iff_eq_zero _).1 (ha ▸ h.symm))

private lemma gDiv_mul_left {a b : ZInt} (ha : a ≠ 0) : (a * b) / a = b :=
  mul_left_cancel₀ ha (EuclideanDomain.mul_div_cancel' ha (dvd_mul_right a b))

lemma sum_biUnion_le_sum {α β : Type*} [DecidableEq β] {s : Finset α} {t : α → Finset β} {f : β → ℝ}
    (hf : ∀ b, 0 ≤ f b) :
    ∑ b ∈ s.biUnion t, f b ≤ ∑ a ∈ s, ∑ b ∈ t a, f b := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hun : ∑ b ∈ t a ∪ s.biUnion t, f b ≤ (∑ b ∈ t a, f b) + ∑ b ∈ s.biUnion t, f b := by
      have h := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
      have hnn : 0 ≤ ∑ b ∈ t a ∩ s.biUnion t, f b := Finset.sum_nonneg fun b _ => hf b
      linarith only [h, hnn]
    linarith only [hun, ih]

/-! ### Section 1: Higher moments of `gTau`, thin annulus count, and `gPrimaryLcm` -/

/-- `k`-th moment of `gTau(a) / N(a)` over `gPrimaryBall X`. -/
lemma sum_gTau_pow_div_gnorm_le (k : ℕ) {X : ℕ} (hX : 1 ≤ X) :
    ∑ a ∈ gPrimaryBall X, ((gTau a : ℝ) ^ k) / (gnorm a : ℝ) ≤
      (20 * (Real.log (X : ℝ) + 1)) ^ (2 ^ k) := by
  induction k with
  | zero =>
    simp only [pow_zero, pow_one]
    exact sum_inv_gnorm_le hX
  | succ k ih =>
    have hstep : ∑ a ∈ gPrimaryBall X, ((gTau a : ℝ) ^ (k + 1)) / (gnorm a : ℝ) ≤
        ∑ a ∈ gPrimaryBall X, ∑ d ∈ gDivisors a,
          (((gTau d : ℝ) ^ k) / (gnorm d : ℝ)) *
            (((gTau (primary (a / d)) : ℝ) ^ k) / (gnorm (primary (a / d)) : ℝ)) := by
      refine Finset.sum_le_sum fun a ha => ?_
      have ha0 : a ≠ 0 := isPrimary_ne_zero (mem_gPrimaryBall.1 ha).1
      have htau_pow : ((gTau a : ℝ) ^ (k + 1)) ≤
          ∑ d ∈ gDivisors a, ((gTau d : ℝ) ^ k) * ((gTau (primary (a / d)) : ℝ) ^ k) := by
        have h1 : (gTau a : ℝ) ^ (k + 1) = ∑ _d ∈ gDivisors a, (gTau a : ℝ) ^ k := by
          rw [Finset.sum_const, nsmul_eq_mul, pow_succ', gTau]
        rw [h1]
        refine Finset.sum_le_sum fun d hd => ?_
        have hd_dvd : d ∣ a := (mem_gDivisors.1 hd).2.2
        have hd0 : d ≠ 0 := isPrimary_ne_zero (mem_gDivisors.1 hd).2.1
        have hq0 : primary (a / d) ≠ 0 := by
          intro h0
          apply ha0
          have hq : a / d = 0 := by
            have := primary_associated (a / d)
            rw [h0] at this
            exact (associated_zero_iff_eq_zero _).1 this.symm
          rw [← EuclideanDomain.mul_div_cancel' hd0 hd_dvd, hq, mul_zero]
        have hass : Associated (d * primary (a / d)) a := by
          have h1' : Associated (primary (a / d)) (a / d) := primary_associated (a / d)
          have h2' := h1'.mul_left d
          rwa [EuclideanDomain.mul_div_cancel' hd0 hd_dvd] at h2'
        have htau_le : gTau a ≤ gTau d * gTau (primary (a / d)) := by
          rcases hass with ⟨u, hu⟩
          conv_lhs => rw [← hu, mul_comm (d * primary (a / d)) (u : ZInt), gTau_unit_mul u.isUnit]
          exact gTau_mul_le hd0 hq0
        have htau_r : (gTau a : ℝ) ≤ (gTau d : ℝ) * (gTau (primary (a / d)) : ℝ) := by
          exact_mod_cast htau_le
        calc (gTau a : ℝ) ^ k
            ≤ ((gTau d : ℝ) * (gTau (primary (a / d)) : ℝ)) ^ k :=
              pow_le_pow_left₀ (Nat.cast_nonneg _) htau_r k
          _ = (gTau d : ℝ) ^ k * (gTau (primary (a / d)) : ℝ) ^ k := mul_pow _ _ _
      calc ((gTau a : ℝ) ^ (k + 1)) / (gnorm a : ℝ)
          ≤ (∑ d ∈ gDivisors a, ((gTau d : ℝ) ^ k) * ((gTau (primary (a / d)) : ℝ) ^ k)) / (gnorm a : ℝ) :=
            div_le_div_of_nonneg_right htau_pow (Nat.cast_nonneg _)
        _ = ∑ d ∈ gDivisors a, (((gTau d : ℝ) ^ k) * ((gTau (primary (a / d)) : ℝ) ^ k)) / (gnorm a : ℝ) :=
            Finset.sum_div _ _ _
        _ = ∑ d ∈ gDivisors a,
              (((gTau d : ℝ) ^ k) / (gnorm d : ℝ)) *
                (((gTau (primary (a / d)) : ℝ) ^ k) / (gnorm (primary (a / d)) : ℝ)) := by
            refine Finset.sum_congr rfl fun d hd => ?_
            have hd_dvd : d ∣ a := (mem_gDivisors.1 hd).2.2
            have hd0 : d ≠ 0 := isPrimary_ne_zero (mem_gDivisors.1 hd).2.1
            have hgn : (gnorm a : ℝ) = (gnorm d : ℝ) * (gnorm (primary (a / d)) : ℝ) := by
              rw [gnorm_primary, ← Nat.cast_mul, ← gnorm_mul, EuclideanDomain.mul_div_cancel' hd0 hd_dvd]
            rw [hgn, mul_div_mul_comm]
    have hbij : ∑ a ∈ gPrimaryBall X, ∑ d ∈ gDivisors a,
          (((gTau d : ℝ) ^ k) / (gnorm d : ℝ)) *
            (((gTau (primary (a / d)) : ℝ) ^ k) / (gnorm (primary (a / d)) : ℝ)) ≤
        (∑ d ∈ gPrimaryBall X, ((gTau d : ℝ) ^ k) / (gnorm d : ℝ)) *
          (∑ e ∈ gPrimaryBall X, ((gTau e : ℝ) ^ k) / (gnorm e : ℝ)) := by
      let f : ZInt → ℝ := fun z => ((gTau z : ℝ) ^ k) / (gnorm z : ℝ)
      have hf_nn : ∀ z, 0 ≤ f z := fun z => by dsimp only [f]; positivity
      rw [Finset.sum_mul_sum, ← Finset.sum_product']
      rw [Finset.sum_sigma']
      change ∑ x ∈ (gPrimaryBall X).sigma gDivisors, f x.2 * f (primary (x.1 / x.2)) ≤
        ∑ p ∈ (gPrimaryBall X) ×ˢ (gPrimaryBall X), f p.1 * f p.2
      refine sum_le_sum_of_injOn_nonneg (f := fun p : ZInt × ZInt => f p.1 * f p.2)
        (fun x : (_ : ZInt) × ZInt => (x.2, primary (x.1 / x.2))) ?_ ?_ ?_
      · intro x hx
        rcases Finset.mem_sigma.1 hx with ⟨ha, hd⟩
        rcases mem_gPrimaryBall.1 ha with ⟨hap, haX⟩
        rcases mem_gDivisors.1 hd with ⟨_, hdp, hd_dvd⟩
        have ha0 : x.1 ≠ 0 := isPrimary_ne_zero hap
        have hd0 : x.2 ≠ 0 := isPrimary_ne_zero hdp
        have hq0 : x.1 / x.2 ≠ 0 := by
          intro h0; apply ha0; rw [← EuclideanDomain.mul_div_cancel' hd0 hd_dvd, h0, mul_zero]
        have hgn : gnorm x.1 = gnorm x.2 * gnorm (x.1 / x.2) := by
          rw [← gnorm_mul, EuclideanDomain.mul_div_cancel' hd0 hd_dvd]
        have hd_le : gnorm x.2 ≤ X := (Nat.le_mul_of_pos_right _ ((gnorm_pos_iff _).2 hq0)).trans (hgn ▸ haX)
        have hq_le : gnorm (primary (x.1 / x.2)) ≤ X := by
          rw [gnorm_primary]
          exact (Nat.le_mul_of_pos_left _ ((gnorm_pos_iff _).2 hd0)).trans (hgn ▸ haX)
        exact Finset.mem_product.2 ⟨mem_gPrimaryBall.2 ⟨hdp, hd_le⟩,
          mem_gPrimaryBall.2 ⟨isPrimary_primary hq0, hq_le⟩⟩
      · intro x1 hx1 x2 hx2 heq
        rcases Finset.mem_sigma.1 hx1 with ⟨ha1, hd1⟩
        rcases Finset.mem_sigma.1 hx2 with ⟨ha2, hd2⟩
        have h2 : x1.2 = x2.2 := congrArg Prod.fst heq
        have hq : primary (x1.1 / x1.2) = primary (x2.1 / x2.2) := congrArg Prod.snd heq
        have h1 : x1.1 = x2.1 := by
          have hd0 : x1.2 ≠ 0 := isPrimary_ne_zero (mem_gDivisors.1 hd1).2.1
          have hass1 : Associated (x1.2 * primary (x1.1 / x1.2)) x1.1 := by
            have h := (primary_associated (x1.1 / x1.2)).mul_left x1.2
            rwa [EuclideanDomain.mul_div_cancel' hd0 (mem_gDivisors.1 hd1).2.2] at h
          have hass2 : Associated (x1.2 * primary (x1.1 / x1.2)) x2.1 := by
            rw [hq, h2]
            have h := (primary_associated (x2.1 / x2.2)).mul_left x2.2
            rwa [EuclideanDomain.mul_div_cancel' (h2 ▸ hd0) (mem_gDivisors.1 hd2).2.2] at h
          exact primary_unique (mem_gPrimaryBall.1 ha1).1 (mem_gPrimaryBall.1 ha2).1
            (hass1.symm.trans hass2)
        cases x1; cases x2; simp only at h1 h2; subst h1; subst h2; rfl
      · intro p _; exact mul_nonneg (hf_nn p.1) (hf_nn p.2)
    have hnn : 0 ≤ ∑ d ∈ gPrimaryBall X, ((gTau d : ℝ) ^ k) / (gnorm d : ℝ) :=
      Finset.sum_nonneg fun _ _ => by positivity
    calc ∑ a ∈ gPrimaryBall X, ((gTau a : ℝ) ^ (k + 1)) / (gnorm a : ℝ)
        ≤ (∑ d ∈ gPrimaryBall X, ((gTau d : ℝ) ^ k) / (gnorm d : ℝ)) *
            (∑ e ∈ gPrimaryBall X, ((gTau e : ℝ) ^ k) / (gnorm e : ℝ)) := hstep.trans hbij
      _ ≤ (20 * (Real.log (X : ℝ) + 1)) ^ (2 ^ k) * (20 * (Real.log (X : ℝ) + 1)) ^ (2 ^ k) :=
          mul_le_mul ih ih hnn (by
            have : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
            have := Real.log_nonneg this
            positivity)
      _ = (20 * (Real.log (X : ℝ) + 1)) ^ (2 ^ (k + 1)) := by
          rw [← pow_add, pow_succ, mul_two]

/-- `k`-th moment of `gTau(a)` over `gPrimaryBall X`. -/
lemma sum_gTau_pow_le (k : ℕ) {X : ℕ} (hX : 1 ≤ X) :
    ∑ a ∈ gPrimaryBall X, (gTau a : ℝ) ^ k ≤
      (X : ℝ) * (20 * (Real.log (X : ℝ) + 1)) ^ (2 ^ k) := by
  calc ∑ a ∈ gPrimaryBall X, (gTau a : ℝ) ^ k
      ≤ ∑ a ∈ gPrimaryBall X, (X : ℝ) * (((gTau a : ℝ) ^ k) / (gnorm a : ℝ)) := by
        refine Finset.sum_le_sum fun a ha => ?_
        rcases mem_gPrimaryBall.1 ha with ⟨hpa, haX⟩
        have hgn_pos : (0 : ℝ) < (gnorm a : ℝ) := by exact_mod_cast (gnorm_pos_iff a).2 (isPrimary_ne_zero hpa)
        have haX_r : (gnorm a : ℝ) ≤ (X : ℝ) := by exact_mod_cast haX
        rw [mul_div_assoc', le_div_iff₀ hgn_pos]
        calc (gTau a : ℝ) ^ k * (gnorm a : ℝ)
            ≤ (gTau a : ℝ) ^ k * (X : ℝ) := mul_le_mul_of_nonneg_left haX_r (by positivity)
          _ = (X : ℝ) * (gTau a : ℝ) ^ k := mul_comm _ _
    _ = (X : ℝ) * ∑ a ∈ gPrimaryBall X, ((gTau a : ℝ) ^ k) / (gnorm a : ℝ) := by
        rw [← Finset.mul_sum]
    _ ≤ (X : ℝ) * (20 * (Real.log (X : ℝ) + 1)) ^ (2 ^ k) :=
        mul_le_mul_of_nonneg_left (sum_gTau_pow_div_gnorm_le k hX) (Nat.cast_nonneg X)

/-- Lattice-point bound for a thin primary norm annulus `X / (1 + Δ) < N(z) ≤ X`. -/
lemma card_gPrimaryBall_annulus_le {X : ℕ} (hX : 1 ≤ X) {Δ : ℝ} (hΔ : 0 < Δ) (_hΔ1 : Δ ≤ 1) :
    (((gPrimaryBall X).filter (fun z => (X : ℝ) / (1 + Δ) < (gnorm z : ℝ))).card : ℝ) ≤
      4 * Δ * (X : ℝ) + 20 * Real.sqrt (X : ℝ) + 60 := by
  let Y : ℕ := ⌊(X : ℝ) / (1 + Δ)⌋₊
  have hYX : Y ≤ X := by
    have h1 : (X : ℝ) / (1 + Δ) ≤ (X : ℝ) := div_le_self (Nat.cast_nonneg X) (by linarith only [hΔ])
    exact Nat.floor_le_of_le (by exact_mod_cast h1)
  have hsub : (gPrimaryBall X).filter (fun z => (X : ℝ) / (1 + Δ) < (gnorm z : ℝ)) ⊆
      gPrimaryBall X \ gPrimaryBall Y := by
    intro z hz
    rcases Finset.mem_filter.1 hz with ⟨hzX, hgt⟩
    refine Finset.mem_sdiff.2 ⟨hzX, fun hzY => ?_⟩
    have hle : (gnorm z : ℝ) ≤ (Y : ℝ) := by exact_mod_cast (mem_gPrimaryBall.1 hzY).2
    have hYle : (Y : ℝ) ≤ (X : ℝ) / (1 + Δ) := Nat.floor_le (by positivity)
    linarith only [hgt, hle, hYle]
  have hPsub : gPrimaryBall Y ⊆ gPrimaryBall X := fun z hz =>
    mem_gPrimaryBall.2 ⟨(mem_gPrimaryBall.1 hz).1, (mem_gPrimaryBall.1 hz).2.trans hYX⟩
  have hcard_ball : ∀ N : ℕ, 2 * ((gPrimaryBall N).card : ℝ) = ((gBall N).card : ℝ) - 1 := by
    intro N
    have h1 : ((gBallPos N).card : ℝ) = 2 * ((gPrimaryBall N).card : ℝ) := by
      have hsum := sum_gBallPos_eq_sum_units_primary N (fun _ => (1 : ℝ))
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one, card_gUnits] at hsum
      push_cast at hsum
      linarith only [hsum]
    have h0_mem : (0 : ZInt) ∈ gBall N := by
      simp [mem_gBall, gnorm_zero]
    have hpos_eq : gBallPos N = (gBall N).erase 0 := by
      ext z; simp only [mem_gBallPos, Finset.mem_erase, mem_gBall]
    rw [hpos_eq, Finset.card_erase_of_mem h0_mem] at h1
    have hge1 : 1 ≤ (gBall N).card := Finset.card_pos.2 ⟨0, h0_mem⟩
    have hcast : (((gBall N).card - 1 : ℕ) : ℝ) = ((gBall N).card : ℝ) - 1 := by
      rw [Nat.cast_sub hge1, Nat.cast_one]
    linarith only [h1, hcast]
  have hdisk : ∀ N : ℕ, |((gBall N).card : ℝ) - (Real.pi / Real.sqrt 2) * (N : ℝ)| ≤ 10 * Real.sqrt (N : ℝ) + 29 := by
    intro N
    have hc := congruence_disk_card N (one_ne_zero : (1 : ZInt) ≠ 0) 0
    have hfilt : (gBall N).filter (fun z => (1 : ZInt) ∣ z - 0) = gBall N := by
      ext z; simp
    rw [hfilt, gnorm_one, Nat.cast_one, div_one, div_one] at hc
    exact hc
  have hX_disk := abs_le.1 (hdisk X)
  have hY_disk := abs_le.1 (hdisk Y)
  have hcard_sdiff : (((gPrimaryBall X \ gPrimaryBall Y).card : ℕ) : ℝ) =
      ((gPrimaryBall X).card : ℝ) - ((gPrimaryBall Y).card : ℝ) := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.2 hPsub, Nat.cast_sub (Finset.card_le_card hPsub)]
  have hdiff4 : 2 * (((gPrimaryBall X).card : ℝ) - ((gPrimaryBall Y).card : ℝ)) =
      ((gBall X).card : ℝ) - ((gBall Y).card : ℝ) := by
    linarith only [hcard_ball X, hcard_ball Y]
  have hY_ge : (X : ℝ) / (1 + Δ) - 1 ≤ (Y : ℝ) := by
    have := Nat.lt_floor_add_one ((X : ℝ) / (1 + Δ))
    linarith only [this]
  have hXY_diff : (X : ℝ) - (Y : ℝ) ≤ Δ * (X : ℝ) + 1 := by
    have hfrac : (X : ℝ) - (X : ℝ) / (1 + Δ) = Δ * (X : ℝ) / (1 + Δ) := by
      field_simp [(by linarith only [hΔ] : (1 : ℝ) + Δ ≠ 0)]; ring
    have hle : Δ * (X : ℝ) / (1 + Δ) ≤ Δ * (X : ℝ) :=
      div_le_self (by positivity) (by linarith only [hΔ])
    linarith only [hY_ge, hfrac, hle]
  have hsqrtY : Real.sqrt (Y : ℝ) ≤ Real.sqrt (X : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast hYX)
  have hpi_le : Real.pi / Real.sqrt 2 ≤ 4 := by
    have hsq1 : (1 : ℝ) ≤ Real.sqrt 2 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    have h1 : Real.pi / Real.sqrt 2 ≤ Real.pi := div_le_self Real.pi_pos.le hsq1
    linarith only [h1, Real.pi_lt_four]
  have hpi_pos : 0 < Real.pi / Real.sqrt 2 := by positivity
  have hcard_le : (((gPrimaryBall X).filter (fun z => (X : ℝ) / (1 + Δ) < (gnorm z : ℝ))).card : ℝ) ≤
      ((gPrimaryBall X).card : ℝ) - ((gPrimaryBall Y).card : ℝ) := by
    rw [← hcard_sdiff]
    exact_mod_cast Finset.card_le_card hsub
  have h1 : 2 * (((gPrimaryBall X).card : ℝ) - ((gPrimaryBall Y).card : ℝ)) ≤
      (Real.pi / Real.sqrt 2) * ((X : ℝ) - (Y : ℝ)) + 20 * Real.sqrt (X : ℝ) + 58 := by
    linarith only [hdiff4, hX_disk.2, hY_disk.1, hsqrtY]
  have h2 : (Real.pi / Real.sqrt 2) * ((X : ℝ) - (Y : ℝ)) ≤ 4 * (Δ * (X : ℝ) + 1) := by
    have hnn : 0 ≤ Δ * (X : ℝ) + 1 := by positivity
    calc (Real.pi / Real.sqrt 2) * ((X : ℝ) - (Y : ℝ)) ≤ (Real.pi / Real.sqrt 2) * (Δ * (X : ℝ) + 1) :=
          mul_le_mul_of_nonneg_left hXY_diff hpi_pos.le
      _ ≤ 4 * (Δ * (X : ℝ) + 1) := mul_le_mul_of_nonneg_right hpi_le hnn
  have hsqrt_nn : 0 ≤ Real.sqrt (X : ℝ) := Real.sqrt_nonneg _
  have hΔX_nn : 0 ≤ Δ * (X : ℝ) := by positivity
  linarith only [hcard_le, h1, h2, hsqrt_nn, hΔX_nn]

/-- Möbius coprimality indicator on `ℤ[i]`. -/
lemma gMu_coprime_indicator {m r : ZInt} (hm : m ≠ 0) (hr : r ≠ 0) :
    (if IsCoprime m r then (1 : ℂ) else 0) =
      ∑ g ∈ gDivisors r, if g ∣ m then (gMu g : ℂ) else 0 := by
  let S : Finset ZInt := (gDivisors r).filter (fun g => g ∣ m)
  have hS_eq : S = gDivisors (EuclideanDomain.gcd m r) := by
    ext g
    simp only [S, Finset.mem_filter, mem_gDivisors]
    have hgcd0 : EuclideanDomain.gcd m r ≠ 0 := by
      intro h0
      have := EuclideanDomain.gcd_dvd_left m r
      rw [h0, zero_dvd_iff] at this
      exact hm this
    constructor
    · rintro ⟨⟨_, hgp, hgr⟩, hgm⟩
      exact ⟨hgcd0, hgp, EuclideanDomain.dvd_gcd hgm hgr⟩
    · rintro ⟨_, hgp, hgd⟩
      exact ⟨⟨hr, hgp, hgd.trans (EuclideanDomain.gcd_dvd_right m r)⟩,
        hgd.trans (EuclideanDomain.gcd_dvd_left m r)⟩
  have hgcd0 : EuclideanDomain.gcd m r ≠ 0 := by
    intro h0
    have := EuclideanDomain.gcd_dvd_left m r
    rw [h0, zero_dvd_iff] at this
    exact hm this
  have hunit_iff : IsUnit (EuclideanDomain.gcd m r) ↔ IsCoprime m r := by
    constructor
    · intro hu
      rcases hu with ⟨u, hu⟩
      have hbez := EuclideanDomain.gcd_eq_gcd_ab m r
      refine ⟨EuclideanDomain.gcdA m r * (u⁻¹ : ZIntˣ),
        EuclideanDomain.gcdB m r * (u⁻¹ : ZIntˣ), ?_⟩
      calc EuclideanDomain.gcdA m r * ↑u⁻¹ * m + EuclideanDomain.gcdB m r * ↑u⁻¹ * r
          = (m * EuclideanDomain.gcdA m r + r * EuclideanDomain.gcdB m r) * ↑u⁻¹ := by ring
        _ = EuclideanDomain.gcd m r * ↑u⁻¹ := by rw [← hbez]
        _ = (u : ZInt) * ↑u⁻¹ := by rw [← hu]
        _ = 1 := Units.mul_inv u
    · rintro ⟨a, b, hab⟩
      have hdvd : EuclideanDomain.gcd m r ∣ 1 := by
        rw [← hab]
        exact dvd_add ((EuclideanDomain.gcd_dvd_left m r).mul_left a)
          ((EuclideanDomain.gcd_dvd_right m r).mul_left b)
      exact isUnit_of_dvd_one hdvd
  rw [← Finset.sum_filter, show (gDivisors r).filter (fun g => g ∣ m) = S from rfl, hS_eq]
  have hsum := congrArg (Int.cast : ℤ → ℂ) (sum_gDivisors_gMu hgcd0)
  rw [Int.cast_sum] at hsum
  rw [hsum]
  by_cases hcop : IsCoprime m r
  · rw [ite_eq_left hcop, ite_eq_left (hunit_iff.2 hcop), Int.cast_one]
  · rw [ite_eq_right hcop, ite_eq_right (fun hu => hcop (hunit_iff.1 hu)), Int.cast_zero]

/-- Primary least common multiple of two nonzero Gaussian integers. -/
def gPrimaryLcm (g h : ZInt) : ZInt :=
  primary (∏ p ∈ gPrimeFactors g ∪ gPrimeFactors h, p ^ max (gVal g p) (gVal h p))

lemma gPrimaryLcm_ne_zero {g h : ZInt} (_hg : g ≠ 0) (_hh : h ≠ 0) :
    gPrimaryLcm g h ≠ 0 := by
  unfold gPrimaryLcm
  have hprod0 : ∏ p ∈ gPrimeFactors g ∪ gPrimeFactors h, p ^ max (gVal g p) (gVal h p) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.2 fun p hp => pow_ne_zero _ ?_
    rcases Finset.mem_union.1 hp with hpg | hph
    · exact (mem_gPrimeFactors.1 hpg).2.1.2.ne_zero
    · exact (mem_gPrimeFactors.1 hph).2.1.2.ne_zero
  exact isPrimary_ne_zero (isPrimary_primary hprod0)

private lemma gPrimaryLcm_isPrimary {g h : ZInt} (_hg : g ≠ 0) (_hh : h ≠ 0) :
    IsPrimary (gPrimaryLcm g h) := by
  unfold gPrimaryLcm
  refine isPrimary_primary (Finset.prod_ne_zero_iff.2 fun p hp => pow_ne_zero _ ?_)
  rcases Finset.mem_union.1 hp with hpg | hph
  · exact (mem_gPrimeFactors.1 hpg).2.1.2.ne_zero
  · exact (mem_gPrimeFactors.1 hph).2.1.2.ne_zero

lemma dvd_gPrimaryLcm_left {g h : ZInt} (hg : g ≠ 0) : g ∣ gPrimaryLcm g h := by
  unfold gPrimaryLcm
  have hass := associated_prod_gPrimeFactors g hg
  have hsub : gPrimeFactors g ⊆ gPrimeFactors g ∪ gPrimeFactors h := Finset.subset_union_left
  have hdvd1 : (∏ p ∈ gPrimeFactors g, p ^ gVal g p) ∣
      ∏ p ∈ gPrimeFactors g ∪ gPrimeFactors h, p ^ max (gVal g p) (gVal h p) := by
    have hsplit2 : ∏ p ∈ gPrimeFactors g ∪ gPrimeFactors h, p ^ max (gVal g p) (gVal h p) =
        (∏ p ∈ gPrimeFactors g, p ^ max (gVal g p) (gVal h p)) *
          ∏ p ∈ (gPrimeFactors g ∪ gPrimeFactors h) \ gPrimeFactors g, p ^ max (gVal g p) (gVal h p) := by
      rw [← Finset.prod_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset hsub]
    rw [hsplit2]
    refine dvd_mul_of_dvd_left ?_ _
    exact Finset.prod_dvd_prod_of_dvd _ _ fun p _ => pow_dvd_pow p (le_max_left _ _)
  exact (hass.dvd.trans hdvd1).trans (primary_associated _).symm.dvd

lemma dvd_gPrimaryLcm_right {g h : ZInt} (hh : h ≠ 0) : h ∣ gPrimaryLcm g h := by
  unfold gPrimaryLcm
  have hass := associated_prod_gPrimeFactors h hh
  have hsub : gPrimeFactors h ⊆ gPrimeFactors g ∪ gPrimeFactors h := Finset.subset_union_right
  have hdvd1 : (∏ p ∈ gPrimeFactors h, p ^ gVal h p) ∣
      ∏ p ∈ gPrimeFactors g ∪ gPrimeFactors h, p ^ max (gVal g p) (gVal h p) := by
    have hsplit2 : ∏ p ∈ gPrimeFactors g ∪ gPrimeFactors h, p ^ max (gVal g p) (gVal h p) =
        (∏ p ∈ gPrimeFactors h, p ^ max (gVal g p) (gVal h p)) *
          ∏ p ∈ (gPrimeFactors g ∪ gPrimeFactors h) \ gPrimeFactors h, p ^ max (gVal g p) (gVal h p) := by
      rw [← Finset.prod_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset hsub]
    rw [hsplit2]
    refine dvd_mul_of_dvd_left ?_ _
    exact Finset.prod_dvd_prod_of_dvd _ _ fun p _ => pow_dvd_pow p (le_max_right _ _)
  exact (hass.dvd.trans hdvd1).trans (primary_associated _).symm.dvd

private lemma gPrimaryLcm_dvd {g h r : ZInt} (hg : g ≠ 0) (hh : h ≠ 0) (hr : r ≠ 0)
    (hgr : g ∣ r) (hhr : h ∣ r) : gPrimaryLcm g h ∣ r := by
  unfold gPrimaryLcm
  have hsub : gPrimeFactors g ∪ gPrimeFactors h ⊆ gPrimeFactors r := by
    intro p hp
    rcases Finset.mem_union.1 hp with hpg | hph
    · rcases mem_gPrimeFactors.1 hpg with ⟨_, hpp, hpg'⟩
      exact mem_gPrimeFactors.2 ⟨hr, hpp, hpg'.trans hgr⟩
    · rcases mem_gPrimeFactors.1 hph with ⟨_, hpp, hph'⟩
      exact mem_gPrimeFactors.2 ⟨hr, hpp, hph'.trans hhr⟩
  have hsplit : ∏ p ∈ gPrimeFactors r, p ^ gVal r p =
      (∏ p ∈ gPrimeFactors g ∪ gPrimeFactors h, p ^ gVal r p) *
        ∏ p ∈ gPrimeFactors r \ (gPrimeFactors g ∪ gPrimeFactors h), p ^ gVal r p := by
    rw [← Finset.prod_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset hsub]
  have hdvd : (∏ p ∈ gPrimeFactors g ∪ gPrimeFactors h, p ^ max (gVal g p) (gVal h p)) ∣
      ∏ p ∈ gPrimeFactors r, p ^ gVal r p := by
    rw [hsplit]
    refine dvd_mul_of_dvd_left ?_ _
    refine Finset.prod_dvd_prod_of_dvd _ _ fun p hp => pow_dvd_pow p ?_
    have hpr : Prime p := (mem_gPrimeFactors.1 (hsub hp)).2.1.2
    exact max_le ((pow_dvd_iff_le_gVal hr hpr _).1 ((pow_gVal_dvd hg hpr).trans hgr))
      ((pow_dvd_iff_le_gVal hr hpr _).1 ((pow_gVal_dvd hh hpr).trans hhr))
  exact ((primary_associated _).dvd.trans hdvd).trans (associated_prod_gPrimeFactors r hr).symm.dvd

/-- `gPhi a ≤ gPhi b` whenever `a ∣ b` and `b ≠ 0`. -/
lemma gPhi_le_of_dvd {a b : ZInt} (hb : b ≠ 0) (hab : a ∣ b) : gPhi a ≤ gPhi b := by
  rcases hab with ⟨q, rfl⟩
  have ha0 : a ≠ 0 := left_ne_zero_of_mul hb
  have hq0 : q ≠ 0 := right_ne_zero_of_mul hb
  calc gPhi a = gPhi a * 1 := (mul_one _).symm
    _ ≤ gPhi a * gPhi q := Nat.mul_le_mul_left _ (gPhi_pos hq0)
    _ ≤ gPhi (a * q) := gPhi_mul_ge ha0 hq0

/-- Sum of `1 / gPhi (c * r)` over primary `r` divisible by both `g` and `h`. -/
lemma sum_inv_gPhi_common_multiples {Q : ℕ} (hQ : 1 ≤ Q) {c g h : ZInt}
    (hc : IsPrimary c) (hg : IsPrimary g) (hh : IsPrimary h) :
    ∑ r ∈ (gPrimaryBall Q).filter (fun r => gnorm c * gnorm r ≤ Q ∧ g ∣ r ∧ h ∣ r),
        (1 : ℝ) / (gPhi (primary (c * r)) : ℝ) ≤
      (20 * (Real.log (Q : ℝ) + 1)) ^ 2 / ((gPhi c : ℝ) * (gPhi (gPrimaryLcm g h) : ℝ)) := by
  have hc0 : c ≠ 0 := isPrimary_ne_zero hc
  have hg0 : g ≠ 0 := isPrimary_ne_zero hg
  have hh0 : h ≠ 0 := isPrimary_ne_zero hh
  let l := gPrimaryLcm g h
  have hl0 : l ≠ 0 := gPrimaryLcm_ne_zero hg0 hh0
  have hlp : IsPrimary l := gPrimaryLcm_isPrimary hg0 hh0
  have hstep1 : ∑ r ∈ (gPrimaryBall Q).filter (fun r => gnorm c * gnorm r ≤ Q ∧ g ∣ r ∧ h ∣ r),
        (1 : ℝ) / (gPhi (primary (c * r)) : ℝ) ≤
      ((1 : ℝ) / ((gPhi c : ℝ) * (gPhi l : ℝ))) *
        ∑ r ∈ (gPrimaryBall Q).filter (fun r => gnorm c * gnorm r ≤ Q ∧ g ∣ r ∧ h ∣ r),
          (1 : ℝ) / (gPhi (primary (r / l)) : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun r hr => ?_
    rcases Finset.mem_filter.1 hr with ⟨hrB, _, hgr, hhr⟩
    have hr0 : r ≠ 0 := isPrimary_ne_zero (mem_gPrimaryBall.1 hrB).1
    have hlr : l ∣ r := gPrimaryLcm_dvd hg0 hh0 hr0 hgr hhr
    have hq0 : primary (r / l) ≠ 0 := by
      have hdiv0 : r / l ≠ 0 := fun h0 => hr0 (by rw [← EuclideanDomain.mul_div_cancel' hl0 hlr, h0, mul_zero])
      exact isPrimary_ne_zero (isPrimary_primary hdiv0)
    have hphi_ge : gPhi c * gPhi l * gPhi (primary (r / l)) ≤ gPhi (primary (c * r)) := by
      have hass : Associated (l * primary (r / l)) r := by
        have h1 := (primary_associated (r / l)).mul_left l
        rwa [EuclideanDomain.mul_div_cancel' hl0 hlr] at h1
      rcases hass with ⟨u, hu⟩
      conv_rhs => rw [gPhi_primary, ← hu, show c * (l * primary (r / l) * (u : ZInt)) =
        (u : ZInt) * (c * (l * primary (r / l))) by ring, gPhi_unit_mul u.isUnit]
      calc gPhi c * gPhi l * gPhi (primary (r / l))
          = gPhi c * (gPhi l * gPhi (primary (r / l))) := by ring
        _ ≤ gPhi c * gPhi (l * primary (r / l)) := Nat.mul_le_mul_left _ (gPhi_mul_ge hl0 hq0)
        _ ≤ gPhi (c * (l * primary (r / l))) := gPhi_mul_ge hc0 (mul_ne_zero hl0 hq0)
    have hpos : (0 : ℝ) < (gPhi c : ℝ) * (gPhi l : ℝ) * (gPhi (primary (r / l)) : ℝ) := by
      have := gPhi_pos hc0; have := gPhi_pos hl0; have := gPhi_pos hq0; positivity
    have hge_r : (gPhi c : ℝ) * (gPhi l : ℝ) * (gPhi (primary (r / l)) : ℝ) ≤ (gPhi (primary (c * r)) : ℝ) := by
      exact_mod_cast hphi_ge
    calc (1 : ℝ) / (gPhi (primary (c * r)) : ℝ)
        ≤ (1 : ℝ) / ((gPhi c : ℝ) * (gPhi l : ℝ) * (gPhi (primary (r / l)) : ℝ)) :=
          div_le_div_of_nonneg_left zero_le_one hpos hge_r
      _ = ((1 : ℝ) / ((gPhi c : ℝ) * (gPhi l : ℝ))) * ((1 : ℝ) / (gPhi (primary (r / l)) : ℝ)) := by ring
  have hstep2 : ∑ r ∈ (gPrimaryBall Q).filter (fun r => gnorm c * gnorm r ≤ Q ∧ g ∣ r ∧ h ∣ r),
        (1 : ℝ) / (gPhi (primary (r / l)) : ℝ) ≤
      ∑ t ∈ gPrimaryBall Q, (1 : ℝ) / (gPhi t : ℝ) := by
    refine sum_le_sum_of_injOn_nonneg (f := fun t => (1 : ℝ) / (gPhi t : ℝ)) (fun r => primary (r / l)) ?_ ?_ ?_
    · intro r hr
      rcases Finset.mem_filter.1 hr with ⟨hrB, _, hgr, hhr⟩
      rcases mem_gPrimaryBall.1 hrB with ⟨hrp, hrQ⟩
      have hr0 : r ≠ 0 := isPrimary_ne_zero hrp
      have hlr : l ∣ r := gPrimaryLcm_dvd hg0 hh0 hr0 hgr hhr
      have hq0 : r / l ≠ 0 := by
        intro h0; apply hr0; rw [← EuclideanDomain.mul_div_cancel' hl0 hlr, h0, mul_zero]
      have hgn : gnorm r = gnorm l * gnorm (r / l) := by
        rw [← gnorm_mul, EuclideanDomain.mul_div_cancel' hl0 hlr]
      have hq_le : gnorm (primary (r / l)) ≤ Q := by
        rw [gnorm_primary]
        exact (Nat.le_mul_of_pos_left _ ((gnorm_pos_iff l).2 hl0)).trans (hgn ▸ hrQ)
      exact mem_gPrimaryBall.2 ⟨isPrimary_primary hq0, hq_le⟩
    · intro r1 hr1 r2 hr2 heq
      rcases Finset.mem_filter.1 hr1 with ⟨hr1B, _, hg1, hh1⟩
      rcases Finset.mem_filter.1 hr2 with ⟨hr2B, _, hg2, hh2⟩
      have hr1p := (mem_gPrimaryBall.1 hr1B).1
      have hr2p := (mem_gPrimaryBall.1 hr2B).1
      have hlr1 := gPrimaryLcm_dvd hg0 hh0 (isPrimary_ne_zero hr1p) hg1 hh1
      have hlr2 := gPrimaryLcm_dvd hg0 hh0 (isPrimary_ne_zero hr2p) hg2 hh2
      have hass1 : Associated (l * primary (r1 / l)) r1 := by
        have h1 := (primary_associated (r1 / l)).mul_left l
        rwa [EuclideanDomain.mul_div_cancel' hl0 hlr1] at h1
      have hass2 : Associated (l * primary (r1 / l)) r2 := by
        rw [heq]
        have h2 := (primary_associated (r2 / l)).mul_left l
        rwa [EuclideanDomain.mul_div_cancel' hl0 hlr2] at h2
      exact primary_unique hr1p hr2p (hass1.symm.trans hass2)
    · intro t _; positivity
  have hphi_nn : 0 ≤ (1 : ℝ) / ((gPhi c : ℝ) * (gPhi l : ℝ)) := by positivity
  calc ∑ r ∈ (gPrimaryBall Q).filter (fun r => gnorm c * gnorm r ≤ Q ∧ g ∣ r ∧ h ∣ r),
          (1 : ℝ) / (gPhi (primary (c * r)) : ℝ)
      ≤ ((1 : ℝ) / ((gPhi c : ℝ) * (gPhi l : ℝ))) *
          ∑ t ∈ gPrimaryBall Q, (1 : ℝ) / (gPhi t : ℝ) :=
        hstep1.trans (mul_le_mul_of_nonneg_left hstep2 hphi_nn)
    _ ≤ ((1 : ℝ) / ((gPhi c : ℝ) * (gPhi l : ℝ))) * (20 * (Real.log (Q : ℝ) + 1)) ^ 2 :=
        mul_le_mul_of_nonneg_left (sum_inv_gPhi_le hQ) hphi_nn
    _ = (20 * (Real.log (Q : ℝ) + 1)) ^ 2 / ((gPhi c : ℝ) * (gPhi l : ℝ)) := by ring

lemma sqrt_gPhi_mul_le_gPhi_gPrimaryLcm {g h : ZInt} (hg : g ≠ 0) (hh : h ≠ 0) :
    Real.sqrt ((gPhi g : ℝ) * (gPhi h : ℝ)) ≤ (gPhi (gPrimaryLcm g h) : ℝ) := by
  have hl0 : gPrimaryLcm g h ≠ 0 := gPrimaryLcm_ne_zero hg hh
  have h1 : (gPhi g : ℝ) ≤ (gPhi (gPrimaryLcm g h) : ℝ) := by
    exact_mod_cast gPhi_le_of_dvd hl0 (dvd_gPrimaryLcm_left hg)
  have h2 : (gPhi h : ℝ) ≤ (gPhi (gPrimaryLcm g h) : ℝ) := by
    exact_mod_cast gPhi_le_of_dvd hl0 (dvd_gPrimaryLcm_right hh)
  have hmul : (gPhi g : ℝ) * (gPhi h : ℝ) ≤ (gPhi (gPrimaryLcm g h) : ℝ) ^ 2 := by
    rw [sq]; exact mul_le_mul h1 h2 (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  calc Real.sqrt ((gPhi g : ℝ) * (gPhi h : ℝ))
      ≤ Real.sqrt ((gPhi (gPrimaryLcm g h) : ℝ) ^ 2) := Real.sqrt_le_sqrt hmul
    _ = (gPhi (gPrimaryLcm g h) : ℝ) := Real.sqrt_sq (Nat.cast_nonneg _)

/-! ### Section 2: Dyadic large sieve corollaries -/

/-- Dyadic bilinear large sieve over primitive characters with `L < gnorm c ≤ 2 * L`. -/
lemma dyadic_bilinear_large_sieve (L M K : ℕ) (hL : 1 ≤ L) (hM : 1 ≤ M) (hK : 1 ≤ K)
    (sM sK : Finset ZInt)
    (hsM : ∀ m ∈ sM, gnorm m ≤ M) (hsK : ∀ k ∈ sK, gnorm k ≤ K)
    (α β : ZInt → ℂ) :
    ∑ c ∈ (gPrimaryBall (2 * L)).filter (fun c => L < gnorm c),
      (1 / (gPhi c : ℝ)) *
        (if hc : c = 0 then 0 else
          letI : Fintype (GaussianChar c) := fintypeGaussianChar hc
          ∑ χ ∈ (Finset.univ : Finset (GaussianChar c)).filter gIsPrimitive,
            ‖∑ m ∈ sM, α m * gCharEval χ m‖ * ‖∑ k ∈ sK, β k * gCharEval χ k‖)
    ≤ (7000 / (L : ℝ)) *
        Real.sqrt (((2 * (L : ℝ)) ^ 2 + (M : ℝ)) * ((2 * (L : ℝ)) ^ 2 + (K : ℝ))) *
        Real.sqrt (∑ m ∈ sM, ‖α m‖ ^ 2) * Real.sqrt (∑ k ∈ sK, ‖β k‖ ^ 2) := by
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  let S := (gPrimaryBall (2 * L)).filter (fun c => L < gnorm c)
  have hS_sub : S ⊆ gPrimaryBall (2 * L) := Finset.filter_subset _ _
  have hper_c : ∀ c ∈ S,
      (1 / (gPhi c : ℝ)) *
        (if hc : c = 0 then 0 else
          letI : Fintype (GaussianChar c) := fintypeGaussianChar hc
          ∑ χ ∈ (Finset.univ : Finset (GaussianChar c)).filter gIsPrimitive,
            ‖∑ m ∈ sM, α m * gCharEval χ m‖ * ‖∑ k ∈ sK, β k * gCharEval χ k‖) ≤
      (1 / (L : ℝ)) *
        Real.sqrt (((gnorm c : ℝ) / (gPhi c : ℝ)) * gPrimCharSum c sM α) *
        Real.sqrt (((gnorm c : ℝ) / (gPhi c : ℝ)) * gPrimCharSum c sK β) := by
    intro c hcS
    have hcB := (Finset.mem_filter.1 hcS).1
    have hc_gt : L < gnorm c := (Finset.mem_filter.1 hcS).2
    have hc0 : c ≠ 0 := isPrimary_ne_zero (mem_gPrimaryBall.1 hcB).1
    rw [dite_eq_right hc0]
    letI : Fintype (GaussianChar c) := fintypeGaussianChar hc0
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq ((Finset.univ : Finset (GaussianChar c)).filter gIsPrimitive)
      (fun χ => ‖∑ m ∈ sM, α m * gCharEval χ m‖)
      (fun χ => ‖∑ k ∈ sK, β k * gCharEval χ k‖)
    have hcs_sqrt :
        ∑ χ ∈ (Finset.univ : Finset (GaussianChar c)).filter gIsPrimitive,
          ‖∑ m ∈ sM, α m * gCharEval χ m‖ * ‖∑ k ∈ sK, β k * gCharEval χ k‖ ≤
        Real.sqrt (gPrimCharSum c sM α) * Real.sqrt (gPrimCharSum c sK β) := by
      have hnn : 0 ≤ ∑ χ ∈ (Finset.univ : Finset (GaussianChar c)).filter gIsPrimitive,
          ‖∑ m ∈ sM, α m * gCharEval χ m‖ * ‖∑ k ∈ sK, β k * gCharEval χ k‖ :=
        Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
      have hsq : (∑ χ ∈ (Finset.univ : Finset (GaussianChar c)).filter gIsPrimitive,
          ‖∑ m ∈ sM, α m * gCharEval χ m‖ * ‖∑ k ∈ sK, β k * gCharEval χ k‖) ^ 2 ≤
          (Real.sqrt (gPrimCharSum c sM α) * Real.sqrt (gPrimCharSum c sK β)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by unfold gPrimCharSum; rw [dite_eq_right hc0]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _),
          Real.sq_sqrt (by unfold gPrimCharSum; rw [dite_eq_right hc0]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _)]
        simpa only [gPrimCharSum, dite_eq_right hc0] using hcs
      exact le_of_sq_le_sq hsq (by positivity)
    have hL_le : (L : ℝ) ≤ (gnorm c : ℝ) := by exact_mod_cast hc_gt.le
    have hphi_pos : (0 : ℝ) < (gPhi c : ℝ) := by exact_mod_cast gPhi_pos hc0
    have hfrac : (1 / (gPhi c : ℝ)) ≤ (1 / (L : ℝ)) * ((gnorm c : ℝ) / (gPhi c : ℝ)) := by
      have h1 : (1 : ℝ) ≤ (gnorm c : ℝ) / (L : ℝ) := (one_le_div hLpos).2 hL_le
      calc (1 / (gPhi c : ℝ)) = (1 / (gPhi c : ℝ)) * 1 := (mul_one _).symm
        _ ≤ (1 / (gPhi c : ℝ)) * ((gnorm c : ℝ) / (L : ℝ)) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (1 / (L : ℝ)) * ((gnorm c : ℝ) / (gPhi c : ℝ)) := by ring
    have hgn_nn : 0 ≤ (gnorm c : ℝ) / (gPhi c : ℝ) := by positivity
    calc (1 / (gPhi c : ℝ)) *
          ∑ χ ∈ (Finset.univ : Finset (GaussianChar c)).filter gIsPrimitive,
            ‖∑ m ∈ sM, α m * gCharEval χ m‖ * ‖∑ k ∈ sK, β k * gCharEval χ k‖
        ≤ (1 / (gPhi c : ℝ)) * (Real.sqrt (gPrimCharSum c sM α) * Real.sqrt (gPrimCharSum c sK β)) :=
          mul_le_mul_of_nonneg_left hcs_sqrt (by positivity)
      _ ≤ ((1 / (L : ℝ)) * ((gnorm c : ℝ) / (gPhi c : ℝ))) *
            (Real.sqrt (gPrimCharSum c sM α) * Real.sqrt (gPrimCharSum c sK β)) :=
          mul_le_mul_of_nonneg_right hfrac (by positivity)
      _ = (1 / (L : ℝ)) *
            (Real.sqrt ((gnorm c : ℝ) / (gPhi c : ℝ)) * Real.sqrt (gPrimCharSum c sM α)) *
            (Real.sqrt ((gnorm c : ℝ) / (gPhi c : ℝ)) * Real.sqrt (gPrimCharSum c sK β)) := by
          have hsq : Real.sqrt ((gnorm c : ℝ) / (gPhi c : ℝ)) * Real.sqrt ((gnorm c : ℝ) / (gPhi c : ℝ)) =
              (gnorm c : ℝ) / (gPhi c : ℝ) := Real.mul_self_sqrt hgn_nn
          calc ((1 / (L : ℝ)) * ((gnorm c : ℝ) / (gPhi c : ℝ))) *
                (Real.sqrt (gPrimCharSum c sM α) * Real.sqrt (gPrimCharSum c sK β))
              = (1 / (L : ℝ)) *
                  (Real.sqrt ((gnorm c : ℝ) / (gPhi c : ℝ)) * Real.sqrt ((gnorm c : ℝ) / (gPhi c : ℝ))) *
                  (Real.sqrt (gPrimCharSum c sM α) * Real.sqrt (gPrimCharSum c sK β)) := by rw [hsq]
            _ = _ := by ring
      _ = (1 / (L : ℝ)) *
            Real.sqrt (((gnorm c : ℝ) / (gPhi c : ℝ)) * gPrimCharSum c sM α) *
            Real.sqrt (((gnorm c : ℝ) / (gPhi c : ℝ)) * gPrimCharSum c sK β) := by
          rw [← Real.sqrt_mul hgn_nn, ← Real.sqrt_mul hgn_nn]
  have hsum_cs :
      ∑ c ∈ S,
        Real.sqrt (((gnorm c : ℝ) / (gPhi c : ℝ)) * gPrimCharSum c sM α) *
        Real.sqrt (((gnorm c : ℝ) / (gPhi c : ℝ)) * gPrimCharSum c sK β) ≤
      Real.sqrt (∑ c ∈ gPrimaryBall (2 * L), ((gnorm c : ℝ) / (gPhi c : ℝ)) * gPrimCharSum c sM α) *
      Real.sqrt (∑ c ∈ gPrimaryBall (2 * L), ((gnorm c : ℝ) / (gPhi c : ℝ)) * gPrimCharSum c sK β) := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq S
      (fun c => Real.sqrt (((gnorm c : ℝ) / (gPhi c : ℝ)) * gPrimCharSum c sM α))
      (fun c => Real.sqrt (((gnorm c : ℝ) / (gPhi c : ℝ)) * gPrimCharSum c sK β))
    have hnn_term : ∀ (s : Finset ZInt) (b : ZInt → ℂ) (c : ZInt),
        0 ≤ ((gnorm c : ℝ) / (gPhi c : ℝ)) * gPrimCharSum c s b := fun s b c => by
      refine mul_nonneg (by positivity) ?_
      unfold gPrimCharSum; split_ifs with hc
      · exact le_rfl
      · exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hsqM : ∑ c ∈ S, (Real.sqrt (((gnorm c : ℝ) / (gPhi c : ℝ)) * gPrimCharSum c sM α)) ^ 2 ≤
        ∑ c ∈ gPrimaryBall (2 * L), ((gnorm c : ℝ) / (gPhi c : ℝ)) * gPrimCharSum c sM α := by
      have heq : ∑ c ∈ S, (Real.sqrt (((gnorm c : ℝ) / (gPhi c : ℝ)) * gPrimCharSum c sM α)) ^ 2 =
          ∑ c ∈ S, ((gnorm c : ℝ) / (gPhi c : ℝ)) * gPrimCharSum c sM α :=
        Finset.sum_congr rfl fun c _ => Real.sq_sqrt (hnn_term sM α c)
      rw [heq]
      exact Finset.sum_le_sum_of_subset_of_nonneg hS_sub fun c _ _ => hnn_term sM α c
    have hsqK : ∑ c ∈ S, (Real.sqrt (((gnorm c : ℝ) / (gPhi c : ℝ)) * gPrimCharSum c sK β)) ^ 2 ≤
        ∑ c ∈ gPrimaryBall (2 * L), ((gnorm c : ℝ) / (gPhi c : ℝ)) * gPrimCharSum c sK β := by
      have heq : ∑ c ∈ S, (Real.sqrt (((gnorm c : ℝ) / (gPhi c : ℝ)) * gPrimCharSum c sK β)) ^ 2 =
          ∑ c ∈ S, ((gnorm c : ℝ) / (gPhi c : ℝ)) * gPrimCharSum c sK β :=
        Finset.sum_congr rfl fun c _ => Real.sq_sqrt (hnn_term sK β c)
      rw [heq]
      exact Finset.sum_le_sum_of_subset_of_nonneg hS_sub fun c _ _ => hnn_term sK β c
    have hsq_le : (∑ c ∈ S,
        Real.sqrt (((gnorm c : ℝ) / (gPhi c : ℝ)) * gPrimCharSum c sM α) *
        Real.sqrt (((gnorm c : ℝ) / (gPhi c : ℝ)) * gPrimCharSum c sK β)) ^ 2 ≤
        (Real.sqrt (∑ c ∈ gPrimaryBall (2 * L), ((gnorm c : ℝ) / (gPhi c : ℝ)) * gPrimCharSum c sM α) *
         Real.sqrt (∑ c ∈ gPrimaryBall (2 * L), ((gnorm c : ℝ) / (gPhi c : ℝ)) * gPrimCharSum c sK β)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun c _ => hnn_term sM α c),
        Real.sq_sqrt (Finset.sum_nonneg fun c _ => hnn_term sK β c)]
      exact hcs.trans (mul_le_mul hsqM hsqK (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (Finset.sum_nonneg fun c _ => hnn_term sM α c))
    exact le_of_sq_le_sq hsq_le (by positivity)
  have hlsM := gaussian_large_sieve (2 * L) M (by omega) hM sM hsM α
  have hlsK := gaussian_large_sieve (2 * L) K (by omega) hK sK hsK β
  have h2L : ((2 * L : ℕ) : ℝ) = 2 * (L : ℝ) := by push_cast; ring
  rw [h2L] at hlsM hlsK
  have hsumM_nn : 0 ≤ ∑ m ∈ sM, ‖α m‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hsumK_nn : 0 ≤ ∑ k ∈ sK, ‖β k‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  calc ∑ c ∈ S, (1 / (gPhi c : ℝ)) *
          (if hc : c = 0 then 0 else
            letI : Fintype (GaussianChar c) := fintypeGaussianChar hc
            ∑ χ ∈ (Finset.univ : Finset (GaussianChar c)).filter gIsPrimitive,
              ‖∑ m ∈ sM, α m * gCharEval χ m‖ * ‖∑ k ∈ sK, β k * gCharEval χ k‖)
      ≤ ∑ c ∈ S, (1 / (L : ℝ)) *
          (Real.sqrt (((gnorm c : ℝ) / (gPhi c : ℝ)) * gPrimCharSum c sM α) *
           Real.sqrt (((gnorm c : ℝ) / (gPhi c : ℝ)) * gPrimCharSum c sK β)) := by
        refine Finset.sum_le_sum fun c hc => ?_
        linarith only [hper_c c hc,
          show (1 / (L : ℝ)) * Real.sqrt (((gnorm c : ℝ) / (gPhi c : ℝ)) * gPrimCharSum c sM α) *
              Real.sqrt (((gnorm c : ℝ) / (gPhi c : ℝ)) * gPrimCharSum c sK β) =
            (1 / (L : ℝ)) * (Real.sqrt (((gnorm c : ℝ) / (gPhi c : ℝ)) * gPrimCharSum c sM α) *
              Real.sqrt (((gnorm c : ℝ) / (gPhi c : ℝ)) * gPrimCharSum c sK β)) by ring]
    _ = (1 / (L : ℝ)) * ∑ c ∈ S,
          Real.sqrt (((gnorm c : ℝ) / (gPhi c : ℝ)) * gPrimCharSum c sM α) *
          Real.sqrt (((gnorm c : ℝ) / (gPhi c : ℝ)) * gPrimCharSum c sK β) := by
        rw [← Finset.mul_sum]
    _ ≤ (1 / (L : ℝ)) *
          (Real.sqrt (∑ c ∈ gPrimaryBall (2 * L), ((gnorm c : ℝ) / (gPhi c : ℝ)) * gPrimCharSum c sM α) *
           Real.sqrt (∑ c ∈ gPrimaryBall (2 * L), ((gnorm c : ℝ) / (gPhi c : ℝ)) * gPrimCharSum c sK β)) :=
        mul_le_mul_of_nonneg_left hsum_cs (by positivity)
    _ ≤ (1 / (L : ℝ)) *
          (Real.sqrt (7000 * ((2 * (L : ℝ)) ^ 2 + (M : ℝ)) * ∑ m ∈ sM, ‖α m‖ ^ 2) *
           Real.sqrt (7000 * ((2 * (L : ℝ)) ^ 2 + (K : ℝ)) * ∑ k ∈ sK, ‖β k‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul (Real.sqrt_le_sqrt hlsM) (Real.sqrt_le_sqrt hlsK) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
          (by positivity)
    _ = (7000 / (L : ℝ)) *
          Real.sqrt (((2 * (L : ℝ)) ^ 2 + (M : ℝ)) * ((2 * (L : ℝ)) ^ 2 + (K : ℝ))) *
          Real.sqrt (∑ m ∈ sM, ‖α m‖ ^ 2) * Real.sqrt (∑ k ∈ sK, ‖β k‖ ^ 2) := by
        have hs1 : Real.sqrt (7000 * ((2 * (L : ℝ)) ^ 2 + (M : ℝ)) * ∑ m ∈ sM, ‖α m‖ ^ 2) =
            Real.sqrt 7000 * Real.sqrt ((2 * (L : ℝ)) ^ 2 + (M : ℝ)) * Real.sqrt (∑ m ∈ sM, ‖α m‖ ^ 2) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 7000)]
        have hs2 : Real.sqrt (7000 * ((2 * (L : ℝ)) ^ 2 + (K : ℝ)) * ∑ k ∈ sK, ‖β k‖ ^ 2) =
            Real.sqrt 7000 * Real.sqrt ((2 * (L : ℝ)) ^ 2 + (K : ℝ)) * Real.sqrt (∑ k ∈ sK, ‖β k‖ ^ 2) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 7000)]
        rw [hs1, hs2, Real.sqrt_mul (by positivity)]
        have h7 : Real.sqrt (7000 : ℝ) * Real.sqrt (7000 : ℝ) = 7000 := Real.mul_self_sqrt (by norm_num)
        calc (1 / (L : ℝ)) *
              (Real.sqrt 7000 * Real.sqrt ((2 * (L : ℝ)) ^ 2 + (M : ℝ)) * Real.sqrt (∑ m ∈ sM, ‖α m‖ ^ 2) *
                (Real.sqrt 7000 * Real.sqrt ((2 * (L : ℝ)) ^ 2 + (K : ℝ)) * Real.sqrt (∑ k ∈ sK, ‖β k‖ ^ 2)))
            = (1 / (L : ℝ)) * (Real.sqrt 7000 * Real.sqrt 7000) *
                (Real.sqrt ((2 * (L : ℝ)) ^ 2 + (M : ℝ)) * Real.sqrt ((2 * (L : ℝ)) ^ 2 + (K : ℝ))) *
                Real.sqrt (∑ m ∈ sM, ‖α m‖ ^ 2) * Real.sqrt (∑ k ∈ sK, ‖β k‖ ^ 2) := by ring
          _ = _ := by rw [h7]; ring

/-- Dyadic linear large sieve over primitive characters with `L < gnorm c ≤ 2 * L` (for the boundary strip). -/
lemma dyadic_linear_large_sieve (L Y : ℕ) (hL : 1 ≤ L) (hY : 1 ≤ Y)
    (sY : Finset ZInt) (hsY : ∀ z ∈ sY, gnorm z ≤ Y) (b : ZInt → ℂ) :
    ∑ c ∈ (gPrimaryBall (2 * L)).filter (fun c => L < gnorm c),
      (1 / (gPhi c : ℝ)) *
        (if hc : c = 0 then 0 else
          letI : Fintype (GaussianChar c) := fintypeGaussianChar hc
          ∑ χ ∈ (Finset.univ : Finset (GaussianChar c)).filter gIsPrimitive,
            ‖∑ z ∈ sY, b z * gCharEval χ z‖)
    ≤ 600 * Real.sqrt (((2 * (L : ℝ)) ^ 2 + (Y : ℝ)) * ∑ z ∈ sY, ‖b z‖ ^ 2) := by
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  let S := (gPrimaryBall (2 * L)).filter (fun c => L < gnorm c)
  have hS_sub : S ⊆ gPrimaryBall (2 * L) := Finset.filter_subset _ _
  have hper_c : ∀ c ∈ S,
      (1 / (gPhi c : ℝ)) *
        (if hc : c = 0 then 0 else
          letI : Fintype (GaussianChar c) := fintypeGaussianChar hc
          ∑ χ ∈ (Finset.univ : Finset (GaussianChar c)).filter gIsPrimitive,
            ‖∑ z ∈ sY, b z * gCharEval χ z‖) ≤
      Real.sqrt (1 / (gnorm c : ℝ)) *
        Real.sqrt (((gnorm c : ℝ) / (gPhi c : ℝ)) * gPrimCharSum c sY b) := by
    intro c hcS
    have hcB := (Finset.mem_filter.1 hcS).1
    have hc0 : c ≠ 0 := isPrimary_ne_zero (mem_gPrimaryBall.1 hcB).1
    rw [dite_eq_right hc0]
    letI : Fintype (GaussianChar c) := fintypeGaussianChar hc0
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq ((Finset.univ : Finset (GaussianChar c)).filter gIsPrimitive)
      (fun _ => (1 : ℝ)) (fun χ => ‖∑ z ∈ sY, b z * gCharEval χ z‖)
    have hcard_le : (((Finset.univ : Finset (GaussianChar c)).filter gIsPrimitive).card : ℝ) ≤ (gPhi c : ℝ) := by
      have h1 : ((Finset.univ : Finset (GaussianChar c)).filter gIsPrimitive).card ≤ Fintype.card (GaussianChar c) :=
        Finset.card_filter_le _ _
      rw [card_gaussianChar hc0] at h1
      exact_mod_cast h1
    have hgn_pos : (0 : ℝ) < (gnorm c : ℝ) := by exact_mod_cast (gnorm_pos_iff c).2 hc0
    have hphi_pos : (0 : ℝ) < (gPhi c : ℝ) := by exact_mod_cast gPhi_pos hc0
    have hsum_nn : 0 ≤ gPrimCharSum c sY b := by
      unfold gPrimCharSum; rw [dite_eq_right hc0]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hsq : ((1 / (gPhi c : ℝ)) *
        ∑ χ ∈ (Finset.univ : Finset (GaussianChar c)).filter gIsPrimitive,
          ‖∑ z ∈ sY, b z * gCharEval χ z‖) ^ 2 ≤
        (Real.sqrt (1 / (gnorm c : ℝ)) *
          Real.sqrt (((gnorm c : ℝ) / (gPhi c : ℝ)) * gPrimCharSum c sY b)) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      have h1 : (∑ χ ∈ (Finset.univ : Finset (GaussianChar c)).filter gIsPrimitive,
          ‖∑ z ∈ sY, b z * gCharEval χ z‖) ^ 2 ≤ (gPhi c : ℝ) * gPrimCharSum c sY b := by
        simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
        have hcs' : (∑ χ ∈ (Finset.univ : Finset (GaussianChar c)).filter gIsPrimitive,
            ‖∑ z ∈ sY, b z * gCharEval χ z‖) ^ 2 ≤
            (((Finset.univ : Finset (GaussianChar c)).filter gIsPrimitive).card : ℝ) * gPrimCharSum c sY b := by
          simpa only [gPrimCharSum, dite_eq_right hc0] using hcs
        exact hcs'.trans (mul_le_mul_of_nonneg_right hcard_le hsum_nn)
      calc (1 / (gPhi c : ℝ)) ^ 2 * (∑ χ ∈ (Finset.univ : Finset (GaussianChar c)).filter gIsPrimitive,
              ‖∑ z ∈ sY, b z * gCharEval χ z‖) ^ 2
          ≤ (1 / (gPhi c : ℝ)) ^ 2 * ((gPhi c : ℝ) * gPrimCharSum c sY b) :=
            mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
        _ = (1 / (gnorm c : ℝ)) * (((gnorm c : ℝ) / (gPhi c : ℝ)) * gPrimCharSum c sY b) := by
            field_simp [hgn_pos.ne', hphi_pos.ne']
    exact le_of_sq_le_sq hsq (by positivity)
  have hwt : ∑ c ∈ S, (1 / (gnorm c : ℝ)) ≤ 40 := by
    calc ∑ c ∈ S, (1 / (gnorm c : ℝ))
        ≤ ∑ _c ∈ S, (1 / (L : ℝ)) := by
          refine Finset.sum_le_sum fun c hc => ?_
          have hgt : (L : ℝ) ≤ (gnorm c : ℝ) := by exact_mod_cast (Finset.mem_filter.1 hc).2.le
          exact div_le_div_of_nonneg_left zero_le_one hLpos hgt
      _ = (S.card : ℝ) * (1 / (L : ℝ)) := by simp
      _ ≤ ((gPrimaryBall (2 * L)).card : ℝ) * (1 / (L : ℝ)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card hS_sub) (by positivity)
      _ ≤ (20 * ((2 * L : ℕ) : ℝ)) * (1 / (L : ℝ)) :=
          mul_le_mul_of_nonneg_right (card_gPrimaryBall_le_20 (2 * L)) (by positivity)
      _ = 40 := by push_cast; field_simp [hLpos.ne']; ring
  have hsum_cs :
      ∑ c ∈ S, Real.sqrt (1 / (gnorm c : ℝ)) *
        Real.sqrt (((gnorm c : ℝ) / (gPhi c : ℝ)) * gPrimCharSum c sY b) ≤
      Real.sqrt 40 *
        Real.sqrt (∑ c ∈ gPrimaryBall (2 * L), ((gnorm c : ℝ) / (gPhi c : ℝ)) * gPrimCharSum c sY b) := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq S
      (fun c => Real.sqrt (1 / (gnorm c : ℝ)))
      (fun c => Real.sqrt (((gnorm c : ℝ) / (gPhi c : ℝ)) * gPrimCharSum c sY b))
    have hnn_term : ∀ c : ZInt, 0 ≤ ((gnorm c : ℝ) / (gPhi c : ℝ)) * gPrimCharSum c sY b := fun c => by
      refine mul_nonneg (by positivity) ?_
      unfold gPrimCharSum; split_ifs with hc
      · exact le_rfl
      · exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h1 : ∑ c ∈ S, (Real.sqrt (1 / (gnorm c : ℝ))) ^ 2 ≤ 40 := by
      have heq : ∑ c ∈ S, (Real.sqrt (1 / (gnorm c : ℝ))) ^ 2 = ∑ c ∈ S, (1 / (gnorm c : ℝ)) :=
        Finset.sum_congr rfl fun c _ => Real.sq_sqrt (by positivity)
      rw [heq]; exact hwt
    have h2 : ∑ c ∈ S, (Real.sqrt (((gnorm c : ℝ) / (gPhi c : ℝ)) * gPrimCharSum c sY b)) ^ 2 ≤
        ∑ c ∈ gPrimaryBall (2 * L), ((gnorm c : ℝ) / (gPhi c : ℝ)) * gPrimCharSum c sY b := by
      have heq : ∑ c ∈ S, (Real.sqrt (((gnorm c : ℝ) / (gPhi c : ℝ)) * gPrimCharSum c sY b)) ^ 2 =
          ∑ c ∈ S, ((gnorm c : ℝ) / (gPhi c : ℝ)) * gPrimCharSum c sY b :=
        Finset.sum_congr rfl fun c _ => Real.sq_sqrt (hnn_term c)
      rw [heq]
      exact Finset.sum_le_sum_of_subset_of_nonneg hS_sub fun c _ _ => hnn_term c
    have hsq : (∑ c ∈ S, Real.sqrt (1 / (gnorm c : ℝ)) *
          Real.sqrt (((gnorm c : ℝ) / (gPhi c : ℝ)) * gPrimCharSum c sY b)) ^ 2 ≤
        (Real.sqrt 40 * Real.sqrt (∑ c ∈ gPrimaryBall (2 * L),
          ((gnorm c : ℝ) / (gPhi c : ℝ)) * gPrimCharSum c sY b)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (Finset.sum_nonneg fun c _ => hnn_term c)]
      exact hcs.trans (mul_le_mul h1 h2 (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by norm_num))
    exact le_of_sq_le_sq hsq (by positivity)
  have hls := gaussian_large_sieve (2 * L) Y (by omega) hY sY hsY b
  have h2L : ((2 * L : ℕ) : ℝ) = 2 * (L : ℝ) := by push_cast; ring
  rw [h2L] at hls
  have hsum_nn : 0 ≤ ∑ z ∈ sY, ‖b z‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  calc ∑ c ∈ S, (1 / (gPhi c : ℝ)) *
          (if hc : c = 0 then 0 else
            letI : Fintype (GaussianChar c) := fintypeGaussianChar hc
            ∑ χ ∈ (Finset.univ : Finset (GaussianChar c)).filter gIsPrimitive,
              ‖∑ z ∈ sY, b z * gCharEval χ z‖)
      ≤ ∑ c ∈ S, Real.sqrt (1 / (gnorm c : ℝ)) *
          Real.sqrt (((gnorm c : ℝ) / (gPhi c : ℝ)) * gPrimCharSum c sY b) :=
        Finset.sum_le_sum hper_c
    _ ≤ Real.sqrt 40 * Real.sqrt (7000 * ((2 * (L : ℝ)) ^ 2 + (Y : ℝ)) * ∑ z ∈ sY, ‖b z‖ ^ 2) :=
        hsum_cs.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hls) (Real.sqrt_nonneg _))
    _ = (Real.sqrt 40 * Real.sqrt 7000) *
          Real.sqrt (((2 * (L : ℝ)) ^ 2 + (Y : ℝ)) * ∑ z ∈ sY, ‖b z‖ ^ 2) := by
        rw [mul_assoc (7000 : ℝ), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 7000)]; ring
    _ ≤ 600 * Real.sqrt (((2 * (L : ℝ)) ^ 2 + (Y : ℝ)) * ∑ z ∈ sY, ‖b z‖ ^ 2) := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
        rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 40)]
        have : (40 : ℝ) * 7000 ≤ 600 ^ 2 := by norm_num
        calc Real.sqrt (40 * 7000) ≤ Real.sqrt (600 ^ 2) := Real.sqrt_le_sqrt this
          _ = 600 := Real.sqrt_sq (by norm_num)

/-! ### Section 3: Character expansion and reduction to primitive characters -/

/-- Bilinear congruence sum over unit-invariant products `u * m * k ≡ a (mod d)` with `N(m)*N(k) ≤ X`. -/
def gBilinearCongSum (X M_max K_max : ℕ) (α β : ZInt → ℂ) (d a : ZInt) : ℂ :=
  ∑ u ∈ gUnits, ∑ m ∈ gPrimaryBall M_max,
    ∑ k ∈ (gPrimaryBall K_max).filter (fun k => gnorm m * gnorm k ≤ X ∧ gModMk d (u * m * k) = gModMk d a),
      α m * β k

/-- Principal-character main term for `gBilinearCongSum`. -/
def gBilinearMainSum (X M_max K_max : ℕ) (α β : ZInt → ℂ) (d : ZInt) : ℂ :=
  (2 / (gPhi d : ℂ)) * ∑ m ∈ gPrimaryBall M_max,
    ∑ k ∈ (gPrimaryBall K_max).filter (fun k => gnorm m * gnorm k ≤ X ∧ IsCoprime (m * k) d),
      α m * β k

/-- Shifted bilinear character sum for a character `χ` mod `c`, after pulling out divisors `g, h`. -/
def gShiftedBilinSum (X M_max K_max : ℕ) (α β : ZInt → ℂ)
    (g h : ZInt) {c : ZInt} (χ : GaussianChar c) : ℂ :=
  ∑ m' ∈ gPrimaryBall (M_max / gnorm g),
    ∑ k' ∈ (gPrimaryBall (K_max / gnorm h)).filter (fun k' => gnorm g * gnorm m' * (gnorm h * gnorm k') ≤ X),
      α (primary (g * m')) * β (primary (h * k')) * gCharEval χ m' * gCharEval χ k'

/-- Character orthogonality identity for `gBilinearCongSum - gBilinearMainSum`. -/
private lemma gBilinearCongSum_sub_main {X M_max K_max : ℕ} {α β : ZInt → ℂ}
    {d a : ZInt} (hd : d ≠ 0) (ha : IsCoprime a d) :
    gBilinearCongSum X M_max K_max α β d a - gBilinearMainSum X M_max K_max α β d =
      letI : Fintype (GaussianChar d) := fintypeGaussianChar hd
      (2 / (gPhi d : ℂ)) * ∑ χ ∈ (Finset.univ : Finset (GaussianChar d)).filter (fun χ => IsEvenChar χ ∧ χ ≠ 1),
        χ⁻¹ (gModMk d a) *
          ∑ m ∈ gPrimaryBall M_max,
            ∑ k ∈ (gPrimaryBall K_max).filter (fun k => gnorm m * gnorm k ≤ X),
              α m * β k * gCharEval χ m * gCharEval χ k := by
  letI : Fintype (GMod d) := fintypeGMod hd
  letI : Fintype (GaussianChar d) := fintypeGaussianChar hd
  have hphi_ne : (gPhi d : ℂ) ≠ 0 := by exact_mod_cast (gPhi_pos hd).ne'
  have hau : IsUnit (gModMk d a) := isUnit_gModMk_iff.2 ha
  have hunit_sum : ∀ χ : GaussianChar d,
      ∑ u ∈ gUnits, gCharEval χ u = if IsEvenChar χ then 2 else 0 := by
    intro χ
    by_cases he : IsEvenChar χ
    · rw [ite_eq_left he]
      have hc : ∀ u ∈ gUnits, gCharEval χ u = 1 := fun u hu => isEvenChar_unit he ((mem_gUnits_iff u).1 hu)
      rw [Finset.sum_congr rfl hc, Finset.sum_const, card_gUnits, nsmul_eq_mul]; norm_num
    · rw [ite_eq_right he]
      have hrot : gCharEval χ (-1) * ∑ u ∈ gUnits, gCharEval χ u = ∑ u ∈ gUnits, gCharEval χ u := by
        rw [Finset.mul_sum]
        have hneg_u : IsUnit (-1 : ZInt) := isUnit_one.neg
        refine Finset.sum_nbij (fun u => (-1 : ZInt) * u) ?_ ?_ ?_ ?_
        · intro u hu; exact (mem_gUnits_iff _).2 (hneg_u.mul ((mem_gUnits_iff u).1 hu))
        · intro u1 _ u2 _ h; exact mul_left_cancel₀ hneg_u.ne_zero h
        · intro v hv
          refine ⟨(-1 : ZInt) * v, (mem_gUnits_iff _).2 (hneg_u.mul ((mem_gUnits_iff v).1 hv)), ?_⟩
          dsimp only; ring
        · intro u _; rw [gCharEval_mul]
      have hne : gCharEval χ (-1) ≠ 1 := he
      have h0 : (gCharEval χ (-1) - 1) * ∑ u ∈ gUnits, gCharEval χ u = 0 := by linear_combination hrot
      exact (mul_eq_zero.1 h0).resolve_left (sub_ne_zero.2 hne)
  have horth : gBilinearCongSum X M_max K_max α β d a =
      (1 / (gPhi d : ℂ)) * ∑ χ : GaussianChar d, χ⁻¹ (gModMk d a) *
        ((∑ u ∈ gUnits, gCharEval χ u) *
          ∑ m ∈ gPrimaryBall M_max,
            ∑ k ∈ (gPrimaryBall K_max).filter (fun k => gnorm m * gnorm k ≤ X),
              α m * β k * gCharEval χ m * gCharEval χ k) := by
    unfold gBilinearCongSum
    have hrhs : (1 / (gPhi d : ℂ)) * ∑ χ : GaussianChar d, χ⁻¹ (gModMk d a) *
          ((∑ u ∈ gUnits, gCharEval χ u) *
            ∑ m ∈ gPrimaryBall M_max,
              ∑ k ∈ (gPrimaryBall K_max).filter (fun k => gnorm m * gnorm k ≤ X),
                α m * β k * gCharEval χ m * gCharEval χ k) =
        ∑ u ∈ gUnits, ∑ m ∈ gPrimaryBall M_max,
          ∑ k ∈ (gPrimaryBall K_max).filter (fun k => gnorm m * gnorm k ≤ X),
            (α m * β k) * ((1 / (gPhi d : ℂ)) * ∑ χ : GaussianChar d, χ⁻¹ (gModMk d a) * χ (gModMk d (u * m * k))) := by
      rw [Finset.mul_sum]
      have h1 : ∀ χ : GaussianChar d,
          (1 / (gPhi d : ℂ)) * (χ⁻¹ (gModMk d a) *
            ((∑ u ∈ gUnits, gCharEval χ u) *
              ∑ m ∈ gPrimaryBall M_max,
                ∑ k ∈ (gPrimaryBall K_max).filter (fun k => gnorm m * gnorm k ≤ X),
                  α m * β k * gCharEval χ m * gCharEval χ k)) =
          ∑ u ∈ gUnits, ∑ m ∈ gPrimaryBall M_max,
            ∑ k ∈ (gPrimaryBall K_max).filter (fun k => gnorm m * gnorm k ≤ X),
              (α m * β k) * ((1 / (gPhi d : ℂ)) * (χ⁻¹ (gModMk d a) * χ (gModMk d (u * m * k)))) := by
        intro χ
        rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hm : χ (gModMk d (u * m * k)) = gCharEval χ u * gCharEval χ m * gCharEval χ k := by
          simp only [gCharEval, map_mul]
        rw [hm]; ring
      rw [Finset.sum_congr rfl fun χ _ => h1 χ]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp_rw [← Finset.mul_sum]
    rw [hrhs]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun m _ => ?_
    have hfilt : (gPrimaryBall K_max).filter (fun k => gnorm m * gnorm k ≤ X ∧ gModMk d (u * m * k) = gModMk d a) =
        ((gPrimaryBall K_max).filter (fun k => gnorm m * gnorm k ≤ X)).filter
          (fun k => gModMk d (u * m * k) = gModMk d a) := by
      ext k; simp only [Finset.mem_filter]; tauto
    rw [hfilt, Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [sum_gaussianChar_inv_mul hd hau (gModMk d (u * m * k))]
    by_cases heq : gModMk d (u * m * k) = gModMk d a
    · rw [ite_eq_left heq, ite_eq_left heq.symm, one_div, inv_mul_cancel₀ hphi_ne, mul_one]
    · rw [ite_eq_right heq, ite_eq_right (Ne.symm heq), mul_zero, mul_zero]
  rw [horth]
  have hsplit : ∑ χ : GaussianChar d, χ⁻¹ (gModMk d a) *
        ((∑ u ∈ gUnits, gCharEval χ u) *
          ∑ m ∈ gPrimaryBall M_max,
            ∑ k ∈ (gPrimaryBall K_max).filter (fun k => gnorm m * gnorm k ≤ X),
              α m * β k * gCharEval χ m * gCharEval χ k) =
      2 * (∑ m ∈ gPrimaryBall M_max,
            ∑ k ∈ (gPrimaryBall K_max).filter (fun k => gnorm m * gnorm k ≤ X ∧ IsCoprime (m * k) d),
              α m * β k) +
      2 * ∑ χ ∈ (Finset.univ : Finset (GaussianChar d)).filter (fun χ => IsEvenChar χ ∧ χ ≠ 1),
        χ⁻¹ (gModMk d a) *
          ∑ m ∈ gPrimaryBall M_max,
            ∑ k ∈ (gPrimaryBall K_max).filter (fun k => gnorm m * gnorm k ≤ X),
              α m * β k * gCharEval χ m * gCharEval χ k := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : GaussianChar d))]
    congr 1
    · rw [inv_one, MulChar.one_apply hau, one_mul, hunit_sum 1, ite_eq_left isEvenChar_one]
      congr 1
      refine Finset.sum_congr rfl fun m _ => ?_
      have hfilt : (gPrimaryBall K_max).filter (fun k => gnorm m * gnorm k ≤ X ∧ IsCoprime (m * k) d) =
          ((gPrimaryBall K_max).filter (fun k => gnorm m * gnorm k ≤ X)).filter (fun k => IsCoprime (m * k) d) := by
        ext k; simp only [Finset.mem_filter]; tauto
      rw [hfilt, Finset.sum_filter (p := fun k => IsCoprime (m * k) d)]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [mul_assoc (α m * β k), ← gCharEval_mul]
      by_cases hcop : IsCoprime (m * k) d
      · rw [ite_eq_left hcop]; unfold gCharEval; rw [MulChar.one_apply (isUnit_gModMk_iff.2 hcop), mul_one]
      · rw [ite_eq_right hcop, gCharEval_eq_zero_of_not_isCoprime _ hcop, mul_zero]
    · rw [Finset.mul_sum]
      have herase : Finset.univ.erase (1 : GaussianChar d) =
          (Finset.univ : Finset (GaussianChar d)).filter (fun χ => χ ≠ 1) := by ext χ; simp
      rw [herase, Finset.sum_filter, Finset.sum_filter]
      refine Finset.sum_congr rfl fun χ _ => ?_
      rw [hunit_sum χ]
      by_cases hne : χ ≠ 1
      · by_cases he : IsEvenChar χ
        · rw [ite_eq_left hne, ite_eq_left he, ite_eq_left ⟨he, hne⟩]; ring
        · rw [ite_eq_left hne, ite_eq_right he, ite_eq_right (fun h => he h.1), zero_mul, mul_zero]
      · rw [ite_eq_right hne, ite_eq_right (fun h => hne h.2)]
  rw [hsplit]
  unfold gBilinearMainSum
  ring_nf
  congr 1; congr 1
  exact Finset.sum_congr (by ext χ; simp) fun _ _ => rfl

/-- Möbius expansion pulling divisors `g, h` of `r = primary (d / c)` out of an imprimitive even character `χ`. -/
private lemma imprimitive_bilinear_sum_le {X M_max K_max : ℕ} {α β : ZInt → ℂ}
    {d : ZInt} (hd : d ≠ 0) {χ : GaussianChar d} (he : IsEvenChar χ) :
    let c := gConductor hd χ
    let χs := gPrimitiveChar hd χ
    let r := primary (d / c)
    ‖∑ m ∈ gPrimaryBall M_max,
      ∑ k ∈ (gPrimaryBall K_max).filter (fun k => gnorm m * gnorm k ≤ X),
        α m * β k * gCharEval χ m * gCharEval χ k‖ ≤
    ∑ g ∈ gDivisors r, ∑ h ∈ gDivisors r, ‖gShiftedBilinSum X M_max K_max α β g h χs‖ := by
  intro c χs r
  have hc_dvd : c ∣ d := gConductor_dvd hd χ
  have hc0 : c ≠ 0 := gConductor_ne_zero hd χ
  have hr0 : r ≠ 0 :=
    isPrimary_ne_zero (isPrimary_primary fun h0 => hd (by rw [← EuclideanDomain.mul_div_cancel' hc0 hc_dvd, h0, mul_zero]))
  have hd_ass : Associated (c * r) d := by
    have h := (primary_associated (d / c)).mul_left c
    rwa [EuclideanDomain.mul_div_cancel' hc0 hc_dvd] at h
  have he_χs : IsEvenChar χs := gPrimitiveChar_isEven hd he
  have hchar_eq : ∀ z : ZInt, z ≠ 0 →
      gCharEval χ z = (∑ g ∈ gDivisors r, if g ∣ z then (gMu g : ℂ) else 0) * gCharEval χs z := by
    intro z hz
    rw [← gMu_coprime_indicator hz hr0]
    by_cases hcop_d : IsCoprime z d
    · have hcop_r : IsCoprime z r := by
        rcases hd_ass with ⟨u, hu⟩
        rw [← hu] at hcop_d
        exact (hcop_d.of_mul_right_left).of_mul_right_right
      rw [ite_eq_left hcop_r, one_mul, gPrimitiveChar_eval_of_isCoprime hd χ hcop_d]
    · rw [gCharEval_eq_zero_of_not_isCoprime χ hcop_d]
      by_cases hcop_r : IsCoprime z r
      · rw [ite_eq_left hcop_r, one_mul]
        have hncop_c : ¬ IsCoprime z c := by
          intro hcop_c
          apply hcop_d
          rcases hd_ass with ⟨u, hu⟩
          rw [← hu]
          have hcu : IsCoprime z (u : ZInt) :=
            ⟨0, ((u⁻¹ : ZIntˣ) : ZInt), by rw [zero_mul, zero_add, mul_comm, Units.mul_inv]⟩
          exact (hcop_c.mul_right hcop_r).mul_right hcu
        rw [gCharEval_eq_zero_of_not_isCoprime χs hncop_c]
      · rw [ite_eq_right hcop_r, zero_mul]
  have hexpand : ∑ m ∈ gPrimaryBall M_max,
        ∑ k ∈ (gPrimaryBall K_max).filter (fun k => gnorm m * gnorm k ≤ X),
          α m * β k * gCharEval χ m * gCharEval χ k =
      ∑ g ∈ gDivisors r, ∑ h ∈ gDivisors r,
        (gMu g : ℂ) * (gMu h : ℂ) * gCharEval χs g * gCharEval χs h *
          gShiftedBilinSum X M_max K_max α β g h χs := by
    have h1 : ∑ m ∈ gPrimaryBall M_max,
          ∑ k ∈ (gPrimaryBall K_max).filter (fun k => gnorm m * gnorm k ≤ X),
            α m * β k * gCharEval χ m * gCharEval χ k =
        ∑ g ∈ gDivisors r, ∑ h ∈ gDivisors r,
          ∑ m ∈ (gPrimaryBall M_max).filter (fun m => g ∣ m),
            ∑ k ∈ (gPrimaryBall K_max).filter (fun k => gnorm m * gnorm k ≤ X ∧ h ∣ k),
              (gMu g : ℂ) * (gMu h : ℂ) * (α m * β k * gCharEval χs m * gCharEval χs k) := by
      have hterm : ∀ m ∈ gPrimaryBall M_max,
          ∑ k ∈ (gPrimaryBall K_max).filter (fun k => gnorm m * gnorm k ≤ X),
            α m * β k * gCharEval χ m * gCharEval χ k =
          ∑ g ∈ gDivisors r, ∑ h ∈ gDivisors r,
            ∑ k ∈ (gPrimaryBall K_max).filter (fun k => gnorm m * gnorm k ≤ X),
              (if g ∣ m then (gMu g : ℂ) else 0) * (if h ∣ k then (gMu h : ℂ) else 0) *
                (α m * β k * gCharEval χs m * gCharEval χs k) := by
        intro m hm
        have hm0 : m ≠ 0 := isPrimary_ne_zero (mem_gPrimaryBall.1 hm).1
        have hinner : ∀ k ∈ (gPrimaryBall K_max).filter (fun k => gnorm m * gnorm k ≤ X),
            α m * β k * gCharEval χ m * gCharEval χ k =
            ∑ g ∈ gDivisors r, ∑ h ∈ gDivisors r,
              (if g ∣ m then (gMu g : ℂ) else 0) * (if h ∣ k then (gMu h : ℂ) else 0) *
                (α m * β k * gCharEval χs m * gCharEval χs k) := by
          intro k hk
          have hk0 : k ≠ 0 := isPrimary_ne_zero (mem_gPrimaryBall.1 (Finset.mem_filter.1 hk).1).1
          rw [hchar_eq m hm0, hchar_eq k hk0]
          calc α m * β k * ((∑ g ∈ gDivisors r, if g ∣ m then (gMu g : ℂ) else 0) * gCharEval χs m) *
                ((∑ h ∈ gDivisors r, if h ∣ k then (gMu h : ℂ) else 0) * gCharEval χs k)
              = ((∑ g ∈ gDivisors r, if g ∣ m then (gMu g : ℂ) else 0) *
                  (∑ h ∈ gDivisors r, if h ∣ k then (gMu h : ℂ) else 0)) *
                  (α m * β k * gCharEval χs m * gCharEval χs k) := by ring
            _ = (∑ g ∈ gDivisors r, ∑ h ∈ gDivisors r,
                  (if g ∣ m then (gMu g : ℂ) else 0) * (if h ∣ k then (gMu h : ℂ) else 0)) *
                  (α m * β k * gCharEval χs m * gCharEval χs k) := by rw [Finset.sum_mul_sum]
            _ = ∑ g ∈ gDivisors r, ∑ h ∈ gDivisors r,
                  (if g ∣ m then (gMu g : ℂ) else 0) * (if h ∣ k then (gMu h : ℂ) else 0) *
                    (α m * β k * gCharEval χs m * gCharEval χs k) := by
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun g _ => Finset.sum_mul _ _ _
        rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [Finset.sum_comm]
      rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [Finset.sum_filter (p := fun m => g ∣ m)]
      refine Finset.sum_congr rfl fun m _ => ?_
      by_cases hgm : g ∣ m
      · simp_rw [ite_eq_left hgm]
        have hfk : (gPrimaryBall K_max).filter (fun k => gnorm m * gnorm k ≤ X ∧ h ∣ k) =
            ((gPrimaryBall K_max).filter (fun k => gnorm m * gnorm k ≤ X)).filter (fun k => h ∣ k) := by
          ext k; simp only [Finset.mem_filter]; tauto
        rw [hfk, Finset.sum_filter (p := fun k => h ∣ k)]
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases hhk : h ∣ k
        · rw [ite_eq_left hhk, ite_eq_left hhk]
        · rw [ite_eq_right hhk, ite_eq_right hhk, mul_zero, zero_mul]
      · simp_rw [ite_eq_right hgm]
        exact Finset.sum_eq_zero fun k _ => by rw [zero_mul, zero_mul]
    rw [h1]
    refine Finset.sum_congr rfl fun g hg => Finset.sum_congr rfl fun h hh => ?_
    have hgp : IsPrimary g := (mem_gDivisors.1 hg).2.1
    have hhp : IsPrimary h := (mem_gDivisors.1 hh).2.1
    have hg0 : g ≠ 0 := isPrimary_ne_zero hgp
    have hh0 : h ≠ 0 := isPrimary_ne_zero hhp
    have hgn_g : 0 < gnorm g := (gnorm_pos_iff g).2 hg0
    have hgn_h : 0 < gnorm h := (gnorm_pos_iff h).2 hh0
    unfold gShiftedBilinSum
    rw [Finset.mul_sum]
    refine Finset.sum_nbij (fun m => primary (m / g)) ?_ ?_ ?_ ?_
    · intro m hm
      rcases Finset.mem_filter.1 hm with ⟨hmB, hgm⟩
      rcases mem_gPrimaryBall.1 hmB with ⟨hmp, hmM⟩
      have hm0 : m ≠ 0 := isPrimary_ne_zero hmp
      have hq0 : m / g ≠ 0 := by
        intro h0; apply hm0; rw [← EuclideanDomain.mul_div_cancel' hg0 hgm, h0, mul_zero]
      have hgn : gnorm g * gnorm (m / g) = gnorm m := by
        rw [← gnorm_mul, EuclideanDomain.mul_div_cancel' hg0 hgm]
      refine mem_gPrimaryBall.2 ⟨isPrimary_primary hq0, ?_⟩
      rw [gnorm_primary]
      exact (Nat.le_div_iff_mul_le hgn_g).2 (by rw [mul_comm, hgn]; exact hmM)
    · intro m1 hm1 m2 hm2 heq
      dsimp only at heq
      rcases Finset.mem_filter.1 hm1 with ⟨hm1B, hgm1⟩
      rcases Finset.mem_filter.1 hm2 with ⟨hm2B, hgm2⟩
      have hass1 : Associated (g * primary (m1 / g)) m1 := by
        have h' := (primary_associated (m1 / g)).mul_left g
        rwa [EuclideanDomain.mul_div_cancel' hg0 hgm1] at h'
      have hass2 : Associated (g * primary (m1 / g)) m2 := by
        rw [heq]
        have h' := (primary_associated (m2 / g)).mul_left g
        rwa [EuclideanDomain.mul_div_cancel' hg0 hgm2] at h'
      exact primary_unique (mem_gPrimaryBall.1 hm1B).1 (mem_gPrimaryBall.1 hm2B).1
        (hass1.symm.trans hass2)
    · intro m' hm'
      rcases mem_gPrimaryBall.1 hm' with ⟨hm'p, hm'M⟩
      have hm'0 : m' ≠ 0 := isPrimary_ne_zero hm'p
      refine ⟨primary (g * m'), Finset.mem_filter.2 ⟨mem_gPrimaryBall.2 ⟨isPrimary_primary (mul_ne_zero hg0 hm'0), ?_⟩, ?_⟩, ?_⟩
      · rw [gnorm_primary, gnorm_mul]
        calc gnorm g * gnorm m' ≤ gnorm g * (M_max / gnorm g) := Nat.mul_le_mul_left _ hm'M
          _ ≤ M_max := Nat.mul_div_le M_max (gnorm g)
      · exact (dvd_mul_right g m').trans (primary_associated (g * m')).symm.dvd
      · dsimp only
        have hass : Associated (primary (g * m') / g) m' := by
          rcases primary_associated (g * m') with ⟨u, hu⟩
          have heq : primary (g * m') / g = m' * (u⁻¹ : ZIntˣ) := by
            have hmul : g * (m' * (u⁻¹ : ZIntˣ)) = primary (g * m') := by
              have hu' : primary (g * m') * (u : ZInt) = g * m' := hu
              have h2 := congrArg (fun t => t * ((u⁻¹ : ZIntˣ) : ZInt)) hu'
              simp only [mul_assoc, Units.mul_inv, mul_one] at h2
              exact h2.symm
            rw [← hmul, gDiv_mul_left hg0]
          rw [heq]; exact ⟨u, by rw [mul_assoc, Units.inv_mul, mul_one]⟩
        exact primary_unique (isPrimary_primary (ne_zero_of_associated hass hm'0))
          hm'p ((primary_associated _).trans hass)
    · intro m hm
      rcases Finset.mem_filter.1 hm with ⟨hmB, hgm⟩
      have hmp : IsPrimary m := (mem_gPrimaryBall.1 hmB).1
      have hm_eq : primary (g * primary (m / g)) = m := by
        have hass : Associated (g * primary (m / g)) m := by
          have h' := (primary_associated (m / g)).mul_left g
          rwa [EuclideanDomain.mul_div_cancel' hg0 hgm] at h'
        exact primary_unique (isPrimary_primary (ne_zero_of_associated hass (isPrimary_ne_zero hmp))) hmp
          ((primary_associated _).trans hass)
      have hgn_m : gnorm g * gnorm (primary (m / g)) = gnorm m := by
        rw [← gnorm_mul, ← gnorm_primary (g * primary (m / g)), hm_eq]
      rw [Finset.mul_sum]
      refine Finset.sum_nbij (fun k => primary (k / h)) ?_ ?_ ?_ ?_
      · intro k hk
        rcases Finset.mem_filter.1 hk with ⟨hkB, hmkX, hhk⟩
        rcases mem_gPrimaryBall.1 hkB with ⟨hkp, hkK⟩
        have hk0 : k ≠ 0 := isPrimary_ne_zero hkp
        have hq0 : k / h ≠ 0 := by
          intro h0; apply hk0; rw [← EuclideanDomain.mul_div_cancel' hh0 hhk, h0, mul_zero]
        have hgn_k : gnorm h * gnorm (k / h) = gnorm k := by
          rw [← gnorm_mul, EuclideanDomain.mul_div_cancel' hh0 hhk]
        refine Finset.mem_filter.2 ⟨mem_gPrimaryBall.2 ⟨isPrimary_primary hq0, ?_⟩, ?_⟩
        · rw [gnorm_primary]
          exact (Nat.le_div_iff_mul_le hgn_h).2 (by rw [mul_comm, hgn_k]; exact hkK)
        · rw [hgn_m, gnorm_primary, hgn_k]; exact hmkX
      · intro k1 hk1 k2 hk2 heq
        dsimp only at heq
        rcases Finset.mem_filter.1 hk1 with ⟨hk1B, _, hhk1⟩
        rcases Finset.mem_filter.1 hk2 with ⟨hk2B, _, hhk2⟩
        have hass1 : Associated (h * primary (k1 / h)) k1 := by
          have h' := (primary_associated (k1 / h)).mul_left h
          rwa [EuclideanDomain.mul_div_cancel' hh0 hhk1] at h'
        have hass2 : Associated (h * primary (k1 / h)) k2 := by
          rw [heq]
          have h' := (primary_associated (k2 / h)).mul_left h
          rwa [EuclideanDomain.mul_div_cancel' hh0 hhk2] at h'
        exact primary_unique (mem_gPrimaryBall.1 hk1B).1 (mem_gPrimaryBall.1 hk2B).1
          (hass1.symm.trans hass2)
      · intro k' hk'
        rcases Finset.mem_filter.1 hk' with ⟨hk'B, hleX⟩
        rcases mem_gPrimaryBall.1 hk'B with ⟨hk'p, hk'K⟩
        have hk'0 : k' ≠ 0 := isPrimary_ne_zero hk'p
        refine ⟨primary (h * k'), Finset.mem_filter.2 ⟨mem_gPrimaryBall.2 ⟨isPrimary_primary (mul_ne_zero hh0 hk'0), ?_⟩, ?_, ?_⟩, ?_⟩
        · rw [gnorm_primary, gnorm_mul]
          calc gnorm h * gnorm k' ≤ gnorm h * (K_max / gnorm h) := Nat.mul_le_mul_left _ hk'K
            _ ≤ K_max := Nat.mul_div_le K_max (gnorm h)
        · rw [gnorm_primary, gnorm_mul, ← hgn_m]; exact hleX
        · exact (dvd_mul_right h k').trans (primary_associated (h * k')).symm.dvd
        · dsimp only
          have hass : Associated (primary (h * k') / h) k' := by
            rcases primary_associated (h * k') with ⟨u, hu⟩
            have heq : primary (h * k') / h = k' * (u⁻¹ : ZIntˣ) := by
              have hmul : h * (k' * (u⁻¹ : ZIntˣ)) = primary (h * k') := by
                have h2 := congrArg (fun t => t * ((u⁻¹ : ZIntˣ) : ZInt)) hu
                simp only [mul_assoc, Units.mul_inv, mul_one] at h2
                exact h2.symm
              rw [← hmul, gDiv_mul_left hh0]
            rw [heq]; exact ⟨u, by rw [mul_assoc, Units.inv_mul, mul_one]⟩
          exact primary_unique (isPrimary_primary (ne_zero_of_associated hass hk'0))
            hk'p ((primary_associated _).trans hass)
      · intro k hk
        rcases Finset.mem_filter.1 hk with ⟨hkB, _, hhk⟩
        have hkp : IsPrimary k := (mem_gPrimaryBall.1 hkB).1
        have hk_eq : primary (h * primary (k / h)) = k := by
          have hass : Associated (h * primary (k / h)) k := by
            have h' := (primary_associated (k / h)).mul_left h
            rwa [EuclideanDomain.mul_div_cancel' hh0 hhk] at h'
          exact primary_unique (isPrimary_primary (ne_zero_of_associated hass (isPrimary_ne_zero hkp))) hkp
            ((primary_associated _).trans hass)
        rw [hm_eq, hk_eq]
        have hcm : gCharEval χs m = gCharEval χs g * gCharEval χs (primary (m / g)) := by
          conv_lhs => rw [← hm_eq]
          rw [isEvenChar_primary he_χs, gCharEval_mul]
        have hck : gCharEval χs k = gCharEval χs h * gCharEval χs (primary (k / h)) := by
          conv_lhs => rw [← hk_eq]
          rw [isEvenChar_primary he_χs, gCharEval_mul]
        rw [hcm, hck]; ring
  rw [hexpand]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun g _ => ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun h _ => ?_)
  rw [norm_mul, norm_mul, norm_mul, norm_mul]
  have hmu_le : ∀ z : ZInt, ‖(gMu z : ℂ)‖ ≤ 1 := fun z => by
    rw [Complex.norm_intCast]
    unfold gMu; split_ifs <;> simp
  have h1 := hmu_le g
  have h2 := hmu_le h
  have h3 := norm_gCharEval_le_one hc0 χs g
  have h4 := norm_gCharEval_le_one hc0 χs h
  have hprod_le : ‖(gMu g : ℂ)‖ * ‖(gMu h : ℂ)‖ * ‖gCharEval χs g‖ * ‖gCharEval χs h‖ ≤ 1 := by
    calc ‖(gMu g : ℂ)‖ * ‖(gMu h : ℂ)‖ * ‖gCharEval χs g‖ * ‖gCharEval χs h‖
        ≤ 1 * 1 * 1 * 1 := by gcongr
      _ = 1 := by norm_num
  exact mul_le_of_le_one_left (norm_nonneg _) hprod_le

/-- Primitive character reduction for `∑_{d ≤ Q} ‖gBilinearCongSum - gBilinearMainSum‖`. -/
lemma bilinear_char_sum_reduction {X Q M_max K_max : ℕ} (hQ : 1 ≤ Q)
    (α β : ZInt → ℂ) (a : ZInt) :
    ∑ d ∈ (gPrimaryBall Q).filter (fun d => IsCoprime a d),
        ‖gBilinearCongSum X M_max K_max α β d a - gBilinearMainSum X M_max K_max α β d‖ ≤
      4 * (20 * (Real.log (Q : ℝ) + 1)) ^ 2 *
        ∑ g ∈ gPrimaryBall Q, ∑ h ∈ gPrimaryBall Q,
          (1 / (gPhi (gPrimaryLcm g h) : ℝ)) *
            ∑ c ∈ (gPrimaryBall Q).filter (fun c => 1 < gnorm c),
              (1 / (gPhi c : ℝ)) *
                (if hc : c = 0 then 0 else
                  letI : Fintype (GaussianChar c) := fintypeGaussianChar hc
                  ∑ χ ∈ (Finset.univ : Finset (GaussianChar c)).filter
                      (fun χ => gIsPrimitive χ ∧ IsEvenChar χ ∧ χ ≠ 1),
                    ‖gShiftedBilinSum X M_max K_max α β g h χ‖) := by
  let S_prim (g h c : ZInt) : ℝ :=
    if hc : c = 0 then 0 else
      letI : Fintype (GaussianChar c) := fintypeGaussianChar hc
      ∑ χ ∈ (Finset.univ : Finset (GaussianChar c)).filter
          (fun χ => gIsPrimitive χ ∧ IsEvenChar χ ∧ χ ≠ 1),
        ‖gShiftedBilinSum X M_max K_max α β g h χ‖
  have hS_nn : ∀ g h c, 0 ≤ S_prim g h c := fun g h c => by
    dsimp only [S_prim]; split_ifs with hc
    · exact le_rfl
    · exact Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hper_d : ∀ d ∈ (gPrimaryBall Q).filter (fun d => IsCoprime a d),
      ‖gBilinearCongSum X M_max K_max α β d a - gBilinearMainSum X M_max K_max α β d‖ ≤
      (4 / (gPhi d : ℝ)) *
        ∑ c ∈ (gDivisors d).filter (fun c => 1 < gnorm c),
          ∑ g ∈ gDivisors (primary (d / c)), ∑ h ∈ gDivisors (primary (d / c)),
            S_prim g h c := by
    intro d hd_mem
    rcases Finset.mem_filter.1 hd_mem with ⟨hdB, hacop⟩
    have hdp : IsPrimary d := (mem_gPrimaryBall.1 hdB).1
    have hd0 : d ≠ 0 := isPrimary_ne_zero hdp
    have hau : IsUnit (gModMk d a) := isUnit_gModMk_iff.2 hacop
    rw [gBilinearCongSum_sub_main hd0 hacop, norm_mul, norm_div,
      show ‖(2 : ℂ)‖ = 2 by norm_num, Complex.norm_natCast]
    have h24 : (2 : ℝ) / (gPhi d : ℝ) ≤ 4 / (gPhi d : ℝ) :=
      div_le_div_of_nonneg_right (by norm_num) (Nat.cast_nonneg _)
    refine mul_le_mul h24 ?_ (norm_nonneg _) (by positivity)
    letI : Fintype (GaussianChar d) := fintypeGaussianChar hd0
    have h1 : ‖∑ χ ∈ (Finset.univ : Finset (GaussianChar d)).filter (fun χ => IsEvenChar χ ∧ χ ≠ 1),
          χ⁻¹ (gModMk d a) *
            ∑ m ∈ gPrimaryBall M_max,
              ∑ k ∈ (gPrimaryBall K_max).filter (fun k => gnorm m * gnorm k ≤ X),
                α m * β k * gCharEval χ m * gCharEval χ k‖ ≤
        ∑ χ ∈ (Finset.univ : Finset (GaussianChar d)).filter (fun χ => IsEvenChar χ ∧ χ ≠ 1),
          ∑ g ∈ gDivisors (primary (d / gConductor hd0 χ)),
            ∑ h ∈ gDivisors (primary (d / gConductor hd0 χ)),
              ‖gShiftedBilinSum X M_max K_max α β g h (gPrimitiveChar hd0 χ)‖ := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun χ hχ => ?_)
      rcases (Finset.mem_filter.1 hχ).2 with ⟨he, _⟩
      rw [norm_mul, norm_gChar_apply hd0 χ⁻¹ (gModMk d a), ite_eq_left hau, one_mul]
      exact imprimitive_bilinear_sum_le hd0 he
    refine h1.trans ?_
    -- Group χ by its conductor c = gConductor hd0 χ ∈ (gDivisors d).filter (1 < gnorm c)
    have hfiber : ∀ χ ∈ (Finset.univ : Finset (GaussianChar d)).filter (fun χ => IsEvenChar χ ∧ χ ≠ 1),
        gConductor hd0 χ ∈ (gDivisors d).filter (fun c => 1 < gnorm c) := by
      intro χ hχ
      have hne1 : χ ≠ 1 := (Finset.mem_filter.1 hχ).2.2
      refine Finset.mem_filter.2 ⟨gConductor_mem_gDivisors hd0 χ, ?_⟩
      by_contra hle
      push Not at hle
      have hgn1 : gnorm (gConductor hd0 χ) = 1 :=
        le_antisymm hle ((gnorm_pos_iff _).2 (gConductor_ne_zero hd0 χ))
      have hc1 : gConductor hd0 χ = 1 :=
        primary_unique (gConductor_isPrimary hd0 χ) isPrimary_one
          (associated_one_iff_isUnit.2 ((isUnit_iff_gnorm_eq_one _).2 hgn1))
      have hχs1 : gPrimitiveChar hd0 χ = 1 := by
        have h1 : ∀ y : GMod (gConductor hd0 χ), y = 1 := by
          intro y
          rcases gModMk_surjective (gConductor hd0 χ) y with ⟨z, rfl⟩
          rw [← map_one (gModMk (gConductor hd0 χ))]
          exact Ideal.Quotient.eq.2 (by rw [hc1]; exact Ideal.mem_span_singleton.2 (one_dvd _))
        ext x
        rw [MulChar.one_apply x.isUnit]
        have hx1 : (x : GMod (gConductor hd0 χ)) = 1 := h1 x.val
        rw [hx1, map_one]
      apply hne1
      rw [eq_gChangeLevel_gPrimitiveChar hd0 χ, hχs1, gChangeLevel_one]
    rw [← Finset.sum_fiberwise_of_maps_to hfiber]
    refine Finset.sum_le_sum fun c hc => ?_
    have hc0 : c ≠ 0 := isPrimary_ne_zero (mem_gDivisors.1 (Finset.mem_filter.1 hc).1).2.1
    have hc_dvd : c ∣ d := (mem_gDivisors.1 (Finset.mem_filter.1 hc).1).2.2
    have hrew : ∑ χ ∈ ((Finset.univ : Finset (GaussianChar d)).filter (fun χ => IsEvenChar χ ∧ χ ≠ 1)).filter
          (fun χ => gConductor hd0 χ = c),
          ∑ g ∈ gDivisors (primary (d / gConductor hd0 χ)),
            ∑ h ∈ gDivisors (primary (d / gConductor hd0 χ)),
              ‖gShiftedBilinSum X M_max K_max α β g h (gPrimitiveChar hd0 χ)‖ =
        ∑ g ∈ gDivisors (primary (d / c)), ∑ h ∈ gDivisors (primary (d / c)),
          ∑ χ ∈ ((Finset.univ : Finset (GaussianChar d)).filter (fun χ => IsEvenChar χ ∧ χ ≠ 1)).filter
            (fun χ => gConductor hd0 χ = c),
            ‖gShiftedBilinSum X M_max K_max α β g h (gPrimitiveChar hd0 χ)‖ := by
      have hcongr : ∑ χ ∈ ((Finset.univ : Finset (GaussianChar d)).filter (fun χ => IsEvenChar χ ∧ χ ≠ 1)).filter
            (fun χ => gConductor hd0 χ = c),
            ∑ g ∈ gDivisors (primary (d / gConductor hd0 χ)),
              ∑ h ∈ gDivisors (primary (d / gConductor hd0 χ)),
                ‖gShiftedBilinSum X M_max K_max α β g h (gPrimitiveChar hd0 χ)‖ =
          ∑ χ ∈ ((Finset.univ : Finset (GaussianChar d)).filter (fun χ => IsEvenChar χ ∧ χ ≠ 1)).filter
            (fun χ => gConductor hd0 χ = c),
            ∑ g ∈ gDivisors (primary (d / c)),
              ∑ h ∈ gDivisors (primary (d / c)),
                ‖gShiftedBilinSum X M_max K_max α β g h (gPrimitiveChar hd0 χ)‖ := by
        refine Finset.sum_congr rfl fun χ hχ => ?_
        have hdiv : gDivisors (primary (d / gConductor hd0 χ)) = gDivisors (primary (d / c)) := by
          rw [(Finset.mem_filter.1 hχ).2]
        rw [hdiv]
      rw [hcongr, Finset.sum_comm]
      refine Finset.sum_congr rfl fun g _ => Finset.sum_comm
    rw [hrew]
    refine Finset.sum_le_sum fun g _ => Finset.sum_le_sum fun h _ => ?_
    dsimp only [S_prim]; rw [dite_eq_right hc0]
    letI : Fintype (GaussianChar c) := fintypeGaussianChar hc0
    -- Inject χ ↦ cast (by rw [hcond]) (gPrimitiveChar hd0 χ) into primitive even nonprincipal chars mod c
    let mapChi : GaussianChar d → GaussianChar c :=
      fun χ => if hcond : gConductor hd0 χ = c then hcond ▸ gPrimitiveChar hd0 χ else 1
    have hnorm_eq : ∀ χ ∈ ((Finset.univ : Finset (GaussianChar d)).filter (fun χ => IsEvenChar χ ∧ χ ≠ 1)).filter
        (fun χ => gConductor hd0 χ = c),
        ‖gShiftedBilinSum X M_max K_max α β g h (gPrimitiveChar hd0 χ)‖ =
        ‖gShiftedBilinSum X M_max K_max α β g h (mapChi χ)‖ := by
      intro χ hχ
      have hcond : gConductor hd0 χ = c := (Finset.mem_filter.1 hχ).2
      dsimp only [mapChi]; rw [dite_eq_left hcond]
      subst hcond; rfl
    rw [Finset.sum_congr rfl hnorm_eq]
    refine sum_le_sum_of_injOn_nonneg (f := fun ψ => ‖gShiftedBilinSum X M_max K_max α β g h ψ‖) mapChi ?_ ?_ ?_
    · intro χ hχ
      have hcond : gConductor hd0 χ = c := (Finset.mem_filter.1 hχ).2
      rcases (Finset.mem_filter.1 (Finset.mem_filter.1 hχ).1).2 with ⟨he, hne1⟩
      dsimp only [mapChi]; rw [dite_eq_left hcond]
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
      · subst hcond; exact gPrimitiveChar_isPrimitive hd0 χ
      · subst hcond; exact gPrimitiveChar_isEven hd0 he
      · subst hcond
        intro h1; dsimp only at h1; apply hne1
        rw [eq_gChangeLevel_gPrimitiveChar hd0 χ, h1, gChangeLevel_one]
    · intro χ1 hχ1 χ2 hχ2 heq
      have hc1 : gConductor hd0 χ1 = c := (Finset.mem_filter.1 hχ1).2
      have hc2 : gConductor hd0 χ2 = c := (Finset.mem_filter.1 hχ2).2
      dsimp only [mapChi] at heq
      rw [dite_eq_left hc1, dite_eq_left hc2] at heq
      have h1 := eq_gChangeLevel_gPrimitiveChar hd0 χ1
      have h2 := eq_gChangeLevel_gPrimitiveChar hd0 χ2
      rw [h1, h2]
      have hcast_eq : ∀ {c' : ZInt} (hcc : c' = c) (hdvd : c' ∣ d) (ψ : GaussianChar c'),
          gChangeLevel hdvd ψ = gChangeLevel hc_dvd (hcc ▸ ψ) := by
        intro c' hcc; subst hcc; intro _ _; rfl
      rw [hcast_eq hc1 (gConductor_dvd hd0 χ1), hcast_eq hc2 (gConductor_dvd hd0 χ2), heq]
    · intro χ _; exact norm_nonneg _
  -- Sum hper_d over d ∈ (gPrimaryBall Q).filter (IsCoprime a d) ⊆ gPrimaryBall Q
  have hstep1 : ∑ d ∈ (gPrimaryBall Q).filter (fun d => IsCoprime a d),
        ‖gBilinearCongSum X M_max K_max α β d a - gBilinearMainSum X M_max K_max α β d‖ ≤
      4 * ∑ d ∈ gPrimaryBall Q, (1 / (gPhi d : ℝ)) *
        ∑ c ∈ (gDivisors d).filter (fun c => 1 < gnorm c),
          ∑ g ∈ gDivisors (primary (d / c)), ∑ h ∈ gDivisors (primary (d / c)), S_prim g h c := by
    calc ∑ d ∈ (gPrimaryBall Q).filter (fun d => IsCoprime a d),
            ‖gBilinearCongSum X M_max K_max α β d a - gBilinearMainSum X M_max K_max α β d‖
        ≤ ∑ d ∈ (gPrimaryBall Q).filter (fun d => IsCoprime a d),
            (4 / (gPhi d : ℝ)) *
              ∑ c ∈ (gDivisors d).filter (fun c => 1 < gnorm c),
                ∑ g ∈ gDivisors (primary (d / c)), ∑ h ∈ gDivisors (primary (d / c)), S_prim g h c :=
          Finset.sum_le_sum hper_d
      _ ≤ ∑ d ∈ gPrimaryBall Q,
            (4 / (gPhi d : ℝ)) *
              ∑ c ∈ (gDivisors d).filter (fun c => 1 < gnorm c),
                ∑ g ∈ gDivisors (primary (d / c)), ∑ h ∈ gDivisors (primary (d / c)), S_prim g h c :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun d _ _ =>
            mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
              Finset.sum_nonneg fun _ _ => hS_nn _ _ _)
      _ = 4 * ∑ d ∈ gPrimaryBall Q, (1 / (gPhi d : ℝ)) *
            ∑ c ∈ (gDivisors d).filter (fun c => 1 < gnorm c),
              ∑ g ∈ gDivisors (primary (d / c)), ∑ h ∈ gDivisors (primary (d / c)), S_prim g h c := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun d _ => by ring
  -- Re-index (d, c) via (c, r) where r = primary (d / c), d = primary (c * r)
  have hstep2 : ∑ d ∈ gPrimaryBall Q, (1 / (gPhi d : ℝ)) *
        ∑ c ∈ (gDivisors d).filter (fun c => 1 < gnorm c),
          ∑ g ∈ gDivisors (primary (d / c)), ∑ h ∈ gDivisors (primary (d / c)), S_prim g h c ≤
      ∑ g ∈ gPrimaryBall Q, ∑ h ∈ gPrimaryBall Q,
        ∑ c ∈ (gPrimaryBall Q).filter (fun c => 1 < gnorm c),
          (∑ r ∈ (gPrimaryBall Q).filter (fun r => gnorm c * gnorm r ≤ Q ∧ g ∣ r ∧ h ∣ r),
            (1 / (gPhi (primary (c * r)) : ℝ))) * S_prim g h c := by
    have hlhs : ∑ d ∈ gPrimaryBall Q, (1 / (gPhi d : ℝ)) *
          ∑ c ∈ (gDivisors d).filter (fun c => 1 < gnorm c),
            ∑ g ∈ gDivisors (primary (d / c)), ∑ h ∈ gDivisors (primary (d / c)), S_prim g h c =
        ∑ c ∈ (gPrimaryBall Q).filter (fun c => 1 < gnorm c),
          ∑ r ∈ (gPrimaryBall Q).filter (fun r => gnorm c * gnorm r ≤ Q),
            (1 / (gPhi (primary (c * r)) : ℝ)) *
              ∑ g ∈ gDivisors r, ∑ h ∈ gDivisors r, S_prim g h c := by
      simp_rw [Finset.mul_sum]
      conv_lhs => rw [Finset.sum_sigma']
      conv_rhs => rw [Finset.sum_sigma']
      refine Finset.sum_nbij (fun x : (_ : ZInt) × ZInt => Sigma.mk x.2 (primary (x.1 / x.2))) ?_ ?_ ?_ ?_
      · intro x hx
        rcases Finset.mem_sigma.1 hx with ⟨hdB, hcF⟩
        rcases mem_gPrimaryBall.1 hdB with ⟨hdp, hdQ⟩
        rcases Finset.mem_filter.1 hcF with ⟨hcD, hcgt⟩
        rcases mem_gDivisors.1 hcD with ⟨hd0, hcp, hcd⟩
        have hc0 : x.2 ≠ 0 := isPrimary_ne_zero hcp
        have hq0 : x.1 / x.2 ≠ 0 := by
          intro h0; apply hd0; rw [← EuclideanDomain.mul_div_cancel' hc0 hcd, h0, mul_zero]
        have hgn : gnorm x.2 * gnorm (x.1 / x.2) = gnorm x.1 := by
          rw [← gnorm_mul, EuclideanDomain.mul_div_cancel' hc0 hcd]
        refine Finset.mem_sigma.2 ⟨Finset.mem_filter.2 ⟨mem_gPrimaryBall.2 ⟨hcp,
          (Nat.le_mul_of_pos_right _ ((gnorm_pos_iff _).2 hq0)).trans (hgn.symm ▸ hdQ)⟩, hcgt⟩,
          Finset.mem_filter.2 ⟨mem_gPrimaryBall.2 ⟨isPrimary_primary hq0, ?_⟩, ?_⟩⟩
        · rw [gnorm_primary]
          exact (Nat.le_mul_of_pos_left _ ((gnorm_pos_iff _).2 hc0)).trans (hgn.symm ▸ hdQ)
        · rw [gnorm_primary, hgn]; exact hdQ
      · intro x1 hx1 x2 hx2 heq
        rcases Finset.mem_sigma.1 hx1 with ⟨hd1B, hc1F⟩
        rcases Finset.mem_sigma.1 hx2 with ⟨hd2B, hc2F⟩
        have h2 : x1.2 = x2.2 := congrArg Sigma.fst heq
        have hq : primary (x1.1 / x1.2) = primary (x2.1 / x2.2) := by
          have := congrArg Sigma.snd heq; simpa using this
        have hc0 : x1.2 ≠ 0 := isPrimary_ne_zero (mem_gDivisors.1 (Finset.mem_filter.1 hc1F).1).2.1
        have h1 : x1.1 = x2.1 := by
          have hass1 : Associated (x1.2 * primary (x1.1 / x1.2)) x1.1 := by
            have h' := (primary_associated (x1.1 / x1.2)).mul_left x1.2
            rwa [EuclideanDomain.mul_div_cancel' hc0 (mem_gDivisors.1 (Finset.mem_filter.1 hc1F).1).2.2] at h'
          have hass2 : Associated (x1.2 * primary (x1.1 / x1.2)) x2.1 := by
            rw [hq, h2]
            have h' := (primary_associated (x2.1 / x2.2)).mul_left x2.2
            rwa [EuclideanDomain.mul_div_cancel' (h2 ▸ hc0) (mem_gDivisors.1 (Finset.mem_filter.1 hc2F).1).2.2] at h'
          exact primary_unique (mem_gPrimaryBall.1 hd1B).1 (mem_gPrimaryBall.1 hd2B).1
            (hass1.symm.trans hass2)
        cases x1; cases x2; simp only at h1 h2; subst h1; subst h2; rfl
      · intro y hy
        rcases Finset.mem_sigma.1 hy with ⟨hcF, hrF⟩
        rcases Finset.mem_filter.1 hcF with ⟨hcB, hcgt⟩
        rcases Finset.mem_filter.1 hrF with ⟨hrB, hcrQ⟩
        have hcp := (mem_gPrimaryBall.1 hcB).1
        have hrp := (mem_gPrimaryBall.1 hrB).1
        have hc0 := isPrimary_ne_zero hcp
        have hr0 := isPrimary_ne_zero hrp
        have hd0 : primary (y.1 * y.2) ≠ 0 := isPrimary_ne_zero (isPrimary_primary (mul_ne_zero hc0 hr0))
        refine ⟨Sigma.mk (primary (y.1 * y.2)) y.1, Finset.mem_sigma.2 ⟨mem_gPrimaryBall.2 ⟨isPrimary_primary (mul_ne_zero hc0 hr0), ?_⟩,
          Finset.mem_filter.2 ⟨mem_gDivisors.2 ⟨hd0, hcp, (dvd_mul_right y.1 y.2).trans (primary_associated _).symm.dvd⟩, hcgt⟩⟩, ?_⟩
        · rw [gnorm_primary, gnorm_mul]; exact hcrQ
        · refine Sigma.ext rfl (heq_of_eq ?_)
          have hass : Associated (primary (y.1 * y.2) / y.1) y.2 := by
            rcases primary_associated (y.1 * y.2) with ⟨u, hu⟩
            have heq : primary (y.1 * y.2) / y.1 = y.2 * (u⁻¹ : ZIntˣ) := by
              have hmul : y.1 * (y.2 * (u⁻¹ : ZIntˣ)) = primary (y.1 * y.2) := by
                have h2 := congrArg (fun t => t * ((u⁻¹ : ZIntˣ) : ZInt)) hu
                simp only [mul_assoc, Units.mul_inv, mul_one] at h2
                exact h2.symm
              rw [← hmul, gDiv_mul_left hc0]
            rw [heq]; exact ⟨u, by rw [mul_assoc, Units.inv_mul, mul_one]⟩
          exact primary_unique (isPrimary_primary (ne_zero_of_associated hass hr0))
            hrp ((primary_associated _).trans hass)
      · intro x hx
        rcases Finset.mem_sigma.1 hx with ⟨hdB, hcF⟩
        have hdp := (mem_gPrimaryBall.1 hdB).1
        have hc0 := isPrimary_ne_zero (mem_gDivisors.1 (Finset.mem_filter.1 hcF).1).2.1
        have hcd := (mem_gDivisors.1 (Finset.mem_filter.1 hcF).1).2.2
        have hd_eq : primary (x.2 * primary (x.1 / x.2)) = x.1 := by
          have hass : Associated (x.2 * primary (x.1 / x.2)) x.1 := by
            have h' := (primary_associated (x.1 / x.2)).mul_left x.2
            rwa [EuclideanDomain.mul_div_cancel' hc0 hcd] at h'
          have h0 : x.2 * primary (x.1 / x.2) ≠ 0 := ne_zero_of_associated hass (isPrimary_ne_zero hdp)
          exact primary_unique (isPrimary_primary h0) hdp ((primary_associated _).trans hass)
        rw [hd_eq]
    rw [hlhs]
    refine le_of_eq ?_
    -- Swap (c, r, g, h) to (g, h, c, r)
    have hinner : ∀ c ∈ (gPrimaryBall Q).filter (fun c => 1 < gnorm c),
        ∑ r ∈ (gPrimaryBall Q).filter (fun r => gnorm c * gnorm r ≤ Q),
          (1 / (gPhi (primary (c * r)) : ℝ)) * ∑ g ∈ gDivisors r, ∑ h ∈ gDivisors r, S_prim g h c =
        ∑ g ∈ gPrimaryBall Q, ∑ h ∈ gPrimaryBall Q,
          (∑ r ∈ (gPrimaryBall Q).filter (fun r => gnorm c * gnorm r ≤ Q ∧ g ∣ r ∧ h ∣ r),
            (1 / (gPhi (primary (c * r)) : ℝ))) * S_prim g h c := by
      intro c _
      have hr_rew : ∀ r ∈ (gPrimaryBall Q).filter (fun r => gnorm c * gnorm r ≤ Q),
          (1 / (gPhi (primary (c * r)) : ℝ)) * ∑ g ∈ gDivisors r, ∑ h ∈ gDivisors r, S_prim g h c =
          ∑ g ∈ gPrimaryBall Q, ∑ h ∈ gPrimaryBall Q,
            (if g ∣ r ∧ h ∣ r then (1 / (gPhi (primary (c * r)) : ℝ)) * S_prim g h c else 0) := by
        intro r hr
        have hrB := (Finset.mem_filter.1 hr).1
        have hrp := (mem_gPrimaryBall.1 hrB).1
        have hrQ := (mem_gPrimaryBall.1 hrB).2
        have hr0 := isPrimary_ne_zero hrp
        have hdiv_eq : gDivisors r = (gPrimaryBall Q).filter (fun g => g ∣ r) := by
          ext g; simp only [mem_gDivisors, Finset.mem_filter, mem_gPrimaryBall]
          constructor
          · rintro ⟨_, hgp, hgr⟩
            exact ⟨⟨hgp, (gnorm_le_of_dvd hr0 hgr).trans hrQ⟩, hgr⟩
          · rintro ⟨⟨hgp, _⟩, hgr⟩
            exact ⟨hr0, hgp, hgr⟩
        rw [hdiv_eq, Finset.mul_sum]
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun g _ => ?_
        by_cases hgr : g ∣ r
        · rw [ite_eq_left hgr, Finset.mul_sum, Finset.sum_filter]
          refine Finset.sum_congr rfl fun h _ => ?_
          by_cases hhr : h ∣ r <;> simp [hgr, hhr]
        · rw [ite_eq_right hgr]
          exact (Finset.sum_eq_zero fun h _ => by simp [hgr]).symm
      rw [Finset.sum_congr rfl hr_rew, Finset.sum_comm]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [Finset.sum_mul]
      have hfilt : (gPrimaryBall Q).filter (fun r => gnorm c * gnorm r ≤ Q ∧ g ∣ r ∧ h ∣ r) =
          ((gPrimaryBall Q).filter (fun r => gnorm c * gnorm r ≤ Q)).filter (fun r => g ∣ r ∧ h ∣ r) := by
        ext r; simp only [Finset.mem_filter]; tauto
      rw [hfilt, Finset.sum_filter (p := fun r => g ∣ r ∧ h ∣ r)]
    rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
    refine Finset.sum_congr rfl fun g _ => Finset.sum_comm
  -- Apply sum_inv_gPhi_common_multiples to each (g, h, c)
  calc ∑ d ∈ (gPrimaryBall Q).filter (fun d => IsCoprime a d),
          ‖gBilinearCongSum X M_max K_max α β d a - gBilinearMainSum X M_max K_max α β d‖
      ≤ 4 * ∑ g ∈ gPrimaryBall Q, ∑ h ∈ gPrimaryBall Q,
          ∑ c ∈ (gPrimaryBall Q).filter (fun c => 1 < gnorm c),
            (∑ r ∈ (gPrimaryBall Q).filter (fun r => gnorm c * gnorm r ≤ Q ∧ g ∣ r ∧ h ∣ r),
              (1 / (gPhi (primary (c * r)) : ℝ))) * S_prim g h c :=
        hstep1.trans (mul_le_mul_of_nonneg_left hstep2 (by norm_num))
    _ ≤ 4 * ∑ g ∈ gPrimaryBall Q, ∑ h ∈ gPrimaryBall Q,
          ∑ c ∈ (gPrimaryBall Q).filter (fun c => 1 < gnorm c),
            ((20 * (Real.log (Q : ℝ) + 1)) ^ 2 / ((gPhi c : ℝ) * (gPhi (gPrimaryLcm g h) : ℝ))) * S_prim g h c := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun g hg => Finset.sum_le_sum fun h hh =>
          Finset.sum_le_sum fun c hc => mul_le_mul_of_nonneg_right ?_ (hS_nn g h c)) (by norm_num)
        exact sum_inv_gPhi_common_multiples hQ (mem_gPrimaryBall.1 (Finset.mem_filter.1 hc).1).1
          (mem_gPrimaryBall.1 hg).1 (mem_gPrimaryBall.1 hh).1
    _ = 4 * (20 * (Real.log (Q : ℝ) + 1)) ^ 2 *
          ∑ g ∈ gPrimaryBall Q, ∑ h ∈ gPrimaryBall Q,
            (1 / (gPhi (gPrimaryLcm g h) : ℝ)) *
              ∑ c ∈ (gPrimaryBall Q).filter (fun c => 1 < gnorm c), (1 / (gPhi c : ℝ)) * S_prim g h c := by
        rw [mul_assoc (4 : ℝ)]
        refine congrArg (4 * ·) ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun h _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ => by ring

end

end Zneg2Chen
