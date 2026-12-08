import Mathlib
import Conjectures.Goldbach.CosetLograngeAp
import Conjectures.Goldbach.GaussianChenRepresentation.GaussianArithmetic
import Conjectures.Goldbach.GaussianChenRepresentation.GaussianCharacters
import Conjectures.Goldbach.GaussianChenRepresentation.GaussianLargeSieve
import Conjectures.Goldbach.GaussianChenRepresentation.GaussianPNT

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

namespace GaussianChen

open scoped BigOperators
open Finset Complex Real Classical

noncomputable section

private lemma card_gPrimaryBall_le_20 (X : ℕ) :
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

private lemma ne_zero_of_associated {a b : GaussianInt} (h : Associated a b) (hb : b ≠ 0) : a ≠ 0 :=
  fun ha => hb ((associated_zero_iff_eq_zero _).1 (ha ▸ h.symm))

private lemma gDiv_mul_left {a b : GaussianInt} (ha : a ≠ 0) : (a * b) / a = b :=
  mul_left_cancel₀ ha (EuclideanDomain.mul_div_cancel' ha (dvd_mul_right a b))

private lemma sum_biUnion_le_sum {α β : Type*} [DecidableEq β] {s : Finset α} {t : α → Finset β} {f : β → ℝ}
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
          conv_lhs => rw [← hu, mul_comm (d * primary (a / d)) (u : GaussianInt), gTau_unit_mul u.isUnit]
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
      let f : GaussianInt → ℝ := fun z => ((gTau z : ℝ) ^ k) / (gnorm z : ℝ)
      have hf_nn : ∀ z, 0 ≤ f z := fun z => by dsimp only [f]; positivity
      rw [Finset.sum_mul_sum, ← Finset.sum_product']
      rw [Finset.sum_sigma']
      change ∑ x ∈ (gPrimaryBall X).sigma gDivisors, f x.2 * f (primary (x.1 / x.2)) ≤
        ∑ p ∈ (gPrimaryBall X) ×ˢ (gPrimaryBall X), f p.1 * f p.2
      refine sum_le_sum_of_injOn_nonneg (f := fun p : GaussianInt × GaussianInt => f p.1 * f p.2)
        (fun x : (_ : GaussianInt) × GaussianInt => (x.2, primary (x.1 / x.2))) ?_ ?_ ?_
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
  have hcard_ball : ∀ N : ℕ, 4 * ((gPrimaryBall N).card : ℝ) = ((gBall N).card : ℝ) - 1 := by
    intro N
    have h1 : ((gBallPos N).card : ℝ) = 4 * ((gPrimaryBall N).card : ℝ) := by
      have hsum := sum_gBallPos_eq_sum_units_primary N (fun _ => (1 : ℝ))
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one, card_gUnits] at hsum
      push_cast at hsum
      linarith only [hsum]
    have h0_mem : (0 : GaussianInt) ∈ gBall N := by
      simp [mem_gBall, gnorm_zero]
    have hpos_eq : gBallPos N = (gBall N).erase 0 := by
      ext z; simp only [mem_gBallPos, Finset.mem_erase, mem_gBall]
    rw [hpos_eq, Finset.card_erase_of_mem h0_mem] at h1
    have hge1 : 1 ≤ (gBall N).card := Finset.card_pos.2 ⟨0, h0_mem⟩
    have hcast : (((gBall N).card - 1 : ℕ) : ℝ) = ((gBall N).card : ℝ) - 1 := by
      rw [Nat.cast_sub hge1, Nat.cast_one]
    linarith only [h1, hcast]
  have hdisk : ∀ N : ℕ, |((gBall N).card : ℝ) - Real.pi * (N : ℝ)| ≤ 10 * Real.sqrt (N : ℝ) + 29 := by
    intro N
    have hc := congruence_disk_card N (one_ne_zero : (1 : GaussianInt) ≠ 0) 0
    have hfilt : (gBall N).filter (fun z => (1 : GaussianInt) ∣ z - 0) = gBall N := by
      ext z; simp
    rw [hfilt, gnorm_one, Nat.cast_one, div_one, div_one] at hc
    exact hc
  have hX_disk := abs_le.1 (hdisk X)
  have hY_disk := abs_le.1 (hdisk Y)
  have hcard_sdiff : (((gPrimaryBall X \ gPrimaryBall Y).card : ℕ) : ℝ) =
      ((gPrimaryBall X).card : ℝ) - ((gPrimaryBall Y).card : ℝ) := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.2 hPsub, Nat.cast_sub (Finset.card_le_card hPsub)]
  have hdiff4 : 4 * (((gPrimaryBall X).card : ℝ) - ((gPrimaryBall Y).card : ℝ)) =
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
  have hpi_le : Real.pi ≤ 4 := by linarith only [Real.pi_lt_four]
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hcard_le : (((gPrimaryBall X).filter (fun z => (X : ℝ) / (1 + Δ) < (gnorm z : ℝ))).card : ℝ) ≤
      ((gPrimaryBall X).card : ℝ) - ((gPrimaryBall Y).card : ℝ) := by
    rw [← hcard_sdiff]
    exact_mod_cast Finset.card_le_card hsub
  have h1 : 4 * (((gPrimaryBall X).card : ℝ) - ((gPrimaryBall Y).card : ℝ)) ≤
      Real.pi * ((X : ℝ) - (Y : ℝ)) + 20 * Real.sqrt (X : ℝ) + 58 := by
    linarith only [hdiff4, hX_disk.2, hY_disk.1, hsqrtY]
  have h2 : Real.pi * ((X : ℝ) - (Y : ℝ)) ≤ 4 * (Δ * (X : ℝ) + 1) := by
    have hnn : 0 ≤ Δ * (X : ℝ) + 1 := by positivity
    calc Real.pi * ((X : ℝ) - (Y : ℝ)) ≤ Real.pi * (Δ * (X : ℝ) + 1) :=
          mul_le_mul_of_nonneg_left hXY_diff hpi_pos.le
      _ ≤ 4 * (Δ * (X : ℝ) + 1) := mul_le_mul_of_nonneg_right hpi_le hnn
  have hsqrt_nn : 0 ≤ Real.sqrt (X : ℝ) := Real.sqrt_nonneg _
  have hΔX_nn : 0 ≤ Δ * (X : ℝ) := by positivity
  linarith only [hcard_le, h1, h2, hsqrt_nn, hΔX_nn]

/-- Möbius coprimality indicator on `ℤ[i]`. -/
lemma gMu_coprime_indicator {m r : GaussianInt} (hm : m ≠ 0) (hr : r ≠ 0) :
    (if IsCoprime m r then (1 : ℂ) else 0) =
      ∑ g ∈ gDivisors r, if g ∣ m then (gMu g : ℂ) else 0 := by
  let S : Finset GaussianInt := (gDivisors r).filter (fun g => g ∣ m)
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
      refine ⟨EuclideanDomain.gcdA m r * (u⁻¹ : GaussianIntˣ),
        EuclideanDomain.gcdB m r * (u⁻¹ : GaussianIntˣ), ?_⟩
      calc EuclideanDomain.gcdA m r * ↑u⁻¹ * m + EuclideanDomain.gcdB m r * ↑u⁻¹ * r
          = (m * EuclideanDomain.gcdA m r + r * EuclideanDomain.gcdB m r) * ↑u⁻¹ := by ring
        _ = EuclideanDomain.gcd m r * ↑u⁻¹ := by rw [← hbez]
        _ = (u : GaussianInt) * ↑u⁻¹ := by rw [← hu]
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
def gPrimaryLcm (g h : GaussianInt) : GaussianInt :=
  primary (∏ p ∈ gPrimeFactors g ∪ gPrimeFactors h, p ^ max (gVal g p) (gVal h p))

private lemma gPrimaryLcm_ne_zero {g h : GaussianInt} (_hg : g ≠ 0) (_hh : h ≠ 0) :
    gPrimaryLcm g h ≠ 0 := by
  unfold gPrimaryLcm
  have hprod0 : ∏ p ∈ gPrimeFactors g ∪ gPrimeFactors h, p ^ max (gVal g p) (gVal h p) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.2 fun p hp => pow_ne_zero _ ?_
    rcases Finset.mem_union.1 hp with hpg | hph
    · exact (mem_gPrimeFactors.1 hpg).2.1.2.ne_zero
    · exact (mem_gPrimeFactors.1 hph).2.1.2.ne_zero
  exact isPrimary_ne_zero (isPrimary_primary hprod0)

private lemma gPrimaryLcm_isPrimary {g h : GaussianInt} (_hg : g ≠ 0) (_hh : h ≠ 0) :
    IsPrimary (gPrimaryLcm g h) := by
  unfold gPrimaryLcm
  refine isPrimary_primary (Finset.prod_ne_zero_iff.2 fun p hp => pow_ne_zero _ ?_)
  rcases Finset.mem_union.1 hp with hpg | hph
  · exact (mem_gPrimeFactors.1 hpg).2.1.2.ne_zero
  · exact (mem_gPrimeFactors.1 hph).2.1.2.ne_zero

private lemma dvd_gPrimaryLcm_left {g h : GaussianInt} (hg : g ≠ 0) : g ∣ gPrimaryLcm g h := by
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

private lemma dvd_gPrimaryLcm_right {g h : GaussianInt} (hh : h ≠ 0) : h ∣ gPrimaryLcm g h := by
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

private lemma gPrimaryLcm_dvd {g h r : GaussianInt} (hg : g ≠ 0) (hh : h ≠ 0) (hr : r ≠ 0)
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
lemma gPhi_le_of_dvd {a b : GaussianInt} (hb : b ≠ 0) (hab : a ∣ b) : gPhi a ≤ gPhi b := by
  rcases hab with ⟨q, rfl⟩
  have ha0 : a ≠ 0 := left_ne_zero_of_mul hb
  have hq0 : q ≠ 0 := right_ne_zero_of_mul hb
  calc gPhi a = gPhi a * 1 := (mul_one _).symm
    _ ≤ gPhi a * gPhi q := Nat.mul_le_mul_left _ (gPhi_pos hq0)
    _ ≤ gPhi (a * q) := gPhi_mul_ge ha0 hq0

/-- Sum of `1 / gPhi (c * r)` over primary `r` divisible by both `g` and `h`. -/
lemma sum_inv_gPhi_common_multiples {Q : ℕ} (hQ : 1 ≤ Q) {c g h : GaussianInt}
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
      conv_rhs => rw [gPhi_primary, ← hu, show c * (l * primary (r / l) * (u : GaussianInt)) =
        (u : GaussianInt) * (c * (l * primary (r / l))) by ring, gPhi_unit_mul u.isUnit]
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

lemma sqrt_gPhi_mul_le_gPhi_gPrimaryLcm {g h : GaussianInt} (hg : g ≠ 0) (hh : h ≠ 0) :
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
    (sM sK : Finset GaussianInt)
    (hsM : ∀ m ∈ sM, gnorm m ≤ M) (hsK : ∀ k ∈ sK, gnorm k ≤ K)
    (α β : GaussianInt → ℂ) :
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
    have hnn_term : ∀ (s : Finset GaussianInt) (b : GaussianInt → ℂ) (c : GaussianInt),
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
    (sY : Finset GaussianInt) (hsY : ∀ z ∈ sY, gnorm z ≤ Y) (b : GaussianInt → ℂ) :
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
    have hnn_term : ∀ c : GaussianInt, 0 ≤ ((gnorm c : ℝ) / (gPhi c : ℝ)) * gPrimCharSum c sY b := fun c => by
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
def gBilinearCongSum (X M_max K_max : ℕ) (α β : GaussianInt → ℂ) (d a : GaussianInt) : ℂ :=
  ∑ u ∈ gUnits, ∑ m ∈ gPrimaryBall M_max,
    ∑ k ∈ (gPrimaryBall K_max).filter (fun k => gnorm m * gnorm k ≤ X ∧ gModMk d (u * m * k) = gModMk d a),
      α m * β k

/-- Principal-character main term for `gBilinearCongSum`. -/
def gBilinearMainSum (X M_max K_max : ℕ) (α β : GaussianInt → ℂ) (d : GaussianInt) : ℂ :=
  (4 / (gPhi d : ℂ)) * ∑ m ∈ gPrimaryBall M_max,
    ∑ k ∈ (gPrimaryBall K_max).filter (fun k => gnorm m * gnorm k ≤ X ∧ IsCoprime (m * k) d),
      α m * β k

/-- Shifted bilinear character sum for a character `χ` mod `c`, after pulling out divisors `g, h`. -/
def gShiftedBilinSum (X M_max K_max : ℕ) (α β : GaussianInt → ℂ)
    (g h : GaussianInt) {c : GaussianInt} (χ : GaussianChar c) : ℂ :=
  ∑ m' ∈ gPrimaryBall (M_max / gnorm g),
    ∑ k' ∈ (gPrimaryBall (K_max / gnorm h)).filter (fun k' => gnorm g * gnorm m' * (gnorm h * gnorm k') ≤ X),
      α (primary (g * m')) * β (primary (h * k')) * gCharEval χ m' * gCharEval χ k'

/-- Character orthogonality identity for `gBilinearCongSum - gBilinearMainSum`. -/
private lemma gBilinearCongSum_sub_main {X M_max K_max : ℕ} {α β : GaussianInt → ℂ}
    {d a : GaussianInt} (hd : d ≠ 0) (ha : IsCoprime a d) :
    gBilinearCongSum X M_max K_max α β d a - gBilinearMainSum X M_max K_max α β d =
      letI : Fintype (GaussianChar d) := fintypeGaussianChar hd
      (4 / (gPhi d : ℂ)) * ∑ χ ∈ (Finset.univ : Finset (GaussianChar d)).filter (fun χ => IsEvenChar χ ∧ χ ≠ 1),
        χ⁻¹ (gModMk d a) *
          ∑ m ∈ gPrimaryBall M_max,
            ∑ k ∈ (gPrimaryBall K_max).filter (fun k => gnorm m * gnorm k ≤ X),
              α m * β k * gCharEval χ m * gCharEval χ k := by
  letI : Fintype (GMod d) := fintypeGMod hd
  letI : Fintype (GaussianChar d) := fintypeGaussianChar hd
  have hphi_ne : (gPhi d : ℂ) ≠ 0 := by exact_mod_cast (gPhi_pos hd).ne'
  have hau : IsUnit (gModMk d a) := isUnit_gModMk_iff.2 ha
  have hunit_sum : ∀ χ : GaussianChar d,
      ∑ u ∈ gUnits, gCharEval χ u = if IsEvenChar χ then 4 else 0 := by
    intro χ
    by_cases he : IsEvenChar χ
    · rw [ite_eq_left he]
      have hc : ∀ u ∈ gUnits, gCharEval χ u = 1 := fun u hu => isEvenChar_unit he ((mem_gUnits_iff u).1 hu)
      rw [Finset.sum_congr rfl hc, Finset.sum_const, card_gUnits, nsmul_eq_mul]; norm_num
    · rw [ite_eq_right he]
      have hrot : gCharEval χ gi * ∑ u ∈ gUnits, gCharEval χ u = ∑ u ∈ gUnits, gCharEval χ u := by
        rw [Finset.mul_sum]
        have hgi_u : IsUnit gi := (mem_gUnits_iff gi).1 (by simp [gUnits])
        refine Finset.sum_nbij (fun u => gi * u) ?_ ?_ ?_ ?_
        · intro u hu; exact (mem_gUnits_iff _).2 (hgi_u.mul ((mem_gUnits_iff u).1 hu))
        · intro u1 _ u2 _ h; exact mul_left_cancel₀ hgi_u.ne_zero h
        · intro v hv
          refine ⟨(-gi) * v, (mem_gUnits_iff _).2 (((mem_gUnits_iff (-gi)).1 (by simp [gUnits])).mul
            ((mem_gUnits_iff v).1 hv)), ?_⟩
          have : gi * (-gi) = 1 := by apply Zsqrtd.ext <;> simp [gi]
          dsimp only
          rw [← mul_assoc, this, one_mul]
        · intro u _; rw [gCharEval_mul]
      have hne : gCharEval χ gi ≠ 1 := he
      have h0 : (gCharEval χ gi - 1) * ∑ u ∈ gUnits, gCharEval χ u = 0 := by linear_combination hrot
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
      4 * (∑ m ∈ gPrimaryBall M_max,
            ∑ k ∈ (gPrimaryBall K_max).filter (fun k => gnorm m * gnorm k ≤ X ∧ IsCoprime (m * k) d),
              α m * β k) +
      4 * ∑ χ ∈ (Finset.univ : Finset (GaussianChar d)).filter (fun χ => IsEvenChar χ ∧ χ ≠ 1),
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
private lemma imprimitive_bilinear_sum_le {X M_max K_max : ℕ} {α β : GaussianInt → ℂ}
    {d : GaussianInt} (hd : d ≠ 0) {χ : GaussianChar d} (he : IsEvenChar χ) :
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
  have hchar_eq : ∀ z : GaussianInt, z ≠ 0 →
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
          have hcu : IsCoprime z (u : GaussianInt) :=
            ⟨0, ((u⁻¹ : GaussianIntˣ) : GaussianInt), by rw [zero_mul, zero_add, mul_comm, Units.mul_inv]⟩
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
          have heq : primary (g * m') / g = m' * (u⁻¹ : GaussianIntˣ) := by
            have hmul : g * (m' * (u⁻¹ : GaussianIntˣ)) = primary (g * m') := by
              have hu' : primary (g * m') * (u : GaussianInt) = g * m' := hu
              have h2 := congrArg (fun t => t * ((u⁻¹ : GaussianIntˣ) : GaussianInt)) hu'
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
            have heq : primary (h * k') / h = k' * (u⁻¹ : GaussianIntˣ) := by
              have hmul : h * (k' * (u⁻¹ : GaussianIntˣ)) = primary (h * k') := by
                have h2 := congrArg (fun t => t * ((u⁻¹ : GaussianIntˣ) : GaussianInt)) hu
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
  have hmu_le : ∀ z : GaussianInt, ‖(gMu z : ℂ)‖ ≤ 1 := fun z => by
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
private lemma bilinear_char_sum_reduction {X Q M_max K_max : ℕ} (hQ : 1 ≤ Q)
    (α β : GaussianInt → ℂ) (a : GaussianInt) :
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
  let S_prim (g h c : GaussianInt) : ℝ :=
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
      show ‖(4 : ℂ)‖ = 4 by norm_num, Complex.norm_natCast]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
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
      have hcast_eq : ∀ {c' : GaussianInt} (hcc : c' = c) (hdvd : c' ∣ d) (ψ : GaussianChar c'),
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
      refine Finset.sum_nbij (fun x : (_ : GaussianInt) × GaussianInt => Sigma.mk x.2 (primary (x.1 / x.2))) ?_ ?_ ?_ ?_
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
            have heq : primary (y.1 * y.2) / y.1 = y.2 * (u⁻¹ : GaussianIntˣ) := by
              have hmul : y.1 * (y.2 * (u⁻¹ : GaussianIntˣ)) = primary (y.1 * y.2) := by
                have h2 := congrArg (fun t => t * ((u⁻¹ : GaussianIntˣ) : GaussianInt)) hu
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

/-! ### Section 4: Fine-box decomposition of `gShiftedBilinSum` -/

private def gBoxM (M_max G : ℕ) (R : ℝ) (j : ℕ) : Finset GaussianInt :=
  (gPrimaryBall (M_max / G)).filter (fun m' => R ^ j ≤ (gnorm m' : ℝ) ∧ (gnorm m' : ℝ) < R ^ (j + 1))

private def gBoxK (K_max H Y : ℕ) (R : ℝ) (j : ℕ) : Finset GaussianInt :=
  gPrimaryBall (min (K_max / H) ⌊(Y : ℝ) / R ^ (j + 1)⌋₊)

private def gBoxBoundaryPairs (X M_max K_max : ℕ) (g h : GaussianInt) (R : ℝ) (J : ℕ) :
    Finset (GaussianInt × GaussianInt) :=
  let G := gnorm g
  let H := gnorm h
  let Y := X / (G * H)
  (gPrimaryBall (M_max / G) ×ˢ gPrimaryBall (K_max / H)).filter fun p =>
    gnorm p.1 * gnorm p.2 ≤ Y ∧
      ¬ ∃ j ∈ Finset.range J, p.1 ∈ gBoxM M_max G R j ∧ p.2 ∈ gBoxK K_max H Y R j

private def gBoundaryCoeff (X M_max K_max : ℕ) (α β : GaussianInt → ℂ)
    (g h : GaussianInt) (R : ℝ) (J : ℕ) (z' : GaussianInt) : ℂ :=
  ∑ p ∈ (gBoxBoundaryPairs X M_max K_max g h R J).filter (fun p => primary (p.1 * p.2) = z'),
    α (primary (g * p.1)) * β (primary (h * p.2))

private lemma gShiftedBilinSum_split {X M_max K_max : ℕ} {α β : GaussianInt → ℂ}
    {g h : GaussianInt} (hg : IsPrimary g) (hh : IsPrimary h)
    {c : GaussianInt} {χ : GaussianChar c} (he : IsEvenChar χ)
    {Δ : ℝ} (hΔ : 0 < Δ)
    (J : ℕ) (hJ : ((X / (gnorm g * gnorm h) : ℕ) : ℝ) < (1 + Δ) ^ J) :
    let G := gnorm g
    let H := gnorm h
    let Y := X / (G * H)
    let R := 1 + Δ
    gShiftedBilinSum X M_max K_max α β g h χ =
      (∑ j ∈ Finset.range J,
        (∑ m' ∈ gBoxM M_max G R j, α (primary (g * m')) * gCharEval χ m') *
        (∑ k' ∈ gBoxK K_max H Y R j, β (primary (h * k')) * gCharEval χ k')) +
      ∑ z' ∈ (gPrimaryBall Y).filter (fun z' => (Y : ℝ) / R < (gnorm z' : ℝ)),
        gBoundaryCoeff X M_max K_max α β g h R J z' * gCharEval χ z' := by
  intro G H Y R
  have hGpos : 0 < G := (gnorm_pos_iff g).2 (isPrimary_ne_zero hg)
  have hHpos : 0 < H := (gnorm_pos_iff h).2 (isPrimary_ne_zero hh)
  have hGHpos : 0 < G * H := Nat.mul_pos hGpos hHpos
  have hR1 : 1 < R := by dsimp only [R]; linarith only [hΔ]
  have hR0 : 0 < R := by linarith only [hR1]
  -- Rewrite gShiftedBilinSum over product pairs (m', k') with gnorm m' * gnorm k' ≤ Y
  have hcond_iff : ∀ m' k' : GaussianInt,
      G * gnorm m' * (H * gnorm k') ≤ X ↔ gnorm m' * gnorm k' ≤ Y := by
    intro m' k'
    rw [show G * gnorm m' * (H * gnorm k') = (gnorm m' * gnorm k') * (G * H) by ring]
    exact (Nat.le_div_iff_mul_le hGHpos).symm
  let AllPairs := (gPrimaryBall (M_max / G) ×ˢ gPrimaryBall (K_max / H)).filter
    (fun p => gnorm p.1 * gnorm p.2 ≤ Y)
  have hsh_eq : gShiftedBilinSum X M_max K_max α β g h χ =
      ∑ p ∈ AllPairs, α (primary (g * p.1)) * β (primary (h * p.2)) * gCharEval χ p.1 * gCharEval χ p.2 := by
    unfold gShiftedBilinSum
    have hcond_iff' : ∀ m' k' : GaussianInt,
        gnorm g * gnorm m' * (gnorm h * gnorm k') ≤ X ↔ gnorm m' * gnorm k' ≤ Y := hcond_iff
    simp_rw [hcond_iff']
    rw [Finset.sum_sigma']
    have hfilt : AllPairs = ((gPrimaryBall (M_max / G)).sigma
        (fun m' => (gPrimaryBall (K_max / H)).filter (fun k' => gnorm m' * gnorm k' ≤ Y))).map
          ⟨fun x => (x.1, x.2), fun x1 x2 h => by cases x1; cases x2; simp only [Prod.mk.injEq] at h; rw [h.1, h.2]⟩ := by
      ext ⟨m', k'⟩
      simp only [AllPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_map, Finset.mem_sigma]
      constructor
      · rintro ⟨⟨hm, hk⟩, hle⟩
        exact ⟨Sigma.mk m' k', ⟨hm, hk, hle⟩, rfl⟩
      · rintro ⟨⟨a, b⟩, ⟨hm, hk, hle⟩, heq⟩
        cases heq
        exact ⟨⟨hm, hk⟩, hle⟩
    rw [hfilt, Finset.sum_map]
    rfl
  -- Disjoint union of separated boxes inside AllPairs
  let SepPairs := (Finset.range J).biUnion fun j => gBoxM M_max G R j ×ˢ gBoxK K_max H Y R j
  have hdisj : Set.PairwiseDisjoint (Finset.range J : Set ℕ)
      (fun j => gBoxM M_max G R j ×ˢ gBoxK K_max H Y R j) := by
    intro j1 _ j2 _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    have hm1 := (Finset.mem_filter.1 (Finset.mem_product.1 hp1).1).2
    have hm2 := (Finset.mem_filter.1 (Finset.mem_product.1 hp2).1).2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hpow : R ^ (j1 + 1) ≤ R ^ j2 := pow_le_pow_right₀ hR1.le hlt
      linarith only [hm1.2, hm2.1, hpow]
    · have hpow : R ^ (j2 + 1) ≤ R ^ j1 := pow_le_pow_right₀ hR1.le hgt
      linarith only [hm2.2, hm1.1, hpow]
  have hSep_sub : SepPairs ⊆ AllPairs := by
    intro p hp
    rcases Finset.mem_biUnion.1 hp with ⟨j, _, hpj⟩
    rcases Finset.mem_product.1 hpj with ⟨hmj, hkj⟩
    rcases Finset.mem_filter.1 hmj with ⟨hmB, _, hm_lt⟩
    rcases mem_gPrimaryBall.1 hkj with ⟨hkp, hk_le⟩
    refine Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hmB, mem_gPrimaryBall.2 ⟨hkp, hk_le.trans (min_le_left _ _)⟩⟩, ?_⟩
    have hk_fl : (gnorm p.2 : ℝ) ≤ (Y : ℝ) / R ^ (j + 1) :=
      (by exact_mod_cast hk_le.trans (min_le_right _ _) : (gnorm p.2 : ℝ) ≤ (⌊(Y : ℝ) / R ^ (j + 1)⌋₊ : ℝ)).trans
        (Nat.floor_le (by positivity))
    have hprod_r : (gnorm p.1 : ℝ) * (gnorm p.2 : ℝ) ≤ (Y : ℝ) := by
      calc (gnorm p.1 : ℝ) * (gnorm p.2 : ℝ)
          ≤ R ^ (j + 1) * ((Y : ℝ) / R ^ (j + 1)) :=
            mul_le_mul hm_lt.le hk_fl (Nat.cast_nonneg _) (by positivity)
        _ = (Y : ℝ) := mul_div_cancel₀ _ (pow_pos hR0 _).ne'
    exact_mod_cast hprod_r
  have hBdry_eq : AllPairs \ SepPairs = gBoxBoundaryPairs X M_max K_max g h R J := by
    ext p
    simp only [Finset.mem_sdiff, AllPairs, SepPairs, gBoxBoundaryPairs, Finset.mem_filter,
      Finset.mem_biUnion, Finset.mem_product]
    constructor
    · rintro ⟨⟨hp, hle⟩, hnot⟩
      exact ⟨hp, hle, hnot⟩
    · rintro ⟨hp, hle, hnot⟩
      exact ⟨⟨hp, hle⟩, hnot⟩
  have hSep_sum : ∑ p ∈ SepPairs, α (primary (g * p.1)) * β (primary (h * p.2)) * gCharEval χ p.1 * gCharEval χ p.2 =
      ∑ j ∈ Finset.range J,
        (∑ m' ∈ gBoxM M_max G R j, α (primary (g * m')) * gCharEval χ m') *
        (∑ k' ∈ gBoxK K_max H Y R j, β (primary (h * k')) * gCharEval χ k') := by
    rw [Finset.sum_biUnion hdisj]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_product, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m' _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k' _ => by ring
  -- Every boundary pair p has primary (p.1 * p.2) ∈ Ann_{Y, Δ}
  have hBdry_maps : ∀ p ∈ gBoxBoundaryPairs X M_max K_max g h R J,
      primary (p.1 * p.2) ∈ (gPrimaryBall Y).filter (fun z' => (Y : ℝ) / R < (gnorm z' : ℝ)) := by
    intro p hp
    rcases Finset.mem_filter.1 hp with ⟨hprod, hleY, hnot⟩
    rcases Finset.mem_product.1 hprod with ⟨hmB, hkB⟩
    rcases mem_gPrimaryBall.1 hmB with ⟨hmp, _⟩
    rcases mem_gPrimaryBall.1 hkB with ⟨hkp, hkK⟩
    have hm0 := isPrimary_ne_zero hmp
    have hk0 := isPrimary_ne_zero hkp
    have hgn_m : 1 ≤ gnorm p.1 := (gnorm_pos_iff p.1).2 hm0
    have hgn_k : 1 ≤ gnorm p.2 := (gnorm_pos_iff p.2).2 hk0
    have hm_leY : gnorm p.1 ≤ Y := (Nat.le_mul_of_pos_right _ hgn_k).trans hleY
    refine Finset.mem_filter.2 ⟨mem_gPrimaryBall.2 ⟨isPrimary_primary (mul_ne_zero hm0 hk0), ?_⟩, ?_⟩
    · rw [gnorm_primary, gnorm_mul]; exact hleY
    · rw [gnorm_primary, gnorm_mul, Nat.cast_mul]
      -- Find unique j < J with R^j ≤ gnorm p.1 < R^(j+1)
      have hex_j : ∃ j ∈ Finset.range J, R ^ j ≤ (gnorm p.1 : ℝ) ∧ (gnorm p.1 : ℝ) < R ^ (j + 1) := by
        have hlt_J : (gnorm p.1 : ℝ) < R ^ J := lt_of_le_of_lt (by exact_mod_cast hm_leY) hJ
        have hS_ne : ((Finset.range J).filter (fun j => (gnorm p.1 : ℝ) < R ^ (j + 1))).Nonempty := by
          have hJpos : 0 < J := by
            by_contra h0; push Not at h0
            have hJ0 : J = 0 := Nat.eq_zero_of_le_zero h0
            rw [hJ0, pow_zero] at hlt_J
            have : (1 : ℝ) ≤ (gnorm p.1 : ℝ) := by exact_mod_cast hgn_m
            linarith only [hlt_J, this]
          refine ⟨J - 1, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), ?_⟩⟩
          rwa [Nat.sub_add_cancel hJpos]
        let j0 := ((Finset.range J).filter (fun j => (gnorm p.1 : ℝ) < R ^ (j + 1))).min' hS_ne
        have hj0_mem := Finset.min'_mem _ hS_ne
        refine ⟨j0, (Finset.mem_filter.1 hj0_mem).1, ?_, (Finset.mem_filter.1 hj0_mem).2⟩
        by_cases hj0 : j0 = 0
        · rw [hj0, pow_zero]; exact_mod_cast hgn_m
        · by_contra hlt
          push Not at hlt
          have hprev : j0 - 1 ∈ (Finset.range J).filter (fun j => (gnorm p.1 : ℝ) < R ^ (j + 1)) := by
            refine Finset.mem_filter.2 ⟨Finset.mem_range.2 (by
              have := Finset.mem_range.1 (Finset.mem_filter.1 hj0_mem).1; omega), ?_⟩
            rwa [Nat.sub_add_cancel (Nat.pos_of_ne_zero hj0)]
          have := Finset.min'_le _ _ hprev
          omega
      rcases hex_j with ⟨j, hjR, hm_ge, hm_lt⟩
      have hm_box : p.1 ∈ gBoxM M_max G R j := Finset.mem_filter.2 ⟨hmB, hm_ge, hm_lt⟩
      have hk_not : p.2 ∉ gBoxK K_max H Y R j := fun h => hnot ⟨j, hjR, hm_box, h⟩
      have hk_gt_fl : ⌊(Y : ℝ) / R ^ (j + 1)⌋₊ < gnorm p.2 := by
        by_contra hle; push Not at hle
        exact hk_not (mem_gPrimaryBall.2 ⟨hkp, le_min hkK hle⟩)
      have hk_gt : (Y : ℝ) / R ^ (j + 1) < (gnorm p.2 : ℝ) := by
        have := Nat.lt_floor_add_one ((Y : ℝ) / R ^ (j + 1))
        have h1 : (⌊(Y : ℝ) / R ^ (j + 1)⌋₊ : ℝ) + 1 ≤ (gnorm p.2 : ℝ) := by exact_mod_cast hk_gt_fl
        linarith only [this, h1]
      calc (Y : ℝ) / R = R ^ j * ((Y : ℝ) / R ^ (j + 1)) := by
            rw [pow_succ]; field_simp [hR0.ne', (pow_pos hR0 j).ne']
        _ < (gnorm p.1 : ℝ) * (gnorm p.2 : ℝ) :=
            mul_lt_mul' hm_ge hk_gt (by positivity) (lt_of_lt_of_le (pow_pos hR0 j) hm_ge)
  have hBdry_sum : ∑ p ∈ gBoxBoundaryPairs X M_max K_max g h R J,
        α (primary (g * p.1)) * β (primary (h * p.2)) * gCharEval χ p.1 * gCharEval χ p.2 =
      ∑ z' ∈ (gPrimaryBall Y).filter (fun z' => (Y : ℝ) / R < (gnorm z' : ℝ)),
        gBoundaryCoeff X M_max K_max α β g h R J z' * gCharEval χ z' := by
    rw [← Finset.sum_fiberwise_of_maps_to hBdry_maps]
    refine Finset.sum_congr rfl fun z' _ => ?_
    unfold gBoundaryCoeff
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hz' : primary (p.1 * p.2) = z' := (Finset.mem_filter.1 hp).2
    rw [← hz', isEvenChar_primary he, gCharEval_mul]; ring
  rw [hsh_eq, ← Finset.sum_sdiff hSep_sub, hBdry_eq, hSep_sum, hBdry_sum, add_comm]

private lemma norm_gBoundaryCoeff_le {X M_max K_max : ℕ} {α β : GaussianInt → ℂ}
    {C_α C_β : ℝ} (hCα : 0 ≤ C_α) (hCβ : 0 ≤ C_β)
    (hα : ∀ m ∈ gPrimaryBall M_max, ‖α m‖ ≤ C_α * (gTau m : ℝ))
    (hβ : ∀ k ∈ gPrimaryBall K_max, ‖β k‖ ≤ C_β * (Real.log (X : ℝ) + 1))
    {g h : GaussianInt} (hg : IsPrimary g) (hh : IsPrimary h) (R : ℝ) (J : ℕ)
    {z' : GaussianInt} (hz' : IsPrimary z') :
    ‖gBoundaryCoeff X M_max K_max α β g h R J z'‖ ≤
      C_α * C_β * (Real.log (X : ℝ) + 1) * (gTau g : ℝ) * (gTau z' : ℝ) ^ 2 := by
  unfold gBoundaryCoeff
  have hg0 := isPrimary_ne_zero hg
  have hh0 := isPrimary_ne_zero hh
  have hz'0 := isPrimary_ne_zero hz'
  let S := (gBoxBoundaryPairs X M_max K_max g h R J).filter (fun p => primary (p.1 * p.2) = z')
  have hcard : (S.card : ℝ) ≤ (gTau z' : ℝ) := by
    have hinj : S.card ≤ (gDivisors z').card := by
      refine Finset.card_le_card_of_injOn Prod.fst ?_ ?_
      · intro p hp
        rcases Finset.mem_filter.1 hp with ⟨hpB, hpz⟩
        rcases Finset.mem_product.1 (Finset.mem_filter.1 hpB).1 with ⟨hmB, _⟩
        refine mem_gDivisors.2 ⟨hz'0, (mem_gPrimaryBall.1 hmB).1, ?_⟩
        rw [← hpz]
        exact (dvd_mul_right p.1 p.2).trans (primary_associated _).symm.dvd
      · intro p1 hp1 p2 hp2 hfst
        rcases Finset.mem_filter.1 hp1 with ⟨hp1B, hp1z⟩
        rcases Finset.mem_filter.1 hp2 with ⟨hp2B, hp2z⟩
        have hm1p := (mem_gPrimaryBall.1 (Finset.mem_product.1 (Finset.mem_filter.1 hp1B).1).1).1
        have hk1p := (mem_gPrimaryBall.1 (Finset.mem_product.1 (Finset.mem_filter.1 hp1B).1).2).1
        have hk2p := (mem_gPrimaryBall.1 (Finset.mem_product.1 (Finset.mem_filter.1 hp2B).1).2).1
        have hass : Associated (p1.1 * p1.2) (p1.1 * p2.2) := by
          have h1 := primary_associated (p1.1 * p1.2)
          have h2 := primary_associated (p2.1 * p2.2)
          rw [hp1z] at h1; rw [hp2z] at h2; rw [← hfst] at h2
          exact h1.symm.trans h2
        have h2 : p1.2 = p2.2 := primary_unique hk1p hk2p (by
          rcases hass with ⟨u, hu⟩
          exact ⟨u, mul_left_cancel₀ (isPrimary_ne_zero hm1p) (by linear_combination hu)⟩)
        exact Prod.ext hfst h2
    exact_mod_cast hinj
  have hterm : ∀ p ∈ S, ‖α (primary (g * p.1)) * β (primary (h * p.2))‖ ≤
      C_α * C_β * (Real.log (X : ℝ) + 1) * (gTau g : ℝ) * (gTau z' : ℝ) := by
    intro p hp
    rcases Finset.mem_filter.1 hp with ⟨hpB, hpz⟩
    rcases Finset.mem_product.1 (Finset.mem_filter.1 hpB).1 with ⟨hmB, hkB⟩
    rcases mem_gPrimaryBall.1 hmB with ⟨hmp, hmM⟩
    rcases mem_gPrimaryBall.1 hkB with ⟨hkp, hkK⟩
    have hm0 := isPrimary_ne_zero hmp
    have hk0 := isPrimary_ne_zero hkp
    have hgm_mem : primary (g * p.1) ∈ gPrimaryBall M_max := by
      refine mem_gPrimaryBall.2 ⟨isPrimary_primary (mul_ne_zero hg0 hm0), ?_⟩
      rw [gnorm_primary, gnorm_mul]
      exact (Nat.mul_le_mul_left _ hmM).trans (Nat.mul_div_le M_max (gnorm g))
    have hhk_mem : primary (h * p.2) ∈ gPrimaryBall K_max := by
      refine mem_gPrimaryBall.2 ⟨isPrimary_primary (mul_ne_zero hh0 hk0), ?_⟩
      rw [gnorm_primary, gnorm_mul]
      exact (Nat.mul_le_mul_left _ hkK).trans (Nat.mul_div_le K_max (gnorm h))
    have htau_gm : (gTau (primary (g * p.1)) : ℝ) ≤ (gTau g : ℝ) * (gTau z' : ℝ) := by
      have h1 : gTau (primary (g * p.1)) ≤ gTau g * gTau p.1 := by
        rw [gTau_primary]; exact gTau_mul_le hg0 hm0
      have h2 : gTau p.1 ≤ gTau z' := by
        have hdvd : p.1 ∣ z' := by
          rw [← hpz]; exact (dvd_mul_right p.1 p.2).trans (primary_associated _).symm.dvd
        exact Finset.card_le_card fun e he => by
          rcases mem_gDivisors.1 he with ⟨_, hep, hed⟩
          exact mem_gDivisors.2 ⟨hz'0, hep, hed.trans hdvd⟩
      exact_mod_cast h1.trans (Nat.mul_le_mul_left _ h2)
    rw [norm_mul]
    have h1 := (hα _ hgm_mem).trans (mul_le_mul_of_nonneg_left htau_gm hCα)
    have h2 := hβ _ hhk_mem
    have hlog_nn : 0 ≤ C_β * (Real.log (X : ℝ) + 1) := by
      exact le_trans (norm_nonneg _) h2
    calc ‖α (primary (g * p.1))‖ * ‖β (primary (h * p.2))‖
        ≤ (C_α * ((gTau g : ℝ) * (gTau z' : ℝ))) * (C_β * (Real.log (X : ℝ) + 1)) :=
          mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      _ = C_α * C_β * (Real.log (X : ℝ) + 1) * (gTau g : ℝ) * (gTau z' : ℝ) := by ring
  calc ‖∑ p ∈ S, α (primary (g * p.1)) * β (primary (h * p.2))‖
      ≤ ∑ p ∈ S, ‖α (primary (g * p.1)) * β (primary (h * p.2))‖ := norm_sum_le _ _
    _ ≤ ∑ _p ∈ S, (C_α * C_β * (Real.log (X : ℝ) + 1) * (gTau g : ℝ) * (gTau z' : ℝ)) :=
        Finset.sum_le_sum hterm
    _ = (S.card : ℝ) * (C_α * C_β * (Real.log (X : ℝ) + 1) * (gTau g : ℝ) * (gTau z' : ℝ)) := by simp
    _ ≤ (gTau z' : ℝ) * (C_α * C_β * (Real.log (X : ℝ) + 1) * (gTau g : ℝ) * (gTau z' : ℝ)) := by
        refine mul_le_mul_of_nonneg_right hcard ?_
        have hnn : 0 ≤ Real.log (X : ℝ) + 1 := by
          by_cases hX0 : X = 0
          · subst hX0; simp
          · have : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hX0
            linarith only [Real.log_nonneg this]
        positivity
    _ = C_α * C_β * (Real.log (X : ℝ) + 1) * (gTau g : ℝ) * (gTau z' : ℝ) ^ 2 := by ring

/-! ### Section 5: Dyadic decomposition helper & the three bounds -/

/-- Cover `{c ∈ gPrimaryBall Q | L_lo < gnorm c}` by dyadic blocks `2^r < gnorm c ≤ 2^(r+1)`. -/
private lemma sum_over_dyadic_blocks {Q L_lo : ℕ} (_hQ : 1 ≤ Q) (hlo : 1 ≤ L_lo) (f : GaussianInt → ℝ)
    (hf : ∀ c, 0 ≤ f c) :
    ∑ c ∈ (gPrimaryBall Q).filter (fun c => L_lo < gnorm c), f c ≤
      ∑ r ∈ (Finset.range (Nat.log 2 Q + 1)).filter (fun r => L_lo < 2 * 2 ^ r),
        ∑ c ∈ (gPrimaryBall (2 * 2 ^ r)).filter (fun c => 2 ^ r < gnorm c), f c := by
  have hsub : (gPrimaryBall Q).filter (fun c => L_lo < gnorm c) ⊆
      ((Finset.range (Nat.log 2 Q + 1)).filter (fun r => L_lo < 2 * 2 ^ r)).biUnion
        (fun r => (gPrimaryBall (2 * 2 ^ r)).filter (fun c => 2 ^ r < gnorm c)) := by
    intro c hc
    rcases Finset.mem_filter.1 hc with ⟨hcB, hc_gt⟩
    rcases mem_gPrimaryBall.1 hcB with ⟨hcp, hcQ⟩
    have hc_ge2 : 2 ≤ gnorm c := by omega
    obtain ⟨r, hr_def⟩ : ∃ r, r = Nat.log 2 (gnorm c - 1) := ⟨_, rfl⟩
    have hr_le : r ≤ Nat.log 2 Q := hr_def ▸ Nat.log_mono_right (by omega)
    have h2r_le : 2 ^ r ≤ gnorm c - 1 := hr_def ▸ Nat.pow_log_le_self 2 (by omega)
    have hlt_2r1 : gnorm c - 1 < 2 ^ (r + 1) := hr_def ▸ Nat.lt_pow_succ_log_self (by norm_num) (gnorm c - 1)
    have h2r1 : 2 ^ (r + 1) = 2 * 2 ^ r := by rw [pow_succ, mul_comm]
    have hlt_mul : gnorm c ≤ 2 * 2 ^ r := by omega
    have hgt_pow : 2 ^ r < gnorm c := by omega
    refine Finset.mem_biUnion.2 ⟨r, Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le hr_le), by omega⟩,
      Finset.mem_filter.2 ⟨mem_gPrimaryBall.2 ⟨hcp, hlt_mul⟩, hgt_pow⟩⟩
  calc ∑ c ∈ (gPrimaryBall Q).filter (fun c => L_lo < gnorm c), f c
      ≤ ∑ c ∈ ((Finset.range (Nat.log 2 Q + 1)).filter (fun r => L_lo < 2 * 2 ^ r)).biUnion
          (fun r => (gPrimaryBall (2 * 2 ^ r)).filter (fun c => 2 ^ r < gnorm c)), f c :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun c _ _ => hf c
    _ ≤ ∑ r ∈ (Finset.range (Nat.log 2 Q + 1)).filter (fun r => L_lo < 2 * 2 ^ r),
          ∑ c ∈ (gPrimaryBall (2 * 2 ^ r)).filter (fun c => 2 ^ r < gnorm c), f c :=
        sum_biUnion_le_sum hf

/-- Helper: `1 / √(gPhi g) ≤ gTau g / √(gnorm g)` for nonzero `g`. -/
private lemma inv_sqrt_gPhi_le {g : GaussianInt} (hg : g ≠ 0) :
    (1 : ℝ) / Real.sqrt (gPhi g : ℝ) ≤ (gTau g : ℝ) / Real.sqrt (gnorm g : ℝ) := by
  have h1 := gnorm_div_gPhi_le_gTau hg
  have hgn_pos : (0 : ℝ) < (gnorm g : ℝ) := by exact_mod_cast (gnorm_pos_iff g).2 hg
  have hphi_pos : (0 : ℝ) < (gPhi g : ℝ) := by exact_mod_cast gPhi_pos hg
  have htau_ge1 : (1 : ℝ) ≤ (gTau g : ℝ) := by
    have : 1 ∈ gDivisors g := mem_gDivisors.2 ⟨hg, isPrimary_one, one_dvd g⟩
    exact_mod_cast Finset.card_pos.2 ⟨1, this⟩
  have hsq : ((1 : ℝ) / Real.sqrt (gPhi g : ℝ)) ^ 2 ≤ ((gTau g : ℝ) / Real.sqrt (gnorm g : ℝ)) ^ 2 := by
    rw [div_pow, div_pow, one_pow, Real.sq_sqrt hphi_pos.le, Real.sq_sqrt hgn_pos.le]
    rw [div_le_div_iff₀ hphi_pos hgn_pos, one_mul]
    have hmul := (div_le_iff₀ hphi_pos).1 h1
    have htau_sq : (gTau g : ℝ) ≤ (gTau g : ℝ) ^ 2 := by nlinarith only [htau_ge1]
    nlinarith only [hmul, htau_sq, hphi_pos]
  exact le_of_sq_le_sq hsq (by positivity)

/-- Helper: `∑ g ∈ gPrimaryBall Q, (gTau g)^k / (gnorm g)^(1 - α) ≤ Q^α * (20 (log Q + 1))^(2^k)`. -/
private lemma sum_gTau_pow_div_gnorm_rpow_le (k : ℕ) {Q : ℕ} (hQ : 1 ≤ Q) {α : ℝ} (hα : 0 ≤ α) :
    ∑ g ∈ gPrimaryBall Q, ((gTau g : ℝ) ^ k) / (gnorm g : ℝ) ^ (1 - α) ≤
      (Q : ℝ) ^ α * (20 * (Real.log (Q : ℝ) + 1)) ^ (2 ^ k) := by
  calc ∑ g ∈ gPrimaryBall Q, ((gTau g : ℝ) ^ k) / (gnorm g : ℝ) ^ (1 - α)
      ≤ ∑ g ∈ gPrimaryBall Q, (Q : ℝ) ^ α * (((gTau g : ℝ) ^ k) / (gnorm g : ℝ)) := by
        refine Finset.sum_le_sum fun g hg => ?_
        rcases mem_gPrimaryBall.1 hg with ⟨hgp, hgQ⟩
        have hgn_pos : (0 : ℝ) < (gnorm g : ℝ) := by exact_mod_cast (gnorm_pos_iff g).2 (isPrimary_ne_zero hgp)
        have hgQ_r : (gnorm g : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hgQ
        have hpow : (gnorm g : ℝ) ^ α ≤ (Q : ℝ) ^ α := Real.rpow_le_rpow hgn_pos.le hgQ_r hα
        have heq : (gnorm g : ℝ) ^ (1 - α) = (gnorm g : ℝ) / (gnorm g : ℝ) ^ α := by
          rw [Real.rpow_sub hgn_pos, Real.rpow_one]
        rw [heq, div_div_eq_mul_div, mul_comm ((gTau g : ℝ) ^ k), mul_div_assoc]
        exact mul_le_mul_of_nonneg_right hpow (by positivity)
    _ = (Q : ℝ) ^ α * ∑ g ∈ gPrimaryBall Q, ((gTau g : ℝ) ^ k) / (gnorm g : ℝ) := by
        rw [← Finset.mul_sum]
    _ ≤ (Q : ℝ) ^ α * (20 * (Real.log (Q : ℝ) + 1)) ^ (2 ^ k) :=
        mul_le_mul_of_nonneg_left (sum_gTau_pow_div_gnorm_le k hQ) (by positivity)

/-- Per-`(g, h)` bound for the boundary-strip contribution in Piece 1. -/
private lemma boundary_strip_per_gh {X Q M_max K_max : ℕ} (hX : 2 ≤ X) (hQ : 1 ≤ Q) (hQX : Q ≤ X)
    {C_α C_β Δ : ℝ} (hCα : 1 ≤ C_α) (hCβ : 1 ≤ C_β) (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 1)
    {α β : GaussianInt → ℂ}
    (hα : ∀ m ∈ gPrimaryBall M_max, ‖α m‖ ≤ C_α * (gTau m : ℝ))
    (hβ : ∀ k ∈ gPrimaryBall K_max, ‖β k‖ ≤ C_β * (Real.log (X : ℝ) + 1))
    (J : ℕ) {g h : GaussianInt} (hg : g ∈ gPrimaryBall Q) (hh : h ∈ gPrimaryBall Q) :
    let R := 1 + Δ
    let L := Real.log (X : ℝ) + 1
    (1 / (gPhi (gPrimaryLcm g h) : ℝ)) *
      ∑ c ∈ (gPrimaryBall Q).filter (fun c => 1 < gnorm c),
        (1 / (gPhi c : ℝ)) *
          (if hc : c = 0 then 0 else
            letI : Fintype (GaussianChar c) := fintypeGaussianChar hc
            ∑ χ ∈ (Finset.univ : Finset (GaussianChar c)).filter
                (fun χ => gIsPrimitive χ ∧ IsEvenChar χ ∧ χ ≠ 1),
              ‖∑ z' ∈ (gPrimaryBall (X / (gnorm g * gnorm h))).filter
                  (fun z' => ((X / (gnorm g * gnorm h) : ℕ) : ℝ) / R < (gnorm z' : ℝ)),
                gBoundaryCoeff X M_max K_max α β g h R J z' * gCharEval χ z'‖) ≤
    (40000 * C_α * C_β * (20 * L) ^ 66) *
      (((gTau g : ℝ) ^ 2 / (gnorm g : ℝ)) * ((gTau h : ℝ) / (gnorm h : ℝ)) *
          (Δ ^ (1 / 4 : ℝ) * (X : ℝ) + (Q : ℝ) * Real.sqrt (X : ℝ) * Δ ^ (1 / 4 : ℝ) +
            (X : ℝ) ^ (7 / 8 : ℝ) + (X : ℝ) ^ (3 / 4 : ℝ)) +
       ((gTau g : ℝ) ^ 2 / (gnorm g : ℝ) ^ (1 - (1 / 8 : ℝ))) *
          ((gTau h : ℝ) / (gnorm h : ℝ) ^ (1 - (1 / 8 : ℝ))) * ((Q : ℝ) * (X : ℝ) ^ (3 / 8 : ℝ)) +
       ((gTau g : ℝ) ^ 2 / (gnorm g : ℝ) ^ (1 - (1 / 4 : ℝ))) *
          ((gTau h : ℝ) / (gnorm h : ℝ) ^ (1 - (1 / 4 : ℝ))) * ((Q : ℝ) * (X : ℝ) ^ (1 / 4 : ℝ))) := by
  intro R L
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have hQpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
  have hCα0 : 0 < C_α := by linarith only [hCα]
  have hCβ0 : 0 < C_β := by linarith only [hCβ]
  have hL1 : (1 : ℝ) ≤ L := by dsimp only [L]; linarith only [Real.log_nonneg hX1]
  have h20L1 : (1 : ℝ) ≤ 20 * L := by linarith only [hL1]
  have h20L0 : 0 < 20 * L := by linarith only [h20L1]
  have hlogQ_le : Real.log (Q : ℝ) + 1 ≤ L := by
    dsimp only [L]; linarith only [Real.log_le_log hQpos (by exact_mod_cast hQX : (Q : ℝ) ≤ (X : ℝ))]
  have hdyad_cnt : (((Finset.range (Nat.log 2 Q + 1)).filter (fun r => 1 < 2 * 2 ^ r)).card : ℝ) ≤ 2 * L := by
    have h1 : ((Finset.range (Nat.log 2 Q + 1)).filter (fun r => 1 < 2 * 2 ^ r)).card ≤ Nat.log 2 Q + 1 :=
      (Finset.card_filter_le _ _).trans (by simp)
    have h2 : (Nat.log 2 Q : ℝ) ≤ Real.log (Q : ℝ) / Real.log 2 := by
      have hpow : (2 : ℝ) ^ Nat.log 2 Q ≤ (Q : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 (by omega : Q ≠ 0)
      have hl := Real.log_le_log (by positivity) hpow
      rw [Real.log_pow] at hl
      exact (le_div_iff₀ (Real.log_pos (by norm_num))).2 hl
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have h2' : Real.exp (1 / 2 : ℝ) ≤ 2 := by
        have h := Real.exp_one_lt_d9
        have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
        nlinarith only [h, hsq, Real.exp_pos (1 / 2 : ℝ)]
      have hl := Real.log_le_log (Real.exp_pos _) h2'
      rwa [Real.log_exp] at hl
    have hdiv : Real.log (Q : ℝ) / Real.log 2 ≤ 2 * Real.log (Q : ℝ) := by
      have hlogQ_nn : 0 ≤ Real.log (Q : ℝ) := Real.log_nonneg (by exact_mod_cast hQ)
      rw [div_le_iff₀ (by linarith only [hlog2])]
      nlinarith only [hlog2, hlogQ_nn]
    have hcast : (((Finset.range (Nat.log 2 Q + 1)).filter (fun r => 1 < 2 * 2 ^ r)).card : ℝ) ≤
        (Nat.log 2 Q : ℝ) + 1 := by exact_mod_cast h1
    linarith only [hcast, h2, hdiv, hlogQ_le, hL1]
  · have hgp := (mem_gPrimaryBall.1 hg).1
    have hhp := (mem_gPrimaryBall.1 hh).1
    have hg0 := isPrimary_ne_zero hgp
    have hh0 := isPrimary_ne_zero hhp
    let G := gnorm g
    let H := gnorm h
    let Y := X / (G * H)
    let Ann := (gPrimaryBall Y).filter (fun z' => (Y : ℝ) / R < (gnorm z' : ℝ))
    let b : GaussianInt → ℂ := gBoundaryCoeff X M_max K_max α β g h R J
    by_cases hY0 : Y = 0
    · have hemp : Ann = ∅ := by
        ext z'; simp only [Ann, hY0, Finset.mem_filter, mem_gPrimaryBall, notMem_empty, iff_false]
        intro ⟨⟨hzp, hz0⟩, _⟩; have := (gnorm_pos_iff z').2 (isPrimary_ne_zero hzp); omega
      have hzero : ∑ c ∈ (gPrimaryBall Q).filter (fun c => 1 < gnorm c),
          (1 / (gPhi c : ℝ)) *
            (if hc : c = 0 then 0 else
              letI : Fintype (GaussianChar c) := fintypeGaussianChar hc
              ∑ χ ∈ (Finset.univ : Finset (GaussianChar c)).filter
                  (fun χ => gIsPrimitive χ ∧ IsEvenChar χ ∧ χ ≠ 1),
                ‖∑ z' ∈ Ann, b z' * gCharEval χ z'‖) = 0 := by
        refine Finset.sum_eq_zero fun c _ => ?_
        split_ifs with hc
        · simp
        · rw [hemp]; simp
      rw [hzero, mul_zero]
      positivity
    · have hY1 : 1 ≤ Y := Nat.pos_of_ne_zero hY0
      have hYpos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast hY1
      have hGpos : (0 : ℝ) < (G : ℝ) := by exact_mod_cast (gnorm_pos_iff g).2 hg0
      have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (gnorm_pos_iff h).2 hh0
      have hYX : Y ≤ X := Nat.div_le_self X (G * H)
      have hY_le_div : (Y : ℝ) ≤ (X : ℝ) / ((G : ℝ) * (H : ℝ)) := by
        rw [le_div_iff₀ (mul_pos hGpos hHpos)]
        exact_mod_cast Nat.div_mul_le_self X (G * H)
      -- Bound L^2 norm of b on Ann via Cauchy-Schwarz + 8th moment of gTau + card_gPrimaryBall_annulus_le
      have hL2 : Real.sqrt (∑ z' ∈ Ann, ‖b z'‖ ^ 2) ≤
          C_α * C_β * L * (gTau g : ℝ) * (20 * L) ^ 64 *
            (2 * Δ ^ (1 / 4 : ℝ) * Real.sqrt (Y : ℝ) + 5 * (Y : ℝ) ^ (3 / 8 : ℝ) + 8 * (Y : ℝ) ^ (1 / 4 : ℝ)) := by
        have hlogY_le : Real.log (Y : ℝ) + 1 ≤ L := by
          dsimp only [L]; linarith only [Real.log_le_log hYpos (by exact_mod_cast hYX : (Y : ℝ) ≤ (X : ℝ))]
        have h1 : ∑ z' ∈ Ann, ‖b z'‖ ^ 2 ≤
            (C_α * C_β * L * (gTau g : ℝ)) ^ 2 * ∑ z' ∈ Ann, (gTau z' : ℝ) ^ 4 := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun z' hz' => ?_
          have hz'p := (mem_gPrimaryBall.1 (Finset.mem_filter.1 hz').1).1
          have hb_le := norm_gBoundaryCoeff_le (by linarith only [hCα]) (by linarith only [hCβ])
            hα hβ hgp hhp R J hz'p
          calc ‖b z'‖ ^ 2 ≤ (C_α * C_β * L * (gTau g : ℝ) * (gTau z' : ℝ) ^ 2) ^ 2 :=
                pow_le_pow_left₀ (norm_nonneg _) hb_le 2
            _ = (C_α * C_β * L * (gTau g : ℝ)) ^ 2 * (gTau z' : ℝ) ^ 4 := by ring
        have hcs : ∑ z' ∈ Ann, (gTau z' : ℝ) ^ 4 ≤
            Real.sqrt (Ann.card : ℝ) * Real.sqrt (∑ z' ∈ gPrimaryBall Y, (gTau z' : ℝ) ^ 8) := by
          have h := Finset.sum_mul_sq_le_sq_mul_sq Ann (fun _ => (1 : ℝ)) (fun z' => (gTau z' : ℝ) ^ 4)
          simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at h
          have hsub : ∑ z' ∈ Ann, ((gTau z' : ℝ) ^ 4) ^ 2 ≤ ∑ z' ∈ gPrimaryBall Y, (gTau z' : ℝ) ^ 8 := by
            have heq : ∀ z', ((gTau z' : ℝ) ^ 4) ^ 2 = (gTau z' : ℝ) ^ 8 := fun _ => by ring
            simp_rw [heq]
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
          have hsq : (∑ z' ∈ Ann, (gTau z' : ℝ) ^ 4) ^ 2 ≤
              (Real.sqrt (Ann.card : ℝ) * Real.sqrt (∑ z' ∈ gPrimaryBall Y, (gTau z' : ℝ) ^ 8)) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (Finset.sum_nonneg fun _ _ => by positivity)]
            exact h.trans (mul_le_mul_of_nonneg_left hsub (Nat.cast_nonneg _))
          exact le_of_sq_le_sq hsq (by positivity)
        have hmom := sum_gTau_pow_le 8 hY1
        have hmom2 : ∑ z' ∈ gPrimaryBall Y, (gTau z' : ℝ) ^ 8 ≤ (Y : ℝ) * (20 * L) ^ 256 := by
          have h256 : (2 ^ 8 : ℕ) = 256 := by norm_num
          rw [h256] at hmom
          refine hmom.trans (mul_le_mul_of_nonneg_left ?_ hYpos.le)
          exact pow_le_pow_left₀ (by
            have : (1 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hY1
            linarith only [Real.log_nonneg this]) (by linarith only [hlogY_le]) 256
        have hann : (Ann.card : ℝ) ≤ 4 * Δ * (Y : ℝ) + 20 * Real.sqrt (Y : ℝ) + 60 :=
          card_gPrimaryBall_annulus_le hY1 hΔ hΔ1
        have hsqrt_ann : Real.sqrt (Ann.card : ℝ) ≤
            2 * Real.sqrt Δ * Real.sqrt (Y : ℝ) + 5 * (Y : ℝ) ^ (1 / 4 : ℝ) + 8 := by
          have hsq : (Ann.card : ℝ) ≤ (2 * Real.sqrt Δ * Real.sqrt (Y : ℝ) + 5 * (Y : ℝ) ^ (1 / 4 : ℝ) + 8) ^ 2 := by
            have h1 : (2 * Real.sqrt Δ * Real.sqrt (Y : ℝ)) ^ 2 = 4 * Δ * (Y : ℝ) := by
              rw [mul_pow, mul_pow, Real.sq_sqrt hΔ.le, Real.sq_sqrt hYpos.le]; ring
            have h2 : (5 * (Y : ℝ) ^ (1 / 4 : ℝ)) ^ 2 = 25 * Real.sqrt (Y : ℝ) := by
              rw [mul_pow, ← Real.rpow_natCast ((Y : ℝ) ^ (1 / 4 : ℝ)) 2, ← Real.rpow_mul hYpos.le,
                Real.sqrt_eq_rpow]
              norm_num
            have hexp : (2 * Real.sqrt Δ * Real.sqrt (Y : ℝ) + 5 * (Y : ℝ) ^ (1 / 4 : ℝ) + 8) ^ 2 =
                (2 * Real.sqrt Δ * Real.sqrt (Y : ℝ)) ^ 2 + (5 * (Y : ℝ) ^ (1 / 4 : ℝ)) ^ 2 + 64 +
                  2 * (2 * Real.sqrt Δ * Real.sqrt (Y : ℝ)) * (5 * (Y : ℝ) ^ (1 / 4 : ℝ)) +
                  2 * (2 * Real.sqrt Δ * Real.sqrt (Y : ℝ)) * 8 +
                  2 * (5 * (Y : ℝ) ^ (1 / 4 : ℝ)) * 8 := by ring
            have hc1 : 0 ≤ 2 * (2 * Real.sqrt Δ * Real.sqrt (Y : ℝ)) * (5 * (Y : ℝ) ^ (1 / 4 : ℝ)) := by positivity
            have hc2 : 0 ≤ 2 * (2 * Real.sqrt Δ * Real.sqrt (Y : ℝ)) * 8 := by positivity
            have hc3 : 0 ≤ 2 * (5 * (Y : ℝ) ^ (1 / 4 : ℝ)) * 8 := by positivity
            linarith only [hann, h1, h2, hexp, hc1, hc2, hc3, Real.sqrt_nonneg (Y : ℝ)]
          calc Real.sqrt (Ann.card : ℝ) ≤ Real.sqrt ((2 * Real.sqrt Δ * Real.sqrt (Y : ℝ) +
                  5 * (Y : ℝ) ^ (1 / 4 : ℝ) + 8) ^ 2) := Real.sqrt_le_sqrt hsq
            _ = 2 * Real.sqrt Δ * Real.sqrt (Y : ℝ) + 5 * (Y : ℝ) ^ (1 / 4 : ℝ) + 8 :=
                Real.sqrt_sq (by positivity)
        have hP64_nn : 0 ≤ (20 * L) ^ 64 := pow_nonneg h20L0.le 64
        have hP128 : (20 * L) ^ 128 = ((20 * L) ^ 64) ^ 2 := by rw [← pow_mul]
        have hP256 : (20 * L) ^ 256 = ((20 * L) ^ 128) ^ 2 := by rw [← pow_mul]
        have hsqrt_mom : Real.sqrt (∑ z' ∈ gPrimaryBall Y, (gTau z' : ℝ) ^ 8) ≤
            Real.sqrt (Y : ℝ) * (20 * L) ^ 128 := by
          calc Real.sqrt (∑ z' ∈ gPrimaryBall Y, (gTau z' : ℝ) ^ 8)
              ≤ Real.sqrt ((Y : ℝ) * ((20 * L) ^ 128) ^ 2) :=
                Real.sqrt_le_sqrt (hmom2.trans_eq (by rw [hP256]))
            _ = Real.sqrt (Y : ℝ) * (20 * L) ^ 128 := by
                rw [Real.sqrt_mul hYpos.le, Real.sqrt_sq (pow_nonneg h20L0.le 128)]
        have hprod_le : ∑ z' ∈ Ann, (gTau z' : ℝ) ^ 4 ≤
            ((20 * L) ^ 64) ^ 2 *
              (2 * Δ ^ (1 / 4 : ℝ) * Real.sqrt (Y : ℝ) + 5 * (Y : ℝ) ^ (3 / 8 : ℝ) + 8 * (Y : ℝ) ^ (1 / 4 : ℝ)) ^ 2 := by
          have hinner : (2 * Real.sqrt Δ * Real.sqrt (Y : ℝ) + 5 * (Y : ℝ) ^ (1 / 4 : ℝ) + 8) * Real.sqrt (Y : ℝ) ≤
              (2 * Δ ^ (1 / 4 : ℝ) * Real.sqrt (Y : ℝ) + 5 * (Y : ℝ) ^ (3 / 8 : ℝ) + 8 * (Y : ℝ) ^ (1 / 4 : ℝ)) ^ 2 := by
            have ht1 : (2 * Δ ^ (1 / 4 : ℝ) * Real.sqrt (Y : ℝ)) ^ 2 = 4 * Real.sqrt Δ * (Y : ℝ) := by
              rw [mul_pow, mul_pow, ← Real.rpow_natCast (Δ ^ (1 / 4 : ℝ)) 2, ← Real.rpow_mul hΔ.le,
                Real.sq_sqrt hYpos.le, Real.sqrt_eq_rpow]; norm_num
            have ht2 : (5 * (Y : ℝ) ^ (3 / 8 : ℝ)) ^ 2 = 25 * ((Y : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (Y : ℝ)) := by
              rw [mul_pow, ← Real.rpow_natCast ((Y : ℝ) ^ (3 / 8 : ℝ)) 2, ← Real.rpow_mul hYpos.le,
                Real.sqrt_eq_rpow, ← Real.rpow_add hYpos]; norm_num
            have ht3 : (8 * (Y : ℝ) ^ (1 / 4 : ℝ)) ^ 2 = 64 * Real.sqrt (Y : ℝ) := by
              rw [mul_pow, ← Real.rpow_natCast ((Y : ℝ) ^ (1 / 4 : ℝ)) 2, ← Real.rpow_mul hYpos.le,
                Real.sqrt_eq_rpow]; norm_num
            have hYsq : Real.sqrt (Y : ℝ) * Real.sqrt (Y : ℝ) = (Y : ℝ) := Real.mul_self_sqrt hYpos.le
            have hmul_lhs : (2 * Real.sqrt Δ * Real.sqrt (Y : ℝ) + 5 * (Y : ℝ) ^ (1 / 4 : ℝ) + 8) * Real.sqrt (Y : ℝ) =
                2 * Real.sqrt Δ * (Real.sqrt (Y : ℝ) * Real.sqrt (Y : ℝ)) +
                  5 * ((Y : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (Y : ℝ)) + 8 * Real.sqrt (Y : ℝ) := by ring
            rw [hYsq] at hmul_lhs
            have hexp : (2 * Δ ^ (1 / 4 : ℝ) * Real.sqrt (Y : ℝ) + 5 * (Y : ℝ) ^ (3 / 8 : ℝ) + 8 * (Y : ℝ) ^ (1 / 4 : ℝ)) ^ 2 =
                (2 * Δ ^ (1 / 4 : ℝ) * Real.sqrt (Y : ℝ)) ^ 2 + (5 * (Y : ℝ) ^ (3 / 8 : ℝ)) ^ 2 + (8 * (Y : ℝ) ^ (1 / 4 : ℝ)) ^ 2 +
                  2 * (2 * Δ ^ (1 / 4 : ℝ) * Real.sqrt (Y : ℝ)) * (5 * (Y : ℝ) ^ (3 / 8 : ℝ)) +
                  2 * (2 * Δ ^ (1 / 4 : ℝ) * Real.sqrt (Y : ℝ)) * (8 * (Y : ℝ) ^ (1 / 4 : ℝ)) +
                  2 * (5 * (Y : ℝ) ^ (3 / 8 : ℝ)) * (8 * (Y : ℝ) ^ (1 / 4 : ℝ)) := by ring
            have hc1 : 0 ≤ 2 * (2 * Δ ^ (1 / 4 : ℝ) * Real.sqrt (Y : ℝ)) * (5 * (Y : ℝ) ^ (3 / 8 : ℝ)) := by positivity
            have hc2 : 0 ≤ 2 * (2 * Δ ^ (1 / 4 : ℝ) * Real.sqrt (Y : ℝ)) * (8 * (Y : ℝ) ^ (1 / 4 : ℝ)) := by positivity
            have hc3 : 0 ≤ 2 * (5 * (Y : ℝ) ^ (3 / 8 : ℝ)) * (8 * (Y : ℝ) ^ (1 / 4 : ℝ)) := by positivity
            have hnn1 : 0 ≤ Real.sqrt Δ * (Y : ℝ) := by positivity
            have hnn2 : 0 ≤ (Y : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (Y : ℝ) := by positivity
            have hnn3 : 0 ≤ Real.sqrt (Y : ℝ) := Real.sqrt_nonneg _
            linarith only [hmul_lhs, hexp, ht1, ht2, ht3, hc1, hc2, hc3, hnn1, hnn2, hnn3]
          calc ∑ z' ∈ Ann, (gTau z' : ℝ) ^ 4
              ≤ (2 * Real.sqrt Δ * Real.sqrt (Y : ℝ) + 5 * (Y : ℝ) ^ (1 / 4 : ℝ) + 8) *
                  (Real.sqrt (Y : ℝ) * (20 * L) ^ 128) :=
                hcs.trans (mul_le_mul hsqrt_ann hsqrt_mom (Real.sqrt_nonneg _) (by positivity))
            _ = ((20 * L) ^ 64) ^ 2 *
                  ((2 * Real.sqrt Δ * Real.sqrt (Y : ℝ) + 5 * (Y : ℝ) ^ (1 / 4 : ℝ) + 8) * Real.sqrt (Y : ℝ)) := by
                rw [hP128, ← mul_assoc, mul_comm _ (((20 * L) ^ 64) ^ 2)]
            _ ≤ ((20 * L) ^ 64) ^ 2 *
                  (2 * Δ ^ (1 / 4 : ℝ) * Real.sqrt (Y : ℝ) + 5 * (Y : ℝ) ^ (3 / 8 : ℝ) + 8 * (Y : ℝ) ^ (1 / 4 : ℝ)) ^ 2 :=
                mul_le_mul_of_nonneg_left hinner (sq_nonneg _)
        have htot : ∑ z' ∈ Ann, ‖b z'‖ ^ 2 ≤
            (C_α * C_β * L * (gTau g : ℝ) * (20 * L) ^ 64 *
              (2 * Δ ^ (1 / 4 : ℝ) * Real.sqrt (Y : ℝ) + 5 * (Y : ℝ) ^ (3 / 8 : ℝ) + 8 * (Y : ℝ) ^ (1 / 4 : ℝ))) ^ 2 := by
          rw [mul_pow, mul_pow, mul_assoc]
          exact h1.trans (mul_le_mul_of_nonneg_left hprod_le (sq_nonneg _))
        calc Real.sqrt (∑ z' ∈ Ann, ‖b z'‖ ^ 2)
            ≤ Real.sqrt ((C_α * C_β * L * (gTau g : ℝ) * (20 * L) ^ 64 *
                (2 * Δ ^ (1 / 4 : ℝ) * Real.sqrt (Y : ℝ) + 5 * (Y : ℝ) ^ (3 / 8 : ℝ) + 8 * (Y : ℝ) ^ (1 / 4 : ℝ))) ^ 2) :=
              Real.sqrt_le_sqrt htot
          _ = _ := Real.sqrt_sq (mul_nonneg (mul_nonneg (by positivity) hP64_nn) (by positivity))
      -- Apply dyadic_linear_large_sieve over dyadic blocks 2^r ≤ Q
      have hdyad_sum :
          ∑ c ∈ (gPrimaryBall Q).filter (fun c => 1 < gnorm c),
            (1 / (gPhi c : ℝ)) *
              (if hc : c = 0 then 0 else
                letI : Fintype (GaussianChar c) := fintypeGaussianChar hc
                ∑ χ ∈ (Finset.univ : Finset (GaussianChar c)).filter
                    (fun χ => gIsPrimitive χ ∧ IsEvenChar χ ∧ χ ≠ 1),
                  ‖∑ z' ∈ Ann, b z' * gCharEval χ z'‖) ≤
          (2 * L) * (600 * (2 * (Q : ℝ) + Real.sqrt (Y : ℝ)) * Real.sqrt (∑ z' ∈ Ann, ‖b z'‖ ^ 2)) := by
        have hsub_ev : ∀ c : GaussianInt,
            (if hc : c = 0 then 0 else
              letI : Fintype (GaussianChar c) := fintypeGaussianChar hc
              ∑ χ ∈ (Finset.univ : Finset (GaussianChar c)).filter
                  (fun χ => gIsPrimitive χ ∧ IsEvenChar χ ∧ χ ≠ 1),
                ‖∑ z' ∈ Ann, b z' * gCharEval χ z'‖) ≤
            (if hc : c = 0 then 0 else
              letI : Fintype (GaussianChar c) := fintypeGaussianChar hc
              ∑ χ ∈ (Finset.univ : Finset (GaussianChar c)).filter gIsPrimitive,
                ‖∑ z' ∈ Ann, b z' * gCharEval χ z'‖) := by
          intro c; split_ifs with hc
          · exact le_rfl
          · let : Fintype (GaussianChar c) := fintypeGaussianChar hc
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => norm_nonneg _
            intro χ hχ; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hχ).2.1⟩
        refine (Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (hsub_ev c) (by positivity)).trans ?_
        refine (sum_over_dyadic_blocks hQ le_rfl _ fun c => by
          refine mul_nonneg (by positivity) ?_
          split_ifs
          · exact le_rfl
          · exact Finset.sum_nonneg fun _ _ => norm_nonneg _).trans ?_
        calc ∑ r ∈ (Finset.range (Nat.log 2 Q + 1)).filter (fun r => 1 < 2 * 2 ^ r),
              ∑ c ∈ (gPrimaryBall (2 * 2 ^ r)).filter (fun c => 2 ^ r < gnorm c),
                (1 / (gPhi c : ℝ)) *
                  (if hc : c = 0 then 0 else
                    letI : Fintype (GaussianChar c) := fintypeGaussianChar hc
                    ∑ χ ∈ (Finset.univ : Finset (GaussianChar c)).filter gIsPrimitive,
                      ‖∑ z' ∈ Ann, b z' * gCharEval χ z'‖)
            ≤ ∑ _r ∈ (Finset.range (Nat.log 2 Q + 1)).filter (fun r => 1 < 2 * 2 ^ r),
                (600 * (2 * (Q : ℝ) + Real.sqrt (Y : ℝ)) * Real.sqrt (∑ z' ∈ Ann, ‖b z'‖ ^ 2)) := by
              refine Finset.sum_le_sum fun r hr => ?_
              have hr_le : 2 ^ r ≤ Q := Nat.pow_log_le_self 2 (by omega : Q ≠ 0) |> fun h0 =>
                (Nat.pow_le_pow_right (by norm_num) (Nat.lt_succ_iff.1 (Finset.mem_range.1 (Finset.mem_filter.1 hr).1))).trans h0
              have hls := dyadic_linear_large_sieve (2 ^ r) Y (Nat.one_le_pow r 2 (by norm_num)) hY1 Ann
                (fun z' hz' => (mem_gPrimaryBall.1 (Finset.mem_filter.1 hz').1).2) b
              refine hls.trans ?_
              rw [Real.sqrt_mul (by positivity)]
              have hsq : Real.sqrt ((2 * ((2 ^ r : ℕ) : ℝ)) ^ 2 + (Y : ℝ)) ≤ 2 * (Q : ℝ) + Real.sqrt (Y : ℝ) := by
                have h2rQ : ((2 ^ r : ℕ) : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hr_le
                have hle : (2 * ((2 ^ r : ℕ) : ℝ)) ^ 2 + (Y : ℝ) ≤ (2 * (Q : ℝ) + Real.sqrt (Y : ℝ)) ^ 2 := by
                  have := Real.sq_sqrt hYpos.le
                  nlinarith only [h2rQ, this, hQpos, Real.sqrt_nonneg (Y : ℝ), Nat.cast_nonneg (α := ℝ) (2 ^ r)]
                calc Real.sqrt ((2 * ((2 ^ r : ℕ) : ℝ)) ^ 2 + (Y : ℝ))
                    ≤ Real.sqrt ((2 * (Q : ℝ) + Real.sqrt (Y : ℝ)) ^ 2) := Real.sqrt_le_sqrt hle
                  _ = 2 * (Q : ℝ) + Real.sqrt (Y : ℝ) := Real.sqrt_sq (by positivity)
              calc 600 * (Real.sqrt ((2 * ((2 ^ r : ℕ) : ℝ)) ^ 2 + (Y : ℝ)) * Real.sqrt (∑ z' ∈ Ann, ‖b z'‖ ^ 2))
                  ≤ 600 * ((2 * (Q : ℝ) + Real.sqrt (Y : ℝ)) * Real.sqrt (∑ z' ∈ Ann, ‖b z'‖ ^ 2)) :=
                    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsq (Real.sqrt_nonneg _)) (by norm_num)
                _ = 600 * (2 * (Q : ℝ) + Real.sqrt (Y : ℝ)) * Real.sqrt (∑ z' ∈ Ann, ‖b z'‖ ^ 2) := by ring
          _ = (((Finset.range (Nat.log 2 Q + 1)).filter (fun r => 1 < 2 * 2 ^ r)).card : ℝ) *
                (600 * (2 * (Q : ℝ) + Real.sqrt (Y : ℝ)) * Real.sqrt (∑ z' ∈ Ann, ‖b z'‖ ^ 2)) := by simp
          _ ≤ (2 * L) * (600 * (2 * (Q : ℝ) + Real.sqrt (Y : ℝ)) * Real.sqrt (∑ z' ∈ Ann, ‖b z'‖ ^ 2)) :=
              mul_le_mul_of_nonneg_right hdyad_cnt (by positivity)
      -- Combine 1 / gPhi (gPrimaryLcm g h) ≤ 1 / √(gPhi g * gPhi h) ≤ (gTau g / √G) * (gTau h / √H)
      have hphi_lcm : (1 : ℝ) / (gPhi (gPrimaryLcm g h) : ℝ) ≤
          ((gTau g : ℝ) / Real.sqrt (G : ℝ)) * ((gTau h : ℝ) / Real.sqrt (H : ℝ)) := by
        have h1 : (1 : ℝ) / (gPhi (gPrimaryLcm g h) : ℝ) ≤ 1 / Real.sqrt ((gPhi g : ℝ) * (gPhi h : ℝ)) :=
          div_le_div_of_nonneg_left zero_le_one
            (Real.sqrt_pos.2 (mul_pos (by exact_mod_cast gPhi_pos hg0) (by exact_mod_cast gPhi_pos hh0)))
            (sqrt_gPhi_mul_le_gPhi_gPrimaryLcm hg0 hh0)
        rw [Real.sqrt_mul (Nat.cast_nonneg _), ← one_div_mul_one_div] at h1
        exact h1.trans (mul_le_mul (inv_sqrt_gPhi_le hg0) (inv_sqrt_gPhi_le hh0) (by positivity) (by positivity))
      -- Bound each of the 6 terms using Y ≤ X / (G * H) and G, H ≥ 1
      have hG1 : (1 : ℝ) ≤ (G : ℝ) := by exact_mod_cast (gnorm_pos_iff g).2 hg0
      have hH1 : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast (gnorm_pos_iff h).2 hh0
      have hsqY : Real.sqrt (Y : ℝ) ≤ Real.sqrt (X : ℝ) / (Real.sqrt (G : ℝ) * Real.sqrt (H : ℝ)) := by
        calc Real.sqrt (Y : ℝ) ≤ Real.sqrt ((X : ℝ) / ((G : ℝ) * (H : ℝ))) := Real.sqrt_le_sqrt hY_le_div
          _ = Real.sqrt (X : ℝ) / (Real.sqrt (G : ℝ) * Real.sqrt (H : ℝ)) := by
              rw [Real.sqrt_div hXpos.le, Real.sqrt_mul hGpos.le]
      have hY38 : (Y : ℝ) ^ (3 / 8 : ℝ) ≤ (X : ℝ) ^ (3 / 8 : ℝ) / ((G : ℝ) ^ (3 / 8 : ℝ) * (H : ℝ) ^ (3 / 8 : ℝ)) := by
        calc (Y : ℝ) ^ (3 / 8 : ℝ) ≤ ((X : ℝ) / ((G : ℝ) * (H : ℝ))) ^ (3 / 8 : ℝ) :=
              Real.rpow_le_rpow hYpos.le hY_le_div (by norm_num)
          _ = (X : ℝ) ^ (3 / 8 : ℝ) / ((G : ℝ) ^ (3 / 8 : ℝ) * (H : ℝ) ^ (3 / 8 : ℝ)) := by
              rw [Real.div_rpow hXpos.le (by positivity), Real.mul_rpow hGpos.le hHpos.le]
      have hY14 : (Y : ℝ) ^ (1 / 4 : ℝ) ≤ (X : ℝ) ^ (1 / 4 : ℝ) / ((G : ℝ) ^ (1 / 4 : ℝ) * (H : ℝ) ^ (1 / 4 : ℝ)) := by
        calc (Y : ℝ) ^ (1 / 4 : ℝ) ≤ ((X : ℝ) / ((G : ℝ) * (H : ℝ))) ^ (1 / 4 : ℝ) :=
              Real.rpow_le_rpow hYpos.le hY_le_div (by norm_num)
          _ = (X : ℝ) ^ (1 / 4 : ℝ) / ((G : ℝ) ^ (1 / 4 : ℝ) * (H : ℝ) ^ (1 / 4 : ℝ)) := by
              rw [Real.div_rpow hXpos.le (by positivity), Real.mul_rpow hGpos.le hHpos.le]
      have h6terms :
          ((1 / Real.sqrt (G : ℝ)) * (1 / Real.sqrt (H : ℝ))) *
            ((2 * (Q : ℝ) + Real.sqrt (Y : ℝ)) *
              (2 * Δ ^ (1 / 4 : ℝ) * Real.sqrt (Y : ℝ) + 5 * (Y : ℝ) ^ (3 / 8 : ℝ) + 8 * (Y : ℝ) ^ (1 / 4 : ℝ))) ≤
          16 * ((1 / (G : ℝ)) * (1 / (H : ℝ)) *
              (Δ ^ (1 / 4 : ℝ) * (X : ℝ) + (Q : ℝ) * Real.sqrt (X : ℝ) * Δ ^ (1 / 4 : ℝ) +
                (X : ℝ) ^ (7 / 8 : ℝ) + (X : ℝ) ^ (3 / 4 : ℝ)) +
            (1 / (G : ℝ) ^ (1 - (1 / 8 : ℝ))) * (1 / (H : ℝ) ^ (1 - (1 / 8 : ℝ))) * ((Q : ℝ) * (X : ℝ) ^ (3 / 8 : ℝ)) +
            (1 / (G : ℝ) ^ (1 - (1 / 4 : ℝ))) * (1 / (H : ℝ) ^ (1 - (1 / 4 : ℝ))) * ((Q : ℝ) * (X : ℝ) ^ (1 / 4 : ℝ))) := by
        have hsqrt_rpow : ∀ t : ℝ, 0 < t → Real.sqrt t = t ^ (1 / 2 : ℝ) := fun t _ => Real.sqrt_eq_rpow t
        -- Term 1: 4 * Q * Δ^(1/4) * √Y / √(G H) ≤ 4 * (1/G) * (1/H) * Q * √X * Δ^(1/4)
        have hT1 : (1 / Real.sqrt (G : ℝ)) * (1 / Real.sqrt (H : ℝ)) *
            (2 * (Q : ℝ) * (2 * Δ ^ (1 / 4 : ℝ) * Real.sqrt (Y : ℝ))) ≤
            4 * ((1 / (G : ℝ)) * (1 / (H : ℝ)) * ((Q : ℝ) * Real.sqrt (X : ℝ) * Δ ^ (1 / 4 : ℝ))) := by
          calc _ ≤ (1 / Real.sqrt (G : ℝ)) * (1 / Real.sqrt (H : ℝ)) *
                (2 * (Q : ℝ) * (2 * Δ ^ (1 / 4 : ℝ) * (Real.sqrt (X : ℝ) / (Real.sqrt (G : ℝ) * Real.sqrt (H : ℝ))))) := by
                gcongr
            _ = 4 * ((1 / (Real.sqrt (G : ℝ) * Real.sqrt (G : ℝ))) * (1 / (Real.sqrt (H : ℝ) * Real.sqrt (H : ℝ))) *
                  ((Q : ℝ) * Real.sqrt (X : ℝ) * Δ ^ (1 / 4 : ℝ))) := by ring
            _ = _ := by rw [Real.mul_self_sqrt hGpos.le, Real.mul_self_sqrt hHpos.le]
        -- Term 2: 10 * Q * Y^(3/8) / √(G H) ≤ 10 * (1/G^(7/8)) * (1/H^(7/8)) * Q * X^(3/8)
        have hT2 : (1 / Real.sqrt (G : ℝ)) * (1 / Real.sqrt (H : ℝ)) *
            (2 * (Q : ℝ) * (5 * (Y : ℝ) ^ (3 / 8 : ℝ))) ≤
            10 * ((1 / (G : ℝ) ^ (1 - (1 / 8 : ℝ))) * (1 / (H : ℝ) ^ (1 - (1 / 8 : ℝ))) * ((Q : ℝ) * (X : ℝ) ^ (3 / 8 : ℝ))) := by
          have hG78 : Real.sqrt (G : ℝ) * (G : ℝ) ^ (3 / 8 : ℝ) = (G : ℝ) ^ (1 - (1 / 8 : ℝ)) := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_add hGpos]; norm_num
          have hH78 : Real.sqrt (H : ℝ) * (H : ℝ) ^ (3 / 8 : ℝ) = (H : ℝ) ^ (1 - (1 / 8 : ℝ)) := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_add hHpos]; norm_num
          calc _ ≤ (1 / Real.sqrt (G : ℝ)) * (1 / Real.sqrt (H : ℝ)) *
                (2 * (Q : ℝ) * (5 * ((X : ℝ) ^ (3 / 8 : ℝ) / ((G : ℝ) ^ (3 / 8 : ℝ) * (H : ℝ) ^ (3 / 8 : ℝ))))) := by
                gcongr
            _ = 10 * ((1 / (Real.sqrt (G : ℝ) * (G : ℝ) ^ (3 / 8 : ℝ))) *
                  (1 / (Real.sqrt (H : ℝ) * (H : ℝ) ^ (3 / 8 : ℝ))) * ((Q : ℝ) * (X : ℝ) ^ (3 / 8 : ℝ))) := by ring
            _ = _ := by rw [hG78, hH78]
        -- Term 3: 16 * Q * Y^(1/4) / √(G H) ≤ 16 * (1/G^(3/4)) * (1/H^(3/4)) * Q * X^(1/4)
        have hT3 : (1 / Real.sqrt (G : ℝ)) * (1 / Real.sqrt (H : ℝ)) *
            (2 * (Q : ℝ) * (8 * (Y : ℝ) ^ (1 / 4 : ℝ))) ≤
            16 * ((1 / (G : ℝ) ^ (1 - (1 / 4 : ℝ))) * (1 / (H : ℝ) ^ (1 - (1 / 4 : ℝ))) * ((Q : ℝ) * (X : ℝ) ^ (1 / 4 : ℝ))) := by
          have hG34 : Real.sqrt (G : ℝ) * (G : ℝ) ^ (1 / 4 : ℝ) = (G : ℝ) ^ (1 - (1 / 4 : ℝ)) := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_add hGpos]; norm_num
          have hH34 : Real.sqrt (H : ℝ) * (H : ℝ) ^ (1 / 4 : ℝ) = (H : ℝ) ^ (1 - (1 / 4 : ℝ)) := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_add hHpos]; norm_num
          calc _ ≤ (1 / Real.sqrt (G : ℝ)) * (1 / Real.sqrt (H : ℝ)) *
                (2 * (Q : ℝ) * (8 * ((X : ℝ) ^ (1 / 4 : ℝ) / ((G : ℝ) ^ (1 / 4 : ℝ) * (H : ℝ) ^ (1 / 4 : ℝ))))) := by
                gcongr
            _ = 16 * ((1 / (Real.sqrt (G : ℝ) * (G : ℝ) ^ (1 / 4 : ℝ))) *
                  (1 / (Real.sqrt (H : ℝ) * (H : ℝ) ^ (1 / 4 : ℝ))) * ((Q : ℝ) * (X : ℝ) ^ (1 / 4 : ℝ))) := by ring
            _ = _ := by rw [hG34, hH34]
        -- Term 4: 2 * Δ^(1/4) * Y / √(G H) ≤ 2 * (1/G) * (1/H) * Δ^(1/4) * X
        have hT4 : (1 / Real.sqrt (G : ℝ)) * (1 / Real.sqrt (H : ℝ)) *
            (Real.sqrt (Y : ℝ) * (2 * Δ ^ (1 / 4 : ℝ) * Real.sqrt (Y : ℝ))) ≤
            2 * ((1 / (G : ℝ)) * (1 / (H : ℝ)) * (Δ ^ (1 / 4 : ℝ) * (X : ℝ))) := by
          have h1G : (1 : ℝ) / Real.sqrt (G : ℝ) ≤ 1 := div_le_one_of_le₀ (Real.one_le_sqrt.2 hG1) (Real.sqrt_nonneg _)
          have h1H : (1 : ℝ) / Real.sqrt (H : ℝ) ≤ 1 := div_le_one_of_le₀ (Real.one_le_sqrt.2 hH1) (Real.sqrt_nonneg _)
          have hsqY2 : Real.sqrt (Y : ℝ) * (2 * Δ ^ (1 / 4 : ℝ) * Real.sqrt (Y : ℝ)) = 2 * Δ ^ (1 / 4 : ℝ) * (Y : ℝ) := by
            calc Real.sqrt (Y : ℝ) * (2 * Δ ^ (1 / 4 : ℝ) * Real.sqrt (Y : ℝ))
                = 2 * Δ ^ (1 / 4 : ℝ) * (Real.sqrt (Y : ℝ) * Real.sqrt (Y : ℝ)) := by ring
              _ = 2 * Δ ^ (1 / 4 : ℝ) * (Y : ℝ) := by rw [Real.mul_self_sqrt hYpos.le]
          rw [hsqY2]
          calc (1 / Real.sqrt (G : ℝ)) * (1 / Real.sqrt (H : ℝ)) * (2 * Δ ^ (1 / 4 : ℝ) * (Y : ℝ))
              ≤ 1 * 1 * (2 * Δ ^ (1 / 4 : ℝ) * ((X : ℝ) / ((G : ℝ) * (H : ℝ)))) := by
                refine mul_le_mul (mul_le_mul h1G h1H (by positivity) zero_le_one)
                  (mul_le_mul_of_nonneg_left hY_le_div (by positivity)) (by positivity) (by norm_num)
            _ = 2 * ((1 / (G : ℝ)) * (1 / (H : ℝ)) * (Δ ^ (1 / 4 : ℝ) * (X : ℝ))) := by ring
        -- Term 5: 5 * Y^(7/8) / √(G H) ≤ 5 * (1/G) * (1/H) * X^(7/8)
        have hT5 : (1 / Real.sqrt (G : ℝ)) * (1 / Real.sqrt (H : ℝ)) *
            (Real.sqrt (Y : ℝ) * (5 * (Y : ℝ) ^ (3 / 8 : ℝ))) ≤
            5 * ((1 / (G : ℝ)) * (1 / (H : ℝ)) * (X : ℝ) ^ (7 / 8 : ℝ)) := by
          have hY78 : Real.sqrt (Y : ℝ) * (Y : ℝ) ^ (3 / 8 : ℝ) = (Y : ℝ) ^ (7 / 8 : ℝ) := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_add hYpos]; norm_num
          have hGH78 : (Y : ℝ) ^ (7 / 8 : ℝ) ≤ (X : ℝ) ^ (7 / 8 : ℝ) / ((G : ℝ) ^ (7 / 8 : ℝ) * (H : ℝ) ^ (7 / 8 : ℝ)) := by
            calc (Y : ℝ) ^ (7 / 8 : ℝ) ≤ ((X : ℝ) / ((G : ℝ) * (H : ℝ))) ^ (7 / 8 : ℝ) :=
                  Real.rpow_le_rpow hYpos.le hY_le_div (by norm_num)
              _ = _ := by rw [Real.div_rpow hXpos.le (by positivity), Real.mul_rpow hGpos.le hHpos.le]
          have hGge : (G : ℝ) ≤ Real.sqrt (G : ℝ) * (G : ℝ) ^ (7 / 8 : ℝ) := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_add hGpos]
            simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hG1 (by norm_num : (1 : ℝ) ≤ 1 / 2 + 7 / 8)
          have hHge : (H : ℝ) ≤ Real.sqrt (H : ℝ) * (H : ℝ) ^ (7 / 8 : ℝ) := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_add hHpos]
            simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hH1 (by norm_num : (1 : ℝ) ≤ 1 / 2 + 7 / 8)
          have hinvG : 1 / (Real.sqrt (G : ℝ) * (G : ℝ) ^ (7 / 8 : ℝ)) ≤ 1 / (G : ℝ) :=
            div_le_div_of_nonneg_left zero_le_one hGpos hGge
          have hinvH : 1 / (Real.sqrt (H : ℝ) * (H : ℝ) ^ (7 / 8 : ℝ)) ≤ 1 / (H : ℝ) :=
            div_le_div_of_nonneg_left zero_le_one hHpos hHge
          calc (1 / Real.sqrt (G : ℝ)) * (1 / Real.sqrt (H : ℝ)) * (Real.sqrt (Y : ℝ) * (5 * (Y : ℝ) ^ (3 / 8 : ℝ)))
              = 5 * ((1 / Real.sqrt (G : ℝ)) * (1 / Real.sqrt (H : ℝ)) * (Y : ℝ) ^ (7 / 8 : ℝ)) := by
                rw [← hY78]; ring
            _ ≤ 5 * ((1 / Real.sqrt (G : ℝ)) * (1 / Real.sqrt (H : ℝ)) *
                  ((X : ℝ) ^ (7 / 8 : ℝ) / ((G : ℝ) ^ (7 / 8 : ℝ) * (H : ℝ) ^ (7 / 8 : ℝ)))) := by gcongr
            _ = 5 * ((1 / (Real.sqrt (G : ℝ) * (G : ℝ) ^ (7 / 8 : ℝ))) *
                  (1 / (Real.sqrt (H : ℝ) * (H : ℝ) ^ (7 / 8 : ℝ))) * (X : ℝ) ^ (7 / 8 : ℝ)) := by ring
            _ ≤ 5 * ((1 / (G : ℝ)) * (1 / (H : ℝ)) * (X : ℝ) ^ (7 / 8 : ℝ)) := by gcongr
        -- Term 6: 8 * Y^(3/4) / √(G H) ≤ 8 * (1/G) * (1/H) * X^(3/4)
        have hT6 : (1 / Real.sqrt (G : ℝ)) * (1 / Real.sqrt (H : ℝ)) *
            (Real.sqrt (Y : ℝ) * (8 * (Y : ℝ) ^ (1 / 4 : ℝ))) ≤
            8 * ((1 / (G : ℝ)) * (1 / (H : ℝ)) * (X : ℝ) ^ (3 / 4 : ℝ)) := by
          have hY34 : Real.sqrt (Y : ℝ) * (Y : ℝ) ^ (1 / 4 : ℝ) = (Y : ℝ) ^ (3 / 4 : ℝ) := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_add hYpos]; norm_num
          have hGH34 : (Y : ℝ) ^ (3 / 4 : ℝ) ≤ (X : ℝ) ^ (3 / 4 : ℝ) / ((G : ℝ) ^ (3 / 4 : ℝ) * (H : ℝ) ^ (3 / 4 : ℝ)) := by
            calc (Y : ℝ) ^ (3 / 4 : ℝ) ≤ ((X : ℝ) / ((G : ℝ) * (H : ℝ))) ^ (3 / 4 : ℝ) :=
                  Real.rpow_le_rpow hYpos.le hY_le_div (by norm_num)
              _ = _ := by rw [Real.div_rpow hXpos.le (by positivity), Real.mul_rpow hGpos.le hHpos.le]
          have hGge : (G : ℝ) ≤ Real.sqrt (G : ℝ) * (G : ℝ) ^ (3 / 4 : ℝ) := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_add hGpos]
            simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hG1 (by norm_num : (1 : ℝ) ≤ 1 / 2 + 3 / 4)
          have hHge : (H : ℝ) ≤ Real.sqrt (H : ℝ) * (H : ℝ) ^ (3 / 4 : ℝ) := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_add hHpos]
            simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hH1 (by norm_num : (1 : ℝ) ≤ 1 / 2 + 3 / 4)
          have hinvG : 1 / (Real.sqrt (G : ℝ) * (G : ℝ) ^ (3 / 4 : ℝ)) ≤ 1 / (G : ℝ) :=
            div_le_div_of_nonneg_left zero_le_one hGpos hGge
          have hinvH : 1 / (Real.sqrt (H : ℝ) * (H : ℝ) ^ (3 / 4 : ℝ)) ≤ 1 / (H : ℝ) :=
            div_le_div_of_nonneg_left zero_le_one hHpos hHge
          calc (1 / Real.sqrt (G : ℝ)) * (1 / Real.sqrt (H : ℝ)) * (Real.sqrt (Y : ℝ) * (8 * (Y : ℝ) ^ (1 / 4 : ℝ)))
              = 8 * ((1 / Real.sqrt (G : ℝ)) * (1 / Real.sqrt (H : ℝ)) * (Y : ℝ) ^ (3 / 4 : ℝ)) := by
                rw [← hY34]; ring
            _ ≤ 8 * ((1 / Real.sqrt (G : ℝ)) * (1 / Real.sqrt (H : ℝ)) *
                  ((X : ℝ) ^ (3 / 4 : ℝ) / ((G : ℝ) ^ (3 / 4 : ℝ) * (H : ℝ) ^ (3 / 4 : ℝ)))) := by gcongr
            _ = 8 * ((1 / (Real.sqrt (G : ℝ) * (G : ℝ) ^ (3 / 4 : ℝ))) *
                  (1 / (Real.sqrt (H : ℝ) * (H : ℝ) ^ (3 / 4 : ℝ))) * (X : ℝ) ^ (3 / 4 : ℝ)) := by ring
            _ ≤ 8 * ((1 / (G : ℝ)) * (1 / (H : ℝ)) * (X : ℝ) ^ (3 / 4 : ℝ)) := by gcongr
        have hexp :
            ((1 / Real.sqrt (G : ℝ)) * (1 / Real.sqrt (H : ℝ))) *
              ((2 * (Q : ℝ) + Real.sqrt (Y : ℝ)) *
                (2 * Δ ^ (1 / 4 : ℝ) * Real.sqrt (Y : ℝ) + 5 * (Y : ℝ) ^ (3 / 8 : ℝ) + 8 * (Y : ℝ) ^ (1 / 4 : ℝ))) =
            (1 / Real.sqrt (G : ℝ)) * (1 / Real.sqrt (H : ℝ)) * (2 * (Q : ℝ) * (2 * Δ ^ (1 / 4 : ℝ) * Real.sqrt (Y : ℝ))) +
            (1 / Real.sqrt (G : ℝ)) * (1 / Real.sqrt (H : ℝ)) * (2 * (Q : ℝ) * (5 * (Y : ℝ) ^ (3 / 8 : ℝ))) +
            (1 / Real.sqrt (G : ℝ)) * (1 / Real.sqrt (H : ℝ)) * (2 * (Q : ℝ) * (8 * (Y : ℝ) ^ (1 / 4 : ℝ))) +
            (1 / Real.sqrt (G : ℝ)) * (1 / Real.sqrt (H : ℝ)) * (Real.sqrt (Y : ℝ) * (2 * Δ ^ (1 / 4 : ℝ) * Real.sqrt (Y : ℝ))) +
            (1 / Real.sqrt (G : ℝ)) * (1 / Real.sqrt (H : ℝ)) * (Real.sqrt (Y : ℝ) * (5 * (Y : ℝ) ^ (3 / 8 : ℝ))) +
            (1 / Real.sqrt (G : ℝ)) * (1 / Real.sqrt (H : ℝ)) * (Real.sqrt (Y : ℝ) * (8 * (Y : ℝ) ^ (1 / 4 : ℝ))) := by ring
        have hnn1 : 0 ≤ (1 / (G : ℝ)) * (1 / (H : ℝ)) * (Δ ^ (1 / 4 : ℝ) * (X : ℝ)) := by positivity
        have hnn2 : 0 ≤ (1 / (G : ℝ)) * (1 / (H : ℝ)) * ((Q : ℝ) * Real.sqrt (X : ℝ) * Δ ^ (1 / 4 : ℝ)) := by positivity
        have hnn3 : 0 ≤ (1 / (G : ℝ)) * (1 / (H : ℝ)) * (X : ℝ) ^ (7 / 8 : ℝ) := by positivity
        have hnn4 : 0 ≤ (1 / (G : ℝ)) * (1 / (H : ℝ)) * (X : ℝ) ^ (3 / 4 : ℝ) := by positivity
        have hnn5 : 0 ≤ (1 / (G : ℝ) ^ (1 - (1 / 8 : ℝ))) * (1 / (H : ℝ) ^ (1 - (1 / 8 : ℝ))) * ((Q : ℝ) * (X : ℝ) ^ (3 / 8 : ℝ)) := by positivity
        have hnn6 : 0 ≤ (1 / (G : ℝ) ^ (1 - (1 / 4 : ℝ))) * (1 / (H : ℝ) ^ (1 - (1 / 4 : ℝ))) * ((Q : ℝ) * (X : ℝ) ^ (1 / 4 : ℝ)) := by positivity
        linarith only [hexp, hT1, hT2, hT3, hT4, hT5, hT6, hnn1, hnn2, hnn3, hnn4, hnn5, hnn6]
      have hconst : 16 * (2 * L * 600 * (C_α * C_β * L * (20 * L) ^ 64)) ≤ 40000 * C_α * C_β * (20 * L) ^ 66 := by
        have hL20 : L ^ 2 ≤ (20 * L) ^ 2 := by nlinarith only [hL1]
        have hpow66 : (20 * L) ^ 2 * (20 * L) ^ 64 = (20 * L) ^ 66 := by rw [← pow_add]
        have halg : ∀ p : ℝ, 16 * (2 * L * 600 * (C_α * C_β * L * p)) = 19200 * C_α * C_β * (L ^ 2 * p) :=
          fun p => by ring
        calc 16 * (2 * L * 600 * (C_α * C_β * L * (20 * L) ^ 64))
            = 19200 * C_α * C_β * (L ^ 2 * (20 * L) ^ 64) := halg _
          _ ≤ 19200 * C_α * C_β * ((20 * L) ^ 2 * (20 * L) ^ 64) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hL20 (pow_nonneg h20L0.le 64)) (by positivity)
          _ = 19200 * C_α * C_β * (20 * L) ^ 66 := by rw [hpow66]
          _ ≤ 40000 * C_α * C_β * (20 * L) ^ 66 := by
              have hnn : 0 ≤ C_α * C_β * (20 * L) ^ 66 := mul_nonneg (by positivity) (pow_nonneg h20L0.le 66)
              nlinarith only [hnn]
      have hP64_nn : 0 ≤ (20 * L) ^ 64 := pow_nonneg h20L0.le 64
      have halg1 : ∀ p : ℝ,
          (((gTau g : ℝ) / Real.sqrt (G : ℝ)) * ((gTau h : ℝ) / Real.sqrt (H : ℝ))) *
            ((2 * L) * (600 * (2 * (Q : ℝ) + Real.sqrt (Y : ℝ)) *
              (C_α * C_β * L * (gTau g : ℝ) * p *
                (2 * Δ ^ (1 / 4 : ℝ) * Real.sqrt (Y : ℝ) + 5 * (Y : ℝ) ^ (3 / 8 : ℝ) + 8 * (Y : ℝ) ^ (1 / 4 : ℝ))))) =
          (2 * L * 600 * (C_α * C_β * L * p)) * ((gTau g : ℝ) ^ 2 * (gTau h : ℝ)) *
            (((1 / Real.sqrt (G : ℝ)) * (1 / Real.sqrt (H : ℝ))) *
              ((2 * (Q : ℝ) + Real.sqrt (Y : ℝ)) *
                (2 * Δ ^ (1 / 4 : ℝ) * Real.sqrt (Y : ℝ) + 5 * (Y : ℝ) ^ (3 / 8 : ℝ) + 8 * (Y : ℝ) ^ (1 / 4 : ℝ)))) :=
        fun p => by ring
      have halg2 : ∀ p : ℝ,
          (2 * L * 600 * (C_α * C_β * L * p)) * ((gTau g : ℝ) ^ 2 * (gTau h : ℝ)) *
            (16 * ((1 / (G : ℝ)) * (1 / (H : ℝ)) *
                (Δ ^ (1 / 4 : ℝ) * (X : ℝ) + (Q : ℝ) * Real.sqrt (X : ℝ) * Δ ^ (1 / 4 : ℝ) +
                  (X : ℝ) ^ (7 / 8 : ℝ) + (X : ℝ) ^ (3 / 4 : ℝ)) +
              (1 / (G : ℝ) ^ (1 - (1 / 8 : ℝ))) * (1 / (H : ℝ) ^ (1 - (1 / 8 : ℝ))) * ((Q : ℝ) * (X : ℝ) ^ (3 / 8 : ℝ)) +
              (1 / (G : ℝ) ^ (1 - (1 / 4 : ℝ))) * (1 / (H : ℝ) ^ (1 - (1 / 4 : ℝ))) * ((Q : ℝ) * (X : ℝ) ^ (1 / 4 : ℝ)))) =
          (16 * (2 * L * 600 * (C_α * C_β * L * p))) *
            (((gTau g : ℝ) ^ 2 / (G : ℝ)) * ((gTau h : ℝ) / (H : ℝ)) *
                (Δ ^ (1 / 4 : ℝ) * (X : ℝ) + (Q : ℝ) * Real.sqrt (X : ℝ) * Δ ^ (1 / 4 : ℝ) +
                  (X : ℝ) ^ (7 / 8 : ℝ) + (X : ℝ) ^ (3 / 4 : ℝ)) +
             ((gTau g : ℝ) ^ 2 / (G : ℝ) ^ (1 - (1 / 8 : ℝ))) *
                ((gTau h : ℝ) / (H : ℝ) ^ (1 - (1 / 8 : ℝ))) * ((Q : ℝ) * (X : ℝ) ^ (3 / 8 : ℝ)) +
             ((gTau g : ℝ) ^ 2 / (G : ℝ) ^ (1 - (1 / 4 : ℝ))) *
                ((gTau h : ℝ) / (H : ℝ) ^ (1 - (1 / 4 : ℝ))) * ((Q : ℝ) * (X : ℝ) ^ (1 / 4 : ℝ))) :=
        fun p => by ring
      calc (1 / (gPhi (gPrimaryLcm g h) : ℝ)) *
            ∑ c ∈ (gPrimaryBall Q).filter (fun c => 1 < gnorm c),
              (1 / (gPhi c : ℝ)) *
                (if hc : c = 0 then 0 else
                  letI : Fintype (GaussianChar c) := fintypeGaussianChar hc
                  ∑ χ ∈ (Finset.univ : Finset (GaussianChar c)).filter
                      (fun χ => gIsPrimitive χ ∧ IsEvenChar χ ∧ χ ≠ 1),
                    ‖∑ z' ∈ Ann, b z' * gCharEval χ z'‖)
          ≤ (((gTau g : ℝ) / Real.sqrt (G : ℝ)) * ((gTau h : ℝ) / Real.sqrt (H : ℝ))) *
              ((2 * L) * (600 * (2 * (Q : ℝ) + Real.sqrt (Y : ℝ)) * Real.sqrt (∑ z' ∈ Ann, ‖b z'‖ ^ 2))) :=
            mul_le_mul hphi_lcm hdyad_sum
              (Finset.sum_nonneg fun c _ => mul_nonneg (by positivity) (by
                split_ifs
                · exact le_rfl
                · exact Finset.sum_nonneg fun _ _ => norm_nonneg _))
              (by positivity)
        _ ≤ (((gTau g : ℝ) / Real.sqrt (G : ℝ)) * ((gTau h : ℝ) / Real.sqrt (H : ℝ))) *
              ((2 * L) * (600 * (2 * (Q : ℝ) + Real.sqrt (Y : ℝ)) *
                (C_α * C_β * L * (gTau g : ℝ) * (20 * L) ^ 64 *
                  (2 * Δ ^ (1 / 4 : ℝ) * Real.sqrt (Y : ℝ) + 5 * (Y : ℝ) ^ (3 / 8 : ℝ) + 8 * (Y : ℝ) ^ (1 / 4 : ℝ))))) := by
            gcongr
        _ = (2 * L * 600 * (C_α * C_β * L * (20 * L) ^ 64)) * ((gTau g : ℝ) ^ 2 * (gTau h : ℝ)) *
              (((1 / Real.sqrt (G : ℝ)) * (1 / Real.sqrt (H : ℝ))) *
                ((2 * (Q : ℝ) + Real.sqrt (Y : ℝ)) *
                  (2 * Δ ^ (1 / 4 : ℝ) * Real.sqrt (Y : ℝ) + 5 * (Y : ℝ) ^ (3 / 8 : ℝ) + 8 * (Y : ℝ) ^ (1 / 4 : ℝ)))) :=
            halg1 _
        _ ≤ (2 * L * 600 * (C_α * C_β * L * (20 * L) ^ 64)) * ((gTau g : ℝ) ^ 2 * (gTau h : ℝ)) *
              (16 * ((1 / (G : ℝ)) * (1 / (H : ℝ)) *
                  (Δ ^ (1 / 4 : ℝ) * (X : ℝ) + (Q : ℝ) * Real.sqrt (X : ℝ) * Δ ^ (1 / 4 : ℝ) +
                    (X : ℝ) ^ (7 / 8 : ℝ) + (X : ℝ) ^ (3 / 4 : ℝ)) +
                (1 / (G : ℝ) ^ (1 - (1 / 8 : ℝ))) * (1 / (H : ℝ) ^ (1 - (1 / 8 : ℝ))) * ((Q : ℝ) * (X : ℝ) ^ (3 / 8 : ℝ)) +
                (1 / (G : ℝ) ^ (1 - (1 / 4 : ℝ))) * (1 / (H : ℝ) ^ (1 - (1 / 4 : ℝ))) * ((Q : ℝ) * (X : ℝ) ^ (1 / 4 : ℝ)))) :=
            mul_le_mul_of_nonneg_left h6terms (mul_nonneg (mul_nonneg (by positivity) (mul_nonneg (by positivity) hP64_nn)) (by positivity))
        _ = (16 * (2 * L * 600 * (C_α * C_β * L * (20 * L) ^ 64))) *
              (((gTau g : ℝ) ^ 2 / (G : ℝ)) * ((gTau h : ℝ) / (H : ℝ)) *
                  (Δ ^ (1 / 4 : ℝ) * (X : ℝ) + (Q : ℝ) * Real.sqrt (X : ℝ) * Δ ^ (1 / 4 : ℝ) +
                    (X : ℝ) ^ (7 / 8 : ℝ) + (X : ℝ) ^ (3 / 4 : ℝ)) +
               ((gTau g : ℝ) ^ 2 / (G : ℝ) ^ (1 - (1 / 8 : ℝ))) *
                  ((gTau h : ℝ) / (H : ℝ) ^ (1 - (1 / 8 : ℝ))) * ((Q : ℝ) * (X : ℝ) ^ (3 / 8 : ℝ)) +
               ((gTau g : ℝ) ^ 2 / (G : ℝ) ^ (1 - (1 / 4 : ℝ))) *
                  ((gTau h : ℝ) / (H : ℝ) ^ (1 - (1 / 4 : ℝ))) * ((Q : ℝ) * (X : ℝ) ^ (1 / 4 : ℝ))) :=
            halg2 _
        _ ≤ (40000 * C_α * C_β * (20 * L) ^ 66) * _ :=
            mul_le_mul_of_nonneg_right hconst (by positivity)

/-- Piece 1: Boundary-strip bound summed over all `g, h ≤ Q` and all conductors `1 < gnorm c ≤ Q`. -/
private lemma boundary_strip_total_bound {X Q M_max K_max : ℕ} (hX : 2 ≤ X) (hQ : 1 ≤ Q) (hQX : Q ≤ X)
    {C_α C_β Δ : ℝ} (hCα : 1 ≤ C_α) (hCβ : 1 ≤ C_β) (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 1)
    {α β : GaussianInt → ℂ}
    (hα : ∀ m ∈ gPrimaryBall M_max, ‖α m‖ ≤ C_α * (gTau m : ℝ))
    (hβ : ∀ k ∈ gPrimaryBall K_max, ‖β k‖ ≤ C_β * (Real.log (X : ℝ) + 1))
    (J : ℕ) :
    let R := 1 + Δ
    let L := Real.log (X : ℝ) + 1
    ∑ g ∈ gPrimaryBall Q, ∑ h ∈ gPrimaryBall Q,
      (1 / (gPhi (gPrimaryLcm g h) : ℝ)) *
        ∑ c ∈ (gPrimaryBall Q).filter (fun c => 1 < gnorm c),
          (1 / (gPhi c : ℝ)) *
            (if hc : c = 0 then 0 else
              letI : Fintype (GaussianChar c) := fintypeGaussianChar hc
              ∑ χ ∈ (Finset.univ : Finset (GaussianChar c)).filter
                  (fun χ => gIsPrimitive χ ∧ IsEvenChar χ ∧ χ ≠ 1),
                ‖∑ z' ∈ (gPrimaryBall (X / (gnorm g * gnorm h))).filter
                    (fun z' => ((X / (gnorm g * gnorm h) : ℕ) : ℝ) / R < (gnorm z' : ℝ)),
                  gBoundaryCoeff X M_max K_max α β g h R J z' * gCharEval χ z'‖) ≤
      (10 ^ 8 : ℝ) * C_α * C_β * (20 * L) ^ 74 *
        (Δ ^ (1 / 4 : ℝ) * (X : ℝ) +
          (Q : ℝ) * Real.sqrt (X : ℝ) * Δ ^ (1 / 4 : ℝ) +
          (Q : ℝ) ^ (5 / 4 : ℝ) * (X : ℝ) ^ (3 / 8 : ℝ) +
          (Q : ℝ) ^ (3 / 2 : ℝ) * (X : ℝ) ^ (1 / 4 : ℝ) +
          (X : ℝ) ^ (7 / 8 : ℝ) + (X : ℝ) ^ (3 / 4 : ℝ)) := by
  intro R L
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have hQpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
  have hCα0 : 0 < C_α := by linarith only [hCα]
  have hCβ0 : 0 < C_β := by linarith only [hCβ]
  have hL1 : (1 : ℝ) ≤ L := by dsimp only [L]; linarith only [Real.log_nonneg hX1]
  have h20L1 : (1 : ℝ) ≤ 20 * L := by linarith only [hL1]
  have h20L0 : 0 < 20 * L := by linarith only [h20L1]
  have hlogQ_nn : 0 ≤ 20 * (Real.log (Q : ℝ) + 1) := by
    have hQ1 : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ
    linarith only [Real.log_nonneg hQ1]
  have hlogQ_le : Real.log (Q : ℝ) + 1 ≤ L := by
    dsimp only [L]; linarith only [Real.log_le_log hQpos (by exact_mod_cast hQX : (Q : ℝ) ≤ (X : ℝ))]
  have hper_gh : ∀ g ∈ gPrimaryBall Q, ∀ h ∈ gPrimaryBall Q,
      (1 / (gPhi (gPrimaryLcm g h) : ℝ)) *
        ∑ c ∈ (gPrimaryBall Q).filter (fun c => 1 < gnorm c),
          (1 / (gPhi c : ℝ)) *
            (if hc : c = 0 then 0 else
              letI : Fintype (GaussianChar c) := fintypeGaussianChar hc
              ∑ χ ∈ (Finset.univ : Finset (GaussianChar c)).filter
                  (fun χ => gIsPrimitive χ ∧ IsEvenChar χ ∧ χ ≠ 1),
                ‖∑ z' ∈ (gPrimaryBall (X / (gnorm g * gnorm h))).filter
                    (fun z' => ((X / (gnorm g * gnorm h) : ℕ) : ℝ) / R < (gnorm z' : ℝ)),
                  gBoundaryCoeff X M_max K_max α β g h R J z' * gCharEval χ z'‖) ≤
      (40000 * C_α * C_β * (20 * L) ^ 66) *
        (((gTau g : ℝ) ^ 2 / (gnorm g : ℝ)) * ((gTau h : ℝ) / (gnorm h : ℝ)) *
            (Δ ^ (1 / 4 : ℝ) * (X : ℝ) + (Q : ℝ) * Real.sqrt (X : ℝ) * Δ ^ (1 / 4 : ℝ) +
              (X : ℝ) ^ (7 / 8 : ℝ) + (X : ℝ) ^ (3 / 4 : ℝ)) +
         ((gTau g : ℝ) ^ 2 / (gnorm g : ℝ) ^ (1 - (1 / 8 : ℝ))) *
            ((gTau h : ℝ) / (gnorm h : ℝ) ^ (1 - (1 / 8 : ℝ))) * ((Q : ℝ) * (X : ℝ) ^ (3 / 8 : ℝ)) +
         ((gTau g : ℝ) ^ 2 / (gnorm g : ℝ) ^ (1 - (1 / 4 : ℝ))) *
            ((gTau h : ℝ) / (gnorm h : ℝ) ^ (1 - (1 / 4 : ℝ))) * ((Q : ℝ) * (X : ℝ) ^ (1 / 4 : ℝ))) :=
    fun _ hg _ hh => boundary_strip_per_gh hX hQ hQX hCα hCβ hΔ hΔ1 hα hβ J hg hh
  -- Now sum hper_gh over g, h ∈ gPrimaryBall Q using sum_gTau_pow_div_gnorm_rpow_le
  have hsum_g0 : ∑ g ∈ gPrimaryBall Q, (gTau g : ℝ) ^ 2 / (gnorm g : ℝ) ≤ (20 * L) ^ 4 := by
    have h := sum_gTau_pow_div_gnorm_le 2 hQ
    have h4 : (2 ^ 2 : ℕ) = 4 := by norm_num
    rw [h4] at h
    exact h.trans (pow_le_pow_left₀ hlogQ_nn (by linarith only [hlogQ_le]) 4)
  have hsum_h0 : ∑ h ∈ gPrimaryBall Q, (gTau h : ℝ) / (gnorm h : ℝ) ≤ (20 * L) ^ 2 := by
    have h := sum_gTau_pow_div_gnorm_le 1 hQ
    simp only [pow_one] at h
    exact h.trans (pow_le_pow_left₀ hlogQ_nn (by linarith only [hlogQ_le]) 2)
  have hsum_g18 : ∑ g ∈ gPrimaryBall Q, (gTau g : ℝ) ^ 2 / (gnorm g : ℝ) ^ (1 - (1 / 8 : ℝ)) ≤
      (Q : ℝ) ^ (1 / 8 : ℝ) * (20 * L) ^ 4 := by
    have h := sum_gTau_pow_div_gnorm_rpow_le 2 hQ (by norm_num : (0 : ℝ) ≤ 1 / 8)
    have h4 : (2 ^ 2 : ℕ) = 4 := by norm_num
    rw [h4] at h
    exact h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlogQ_nn (by linarith only [hlogQ_le]) 4) (by positivity))
  have hsum_h18 : ∑ h ∈ gPrimaryBall Q, (gTau h : ℝ) / (gnorm h : ℝ) ^ (1 - (1 / 8 : ℝ)) ≤
      (Q : ℝ) ^ (1 / 8 : ℝ) * (20 * L) ^ 2 := by
    have h := sum_gTau_pow_div_gnorm_rpow_le 1 hQ (by norm_num : (0 : ℝ) ≤ 1 / 8)
    simp only [pow_one] at h
    exact h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlogQ_nn (by linarith only [hlogQ_le]) 2) (by positivity))
  have hsum_g14 : ∑ g ∈ gPrimaryBall Q, (gTau g : ℝ) ^ 2 / (gnorm g : ℝ) ^ (1 - (1 / 4 : ℝ)) ≤
      (Q : ℝ) ^ (1 / 4 : ℝ) * (20 * L) ^ 4 := by
    have h := sum_gTau_pow_div_gnorm_rpow_le 2 hQ (by norm_num : (0 : ℝ) ≤ 1 / 4)
    have h4 : (2 ^ 2 : ℕ) = 4 := by norm_num
    rw [h4] at h
    exact h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlogQ_nn (by linarith only [hlogQ_le]) 4) (by positivity))
  have hsum_h14 : ∑ h ∈ gPrimaryBall Q, (gTau h : ℝ) / (gnorm h : ℝ) ^ (1 - (1 / 4 : ℝ)) ≤
      (Q : ℝ) ^ (1 / 4 : ℝ) * (20 * L) ^ 2 := by
    have h := sum_gTau_pow_div_gnorm_rpow_le 1 hQ (by norm_num : (0 : ℝ) ≤ 1 / 4)
    simp only [pow_one] at h
    exact h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlogQ_nn (by linarith only [hlogQ_le]) 2) (by positivity))
  have hsum_sep : ∀ (f1 f2 : GaussianInt → ℝ) (c : ℝ),
      ∑ g ∈ gPrimaryBall Q, ∑ h ∈ gPrimaryBall Q, f1 g * f2 h * c =
        (∑ g ∈ gPrimaryBall Q, f1 g) * (∑ h ∈ gPrimaryBall Q, f2 h) * c := fun f1 f2 c => by
    simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
  have hQ54 : (Q : ℝ) ^ (1 / 8 : ℝ) * (Q : ℝ) ^ (1 / 8 : ℝ) * (Q : ℝ) = (Q : ℝ) ^ (5 / 4 : ℝ) := by
    rw [← Real.rpow_add hQpos, ← Real.rpow_add_one hQpos.ne']; norm_num
  have hQ32 : (Q : ℝ) ^ (1 / 4 : ℝ) * (Q : ℝ) ^ (1 / 4 : ℝ) * (Q : ℝ) = (Q : ℝ) ^ (3 / 2 : ℝ) := by
    rw [← Real.rpow_add hQpos, ← Real.rpow_add_one hQpos.ne']; norm_num
  calc ∑ g ∈ gPrimaryBall Q, ∑ h ∈ gPrimaryBall Q, _
      ≤ ∑ g ∈ gPrimaryBall Q, ∑ h ∈ gPrimaryBall Q,
          (40000 * C_α * C_β * (20 * L) ^ 66) *
            (((gTau g : ℝ) ^ 2 / (gnorm g : ℝ)) * ((gTau h : ℝ) / (gnorm h : ℝ)) *
                (Δ ^ (1 / 4 : ℝ) * (X : ℝ) + (Q : ℝ) * Real.sqrt (X : ℝ) * Δ ^ (1 / 4 : ℝ) +
                  (X : ℝ) ^ (7 / 8 : ℝ) + (X : ℝ) ^ (3 / 4 : ℝ)) +
             ((gTau g : ℝ) ^ 2 / (gnorm g : ℝ) ^ (1 - (1 / 8 : ℝ))) *
                ((gTau h : ℝ) / (gnorm h : ℝ) ^ (1 - (1 / 8 : ℝ))) * ((Q : ℝ) * (X : ℝ) ^ (3 / 8 : ℝ)) +
             ((gTau g : ℝ) ^ 2 / (gnorm g : ℝ) ^ (1 - (1 / 4 : ℝ))) *
                ((gTau h : ℝ) / (gnorm h : ℝ) ^ (1 - (1 / 4 : ℝ))) * ((Q : ℝ) * (X : ℝ) ^ (1 / 4 : ℝ))) :=
        Finset.sum_le_sum fun g hg => Finset.sum_le_sum fun h hh => hper_gh g hg h hh
    _ = (40000 * C_α * C_β * (20 * L) ^ 66) *
          ((∑ g ∈ gPrimaryBall Q, (gTau g : ℝ) ^ 2 / (gnorm g : ℝ)) *
              (∑ h ∈ gPrimaryBall Q, (gTau h : ℝ) / (gnorm h : ℝ)) *
              (Δ ^ (1 / 4 : ℝ) * (X : ℝ) + (Q : ℝ) * Real.sqrt (X : ℝ) * Δ ^ (1 / 4 : ℝ) +
                (X : ℝ) ^ (7 / 8 : ℝ) + (X : ℝ) ^ (3 / 4 : ℝ)) +
           (∑ g ∈ gPrimaryBall Q, (gTau g : ℝ) ^ 2 / (gnorm g : ℝ) ^ (1 - (1 / 8 : ℝ))) *
              (∑ h ∈ gPrimaryBall Q, (gTau h : ℝ) / (gnorm h : ℝ) ^ (1 - (1 / 8 : ℝ))) *
              ((Q : ℝ) * (X : ℝ) ^ (3 / 8 : ℝ)) +
           (∑ g ∈ gPrimaryBall Q, (gTau g : ℝ) ^ 2 / (gnorm g : ℝ) ^ (1 - (1 / 4 : ℝ))) *
              (∑ h ∈ gPrimaryBall Q, (gTau h : ℝ) / (gnorm h : ℝ) ^ (1 - (1 / 4 : ℝ))) *
              ((Q : ℝ) * (X : ℝ) ^ (1 / 4 : ℝ))) := by
        simp_rw [← Finset.mul_sum, Finset.sum_add_distrib, hsum_sep]
    _ ≤ (40000 * C_α * C_β * (20 * L) ^ 66) *
          (((20 * L) ^ 4 * (20 * L) ^ 2) *
              (Δ ^ (1 / 4 : ℝ) * (X : ℝ) + (Q : ℝ) * Real.sqrt (X : ℝ) * Δ ^ (1 / 4 : ℝ) +
                (X : ℝ) ^ (7 / 8 : ℝ) + (X : ℝ) ^ (3 / 4 : ℝ)) +
           (((Q : ℝ) ^ (1 / 8 : ℝ) * (20 * L) ^ 4) * ((Q : ℝ) ^ (1 / 8 : ℝ) * (20 * L) ^ 2)) *
              ((Q : ℝ) * (X : ℝ) ^ (3 / 8 : ℝ)) +
           (((Q : ℝ) ^ (1 / 4 : ℝ) * (20 * L) ^ 4) * ((Q : ℝ) ^ (1 / 4 : ℝ) * (20 * L) ^ 2)) *
              ((Q : ℝ) * (X : ℝ) ^ (1 / 4 : ℝ))) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have ha : (∑ g ∈ gPrimaryBall Q, (gTau g : ℝ) ^ 2 / (gnorm g : ℝ)) *
            (∑ h ∈ gPrimaryBall Q, (gTau h : ℝ) / (gnorm h : ℝ)) ≤ (20 * L) ^ 4 * (20 * L) ^ 2 :=
          mul_le_mul hsum_g0 hsum_h0 (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
        have hb : (∑ g ∈ gPrimaryBall Q, (gTau g : ℝ) ^ 2 / (gnorm g : ℝ) ^ (1 - (1 / 8 : ℝ))) *
            (∑ h ∈ gPrimaryBall Q, (gTau h : ℝ) / (gnorm h : ℝ) ^ (1 - (1 / 8 : ℝ))) ≤
            ((Q : ℝ) ^ (1 / 8 : ℝ) * (20 * L) ^ 4) * ((Q : ℝ) ^ (1 / 8 : ℝ) * (20 * L) ^ 2) :=
          mul_le_mul hsum_g18 hsum_h18 (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
        have hc : (∑ g ∈ gPrimaryBall Q, (gTau g : ℝ) ^ 2 / (gnorm g : ℝ) ^ (1 - (1 / 4 : ℝ))) *
            (∑ h ∈ gPrimaryBall Q, (gTau h : ℝ) / (gnorm h : ℝ) ^ (1 - (1 / 4 : ℝ))) ≤
            ((Q : ℝ) ^ (1 / 4 : ℝ) * (20 * L) ^ 4) * ((Q : ℝ) ^ (1 / 4 : ℝ) * (20 * L) ^ 2) :=
          mul_le_mul hsum_g14 hsum_h14 (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
        gcongr
    _ = 40000 * C_α * C_β * (20 * L) ^ 72 *
          (Δ ^ (1 / 4 : ℝ) * (X : ℝ) +
            (Q : ℝ) * Real.sqrt (X : ℝ) * Δ ^ (1 / 4 : ℝ) +
            (Q : ℝ) ^ (5 / 4 : ℝ) * (X : ℝ) ^ (3 / 8 : ℝ) +
            (Q : ℝ) ^ (3 / 2 : ℝ) * (X : ℝ) ^ (1 / 4 : ℝ) +
            (X : ℝ) ^ (7 / 8 : ℝ) + (X : ℝ) ^ (3 / 4 : ℝ)) := by
        have hP72 : (20 * L) ^ 66 * ((20 * L) ^ 4 * (20 * L) ^ 2) = (20 * L) ^ 72 := by
          rw [← pow_add, ← pow_add]
        have halg : ∀ p66 p4 p2 : ℝ,
            (40000 * C_α * C_β * p66) *
              ((p4 * p2) *
                  (Δ ^ (1 / 4 : ℝ) * (X : ℝ) + (Q : ℝ) * Real.sqrt (X : ℝ) * Δ ^ (1 / 4 : ℝ) +
                    (X : ℝ) ^ (7 / 8 : ℝ) + (X : ℝ) ^ (3 / 4 : ℝ)) +
               (((Q : ℝ) ^ (1 / 8 : ℝ) * p4) * ((Q : ℝ) ^ (1 / 8 : ℝ) * p2)) *
                  ((Q : ℝ) * (X : ℝ) ^ (3 / 8 : ℝ)) +
               (((Q : ℝ) ^ (1 / 4 : ℝ) * p4) * ((Q : ℝ) ^ (1 / 4 : ℝ) * p2)) *
                  ((Q : ℝ) * (X : ℝ) ^ (1 / 4 : ℝ))) =
            40000 * C_α * C_β * (p66 * (p4 * p2)) *
              (Δ ^ (1 / 4 : ℝ) * (X : ℝ) + (Q : ℝ) * Real.sqrt (X : ℝ) * Δ ^ (1 / 4 : ℝ) +
                ((Q : ℝ) ^ (1 / 8 : ℝ) * (Q : ℝ) ^ (1 / 8 : ℝ) * (Q : ℝ)) * (X : ℝ) ^ (3 / 8 : ℝ) +
                ((Q : ℝ) ^ (1 / 4 : ℝ) * (Q : ℝ) ^ (1 / 4 : ℝ) * (Q : ℝ)) * (X : ℝ) ^ (1 / 4 : ℝ) +
                (X : ℝ) ^ (7 / 8 : ℝ) + (X : ℝ) ^ (3 / 4 : ℝ)) := fun _ _ _ => by ring
        calc (40000 * C_α * C_β * (20 * L) ^ 66) *
              (((20 * L) ^ 4 * (20 * L) ^ 2) *
                  (Δ ^ (1 / 4 : ℝ) * (X : ℝ) + (Q : ℝ) * Real.sqrt (X : ℝ) * Δ ^ (1 / 4 : ℝ) +
                    (X : ℝ) ^ (7 / 8 : ℝ) + (X : ℝ) ^ (3 / 4 : ℝ)) +
               (((Q : ℝ) ^ (1 / 8 : ℝ) * (20 * L) ^ 4) * ((Q : ℝ) ^ (1 / 8 : ℝ) * (20 * L) ^ 2)) *
                  ((Q : ℝ) * (X : ℝ) ^ (3 / 8 : ℝ)) +
               (((Q : ℝ) ^ (1 / 4 : ℝ) * (20 * L) ^ 4) * ((Q : ℝ) ^ (1 / 4 : ℝ) * (20 * L) ^ 2)) *
                  ((Q : ℝ) * (X : ℝ) ^ (1 / 4 : ℝ)))
            = 40000 * C_α * C_β * ((20 * L) ^ 66 * ((20 * L) ^ 4 * (20 * L) ^ 2)) *
                (Δ ^ (1 / 4 : ℝ) * (X : ℝ) + (Q : ℝ) * Real.sqrt (X : ℝ) * Δ ^ (1 / 4 : ℝ) +
                  ((Q : ℝ) ^ (1 / 8 : ℝ) * (Q : ℝ) ^ (1 / 8 : ℝ) * (Q : ℝ)) * (X : ℝ) ^ (3 / 8 : ℝ) +
                  ((Q : ℝ) ^ (1 / 4 : ℝ) * (Q : ℝ) ^ (1 / 4 : ℝ) * (Q : ℝ)) * (X : ℝ) ^ (1 / 4 : ℝ) +
                  (X : ℝ) ^ (7 / 8 : ℝ) + (X : ℝ) ^ (3 / 4 : ℝ)) := halg _ _ _
          _ = _ := by rw [hP72, hQ54, hQ32]
    _ ≤ (10 ^ 8 : ℝ) * C_α * C_β * (20 * L) ^ 74 * _ := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have hpow : (20 * L) ^ 72 ≤ (20 * L) ^ 74 := pow_le_pow_right₀ h20L1 (by norm_num)
        have h4 : (40000 : ℝ) ≤ 10 ^ 8 := by norm_num
        exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h4 hCα0.le) hCβ0.le)
          hpow (pow_nonneg h20L0.le 72) (by positivity)

/-- Piece 2: Separated boxes over large conductors `L₀ < gnorm c ≤ Q`. -/
private lemma separated_large_cond_bound {X Q L₀ M_max K_max : ℕ} (hX : 2 ≤ X) (hQ : 1 ≤ Q) (hQX : Q ≤ X)
    (hL₀ : 1 ≤ L₀)
    {C_α C_β Δ : ℝ} (hCα : 1 ≤ C_α) (hCβ : 1 ≤ C_β) (hΔ : 0 < Δ)
    {α β : GaussianInt → ℂ}
    (hα : ∀ m ∈ gPrimaryBall M_max, ‖α m‖ ≤ C_α * (gTau m : ℝ))
    (hβ : ∀ k ∈ gPrimaryBall K_max, ‖β k‖ ≤ C_β * (Real.log (X : ℝ) + 1))
    (J : ℕ) :
    let R := 1 + Δ
    let L := Real.log (X : ℝ) + 1
    ∑ g ∈ gPrimaryBall Q, ∑ h ∈ gPrimaryBall Q,
      (1 / (gPhi (gPrimaryLcm g h) : ℝ)) *
        ∑ c ∈ (gPrimaryBall Q).filter (fun c => L₀ < gnorm c),
          (1 / (gPhi c : ℝ)) *
            (if hc : c = 0 then 0 else
              letI : Fintype (GaussianChar c) := fintypeGaussianChar hc
              ∑ χ ∈ (Finset.univ : Finset (GaussianChar c)).filter
                  (fun χ => gIsPrimitive χ ∧ IsEvenChar χ ∧ χ ≠ 1),
                ∑ j ∈ Finset.range J,
                  ‖∑ m' ∈ gBoxM M_max (gnorm g) R j, α (primary (g * m')) * gCharEval χ m'‖ *
                  ‖∑ k' ∈ gBoxK K_max (gnorm h) (X / (gnorm g * gnorm h)) R j,
                      β (primary (h * k')) * gCharEval χ k'‖) ≤
      (10 ^ 8 : ℝ) * C_α * C_β * (J : ℝ) * (20 * L) ^ 10 *
        ((Q : ℝ) * Real.sqrt (X : ℝ) + Real.sqrt ((X : ℝ) * (M_max : ℝ)) +
          Real.sqrt ((X : ℝ) * (K_max : ℝ)) + (X : ℝ) / (L₀ : ℝ)) := by
  intro R L
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have hQpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
  have hL₀pos : (0 : ℝ) < (L₀ : ℝ) := by exact_mod_cast (by omega : 0 < L₀)
  have hL1 : (1 : ℝ) ≤ L := by dsimp only [L]; linarith only [Real.log_nonneg hX1]
  have h20L1 : (1 : ℝ) ≤ 20 * L := by linarith only [hL1]
  have hR0 : 0 < R := by dsimp only [R]; linarith only [hΔ]
  have hlogQ_nn : 0 ≤ 20 * (Real.log (Q : ℝ) + 1) := by
    have hQ1 : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ
    linarith only [Real.log_nonneg hQ1]
  have hlogQ_le : Real.log (Q : ℝ) + 1 ≤ L := by
    dsimp only [L]; linarith only [Real.log_le_log hQpos (by exact_mod_cast hQX : (Q : ℝ) ≤ (X : ℝ))]
  have hdyad_cnt : (((Finset.range (Nat.log 2 Q + 1)).filter (fun r => L₀ < 2 * 2 ^ r)).card : ℝ) ≤ 2 * L := by
    have h1 : ((Finset.range (Nat.log 2 Q + 1)).filter (fun r => L₀ < 2 * 2 ^ r)).card ≤ Nat.log 2 Q + 1 :=
      (Finset.card_filter_le _ _).trans (by simp)
    have h2 : (Nat.log 2 Q : ℝ) ≤ Real.log (Q : ℝ) / Real.log 2 := by
      have hpow : (2 : ℝ) ^ Nat.log 2 Q ≤ (Q : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 (by omega : Q ≠ 0)
      have hl := Real.log_le_log (by positivity) hpow
      rw [Real.log_pow] at hl
      exact (le_div_iff₀ (Real.log_pos (by norm_num))).2 hl
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have h2' : Real.exp (1 / 2 : ℝ) ≤ 2 := by
        have h := Real.exp_one_lt_d9
        have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
        nlinarith only [h, hsq, Real.exp_pos (1 / 2 : ℝ)]
      have hl := Real.log_le_log (Real.exp_pos _) h2'
      rwa [Real.log_exp] at hl
    have hdiv : Real.log (Q : ℝ) / Real.log 2 ≤ 2 * Real.log (Q : ℝ) := by
      have hlogQ_nn : 0 ≤ Real.log (Q : ℝ) := Real.log_nonneg (by exact_mod_cast hQ)
      rw [div_le_iff₀ (by linarith only [hlog2])]
      nlinarith only [hlog2, hlogQ_nn]
    have hcast : (((Finset.range (Nat.log 2 Q + 1)).filter (fun r => L₀ < 2 * 2 ^ r)).card : ℝ) ≤
        (Nat.log 2 Q : ℝ) + 1 := by exact_mod_cast h1
    linarith only [hcast, h2, hdiv, hlogQ_le, hL1]
  have hper_gh : ∀ g ∈ gPrimaryBall Q, ∀ h ∈ gPrimaryBall Q,
      (1 / (gPhi (gPrimaryLcm g h) : ℝ)) *
        ∑ c ∈ (gPrimaryBall Q).filter (fun c => L₀ < gnorm c),
          (1 / (gPhi c : ℝ)) *
            (if hc : c = 0 then 0 else
              letI : Fintype (GaussianChar c) := fintypeGaussianChar hc
              ∑ χ ∈ (Finset.univ : Finset (GaussianChar c)).filter
                  (fun χ => gIsPrimitive χ ∧ IsEvenChar χ ∧ χ ≠ 1),
                ∑ j ∈ Finset.range J,
                  ‖∑ m' ∈ gBoxM M_max (gnorm g) R j, α (primary (g * m')) * gCharEval χ m'‖ *
                  ‖∑ k' ∈ gBoxK K_max (gnorm h) (X / (gnorm g * gnorm h)) R j,
                      β (primary (h * k')) * gCharEval χ k'‖) ≤
      ((10 ^ 8 : ℝ) * C_α * C_β * (J : ℝ) * (20 * L) ^ 4) *
        ((gTau g : ℝ) ^ 2 / (gnorm g : ℝ)) * ((gTau h : ℝ) / (gnorm h : ℝ)) *
        ((Q : ℝ) * Real.sqrt (X : ℝ) + Real.sqrt ((X : ℝ) * (M_max : ℝ)) +
          Real.sqrt ((X : ℝ) * (K_max : ℝ)) + (X : ℝ) / (L₀ : ℝ)) := by
    intro g hg h hh
    have hgp := (mem_gPrimaryBall.1 hg).1
    have hhp := (mem_gPrimaryBall.1 hh).1
    have hg0 := isPrimary_ne_zero hgp
    have hh0 := isPrimary_ne_zero hhp
    let G := gnorm g
    let H := gnorm h
    let Y := X / (G * H)
    have hGpos : (0 : ℝ) < (G : ℝ) := by exact_mod_cast (gnorm_pos_iff g).2 hg0
    have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (gnorm_pos_iff h).2 hh0
    have hG1 : (1 : ℝ) ≤ (G : ℝ) := by exact_mod_cast (gnorm_pos_iff g).2 hg0
    have hH1 : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast (gnorm_pos_iff h).2 hh0
    have hY_le_div : (Y : ℝ) ≤ (X : ℝ) / ((G : ℝ) * (H : ℝ)) := by
      rw [le_div_iff₀ (mul_pos hGpos hHpos)]; exact_mod_cast Nat.div_mul_le_self X (G * H)
    -- Swap ∑_c and ∑_j, then bound each j ∈ range J
    have hswap_j :
        ∑ c ∈ (gPrimaryBall Q).filter (fun c => L₀ < gnorm c),
          (1 / (gPhi c : ℝ)) *
            (if hc : c = 0 then 0 else
              letI : Fintype (GaussianChar c) := fintypeGaussianChar hc
              ∑ χ ∈ (Finset.univ : Finset (GaussianChar c)).filter
                  (fun χ => gIsPrimitive χ ∧ IsEvenChar χ ∧ χ ≠ 1),
                ∑ j ∈ Finset.range J,
                  ‖∑ m' ∈ gBoxM M_max G R j, α (primary (g * m')) * gCharEval χ m'‖ *
                  ‖∑ k' ∈ gBoxK K_max H Y R j, β (primary (h * k')) * gCharEval χ k'‖) ≤
        ∑ j ∈ Finset.range J,
          ∑ c ∈ (gPrimaryBall Q).filter (fun c => L₀ < gnorm c),
            (1 / (gPhi c : ℝ)) *
              (if hc : c = 0 then 0 else
                letI : Fintype (GaussianChar c) := fintypeGaussianChar hc
                ∑ χ ∈ (Finset.univ : Finset (GaussianChar c)).filter gIsPrimitive,
                  ‖∑ m' ∈ gBoxM M_max G R j, α (primary (g * m')) * gCharEval χ m'‖ *
                  ‖∑ k' ∈ gBoxK K_max H Y R j, β (primary (h * k')) * gCharEval χ k'‖) := by
      have h1 : ∀ c : GaussianInt,
          (1 / (gPhi c : ℝ)) *
            (if hc : c = 0 then 0 else
              letI : Fintype (GaussianChar c) := fintypeGaussianChar hc
              ∑ χ ∈ (Finset.univ : Finset (GaussianChar c)).filter
                  (fun χ => gIsPrimitive χ ∧ IsEvenChar χ ∧ χ ≠ 1),
                ∑ j ∈ Finset.range J,
                  ‖∑ m' ∈ gBoxM M_max G R j, α (primary (g * m')) * gCharEval χ m'‖ *
                  ‖∑ k' ∈ gBoxK K_max H Y R j, β (primary (h * k')) * gCharEval χ k'‖) ≤
          ∑ j ∈ Finset.range J,
            (1 / (gPhi c : ℝ)) *
              (if hc : c = 0 then 0 else
                letI : Fintype (GaussianChar c) := fintypeGaussianChar hc
                ∑ χ ∈ (Finset.univ : Finset (GaussianChar c)).filter gIsPrimitive,
                  ‖∑ m' ∈ gBoxM M_max G R j, α (primary (g * m')) * gCharEval χ m'‖ *
                  ‖∑ k' ∈ gBoxK K_max H Y R j, β (primary (h * k')) * gCharEval χ k'‖) := by
        intro c; split_ifs with hc
        · simp
        · letI : Fintype (GaussianChar c) := fintypeGaussianChar hc
          rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
          intro χ hχ; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hχ).2.1⟩
      exact (Finset.sum_le_sum fun c _ => h1 c).trans_eq Finset.sum_comm
    have hper_j : ∀ j ∈ Finset.range J,
        ∑ c ∈ (gPrimaryBall Q).filter (fun c => L₀ < gnorm c),
          (1 / (gPhi c : ℝ)) *
            (if hc : c = 0 then 0 else
              letI : Fintype (GaussianChar c) := fintypeGaussianChar hc
              ∑ χ ∈ (Finset.univ : Finset (GaussianChar c)).filter gIsPrimitive,
                ‖∑ m' ∈ gBoxM M_max G R j, α (primary (g * m')) * gCharEval χ m'‖ *
                ‖∑ k' ∈ gBoxK K_max H Y R j, β (primary (h * k')) * gCharEval χ k'‖) ≤
        (10 ^ 8 : ℝ) * C_α * C_β * (20 * L) ^ 4 * (gTau g : ℝ) *
          ((Q : ℝ) * Real.sqrt (Y : ℝ) +
            Real.sqrt ((Y : ℝ) * ((M_max : ℝ) / (G : ℝ))) +
            Real.sqrt ((Y : ℝ) * ((K_max : ℝ) / (H : ℝ))) +
            (Y : ℝ) / (L₀ : ℝ)) := by
      intro j _
      let sM := gBoxM M_max G R j
      let sK := gBoxK K_max H Y R j
      by_cases hemp : sM = ∅ ∨ sK = ∅
      · have hz : ∑ c ∈ (gPrimaryBall Q).filter (fun c => L₀ < gnorm c),
            (1 / (gPhi c : ℝ)) *
              (if hc : c = 0 then 0 else
                letI : Fintype (GaussianChar c) := fintypeGaussianChar hc
                ∑ χ ∈ (Finset.univ : Finset (GaussianChar c)).filter gIsPrimitive,
                  ‖∑ m' ∈ sM, α (primary (g * m')) * gCharEval χ m'‖ *
                  ‖∑ k' ∈ sK, β (primary (h * k')) * gCharEval χ k'‖) = 0 := by
          refine Finset.sum_eq_zero fun c _ => ?_
          split_ifs with hc
          · simp
          · rcases hemp with h0 | h0 <;> simp [h0]
        rw [hz]; positivity
      · push Not at hemp
        have hMne : sM.Nonempty := hemp.1
        have hKne : sK.Nonempty := hemp.2
        let Mj := min (M_max / G) ⌊R ^ (j + 1)⌋₊
        let Kj := min (K_max / H) ⌊(Y : ℝ) / R ^ (j + 1)⌋₊
        have hsM_le : ∀ m' ∈ sM, gnorm m' ≤ Mj := by
          intro m' hm'
          rcases Finset.mem_filter.1 hm' with ⟨hmB, _, hlt⟩
          exact le_min (mem_gPrimaryBall.1 hmB).2 (Nat.le_floor hlt.le)
        have hsK_le : ∀ k' ∈ sK, gnorm k' ≤ Kj := fun k' hk' => (mem_gPrimaryBall.1 hk').2
        have hMj1 : 1 ≤ Mj := by
          rcases hMne with ⟨m0, hm0⟩
          have h1 := (gnorm_pos_iff m0).2 (isPrimary_ne_zero (mem_gPrimaryBall.1 (Finset.mem_filter.1 hm0).1).1)
          exact (Nat.succ_le_of_lt h1).trans (hsM_le m0 hm0)
        have hKj1 : 1 ≤ Kj := by
          rcases hKne with ⟨k0, hk0⟩
          have h1 := (gnorm_pos_iff k0).2 (isPrimary_ne_zero (mem_gPrimaryBall.1 hk0).1)
          exact (Nat.succ_le_of_lt h1).trans (hsK_le k0 hk0)
        have hMj_le_MG : (Mj : ℝ) ≤ (M_max : ℝ) / (G : ℝ) := by
          have h1 : Mj ≤ M_max / G := min_le_left _ _
          have h2 : ((M_max / G : ℕ) : ℝ) ≤ (M_max : ℝ) / (G : ℝ) := by
            rw [le_div_iff₀ hGpos]; exact_mod_cast Nat.div_mul_le_self M_max G
          exact (by exact_mod_cast h1 : (Mj : ℝ) ≤ _).trans h2
        have hKj_le_KH : (Kj : ℝ) ≤ (K_max : ℝ) / (H : ℝ) := by
          have h1 : Kj ≤ K_max / H := min_le_left _ _
          have h2 : ((K_max / H : ℕ) : ℝ) ≤ (K_max : ℝ) / (H : ℝ) := by
            rw [le_div_iff₀ hHpos]; exact_mod_cast Nat.div_mul_le_self K_max H
          exact (by exact_mod_cast h1 : (Kj : ℝ) ≤ _).trans h2
        have hMjKj_le_Y : (Mj : ℝ) * (Kj : ℝ) ≤ (Y : ℝ) := by
          have h1 : (Mj : ℝ) ≤ R ^ (j + 1) :=
            (by exact_mod_cast min_le_right (M_max / G) ⌊R ^ (j + 1)⌋₊ : (Mj : ℝ) ≤ _).trans
              (Nat.floor_le (by positivity))
          have h2 : (Kj : ℝ) ≤ (Y : ℝ) / R ^ (j + 1) :=
            (by exact_mod_cast min_le_right (K_max / H) ⌊(Y : ℝ) / R ^ (j + 1)⌋₊ : (Kj : ℝ) ≤ _).trans
              (Nat.floor_le (by positivity))
          calc (Mj : ℝ) * (Kj : ℝ) ≤ R ^ (j + 1) * ((Y : ℝ) / R ^ (j + 1)) :=
                mul_le_mul h1 h2 (Nat.cast_nonneg _) (by positivity)
            _ = (Y : ℝ) := mul_div_cancel₀ _ (pow_pos hR0 _).ne'
        have hMj_le_X : Mj ≤ X := by
          have h1 : Mj * 1 ≤ Mj * Kj := Nat.mul_le_mul_left Mj hKj1
          have h2 : Mj * Kj ≤ Y := by exact_mod_cast hMjKj_le_Y
          have hYX : Y ≤ X := Nat.div_le_self X (G * H)
          omega
        -- L^2 bounds on α_g and β_h
        have hL2_α : Real.sqrt (∑ m' ∈ sM, ‖α (primary (g * m'))‖ ^ 2) ≤
            C_α * (gTau g : ℝ) * Real.sqrt (Mj : ℝ) * (20 * L) ^ 2 := by
          have hsum_le : ∑ m' ∈ sM, ‖α (primary (g * m'))‖ ^ 2 ≤
              (C_α * (gTau g : ℝ)) ^ 2 * ∑ m' ∈ gPrimaryBall Mj, (gTau m' : ℝ) ^ 2 := by
            calc ∑ m' ∈ sM, ‖α (primary (g * m'))‖ ^ 2
                ≤ ∑ m' ∈ sM, (C_α * (gTau g : ℝ)) ^ 2 * (gTau m' : ℝ) ^ 2 := by
                  refine Finset.sum_le_sum fun m' hm' => ?_
                  rcases mem_gPrimaryBall.1 (Finset.mem_filter.1 hm').1 with ⟨hm'p, hm'M⟩
                  have hm'0 := isPrimary_ne_zero hm'p
                  have hgm_mem : primary (g * m') ∈ gPrimaryBall M_max := by
                    refine mem_gPrimaryBall.2 ⟨isPrimary_primary (mul_ne_zero hg0 hm'0), ?_⟩
                    rw [gnorm_primary, gnorm_mul]
                    exact (Nat.mul_le_mul_left _ hm'M).trans (Nat.mul_div_le M_max G)
                  have h1 := hα _ hgm_mem
                  have htau : (gTau (primary (g * m')) : ℝ) ≤ (gTau g : ℝ) * (gTau m' : ℝ) := by
                    rw [gTau_primary]; exact_mod_cast gTau_mul_le hg0 hm'0
                  calc ‖α (primary (g * m'))‖ ^ 2 ≤ (C_α * ((gTau g : ℝ) * (gTau m' : ℝ))) ^ 2 :=
                        pow_le_pow_left₀ (norm_nonneg _) (h1.trans (mul_le_mul_of_nonneg_left htau (by positivity))) 2
                    _ = (C_α * (gTau g : ℝ)) ^ 2 * (gTau m' : ℝ) ^ 2 := by ring
              _ = (C_α * (gTau g : ℝ)) ^ 2 * ∑ m' ∈ sM, (gTau m' : ℝ) ^ 2 := by rw [← Finset.mul_sum]
              _ ≤ (C_α * (gTau g : ℝ)) ^ 2 * ∑ m' ∈ gPrimaryBall Mj, (gTau m' : ℝ) ^ 2 := by
                  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => sq_nonneg _) (sq_nonneg _)
                  intro m' hm'
                  exact mem_gPrimaryBall.2 ⟨(mem_gPrimaryBall.1 (Finset.mem_filter.1 hm').1).1, hsM_le m' hm'⟩
          have hmom := sum_gTau_sq_le hMj1
          have hlogMj : Real.log (Mj : ℝ) + 1 ≤ L := by
            dsimp only [L]
            have hMjpos : (0 : ℝ) < (Mj : ℝ) := by exact_mod_cast hMj1
            linarith only [Real.log_le_log hMjpos (by exact_mod_cast hMj_le_X : (Mj : ℝ) ≤ (X : ℝ))]
          have htot : ∑ m' ∈ sM, ‖α (primary (g * m'))‖ ^ 2 ≤
              (C_α * (gTau g : ℝ) * Real.sqrt (Mj : ℝ) * (20 * L) ^ 2) ^ 2 := by
            have h4 : (20 * (Real.log (Mj : ℝ) + 1)) ^ 4 ≤ (20 * L) ^ 4 :=
              pow_le_pow_left₀ (by have h1 : (1 : ℝ) ≤ (Mj : ℝ) := (by exact_mod_cast hMj1); linarith only [Real.log_nonneg h1])
                (by linarith only [hlogMj]) 4
            calc ∑ m' ∈ sM, ‖α (primary (g * m'))‖ ^ 2
                ≤ (C_α * (gTau g : ℝ)) ^ 2 * ((Mj : ℝ) * (20 * L) ^ 4) :=
                  hsum_le.trans (mul_le_mul_of_nonneg_left (hmom.trans (mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg _))) (sq_nonneg _))
              _ = (C_α * (gTau g : ℝ)) ^ 2 * (Real.sqrt (Mj : ℝ)) ^ 2 * (20 * L) ^ 4 := by
                  rw [Real.sq_sqrt (Nat.cast_nonneg _)]; ring
              _ = _ := by ring
          calc Real.sqrt (∑ m' ∈ sM, ‖α (primary (g * m'))‖ ^ 2)
              ≤ Real.sqrt ((C_α * (gTau g : ℝ) * Real.sqrt (Mj : ℝ) * (20 * L) ^ 2) ^ 2) := Real.sqrt_le_sqrt htot
            _ = _ := Real.sqrt_sq (by positivity)
        have hL2_β : Real.sqrt (∑ k' ∈ sK, ‖β (primary (h * k'))‖ ^ 2) ≤
            5 * C_β * L * Real.sqrt (Kj : ℝ) := by
          have hsum_le : ∑ k' ∈ sK, ‖β (primary (h * k'))‖ ^ 2 ≤
              20 * (Kj : ℝ) * (C_β * L) ^ 2 := by
            calc ∑ k' ∈ sK, ‖β (primary (h * k'))‖ ^ 2
                ≤ ∑ _k' ∈ sK, (C_β * L) ^ 2 := by
                  refine Finset.sum_le_sum fun k' hk' => ?_
                  rcases mem_gPrimaryBall.1 hk' with ⟨hk'p, hk'K⟩
                  have hhk_mem : primary (h * k') ∈ gPrimaryBall K_max := by
                    refine mem_gPrimaryBall.2 ⟨isPrimary_primary (mul_ne_zero hh0 (isPrimary_ne_zero hk'p)), ?_⟩
                    rw [gnorm_primary, gnorm_mul]
                    exact (Nat.mul_le_mul_left _ (hk'K.trans (min_le_left _ _))).trans (Nat.mul_div_le K_max H)
                  exact pow_le_pow_left₀ (norm_nonneg _) (hβ _ hhk_mem) 2
              _ = (sK.card : ℝ) * (C_β * L) ^ 2 := by simp
              _ ≤ (20 * (Kj : ℝ)) * (C_β * L) ^ 2 :=
                  mul_le_mul_of_nonneg_right (card_gPrimaryBall_le_20 Kj) (sq_nonneg _)
          have htot : ∑ k' ∈ sK, ‖β (primary (h * k'))‖ ^ 2 ≤ (5 * C_β * L * Real.sqrt (Kj : ℝ)) ^ 2 := by
            have hsq : (5 * C_β * L * Real.sqrt (Kj : ℝ)) ^ 2 = 25 * (Kj : ℝ) * (C_β * L) ^ 2 := by
              rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; ring
            have hnn : 0 ≤ (Kj : ℝ) * (C_β * L) ^ 2 := by positivity
            linarith only [hsum_le, hsq, hnn]
          calc Real.sqrt (∑ k' ∈ sK, ‖β (primary (h * k'))‖ ^ 2)
              ≤ Real.sqrt ((5 * C_β * L * Real.sqrt (Kj : ℝ)) ^ 2) := Real.sqrt_le_sqrt htot
            _ = _ := Real.sqrt_sq (by positivity)
        -- Apply dyadic_bilinear_large_sieve over dyadic blocks 2^r > L₀ / 2
        refine (sum_over_dyadic_blocks hQ hL₀ _ fun c => by
          refine mul_nonneg (by positivity) ?_
          split_ifs
          · exact le_rfl
          · exact Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)).trans ?_
        calc ∑ r ∈ (Finset.range (Nat.log 2 Q + 1)).filter (fun r => L₀ < 2 * 2 ^ r),
              ∑ c ∈ (gPrimaryBall (2 * 2 ^ r)).filter (fun c => 2 ^ r < gnorm c),
                (1 / (gPhi c : ℝ)) *
                  (if hc : c = 0 then 0 else
                    letI : Fintype (GaussianChar c) := fintypeGaussianChar hc
                    ∑ χ ∈ (Finset.univ : Finset (GaussianChar c)).filter gIsPrimitive,
                      ‖∑ m' ∈ sM, α (primary (g * m')) * gCharEval χ m'‖ *
                      ‖∑ k' ∈ sK, β (primary (h * k')) * gCharEval χ k'‖)
            ≤ ∑ _r ∈ (Finset.range (Nat.log 2 Q + 1)).filter (fun r => L₀ < 2 * 2 ^ r),
                (7000 * (4 * (Q : ℝ) + 2 * Real.sqrt (Mj : ℝ) + 2 * Real.sqrt (Kj : ℝ) +
                    2 * Real.sqrt ((Mj : ℝ) * (Kj : ℝ)) / (L₀ : ℝ)) *
                  (C_α * (gTau g : ℝ) * Real.sqrt (Mj : ℝ) * (20 * L) ^ 2) *
                  (5 * C_β * L * Real.sqrt (Kj : ℝ))) := by
              refine Finset.sum_le_sum fun r hr => ?_
              have h2r_le : 2 ^ r ≤ Q := (Nat.pow_le_pow_right (by norm_num)
                (Nat.lt_succ_iff.1 (Finset.mem_range.1 (Finset.mem_filter.1 hr).1))).trans
                (Nat.pow_log_le_self 2 (by omega : Q ≠ 0))
              have h2r_gt : L₀ < 2 * 2 ^ r := (Finset.mem_filter.1 hr).2
              have h2r_pos : (0 : ℝ) < ((2 ^ r : ℕ) : ℝ) := by positivity
              have hls := dyadic_bilinear_large_sieve (2 ^ r) Mj Kj
                (Nat.one_le_pow r 2 (by norm_num)) hMj1 hKj1 sM sK hsM_le hsK_le
                (fun m' => α (primary (g * m'))) (fun k' => β (primary (h * k')))
              have hfac : (7000 / ((2 ^ r : ℕ) : ℝ)) *
                  Real.sqrt (((2 * ((2 ^ r : ℕ) : ℝ)) ^ 2 + (Mj : ℝ)) * ((2 * ((2 ^ r : ℕ) : ℝ)) ^ 2 + (Kj : ℝ))) ≤
                  7000 * (4 * (Q : ℝ) + 2 * Real.sqrt (Mj : ℝ) + 2 * Real.sqrt (Kj : ℝ) +
                    2 * Real.sqrt ((Mj : ℝ) * (Kj : ℝ)) / (L₀ : ℝ)) := by
                rw [Real.sqrt_mul (by positivity)]
                have hsq1 : Real.sqrt ((2 * ((2 ^ r : ℕ) : ℝ)) ^ 2 + (Mj : ℝ)) ≤
                    2 * ((2 ^ r : ℕ) : ℝ) + Real.sqrt (Mj : ℝ) := by
                  have hsq : (2 * ((2 ^ r : ℕ) : ℝ)) ^ 2 + (Mj : ℝ) ≤ (2 * ((2 ^ r : ℕ) : ℝ) + Real.sqrt (Mj : ℝ)) ^ 2 := by
                    have := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) Mj)
                    nlinarith only [this, h2r_pos, Real.sqrt_nonneg (Mj : ℝ)]
                  calc _ ≤ Real.sqrt ((2 * ((2 ^ r : ℕ) : ℝ) + Real.sqrt (Mj : ℝ)) ^ 2) := Real.sqrt_le_sqrt hsq
                    _ = _ := Real.sqrt_sq (by positivity)
                have hsq2 : Real.sqrt ((2 * ((2 ^ r : ℕ) : ℝ)) ^ 2 + (Kj : ℝ)) ≤
                    2 * ((2 ^ r : ℕ) : ℝ) + Real.sqrt (Kj : ℝ) := by
                  have hsq : (2 * ((2 ^ r : ℕ) : ℝ)) ^ 2 + (Kj : ℝ) ≤ (2 * ((2 ^ r : ℕ) : ℝ) + Real.sqrt (Kj : ℝ)) ^ 2 := by
                    have := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) Kj)
                    nlinarith only [this, h2r_pos, Real.sqrt_nonneg (Kj : ℝ)]
                  calc _ ≤ Real.sqrt ((2 * ((2 ^ r : ℕ) : ℝ) + Real.sqrt (Kj : ℝ)) ^ 2) := Real.sqrt_le_sqrt hsq
                    _ = _ := Real.sqrt_sq (by positivity)
                have h2rQ : ((2 ^ r : ℕ) : ℝ) ≤ (Q : ℝ) := by exact_mod_cast h2r_le
                have hinv : 1 / ((2 ^ r : ℕ) : ℝ) ≤ 2 / (L₀ : ℝ) := by
                  rw [div_le_div_iff₀ h2r_pos hL₀pos, one_mul]
                  have : (L₀ : ℝ) ≤ 2 * ((2 ^ r : ℕ) : ℝ) := by exact_mod_cast h2r_gt.le
                  linarith only [this]
                calc (7000 / ((2 ^ r : ℕ) : ℝ)) *
                      (Real.sqrt ((2 * ((2 ^ r : ℕ) : ℝ)) ^ 2 + (Mj : ℝ)) *
                       Real.sqrt ((2 * ((2 ^ r : ℕ) : ℝ)) ^ 2 + (Kj : ℝ)))
                    ≤ (7000 / ((2 ^ r : ℕ) : ℝ)) *
                        ((2 * ((2 ^ r : ℕ) : ℝ) + Real.sqrt (Mj : ℝ)) *
                         (2 * ((2 ^ r : ℕ) : ℝ) + Real.sqrt (Kj : ℝ))) :=
                      mul_le_mul_of_nonneg_left
                        (mul_le_mul hsq1 hsq2 (Real.sqrt_nonneg _) (by positivity)) (by positivity)
                  _ = 7000 * (4 * ((2 ^ r : ℕ) : ℝ) + 2 * Real.sqrt (Mj : ℝ) + 2 * Real.sqrt (Kj : ℝ) +
                        (Real.sqrt (Mj : ℝ) * Real.sqrt (Kj : ℝ)) * (1 / ((2 ^ r : ℕ) : ℝ))) := by
                      field_simp [h2r_pos.ne']; ring
                  _ ≤ 7000 * (4 * (Q : ℝ) + 2 * Real.sqrt (Mj : ℝ) + 2 * Real.sqrt (Kj : ℝ) +
                        Real.sqrt ((Mj : ℝ) * (Kj : ℝ)) * (2 / (L₀ : ℝ))) := by
                      rw [Real.sqrt_mul (Nat.cast_nonneg _)]
                      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
                      have hm1 : 4 * ((2 ^ r : ℕ) : ℝ) ≤ 4 * (Q : ℝ) := by linarith only [h2rQ]
                      have hm2 := mul_le_mul_of_nonneg_left hinv
                        (mul_nonneg (Real.sqrt_nonneg (Mj : ℝ)) (Real.sqrt_nonneg (Kj : ℝ)))
                      linarith only [hm1, hm2]
                  _ = 7000 * (4 * (Q : ℝ) + 2 * Real.sqrt (Mj : ℝ) + 2 * Real.sqrt (Kj : ℝ) +
                        2 * Real.sqrt ((Mj : ℝ) * (Kj : ℝ)) / (L₀ : ℝ)) := by ring
              calc _ ≤ (7000 / ((2 ^ r : ℕ) : ℝ)) *
                      Real.sqrt (((2 * ((2 ^ r : ℕ) : ℝ)) ^ 2 + (Mj : ℝ)) * ((2 * ((2 ^ r : ℕ) : ℝ)) ^ 2 + (Kj : ℝ))) *
                      Real.sqrt (∑ m' ∈ sM, ‖α (primary (g * m'))‖ ^ 2) *
                      Real.sqrt (∑ k' ∈ sK, ‖β (primary (h * k'))‖ ^ 2) := hls
                _ ≤ _ := by gcongr
          _ = (((Finset.range (Nat.log 2 Q + 1)).filter (fun r => L₀ < 2 * 2 ^ r)).card : ℝ) *
                (7000 * (4 * (Q : ℝ) + 2 * Real.sqrt (Mj : ℝ) + 2 * Real.sqrt (Kj : ℝ) +
                    2 * Real.sqrt ((Mj : ℝ) * (Kj : ℝ)) / (L₀ : ℝ)) *
                  (C_α * (gTau g : ℝ) * Real.sqrt (Mj : ℝ) * (20 * L) ^ 2) *
                  (5 * C_β * L * Real.sqrt (Kj : ℝ))) := by simp
          _ ≤ (2 * L) * (7000 * (4 * (Q : ℝ) + 2 * Real.sqrt (Mj : ℝ) + 2 * Real.sqrt (Kj : ℝ) +
                    2 * Real.sqrt ((Mj : ℝ) * (Kj : ℝ)) / (L₀ : ℝ)) *
                  (C_α * (gTau g : ℝ) * Real.sqrt (Mj : ℝ) * (20 * L) ^ 2) *
                  (5 * C_β * L * Real.sqrt (Kj : ℝ))) :=
              mul_le_mul_of_nonneg_right hdyad_cnt (by positivity)
          _ ≤ (10 ^ 8 : ℝ) * C_α * C_β * (20 * L) ^ 4 * (gTau g : ℝ) *
                ((Q : ℝ) * Real.sqrt (Y : ℝ) +
                  Real.sqrt ((Y : ℝ) * ((M_max : ℝ) / (G : ℝ))) +
                  Real.sqrt ((Y : ℝ) * ((K_max : ℝ) / (H : ℝ))) +
                  (Y : ℝ) / (L₀ : ℝ)) := by
              have hsqMK : Real.sqrt (Mj : ℝ) * Real.sqrt (Kj : ℝ) ≤ Real.sqrt (Y : ℝ) := by
                rw [← Real.sqrt_mul (Nat.cast_nonneg _)]; exact Real.sqrt_le_sqrt hMjKj_le_Y
              have hM_le : Real.sqrt (Mj : ℝ) ≤ Real.sqrt ((M_max : ℝ) / (G : ℝ)) := Real.sqrt_le_sqrt hMj_le_MG
              have hK_le : Real.sqrt (Kj : ℝ) ≤ Real.sqrt ((K_max : ℝ) / (H : ℝ)) := Real.sqrt_le_sqrt hKj_le_KH
              have h4 : (4 * (Q : ℝ) + 2 * Real.sqrt (Mj : ℝ) + 2 * Real.sqrt (Kj : ℝ) +
                  2 * Real.sqrt ((Mj : ℝ) * (Kj : ℝ)) / (L₀ : ℝ)) *
                  (Real.sqrt (Mj : ℝ) * Real.sqrt (Kj : ℝ)) ≤
                  4 * ((Q : ℝ) * Real.sqrt (Y : ℝ) +
                    Real.sqrt ((Y : ℝ) * ((M_max : ℝ) / (G : ℝ))) +
                    Real.sqrt ((Y : ℝ) * ((K_max : ℝ) / (H : ℝ))) +
                    (Y : ℝ) / (L₀ : ℝ)) := by
                have hA : Real.sqrt (Mj : ℝ) * (Real.sqrt (Mj : ℝ) * Real.sqrt (Kj : ℝ)) ≤
                    Real.sqrt ((Y : ℝ) * ((M_max : ℝ) / (G : ℝ))) := by
                  rw [Real.sqrt_mul (Nat.cast_nonneg _), mul_comm (Real.sqrt (Y : ℝ))]
                  exact mul_le_mul hM_le hsqMK (by positivity) (Real.sqrt_nonneg _)
                have hB : Real.sqrt (Kj : ℝ) * (Real.sqrt (Mj : ℝ) * Real.sqrt (Kj : ℝ)) ≤
                    Real.sqrt ((Y : ℝ) * ((K_max : ℝ) / (H : ℝ))) := by
                  rw [Real.sqrt_mul (Nat.cast_nonneg _), mul_comm (Real.sqrt (Y : ℝ))]
                  exact mul_le_mul hK_le hsqMK (by positivity) (Real.sqrt_nonneg _)
                have hC : (Real.sqrt ((Mj : ℝ) * (Kj : ℝ)) / (L₀ : ℝ)) *
                    (Real.sqrt (Mj : ℝ) * Real.sqrt (Kj : ℝ)) ≤ (Y : ℝ) / (L₀ : ℝ) := by
                  rw [← Real.sqrt_mul (Nat.cast_nonneg _), div_mul_eq_mul_div,
                    Real.mul_self_sqrt (by positivity)]
                  exact div_le_div_of_nonneg_right hMjKj_le_Y hL₀pos.le
                have hC2 : (2 * Real.sqrt ((Mj : ℝ) * (Kj : ℝ)) / (L₀ : ℝ)) *
                    (Real.sqrt (Mj : ℝ) * Real.sqrt (Kj : ℝ)) ≤ 2 * ((Y : ℝ) / (L₀ : ℝ)) := by
                  rw [mul_div_assoc]; linarith only [hC]
                have hQ1 : (Q : ℝ) * (Real.sqrt (Mj : ℝ) * Real.sqrt (Kj : ℝ)) ≤ (Q : ℝ) * Real.sqrt (Y : ℝ) :=
                  mul_le_mul_of_nonneg_left hsqMK hQpos.le
                have hnn : 0 ≤ Real.sqrt ((Y : ℝ) * ((M_max : ℝ) / (G : ℝ))) +
                    Real.sqrt ((Y : ℝ) * ((K_max : ℝ) / (H : ℝ))) + (Y : ℝ) / (L₀ : ℝ) := by positivity
                nlinarith only [hA, hB, hC2, hQ1, hnn, hQpos, Real.sqrt_nonneg (Y : ℝ)]
              have hcoeff : 4 * (2 * L * 7000 * (C_α * (gTau g : ℝ) * (20 * L) ^ 2) * (5 * C_β * L)) ≤
                  (10 ^ 8 : ℝ) * C_α * C_β * (20 * L) ^ 4 * (gTau g : ℝ) := by
                have hL2 : L ^ 2 ≤ (20 * L) ^ 2 := by nlinarith only [hL1]
                calc 4 * (2 * L * 7000 * (C_α * (gTau g : ℝ) * (20 * L) ^ 2) * (5 * C_β * L))
                    = 280000 * C_α * C_β * (L ^ 2 * (20 * L) ^ 2) * (gTau g : ℝ) := by ring
                  _ ≤ 280000 * C_α * C_β * ((20 * L) ^ 2 * (20 * L) ^ 2) * (gTau g : ℝ) := by gcongr
                  _ = 280000 * C_α * C_β * (20 * L) ^ 4 * (gTau g : ℝ) := by ring
                  _ ≤ (10 ^ 8 : ℝ) * C_α * C_β * (20 * L) ^ 4 * (gTau g : ℝ) := by
                      have hnn : 0 ≤ C_α * C_β * (20 * L) ^ 4 * (gTau g : ℝ) := by positivity
                      nlinarith only [hnn]
              calc (2 * L) * (7000 * (4 * (Q : ℝ) + 2 * Real.sqrt (Mj : ℝ) + 2 * Real.sqrt (Kj : ℝ) +
                      2 * Real.sqrt ((Mj : ℝ) * (Kj : ℝ)) / (L₀ : ℝ)) *
                    (C_α * (gTau g : ℝ) * Real.sqrt (Mj : ℝ) * (20 * L) ^ 2) *
                    (5 * C_β * L * Real.sqrt (Kj : ℝ)))
                  = (2 * L * 7000 * (C_α * (gTau g : ℝ) * (20 * L) ^ 2) * (5 * C_β * L)) *
                      ((4 * (Q : ℝ) + 2 * Real.sqrt (Mj : ℝ) + 2 * Real.sqrt (Kj : ℝ) +
                        2 * Real.sqrt ((Mj : ℝ) * (Kj : ℝ)) / (L₀ : ℝ)) *
                       (Real.sqrt (Mj : ℝ) * Real.sqrt (Kj : ℝ))) := by ring
                _ ≤ (2 * L * 7000 * (C_α * (gTau g : ℝ) * (20 * L) ^ 2) * (5 * C_β * L)) *
                      (4 * ((Q : ℝ) * Real.sqrt (Y : ℝ) +
                        Real.sqrt ((Y : ℝ) * ((M_max : ℝ) / (G : ℝ))) +
                        Real.sqrt ((Y : ℝ) * ((K_max : ℝ) / (H : ℝ))) +
                        (Y : ℝ) / (L₀ : ℝ))) :=
                    mul_le_mul_of_nonneg_left h4 (by positivity)
                _ = (4 * (2 * L * 7000 * (C_α * (gTau g : ℝ) * (20 * L) ^ 2) * (5 * C_β * L))) * _ := by ring
                _ ≤ _ := mul_le_mul_of_nonneg_right hcoeff (by positivity)
    -- Combine hphi_lcm and sum over j < J
    have hphi_lcm : (1 : ℝ) / (gPhi (gPrimaryLcm g h) : ℝ) ≤
        ((gTau g : ℝ) / Real.sqrt (G : ℝ)) * ((gTau h : ℝ) / Real.sqrt (H : ℝ)) := by
      have h1 : (1 : ℝ) / (gPhi (gPrimaryLcm g h) : ℝ) ≤ 1 / Real.sqrt ((gPhi g : ℝ) * (gPhi h : ℝ)) :=
        div_le_div_of_nonneg_left zero_le_one
          (Real.sqrt_pos.2 (mul_pos (by exact_mod_cast gPhi_pos hg0) (by exact_mod_cast gPhi_pos hh0)))
          (sqrt_gPhi_mul_le_gPhi_gPrimaryLcm hg0 hh0)
      rw [Real.sqrt_mul (Nat.cast_nonneg _), ← one_div_mul_one_div] at h1
      exact h1.trans (mul_le_mul (inv_sqrt_gPhi_le hg0) (inv_sqrt_gPhi_le hh0) (by positivity) (by positivity))
    have hGH_div :
        ((1 / Real.sqrt (G : ℝ)) * (1 / Real.sqrt (H : ℝ))) *
          ((Q : ℝ) * Real.sqrt (Y : ℝ) +
            Real.sqrt ((Y : ℝ) * ((M_max : ℝ) / (G : ℝ))) +
            Real.sqrt ((Y : ℝ) * ((K_max : ℝ) / (H : ℝ))) +
            (Y : ℝ) / (L₀ : ℝ)) ≤
        ((1 / (G : ℝ)) * (1 / (H : ℝ))) *
          ((Q : ℝ) * Real.sqrt (X : ℝ) + Real.sqrt ((X : ℝ) * (M_max : ℝ)) +
            Real.sqrt ((X : ℝ) * (K_max : ℝ)) + (X : ℝ) / (L₀ : ℝ)) := by
      have hsqY : Real.sqrt (Y : ℝ) ≤ Real.sqrt (X : ℝ) / (Real.sqrt (G : ℝ) * Real.sqrt (H : ℝ)) := by
        calc Real.sqrt (Y : ℝ) ≤ Real.sqrt ((X : ℝ) / ((G : ℝ) * (H : ℝ))) := Real.sqrt_le_sqrt hY_le_div
          _ = Real.sqrt (X : ℝ) / (Real.sqrt (G : ℝ) * Real.sqrt (H : ℝ)) := by
              rw [Real.sqrt_div hXpos.le, Real.sqrt_mul hGpos.le]
      have h1G : (1 : ℝ) / Real.sqrt (G : ℝ) ≤ 1 := div_le_one_of_le₀ (Real.one_le_sqrt.2 hG1) (Real.sqrt_nonneg _)
      have h1H : (1 : ℝ) / Real.sqrt (H : ℝ) ≤ 1 := div_le_one_of_le₀ (Real.one_le_sqrt.2 hH1) (Real.sqrt_nonneg _)
      have ht1 : (1 / Real.sqrt (G : ℝ)) * (1 / Real.sqrt (H : ℝ)) * ((Q : ℝ) * Real.sqrt (Y : ℝ)) ≤
          (1 / (G : ℝ)) * (1 / (H : ℝ)) * ((Q : ℝ) * Real.sqrt (X : ℝ)) := by
        calc _ ≤ (1 / Real.sqrt (G : ℝ)) * (1 / Real.sqrt (H : ℝ)) *
              ((Q : ℝ) * (Real.sqrt (X : ℝ) / (Real.sqrt (G : ℝ) * Real.sqrt (H : ℝ)))) := by gcongr
          _ = (1 / (Real.sqrt (G : ℝ) * Real.sqrt (G : ℝ))) * (1 / (Real.sqrt (H : ℝ) * Real.sqrt (H : ℝ))) *
                ((Q : ℝ) * Real.sqrt (X : ℝ)) := by ring
          _ = _ := by rw [Real.mul_self_sqrt hGpos.le, Real.mul_self_sqrt hHpos.le]
      have ht2 : (1 / Real.sqrt (G : ℝ)) * (1 / Real.sqrt (H : ℝ)) * Real.sqrt ((Y : ℝ) * ((M_max : ℝ) / (G : ℝ))) ≤
          (1 / (G : ℝ)) * (1 / (H : ℝ)) * Real.sqrt ((X : ℝ) * (M_max : ℝ)) := by
        rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_div (Nat.cast_nonneg _)]
        calc (1 / Real.sqrt (G : ℝ)) * (1 / Real.sqrt (H : ℝ)) *
              (Real.sqrt (Y : ℝ) * (Real.sqrt (M_max : ℝ) / Real.sqrt (G : ℝ)))
            ≤ (1 / Real.sqrt (G : ℝ)) * (1 / Real.sqrt (H : ℝ)) *
                ((Real.sqrt (X : ℝ) / (Real.sqrt (G : ℝ) * Real.sqrt (H : ℝ))) *
                 (Real.sqrt (M_max : ℝ) / Real.sqrt (G : ℝ))) := by gcongr
          _ = (1 / Real.sqrt (G : ℝ)) * (1 / (Real.sqrt (G : ℝ) * Real.sqrt (G : ℝ))) *
                (1 / (Real.sqrt (H : ℝ) * Real.sqrt (H : ℝ))) * (Real.sqrt (X : ℝ) * Real.sqrt (M_max : ℝ)) := by ring
          _ = (1 / Real.sqrt (G : ℝ)) * ((1 / (G : ℝ)) * (1 / (H : ℝ)) * Real.sqrt ((X : ℝ) * (M_max : ℝ))) := by
              rw [Real.mul_self_sqrt hGpos.le, Real.mul_self_sqrt hHpos.le, ← Real.sqrt_mul hXpos.le]; ring
          _ ≤ 1 * ((1 / (G : ℝ)) * (1 / (H : ℝ)) * Real.sqrt ((X : ℝ) * (M_max : ℝ))) :=
              mul_le_mul_of_nonneg_right h1G (by positivity)
          _ = _ := one_mul _
      have ht3 : (1 / Real.sqrt (G : ℝ)) * (1 / Real.sqrt (H : ℝ)) * Real.sqrt ((Y : ℝ) * ((K_max : ℝ) / (H : ℝ))) ≤
          (1 / (G : ℝ)) * (1 / (H : ℝ)) * Real.sqrt ((X : ℝ) * (K_max : ℝ)) := by
        rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_div (Nat.cast_nonneg _)]
        calc (1 / Real.sqrt (G : ℝ)) * (1 / Real.sqrt (H : ℝ)) *
              (Real.sqrt (Y : ℝ) * (Real.sqrt (K_max : ℝ) / Real.sqrt (H : ℝ)))
            ≤ (1 / Real.sqrt (G : ℝ)) * (1 / Real.sqrt (H : ℝ)) *
                ((Real.sqrt (X : ℝ) / (Real.sqrt (G : ℝ) * Real.sqrt (H : ℝ))) *
                 (Real.sqrt (K_max : ℝ) / Real.sqrt (H : ℝ))) := by gcongr
          _ = (1 / Real.sqrt (H : ℝ)) * (1 / (Real.sqrt (G : ℝ) * Real.sqrt (G : ℝ))) *
                (1 / (Real.sqrt (H : ℝ) * Real.sqrt (H : ℝ))) * (Real.sqrt (X : ℝ) * Real.sqrt (K_max : ℝ)) := by ring
          _ = (1 / Real.sqrt (H : ℝ)) * ((1 / (G : ℝ)) * (1 / (H : ℝ)) * Real.sqrt ((X : ℝ) * (K_max : ℝ))) := by
              rw [Real.mul_self_sqrt hGpos.le, Real.mul_self_sqrt hHpos.le, ← Real.sqrt_mul hXpos.le]; ring
          _ ≤ 1 * ((1 / (G : ℝ)) * (1 / (H : ℝ)) * Real.sqrt ((X : ℝ) * (K_max : ℝ))) :=
              mul_le_mul_of_nonneg_right h1H (by positivity)
          _ = _ := one_mul _
      have ht4 : (1 / Real.sqrt (G : ℝ)) * (1 / Real.sqrt (H : ℝ)) * ((Y : ℝ) / (L₀ : ℝ)) ≤
          (1 / (G : ℝ)) * (1 / (H : ℝ)) * ((X : ℝ) / (L₀ : ℝ)) := by
        calc (1 / Real.sqrt (G : ℝ)) * (1 / Real.sqrt (H : ℝ)) * ((Y : ℝ) / (L₀ : ℝ))
            ≤ (1 * 1) * (((X : ℝ) / ((G : ℝ) * (H : ℝ))) / (L₀ : ℝ)) :=
              mul_le_mul (mul_le_mul h1G h1H (by positivity) zero_le_one)
                (div_le_div_of_nonneg_right hY_le_div hL₀pos.le) (by positivity) (by norm_num)
          _ = (1 / (G : ℝ)) * (1 / (H : ℝ)) * ((X : ℝ) / (L₀ : ℝ)) := by ring
      linarith only [ht1, ht2, ht3, ht4]
    have hsum_j :
        ∑ c ∈ (gPrimaryBall Q).filter (fun c => L₀ < gnorm c),
          (1 / (gPhi c : ℝ)) *
            (if hc : c = 0 then 0 else
              letI : Fintype (GaussianChar c) := fintypeGaussianChar hc
              ∑ χ ∈ (Finset.univ : Finset (GaussianChar c)).filter
                  (fun χ => gIsPrimitive χ ∧ IsEvenChar χ ∧ χ ≠ 1),
                ∑ j ∈ Finset.range J,
                  ‖∑ m' ∈ gBoxM M_max G R j, α (primary (g * m')) * gCharEval χ m'‖ *
                  ‖∑ k' ∈ gBoxK K_max H Y R j, β (primary (h * k')) * gCharEval χ k'‖) ≤
        (J : ℝ) * ((10 ^ 8 : ℝ) * C_α * C_β * (20 * L) ^ 4 * (gTau g : ℝ) *
          ((Q : ℝ) * Real.sqrt (Y : ℝ) +
            Real.sqrt ((Y : ℝ) * ((M_max : ℝ) / (G : ℝ))) +
            Real.sqrt ((Y : ℝ) * ((K_max : ℝ) / (H : ℝ))) +
            (Y : ℝ) / (L₀ : ℝ))) := by
      refine hswap_j.trans ((Finset.sum_le_sum hper_j).trans_eq ?_)
      simp
    calc _ ≤ (((gTau g : ℝ) / Real.sqrt (G : ℝ)) * ((gTau h : ℝ) / Real.sqrt (H : ℝ))) *
              ((J : ℝ) * ((10 ^ 8 : ℝ) * C_α * C_β * (20 * L) ^ 4 * (gTau g : ℝ) *
                ((Q : ℝ) * Real.sqrt (Y : ℝ) +
                  Real.sqrt ((Y : ℝ) * ((M_max : ℝ) / (G : ℝ))) +
                  Real.sqrt ((Y : ℝ) * ((K_max : ℝ) / (H : ℝ))) +
                  (Y : ℝ) / (L₀ : ℝ)))) :=
          mul_le_mul hphi_lcm hsum_j
            (Finset.sum_nonneg fun c _ => mul_nonneg (by positivity) (by
              split_ifs
              · exact le_rfl
              · exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)))
            (by positivity)
      _ = ((10 ^ 8 : ℝ) * C_α * C_β * (J : ℝ) * (20 * L) ^ 4 * ((gTau g : ℝ) ^ 2 * (gTau h : ℝ))) *
            (((1 / Real.sqrt (G : ℝ)) * (1 / Real.sqrt (H : ℝ))) *
              ((Q : ℝ) * Real.sqrt (Y : ℝ) +
                Real.sqrt ((Y : ℝ) * ((M_max : ℝ) / (G : ℝ))) +
                Real.sqrt ((Y : ℝ) * ((K_max : ℝ) / (H : ℝ))) +
                (Y : ℝ) / (L₀ : ℝ))) := by ring
      _ ≤ ((10 ^ 8 : ℝ) * C_α * C_β * (J : ℝ) * (20 * L) ^ 4 * ((gTau g : ℝ) ^ 2 * (gTau h : ℝ))) *
            (((1 / (G : ℝ)) * (1 / (H : ℝ))) *
              ((Q : ℝ) * Real.sqrt (X : ℝ) + Real.sqrt ((X : ℝ) * (M_max : ℝ)) +
                Real.sqrt ((X : ℝ) * (K_max : ℝ)) + (X : ℝ) / (L₀ : ℝ))) :=
          mul_le_mul_of_nonneg_left hGH_div (by positivity)
      _ = _ := by ring
  -- Sum over g, h ∈ gPrimaryBall Q
  have hsum_g0 : ∑ g ∈ gPrimaryBall Q, (gTau g : ℝ) ^ 2 / (gnorm g : ℝ) ≤ (20 * L) ^ 4 := by
    have h := sum_gTau_pow_div_gnorm_le 2 hQ
    have h4 : (2 ^ 2 : ℕ) = 4 := by norm_num
    rw [h4] at h
    exact h.trans (pow_le_pow_left₀ hlogQ_nn (by linarith only [hlogQ_le]) 4)
  have hsum_h0 : ∑ h ∈ gPrimaryBall Q, (gTau h : ℝ) / (gnorm h : ℝ) ≤ (20 * L) ^ 2 := by
    have h := sum_gTau_pow_div_gnorm_le 1 hQ
    simp only [pow_one] at h
    exact h.trans (pow_le_pow_left₀ hlogQ_nn (by linarith only [hlogQ_le]) 2)
  calc ∑ g ∈ gPrimaryBall Q, ∑ h ∈ gPrimaryBall Q, _
      ≤ ∑ g ∈ gPrimaryBall Q, ∑ h ∈ gPrimaryBall Q,
          ((10 ^ 8 : ℝ) * C_α * C_β * (J : ℝ) * (20 * L) ^ 4) *
            ((gTau g : ℝ) ^ 2 / (gnorm g : ℝ)) * ((gTau h : ℝ) / (gnorm h : ℝ)) *
            ((Q : ℝ) * Real.sqrt (X : ℝ) + Real.sqrt ((X : ℝ) * (M_max : ℝ)) +
              Real.sqrt ((X : ℝ) * (K_max : ℝ)) + (X : ℝ) / (L₀ : ℝ)) :=
        Finset.sum_le_sum fun g hg => Finset.sum_le_sum fun h hh => hper_gh g hg h hh
    _ = ((10 ^ 8 : ℝ) * C_α * C_β * (J : ℝ) * (20 * L) ^ 4) *
          ((∑ g ∈ gPrimaryBall Q, (gTau g : ℝ) ^ 2 / (gnorm g : ℝ)) *
           (∑ h ∈ gPrimaryBall Q, (gTau h : ℝ) / (gnorm h : ℝ))) *
          ((Q : ℝ) * Real.sqrt (X : ℝ) + Real.sqrt ((X : ℝ) * (M_max : ℝ)) +
            Real.sqrt ((X : ℝ) * (K_max : ℝ)) + (X : ℝ) / (L₀ : ℝ)) := by
        simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
    _ ≤ ((10 ^ 8 : ℝ) * C_α * C_β * (J : ℝ) * (20 * L) ^ 4) * ((20 * L) ^ 4 * (20 * L) ^ 2) *
          ((Q : ℝ) * Real.sqrt (X : ℝ) + Real.sqrt ((X : ℝ) * (M_max : ℝ)) +
            Real.sqrt ((X : ℝ) * (K_max : ℝ)) + (X : ℝ) / (L₀ : ℝ)) := by
        have hmul := mul_le_mul hsum_g0 hsum_h0 (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
        gcongr
    _ = _ := by ring

/-- Piece 3: Separated boxes over small conductors `1 < gnorm c ≤ L₀`. -/
private lemma separated_small_cond_bound {X Q L₀ M_max K_max : ℕ} (hX : 2 ≤ X) (hQ : 1 ≤ Q) (hQX : Q ≤ X)
    {δ E C_α C_β C_sw Δ : ℝ} (hCα : 1 ≤ C_α) (hCβ : 1 ≤ C_β) (hCsw : 1 ≤ C_sw) (hΔ : 0 < Δ)
    {α β : GaussianInt → ℂ}
    (hα : ∀ m ∈ gPrimaryBall M_max, ‖α m‖ ≤ C_α * (gTau m : ℝ))
    (hsw : ∀ T : ℕ, T ≤ K_max → ∀ c : GaussianInt, IsPrimary c → 1 < gnorm c → gnorm c ≤ L₀ →
      ∀ χ : GaussianChar c, gIsPrimitive χ → IsEvenChar χ → χ ≠ 1 →
        ‖∑ k ∈ gPrimaryBall T, β k * gCharEval χ k‖ ≤
          C_sw * (T : ℝ) / (Real.log (X : ℝ)) ^ E + C_sw * (X : ℝ) ^ (δ / 2) * (Real.log (X : ℝ) + 1))
    (hmult : ∀ h : GaussianInt, IsPrimary h → 2 ≤ gnorm h → ∀ T : ℕ, T ≤ K_max →
      ∀ c : GaussianInt, IsPrimary c → 1 < gnorm c → gnorm c ≤ L₀ →
      ∀ χ : GaussianChar c, gIsPrimitive χ → IsEvenChar χ → χ ≠ 1 →
        ‖∑ k' ∈ gPrimaryBall (T / gnorm h), β (primary (h * k')) * gCharEval χ k'‖ ≤
          C_β * (Real.log (X : ℝ) + 1) ^ 2)
    (J : ℕ) :
    let R := 1 + Δ
    let L := Real.log (X : ℝ) + 1
    ∑ g ∈ gPrimaryBall Q, ∑ h ∈ gPrimaryBall Q,
      (1 / (gPhi (gPrimaryLcm g h) : ℝ)) *
        ∑ c ∈ (gPrimaryBall Q).filter (fun c => 1 < gnorm c ∧ gnorm c ≤ L₀),
          (1 / (gPhi c : ℝ)) *
            (if hc : c = 0 then 0 else
              letI : Fintype (GaussianChar c) := fintypeGaussianChar hc
              ∑ χ ∈ (Finset.univ : Finset (GaussianChar c)).filter
                  (fun χ => gIsPrimitive χ ∧ IsEvenChar χ ∧ χ ≠ 1),
                ∑ j ∈ Finset.range J,
                  ‖∑ m' ∈ gBoxM M_max (gnorm g) R j, α (primary (g * m')) * gCharEval χ m'‖ *
                  ‖∑ k' ∈ gBoxK K_max (gnorm h) (X / (gnorm g * gnorm h)) R j,
                      β (primary (h * k')) * gCharEval χ k'‖) ≤
      20 * (L₀ : ℝ) * (J : ℝ) * C_α * (20 * L) ^ 8 *
        (C_sw * ((X : ℝ) / (Real.log (X : ℝ)) ^ E + (M_max : ℝ) * (X : ℝ) ^ (δ / 2) * L) +
         C_β * (M_max : ℝ)) := by
  intro R L
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have hQpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
  have hL1 : (1 : ℝ) ≤ L := by dsimp only [L]; linarith only [Real.log_nonneg hX1]
  have hR0 : 0 < R := by dsimp only [R]; linarith only [hΔ]
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have hlogQ_nn : 0 ≤ 20 * (Real.log (Q : ℝ) + 1) := by
    have hQ1 : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ
    linarith only [Real.log_nonneg hQ1]
  have hlogQ_le : Real.log (Q : ℝ) + 1 ≤ L := by
    dsimp only [L]; linarith only [Real.log_le_log hQpos (by exact_mod_cast hQX : (Q : ℝ) ≤ (X : ℝ))]
  have hcard_c : (((gPrimaryBall Q).filter (fun c => 1 < gnorm c ∧ gnorm c ≤ L₀)).card : ℝ) ≤ 20 * (L₀ : ℝ) := by
    have hsub : (gPrimaryBall Q).filter (fun c => 1 < gnorm c ∧ gnorm c ≤ L₀) ⊆ gPrimaryBall L₀ := fun c hc =>
      mem_gPrimaryBall.2 ⟨(mem_gPrimaryBall.1 (Finset.mem_filter.1 hc).1).1, (Finset.mem_filter.1 hc).2.2⟩
    exact (by exact_mod_cast Finset.card_le_card hsub : _ ≤ ((gPrimaryBall L₀).card : ℝ)).trans
      (card_gPrimaryBall_le_20 L₀)
  -- Uniform L^1 bound on S_α(g, j, χ)
  have hL1_α : ∀ (g : GaussianInt), IsPrimary g → ∀ (j : ℕ) {c : GaussianInt} (hc0 : c ≠ 0) (χ : GaussianChar c)
      (hY_X : ∀ m' ∈ gBoxM M_max (gnorm g) R j, gnorm m' ≤ X),
      ‖∑ m' ∈ gBoxM M_max (gnorm g) R j, α (primary (g * m')) * gCharEval χ m'‖ ≤
        C_α * (gTau g : ℝ) * (min ((M_max : ℝ) / (gnorm g : ℝ)) (R ^ (j + 1))) * (20 * L) ^ 2 := by
    intro g hgp j c hc0 χ _
    have hg0 := isPrimary_ne_zero hgp
    have hGpos : (0 : ℝ) < (gnorm g : ℝ) := by exact_mod_cast (gnorm_pos_iff g).2 hg0
    let sM := gBoxM M_max (gnorm g) R j
    by_cases hemp : sM = ∅
    · dsimp only [sM] at hemp; rw [hemp]; simp; positivity
    · let Mj := min (M_max / gnorm g) ⌊R ^ (j + 1)⌋₊
      have hsM_le : ∀ m' ∈ sM, gnorm m' ≤ Mj := fun m' hm' =>
        le_min (mem_gPrimaryBall.1 (Finset.mem_filter.1 hm').1).2
          (Nat.le_floor (Finset.mem_filter.1 hm').2.2.le)
      have hMj1 : 1 ≤ Mj := by
        rcases Finset.nonempty_iff_ne_empty.2 hemp with ⟨m0, hm0⟩
        exact (Nat.succ_le_of_lt ((gnorm_pos_iff m0).2 (isPrimary_ne_zero (mem_gPrimaryBall.1 (Finset.mem_filter.1 hm0).1).1))).trans
          (hsM_le m0 hm0)
      have hMj_le : (Mj : ℝ) ≤ min ((M_max : ℝ) / (gnorm g : ℝ)) (R ^ (j + 1)) := by
        refine le_min ?_ ?_
        · have h1 : (Mj : ℝ) ≤ ((M_max / gnorm g : ℕ) : ℝ) := by exact_mod_cast min_le_left _ _
          have h2 : ((M_max / gnorm g : ℕ) : ℝ) ≤ (M_max : ℝ) / (gnorm g : ℝ) := by
            rw [le_div_iff₀ hGpos]; exact_mod_cast Nat.div_mul_le_self M_max (gnorm g)
          exact h1.trans h2
        · exact (by exact_mod_cast min_le_right _ _ : (Mj : ℝ) ≤ _).trans (Nat.floor_le (by positivity))
      -- Bound ∑_{m' ∈ sM} gTau m' ≤ Mj * (20 * L)^2 (using Mj ≤ X or direct sum_gTau_pow_le 1)
      have hsum_tau : ∑ m' ∈ sM, (gTau m' : ℝ) ≤ (Mj : ℝ) * (20 * L) ^ 2 := by
        by_cases hMjX : Mj ≤ X
        · have h1 : ∑ m' ∈ sM, (gTau m' : ℝ) ≤ ∑ m' ∈ gPrimaryBall Mj, (gTau m' : ℝ) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => Nat.cast_nonneg _
            intro m' hm'; exact mem_gPrimaryBall.2 ⟨(mem_gPrimaryBall.1 (Finset.mem_filter.1 hm').1).1, hsM_le m' hm'⟩
          have h2 := sum_gTau_pow_le 1 hMj1
          simp only [pow_one] at h2
          have hlogMj : Real.log (Mj : ℝ) + 1 ≤ L := by
            dsimp only [L]
            have hMjpos : (0 : ℝ) < (Mj : ℝ) := by exact_mod_cast hMj1
            linarith only [Real.log_le_log hMjpos (by exact_mod_cast hMjX : (Mj : ℝ) ≤ (X : ℝ))]
          have hMj_nn : 0 ≤ 20 * (Real.log (Mj : ℝ) + 1) := by
            have h1' : (1 : ℝ) ≤ (Mj : ℝ) := by exact_mod_cast hMj1
            linarith only [Real.log_nonneg h1']
          exact h1.trans (h2.trans (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ hMj_nn (by linarith only [hlogMj]) 2) (Nat.cast_nonneg _)))
        · -- When Mj > X, bound via gnorm m' ≤ X from hY_X
          have h1 : ∑ m' ∈ sM, (gTau m' : ℝ) ≤ ∑ m' ∈ gPrimaryBall (min Mj X), (gTau m' : ℝ) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => Nat.cast_nonneg _
            intro m' hm'
            exact mem_gPrimaryBall.2 ⟨(mem_gPrimaryBall.1 (Finset.mem_filter.1 hm').1).1,
              le_min (hsM_le m' hm') (‹∀ m' ∈ gBoxM M_max (gnorm g) R j, gnorm m' ≤ X› m' hm')⟩
          have hmin1 : 1 ≤ min Mj X := le_min hMj1 (by omega)
          have h2 := sum_gTau_pow_le 1 hmin1
          simp only [pow_one] at h2
          have hlogm : Real.log ((min Mj X : ℕ) : ℝ) + 1 ≤ L := by
            dsimp only [L]
            have hpos : (0 : ℝ) < ((min Mj X : ℕ) : ℝ) := by exact_mod_cast hmin1
            linarith only [Real.log_le_log hpos (by exact_mod_cast min_le_right Mj X : ((min Mj X : ℕ) : ℝ) ≤ (X : ℝ))]
          have hmin_nn : 0 ≤ 20 * (Real.log ((min Mj X : ℕ) : ℝ) + 1) := by
            have h1' : (1 : ℝ) ≤ ((min Mj X : ℕ) : ℝ) := by exact_mod_cast hmin1
            linarith only [Real.log_nonneg h1']
          have hleMj : ((min Mj X : ℕ) : ℝ) ≤ (Mj : ℝ) := by exact_mod_cast min_le_left Mj X
          calc ∑ m' ∈ sM, (gTau m' : ℝ)
              ≤ ((min Mj X : ℕ) : ℝ) * (20 * (Real.log ((min Mj X : ℕ) : ℝ) + 1)) ^ 2 := h1.trans h2
            _ ≤ (Mj : ℝ) * (20 * L) ^ 2 :=
                mul_le_mul hleMj (pow_le_pow_left₀ hmin_nn (by linarith only [hlogm]) 2) (by positivity) (Nat.cast_nonneg _)
      calc ‖∑ m' ∈ sM, α (primary (g * m')) * gCharEval χ m'‖
          ≤ ∑ m' ∈ sM, ‖α (primary (g * m')) * gCharEval χ m'‖ := norm_sum_le _ _
        _ ≤ ∑ m' ∈ sM, C_α * (gTau g : ℝ) * (gTau m' : ℝ) := by
            refine Finset.sum_le_sum fun m' hm' => ?_
            rcases mem_gPrimaryBall.1 (Finset.mem_filter.1 hm').1 with ⟨hm'p, hm'M⟩
            have hm'0 := isPrimary_ne_zero hm'p
            have hgm_mem : primary (g * m') ∈ gPrimaryBall M_max := by
              refine mem_gPrimaryBall.2 ⟨isPrimary_primary (mul_ne_zero hg0 hm'0), ?_⟩
              rw [gnorm_primary, gnorm_mul]
              exact (Nat.mul_le_mul_left _ hm'M).trans (Nat.mul_div_le M_max (gnorm g))
            rw [norm_mul]
            have hchar : ‖gCharEval χ m'‖ ≤ 1 := norm_gCharEval_le_one hc0 χ m'
            have htau : (gTau (primary (g * m')) : ℝ) ≤ (gTau g : ℝ) * (gTau m' : ℝ) := by
              rw [gTau_primary]; exact_mod_cast gTau_mul_le hg0 hm'0
            calc ‖α (primary (g * m'))‖ * ‖gCharEval χ m'‖
                ≤ ‖α (primary (g * m'))‖ * 1 := mul_le_mul_of_nonneg_left hchar (norm_nonneg _)
              _ = ‖α (primary (g * m'))‖ := mul_one _
              _ ≤ C_α * ((gTau g : ℝ) * (gTau m' : ℝ)) :=
                  (hα _ hgm_mem).trans (mul_le_mul_of_nonneg_left htau (by positivity))
              _ = C_α * (gTau g : ℝ) * (gTau m' : ℝ) := by ring
        _ = C_α * (gTau g : ℝ) * ∑ m' ∈ sM, (gTau m' : ℝ) := by rw [← Finset.mul_sum]
        _ ≤ C_α * (gTau g : ℝ) * ((Mj : ℝ) * (20 * L) ^ 2) :=
            mul_le_mul_of_nonneg_left hsum_tau (by positivity)
        _ = C_α * (gTau g : ℝ) * (Mj : ℝ) * (20 * L) ^ 2 := by ring
        _ ≤ C_α * (gTau g : ℝ) * (min ((M_max : ℝ) / (gnorm g : ℝ)) (R ^ (j + 1))) * (20 * L) ^ 2 := by
            gcongr
  -- Split h = 1 vs h ≠ 1 inside ∑ h ∈ gPrimaryBall Q
  have h1_mem : (1 : GaussianInt) ∈ gPrimaryBall Q := mem_gPrimaryBall.2 ⟨isPrimary_one, by rw [gnorm_one]; exact hQ⟩
  -- Bound the h = 1 piece
  have hpiece_eq1 :
      ∑ g ∈ gPrimaryBall Q, (1 / (gPhi (gPrimaryLcm g 1) : ℝ)) *
        ∑ c ∈ (gPrimaryBall Q).filter (fun c => 1 < gnorm c ∧ gnorm c ≤ L₀),
          (1 / (gPhi c : ℝ)) *
            (if hc : c = 0 then 0 else
              letI : Fintype (GaussianChar c) := fintypeGaussianChar hc
              ∑ χ ∈ (Finset.univ : Finset (GaussianChar c)).filter
                  (fun χ => gIsPrimitive χ ∧ IsEvenChar χ ∧ χ ≠ 1),
                ∑ j ∈ Finset.range J,
                  ‖∑ m' ∈ gBoxM M_max (gnorm g) R j, α (primary (g * m')) * gCharEval χ m'‖ *
                  ‖∑ k' ∈ gBoxK K_max (gnorm (1 : GaussianInt)) (X / (gnorm g * gnorm (1 : GaussianInt))) R j,
                      β (primary (1 * k')) * gCharEval χ k'‖) ≤
      20 * (L₀ : ℝ) * (J : ℝ) * C_α * (20 * L) ^ 8 *
        (C_sw * ((X : ℝ) / (Real.log (X : ℝ)) ^ E + (M_max : ℝ) * (X : ℝ) ^ (δ / 2) * L)) := by
    have hper_g : ∀ g ∈ gPrimaryBall Q,
        (1 / (gPhi (gPrimaryLcm g 1) : ℝ)) *
          ∑ c ∈ (gPrimaryBall Q).filter (fun c => 1 < gnorm c ∧ gnorm c ≤ L₀),
            (1 / (gPhi c : ℝ)) *
              (if hc : c = 0 then 0 else
                letI : Fintype (GaussianChar c) := fintypeGaussianChar hc
                ∑ χ ∈ (Finset.univ : Finset (GaussianChar c)).filter
                    (fun χ => gIsPrimitive χ ∧ IsEvenChar χ ∧ χ ≠ 1),
                  ∑ j ∈ Finset.range J,
                    ‖∑ m' ∈ gBoxM M_max (gnorm g) R j, α (primary (g * m')) * gCharEval χ m'‖ *
                    ‖∑ k' ∈ gBoxK K_max (gnorm (1 : GaussianInt)) (X / (gnorm g * gnorm (1 : GaussianInt))) R j,
                        β (primary (1 * k')) * gCharEval χ k'‖) ≤
        20 * (L₀ : ℝ) * (J : ℝ) * C_α * (20 * L) ^ 2 * ((gTau g : ℝ) ^ 2 / (gnorm g : ℝ)) *
          (C_sw * ((X : ℝ) / (Real.log (X : ℝ)) ^ E + (M_max : ℝ) * (X : ℝ) ^ (δ / 2) * L)) := by
      intro g hg
      have hgp := (mem_gPrimaryBall.1 hg).1
      have hg0 := isPrimary_ne_zero hgp
      have hGpos : (0 : ℝ) < (gnorm g : ℝ) := by exact_mod_cast (gnorm_pos_iff g).2 hg0
      have hphi_g : (1 : ℝ) / (gPhi (gPrimaryLcm g 1) : ℝ) ≤ (gTau g : ℝ) / (gnorm g : ℝ) := by
        have h1 : (1 : ℝ) / (gPhi (gPrimaryLcm g 1) : ℝ) ≤ (1 : ℝ) / (gPhi g : ℝ) :=
          div_le_div_of_nonneg_left zero_le_one (by exact_mod_cast gPhi_pos hg0)
            (by exact_mod_cast gPhi_le_of_dvd (gPrimaryLcm_ne_zero hg0 one_ne_zero) (dvd_gPrimaryLcm_left hg0))
        have h2 : (1 : ℝ) / (gPhi g : ℝ) ≤ (gTau g : ℝ) / (gnorm g : ℝ) := by
          rw [div_le_div_iff₀ (by exact_mod_cast gPhi_pos hg0) hGpos, one_mul]
          exact (div_le_iff₀ (by exact_mod_cast gPhi_pos hg0)).1 (gnorm_div_gPhi_le_gTau hg0)
        exact h1.trans h2
      -- Note: when K_j = 0 the inner β sum is 0; when K_j ≥ 1, every m' ∈ sM has gnorm m' ≤ X!
      have hinner_c : ∀ c ∈ (gPrimaryBall Q).filter (fun c => 1 < gnorm c ∧ gnorm c ≤ L₀),
          (1 / (gPhi c : ℝ)) *
            (if hc : c = 0 then 0 else
              letI : Fintype (GaussianChar c) := fintypeGaussianChar hc
              ∑ χ ∈ (Finset.univ : Finset (GaussianChar c)).filter
                  (fun χ => gIsPrimitive χ ∧ IsEvenChar χ ∧ χ ≠ 1),
                ∑ j ∈ Finset.range J,
                  ‖∑ m' ∈ gBoxM M_max (gnorm g) R j, α (primary (g * m')) * gCharEval χ m'‖ *
                  ‖∑ k' ∈ gBoxK K_max (gnorm (1 : GaussianInt)) (X / (gnorm g * gnorm (1 : GaussianInt))) R j,
                      β (primary (1 * k')) * gCharEval χ k'‖) ≤
          (J : ℝ) * (C_α * (gTau g : ℝ) * (20 * L) ^ 2 *
            (C_sw * ((X : ℝ) / (gnorm g : ℝ) / (Real.log (X : ℝ)) ^ E +
              ((M_max : ℝ) / (gnorm g : ℝ)) * (X : ℝ) ^ (δ / 2) * L))) := by
        intro c hcF
        rcases Finset.mem_filter.1 hcF with ⟨hcB, hc_gt, hc_le⟩
        have hcp := (mem_gPrimaryBall.1 hcB).1
        have hc0 := isPrimary_ne_zero hcp
        rw [dite_eq_right hc0]
        letI : Fintype (GaussianChar c) := fintypeGaussianChar hc0
        have hcard_χ : (((Finset.univ : Finset (GaussianChar c)).filter
            (fun χ => gIsPrimitive χ ∧ IsEvenChar χ ∧ χ ≠ 1)).card : ℝ) ≤ (gPhi c : ℝ) := by
          have h1 : ((Finset.univ : Finset (GaussianChar c)).filter
              (fun χ => gIsPrimitive χ ∧ IsEvenChar χ ∧ χ ≠ 1)).card ≤ Fintype.card (GaussianChar c) :=
            Finset.card_filter_le _ _
          rw [card_gaussianChar hc0] at h1; exact_mod_cast h1
        have hper_χ : ∀ χ ∈ (Finset.univ : Finset (GaussianChar c)).filter
              (fun χ => gIsPrimitive χ ∧ IsEvenChar χ ∧ χ ≠ 1),
            ∑ j ∈ Finset.range J,
              ‖∑ m' ∈ gBoxM M_max (gnorm g) R j, α (primary (g * m')) * gCharEval χ m'‖ *
              ‖∑ k' ∈ gBoxK K_max (gnorm (1 : GaussianInt)) (X / (gnorm g * gnorm (1 : GaussianInt))) R j,
                  β (primary (1 * k')) * gCharEval χ k'‖ ≤
            (J : ℝ) * (C_α * (gTau g : ℝ) * (20 * L) ^ 2 *
              (C_sw * ((X : ℝ) / (gnorm g : ℝ) / (Real.log (X : ℝ)) ^ E +
                ((M_max : ℝ) / (gnorm g : ℝ)) * (X : ℝ) ^ (δ / 2) * L))) := by
          intro χ hχ
          rcases (Finset.mem_filter.1 hχ).2 with ⟨hprim, hev, hne1⟩
          calc ∑ j ∈ Finset.range J, _
              ≤ ∑ _j ∈ Finset.range J, (C_α * (gTau g : ℝ) * (20 * L) ^ 2 *
                  (C_sw * ((X : ℝ) / (gnorm g : ℝ) / (Real.log (X : ℝ)) ^ E +
                    ((M_max : ℝ) / (gnorm g : ℝ)) * (X : ℝ) ^ (δ / 2) * L))) := by
                refine Finset.sum_le_sum fun j _ => ?_
                let T := min (K_max / gnorm (1 : GaussianInt)) ⌊((X / (gnorm g * gnorm (1 : GaussianInt)) : ℕ) : ℝ) / R ^ (j + 1)⌋₊
                by_cases hT0 : T = 0
                · have hemp : gBoxK K_max (gnorm (1 : GaussianInt)) (X / (gnorm g * gnorm (1 : GaussianInt))) R j = ∅ := by
                    change gPrimaryBall T = ∅; rw [hT0]
                    ext k'; simp only [mem_gPrimaryBall, notMem_empty, iff_false]
                    intro ⟨hkp, hk0⟩; have := (gnorm_pos_iff k').2 (isPrimary_ne_zero hkp); omega
                  rw [hemp]; simp; positivity
                · have hT1 : 1 ≤ T := Nat.pos_of_ne_zero hT0
                  have hT_le_K : T ≤ K_max := by
                    have h1 : T ≤ K_max / gnorm (1 : GaussianInt) := min_le_left _ _
                    rwa [gnorm_one, Nat.div_one] at h1
                  have hT_le_div : (T : ℝ) ≤ ((X : ℝ) / (gnorm g : ℝ)) / R ^ (j + 1) := by
                    have h1 : (T : ℝ) ≤ ((X / (gnorm g * gnorm (1 : GaussianInt)) : ℕ) : ℝ) / R ^ (j + 1) :=
                      (by exact_mod_cast min_le_right _ _ : (T : ℝ) ≤ _).trans (Nat.floor_le (by positivity))
                    have h2 : ((X / (gnorm g * gnorm (1 : GaussianInt)) : ℕ) : ℝ) ≤ (X : ℝ) / (gnorm g : ℝ) := by
                      rw [gnorm_one, mul_one, le_div_iff₀ hGpos]; exact_mod_cast Nat.div_mul_le_self X (gnorm g)
                    exact h1.trans (div_le_div_of_nonneg_right h2 (by positivity))
                  have hR_le_X : R ^ (j + 1) ≤ (X : ℝ) := by
                    have h1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT1
                    have h2 := h1.trans hT_le_div
                    rw [le_div_iff₀ (pow_pos hR0 _), one_mul] at h2
                    have h3 : (X : ℝ) / (gnorm g : ℝ) ≤ (X : ℝ) :=
                      div_le_self hXpos.le (by exact_mod_cast (gnorm_pos_iff g).2 hg0)
                    linarith only [h2, h3]
                  have hm_le_X : ∀ m' ∈ gBoxM M_max (gnorm g) R j, gnorm m' ≤ X := fun m' hm' => by
                    have hlt : (gnorm m' : ℝ) < R ^ (j + 1) := (Finset.mem_filter.1 hm').2.2
                    exact_mod_cast hlt.le.trans hR_le_X
                  have hα_bd := hL1_α g hgp j hc0 χ hm_le_X
                  have hβ_eq : ∑ k' ∈ gBoxK K_max (gnorm (1 : GaussianInt)) (X / (gnorm g * gnorm (1 : GaussianInt))) R j,
                        β (primary (1 * k')) * gCharEval χ k' =
                      ∑ k' ∈ gPrimaryBall T, β k' * gCharEval χ k' := by
                    refine Finset.sum_congr rfl fun k' hk' => ?_
                    rw [one_mul, primary_eq_self (mem_gPrimaryBall.1 hk').1]
                  rw [hβ_eq]
                  have hβ_bd := hsw T hT_le_K c hcp hc_gt hc_le χ hprim hev hne1
                  have hprod_le : min ((M_max : ℝ) / (gnorm g : ℝ)) (R ^ (j + 1)) *
                      (C_sw * (T : ℝ) / (Real.log (X : ℝ)) ^ E + C_sw * (X : ℝ) ^ (δ / 2) * L) ≤
                      C_sw * ((X : ℝ) / (gnorm g : ℝ) / (Real.log (X : ℝ)) ^ E +
                        ((M_max : ℝ) / (gnorm g : ℝ)) * (X : ℝ) ^ (δ / 2) * L) := by
                    have h1 : min ((M_max : ℝ) / (gnorm g : ℝ)) (R ^ (j + 1)) * (C_sw * (T : ℝ) / (Real.log (X : ℝ)) ^ E) ≤
                        C_sw * ((X : ℝ) / (gnorm g : ℝ) / (Real.log (X : ℝ)) ^ E) := by
                      have hRT : R ^ (j + 1) * (T : ℝ) ≤ (X : ℝ) / (gnorm g : ℝ) := by
                        calc R ^ (j + 1) * (T : ℝ) ≤ R ^ (j + 1) * (((X : ℝ) / (gnorm g : ℝ)) / R ^ (j + 1)) :=
                              mul_le_mul_of_nonneg_left hT_le_div (by positivity)
                          _ = (X : ℝ) / (gnorm g : ℝ) := mul_div_cancel₀ _ (pow_pos hR0 _).ne'
                      calc min ((M_max : ℝ) / (gnorm g : ℝ)) (R ^ (j + 1)) * (C_sw * (T : ℝ) / (Real.log (X : ℝ)) ^ E)
                          ≤ R ^ (j + 1) * (C_sw * (T : ℝ) / (Real.log (X : ℝ)) ^ E) :=
                            mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
                        _ = C_sw * (R ^ (j + 1) * (T : ℝ)) / (Real.log (X : ℝ)) ^ E := by ring
                        _ ≤ C_sw * ((X : ℝ) / (gnorm g : ℝ)) / (Real.log (X : ℝ)) ^ E := by gcongr
                        _ = C_sw * ((X : ℝ) / (gnorm g : ℝ) / (Real.log (X : ℝ)) ^ E) := by ring
                    have h2 : min ((M_max : ℝ) / (gnorm g : ℝ)) (R ^ (j + 1)) * (C_sw * (X : ℝ) ^ (δ / 2) * L) ≤
                        C_sw * (((M_max : ℝ) / (gnorm g : ℝ)) * (X : ℝ) ^ (δ / 2) * L) := by
                      calc min ((M_max : ℝ) / (gnorm g : ℝ)) (R ^ (j + 1)) * (C_sw * (X : ℝ) ^ (δ / 2) * L)
                          ≤ ((M_max : ℝ) / (gnorm g : ℝ)) * (C_sw * (X : ℝ) ^ (δ / 2) * L) :=
                            mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
                        _ = _ := by ring
                    linarith only [h1, h2, show min ((M_max : ℝ) / (gnorm g : ℝ)) (R ^ (j + 1)) *
                        (C_sw * (T : ℝ) / (Real.log (X : ℝ)) ^ E + C_sw * (X : ℝ) ^ (δ / 2) * L) =
                      min ((M_max : ℝ) / (gnorm g : ℝ)) (R ^ (j + 1)) * (C_sw * (T : ℝ) / (Real.log (X : ℝ)) ^ E) +
                      min ((M_max : ℝ) / (gnorm g : ℝ)) (R ^ (j + 1)) * (C_sw * (X : ℝ) ^ (δ / 2) * L) by ring]
                  calc ‖∑ m' ∈ gBoxM M_max (gnorm g) R j, α (primary (g * m')) * gCharEval χ m'‖ *
                        ‖∑ k' ∈ gPrimaryBall T, β k' * gCharEval χ k'‖
                      ≤ (C_α * (gTau g : ℝ) * (min ((M_max : ℝ) / (gnorm g : ℝ)) (R ^ (j + 1))) * (20 * L) ^ 2) *
                          (C_sw * (T : ℝ) / (Real.log (X : ℝ)) ^ E + C_sw * (X : ℝ) ^ (δ / 2) * L) :=
                        mul_le_mul hα_bd hβ_bd (norm_nonneg _) (by positivity)
                    _ = C_α * (gTau g : ℝ) * (20 * L) ^ 2 *
                          (min ((M_max : ℝ) / (gnorm g : ℝ)) (R ^ (j + 1)) *
                            (C_sw * (T : ℝ) / (Real.log (X : ℝ)) ^ E + C_sw * (X : ℝ) ^ (δ / 2) * L)) := by ring
                    _ ≤ C_α * (gTau g : ℝ) * (20 * L) ^ 2 *
                          (C_sw * ((X : ℝ) / (gnorm g : ℝ) / (Real.log (X : ℝ)) ^ E +
                            ((M_max : ℝ) / (gnorm g : ℝ)) * (X : ℝ) ^ (δ / 2) * L)) :=
                        mul_le_mul_of_nonneg_left hprod_le (by positivity)
            _ = _ := by simp
        have hphi_pos : (0 : ℝ) < (gPhi c : ℝ) := by exact_mod_cast gPhi_pos hc0
        calc (1 / (gPhi c : ℝ)) * ∑ χ ∈ (Finset.univ : Finset (GaussianChar c)).filter
                (fun χ => gIsPrimitive χ ∧ IsEvenChar χ ∧ χ ≠ 1), _
            ≤ (1 / (gPhi c : ℝ)) * (((Finset.univ : Finset (GaussianChar c)).filter
                (fun χ => gIsPrimitive χ ∧ IsEvenChar χ ∧ χ ≠ 1)).card : ℝ) *
                ((J : ℝ) * (C_α * (gTau g : ℝ) * (20 * L) ^ 2 *
                  (C_sw * ((X : ℝ) / (gnorm g : ℝ) / (Real.log (X : ℝ)) ^ E +
                    ((M_max : ℝ) / (gnorm g : ℝ)) * (X : ℝ) ^ (δ / 2) * L)))) := by
              rw [mul_assoc]
              refine mul_le_mul_of_nonneg_left ((Finset.sum_le_sum hper_χ).trans_eq (by simp)) (by positivity)
          _ ≤ (1 / (gPhi c : ℝ)) * (gPhi c : ℝ) * _ := by gcongr
          _ = _ := by field_simp [hphi_pos.ne']
      have hGge1 : (1 : ℝ) ≤ (gnorm g : ℝ) := by exact_mod_cast (gnorm_pos_iff g).2 hg0
      have hdiv_le : (X : ℝ) / (gnorm g : ℝ) / (Real.log (X : ℝ)) ^ E +
          ((M_max : ℝ) / (gnorm g : ℝ)) * (X : ℝ) ^ (δ / 2) * L ≤
          (X : ℝ) / (Real.log (X : ℝ)) ^ E + (M_max : ℝ) * (X : ℝ) ^ (δ / 2) * L := by
        have h1 : (X : ℝ) / (gnorm g : ℝ) ≤ (X : ℝ) := div_le_self hXpos.le hGge1
        have h2 : (M_max : ℝ) / (gnorm g : ℝ) ≤ (M_max : ℝ) := div_le_self (Nat.cast_nonneg _) hGge1
        gcongr
      calc (1 / (gPhi (gPrimaryLcm g 1) : ℝ)) * ∑ c ∈ (gPrimaryBall Q).filter (fun c => 1 < gnorm c ∧ gnorm c ≤ L₀), _
          ≤ ((gTau g : ℝ) / (gnorm g : ℝ)) *
              ((((gPrimaryBall Q).filter (fun c => 1 < gnorm c ∧ gnorm c ≤ L₀)).card : ℝ) *
                ((J : ℝ) * (C_α * (gTau g : ℝ) * (20 * L) ^ 2 *
                  (C_sw * ((X : ℝ) / (gnorm g : ℝ) / (Real.log (X : ℝ)) ^ E +
                    ((M_max : ℝ) / (gnorm g : ℝ)) * (X : ℝ) ^ (δ / 2) * L))))) :=
            mul_le_mul hphi_g ((Finset.sum_le_sum hinner_c).trans_eq (by simp))
              (Finset.sum_nonneg fun c _ => mul_nonneg (by positivity) (by
                split_ifs
                · exact le_rfl
                · exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)))
              (by positivity)
        _ ≤ ((gTau g : ℝ) / (gnorm g : ℝ)) *
              ((20 * (L₀ : ℝ)) * ((J : ℝ) * (C_α * (gTau g : ℝ) * (20 * L) ^ 2 *
                (C_sw * ((X : ℝ) / (Real.log (X : ℝ)) ^ E + (M_max : ℝ) * (X : ℝ) ^ (δ / 2) * L))))) := by
            gcongr
        _ = _ := by ring
    have hsum_g : ∑ g ∈ gPrimaryBall Q, (gTau g : ℝ) ^ 2 / (gnorm g : ℝ) ≤ (20 * L) ^ 4 := by
      have h := sum_gTau_pow_div_gnorm_le 2 hQ
      have h4 : (2 ^ 2 : ℕ) = 4 := by norm_num
      rw [h4] at h
      exact h.trans (pow_le_pow_left₀ hlogQ_nn (by linarith only [hlogQ_le]) 4)
    have hpow : (20 * L) ^ 2 * (20 * L) ^ 4 ≤ (20 * L) ^ 8 := by
      rw [← pow_add]; exact pow_le_pow_right₀ (by linarith only [hL1]) (by norm_num)
    calc ∑ g ∈ gPrimaryBall Q, _
        ≤ ∑ g ∈ gPrimaryBall Q,
            20 * (L₀ : ℝ) * (J : ℝ) * C_α * (20 * L) ^ 2 * ((gTau g : ℝ) ^ 2 / (gnorm g : ℝ)) *
              (C_sw * ((X : ℝ) / (Real.log (X : ℝ)) ^ E + (M_max : ℝ) * (X : ℝ) ^ (δ / 2) * L)) :=
          Finset.sum_le_sum hper_g
      _ = 20 * (L₀ : ℝ) * (J : ℝ) * C_α * (20 * L) ^ 2 *
            (∑ g ∈ gPrimaryBall Q, (gTau g : ℝ) ^ 2 / (gnorm g : ℝ)) *
            (C_sw * ((X : ℝ) / (Real.log (X : ℝ)) ^ E + (M_max : ℝ) * (X : ℝ) ^ (δ / 2) * L)) := by
          simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
      _ ≤ 20 * (L₀ : ℝ) * (J : ℝ) * C_α * ((20 * L) ^ 2 * (20 * L) ^ 4) *
            (C_sw * ((X : ℝ) / (Real.log (X : ℝ)) ^ E + (M_max : ℝ) * (X : ℝ) ^ (δ / 2) * L)) := by
          have : 20 * (L₀ : ℝ) * (J : ℝ) * C_α * (20 * L) ^ 2 *
              (∑ g ∈ gPrimaryBall Q, (gTau g : ℝ) ^ 2 / (gnorm g : ℝ)) ≤
              20 * (L₀ : ℝ) * (J : ℝ) * C_α * ((20 * L) ^ 2 * (20 * L) ^ 4) := by
            rw [← mul_assoc (20 * (L₀ : ℝ) * (J : ℝ) * C_α)]
            exact mul_le_mul_of_nonneg_left hsum_g (by positivity)
          exact mul_le_mul_of_nonneg_right this (by positivity)
      _ ≤ _ := by gcongr
  -- Bound the h ≠ 1 piece using 1 / gPhi (gPrimaryLcm g h) ≤ 1 / gPhi h!
  have hpiece_ne1 :
      ∑ g ∈ gPrimaryBall Q, ∑ h ∈ (gPrimaryBall Q).erase 1,
        (1 / (gPhi (gPrimaryLcm g h) : ℝ)) *
          ∑ c ∈ (gPrimaryBall Q).filter (fun c => 1 < gnorm c ∧ gnorm c ≤ L₀),
            (1 / (gPhi c : ℝ)) *
              (if hc : c = 0 then 0 else
                letI : Fintype (GaussianChar c) := fintypeGaussianChar hc
                ∑ χ ∈ (Finset.univ : Finset (GaussianChar c)).filter
                    (fun χ => gIsPrimitive χ ∧ IsEvenChar χ ∧ χ ≠ 1),
                  ∑ j ∈ Finset.range J,
                    ‖∑ m' ∈ gBoxM M_max (gnorm g) R j, α (primary (g * m')) * gCharEval χ m'‖ *
                    ‖∑ k' ∈ gBoxK K_max (gnorm h) (X / (gnorm g * gnorm h)) R j,
                        β (primary (h * k')) * gCharEval χ k'‖) ≤
      20 * (L₀ : ℝ) * (J : ℝ) * C_α * (20 * L) ^ 8 * (C_β * (M_max : ℝ)) := by
    have hper_gh : ∀ g ∈ gPrimaryBall Q, ∀ h ∈ (gPrimaryBall Q).erase 1,
        (1 / (gPhi (gPrimaryLcm g h) : ℝ)) *
          ∑ c ∈ (gPrimaryBall Q).filter (fun c => 1 < gnorm c ∧ gnorm c ≤ L₀),
            (1 / (gPhi c : ℝ)) *
              (if hc : c = 0 then 0 else
                letI : Fintype (GaussianChar c) := fintypeGaussianChar hc
                ∑ χ ∈ (Finset.univ : Finset (GaussianChar c)).filter
                    (fun χ => gIsPrimitive χ ∧ IsEvenChar χ ∧ χ ≠ 1),
                  ∑ j ∈ Finset.range J,
                    ‖∑ m' ∈ gBoxM M_max (gnorm g) R j, α (primary (g * m')) * gCharEval χ m'‖ *
                    ‖∑ k' ∈ gBoxK K_max (gnorm h) (X / (gnorm g * gnorm h)) R j,
                        β (primary (h * k')) * gCharEval χ k'‖) ≤
        20 * (L₀ : ℝ) * (J : ℝ) * C_α * (20 * L) ^ 4 * (C_β * (M_max : ℝ)) *
          ((gTau g : ℝ) / (gnorm g : ℝ)) * (1 / (gPhi h : ℝ)) := by
      intro g hg h hh_er
      have hgp := (mem_gPrimaryBall.1 hg).1
      have hhp := (mem_gPrimaryBall.1 (Finset.mem_erase.1 hh_er).2).1
      have hh_ne1 : h ≠ 1 := (Finset.mem_erase.1 hh_er).1
      have hg0 := isPrimary_ne_zero hgp
      have hh0 := isPrimary_ne_zero hhp
      have hh_ge2 : 2 ≤ gnorm h := by
        by_contra hlt; push Not at hlt
        have hgn1 : gnorm h = 1 := le_antisymm (by omega) ((gnorm_pos_iff h).2 hh0)
        exact hh_ne1 (primary_unique hhp isPrimary_one (associated_one_iff_isUnit.2 ((isUnit_iff_gnorm_eq_one h).2 hgn1)))
      have hphi_h : (1 : ℝ) / (gPhi (gPrimaryLcm g h) : ℝ) ≤ (1 : ℝ) / (gPhi h : ℝ) :=
        div_le_div_of_nonneg_left zero_le_one (by exact_mod_cast gPhi_pos hh0)
          (by exact_mod_cast gPhi_le_of_dvd (gPrimaryLcm_ne_zero hg0 hh0) (dvd_gPrimaryLcm_right hh0))
      have hinner_c : ∀ c ∈ (gPrimaryBall Q).filter (fun c => 1 < gnorm c ∧ gnorm c ≤ L₀),
          (1 / (gPhi c : ℝ)) *
            (if hc : c = 0 then 0 else
              letI : Fintype (GaussianChar c) := fintypeGaussianChar hc
              ∑ χ ∈ (Finset.univ : Finset (GaussianChar c)).filter
                  (fun χ => gIsPrimitive χ ∧ IsEvenChar χ ∧ χ ≠ 1),
                ∑ j ∈ Finset.range J,
                  ‖∑ m' ∈ gBoxM M_max (gnorm g) R j, α (primary (g * m')) * gCharEval χ m'‖ *
                  ‖∑ k' ∈ gBoxK K_max (gnorm h) (X / (gnorm g * gnorm h)) R j,
                      β (primary (h * k')) * gCharEval χ k'‖) ≤
          (J : ℝ) * (C_α * ((gTau g : ℝ) / (gnorm g : ℝ)) * (M_max : ℝ) * (20 * L) ^ 2 * (C_β * L ^ 2)) := by
        intro c hcF
        rcases Finset.mem_filter.1 hcF with ⟨hcB, hc_gt, hc_le⟩
        have hcp := (mem_gPrimaryBall.1 hcB).1
        have hc0 := isPrimary_ne_zero hcp
        rw [dite_eq_right hc0]
        letI : Fintype (GaussianChar c) := fintypeGaussianChar hc0
        have hcard_χ : (((Finset.univ : Finset (GaussianChar c)).filter
            (fun χ => gIsPrimitive χ ∧ IsEvenChar χ ∧ χ ≠ 1)).card : ℝ) ≤ (gPhi c : ℝ) := by
          have h1 : ((Finset.univ : Finset (GaussianChar c)).filter
              (fun χ => gIsPrimitive χ ∧ IsEvenChar χ ∧ χ ≠ 1)).card ≤ Fintype.card (GaussianChar c) :=
            Finset.card_filter_le _ _
          rw [card_gaussianChar hc0] at h1; exact_mod_cast h1
        have hper_χ : ∀ χ ∈ (Finset.univ : Finset (GaussianChar c)).filter
              (fun χ => gIsPrimitive χ ∧ IsEvenChar χ ∧ χ ≠ 1),
            ∑ j ∈ Finset.range J,
              ‖∑ m' ∈ gBoxM M_max (gnorm g) R j, α (primary (g * m')) * gCharEval χ m'‖ *
              ‖∑ k' ∈ gBoxK K_max (gnorm h) (X / (gnorm g * gnorm h)) R j,
                  β (primary (h * k')) * gCharEval χ k'‖ ≤
            (J : ℝ) * (C_α * ((gTau g : ℝ) / (gnorm g : ℝ)) * (M_max : ℝ) * (20 * L) ^ 2 * (C_β * L ^ 2)) := by
          intro χ hχ
          rcases (Finset.mem_filter.1 hχ).2 with ⟨hprim, hev, hne1⟩
          calc ∑ j ∈ Finset.range J, _
              ≤ ∑ _j ∈ Finset.range J, (C_α * ((gTau g : ℝ) / (gnorm g : ℝ)) * (M_max : ℝ) * (20 * L) ^ 2 * (C_β * L ^ 2)) := by
                refine Finset.sum_le_sum fun j _ => ?_
                let Kj := min (K_max / gnorm h) ⌊((X / (gnorm g * gnorm h) : ℕ) : ℝ) / R ^ (j + 1)⌋₊
                by_cases hKj0 : Kj = 0
                · have hemp : gBoxK K_max (gnorm h) (X / (gnorm g * gnorm h)) R j = ∅ := by
                    change gPrimaryBall Kj = ∅; rw [hKj0]
                    ext k'; simp only [mem_gPrimaryBall, notMem_empty, iff_false]
                    intro ⟨hkp, hk0⟩; have := (gnorm_pos_iff k').2 (isPrimary_ne_zero hkp); omega
                  rw [hemp]; simp; positivity
                · have hKj1 : 1 ≤ Kj := Nat.pos_of_ne_zero hKj0
                  -- Pick T = min K_max (Kj * gnorm h) so T / gnorm h = Kj!
                  have hKj_le : Kj * gnorm h ≤ K_max :=
                    (Nat.mul_le_mul_right (gnorm h) (min_le_left _ _)).trans (Nat.div_mul_le_self K_max (gnorm h))
                  have hdiv_eq : (Kj * gnorm h) / gnorm h = Kj :=
                    Nat.mul_div_cancel Kj ((gnorm_pos_iff h).2 hh0)
                  have hR_le_X : R ^ (j + 1) ≤ (X : ℝ) := by
                    have h1 : (1 : ℝ) ≤ (Kj : ℝ) := by exact_mod_cast hKj1
                    have h2 : (Kj : ℝ) ≤ ((X / (gnorm g * gnorm h) : ℕ) : ℝ) / R ^ (j + 1) :=
                      (by exact_mod_cast min_le_right _ _ : (Kj : ℝ) ≤ _).trans (Nat.floor_le (by positivity))
                    have h3 := (le_div_iff₀ (pow_pos hR0 _)).1 (h1.trans h2)
                    have h4 : ((X / (gnorm g * gnorm h) : ℕ) : ℝ) ≤ (X : ℝ) := by
                      exact_mod_cast Nat.div_le_self X (gnorm g * gnorm h)
                    linarith only [h3, h4]
                  have hm_le_X : ∀ m' ∈ gBoxM M_max (gnorm g) R j, gnorm m' ≤ X := fun m' hm' =>
                    by exact_mod_cast (Finset.mem_filter.1 hm').2.2.le.trans hR_le_X
                  have hα_bd := (hL1_α g hgp j hc0 χ hm_le_X).trans (by
                    have hmin : min ((M_max : ℝ) / (gnorm g : ℝ)) (R ^ (j + 1)) ≤ (M_max : ℝ) / (gnorm g : ℝ) := min_le_left _ _
                    calc C_α * (gTau g : ℝ) * min ((M_max : ℝ) / (gnorm g : ℝ)) (R ^ (j + 1)) * (20 * L) ^ 2
                        ≤ C_α * (gTau g : ℝ) * ((M_max : ℝ) / (gnorm g : ℝ)) * (20 * L) ^ 2 := by gcongr
                      _ = C_α * ((gTau g : ℝ) / (gnorm g : ℝ)) * (M_max : ℝ) * (20 * L) ^ 2 := by ring)
                  have hβ_bd : ‖∑ k' ∈ gBoxK K_max (gnorm h) (X / (gnorm g * gnorm h)) R j,
                        β (primary (h * k')) * gCharEval χ k'‖ ≤ C_β * L ^ 2 := by
                    change ‖∑ k' ∈ gPrimaryBall Kj, β (primary (h * k')) * gCharEval χ k'‖ ≤ C_β * L ^ 2
                    rw [← hdiv_eq]
                    exact hmult h hhp hh_ge2 (Kj * gnorm h) hKj_le c hcp hc_gt hc_le χ hprim hev hne1
                  exact mul_le_mul hα_bd hβ_bd (norm_nonneg _) (by positivity)
            _ = _ := by simp
        have hphi_pos : (0 : ℝ) < (gPhi c : ℝ) := by exact_mod_cast gPhi_pos hc0
        calc (1 / (gPhi c : ℝ)) * ∑ χ ∈ (Finset.univ : Finset (GaussianChar c)).filter
                (fun χ => gIsPrimitive χ ∧ IsEvenChar χ ∧ χ ≠ 1), _
            ≤ (1 / (gPhi c : ℝ)) * (((Finset.univ : Finset (GaussianChar c)).filter
                (fun χ => gIsPrimitive χ ∧ IsEvenChar χ ∧ χ ≠ 1)).card : ℝ) *
                ((J : ℝ) * (C_α * ((gTau g : ℝ) / (gnorm g : ℝ)) * (M_max : ℝ) * (20 * L) ^ 2 * (C_β * L ^ 2))) := by
              rw [mul_assoc]
              refine mul_le_mul_of_nonneg_left ((Finset.sum_le_sum hper_χ).trans_eq (by simp)) (by positivity)
          _ ≤ (1 / (gPhi c : ℝ)) * (gPhi c : ℝ) * _ := by gcongr
          _ = _ := by field_simp [hphi_pos.ne']
      have hL2 : L ^ 2 ≤ (20 * L) ^ 2 := by nlinarith only [hL1]
      calc (1 / (gPhi (gPrimaryLcm g h) : ℝ)) * _
          ≤ (1 / (gPhi h : ℝ)) *
              ((((gPrimaryBall Q).filter (fun c => 1 < gnorm c ∧ gnorm c ≤ L₀)).card : ℝ) *
                ((J : ℝ) * (C_α * ((gTau g : ℝ) / (gnorm g : ℝ)) * (M_max : ℝ) * (20 * L) ^ 2 * (C_β * L ^ 2)))) :=
            mul_le_mul hphi_h ((Finset.sum_le_sum hinner_c).trans_eq (by simp))
              (Finset.sum_nonneg fun c _ => mul_nonneg (by positivity) (by
                split_ifs
                · exact le_rfl
                · exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)))
              (by positivity)
        _ ≤ (1 / (gPhi h : ℝ)) *
              ((20 * (L₀ : ℝ)) * ((J : ℝ) * (C_α * ((gTau g : ℝ) / (gnorm g : ℝ)) * (M_max : ℝ) * (20 * L) ^ 2 * (C_β * (20 * L) ^ 2)))) := by
            gcongr
        _ = _ := by ring
    have hsum_g : ∑ g ∈ gPrimaryBall Q, (gTau g : ℝ) / (gnorm g : ℝ) ≤ (20 * L) ^ 2 := by
      have h := sum_gTau_pow_div_gnorm_le 1 hQ
      simp only [pow_one] at h
      exact h.trans (pow_le_pow_left₀ hlogQ_nn (by linarith only [hlogQ_le]) 2)
    have hsum_h : ∑ h ∈ (gPrimaryBall Q).erase 1, (1 : ℝ) / (gPhi h : ℝ) ≤ (20 * L) ^ 2 := by
      have h1 : ∑ h ∈ (gPrimaryBall Q).erase 1, (1 : ℝ) / (gPhi h : ℝ) ≤
          ∑ h ∈ gPrimaryBall Q, (1 : ℝ) / (gPhi h : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ => by positivity
      exact h1.trans ((sum_inv_gPhi_le hQ).trans (pow_le_pow_left₀ hlogQ_nn (by linarith only [hlogQ_le]) 2))
    calc ∑ g ∈ gPrimaryBall Q, ∑ h ∈ (gPrimaryBall Q).erase 1, _
        ≤ ∑ g ∈ gPrimaryBall Q, ∑ h ∈ (gPrimaryBall Q).erase 1,
            20 * (L₀ : ℝ) * (J : ℝ) * C_α * (20 * L) ^ 4 * (C_β * (M_max : ℝ)) *
              ((gTau g : ℝ) / (gnorm g : ℝ)) * (1 / (gPhi h : ℝ)) :=
          Finset.sum_le_sum fun g hg => Finset.sum_le_sum fun h hh => hper_gh g hg h hh
      _ = 20 * (L₀ : ℝ) * (J : ℝ) * C_α * (20 * L) ^ 4 * (C_β * (M_max : ℝ)) *
            ((∑ g ∈ gPrimaryBall Q, (gTau g : ℝ) / (gnorm g : ℝ)) *
             (∑ h ∈ (gPrimaryBall Q).erase 1, (1 : ℝ) / (gPhi h : ℝ))) := by
          simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
      _ ≤ 20 * (L₀ : ℝ) * (J : ℝ) * C_α * (20 * L) ^ 4 * (C_β * (M_max : ℝ)) * ((20 * L) ^ 2 * (20 * L) ^ 2) := by
          have hmul := mul_le_mul hsum_g hsum_h (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_left hmul (by positivity)
      _ = _ := by ring
  -- Combine h = 1 and h ≠ 1
  have hsplit : ∑ g ∈ gPrimaryBall Q, ∑ h ∈ gPrimaryBall Q,
        (1 / (gPhi (gPrimaryLcm g h) : ℝ)) *
          ∑ c ∈ (gPrimaryBall Q).filter (fun c => 1 < gnorm c ∧ gnorm c ≤ L₀),
            (1 / (gPhi c : ℝ)) *
              (if hc : c = 0 then 0 else
                letI : Fintype (GaussianChar c) := fintypeGaussianChar hc
                ∑ χ ∈ (Finset.univ : Finset (GaussianChar c)).filter
                    (fun χ => gIsPrimitive χ ∧ IsEvenChar χ ∧ χ ≠ 1),
                  ∑ j ∈ Finset.range J,
                    ‖∑ m' ∈ gBoxM M_max (gnorm g) R j, α (primary (g * m')) * gCharEval χ m'‖ *
                    ‖∑ k' ∈ gBoxK K_max (gnorm h) (X / (gnorm g * gnorm h)) R j,
                        β (primary (h * k')) * gCharEval χ k'‖) =
      (∑ g ∈ gPrimaryBall Q, (1 / (gPhi (gPrimaryLcm g 1) : ℝ)) *
        ∑ c ∈ (gPrimaryBall Q).filter (fun c => 1 < gnorm c ∧ gnorm c ≤ L₀),
          (1 / (gPhi c : ℝ)) *
            (if hc : c = 0 then 0 else
              letI : Fintype (GaussianChar c) := fintypeGaussianChar hc
              ∑ χ ∈ (Finset.univ : Finset (GaussianChar c)).filter
                  (fun χ => gIsPrimitive χ ∧ IsEvenChar χ ∧ χ ≠ 1),
                ∑ j ∈ Finset.range J,
                  ‖∑ m' ∈ gBoxM M_max (gnorm g) R j, α (primary (g * m')) * gCharEval χ m'‖ *
                  ‖∑ k' ∈ gBoxK K_max (gnorm (1 : GaussianInt)) (X / (gnorm g * gnorm (1 : GaussianInt))) R j,
                      β (primary (1 * k')) * gCharEval χ k'‖)) +
      ∑ g ∈ gPrimaryBall Q, ∑ h ∈ (gPrimaryBall Q).erase 1,
        (1 / (gPhi (gPrimaryLcm g h) : ℝ)) *
          ∑ c ∈ (gPrimaryBall Q).filter (fun c => 1 < gnorm c ∧ gnorm c ≤ L₀),
            (1 / (gPhi c : ℝ)) *
              (if hc : c = 0 then 0 else
                letI : Fintype (GaussianChar c) := fintypeGaussianChar hc
                ∑ χ ∈ (Finset.univ : Finset (GaussianChar c)).filter
                    (fun χ => gIsPrimitive χ ∧ IsEvenChar χ ∧ χ ≠ 1),
                  ∑ j ∈ Finset.range J,
                    ‖∑ m' ∈ gBoxM M_max (gnorm g) R j, α (primary (g * m')) * gCharEval χ m'‖ *
                    ‖∑ k' ∈ gBoxK K_max (gnorm h) (X / (gnorm g * gnorm h)) R j,
                        β (primary (h * k')) * gCharEval χ k'‖) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun g _ => (Finset.add_sum_erase _ _ h1_mem).symm
  rw [hsplit]
  linarith only [hpiece_eq1, hpiece_ne1]

/-! ### Section 6: Unified Gaussian Bilinear Bombieri–Vinogradov Theorem -/

/-- **Unified Gaussian Bilinear Bombieri–Vinogradov Theorem**:
for any `A > 0`, `δ ∈ (0, 1/2]`, and coefficient/Siegel–Walfisz bounds `C_α, C_β, C_sw ≥ 1`,
there exists `C > 0` such that for all `X ≥ 2`, `Q ≤ √X / (log X)^(5 A + 700)`,
`M_max, K_max ≤ X^(1 - δ)`, and all `α, β` satisfying divisor/log bounds and Siegel–Walfisz on `β`,
the bilinear congruence error summed over `d ∈ gPrimaryBall Q` with `IsCoprime a d` is
`≤ C * X / (log X)^A`. -/
theorem gaussian_bilinear_bv (A δ C_α C_β C_sw : ℝ)
    (hA : 0 < A) (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2)
    (hCα : 1 ≤ C_α) (hCβ : 1 ≤ C_β) (hCsw : 1 ≤ C_sw) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
      ∀ Q : ℕ, 1 ≤ Q → Q ≤ X → (Q : ℝ) ≤ Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ (5 * A + 700) →
      ∀ M_max K_max : ℕ, (M_max : ℝ) ≤ (X : ℝ) ^ (1 - δ) → (K_max : ℝ) ≤ (X : ℝ) ^ (1 - δ) →
      ∀ α β : GaussianInt → ℂ,
        (∀ m ∈ gPrimaryBall M_max, ‖α m‖ ≤ C_α * (gTau m : ℝ)) →
        (∀ k ∈ gPrimaryBall K_max, ‖β k‖ ≤ C_β * (Real.log (X : ℝ) + 1)) →
        (∀ T : ℕ, T ≤ K_max → ∀ c : GaussianInt, IsPrimary c → 1 < gnorm c →
          (gnorm c : ℝ) ≤ (Real.log (X : ℝ)) ^ (5 * A + 700) →
          ∀ χ : GaussianChar c, gIsPrimitive χ → IsEvenChar χ → χ ≠ 1 →
            ‖∑ k ∈ gPrimaryBall T, β k * gCharEval χ k‖ ≤
              C_sw * (T : ℝ) / (Real.log (X : ℝ)) ^ (10 * A + 1400) +
              C_sw * (X : ℝ) ^ (δ / 2) * (Real.log (X : ℝ) + 1)) →
        (∀ h : GaussianInt, IsPrimary h → 2 ≤ gnorm h → ∀ T : ℕ, T ≤ K_max →
          ∀ c : GaussianInt, IsPrimary c → 1 < gnorm c →
          (gnorm c : ℝ) ≤ (Real.log (X : ℝ)) ^ (5 * A + 700) →
          ∀ χ : GaussianChar c, gIsPrimitive χ → IsEvenChar χ → χ ≠ 1 →
            ‖∑ k' ∈ gPrimaryBall (T / gnorm h), β (primary (h * k')) * gCharEval χ k'‖ ≤
              C_β * (Real.log (X : ℝ) + 1) ^ 2) →
        ∀ a : GaussianInt,
          ∑ d ∈ (gPrimaryBall Q).filter (fun d => IsCoprime a d),
            ‖gBilinearCongSum X M_max K_max α β d a - gBilinearMainSum X M_max K_max α β d‖ ≤
            C * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
  have hev1 := OAI.LargePrimeGaps.eventually_log_rpow_le_rpow (20 * A + 3000) (by linarith only [hδ] : (0 : ℝ) < δ / 8)
  have hev2 := Filter.eventually_ge_atTop (Real.exp 2)
  have hev := hev1.and hev2
  rw [Filter.eventually_atTop] at hev
  obtain ⟨X0, hX0⟩ := hev
  have hCα0 : 0 < C_α := by linarith only [hCα]
  have hCβ0 : 0 < C_β := by linarith only [hCβ]
  have hCsw0 : 0 < C_sw := by linarith only [hCsw]
  let N0 : ℕ := max 8 ⌈X0⌉₊
  let Csmall : ℝ := 10 ^ 8 * C_α * C_β * (N0 : ℝ) ^ 4 * (Real.log (N0 : ℝ) + 1) * (Real.log (N0 : ℝ)) ^ A
  let Cbig : ℝ := (10 : ℝ) ^ 20 * (40 : ℝ) ^ (80 : ℝ) * C_α * C_β * C_sw
  have hCbig_pos : 0 < Cbig := by
    have h1 : (0 : ℝ) < (10 : ℝ) ^ 20 := pow_pos (by norm_num) 20
    have h2 : (0 : ℝ) < (40 : ℝ) ^ (80 : ℝ) := Real.rpow_pos_of_pos (by norm_num) 80
    have h3 : (0 : ℝ) < (10 : ℝ) ^ 20 * (40 : ℝ) ^ (80 : ℝ) := mul_pos h1 h2
    have h4 : (0 : ℝ) < (10 : ℝ) ^ 20 * (40 : ℝ) ^ (80 : ℝ) * C_α := mul_pos h3 hCα0
    have h5 : (0 : ℝ) < (10 : ℝ) ^ 20 * (40 : ℝ) ^ (80 : ℝ) * C_α * C_β := mul_pos h4 hCβ0
    exact mul_pos h5 hCsw0
  refine ⟨max Csmall Cbig, ?_, ?_⟩
  · exact lt_of_lt_of_le hCbig_pos (le_max_right Csmall Cbig)
  intro X hX Q hQ hQX hQ_le M_max K_max hM_le hK_le α β hα hβ hsw hmult a
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  by_cases hsmall : X ≤ N0
  · have hM_leX : M_max ≤ X := by
      have h1 : (X : ℝ) ^ (1 - δ) ≤ (X : ℝ) := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hX1 (by linarith only [hδ] : 1 - δ ≤ 1)
      exact_mod_cast hM_le.trans h1
    have hK_leX : K_max ≤ X := by
      have h1 : (X : ℝ) ^ (1 - δ) ≤ (X : ℝ) := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hX1 (by linarith only [hδ] : 1 - δ ≤ 1)
      exact_mod_cast hK_le.trans h1
    have hXN0 : (X : ℝ) ≤ (N0 : ℝ) := by exact_mod_cast hsmall
    have hlogXN0 : Real.log (X : ℝ) ≤ Real.log (N0 : ℝ) := Real.log_le_log hXpos hXN0
    have hlogN0_pos : 0 < Real.log (N0 : ℝ) := lt_of_lt_of_le hlogX_pos hlogXN0
    have htau_bd : ∀ m ∈ gPrimaryBall M_max, (gTau m : ℝ) ≤ 20 * (N0 : ℝ) := by
      intro m hm
      have hsub : gDivisors m ⊆ gPrimaryBall (gnorm m) := fun e he => by
        rcases mem_gDivisors.1 he with ⟨hm0, hep, hed⟩
        exact mem_gPrimaryBall.2 ⟨hep, gnorm_le_of_dvd hm0 hed⟩
      have h1 : (gTau m : ℝ) ≤ ((gPrimaryBall (gnorm m)).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
      have h2 := card_gPrimaryBall_le_20 (gnorm m)
      have h3 : (gnorm m : ℝ) ≤ (N0 : ℝ) := by exact_mod_cast ((mem_gPrimaryBall.1 hm).2.trans hM_leX).trans hsmall
      linarith only [h1, h2, h3]
    have hterm_bd : ∀ d ∈ (gPrimaryBall Q).filter (fun d => IsCoprime a d),
        ‖gBilinearCongSum X M_max K_max α β d a - gBilinearMainSum X M_max K_max α β d‖ ≤
        8 * (20 * (N0 : ℝ)) ^ 3 * C_α * C_β * (Real.log (N0 : ℝ) + 1) := by
      intro d hd
      have hd0 : d ≠ 0 := isPrimary_ne_zero (mem_gPrimaryBall.1 (Finset.mem_filter.1 hd).1).1
      have hphi1 : (1 : ℝ) ≤ (gPhi d : ℝ) := by exact_mod_cast gPhi_pos hd0
      have hmk_bd : ∀ (P : GaussianInt → GaussianInt → Prop) [DecidablePred (fun p : GaussianInt × GaussianInt => P p.1 p.2)],
          ∀ (fP : GaussianInt → Finset GaussianInt),
            (∀ m, fP m ⊆ gPrimaryBall K_max) →
            ‖∑ m ∈ gPrimaryBall M_max, ∑ k ∈ fP m, α m * β k‖ ≤
              (20 * (N0 : ℝ)) ^ 3 * C_α * C_β * (Real.log (N0 : ℝ) + 1) := by
        intro _ _ fP hfP
        calc ‖∑ m ∈ gPrimaryBall M_max, ∑ k ∈ fP m, α m * β k‖
            ≤ ∑ m ∈ gPrimaryBall M_max, ∑ k ∈ fP m, ‖α m * β k‖ :=
              (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => norm_sum_le _ _)
          _ ≤ ∑ _m ∈ gPrimaryBall M_max, ∑ _k ∈ gPrimaryBall K_max,
                (C_α * (20 * (N0 : ℝ))) * (C_β * (Real.log (N0 : ℝ) + 1)) := by
              refine Finset.sum_le_sum fun m hm => ?_
              refine (Finset.sum_le_sum_of_subset_of_nonneg (hfP m) fun _ _ _ => norm_nonneg _).trans ?_
              refine Finset.sum_le_sum fun k hk => ?_
              rw [norm_mul]
              exact mul_le_mul ((hα m hm).trans (mul_le_mul_of_nonneg_left (htau_bd m hm) (by positivity)))
                ((hβ k hk).trans (mul_le_mul_of_nonneg_left (by linarith only [hlogXN0]) (by positivity)))
                (norm_nonneg _) (by positivity)
          _ = ((gPrimaryBall M_max).card : ℝ) * (((gPrimaryBall K_max).card : ℝ) *
                ((C_α * (20 * (N0 : ℝ))) * (C_β * (Real.log (N0 : ℝ) + 1)))) := by simp
          _ ≤ (20 * (N0 : ℝ)) * ((20 * (N0 : ℝ)) * ((C_α * (20 * (N0 : ℝ))) * (C_β * (Real.log (N0 : ℝ) + 1)))) := by
              have hMcard : ((gPrimaryBall M_max).card : ℝ) ≤ 20 * (N0 : ℝ) :=
                (card_gPrimaryBall_le_20 M_max).trans (by
                  have : (M_max : ℝ) ≤ (N0 : ℝ) := by exact_mod_cast hM_leX.trans hsmall
                  linarith only [this])
              have hKcard : ((gPrimaryBall K_max).card : ℝ) ≤ 20 * (N0 : ℝ) :=
                (card_gPrimaryBall_le_20 K_max).trans (by
                  have : (K_max : ℝ) ≤ (N0 : ℝ) := by exact_mod_cast hK_leX.trans hsmall
                  linarith only [this])
              gcongr
          _ = (20 * (N0 : ℝ)) ^ 3 * C_α * C_β * (Real.log (N0 : ℝ) + 1) := by ring
      have hcong : ‖gBilinearCongSum X M_max K_max α β d a‖ ≤
          4 * ((20 * (N0 : ℝ)) ^ 3 * C_α * C_β * (Real.log (N0 : ℝ) + 1)) := by
        unfold gBilinearCongSum
        calc ‖∑ u ∈ gUnits, _‖ ≤ ∑ u ∈ gUnits, ‖∑ m ∈ gPrimaryBall M_max,
                ∑ k ∈ (gPrimaryBall K_max).filter (fun k => gnorm m * gnorm k ≤ X ∧ gModMk d (u * m * k) = gModMk d a),
                  α m * β k‖ := norm_sum_le _ _
          _ ≤ ∑ _u ∈ gUnits, ((20 * (N0 : ℝ)) ^ 3 * C_α * C_β * (Real.log (N0 : ℝ) + 1)) :=
              Finset.sum_le_sum fun u _ => hmk_bd (fun _ _ => True) _ (fun _ => Finset.filter_subset _ _)
          _ = 4 * ((20 * (N0 : ℝ)) ^ 3 * C_α * C_β * (Real.log (N0 : ℝ) + 1)) := by
              rw [Finset.sum_const, card_gUnits, nsmul_eq_mul]; norm_num
      have hmain : ‖gBilinearMainSum X M_max K_max α β d‖ ≤
          4 * ((20 * (N0 : ℝ)) ^ 3 * C_α * C_β * (Real.log (N0 : ℝ) + 1)) := by
        unfold gBilinearMainSum
        rw [norm_mul, norm_div, show ‖(4 : ℂ)‖ = 4 by norm_num, Complex.norm_natCast]
        have h4 : 4 / (gPhi d : ℝ) ≤ 4 := div_le_self (by norm_num) hphi1
        exact mul_le_mul h4 (hmk_bd (fun _ _ => True) _ (fun _ => Finset.filter_subset _ _)) (norm_nonneg _) (by norm_num)
      exact (norm_sub_le _ _).trans (by linarith only [hcong, hmain])
    have hcard_d : (((gPrimaryBall Q).filter (fun d => IsCoprime a d)).card : ℝ) ≤ 20 * (N0 : ℝ) := by
      have h1 : (((gPrimaryBall Q).filter (fun d => IsCoprime a d)).card : ℝ) ≤ ((gPrimaryBall Q).card : ℝ) := by
        exact_mod_cast Finset.card_filter_le _ _
      have h2 := card_gPrimaryBall_le_20 Q
      have h3 : (Q : ℝ) ≤ (N0 : ℝ) := by exact_mod_cast hQX.trans hsmall
      linarith only [h1, h2, h3]
    have hlogA : (Real.log (X : ℝ)) ^ A ≤ (Real.log (N0 : ℝ)) ^ A :=
      Real.rpow_le_rpow hlogX_pos.le hlogXN0 hA.le
    calc ∑ d ∈ (gPrimaryBall Q).filter (fun d => IsCoprime a d),
            ‖gBilinearCongSum X M_max K_max α β d a - gBilinearMainSum X M_max K_max α β d‖
        ≤ (((gPrimaryBall Q).filter (fun d => IsCoprime a d)).card : ℝ) *
            (8 * (20 * (N0 : ℝ)) ^ 3 * C_α * C_β * (Real.log (N0 : ℝ) + 1)) :=
          (Finset.sum_le_sum hterm_bd).trans_eq (by simp)
      _ ≤ (20 * (N0 : ℝ)) * (8 * (20 * (N0 : ℝ)) ^ 3 * C_α * C_β * (Real.log (N0 : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_right hcard_d (by positivity)
      _ = 1280000 * C_α * C_β * (N0 : ℝ) ^ 4 * (Real.log (N0 : ℝ) + 1) := by ring
      _ ≤ (Csmall / (Real.log (N0 : ℝ)) ^ A) * (X : ℝ) := by
          dsimp only [Csmall]
          have hr : 10 ^ 8 * C_α * C_β * (N0 : ℝ) ^ 4 * (Real.log (N0 : ℝ) + 1) * (Real.log (N0 : ℝ)) ^ A /
              (Real.log (N0 : ℝ)) ^ A =
              10 ^ 8 * C_α * C_β * (N0 : ℝ) ^ 4 * (Real.log (N0 : ℝ) + 1) :=
            mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos hlogN0_pos A).ne'
          rw [hr]
          have hnn : 0 ≤ C_α * C_β * (N0 : ℝ) ^ 4 * (Real.log (N0 : ℝ) + 1) := by positivity
          nlinarith only [hnn, hX1]
      _ ≤ (Csmall / (Real.log (X : ℝ)) ^ A) * (X : ℝ) :=
          mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_left (by dsimp only [Csmall]; positivity)
              (Real.rpow_pos_of_pos hlogX_pos A) hlogA) hXpos.le
      _ = Csmall * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by ring
      _ ≤ max Csmall Cbig * (X : ℝ) / (Real.log (X : ℝ)) ^ A :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hXpos.le) (by positivity)
  · -- Large X > N0: assemble primitive reduction + fine-box split + Pieces 1, 2, 3
    push Not at hsmall
    have hX_ge_X0 : X0 ≤ (X : ℝ) := by
      have h1 : (⌈X0⌉₊ : ℝ) ≤ (N0 : ℝ) := by exact_mod_cast le_max_right 8 ⌈X0⌉₊
      have h2 : (N0 : ℝ) < (X : ℝ) := by exact_mod_cast hsmall
      linarith only [Nat.le_ceil X0, h1, h2]
    obtain ⟨hpoly_le, hexp2⟩ := hX0 (X : ℝ) hX_ge_X0
    let lX : ℝ := Real.log (X : ℝ)
    let L : ℝ := lX + 1
    have hlX2 : 2 ≤ lX := by
      calc (2 : ℝ) = Real.log (Real.exp 2) := (Real.log_exp 2).symm
        _ ≤ Real.log (X : ℝ) := Real.log_le_log (Real.exp_pos 2) hexp2
    have hlX1 : 1 ≤ lX := by linarith only [hlX2]
    have hlX0 : 0 < lX := by linarith only [hlX2]
    have hL_le : L ≤ 2 * lX := by dsimp only [L]; linarith only [hlX2]
    have h20L_le : 20 * L ≤ 40 * lX := by linarith only [hL_le]
    let Δ : ℝ := lX ^ (-(4 * A + 600))
    have hΔpos : 0 < Δ := Real.rpow_pos_of_pos hlX0 _
    have hΔ1 : Δ ≤ 1 := by
      dsimp only [Δ]
      rw [Real.rpow_neg hlX0.le]
      exact inv_le_one_of_one_le₀ (Real.one_le_rpow hlX1 (by linarith only [hA]))
    let R : ℝ := 1 + Δ
    have hR1 : 1 < R := by dsimp only [R]; linarith only [hΔpos]
    have hlogR_ge : Δ / 2 ≤ Real.log R := by
      -- log(1 + Δ) ≥ Δ / (1 + Δ) ≥ Δ / 2 for Δ ∈ (0, 1]
      have h1 : 1 - 1 / R ≤ Real.log R := by
        have := Real.log_le_sub_one_of_pos (inv_pos.2 (by linarith only [hR1] : 0 < R))
        rw [Real.log_inv] at this
        linarith only [this, one_div R]
      have h2 : 1 - 1 / R = Δ / R := by dsimp only [R]; field_simp [(by linarith only [hΔpos] : (1 : ℝ) + Δ ≠ 0)]; ring
      have h3 : Δ / 2 ≤ Δ / R := div_le_div_of_nonneg_left hΔpos.le (by linarith only [hR1]) (by dsimp only [R]; linarith only [hΔ1])
      linarith only [h1, h2, h3]
    let J : ℕ := ⌈lX / Real.log R⌉₊ + 1
    have hJ_gt : ∀ g h : GaussianInt, ((X / (gnorm g * gnorm h) : ℕ) : ℝ) < R ^ J := by
      intro g h
      have hY_le : ((X / (gnorm g * gnorm h) : ℕ) : ℝ) ≤ (X : ℝ) := by exact_mod_cast Nat.div_le_self X _
      have hlogR_pos : 0 < Real.log R := lt_of_lt_of_le (by positivity) hlogR_ge
      have hlt : lX < (J : ℝ) * Real.log R := by
        have hc : lX / Real.log R ≤ (⌈lX / Real.log R⌉₊ : ℝ) := Nat.le_ceil _
        have hJ_eq : (J : ℝ) = (⌈lX / Real.log R⌉₊ : ℝ) + 1 := by dsimp only [J]; push_cast; ring
        have hmul := (div_le_iff₀ hlogR_pos).1 hc
        nlinarith only [hmul, hJ_eq, hlogR_pos]
      have hexp : (X : ℝ) < R ^ J := by
        calc (X : ℝ) = Real.exp lX := (Real.exp_log hXpos).symm
          _ < Real.exp ((J : ℝ) * Real.log R) := Real.exp_lt_exp.2 hlt
          _ = R ^ J := by rw [← Real.log_pow, Real.exp_log (pow_pos (by linarith only [hR1]) J)]
      exact lt_of_le_of_lt hY_le hexp
    have hJ_le : (J : ℝ) ≤ 4 * lX ^ (4 * A + 601) := by
      have h1 : (J : ℝ) ≤ lX / Real.log R + 2 := by
        have := Nat.ceil_lt_add_one (div_nonneg hlX0.le (lt_of_lt_of_le (by positivity) hlogR_ge).le)
        have hJ_eq : (J : ℝ) = (⌈lX / Real.log R⌉₊ : ℝ) + 1 := by dsimp only [J]; push_cast; ring
        linarith only [this, hJ_eq]
      have h2 : lX / Real.log R ≤ 2 * lX ^ (4 * A + 601) := by
        calc lX / Real.log R ≤ lX / (Δ / 2) := div_le_div_of_nonneg_left hlX0.le (by positivity) hlogR_ge
          _ = 2 * (lX * lX ^ (4 * A + 600)) := by
              dsimp only [Δ]; rw [Real.rpow_neg hlX0.le, div_div_eq_mul_div, div_inv_eq_mul]; ring
          _ = 2 * lX ^ (4 * A + 601) := by
              rw [← Real.rpow_one_add' hlX0.le (by linarith only [hA])]
              congr 2; ring
      have hpow1 : 1 ≤ lX ^ (4 * A + 601) := Real.one_le_rpow hlX1 (by linarith only [hA])
      linarith only [h1, h2, hpow1]
    let L₀ : ℕ := ⌊lX ^ (5 * A + 700)⌋₊
    have hL₀_ge_half : lX ^ (5 * A + 700) / 2 ≤ (L₀ : ℝ) := by
      have hpow2 : (2 : ℝ) ≤ lX ^ (5 * A + 700) := by
        calc (2 : ℝ) ≤ lX := hlX2
          _ = lX ^ (1 : ℝ) := (Real.rpow_one lX).symm
          _ ≤ lX ^ (5 * A + 700) := Real.rpow_le_rpow_of_exponent_le hlX1 (by linarith only [hA])
      have := Nat.lt_floor_add_one (lX ^ (5 * A + 700))
      linarith only [this, hpow2]
    have hL₀1 : 1 ≤ L₀ := by
      have : (1 : ℝ) ≤ (L₀ : ℝ) := by
        have h2 : (2 : ℝ) ≤ lX ^ (5 * A + 700) := by
          calc (2 : ℝ) ≤ lX := hlX2
            _ = lX ^ (1 : ℝ) := (Real.rpow_one lX).symm
            _ ≤ lX ^ (5 * A + 700) := Real.rpow_le_rpow_of_exponent_le hlX1 (by linarith only [hA])
        linarith only [hL₀_ge_half, h2]
      exact_mod_cast this
    have hL₀_le : (L₀ : ℝ) ≤ lX ^ (5 * A + 700) := Nat.floor_le (by positivity)
    -- Apply bilinear_char_sum_reduction and split gShiftedBilinSum into separated (small + large) + boundary
    have hred := bilinear_char_sum_reduction (X := X) (M_max := M_max) (K_max := K_max) hQ α β a
    have hsplit_tot :
        ∑ g ∈ gPrimaryBall Q, ∑ h ∈ gPrimaryBall Q,
          (1 / (gPhi (gPrimaryLcm g h) : ℝ)) *
            ∑ c ∈ (gPrimaryBall Q).filter (fun c => 1 < gnorm c),
              (1 / (gPhi c : ℝ)) *
                (if hc : c = 0 then 0 else
                  letI : Fintype (GaussianChar c) := fintypeGaussianChar hc
                  ∑ χ ∈ (Finset.univ : Finset (GaussianChar c)).filter
                      (fun χ => gIsPrimitive χ ∧ IsEvenChar χ ∧ χ ≠ 1),
                    ‖gShiftedBilinSum X M_max K_max α β g h χ‖) ≤
        (∑ g ∈ gPrimaryBall Q, ∑ h ∈ gPrimaryBall Q,
          (1 / (gPhi (gPrimaryLcm g h) : ℝ)) *
            ∑ c ∈ (gPrimaryBall Q).filter (fun c => 1 < gnorm c ∧ gnorm c ≤ L₀),
              (1 / (gPhi c : ℝ)) *
                (if hc : c = 0 then 0 else
                  letI : Fintype (GaussianChar c) := fintypeGaussianChar hc
                  ∑ χ ∈ (Finset.univ : Finset (GaussianChar c)).filter
                      (fun χ => gIsPrimitive χ ∧ IsEvenChar χ ∧ χ ≠ 1),
                    ∑ j ∈ Finset.range J,
                      ‖∑ m' ∈ gBoxM M_max (gnorm g) R j, α (primary (g * m')) * gCharEval χ m'‖ *
                      ‖∑ k' ∈ gBoxK K_max (gnorm h) (X / (gnorm g * gnorm h)) R j,
                          β (primary (h * k')) * gCharEval χ k'‖)) +
        (∑ g ∈ gPrimaryBall Q, ∑ h ∈ gPrimaryBall Q,
          (1 / (gPhi (gPrimaryLcm g h) : ℝ)) *
            ∑ c ∈ (gPrimaryBall Q).filter (fun c => L₀ < gnorm c),
              (1 / (gPhi c : ℝ)) *
                (if hc : c = 0 then 0 else
                  letI : Fintype (GaussianChar c) := fintypeGaussianChar hc
                  ∑ χ ∈ (Finset.univ : Finset (GaussianChar c)).filter
                      (fun χ => gIsPrimitive χ ∧ IsEvenChar χ ∧ χ ≠ 1),
                    ∑ j ∈ Finset.range J,
                      ‖∑ m' ∈ gBoxM M_max (gnorm g) R j, α (primary (g * m')) * gCharEval χ m'‖ *
                      ‖∑ k' ∈ gBoxK K_max (gnorm h) (X / (gnorm g * gnorm h)) R j,
                          β (primary (h * k')) * gCharEval χ k'‖)) +
        (∑ g ∈ gPrimaryBall Q, ∑ h ∈ gPrimaryBall Q,
          (1 / (gPhi (gPrimaryLcm g h) : ℝ)) *
            ∑ c ∈ (gPrimaryBall Q).filter (fun c => 1 < gnorm c),
              (1 / (gPhi c : ℝ)) *
                (if hc : c = 0 then 0 else
                  letI : Fintype (GaussianChar c) := fintypeGaussianChar hc
                  ∑ χ ∈ (Finset.univ : Finset (GaussianChar c)).filter
                      (fun χ => gIsPrimitive χ ∧ IsEvenChar χ ∧ χ ≠ 1),
                    ‖∑ z' ∈ (gPrimaryBall (X / (gnorm g * gnorm h))).filter
                        (fun z' => ((X / (gnorm g * gnorm h) : ℕ) : ℝ) / R < (gnorm z' : ℝ)),
                      gBoundaryCoeff X M_max K_max α β g h R J z' * gCharEval χ z'‖)) := by
      simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun g hg => Finset.sum_le_sum fun h hh => ?_
      have hgp := (mem_gPrimaryBall.1 hg).1
      have hhp := (mem_gPrimaryBall.1 hh).1
      rw [← mul_add, ← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      -- Split c ∈ (1 < gnorm c) into (≤ L₀) and (> L₀) for the separated term
      have hsep_split : ∀ (F : GaussianInt → ℝ),
          ∑ c ∈ (gPrimaryBall Q).filter (fun c => 1 < gnorm c), F c =
            (∑ c ∈ (gPrimaryBall Q).filter (fun c => 1 < gnorm c ∧ gnorm c ≤ L₀), F c) +
            (∑ c ∈ (gPrimaryBall Q).filter (fun c => L₀ < gnorm c), F c) := by
        intro F
        have hdisj : Disjoint ((gPrimaryBall Q).filter (fun c => 1 < gnorm c ∧ gnorm c ≤ L₀))
            ((gPrimaryBall Q).filter (fun c => L₀ < gnorm c)) := by
          rw [Finset.disjoint_left]; intro c h1 h2
          have := (Finset.mem_filter.1 h1).2.2; have := (Finset.mem_filter.1 h2).2; omega
        rw [← Finset.sum_union hdisj]
        congr 1; ext c; simp only [Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro ⟨hc, h1⟩
          by_cases hle : gnorm c ≤ L₀
          · exact Or.inl ⟨hc, h1, hle⟩
          · exact Or.inr ⟨hc, by omega⟩
        · rintro (⟨hc, h1, _⟩ | ⟨hc, hgt⟩)
          · exact ⟨hc, h1⟩
          · exact ⟨hc, by omega⟩
      rw [← hsep_split, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun c _ => ?_
      rw [← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      split_ifs with hc
      · simp
      · rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun χ hχ => ?_
        have hev := (Finset.mem_filter.1 hχ).2.2.1
        rw [gShiftedBilinSum_split hgp hhp hev hΔpos J (hJ_gt g h)]
        refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        rw [norm_mul]
    -- Apply Pieces 1, 2, 3
    have hP1 := boundary_strip_total_bound hX hQ hQX hCα hCβ hΔpos hΔ1 hα hβ J
    have hP2 := separated_large_cond_bound hX hQ hQX hL₀1 hCα hCβ hΔpos hα hβ J
    have hP3 := separated_small_cond_bound (E := 10 * A + 1400) (δ := δ) hX hQ hQX hCα hCβ hCsw hΔpos hα
      (fun T hT c hcp hgt hle χ hpr hev hne => hsw T hT c hcp hgt ((by exact_mod_cast hle : (gnorm c : ℝ) ≤ (L₀ : ℝ)).trans hL₀_le) χ hpr hev hne)
      (fun h hhp hge2 T hT c hcp hgt hle χ hpr hev hne => hmult h hhp hge2 T hT c hcp hgt ((by exact_mod_cast hle : (gnorm c : ℝ) ≤ (L₀ : ℝ)).trans hL₀_le) χ hpr hev hne) J
    -- Bound every term by a small multiple of X / lX^A!
    have hlog_pow : ∀ p : ℝ, 0 ≤ p → p ≤ 20 * A + 3000 → lX ^ p ≤ (X : ℝ) ^ (δ / 8) := fun p _ hp =>
      (Real.rpow_le_rpow_of_exponent_le hlX1 hp).trans hpoly_le
    have hX_pow_save : ∀ e : ℝ, δ / 4 ≤ e → ∀ p : ℝ, 0 ≤ p → p ≤ 20 * A + 3000 →
        (X : ℝ) ^ (1 - e) * lX ^ p ≤ (X : ℝ) / lX ^ A := by
      intro e he p hp hp_le
      rw [le_div_iff₀ (Real.rpow_pos_of_pos hlX0 A), mul_assoc, ← Real.rpow_add hlX0]
      have h1 : lX ^ (p + A) ≤ (X : ℝ) ^ (δ / 4) := by
        have hhalf : (p + A) / 2 ≤ 20 * A + 3000 := by linarith only [hA, hp_le]
        have hle1 := hlog_pow ((p + A) / 2) (by linarith only [hp, hA]) hhalf
        have hsq : lX ^ (p + A) = (lX ^ ((p + A) / 2)) ^ 2 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hlX0.le]; congr 1; push_cast; ring
        have hsqX : ((X : ℝ) ^ (δ / 8)) ^ 2 = (X : ℝ) ^ (δ / 4) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hXpos.le]; congr 1; push_cast; ring
        rw [hsq, ← hsqX]
        exact pow_le_pow_left₀ (by positivity) hle1 2
      have h2 : (X : ℝ) ^ (δ / 4) ≤ (X : ℝ) ^ e := Real.rpow_le_rpow_of_exponent_le hX1 he
      calc (X : ℝ) ^ (1 - e) * lX ^ (p + A)
          ≤ (X : ℝ) ^ (1 - e) * (X : ℝ) ^ e := mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)
        _ = (X : ℝ) := by rw [← Real.rpow_add hXpos]; simp
    have hlogQ_le_lX : Real.log (Q : ℝ) + 1 ≤ 2 * lX := by
      have hQpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
      have := Real.log_le_log hQpos (by exact_mod_cast hQX : (Q : ℝ) ≤ (X : ℝ))
      linarith only [this, hlX2]
    have houter : 4 * (20 * (Real.log (Q : ℝ) + 1)) ^ 2 ≤ 4 * (40 * lX) ^ 2 := by
      have hQnn : 0 ≤ Real.log (Q : ℝ) + 1 := by
        have hQ1 : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ
        linarith only [Real.log_nonneg hQ1]
      have h1 : 20 * (Real.log (Q : ℝ) + 1) ≤ 40 * lX := by linarith only [hlogQ_le_lX]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith only [hQnn]) h1 2) (by norm_num)
    -- Piece 1 bound × outer ≤ 10^10 * 40^80 * C_α * C_β * C_sw * X / lX^A
    have hP1_final : (4 * (40 * lX) ^ 2) * ((10 ^ 8 : ℝ) * C_α * C_β * (20 * L) ^ 74 *
        (Δ ^ (1 / 4 : ℝ) * (X : ℝ) +
          (Q : ℝ) * Real.sqrt (X : ℝ) * Δ ^ (1 / 4 : ℝ) +
          (Q : ℝ) ^ (5 / 4 : ℝ) * (X : ℝ) ^ (3 / 8 : ℝ) +
          (Q : ℝ) ^ (3 / 2 : ℝ) * (X : ℝ) ^ (1 / 4 : ℝ) +
          (X : ℝ) ^ (7 / 8 : ℝ) + (X : ℝ) ^ (3 / 4 : ℝ))) ≤
        10 ^ 10 * (40 : ℝ) ^ (80 : ℝ) * C_α * C_β * C_sw * ((X : ℝ) / lX ^ A) := by
      have hΔ14 : Δ ^ (1 / 4 : ℝ) = lX ^ (-(A + 150)) := by
        dsimp only [Δ]; rw [← Real.rpow_mul hlX0.le]; congr 1; ring
      have ht1 : lX ^ 76 * (Δ ^ (1 / 4 : ℝ) * (X : ℝ)) ≤ (X : ℝ) / lX ^ A := by
        rw [hΔ14, ← mul_assoc, ← Real.rpow_natCast lX 76, ← Real.rpow_add hlX0,
          div_eq_mul_inv (X : ℝ), ← Real.rpow_neg hlX0.le, mul_comm (X : ℝ)]
        exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hlX1 (by push_cast; linarith only [hA])) hXpos.le
      have ht2 : lX ^ 76 * ((Q : ℝ) * Real.sqrt (X : ℝ) * Δ ^ (1 / 4 : ℝ)) ≤ (X : ℝ) / lX ^ A := by
        have hQsq : (Q : ℝ) * Real.sqrt (X : ℝ) ≤ (X : ℝ) := by
          have h1 := mul_le_mul_of_nonneg_right hQ_le (Real.sqrt_nonneg (X : ℝ))
          have hsq : Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ) = (X : ℝ) := Real.mul_self_sqrt hXpos.le
          have hden : 1 ≤ lX ^ (5 * A + 700) := Real.one_le_rpow hlX1 (by linarith only [hA])
          calc (Q : ℝ) * Real.sqrt (X : ℝ) ≤ Real.sqrt (X : ℝ) / lX ^ (5 * A + 700) * Real.sqrt (X : ℝ) := h1
            _ = (X : ℝ) / lX ^ (5 * A + 700) := by rw [div_mul_eq_mul_div, hsq]
            _ ≤ (X : ℝ) := div_le_self hXpos.le hden
        calc lX ^ 76 * ((Q : ℝ) * Real.sqrt (X : ℝ) * Δ ^ (1 / 4 : ℝ))
            ≤ lX ^ 76 * ((X : ℝ) * Δ ^ (1 / 4 : ℝ)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hQsq (by positivity)) (pow_nonneg hlX0.le 76)
          _ = lX ^ 76 * (Δ ^ (1 / 4 : ℝ) * (X : ℝ)) := by ring
          _ ≤ (X : ℝ) / lX ^ A := ht1
      have ht3 : lX ^ 76 * ((Q : ℝ) ^ (5 / 4 : ℝ) * (X : ℝ) ^ (3 / 8 : ℝ)) ≤ (X : ℝ) / lX ^ A := by
        have hQ54 : (Q : ℝ) ^ (5 / 4 : ℝ) ≤ (X : ℝ) ^ (5 / 8 : ℝ) / lX ^ ((5 / 4 : ℝ) * (5 * A + 700)) := by
          calc (Q : ℝ) ^ (5 / 4 : ℝ) ≤ (Real.sqrt (X : ℝ) / lX ^ (5 * A + 700)) ^ (5 / 4 : ℝ) :=
                Real.rpow_le_rpow (Nat.cast_nonneg _) hQ_le (by norm_num)
            _ = (X : ℝ) ^ (5 / 8 : ℝ) / lX ^ ((5 / 4 : ℝ) * (5 * A + 700)) := by
                rw [Real.div_rpow (Real.sqrt_nonneg _) (by positivity), Real.sqrt_eq_rpow,
                  ← Real.rpow_mul hXpos.le, ← Real.rpow_mul hlX0.le]
                congr 2 <;> ring
        have hXprod : (X : ℝ) ^ (5 / 8 : ℝ) * (X : ℝ) ^ (3 / 8 : ℝ) = (X : ℝ) := by
          rw [← Real.rpow_add hXpos]; norm_num
        calc lX ^ 76 * ((Q : ℝ) ^ (5 / 4 : ℝ) * (X : ℝ) ^ (3 / 8 : ℝ))
            ≤ lX ^ 76 * ((X : ℝ) ^ (5 / 8 : ℝ) / lX ^ ((5 / 4 : ℝ) * (5 * A + 700)) * (X : ℝ) ^ (3 / 8 : ℝ)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hQ54 (by positivity)) (pow_nonneg hlX0.le 76)
          _ = (X : ℝ) * (lX ^ (76 : ℝ) / lX ^ ((5 / 4 : ℝ) * (5 * A + 700))) := by
              rw [← Real.rpow_natCast lX 76]; push_cast
              calc lX ^ (76 : ℝ) * ((X : ℝ) ^ (5 / 8 : ℝ) / lX ^ ((5 / 4 : ℝ) * (5 * A + 700)) * (X : ℝ) ^ (3 / 8 : ℝ))
                  = ((X : ℝ) ^ (5 / 8 : ℝ) * (X : ℝ) ^ (3 / 8 : ℝ)) * (lX ^ (76 : ℝ) / lX ^ ((5 / 4 : ℝ) * (5 * A + 700))) := by ring
                _ = _ := by rw [hXprod]
          _ ≤ (X : ℝ) / lX ^ A := by
              rw [← Real.rpow_sub hlX0, div_eq_mul_inv (X : ℝ), ← Real.rpow_neg hlX0.le]
              exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hlX1 (by linarith only [hA])) hXpos.le
      have ht4 : lX ^ 76 * ((Q : ℝ) ^ (3 / 2 : ℝ) * (X : ℝ) ^ (1 / 4 : ℝ)) ≤ (X : ℝ) / lX ^ A := by
        have hQ32 : (Q : ℝ) ^ (3 / 2 : ℝ) ≤ (X : ℝ) ^ (3 / 4 : ℝ) / lX ^ ((3 / 2 : ℝ) * (5 * A + 700)) := by
          calc (Q : ℝ) ^ (3 / 2 : ℝ) ≤ (Real.sqrt (X : ℝ) / lX ^ (5 * A + 700)) ^ (3 / 2 : ℝ) :=
                Real.rpow_le_rpow (Nat.cast_nonneg _) hQ_le (by norm_num)
            _ = (X : ℝ) ^ (3 / 4 : ℝ) / lX ^ ((3 / 2 : ℝ) * (5 * A + 700)) := by
                rw [Real.div_rpow (Real.sqrt_nonneg _) (by positivity), Real.sqrt_eq_rpow,
                  ← Real.rpow_mul hXpos.le, ← Real.rpow_mul hlX0.le]
                congr 2 <;> ring
        have hXprod : (X : ℝ) ^ (3 / 4 : ℝ) * (X : ℝ) ^ (1 / 4 : ℝ) = (X : ℝ) := by
          rw [← Real.rpow_add hXpos]; norm_num
        calc lX ^ 76 * ((Q : ℝ) ^ (3 / 2 : ℝ) * (X : ℝ) ^ (1 / 4 : ℝ))
            ≤ lX ^ 76 * ((X : ℝ) ^ (3 / 4 : ℝ) / lX ^ ((3 / 2 : ℝ) * (5 * A + 700)) * (X : ℝ) ^ (1 / 4 : ℝ)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hQ32 (by positivity)) (pow_nonneg hlX0.le 76)
          _ = (X : ℝ) * (lX ^ (76 : ℝ) / lX ^ ((3 / 2 : ℝ) * (5 * A + 700))) := by
              rw [← Real.rpow_natCast lX 76]; push_cast
              calc lX ^ (76 : ℝ) * ((X : ℝ) ^ (3 / 4 : ℝ) / lX ^ ((3 / 2 : ℝ) * (5 * A + 700)) * (X : ℝ) ^ (1 / 4 : ℝ))
                  = ((X : ℝ) ^ (3 / 4 : ℝ) * (X : ℝ) ^ (1 / 4 : ℝ)) * (lX ^ (76 : ℝ) / lX ^ ((3 / 2 : ℝ) * (5 * A + 700))) := by ring
                _ = _ := by rw [hXprod]
          _ ≤ (X : ℝ) / lX ^ A := by
              rw [← Real.rpow_sub hlX0, div_eq_mul_inv (X : ℝ), ← Real.rpow_neg hlX0.le]
              exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hlX1 (by linarith only [hA])) hXpos.le
      have ht5 : lX ^ 76 * (X : ℝ) ^ (7 / 8 : ℝ) ≤ (X : ℝ) / lX ^ A := by
        rw [mul_comm, ← Real.rpow_natCast lX 76, show (7 / 8 : ℝ) = 1 - (1 / 8 : ℝ) by norm_num]
        push_cast
        exact hX_pow_save (1 / 8) (by linarith only [hδ2]) 76 (by norm_num) (by linarith only [hA])
      have ht6 : lX ^ 76 * (X : ℝ) ^ (3 / 4 : ℝ) ≤ (X : ℝ) / lX ^ A := by
        rw [mul_comm, ← Real.rpow_natCast lX 76, show (3 / 4 : ℝ) = 1 - (1 / 4 : ℝ) by norm_num]
        push_cast
        exact hX_pow_save (1 / 4) (by linarith only [hδ2]) 76 (by norm_num) (by linarith only [hA])
      have hpow74 : (20 * L) ^ 74 ≤ (40 * lX) ^ 74 := pow_le_pow_left₀ (by linarith only [hlX0, hL_le] : 0 ≤ 20 * L) h20L_le 74
      have h40 : (40 : ℝ) ^ (76 : ℝ) ≤ (40 : ℝ) ^ (80 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      have h40_76_nn : (0 : ℝ) ≤ (40 : ℝ) ^ (76 : ℝ) := Real.rpow_nonneg (by norm_num) 76
      have h40_80_nn : (0 : ℝ) ≤ (40 : ℝ) ^ (80 : ℝ) := Real.rpow_nonneg (by norm_num) 80
      have h40_eq : (40 * lX) ^ 2 * (40 * lX) ^ 74 = (40 : ℝ) ^ (76 : ℝ) * lX ^ 76 := by
        rw [← pow_add, mul_pow, ← Real.rpow_natCast (40 : ℝ) 76]; push_cast; rfl
      have halg1 : ∀ p74 : ℝ,
          (4 * (40 * lX) ^ 2) * ((10 ^ 8 : ℝ) * C_α * C_β * p74 *
            (Δ ^ (1 / 4 : ℝ) * (X : ℝ) +
              (Q : ℝ) * Real.sqrt (X : ℝ) * Δ ^ (1 / 4 : ℝ) +
              (Q : ℝ) ^ (5 / 4 : ℝ) * (X : ℝ) ^ (3 / 8 : ℝ) +
              (Q : ℝ) ^ (3 / 2 : ℝ) * (X : ℝ) ^ (1 / 4 : ℝ) +
              (X : ℝ) ^ (7 / 8 : ℝ) + (X : ℝ) ^ (3 / 4 : ℝ))) =
          (4 * (10 ^ 8 : ℝ) * C_α * C_β) * (((40 * lX) ^ 2 * p74) *
            (Δ ^ (1 / 4 : ℝ) * (X : ℝ) +
              (Q : ℝ) * Real.sqrt (X : ℝ) * Δ ^ (1 / 4 : ℝ) +
              (Q : ℝ) ^ (5 / 4 : ℝ) * (X : ℝ) ^ (3 / 8 : ℝ) +
              (Q : ℝ) ^ (3 / 2 : ℝ) * (X : ℝ) ^ (1 / 4 : ℝ) +
              (X : ℝ) ^ (7 / 8 : ℝ) + (X : ℝ) ^ (3 / 4 : ℝ))) := fun _ => by ring
      have halg2 : ∀ k76 l76 : ℝ,
          (4 * (10 ^ 8 : ℝ) * C_α * C_β) * ((k76 * l76) *
            (Δ ^ (1 / 4 : ℝ) * (X : ℝ) +
              (Q : ℝ) * Real.sqrt (X : ℝ) * Δ ^ (1 / 4 : ℝ) +
              (Q : ℝ) ^ (5 / 4 : ℝ) * (X : ℝ) ^ (3 / 8 : ℝ) +
              (Q : ℝ) ^ (3 / 2 : ℝ) * (X : ℝ) ^ (1 / 4 : ℝ) +
              (X : ℝ) ^ (7 / 8 : ℝ) + (X : ℝ) ^ (3 / 4 : ℝ))) =
          (4 * (10 ^ 8 : ℝ) * k76 * C_α * C_β) *
            (l76 * (Δ ^ (1 / 4 : ℝ) * (X : ℝ)) +
             l76 * ((Q : ℝ) * Real.sqrt (X : ℝ) * Δ ^ (1 / 4 : ℝ)) +
             l76 * ((Q : ℝ) ^ (5 / 4 : ℝ) * (X : ℝ) ^ (3 / 8 : ℝ)) +
             l76 * ((Q : ℝ) ^ (3 / 2 : ℝ) * (X : ℝ) ^ (1 / 4 : ℝ)) +
             l76 * (X : ℝ) ^ (7 / 8 : ℝ) + l76 * (X : ℝ) ^ (3 / 4 : ℝ)) := fun _ _ => by ring
      have halg3 : ∀ k76 : ℝ,
          (4 * (10 ^ 8 : ℝ) * k76 * C_α * C_β) * (6 * ((X : ℝ) / lX ^ A)) =
          (24 * (10 ^ 8 : ℝ) * k76 * C_α * C_β) * ((X : ℝ) / lX ^ A) := fun _ => by ring
      calc (4 * (40 * lX) ^ 2) * ((10 ^ 8 : ℝ) * C_α * C_β * (20 * L) ^ 74 *
            (Δ ^ (1 / 4 : ℝ) * (X : ℝ) +
              (Q : ℝ) * Real.sqrt (X : ℝ) * Δ ^ (1 / 4 : ℝ) +
              (Q : ℝ) ^ (5 / 4 : ℝ) * (X : ℝ) ^ (3 / 8 : ℝ) +
              (Q : ℝ) ^ (3 / 2 : ℝ) * (X : ℝ) ^ (1 / 4 : ℝ) +
              (X : ℝ) ^ (7 / 8 : ℝ) + (X : ℝ) ^ (3 / 4 : ℝ)))
          ≤ (4 * (40 * lX) ^ 2) * ((10 ^ 8 : ℝ) * C_α * C_β * (40 * lX) ^ 74 *
              (Δ ^ (1 / 4 : ℝ) * (X : ℝ) +
                (Q : ℝ) * Real.sqrt (X : ℝ) * Δ ^ (1 / 4 : ℝ) +
                (Q : ℝ) ^ (5 / 4 : ℝ) * (X : ℝ) ^ (3 / 8 : ℝ) +
                (Q : ℝ) ^ (3 / 2 : ℝ) * (X : ℝ) ^ (1 / 4 : ℝ) +
                (X : ℝ) ^ (7 / 8 : ℝ) + (X : ℝ) ^ (3 / 4 : ℝ))) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hpow74 (by positivity)) (by positivity)) (by positivity)
        _ = (4 * (10 ^ 8 : ℝ) * C_α * C_β) * (((40 * lX) ^ 2 * (40 * lX) ^ 74) *
              (Δ ^ (1 / 4 : ℝ) * (X : ℝ) +
                (Q : ℝ) * Real.sqrt (X : ℝ) * Δ ^ (1 / 4 : ℝ) +
                (Q : ℝ) ^ (5 / 4 : ℝ) * (X : ℝ) ^ (3 / 8 : ℝ) +
                (Q : ℝ) ^ (3 / 2 : ℝ) * (X : ℝ) ^ (1 / 4 : ℝ) +
                (X : ℝ) ^ (7 / 8 : ℝ) + (X : ℝ) ^ (3 / 4 : ℝ))) := halg1 _
        _ = (4 * (10 ^ 8 : ℝ) * (40 : ℝ) ^ (76 : ℝ) * C_α * C_β) *
              (lX ^ 76 * (Δ ^ (1 / 4 : ℝ) * (X : ℝ)) +
               lX ^ 76 * ((Q : ℝ) * Real.sqrt (X : ℝ) * Δ ^ (1 / 4 : ℝ)) +
               lX ^ 76 * ((Q : ℝ) ^ (5 / 4 : ℝ) * (X : ℝ) ^ (3 / 8 : ℝ)) +
               lX ^ 76 * ((Q : ℝ) ^ (3 / 2 : ℝ) * (X : ℝ) ^ (1 / 4 : ℝ)) +
               lX ^ 76 * (X : ℝ) ^ (7 / 8 : ℝ) + lX ^ 76 * (X : ℝ) ^ (3 / 4 : ℝ)) := by
            rw [h40_eq]; exact halg2 _ _
        _ ≤ (4 * (10 ^ 8 : ℝ) * (40 : ℝ) ^ (76 : ℝ) * C_α * C_β) * (6 * ((X : ℝ) / lX ^ A)) :=
            mul_le_mul_of_nonneg_left (by linarith only [ht1, ht2, ht3, ht4, ht5, ht6])
              (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) h40_76_nn) hCα0.le) hCβ0.le)
        _ = (24 * (10 ^ 8 : ℝ) * (40 : ℝ) ^ (76 : ℝ) * C_α * C_β) * ((X : ℝ) / lX ^ A) := halg3 _
        _ ≤ (10 ^ 10 * (40 : ℝ) ^ (80 : ℝ) * C_α * C_β * C_sw) * ((X : ℝ) / lX ^ A) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            have h1 : 24 * (10 ^ 8 : ℝ) ≤ 10 ^ 10 := by norm_num
            have h2 : 24 * (10 ^ 8 : ℝ) * (40 : ℝ) ^ (76 : ℝ) ≤ 10 ^ 10 * (40 : ℝ) ^ (80 : ℝ) :=
              mul_le_mul h1 h40 h40_76_nn (by norm_num)
            have h3 : 24 * (10 ^ 8 : ℝ) * (40 : ℝ) ^ (76 : ℝ) * C_α * C_β ≤ 10 ^ 10 * (40 : ℝ) ^ (80 : ℝ) * C_α * C_β :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 hCα0.le) hCβ0.le
            calc 24 * (10 ^ 8 : ℝ) * (40 : ℝ) ^ (76 : ℝ) * C_α * C_β
                = (24 * (10 ^ 8 : ℝ) * (40 : ℝ) ^ (76 : ℝ) * C_α * C_β) * 1 := (mul_one _).symm
              _ ≤ (10 ^ 10 * (40 : ℝ) ^ (80 : ℝ) * C_α * C_β) * C_sw :=
                mul_le_mul h3 hCsw zero_le_one
                  (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) h40_80_nn) hCα0.le) hCβ0.le)
    -- Piece 2 bound × outer ≤ 10^12 * 40^80 * C_α * C_β * C_sw * X / lX^A
    have hP2_final : (4 * (40 * lX) ^ 2) * ((10 ^ 8 : ℝ) * C_α * C_β * (J : ℝ) * (20 * L) ^ 10 *
        ((Q : ℝ) * Real.sqrt (X : ℝ) + Real.sqrt ((X : ℝ) * (M_max : ℝ)) +
          Real.sqrt ((X : ℝ) * (K_max : ℝ)) + (X : ℝ) / (L₀ : ℝ))) ≤
        10 ^ 12 * (40 : ℝ) ^ (80 : ℝ) * C_α * C_β * C_sw * ((X : ℝ) / lX ^ A) := by
      have hpow10 : (20 * L) ^ 10 ≤ (40 * lX) ^ 10 := pow_le_pow_left₀ (by linarith only [hlX0, hL_le] : 0 ≤ 20 * L) h20L_le 10
      have hE_eq : (lX ^ (4 * A + 601)) * lX ^ 12 = lX ^ (4 * A + 613) := by
        rw [← Real.rpow_natCast lX 12, ← Real.rpow_add hlX0]; congr 1; push_cast; ring
      have ht1 : lX ^ (4 * A + 613) * ((Q : ℝ) * Real.sqrt (X : ℝ)) ≤ (X : ℝ) / lX ^ A := by
        have h1 : (Q : ℝ) * Real.sqrt (X : ℝ) ≤ (X : ℝ) / lX ^ (5 * A + 700) := by
          have hsq : Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ) = (X : ℝ) := Real.mul_self_sqrt hXpos.le
          calc (Q : ℝ) * Real.sqrt (X : ℝ) ≤ Real.sqrt (X : ℝ) / lX ^ (5 * A + 700) * Real.sqrt (X : ℝ) :=
                mul_le_mul_of_nonneg_right hQ_le (Real.sqrt_nonneg _)
            _ = (X : ℝ) / lX ^ (5 * A + 700) := by rw [div_mul_eq_mul_div, hsq]
        calc lX ^ (4 * A + 613) * ((Q : ℝ) * Real.sqrt (X : ℝ))
            ≤ lX ^ (4 * A + 613) * ((X : ℝ) / lX ^ (5 * A + 700)) := mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = (X : ℝ) * (lX ^ (4 * A + 613) / lX ^ (5 * A + 700)) := by ring
          _ ≤ (X : ℝ) / lX ^ A := by
              rw [← Real.rpow_sub hlX0, div_eq_mul_inv (X : ℝ), ← Real.rpow_neg hlX0.le]
              exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hlX1 (by linarith only [hA])) hXpos.le
      have ht2 : lX ^ (4 * A + 613) * Real.sqrt ((X : ℝ) * (M_max : ℝ)) ≤ (X : ℝ) / lX ^ A := by
        have hsq : Real.sqrt ((X : ℝ) * (M_max : ℝ)) ≤ (X : ℝ) ^ (1 - δ / 2) := by
          calc Real.sqrt ((X : ℝ) * (M_max : ℝ)) ≤ Real.sqrt ((X : ℝ) * (X : ℝ) ^ (1 - δ)) :=
                Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hM_le hXpos.le)
            _ = (X : ℝ) ^ (1 - δ / 2) := by
                rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hXpos.le (by linarith only [hδ2]),
                  ← Real.rpow_mul hXpos.le]; congr 1; ring
        rw [mul_comm]
        exact (mul_le_mul_of_nonneg_right hsq (by positivity)).trans
          (hX_pow_save (δ / 2) (by linarith only [hδ]) (4 * A + 613) (by linarith only [hA]) (by linarith only [hA]))
      have ht3 : lX ^ (4 * A + 613) * Real.sqrt ((X : ℝ) * (K_max : ℝ)) ≤ (X : ℝ) / lX ^ A := by
        have hsq : Real.sqrt ((X : ℝ) * (K_max : ℝ)) ≤ (X : ℝ) ^ (1 - δ / 2) := by
          calc Real.sqrt ((X : ℝ) * (K_max : ℝ)) ≤ Real.sqrt ((X : ℝ) * (X : ℝ) ^ (1 - δ)) :=
                Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hK_le hXpos.le)
            _ = (X : ℝ) ^ (1 - δ / 2) := by
                rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hXpos.le (by linarith only [hδ2]),
                  ← Real.rpow_mul hXpos.le]; congr 1; ring
        rw [mul_comm]
        exact (mul_le_mul_of_nonneg_right hsq (by positivity)).trans
          (hX_pow_save (δ / 2) (by linarith only [hδ]) (4 * A + 613) (by linarith only [hA]) (by linarith only [hA]))
      have ht4 : lX ^ (4 * A + 613) * ((X : ℝ) / (L₀ : ℝ)) ≤ 2 * ((X : ℝ) / lX ^ A) := by
        have hinv : (X : ℝ) / (L₀ : ℝ) ≤ 2 * ((X : ℝ) / lX ^ (5 * A + 700)) := by
          calc (X : ℝ) / (L₀ : ℝ) ≤ (X : ℝ) / (lX ^ (5 * A + 700) / 2) :=
                div_le_div_of_nonneg_left hXpos.le (by positivity) hL₀_ge_half
            _ = 2 * ((X : ℝ) / lX ^ (5 * A + 700)) := by ring
        calc lX ^ (4 * A + 613) * ((X : ℝ) / (L₀ : ℝ))
            ≤ lX ^ (4 * A + 613) * (2 * ((X : ℝ) / lX ^ (5 * A + 700))) := mul_le_mul_of_nonneg_left hinv (by positivity)
          _ = 2 * ((X : ℝ) * (lX ^ (4 * A + 613) / lX ^ (5 * A + 700))) := by ring
          _ ≤ 2 * ((X : ℝ) / lX ^ A) := by
              refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
              rw [← Real.rpow_sub hlX0, div_eq_mul_inv (X : ℝ), ← Real.rpow_neg hlX0.le]
              exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hlX1 (by linarith only [hA])) hXpos.le
      have h40 : (40 : ℝ) ^ 12 ≤ (40 : ℝ) ^ (80 : ℝ) := by
        rw [← Real.rpow_natCast (40 : ℝ) 12]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      have h40_80_nn : (0 : ℝ) ≤ (40 : ℝ) ^ (80 : ℝ) := Real.rpow_nonneg (by norm_num) 80
      calc (4 * (40 * lX) ^ 2) * ((10 ^ 8 : ℝ) * C_α * C_β * (J : ℝ) * (20 * L) ^ 10 *
            ((Q : ℝ) * Real.sqrt (X : ℝ) + Real.sqrt ((X : ℝ) * (M_max : ℝ)) +
              Real.sqrt ((X : ℝ) * (K_max : ℝ)) + (X : ℝ) / (L₀ : ℝ)))
          ≤ (4 * (40 * lX) ^ 2) * ((10 ^ 8 : ℝ) * C_α * C_β * (4 * lX ^ (4 * A + 601)) * (40 * lX) ^ 10 *
              ((Q : ℝ) * Real.sqrt (X : ℝ) + Real.sqrt ((X : ℝ) * (M_max : ℝ)) +
                Real.sqrt ((X : ℝ) * (K_max : ℝ)) + (X : ℝ) / (L₀ : ℝ))) := by gcongr
        _ = (16 * (10 ^ 8 : ℝ) * (40 : ℝ) ^ 12 * C_α * C_β) *
              (((lX ^ (4 * A + 601)) * lX ^ 12) *
                ((Q : ℝ) * Real.sqrt (X : ℝ) + Real.sqrt ((X : ℝ) * (M_max : ℝ)) +
                  Real.sqrt ((X : ℝ) * (K_max : ℝ)) + (X : ℝ) / (L₀ : ℝ))) := by ring
        _ = (16 * (10 ^ 8 : ℝ) * (40 : ℝ) ^ 12 * C_α * C_β) *
              (lX ^ (4 * A + 613) * ((Q : ℝ) * Real.sqrt (X : ℝ)) +
               lX ^ (4 * A + 613) * Real.sqrt ((X : ℝ) * (M_max : ℝ)) +
               lX ^ (4 * A + 613) * Real.sqrt ((X : ℝ) * (K_max : ℝ)) +
               lX ^ (4 * A + 613) * ((X : ℝ) / (L₀ : ℝ))) := by rw [hE_eq]; ring
        _ ≤ (16 * (10 ^ 8 : ℝ) * (40 : ℝ) ^ 12 * C_α * C_β) * (5 * ((X : ℝ) / lX ^ A)) :=
            mul_le_mul_of_nonneg_left (by linarith only [ht1, ht2, ht3, ht4]) (by positivity)
        _ = (80 * (10 ^ 8 : ℝ) * (40 : ℝ) ^ 12 * C_α * C_β) * ((X : ℝ) / lX ^ A) := by ring
        _ ≤ (10 ^ 12 * (40 : ℝ) ^ (80 : ℝ) * C_α * C_β * C_sw) * ((X : ℝ) / lX ^ A) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            have h1 : 80 * (10 ^ 8 : ℝ) ≤ 10 ^ 12 := by norm_num
            have h2 : 80 * (10 ^ 8 : ℝ) * (40 : ℝ) ^ 12 ≤ 10 ^ 12 * (40 : ℝ) ^ (80 : ℝ) :=
              mul_le_mul h1 h40 (pow_nonneg (by norm_num) 12) (by norm_num)
            have h3 : 80 * (10 ^ 8 : ℝ) * (40 : ℝ) ^ 12 * C_α * C_β ≤ 10 ^ 12 * (40 : ℝ) ^ (80 : ℝ) * C_α * C_β :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 hCα0.le) hCβ0.le
            calc 80 * (10 ^ 8 : ℝ) * (40 : ℝ) ^ 12 * C_α * C_β
                = (80 * (10 ^ 8 : ℝ) * (40 : ℝ) ^ 12 * C_α * C_β) * 1 := (mul_one _).symm
              _ ≤ (10 ^ 12 * (40 : ℝ) ^ (80 : ℝ) * C_α * C_β) * C_sw :=
                mul_le_mul h3 hCsw zero_le_one
                  (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) h40_80_nn) hCα0.le) hCβ0.le)
    -- Piece 3 bound × outer ≤ 10^10 * 40^80 * C_α * C_β * C_sw * X / lX^A
    have hP3_final : (4 * (40 * lX) ^ 2) * (20 * (L₀ : ℝ) * (J : ℝ) * C_α * (20 * L) ^ 8 *
        (C_sw * ((X : ℝ) / lX ^ (10 * A + 1400) + (M_max : ℝ) * (X : ℝ) ^ (δ / 2) * L) +
         C_β * (M_max : ℝ))) ≤
        10 ^ 10 * (40 : ℝ) ^ (80 : ℝ) * C_α * C_β * C_sw * ((X : ℝ) / lX ^ A) := by
      have hpow8 : (20 * L) ^ 8 ≤ (40 * lX) ^ 8 := pow_le_pow_left₀ (by linarith only [hlX0, hL_le] : 0 ≤ 20 * L) h20L_le 8
      have hE_eq : lX ^ (5 * A + 700) * lX ^ (4 * A + 601) * lX ^ 10 = lX ^ (9 * A + 1311) := by
        rw [← Real.rpow_add hlX0, ← Real.rpow_natCast lX 10, ← Real.rpow_add hlX0]; congr 1; push_cast; ring
      have ht1 : lX ^ (9 * A + 1311) * ((X : ℝ) / lX ^ (10 * A + 1400)) ≤ (X : ℝ) / lX ^ A := by
        calc lX ^ (9 * A + 1311) * ((X : ℝ) / lX ^ (10 * A + 1400))
            = (X : ℝ) * (lX ^ (9 * A + 1311) / lX ^ (10 * A + 1400)) := by ring
          _ ≤ (X : ℝ) / lX ^ A := by
              rw [← Real.rpow_sub hlX0, div_eq_mul_inv (X : ℝ), ← Real.rpow_neg hlX0.le]
              exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hlX1 (by linarith only [hA])) hXpos.le
      have ht2 : lX ^ (9 * A + 1311) * ((M_max : ℝ) * (X : ℝ) ^ (δ / 2) * L) ≤ 2 * ((X : ℝ) / lX ^ A) := by
        have hM_mul : (M_max : ℝ) * (X : ℝ) ^ (δ / 2) ≤ (X : ℝ) ^ (1 - δ / 2) := by
          calc (M_max : ℝ) * (X : ℝ) ^ (δ / 2) ≤ (X : ℝ) ^ (1 - δ) * (X : ℝ) ^ (δ / 2) :=
                mul_le_mul_of_nonneg_right hM_le (by positivity)
            _ = (X : ℝ) ^ (1 - δ / 2) := by rw [← Real.rpow_add hXpos]; congr 1; ring
        have hLcomb : lX ^ (9 * A + 1311) * lX = lX ^ (9 * A + 1312) := by
          rw [← Real.rpow_add_one hlX0.ne']; congr 1; ring
        calc lX ^ (9 * A + 1311) * ((M_max : ℝ) * (X : ℝ) ^ (δ / 2) * L)
            ≤ lX ^ (9 * A + 1311) * ((X : ℝ) ^ (1 - δ / 2) * (2 * lX)) := by gcongr
          _ = 2 * ((X : ℝ) ^ (1 - δ / 2) * (lX ^ (9 * A + 1311) * lX)) := by ring
          _ = 2 * ((X : ℝ) ^ (1 - δ / 2) * lX ^ (9 * A + 1312)) := by rw [hLcomb]
          _ ≤ 2 * ((X : ℝ) / lX ^ A) := mul_le_mul_of_nonneg_left
              (hX_pow_save (δ / 2) (by linarith only [hδ]) (9 * A + 1312) (by linarith only [hA]) (by linarith only [hA]))
              (by norm_num)
      have ht3 : lX ^ (9 * A + 1311) * (M_max : ℝ) ≤ (X : ℝ) / lX ^ A := by
        calc lX ^ (9 * A + 1311) * (M_max : ℝ)
            ≤ (X : ℝ) ^ (1 - δ) * lX ^ (9 * A + 1311) := by
              rw [mul_comm]; exact mul_le_mul_of_nonneg_right hM_le (by positivity)
          _ ≤ (X : ℝ) / lX ^ A :=
              hX_pow_save δ (by linarith only [hδ]) (9 * A + 1311) (by linarith only [hA]) (by linarith only [hA])
      have h40 : (40 : ℝ) ^ 10 ≤ (40 : ℝ) ^ (80 : ℝ) := by
        rw [← Real.rpow_natCast (40 : ℝ) 10]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      calc (4 * (40 * lX) ^ 2) * (20 * (L₀ : ℝ) * (J : ℝ) * C_α * (20 * L) ^ 8 *
              (C_sw * ((X : ℝ) / lX ^ (10 * A + 1400) + (M_max : ℝ) * (X : ℝ) ^ (δ / 2) * L) + C_β * (M_max : ℝ)))
          ≤ (4 * (40 * lX) ^ 2) * (20 * lX ^ (5 * A + 700) * (4 * lX ^ (4 * A + 601)) * C_α * (40 * lX) ^ 8 *
              (C_sw * C_β * ((X : ℝ) / lX ^ (10 * A + 1400) + (M_max : ℝ) * (X : ℝ) ^ (δ / 2) * L) +
               C_sw * C_β * (M_max : ℝ))) := by
            have hsw1 : C_sw ≤ C_sw * C_β := by nlinarith only [hCsw, hCβ]
            have hβ1 : C_β ≤ C_sw * C_β := by nlinarith only [hCsw, hCβ]
            gcongr
        _ = (320 * (40 : ℝ) ^ 10 * C_α * C_β * C_sw) *
              ((lX ^ (5 * A + 700) * lX ^ (4 * A + 601) * lX ^ 10) *
                ((X : ℝ) / lX ^ (10 * A + 1400) + (M_max : ℝ) * (X : ℝ) ^ (δ / 2) * L + (M_max : ℝ))) := by ring
        _ = (320 * (40 : ℝ) ^ 10 * C_α * C_β * C_sw) *
              (lX ^ (9 * A + 1311) * ((X : ℝ) / lX ^ (10 * A + 1400)) +
               lX ^ (9 * A + 1311) * ((M_max : ℝ) * (X : ℝ) ^ (δ / 2) * L) +
               lX ^ (9 * A + 1311) * (M_max : ℝ)) := by rw [hE_eq]; ring
        _ ≤ (320 * (40 : ℝ) ^ 10 * C_α * C_β * C_sw) * (4 * ((X : ℝ) / lX ^ A)) :=
            mul_le_mul_of_nonneg_left (by linarith only [ht1, ht2, ht3]) (by positivity)
        _ = (1280 * (40 : ℝ) ^ 10 * C_α * C_β * C_sw) * ((X : ℝ) / lX ^ A) := by ring
        _ ≤ (10 ^ 10 * (40 : ℝ) ^ (80 : ℝ) * C_α * C_β * C_sw) * ((X : ℝ) / lX ^ A) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            have h1 : (1280 : ℝ) ≤ 10 ^ 10 := by norm_num
            have h2 : 1280 * (40 : ℝ) ^ 10 ≤ 10 ^ 10 * (40 : ℝ) ^ (80 : ℝ) :=
              mul_le_mul h1 h40 (pow_nonneg (by norm_num) 10) (by norm_num)
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 hCα0.le) hCβ0.le) hCsw0.le
    -- Final combination
    have hcomb : ∑ d ∈ (gPrimaryBall Q).filter (fun d => IsCoprime a d),
          ‖gBilinearCongSum X M_max K_max α β d a - gBilinearMainSum X M_max K_max α β d‖ ≤
        10 ^ 10 * (40 : ℝ) ^ (80 : ℝ) * C_α * C_β * C_sw * ((X : ℝ) / lX ^ A) +
        10 ^ 12 * (40 : ℝ) ^ (80 : ℝ) * C_α * C_β * C_sw * ((X : ℝ) / lX ^ A) +
        10 ^ 10 * (40 : ℝ) ^ (80 : ℝ) * C_α * C_β * C_sw * ((X : ℝ) / lX ^ A) := by
      refine hred.trans ((mul_le_mul houter hsplit_tot
        (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_nonneg (by positivity)
          (Finset.sum_nonneg fun _ _ => mul_nonneg (by positivity)
            (by
              split_ifs
              · exact le_rfl
              · exact Finset.sum_nonneg fun _ _ => norm_nonneg _)))
        (by positivity)).trans ?_)
      rw [mul_add, mul_add]
      have h1 := mul_le_mul_of_nonneg_left hP3 (by positivity : (0 : ℝ) ≤ 4 * (40 * lX) ^ 2)
      have h2 := mul_le_mul_of_nonneg_left hP2 (by positivity : (0 : ℝ) ≤ 4 * (40 * lX) ^ 2)
      have h3 := mul_le_mul_of_nonneg_left hP1 (by positivity : (0 : ℝ) ≤ 4 * (40 * lX) ^ 2)
      linarith only [h1, h2, h3, hP1_final, hP2_final, hP3_final]
    refine hcomb.trans ?_
    have hcoeff : (10 ^ 10 : ℝ) * (40 : ℝ) ^ (80 : ℝ) * C_α * C_β * C_sw +
        10 ^ 12 * (40 : ℝ) ^ (80 : ℝ) * C_α * C_β * C_sw +
        10 ^ 10 * (40 : ℝ) ^ (80 : ℝ) * C_α * C_β * C_sw ≤ Cbig := by
      dsimp only [Cbig]
      have hnn : 0 ≤ (40 : ℝ) ^ (80 : ℝ) * C_α * C_β * C_sw :=
        mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg (by norm_num) 80) hCα0.le) hCβ0.le) hCsw0.le
      nlinarith only [hnn]
    have hfactor : ∀ k : ℝ,
        10 ^ 10 * k * C_α * C_β * C_sw * ((X : ℝ) / lX ^ A) +
          10 ^ 12 * k * C_α * C_β * C_sw * ((X : ℝ) / lX ^ A) +
          10 ^ 10 * k * C_α * C_β * C_sw * ((X : ℝ) / lX ^ A) =
        (10 ^ 10 * k * C_α * C_β * C_sw +
          10 ^ 12 * k * C_α * C_β * C_sw +
          10 ^ 10 * k * C_α * C_β * C_sw) * ((X : ℝ) / lX ^ A) := fun _ => by ring
    calc (10 ^ 10 * (40 : ℝ) ^ (80 : ℝ) * C_α * C_β * C_sw * ((X : ℝ) / lX ^ A) +
            10 ^ 12 * (40 : ℝ) ^ (80 : ℝ) * C_α * C_β * C_sw * ((X : ℝ) / lX ^ A) +
            10 ^ 10 * (40 : ℝ) ^ (80 : ℝ) * C_α * C_β * C_sw * ((X : ℝ) / lX ^ A))
        = (10 ^ 10 * (40 : ℝ) ^ (80 : ℝ) * C_α * C_β * C_sw +
            10 ^ 12 * (40 : ℝ) ^ (80 : ℝ) * C_α * C_β * C_sw +
            10 ^ 10 * (40 : ℝ) ^ (80 : ℝ) * C_α * C_β * C_sw) * ((X : ℝ) / lX ^ A) := hfactor _
      _ ≤ Cbig * ((X : ℝ) / lX ^ A) := mul_le_mul_of_nonneg_right hcoeff (by positivity)
      _ ≤ max Csmall Cbig * ((X : ℝ) / lX ^ A) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
      _ = max Csmall Cbig * (X : ℝ) / lX ^ A := (mul_div_assoc _ _ _).symm

end

end GaussianChen

