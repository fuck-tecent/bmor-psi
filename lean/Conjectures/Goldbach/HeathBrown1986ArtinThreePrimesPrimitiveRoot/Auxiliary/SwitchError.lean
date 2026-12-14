import Conjectures.Goldbach.HeathBrown1986ArtinThreePrimesPrimitiveRoot.Auxiliary.SwitchResidue
import Conjectures.Goldbach.HeathBrown1986ArtinThreePrimesPrimitiveRoot.Auxiliary.SwitchDefs
import Conjectures.Goldbach.HeathBrown1986ArtinThreePrimesPrimitiveRoot.Auxiliary.SieveCharacter
import Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part005

/-!
Adapted from gfhdhytghd, HeathBrownArtinFixedBaseLimsup/SwitchError.lean,
https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/cafcb575bf3b60dc26f013841b6a3de2c7675ec9
SPDX-License-Identifier: Apache-2.0
Modified by Tazocin for this proof. Module paths and local namespaces
are separated so this supporting sieve can be checked from source.
-/

open Dyadic2k.P3star.ForBaseTwo

/-!
# Distribution of the switched boxes

We use the estimate for a product of three independent prime sums from
logtrusoul's Dyadic2kLitP3starUpperSieveGrh.Proof1 at 8332c4292
(Apache-2.0). Only the product of the upper endpoints enters the
square-root error. This makes the bound uniform over all switch boxes.
-/

noncomputable section
namespace HBFixedSieve
open Filter Dyadic2k.P3star
namespace Switch

private lemma absorb (D : ℝ) (hD : 0 < D) :
    ∀ᶠ H : ℕ in atTop, D * (2 * Real.sqrt H) * (3 * Real.log H) ^ 6 +
      12 * Real.sqrt H ≤ (H : ℝ) ^ ((5005 : ℝ) / 10000) := by
  let M := D * 2 * 3 ^ 6 + 12
  have hM : 0 < M := by dsimp [M]; positivity
  have hsmall := (isLittleO_log_rpow_rpow_atTop 6
    (show (0 : ℝ) < 1 / 2000 by norm_num)).bound (inv_pos.mpr hM)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hsmall,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop (Real.exp 1))]
    with H h Hlarge
  have hH : (0 : ℝ) < H := (Real.exp_pos 1).trans_le Hlarge
  have hlog : 1 ≤ Real.log H := by
    exact (Real.log_exp 1).symm.trans_le (Real.log_le_log (Real.exp_pos 1) Hlarge)
  have h6 : 1 ≤ (Real.log H) ^ 6 := one_le_pow₀ hlog
  have hs : (Real.log H) ^ 6 ≤ M⁻¹ * (H : ℝ) ^ ((1 : ℝ) / 2000) := by
    change ‖(Real.log H) ^ (6 : ℝ)‖ ≤ M⁻¹ * ‖(H : ℝ) ^ ((1 : ℝ) / 2000)‖ at h
    rw [Real.rpow_ofNat, Real.norm_of_nonneg (zero_le_one.trans h6),
      Real.norm_of_nonneg (by positivity)] at h
    exact h
  calc D * (2 * Real.sqrt H) * (3 * Real.log H) ^ 6 + 12 * Real.sqrt H
      ≤ (M * (Real.log H) ^ 6) * Real.sqrt H := by
        dsimp [M]
        linarith only [mul_le_mul_of_nonneg_right h6 (Real.sqrt_nonneg H)]
    _ ≤ (H : ℝ) ^ ((1 : ℝ) / 2000) * Real.sqrt H := by
        apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
        exact (mul_le_mul_of_nonneg_left hs hM.le).trans_eq (mul_inv_cancel_left₀ hM.ne' _)
    _ = _ := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add hH]
        norm_num

private lemma envelope {A B C d H : ℕ} {D : ℝ} (hD : 0 < D)
    (hH : 120 ≤ H) (hd : 0 < d) (hdH : d ≤ H) (hbox : A * B * C ≤ 2 * H) :
    D * Real.sqrt A * Real.sqrt B * Real.sqrt C *
      Real.log (2 * ((30 * d : ℕ) : ℝ) * ((2 * H : ℕ) : ℝ)) ^ 6 ≤
      D * (2 * Real.sqrt H) * (3 * Real.log H) ^ 6 := by
  have hh : (120 : ℝ) ≤ H := by exact_mod_cast hH
  have hH' : (0 : ℝ) < H := by linarith
  have hroot : Real.sqrt A * Real.sqrt B * Real.sqrt C ≤ 2 * Real.sqrt H := by
    rw [← Real.sqrt_mul (Nat.cast_nonneg A), ← Real.sqrt_mul (by positivity)]
    refine (Real.sqrt_le_iff).mpr ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt hH'.le]
    exact le_trans (show (A : ℝ) * B * C ≤ 2 * H by exact_mod_cast hbox) (by nlinarith)
  have h1 : 1 ≤ 2 * ((30 * d : ℕ) : ℝ) * ((2 * H : ℕ) : ℝ) := by
    have hp : 0 < H := by omega
    have hprod : 1 ≤ 2 * (30 * d) * (2 * H) := Nat.succ_le_iff.mpr (by positivity)
    exact_mod_cast hprod
  have hlog : Real.log (2 * ((30 * d : ℕ) : ℝ) * ((2 * H : ℕ) : ℝ)) ≤
      3 * Real.log H := by
    have harg : 2 * ((30 * d : ℕ) : ℝ) * ((2 * H : ℕ) : ℝ) ≤ (H : ℝ) ^ 3 := by
      calc _ = 120 * (d : ℝ) * H := by push_cast; ring
        _ ≤ (H : ℝ) * H * H := mul_le_mul_of_nonneg_right
          (mul_le_mul hh (by exact_mod_cast hdH) (by positivity) hH'.le) hH'.le
        _ = _ := by ring
    refine (Real.log_le_log (zero_lt_one.trans_le h1) harg).trans_eq ?_
    rw [Real.log_pow, Nat.cast_ofNat]
  rw [show D * Real.sqrt A * Real.sqrt B * Real.sqrt C =
      D * (Real.sqrt A * Real.sqrt B * Real.sqrt C) by ring]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hroot hD.le)
    (pow_le_pow_left₀ (Real.log_nonneg h1) hlog _) (by positivity) (by positivity)

private lemma interval {a A : ℕ} {t : ℝ} (ht : 3 ≤ t) (ha : t ≤ a) :
    2 ≤ a - 1 ∧ primeInterval (a - 1) A = (Finset.Icc a A).filter Nat.Prime ∧
    (((Finset.Icc a A).filter Nat.Prime).card : ℝ) ≤ A ∧
    ∀ p ∈ (Finset.Icc a A).filter Nat.Prime, p.Prime ∧ t ≤ p := by
  have h3 : 3 ≤ a := by exact_mod_cast ht.trans ha
  refine ⟨by omega, ?_, ?_, ?_⟩
  · ext p
    simp only [primeInterval, Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Icc]
    exact and_congr_left fun _ => by omega
  · refine Nat.cast_le.mpr ((Finset.card_filter_le _ _).trans ?_)
    rw [Nat.card_Icc]; omega
  · intro p hp
    obtain ⟨hpI, hpp⟩ := Finset.mem_filter.mp hp
    exact ⟨hpp, ha.trans (Nat.cast_le.mpr (Finset.mem_Icc.mp hpI).1)⟩

end Switch

/-- Distribution in each switched box, including the loss from the principal
character for prime factors of the modulus. The threshold is uniform over
the three prime intervals and all moduli up to H raised to 0.499. -/
theorem switchBox_error (hg : Goldbach.Dyadic2k.HighModulus.DirichletGRH) :
    ∀ᶠ H : ℕ in atTop, ∀ a A b B c C d : ℕ,
      (H : ℝ) ^ ((1 : ℝ) / 4) ≤ a →
      (H : ℝ) ^ ((1 : ℝ) / 4) ≤ b →
      (H : ℝ) ^ ((1 : ℝ) / 4) ≤ c →
      A * B * C ≤ 2 * H → 1 ≤ d → Nat.Coprime d 30 →
      (d : ℝ) ≤ (H : ℝ) ^ ((499 : ℝ) / 1000) →
      |(((switchBox a A b B c C).filter
        (fun t => switchProd t % 30 = 13 ∧ d ∣ 4 * switchProd t + 1)).card : ℝ) -
        ((switchBox a A b B c C).card : ℝ) / (8 * (d.totient : ℝ))| ≤
          (H : ℝ) ^ ((5005 : ℝ) / 10000) := by
  obtain ⟨D, hD, hbox⟩ := grh_threePrimeBox hg
  have hquarter := (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 4 by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hgap := (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 1000 by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop (120 : ℕ), Switch.absorb D hD,
    hquarter.eventually (eventually_ge_atTop (3 : ℝ)),
    hgap.eventually (eventually_gt_atTop (30 : ℝ))] with H hH hEnvelope ht hgapH
  intro a A b B c C d ha hb hc hABC hd hcop hdsmall
  by_cases hne : (switchBox a A b B c C).Nonempty
  swap
  · simp only [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.filter_empty, Finset.card_empty,
      Nat.cast_zero, zero_div, sub_zero, abs_zero]
    positivity
  obtain ⟨⟨x,y,z⟩, hxyz⟩ := hne
  simp only [switchBox, Finset.mem_product, Finset.mem_filter, Finset.mem_Icc] at hxyz
  have haA := hxyz.1.1.1.trans hxyz.1.1.2
  have hbB := hxyz.2.1.1.1.trans hxyz.2.1.1.2
  have hcC := hxyz.2.2.1.1.trans hxyz.2.2.1.2
  have hpos : 0 < A * B * C := Nat.mul_pos (Nat.mul_pos
    (hxyz.1.2.pos.trans_le hxyz.1.1.2) (hxyz.2.1.2.pos.trans_le hxyz.2.1.1.2))
    (hxyz.2.2.2.pos.trans_le hxyz.2.2.1.2)
  have hmax : ∀ n : ℕ, n ∣ A * B * C → n ≤ 2 * H :=
    fun _ hn => (Nat.le_of_dvd hpos hn).trans hABC
  let t := (H : ℝ) ^ ((1 : ℝ) / 4)
  change 3 ≤ t at ht
  change 30 < (H : ℝ) ^ ((1 : ℝ) / 1000) at hgapH
  have hHR : 1 ≤ (H : ℝ) := by exact_mod_cast (show 1 ≤ H by omega)
  have hHp := zero_lt_one.trans_le hHR
  have htp : 0 < t := by linarith only [ht]
  have ht2 : t ^ 2 = Real.sqrt H := by
    rw [Real.sqrt_eq_rpow]
    dsimp [t]
    rw [← Real.rpow_mul_natCast hHp.le]; norm_num
  have ht4 : t ^ 4 = (H : ℝ) := by
    dsimp [t]
    rw [← Real.rpow_mul_natCast hHp.le]; norm_num
  have hdH : d ≤ H := by
    apply Nat.cast_le (α := ℝ) |>.mp
    exact hdsmall.trans ((Real.rpow_le_rpow_of_exponent_le hHR
      (show 499 / 1000 ≤ (1 : ℝ) by norm_num)).trans_eq (Real.rpow_one _))
  have hq : 0 < 30 * d := Nat.mul_pos (by decide) hd
  have hqt : ((30 * d : ℕ) : ℝ) < t ^ 2 := by
    rw [Nat.cast_mul, Nat.cast_ofNat, ht2, Real.sqrt_eq_rpow]
    refine (mul_le_mul_of_nonneg_left hdsmall (by norm_num : (0 : ℝ) ≤ 30)).trans_lt ?_
    refine (mul_lt_mul_of_pos_right hgapH (by positivity :
      0 < (H : ℝ) ^ ((499 : ℝ) / 1000))).trans_eq ?_
    rw [← Real.rpow_add hHp]; norm_num
  let _ : NeZero (30 * d) := ⟨hq.ne'⟩
  obtain ⟨r, hr, hres⟩ := Switch.residue hcop
  let U := (Finset.Icc a A).filter Nat.Prime
  let V := (Finset.Icc b B).filter Nat.Prime
  let W := (Finset.Icc c C).filter Nat.Prime
  obtain ⟨ha2, hUe, hUc, hU⟩ := Switch.interval (A := A) ht ha
  obtain ⟨hb2, hVe, hVc, hV⟩ := Switch.interval (A := B) ht hb
  obtain ⟨hc2, hWe, hWc, hW⟩ := Switch.interval (A := C) ht hc
  have hmain := hbox (30 * d) r hr (a - 1) A (b - 1) B (c - 1) C (2 * H)
    ha2 (by omega) (hmax A (dvd_mul_of_dvd_left (dvd_mul_right A B) C))
    hb2 (by omega) (hmax B (dvd_mul_of_dvd_left (dvd_mul_left B A) C))
    hc2 (by omega) (hmax C (dvd_mul_left C _))
  simp only [hUe, hVe, hWe] at hmain
  have hsize : (A : ℝ) * B * C ≤ 2 * t ^ 4 := by
    rw [ht4]; exact_mod_cast hABC
  have hVW : t * ((V.card : ℝ) * W.card) ≤ 2 * t ^ 4 := by
    have hA := ha.trans (Nat.cast_le.mpr haA)
    calc _ ≤ (A : ℝ) * ((B : ℝ) * C) := mul_le_mul hA
                (mul_le_mul hVc hWc (by positivity) (by positivity)) (by positivity) (by positivity)
      _ ≤ _ := by linarith only [hsize]
  have hUW : t * ((U.card : ℝ) * W.card) ≤ 2 * t ^ 4 := by
    have hB := hb.trans (Nat.cast_le.mpr hbB)
    calc _ ≤ (B : ℝ) * ((A : ℝ) * C) := mul_le_mul hB
                (mul_le_mul hUc hWc (by positivity) (by positivity)) (by positivity) (by positivity)
      _ ≤ _ := by linarith only [hsize]
  have hUV : t * ((U.card : ℝ) * V.card) ≤ 2 * t ^ 4 := by
    have hC := hc.trans (Nat.cast_le.mpr hcC)
    calc _ ≤ (C : ℝ) * ((A : ℝ) * B) := mul_le_mul hC
                (mul_le_mul hUc hVc (by positivity) (by positivity)) (by positivity) (by positivity)
      _ ≤ _ := by linarith only [hsize]
  have hLoss := Switch.principal_loss htp hq hqt hr U V W hU hV hW hVW hUW hUV
  rw [ht2] at hLoss
  have hM : ((switchBox a A b B c C).card : ℂ) / (8 * (d.totient : ℂ)) =
      (U.card : ℂ) * V.card * W.card / ((30 * d).totient : ℂ) := by
    have h30 : Nat.totient 30 = 8 := by decide
    simp only [switchBox, U, V, W, Finset.card_product, Nat.cast_mul, Nat.totient_mul hcop.symm,
      h30, Nat.cast_ofNat, mul_assoc]
  have hm := Switch.residue_count hres U V W
  change boxClassMass r U V W = (((switchBox a A b B c C).filter
    (fun t => switchProd t % 30 = 13 ∧ d ∣ 4 * switchProd t + 1)).card : ℂ) at hm
  rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub, Complex.ofReal_div,
    Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_natCast,
    Complex.ofReal_natCast, Complex.ofReal_ofNat, ← hm, hM]
  refine (norm_sub_le_norm_sub_add_norm_sub _
    (threeFactorTerm r U V W 1 / ((30 * d).totient : ℂ)) _).trans ?_
  exact (add_le_add (hmain.trans (Switch.envelope hD hH hd hdH hABC)) hLoss).trans hEnvelope

end HBFixedSieve
