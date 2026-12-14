import Mathlib
import Conjectures.Goldbach.Pascadi2025TwinAndShiftedPrimePairs3Part203.PsLibWTwoFactorCore

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from Goldbach-Proofs contributors, Conjectures.Goldbach.WeakChen17693SmallFactorTail.Dispersion.TwoFactorDiag
-- at 7e36bd86704bf69029636c7bdbcd987c88472e0b. Shared sieve and
-- character estimates are imported only once, from the Wang sieve library.

open Finset BigOperators
open scoped FourierTransform ComplexConjugate Classical

namespace WeakChen17693

/-! ### Part 1: Pairwise Coprime 3-Way CRT Decomposition Modulo `L = d₁ * g * d₂' * d₃'` -/

/-- Unique residue in `Finset.range d` solving `(a * r) % d = N % d` when `Nat.Coprime r d`. -/
noncomputable def congSol (d N r : ℕ) : ℕ :=
  if hd : d = 0 then 0 else
    let _ : NeZero d := ⟨hd⟩
    ZMod.val ((N : ZMod d) * (r : ZMod d)⁻¹)

lemma congSol_lt {d : ℕ} (hd : 1 ≤ d) (N r : ℕ) : congSol d N r < d := by
  have hd0 : d ≠ 0 := by omega
  unfold congSol
  split_ifs with h0
  · exact False.elim (hd0 h0)
  · let _ : NeZero d := ⟨hd0⟩
    exact ZMod.val_lt _

lemma congSol_spec {d N r a : ℕ} (hd : 1 ≤ d) (hcop : Nat.Coprime r d) (ha : a < d) :
    ((a * r) % d = N % d) ↔ a = congSol d N r := by
  have hd0 : d ≠ 0 := by omega
  let _ : NeZero d := ⟨hd0⟩
  have hu : IsUnit (r : ZMod d) := (ZMod.isUnit_iff_coprime r d).mpr hcop
  have hc_val : ((congSol d N r : ℕ) : ZMod d) = (N : ZMod d) * (r : ZMod d)⁻¹ := by
    unfold congSol
    split_ifs with h0
    · exact False.elim (hd0 h0)
    · exact ZMod.natCast_zmod_val _
  have hlt_c : congSol d N r < d := congSol_lt hd N r
  rw [← ZMod.natCast_eq_natCast_iff', Nat.cast_mul]
  constructor
  · intro h
    have h1 : (a : ZMod d) = (N : ZMod d) * (r : ZMod d)⁻¹ := by
      calc (a : ZMod d) = ((a : ZMod d) * (r : ZMod d)) * (r : ZMod d)⁻¹ := by
            rw [mul_assoc, ZMod.mul_inv_of_unit _ hu, mul_one]
        _ = (N : ZMod d) * (r : ZMod d)⁻¹ := by rw [h]
    rw [← hc_val] at h1
    have hmod : a % d = congSol d N r % d := (ZMod.natCast_eq_natCast_iff' a _ d).mp h1
    rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hlt_c] at hmod
  · rintro rfl
    rw [hc_val, mul_assoc, ZMod.inv_mul_of_unit _ hu, mul_one]

lemma congSol_coprime {d N r : ℕ} (hd : 1 ≤ d) (hcop_r : Nat.Coprime r d)
    (hcop_N : Nat.Coprime N d) : Nat.Coprime (congSol d N r) d := by
  have hd0 : d ≠ 0 := by omega
  let _ : NeZero d := ⟨hd0⟩
  rw [← ZMod.isUnit_iff_coprime]
  have hc_val : ((congSol d N r : ℕ) : ZMod d) = (N : ZMod d) * (r : ZMod d)⁻¹ := by
    unfold congSol
    split_ifs with h0
    · exact False.elim (hd0 h0)
    · exact ZMod.natCast_zmod_val _
  rw [hc_val]
  have huN : IsUnit (N : ZMod d) := (ZMod.isUnit_iff_coprime N d).mpr hcop_N
  have hur : IsUnit (r : ZMod d) := (ZMod.isUnit_iff_coprime r d).mpr hcop_r
  have hur_inv : IsUnit ((r : ZMod d)⁻¹) :=
    ⟨⟨(r : ZMod d)⁻¹, (r : ZMod d), ZMod.inv_mul_of_unit _ hur, ZMod.mul_inv_of_unit _ hur⟩, rfl⟩
  exact huN.mul hur_inv

/-- Unique CRT residue `m₀ < d₁g * d₂p * d₃p` solving `(m₀ * r₁) % (d₁g * d₂p) = N % (d₁g * d₂p)`
and `(m₀ * r₂) % (d₁g * d₃p) = N % (d₁g * d₃p)` when `r₁ % d₁g = r₂ % d₁g`. -/
noncomputable def crtPairSol (d₁g d₂p d₃p N r₁ r₂ : ℕ) : ℕ :=
  if h : Nat.Coprime (d₁g * d₂p) d₃p ∧ 1 ≤ d₁g * d₂p * d₃p then
    (Nat.chineseRemainder h.1 (congSol (d₁g * d₂p) N r₁) (congSol d₃p N r₂)).1 %
      (d₁g * d₂p * d₃p)
  else 0

lemma crtPairSol_lt {d₁g d₂p d₃p : ℕ} (hd1g : 1 ≤ d₁g) (hd2p : 1 ≤ d₂p) (hd3p : 1 ≤ d₃p)
    (hcop : Nat.Coprime (d₁g * d₂p) d₃p) (N r₁ r₂ : ℕ) :
    crtPairSol d₁g d₂p d₃p N r₁ r₂ < d₁g * d₂p * d₃p := by
  have hL : 1 ≤ d₁g * d₂p * d₃p := Nat.mul_pos (Nat.mul_pos hd1g hd2p) hd3p
  have hh : Nat.Coprime (d₁g * d₂p) d₃p ∧ 1 ≤ d₁g * d₂p * d₃p := ⟨hcop, hL⟩
  unfold crtPairSol
  split_ifs
  exact Nat.mod_lt _ (by omega)

lemma crtPairSol_iff {d₁g d₂p d₃p N r₁ r₂ a : ℕ}
    (hd1g : 1 ≤ d₁g) (hd2p : 1 ≤ d₂p) (hd3p : 1 ≤ d₃p)
    (_hcop12 : Nat.Coprime d₁g d₂p) (hcop13 : Nat.Coprime d₁g d₃p) (hcop23 : Nat.Coprime d₂p d₃p)
    (hr1_1 : Nat.Coprime r₁ (d₁g * d₂p)) (hr2_2 : Nat.Coprime r₂ (d₁g * d₃p))
    (hN_cop : Nat.Coprime N d₁g)
    (ha : a < d₁g * d₂p * d₃p) :
    (((a * r₁) % (d₁g * d₂p) = N % (d₁g * d₂p)) ∧
     ((a * r₂) % (d₁g * d₃p) = N % (d₁g * d₃p))) ↔
      (r₁ % d₁g = r₂ % d₁g ∧ a = crtPairSol d₁g d₂p d₃p N r₁ r₂) := by
  have hcop_q1_d3 : Nat.Coprime (d₁g * d₂p) d₃p := hcop13.mul_left hcop23
  have hL : 1 ≤ d₁g * d₂p * d₃p := Nat.mul_pos (Nat.mul_pos hd1g hd2p) hd3p
  have hh : Nat.Coprime (d₁g * d₂p) d₃p ∧ 1 ≤ d₁g * d₂p * d₃p := ⟨hcop_q1_d3, hL⟩
  have hr2_d3p : Nat.Coprime r₂ d₃p := Nat.Coprime.coprime_dvd_right (dvd_mul_left d₃p d₁g) hr2_2
  set m₀ := crtPairSol d₁g d₂p d₃p N r₁ r₂
  have hm₀_mod1 : m₀ % (d₁g * d₂p) = congSol (d₁g * d₂p) N r₁ := by
    have hm₀_def : m₀ = (Nat.chineseRemainder hcop_q1_d3
        (congSol (d₁g * d₂p) N r₁) (congSol d₃p N r₂)).1 % (d₁g * d₂p * d₃p) := by
      dsimp [m₀, crtPairSol]; rw [dite_eq_left hh]
    rw [hm₀_def]
    have hk1 : (Nat.chineseRemainder hcop_q1_d3
        (congSol (d₁g * d₂p) N r₁) (congSol d₃p N r₂)).1 % (d₁g * d₂p) =
        congSol (d₁g * d₂p) N r₁ % (d₁g * d₂p) :=
      (Nat.chineseRemainder hcop_q1_d3 _ _).2.1
    rw [Nat.mod_mod_of_dvd _ (dvd_mul_right (d₁g * d₂p) d₃p), hk1,
      Nat.mod_eq_of_lt (congSol_lt (Nat.mul_pos hd1g hd2p) N r₁)]
  have hm₀_mod3 : m₀ % d₃p = congSol d₃p N r₂ := by
    have hm₀_def : m₀ = (Nat.chineseRemainder hcop_q1_d3
        (congSol (d₁g * d₂p) N r₁) (congSol d₃p N r₂)).1 % (d₁g * d₂p * d₃p) := by
      dsimp [m₀, crtPairSol]; rw [dite_eq_left hh]
    rw [hm₀_def]
    have hk2 : (Nat.chineseRemainder hcop_q1_d3
        (congSol (d₁g * d₂p) N r₁) (congSol d₃p N r₂)).1 % d₃p =
        congSol d₃p N r₂ % d₃p :=
      (Nat.chineseRemainder hcop_q1_d3 _ _).2.2
    rw [Nat.mod_mod_of_dvd _ (dvd_mul_left d₃p (d₁g * d₂p)), hk2,
      Nat.mod_eq_of_lt (congSol_lt hd3p N r₂)]
  constructor
  · rintro ⟨hc1, hc2⟩
    have hc1_d1g : (a * r₁) % d₁g = N % d₁g := by
      have := congrArg (· % d₁g) hc1
      rwa [Nat.mod_mod_of_dvd _ (dvd_mul_right d₁g d₂p),
           Nat.mod_mod_of_dvd _ (dvd_mul_right d₁g d₂p)] at this
    have hc2_d1g : (a * r₂) % d₁g = N % d₁g := by
      have := congrArg (· % d₁g) hc2
      rwa [Nat.mod_mod_of_dvd _ (dvd_mul_right d₁g d₃p),
           Nat.mod_mod_of_dvd _ (dvd_mul_right d₁g d₃p)] at this
    have hc2_d3p : (a * r₂) % d₃p = N % d₃p := by
      have := congrArg (· % d₃p) hc2
      rwa [Nat.mod_mod_of_dvd _ (dvd_mul_left d₃p d₁g),
           Nat.mod_mod_of_dvd _ (dvd_mul_left d₃p d₁g)] at this
    have hrr : r₁ % d₁g = r₂ % d₁g := by
      let _ : NeZero d₁g := ⟨by omega⟩
      have hz1 : ((a : ZMod d₁g) * (r₁ : ZMod d₁g)) = (N : ZMod d₁g) := by
        rw [← Nat.cast_mul, ZMod.natCast_eq_natCast_iff']; exact hc1_d1g
      have hz2 : ((a : ZMod d₁g) * (r₂ : ZMod d₁g)) = (N : ZMod d₁g) := by
        rw [← Nat.cast_mul, ZMod.natCast_eq_natCast_iff']; exact hc2_d1g
      have huN : IsUnit (N : ZMod d₁g) := (ZMod.isUnit_iff_coprime N d₁g).mpr hN_cop
      have hua : IsUnit (a : ZMod d₁g) := by
        refine isUnit_of_mul_isUnit_left (y := (r₁ : ZMod d₁g)) ?_
        rw [hz1]; exact huN
      have hzeq : (r₁ : ZMod d₁g) = (r₂ : ZMod d₁g) :=
        hua.mul_left_cancel (hz1.trans hz2.symm)
      exact (ZMod.natCast_eq_natCast_iff' r₁ r₂ d₁g).mp hzeq
    refine ⟨hrr, ?_⟩
    have ha_mod1 : a % (d₁g * d₂p) = m₀ % (d₁g * d₂p) := by
      rw [hm₀_mod1]
      refine (congSol_spec (Nat.mul_pos hd1g hd2p) hr1_1
        (Nat.mod_lt a (Nat.mul_pos hd1g hd2p))).mp ?_
      rw [Nat.mod_mul_mod]; exact hc1
    have ha_mod3 : a % d₃p = m₀ % d₃p := by
      rw [hm₀_mod3]
      refine (congSol_spec hd3p hr2_d3p (Nat.mod_lt a hd3p)).mp ?_
      rw [Nat.mod_mul_mod]; exact hc2_d3p
    have hmeq : Nat.ModEq (d₁g * d₂p * d₃p) a m₀ :=
      (Nat.modEq_and_modEq_iff_modEq_mul hcop_q1_d3).mp ⟨ha_mod1, ha_mod3⟩
    have hm₀_lt : m₀ < d₁g * d₂p * d₃p := crtPairSol_lt hd1g hd2p hd3p hcop_q1_d3 N r₁ r₂
    rwa [Nat.ModEq, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hm₀_lt] at hmeq
  · rintro ⟨hrr, rfl⟩
    have hc1 : (m₀ * r₁) % (d₁g * d₂p) = N % (d₁g * d₂p) := by
      rw [← Nat.mod_mul_mod, hm₀_mod1]
      exact (congSol_spec (Nat.mul_pos hd1g hd2p) hr1_1
        (congSol_lt (Nat.mul_pos hd1g hd2p) N r₁)).mpr rfl
    have hc3 : (m₀ * r₂) % d₃p = N % d₃p := by
      rw [← Nat.mod_mul_mod, hm₀_mod3]
      exact (congSol_spec hd3p hr2_d3p (congSol_lt hd3p N r₂)).mpr rfl
    have hc1_d1g : (m₀ * r₁) % d₁g = N % d₁g := by
      have := congrArg (· % d₁g) hc1
      rwa [Nat.mod_mod_of_dvd _ (dvd_mul_right d₁g d₂p),
           Nat.mod_mod_of_dvd _ (dvd_mul_right d₁g d₂p)] at this
    have hc2_d1g : (m₀ * r₂) % d₁g = N % d₁g := by
      rw [Nat.mul_mod, ← hrr, ← Nat.mul_mod, hc1_d1g]
    have hc2 : Nat.ModEq (d₁g * d₃p) (m₀ * r₂) N :=
      (Nat.modEq_and_modEq_iff_modEq_mul hcop13).mp ⟨hc2_d1g, hc3⟩
    exact ⟨hc1, hc2⟩

/-- Exact `h = 0` identity: `∑ a ∈ Finset.range L, rowErr Ip N (d₁ * d₂) a * rowErr Ip N (d₁ * d₃) a`
equals `apVar Ip (d₁ * Nat.gcd d₂ d₃)`. -/
theorem rowErr_mul_sum_mod_eq_apVar
    {N d₁ d₂ d₃ : ℕ} {Ip : Finset ℕ}
    (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂) (hd₃ : 1 ≤ d₃)
    (hcop12 : Nat.Coprime d₁ d₂) (hcop13 : Nat.Coprime d₁ d₃)
    (hsq2 : Squarefree d₂) (hsq3 : Squarefree d₃)
    (hN1 : Nat.Coprime d₁ N) (hN2 : Nat.Coprime d₂ N) (hN3 : Nat.Coprime d₃ N)
    (hIp_cop : ∀ r ∈ Ip, Nat.Coprime r (d₁ * d₂ * d₃)) :
    let g := Nat.gcd d₂ d₃
    let d₂p := d₂ / g
    let d₃p := d₃ / g
    let L := d₁ * g * d₂p * d₃p
    (∑ a ∈ Finset.range L, rowErr Ip N (d₁ * d₂) a * rowErr Ip N (d₁ * d₃) a) =
      apVar Ip (d₁ * g) := by
  intro g d₂p d₃p L
  have hg_pos : 1 ≤ g := Nat.gcd_pos_of_pos_left d₃ hd₂
  have hd2_eq : g * d₂p = d₂ := Nat.mul_div_cancel' (Nat.gcd_dvd_left d₂ d₃)
  have hd3_eq : g * d₃p = d₃ := Nat.mul_div_cancel' (Nat.gcd_dvd_right d₂ d₃)
  have hd2p_pos : 1 ≤ d₂p := Nat.div_pos (Nat.le_of_dvd hd₂ (Nat.gcd_dvd_left d₂ d₃)) hg_pos
  have hd3p_pos : 1 ≤ d₃p := Nat.div_pos (Nat.le_of_dvd hd₃ (Nat.gcd_dvd_right d₂ d₃)) hg_pos
  have hcop_23 : Nat.Coprime d₂p d₃p := Nat.coprime_div_gcd_div_gcd hg_pos
  have hcop_g2 : Nat.Coprime g d₂p := (Nat.squarefree_mul_iff.mp (hd2_eq.symm ▸ hsq2)).1
  have hcop_g3 : Nat.Coprime g d₃p := (Nat.squarefree_mul_iff.mp (hd3_eq.symm ▸ hsq3)).1
  have hcop_1g : Nat.Coprime d₁ g :=
    Nat.Coprime.coprime_dvd_right (Nat.gcd_dvd_left d₂ d₃) hcop12
  have hcop_1_2p : Nat.Coprime d₁ d₂p :=
    Nat.Coprime.coprime_dvd_right ⟨g, by rw [mul_comm, hd2_eq]⟩ hcop12
  have hcop_1_3p : Nat.Coprime d₁ d₃p :=
    Nat.Coprime.coprime_dvd_right ⟨g, by rw [mul_comm, hd3_eq]⟩ hcop13
  have hcop_d1g_2p : Nat.Coprime (d₁ * g) d₂p := hcop_1_2p.mul_left hcop_g2
  have hcop_d1g_3p : Nat.Coprime (d₁ * g) d₃p := hcop_1_3p.mul_left hcop_g3
  have hcop_q1_3p : Nat.Coprime (d₁ * d₂) d₃p := by
    rw [← hd2_eq, ← mul_assoc]; exact hcop_d1g_3p.mul_left hcop_23
  have hcop_q2_2p : Nat.Coprime (d₁ * d₃) d₂p := by
    rw [← hd3_eq, ← mul_assoc]; exact hcop_d1g_2p.mul_left hcop_23.symm
  have hL_q1 : L = (d₁ * d₂) * d₃p := by dsimp [L]; rw [← hd2_eq]; ring
  have hL_q2 : L = (d₁ * d₃) * d₂p := by dsimp [L]; rw [← hd3_eq]; ring
  have hq1_eq : d₁ * d₂ = (d₁ * g) * d₂p := by rw [← hd2_eq]; ring
  have hq2_eq : d₁ * d₃ = (d₁ * g) * d₃p := by rw [← hd3_eq]; ring
  have hN_d1g : Nat.Coprime N (d₁ * g) :=
    (hN1.mul_left (Nat.Coprime.coprime_dvd_left (Nat.gcd_dvd_left d₂ d₃) hN2)).symm
  have hN_q1 : Nat.Coprime N (d₁ * d₂) := (hN1.mul_left hN2).symm
  have hN_q2 : Nat.Coprime N (d₁ * d₃) := (hN1.mul_left hN3).symm
  have hr_q1 : ∀ r ∈ Ip, Nat.Coprime r (d₁ * d₂) := fun r hr =>
    Nat.Coprime.coprime_dvd_right (dvd_mul_right (d₁ * d₂) d₃) (hIp_cop r hr)
  have hr_q2 : ∀ r ∈ Ip, Nat.Coprime r (d₁ * d₃) := fun r hr =>
    Nat.Coprime.coprime_dvd_right ⟨d₂, by ring⟩ (hIp_cop r hr)
  have hr_d1g : ∀ r ∈ Ip, Nat.Coprime r (d₁ * g) := fun r hr =>
    Nat.Coprime.coprime_dvd_right ⟨d₂p, hq1_eq⟩ (hr_q1 r hr)
  -- Expand rowErr * rowErr into W0 - V10 - V20 + U0.
  have hexpand :
      (∑ a ∈ Finset.range L, rowErr Ip N (d₁ * d₂) a * rowErr Ip N (d₁ * d₃) a) =
      (∑ a ∈ Finset.range L,
          ((Ip.filter (fun r => (a * r) % (d₁ * d₂) = N % (d₁ * d₂))).card : ℝ) *
          ((Ip.filter (fun r => (a * r) % (d₁ * d₃) = N % (d₁ * d₃))).card : ℝ)) -
      ((Ip.card : ℝ) / ((d₁ * d₃).totient : ℝ)) *
        (∑ a ∈ Finset.range L,
          ((Ip.filter (fun r => (a * r) % (d₁ * d₂) = N % (d₁ * d₂))).card : ℝ) *
          (if Nat.Coprime a (d₁ * d₃) then (1 : ℝ) else 0)) -
      ((Ip.card : ℝ) / ((d₁ * d₂).totient : ℝ)) *
        (∑ a ∈ Finset.range L,
          ((Ip.filter (fun r => (a * r) % (d₁ * d₃) = N % (d₁ * d₃))).card : ℝ) *
          (if Nat.Coprime a (d₁ * d₂) then (1 : ℝ) else 0)) +
      ((Ip.card : ℝ) / ((d₁ * d₂).totient : ℝ)) * ((Ip.card : ℝ) / ((d₁ * d₃).totient : ℝ)) *
        (∑ a ∈ Finset.range L,
          (if Nat.Coprime a (d₁ * d₂) ∧ Nat.Coprime a (d₁ * d₃) then (1 : ℝ) else 0)) := by
    have hpt : ∀ a ∈ Finset.range L,
        rowErr Ip N (d₁ * d₂) a * rowErr Ip N (d₁ * d₃) a =
        ((Ip.filter (fun r => (a * r) % (d₁ * d₂) = N % (d₁ * d₂))).card : ℝ) *
          ((Ip.filter (fun r => (a * r) % (d₁ * d₃) = N % (d₁ * d₃))).card : ℝ) -
        ((Ip.card : ℝ) / ((d₁ * d₃).totient : ℝ)) *
          (((Ip.filter (fun r => (a * r) % (d₁ * d₂) = N % (d₁ * d₂))).card : ℝ) *
            (if Nat.Coprime a (d₁ * d₃) then (1 : ℝ) else 0)) -
        ((Ip.card : ℝ) / ((d₁ * d₂).totient : ℝ)) *
          (((Ip.filter (fun r => (a * r) % (d₁ * d₃) = N % (d₁ * d₃))).card : ℝ) *
            (if Nat.Coprime a (d₁ * d₂) then (1 : ℝ) else 0)) +
        ((Ip.card : ℝ) / ((d₁ * d₂).totient : ℝ)) * ((Ip.card : ℝ) / ((d₁ * d₃).totient : ℝ)) *
          (if Nat.Coprime a (d₁ * d₂) ∧ Nat.Coprime a (d₁ * d₃) then (1 : ℝ) else 0) := by
      intro a _
      unfold rowErr
      by_cases hc1 : Nat.Coprime a (d₁ * d₂) <;> by_cases hc2 : Nat.Coprime a (d₁ * d₃)
      · have h12 : Nat.Coprime a (d₁ * d₂) ∧ Nat.Coprime a (d₁ * d₃) := ⟨hc1, hc2⟩
        rw [ite_eq_left hc1, ite_eq_left hc2, ite_eq_left hc2, ite_eq_left hc1, ite_eq_left h12]; ring
      · have h12 : ¬ (Nat.Coprime a (d₁ * d₂) ∧ Nat.Coprime a (d₁ * d₃)) := fun h => hc2 h.2
        rw [ite_eq_left hc1, ite_eq_right hc2, ite_eq_right hc2, ite_eq_left hc1, ite_eq_right h12]; ring
      · have h12 : ¬ (Nat.Coprime a (d₁ * d₂) ∧ Nat.Coprime a (d₁ * d₃)) := fun h => hc1 h.1
        rw [ite_eq_right hc1, ite_eq_left hc2, ite_eq_left hc2, ite_eq_right hc1, ite_eq_right h12]; ring
      · have h12 : ¬ (Nat.Coprime a (d₁ * d₂) ∧ Nat.Coprime a (d₁ * d₃)) := fun h => hc1 h.1
        rw [ite_eq_right hc1, ite_eq_right hc2, ite_eq_right hc2, ite_eq_right hc1, ite_eq_right h12]; ring
    rw [Finset.sum_congr rfl hpt]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  -- Evaluate W0:
  have hW0 :
      (∑ a ∈ Finset.range L,
        ((Ip.filter (fun r => (a * r) % (d₁ * d₂) = N % (d₁ * d₂))).card : ℝ) *
        ((Ip.filter (fun r => (a * r) % (d₁ * d₃) = N % (d₁ * d₃))).card : ℝ)) =
      ∑ c ∈ (Finset.range (d₁ * g)).filter (fun c => Nat.Coprime c (d₁ * g)),
        ((Ip.filter (fun r => r % (d₁ * g) = c)).card : ℝ) ^ 2 := by
    have hnat :
        (∑ a ∈ Finset.range L,
          (Ip.filter (fun r => (a * r) % (d₁ * d₂) = N % (d₁ * d₂))).card *
          (Ip.filter (fun r => (a * r) % (d₁ * d₃) = N % (d₁ * d₃))).card) =
        ∑ r₁ ∈ Ip, (Ip.filter (fun r₂ => r₁ % (d₁ * g) = r₂ % (d₁ * g))).card := by
      have hprod_sum : ∀ a ∈ Finset.range L,
          (Ip.filter (fun r => (a * r) % (d₁ * d₂) = N % (d₁ * d₂))).card *
          (Ip.filter (fun r => (a * r) % (d₁ * d₃) = N % (d₁ * d₃))).card =
          ∑ r₁ ∈ Ip, ∑ r₂ ∈ Ip,
            if ((a * r₁) % (d₁ * d₂) = N % (d₁ * d₂) ∧
                (a * r₂) % (d₁ * d₃) = N % (d₁ * d₃)) then 1 else 0 := by
        intro a _
        rw [Finset.card_eq_sum_ones, Finset.card_eq_sum_ones,
          Finset.sum_filter (s := Ip), Finset.sum_filter (s := Ip), Finset.sum_mul]
        apply Finset.sum_congr rfl; intro r₁ _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro r₂ _
        by_cases h1 : (a * r₁) % (d₁ * d₂) = N % (d₁ * d₂) <;>
          by_cases h2 : (a * r₂) % (d₁ * d₃) = N % (d₁ * d₃) <;> simp [h1, h2]
      rw [Finset.sum_congr rfl hprod_sum, Finset.sum_comm]
      apply Finset.sum_congr rfl; intro r₁ hr₁
      rw [Finset.sum_comm, Finset.card_eq_sum_ones, Finset.sum_filter (s := Ip)]
      apply Finset.sum_congr rfl; intro r₂ hr₂
      have hiff_a : ∀ a ∈ Finset.range L,
          (((a * r₁) % (d₁ * d₂) = N % (d₁ * d₂)) ∧
           ((a * r₂) % (d₁ * d₃) = N % (d₁ * d₃))) ↔
          (r₁ % (d₁ * g) = r₂ % (d₁ * g) ∧ a = crtPairSol (d₁ * g) d₂p d₃p N r₁ r₂) := by
        intro a ha
        rw [hq1_eq, hq2_eq]
        exact crtPairSol_iff (Nat.mul_pos hd₁ hg_pos) hd2p_pos hd3p_pos
          hcop_d1g_2p hcop_d1g_3p hcop_23
          (hq1_eq ▸ hr_q1 r₁ hr₁) (hq2_eq ▸ hr_q2 r₂ hr₂) hN_d1g
          (Finset.mem_range.mp ha)
      have hcongr_a :
          (∑ a ∈ Finset.range L,
            if ((a * r₁) % (d₁ * d₂) = N % (d₁ * d₂) ∧
                (a * r₂) % (d₁ * d₃) = N % (d₁ * d₃)) then 1 else 0) =
          ∑ a ∈ Finset.range L,
            if (r₁ % (d₁ * g) = r₂ % (d₁ * g) ∧ a = crtPairSol (d₁ * g) d₂p d₃p N r₁ r₂)
              then 1 else 0 := by
        apply Finset.sum_congr rfl; intro a ha; simp only [hiff_a a ha]
      rw [hcongr_a]
      by_cases hrr : r₁ % (d₁ * g) = r₂ % (d₁ * g)
      · simp only [hrr, true_and, ↓reduceIte]
        have hmem_m0 : crtPairSol (d₁ * g) d₂p d₃p N r₁ r₂ ∈ Finset.range L :=
          Finset.mem_range.mpr (crtPairSol_lt (Nat.mul_pos hd₁ hg_pos) hd2p_pos hd3p_pos
            (hcop_d1g_3p.mul_left hcop_23) N r₁ r₂)
        rw [← Finset.sum_filter, Finset.filter_eq' _ _]
        simp [hmem_m0]
      · simp [hrr]
    have hfib_sq :
        ∑ r₁ ∈ Ip, (Ip.filter (fun r₂ => r₁ % (d₁ * g) = r₂ % (d₁ * g))).card =
        ∑ c ∈ (Finset.range (d₁ * g)).filter (fun c => Nat.Coprime c (d₁ * g)),
          (Ip.filter (fun r => r % (d₁ * g) = c)).card ^ 2 := by
      have hmaps : ∀ r ∈ Ip,
          r % (d₁ * g) ∈ (Finset.range (d₁ * g)).filter (fun c => Nat.Coprime c (d₁ * g)) := by
        intro r hr
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt r (Nat.mul_pos hd₁ hg_pos)), ?_⟩
        rw [Nat.Coprime, ← Nat.gcd_rec (d₁ * g) r, Nat.gcd_comm]
        exact (hr_d1g r hr).gcd_eq_one
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      apply Finset.sum_congr rfl; intro c _
      have hcongr_c : ∀ r₁ ∈ Ip.filter (fun r => r % (d₁ * g) = c),
          (Ip.filter (fun r₂ => r₁ % (d₁ * g) = r₂ % (d₁ * g))).card =
          (Ip.filter (fun r => r % (d₁ * g) = c)).card := by
        intro r₁ hr₁
        have hc := (Finset.mem_filter.mp hr₁).2
        congr 1; ext r₂; simp [hc, eq_comm]
      rw [Finset.sum_congr rfl hcongr_c, Finset.sum_const, smul_eq_mul, sq]
    exact_mod_cast hnat.trans hfib_sq
  -- Helper counting CRT lifts for V10 and V20:
  have hV_count : ∀ {q u : ℕ} (hq : 1 ≤ q) (hu : 1 ≤ u) (hcop_qu : Nat.Coprime q u)
      (hNq : Nat.Coprime N q) (hr_q : ∀ r ∈ Ip, Nat.Coprime r q),
      (∑ a ∈ Finset.range (q * u),
        ((Ip.filter (fun r => (a * r) % q = N % q)).card : ℝ) *
        (if Nat.Coprime a (q * u) then (1 : ℝ) else 0)) =
      (Ip.card : ℝ) * (u.totient : ℝ) := by
    intro q u hq hu hcop_qu hNq hr_q
    have hnat :
        (∑ a ∈ (Finset.range (q * u)).filter (fun a => Nat.Coprime a (q * u)),
          (Ip.filter (fun r => (a * r) % q = N % q)).card) =
        Ip.card * u.totient := by
      rw [Finset.sum_congr rfl (fun a _ => by rw [Finset.card_eq_sum_ones, Finset.sum_filter (s := Ip)]),
        Finset.sum_comm]
      have hper_r : ∀ r ∈ Ip,
          (∑ a ∈ (Finset.range (q * u)).filter (fun a => Nat.Coprime a (q * u)),
            if (a * r) % q = N % q then 1 else 0) = u.totient := by
        intro r hr
        rw [← Finset.sum_filter, ← Finset.card_eq_sum_ones]
        rw [Nat.totient_eq_card_coprime u]
        set a₀ := congSol q N r
        have ha₀_lt : a₀ < q := congSol_lt hq N r
        have ha₀_cop : Nat.Coprime a₀ q := congSol_coprime hq (hr_q r hr) hNq
        refine Finset.card_bij (fun a _ => a % u) ?_ ?_ ?_
        · intro a ha
          have ha_c := (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2
          have ha_u : Nat.Coprime a u :=
            Nat.Coprime.coprime_dvd_right (dvd_mul_left u q) ha_c
          refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt a hu), ?_⟩
          rw [Nat.Coprime, Nat.gcd_comm u (a % u), ← Nat.gcd_rec u a, Nat.gcd_comm]
          exact ha_u.gcd_eq_one
        · intro a₁ ha₁ a₂ ha₂ heq_u
          have h1 := Finset.mem_filter.mp ha₁
          have h2 := Finset.mem_filter.mp ha₂
          have hlt1 : a₁ < q * u := Finset.mem_range.mp (Finset.mem_filter.mp h1.1).1
          have hlt2 : a₂ < q * u := Finset.mem_range.mp (Finset.mem_filter.mp h2.1).1
          have hm1 : a₁ % q = a₀ :=
            (congSol_spec hq (hr_q r hr) (Nat.mod_lt a₁ hq)).mp (by rw [Nat.mod_mul_mod]; exact h1.2)
          have hm2 : a₂ % q = a₀ :=
            (congSol_spec hq (hr_q r hr) (Nat.mod_lt a₂ hq)).mp (by rw [Nat.mod_mul_mod]; exact h2.2)
          have hmeq : Nat.ModEq (q * u) a₁ a₂ :=
            (Nat.modEq_and_modEq_iff_modEq_mul hcop_qu).mp ⟨hm1.trans hm2.symm, heq_u⟩
          rwa [Nat.ModEq, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hmeq
        · intro b hb
          have hb_lt : b < u := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
          have hb_cop : u.Coprime b := (Finset.mem_filter.mp hb).2
          let k := (Nat.chineseRemainder hcop_qu a₀ b).1 % (q * u)
          have hk_lt : k < q * u := Nat.mod_lt _ (Nat.mul_pos hq hu)
          have hkq : k % q = a₀ := by
            dsimp [k]
            rw [Nat.mod_mod_of_dvd _ (dvd_mul_right q u),
              (Nat.chineseRemainder hcop_qu a₀ b).2.1, Nat.mod_eq_of_lt ha₀_lt]
          have hku : k % u = b := by
            dsimp [k]
            rw [Nat.mod_mod_of_dvd _ (dvd_mul_left u q),
              (Nat.chineseRemainder hcop_qu a₀ b).2.2, Nat.mod_eq_of_lt hb_lt]
          have hk_cop_q : Nat.Coprime k q := by
            rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec q k, hkq]; exact ha₀_cop.gcd_eq_one
          have hk_cop_u : Nat.Coprime k u := by
            rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec u k, hku, Nat.gcd_comm]; exact hb_cop.gcd_eq_one
          have hk_cong : (k * r) % q = N % q := by
            rw [← Nat.mod_mul_mod, hkq]
            exact (congSol_spec hq (hr_q r hr) ha₀_lt).mpr rfl
          refine ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr hk_lt, hk_cop_q.mul_right hk_cop_u⟩, hk_cong⟩, hku⟩
      rw [Finset.sum_congr rfl hper_r, Finset.sum_const, smul_eq_mul]
    calc (∑ a ∈ Finset.range (q * u),
            ((Ip.filter (fun r => (a * r) % q = N % q)).card : ℝ) *
            (if Nat.Coprime a (q * u) then (1 : ℝ) else 0))
        = ∑ a ∈ (Finset.range (q * u)).filter (fun a => Nat.Coprime a (q * u)),
            ((Ip.filter (fun r => (a * r) % q = N % q)).card : ℝ) := by
          rw [Finset.sum_filter]
          apply Finset.sum_congr rfl; intro a _; split_ifs <;> ring
      _ = ((Ip.card * u.totient : ℕ) : ℝ) := by exact_mod_cast hnat
      _ = (Ip.card : ℝ) * (u.totient : ℝ) := by push_cast; ring
  have hcop_iff_L : ∀ a : ℕ,
      (Nat.Coprime a (d₁ * d₂) ∧ Nat.Coprime a (d₁ * d₃)) ↔ Nat.Coprime a L := by
    intro a
    rw [hL_q1]
    constructor
    · rintro ⟨h1, h2⟩
      exact h1.mul_right (Nat.Coprime.coprime_dvd_right ⟨d₁ * g, by rw [hq2_eq, mul_comm]⟩ h2)
    · intro hL_c
      refine ⟨Nat.Coprime.coprime_dvd_right (dvd_mul_right _ _) hL_c, ?_⟩
      rw [← hL_q1, hL_q2] at hL_c
      exact Nat.Coprime.coprime_dvd_right (dvd_mul_right _ _) hL_c
  have hV10 :
      (∑ a ∈ Finset.range L,
        ((Ip.filter (fun r => (a * r) % (d₁ * d₂) = N % (d₁ * d₂))).card : ℝ) *
        (if Nat.Coprime a (d₁ * d₃) then (1 : ℝ) else 0)) =
      (Ip.card : ℝ) * (d₃p.totient : ℝ) := by
    have hcongr : (∑ a ∈ Finset.range L,
          ((Ip.filter (fun r => (a * r) % (d₁ * d₂) = N % (d₁ * d₂))).card : ℝ) *
          (if Nat.Coprime a (d₁ * d₃) then (1 : ℝ) else 0)) =
        (∑ a ∈ Finset.range ((d₁ * d₂) * d₃p),
          ((Ip.filter (fun r => (a * r) % (d₁ * d₂) = N % (d₁ * d₂))).card : ℝ) *
          (if Nat.Coprime a ((d₁ * d₂) * d₃p) then (1 : ℝ) else 0)) := by
      rw [← hL_q1]
      apply Finset.sum_congr rfl; intro a _
      by_cases hne : (Ip.filter (fun r => (a * r) % (d₁ * d₂) = N % (d₁ * d₂))).card = 0
      · simp [hne]
      · obtain ⟨r, hr⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hne)
        have hcong := (Finset.mem_filter.mp hr).2
        have ha_q1 : Nat.Coprime a (d₁ * d₂) := by
          let _ : NeZero (d₁ * d₂) := ⟨(Nat.mul_pos hd₁ hd₂).ne'⟩
          rw [← ZMod.isUnit_iff_coprime]
          refine isUnit_of_mul_isUnit_left (y := (r : ZMod (d₁ * d₂))) ?_
          have hz : ((a : ZMod (d₁ * d₂)) * (r : ZMod (d₁ * d₂))) = (N : ZMod (d₁ * d₂)) := by
            rw [← Nat.cast_mul, ZMod.natCast_eq_natCast_iff']; exact hcong
          rw [hz]; exact (ZMod.isUnit_iff_coprime N (d₁ * d₂)).mpr hN_q1
        have heq_c : Nat.Coprime a (d₁ * d₃) ↔ Nat.Coprime a L := by
          have := hcop_iff_L a
          tauto
        simp only [heq_c, hL_q1]
    rw [hcongr]
    exact hV_count (Nat.mul_pos hd₁ hd₂) hd3p_pos hcop_q1_3p hN_q1 hr_q1
  have hV20 :
      (∑ a ∈ Finset.range L,
        ((Ip.filter (fun r => (a * r) % (d₁ * d₃) = N % (d₁ * d₃))).card : ℝ) *
        (if Nat.Coprime a (d₁ * d₂) then (1 : ℝ) else 0)) =
      (Ip.card : ℝ) * (d₂p.totient : ℝ) := by
    have hcongr : (∑ a ∈ Finset.range L,
          ((Ip.filter (fun r => (a * r) % (d₁ * d₃) = N % (d₁ * d₃))).card : ℝ) *
          (if Nat.Coprime a (d₁ * d₂) then (1 : ℝ) else 0)) =
        (∑ a ∈ Finset.range ((d₁ * d₃) * d₂p),
          ((Ip.filter (fun r => (a * r) % (d₁ * d₃) = N % (d₁ * d₃))).card : ℝ) *
          (if Nat.Coprime a ((d₁ * d₃) * d₂p) then (1 : ℝ) else 0)) := by
      rw [← hL_q2]
      apply Finset.sum_congr rfl; intro a _
      by_cases hne : (Ip.filter (fun r => (a * r) % (d₁ * d₃) = N % (d₁ * d₃))).card = 0
      · simp [hne]
      · obtain ⟨r, hr⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hne)
        have hcong := (Finset.mem_filter.mp hr).2
        have ha_q2 : Nat.Coprime a (d₁ * d₃) := by
          let _ : NeZero (d₁ * d₃) := ⟨(Nat.mul_pos hd₁ hd₃).ne'⟩
          rw [← ZMod.isUnit_iff_coprime]
          refine isUnit_of_mul_isUnit_left (y := (r : ZMod (d₁ * d₃))) ?_
          have hz : ((a : ZMod (d₁ * d₃)) * (r : ZMod (d₁ * d₃))) = (N : ZMod (d₁ * d₃)) := by
            rw [← Nat.cast_mul, ZMod.natCast_eq_natCast_iff']; exact hcong
          rw [hz]; exact (ZMod.isUnit_iff_coprime N (d₁ * d₃)).mpr hN_q2
        have heq_c : Nat.Coprime a (d₁ * d₂) ↔ Nat.Coprime a L := by
          have := hcop_iff_L a
          tauto
        simp only [heq_c, hL_q2]
    rw [hcongr]
    exact hV_count (Nat.mul_pos hd₁ hd₃) hd2p_pos hcop_q2_2p hN_q2 hr_q2
  have hU0 :
      (∑ a ∈ Finset.range L,
        (if Nat.Coprime a (d₁ * d₂) ∧ Nat.Coprime a (d₁ * d₃) then (1 : ℝ) else 0)) =
      (L.totient : ℝ) := by
    have h1 : (∑ a ∈ Finset.range L,
          (if Nat.Coprime a (d₁ * d₂) ∧ Nat.Coprime a (d₁ * d₃) then (1 : ℝ) else 0)) =
        (((Finset.range L).filter (fun a => Nat.Coprime a L)).card : ℝ) := by
      rw [Finset.card_eq_sum_ones, Finset.sum_filter]
      push_cast
      apply Finset.sum_congr rfl; intro a _; simp [hcop_iff_L a]
    rw [h1]
    have htot_eq : L.totient = ((Finset.range L).filter (fun a => Nat.Coprime a L)).card := by
      rw [Nat.totient_eq_card_coprime]
      congr 1; ext a; simp [Nat.coprime_comm]
    rw [htot_eq]
  -- Simplify totient ratios and match apVar Ip (d₁ * g):
  have htot_q1 : ((d₁ * d₂).totient : ℝ) = ((d₁ * g).totient : ℝ) * (d₂p.totient : ℝ) := by
    rw [hq1_eq, Nat.totient_mul hcop_d1g_2p, Nat.cast_mul]
  have htot_q2 : ((d₁ * d₃).totient : ℝ) = ((d₁ * g).totient : ℝ) * (d₃p.totient : ℝ) := by
    rw [hq2_eq, Nat.totient_mul hcop_d1g_3p, Nat.cast_mul]
  have htot_L : (L.totient : ℝ) =
      ((d₁ * g).totient : ℝ) * (d₂p.totient : ℝ) * (d₃p.totient : ℝ) := by
    rw [hL_q1, Nat.totient_mul hcop_q1_3p, Nat.cast_mul, htot_q1]
  have hphi_g_ne : ((d₁ * g).totient : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (Nat.mul_pos hd₁ hg_pos)).ne'
  have hphi_2_ne : (d₂p.totient : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr hd2p_pos).ne'
  have hphi_3_ne : (d₃p.totient : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr hd3p_pos).ne'
  -- Also sum of fiber cardinalities over reduced classes mod (d₁ * g) equals Ip.card:
  have hsum_c :
      (∑ c ∈ (Finset.range (d₁ * g)).filter (fun c => Nat.Coprime c (d₁ * g)),
        ((Ip.filter (fun r => r % (d₁ * g) = c)).card : ℝ)) = (Ip.card : ℝ) := by
    have hmaps : ∀ r ∈ Ip,
        r % (d₁ * g) ∈ (Finset.range (d₁ * g)).filter (fun c => Nat.Coprime c (d₁ * g)) := by
      intro r hr
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt r (Nat.mul_pos hd₁ hg_pos)), ?_⟩
      rw [Nat.Coprime, ← Nat.gcd_rec (d₁ * g) r, Nat.gcd_comm]
      exact (hr_d1g r hr).gcd_eq_one
    exact_mod_cast (Finset.card_eq_sum_card_fiberwise hmaps).symm
  have hcard_units :
      (((Finset.range (d₁ * g)).filter (fun c => Nat.Coprime c (d₁ * g))).card : ℝ) =
        ((d₁ * g).totient : ℝ) := by
    have h1 : (d₁ * g).totient =
        ((Finset.range (d₁ * g)).filter (fun c => Nat.Coprime c (d₁ * g))).card := by
      rw [Nat.totient_eq_card_coprime]
      congr 1; ext c; simp [Nat.coprime_comm]
    exact_mod_cast h1.symm
  unfold apVar
  have hap_exp :
      (∑ c ∈ (Finset.range (d₁ * g)).filter (fun c => Nat.Coprime c (d₁ * g)),
        (((Ip.filter (fun r => r % (d₁ * g) = c)).card : ℝ) -
          (Ip.card : ℝ) / ((d₁ * g).totient : ℝ)) ^ 2) =
      (∑ c ∈ (Finset.range (d₁ * g)).filter (fun c => Nat.Coprime c (d₁ * g)),
        ((Ip.filter (fun r => r % (d₁ * g) = c)).card : ℝ) ^ 2) -
      (Ip.card : ℝ) ^ 2 / ((d₁ * g).totient : ℝ) := by
    have hsq : ∀ c : ℕ,
        (((Ip.filter (fun r => r % (d₁ * g) = c)).card : ℝ) -
          (Ip.card : ℝ) / ((d₁ * g).totient : ℝ)) ^ 2 =
        ((Ip.filter (fun r => r % (d₁ * g) = c)).card : ℝ) ^ 2 -
        2 * ((Ip.card : ℝ) / ((d₁ * g).totient : ℝ)) *
          ((Ip.filter (fun r => r % (d₁ * g) = c)).card : ℝ) +
        ((Ip.card : ℝ) / ((d₁ * g).totient : ℝ)) ^ 2 := fun _ => by ring
    simp_rw [hsq]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_c,
      Finset.sum_const, nsmul_eq_mul, hcard_units]
    field_simp [hphi_g_ne]
    ring
  rw [hexpand, hW0, hV10, hV20, hU0, hap_exp, htot_q1, htot_q2, htot_L]
  field_simp [hphi_g_ne, hphi_2_ne, hphi_3_ne]
  ring

/-! ### Part 2: `h ≠ 0` Fourier Coefficient Identity & Bounds for `T_MT` and `T_U` -/

/-- Exact `h ≠ 0` Fourier expansion of `rowErr * rowErr` modulo `L = d₁ * g * d₂' * d₃'`. -/
theorem rowErr_mul_fourier_eq
    {N d₁ d₂ d₃ : ℕ} {Ip : Finset ℕ} (h : ℤ)
    (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂) (hd₃ : 1 ≤ d₃)
    (hcop12 : Nat.Coprime d₁ d₂) (hcop13 : Nat.Coprime d₁ d₃)
    (hsq2 : Squarefree d₂) (hsq3 : Squarefree d₃)
    (hN1 : Nat.Coprime d₁ N) (hN2 : Nat.Coprime d₂ N) (hN3 : Nat.Coprime d₃ N)
    (hIp_cop : ∀ r ∈ Ip, Nat.Coprime r (d₁ * d₂ * d₃)) :
    let g := Nat.gcd d₂ d₃
    let d₂p := d₂ / g
    let d₃p := d₃ / g
    let L := d₁ * g * d₂p * d₃p
    (∑ a ∈ Finset.range L,
        ((rowErr Ip N (d₁ * d₂) a * rowErr Ip N (d₁ * d₃) a : ℝ) : ℂ) *
          SwitchSqrt.eC (((h : ℝ) * (a : ℝ)) / (L : ℝ))) =
      (∑ r₁ ∈ Ip,
          SwitchSqrt.eC (((h : ℝ) * (crtPairSol (d₁ * g) d₂p d₃p N r₁ r₁ : ℝ)) / (L : ℝ))) +
      (∑ r₁ ∈ Ip, ∑ r₂ ∈ Ip.filter (fun r₂ => r₂ ≠ r₁ ∧ r₁ % (d₁ * g) = r₂ % (d₁ * g)),
          SwitchSqrt.eC (((h : ℝ) * (crtPairSol (d₁ * g) d₂p d₃p N r₁ r₂ : ℝ)) / (L : ℝ))) -
      (((Ip.card : ℝ) / ((d₁ * d₃).totient : ℝ) : ℝ) : ℂ) *
        (∑ r₁ ∈ Ip, ∑ a ∈ (Finset.range L).filter
            (fun a => (a * r₁) % (d₁ * d₂) = N % (d₁ * d₂) ∧ Nat.Coprime a d₃p),
          SwitchSqrt.eC (((h : ℝ) * (a : ℝ)) / (L : ℝ))) -
      (((Ip.card : ℝ) / ((d₁ * d₂).totient : ℝ) : ℝ) : ℂ) *
        (∑ r₂ ∈ Ip, ∑ a ∈ (Finset.range L).filter
            (fun a => (a * r₂) % (d₁ * d₃) = N % (d₁ * d₃) ∧ Nat.Coprime a d₂p),
          SwitchSqrt.eC (((h : ℝ) * (a : ℝ)) / (L : ℝ))) +
      ((((Ip.card : ℝ) / ((d₁ * d₂).totient : ℝ)) *
        ((Ip.card : ℝ) / ((d₁ * d₃).totient : ℝ)) : ℝ) : ℂ) *
        (∑ a ∈ (Finset.range L).filter (fun a => Nat.Coprime a L),
          SwitchSqrt.eC (((h : ℝ) * (a : ℝ)) / (L : ℝ))) := by
  intro g d₂p d₃p L
  have hg_pos : 1 ≤ g := Nat.gcd_pos_of_pos_left d₃ hd₂
  have hd2_eq : g * d₂p = d₂ := Nat.mul_div_cancel' (Nat.gcd_dvd_left d₂ d₃)
  have hd3_eq : g * d₃p = d₃ := Nat.mul_div_cancel' (Nat.gcd_dvd_right d₂ d₃)
  have hd2p_pos : 1 ≤ d₂p := Nat.div_pos (Nat.le_of_dvd hd₂ (Nat.gcd_dvd_left d₂ d₃)) hg_pos
  have hd3p_pos : 1 ≤ d₃p := Nat.div_pos (Nat.le_of_dvd hd₃ (Nat.gcd_dvd_right d₂ d₃)) hg_pos
  have hcop_23 : Nat.Coprime d₂p d₃p := Nat.coprime_div_gcd_div_gcd hg_pos
  have hcop_g2 : Nat.Coprime g d₂p := (Nat.squarefree_mul_iff.mp (hd2_eq.symm ▸ hsq2)).1
  have hcop_g3 : Nat.Coprime g d₃p := (Nat.squarefree_mul_iff.mp (hd3_eq.symm ▸ hsq3)).1
  have hcop_1_2p : Nat.Coprime d₁ d₂p :=
    Nat.Coprime.coprime_dvd_right ⟨g, by rw [mul_comm, hd2_eq]⟩ hcop12
  have hcop_1_3p : Nat.Coprime d₁ d₃p :=
    Nat.Coprime.coprime_dvd_right ⟨g, by rw [mul_comm, hd3_eq]⟩ hcop13
  have hcop_d1g_2p : Nat.Coprime (d₁ * g) d₂p := hcop_1_2p.mul_left hcop_g2
  have hcop_d1g_3p : Nat.Coprime (d₁ * g) d₃p := hcop_1_3p.mul_left hcop_g3
  have hL_q1 : L = (d₁ * d₂) * d₃p := by dsimp [L]; rw [← hd2_eq]; ring
  have hL_q2 : L = (d₁ * d₃) * d₂p := by dsimp [L]; rw [← hd3_eq]; ring
  have hq1_eq : d₁ * d₂ = (d₁ * g) * d₂p := by rw [← hd2_eq]; ring
  have hq2_eq : d₁ * d₃ = (d₁ * g) * d₃p := by rw [← hd3_eq]; ring
  have hN_d1g : Nat.Coprime N (d₁ * g) :=
    (hN1.mul_left (Nat.Coprime.coprime_dvd_left (Nat.gcd_dvd_left d₂ d₃) hN2)).symm
  have hN_q1 : Nat.Coprime N (d₁ * d₂) := (hN1.mul_left hN2).symm
  have hN_q2 : Nat.Coprime N (d₁ * d₃) := (hN1.mul_left hN3).symm
  have hr_q1 : ∀ r ∈ Ip, Nat.Coprime r (d₁ * d₂) := fun r hr =>
    Nat.Coprime.coprime_dvd_right (dvd_mul_right (d₁ * d₂) d₃) (hIp_cop r hr)
  have hr_q2 : ∀ r ∈ Ip, Nat.Coprime r (d₁ * d₃) := fun r hr =>
    Nat.Coprime.coprime_dvd_right ⟨d₂, by ring⟩ (hIp_cop r hr)
  have hcop_iff_L : ∀ a : ℕ,
      (Nat.Coprime a (d₁ * d₂) ∧ Nat.Coprime a (d₁ * d₃)) ↔ Nat.Coprime a L := by
    intro a; rw [hL_q1]
    constructor
    · rintro ⟨h1, h2⟩
      exact h1.mul_right (Nat.Coprime.coprime_dvd_right ⟨d₁ * g, by rw [hq2_eq, mul_comm]⟩ h2)
    · intro hL_c
      refine ⟨Nat.Coprime.coprime_dvd_right (dvd_mul_right _ _) hL_c, ?_⟩
      rw [← hL_q1, hL_q2] at hL_c
      exact Nat.Coprime.coprime_dvd_right (dvd_mul_right _ _) hL_c
  have hexpand :
      (∑ a ∈ Finset.range L,
        ((rowErr Ip N (d₁ * d₂) a * rowErr Ip N (d₁ * d₃) a : ℝ) : ℂ) *
          SwitchSqrt.eC (((h : ℝ) * (a : ℝ)) / (L : ℝ))) =
      (∑ a ∈ Finset.range L,
        (((Ip.filter (fun r => (a * r) % (d₁ * d₂) = N % (d₁ * d₂))).card : ℂ) *
         ((Ip.filter (fun r => (a * r) % (d₁ * d₃) = N % (d₁ * d₃))).card : ℂ)) *
          SwitchSqrt.eC (((h : ℝ) * (a : ℝ)) / (L : ℝ))) -
      (((Ip.card : ℝ) / ((d₁ * d₃).totient : ℝ) : ℝ) : ℂ) *
        (∑ a ∈ Finset.range L,
          ((Ip.filter (fun r => (a * r) % (d₁ * d₂) = N % (d₁ * d₂))).card : ℂ) *
            (if Nat.Coprime a (d₁ * d₃) then (1 : ℂ) else 0) *
            SwitchSqrt.eC (((h : ℝ) * (a : ℝ)) / (L : ℝ))) -
      (((Ip.card : ℝ) / ((d₁ * d₂).totient : ℝ) : ℝ) : ℂ) *
        (∑ a ∈ Finset.range L,
          ((Ip.filter (fun r => (a * r) % (d₁ * d₃) = N % (d₁ * d₃))).card : ℂ) *
            (if Nat.Coprime a (d₁ * d₂) then (1 : ℂ) else 0) *
            SwitchSqrt.eC (((h : ℝ) * (a : ℝ)) / (L : ℝ))) +
      ((((Ip.card : ℝ) / ((d₁ * d₂).totient : ℝ)) *
        ((Ip.card : ℝ) / ((d₁ * d₃).totient : ℝ)) : ℝ) : ℂ) *
        (∑ a ∈ (Finset.range L).filter (fun a => Nat.Coprime a L),
          SwitchSqrt.eC (((h : ℝ) * (a : ℝ)) / (L : ℝ))) := by
    rw [Finset.sum_filter (s := Finset.range L)]
    have hpt : ∀ a ∈ Finset.range L,
        ((rowErr Ip N (d₁ * d₂) a * rowErr Ip N (d₁ * d₃) a : ℝ) : ℂ) *
          SwitchSqrt.eC (((h : ℝ) * (a : ℝ)) / (L : ℝ)) =
        ((((Ip.filter (fun r => (a * r) % (d₁ * d₂) = N % (d₁ * d₂))).card : ℂ) *
          ((Ip.filter (fun r => (a * r) % (d₁ * d₃) = N % (d₁ * d₃))).card : ℂ)) *
            SwitchSqrt.eC (((h : ℝ) * (a : ℝ)) / (L : ℝ))) -
        (((Ip.card : ℝ) / ((d₁ * d₃).totient : ℝ) : ℝ) : ℂ) *
          (((Ip.filter (fun r => (a * r) % (d₁ * d₂) = N % (d₁ * d₂))).card : ℂ) *
            (if Nat.Coprime a (d₁ * d₃) then (1 : ℂ) else 0) *
            SwitchSqrt.eC (((h : ℝ) * (a : ℝ)) / (L : ℝ))) -
        (((Ip.card : ℝ) / ((d₁ * d₂).totient : ℝ) : ℝ) : ℂ) *
          (((Ip.filter (fun r => (a * r) % (d₁ * d₃) = N % (d₁ * d₃))).card : ℂ) *
            (if Nat.Coprime a (d₁ * d₂) then (1 : ℂ) else 0) *
            SwitchSqrt.eC (((h : ℝ) * (a : ℝ)) / (L : ℝ))) +
        ((((Ip.card : ℝ) / ((d₁ * d₂).totient : ℝ)) *
          ((Ip.card : ℝ) / ((d₁ * d₃).totient : ℝ)) : ℝ) : ℂ) *
          (if Nat.Coprime a L then SwitchSqrt.eC (((h : ℝ) * (a : ℝ)) / (L : ℝ)) else 0) := by
      intro a _
      unfold rowErr
      have hcL := (hcop_iff_L a).symm
      by_cases hc1 : Nat.Coprime a (d₁ * d₂) <;> by_cases hc2 : Nat.Coprime a (d₁ * d₃)
      · have hL_t : Nat.Coprime a L := hcL.mpr ⟨hc1, hc2⟩
        rw [ite_eq_left hc1, ite_eq_left hc2, ite_eq_left hc1, ite_eq_left hc2, ite_eq_left hL_t]
        push_cast; ring
      · have hL_f : ¬ Nat.Coprime a L := fun h0 => hc2 (hcL.mp h0).2
        rw [ite_eq_left hc1, ite_eq_right hc2, ite_eq_left hc1, ite_eq_right hc2, ite_eq_right hL_f]
        push_cast; ring
      · have hL_f : ¬ Nat.Coprime a L := fun h0 => hc1 (hcL.mp h0).1
        rw [ite_eq_right hc1, ite_eq_left hc2, ite_eq_right hc1, ite_eq_left hc2, ite_eq_right hL_f]
        push_cast; ring
      · have hL_f : ¬ Nat.Coprime a L := fun h0 => hc1 (hcL.mp h0).1
        rw [ite_eq_right hc1, ite_eq_right hc2, ite_eq_right hc1, ite_eq_right hc2, ite_eq_right hL_f]
        push_cast; ring
    rw [Finset.sum_congr rfl hpt]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hexpand]
  -- Evaluate W(h), V1(h), V2(h):
  have hWh :
      (∑ a ∈ Finset.range L,
        (((Ip.filter (fun r => (a * r) % (d₁ * d₂) = N % (d₁ * d₂))).card : ℂ) *
         ((Ip.filter (fun r => (a * r) % (d₁ * d₃) = N % (d₁ * d₃))).card : ℂ)) *
          SwitchSqrt.eC (((h : ℝ) * (a : ℝ)) / (L : ℝ))) =
      (∑ r₁ ∈ Ip,
          SwitchSqrt.eC (((h : ℝ) * (crtPairSol (d₁ * g) d₂p d₃p N r₁ r₁ : ℝ)) / (L : ℝ))) +
      (∑ r₁ ∈ Ip, ∑ r₂ ∈ Ip.filter (fun r₂ => r₂ ≠ r₁ ∧ r₁ % (d₁ * g) = r₂ % (d₁ * g)),
          SwitchSqrt.eC (((h : ℝ) * (crtPairSol (d₁ * g) d₂p d₃p N r₁ r₂ : ℝ)) / (L : ℝ))) := by
    have hprod_c : ∀ a ∈ Finset.range L,
        (((Ip.filter (fun r => (a * r) % (d₁ * d₂) = N % (d₁ * d₂))).card : ℂ) *
         ((Ip.filter (fun r => (a * r) % (d₁ * d₃) = N % (d₁ * d₃))).card : ℂ)) *
          SwitchSqrt.eC (((h : ℝ) * (a : ℝ)) / (L : ℝ)) =
        ∑ r₁ ∈ Ip, ∑ r₂ ∈ Ip,
          if ((a * r₁) % (d₁ * d₂) = N % (d₁ * d₂) ∧
              (a * r₂) % (d₁ * d₃) = N % (d₁ * d₃))
          then SwitchSqrt.eC (((h : ℝ) * (a : ℝ)) / (L : ℝ)) else 0 := by
      intro a _
      rw [Finset.card_eq_sum_ones, Finset.card_eq_sum_ones,
        Finset.sum_filter (s := Ip), Finset.sum_filter (s := Ip)]
      push_cast
      rw [Finset.sum_mul, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro r₁ _
      rw [Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro r₂ _
      by_cases h1 : (a * r₁) % (d₁ * d₂) = N % (d₁ * d₂) <;>
        by_cases h2 : (a * r₂) % (d₁ * d₃) = N % (d₁ * d₃) <;> simp [h1, h2]
    rw [Finset.sum_congr rfl hprod_c, Finset.sum_comm, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro r₁ hr₁
    rw [Finset.sum_comm]
    have hper_r2 : ∀ r₂ ∈ Ip,
        (∑ a ∈ Finset.range L,
          if ((a * r₁) % (d₁ * d₂) = N % (d₁ * d₂) ∧
              (a * r₂) % (d₁ * d₃) = N % (d₁ * d₃))
          then SwitchSqrt.eC (((h : ℝ) * (a : ℝ)) / (L : ℝ)) else 0) =
        if r₁ % (d₁ * g) = r₂ % (d₁ * g) then
          SwitchSqrt.eC (((h : ℝ) * (crtPairSol (d₁ * g) d₂p d₃p N r₁ r₂ : ℝ)) / (L : ℝ))
        else 0 := by
      intro r₂ hr₂
      have hcongr_a : ∀ a ∈ Finset.range L,
          (if ((a * r₁) % (d₁ * d₂) = N % (d₁ * d₂) ∧
               (a * r₂) % (d₁ * d₃) = N % (d₁ * d₃))
           then SwitchSqrt.eC (((h : ℝ) * (a : ℝ)) / (L : ℝ)) else 0) =
          if (r₁ % (d₁ * g) = r₂ % (d₁ * g) ∧ a = crtPairSol (d₁ * g) d₂p d₃p N r₁ r₂)
          then SwitchSqrt.eC (((h : ℝ) * (a : ℝ)) / (L : ℝ)) else 0 := by
        intro a ha
        have hiff : (((a * r₁) % (d₁ * d₂) = N % (d₁ * d₂)) ∧
                     ((a * r₂) % (d₁ * d₃) = N % (d₁ * d₃))) ↔
            (r₁ % (d₁ * g) = r₂ % (d₁ * g) ∧ a = crtPairSol (d₁ * g) d₂p d₃p N r₁ r₂) := by
          rw [hq1_eq, hq2_eq]
          exact crtPairSol_iff (Nat.mul_pos hd₁ hg_pos) hd2p_pos hd3p_pos
            hcop_d1g_2p hcop_d1g_3p hcop_23
            (hq1_eq ▸ hr_q1 r₁ hr₁) (hq2_eq ▸ hr_q2 r₂ hr₂) hN_d1g
            (Finset.mem_range.mp ha)
        simp only [hiff]
      rw [Finset.sum_congr rfl hcongr_a]
      by_cases hrr : r₁ % (d₁ * g) = r₂ % (d₁ * g)
      · simp only [hrr, true_and, ↓reduceIte]
        have hmem_m0 : crtPairSol (d₁ * g) d₂p d₃p N r₁ r₂ ∈ Finset.range L :=
          Finset.mem_range.mpr (crtPairSol_lt (Nat.mul_pos hd₁ hg_pos) hd2p_pos hd3p_pos
            (hcop_d1g_3p.mul_left hcop_23) N r₁ r₂)
        rw [← Finset.sum_filter, Finset.filter_eq' _ _]
        simp [hmem_m0]
      · simp [hrr]
    rw [Finset.sum_congr rfl hper_r2, ← Finset.add_sum_erase _ _ hr₁]
    simp only [↓reduceIte]
    refine congrArg₂ (· + ·) rfl ?_
    rw [← Finset.sum_filter]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext r₂; simp only [Finset.mem_erase, Finset.mem_filter]; tauto
  have hV1h :
      (∑ a ∈ Finset.range L,
        ((Ip.filter (fun r => (a * r) % (d₁ * d₂) = N % (d₁ * d₂))).card : ℂ) *
          (if Nat.Coprime a (d₁ * d₃) then (1 : ℂ) else 0) *
          SwitchSqrt.eC (((h : ℝ) * (a : ℝ)) / (L : ℝ))) =
      ∑ r₁ ∈ Ip, ∑ a ∈ (Finset.range L).filter
          (fun a => (a * r₁) % (d₁ * d₂) = N % (d₁ * d₂) ∧ Nat.Coprime a d₃p),
        SwitchSqrt.eC (((h : ℝ) * (a : ℝ)) / (L : ℝ)) := by
    have h1 : ∀ a ∈ Finset.range L,
        ((Ip.filter (fun r => (a * r) % (d₁ * d₂) = N % (d₁ * d₂))).card : ℂ) *
          (if Nat.Coprime a (d₁ * d₃) then (1 : ℂ) else 0) *
          SwitchSqrt.eC (((h : ℝ) * (a : ℝ)) / (L : ℝ)) =
        ∑ r₁ ∈ Ip,
          if ((a * r₁) % (d₁ * d₂) = N % (d₁ * d₂) ∧ Nat.Coprime a d₃p)
          then SwitchSqrt.eC (((h : ℝ) * (a : ℝ)) / (L : ℝ)) else 0 := by
      intro a _
      rw [Finset.card_eq_sum_ones, Finset.sum_filter (s := Ip)]
      push_cast
      rw [Finset.sum_mul, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro r₁ _
      by_cases hcong : (a * r₁) % (d₁ * d₂) = N % (d₁ * d₂)
      · have ha_q1 : Nat.Coprime a (d₁ * d₂) := by
          let _ : NeZero (d₁ * d₂) := ⟨(Nat.mul_pos hd₁ hd₂).ne'⟩
          rw [← ZMod.isUnit_iff_coprime]
          refine isUnit_of_mul_isUnit_left (y := (r₁ : ZMod (d₁ * d₂))) ?_
          have hz : ((a : ZMod (d₁ * d₂)) * (r₁ : ZMod (d₁ * d₂))) = (N : ZMod (d₁ * d₂)) := by
            rw [← Nat.cast_mul, ZMod.natCast_eq_natCast_iff']; exact hcong
          rw [hz]; exact (ZMod.isUnit_iff_coprime N (d₁ * d₂)).mpr hN_q1
        have ha_d1g : Nat.Coprime a (d₁ * g) :=
          Nat.Coprime.coprime_dvd_right ⟨d₂p, hq1_eq⟩ ha_q1
        have hiff_c : Nat.Coprime a (d₁ * d₃) ↔ Nat.Coprime a d₃p := by
          rw [hq2_eq]
          exact ⟨fun hc => Nat.Coprime.coprime_dvd_right (dvd_mul_left _ _) hc,
                 fun hc => ha_d1g.mul_right hc⟩
        simp [hcong, hiff_c]
      · simp [hcong]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    apply Finset.sum_congr rfl; intro r₁ _
    rw [Finset.sum_filter]
  have hV2h :
      (∑ a ∈ Finset.range L,
        ((Ip.filter (fun r => (a * r) % (d₁ * d₃) = N % (d₁ * d₃))).card : ℂ) *
          (if Nat.Coprime a (d₁ * d₂) then (1 : ℂ) else 0) *
          SwitchSqrt.eC (((h : ℝ) * (a : ℝ)) / (L : ℝ))) =
      ∑ r₂ ∈ Ip, ∑ a ∈ (Finset.range L).filter
          (fun a => (a * r₂) % (d₁ * d₃) = N % (d₁ * d₃) ∧ Nat.Coprime a d₂p),
        SwitchSqrt.eC (((h : ℝ) * (a : ℝ)) / (L : ℝ)) := by
    have h1 : ∀ a ∈ Finset.range L,
        ((Ip.filter (fun r => (a * r) % (d₁ * d₃) = N % (d₁ * d₃))).card : ℂ) *
          (if Nat.Coprime a (d₁ * d₂) then (1 : ℂ) else 0) *
          SwitchSqrt.eC (((h : ℝ) * (a : ℝ)) / (L : ℝ)) =
        ∑ r₂ ∈ Ip,
          if ((a * r₂) % (d₁ * d₃) = N % (d₁ * d₃) ∧ Nat.Coprime a d₂p)
          then SwitchSqrt.eC (((h : ℝ) * (a : ℝ)) / (L : ℝ)) else 0 := by
      intro a _
      rw [Finset.card_eq_sum_ones, Finset.sum_filter (s := Ip)]
      push_cast
      rw [Finset.sum_mul, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro r₂ _
      by_cases hcong : (a * r₂) % (d₁ * d₃) = N % (d₁ * d₃)
      · have ha_q2 : Nat.Coprime a (d₁ * d₃) := by
          let _ : NeZero (d₁ * d₃) := ⟨(Nat.mul_pos hd₁ hd₃).ne'⟩
          rw [← ZMod.isUnit_iff_coprime]
          refine isUnit_of_mul_isUnit_left (y := (r₂ : ZMod (d₁ * d₃))) ?_
          have hz : ((a : ZMod (d₁ * d₃)) * (r₂ : ZMod (d₁ * d₃))) = (N : ZMod (d₁ * d₃)) := by
            rw [← Nat.cast_mul, ZMod.natCast_eq_natCast_iff']; exact hcong
          rw [hz]; exact (ZMod.isUnit_iff_coprime N (d₁ * d₃)).mpr hN_q2
        have ha_d1g : Nat.Coprime a (d₁ * g) :=
          Nat.Coprime.coprime_dvd_right ⟨d₃p, hq2_eq⟩ ha_q2
        have hiff_c : Nat.Coprime a (d₁ * d₂) ↔ Nat.Coprime a d₂p := by
          rw [hq1_eq]
          exact ⟨fun hc => Nat.Coprime.coprime_dvd_right (dvd_mul_left _ _) hc,
                 fun hc => ha_d1g.mul_right hc⟩
        simp [hcong, hiff_c]
      · simp [hcong]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    apply Finset.sum_congr rfl; intro r₂ _
    rw [Finset.sum_filter]
  rw [hWh, hV1h, hV2h]

/-- Single-hit variance bound when `R₂ - R₁ ≤ m`: at most one integer in `Ioc R₁ R₂` lies
in each residue class modulo `m`, giving `apVar Ip m ≤ 6 * (R₂ - R₁) * (1 + log m)`. -/
lemma apVar_le_of_interval_le {R₁ R₂ m : ℕ} (hm : 1 ≤ m) (hL_le : R₂ - R₁ ≤ m) :
    let Ip := (Finset.Ioc R₁ R₂).filter Nat.Prime
    apVar Ip m ≤ 6 * ((R₂ - R₁ : ℕ) : ℝ) * (1 + Real.log (m : ℝ)) := by
  intro Ip
  unfold apVar
  set U := (Finset.range m).filter (fun a => Nat.Coprime a m)
  have hcard_le1 : ∀ a ∈ U, (Ip.filter (fun r => r % m = a)).card ≤ 1 := by
    intro a _
    refine Finset.card_le_one.mpr ?_
    intro r₁ hr₁ r₂ hr₂
    have h1 := Finset.mem_filter.mp hr₁
    have h2 := Finset.mem_filter.mp hr₂
    have hI1 := Finset.mem_Ioc.mp (Finset.mem_filter.mp h1.1).1
    have hI2 := Finset.mem_Ioc.mp (Finset.mem_filter.mp h2.1).1
    have hmod : r₁ % m = r₂ % m := h1.2.trans h2.2.symm
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hdvd : m ∣ (r₂ - r₁) := (Nat.modEq_iff_dvd' hlt.le).mp hmod
      have hle_m : m ≤ r₂ - r₁ := Nat.le_of_dvd (by omega) hdvd
      omega
    · have hdvd : m ∣ (r₁ - r₂) := (Nat.modEq_iff_dvd' hgt.le).mp hmod.symm
      have hle_m : m ≤ r₁ - r₂ := Nat.le_of_dvd (by omega) hdvd
      omega
  have hsq_split : ∀ a ∈ U,
      (((Ip.filter (fun r => r % m = a)).card : ℝ) -
        (Ip.card : ℝ) / (Nat.totient m : ℝ)) ^ 2 ≤
      2 * ((Ip.filter (fun r => r % m = a)).card : ℝ) +
      2 * ((Ip.card : ℝ) / (Nat.totient m : ℝ)) ^ 2 := by
    intro a ha
    set c := ((Ip.filter (fun r => r % m = a)).card : ℝ)
    set μ := (Ip.card : ℝ) / (Nat.totient m : ℝ)
    have hc0 : 0 ≤ c := Nat.cast_nonneg _
    have hc1 : c ≤ 1 := by dsimp [c]; exact_mod_cast hcard_le1 a ha
    have hcsq : c ^ 2 ≤ c := by nlinarith
    have h2 : (c - μ) ^ 2 ≤ 2 * c ^ 2 + 2 * μ ^ 2 := by nlinarith [sq_nonneg (c + μ)]
    linarith
  have hsum_c : (∑ a ∈ U, ((Ip.filter (fun r => r % m = a)).card : ℝ)) ≤
      ((R₂ - R₁ : ℕ) : ℝ) := by
    have h1 : (∑ a ∈ U, (Ip.filter (fun r => r % m = a)).card) ≤ Ip.card := by
      calc (∑ a ∈ U, (Ip.filter (fun r => r % m = a)).card)
          ≤ ∑ a ∈ Finset.range m, (Ip.filter (fun r => r % m = a)).card :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
        _ = Ip.card := by
            have hmaps : ∀ r ∈ Ip, r % m ∈ Finset.range m :=
              fun r _ => Finset.mem_range.mpr (Nat.mod_lt r hm)
            exact (Finset.card_eq_sum_card_fiberwise hmaps).symm
    have h2 : Ip.card ≤ R₂ - R₁ :=
      (Finset.card_filter_le _ _).trans (by simp [Nat.card_Ioc])
    exact_mod_cast h1.trans h2
  have hU_card : (U.card : ℝ) = (Nat.totient m : ℝ) := by
    have h1 : m.totient = U.card := by
      rw [Nat.totient_eq_card_coprime]
      congr 1; ext a; simp [U, Nat.coprime_comm]
    exact_mod_cast h1.symm
  have hphi_pos : (0 : ℝ) < (Nat.totient m : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hm
  have hIp_le : (Ip.card : ℝ) ≤ ((R₂ - R₁ : ℕ) : ℝ) := by
    have h2 : Ip.card ≤ R₂ - R₁ :=
      (Finset.card_filter_le _ _).trans (by simp [Nat.card_Ioc])
    exact_mod_cast h2
  have hIp_m : (Ip.card : ℝ) ≤ (m : ℝ) :=
    hIp_le.trans (by exact_mod_cast hL_le)
  have hmean_sum :
      (∑ _a ∈ U, 2 * ((Ip.card : ℝ) / (Nat.totient m : ℝ)) ^ 2) ≤
      4 * ((R₂ - R₁ : ℕ) : ℝ) * (1 + Real.log (m : ℝ)) := by
    rw [Finset.sum_const, nsmul_eq_mul, hU_card]
    have h1 : (Nat.totient m : ℝ) * (2 * ((Ip.card : ℝ) / (Nat.totient m : ℝ)) ^ 2) =
        2 * (Ip.card : ℝ) * ((Ip.card : ℝ) / (Nat.totient m : ℝ)) := by
      field_simp [hphi_pos.ne']
    rw [h1]
    have h2 : (Ip.card : ℝ) / (Nat.totient m : ℝ) ≤ 2 * (1 + Real.log (m : ℝ)) := by
      calc (Ip.card : ℝ) / (Nat.totient m : ℝ)
          ≤ (m : ℝ) / (Nat.totient m : ℝ) := div_le_div_of_nonneg_right hIp_m hphi_pos.le
        _ ≤ 2 * (1 + Real.log (m : ℝ)) :=
            ExceptionalModuli.div_totient_le_two_mul_one_add_log m hm
    calc 2 * (Ip.card : ℝ) * ((Ip.card : ℝ) / (Nat.totient m : ℝ))
        ≤ 2 * ((R₂ - R₁ : ℕ) : ℝ) * (2 * (1 + Real.log (m : ℝ))) :=
          mul_le_mul (by linarith) h2 (by positivity) (by positivity)
      _ = 4 * ((R₂ - R₁ : ℕ) : ℝ) * (1 + Real.log (m : ℝ)) := by ring
  have hlog_nn : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast hm)
  calc ∑ a ∈ U, (((Ip.filter (fun r => r % m = a)).card : ℝ) -
          (Ip.card : ℝ) / (Nat.totient m : ℝ)) ^ 2
      ≤ ∑ a ∈ U, (2 * ((Ip.filter (fun r => r % m = a)).card : ℝ) +
          2 * ((Ip.card : ℝ) / (Nat.totient m : ℝ)) ^ 2) := Finset.sum_le_sum hsq_split
    _ = 2 * (∑ a ∈ U, ((Ip.filter (fun r => r % m = a)).card : ℝ)) +
        ∑ _a ∈ U, 2 * ((Ip.card : ℝ) / (Nat.totient m : ℝ)) ^ 2 := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ 2 * ((R₂ - R₁ : ℕ) : ℝ) + 4 * ((R₂ - R₁ : ℕ) : ℝ) * (1 + Real.log (m : ℝ)) :=
        (add_le_add (by linarith) hmean_sum)
    _ ≤ 6 * ((R₂ - R₁ : ℕ) : ℝ) * (1 + Real.log (m : ℝ)) := by nlinarith

/-- Grouped `T_MT` (`h = 0`) bound combining Barban-Davenport-Halberstam (`2 * m < R₁`)
and single-hit variance (`2 * m ≥ R₁`, `2 * (R₂ - R₁) ≤ R₁`). -/
theorem two_factor_MT_bound
    (R₁ R₂ Q₁ Q₂ D₁ B F₀ : ℕ) (S₂ : Finset ℕ) (D₁_supp : Finset ℕ)
    (β : ℕ → ℝ) (M_β M_τ1 Msw : ℝ)
    (hD₁ : 4 ≤ D₁) (hB : 1 ≤ B) (hR : R₁ < R₂) (hLR_half : 2 * (R₂ - R₁) ≤ R₁)
    (_hQ : Q₁ < Q₂) (hF₀ : 2 ≤ F₀) (hFD : 2 * F₀ ≤ D₁) (hMsw0 : 0 ≤ Msw)
    (hMβ : 0 ≤ M_β) (hβ_bd : ∀ d₂ ∈ S₂, |β d₂| ≤ M_β)
    (hS₂_sub : S₂ ⊆ Finset.Icc 1 B)
    (hD₁_sub : D₁_supp ⊆ Finset.Icc 1 (3 * D₁))
    (hMτ1_nn : 0 ≤ M_τ1)
    (hτ1_bd : ∀ m ∈ Finset.Icc 1 (3 * D₁ * B), (m.divisors.card : ℝ) ≤ M_τ1)
    (hsw : ∀ (f : ℕ) [NeZero f] (χ : DirichletCharacter ℂ f),
      2 ≤ f → f ≤ F₀ → χ.IsPrimitive →
      ‖∑ r ∈ (Finset.Ioc R₁ R₂).filter Nat.Prime, χ (r : ZMod f)‖ ≤ Msw) :
    let Ip := (Finset.Ioc R₁ R₂).filter Nat.Prime
    let L_Q := Q₂ - Q₁
    let c₀ : ℝ := (SwitchSqrt.bumpHat 0).re
    (∑ d₁ ∈ D₁_supp, SwitchSqrt.bumpFun ((d₁ : ℝ) / (D₁ : ℝ)) *
      ∑ d₂ ∈ S₂.filter (Nat.Coprime d₁), ∑ d₃ ∈ S₂.filter (Nat.Coprime d₁),
        β d₂ * β d₃ *
          (((L_Q : ℝ) /
            ((d₁ * (Nat.gcd d₂ d₃ * (d₂ / Nat.gcd d₂ d₃) * (d₃ / Nat.gcd d₂ d₃)) : ℕ) : ℝ)) *
            c₀ * apVar Ip (d₁ * Nat.gcd d₂ d₃))) ≤
      4 * M_β ^ 2 * M_τ1 * ((Q₂ - Q₁ : ℕ) : ℝ) * (1 + Real.log (B : ℝ)) ^ 2 *
        (((Nat.log 2 (3 * D₁ * B) + 1 : ℕ) : ℝ) *
          ((2 * Real.log ((6 * D₁ * B : ℕ) : ℝ) + 1) ^ 2 *
            (Real.log ((6 * D₁ * B : ℕ) : ℝ) + 1) *
            (((F₀ : ℝ) / ((D₁ / 2 : ℕ) : ℝ)) * Msw ^ 2 +
              ((Nat.log 2 (6 * D₁ * B) + 1 : ℕ) : ℝ) *
                (4 * ((R₂ - R₁ : ℕ) : ℝ) ^ 2 / (((D₁ / 2 : ℕ) : ℝ) * (F₀ : ℝ)) +
                  8 * ((R₂ - R₁ : ℕ) : ℝ)))) +
          6 * ((R₂ - R₁ : ℕ) : ℝ) * (1 + Real.log ((3 * D₁ * B : ℕ) : ℝ)) ^ 2) := by
  intro Ip L_Q c₀
  obtain ⟨c₀_val, hc0_lo, hc0_hi, hc0_eq⟩ := SwitchSqrt.bumpHat_zero_real
  have hc0_re : c₀ = c₀_val := by dsimp [c₀]; rw [hc0_eq]; simp
  have hc0_pos : 0 ≤ c₀ := by linarith
  have hc0_le2 : c₀ ≤ 2 := by linarith
  have hap_nn : ∀ m, 0 ≤ apVar Ip m := fun m =>
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  set D₀_lo := D₁ / 2
  have hD0_lo_pos : 2 ≤ D₀_lo := by dsimp [D₀_lo]; omega
  set M_hi := 3 * D₁ * B
  have hMhi_pos : 1 ≤ M_hi := by dsimp [M_hi]; nlinarith
  -- Step 1: reduce to M_β^2 * 2 * L_Q * (1 + log B)^2 * M_τ1 * sum_{m in Icc D0_lo M_hi} (1/m) * apVar Ip m
  have hstep1 :
      (∑ d₁ ∈ D₁_supp, SwitchSqrt.bumpFun ((d₁ : ℝ) / (D₁ : ℝ)) *
        ∑ d₂ ∈ S₂.filter (Nat.Coprime d₁), ∑ d₃ ∈ S₂.filter (Nat.Coprime d₁),
          β d₂ * β d₃ *
            (((L_Q : ℝ) /
              ((d₁ * (Nat.gcd d₂ d₃ * (d₂ / Nat.gcd d₂ d₃) * (d₃ / Nat.gcd d₂ d₃)) : ℕ) : ℝ)) *
              c₀ * apVar Ip (d₁ * Nat.gcd d₂ d₃))) ≤
      2 * M_β ^ 2 * (L_Q : ℝ) * (1 + Real.log (B : ℝ)) ^ 2 *
        (M_τ1 * ∑ m ∈ Finset.Icc D₀_lo M_hi, (1 / (m : ℝ)) * apVar Ip m) := by
    have hD_active : ∀ d₁ ∈ D₁_supp, d₁ < D₀_lo →
        SwitchSqrt.bumpFun ((d₁ : ℝ) / (D₁ : ℝ)) = 0 := by
      intro d₁ _ hlt
      apply SwitchSqrt.bumpFun_eq_zero_of_le
      have hD1_pos : (0 : ℝ) < (D₁ : ℝ) := by exact_mod_cast (show 0 < D₁ by omega)
      rw [div_le_iff₀ hD1_pos]
      have h2d : 2 * d₁ ≤ D₁ := by dsimp [D₀_lo] at hlt; omega
      have h2dR : (2 : ℝ) * (d₁ : ℝ) ≤ (D₁ : ℝ) := by exact_mod_cast h2d
      linarith
    have hper_d1 : ∀ d₁ ∈ Finset.Icc D₀_lo (3 * D₁),
        SwitchSqrt.bumpFun ((d₁ : ℝ) / (D₁ : ℝ)) *
          ∑ d₂ ∈ S₂.filter (Nat.Coprime d₁), ∑ d₃ ∈ S₂.filter (Nat.Coprime d₁),
            β d₂ * β d₃ *
              (((L_Q : ℝ) /
                ((d₁ * (Nat.gcd d₂ d₃ * (d₂ / Nat.gcd d₂ d₃) * (d₃ / Nat.gcd d₂ d₃)) : ℕ) : ℝ)) *
                c₀ * apVar Ip (d₁ * Nat.gcd d₂ d₃)) ≤
        2 * M_β ^ 2 * (L_Q : ℝ) * (1 + Real.log (B : ℝ)) ^ 2 *
          ∑ g ∈ Finset.Icc 1 B, (1 / ((d₁ * g : ℕ) : ℝ)) * apVar Ip (d₁ * g) := by
      intro d₁ hd₁
      have hd1_pos : 1 ≤ d₁ := by have := (Finset.mem_Icc.mp hd₁).1; omega
      have hbump_le1 := SwitchSqrt.bumpFun_le_one ((d₁ : ℝ) / (D₁ : ℝ))
      have hbump_nn := SwitchSqrt.bumpFun_nonneg ((d₁ : ℝ) / (D₁ : ℝ))
      have hinner_d23 :
          (∑ d₂ ∈ S₂.filter (Nat.Coprime d₁), ∑ d₃ ∈ S₂.filter (Nat.Coprime d₁),
            β d₂ * β d₃ *
              (((L_Q : ℝ) /
                ((d₁ * (Nat.gcd d₂ d₃ * (d₂ / Nat.gcd d₂ d₃) * (d₃ / Nat.gcd d₂ d₃)) : ℕ) : ℝ)) *
                c₀ * apVar Ip (d₁ * Nat.gcd d₂ d₃))) ≤
          2 * M_β ^ 2 * (L_Q : ℝ) *
            ∑ d₂ ∈ Finset.Icc 1 B, ∑ d₃ ∈ Finset.Icc 1 B,
              (1 / ((d₁ * Nat.gcd d₂ d₃ : ℕ) : ℝ)) *
                (1 / ((d₂ / Nat.gcd d₂ d₃ : ℕ) : ℝ)) *
                (1 / ((d₃ / Nat.gcd d₂ d₃ : ℕ) : ℝ)) *
                apVar Ip (d₁ * Nat.gcd d₂ d₃) := by
        calc (∑ d₂ ∈ S₂.filter (Nat.Coprime d₁), ∑ d₃ ∈ S₂.filter (Nat.Coprime d₁),
                β d₂ * β d₃ *
                  (((L_Q : ℝ) /
                    ((d₁ * (Nat.gcd d₂ d₃ * (d₂ / Nat.gcd d₂ d₃) * (d₃ / Nat.gcd d₂ d₃)) : ℕ) : ℝ)) *
                    c₀ * apVar Ip (d₁ * Nat.gcd d₂ d₃)))
            ≤ ∑ d₂ ∈ S₂.filter (Nat.Coprime d₁), ∑ d₃ ∈ S₂.filter (Nat.Coprime d₁),
                (2 * M_β ^ 2 * (L_Q : ℝ)) *
                  ((1 / ((d₁ * Nat.gcd d₂ d₃ : ℕ) : ℝ)) *
                    (1 / ((d₂ / Nat.gcd d₂ d₃ : ℕ) : ℝ)) *
                    (1 / ((d₃ / Nat.gcd d₂ d₃ : ℕ) : ℝ)) *
                    apVar Ip (d₁ * Nat.gcd d₂ d₃)) := by
              apply Finset.sum_le_sum; intro d₂ hd₂
              apply Finset.sum_le_sum; intro d₃ hd₃
              have hd2_S : d₂ ∈ S₂ := (Finset.mem_filter.mp hd₂).1
              have hd3_S : d₃ ∈ S₂ := (Finset.mem_filter.mp hd₃).1
              have hβ2 : β d₂ * β d₃ ≤ M_β ^ 2 := by
                calc β d₂ * β d₃ ≤ |β d₂ * β d₃| := le_abs_self _
                  _ = |β d₂| * |β d₃| := abs_mul _ _
                  _ ≤ M_β * M_β := mul_le_mul (hβ_bd d₂ hd2_S) (hβ_bd d₃ hd3_S) (abs_nonneg _) hMβ
                  _ = M_β ^ 2 := by ring
              have hden_eq :
                  ((d₁ * (Nat.gcd d₂ d₃ * (d₂ / Nat.gcd d₂ d₃) * (d₃ / Nat.gcd d₂ d₃)) : ℕ) : ℝ) =
                  ((d₁ * Nat.gcd d₂ d₃ : ℕ) : ℝ) *
                    ((d₂ / Nat.gcd d₂ d₃ : ℕ) : ℝ) *
                    ((d₃ / Nat.gcd d₂ d₃ : ℕ) : ℝ) := by push_cast; ring
              rw [hden_eq]
              have hfac_nn : 0 ≤ ((L_Q : ℝ) / (((d₁ * Nat.gcd d₂ d₃ : ℕ) : ℝ) *
                    ((d₂ / Nat.gcd d₂ d₃ : ℕ) : ℝ) * ((d₃ / Nat.gcd d₂ d₃ : ℕ) : ℝ))) *
                    c₀ * apVar Ip (d₁ * Nat.gcd d₂ d₃) := by
                have := hap_nn (d₁ * Nat.gcd d₂ d₃)
                positivity
              calc β d₂ * β d₃ *
                    (((L_Q : ℝ) / (((d₁ * Nat.gcd d₂ d₃ : ℕ) : ℝ) *
                      ((d₂ / Nat.gcd d₂ d₃ : ℕ) : ℝ) * ((d₃ / Nat.gcd d₂ d₃ : ℕ) : ℝ))) *
                      c₀ * apVar Ip (d₁ * Nat.gcd d₂ d₃))
                  ≤ M_β ^ 2 *
                    (((L_Q : ℝ) / (((d₁ * Nat.gcd d₂ d₃ : ℕ) : ℝ) *
                      ((d₂ / Nat.gcd d₂ d₃ : ℕ) : ℝ) * ((d₃ / Nat.gcd d₂ d₃ : ℕ) : ℝ))) *
                      2 * apVar Ip (d₁ * Nat.gcd d₂ d₃)) := by
                    have h1 := mul_le_mul_of_nonneg_right hβ2 hfac_nn
                    have h2 : c₀ * apVar Ip (d₁ * Nat.gcd d₂ d₃) ≤
                        2 * apVar Ip (d₁ * Nat.gcd d₂ d₃) :=
                      mul_le_mul_of_nonneg_right hc0_le2 (hap_nn _)
                    have h3 : ((L_Q : ℝ) / (((d₁ * Nat.gcd d₂ d₃ : ℕ) : ℝ) *
                          ((d₂ / Nat.gcd d₂ d₃ : ℕ) : ℝ) * ((d₃ / Nat.gcd d₂ d₃ : ℕ) : ℝ))) *
                          (c₀ * apVar Ip (d₁ * Nat.gcd d₂ d₃)) ≤
                        ((L_Q : ℝ) / (((d₁ * Nat.gcd d₂ d₃ : ℕ) : ℝ) *
                          ((d₂ / Nat.gcd d₂ d₃ : ℕ) : ℝ) * ((d₃ / Nat.gcd d₂ d₃ : ℕ) : ℝ))) *
                          (2 * apVar Ip (d₁ * Nat.gcd d₂ d₃)) :=
                      mul_le_mul_of_nonneg_left h2 (by positivity)
                    refine h1.trans ?_
                    calc M_β ^ 2 *
                          (((L_Q : ℝ) / (((d₁ * Nat.gcd d₂ d₃ : ℕ) : ℝ) *
                            ((d₂ / Nat.gcd d₂ d₃ : ℕ) : ℝ) * ((d₃ / Nat.gcd d₂ d₃ : ℕ) : ℝ))) *
                            c₀ * apVar Ip (d₁ * Nat.gcd d₂ d₃))
                        = M_β ^ 2 *
                          (((L_Q : ℝ) / (((d₁ * Nat.gcd d₂ d₃ : ℕ) : ℝ) *
                            ((d₂ / Nat.gcd d₂ d₃ : ℕ) : ℝ) * ((d₃ / Nat.gcd d₂ d₃ : ℕ) : ℝ))) *
                            (c₀ * apVar Ip (d₁ * Nat.gcd d₂ d₃))) := by ring
                      _ ≤ M_β ^ 2 *
                          (((L_Q : ℝ) / (((d₁ * Nat.gcd d₂ d₃ : ℕ) : ℝ) *
                            ((d₂ / Nat.gcd d₂ d₃ : ℕ) : ℝ) * ((d₃ / Nat.gcd d₂ d₃ : ℕ) : ℝ))) *
                            (2 * apVar Ip (d₁ * Nat.gcd d₂ d₃))) :=
                          mul_le_mul_of_nonneg_left h3 (sq_nonneg M_β)
                      _ = _ := by ring
                _ = (2 * M_β ^ 2 * (L_Q : ℝ)) *
                    ((1 / ((d₁ * Nat.gcd d₂ d₃ : ℕ) : ℝ)) *
                      (1 / ((d₂ / Nat.gcd d₂ d₃ : ℕ) : ℝ)) *
                      (1 / ((d₃ / Nat.gcd d₂ d₃ : ℕ) : ℝ)) *
                      apVar Ip (d₁ * Nat.gcd d₂ d₃)) := by ring
          _ ≤ (2 * M_β ^ 2 * (L_Q : ℝ)) *
                ∑ d₂ ∈ Finset.Icc 1 B, ∑ d₃ ∈ Finset.Icc 1 B,
                  (1 / ((d₁ * Nat.gcd d₂ d₃ : ℕ) : ℝ)) *
                    (1 / ((d₂ / Nat.gcd d₂ d₃ : ℕ) : ℝ)) *
                    (1 / ((d₃ / Nat.gcd d₂ d₃ : ℕ) : ℝ)) *
                    apVar Ip (d₁ * Nat.gcd d₂ d₃) := by
              simp_rw [← Finset.mul_sum]
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              have hsub2 : S₂.filter (Nat.Coprime d₁) ⊆ Finset.Icc 1 B :=
                (Finset.filter_subset _ _).trans hS₂_sub
              refine (Finset.sum_le_sum_of_subset_of_nonneg hsub2 (fun a _ _ =>
                Finset.sum_nonneg fun b _ => by have := hap_nn (d₁ * Nat.gcd a b); positivity)).trans ?_
              apply Finset.sum_le_sum; intro d₂ _
              exact Finset.sum_le_sum_of_subset_of_nonneg hsub2 (fun d₃ _ _ => by
                have := hap_nn (d₁ * Nat.gcd d₂ d₃); positivity)
      -- Inject (d₂, d₃) ∈ Icc 1 B ×ˢ Icc 1 B into (g, u, v) ∈ Icc 1 B ×ˢ Icc 1 B ×ˢ Icc 1 B:
      have hgcd_map :
          (∑ d₂ ∈ Finset.Icc 1 B, ∑ d₃ ∈ Finset.Icc 1 B,
            (1 / ((d₁ * Nat.gcd d₂ d₃ : ℕ) : ℝ)) *
              (1 / ((d₂ / Nat.gcd d₂ d₃ : ℕ) : ℝ)) *
              (1 / ((d₃ / Nat.gcd d₂ d₃ : ℕ) : ℝ)) *
              apVar Ip (d₁ * Nat.gcd d₂ d₃)) ≤
          (1 + Real.log (B : ℝ)) ^ 2 *
            ∑ g ∈ Finset.Icc 1 B, (1 / ((d₁ * g : ℕ) : ℝ)) * apVar Ip (d₁ * g) := by
        rw [← Finset.sum_product']
        let T3 := Finset.Icc 1 B ×ˢ (Finset.Icc 1 B ×ˢ Finset.Icc 1 B)
        let e_fn (p : ℕ × ℕ) : ℕ × (ℕ × ℕ) :=
          (Nat.gcd p.1 p.2, (p.1 / Nat.gcd p.1 p.2, p.2 / Nat.gcd p.1 p.2))
        let w_fn (t : ℕ × (ℕ × ℕ)) : ℝ :=
          (1 / ((d₁ * t.1 : ℕ) : ℝ)) * (1 / (t.2.1 : ℝ)) * (1 / (t.2.2 : ℝ)) *
            apVar Ip (d₁ * t.1)
        have hmaps : ∀ p ∈ Finset.Icc 1 B ×ˢ Finset.Icc 1 B, e_fn p ∈ T3 := by
          intro p hp
          have hp1 := Finset.mem_Icc.mp (Finset.mem_product.mp hp).1
          have hp2 := Finset.mem_Icc.mp (Finset.mem_product.mp hp).2
          have hg1 : 1 ≤ Nat.gcd p.1 p.2 := Nat.gcd_pos_of_pos_left p.2 hp1.1
          have hgB : Nat.gcd p.1 p.2 ≤ B := (Nat.le_of_dvd hp1.1 (Nat.gcd_dvd_left _ _)).trans hp1.2
          have hu1 : 1 ≤ p.1 / Nat.gcd p.1 p.2 :=
            Nat.div_pos (Nat.le_of_dvd hp1.1 (Nat.gcd_dvd_left _ _)) hg1
          have hv1 : 1 ≤ p.2 / Nat.gcd p.1 p.2 :=
            Nat.div_pos (Nat.le_of_dvd hp2.1 (Nat.gcd_dvd_right _ _)) hg1
          exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hg1, hgB⟩,
            Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hu1, (Nat.div_le_self _ _).trans hp1.2⟩,
              Finset.mem_Icc.mpr ⟨hv1, (Nat.div_le_self _ _).trans hp2.2⟩⟩⟩
        have hinj : Set.InjOn e_fn ((Finset.Icc 1 B ×ˢ Finset.Icc 1 B : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
          intro p₁ _ p₂ _ heq
          have hg_eq : Nat.gcd p₁.1 p₁.2 = Nat.gcd p₂.1 p₂.2 := congrArg Prod.fst heq
          have hu_eq : p₁.1 / Nat.gcd p₁.1 p₁.2 = p₂.1 / Nat.gcd p₂.1 p₂.2 :=
            congrArg (Prod.fst ∘ Prod.snd) heq
          have hv_eq : p₁.2 / Nat.gcd p₁.1 p₁.2 = p₂.2 / Nat.gcd p₂.1 p₂.2 :=
            congrArg (Prod.snd ∘ Prod.snd) heq
          ext
          · calc p₁.1 = Nat.gcd p₁.1 p₁.2 * (p₁.1 / Nat.gcd p₁.1 p₁.2) :=
                  (Nat.mul_div_cancel' (Nat.gcd_dvd_left p₁.1 p₁.2)).symm
              _ = Nat.gcd p₂.1 p₂.2 * (p₂.1 / Nat.gcd p₂.1 p₂.2) := congrArg₂ (· * ·) hg_eq hu_eq
              _ = p₂.1 := Nat.mul_div_cancel' (Nat.gcd_dvd_left p₂.1 p₂.2)
          · calc p₁.2 = Nat.gcd p₁.1 p₁.2 * (p₁.2 / Nat.gcd p₁.1 p₁.2) :=
                  (Nat.mul_div_cancel' (Nat.gcd_dvd_right p₁.1 p₁.2)).symm
              _ = Nat.gcd p₂.1 p₂.2 * (p₂.2 / Nat.gcd p₂.1 p₂.2) := congrArg₂ (· * ·) hg_eq hv_eq
              _ = p₂.2 := Nat.mul_div_cancel' (Nat.gcd_dvd_right p₂.1 p₂.2)
        have himg_le :
            (∑ p ∈ Finset.Icc 1 B ×ˢ Finset.Icc 1 B, w_fn (e_fn p)) ≤ ∑ t ∈ T3, w_fn t := by
          rw [← Finset.sum_image hinj]
          exact Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.image_subset_iff.mpr hmaps)
            (fun t _ _ => by dsimp [w_fn]; have := hap_nn (d₁ * t.1); positivity)
        have hT3_eq : ∑ t ∈ T3, w_fn t =
            (∑ u ∈ Finset.Icc 1 B, (1 : ℝ) / (u : ℝ)) ^ 2 *
              ∑ g ∈ Finset.Icc 1 B, (1 / ((d₁ * g : ℕ) : ℝ)) * apVar Ip (d₁ * g) := by
          dsimp [T3, w_fn]
          rw [Finset.sum_product]
          simp_rw [Finset.sum_product]
          have h1 : ∀ g ∈ Finset.Icc 1 B,
              (∑ u ∈ Finset.Icc 1 B, ∑ v ∈ Finset.Icc 1 B,
                (1 / ((d₁ * g : ℕ) : ℝ)) * (1 / (u : ℝ)) * (1 / (v : ℝ)) * apVar Ip (d₁ * g)) =
              ((∑ u ∈ Finset.Icc 1 B, (1 : ℝ) / (u : ℝ)) ^ 2) *
                ((1 / ((d₁ * g : ℕ) : ℝ)) * apVar Ip (d₁ * g)) := by
            intro g _
            rw [sq, Finset.sum_mul]
            simp_rw [Finset.mul_sum, Finset.sum_mul]
            apply Finset.sum_congr rfl; intro u _
            apply Finset.sum_congr rfl; intro v _; ring
          rw [Finset.sum_congr rfl h1, ← Finset.mul_sum]
        have hharm := ExceptionalModuli.sum_inv_nat_le_one_add_log B hB
        have hharm_sq : (∑ u ∈ Finset.Icc 1 B, (1 : ℝ) / (u : ℝ)) ^ 2 ≤
            (1 + Real.log (B : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) hharm 2
        refine himg_le.trans (hT3_eq.le.trans ?_)
        exact mul_le_mul_of_nonneg_right hharm_sq
          (Finset.sum_nonneg fun g _ => by have := hap_nn (d₁ * g); positivity)
      calc SwitchSqrt.bumpFun ((d₁ : ℝ) / (D₁ : ℝ)) *
            ∑ d₂ ∈ S₂.filter (Nat.Coprime d₁), ∑ d₃ ∈ S₂.filter (Nat.Coprime d₁),
              β d₂ * β d₃ *
                (((L_Q : ℝ) /
                  ((d₁ * (Nat.gcd d₂ d₃ * (d₂ / Nat.gcd d₂ d₃) * (d₃ / Nat.gcd d₂ d₃)) : ℕ) : ℝ)) *
                  c₀ * apVar Ip (d₁ * Nat.gcd d₂ d₃))
          ≤ 1 * ((2 * M_β ^ 2 * (L_Q : ℝ)) *
              ((1 + Real.log (B : ℝ)) ^ 2 *
                ∑ g ∈ Finset.Icc 1 B, (1 / ((d₁ * g : ℕ) : ℝ)) * apVar Ip (d₁ * g))) := by
            have h2 := hinner_d23.trans
              (mul_le_mul_of_nonneg_left hgcd_map (by positivity))
            have hnn_rhs : 0 ≤ (2 * M_β ^ 2 * (L_Q : ℝ)) *
                ((1 + Real.log (B : ℝ)) ^ 2 *
                  ∑ g ∈ Finset.Icc 1 B, (1 / ((d₁ * g : ℕ) : ℝ)) * apVar Ip (d₁ * g)) := by
              have : 0 ≤ ∑ g ∈ Finset.Icc 1 B, (1 / ((d₁ * g : ℕ) : ℝ)) * apVar Ip (d₁ * g) :=
                Finset.sum_nonneg fun g _ => by have := hap_nn (d₁ * g); positivity
              positivity
            by_cases hneg : ∑ d₂ ∈ S₂.filter (Nat.Coprime d₁), ∑ d₃ ∈ S₂.filter (Nat.Coprime d₁),
                β d₂ * β d₃ *
                  (((L_Q : ℝ) /
                    ((d₁ * (Nat.gcd d₂ d₃ * (d₂ / Nat.gcd d₂ d₃) * (d₃ / Nat.gcd d₂ d₃)) : ℕ) : ℝ)) *
                    c₀ * apVar Ip (d₁ * Nat.gcd d₂ d₃)) ≤ 0
            · exact (mul_nonpos_of_nonneg_of_nonpos hbump_nn hneg).trans (by linarith)
            · push Not at hneg
              exact mul_le_mul hbump_le1 h2 hneg.le zero_le_one
        _ = 2 * M_β ^ 2 * (L_Q : ℝ) * (1 + Real.log (B : ℝ)) ^ 2 *
              ∑ g ∈ Finset.Icc 1 B, (1 / ((d₁ * g : ℕ) : ℝ)) * apVar Ip (d₁ * g) := by ring
    -- Drop d₁ < D₀_lo (where bumpFun = 0) and group m = d₁ * g:
    have hsum_D :
        (∑ d₁ ∈ D₁_supp, SwitchSqrt.bumpFun ((d₁ : ℝ) / (D₁ : ℝ)) *
          ∑ d₂ ∈ S₂.filter (Nat.Coprime d₁), ∑ d₃ ∈ S₂.filter (Nat.Coprime d₁),
            β d₂ * β d₃ *
              (((L_Q : ℝ) /
                ((d₁ * (Nat.gcd d₂ d₃ * (d₂ / Nat.gcd d₂ d₃) * (d₃ / Nat.gcd d₂ d₃)) : ℕ) : ℝ)) *
                c₀ * apVar Ip (d₁ * Nat.gcd d₂ d₃))) ≤
        2 * M_β ^ 2 * (L_Q : ℝ) * (1 + Real.log (B : ℝ)) ^ 2 *
          ∑ d₁ ∈ Finset.Icc D₀_lo (3 * D₁), ∑ g ∈ Finset.Icc 1 B,
            (1 / ((d₁ * g : ℕ) : ℝ)) * apVar Ip (d₁ * g) := by
      have hfilter_eq :
          (∑ d₁ ∈ D₁_supp, SwitchSqrt.bumpFun ((d₁ : ℝ) / (D₁ : ℝ)) *
            ∑ d₂ ∈ S₂.filter (Nat.Coprime d₁), ∑ d₃ ∈ S₂.filter (Nat.Coprime d₁),
              β d₂ * β d₃ *
                (((L_Q : ℝ) /
                  ((d₁ * (Nat.gcd d₂ d₃ * (d₂ / Nat.gcd d₂ d₃) * (d₃ / Nat.gcd d₂ d₃)) : ℕ) : ℝ)) *
                  c₀ * apVar Ip (d₁ * Nat.gcd d₂ d₃))) =
          ∑ d₁ ∈ D₁_supp.filter (fun d₁ => D₀_lo ≤ d₁),
            SwitchSqrt.bumpFun ((d₁ : ℝ) / (D₁ : ℝ)) *
              ∑ d₂ ∈ S₂.filter (Nat.Coprime d₁), ∑ d₃ ∈ S₂.filter (Nat.Coprime d₁),
                β d₂ * β d₃ *
                  (((L_Q : ℝ) /
                    ((d₁ * (Nat.gcd d₂ d₃ * (d₂ / Nat.gcd d₂ d₃) * (d₃ / Nat.gcd d₂ d₃)) : ℕ) : ℝ)) *
                    c₀ * apVar Ip (d₁ * Nat.gcd d₂ d₃)) := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl; intro d₁ hd₁
        by_cases hge : D₀_lo ≤ d₁
        · simp [hge]
        · simp [hge, hD_active d₁ hd₁ (not_le.mp hge)]
      rw [hfilter_eq]
      have hsub_D : D₁_supp.filter (fun d₁ => D₀_lo ≤ d₁) ⊆ Finset.Icc D₀_lo (3 * D₁) := by
        intro d₁ hd₁
        have h1 := Finset.mem_filter.mp hd₁
        exact Finset.mem_Icc.mpr ⟨h1.2, (Finset.mem_Icc.mp (hD₁_sub h1.1)).2⟩
      calc (∑ d₁ ∈ D₁_supp.filter (fun d₁ => D₀_lo ≤ d₁),
              SwitchSqrt.bumpFun ((d₁ : ℝ) / (D₁ : ℝ)) *
                ∑ d₂ ∈ S₂.filter (Nat.Coprime d₁), ∑ d₃ ∈ S₂.filter (Nat.Coprime d₁),
                  β d₂ * β d₃ *
                    (((L_Q : ℝ) /
                      ((d₁ * (Nat.gcd d₂ d₃ * (d₂ / Nat.gcd d₂ d₃) * (d₃ / Nat.gcd d₂ d₃)) : ℕ) : ℝ)) *
                      c₀ * apVar Ip (d₁ * Nat.gcd d₂ d₃)))
          ≤ ∑ d₁ ∈ D₁_supp.filter (fun d₁ => D₀_lo ≤ d₁),
              (2 * M_β ^ 2 * (L_Q : ℝ) * (1 + Real.log (B : ℝ)) ^ 2 *
                ∑ g ∈ Finset.Icc 1 B, (1 / ((d₁ * g : ℕ) : ℝ)) * apVar Ip (d₁ * g)) :=
            Finset.sum_le_sum (fun d₁ hd₁ => hper_d1 d₁ (hsub_D hd₁))
        _ ≤ ∑ d₁ ∈ Finset.Icc D₀_lo (3 * D₁),
              (2 * M_β ^ 2 * (L_Q : ℝ) * (1 + Real.log (B : ℝ)) ^ 2 *
                ∑ g ∈ Finset.Icc 1 B, (1 / ((d₁ * g : ℕ) : ℝ)) * apVar Ip (d₁ * g)) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_D (fun d₁ _ _ =>
              mul_nonneg (by positivity)
                (Finset.sum_nonneg fun g _ => by have := hap_nn (d₁ * g); positivity))
        _ = 2 * M_β ^ 2 * (L_Q : ℝ) * (1 + Real.log (B : ℝ)) ^ 2 *
              ∑ d₁ ∈ Finset.Icc D₀_lo (3 * D₁), ∑ g ∈ Finset.Icc 1 B,
                (1 / ((d₁ * g : ℕ) : ℝ)) * apVar Ip (d₁ * g) := by
            rw [← Finset.mul_sum]
    -- Regroup m = d₁ * g ∈ Icc D₀_lo M_hi:
    have hregroup_m :
        (∑ d₁ ∈ Finset.Icc D₀_lo (3 * D₁), ∑ g ∈ Finset.Icc 1 B,
          (1 / ((d₁ * g : ℕ) : ℝ)) * apVar Ip (d₁ * g)) ≤
        M_τ1 * ∑ m ∈ Finset.Icc D₀_lo M_hi, (1 / (m : ℝ)) * apVar Ip m := by
      rw [← Finset.sum_product']
      have hmaps_m : ∀ p ∈ Finset.Icc D₀_lo (3 * D₁) ×ˢ Finset.Icc 1 B,
          p.1 * p.2 ∈ Finset.Icc D₀_lo M_hi := by
        intro p hp
        have hp1 := Finset.mem_Icc.mp (Finset.mem_product.mp hp).1
        have hp2 := Finset.mem_Icc.mp (Finset.mem_product.mp hp).2
        exact Finset.mem_Icc.mpr ⟨by nlinarith, by dsimp [M_hi]; nlinarith⟩
      rw [← Finset.sum_fiberwise_of_maps_to hmaps_m, Finset.mul_sum]
      apply Finset.sum_le_sum; intro m hm
      have hm_Icc : m ∈ Finset.Icc 1 (3 * D₁ * B) :=
        Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hm).1; omega, (Finset.mem_Icc.mp hm).2⟩
      have hcongr_fib : ∀ p ∈ (Finset.Icc D₀_lo (3 * D₁) ×ˢ Finset.Icc 1 B).filter
            (fun p => p.1 * p.2 = m),
          (1 / ((p.1 * p.2 : ℕ) : ℝ)) * apVar Ip (p.1 * p.2) =
          (1 / (m : ℝ)) * apVar Ip m := by
        intro p hp; rw [(Finset.mem_filter.mp hp).2]
      rw [Finset.sum_congr rfl hcongr_fib, Finset.sum_const, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (mul_nonneg (by positivity) (hap_nn m))
      have hcard_div : ((Finset.Icc D₀_lo (3 * D₁) ×ˢ Finset.Icc 1 B).filter
            (fun p => p.1 * p.2 = m)).card ≤ m.divisors.card := by
        refine Finset.card_le_card_of_injOn Prod.fst ?_ ?_
        · intro p hp
          have hpm := (Finset.mem_filter.mp hp).2
          exact Nat.mem_divisors.mpr ⟨⟨p.2, hpm.symm⟩, by have := (Finset.mem_Icc.mp hm).1; omega⟩
        · intro p₁ hp₁ p₂ hp₂ hf_eq
          have hm1 := (Finset.mem_filter.mp hp₁).2
          have hm2 := (Finset.mem_filter.mp hp₂).2
          have hp1_pos : 0 < p₁.1 := by
            have := (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp₁).1).1).1; omega
          ext
          · exact hf_eq
          · apply Nat.eq_of_mul_eq_mul_left hp1_pos
            rw [hm1, hf_eq, hm2]
      exact (by exact_mod_cast hcard_div : (_ : ℝ) ≤ (m.divisors.card : ℝ)).trans (hτ1_bd m hm_Icc)
    exact hsum_D.trans (mul_le_mul_of_nonneg_left hregroup_m (by positivity))
  -- Step 2: bound sum_{m in Icc D0_lo M_hi} (1/m) * apVar Ip m by splitting 2*m < R1 vs 2*m >= R1:
  have hstep2 :
      (∑ m ∈ Finset.Icc D₀_lo M_hi, (1 / (m : ℝ)) * apVar Ip m) ≤
      ((Nat.log 2 M_hi + 1 : ℕ) : ℝ) *
        ((2 * Real.log ((2 * M_hi : ℕ) : ℝ) + 1) ^ 2 *
          (Real.log ((2 * M_hi : ℕ) : ℝ) + 1) *
          (((F₀ : ℝ) / (D₀_lo : ℝ)) * Msw ^ 2 +
            ((Nat.log 2 (2 * M_hi) + 1 : ℕ) : ℝ) *
              (4 * ((R₂ - R₁ : ℕ) : ℝ) ^ 2 / ((D₀_lo : ℝ) * (F₀ : ℝ)) +
                8 * ((R₂ - R₁ : ℕ) : ℝ)))) +
      6 * ((R₂ - R₁ : ℕ) : ℝ) * (1 + Real.log (M_hi : ℝ)) ^ 2 := by
    let S_lo := (Finset.Icc D₀_lo M_hi).filter (fun m => 2 * m < R₁)
    let S_hi := (Finset.Icc D₀_lo M_hi).filter (fun m => ¬ 2 * m < R₁)
    have hsplit_lh :
        (∑ m ∈ Finset.Icc D₀_lo M_hi, (1 / (m : ℝ)) * apVar Ip m) =
        (∑ m ∈ S_lo, (1 / (m : ℝ)) * apVar Ip m) +
        (∑ m ∈ S_hi, (1 / (m : ℝ)) * apVar Ip m) :=
      (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    -- Bound S_lo by dyadic blocks D_j = 2^j * D0_lo with 2 * D_j < R1 and D_j <= M_hi:
    have hlo_bd :
        (∑ m ∈ S_lo, (1 / (m : ℝ)) * apVar Ip m) ≤
        ((Nat.log 2 M_hi + 1 : ℕ) : ℝ) *
          ((2 * Real.log ((2 * M_hi : ℕ) : ℝ) + 1) ^ 2 *
            (Real.log ((2 * M_hi : ℕ) : ℝ) + 1) *
            (((F₀ : ℝ) / (D₀_lo : ℝ)) * Msw ^ 2 +
              ((Nat.log 2 (2 * M_hi) + 1 : ℕ) : ℝ) *
                (4 * ((R₂ - R₁ : ℕ) : ℝ) ^ 2 / ((D₀_lo : ℝ) * (F₀ : ℝ)) +
                  8 * ((R₂ - R₁ : ℕ) : ℝ)))) := by
      let J_idx := (Finset.range (Nat.log 2 M_hi + 1)).filter
        (fun j => 2 ^ j * D₀_lo ≤ M_hi ∧ 2 * (2 ^ j * D₀_lo) < R₁)
      have hcov_lo : S_lo ⊆ J_idx.biUnion (fun j => Finset.Icc (2 ^ j * D₀_lo) (2 * (2 ^ j * D₀_lo))) := by
        intro m hm
        have hm1 := Finset.mem_filter.mp hm
        have hmI := Finset.mem_Icc.mp hm1.1
        let j := Nat.log 2 (m / D₀_lo)
        have hq_pos : 1 ≤ m / D₀_lo := Nat.div_pos hmI.1 (by omega)
        have hj_le : j ≤ Nat.log 2 M_hi :=
          Nat.log_mono_right ((Nat.div_le_self m D₀_lo).trans hmI.2)
        have h2j_le : 2 ^ j ≤ m / D₀_lo := Nat.pow_log_le_self 2 (by omega)
        have h2j_gt : m / D₀_lo < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
        have hlo_m : 2 ^ j * D₀_lo ≤ m :=
          (Nat.mul_le_mul_right D₀_lo h2j_le).trans (Nat.div_mul_le_self m D₀_lo)
        have hhi_m : m ≤ 2 * (2 ^ j * D₀_lo) := by
          have h1 : m / D₀_lo + 1 ≤ 2 ^ (j + 1) := by omega
          have h2 : m < (m / D₀_lo + 1) * D₀_lo := by
            have := Nat.div_add_mod m D₀_lo
            have := Nat.mod_lt m (by omega : 0 < D₀_lo)
            rw [add_mul, one_mul, mul_comm D₀_lo] at *; omega
          have h3 : (m / D₀_lo + 1) * D₀_lo ≤ 2 ^ (j + 1) * D₀_lo := Nat.mul_le_mul_right D₀_lo h1
          have h4 : 2 ^ (j + 1) * D₀_lo = 2 * (2 ^ j * D₀_lo) := by ring
          omega
        refine Finset.mem_biUnion.mpr ⟨j,
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hlo_m.trans hmI.2, by omega⟩,
          Finset.mem_Icc.mpr ⟨hlo_m, hhi_m⟩⟩
      have hper_j : ∀ j ∈ J_idx,
          (∑ m ∈ Finset.Icc (2 ^ j * D₀_lo) (2 * (2 ^ j * D₀_lo)),
            (1 / (m : ℝ)) * apVar Ip m) ≤
          (2 * Real.log ((2 * M_hi : ℕ) : ℝ) + 1) ^ 2 *
            (Real.log ((2 * M_hi : ℕ) : ℝ) + 1) *
            (((F₀ : ℝ) / (D₀_lo : ℝ)) * Msw ^ 2 +
              ((Nat.log 2 (2 * M_hi) + 1 : ℕ) : ℝ) *
                (4 * ((R₂ - R₁ : ℕ) : ℝ) ^ 2 / ((D₀_lo : ℝ) * (F₀ : ℝ)) +
                  8 * ((R₂ - R₁ : ℕ) : ℝ))) := by
        intro j hj
        set D_blk := 2 ^ j * D₀_lo
        have hj_p := (Finset.mem_filter.mp hj).2
        have hD_ge : D₀_lo ≤ D_blk := Nat.le_mul_of_pos_left D₀_lo Nat.one_le_two_pow
        have hFD_blk : F₀ ≤ 2 * D_blk := by dsimp [D₀_lo] at hD_ge; omega
        have hbdh := SwitchSqrt.barban_davenport_halberstam_prime
          D_blk F₀ R₁ R₂ Msw hF₀ hFD_blk (by omega) hR hj_p.2 hMsw0 hsw
        have hlog_mono : Real.log ((2 * D_blk : ℕ) : ℝ) ≤ Real.log ((2 * M_hi : ℕ) : ℝ) :=
          Real.log_le_log (by positivity) (by exact_mod_cast Nat.mul_le_mul_left 2 hj_p.1)
        have hlog2_mono : ((Nat.log 2 (2 * D_blk) + 1 : ℕ) : ℝ) ≤
            ((Nat.log 2 (2 * M_hi) + 1 : ℕ) : ℝ) := by
          exact_mod_cast Nat.add_le_add_right (Nat.log_mono_right (Nat.mul_le_mul_left 2 hj_p.1)) 1
        have hD_pos : (0 : ℝ) < (D₀_lo : ℝ) := by exact_mod_cast (show 0 < D₀_lo by omega)
        have hF_pos : (0 : ℝ) < (F₀ : ℝ) := by exact_mod_cast (show 0 < F₀ by omega)
        have hD_le_R : (D₀_lo : ℝ) ≤ (D_blk : ℝ) := by exact_mod_cast hD_ge
        have hdiv1 : ((F₀ : ℝ) / (D_blk : ℝ)) * Msw ^ 2 ≤ ((F₀ : ℝ) / (D₀_lo : ℝ)) * Msw ^ 2 :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by positivity) hD_pos hD_le_R) (sq_nonneg _)
        have hdiv2 : 4 * ((R₂ - R₁ : ℕ) : ℝ) ^ 2 / ((D_blk : ℝ) * (F₀ : ℝ)) ≤
            4 * ((R₂ - R₁ : ℕ) : ℝ) ^ 2 / ((D₀_lo : ℝ) * (F₀ : ℝ)) :=
          div_le_div_of_nonneg_left (by positivity) (mul_pos hD_pos hF_pos)
            (mul_le_mul_of_nonneg_right hD_le_R hF_pos.le)
        have hlog_nn1 : 0 ≤ Real.log ((2 * D_blk : ℕ) : ℝ) :=
          Real.log_nonneg (by exact_mod_cast (show 1 ≤ 2 * D_blk by omega))
        refine hbdh.trans ?_
        apply mul_le_mul
        · apply mul_le_mul
          · exact pow_le_pow_left₀ (by positivity) (by linarith) 2
          · linarith
          · positivity
          · positivity
        · apply add_le_add hdiv1
          exact mul_le_mul hlog2_mono (by linarith) (by positivity) (by positivity)
        · positivity
        · positivity
      -- Sum over J_idx:
      have hbi : (∑ m ∈ S_lo, (1 / (m : ℝ)) * apVar Ip m) ≤
          ∑ j ∈ J_idx, ∑ m ∈ Finset.Icc (2 ^ j * D₀_lo) (2 * (2 ^ j * D₀_lo)),
            (1 / (m : ℝ)) * apVar Ip m := by
        refine (Finset.sum_le_sum_of_subset_of_nonneg hcov_lo
          (fun m _ _ => mul_nonneg (by positivity) (hap_nn m))).trans ?_
        -- simple biUnion bound
        clear hcov_lo hper_j
        induction J_idx using Finset.induction with
        | empty => simp
        | insert j s hjs ih =>
          rw [Finset.biUnion_insert, Finset.sum_insert hjs]
          have hun : (∑ m ∈ Finset.Icc (2 ^ j * D₀_lo) (2 * (2 ^ j * D₀_lo)) ∪
                s.biUnion (fun k => Finset.Icc (2 ^ k * D₀_lo) (2 * (2 ^ k * D₀_lo))),
                (1 / (m : ℝ)) * apVar Ip m) +
              (∑ m ∈ Finset.Icc (2 ^ j * D₀_lo) (2 * (2 ^ j * D₀_lo)) ∩
                s.biUnion (fun k => Finset.Icc (2 ^ k * D₀_lo) (2 * (2 ^ k * D₀_lo))),
                (1 / (m : ℝ)) * apVar Ip m) =
              (∑ m ∈ Finset.Icc (2 ^ j * D₀_lo) (2 * (2 ^ j * D₀_lo)),
                (1 / (m : ℝ)) * apVar Ip m) +
              (∑ m ∈ s.biUnion (fun k => Finset.Icc (2 ^ k * D₀_lo) (2 * (2 ^ k * D₀_lo))),
                (1 / (m : ℝ)) * apVar Ip m) := Finset.sum_union_inter
          have hnn : 0 ≤ ∑ m ∈ Finset.Icc (2 ^ j * D₀_lo) (2 * (2 ^ j * D₀_lo)) ∩
              s.biUnion (fun k => Finset.Icc (2 ^ k * D₀_lo) (2 * (2 ^ k * D₀_lo))),
              (1 / (m : ℝ)) * apVar Ip m :=
            Finset.sum_nonneg fun m _ => mul_nonneg (by positivity) (hap_nn m)
          linarith
      refine hbi.trans ((Finset.sum_le_sum hper_j).trans ?_)
      rw [Finset.sum_const, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)
    -- Bound S_hi (2 * m >= R1 => R2 - R1 <= m):
    have hhi_bd :
        (∑ m ∈ S_hi, (1 / (m : ℝ)) * apVar Ip m) ≤
        6 * ((R₂ - R₁ : ℕ) : ℝ) * (1 + Real.log (M_hi : ℝ)) ^ 2 := by
      have hper_hi : ∀ m ∈ S_hi,
          (1 / (m : ℝ)) * apVar Ip m ≤
          (6 * ((R₂ - R₁ : ℕ) : ℝ) * (1 + Real.log (M_hi : ℝ))) * ((1 : ℝ) / (m : ℝ)) := by
        intro m hm
        have hm1 := Finset.mem_filter.mp hm
        have hmI := Finset.mem_Icc.mp hm1.1
        have hm_pos : 1 ≤ m := by omega
        have hLR_m : R₂ - R₁ ≤ m := by omega
        have hap := apVar_le_of_interval_le hm_pos hLR_m
        have hlog_m : Real.log (m : ℝ) ≤ Real.log (M_hi : ℝ) :=
          Real.log_le_log (by exact_mod_cast hm_pos) (by exact_mod_cast hmI.2)
        calc (1 / (m : ℝ)) * apVar Ip m
            ≤ (1 / (m : ℝ)) * (6 * ((R₂ - R₁ : ℕ) : ℝ) * (1 + Real.log (m : ℝ))) :=
              mul_le_mul_of_nonneg_left hap (by positivity)
          _ ≤ (1 / (m : ℝ)) * (6 * ((R₂ - R₁ : ℕ) : ℝ) * (1 + Real.log (M_hi : ℝ))) := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              apply mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ = (6 * ((R₂ - R₁ : ℕ) : ℝ) * (1 + Real.log (M_hi : ℝ))) * ((1 : ℝ) / (m : ℝ)) := by ring
      have hsub_hi : S_hi ⊆ Finset.Icc 1 M_hi :=
        (Finset.filter_subset _ _).trans (Finset.Icc_subset_Icc_left (by omega))
      calc (∑ m ∈ S_hi, (1 / (m : ℝ)) * apVar Ip m)
          ≤ ∑ m ∈ S_hi,
              (6 * ((R₂ - R₁ : ℕ) : ℝ) * (1 + Real.log (M_hi : ℝ))) * ((1 : ℝ) / (m : ℝ)) :=
            Finset.sum_le_sum hper_hi
        _ ≤ ∑ m ∈ Finset.Icc 1 M_hi,
              (6 * ((R₂ - R₁ : ℕ) : ℝ) * (1 + Real.log (M_hi : ℝ))) * ((1 : ℝ) / (m : ℝ)) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_hi (fun m _ _ => by
              have : 0 ≤ Real.log (M_hi : ℝ) := Real.log_nonneg (by exact_mod_cast hMhi_pos)
              positivity)
        _ = (6 * ((R₂ - R₁ : ℕ) : ℝ) * (1 + Real.log (M_hi : ℝ))) *
              ∑ m ∈ Finset.Icc 1 M_hi, (1 : ℝ) / (m : ℝ) := by rw [← Finset.mul_sum]
        _ ≤ (6 * ((R₂ - R₁ : ℕ) : ℝ) * (1 + Real.log (M_hi : ℝ))) *
              (1 + Real.log (M_hi : ℝ)) := by
            have : 0 ≤ Real.log (M_hi : ℝ) := Real.log_nonneg (by exact_mod_cast hMhi_pos)
            exact mul_le_mul_of_nonneg_left
              (ExceptionalModuli.sum_inv_nat_le_one_add_log M_hi hMhi_pos) (by positivity)
        _ = 6 * ((R₂ - R₁ : ℕ) : ℝ) * (1 + Real.log (M_hi : ℝ)) ^ 2 := by ring
    rw [hsplit_lh]
    exact add_le_add hlo_bd hhi_bd
  have h2M_eq : 2 * M_hi = 6 * D₁ * B := by dsimp [M_hi]; ring
  rw [h2M_eq] at hstep2
  have hcomb := hstep1.trans
    (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hstep2 hMτ1_nn) (by positivity))
  refine hcomb.trans ?_
  have hnn_rhs : 0 ≤ ((Nat.log 2 M_hi + 1 : ℕ) : ℝ) *
        ((2 * Real.log ((6 * D₁ * B : ℕ) : ℝ) + 1) ^ 2 *
          (Real.log ((6 * D₁ * B : ℕ) : ℝ) + 1) *
          (((F₀ : ℝ) / (D₀_lo : ℝ)) * Msw ^ 2 +
            ((Nat.log 2 (6 * D₁ * B) + 1 : ℕ) : ℝ) *
              (4 * ((R₂ - R₁ : ℕ) : ℝ) ^ 2 / ((D₀_lo : ℝ) * (F₀ : ℝ)) +
                8 * ((R₂ - R₁ : ℕ) : ℝ)))) +
      6 * ((R₂ - R₁ : ℕ) : ℝ) * (1 + Real.log (M_hi : ℝ)) ^ 2 := by
    have : 0 ≤ Real.log ((6 * D₁ * B : ℕ) : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (show 1 ≤ 6 * D₁ * B by nlinarith))
    have : 0 ≤ Real.log (M_hi : ℝ) := Real.log_nonneg (by exact_mod_cast hMhi_pos)
    positivity
  dsimp [M_hi, D₀_lo, L_Q] at hcomb hnn_rhs ⊢
  set RHS_inner := ((Nat.log 2 (3 * D₁ * B) + 1 : ℕ) : ℝ) *
        ((2 * Real.log ((6 * D₁ * B : ℕ) : ℝ) + 1) ^ 2 *
          (Real.log ((6 * D₁ * B : ℕ) : ℝ) + 1) *
          (((F₀ : ℝ) / ((D₁ / 2 : ℕ) : ℝ)) * Msw ^ 2 +
            ((Nat.log 2 (6 * D₁ * B) + 1 : ℕ) : ℝ) *
              (4 * ((R₂ - R₁ : ℕ) : ℝ) ^ 2 / (((D₁ / 2 : ℕ) : ℝ) * (F₀ : ℝ)) +
                8 * ((R₂ - R₁ : ℕ) : ℝ)))) +
      6 * ((R₂ - R₁ : ℕ) : ℝ) * (1 + Real.log ((3 * D₁ * B : ℕ) : ℝ)) ^ 2
  set FAC := M_β ^ 2 * M_τ1 * ((Q₂ - Q₁ : ℕ) : ℝ) * (1 + Real.log (B : ℝ)) ^ 2
  have hFAC_nn : 0 ≤ FAC := by
    dsimp [FAC]
    have : 0 ≤ Real.log (B : ℝ) := Real.log_nonneg (by exact_mod_cast hB)
    positivity
  have hFR : 0 ≤ FAC * RHS_inner := mul_nonneg hFAC_nn hnn_rhs
  linarith [show 2 * M_β ^ 2 * ((Q₂ - Q₁ : ℕ) : ℝ) * (1 + Real.log (B : ℝ)) ^ 2 * (M_τ1 * RHS_inner) =
      2 * (FAC * RHS_inner) by dsimp [FAC]; ring,
    show 4 * M_β ^ 2 * M_τ1 * ((Q₂ - Q₁ : ℕ) : ℝ) * (1 + Real.log (B : ℝ)) ^ 2 * RHS_inner =
      4 * (FAC * RHS_inner) by dsimp [FAC]; ring]

/-- `T_U` (`h ≠ 0`) bound via `norm_ramanujan_sum_le` and `sum_gcd_Icc_le`. -/
theorem two_factor_U_bound :
    ∃ C_U : ℝ, 0 < C_U ∧
    ∀ (R₁ R₂ Q₁ Q₂ D₁ B : ℕ) (S₂ D₁_supp : Finset ℕ) (Hfn : ℕ → ℕ)
      (β : ℕ → ℝ) (Q₀ M_β M_τ2 : ℝ) (X_scale : ℝ),
      1 ≤ D₁ → 1 ≤ B → Q₁ < Q₂ → 1 ≤ X_scale →
      0 ≤ M_β → (∀ d₂ ∈ S₂, |β d₂| ≤ M_β) →
      S₂ ⊆ Finset.Icc 1 B →
      D₁_supp ⊆ Finset.Icc 1 (3 * D₁) →
      0 ≤ M_τ2 →
      (∀ n ∈ Finset.Icc 1 (3 * D₁ * B ^ 2), ((n.divisors.card : ℝ) ^ 2) ≤ M_τ2) →
      (∀ m_L ∈ Finset.Icc 1 (B ^ 2),
        (Hfn m_L : ℝ) ≤ (3 * (D₁ : ℝ) * (m_L : ℝ) / ((Q₂ - Q₁ : ℕ) : ℝ)) * X_scale) →
      let Ip := (Finset.Ioc R₁ R₂).filter Nat.Prime
      let L_Q := Q₂ - Q₁
      ‖∑ d₁ ∈ D₁_supp, ((SwitchSqrt.bumpFun ((d₁ : ℝ) / (D₁ : ℝ)) : ℝ) : ℂ) *
        ∑ d₂ ∈ S₂.filter (Nat.Coprime d₁), ∑ d₃ ∈ S₂.filter (Nat.Coprime d₁),
          ((β d₂ * β d₃ : ℝ) : ℂ) *
          (let g := Nat.gcd d₂ d₃
           let m_L := g * (d₂ / g) * (d₃ / g)
           let L := d₁ * m_L
           let Hset := (Finset.Icc (-(Hfn m_L : ℤ)) (Hfn m_L : ℤ)).filter (fun h : ℤ => h ≠ 0)
           (((L_Q : ℝ) / (L : ℝ) : ℝ) : ℂ) *
             ((((Ip.card : ℝ) / ((d₁ * d₂).totient : ℝ)) *
               ((Ip.card : ℝ) / ((d₁ * d₃).totient : ℝ)) : ℝ) : ℂ) *
             ∑ h ∈ Hset,
               SwitchSqrt.bumpHat ((h : ℝ) * (L_Q : ℝ) / (L : ℝ)) *
                 SwitchSqrt.eC (-(h : ℝ) * Q₀ / (L : ℝ)) *
                 ∑ a ∈ (Finset.range L).filter (fun a => Nat.Coprime a L),
                   SwitchSqrt.eC (((h : ℝ) * (a : ℝ)) / (L : ℝ)))‖ ≤
        C_U * M_β ^ 2 * M_τ2 * X_scale *
          ((R₂ - R₁ : ℕ) : ℝ) ^ 2 * (B : ℝ) ^ 2 *
          (1 + Real.log ((3 * D₁ * B : ℕ) : ℝ)) ^ 2 / (D₁ : ℝ) := by
  obtain ⟨M_hat, hM_hat, _, hhat0, _, _⟩ := SwitchSqrt.bumpHat_deriv_bounds
  refine ⟨576 * M_hat, by positivity, ?_⟩
  intro R₁ R₂ Q₁ Q₂ D₁ B S₂ D₁_supp Hfn β Q₀ M_β M_τ2 X_scale
    hD₁ hB hQ hX hMβ hβ_bd hS₂_sub hD₁_sub hMτ2 hτ2_bd hH_bd Ip L_Q
  have hLQ_pos : (0 : ℝ) < (L_Q : ℝ) := by dsimp [L_Q]; exact_mod_cast (show 0 < Q₂ - Q₁ by omega)
  have hIp_le : (Ip.card : ℝ) ≤ ((R₂ - R₁ : ℕ) : ℝ) := by
    have h2 : Ip.card ≤ R₂ - R₁ := (Finset.card_filter_le _ _).trans (by simp [Nat.card_Ioc])
    exact_mod_cast h2
  -- Ramanujan sum equality with ZMod units:
  have hram : ∀ (L : ℕ) (hL : 1 ≤ L) (h : ℤ),
      ‖∑ a ∈ (Finset.range L).filter (fun a => Nat.Coprime a L),
          SwitchSqrt.eC (((h : ℝ) * (a : ℝ)) / (L : ℝ))‖ ≤
        ((L.divisors.card : ℝ) * (Nat.gcd h.natAbs L : ℝ)) := by
    intro L hL h
    let _ : NeZero L := ⟨by omega⟩
    have hbij : (∑ a ∈ (Finset.range L).filter (fun a => Nat.Coprime a L),
          SwitchSqrt.eC (((h : ℝ) * (a : ℝ)) / (L : ℝ))) =
        ∑ x : (ZMod L)ˣ, SwitchSqrt.eC (((h : ℝ) * ((x : ZMod L).val : ℝ)) / (L : ℝ)) := by
      symm
      refine Finset.sum_bij (fun (x : (ZMod L)ˣ) _ => (x : ZMod L).val) ?_ ?_ ?_ ?_
      · intro x _
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (ZMod.val_lt _), ?_⟩
        rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]
        exact x.isUnit
      · intro x₁ _ x₂ _ heq
        exact Units.ext (ZMod.val_injective L heq)
      · intro a ha
        have ha_lt : a < L := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
        have ha_u : IsUnit (a : ZMod L) := (ZMod.isUnit_iff_coprime a L).mpr (Finset.mem_filter.mp ha).2
        refine ⟨ha_u.unit, Finset.mem_univ _, ?_⟩
        rw [IsUnit.unit_spec, ZMod.val_natCast_of_lt ha_lt]
      · intros; rfl
    rw [hbij]
    exact SwitchSqrt.norm_ramanujan_sum_le L h
  -- Note bumpFun (d1 / D1) = 0 for d1 < D1 / 2 (or 2 * d1 <= D1):
  have hD_zero : ∀ d₁ : ℕ, 2 * d₁ ≤ D₁ → SwitchSqrt.bumpFun ((d₁ : ℝ) / (D₁ : ℝ)) = 0 := by
    intro d₁ hle
    apply SwitchSqrt.bumpFun_eq_zero_of_le
    have hD1_pos : (0 : ℝ) < (D₁ : ℝ) := by exact_mod_cast hD₁
    rw [div_le_iff₀ hD1_pos]
    have h2 : (2 : ℝ) * (d₁ : ℝ) ≤ (D₁ : ℝ) := by exact_mod_cast hle
    linarith
  have hper_d1 : ∀ d₁ ∈ D₁_supp,
      ‖((SwitchSqrt.bumpFun ((d₁ : ℝ) / (D₁ : ℝ)) : ℝ) : ℂ) *
        ∑ d₂ ∈ S₂.filter (Nat.Coprime d₁), ∑ d₃ ∈ S₂.filter (Nat.Coprime d₁),
          ((β d₂ * β d₃ : ℝ) : ℂ) *
          (let g := Nat.gcd d₂ d₃
           let m_L := g * (d₂ / g) * (d₃ / g)
           let L := d₁ * m_L
           let Hset := (Finset.Icc (-(Hfn m_L : ℤ)) (Hfn m_L : ℤ)).filter (fun h : ℤ => h ≠ 0)
           (((L_Q : ℝ) / (L : ℝ) : ℝ) : ℂ) *
             ((((Ip.card : ℝ) / ((d₁ * d₂).totient : ℝ)) *
               ((Ip.card : ℝ) / ((d₁ * d₃).totient : ℝ)) : ℝ) : ℂ) *
             ∑ h ∈ Hset,
               SwitchSqrt.bumpHat ((h : ℝ) * (L_Q : ℝ) / (L : ℝ)) *
                 SwitchSqrt.eC (-(h : ℝ) * Q₀ / (L : ℝ)) *
                 ∑ a ∈ (Finset.range L).filter (fun a => Nat.Coprime a L),
                   SwitchSqrt.eC (((h : ℝ) * (a : ℝ)) / (L : ℝ)))‖ ≤
      192 * M_hat * M_β ^ 2 * M_τ2 * X_scale *
        ((R₂ - R₁ : ℕ) : ℝ) ^ 2 * (B : ℝ) ^ 2 *
        (1 + Real.log ((3 * D₁ * B : ℕ) : ℝ)) ^ 2 / (D₁ : ℝ) ^ 2 := by
    intro d₁ hd₁
    by_cases hsmall : 2 * d₁ ≤ D₁
    · rw [hD_zero d₁ hsmall, Complex.ofReal_zero, zero_mul, norm_zero]
      have : 0 ≤ Real.log ((3 * D₁ * B : ℕ) : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (show 1 ≤ 3 * D₁ * B by nlinarith))
      positivity
    · push Not at hsmall
      have hd₁_I : d₁ ∈ Finset.Icc 1 (3 * D₁) := hD₁_sub hd₁
      have hd₁_hi : d₁ ≤ 3 * D₁ := (Finset.mem_Icc.mp hd₁_I).2
      have hd₁_pos : 1 ≤ d₁ := (Finset.mem_Icc.mp hd₁_I).1
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (SwitchSqrt.bumpFun_nonneg _)]
      refine (mul_le_of_le_one_left (norm_nonneg _) (SwitchSqrt.bumpFun_le_one _)).trans ?_
      refine (norm_sum_le _ _).trans ?_
      have hper_d23 : ∀ d₂ ∈ S₂.filter (Nat.Coprime d₁), ∀ d₃ ∈ S₂.filter (Nat.Coprime d₁),
          ‖((β d₂ * β d₃ : ℝ) : ℂ) *
            (let g := Nat.gcd d₂ d₃
             let m_L := g * (d₂ / g) * (d₃ / g)
             let L := d₁ * m_L
             let Hset := (Finset.Icc (-(Hfn m_L : ℤ)) (Hfn m_L : ℤ)).filter (fun h : ℤ => h ≠ 0)
             (((L_Q : ℝ) / (L : ℝ) : ℝ) : ℂ) *
               ((((Ip.card : ℝ) / ((d₁ * d₂).totient : ℝ)) *
                 ((Ip.card : ℝ) / ((d₁ * d₃).totient : ℝ)) : ℝ) : ℂ) *
               ∑ h ∈ Hset,
                 SwitchSqrt.bumpHat ((h : ℝ) * (L_Q : ℝ) / (L : ℝ)) *
                   SwitchSqrt.eC (-(h : ℝ) * Q₀ / (L : ℝ)) *
                   ∑ a ∈ (Finset.range L).filter (fun a => Nat.Coprime a L),
                     SwitchSqrt.eC (((h : ℝ) * (a : ℝ)) / (L : ℝ)))‖ ≤
          192 * M_hat * M_β ^ 2 * M_τ2 * X_scale *
            ((R₂ - R₁ : ℕ) : ℝ) ^ 2 *
            (1 + Real.log ((3 * D₁ * B : ℕ) : ℝ)) ^ 2 / (D₁ : ℝ) ^ 2 := by
        intro d₂ hd₂ d₃ hd₃
        have hd2_I := Finset.mem_Icc.mp (hS₂_sub (Finset.mem_filter.mp hd₂).1)
        have hd3_I := Finset.mem_Icc.mp (hS₂_sub (Finset.mem_filter.mp hd₃).1)
        set g := Nat.gcd d₂ d₃
        have hg1 : 1 ≤ g := Nat.gcd_pos_of_pos_left d₃ hd2_I.1
        set m_L := g * (d₂ / g) * (d₃ / g)
        have hmL_eq : m_L = d₂ * (d₃ / g) := by
          dsimp [m_L]; rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left d₂ d₃)]
        have hmL_pos : 1 ≤ m_L := by
          rw [hmL_eq]
          exact Nat.mul_pos hd2_I.1 (Nat.div_pos (Nat.le_of_dvd hd3_I.1 (Nat.gcd_dvd_right _ _)) hg1)
        have hmL_le : m_L ≤ B ^ 2 := by
          rw [hmL_eq, sq]
          exact Nat.mul_le_mul hd2_I.2 ((Nat.div_le_self _ _).trans hd3_I.2)
        set L := d₁ * m_L
        have hL_pos : 1 ≤ L := Nat.mul_pos hd₁_pos hmL_pos
        have hL_le : L ≤ 3 * D₁ * B ^ 2 := Nat.mul_le_mul hd₁_hi hmL_le
        set H := Hfn m_L
        set Hset := (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (fun h : ℤ => h ≠ 0)
        -- Bound sum over h in Hset:
        have hsum_h :
            ‖∑ h ∈ Hset,
                SwitchSqrt.bumpHat ((h : ℝ) * (L_Q : ℝ) / (L : ℝ)) *
                  SwitchSqrt.eC (-(h : ℝ) * Q₀ / (L : ℝ)) *
                  ∑ a ∈ (Finset.range L).filter (fun a => Nat.Coprime a L),
                    SwitchSqrt.eC (((h : ℝ) * (a : ℝ)) / (L : ℝ))‖ ≤
            2 * M_hat * M_τ2 * (H : ℝ) := by
          by_cases hH0 : H = 0
          · have hempty : Hset = ∅ := by ext h; simp [Hset, hH0]
            rw [hempty, Finset.sum_empty, norm_zero, hH0]; simp
          · have hH1 : 1 ≤ H := Nat.one_le_iff_ne_zero.mpr hH0
            have hper_h : ∀ h ∈ Hset,
                ‖SwitchSqrt.bumpHat ((h : ℝ) * (L_Q : ℝ) / (L : ℝ)) *
                    SwitchSqrt.eC (-(h : ℝ) * Q₀ / (L : ℝ)) *
                    ∑ a ∈ (Finset.range L).filter (fun a => Nat.Coprime a L),
                      SwitchSqrt.eC (((h : ℝ) * (a : ℝ)) / (L : ℝ))‖ ≤
                M_hat * (L.divisors.card : ℝ) * (Nat.gcd h.natAbs L : ℝ) := by
              intro h _
              rw [norm_mul, norm_mul, SwitchSqrt.norm_eC, mul_one]
              have h1 := hhat0 ((h : ℝ) * (L_Q : ℝ) / (L : ℝ))
              have h2 := hram L hL_pos h
              calc ‖SwitchSqrt.bumpHat ((h : ℝ) * (L_Q : ℝ) / (L : ℝ))‖ *
                      ‖∑ a ∈ (Finset.range L).filter (fun a => Nat.Coprime a L),
                        SwitchSqrt.eC (((h : ℝ) * (a : ℝ)) / (L : ℝ))‖
                  ≤ M_hat * ((L.divisors.card : ℝ) * (Nat.gcd h.natAbs L : ℝ)) :=
                    mul_le_mul h1 h2 (norm_nonneg _) hM_hat.le
                _ = M_hat * (L.divisors.card : ℝ) * (Nat.gcd h.natAbs L : ℝ) := by ring
            have hsum_gcd_H :
                (∑ h ∈ Hset, (Nat.gcd h.natAbs L : ℝ)) ≤
                2 * (H : ℝ) * (L.divisors.card : ℝ) := by
              let Hpos := Finset.Icc 1 H
              have hsplit_pm : (∑ h ∈ Hset, (Nat.gcd h.natAbs L : ℝ)) =
                  2 * ∑ n ∈ Hpos, (Nat.gcd n L : ℝ) := by
                have hpart_pm : Hset =
                    (Hpos.image (fun n : ℕ => (n : ℤ))) ∪
                    (Hpos.image (fun n : ℕ => -(n : ℤ))) := by
                  ext h
                  simp only [Hset, Hpos, Finset.mem_filter, Finset.mem_Icc, Finset.mem_union,
                    Finset.mem_image]
                  constructor
                  · rintro ⟨⟨hlo, hhi⟩, hne⟩
                    rcases lt_or_gt_of_ne hne with hneg | hpos
                    · right; refine ⟨h.natAbs, ⟨by omega, by omega⟩, by omega⟩
                    · left; refine ⟨h.natAbs, ⟨by omega, by omega⟩, by omega⟩
                  · rintro (⟨n, ⟨hn1, hnH⟩, rfl⟩ | ⟨n, ⟨hn1, hnH⟩, rfl⟩) <;> omega
                have hdisj_pm : Disjoint (Hpos.image (fun n : ℕ => (n : ℤ)))
                    (Hpos.image (fun n : ℕ => -(n : ℤ))) := by
                  rw [Finset.disjoint_left]
                  intro h h1 h2
                  obtain ⟨n₁, hn₁, rfl⟩ := Finset.mem_image.mp h1
                  obtain ⟨n₂, hn₂, heq⟩ := Finset.mem_image.mp h2
                  have := (Finset.mem_Icc.mp hn₁).1
                  have := (Finset.mem_Icc.mp hn₂).1
                  omega
                rw [hpart_pm, Finset.sum_union hdisj_pm,
                  Finset.sum_image (fun a _ b _ h => Nat.cast_injective h),
                  Finset.sum_image (fun a _ b _ h => Nat.cast_injective (neg_inj.mp h))]
                simp only [Int.natAbs_neg, Int.natAbs_natCast]
                ring
              rw [hsplit_pm]
              have hgcd_n := SwitchSqrt.sum_gcd_Icc_le H L hL_pos
              linarith
            calc ‖∑ h ∈ Hset,
                    SwitchSqrt.bumpHat ((h : ℝ) * (L_Q : ℝ) / (L : ℝ)) *
                      SwitchSqrt.eC (-(h : ℝ) * Q₀ / (L : ℝ)) *
                      ∑ a ∈ (Finset.range L).filter (fun a => Nat.Coprime a L),
                        SwitchSqrt.eC (((h : ℝ) * (a : ℝ)) / (L : ℝ))‖
                ≤ ∑ h ∈ Hset, M_hat * (L.divisors.card : ℝ) * (Nat.gcd h.natAbs L : ℝ) :=
                  (norm_sum_le _ _).trans (Finset.sum_le_sum hper_h)
              _ = M_hat * (L.divisors.card : ℝ) * ∑ h ∈ Hset, (Nat.gcd h.natAbs L : ℝ) := by
                  rw [← Finset.mul_sum]
              _ ≤ M_hat * (L.divisors.card : ℝ) * (2 * (H : ℝ) * (L.divisors.card : ℝ)) :=
                  mul_le_mul_of_nonneg_left hsum_gcd_H (by positivity)
              _ = 2 * M_hat * ((L.divisors.card : ℝ) ^ 2) * (H : ℝ) := by ring
              _ ≤ 2 * M_hat * M_τ2 * (H : ℝ) := by
                  have hτ := hτ2_bd L (Finset.mem_Icc.mpr ⟨hL_pos, hL_le⟩)
                  exact mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left hτ (by positivity)) (by positivity)
        -- Combine outer factors:
        have hphi2 : ((Ip.card : ℝ) / ((d₁ * d₂).totient : ℝ)) ≤
            2 * ((R₂ - R₁ : ℕ) : ℝ) * (1 + Real.log ((3 * D₁ * B : ℕ) : ℝ)) /
              ((d₁ * d₂ : ℕ) : ℝ) := by
          have hd12_pos : 1 ≤ d₁ * d₂ := Nat.mul_pos hd₁_pos hd2_I.1
          have hd12_R : (0 : ℝ) < ((d₁ * d₂ : ℕ) : ℝ) := by exact_mod_cast hd12_pos
          have h1 := ExceptionalModuli.div_totient_le_two_mul_one_add_log (d₁ * d₂) hd12_pos
          have hlog_le : Real.log ((d₁ * d₂ : ℕ) : ℝ) ≤ Real.log ((3 * D₁ * B : ℕ) : ℝ) :=
            Real.log_le_log hd12_R (by exact_mod_cast Nat.mul_le_mul hd₁_hi hd2_I.2)
          calc (Ip.card : ℝ) / ((d₁ * d₂).totient : ℝ)
              = ((Ip.card : ℝ) / ((d₁ * d₂ : ℕ) : ℝ)) *
                  (((d₁ * d₂ : ℕ) : ℝ) / ((d₁ * d₂).totient : ℝ)) := by
                field_simp [hd12_R.ne']
            _ ≤ (((R₂ - R₁ : ℕ) : ℝ) / ((d₁ * d₂ : ℕ) : ℝ)) *
                  (2 * (1 + Real.log ((3 * D₁ * B : ℕ) : ℝ))) := by
                apply mul_le_mul (div_le_div_of_nonneg_right hIp_le hd12_R.le)
                  (h1.trans (by linarith)) (by positivity) (by positivity)
            _ = 2 * ((R₂ - R₁ : ℕ) : ℝ) * (1 + Real.log ((3 * D₁ * B : ℕ) : ℝ)) /
                  ((d₁ * d₂ : ℕ) : ℝ) := by ring
        have hphi3 : ((Ip.card : ℝ) / ((d₁ * d₃).totient : ℝ)) ≤
            2 * ((R₂ - R₁ : ℕ) : ℝ) * (1 + Real.log ((3 * D₁ * B : ℕ) : ℝ)) /
              ((d₁ * d₃ : ℕ) : ℝ) := by
          have hd13_pos : 1 ≤ d₁ * d₃ := Nat.mul_pos hd₁_pos hd3_I.1
          have hd13_R : (0 : ℝ) < ((d₁ * d₃ : ℕ) : ℝ) := by exact_mod_cast hd13_pos
          have h1 := ExceptionalModuli.div_totient_le_two_mul_one_add_log (d₁ * d₃) hd13_pos
          have hlog_le : Real.log ((d₁ * d₃ : ℕ) : ℝ) ≤ Real.log ((3 * D₁ * B : ℕ) : ℝ) :=
            Real.log_le_log hd13_R (by exact_mod_cast Nat.mul_le_mul hd₁_hi hd3_I.2)
          calc (Ip.card : ℝ) / ((d₁ * d₃).totient : ℝ)
              = ((Ip.card : ℝ) / ((d₁ * d₃ : ℕ) : ℝ)) *
                  (((d₁ * d₃ : ℕ) : ℝ) / ((d₁ * d₃).totient : ℝ)) := by
                field_simp [hd13_R.ne']
            _ ≤ (((R₂ - R₁ : ℕ) : ℝ) / ((d₁ * d₃ : ℕ) : ℝ)) *
                  (2 * (1 + Real.log ((3 * D₁ * B : ℕ) : ℝ))) := by
                apply mul_le_mul (div_le_div_of_nonneg_right hIp_le hd13_R.le)
                  (h1.trans (by linarith)) (by positivity) (by positivity)
            _ = 2 * ((R₂ - R₁ : ℕ) : ℝ) * (1 + Real.log ((3 * D₁ * B : ℕ) : ℝ)) /
                  ((d₁ * d₃ : ℕ) : ℝ) := by ring
        have hβ23 : |β d₂ * β d₃| ≤ M_β ^ 2 := by
          rw [abs_mul]
          calc |β d₂| * |β d₃|
              ≤ M_β * M_β := mul_le_mul (hβ_bd d₂ (Finset.mem_filter.mp hd₂).1)
                  (hβ_bd d₃ (Finset.mem_filter.mp hd₃).1) (abs_nonneg _) hMβ
            _ = M_β ^ 2 := by ring
        have hHL : ((L_Q : ℝ) / (L : ℝ)) * (H : ℝ) ≤ 3 * ((D₁ : ℝ) / (d₁ : ℝ)) * X_scale := by
          have hH_le := hH_bd m_L (Finset.mem_Icc.mpr ⟨hmL_pos, hmL_le⟩)
          have hL_eq : (L : ℝ) = (d₁ : ℝ) * (m_L : ℝ) := by dsimp [L]; push_cast; rfl
          have hd1R : (0 : ℝ) < (d₁ : ℝ) := by exact_mod_cast hd₁_pos
          have hmLR : (0 : ℝ) < (m_L : ℝ) := by exact_mod_cast hmL_pos
          calc ((L_Q : ℝ) / (L : ℝ)) * (H : ℝ)
              ≤ ((L_Q : ℝ) / ((d₁ : ℝ) * (m_L : ℝ))) *
                  ((3 * (D₁ : ℝ) * (m_L : ℝ) / (L_Q : ℝ)) * X_scale) := by
                rw [← hL_eq]
                exact mul_le_mul_of_nonneg_left hH_le (by positivity)
            _ = 3 * ((D₁ : ℝ) / (d₁ : ℝ)) * X_scale := by
                field_simp [hLQ_pos.ne', hd1R.ne', hmLR.ne']
        have hd1_ge_half : (D₁ : ℝ) / 2 ≤ (d₁ : ℝ) := by
          have : D₁ + 1 ≤ 2 * d₁ := by omega
          have hR : (D₁ : ℝ) + 1 ≤ 2 * (d₁ : ℝ) := by exact_mod_cast this
          linarith
        have hD1_pos : (0 : ℝ) < (D₁ : ℝ) := by exact_mod_cast hD₁
        have hd1R_pos : (0 : ℝ) < (d₁ : ℝ) := by exact_mod_cast hd₁_pos
        have hratio_d1 : (D₁ : ℝ) / (d₁ : ℝ) ≤ 2 := by
          rw [div_le_iff₀ hd1R_pos]; linarith
        have hinv_d12 : 1 / ((d₁ * d₂ : ℕ) : ℝ) ≤ 2 / (D₁ : ℝ) := by
          have h1 : (D₁ : ℝ) / 2 ≤ ((d₁ * d₂ : ℕ) : ℝ) := by
            have hd2R : (1 : ℝ) ≤ (d₂ : ℝ) := by exact_mod_cast hd2_I.1
            push_cast; nlinarith
          rw [div_le_div_iff₀ (by exact_mod_cast Nat.mul_pos hd₁_pos hd2_I.1) hD1_pos]
          linarith
        have hinv_d13 : 1 / ((d₁ * d₃ : ℕ) : ℝ) ≤ 2 / (D₁ : ℝ) := by
          have h1 : (D₁ : ℝ) / 2 ≤ ((d₁ * d₃ : ℕ) : ℝ) := by
            have hd3R : (1 : ℝ) ≤ (d₃ : ℝ) := by exact_mod_cast hd3_I.1
            push_cast; nlinarith
          rw [div_le_div_iff₀ (by exact_mod_cast Nat.mul_pos hd₁_pos hd3_I.1) hD1_pos]
          linarith
        dsimp only
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
          Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (by positivity : 0 ≤ (L_Q : ℝ) / (L : ℝ)),
          abs_of_nonneg (by positivity : 0 ≤ ((Ip.card : ℝ) / ((d₁ * d₂).totient : ℝ)) *
            ((Ip.card : ℝ) / ((d₁ * d₃).totient : ℝ)))]
        have hlog3_nn : 0 ≤ Real.log ((3 * D₁ * B : ℕ) : ℝ) :=
          Real.log_nonneg (by exact_mod_cast (show 1 ≤ 3 * D₁ * B by nlinarith))
        have hphi23 : ((Ip.card : ℝ) / ((d₁ * d₂).totient : ℝ)) *
              ((Ip.card : ℝ) / ((d₁ * d₃).totient : ℝ)) ≤
            16 * ((R₂ - R₁ : ℕ) : ℝ) ^ 2 *
              (1 + Real.log ((3 * D₁ * B : ℕ) : ℝ)) ^ 2 / (D₁ : ℝ) ^ 2 := by
          calc ((Ip.card : ℝ) / ((d₁ * d₂).totient : ℝ)) *
                ((Ip.card : ℝ) / ((d₁ * d₃).totient : ℝ))
              ≤ (2 * ((R₂ - R₁ : ℕ) : ℝ) * (1 + Real.log ((3 * D₁ * B : ℕ) : ℝ)) *
                  (1 / ((d₁ * d₂ : ℕ) : ℝ))) *
                (2 * ((R₂ - R₁ : ℕ) : ℝ) * (1 + Real.log ((3 * D₁ * B : ℕ) : ℝ)) *
                  (1 / ((d₁ * d₃ : ℕ) : ℝ))) := by
                have e1 : 2 * ((R₂ - R₁ : ℕ) : ℝ) * (1 + Real.log ((3 * D₁ * B : ℕ) : ℝ)) /
                    ((d₁ * d₂ : ℕ) : ℝ) =
                  2 * ((R₂ - R₁ : ℕ) : ℝ) * (1 + Real.log ((3 * D₁ * B : ℕ) : ℝ)) *
                    (1 / ((d₁ * d₂ : ℕ) : ℝ)) := by ring
                have e2 : 2 * ((R₂ - R₁ : ℕ) : ℝ) * (1 + Real.log ((3 * D₁ * B : ℕ) : ℝ)) /
                    ((d₁ * d₃ : ℕ) : ℝ) =
                  2 * ((R₂ - R₁ : ℕ) : ℝ) * (1 + Real.log ((3 * D₁ * B : ℕ) : ℝ)) *
                    (1 / ((d₁ * d₃ : ℕ) : ℝ)) := by ring
                rw [← e1, ← e2]
                exact mul_le_mul hphi2 hphi3 (by positivity) (by positivity)
            _ ≤ (2 * ((R₂ - R₁ : ℕ) : ℝ) * (1 + Real.log ((3 * D₁ * B : ℕ) : ℝ)) *
                  (2 / (D₁ : ℝ))) *
                (2 * ((R₂ - R₁ : ℕ) : ℝ) * (1 + Real.log ((3 * D₁ * B : ℕ) : ℝ)) *
                  (2 / (D₁ : ℝ))) := by
                apply mul_le_mul
                · exact mul_le_mul_of_nonneg_left hinv_d12 (by positivity)
                · exact mul_le_mul_of_nonneg_left hinv_d13 (by positivity)
                · positivity
                · positivity
            _ = 16 * ((R₂ - R₁ : ℕ) : ℝ) ^ 2 *
                  (1 + Real.log ((3 * D₁ * B : ℕ) : ℝ)) ^ 2 / (D₁ : ℝ) ^ 2 := by ring
        have hLH_hat : ((L_Q : ℝ) / (L : ℝ)) *
              ‖∑ h ∈ Hset,
                  SwitchSqrt.bumpHat ((h : ℝ) * (L_Q : ℝ) / (L : ℝ)) *
                    SwitchSqrt.eC (-(h : ℝ) * Q₀ / (L : ℝ)) *
                    ∑ a ∈ (Finset.range L).filter (fun a => Nat.Coprime a L),
                      SwitchSqrt.eC (((h : ℝ) * (a : ℝ)) / (L : ℝ))‖ ≤
            12 * M_hat * M_τ2 * X_scale := by
          calc ((L_Q : ℝ) / (L : ℝ)) *
                ‖∑ h ∈ Hset,
                    SwitchSqrt.bumpHat ((h : ℝ) * (L_Q : ℝ) / (L : ℝ)) *
                      SwitchSqrt.eC (-(h : ℝ) * Q₀ / (L : ℝ)) *
                      ∑ a ∈ (Finset.range L).filter (fun a => Nat.Coprime a L),
                        SwitchSqrt.eC (((h : ℝ) * (a : ℝ)) / (L : ℝ))‖
              ≤ ((L_Q : ℝ) / (L : ℝ)) * (2 * M_hat * M_τ2 * (H : ℝ)) :=
                mul_le_mul_of_nonneg_left hsum_h (by positivity)
            _ = 2 * M_hat * M_τ2 * (((L_Q : ℝ) / (L : ℝ)) * (H : ℝ)) := by ring
            _ ≤ 2 * M_hat * M_τ2 * (3 * ((D₁ : ℝ) / (d₁ : ℝ)) * X_scale) :=
                mul_le_mul_of_nonneg_left hHL (by positivity)
            _ ≤ 2 * M_hat * M_τ2 * (3 * 2 * X_scale) := by
                apply mul_le_mul_of_nonneg_left _ (by positivity)
                exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
            _ = 12 * M_hat * M_τ2 * X_scale := by ring
        have h12_16 : |β d₂ * β d₃| *
              (((L_Q : ℝ) / (L : ℝ)) *
                (((Ip.card : ℝ) / ((d₁ * d₂).totient : ℝ)) *
                  ((Ip.card : ℝ) / ((d₁ * d₃).totient : ℝ))) *
                ‖∑ h ∈ Hset,
                    SwitchSqrt.bumpHat ((h : ℝ) * (L_Q : ℝ) / (L : ℝ)) *
                      SwitchSqrt.eC (-(h : ℝ) * Q₀ / (L : ℝ)) *
                      ∑ a ∈ (Finset.range L).filter (fun a => Nat.Coprime a L),
                        SwitchSqrt.eC (((h : ℝ) * (a : ℝ)) / (L : ℝ))‖) =
            |β d₂ * β d₃| *
              ((((Ip.card : ℝ) / ((d₁ * d₂).totient : ℝ)) *
                ((Ip.card : ℝ) / ((d₁ * d₃).totient : ℝ))) *
               (((L_Q : ℝ) / (L : ℝ)) *
                ‖∑ h ∈ Hset,
                    SwitchSqrt.bumpHat ((h : ℝ) * (L_Q : ℝ) / (L : ℝ)) *
                      SwitchSqrt.eC (-(h : ℝ) * Q₀ / (L : ℝ)) *
                      ∑ a ∈ (Finset.range L).filter (fun a => Nat.Coprime a L),
                        SwitchSqrt.eC (((h : ℝ) * (a : ℝ)) / (L : ℝ))‖)) := by ring
        calc |β d₂ * β d₃| *
              (((L_Q : ℝ) / (L : ℝ)) *
                (((Ip.card : ℝ) / ((d₁ * d₂).totient : ℝ)) *
                  ((Ip.card : ℝ) / ((d₁ * d₃).totient : ℝ))) *
                ‖∑ h ∈ Hset,
                    SwitchSqrt.bumpHat ((h : ℝ) * (L_Q : ℝ) / (L : ℝ)) *
                      SwitchSqrt.eC (-(h : ℝ) * Q₀ / (L : ℝ)) *
                      ∑ a ∈ (Finset.range L).filter (fun a => Nat.Coprime a L),
                        SwitchSqrt.eC (((h : ℝ) * (a : ℝ)) / (L : ℝ))‖)
            = _ := h12_16
          _ ≤ M_β ^ 2 *
              ((16 * ((R₂ - R₁ : ℕ) : ℝ) ^ 2 *
                (1 + Real.log ((3 * D₁ * B : ℕ) : ℝ)) ^ 2 / (D₁ : ℝ) ^ 2) *
               (12 * M_hat * M_τ2 * X_scale)) := by
              apply mul_le_mul hβ23
              · exact mul_le_mul hphi23 hLH_hat (by positivity) (by positivity)
              · positivity
              · positivity
          _ = 192 * M_hat * M_β ^ 2 * M_τ2 * X_scale *
                ((R₂ - R₁ : ℕ) : ℝ) ^ 2 *
                (1 + Real.log ((3 * D₁ * B : ℕ) : ℝ)) ^ 2 / (D₁ : ℝ) ^ 2 := by ring
      have hcard_S2 : ((S₂.filter (Nat.Coprime d₁)).card : ℝ) ≤ (B : ℝ) := by
        have h1 : (S₂.filter (Nat.Coprime d₁)).card ≤ B :=
          ((Finset.card_filter_le _ _).trans (Finset.card_le_card hS₂_sub)).trans
            (by simp [Nat.card_Icc])
        exact_mod_cast h1
      have hlog3_nn : 0 ≤ Real.log ((3 * D₁ * B : ℕ) : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (show 1 ≤ 3 * D₁ * B by nlinarith))
      set K_u : ℝ := 192 * M_hat * M_β ^ 2 * M_τ2 * X_scale *
        ((R₂ - R₁ : ℕ) : ℝ) ^ 2 *
        (1 + Real.log ((3 * D₁ * B : ℕ) : ℝ)) ^ 2 / (D₁ : ℝ) ^ 2
      have hKu_nn : 0 ≤ K_u := by dsimp [K_u]; positivity
      have hper_d2 : ∀ d₂ ∈ S₂.filter (Nat.Coprime d₁),
          ‖∑ d₃ ∈ S₂.filter (Nat.Coprime d₁),
            ((β d₂ * β d₃ : ℝ) : ℂ) *
            (let g := Nat.gcd d₂ d₃
             let m_L := g * (d₂ / g) * (d₃ / g)
             let L := d₁ * m_L
             let Hset := (Finset.Icc (-(Hfn m_L : ℤ)) (Hfn m_L : ℤ)).filter (fun h : ℤ => h ≠ 0)
             (((L_Q : ℝ) / (L : ℝ) : ℝ) : ℂ) *
               ((((Ip.card : ℝ) / ((d₁ * d₂).totient : ℝ)) *
                 ((Ip.card : ℝ) / ((d₁ * d₃).totient : ℝ)) : ℝ) : ℂ) *
               ∑ h ∈ Hset,
                 SwitchSqrt.bumpHat ((h : ℝ) * (L_Q : ℝ) / (L : ℝ)) *
                   SwitchSqrt.eC (-(h : ℝ) * Q₀ / (L : ℝ)) *
                   ∑ a ∈ (Finset.range L).filter (fun a => Nat.Coprime a L),
                     SwitchSqrt.eC (((h : ℝ) * (a : ℝ)) / (L : ℝ)))‖ ≤
          (B : ℝ) * K_u := by
        intro d₂ hd₂
        refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (hper_d23 d₂ hd₂)).trans ?_)
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hcard_S2 hKu_nn
      refine (Finset.sum_le_sum hper_d2).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      calc ((S₂.filter (Nat.Coprime d₁)).card : ℝ) * ((B : ℝ) * K_u)
          ≤ (B : ℝ) * ((B : ℝ) * K_u) :=
            mul_le_mul_of_nonneg_right hcard_S2 (mul_nonneg (Nat.cast_nonneg _) hKu_nn)
        _ = 192 * M_hat * M_β ^ 2 * M_τ2 * X_scale *
              ((R₂ - R₁ : ℕ) : ℝ) ^ 2 * (B : ℝ) ^ 2 *
              (1 + Real.log ((3 * D₁ * B : ℕ) : ℝ)) ^ 2 / (D₁ : ℝ) ^ 2 := by
            dsimp [K_u]; ring
  have hcard_D1 : (D₁_supp.card : ℝ) ≤ 3 * (D₁ : ℝ) := by
    have h1 : D₁_supp.card ≤ 3 * D₁ :=
      (Finset.card_le_card hD₁_sub).trans (by simp [Nat.card_Icc])
    have h2 : (D₁_supp.card : ℝ) ≤ ((3 * D₁ : ℕ) : ℝ) := by exact_mod_cast h1
    push_cast at h2; exact h2
  have hD1_pos : (0 : ℝ) < (D₁ : ℝ) := by exact_mod_cast hD₁
  have hlog3_nn : 0 ≤ Real.log ((3 * D₁ * B : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ 3 * D₁ * B by nlinarith))
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hper_d1).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul]
  calc (D₁_supp.card : ℝ) *
        (192 * M_hat * M_β ^ 2 * M_τ2 * X_scale *
          ((R₂ - R₁ : ℕ) : ℝ) ^ 2 * (B : ℝ) ^ 2 *
          (1 + Real.log ((3 * D₁ * B : ℕ) : ℝ)) ^ 2 / (D₁ : ℝ) ^ 2)
      ≤ (3 * (D₁ : ℝ)) *
        (192 * M_hat * M_β ^ 2 * M_τ2 * X_scale *
          ((R₂ - R₁ : ℕ) : ℝ) ^ 2 * (B : ℝ) ^ 2 *
          (1 + Real.log ((3 * D₁ * B : ℕ) : ℝ)) ^ 2 / (D₁ : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_right hcard_D1 (by positivity)
    _ = 576 * M_hat * M_β ^ 2 * M_τ2 * X_scale *
          ((R₂ - R₁ : ℕ) : ℝ) ^ 2 * (B : ℝ) ^ 2 *
          (1 + Real.log ((3 * D₁ * B : ℕ) : ℝ)) ^ 2 / (D₁ : ℝ) := by
        field_simp [hD1_pos.ne']; ring

end WeakChen17693
