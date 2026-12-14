import Mathlib
import Conjectures.Goldbach.FouvryIwaniec1997PrimesX2PlusP2.Basic
import Conjectures.Goldbach.FouvryIwaniec1997PrimesX2PlusP2.TypeIElementary
import Conjectures.Goldbach.FouvryIwaniec1997PrimesX2PlusP2.TypeISmallD

open scoped BigOperators Classical
open Finset Filter Topology GaussianChen ArithmeticFunction

namespace FouvryIwaniec1997

noncomputable section

/-! ### Part 1: Single-`z` Linear Congruence Asymptotic for `F_1(d; z)` -/

private lemma sgmul_re (x y : GaussianInt) : (x * y).re = x.re * y.re - x.im * y.im := by
  change x.re * y.re + (-1) * x.im * y.im = x.re * y.re - x.im * y.im; ring

private lemma sgmul_im (x y : GaussianInt) : (x * y).im = x.re * y.im + x.im * y.re := by
  change x.re * y.im + x.im * y.re = _; rfl

private lemma emod_two_zero_iff (a : ℤ) : a % 2 = 0 ↔ (a : ZMod 2) = 0 := by
  rw [← Int.dvd_iff_emod_eq_zero, show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, ← ZMod.intCast_zmod_eq_zero_iff_dvd]

private lemma emod_two_one_iff (a : ℤ) : a % 2 = 1 ↔ (a : ZMod 2) = 1 := by
  have h1 : a % 2 = 1 ↔ ((2 : ℕ) : ℤ) ∣ a - 1 := by rw [Int.dvd_iff_emod_eq_zero]; omega
  rw [h1, ← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; exact sub_eq_zero

/-- Exact count of integers `k ∈ [-R, R]` (`R ≥ 0`) satisfying `k % q = r % q` (`q ≥ 1`). -/
lemma card_Icc_int_mod_approx (R : ℝ) (hR : 0 ≤ R) (q : ℕ) (hq : 1 ≤ q) (r : ℤ) :
    |(((Finset.Icc (-⌊R⌋) ⌊R⌋).filter (fun k : ℤ => k % (q : ℤ) = r % (q : ℤ))).card : ℝ) -
      2 * R / (q : ℝ)| ≤ 3 := by
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hqZ : (0 : ℤ) < (q : ℤ) := by exact_mod_cast (by omega : 0 < q)
  set a : ℤ := r % (q : ℤ)
  have ha0 : 0 ≤ a := Int.emod_nonneg r hqZ.ne'
  have ha_lt : a < (q : ℤ) := Int.emod_lt_of_pos r hqZ
  set M : ℤ := ⌊R⌋
  set S := (Finset.Icc (-M) M).filter (fun k : ℤ => k % (q : ℤ) = a)
  set n1 : ℤ := ⌈((-M - a : ℤ) : ℝ) / (q : ℝ)⌉
  set n2 : ℤ := ⌊((M - a : ℤ) : ℝ) / (q : ℝ)⌋
  have hcard : S.card = (Finset.Icc n1 n2).card := by
    refine Finset.card_bij (fun k _ => (k - a) / (q : ℤ)) ?_ ?_ ?_
    · intro k hk
      rcases Finset.mem_filter.1 hk with ⟨hkIcc, hkmod⟩
      rcases Finset.mem_Icc.1 hkIcc with ⟨hk1, hk2⟩
      have hdvd : (q : ℤ) ∣ k - a := Int.dvd_of_emod_eq_zero (by
        rw [Int.sub_emod, hkmod, Int.emod_emod, sub_self, Int.zero_emod])
      have hmul : (k - a) / (q : ℤ) * (q : ℤ) = k - a := Int.ediv_mul_cancel hdvd
      set n := (k - a) / (q : ℤ)
      refine Finset.mem_Icc.2 ⟨Int.ceil_le.2 ?_, Int.le_floor.2 ?_⟩
      · rw [div_le_iff₀ hqpos]
        have : -M - a ≤ n * (q : ℤ) := by omega
        exact_mod_cast this
      · rw [le_div_iff₀ hqpos]
        have : n * (q : ℤ) ≤ M - a := by omega
        exact_mod_cast this
    · intro k1 hk1 k2 hk2 heq
      have hm1 : (k1 - a) / (q : ℤ) * (q : ℤ) = k1 - a := Int.ediv_mul_cancel (Int.dvd_of_emod_eq_zero (by
        rw [Int.sub_emod, (Finset.mem_filter.1 hk1).2, Int.emod_emod, sub_self, Int.zero_emod]))
      have hm2 : (k2 - a) / (q : ℤ) * (q : ℤ) = k2 - a := Int.ediv_mul_cancel (Int.dvd_of_emod_eq_zero (by
        rw [Int.sub_emod, (Finset.mem_filter.1 hk2).2, Int.emod_emod, sub_self, Int.zero_emod]))
      rw [heq] at hm1; omega
    · intro n hn
      rcases Finset.mem_Icc.1 hn with ⟨hn1, hn2⟩
      have h1 : ((-M - a : ℤ) : ℝ) / (q : ℝ) ≤ (n : ℝ) :=
        (Int.le_ceil _).trans (Int.cast_le.2 hn1)
      have h2 : (n : ℝ) ≤ ((M - a : ℤ) : ℝ) / (q : ℝ) :=
        (Int.cast_le.2 hn2).trans (Int.floor_le _)
      have h1Z : -M - a ≤ n * (q : ℤ) := by
        have := (div_le_iff₀ hqpos).1 h1; exact_mod_cast this
      have h2Z : n * (q : ℤ) ≤ M - a := by
        have := (le_div_iff₀ hqpos).1 h2; exact_mod_cast this
      refine ⟨n * (q : ℤ) + a, Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨by omega, by omega⟩, ?_⟩, ?_⟩
      · rw [Int.add_emod, Int.mul_emod_left, zero_add, Int.emod_emod]
        exact Int.emod_eq_of_lt ha0 ha_lt
      · rw [add_sub_cancel_right]; exact Int.mul_ediv_cancel n hqZ.ne'
  rw [hcard]
  have hM_le : (M : ℝ) ≤ R := Int.floor_le R
  have hM_ge : R - 1 < (M : ℝ) := Int.sub_one_lt_floor R
  have hcast1 : ((-M - a : ℤ) : ℝ) = -(M : ℝ) - (a : ℝ) := by push_cast; ring
  have hcast2 : ((M - a : ℤ) : ℝ) = (M : ℝ) - (a : ℝ) := by push_cast; ring
  have hn1_lo : (-(M : ℝ) - (a : ℝ)) / (q : ℝ) ≤ (n1 : ℝ) := by
    rw [← hcast1]; exact Int.le_ceil _
  have hn1_hi : (n1 : ℝ) < (-(M : ℝ) - (a : ℝ)) / (q : ℝ) + 1 := by
    rw [← hcast1]; exact Int.ceil_lt_add_one _
  have hn2_hi : (n2 : ℝ) ≤ ((M : ℝ) - (a : ℝ)) / (q : ℝ) := by
    rw [← hcast2]; exact Int.floor_le _
  have hn2_lo : ((M : ℝ) - (a : ℝ)) / (q : ℝ) - 1 < (n2 : ℝ) := by
    rw [← hcast2]; exact Int.sub_one_lt_floor _
  have hdiff_lo : 2 * (M : ℝ) / (q : ℝ) - 2 < (n2 : ℝ) - (n1 : ℝ) := by
    have heq : ((M : ℝ) - (a : ℝ)) / (q : ℝ) - (-(M : ℝ) - (a : ℝ)) / (q : ℝ) = 2 * (M : ℝ) / (q : ℝ) := by
      field_simp [hqpos.ne']; ring
    linarith
  have hdiff_hi : (n2 : ℝ) - (n1 : ℝ) ≤ 2 * (M : ℝ) / (q : ℝ) := by
    have heq : ((M : ℝ) - (a : ℝ)) / (q : ℝ) - (-(M : ℝ) - (a : ℝ)) / (q : ℝ) = 2 * (M : ℝ) / (q : ℝ) := by
      field_simp [hqpos.ne']; ring
    linarith
  have hMR_hi : 2 * (M : ℝ) / (q : ℝ) ≤ 2 * R / (q : ℝ) :=
    div_le_div_of_nonneg_right (by linarith) hqpos.le
  have hMR_lo : 2 * R / (q : ℝ) - 2 ≤ 2 * (M : ℝ) / (q : ℝ) := by
    have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    have h1 : 2 * (R - (M : ℝ)) / (q : ℝ) ≤ 2 := by
      rw [div_le_iff₀ hqpos]; linarith
    have heq : 2 * R / (q : ℝ) - 2 * (M : ℝ) / (q : ℝ) = 2 * (R - (M : ℝ)) / (q : ℝ) := by ring
    linarith
  by_cases hle : n1 ≤ n2
  · have hcc : ((Finset.Icc n1 n2).card : ℝ) = (n2 : ℝ) - (n1 : ℝ) + 1 := by
      rw [Int.card_Icc]
      have hnn : 0 ≤ n2 + 1 - n1 := by omega
      have hcast : (((n2 + 1 - n1).toNat : ℕ) : ℤ) = n2 + 1 - n1 := Int.toNat_of_nonneg hnn
      have hcastR : (((n2 + 1 - n1).toNat : ℕ) : ℝ) = (n2 : ℝ) + 1 - (n1 : ℝ) := by exact_mod_cast hcast
      linarith
    rw [hcc, abs_le]; constructor <;> linarith
  · push Not at hle
    have hemp : (Finset.Icc n1 n2).card = 0 := by rw [Finset.Icc_eq_empty (by omega)]; simp
    rw [hemp, Nat.cast_zero, zero_sub, abs_neg, abs_of_nonneg (by positivity)]
    have hn_le : (n2 : ℝ) + 1 ≤ (n1 : ℝ) := by exact_mod_cast (show n2 + 1 ≤ n1 by omega)
    linarith

/-- Algebraic bijection characterizing `w * z = (l, k)` for `w ∈ oddEvenBall M` with
`w.im ≡ t * w.re (mod d)`. -/
private lemma single_z_congruence_exists_r0 (M d t : ℕ) (z : GaussianInt)
    (hd : IsGoodModulus d) (ht : t < d) (htsq : (t ^ 2 + 1) % d = 0)
    (hz_pr : Nat.Prime (gnorm z)) (hz_oe : (2 : GaussianInt) ∣ z - 1)
    (hz5 : 5 ≤ gnorm z) (hcop_dz : Nat.Coprime d (gnorm z)) :
    ∃ r0 : ℤ, ∀ l k : ℤ,
      (∃ w ∈ (oddEvenBall M).filter (fun w => (w.im - (t : ℤ) * w.re) % (d : ℤ) = 0),
        (w * z).re = l ∧ (w * z).im = k) ↔
      (l ^ 2 + k ^ 2 ≤ ((M * gnorm z : ℕ) : ℤ) ∧ l % 2 = 1 ∧
        k % ((2 * d * gnorm z : ℕ) : ℤ) = (r0 * l) % ((2 * d * gnorm z : ℕ) : ℤ)) := by
  set N : ℕ := gnorm z
  have hd1 : 1 ≤ d := hd.1
  have hd_odd : d % 2 = 1 := isGoodModulus_odd hd
  have hN_pos : 0 < N := by omega
  have hz_par := (two_dvd_sub_one_iff z).1 hz_oe
  set u : ℤ := z.re
  set v : ℤ := z.im
  have hN_eq : (N : ℤ) = u ^ 2 + v ^ 2 := gnorm_eq_int z
  have hN_odd : N % 2 = 1 := by
    have h1 : (u ^ 2 + v ^ 2) % 2 = 1 := by
      rw [emod_two_one_iff]; push_cast
      rw [(emod_two_one_iff u).1 hz_par.1, (emod_two_zero_iff v).1 hz_par.2]; decide
    have : (N : ℤ) % 2 = 1 := hN_eq ▸ h1
    omega
  have hv_ne : v ≠ 0 := by
    intro hv0
    have hsq : N = u.natAbs ^ 2 := by
      have h1 : (N : ℤ) = (u.natAbs : ℤ) ^ 2 := by rw [hN_eq, hv0]; simp
      exact_mod_cast h1
    have h1 : u.natAbs = 1 ∨ u.natAbs = N :=
      (Nat.dvd_prime hz_pr).1 (by rw [hsq, sq]; exact dvd_mul_right _ _)
    rcases h1 with h1 | h1
    · rw [h1] at hsq; omega
    · have : u.natAbs = 0 ∨ u.natAbs = 1 := by nlinarith [hsq, h1]
      rcases this with h0 | h0 <;> (rw [h0] at hsq; omega)
  have hu_ne : u ≠ 0 := by omega
  have hu_lt : u.natAbs < N := by
    have h1 : u.natAbs ^ 2 < N := by
      have : (u.natAbs : ℤ) ^ 2 + (v.natAbs : ℤ) ^ 2 = (N : ℤ) := by
        rw [Int.natAbs_sq, Int.natAbs_sq]; exact hN_eq.symm
      have hv1 : 1 ≤ v.natAbs := Nat.one_le_iff_ne_zero.2 (Int.natAbs_ne_zero.2 hv_ne)
      have hNnat : u.natAbs ^ 2 + v.natAbs ^ 2 = N := by exact_mod_cast this
      nlinarith
    nlinarith
  have hv_lt : v.natAbs < N := by
    have h1 : v.natAbs ^ 2 < N := by
      have : (u.natAbs : ℤ) ^ 2 + (v.natAbs : ℤ) ^ 2 = (N : ℤ) := by
        rw [Int.natAbs_sq, Int.natAbs_sq]; exact hN_eq.symm
      have hu1 : 1 ≤ u.natAbs := Nat.one_le_iff_ne_zero.2 (Int.natAbs_ne_zero.2 hu_ne)
      have hNnat : u.natAbs ^ 2 + v.natAbs ^ 2 = N := by exact_mod_cast this
      nlinarith
    nlinarith
  have hu_cop : Nat.Coprime u.natAbs N :=
    (hz_pr.coprime_iff_not_dvd.2 (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.2 hu_ne)) hu_lt)).symm
  have hv_cop : Nat.Coprime v.natAbs N :=
    (hz_pr.coprime_iff_not_dvd.2 (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.2 hv_ne)) hv_lt)).symm
  haveI : NeZero N := ⟨by omega⟩
  haveI : NeZero d := ⟨by omega⟩
  have hvZ_unit : IsUnit (v : ZMod N) := by
    have h1 : IsUnit (v.natAbs : ZMod N) := (ZMod.isUnit_iff_coprime v.natAbs N).2 hv_cop
    rcases Int.natAbs_eq v with h | h
    · rw [h, Int.cast_natCast]; exact h1
    · rw [h, Int.cast_neg, Int.cast_natCast]; exact h1.neg
  have huZ_unit : IsUnit (u : ZMod N) := by
    have h1 : IsUnit (u.natAbs : ZMod N) := (ZMod.isUnit_iff_coprime u.natAbs N).2 hu_cop
    rcases Int.natAbs_eq u with h | h
    · rw [h, Int.cast_natCast]; exact h1
    · rw [h, Int.cast_neg, Int.cast_natCast]; exact h1.neg
  have hv_inv : (v : ZMod N) * (↑(hvZ_unit.unit⁻¹) : ZMod N) = 1 := by
    have h1 : (hvZ_unit.unit : ZMod N) * (↑(hvZ_unit.unit⁻¹) : ZMod N) = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    rwa [hvZ_unit.unit_spec] at h1
  have hu_inv : (u : ZMod N) * (↑(huZ_unit.unit⁻¹) : ZMod N) = 1 := by
    have h1 : (huZ_unit.unit : ZMod N) * (↑(huZ_unit.unit⁻¹) : ZMod N) = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    rwa [huZ_unit.unit_spec] at h1
  let szZ : ZMod N := -(u : ZMod N) * (↑(hvZ_unit.unit⁻¹) : ZMod N)
  let sz : ℤ := (szZ.val : ℤ)
  have hsz_mod : (v : ZMod N) * (sz : ZMod N) = -(u : ZMod N) := by
    dsimp only [sz]
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
    dsimp only [szZ]
    calc (v : ZMod N) * (-(u : ZMod N) * (↑(hvZ_unit.unit⁻¹) : ZMod N))
        = -(u : ZMod N) * ((v : ZMod N) * (↑(hvZ_unit.unit⁻¹) : ZMod N)) := by ring
      _ = -(u : ZMod N) * 1 := by rw [hv_inv]
      _ = -(u : ZMod N) := mul_one _
  have hcop_2d : Nat.Coprime 2 d := Nat.Coprime.symm (Nat.coprime_two_right.2 (Nat.odd_iff.2 hd_odd))
  have hcop_2N : Nat.Coprime 2 N := Nat.Coprime.symm (Nat.coprime_two_right.2 (Nat.odd_iff.2 hN_odd))
  have hcop_2d_N : Nat.Coprime (2 * d) N := hcop_2N.mul_left hcop_dz
  let r1 : ℕ := (Nat.chineseRemainder hcop_2d 0 t).1
  have hr1_2 : r1 % 2 = 0 := (Nat.chineseRemainder hcop_2d 0 t).2.1
  have hr1_d : r1 % d = t % d := (Nat.chineseRemainder hcop_2d 0 t).2.2
  let r0N : ℕ := (Nat.chineseRemainder hcop_2d_N r1 szZ.val).1
  have hr0_2d : r0N % (2 * d) = r1 % (2 * d) := (Nat.chineseRemainder hcop_2d_N r1 szZ.val).2.1
  have hr0_N : r0N % N = szZ.val % N := (Nat.chineseRemainder hcop_2d_N r1 szZ.val).2.2
  set r0 : ℤ := (r0N : ℤ)
  have hr0_mod2 : r0 % 2 = 0 := by
    have h1 : r0N % 2 = r1 % 2 := by
      have := congrArg (· % 2) hr0_2d
      rwa [Nat.mod_mul_right_mod, Nat.mod_mul_right_mod] at this
    have h2 : r0N % 2 = 0 := h1.trans hr1_2
    change (r0N : ℤ) % ((2 : ℕ) : ℤ) = ((0 : ℕ) : ℤ)
    rw [← Int.natCast_emod, h2]
  have hr0_modd : (r0 : ZMod d) = (t : ZMod d) := by
    have h1 : r0N % d = r1 % d := by
      have := congrArg (· % d) hr0_2d
      rwa [Nat.mod_mul_left_mod, Nat.mod_mul_left_mod] at this
    have h2 : r0N % d = t % d := h1.trans hr1_d
    dsimp only [r0]; rw [Int.cast_natCast]
    exact (ZMod.natCast_eq_natCast_iff' r0N t d).2 h2
  have hr0_modN : (r0 : ZMod N) = (sz : ZMod N) := by
    dsimp only [r0, sz]; rw [Int.cast_natCast, Int.cast_natCast]
    exact (ZMod.natCast_eq_natCast_iff' r0N szZ.val N).2 hr0_N
  set q : ℕ := 2 * d * N
  refine ⟨r0, fun l k => ?_⟩
  constructor
  · rintro ⟨w, hw, hl, hk⟩
    rcases Finset.mem_filter.1 hw with ⟨hwB, hwt⟩
    rcases Finset.mem_filter.1 hwB with ⟨hwBall, hwoe⟩
    have hwn : gnorm w ≤ M := mem_gBall.1 hwBall
    have hwpar := (two_dvd_sub_one_iff w).1 hwoe
    have hl_eq : w.re * u - w.im * v = l := by rw [← sgmul_re]; exact hl
    have hk_eq : w.re * v + w.im * u = k := by rw [← sgmul_im]; exact hk
    have hsq_eq : l ^ 2 + k ^ 2 = (gnorm w : ℤ) * (N : ℤ) := by
      rw [gnorm_eq_int w, hN_eq, ← hl_eq, ← hk_eq]; ring
    have hsq_le : l ^ 2 + k ^ 2 ≤ ((M * N : ℕ) : ℤ) := by
      rw [hsq_eq]; exact_mod_cast Nat.mul_le_mul_right N hwn
    have hl_odd : l % 2 = 1 := by
      rw [← hl_eq, emod_two_one_iff]; push_cast
      rw [(emod_two_one_iff w.re).1 hwpar.1, (emod_two_zero_iff w.im).1 hwpar.2,
        (emod_two_one_iff u).1 hz_par.1, (emod_two_zero_iff v).1 hz_par.2]; decide
    have hk_2 : (2 : ℤ) ∣ k - r0 * l := by
      have hk0 : (k : ZMod 2) = 0 := by
        rw [← hk_eq]; push_cast
        rw [(emod_two_one_iff w.re).1 hwpar.1, (emod_two_zero_iff w.im).1 hwpar.2,
          (emod_two_one_iff u).1 hz_par.1, (emod_two_zero_iff v).1 hz_par.2]; decide
      rw [Int.dvd_iff_emod_eq_zero, emod_two_zero_iff]; push_cast
      rw [hk0, (emod_two_zero_iff r0).1 hr0_mod2, (emod_two_one_iff l).1 hl_odd]; decide
    have hk_d : (d : ℤ) ∣ k - r0 * l := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast; rw [hr0_modd]
      have hwtd : (w.im : ZMod d) = (t : ZMod d) * (w.re : ZMod d) := by
        have hdvd : (d : ℤ) ∣ w.im - (t : ℤ) * w.re := Int.dvd_of_emod_eq_zero hwt
        have hz0 : ((w.im - (t : ℤ) * w.re : ℤ) : ZMod d) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hdvd
        push_cast at hz0; exact sub_eq_zero.1 hz0
      have ht2 : (t : ZMod d) ^ 2 + 1 = 0 := by
        rw [← Nat.cast_one, ← Nat.cast_pow, ← Nat.cast_add, ZMod.natCast_eq_zero_iff]
        exact Nat.dvd_of_mod_eq_zero htsq
      have hlc : (l : ZMod d) = (w.re : ZMod d) * (u : ZMod d) - (w.im : ZMod d) * (v : ZMod d) := by
        have := congrArg (Int.cast (R := ZMod d)) hl_eq.symm; simpa using this
      have hkc : (k : ZMod d) = (w.re : ZMod d) * (v : ZMod d) + (w.im : ZMod d) * (u : ZMod d) := by
        have := congrArg (Int.cast (R := ZMod d)) hk_eq.symm; simpa using this
      rw [hkc, hlc, hwtd]; linear_combination (w.re : ZMod d) * (v : ZMod d) * ht2
    have hk_N : (N : ℤ) ∣ k - r0 * l := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast; rw [hr0_modN]
      have hcomb : u * l + v * k = (N : ℤ) * w.re := by rw [← hl_eq, ← hk_eq, hN_eq]; ring
      have hcombZ : (u : ZMod N) * (l : ZMod N) + (v : ZMod N) * (k : ZMod N) = 0 := by
        have := congrArg (Int.cast (R := ZMod N)) hcomb
        push_cast at this; rw [ZMod.natCast_self, zero_mul] at this; exact this
      have hmul : (v : ZMod N) * ((k : ZMod N) - (sz : ZMod N) * (l : ZMod N)) = 0 := by
        linear_combination hcombZ - (l : ZMod N) * hsz_mod
      calc (k : ZMod N) - (sz : ZMod N) * (l : ZMod N)
          = (↑hvZ_unit.unit⁻¹ : ZMod N) * ((v : ZMod N) * ((k : ZMod N) - (sz : ZMod N) * (l : ZMod N))) := by
            linear_combination -((k : ZMod N) - (sz : ZMod N) * (l : ZMod N)) * hv_inv
        _ = 0 := by rw [hmul, mul_zero]
    have hq_dvd : (q : ℤ) ∣ k - r0 * l := by
      have h2d : ((2 * d : ℕ) : ℤ) ∣ k - r0 * l := by
        have hc : IsCoprime ((2 : ℕ) : ℤ) (d : ℤ) :=
          Int.isCoprime_iff_gcd_eq_one.2 (by rw [Int.gcd_natCast_natCast]; exact hcop_2d)
        simpa [Nat.cast_mul] using hc.mul_dvd hk_2 hk_d
      have hc2 : IsCoprime ((2 * d : ℕ) : ℤ) (N : ℤ) :=
        Int.isCoprime_iff_gcd_eq_one.2 (by rw [Int.gcd_natCast_natCast]; exact hcop_2d_N)
      simpa [q, Nat.cast_mul] using hc2.mul_dvd h2d hk_N
    refine ⟨hsq_le, hl_odd, ?_⟩
    exact Int.emod_eq_emod_iff_emod_sub_eq_zero.2 (Int.emod_eq_zero_of_dvd hq_dvd)
  · rintro ⟨hsq_le, hl_odd, hk_mod⟩
    have hq_dvd : (q : ℤ) ∣ k - r0 * l := Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.1 hk_mod)
    have hk_2 : (2 : ℤ) ∣ k - r0 * l := dvd_trans (by exact_mod_cast (dvd_mul_of_dvd_left (dvd_mul_right 2 d) N)) hq_dvd
    have hk_d : (d : ℤ) ∣ k - r0 * l := dvd_trans (by exact_mod_cast (dvd_mul_of_dvd_left (dvd_mul_left d 2) N)) hq_dvd
    have hk_N : (N : ℤ) ∣ k - r0 * l := dvd_trans (by exact_mod_cast (dvd_mul_left N (2 * d))) hq_dvd
    have hdvd_a : (N : ℤ) ∣ u * l + v * k := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast
      have hkz : (k : ZMod N) = (sz : ZMod N) * (l : ZMod N) := by
        have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hk_N
        push_cast at h0; rw [hr0_modN] at h0; exact sub_eq_zero.1 h0
      rw [hkz]; linear_combination (l : ZMod N) * hsz_mod
    have hdvd_b : (N : ℤ) ∣ u * k - v * l := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast
      have ha0 : (u : ZMod N) * (l : ZMod N) + (v : ZMod N) * (k : ZMod N) = 0 := by
        simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hdvd_a
      have hNc : (u : ZMod N) ^ 2 + (v : ZMod N) ^ 2 = 0 := by
        have := congrArg (Int.cast (R := ZMod N)) hN_eq.symm
        push_cast at this; rwa [ZMod.natCast_self] at this
      have hmul : (u : ZMod N) * ((u : ZMod N) * (k : ZMod N) - (v : ZMod N) * (l : ZMod N)) = 0 := by
        linear_combination (k : ZMod N) * hNc - (v : ZMod N) * ha0
      calc (u : ZMod N) * (k : ZMod N) - (v : ZMod N) * (l : ZMod N)
          = (↑huZ_unit.unit⁻¹ : ZMod N) * ((u : ZMod N) * ((u : ZMod N) * (k : ZMod N) - (v : ZMod N) * (l : ZMod N))) := by
            linear_combination -((u : ZMod N) * (k : ZMod N) - (v : ZMod N) * (l : ZMod N)) * hu_inv
        _ = 0 := by rw [hmul, mul_zero]
    let a : ℤ := (u * l + v * k) / (N : ℤ)
    let b : ℤ := (u * k - v * l) / (N : ℤ)
    have hNa : (N : ℤ) * a = u * l + v * k := Int.mul_ediv_cancel' hdvd_a
    have hNb : (N : ℤ) * b = u * k - v * l := Int.mul_ediv_cancel' hdvd_b
    let w : GaussianInt := ⟨a, b⟩
    have hwl : (w * z).re = l := by
      have h1 : (N : ℤ) * (a * u - b * v) = (N : ℤ) * l := by
        calc (N : ℤ) * (a * u - b * v) = ((N : ℤ) * a) * u - ((N : ℤ) * b) * v := by ring
          _ = (u * l + v * k) * u - (u * k - v * l) * v := by rw [hNa, hNb]
          _ = (u ^ 2 + v ^ 2) * l := by ring
          _ = (N : ℤ) * l := by rw [← hN_eq]
      have h2 : a * u - b * v = l := Int.eq_of_mul_eq_mul_left (by omega : (N : ℤ) ≠ 0) h1
      rw [sgmul_re]; exact h2
    have hwk : (w * z).im = k := by
      have h1 : (N : ℤ) * (a * v + b * u) = (N : ℤ) * k := by
        calc (N : ℤ) * (a * v + b * u) = ((N : ℤ) * a) * v + ((N : ℤ) * b) * u := by ring
          _ = (u * l + v * k) * v + (u * k - v * l) * u := by rw [hNa, hNb]
          _ = (u ^ 2 + v ^ 2) * k := by ring
          _ = (N : ℤ) * k := by rw [← hN_eq]
      have h2 : a * v + b * u = k := Int.eq_of_mul_eq_mul_left (by omega : (N : ℤ) ≠ 0) h1
      rw [sgmul_im]; exact h2
    have hwn : gnorm w ≤ M := by
      have hsq : (gnorm w : ℤ) * (N : ℤ) = l ^ 2 + k ^ 2 := by
        rw [gnorm_eq_int w, hN_eq]; dsimp only [w]
        have h1 : a * u - b * v = l := by simpa [w] using (sgmul_re w z).symm.trans hwl
        have h2 : a * v + b * u = k := by simpa [w] using (sgmul_im w z).symm.trans hwk
        rw [← h1, ← h2]; ring
      have hleZ : (gnorm w : ℤ) * (N : ℤ) ≤ (M : ℤ) * (N : ℤ) := by rw [hsq]; exact_mod_cast hsq_le
      have hleN : gnorm w * N ≤ M * N := by exact_mod_cast hleZ
      exact Nat.le_of_mul_le_mul_right hleN hN_pos
    have hwoe : (2 : GaussianInt) ∣ w - 1 := by
      rw [two_dvd_sub_one_iff]; dsimp only [w]
      have hk0 : (k : ZMod 2) = 0 := by
        have h1 : ((k - r0 * l : ℤ) : ZMod 2) = 0 := (emod_two_zero_iff _).1 (Int.emod_eq_zero_of_dvd hk_2)
        push_cast at h1; rw [(emod_two_zero_iff r0).1 hr0_mod2, zero_mul, sub_zero] at h1; exact h1
      have hN2 : (N : ZMod 2) = 1 := by
        have := (emod_two_one_iff (N : ℤ)).1 (by exact_mod_cast hN_odd)
        simpa using this
      have ha1 : a % 2 = 1 := by
        rw [emod_two_one_iff]
        have h := congrArg (Int.cast (R := ZMod 2)) hNa
        push_cast at h
        rw [hN2, one_mul, (emod_two_one_iff u).1 hz_par.1, (emod_two_zero_iff v).1 hz_par.2,
          (emod_two_one_iff l).1 hl_odd, hk0] at h
        simpa using h
      have hb0 : b % 2 = 0 := by
        rw [emod_two_zero_iff]
        have h := congrArg (Int.cast (R := ZMod 2)) hNb
        push_cast at h
        rw [hN2, one_mul, (emod_two_one_iff u).1 hz_par.1, (emod_two_zero_iff v).1 hz_par.2,
          (emod_two_one_iff l).1 hl_odd, hk0] at h
        simpa using h
      exact ⟨ha1, hb0⟩
    have hwt : (w.im - (t : ℤ) * w.re) % (d : ℤ) = 0 := by
      rw [← Int.dvd_iff_emod_eq_zero, ← ZMod.intCast_zmod_eq_zero_iff_dvd]; dsimp only [w]; push_cast
      have hNu : IsUnit (N : ZMod d) := (ZMod.isUnit_iff_coprime N d).2 hcop_dz.symm
      have hN_inv : (N : ZMod d) * (↑hNu.unit⁻¹ : ZMod d) = 1 := by
        have h1 : (hNu.unit : ZMod d) * (↑hNu.unit⁻¹ : ZMod d) = 1 := by
          rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
        rwa [hNu.unit_spec] at h1
      have hkd : (k : ZMod d) = (t : ZMod d) * (l : ZMod d) := by
        have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hk_d
        push_cast at h0; rw [hr0_modd] at h0; exact sub_eq_zero.1 h0
      have ht2 : (t : ZMod d) ^ 2 + 1 = 0 := by
        rw [← Nat.cast_one, ← Nat.cast_pow, ← Nat.cast_add, ZMod.natCast_eq_zero_iff]
        exact Nat.dvd_of_mod_eq_zero htsq
      have hNaZ : (N : ZMod d) * (a : ZMod d) = (u : ZMod d) * (l : ZMod d) + (v : ZMod d) * (k : ZMod d) := by
        have := congrArg (Int.cast (R := ZMod d)) hNa; simpa using this
      have hNbZ : (N : ZMod d) * (b : ZMod d) = (u : ZMod d) * (k : ZMod d) - (v : ZMod d) * (l : ZMod d) := by
        have := congrArg (Int.cast (R := ZMod d)) hNb; simpa using this
      have hmul0 : (N : ZMod d) * ((b : ZMod d) - (t : ZMod d) * (a : ZMod d)) = 0 := by
        calc (N : ZMod d) * ((b : ZMod d) - (t : ZMod d) * (a : ZMod d))
            = (N : ZMod d) * (b : ZMod d) - (t : ZMod d) * ((N : ZMod d) * (a : ZMod d)) := by ring
          _ = ((u : ZMod d) * (k : ZMod d) - (v : ZMod d) * (l : ZMod d)) -
              (t : ZMod d) * ((u : ZMod d) * (l : ZMod d) + (v : ZMod d) * (k : ZMod d)) := by rw [hNaZ, hNbZ]
          _ = 0 := by rw [hkd]; linear_combination -(l : ZMod d) * (v : ZMod d) * ht2
      calc (b : ZMod d) - (t : ZMod d) * (a : ZMod d)
          = (↑hNu.unit⁻¹ : ZMod d) * ((N : ZMod d) * ((b : ZMod d) - (t : ZMod d) * (a : ZMod d))) := by
            linear_combination -((b : ZMod d) - (t : ZMod d) * (a : ZMod d)) * hN_inv
        _ = 0 := by rw [hmul0, mul_zero]
    exact ⟨w, Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨mem_gBall.2 hwn, hwoe⟩, hwt⟩, hwl, hwk⟩

/-- Single-`z` linear congruence asymptotic for `∑_{w ∈ oddEvenBall M, w.im ≡ t w.re (mod d)} Λ(|Re(w z)|)`:
main term `(π / 2) * M / d`, error `O(M^{3/4} (log (M N))^2 / (d N^{1/4}) + √(M N) * log(M N))`! -/
theorem single_z_congruence_asymp :
    ∃ C : ℝ, 0 < C ∧ ∀ (M d t : ℕ) (z : GaussianInt),
      16 ≤ M → IsGoodModulus d → t < d → (t ^ 2 + 1) % d = 0 →
      Nat.Prime (gnorm z) → (2 : GaussianInt) ∣ z - 1 → 5 ≤ gnorm z → Nat.Coprime d (gnorm z) →
      |(∑ w ∈ (oddEvenBall M).filter (fun w => (w.im - (t : ℤ) * w.re) % (d : ℤ) = 0),
          vonMangoldt (w * z).re.natAbs) -
        (Real.pi / 2) * (M : ℝ) / (d : ℝ)| ≤
        C * ((M : ℝ) ^ (3 / 4 : ℝ) * (Real.log ((M * gnorm z : ℕ) : ℝ)) ^ 2 /
              ((d : ℝ) * (gnorm z : ℝ) ^ (1 / 4 : ℝ)) +
            Real.sqrt ((M * gnorm z : ℕ) : ℝ) * Real.log ((M * gnorm z : ℕ) : ℝ)) := by
  obtain ⟨Csq, hCsq, hsqrt⟩ := sum_odd_vonMangoldt_sqrt_asymp
  refine ⟨2 * Csq + 20, by positivity, fun M d t z hM hd ht htsq hz_pr hz_oe hz5 hcop_dz => ?_⟩
  set N : ℕ := gnorm z
  set X : ℕ := M * N
  have hN_pos : 0 < N := by omega
  have hX16 : 16 ≤ X := by dsimp only [X]; nlinarith [hM, hz5]
  have hd1 : 1 ≤ d := hd.1
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hN_real : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
  have hd_real : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  set q : ℕ := 2 * d * N
  have hq_pos : 1 ≤ q := by dsimp only [q]; nlinarith [hd1, hN_pos]
  obtain ⟨r0, hiff⟩ := single_z_congruence_exists_r0 M d t z hd ht htsq hz_pr hz_oe hz5 hcop_dz
  set W := (oddEvenBall M).filter (fun w => (w.im - (t : ℤ) * w.re) % (d : ℤ) = 0)
  set L : ℕ := Nat.sqrt X
  have hsum_eq : ∑ w ∈ W, vonMangoldt (w * z).re.natAbs =
      ∑ l ∈ (Finset.Icc 1 L).filter (fun l => l % 2 = 1),
        vonMangoldt l * ((((Finset.Icc (-⌊Real.sqrt ((X : ℝ) - (l : ℝ) ^ 2)⌋)
            ⌊Real.sqrt ((X : ℝ) - (l : ℝ) ^ 2)⌋).filter
            (fun k : ℤ => k % (q : ℤ) = (r0 * (l : ℤ)) % (q : ℤ))).card : ℝ) +
          (((Finset.Icc (-⌊Real.sqrt ((X : ℝ) - (l : ℝ) ^ 2)⌋)
            ⌊Real.sqrt ((X : ℝ) - (l : ℝ) ^ 2)⌋).filter
            (fun k : ℤ => k % (q : ℤ) = (r0 * (-(l : ℤ))) % (q : ℤ))).card : ℝ)) := by
    have hfiber : ∑ w ∈ W, vonMangoldt (w * z).re.natAbs =
        ∑ l ∈ (Finset.Icc 1 L).filter (fun l => l % 2 = 1),
          ∑ w ∈ W.filter (fun w => (w * z).re.natAbs = l), vonMangoldt l := by
      have hrew : ∑ l ∈ (Finset.Icc 1 L).filter (fun l => l % 2 = 1),
            ∑ w ∈ W.filter (fun w => (w * z).re.natAbs = l), vonMangoldt l =
          ∑ l ∈ (Finset.Icc 1 L).filter (fun l => l % 2 = 1),
            ∑ w ∈ W.filter (fun w => (w * z).re.natAbs = l), vonMangoldt (w * z).re.natAbs :=
        Finset.sum_congr rfl fun l _ =>
          Finset.sum_congr rfl fun w hw => by rw [(Finset.mem_filter.1 hw).2]
      rw [hrew, ← Finset.sum_biUnion]
      · refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext w; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_Icc]
        constructor
        · intro hw
          have h := (hiff (w * z).re (w * z).im).1 ⟨w, hw, rfl, rfl⟩
          have h1 : 1 ≤ (w * z).re.natAbs := by omega
          have hsq : (w * z).re.natAbs * (w * z).re.natAbs ≤ X := by
            have : ((w * z).re.natAbs : ℤ) ^ 2 ≤ (X : ℤ) := by
              rw [Int.natAbs_sq]; nlinarith [h.1]
            have hnat : (w * z).re.natAbs ^ 2 ≤ X := by exact_mod_cast this
            rwa [sq] at hnat
          refine ⟨(w * z).re.natAbs, ⟨⟨h1, Nat.le_sqrt.2 hsq⟩, by omega⟩, hw, rfl⟩
        · rintro ⟨_, _, hw, _⟩; exact hw
      · intro l1 _ l2 _ hne
        change Disjoint _ _; rw [Finset.disjoint_left]; intro w hw1 hw2
        exact hne ((Finset.mem_filter.1 hw1).2.symm.trans (Finset.mem_filter.1 hw2).2)
    rw [hfiber]
    refine Finset.sum_congr rfl fun l hl => ?_
    rcases Finset.mem_filter.1 hl with ⟨hlIcc, hlodd⟩
    rcases Finset.mem_Icc.1 hlIcc with ⟨hl1, hlL⟩
    have hl2_le : l ^ 2 ≤ X := by rw [sq]; exact Nat.le_sqrt.1 hlL
    set R : ℝ := Real.sqrt ((X : ℝ) - (l : ℝ) ^ 2)
    have hRnn : 0 ≤ R := Real.sqrt_nonneg _
    have hk_iff : ∀ k : ℤ, (l : ℤ) ^ 2 + k ^ 2 ≤ (X : ℤ) ↔ k ∈ Finset.Icc (-⌊R⌋) ⌊R⌋ := by
      intro k
      rw [Finset.mem_Icc]
      have hRsq : R ^ 2 = (X : ℝ) - (l : ℝ) ^ 2 := Real.sq_sqrt (by
        have : ((l ^ 2 : ℕ) : ℝ) ≤ (X : ℝ) := by exact_mod_cast hl2_le
        simpa using sub_nonneg.2 this)
      constructor
      · intro hle
        have hkr : |(k : ℝ)| ≤ R := by
          rw [← sq_le_sq₀ (abs_nonneg _) hRnn, sq_abs, hRsq]
          have hR'' : (l : ℝ) ^ 2 + (k : ℝ) ^ 2 ≤ (X : ℝ) := by exact_mod_cast hle
          linarith
        have hab := abs_le.1 hkr
        have h2 : k ≤ ⌊R⌋ := Int.le_floor.2 hab.2
        have h1 : -k ≤ ⌊R⌋ := Int.le_floor.2 (by rw [Int.cast_neg]; linarith)
        omega
      · rintro ⟨h1, h2⟩
        have habs : |(k : ℝ)| ≤ R := by
          rw [abs_le]
          have hfl : (⌊R⌋ : ℝ) ≤ R := Int.floor_le R
          have hk1 : (-(⌊R⌋ : ℤ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast h1
          have hk2 : (k : ℝ) ≤ (⌊R⌋ : ℝ) := by exact_mod_cast h2
          push_cast at hk1; constructor <;> linarith
        have hsq : (k : ℝ) ^ 2 ≤ R ^ 2 := by
          rw [← sq_abs (k : ℝ)]; exact pow_le_pow_left₀ (abs_nonneg _) habs 2
        rw [hRsq] at hsq
        have : (l : ℝ) ^ 2 + (k : ℝ) ^ 2 ≤ (X : ℝ) := by linarith
        exact_mod_cast this
    have hsplit_pm : (W.filter (fun w => (w * z).re.natAbs = l)).card =
        ((Finset.Icc (-⌊R⌋) ⌊R⌋).filter (fun k : ℤ => k % (q : ℤ) = (r0 * (l : ℤ)) % (q : ℤ))).card +
        ((Finset.Icc (-⌊R⌋) ⌊R⌋).filter (fun k : ℤ => k % (q : ℤ) = (r0 * (-(l : ℤ))) % (q : ℤ))).card := by
      set Wp := W.filter (fun w => (w * z).re = (l : ℤ))
      set Wm := W.filter (fun w => (w * z).re = -(l : ℤ))
      have hunion : W.filter (fun w => (w * z).re.natAbs = l) = Wp ∪ Wm := by
        ext w; simp only [Wp, Wm, Finset.mem_filter, Finset.mem_union]
        constructor
        · rintro ⟨hw, ha⟩
          rcases Int.natAbs_eq (w * z).re with h | h <;> rw [ha] at h
          · left; exact ⟨hw, h⟩
          · right; exact ⟨hw, h⟩
        · rintro (⟨hw, h⟩ | ⟨hw, h⟩) <;> refine ⟨hw, ?_⟩ <;> simp [h]
      have hdisj : Disjoint Wp Wm := by
        rw [Finset.disjoint_left]; intro w h1 h2
        have e1 := (Finset.mem_filter.1 h1).2; have e2 := (Finset.mem_filter.1 h2).2
        omega
      have hcard_p : Wp.card = ((Finset.Icc (-⌊R⌋) ⌊R⌋).filter (fun k : ℤ => k % (q : ℤ) = (r0 * (l : ℤ)) % (q : ℤ))).card := by
        refine Finset.card_bij (fun w _ => (w * z).im) ?_ ?_ ?_
        · intro w hw
          rcases Finset.mem_filter.1 hw with ⟨hwW, hre⟩
          have h := (hiff (l : ℤ) (w * z).im).1 ⟨w, hwW, hre, rfl⟩
          exact Finset.mem_filter.2 ⟨(hk_iff _).1 h.1, h.2.2⟩
        · intro w1 hw1 w2 hw2 him
          have hre1 := (Finset.mem_filter.1 hw1).2; have hre2 := (Finset.mem_filter.1 hw2).2
          have hmul : w1 * z = w2 * z := by ext <;> [exact hre1.trans hre2.symm; exact him]
          exact mul_right_cancel₀ ((gnorm_pos_iff z).1 hN_pos) hmul
        · intro k hk
          rcases Finset.mem_filter.1 hk with ⟨hkIcc, hkmod⟩
          obtain ⟨w, hwW, hre, him⟩ := (hiff (l : ℤ) k).2 ⟨(hk_iff k).2 hkIcc, by omega, hkmod⟩
          exact ⟨w, Finset.mem_filter.2 ⟨hwW, hre⟩, him⟩
      have hcard_m : Wm.card = ((Finset.Icc (-⌊R⌋) ⌊R⌋).filter (fun k : ℤ => k % (q : ℤ) = (r0 * (-(l : ℤ))) % (q : ℤ))).card := by
        refine Finset.card_bij (fun w _ => (w * z).im) ?_ ?_ ?_
        · intro w hw
          rcases Finset.mem_filter.1 hw with ⟨hwW, hre⟩
          have h := (hiff (-(l : ℤ)) (w * z).im).1 ⟨w, hwW, hre, rfl⟩
          have hsq : (l : ℤ) ^ 2 + (w * z).im ^ 2 ≤ (X : ℤ) := by
            have h1 := h.1; rw [neg_sq] at h1; exact h1
          exact Finset.mem_filter.2 ⟨(hk_iff _).1 hsq, h.2.2⟩
        · intro w1 hw1 w2 hw2 him
          have hre1 := (Finset.mem_filter.1 hw1).2; have hre2 := (Finset.mem_filter.1 hw2).2
          have hmul : w1 * z = w2 * z := by ext <;> [exact hre1.trans hre2.symm; exact him]
          exact mul_right_cancel₀ ((gnorm_pos_iff z).1 hN_pos) hmul
        · intro k hk
          rcases Finset.mem_filter.1 hk with ⟨hkIcc, hkmod⟩
          have hsq : (-(l : ℤ)) ^ 2 + k ^ 2 ≤ (X : ℤ) := by simpa [neg_sq] using (hk_iff k).2 hkIcc
          obtain ⟨w, hwW, hre, him⟩ := (hiff (-(l : ℤ)) k).2 ⟨hsq, by omega, hkmod⟩
          exact ⟨w, Finset.mem_filter.2 ⟨hwW, hre⟩, him⟩
      rw [hunion, Finset.card_union_of_disjoint hdisj, hcard_p, hcard_m]
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm, hsplit_pm, Nat.cast_add]
  rw [hsum_eq]
  set Ls := (Finset.Icc 1 L).filter (fun l => l % 2 = 1)
  have hmain_id : (Real.pi / 2) * (M : ℝ) / (d : ℝ) = (2 / ((d : ℝ) * (N : ℝ))) * ((Real.pi / 4) * (X : ℝ)) := by
    have hX_eq : (X : ℝ) = (M : ℝ) * (N : ℝ) := by exact_mod_cast rfl
    rw [hX_eq]; field_simp [hd_real.ne', hN_real.ne']; ring
  have hq_cast : (q : ℝ) = 2 * (d : ℝ) * (N : ℝ) := by dsimp only [q]; push_cast; ring
  have hstep1 : |(∑ l ∈ Ls, vonMangoldt l * ((((Finset.Icc (-⌊Real.sqrt ((X : ℝ) - (l : ℝ) ^ 2)⌋)
        ⌊Real.sqrt ((X : ℝ) - (l : ℝ) ^ 2)⌋).filter
        (fun k : ℤ => k % (q : ℤ) = (r0 * (l : ℤ)) % (q : ℤ))).card : ℝ) +
      (((Finset.Icc (-⌊Real.sqrt ((X : ℝ) - (l : ℝ) ^ 2)⌋)
        ⌊Real.sqrt ((X : ℝ) - (l : ℝ) ^ 2)⌋).filter
        (fun k : ℤ => k % (q : ℤ) = (r0 * (-(l : ℤ))) % (q : ℤ))).card : ℝ))) -
      (2 / ((d : ℝ) * (N : ℝ))) * ∑ l ∈ Ls, vonMangoldt l * Real.sqrt ((X : ℝ) - (l : ℝ) ^ 2)| ≤
      6 * Real.sqrt (X : ℝ) * Real.log (X : ℝ) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    calc _ ≤ ∑ l ∈ Ls, |vonMangoldt l * (((((Finset.Icc (-⌊Real.sqrt ((X : ℝ) - (l : ℝ) ^ 2)⌋)
                ⌊Real.sqrt ((X : ℝ) - (l : ℝ) ^ 2)⌋).filter
                (fun k : ℤ => k % (q : ℤ) = (r0 * (l : ℤ)) % (q : ℤ))).card : ℝ) +
              (((Finset.Icc (-⌊Real.sqrt ((X : ℝ) - (l : ℝ) ^ 2)⌋)
                ⌊Real.sqrt ((X : ℝ) - (l : ℝ) ^ 2)⌋).filter
                (fun k : ℤ => k % (q : ℤ) = (r0 * (-(l : ℤ))) % (q : ℤ))).card : ℝ)) -
              4 * Real.sqrt ((X : ℝ) - (l : ℝ) ^ 2) / (q : ℝ))| := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_)
            have heq : 2 / ((d : ℝ) * (N : ℝ)) * (vonMangoldt l * Real.sqrt ((X : ℝ) - (l : ℝ) ^ 2)) =
                vonMangoldt l * (4 * Real.sqrt ((X : ℝ) - (l : ℝ) ^ 2) / (q : ℝ)) := by
              rw [hq_cast]; field_simp [hd_real.ne', hN_real.ne']; ring
            rw [heq, ← mul_sub]
      _ ≤ ∑ l ∈ Ls, vonMangoldt l * 6 := by
            refine Finset.sum_le_sum fun l _ => ?_
            rw [abs_mul, abs_of_nonneg vonMangoldt_nonneg]
            refine mul_le_mul_of_nonneg_left ?_ vonMangoldt_nonneg
            have h1 := card_Icc_int_mod_approx (Real.sqrt ((X : ℝ) - (l : ℝ) ^ 2)) (Real.sqrt_nonneg _) q hq_pos (r0 * (l : ℤ))
            have h2 := card_Icc_int_mod_approx (Real.sqrt ((X : ℝ) - (l : ℝ) ^ 2)) (Real.sqrt_nonneg _) q hq_pos (r0 * (-(l : ℤ)))
            have hsub : ∀ a b c : ℝ, (a + b) - 2 * c = (a - c) + (b - c) := fun _ _ _ => by ring
            have h4 : 4 * Real.sqrt ((X : ℝ) - (l : ℝ) ^ 2) / (q : ℝ) = 2 * (2 * Real.sqrt ((X : ℝ) - (l : ℝ) ^ 2) / (q : ℝ)) := by ring
            rw [h4, hsub]
            exact (abs_add_le _ _).trans (by linarith)
      _ ≤ 6 * Real.sqrt (X : ℝ) * Real.log (X : ℝ) := by
            rw [← Finset.sum_mul]
            have hsum_von : ∑ l ∈ Ls, vonMangoldt l ≤ Real.sqrt (X : ℝ) * Real.log (X : ℝ) := by
              calc ∑ l ∈ Ls, vonMangoldt l ≤ ∑ l ∈ Finset.Icc 1 L, vonMangoldt l :=
                    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => vonMangoldt_nonneg
                _ ≤ ∑ _l ∈ Finset.Icc 1 L, Real.log (X : ℝ) := by
                    refine Finset.sum_le_sum fun l hl => ?_
                    rcases Finset.mem_Icc.1 hl with ⟨hl1, hlL⟩
                    exact vonMangoldt_le_log.trans (Real.log_le_log (by exact_mod_cast hl1)
                      (by exact_mod_cast (hlL.trans (Nat.sqrt_le_self X))))
                _ = (L : ℝ) * Real.log (X : ℝ) := by
                    rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
                _ ≤ Real.sqrt (X : ℝ) * Real.log (X : ℝ) := by
                    refine mul_le_mul_of_nonneg_right ?_ (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X)))
                    rw [Real.le_sqrt (by positivity) hX_pos.le, sq]; exact_mod_cast Nat.sqrt_le X
            linarith
  have hstep2 : |(2 / ((d : ℝ) * (N : ℝ))) * ∑ l ∈ Ls, vonMangoldt l * Real.sqrt ((X : ℝ) - (l : ℝ) ^ 2) -
      (2 / ((d : ℝ) * (N : ℝ))) * ((Real.pi / 4) * (X : ℝ))| ≤
      (2 * Csq) * ((M : ℝ) ^ (3 / 4 : ℝ) * (Real.log (X : ℝ)) ^ 2 / ((d : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ))) := by
    rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
    have hsq := hsqrt X hX16
    have hexp : (2 / ((d : ℝ) * (N : ℝ))) * (Csq * (X : ℝ) ^ (3 / 4 : ℝ) * (Real.log (X : ℝ)) ^ 2) =
        (2 * Csq) * ((M : ℝ) ^ (3 / 4 : ℝ) * (Real.log (X : ℝ)) ^ 2 / ((d : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ))) := by
      have hX_eq : (X : ℝ) = (M : ℝ) * (N : ℝ) := by exact_mod_cast rfl
      have hN14 : (N : ℝ) ^ (1 / 4 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hN_real _).ne'
      have hdiv : (N : ℝ) ^ (3 / 4 : ℝ) / (N : ℝ) = 1 / (N : ℝ) ^ (1 / 4 : ℝ) := by
        rw [div_eq_div_iff hN_real.ne' hN14, one_mul, ← Real.rpow_add hN_real]; norm_num
      rw [hX_eq, Real.mul_rpow hM_pos.le hN_real.le]
      calc (2 / ((d : ℝ) * (N : ℝ))) * (Csq * ((M : ℝ) ^ (3 / 4 : ℝ) * (N : ℝ) ^ (3 / 4 : ℝ)) * (Real.log ((M : ℝ) * (N : ℝ))) ^ 2)
          = (2 * Csq) * ((M : ℝ) ^ (3 / 4 : ℝ) * (Real.log ((M : ℝ) * (N : ℝ))) ^ 2 / (d : ℝ)) * ((N : ℝ) ^ (3 / 4 : ℝ) / (N : ℝ)) := by ring
        _ = (2 * Csq) * ((M : ℝ) ^ (3 / 4 : ℝ) * (Real.log ((M : ℝ) * (N : ℝ))) ^ 2 / (d : ℝ)) * (1 / (N : ℝ) ^ (1 / 4 : ℝ)) := by rw [hdiv]
        _ = (2 * Csq) * ((M : ℝ) ^ (3 / 4 : ℝ) * (Real.log ((M : ℝ) * (N : ℝ))) ^ 2 / ((d : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ))) := by ring
    exact (mul_le_mul_of_nonneg_left hsq (by positivity)).trans_eq hexp
  rw [hmain_id]
  have htri := (abs_sub_le _ ((2 / ((d : ℝ) * (N : ℝ))) * ∑ l ∈ Ls, vonMangoldt l * Real.sqrt ((X : ℝ) - (l : ℝ) ^ 2)) _).trans
    (add_le_add hstep1 hstep2)
  have hnn1 : 0 ≤ (M : ℝ) ^ (3 / 4 : ℝ) * (Real.log (X : ℝ)) ^ 2 / ((d : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ)) := by positivity
  have hnn2 : 0 ≤ Real.sqrt (X : ℝ) * Real.log (X : ℝ) := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ (X : ℝ) by exact_mod_cast (by omega : 1 ≤ X)); positivity
  nlinarith [hCsq]

end

end FouvryIwaniec1997
