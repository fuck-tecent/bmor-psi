import Conjectures.Goldbach.Maynard2025UniformApAndPascadiSmooth5over8.WattSmoothSieve
import Conjectures.Goldbach.Maynard2025UniformApAndPascadiSmooth5over8.Part2Smooth

/-!
`Part2WattShift`: Rational-phase-twisted (`e(b * m / r_nat)`) smooth Watt / Pascadi exceptional
Maass large sieve on `Γ₀(q.1 * q.2)` averaged over `q ∈ Qset ⊆ [R₀, 2 R₀] × [S₀, 2 S₀]`.

Extends `PascadiTwf.Watt.watt_smooth_sieve_discrete` to the linear-phase-twisted smooth sequence
`m ↦ W (m : ℝ) * crossCuspExp ((b : ℝ) * (m : ℝ) / (r_nat : ℝ))` (`1 ≤ r_nat ≤ Q_lev`, `b : ℤ`),
yielding:
```
  ∑ q ∈ Qset, ∫ i, Y₁^(2 * a q i) *
      ‖∑ m ∈ Icc 1 ⌊2 * M⌋₊, W m * e(b * m / r_nat) * B q i m‖^2 ∂(μd q 0)
    ≤ C * K^2 * Q_lev^δ * (Q_lev + r_nat * M + r_nat^2 * Y₁) * M
```
Pure standard axioms (`comm_closure` unchanged).
-/

noncomputable section

namespace MaynardPascadi.Part2WattShift

open Finset Filter MeasureTheory Set
open scoped UpperHalfPlane ComplexConjugate BigOperators ContDiff Topology
open Goldbach.Dyadic2k.HighModulus
open Goldbach.Dyadic2k.HighModulus.BilateralLocal
open Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson
open Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson.Window
open PascadiTwf.Exc
open PascadiTwf.Sparse
open PascadiTwf.Weighted
open PascadiTwf.Watt
open MaynardPascadi.Smooth

/-! ### 1. Shifted centered representatives modulo `r_nat * q` -/

private theorem natAbs_cast_real (z : ℤ) : (z.natAbs : ℝ) = |(z : ℝ)| := by
  rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]

/-- Centered representative of `(r_nat * u - b * q) mod (r_nat * q)` in `(-r_nat * q / 2, r_nat * q / 2]`. -/
def shiftRepMinus (q r_nat : ℕ) [NeZero q] (b : ℤ) (u : (ZMod q)ˣ) : ℤ :=
  centered (r_nat * q)
    ((((r_nat : ℤ) * ((u : ZMod q).val : ℤ) - b * (q : ℤ)) % ((r_nat * q : ℕ) : ℤ)).toNat)

/-- Centered representative of `(r_nat * u⁻¹ + b * q) mod (r_nat * q)` in `(-r_nat * q / 2, r_nat * q / 2]`. -/
def shiftRepPlus (q r_nat : ℕ) [NeZero q] (b : ℤ) (u : (ZMod q)ˣ) : ℤ :=
  centered (r_nat * q)
    ((((r_nat : ℤ) * (((u⁻¹ : (ZMod q)ˣ) : ZMod q).val : ℤ) + b * (q : ℤ)) % ((r_nat * q : ℕ) : ℤ)).toNat)

private theorem toNat_emod_lt {n : ℕ} (hn : 0 < n) (z : ℤ) :
    (z % (n : ℤ)).toNat < n := by
  have hnn : 0 ≤ z % (n : ℤ) := Int.emod_nonneg z (by positivity)
  have hlt : z % (n : ℤ) < (n : ℤ) := Int.emod_lt_of_pos z (by positivity)
  omega

private theorem cast_toNat_emod_modEq {n : ℕ} (hn : 0 < n) (z : ℤ) :
    (((z % (n : ℤ)).toNat : ℕ) : ℤ) ≡ z [ZMOD (n : ℤ)] := by
  have hnn : 0 ≤ z % (n : ℤ) := Int.emod_nonneg z (by positivity)
  rw [Int.toNat_of_nonneg hnn]
  exact Int.mod_modEq z (n : ℤ)

theorem shiftRepMinus_modEq {q r_nat : ℕ} [NeZero q] (hr : 1 ≤ r_nat) (b : ℤ) (u : (ZMod q)ˣ) :
    shiftRepMinus q r_nat b u ≡ (r_nat : ℤ) * ((u : ZMod q).val : ℤ) - b * (q : ℤ)
      [ZMOD ((r_nat * q : ℕ) : ℤ)] := by
  have hpos : 0 < r_nat * q := Nat.mul_pos hr (NeZero.pos q)
  unfold shiftRepMinus
  exact (centered_modEq (r_nat * q) _).trans (cast_toNat_emod_modEq hpos _)

theorem shiftRepPlus_modEq {q r_nat : ℕ} [NeZero q] (hr : 1 ≤ r_nat) (b : ℤ) (u : (ZMod q)ˣ) :
    shiftRepPlus q r_nat b u ≡ (r_nat : ℤ) * (((u⁻¹ : (ZMod q)ˣ) : ZMod q).val : ℤ) + b * (q : ℤ)
      [ZMOD ((r_nat * q : ℕ) : ℤ)] := by
  have hpos : 0 < r_nat * q := Nat.mul_pos hr (NeZero.pos q)
  unfold shiftRepPlus
  exact (centered_modEq (r_nat * q) _).trans (cast_toNat_emod_modEq hpos _)

theorem two_mul_abs_shiftRepMinus_le {q r_nat : ℕ} [NeZero q] (hr : 1 ≤ r_nat) (b : ℤ) (u : (ZMod q)ˣ) :
    2 * |shiftRepMinus q r_nat b u| ≤ ((r_nat * q : ℕ) : ℤ) :=
  two_mul_abs_centered_le (toNat_emod_lt (Nat.mul_pos hr (NeZero.pos q)) _)

theorem two_mul_abs_shiftRepPlus_le {q r_nat : ℕ} [NeZero q] (hr : 1 ≤ r_nat) (b : ℤ) (u : (ZMod q)ˣ) :
    2 * |shiftRepPlus q r_nat b u| ≤ ((r_nat * q : ℕ) : ℤ) :=
  two_mul_abs_centered_le (toNat_emod_lt (Nat.mul_pos hr (NeZero.pos q)) _)

theorem abs_shiftRepMinus_le_half {q r_nat : ℕ} [NeZero q] (hr : 1 ≤ r_nat) (b : ℤ) (u : (ZMod q)ˣ) :
    |(shiftRepMinus q r_nat b u : ℝ)| ≤ ((r_nat * q : ℕ) : ℝ) / 2 :=
  abs_centered_le_half (toNat_emod_lt (Nat.mul_pos hr (NeZero.pos q)) _)

theorem abs_shiftRepPlus_le_half {q r_nat : ℕ} [NeZero q] (hr : 1 ≤ r_nat) (b : ℤ) (u : (ZMod q)ˣ) :
    |(shiftRepPlus q r_nat b u : ℝ)| ≤ ((r_nat * q : ℕ) : ℝ) / 2 :=
  abs_centered_le_half (toNat_emod_lt (Nat.mul_pos hr (NeZero.pos q)) _)

theorem shiftRepMinus_injective {q r_nat : ℕ} [NeZero q] (hr : 1 ≤ r_nat) (b : ℤ) :
    Function.Injective (shiftRepMinus q r_nat b) := by
  intro u v huv
  have h1 := shiftRepMinus_modEq hr b u
  have h2 := shiftRepMinus_modEq hr b v
  have hdiff : ((r_nat * q : ℕ) : ℤ) ∣
      ((r_nat : ℤ) * ((u : ZMod q).val : ℤ) - b * (q : ℤ)) -
      ((r_nat : ℤ) * ((v : ZMod q).val : ℤ) - b * (q : ℤ)) :=
    Int.modEq_iff_dvd.mp (h2.symm.trans (huv ▸ h1))
  have hfac : ((r_nat : ℤ) * ((u : ZMod q).val : ℤ) - b * (q : ℤ)) -
      ((r_nat : ℤ) * ((v : ZMod q).val : ℤ) - b * (q : ℤ)) =
      (r_nat : ℤ) * (((u : ZMod q).val : ℤ) - ((v : ZMod q).val : ℤ)) := by ring
  rw [hfac, Nat.cast_mul] at hdiff
  obtain ⟨k, hk⟩ := hdiff
  have hq_dvd : (q : ℤ) ∣ (((u : ZMod q).val : ℤ) - ((v : ZMod q).val : ℤ)) := by
    refine ⟨k, ?_⟩
    have hr_ne : (r_nat : ℤ) ≠ 0 := by omega
    apply mul_left_cancel₀ hr_ne
    linarith
  have hu_lt : (u : ZMod q).val < q := ZMod.val_lt (u : ZMod q)
  have hv_lt : (v : ZMod q).val < q := ZMod.val_lt (v : ZMod q)
  have hval : (u : ZMod q).val = (v : ZMod q).val := by
    obtain ⟨m, hm⟩ := hq_dvd
    have hm0 : m = 0 := by nlinarith
    rw [hm0, mul_zero] at hm; omega
  exact Units.ext (ZMod.val_injective q hval)

theorem shiftRepPlus_injective {q r_nat : ℕ} [NeZero q] (hr : 1 ≤ r_nat) (b : ℤ) :
    Function.Injective (shiftRepPlus q r_nat b) := by
  intro u v huv
  have h1 := shiftRepPlus_modEq hr b u
  have h2 := shiftRepPlus_modEq hr b v
  have hdiff : ((r_nat * q : ℕ) : ℤ) ∣
      ((r_nat : ℤ) * (((u⁻¹ : (ZMod q)ˣ) : ZMod q).val : ℤ) + b * (q : ℤ)) -
      ((r_nat : ℤ) * (((v⁻¹ : (ZMod q)ˣ) : ZMod q).val : ℤ) + b * (q : ℤ)) :=
    Int.modEq_iff_dvd.mp (h2.symm.trans (huv ▸ h1))
  have hfac : ((r_nat : ℤ) * (((u⁻¹ : (ZMod q)ˣ) : ZMod q).val : ℤ) + b * (q : ℤ)) -
      ((r_nat : ℤ) * (((v⁻¹ : (ZMod q)ˣ) : ZMod q).val : ℤ) + b * (q : ℤ)) =
      (r_nat : ℤ) * ((((u⁻¹ : (ZMod q)ˣ) : ZMod q).val : ℤ) - (((v⁻¹ : (ZMod q)ˣ) : ZMod q).val : ℤ)) := by ring
  rw [hfac, Nat.cast_mul] at hdiff
  obtain ⟨k, hk⟩ := hdiff
  have hq_dvd : (q : ℤ) ∣ ((((u⁻¹ : (ZMod q)ˣ) : ZMod q).val : ℤ) - (((v⁻¹ : (ZMod q)ˣ) : ZMod q).val : ℤ)) := by
    refine ⟨k, ?_⟩
    have hr_ne : (r_nat : ℤ) ≠ 0 := by omega
    apply mul_left_cancel₀ hr_ne
    linarith
  have hu_lt : ((u⁻¹ : (ZMod q)ˣ) : ZMod q).val < q := ZMod.val_lt _
  have hv_lt : ((v⁻¹ : (ZMod q)ˣ) : ZMod q).val < q := ZMod.val_lt _
  have hval : ((u⁻¹ : (ZMod q)ˣ) : ZMod q).val = ((v⁻¹ : (ZMod q)ˣ) : ZMod q).val := by
    obtain ⟨m, hm⟩ := hq_dvd
    have hm0 : m = 0 := by nlinarith
    rw [hm0, mul_zero] at hm; omega
  exact inv_injective (Units.ext (ZMod.val_injective q hval))

theorem shiftRepMinus_mul_plus_modEq {q r_nat : ℕ} [NeZero q] (hr : 1 ≤ r_nat) (b : ℤ) (u : (ZMod q)ˣ) :
    shiftRepMinus q r_nat b u * shiftRepPlus q r_nat b u ≡ (r_nat : ℤ) ^ 2 [ZMOD (q : ℤ)] := by
  have hdvd : (q : ℤ) ∣ ((r_nat * q : ℕ) : ℤ) := by
    rw [Nat.cast_mul]; exact dvd_mul_left (q : ℤ) (r_nat : ℤ)
  have h1 : shiftRepMinus q r_nat b u ≡ (r_nat : ℤ) * ((u : ZMod q).val : ℤ) - b * (q : ℤ) [ZMOD (q : ℤ)] :=
    (shiftRepMinus_modEq hr b u).of_dvd hdvd
  have h2 : shiftRepPlus q r_nat b u ≡ (r_nat : ℤ) * (((u⁻¹ : (ZMod q)ˣ) : ZMod q).val : ℤ) + b * (q : ℤ) [ZMOD (q : ℤ)] :=
    (shiftRepPlus_modEq hr b u).of_dvd hdvd
  have huv : ((u : ZMod q).val : ℤ) * (((u⁻¹ : (ZMod q)ˣ) : ZMod q).val : ℤ) ≡ 1 [ZMOD (q : ℤ)] := by
    apply (ZMod.intCast_eq_intCast_iff _ _ _).mp
    simpa only [Int.cast_mul, Int.cast_one, Int.cast_natCast, ZMod.natCast_zmod_val] using
      (show (u : ZMod q) * (↑u⁻¹ : ZMod q) = 1 from u.val_inv)
  have hprod : ((r_nat : ℤ) * ((u : ZMod q).val : ℤ) - b * (q : ℤ)) *
      ((r_nat : ℤ) * (((u⁻¹ : (ZMod q)ˣ) : ZMod q).val : ℤ) + b * (q : ℤ)) ≡
      (r_nat : ℤ) ^ 2 [ZMOD (q : ℤ)] := by
    rw [Int.modEq_iff_dvd] at huv ⊢
    obtain ⟨k, hk⟩ := huv
    refine ⟨(r_nat : ℤ) ^ 2 * k + b * (r_nat : ℤ) * (((u⁻¹ : (ZMod q)ˣ) : ZMod q).val : ℤ) -
      b * (r_nat : ℤ) * ((u : ZMod q).val : ℤ) + b ^ 2 * (q : ℤ), ?_⟩
    linear_combination (r_nat : ℤ) ^ 2 * hk
  exact (h1.mul h2).trans hprod

theorem shift_sub_theta_sub_rep {q r_nat : ℕ} [NeZero q] (hr : 1 ≤ r_nat) (b : ℤ) (u : (ZMod q)ˣ) :
    ∃ k : ℤ, (R15Gram.shift q u - (b : ℝ) / (r_nat : ℝ)) -
      (shiftRepMinus q r_nat b u : ℝ) / ((r_nat * q : ℕ) : ℝ) = (k : ℝ) := by
  have hmod := shiftRepMinus_modEq hr b u
  obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp hmod
  refine ⟨k, ?_⟩
  have hq : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hrR : (r_nat : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hkR : (r_nat : ℝ) * ((u : ZMod q).val : ℝ) - (b : ℝ) * (q : ℝ) -
      (shiftRepMinus q r_nat b u : ℝ) = (r_nat : ℝ) * (q : ℝ) * (k : ℝ) := by
    exact_mod_cast hk
  unfold R15Gram.shift
  push_cast
  field_simp [hq, hrR]
  linarith

theorem shift_inv_add_theta_sub_rep {q r_nat : ℕ} [NeZero q] (hr : 1 ≤ r_nat) (b : ℤ) (u : (ZMod q)ˣ) :
    ∃ k : ℤ, (R15Gram.shift q u⁻¹ + (b : ℝ) / (r_nat : ℝ)) -
      (shiftRepPlus q r_nat b u : ℝ) / ((r_nat * q : ℕ) : ℝ) = (k : ℝ) := by
  have hmod := shiftRepPlus_modEq hr b u
  obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp hmod
  refine ⟨k, ?_⟩
  have hq : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hrR : (r_nat : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hkR : (r_nat : ℝ) * (((u⁻¹ : (ZMod q)ˣ) : ZMod q).val : ℝ) + (b : ℝ) * (q : ℝ) -
      (shiftRepPlus q r_nat b u : ℝ) = (r_nat : ℝ) * (q : ℝ) * (k : ℝ) := by
    exact_mod_cast hk
  unfold R15Gram.shift
  push_cast
  field_simp [hq, hrR]
  linarith

/-! ### 2. Shifted peak decay and dyadic hyperbola shell cardinality -/

private theorem peak_shifted_minus_le {q r_nat : ℕ} [NeZero q] (hr : 1 ≤ r_nat) (b : ℤ)
    {D K x : ℝ} (hD : 0 < D) (hK : 1 ≤ K) (hqK : 4 * K * (r_nat : ℝ) ≤ (q : ℝ))
    {u : (ZMod q)ˣ} (hx : |x| ≤ K / (q : ℝ))
    (hu : 2 * K * (r_nat : ℝ) < |(shiftRepMinus q r_nat b u : ℝ)|) :
    R15.peak D (x - R15Gram.shift q u + (b : ℝ) / (r_nat : ℝ)) ≤
      min 1 (2 * ((r_nat * q : ℕ) : ℝ) / (D * |(shiftRepMinus q r_nat b u : ℝ)|)) := by
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  have hrpos : (0 : ℝ) < (r_nat : ℝ) := Nat.cast_pos.mpr hr
  have hrq_pos : (0 : ℝ) < ((r_nat * q : ℕ) : ℝ) := by push_cast; positivity
  obtain ⟨k, hk⟩ := shift_sub_theta_sub_rep hr b u
  have hrew : x - R15Gram.shift q u + (b : ℝ) / (r_nat : ℝ) =
      (x - (shiftRepMinus q r_nat b u : ℝ) / ((r_nat * q : ℕ) : ℝ)) + ((-k : ℤ) : ℝ) := by
    push_cast at hk ⊢; linarith
  rw [hrew, peak_periodic_int]
  have hδpos : 0 < |(shiftRepMinus q r_nat b u : ℝ)| / (2 * ((r_nat * q : ℕ) : ℝ)) := by
    have : 0 < |(shiftRepMinus q r_nat b u : ℝ)| := by linarith [mul_pos (show (0 : ℝ) < 2 * K by linarith) hrpos]
    positivity
  refine (peak_le_of_dist_lower hD hδpos fun m => ?_).trans_eq ?_
  · have hhalf : |(shiftRepMinus q r_nat b u : ℝ) / ((r_nat * q : ℕ) : ℝ)| ≤ 1 / 2 := by
      rw [abs_div, abs_of_pos hrq_pos, div_le_iff₀ hrq_pos]
      linarith [abs_shiftRepMinus_le_half hr b u]
    have hx_lt : |x| < |(shiftRepMinus q r_nat b u : ℝ)| / (2 * ((r_nat * q : ℕ) : ℝ)) := by
      have h1 : K / (q : ℝ) = (2 * K * (r_nat : ℝ)) / (2 * ((r_nat * q : ℕ) : ℝ)) := by
        push_cast; field_simp [hqpos.ne', hrpos.ne']
      calc |x| ≤ K / (q : ℝ) := hx
        _ = (2 * K * (r_nat : ℝ)) / (2 * ((r_nat * q : ℕ) : ℝ)) := h1
        _ < |(shiftRepMinus q r_nat b u : ℝ)| / (2 * ((r_nat * q : ℕ) : ℝ)) :=
            div_lt_div_of_pos_right hu (by positivity)
    by_cases hm : m = 0
    · subst hm; simp only [Int.cast_zero, sub_zero]
      have h1 : |(shiftRepMinus q r_nat b u : ℝ) / ((r_nat * q : ℕ) : ℝ)| - |x| ≤
          |x - (shiftRepMinus q r_nat b u : ℝ) / ((r_nat * q : ℕ) : ℝ)| := by
        rw [abs_sub_comm]; exact abs_sub_abs_le_abs_sub _ _
      rw [abs_div, abs_of_pos hrq_pos] at h1
      have hhalf2 : |(shiftRepMinus q r_nat b u : ℝ)| / ((r_nat * q : ℕ) : ℝ) =
          2 * (|(shiftRepMinus q r_nat b u : ℝ)| / (2 * ((r_nat * q : ℕ) : ℝ))) := by ring
      linarith
    · have hm1 : (1 : ℝ) ≤ |(m : ℝ)| := by
        rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hm
      have hdist : 1 / 2 - |x| ≤ |x - (shiftRepMinus q r_nat b u : ℝ) / ((r_nat * q : ℕ) : ℝ) - (m : ℝ)| := by
        have htri : |(m : ℝ)| - |x - (shiftRepMinus q r_nat b u : ℝ) / ((r_nat * q : ℕ) : ℝ)| ≤
            |x - (shiftRepMinus q r_nat b u : ℝ) / ((r_nat * q : ℕ) : ℝ) - (m : ℝ)| := by
          rw [abs_sub_comm (x - (shiftRepMinus q r_nat b u : ℝ) / ((r_nat * q : ℕ) : ℝ)) (m : ℝ)]
          exact abs_sub_abs_le_abs_sub _ _
        have htri2 : |x - (shiftRepMinus q r_nat b u : ℝ) / ((r_nat * q : ℕ) : ℝ)| ≤
            |x| + |(shiftRepMinus q r_nat b u : ℝ) / ((r_nat * q : ℕ) : ℝ)| := abs_sub _ _
        linarith
      have hx_q : |x| ≤ 1 / 4 := by
        calc |x| ≤ K / (q : ℝ) := hx
          _ ≤ K / (4 * K * (r_nat : ℝ)) := div_le_div_of_nonneg_left (by linarith) (by positivity) hqK
          _ = 1 / (4 * (r_nat : ℝ)) := by field_simp [show K ≠ 0 by linarith, hrpos.ne']
          _ ≤ 1 / 4 := div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith [show (1 : ℝ) ≤ (r_nat : ℝ) by exact_mod_cast hr])
      have hδ_le : |(shiftRepMinus q r_nat b u : ℝ)| / (2 * ((r_nat * q : ℕ) : ℝ)) ≤ 1 / 4 := by
        rw [div_le_iff₀ (by positivity)]
        linarith [abs_shiftRepMinus_le_half hr b u]
      linarith
  · congr 1
    have hne : |(shiftRepMinus q r_nat b u : ℝ)| ≠ 0 := by
      have : 0 < |(shiftRepMinus q r_nat b u : ℝ)| := by linarith [mul_pos (show (0 : ℝ) < 2 * K by linarith) hrpos]
      exact this.ne'
    field_simp [hD.ne', hrq_pos.ne', hne]

private theorem peak_shifted_plus_le {q r_nat : ℕ} [NeZero q] (hr : 1 ≤ r_nat) (b : ℤ)
    {D K x : ℝ} (hD : 0 < D) (hK : 1 ≤ K) (hqK : 4 * K * (r_nat : ℝ) ≤ (q : ℝ))
    {u : (ZMod q)ˣ} (hx : |x| ≤ K / (q : ℝ))
    (hu : 2 * K * (r_nat : ℝ) < |(shiftRepPlus q r_nat b u : ℝ)|) :
    R15.peak D (R15Gram.shift q u⁻¹ - x + (b : ℝ) / (r_nat : ℝ)) ≤
      min 1 (2 * ((r_nat * q : ℕ) : ℝ) / (D * |(shiftRepPlus q r_nat b u : ℝ)|)) := by
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  have hrpos : (0 : ℝ) < (r_nat : ℝ) := Nat.cast_pos.mpr hr
  have hrq_pos : (0 : ℝ) < ((r_nat * q : ℕ) : ℝ) := by push_cast; positivity
  obtain ⟨k, hk⟩ := shift_inv_add_theta_sub_rep hr b u
  have hrew : R15Gram.shift q u⁻¹ - x + (b : ℝ) / (r_nat : ℝ) =
      ((shiftRepPlus q r_nat b u : ℝ) / ((r_nat * q : ℕ) : ℝ) - x) + (k : ℝ) := by
    linarith
  rw [hrew, peak_periodic_int]
  have hδpos : 0 < |(shiftRepPlus q r_nat b u : ℝ)| / (2 * ((r_nat * q : ℕ) : ℝ)) := by
    have : 0 < |(shiftRepPlus q r_nat b u : ℝ)| := by linarith [mul_pos (show (0 : ℝ) < 2 * K by linarith) hrpos]
    positivity
  refine (peak_le_of_dist_lower hD hδpos fun m => ?_).trans_eq ?_
  · have hhalf : |(shiftRepPlus q r_nat b u : ℝ) / ((r_nat * q : ℕ) : ℝ)| ≤ 1 / 2 := by
      rw [abs_div, abs_of_pos hrq_pos, div_le_iff₀ hrq_pos]
      linarith [abs_shiftRepPlus_le_half hr b u]
    have hx_lt : |x| < |(shiftRepPlus q r_nat b u : ℝ)| / (2 * ((r_nat * q : ℕ) : ℝ)) := by
      have h1 : K / (q : ℝ) = (2 * K * (r_nat : ℝ)) / (2 * ((r_nat * q : ℕ) : ℝ)) := by
        push_cast; field_simp [hqpos.ne', hrpos.ne']
      calc |x| ≤ K / (q : ℝ) := hx
        _ = (2 * K * (r_nat : ℝ)) / (2 * ((r_nat * q : ℕ) : ℝ)) := h1
        _ < |(shiftRepPlus q r_nat b u : ℝ)| / (2 * ((r_nat * q : ℕ) : ℝ)) :=
            div_lt_div_of_pos_right hu (by positivity)
    by_cases hm : m = 0
    · subst hm; simp only [Int.cast_zero, sub_zero]
      have h1 : |(shiftRepPlus q r_nat b u : ℝ) / ((r_nat * q : ℕ) : ℝ)| - |x| ≤
          |(shiftRepPlus q r_nat b u : ℝ) / ((r_nat * q : ℕ) : ℝ) - x| := abs_sub_abs_le_abs_sub _ _
      rw [abs_div, abs_of_pos hrq_pos] at h1
      have hhalf2 : |(shiftRepPlus q r_nat b u : ℝ)| / ((r_nat * q : ℕ) : ℝ) =
          2 * (|(shiftRepPlus q r_nat b u : ℝ)| / (2 * ((r_nat * q : ℕ) : ℝ))) := by ring
      linarith
    · have hm1 : (1 : ℝ) ≤ |(m : ℝ)| := by
        rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hm
      have hdist : 1 / 2 - |x| ≤ |(shiftRepPlus q r_nat b u : ℝ) / ((r_nat * q : ℕ) : ℝ) - x - (m : ℝ)| := by
        have htri : |(m : ℝ)| - |(shiftRepPlus q r_nat b u : ℝ) / ((r_nat * q : ℕ) : ℝ) - x| ≤
            |(shiftRepPlus q r_nat b u : ℝ) / ((r_nat * q : ℕ) : ℝ) - x - (m : ℝ)| := by
          rw [abs_sub_comm ((shiftRepPlus q r_nat b u : ℝ) / ((r_nat * q : ℕ) : ℝ) - x) (m : ℝ)]
          exact abs_sub_abs_le_abs_sub _ _
        have htri2 : |(shiftRepPlus q r_nat b u : ℝ) / ((r_nat * q : ℕ) : ℝ) - x| ≤
            |(shiftRepPlus q r_nat b u : ℝ) / ((r_nat * q : ℕ) : ℝ)| + |x| := abs_sub _ _
        linarith
      have hx_q : |x| ≤ 1 / 4 := by
        calc |x| ≤ K / (q : ℝ) := hx
          _ ≤ K / (4 * K * (r_nat : ℝ)) := div_le_div_of_nonneg_left (by linarith) (by positivity) hqK
          _ = 1 / (4 * (r_nat : ℝ)) := by field_simp [show K ≠ 0 by linarith, hrpos.ne']
          _ ≤ 1 / 4 := div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith [show (1 : ℝ) ≤ (r_nat : ℝ) by exact_mod_cast hr])
      have hδ_le : |(shiftRepPlus q r_nat b u : ℝ)| / (2 * ((r_nat * q : ℕ) : ℝ)) ≤ 1 / 4 := by
        rw [div_le_iff₀ (by positivity)]
        linarith [abs_shiftRepPlus_le_half hr b u]
      linarith
  · congr 1
    have hne : |(shiftRepPlus q r_nat b u : ℝ)| ≠ 0 := by
      have : 0 < |(shiftRepPlus q r_nat b u : ℝ)| := by linarith [mul_pos (show (0 : ℝ) < 2 * K by linarith) hrpos]
      exact this.ne'
    field_simp [hD.ne', hrq_pos.ne', hne]

theorem dyadic_shifted_unit_shell_card {q r_nat τ : ℕ} [NeZero q] (hr : 1 ≤ r_nat) (b : ℤ)
    {K : ℝ} (hK : 1 ≤ K) (_hqK : 4 * K * (r_nat : ℝ) ≤ (q : ℝ))
    (hτ : ∀ m : ℕ, 0 < m → m ≤ (r_nat * q) ^ 2 → m.divisors.card ≤ τ) (i j : ℕ) :
    let U := (Finset.univ : Finset (ZMod q)ˣ).filter (fun u =>
      2 * K * (r_nat : ℝ) < |(shiftRepMinus q r_nat b u : ℝ)| ∧
      2 * K * (r_nat : ℝ) < |(shiftRepPlus q r_nat b u : ℝ)| ∧
      2 ^ i ≤ (shiftRepMinus q r_nat b u).natAbs ∧ (shiftRepMinus q r_nat b u).natAbs < 2 ^ (i + 1) ∧
      2 ^ j ≤ (shiftRepPlus q r_nat b u).natAbs ∧ (shiftRepPlus q r_nat b u).natAbs < 2 ^ (j + 1))
    (U.card : ℝ) ≤ 32 * (τ : ℝ) * (2 : ℝ) ^ i * (2 : ℝ) ^ j / (q : ℝ) := by
  intro U
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  have hrpos : (0 : ℝ) < (r_nat : ℝ) := Nat.cast_pos.mpr hr
  rcases U.eq_empty_or_nonempty with hempty | ⟨u₀, hu₀⟩
  · rw [hempty, Finset.card_empty, Nat.cast_zero]; positivity
  have hq_le : (q : ℝ) ≤ 8 * (2 : ℝ) ^ i * (2 : ℝ) ^ j := by
    have hf₀ := (Finset.mem_filter.mp hu₀).2
    have h1 : 2 * r_nat + 1 ≤ (shiftRepMinus q r_nat b u₀).natAbs := by
      have : (2 * r_nat : ℝ) < ((shiftRepMinus q r_nat b u₀).natAbs : ℝ) := by
        rw [natAbs_cast_real]; nlinarith [hf₀.1]
      exact_mod_cast (show (2 * r_nat : ℕ) < (shiftRepMinus q r_nat b u₀).natAbs by exact_mod_cast this)
    have h2 : 2 * r_nat + 1 ≤ (shiftRepPlus q r_nat b u₀).natAbs := by
      have : (2 * r_nat : ℝ) < ((shiftRepPlus q r_nat b u₀).natAbs : ℝ) := by
        rw [natAbs_cast_real]; nlinarith [hf₀.2.1]
      exact_mod_cast (show (2 * r_nat : ℕ) < (shiftRepPlus q r_nat b u₀).natAbs by exact_mod_cast this)
    have hr_le_i : r_nat ≤ 2 ^ i := by
      have : 2 * r_nat + 1 < 2 * 2 ^ i := by
        have := hf₀.2.2.2.1; rw [pow_succ, mul_comm] at this; omega
      omega
    have hr_le_j : r_nat ≤ 2 ^ j := by
      have : 2 * r_nat + 1 < 2 * 2 ^ j := by
        have := hf₀.2.2.2.2.2; rw [pow_succ, mul_comm] at this; omega
      omega
    have hprod_ge : r_nat ^ 2 + 1 ≤ (shiftRepMinus q r_nat b u₀ * shiftRepPlus q r_nat b u₀).natAbs := by
      rw [Int.natAbs_mul]; nlinarith
    have hne : shiftRepMinus q r_nat b u₀ * shiftRepPlus q r_nat b u₀ - (r_nat : ℤ) ^ 2 ≠ 0 := by
      intro heq
      have h1' : shiftRepMinus q r_nat b u₀ * shiftRepPlus q r_nat b u₀ = (r_nat : ℤ) ^ 2 := sub_eq_zero.mp heq
      have h2' : (shiftRepMinus q r_nat b u₀ * shiftRepPlus q r_nat b u₀).natAbs = r_nat ^ 2 := by
        rw [h1', show ((r_nat : ℤ) ^ 2) = ((r_nat ^ 2 : ℕ) : ℤ) by push_cast; rfl, Int.natAbs_natCast]
      omega
    have hdvd : (q : ℤ) ∣ shiftRepMinus q r_nat b u₀ * shiftRepPlus q r_nat b u₀ - (r_nat : ℤ) ^ 2 :=
      Int.modEq_iff_dvd.mp (shiftRepMinus_mul_plus_modEq hr b u₀).symm
    have hq_le_sub : q ≤ (shiftRepMinus q r_nat b u₀ * shiftRepPlus q r_nat b u₀ - (r_nat : ℤ) ^ 2).natAbs :=
      Nat.le_of_dvd (Int.natAbs_pos.mpr hne) (Int.natCast_dvd.mp hdvd)
    have hsub_le : (shiftRepMinus q r_nat b u₀ * shiftRepPlus q r_nat b u₀ - (r_nat : ℤ) ^ 2).natAbs ≤
        (shiftRepMinus q r_nat b u₀).natAbs * (shiftRepPlus q r_nat b u₀).natAbs + r_nat ^ 2 := by
      have htri : |shiftRepMinus q r_nat b u₀ * shiftRepPlus q r_nat b u₀ - (r_nat : ℤ) ^ 2| ≤
          |shiftRepMinus q r_nat b u₀ * shiftRepPlus q r_nat b u₀| + |(r_nat : ℤ) ^ 2| := abs_sub _ _
      rw [← Int.natCast_natAbs, ← Int.natCast_natAbs, Int.natAbs_mul,
        show ((r_nat : ℤ) ^ 2) = ((r_nat ^ 2 : ℕ) : ℤ) by push_cast; rfl, abs_of_nonneg (Int.natCast_nonneg _)] at htri
      exact_mod_cast htri
    have hprod_lt : (shiftRepMinus q r_nat b u₀).natAbs * (shiftRepPlus q r_nat b u₀).natAbs < 4 * 2 ^ i * 2 ^ j := by
      have a1 : (shiftRepMinus q r_nat b u₀).natAbs < 2 * 2 ^ i := by
        simpa [pow_succ, mul_comm] using hf₀.2.2.2.1
      have a2 : (shiftRepPlus q r_nat b u₀).natAbs < 2 * 2 ^ j := by
        simpa [pow_succ, mul_comm] using hf₀.2.2.2.2.2
      calc _ < (2 * 2 ^ i) * (2 * 2 ^ j) := Nat.mul_lt_mul_of_lt_of_lt a1 a2
        _ = 4 * 2 ^ i * 2 ^ j := by ring
    have hr2_le : r_nat ^ 2 ≤ 2 ^ i * 2 ^ j := by
      rw [sq]; exact Nat.mul_le_mul hr_le_i hr_le_j
    have hq_nat : q ≤ 8 * 2 ^ i * 2 ^ j := by nlinarith
    exact_mod_cast hq_nat
  let S : Finset (ℤ × ℤ) := U.image (fun u => (shiftRepMinus q r_nat b u, shiftRepPlus q r_nat b u))
  have hinj : Set.InjOn (fun u : (ZMod q)ˣ => (shiftRepMinus q r_nat b u, shiftRepPlus q r_nat b u)) (U : Set (ZMod q)ˣ) :=
    fun _ _ _ _ huv => shiftRepMinus_injective hr b (Prod.ext_iff.mp huv).1
  have hcard_eq : U.card = S.card := (Finset.card_image_of_injOn hinj).symm
  have h2i_pos : 0 < 2 ^ i := Nat.pow_pos (by decide)
  have h2j_pos : 0 < 2 ^ j := Nat.pow_pos (by decide)
  have hhyp : S.card ≤ (((8 * (2 : ℤ) ^ i * (2 : ℤ) ^ j) / (q : ℤ)).toNat + 1) * (2 * τ) := by
    refine hyperbola_card S (M := (q : ℤ)) (N := 8 * (2 : ℤ) ^ i * (2 : ℤ) ^ j) (A := (r_nat : ℤ) ^ 2)
      (by exact_mod_cast NeZero.pos q) (by positivity) ?_ ?_ ?_ ?_
    · intro p hp
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hp
      have hf := (Finset.mem_filter.mp hu).2
      have h1 : (shiftRepMinus q r_nat b u).natAbs ≠ 0 := (lt_of_lt_of_le h2i_pos hf.2.2.1).ne'
      have h2 : (shiftRepPlus q r_nat b u).natAbs ≠ 0 := (lt_of_lt_of_le h2j_pos hf.2.2.2.2.1).ne'
      exact mul_ne_zero (Int.natAbs_ne_zero.mp h1) (Int.natAbs_ne_zero.mp h2)
    · intro p hp
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hp
      exact shiftRepMinus_mul_plus_modEq hr b u
    · intro p hp p' hp'
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hp'
      have hbd (w : (ZMod q)ˣ) (hw : w ∈ U) :
          |shiftRepMinus q r_nat b w * shiftRepPlus q r_nat b w| ≤ 4 * (2 : ℤ) ^ i * (2 : ℤ) ^ j := by
        have hf := (Finset.mem_filter.mp hw).2
        have a1 : (shiftRepMinus q r_nat b w).natAbs ≤ 2 * 2 ^ i := by
          have := hf.2.2.2.1; rw [pow_succ, mul_comm] at this; exact this.le
        have a2 : (shiftRepPlus q r_nat b w).natAbs ≤ 2 * 2 ^ j := by
          have := hf.2.2.2.2.2; rw [pow_succ, mul_comm] at this; exact this.le
        have hmul : (shiftRepMinus q r_nat b w * shiftRepPlus q r_nat b w).natAbs ≤ 4 * 2 ^ i * 2 ^ j := by
          rw [Int.natAbs_mul]
          calc _ ≤ (2 * 2 ^ i) * (2 * 2 ^ j) := Nat.mul_le_mul a1 a2
            _ = 4 * 2 ^ i * 2 ^ j := by ring
        rw [← Int.natCast_natAbs]; exact_mod_cast hmul
      exact (abs_sub _ _).trans (by linarith [hbd u hu, hbd v hv])
    · intro p hp
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hp
      have hf := (Finset.mem_filter.mp hu).2
      have h1 : 0 < (shiftRepMinus q r_nat b u).natAbs := lt_of_lt_of_le h2i_pos hf.2.2.1
      have h2 : 0 < (shiftRepPlus q r_nat b u).natAbs := lt_of_lt_of_le h2j_pos hf.2.2.2.2.1
      have hpos : 0 < (shiftRepMinus q r_nat b u * shiftRepPlus q r_nat b u).natAbs := by
        rw [Int.natAbs_mul]; exact Nat.mul_pos h1 h2
      have hle_rq2 : (shiftRepMinus q r_nat b u * shiftRepPlus q r_nat b u).natAbs ≤ (r_nat * q) ^ 2 := by
        have b1 : (shiftRepMinus q r_nat b u).natAbs ≤ r_nat * q := by
          have h := two_mul_abs_shiftRepMinus_le hr b u
          rw [← Int.natCast_natAbs] at h; omega
        have b2 : (shiftRepPlus q r_nat b u).natAbs ≤ r_nat * q := by
          have h := two_mul_abs_shiftRepPlus_le hr b u
          rw [← Int.natCast_natAbs] at h; omega
        rw [Int.natAbs_mul, sq]; exact Nat.mul_le_mul b1 b2
      exact hτ _ hpos hle_rq2
  rw [hcard_eq]
  have hcast : (S.card : ℝ) ≤
      ((((8 * (2 : ℤ) ^ i * (2 : ℤ) ^ j) / (q : ℤ)).toNat : ℝ) + 1) * (2 * (τ : ℝ)) := by exact_mod_cast hhyp
  have hdiv_le : (((8 * (2 : ℤ) ^ i * (2 : ℤ) ^ j) / (q : ℤ)).toNat : ℝ) ≤
      8 * (2 : ℝ) ^ i * (2 : ℝ) ^ j / (q : ℝ) := by
    have hnn : 0 ≤ (8 * (2 : ℤ) ^ i * (2 : ℤ) ^ j) / (q : ℤ) := by positivity
    rw [le_div_iff₀ hqpos]
    have hmul : ((8 * (2 : ℤ) ^ i * (2 : ℤ) ^ j) / (q : ℤ)) * (q : ℤ) ≤
        8 * (2 : ℤ) ^ i * (2 : ℤ) ^ j := Int.ediv_mul_le _ (by exact_mod_cast NeZero.ne q)
    have heq : ((((8 * (2 : ℤ) ^ i * (2 : ℤ) ^ j) / (q : ℤ)).toNat : ℤ)) =
        (8 * (2 : ℤ) ^ i * (2 : ℤ) ^ j) / (q : ℤ) := Int.toNat_of_nonneg hnn
    exact_mod_cast (heq ▸ hmul)
  have hone_le : (1 : ℝ) ≤ 8 * (2 : ℝ) ^ i * (2 : ℝ) ^ j / (q : ℝ) := (one_le_div hqpos).mpr hq_le
  calc (S.card : ℝ)
      ≤ (8 * (2 : ℝ) ^ i * (2 : ℝ) ^ j / (q : ℝ) + 8 * (2 : ℝ) ^ i * (2 : ℝ) ^ j / (q : ℝ)) * (2 * (τ : ℝ)) := by
        refine hcast.trans (mul_le_mul_of_nonneg_right ?_ (by positivity)); linarith
    _ = 32 * (τ : ℝ) * (2 : ℝ) ^ i * (2 : ℝ) ^ j / (q : ℝ) := by ring

/-! ### 3. Shifted peak-bounded packets and `costAt` / `off` bounds -/

structure ShiftedPeakBound (s : ℍ → ℂ) (a b Z D θ : ℝ) : Prop where
  cont : Continuous s
  supp : R15Gram.Supported s a b
  hZ : 0 ≤ Z
  pointwise : ∀ x y : ℝ, y ∈ Set.Icc a b →
    ‖s (R15Gram.point x y)‖ ≤ Real.sqrt y * Z * R15.peak D (x + θ) ^ 2

private theorem shifted_mixedKernel_support_and_bound {s : ℍ → ℂ} {a b K Z D θ y x : ℝ}
    {q : ℕ} [NeZero q] (ha : 0 < a) (hK : 1 ≤ K) (hba : b ≤ K ^ 2 * a)
    (hs : ShiftedPeakBound s a b Z D θ) (hy : y ∈ Set.Icc a b) (u : (ZMod q)ˣ)
    (hpos : 0 < R15Gram.mixedKernel s s q u y x) :
    let Δ := (q : ℝ) ^ 2 * (x ^ 2 + y ^ 2)
    y / Δ ∈ Set.Icc a b ∧ |x| ≤ K / (q : ℝ) ∧ |x / Δ| ≤ K / (q : ℝ) ∧
    R15Gram.mixedKernel s s q u y x ≤
      y * K * Z ^ 2 * R15.peak D (x - R15Gram.shift q u + θ) ^ 2 *
        R15.peak D (R15Gram.shift q u⁻¹ - x / Δ + θ) ^ 2 := by
  intro Δ
  have hypos : 0 < y := ha.trans_le hy.1
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  have hΔpos : 0 < Δ := by unfold Δ; positivity
  have hyΔ : y / Δ ∈ Set.Icc a b := by
    by_contra hne
    have h0 := hs.supp (R15Gram.point (R15Gram.shift q u⁻¹ - x / Δ) (y / Δ))
      (by rw [R15Gram.point_im _ (div_pos hypos hΔpos)]; exact hne)
    change 0 < ‖s _‖ * ‖s (R15Gram.point (R15Gram.shift q u⁻¹ - x / Δ) (y / Δ))‖ at hpos
    simp [h0] at hpos
  have hret := R15.return_of_band ha hqpos hK hba hy hyΔ
  have hx : |x| ≤ K / (q : ℝ) := by
    have h1 := hret.hx; rw [abs_mul, abs_of_pos hqpos] at h1
    exact (le_div_iff₀' hqpos).mpr h1
  have hx' : |x / Δ| ≤ K / (q : ℝ) := by
    have h1 := hret.ht; rw [abs_mul, abs_of_pos hqpos] at h1
    exact (le_div_iff₀' hqpos).mpr h1
  have hΔ_inv : Δ⁻¹ ≤ K ^ 2 := by
    have h1 : y / Δ ≤ K ^ 2 * y := hyΔ.2.trans (hba.trans (mul_le_mul_of_nonneg_left hy.1 (sq_nonneg K)))
    rw [div_eq_mul_inv] at h1
    exact le_of_mul_le_mul_left (by linarith : y * Δ⁻¹ ≤ y * K ^ 2) hypos
  have hsqrt_prod : Real.sqrt y * Real.sqrt (y / Δ) ≤ y * K := by
    rw [Real.sqrt_div hypos.le, mul_div_assoc', ← sq (Real.sqrt y), Real.sq_sqrt hypos.le, div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left ?_ hypos.le
    rw [← Real.sqrt_inv]
    exact (Real.sqrt_le_sqrt hΔ_inv).trans_eq (Real.sqrt_sq (by linarith))
  have h1 := hs.pointwise (x - R15Gram.shift q u) y hy
  have h2 := hs.pointwise (R15Gram.shift q u⁻¹ - x / Δ) (y / Δ) hyΔ
  refine ⟨hyΔ, hx, hx', ?_⟩
  change ‖s (R15Gram.point (x - R15Gram.shift q u) y)‖ *
      ‖s (R15Gram.point (R15Gram.shift q u⁻¹ - x / Δ) (y / Δ))‖ ≤ _
  have hm := mul_le_mul h1 h2 (norm_nonneg _) ((norm_nonneg _).trans h1)
  refine hm.trans ?_
  calc _ = (Real.sqrt y * Real.sqrt (y / Δ)) * (Z ^ 2 * R15.peak D (x - R15Gram.shift q u + θ) ^ 2 *
            R15.peak D (R15Gram.shift q u⁻¹ - x / Δ + θ) ^ 2) := by ring
    _ ≤ (y * K) * (Z ^ 2 * R15.peak D (x - R15Gram.shift q u + θ) ^ 2 *
            R15.peak D (R15Gram.shift q u⁻¹ - x / Δ + θ) ^ 2) :=
        mul_le_mul_of_nonneg_right hsqrt_prod (by positivity)
    _ = _ := by ring

private theorem shifted_single_unit_integral_le {s : ℍ → ℂ} {a b K Z D θ y : ℝ}
    {q : ℕ} [NeZero q] (ha : 0 < a) (hK : 1 ≤ K) (hba : b ≤ K ^ 2 * a) (hD : 1 ≤ D)
    (hs : ShiftedPeakBound s a b Z D θ) (hy : y ∈ Set.Icc a b) (u : (ZMod q)ˣ) :
    (∫ x, R15Gram.mixedKernel s s q u y x) ≤
      y * K * Z ^ 2 * min (2 * K / (q : ℝ)) (4 * ((⌈2 * K / (q : ℝ)⌉₊ : ℝ) + 1) / D) := by
  have hypos : 0 < y := ha.trans_le hy.1
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  have hL : 0 < K / (q : ℝ) := div_pos (by linarith) hqpos
  let α : ℝ := R15Gram.shift q u - θ
  have hrew : ∀ t : ℝ, t - R15Gram.shift q u + θ = t - α := fun t => by dsimp only [α]; ring
  let g (x : ℝ) : ℝ :=
    (Set.Icc (-(K / (q : ℝ))) (K / (q : ℝ))).indicator
      (fun t => y * K * Z ^ 2 * R15.peak D (t - α) ^ 2) x
  have hint_on :
      IntegrableOn (fun t => y * K * Z ^ 2 * R15.peak D (t - α) ^ 2)
        (Set.Icc (-(K / (q : ℝ))) (K / (q : ℝ))) :=
    (integrableOn_peak_sq_Icc D α _ _).const_mul _
  have hint_g : Integrable g := hint_on.integrable_indicator measurableSet_Icc
  have hint_k : Integrable (R15Gram.mixedKernel s s q u y) :=
    R15Gram.mixed_integrable ha hs.cont hs.cont hs.supp hs.supp u hypos
  have hmono : (∫ x, R15Gram.mixedKernel s s q u y x) ≤ ∫ x, g x := by
    refine integral_mono hint_k hint_g fun x => ?_
    by_cases hpos : 0 < R15Gram.mixedKernel s s q u y x
    · obtain ⟨_, hx, _, hbd⟩ := shifted_mixedKernel_support_and_bound ha hK hba hs hy u hpos
      have hxI : x ∈ Set.Icc (-(K / (q : ℝ))) (K / (q : ℝ)) := abs_le.mp hx
      unfold g; rw [Set.indicator_of_mem hxI, ← hrew x]
      have hp2 : R15.peak D (R15Gram.shift q u⁻¹ - x / ((q : ℝ) ^ 2 * (x ^ 2 + y ^ 2)) + θ) ^ 2 ≤ 1 :=
        (pow_le_pow_left₀ (R15.peak_pos _ _).le (R15.peak_le_one _ _) 2).trans_eq (one_pow 2)
      exact hbd.trans (mul_le_of_le_one_right (by positivity) hp2)
    · exact (le_of_not_gt hpos).trans (Set.indicator_nonneg (fun _ _ => by positivity) _)
  refine hmono.trans ?_
  unfold g; rw [integral_indicator measurableSet_Icc, integral_const_mul]
  have hp := integral_peak_sq_Icc_le (α := α) hD hL
  rw [show 2 * (K / (q : ℝ)) = 2 * K / (q : ℝ) by ring] at hp
  exact mul_le_mul_of_nonneg_left hp (by positivity)

private theorem small_shifted_rep_units_card {q r_nat : ℕ} [NeZero q] (hr : 1 ≤ r_nat) (b : ℤ)
    {K : ℝ} (hK : 1 ≤ K) :
    (((Finset.univ : Finset (ZMod q)ˣ).filter
      (fun u => |(shiftRepMinus q r_nat b u : ℝ)| ≤ 2 * K * (r_nat : ℝ) ∨
                |(shiftRepPlus q r_nat b u : ℝ)| ≤ 2 * K * (r_nat : ℝ))).card : ℝ) ≤
      10 * K * (r_nat : ℝ) := by
  have hr1 : (1 : ℝ) ≤ (r_nat : ℝ) := by exact_mod_cast hr
  let S₁ := (Finset.univ : Finset (ZMod q)ˣ).filter (fun u => |(shiftRepMinus q r_nat b u : ℝ)| ≤ 2 * K * (r_nat : ℝ))
  let S₂ := (Finset.univ : Finset (ZMod q)ˣ).filter (fun u => |(shiftRepPlus q r_nat b u : ℝ)| ≤ 2 * K * (r_nat : ℝ))
  have hsub :
      (Finset.univ : Finset (ZMod q)ˣ).filter
        (fun u => |(shiftRepMinus q r_nat b u : ℝ)| ≤ 2 * K * (r_nat : ℝ) ∨
                  |(shiftRepPlus q r_nat b u : ℝ)| ≤ 2 * K * (r_nat : ℝ)) ⊆ S₁ ∪ S₂ := fun u hu => by
    rcases (Finset.mem_filter.mp hu).2 with h | h
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  set B : ℤ := ⌊2 * K * (r_nat : ℝ)⌋
  have hB_nn : 0 ≤ B := Int.floor_nonneg.mpr (by positivity)
  have hIcc : ((Finset.Icc (-B) B).card : ℝ) = 2 * (B : ℝ) + 1 := by
    have : (Finset.Icc (-B) B).card = (2 * B + 1).toNat := by rw [Int.card_Icc]; omega
    rw [this]; exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ 2 * B + 1)
  have hBf : (B : ℝ) ≤ 2 * K * (r_nat : ℝ) := Int.floor_le _
  have h1leKr : (1 : ℝ) ≤ K * (r_nat : ℝ) := one_le_mul_of_one_le_of_one_le hK hr1
  have hS₁ : (S₁.card : ℝ) ≤ 5 * K * (r_nat : ℝ) := by
    have hmap : S₁.card ≤ (Finset.Icc (-B) B).card := by
      refine Finset.card_le_card_of_injOn (shiftRepMinus q r_nat b) ?_ (fun u _ v _ h => shiftRepMinus_injective hr b h)
      intro u hu
      have hle : |(shiftRepMinus q r_nat b u : ℝ)| ≤ 2 * K * (r_nat : ℝ) := (Finset.mem_filter.mp hu).2
      rw [← Int.cast_abs] at hle
      exact Finset.mem_Icc.mpr (abs_le.mp (Int.le_floor.mpr hle))
    exact (Nat.cast_le.mpr hmap).trans (by linarith)
  have hS₂ : (S₂.card : ℝ) ≤ 5 * K * (r_nat : ℝ) := by
    have hmap : S₂.card ≤ (Finset.Icc (-B) B).card := by
      refine Finset.card_le_card_of_injOn (shiftRepPlus q r_nat b) ?_ (fun u _ v _ h => shiftRepPlus_injective hr b h)
      intro u hu
      have hle : |(shiftRepPlus q r_nat b u : ℝ)| ≤ 2 * K * (r_nat : ℝ) := (Finset.mem_filter.mp hu).2
      rw [← Int.cast_abs] at hle
      exact Finset.mem_Icc.mpr (abs_le.mp (Int.le_floor.mpr hle))
    exact (Nat.cast_le.mpr hmap).trans (by linarith)
  have hunion : ((S₁ ∪ S₂).card : ℝ) ≤ (S₁.card : ℝ) + (S₂.card : ℝ) := by exact_mod_cast Finset.card_union_le S₁ S₂
  have hc : (((Finset.univ : Finset (ZMod q)ˣ).filter
      (fun u => |(shiftRepMinus q r_nat b u : ℝ)| ≤ 2 * K * (r_nat : ℝ) ∨
                |(shiftRepPlus q r_nat b u : ℝ)| ≤ 2 * K * (r_nat : ℝ))).card : ℝ) ≤ ((S₁ ∪ S₂).card : ℝ) :=
    Nat.cast_le.mpr (Finset.card_le_card hsub)
  linarith

private theorem sum_product_factor (c : ℝ) (L : ℕ) (f : ℕ → ℝ) :
    (∑ p ∈ Finset.range L ×ˢ Finset.range L, c * f p.1 * f p.2) =
      c * (∑ i ∈ Finset.range L, f i) * (∑ j ∈ Finset.range L, f j) := by
  rw [Finset.sum_product]
  simp_rw [mul_assoc, ← Finset.mul_sum]
  rw [← Finset.sum_mul]

private theorem fiber_sum_shifted_bigU_le {s : ℍ → ℂ} {a b_hi K Z D y : ℝ}
    {q r_nat τ : ℕ} [NeZero q] (hr : 1 ≤ r_nat) (b : ℤ)
    (ha : 0 < a) (hK : 1 ≤ K) (hba : b_hi ≤ K ^ 2 * a) (hD : 1 ≤ D)
    (hqK : 4 * K * (r_nat : ℝ) ≤ (q : ℝ))
    (hs : ShiftedPeakBound s a b_hi Z D ((b : ℝ) / (r_nat : ℝ))) (hy : y ∈ Set.Icc a b_hi)
    (hτ : ∀ m : ℕ, 0 < m → m ≤ (r_nat * q) ^ 2 → m.divisors.card ≤ τ) :
    (∑ u ∈ (Finset.univ : Finset (ZMod q)ˣ).filter
        (fun u => ¬ (|(shiftRepMinus q r_nat b u : ℝ)| ≤ 2 * K * (r_nat : ℝ) ∨
                     |(shiftRepPlus q r_nat b u : ℝ)| ≤ 2 * K * (r_nat : ℝ))),
      ∫ x, R15Gram.mixedKernel s s q u y x) ≤
      y * K * Z ^ 2 * (4096 * K * (τ : ℝ) * (r_nat : ℝ) ^ 2 / D ^ 2) := by
  have hypos : 0 < y := ha.trans_le hy.1
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  have hrpos : (0 : ℝ) < (r_nat : ℝ) := Nat.cast_pos.mpr hr
  have hDpos : 0 < D := by linarith
  let BigU := (Finset.univ : Finset (ZMod q)ˣ).filter
    (fun u => ¬ (|(shiftRepMinus q r_nat b u : ℝ)| ≤ 2 * K * (r_nat : ℝ) ∨
                 |(shiftRepPlus q r_nat b u : ℝ)| ≤ 2 * K * (r_nat : ℝ)))
  set L : ℕ := Nat.log 2 (r_nat * q) + 1
  let Shell (p : ℕ × ℕ) : Finset (ZMod q)ˣ :=
    (Finset.univ : Finset (ZMod q)ˣ).filter (fun u =>
      2 * K * (r_nat : ℝ) < |(shiftRepMinus q r_nat b u : ℝ)| ∧
      2 * K * (r_nat : ℝ) < |(shiftRepPlus q r_nat b u : ℝ)| ∧
      2 ^ p.1 ≤ (shiftRepMinus q r_nat b u).natAbs ∧ (shiftRepMinus q r_nat b u).natAbs < 2 ^ (p.1 + 1) ∧
      2 ^ p.2 ≤ (shiftRepPlus q r_nat b u).natAbs ∧ (shiftRepPlus q r_nat b u).natAbs < 2 ^ (p.2 + 1))
  have hcov : BigU ⊆ (Finset.range L ×ˢ Finset.range L).biUnion Shell := by
    intro u hu
    have hnot := (Finset.mem_filter.mp hu).2
    rw [not_or, not_le, not_le] at hnot
    have h1pos : 0 < (shiftRepMinus q r_nat b u).natAbs := by
      have : (0 : ℝ) < ((shiftRepMinus q r_nat b u).natAbs : ℝ) := by
        rw [natAbs_cast_real]; linarith [hnot.1, mul_pos (show (0 : ℝ) < 2 * K by linarith) hrpos]
      exact_mod_cast this
    have h2pos : 0 < (shiftRepPlus q r_nat b u).natAbs := by
      have : (0 : ℝ) < ((shiftRepPlus q r_nat b u).natAbs : ℝ) := by
        rw [natAbs_cast_real]; linarith [hnot.2, mul_pos (show (0 : ℝ) < 2 * K by linarith) hrpos]
      exact_mod_cast this
    have h1le : (shiftRepMinus q r_nat b u).natAbs ≤ r_nat * q := by
      have h := two_mul_abs_shiftRepMinus_le hr b u; rw [← Int.natCast_natAbs] at h; omega
    have h2le : (shiftRepPlus q r_nat b u).natAbs ≤ r_nat * q := by
      have h := two_mul_abs_shiftRepPlus_le hr b u; rw [← Int.natCast_natAbs] at h; omega
    refine Finset.mem_biUnion.mpr ⟨(Nat.log 2 (shiftRepMinus q r_nat b u).natAbs,
      Nat.log 2 (shiftRepPlus q r_nat b u).natAbs), Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
    · exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (b := 2) h1le))
    · exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (b := 2) h2le))
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot.1, hnot.2,
        Nat.pow_log_le_self 2 h1pos.ne', Nat.lt_pow_succ_log_self (by decide) _,
        Nat.pow_log_le_self 2 h2pos.ne', Nat.lt_pow_succ_log_self (by decide) _⟩
  have hdisj : (↑(Finset.range L ×ˢ Finset.range L) : Set (ℕ × ℕ)).PairwiseDisjoint Shell := by
    intro p _ p' _ hne
    refine Finset.disjoint_left.mpr fun u hu hu' => hne ?_
    have hp := (Finset.mem_filter.mp hu).2
    have hp' := (Finset.mem_filter.mp hu').2
    have heq1 : p.1 = p'.1 := by
      by_contra h1; rcases lt_or_gt_of_ne h1 with hlt | hgt
      · have : 2 ^ (p.1 + 1) ≤ 2 ^ p'.1 := Nat.pow_le_pow_right (by decide) hlt; omega
      · have : 2 ^ (p'.1 + 1) ≤ 2 ^ p.1 := Nat.pow_le_pow_right (by decide) hgt; omega
    have heq2 : p.2 = p'.2 := by
      by_contra h2; rcases lt_or_gt_of_ne h2 with hlt | hgt
      · have : 2 ^ (p.2 + 1) ≤ 2 ^ p'.2 := Nat.pow_le_pow_right (by decide) hlt; omega
      · have : 2 ^ (p'.2 + 1) ≤ 2 ^ p.2 := Nat.pow_le_pow_right (by decide) hgt; omega
    exact Prod.ext heq1 heq2
  have hsum_shells :
      (∑ u ∈ BigU, ∫ x, R15Gram.mixedKernel s s q u y x) ≤
        ∑ p ∈ Finset.range L ×ˢ Finset.range L, ∑ u ∈ Shell p, ∫ x, R15Gram.mixedKernel s s q u y x := by
    rw [← Finset.sum_biUnion hdisj]
    exact Finset.sum_le_sum_of_subset_of_nonneg hcov
      (fun u _ _ => integral_nonneg fun x => mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hunit_shell (p : ℕ × ℕ) (u : (ZMod q)ˣ) (hu : u ∈ Shell p) :
      (∫ x, R15Gram.mixedKernel s s q u y x) ≤
        y * K * Z ^ 2 * (2 * K / (q : ℝ)) *
          (min 1 (2 * ((r_nat * q : ℕ) : ℝ) / (D * (2 : ℝ) ^ p.1))) ^ 2 *
          (min 1 (2 * ((r_nat * q : ℕ) : ℝ) / (D * (2 : ℝ) ^ p.2))) ^ 2 := by
    have hf := (Finset.mem_filter.mp hu).2
    set C := y * K * Z ^ 2 *
      (min 1 (2 * ((r_nat * q : ℕ) : ℝ) / (D * (2 : ℝ) ^ p.1))) ^ 2 *
      (min 1 (2 * ((r_nat * q : ℕ) : ℝ) / (D * (2 : ℝ) ^ p.2))) ^ 2
    have hC_nn : 0 ≤ C := by positivity
    let g : ℝ → ℝ := (Set.Icc (-(K / (q : ℝ))) (K / (q : ℝ))).indicator (fun _ => C)
    have hint_g : Integrable g := (integrableOn_const (by simp)).integrable_indicator measurableSet_Icc
    have hint_k : Integrable (R15Gram.mixedKernel s s q u y) :=
      R15Gram.mixed_integrable ha hs.cont hs.cont hs.supp hs.supp u hypos
    have hmono : (∫ x, R15Gram.mixedKernel s s q u y x) ≤ ∫ x, g x := by
      refine integral_mono hint_k hint_g fun x => ?_
      by_cases hpos : 0 < R15Gram.mixedKernel s s q u y x
      · obtain ⟨_, hx, hx', hbd⟩ := shifted_mixedKernel_support_and_bound ha hK hba hs hy u hpos
        have hxI : x ∈ Set.Icc (-(K / (q : ℝ))) (K / (q : ℝ)) := abs_le.mp hx
        unfold g; rw [Set.indicator_of_mem hxI]
        have hp1 : R15.peak D (x - R15Gram.shift q u + (b : ℝ) / (r_nat : ℝ)) ≤
            min 1 (2 * ((r_nat * q : ℕ) : ℝ) / (D * (2 : ℝ) ^ p.1)) := by
          refine (peak_shifted_minus_le hr b hDpos hK hqK hx hf.1).trans (min_le_min le_rfl ?_)
          have hge : (2 : ℝ) ^ p.1 ≤ |(shiftRepMinus q r_nat b u : ℝ)| := by
            rw [← natAbs_cast_real]; exact_mod_cast hf.2.2.1
          gcongr
        have hp2 : R15.peak D (R15Gram.shift q u⁻¹ - x / ((q : ℝ) ^ 2 * (x ^ 2 + y ^ 2)) + (b : ℝ) / (r_nat : ℝ)) ≤
            min 1 (2 * ((r_nat * q : ℕ) : ℝ) / (D * (2 : ℝ) ^ p.2)) := by
          refine (peak_shifted_plus_le hr b hDpos hK hqK hx' hf.2.1).trans (min_le_min le_rfl ?_)
          have hge : (2 : ℝ) ^ p.2 ≤ |(shiftRepPlus q r_nat b u : ℝ)| := by
            rw [← natAbs_cast_real]; exact_mod_cast hf.2.2.2.2.1
          gcongr
        have hp1_sq := pow_le_pow_left₀ (R15.peak_pos _ _).le hp1 2
        have hp2_sq := pow_le_pow_left₀ (R15.peak_pos _ _).le hp2 2
        refine hbd.trans ?_
        unfold C
        exact mul_le_mul (mul_le_mul_of_nonneg_left hp1_sq (by positivity)) hp2_sq (sq_nonneg _) (by positivity)
      · exact (le_of_not_gt hpos).trans (Set.indicator_nonneg (fun _ _ => hC_nn) _)
    refine hmono.trans ?_
    unfold g
    have hneg_le : -(K / (q : ℝ)) ≤ K / (q : ℝ) := by
      have hKq : 0 ≤ K / (q : ℝ) := by positivity
      linarith
    rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
      Real.volume_real_Icc_of_le hneg_le]
    unfold C; ring_nf; exact le_rfl
  let F (k : ℕ) : ℝ := (2 : ℝ) ^ k * (min 1 ((2 * ((r_nat * q : ℕ) : ℝ) / D) / (2 : ℝ) ^ k)) ^ 2
  have hstep :
      (∑ p ∈ Finset.range L ×ˢ Finset.range L, ∑ u ∈ Shell p, ∫ x, R15Gram.mixedKernel s s q u y x) ≤
      ∑ p ∈ Finset.range L ×ˢ Finset.range L,
        (y * K * Z ^ 2 * (64 * K * (τ : ℝ) / (q : ℝ) ^ 2)) * F p.1 * F p.2 := by
    refine Finset.sum_le_sum fun p _ => ?_
    refine (Finset.sum_le_sum fun u hu => hunit_shell p u hu).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcard := dyadic_shifted_unit_shell_card hr b hK hqK hτ p.1 p.2
    refine (mul_le_mul_of_nonneg_right hcard (by positivity)).trans_eq ?_
    unfold F
    rw [div_div, div_div]; ring
  rw [sum_product_factor] at hstep
  refine (hsum_shells.trans hstep).trans ?_
  have hαpos : 0 < 2 * ((r_nat * q : ℕ) : ℝ) / D := by push_cast; positivity
  have hdF : (∑ i ∈ Finset.range L, F i) ≤ 4 * (2 * ((r_nat * q : ℕ) : ℝ) / D) := dyadic_min_sq_sum_le hαpos L
  have hFnn : 0 ≤ ∑ i ∈ Finset.range L, F i := Finset.sum_nonneg fun _ _ => by unfold F; positivity
  calc y * K * Z ^ 2 * (64 * K * (τ : ℝ) / (q : ℝ) ^ 2) * (∑ i ∈ Finset.range L, F i) * (∑ j ∈ Finset.range L, F j)
      ≤ y * K * Z ^ 2 * (64 * K * (τ : ℝ) / (q : ℝ) ^ 2) *
          (4 * (2 * ((r_nat * q : ℕ) : ℝ) / D)) * (4 * (2 * ((r_nat * q : ℕ) : ℝ) / D)) := by gcongr
    _ = y * K * Z ^ 2 * (4096 * K * (τ : ℝ) * (r_nat : ℝ) ^ 2 / D ^ 2) := by
        push_cast; field_simp [hqpos.ne', hDpos.ne']; ring

private theorem fiber_sum_shifted_mixedKernel_le {s : ℍ → ℂ} {a b_hi K Z D y : ℝ}
    {q r_nat τ : ℕ} [NeZero q] (hr : 1 ≤ r_nat) (b : ℤ)
    (ha : 0 < a) (hK : 1 ≤ K) (hba : b_hi ≤ K ^ 2 * a) (hD : 1 ≤ D)
    (hs : ShiftedPeakBound s a b_hi Z D ((b : ℝ) / (r_nat : ℝ))) (hy : y ∈ Set.Icc a b_hi)
    (hτ : ∀ m : ℕ, 0 < m → m ≤ (r_nat * q) ^ 2 → m.divisors.card ≤ τ) :
    (∑ u : (ZMod q)ˣ, ∫ x, R15Gram.mixedKernel s s q u y x) ≤
      y * K * Z ^ 2 *
        (80 * K ^ 2 * (r_nat : ℝ) * min ((q : ℝ)⁻¹) D⁻¹ + 4096 * K * (τ : ℝ) * (r_nat : ℝ) ^ 2 / D ^ 2) := by
  have hypos : 0 < y := ha.trans_le hy.1
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  have hrpos : (0 : ℝ) < (r_nat : ℝ) := Nat.cast_pos.mpr hr
  have hr1 : (1 : ℝ) ≤ (r_nat : ℝ) := by exact_mod_cast hr
  have hDpos : 0 < D := by linarith
  by_cases hqK : (q : ℝ) < 4 * K * (r_nat : ℝ)
  · have hcard : (Fintype.card (ZMod q)ˣ : ℝ) ≤ (q : ℝ) := by
      have h1 : Fintype.card (ZMod q)ˣ ≤ Fintype.card (ZMod q) :=
        Fintype.card_le_of_injective (fun u : (ZMod q)ˣ => (u : ZMod q)) (fun _ _ h => Units.ext h)
      rw [ZMod.card q] at h1; exact_mod_cast h1
    have hceil : ((⌈2 * K / (q : ℝ)⌉₊ : ℝ) + 1) ≤ 4 * K := by
      have h1 : (⌈2 * K / (q : ℝ)⌉₊ : ℝ) < 2 * K / (q : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
      have h2 : 2 * K / (q : ℝ) ≤ 2 * K := div_le_self (by positivity) (by exact_mod_cast NeZero.one_le)
      linarith
    have hunit (u : (ZMod q)ˣ) :
        (∫ x, R15Gram.mixedKernel s s q u y x) ≤ y * K * Z ^ 2 * min (2 * K / (q : ℝ)) (16 * K / D) := by
      refine (shifted_single_unit_integral_le ha hK hba hD hs hy u).trans ?_
      refine mul_le_mul_of_nonneg_left (min_le_min le_rfl ?_) (by positivity)
      exact div_le_div_of_nonneg_right (by linarith) hDpos.le
    have hsum :
        (∑ u : (ZMod q)ˣ, ∫ x, R15Gram.mixedKernel s s q u y x) ≤
          (q : ℝ) * (y * K * Z ^ 2 * min (2 * K / (q : ℝ)) (16 * K / D)) := by
      refine (Finset.sum_le_sum fun u _ => hunit u).trans ?_
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hcard (by positivity)
    have hmin : (q : ℝ) * min (2 * K / (q : ℝ)) (16 * K / D) ≤
        64 * K ^ 2 * (r_nat : ℝ) * min ((q : ℝ)⁻¹) D⁻¹ := by
      rw [mul_min_of_nonneg _ _ hqpos.le, mul_min_of_nonneg _ _ (by positivity)]
      refine min_le_min ?_ ?_
      · rw [mul_div_cancel₀ _ hqpos.ne']
        have h1 : (4 * K * (r_nat : ℝ))⁻¹ ≤ (q : ℝ)⁻¹ := inv_anti₀ hqpos hqK.le
        have h2 : 2 * K ≤ 64 * K ^ 2 * (r_nat : ℝ) * (4 * K * (r_nat : ℝ))⁻¹ := by
          have : 64 * K ^ 2 * (r_nat : ℝ) * (4 * K * (r_nat : ℝ))⁻¹ = 16 * K := by
            field_simp [show K ≠ 0 by linarith, hrpos.ne']; ring
          linarith
        exact h2.trans (mul_le_mul_of_nonneg_left h1 (by positivity))
      · calc (q : ℝ) * (16 * K / D) ≤ (4 * K * (r_nat : ℝ)) * (16 * K / D) := by gcongr
          _ = 64 * K ^ 2 * (r_nat : ℝ) * D⁻¹ := by ring
    refine hsum.trans ?_
    have hle1 : (q : ℝ) * (y * K * Z ^ 2 * min (2 * K / (q : ℝ)) (16 * K / D)) ≤
        y * K * Z ^ 2 * (64 * K ^ 2 * (r_nat : ℝ) * min ((q : ℝ)⁻¹) D⁻¹) := by
      calc _ = y * K * Z ^ 2 * ((q : ℝ) * min (2 * K / (q : ℝ)) (16 * K / D)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hmin (by positivity)
    refine hle1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have hnn_m : 0 ≤ min ((q : ℝ)⁻¹) D⁻¹ := le_min (by positivity) (by positivity)
    have hnn_r : 0 ≤ 4096 * K * (τ : ℝ) * (r_nat : ℝ) ^ 2 / D ^ 2 := by positivity
    have hnn_krm : 0 ≤ K ^ 2 * (r_nat : ℝ) * min ((q : ℝ)⁻¹) D⁻¹ := by positivity
    linarith
  · push Not at hqK
    let Small := (Finset.univ : Finset (ZMod q)ˣ).filter
      (fun u => |(shiftRepMinus q r_nat b u : ℝ)| ≤ 2 * K * (r_nat : ℝ) ∨
                |(shiftRepPlus q r_nat b u : ℝ)| ≤ 2 * K * (r_nat : ℝ))
    let Big := (Finset.univ : Finset (ZMod q)ˣ).filter
      (fun u => ¬ (|(shiftRepMinus q r_nat b u : ℝ)| ≤ 2 * K * (r_nat : ℝ) ∨
                   |(shiftRepPlus q r_nat b u : ℝ)| ≤ 2 * K * (r_nat : ℝ)))
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun u : (ZMod q)ˣ => |(shiftRepMinus q r_nat b u : ℝ)| ≤ 2 * K * (r_nat : ℝ) ∨
                            |(shiftRepPlus q r_nat b u : ℝ)| ≤ 2 * K * (r_nat : ℝ))]
    have h2Kq : 2 * K / (q : ℝ) ≤ 1 := by
      rw [div_le_one hqpos]; nlinarith
    have hceil : ((⌈2 * K / (q : ℝ)⌉₊ : ℝ) + 1) ≤ 2 := by
      have : ⌈2 * K / (q : ℝ)⌉₊ ≤ 1 := Nat.ceil_le.mpr (by exact_mod_cast h2Kq)
      have : (⌈2 * K / (q : ℝ)⌉₊ : ℝ) ≤ 1 := by exact_mod_cast this
      linarith
    have hsmall : (∑ u ∈ Small, ∫ x, R15Gram.mixedKernel s s q u y x) ≤
        y * K * Z ^ 2 * (80 * K ^ 2 * (r_nat : ℝ) * min ((q : ℝ)⁻¹) D⁻¹) := by
      have hunit (u : (ZMod q)ˣ) :
          (∫ x, R15Gram.mixedKernel s s q u y x) ≤ y * K * Z ^ 2 * (8 * K * min ((q : ℝ)⁻¹) D⁻¹) := by
        refine (shifted_single_unit_integral_le ha hK hba hD hs hy u).trans ?_
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [mul_min_of_nonneg _ _ (by positivity)]
        refine min_le_min ?_ ?_
        · rw [div_eq_mul_inv]; nlinarith [show (0 : ℝ) ≤ (q : ℝ)⁻¹ by positivity]
        · calc 4 * ((⌈2 * K / (q : ℝ)⌉₊ : ℝ) + 1) / D ≤ 4 * 2 / D := by gcongr
            _ = 8 * D⁻¹ := by rw [div_eq_mul_inv]; ring
            _ ≤ 8 * K * D⁻¹ := by nlinarith [show (0 : ℝ) ≤ D⁻¹ by positivity]
      calc ∑ u ∈ Small, ∫ x, R15Gram.mixedKernel s s q u y x
          ≤ ∑ _u ∈ Small, (y * K * Z ^ 2 * (8 * K * min ((q : ℝ)⁻¹) D⁻¹)) := Finset.sum_le_sum fun u _ => hunit u
        _ = (Small.card : ℝ) * (y * K * Z ^ 2 * (8 * K * min ((q : ℝ)⁻¹) D⁻¹)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (10 * K * (r_nat : ℝ)) * (y * K * Z ^ 2 * (8 * K * min ((q : ℝ)⁻¹) D⁻¹)) :=
            mul_le_mul_of_nonneg_right (small_shifted_rep_units_card hr b hK) (by positivity)
        _ = y * K * Z ^ 2 * (80 * K ^ 2 * (r_nat : ℝ) * min ((q : ℝ)⁻¹) D⁻¹) := by ring
    have hbig := fiber_sum_shifted_bigU_le hr b ha hK hba hD hqK hs hy hτ
    linarith

theorem costAt_shifted_peak_le {s : ℍ → ℂ} {a b_hi K Z D : ℝ} {q r_nat τ : ℕ} [NeZero q]
    (hr : 1 ≤ r_nat) (b : ℤ)
    (ha : 0 < a) (hab : a ≤ b_hi) (hK : 1 ≤ K) (hba : b_hi ≤ K ^ 2 * a) (hD : 1 ≤ D)
    (hs : ShiftedPeakBound s a b_hi Z D ((b : ℝ) / (r_nat : ℝ)))
    (hτ : ∀ m : ℕ, 0 < m → m ≤ (r_nat * q) ^ 2 → m.divisors.card ≤ τ) :
    R15.costAt s s a b_hi q ≤
      Real.log (b_hi / a) * K * Z ^ 2 *
        (80 * K ^ 2 * (r_nat : ℝ) * min ((q : ℝ)⁻¹) D⁻¹ + 4096 * K * (τ : ℝ) * (r_nat : ℝ) ^ 2 / D ^ 2) := by
  have hbpos : 0 < b_hi := ha.trans_le hab
  set W : ℝ := K * Z ^ 2 *
    (80 * K ^ 2 * (r_nat : ℝ) * min ((q : ℝ)⁻¹) D⁻¹ + 4096 * K * (τ : ℝ) * (r_nat : ℝ) ^ 2 / D ^ 2)
  have hf (u : (ZMod q)ˣ) := R15Gram.mixed_orbital_integrable ha hs.cont hs.cont hs.supp hs.supp u
  unfold R15.costAt
  rw [← integral_finsetSum _ (fun u _ => hf u)]
  have hint_inv : IntegrableOn (fun y : ℝ => W * y⁻¹) (Set.Icc a b_hi) :=
    (continuousOn_const.mul (continuousOn_id.inv₀ fun (y : ℝ) (hy : y ∈ Set.Icc a b_hi) => (ha.trans_le hy.1).ne')).integrableOn_Icc
  have hle :
      (∫ y in Set.Icc a b_hi, ∑ u : (ZMod q)ˣ, (y ^ 2)⁻¹ * ∫ x, R15Gram.mixedKernel s s q u y x) ≤
        ∫ y in Set.Icc a b_hi, W * y⁻¹ := by
    refine integral_mono_ae (integrable_finsetSum _ (fun u _ => hf u)) hint_inv ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
    have hypos : 0 < y := ha.trans_le hy.1
    rw [← Finset.mul_sum]
    have hfib : (∑ u : (ZMod q)ˣ, ∫ x, R15Gram.mixedKernel s s q u y x) ≤ y * W :=
      (fiber_sum_shifted_mixedKernel_le hr b ha hK hba hD hs hy hτ).trans_eq (by unfold W; ring)
    refine (mul_le_mul_of_nonneg_left hfib (by positivity)).trans_eq ?_
    field_simp [hypos.ne']
  refine hle.trans_eq ?_
  rw [integral_const_mul]
  have hlog : (∫ y in Set.Icc a b_hi, y⁻¹) = Real.log (b_hi / a) := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
    have hderiv : ∀ y ∈ Set.uIcc a b_hi, HasDerivAt Real.log y⁻¹ y := fun y hy => by
      rw [Set.uIcc_of_le hab] at hy; exact Real.hasDerivAt_log (ha.trans_le hy.1).ne'
    have hint : IntervalIntegrable (fun y : ℝ => y⁻¹) volume a b_hi :=
      (continuousOn_id.inv₀ fun y hy => by rw [Set.uIcc_of_le hab] at hy; exact (ha.trans_le hy.1).ne').intervalIntegrable
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, Real.log_div hbpos.ne' ha.ne']
  rw [hlog]; unfold W; ring

theorem off_shifted_peak_le (N : ℕ) [NeZero N] {s : ℍ → ℂ} {a b_hi K Z D : ℝ} {r_nat τ : ℕ}
    (hr : 1 ≤ r_nat) (b : ℤ)
    (ha : 0 < a) (hab : a ≤ b_hi) (hK : 1 ≤ K) (hba : b_hi ≤ K ^ 2 * a) (hD : 1 ≤ D)
    (hs : ShiftedPeakBound s a b_hi Z D ((b : ℝ) / (r_nat : ℝ)))
    (hτ : ∀ m : ℕ, 0 < m → m ≤ (r_nat * ⌊1 / a⌋₊) ^ 2 → m.divisors.card ≤ τ) :
    R15.off N s s a b_hi ≤
      Real.log (b_hi / a) * K * Z ^ 2 * (N : ℝ)⁻¹ *
        (80 * K ^ 2 * (r_nat : ℝ) * (1 + Real.log (max 1 (1 / (a * (N : ℝ))))) +
          4096 * K * (τ : ℝ) * (r_nat : ℝ) ^ 2 / (a * D ^ 2)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hlog_nn : 0 ≤ Real.log (b_hi / a) := Real.log_nonneg ((one_le_div ha).mpr hab)
  have hZ := hs.hZ
  set M : ℕ := ⌊1 / (a * (N : ℝ))⌋₊
  have hq_le_a (q : R13Mass.EisensteinDenominator N) (hq : q ∈ R15Gram.moduli N a) :
      q.val ≤ ⌊1 / a⌋₊ := Nat.le_floor ((R15Gram.mem_moduli q).mp hq)
  have hstep :
      R15.off N s s a b_hi ≤
        Real.log (b_hi / a) * K * Z ^ 2 *
          ∑ q ∈ R15Gram.moduli N a,
            (80 * K ^ 2 * (r_nat : ℝ) * (q.val : ℝ)⁻¹ + 4096 * K * (τ : ℝ) * (r_nat : ℝ) ^ 2 / D ^ 2) := by
    unfold R15.off
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun q hq => ?_
    let : NeZero q.val := ⟨q.property.1.ne'⟩
    have hτq : ∀ m : ℕ, 0 < m → m ≤ (r_nat * q.val) ^ 2 → m.divisors.card ≤ τ := fun m hm hmq =>
      hτ m hm (hmq.trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left r_nat (hq_le_a q hq)) 2))
    refine (costAt_shifted_peak_le hr b ha hab hK hba hD hs hτq).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)) le_rfl
  refine hstep.trans ?_
  have hsum_inv :
      (∑ q ∈ R15Gram.moduli N a, (q.val : ℝ)⁻¹) ≤
        (N : ℝ)⁻¹ * (1 + Real.log (max 1 (1 / (a * (N : ℝ))))) := by
    let φ (q : R13Mass.EisensteinDenominator N) : ℕ := q.val / N
    have hq_eq (q : R13Mass.EisensteinDenominator N) : N * φ q = q.val := Nat.mul_div_cancel' q.property.2
    have hinj : Set.InjOn φ (R15Gram.moduli N a : Set (R13Mass.EisensteinDenominator N)) :=
      fun q _ r _ hqr => Subtype.ext (by rw [← hq_eq q, hqr, hq_eq r])
    have hmem (q : R13Mass.EisensteinDenominator N) (hq : q ∈ R15Gram.moduli N a) : φ q ∈ Finset.Icc 1 M := by
      refine Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd q.property.1 q.property.2) (NeZero.pos N), ?_⟩
      apply Nat.le_floor
      rw [div_mul_eq_div_div, le_div_iff₀' hNpos, ← Nat.cast_mul, hq_eq]
      exact (R15Gram.mem_moduli q).mp hq
    have hrew : (∑ q ∈ R15Gram.moduli N a, (q.val : ℝ)⁻¹) =
        (N : ℝ)⁻¹ * ∑ k ∈ (R15Gram.moduli N a).image φ, ((k : ℝ)⁻¹) := by
      rw [Finset.sum_image hinj, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => by rw [← hq_eq q, Nat.cast_mul, mul_inv]
    rw [hrew]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmem) (fun _ _ _ => by positivity)).trans ?_
    refine (harmonic_sum_le M).trans ?_
    refine add_le_add le_rfl (Real.log_le_log (by positivity) (max_le_max le_rfl ?_))
    exact Nat.floor_le (by positivity)
  have hcard : ((R15Gram.moduli N a).card : ℝ) ≤ (N : ℝ)⁻¹ / a := by
    let φ (q : R13Mass.EisensteinDenominator N) : ℕ := q.val / N
    have hq_eq (q : R13Mass.EisensteinDenominator N) : N * φ q = q.val := Nat.mul_div_cancel' q.property.2
    have hinj : Set.InjOn φ (R15Gram.moduli N a : Set (R13Mass.EisensteinDenominator N)) :=
      fun q _ r _ hqr => Subtype.ext (by rw [← hq_eq q, hqr, hq_eq r])
    have hmem (q : R13Mass.EisensteinDenominator N) (hq : q ∈ R15Gram.moduli N a) : φ q ∈ Finset.Icc 1 M := by
      refine Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd q.property.1 q.property.2) (NeZero.pos N), ?_⟩
      apply Nat.le_floor
      rw [div_mul_eq_div_div, le_div_iff₀' hNpos, ← Nat.cast_mul, hq_eq]
      exact (R15Gram.mem_moduli q).mp hq
    have hc : (R15Gram.moduli N a).card ≤ M := by
      calc (R15Gram.moduli N a).card = ((R15Gram.moduli N a).image φ).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.Icc 1 M).card := Finset.card_le_card (Finset.image_subset_iff.mpr hmem)
        _ = M := by simp
    calc ((R15Gram.moduli N a).card : ℝ) ≤ (M : ℝ) := by exact_mod_cast hc
      _ ≤ 1 / (a * (N : ℝ)) := Nat.floor_le (by positivity)
      _ = (N : ℝ)⁻¹ / a := by field_simp [ha.ne', hNpos.ne']
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
  have h1 : 80 * K ^ 2 * (r_nat : ℝ) * (∑ q ∈ R15Gram.moduli N a, (q.val : ℝ)⁻¹) ≤
      (N : ℝ)⁻¹ * (80 * K ^ 2 * (r_nat : ℝ) * (1 + Real.log (max 1 (1 / (a * (N : ℝ)))))) := by
    calc _ ≤ 80 * K ^ 2 * (r_nat : ℝ) * ((N : ℝ)⁻¹ * (1 + Real.log (max 1 (1 / (a * (N : ℝ)))))) :=
          mul_le_mul_of_nonneg_left hsum_inv (by positivity)
      _ = _ := by ring
  have h2 : ((R15Gram.moduli N a).card : ℝ) * (4096 * K * (τ : ℝ) * (r_nat : ℝ) ^ 2 / D ^ 2) ≤
      (N : ℝ)⁻¹ * (4096 * K * (τ : ℝ) * (r_nat : ℝ) ^ 2 / (a * D ^ 2)) := by
    calc _ ≤ ((N : ℝ)⁻¹ / a) * (4096 * K * (τ : ℝ) * (r_nat : ℝ) ^ 2 / D ^ 2) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = _ := by ring
  calc Real.log (b_hi / a) * K * Z ^ 2 * _
      ≤ Real.log (b_hi / a) * K * Z ^ 2 *
          ((N : ℝ)⁻¹ * (80 * K ^ 2 * (r_nat : ℝ) * (1 + Real.log (max 1 (1 / (a * (N : ℝ))))) +
            4096 * K * (τ : ℝ) * (r_nat : ℝ) ^ 2 / (a * D ^ 2))) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        linarith
    _ = _ := by ring

/-! ### 4. Twisted smooth packet `ShiftedPeakBound`, `positiveCost`, and `watt_smooth_sieve_shifted_discrete` -/

theorem twisted_packet_shifted_peakBound {W : ℝ → ℂ} {M K U d : ℝ} {ε b : ℤ} {r_nat : ℕ}
    (hr : 1 ≤ r_nat) (hM : 1 ≤ M) (hK : 0 ≤ K) (hU : |U| ≤ 4) (hd : 0 < d) (hε : |ε| = 1)
    (hW : ContDiff ℝ 2 W)
    (hsupp : ∀ x ∉ Set.Icc (M / 2) (2 * M), W x = 0)
    (hderiv : ∀ k : ℕ, k ≤ 2 → ∀ x, ‖iteratedDeriv k W x‖ ≤ K * M ^ (-(k : ℤ))) :
    ShiftedPeakBound
      (R15Gram.packet ε (R15Spec.profile U d) (Finset.Icc 1 ⌊2 * M⌋₊)
        (fun m => W (m : ℝ) * crossCuspExp ((b : ℝ) * (m : ℝ) / (r_nat : ℝ))))
      (lowHeight d M) (2 * highHeight d M) (850 * hatC2 * K * M) M
      (((ε * b : ℤ) : ℝ) / (r_nat : ℝ)) := by
  have hp := smooth_packet_peakBound hM hK hU hd hε hW hsupp hderiv
  have hMpos : 0 < M := by linarith
  have hha : 0 < lowHeight d M := (R15.broad_heights hd hMpos).1
  -- Rewrite the twisted packet as a horizontal translate of the untwisted packet.
  have hshift_eq : ∀ z : ℍ,
      R15Gram.packet ε (R15Spec.profile U d) (Finset.Icc 1 ⌊2 * M⌋₊)
        (fun m => W (m : ℝ) * crossCuspExp ((b : ℝ) * (m : ℝ) / (r_nat : ℝ))) z =
      R15Gram.packet ε (R15Spec.profile U d) (Finset.Icc 1 ⌊2 * M⌋₊)
        (fun m => W (m : ℝ))
        (R15Gram.point (z.re + ((ε * b : ℤ) : ℝ) / (r_nat : ℝ)) z.im) := fun z => by
    have hε2 : (ε : ℝ) * (ε : ℝ) = 1 := by
      have : (ε : ℝ) = 1 ∨ (ε : ℝ) = -1 := by
        rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp (by exact_mod_cast hε : |(ε : ℝ)| = 1) with h | h
        · left; exact h
        · right; exact h
      rcases this with h | h <;> rw [h] <;> norm_num
    have hz_eq : z = R15Gram.point z.re z.im :=
      UpperHalfPlane.ext (Complex.ext (R15Gram.point_re z.re z.im_pos).symm (R15Gram.point_im z.re z.im_pos).symm)
    conv_lhs => rw [hz_eq]
    rw [R15Gram.packet_point _ _ _ _ _ z.im_pos, R15Gram.packet_point _ _ _ _ _ z.im_pos]
    refine Finset.sum_congr rfl fun m _ => ?_
    have hph : crossCuspExp ((b : ℝ) * (m : ℝ) / (r_nat : ℝ)) * cuspPhase (ε * (m : ℤ)) z.re =
        cuspPhase (ε * (m : ℤ)) (z.re + ((ε * b : ℤ) : ℝ) / (r_nat : ℝ)) := by
      unfold crossCuspExp cuspPhase
      rw [← Complex.exp_add]
      congr 1
      have hrne : (r_nat : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have harg : (b : ℝ) * (m : ℝ) / (r_nat : ℝ) + (ε : ℝ) * (m : ℝ) * z.re =
          (ε : ℝ) * (m : ℝ) * (z.re + ((ε * b : ℤ) : ℝ) / (r_nat : ℝ)) := by
        push_cast; field_simp [hrne]; linear_combination -(b : ℝ) * (m : ℝ) * hε2
      have hC : (((b : ℝ) * (m : ℝ) / (r_nat : ℝ) + (ε : ℝ) * (m : ℝ) * z.re : ℝ) : ℂ) =
          ((((ε : ℝ) * (m : ℝ) * (z.re + ((ε * b : ℤ) : ℝ) / (r_nat : ℝ))) : ℝ) : ℂ) := by
        rw [harg]
      push_cast at hC ⊢
      linear_combination (2 * (Real.pi : ℂ) * Complex.I) * hC
    linear_combination (W (m : ℝ) * ((Real.sqrt z.im : ℂ) * R15Spec.profile U d (2 * Real.pi * (m : ℝ) * z.im))) * hph
  refine ⟨R15Gram.packet_continuous ε (R15Spec.profile_smooth U hd).continuous _ _, ?_, hp.hZ, ?_⟩
  · intro z hz
    rw [hshift_eq z]
    apply hp.supp
    rwa [R15Gram.point_im _ z.im_pos]
  · intro x y hy
    have hypos : 0 < y := hha.trans_le hy.1
    rw [hshift_eq (R15Gram.point x y), R15Gram.point_re _ hypos, R15Gram.point_im _ hypos]
    exact hp.pointwise (x + ((ε * b : ℤ) : ℝ) / (r_nat : ℝ)) y hy

theorem positiveCost_shifted_smooth_le (N : ℕ) [NeZero N] {W : ℝ → ℂ} {M K Y₁ U d : ℝ}
    {ε b : ℤ} {r_nat τ : ℕ}
    (hr : 1 ≤ r_nat) (hM : 1 ≤ M) (hK : 0 ≤ K) (hY₁ : 1 ≤ Y₁) (hU : |U| ≤ 4) (hε : |ε| = 1)
    (hd_lo : R15Spec.small / Y₁ ≤ d)
    (hW : ContDiff ℝ 2 W)
    (hsupp : ∀ x ∉ Set.Icc (M / 2) (2 * M), W x = 0)
    (hderiv : ∀ k : ℕ, k ≤ 2 → ∀ x, ‖iteratedDeriv k W x‖ ≤ K * M ^ (-(k : ℤ)))
    (hτ : ∀ m : ℕ, 0 < m → m ≤ (r_nat * ⌊1 / lowHeight (R15Spec.small / Y₁) M⌋₊) ^ 2 → m.divisors.card ≤ τ) :
    let S := Finset.Icc 1 ⌊2 * M⌋₊
    let c : ℕ → ℂ := fun m => W (m : ℝ) * crossCuspExp ((b : ℝ) * (m : ℝ) / (r_nat : ℝ))
    let aY := lowHeight (R15Spec.small / Y₁) M
    R15Spec.positiveCost N ε (R15Spec.profile U d) S c ≤
      54 * K ^ 2 * M +
      18 * heightK * (850 * hatC2 * K) ^ 2 * (N : ℝ)⁻¹ *
        (80 * heightK ^ 2 * (r_nat : ℝ) * (1 + Real.log (max 1 (1 / aY))) * M ^ 2 +
          4096 * heightK * (τ : ℝ) * (r_nat : ℝ) ^ 2 * (1 / aY)) := by
  intro S c aY
  have hMpos : 0 < M := by linarith
  have hYpos : 0 < Y₁ := by linarith
  have hsm := R15Spec.small_pos
  have hdY : 0 < R15Spec.small / Y₁ := div_pos hsm hYpos
  have hd : 0 < d := hdY.trans_le hd_lo
  obtain ⟨ha, hab, hlog⟩ := R15.broad_heights hd hMpos
  have haY_pos : 0 < aY := (R15.broad_heights hdY hMpos).1
  have haY_le : aY ≤ lowHeight d M := by
    unfold aY lowHeight
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hd_lo (Real.exp_pos _).le) (by positivity)
  have hinv_le : 1 / lowHeight d M ≤ 1 / aY :=
    one_div_le_one_div_of_le haY_pos haY_le
  have hε0 : ε ≠ 0 := by intro h; simp [h] at hε
  have hpkt_eq :
      R15Gram.packet ε (R15Spec.profile U d) S c =
        R15Gram.packet ε (R15Spec.profile U d) (R15.leftBand M) c := by
    funext z
    unfold R15Gram.packet
    symm
    refine Finset.sum_subset ?_ ?_
    · intro m hm
      obtain ⟨h1, h2⟩ := (R15.mem_leftBand hMpos).mp hm
      refine Finset.mem_Icc.mpr ⟨?_, Nat.le_floor h2⟩
      have : (0 : ℝ) < (m : ℝ) := by linarith
      exact_mod_cast this
    · intro m _ hnot
      have hnot_mem : (m : ℝ) ∉ Set.Icc (M / 2) (2 * M) := fun hmem =>
        hnot ((R15.mem_leftBand hMpos).mpr hmem)
      dsimp only [c]
      rw [hsupp (m : ℝ) hnot_mem, zero_mul, zero_mul]
  have hpos_eq :
      R15Spec.positiveCost N ε (R15Spec.profile U d) S c =
        R15Spec.positiveCost N ε (R15Spec.profile U d) (R15.leftBand M) c := by
    unfold R15Spec.positiveCost
    rw [hpkt_eq]
  rw [hpos_eq]
  have hsc : R15Gram.ScaledSupport (R15Spec.profile U d) (R15.leftBand M)
      (lowHeight d M) (2 * highHeight d M) :=
    R15.broad_scaled U hd hMpos fun _ hm => (R15.mem_leftBand hMpos).mp hm
  have hps := R15.positive_single N hε0 ha hab (R15Spec.profile_smooth U hd).continuous hsc
    (R15Gram.profile_bound U d) c
  have hdiag : coeffSq (R15.leftBand M) c ≤ 3 * M * K ^ 2 := by
    unfold coeffSq
    refine (Finset.sum_le_card_nsmul _ _ (K ^ 2) fun m _ => ?_).trans ?_
    · have h0 : ‖c m‖ ≤ K := by
        dsimp only [c]
        rw [norm_mul, crossCuspExp_norm, mul_one]
        simpa [iteratedDeriv_zero] using hderiv 0 (by decide) (m : ℝ)
      exact pow_le_pow_left₀ (norm_nonneg _) h0 2
    · rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (R15.left_card hM) (sq_nonneg K)
  have hpeak : ShiftedPeakBound
      (R15Gram.packet ε (R15Spec.profile U d) (R15.leftBand M) c)
      (lowHeight d M) (2 * highHeight d M) (850 * hatC2 * K * M) M
      (((ε * b : ℤ) : ℝ) / (r_nat : ℝ)) := by
    rw [← hpkt_eq]
    exact twisted_packet_shifted_peakBound hr hM hK hU hd hε hW hsupp hderiv
  have hτ_d : ∀ m : ℕ, 0 < m → m ≤ (r_nat * ⌊1 / lowHeight d M⌋₊) ^ 2 → m.divisors.card ≤ τ :=
    fun m hm hmd =>
      hτ m hm (hmd.trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left r_nat (Nat.floor_mono hinv_le)) 2))
  have hoff := off_shifted_peak_le N hr (ε * b) ha hab one_le_heightK
    (two_highHeight_le_heightK_sq hd hMpos) hM hpeak hτ_d
  refine hps.trans (add_le_add ?_ ?_)
  · calc
      Real.log (2 * highHeight d M / lowHeight d M) * coeffSq (R15.leftBand M) c
          ≤ 18 * (3 * M * K ^ 2) := mul_le_mul hlog hdiag (coeffSq_nonneg _ _) (by norm_num)
      _ = 54 * K ^ 2 * M := by ring
  · refine hoff.trans ?_
    have hKnn : 0 ≤ heightK := le_trans zero_le_one one_le_heightK
    have hMh : 0 ≤ hatC2 := le_trans zero_le_one hatC2_ge_one
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast NeZero.pos N
    have hNinv_le : 1 / (lowHeight d M * (N : ℝ)) ≤ 1 / aY := by
      calc
        1 / (lowHeight d M * (N : ℝ)) = (1 / lowHeight d M) / (N : ℝ) := by rw [div_mul_eq_div_div]
        _ ≤ 1 / lowHeight d M := div_le_self (by positivity) hN1
        _ ≤ 1 / aY := hinv_le
    have hlog_le :
        Real.log (max 1 (1 / (lowHeight d M * (N : ℝ)))) ≤ Real.log (max 1 (1 / aY)) :=
      Real.log_le_log (by positivity) (max_le_max le_rfl hNinv_le)
    have hinv_M2 : 1 / (lowHeight d M * M ^ 2) ≤ (1 / aY) / M ^ 2 := by
      rw [div_div]
      exact one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_right haY_le (sq_nonneg M))
    have hbrack :
        80 * heightK ^ 2 * (r_nat : ℝ) * (1 + Real.log (max 1 (1 / (lowHeight d M * (N : ℝ))))) +
            4096 * heightK * (τ : ℝ) * (r_nat : ℝ) ^ 2 / (lowHeight d M * M ^ 2) ≤
          80 * heightK ^ 2 * (r_nat : ℝ) * (1 + Real.log (max 1 (1 / aY))) +
            4096 * heightK * (τ : ℝ) * (r_nat : ℝ) ^ 2 * ((1 / aY) / M ^ 2) := by
      refine add_le_add ?_ ?_
      · gcongr
      · rw [div_eq_mul_inv (4096 * heightK * (τ : ℝ) * (r_nat : ℝ) ^ 2), ← one_div]
        exact mul_le_mul_of_nonneg_left hinv_M2 (by positivity)
    have hRnn : 0 ≤ 80 * heightK ^ 2 * (r_nat : ℝ) * (1 + Real.log (max 1 (1 / aY))) +
        4096 * heightK * (τ : ℝ) * (r_nat : ℝ) ^ 2 * ((1 / aY) / M ^ 2) := by
      have : 0 ≤ Real.log (max 1 (1 / aY)) := Real.log_nonneg (le_max_left _ _)
      positivity
    calc
      Real.log (2 * highHeight d M / lowHeight d M) * heightK * (850 * hatC2 * K * M) ^ 2 * (N : ℝ)⁻¹ *
          (80 * heightK ^ 2 * (r_nat : ℝ) * (1 + Real.log (max 1 (1 / (lowHeight d M * (N : ℝ))))) +
            4096 * heightK * (τ : ℝ) * (r_nat : ℝ) ^ 2 / (lowHeight d M * M ^ 2))
          ≤ 18 * heightK * (850 * hatC2 * K * M) ^ 2 * (N : ℝ)⁻¹ *
              (80 * heightK ^ 2 * (r_nat : ℝ) * (1 + Real.log (max 1 (1 / aY))) +
                4096 * heightK * (τ : ℝ) * (r_nat : ℝ) ^ 2 * ((1 / aY) / M ^ 2)) := by
            have h1 : Real.log (2 * highHeight d M / lowHeight d M) * heightK * (850 * hatC2 * K * M) ^ 2 * (N : ℝ)⁻¹ ≤
                18 * heightK * (850 * hatC2 * K * M) ^ 2 * (N : ℝ)⁻¹ := by gcongr
            exact mul_le_mul h1 hbrack (by
              have : 0 ≤ Real.log (max 1 (1 / (lowHeight d M * (N : ℝ)))) :=
                Real.log_nonneg (le_max_left _ _)
              positivity) (by positivity)
      _ = 18 * heightK * (850 * hatC2 * K) ^ 2 * (N : ℝ)⁻¹ *
            (80 * heightK ^ 2 * (r_nat : ℝ) * (1 + Real.log (max 1 (1 / aY))) * M ^ 2 +
              4096 * heightK * (τ : ℝ) * (r_nat : ℝ) ^ 2 * (1 / aY)) := by
            field_simp [hMpos.ne']

theorem weightedPrice_zero_shifted_smooth_le (N : ℕ) [NeZero N] {W : ℝ → ℂ} {M K Y₁ : ℝ}
    {ε b : ℤ} {r_nat τ : ℕ}
    (hr : 1 ≤ r_nat) (hM : 1 ≤ M) (hK : 0 ≤ K) (hY₁ : 1 ≤ Y₁) (hε : |ε| = 1)
    (hW : ContDiff ℝ 2 W)
    (hsupp : ∀ x ∉ Set.Icc (M / 2) (2 * M), W x = 0)
    (hderiv : ∀ k : ℕ, k ≤ 2 → ∀ x, ‖iteratedDeriv k W x‖ ≤ K * M ^ (-(k : ℤ)))
    (hτ : ∀ m : ℕ, 0 < m → m ≤ (r_nat * ⌊1 / lowHeight (R15Spec.small / Y₁) M⌋₊) ^ 2 →
      m.divisors.card ≤ τ) :
    let S := Finset.Icc 1 ⌊2 * M⌋₊
    let c : ℕ → ℂ := fun m => W (m : ℝ) * crossCuspExp ((b : ℝ) * (m : ℝ) / (r_nat : ℝ))
    let aY := lowHeight (R15Spec.small / Y₁) M
    weightedPrice N ε Y₁ 0 S c ≤
      R15Spec.priceConstant *
        (54 * K ^ 2 * M +
          18 * heightK * (850 * hatC2 * K) ^ 2 * (N : ℝ)⁻¹ *
            (80 * heightK ^ 2 * (r_nat : ℝ) * (1 + Real.log (max 1 (1 / aY))) * M ^ 2 +
              4096 * heightK * (τ : ℝ) * (r_nat : ℝ) ^ 2 * (1 / aY))) := by
  intro S c aY
  set Q :=
    54 * K ^ 2 * M +
      18 * heightK * (850 * hatC2 * K) ^ 2 * (N : ℝ)⁻¹ *
        (80 * heightK ^ 2 * (r_nat : ℝ) * (1 + Real.log (max 1 (1 / aY))) * M ^ 2 +
          4096 * heightK * (τ : ℝ) * (r_nat : ℝ) ^ 2 * (1 / aY))
  have hQ_nn : 0 ≤ Q := by
    have hKnn : 0 ≤ heightK := le_trans zero_le_one one_le_heightK
    have hMh : 0 ≤ hatC2 := le_trans zero_le_one hatC2_ge_one
    have haY : 0 < aY := (R15.broad_heights (div_pos R15Spec.small_pos (by linarith)) (by linarith)).1
    have hlog : 0 ≤ Real.log (max 1 (1 / aY)) := Real.log_nonneg (le_max_left _ _)
    unfold Q; positivity
  have hS_pos : ∀ n ∈ S, 0 < n := fun n hn => (Finset.mem_Icc.mp hn).1
  have hdom : R15Spec.Dominates N (2 ^ (2 * 0)) S c Q := by
    intro ε' hε' U d hU hd_lo _
    have hU4 : |U| ≤ 4 := by simpa using hU
    have hd_Y : R15Spec.small / Y₁ ≤ d := (div_le_self R15Spec.small_pos.le hY₁).trans hd_lo
    exact positiveCost_shifted_smooth_le N hr hM hK hY₁ hU4 hε' hd_Y hW hsupp hderiv hτ
  have hhol := hdom.hol hQ_nn
  have hord1 := hdom.ordinary (ε := ε) hQ_nn hS_pos hε (by decide : 1 ≤ 2 ^ (2 * 0)) _ (Or.inr rfl)
  have hord2 := hdom.ordinary (ε := -ε) hQ_nn hS_pos (by simpa using hε) (by decide : 1 ≤ 2 ^ (2 * 0)) _ (Or.inl rfl)
  have hexc : weightedExceptionalCost N ε Y₁ S (fun m => conj (c m)) ≤
      (exceptionalMinimum ^ 2)⁻¹ * Q := by
    refine (weightedExceptionalCost_le_positiveCost N ε hY₁ hS_pos c).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact positiveCost_shifted_smooth_le N hr hM hK hY₁ (by simp) (by simpa using hε) le_rfl hW hsupp hderiv hτ
  unfold weightedPrice R15Spec.priceConstant
  simp only [mul_zero, pow_zero, Nat.cast_one, one_pow, mul_one] at hhol hord1 hord2 ⊢
  linarith

/-- **Shifted smooth Watt / Pascadi exceptional Maass large sieve**:
handles a rational linear twist `e(b * m / r_nat)` (`1 ≤ r_nat ≤ Q_lev`, `b : ℤ`) on top of a
smooth weight `W` on `[M/2, 2M]`, giving
`C * K^2 * Q_lev^δ * (Q_lev + r_nat * M + r_nat^2 * Y₁) * M`. -/
theorem watt_smooth_sieve_shifted {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (R₀ S₀ r_nat : ℕ) (b : ℤ) (M Y₁ K : ℝ) (W : ℝ → ℂ),
        1 ≤ R₀ → 1 ≤ S₀ → 1 ≤ r_nat →
        let Q_lev : ℝ := (R₀ : ℝ) * (S₀ : ℝ)
        (r_nat : ℝ) ≤ Q_lev → 1 ≤ M → M ≤ Q_lev → 1 ≤ Y₁ → Y₁ ≤ Q_lev → 0 ≤ K →
        ContDiff ℝ 2 W →
        (∀ x ∉ Set.Icc (M / 2) (2 * M), W x = 0) →
        (∀ k : ℕ, k ≤ 2 → ∀ x, ‖iteratedDeriv k W x‖ ≤ K * M ^ (-(k : ℤ))) →
        ∀ (Qset : Finset (ℕ × ℕ)),
          (∀ q ∈ Qset, R₀ ≤ q.1 ∧ q.1 ≤ 2 * R₀ ∧ S₀ ≤ q.2 ∧ q.2 ≤ 2 * S₀) →
        ∀ (Ω : (ℕ × ℕ) → Type) [∀ q, MeasurableSpace (Ω q)]
          (μ : ∀ q, ℕ → Measure (Ω q))
          (B : ∀ q, Ω q → ℕ → ℂ) (a : ∀ q, Ω q → ℝ) (εq : (ℕ × ℕ) → ℤ),
          (∀ q ∈ Qset, |εq q| = 1) →
          (∀ q ∈ Qset, WeightedSide (q.1 * q.2) (εq q) (μ q) (B q) (a q)) →
        (∑ q ∈ Qset,
          ∫ i, Y₁ ^ (2 * a q i) *
            ‖∑ m ∈ Finset.Icc 1 ⌊2 * M⌋₊,
              W (m : ℝ) * crossCuspExp ((b : ℝ) * (m : ℝ) / (r_nat : ℝ)) * B q i m‖ ^ 2 ∂(μ q 0)) ≤
          C * K ^ 2 * Q_lev ^ δ * (Q_lev + (r_nat : ℝ) * M + (r_nat : ℝ) ^ 2 * Y₁) * M := by
  set p : ℕ := ⌈6 / δ⌉₊ + 1
  have hp_pos : 0 < p := Nat.succ_pos _
  have hp_real : 6 / δ ≤ (p : ℝ) := le_trans (Nat.le_ceil _) (by unfold p; push_cast; linarith)
  have h6p_le : (6 : ℝ) / (p : ℝ) ≤ δ := by
    rw [div_le_iff₀ (by exact_mod_cast hp_pos)]
    have := (div_le_iff₀ hδ).mp hp_real
    linarith
  set Ca : ℝ := 4 * Real.pi / (R15Spec.small * Real.exp (-8))
  have hCa_ge1 : 1 ≤ Ca := by
    unfold Ca
    rw [one_le_div (mul_pos R15Spec.small_pos (Real.exp_pos _))]
    have hsm1 : R15Spec.small ≤ 1 := R15Spec.small_le_one
    have hexp1 : Real.exp (-8) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    have hpi : (1 : ℝ) ≤ 4 * Real.pi := by linarith [Real.pi_gt_three]
    nlinarith [R15Spec.small_pos, Real.exp_pos (-8)]
  have hCa_pos : 0 < Ca := lt_of_lt_of_le zero_lt_one hCa_ge1
  set Cdiv : ℝ := (p : ℝ) ^ (2 ^ p : ℕ) * (Ca ^ 2) ^ (1 / (p : ℝ))
  have hCdiv_pos : 0 < Cdiv := by unfold Cdiv; positivity
  have hMh := hatC2_ge_one
  have hK1 := one_le_heightK
  have hPC := R15Spec.priceConstant_pos
  set C : ℝ :=
    R15Spec.priceConstant *
      (216 + 72 * heightK * (850 * hatC2) ^ 2 *
        (80 * heightK ^ 2 * (1 + Real.log Ca + (δ / 2)⁻¹) + 4096 * heightK * Cdiv * Ca))
  have hC_pos : 0 < C := by
    have hlogCa : 0 ≤ Real.log Ca := Real.log_nonneg hCa_ge1
    unfold C; positivity
  refine ⟨C, hC_pos, ?_⟩
  intro R₀ S₀ r_nat b M Y₁ K W hR₀ hS₀ hr Q_lev hrQ hM1 hMQ hY1 hYQ hK hW hsupp hderiv Qset hQset Ω _ μ B a εq hεq hWside
  have hQ1 : 1 ≤ Q_lev := by
    unfold Q_lev
    exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast hR₀) (by exact_mod_cast hS₀)
  have hQpos : 0 < Q_lev := lt_of_lt_of_le zero_lt_one hQ1
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one hM1
  have hYpos : 0 < Y₁ := lt_of_lt_of_le zero_lt_one hY1
  have hr_nn : (0 : ℝ) ≤ (r_nat : ℝ) := by positivity
  set S := Finset.Icc 1 ⌊2 * M⌋₊
  have hS_pos : ∀ n ∈ S, 0 < n := fun n hn => (Finset.mem_Icc.mp hn).1
  let c : ℕ → ℂ := fun m => W (m : ℝ) * crossCuspExp ((b : ℝ) * (m : ℝ) / (r_nat : ℝ))
  set aY := lowHeight (R15Spec.small / Y₁) M
  have haY_inv : 1 / aY = Ca * Y₁ * M := by
    unfold aY lowHeight Ca
    field_simp [R15Spec.small_pos.ne', hYpos.ne', hMpos.ne', (Real.exp_pos (-8)).ne', Real.pi_pos.ne']
  set Xτ : ℕ := (r_nat * ⌊1 / aY⌋₊) ^ 2
  set τ : ℕ := r3Tau Xτ
  have hτ_bd : ∀ m : ℕ, 0 < m → m ≤ Xτ → m.divisors.card ≤ τ := fun m hm hmx => r3Tau_bound hm hmx
  have hτ_le : (τ : ℝ) ≤ Cdiv * Q_lev ^ δ := by
    have h1 := r3Tau_rpow Xτ p hp_pos
    have hXτ_le : (Xτ : ℝ) ≤ Ca ^ 2 * Q_lev ^ 6 := by
      unfold Xτ
      push_cast
      have hfl : (⌊1 / aY⌋₊ : ℝ) ≤ Ca * Y₁ * M :=
        (Nat.floor_le (by rw [haY_inv]; positivity)).trans_eq haY_inv
      have hprod : (r_nat : ℝ) * (⌊1 / aY⌋₊ : ℝ) ≤ Ca * ((r_nat : ℝ) * Y₁ * M) := by
        calc (r_nat : ℝ) * (⌊1 / aY⌋₊ : ℝ) ≤ (r_nat : ℝ) * (Ca * Y₁ * M) :=
              mul_le_mul_of_nonneg_left hfl hr_nn
          _ = Ca * ((r_nat : ℝ) * Y₁ * M) := by ring
      have hrYM : (r_nat : ℝ) * Y₁ * M ≤ Q_lev ^ 3 := by
        have hYM : Y₁ * M ≤ Q_lev ^ 2 := by rw [sq]; exact mul_le_mul hYQ hMQ hMpos.le hQpos.le
        calc (r_nat : ℝ) * Y₁ * M = (r_nat : ℝ) * (Y₁ * M) := by ring
          _ ≤ Q_lev * Q_lev ^ 2 := mul_le_mul hrQ hYM (by positivity) hQpos.le
          _ = Q_lev ^ 3 := by ring
      have hbase : (r_nat : ℝ) * (⌊1 / aY⌋₊ : ℝ) ≤ Ca * Q_lev ^ 3 :=
        hprod.trans (mul_le_mul_of_nonneg_left hrYM hCa_pos.le)
      have hsq := pow_le_pow_left₀ (by positivity) hbase 2
      refine hsq.trans_eq ?_; ring
    refine h1.trans ?_
    have hr1 : (Xτ : ℝ) ^ (1 / (p : ℝ)) ≤ (Ca ^ 2 * Q_lev ^ 6) ^ (1 / (p : ℝ)) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) hXτ_le (by positivity)
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast Q_lev 6,
      ← Real.rpow_mul hQpos.le] at hr1
    have hQpow : Q_lev ^ ((6 : ℝ) * (1 / (p : ℝ))) ≤ Q_lev ^ δ :=
      Real.rpow_le_rpow_of_exponent_le hQ1 (by rw [mul_one_div]; exact h6p_le)
    calc
      (p : ℝ) ^ (2 ^ p : ℕ) * (Xτ : ℝ) ^ (1 / (p : ℝ))
          ≤ (p : ℝ) ^ (2 ^ p : ℕ) * ((Ca ^ 2) ^ (1 / (p : ℝ)) * Q_lev ^ ((6 : ℝ) * (1 / (p : ℝ)))) :=
        mul_le_mul_of_nonneg_left hr1 (by positivity)
      _ = Cdiv * Q_lev ^ ((6 : ℝ) * (1 / (p : ℝ))) := by unfold Cdiv; ring
      _ ≤ Cdiv * Q_lev ^ δ := mul_le_mul_of_nonneg_left hQpow hCdiv_pos.le
  have hlog_le : 1 + Real.log (max 1 (1 / aY)) ≤ (1 + Real.log Ca + (δ / 2)⁻¹) * Q_lev ^ δ := by
    have h1aY : 1 ≤ 1 / aY := by
      rw [haY_inv]
      exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hCa_ge1 hY1) hM1
    rw [max_eq_right h1aY, haY_inv]
    have hYM : Y₁ * M ≤ Q_lev ^ 2 := by rw [sq]; exact mul_le_mul hYQ hMQ hMpos.le hQpos.le
    have hlog1 : Real.log (Ca * Y₁ * M) ≤ Real.log Ca + Real.log (Q_lev ^ 2) := by
      rw [mul_assoc, Real.log_mul hCa_pos.ne' (by positivity)]
      exact add_le_add le_rfl (Real.log_le_log (by positivity) hYM)
    have hlogQ : Real.log (Q_lev ^ 2) ≤ (δ / 2)⁻¹ * Q_lev ^ δ := by
      have hQ2 : (1 : ℝ) ≤ Q_lev ^ 2 := one_le_pow₀ hQ1
      have hl := log_le_rpow_const (half_pos hδ) (Q_lev ^ 2) hQ2
      have hr : (Q_lev ^ 2) ^ (δ / 2) = Q_lev ^ δ := by
        rw [← Real.rpow_natCast Q_lev 2, ← Real.rpow_mul hQpos.le]
        congr 1; push_cast; ring
      rwa [hr] at hl
    have hQδ1 : 1 ≤ Q_lev ^ δ := Real.one_le_rpow hQ1 hδ.le
    have hlogCa_nn : 0 ≤ Real.log Ca := Real.log_nonneg hCa_ge1
    nlinarith [hlog1, hlogQ, hQδ1]
  have hQcard : (Qset.card : ℝ) ≤ 4 * Q_lev := by
    have hsub : Qset ⊆ Finset.Icc R₀ (2 * R₀) ×ˢ Finset.Icc S₀ (2 * S₀) := by
      intro q hq
      have h := hQset q hq
      exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨h.1, h.2.1⟩, Finset.mem_Icc.mpr ⟨h.2.2.1, h.2.2.2⟩⟩
    have hc : Qset.card ≤ (R₀ + 1) * (S₀ + 1) := by
      refine (Finset.card_le_card hsub).trans ?_
      rw [Finset.card_product, Nat.card_Icc, Nat.card_Icc,
        show 2 * R₀ + 1 - R₀ = R₀ + 1 by omega, show 2 * S₀ + 1 - S₀ = S₀ + 1 by omega]
    have hR1 : (1 : ℝ) ≤ (R₀ : ℝ) := by exact_mod_cast hR₀
    have hS1 : (1 : ℝ) ≤ (S₀ : ℝ) := by exact_mod_cast hS₀
    have hcR : (Qset.card : ℝ) ≤ ((R₀ : ℝ) + 1) * ((S₀ : ℝ) + 1) := by exact_mod_cast hc
    exact hcR.trans (by unfold Q_lev; nlinarith)
  have hrecip : (∑ q ∈ Qset, ((q.1 * q.2 : ℕ) : ℝ)⁻¹) ≤ 4 := by
    have heach (q : ℕ × ℕ) (hq : q ∈ Qset) : ((q.1 * q.2 : ℕ) : ℝ)⁻¹ ≤ Q_lev⁻¹ := by
      have h := hQset q hq
      have hge : Q_lev ≤ ((q.1 * q.2 : ℕ) : ℝ) := by
        unfold Q_lev; push_cast
        exact mul_le_mul (by exact_mod_cast h.1) (by exact_mod_cast h.2.2.1) (by positivity) (by positivity)
      exact inv_anti₀ hQpos hge
    refine (Finset.sum_le_sum heach).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    calc
      (Qset.card : ℝ) * Q_lev⁻¹ ≤ (4 * Q_lev) * Q_lev⁻¹ :=
        mul_le_mul_of_nonneg_right hQcard (by positivity)
      _ = 4 := by field_simp [hQpos.ne']
  set B_off : ℝ :=
    18 * heightK * (850 * hatC2 * K) ^ 2 *
      (80 * heightK ^ 2 * (r_nat : ℝ) * (1 + Real.log (max 1 (1 / aY))) * M ^ 2 +
        4096 * heightK * (τ : ℝ) * (r_nat : ℝ) ^ 2 * (1 / aY))
  have hBoff_nn : 0 ≤ B_off := by
    have hlog : 0 ≤ Real.log (max 1 (1 / aY)) := Real.log_nonneg (le_max_left _ _)
    have haY : 0 < aY := (R15.broad_heights (div_pos R15Spec.small_pos hYpos) hMpos).1
    unfold B_off; positivity
  have hsum_step :
      (∑ q ∈ Qset,
        ∫ i, Y₁ ^ (2 * a q i) *
          ‖∑ m ∈ S, c m * B q i m‖ ^ 2 ∂(μ q 0)) ≤
      ∑ q ∈ Qset,
        R15Spec.priceConstant * (54 * K ^ 2 * M + B_off * ((q.1 * q.2 : ℕ) : ℝ)⁻¹) := by
    refine Finset.sum_le_sum fun q hq => ?_
    have h := hQset q hq
    have hqpos : 0 < q.1 * q.2 := Nat.mul_pos (lt_of_lt_of_le Nat.zero_lt_one (hR₀.trans h.1))
      (lt_of_lt_of_le Nat.zero_lt_one (hS₀.trans h.2.2.1))
    let : NeZero (q.1 * q.2) := ⟨hqpos.ne'⟩
    have hwb := (hWside q hq Y₁ hY1 0 S hS_pos c).2
    have hpkt_simp :
        (fun i => Y₁ ^ (2 * a q i) * ‖packet (B q) S c 0 i‖ ^ 2) =
          (fun i => Y₁ ^ (2 * a q i) * ‖∑ m ∈ S, c m * B q i m‖ ^ 2) := by
      funext i; simp [packet]
    rw [hpkt_simp] at hwb
    refine hwb.trans ?_
    refine (weightedPrice_zero_shifted_smooth_le (q.1 * q.2) hr hM1 hK hY1 (hεq q hq) hW hsupp hderiv hτ_bd).trans_eq ?_
    unfold B_off
    ring
  refine hsum_step.trans ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
  have hQδ1 : 1 ≤ Q_lev ^ δ := Real.one_le_rpow hQ1 hδ.le
  set SumFac : ℝ := Q_lev + (r_nat : ℝ) * M + (r_nat : ℝ) ^ 2 * Y₁
  have h1 : (Qset.card : ℝ) * (54 * K ^ 2 * M) ≤ 216 * K ^ 2 * Q_lev ^ δ * SumFac * M := by
    have hQle : Q_lev ≤ SumFac := by
      unfold SumFac; linarith [mul_nonneg hr_nn hMpos.le, mul_nonneg (sq_nonneg (r_nat : ℝ)) hYpos.le]
    calc
      (Qset.card : ℝ) * (54 * K ^ 2 * M) ≤ (4 * Q_lev) * (54 * K ^ 2 * M) :=
        mul_le_mul_of_nonneg_right hQcard (by positivity)
      _ = 216 * K ^ 2 * 1 * Q_lev * M := by ring
      _ ≤ 216 * K ^ 2 * Q_lev ^ δ * SumFac * M := by gcongr
  have h2 : B_off * (∑ q ∈ Qset, ((q.1 * q.2 : ℕ) : ℝ)⁻¹) ≤
      72 * heightK * (850 * hatC2) ^ 2 *
        (80 * heightK ^ 2 * (1 + Real.log Ca + (δ / 2)⁻¹) + 4096 * heightK * Cdiv * Ca) *
        K ^ 2 * Q_lev ^ δ * SumFac * M := by
    have hmul4 : B_off * (∑ q ∈ Qset, ((q.1 * q.2 : ℕ) : ℝ)⁻¹) ≤ 4 * B_off := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right hrecip hBoff_nn
    refine hmul4.trans ?_
    have hrMle : (r_nat : ℝ) * M ≤ SumFac := by
      unfold SumFac; linarith [hQpos, mul_nonneg (sq_nonneg (r_nat : ℝ)) hYpos.le]
    have hr2Yle : (r_nat : ℝ) ^ 2 * Y₁ ≤ SumFac := by
      unfold SumFac; linarith [hQpos, mul_nonneg hr_nn hMpos.le]
    have hterm1 :
        80 * heightK ^ 2 * (r_nat : ℝ) * (1 + Real.log (max 1 (1 / aY))) * M ^ 2 ≤
          80 * heightK ^ 2 * (1 + Real.log Ca + (δ / 2)⁻¹) * Q_lev ^ δ * SumFac * M := by
      have hlogCa : 0 ≤ Real.log Ca := Real.log_nonneg hCa_ge1
      have hlognn : 0 ≤ 1 + Real.log (max 1 (1 / aY)) := by
        have := Real.log_nonneg (le_max_left (1 : ℝ) (1 / aY)); linarith
      calc
        80 * heightK ^ 2 * (r_nat : ℝ) * (1 + Real.log (max 1 (1 / aY))) * M ^ 2
            = 80 * heightK ^ 2 * (1 + Real.log (max 1 (1 / aY))) * ((r_nat : ℝ) * M) * M := by ring
        _ ≤ 80 * heightK ^ 2 * ((1 + Real.log Ca + (δ / 2)⁻¹) * Q_lev ^ δ) * SumFac * M := by gcongr
        _ = _ := by ring
    have hterm2 :
        4096 * heightK * (τ : ℝ) * (r_nat : ℝ) ^ 2 * (1 / aY) ≤
          4096 * heightK * Cdiv * Ca * Q_lev ^ δ * SumFac * M := by
      rw [haY_inv]
      calc
        4096 * heightK * (τ : ℝ) * (r_nat : ℝ) ^ 2 * (Ca * Y₁ * M)
            = 4096 * heightK * (τ : ℝ) * Ca * ((r_nat : ℝ) ^ 2 * Y₁) * M := by ring
        _ ≤ 4096 * heightK * (Cdiv * Q_lev ^ δ) * Ca * SumFac * M := by gcongr
        _ = _ := by ring
    unfold B_off
    have hsum_t :
        80 * heightK ^ 2 * (r_nat : ℝ) * (1 + Real.log (max 1 (1 / aY))) * M ^ 2 +
            4096 * heightK * (τ : ℝ) * (r_nat : ℝ) ^ 2 * (1 / aY) ≤
          (80 * heightK ^ 2 * (1 + Real.log Ca + (δ / 2)⁻¹) + 4096 * heightK * Cdiv * Ca) *
            Q_lev ^ δ * SumFac * M := by linarith
    calc
      4 * (18 * heightK * (850 * hatC2 * K) ^ 2 *
          (80 * heightK ^ 2 * (r_nat : ℝ) * (1 + Real.log (max 1 (1 / aY))) * M ^ 2 +
            4096 * heightK * (τ : ℝ) * (r_nat : ℝ) ^ 2 * (1 / aY)))
          ≤ 4 * (18 * heightK * (850 * hatC2 * K) ^ 2 *
              ((80 * heightK ^ 2 * (1 + Real.log Ca + (δ / 2)⁻¹) + 4096 * heightK * Cdiv * Ca) *
                Q_lev ^ δ * SumFac * M)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum_t (by positivity)) (by norm_num)
      _ = _ := by ring
  calc
    R15Spec.priceConstant *
        ((Qset.card : ℝ) * (54 * K ^ 2 * M) + B_off * ∑ q ∈ Qset, ((q.1 * q.2 : ℕ) : ℝ)⁻¹)
        ≤ R15Spec.priceConstant *
            (216 * K ^ 2 * Q_lev ^ δ * SumFac * M +
              72 * heightK * (850 * hatC2) ^ 2 *
                (80 * heightK ^ 2 * (1 + Real.log Ca + (δ / 2)⁻¹) + 4096 * heightK * Cdiv * Ca) *
                K ^ 2 * Q_lev ^ δ * SumFac * M) :=
      mul_le_mul_of_nonneg_left (add_le_add h1 h2) hPC.le
    _ = C * K ^ 2 * Q_lev ^ δ * SumFac * M := by unfold C; ring

/-- Specialization of `watt_smooth_sieve_shifted` directly to `∂((P q hq).μd 0)`. -/
theorem watt_smooth_sieve_shifted_discrete {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (R₀ S₀ r_nat : ℕ) (b : ℤ) (M Y₁ K : ℝ) (W : ℝ → ℂ),
        1 ≤ R₀ → 1 ≤ S₀ → 1 ≤ r_nat →
        let Q_lev : ℝ := (R₀ : ℝ) * (S₀ : ℝ)
        (r_nat : ℝ) ≤ Q_lev → 1 ≤ M → M ≤ Q_lev → 1 ≤ Y₁ → Y₁ ≤ Q_lev → 0 ≤ K →
        ContDiff ℝ 2 W →
        (∀ x ∉ Set.Icc (M / 2) (2 * M), W x = 0) →
        (∀ k : ℕ, k ≤ 2 → ∀ x, ‖iteratedDeriv k W x‖ ≤ K * M ^ (-(k : ℤ))) →
        ∀ (Qset : Finset (ℕ × ℕ)),
          (∀ q ∈ Qset, R₀ ≤ q.1 ∧ q.1 ≤ 2 * R₀ ∧ S₀ ≤ q.2 ∧ q.2 ≤ 2 * S₀) →
        ∀ (Ω : (ℕ × ℕ) → Type) [∀ q, MeasurableSpace (Ω q)]
          (μd μc : ∀ q, ℕ → Measure (Ω q))
          (B : ∀ q, Ω q → ℕ → ℂ) (a : ∀ q, Ω q → ℝ) (εq : (ℕ × ℕ) → ℤ),
          (∀ q ∈ Qset, |εq q| = 1) →
          (∀ q ∈ Qset, WeightedSide (q.1 * q.2) (εq q) (fun j => μd q j + μc q j) (B q) (a q)) →
        (∑ q ∈ Qset,
          ∫ i, Y₁ ^ (2 * a q i) *
            ‖∑ m ∈ Finset.Icc 1 ⌊2 * M⌋₊,
              W (m : ℝ) * crossCuspExp ((b : ℝ) * (m : ℝ) / (r_nat : ℝ)) * B q i m‖ ^ 2 ∂(μd q 0)) ≤
          C * K ^ 2 * Q_lev ^ δ * (Q_lev + (r_nat : ℝ) * M + (r_nat : ℝ) ^ 2 * Y₁) * M := by
  obtain ⟨C, hC, hmain⟩ := watt_smooth_sieve_shifted hδ
  refine ⟨C, hC, ?_⟩
  intro R₀ S₀ r_nat b M Y₁ K W hR₀ hS₀ hr Q_lev hrQ hM1 hMQ hY1 hYQ hK hW hsupp hderiv Qset hQset Ω _ μd μc B a εq hεq hWside
  have hle :
      (∑ q ∈ Qset,
        ∫ i, Y₁ ^ (2 * a q i) *
          ‖∑ m ∈ Finset.Icc 1 ⌊2 * M⌋₊,
            W (m : ℝ) * crossCuspExp ((b : ℝ) * (m : ℝ) / (r_nat : ℝ)) * B q i m‖ ^ 2 ∂(μd q 0)) ≤
      ∑ q ∈ Qset,
        ∫ i, Y₁ ^ (2 * a q i) *
          ‖∑ m ∈ Finset.Icc 1 ⌊2 * M⌋₊,
            W (m : ℝ) * crossCuspExp ((b : ℝ) * (m : ℝ) / (r_nat : ℝ)) * B q i m‖ ^ 2 ∂(μd q 0 + μc q 0) := by
    refine Finset.sum_le_sum fun q hq => ?_
    have hS_pos : ∀ n ∈ Finset.Icc 1 ⌊2 * M⌋₊, 0 < n := fun n hn => (Finset.mem_Icc.mp hn).1
    let c : ℕ → ℂ := fun m => W (m : ℝ) * crossCuspExp ((b : ℝ) * (m : ℝ) / (r_nat : ℝ))
    have hint := (hWside q hq Y₁ hY1 0 (Finset.Icc 1 ⌊2 * M⌋₊) hS_pos c).1
    have hpkt_simp :
        (fun i => Y₁ ^ (2 * a q i) * ‖packet (B q) (Finset.Icc 1 ⌊2 * M⌋₊) c 0 i‖ ^ 2) =
          (fun i => Y₁ ^ (2 * a q i) * ‖∑ m ∈ Finset.Icc 1 ⌊2 * M⌋₊, c m * B q i m‖ ^ 2) := by
      funext i; simp [packet]
    rw [hpkt_simp] at hint
    exact integral_mono_measure (Measure.le_add_right le_rfl)
      (Eventually.of_forall fun i => mul_nonneg (Real.rpow_nonneg (by linarith) _) (sq_nonneg _)) hint
  exact hle.trans (hmain R₀ S₀ r_nat b M Y₁ K W hR₀ hS₀ hr hrQ hM1 hMQ hY1 hYQ hK hW hsupp hderiv
    Qset hQset Ω (fun q j => μd q j + μc q j) B a εq hεq hWside)

end MaynardPascadi.Part2WattShift
end