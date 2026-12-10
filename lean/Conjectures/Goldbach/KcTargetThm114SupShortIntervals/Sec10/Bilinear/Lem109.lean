import Mathlib
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Sec10.Bilinear.Lem109Core
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Sec10.Bilinear.Interface

/-! Block (b), KTb: Lemma 10.9 in the form (10.15), `KcSec10.Lem109Stmt`, from the verified
module `KcTargetLem109AllCharactersV2` (Lemma 2.5 for all characters modulo `N κ`, through
its premise-free fork `KcLem109V2.mainNoZF`),
with `C₀ = 11` and `A₁ + 3` in place of `A₁` (the factor `|M₁^(s₀+s)| ≤ e²` is absorbed). -/

namespace KcSec10.Bil

open Finset Complex
open Classical

/-- Copied from `KcCor28.rough_iff` (Conjectures/Goldbach/KcTargetCor28Bilinear/Reduction.lean,
same project, verified on main). -/
theorem rough_iff' {z : ℝ} {m : ℕ} (hm : 2 ≤ m) :
    (m = 1 ∨ z < (m.minFac : ℝ)) ↔ ∀ p ∈ m.primeFactors, z < (p : ℝ) := by
  constructor
  · rintro (h | h)
    · omega
    · intro p hp
      have hp' := Nat.prime_of_mem_primeFactors hp
      have hd := Nat.dvd_of_mem_primeFactors hp
      have : m.minFac ≤ p := Nat.minFac_le_of_dvd hp'.two_le hd
      have : (m.minFac : ℝ) ≤ p := by exact_mod_cast this
      linarith
  · intro h
    right
    apply h
    rw [Nat.mem_primeFactors]
    exact ⟨Nat.minFac_prime (by omega), Nat.minFac_dvd m, by omega⟩

/-- `(x/y)^w = x^w y^(-w)` for positive naturals. -/
theorem natdiv_cpow {x y : ℕ} (hx : 0 < x) (hy : 0 < y) (w : ℂ) :
    ((x : ℂ) / (y : ℂ)) ^ w = (x : ℂ) ^ w * (y : ℂ) ^ (-w) := by
  have hx' : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have hy' : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  have hxr : (0 : ℝ) < x := by exact_mod_cast hx
  have hyr : (0 : ℝ) < y := by exact_mod_cast hy
  rw [cpow_def_of_ne_zero (div_ne_zero hx' hy'), cpow_def_of_ne_zero hx',
    cpow_def_of_ne_zero hy', ← Complex.exp_add]
  congr 1
  have e1 : (x : ℂ) / (y : ℂ) = (((x : ℝ) / (y : ℝ) : ℝ) : ℂ) := by push_cast; rfl
  have e2 : (x : ℂ) = ((x : ℝ) : ℂ) := by norm_cast
  have e3 : (y : ℂ) = ((y : ℝ) : ℂ) := by norm_cast
  rw [e1, ← Complex.ofReal_log (by positivity), Real.log_div hxr.ne' hyr.ne', e2, e3,
    ← Complex.ofReal_log hxr.le, ← Complex.ofReal_log hyr.le]
  push_cast
  ring

/-- The combined exponent. -/
theorem exponent_eq (s : ℂ) (t : ℝ) :
    -s + Complex.I * (t : ℂ) =
      (((-s.re : ℝ)) : ℂ) + ((((-s.im) + t : ℝ)) : ℂ) * Complex.I := by
  apply Complex.ext <;> simp

theorem exp_two_le_eight : Real.exp 2 ≤ 8 := by
  have := Real.exp_one_lt_d9
  have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  nlinarith [Real.exp_pos 1]

theorem cube_ge_eight {L : ℝ} (hL : 2 ≤ L) : (8 : ℝ) ≤ L ^ (3 : ℝ) := by
  have h3 : L ^ (3 : ℝ) = L ^ (3 : ℕ) := by rw [← Real.rpow_natCast]; norm_num
  rw [h3]
  have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hL 3
  norm_num at this
  linarith

set_option maxHeartbeats 1000000 in
theorem lem109 : Lem109Stmt := by
  intro _ δ ζ A₀ A₁ hδ hζ0 hζ1 hA₀ hA₁
  obtain ⟨N₁, hN₁⟩ := KcLem109V2.mainNoZF δ 11 A₀ (A₁ + 3) ζ hδ (by norm_num) hA₀
    (by linarith) hζ0 hζ1
  refine ⟨max N₁ 16, ?_⟩
  intro N hN M₁ x₁ x₂ hM1 hM1N hx1 hx2 s₀ hs0r hs0r' hs0i s hsr hsr' hsi κ hκ hκL _ χ t ht u v
    hu hv
  have hN16 : 16 ≤ N := le_trans (le_max_right _ _) hN
  have hNN₁ : N₁ ≤ N := le_trans (le_max_left _ _) hN
  have hNr : (16 : ℝ) ≤ N := by exact_mod_cast hN16
  have hNpos : (0 : ℝ) < N := by linarith
  set L := Real.log (N : ℝ) with hLdef
  have hL2 : 2 ≤ L := by
    rw [hLdef]
    have h1 : Real.exp 2 ≤ 16 := by linarith [exp_two_le_eight]
    rw [Real.le_log_iff_exp_le hNpos]
    linarith
  have hLpos : 0 < L := by linarith
  have hM1one : (1 : ℝ) ≤ M₁ := le_trans (Real.one_le_rpow (by linarith) hδ.le) hM1
  have hM1pos : 0 < M₁ := by exact_mod_cast (show (0 : ℝ) < M₁ by linarith)
  have hRHS0 : 0 ≤ (M₁ : ℝ) * L ^ (-A₁) := by positivity
  -- trivial cases
  by_cases huv : u + 1 ≤ v
  swap
  · have : Finset.Ioc u v = ∅ := Finset.Ioc_eq_empty (by omega)
    rw [this, Finset.sum_empty, norm_zero]
    exact hRHS0
  by_cases hx : x₁ + 1 ≤ x₂
  swap
  · have : ∀ m ∈ Finset.Ioc u v, (if x₁ < m ∧ m ≤ x₂ then nuc N ζ m * ((m : ℂ) / (M₁ : ℂ)) ^ (-s₀)
        else 0) * ((m : ℂ) / (M₁ : ℂ)) ^ (-s) * χ (m : ZMod (N * κ)) *
        (m : ℂ) ^ (Complex.I * (t : ℂ)) = 0 := by
      intro m _
      rw [if_neg (by omega)]
      ring
    rw [Finset.sum_congr rfl this, Finset.sum_const_zero, norm_zero]
    exact hRHS0
  -- the parameters of Lemma 10.9
  set σ : ℝ := (s₀ + s).re with hσdef
  set w : ℝ := -(s₀ + s).im with hwdef
  have hσ0 : 0 ≤ σ := by rw [hσdef, Complex.add_re]; linarith
  have hσ2 : σ ≤ 2 / L := by
    rw [hσdef, Complex.add_re]
    have : 2 / L = 1 / L + 1 / L := by ring
    linarith
  have hσ1 : σ ≤ 1 := by
    have : 2 / L ≤ 1 := by rw [div_le_one hLpos]; exact hL2
    linarith
  have hw : |w| ≤ (N : ℝ) ^ (11 : ℝ) := by
    rw [hwdef, abs_neg, Complex.add_im]
    have h1 : |s₀.im + s.im| ≤ |s₀.im| + |s.im| := abs_add_le _ _
    have hN10 : (N : ℝ) ^ (10 : ℝ) = (N : ℝ) ^ (10 : ℕ) := by
      rw [← Real.rpow_natCast]; norm_num
    have hN11 : (N : ℝ) ^ (11 : ℝ) = (N : ℝ) ^ (11 : ℕ) := by
      rw [← Real.rpow_natCast]; norm_num
    rw [hN10] at hsi
    rw [hN11]
    have h2 : (N : ℝ) ≤ (N : ℝ) ^ (10 : ℕ) := by
      calc (N : ℝ) = (N : ℝ) ^ (1 : ℕ) := (pow_one _).symm
        _ ≤ (N : ℝ) ^ (10 : ℕ) := pow_le_pow_right₀ (by linarith) (by norm_num)
    have h3 : (N : ℝ) ^ (11 : ℕ) = (N : ℝ) ^ (10 : ℕ) * N := by ring
    have h4 : 0 ≤ (N : ℝ) ^ (10 : ℕ) := by positivity
    nlinarith
  have hκL' : (κ : ℝ) ≤ L ^ A₀ := hκL
  have ht' : |t| ≤ L ^ (A₁ + 3) := by
    refine le_trans ht (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
  have hu₁ : (M₁ : ℝ) < ((x₁ + 1 : ℕ) : ℝ) := by
    have : (M₁ : ℝ) ≤ x₁ := by exact_mod_cast hx1
    push_cast; linarith
  have hv₁ : ((x₂ : ℕ) : ℝ) ≤ 2 * (M₁ : ℝ) := by exact_mod_cast hx2
  have hu' : (M₁ : ℝ) < ((u + 1 : ℕ) : ℝ) := by
    have : (M₁ : ℝ) ≤ u := by exact_mod_cast hu
    push_cast; linarith
  have hv' : ((v : ℕ) : ℝ) ≤ 2 * (M₁ : ℝ) := by exact_mod_cast hv
  have hqL : ((N * κ : ℕ) : ℝ) ≤ (N : ℝ) * L ^ A₀ := by
    push_cast
    exact mul_le_mul_of_nonneg_left hκL' (Nat.cast_nonneg N)
  have key := hN₁ N hNN₁ (by omega) (M₁ : ℝ) hM1 hM1N (x₁ + 1) x₂ hu₁ hv₁ hx w σ hw hσ0 hσ1
    (N * κ) (Nat.mul_pos (by omega) (by omega)) hqL χ t ht' (u + 1) v huv hu' hv'
  -- rewrite the sum
  have hsum : ∑ m ∈ Finset.Ioc u v,
      (if x₁ < m ∧ m ≤ x₂ then nuc N ζ m * ((m : ℂ) / (M₁ : ℂ)) ^ (-s₀) else 0) *
        ((m : ℂ) / (M₁ : ℂ)) ^ (-s) * χ (m : ZMod (N * κ)) * (m : ℂ) ^ (Complex.I * (t : ℂ)) =
      (M₁ : ℂ) ^ (s₀ + s) * ∑ m ∈ (Finset.Icc (u + 1) v).filter (fun m : ℕ => x₁ + 1 ≤ m ∧
          m ≤ x₂ ∧ Nat.Coprime m N ∧ ∀ p ∈ m.primeFactors, Real.exp (L ^ ζ) < (p : ℝ)),
        ((ArithmeticFunction.moebius m : ℤ) : ℂ) * (χ (m : ZMod (N * κ))) *
          ((m : ℂ) ^ (((-σ : ℝ) : ℂ) + ((w + t : ℝ) : ℂ) * Complex.I)) := by
    rw [← Finset.Icc_add_one_left_eq_Ioc, Finset.sum_filter, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m hm
    have hm1 : u + 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hm2 : 2 ≤ m := by
      have : (M₁ : ℝ) < ((u + 1 : ℕ) : ℝ) := hu'
      have h1 : (1 : ℝ) < ((u + 1 : ℕ) : ℝ) := by linarith
      have h2 : 1 < u + 1 := by exact_mod_cast h1
      omega
    have hm0 : 0 < m := by omega
    have hmc : (m : ℂ) ≠ 0 := by exact_mod_cast hm0.ne'
    by_cases hc : x₁ < m ∧ m ≤ x₂
    · rw [if_pos hc]
      by_cases hr : KcThm114.Rough N ζ m ∧ Nat.Coprime m N
      · have hr' : ∀ p ∈ m.primeFactors, Real.exp (L ^ ζ) < (p : ℝ) :=
          (rough_iff' hm2).mp hr.1
        rw [if_pos ⟨by omega, hc.2, hr.2, hr'⟩, nuc, if_pos hr,
          natdiv_cpow hm0 hM1pos, natdiv_cpow hm0 hM1pos, neg_neg, neg_neg,
          ← exponent_eq (s₀ + s) t]
        have e : (m : ℂ) ^ (-(s₀ + s) + Complex.I * (t : ℂ)) =
            (m : ℂ) ^ (-s₀) * (m : ℂ) ^ (-s) * (m : ℂ) ^ (Complex.I * (t : ℂ)) := by
          rw [Complex.cpow_add _ _ hmc, neg_add, Complex.cpow_add _ _ hmc]
        rw [e, Complex.cpow_add _ _ (by exact_mod_cast hM1pos.ne')]
        ring
      · have hr' : ¬ (x₁ + 1 ≤ m ∧ m ≤ x₂ ∧ Nat.Coprime m N ∧
            ∀ p ∈ m.primeFactors, Real.exp (L ^ ζ) < (p : ℝ)) := by
          rintro ⟨-, -, h3, h4⟩
          exact hr ⟨(rough_iff' hm2).mpr h4, h3⟩
        rw [if_neg hr', nuc, if_neg hr]
        ring
    · rw [if_neg hc, if_neg (by omega)]
      ring
  rw [hsum, norm_mul]
  have hM1c : ‖(M₁ : ℂ) ^ (s₀ + s)‖ = (M₁ : ℝ) ^ σ :=
    Complex.norm_natCast_cpow_of_pos hM1pos _
  rw [hM1c]
  have hfac : (M₁ : ℝ) ^ σ ≤ Real.exp 2 := by
    calc (M₁ : ℝ) ^ σ ≤ (N : ℝ) ^ σ := Real.rpow_le_rpow (by linarith) hM1N hσ0
      _ ≤ (N : ℝ) ^ (2 / L) := Real.rpow_le_rpow_of_exponent_le (by linarith) hσ2
      _ = Real.exp 2 := by
        rw [Real.rpow_def_of_pos hNpos, ← hLdef]
        congr 1
        field_simp
  have hL3 : Real.exp 2 ≤ L ^ (3 : ℝ) := le_trans exp_two_le_eight (cube_ge_eight hL2)
  have hsplit : L ^ (-(A₁ + 3)) * L ^ (3 : ℝ) = L ^ (-A₁) := by
    rw [← Real.rpow_add hLpos]; ring_nf
  have hk0 : 0 ≤ ‖∑ m ∈ (Finset.Icc (u + 1) v).filter (fun m : ℕ => x₁ + 1 ≤ m ∧
          m ≤ x₂ ∧ Nat.Coprime m N ∧ ∀ p ∈ m.primeFactors, Real.exp (L ^ ζ) < (p : ℝ)),
        ((ArithmeticFunction.moebius m : ℤ) : ℂ) * (χ (m : ZMod (N * κ))) *
          ((m : ℂ) ^ (((-σ : ℝ) : ℂ) + ((w + t : ℝ) : ℂ) * Complex.I))‖ := norm_nonneg _
  have hLA : 0 ≤ L ^ (-(A₁ + 3)) := by positivity
  calc (M₁ : ℝ) ^ σ * _ ≤ Real.exp 2 * ((M₁ : ℝ) * L ^ (-(A₁ + 3))) :=
        mul_le_mul hfac key hk0 (by positivity)
    _ ≤ L ^ (3 : ℝ) * ((M₁ : ℝ) * L ^ (-(A₁ + 3))) :=
        mul_le_mul_of_nonneg_right hL3 (by positivity)
    _ = (M₁ : ℝ) * L ^ (-A₁) := by rw [← hsplit]; ring

end KcSec10.Bil
