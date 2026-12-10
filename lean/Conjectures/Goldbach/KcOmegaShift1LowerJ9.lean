import Mathlib
import Main
import Conjectures.Goldbach.KcOmegaShift1LowerJ9.TypeI
import Conjectures.Goldbach.KcShiftProp71WeightedCount.Main.Vaughan
import Conjectures.Goldbach.KcShiftLem72MultiplierMass
import Conjectures.Goldbach.BinaryShiftShortMixedEnergy
import Conjectures.Goldbach.RhSchoenfeldPsi
import Conjectures.Goldbach.ExplicitPsiSubTheta

/-!
# Odd-shift `j ≥ 9` lower bound for `p - 1` (`L-goldbach-kc-omega-shift1-lower-j9`)

Unconditionally proves that for every fixed `j ≥ 9`, there exists `c > 0` such that for all
sufficiently large `x`, at least `c * x * (log log x)^(j - 2) / (log x)^2` primes `p ≤ x` have
`p - 1` squarefree with exactly `j` distinct prime factors.

Combines:
1. `KcOmegaShift1.typeII_shift1` (via `KcShiftSharp.Wrap.perronSigmaS` at `N = 1`, `c = 1_{2q}`)
2. `KcOmegaShift1.typeI_shift1` (via `KcShiftP71.TypeI.gen_step23` and `B5.b5_proof`)
3. `KcShiftP71.vaughanRough` and prime-power tail bound
4. Summing uniform lower bounds over `Ω((log log x)^(j - 2))` pairwise-disjoint dyadic shells.
-/

noncomputable section

open scoped BigOperators
open Finset

namespace KcOmegaShift1

open KcShiftP71 KcShiftP71.TypeI KcShiftSharp

/-! ## Section 1: Twin-prime constant positivity and singular series lower bound -/

private lemma C2_pos :
    0 < ∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1 := by
  let f : ℕ → ℝ := fun p => if Nat.Prime p ∧ 2 < p then 1 / ((p : ℝ) - 1) ^ 2 else 0
  have hf : Summable f := by
    have major := (Real.summable_one_div_nat_add_rpow (-1) 2).2 (by norm_num)
    refine Summable.of_nonneg_of_le ?_ ?_ major
    · intro p; dsimp [f]; split_ifs <;> positivity
    · intro p
      simp only [Real.rpow_two, sq_abs, ← sub_eq_add_neg]
      dsimp [f]
      split_ifs <;> first | exact le_rfl | positivity
  have hfac : ∀ p : ℕ, (if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1) =
      1 + -f p := by
    intro p; dsimp [f]; split_ifs <;> ring
  have hpos : ∀ p : ℕ, 0 < (if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1) := by
    intro p
    split_ifs with h
    · have hp : (3 : ℝ) ≤ p := by exact_mod_cast h.2
      have hsq : 1 < ((p : ℝ) - 1) ^ 2 := by nlinarith
      exact sub_pos.mpr ((div_lt_one (by linarith)).2 hsq)
    · norm_num
  rw [← Real.rexp_tsum_eq_tprod hpos]
  · exact Real.exp_pos _
  · simpa only [hfac] using Real.summable_log_one_add_of_summable hf.neg

private lemma Sa2_ge_two_C2 (a : ℕ) :
    2 * (∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1) ≤ Sa 2 a := by
  unfold Sa Ser
  have h2pf : (2 : ℤ).natAbs.primeFactors = {2} := by
    change (2 : ℕ).primeFactors = {2}
    exact Nat.Prime.primeFactors Nat.prime_two
  rw [h2pf, Finset.prod_singleton, if_neg (by norm_num : ¬ (2 < 2)), mul_one]
  apply le_mul_of_one_le_right (by positivity [C2_pos])
  have hones : (∏ _p ∈ a.primeFactors, (1 : ℝ)) = 1 := by simp
  apply hones.symm.le.trans
  refine Finset.prod_le_prod₀ (fun _ _ => zero_le_one) fun p _ => ?_
  split_ifs with hp
  · have hpR : (2 : ℝ) < (p : ℝ) := by exact_mod_cast hp
    exact (one_le_div (by linarith)).2 (by linarith)
  · exact le_rfl

/-! ## Section 2: Dyadic prime count lower bound from GRH -/

private def thetaFn (y : ℝ) : ℝ :=
  ∑ p ∈ (Finset.Icc 1 ⌊y⌋₊).filter Nat.Prime, Real.log (p : ℝ)

private lemma thetaFn_err (y : ℝ) (hy : (73.2 : ℝ) ≤ y) :
    |thetaFn y - y| ≤ Real.sqrt y * (Real.log y) ^ 2 / (8 * Real.pi) +
      Real.log 4 * Real.sqrt y + 2 * y ^ (1 / 3 : ℝ) * Real.log y := by
  have hz (z : ℂ) (hz : 1 / 2 < z.re) (hz₁ : z ≠ 1) : riemannZeta z ≠ 0 := by
    simpa only [DirichletCharacter.LFunction_modOne_eq] using
      (LFunction_ne_zero_of_half_lt_re 1 (1 : DirichletCharacter ℂ 1) z hz (Or.inr hz₁))
  let ψ := ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, ArithmeticFunction.vonMangoldt n
  have hψ : |ψ - y| ≤ Real.sqrt y * (Real.log y) ^ 2 / (8 * Real.pi) :=
    Conjectures.Goldbach.RhSchoenfeldPsi hz y hy
  have hpow := Conjectures.Goldbach.ExplicitPsiSubTheta y (by linarith)
  change 0 ≤ ψ - thetaFn y ∧ ψ - thetaFn y ≤ Real.log 4 * Real.sqrt y +
    2 * y ^ (1 / 3 : ℝ) * Real.log y at hpow
  have hgap : |thetaFn y - ψ| ≤ Real.log 4 * Real.sqrt y + 2 * y ^ (1 / 3 : ℝ) * Real.log y := by
    rw [abs_of_nonpos (show thetaFn y - ψ ≤ 0 by linarith [hpow.1])]
    linarith only [hpow.2]
  exact (abs_sub_le (thetaFn y) ψ y).trans (by linarith only [hgap, hψ])

private lemma eventually_thetaFn_34 :
    ∃ T : ℝ, 4096 ≤ T ∧ ∀ y : ℝ, T ≤ y → |thetaFn y - y| ≤ y ^ (3 / 4 : ℝ) := by
  have h1 : ∀ᶠ y : ℝ in Filter.atTop, Real.log y ≤ y ^ (1 / 12 : ℝ) := by
    have h := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 12 by norm_num)).bound one_pos
    filter_upwards [h, Filter.eventually_ge_atTop (2 : ℝ)] with y hy hy2
    rw [Real.norm_of_nonneg (Real.log_nonneg (by linarith)),
      Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _), one_mul] at hy
    exact hy
  have h2 : ∀ᶠ y : ℝ in Filter.atTop, (10 : ℝ) ≤ y ^ (1 / 12 : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop ((10 : ℝ) ^ 12)] with y hy
    calc (10 : ℝ) = ((10 : ℝ) ^ 12) ^ (1 / 12 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      _ ≤ y ^ (1 / 12 : ℝ) := Real.rpow_le_rpow (by positivity) hy (by norm_num)
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp
    ((h1.and h2).and (Filter.eventually_ge_atTop (4096 : ℝ)))
  refine ⟨max T 4096, le_max_right _ _, fun y hy => ?_⟩
  obtain ⟨⟨hlog, h10⟩, hy4⟩ := hT y (le_trans (le_max_left _ _) hy)
  have hypos : 0 < y := by linarith
  have hy1 : 1 ≤ y := by linarith
  have herr := thetaFn_err y (by linarith)
  have hlog0 : 0 ≤ Real.log y := Real.log_nonneg hy1
  have hsq : (Real.log y) ^ 2 ≤ y ^ (1 / 6 : ℝ) := by
    calc (Real.log y) ^ 2 ≤ (y ^ (1 / 12 : ℝ)) ^ 2 := pow_le_pow_left₀ hlog0 hlog 2
      _ = y ^ (1 / 6 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hypos.le]; norm_num
  have hsqrt : Real.sqrt y = y ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow y
  have ht1 : Real.sqrt y * (Real.log y) ^ 2 / (8 * Real.pi) ≤ (1 / 3 : ℝ) * y ^ (3 / 4 : ℝ) := by
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hpow : y ^ (1 / 2 : ℝ) * y ^ (1 / 6 : ℝ) ≤ y ^ (3 / 4 : ℝ) := by
      rw [← Real.rpow_add hypos]
      exact Real.rpow_le_rpow_of_exponent_le hy1 (by norm_num)
    have hnum : Real.sqrt y * (Real.log y) ^ 2 ≤ y ^ (3 / 4 : ℝ) := by
      rw [hsqrt]
      exact (mul_le_mul_of_nonneg_left hsq (by positivity)).trans hpow
    rw [div_le_iff₀ (by positivity)]
    nlinarith [Real.rpow_pos_of_pos hypos (3 / 4 : ℝ)]
  have ht2 : Real.log 4 * Real.sqrt y ≤ (1 / 3 : ℝ) * y ^ (3 / 4 : ℝ) := by
    have hl4 : Real.log 4 ≤ 3 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num); linarith
    have hq : 10 ≤ y ^ (1 / 4 : ℝ) :=
      h10.trans (Real.rpow_le_rpow_of_exponent_le hy1 (by norm_num))
    have heq : y ^ (1 / 4 : ℝ) * y ^ (1 / 2 : ℝ) = y ^ (3 / 4 : ℝ) := by
      rw [← Real.rpow_add hypos]; norm_num
    rw [hsqrt]
    have hm := mul_le_mul_of_nonneg_right hq (Real.rpow_nonneg hypos.le (1 / 2 : ℝ))
    rw [heq] at hm
    nlinarith [Real.rpow_pos_of_pos hypos (1 / 2 : ℝ)]
  have ht3 : 2 * y ^ (1 / 3 : ℝ) * Real.log y ≤ (1 / 3 : ℝ) * y ^ (3 / 4 : ℝ) := by
    have h1 : y ^ (1 / 3 : ℝ) * Real.log y ≤ y ^ (5 / 12 : ℝ) := by
      calc y ^ (1 / 3 : ℝ) * Real.log y ≤ y ^ (1 / 3 : ℝ) * y ^ (1 / 12 : ℝ) :=
            mul_le_mul_of_nonneg_left hlog (by positivity)
        _ = y ^ (5 / 12 : ℝ) := by rw [← Real.rpow_add hypos]; norm_num
    have hq : 10 ≤ y ^ (1 / 3 : ℝ) :=
      h10.trans (Real.rpow_le_rpow_of_exponent_le hy1 (by norm_num))
    have heq : y ^ (1 / 3 : ℝ) * y ^ (5 / 12 : ℝ) = y ^ (3 / 4 : ℝ) := by
      rw [← Real.rpow_add hypos]; norm_num
    have hm := mul_le_mul_of_nonneg_right hq (Real.rpow_nonneg hypos.le (5 / 12 : ℝ))
    rw [heq] at hm
    nlinarith [Real.rpow_pos_of_pos hypos (5 / 12 : ℝ)]
  linarith

private lemma prime_interval_card_lower :
    ∃ T₀ : ℝ, 4096 ≤ T₀ ∧ ∀ l r : ℝ, T₀ ≤ l → 2 * l ≤ r →
      (r - l) / (2 * Real.log r) ≤
        (((Finset.Icc 1 ⌊r⌋₊).filter (fun q => Nat.Prime q ∧ l < (q : ℝ) ∧ (q : ℝ) ≤ r)).card : ℝ) := by
  obtain ⟨T, hT4, hTh⟩ := eventually_thetaFn_34
  refine ⟨max T 4096, le_max_right _ _, fun l r hl hlr => ?_⟩
  have hlT : T ≤ l := le_trans (le_max_left _ _) hl
  have hrT : T ≤ r := by linarith
  have hl4 : 4096 ≤ l := le_trans (le_max_right _ _) hl
  have hr4 : 4096 ≤ r := by linarith
  have hrpos : 0 < r := by linarith
  have hlogr : 0 < Real.log r := Real.log_pos (by linarith)
  have hsub_sets : (Finset.Icc 1 ⌊l⌋₊).filter Nat.Prime ⊆ (Finset.Icc 1 ⌊r⌋₊).filter Nat.Prime := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_Icc] at hp ⊢
    exact ⟨⟨hp.1.1, le_trans hp.1.2 (Nat.floor_mono (by linarith))⟩, hp.2⟩
  have hsdiff_eq : ((Finset.Icc 1 ⌊r⌋₊).filter Nat.Prime) \ ((Finset.Icc 1 ⌊l⌋₊).filter Nat.Prime) =
      (Finset.Icc 1 ⌊r⌋₊).filter (fun q => Nat.Prime q ∧ l < (q : ℝ) ∧ (q : ℝ) ≤ r) := by
    ext q
    simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨⟨hq1, hqr⟩, hqp⟩, hnot⟩
      refine ⟨⟨hq1, hqr⟩, hqp, ?_, le_trans (by exact_mod_cast hqr) (Nat.floor_le hrpos.le)⟩
      by_contra hle
      push_neg at hle
      exact hnot ⟨⟨hq1, Nat.le_floor hle⟩, hqp⟩
    · rintro ⟨⟨hq1, hqr⟩, hqp, hql, _⟩
      refine ⟨⟨⟨hq1, hqr⟩, hqp⟩, ?_⟩
      rintro ⟨⟨_, hql'⟩, _⟩
      have := le_trans (by exact_mod_cast hql' : (q : ℝ) ≤ (⌊l⌋₊ : ℝ)) (Nat.floor_le (by linarith))
      linarith
  have htheta_diff : thetaFn r - thetaFn l =
      ∑ q ∈ (Finset.Icc 1 ⌊r⌋₊).filter (fun q => Nat.Prime q ∧ l < (q : ℝ) ∧ (q : ℝ) ≤ r),
        Real.log (q : ℝ) := by
    unfold thetaFn
    rw [← hsdiff_eq, Finset.sum_sdiff_eq_sub hsub_sets]
  have htheta_le : thetaFn r - thetaFn l ≤
      (((Finset.Icc 1 ⌊r⌋₊).filter (fun q => Nat.Prime q ∧ l < (q : ℝ) ∧ (q : ℝ) ≤ r)).card : ℝ) *
        Real.log r := by
    rw [htheta_diff, ← nsmul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_le_sum
    intro q hq
    have hq' := (Finset.mem_filter.mp hq).2
    exact Real.log_le_log (by exact_mod_cast hq'.1.pos) hq'.2.2
  have htheta_ge : (r - l) / 2 ≤ thetaFn r - thetaFn l := by
    have hel := abs_le.mp (hTh l hlT)
    have her := abs_le.mp (hTh r hrT)
    have hr34_le : r ^ (3 / 4 : ℝ) ≤ r / 8 := by
      have h8 : (8 : ℝ) ≤ r ^ (1 / 4 : ℝ) := by
        calc (8 : ℝ) = (4096 : ℝ) ^ (1 / 4 : ℝ) := by
              rw [show (4096 : ℝ) = (8 : ℝ) ^ (4 : ℕ) by norm_num, ← Real.rpow_natCast,
                ← Real.rpow_mul (by norm_num)]; norm_num
          _ ≤ r ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by positivity) hr4 (by norm_num)
      have hm := mul_le_mul_of_nonneg_right h8 (Real.rpow_nonneg hrpos.le (3 / 4 : ℝ))
      rw [← Real.rpow_add hrpos, show (1 / 4 : ℝ) + 3 / 4 = 1 by norm_num, Real.rpow_one] at hm
      linarith
    have hl34_le : l ^ (3 / 4 : ℝ) ≤ r ^ (3 / 4 : ℝ) :=
      Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
    linarith
  rw [div_le_iff₀ (by positivity)]
  nlinarith

/-! ## Section 3: Mertens shell bounds and `Aset71` reciprocal mass -/

private lemma mertens_shell_bounds :
    ∃ L_m : ℝ, 2 ≤ L_m ∧ ∀ lam : ℝ, L_m ≤ lam →
      (1 / 2 : ℝ) ≤ ∑ p ∈ (Finset.Icc 1 ⌈Real.exp (2 * lam)⌉₊).filter
        (fun ℓ => Nat.Prime ℓ ∧ Real.exp lam < (ℓ : ℝ) ∧ (ℓ : ℝ) ≤ Real.exp (2 * lam)),
          (1 : ℝ) / (p : ℝ) ∧
      ∑ p ∈ (Finset.Icc 1 ⌈Real.exp (2 * lam)⌉₊).filter
        (fun ℓ => Nat.Prime ℓ ∧ Real.exp lam < (ℓ : ℝ) ∧ (ℓ : ℝ) ≤ Real.exp (2 * lam)),
          (1 : ℝ) / (p : ℝ) ≤ 1 := by
  obtain ⟨Cm, hCm, hM⟩ := ErdosStraus.PrimeEstimates.Mertens.mertensSecond
  set M := ErdosStraus.PrimeEstimates.Mertens.mertensSecondConstant
  refine ⟨max 2 (10 * Cm), le_max_left _ _, fun lam hlam => ?_⟩
  have hlam2 : 2 ≤ lam := le_trans (le_max_left _ _) hlam
  have hlamCm : 10 * Cm ≤ lam := le_trans (le_max_right _ _) hlam
  have he1 : 2 ≤ Real.exp lam := by have := Real.add_one_le_exp lam; linarith
  have he2 : 2 ≤ Real.exp (2 * lam) := by have := Real.add_one_le_exp (2 * lam); linarith
  have h1 := abs_le.mp (hM (Real.exp lam) he1)
  have h2 := abs_le.mp (hM (Real.exp (2 * lam)) he2)
  rw [Real.log_exp] at h1 h2
  have hsub : ErdosStraus.PrimeEstimates.Mertens.primesUpTo ⌊Real.exp lam⌋₊ ⊆
      ErdosStraus.PrimeEstimates.Mertens.primesUpTo ⌊Real.exp (2 * lam)⌋₊ := by
    intro p hp
    rw [ErdosStraus.PrimeEstimates.Mertens.mem_primesUpTo] at hp ⊢
    exact ⟨hp.1, le_trans hp.2 (Nat.floor_mono (Real.exp_le_exp.mpr (by linarith)))⟩
  have hsdiff : ErdosStraus.PrimeEstimates.Mertens.primesUpTo ⌊Real.exp (2 * lam)⌋₊ \
        ErdosStraus.PrimeEstimates.Mertens.primesUpTo ⌊Real.exp lam⌋₊ =
      (Finset.Icc 1 ⌈Real.exp (2 * lam)⌉₊).filter
        (fun ℓ => Nat.Prime ℓ ∧ Real.exp lam < (ℓ : ℝ) ∧ (ℓ : ℝ) ≤ Real.exp (2 * lam)) := by
    ext p
    simp only [Finset.mem_sdiff, ErdosStraus.PrimeEstimates.Mertens.mem_primesUpTo,
      Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hp, hple⟩, hnot⟩
      have hpr : (p : ℝ) ≤ Real.exp (2 * lam) :=
        le_trans (by exact_mod_cast hple) (Nat.floor_le (by positivity))
      refine ⟨⟨hp.one_le, by exact_mod_cast hpr.trans (Nat.le_ceil _)⟩, hp, ?_, hpr⟩
      by_contra hle
      push_neg at hle
      exact hnot ⟨hp, Nat.le_floor hle⟩
    · rintro ⟨_, hp, hgt, hle⟩
      refine ⟨⟨hp, Nat.le_floor hle⟩, ?_⟩
      rintro ⟨_, hle'⟩
      have := le_trans (by exact_mod_cast hle' : (p : ℝ) ≤ (⌊Real.exp lam⌋₊ : ℝ))
        (Nat.floor_le (by positivity))
      linarith
  have hsum_eq : ∑ p ∈ (Finset.Icc 1 ⌈Real.exp (2 * lam)⌉₊).filter
        (fun ℓ => Nat.Prime ℓ ∧ Real.exp lam < (ℓ : ℝ) ∧ (ℓ : ℝ) ≤ Real.exp (2 * lam)),
        (1 : ℝ) / (p : ℝ) =
      (∑ p ∈ ErdosStraus.PrimeEstimates.Mertens.primesUpTo ⌊Real.exp (2 * lam)⌋₊, (1 : ℝ) / (p : ℝ)) -
      (∑ p ∈ ErdosStraus.PrimeEstimates.Mertens.primesUpTo ⌊Real.exp lam⌋₊, (1 : ℝ) / (p : ℝ)) := by
    rw [← hsdiff, Finset.sum_sdiff_eq_sub hsub]
  rw [hsum_eq]
  have hlog2_eq : Real.log (2 * lam) - Real.log lam = Real.log 2 := by
    rw [Real.log_mul (by norm_num) (by linarith)]; ring
  have hCm_bd : Cm / (2 * lam) + Cm / lam ≤ 3 / 20 := by
    have h1' : Cm / lam ≤ 1 / 10 := (div_le_iff₀ (by linarith)).mpr (by linarith)
    have h2' : Cm / (2 * lam) = (Cm / lam) / 2 := by ring
    linarith
  have hl2_lo : (69 / 100 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hl2_hi : Real.log 2 < (70 / 100 : ℝ) := by linarith [Real.log_two_lt_d9]
  unfold ErdosStraus.PrimeEstimates.Mertens.primeReciprocalSum at h1 h2
  constructor <;> linarith

private lemma markSet71_eq_shell {k : ℕ} {lam : ℕ → ℝ} (hAdm : Adm k lam) (i : Fin k) :
    markSet71 k lam i = (Finset.Icc 1 ⌈Real.exp (2 * lam ((i : ℕ) + 1))⌉₊).filter
      (fun ℓ => Nat.Prime ℓ ∧ Real.exp (lam ((i : ℕ) + 1)) < (ℓ : ℝ) ∧
        (ℓ : ℝ) ≤ Real.exp (2 * lam ((i : ℕ) + 1))) := by
  ext ℓ
  simp only [markSet71, Finset.mem_filter, Finset.mem_Icc]
  have htop : lam ((i : ℕ) + 1) ≤ lam k := lam_le_top hAdm ((i : ℕ) + 1) (by omega) (by omega)
  constructor
  · rintro ⟨⟨h1, _⟩, hp, hlo, hhi⟩
    exact ⟨⟨h1, by exact_mod_cast hhi.trans (Nat.le_ceil _)⟩, hp, hlo, hhi⟩
  · rintro ⟨⟨h1, _⟩, hp, hlo, hhi⟩
    have hhi' : (ℓ : ℝ) ≤ Real.exp (2 * lam k) :=
      hhi.trans (Real.exp_le_exp.mpr (by linarith))
    exact ⟨⟨h1, by exact_mod_cast hhi'.trans (Nat.le_ceil _)⟩, hp, hlo, hhi⟩

private lemma Vmass71_bounds {k : ℕ} {lam : ℕ → ℝ} (hAdm : Adm k lam) {L_m : ℝ}
    (hLm : ∀ y : ℝ, L_m ≤ y →
      (1 / 2 : ℝ) ≤ ∑ p ∈ (Finset.Icc 1 ⌈Real.exp (2 * y)⌉₊).filter
        (fun ℓ => Nat.Prime ℓ ∧ Real.exp y < (ℓ : ℝ) ∧ (ℓ : ℝ) ≤ Real.exp (2 * y)), (1 : ℝ) / (p : ℝ) ∧
      ∑ p ∈ (Finset.Icc 1 ⌈Real.exp (2 * y)⌉₊).filter
        (fun ℓ => Nat.Prime ℓ ∧ Real.exp y < (ℓ : ℝ) ∧ (ℓ : ℝ) ≤ Real.exp (2 * y)), (1 : ℝ) / (p : ℝ) ≤ 1)
    (h1 : L_m ≤ lam 1) :
    (1 / 2 : ℝ) ^ k ≤ Vmass71 k lam ∧ Vmass71 k lam ≤ 1 := by
  have hfac : ∀ i : Fin k, (1 / 2 : ℝ) ≤ ∑ ℓ ∈ markSet71 k lam i, (1 : ℝ) / (ℓ : ℝ) ∧
      ∑ ℓ ∈ markSet71 k lam i, (1 : ℝ) / (ℓ : ℝ) ≤ 1 := by
    intro i
    rw [markSet71_eq_shell hAdm i]
    apply hLm
    rcases eq_or_lt_of_le (show 1 ≤ (i : ℕ) + 1 by omega) with hi | hi
    · rw [← hi]; exact h1
    · have := lam_mono hAdm 1 ((i : ℕ) + 1) le_rfl hi i.isLt
      linarith [hAdm.1]
  unfold Vmass71
  constructor
  · calc (1 / 2 : ℝ) ^ k = ∏ _i : Fin k, (1 / 2 : ℝ) := by simp
      _ ≤ ∏ i : Fin k, ∑ ℓ ∈ markSet71 k lam i, (1 : ℝ) / (ℓ : ℝ) :=
          Finset.prod_le_prod₀ (fun _ _ => by norm_num) (fun i _ => (hfac i).1)
  · calc ∏ i : Fin k, ∑ ℓ ∈ markSet71 k lam i, (1 : ℝ) / (ℓ : ℝ)
        ≤ ∏ _i : Fin k, (1 : ℝ) :=
          Finset.prod_le_prod₀ (fun i _ => by linarith [(hfac i).1]) (fun i _ => (hfac i).2)
      _ = 1 := by simp

private lemma Vmass71_le_sum_inv_Aset71 {k : ℕ} {lam : ℕ → ℝ} (hAdm : Adm k lam) :
    Vmass71 k lam ≤ ∑ a ∈ Aset71 k lam, (1 : ℝ) / (a : ℝ) := by
  classical
  have hprime : ∀ i : Fin k, ∀ p ∈ markSet71 k lam i, p.Prime := fun i p hp =>
    (Finset.mem_filter.mp hp).2.1
  have hdisj : ∀ i j : Fin k, i ≠ j → Disjoint (markSet71 k lam i) (markSet71 k lam j) :=
    fun _ _ hij => markSet_disjoint hAdm hij
  have hid := KcLem72Hunt.sum_image_prod (markSet71 k lam) hprime hdisj (fun _ => (1 : ℝ))
  simp only [Finset.prod_const_one, mul_one] at hid
  have hsub : (Fintype.piFinset (markSet71 k lam)).image (fun f => ∏ i : Fin k, f i) ⊆
      Aset71 k lam := by
    intro a ha
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp ha
    have hfmem : ∀ i, f i ∈ markSet71 k lam i := Fintype.mem_piFinset.mp hf
    have hfp : ∀ i, (f i).Prime := fun i => hprime i (f i) (hfmem i)
    have hinj : Function.Injective f := KcLem72Hunt.pi_injective (markSet71 k lam) hdisj f hfmem
    have hpf : (∏ i : Fin k, f i).primeFactors = Finset.univ.image f :=
      KcLem72Hunt.primeFactors_prod_fin f hinj hfp
    have hsq : Squarefree (∏ i : Fin k, f i) := by
      have hprod : ∏ i : Fin k, f i = ∏ p ∈ (Finset.univ : Finset (Fin k)).image f, id p := by
        rw [Finset.prod_image (fun x _ y _ h => hinj h)]; rfl
      rw [hprod]
      exact (KcThm26.MinRed.squarefree_prod_distinct_primes _ id
        (fun p hp => by obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hp; exact hfp i)
        (Set.injOn_id _)).1
    have h1le : 1 ≤ ∏ i : Fin k, f i := Finset.one_le_prod fun i _ => (hfp i).one_le
    have hle_exp : ((∏ i : Fin k, f i : ℕ) : ℝ) ≤
        Real.exp (2 * ∑ i ∈ Finset.Icc 1 k, lam i) := by
      push_cast
      have hsum_eq : ∑ i : Fin k, lam ((i : ℕ) + 1) = ∑ i ∈ Finset.Icc 1 k, lam i := by
        refine Finset.sum_bij (fun i _ => (i : ℕ) + 1) ?_ ?_ ?_ ?_
        · intro i _; simp only [Finset.mem_Icc]; omega
        · intro i₁ _ i₂ _ h; ext; omega
        · intro m hm; simp only [Finset.mem_Icc] at hm
          exact ⟨⟨m - 1, by omega⟩, Finset.mem_univ _, by dsimp only; omega⟩
        · intro i _; rfl
      rw [← hsum_eq, Finset.mul_sum, Real.exp_sum]
      exact Finset.prod_le_prod₀ (fun i _ => Nat.cast_nonneg _)
        (fun i _ => (Finset.mem_filter.mp (hfmem i)).2.2.2)
    have hle_ceil : ∏ i : Fin k, f i ≤ ⌈Real.exp (2 * ∑ i ∈ Finset.Icc 1 k, lam i)⌉₊ := by
      exact_mod_cast hle_exp.trans (Nat.le_ceil _)
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h1le, hle_ceil⟩, hsq, ?_, ?_⟩
    · rw [hpf, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    · intro i
      have hfilt : (Finset.univ.image f).filter (fun ℓ => ℓ ∈ markSet71 k lam i) = {f i} := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
          Finset.mem_singleton]
        constructor
        · rintro ⟨⟨j, rfl⟩, hpi⟩
          by_contra hne
          have hji : j ≠ i := fun h => hne (congrArg f h)
          exact Finset.disjoint_left.mp (hdisj j i hji) (hfmem j) hpi
        · rintro rfl
          exact ⟨⟨i, rfl⟩, hfmem i⟩
      rw [hpf, hfilt, Finset.card_singleton]
  calc Vmass71 k lam = ∏ i : Fin k, ∑ p ∈ markSet71 k lam i, (1 : ℝ) / (p : ℝ) := rfl
    _ = ∑ a ∈ (Fintype.piFinset (markSet71 k lam)).image (fun f => (∏ i : Fin k, f i : ℕ)),
          (1 : ℝ) / (a : ℝ) := hid.symm
    _ ≤ ∑ a ∈ Aset71 k lam, (1 : ℝ) / (a : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)

/-! ## Section 4: Uniqueness of `(a, q)` representation and prime-power tail -/

private lemma FShift1_le_inv_V {x : ℝ} {k : ℕ} {lam : ℕ → ℝ} (hAdm : Adm k lam)
    (hx : 4096 ≤ x) (hVpos : 0 < Vmass71 k lam)
    (htop : Real.exp (2 * (k : ℝ) * lam k) ≤ x ^ (1 / 10 : ℝ)) (n : ℕ) :
    FShift1 x k lam (fun _ => x / 2) (fun _ => x) n ≤ 1 / Vmass71 k lam := by
  classical
  unfold FShift1
  have hxpos : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  suffices hsum : (∑ a ∈ Aset71 k lam, ∑ q ∈ rng x 1,
      if (Nat.Prime q ∧ ((2 * a : ℤ) * (q : ℤ) = (n : ℤ) - 1) ∧
          x / 2 ≤ (n : ℝ) ∧ (n : ℝ) ≤ x) then (1 : ℝ) else 0) ≤ 1 by
    calc (1 / Vmass71 k lam) * _ ≤ (1 / Vmass71 k lam) * 1 :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = 1 / Vmass71 k lam := mul_one _
  have huniq : ∀ a₁ ∈ Aset71 k lam, ∀ q₁, Nat.Prime q₁ → (2 * a₁ : ℤ) * (q₁ : ℤ) = (n : ℤ) - 1 →
      x / 2 ≤ (n : ℝ) →
      ∀ a₂ ∈ Aset71 k lam, ∀ q₂, Nat.Prime q₂ → (2 * a₂ : ℤ) * (q₂ : ℤ) = (n : ℤ) - 1 →
      a₁ = a₂ ∧ q₁ = q₂ := by
    intro a₁ ha₁ q₁ hq₁ h1 hnx a₂ ha₂ q₂ hq₂ h2
    have ha₁_le : (a₁ : ℝ) ≤ x ^ (1 / 10 : ℝ) :=
      (le_exp_top hAdm (Finset.mem_filter.mp ha₁).2).trans htop
    have ha₂_le : (a₂ : ℝ) ≤ x ^ (1 / 10 : ℝ) :=
      (le_exp_top hAdm (Finset.mem_filter.mp ha₂).2).trans htop
    have ha₁_pos : (0 : ℝ) < a₁ := by
      exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp ha₁).1).1
    have hq₁_gt : x ^ (1 / 4 : ℝ) < (q₁ : ℝ) := by
      have h1R : (2 * (a₁ : ℝ)) * (q₁ : ℝ) = (n : ℝ) - 1 := by exact_mod_cast h1
      have h4 : (8 : ℝ) ≤ x ^ (1 / 4 : ℝ) := by
        calc (8 : ℝ) = (4096 : ℝ) ^ (1 / 4 : ℝ) := by
              rw [show (4096 : ℝ) = (8 : ℝ) ^ (4 : ℕ) by norm_num, ← Real.rpow_natCast,
                ← Real.rpow_mul (by norm_num)]; norm_num
          _ ≤ x ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by positivity) hx (by norm_num)
      have hprod : 2 * x ^ (1 / 10 : ℝ) * x ^ (1 / 4 : ℝ) < x / 2 - 1 := by
        have h1' : x ^ (1 / 10 : ℝ) * x ^ (1 / 4 : ℝ) = x ^ (7 / 20 : ℝ) := by
          rw [← Real.rpow_add hxpos]; norm_num
        have h2' : x ^ (7 / 20 : ℝ) * x ^ (1 / 4 : ℝ) ≤ x ^ (3 / 5 : ℝ) := by
          rw [← Real.rpow_add hxpos]; exact Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
        have h3' : x ^ (3 / 5 : ℝ) * x ^ (1 / 4 : ℝ) ≤ x := by
          rw [← Real.rpow_add hxpos]; conv_rhs => rw [← Real.rpow_one x]
          exact Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
        have hm1 : 8 * x ^ (7 / 20 : ℝ) ≤ x ^ (3 / 5 : ℝ) :=
          (mul_le_mul_of_nonneg_right h4 (by positivity)).trans (by linarith)
        have hm2 : 8 * x ^ (3 / 5 : ℝ) ≤ x :=
          (mul_le_mul_of_nonneg_right h4 (by positivity)).trans (by linarith)
        rw [mul_assoc, h1']
        linarith [Real.rpow_pos_of_pos hxpos (7 / 20 : ℝ)]
      have hle_lhs : 2 * (a₁ : ℝ) * x ^ (1 / 4 : ℝ) ≤ 2 * x ^ (1 / 10 : ℝ) * x ^ (1 / 4 : ℝ) := by
        have : 0 ≤ x ^ (1 / 4 : ℝ) := by positivity
        nlinarith
      nlinarith
    have ha₂_lt_q₁ : a₂ < q₁ := by
      have hpow : x ^ (1 / 10 : ℝ) ≤ x ^ (1 / 4 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
      have : (a₂ : ℝ) < (q₁ : ℝ) := by linarith
      exact_mod_cast this
    have h2_lt_q₁ : 2 < q₁ := by
      have h4 : (8 : ℝ) ≤ x ^ (1 / 4 : ℝ) := by
        calc (8 : ℝ) = (4096 : ℝ) ^ (1 / 4 : ℝ) := by
              rw [show (4096 : ℝ) = (8 : ℝ) ^ (4 : ℕ) by norm_num, ← Real.rpow_natCast,
                ← Real.rpow_mul (by norm_num)]; norm_num
          _ ≤ x ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by positivity) hx (by norm_num)
      have : (2 : ℝ) < (q₁ : ℝ) := by linarith
      exact_mod_cast this
    have heqN : 2 * a₁ * q₁ = 2 * a₂ * q₂ := by
      have : ((2 * a₁ * q₁ : ℕ) : ℤ) = ((2 * a₂ * q₂ : ℕ) : ℤ) := by push_cast; linarith
      exact_mod_cast this
    have hdvd : q₁ ∣ 2 * a₂ * q₂ := ⟨2 * a₁, by linarith⟩
    have hq₁_dvd_q₂ : q₁ ∣ q₂ := by
      rcases hq₁.dvd_mul.mp hdvd with h2a | hq2
      · exfalso
        rcases hq₁.dvd_mul.mp h2a with h2d | ha2d
        · exact absurd (Nat.le_of_dvd (by norm_num) h2d) (by omega)
        · have ha₂_pos : 0 < a₂ := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha₂).1).1
          exact absurd (Nat.le_of_dvd ha₂_pos ha2d) (by omega)
      · exact hq2
    have hq_eq : q₁ = q₂ := (Nat.prime_dvd_prime_iff_eq hq₁ hq₂).mp hq₁_dvd_q₂
    subst hq_eq
    have ha_eq : a₁ = a₂ := by
      have hpos : 0 < 2 * q₁ := by have := hq₁.pos; omega
      have : (2 * q₁) * a₁ = (2 * q₁) * a₂ := by linarith
      exact mul_left_cancel₀ hpos.ne' this
    exact ⟨ha_eq, rfl⟩
  by_cases hex : ∃ a₀ ∈ Aset71 k lam, ∃ q₀ ∈ rng x 1,
      Nat.Prime q₀ ∧ (2 * a₀ : ℤ) * (q₀ : ℤ) = (n : ℤ) - 1 ∧ x / 2 ≤ (n : ℝ) ∧ (n : ℝ) ≤ x
  · obtain ⟨a₀, ha₀, q₀, hq₀, hqp₀, heq₀, hlo₀, hhi₀⟩ := hex
    rw [Finset.sum_eq_single a₀]
    · rw [Finset.sum_eq_single q₀]
      · rw [if_pos ⟨hqp₀, heq₀, hlo₀, hhi₀⟩]
      · intro q _ hqne
        refine if_neg fun h => hqne (huniq a₀ ha₀ q₀ hqp₀ heq₀ hlo₀ a₀ ha₀ q h.1 h.2.1).2.symm
      · intro h; exact absurd hq₀ h
    · intro a ha hane
      refine Finset.sum_eq_zero fun q _ => if_neg fun h =>
        hane (huniq a₀ ha₀ q₀ hqp₀ heq₀ hlo₀ a ha q h.1 h.2.1).1.symm
    · intro h; exact absurd ha₀ h
  · refine le_of_eq_of_le (Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun q hq =>
      if_neg fun h => hex ⟨a, ha, q, hq, h.1, h.2.1, h.2.2.1, h.2.2.2⟩) zero_le_one

private lemma composite_prime_power_card_le (X : ℕ) (hX : 16 ≤ X) :
    (((Finset.Icc 1 X).filter (fun n => ¬ Nat.Prime n ∧ IsPrimePow n)).card : ℝ) ≤
      ((Nat.sqrt X + 1 : ℕ) : ℝ) * ((Nat.log 2 X + 2 : ℕ) : ℝ) := by
  classical
  have hsub : (Finset.Icc 1 X).filter (fun n => ¬ Nat.Prime n ∧ IsPrimePow n) ⊆
      ((Finset.range (Nat.sqrt X + 1)) ×ˢ (Finset.range (Nat.log 2 X + 2))).image
        (fun pm : ℕ × ℕ => pm.1 ^ pm.2) := by
    intro n hn
    obtain ⟨hnI, hnp, hpp⟩ := Finset.mem_filter.mp hn
    rw [Finset.mem_Icc] at hnI
    rw [isPrimePow_nat_iff] at hpp
    obtain ⟨p, m, hp, hm, rfl⟩ := hpp
    have hm2 : 2 ≤ m := by
      by_contra hlt
      have hm1 : m = 1 := by omega
      subst hm1; rw [pow_one] at hnp; exact hnp hp
    have hp_sq : p * p ≤ X := by
      have : p ^ 2 ≤ p ^ m := Nat.pow_le_pow_right hp.pos hm2
      calc p * p = p ^ 2 := (sq p).symm
        _ ≤ p ^ m := this
        _ ≤ X := hnI.2
    have hp_le : p ≤ Nat.sqrt X := Nat.le_sqrt.mpr hp_sq
    have hm_le : m ≤ Nat.log 2 X := by
      have h2m : 2 ^ m ≤ X := (Nat.pow_le_pow_left hp.two_le m).trans hnI.2
      exact Nat.le_log_of_pow_le (by norm_num) h2m
    exact Finset.mem_image.mpr ⟨(p, m), Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩, rfl⟩
  have hc := (Finset.card_le_card hsub).trans Finset.card_image_le
  rw [Finset.card_product, Finset.card_range, Finset.card_range] at hc
  exact_mod_cast hc

/-! ## Section 5: Uniform lower bound for one admissible family `lam` -/

open Classical in
private def S_lam (x : ℕ) (k : ℕ) (lam : ℕ → ℝ) : Finset ℕ :=
  (Finset.range (x + 1)).filter fun p =>
    Nat.Prime p ∧ ((x : ℝ) / 2) ≤ (p : ℝ) ∧ (p : ℝ) ≤ (x : ℝ) ∧
      ∃ a ∈ Aset71 k lam, ∃ q : ℕ, Nat.Prime q ∧ (2 * a : ℤ) * (q : ℤ) = (p : ℤ) - 1

set_option maxHeartbeats 1600000 in
private lemma single_lam_card_lower (k : ℕ) (hk7 : 7 ≤ k) :
    let θ₂ : ℝ := 1 / 1000
    let ζ : ℝ := 999 / 1000
    let ι : ℝ := 996 / 1000
    let ϱ : ℝ := 998 / 1000
    let Cp : ℝ := 1 / 1000
    let Ep : ℝ := 544 / 100
    let B₀ : ℝ := B071S θ₂ ζ ι ϱ Cp Ep k
    ∃ c₅ : ℝ, 0 < c₅ ∧ ∃ x₀ : ℝ, 4096 ≤ x₀ ∧ ∀ x : ℕ, x₀ ≤ (x : ℝ) →
      ∀ lam : ℕ → ℝ, Fam71 (x : ℝ) k lam B₀ θ₂ →
        c₅ * (x : ℝ) / (Real.log (x : ℝ)) ^ 2 ≤ ((S_lam x k lam).card : ℝ) := by
  classical
  intro θ₂ ζ ι ϱ Cp Ep B₀
  have hk1 : 1 ≤ k := by omega
  have hk7r : (7 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk7
  set ζ' : ℝ := 9995 / 10000
  have hF_pos : (0 : ℝ) < Ep + 4 * Cp - 2 * ζ := by norm_num [Ep, Cp, ζ]
  have h2F : 2 * (Ep + 4 * Cp - 2 * ζ) < ι * (k : ℝ) := by
    calc 2 * (Ep + 4 * Cp - 2 * ζ) = 6892 / 1000 := by norm_num [Ep, Cp, ζ]
      _ < 6972 / 1000 := by norm_num
      _ ≤ ι * (k : ℝ) := by dsimp only [ι]; nlinarith
  have hFϱ : (Ep + 4 * Cp - 2 * ζ) + ϱ < ι * (k : ℝ) := by
    calc (Ep + 4 * Cp - 2 * ζ) + ϱ = 4444 / 1000 := by norm_num [Ep, Cp, ζ, ϱ]
      _ < 6972 / 1000 := by norm_num
      _ ≤ ι * (k : ℝ) := by dsimp only [ι]; nlinarith
  have hH : Hyp71S θ₂ ζ ι ϱ Cp Ep k :=
    ⟨by norm_num [θ₂], by norm_num [θ₂], by norm_num [θ₂, ζ], by norm_num [ζ],
      by norm_num [ι], by norm_num [θ₂, ι, ϱ], by norm_num [ϱ, θ₂],
      by norm_num [Cp], by norm_num [Ep], hF_pos, hk1, h2F, hFϱ⟩
  have hB₀2 : 2 ≤ B₀ := by
    have hP : ParamHypS θ₂ ζ ι ϱ (1 / 11) Cp Ep ζ k :=
      ⟨by norm_num [θ₂], by norm_num [θ₂], by norm_num [θ₂, ζ], by norm_num [ζ],
        by norm_num [ζ], by norm_num [ι], by norm_num [θ₂, ι, ϱ], by norm_num [ϱ, θ₂],
        by norm_num, by norm_num, by norm_num [Cp], by norm_num [Ep], Or.inr rfl,
        by unfold KcShiftTII.Fpar; linarith, hk1,
        by unfold KcShiftTII.Fpar; linarith, by unfold KcShiftTII.Fpar; linarith⟩
    exact (paramHypS_facts hP).2.2.2.2.2.2.2.2.2.2
  obtain ⟨CII, hCII, xII, _, hTII⟩ := typeII_shift1 θ₂ ζ ι ϱ Cp Ep ζ' k hH
    (by norm_num [θ₂, ζ, ζ']) (by norm_num [ζ']) (by norm_num [Ep, Cp, ζ'])
  obtain ⟨CI, hCI, xI, _, hTI⟩ := typeI_shift1 θ₂ ζ' k
    (by norm_num [θ₂]) (by norm_num [θ₂]) (by norm_num [θ₂, ζ']) (by norm_num [ζ'])
    hk1 B₀ hB₀2 2 (by norm_num)
  obtain ⟨T₀, hT₀, hPr⟩ := prime_interval_card_lower
  obtain ⟨L_m, hLm2, hMert⟩ := mertens_shell_bounds
  set C2val : ℝ := ∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1
  have hC2pos : 0 < C2val := C2_pos
  set c_main : ℝ := C2val / 4
  have hcmain_pos : 0 < c_main := by positivity
  -- Asymptotic thresholds for all error terms to be ≤ (c_main / 8) * x / L
  have hev_all : ∀ᶠ x : ℝ in Filter.atTop,
      4096 ≤ x ∧ xII ≤ x ∧ xI ≤ x ∧
      L_m ≤ B₀ * Real.log (Real.log x) ∧
      2 * (k : ℝ) * (Real.log x) ^ θ₂ ≤ (1 / 10 : ℝ) * Real.log x ∧
      8 * T₀ * x ^ (1 / 10 : ℝ) ≤ x / 4 ∧
      4 * x ^ (3 / 4 : ℝ) ≤ x / 2 ∧
      Real.exp ((Real.log x) ^ ζ') < x / 2 ∧
      CI * Real.log x ^ (-(2 : ℝ)) ≤ (c_main / 8) * (1 / Real.log x) ∧
      CII * ((k : ℝ) * (Real.log x) ^ θ₂ / Real.log 2 + 3) *
        Real.log x ^ (3 / 2 - Cp - Ep / 2) * Real.log (Real.log x) ≤
          (c_main / 8) * (1 / Real.log x) ∧
      ((Real.sqrt x + 2) * (Real.log x / Real.log 2 + 3) * Real.log x) / ((1 / 2 : ℝ) ^ k) ≤
        (c_main / 8) * x / Real.log x := by
    have hL_top : Filter.Tendsto Real.log Filter.atTop Filter.atTop := Real.tendsto_log_atTop
    have hLL_top : Filter.Tendsto (fun x : ℝ => Real.log (Real.log x)) Filter.atTop Filter.atTop :=
      hL_top.comp hL_top
    have e1 : ∀ᶠ x : ℝ in Filter.atTop, 4096 ≤ x ∧ xII ≤ x ∧ xI ≤ x :=
      (Filter.eventually_ge_atTop (4096 : ℝ)).and
        ((Filter.eventually_ge_atTop xII).and (Filter.eventually_ge_atTop xI))
    have e2 : ∀ᶠ x : ℝ in Filter.atTop, L_m ≤ B₀ * Real.log (Real.log x) := by
      filter_upwards [hLL_top.eventually_ge_atTop (L_m / B₀)] with x hx
      have h1 := (div_le_iff₀ (by linarith : (0 : ℝ) < B₀)).mp hx
      linarith
    have e3 : ∀ᶠ x : ℝ in Filter.atTop,
        2 * (k : ℝ) * (Real.log x) ^ θ₂ ≤ (1 / 10 : ℝ) * Real.log x := by
      have h : ∀ᶠ L : ℝ in Filter.atTop, 20 * (k : ℝ) ≤ L ^ (1 - θ₂) :=
        (tendsto_rpow_atTop (show (0 : ℝ) < 1 - θ₂ by norm_num [θ₂])).eventually_ge_atTop _
      filter_upwards [hL_top.eventually h, hL_top.eventually (Filter.eventually_ge_atTop 2)] with x hx hL2
      have hm := mul_le_mul_of_nonneg_right hx (Real.rpow_nonneg (by linarith) θ₂)
      rw [← Real.rpow_add (by linarith), show 1 - θ₂ + θ₂ = 1 by ring, Real.rpow_one] at hm
      linarith
    have e4 : ∀ᶠ x : ℝ in Filter.atTop,
        8 * T₀ * x ^ (1 / 10 : ℝ) ≤ x / 4 ∧ 4 * x ^ (3 / 4 : ℝ) ≤ x / 2 := by
      have h1 : ∀ᶠ x : ℝ in Filter.atTop, 32 * T₀ ≤ x ^ (9 / 10 : ℝ) :=
        (tendsto_rpow_atTop (show (0 : ℝ) < 9 / 10 by norm_num)).eventually_ge_atTop _
      have h2 : ∀ᶠ x : ℝ in Filter.atTop, (8 : ℝ) ≤ x ^ (1 / 4 : ℝ) :=
        (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 4 by norm_num)).eventually_ge_atTop _
      filter_upwards [h1, h2, Filter.eventually_ge_atTop (2 : ℝ)] with x hx1 hx2 hx2'
      have hxpos : 0 < x := by linarith
      constructor
      · have hm := mul_le_mul_of_nonneg_right hx1 (Real.rpow_nonneg hxpos.le (1 / 10 : ℝ))
        rw [← Real.rpow_add hxpos, show (9 / 10 : ℝ) + 1 / 10 = 1 by norm_num, Real.rpow_one] at hm
        linarith
      · have hm := mul_le_mul_of_nonneg_right hx2 (Real.rpow_nonneg hxpos.le (3 / 4 : ℝ))
        rw [← Real.rpow_add hxpos, show (1 / 4 : ℝ) + 3 / 4 = 1 by norm_num, Real.rpow_one] at hm
        linarith
    have e5 : ∀ᶠ x : ℝ in Filter.atTop, Real.exp ((Real.log x) ^ ζ') < x / 2 := by
      have h : ∀ᶠ L : ℝ in Filter.atTop, L ^ ζ' < L - Real.log 2 := by
        have h1 : ∀ᶠ L : ℝ in Filter.atTop, (2 : ℝ) ≤ L ^ (1 - ζ') :=
          (tendsto_rpow_atTop (show (0 : ℝ) < 1 - ζ' by norm_num [ζ'])).eventually_ge_atTop _
        filter_upwards [h1, Filter.eventually_ge_atTop (10 : ℝ)] with L hL hL10
        have hm := mul_le_mul_of_nonneg_right hL (Real.rpow_nonneg (by linarith) ζ')
        rw [← Real.rpow_add (by linarith), show 1 - ζ' + ζ' = 1 by ring, Real.rpow_one] at hm
        have := Real.log_two_lt_d9
        linarith
      filter_upwards [hL_top.eventually h, Filter.eventually_ge_atTop (2 : ℝ)] with x hx hx2
      have hlt := Real.exp_lt_exp.mpr hx
      rwa [Real.exp_sub, Real.exp_log (by linarith), Real.exp_log (by norm_num)] at hlt
    have e6 : ∀ᶠ x : ℝ in Filter.atTop,
        CI * Real.log x ^ (-(2 : ℝ)) ≤ (c_main / 8) * (1 / Real.log x) := by
      filter_upwards [hL_top.eventually (Filter.eventually_ge_atTop (max 2 (8 * CI / c_main)))] with x hx
      have hLpos : 0 < Real.log x := lt_of_lt_of_le (by norm_num) (le_trans (le_max_left _ _) hx)
      have hLge : 8 * CI / c_main ≤ Real.log x := le_trans (le_max_right _ _) hx
      have hpow : Real.log x ^ (-(2 : ℝ)) = 1 / (Real.log x * Real.log x) := by
        rw [Real.rpow_neg hLpos.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
          sq, one_div]
      rw [hpow]
      have : CI ≤ (c_main / 8) * Real.log x := by
        have := (div_le_iff₀ hcmain_pos).mp hLge; linarith
      rw [mul_one_div, mul_one_div, div_le_div_iff₀ (mul_pos hLpos hLpos) hLpos]
      nlinarith
    have e7 : ∀ᶠ x : ℝ in Filter.atTop,
        CII * ((k : ℝ) * (Real.log x) ^ θ₂ / Real.log 2 + 3) *
          Real.log x ^ (3 / 2 - Cp - Ep / 2) * Real.log (Real.log x) ≤
            (c_main / 8) * (1 / Real.log x) := by
      set K2 : ℝ := CII * ((k : ℝ) / Real.log 2 + 3)
      have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hK2pos : 0 < K2 := by positivity
      have hLlog : ∀ᶠ L : ℝ in Filter.atTop, Real.log L ≤ L ^ (1 / 10 : ℝ) := by
        have h := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 10 by norm_num)).bound one_pos
        filter_upwards [h, Filter.eventually_ge_atTop (2 : ℝ)] with L hL hL2
        rw [Real.norm_of_nonneg (Real.log_nonneg (by linarith)),
          Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _), one_mul] at hL
        exact hL
      have hLpow : ∀ᶠ L : ℝ in Filter.atTop, 8 * K2 / c_main ≤ L ^ (1 / 10 : ℝ) :=
        (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 10 by norm_num)).eventually_ge_atTop _
      filter_upwards [hL_top.eventually (hLlog.and (hLpow.and (Filter.eventually_ge_atTop (2 : ℝ))))]
        with x ⟨hlog, hpow, hL2⟩
      set L := Real.log x
      have hLpos : 0 < L := by linarith
      have hL1 : 1 ≤ L := by linarith
      have hScl_le : ((k : ℝ) * L ^ θ₂ / Real.log 2 + 3) ≤ ((k : ℝ) / Real.log 2 + 3) * L ^ θ₂ := by
        have h1 : 1 ≤ L ^ θ₂ := Real.one_le_rpow hL1 (by norm_num [θ₂])
        have : (k : ℝ) * L ^ θ₂ / Real.log 2 = ((k : ℝ) / Real.log 2) * L ^ θ₂ := by ring
        nlinarith
      have hK_le : K2 ≤ (c_main / 8) * L ^ (1 / 10 : ℝ) := by
        have := (div_le_iff₀ hcmain_pos).mp hpow; linarith
      have hexp : L ^ θ₂ * L ^ (3 / 2 - Cp - Ep / 2) * L ^ (1 / 10 : ℝ) * L ^ (1 / 10 : ℝ) ≤
          L ^ (-(1 : ℝ)) := by
        rw [← Real.rpow_add hLpos, ← Real.rpow_add hLpos, ← Real.rpow_add hLpos]
        exact Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num [θ₂, Cp, Ep])
      calc CII * ((k : ℝ) * L ^ θ₂ / Real.log 2 + 3) * L ^ (3 / 2 - Cp - Ep / 2) * Real.log L
          ≤ CII * (((k : ℝ) / Real.log 2 + 3) * L ^ θ₂) * L ^ (3 / 2 - Cp - Ep / 2) *
              L ^ (1 / 10 : ℝ) := by
            have h1 : CII * ((k : ℝ) * L ^ θ₂ / Real.log 2 + 3) ≤
                CII * (((k : ℝ) / Real.log 2 + 3) * L ^ θ₂) :=
              mul_le_mul_of_nonneg_left hScl_le hCII.le
            have h2 := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hLpos.le (3 / 2 - Cp - Ep / 2))
            exact mul_le_mul h2 hlog (Real.log_nonneg hL1) (by positivity)
        _ = K2 * (L ^ θ₂ * L ^ (3 / 2 - Cp - Ep / 2) * L ^ (1 / 10 : ℝ)) := by
            dsimp only [K2]; ring
        _ ≤ ((c_main / 8) * L ^ (1 / 10 : ℝ)) *
              (L ^ θ₂ * L ^ (3 / 2 - Cp - Ep / 2) * L ^ (1 / 10 : ℝ)) :=
            mul_le_mul_of_nonneg_right hK_le (by positivity)
        _ = (c_main / 8) * (L ^ θ₂ * L ^ (3 / 2 - Cp - Ep / 2) * L ^ (1 / 10 : ℝ) *
              L ^ (1 / 10 : ℝ)) := by ring
        _ ≤ (c_main / 8) * L ^ (-(1 : ℝ)) := mul_le_mul_of_nonneg_left hexp (by positivity)
        _ = (c_main / 8) * (1 / L) := by rw [Real.rpow_neg_one, one_div]
    have e8 : ∀ᶠ x : ℝ in Filter.atTop,
        ((Real.sqrt x + 2) * (Real.log x / Real.log 2 + 3) * Real.log x) / ((1 / 2 : ℝ) ^ k) ≤
          (c_main / 8) * x / Real.log x := by
      have h1 : ∀ᶠ x : ℝ in Filter.atTop, Real.log x ≤ x ^ (1 / 12 : ℝ) := by
        have h := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 12 by norm_num)).bound one_pos
        filter_upwards [h, Filter.eventually_ge_atTop (2 : ℝ)] with x hx hx2
        rw [Real.norm_of_nonneg (Real.log_nonneg (by linarith)),
          Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _), one_mul] at hx
        exact hx
      set K3 : ℝ := 3 * (1 / Real.log 2 + 3) / ((1 / 2 : ℝ) ^ k)
      have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hK3 : 0 < K3 := by positivity
      have h2 : ∀ᶠ x : ℝ in Filter.atTop, 8 * K3 / c_main ≤ x ^ (1 / 4 : ℝ) :=
        (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 4 by norm_num)).eventually_ge_atTop _
      filter_upwards [h1, h2, Filter.eventually_ge_atTop (16 : ℝ)] with x hx1 hx2 hx16
      have hxpos : 0 < x := by linarith
      have hx1' : 1 ≤ x := by linarith
      have hLpos : 0 < Real.log x := Real.log_pos (by linarith)
      have hL1 : 1 ≤ Real.log x := by
        have := Real.log_le_log (by norm_num : (0 : ℝ) < 3) (by linarith : (3 : ℝ) ≤ x)
        linarith [one_lt_log_three]
      have hsq : Real.sqrt x + 2 ≤ 3 * x ^ (1 / 2 : ℝ) := by
        rw [Real.sqrt_eq_rpow]
        have : 1 ≤ x ^ (1 / 2 : ℝ) := Real.one_le_rpow hx1' (by norm_num)
        linarith
      have hL3 : (Real.log x) ^ 3 ≤ x ^ (1 / 4 : ℝ) := by
        calc (Real.log x) ^ 3 ≤ (x ^ (1 / 12 : ℝ)) ^ 3 := pow_le_pow_left₀ hLpos.le hx1 3
          _ = x ^ (1 / 4 : ℝ) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hxpos.le]; norm_num
      have hfac2 : Real.log x / Real.log 2 + 3 ≤ (1 / Real.log 2 + 3) * Real.log x := by
        have : Real.log x / Real.log 2 = (1 / Real.log 2) * Real.log x := by ring
        nlinarith
      have hnum : (Real.sqrt x + 2) * (Real.log x / Real.log 2 + 3) * Real.log x * Real.log x ≤
          3 * (1 / Real.log 2 + 3) * x ^ (1 / 2 : ℝ) * x ^ (1 / 4 : ℝ) := by
        have ha : (Real.sqrt x + 2) * (Real.log x / Real.log 2 + 3) ≤
            (3 * x ^ (1 / 2 : ℝ)) * ((1 / Real.log 2 + 3) * Real.log x) :=
          mul_le_mul hsq hfac2 (by positivity) (by positivity)
        have hb := mul_le_mul_of_nonneg_right ha (mul_nonneg hLpos.le hLpos.le)
        calc (Real.sqrt x + 2) * (Real.log x / Real.log 2 + 3) * Real.log x * Real.log x
            = (Real.sqrt x + 2) * (Real.log x / Real.log 2 + 3) * (Real.log x * Real.log x) := by ring
          _ ≤ (3 * x ^ (1 / 2 : ℝ)) * ((1 / Real.log 2 + 3) * Real.log x) *
                (Real.log x * Real.log x) := hb
          _ = 3 * (1 / Real.log 2 + 3) * x ^ (1 / 2 : ℝ) * (Real.log x) ^ 3 := by ring
          _ ≤ 3 * (1 / Real.log 2 + 3) * x ^ (1 / 2 : ℝ) * x ^ (1 / 4 : ℝ) :=
              mul_le_mul_of_nonneg_left hL3 (by positivity)
      rw [div_le_div_iff₀ (by positivity) hLpos]
      have hdiv := mul_le_mul_of_nonneg_right hnum (by positivity : 0 ≤ (1 / ((1 / 2 : ℝ) ^ k)))
      have hK_le : K3 ≤ (c_main / 8) * x ^ (1 / 4 : ℝ) := by
        have := (div_le_iff₀ hcmain_pos).mp hx2; linarith
      have hxpow : x ^ (1 / 2 : ℝ) * x ^ (1 / 4 : ℝ) * x ^ (1 / 4 : ℝ) = x := by
        rw [← Real.rpow_add hxpos, ← Real.rpow_add hxpos]; norm_num
      have hbound : ((Real.sqrt x + 2) * (Real.log x / Real.log 2 + 3) * Real.log x * Real.log x) /
            ((1 / 2 : ℝ) ^ k) ≤ (c_main / 8) * x := by
        calc _ ≤ K3 * (x ^ (1 / 2 : ℝ) * x ^ (1 / 4 : ℝ)) := by
              have hdiv' : ((Real.sqrt x + 2) * (Real.log x / Real.log 2 + 3) * Real.log x * Real.log x) /
                  ((1 / 2 : ℝ) ^ k) ≤
                  (3 * (1 / Real.log 2 + 3) * x ^ (1 / 2 : ℝ) * x ^ (1 / 4 : ℝ)) / ((1 / 2 : ℝ) ^ k) :=
                div_le_div_of_nonneg_right hnum (by positivity)
              refine hdiv'.trans (le_of_eq ?_)
              dsimp only [K3]; ring
          _ ≤ ((c_main / 8) * x ^ (1 / 4 : ℝ)) * (x ^ (1 / 2 : ℝ) * x ^ (1 / 4 : ℝ)) :=
              mul_le_mul_of_nonneg_right hK_le (by positivity)
          _ = (c_main / 8) * (x ^ (1 / 2 : ℝ) * x ^ (1 / 4 : ℝ) * x ^ (1 / 4 : ℝ)) := by ring
          _ = (c_main / 8) * x := by rw [hxpow]
      have hmul := mul_le_mul_of_nonneg_right hbound (by positivity : 0 ≤ (1 / 2 : ℝ) ^ k)
      rw [div_mul_cancel₀ _ (by positivity)] at hmul
      exact hmul
    filter_upwards [e1, e2, e3, e4, e5, e6, e7, e8] with x h1 h2 h3 h4 h5 h6 h7 h8
    exact ⟨h1.1, h1.2.1, h1.2.2, h2, h3, h4.1, h4.2, h5, h6, h7, h8⟩
  obtain ⟨x_ev, hx_ev⟩ := Filter.eventually_atTop.mp hev_all
  refine ⟨(c_main / 2) * (1 / 2 : ℝ) ^ k, by positivity, max x_ev 4096, le_max_right _ _, ?_⟩
  intro x hx lam hFam
  obtain ⟨hx4, hxII, hxI, hLm_le, htop_exp, hT0_le, hx34, hz_lt, hErrI_le, hErrII_le, hErrPP_le⟩ :=
    hx_ev (x : ℝ) (le_trans (le_max_left _ _) hx)
  set xr : ℝ := (x : ℝ)
  set L : ℝ := Real.log xr
  set z : ℝ := Real.exp (L ^ ζ')
  set U : ℝ := xr ^ (1 / 10 : ℝ)
  have hxpos : 0 < xr := by linarith
  have hx1 : 1 ≤ xr := by linarith
  have hL1 : 1 < L := by
    have := Real.log_le_log (by norm_num : (0 : ℝ) < 3) (by linarith : (3 : ℝ) ≤ xr)
    linarith [one_lt_log_three]
  have hLpos : 0 < L := by linarith
  have hlogL0 : 0 ≤ Real.log L := Real.log_nonneg hL1.le
  have hlam1_ge : L_m ≤ lam 1 := hLm_le.trans hFam.1
  have hAdm : Adm k lam := ⟨by linarith, hFam.2.2⟩
  obtain ⟨hV_lo, hV_hi⟩ := Vmass71_bounds hAdm hMert hlam1_ge
  have hVpos : 0 < Vmass71 k lam := lt_of_lt_of_le (by positivity) hV_lo
  set u : ℕ → ℝ := fun _ => xr / 2
  set v : ℕ → ℝ := fun _ => xr
  have hJ : JShift1 xr k lam u v := fun a _ => by dsimp only [u, v]; exact ⟨hx34, by linarith, le_rfl⟩
  set F := FShift1 xr k lam u v
  have hF_supp : ∀ n, F n ≠ 0 → U < (n : ℝ) ∧ 1 ≤ n ∧ n ≤ Nat.floor xr := by
    intro n hn
    obtain ⟨h1, h2⟩ := FShift1_support hxpos hJ n hn
    refine ⟨?_, h1, h2⟩
    by_contra hle
    push_neg at hle
    have hU34 : U < 4 * xr ^ (3 / 4 : ℝ) := by
      have : U ≤ xr ^ (3 / 4 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
      linarith [Real.rpow_pos_of_pos hxpos (3 / 4 : ℝ)]
    exact hn (FShift1_zero_of_small hJ (lt_of_le_of_lt hle hU34))
  -- 1. Vaughan identity
  have hU1 : 1 ≤ U := Real.one_le_rpow hx1 (by norm_num)
  have hvaugh := KcShiftP71.vaughanRough (Nat.floor xr) z U U hU1 hU1 F hF_supp
  -- 2. Type I and Type II bounds
  have hTI_bd := hTI xr hxI lam hFam u v hJ
  have hTII_bd := hTII xr hxII lam hFam u v hJ
  have hScl_le : Scl71 k lam ≤ (k : ℝ) * L ^ θ₂ / Real.log 2 + 3 := by
    unfold Scl71
    have hsum : ∑ i ∈ Finset.Icc 1 k, lam i ≤ (k : ℝ) * L ^ θ₂ := by
      calc ∑ i ∈ Finset.Icc 1 k, lam i ≤ ∑ _i ∈ Finset.Icc 1 k, L ^ θ₂ :=
            Finset.sum_le_sum fun i hi =>
              (lam_le_top hAdm i (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2).trans hFam.2.1
        _ = (k : ℝ) * L ^ θ₂ := by
            rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
    have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    linarith [div_le_div_of_nonneg_right hsum hl2.le]
  have hTI_err : CII * Scl71 k lam * xr * L ^ (3 / 2 - Cp - Ep / 2) * Real.log L ≤
      (c_main / 8) * xr / L := by
    have h1 : CII * Scl71 k lam * L ^ (3 / 2 - Cp - Ep / 2) * Real.log L ≤
        (c_main / 8) * (1 / L) := by
      calc CII * Scl71 k lam * L ^ (3 / 2 - Cp - Ep / 2) * Real.log L
          ≤ CII * ((k : ℝ) * L ^ θ₂ / Real.log 2 + 3) * L ^ (3 / 2 - Cp - Ep / 2) * Real.log L := by
            have ha := mul_le_mul_of_nonneg_left hScl_le hCII.le
            have hb := mul_le_mul_of_nonneg_right ha (Real.rpow_nonneg hLpos.le (3 / 2 - Cp - Ep / 2))
            exact mul_le_mul_of_nonneg_right hb hlogL0
        _ ≤ (c_main / 8) * (1 / L) := hErrII_le
    have h2 := mul_le_mul_of_nonneg_right h1 hxpos.le
    linarith [show CII * Scl71 k lam * L ^ (3 / 2 - Cp - Ep / 2) * Real.log L * xr =
      CII * Scl71 k lam * xr * L ^ (3 / 2 - Cp - Ep / 2) * Real.log L by ring,
      show (c_main / 8) * (1 / L) * xr = (c_main / 8) * xr / L by ring]
  have hTI_err1 : CI * xr * L ^ (-(2 : ℝ)) ≤ (c_main / 8) * xr / L := by
    have h2 := mul_le_mul_of_nonneg_right hErrI_le hxpos.le
    linarith [show CI * L ^ (-(2 : ℝ)) * xr = CI * xr * L ^ (-(2 : ℝ)) by ring,
      show (c_main / 8) * (1 / L) * xr = (c_main / 8) * xr / L by ring]
  -- 3. Main term lower bound
  have htop : Real.exp (2 * (k : ℝ) * lam k) ≤ U := by
    have h1 : 2 * (k : ℝ) * lam k ≤ (1 / 10 : ℝ) * L := by
      have : 0 ≤ 2 * (k : ℝ) := by positivity
      exact (mul_le_mul_of_nonneg_left hFam.2.1 this).trans htop_exp
    calc Real.exp (2 * (k : ℝ) * lam k) ≤ Real.exp ((1 / 10 : ℝ) * L) := Real.exp_le_exp.mpr h1
      _ = U := by rw [show U = xr ^ (1 / 10 : ℝ) from rfl, Real.rpow_def_of_pos hxpos]; congr 1; ring
  have hMain_ge : c_main * xr / L ≤
      (1 / Vmass71 k lam) * ∑ a ∈ Aset71 k lam, Sa 2 a *
        ∑ q ∈ rng xr 1, Gw 1 (fun _ => 1) (fun m => u (m / 2)) (fun m => v (m / 2)) (2 * a) q := by
    have hper_a : ∀ a ∈ Aset71 k lam,
        (C2val / 4) * xr / ((a : ℝ) * L) ≤
          Sa 2 a * ∑ q ∈ rng xr 1,
            Gw 1 (fun _ => 1) (fun m => u (m / 2)) (fun m => v (m / 2)) (2 * a) q := by
      intro a ha
      have ha1 : 1 ≤ a := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).1
      have haRpos : (0 : ℝ) < a := by exact_mod_cast ha1
      have ha_le : (a : ℝ) ≤ U := (le_exp_top hAdm (Finset.mem_filter.mp ha).2).trans htop
      set l : ℝ := (xr / 2 - 1) / (2 * (a : ℝ))
      set r : ℝ := (xr - 1) / (2 * (a : ℝ))
      have hl_ge : T₀ ≤ l := by
        rw [le_div_iff₀ (by positivity)]
        have h1 : T₀ * (2 * (a : ℝ)) ≤ 2 * T₀ * U := by nlinarith
        linarith
      have hlr : 2 * l ≤ r := by
        dsimp only [l, r]
        rw [show 2 * ((xr / 2 - 1) / (2 * (a : ℝ))) = (xr - 2) / (2 * (a : ℝ)) by ring]
        exact div_le_div_of_nonneg_right (by linarith) (by positivity)
      have hcard := hPr l r hl_ge hlr
      have hr_le_x : r ≤ xr := by
        dsimp only [r]
        rw [div_le_iff₀ (by positivity)]
        have : (1 : ℝ) ≤ a := by exact_mod_cast ha1
        nlinarith
      have hlogr_le : Real.log r ≤ L := Real.log_le_log (by linarith) hr_le_x
      have hlogr_pos : 0 < Real.log r := Real.log_pos (by linarith)
      have hsub_q : (Finset.Icc 1 ⌊r⌋₊).filter (fun q => Nat.Prime q ∧ l < (q : ℝ) ∧ (q : ℝ) ≤ r) ⊆
          (rng xr 1).filter (fun q =>
            Nat.Prime q ∧ xr / 2 ≤ ((2 * a : ℕ) : ℝ) * (q : ℝ) + ((1 : ℤ) : ℝ) ∧
              ((2 * a : ℕ) : ℝ) * (q : ℝ) + ((1 : ℤ) : ℝ) ≤ xr) := by
        intro q hq
        obtain ⟨hqI, hqp, hql, hqr⟩ := Finset.mem_filter.mp hq
        rw [Finset.mem_filter]
        refine ⟨?_, hqp, ?_, ?_⟩
        · unfold rng
          rw [Finset.mem_range, Nat.lt_succ_iff]
          apply Nat.le_floor
          have : ((1 : ℤ).natAbs : ℝ) = 1 := by norm_num
          linarith
        · have h1 := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * (a : ℝ))).mp hql
          push_cast; linarith
        · have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (a : ℝ))).mp hqr
          push_cast; linarith
      have hsum_gw : (((Finset.Icc 1 ⌊r⌋₊).filter
            (fun q => Nat.Prime q ∧ l < (q : ℝ) ∧ (q : ℝ) ≤ r)).card : ℝ) ≤
          ∑ q ∈ rng xr 1, Gw 1 (fun _ => 1) (fun m => u (m / 2)) (fun m => v (m / 2)) (2 * a) q := by
        have h1 : ∑ q ∈ rng xr 1,
              Gw 1 (fun _ => 1) (fun m => u (m / 2)) (fun m => v (m / 2)) (2 * a) q =
            (((rng xr 1).filter (fun q =>
              Nat.Prime q ∧ xr / 2 ≤ ((2 * a : ℕ) : ℝ) * (q : ℝ) + ((1 : ℤ) : ℝ) ∧
                ((2 * a : ℕ) : ℝ) * (q : ℝ) + ((1 : ℤ) : ℝ) ≤ xr)).card : ℝ) := by
          unfold Gw u v
          dsimp only
          rw [Finset.sum_boole]
        rw [h1]
        exact_mod_cast Finset.card_le_card hsub_q
      have hq_lo : xr / (8 * (a : ℝ) * L) ≤
          ∑ q ∈ rng xr 1, Gw 1 (fun _ => 1) (fun m => u (m / 2)) (fun m => v (m / 2)) (2 * a) q := by
        have hrl_eq : r - l = xr / (4 * (a : ℝ)) := by dsimp only [l, r]; ring
        calc xr / (8 * (a : ℝ) * L) = (r - l) / (2 * L) := by rw [hrl_eq]; ring
          _ ≤ (r - l) / (2 * Real.log r) :=
              div_le_div_of_nonneg_left (by rw [hrl_eq]; positivity) (by positivity)
                (by linarith)
          _ ≤ _ := hcard.trans hsum_gw
      have hSa : 2 * C2val ≤ Sa 2 a := Sa2_ge_two_C2 a
      calc (C2val / 4) * xr / ((a : ℝ) * L) = (2 * C2val) * (xr / (8 * (a : ℝ) * L)) := by ring
        _ ≤ Sa 2 a * ∑ q ∈ rng xr 1,
              Gw 1 (fun _ => 1) (fun m => u (m / 2)) (fun m => v (m / 2)) (2 * a) q :=
            mul_le_mul hSa hq_lo (by positivity) (by linarith)
    calc c_main * xr / L = (1 / Vmass71 k lam) * ((C2val / 4) * xr / L * Vmass71 k lam) := by
          dsimp only [c_main]; field_simp
      _ ≤ (1 / Vmass71 k lam) * ((C2val / 4) * xr / L * ∑ a ∈ Aset71 k lam, (1 : ℝ) / (a : ℝ)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (Vmass71_le_sum_inv_Aset71 hAdm) (by positivity))
            (by positivity)
      _ = (1 / Vmass71 k lam) * ∑ a ∈ Aset71 k lam, (C2val / 4) * xr / ((a : ℝ) * L) := by
          congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum hper_a) (by positivity)
  -- 4. Split Vaughan LHS into primes and composite prime powers
  have hLHS_ge : (5 / 8 : ℝ) * c_main * xr / L ≤
      ∑ n ∈ (Finset.Icc 1 (Nat.floor xr)).filter Nat.Prime,
        ArithmeticFunction.vonMangoldt n * Rz z n * F n := by
    have hsplit : ∑ n ∈ Finset.Icc 1 (Nat.floor xr),
          ArithmeticFunction.vonMangoldt n * Rz z n * F n =
        (∑ n ∈ (Finset.Icc 1 (Nat.floor xr)).filter Nat.Prime,
          ArithmeticFunction.vonMangoldt n * Rz z n * F n) +
        (∑ n ∈ (Finset.Icc 1 (Nat.floor xr)).filter (fun n => ¬ Nat.Prime n),
          ArithmeticFunction.vonMangoldt n * Rz z n * F n) :=
      (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    have hcomp_le : ∑ n ∈ (Finset.Icc 1 (Nat.floor xr)).filter (fun n => ¬ Nat.Prime n),
          ArithmeticFunction.vonMangoldt n * Rz z n * F n ≤ (c_main / 8) * xr / L := by
      have hfilt_eq : ∑ n ∈ (Finset.Icc 1 (Nat.floor xr)).filter (fun n => ¬ Nat.Prime n),
            ArithmeticFunction.vonMangoldt n * Rz z n * F n =
          ∑ n ∈ (Finset.Icc 1 (Nat.floor xr)).filter (fun n => ¬ Nat.Prime n ∧ IsPrimePow n),
            ArithmeticFunction.vonMangoldt n * Rz z n * F n := by
        rw [Finset.sum_filter, Finset.sum_filter]
        refine Finset.sum_congr rfl fun n _ => ?_
        by_cases hnp : ¬ Nat.Prime n
        · by_cases hpp : IsPrimePow n
          · rw [if_pos hnp, if_pos ⟨hnp, hpp⟩]
          · rw [if_pos hnp, if_neg (fun h => hpp h.2)]
            have hΛ0 : ArithmeticFunction.vonMangoldt n = 0 := by
              rw [ArithmeticFunction.vonMangoldt_apply, if_neg hpp]
            rw [hΛ0, zero_mul, zero_mul]
        · rw [if_neg hnp, if_neg (fun h => hnp h.1)]
      rw [hfilt_eq]
      have hterm_le : ∀ n ∈ (Finset.Icc 1 (Nat.floor xr)).filter
            (fun n => ¬ Nat.Prime n ∧ IsPrimePow n),
          ArithmeticFunction.vonMangoldt n * Rz z n * F n ≤ L / ((1 / 2 : ℝ) ^ k) := by
        intro n hn
        have hnI := (Finset.mem_filter.mp hn).1
        rw [Finset.mem_Icc] at hnI
        have hΛ : ArithmeticFunction.vonMangoldt n ≤ L :=
          le_trans ArithmeticFunction.vonMangoldt_le_log
            (Real.log_le_log (by exact_mod_cast hnI.1)
              (le_trans (by exact_mod_cast hnI.2) (Nat.floor_le hxpos.le)))
        have hRz_le : Rz z n ≤ 1 := by unfold Rz; split_ifs <;> norm_num
        have hRz_nn : 0 ≤ Rz z n := by unfold Rz; split_ifs <;> norm_num
        have hFn_le : F n ≤ 1 / ((1 / 2 : ℝ) ^ k) :=
          (FShift1_le_inv_V hAdm hx4 hVpos htop n).trans
            (one_div_le_one_div_of_le (by positivity) hV_lo)
        have hFn_nn : 0 ≤ F n := by
          unfold F FShift1
          exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ =>
            Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)
        calc ArithmeticFunction.vonMangoldt n * Rz z n * F n
            ≤ (L * 1) * (1 / ((1 / 2 : ℝ) ^ k)) :=
              mul_le_mul (mul_le_mul hΛ hRz_le hRz_nn hLpos.le) hFn_le hFn_nn (by positivity)
          _ = L / ((1 / 2 : ℝ) ^ k) := by ring
      have hX16 : 16 ≤ Nat.floor xr := Nat.le_floor (by norm_num; linarith [hx4])
      have hcard := composite_prime_power_card_le (Nat.floor xr) hX16
      have hsqrt_le : ((Nat.sqrt (Nat.floor xr) + 1 : ℕ) : ℝ) ≤ Real.sqrt xr + 2 := by
        have h1 : (Nat.sqrt (Nat.floor xr) : ℝ) ≤ Real.sqrt xr := by
          rw [Real.le_sqrt (Nat.cast_nonneg _) hxpos.le, sq]
          exact le_trans (by exact_mod_cast Nat.sqrt_le (Nat.floor xr)) (Nat.floor_le hxpos.le)
        push_cast; linarith
      have hlog2_le : ((Nat.log 2 (Nat.floor xr) + 2 : ℕ) : ℝ) ≤ L / Real.log 2 + 3 := by
        have h1 : (Nat.log 2 (Nat.floor xr) : ℝ) ≤ L / Real.log 2 := by
          have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
          rw [le_div_iff₀ hl2, ← Real.log_pow]
          have hpow : (2 ^ Nat.log 2 (Nat.floor xr) : ℝ) ≤ xr :=
            le_trans (by exact_mod_cast Nat.pow_log_le_self 2 (by omega : Nat.floor xr ≠ 0))
              (Nat.floor_le hxpos.le)
          exact Real.log_le_log (by positivity) hpow
        push_cast; linarith
      calc ∑ n ∈ (Finset.Icc 1 (Nat.floor xr)).filter (fun n => ¬ Nat.Prime n ∧ IsPrimePow n),
              ArithmeticFunction.vonMangoldt n * Rz z n * F n
          ≤ ∑ _n ∈ (Finset.Icc 1 (Nat.floor xr)).filter (fun n => ¬ Nat.Prime n ∧ IsPrimePow n),
              (L / ((1 / 2 : ℝ) ^ k)) := Finset.sum_le_sum hterm_le
        _ = (((Finset.Icc 1 (Nat.floor xr)).filter
              (fun n => ¬ Nat.Prime n ∧ IsPrimePow n)).card : ℝ) * (L / ((1 / 2 : ℝ) ^ k)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (((Nat.sqrt (Nat.floor xr) + 1 : ℕ) : ℝ) * ((Nat.log 2 (Nat.floor xr) + 2 : ℕ) : ℝ)) *
              (L / ((1 / 2 : ℝ) ^ k)) :=
            mul_le_mul_of_nonneg_right hcard (by positivity)
        _ ≤ ((Real.sqrt xr + 2) * (L / Real.log 2 + 3)) * (L / ((1 / 2 : ℝ) ^ k)) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul hsqrt_le hlog2_le (Nat.cast_nonneg _) (by positivity)) (by positivity)
        _ = ((Real.sqrt xr + 2) * (L / Real.log 2 + 3) * L) / ((1 / 2 : ℝ) ^ k) := by ring
        _ ≤ (c_main / 8) * xr / L := hErrPP_le
    have hTI_lo : (1 / Vmass71 k lam) * ∑ a ∈ Aset71 k lam, Sa 2 a *
          ∑ q ∈ rng xr 1, Gw 1 (fun _ => 1) (fun m => u (m / 2)) (fun m => v (m / 2)) (2 * a) q -
        CI * xr * L ^ (-(2 : ℝ)) ≤ T1 ⌊xr⌋₊ z U F - T2 ⌊xr⌋₊ z U U F := by
      have h : -(CI * xr * L ^ (-(2 : ℝ))) ≤
          T1 ⌊xr⌋₊ z U F - T2 ⌊xr⌋₊ z U U F -
            (1 / Vmass71 k lam) * ∑ a ∈ Aset71 k lam, Sa 2 a *
              ∑ q ∈ rng xr 1, Gw 1 (fun _ => 1) (fun m => u (m / 2)) (fun m => v (m / 2)) (2 * a) q :=
        (abs_le.mp hTI_bd).1
      linarith
    have hTII_lo : -(CII * Scl71 k lam * xr * L ^ (3 / 2 - Cp - Ep / 2) * Real.log L) ≤
        T3 ⌊xr⌋₊ z U U F := (abs_le.mp hTII_bd).1
    have hS_ge : (6 / 8 : ℝ) * c_main * xr / L ≤
        ∑ n ∈ Finset.Icc 1 (Nat.floor xr),
          ArithmeticFunction.vonMangoldt n * Rz z n * F n := by
      rw [hvaugh]
      have h1 : (6 / 8 : ℝ) * c_main * xr / L =
          c_main * xr / L - (c_main / 8) * xr / L - (c_main / 8) * xr / L := by ring
      linarith
    have h2 : (5 / 8 : ℝ) * c_main * xr / L =
        (6 / 8 : ℝ) * c_main * xr / L - (c_main / 8) * xr / L := by ring
    linarith [hS_ge, hsplit, hcomp_le, h2]
  -- 5. Upper bound prime sum by (L / V) * (S_lam x k lam).card
  have hPrime_le : ∑ n ∈ (Finset.Icc 1 (Nat.floor xr)).filter Nat.Prime,
        ArithmeticFunction.vonMangoldt n * Rz z n * F n ≤
      (L / Vmass71 k lam) * ((S_lam x k lam).card : ℝ) := by
    have h1 : ∀ n ∈ (Finset.Icc 1 (Nat.floor xr)).filter Nat.Prime,
        ArithmeticFunction.vonMangoldt n * Rz z n * F n ≤
          if n ∈ S_lam x k lam then L / Vmass71 k lam else 0 := by
      intro n hn
      obtain ⟨hnI, hnp⟩ := Finset.mem_filter.mp hn
      rw [Finset.mem_Icc] at hnI
      have hnx : n ≤ x := by
        have : (n : ℝ) ≤ (x : ℝ) := le_trans (by exact_mod_cast hnI.2) (Nat.floor_le hxpos.le)
        exact_mod_cast this
      by_cases hFn : F n = 0
      · rw [hFn, mul_zero]; split_ifs <;> positivity
      · have hmemS : n ∈ S_lam x k lam := by
          unfold F FShift1 at hFn
          obtain ⟨a, ha, hsum⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul hFn)
          obtain ⟨q, _, hq⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum
          have hc : Nat.Prime q ∧ (2 * a : ℤ) * (q : ℤ) = (n : ℤ) - 1 ∧
              xr / 2 ≤ (n : ℝ) ∧ (n : ℝ) ≤ xr := by
            by_contra h; exact hq (if_neg h)
          unfold S_lam
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr (by omega), hnp, hc.2.2.1, hc.2.2.2, a, ha, q, hc.1, hc.2.1⟩
        rw [if_pos hmemS]
        have hΛ : ArithmeticFunction.vonMangoldt n ≤ L :=
          le_trans ArithmeticFunction.vonMangoldt_le_log
            (Real.log_le_log (by exact_mod_cast hnp.pos) (by dsimp only [xr]; exact_mod_cast hnx))
        have hRz_le : Rz z n ≤ 1 := by unfold Rz; split_ifs <;> norm_num
        have hRz_nn : 0 ≤ Rz z n := by unfold Rz; split_ifs <;> norm_num
        have hFn_le := FShift1_le_inv_V hAdm hx4 hVpos htop n
        have hFn_nn : 0 ≤ F n := by
          unfold F FShift1
          exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ =>
            Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)
        calc ArithmeticFunction.vonMangoldt n * Rz z n * F n
            ≤ (L * 1) * (1 / Vmass71 k lam) :=
              mul_le_mul (mul_le_mul hΛ hRz_le hRz_nn hLpos.le) hFn_le hFn_nn (by positivity)
          _ = L / Vmass71 k lam := by ring
    calc ∑ n ∈ (Finset.Icc 1 (Nat.floor xr)).filter Nat.Prime,
            ArithmeticFunction.vonMangoldt n * Rz z n * F n
        ≤ ∑ n ∈ (Finset.Icc 1 (Nat.floor xr)).filter Nat.Prime,
            (if n ∈ S_lam x k lam then L / Vmass71 k lam else 0) := Finset.sum_le_sum h1
      _ = ∑ n ∈ ((Finset.Icc 1 (Nat.floor xr)).filter Nat.Prime).filter (fun n => n ∈ S_lam x k lam),
            (L / Vmass71 k lam) := by rw [← Finset.sum_filter]
      _ ≤ ∑ _n ∈ S_lam x k lam, (L / Vmass71 k lam) :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (fun n hn => (Finset.mem_filter.mp hn).2) (fun _ _ _ => by positivity)
      _ = (L / Vmass71 k lam) * ((S_lam x k lam).card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hcomb : (5 / 8 : ℝ) * c_main * xr / L ≤ (L / Vmass71 k lam) * ((S_lam x k lam).card : ℝ) :=
    hLHS_ge.trans hPrime_le
  have hmulV := mul_le_mul_of_nonneg_left hcomb (by positivity : 0 ≤ Vmass71 k lam / L)
  have hLhs_eq : (Vmass71 k lam / L) * ((5 / 8 : ℝ) * c_main * xr / L) =
      (5 / 8 : ℝ) * c_main * Vmass71 k lam * xr / L ^ 2 := by ring
  have hRhs_eq : (Vmass71 k lam / L) * ((L / Vmass71 k lam) * ((S_lam x k lam).card : ℝ)) =
      ((S_lam x k lam).card : ℝ) := by field_simp [hLpos.ne', hVpos.ne']
  rw [hLhs_eq, hRhs_eq] at hmulV
  have hV_step : (c_main / 2) * (1 / 2 : ℝ) ^ k * xr / L ^ 2 ≤
      (5 / 8 : ℝ) * c_main * Vmass71 k lam * xr / L ^ 2 := by
    apply div_le_div_of_nonneg_right _ (sq_nonneg L)
    have h1 : (c_main / 2) * (1 / 2 : ℝ) ^ k ≤ (5 / 8 : ℝ) * c_main * Vmass71 k lam := by
      have := mul_le_mul_of_nonneg_left hV_lo (by positivity : 0 ≤ (5 / 8 : ℝ) * c_main)
      nlinarith [show (0 : ℝ) < (1 / 2 : ℝ) ^ k by positivity]
    exact mul_le_mul_of_nonneg_right h1 hxpos.le
  exact hV_step.trans hmulV

end KcOmegaShift1

/-! ## Section 6: Final theorem by summing over disjoint dyadic shells -/

set_option maxHeartbeats 1600000 in
theorem Conjectures.Goldbach.KcOmegaShift1LowerJ9 : (by
  classical
  exact
    let C₂ : ℝ := ∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1/((p:ℝ)-1)^2 else 1
    ∀ j : ℕ, 9 ≤ j → ∃ c : ℝ, 0 < c ∧ ∃ x₀ : ℕ, ∀ x : ℕ, x₀ ≤ x →
      c * (x:ℝ) * (Real.log (Real.log (x:ℝ)))^(j-2) / (Real.log (x:ℝ))^2 ≤
        (((Finset.range (x+1)).filter (fun p => Nat.Prime p ∧ Squarefree (p-1) ∧ (p-1).primeFactors.card = j)).card : ℝ)) := by
  classical
  dsimp only
  intro j hj9
  set k : ℕ := j - 2 with hkdef
  have hk7 : 7 ≤ k := by omega
  have hk1 : 1 ≤ k := by omega
  have hj_eq : k + 2 = j := by omega
  set θ₂ : ℝ := 1 / 1000
  set ζ : ℝ := 999 / 1000
  set ι : ℝ := 996 / 1000
  set ϱ : ℝ := 998 / 1000
  set Cp : ℝ := 1 / 1000
  set Ep : ℝ := 544 / 100
  set B₀ : ℝ := KcShiftSharp.B071S θ₂ ζ ι ϱ Cp Ep k
  obtain ⟨c₅, hc₅, x₁, hx₁4, hSingle⟩ := KcOmegaShift1.single_lam_card_lower k hk7
  have hB₀2 : 2 ≤ B₀ := by
    have hF_pos : (0 : ℝ) < Ep + 4 * Cp - 2 * ζ := by norm_num [Ep, Cp, ζ]
    have hk7r : (7 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk7
    have h2F : 2 * (Ep + 4 * Cp - 2 * ζ) < ι * (k : ℝ) := by
      calc 2 * (Ep + 4 * Cp - 2 * ζ) = 6892 / 1000 := by norm_num [Ep, Cp, ζ]
        _ < 6972 / 1000 := by norm_num
        _ ≤ ι * (k : ℝ) := by dsimp only [ι]; nlinarith
    have hFϱ : (Ep + 4 * Cp - 2 * ζ) + ϱ < ι * (k : ℝ) := by
      calc (Ep + 4 * Cp - 2 * ζ) + ϱ = 4444 / 1000 := by norm_num [Ep, Cp, ζ, ϱ]
        _ < 6972 / 1000 := by norm_num
        _ ≤ ι * (k : ℝ) := by dsimp only [ι]; nlinarith
    have hP : KcShiftSharp.ParamHypS θ₂ ζ ι ϱ (1 / 11) Cp Ep ζ k :=
      ⟨by norm_num [θ₂], by norm_num [θ₂], by norm_num [θ₂, ζ], by norm_num [ζ],
        by norm_num [ζ], by norm_num [ι], by norm_num [θ₂, ι, ϱ], by norm_num [ϱ, θ₂],
        by norm_num, by norm_num, by norm_num [Cp], by norm_num [Ep], Or.inr rfl,
        by unfold KcShiftTII.Fpar; linarith, hk1,
        by unfold KcShiftTII.Fpar; linarith, by unfold KcShiftTII.Fpar; linarith⟩
    exact (KcShiftSharp.paramHypS_facts hP).2.2.2.2.2.2.2.2.2.2
  have hl2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set α : ℝ := θ₂ / (4 * (k : ℝ) * Real.log 2)
  have hαpos : 0 < α := by positivity
  -- Threshold x₀ where n_max - n_min is large enough for M - 3 ≥ α * log L
  have hev : ∀ᶠ x : ℝ in Filter.atTop,
      x₁ ≤ x ∧ 4096 ≤ x ∧
      10 ≤ Real.log (Real.log x) ∧
      2 * (k : ℝ) * (Real.log x) ^ θ₂ ≤ (1 / 10 : ℝ) * Real.log x ∧
      (Real.log (B₀ * Real.log (Real.log x)) / Real.log 2 + 2) +
        (k : ℝ) * (α * Real.log (Real.log x) + 5) ≤
          Real.log ((Real.log x) ^ θ₂) / Real.log 2 - 2 := by
    have hL_top : Filter.Tendsto Real.log Filter.atTop Filter.atTop := Real.tendsto_log_atTop
    have hLL_top : Filter.Tendsto (fun x : ℝ => Real.log (Real.log x)) Filter.atTop Filter.atTop :=
      hL_top.comp hL_top
    have e1 : ∀ᶠ x : ℝ in Filter.atTop, x₁ ≤ x ∧ 4096 ≤ x ∧ 10 ≤ Real.log (Real.log x) :=
      (Filter.eventually_ge_atTop x₁).and
        ((Filter.eventually_ge_atTop (4096 : ℝ)).and (hLL_top.eventually_ge_atTop 10))
    have e2 : ∀ᶠ x : ℝ in Filter.atTop,
        2 * (k : ℝ) * (Real.log x) ^ θ₂ ≤ (1 / 10 : ℝ) * Real.log x := by
      have h : ∀ᶠ L : ℝ in Filter.atTop, 20 * (k : ℝ) ≤ L ^ (1 - θ₂) :=
        (tendsto_rpow_atTop (show (0 : ℝ) < 1 - θ₂ by norm_num [θ₂])).eventually_ge_atTop _
      filter_upwards [hL_top.eventually h, hL_top.eventually (Filter.eventually_ge_atTop 2)] with x hx hL2
      have hm := mul_le_mul_of_nonneg_right hx (Real.rpow_nonneg (by linarith) θ₂)
      rw [← Real.rpow_add (by linarith), show 1 - θ₂ + θ₂ = 1 by ring, Real.rpow_one] at hm
      linarith
    have e3 : ∀ᶠ y : ℝ in Filter.atTop,
        Real.log (B₀ * y) / Real.log 2 + 2 + (k : ℝ) * (α * y + 5) ≤
          (θ₂ * y) / Real.log 2 - 2 := by
      have hsub_log : ∀ᶠ y : ℝ in Filter.atTop,
          Real.log y ≤ (θ₂ / 4) * y := by
        have h := (isLittleO_log_rpow_atTop one_pos).bound
          (show (0 : ℝ) < θ₂ / 4 by norm_num [θ₂])
        filter_upwards [h, Filter.eventually_ge_atTop (2 : ℝ)] with y hy hy2
        rw [Real.norm_of_nonneg (Real.log_nonneg (by linarith)),
          Real.rpow_one, Real.norm_of_nonneg (by linarith)] at hy
        exact hy
      have hconst : ∀ᶠ y : ℝ in Filter.atTop,
          Real.log B₀ / Real.log 2 + 4 + 5 * (k : ℝ) ≤ (θ₂ / (2 * Real.log 2)) * y := by
        filter_upwards [Filter.eventually_ge_atTop
          ((Real.log B₀ / Real.log 2 + 4 + 5 * (k : ℝ)) / (θ₂ / (2 * Real.log 2)))] with y hy
        have hpos : 0 < θ₂ / (2 * Real.log 2) := by positivity
        have h1 := (div_le_iff₀ hpos).mp hy
        linarith
      filter_upwards [hsub_log, hconst, Filter.eventually_ge_atTop (2 : ℝ)] with y hy1 hy2 hypos
      rw [Real.log_mul (by linarith) (by linarith), add_div]
      have hkα : (k : ℝ) * (α * y) = (θ₂ / (4 * Real.log 2)) * y := by
        dsimp only [α]; field_simp [hl2pos.ne']
      have hlog_div : Real.log y / Real.log 2 ≤ (θ₂ / (4 * Real.log 2)) * y := by
        calc Real.log y / Real.log 2 ≤ ((θ₂ / 4) * y) / Real.log 2 :=
              div_le_div_of_nonneg_right hy1 hl2pos.le
          _ = (θ₂ / (4 * Real.log 2)) * y := by ring
      have hsum_rhs : (θ₂ / (4 * Real.log 2)) * y + (θ₂ / (2 * Real.log 2)) * y +
          (θ₂ / (4 * Real.log 2)) * y = (θ₂ * y) / Real.log 2 := by ring
      linarith
    filter_upwards [e1, e2, hLL_top.eventually e3] with x h1 h2 h3
    have hLpos : 0 < Real.log x := Real.log_pos (by linarith [h1.2.1])
    rw [Real.log_rpow hLpos]
    exact ⟨h1.1, h1.2.1, h1.2.2, h2, h3⟩
  obtain ⟨x_ev, hx_ev⟩ := Filter.eventually_atTop.mp hev
  refine ⟨c₅ * α ^ k, by positivity, Nat.ceil (max x_ev 4096), fun x hx => ?_⟩
  set xr : ℝ := (x : ℝ)
  have hxr_ge : max x_ev 4096 ≤ xr := le_trans (Nat.le_ceil _) (by dsimp only [xr]; exact_mod_cast hx)
  obtain ⟨hxx₁, hx4, hy10, htop_exp, hgap_ineq⟩ := hx_ev xr (le_trans (le_max_left _ _) hxr_ge)
  have hxpos : 0 < xr := by linarith
  have hx1 : 1 ≤ xr := by linarith
  set L : ℝ := Real.log xr
  have hLpos : 0 < L := Real.log_pos (by linarith)
  have hL1 : 1 < L := by
    have := Real.log_le_log (by norm_num : (0 : ℝ) < 3) (by linarith : (3 : ℝ) ≤ xr)
    linarith [KcShiftP71.TypeI.one_lt_log_three]
  set y : ℝ := Real.log L
  have hypos : 0 < y := by linarith
  -- Dyadic shell index bounds
  set n_min : ℕ := Nat.ceil (Real.log (B₀ * y) / Real.log 2) + 1
  set n_max : ℕ := Nat.floor (Real.log (L ^ θ₂) / Real.log 2) - 1
  have hBy_gt1 : 1 < B₀ * y := by nlinarith
  have hnmin_le : (n_min : ℝ) ≤ Real.log (B₀ * y) / Real.log 2 + 2 := by
    dsimp only [n_min]
    have hnn : 0 ≤ Real.log (B₀ * y) / Real.log 2 :=
      div_nonneg (Real.log_nonneg hBy_gt1.le) hl2pos.le
    have hlt := Nat.ceil_lt_add_one hnn
    push_cast; linarith
  have hnmin_ge : Real.log (B₀ * y) / Real.log 2 ≤ (n_min : ℝ) := by
    dsimp only [n_min]; push_cast; linarith [Nat.le_ceil (Real.log (B₀ * y) / Real.log 2)]
  have htop_real_ge : 2 ≤ Real.log (L ^ θ₂) / Real.log 2 := by
    have h1 : 0 ≤ Real.log (B₀ * y) / Real.log 2 :=
      div_nonneg (Real.log_nonneg hBy_gt1.le) hl2pos.le
    have h2 : 0 ≤ (k : ℝ) * (α * y + 5) := by positivity
    linarith
  have hnmax_pos : 1 ≤ Nat.floor (Real.log (L ^ θ₂) / Real.log 2) :=
    Nat.le_floor (by linarith)
  have hnmax_ge : Real.log (L ^ θ₂) / Real.log 2 - 2 ≤ (n_max : ℝ) := by
    dsimp only [n_max]
    rw [Nat.cast_sub hnmax_pos, Nat.cast_one]
    linarith [Nat.sub_one_lt_floor (Real.log (L ^ θ₂) / Real.log 2)]
  have hnmax_le : (n_max : ℝ) ≤ Real.log (L ^ θ₂) / Real.log 2 := by
    dsimp only [n_max]
    have h1 : (n_max : ℝ) ≤ (Nat.floor (Real.log (L ^ θ₂) / Real.log 2) : ℝ) := by
      exact_mod_cast Nat.sub_le _ 1
    exact h1.trans (Nat.floor_le (by linarith))
  have hdiff_ge : (k : ℝ) * (α * y + 5) ≤ (n_max : ℝ) - (n_min : ℝ) := by linarith
  have hnmin_le_nmax : n_min ≤ n_max := by
    have : (n_min : ℝ) ≤ (n_max : ℝ) := by linarith [show 0 ≤ (k : ℝ) * (α * y + 5) by positivity]
    exact_mod_cast this
  set M : ℕ := (n_max - n_min) / k
  have hM_ge_real : α * y + 4 ≤ (M : ℝ) := by
    have hmod : n_max - n_min < k * (M + 1) := by
      have hdm : k * M + Nat.mod (n_max - n_min) k = n_max - n_min := Nat.div_add_mod (n_max - n_min) k
      have hlt : Nat.mod (n_max - n_min) k < k := Nat.mod_lt (n_max - n_min) (by omega : 0 < k)
      rw [mul_add, mul_one]
      omega
    have hmodR : ((n_max - n_min : ℕ) : ℝ) < (k : ℝ) * ((M : ℝ) + 1) := by exact_mod_cast hmod
    rw [Nat.cast_sub hnmin_le_nmax] at hmodR
    have hkRpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
    nlinarith
  have hM4 : 4 ≤ M := by
    have : (4 : ℝ) ≤ (M : ℝ) := by linarith [show 0 ≤ α * y by positivity]
    exact_mod_cast this
  have hMsub3_ge : α * y ≤ ((M - 3 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : 3 ≤ M)]; push_cast; linarith
  -- Construct the (M - 3)^k admissible families lamOf τ
  let nIdx : (Fin k → Fin (M - 3)) → ℕ → ℕ := fun τ i =>
    if h : 1 ≤ i ∧ i ≤ k then n_min + (i - 1) * M + (τ ⟨i - 1, by omega⟩ : ℕ) else 0
  let lamOf : (Fin k → Fin (M - 3)) → ℕ → ℝ := fun τ i => (2 : ℝ) ^ (nIdx τ i)
  have hnIdx_lo : ∀ τ, n_min ≤ nIdx τ 1 := by
    intro τ
    dsimp only [nIdx]
    rw [dif_pos (show 1 ≤ 1 ∧ 1 ≤ k by omega)]
    omega
  have hnIdx_hi : ∀ τ, nIdx τ k ≤ n_max := by
    intro τ
    dsimp only [nIdx]
    rw [dif_pos (show 1 ≤ k ∧ k ≤ k by omega)]
    have hτ : (τ ⟨k - 1, by omega⟩ : ℕ) < M - 3 := (τ ⟨k - 1, by omega⟩).isLt
    have hkM : k * M ≤ n_max - n_min := Nat.mul_div_le (n_max - n_min) k
    have hmul : (k - 1) * M + M = k * M := by
      have hk' : (k - 1) + 1 = k := by omega
      calc (k - 1) * M + M = ((k - 1) + 1) * M := by ring
        _ = k * M := by rw [hk']
    omega
  have hnIdx_step : ∀ τ i, 1 ≤ i → i < k → nIdx τ i + 3 ≤ nIdx τ (i + 1) := by
    intro τ i hi hik
    dsimp only [nIdx]
    rw [dif_pos (show 1 ≤ i ∧ i ≤ k by omega), dif_pos (show 1 ≤ i + 1 ∧ i + 1 ≤ k by omega)]
    have hτ1 : (τ ⟨i - 1, by omega⟩ : ℕ) < M - 3 := (τ ⟨i - 1, by omega⟩).isLt
    have heq : (i + 1 - 1) * M = (i - 1) * M + M := by
      have hi' : i + 1 - 1 = (i - 1) + 1 := by omega
      rw [hi']; ring
    omega
  have hFamOf : ∀ τ : Fin k → Fin (M - 3), KcShiftP71.Fam71 xr k (lamOf τ) B₀ θ₂ := by
    intro τ
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [lamOf]
      have h1 : Real.log (B₀ * y) ≤ (nIdx τ 1 : ℝ) * Real.log 2 := by
        have h' : Real.log (B₀ * y) / Real.log 2 ≤ (nIdx τ 1 : ℝ) :=
          hnmin_ge.trans (by exact_mod_cast hnIdx_lo τ)
        exact (div_le_iff₀ hl2pos).mp h'
      calc B₀ * y = Real.exp (Real.log (B₀ * y)) := (Real.exp_log (by positivity)).symm
        _ ≤ Real.exp ((nIdx τ 1 : ℝ) * Real.log 2) := Real.exp_le_exp.mpr h1
        _ = (2 : ℝ) ^ (nIdx τ 1) := by
            rw [← Real.log_pow, Real.exp_log (by positivity)]
    · dsimp only [lamOf]
      have h1 : (nIdx τ k : ℝ) * Real.log 2 ≤ Real.log (L ^ θ₂) := by
        have h' : (nIdx τ k : ℝ) ≤ Real.log (L ^ θ₂) / Real.log 2 :=
          (show (nIdx τ k : ℝ) ≤ (n_max : ℝ) by exact_mod_cast hnIdx_hi τ).trans hnmax_le
        exact (le_div_iff₀ hl2pos).mp h'
      calc (2 : ℝ) ^ (nIdx τ k) = Real.exp ((nIdx τ k : ℝ) * Real.log 2) := by
            rw [← Real.log_pow, Real.exp_log (by positivity)]
        _ ≤ Real.exp (Real.log (L ^ θ₂)) := Real.exp_le_exp.mpr h1
        _ = L ^ θ₂ := Real.exp_log (Real.rpow_pos_of_pos hLpos _)
    · intro i hi hik
      dsimp only [lamOf]
      have hs := hnIdx_step τ i hi hik
      calc 7 * (2 : ℝ) ^ (nIdx τ i) ≤ 8 * (2 : ℝ) ^ (nIdx τ i) := by
            have : (0 : ℝ) ≤ (2 : ℝ) ^ (nIdx τ i) := by positivity
            linarith
        _ = (2 : ℝ) ^ (nIdx τ i + 3) := by rw [pow_add]; ring
        _ ≤ (2 : ℝ) ^ (nIdx τ (i + 1)) := pow_le_pow_right₀ (by norm_num) hs
  have hAdmOf : ∀ τ : Fin k → Fin (M - 3), KcShiftP71.TypeI.Adm k (lamOf τ) := fun τ =>
    ⟨by have := (hFamOf τ).1; nlinarith, (hFamOf τ).2.2⟩
  have htopOf : ∀ τ : Fin k → Fin (M - 3),
      Real.exp (2 * (k : ℝ) * lamOf τ k) ≤ xr ^ (1 / 10 : ℝ) := by
    intro τ
    have h1 : 2 * (k : ℝ) * lamOf τ k ≤ (1 / 10 : ℝ) * L :=
      (mul_le_mul_of_nonneg_left (hFamOf τ).2.1 (by positivity)).trans htop_exp
    calc Real.exp (2 * (k : ℝ) * lamOf τ k) ≤ Real.exp ((1 / 10 : ℝ) * L) := Real.exp_le_exp.mpr h1
      _ = xr ^ (1 / 10 : ℝ) := by rw [Real.rpow_def_of_pos hxpos]; congr 1; ring
  -- Helper: q > xr^(1/4) > max 2 a for any (a, q) representing p - 1 = 2 a q with p ≥ xr/2
  have hq_large : ∀ τ (a q p : ℕ), a ∈ KcShiftP71.Aset71 k (lamOf τ) → Nat.Prime q →
      (2 * a : ℤ) * (q : ℤ) = (p : ℤ) - 1 → xr / 2 ≤ (p : ℝ) →
      xr ^ (1 / 4 : ℝ) < (q : ℝ) ∧ 2 < q ∧ a < q := by
    intro τ a q p ha hq hpq hp2
    have ha_le : (a : ℝ) ≤ xr ^ (1 / 10 : ℝ) :=
      (KcShiftP71.TypeI.le_exp_top (hAdmOf τ) (Finset.mem_filter.mp ha).2).trans (htopOf τ)
    have h4 : (8 : ℝ) ≤ xr ^ (1 / 4 : ℝ) := by
      calc (8 : ℝ) = (4096 : ℝ) ^ (1 / 4 : ℝ) := by
            rw [show (4096 : ℝ) = (8 : ℝ) ^ (4 : ℕ) by norm_num, ← Real.rpow_natCast,
              ← Real.rpow_mul (by norm_num)]; norm_num
        _ ≤ xr ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by positivity) hx4 (by norm_num)
    have hq_gt : xr ^ (1 / 4 : ℝ) < (q : ℝ) := by
      have h1R : (2 * (a : ℝ)) * (q : ℝ) = (p : ℝ) - 1 := by exact_mod_cast hpq
      have hprod : 2 * xr ^ (1 / 10 : ℝ) * xr ^ (1 / 4 : ℝ) < xr / 2 - 1 := by
        have h1' : xr ^ (1 / 10 : ℝ) * xr ^ (1 / 4 : ℝ) = xr ^ (7 / 20 : ℝ) := by
          rw [← Real.rpow_add hxpos]; norm_num
        have h2' : xr ^ (7 / 20 : ℝ) * xr ^ (1 / 4 : ℝ) ≤ xr ^ (3 / 5 : ℝ) := by
          rw [← Real.rpow_add hxpos]; exact Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
        have h3' : xr ^ (3 / 5 : ℝ) * xr ^ (1 / 4 : ℝ) ≤ xr := by
          rw [← Real.rpow_add hxpos]; conv_rhs => rw [← Real.rpow_one xr]
          exact Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
        have hm1 : 8 * xr ^ (7 / 20 : ℝ) ≤ xr ^ (3 / 5 : ℝ) :=
          (mul_le_mul_of_nonneg_right h4 (by positivity)).trans (by linarith)
        have hm2 : 8 * xr ^ (3 / 5 : ℝ) ≤ xr :=
          (mul_le_mul_of_nonneg_right h4 (by positivity)).trans (by linarith)
        rw [mul_assoc, h1']
        linarith [Real.rpow_pos_of_pos hxpos (7 / 20 : ℝ)]
      have hle_lhs : 2 * (a : ℝ) * xr ^ (1 / 4 : ℝ) ≤ 2 * xr ^ (1 / 10 : ℝ) * xr ^ (1 / 4 : ℝ) := by
        have : 0 ≤ xr ^ (1 / 4 : ℝ) := by positivity
        nlinarith
      nlinarith
    have hpow : xr ^ (1 / 10 : ℝ) ≤ xr ^ (1 / 4 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
    refine ⟨hq_gt, by exact_mod_cast (show (2 : ℝ) < (q : ℝ) by linarith),
      by exact_mod_cast (show (a : ℝ) < (q : ℝ) by linarith)⟩
  -- Each S_lam x k (lamOf τ) sits inside the target set
  set target : Finset ℕ := (Finset.range (x + 1)).filter
    (fun p => Nat.Prime p ∧ Squarefree (p - 1) ∧ (p - 1).primeFactors.card = j)
  have hsub_target : ∀ τ : Fin k → Fin (M - 3), KcOmegaShift1.S_lam x k (lamOf τ) ⊆ target := by
    intro τ p hp
    unfold KcOmegaShift1.S_lam at hp
    obtain ⟨hprng, hpp, hp2, _, a, ha, q, hqp, hpq⟩ := Finset.mem_filter.mp hp
    obtain ⟨_, h2q, haq⟩ := hq_large τ a q p ha hqp hpq hp2
    have haIn : KcShiftP71.InA71 k (lamOf τ) a := (Finset.mem_filter.mp ha).2
    have ha_pos : 1 ≤ a := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).1
    have hp1_eq : p - 1 = 2 * a * q := by
      have hp1 : 1 ≤ p := hpp.one_le
      have : ((p - 1 : ℕ) : ℤ) = ((2 * a * q : ℕ) : ℤ) := by
        rw [Nat.cast_sub hp1]; push_cast; linarith
      exact_mod_cast this
    have h2_not_dvd_a : ¬ (2 ∣ a) := by
      intro hd
      have hmem : 2 ∈ a.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, hd, by omega⟩
      rw [KcShiftP71.TypeI.primeFactors_eq_image (hAdmOf τ) haIn] at hmem
      obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hmem
      have hm := KcShiftP71.TypeI.pr_mem_markSet haIn i
      rw [hi] at hm
      have hgt := (Finset.mem_filter.mp hm).2.2.1
      have hlam_ge : 2 ≤ lamOf τ ((i : ℕ) + 1) := by
        have h1 : 2 ≤ lamOf τ 1 := by have := (hFamOf τ).1; nlinarith
        rcases eq_or_lt_of_le (show 1 ≤ (i : ℕ) + 1 by omega) with h0 | h0
        · rw [← h0]; exact h1
        · have := KcShiftP71.TypeI.lam_mono (hAdmOf τ) 1 ((i : ℕ) + 1) le_rfl h0 i.isLt
          linarith
      have hexp2 : (2 : ℝ) < Real.exp (lamOf τ ((i : ℕ) + 1)) := by
        have := Real.add_one_le_exp (lamOf τ ((i : ℕ) + 1)); linarith
      norm_num at hgt; linarith
    have hcop_2a : Nat.Coprime 2 a := (Nat.prime_two.coprime_iff_not_dvd).mpr h2_not_dvd_a
    have hcop_q_2a : Nat.Coprime (2 * a) q := by
      rw [Nat.coprime_comm]
      apply hqp.coprime_iff_not_dvd.mpr
      intro hd
      rcases hqp.dvd_mul.mp hd with h2 | ha'
      · exact absurd (Nat.le_of_dvd (by norm_num) h2) (by omega)
      · exact absurd (Nat.le_of_dvd (by omega) ha') (by omega)
    have hsq2a : Squarefree (2 * a) :=
      Nat.squarefree_mul_iff.mpr ⟨hcop_2a, Nat.prime_two.squarefree, haIn.1⟩
    have hsq_p1 : Squarefree (p - 1) := by
      rw [hp1_eq]
      exact Nat.squarefree_mul_iff.mpr ⟨hcop_q_2a, hsq2a, hqp.squarefree⟩
    have hcard_p1 : (p - 1).primeFactors.card = j := by
      rw [hp1_eq, Nat.primeFactors_mul (by omega) hqp.ne_zero,
        Nat.primeFactors_mul (by norm_num) (by omega),
        Nat.Prime.primeFactors Nat.prime_two, Nat.Prime.primeFactors hqp]
      have hd1 : Disjoint ({2} : Finset ℕ) a.primeFactors := by
        rw [Finset.disjoint_singleton_left]
        intro h2m; exact h2_not_dvd_a (Nat.dvd_of_mem_primeFactors h2m)
      have hd2 : Disjoint ({2} ∪ a.primeFactors) ({q} : Finset ℕ) := by
        rw [Finset.disjoint_singleton_right, Finset.mem_union, Finset.mem_singleton]
        rintro (h | h)
        · omega
        · have := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors h); omega
      rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
        Finset.card_singleton, Finset.card_singleton, haIn.2.1]
      omega
    exact Finset.mem_filter.mpr ⟨hprng, hpp, hsq_p1, hcard_p1⟩
  -- Pairwise disjointness across τ
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin k → Fin (M - 3))))
      (fun τ => KcOmegaShift1.S_lam x k (lamOf τ)) := by
    intro τ₁ _ τ₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro p hp₁ hp₂
    apply hne
    unfold KcOmegaShift1.S_lam at hp₁ hp₂
    obtain ⟨_, _, hp2, _, a₁, ha₁, q₁, hq₁, hpq₁⟩ := Finset.mem_filter.mp hp₁
    obtain ⟨_, _, _, _, a₂, ha₂, q₂, hq₂, hpq₂⟩ := Finset.mem_filter.mp hp₂
    obtain ⟨hq₁_gt, h2q₁, _⟩ := hq_large τ₁ a₁ q₁ p ha₁ hq₁ hpq₁ hp2
    have ha₂_le : (a₂ : ℝ) ≤ xr ^ (1 / 10 : ℝ) :=
      (KcShiftP71.TypeI.le_exp_top (hAdmOf τ₂) (Finset.mem_filter.mp ha₂).2).trans (htopOf τ₂)
    have ha₂_lt_q₁ : a₂ < q₁ := by
      have hpow : xr ^ (1 / 10 : ℝ) ≤ xr ^ (1 / 4 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
      exact_mod_cast (show (a₂ : ℝ) < (q₁ : ℝ) by linarith)
    have heqN : 2 * a₁ * q₁ = 2 * a₂ * q₂ := by
      have : ((2 * a₁ * q₁ : ℕ) : ℤ) = ((2 * a₂ * q₂ : ℕ) : ℤ) := by push_cast; linarith
      exact_mod_cast this
    have hq₁_dvd_q₂ : q₁ ∣ q₂ := by
      have hdvd : q₁ ∣ 2 * a₂ * q₂ := ⟨2 * a₁, by linarith⟩
      rcases hq₁.dvd_mul.mp hdvd with h2a | hq2d
      · exfalso
        rcases hq₁.dvd_mul.mp h2a with h2d | ha2d
        · exact absurd (Nat.le_of_dvd (by norm_num) h2d) (by omega)
        · have ha₂_pos : 0 < a₂ := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha₂).1).1
          exact absurd (Nat.le_of_dvd ha₂_pos ha2d) (by omega)
      · exact hq2d
    have hq_eq : q₁ = q₂ := (Nat.prime_dvd_prime_iff_eq hq₁ hq₂).mp hq₁_dvd_q₂
    have ha_eq : a₁ = a₂ := by
      have hpos : 0 < 2 * q₁ := by have := hq₁.pos; omega
      have : (2 * q₁) * a₁ = (2 * q₁) * a₂ := by rw [← hq_eq] at heqN; linarith
      exact mul_left_cancel₀ hpos.ne' this
    -- Equal primeFactors implies equal shell indices for every i
    funext i
    have ha₁In : KcShiftP71.InA71 k (lamOf τ₁) a₁ := (Finset.mem_filter.mp ha₁).2
    have ha₂In : KcShiftP71.InA71 k (lamOf τ₂) a₂ := (Finset.mem_filter.mp ha₂).2
    set ℓ : ℕ := KcShiftP71.TypeI.pr71 k (lamOf τ₁) a₁ i
    have hℓ_m1 := KcShiftP71.TypeI.pr_mem_markSet ha₁In i
    have hℓ_pf1 : ℓ ∈ a₁.primeFactors := by
      rw [KcShiftP71.TypeI.primeFactors_eq_image (hAdmOf τ₁) ha₁In]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
    have hℓ_pf2 : ℓ ∈ a₂.primeFactors := ha_eq ▸ hℓ_pf1
    rw [KcShiftP71.TypeI.primeFactors_eq_image (hAdmOf τ₂) ha₂In] at hℓ_pf2
    obtain ⟨i', -, hi'⟩ := Finset.mem_image.mp hℓ_pf2
    have hℓ_m2 := KcShiftP71.TypeI.pr_mem_markSet ha₂In i'
    rw [hi'] at hℓ_m2
    have hb1 := (Finset.mem_filter.mp hℓ_m1).2.2
    have hb2 := (Finset.mem_filter.mp hℓ_m2).2.2
    set n₁ : ℕ := nIdx τ₁ ((i : ℕ) + 1)
    set n₂ : ℕ := nIdx τ₂ ((i' : ℕ) + 1)
    have h2_eq : ∀ n : ℕ, 2 * (2 : ℝ) ^ n = (2 : ℝ) ^ (n + 1) := fun n => by rw [pow_succ]; ring
    have hn_eq : n₁ = n₂ := by
      by_contra hne'
      rcases lt_or_gt_of_ne hne' with hlt | hlt
      · have hle : (2 : ℝ) ^ (n₁ + 1) ≤ (2 : ℝ) ^ n₂ := pow_le_pow_right₀ (by norm_num) hlt
        have hexp := Real.exp_le_exp.mpr hle
        dsimp only [lamOf] at hb1 hb2
        rw [h2_eq] at hb1
        linarith [hb1.2, hb2.1]
      · have hle : (2 : ℝ) ^ (n₂ + 1) ≤ (2 : ℝ) ^ n₁ := pow_le_pow_right₀ (by norm_num) hlt
        have hexp := Real.exp_le_exp.mpr hle
        dsimp only [lamOf] at hb1 hb2
        rw [h2_eq] at hb2
        linarith [hb2.2, hb1.1]
    have hn1_val : n₁ = n_min + (i : ℕ) * M + (τ₁ i : ℕ) := by
      dsimp only [n₁, nIdx]
      rw [dif_pos (show 1 ≤ (i : ℕ) + 1 ∧ (i : ℕ) + 1 ≤ k by omega)]
      simp only [Nat.add_sub_cancel, Fin.eta]
    have hn2_val : n₂ = n_min + (i' : ℕ) * M + (τ₂ i' : ℕ) := by
      dsimp only [n₂, nIdx]
      rw [dif_pos (show 1 ≤ (i' : ℕ) + 1 ∧ (i' : ℕ) + 1 ≤ k by omega)]
      simp only [Nat.add_sub_cancel, Fin.eta]
    have hτ1_lt : (τ₁ i : ℕ) < M := lt_of_lt_of_le (τ₁ i).isLt (Nat.sub_le M 3)
    have hτ2_lt : (τ₂ i' : ℕ) < M := lt_of_lt_of_le (τ₂ i').isLt (Nat.sub_le M 3)
    have heq_rem : (i : ℕ) * M + (τ₁ i : ℕ) = (i' : ℕ) * M + (τ₂ i' : ℕ) := by omega
    have hi_eq : (i : ℕ) = (i' : ℕ) := by
      by_contra hneq
      rcases lt_or_gt_of_ne hneq with hlt | hlt
      · have : ((i : ℕ) + 1) * M ≤ (i' : ℕ) * M := Nat.mul_le_mul_right M hlt
        rw [Nat.succ_mul] at this; omega
      · have : ((i' : ℕ) + 1) * M ≤ (i : ℕ) * M := Nat.mul_le_mul_right M hlt
        rw [Nat.succ_mul] at this; omega
    have hfin_eq : i = i' := Fin.ext hi_eq
    subst hfin_eq
    exact Fin.ext (by omega)
  -- Sum the uniform lower bounds over all (M - 3)^k tuples
  have hbi_sub : (Finset.univ : Finset (Fin k → Fin (M - 3))).biUnion
      (fun τ => KcOmegaShift1.S_lam x k (lamOf τ)) ⊆ target :=
    Finset.biUnion_subset.mpr fun τ _ => hsub_target τ
  have hcard_ge : ∑ τ : Fin k → Fin (M - 3), ((KcOmegaShift1.S_lam x k (lamOf τ)).card : ℝ) ≤
      (target.card : ℝ) := by
    have h1 : ∑ τ : Fin k → Fin (M - 3), (KcOmegaShift1.S_lam x k (lamOf τ)).card ≤ target.card := by
      rw [← Finset.card_biUnion hdisj]
      exact Finset.card_le_card hbi_sub
    exact_mod_cast h1
  have hterm_ge : ∀ τ : Fin k → Fin (M - 3),
      c₅ * xr / L ^ 2 ≤ ((KcOmegaShift1.S_lam x k (lamOf τ)).card : ℝ) :=
    fun τ => hSingle x hxx₁ (lamOf τ) (hFamOf τ)
  have hsum_ge : (((M - 3 : ℕ) : ℝ) ^ k) * (c₅ * xr / L ^ 2) ≤ (target.card : ℝ) := by
    calc (((M - 3 : ℕ) : ℝ) ^ k) * (c₅ * xr / L ^ 2)
        = ((Fintype.card (Fin k → Fin (M - 3)) : ℕ) : ℝ) * (c₅ * xr / L ^ 2) := by
            rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow]
      _ = ∑ _τ : Fin k → Fin (M - 3), (c₅ * xr / L ^ 2) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ ∑ τ : Fin k → Fin (M - 3), ((KcOmegaShift1.S_lam x k (lamOf τ)).card : ℝ) :=
            Finset.sum_le_sum fun τ _ => hterm_ge τ
      _ ≤ (target.card : ℝ) := hcard_ge
  have hpow_ge : (α * y) ^ k ≤ ((M - 3 : ℕ) : ℝ) ^ k :=
    pow_le_pow_left₀ (by positivity) hMsub3_ge k
  calc (c₅ * α ^ k) * xr * y ^ k / L ^ 2
      = (α * y) ^ k * (c₅ * xr / L ^ 2) := by rw [mul_pow]; ring
    _ ≤ ((M - 3 : ℕ) : ℝ) ^ k * (c₅ * xr / L ^ 2) :=
        mul_le_mul_of_nonneg_right hpow_ge (by positivity)
    _ ≤ (target.card : ℝ) := hsum_ge
