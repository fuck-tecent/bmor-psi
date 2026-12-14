import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseAnalyticError.BuchstabSwitchingK2.FiniteSlabs.OrdinaryProgression_P02
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.Factorization.Basic
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseAnalyticError.BuchstabSwitchingK2.FiniteSlabs.OrdinaryProgressionBounds_P03

/-
Adapted from Visio-Vanitas/buchstab-switching.
https://github.com/Visio-Vanitas/buchstab-switching
Source BuchstabSwitchingK2.FiniteSlabs.OrdinaryProgressionBounds (9cd39507d69a9b9029674950f834f6fdfc7be926).
Adapted for Goldbach Proofs.
The upstream snapshot records no licence; the SPDX line is to be added before submission.
-/

namespace BuchstabSwitchingK2.FiniteSlabs

open Complex Set Filter Topology Metric MeasureTheory ArithmeticFunction

open BuchstabSwitchingK2.SmoothExplicitFormula

open scoped BigOperators

noncomputable section

section

open scoped Classical

theorem norm_smoothedPsiCharCoprime_sub_primitive_le
    {Φ : ℝ → ℝ} {Φ_max : ℝ} (hΦ_nn : ∀ u, 0 ≤ Φ u) (hΦ_le : ∀ u, Φ u ≤ Φ_max)
    {x : ℝ} (hx1 : 1 ≤ x) {K d : ℕ} (hK : K ≠ 0) [NeZero d] (χ : DirichletCharacter ℂ d) :
    ‖smoothedPsiCharCoprime Φ x K χ - smoothedPsiChar Φ x χ.primitiveCharacter‖ ≤
      Φ_max * Real.log x * (((K.primeFactors ∪ d.primeFactors).card : ℕ) : ℝ) := by
  have hd : d ≠ 0 := NeZero.ne d
  have hΦm_nn : 0 ≤ Φ_max := (hΦ_nn 0).trans (hΦ_le 0)
  have hdiff_eq : smoothedPsiCharCoprime Φ x K χ - smoothedPsiChar Φ x χ.primitiveCharacter =
      ∑ n ∈ Finset.Icc 1 (Nat.floor x),
        ((if Nat.Coprime n K then χ (n : ZMod d) else 0) -
          χ.primitiveCharacter (n : ZMod χ.conductor)) * (Λ n : ℂ) * (Φ ((n : ℝ) / x) : ℂ) := by
    unfold smoothedPsiCharCoprime smoothedPsiChar
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ => by push_cast; split_ifs <;> ring
  rw [hdiff_eq]
  set P : Finset ℕ := K.primeFactors ∪ d.primeFactors
  have hterm_le : ∀ n ∈ Finset.Icc 1 (Nat.floor x),
      ‖((if Nat.Coprime n K then χ (n : ZMod d) else 0) -
          χ.primitiveCharacter (n : ZMod χ.conductor)) * (Λ n : ℂ) * (Φ ((n : ℝ) / x) : ℂ)‖ ≤
        if n.minFac ∈ P ∧ IsPrimePow n then Φ_max * Λ n else 0 := fun n _ => by
    by_cases hpp : IsPrimePow n
    · rcases (isPrimePow_nat_iff n).mp hpp with ⟨p, k, hp, hk, hqk⟩
      have hmin : n.minFac = p := by
        have hmin_dvd : n.minFac ∣ p ^ k := hqk ▸ Nat.minFac_dvd n
        have hp_dvd : n.minFac ∣ p := (Nat.minFac_prime (by
          have : 1 < p ^ k := one_lt_pow₀ hp.one_lt hk.ne'; lia)).dvd_of_dvd_pow hmin_dvd
        exact (Nat.prime_dvd_prime_iff_eq (Nat.minFac_prime (by
          have : 1 < p ^ k := one_lt_pow₀ hp.one_lt hk.ne'; lia)) hp).mp hp_dvd
      by_cases hpP : n.minFac ∈ P
      · simp only [hpP, hpp, and_self, ↓reduceIte]
        have hp_mem : p ∈ K.primeFactors ∪ d.primeFactors := hmin ▸ hpP
        have hzero_first : (if Nat.Coprime n K then χ (n : ZMod d) else 0) = 0 := by
          rcases Finset.mem_union.mp hp_mem with hpK | hpd
          · have hpdvdK : p ∣ K := (Nat.mem_primeFactors.mp hpK).2.1
            have hncop : ¬ Nat.Coprime n K := fun hc => by
              have h1 : p ∣ 1 := hc ▸ Nat.dvd_gcd (hqk ▸ dvd_pow_self p hk.ne') hpdvdK
              exact hp.ne_one (Nat.dvd_one.mp h1)
            simp [hncop]
          · have hpdvdd : p ∣ d := (Nat.mem_primeFactors.mp hpd).2.1
            have hncop : ¬ IsCoprime (n : ℤ) (d : ℤ) := fun hc => by
              have hcN : Nat.Coprime n d := Nat.isCoprime_iff_coprime.mp hc
              have h1 : p ∣ 1 := hcN ▸ Nat.dvd_gcd (hqk ▸ dvd_pow_self p hk.ne') hpdvdd
              exact hp.ne_one (Nat.dvd_one.mp h1)
            have hχ0 : χ (n : ZMod d) = 0 := by
              have h := (χ.apply_eq_zero_iff (a := (n : ℤ))).mpr hncop
              simpa only [Int.cast_natCast] using h
            simp [hχ0]
        rw [hzero_first, zero_sub, norm_mul, norm_mul, norm_neg, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
          Real.norm_of_nonneg (hΦ_nn _)]
        have h1 : ‖χ.primitiveCharacter (n : ZMod χ.conductor)‖ ≤ 1 := χ.primitiveCharacter.norm_le_one _
        have h2 := hΦ_le ((n : ℝ) / x)
        calc ‖χ.primitiveCharacter (n : ZMod χ.conductor)‖ * Λ n * Φ ((n : ℝ) / x)
            ≤ 1 * Λ n * Φ_max :=
              mul_le_mul (mul_le_mul_of_nonneg_right h1 ArithmeticFunction.vonMangoldt_nonneg) h2
                (hΦ_nn _) (by positivity)
          _ = Φ_max * Λ n := by ring
      · simp only [hpP, hpp, false_and, ↓reduceIte]
        have hp_notP : p ∉ K.primeFactors ∪ d.primeFactors := hmin ▸ hpP
        have hnpK : ¬ p ∣ K := fun h => hp_notP (Finset.mem_union_left _ (Nat.mem_primeFactors.mpr ⟨hp, h, hK⟩))
        have hnpd : ¬ p ∣ d := fun h => hp_notP (Finset.mem_union_right _ (Nat.mem_primeFactors.mpr ⟨hp, h, hd⟩))
        have hcopK : Nat.Coprime n K := hqk ▸ (hp.coprime_iff_not_dvd.mpr hnpK).pow_left k
        have hcopd : Nat.Coprime n d := hqk ▸ (hp.coprime_iff_not_dvd.mpr hnpd).pow_left k
        have hprim_eq : χ.primitiveCharacter (n : ZMod χ.conductor) = χ (n : ZMod d) := by
          have h := χ.primitiveCharacter_apply_of_isCoprime (a := (n : ℤ)) (Nat.isCoprime_iff_coprime.mpr hcopd)
          simpa only [Int.cast_natCast] using h
        simp only [eq_true hcopK, ↓reduceIte]
        rw [hprim_eq, sub_self, zero_mul, zero_mul, norm_zero]
    · have hΛ0 : Λ n = 0 := by rw [ArithmeticFunction.vonMangoldt_apply]; simp [hpp]
      simp [hpp, hΛ0]
  have hsum1 : ‖∑ n ∈ Finset.Icc 1 (Nat.floor x),
        ((if Nat.Coprime n K then χ (n : ZMod d) else 0) -
          χ.primitiveCharacter (n : ZMod χ.conductor)) * (Λ n : ℂ) * (Φ ((n : ℝ) / x) : ℂ)‖ ≤
      ∑ n ∈ Finset.Icc 1 (Nat.floor x), if n.minFac ∈ P ∧ IsPrimePow n then Φ_max * Λ n else 0 :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum hterm_le)
  have hgroup : (∑ n ∈ Finset.Icc 1 (Nat.floor x), if n.minFac ∈ P ∧ IsPrimePow n then Φ_max * Λ n else 0) =
      ∑ p ∈ P, Φ_max * ∑ n ∈ (Finset.Icc 1 (Nat.floor x)).filter (fun n => n.minFac = p ∧ IsPrimePow n), Λ n := by
    simp_rw [Finset.mul_sum, Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ => ?_
    by_cases hpp : IsPrimePow n
    · by_cases hmem : n.minFac ∈ P
      · simp only [hmem, hpp, and_self, ↓reduceIte, and_true]
        rw [Finset.sum_ite_eq P n.minFac (fun _ => Φ_max * Λ n)]
        simp [hmem]
      · simp only [hmem, hpp, ↓reduceIte, and_true]
        rw [Finset.sum_ite_eq P n.minFac (fun _ => Φ_max * Λ n)]
        simp [hmem]
    · simp [hpp]
  rw [hgroup] at hsum1
  have hboundP : ∑ p ∈ P, Φ_max *
        ∑ n ∈ (Finset.Icc 1 (Nat.floor x)).filter (fun n => n.minFac = p ∧ IsPrimePow n), Λ n ≤
      ∑ _p ∈ P, Φ_max * Real.log x := by
    refine Finset.sum_le_sum fun p hp => ?_
    have hp_prime : p.Prime := by
      rcases Finset.mem_union.mp hp with hpK | hpd
      · exact (Nat.mem_primeFactors.mp hpK).1
      · exact (Nat.mem_primeFactors.mp hpd).1
    exact mul_le_mul_of_nonneg_left (sum_vonMangoldt_primePow_fixed_prime_le hx1 hp_prime) hΦm_nn
  rw [Finset.sum_const, nsmul_eq_mul] at hboundP
  exact hsum1.trans (hboundP.trans_eq (by ring))

lemma primeFactors_card_le_two_mul_log {m : ℕ} (hm : 0 < m) :
    (m.primeFactors.card : ℝ) ≤ 2 * Real.log (m : ℝ) := by
  have h2pow : 2 ^ m.primeFactors.card ≤ m := by
    calc 2 ^ m.primeFactors.card
        = ∏ _p ∈ m.primeFactors, 2 := by rw [Finset.prod_const]
      _ ≤ ∏ p ∈ m.primeFactors, p :=
          Finset.prod_le_prod fun p hp => (Nat.mem_primeFactors.mp hp).1.two_le
      _ ≤ m := Nat.le_of_dvd hm (Nat.prod_primeFactors_dvd m)
  have hR : (2 : ℝ) ^ m.primeFactors.card ≤ (m : ℝ) := by exact_mod_cast h2pow
  have hlog := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ m.primeFactors.card) hR
  rw [Real.log_pow] at hlog
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  nlinarith [Nat.cast_nonneg (α := ℝ) m.primeFactors.card]

private lemma exp_42p83_div_4_ge : (44000 : ℝ) ≤ Real.exp ((4283 / 100 : ℝ) / 4) := by
  have h1 : (2718 / 1000 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h10 : (2718 / 1000 : ℝ) ^ (10 : ℕ) ≤ Real.exp (10 : ℝ) := by
    have h := pow_le_pow_left₀ (by norm_num) h1 10
    rwa [← Real.exp_nat_mul, show ((10 : ℕ) : ℝ) * 1 = 10 by norm_num] at h
  have hrem : (2 : ℝ) ≤ Real.exp (7075 / 10000 : ℝ) := by
    have h := Real.sum_le_exp_of_nonneg (x := (7075 / 10000 : ℝ)) (by norm_num) 4
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h
    norm_num at h; linarith
  have hsplit : (4283 / 100 : ℝ) / 4 = 10 + 7075 / 10000 := by norm_num
  rw [hsplit, Real.exp_add]
  have hprod : (44000 : ℝ) ≤ (2718 / 1000 : ℝ) ^ (10 : ℕ) * 2 := by norm_num
  have hmul := mul_le_mul h10 hrem (by norm_num) (Real.exp_pos 10).le
  linarith

private lemma exp_quarter_ge_linear {LN : ℝ} (hLN : 4283 / 100 ≤ LN) :
    44000 + 11000 * (LN - 4283 / 100) ≤ Real.exp (LN / 4) := by
  set u : ℝ := LN - 4283 / 100
  have hu : 0 ≤ u := by dsimp [u]; linarith
  have hsplit : LN / 4 = (4283 / 100 : ℝ) / 4 + u / 4 := by dsimp [u]; ring
  rw [hsplit, Real.exp_add]
  have h1 := exp_42p83_div_4_ge
  have h2 : 1 + u / 4 ≤ Real.exp (u / 4) := by linarith [Real.add_one_le_exp (u / 4)]
  have hmul := mul_le_mul h1 h2 (by positivity) (Real.exp_pos _).le
  linarith

private lemma quad_tail_le_half {LN : ℝ} (hLN : 4283 / 100 ≤ LN) :
    (LN + 70) * Real.exp (-LN / 4) ≤ 1 / 2 := by
  have h1 := exp_quarter_ge_linear hLN
  rw [show -LN / 4 = -(LN / 4) by ring, Real.exp_neg, ← div_eq_mul_inv,
    div_le_iff₀ (Real.exp_pos _)]
  linarith

private lemma lin_tail_le_div_1600 {LN : ℝ} (hLN : 4283 / 100 ≤ LN) :
    (6 * LN + 480) * Real.exp (-LN / 4) ≤ LN / 1600 := by
  have h1 := exp_quarter_ge_linear hLN
  rw [show -LN / 4 = -(LN / 4) by ring, Real.exp_neg, ← div_eq_mul_inv,
    div_le_iff₀ (Real.exp_pos _)]
  nlinarith

private lemma lin_chains_le_div_1600 {LN : ℝ} (hLN : 4283 / 100 ≤ LN) :
    LN * (2 * LN + 16) ≤ (LN / 1600) * Real.exp (LN / 2) := by
  have h1 := exp_quarter_ge_linear hLN
  have hsq : (44000 + 11000 * (LN - 4283 / 100)) ^ 2 ≤ Real.exp (LN / 2) := by
    have h2 : Real.exp (LN / 4) ^ 2 = Real.exp (LN / 2) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    rw [← h2]
    exact pow_le_pow_left₀ (by linarith) h1 2
  nlinarith

private lemma nat_rpow_neg_quarter_eq_exp {N : ℕ} (hN : 0 < N) :
    (N : ℝ) ^ (-(1 / 4 : ℝ)) = Real.exp (-Real.log (N : ℝ) / 4) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [Real.rpow_def_of_pos hN_pos]; congr 1; ring

private lemma nat_rpow_quarter_eq_sqrt_mul_exp {N : ℕ} (hN : 0 < N) :
    (N : ℝ) ^ (1 / 4 : ℝ) = Real.sqrt (N : ℝ) * Real.exp (-Real.log (N : ℝ) / 4) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hN_pos, Real.rpow_def_of_pos hN_pos, ← Real.exp_add]
  congr 1; ring

private lemma sqrt_mul_exp_neg_half_ge_one {N : ℕ} {a : ℝ} (hN : 0 < N) (ha : a ≤ Real.log (N : ℝ)) :
    1 ≤ Real.sqrt (N : ℝ) * Real.exp (-a / 2) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hN_pos, ← Real.exp_add]
  exact Real.one_le_exp (by linarith)

theorem quad_primitive_char_error_bound
    (hGRH : CitedPremises.UpstreamGRHPremise)
    {N K d : ℕ} [NeZero d] (hK : K ≠ 0) {a b : ℝ}
    (ha42 : 4283 / 100 ≤ a) (haN : a ≤ Real.log (N : ℝ)) (hNb : Real.log (N : ℝ) ≤ b)
    (hdN : Real.log (d : ℝ) ≤ Real.log (N : ℝ))
    (χ : DirichletCharacter ℂ d) :
    ‖smoothedPsiCharCoprime ordQuadKernel (N : ℝ) K χ - (if χ = 1 then ((N : ℝ) / 6 : ℂ) else 0)‖ ≤
      Real.sqrt (N : ℝ) *
        ((if χ = 1 then (3 / 5 : ℝ) - 115 / 386
          else (50 / 193 : ℝ) * Real.log (χ.conductor : ℝ) - 1 / 16) +
          (3 * b ^ 2 + 30 * b + 50) * Real.exp (-a / 2) +
          (1 / 4 : ℝ) * b * ((K.primeFactors.card - 16 : ℕ) : ℝ) * Real.exp (-a / 2)) := by
  have hPrimLine := CitedPremises.upstreamGRH_iff_primitiveDirichletLZerosOnLine.mp hGRH
  have hRH := CitedPremises.upstreamGRH_imp_riemannZetaZerosOnLine hGRH
  have hLN42 : 4283 / 100 ≤ Real.log (N : ℝ) := ha42.trans haN
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by
    by_contra hlt
    push Not at hlt
    rcases eq_or_ne N 0 with rfl | hN0
    · simp at hLN42; linarith
    · have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hN0)
      linarith
  have hN_pos : 0 < N := by exact_mod_cast (show (0 : ℝ) < (N : ℝ) by linarith)
  have hN_posR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hd_pos : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  have hchain := norm_smoothedPsiCharCoprime_sub_primitive_le
    ordQuadKernel_nonneg ordQuadKernel_le_quarter hN1 hK χ
  have hcard_union : ((K.primeFactors ∪ d.primeFactors).card : ℝ) ≤
      (K.primeFactors.card : ℝ) + (d.primeFactors.card : ℝ) := by
    exact_mod_cast Finset.card_union_le K.primeFactors d.primeFactors
  have hcard_K : (K.primeFactors.card : ℝ) ≤ 16 + ((K.primeFactors.card - 16 : ℕ) : ℝ) := by
    have : K.primeFactors.card ≤ 16 + (K.primeFactors.card - 16) := by lia
    exact_mod_cast this
  have hcard_d : (d.primeFactors.card : ℝ) ≤ 2 * b :=
    (primeFactors_card_le_two_mul_log hd_pos).trans (by linarith)
  have hchain_le : ‖smoothedPsiCharCoprime ordQuadKernel (N : ℝ) K χ -
        smoothedPsiChar ordQuadKernel (N : ℝ) χ.primitiveCharacter‖ ≤
      (1 / 4 : ℝ) * b * (2 * b + 16) + (1 / 4 : ℝ) * b * ((K.primeFactors.card - 16 : ℕ) : ℝ) := by
    have h1 : (1 / 4 : ℝ) * Real.log (N : ℝ) * ((K.primeFactors ∪ d.primeFactors).card : ℝ) ≤
        (1 / 4 : ℝ) * b * (2 * b + 16 + ((K.primeFactors.card - 16 : ℕ) : ℝ)) := by
      refine mul_le_mul (by linarith) (by linarith) (by positivity) (by linarith)
    linarith
  have hfac1 : 1 ≤ Real.sqrt (N : ℝ) * Real.exp (-a / 2) := sqrt_mul_exp_neg_half_ge_one hN_pos haN
  have htail_le : (Real.log (N : ℝ) + 70) * (N : ℝ) ^ (-(1 / 4 : ℝ)) ≤ 1 / 2 := by
    rw [nat_rpow_neg_quarter_eq_exp hN_pos]; exact quad_tail_le_half hLN42
  have hextra_cover :
      (1 / 4 : ℝ) * b * (2 * b + 16) + 1 + (1 / 4 : ℝ) * b * ((K.primeFactors.card - 16 : ℕ) : ℝ) ≤
        Real.sqrt (N : ℝ) * ((3 * b ^ 2 + 30 * b + 50) * Real.exp (-a / 2) +
          (1 / 4 : ℝ) * b * ((K.primeFactors.card - 16 : ℕ) : ℝ) * Real.exp (-a / 2)) := by
    have hbase : (1 / 4 : ℝ) * b * (2 * b + 16) + 1 ≤ 3 * b ^ 2 + 30 * b + 50 := by nlinarith
    have hnn_ex : 0 ≤ (1 / 4 : ℝ) * b * ((K.primeFactors.card - 16 : ℕ) : ℝ) := by
      have : 0 ≤ b := by linarith
      positivity
    have hcomb : (1 / 4 : ℝ) * b * (2 * b + 16) + 1 + (1 / 4 : ℝ) * b * ((K.primeFactors.card - 16 : ℕ) : ℝ) ≤
        (3 * b ^ 2 + 30 * b + 50 + (1 / 4 : ℝ) * b * ((K.primeFactors.card - 16 : ℕ) : ℝ)) * 1 := by linarith
    calc _ ≤ (3 * b ^ 2 + 30 * b + 50 + (1 / 4 : ℝ) * b * ((K.primeFactors.card - 16 : ℕ) : ℝ)) *
              (Real.sqrt (N : ℝ) * Real.exp (-a / 2)) :=
            hcomb.trans (mul_le_mul_of_nonneg_left hfac1 (by nlinarith))
      _ = Real.sqrt (N : ℝ) * ((3 * b ^ 2 + 30 * b + 50) * Real.exp (-a / 2) +
            (1 / 4 : ℝ) * b * ((K.primeFactors.card - 16 : ℕ) : ℝ) * Real.exp (-a / 2)) := by ring
  by_cases hχ1 : χ = 1
  · subst hχ1
    simp only [↓reduceIte]
    have hprim_all : smoothedPsiChar ordQuadKernel (N : ℝ) (1 : DirichletCharacter ℂ d).primitiveCharacter =
        (smoothedPsiAll ordQuadKernel (N : ℝ) : ℂ) := smoothedPsiChar_primitive_one_eq_all _ _
    have htri : ‖smoothedPsiCharCoprime ordQuadKernel (N : ℝ) K (1 : DirichletCharacter ℂ d) - ((N : ℝ) / 6 : ℂ)‖ ≤
        ‖smoothedPsiCharCoprime ordQuadKernel (N : ℝ) K (1 : DirichletCharacter ℂ d) -
          smoothedPsiChar ordQuadKernel (N : ℝ) (1 : DirichletCharacter ℂ d).primitiveCharacter‖ +
        |smoothedPsiAll ordQuadKernel (N : ℝ) - (N : ℝ) / 6| := by
      have h := norm_add_le
        (smoothedPsiCharCoprime ordQuadKernel (N : ℝ) K (1 : DirichletCharacter ℂ d) -
          smoothedPsiChar ordQuadKernel (N : ℝ) (1 : DirichletCharacter ℂ d).primitiveCharacter)
        (smoothedPsiChar ordQuadKernel (N : ℝ) (1 : DirichletCharacter ℂ d).primitiveCharacter - ((N : ℝ) / 6 : ℂ))
      rw [sub_add_sub_cancel] at h
      have hcast : smoothedPsiChar ordQuadKernel (N : ℝ) (1 : DirichletCharacter ℂ d).primitiveCharacter - ((N : ℝ) / 6 : ℂ) =
          ((smoothedPsiAll ordQuadKernel (N : ℝ) - (N : ℝ) / 6 : ℝ) : ℂ) := by
        rw [hprim_all]; push_cast; ring
      rw [hcast, Complex.norm_real, Real.norm_eq_abs] at h
      exact h
    have hmain : |smoothedPsiAll ordQuadKernel (N : ℝ) - (N : ℝ) / 6| ≤
        (3 / 5 - 115 / 386 : ℝ) * Real.sqrt (N : ℝ) + 70 * (N : ℝ) ^ (-(1 / 4 : ℝ)) := by
      refine le_of_forall_pos_le_add fun ε hε => ?_
      obtain ⟨S, hS, hbd⟩ := abs_smoothedPsiAll_ordQuad_sub_sixth_le_zeroSum hRH hN_posR hε
      have hz := quad_zero_sum_bound_zeta hRH S hS
      have hmul := mul_le_mul_of_nonneg_right hz (Real.sqrt_nonneg (N : ℝ))
      linarith
    have h70 : 70 * (N : ℝ) ^ (-(1 / 4 : ℝ)) ≤ 1 := by
      have : 0 ≤ Real.log (N : ℝ) * (N : ℝ) ^ (-(1 / 4 : ℝ)) := by positivity
      linarith
    linarith
  · simp only [hχ1, ↓reduceIte, sub_zero]
    have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
    have hψ_ne1 : χ.primitiveCharacter ≠ 1 := fun h1 => by
      have hc1 : χ.conductor = 1 := by
        have := congrArg DirichletCharacter.conductor h1
        rw [χ.primitiveCharacter_isPrimitive, DirichletCharacter.conductor_one] at this
        exact this
      exact hχ1 ((DirichletCharacter.eq_one_iff_conductor_eq_one).mpr hc1)
    have htri := norm_add_le
      (smoothedPsiCharCoprime ordQuadKernel (N : ℝ) K χ -
        smoothedPsiChar ordQuadKernel (N : ℝ) χ.primitiveCharacter)
      (smoothedPsiChar ordQuadKernel (N : ℝ) χ.primitiveCharacter)
    rw [sub_add_cancel] at htri
    have hmain : ‖smoothedPsiChar ordQuadKernel (N : ℝ) χ.primitiveCharacter‖ ≤
        ((50 / 193 : ℝ) * Real.log (χ.conductor : ℝ) - 1 / 16) * Real.sqrt (N : ℝ) +
          (1 / 2 : ℝ) + (Real.log (χ.conductor : ℝ) + 70) * (N : ℝ) ^ (-(1 / 4 : ℝ)) := by
      refine le_of_forall_pos_le_add fun ε hε => ?_
      obtain ⟨S, hS, hbd⟩ := norm_smoothedPsiChar_ordQuad_le_zeroSum
        χ.primitiveCharacter χ.primitiveCharacter_isPrimitive hψ_ne1 hPrimLine hN_posR hε
      have hz := quad_zero_sum_bound_primitive χ.primitiveCharacter χ.primitiveCharacter_isPrimitive hψ_ne1 hPrimLine S hS
      have hmul := mul_le_mul_of_nonneg_right hz (Real.sqrt_nonneg (N : ℝ))
      have hite : (if χ.primitiveCharacter (-1) = 1 then (1 / 2 : ℝ) else 0) ≤ 1 / 2 := by
        split_ifs <;> norm_num
      linarith
    have hcond_le : Real.log (χ.conductor : ℝ) ≤ Real.log (N : ℝ) :=
      (Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero χ.conductor_ne_zero))
        (by exact_mod_cast Nat.le_of_dvd hd_pos χ.conductor_dvd_level)).trans hdN
    have htail_cond : (Real.log (χ.conductor : ℝ) + 70) * (N : ℝ) ^ (-(1 / 4 : ℝ)) ≤ 1 / 2 :=
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity)).trans htail_le
    linarith

theorem quad_character_avg_error_bound
    (hGRH : CitedPremises.UpstreamGRHPremise)
    {N K M : ℕ} [NeZero M] (hM_odd : Odd M) (hK : K ≠ 0) {a b : ℝ}
    (ha42 : 4283 / 100 ≤ a) (haN : a ≤ Real.log (N : ℝ)) (hNb : Real.log (N : ℝ) ≤ b)
    (hMN : Real.log (M : ℝ) ≤ Real.log (N : ℝ)) :
    (1 / (Nat.totient M : ℝ)) *
      ∑ χ : DirichletCharacter ℂ M,
        ‖smoothedPsiCharCoprime ordQuadKernel (N : ℝ) K χ - (if χ = 1 then ((N : ℝ) / 6 : ℂ) else 0)‖ ≤
      Real.sqrt (N : ℝ) *
        (max (3 / 5 : ℝ) ((50 / 193 : ℝ) * Real.log (M : ℝ) - 115 / 386 +
            (3 / 5 : ℝ) * Real.exp (-Real.log (M : ℝ) / 2)) +
          (3 * b ^ 2 + 30 * b + 50) * Real.exp (-a / 2) +
          (1 / 4 : ℝ) * b * ((K.primeFactors.card - 16 : ℕ) : ℝ) * Real.exp (-a / 2)) := by
  classical
  have hPrimLine := CitedPremises.upstreamGRH_iff_primitiveDirichletLZerosOnLine.mp hGRH
  have hRH := CitedPremises.upstreamGRH_imp_riemannZetaZerosOnLine hGRH
  have hLN42 : 4283 / 100 ≤ Real.log (N : ℝ) := ha42.trans haN
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by
    by_contra hlt; push Not at hlt
    rcases eq_or_ne N 0 with rfl | hN0
    · simp at hLN42; linarith
    · have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hN0)
      linarith
  have hN_pos : 0 < N := by exact_mod_cast (show (0 : ℝ) < (N : ℝ) by linarith)
  have hN_posR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hM_pos : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
  have hphi_pos : (0 : ℝ) < (Nat.totient M : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hM_pos)
  have hcard_univ : ((Finset.univ : Finset (DirichletCharacter ℂ M)).card : ℝ) = (Nat.totient M : ℝ) := by
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card,
      DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
  have htail_le : (Real.log (N : ℝ) + 70) * (N : ℝ) ^ (-(1 / 4 : ℝ)) ≤ 1 / 2 := by
    rw [nat_rpow_neg_quarter_eq_exp hN_pos]; exact quad_tail_le_half hLN42
  have hfac1 : 1 ≤ Real.sqrt (N : ℝ) * Real.exp (-a / 2) := sqrt_mul_exp_neg_half_ge_one hN_pos haN
  have hcard_K : (K.primeFactors.card : ℝ) ≤ 16 + ((K.primeFactors.card - 16 : ℕ) : ℝ) := by
    have : K.primeFactors.card ≤ 16 + (K.primeFactors.card - 16) := by lia
    exact_mod_cast this
  have hcard_M : (M.primeFactors.card : ℝ) ≤ 2 * b :=
    (primeFactors_card_le_two_mul_log hM_pos).trans (by linarith)
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hper_ex : ∀ χ : DirichletCharacter ℂ M,
      ∃ S : Finset ℂ,
        (∀ ρ ∈ S, ρ.re = 1 / 2 ∧ primitiveLFunction χ ρ = 0) ∧
        ‖smoothedPsiCharCoprime ordQuadKernel (N : ℝ) K χ - (if χ = 1 then ((N : ℝ) / 6 : ℂ) else 0)‖ ≤
          (∑ ρ ∈ S, (analyticOrderNatAt (primitiveLFunction χ) ρ : ℝ) / ‖(ρ + 1) * (ρ + 2)‖) * Real.sqrt (N : ℝ) +
            ((1 / 4 : ℝ) * b * (2 * b + 16) + 1 + (1 / 4 : ℝ) * b * ((K.primeFactors.card - 16 : ℕ) : ℝ)) + ε := by
    intro χ
    have hchain := norm_smoothedPsiCharCoprime_sub_primitive_le
      ordQuadKernel_nonneg ordQuadKernel_le_quarter hN1 hK χ
    have hcard_union : ((K.primeFactors ∪ M.primeFactors).card : ℝ) ≤
        (K.primeFactors.card : ℝ) + (M.primeFactors.card : ℝ) := by
      exact_mod_cast Finset.card_union_le K.primeFactors M.primeFactors
    have hchain_le : ‖smoothedPsiCharCoprime ordQuadKernel (N : ℝ) K χ -
          smoothedPsiChar ordQuadKernel (N : ℝ) χ.primitiveCharacter‖ ≤
        (1 / 4 : ℝ) * b * (2 * b + 16) + (1 / 4 : ℝ) * b * ((K.primeFactors.card - 16 : ℕ) : ℝ) := by
      have h1 : (1 / 4 : ℝ) * Real.log (N : ℝ) * ((K.primeFactors ∪ M.primeFactors).card : ℝ) ≤
          (1 / 4 : ℝ) * b * (2 * b + 16 + ((K.primeFactors.card - 16 : ℕ) : ℝ)) :=
        mul_le_mul (by linarith) (by linarith) (by positivity) (by linarith)
      linarith
    by_cases hχ1 : χ = 1
    · subst hχ1
      obtain ⟨S, hS, hbd⟩ := abs_smoothedPsiAll_ordQuad_sub_sixth_le_zeroSum hRH hN_posR hε
      have hL1 : primitiveLFunction (1 : DirichletCharacter ℂ M) = riemannZeta :=
        primitiveLFunction_one_eq_riemannZeta
      refine ⟨S, fun ρ hρ => by simpa [hL1] using hS ρ hρ, ?_⟩
      rw [hL1]; simp only [↓reduceIte]
      have hprim_all := smoothedPsiChar_primitive_one_eq_all (d := M) ordQuadKernel (N : ℝ)
      have htri := norm_add_le
        (smoothedPsiCharCoprime ordQuadKernel (N : ℝ) K (1 : DirichletCharacter ℂ M) -
          smoothedPsiChar ordQuadKernel (N : ℝ) (1 : DirichletCharacter ℂ M).primitiveCharacter)
        (smoothedPsiChar ordQuadKernel (N : ℝ) (1 : DirichletCharacter ℂ M).primitiveCharacter - ((N : ℝ) / 6 : ℂ))
      rw [sub_add_sub_cancel] at htri
      have hcast : smoothedPsiChar ordQuadKernel (N : ℝ) (1 : DirichletCharacter ℂ M).primitiveCharacter - ((N : ℝ) / 6 : ℂ) =
          ((smoothedPsiAll ordQuadKernel (N : ℝ) - (N : ℝ) / 6 : ℝ) : ℂ) := by
        rw [hprim_all]; push_cast; ring
      rw [hcast, Complex.norm_real, Real.norm_eq_abs] at htri
      have h70 : 70 * (N : ℝ) ^ (-(1 / 4 : ℝ)) ≤ 1 := by
        have : 0 ≤ Real.log (N : ℝ) * (N : ℝ) ^ (-(1 / 4 : ℝ)) := by positivity
        linarith
      linarith
    · have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
      have hψ_ne1 : χ.primitiveCharacter ≠ 1 := fun h1 => by
        have hc1 : χ.conductor = 1 := by
          have := congrArg DirichletCharacter.conductor h1
          rw [χ.primitiveCharacter_isPrimitive, DirichletCharacter.conductor_one] at this; exact this
        exact hχ1 ((DirichletCharacter.eq_one_iff_conductor_eq_one).mpr hc1)
      obtain ⟨S, hS, hbd⟩ := norm_smoothedPsiChar_ordQuad_le_zeroSum
        χ.primitiveCharacter χ.primitiveCharacter_isPrimitive hψ_ne1 hPrimLine hN_posR hε
      refine ⟨S, hS, ?_⟩
      simp only [hχ1, ↓reduceIte, sub_zero]
      have htri := norm_add_le
        (smoothedPsiCharCoprime ordQuadKernel (N : ℝ) K χ -
          smoothedPsiChar ordQuadKernel (N : ℝ) χ.primitiveCharacter)
        (smoothedPsiChar ordQuadKernel (N : ℝ) χ.primitiveCharacter)
      rw [sub_add_cancel] at htri
      have hcond_le : Real.log (χ.conductor : ℝ) ≤ Real.log (N : ℝ) :=
        (Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero χ.conductor_ne_zero))
          (by exact_mod_cast Nat.le_of_dvd hM_pos χ.conductor_dvd_level)).trans hMN
      have htail_cond : (Real.log (χ.conductor : ℝ) + 70) * (N : ℝ) ^ (-(1 / 4 : ℝ)) ≤ 1 / 2 :=
        (mul_le_mul_of_nonneg_right (by linarith) (by positivity)).trans htail_le
      have hite : (if χ.primitiveCharacter (-1) = 1 then (1 / 2 : ℝ) else 0) ≤ 1 / 2 := by
        split_ifs <;> norm_num
      change _ ≤ (∑ ρ ∈ S, (analyticOrderNatAt (DirichletCharacter.LFunction χ.primitiveCharacter) ρ : ℝ) /
        ‖(ρ + 1) * (ρ + 2)‖) * Real.sqrt (N : ℝ) + _ + ε
      linarith
  let S : DirichletCharacter ℂ M → Finset ℂ := fun χ => Classical.choose (hper_ex χ)
  have hS_crit : ∀ χ : DirichletCharacter ℂ M, ∀ ρ ∈ S χ, ρ.re = 1 / 2 ∧ primitiveLFunction χ ρ = 0 :=
    fun χ => (Classical.choose_spec (hper_ex χ)).1
  have hS_bd : ∀ χ : DirichletCharacter ℂ M,
      ‖smoothedPsiCharCoprime ordQuadKernel (N : ℝ) K χ - (if χ = 1 then ((N : ℝ) / 6 : ℂ) else 0)‖ ≤
        (∑ ρ ∈ S χ, (analyticOrderNatAt (primitiveLFunction χ) ρ : ℝ) / ‖(ρ + 1) * (ρ + 2)‖) * Real.sqrt (N : ℝ) +
          ((1 / 4 : ℝ) * b * (2 * b + 16) + 1 + (1 / 4 : ℝ) * b * ((K.primeFactors.card - 16 : ℕ) : ℝ)) + ε :=
    fun χ => (Classical.choose_spec (hper_ex χ)).2
  have hsum := Finset.sum_le_sum fun χ (_ : χ ∈ Finset.univ) => hS_bd χ
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
    Finset.sum_const, nsmul_eq_mul, Finset.sum_const, nsmul_eq_mul, hcard_univ] at hsum
  have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 1 / (Nat.totient M : ℝ))
  have havg_simp : (1 / (Nat.totient M : ℝ)) *
      (((∑ χ : DirichletCharacter ℂ M, ∑ ρ ∈ S χ,
          (analyticOrderNatAt (primitiveLFunction χ) ρ : ℝ) / ‖(ρ + 1) * (ρ + 2)‖) * Real.sqrt (N : ℝ)) +
        (Nat.totient M : ℝ) * ((1 / 4 : ℝ) * b * (2 * b + 16) + 1 +
          (1 / 4 : ℝ) * b * ((K.primeFactors.card - 16 : ℕ) : ℝ)) +
        (Nat.totient M : ℝ) * ε) =
      ((1 / (Nat.totient M : ℝ)) *
        ∑ χ : DirichletCharacter ℂ M, ∑ ρ ∈ S χ,
          (analyticOrderNatAt (primitiveLFunction χ) ρ : ℝ) / ‖(ρ + 1) * (ρ + 2)‖) * Real.sqrt (N : ℝ) +
      ((1 / 4 : ℝ) * b * (2 * b + 16) + 1 + (1 / 4 : ℝ) * b * ((K.primeFactors.card - 16 : ℕ) : ℝ)) + ε := by
    field_simp [hphi_pos.ne']
  rw [havg_simp] at hmul
  have hz_avg := quad_zero_sum_avg_bound_odd hGRH hM_odd S hS_crit
  have hz_mul := mul_le_mul_of_nonneg_right hz_avg (Real.sqrt_nonneg (N : ℝ))
  have hextra_cover :
      (1 / 4 : ℝ) * b * (2 * b + 16) + 1 + (1 / 4 : ℝ) * b * ((K.primeFactors.card - 16 : ℕ) : ℝ) ≤
        Real.sqrt (N : ℝ) * ((3 * b ^ 2 + 30 * b + 50) * Real.exp (-a / 2) +
          (1 / 4 : ℝ) * b * ((K.primeFactors.card - 16 : ℕ) : ℝ) * Real.exp (-a / 2)) := by
    have hbase : (1 / 4 : ℝ) * b * (2 * b + 16) + 1 ≤ 3 * b ^ 2 + 30 * b + 50 := by nlinarith
    have hnn_ex : 0 ≤ (1 / 4 : ℝ) * b * ((K.primeFactors.card - 16 : ℕ) : ℝ) := by
      have : 0 ≤ b := by linarith
      positivity
    have hcomb : (1 / 4 : ℝ) * b * (2 * b + 16) + 1 + (1 / 4 : ℝ) * b * ((K.primeFactors.card - 16 : ℕ) : ℝ) ≤
        (3 * b ^ 2 + 30 * b + 50 + (1 / 4 : ℝ) * b * ((K.primeFactors.card - 16 : ℕ) : ℝ)) * 1 := by linarith
    calc _ ≤ (3 * b ^ 2 + 30 * b + 50 + (1 / 4 : ℝ) * b * ((K.primeFactors.card - 16 : ℕ) : ℝ)) *
              (Real.sqrt (N : ℝ) * Real.exp (-a / 2)) :=
            hcomb.trans (mul_le_mul_of_nonneg_left hfac1 (by nlinarith))
      _ = Real.sqrt (N : ℝ) * ((3 * b ^ 2 + 30 * b + 50) * Real.exp (-a / 2) +
            (1 / 4 : ℝ) * b * ((K.primeFactors.card - 16 : ℕ) : ℝ) * Real.exp (-a / 2)) := by ring
  linarith

theorem quad_progression_error_bound
    (hGRH : CitedPremises.UpstreamGRHPremise)
    {N K d r : ℕ} [NeZero d] (hd_odd : Odd d) (hcop : Nat.Coprime r d) (hK : K ≠ 0) {a b : ℝ}
    (ha42 : 4283 / 100 ≤ a) (haN : a ≤ Real.log (N : ℝ)) (hNb : Real.log (N : ℝ) ≤ b)
    (hdN : Real.log (d : ℝ) ≤ Real.log (N : ℝ)) :
    |smoothedPsiAPCoprime ordQuadKernel (N : ℝ) K d r - ((N : ℝ) / 6) / (Nat.totient d : ℝ)| ≤
      Real.sqrt (N : ℝ) *
        (max (3 / 5 : ℝ) ((50 / 193 : ℝ) * Real.log (d : ℝ) - 115 / 386 +
            (3 / 5 : ℝ) * Real.exp (-Real.log (d : ℝ) / 2)) +
          (3 * b ^ 2 + 30 * b + 50) * Real.exp (-a / 2) +
          (1 / 4 : ℝ) * b * ((K.primeFactors.card - 16 : ℕ) : ℝ) * Real.exp (-a / 2)) := by
  classical
  have hd_pos : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  have hphi_pos : (0 : ℝ) < (Nat.totient d : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hd_pos)
  have hr_unit : IsUnit (r : ZMod d) := (ZMod.isUnit_iff_coprime r d).mpr hcop
  have horth := smoothedPsiAPCoprime_eq_sum_characters hcop ordQuadKernel (N : ℝ) K
  have hsub : ((smoothedPsiAPCoprime ordQuadKernel (N : ℝ) K d r - ((N : ℝ) / 6) / (Nat.totient d : ℝ) : ℝ) : ℂ) =
      (1 / (Nat.totient d : ℂ)) *
        ∑ χ : DirichletCharacter ℂ d, (χ (r : ZMod d))⁻¹ *
          (smoothedPsiCharCoprime ordQuadKernel (N : ℝ) K χ - (if χ = 1 then ((N : ℝ) / 6 : ℂ) else 0)) := by
    have hsplit : ∑ χ : DirichletCharacter ℂ d, (χ (r : ZMod d))⁻¹ *
          (smoothedPsiCharCoprime ordQuadKernel (N : ℝ) K χ - (if χ = 1 then ((N : ℝ) / 6 : ℂ) else 0)) =
        (∑ χ : DirichletCharacter ℂ d, (χ (r : ZMod d))⁻¹ * smoothedPsiCharCoprime ordQuadKernel (N : ℝ) K χ) -
          ((N : ℝ) / 6 : ℂ) := by
      simp_rw [mul_sub]
      rw [Finset.sum_sub_distrib]
      congr 1
      have h1 : ∑ χ : DirichletCharacter ℂ d, (χ (r : ZMod d))⁻¹ * (if χ = 1 then ((N : ℝ) / 6 : ℂ) else 0) =
          ((1 : DirichletCharacter ℂ d) (r : ZMod d))⁻¹ * ((N : ℝ) / 6 : ℂ) := by
        rw [Finset.sum_eq_single 1]
        · simp
        · intro χ _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_univ 1) h
      have h1val : (1 : DirichletCharacter ℂ d) (r : ZMod d) = 1 := MulChar.one_apply hr_unit
      rw [h1, h1val, inv_one, one_mul]
    rw [hsplit]
    push_cast
    rw [horth]
    ring
  have hnorm_le : |smoothedPsiAPCoprime ordQuadKernel (N : ℝ) K d r - ((N : ℝ) / 6) / (Nat.totient d : ℝ)| ≤
      (1 / (Nat.totient d : ℝ)) *
        ∑ χ : DirichletCharacter ℂ d,
          ‖smoothedPsiCharCoprime ordQuadKernel (N : ℝ) K χ - (if χ = 1 then ((N : ℝ) / 6 : ℂ) else 0)‖ := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real, hsub, norm_mul, norm_div, norm_one, Complex.norm_natCast]
    refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun χ _ => ?_)) (by positivity)
    rw [norm_mul, norm_char_inv_eq_one_of_isUnit χ hr_unit, one_mul]
  exact hnorm_le.trans (quad_character_avg_error_bound hGRH hd_odd hK ha42 haN hNb hdN)

theorem quad_progression_error_bound_plain
    (hGRH : CitedPremises.UpstreamGRHPremise)
    {N d r : ℕ} [NeZero d] (hd_odd : Odd d) (hcop : Nat.Coprime r d) {a b : ℝ}
    (ha42 : 4283 / 100 ≤ a) (haN : a ≤ Real.log (N : ℝ)) (hNb : Real.log (N : ℝ) ≤ b)
    (hdN : Real.log (d : ℝ) ≤ Real.log (N : ℝ)) :
    |smoothedPsiAPCoprime ordQuadKernel (N : ℝ) 1 d r - ((N : ℝ) / 6) / (Nat.totient d : ℝ)| ≤
      Real.sqrt (N : ℝ) *
        (max (3 / 5 : ℝ) ((50 / 193 : ℝ) * Real.log (d : ℝ) - 115 / 386 +
            (3 / 5 : ℝ) * Real.exp (-Real.log (d : ℝ) / 2)) +
          (3 * b ^ 2 + 30 * b + 50) * Real.exp (-a / 2)) := by
  have h := quad_progression_error_bound hGRH hd_odd hcop one_ne_zero ha42 haN hNb hdN
  simpa using h

theorem quad_folded_block_char_avg_bound
    (hGRH : CitedPremises.UpstreamGRHPremise)
    {N K q pPower d : ℕ} (hq : q.Prime) (hq2 : 2 < q) (hpP : 1 ≤ pPower)
    [NeZero d] (hcop_qd : Nat.Coprime q d) (hK : K ≠ 0) {lo hi a b : ℝ}
    (hlo_pos : 0 < lo) (hq_lo : Real.exp lo < (q : ℝ)) (hq_hi : (q : ℝ) ≤ Real.exp hi)
    (ha42 : 4283 / 100 ≤ a) (haN : a ≤ Real.log (N : ℝ)) (hNb : Real.log (N : ℝ) ≤ b)
    (hMN : Real.log ((q ^ pPower * d : ℕ) : ℝ) ≤ Real.log (N : ℝ)) :
    let M := q ^ pPower * d
    (1 / (Nat.totient M : ℝ)) *
      ∑ χ : DirichletCharacter ℂ M,
        ‖smoothedPsiCharCoprime ordQuadKernel (N : ℝ) K χ - (if χ = 1 then ((N : ℝ) / 6 : ℂ) else 0)‖ ≤
      Real.sqrt (N : ℝ) *
        (max 0 ((50 / 193 : ℝ) * ((pPower : ℝ) * hi) - 1 / 16 +
            (3 / 5 : ℝ) * Real.exp (-((pPower : ℝ) * lo)) / (1 - Real.exp (-lo))) +
          (50 / 193 : ℝ) * Real.log (d : ℝ) +
          (3 * b ^ 2 + 30 * b + 50) * Real.exp (-a / 2) +
          (1 / 4 : ℝ) * b * ((K.primeFactors.card - 16 : ℕ) : ℝ) * Real.exp (-a / 2)) := by
  classical
  intro M
  have hM_pos : 0 < M := mul_pos (pow_pos hq.pos _) (Nat.pos_of_ne_zero (NeZero.ne d))
  have : NeZero M := ⟨hM_pos.ne'⟩
  have hphi_pos : (0 : ℝ) < (Nat.totient M : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hM_pos)
  have hcard_univ : ((Finset.univ : Finset (DirichletCharacter ℂ M)).card : ℝ) = (Nat.totient M : ℝ) := by
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card,
      DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
  have hper := fun χ : DirichletCharacter ℂ M =>
    quad_primitive_char_error_bound hGRH (N := N) (K := K) (d := M) hK ha42 haN hNb hMN χ
  have hsum := Finset.sum_le_sum fun χ (_ : χ ∈ Finset.univ) => hper χ

  have hlog_M_le : Real.log (M : ℝ) ≤ (pPower : ℝ) * hi + Real.log (d : ℝ) := by
    have hd_posR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
    have hq_posR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq.pos
    have hM_cast : (M : ℝ) = (q : ℝ) ^ pPower * (d : ℝ) := by dsimp [M]; push_cast; rfl
    rw [hM_cast, Real.log_mul (pow_pos hq_posR _).ne' hd_posR.ne', Real.log_pow]
    have hlog_q : Real.log (q : ℝ) ≤ hi := (Real.log_le_iff_le_exp hq_posR).mpr hq_hi
    have hmul := mul_le_mul_of_nonneg_left hlog_q (Nat.cast_nonneg (α := ℝ) pPower)
    linarith
  have hpos_slope : 0 ≤ (50 / 193 : ℝ) * ((pPower : ℝ) * hi) - 1 / 16 + (50 / 193 : ℝ) * Real.log (d : ℝ) := by
    have hq3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (show 3 ≤ q by lia)
    have hexp_hi : (3 : ℝ) ≤ Real.exp hi := hq3.trans hq_hi
    have hhi_ge : (1 : ℝ) ≤ hi := by
      rw [← Real.exp_le_exp]
      have : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
      linarith
    have hpP_R : (1 : ℝ) ≤ (pPower : ℝ) := by exact_mod_cast hpP
    have hlogd_nn : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by exact_mod_cast (NeZero.one_le : 1 ≤ d))
    nlinarith

  have hphi_M_ge : Real.exp ((pPower : ℝ) * lo) * (1 - Real.exp (-lo)) ≤ (Nat.totient M : ℝ) := by
    have hcop_pow : Nat.Coprime (q ^ pPower) d := hcop_qd.pow_left pPower
    have hphi_mul : Nat.totient M = Nat.totient (q ^ pPower) * Nat.totient d :=
      Nat.totient_mul hcop_pow
    have hphi_d : 1 ≤ Nat.totient d := Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
    have hphi_ge : Nat.totient (q ^ pPower) ≤ Nat.totient M := by
      rw [hphi_mul]; exact Nat.le_mul_of_pos_right _ hphi_d
    have hphi_qp : Nat.totient (q ^ pPower) = q ^ (pPower - 1) * (q - 1) :=
      Nat.totient_prime_pow hq (by lia)
    have hq_posR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq.pos
    have hqp_R : (Nat.totient (q ^ pPower) : ℝ) = (q : ℝ) ^ pPower * (1 - (q : ℝ)⁻¹) := by
      rw [hphi_qp]
      have hq1 : 1 ≤ q := hq.one_le
      have hcast : ((q ^ (pPower - 1) * (q - 1) : ℕ) : ℝ) = (q : ℝ) ^ (pPower - 1) * ((q : ℝ) - 1) := by
        rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hq1, Nat.cast_one]
      rw [hcast]
      have hpow_eq : (q : ℝ) ^ pPower = (q : ℝ) ^ (pPower - 1) * (q : ℝ) := by
        rw [← pow_succ, Nat.sub_add_cancel hpP]
      rw [hpow_eq]; field_simp [hq_posR.ne']
    have hpow_lo : Real.exp ((pPower : ℝ) * lo) ≤ (q : ℝ) ^ pPower := by
      rw [Real.exp_nat_mul]
      exact pow_le_pow_left₀ (Real.exp_pos lo).le hq_lo.le pPower
    have hinv_le : (q : ℝ)⁻¹ ≤ Real.exp (-lo) := by
      rw [Real.exp_neg]
      exact inv_anti₀ (Real.exp_pos lo) hq_lo.le
    have h1_sub_pos : 0 < 1 - Real.exp (-lo) := by
      have : Real.exp (-lo) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      linarith
    have h1_sub_le : 1 - Real.exp (-lo) ≤ 1 - (q : ℝ)⁻¹ := by linarith
    have hphi_R : (Nat.totient (q ^ pPower) : ℝ) ≤ (Nat.totient M : ℝ) := by exact_mod_cast hphi_ge
    calc Real.exp ((pPower : ℝ) * lo) * (1 - Real.exp (-lo))
        ≤ (q : ℝ) ^ pPower * (1 - (q : ℝ)⁻¹) :=
          mul_le_mul hpow_lo h1_sub_le h1_sub_pos.le (pow_nonneg hq_posR.le _)
      _ = (Nat.totient (q ^ pPower) : ℝ) := hqp_R.symm
      _ ≤ (Nat.totient M : ℝ) := hphi_R
  have h1_sub_pos : 0 < 1 - Real.exp (-lo) := by
    have : Real.exp (-lo) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    linarith
  have hprinc_term : (3 / 5 : ℝ) / (Nat.totient M : ℝ) ≤
      (3 / 5 : ℝ) * Real.exp (-((pPower : ℝ) * lo)) / (1 - Real.exp (-lo)) := by
    have hdiv := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 3 / 5)
      (mul_pos (Real.exp_pos _) h1_sub_pos) hphi_M_ge
    refine hdiv.trans_eq ?_
    rw [Real.exp_neg ((pPower : ℝ) * lo)]; field_simp [(Real.exp_pos ((pPower : ℝ) * lo)).ne', h1_sub_pos.ne']

  set A : ℝ := (50 / 193 : ℝ) * ((pPower : ℝ) * hi) - 1 / 16 + (50 / 193 : ℝ) * Real.log (d : ℝ)
  set E : ℝ := (3 * b ^ 2 + 30 * b + 50) * Real.exp (-a / 2) +
    (1 / 4 : ℝ) * b * ((K.primeFactors.card - 16 : ℕ) : ℝ) * Real.exp (-a / 2)
  have hterm_chi : ∀ χ : DirichletCharacter ℂ M,
      (if χ = 1 then (3 / 5 : ℝ) - 115 / 386
       else (50 / 193 : ℝ) * Real.log (χ.conductor : ℝ) - 1 / 16) ≤
        (if χ = 1 then (3 / 5 : ℝ) else A) := fun χ => by
    split_ifs
    · norm_num
    · have hc_le : Real.log (χ.conductor : ℝ) ≤ Real.log (M : ℝ) :=
        Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero χ.conductor_ne_zero))
          (by exact_mod_cast Nat.le_of_dvd hM_pos χ.conductor_dvd_level)
      dsimp [A]; linarith
  have hsum_main : (1 / (Nat.totient M : ℝ)) *
      ∑ χ : DirichletCharacter ℂ M, (if χ = 1 then (3 / 5 : ℝ) else A) ≤
      (3 / 5 : ℝ) / (Nat.totient M : ℝ) + A := by
    have hsplit : ∑ χ : DirichletCharacter ℂ M, (if χ = 1 then (3 / 5 : ℝ) else A) =
        (3 / 5 : ℝ) + ((Nat.totient M : ℝ) - 1) * A := by
      have h1 : ∑ χ : DirichletCharacter ℂ M, (if χ = 1 then (3 / 5 : ℝ) else A) =
          ∑ χ : DirichletCharacter ℂ M, (A + if χ = 1 then (3 / 5 : ℝ) - A else 0) :=
        Finset.sum_congr rfl fun χ _ => by split_ifs <;> ring
      rw [h1, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hcard_univ]
      have hite : ∑ χ : DirichletCharacter ℂ M, (if χ = 1 then (3 / 5 : ℝ) - A else 0) = (3 / 5 : ℝ) - A := by simp
      rw [hite]; ring
    rw [hsplit]
    have heq : (1 / (Nat.totient M : ℝ)) * ((3 / 5 : ℝ) + ((Nat.totient M : ℝ) - 1) * A) =
        (3 / 5 : ℝ) / (Nat.totient M : ℝ) + A - A / (Nat.totient M : ℝ) := by
      field_simp [hphi_pos.ne']; ring
    rw [heq]
    have hnn : 0 ≤ A / (Nat.totient M : ℝ) := div_nonneg hpos_slope hphi_pos.le
    linarith
  have hsum_bd : (1 / (Nat.totient M : ℝ)) *
      ∑ χ : DirichletCharacter ℂ M,
        ‖smoothedPsiCharCoprime ordQuadKernel (N : ℝ) K χ - (if χ = 1 then ((N : ℝ) / 6 : ℂ) else 0)‖ ≤
      Real.sqrt (N : ℝ) * (((3 / 5 : ℝ) / (Nat.totient M : ℝ) + A) + E) := by
    have hle1 : ∑ χ : DirichletCharacter ℂ M,
          ‖smoothedPsiCharCoprime ordQuadKernel (N : ℝ) K χ - (if χ = 1 then ((N : ℝ) / 6 : ℂ) else 0)‖ ≤
        Real.sqrt (N : ℝ) * ((∑ χ : DirichletCharacter ℂ M, (if χ = 1 then (3 / 5 : ℝ) else A)) +
          (Nat.totient M : ℝ) * E) := by
      refine hsum.trans ?_
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
      have hrewrite : ∑ χ : DirichletCharacter ℂ M,
            ((if χ = 1 then (3 / 5 : ℝ) - 115 / 386
              else (50 / 193 : ℝ) * Real.log (χ.conductor : ℝ) - 1 / 16) + E) =
          (∑ χ : DirichletCharacter ℂ M,
            if χ = 1 then (3 / 5 : ℝ) - 115 / 386
            else (50 / 193 : ℝ) * Real.log (χ.conductor : ℝ) - 1 / 16) + (Nat.totient M : ℝ) * E := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hcard_univ]
      have hreg : ∑ χ : DirichletCharacter ℂ M,
            ((if χ = 1 then (3 / 5 : ℝ) - 115 / 386
              else (50 / 193 : ℝ) * Real.log (χ.conductor : ℝ) - 1 / 16) +
              (3 * b ^ 2 + 30 * b + 50) * Real.exp (-a / 2) +
              (1 / 4 : ℝ) * b * ((K.primeFactors.card - 16 : ℕ) : ℝ) * Real.exp (-a / 2)) =
          ∑ χ : DirichletCharacter ℂ M,
            ((if χ = 1 then (3 / 5 : ℝ) - 115 / 386
              else (50 / 193 : ℝ) * Real.log (χ.conductor : ℝ) - 1 / 16) + E) :=
        Finset.sum_congr rfl fun χ _ => by dsimp [E]; ring
      rw [hreg, hrewrite]
      linarith [Finset.sum_le_sum fun χ (_ : χ ∈ Finset.univ) => hterm_chi χ]
    have hmul := mul_le_mul_of_nonneg_left hle1 (by positivity : 0 ≤ 1 / (Nat.totient M : ℝ))
    have hdist : (1 / (Nat.totient M : ℝ)) *
        (Real.sqrt (N : ℝ) * ((∑ χ : DirichletCharacter ℂ M, (if χ = 1 then (3 / 5 : ℝ) else A)) +
          (Nat.totient M : ℝ) * E)) =
        Real.sqrt (N : ℝ) * ((1 / (Nat.totient M : ℝ)) *
          (∑ χ : DirichletCharacter ℂ M, (if χ = 1 then (3 / 5 : ℝ) else A)) + E) := by
      field_simp [hphi_pos.ne']
    rw [hdist] at hmul
    exact hmul.trans (mul_le_mul_of_nonneg_left (by linarith) (Real.sqrt_nonneg _))
  refine hsum_bd.trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
  have hmax := le_max_right (0 : ℝ) ((50 / 193 : ℝ) * ((pPower : ℝ) * hi) - 1 / 16 +
    (3 / 5 : ℝ) * Real.exp (-((pPower : ℝ) * lo)) / (1 - Real.exp (-lo)))
  dsimp [A, E] at hmax ⊢
  linarith

theorem linear_character_avg_error_bound
    (hGRH : CitedPremises.UpstreamGRHPremise)
    {N K M : ℕ} [NeZero M] (hM_odd : Odd M) (hK : K ≠ 0)
    (hLN42 : 4283 / 100 ≤ Real.log (N : ℝ))
    (hMN : Real.log (M : ℝ) ≤ Real.log (N : ℝ)) :
    (1 / (Nat.totient M : ℝ)) *
      ∑ χ : DirichletCharacter ℂ M,
        ‖smoothedPsiCharCoprime cesaroKernel (N : ℝ) K χ - (if χ = 1 then ((N : ℝ) / 2 : ℂ) else 0)‖ ≤
      Real.sqrt (N : ℝ) * (max (3127 / 500 : ℝ) ((43 / 80 : ℝ) * Real.log (M : ℝ)) + Real.log (N : ℝ) / 800) +
        Real.log (N : ℝ) * ((K.primeFactors.card - 16 : ℕ) : ℝ) := by
  classical
  have hPrimLine := CitedPremises.upstreamGRH_iff_primitiveDirichletLZerosOnLine.mp hGRH
  have hRH := CitedPremises.upstreamGRH_imp_riemannZetaZerosOnLine hGRH
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by
    by_contra hlt; push Not at hlt
    rcases eq_or_ne N 0 with rfl | hN0
    · simp at hLN42; linarith
    · have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hN0)
      linarith
  have hN_pos : 0 < N := by exact_mod_cast (show (0 : ℝ) < (N : ℝ) by linarith)
  have hN_posR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hM_pos : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
  have hphi_pos : (0 : ℝ) < (Nat.totient M : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hM_pos)
  have hcard_univ : ((Finset.univ : Finset (DirichletCharacter ℂ M)).card : ℝ) = (Nat.totient M : ℝ) := by
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card,
      DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
  have htail_le : (6 * Real.log (N : ℝ) + 480) * (N : ℝ) ^ (1 / 4 : ℝ) ≤
      Real.sqrt (N : ℝ) * (Real.log (N : ℝ) / 1600) := by
    rw [nat_rpow_quarter_eq_sqrt_mul_exp hN_pos]
    have h := lin_tail_le_div_1600 hLN42
    calc (6 * Real.log (N : ℝ) + 480) * (Real.sqrt (N : ℝ) * Real.exp (-Real.log (N : ℝ) / 4))
        = Real.sqrt (N : ℝ) * ((6 * Real.log (N : ℝ) + 480) * Real.exp (-Real.log (N : ℝ) / 4)) := by ring
      _ ≤ Real.sqrt (N : ℝ) * (Real.log (N : ℝ) / 1600) := mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _)
  have hchains_le : Real.log (N : ℝ) * (2 * Real.log (N : ℝ) + 16) ≤
      Real.sqrt (N : ℝ) * (Real.log (N : ℝ) / 1600) := by
    have h := lin_chains_le_div_1600 hLN42
    have hsqrt_eq : Real.exp (Real.log (N : ℝ) / 2) = Real.sqrt (N : ℝ) := by
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hN_posR]; congr 1; ring
    rw [hsqrt_eq] at h; linarith
  have hcard_K : (K.primeFactors.card : ℝ) ≤ 16 + ((K.primeFactors.card - 16 : ℕ) : ℝ) := by
    have : K.primeFactors.card ≤ 16 + (K.primeFactors.card - 16) := by lia
    exact_mod_cast this
  have hcard_M : (M.primeFactors.card : ℝ) ≤ 2 * Real.log (N : ℝ) :=
    (primeFactors_card_le_two_mul_log hM_pos).trans (by linarith)
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hper_ex : ∀ χ : DirichletCharacter ℂ M,
      ∃ S : Finset ℂ,
        (∀ ρ ∈ S, ρ.re = 1 / 2 ∧ primitiveLFunction χ ρ = 0) ∧
        ‖smoothedPsiCharCoprime cesaroKernel (N : ℝ) K χ - (if χ = 1 then ((N : ℝ) / 2 : ℂ) else 0)‖ ≤
          (∑ ρ ∈ S, (analyticOrderNatAt (primitiveLFunction χ) ρ : ℝ) / ‖ρ * (ρ + 1)‖) * Real.sqrt (N : ℝ) +
            Real.sqrt (N : ℝ) * (Real.log (N : ℝ) / 800) +
            Real.log (N : ℝ) * ((K.primeFactors.card - 16 : ℕ) : ℝ) + ε := by
    intro χ
    have hchain := norm_smoothedPsiCharCoprime_sub_primitive_le
      cesaroKernel_nonneg cesaroKernel_le_one hN1 hK χ
    have hcard_union : ((K.primeFactors ∪ M.primeFactors).card : ℝ) ≤
        (K.primeFactors.card : ℝ) + (M.primeFactors.card : ℝ) := by
      exact_mod_cast Finset.card_union_le K.primeFactors M.primeFactors
    have hchain_le : ‖smoothedPsiCharCoprime cesaroKernel (N : ℝ) K χ -
          smoothedPsiChar cesaroKernel (N : ℝ) χ.primitiveCharacter‖ ≤
        Real.sqrt (N : ℝ) * (Real.log (N : ℝ) / 1600) +
          Real.log (N : ℝ) * ((K.primeFactors.card - 16 : ℕ) : ℝ) := by
      have h1 : 1 * Real.log (N : ℝ) * ((K.primeFactors ∪ M.primeFactors).card : ℝ) ≤
          Real.log (N : ℝ) * (2 * Real.log (N : ℝ) + 16 + ((K.primeFactors.card - 16 : ℕ) : ℝ)) := by
        rw [one_mul]
        exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      linarith
    by_cases hχ1 : χ = 1
    · subst hχ1
      obtain ⟨S, hS, hbd⟩ := abs_smoothedPsiAll_cesaro_sub_half_le_zeroSum hRH hN_posR hε
      have hL1 : primitiveLFunction (1 : DirichletCharacter ℂ M) = riemannZeta :=
        primitiveLFunction_one_eq_riemannZeta
      refine ⟨S, fun ρ hρ => by simpa [hL1] using hS ρ hρ, ?_⟩
      rw [hL1]; simp only [↓reduceIte]
      have hprim_all := smoothedPsiChar_primitive_one_eq_all (d := M) cesaroKernel (N : ℝ)
      have htri := norm_add_le
        (smoothedPsiCharCoprime cesaroKernel (N : ℝ) K (1 : DirichletCharacter ℂ M) -
          smoothedPsiChar cesaroKernel (N : ℝ) (1 : DirichletCharacter ℂ M).primitiveCharacter)
        (smoothedPsiChar cesaroKernel (N : ℝ) (1 : DirichletCharacter ℂ M).primitiveCharacter - ((N : ℝ) / 2 : ℂ))
      rw [sub_add_sub_cancel] at htri
      have hcast : smoothedPsiChar cesaroKernel (N : ℝ) (1 : DirichletCharacter ℂ M).primitiveCharacter - ((N : ℝ) / 2 : ℂ) =
          ((smoothedPsiAll cesaroKernel (N : ℝ) - (N : ℝ) / 2 : ℝ) : ℂ) := by
        rw [hprim_all]; push_cast; ring
      rw [hcast, Complex.norm_real, Real.norm_eq_abs] at htri
      have h480 : 480 * (N : ℝ) ^ (1 / 4 : ℝ) ≤ Real.sqrt (N : ℝ) * (Real.log (N : ℝ) / 1600) := by
        have : 0 ≤ 6 * Real.log (N : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) := by positivity
        linarith
      linarith
    · have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
      have hψ_ne1 : χ.primitiveCharacter ≠ 1 := fun h1 => by
        have hc1 : χ.conductor = 1 := by
          have := congrArg DirichletCharacter.conductor h1
          rw [χ.primitiveCharacter_isPrimitive, DirichletCharacter.conductor_one] at this; exact this
        exact hχ1 ((DirichletCharacter.eq_one_iff_conductor_eq_one).mpr hc1)
      obtain ⟨S, hS, hbd⟩ := norm_smoothedPsiChar_cesaro_le_zeroSum
        χ.primitiveCharacter χ.primitiveCharacter_isPrimitive hψ_ne1 hPrimLine hN_posR hε
      refine ⟨S, hS, ?_⟩
      simp only [hχ1, ↓reduceIte, sub_zero]
      have htri := norm_add_le
        (smoothedPsiCharCoprime cesaroKernel (N : ℝ) K χ -
          smoothedPsiChar cesaroKernel (N : ℝ) χ.primitiveCharacter)
        (smoothedPsiChar cesaroKernel (N : ℝ) χ.primitiveCharacter)
      rw [sub_add_cancel] at htri
      have hcond_le : Real.log (χ.conductor : ℝ) ≤ Real.log (N : ℝ) :=
        (Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero χ.conductor_ne_zero))
          (by exact_mod_cast Nat.le_of_dvd hM_pos χ.conductor_dvd_level)).trans hMN
      have htail_cond : (6 * Real.log (χ.conductor : ℝ) + 450) * (N : ℝ) ^ (1 / 4 : ℝ) ≤
          Real.sqrt (N : ℝ) * (Real.log (N : ℝ) / 1600) :=
        (mul_le_mul_of_nonneg_right (by linarith) (by positivity)).trans htail_le
      change _ ≤ (∑ ρ ∈ S, (analyticOrderNatAt (DirichletCharacter.LFunction χ.primitiveCharacter) ρ : ℝ) /
        ‖ρ * (ρ + 1)‖) * Real.sqrt (N : ℝ) + _ + _ + ε
      linarith
  let S : DirichletCharacter ℂ M → Finset ℂ := fun χ => Classical.choose (hper_ex χ)
  have hS_crit : ∀ χ : DirichletCharacter ℂ M, ∀ ρ ∈ S χ, ρ.re = 1 / 2 ∧ primitiveLFunction χ ρ = 0 :=
    fun χ => (Classical.choose_spec (hper_ex χ)).1
  have hS_bd : ∀ χ : DirichletCharacter ℂ M,
      ‖smoothedPsiCharCoprime cesaroKernel (N : ℝ) K χ - (if χ = 1 then ((N : ℝ) / 2 : ℂ) else 0)‖ ≤
        (∑ ρ ∈ S χ, (analyticOrderNatAt (primitiveLFunction χ) ρ : ℝ) / ‖ρ * (ρ + 1)‖) * Real.sqrt (N : ℝ) +
          (Real.sqrt (N : ℝ) * (Real.log (N : ℝ) / 800) +
            Real.log (N : ℝ) * ((K.primeFactors.card - 16 : ℕ) : ℝ)) + ε := fun χ => by
    linarith [(Classical.choose_spec (hper_ex χ)).2]
  have hsum := Finset.sum_le_sum fun χ (_ : χ ∈ Finset.univ) => hS_bd χ
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
    Finset.sum_const, nsmul_eq_mul, Finset.sum_const, nsmul_eq_mul, hcard_univ] at hsum
  have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 1 / (Nat.totient M : ℝ))
  have havg_simp : (1 / (Nat.totient M : ℝ)) *
      (((∑ χ : DirichletCharacter ℂ M, ∑ ρ ∈ S χ,
          (analyticOrderNatAt (primitiveLFunction χ) ρ : ℝ) / ‖ρ * (ρ + 1)‖) * Real.sqrt (N : ℝ)) +
        (Nat.totient M : ℝ) * (Real.sqrt (N : ℝ) * (Real.log (N : ℝ) / 800) +
          Real.log (N : ℝ) * ((K.primeFactors.card - 16 : ℕ) : ℝ)) +
        (Nat.totient M : ℝ) * ε) =
      ((1 / (Nat.totient M : ℝ)) *
        ∑ χ : DirichletCharacter ℂ M, ∑ ρ ∈ S χ,
          (analyticOrderNatAt (primitiveLFunction χ) ρ : ℝ) / ‖ρ * (ρ + 1)‖) * Real.sqrt (N : ℝ) +
      (Real.sqrt (N : ℝ) * (Real.log (N : ℝ) / 800) +
        Real.log (N : ℝ) * ((K.primeFactors.card - 16 : ℕ) : ℝ)) + ε := by
    field_simp [hphi_pos.ne']
  rw [havg_simp] at hmul
  have hz_avg := lin_zero_sum_avg_bound_odd hGRH hM_odd S hS_crit
  have hz_mul := mul_le_mul_of_nonneg_right hz_avg (Real.sqrt_nonneg (N : ℝ))
  linarith

theorem linear_progression_error_bound
    (hGRH : CitedPremises.UpstreamGRHPremise)
    {N K d r : ℕ} [NeZero d] (hd_odd : Odd d) (hcop : Nat.Coprime r d) (hK : K ≠ 0)
    (hLN42 : 4283 / 100 ≤ Real.log (N : ℝ))
    (hdN : Real.log (d : ℝ) ≤ Real.log (N : ℝ)) :
    |smoothedPsiAPCoprime cesaroKernel (N : ℝ) K d r - ((N : ℝ) / 2) / (Nat.totient d : ℝ)| ≤
      Real.sqrt (N : ℝ) * (max (3127 / 500 : ℝ) ((43 / 80 : ℝ) * Real.log (d : ℝ)) + Real.log (N : ℝ) / 800) +
        Real.log (N : ℝ) * ((K.primeFactors.card - 16 : ℕ) : ℝ) := by
  classical
  have hd_pos : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  have hphi_pos : (0 : ℝ) < (Nat.totient d : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hd_pos)
  have hr_unit : IsUnit (r : ZMod d) := (ZMod.isUnit_iff_coprime r d).mpr hcop
  have horth := smoothedPsiAPCoprime_eq_sum_characters hcop cesaroKernel (N : ℝ) K
  have hsub : ((smoothedPsiAPCoprime cesaroKernel (N : ℝ) K d r - ((N : ℝ) / 2) / (Nat.totient d : ℝ) : ℝ) : ℂ) =
      (1 / (Nat.totient d : ℂ)) *
        ∑ χ : DirichletCharacter ℂ d, (χ (r : ZMod d))⁻¹ *
          (smoothedPsiCharCoprime cesaroKernel (N : ℝ) K χ - (if χ = 1 then ((N : ℝ) / 2 : ℂ) else 0)) := by
    have hsplit : ∑ χ : DirichletCharacter ℂ d, (χ (r : ZMod d))⁻¹ *
          (smoothedPsiCharCoprime cesaroKernel (N : ℝ) K χ - (if χ = 1 then ((N : ℝ) / 2 : ℂ) else 0)) =
        (∑ χ : DirichletCharacter ℂ d, (χ (r : ZMod d))⁻¹ * smoothedPsiCharCoprime cesaroKernel (N : ℝ) K χ) -
          ((N : ℝ) / 2 : ℂ) := by
      simp_rw [mul_sub]
      rw [Finset.sum_sub_distrib]
      congr 1
      have h1 : ∑ χ : DirichletCharacter ℂ d, (χ (r : ZMod d))⁻¹ * (if χ = 1 then ((N : ℝ) / 2 : ℂ) else 0) =
          ((1 : DirichletCharacter ℂ d) (r : ZMod d))⁻¹ * ((N : ℝ) / 2 : ℂ) := by
        rw [Finset.sum_eq_single 1]
        · simp
        · intro χ _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_univ 1) h
      have h1val : (1 : DirichletCharacter ℂ d) (r : ZMod d) = 1 := MulChar.one_apply hr_unit
      rw [h1, h1val, inv_one, one_mul]
    rw [hsplit]
    push_cast
    rw [horth]
    ring
  have hnorm_le : |smoothedPsiAPCoprime cesaroKernel (N : ℝ) K d r - ((N : ℝ) / 2) / (Nat.totient d : ℝ)| ≤
      (1 / (Nat.totient d : ℝ)) *
        ∑ χ : DirichletCharacter ℂ d,
          ‖smoothedPsiCharCoprime cesaroKernel (N : ℝ) K χ - (if χ = 1 then ((N : ℝ) / 2 : ℂ) else 0)‖ := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real, hsub, norm_mul, norm_div, norm_one, Complex.norm_natCast]
    refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun χ _ => ?_)) (by positivity)
    rw [norm_mul, norm_char_inv_eq_one_of_isUnit χ hr_unit, one_mul]
  exact hnorm_le.trans (linear_character_avg_error_bound hGRH hd_odd hK hLN42 hdN)

theorem linear_progression_error_bound_plain
    (hGRH : CitedPremises.UpstreamGRHPremise)
    {N d r : ℕ} [NeZero d] (hd_odd : Odd d) (hcop : Nat.Coprime r d)
    (hLN42 : 4283 / 100 ≤ Real.log (N : ℝ))
    (hdN : Real.log (d : ℝ) ≤ Real.log (N : ℝ)) :
    |smoothedPsiAPCoprime cesaroKernel (N : ℝ) 1 d r - ((N : ℝ) / 2) / (Nat.totient d : ℝ)| ≤
      Real.sqrt (N : ℝ) * (max (3127 / 500 : ℝ) ((43 / 80 : ℝ) * Real.log (d : ℝ)) + Real.log (N : ℝ) / 800) := by
  have h := linear_progression_error_bound hGRH hd_odd hcop one_ne_zero hLN42 hdN
  simpa using h

end

end

end BuchstabSwitchingK2.FiniteSlabs
