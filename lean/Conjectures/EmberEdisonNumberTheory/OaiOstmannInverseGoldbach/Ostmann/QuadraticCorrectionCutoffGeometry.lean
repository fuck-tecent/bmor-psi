import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SelectedNonanchorWitness
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.PopulatedKernelSelection
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.FallingFactorialError
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SelectedAnchorBudget
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.QuadraticPrimitivePoisson
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.QuadraticFresnelEvaluation
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.QuadraticSmallKernelPoisson
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.QuadraticUnitRoot

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/CommonCenterProbability.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

theorem pow_le_twice_descFactorial (J k : ℕ) (hk : 1 ≤ k) (hsize : 2 * k ^ 2 ≤ J) :
    J ^ k ≤ 2 * J.descFactorial k := by
  have hJ : 1 ≤ J := by nlinarith
  have hp : J ^ k = J * J ^ (k - 1) := by rw [← pow_succ', Nat.sub_add_cancel hk]
  have hb := pow_le_descFactorial_add J hJ k
  have hloss := Nat.mul_le_mul_right (J ^ (k - 1)) hsize
  nlinarith


theorem exists_commonCenter_of_lift_probability (P : Finset ℕ)
    (t : ℕ → ℤ) (k d K H Z Amax : ℕ) (hd : d ≤ k + 1)
    (A V ρ : ℝ) (hA : 0 < A) (hV : 0 < V) (hρ : 0 < ρ)
    (hZ : 0 < Z) (hAmax : 0 < Amax)
    (hprime : ∀ p ∈ P, p.Prime) (hap : ∀ p ∈ P, Amax < p)
    (hmin : ∀ p ∈ P, Z ≤ p) (hlog : ∀ p ∈ P, V ≤ Real.log (p : ℝ))
    (hbudget : Real.log (2 * (H : ℝ)) < (K + 1 : ℕ) * V)
    (hsmall : 2 * K * (P.card : ℝ) ≤ A ^ 2)
    (hsize : 2 * (k + 1) ^ 2 ≤ P.card)
    (hprob : ρ ≤ (Fintype.card (Fin (k + 1) ↪ P) : ℝ)⁻¹ *
      (tupleLiftFamily P (k + 1) Amax H t).card)
    (hdiscard : A ^ d * liftMomentUpper P.card (k + 1 - d) H Z ≤
      ρ * (P.card : ℝ) ^ (k + 1) / (4 * Amax)) :
    ∃ a ∈ Finset.Icc 1 Amax,
      ∃ n ∈ Finset.Ico (-(H : ℤ)) (H + 1), ∃ h : ℤ, ∃ m : ℕ,
        0 < m ∧ m ≤ Amax ∧ h.natAbs.Coprime m ∧ |h| ≤ |n| ∧
        A ≤ ((matchingPrimes P a t n).card : ℝ) ∧
        ρ * (P.card : ℝ) ^ (k + 1) / (4 * Amax) ≤
          2 * P.card * ((matchingPrimes P a t n).card : ℝ) ^ k ∧
        ∀ (p : ℕ) (hp : p ∈ matchingPrimes P a t n),
          let _ : Fact p.Prime := ⟨hprime p (Finset.mem_filter.mp hp).1⟩
          (t p : ZMod p) = (h : ZMod p) / (m : ZMod p) := by
  have hJ : 0 < P.card := by nlinarith
  have hJr : 0 < (P.card : ℝ) := by exact_mod_cast hJ
  have hAr : 0 < (Amax : ℝ) := by exact_mod_cast hAmax
  have hhalf : (P.card : ℝ) ^ (k + 1) ≤ 2 * (P.card.descFactorial (k + 1) : ℝ) := by
    exact_mod_cast pow_le_twice_descFactorial P.card (k + 1) (by omega) hsize
  have hcount : ρ * (P.card.descFactorial (k + 1) : ℝ) ≤
      (tupleLiftFamily P (k + 1) Amax H t).card := by
    rw [Fintype.card_embedding_eq, Fintype.card_coe, Fintype.card_fin] at hprob
    have hfac : (0 : ℝ) < P.card.descFactorial (k + 1) := by nlinarith [pow_pos hJr (k + 1)]
    have hh := (le_inv_mul_iff₀ hfac).mp hprob
    nlinarith
  have hcount' : ρ * (P.card : ℝ) ^ (k + 1) / (2 * Amax) ≤
      ((tupleLiftFamily P (k + 1) Amax H t).card : ℝ) / Amax := by
    apply (div_le_div_iff₀ (by positivity : (0 : ℝ) < 2 * Amax) hAr).mpr
    nlinarith [mul_le_mul_of_nonneg_left hhalf hρ.le]
  have hratio : ρ * (P.card : ℝ) ^ (k + 1) / (2 * Amax) =
      2 * (ρ * (P.card : ℝ) ^ (k + 1) / (4 * Amax)) := by ring
  rw [hratio] at hcount'
  have hpositive : 0 < ((tupleLiftFamily P (k + 1) Amax H t).card : ℝ) / Amax -
      A ^ d * liftMomentUpper P.card (k + 1 - d) H Z := by
    have hpos : 0 < ρ * (P.card : ℝ) ^ (k + 1) / (4 * Amax) := by positivity
    linarith
  obtain ⟨a, ha, n, hn, h, m, hm, hma, hcop, hbound, hlarge, hmoment, hcenters⟩ :=
    exists_commonCenter_of_bounded_denominators P t k d K H Z Amax hd A V
      hA hV hZ hAmax hprime hap hmin hlog hbudget hsmall
      (tupleLiftFamily P (k + 1) Amax H t)
      (fun e he => (Finset.mem_filter.mp he).2) hpositive
  refine ⟨a, ha, n, hn, h, m, hm, hma, hcop, hbound, hlarge, ?_, hcenters⟩
  linarith

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/CommonCenterDiscard.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Filter


theorem liftMomentUpper_le_scaled (T : ℝ) (J r H Z : ℕ)
    (hT : 0 ≤ T)
    (hZ : Real.exp T / 2 ≤ (Z : ℝ))
    (hH : (H : ℝ) ≤ 2 * Real.exp ((r - 10 : ℕ) * T + T / 5)) :
    liftMomentUpper J (r - 10) H Z ≤
      6 * (2 : ℝ) ^ r * Real.exp (T / 5) * (J : ℝ) ^ (r - 10) := by
  have hZpos : (0 : ℝ) < Z := lt_of_lt_of_le (by positivity) hZ
  have hZpow := pow_le_pow_left₀ (by positivity : 0 ≤ Real.exp T / 2) hZ (r - 10)
  have heq : (Real.exp T / 2) ^ (r - 10) *
      ((2 : ℝ) ^ (r - 10) * Real.exp (T / 5)) =
      Real.exp ((r - 10 : ℕ) * T + T / 5) := by
    rw [div_pow, ← mul_assoc, div_mul_cancel₀ _ (by positivity : (2 : ℝ) ^ (r - 10) ≠ 0),
      ← Real.exp_nat_mul, ← Real.exp_add]
  have hexp : 1 ≤ Real.exp ((r - 10 : ℕ) * T + T / 5) :=
    Real.one_le_exp (by positivity)
  have hratio : (2 * (H : ℝ) + 1) / (Z : ℝ) ^ (r - 10) ≤
      5 * (2 : ℝ) ^ (r - 10) * Real.exp (T / 5) := by
    apply (div_le_iff₀ (pow_pos hZpos _)).mpr
    have hh := mul_le_mul_of_nonneg_right hZpow
      (show 0 ≤ (2 : ℝ) ^ (r - 10) * Real.exp (T / 5) by positivity)
    rw [heq] at hh
    nlinarith only [hH, hexp, hh]
  have hpow : (2 : ℝ) ^ (r - 10) ≤ (2 : ℝ) ^ r :=
    pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)
  have hone : (1 : ℝ) ≤ (2 : ℝ) ^ r * Real.exp (T / 5) := by
    have hp : (1 : ℝ) ≤ (2 : ℝ) ^ r := one_le_pow₀ (by norm_num)
    have he : (1 : ℝ) ≤ Real.exp (T / 5) := Real.one_le_exp (by positivity)
    nlinarith
  have hterm : (2 * (H : ℝ) + 1) / (Z : ℝ) ^ (r - 10) + 1 ≤
      6 * (2 : ℝ) ^ r * Real.exp (T / 5) := by
    have hh := mul_le_mul_of_nonneg_right hpow (Real.exp_nonneg (T / 5))
    nlinarith only [hratio, hone, hh]
  have hd : (J.descFactorial (r - 10) : ℝ) ≤ (J : ℝ) ^ (r - 10) := by
    exact_mod_cast Nat.descFactorial_le_pow J (r - 10)
  unfold liftMomentUpper
  exact (mul_le_mul hd hterm (by positivity) (by positivity)).trans_eq (by ring)


theorem eventual_commonCenter_population_budget (Cpop : ℝ) (hCpop : 500 ≤ Cpop) :
    ∀ᶠ T : ℝ in atTop, ∀ (J r : ℕ),
      Real.exp T ≤ Cpop * T * J → (2 : ℝ) ^ r ≤ Real.exp (T / 10) →
      48 * (2 : ℝ) ^ r * Real.exp (33 * T / 5) ≤ (J : ℝ) ^ 10 := by
  have hCpop0 : 0 < Cpop := by linarith
  have hp := ((isLittleO_pow_exp_pos_mul_atTop 10 (show (0 : ℝ) < 1 by norm_num)).const_mul_left
    (48 * Cpop ^ 10)).bound (show (0 : ℝ) < 1 by norm_num)
  filter_upwards [hp, eventually_ge_atTop (1 : ℝ)] with T hpoly hT J r hJ hr
  have hTpos : 0 < T := by linarith
  have hp' : 48 * (Cpop * T) ^ 10 ≤ Real.exp T := by
    have hh : (48 * Cpop ^ 10) * T ^ 10 ≤ Real.exp T := by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (by positivity :
        0 ≤ (48 * Cpop ^ 10) * T ^ 10), abs_of_pos (Real.exp_pos _),
        one_mul] using hpoly
    nlinarith only [hh]
  have hten := pow_le_pow_left₀ (Real.exp_nonneg T) hJ 10
  have hc : (48 * (2 : ℝ) ^ r * Real.exp (33 * T / 5)) * (Cpop * T) ^ 10 ≤
      (J : ℝ) ^ 10 * (Cpop * T) ^ 10 := by
    calc
      _ = (48 * (Cpop * T) ^ 10) * (2 : ℝ) ^ r * Real.exp (33 * T / 5) := by ring
      _ ≤ Real.exp T * Real.exp (T / 10) * Real.exp (33 * T / 5) := by gcongr
      _ = Real.exp (77 * T / 10) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (10 * T) := Real.exp_le_exp.mpr (by linarith)
      _ ≤ _ := by
        rw [← Real.exp_nat_mul, show (Cpop * T * J) ^ 10 =
          (J : ℝ) ^ 10 * (Cpop * T) ^ 10 by ring] at hten
        exact hten
  exact (mul_le_mul_iff_left₀ (show 0 < (Cpop * T) ^ 10 by positivity)).mp hc

theorem eventual_commonCenter_discard_budget (Cpop : ℝ) (hCpop : 500 ≤ Cpop) :
    ∀ᶠ T : ℝ in atTop, ∀ (J r H Z Amax : ℕ) (K : ℝ),
      10 ≤ r → K ≤ T → 0 < Amax →
      Real.exp T ≤ Cpop * T * J → (2 : ℝ) ^ r ≤ Real.exp (T / 10) →
      Real.exp T / 2 ≤ (Z : ℝ) →
      (H : ℝ) ≤ 2 * Real.exp ((r - 10 : ℕ) * T + T / 5) →
      (Amax : ℝ) ≤ 2 * Real.exp (T / 5) →
      Real.exp (3 * T / 5) ^ 10 * liftMomentUpper J (r - 10) H Z ≤
        Real.exp (-K / 5) * (J : ℝ) ^ r / (4 * Amax) := by
  filter_upwards [eventual_commonCenter_population_budget Cpop hCpop, eventually_ge_atTop (0 : ℝ)]
    with T hpop hT J r H Z Amax K hr hK hA hJ hpow hZ hH hAU
  have hAr : (0 : ℝ) < Amax := by exact_mod_cast hA
  have hnum := hpop J r hJ hpow
  have hlift := liftMomentUpper_le_scaled T J r H Z hT hZ hH
  have he : Real.exp (32 * T / 5) ≤ Real.exp (-K / 5) * Real.exp (33 * T / 5) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  have hnum' : 48 * (2 : ℝ) ^ r * Real.exp (32 * T / 5) ≤
      Real.exp (-K / 5) * (J : ℝ) ^ 10 := by
    calc
      _ ≤ 48 * (2 : ℝ) ^ r * (Real.exp (-K / 5) * Real.exp (33 * T / 5)) := by gcongr
      _ = Real.exp (-K / 5) * (48 * (2 : ℝ) ^ r * Real.exp (33 * T / 5)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hnum (Real.exp_nonneg _)
  apply (le_div_iff₀ (show (0 : ℝ) < 4 * Amax by positivity)).mpr
  calc
    _ ≤ Real.exp (3 * T / 5) ^ 10 *
        (6 * (2 : ℝ) ^ r * Real.exp (T / 5) * (J : ℝ) ^ (r - 10)) *
        (4 * (2 * Real.exp (T / 5))) := by
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_left hlift (by positivity)
      · exact mul_le_mul_of_nonneg_left hAU (by norm_num)
      · positivity
      · positivity
    _ = (48 * (2 : ℝ) ^ r * Real.exp (32 * T / 5)) * (J : ℝ) ^ (r - 10) := by
      rw [← Real.exp_nat_mul]
      norm_num only [Nat.cast_ofNat]
      have hex : Real.exp ((10 : ℝ) * (3 * T / 5)) * Real.exp (T / 5) * Real.exp (T / 5) =
          Real.exp (32 * T / 5) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      calc
        _ = 48 * (2 : ℝ) ^ r *
            (Real.exp ((10 : ℝ) * (3 * T / 5)) * Real.exp (T / 5) * Real.exp (T / 5)) *
              (J : ℝ) ^ (r - 10) := by ring
        _ = _ := by rw [hex]
    _ ≤ (Real.exp (-K / 5) * (J : ℝ) ^ 10) * (J : ℝ) ^ (r - 10) := by gcongr
    _ = Real.exp (-K / 5) * (J : ℝ) ^ r := by
      rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hr]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/CommonCenterScale.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Filter

theorem commonCenter_log_budget (T : ℝ) (r H : ℕ)
    (hT : 1 ≤ T) (hr : 10 ≤ r)
    (hH : (H : ℝ) ≤ 2 * Real.exp ((r - 10 : ℕ) * T + T / 5)) :
    Real.log (2 * (H : ℝ)) < ((r + 1 : ℕ) : ℝ) * T := by
  have hr' : ((r - 10 : ℕ) : ℝ) = r - 10 := by
    rw [Nat.cast_sub hr]; norm_num
  by_cases hHz : H = 0
  · subst H
    simp only [Nat.cast_zero, mul_zero, Real.log_zero]
    positivity
  have hHpos : (0 : ℝ) < H := by exact_mod_cast Nat.pos_of_ne_zero hHz
  apply (Real.log_lt_iff_lt_exp (by positivity : 0 < 2 * (H : ℝ))).mpr
  have hf : (4 : ℝ) < Real.exp (54 * T / 5) := by
    linarith [Real.add_one_le_exp (54 * T / 5)]
  calc
    _ ≤ 4 * Real.exp ((r - 10 : ℕ) * T + T / 5) := by linarith
    _ < Real.exp (54 * T / 5) * Real.exp ((r - 10 : ℕ) * T + T / 5) :=
      mul_lt_mul_of_pos_right hf (Real.exp_pos _)
    _ = _ := by rw [← Real.exp_add, hr']; push_cast; congr 1; ring

theorem eventual_commonCenter_small_budget :
    ∀ᶠ T : ℝ in atTop, ∀ (J r : ℕ),
      (r : ℝ) ≤ 2 * T ^ (3 / 5 : ℝ) → (J : ℝ) ≤ Real.exp (T + 1) →
      2 * r * (J : ℝ) ≤ (Real.exp (3 * T / 5)) ^ 2 := by
  have hp := ((isLittleO_pow_exp_pos_mul_atTop 1 (show (0 : ℝ) < 1 / 5 by norm_num)).const_mul_left
    (4 * Real.exp 1)).bound (show (0 : ℝ) < 1 by norm_num)
  filter_upwards [hp, eventually_ge_atTop (1 : ℝ)] with T hpoly hT J r hr hJ
  have hTpos : 0 < T := by linarith
  have hrT : (r : ℝ) ≤ 2 * T := hr.trans (by
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hT
      (show (3 / 5 : ℝ) ≤ 1 by norm_num))
  have hp' : 4 * Real.exp 1 * T ≤ Real.exp (T / 5) := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ 4 * Real.exp 1 * T),
      abs_of_pos (Real.exp_pos _), pow_one, one_mul, one_div, inv_mul_eq_div] using hpoly
  calc
    _ ≤ (2 * (2 * T)) * Real.exp (T + 1) := by gcongr
    _ = 4 * T * Real.exp (T + 1) := by ring
    _ = (4 * Real.exp 1 * T) * Real.exp T := by rw [Real.exp_add]; ring
    _ ≤ Real.exp (T / 5) * Real.exp T := by gcongr
    _ = _ := by rw [← Real.exp_add, ← Real.exp_nat_mul]; norm_num; ring

theorem commonCenter_denominator_lt_primes (T : ℝ) (Amax p : ℕ)
    (hT : 3 ≤ T) (hA : (Amax : ℝ) ≤ 2 * Real.exp (T / 5))
    (hp : Real.exp T ≤ (p : ℝ)) : Amax < p := by
  have hf : (2 : ℝ) < Real.exp (4 * T / 5) := by linarith [Real.add_one_le_exp (4 * T / 5)]
  have hh : (Amax : ℝ) < p := calc
    _ ≤ 2 * Real.exp (T / 5) := hA
    _ < Real.exp (4 * T / 5) * Real.exp (T / 5) := mul_lt_mul_of_pos_right hf (Real.exp_pos _)
    _ = Real.exp T := by rw [← Real.exp_add]; congr 1; ring
    _ ≤ p := hp
  exact_mod_cast hh

theorem commonCenter_relative_size (T K J R Amax : ℝ) (k : ℕ)
    (hT : 30 ≤ T) (hK : K ≤ T) (hJ : 0 < J) (hR : 0 ≤ R)
    (hA : 0 < Amax) (hAU : Amax ≤ 2 * Real.exp (T / 5)) (hk : 0 < k)
    (hmoment : Real.exp (-K / 5) * J ^ (k + 1) / (4 * Amax) ≤ 2 * J * R ^ k) :
    J * Real.exp (-T / k) ≤ R := by
  have hfactor : (16 : ℝ) ≤ Real.exp (4 * T / 5 - K / 5) := by
    linarith [Real.add_one_le_exp (4 * T / 5 - K / 5)]
  have hcost : 8 * Amax ≤ Real.exp (-K / 5) * Real.exp T := by
    calc
      _ ≤ 16 * Real.exp (T / 5) := by linarith
      _ ≤ Real.exp (4 * T / 5 - K / 5) * Real.exp (T / 5) := by gcongr
      _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hm := (div_le_iff₀ (show 0 < 4 * Amax by positivity)).mp hmoment
  have hh : J ^ k ≤ Real.exp T * R ^ k := by
    have hc := mul_le_mul_of_nonneg_right hcost (mul_nonneg hJ.le (pow_nonneg hR k))
    rw [pow_succ] at hm
    have hpos : 0 < Real.exp (-K / 5) * J := by positivity
    nlinarith only [hm, hc, hpos]
  have hh' := mul_le_mul_of_nonneg_right hh (Real.exp_nonneg (-T))
  have hcanc : (Real.exp T * R ^ k) * Real.exp (-T) = R ^ k := by
    rw [mul_right_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  rw [hcanc] at hh'
  have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have hpow : (J * Real.exp (-T / k)) ^ k = J ^ k * Real.exp (-T) := by
    rw [mul_pow, ← Real.exp_nat_mul]
    congr 2
    field_simp
  apply le_of_pow_le_pow_left₀ hk.ne' hR
  rwa [hpow]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/CommonCenterCutoffs.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

theorem commonCenter_original_cutoffs (T X : ℝ) (r : ℕ) (hT : 1 ≤ T) (hX : 1 ≤ X)
    (hXU : X ≤ Real.exp ((r - 10 : ℕ) * T)) :
    0 < ⌈Real.exp (13 * T / 100)⌉₊ ∧
    (⌈Real.exp (13 * T / 100)⌉₊ : ℝ) ≤ 2 * Real.exp (T / 5) ∧
    (⌈X * Real.exp (13 * T / 100)⌉₊ : ℝ) ≤
      2 * Real.exp ((r - 10 : ℕ) * T + T / 5) ∧
    0 < ⌊Real.exp T⌋₊ ∧ Real.exp T / 2 ≤ (⌊Real.exp T⌋₊ : ℝ) := by
  have hT0 : 0 ≤ T := by linarith
  have hE : 1 ≤ Real.exp (13 * T / 100) := Real.one_le_exp (by positivity)
  have hE' : Real.exp (13 * T / 100) ≤ Real.exp (T / 5) :=
    Real.exp_le_exp.mpr (by linarith)
  have hA : (⌈Real.exp (13 * T / 100)⌉₊ : ℝ) ≤ 2 * Real.exp (T / 5) := by
    have hh := Nat.ceil_lt_add_one (Real.exp_nonneg (13 * T / 100))
    linarith
  have hXE : 0 ≤ X * Real.exp (13 * T / 100) := by positivity
  have hH : (⌈X * Real.exp (13 * T / 100)⌉₊ : ℝ) ≤
      2 * Real.exp ((r - 10 : ℕ) * T + T / 5) := by
    have hh := Nat.ceil_lt_add_one hXE
    have hbound : X * Real.exp (13 * T / 100) ≤ Real.exp ((r - 10 : ℕ) * T + T / 5) := by
      rw [Real.exp_add]
      exact mul_le_mul hXU hE' (Real.exp_nonneg _) (Real.exp_nonneg _)
    have h1 : 1 ≤ X * Real.exp (13 * T / 100) := by nlinarith
    linarith
  have h2 : (2 : ℝ) ≤ Real.exp T := by linarith [Real.add_one_le_exp T]
  have hfloor := Nat.lt_floor_add_one (Real.exp T)
  have hfloorpos : 0 < ⌊Real.exp T⌋₊ := by
    have hh : (1 : ℝ) ≤ ⌊Real.exp T⌋₊ := by linarith
    exact_mod_cast hh
  exact ⟨Nat.ceil_pos.mpr (Real.exp_pos _), hA, hH, hfloorpos, by linarith⟩

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/CommonCenterEndpointBounds.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Filter

theorem eventual_commonCenter_denominator (η : ℝ) (hη : 0 < η) :
    ∀ᶠ T : ℝ in atTop, ∀ L : ℝ, T ^ (3 / 2 : ℝ) ≤ L →
      (⌈Real.exp (13 * T / 100)⌉₊ : ℝ) ≤ Real.exp (η * L) := by
  filter_upwards [eventual_kernel_count_prefactor 1 η (by norm_num) hη,
    eventually_ge_atTop (1 : ℝ)] with T hbound hT L hL
  have he : 1 ≤ Real.exp (13 * T / 100) := Real.one_le_exp (by positivity)
  have hc := Nat.ceil_lt_add_one (Real.exp_nonneg (13 * T / 100))
  have hcmp : Real.exp (13 * T / 100) ≤ Real.exp (4 * T) := Real.exp_le_exp.mpr (by linarith)
  have hh := hbound L hL
  nlinarith only [hc, he, hcmp, hh]

theorem commonCenter_endpoint_power_bound (T X : ℝ) (k Z m : ℕ) (h x : ℤ)
    (hT : 3 ≤ T) (hX : 1 ≤ X) (hk : 10 ≤ k)
    (hXU : X ≤ Real.exp ((k - 10 : ℕ) * T))
    (hm : m ≤ ⌈Real.exp (13 * T / 100)⌉₊)
    (hh : |h| ≤ ⌈X * Real.exp (13 * T / 100)⌉₊)
    (hx : |(x : ℝ)| ≤ X) (hZ : Real.exp T ≤ (Z : ℝ)) :
    |(m : ℤ) * x - h| ≤ (Z ^ k : ℕ) := by
  have hT0 : 0 ≤ T := by linarith
  have hE : 1 ≤ Real.exp (13 * T / 100) := Real.one_le_exp (by positivity)
  have hEcmp : Real.exp (13 * T / 100) ≤ Real.exp T := Real.exp_le_exp.mpr (by linarith)
  have hmR : (m : ℝ) ≤ 2 * Real.exp T := by
    have hc := Nat.ceil_lt_add_one (Real.exp_nonneg (13 * T / 100))
    have hm' : (m : ℝ) ≤ ⌈Real.exp (13 * T / 100)⌉₊ := by exact_mod_cast hm
    linarith
  have hhR : |(h : ℝ)| ≤ 2 * X * Real.exp T := by
    have hc := Nat.ceil_lt_add_one (show 0 ≤ X * Real.exp (13 * T / 100) by positivity)
    have hh' : |(h : ℝ)| ≤ ⌈X * Real.exp (13 * T / 100)⌉₊ := by exact_mod_cast hh
    have heX : 1 ≤ X * Real.exp (13 * T / 100) := by nlinarith
    have hmul := mul_le_mul_of_nonneg_left hEcmp (show 0 ≤ X by linarith)
    nlinarith only [hc, hh', heX, hmul]
  have hfour : (4 : ℝ) ≤ Real.exp T := by linarith [Real.add_one_le_exp T]
  have hbound : |(((m : ℤ) * x - h : ℤ) : ℝ)| ≤ (Z : ℝ) ^ k := by
    push_cast
    calc
      |(m : ℝ) * x - h| ≤ |(m : ℝ) * x| + |(h : ℝ)| := abs_sub _ _
      _ = (m : ℝ) * |(x : ℝ)| + |(h : ℝ)| := by rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg m)]
      _ ≤ (2 * Real.exp T) * X + 2 * X * Real.exp T :=
        (add_le_add) (mul_le_mul hmR hx (abs_nonneg _) (by positivity)) hhR
      _ = 4 * X * Real.exp T := by ring
      _ ≤ Real.exp T * Real.exp ((k - 10 : ℕ) * T) * Real.exp T := by gcongr
      _ = Real.exp (((k - 10 : ℕ) : ℝ) * T + 2 * T) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp ((k : ℝ) * T) := by
        apply Real.exp_le_exp.mpr
        rw [Nat.cast_sub hk, Nat.cast_ofNat]
        nlinarith
      _ = (Real.exp T) ^ k := Real.exp_nat_mul T k
      _ ≤ (Z : ℝ) ^ k := pow_le_pow_left₀ (Real.exp_nonneg _) hZ k
  exact_mod_cast hbound

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticFresnelMain.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open MeasureTheory Set
open scoped SchwartzMap FourierTransform

noncomputable def quadraticFresnelPhase (a : ℝ) : ℂ :=
  if 0 < a then 1 - Complex.I else 1 + Complex.I

theorem quadratic_fresnel_coefficient_factor {a t : ℝ} (ha : a ≠ 0) (ht : 0 < t) :
    quadraticFresnelCoefficient 0 a t =
      (quadraticFresnelPhase a / (2 * (Real.sqrt |a| : ℂ))) *
        ((Real.sqrt t)⁻¹ : ℝ) := by
  rcases lt_or_gt_of_ne ha with ha | ha
  · have hat : a * t < 0 := mul_neg_of_neg_of_pos ha ht
    rw [quadratic_fresnel_coefficient_negative hat, quadraticFresnelPhase,
      ite_eq_right (not_lt_of_ge ha.le), abs_of_neg ha,
      show -(a * t) = (-a) * t by ring, Real.sqrt_mul (neg_pos.mpr ha).le]
    push_cast
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  · rw [quadratic_fresnel_coefficient_positive (mul_pos ha ht), quadraticFresnelPhase,
      ite_eq_left ha, abs_of_pos ha, Real.sqrt_mul ha.le]
    push_cast
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring

theorem quadratic_fresnel_main (ρ : 𝓢(ℝ, ℂ)) (a : ℝ)
    (ha : 1 ≤ |a|) (hρ : ∀ t < 1 / 2, ρ t = 0) :
    (∫ x : ℝ, 𝓕 ρ (a * x ^ 2)) =
      (quadraticFresnelPhase a / (Real.sqrt |a| : ℂ)) *
        ∫ x in Ioi (0 : ℝ), ρ (x ^ 2) := by
  have ha₀ : a ≠ 0 := by
    intro hz
    simp only [hz, abs_zero] at ha
    linarith
  rw [quadratic_fresnel_integral ρ a ha hρ]
  calc
    _ = ∫ t : ℝ, (quadraticFresnelPhase a / (2 * (Real.sqrt |a| : ℂ))) *
        ((Real.sqrt t)⁻¹ • ρ t) := by
      apply integral_congr_ae
      filter_upwards with t
      by_cases ht : t < 1 / 2
      · simp [hρ t ht]
      · rw [quadratic_fresnel_coefficient_factor ha₀ (by linarith)]
        simp only [Complex.real_smul]
        ring
    _ = (quadraticFresnelPhase a / (2 * (Real.sqrt |a| : ℂ))) *
        ((2 : ℝ) • ∫ x in Ioi (0 : ℝ), ρ (x ^ 2)) := by
      rw [integral_const_mul, quadratic_sqrt_integral]
    _ = _ := by
      simp only [Complex.real_smul, Complex.ofReal_ofNat]
      ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticSecondPoisson.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open MeasureTheory Set
open scoped Classical BigOperators SchwartzMap FourierTransform

theorem quadraticFourierSquare_fourier_zero (ρ : 𝓢(ℝ, ℂ)) (a : ℝ)
    (ha : 1 ≤ |a|) (hρ : ∀ t < 1 / 2, ρ t = 0) :
    𝓕 (quadraticFourierSquare ρ a ha) 0 =
      (quadraticFresnelPhase a / (Real.sqrt |a| : ℂ)) *
        ∫ x in Ioi (0 : ℝ), ρ (x ^ 2) := by
  rw [quadratic_fourier_phase_integral]
  simpa only [mul_zero, neg_zero, realAdditivePhase_zero, one_mul,
    quadraticFourierSquare_apply] using quadratic_fresnel_main ρ a ha hρ

noncomputable def quadraticSecondPoissonCore (q : ℕ) (ρ : 𝓢(ℝ, ℂ))
    (a : ℝ) (ha : 1 ≤ |a|) (X U V : ℝ) (L : ℕ) : ℂ :=
  ((((X : ℂ) * q.totient / q) *
      ((quadraticFresnelPhase a / (Real.sqrt |a| : ℂ)) *
        ∫ x in Ioi (0 : ℝ), ρ (x ^ 2))) -
    𝓕 ρ 0 * (∑ d ∈ q.divisors.filter (fun d : ℕ => (d : ℝ) ≤ V),
      (ArithmeticFunction.moebius d : ℂ)) -
    ((quadraticFresnelPhase a / (Real.sqrt |a| : ℂ)) *
      ∫ x in Ioi (0 : ℝ), ρ (x ^ 2)) *
        (∑ d ∈ q.divisors.filter (fun d : ℕ => V < (d : ℝ)),
          (ArithmeticFunction.moebius d : ℂ) * ((X / d : ℝ) : ℂ)) +
    ∑ d ∈ q.divisors.filter (fun d : ℕ => U < (d : ℝ) ∧ (d : ℝ) ≤ V),
      (ArithmeticFunction.moebius d : ℂ) * ((X / d : ℝ) : ℂ) *
        quadraticLatticeWindow (𝓕 (quadraticFourierSquare ρ a ha)) (X / d) L) / 2

theorem quadraticSecondPoissonCore_eq (q : ℕ) (ρ : 𝓢(ℝ, ℂ))
    (a : ℝ) (ha : 1 ≤ |a|) (hρ : ∀ t < 1 / 2, ρ t = 0)
    (X U V : ℝ) (L : ℕ) :
    quadraticSecondPoissonCore q ρ a ha X U V L =
      quadraticPoissonCore q (quadraticFourierSquare ρ a ha) X U V L / 2 := by
  unfold quadraticSecondPoissonCore quadraticPoissonCore
  rw [quadraticFourierSquare_fourier_zero ρ a ha hρ, quadraticFourierSquare_apply]
  simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero]

theorem quadratic_second_poisson (ρ : 𝓢(ℝ, ℂ)) (a : ℝ)
    (ha : 1 ≤ |a|) (hρ : ∀ t < 1 / 2, ρ t = 0) (A : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ q : ℕ, [NeZero q] → q ≠ 1 →
      ∀ X U V J : ℝ, 0 < X → 0 < U → 0 < V → 1 ≤ J →
      U * J ≤ X → X * J ≤ V → ∀ L : ℕ, (V / X) ^ 2 ≤ (L : ℝ) + 1 →
      ‖(∑' n : ℕ+, (1 : DirichletCharacter ℂ q) (n : ZMod q) *
        𝓕 ρ (a * ((n : ℝ) / X) ^ 2)) -
          quadraticSecondPoissonCore q ρ a ha X U V L‖ ≤ C * X / J ^ A := by
  obtain ⟨C, hC, hc⟩ := quadratic_uniform_positive_poisson
    (quadraticFourierSquare ρ a ha) (quadraticFourierSquare_even ρ a ha) A
  refine ⟨C, hC, ?_⟩
  intro q _ hq X U V J hX hU hV hJ hUJ hJV L hL
  simpa only [quadraticSecondPoissonCore_eq q ρ a ha hρ X U V L,
    quadraticFourierSquare_apply] using hc q hq X U V J hX hU hV hJ hUJ hJV L hL

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticSecondScale.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

noncomputable def quadraticSecondScale (M : ℝ) (e q b : ℕ) : ℝ :=
  Real.sqrt ((e : ℝ) * q / (M * b))

theorem quadraticSecondScale_pos {M : ℝ} {e q b : ℕ}
    (hM : 0 < M) (he : 0 < e) (hq : 0 < q) (hb : 0 < b) :
    0 < quadraticSecondScale M e q b := by
  unfold quadraticSecondScale
  exact Real.sqrt_pos.mpr (by positivity)

theorem quadraticSecondScale_argument {M : ℝ} {e q b : ℕ}
    (hM : 0 < M) (he : 0 < e) (hq : 0 < q) (hb : 0 < b) (a c : ℝ) :
    a * (c / quadraticSecondScale M e q b) ^ 2 =
      a * b * c ^ 2 / ((e : ℝ) * q / M) := by
  rw [div_pow, quadraticSecondScale, Real.sq_sqrt (by positivity)]
  field_simp

theorem quadraticSecondScale_dyadic {M B N : ℝ} {e q b : ℕ}
    (hM : 0 < M) (hB : 0 < B) (hN : 0 < N) (he : 0 < e)
    (hb : B ≤ b) (hb' : (b : ℝ) ≤ 2 * B)
    (hq : N ^ 2 ≤ q) (hq' : (q : ℝ) ≤ 4 * N ^ 2) :
    let X₀ := Real.sqrt ((e : ℝ) * N ^ 2 / (M * B))
    X₀ / 2 ≤ quadraticSecondScale M e q b ∧
      quadraticSecondScale M e q b ≤ 2 * X₀ := by
  have hb₀ : 0 < (b : ℝ) := hB.trans_le hb
  have hq₀ : 0 < (q : ℝ) := (sq_pos_of_pos hN).trans_le hq
  have he₀ : 0 < (e : ℝ) := by exact_mod_cast he
  have hlo : (e : ℝ) * N ^ 2 / (M * B) ≤
      2 * ((e : ℝ) * q / (M * b)) := by
    calc
      _ = 2 * ((e : ℝ) * N ^ 2 / (M * (2 * B))) := by ring
      _ ≤ 2 * ((e : ℝ) * q / (M * (2 * B))) := by gcongr
      _ ≤ _ := by gcongr
  have hhi : (e : ℝ) * q / (M * b) ≤
      4 * ((e : ℝ) * N ^ 2 / (M * B)) := by
    calc
      _ ≤ (e : ℝ) * q / (M * B) := by gcongr
      _ ≤ (e : ℝ) * (4 * N ^ 2) / (M * B) := by gcongr
      _ = _ := by ring
  dsimp
  have hs₀ := Real.sq_sqrt (show 0 ≤ (e : ℝ) * N ^ 2 / (M * B) by positivity)
  have hs := Real.sq_sqrt (show 0 ≤ (e : ℝ) * q / (M * b) by positivity)
  have hn₀ := Real.sqrt_nonneg ((e : ℝ) * N ^ 2 / (M * B))
  have hn := Real.sqrt_nonneg ((e : ℝ) * q / (M * b))
  unfold quadraticSecondScale
  constructor <;> nlinarith

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticSecondCutoffs.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

noncomputable def quadraticSecondLower (X₀ J : ℝ) : ℝ := X₀ / (2 * J)
noncomputable def quadraticSecondUpper (X₀ J : ℝ) : ℝ := 2 * X₀ * J
noncomputable def quadraticSecondWindow (J : ℝ) : ℕ := ⌈16 * J ^ 2⌉₊

theorem quadratic_second_cutoffs {X₀ X J : ℝ}
    (hX₀ : 0 < X₀) (hJ : 1 ≤ J) (hlo : X₀ / 2 ≤ X) (hhi : X ≤ 2 * X₀) :
    0 < quadraticSecondLower X₀ J ∧ 0 < quadraticSecondUpper X₀ J ∧
      quadraticSecondLower X₀ J * J ≤ X ∧
      X * J ≤ quadraticSecondUpper X₀ J ∧
      (quadraticSecondUpper X₀ J / X) ^ 2 ≤ (quadraticSecondWindow J : ℝ) + 1 := by
  have hJ₀ : 0 < J := lt_of_lt_of_le zero_lt_one hJ
  have hX : 0 < X := (half_pos hX₀).trans_le hlo
  have hlow : quadraticSecondLower X₀ J * J = X₀ / 2 := by
    unfold quadraticSecondLower
    field_simp
  have hratio : quadraticSecondUpper X₀ J / X ≤ 4 * J := by
    rw [div_le_iff₀ hX]
    unfold quadraticSecondUpper
    nlinarith [mul_le_mul_of_nonneg_right hlo hJ₀.le]
  refine ⟨by unfold quadraticSecondLower; positivity,
    by unfold quadraticSecondUpper; positivity, hlow ▸ hlo,
    mul_le_mul_of_nonneg_right hhi hJ₀.le, ?_⟩
  have hs : (quadraticSecondUpper X₀ J / X) ^ 2 ≤ (4 * J) ^ 2 :=
    (sq_le_sq₀ (by unfold quadraticSecondUpper; positivity) (by positivity)).mpr hratio
  have hc : 16 * J ^ 2 ≤ (quadraticSecondWindow J : ℝ) := Nat.le_ceil _
  nlinarith

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticSmallKernelScale.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped SchwartzMap BigOperators

noncomputable def quadraticSmallScale (M : ℝ) (b : ℕ) : ℝ := Real.sqrt (M / b)

theorem quadraticSmallScale_pos {M : ℝ} {b : ℕ} (hM : 0 < M) (hb : 0 < b) :
    0 < quadraticSmallScale M b := by unfold quadraticSmallScale; positivity

theorem quadraticSmallScale_argument {M : ℝ} {b : ℕ}
    (hM : 0 < M) (hb : 0 < b) (x : ℝ) :
    (x / quadraticSmallScale M b) ^ 2 = x ^ 2 * b / M := by
  rw [div_pow, quadraticSmallScale, Real.sq_sqrt (by positivity)]
  field_simp

theorem quadraticSmallScale_dyadic {M B : ℝ} {b : ℕ}
    (hM : 0 < M) (hB : 0 < B) (hb : B ≤ b) (hb' : (b : ℝ) ≤ 2 * B) :
    Real.sqrt (M / B) / 2 ≤ quadraticSmallScale M b ∧
      quadraticSmallScale M b ≤ 2 * Real.sqrt (M / B) := by
  have hb₀ : 0 < (b : ℝ) := hB.trans_le hb
  have hlo : M / B ≤ 2 * (M / b) := by
    calc
      _ = 2 * (M / (2 * B)) := by ring
      _ ≤ _ := by gcongr
  have hhi : M / b ≤ M / B := div_le_div_of_nonneg_left hM.le hB hb
  have hs₀ := Real.sq_sqrt (div_nonneg hM.le hB.le)
  have hs := Real.sq_sqrt (div_nonneg hM.le hb₀.le)
  have hn₀ := Real.sqrt_nonneg (M / B)
  have hn := Real.sqrt_nonneg (M / b)
  unfold quadraticSmallScale
  constructor <;> nlinarith

noncomputable def quadraticSmallDyadicCore (ρ : 𝓢(ℝ, ℂ))
    (M B J : ℝ) (q b : ℕ) : ℂ :=
  quadraticSmallPoissonCore q ρ (quadraticSmallScale M b)
    (quadraticSecondLower (Real.sqrt (M / B)) J)
    (quadraticSecondUpper (Real.sqrt (M / B)) J) (quadraticSecondWindow J)

theorem quadratic_small_dyadic (ρ : 𝓢(ℝ, ℂ)) (hρ : ρ 0 = 0) (A : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M B J : ℝ), 0 < M → 0 < B → 1 ≤ J →
      ∀ (q b : ℕ), [NeZero q] → q ≠ 1 → B ≤ b → (b : ℝ) ≤ 2 * B →
      ‖(∑' n : ℕ+, (1 : DirichletCharacter ℂ q) (n : ZMod q) *
        ρ ((n : ℝ) ^ 2 * b / M)) - quadraticSmallDyadicCore ρ M B J q b‖ ≤
          C * quadraticSmallScale M b / J ^ A := by
  obtain ⟨C, hC, hc⟩ := quadratic_small_kernel_poisson ρ hρ A
  refine ⟨C, hC, ?_⟩
  intro M B J hM hB hJ q b _ hq hb hb'
  have hb₀ : 0 < b := by exact_mod_cast (hB.trans_le hb)
  obtain ⟨hlo, hhi⟩ := quadraticSmallScale_dyadic hM hB hb hb'
  obtain ⟨hU, hV, hUX, hXV, hL⟩ := quadratic_second_cutoffs
    (show 0 < Real.sqrt (M / B) by positivity) hJ hlo hhi
  simpa only [quadraticSmallScale_argument hM hb₀, quadraticSmallDyadicCore] using
    hc q hq (quadraticSmallScale M b)
      (quadraticSecondLower (Real.sqrt (M / B)) J)
      (quadraticSecondUpper (Real.sqrt (M / B)) J) J
      (quadraticSmallScale_pos hM hb₀) hU hV hJ hUX hXV (quadraticSecondWindow J) hL

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticSmallCorrectionGeometry.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

theorem quadratic_small_correction_cutoff {M J : ℝ} {E B b D d : ℕ}
    (hM : 0 < M) (hJ : 1 ≤ J) (hE : 0 < E) (hB : 0 < B) (hD : 0 < D)
    (hb : B ≤ b) (hb' : b ≤ 2 * B) (hd : d ≤ 2 * D)
    (hcut : quadraticSecondLower (quadraticSmallScale M b) J < (E * d : ℕ)) :
    Real.sqrt M / (Real.sqrt B * D) ≤ 8 * E * J := by
  have hBR : (0 : ℝ) < B := by exact_mod_cast hB
  have hDR : (0 : ℝ) < D := by exact_mod_cast hD
  have hER : (0 : ℝ) < E := by exact_mod_cast hE
  have hbR : (B : ℝ) ≤ b := by exact_mod_cast hb
  have hbR' : (b : ℝ) ≤ 2 * B := by exact_mod_cast hb'
  have hdR : (d : ℝ) ≤ 2 * D := by exact_mod_cast hd
  have hJ₀ : 0 < J := zero_lt_one.trans_le hJ
  have hlo := (quadraticSmallScale_dyadic hM hBR hbR hbR').1
  unfold quadraticSecondLower at hcut
  have hh := (div_lt_iff₀ (show 0 < 2 * J by positivity)).mp hcut
  have hed : ((E * d : ℕ) : ℝ) ≤ (E : ℝ) * (2 * D) := by
    push_cast
    exact mul_le_mul_of_nonneg_left hdR hER.le
  have heJ := mul_le_mul_of_nonneg_right hed (show 0 ≤ 2 * J by positivity)
  have hs : Real.sqrt (M / B) ≤ 8 * E * J * D := by nlinarith
  rw [Real.sqrt_div hM.le] at hs
  have hfin : (Real.sqrt M / Real.sqrt B) / D ≤ 8 * E * J :=
    (div_le_iff₀ hDR).mpr hs
  convert hfin using 1; ring

theorem quadratic_small_high_implies_lower {M J : ℝ} {b E d : ℕ}
    (hM : 0 < M) (hb : 0 < b) (hJ : 1 ≤ J)
    (hcut : quadraticSecondUpper (quadraticSmallScale M b) J < (E * d : ℕ)) :
    quadraticSecondLower (quadraticSmallScale M b) J < (E * d : ℕ) := by
  have hx : 0 ≤ quadraticSmallScale M b := (quadraticSmallScale_pos hM hb).le
  have hJ₀ : 0 < J := zero_lt_one.trans_le hJ
  have hlow : quadraticSecondLower (quadraticSmallScale M b) J ≤ quadraticSmallScale M b := by
    unfold quadraticSecondLower
    exact div_le_self hx (by linarith)
  have hhigh : quadraticSmallScale M b ≤ quadraticSecondUpper (quadraticSmallScale M b) J := by
    unfold quadraticSecondUpper
    nlinarith
  exact hlow.trans_lt (hhigh.trans_lt hcut)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticEvenFourier.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped SchwartzMap FourierTransform

theorem quadratic_schwartz_fourier_even (f : 𝓢(ℝ, ℂ)) (hf : Function.Even f) :
    Function.Even (𝓕 f : 𝓢(ℝ, ℂ)) := by
  intro x
  have h := Real.fourier_comp_linearIsometry (LinearIsometryEquiv.neg ℝ) (f : ℝ → ℂ) x
  have he : (f : ℝ → ℂ) ∘ LinearIsometryEquiv.neg ℝ = f := by
    funext y
    exact hf y
  rw [he] at h
  exact h.symm

theorem quadraticFourierSquare_fourier_even (ρ : 𝓢(ℝ, ℂ)) (a : ℝ) (ha : 1 ≤ |a|) :
    Function.Even (𝓕 (quadraticFourierSquare ρ a ha) : 𝓢(ℝ, ℂ)) :=
  quadratic_schwartz_fourier_even _ (quadraticFourierSquare_even ρ a ha)

theorem quadraticFourierSquare_signed_argument (ρ : 𝓢(ℝ, ℂ)) (a : ℝ)
    (ha : 1 ≤ |a|) (l : ℤ) (Y : ℝ) :
    𝓕 (quadraticFourierSquare ρ a ha) ((l : ℝ) * Y) =
      𝓕 (quadraticFourierSquare ρ a ha) ((l.natAbs : ℝ) * Y) := by
  rcases le_total 0 l with hl | hl
  · have hi : (l.natAbs : ℤ) = l := by rw [Int.natCast_natAbs, abs_of_nonneg hl]
    have he : (l.natAbs : ℝ) = (l : ℝ) := by
      simpa only [Int.cast_natCast] using congrArg (fun z : ℤ => (z : ℝ)) hi
    rw [he]
  · have he : (l : ℝ) = -((l.natAbs : ℕ) : ℝ) := by
      have hi : l = -(l.natAbs : ℤ) := by
        rw [Int.natCast_natAbs, abs_of_nonpos hl, neg_neg]
      simpa only [Int.cast_natCast, Int.cast_neg] using congrArg (fun z : ℤ => (z : ℝ)) hi
    rw [he, neg_mul]
    exact quadraticFourierSquare_fourier_even ρ a ha _

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticMiddleArgument.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped SchwartzMap FourierTransform

theorem quadratic_second_scale_factor {M : ℝ} {e b : ℕ}
    (hM : 0 < M) (he : 0 < e) (hb : 0 < b) (s t : ℕ) :
    quadraticSecondScale M e (s * t) b =
      Real.sqrt ((e : ℝ) / (M * b)) * Real.sqrt ((s : ℝ) * t) := by
  unfold quadraticSecondScale
  rw [Nat.cast_mul, show (e : ℝ) * ((s : ℝ) * t) / (M * b) =
    ((e : ℝ) / (M * b)) * ((s : ℝ) * t) by ring,
    Real.sqrt_mul (by positivity)]

theorem quadratic_middle_frequency_argument (ρ : 𝓢(ℝ, ℂ)) (a : ℝ) (ha : 1 ≤ |a|)
    {M : ℝ} {e b : ℕ} (hM : 0 < M) (he : 0 < e) (hb : 0 < b)
    (l : ℤ) (d s t : ℕ) :
    𝓕 (quadraticFourierSquare ρ a ha)
      ((l : ℝ) * (quadraticSecondScale M e (s * t) b / d)) =
    𝓕 (quadraticFourierSquare ρ a ha)
      (((l.natAbs : ℝ) / d * Real.sqrt ((e : ℝ) / (M * b))) *
        Real.sqrt ((s : ℝ) * t)) := by
  rw [quadraticFourierSquare_signed_argument,
    quadratic_second_scale_factor hM he hb]
  congr 1
  ring

theorem quadratic_middle_parameter_pos {M : ℝ} {e b d : ℕ} {l : ℤ}
    (hM : 0 < M) (he : 0 < e) (hb : 0 < b) (hd : 0 < d) (hl : l ≠ 0) :
    0 < (l.natAbs : ℝ) / d * Real.sqrt ((e : ℝ) / (M * b)) := by
  have hl₀ : 0 < l.natAbs := Int.natAbs_pos.mpr hl
  positivity

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticMiddleDivisor.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical BigOperators ComplexConjugate SchwartzMap FourierTransform

noncomputable def quadraticMiddleDivisor (ρ : 𝓢(ℝ, ℂ)) (a : ℝ) (ha : 1 ≤ |a|)
    (M : ℝ) (e N d : ℕ) (v w : ℕ → ℂ) (b : ℕ) (l : ℤ) : ℂ :=
  ∑ s ∈ oddSquarefreeRange (2 * N), ∑ t ∈ oddSquarefreeRange (2 * N),
    (if s.Coprime t ∧ d ∣ s * t then (1 : ℂ) else 0) *
      v s * conj (w t) * quadraticGaussMultiplier (s * t) *
      (jacobiSym (b : ℤ) s : ℂ) * (jacobiSym (b : ℤ) t : ℂ) *
      𝓕 (quadraticFourierSquare ρ a ha)
        ((l : ℝ) * (quadraticSecondScale M e (s * t) b / d))

theorem quadratic_middle_divisor_eq (ρ : 𝓢(ℝ, ℂ)) (a : ℝ) (ha : 1 ≤ |a|)
    {M : ℝ} {e b : ℕ} (hM : 0 < M) (he : 0 < e) (hb : 0 < b)
    (N d : ℕ) (v w : ℕ → ℂ) (l : ℤ) :
    quadraticMiddleDivisor ρ a ha M e N d v w b l =
      quadraticRootGaussDivisor (𝓕 (quadraticFourierSquare ρ a ha))
        ((l.natAbs : ℝ) / d * Real.sqrt ((e : ℝ) / (M * b))) N d v w b := by
  unfold quadraticMiddleDivisor quadraticRootGaussDivisor
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro t _
  rw [quadratic_middle_frequency_argument ρ a ha hM he hb]

noncomputable def quadraticMiddleWindow (ρ : 𝓢(ℝ, ℂ)) (a : ℝ) (ha : 1 ≤ |a|)
    (M : ℝ) (e N d : ℕ) (v w : ℕ → ℂ) (b L : ℕ) : ℂ :=
  ∑ s ∈ oddSquarefreeRange (2 * N), ∑ t ∈ oddSquarefreeRange (2 * N),
    (if s.Coprime t ∧ d ∣ s * t then (1 : ℂ) else 0) *
      v s * conj (w t) * quadraticGaussMultiplier (s * t) *
      (jacobiSym (b : ℤ) s : ℂ) * (jacobiSym (b : ℤ) t : ℂ) *
      quadraticLatticeWindow (𝓕 (quadraticFourierSquare ρ a ha))
        (quadraticSecondScale M e (s * t) b / d) L

theorem quadratic_middle_window_eq (ρ : 𝓢(ℝ, ℂ)) (a : ℝ) (ha : 1 ≤ |a|)
    (M : ℝ) (e N d : ℕ) (v w : ℕ → ℂ) (b L : ℕ) :
    quadraticMiddleWindow ρ a ha M e N d v w b L =
      ∑ l ∈ Finset.Icc (-(L : ℤ)) L,
        if l = 0 then 0 else quadraticMiddleDivisor ρ a ha M e N d v w b l := by
  unfold quadraticMiddleWindow quadraticLatticeWindow quadraticMiddleDivisor
  simp_rw [Finset.mul_sum]
  conv_lhs =>
    arg 2
    ext s
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  by_cases hl : l = 0 <;> simp [hl]

theorem quadratic_middle_divisor_bound (ρ : 𝓢(ℝ, ℂ)) (a : ℝ) (ha : 1 ≤ |a|) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (M : ℝ) (e B N D : ℕ), 0 < M → 0 < e → 0 < N →
      ∀ (l : ℤ), l ≠ 0 → ∀ (v w : ℕ → ℂ) (K₁ K₂ : ℕ → ℝ) (T : ℝ), 0 ≤ T →
      (∀ n < N, v n = 0) → (∀ n < N, w n = 0) →
      (∀ i ≤ Nat.log 2 (2 * N), 0 ≤ K₁ i) →
      (∀ j ≤ Nat.log 2 (2 * N), 0 ≤ K₂ j) →
      (∀ i ≤ Nat.log 2 (2 * N), QuadraticSieveBound B (2 * N / 2 ^ i) (K₁ i)) →
      (∀ j ≤ Nat.log 2 (2 * N), QuadraticSieveBound B (2 * N / 2 ^ j) (K₂ j)) →
      (∀ i ≤ Nat.log 2 (2 * N), ∀ j ≤ Nat.log 2 (2 * N),
        D < 4 * (2 ^ i * 2 ^ j) → 2 ^ i * 2 ^ j ≤ 2 * D →
        Real.sqrt (2 * K₁ i * (2 ^ i : ℕ) * quadraticDivisorMoment (2 * N) v) *
          Real.sqrt (2 * K₂ j * (2 ^ j : ℕ) * quadraticDivisorMoment (2 * N) w) ≤ T) →
      (∑ d ∈ Finset.Ioc D (2 * D), ∑ b ∈ oddSquarefreeRange B,
        ‖quadraticMiddleDivisor ρ a ha M e N d v w b l‖) ≤
          C * ((((Nat.log 2 (2 * N) + 1 : ℕ) : ℝ)) ^ 2 * T) := by
  obtain ⟨C, hC, hc⟩ := quadratic_positive_root_gauss_bound (𝓕 (quadraticFourierSquare ρ a ha))
  refine ⟨C, hC, ?_⟩
  intro M e B N D hM he hN l hl v w K₁ K₂ T hT hv hw hK₁ hK₂ h₁ h₂ hcost
  let X := fun d b : ℕ => (l.natAbs : ℝ) / d * Real.sqrt ((e : ℝ) / (M * b))
  have hX : ∀ d ∈ Finset.Ioc D (2 * D), ∀ b ∈ oddSquarefreeRange B, 0 < X d b := by
    intro d hd b hb
    have hd₀ : 0 < d := lt_of_le_of_lt (Nat.zero_le D) (Finset.mem_Ioc.mp hd).1
    have hb₀ : 0 < b := (Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1).1
    exact quadratic_middle_parameter_pos hM he hb₀ hd₀ hl
  have hbound := hc B N D X hN hX v w K₁ K₂ T hT hv hw hK₁ hK₂ h₁ h₂ hcost
  apply le_trans (le_of_eq ?_) hbound
  apply Finset.sum_congr rfl
  intro d _
  apply Finset.sum_congr rfl
  intro b hb
  have hb₀ : 0 < b := (Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1).1
  rw [quadratic_middle_divisor_eq ρ a ha hM he hb₀]

theorem quadratic_middle_window_bound (ρ : 𝓢(ℝ, ℂ)) (a : ℝ) (ha : 1 ≤ |a|) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (M : ℝ) (e B N D : ℕ), 0 < M → 0 < e → 0 < N →
      ∀ (L : ℕ), ∀ (v w : ℕ → ℂ) (K₁ K₂ : ℕ → ℝ) (T : ℝ), 0 ≤ T →
      (∀ n < N, v n = 0) → (∀ n < N, w n = 0) →
      (∀ i ≤ Nat.log 2 (2 * N), 0 ≤ K₁ i) →
      (∀ j ≤ Nat.log 2 (2 * N), 0 ≤ K₂ j) →
      (∀ i ≤ Nat.log 2 (2 * N), QuadraticSieveBound B (2 * N / 2 ^ i) (K₁ i)) →
      (∀ j ≤ Nat.log 2 (2 * N), QuadraticSieveBound B (2 * N / 2 ^ j) (K₂ j)) →
      (∀ i ≤ Nat.log 2 (2 * N), ∀ j ≤ Nat.log 2 (2 * N),
        D < 4 * (2 ^ i * 2 ^ j) → 2 ^ i * 2 ^ j ≤ 2 * D →
        Real.sqrt (2 * K₁ i * (2 ^ i : ℕ) * quadraticDivisorMoment (2 * N) v) *
          Real.sqrt (2 * K₂ j * (2 ^ j : ℕ) * quadraticDivisorMoment (2 * N) w) ≤ T) →
      (∑ d ∈ Finset.Ioc D (2 * D), ∑ b ∈ oddSquarefreeRange B,
        ‖quadraticMiddleWindow ρ a ha M e N d v w b L‖) ≤
          (2 * L + 1) * C * ((((Nat.log 2 (2 * N) + 1 : ℕ) : ℝ)) ^ 2 * T) := by
  obtain ⟨C, hC, hc⟩ := quadratic_middle_divisor_bound ρ a ha
  refine ⟨C, hC, ?_⟩
  intro M e B N D hM he hN L v w K₁ K₂ T hT hv hw hK₁ hK₂ h₁ h₂ hcost
  let S := Finset.Ioc D (2 * D)
  let R := oddSquarefreeRange B
  let U := Finset.Icc (-(L : ℤ)) L
  let f := fun (l : ℤ) (d b : ℕ) =>
    if l = 0 then (0 : ℝ) else ‖quadraticMiddleDivisor ρ a ha M e N d v w b l‖
  have hpoint (l : ℤ) : (∑ d ∈ S, ∑ b ∈ R, f l d b) ≤
      C * ((((Nat.log 2 (2 * N) + 1 : ℕ) : ℝ)) ^ 2 * T) := by
    by_cases hl : l = 0
    · simp only [f, hl, ite_true, Finset.sum_const_zero]
      positivity
    · simpa only [f, hl, ite_false] using
        hc M e B N D hM he hN l hl v w K₁ K₂ T hT hv hw hK₁ hK₂ h₁ h₂ hcost
  have hcard : U.card = 2 * L + 1 := by
    dsimp only [U]
    rw [Int.card_Icc]
    omega
  calc
    _ ≤ ∑ d ∈ S, ∑ b ∈ R, ∑ l ∈ U, f l d b := by
      apply Finset.sum_le_sum
      intro d _
      apply Finset.sum_le_sum
      intro b _
      rw [quadratic_middle_window_eq]
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro l _
      by_cases hl : l = 0 <;> simp [f, hl]
    _ = ∑ l ∈ U, ∑ d ∈ S, ∑ b ∈ R, f l d b := by
      conv_lhs =>
        arg 2
        ext d
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
    _ ≤ ∑ _l ∈ U, C * ((((Nat.log 2 (2 * N) + 1 : ℕ) : ℝ)) ^ 2 * T) :=
      Finset.sum_le_sum (fun l _ => hpoint l)
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul, hcard]
      push_cast
      ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticUnitMiddle.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical BigOperators SchwartzMap FourierTransform

theorem quadratic_unit_middle_divisor_bound (ρ : 𝓢(ℝ, ℂ)) (a : ℝ) (ha : 1 ≤ |a|) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (M : ℝ) (e B N : ℕ), 0 < M → 0 < e → 0 < N →
      ∀ (l : ℤ), l ≠ 0 → ∀ (v w : ℕ → ℂ) (K₁ K₂ : ℝ), 0 ≤ K₁ → 0 ≤ K₂ →
      (∀ n < N, v n = 0) → (∀ n < N, w n = 0) →
      QuadraticSieveBound B (2 * N) K₁ → QuadraticSieveBound B (2 * N) K₂ →
      (∑ b ∈ oddSquarefreeRange B, ‖quadraticMiddleDivisor ρ a ha M e N 1 v w b l‖) ≤
        C * (Real.sqrt (2 * K₁ * quadraticDivisorMoment (2 * N) v) *
          Real.sqrt (2 * K₂ * quadraticDivisorMoment (2 * N) w)) := by
  obtain ⟨C, hC, hc⟩ := quadratic_unit_positive_root_gauss_bound (𝓕 (quadraticFourierSquare ρ a ha))
  refine ⟨C, hC, ?_⟩
  intro M e B N hM he hN l hl v w K₁ K₂ hK₁ hK₂ hv hw h₁ h₂
  let X := fun b : ℕ => (l.natAbs : ℝ) / 1 * Real.sqrt ((e : ℝ) / (M * b))
  have hX : ∀ b ∈ oddSquarefreeRange B, 0 < X b := by
    intro b hb
    have hb₀ : 0 < b := (Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1).1
    simpa only [X, Nat.cast_one] using
      quadratic_middle_parameter_pos hM he hb₀ (show 0 < (1 : ℕ) by decide) hl
  have hbound := hc B N X hN hX v w K₁ K₂ hK₁ hK₂ hv hw h₁ h₂
  apply le_trans (le_of_eq ?_) hbound
  apply Finset.sum_congr rfl
  intro b hb
  have hb₀ : 0 < b := (Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1).1
  rw [quadratic_middle_divisor_eq ρ a ha hM he hb₀]
  simp only [X, Nat.cast_one]

theorem quadratic_unit_middle_window_bound (ρ : 𝓢(ℝ, ℂ)) (a : ℝ) (ha : 1 ≤ |a|) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (M : ℝ) (e B N : ℕ), 0 < M → 0 < e → 0 < N →
      ∀ (L : ℕ) (v w : ℕ → ℂ) (K₁ K₂ : ℝ), 0 ≤ K₁ → 0 ≤ K₂ →
      (∀ n < N, v n = 0) → (∀ n < N, w n = 0) →
      QuadraticSieveBound B (2 * N) K₁ → QuadraticSieveBound B (2 * N) K₂ →
      (∑ b ∈ oddSquarefreeRange B, ‖quadraticMiddleWindow ρ a ha M e N 1 v w b L‖) ≤
        (2 * L + 1) * C * (Real.sqrt (2 * K₁ * quadraticDivisorMoment (2 * N) v) *
          Real.sqrt (2 * K₂ * quadraticDivisorMoment (2 * N) w)) := by
  obtain ⟨C, hC, hc⟩ := quadratic_unit_middle_divisor_bound ρ a ha
  refine ⟨C, hC, ?_⟩
  intro M e B N hM he hN L v w K₁ K₂ hK₁ hK₂ hv hw h₁ h₂
  let T := Real.sqrt (2 * K₁ * quadraticDivisorMoment (2 * N) v) *
    Real.sqrt (2 * K₂ * quadraticDivisorMoment (2 * N) w)
  let U := Finset.Icc (-(L : ℤ)) L
  let f := fun (l : ℤ) (b : ℕ) =>
    if l = 0 then (0 : ℝ) else ‖quadraticMiddleDivisor ρ a ha M e N 1 v w b l‖
  have hpoint (l : ℤ) : (∑ b ∈ oddSquarefreeRange B, f l b) ≤ C * T := by
    by_cases hl : l = 0
    · simp only [f, hl, ite_true, Finset.sum_const_zero]
      dsimp [T]; positivity
    · simpa only [f, hl, ite_false] using
        hc M e B N hM he hN l hl v w K₁ K₂ hK₁ hK₂ hv hw h₁ h₂
  have hcard : U.card = 2 * L + 1 := by
    dsimp only [U]
    rw [Int.card_Icc]
    omega
  calc
    _ ≤ ∑ b ∈ oddSquarefreeRange B, ∑ l ∈ U, f l b := by
      apply Finset.sum_le_sum
      intro b _
      rw [quadratic_middle_window_eq]
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro l _
      by_cases hl : l = 0 <;> simp [f, hl]
    _ = ∑ l ∈ U, ∑ b ∈ oddSquarefreeRange B, f l b := Finset.sum_comm
    _ ≤ ∑ _l ∈ U, C * T := Finset.sum_le_sum (fun l _ => hpoint l)
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul, hcard]
      push_cast
      ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticCorrectionCutoffGeometry.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

noncomputable def quadraticCorrectionBase (M H : ℝ) (e b : ℕ) : ℝ :=
  Real.sqrt ((e : ℝ) * H ^ 2 / (M * b))

theorem quadraticCorrectionBase_pos {M H : ℝ} {e b : ℕ}
    (hM : 0 < M) (hH : 0 < H) (he : 0 < e) (hb : 0 < b) :
    0 < quadraticCorrectionBase M H e b := by
  unfold quadraticCorrectionBase
  positivity

theorem quadratic_correction_base_formula {M H : ℝ} {e b : ℕ}
    (hM : 0 < M) (hH : 0 < H) (he : 0 < e) (_hb : 0 < b) :
    quadraticCorrectionBase M H e b =
      H * Real.sqrt e / (Real.sqrt M * Real.sqrt b) := by
  unfold quadraticCorrectionBase
  rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity : (0 : ℝ) ≤ e),
    Real.sqrt_sq_eq_abs, abs_of_pos hH, Real.sqrt_mul hM.le]
  ring

theorem quadratic_correction_base_band {M H : ℝ} {e B b : ℕ}
    (hM : 0 < M) (hH : 0 < H) (he : 0 < e) (hB : 0 < B)
    (hb : B ≤ b) (hb' : b ≤ 2 * B) :
    quadraticCorrectionBase M H e B / 2 ≤ quadraticCorrectionBase M H e b ∧
      quadraticCorrectionBase M H e b ≤ quadraticCorrectionBase M H e B := by
  have hBR : (0 : ℝ) < B := by exact_mod_cast hB
  have hbR : (0 : ℝ) < b := by exact_mod_cast hB.trans_le hb
  have hb₁ : (B : ℝ) ≤ b := by exact_mod_cast hb
  have hb₂ : (b : ℝ) ≤ 2 * B := by exact_mod_cast hb'
  have hn : 0 ≤ (e : ℝ) * H ^ 2 := by positivity
  have hlo : (e : ℝ) * H ^ 2 / (M * B) ≤
      2 * ((e : ℝ) * H ^ 2 / (M * b)) := by
    calc
      _ = 2 * ((e : ℝ) * H ^ 2 / (M * (2 * B))) := by ring
      _ ≤ _ := by gcongr
  have hhi : (e : ℝ) * H ^ 2 / (M * b) ≤ (e : ℝ) * H ^ 2 / (M * B) := by gcongr
  unfold quadraticCorrectionBase
  constructor
  · have h₁ := Real.sq_sqrt (div_nonneg hn (by positivity : 0 ≤ M * B))
    have h₂ := Real.sq_sqrt (div_nonneg hn (by positivity : 0 ≤ M * b))
    have h₁₀ := Real.sqrt_nonneg ((e : ℝ) * H ^ 2 / (M * B))
    have h₂₀ := Real.sqrt_nonneg ((e : ℝ) * H ^ 2 / (M * b))
    nlinarith
  · exact Real.sqrt_le_sqrt hhi

theorem quadratic_correction_cutoff_band {M H J : ℝ} {e B b : ℕ}
    (hM : 0 < M) (hH : 0 < H) (he : 0 < e) (hB : 0 < B)
    (hJ : 1 ≤ J) (hb : B ≤ b) (hb' : b ≤ 2 * B) :
    quadraticCorrectionBase M H e B / (4 * J) ≤
        quadraticSecondLower (quadraticCorrectionBase M H e b) J ∧
      quadraticSecondLower (quadraticCorrectionBase M H e b) J ≤
        quadraticCorrectionBase M H e B / (2 * J) ∧
      quadraticCorrectionBase M H e B * J ≤
        quadraticSecondUpper (quadraticCorrectionBase M H e b) J ∧
      quadraticSecondUpper (quadraticCorrectionBase M H e b) J ≤
        2 * quadraticCorrectionBase M H e B * J := by
  obtain ⟨hlo, hhi⟩ := quadratic_correction_base_band hM hH he hB hb hb'
  have hJ₀ : 0 < J := zero_lt_one.trans_le hJ
  unfold quadraticSecondLower quadraticSecondUpper
  refine ⟨?_, div_le_div_of_nonneg_right hhi (by positivity), ?_, ?_⟩
  · have hh := div_le_div_of_nonneg_right hlo (by positivity : 0 ≤ 2 * J)
    convert hh using 1
    ring
  · nlinarith [mul_le_mul_of_nonneg_right hlo hJ₀.le]
  · nlinarith [mul_le_mul_of_nonneg_right hhi hJ₀.le]

theorem quadratic_correction_divisor_band {M H J : ℝ} {e B b D d : ℕ}
    (hM : 0 < M) (hH : 0 < H) (he : 0 < e) (hB : 0 < B)
    (hJ : 1 ≤ J) (hb : B ≤ b) (hb' : b ≤ 2 * B) (hd : D < d) (hd' : d ≤ 2 * D) :
    ((d : ℝ) ≤ quadraticSecondUpper (quadraticCorrectionBase M H e b) J →
      (D : ℝ) < 2 * quadraticCorrectionBase M H e B * J) ∧
    (quadraticSecondLower (quadraticCorrectionBase M H e b) J < (d : ℝ) →
      quadraticCorrectionBase M H e B / (8 * J) < (D : ℝ)) := by
  obtain ⟨hlo, _, _, hhi⟩ := quadratic_correction_cutoff_band hM hH he hB hJ hb hb'
  have hdR : (D : ℝ) < d := by exact_mod_cast hd
  have hdR' : (d : ℝ) ≤ 2 * D := by exact_mod_cast hd'
  constructor
  · intro h
    exact hdR.trans_le (h.trans hhi)
  · intro h
    have hh : quadraticCorrectionBase M H e B / (4 * J) < 2 * D := hlo.trans_lt (h.trans_le hdR')
    have hid : quadraticCorrectionBase M H e B / (8 * J) =
        (quadraticCorrectionBase M H e B / (4 * J)) / 2 := by ring
    rw [hid]
    linarith

end Ostmann

end OAI

end
