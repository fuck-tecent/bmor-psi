import Mathlib
import Conjectures.Goldbach.KcOmegaEulerValue
import Conjectures.Goldbach.KcOmegaEulerProductBounds
import Conjectures.Goldbach.KcOmegaWindowPoisson.Common

/-!
# Euler Products, Stirling Window Lower Bound, and Discrete Fourier Engine

Provides the analytic building blocks for `TypeIAndSelbergSD`:
1. Euler product definitions `sdPhi`, `sdFac`, `sdGpart`, `sdG`, `sdF`, uniform bounds,
   exact values at `z = 1`, and continuity at `z = 1`.
2. Elementary Stirling upper bound and central Poisson window lower bound.
3. Discrete Fourier inversion on `N`-th roots of unity `zetaN` and discrete Gaussian arc bounds.
-/

namespace KcOmegaWindowPoisson

open Real Filter Finset Topology ArithmeticFunction
open scoped BigOperators Classical

noncomputable section

/-! ### 1. Local Finset Product and Continuity Helpers -/

private lemma prod_le_prod_nonneg {ι : Type*} {s : Finset ι} {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a u ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a u)
    have hfga : f a ≤ g a := hfg a (Finset.mem_insert_self a u)
    have hfu : 0 ≤ ∏ i ∈ u, f i := Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hih : ∏ i ∈ u, f i ≤ ∏ i ∈ u, g i :=
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)) (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul hfga hih hfu (hfa.trans hfga)

private lemma continuousAt_finset_prod_local {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ) (x : ℂ)
    (hf : ∀ i ∈ s, ContinuousAt (f i) x) :
    ContinuousAt (fun z => ∏ i ∈ s, f i z) x := by
  induction s using Finset.induction_on with
  | empty =>
    simpa using (continuousAt_const : ContinuousAt (fun _ : ℂ => (1 : ℂ)) x)
  | @insert a u ha ih =>
    have heq : (fun z => ∏ i ∈ insert a u, f i z) = fun z => f a z * ∏ i ∈ u, f i z := by
      ext z; exact Finset.prod_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a u)).mul (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma two_pow_cardFactors_le {n : ℕ} (hn : 1 ≤ n) :
    2 ^ ArithmeticFunction.cardFactors n ≤ n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h1 : n = 1
    · subst h1; simp
    · obtain ⟨p, hpr, hpd⟩ := Nat.exists_prime_and_dvd h1
      obtain ⟨m, rfl⟩ := hpd
      have hm1 : 1 ≤ m := by
        by_contra hm0
        have : m = 0 := by omega
        subst this; omega
      have hmlt : m < p * m := by nlinarith [hpr.two_le]
      have hcf : ArithmeticFunction.cardFactors (p * m) = 1 + ArithmeticFunction.cardFactors m := by
        rw [ArithmeticFunction.cardFactors_mul hpr.ne_zero (by omega),
          ArithmeticFunction.cardFactors_apply_prime hpr]
      rw [hcf, pow_add, pow_one]
      exact Nat.mul_le_mul hpr.two_le (ih m hmlt hm1)

/-! ### 2. Euler Product Values, Uniform Bounds, and Continuity at `z = 1` -/

def sdPhi (flat : Bool) (b : ℤ) (ξ : ℂ) (p : ℕ) : ℂ :=
  if 2 < p ∧ ¬ ((p : ℤ) ∣ b) then
    if flat then 1 + ((p : ℂ) - 1) * ξ / (((p : ℂ) - 2) * (p : ℂ))
    else 1 + ((p : ℂ) - 1) * ξ / (((p : ℂ) - 2) * ((p : ℂ) - ξ))
  else if p = 2 then (if Even b then 1 else if flat then 1 / 2 else 1 / (2 - ξ))
  else 1

def sdFac (flat : Bool) (b : ℤ) (ξ : ℂ) (p : ℕ) : ℂ :=
  if Nat.Prime p then
    Complex.exp (ξ * (Real.log (1 - 1 / (p : ℝ)) : ℂ)) * sdPhi flat b ξ p
  else 1

def sdGpart (flat : Bool) (b : ℤ) (ξ : ℂ) (y : ℕ) : ℂ :=
  ∏ p ∈ (Finset.range y).filter Nat.Prime,
    Complex.exp (ξ * (Real.log (1 - 1 / (p : ℝ)) : ℂ)) * sdPhi flat b ξ p

def sdG (flat : Bool) (b : ℤ) (ξ : ℂ) : ℂ :=
  Filter.limUnder Filter.atTop (sdGpart flat b ξ)

def sdF (flat : Bool) (b : ℤ) (ξ : ℂ) : ℂ :=
  (Sb b : ℂ) * sdG flat b ξ / Complex.Gamma (1 + ξ)

lemma sdGpart_eq_prod_sdFac (flat : Bool) (b : ℤ) (ξ : ℂ) (y : ℕ) :
    sdGpart flat b ξ y = ∏ p ∈ Finset.range y, sdFac flat b ξ p := by
  unfold sdGpart sdFac
  rw [Finset.prod_filter]

lemma pR_one_eq_two : sInf {p : ℕ | Nat.Prime p ∧ (1 : ℝ) < (p : ℝ)} = 2 := by
  have hmem : (2 : ℕ) ∈ {p : ℕ | Nat.Prime p ∧ (1 : ℝ) < (p : ℝ)} := ⟨Nat.prime_two, by norm_num⟩
  have hle : sInf {p : ℕ | Nat.Prime p ∧ (1 : ℝ) < (p : ℝ)} ≤ 2 := Nat.sInf_le hmem
  have hge : 2 ≤ sInf {p : ℕ | Nat.Prime p ∧ (1 : ℝ) < (p : ℝ)} :=
    (Nat.sInf_mem ⟨2, hmem⟩).1.two_le
  omega

lemma sdG_tendsto_and_bound (b : ℤ) (hb : b ≠ 0) (flat : Bool) :
    ∃ M_F : ℝ, 0 < M_F ∧ ∀ ξ : ℂ, ‖ξ‖ ≤ 3 / 2 →
      Filter.Tendsto (sdGpart flat b ξ) Filter.atTop (nhds (sdG flat b ξ)) ∧
      ‖sdF flat b ξ‖ ≤ M_F := by
  obtain ⟨K1, hK1, hbd_false, hbd_true⟩ := Conjectures.Goldbach.KcOmegaEulerProductBounds 1 (by norm_num)
  set sb_val : ℝ := ∑ p ∈ (Int.natAbs b).primeFactors.filter (fun p => 2 < p), 1 / (p : ℝ)
  have hsb_nn : 0 ≤ sb_val := Finset.sum_nonneg fun _ _ => by positivity
  refine ⟨Sb b * K1 * Real.exp ((3 / 2 : ℝ) * sb_val), by have := Sb_pos b; positivity, fun ξ hξ => ?_⟩
  have hG_ex : ∃ G : ℂ, Filter.Tendsto (sdGpart flat b ξ) Filter.atTop (nhds G) ∧
      ‖Complex.exp (ξ * (sb_val : ℂ)) * G / Complex.Gamma (1 + ξ)‖ ≤ K1 := by
    cases flat
    · have hall : ∀ p : ℕ, Nat.Prime p → (p : ℝ) ≤ 1 → (p : ℤ) ∣ b := fun p hp hle => by
        have h2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
        linarith
      have hrad : (1 + ((sInf {p : ℕ | Nat.Prime p ∧ (1 : ℝ) < (p : ℝ)} : ℕ) : ℝ)) / 2 = 3 / 2 := by
        rw [pR_one_eq_two]; norm_num
      have hξ' : ‖ξ‖ ≤ (1 + ((sInf {p : ℕ | Nat.Prime p ∧ (1 : ℝ) < (p : ℝ)} : ℕ) : ℝ)) / 2 := by
        rwa [hrad]
      obtain ⟨G, hlim, hnorm⟩ := (hbd_false b hb hall).1 ξ hξ'
      have hcongr : ∀ y : ℕ, sdGpart false b ξ y =
          ∏ p ∈ (Finset.range y).filter Nat.Prime,
            Complex.exp (ξ * (Real.log (1 - 1 / (p : ℝ)) : ℂ)) *
              (if Nat.Prime p ∧ 2 < p ∧ ¬ ((p : ℤ) ∣ b) then 1 + ((p : ℂ) - 1) * ξ / (((p : ℂ) - 2) * ((p : ℂ) - ξ))
               else if p = 2 then (if Even b then 1 else 1 / (2 - ξ)) else 1) := fun y => by
        unfold sdGpart sdPhi
        refine Finset.prod_congr rfl fun p hp => ?_
        have hpr := (Finset.mem_filter.mp hp).2
        simp only [Bool.false_eq_true, ↓reduceIte, hpr, true_and]
      refine ⟨G, hlim.congr fun y => (hcongr y).symm, hnorm⟩
    · have hξ' : ‖ξ‖ ≤ (1 : ℝ) + 1 := by linarith
      obtain ⟨G, hlim, hnorm⟩ := (hbd_true b hb).1 ξ hξ'
      have hcongr : ∀ y : ℕ, sdGpart true b ξ y =
          ∏ p ∈ (Finset.range y).filter Nat.Prime,
            Complex.exp (ξ * (Real.log (1 - 1 / (p : ℝ)) : ℂ)) *
              (if Nat.Prime p ∧ 2 < p ∧ ¬ ((p : ℤ) ∣ b) then 1 + ((p : ℂ) - 1) * ξ / (((p : ℂ) - 2) * (p : ℂ))
               else if p = 2 then (if Even b then 1 else 1 / 2) else 1) := fun y => by
        unfold sdGpart sdPhi
        refine Finset.prod_congr rfl fun p hp => ?_
        have hpr := (Finset.mem_filter.mp hp).2
        simp only [↓reduceIte, hpr, true_and]
      refine ⟨G, hlim.congr fun y => (hcongr y).symm, hnorm⟩
  obtain ⟨G, hlim, hnorm⟩ := hG_ex
  have hGeq : sdG flat b ξ = G := hlim.limUnder_eq
  refine ⟨hGeq ▸ hlim, ?_⟩
  unfold sdF
  rw [hGeq]
  have hrew : (Sb b : ℂ) * G / Complex.Gamma (1 + ξ) =
      (Sb b : ℂ) * Complex.exp (-(ξ * (sb_val : ℂ))) *
        (Complex.exp (ξ * (sb_val : ℂ)) * G / Complex.Gamma (1 + ξ)) := by
    rw [mul_div_assoc', ← mul_assoc, mul_assoc (Sb b : ℂ), ← Complex.exp_add, neg_add_cancel,
      Complex.exp_zero, mul_one]
  rw [hrew, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Sb_pos b).le, Complex.norm_exp]
  have hre_le : (-(ξ * (sb_val : ℂ))).re ≤ (3 / 2 : ℝ) * sb_val := by
    calc (-(ξ * (sb_val : ℂ))).re = -ξ.re * sb_val := by simp
      _ ≤ ‖ξ‖ * sb_val := mul_le_mul_of_nonneg_right (by linarith [(abs_le.mp (Complex.abs_re_le_norm ξ)).1]) hsb_nn
      _ ≤ (3 / 2 : ℝ) * sb_val := mul_le_mul_of_nonneg_right hξ hsb_nn
  have hexp_le : Real.exp (-(ξ * (sb_val : ℂ))).re ≤ Real.exp ((3 / 2 : ℝ) * sb_val) :=
    Real.exp_le_exp.mpr hre_le
  calc Sb b * Real.exp (-(ξ * (sb_val : ℂ))).re * ‖Complex.exp (ξ * (sb_val : ℂ)) * G / Complex.Gamma (1 + ξ)‖
      ≤ Sb b * Real.exp ((3 / 2 : ℝ) * sb_val) * K1 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hexp_le (Sb_pos b).le) hnorm (norm_nonneg _) (by have := Sb_pos b; positivity)
    _ = Sb b * K1 * Real.exp ((3 / 2 : ℝ) * sb_val) := by ring

lemma sdF_at_one (b : ℤ) (hb : b ≠ 0) (flat : Bool) :
    sdF flat b 1 = ((if flat then flatConst b else 1 : ℝ) : ℂ) := by
  have hEV := Conjectures.Goldbach.KcOmegaEulerValue b hb
  obtain ⟨_, _, hlim_all⟩ := sdG_tendsto_and_bound b hb flat
  have hlimC : Filter.Tendsto (sdGpart flat b 1) Filter.atTop (nhds (sdG flat b 1)) :=
    (hlim_all 1 (by norm_num)).1
  have hG2 : Complex.Gamma (1 + (1 : ℂ)) = 1 := by
    have h1 : (1 : ℂ) + 1 = ((1 : ℕ) : ℂ) + 1 := by norm_num
    rw [h1, Complex.Gamma_nat_eq_factorial 1]
    simp
  unfold sdF
  rw [hG2, div_one]
  cases flat
  · simp only [Bool.false_eq_true, ↓reduceIte, Complex.ofReal_one]
    let g1 : ℕ → ℝ := fun p =>
      if Nat.Prime p then (1 - 1 / (p : ℝ)) *
        (if p = 2 then 1 else if (p : ℤ) ∣ b then 1 else ((p : ℝ) - 1) / ((p : ℝ) - 2)) else 1
    have hg1_pos : ∀ p : ℕ, 0 < g1 p := fun p => by
      dsimp only [g1]
      by_cases hpr : Nat.Prime p
      · rw [ite_eq_left hpr]
        by_cases hp2 : p = 2
        · subst hp2; norm_num
        · rw [ite_eq_right hp2]
          have hp3 : (3 : ℝ) ≤ (p : ℝ) := by
            have := hpr.two_le; exact_mod_cast (show 3 ≤ p by omega)
          have h1 : 0 < 1 - 1 / (p : ℝ) := by
            have := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) (by linarith : (2 : ℝ) ≤ (p : ℝ))
            linarith
          by_cases hpb : (p : ℤ) ∣ b
          · rw [ite_eq_left hpb, mul_one]; exact h1
          · rw [ite_eq_right hpb]; exact mul_pos h1 (div_pos (by linarith) (by linarith))
      · rw [ite_eq_right hpr]; norm_num
    have hsumm : Summable (fun p : ℕ => Real.log (g1 p)) := by
      have h1 : Summable (fun p : ℕ => (1 : ℝ) / (p : ℝ) ^ 2) :=
        Real.summable_one_div_nat_pow.mpr (by norm_num)
      refine Summable.of_norm_bounded_eventually (h1.mul_left 4) ?_
      rw [Nat.cofinite_eq_atTop]
      filter_upwards [Filter.eventually_ge_atTop (max 4 (Int.natAbs b + 1))] with p hp
      have hp4 : 4 ≤ p := (le_max_left _ _).trans hp
      have hpgt : Int.natAbs b < p := by have := (le_max_right _ _).trans hp; omega
      have hnd : ¬ ((p : ℤ) ∣ b) := fun hd => by
        have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr hb) (Int.ofNat_dvd_left.mp hd)
        omega
      dsimp only [g1]
      by_cases hpr : Nat.Prime p
      · rw [ite_eq_left hpr, ite_eq_right (by omega : p ≠ 2), ite_eq_right hnd]
        have hpR : (4 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp4
        have hval : (1 - 1 / (p : ℝ)) * (((p : ℝ) - 1) / ((p : ℝ) - 2)) =
            1 + 1 / ((p : ℝ) * ((p : ℝ) - 2)) := by
          field_simp [show (p : ℝ) ≠ 0 by linarith, show (p : ℝ) - 2 ≠ 0 by linarith]; ring
        have hpos_d : 0 < 1 / ((p : ℝ) * ((p : ℝ) - 2)) :=
          div_pos one_pos (mul_pos (by linarith) (by linarith))
        rw [hval, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg (by linarith))]
        have hlog := Real.log_le_sub_one_of_pos (show 0 < 1 + 1 / ((p : ℝ) * ((p : ℝ) - 2)) by linarith)
        have hle2 : 1 / ((p : ℝ) * ((p : ℝ) - 2)) ≤ 4 * (1 / (p : ℝ) ^ 2) := by
          rw [mul_one_div, div_le_div_iff₀ (by nlinarith) (by positivity)]
          nlinarith
        linarith
      · rw [ite_eq_right hpr, Real.log_one, norm_zero]
        positivity
    have hhas : HasProd g1 (Real.exp (∑' p : ℕ, Real.log (g1 p))) := by
      have h := hsumm.hasSum.rexp
      have heq : (Real.exp ∘ fun p : ℕ => Real.log (g1 p)) = g1 := by
        ext p; exact Real.exp_log (hg1_pos p)
      rwa [heq] at h
    have hlimR : Filter.Tendsto (fun y : ℕ => ((∏ p ∈ Finset.range y, g1 p : ℝ) : ℂ))
        Filter.atTop (nhds ((∏' p : ℕ, g1 p : ℝ) : ℂ)) := by
      have h1 := hhas.tendsto_prod_nat
      rw [hhas.tprod_eq]
      exact (Complex.continuous_ofReal.tendsto _).comp h1
    have hpart_eq : ∀ y : ℕ, sdGpart false b 1 y = ((∏ p ∈ Finset.range y, g1 p : ℝ) : ℂ) := fun y => by
      rw [sdGpart_eq_prod_sdFac, Complex.ofReal_prod]
      refine Finset.prod_congr rfl fun p _ => ?_
      dsimp only [sdFac, sdPhi, g1]
      by_cases hpr : Nat.Prime p
      · rw [ite_eq_left hpr, ite_eq_left hpr, one_mul, ← Complex.ofReal_exp]
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpr.two_le
        have hpos : 0 < 1 - 1 / (p : ℝ) := by
          have := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hp2; linarith
        rw [Real.exp_log hpos]
        by_cases h2 : p = 2
        · subst h2
          simp only [lt_self_iff_false, false_and, ↓reduceIte, Bool.false_eq_true]
          by_cases hbe : Even b
          · rw [ite_eq_left hbe]; norm_num
          · rw [ite_eq_right hbe]; norm_num
        · have hgt2 : 2 < p := by have := hpr.two_le; omega
          by_cases hpb : (p : ℤ) ∣ b
          · simp only [hgt2, hpb, not_true_eq_false, and_false, ↓reduceIte, h2, mul_one]
          · simp only [hgt2, hpb, not_false_eq_true, and_self, ↓reduceIte, Bool.false_eq_true, h2]
            have hpR : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hgt2
            push_cast
            have h1 : (p : ℂ) - 1 ≠ 0 := by
              intro h0
              have := congrArg Complex.re h0; simp at this; linarith
            have h2c : (p : ℂ) - 2 ≠ 0 := by
              intro h0
              have := congrArg Complex.re h0; simp at this; linarith
            congr 1; field_simp [h1, h2c]; ring
      · rw [ite_eq_right hpr, ite_eq_right hpr, Complex.ofReal_one]
    have heq_lim : sdG false b 1 = ((∏' p : ℕ, g1 p : ℝ) : ℂ) :=
      tendsto_nhds_unique hlimC (hlimR.congr fun y => (hpart_eq y).symm)
    rw [heq_lim, ← Complex.ofReal_mul]
    have hR : Sb b * (∏' p : ℕ, g1 p) = 1 := by
      unfold Sb C2 KcOmegaTargetModmV2.PrincipalMuPhi.C2
      exact hEV.1
    rw [hR, Complex.ofReal_one]
  · simp only [↓reduceIte]
    let g2 : ℕ → ℝ := fun p =>
      if Nat.Prime p then (1 - 1 / (p : ℝ)) *
        (if p = 2 then (if Even b then 1 else 1 / 2)
         else if (p : ℤ) ∣ b then 1 else 1 + ((p : ℝ) - 1) / (((p : ℝ) - 2) * (p : ℝ))) else 1
    have hg2_pos : ∀ p : ℕ, 0 < g2 p := fun p => by
      dsimp only [g2]
      by_cases hpr : Nat.Prime p
      · rw [ite_eq_left hpr]
        by_cases hp2 : p = 2
        · subst hp2
          by_cases hbe : Even b
          · rw [ite_eq_left rfl, ite_eq_left hbe]; norm_num
          · rw [ite_eq_left rfl, ite_eq_right hbe]; norm_num
        · rw [ite_eq_right hp2]
          have hp3 : (3 : ℝ) ≤ (p : ℝ) := by
            have := hpr.two_le; exact_mod_cast (show 3 ≤ p by omega)
          have h1 : 0 < 1 - 1 / (p : ℝ) := by
            have := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) (by linarith : (2 : ℝ) ≤ (p : ℝ))
            linarith
          by_cases hpb : (p : ℤ) ∣ b
          · rw [ite_eq_left hpb, mul_one]; exact h1
          · rw [ite_eq_right hpb]
            have h2 : 0 < 1 + ((p : ℝ) - 1) / (((p : ℝ) - 2) * (p : ℝ)) := by
              have : 0 ≤ ((p : ℝ) - 1) / (((p : ℝ) - 2) * (p : ℝ)) := div_nonneg (by linarith) (by nlinarith)
              linarith
            exact mul_pos h1 h2
      · rw [ite_eq_right hpr]; norm_num
    have hsumm : Summable (fun p : ℕ => Real.log (g2 p)) := by
      have h1 : Summable (fun p : ℕ => (1 : ℝ) / (p : ℝ) ^ 2) :=
        Real.summable_one_div_nat_pow.mpr (by norm_num)
      refine Summable.of_norm_bounded_eventually (h1.mul_left 4) ?_
      rw [Nat.cofinite_eq_atTop]
      filter_upwards [Filter.eventually_ge_atTop (max 4 (Int.natAbs b + 1))] with p hp
      have hp4 : 4 ≤ p := (le_max_left _ _).trans hp
      have hpgt : Int.natAbs b < p := by have := (le_max_right _ _).trans hp; omega
      have hnd : ¬ ((p : ℤ) ∣ b) := fun hd => by
        have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr hb) (Int.ofNat_dvd_left.mp hd)
        omega
      dsimp only [g2]
      by_cases hpr : Nat.Prime p
      · rw [ite_eq_left hpr, ite_eq_right (by omega : p ≠ 2), ite_eq_right hnd]
        have hpR : (4 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp4
        have hval : (1 - 1 / (p : ℝ)) * (1 + ((p : ℝ) - 1) / (((p : ℝ) - 2) * (p : ℝ))) =
            1 + 1 / ((p : ℝ) ^ 2 * ((p : ℝ) - 2)) := by
          field_simp [show (p : ℝ) ≠ 0 by linarith, show (p : ℝ) - 2 ≠ 0 by linarith]; ring
        have hpos_d : 0 < 1 / ((p : ℝ) ^ 2 * ((p : ℝ) - 2)) :=
          div_pos one_pos (mul_pos (by positivity) (by linarith))
        rw [hval, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg (by linarith))]
        have hlog := Real.log_le_sub_one_of_pos (show 0 < 1 + 1 / ((p : ℝ) ^ 2 * ((p : ℝ) - 2)) by linarith)
        have hle2 : 1 / ((p : ℝ) ^ 2 * ((p : ℝ) - 2)) ≤ 4 * (1 / (p : ℝ) ^ 2) := by
          rw [mul_one_div, div_le_div_iff₀ (by nlinarith) (by positivity)]
          nlinarith
        linarith
      · rw [ite_eq_right hpr, Real.log_one, norm_zero]
        positivity
    have hhas : HasProd g2 (Real.exp (∑' p : ℕ, Real.log (g2 p))) := by
      have h := hsumm.hasSum.rexp
      have heq : (Real.exp ∘ fun p : ℕ => Real.log (g2 p)) = g2 := by
        ext p; exact Real.exp_log (hg2_pos p)
      rwa [heq] at h
    have hlimR : Filter.Tendsto (fun y : ℕ => ((∏ p ∈ Finset.range y, g2 p : ℝ) : ℂ))
        Filter.atTop (nhds ((∏' p : ℕ, g2 p : ℝ) : ℂ)) := by
      have h1 := hhas.tendsto_prod_nat
      rw [hhas.tprod_eq]
      exact (Complex.continuous_ofReal.tendsto _).comp h1
    have hpart_eq : ∀ y : ℕ, sdGpart true b 1 y = ((∏ p ∈ Finset.range y, g2 p : ℝ) : ℂ) := fun y => by
      rw [sdGpart_eq_prod_sdFac, Complex.ofReal_prod]
      refine Finset.prod_congr rfl fun p _ => ?_
      dsimp only [sdFac, sdPhi, g2]
      by_cases hpr : Nat.Prime p
      · rw [ite_eq_left hpr, ite_eq_left hpr, one_mul, ← Complex.ofReal_exp]
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpr.two_le
        have hpos : 0 < 1 - 1 / (p : ℝ) := by
          have := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hp2; linarith
        rw [Real.exp_log hpos]
        by_cases h2 : p = 2
        · subst h2
          simp only [lt_self_iff_false, false_and, ↓reduceIte]
          by_cases hbe : Even b
          · rw [ite_eq_left hbe, ite_eq_left hbe]; norm_num
          · rw [ite_eq_right hbe, ite_eq_right hbe]; norm_num
        · have hgt2 : 2 < p := by have := hpr.two_le; omega
          by_cases hpb : (p : ℤ) ∣ b
          · simp only [hgt2, hpb, not_true_eq_false, and_false, ↓reduceIte, h2, mul_one]
          · simp only [hgt2, hpb, not_false_eq_true, and_self, ↓reduceIte, h2]
            push_cast; ring
      · rw [ite_eq_right hpr, ite_eq_right hpr, Complex.ofReal_one]
    have heq_lim : sdG true b 1 = ((∏' p : ℕ, g2 p : ℝ) : ℂ) :=
      tendsto_nhds_unique hlimC (hlimR.congr fun y => (hpart_eq y).symm)
    rw [heq_lim, ← Complex.ofReal_mul]
    have hR : Sb b * (∏' p : ℕ, g2 p) = flatConst b := by
      unfold Sb C2 KcOmegaTargetModmV2.PrincipalMuPhi.C2 flatConst
      exact hEV.2
    rw [hR]

private lemma norm_prod_sub_one_le {s : Finset ℕ} {a : ℕ → ℂ} :
    ‖(∏ p ∈ s, (1 + a p)) - 1‖ ≤ Real.exp (∑ p ∈ s, ‖a p‖) - 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x u hx ih =>
    rw [Finset.prod_insert hx, Finset.sum_insert hx]
    set P := ∏ p ∈ u, (1 + a p)
    set S := ∑ p ∈ u, ‖a p‖
    have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ => norm_nonneg _
    have hrew : (1 + a x) * P - 1 = (P - 1) + a x * (P - 1) + a x := by ring
    rw [hrew]
    have h1 : ‖(P - 1) + a x * (P - 1) + a x‖ ≤ ‖P - 1‖ + ‖a x‖ * ‖P - 1‖ + ‖a x‖ := by
      calc _ ≤ ‖(P - 1) + a x * (P - 1)‖ + ‖a x‖ := norm_add_le _ _
        _ ≤ (‖P - 1‖ + ‖a x * (P - 1)‖) + ‖a x‖ := by linarith [norm_add_le (P - 1) (a x * (P - 1))]
        _ = ‖P - 1‖ + ‖a x‖ * ‖P - 1‖ + ‖a x‖ := by rw [norm_mul]
    have hexp_x : 1 + ‖a x‖ ≤ Real.exp ‖a x‖ := by linarith [Real.add_one_le_exp ‖a x‖]
    calc ‖(P - 1) + a x * (P - 1) + a x‖
        ≤ (1 + ‖a x‖) * ‖P - 1‖ + ‖a x‖ := by linarith
      _ ≤ (1 + ‖a x‖) * (Real.exp S - 1) + ‖a x‖ := by
          linarith [mul_le_mul_of_nonneg_left ih (by positivity : 0 ≤ 1 + ‖a x‖)]
      _ = (1 + ‖a x‖) * Real.exp S - 1 := by ring
      _ ≤ Real.exp ‖a x‖ * Real.exp S - 1 := by
          linarith [mul_le_mul_of_nonneg_right hexp_x (Real.exp_nonneg S)]
      _ = Real.exp (‖a x‖ + S) - 1 := by rw [Real.exp_add]

private lemma sdFac_sub_one_le {flat : Bool} {b : ℤ} (hb : b ≠ 0) {ξ : ℂ} (hξ : ‖ξ‖ ≤ 5 / 4)
    {p : ℕ} (hp : max 8 (Int.natAbs b + 1) ≤ p) :
    ‖sdFac flat b ξ p - 1‖ ≤ 80 / (p : ℝ) ^ 2 := by
  unfold sdFac sdPhi
  by_cases hpr : Nat.Prime p
  · rw [ite_eq_left hpr]
    have hp8 : 8 ≤ p := (le_max_left _ _).trans hp
    have hpR : (8 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp8
    have hgt2 : 2 < p := by omega
    have hnd : ¬ ((p : ℤ) ∣ b) := fun hd => by
      have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr hb) (Int.ofNat_dvd_left.mp hd)
      have : Int.natAbs b + 1 ≤ p := (le_max_right _ _).trans hp
      omega
    rw [ite_eq_left ⟨hgt2, hnd⟩]
    set t : ℝ := 1 / (p : ℝ)
    have ht_pos : 0 < t := by dsimp only [t]; positivity
    have ht_le : t ≤ 1 / 8 := by
      dsimp only [t]; exact one_div_le_one_div_of_le (by norm_num) hpR
    have hlog := Real.abs_log_sub_add_sum_range_le (x := t) (by rw [abs_of_nonneg ht_pos.le]; linarith) 1
    simp only [Finset.sum_range_one, zero_add, Nat.cast_zero, pow_one, div_one, abs_of_nonneg ht_pos.le] at hlog
    rw [show (1 : ℕ) + 1 = 2 from rfl] at hlog
    have hlog_err : |t + Real.log (1 - t)| ≤ 2 * t ^ 2 := by
      refine hlog.trans ?_
      rw [div_le_iff₀ (by linarith : 0 < 1 - t)]
      nlinarith [sq_nonneg t]
    have hlog_bd : |Real.log (1 - t)| ≤ 2 * t := by
      rw [abs_le] at hlog_err ⊢; constructor <;> nlinarith [sq_nonneg t]
    set u : ℂ := ξ * (Real.log (1 - t) : ℂ)
    have hu_bd : ‖u‖ ≤ 5 / 2 * t := by
      dsimp only [u]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc ‖ξ‖ * |Real.log (1 - t)| ≤ (5 / 4) * (2 * t) := mul_le_mul hξ hlog_bd (abs_nonneg _) (by norm_num)
        _ = 5 / 2 * t := by ring
    have hu_le1 : ‖u‖ ≤ 1 := by linarith
    have hexp_err : ‖Complex.exp u - (1 + u)‖ ≤ ‖u‖ ^ 2 := by
      have h := Complex.norm_exp_sub_one_sub_id_le hu_le1
      have hrew : Complex.exp u - (1 + u) = Complex.exp u - 1 - u := by ring
      rw [hrew]; exact h
    have hexp_m1 : ‖Complex.exp u - 1‖ ≤ 2 * ‖u‖ := Complex.norm_exp_sub_one_le hu_le1
    have hu_sub : ‖u + ξ * (t : ℂ)‖ ≤ (5 / 2) * t ^ 2 := by
      have heq : u + ξ * (t : ℂ) = ξ * ((t + Real.log (1 - t) : ℝ) : ℂ) := by
        dsimp only [u]; push_cast; ring
      rw [heq, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc ‖ξ‖ * |t + Real.log (1 - t)| ≤ (5 / 4) * (2 * t ^ 2) :=
            mul_le_mul hξ hlog_err (abs_nonneg _) (by norm_num)
        _ = (5 / 2) * t ^ 2 := by ring
    set A : ℂ := if flat then ((p : ℂ) - 1) * ξ / (((p : ℂ) - 2) * (p : ℂ))
                 else ((p : ℂ) - 1) * ξ / (((p : ℂ) - 2) * ((p : ℂ) - ξ))
    have hphi_eq : (if flat then 1 + ((p : ℂ) - 1) * ξ / (((p : ℂ) - 2) * (p : ℂ))
        else 1 + ((p : ℂ) - 1) * ξ / (((p : ℂ) - 2) * ((p : ℂ) - ξ))) = 1 + A := by
      cases flat <;> rfl
    rw [hphi_eq]
    have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hp2_ne : (p : ℂ) - 2 ≠ 0 := by
      intro h0; have := congrArg Complex.re h0; simp at this; linarith
    have hpξ_norm : (p : ℝ) / 2 ≤ ‖(p : ℂ) - ξ‖ := by
      have h := norm_sub_norm_le (p : ℂ) ξ
      rw [Complex.norm_natCast] at h; linarith
    have hpξ_ne : (p : ℂ) - ξ ≠ 0 := norm_pos_iff.mp (by linarith)
    have hp2_norm : (p : ℝ) / 2 ≤ ‖(p : ℂ) - 2‖ := by
      have heq : (p : ℂ) - 2 = (((p : ℝ) - 2 : ℝ) : ℂ) := by push_cast; rfl
      rw [heq, Complex.norm_real, Real.norm_of_nonneg (by linarith)]; linarith
    have hA_bd : ‖A‖ ≤ 5 * t := by
      cases flat
      · dsimp only [A]; simp only [Bool.false_eq_true, ↓reduceIte]
        rw [norm_div, norm_mul, norm_mul]
        have hnum : ‖(p : ℂ) - 1‖ ≤ (p : ℝ) := by
          have heq : (p : ℂ) - 1 = (((p : ℝ) - 1 : ℝ) : ℂ) := by push_cast; rfl
          rw [heq, Complex.norm_real, Real.norm_of_nonneg (by linarith)]; linarith
        have hden : (p : ℝ) ^ 2 / 4 ≤ ‖(p : ℂ) - 2‖ * ‖(p : ℂ) - ξ‖ := by nlinarith
        calc ‖(p : ℂ) - 1‖ * ‖ξ‖ / (‖(p : ℂ) - 2‖ * ‖(p : ℂ) - ξ‖)
            ≤ (p : ℝ) * (5 / 4) / ((p : ℝ) ^ 2 / 4) :=
              div_le_div₀ (by positivity) (mul_le_mul hnum hξ (norm_nonneg _) (by linarith)) (by positivity) hden
          _ = 5 * t := by dsimp only [t]; field_simp [show (p : ℝ) ≠ 0 by linarith]
      · dsimp only [A]; simp only [↓reduceIte]
        rw [norm_div, norm_mul, norm_mul, Complex.norm_natCast]
        have hnum : ‖(p : ℂ) - 1‖ ≤ (p : ℝ) := by
          have heq : (p : ℂ) - 1 = (((p : ℝ) - 1 : ℝ) : ℂ) := by push_cast; rfl
          rw [heq, Complex.norm_real, Real.norm_of_nonneg (by linarith)]; linarith
        have hden : (p : ℝ) ^ 2 / 2 ≤ ‖(p : ℂ) - 2‖ * (p : ℝ) := by nlinarith
        calc ‖(p : ℂ) - 1‖ * ‖ξ‖ / (‖(p : ℂ) - 2‖ * (p : ℝ))
            ≤ (p : ℝ) * (5 / 4) / ((p : ℝ) ^ 2 / 2) :=
              div_le_div₀ (by positivity) (mul_le_mul hnum hξ (norm_nonneg _) (by linarith)) (by positivity) hden
          _ = (5 / 2) * t := by dsimp only [t]; field_simp [show (p : ℝ) ≠ 0 by linarith]; ring
          _ ≤ 5 * t := by linarith
    have hA_sub : ‖A - ξ * (t : ℂ)‖ ≤ 20 * t ^ 2 := by
      cases flat
      · dsimp only [A]; simp only [Bool.false_eq_true, ↓reduceIte]
        have hid : ((p : ℂ) - 1) * ξ / (((p : ℂ) - 2) * ((p : ℂ) - ξ)) - ξ * (t : ℂ) =
            ξ * ((p : ℂ) + ξ * (p : ℂ) - 2 * ξ) / (((p : ℂ) - 2) * ((p : ℂ) - ξ) * (p : ℂ)) := by
          dsimp only [t]; push_cast; field_simp [hp_ne, hp2_ne, hpξ_ne]; ring
        rw [hid, norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_natCast]
        have hmid : ‖(p : ℂ) + ξ * (p : ℂ) - 2 * ξ‖ ≤ 3 * (p : ℝ) := by
          calc _ ≤ ‖(p : ℂ) + ξ * (p : ℂ)‖ + ‖2 * ξ‖ := norm_sub_le _ _
            _ ≤ (‖(p : ℂ)‖ + ‖ξ * (p : ℂ)‖) + ‖(2 : ℂ)‖ * ‖ξ‖ := by
                rw [← norm_mul]; linarith [norm_add_le (p : ℂ) (ξ * (p : ℂ))]
            _ = (p : ℝ) + ‖ξ‖ * (p : ℝ) + 2 * ‖ξ‖ := by
                rw [norm_mul, Complex.norm_natCast]; norm_num
            _ ≤ 3 * (p : ℝ) := by nlinarith
        have hden : (p : ℝ) ^ 3 / 4 ≤ ‖(p : ℂ) - 2‖ * ‖(p : ℂ) - ξ‖ * (p : ℝ) := by
          have h1 : (p : ℝ) ^ 2 / 4 ≤ ‖(p : ℂ) - 2‖ * ‖(p : ℂ) - ξ‖ := by nlinarith
          nlinarith
        calc ‖ξ‖ * ‖(p : ℂ) + ξ * (p : ℂ) - 2 * ξ‖ / (‖(p : ℂ) - 2‖ * ‖(p : ℂ) - ξ‖ * (p : ℝ))
            ≤ (5 / 4) * (3 * (p : ℝ)) / ((p : ℝ) ^ 3 / 4) :=
              div_le_div₀ (by positivity) (mul_le_mul hξ hmid (norm_nonneg _) (by norm_num)) (by positivity) hden
          _ = 15 * t ^ 2 := by dsimp only [t]; field_simp [show (p : ℝ) ≠ 0 by linarith]; ring
          _ ≤ 20 * t ^ 2 := by nlinarith [sq_nonneg t]
      · dsimp only [A]; simp only [↓reduceIte]
        have hid : ((p : ℂ) - 1) * ξ / (((p : ℂ) - 2) * (p : ℂ)) - ξ * (t : ℂ) =
            ξ / (((p : ℂ) - 2) * (p : ℂ)) := by
          dsimp only [t]; push_cast; field_simp [hp_ne, hp2_ne]; ring
        rw [hid, norm_div, norm_mul, Complex.norm_natCast]
        have hden : (p : ℝ) ^ 2 / 2 ≤ ‖(p : ℂ) - 2‖ * (p : ℝ) := by nlinarith
        calc ‖ξ‖ / (‖(p : ℂ) - 2‖ * (p : ℝ))
            ≤ (5 / 4) / ((p : ℝ) ^ 2 / 2) := div_le_div₀ (by positivity) hξ (by positivity) hden
          _ = (5 / 2) * t ^ 2 := by dsimp only [t]; field_simp [show (p : ℝ) ≠ 0 by linarith]; ring
          _ ≤ 20 * t ^ 2 := by nlinarith [sq_nonneg t]
    have hdecomp : Complex.exp u * (1 + A) - 1 =
        (Complex.exp u - (1 + u)) + (u + ξ * (t : ℂ)) + (A - ξ * (t : ℂ)) + (Complex.exp u - 1) * A := by ring
    rw [hdecomp]
    have htri : ‖(Complex.exp u - (1 + u)) + (u + ξ * (t : ℂ)) + (A - ξ * (t : ℂ)) + (Complex.exp u - 1) * A‖ ≤
        ‖Complex.exp u - (1 + u)‖ + ‖u + ξ * (t : ℂ)‖ + ‖A - ξ * (t : ℂ)‖ + ‖Complex.exp u - 1‖ * ‖A‖ := by
      calc _ ≤ ‖(Complex.exp u - (1 + u)) + (u + ξ * (t : ℂ)) + (A - ξ * (t : ℂ))‖ + ‖(Complex.exp u - 1) * A‖ :=
            norm_add_le _ _
        _ ≤ (‖(Complex.exp u - (1 + u)) + (u + ξ * (t : ℂ))‖ + ‖A - ξ * (t : ℂ)‖) + ‖Complex.exp u - 1‖ * ‖A‖ := by
            rw [norm_mul]; linarith [norm_add_le ((Complex.exp u - (1 + u)) + (u + ξ * (t : ℂ))) (A - ξ * (t : ℂ))]
        _ ≤ _ := by linarith [norm_add_le (Complex.exp u - (1 + u)) (u + ξ * (t : ℂ))]
    have hu2 : ‖u‖ ^ 2 ≤ (25 / 4) * t ^ 2 := by nlinarith [norm_nonneg u]
    have hmul_bd : ‖Complex.exp u - 1‖ * ‖A‖ ≤ 25 * t ^ 2 := by
      have h1 : ‖Complex.exp u - 1‖ ≤ 5 * t := by linarith
      exact (mul_le_mul h1 hA_bd (norm_nonneg _) (by positivity)).trans_eq (by ring)
    have htsq : t ^ 2 = 1 / (p : ℝ) ^ 2 := by dsimp only [t]; ring
    calc _ ≤ (25 / 4) * t ^ 2 + (5 / 2) * t ^ 2 + 20 * t ^ 2 + 25 * t ^ 2 := by linarith
      _ ≤ 80 * t ^ 2 := by nlinarith [sq_nonneg t]
      _ = 80 / (p : ℝ) ^ 2 := by rw [htsq]; ring
  · rw [ite_eq_right hpr, sub_self, norm_zero]
    positivity

private lemma sum_Ico_inv_sq_le_local {N₀ y : ℕ} (hN : 2 ≤ N₀) :
    ∑ p ∈ Finset.Ico N₀ y, (1 : ℝ) / (p : ℝ) ^ 2 ≤ 1 / ((N₀ - 1 : ℕ) : ℝ) := by
  have hstep : ∀ n : ℕ, N₀ ≤ n →
      ∑ p ∈ Finset.Ico N₀ n, (1 : ℝ) / (p : ℝ) ^ 2 ≤ 1 / ((N₀ - 1 : ℕ) : ℝ) - 1 / ((n - 1 : ℕ) : ℝ) := by
    intro n hn
    induction n with
    | zero => omega
    | succ m ih =>
      by_cases hm : m < N₀
      · have hmeq : N₀ = m + 1 := by omega
        subst hmeq
        rw [Finset.Ico_self, Finset.sum_empty, sub_self]
      · have hmN : N₀ ≤ m := by omega
        have hset : Finset.Ico N₀ (m + 1) = insert m (Finset.Ico N₀ m) := by
          ext p; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        have hnot : m ∉ Finset.Ico N₀ m := by simp
        rw [hset, Finset.sum_insert hnot]
        have hih := ih hmN
        have hm1 : 1 ≤ m - 1 := by omega
        have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
        have hm1pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr hm1
        have hsub : ((m + 1 - 1 : ℕ) : ℝ) = (m : ℝ) := by simp
        rw [hsub]
        have hterm : (1 : ℝ) / (m : ℝ) ^ 2 ≤ 1 / ((m - 1 : ℕ) : ℝ) - 1 / (m : ℝ) := by
          have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
          rw [hcast]
          have hdiff : 1 / ((m : ℝ) - 1) - 1 / (m : ℝ) = 1 / (((m : ℝ) - 1) * (m : ℝ)) := by
            field_simp [hmpos.ne', (by rw [← hcast]; exact hm1pos.ne' : (m : ℝ) - 1 ≠ 0)]; ring
          rw [hdiff]
          refine one_div_le_one_div_of_le (mul_pos (by rw [← hcast]; exact hm1pos) hmpos) ?_
          nlinarith
        linarith
  by_cases hy : N₀ ≤ y
  · have h1 := hstep y hy
    have hnn : (0 : ℝ) ≤ 1 / ((y - 1 : ℕ) : ℝ) := by positivity
    linarith
  · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]
    positivity

private lemma continuousAt_sdPhi_one (flat : Bool) (b : ℤ) (p : ℕ) :
    ContinuousAt (fun ξ : ℂ => sdPhi flat b ξ p) 1 := by
  by_cases hcond : 2 < p ∧ ¬ ((p : ℤ) ∣ b)
  · cases flat
    · have heq : (fun ξ : ℂ => sdPhi false b ξ p) =
          fun ξ : ℂ => 1 + ((p : ℂ) - 1) * ξ / (((p : ℂ) - 2) * ((p : ℂ) - ξ)) := by
        ext ξ; unfold sdPhi; rw [ite_eq_left hcond]; simp
      rw [heq]
      have hpR : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hcond.1
      have hden_ne : ((p : ℂ) - 2) * ((p : ℂ) - 1) ≠ 0 := by
        refine mul_ne_zero ?_ ?_
        · intro h0; have := congrArg Complex.re h0; simp at this; linarith
        · intro h0; have := congrArg Complex.re h0; simp at this; linarith
      have hnum : ContinuousAt (fun ξ : ℂ => ((p : ℂ) - 1) * ξ) 1 :=
        continuousAt_const.mul continuousAt_id
      have hden : ContinuousAt (fun ξ : ℂ => ((p : ℂ) - 2) * ((p : ℂ) - ξ)) 1 :=
        continuousAt_const.mul (continuousAt_const.sub continuousAt_id)
      exact continuousAt_const.add (hnum.div hden hden_ne)
    · have heq : (fun ξ : ℂ => sdPhi true b ξ p) =
          fun ξ : ℂ => 1 + ((p : ℂ) - 1) * ξ / (((p : ℂ) - 2) * (p : ℂ)) := by
        ext ξ; unfold sdPhi; rw [ite_eq_left hcond]; simp
      rw [heq]
      have hnum : ContinuousAt (fun ξ : ℂ => ((p : ℂ) - 1) * ξ) 1 :=
        continuousAt_const.mul continuousAt_id
      exact continuousAt_const.add (hnum.div_const _)
  · by_cases h2 : p = 2
    · by_cases hbe : Even b
      · have heq : (fun ξ : ℂ => sdPhi flat b ξ p) = fun _ => (1 : ℂ) := by
          ext ξ; unfold sdPhi; rw [ite_eq_right hcond, ite_eq_left h2, ite_eq_left hbe]
        rw [heq]; exact continuousAt_const
      · cases flat
        · have heq : (fun ξ : ℂ => sdPhi false b ξ p) = fun ξ : ℂ => (1 : ℂ) / (2 - ξ) := by
            ext ξ; unfold sdPhi; rw [ite_eq_right hcond, ite_eq_left h2, ite_eq_right hbe]; simp
          rw [heq]
          have h1 : ContinuousAt (fun _ : ℂ => (1 : ℂ)) 1 := continuousAt_const
          have h2c : ContinuousAt (fun ξ : ℂ => (2 : ℂ) - ξ) 1 :=
            (continuousAt_const : ContinuousAt (fun _ : ℂ => (2 : ℂ)) 1).sub continuousAt_id
          have hne : (2 : ℂ) - 1 ≠ 0 := by norm_num
          exact h1.div h2c hne
        · have heq : (fun ξ : ℂ => sdPhi true b ξ p) = fun _ => (1 : ℂ) / 2 := by
            ext ξ; unfold sdPhi; rw [ite_eq_right hcond, ite_eq_left h2, ite_eq_right hbe]; simp
          rw [heq]; exact continuousAt_const
    · have heq : (fun ξ : ℂ => sdPhi flat b ξ p) = fun _ => (1 : ℂ) := by
        ext ξ; unfold sdPhi; rw [ite_eq_right hcond, ite_eq_right h2]
      rw [heq]; exact continuousAt_const

private lemma continuousAt_sdFac_one (flat : Bool) (b : ℤ) (p : ℕ) :
    ContinuousAt (fun ξ : ℂ => sdFac flat b ξ p) 1 := by
  by_cases hpr : Nat.Prime p
  · have heq : (fun ξ : ℂ => sdFac flat b ξ p) =
        fun ξ : ℂ => Complex.exp (ξ * (Real.log (1 - 1 / (p : ℝ)) : ℂ)) * sdPhi flat b ξ p := by
      ext ξ; unfold sdFac; rw [ite_eq_left hpr]
    rw [heq]
    have h1 : ContinuousAt (fun ξ : ℂ => Complex.exp (ξ * (Real.log (1 - 1 / (p : ℝ)) : ℂ))) 1 :=
      Complex.continuous_exp.continuousAt.comp (continuousAt_id.mul continuousAt_const)
    exact h1.mul (continuousAt_sdPhi_one flat b p)
  · have heq : (fun ξ : ℂ => sdFac flat b ξ p) = fun _ => (1 : ℂ) := by
      ext ξ; unfold sdFac; rw [ite_eq_right hpr]
    rw [heq]; exact continuousAt_const

private lemma sdGpart_unif_bound (b : ℤ) (hb : b ≠ 0) (flat : Bool) :
    ∃ M₀ : ℝ, 1 ≤ M₀ ∧ ∀ ξ : ℂ, ‖ξ‖ ≤ 5 / 4 → ∀ N : ℕ, ‖sdGpart flat b ξ N‖ ≤ M₀ := by
  set P₀ := max 8 (Int.natAbs b + 1)
  have hP0_ge : 8 ≤ P₀ := le_max_left _ _
  have hlow_bd : ∀ p ∈ Finset.range P₀, ∃ C_p : ℝ, 1 ≤ C_p ∧ ∀ ξ : ℂ, ‖ξ‖ ≤ 5 / 4 → ‖sdFac flat b ξ p‖ ≤ C_p := by
    intro p _
    by_cases hpr : Nat.Prime p
    · have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpr.two_le
      refine ⟨Real.exp ((5 / 4 : ℝ) * |Real.log (1 - 1 / (p : ℝ))|) * (1 + 2 * (p : ℝ)), ?_, fun ξ hξ => ?_⟩
      · have h1 : 1 ≤ Real.exp ((5 / 4 : ℝ) * |Real.log (1 - 1 / (p : ℝ))|) :=
          Real.one_le_exp (by positivity)
        have h2 : 1 ≤ 1 + 2 * (p : ℝ) := by linarith
        nlinarith
      · unfold sdFac
        rw [ite_eq_left hpr, norm_mul, Complex.norm_exp]
        have hexp : Real.exp (ξ * (Real.log (1 - 1 / (p : ℝ)) : ℂ)).re ≤
            Real.exp ((5 / 4 : ℝ) * |Real.log (1 - 1 / (p : ℝ))|) := by
          refine Real.exp_le_exp.mpr ?_
          have h1 : (ξ * (Real.log (1 - 1 / (p : ℝ)) : ℂ)).re ≤ ‖ξ * (Real.log (1 - 1 / (p : ℝ)) : ℂ)‖ :=
            (abs_le.mp (Complex.abs_re_le_norm _)).2
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs] at h1
          exact h1.trans (mul_le_mul_of_nonneg_right hξ (abs_nonneg _))
        have hphi : ‖sdPhi flat b ξ p‖ ≤ 1 + 2 * (p : ℝ) := by
          unfold sdPhi
          split_ifs with h1 h2 h3 h4 h5
          · have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast h1.1
            have hden1 : (1 : ℝ) ≤ ‖(p : ℂ) - 2‖ := by
              have heq : (p : ℂ) - 2 = (((p : ℝ) - 2 : ℝ) : ℂ) := by push_cast; rfl
              rw [heq, Complex.norm_real, Real.norm_of_nonneg (by linarith)]; linarith
            have hnum1 : ‖(p : ℂ) - 1‖ ≤ (p : ℝ) := by
              have heq : (p : ℂ) - 1 = (((p : ℝ) - 1 : ℝ) : ℂ) := by push_cast; rfl
              rw [heq, Complex.norm_real, Real.norm_of_nonneg (by linarith)]; linarith
            refine (norm_add_le _ _).trans ?_
            rw [norm_one, norm_div, norm_mul, norm_mul, Complex.norm_natCast]
            have hfrac : ‖(p : ℂ) - 1‖ * ‖ξ‖ / (‖(p : ℂ) - 2‖ * (p : ℝ)) ≤ 2 * (p : ℝ) := by
              rw [div_le_iff₀ (mul_pos (by linarith) (by linarith))]
              have hA : ‖(p : ℂ) - 1‖ * ‖ξ‖ ≤ (p : ℝ) * (5 / 4) :=
                mul_le_mul hnum1 hξ (norm_nonneg _) (by linarith)
              have hB : (p : ℝ) ≤ ‖(p : ℂ) - 2‖ * (p : ℝ) := by nlinarith
              nlinarith
            linarith
          · have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast h1.1
            have hden1 : (1 : ℝ) ≤ ‖(p : ℂ) - 2‖ := by
              have heq : (p : ℂ) - 2 = (((p : ℝ) - 2 : ℝ) : ℂ) := by push_cast; rfl
              rw [heq, Complex.norm_real, Real.norm_of_nonneg (by linarith)]; linarith
            have hden2 : (1 : ℝ) ≤ ‖(p : ℂ) - ξ‖ := by
              have h := norm_sub_norm_le (p : ℂ) ξ; rw [Complex.norm_natCast] at h; linarith
            have hnum1 : ‖(p : ℂ) - 1‖ ≤ (p : ℝ) := by
              have heq : (p : ℂ) - 1 = (((p : ℝ) - 1 : ℝ) : ℂ) := by push_cast; rfl
              rw [heq, Complex.norm_real, Real.norm_of_nonneg (by linarith)]; linarith
            refine (norm_add_le _ _).trans ?_
            rw [norm_one, norm_div, norm_mul, norm_mul]
            have hfrac : ‖(p : ℂ) - 1‖ * ‖ξ‖ / (‖(p : ℂ) - 2‖ * ‖(p : ℂ) - ξ‖) ≤ 2 * (p : ℝ) := by
              rw [div_le_iff₀ (mul_pos (by linarith) (by linarith))]
              have hA : ‖(p : ℂ) - 1‖ * ‖ξ‖ ≤ (p : ℝ) * (5 / 4) :=
                mul_le_mul hnum1 hξ (norm_nonneg _) (by linarith)
              have hB : (1 : ℝ) ≤ ‖(p : ℂ) - 2‖ * ‖(p : ℂ) - ξ‖ := by nlinarith
              nlinarith
            linarith
          · rw [norm_one]; linarith
          · norm_num; linarith
          · rw [norm_div, norm_one]
            have h2ξ : (3 / 4 : ℝ) ≤ ‖(2 : ℂ) - ξ‖ := by
              have h := norm_sub_norm_le (2 : ℂ) ξ; norm_num at h; linarith
            have hdiv : 1 / ‖(2 : ℂ) - ξ‖ ≤ 4 / 3 := by
              rw [div_le_iff₀ (by linarith)]; linarith
            linarith
          · rw [norm_one]; linarith
        exact mul_le_mul hexp hphi (norm_nonneg _) (Real.exp_nonneg _)
    · refine ⟨1, le_rfl, fun ξ _ => ?_⟩
      unfold sdFac; rw [ite_eq_right hpr, norm_one]
  choose C_p hCp_ge1 hCp_bd using hlow_bd
  set C_low : ℝ := ∏ p ∈ (Finset.range P₀).attach, C_p p.1 p.2
  have hClow_ge1 : 1 ≤ C_low := by
    dsimp only [C_low]
    induction (Finset.range P₀).attach using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha]
      have := hCp_ge1 a.1 a.2
      nlinarith
  refine ⟨C_low * Real.exp 80, by have := Real.one_le_exp (show (0 : ℝ) ≤ 80 by norm_num); nlinarith, fun ξ hξ N => ?_⟩
  rw [sdGpart_eq_prod_sdFac, norm_prod]
  have hsplit_N : (∏ p ∈ Finset.range N, ‖sdFac flat b ξ p‖) =
      (∏ p ∈ (Finset.range N).filter (fun p => p < P₀), ‖sdFac flat b ξ p‖) *
      (∏ p ∈ (Finset.range N).filter (fun p => ¬ p < P₀), ‖sdFac flat b ξ p‖) :=
    (Finset.prod_filter_mul_prod_filter_not _ _ _).symm
  rw [hsplit_N]
  have hlow_le : (∏ p ∈ (Finset.range N).filter (fun p => p < P₀), ‖sdFac flat b ξ p‖) ≤ C_low := by
    have hsub : (Finset.range N).filter (fun p => p < P₀) ⊆ Finset.range P₀ := fun p hp =>
      Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
    have h1 : (∏ p ∈ (Finset.range N).filter (fun p => p < P₀), ‖sdFac flat b ξ p‖) ≤
        ∏ p ∈ (Finset.range N).filter (fun p => p < P₀), if h : p ∈ Finset.range P₀ then C_p p h else 1 := by
      refine prod_le_prod_nonneg (fun _ _ => norm_nonneg _) fun p hp => ?_
      have hp' : p ∈ Finset.range P₀ := hsub hp
      rw [dite_eq_left hp']; exact hCp_bd p hp' ξ hξ
    have h2 : (∏ p ∈ (Finset.range N).filter (fun p => p < P₀), if h : p ∈ Finset.range P₀ then C_p p h else 1) ≤
        ∏ p ∈ Finset.range P₀, if h : p ∈ Finset.range P₀ then C_p p h else 1 := by
      rw [← Finset.prod_sdiff hsub]
      have ha : 0 ≤ ∏ p ∈ (Finset.range N).filter (fun p => p < P₀),
          if h : p ∈ Finset.range P₀ then C_p p h else 1 :=
        Finset.prod_nonneg fun p hp => by
          have hp' := hsub hp; rw [dite_eq_left hp']; linarith [hCp_ge1 p hp']
      have hb' : 1 ≤ ∏ p ∈ Finset.range P₀ \ (Finset.range N).filter (fun p => p < P₀),
          if h : p ∈ Finset.range P₀ then C_p p h else 1 := by
        have hge1 : ∀ s : Finset ℕ, (∀ p ∈ s, p ∈ Finset.range P₀) →
            1 ≤ ∏ p ∈ s, if h : p ∈ Finset.range P₀ then C_p p h else 1 := by
          intro s hs
          induction s using Finset.induction_on with
          | empty => simp
          | insert a u ha ih =>
            rw [Finset.prod_insert ha]
            have ha' := hs a (Finset.mem_insert_self a u)
            rw [dite_eq_left ha']
            have := hCp_ge1 a ha'
            have := ih fun p hp => hs p (Finset.mem_insert_of_mem hp)
            nlinarith
        exact hge1 _ fun p hp => (Finset.mem_sdiff.mp hp).1
      nlinarith
    have h3 : (∏ p ∈ Finset.range P₀, if h : p ∈ Finset.range P₀ then C_p p h else 1) = C_low := by
      dsimp only [C_low]
      rw [← Finset.prod_attach (Finset.range P₀)]
      refine Finset.prod_congr rfl fun p _ => by rw [dite_eq_left p.2]
    exact h1.trans (h2.trans_eq h3)
  have hhi_le : (∏ p ∈ (Finset.range N).filter (fun p => ¬ p < P₀), ‖sdFac flat b ξ p‖) ≤ Real.exp 80 := by
    have hfilt_eq : (Finset.range N).filter (fun p => ¬ p < P₀) = Finset.Ico P₀ N := by
      ext p; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
    rw [hfilt_eq]
    have h1 : (∏ p ∈ Finset.Ico P₀ N, ‖sdFac flat b ξ p‖) ≤
        ∏ p ∈ Finset.Ico P₀ N, (1 + 80 / (p : ℝ) ^ 2) := by
      refine prod_le_prod_nonneg (fun _ _ => norm_nonneg _) fun p hp => ?_
      have hp_ge : P₀ ≤ p := (Finset.mem_Ico.mp hp).1
      have htri : ‖sdFac flat b ξ p‖ ≤ 1 + ‖sdFac flat b ξ p - 1‖ := by
        have := norm_add_le (1 : ℂ) (sdFac flat b ξ p - 1); simpa using this
      linarith [sdFac_sub_one_le (flat := flat) hb hξ hp_ge]
    have h2 : (∏ p ∈ Finset.Ico P₀ N, (1 + 80 / (p : ℝ) ^ 2)) ≤
        Real.exp (∑ p ∈ Finset.Ico P₀ N, 80 / (p : ℝ) ^ 2) := by
      rw [Real.exp_sum]
      refine prod_le_prod_nonneg (fun _ _ => by positivity) fun p _ => by
        linarith [Real.add_one_le_exp (80 / (p : ℝ) ^ 2)]
    have hsum_le : ∑ p ∈ Finset.Ico P₀ N, 80 / (p : ℝ) ^ 2 ≤ 80 := by
      have hrew : ∑ p ∈ Finset.Ico P₀ N, 80 / (p : ℝ) ^ 2 =
          80 * ∑ p ∈ Finset.Ico P₀ N, (1 : ℝ) / (p : ℝ) ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => by ring
      rw [hrew]
      have hinv := sum_Ico_inv_sq_le_local (N₀ := P₀) (y := N) (by omega)
      have hle1 : (1 : ℝ) / ((P₀ - 1 : ℕ) : ℝ) ≤ 1 :=
        div_le_one_of_le₀ (by exact_mod_cast (show 1 ≤ P₀ - 1 by omega)) (Nat.cast_nonneg _)
      linarith
    exact h1.trans (h2.trans (Real.exp_le_exp.mpr hsum_le))
  exact mul_le_mul hlow_le hhi_le (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by linarith)

lemma sdF_continuous_at_one (b : ℤ) (hb : b ≠ 0) (flat : Bool) :
    ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 4 ∧
      ∀ ξ : ℂ, ‖ξ - 1‖ ≤ δ → ‖sdF flat b ξ - sdF flat b 1‖ ≤ η := by
  set P₀ := max 8 (Int.natAbs b + 1)
  have hP0_ge : 8 ≤ P₀ := le_max_left _ _
  obtain ⟨M₀, hM0_ge1, hM0_bd⟩ := sdGpart_unif_bound b hb flat
  obtain ⟨_, _, hlim_all⟩ := sdG_tendsto_and_bound b hb flat
  have htail_bd : ∀ N₀ : ℕ, P₀ ≤ N₀ → ∀ ξ : ℂ, ‖ξ‖ ≤ 5 / 4 →
      ‖sdG flat b ξ - sdGpart flat b ξ N₀‖ ≤ M₀ * (Real.exp (80 / ((N₀ - 1 : ℕ) : ℝ)) - 1) := by
    intro N₀ hN0 ξ hξ
    have hlim := (hlim_all ξ (by linarith)).1
    have hlim_norm : Filter.Tendsto (fun y : ℕ => ‖sdGpart flat b ξ y - sdGpart flat b ξ N₀‖)
        Filter.atTop (nhds ‖sdG flat b ξ - sdGpart flat b ξ N₀‖) :=
      (hlim.sub tendsto_const_nhds).norm
    refine le_of_tendsto hlim_norm ?_
    filter_upwards [Filter.eventually_ge_atTop N₀] with y hy
    have hfac_split : sdGpart flat b ξ y =
        sdGpart flat b ξ N₀ * ∏ p ∈ Finset.Ico N₀ y, sdFac flat b ξ p := by
      rw [sdGpart_eq_prod_sdFac, sdGpart_eq_prod_sdFac]
      have hunion : Finset.range y = Finset.range N₀ ∪ Finset.Ico N₀ y := by
        ext p; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
      have hdisj : Disjoint (Finset.range N₀) (Finset.Ico N₀ y) :=
        Finset.disjoint_left.mpr fun p hp1 hp2 => by
          have := Finset.mem_range.mp hp1; have := (Finset.mem_Ico.mp hp2).1; omega
      rw [hunion, Finset.prod_union hdisj]
    have hdiff_eq : sdGpart flat b ξ y - sdGpart flat b ξ N₀ =
        sdGpart flat b ξ N₀ * ((∏ p ∈ Finset.Ico N₀ y, (1 + (sdFac flat b ξ p - 1))) - 1) := by
      rw [hfac_split]
      have hprod_eq : ∏ p ∈ Finset.Ico N₀ y, sdFac flat b ξ p =
          ∏ p ∈ Finset.Ico N₀ y, (1 + (sdFac flat b ξ p - 1)) :=
        Finset.prod_congr rfl fun _ _ => by ring
      rw [hprod_eq]; ring
    rw [hdiff_eq, norm_mul]
    have htail_p : ‖(∏ p ∈ Finset.Ico N₀ y, (1 + (sdFac flat b ξ p - 1))) - 1‖ ≤
        Real.exp (80 / ((N₀ - 1 : ℕ) : ℝ)) - 1 := by
      refine norm_prod_sub_one_le.trans ?_
      have hsum : ∑ p ∈ Finset.Ico N₀ y, ‖sdFac flat b ξ p - 1‖ ≤ 80 / ((N₀ - 1 : ℕ) : ℝ) := by
        calc _ ≤ ∑ p ∈ Finset.Ico N₀ y, 80 / (p : ℝ) ^ 2 :=
              Finset.sum_le_sum fun p hp => sdFac_sub_one_le hb hξ (hN0.trans (Finset.mem_Ico.mp hp).1)
          _ = 80 * ∑ p ∈ Finset.Ico N₀ y, (1 : ℝ) / (p : ℝ) ^ 2 := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => by ring
          _ ≤ 80 * (1 / ((N₀ - 1 : ℕ) : ℝ)) :=
              mul_le_mul_of_nonneg_left (sum_Ico_inv_sq_le_local (by omega)) (by norm_num)
          _ = 80 / ((N₀ - 1 : ℕ) : ℝ) := by ring
      linarith [Real.exp_le_exp.mpr hsum]
    exact mul_le_mul (hM0_bd ξ hξ N₀) htail_p (norm_nonneg _) (by linarith)
  have hG_cont : ContinuousAt (sdG flat b) 1 := by
    rw [Metric.continuousAt_iff]
    intro ε hε
    set N₀ : ℕ := max (max P₀ 82) (Nat.ceil (600 * M₀ / ε) + 2)
    have hN0_ge : P₀ ≤ N₀ := (le_max_left P₀ 82).trans (le_max_left _ _)
    have hN0_82 : 82 ≤ N₀ := (le_max_right P₀ 82).trans (le_max_left _ _)
    have htail_small : M₀ * (Real.exp (80 / ((N₀ - 1 : ℕ) : ℝ)) - 1) ≤ ε / 3 := by
      have hN1_pos : (0 : ℝ) < ((N₀ - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hN1_ge81 : (81 : ℝ) ≤ ((N₀ - 1 : ℕ) : ℝ) := by exact_mod_cast (show 81 ≤ N₀ - 1 by omega)
      have hN1_ge : 600 * M₀ / ε ≤ ((N₀ - 1 : ℕ) : ℝ) := by
        have h1 : Nat.ceil (600 * M₀ / ε) ≤ N₀ - 1 := by
          have := le_max_right (max P₀ 82) (Nat.ceil (600 * M₀ / ε) + 2); omega
        exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
      have harg_le1 : 80 / ((N₀ - 1 : ℕ) : ℝ) ≤ 1 := (div_le_one hN1_pos).mpr (by linarith)
      have hexp_m1 : Real.exp (80 / ((N₀ - 1 : ℕ) : ℝ)) - 1 ≤ 2 * (80 / ((N₀ - 1 : ℕ) : ℝ)) := by
        have h := Real.exp_bound (x := 80 / ((N₀ - 1 : ℕ) : ℝ)) (n := 1)
          (by rw [abs_of_nonneg (by positivity)]; exact harg_le1) (by norm_num)
        simp only [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
          abs_of_nonneg (show 0 ≤ 80 / ((N₀ - 1 : ℕ) : ℝ) by positivity),
          pow_one, Nat.succ_eq_add_one, Nat.factorial_one, Nat.cast_add, mul_one] at h
        have h1 := (abs_le.mp h).2
        norm_num at h1
        linarith
      have harg_small : 2 * (80 / ((N₀ - 1 : ℕ) : ℝ)) ≤ ε / (3 * M₀) := by
        have h1 : 600 * M₀ ≤ ((N₀ - 1 : ℕ) : ℝ) * ε := (div_le_iff₀ hε).mp hN1_ge
        rw [show 2 * (80 / ((N₀ - 1 : ℕ) : ℝ)) = 160 / ((N₀ - 1 : ℕ) : ℝ) by ring,
          div_le_div_iff₀ hN1_pos (by positivity)]
        nlinarith
      have hstep : M₀ * (Real.exp (80 / ((N₀ - 1 : ℕ) : ℝ)) - 1) ≤ M₀ * (ε / (3 * M₀)) :=
        mul_le_mul_of_nonneg_left (hexp_m1.trans harg_small) (by linarith)
      have heq : M₀ * (ε / (3 * M₀)) = ε / 3 := by field_simp [show M₀ ≠ 0 by linarith]
      linarith
    have hfin_cont : ContinuousAt (fun ξ : ℂ => sdGpart flat b ξ N₀) 1 := by
      have heq : (fun ξ : ℂ => sdGpart flat b ξ N₀) = fun ξ => ∏ p ∈ Finset.range N₀, sdFac flat b ξ p := by
        ext ξ; exact sdGpart_eq_prod_sdFac flat b ξ N₀
      rw [heq]
      exact continuousAt_finset_prod_local (Finset.range N₀) (fun p ξ => sdFac flat b ξ p) 1
        fun p _ => continuousAt_sdFac_one flat b p
    obtain ⟨δ₁, hδ1_pos, hδ1⟩ := Metric.continuousAt_iff.mp hfin_cont (ε / 3) (by positivity)
    refine ⟨min δ₁ (1 / 4), lt_min hδ1_pos (by norm_num), fun ξ hξ => ?_⟩
    have hξ_d1 : dist ξ 1 < δ₁ := lt_of_lt_of_le hξ (min_le_left _ _)
    have hξ_14 : ‖ξ - 1‖ < 1 / 4 := by
      simpa only [dist_eq_norm] using lt_of_lt_of_le hξ (min_le_right _ _)
    have hξ_54 : ‖ξ‖ ≤ 5 / 4 := by
      have h := norm_add_le (1 : ℂ) (ξ - 1)
      have h1 : (1 : ℂ) + (ξ - 1) = ξ := by ring
      rw [h1, norm_one] at h; linarith
    have h1 := htail_bd N₀ hN0_ge ξ hξ_54
    have h2 := htail_bd N₀ hN0_ge 1 (by norm_num)
    have h3 : ‖sdGpart flat b ξ N₀ - sdGpart flat b 1 N₀‖ < ε / 3 := by
      simpa only [dist_eq_norm] using hδ1 hξ_d1
    rw [dist_eq_norm]
    have htri : sdG flat b ξ - sdG flat b 1 =
        (sdG flat b ξ - sdGpart flat b ξ N₀) + (sdGpart flat b ξ N₀ - sdGpart flat b 1 N₀) -
        (sdG flat b 1 - sdGpart flat b 1 N₀) := by ring
    rw [htri]
    calc _ ≤ ‖(sdG flat b ξ - sdGpart flat b ξ N₀) + (sdGpart flat b ξ N₀ - sdGpart flat b 1 N₀)‖ +
              ‖sdG flat b 1 - sdGpart flat b 1 N₀‖ := norm_sub_le _ _
      _ ≤ ‖sdG flat b ξ - sdGpart flat b ξ N₀‖ + ‖sdGpart flat b ξ N₀ - sdGpart flat b 1 N₀‖ +
              ‖sdG flat b 1 - sdGpart flat b 1 N₀‖ := by
            linarith [norm_add_le (sdG flat b ξ - sdGpart flat b ξ N₀) (sdGpart flat b ξ N₀ - sdGpart flat b 1 N₀)]
      _ < ε := by linarith
  have hGamma_cont : ContinuousAt (fun ξ : ℂ => Complex.Gamma (1 + ξ)) 1 := by
    have hdiff : DifferentiableAt ℂ Complex.Gamma (1 + (1 : ℂ)) := by
      refine Complex.differentiableAt_Gamma _ fun m hm => ?_
      have hre := congrArg Complex.re hm
      simp at hre
      have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      linarith
    exact hdiff.continuousAt.comp (continuousAt_const.add continuousAt_id)
  have hGamma_ne : Complex.Gamma (1 + (1 : ℂ)) ≠ 0 := by
    have h1 : (1 : ℂ) + 1 = ((1 : ℕ) : ℂ) + 1 := by norm_num
    rw [h1, Complex.Gamma_nat_eq_factorial 1]; simp
  have hF_cont : ContinuousAt (sdF flat b) 1 := by
    unfold sdF
    exact (continuousAt_const.mul hG_cont).div hGamma_cont hGamma_ne
  intro η hη
  obtain ⟨δ₀, hδ0_pos, hδ0⟩ := Metric.continuousAt_iff.mp hF_cont η hη
  refine ⟨min (δ₀ / 2) (1 / 4), lt_min (by positivity) (by norm_num), min_le_right _ _, fun ξ hξ => ?_⟩
  have hlt : dist ξ 1 < δ₀ := by
    rw [dist_eq_norm]
    have hle : ‖ξ - 1‖ ≤ δ₀ / 2 := hξ.trans (min_le_left _ _)
    linarith
  exact (le_of_lt (by simpa only [dist_eq_norm] using hδ0 hlt))

/-! ### 3. Stirling Upper Bound and Central Poisson Window Lower Bound -/

private lemma log_one_add_sub_log_one_sub_ge {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    2 * t ≤ Real.log (1 + t) - Real.log (1 - t) := by
  let g : ℝ → ℝ := fun u => Real.log (1 + u) - Real.log (1 - u) - 2 * u
  have hderiv : ∀ u ∈ Set.Icc (0 : ℝ) t, HasDerivAt g (2 * u ^ 2 / (1 - u ^ 2)) u := by
    intro u hu
    have hu1 : 0 < 1 + u := by linarith [hu.1]
    have hu2 : 0 < 1 - u := by linarith [hu.2]
    have hd1 : HasDerivAt (fun x : ℝ => Real.log (1 + x)) (1 / (1 + u)) u := by
      have h := ((hasDerivAt_const u (1 : ℝ)).add (hasDerivAt_id u)).log hu1.ne'
      simpa using h
    have hd2 : HasDerivAt (fun x : ℝ => Real.log (1 - x)) (-1 / (1 - u)) u := by
      have h := ((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)).log hu2.ne'
      simpa using h
    have hd3 : HasDerivAt (fun x : ℝ => 2 * x) 2 u := by
      simpa using (hasDerivAt_id u).const_mul (2 : ℝ)
    convert (hd1.sub hd2).sub hd3 using 1
    field_simp [hu1.ne', hu2.ne', (show 1 - u ^ 2 ≠ 0 by nlinarith)]
    ring
  have hcont : ContinuousOn g (Set.Icc 0 t) := fun u hu => (hderiv u hu).continuousAt.continuousWithinAt
  have hmono : MonotoneOn g (Set.Icc 0 t) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 t) hcont ?_ ?_
    · intro u hu
      rw [interior_Icc] at hu
      exact (hderiv u ⟨hu.1.le, hu.2.le⟩).differentiableAt.differentiableWithinAt
    · intro u hu
      rw [interior_Icc] at hu
      rw [(hderiv u ⟨hu.1.le, hu.2.le⟩).deriv]
      have hden : 0 < 1 - u ^ 2 := by nlinarith [hu.1, hu.2, ht1]
      positivity
  have h0 : g 0 = 0 := by dsimp only [g]; simp
  have hge := hmono ⟨le_rfl, ht0⟩ ⟨ht0, le_rfl⟩ ht0
  dsimp only [g] at hge h0
  linarith

private lemma log_factorial_le_stirling {n : ℕ} (hn : 1 ≤ n) :
    Real.log (Nat.factorial n : ℝ) ≤ ((n : ℝ) + 1 / 2) * Real.log (n : ℝ) - (n : ℝ) + 1 := by
  induction n with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 0
    · subst hm; simp
    · have hm1 : 1 ≤ m := by omega
      have hih := ih hm1
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
      have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul hm1_pos.ne' (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))]
      set t : ℝ := 1 / (2 * (m : ℝ) + 1)
      have ht0 : 0 ≤ t := by dsimp only [t]; positivity
      have ht1 : t < 1 := by
        dsimp only [t]; rw [div_lt_one (by linarith)]; linarith
      have hratio : ((m + 1 : ℕ) : ℝ) / (m : ℝ) = (1 + t) / (1 - t) := by
        dsimp only [t]; push_cast
        have hden : 2 * (m : ℝ) + 1 ≠ 0 := by linarith
        field_simp [hm_pos.ne', hden]; ring
      have hlog_step : 1 ≤ ((m : ℝ) + 1 / 2) * (Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ)) := by
        rw [← Real.log_div hm1_pos.ne' hm_pos.ne', hratio,
          Real.log_div (by linarith) (by linarith)]
        have hge := log_one_add_sub_log_one_sub_ge ht0 ht1
        have hmul : ((m : ℝ) + 1 / 2) * (2 * t) = 1 := by
          dsimp only [t]; field_simp [show 2 * (m : ℝ) + 1 ≠ 0 by linarith]
        have h1 := mul_le_mul_of_nonneg_left hge (by linarith : (0 : ℝ) ≤ (m : ℝ) + 1 / 2)
        linarith
      push_cast at hlog_step ⊢
      linarith

lemma poisson_window_lower_bound {K L2 : ℝ} (hK : 0 < K) (hL2 : max 16 (4 * K ^ 2) ≤ L2)
    {r' : ℕ} (hwin : |(r' : ℝ) - L2| ≤ K * Real.sqrt L2) :
    Real.exp (-K ^ 2 - 1) / (2 * Real.sqrt L2) ≤
      Real.exp (-L2) * L2 ^ r' / (Nat.factorial r' : ℝ) := by
  have _ := hK
  have hL16 : 16 ≤ L2 := (le_max_left _ _).trans hL2
  have hL4K : 4 * K ^ 2 ≤ L2 := (le_max_right _ _).trans hL2
  have hLpos : 0 < L2 := by linarith
  have hsqrt_pos : 0 < Real.sqrt L2 := Real.sqrt_pos.mpr hLpos
  have hKsqrt_le : K * Real.sqrt L2 ≤ L2 / 2 := by
    have h1 : (K * Real.sqrt L2) ^ 2 ≤ (L2 / 2) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hLpos.le]; nlinarith
    nlinarith [mul_pos hK hsqrt_pos]
  have hr_abs := abs_le.mp hwin
  have hr_ge : L2 / 2 ≤ (r' : ℝ) := by linarith
  have hr_le : (r' : ℝ) ≤ 2 * L2 := by linarith
  have hr1 : 1 ≤ r' := by
    have : (1 : ℝ) ≤ (r' : ℝ) := by linarith
    exact_mod_cast this
  have hr_pos : (0 : ℝ) < (r' : ℝ) := by linarith
  set u : ℝ := ((r' : ℝ) - L2) / L2
  have h1u : 1 + u = (r' : ℝ) / L2 := by dsimp only [u]; field_simp [hLpos.ne']; ring
  have h1u_pos : 0 < 1 + u := by rw [h1u]; positivity
  have hu_sq : L2 * u ^ 2 ≤ K ^ 2 := by
    dsimp only [u]
    have h1 : ((r' : ℝ) - L2) ^ 2 ≤ K ^ 2 * L2 := by
      have ha : |((r' : ℝ) - L2)| ^ 2 ≤ (K * Real.sqrt L2) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) hwin 2
      rw [sq_abs, mul_pow, Real.sq_sqrt hLpos.le] at ha
      exact ha
    have hrew : L2 * (((r' : ℝ) - L2) / L2) ^ 2 = ((r' : ℝ) - L2) ^ 2 / L2 := by
      field_simp [hLpos.ne']
    rw [hrew, div_le_iff₀ hLpos]; exact h1
  have hkey : (r' : ℝ) * Real.log ((r' : ℝ) / L2) - ((r' : ℝ) - L2) ≤ K ^ 2 := by
    have hlog := Real.log_le_sub_one_of_pos h1u_pos
    have h1 : (1 + u) * Real.log (1 + u) - u ≤ u ^ 2 := by
      have h2 := mul_le_mul_of_nonneg_left (show Real.log (1 + u) ≤ u by linarith) h1u_pos.le
      nlinarith
    have h2 : L2 * ((1 + u) * Real.log (1 + u) - u) = (r' : ℝ) * Real.log ((r' : ℝ) / L2) - ((r' : ℝ) - L2) := by
      rw [h1u]; dsimp only [u]; field_simp [hLpos.ne']
    rw [← h2]
    exact (mul_le_mul_of_nonneg_left h1 hLpos.le).trans hu_sq
  have hst := log_factorial_le_stirling hr1
  have hsqrt_r : Real.sqrt (r' : ℝ) ≤ 2 * Real.sqrt L2 := by
    calc Real.sqrt (r' : ℝ) ≤ Real.sqrt (2 * L2) := Real.sqrt_le_sqrt hr_le
      _ ≤ Real.sqrt (4 * L2) := Real.sqrt_le_sqrt (by linarith)
      _ = 2 * Real.sqrt L2 := by
          rw [Real.sqrt_mul (by norm_num), show Real.sqrt (4 : ℝ) = 2 by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  have hlog_lhs : Real.log (Real.exp (-K ^ 2 - 1) / (2 * Real.sqrt L2)) ≤
      Real.log (Real.exp (-L2) * L2 ^ r' / (Nat.factorial r' : ℝ)) := by
    rw [Real.log_div (Real.exp_pos _).ne' (by positivity), Real.log_exp,
      Real.log_div (by positivity) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r')),
      Real.log_mul (Real.exp_pos _).ne' (pow_ne_zero r' hLpos.ne'), Real.log_exp, Real.log_pow]
    have hlog_sqrt : (1 / 2 : ℝ) * Real.log (r' : ℝ) ≤ Real.log (2 * Real.sqrt L2) := by
      have h1 : (1 / 2 : ℝ) * Real.log (r' : ℝ) = Real.log (Real.sqrt (r' : ℝ)) := by
        rw [Real.log_sqrt hr_pos.le]; ring
      rw [h1]
      exact Real.log_le_log (Real.sqrt_pos.mpr hr_pos) hsqrt_r
    have hlog_div : Real.log ((r' : ℝ) / L2) = Real.log (r' : ℝ) - Real.log L2 :=
      Real.log_div hr_pos.ne' hLpos.ne'
    rw [hlog_div] at hkey
    linarith
  have hpos1 : 0 < Real.exp (-K ^ 2 - 1) / (2 * Real.sqrt L2) := by positivity
  have hpos2 : 0 < Real.exp (-L2) * L2 ^ r' / (Nat.factorial r' : ℝ) := by positivity
  rw [← Real.exp_log hpos1, ← Real.exp_log hpos2]
  exact Real.exp_le_exp.mpr hlog_lhs

/-! ### 4. Discrete Fourier Inversion and Gaussian Arc Bounds -/

def zetaN (N : ℕ) (k : ℤ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (N : ℂ))

lemma norm_zetaN (N : ℕ) (k : ℤ) : ‖zetaN N k‖ = 1 := by
  unfold zetaN
  rw [Complex.norm_exp]
  have hre : (2 * Real.pi * Complex.I * (k : ℂ) / (N : ℂ)).re = 0 := by
    have heq : 2 * Real.pi * Complex.I * (k : ℂ) / (N : ℂ) =
        (((2 * Real.pi * (k : ℝ) / (N : ℝ) : ℝ) : ℂ)) * Complex.I := by push_cast; ring
    rw [heq]; simp
  rw [hre, Real.exp_zero]

lemma zetaN_mul (N : ℕ) (a b : ℤ) : zetaN N a * zetaN N b = zetaN N (a + b) := by
  unfold zetaN
  rw [← Complex.exp_add]
  congr 1; push_cast; ring

lemma zetaN_pow (N : ℕ) (a : ℤ) (n : ℕ) : (zetaN N a) ^ n = zetaN N (a * (n : ℤ)) := by
  induction n with
  | zero => unfold zetaN; simp
  | succ k ih =>
    rw [pow_succ, ih, zetaN_mul]
    congr 1; push_cast; ring

lemma zetaN_orthog {N : ℕ} (hN : 1 ≤ N) (a : ℤ) :
    (1 / (N : ℂ)) * ∑ m ∈ Finset.range N, zetaN N (a * (m : ℤ)) =
      if (N : ℤ) ∣ a then 1 else 0 := by
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsum_pow : (∑ m ∈ Finset.range N, zetaN N (a * (m : ℤ))) =
      ∑ m ∈ Finset.range N, (zetaN N a) ^ m :=
    Finset.sum_congr rfl fun m _ => (zetaN_pow N a m).symm
  rw [hsum_pow]
  by_cases hdvd : (N : ℤ) ∣ a
  · rw [ite_eq_left hdvd]
    obtain ⟨k, rfl⟩ := hdvd
    have h1 : zetaN N ((N : ℤ) * k) = 1 := by
      unfold zetaN
      have heq : 2 * Real.pi * Complex.I * ((((N : ℤ) * k : ℤ) : ℂ)) / (N : ℂ) =
          (k : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; field_simp [hN_ne]
      rw [heq]; exact Complex.exp_int_mul_two_pi_mul_I k
    simp only [h1, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    field_simp [hN_ne]
  · rw [ite_eq_right hdvd]
    have hne1 : zetaN N a ≠ 1 := by
      intro h1
      unfold zetaN at h1
      rw [Complex.exp_eq_one_iff] at h1
      obtain ⟨k, hk⟩ := h1
      have him := congrArg Complex.im hk
      have hlhs : (2 * Real.pi * Complex.I * (a : ℂ) / (N : ℂ)).im = 2 * Real.pi * (a : ℝ) / (N : ℝ) := by
        have heq : 2 * Real.pi * Complex.I * (a : ℂ) / (N : ℂ) =
            (((2 * Real.pi * (a : ℝ) / (N : ℝ) : ℝ) : ℂ)) * Complex.I := by push_cast; ring
        rw [heq]; simp
      have hrhs : ((k : ℂ) * (2 * Real.pi * Complex.I)).im = 2 * Real.pi * (k : ℝ) := by
        have heq : (k : ℂ) * (2 * Real.pi * Complex.I) = (((2 * Real.pi * (k : ℝ) : ℝ) : ℂ)) * Complex.I := by
          push_cast; ring
        rw [heq]; simp
      rw [hlhs, hrhs] at him
      have hNR_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hpi_ne : (2 * Real.pi : ℝ) ≠ 0 := by positivity
      have haR : (a : ℝ) = (N : ℝ) * (k : ℝ) := by
        have h2 : 2 * Real.pi * (a : ℝ) = 2 * Real.pi * ((N : ℝ) * (k : ℝ)) := by
          have := (div_eq_iff hNR_ne).mp him; linarith
        exact mul_left_cancel₀ hpi_ne h2
      have haZ : a = (N : ℤ) * k := by exact_mod_cast haR
      exact hdvd ⟨k, haZ⟩
    have hgeom := geom_sum_eq hne1 N
    have hpowN : (zetaN N a) ^ N = 1 := by
      rw [zetaN_pow]
      unfold zetaN
      have heq : 2 * Real.pi * Complex.I * ((a * (N : ℤ) : ℤ) : ℂ) / (N : ℂ) =
          (a : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; field_simp [hN_ne]
      rw [heq]; exact Complex.exp_int_mul_two_pi_mul_I a
    rw [hgeom, hpowN, sub_self, zero_div, mul_zero]

lemma discrete_fourier_exp_poisson_coeff {N r' : ℕ} {L2 : ℝ}
    (hN : 1 ≤ N) (hrN : r' < N) (hL2 : 0 ≤ L2) :
    ‖(1 / (N : ℂ)) * ∑ m ∈ Finset.range N,
        zetaN N (-(r' : ℤ) * (m : ℤ)) * Complex.exp ((zetaN N (m : ℤ) - 1) * (L2 : ℂ)) -
      ((Real.exp (-L2) * L2 ^ r' / (Nat.factorial r' : ℝ) : ℝ) : ℂ)‖ ≤
      L2 ^ N / (Nat.factorial N : ℝ) := by
  have hsumm : ∀ m : ℕ, Summable (fun k : ℕ =>
      (1 / (N : ℂ)) * zetaN N (-(r' : ℤ) * (m : ℤ)) * Complex.exp (-(L2 : ℂ)) *
        ((zetaN N (m : ℤ) * (L2 : ℂ)) ^ k / (Nat.factorial k : ℂ))) := by
    intro m
    have h1 : HasSum (fun k : ℕ => (zetaN N (m : ℤ) * (L2 : ℂ)) ^ k / (Nat.factorial k : ℂ))
        (Complex.exp (zetaN N (m : ℤ) * (L2 : ℂ))) := by
      rw [Complex.exp_eq_exp_ℂ]
      exact NormedSpace.expSeries_div_hasSum_exp (zetaN N (m : ℤ) * (L2 : ℂ))
    exact (h1.mul_left _).summable
  have hsum_eq : (1 / (N : ℂ)) * ∑ m ∈ Finset.range N,
        zetaN N (-(r' : ℤ) * (m : ℤ)) * Complex.exp ((zetaN N (m : ℤ) - 1) * (L2 : ℂ)) =
      ∑' k : ℕ, Complex.exp (-(L2 : ℂ)) * ((L2 : ℂ) ^ k / (Nat.factorial k : ℂ)) *
        (if (N : ℤ) ∣ ((k : ℤ) - (r' : ℤ)) then (1 : ℂ) else 0) := by
    have hterm : ∀ m ∈ Finset.range N,
        (1 / (N : ℂ)) * (zetaN N (-(r' : ℤ) * (m : ℤ)) * Complex.exp ((zetaN N (m : ℤ) - 1) * (L2 : ℂ))) =
        ∑' k : ℕ, (1 / (N : ℂ)) * zetaN N (-(r' : ℤ) * (m : ℤ)) * Complex.exp (-(L2 : ℂ)) *
          ((zetaN N (m : ℤ) * (L2 : ℂ)) ^ k / (Nat.factorial k : ℂ)) := by
      intro m _
      have hexp_split : Complex.exp ((zetaN N (m : ℤ) - 1) * (L2 : ℂ)) =
          Complex.exp (-(L2 : ℂ)) * Complex.exp (zetaN N (m : ℤ) * (L2 : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; ring
      have hhas : HasSum (fun k : ℕ => (zetaN N (m : ℤ) * (L2 : ℂ)) ^ k / (Nat.factorial k : ℂ))
          (Complex.exp (zetaN N (m : ℤ) * (L2 : ℂ))) := by
        rw [Complex.exp_eq_exp_ℂ]
        exact NormedSpace.expSeries_div_hasSum_exp (zetaN N (m : ℤ) * (L2 : ℂ))
      rw [hexp_split, ← mul_assoc, ← mul_assoc, ← hhas.tsum_eq, ← tsum_mul_left]
    rw [Finset.mul_sum, Finset.sum_congr rfl hterm, ← Summable.tsum_finsetSum (fun m _ => hsumm m)]
    refine tsum_congr fun k => ?_
    have hrew : (∑ m ∈ Finset.range N,
          (1 / (N : ℂ)) * zetaN N (-(r' : ℤ) * (m : ℤ)) * Complex.exp (-(L2 : ℂ)) *
            ((zetaN N (m : ℤ) * (L2 : ℂ)) ^ k / (Nat.factorial k : ℂ))) =
        Complex.exp (-(L2 : ℂ)) * ((L2 : ℂ) ^ k / (Nat.factorial k : ℂ)) *
          ((1 / (N : ℂ)) * ∑ m ∈ Finset.range N, zetaN N (((k : ℤ) - (r' : ℤ)) * (m : ℤ))) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [mul_pow, zetaN_pow]
      have hz : zetaN N (-(r' : ℤ) * (m : ℤ)) * zetaN N ((m : ℤ) * (k : ℤ)) =
          zetaN N (((k : ℤ) - (r' : ℤ)) * (m : ℤ)) := by
        rw [zetaN_mul]; congr 1; ring
      calc (1 / (N : ℂ)) * zetaN N (-(r' : ℤ) * (m : ℤ)) * Complex.exp (-(L2 : ℂ)) *
              (zetaN N ((m : ℤ) * (k : ℤ)) * (L2 : ℂ) ^ k / (Nat.factorial k : ℂ))
          = Complex.exp (-(L2 : ℂ)) * ((L2 : ℂ) ^ k / (Nat.factorial k : ℂ)) *
              ((1 / (N : ℂ)) * (zetaN N (-(r' : ℤ) * (m : ℤ)) * zetaN N ((m : ℤ) * (k : ℤ)))) := by ring
        _ = _ := by rw [hz]
    rw [hrew, zetaN_orthog hN]
  rw [hsum_eq]
  let g : ℕ → ℂ := fun k => Complex.exp (-(L2 : ℂ)) * ((L2 : ℂ) ^ k / (Nat.factorial k : ℂ)) *
    (if (N : ℤ) ∣ ((k : ℤ) - (r' : ℤ)) then (1 : ℂ) else 0)
  have hg_summ : Summable g := by
    have hexpR : Summable (fun k : ℕ => Real.exp (-L2) * (L2 ^ k / (Nat.factorial k : ℝ))) := by
      have h1 : HasSum (fun k : ℕ => L2 ^ k / (Nat.factorial k : ℝ)) (Real.exp L2) := by
        rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp L2
      exact (h1.mul_left _).summable
    refine Summable.of_norm_bounded hexpR fun k => ?_
    dsimp only [g]
    rw [norm_mul, norm_mul, norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg hL2,
      Complex.norm_natCast, ← Complex.ofReal_neg, ← Complex.ofReal_exp, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    split_ifs
    · rw [norm_one, mul_one]
    · rw [norm_zero, mul_zero]; positivity
  have hsplit_N : (∑' k : ℕ, g k) = (∑ k ∈ Finset.range N, g k) + ∑' k : ℕ, g (k + N) :=
    (hg_summ.sum_add_tsum_nat_add N).symm
  have hhead_eq : (∑ k ∈ Finset.range N, g k) = ((Real.exp (-L2) * L2 ^ r' / (Nat.factorial r' : ℝ) : ℝ) : ℂ) := by
    rw [Finset.sum_eq_single r']
    · dsimp only [g]
      rw [sub_self, ite_eq_left (dvd_zero _), mul_one]
      push_cast; ring
    · intro k hk hne
      have hkN : k < N := Finset.mem_range.mp hk
      dsimp only [g]
      have hnd : ¬ ((N : ℤ) ∣ ((k : ℤ) - (r' : ℤ))) := by
        rintro ⟨t, ht⟩
        have h0 : t = 0 := by
          by_contra hnt
          rcases lt_or_gt_of_ne hnt with hlt | hgt <;> nlinarith
        rw [h0, mul_zero] at ht
        omega
      rw [ite_eq_right hnd, mul_zero]
    · intro hnot; exact absurd (Finset.mem_range.mpr hrN) hnot
  rw [hsplit_N, hhead_eq, add_sub_cancel_left]
  have htail_summ : Summable (fun k : ℕ => Real.exp (-L2) * (L2 ^ N / (Nat.factorial N : ℝ)) *
      (L2 ^ k / (Nat.factorial k : ℝ))) := by
    have h1 : HasSum (fun k : ℕ => L2 ^ k / (Nat.factorial k : ℝ)) (Real.exp L2) := by
      rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp L2
    exact (h1.mul_left _).summable
  have hnorm_tail : ‖∑' k : ℕ, g (k + N)‖ ≤ ∑' k : ℕ, ‖g (k + N)‖ :=
    norm_tsum_le_tsum_norm (hg_summ.comp_injective (add_left_injective N)).norm
  refine hnorm_tail.trans ?_
  have hle_term : ∀ k : ℕ, ‖g (k + N)‖ ≤
      Real.exp (-L2) * (L2 ^ N / (Nat.factorial N : ℝ)) * (L2 ^ k / (Nat.factorial k : ℝ)) := by
    intro k
    dsimp only [g]
    rw [norm_mul, norm_mul, norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg hL2,
      Complex.norm_natCast, ← Complex.ofReal_neg, ← Complex.ofReal_exp, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    have hite : ‖if (N : ℤ) ∣ (((k + N : ℕ) : ℤ) - (r' : ℤ)) then (1 : ℂ) else 0‖ ≤ 1 := by
      split_ifs <;> simp
    have hfac : (Nat.factorial k : ℝ) * (Nat.factorial N : ℝ) ≤ (Nat.factorial (k + N) : ℝ) := by
      have h1 := Nat.choose_mul_factorial_mul_factorial (show N ≤ k + N by omega)
      have hch : 1 ≤ (k + N).choose N := Nat.choose_pos (by omega)
      have hsub : k + N - N = k := by omega
      rw [hsub] at h1
      have hnat : Nat.factorial k * Nat.factorial N ≤ Nat.factorial (k + N) := by nlinarith
      exact_mod_cast hnat
    have hdiv : L2 ^ (k + N) / (Nat.factorial (k + N) : ℝ) ≤
        (L2 ^ N / (Nat.factorial N : ℝ)) * (L2 ^ k / (Nat.factorial k : ℝ)) := by
      rw [← mul_div_mul_comm, ← pow_add, add_comm N k, mul_comm (Nat.factorial N : ℝ)]
      exact div_le_div_of_nonneg_left (pow_nonneg hL2 _)
        (mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos k)) (Nat.cast_pos.mpr (Nat.factorial_pos N))) hfac
    calc Real.exp (-L2) * (L2 ^ (k + N) / (Nat.factorial (k + N) : ℝ)) * ‖_‖
        ≤ Real.exp (-L2) * (L2 ^ (k + N) / (Nat.factorial (k + N) : ℝ)) * 1 :=
          mul_le_mul_of_nonneg_left hite (by positivity)
      _ = Real.exp (-L2) * (L2 ^ (k + N) / (Nat.factorial (k + N) : ℝ)) := mul_one _
      _ ≤ Real.exp (-L2) * ((L2 ^ N / (Nat.factorial N : ℝ)) * (L2 ^ k / (Nat.factorial k : ℝ))) :=
          mul_le_mul_of_nonneg_left hdiv (Real.exp_pos _).le
      _ = _ := by ring
  have hsum_le := (hg_summ.comp_injective (add_left_injective N)).norm.tsum_le_tsum hle_term htail_summ
  have htsum_val : (∑' k : ℕ, Real.exp (-L2) * (L2 ^ N / (Nat.factorial N : ℝ)) *
      (L2 ^ k / (Nat.factorial k : ℝ))) = L2 ^ N / (Nat.factorial N : ℝ) := by
    rw [tsum_mul_left]
    have h1 : HasSum (fun k : ℕ => L2 ^ k / (Nat.factorial k : ℝ)) (Real.exp L2) := by
      rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp L2
    rw [h1.tsum_eq, mul_comm (Real.exp (-L2)), mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  exact hsum_le.trans_eq htsum_val

lemma one_sub_cos_ge_sq_div_four {θ : ℝ} (h0 : 0 ≤ θ) (hpi : θ ≤ Real.pi / 2) :
    θ ^ 2 / 4 ≤ 1 - Real.cos θ := by
  let g : ℝ → ℝ := fun u => 1 - Real.cos u - u ^ 2 / 4
  have hderiv : ∀ u : ℝ, HasDerivAt g (Real.sin u - u / 2) u := fun u => by
    have hd1 := (hasDerivAt_const u (1 : ℝ)).sub (Real.hasDerivAt_cos u)
    have hd2 : HasDerivAt (fun x : ℝ => x ^ 2 / 4) (u / 2) u := by
      convert (hasDerivAt_pow 2 u).div_const (4 : ℝ) using 1; ring
    convert hd1.sub hd2 using 1; ring
  have hmono : MonotoneOn g (Set.Icc 0 θ) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 θ)
      (fun u _ => (hderiv u).continuousAt.continuousWithinAt)
      (fun u _ => (hderiv u).differentiableAt.differentiableWithinAt) fun u hu => ?_
    rw [interior_Icc] at hu
    rw [(hderiv u).deriv]
    have hsin := Real.mul_le_sin hu.1.le (hu.2.le.trans hpi)
    have hpi4 : Real.pi < 4 := Real.pi_lt_four
    have hcoef : (1 / 2 : ℝ) ≤ 2 / Real.pi := by
      rw [div_le_div_iff₀ (by norm_num) Real.pi_pos]; linarith
    nlinarith [hu.1]
  have h0g : g 0 = 0 := by dsimp only [g]; simp
  have hge := hmono ⟨le_rfl, h0⟩ ⟨h0, le_rfl⟩ h0
  dsimp only [g] at hge h0g
  linarith

lemma discrete_gaussian_sum_le {N : ℕ} {L2 : ℝ} (hN : 16 ≤ N) (hL2 : 4 ≤ L2) :
    (1 / (N : ℝ)) * ∑ m ∈ Finset.range N,
      (if m ≤ N / 4 ∨ N - m ≤ N / 4 then
        Real.exp ((Real.cos (2 * Real.pi * (m : ℝ) / (N : ℝ)) - 1) * L2) else 0) ≤
      6 / Real.sqrt L2 + 4 / (N : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hLpos : 0 < L2 := by linarith
  have hsqrt_pos : 0 < Real.sqrt L2 := Real.sqrt_pos.mpr hLpos
  have hhalf : (1 / (N : ℝ)) * ∑ m ∈ Finset.range (N / 4 + 1),
      Real.exp ((Real.cos (2 * Real.pi * (m : ℝ) / (N : ℝ)) - 1) * L2) ≤
      3 / Real.sqrt L2 + 2 / (N : ℝ) := by
    set M₀ : ℕ := Nat.ceil ((N : ℝ) / Real.sqrt L2) + 1
    have hM0_ge2 : 2 ≤ M₀ := by
      have h1 : 1 ≤ Nat.ceil ((N : ℝ) / Real.sqrt L2) := Nat.one_le_iff_ne_zero.mpr (by
        intro h0
        have := Nat.ceil_eq_zero.mp h0
        have hpos : 0 < (N : ℝ) / Real.sqrt L2 := by positivity
        linarith)
      omega
    have hM0_le : (M₀ : ℝ) ≤ (N : ℝ) / Real.sqrt L2 + 2 := by
      dsimp only [M₀]
      have := Nat.ceil_lt_add_one (show 0 ≤ (N : ℝ) / Real.sqrt L2 by positivity)
      push_cast; linarith
    have hM0_ge : (N : ℝ) / Real.sqrt L2 ≤ ((M₀ - 1 : ℕ) : ℝ) := by
      dsimp only [M₀]; simp only [Nat.add_sub_cancel]; exact Nat.le_ceil _
    have hsplit : (∑ m ∈ Finset.range (N / 4 + 1),
          Real.exp ((Real.cos (2 * Real.pi * (m : ℝ) / (N : ℝ)) - 1) * L2)) =
        (∑ m ∈ (Finset.range (N / 4 + 1)).filter (fun m => m < M₀),
          Real.exp ((Real.cos (2 * Real.pi * (m : ℝ) / (N : ℝ)) - 1) * L2)) +
        (∑ m ∈ (Finset.range (N / 4 + 1)).filter (fun m => ¬ m < M₀),
          Real.exp ((Real.cos (2 * Real.pi * (m : ℝ) / (N : ℝ)) - 1) * L2)) :=
      (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    rw [hsplit, mul_add]
    have h1 : (1 / (N : ℝ)) * ∑ m ∈ (Finset.range (N / 4 + 1)).filter (fun m => m < M₀),
          Real.exp ((Real.cos (2 * Real.pi * (m : ℝ) / (N : ℝ)) - 1) * L2) ≤
        1 / Real.sqrt L2 + 2 / (N : ℝ) := by
      have hsum : ∑ m ∈ (Finset.range (N / 4 + 1)).filter (fun m => m < M₀),
            Real.exp ((Real.cos (2 * Real.pi * (m : ℝ) / (N : ℝ)) - 1) * L2) ≤ (M₀ : ℝ) := by
        calc _ ≤ ∑ _m ∈ (Finset.range (N / 4 + 1)).filter (fun m => m < M₀), (1 : ℝ) := by
              refine Finset.sum_le_sum fun m _ => ?_
              exact (Real.exp_le_exp.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith [Real.cos_le_one (2 * Real.pi * (m : ℝ) / (N : ℝ))]) hLpos.le)).trans_eq Real.exp_zero
          _ = (((Finset.range (N / 4 + 1)).filter (fun m => m < M₀)).card : ℝ) := by simp
          _ ≤ ((Finset.range M₀).card : ℝ) := by
              exact_mod_cast Finset.card_le_card fun m hm => Finset.mem_range.mpr (Finset.mem_filter.mp hm).2
          _ = (M₀ : ℝ) := by simp
      calc (1 / (N : ℝ)) * ∑ m ∈ _, _ ≤ (1 / (N : ℝ)) * (M₀ : ℝ) := mul_le_mul_of_nonneg_left hsum (by positivity)
        _ ≤ (1 / (N : ℝ)) * ((N : ℝ) / Real.sqrt L2 + 2) := mul_le_mul_of_nonneg_left hM0_le (by positivity)
        _ = 1 / Real.sqrt L2 + 2 / (N : ℝ) := by field_simp [hNpos.ne']
    have h2 : (1 / (N : ℝ)) * ∑ m ∈ (Finset.range (N / 4 + 1)).filter (fun m => ¬ m < M₀),
          Real.exp ((Real.cos (2 * Real.pi * (m : ℝ) / (N : ℝ)) - 1) * L2) ≤
        2 / Real.sqrt L2 := by
      have hsub : (Finset.range (N / 4 + 1)).filter (fun m => ¬ m < M₀) ⊆ Finset.Ico M₀ (N / 4 + 1) := fun m hm => by
        rcases Finset.mem_filter.mp hm with ⟨hmR, hmge⟩
        exact Finset.mem_Ico.mpr ⟨by omega, Finset.mem_range.mp hmR⟩
      have hterm : ∀ m ∈ (Finset.range (N / 4 + 1)).filter (fun m => ¬ m < M₀),
          Real.exp ((Real.cos (2 * Real.pi * (m : ℝ) / (N : ℝ)) - 1) * L2) ≤
            ((N : ℝ) ^ 2 / L2) * ((1 : ℝ) / (m : ℝ) ^ 2) := by
        intro m hm
        have hmR := Finset.mem_range.mp (Finset.mem_filter.mp hm).1
        have hm_ge : M₀ ≤ m := by have := (Finset.mem_filter.mp hm).2; omega
        have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
        set θ : ℝ := 2 * Real.pi * (m : ℝ) / (N : ℝ)
        have hθ0 : 0 ≤ θ := by dsimp only [θ]; positivity
        have hθpi : θ ≤ Real.pi / 2 := by
          dsimp only [θ]
          rw [div_le_div_iff₀ hNpos (by norm_num)]
          have hm4 : 4 * m ≤ N := by omega
          have hm4R : 4 * (m : ℝ) ≤ (N : ℝ) := by exact_mod_cast hm4
          nlinarith [Real.pi_pos]
        have hcos := one_sub_cos_ge_sq_div_four hθ0 hθpi
        have hpi2 : (1 : ℝ) ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
        have ht_ge : ((m : ℝ) / (N : ℝ)) ^ 2 * L2 ≤ (1 - Real.cos θ) * L2 := by
          have h1 : ((m : ℝ) / (N : ℝ)) ^ 2 ≤ θ ^ 2 / 4 := by
            dsimp only [θ]
            have heq : (2 * Real.pi * (m : ℝ) / (N : ℝ)) ^ 2 / 4 = Real.pi ^ 2 * ((m : ℝ) / (N : ℝ)) ^ 2 := by ring
            rw [heq]; nlinarith [sq_nonneg ((m : ℝ) / (N : ℝ))]
          exact mul_le_mul_of_nonneg_right (h1.trans hcos) hLpos.le
        have ht_pos : 0 < ((m : ℝ) / (N : ℝ)) ^ 2 * L2 := by positivity
        calc Real.exp ((Real.cos θ - 1) * L2)
            = (Real.exp ((1 - Real.cos θ) * L2))⁻¹ := by
              rw [← Real.exp_neg]; congr 1; ring
          _ ≤ (Real.exp (((m : ℝ) / (N : ℝ)) ^ 2 * L2))⁻¹ :=
              inv_anti₀ (Real.exp_pos _) (Real.exp_le_exp.mpr ht_ge)
          _ ≤ (((m : ℝ) / (N : ℝ)) ^ 2 * L2)⁻¹ :=
              inv_anti₀ ht_pos (by linarith [Real.add_one_le_exp (((m : ℝ) / (N : ℝ)) ^ 2 * L2)])
          _ = ((N : ℝ) ^ 2 / L2) * ((1 : ℝ) / (m : ℝ) ^ 2) := by
              field_simp [hNpos.ne', hLpos.ne', hm_pos.ne']
      calc (1 / (N : ℝ)) * ∑ m ∈ (Finset.range (N / 4 + 1)).filter (fun m => ¬ m < M₀), _
          ≤ (1 / (N : ℝ)) * ∑ m ∈ Finset.Ico M₀ (N / 4 + 1), ((N : ℝ) ^ 2 / L2) * ((1 : ℝ) / (m : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left
              ((Finset.sum_le_sum hterm).trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity))
              (by positivity)
        _ = ((N : ℝ) / L2) * ∑ m ∈ Finset.Ico M₀ (N / 4 + 1), (1 : ℝ) / (m : ℝ) ^ 2 := by
            rw [← Finset.mul_sum]; field_simp [hNpos.ne']
        _ ≤ ((N : ℝ) / L2) * (1 / ((M₀ - 1 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left (sum_Ico_inv_sq_le_local hM0_ge2) (by positivity)
        _ ≤ ((N : ℝ) / L2) * (1 / ((N : ℝ) / Real.sqrt L2)) :=
            mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity) hM0_ge) (by positivity)
        _ = 1 / Real.sqrt L2 := by
            have hsq : Real.sqrt L2 * Real.sqrt L2 = L2 := Real.mul_self_sqrt hLpos.le
            field_simp [hNpos.ne', hLpos.ne', hsqrt_pos.ne']
            linarith [hsq]
        _ ≤ 2 / Real.sqrt L2 := by
            have h0 : (0 : ℝ) ≤ 1 / Real.sqrt L2 := by positivity
            rw [show (2 : ℝ) / Real.sqrt L2 = 2 * (1 / Real.sqrt L2) by ring]
            linarith
    have h3 : 1 / Real.sqrt L2 + 2 / Real.sqrt L2 = 3 / Real.sqrt L2 := by ring
    linarith
  have hsplit_two : (∑ m ∈ Finset.range N,
        if m ≤ N / 4 ∨ N - m ≤ N / 4 then
          Real.exp ((Real.cos (2 * Real.pi * (m : ℝ) / (N : ℝ)) - 1) * L2) else 0) ≤
      (∑ m ∈ Finset.range (N / 4 + 1),
        Real.exp ((Real.cos (2 * Real.pi * (m : ℝ) / (N : ℝ)) - 1) * L2)) +
      (∑ m ∈ Finset.range (N / 4 + 1),
        Real.exp ((Real.cos (2 * Real.pi * (m : ℝ) / (N : ℝ)) - 1) * L2)) := by
    have hle_or : ∀ m ∈ Finset.range N,
        (if m ≤ N / 4 ∨ N - m ≤ N / 4 then
          Real.exp ((Real.cos (2 * Real.pi * (m : ℝ) / (N : ℝ)) - 1) * L2) else 0) ≤
        (if m ≤ N / 4 then Real.exp ((Real.cos (2 * Real.pi * (m : ℝ) / (N : ℝ)) - 1) * L2) else 0) +
        (if N - m ≤ N / 4 then Real.exp ((Real.cos (2 * Real.pi * (m : ℝ) / (N : ℝ)) - 1) * L2) else 0) := fun m _ => by
      have hpos := (Real.exp_pos ((Real.cos (2 * Real.pi * (m : ℝ) / (N : ℝ)) - 1) * L2)).le
      split_ifs <;> first | linarith | tauto
    refine (Finset.sum_le_sum hle_or).trans ?_
    rw [Finset.sum_add_distrib]
    refine add_le_add ?_ ?_
    · rw [← Finset.sum_filter]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun m hm => ?_) fun _ _ _ => (Real.exp_pos _).le
      exact Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hm).2; omega)
    · rw [← Finset.sum_filter]
      have hmap_eq : (∑ m ∈ (Finset.range N).filter (fun m => N - m ≤ N / 4),
            Real.exp ((Real.cos (2 * Real.pi * (m : ℝ) / (N : ℝ)) - 1) * L2)) =
          ∑ k ∈ Finset.Icc 1 (N / 4),
            Real.exp ((Real.cos (2 * Real.pi * (k : ℝ) / (N : ℝ)) - 1) * L2) := by
        refine Finset.sum_bij (fun m _ => N - m) ?_ ?_ ?_ ?_
        · intro m hm
          rcases Finset.mem_filter.mp hm with ⟨hmR, hle⟩
          have hmN := Finset.mem_range.mp hmR
          exact Finset.mem_Icc.mpr ⟨by omega, hle⟩
        · intro m₁ hm₁ m₂ hm₂ heq
          have h1 := Finset.mem_range.mp (Finset.mem_filter.mp hm₁).1
          have h2 := Finset.mem_range.mp (Finset.mem_filter.mp hm₂).1
          omega
        · intro k hk
          rcases Finset.mem_Icc.mp hk with ⟨hk1, hk4⟩
          exact ⟨N - k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩, by omega⟩
        · intro m hm
          have hmN := Finset.mem_range.mp (Finset.mem_filter.mp hm).1
          have hcos : Real.cos (2 * Real.pi * (m : ℝ) / (N : ℝ)) =
              Real.cos (2 * Real.pi * ((N - m : ℕ) : ℝ) / (N : ℝ)) := by
            have harg : 2 * Real.pi * ((N - m : ℕ) : ℝ) / (N : ℝ) =
                2 * Real.pi - 2 * Real.pi * (m : ℝ) / (N : ℝ) := by
              rw [Nat.cast_sub (le_of_lt hmN)]; field_simp [hNpos.ne']
            rw [harg, Real.cos_two_pi_sub]
          rw [hcos]
      rw [hmap_eq]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => ?_) fun _ _ _ => (Real.exp_pos _).le
      exact Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hk).2; omega)
  have h1 := mul_le_mul_of_nonneg_left hsplit_two (by positivity : 0 ≤ 1 / (N : ℝ))
  have hrew : (1 / (N : ℝ)) * ((∑ m ∈ Finset.range (N / 4 + 1),
        Real.exp ((Real.cos (2 * Real.pi * (m : ℝ) / (N : ℝ)) - 1) * L2)) +
      (∑ m ∈ Finset.range (N / 4 + 1),
        Real.exp ((Real.cos (2 * Real.pi * (m : ℝ) / (N : ℝ)) - 1) * L2))) =
      2 * ((1 / (N : ℝ)) * ∑ m ∈ Finset.range (N / 4 + 1),
        Real.exp ((Real.cos (2 * Real.pi * (m : ℝ) / (N : ℝ)) - 1) * L2)) := by ring
  have h6 : 2 * (3 / Real.sqrt L2 + 2 / (N : ℝ)) = 6 / Real.sqrt L2 + 4 / (N : ℝ) := by ring
  linarith

end

end KcOmegaWindowPoisson
