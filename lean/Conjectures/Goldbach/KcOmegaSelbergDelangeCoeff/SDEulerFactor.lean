import Mathlib
import Conjectures.Goldbach.KcOmegaSelbergDelangeCoeff.SDZetaPow

/-!
# Euler Quotient `H(s, ξ)` and Uniform Bounds in `|b| ≤ X^2`

Defines the arithmetic weights `rho`, `rfun`, `rfl`, `coeff`, the Euler quotient
`H_total flat b ξ s = ξ^varpi * H_unr flat b ξ s * H_ram b ξ s`, and proves:
1. Mertens 2nd upper bound `∑_{p ≤ Y} 1/p ≤ e * log (log Y) + C_M` directly from `ZetaPow.lean`.
2. Holomorphy and uniform bounds of `H_unr` on `{Re s > σR R flat}` (independent of `b`).
3. Uniform bounds and local Lipschitz estimate for `H_total` on `{Re s ≥ 1 - 1 / log (2 log X)}`
   for all `b ≠ 0` with `|b| ≤ X^2`.
4. Convergence of the truncated Euler product `Gpart flat b ξ y → H_core flat b ξ 1`.
-/

namespace KcOmegaSD

open Complex Real Filter MeasureTheory Set Topology
open scoped BigOperators Interval

noncomputable section

/-! ### Section 1: Mertens 2nd Upper Bound from `ZetaPow` -/

/-- Prime reciprocal upper bound `∑_{p ≤ Y} 1/p ≤ e * log (log Y) + C_M` via `ZetaPow`. -/
theorem prime_reciprocal_sum_le :
    ∃ C_M : ℝ, 1 ≤ C_M ∧ ∀ Y : ℝ, Real.exp 4 ≤ Y →
      ∑ p ∈ (Finset.Icc 1 (Nat.floor Y)).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤
        Real.exp 1 * Real.log (Real.log Y) + C_M := by
  obtain ⟨C₀, hC₀, hnear⟩ := norm_logRegZeta_near_one
  refine ⟨max 1 (Real.exp 1 * C₀), le_max_left _ _, fun Y hY => ?_⟩
  have hlogY4 : 4 ≤ Real.log Y := by
    have := Real.log_le_log (Real.exp_pos 4) hY
    rwa [Real.log_exp] at this
  have hlogY_pos : 0 < Real.log Y := by linarith
  have hY_pos : 0 < Y := (Real.exp_pos 4).trans_le hY
  let σ : ℝ := 1 + 1 / Real.log Y
  have hσ1 : 1 < σ := by dsimp only [σ]; linarith [div_pos one_pos hlogY_pos]
  have hσ_sub : (σ : ℂ) - 1 = ((1 / Real.log Y : ℝ) : ℂ) := by
    dsimp only [σ]; push_cast; ring
  have hσ_near : ‖(σ : ℂ) - 1‖ ≤ 1 / 4 := by
    rw [hσ_sub, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact div_le_div_of_nonneg_left zero_le_one (by norm_num) hlogY4
  -- Evaluate `(primeLogSum σ).re = (logRegZeta σ).re + log (log Y)`
  have heq_pl := logRegZeta_eq_log_add_primeLogSum (s := (σ : ℂ)) (by simpa using hσ1)
  have hpl_re : (primeLogSum (σ : ℂ)).re = (logRegZeta (σ : ℂ)).re + Real.log (Real.log Y) := by
    have h1 : primeLogSum (σ : ℂ) = logRegZeta (σ : ℂ) - Complex.log ((σ : ℂ) - 1) := by
      linear_combination -heq_pl
    rw [h1, sub_re, hσ_sub, ← Complex.ofReal_log (by positivity), ofReal_re,
      Real.log_div one_ne_zero hlogY_pos.ne', Real.log_one, zero_sub]
    ring
  have hLRZ_re : (logRegZeta (σ : ℂ)).re ≤ C₀ := by
    calc (logRegZeta (σ : ℂ)).re ≤ ‖logRegZeta (σ : ℂ)‖ := Complex.re_le_norm _
      _ ≤ C₀ * ‖(σ : ℂ) - 1‖ := hnear (σ : ℂ) hσ_near
      _ ≤ C₀ * (1 / 4) := mul_le_mul_of_nonneg_left hσ_near (by linarith)
      _ ≤ C₀ := by linarith
  -- Express `(primeLogSum σ).re` as a nonnegative real tsum
  have hsum_c := summable_primeLogSum (s := (σ : ℂ)) (by simpa using hσ1)
  have hsum_re : Summable (fun p : ℕ =>
      if Nat.Prime p then -Real.log (1 - (p : ℝ) ^ (-σ)) else 0) := by
    have h1 := (Complex.reCLM.summable hsum_c)
    refine h1.congr fun p => ?_
    change (if Nat.Prime p then -Complex.log (1 - (p : ℂ) ^ (-(σ : ℂ))) else 0).re = _
    split_ifs with hp
    · rw [neg_re]
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
      have hcp : (p : ℂ) ^ (-(σ : ℂ)) = (((p : ℝ) ^ (-σ) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_natCast, ← Complex.ofReal_neg, Complex.ofReal_cpow (by linarith)]
      have hlt : (p : ℝ) ^ (-σ) < 1 :=
        Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by linarith)
      rw [hcp, show (1 : ℂ) - (((p : ℝ) ^ (-σ) : ℝ) : ℂ) = (((1 : ℝ) - (p : ℝ) ^ (-σ) : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_log (by linarith), ofReal_re]
    · simp
  have hre_tsum : (primeLogSum (σ : ℂ)).re =
      ∑' p : ℕ, if Nat.Prime p then -Real.log (1 - (p : ℝ) ^ (-σ)) else 0 := by
    unfold primeLogSum
    have h1 := Complex.reCLM.map_tsum hsum_c
    change (Complex.reCLM _) = _
    rw [h1]
    refine tsum_congr fun p => ?_
    change (if Nat.Prime p then -Complex.log (1 - (p : ℂ) ^ (-(σ : ℂ))) else 0).re = _
    split_ifs with hp
    · rw [neg_re]
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
      have hcp : (p : ℂ) ^ (-(σ : ℂ)) = (((p : ℝ) ^ (-σ) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_natCast, ← Complex.ofReal_neg, Complex.ofReal_cpow (by linarith)]
      have hlt : (p : ℝ) ^ (-σ) < 1 :=
        Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by linarith)
      rw [hcp, show (1 : ℂ) - (((p : ℝ) ^ (-σ) : ℝ) : ℂ) = (((1 : ℝ) - (p : ℝ) ^ (-σ) : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_log (by linarith), ofReal_re]
    · simp
  have hterm_nn : ∀ p : ℕ, 0 ≤ if Nat.Prime p then -Real.log (1 - (p : ℝ) ^ (-σ)) else 0 := by
    intro p
    split_ifs with hp
    · have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
      have hlt : (p : ℝ) ^ (-σ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by linarith)
      have hpos : 0 < (p : ℝ) ^ (-σ) := Real.rpow_pos_of_pos (by linarith) _
      have hlog_le : Real.log (1 - (p : ℝ) ^ (-σ)) ≤ -(p : ℝ) ^ (-σ) := by
        linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1 - (p : ℝ) ^ (-σ))]
      linarith
    · exact le_rfl
  let S := (Finset.Icc 1 (Nat.floor Y)).filter Nat.Prime
  have hfin_le : ∑ p ∈ S, (Real.exp (-1) * (1 / (p : ℝ))) ≤ (primeLogSum (σ : ℂ)).re := by
    rw [hre_tsum]
    calc ∑ p ∈ S, (Real.exp (-1) * (1 / (p : ℝ)))
        ≤ ∑ p ∈ S, (if Nat.Prime p then -Real.log (1 - (p : ℝ) ^ (-σ)) else 0) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hmem := Finset.mem_filter.mp hp
          have hpr : Nat.Prime p := hmem.2
          have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpr.two_le
          have hpY : (p : ℝ) ≤ Y := (Nat.le_floor_iff hY_pos.le).mp (Finset.mem_Icc.mp hmem.1).2
          rw [ite_eq_left hpr]
          have hlog_le : Real.log (1 - (p : ℝ) ^ (-σ)) ≤ -(p : ℝ) ^ (-σ) := by
            have hlt : (p : ℝ) ^ (-σ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by linarith)
            linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1 - (p : ℝ) ^ (-σ))]
          have hpow : Real.exp (-1) * (1 / (p : ℝ)) ≤ (p : ℝ) ^ (-σ) := by
            have hsplit : (p : ℝ) ^ (-σ) = (p : ℝ) ^ (-1 / Real.log Y) * (1 / (p : ℝ)) := by
              have : -σ = (-1 / Real.log Y) + (-1 : ℝ) := by dsimp only [σ]; ring
              rw [this, Real.rpow_add (by linarith), Real.rpow_neg_one, one_div]
            rw [hsplit]
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            have h1 : Y ^ (-1 / Real.log Y) ≤ (p : ℝ) ^ (-1 / Real.log Y) :=
              Real.rpow_le_rpow_of_nonpos (by linarith) hpY (by
                exact div_nonpos_of_nonpos_of_nonneg (by norm_num) hlogY_pos.le)
            have h2 : Y ^ (-1 / Real.log Y) = Real.exp (-1) := by
              rw [Real.rpow_def_of_pos hY_pos]
              congr 1
              field_simp [hlogY_pos.ne']
            rwa [h2] at h1
          linarith
      _ ≤ ∑' p : ℕ, (if Nat.Prime p then -Real.log (1 - (p : ℝ) ^ (-σ)) else 0) :=
          hsum_re.sum_le_tsum S (fun p _ => hterm_nn p)
  rw [← Finset.mul_sum] at hfin_le
  have hmul := mul_le_mul_of_nonneg_left hfin_le (Real.exp_pos 1).le
  have hexp_inv : Real.exp 1 * Real.exp (-1) = 1 := by
    rw [← Real.exp_add]; norm_num
  rw [← mul_assoc, hexp_inv, one_mul] at hmul
  calc ∑ p ∈ S, (1 : ℝ) / (p : ℝ)
      ≤ Real.exp 1 * (primeLogSum (σ : ℂ)).re := hmul
    _ = Real.exp 1 * ((logRegZeta (σ : ℂ)).re + Real.log (Real.log Y)) := by rw [hpl_re]
    _ ≤ Real.exp 1 * (C₀ + Real.log (Real.log Y)) :=
        mul_le_mul_of_nonneg_left (by linarith [hLRZ_re]) (Real.exp_pos 1).le
    _ = Real.exp 1 * Real.log (Real.log Y) + Real.exp 1 * C₀ := by ring
    _ ≤ Real.exp 1 * Real.log (Real.log Y) + max 1 (Real.exp 1 * C₀) := by linarith [le_max_right 1 (Real.exp 1 * C₀)]

/-- Sum of `log p` over prime factors of `N` is at most `log N`. -/
lemma sum_log_primeFactors_le {N : ℕ} (hN : 1 ≤ N) :
    ∑ p ∈ N.primeFactors, Real.log (p : ℝ) ≤ Real.log (N : ℝ) := by
  have hprod_dvd : ∏ p ∈ N.primeFactors, p ∣ N := Nat.prod_primeFactors_dvd N
  have hprod_le : (∏ p ∈ N.primeFactors, p : ℕ) ≤ N := Nat.le_of_dvd (by omega) hprod_dvd
  have hprod_pos : (0 : ℝ) < ∏ p ∈ N.primeFactors, (p : ℝ) := by
    refine Finset.prod_pos fun p hp => ?_
    exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
  have hlog_prod : ∑ p ∈ N.primeFactors, Real.log (p : ℝ) = Real.log (∏ p ∈ N.primeFactors, (p : ℝ)) := by
    rw [Real.log_prod]
    intro p hp
    exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
  rw [hlog_prod]
  refine Real.log_le_log hprod_pos ?_
  rw [← Nat.cast_prod]
  exact_mod_cast hprod_le

/-- Uniform bound on `∑_{p ∣ b} 1/p` for `0 < |b| ≤ X^2`. -/
theorem divisor_reciprocal_sum_le :
    ∃ C_d : ℝ, 1 ≤ C_d ∧ ∀ X : ℝ, Real.exp (Real.exp 4) ≤ X →
      ∀ b : ℤ, b ≠ 0 → (Int.natAbs b : ℝ) ≤ X ^ 2 →
        ∑ p ∈ (Int.natAbs b).primeFactors, (1 : ℝ) / (p : ℝ) ≤
          Real.exp 1 * Real.log (Real.log (2 * Real.log X)) + C_d := by
  obtain ⟨C_M, hC_M, hM⟩ := prime_reciprocal_sum_le
  refine ⟨C_M + 2, by linarith, fun X hX b hb hbX => ?_⟩
  have hlogX_ge : Real.exp 4 ≤ Real.log X := by
    have := Real.log_le_log (Real.exp_pos _) hX
    rwa [Real.log_exp] at this
  have hY_ge : Real.exp 4 ≤ 2 * Real.log X := by linarith [Real.exp_pos 4]
  let Y : ℝ := 2 * Real.log X
  have hY_pos : 0 < Y := (Real.exp_pos 4).trans_le hY_ge
  have hlogY_ge1 : 1 ≤ Real.log Y := by
    have := Real.log_le_log (Real.exp_pos 4) hY_ge
    rw [Real.log_exp] at this; linarith
  let S := (Int.natAbs b).primeFactors
  let S_le := S.filter (fun p : ℕ => (p : ℝ) ≤ Y)
  let S_gt := S.filter (fun p : ℕ => ¬ ((p : ℝ) ≤ Y))
  have hsplit : ∑ p ∈ S, (1 : ℝ) / (p : ℝ) =
      (∑ p ∈ S_le, (1 : ℝ) / (p : ℝ)) + ∑ p ∈ S_gt, (1 : ℝ) / (p : ℝ) :=
    (Finset.sum_filter_add_sum_filter_not S (fun p : ℕ => (p : ℝ) ≤ Y) (fun p : ℕ => (1 : ℝ) / (p : ℝ))).symm
  rw [hsplit]
  -- Bound `S_le` via Mertens upper bound
  have hle_bd : ∑ p ∈ S_le, (1 : ℝ) / (p : ℝ) ≤ Real.exp 1 * Real.log (Real.log Y) + C_M := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)).trans (hM Y hY_ge)
    intro p hp
    have h1 := Finset.mem_filter.mp hp
    have hpr := Nat.prime_of_mem_primeFactors h1.1
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpr.pos, (Nat.le_floor_iff hY_pos.le).mpr h1.2⟩, hpr⟩
  -- Bound `S_gt`: each `p > Y` has `1/p ≤ log p / (Y * log Y)`
  have hgt_bd : ∑ p ∈ S_gt, (1 : ℝ) / (p : ℝ) ≤ 1 := by
    have hterm : ∀ p ∈ S_gt, (1 : ℝ) / (p : ℝ) ≤ Real.log (p : ℝ) / (Y * Real.log Y) := by
      intro p hp
      have h1 := Finset.mem_filter.mp hp
      have hpY : Y < (p : ℝ) := not_le.mp h1.2
      have hlogp : Real.log Y ≤ Real.log (p : ℝ) := Real.log_le_log hY_pos hpY.le
      rw [div_le_div_iff₀ (hY_pos.trans hpY) (mul_pos hY_pos (by linarith))]
      nlinarith [hlogp, hpY]
    have hN1 : 1 ≤ Int.natAbs b := Int.natAbs_pos.mpr hb
    have hlogN : Real.log (Int.natAbs b : ℝ) ≤ Y := by
      have hXpos : 0 < X := (Real.exp_pos _).trans_le hX
      have h1 := Real.log_le_log (by exact_mod_cast hN1) hbX
      rwa [Real.log_pow, Nat.cast_ofNat] at h1
    calc ∑ p ∈ S_gt, (1 : ℝ) / (p : ℝ)
        ≤ ∑ p ∈ S_gt, Real.log (p : ℝ) / (Y * Real.log Y) := Finset.sum_le_sum hterm
      _ = (∑ p ∈ S_gt, Real.log (p : ℝ)) / (Y * Real.log Y) := by rw [Finset.sum_div]
      _ ≤ (∑ p ∈ S, Real.log (p : ℝ)) / (Y * Real.log Y) := by
          refine div_le_div_of_nonneg_right ?_ (mul_pos hY_pos (by linarith)).le
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun p hp _ =>
            Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le)
      _ ≤ Real.log (Int.natAbs b : ℝ) / (Y * Real.log Y) :=
          div_le_div_of_nonneg_right (sum_log_primeFactors_le hN1) (mul_pos hY_pos (by linarith)).le
      _ ≤ Y / (Y * Real.log Y) := div_le_div_of_nonneg_right hlogN (mul_pos hY_pos (by linarith)).le
      _ = 1 / Real.log Y := by field_simp [hY_pos.ne']
      _ ≤ 1 := by rw [div_le_one (by linarith)]; exact hlogY_ge1
  linarith

/-! ### Section 2: Arithmetic Weights, Parameters & Euler Factors -/

def rho (d : ℕ) : ℝ :=
  ∏ p ∈ d.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)

def rfun (b : ℤ) (d : ℕ) : ℝ :=
  if Nat.Coprime d (Int.natAbs b) ∧ Even (b * (d : ℤ)) then rho d else 0

def rflat (b : ℤ) (d : ℕ) : ℝ :=
  (if Squarefree d then 1 else 0) * rfun b d

def coeff (flat : Bool) (b : ℤ) (ξ : ℂ) (n : ℕ) : ℂ :=
  if n = 0 then 0 else
    ((if flat then rflat b n else rfun b n : ℝ) : ℂ) * ξ ^ (ArithmeticFunction.cardFactors n)

def pR (R : ℝ) : ℕ := sInf {p : ℕ | Nat.Prime p ∧ R < (p : ℝ)}

def rad (R : ℝ) (flat : Bool) : ℝ :=
  if flat then R + 1 else (R + (pR R : ℝ)) / 2

def allowed (R : ℝ) (flat : Bool) (b : ℤ) : Prop :=
  flat = false → ∀ p : ℕ, Nat.Prime p → (p : ℝ) ≤ R → (p : ℤ) ∣ b

lemma pR_spec (R : ℝ) : Nat.Prime (pR R) ∧ R < (pR R : ℝ) := by
  have hne : {p : ℕ | Nat.Prime p ∧ R < (p : ℝ)}.Nonempty := by
    obtain ⟨p, hp_ge, hp_pr⟩ := Nat.exists_infinite_primes (Nat.floor (max R 0) + 1)
    refine ⟨p, hp_pr, ?_⟩
    have h1 : R ≤ max R 0 := le_max_left _ _
    have h2 : max R 0 < (Nat.floor (max R 0) : ℝ) + 1 := Nat.lt_floor_add_one _
    have h3 : ((Nat.floor (max R 0) + 1 : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_ge
    push_cast at h3
    linarith
  exact Nat.sInf_mem hne

lemma pR_le_of_not_dvd {R : ℝ} {b : ℤ} (hall : allowed R false b)
    {p : ℕ} (hp : Nat.Prime p) (hnd : ¬ ((p : ℤ) ∣ b)) : pR R ≤ p := by
  have hgt : R < (p : ℝ) := by
    by_contra hle
    exact hnd (hall rfl p hp (not_lt.mp hle))
  exact Nat.sInf_le ⟨hp, hgt⟩

lemma rad_pos {R : ℝ} (hR : 0 < R) (flat : Bool) : 0 < rad R flat := by
  cases flat
  · simp only [rad, Bool.false_eq_true, ↓reduceIte]; linarith [(pR_spec R).2]
  · simp only [rad, ↓reduceIte]; linarith

lemma rad_false_lt_pR {R : ℝ} : rad R false < (pR R : ℝ) := by
  simp only [rad, Bool.false_eq_true, ↓reduceIte]; linarith [(pR_spec R).2]

/-- Abscissa of uniform convergence/holomorphy `σR R flat ∈ [3/4, 1)`. -/
def σR (R : ℝ) (flat : Bool) : ℝ :=
  if flat then 3 / 4
  else max (3 / 4) (1 + Real.log ((rad R false + (pR R : ℝ)) / (2 * (pR R : ℝ))) / Real.log (pR R : ℝ))

/-- Gap ratio `ρR R < 1` bounding `‖ξ * p^{-s}‖` for `flat = false`, `p ≥ pR R`, `Re s ≥ σR R false`. -/
def ρR (R : ℝ) : ℝ := rad R false / ((rad R false + (pR R : ℝ)) / 2)

lemma σR_bounds {R : ℝ} (hR : 0 < R) (flat : Bool) :
    3 / 4 ≤ σR R flat ∧ σR R flat < 1 := by
  cases flat
  · dsimp only [σR, Bool.false_eq_true, ↓reduceIte]
    have hpR := pR_spec R
    have hp2 : (2 : ℝ) ≤ (pR R : ℝ) := by exact_mod_cast hpR.1.two_le
    have hlogp : 0 < Real.log (pR R : ℝ) := Real.log_pos (by linarith)
    have hrad_lt : rad R false < (pR R : ℝ) := rad_false_lt_pR
    have hrad_pos : 0 < rad R false := rad_pos hR false
    set θ : ℝ := (rad R false + (pR R : ℝ)) / (2 * (pR R : ℝ))
    have hθ_pos : 0 < θ := by dsimp only [θ]; positivity
    have hθ_lt1 : θ < 1 := by
      dsimp only [θ]
      rw [div_lt_one (by linarith)]
      linarith
    have hlogθ : Real.log θ < 0 := Real.log_neg hθ_pos hθ_lt1
    have hdiv_neg : Real.log θ / Real.log (pR R : ℝ) < 0 := div_neg_of_neg_of_pos hlogθ hlogp
    exact ⟨le_max_left _ _, max_lt (by norm_num) (by linarith)⟩
  · dsimp only [σR, ↓reduceIte]; norm_num

lemma ρR_bounds {R : ℝ} (hR : 0 < R) : 0 < ρR R ∧ ρR R < 1 := by
  dsimp only [ρR]
  have hrad_pos : 0 < rad R false := rad_pos hR false
  have hrad_lt : rad R false < (pR R : ℝ) := rad_false_lt_pR
  exact ⟨div_pos hrad_pos (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩

lemma norm_xi_mul_cpow_le_ρR {R : ℝ} (hR : 0 < R) {ξ s : ℂ} (hξ : ‖ξ‖ ≤ rad R false)
    (hs : σR R false ≤ s.re) {p : ℕ} (hp : pR R ≤ p) :
    ‖ξ * (p : ℂ) ^ (-s)‖ ≤ ρR R := by
  have hpR := pR_spec R
  have hp2 : (2 : ℝ) ≤ (pR R : ℝ) := by exact_mod_cast hpR.1.two_le
  have hple : (pR R : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hσ_pos : 0 < σR R false := by linarith [(σR_bounds hR false).1]
  have hnorm_p : ‖(p : ℂ) ^ (-s)‖ = (p : ℝ) ^ (-s.re) := by
    rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos (by linarith), neg_re]
  have hp_pow : ((rad R false + (pR R : ℝ)) / 2) ≤ (p : ℝ) ^ s.re := by
    have h1 : (pR R : ℝ) ^ (σR R false) ≤ (p : ℝ) ^ (σR R false) :=
      Real.rpow_le_rpow (by linarith) hple hσ_pos.le
    have h2 : (p : ℝ) ^ (σR R false) ≤ (p : ℝ) ^ s.re :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) hs
    set θ : ℝ := (rad R false + (pR R : ℝ)) / (2 * (pR R : ℝ))
    have hθ_pos : 0 < θ := div_pos (by linarith [rad_pos hR false]) (by linarith)
    have hlogp : 0 < Real.log (pR R : ℝ) := Real.log_pos (by linarith)
    have h3 : 1 + Real.log θ / Real.log (pR R : ℝ) ≤ σR R false := le_max_right _ _
    have h4 : (pR R : ℝ) ^ (1 + Real.log θ / Real.log (pR R : ℝ)) ≤ (pR R : ℝ) ^ (σR R false) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) h3
    have h5 : (pR R : ℝ) ^ (1 + Real.log θ / Real.log (pR R : ℝ)) = (rad R false + (pR R : ℝ)) / 2 := by
      rw [Real.rpow_add (by linarith), Real.rpow_one, Real.rpow_def_of_pos (by linarith)]
      have heq : Real.log (pR R : ℝ) * (Real.log θ / Real.log (pR R : ℝ)) = Real.log θ := by
        field_simp [hlogp.ne']
      rw [heq, Real.exp_log hθ_pos]
      dsimp only [θ]
      field_simp [show (pR R : ℝ) ≠ 0 by linarith]
    linarith
  rw [norm_mul, hnorm_p, Real.rpow_neg (by linarith), ← div_eq_mul_inv]
  dsimp only [ρR]
  have hden_pos : 0 < (rad R false + (pR R : ℝ)) / 2 := by linarith [rad_pos hR false]
  calc ‖ξ‖ / (p : ℝ) ^ s.re
      ≤ rad R false / (p : ℝ) ^ s.re := div_le_div_of_nonneg_right hξ (by linarith)
    _ ≤ rad R false / ((rad R false + (pR R : ℝ)) / 2) :=
        div_le_div_of_nonneg_left (rad_pos hR false).le hden_pos hp_pow

/-- Unramified local Euler factor `hFacUnr flat b ξ s p` (with `ξ^varpi` pulled outside). -/
def hFacUnr (flat : Bool) (b : ℤ) (ξ s : ℂ) (p : ℕ) : ℂ :=
  if Nat.Prime p ∧ ¬ ((p : ℤ) ∣ b) then
    Complex.exp (ξ * Complex.log (1 - (p : ℂ) ^ (-s))) *
      (if p = 2 then
        (if flat then (2 : ℂ) ^ (-s) else (2 : ℂ) ^ (-s) / (1 - ξ * (2 : ℂ) ^ (-s)))
      else
        (if flat then 1 + ((p : ℂ) - 1) / ((p : ℂ) - 2) * ξ * (p : ℂ) ^ (-s)
         else 1 + ((p : ℂ) - 1) / ((p : ℂ) - 2) * (ξ * (p : ℂ) ^ (-s) / (1 - ξ * (p : ℂ) ^ (-s)))))
  else 1

/-- Finite ramified prime-log sum `L_ram b s = ∑_{p ∣ b} log (1 - p^{-s})`. -/
def L_ram (b : ℤ) (s : ℂ) : ℂ :=
  ∑ p ∈ (Int.natAbs b).primeFactors, Complex.log (1 - (p : ℂ) ^ (-s))

/-- Ramified Euler factor `H_ram b ξ s = exp (ξ * L_ram b s)`. -/
def H_ram (b : ℤ) (ξ s : ℂ) : ℂ :=
  Complex.exp (ξ * L_ram b s)

/-- Unramified infinite product `H_unr flat b ξ s = ∏'_p hFacUnr flat b ξ s p`. -/
def H_unr (flat : Bool) (b : ℤ) (ξ s : ℂ) : ℂ :=
  ∏' p : ℕ, hFacUnr flat b ξ s p

/-- Core Euler quotient `H_core = H_unr * H_ram`, whose value at `s = 1` is `G`. -/
def H_core (flat : Bool) (b : ℤ) (ξ s : ℂ) : ℂ :=
  H_unr flat b ξ s * H_ram b ξ s

/-- Full Euler quotient `H_total = ξ^varpi * H_core`, satisfying `F = ζ^ξ * H_total`. -/
def H_total (flat : Bool) (b : ℤ) (ξ s : ℂ) : ℂ :=
  ξ ^ (if Even b then 0 else 1) * H_core flat b ξ s

/-- Partial Euler product `Gpart` matching the theorem statement verbatim. -/
def phiAtOne (flat : Bool) (b : ℤ) (ξ : ℂ) (p : ℕ) : ℂ :=
  if 2 < p ∧ ¬ ((p : ℤ) ∣ b) then
    if flat then 1 + ((p : ℂ) - 1) * ξ / (((p : ℂ) - 2) * (p : ℂ))
    else 1 + ((p : ℂ) - 1) * ξ / (((p : ℂ) - 2) * ((p : ℂ) - ξ))
  else if p = 2 then
    if Even b then 1 else (if flat then 1 / 2 else 1 / (2 - ξ))
  else 1

def Gpart (flat : Bool) (b : ℤ) (ξ : ℂ) (y : ℕ) : ℂ :=
  ∏ p ∈ (Finset.range y).filter Nat.Prime,
    Complex.exp (ξ * (Real.log (1 - 1 / (p : ℝ)) : ℂ)) * phiAtOne flat b ξ p

/-! ### Section 3: Elementary Log-Quadratic Estimate and Tail Bound for `hFacUnr` -/

/-- For `‖u‖ ≤ 1/2`, `‖Complex.log (1 - u) + u‖ ≤ ‖u‖^2`. -/
lemma norm_log_one_sub_add_le {u : ℂ} (hu : ‖u‖ ≤ 1 / 2) :
    ‖Complex.log (1 - u) + u‖ ≤ ‖u‖ ^ 2 := by
  have h1 : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ => Complex.log (1 - (x : ℂ) * u) + (x : ℂ) * u)
        (-((t : ℂ) * u ^ 2 / (1 - (t : ℂ) * u))) t := by
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    have htu : ‖(t : ℂ) * u‖ ≤ 1 / 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
      nlinarith [ht.2, norm_nonneg u]
    have hre : 0 < (1 - (t : ℂ) * u).re := by
      simp only [sub_re, one_re]
      linarith [Complex.re_le_norm ((t : ℂ) * u)]
    have hne : (1 : ℂ) - (t : ℂ) * u ≠ 0 := by
      intro h0; rw [h0] at hre; simp at hre
    have hof : HasDerivAt (fun x : ℝ => (x : ℂ)) (1 : ℂ) t := Complex.ofRealCLM.hasDerivAt
    have hlin : HasDerivAt (fun x : ℝ => 1 - (x : ℂ) * u) (-u) t := by
      simpa only [one_mul] using (hof.mul_const u).const_sub (1 : ℂ)
    have hlog : HasDerivAt (fun x : ℝ => Complex.log (1 - (x : ℂ) * u))
        ((1 - (t : ℂ) * u)⁻¹ * (-u)) t :=
      hasDerivAt_comp_real (f := Complex.log) (h := fun x : ℝ => 1 - (x : ℂ) * u)
        (Complex.hasDerivAt_log (Or.inl hre)) hlin
    have hmul_u : HasDerivAt (fun x : ℝ => (x : ℂ) * u) u t := by
      simpa only [one_mul] using hof.mul_const u
    have hadd : HasDerivAt (fun x : ℝ => Complex.log (1 - (x : ℂ) * u) + (x : ℂ) * u)
        ((1 - (t : ℂ) * u)⁻¹ * (-u) + u) t := hlog.add hmul_u
    exact hadd.congr_deriv (by field_simp [hne]; ring)
  have hcont : ContinuousOn (fun t : ℝ => -((t : ℂ) * u ^ 2 / (1 - (t : ℂ) * u))) (Set.uIcc 0 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    have hnum : ContinuousOn (fun t : ℝ => (t : ℂ) * u ^ 2) (Set.Icc 0 1) :=
      (Complex.continuous_ofReal.mul continuous_const).continuousOn
    have hden : ContinuousOn (fun t : ℝ => (1 : ℂ) - (t : ℂ) * u) (Set.Icc 0 1) :=
      (continuous_const.sub (Complex.continuous_ofReal.mul continuous_const)).continuousOn
    refine (hnum.div hden ?_).neg
    intro t ht
    have htu : ‖(t : ℂ) * u‖ ≤ 1 / 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
      nlinarith [ht.2, norm_nonneg u]
    have hre : 0 < (1 - (t : ℂ) * u).re := by
      simp only [sub_re, one_re]
      linarith [Complex.re_le_norm ((t : ℂ) * u)]
    intro h0; rw [h0] at hre; simp at hre
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt h1 hcont.intervalIntegrable
  simp only [ofReal_one, one_mul, ofReal_zero, zero_mul, sub_zero, Complex.log_one, add_zero] at hftc
  rw [← hftc]
  have hpt : ∀ t ∈ Set.uIoc (0 : ℝ) 1, ‖-((t : ℂ) * u ^ 2 / (1 - (t : ℂ) * u))‖ ≤ 2 * t * ‖u‖ ^ 2 := by
    intro t ht
    rw [Set.uIoc_of_le zero_le_one] at ht
    have htu : ‖(t : ℂ) * u‖ ≤ 1 / 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1.le]
      nlinarith [ht.2, norm_nonneg u]
    have hden : 1 / 2 ≤ ‖(1 : ℂ) - (t : ℂ) * u‖ := by
      have := norm_sub_norm_le (1 : ℂ) ((t : ℂ) * u)
      rw [norm_one] at this; linarith
    rw [norm_neg, norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht.1.le]
    calc t * ‖u‖ ^ 2 / ‖(1 : ℂ) - (t : ℂ) * u‖
        ≤ t * ‖u‖ ^ 2 / (1 / 2) := div_le_div_of_nonneg_left (mul_nonneg ht.1.le (sq_nonneg _)) (by norm_num) hden
      _ = 2 * t * ‖u‖ ^ 2 := by ring
  have hint_bd : ‖∫ t in (0 : ℝ)..1, -((t : ℂ) * u ^ 2 / (1 - (t : ℂ) * u))‖ ≤
      ∫ t in (0 : ℝ)..1, 2 * t * ‖u‖ ^ 2 := by
    refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one
      (Filter.Eventually.of_forall fun t ht => hpt t (by rwa [Set.uIoc_of_le zero_le_one])) ?_
    exact ((continuous_const.mul continuous_id).mul continuous_const).intervalIntegrable _ _
  have heval : (∫ t in (0 : ℝ)..1, (2 : ℝ) * t * ‖u‖ ^ 2) = ‖u‖ ^ 2 := by
    have h2 : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun x : ℝ => x ^ 2 * ‖u‖ ^ 2) (2 * t * ‖u‖ ^ 2) t := by
      intro t _
      have := (hasDerivAt_pow 2 t).mul_const (‖u‖ ^ 2)
      simpa using this
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt h2
      (((continuous_const.mul continuous_id).mul continuous_const).intervalIntegrable _ _)
    simpa using h
  linarith

/-- Uniform `O_R(p^{-3/2})` tail bound on `hFacUnr flat b ξ s p - 1` for large primes `p`. -/
theorem hFacUnr_tail_bound (R : ℝ) (hR : 0 < R) (flat : Bool) :
    ∃ (P₀ : ℕ) (C_u : ℝ), 16 ≤ P₀ ∧ 1 ≤ C_u ∧
      ∀ (b : ℤ) (ξ s : ℂ), ‖ξ‖ ≤ rad R flat → σR R flat ≤ s.re →
        ∀ p : ℕ, P₀ ≤ p →
          ‖hFacUnr flat b ξ s p - 1‖ ≤ C_u * (p : ℝ) ^ (-(3 / 2 : ℝ)) ∧
          ‖hFacUnr flat b ξ s p - 1‖ ≤ 1 / 2 := by
  let M : ℝ := rad R flat
  have hM_pos : 0 < M := rad_pos hR flat
  let C_u : ℝ := 20 * (M + 1) ^ 2
  have hCu_ge1 : 1 ≤ C_u := by dsimp only [C_u]; nlinarith
  let P₀ : ℕ := max 16 (Nat.ceil ((8 * C_u + 8 * M + 8) ^ 2))
  refine ⟨P₀, C_u, le_max_left _ _, hCu_ge1, fun b ξ s hξ hs p hp => ?_⟩
  have hp16 : 16 ≤ p := (le_max_left 16 _).trans hp
  have hpR : (16 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp16
  have hσ_ge : 3 / 4 ≤ s.re := (σR_bounds hR flat).1.trans hs
  by_cases hcond : Nat.Prime p ∧ ¬ ((p : ℤ) ∣ b)
  · have hp2 : p ≠ 2 := by omega
    have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
    set u : ℂ := (p : ℂ) ^ (-s)
    have hu_norm : ‖u‖ = (p : ℝ) ^ (-s.re) := by
      dsimp only [u]
      rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hp_pos, neg_re]
    have hu_le_34 : ‖u‖ ≤ (p : ℝ) ^ (-(3 / 4 : ℝ)) := by
      rw [hu_norm]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    -- Show `(p : ℝ) ^ (-(3/4)) ≤ 1 / (8 * C_u + 8 * M + 8)` and `≤ 1 / 8`
    have hP_ge : (8 * C_u + 8 * M + 8) ^ 2 ≤ (p : ℝ) := by
      have h1 : Nat.ceil ((8 * C_u + 8 * M + 8) ^ 2) ≤ p := (le_max_right _ _).trans hp
      exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
    have hp_sqrt : 8 * C_u + 8 * M + 8 ≤ (p : ℝ) ^ (1 / 2 : ℝ) := by
      have h1 : ((8 * C_u + 8 * M + 8) ^ 2) ^ (1 / 2 : ℝ) ≤ (p : ℝ) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow (by positivity) hP_ge (by norm_num)
      have h2 : ((8 * C_u + 8 * M + 8) ^ 2) ^ (1 / 2 : ℝ) = 8 * C_u + 8 * M + 8 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        norm_num
      rwa [h2] at h1
    have hp_34_inv : (p : ℝ) ^ (-(3 / 4 : ℝ)) ≤ 1 / (8 * C_u + 8 * M + 8) := by
      have h1 : (p : ℝ) ^ (-(3 / 4 : ℝ)) ≤ (p : ℝ) ^ (-(1 / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      have h2 : (p : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / (p : ℝ) ^ (1 / 2 : ℝ) := by
        rw [Real.rpow_neg hp_pos.le, ← one_div]
      calc (p : ℝ) ^ (-(3 / 4 : ℝ)) ≤ 1 / (p : ℝ) ^ (1 / 2 : ℝ) := h2 ▸ h1
        _ ≤ 1 / (8 * C_u + 8 * M + 8) := one_div_le_one_div_of_le (by positivity) hp_sqrt
    have hu_le_half : ‖u‖ ≤ 1 / 2 := by
      have : (1 : ℝ) / (8 * C_u + 8 * M + 8) ≤ 1 / 2 := by
        exact one_div_le_one_div_of_le (by norm_num) (by linarith)
      linarith
    have hξu_le : ‖ξ * u‖ ≤ 1 / 8 := by
      rw [norm_mul]
      calc ‖ξ‖ * ‖u‖ ≤ M * (1 / (8 * C_u + 8 * M + 8)) :=
            mul_le_mul hξ (hu_le_34.trans hp_34_inv) (norm_nonneg _) hM_pos.le
        _ ≤ 1 / 8 := by
            rw [mul_one_div, div_le_iff₀ (by positivity)]
            linarith
    -- First factor: `A = exp (ξ * log (1 - u))`, approximate by `1 - ξ * u`
    set A : ℂ := Complex.exp (ξ * Complex.log (1 - u))
    have hlog_u : ‖Complex.log (1 - u)‖ ≤ 2 * ‖u‖ := norm_log_one_sub_le hu_le_half
    have hlog_err : ‖Complex.log (1 - u) + u‖ ≤ ‖u‖ ^ 2 := norm_log_one_sub_add_le hu_le_half
    have hξlog_le1 : ‖ξ * Complex.log (1 - u)‖ ≤ 1 / 4 := by
      rw [norm_mul]
      calc ‖ξ‖ * ‖Complex.log (1 - u)‖ ≤ ‖ξ‖ * (2 * ‖u‖) := mul_le_mul_of_nonneg_left hlog_u (norm_nonneg _)
        _ = 2 * ‖ξ * u‖ := by rw [norm_mul]; ring
        _ ≤ 1 / 4 := by linarith
    have hA_err : ‖A - (1 - ξ * u)‖ ≤ (4 * M ^ 2 + M) * ‖u‖ ^ 2 := by
      have hexp := Complex.norm_exp_sub_one_sub_id_le (x := ξ * Complex.log (1 - u)) (by linarith)
      have hsplit : A - (1 - ξ * u) =
          (A - 1 - ξ * Complex.log (1 - u)) + ξ * (Complex.log (1 - u) + u) := by ring
      rw [hsplit]
      calc ‖(A - 1 - ξ * Complex.log (1 - u)) + ξ * (Complex.log (1 - u) + u)‖
          ≤ ‖A - 1 - ξ * Complex.log (1 - u)‖ + ‖ξ * (Complex.log (1 - u) + u)‖ := norm_add_le _ _
        _ ≤ ‖ξ * Complex.log (1 - u)‖ ^ 2 + ‖ξ‖ * ‖Complex.log (1 - u) + u‖ := by
            rw [norm_mul]; exact add_le_add hexp le_rfl
        _ ≤ (2 * M * ‖u‖) ^ 2 + M * ‖u‖ ^ 2 := by
            have h1 : ‖ξ * Complex.log (1 - u)‖ ≤ 2 * M * ‖u‖ := by
              rw [norm_mul]
              calc ‖ξ‖ * ‖Complex.log (1 - u)‖ ≤ M * (2 * ‖u‖) :=
                    mul_le_mul hξ hlog_u (norm_nonneg _) hM_pos.le
                _ = 2 * M * ‖u‖ := by ring
            have h2 : ‖ξ * Complex.log (1 - u)‖ ^ 2 ≤ (2 * M * ‖u‖) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) h1 2
            have h3 : ‖ξ‖ * ‖Complex.log (1 - u) + u‖ ≤ M * ‖u‖ ^ 2 :=
              mul_le_mul hξ hlog_err (norm_nonneg _) hM_pos.le
            linarith
        _ = (4 * M ^ 2 + M) * ‖u‖ ^ 2 := by ring
    -- Second factor: `B`, approximate by `1 + ξ * u`
    set B : ℂ := if flat then 1 + ((p : ℂ) - 1) / ((p : ℂ) - 2) * ξ * u
      else 1 + ((p : ℂ) - 1) / ((p : ℂ) - 2) * (ξ * u / (1 - ξ * u))
    have hpm2_pos : (0 : ℝ) < (p : ℝ) - 2 := by linarith
    have hpm2_ne : (p : ℂ) - 2 ≠ 0 := by
      intro h0
      have := congrArg Complex.re h0
      simp at this; linarith
    have hpm2_norm : ‖(p : ℂ) - 2‖ = (p : ℝ) - 2 := by
      rw [show (p : ℂ) - 2 = (((p : ℝ) - 2 : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_of_nonneg hpm2_pos.le]
    have hB_err : ‖B - (1 + ξ * u)‖ ≤ (4 * M + 4 * M ^ 2) * (p : ℝ) ^ (-(3 / 2 : ℝ)) := by
      have hu2_le : ‖u‖ ^ 2 ≤ (p : ℝ) ^ (-(3 / 2 : ℝ)) := by
        calc ‖u‖ ^ 2 ≤ ((p : ℝ) ^ (-(3 / 4 : ℝ))) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hu_le_34 2
          _ = (p : ℝ) ^ (-(3 / 2 : ℝ)) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le]; norm_num
      have hpinv_u : (1 / ((p : ℝ) - 2)) * ‖u‖ ≤ 2 * (p : ℝ) ^ (-(3 / 2 : ℝ)) := by
        have h1 : 1 / ((p : ℝ) - 2) ≤ 2 / (p : ℝ) := by
          rw [div_le_div_iff₀ hpm2_pos hp_pos]; linarith
        have h2 : (2 / (p : ℝ)) * (p : ℝ) ^ (-(3 / 4 : ℝ)) = 2 * (p : ℝ) ^ (-(7 / 4 : ℝ)) := by
          rw [div_eq_mul_inv, mul_assoc, ← Real.rpow_neg_one, ← Real.rpow_add hp_pos]
          norm_num
        have h3 : (p : ℝ) ^ (-(7 / 4 : ℝ)) ≤ (p : ℝ) ^ (-(3 / 2 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        calc (1 / ((p : ℝ) - 2)) * ‖u‖ ≤ (2 / (p : ℝ)) * (p : ℝ) ^ (-(3 / 4 : ℝ)) :=
              mul_le_mul h1 hu_le_34 (norm_nonneg _) (by positivity)
          _ = 2 * (p : ℝ) ^ (-(7 / 4 : ℝ)) := h2
          _ ≤ 2 * (p : ℝ) ^ (-(3 / 2 : ℝ)) := by linarith
      cases flat
      · change ‖(1 + ((p : ℂ) - 1) / ((p : ℂ) - 2) * (ξ * u / (1 - ξ * u))) - (1 + ξ * u)‖ ≤ _
        have hden_ge : (7 / 8 : ℝ) ≤ ‖(1 : ℂ) - ξ * u‖ := by
          have := norm_sub_norm_le (1 : ℂ) (ξ * u)
          rw [norm_one] at this; linarith
        have hden_ne : (1 : ℂ) - ξ * u ≠ 0 := by
          intro h0; rw [h0, norm_zero] at hden_ge; linarith
        have hid : (1 + ((p : ℂ) - 1) / ((p : ℂ) - 2) * (ξ * u / (1 - ξ * u))) - (1 + ξ * u) =
            ξ * u * (1 / ((p : ℂ) - 2) + ξ * u) / (1 - ξ * u) := by
          field_simp [hpm2_ne, hden_ne]; ring
        rw [hid, norm_div, norm_mul]
        have hbrack : ‖1 / ((p : ℂ) - 2) + ξ * u‖ ≤
            1 / ((p : ℝ) - 2) + M * ‖u‖ := by
          calc _ ≤ ‖1 / ((p : ℂ) - 2)‖ + ‖ξ * u‖ := norm_add_le _ _
            _ = 1 / ((p : ℝ) - 2) + ‖ξ‖ * ‖u‖ := by
                rw [norm_div, norm_one, hpm2_norm, norm_mul]
            _ ≤ 1 / ((p : ℝ) - 2) + M * ‖u‖ := by
                have := mul_le_mul_of_nonneg_right hξ (norm_nonneg u)
                linarith
        calc ‖ξ * u‖ * ‖1 / ((p : ℂ) - 2) + ξ * u‖ / ‖(1 : ℂ) - ξ * u‖
            ≤ (M * ‖u‖) * (1 / ((p : ℝ) - 2) + M * ‖u‖) / (7 / 8) := by
              refine div_le_div₀ (by positivity) ?_ (by norm_num) hden_ge
              exact mul_le_mul (by rw [norm_mul]; exact mul_le_mul_of_nonneg_right hξ (norm_nonneg _))
                hbrack (norm_nonneg _) (by positivity)
          _ = (8 / 7) * (M * ((1 / ((p : ℝ) - 2)) * ‖u‖) + M ^ 2 * ‖u‖ ^ 2) := by ring
          _ ≤ (8 / 7) * (M * (2 * (p : ℝ) ^ (-(3 / 2 : ℝ))) + M ^ 2 * (p : ℝ) ^ (-(3 / 2 : ℝ))) := by
              have h1 : M * ((1 / ((p : ℝ) - 2)) * ‖u‖) ≤ M * (2 * (p : ℝ) ^ (-(3 / 2 : ℝ))) :=
                mul_le_mul_of_nonneg_left hpinv_u hM_pos.le
              have h2 : M ^ 2 * ‖u‖ ^ 2 ≤ M ^ 2 * (p : ℝ) ^ (-(3 / 2 : ℝ)) :=
                mul_le_mul_of_nonneg_left hu2_le (by positivity)
              linarith
          _ ≤ (4 * M + 4 * M ^ 2) * (p : ℝ) ^ (-(3 / 2 : ℝ)) := by
              have hpp : 0 ≤ (p : ℝ) ^ (-(3 / 2 : ℝ)) := Real.rpow_nonneg hp_pos.le _
              nlinarith
      · change ‖(1 + ((p : ℂ) - 1) / ((p : ℂ) - 2) * ξ * u) - (1 + ξ * u)‖ ≤ _
        have hid : (1 + ((p : ℂ) - 1) / ((p : ℂ) - 2) * ξ * u) - (1 + ξ * u) =
            (1 / ((p : ℂ) - 2)) * (ξ * u) := by
          field_simp [hpm2_ne]; ring
        rw [hid, norm_mul, norm_div, norm_one, hpm2_norm, norm_mul]
        calc (1 / ((p : ℝ) - 2)) * (‖ξ‖ * ‖u‖)
            ≤ M * ((1 / ((p : ℝ) - 2)) * ‖u‖) := by
              have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hξ (norm_nonneg u)) (by positivity : 0 ≤ 1 / ((p : ℝ) - 2))
              linarith
          _ ≤ M * (2 * (p : ℝ) ^ (-(3 / 2 : ℝ))) := mul_le_mul_of_nonneg_left hpinv_u hM_pos.le
          _ ≤ (4 * M + 4 * M ^ 2) * (p : ℝ) ^ (-(3 / 2 : ℝ)) := by
              have hpp : 0 ≤ (p : ℝ) ^ (-(3 / 2 : ℝ)) := Real.rpow_nonneg hp_pos.le _
              nlinarith [sq_nonneg M]
    have hu2_le : ‖u‖ ^ 2 ≤ (p : ℝ) ^ (-(3 / 2 : ℝ)) := by
      calc ‖u‖ ^ 2 ≤ ((p : ℝ) ^ (-(3 / 4 : ℝ))) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hu_le_34 2
        _ = (p : ℝ) ^ (-(3 / 2 : ℝ)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le]; norm_num
    have hB_norm : ‖B‖ ≤ 2 := by
      have h1 : ‖B - (1 + ξ * u)‖ ≤ 1 / 2 := by
        have hpp_small : (p : ℝ) ^ (-(3 / 2 : ℝ)) ≤ 1 / (8 * C_u + 8 * M + 8) := by
          have : (p : ℝ) ^ (-(3 / 2 : ℝ)) ≤ (p : ℝ) ^ (-(3 / 4 : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
          exact this.trans hp_34_inv
        calc ‖B - (1 + ξ * u)‖ ≤ (4 * M + 4 * M ^ 2) * (1 / (8 * C_u + 8 * M + 8)) :=
              hB_err.trans (mul_le_mul_of_nonneg_left hpp_small (by positivity))
          _ ≤ 1 / 2 := by
              rw [mul_one_div, div_le_iff₀ (by positivity)]
              dsimp only [C_u]; nlinarith
      calc ‖B‖ = ‖(B - (1 + ξ * u)) + (1 + ξ * u)‖ := by ring_nf
        _ ≤ ‖B - (1 + ξ * u)‖ + (‖(1 : ℂ)‖ + ‖ξ * u‖) := (norm_add_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))
        _ ≤ 1 / 2 + (1 + 1 / 8) := by rw [norm_one]; linarith
        _ ≤ 2 := by norm_num
    have hfac_eq : hFacUnr flat b ξ s p = A * B := by
      unfold hFacUnr
      rw [ite_eq_left hcond, ite_eq_right hp2]
    have hprod_id : A * B - 1 = (A - (1 - ξ * u)) * B + (1 - ξ * u) * (B - (1 + ξ * u)) - (ξ * u) ^ 2 := by
      ring
    have hmain_bd : ‖hFacUnr flat b ξ s p - 1‖ ≤ C_u * (p : ℝ) ^ (-(3 / 2 : ℝ)) := by
      rw [hfac_eq, hprod_id]
      have h1mξu : ‖(1 : ℂ) - ξ * u‖ ≤ 2 := by
        calc ‖(1 : ℂ) - ξ * u‖ ≤ ‖(1 : ℂ)‖ + ‖ξ * u‖ := norm_sub_le _ _
          _ ≤ 1 + 1 / 8 := by rw [norm_one]; linarith
          _ ≤ 2 := by norm_num
      have hξu2 : ‖(ξ * u) ^ 2‖ ≤ M ^ 2 * (p : ℝ) ^ (-(3 / 2 : ℝ)) := by
        rw [norm_pow, norm_mul]
        calc (‖ξ‖ * ‖u‖) ^ 2 = ‖ξ‖ ^ 2 * ‖u‖ ^ 2 := by ring
          _ ≤ M ^ 2 * (p : ℝ) ^ (-(3 / 2 : ℝ)) :=
              mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hξ 2) hu2_le (sq_nonneg _) (sq_nonneg _)
      calc ‖(A - (1 - ξ * u)) * B + (1 - ξ * u) * (B - (1 + ξ * u)) - (ξ * u) ^ 2‖
          ≤ ‖(A - (1 - ξ * u)) * B‖ + ‖(1 - ξ * u) * (B - (1 + ξ * u))‖ + ‖(ξ * u) ^ 2‖ := by
            calc _ ≤ ‖(A - (1 - ξ * u)) * B + (1 - ξ * u) * (B - (1 + ξ * u))‖ + ‖(ξ * u) ^ 2‖ :=
                  norm_sub_le _ _
              _ ≤ _ := add_le_add (norm_add_le _ _) le_rfl
        _ = ‖A - (1 - ξ * u)‖ * ‖B‖ + ‖(1 : ℂ) - ξ * u‖ * ‖B - (1 + ξ * u)‖ + ‖(ξ * u) ^ 2‖ := by
            rw [norm_mul, norm_mul]
        _ ≤ ((4 * M ^ 2 + M) * (p : ℝ) ^ (-(3 / 2 : ℝ))) * 2 +
              2 * ((4 * M + 4 * M ^ 2) * (p : ℝ) ^ (-(3 / 2 : ℝ))) +
              M ^ 2 * (p : ℝ) ^ (-(3 / 2 : ℝ)) := by
            have hA' : ‖A - (1 - ξ * u)‖ ≤ (4 * M ^ 2 + M) * (p : ℝ) ^ (-(3 / 2 : ℝ)) :=
              hA_err.trans (mul_le_mul_of_nonneg_left hu2_le (by positivity))
            have h1 := mul_le_mul hA' hB_norm (norm_nonneg _) (by positivity)
            have h2 := mul_le_mul h1mξu hB_err (norm_nonneg _) (by norm_num)
            linarith
        _ = (17 * M ^ 2 + 10 * M) * (p : ℝ) ^ (-(3 / 2 : ℝ)) := by ring
        _ ≤ C_u * (p : ℝ) ^ (-(3 / 2 : ℝ)) := by
            refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hp_pos.le _)
            dsimp only [C_u]; nlinarith
    refine ⟨hmain_bd, hmain_bd.trans ?_⟩
    have hpp_small : (p : ℝ) ^ (-(3 / 2 : ℝ)) ≤ 1 / (8 * C_u + 8 * M + 8) :=
      (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)).trans hp_34_inv
    calc C_u * (p : ℝ) ^ (-(3 / 2 : ℝ))
        ≤ C_u * (1 / (8 * C_u + 8 * M + 8)) := mul_le_mul_of_nonneg_left hpp_small (by linarith)
      _ ≤ 1 / 2 := by
          rw [mul_one_div, div_le_iff₀ (by positivity)]
          linarith
  · unfold hFacUnr
    rw [ite_eq_right hcond, sub_self, norm_zero]
    exact ⟨mul_nonneg (by linarith) (Real.rpow_nonneg (by positivity) _), by norm_num⟩

/-! ### Section 4: Holomorphy and Uniform Bounds of `H_unr` -/

/-- Individual factor `s ↦ hFacUnr flat b ξ s p` is holomorphic on `{Re s > σR R flat}`. -/
lemma differentiableOn_hFacUnr {R : ℝ} (hR : 0 < R) (flat : Bool) {b : ℤ}
    (hall : allowed R flat b) {ξ : ℂ} (hξ : ‖ξ‖ ≤ rad R flat) (p : ℕ) :
    DifferentiableOn ℂ (fun s : ℂ => hFacUnr flat b ξ s p) {s : ℂ | σR R flat < s.re} := by
  by_cases hcond : Nat.Prime p ∧ ¬ ((p : ℤ) ∣ b)
  · have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hcond.1.pos
    have hp2_le : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hcond.1.two_le
    have hcpow : DifferentiableOn ℂ (fun s : ℂ => (p : ℂ) ^ (-s)) {s : ℂ | σR R flat < s.re} := by
      intro s _
      refine (DifferentiableAt.cpow (differentiableAt_const (p : ℂ)) differentiableAt_id.neg
        (Or.inl (by simp; exact hcond.1.pos))).differentiableWithinAt
    have hlog : DifferentiableOn ℂ (fun s : ℂ => Complex.log (1 - (p : ℂ) ^ (-s)))
        {s : ℂ | σR R flat < s.re} := by
      intro s hs
      have hre : 0 < (1 - (p : ℂ) ^ (-s)).re := by
        have hlt : ‖(p : ℂ) ^ (-s)‖ < 1 := by
          rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hp_pos, neg_re]
          exact Real.rpow_lt_one_of_one_lt_of_neg (by linarith)
            (by linarith [Set.mem_ofPred.mp hs, (σR_bounds hR flat).1])
        simp only [sub_re, one_re]
        linarith [Complex.re_le_norm ((p : ℂ) ^ (-s))]
      exact ((Complex.hasDerivAt_log (Or.inl hre)).differentiableAt.comp s
        (differentiableAt_const (1 : ℂ) |>.sub (hcpow s hs |>.differentiableAt
          ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs)))).differentiableWithinAt
    have hexp : DifferentiableOn ℂ (fun s : ℂ => Complex.exp (ξ * Complex.log (1 - (p : ℂ) ^ (-s))))
        {s : ℂ | σR R flat < s.re} := (hlog.const_mul ξ).cexp
    have hden_ne : flat = false → ∀ s ∈ {s : ℂ | σR R flat < s.re}, (1 : ℂ) - ξ * (p : ℂ) ^ (-s) ≠ 0 := by
      intro hfl s hs h0
      subst hfl
      have hle := norm_xi_mul_cpow_le_ρR hR hξ (Set.mem_ofPred.mp hs).le
        (pR_le_of_not_dvd hall hcond.1 hcond.2)
      have h1 : ‖ξ * (p : ℂ) ^ (-s)‖ = 1 := by
        rw [show ξ * (p : ℂ) ^ (-s) = 1 from (sub_eq_zero.mp h0).symm, norm_one]
      linarith [(ρR_bounds hR).2]
    have hfun : (fun s : ℂ => hFacUnr flat b ξ s p) = fun s : ℂ =>
        Complex.exp (ξ * Complex.log (1 - (p : ℂ) ^ (-s))) *
          (if p = 2 then
            (if flat then (2 : ℂ) ^ (-s) else (2 : ℂ) ^ (-s) / (1 - ξ * (2 : ℂ) ^ (-s)))
          else
            (if flat then 1 + ((p : ℂ) - 1) / ((p : ℂ) - 2) * ξ * (p : ℂ) ^ (-s)
             else 1 + ((p : ℂ) - 1) / ((p : ℂ) - 2) * (ξ * (p : ℂ) ^ (-s) / (1 - ξ * (p : ℂ) ^ (-s))))) := by
      ext s; unfold hFacUnr; rw [ite_eq_left hcond]
    rw [hfun]
    refine hexp.mul ?_
    split_ifs with hp2 hfl hfl
    · subst hp2; exact hcpow
    · subst hp2
      have hff : flat = false := Bool.eq_false_iff.mpr hfl
      exact hcpow.div (differentiableOn_const _ |>.sub (hcpow.const_mul ξ)) (hden_ne hff)
    · exact differentiableOn_const _ |>.add (hcpow.const_mul _)
    · have hff : flat = false := Bool.eq_false_iff.mpr hfl
      exact differentiableOn_const _ |>.add
        (((hcpow.const_mul ξ).div (differentiableOn_const _ |>.sub (hcpow.const_mul ξ))
          (hden_ne hff)).const_mul _)
  · have hfun : (fun s : ℂ => hFacUnr flat b ξ s p) = fun _ => 1 := by
      ext s; unfold hFacUnr; rw [ite_eq_right hcond]
    rw [hfun]
    exact differentiableOn_const 1

/-- Uniform bound on individual factor `hFacUnr` for any `p` on `{Re s ≥ σR R flat}`. -/
lemma norm_hFacUnr_le_const (R : ℝ) (hR : 0 < R) (flat : Bool) :
    ∃ B₀ : ℝ, 1 ≤ B₀ ∧ ∀ (b : ℤ) (ξ s : ℂ), allowed R flat b → ‖ξ‖ ≤ rad R flat →
      σR R flat ≤ s.re → ∀ p : ℕ, ‖hFacUnr flat b ξ s p‖ ≤ B₀ := by
  let M : ℝ := rad R flat
  have hM_pos : 0 < M := rad_pos hR flat
  let gap : ℝ := if flat then 1 else 1 - ρR R
  have hgap_pos : 0 < gap := by
    cases flat
    · simp only [gap, Bool.false_eq_true, ↓reduceIte]; linarith [(ρR_bounds hR).2]
    · simp only [gap, ↓reduceIte]; norm_num
  -- For `p ≥ 2` and `Re s ≥ 3/4`: `‖p^{-s}‖ ≤ 2^{-3/4} ≤ 3/5`, so `‖log(1 - p^{-s})‖ ≤ 3`.
  let B₀ : ℝ := Real.exp (3 * M) * (1 + 2 * M / gap + 1 / gap)
  refine ⟨max 1 B₀, le_max_left _ _, fun b ξ s hall hξ hs p => ?_⟩
  refine le_trans ?_ (le_max_right 1 B₀)
  by_cases hcond : Nat.Prime p ∧ ¬ ((p : ℤ) ∣ b)
  · have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hcond.1.two_le
    have hσ_ge : 3 / 4 ≤ s.re := (σR_bounds hR flat).1.trans hs
    have hu_norm : ‖(p : ℂ) ^ (-s)‖ ≤ 3 / 5 := by
      rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos (by linarith), neg_re]
      have h1 : (p : ℝ) ^ (-s.re) ≤ (2 : ℝ) ^ (-(3 / 4 : ℝ)) := by
        calc (p : ℝ) ^ (-s.re) ≤ (2 : ℝ) ^ (-s.re) :=
              Real.rpow_le_rpow_of_nonpos (by norm_num) hp2 (by linarith)
          _ ≤ (2 : ℝ) ^ (-(3 / 4 : ℝ)) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      -- `2^{-3/4} ≤ 3/5 ↔ (3/5)^4 ≥ 2^{-3} = 1/8 ↔ 81/625 ≥ 1/8 = 81/648` (648 > 625)!
      have h2 : (2 : ℝ) ^ (-(3 / 4 : ℝ)) ≤ 3 / 5 := by
        have h4 : ((2 : ℝ) ^ (-(3 / 4 : ℝ))) ^ 4 ≤ (3 / 5 : ℝ) ^ 4 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
          norm_num
        have hnn : 0 ≤ (2 : ℝ) ^ (-(3 / 4 : ℝ)) := Real.rpow_nonneg (by norm_num) _
        nlinarith [sq_nonneg ((2 : ℝ) ^ (-(3 / 4 : ℝ)) - 3 / 5), sq_nonneg ((2 : ℝ) ^ (-(3 / 4 : ℝ)))]
      exact h1.trans h2
    have hlog_bd : ‖Complex.log (1 - (p : ℂ) ^ (-s))‖ ≤ 3 := by
      have h1 := Complex.norm_log_one_add_le (z := -(p : ℂ) ^ (-s)) (by rw [norm_neg]; linarith)
      rw [show (1 : ℂ) + -(p : ℂ) ^ (-s) = 1 - (p : ℂ) ^ (-s) by ring, norm_neg] at h1
      have hinv : (1 - ‖(p : ℂ) ^ (-s)‖)⁻¹ ≤ 5 / 2 := by
        exact (inv_le_comm₀ (by linarith) (by norm_num)).mpr (by norm_num; linarith)
      have hsq : ‖(p : ℂ) ^ (-s)‖ ^ 2 * (1 - ‖(p : ℂ) ^ (-s)‖)⁻¹ / 2 ≤ 1 := by
        have h2 : ‖(p : ℂ) ^ (-s)‖ ^ 2 ≤ (3 / 5 : ℝ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hu_norm 2
        have h3 : ‖(p : ℂ) ^ (-s)‖ ^ 2 * (1 - ‖(p : ℂ) ^ (-s)‖)⁻¹ ≤ (3 / 5 : ℝ) ^ 2 * (5 / 2) :=
          mul_le_mul h2 hinv (inv_nonneg.mpr (by linarith)) (by norm_num)
        linarith
      linarith
    have hexp_bd : ‖Complex.exp (ξ * Complex.log (1 - (p : ℂ) ^ (-s)))‖ ≤ Real.exp (3 * M) := by
      rw [Complex.norm_exp]
      refine Real.exp_le_exp.mpr ?_
      calc (ξ * Complex.log (1 - (p : ℂ) ^ (-s))).re
          ≤ ‖ξ * Complex.log (1 - (p : ℂ) ^ (-s))‖ := Complex.re_le_norm _
        _ = ‖ξ‖ * ‖Complex.log (1 - (p : ℂ) ^ (-s))‖ := norm_mul _ _
        _ ≤ M * 3 := mul_le_mul hξ hlog_bd (norm_nonneg _) hM_pos.le
        _ = 3 * M := by ring
    unfold hFacUnr
    rw [ite_eq_left hcond, norm_mul]
    refine mul_le_mul hexp_bd ?_ (norm_nonneg _) (Real.exp_pos _).le
    have hden_ge : flat = false → gap ≤ ‖(1 : ℂ) - ξ * (p : ℂ) ^ (-s)‖ := by
      intro hfl
      subst hfl
      have hle := norm_xi_mul_cpow_le_ρR hR hξ hs (pR_le_of_not_dvd hall hcond.1 hcond.2)
      have := norm_sub_norm_le (1 : ℂ) (ξ * (p : ℂ) ^ (-s))
      rw [norm_one] at this
      simp only [gap, Bool.false_eq_true, ↓reduceIte]
      linarith
    split_ifs with hp2_eq hfl hfl
    · subst hp2_eq
      calc ‖(2 : ℂ) ^ (-s)‖ ≤ 3 / 5 := hu_norm
        _ ≤ 1 + 2 * M / gap + 1 / gap := by
            have : 0 ≤ 2 * M / gap := by positivity
            have : 0 ≤ 1 / gap := by positivity
            linarith
    · subst hp2_eq
      have hff : flat = false := Bool.eq_false_iff.mpr hfl
      rw [norm_div]
      calc ‖(2 : ℂ) ^ (-s)‖ / ‖(1 : ℂ) - ξ * (2 : ℂ) ^ (-s)‖
          ≤ 1 / gap := div_le_div₀ zero_le_one (by linarith) hgap_pos (hden_ge hff)
        _ ≤ 1 + 2 * M / gap + 1 / gap := by
            have : 0 ≤ 2 * M / gap := by positivity
            linarith
    · have hp3 : (3 : ℝ) ≤ (p : ℝ) := by
        have : 3 ≤ p := by have := hcond.1.two_le; omega
        exact_mod_cast this
      have hrat : ‖((p : ℂ) - 1) / ((p : ℂ) - 2)‖ ≤ 2 := by
        rw [norm_div,
          show (p : ℂ) - 1 = (((p : ℝ) - 1 : ℝ) : ℂ) by push_cast; ring,
          show (p : ℂ) - 2 = (((p : ℝ) - 2 : ℝ) : ℂ) by push_cast; ring,
          Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg (by linarith),
          div_le_iff₀ (by linarith)]
        linarith
      have hgap1 : gap = 1 := by simp [gap, hfl]
      calc ‖1 + ((p : ℂ) - 1) / ((p : ℂ) - 2) * ξ * (p : ℂ) ^ (-s)‖
          ≤ 1 + ‖((p : ℂ) - 1) / ((p : ℂ) - 2)‖ * ‖ξ‖ * ‖(p : ℂ) ^ (-s)‖ := by
            refine (norm_add_le _ _).trans ?_
            rw [norm_one, norm_mul, norm_mul]
        _ ≤ 1 + 2 * M * 1 := by
            have h1 := mul_le_mul hrat hξ (norm_nonneg _) (by norm_num)
            have h2 := mul_le_mul h1 (hu_norm.trans (by norm_num : (3 / 5 : ℝ) ≤ 1)) (norm_nonneg _) (by positivity)
            linarith
        _ ≤ 1 + 2 * M / gap + 1 / gap := by rw [hgap1]; norm_num
    · have hff : flat = false := Bool.eq_false_iff.mpr hfl
      have hp3 : (3 : ℝ) ≤ (p : ℝ) := by
        have : 3 ≤ p := by have := hcond.1.two_le; omega
        exact_mod_cast this
      have hrat : ‖((p : ℂ) - 1) / ((p : ℂ) - 2)‖ ≤ 2 := by
        rw [norm_div,
          show (p : ℂ) - 1 = (((p : ℝ) - 1 : ℝ) : ℂ) by push_cast; ring,
          show (p : ℂ) - 2 = (((p : ℝ) - 2 : ℝ) : ℂ) by push_cast; ring,
          Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg (by linarith),
          div_le_iff₀ (by linarith)]
        linarith
      calc ‖1 + ((p : ℂ) - 1) / ((p : ℂ) - 2) * (ξ * (p : ℂ) ^ (-s) / (1 - ξ * (p : ℂ) ^ (-s)))‖
          ≤ 1 + ‖((p : ℂ) - 1) / ((p : ℂ) - 2)‖ * (‖ξ‖ * ‖(p : ℂ) ^ (-s)‖ / ‖(1 : ℂ) - ξ * (p : ℂ) ^ (-s)‖) := by
            refine (norm_add_le _ _).trans ?_
            simp only [norm_one, norm_mul, norm_div, le_rfl]
        _ ≤ 1 + 2 * (M / gap) := by
            have hnum : ‖ξ‖ * ‖(p : ℂ) ^ (-s)‖ ≤ M := by
              calc ‖ξ‖ * ‖(p : ℂ) ^ (-s)‖ ≤ M * 1 := mul_le_mul hξ (hu_norm.trans (by norm_num)) (norm_nonneg _) hM_pos.le
                _ = M := mul_one M
            have hdiv : ‖ξ‖ * ‖(p : ℂ) ^ (-s)‖ / ‖(1 : ℂ) - ξ * (p : ℂ) ^ (-s)‖ ≤ M / gap :=
              div_le_div₀ hM_pos.le hnum hgap_pos (hden_ge hff)
            have hmul := mul_le_mul hrat hdiv (by positivity) (by norm_num)
            linarith
        _ ≤ 1 + 2 * M / gap + 1 / gap := by
            rw [mul_div_assoc]
            have : 0 ≤ 1 / gap := by positivity
            linarith
  · unfold hFacUnr
    rw [ite_eq_right hcond, norm_one]
    have h1 : 1 ≤ Real.exp (3 * M) := Real.one_le_exp (by positivity)
    have h2 : 1 ≤ 1 + 2 * M / gap + 1 / gap := by
      have : 0 ≤ 2 * M / gap := by positivity
      have : 0 ≤ 1 / gap := by positivity
      linarith
    dsimp only [B₀]
    nlinarith

/-- Decomposition of `H_unr` as a finite product times the exponential of a convergent log-sum,
yielding `HasProd`, holomorphy on `{Re s > σR}`, and a uniform bound independent of `b`. -/
theorem H_unr_holomorphic_and_bounded (R : ℝ) (hR : 0 < R) (flat : Bool) :
    ∃ M_u : ℝ, 1 ≤ M_u ∧
      ∀ (b : ℤ) (ξ : ℂ), allowed R flat b → ‖ξ‖ ≤ rad R flat →
        DifferentiableOn ℂ (H_unr flat b ξ) {s : ℂ | σR R flat < s.re} ∧
        (∀ s : ℂ, σR R flat ≤ s.re →
          Multipliable (fun p : ℕ => hFacUnr flat b ξ s p) ∧
          ‖H_unr flat b ξ s‖ ≤ M_u) := by
  obtain ⟨P₀, C_u, hP₀, hCu, htail⟩ := hFacUnr_tail_bound R hR flat
  obtain ⟨B₀, hB₀, hB⟩ := norm_hFacUnr_le_const R hR flat
  have hsum32 : Summable (fun p : ℕ => (2 * C_u) * (p : ℝ) ^ (-(3 / 2 : ℝ))) := by
    refine ((Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 3 / 2)).congr fun p => ?_).mul_left (2 * C_u)
    rw [Real.rpow_neg (Nat.cast_nonneg p), inv_eq_one_div]
  let S32 : ℝ := ∑' p : ℕ, (2 * C_u) * (p : ℝ) ^ (-(3 / 2 : ℝ))
  have hS32_nn : 0 ≤ S32 := tsum_nonneg fun p => mul_nonneg (by linarith) (Real.rpow_nonneg (Nat.cast_nonneg p) _)
  refine ⟨max 1 (B₀ ^ P₀ * Real.exp S32), le_max_left _ _, fun b ξ hall hξ => ?_⟩
  let logTail (s : ℂ) : ℂ := ∑' p : ℕ, if P₀ ≤ p then Complex.log (hFacUnr flat b ξ s p) else 0
  have hlog_bound : ∀ s : ℂ, σR R flat ≤ s.re → ∀ p : ℕ,
      ‖if P₀ ≤ p then Complex.log (hFacUnr flat b ξ s p) else 0‖ ≤
        (2 * C_u) * (p : ℝ) ^ (-(3 / 2 : ℝ)) := by
    intro s hs p
    split_ifs with hp
    · obtain ⟨hb1, hb2⟩ := htail b ξ s hξ hs p hp
      have h1 : Complex.log (hFacUnr flat b ξ s p) = Complex.log (1 - (1 - hFacUnr flat b ξ s p)) := by
        congr 1; ring
      rw [h1]
      have h2 := norm_log_one_sub_le (z := 1 - hFacUnr flat b ξ s p) (by rwa [norm_sub_rev])
      rw [norm_sub_rev] at h2
      linarith
    · rw [norm_zero]; exact mul_nonneg (by linarith) (Real.rpow_nonneg (Nat.cast_nonneg p) _)
  have hlog_sum : ∀ s : ℂ, σR R flat ≤ s.re →
      Summable (fun p : ℕ => if P₀ ≤ p then Complex.log (hFacUnr flat b ξ s p) else 0) := by
    intro s hs
    exact Summable.of_norm_bounded hsum32 (hlog_bound s hs)
  have hprod_split : ∀ s : ℂ, σR R flat ≤ s.re →
      HasProd (fun p : ℕ => hFacUnr flat b ξ s p)
        ((∏ p ∈ Finset.range P₀, hFacUnr flat b ξ s p) * Complex.exp (logTail s)) := by
    intro s hs
    have hexp_tail : HasProd (fun p : ℕ => if P₀ ≤ p then hFacUnr flat b ξ s p else 1)
        (Complex.exp (logTail s)) := by
      have h1 := (hlog_sum s hs).hasSum.cexp
      refine h1.congr (fun t => Finset.prod_congr rfl fun p _ => ?_)
      dsimp only [Function.comp_def]
      split_ifs with hp
      · obtain ⟨_, hb2⟩ := htail b ξ s hξ hs p hp
        have hne : hFacUnr flat b ξ s p ≠ 0 := by
          intro h0
          rw [h0, zero_sub, norm_neg, norm_one] at hb2
          linarith
        exact Complex.exp_log hne
      · exact Complex.exp_zero
    have hfin : HasProd (fun p : ℕ => if p < P₀ then hFacUnr flat b ξ s p else 1)
        (∏ p ∈ Finset.range P₀, hFacUnr flat b ξ s p) := by
      rw [HasProd]
      refine tendsto_atTop_of_eventually_const (i₀ := Finset.range P₀) fun t ht => ?_
      rw [← Finset.prod_subset ht (fun p _ hp => by
        have hge : ¬ (p < P₀) := by simpa [Finset.mem_range] using hp
        exact ite_eq_right hge)]
      exact Finset.prod_congr rfl fun p hp => ite_eq_left (Finset.mem_range.mp hp)
    have hmul := hfin.mul hexp_tail
    refine hmul.congr fun t => Finset.prod_congr rfl fun p _ => ?_
    by_cases hp : p < P₀
    · have hnp : ¬ (P₀ ≤ p) := by omega
      simp [hp, hnp]
    · have hge : P₀ ≤ p := by omega
      simp [hp, hge]
  constructor
  · -- Holomorphy of `H_unr` on `{σR < s.re}` via `Complex.differentiableOn_tsum_of_summable_norm`
    have hlog_diff : DifferentiableOn ℂ logTail {s : ℂ | σR R flat < s.re} := by
      refine Complex.differentiableOn_tsum_of_summable_norm hsum32 ?_
        (isOpen_lt continuous_const Complex.continuous_re)
        (fun p s hs => hlog_bound s (Set.mem_ofPred.mp hs).le p)
      intro p
      by_cases hp : P₀ ≤ p
      · simp only [hp, ↓reduceIte]
        intro s hs
        obtain ⟨_, hb2⟩ := htail b ξ s hξ (Set.mem_ofPred.mp hs).le p hp
        have hre : 0 < (hFacUnr flat b ξ s p).re := by
          have := Complex.re_le_norm (1 - hFacUnr flat b ξ s p)
          rw [sub_re, one_re, norm_sub_rev] at this
          linarith
        have hfd := (differentiableOn_hFacUnr hR flat hall hξ p s hs).differentiableAt
          ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs)
        exact ((Complex.hasDerivAt_log (Or.inl hre)).differentiableAt.comp s hfd).differentiableWithinAt
      · simp only [hp, ↓reduceIte]; exact differentiableOn_const 0
    have hfin_diff : DifferentiableOn ℂ (fun s : ℂ => ∏ p ∈ Finset.range P₀, hFacUnr flat b ξ s p)
        {s : ℂ | σR R flat < s.re} := by
      induction Finset.range P₀ using Finset.induction_on with
      | empty => simp [differentiableOn_const]
      | @insert a t ha ih =>
        have heq : (fun s : ℂ => ∏ p ∈ insert a t, hFacUnr flat b ξ s p) =
            fun s : ℂ => hFacUnr flat b ξ s a * ∏ p ∈ t, hFacUnr flat b ξ s p := by
          ext s; exact Finset.prod_insert ha
        rw [heq]
        exact (differentiableOn_hFacUnr hR flat hall hξ a).mul ih
    have hprod_diff := hfin_diff.mul hlog_diff.cexp
    refine hprod_diff.congr fun s hs => ?_
    exact (hprod_split s (Set.mem_ofPred.mp hs).le).tprod_eq
  · -- Multipliable & uniform norm bound on `{σR ≤ s.re}`
    intro s hs
    have hp_has := hprod_split s hs
    refine ⟨hp_has.multipliable, ?_⟩
    rw [H_unr, hp_has.tprod_eq, norm_mul]
    have hfin_bd : ‖∏ p ∈ Finset.range P₀, hFacUnr flat b ξ s p‖ ≤ B₀ ^ P₀ := by
      rw [norm_prod]
      have hcard : ∀ t : Finset ℕ, ∏ p ∈ t, ‖hFacUnr flat b ξ s p‖ ≤ B₀ ^ t.card := by
        intro t
        induction t using Finset.induction_on with
        | empty => simp
        | @insert a t ha ih =>
          rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
          exact mul_le_mul (hB b ξ s hall hξ hs a) ih (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by linarith)
      simpa [Finset.card_range] using hcard (Finset.range P₀)
    have htail_bd : ‖Complex.exp (logTail s)‖ ≤ Real.exp S32 := by
      rw [Complex.norm_exp]
      refine Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans ?_)
      calc ‖logTail s‖
          ≤ ∑' p : ℕ, ‖if P₀ ≤ p then Complex.log (hFacUnr flat b ξ s p) else 0‖ :=
            norm_tsum_le_tsum_norm (hlog_sum s hs).norm
        _ ≤ S32 := Summable.tsum_le_tsum (hlog_bound s hs) (hlog_sum s hs).norm hsum32
    exact (mul_le_mul hfin_bd htail_bd (norm_nonneg _) (pow_nonneg (by linarith) _)).trans
      (le_max_right _ _)

/-! ### Section 5: Ramified Bounds, Combined Bounds for `H_total`, and Limit `Gpart → H_core 1` -/

lemma differentiableOn_L_ram (b : ℤ) :
    DifferentiableOn ℂ (L_ram b) {s : ℂ | 0 < s.re} := by
  unfold L_ram
  refine DifferentiableOn.fun_sum fun p hp => ?_
  have hpr := Nat.prime_of_mem_primeFactors hp
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpr.two_le
  intro s hs
  have hre : 0 < (1 - (p : ℂ) ^ (-s)).re := by
    have hlt : ‖(p : ℂ) ^ (-s)‖ < 1 := by
      rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos (by linarith), neg_re]
      exact Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by linarith [Set.mem_ofPred.mp hs])
    simp only [sub_re, one_re]
    linarith [Complex.re_le_norm ((p : ℂ) ^ (-s))]
  have hcp : DifferentiableAt ℂ (fun z : ℂ => 1 - (p : ℂ) ^ (-z)) s :=
    (differentiableAt_const (1 : ℂ)).sub
      (DifferentiableAt.cpow (differentiableAt_const (p : ℂ)) differentiableAt_id.neg (Or.inl (by simp; exact hpr.pos)))
  exact ((Complex.hasDerivAt_log (Or.inl hre)).differentiableAt.comp s hcp).differentiableWithinAt

lemma hasDerivAt_L_ram (b : ℤ) {s : ℂ} (hs : 0 < s.re) :
    HasDerivAt (L_ram b)
      (∑ p ∈ (Int.natAbs b).primeFactors,
        ((Real.log (p : ℝ) : ℂ) * (p : ℂ) ^ (-s)) / (1 - (p : ℂ) ^ (-s))) s := by
  unfold L_ram
  refine HasDerivAt.fun_sum fun p hp => ?_
  have hpr := Nat.prime_of_mem_primeFactors hp
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpr.two_le
  have hre : 0 < (1 - (p : ℂ) ^ (-s)).re := by
    have hlt : ‖(p : ℂ) ^ (-s)‖ < 1 := by
      rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos (by linarith), neg_re]
      exact Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by linarith)
    simp only [sub_re, one_re]
    linarith [Complex.re_le_norm ((p : ℂ) ^ (-s))]
  have hcp : HasDerivAt (fun z : ℂ => (p : ℂ) ^ (-z)) ((p : ℂ) ^ (-s) * (-(Real.log (p : ℝ) : ℂ))) s := by
    have hlin : HasDerivAt (fun z : ℂ => (-(Real.log (p : ℝ) : ℂ)) * z) (-(Real.log (p : ℝ) : ℂ)) s := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id s).const_mul (-(Real.log (p : ℝ) : ℂ))
    have h1 := hlin.cexp
    have hfun : (fun z : ℂ => (p : ℂ) ^ (-z)) = fun z : ℂ => Complex.exp ((-(Real.log (p : ℝ) : ℂ)) * z) := by
      ext z
      rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hpr.ne_zero),
        ← Complex.ofReal_natCast, ← Complex.ofReal_log (by linarith)]
      congr 1; ring
    rw [hfun]
    exact h1.congr_deriv (by rw [congrFun hfun s])
  have hsub : HasDerivAt (fun z : ℂ => 1 - (p : ℂ) ^ (-z))
      ((Real.log (p : ℝ) : ℂ) * (p : ℂ) ^ (-s)) s :=
    (hcp.const_sub (1 : ℂ)).congr_deriv (by ring)
  have hcomp := (Complex.hasDerivAt_log (Or.inl hre)).comp s hsub
  simpa only [Function.comp_def, ← div_eq_inv_mul] using hcomp

/-- Uniform bounds on `L_ram b s` and `deriv (L_ram b) s` on `{Re s ≥ 1 - 1 / log (2 log X)}`. -/
theorem norm_L_ram_and_deriv_le :
    ∃ C_r : ℝ, 1 ≤ C_r ∧ ∀ X : ℝ, Real.exp (Real.exp 4) ≤ X →
      let η : ℝ := 1 / Real.log (2 * Real.log X)
      ∀ b : ℤ, b ≠ 0 → (Int.natAbs b : ℝ) ≤ X ^ 2 →
        ∀ s : ℂ, 1 - η ≤ s.re →
          ‖L_ram b s‖ ≤ 4 * Real.exp 2 * Real.log (Real.log (2 * Real.log X)) + C_r ∧
          ‖deriv (L_ram b) s‖ ≤ C_r * (Real.log (2 * Real.log X)) ^ 2 := by
  obtain ⟨C_d, hCd, hd⟩ := divisor_reciprocal_sum_le
  refine ⟨max 1 (4 * Real.exp 1 * C_d + 20 * Real.exp 1), le_max_left _ _, fun X hX => ?_⟩
  dsimp only
  intro b hb hbX s hs
  have hlogX_ge : Real.exp 4 ≤ Real.log X := by
    have := Real.log_le_log (Real.exp_pos _) hX
    rwa [Real.log_exp] at this
  let Y : ℝ := 2 * Real.log X
  have hY_ge : Real.exp 4 ≤ Y := by dsimp only [Y]; linarith [Real.exp_pos 4]
  have hY_pos : 0 < Y := (Real.exp_pos 4).trans_le hY_ge
  have hlogY_ge4 : 4 ≤ Real.log Y := by
    have := Real.log_le_log (Real.exp_pos 4) hY_ge
    rwa [Real.log_exp] at this
  have hlogY_pos : 0 < Real.log Y := by linarith
  let η : ℝ := 1 / Real.log Y
  have hη_pos : 0 < η := by dsimp only [η]; positivity
  have hη_le : η ≤ 1 / 4 := by
    dsimp only [η]
    exact div_le_div_of_nonneg_left zero_le_one (by norm_num) hlogY_ge4
  have hs_ge34 : 3 / 4 ≤ s.re := by linarith
  have hY_η : Y ^ η = Real.exp 1 := by
    rw [Real.rpow_def_of_pos hY_pos]
    dsimp only [η]; congr 1; field_simp [hlogY_pos.ne']
  have hN1 : 1 ≤ Int.natAbs b := Int.natAbs_pos.mpr hb
  have hlogN : Real.log (Int.natAbs b : ℝ) ≤ Y := by
    have hXpos : 0 < X := (Real.exp_pos _).trans_le hX
    have h1 := Real.log_le_log (by exact_mod_cast hN1) hbX
    rwa [Real.log_pow, Nat.cast_ofNat] at h1
  let S := (Int.natAbs b).primeFactors
  have hsum_rec := hd X hX b hb hbX
  -- Split `S` into `p ≤ Y` and `p > Y`
  let S_le := S.filter (fun p : ℕ => (p : ℝ) ≤ Y)
  let S_gt := S.filter (fun p : ℕ => ¬ ((p : ℝ) ≤ Y))
  have hY_ge1 : 1 ≤ Y := by linarith [Real.add_one_le_exp (4 : ℝ)]
  -- Common bound: `p^{-s.re} ≤ e / p` for `p ≤ Y`, and `p^{-s.re} ≤ e / Y` for `p > Y`
  have hp_le_pow : ∀ p ∈ S_le, (p : ℝ) ^ (-s.re) ≤ Real.exp 1 / (p : ℝ) := by
    intro p hp
    have h1 := Finset.mem_filter.mp hp
    have hpr := Nat.prime_of_mem_primeFactors h1.1
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpr.two_le
    calc (p : ℝ) ^ (-s.re) ≤ (p : ℝ) ^ (-(1 - η)) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      _ = (p : ℝ) ^ η / (p : ℝ) := by
          rw [show -(1 - η) = η + (-1 : ℝ) by ring, Real.rpow_add (by linarith),
            Real.rpow_neg_one, div_eq_mul_inv]
      _ ≤ Y ^ η / (p : ℝ) := div_le_div_of_nonneg_right
          (Real.rpow_le_rpow (by linarith) h1.2 hη_pos.le) (by linarith)
      _ = Real.exp 1 / (p : ℝ) := by rw [hY_η]
  have hp_gt_pow : ∀ p ∈ S_gt, (p : ℝ) ^ (-s.re) ≤ Real.exp 1 / Y := by
    intro p hp
    have h1 := Finset.mem_filter.mp hp
    have hpY : Y < (p : ℝ) := not_le.mp h1.2
    calc (p : ℝ) ^ (-s.re) ≤ Y ^ (-s.re) :=
          Real.rpow_le_rpow_of_nonpos hY_pos hpY.le (by linarith)
      _ ≤ Y ^ (-(1 - η)) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      _ = Y ^ η / Y := by
          rw [show -(1 - η) = η + (-1 : ℝ) by ring, Real.rpow_add hY_pos,
            Real.rpow_neg_one, div_eq_mul_inv]
      _ = Real.exp 1 / Y := by rw [hY_η]
  -- Also for any prime `p`, `‖log(1 - p^{-s})‖ ≤ 4 * p^{-s.re}` on `Re s ≥ 3/4`
  have hlog_pt : ∀ p ∈ S, ‖Complex.log (1 - (p : ℂ) ^ (-s))‖ ≤ 4 * (p : ℝ) ^ (-s.re) := by
    intro p hp
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpr.two_le
    have hnorm : ‖(p : ℂ) ^ (-s)‖ = (p : ℝ) ^ (-s.re) := by
      rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos (by linarith), neg_re]
    have hle35 : (p : ℝ) ^ (-s.re) ≤ 3 / 5 := by
      have h1 : (p : ℝ) ^ (-s.re) ≤ (2 : ℝ) ^ (-(3 / 4 : ℝ)) :=
        (Real.rpow_le_rpow_of_nonpos (by norm_num) hp2 (by linarith)).trans
          (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
      have h2 : (2 : ℝ) ^ (-(3 / 4 : ℝ)) ≤ 3 / 5 := by
        have h4 : ((2 : ℝ) ^ (-(3 / 4 : ℝ))) ^ 4 ≤ (3 / 5 : ℝ) ^ 4 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
        have hnn : 0 ≤ (2 : ℝ) ^ (-(3 / 4 : ℝ)) := Real.rpow_nonneg (by norm_num) _
        nlinarith [sq_nonneg ((2 : ℝ) ^ (-(3 / 4 : ℝ)) - 3 / 5), sq_nonneg ((2 : ℝ) ^ (-(3 / 4 : ℝ)))]
      exact h1.trans h2
    have h1 := Complex.norm_log_one_add_le (z := -(p : ℂ) ^ (-s)) (by rw [norm_neg, hnorm]; linarith)
    rw [show (1 : ℂ) + -(p : ℂ) ^ (-s) = 1 - (p : ℂ) ^ (-s) by ring, norm_neg, hnorm] at h1
    have hinv : (1 - (p : ℝ) ^ (-s.re))⁻¹ ≤ 5 / 2 :=
      (inv_le_comm₀ (by linarith) (by norm_num)).mpr (by norm_num; linarith)
    have hnn : 0 ≤ (p : ℝ) ^ (-s.re) := Real.rpow_nonneg (by linarith) _
    have hmul : (p : ℝ) ^ (-s.re) * (1 - (p : ℝ) ^ (-s.re))⁻¹ ≤ (3 / 5) * (5 / 2) :=
      mul_le_mul hle35 hinv (inv_nonneg.mpr (by linarith)) (by norm_num)
    have hsq : ((p : ℝ) ^ (-s.re)) ^ 2 * (1 - (p : ℝ) ^ (-s.re))⁻¹ / 2 ≤ 3 * (p : ℝ) ^ (-s.re) := by
      have : ((p : ℝ) ^ (-s.re)) ^ 2 * (1 - (p : ℝ) ^ (-s.re))⁻¹ =
          (p : ℝ) ^ (-s.re) * ((p : ℝ) ^ (-s.re) * (1 - (p : ℝ) ^ (-s.re))⁻¹) := by ring
      rw [this]
      have := mul_le_mul_of_nonneg_left hmul hnn
      linarith
    linarith
  constructor
  · -- Bound on `‖L_ram b s‖`
    have h1 : ‖L_ram b s‖ ≤ ∑ p ∈ S, 4 * (p : ℝ) ^ (-s.re) :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum hlog_pt)
    rw [← Finset.sum_filter_add_sum_filter_not S (fun p => (p : ℝ) ≤ Y)] at h1
    have hle_part : ∑ p ∈ S_le, 4 * (p : ℝ) ^ (-s.re) ≤
        4 * Real.exp 1 * (Real.exp 1 * Real.log (Real.log Y) + C_d) := by
      calc ∑ p ∈ S_le, 4 * (p : ℝ) ^ (-s.re)
          ≤ ∑ p ∈ S_le, 4 * (Real.exp 1 / (p : ℝ)) :=
            Finset.sum_le_sum fun p hp => by linarith [hp_le_pow p hp]
        _ = 4 * Real.exp 1 * ∑ p ∈ S_le, (1 : ℝ) / (p : ℝ) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => by ring
        _ ≤ 4 * Real.exp 1 * ∑ p ∈ S, (1 : ℝ) / (p : ℝ) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.filter_subset _ _) fun _ _ _ => by positivity) (by positivity)
        _ ≤ 4 * Real.exp 1 * (Real.exp 1 * Real.log (Real.log Y) + C_d) :=
            mul_le_mul_of_nonneg_left hsum_rec (by positivity)
    have hgt_part : ∑ p ∈ S_gt, 4 * (p : ℝ) ^ (-s.re) ≤ 4 * Real.exp 1 := by
      have hcard : (S_gt.card : ℝ) * Real.log Y ≤ Y := by
        calc (S_gt.card : ℝ) * Real.log Y
            = ∑ _p ∈ S_gt, Real.log Y := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ p ∈ S_gt, Real.log (p : ℝ) := Finset.sum_le_sum fun p hp =>
              Real.log_le_log hY_pos (not_le.mp (Finset.mem_filter.mp hp).2).le
          _ ≤ ∑ p ∈ S, Real.log (p : ℝ) := Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.filter_subset _ _) fun p hp _ =>
                Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le)
          _ ≤ Real.log (Int.natAbs b : ℝ) := sum_log_primeFactors_le hN1
          _ ≤ Y := hlogN
      calc ∑ p ∈ S_gt, 4 * (p : ℝ) ^ (-s.re)
          ≤ ∑ _p ∈ S_gt, 4 * (Real.exp 1 / Y) :=
            Finset.sum_le_sum fun p hp => by linarith [hp_gt_pow p hp]
        _ = (S_gt.card : ℝ) * (4 * Real.exp 1 / Y) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ (Y / Real.log Y) * (4 * Real.exp 1 / Y) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact (le_div_iff₀ hlogY_pos).mpr hcard
        _ = 4 * Real.exp 1 / Real.log Y := by field_simp [hY_pos.ne']
        _ ≤ 4 * Real.exp 1 := by
            rw [div_le_iff₀ hlogY_pos]; nlinarith [Real.exp_pos 1]
    have hexp2 : Real.exp 1 * Real.exp 1 = Real.exp 2 := by rw [← Real.exp_add]; norm_num
    have hcomb : 4 * Real.exp 1 * (Real.exp 1 * Real.log (Real.log Y) + C_d) + 4 * Real.exp 1 =
        4 * Real.exp 2 * Real.log (Real.log Y) + (4 * Real.exp 1 * C_d + 4 * Real.exp 1) := by
      rw [← hexp2]; ring
    linarith [le_max_right 1 (4 * Real.exp 1 * C_d + 20 * Real.exp 1), Real.exp_pos 1]
  · -- Bound on `‖deriv (L_ram b) s‖`
    rw [(hasDerivAt_L_ram b (by linarith)).deriv]
    have hpt_d : ∀ p ∈ S,
        ‖((Real.log (p : ℝ) : ℂ) * (p : ℂ) ^ (-s)) / (1 - (p : ℂ) ^ (-s))‖ ≤
          3 * Real.log (p : ℝ) * (p : ℝ) ^ (-s.re) := by
      intro p hp
      have hpr := Nat.prime_of_mem_primeFactors hp
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpr.two_le
      have hnorm : ‖(p : ℂ) ^ (-s)‖ = (p : ℝ) ^ (-s.re) := by
        rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos (by linarith), neg_re]
      have hle35 : (p : ℝ) ^ (-s.re) ≤ 3 / 5 := by
        have h1 : (p : ℝ) ^ (-s.re) ≤ (2 : ℝ) ^ (-(3 / 4 : ℝ)) :=
          (Real.rpow_le_rpow_of_nonpos (by norm_num) hp2 (by linarith)).trans
            (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
        have h2 : (2 : ℝ) ^ (-(3 / 4 : ℝ)) ≤ 3 / 5 := by
          have h4 : ((2 : ℝ) ^ (-(3 / 4 : ℝ))) ^ 4 ≤ (3 / 5 : ℝ) ^ 4 := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
          have hnn : 0 ≤ (2 : ℝ) ^ (-(3 / 4 : ℝ)) := Real.rpow_nonneg (by norm_num) _
          nlinarith [sq_nonneg ((2 : ℝ) ^ (-(3 / 4 : ℝ)) - 3 / 5), sq_nonneg ((2 : ℝ) ^ (-(3 / 4 : ℝ)))]
        exact h1.trans h2
      have hden : 2 / 5 ≤ ‖(1 : ℂ) - (p : ℂ) ^ (-s)‖ := by
        have := norm_sub_norm_le (1 : ℂ) ((p : ℂ) ^ (-s))
        rw [norm_one, hnorm] at this; linarith
      rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.log_nonneg (by linarith)), hnorm]
      calc Real.log (p : ℝ) * (p : ℝ) ^ (-s.re) / ‖(1 : ℂ) - (p : ℂ) ^ (-s)‖
          ≤ Real.log (p : ℝ) * (p : ℝ) ^ (-s.re) / (2 / 5) :=
            div_le_div_of_nonneg_left (mul_nonneg (Real.log_nonneg (by linarith)) (Real.rpow_nonneg (by linarith) _))
              (by norm_num) hden
        _ ≤ 3 * Real.log (p : ℝ) * (p : ℝ) ^ (-s.re) := by
            have : 0 ≤ Real.log (p : ℝ) * (p : ℝ) ^ (-s.re) :=
              mul_nonneg (Real.log_nonneg (by linarith)) (Real.rpow_nonneg (by linarith) _)
            linarith
    have h1 := (norm_sum_le _ _).trans (Finset.sum_le_sum hpt_d)
    have hsplit_d : ∑ i ∈ S, 3 * Real.log (i : ℝ) * (i : ℝ) ^ (-s.re) =
        (∑ p ∈ S_le, 3 * Real.log (p : ℝ) * (p : ℝ) ^ (-s.re)) +
        ∑ p ∈ S_gt, 3 * Real.log (p : ℝ) * (p : ℝ) ^ (-s.re) :=
      (Finset.sum_filter_add_sum_filter_not S (fun p : ℕ => (p : ℝ) ≤ Y) _).symm
    rw [hsplit_d] at h1
    have hle_d : ∑ p ∈ S_le, 3 * Real.log (p : ℝ) * (p : ℝ) ^ (-s.re) ≤
        3 * Real.exp 1 * Real.log Y * (Real.exp 1 * Real.log (Real.log Y) + C_d) := by
      calc ∑ p ∈ S_le, 3 * Real.log (p : ℝ) * (p : ℝ) ^ (-s.re)
          ≤ ∑ p ∈ S_le, 3 * Real.log Y * (Real.exp 1 / (p : ℝ)) := by
            refine Finset.sum_le_sum fun p hp => ?_
            have hmem := Finset.mem_filter.mp hp
            have hpr := Nat.prime_of_mem_primeFactors hmem.1
            have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpr.pos
            have hlp : Real.log (p : ℝ) ≤ Real.log Y := Real.log_le_log hp_pos hmem.2
            have hpow := hp_le_pow p hp
            have h2 := mul_le_mul hlp hpow (Real.rpow_nonneg hp_pos.le _) hlogY_pos.le
            linarith
        _ = 3 * Real.exp 1 * Real.log Y * ∑ p ∈ S_le, (1 : ℝ) / (p : ℝ) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => by ring
        _ ≤ 3 * Real.exp 1 * Real.log Y * (Real.exp 1 * Real.log (Real.log Y) + C_d) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              fun _ _ _ => by positivity).trans hsum_rec
    have hgt_d : ∑ p ∈ S_gt, 3 * Real.log (p : ℝ) * (p : ℝ) ^ (-s.re) ≤ 3 * Real.exp 1 := by
      calc ∑ p ∈ S_gt, 3 * Real.log (p : ℝ) * (p : ℝ) ^ (-s.re)
          ≤ ∑ p ∈ S_gt, 3 * Real.log (p : ℝ) * (Real.exp 1 / Y) := by
            refine Finset.sum_le_sum fun p hp => ?_
            have hpr := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
            have hlp : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hpr.one_le)
            have := mul_le_mul_of_nonneg_left (hp_gt_pow p hp) hlp
            linarith
        _ = (3 * Real.exp 1 / Y) * ∑ p ∈ S_gt, Real.log (p : ℝ) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => by ring
        _ ≤ (3 * Real.exp 1 / Y) * ∑ p ∈ S, Real.log (p : ℝ) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.filter_subset _ _) fun p hp _ =>
                Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le)) (by positivity)
        _ ≤ (3 * Real.exp 1 / Y) * Y :=
            mul_le_mul_of_nonneg_left ((sum_log_primeFactors_le hN1).trans hlogN) (by positivity)
        _ = 3 * Real.exp 1 := by field_simp [hY_pos.ne']
    have hloglog_le : Real.log (Real.log Y) ≤ Real.log Y :=
      (Real.log_le_sub_one_of_pos hlogY_pos).trans (by linarith)
    have h1_le_sq : (1 : ℝ) ≤ (Real.log Y) ^ 2 := by nlinarith
    have hlog_le_sq : Real.log Y ≤ (Real.log Y) ^ 2 := by nlinarith
    have hexp_lt3 : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
    have hcomb : 3 * Real.exp 1 * Real.log Y * (Real.exp 1 * Real.log (Real.log Y) + C_d) + 3 * Real.exp 1 ≤
        (4 * Real.exp 1 * C_d + 20 * Real.exp 1) * (Real.log Y) ^ 2 := by
      have hterm1 : 3 * Real.exp 1 * Real.log Y * (Real.exp 1 * Real.log (Real.log Y)) ≤
          9 * Real.exp 1 * (Real.log Y) ^ 2 := by
        have : Real.exp 1 * Real.log (Real.log Y) ≤ 3 * Real.log Y := by
          have := mul_le_mul hexp_lt3 hloglog_le (Real.log_nonneg (by linarith)) (by norm_num)
          linarith
        have hmul := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ 3 * Real.exp 1 * Real.log Y)
        linarith
      have hterm2 : 3 * Real.exp 1 * Real.log Y * C_d ≤ 4 * Real.exp 1 * C_d * (Real.log Y) ^ 2 := by
        have := mul_le_mul_of_nonneg_left hlog_le_sq (by positivity : 0 ≤ 3 * Real.exp 1 * C_d)
        nlinarith [Real.exp_pos 1, hCd, hlogY_pos]
      have hterm3 : 3 * Real.exp 1 ≤ 11 * Real.exp 1 * (Real.log Y) ^ 2 := by
        nlinarith [Real.exp_pos 1, h1_le_sq]
      linarith
    calc ‖∑ p ∈ S, ((Real.log (p : ℝ) : ℂ) * (p : ℂ) ^ (-s)) / (1 - (p : ℂ) ^ (-s))‖
        ≤ (4 * Real.exp 1 * C_d + 20 * Real.exp 1) * (Real.log Y) ^ 2 := by linarith
      _ ≤ max 1 (4 * Real.exp 1 * C_d + 20 * Real.exp 1) * (Real.log Y) ^ 2 :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)

/-- Combined holomorphy, uniform upper bound on `{Re s ≥ 1 - η}`, and local Lipschitz bound
near `s = 1` for `H_total flat b ξ`, completely uniform in `0 < |b| ≤ X^2`. -/
theorem H_total_bounds (R : ℝ) (hR : 0 < R) (flat : Bool) :
    ∃ (K_H C_H X₀ : ℝ), 1 ≤ K_H ∧ 1 ≤ C_H ∧ Real.exp (Real.exp 4) ≤ X₀ ∧
      ∀ X : ℝ, X₀ ≤ X →
        let η : ℝ := 1 / Real.log (2 * Real.log X)
        η ≤ (1 - σR R flat) / 4 ∧
        ∀ (b : ℤ), b ≠ 0 → (Int.natAbs b : ℝ) ≤ X ^ 2 → allowed R flat b →
          ∀ ξ : ℂ, ‖ξ‖ ≤ rad R flat →
            DifferentiableOn ℂ (H_total flat b ξ) {s : ℂ | σR R flat < s.re} ∧
            (∀ s : ℂ, 1 - η ≤ s.re →
              ‖H_total flat b ξ s‖ ≤ C_H * (Real.log (Real.log X)) ^ K_H) ∧
            (∀ s : ℂ, ‖s - 1‖ ≤ η →
              ‖H_total flat b ξ s - H_total flat b ξ 1‖ ≤
                C_H * (Real.log (Real.log X)) ^ K_H * ‖s - 1‖) := by
  obtain ⟨M_u, hMu, hHunr⟩ := H_unr_holomorphic_and_bounded R hR flat
  obtain ⟨C_r, hCr, hLram⟩ := norm_L_ram_and_deriv_le
  let M : ℝ := rad R flat
  have hM_pos : 0 < M := rad_pos hR flat
  have hσ := σR_bounds hR flat
  let δ₀ : ℝ := (1 - σR R flat) / 4
  have hδ₀_pos : 0 < δ₀ := by dsimp only [δ₀]; linarith
  -- Choose `X₀` so that `X₀ ≥ exp (exp 4)` and `1 / log (2 log X₀) ≤ δ₀` and `log (log X₀) ≥ 4`
  let X₀ : ℝ := max (Real.exp (Real.exp 4)) (Real.exp (Real.exp (4 / δ₀ + 4)))
  let K_H : ℝ := 4 * Real.exp 2 * M + 3
  have hKH : 1 ≤ K_H := by
    dsimp only [K_H]
    have : 0 ≤ 4 * Real.exp 2 * M := by positivity
    linarith
  let preC : ℝ := (max 1 M) * M_u * Real.exp (M * C_r) * (2 ^ (4 * Real.exp 2 * M))
  let C_H : ℝ := max 1 (preC * (1 / δ₀ + 4 * M * C_r + 1))
  refine ⟨K_H, C_H, X₀, hKH, le_max_left _ _, le_max_left _ _, fun X hX => ?_⟩
  dsimp only
  have hX4 : Real.exp (Real.exp 4) ≤ X := (le_max_left _ _).trans hX
  have hXδ : Real.exp (Real.exp (4 / δ₀ + 4)) ≤ X := (le_max_right _ _).trans hX
  have hlogX_ge : Real.exp (4 / δ₀ + 4) ≤ Real.log X := by
    have := Real.log_le_log (Real.exp_pos _) hXδ; rwa [Real.log_exp] at this
  have hloglogX_ge : 4 / δ₀ + 4 ≤ Real.log (Real.log X) := by
    have := Real.log_le_log (Real.exp_pos _) hlogX_ge; rwa [Real.log_exp] at this
  have hllX_ge4 : 4 ≤ Real.log (Real.log X) := by linarith [div_pos (by norm_num : (0 : ℝ) < 4) hδ₀_pos]
  let Y : ℝ := 2 * Real.log X
  let η : ℝ := 1 / Real.log Y
  have hlogY_eq : Real.log Y = Real.log 2 + Real.log (Real.log X) := by
    dsimp only [Y]; rw [Real.log_mul (by norm_num) (by linarith [Real.exp_pos (4 / δ₀ + 4)])]
  have hlogY_le2 : Real.log Y ≤ 2 * Real.log (Real.log X) := by
    rw [hlogY_eq]; linarith [Real.log_two_lt_d9]
  have hlogY_ge : 4 / δ₀ + 4 ≤ Real.log Y := by
    rw [hlogY_eq]; linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
  have hlogY_pos : 0 < Real.log Y := by linarith [div_pos (by norm_num : (0 : ℝ) < 4) hδ₀_pos]
  have hη_le : η ≤ δ₀ := by
    dsimp only [η]
    rw [div_le_iff₀ hlogY_pos]
    have h1 : 1 ≤ δ₀ * (4 / δ₀) := by field_simp [hδ₀_pos.ne']; norm_num
    nlinarith
  refine ⟨hη_le, fun b hb hbX hall ξ hξ => ?_⟩
  obtain ⟨hUnr_diff, hUnr_bd⟩ := hHunr b ξ hall hξ
  have hRam_diff : DifferentiableOn ℂ (H_ram b ξ) {s : ℂ | σR R flat < s.re} := by
    unfold H_ram
    exact ((differentiableOn_L_ram b).mono (fun s hs => by
      change 0 < s.re; change σR R flat < s.re at hs; linarith [hσ.1])).const_mul ξ |>.cexp
  have hTot_diff : DifferentiableOn ℂ (H_total flat b ξ) {s : ℂ | σR R flat < s.re} := by
    unfold H_total H_core
    exact (hUnr_diff.mul hRam_diff).const_mul _
  -- Helper: bound on `‖ξ^varpi‖ ≤ max 1 M`
  have hξ_pow : ‖ξ ^ (if Even b then 0 else 1)‖ ≤ max 1 M := by
    split_ifs
    · rw [pow_zero, norm_one]; exact le_max_left _ _
    · rw [pow_one]; exact hξ.trans (le_max_right _ _)
  -- Helper: bound on `‖H_ram b ξ s‖` for `1 - η ≤ s.re`
  have hRam_bd : ∀ s : ℂ, 1 - η ≤ s.re →
      ‖H_ram b ξ s‖ ≤ Real.exp (M * C_r) * (2 ^ (4 * Real.exp 2 * M)) *
        (Real.log (Real.log X)) ^ (4 * Real.exp 2 * M) := by
    intro s hs
    have hL := (hLram X hX4 b hb hbX s hs).1
    unfold H_ram
    rw [Complex.norm_exp]
    have hre : (ξ * L_ram b s).re ≤ M * (4 * Real.exp 2 * Real.log (Real.log Y) + C_r) := by
      calc (ξ * L_ram b s).re ≤ ‖ξ * L_ram b s‖ := Complex.re_le_norm _
        _ = ‖ξ‖ * ‖L_ram b s‖ := norm_mul _ _
        _ ≤ M * (4 * Real.exp 2 * Real.log (Real.log Y) + C_r) :=
            mul_le_mul hξ hL (norm_nonneg _) hM_pos.le
    calc Real.exp (ξ * L_ram b s).re
        ≤ Real.exp (M * (4 * Real.exp 2 * Real.log (Real.log Y) + C_r)) := Real.exp_le_exp.mpr hre
      _ = Real.exp (M * C_r) * Real.exp ((4 * Real.exp 2 * M) * Real.log (Real.log Y)) := by
          rw [← Real.exp_add]; congr 1; ring
      _ = Real.exp (M * C_r) * (Real.log Y) ^ (4 * Real.exp 2 * M) := by
          congr 1; rw [mul_comm, ← Real.rpow_def_of_pos (by linarith)]
      _ ≤ Real.exp (M * C_r) * (2 * Real.log (Real.log X)) ^ (4 * Real.exp 2 * M) := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
          exact Real.rpow_le_rpow (by linarith) hlogY_le2 (by positivity)
      _ = Real.exp (M * C_r) * (2 ^ (4 * Real.exp 2 * M)) *
            (Real.log (Real.log X)) ^ (4 * Real.exp 2 * M) := by
          rw [Real.mul_rpow (by norm_num) (by linarith)]; ring
  -- Pointwise bound on `‖H_total flat b ξ s‖` for `1 - η ≤ s.re`
  have hTot_bd : ∀ s : ℂ, 1 - η ≤ s.re →
      ‖H_total flat b ξ s‖ ≤ C_H * (Real.log (Real.log X)) ^ K_H := by
    intro s hs
    have hs_σ : σR R flat ≤ s.re := by dsimp only [δ₀] at hη_le; linarith
    unfold H_total H_core
    rw [norm_mul, norm_mul]
    have h1 := hξ_pow
    have h2 := (hUnr_bd s hs_σ).2
    have h3 := hRam_bd s hs
    have hpow_le : (Real.log (Real.log X)) ^ (4 * Real.exp 2 * M) ≤ (Real.log (Real.log X)) ^ K_H :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by dsimp only [K_H]; linarith)
    have hC_le : preC ≤ C_H := by
      refine le_trans ?_ (le_max_right 1 _)
      have hpos : 0 ≤ preC := by dsimp only [preC]; positivity
      have hge1 : 1 ≤ 1 / δ₀ + 4 * M * C_r + 1 := by
        have : 0 ≤ 1 / δ₀ := by positivity
        have : 0 ≤ 4 * M * C_r := by positivity
        linarith
      nlinarith
    calc ‖ξ ^ (if Even b then 0 else 1)‖ * (‖H_unr flat b ξ s‖ * ‖H_ram b ξ s‖)
        ≤ (max 1 M) * (M_u * (Real.exp (M * C_r) * (2 ^ (4 * Real.exp 2 * M)) *
            (Real.log (Real.log X)) ^ (4 * Real.exp 2 * M))) := by
          refine mul_le_mul h1 (mul_le_mul h2 h3 (norm_nonneg _) (by linarith)) (by positivity) (by positivity)
      _ = preC * (Real.log (Real.log X)) ^ (4 * Real.exp 2 * M) := by dsimp only [preC]; ring
      _ ≤ C_H * (Real.log (Real.log X)) ^ K_H :=
          mul_le_mul hC_le hpow_le (Real.rpow_nonneg (by linarith) _) (by linarith [le_max_left 1 (preC * (1 / δ₀ + 4 * M * C_r + 1))])
  -- Derivative bound on `‖deriv (H_total flat b ξ) w‖` for `‖w - 1‖ ≤ η`
  have hDeriv_bd : ∀ w : ℂ, ‖w - 1‖ ≤ η →
      ‖deriv (H_total flat b ξ) w‖ ≤ C_H * (Real.log (Real.log X)) ^ K_H := by
    intro w hw
    have hw_re : 1 - η ≤ w.re := by
      have := Complex.abs_re_le_norm (w - 1)
      rw [sub_re, one_re] at this
      linarith [(abs_le.mp (this.trans hw)).1]
    have hw_σ : σR R flat < w.re := by dsimp only [δ₀] at hη_le; linarith
    -- Cauchy derivative estimate for `H_unr` on sphere of radius `δ₀` around `w`
    have hUnr_d : ‖deriv (H_unr flat b ξ) w‖ ≤ M_u / δ₀ := by
      have hsub : Metric.closedBall w δ₀ ⊆ {z : ℂ | σR R flat < z.re} := by
        intro z hz
        have h1 : |z.re - w.re| ≤ δ₀ := by
          calc |z.re - w.re| = |(z - w).re| := by simp
            _ ≤ ‖z - w‖ := Complex.abs_re_le_norm _
            _ ≤ δ₀ := mem_closedBall_iff_norm.mp hz
        dsimp only [δ₀] at h1 hη_le ⊢
        change σR R flat < z.re
        linarith [(abs_le.mp h1).1]
      have hdiff_cl : DiffContOnCl ℂ (H_unr flat b ξ) (Metric.ball w δ₀) :=
        ⟨hUnr_diff.mono (Metric.ball_subset_closedBall.trans hsub),
          (hUnr_diff.mono hsub).continuousOn.mono Metric.closure_ball_subset_closedBall⟩
      exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hδ₀_pos hdiff_cl fun z hz =>
        (hUnr_bd z (by have := hsub (Metric.sphere_subset_closedBall hz); exact (Set.mem_ofPred.mp this).le)).2
    have hUnr_at : DifferentiableAt ℂ (H_unr flat b ξ) w :=
      (hUnr_diff w hw_σ).differentiableAt ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hw_σ)
    have hL_at : DifferentiableAt ℂ (L_ram b) w :=
      (hasDerivAt_L_ram b (by linarith [hσ.1])).differentiableAt
    have hRam_at : HasDerivAt (H_ram b ξ) (H_ram b ξ w * (ξ * deriv (L_ram b) w)) w := by
      unfold H_ram
      exact (hL_at.hasDerivAt.const_mul ξ).cexp
    have hTot_at : HasDerivAt (H_total flat b ξ)
        (ξ ^ (if Even b then 0 else 1) *
          (deriv (H_unr flat b ξ) w * H_ram b ξ w +
            H_unr flat b ξ w * (H_ram b ξ w * (ξ * deriv (L_ram b) w)))) w := by
      unfold H_total H_core
      exact (hUnr_at.hasDerivAt.mul hRam_at).const_mul _
    rw [hTot_at.deriv, norm_mul]
    have hLd := (hLram X hX4 b hb hbX w hw_re).2
    have hLd2 : ‖deriv (L_ram b) w‖ ≤ 4 * C_r * (Real.log (Real.log X)) ^ 2 := by
      have hsq : (Real.log Y) ^ 2 ≤ (2 * Real.log (Real.log X)) ^ 2 :=
        pow_le_pow_left₀ (by linarith) hlogY_le2 2
      calc ‖deriv (L_ram b) w‖ ≤ C_r * (Real.log Y) ^ 2 := hLd
        _ ≤ C_r * (2 * Real.log (Real.log X)) ^ 2 := mul_le_mul_of_nonneg_left hsq (by linarith)
        _ = 4 * C_r * (Real.log (Real.log X)) ^ 2 := by ring
    have hU := (hUnr_bd w hw_σ.le).2
    have hR_bd := hRam_bd w hw_re
    have hll_sq_ge1 : (1 : ℝ) ≤ (Real.log (Real.log X)) ^ 2 := by nlinarith
    have hsum_bd : ‖deriv (H_unr flat b ξ) w * H_ram b ξ w +
        H_unr flat b ξ w * (H_ram b ξ w * (ξ * deriv (L_ram b) w))‖ ≤
        M_u * (1 / δ₀ + 4 * M * C_r) * (Real.log (Real.log X)) ^ 2 *
          (Real.exp (M * C_r) * (2 ^ (4 * Real.exp 2 * M)) *
            (Real.log (Real.log X)) ^ (4 * Real.exp 2 * M)) := by
      calc _ ≤ ‖deriv (H_unr flat b ξ) w‖ * ‖H_ram b ξ w‖ +
              ‖H_unr flat b ξ w‖ * (‖H_ram b ξ w‖ * (‖ξ‖ * ‖deriv (L_ram b) w‖)) := by
            refine (norm_add_le _ _).trans ?_
            rw [norm_mul, norm_mul, norm_mul, norm_mul]
        _ ≤ (M_u / δ₀) * (Real.exp (M * C_r) * (2 ^ (4 * Real.exp 2 * M)) *
              (Real.log (Real.log X)) ^ (4 * Real.exp 2 * M)) +
            M_u * ((Real.exp (M * C_r) * (2 ^ (4 * Real.exp 2 * M)) *
              (Real.log (Real.log X)) ^ (4 * Real.exp 2 * M)) *
              (M * (4 * C_r * (Real.log (Real.log X)) ^ 2))) := by
            have h1 := mul_le_mul hUnr_d hR_bd (norm_nonneg _) (by positivity)
            have h2 := mul_le_mul hξ hLd2 (norm_nonneg _) hM_pos.le
            have h3 := mul_le_mul hR_bd h2 (by positivity) (by positivity)
            have h4 := mul_le_mul hU h3 (by positivity) (by linarith)
            linarith
        _ = (M_u / δ₀ + M_u * (4 * M * C_r) * (Real.log (Real.log X)) ^ 2) *
              (Real.exp (M * C_r) * (2 ^ (4 * Real.exp 2 * M)) *
                (Real.log (Real.log X)) ^ (4 * Real.exp 2 * M)) := by ring
        _ ≤ (M_u / δ₀ * (Real.log (Real.log X)) ^ 2 + M_u * (4 * M * C_r) * (Real.log (Real.log X)) ^ 2) *
              (Real.exp (M * C_r) * (2 ^ (4 * Real.exp 2 * M)) *
                (Real.log (Real.log X)) ^ (4 * Real.exp 2 * M)) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            have : M_u / δ₀ ≤ M_u / δ₀ * (Real.log (Real.log X)) ^ 2 := by
              nlinarith [div_nonneg (show 0 ≤ M_u by linarith) hδ₀_pos.le]
            linarith
        _ = _ := by ring
    have hpow_comb : (Real.log (Real.log X)) ^ 2 * (Real.log (Real.log X)) ^ (4 * Real.exp 2 * M) ≤
        (Real.log (Real.log X)) ^ K_H := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_add (by linarith)]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by dsimp only [K_H]; norm_num; linarith)
    calc ‖ξ ^ (if Even b then 0 else 1)‖ *
          ‖deriv (H_unr flat b ξ) w * H_ram b ξ w +
            H_unr flat b ξ w * (H_ram b ξ w * (ξ * deriv (L_ram b) w))‖
        ≤ (max 1 M) * (M_u * (1 / δ₀ + 4 * M * C_r) * (Real.log (Real.log X)) ^ 2 *
            (Real.exp (M * C_r) * (2 ^ (4 * Real.exp 2 * M)) *
              (Real.log (Real.log X)) ^ (4 * Real.exp 2 * M))) :=
          mul_le_mul hξ_pow hsum_bd (norm_nonneg _) (by positivity)
      _ = preC * (1 / δ₀ + 4 * M * C_r) *
            ((Real.log (Real.log X)) ^ 2 * (Real.log (Real.log X)) ^ (4 * Real.exp 2 * M)) := by
          dsimp only [preC]; ring
      _ ≤ C_H * (Real.log (Real.log X)) ^ K_H := by
          refine mul_le_mul ?_ hpow_comb (by positivity) (by linarith [le_max_left 1 (preC * (1 / δ₀ + 4 * M * C_r + 1))])
          refine le_trans ?_ (le_max_right 1 _)
          have hpre_nn : 0 ≤ preC := by dsimp only [preC]; positivity
          linarith
  -- Lipschitz bound near `s = 1` via straight-line FTC
  refine ⟨hTot_diff, hTot_bd, fun s hs => ?_⟩
  have hseg : ∀ t ∈ Set.uIcc (0 : ℝ) 1, ‖(1 + (t : ℂ) * (s - 1)) - 1‖ ≤ η := by
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    rw [show (1 : ℂ) + (t : ℂ) * (s - 1) - 1 = (t : ℂ) * (s - 1) by ring,
      norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
    nlinarith [ht.2, norm_nonneg (s - 1)]
  have hftc : H_total flat b ξ s - H_total flat b ξ 1 =
      ∫ t in (0 : ℝ)..1, (s - 1) * deriv (H_total flat b ξ) (1 + (t : ℂ) * (s - 1)) := by
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun u : ℝ => H_total flat b ξ (1 + (u : ℂ) * (s - 1)))
          ((s - 1) * deriv (H_total flat b ξ) (1 + (t : ℂ) * (s - 1))) t := by
      intro t ht
      have hw := hseg t ht
      have hw_re : σR R flat < (1 + (t : ℂ) * (s - 1)).re := by
        have h1 := Complex.abs_re_le_norm ((1 + (t : ℂ) * (s - 1)) - 1)
        rw [sub_re, one_re] at h1
        dsimp only [δ₀] at hη_le; linarith [(abs_le.mp (h1.trans hw)).1]
      have hf : HasDerivAt (H_total flat b ξ) (deriv (H_total flat b ξ) (1 + (t : ℂ) * (s - 1)))
          (1 + (t : ℂ) * (s - 1)) :=
        ((hTot_diff _ hw_re).differentiableAt
          ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hw_re)).hasDerivAt
      have hof : HasDerivAt (fun u : ℝ => (u : ℂ)) (1 : ℂ) t := Complex.ofRealCLM.hasDerivAt
      have hlin : HasDerivAt (fun u : ℝ => 1 + (u : ℂ) * (s - 1)) (s - 1) t := by
        simpa only [one_mul] using (hof.mul_const (s - 1)).const_add (1 : ℂ)
      have hcomp := hasDerivAt_comp_real (f := H_total flat b ξ)
        (h := fun u : ℝ => 1 + (u : ℂ) * (s - 1)) hf hlin
      exact hcomp.congr_deriv (mul_comm _ _)
    have hcont : ContinuousOn (fun t : ℝ => (s - 1) * deriv (H_total flat b ξ) (1 + (t : ℂ) * (s - 1)))
        (Set.uIcc 0 1) := by
      refine continuousOn_const.mul ?_
      have hd_cont : ContinuousOn (deriv (H_total flat b ξ)) {z : ℂ | σR R flat < z.re} := by
        intro z hz
        exact (hTot_diff.analyticAt ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hz)).deriv.continuousAt.continuousWithinAt
      refine hd_cont.comp (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn ?_
      intro t ht
      have hw := hseg t ht
      have h1 := Complex.abs_re_le_norm ((1 + (t : ℂ) * (s - 1)) - 1)
      rw [sub_re, one_re] at h1
      dsimp only [δ₀] at hη_le
      change σR R flat < (1 + (t : ℂ) * (s - 1)).re
      linarith [(abs_le.mp (h1.trans hw)).1]
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
    simpa using h.symm
  rw [hftc]
  have h1 := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun t : ℝ => (s - 1) * deriv (H_total flat b ξ) (1 + (t : ℂ) * (s - 1)))
    (C := C_H * (Real.log (Real.log X)) ^ K_H * ‖s - 1‖) fun t ht => by
      rw [norm_mul]
      have hd := hDeriv_bd (1 + (t : ℂ) * (s - 1)) (hseg t (Set.uIoc_subset_uIcc ht))
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right hd (norm_nonneg _)
  simpa using h1

/-- Convergence of the truncated Euler product `Gpart flat b ξ y → H_core flat b ξ 1`. -/
theorem tendsto_Gpart_H_core_one {R : ℝ} (hR : 0 < R) (flat : Bool) {b : ℤ} (hb : b ≠ 0)
    (hall : allowed R flat b) {ξ : ℂ} (hξ : ‖ξ‖ ≤ rad R flat) :
    Filter.Tendsto (fun y : ℕ => Gpart flat b ξ y) Filter.atTop (nhds (H_core flat b ξ 1)) := by
  obtain ⟨_, _, hHunr⟩ := H_unr_holomorphic_and_bounded R hR flat
  have hmult : Multipliable (fun p : ℕ => hFacUnr flat b ξ 1 p) :=
    ((hHunr b ξ hall hξ).2 1 (by simp; linarith [(σR_bounds hR flat).2])).1
  have hprod : HasProd (fun p : ℕ => hFacUnr flat b ξ 1 p) (H_unr flat b ξ 1) := hmult.hasProd
  have htend_unr : Filter.Tendsto (fun y : ℕ => ∏ p ∈ Finset.range y, hFacUnr flat b ξ 1 p)
      Filter.atTop (nhds (H_unr flat b ξ 1)) := by
    have hrange : Filter.Tendsto Finset.range Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_atTop.mpr fun s =>
        ⟨s.sup id + 1, fun n hn x hx => Finset.mem_range.mpr (by
          have hle := Finset.le_sup (f := id) hx
          dsimp only [id_eq] at hle
          omega)⟩
    exact hprod.comp hrange
  have htend : Filter.Tendsto
      (fun y : ℕ => (∏ p ∈ Finset.range y, hFacUnr flat b ξ 1 p) * H_ram b ξ 1)
      Filter.atTop (nhds (H_core flat b ξ 1)) :=
    htend_unr.mul tendsto_const_nhds
  -- For `y > Int.natAbs b`, `Gpart flat b ξ y` equals `(∏ p ∈ range y, hFacUnr ... 1 p) * H_ram b ξ 1`!
  refine htend.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (Int.natAbs b)] with y hy
  -- Expand `H_ram b ξ 1` as finite product over `b.natAbs.primeFactors`
  have hRam_prod : H_ram b ξ 1 =
      ∏ p ∈ (Int.natAbs b).primeFactors, Complex.exp (ξ * (Real.log (1 - 1 / (p : ℝ)) : ℂ)) := by
    unfold H_ram L_ram
    rw [Finset.mul_sum, Complex.exp_sum]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpr.two_le
    congr 2
    rw [Complex.cpow_neg_one, ← one_div,
      show (1 : ℂ) - 1 / (p : ℂ) = (((1 : ℝ) - 1 / (p : ℝ) : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_log (by rw [sub_nonneg, div_le_one (by linarith)]; linarith)]
  -- Every `p ∈ b.natAbs.primeFactors` lies in `(range y).filter Nat.Prime`
  have hsub_ram : (Int.natAbs b).primeFactors =
      ((Finset.range y).filter Nat.Prime).filter (fun p : ℕ => (p : ℤ) ∣ b) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_range, Nat.mem_primeFactors, Int.natCast_dvd]
    constructor
    · rintro ⟨hpr, hdvd, _⟩
      have hle : p ≤ Int.natAbs b := Nat.le_of_dvd (Int.natAbs_pos.mpr hb) hdvd
      exact ⟨⟨by omega, hpr⟩, hdvd⟩
    · rintro ⟨⟨_, hpr⟩, hdvd⟩
      exact ⟨hpr, hdvd, Int.natAbs_ne_zero.mpr hb⟩
  -- For `p ∈ range y`, `hFacUnr ... 1 p` is `1` unless `p ∈ ((range y).filter Prime).filter (¬ p ∣ b)`
  have hUnr_prod : ∏ p ∈ Finset.range y, hFacUnr flat b ξ 1 p =
      ∏ p ∈ ((Finset.range y).filter Nat.Prime).filter (fun p : ℕ => ¬ ((p : ℤ) ∣ b)),
        Complex.exp (ξ * (Real.log (1 - 1 / (p : ℝ)) : ℂ)) * phiAtOne flat b ξ p := by
    rw [← Finset.prod_filter_mul_prod_filter_not (Finset.range y) (fun p : ℕ => Nat.Prime p ∧ ¬ ((p : ℤ) ∣ b))]
    have h1 : ∏ p ∈ (Finset.range y).filter (fun p : ℕ => ¬ (Nat.Prime p ∧ ¬ ((p : ℤ) ∣ b))),
        hFacUnr flat b ξ 1 p = 1 :=
      Finset.prod_eq_one fun p hp => by
        unfold hFacUnr; exact ite_eq_right (Finset.mem_filter.mp hp).2
    rw [h1, mul_one]
    have hset : (Finset.range y).filter (fun p : ℕ => Nat.Prime p ∧ ¬ ((p : ℤ) ∣ b)) =
        ((Finset.range y).filter Nat.Prime).filter (fun p : ℕ => ¬ ((p : ℤ) ∣ b)) := by
      ext p; simp [and_assoc]
    rw [hset]
    refine Finset.prod_congr rfl fun p hp => ?_
    have h1 := Finset.mem_filter.mp hp
    have hpr := (Finset.mem_filter.mp h1.1).2
    have hnd : ¬ ((p : ℤ) ∣ b) := h1.2
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpr.two_le
    unfold hFacUnr phiAtOne
    rw [ite_eq_left ⟨hpr, hnd⟩]
    have hlog_eq : Complex.log (1 - (p : ℂ) ^ (-(1 : ℂ))) = (Real.log (1 - 1 / (p : ℝ)) : ℂ) := by
      rw [Complex.cpow_neg_one, ← one_div,
        show (1 : ℂ) - 1 / (p : ℂ) = (((1 : ℝ) - 1 / (p : ℝ) : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_log (by rw [sub_nonneg, div_le_one (by linarith)]; linarith)]
    rw [hlog_eq]
    congr 1
    by_cases hp2_eq : p = 2
    · subst hp2_eq
      have hneven : ¬ Even b := by
        intro hev; exact hnd (by rwa [even_iff_two_dvd] at hev)
      simp only [lt_self_iff_false, false_and, ↓reduceIte, hneven, Complex.cpow_neg_one]
      cases flat
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have h2m : (2 : ℂ) - ξ ≠ 0 := by
          intro h0
          have hξ2 : ‖ξ‖ = 2 := by rw [show ξ = 2 from (sub_eq_zero.mp h0).symm]; norm_num
          have hpR_le2 : pR R ≤ 2 := pR_le_of_not_dvd hall hpr hnd
          have hlt : rad R false < (2 : ℝ) := rad_false_lt_pR.trans_le (by exact_mod_cast hpR_le2)
          linarith
        have h1m : (1 : ℂ) - ξ * (2 : ℂ)⁻¹ ≠ 0 := by
          intro h0; apply h2m
          have := congrArg (· * (2 : ℂ)) h0
          ring_nf at this; linear_combination this
        field_simp [h2m, h1m]
      · simp only [↓reduceIte, one_div]
    · have hp_gt2 : 2 < p := by have := hpr.two_le; omega
      simp only [hp2_eq, ↓reduceIte, hp_gt2, hnd, not_false_eq_true, and_self, Complex.cpow_neg_one]
      have hp_ne0 : (p : ℂ) ≠ 0 := by exact_mod_cast hpr.ne_zero
      have hpm2_ne : (p : ℂ) - 2 ≠ 0 := by
        intro h0
        have hre := congrArg Complex.re h0
        simp at hre
        have : (2 : ℝ) < (p : ℝ) := by exact_mod_cast hp_gt2
        linarith
      cases flat
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hpmξ : (p : ℂ) - ξ ≠ 0 := by
          intro h0
          have hξp : ‖ξ‖ = (p : ℝ) := by
            rw [show ξ = (p : ℂ) from (sub_eq_zero.mp h0).symm, Complex.norm_natCast]
          have hlt : rad R false < (p : ℝ) :=
            rad_false_lt_pR.trans_le (by exact_mod_cast pR_le_of_not_dvd hall hpr hnd)
          linarith
        have h1m : (1 : ℂ) - ξ * (p : ℂ)⁻¹ ≠ 0 := by
          intro h0; apply hpmξ
          have := congrArg (· * (p : ℂ)) h0
          field_simp [hp_ne0] at this; linear_combination this
        field_simp [hp_ne0, hpm2_ne, hpmξ, h1m]
      · simp only [↓reduceIte]
        field_simp [hp_ne0, hpm2_ne]
  -- Combine unramified and ramified products over `(range y).filter Nat.Prime`
  rw [hUnr_prod, hRam_prod, hsub_ram]
  unfold Gpart
  rw [← Finset.prod_filter_mul_prod_filter_not ((Finset.range y).filter Nat.Prime) (fun p : ℕ => ¬ ((p : ℤ) ∣ b))]
  congr 1
  have hnotnot : ((Finset.range y).filter Nat.Prime).filter (fun p : ℕ => ¬ ¬ ((p : ℤ) ∣ b)) =
      ((Finset.range y).filter Nat.Prime).filter (fun p : ℕ => (p : ℤ) ∣ b) := by
    ext p; simp
  rw [hnotnot]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hdvd : (p : ℤ) ∣ b := (Finset.mem_filter.mp hp).2
  unfold phiAtOne
  by_cases hp2 : p = 2
  · subst hp2
    have hev : Even b := even_iff_two_dvd.mpr hdvd
    simp [hev]
  · simp [hdvd, hp2]

end
end KcOmegaSD
