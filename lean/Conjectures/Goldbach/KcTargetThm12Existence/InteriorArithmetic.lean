import Mathlib

-- From SievePrimeMass.
section

namespace KcSieveParameters

open Finset

/-- Chebyshev bounds the reciprocal mass in the dyadic block with exponent `j`. -/
private theorem dyadic_prime_mass (T : Finset ℕ) {j : ℕ} (hj : 0 < j)
    (hT : ∀ p ∈ T, p.Prime ∧ Nat.log 2 p = j) :
    (∑ p ∈ T, 1 / (p : ℝ)) ≤ 4 / (j : ℝ) := by
  let X : ℝ := (2 : ℝ) ^ j
  have hX0 : 0 < X := by dsimp [X]; positivity
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogX : Real.log X = (j : ℝ) * Real.log 2 := Real.log_pow ..
  have hlogX0 : 0 < Real.log X := by rw [hlogX]; positivity
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
    norm_num
  have hpLo (p : ℕ) (hp : p ∈ T) : X ≤ (p : ℝ) := by
    have hh := Nat.pow_log_le_self 2 (hT p hp).1.ne_zero
    rw [(hT p hp).2] at hh
    dsimp [X]
    exact_mod_cast hh
  have hpHi (p : ℕ) (hp : p ∈ T) : (p : ℝ) ≤ 2 * X := by
    have hh := Nat.lt_pow_succ_log_self (by decide : 1 < 2) p
    rw [(hT p hp).2, Nat.succ_eq_add_one, pow_succ, mul_comm] at hh
    dsimp [X]
    exact_mod_cast hh.le
  have hsum : (∑ p ∈ T, Real.log (p : ℝ)) ≤ Chebyshev.theta (2 * X) := by
    rw [Chebyshev.theta_eq_sum_Icc]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun p hp _ => ?_)
    · intro p hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, Nat.le_floor (hpHi p hp)⟩,
        (hT p hp).1⟩
    · exact Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp).2.one_le)
  calc
    (∑ p ∈ T, 1 / (p : ℝ)) ≤ ∑ p ∈ T, Real.log (p : ℝ) / (X * Real.log X) := by
      refine Finset.sum_le_sum fun p hp => ?_
      have hppos : 0 < (p : ℝ) := Nat.cast_pos.mpr (hT p hp).1.pos
      have hlg := Real.log_le_log hX0 (hpLo p hp)
      apply (div_le_div_iff₀ hppos (mul_pos hX0 hlogX0)).mpr
      rw [one_mul, mul_comm (Real.log (p : ℝ))]
      exact mul_le_mul (hpLo p hp) hlg hlogX0.le hppos.le
    _ = (∑ p ∈ T, Real.log (p : ℝ)) / (X * Real.log X) := Finset.sum_div .. |>.symm
    _ ≤ (Real.log 4 * (2 * X)) / (X * Real.log X) :=
      div_le_div_of_nonneg_right
        (hsum.trans (Chebyshev.theta_le_log4_mul_x (by positivity))) (by positivity)
    _ = _ := by rw [hlogX, hlog4]; field_simp; ring

/-- Unconditional Mertens upper bound for any finite set of primes at most `N`. -/
theorem prime_reciprocal_mass (T : Finset ℕ) {N : ℕ} (hN : 2 ≤ N)
    (hT : ∀ p ∈ T, p.Prime ∧ p ≤ N) :
    (∑ p ∈ T, 1 / (p : ℝ)) ≤ 4 * (1 + Real.log (Real.log (N : ℝ)) - Real.log (Real.log 2)) := by
  let m := Nat.log 2 N
  have hm : 0 < m := Nat.log_pos (by decide) hN
  have hmaps : ∀ p ∈ T, Nat.log 2 p ∈ Finset.Icc 1 m := fun p hp =>
    Finset.mem_Icc.mpr ⟨Nat.log_pos (by decide) (hT p hp).1.two_le, Nat.log_mono_right (hT p hp).2⟩
  have hsum : (∑ p ∈ T, 1 / (p : ℝ)) ≤ 4 * (harmonic m : ℝ) := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    calc
      _ ≤ ∑ j ∈ Finset.Icc 1 m, 4 / (j : ℝ) := by
        refine Finset.sum_le_sum fun j hj => dyadic_prime_mass _ (Finset.mem_Icc.mp hj).1 ?_
        exact fun p hp => ⟨(hT p (Finset.mem_filter.mp hp).1).1, (Finset.mem_filter.mp hp).2⟩
      _ = _ := by rw [harmonic_eq_sum_Icc]; push_cast; rw [Finset.mul_sum]; simp [div_eq_mul_inv]
  have hmR : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlN : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hPow : (2 : ℝ) ^ m ≤ (N : ℝ) :=
    by exact_mod_cast Nat.pow_log_le_self 2 (show N ≠ 0 by omega)
  have hm' := Real.log_le_log (by positivity : 0 < (2 : ℝ) ^ m) hPow
  rw [Real.log_pow] at hm'
  have hmL : (m : ℝ) ≤ Real.log (N : ℝ) / Real.log 2 := (le_div_iff₀ hl2).mpr hm'
  have hlm := Real.log_le_log hmR hmL
  rw [Real.log_div hlN.ne' hl2.ne'] at hlm
  exact hsum.trans (mul_le_mul_of_nonneg_left ((harmonic_le_one_add_log m).trans (by linarith)) (by norm_num))

/-- The same envelope bounds the `1/(p-1)` prime densities in the weighted sieve. -/
theorem prime_shifted_reciprocal_mass (T : Finset ℕ) {N : ℕ} (hN : 2 ≤ N)
    (hT : ∀ p ∈ T, p.Prime ∧ p ≤ N) :
    (∑ p ∈ T, 1 / ((p : ℝ) - 1)) ≤
      8 * (1 + Real.log (Real.log (N : ℝ)) - Real.log (Real.log 2)) := by
  calc
    _ ≤ ∑ p ∈ T, 2 * (1 / (p : ℝ)) := by
      refine Finset.sum_le_sum fun p hp => ?_
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hT p hp).1.two_le
      rw [mul_one_div, div_le_div_iff₀ (by linarith) (by linarith)]
      linarith
    _ = 2 * ∑ p ∈ T, 1 / (p : ℝ) := (Finset.mul_sum ..).symm
    _ ≤ _ := by linarith [prime_reciprocal_mass T hN hT]

end KcSieveParameters

end

-- From SieveDepth.
section

namespace KcSieveParameters

open Filter Asymptotics
open scoped Topology

noncomputable def depth (ζ L : ℝ) : ℝ := L ^ ((1 - ζ) / 2 : ℝ)
noncomputable def rank (ζ L : ℝ) : ℕ := ⌈16 * depth ζ L⌉₊
noncomputable def cutoff (ζ L : ℝ) : ℝ := Real.exp (L ^ ζ)

theorem depth_rank_bounds {ζ L : ℝ} (hζ : ζ < 1) (hL : 1 ≤ L) :
    1 ≤ depth ζ L ∧ 16 * depth ζ L ≤ (rank ζ L : ℝ) ∧
      ((rank ζ L + 1 : ℕ) : ℝ) ≤ 18 * depth ζ L := by
  have hG : 1 ≤ depth ζ L := Real.one_le_rpow hL (by linarith)
  have hc : (rank ζ L : ℝ) < 16 * depth ζ L + 1 :=
    Nat.ceil_lt_add_one (by linarith)
  refine ⟨hG, Nat.le_ceil _, ?_⟩
  push_cast
  linarith

private theorem eventually_log_linear_le_rpow {δ : ℝ} (hδ : 0 < δ) (C D : ℝ) :
    ∀ᶠ L : ℝ in atTop, C * Real.log L + D ≤ L ^ δ := by
  have hlo := ((isLittleO_log_rpow_atTop hδ).const_mul_left C).bound (by norm_num : (0 : ℝ) < 1 / 2)
  have hhi := (tendsto_rpow_atTop hδ).eventually_ge_atTop (2 * D)
  filter_upwards [eventually_ge_atTop (1 : ℝ), hlo, hhi] with L hL hlow hhigh
  simp only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (zero_le_one.trans hL) δ)] at hlow
  have hau := (le_abs_self _).trans hlow
  linarith

theorem eventually_cutoff_add_level {ζ : ℝ} (hζ : 0 < ζ) :
    ∀ᶠ L : ℝ in atTop, 2 * L + 2 ≤ cutoff ζ L := by
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_log_linear_le_rpow hζ 1 (Real.log 4)]
    with L hL hLL
  have heq : Real.exp (1 * Real.log L + Real.log 4) = 4 * L := by
    rw [one_mul, Real.exp_add, Real.exp_log (zero_lt_one.trans_le hL),
      Real.exp_log (by norm_num : (0 : ℝ) < 4), mul_comm]
  calc
    _ ≤ 4 * L := by linarith
    _ = _ := heq.symm
    _ ≤ _ := Real.exp_le_exp.mpr hLL

theorem cutoff_le_exp {ζ L : ℝ} (hζ : ζ ≤ 1) (hL : 1 ≤ L) :
    cutoff ζ L ≤ Real.exp L := by
  apply Real.exp_le_exp.mpr
  exact (Real.rpow_le_rpow_of_exponent_le hL hζ).trans_eq (Real.rpow_one _)

/-- Every fixed positive power of N dominates the cost of the truncated sieve and
the corresponding upper envelope for all small-prime subproducts. -/
theorem eventually_rank_cost {ζ ν : ℝ} (hζ₀ : 0 < ζ) (hζ₁ : ζ < 1) (hν : 0 < ν) :
    ∀ᶠ L : ℝ in atTop,
      (cutoff ζ L + 2 * L + 2) ^ (rank ζ L + 1) ≤ Real.exp (ν * L) := by
  let c := (1 - ζ) / 2
  have hc : 0 < c := by dsimp [c]; linarith
  have hlarge := (tendsto_rpow_atTop hc).eventually_ge_atTop (36 / ν)
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_cutoff_add_level hζ₀, hlarge]
    with L hL hLz hLarge
  have hLp : 0 < L := zero_lt_one.trans_le hL
  have hpow0 : 0 ≤ L ^ ζ := Real.rpow_nonneg hLp.le _
  have hG := depth_rank_bounds hζ₁ hL
  have hLz1 : 1 ≤ L ^ ζ := Real.one_le_rpow hL hζ₀.le
  have hcut2 : 2 ≤ cutoff ζ L := by
    have ht := Real.add_one_le_exp (L ^ ζ)
    dsimp [cutoff]
    linarith
  have hbase : cutoff ζ L + 2 * L + 2 ≤ Real.exp (2 * L ^ ζ) := by
    calc
      _ ≤ 2 * cutoff ζ L := by linarith
      _ ≤ cutoff ζ L * cutoff ζ L := mul_le_mul_of_nonneg_right hcut2 (Real.exp_nonneg _)
      _ = _ := by rw [cutoff, ← Real.exp_add]; congr 1; ring
  have hEx : ((rank ζ L + 1 : ℕ) : ℝ) * (2 * L ^ ζ) ≤ ν * L := by
    have hf : 36 ≤ ν * depth ζ L := by
      change 36 / ν ≤ depth ζ L at hLarge
      exact (div_le_iff₀ hν).mp hLarge |>.trans_eq (mul_comm _ _)
    have heq : L ^ (c + ζ) * depth ζ L = L := by
      change L ^ (c + ζ) * L ^ c = L
      rw [← Real.rpow_add hLp, show c + ζ + c = 1 by dsimp [c]; ring, Real.rpow_one]
    calc
      _ ≤ (18 * depth ζ L) * (2 * L ^ ζ) :=
        mul_le_mul_of_nonneg_right hG.2.2 (by positivity)
      _ = L ^ (c + ζ) * 36 := by
        dsimp only [depth, c]
        rw [Real.rpow_add hLp]
        ring
      _ ≤ L ^ (c + ζ) * (ν * depth ζ L) :=
        mul_le_mul_of_nonneg_left hf (by positivity)
      _ = ν * (L ^ (c + ζ) * depth ζ L) := by ring
      _ = ν * L := congrArg (ν * ·) heq
  calc
    _ ≤ (Real.exp (2 * L ^ ζ)) ^ (rank ζ L + 1) :=
      pow_le_pow_left₀ (by
        have hx := Real.exp_nonneg (L ^ ζ)
        dsimp [cutoff]
        positivity) hbase _
    _ = Real.exp (((rank ζ L + 1 : ℕ) : ℝ) * (2 * L ^ ζ)) := (Real.exp_nat_mul ..).symm
    _ ≤ _ := Real.exp_le_exp.mpr hEx

/-- The relative error of the truncated sieve has arbitrary logarithmic saving. -/
theorem eventually_truncation_error {ζ : ℝ} (hζ : ζ < 1) (A : ℝ) :
    ∀ᶠ L : ℝ in atTop, Real.exp (-depth ζ L) ≤ L ^ (-A) := by
  have hd : 0 < (1 - ζ) / 2 := by linarith
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_log_linear_le_rpow hd A 0] with L hL hsmall
  rw [add_zero] at hsmall
  rw [Real.rpow_def_of_pos (zero_lt_one.trans_le hL)]
  apply Real.exp_le_exp.mpr
  dsimp [depth]
  linarith

/-- The Mertens envelope is much smaller than the depth parameter. -/
theorem eventually_prime_mass_lt_depth {ζ : ℝ} (hζ : ζ < 1) :
    ∀ᶠ L : ℝ in atTop,
      8 * (1 + Real.log L - Real.log (Real.log 2)) ≤ depth ζ L := by
  have hh := eventually_log_linear_le_rpow (δ := (1 - ζ) / 2) (by linarith) 8
    (8 * (1 - Real.log (Real.log 2)))
  filter_upwards [hh] with L h
  dsimp [depth]
  linarith only [h]

end KcSieveParameters

end

-- From SieveEstimates.
section

namespace KcSieveParameters

open Filter Asymptotics
open scoped Topology

/- The factorial tail bound is from zicanc's KcTargetThm12Asymptotic/Brun.lean
   at d0eb482f7, Apache-2.0. -/
/-- The truncation term is exponentially small once `R + 1 ≥ 8 G`. -/
private theorem brun_tail (G : ℝ) (R : ℕ) (hG : 0 ≤ G) (h : 8 * G ≤ (R : ℝ) + 1) :
    G ^ (R + 1) / ((R + 1).factorial : ℝ) ≤ (1 / 2 : ℝ) ^ (R + 1) := by
  have hm : (0 : ℝ) ≤ ((R + 1 : ℕ) : ℝ) := by positivity
  have h1 : ((R + 1 : ℕ) : ℝ) ^ (R + 1) / ((R + 1).factorial : ℝ)
      ≤ Real.exp ((R + 1 : ℕ) : ℝ) := Real.pow_div_factorial_le_exp _ hm (R + 1)
  have h2 : Real.exp ((R + 1 : ℕ) : ℝ) = Real.exp 1 ^ (R + 1) := (Real.exp_one_pow (R + 1)).symm
  have h3 : Real.exp 1 ≤ 4 := by
    have h30 := Real.exp_one_lt_three
    linarith
  have h4 : (0 : ℝ) ≤ Real.exp 1 := (Real.exp_pos 1).le
  have hG' : G ≤ ((R + 1 : ℕ) : ℝ) / 8 := by
    push_cast
    linarith
  have hf : (0 : ℝ) < ((R + 1).factorial : ℝ) := by positivity
  have h8 : (0 : ℝ) < (8 : ℝ) ^ (R + 1) := by positivity
  calc G ^ (R + 1) / ((R + 1).factorial : ℝ)
      ≤ (((R + 1 : ℕ) : ℝ) / 8) ^ (R + 1) / ((R + 1).factorial : ℝ) :=
        div_le_div_of_nonneg_right (pow_le_pow_left₀ hG hG' _) hf.le
    _ = (((R + 1 : ℕ) : ℝ) ^ (R + 1) / ((R + 1).factorial : ℝ)) / (8 : ℝ) ^ (R + 1) := by
        rw [div_pow]
        ring
    _ ≤ Real.exp 1 ^ (R + 1) / (8 : ℝ) ^ (R + 1) := by
        rw [← h2]
        exact div_le_div_of_nonneg_right h1 h8.le
    _ ≤ (4 : ℝ) ^ (R + 1) / (8 : ℝ) ^ (R + 1) :=
        div_le_div_of_nonneg_right (pow_le_pow_left₀ h4 h3 _) h8.le
    _ = (1 / 2 : ℝ) ^ (R + 1) := by
        rw [← div_pow]
        norm_num

/-- One bound for both the pure and the weighted Brun truncations. -/
theorem rank_factorial_tail {ζ L : ℝ} (hζ : ζ < 1) (hL : 1 ≤ L) {G : ℝ}
    (hG : 0 ≤ G) (hGd : G ≤ depth ζ L) :
    3 * (G ^ (rank ζ L + 1) / ((rank ζ L + 1).factorial : ℝ)) ≤
      Real.exp (-depth ζ L) := by
  let R := rank ζ L
  let D := depth ζ L
  have ⟨hD, hR, _⟩ := depth_rank_bounds hζ hL
  have hbr := brun_tail G R hG (by linarith)
  have hhalf : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2) := by
    linarith [Real.add_one_le_exp (-1 / 2 : ℝ)]
  have hsmall : (1 / 2 : ℝ) ^ (R + 1) ≤ Real.exp (-(8 * D)) := by
    calc
      _ ≤ Real.exp (-1 / 2) ^ (R + 1) := pow_le_pow_left₀ (by norm_num) hhalf _
      _ = Real.exp (((R + 1 : ℕ) : ℝ) * (-1 / 2)) := (Real.exp_nat_mul ..).symm
      _ ≤ _ := by apply Real.exp_le_exp.mpr; push_cast; linarith
  have hthree : 3 ≤ Real.exp (7 * D) := by linarith [Real.add_one_le_exp (7 * D)]
  calc
    _ ≤ 3 * (1 / 2 : ℝ) ^ (R + 1) := mul_le_mul_of_nonneg_left hbr (by norm_num)
    _ ≤ Real.exp (7 * D) * Real.exp (-(8 * D)) :=
      mul_le_mul hthree hsmall (by positivity) (Real.exp_nonneg _)
    _ = _ := by rw [← Real.exp_add]; congr 1; dsimp only [D]; ring

/-- The sum over the cutoff subsets times the progression error is below an
arbitrarily small power of N above the square-root scale. -/
theorem eventually_weighted_rank_error {ζ ν μ : ℝ}
    (hζ₀ : 0 < ζ) (hζ₁ : ζ < 1) (hν : 0 < ν) (hμ : 0 < μ) (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ L : ℝ in atTop,
      (C * Real.exp (L / 2) * L ^ 2 + L) * (cutoff ζ L + 2 * L + 2) ^ (rank ζ L + 1) ≤
        Real.exp ((1 / 2 + ν + μ) * L) := by
  have hbase := ((isLittleO_exp_mul_rpow_of_lt 2 hμ).const_mul_left (C + 1)).bound (by norm_num : (0 : ℝ) < 1)
  filter_upwards [hbase, eventually_ge_atTop (1 : ℝ), eventually_rank_cost hζ₀ hζ₁ hν]
    with L hbase hL hcost
  have hL0 : 0 ≤ L := zero_le_one.trans hL
  have he₁ : 1 ≤ Real.exp (L / 2) := Real.one_le_exp (by positivity)
  have hpoly : (C + 1) * L ^ 2 ≤ Real.exp (μ * L) := by
    have hz : (L ^ (2 : ℝ)) = L ^ (2 : ℕ) := by
      exact_mod_cast Real.rpow_natCast L 2
    have hnonneg : 0 ≤ (C + 1) * L ^ (2 : ℕ) := by positivity
    simpa only [zero_mul, Real.exp_zero, one_mul, hz, Real.norm_of_nonneg hnonneg,
      Real.norm_of_nonneg (Real.exp_nonneg _)] using hbase
  have hr : C * Real.exp (L / 2) * L^2 + L ≤ Real.exp (L / 2) * ((C + 1) * L^2) := by
    have ht : L ≤ L^2 := by nlinarith
    have ht' := ht.trans (le_mul_of_one_le_left (sq_nonneg L) he₁)
    calc
      _ ≤ C * Real.exp (L / 2) * L^2 + Real.exp (L / 2) * L^2 :=
        (add_le_add le_rfl ht')
      _ = _ := by ring
  calc
    _ ≤ (Real.exp (L / 2) * ((C + 1) * L^2)) * Real.exp (ν * L) :=
      mul_le_mul hr hcost (by dsimp [cutoff]; positivity) (by positivity)
    _ ≤ (Real.exp (L / 2) * Real.exp (μ * L)) * Real.exp (ν * L) := by
      gcongr
    _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring

/-- Prime density, level cost and the factorial tail, uniformly once N is large.
Both sifting sets may use the same depth. -/
structure Estimates (ζ ν A : ℝ) (N : ℕ) : Prop where
  large : 2 ≤ N
  log_large : 1 ≤ Real.log (N : ℝ)
  cutoff_le_N : cutoff ζ (Real.log (N : ℝ)) ≤ (N : ℝ)
  cutoff_room : 2 * Real.log (N : ℝ) + 2 ≤ cutoff ζ (Real.log (N : ℝ))
  density : ∀ T : Finset ℕ, (∀ p ∈ T, p.Prime ∧ p ≤ N) →
    (∑ p ∈ T, 1 / ((p : ℝ) - 1)) ≤ depth ζ (Real.log (N : ℝ))
  rank_lower : 16 * depth ζ (Real.log (N : ℝ)) ≤ (rank ζ (Real.log (N : ℝ)) : ℝ)
  subset_cost : (cutoff ζ (Real.log (N : ℝ)) + 2 * Real.log (N : ℝ) + 2) ^
    (rank ζ (Real.log (N : ℝ)) + 1) ≤ (N : ℝ) ^ ν
  factorial_tail : 3 * ((depth ζ (Real.log (N : ℝ))) ^ (rank ζ (Real.log (N : ℝ)) + 1) /
    ((rank ζ (Real.log (N : ℝ)) + 1).factorial : ℝ)) ≤ Real.exp (-depth ζ (Real.log (N : ℝ)))
  logarithmic_tail : Real.exp (-depth ζ (Real.log (N : ℝ))) ≤ (Real.log (N : ℝ)) ^ (-A)

theorem eventually_estimates {ζ ν : ℝ} (hζ₀ : 0 < ζ) (hζ₁ : ζ < 1) (hν : 0 < ν) (A : ℝ) :
    ∀ᶠ N : ℕ in atTop, Estimates ζ ν A N := by
  have hTrend : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (2 : ℕ), hTrend.eventually_ge_atTop 1,
    hTrend.eventually (eventually_cutoff_add_level hζ₀),
    hTrend.eventually (eventually_prime_mass_lt_depth hζ₁),
    hTrend.eventually (eventually_rank_cost hζ₀ hζ₁ hν),
    hTrend.eventually (eventually_truncation_error hζ₁ A)]
    with N hN hL hroom hmass hcost htail
  have hNpos : 0 < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcost' : (cutoff ζ (Real.log (N : ℝ)) + 2 * Real.log (N : ℝ) + 2) ^
      (rank ζ (Real.log (N : ℝ)) + 1) ≤ (N : ℝ) ^ ν := by
    rw [Real.rpow_def_of_pos hNpos]
    simpa only [mul_comm ν (Real.log (N : ℝ))] using hcost
  exact ⟨hN, hL, (cutoff_le_exp hζ₁.le hL).trans_eq (Real.exp_log hNpos), hroom,
    fun T hT => (prime_shifted_reciprocal_mass T hN hT).trans hmass,
    (depth_rank_bounds hζ₁ hL).2.1, hcost',
    rank_factorial_tail hζ₁ hL (by dsimp [depth]; positivity) le_rfl, htail⟩

theorem Estimates.pure_density {ζ ν A : ℝ} {N : ℕ} (E : Estimates ζ ν A N)
    (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime ∧ p ≤ N) :
    (∑ p ∈ T, 1 / (p : ℝ)) ≤ depth ζ (Real.log (N : ℝ)) := by
  refine (Finset.sum_le_sum ?_).trans (E.density T hT)
  intro p hp
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hT p hp).1.two_le
  exact one_div_le_one_div_of_le (by linarith) (by linarith)

theorem Estimates.subset_cost_of_le {ζ ν A : ℝ} {N : ℕ} (E : Estimates ζ ν A N)
    {K : ℝ} (hK : 0 ≤ K)
    (hbound : K ≤ cutoff ζ (Real.log (N : ℝ)) + 2 * Real.log (N : ℝ) + 2) :
    K ^ (rank ζ (Real.log (N : ℝ)) + 1) ≤ (N : ℝ) ^ ν :=
  (pow_le_pow_left₀ hK hbound _).trans E.subset_cost

/-- Small subsets stay in the AP range when multiplied by an existing modulus of
exponent at most `b`. -/
theorem Estimates.modulus_le {ζ ν A : ℝ} {N : ℕ} (E : Estimates ζ ν A N) (h : ℕ) (b : ℝ)
    (hb : b + ν ≤ 1) (hh : (h : ℝ) ≤ (N : ℝ) ^ b) (T : Finset ℕ)
    (hT : ∀ p ∈ T, (p : ℝ) ≤ cutoff ζ (Real.log (N : ℝ)))
    (hcard : T.card ≤ rank ζ (Real.log (N : ℝ)) + 1) :
    h * ∏ p ∈ T, p ≤ N := by
  let z := cutoff ζ (Real.log (N : ℝ))
  have hz1 : 1 ≤ z := Real.one_le_exp (Real.rpow_nonneg
    (zero_le_one.trans E.log_large) _)
  have hp : ((∏ p ∈ T, p : ℕ) : ℝ) ≤ (N : ℝ) ^ ν := by
    rw [Nat.cast_prod]
    calc
      _ ≤ ∏ _p ∈ T, z := Finset.prod_le_prod₀ (fun p _ => Nat.cast_nonneg _) hT
      _ = z ^ T.card := Finset.prod_const _
      _ ≤ z ^ (rank ζ (Real.log (N : ℝ)) + 1) := pow_le_pow_right₀ hz1 hcard
      _ ≤ (N : ℝ) ^ ν := E.subset_cost_of_le (zero_le_one.trans hz1) (by
        change z ≤ z + 2 * Real.log (N : ℝ) + 2
        linarith [E.log_large])
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N from (by decide : 1 ≤ 2).trans E.large)
  have hNpos : 0 < (N : ℝ) := zero_lt_one.trans_le hN
  exact_mod_cast (show (h : ℝ) * ((∏ p ∈ T, p : ℕ) : ℝ) ≤ (N : ℝ) from
    calc
      _ ≤ (N : ℝ) ^ b * (N : ℝ) ^ ν := mul_le_mul hh hp (Nat.cast_nonneg _) (by positivity)
      _ = (N : ℝ) ^ (b + ν) := (Real.rpow_add hNpos ..).symm
      _ ≤ _ := (Real.rpow_le_rpow_of_exponent_le hN hb).trans_eq (Real.rpow_one _))

end KcSieveParameters

end

-- From InteriorArithmetic.
section

/- Adapted from zicanc, KcTargetThm12Asymptotic, verified at d0eb482f7 (Apache-2.0). -/

namespace KcSieveInterior

open Finset KcSieveParameters

noncomputable def zz (ζ : ℝ) (N : ℕ) : ℝ := cutoff ζ (Real.log (N : ℝ))

/-- The primes up to `z` that divide neither `a` nor `N`. -/
noncomputable def PA (ζ : ℝ) (N a : ℕ) : Finset ℕ :=
  (Finset.range (Nat.floor (zz ζ N) + 1)).filter (fun l => l.Prime ∧ ¬ l ∣ a ∧ ¬ l ∣ N)

/-- Density of the integers `N - a q`, `q` prime, without prime factors in `PA ζ N a`. -/
noncomputable def V1 (ζ : ℝ) (N a : ℕ) : ℝ := ∏ l ∈ PA ζ N a, (1 - 1 / ((l : ℝ) - 1))

/-- Density of the integers `n` prime to `N` with `N - a n` free of prime factors in `PA ζ N a`. -/
noncomputable def V2 (ζ : ℝ) (N a : ℕ) : ℝ :=
  (∏ l ∈ PA ζ N a, (1 - 1 / (l : ℝ))) * ∏ l ∈ N.primeFactors, (1 - 1 / (l : ℝ))

variable {ζ : ℝ}

theorem sieveP_class (N a M : ℕ) (hM : 0 < M) (ha : Nat.Coprime a M) (hN : Nat.Coprime N M) :
    ∃ r : ℕ, Nat.Coprime r M ∧
      ∀ q : ℕ, a * q ≤ N → (M ∣ N - a * q ↔ q % M = r % M) := by
  obtain ⟨b, hb⟩ : ∃ b : ℕ, a * b ≡ 1 [MOD M] := by
    rcases Nat.lt_or_ge 1 M with h1 | h1
    · obtain ⟨b, -, hb⟩ := Nat.exists_mul_mod_eq_one_of_coprime ha h1
      refine ⟨b, ?_⟩
      show a * b % M = 1 % M
      rw [hb, Nat.mod_eq_of_lt h1]
    · have h2 : M = 1 := by omega
      subst h2
      exact ⟨0, Nat.modEq_one⟩
  have hbM : Nat.Coprime b M := by
    have h1 : b * a ≡ 1 [MOD M] := by
      rw [mul_comm]
      exact hb
    exact Nat.coprime_of_mul_modEq_one a h1
  refine ⟨b * N, Nat.Coprime.mul_left hbM hN, fun q hq => ?_⟩
  rw [← Nat.modEq_iff_dvd' hq]
  constructor
  · intro h
    have h1 : b * (a * q) ≡ b * N [MOD M] := Nat.ModEq.mul_left b h
    have h2 : a * b * q ≡ 1 * q [MOD M] := Nat.ModEq.mul_right q hb
    have h3 : b * (a * q) = a * b * q := by ring
    rw [h3] at h1
    rw [one_mul] at h2
    exact h2.symm.trans h1
  · intro h
    have h0 : q ≡ b * N [MOD M] := h
    have h1 : a * q ≡ a * (b * N) [MOD M] := Nat.ModEq.mul_left a h0
    have h2 : a * b * N ≡ 1 * N [MOD M] := Nat.ModEq.mul_right N hb
    have h3 : a * (b * N) = a * b * N := by ring
    rw [h3] at h1
    rw [one_mul] at h2
    exact h1.trans h2

/-- The totient of a product of distinct primes. -/
theorem sieveP_totient_prod (T : Finset ℕ) (hT : ∀ l ∈ T, l.Prime) :
    Nat.totient (∏ l ∈ T, l) = ∏ l ∈ T, (l - 1) := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert l S hl ih =>
    have hS : ∀ x ∈ S, x.Prime := fun x hx => hT x (Finset.mem_insert_of_mem hx)
    have hlp : l.Prime := hT l (Finset.mem_insert_self l S)
    have hcop : Nat.Coprime l (∏ x ∈ S, x) := by
      refine Nat.Coprime.prod_right (fun x hx => ?_)
      refine (Nat.coprime_primes hlp (hS x hx)).mpr (fun hxl => hl ?_)
      rw [hxl]
      exact hx
    rw [Finset.prod_insert hl, Finset.prod_insert hl, Nat.totient_mul hcop,
      Nat.totient_prime hlp, ih hS]

/-- The logarithms of the prime factors of `N` add up to at most `log N`. -/
theorem sieveP_sum_log_primeFactors (N : ℕ) (hN : N ≠ 0) :
    ∑ q ∈ N.primeFactors, Real.log (q : ℝ) ≤ Real.log (N : ℝ) := by
  have h1 : ∑ q ∈ N.primeFactors, Real.log (q : ℝ) =
      Real.log ((∏ q ∈ N.primeFactors, q : ℕ) : ℝ) := by
    rw [Nat.cast_prod, Real.log_prod]
    intro q hq
    exact Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hq).ne_zero
  rw [h1]
  apply Real.log_le_log
  · exact Nat.cast_pos.mpr
      (Finset.prod_pos (fun q hq => (Nat.prime_of_mem_primeFactors hq).pos))
  · exact Nat.cast_le.mpr
      (Nat.le_of_dvd (Nat.pos_of_ne_zero hN) (Nat.prod_primeFactors_dvd N))

/-- Membership in the sifting set. -/
theorem sieveP_mem_PA {N a l : ℕ} :
    l ∈ PA ζ N a ↔ l ≤ Nat.floor (zz ζ N) ∧ l.Prime ∧ ¬ l ∣ a ∧ ¬ l ∣ N := by
  unfold PA
  rw [Finset.mem_filter, Finset.mem_range, Nat.lt_add_one_iff]

/-- The level of distribution: the primes of a class modulo `h * ∏ T`. -/
theorem sieveP_level (C : ℝ)
    (hC : ∀ (M r n₁ m X : ℕ), 0 < M → Nat.Coprime r M →
      n₁ ≤ m + 1 → m ≤ X → M ≤ X → 2 ≤ X →
      |(∑ q ∈ (Finset.Icc n₁ m).filter (fun q => q.Prime ∧ q % M = r % M), Real.log (q : ℝ)) -
          ((m + 1 - n₁ : ℕ) : ℝ) / (Nat.totient M : ℝ)| ≤
        C * Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 2)
    (N a h n₁ m : ℕ) (hN2 : 2 ≤ N) (ha : 1 ≤ a) (hh : 1 ≤ h)
    (hn : n₁ ≤ m + 1) (ham : a * m ≤ N)
    (T : Finset ℕ) (hTp : ∀ l ∈ T, l.Prime) (hTa : ∀ l ∈ T, ¬ l ∣ a)
    (hTN : ∀ l ∈ T, ¬ l ∣ N) (hTh : ∀ l ∈ T, ¬ l ∣ h)
    (hah : Nat.Coprime a h) (hNh : Nat.Coprime N h)
    (hM : h * ∏ l ∈ T, l ≤ N) :
    |(∑ q ∈ (Finset.Icc n₁ m).filter (fun q => q.Prime ∧ ¬ q ∣ N ∧ h ∣ N - a * q ∧
          ∀ l ∈ T, l ∣ N - a * q), Real.log (q : ℝ)) -
        ((m + 1 - n₁ : ℕ) : ℝ) / (Nat.totient h : ℝ) * ∏ l ∈ T, (1 / ((l : ℝ) - 1))| ≤
      C * Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ 2 + Real.log (N : ℝ) := by
  have hhe : Nat.Coprime h (∏ l ∈ T, l) :=
    Nat.Coprime.prod_right (fun l hl =>
      (((hTp l hl).coprime_iff_not_dvd).mpr (hTh l hl)).symm)
  have hae : Nat.Coprime a (∏ l ∈ T, l) :=
    Nat.Coprime.prod_right (fun l hl =>
      (((hTp l hl).coprime_iff_not_dvd).mpr (hTa l hl)).symm)
  have hNe : Nat.Coprime N (∏ l ∈ T, l) :=
    Nat.Coprime.prod_right (fun l hl =>
      (((hTp l hl).coprime_iff_not_dvd).mpr (hTN l hl)).symm)
  have hepos : 0 < ∏ l ∈ T, l := Finset.prod_pos (fun l hl => (hTp l hl).pos)
  have hMpos : 0 < h * ∏ l ∈ T, l := Nat.mul_pos hh hepos
  obtain ⟨r, hr, hclass⟩ := sieveP_class N a (h * ∏ l ∈ T, l) hMpos
    (Nat.Coprime.mul_right hah hae) (Nat.Coprime.mul_right hNh hNe)
  have hm : m ≤ N := le_trans (Nat.le_mul_of_pos_left m ha) ham
  have hkey : ∀ q ∈ Finset.Icc n₁ m, ((h ∣ N - a * q ∧ ∀ l ∈ T, l ∣ N - a * q) ↔
      q % (h * ∏ l ∈ T, l) = r % (h * ∏ l ∈ T, l)) := by
    intro q hq
    have hq2 : a * q ≤ N :=
      le_trans (Nat.mul_le_mul_left a (Finset.mem_Icc.mp hq).2) ham
    rw [← hclass q hq2]
    constructor
    · rintro ⟨h1, h2⟩
      exact Nat.Coprime.mul_dvd_of_dvd_of_dvd hhe h1
        (Finset.prod_primes_dvd _ (fun l hl => (hTp l hl).prime) h2)
    · intro h1
      exact ⟨dvd_trans (dvd_mul_right h _) h1, fun l hl =>
        dvd_trans (dvd_trans (Finset.dvd_prod_of_mem (fun l => l) hl) (dvd_mul_left _ h)) h1⟩
  have hsplit : (∑ q ∈ (Finset.Icc n₁ m).filter
        (fun q => q.Prime ∧ q % (h * ∏ l ∈ T, l) = r % (h * ∏ l ∈ T, l)),
          Real.log (q : ℝ)) =
      (∑ q ∈ (Finset.Icc n₁ m).filter (fun q => q.Prime ∧ ¬ q ∣ N ∧ h ∣ N - a * q ∧
          ∀ l ∈ T, l ∣ N - a * q), Real.log (q : ℝ)) +
      ∑ q ∈ (Finset.Icc n₁ m).filter
        (fun q => q.Prime ∧ q ∣ N ∧ q % (h * ∏ l ∈ T, l) = r % (h * ∏ l ∈ T, l)),
          Real.log (q : ℝ) := by
    rw [← Finset.sum_filter_add_sum_filter_not ((Finset.Icc n₁ m).filter
        (fun q => q.Prime ∧ q % (h * ∏ l ∈ T, l) = r % (h * ∏ l ∈ T, l)))
        (fun q => ¬ q ∣ N)]
    congr 1
    · refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext q
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨⟨hq, hp, hmod⟩, hqN⟩
        exact ⟨hq, hp, hqN, (hkey q hq).mpr hmod⟩
      · rintro ⟨hq, hp, hqN, hdiv⟩
        exact ⟨⟨hq, hp, (hkey q hq).mp hdiv⟩, hqN⟩
    · refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext q
      simp only [Finset.mem_filter, not_not]
      constructor
      · rintro ⟨⟨hq, hp, hmod⟩, hqN⟩
        exact ⟨hq, hp, hqN, hmod⟩
      · rintro ⟨hq, hp, hqN, hmod⟩
        exact ⟨⟨hq, hp, hmod⟩, hqN⟩
  have hrem0 : 0 ≤ ∑ q ∈ (Finset.Icc n₁ m).filter
        (fun q => q.Prime ∧ q ∣ N ∧ q % (h * ∏ l ∈ T, l) = r % (h * ∏ l ∈ T, l)),
          Real.log (q : ℝ) :=
    Finset.sum_nonneg (fun q _ => Real.log_natCast_nonneg q)
  have hrem1 : ∑ q ∈ (Finset.Icc n₁ m).filter
        (fun q => q.Prime ∧ q ∣ N ∧ q % (h * ∏ l ∈ T, l) = r % (h * ∏ l ∈ T, l)),
          Real.log (q : ℝ) ≤ Real.log (N : ℝ) := by
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (t := N.primeFactors) ?_ ?_)
      (sieveP_sum_log_primeFactors N (by omega))
    · intro q hq
      rw [Finset.mem_filter] at hq
      exact Nat.mem_primeFactors.mpr ⟨hq.2.1, hq.2.2.1, by omega⟩
    · intro q _ _
      exact Real.log_natCast_nonneg q
  have htot : (Nat.totient (h * ∏ l ∈ T, l) : ℝ) =
      (Nat.totient h : ℝ) * ∏ l ∈ T, ((l : ℝ) - 1) := by
    rw [Nat.totient_mul hhe, sieveP_totient_prod T hTp, Nat.cast_mul, Nat.cast_prod]
    congr 1
    refine Finset.prod_congr rfl (fun l hl => ?_)
    rw [Nat.cast_sub (hTp l hl).one_le, Nat.cast_one]
  have hmain : ((m + 1 - n₁ : ℕ) : ℝ) / (Nat.totient h : ℝ) *
        ∏ l ∈ T, (1 / ((l : ℝ) - 1)) =
      ((m + 1 - n₁ : ℕ) : ℝ) / (Nat.totient (h * ∏ l ∈ T, l) : ℝ) := by
    rw [htot, Finset.prod_div_distrib, Finset.prod_const_one, div_mul_div_comm, mul_one]
  have hap := hC (h * ∏ l ∈ T, l) r n₁ m N hMpos hr hn hm hM hN2
  rw [hsplit] at hap
  rw [hmain]
  rw [abs_le] at hap ⊢
  constructor
  · linarith [hap.1]
  · linarith [hap.2]

theorem sieveM_count_class (M r n₁ m : ℕ) (hM : 0 < M) (h : n₁ ≤ m + 1) :
    |(((Finset.Icc n₁ m).filter (fun n => n % M = r % M)).card : ℝ) -
        ((m + 1 - n₁ : ℕ) : ℝ) / (M : ℝ)| ≤ 1 := by
  have hset : (Finset.Icc n₁ m).filter (fun n => n % M = r % M) =
      (Finset.Ico n₁ (m + 1)).filter (fun x => Nat.ModEq M x r) := by
    ext x
    rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico, Nat.lt_add_one_iff]
    exact Iff.rfl
  rw [hset]
  have hcard : (((Finset.Ico n₁ (m + 1)).filter (fun x => Nat.ModEq M x r)).card : ℤ) =
      max (⌈(((m + 1 : ℕ) : ℚ) - (r : ℚ)) / (M : ℚ)⌉ - ⌈((n₁ : ℚ) - (r : ℚ)) / (M : ℚ)⌉) 0 :=
    Nat.Ico_filter_modEq_card n₁ (m + 1) hM r
  obtain ⟨c, hc⟩ : ∃ c : ℕ,
      c = ((Finset.Ico n₁ (m + 1)).filter (fun x => Nat.ModEq M x r)).card := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k : ℕ, k = m + 1 - n₁ := ⟨_, rfl⟩
  rw [← hc] at hcard ⊢
  rw [← hk]
  have hMq : (0 : ℚ) < (M : ℚ) := by exact_mod_cast hM
  obtain ⟨x, hx⟩ : ∃ x : ℚ, x = (((m + 1 : ℕ) : ℚ) - (r : ℚ)) / (M : ℚ) := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : ℚ, y = ((n₁ : ℚ) - (r : ℚ)) / (M : ℚ) := ⟨_, rfl⟩
  rw [← hx, ← hy] at hcard
  have hxy : x - y = (k : ℚ) / (M : ℚ) := by
    rw [hx, hy, hk, Nat.cast_sub h]
    ring
  have hyx : y ≤ x := by
    have h0 : (0 : ℚ) ≤ (k : ℚ) / (M : ℚ) := by positivity
    linarith
  rw [max_eq_left (sub_nonneg.mpr (Int.ceil_mono hyx))] at hcard
  have h1 := Int.le_ceil x
  have h2 := Int.ceil_lt_add_one x
  have h3 := Int.le_ceil y
  have h4 := Int.ceil_lt_add_one y
  have hcq : (c : ℚ) = (⌈x⌉ : ℚ) - (⌈y⌉ : ℚ) := by
    have h5 : (((c : ℕ) : ℤ) : ℚ) = ((⌈x⌉ - ⌈y⌉ : ℤ) : ℚ) := by rw [hcard]
    push_cast at h5
    exact h5
  have hq : |(c : ℚ) - (k : ℚ) / (M : ℚ)| ≤ 1 := by
    rw [hcq, ← hxy, abs_le]
    constructor <;> linarith
  have hr : ((|(c : ℚ) - (k : ℚ) / (M : ℚ)| : ℚ) : ℝ) ≤ ((1 : ℚ) : ℝ) := Rat.cast_le.mpr hq
  push_cast at hr
  exact hr

/-! ### The residue class cut out by the divisibility conditions -/

/-- For `Q` prime to `a` and to `e`, the conditions `Q ∣ N - a n` and `e ∣ n` describe one
residue class modulo `Q e` (among the `n` with `a n ≤ N`). -/
theorem sieveM_class (N a Q e : ℕ) (hQ : Q ≠ 0) (haQ : Nat.Coprime a Q)
    (hQe : Nat.Coprime Q e) :
    ∃ r : ℕ, ∀ n : ℕ, a * n ≤ N →
      ((Q ∣ N - a * n ∧ e ∣ n) ↔ n % (Q * e) = r % (Q * e)) := by
  obtain ⟨r₁, -, hr₁⟩ := Nat.exists_mul_mod_eq_of_coprime N haQ hQ
  have hr₁' : Nat.ModEq Q (a * r₁) N := hr₁
  obtain ⟨r, hc1, hc2⟩ : ∃ r : ℕ, Nat.ModEq Q r r₁ ∧ Nat.ModEq e r 0 :=
    ⟨(Nat.chineseRemainder hQe r₁ 0 : ℕ), (Nat.chineseRemainder hQe r₁ 0).prop⟩
  refine ⟨r, fun n hn => ?_⟩
  have h1 : Q ∣ N - a * n ↔ Nat.ModEq Q n r := by
    rw [← Nat.modEq_iff_dvd' hn]
    constructor
    · intro h
      have h2 : Nat.ModEq Q (a * n) (a * r) :=
        h.trans (hr₁'.symm.trans (hc1.symm.mul_left a))
      exact Nat.ModEq.cancel_left_of_coprime haQ.symm h2
    · intro h
      exact (h.mul_left a).trans ((hc1.mul_left a).trans hr₁')
  have h2 : e ∣ n ↔ Nat.ModEq e n r := by
    rw [← Nat.modEq_zero_iff_dvd]
    exact ⟨fun h => h.trans hc2.symm, fun h => h.trans hc2⟩
  rw [h1, h2, Nat.modEq_and_modEq_iff_modEq_mul hQe]
  exact Iff.rfl

/-- Divisibility by a product of distinct primes. -/
theorem sieveM_prod_dvd_iff (T : Finset ℕ) (hT : ∀ l ∈ T, Nat.Prime l) (x : ℕ) :
    (∏ l ∈ T, l) ∣ x ↔ ∀ l ∈ T, l ∣ x := by
  constructor
  · intro h l hl
    exact (Finset.dvd_prod_of_mem (fun i => i) hl).trans h
  · intro h
    exact Finset.prod_primes_dvd x (fun l hl => (hT l hl).prime) h

/-! ### The sifting primes -/

theorem sieveM_zz_pos (N : ℕ) : 0 < zz ζ N := Real.exp_pos _

theorem sieveM_mem_PA {N a l : ℕ} (hl : l ∈ PA ζ N a) :
    l.Prime ∧ ¬ l ∣ a ∧ ¬ l ∣ N ∧ (l : ℝ) ≤ zz ζ N := by
  unfold PA at hl
  rw [Finset.mem_filter, Finset.mem_range] at hl
  obtain ⟨hlt, hp, h1, h2⟩ := hl
  refine ⟨hp, h1, h2, ?_⟩
  have h3 : l ≤ Nat.floor (zz ζ N) := Nat.lt_add_one_iff.mp hlt
  exact le_trans (Nat.cast_le.mpr h3) (Nat.floor_le (sieveM_zz_pos N).le)

/-- A `z`-smooth number and a `z`-rough number are coprime. -/
theorem sieveM_coprime_smooth_rough {N a h : ℕ} (ha : 1 ≤ a) (hh : 1 ≤ h)
    (hap : ∀ p ∈ a.primeFactors, (p : ℝ) ≤ zz ζ N)
    (hhp : ∀ p ∈ h.primeFactors, zz ζ N < (p : ℝ)) : Nat.Coprime a h := by
  apply Nat.coprime_of_dvd
  intro k hk hka hkh
  have h1 := hap k (Nat.mem_primeFactors.mpr ⟨hk, hka, by omega⟩)
  have h2 := hhp k (Nat.mem_primeFactors.mpr ⟨hk, hkh, by omega⟩)
  linarith

theorem sieveM_coprime_rough_PA {N a h l : ℕ} (hh : 1 ≤ h)
    (hhp : ∀ p ∈ h.primeFactors, zz ζ N < (p : ℝ)) (hl : l ∈ PA ζ N a) : Nat.Coprime h l := by
  obtain ⟨hp, -, -, hlz⟩ := sieveM_mem_PA hl
  rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
  intro hlh
  have h1 := hhp l (Nat.mem_primeFactors.mpr ⟨hp, hlh, by omega⟩)
  linarith

/-- Coprimality to `N` in terms of the prime factors of `N`. -/
theorem sieveM_coprime_iff {N : ℕ} (hN : N ≠ 0) (n : ℕ) :
    Nat.Coprime n N ↔ ∀ l ∈ N.primeFactors, ¬ l ∣ n := by
  constructor
  · intro hc l hl hln
    have hp := Nat.prime_of_mem_primeFactors hl
    have h1 : l ∣ Nat.gcd n N := Nat.dvd_gcd hln (Nat.dvd_of_mem_primeFactors hl)
    have h2 : Nat.gcd n N = 1 := hc
    rw [h2] at h1
    exact hp.one_lt.ne' (Nat.dvd_one.mp h1)
  · intro hall
    apply Nat.coprime_of_dvd
    intro k hk hkn hkN
    exact hall k (Nat.mem_primeFactors.mpr ⟨hk, hkN, hN⟩) hkn

/-! ### The level of distribution -/

/-- Level of distribution for a pair of sets of sifting primes: `T₁` among the primes of
`PA ζ N a` (conditions on `N - a n`) and `T₂` among the prime factors of `N` (conditions on `n`). -/
theorem sieveM_level_pair (N a h n₁ m : ℕ)
    (ha : 1 ≤ a) (hap : ∀ p ∈ a.primeFactors, (p : ℝ) ≤ zz ζ N)
    (hh : 1 ≤ h) (hhN : Nat.Coprime h N) (hhp : ∀ p ∈ h.primeFactors, zz ζ N < (p : ℝ))
    (hnm : n₁ ≤ m + 1) (ham : a * m ≤ N)
    (T₁ T₂ : Finset ℕ) (hT₁ : ∀ l ∈ T₁, l ∈ PA ζ N a) (hT₂ : ∀ l ∈ T₂, l ∈ N.primeFactors) :
    |(((Finset.Icc n₁ m).filter (fun n => h ∣ N - a * n ∧
          (∀ l ∈ T₁, l ∣ N - a * n) ∧ ∀ l ∈ T₂, l ∣ n)).card : ℝ) -
        ((m + 1 - n₁ : ℕ) : ℝ) /
          ((h : ℝ) * ((∏ l ∈ T₁, (l : ℝ)) * ∏ l ∈ T₂, (l : ℝ)))| ≤ 1 := by
  have hprime1 : ∀ l ∈ T₁, Nat.Prime l := fun l hl => (sieveM_mem_PA (hT₁ l hl)).1
  have hprime2 : ∀ l ∈ T₂, Nat.Prime l := fun l hl => Nat.prime_of_mem_primeFactors (hT₂ l hl)
  have hQ1 : Nat.Coprime h (∏ l ∈ T₁, l) :=
    Nat.Coprime.prod_right (fun l hl => sieveM_coprime_rough_PA hh hhp (hT₁ l hl))
  have haQ : Nat.Coprime a (h * ∏ l ∈ T₁, l) := by
    apply Nat.Coprime.mul_right (sieveM_coprime_smooth_rough ha hh hap hhp)
    apply Nat.Coprime.prod_right
    intro l hl
    obtain ⟨hp, hla, -, -⟩ := sieveM_mem_PA (hT₁ l hl)
    exact ((hp.coprime_iff_not_dvd).mpr hla).symm
  have hQe : Nat.Coprime (h * ∏ l ∈ T₁, l) (∏ l ∈ T₂, l) := by
    apply Nat.Coprime.mul_left
    · apply Nat.Coprime.prod_right
      intro l hl
      exact Nat.Coprime.coprime_dvd_right (Nat.dvd_of_mem_primeFactors (hT₂ l hl)) hhN
    · apply Nat.Coprime.prod_left
      intro l₁ h₁
      apply Nat.Coprime.prod_right
      intro l₂ h₂
      obtain ⟨hp, -, hlN, -⟩ := sieveM_mem_PA (hT₁ l₁ h₁)
      exact (hp.coprime_iff_not_dvd).mpr
        (fun hd => hlN (hd.trans (Nat.dvd_of_mem_primeFactors (hT₂ l₂ h₂))))
  have he1 : ∏ l ∈ T₁, l ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun l hl => (hprime1 l hl).ne_zero)
  have he2 : ∏ l ∈ T₂, l ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun l hl => (hprime2 l hl).ne_zero)
  have hQ0 : h * ∏ l ∈ T₁, l ≠ 0 := Nat.mul_ne_zero (by omega) he1
  obtain ⟨r, hr⟩ := sieveM_class N a (h * ∏ l ∈ T₁, l) (∏ l ∈ T₂, l) hQ0 haQ hQe
  have hset : (Finset.Icc n₁ m).filter (fun n => h ∣ N - a * n ∧
        (∀ l ∈ T₁, l ∣ N - a * n) ∧ ∀ l ∈ T₂, l ∣ n) =
      (Finset.Icc n₁ m).filter (fun n => n % (h * (∏ l ∈ T₁, l) * ∏ l ∈ T₂, l) =
        r % (h * (∏ l ∈ T₁, l) * ∏ l ∈ T₂, l)) := by
    apply Finset.filter_congr
    intro n hn
    have hn2 : a * n ≤ N := le_trans (Nat.mul_le_mul_left a (Finset.mem_Icc.mp hn).2) ham
    refine Iff.trans ?_ (hr n hn2)
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨Nat.Coprime.mul_dvd_of_dvd_of_dvd hQ1 h1
        ((sieveM_prod_dvd_iff T₁ hprime1 _).mpr h2), (sieveM_prod_dvd_iff T₂ hprime2 _).mpr h3⟩
    · rintro ⟨h1, h3⟩
      exact ⟨(Nat.dvd_mul_right _ _).trans h1,
        (sieveM_prod_dvd_iff T₁ hprime1 _).mp ((Nat.dvd_mul_left _ _).trans h1),
        (sieveM_prod_dvd_iff T₂ hprime2 _).mp h3⟩
  rw [hset]
  have hM0 : 0 < h * (∏ l ∈ T₁, l) * ∏ l ∈ T₂, l :=
    Nat.pos_of_ne_zero (Nat.mul_ne_zero hQ0 he2)
  have key := sieveM_count_class (h * (∏ l ∈ T₁, l) * ∏ l ∈ T₂, l) r n₁ m hM0 hnm
  have hcast : ((h * (∏ l ∈ T₁, l) * ∏ l ∈ T₂, l : ℕ) : ℝ) =
      (h : ℝ) * ((∏ l ∈ T₁, (l : ℝ)) * ∏ l ∈ T₂, (l : ℝ)) := by
    push_cast
    ring
  rw [hcast] at key
  exact key

/-- Level of distribution in the form needed by the pure sieve: the sifting set is
`PA ζ N a ∪ N.primeFactors`, with remainder at most one for every subset. -/
theorem sieveM_level (N a h n₁ m : ℕ)
    (ha : 1 ≤ a) (hap : ∀ p ∈ a.primeFactors, (p : ℝ) ≤ zz ζ N)
    (hh : 1 ≤ h) (hhN : Nat.Coprime h N) (hhp : ∀ p ∈ h.primeFactors, zz ζ N < (p : ℝ))
    (hnm : n₁ ≤ m + 1) (ham : a * m ≤ N)
    (T : Finset ℕ) (hT : T ⊆ PA ζ N a ∪ N.primeFactors) :
    |(∑ _n ∈ ((Finset.Icc n₁ m).filter (fun n => h ∣ N - a * n)).filter
          (fun n => T ⊆ (PA ζ N a).filter (fun l => l ∣ N - a * n) ∪
            N.primeFactors.filter (fun l => l ∣ n)), (1 : ℝ)) -
        ((m + 1 - n₁ : ℕ) : ℝ) / (h : ℝ) * ∏ l ∈ T, (1 : ℝ) / (l : ℝ)| ≤ 1 := by
  have hT1 : ∀ l ∈ T.filter (fun l => ¬ l ∣ N), l ∈ PA ζ N a := by
    intro l hl
    rw [Finset.mem_filter] at hl
    rcases Finset.mem_union.mp (hT hl.1) with h1 | h1
    · exact h1
    · exact absurd (Nat.dvd_of_mem_primeFactors h1) hl.2
  have hT2 : ∀ l ∈ T.filter (fun l => l ∣ N), l ∈ N.primeFactors := by
    intro l hl
    rw [Finset.mem_filter] at hl
    rcases Finset.mem_union.mp (hT hl.1) with h1 | h1
    · exact absurd hl.2 (sieveM_mem_PA h1).2.2.1
    · exact h1
  have key := sieveM_level_pair N a h n₁ m ha hap hh hhN hhp hnm ham
    (T.filter (fun l => ¬ l ∣ N)) (T.filter (fun l => l ∣ N)) hT1 hT2
  have hset : ((Finset.Icc n₁ m).filter (fun n => h ∣ N - a * n)).filter
        (fun n => T ⊆ (PA ζ N a).filter (fun l => l ∣ N - a * n) ∪
          N.primeFactors.filter (fun l => l ∣ n)) =
      (Finset.Icc n₁ m).filter (fun n => h ∣ N - a * n ∧
        (∀ l ∈ T.filter (fun l => ¬ l ∣ N), l ∣ N - a * n) ∧
          ∀ l ∈ T.filter (fun l => l ∣ N), l ∣ n) := by
    rw [Finset.filter_filter]
    apply Finset.filter_congr
    intro n _
    apply and_congr_right
    intro _
    constructor
    · intro hsub
      constructor
      · intro l hl
        have hl' := Finset.mem_filter.mp hl
        rcases Finset.mem_union.mp (hsub hl'.1) with h1 | h1
        · exact (Finset.mem_filter.mp h1).2
        · exact absurd (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp h1).1) hl'.2
      · intro l hl
        have hl' := Finset.mem_filter.mp hl
        rcases Finset.mem_union.mp (hsub hl'.1) with h1 | h1
        · exact absurd hl'.2 (sieveM_mem_PA (Finset.mem_filter.mp h1).1).2.2.1
        · exact (Finset.mem_filter.mp h1).2
    · rintro ⟨h1, h2⟩ l hl
      by_cases hlN : l ∣ N
      · have hl2 : l ∈ T.filter (fun l => l ∣ N) := Finset.mem_filter.mpr ⟨hl, hlN⟩
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hT2 l hl2, h2 l hl2⟩)
      · have hl1 : l ∈ T.filter (fun l => ¬ l ∣ N) := Finset.mem_filter.mpr ⟨hl, hlN⟩
        exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hT1 l hl1, h1 l hl1⟩)
  have hprod : ∏ l ∈ T, (1 : ℝ) / (l : ℝ) =
      1 / ((∏ l ∈ T.filter (fun l => ¬ l ∣ N), (l : ℝ)) *
        ∏ l ∈ T.filter (fun l => l ∣ N), (l : ℝ)) := by
    have h1 := Finset.prod_filter_mul_prod_filter_not T (fun l => l ∣ N) (fun l => (l : ℝ))
    rw [Finset.prod_div_distrib, Finset.prod_const_one, ← h1, mul_comm]
  rw [Finset.sum_const, nsmul_eq_mul, mul_one, hset, hprod, div_mul_div_comm, mul_one]
  exact key

/-- The number of prime factors of `N` is at most `2 log N`. -/
theorem sieveM_card_primeFactors_le (N : ℕ) (hN : N ≠ 0) :
    (N.primeFactors.card : ℝ) ≤ 2 * Real.log (N : ℝ) := by
  have h1 : 2 ^ N.primeFactors.card ≤ N := by
    calc 2 ^ N.primeFactors.card ≤ ∏ p ∈ N.primeFactors, p :=
          Finset.pow_card_le_prod _ _ _
            (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
      _ ≤ N := Nat.le_of_dvd (Nat.pos_of_ne_zero hN) (Nat.prod_primeFactors_dvd N)
  have h3 : (2 : ℝ) ^ N.primeFactors.card ≤ (N : ℝ) := by exact_mod_cast h1
  have h4 := Real.log_le_log (by positivity) h3
  rw [Real.log_pow] at h4
  have h5 : (1 / 2 : ℝ) < Real.log 2 := by
    have h6 := Real.log_two_gt_d9
    linarith
  have h7 : (0 : ℝ) ≤ (N.primeFactors.card : ℝ) := Nat.cast_nonneg _
  have h8 := mul_le_mul_of_nonneg_left h5.le h7
  linarith

theorem sieveM_card_P_le (N a : ℕ) (hN : N ≠ 0) :
    ((PA ζ N a ∪ N.primeFactors).card : ℝ) ≤ zz ζ N + 1 + 2 * Real.log (N : ℝ) := by
  have h1 : (PA ζ N a ∪ N.primeFactors).card ≤ (PA ζ N a).card + N.primeFactors.card :=
    Finset.card_union_le _ _
  have h2 : (PA ζ N a).card ≤ Nat.floor (zz ζ N) + 1 := by
    unfold PA
    refine le_trans (Finset.card_filter_le _ _) ?_
    rw [Finset.card_range]
  have h3 : ((Nat.floor (zz ζ N) : ℕ) : ℝ) ≤ zz ζ N := Nat.floor_le (sieveM_zz_pos N).le
  have h4 := sieveM_card_primeFactors_le N hN
  have h5 : ((PA ζ N a ∪ N.primeFactors).card : ℝ) ≤
      ((PA ζ N a).card : ℝ) + (N.primeFactors.card : ℝ) := by exact_mod_cast h1
  have h6 : ((PA ζ N a).card : ℝ) ≤ ((Nat.floor (zz ζ N) : ℕ) : ℝ) + 1 := by exact_mod_cast h2
  linarith


end KcSieveInterior

end
