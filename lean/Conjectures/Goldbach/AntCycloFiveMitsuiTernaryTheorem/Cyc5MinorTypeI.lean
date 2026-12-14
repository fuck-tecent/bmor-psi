import Mathlib
import Conjectures.Goldbach.AntCycloFiveMitsuiTernaryTheorem.Cyc5Arithmetic
import Conjectures.Goldbach.AntCycloFiveMitsuiTernaryTheorem.Cyc5Torus
import Conjectures.Goldbach.AntCycloFiveMitsuiTernaryTheorem.Cyc5Shared
import Conjectures.Goldbach.AntCycloFiveMitsuiTernaryTheorem.Cyc5Vaughan
import Conjectures.Goldbach.AntCycloFiveMitsuiTernaryTheorem.Cyc5Spacing
import Conjectures.Goldbach.AntCycloFiveMitsuiTernaryTheorem.Cyc5SliceBounds

/-!
# Uniform Minor-Arc Bounds for Type Ia and Type Ib Sums

Using the 1D minor-arc dichotomy (`Q1 < q ≤ T`, `distToInt(t_j - a/q) ≤ 1/(q*T)`):
* Small `d` (`N(d) ≤ Q0 = ⌊(log N)^24⌋₊`): algebraic adjugate frequency bound
* Medium/Large `d` (`Q0 < N(d) ≤ U^2`): dyadic shells + 1D Vinogradov spacing along `d.cj`
* Unified bound `‖vaughan_TypeIa z t‖ + ‖vaughan_TypeIb z t‖ ≪ N / (log N)^4`.
-/

namespace Cyc5Mitsui

open Complex Real Finset

/-! ### Section 1: Asymptotic Large-Norm Hypothesis and Basic Cutoffs -/

/-- Uniform large-norm hypothesis driving all minor-arc polylog-vs-power inequalities. -/
def MinLargeN (z : Cyc5) : Prop :=
  10 ^ 8 ≤ cyc5Norm z ∧
  (Real.log (cyc5Norm z : ℝ)) ^ 120 ≤ (cyc5Norm z : ℝ) ^ (1 / 24 : ℝ)

/-- Existence of an explicit threshold `N_0 ≥ 10^8` above which `MinLargeN z` always holds. -/
lemma min_exists_largeN :
    ∃ N0 : ℕ, 10 ^ 8 ≤ N0 ∧ ∀ z : Cyc5, N0 ≤ cyc5Norm z → MinLargeN z := by
  have ho := isLittleO_log_rpow_atTop (show (0 : ℝ) < (1 / 2880 : ℝ) by norm_num)
  have hev : ∀ᶠ x : ℝ in Filter.atTop, Real.log x ≤ x ^ (1 / 2880 : ℝ) := by
    have h1 := ho.bound (show (0 : ℝ) < 1 by norm_num)
    filter_upwards [h1, Filter.eventually_ge_atTop (1 : ℝ)] with x hx hx1
    rw [one_mul, Real.norm_of_nonneg (Real.log_nonneg hx1),
      Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)] at hx
    exact hx
  rw [Filter.eventually_atTop] at hev
  rcases hev with ⟨X0, hX0⟩
  refine ⟨max (10 ^ 8) (Nat.ceil (max X0 1)), le_max_left _ _, fun z hz => ?_⟩
  have h108 : 10 ^ 8 ≤ cyc5Norm z := (le_max_left _ _).trans hz
  refine ⟨h108, ?_⟩
  have hXle : X0 ≤ (cyc5Norm z : ℝ) := by
    calc X0 ≤ max X0 1 := le_max_left _ _
      _ ≤ (Nat.ceil (max X0 1) : ℝ) := Nat.le_ceil _
      _ ≤ (cyc5Norm z : ℝ) := by exact_mod_cast (le_max_right (10 ^ 8) _).trans hz
  have hlog_le : Real.log (cyc5Norm z : ℝ) ≤ (cyc5Norm z : ℝ) ^ (1 / 2880 : ℝ) := hX0 _ hXle
  have hlog_nonneg : 0 ≤ Real.log (cyc5Norm z : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ cyc5Norm z))
  have hNnonneg : (0 : ℝ) ≤ (cyc5Norm z : ℝ) := Nat.cast_nonneg _
  calc (Real.log (cyc5Norm z : ℝ)) ^ 120
      ≤ ((cyc5Norm z : ℝ) ^ (1 / 2880 : ℝ)) ^ 120 := pow_le_pow_left₀ hlog_nonneg hlog_le 120
    _ = (cyc5Norm z : ℝ) ^ (1 / 24 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hNnonneg]; norm_num

/-- Small-`d` cutoff `Q0 = ⌊(log N)^24⌋₊`. -/
noncomputable def min_Q0 (z : Cyc5) : ℕ :=
  ⌊(Real.log (cyc5Norm z : ℝ)) ^ 24⌋₊

lemma min_log_ge_18 {z : Cyc5} (hN : 10 ^ 8 ≤ cyc5Norm z) :
    (18 : ℝ) ≤ Real.log (cyc5Norm z : ℝ) := by
  have hexp : Real.exp 18 < (10 ^ 8 : ℝ) := by
    have he : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
    have h18 : Real.exp 18 = (Real.exp 1) ^ 18 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h18]
    have hpow : (Real.exp 1) ^ 18 < (2.72 : ℝ) ^ 18 :=
      pow_lt_pow_left₀ he (Real.exp_pos 1).le (by decide)
    norm_num at hpow ⊢; linarith
  have hlt : Real.exp 18 < (cyc5Norm z : ℝ) := hexp.trans_le (by exact_mod_cast hN)
  have := Real.log_lt_log (Real.exp_pos 18) hlt
  rw [Real.log_exp] at this
  exact this.le

lemma min_largeN_params {z : Cyc5} (hL : MinLargeN z) :
    2 ≤ min_Q0 z ∧
    2 ≤ min_Q1 z ∧
    min_Q0 z < min_Q1 z ∧
    (Real.log (cyc5Norm z : ℝ)) ^ 24 / 2 ≤ (min_Q0 z : ℝ) ∧
    (min_Q0 z : ℝ) ≤ (Real.log (cyc5Norm z : ℝ)) ^ 24 ∧
    (Real.log (cyc5Norm z : ℝ)) ^ 30 / 2 ≤ (min_Q1 z : ℝ) ∧
    (min_Q1 z : ℝ) ≤ (Real.log (cyc5Norm z : ℝ)) ^ 30 ∧
    2 * (min_Q1 z : ℝ) ≤ (cyc5Norm z : ℝ) ^ (1 / 4 : ℝ) ∧
    2 * (min_Q0 z : ℝ) ≤ (min_T z : ℝ) ∧
    (min_T z : ℝ) ≤ (cyc5Norm z : ℝ) ^ (1 / 4 : ℝ) / (min_Q1 z : ℝ) := by
  have hN := hL.1
  have hpow := hL.2
  set L := Real.log (cyc5Norm z : ℝ)
  set N := (cyc5Norm z : ℝ)
  have hL18 : 18 ≤ L := min_log_ge_18 hN
  have hNpos : 0 < N := by
    change (0 : ℝ) < (cyc5Norm z : ℝ)
    exact_mod_cast (by omega : 0 < cyc5Norm z)
  have hL24_ge : (10 : ℝ) ≤ L ^ 24 := by
    have : (18 : ℝ) ^ 24 ≤ L ^ 24 := pow_le_pow_left₀ (by norm_num) hL18 24
    norm_num at this; linarith
  have hL30_ge : (10 : ℝ) ≤ L ^ 30 := by
    have : (18 : ℝ) ^ 30 ≤ L ^ 30 := pow_le_pow_left₀ (by norm_num) hL18 30
    norm_num at this; linarith
  have hQ0_le : (min_Q0 z : ℝ) ≤ L ^ 24 := Nat.floor_le (by positivity)
  have hQ0_lt : L ^ 24 < (min_Q0 z : ℝ) + 1 := Nat.lt_floor_add_one _
  have hQ0_half : L ^ 24 / 2 ≤ (min_Q0 z : ℝ) := by linarith
  have hQ0_ge2 : 2 ≤ min_Q0 z := by
    have : (2 : ℝ) ≤ (min_Q0 z : ℝ) := by linarith
    exact_mod_cast this
  have hQ1_le : (min_Q1 z : ℝ) ≤ L ^ 30 := Nat.floor_le (by positivity)
  have hQ1_lt : L ^ 30 < (min_Q1 z : ℝ) + 1 := Nat.lt_floor_add_one _
  have hQ1_half : L ^ 30 / 2 ≤ (min_Q1 z : ℝ) := by linarith
  have hQ1_ge2 : 2 ≤ min_Q1 z := by
    have : (2 : ℝ) ≤ (min_Q1 z : ℝ) := by linarith
    exact_mod_cast this
  have hQ0_lt_Q1 : min_Q0 z < min_Q1 z := by
    have h1 : L ^ 24 * 100 ≤ L ^ 30 := by
      have h6 : (100 : ℝ) ≤ L ^ 6 := by
        have : (18 : ℝ) ^ 6 ≤ L ^ 6 := pow_le_pow_left₀ (by norm_num) hL18 6
        norm_num at this; linarith
      calc L ^ 24 * 100 ≤ L ^ 24 * L ^ 6 := mul_le_mul_of_nonneg_left h6 (by positivity)
        _ = L ^ 30 := by ring
    have : (min_Q0 z : ℝ) < (min_Q1 z : ℝ) := by linarith
    exact_mod_cast this
  have hL30_le_N24 : L ^ 30 ≤ N ^ (1 / 24 : ℝ) := by
    have h1 : L ^ 30 ≤ L ^ 120 := pow_le_pow_right₀ (by linarith) (by decide)
    exact h1.trans hpow
  have hL24_le_N24 : L ^ 24 ≤ N ^ (1 / 24 : ℝ) := by
    have h1 : L ^ 24 ≤ L ^ 120 := pow_le_pow_right₀ (by linarith) (by decide)
    exact h1.trans hpow
  have hN16_ge : (10 : ℝ) ≤ N ^ (1 / 6 : ℝ) := by
    have hpow6 : (N ^ (1 / 6 : ℝ)) ^ 6 = N := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]; norm_num
    have h1 : (10 : ℝ) ^ 6 ≤ (N ^ (1 / 6 : ℝ)) ^ 6 := by
      rw [hpow6]
      change (10 : ℝ) ^ 6 ≤ (cyc5Norm z : ℝ)
      exact_mod_cast (by omega : 10 ^ 6 ≤ cyc5Norm z)
    exact le_of_pow_le_pow_left₀ (by decide : 6 ≠ 0) (by positivity) h1
  have hN524 : N ^ (1 / 4 : ℝ) = N ^ (1 / 24 : ℝ) * N ^ (1 / 24 : ℝ) * N ^ (1 / 6 : ℝ) := by
    rw [← Real.rpow_add hNpos, ← Real.rpow_add hNpos]; congr 1; norm_num
  have hN24_ge1 : (1 : ℝ) ≤ N ^ (1 / 24 : ℝ) := by
    have h1N : (1 : ℝ) ≤ N := by
      change (1 : ℝ) ≤ (cyc5Norm z : ℝ); exact_mod_cast (by omega : 1 ≤ cyc5Norm z)
    exact Real.one_le_rpow h1N (by norm_num)
  have h2Q1_le : 2 * (min_Q1 z : ℝ) ≤ N ^ (1 / 4 : ℝ) := by
    rw [hN524]
    have hprod1 : N ^ (1 / 24 : ℝ) ≤ N ^ (1 / 24 : ℝ) * N ^ (1 / 24 : ℝ) := by
      simpa using mul_le_mul_of_nonneg_left hN24_ge1 (by positivity : (0 : ℝ) ≤ N ^ (1 / 24 : ℝ))
    have hprod : N ^ (1 / 24 : ℝ) * 10 ≤ N ^ (1 / 24 : ℝ) * N ^ (1 / 24 : ℝ) * N ^ (1 / 6 : ℝ) :=
      mul_le_mul hprod1 hN16_ge (by norm_num) (by positivity)
    linarith
  have hQ1pos : (0 : ℝ) < (min_Q1 z : ℝ) := by exact_mod_cast (by omega : 0 < min_Q1 z)
  have hT_le : (min_T z : ℝ) ≤ N ^ (1 / 4 : ℝ) / (min_Q1 z : ℝ) :=
    Nat.floor_le (by positivity)
  have hT_ge : N ^ (1 / 4 : ℝ) / (2 * (min_Q1 z : ℝ)) ≤ (min_T z : ℝ) := by
    have hlt : N ^ (1 / 4 : ℝ) / (min_Q1 z : ℝ) < (min_T z : ℝ) + 1 := Nat.lt_floor_add_one _
    have h2 : (2 : ℝ) ≤ N ^ (1 / 4 : ℝ) / (min_Q1 z : ℝ) := by
      rw [le_div_iff₀ hQ1pos]; linarith
    have hdiv2 : N ^ (1 / 4 : ℝ) / (2 * (min_Q1 z : ℝ)) = (N ^ (1 / 4 : ℝ) / (min_Q1 z : ℝ)) / 2 := by ring
    rw [hdiv2]; linarith
  have h2Q0_le_T : 2 * (min_Q0 z : ℝ) ≤ (min_T z : ℝ) := by
    have h1 : 2 * (min_Q0 z : ℝ) ≤ N ^ (1 / 4 : ℝ) / (2 * (min_Q1 z : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      rw [hN524]
      have hmul : (2 * (min_Q0 z : ℝ)) * (2 * (min_Q1 z : ℝ)) ≤ 4 * (N ^ (1 / 24 : ℝ) * N ^ (1 / 24 : ℝ)) := by
        have h1' : (min_Q0 z : ℝ) * (min_Q1 z : ℝ) ≤ N ^ (1 / 24 : ℝ) * N ^ (1 / 24 : ℝ) :=
          mul_le_mul (hQ0_le.trans hL24_le_N24) (hQ1_le.trans hL30_le_N24) (Nat.cast_nonneg _) (by positivity)
        linarith
      have h4_10 : 4 * (N ^ (1 / 24 : ℝ) * N ^ (1 / 24 : ℝ)) ≤
          N ^ (1 / 24 : ℝ) * N ^ (1 / 24 : ℝ) * N ^ (1 / 6 : ℝ) := by
        have h4 : (4 : ℝ) ≤ N ^ (1 / 6 : ℝ) := by linarith
        calc 4 * (N ^ (1 / 24 : ℝ) * N ^ (1 / 24 : ℝ))
            = (N ^ (1 / 24 : ℝ) * N ^ (1 / 24 : ℝ)) * 4 := by ring
          _ ≤ (N ^ (1 / 24 : ℝ) * N ^ (1 / 24 : ℝ)) * N ^ (1 / 6 : ℝ) :=
              mul_le_mul_of_nonneg_left h4 (by positivity)
      exact hmul.trans h4_10
    exact h1.trans hT_ge
  exact ⟨hQ0_ge2, hQ1_ge2, hQ0_lt_Q1, hQ0_half, hQ0_le, hQ1_half, hQ1_le, h2Q1_le, h2Q0_le_T, hT_le⟩

/-! ### Section 2: Unified Type I Inner Term and Small-`d` Bound -/

/-- Single coordinate-`r` slice bound for multiplier `d`. -/
noncomputable def min_typeI_term (z : Cyc5) (t0 t1 t2 t3 : ℝ) (d : Cyc5) (r : Fin 4) : ℝ :=
  ((2 * min_multRadius z d + 1 : ℕ) : ℝ) ^ 3 *
    min_geoBound ((2 * min_multRadius z d + 1 : ℕ) : ℝ) (min_freq t0 t1 t2 t3 d r)

/-- Minimum of the four coordinate-slice bounds for multiplier `d`. -/
noncomputable def min_typeI_best (z : Cyc5) (t0 t1 t2 t3 : ℝ) (d : Cyc5) : ℝ :=
  min (min (min_typeI_term z t0 t1 t2 t3 d 0) (min_typeI_term z t0 t1 t2 t3 d 1))
      (min (min_typeI_term z t0 t1 t2 t3 d 2) (min_typeI_term z t0 t1 t2 t3 d 3))

lemma min_typeI_best_le (z : Cyc5) (t0 t1 t2 t3 : ℝ) (d : Cyc5) (r : Fin 4) :
    min_typeI_best z t0 t1 t2 t3 d ≤ min_typeI_term z t0 t1 t2 t3 d r := by
  unfold min_typeI_best
  fin_cases r
  · exact (min_le_left _ _).trans (min_le_left _ _)
  · exact (min_le_left _ _).trans (min_le_right _ _)
  · exact (min_le_right _ _).trans (min_le_left _ _)
  · exact (min_le_right _ _).trans (min_le_right _ _)

lemma min_typeI_best_nonneg (z : Cyc5) (t0 t1 t2 t3 : ℝ) (d : Cyc5) :
    0 ≤ min_typeI_best z t0 t1 t2 t3 d := by
  have hterm : ∀ r : Fin 4, 0 ≤ min_typeI_term z t0 t1 t2 t3 d r := fun r =>
    mul_nonneg (pow_nonneg (Nat.cast_nonneg _) 3) (min_geoBound_nonneg (Nat.cast_nonneg _) _)
  unfold min_typeI_best
  exact le_min (le_min (hterm 0) (hterm 1)) (le_min (hterm 2) (hterm 3))

lemma min_multRadius_side_le {z d : Cyc5} (hd : IsPrimary d) (hdN : cyc5Norm d ≤ cyc5Norm z) :
    ((2 * min_multRadius z d + 1 : ℕ) : ℝ) ≤
      9 * ((cyc5Norm z : ℝ) / (cyc5Norm d : ℝ)) ^ (1 / 4 : ℝ) := by
  have hdpos : (0 : ℝ) < (cyc5Norm d : ℝ) := by exact_mod_cast cyc5Norm_pos hd.1
  have hR_ge1 : (1 : ℝ) ≤ ((cyc5Norm z : ℝ) / (cyc5Norm d : ℝ)) ^ (1 / 4 : ℝ) := by
    apply Real.one_le_rpow _ (by norm_num)
    rw [one_le_div hdpos]; exact_mod_cast hdN
  have hceil : (min_multRadius z d : ℝ) ≤ 3 * ((cyc5Norm z : ℝ) / (cyc5Norm d : ℝ)) ^ (1 / 4 : ℝ) + 1 :=
    (Nat.ceil_lt_add_one (by positivity)).le
  push_cast; linarith

/-- Small-`d` (`N(d) ≤ Q0`) Type I sum bound via the algebraic adjugate. -/
lemma min_typeI_small_d_bound {z : Cyc5} (hL : MinLargeN z)
    {t0 t1 t2 t3 : ℝ} {j : Fin 4} {a q : ℕ}
    (hq_gt : min_Q1 z < q) (hq_le : q ≤ min_T z) (hcop : Nat.gcd a q = 1)
    (happrox : distToInt (min_coord4 j t0 t1 t2 t3 - (a : ℝ) / (q : ℝ)) ≤
      1 / ((q : ℝ) * (min_T z : ℝ))) :
    ∑ d ∈ cPrimaryBall (min_Q0 z), min_typeI_best z t0 t1 t2 t3 d ≤
      200000000 * (cyc5Norm z : ℝ) / (Real.log (cyc5Norm z : ℝ)) ^ 6 := by
  obtain ⟨_, hQ1_2, hQ0_lt_Q1, _, hQ0_le, hQ1_half, _, _, h2Q0_le_T, hT_le⟩ := min_largeN_params hL
  have hN := hL.1
  have hNpos : (0 : ℝ) < (cyc5Norm z : ℝ) := by exact_mod_cast (by omega : 0 < cyc5Norm z)
  have hq_ge1 : 1 ≤ q := by omega
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_ge1
  have hTpos : (0 : ℝ) < (min_T z : ℝ) := by exact_mod_cast (by omega : 0 < min_T z)
  have hQ1pos : (0 : ℝ) < (min_Q1 z : ℝ) := by exact_mod_cast (by omega : 0 < min_Q1 z)
  have hLpos : 0 < Real.log (cyc5Norm z : ℝ) := by linarith [min_log_ge_18 hL.1]
  -- Pointwise bound for every d ∈ cPrimaryBall Q0
  have hpt : ∀ d ∈ cPrimaryBall (min_Q0 z),
      min_typeI_best z t0 t1 t2 t3 d ≤ 8748 * (cyc5Norm z : ℝ) ^ (3 / 4 : ℝ) * (q : ℝ) := by
    intro d hd
    rw [mem_cPrimaryBall] at hd
    have hd_pos_nat : 1 ≤ cyc5Norm d := cyc5Norm_pos hd.1.1
    have hd_lt_q : cyc5Norm d < q := by omega
    have hndvd : ¬ q ∣ (cyc5Norm d * a) := by
      intro hdiv
      have hcop' : Nat.Coprime q a := by rw [Nat.Coprime, Nat.gcd_comm]; exact hcop
      have hqd : q ∣ cyc5Norm d := hcop'.dvd_of_dvd_mul_right hdiv
      have := Nat.le_of_dvd (by omega) hqd
      omega
    have hrat_ge : (1 : ℝ) / (q : ℝ) ≤ distToInt (((cyc5Norm d * a : ℕ) : ℝ) / (q : ℝ)) :=
      min_distToInt_rat_ge hq_ge1 hndvd
    have hdist_mul : (1 : ℝ) / (2 * (q : ℝ)) ≤
        distToInt ((cyc5Norm d : ℝ) * min_coord4 j t0 t1 t2 t3) := by
      have hsplit : (cyc5Norm d : ℝ) * min_coord4 j t0 t1 t2 t3 =
          ((cyc5Norm d * a : ℕ) : ℝ) / (q : ℝ) +
          (cyc5Norm d : ℝ) * (min_coord4 j t0 t1 t2 t3 - (a : ℝ) / (q : ℝ)) := by
        push_cast; ring
      rw [hsplit]
      have hge := min_distToInt_add_ge (((cyc5Norm d * a : ℕ) : ℝ) / (q : ℝ))
        ((cyc5Norm d : ℝ) * (min_coord4 j t0 t1 t2 t3 - (a : ℝ) / (q : ℝ)))
      have herr : distToInt ((cyc5Norm d : ℝ) * (min_coord4 j t0 t1 t2 t3 - (a : ℝ) / (q : ℝ))) ≤
          (1 : ℝ) / (2 * (q : ℝ)) := by
        calc distToInt ((cyc5Norm d : ℝ) * (min_coord4 j t0 t1 t2 t3 - (a : ℝ) / (q : ℝ)))
            ≤ (cyc5Norm d : ℝ) * distToInt (min_coord4 j t0 t1 t2 t3 - (a : ℝ) / (q : ℝ)) :=
              min_distToInt_nat_mul_le _ _
          _ ≤ (min_Q0 z : ℝ) * (1 / ((q : ℝ) * (min_T z : ℝ))) :=
              mul_le_mul (by exact_mod_cast hd.2) happrox (distToInt_nonneg _) (Nat.cast_nonneg _)
          _ ≤ ((min_T z : ℝ) / 2) * (1 / ((q : ℝ) * (min_T z : ℝ))) := by
              refine mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          _ = 1 / (2 * (q : ℝ)) := by field_simp
      have hhalf : (1 : ℝ) / (q : ℝ) - 1 / (2 * (q : ℝ)) = 1 / (2 * (q : ℝ)) := by ring
      linarith
    obtain ⟨r, hr⟩ := min_adjugate_freq_lower hd.1 j t0 t1 t2 t3
    have hdpos : (0 : ℝ) < (cyc5Norm d : ℝ) := by exact_mod_cast hd_pos_nat
    have hd34_pos : 0 < (cyc5Norm d : ℝ) ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos hdpos _
    have hfreq_ge : 1 / (24 * (q : ℝ) * (cyc5Norm d : ℝ) ^ (3 / 4 : ℝ)) ≤
        distToInt (min_freq t0 t1 t2 t3 d r) := by
      rw [div_le_iff₀ (by positivity)]
      have h1 : 1 / (2 * (q : ℝ)) ≤ 12 * (cyc5Norm d : ℝ) ^ (3 / 4 : ℝ) * distToInt (min_freq t0 t1 t2 t3 d r) :=
        hdist_mul.trans hr
      have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 2 * (q : ℝ) by positivity)
      calc (1 : ℝ) = 2 * (q : ℝ) * (1 / (2 * (q : ℝ))) := by field_simp
        _ ≤ 2 * (q : ℝ) * (12 * (cyc5Norm d : ℝ) ^ (3 / 4 : ℝ) * distToInt (min_freq t0 t1 t2 t3 d r)) := h2
        _ = distToInt (min_freq t0 t1 t2 t3 d r) * (24 * (q : ℝ) * (cyc5Norm d : ℝ) ^ (3 / 4 : ℝ)) := by ring
    have hgeo : min_geoBound ((2 * min_multRadius z d + 1 : ℕ) : ℝ) (min_freq t0 t1 t2 t3 d r) ≤
        12 * (q : ℝ) * (cyc5Norm d : ℝ) ^ (3 / 4 : ℝ) := by
      have h1 := min_geoBound_le_of_dist_ge (H := ((2 * min_multRadius z d + 1 : ℕ) : ℝ))
        (by positivity) hfreq_ge
      have heq : 1 / (2 * (1 / (24 * (q : ℝ) * (cyc5Norm d : ℝ) ^ (3 / 4 : ℝ)))) =
          12 * (q : ℝ) * (cyc5Norm d : ℝ) ^ (3 / 4 : ℝ) := by field_simp; ring
      exact h1.trans_eq heq
    have hdN : cyc5Norm d ≤ cyc5Norm z := by
      have h1 : (cyc5Norm d : ℝ) ≤ (cyc5Norm z : ℝ) := by
        have hQ0_le_N : (min_Q0 z : ℝ) ≤ (cyc5Norm z : ℝ) := by
          calc (min_Q0 z : ℝ) ≤ (Real.log (cyc5Norm z : ℝ)) ^ 24 := hQ0_le
            _ ≤ (Real.log (cyc5Norm z : ℝ)) ^ 120 := pow_le_pow_right₀ (by linarith [min_log_ge_18 hL.1]) (by decide)
            _ ≤ (cyc5Norm z : ℝ) ^ (1 / 24 : ℝ) := hL.2
            _ ≤ (cyc5Norm z : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ cyc5Norm z)) (by norm_num)
            _ = (cyc5Norm z : ℝ) := Real.rpow_one _
        exact (by exact_mod_cast hd.2 : (cyc5Norm d : ℝ) ≤ (min_Q0 z : ℝ)).trans hQ0_le_N
      exact_mod_cast h1
    have hside := min_multRadius_side_le hd.1 hdN
    have hside3 : ((2 * min_multRadius z d + 1 : ℕ) : ℝ) ^ 3 ≤
        729 * (cyc5Norm z : ℝ) ^ (3 / 4 : ℝ) / (cyc5Norm d : ℝ) ^ (3 / 4 : ℝ) := by
      have h1 := pow_le_pow_left₀ (Nat.cast_nonneg _) hside 3
      rw [mul_pow] at h1
      have h3 : (((cyc5Norm z : ℝ) / (cyc5Norm d : ℝ)) ^ (1 / 4 : ℝ)) ^ 3 =
          (cyc5Norm z : ℝ) ^ (3 / 4 : ℝ) / (cyc5Norm d : ℝ) ^ (3 / 4 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), Real.div_rpow hNpos.le hdpos.le]
        norm_num
      rw [h3] at h1
      calc ((2 * min_multRadius z d + 1 : ℕ) : ℝ) ^ 3
          ≤ 9 ^ 3 * ((cyc5Norm z : ℝ) ^ (3 / 4 : ℝ) / (cyc5Norm d : ℝ) ^ (3 / 4 : ℝ)) := h1
        _ = 729 * (cyc5Norm z : ℝ) ^ (3 / 4 : ℝ) / (cyc5Norm d : ℝ) ^ (3 / 4 : ℝ) := by ring
    calc min_typeI_best z t0 t1 t2 t3 d
        ≤ min_typeI_term z t0 t1 t2 t3 d r := min_typeI_best_le z t0 t1 t2 t3 d r
      _ = ((2 * min_multRadius z d + 1 : ℕ) : ℝ) ^ 3 *
            min_geoBound ((2 * min_multRadius z d + 1 : ℕ) : ℝ) (min_freq t0 t1 t2 t3 d r) := rfl
      _ ≤ (729 * (cyc5Norm z : ℝ) ^ (3 / 4 : ℝ) / (cyc5Norm d : ℝ) ^ (3 / 4 : ℝ)) *
            (12 * (q : ℝ) * (cyc5Norm d : ℝ) ^ (3 / 4 : ℝ)) :=
          mul_le_mul hside3 hgeo (min_geoBound_nonneg (Nat.cast_nonneg _) _) (by positivity)
      _ = 8748 * (cyc5Norm z : ℝ) ^ (3 / 4 : ℝ) * (q : ℝ) := by field_simp [hd34_pos.ne']; ring
  -- Sum over d ∈ cPrimaryBall Q0
  have hcard : ((cPrimaryBall (min_Q0 z)).card : ℝ) ≤ 10000 * (Real.log (cyc5Norm z : ℝ)) ^ 24 :=
    (vaughan_card_cPrimaryBall_le _).trans (by linarith)
  have hNq : (cyc5Norm z : ℝ) ^ (3 / 4 : ℝ) * (q : ℝ) ≤
      2 * (cyc5Norm z : ℝ) / (Real.log (cyc5Norm z : ℝ)) ^ 30 := by
    have hq_bd : (q : ℝ) ≤ (cyc5Norm z : ℝ) ^ (1 / 4 : ℝ) / (min_Q1 z : ℝ) :=
      (by exact_mod_cast hq_le : (q : ℝ) ≤ (min_T z : ℝ)).trans hT_le
    have hprod : (cyc5Norm z : ℝ) ^ (3 / 4 : ℝ) * (cyc5Norm z : ℝ) ^ (1 / 4 : ℝ) = (cyc5Norm z : ℝ) := by
      rw [← Real.rpow_add hNpos]; norm_num
    calc (cyc5Norm z : ℝ) ^ (3 / 4 : ℝ) * (q : ℝ)
        ≤ (cyc5Norm z : ℝ) ^ (3 / 4 : ℝ) * ((cyc5Norm z : ℝ) ^ (1 / 4 : ℝ) / (min_Q1 z : ℝ)) :=
          mul_le_mul_of_nonneg_left hq_bd (by positivity)
      _ = (cyc5Norm z : ℝ) / (min_Q1 z : ℝ) := by rw [← mul_div_assoc, hprod]
      _ ≤ (cyc5Norm z : ℝ) / ((Real.log (cyc5Norm z : ℝ)) ^ 30 / 2) :=
          div_le_div_of_nonneg_left hNpos.le (by positivity) hQ1_half
      _ = 2 * (cyc5Norm z : ℝ) / (Real.log (cyc5Norm z : ℝ)) ^ 30 := by ring
  calc ∑ d ∈ cPrimaryBall (min_Q0 z), min_typeI_best z t0 t1 t2 t3 d
      ≤ ∑ _d ∈ cPrimaryBall (min_Q0 z), (8748 * (cyc5Norm z : ℝ) ^ (3 / 4 : ℝ) * (q : ℝ)) :=
        Finset.sum_le_sum hpt
    _ = ((cPrimaryBall (min_Q0 z)).card : ℝ) * (8748 * ((cyc5Norm z : ℝ) ^ (3 / 4 : ℝ) * (q : ℝ))) := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ (10000 * (Real.log (cyc5Norm z : ℝ)) ^ 24) *
          (8748 * (2 * (cyc5Norm z : ℝ) / (Real.log (cyc5Norm z : ℝ)) ^ 30)) :=
        mul_le_mul hcard (mul_le_mul_of_nonneg_left hNq (by norm_num)) (by positivity) (by positivity)
    _ = 174960000 * (cyc5Norm z : ℝ) / (Real.log (cyc5Norm z : ℝ)) ^ 6 := by
        field_simp [hLpos.ne']; ring
    _ ≤ 200000000 * (cyc5Norm z : ℝ) / (Real.log (cyc5Norm z : ℝ)) ^ 6 := by
        gcongr; norm_num

/-! ### Section 3: Medium/Large-`d` Dyadic Shell Bound via 1D Vinogradov Spacing -/

set_option maxHeartbeats 400000 in
/-- Single dyadic shell `D < N(d) ≤ 2 D` bound (`Q0 ≤ D ≤ N^(2/3)`). -/
lemma min_typeI_shell_bound {z : Cyc5} (hL : MinLargeN z)
    {D : ℕ} (hD_lo : min_Q0 z ≤ D) (hD_hi : (D : ℝ) ≤ (cyc5Norm z : ℝ) ^ (2 / 3 : ℝ))
    {t0 t1 t2 t3 : ℝ} {j : Fin 4} {a q : ℕ}
    (hq_gt : min_Q1 z < q) (hq_le : q ≤ min_T z) (hcop : Nat.gcd a q = 1)
    (happrox : distToInt (min_coord4 j t0 t1 t2 t3 - (a : ℝ) / (q : ℝ)) ≤
      1 / ((q : ℝ) * (min_T z : ℝ))) :
    ∑ d ∈ (cPrimaryBall (2 * D)).filter (fun d => D < cyc5Norm d),
        min_typeI_best z t0 t1 t2 t3 d ≤
      20000000000 * (cyc5Norm z : ℝ) / (Real.log (cyc5Norm z : ℝ)) ^ 6 := by
  classical
  obtain ⟨hQ0_2, hQ1_2, _, hQ0_half, _, hQ1_half, _, _, _, hT_le⟩ := min_largeN_params hL
  have hN := hL.1
  have hNpos : (0 : ℝ) < (cyc5Norm z : ℝ) := by exact_mod_cast (by omega : 0 < cyc5Norm z)
  have hDpos_nat : 1 ≤ D := by omega
  have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hDpos_nat
  have hq_ge1 : 1 ≤ q := by omega
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_ge1
  have hL18 : 18 ≤ Real.log (cyc5Norm z : ℝ) := min_log_ge_18 hL.1
  have hLpos : 0 < Real.log (cyc5Norm z : ℝ) := by linarith
  -- Height H_m = 9 * (N / D)^(1/4), box radius B_m = ⌈3 * (2 D)^(1/4)⌉
  let Hm : ℝ := 9 * ((cyc5Norm z : ℝ) / (D : ℝ)) ^ (1 / 4 : ℝ)
  let Bm : ℕ := Nat.ceil (3 * ((2 * D : ℕ) : ℝ) ^ (1 / 4 : ℝ))
  have hHm_pos : 0 < Hm := by positivity
  have hD_le_N : (D : ℝ) ≤ (cyc5Norm z : ℝ) :=
    hD_hi.trans ((Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ cyc5Norm z)) (by norm_num)).trans_eq (Real.rpow_one _))
  have h2D_le_N : 2 * D ≤ cyc5Norm z := by
    have hN13 : (2 : ℝ) ≤ (cyc5Norm z : ℝ) ^ (1 / 3 : ℝ) := by
      have hpow3 : ((cyc5Norm z : ℝ) ^ (1 / 3 : ℝ)) ^ 3 = (cyc5Norm z : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]; norm_num
      have h1 : (2 : ℝ) ^ 3 ≤ ((cyc5Norm z : ℝ) ^ (1 / 3 : ℝ)) ^ 3 := by
        rw [hpow3]; norm_num; exact_mod_cast (by omega : 8 ≤ cyc5Norm z)
      exact le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (by positivity) h1
    have h2 : (2 * D : ℝ) ≤ (cyc5Norm z : ℝ) := by
      calc (2 * D : ℝ) ≤ 2 * (cyc5Norm z : ℝ) ^ (2 / 3 : ℝ) := by linarith
        _ ≤ (cyc5Norm z : ℝ) ^ (1 / 3 : ℝ) * (cyc5Norm z : ℝ) ^ (2 / 3 : ℝ) :=
          mul_le_mul_of_nonneg_right hN13 (by positivity)
        _ = (cyc5Norm z : ℝ) := by rw [← Real.rpow_add hNpos]; norm_num
    exact_mod_cast h2
  -- Every d in shell lies in min_box4 Bm and has min_typeI_best ≤ Hm^3 * min_geoBound Hm (min_dot4 t d)
  have hsub_box : (cPrimaryBall (2 * D)).filter (fun d => D < cyc5Norm d) ⊆ min_box4 Bm := by
    intro d hd
    rw [Finset.mem_filter, mem_cPrimaryBall] at hd
    rw [min_mem_box4]
    have hc := coord_bound_of_isPrimary hd.1.1
    have hmono : (cyc5Norm d : ℝ) ^ (1 / 4 : ℝ) ≤ ((2 * D : ℕ) : ℝ) ^ (1 / 4 : ℝ) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hd.1.2) (by norm_num)
    have hleB : 3 * (cyc5Norm d : ℝ) ^ (1 / 4 : ℝ) ≤ (Bm : ℝ) :=
      (by linarith : 3 * (cyc5Norm d : ℝ) ^ (1 / 4 : ℝ) ≤ 3 * ((2 * D : ℕ) : ℝ) ^ (1 / 4 : ℝ)).trans (Nat.le_ceil _)
    have hint : ∀ c : ℤ, |(c : ℝ)| ≤ (Bm : ℝ) → -(Bm : ℤ) ≤ c ∧ c ≤ (Bm : ℤ) := by
      intro c habs
      have h1 := (abs_le.mp habs).1
      have h2 := (abs_le.mp habs).2
      exact ⟨by exact_mod_cast (show ((-(Bm : ℤ) : ℤ) : ℝ) ≤ (c : ℝ) by simpa using h1),
             by exact_mod_cast h2⟩
    have hc0 := hint d.c0 (hc.1.trans hleB)
    have hc1 := hint d.c1 (hc.2.1.trans hleB)
    have hc2 := hint d.c2 (hc.2.2.1.trans hleB)
    have hc3 := hint d.c3 (hc.2.2.2.trans hleB)
    exact ⟨hc0.1, hc0.2, hc1.1, hc1.2, hc2.1, hc2.2, hc3.1, hc3.2⟩
  have hpt : ∀ d ∈ (cPrimaryBall (2 * D)).filter (fun d => D < cyc5Norm d),
      min_typeI_best z t0 t1 t2 t3 d ≤ Hm ^ 3 * min_geoBound Hm (min_dot4 t0 t1 t2 t3 d) := by
    intro d hd
    rw [Finset.mem_filter, mem_cPrimaryBall] at hd
    have hdN : cyc5Norm d ≤ cyc5Norm z := hd.1.2.trans h2D_le_N
    have hside : ((2 * min_multRadius z d + 1 : ℕ) : ℝ) ≤ Hm := by
      have h1 := min_multRadius_side_le hd.1.1 hdN
      have hdiv : (cyc5Norm z : ℝ) / (cyc5Norm d : ℝ) ≤ (cyc5Norm z : ℝ) / (D : ℝ) :=
        div_le_div_of_nonneg_left hNpos.le hDpos (by exact_mod_cast hd.2.le)
      have hr : ((cyc5Norm z : ℝ) / (cyc5Norm d : ℝ)) ^ (1 / 4 : ℝ) ≤
          ((cyc5Norm z : ℝ) / (D : ℝ)) ^ (1 / 4 : ℝ) :=
        Real.rpow_le_rpow (by positivity) hdiv (by norm_num)
      calc ((2 * min_multRadius z d + 1 : ℕ) : ℝ) ≤ 9 * ((cyc5Norm z : ℝ) / (cyc5Norm d : ℝ)) ^ (1 / 4 : ℝ) := h1
        _ ≤ Hm := by simp only [Hm]; linarith
    calc min_typeI_best z t0 t1 t2 t3 d
        ≤ min_typeI_term z t0 t1 t2 t3 d 0 := min_typeI_best_le z t0 t1 t2 t3 d 0
      _ = ((2 * min_multRadius z d + 1 : ℕ) : ℝ) ^ 3 *
            min_geoBound ((2 * min_multRadius z d + 1 : ℕ) : ℝ) (min_dot4 t0 t1 t2 t3 d) := by
          simp only [min_typeI_term, min_freq_zero]
      _ ≤ Hm ^ 3 * min_geoBound Hm (min_dot4 t0 t1 t2 t3 d) :=
          mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hside 3)
            (min_geoBound_mono hside _) (min_geoBound_nonneg (Nat.cast_nonneg _) _) (by positivity)
  -- Slice min_box4 Bm along coordinate j and apply 1D Vinogradov spacing
  have happrox_q2 : distToInt (min_coord4 j t0 t1 t2 t3 - (a : ℝ) / (q : ℝ)) ≤ 1 / ((q : ℝ) ^ 2) := by
    refine happrox.trans (one_div_le_one_div_of_le (by positivity) ?_)
    have hqT : (q : ℝ) ≤ (min_T z : ℝ) := by exact_mod_cast hq_le
    nlinarith
  have hbox_sum : ∑ d ∈ min_box4 Bm, min_geoBound Hm (min_dot4 t0 t1 t2 t3 d) ≤
      ((2 * Bm + 1 : ℕ) : ℝ) ^ 3 *
        (5 * ((((2 * Bm + 1 : ℕ) : ℝ) / (q : ℝ)) + 1) * (Hm + (q : ℝ) * Real.log (2 * (q : ℝ)))) := by
    rw [min_sum_box4_slice Bm j]
    let I3 := (Finset.Icc (-(Bm : ℤ)) (Bm : ℤ) ×ˢ Finset.Icc (-(Bm : ℤ)) (Bm : ℤ)) ×ˢ
              Finset.Icc (-(Bm : ℤ)) (Bm : ℤ)
    have hcardI : (Finset.Icc (-(Bm : ℤ)) (Bm : ℤ)).card = 2 * Bm + 1 := by
      rw [Int.card_Icc]; omega
    have hcardI3 : I3.card = (2 * Bm + 1) ^ 3 := by
      simp only [I3, Finset.card_product, hcardI]; ring
    have hline : ∀ p ∈ I3,
        ∑ k ∈ Finset.Icc (-(Bm : ℤ)) (Bm : ℤ),
          min_geoBound Hm (min_dot4 t0 t1 t2 t3 (min_sliceBase j p.1.1 p.1.2 p.2 + k • min_basis j)) ≤
        5 * ((((2 * Bm + 1 : ℕ) : ℝ) / (q : ℝ)) + 1) * (Hm + (q : ℝ) * Real.log (2 * (q : ℝ))) := by
      intro p _
      have harg : ∀ k : ℤ,
          min_dot4 t0 t1 t2 t3 (min_sliceBase j p.1.1 p.1.2 p.2 + k • min_basis j) =
          min_dot4 t0 t1 t2 t3 (min_sliceBase j p.1.1 p.1.2 p.2) +
            (k : ℝ) * min_coord4 j t0 t1 t2 t3 := by
        intro k
        rw [min_dot4_add, min_dot4_zsmul, min_dot4_basis]
      simp_rw [harg]
      have hsp := min_vinogradov_spacing
        (min_dot4 t0 t1 t2 t3 (min_sliceBase j p.1.1 p.1.2 p.2))
        (min_coord4 j t0 t1 t2 t3) (-(Bm : ℤ)) (Bm : ℤ) hq_ge1 hcop happrox_q2 hHm_pos.le
      rw [hcardI] at hsp
      exact hsp
    calc ∑ p ∈ I3, ∑ k ∈ Finset.Icc (-(Bm : ℤ)) (Bm : ℤ),
            min_geoBound Hm (min_dot4 t0 t1 t2 t3 (min_sliceBase j p.1.1 p.1.2 p.2 + k • min_basis j))
        ≤ ∑ _p ∈ I3, (5 * ((((2 * Bm + 1 : ℕ) : ℝ) / (q : ℝ)) + 1) *
            (Hm + (q : ℝ) * Real.log (2 * (q : ℝ)))) := Finset.sum_le_sum hline
      _ = ((2 * Bm + 1 : ℕ) : ℝ) ^ 3 *
            (5 * ((((2 * Bm + 1 : ℕ) : ℝ) / (q : ℝ)) + 1) * (Hm + (q : ℝ) * Real.log (2 * (q : ℝ)))) := by
          rw [Finset.sum_const, nsmul_eq_mul, hcardI3]; push_cast; rfl
  -- Bound the four expanded terms using D ≥ Q0, D ≤ N^(2/3), Q1 < q ≤ N^(1/4)/Q1
  have hLm_le : ((2 * Bm + 1 : ℕ) : ℝ) ≤ 11 * (D : ℝ) ^ (1 / 4 : ℝ) := by
    have h2_14 : (2 : ℝ) ^ (1 / 4 : ℝ) ≤ 1.2 := by
      have h1 : ((2 : ℝ) ^ (1 / 4 : ℝ)) ^ 4 ≤ (1.2 : ℝ) ^ 4 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      exact le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (by norm_num) h1
    have hD4_ge1 : (1 : ℝ) ≤ (D : ℝ) ^ (1 / 4 : ℝ) :=
      Real.one_le_rpow (by exact_mod_cast hDpos_nat) (by norm_num)
    have h2D_rpow : ((2 * D : ℕ) : ℝ) ^ (1 / 4 : ℝ) = (2 : ℝ) ^ (1 / 4 : ℝ) * (D : ℝ) ^ (1 / 4 : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow (by norm_num) hDpos.le]
    have hceil : (Bm : ℝ) ≤ 3 * ((2 * D : ℕ) : ℝ) ^ (1 / 4 : ℝ) + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have hprod : 3 * ((2 * D : ℕ) : ℝ) ^ (1 / 4 : ℝ) ≤ 3.6 * (D : ℝ) ^ (1 / 4 : ℝ) := by
      rw [h2D_rpow]; nlinarith
    push_cast; linarith
  have hHm_eq : Hm = 9 * (cyc5Norm z : ℝ) ^ (1 / 4 : ℝ) / (D : ℝ) ^ (1 / 4 : ℝ) := by
    simp only [Hm, Real.div_rpow hNpos.le hDpos.le]; ring
  have hD4pos : 0 < (D : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hDpos _
  have hHmLm : Hm * ((2 * Bm + 1 : ℕ) : ℝ) ≤ 99 * (cyc5Norm z : ℝ) ^ (1 / 4 : ℝ) := by
    calc Hm * ((2 * Bm + 1 : ℕ) : ℝ)
        ≤ Hm * (11 * (D : ℝ) ^ (1 / 4 : ℝ)) := mul_le_mul_of_nonneg_left hLm_le hHm_pos.le
      _ = 99 * (cyc5Norm z : ℝ) ^ (1 / 4 : ℝ) := by rw [hHm_eq]; field_simp [hD4pos.ne']; ring
  have hHm3Lm3 : Hm ^ 3 * ((2 * Bm + 1 : ℕ) : ℝ) ^ 3 ≤ 99 ^ 3 * (cyc5Norm z : ℝ) ^ (3 / 4 : ℝ) := by
    have hpow3 : ((cyc5Norm z : ℝ) ^ (1 / 4 : ℝ)) ^ 3 = (cyc5Norm z : ℝ) ^ (3 / 4 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]; norm_num
    calc Hm ^ 3 * ((2 * Bm + 1 : ℕ) : ℝ) ^ 3
        = (Hm * ((2 * Bm + 1 : ℕ) : ℝ)) ^ 3 := by ring
      _ ≤ (99 * (cyc5Norm z : ℝ) ^ (1 / 4 : ℝ)) ^ 3 := pow_le_pow_left₀ (by positivity) hHmLm 3
      _ = 99 ^ 3 * ((cyc5Norm z : ℝ) ^ (1 / 4 : ℝ)) ^ 3 := mul_pow _ _ 3
      _ = 99 ^ 3 * (cyc5Norm z : ℝ) ^ (3 / 4 : ℝ) := by rw [hpow3]
  have hlog2q : Real.log (2 * (q : ℝ)) ≤ Real.log (cyc5Norm z : ℝ) := by
    have hq_le_N4 : (q : ℝ) ≤ (cyc5Norm z : ℝ) ^ (1 / 4 : ℝ) := by
      have hQ1_1 : (1 : ℝ) ≤ (min_Q1 z : ℝ) := by exact_mod_cast (by omega : 1 ≤ min_Q1 z)
      calc (q : ℝ) ≤ (min_T z : ℝ) := by exact_mod_cast hq_le
        _ ≤ (cyc5Norm z : ℝ) ^ (1 / 4 : ℝ) / (min_Q1 z : ℝ) := hT_le
        _ ≤ (cyc5Norm z : ℝ) ^ (1 / 4 : ℝ) / 1 := div_le_div_of_nonneg_left (by positivity) zero_lt_one hQ1_1
        _ = (cyc5Norm z : ℝ) ^ (1 / 4 : ℝ) := div_one _
    have h2q_le_N : 2 * (q : ℝ) ≤ (cyc5Norm z : ℝ) := by
      have hN34 : (2 : ℝ) ≤ (cyc5Norm z : ℝ) ^ (3 / 4 : ℝ) := by
        have hpow4 : ((cyc5Norm z : ℝ) ^ (3 / 4 : ℝ)) ^ 4 = (cyc5Norm z : ℝ) ^ 3 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]; norm_num
        have h1 : (2 : ℝ) ^ 4 ≤ ((cyc5Norm z : ℝ) ^ (3 / 4 : ℝ)) ^ 4 := by
          rw [hpow4]
          have h108 : (10 ^ 8 : ℝ) ≤ (cyc5Norm z : ℝ) := by exact_mod_cast hL.1
          have h2 : (16 : ℝ) ≤ (cyc5Norm z : ℝ) := by linarith
          have h3 : (16 : ℝ) ^ 3 ≤ (cyc5Norm z : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) h2 3
          norm_num at h3 ⊢; linarith
        exact le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (by positivity) h1
      calc 2 * (q : ℝ) ≤ (cyc5Norm z : ℝ) ^ (3 / 4 : ℝ) * (cyc5Norm z : ℝ) ^ (1 / 4 : ℝ) :=
            mul_le_mul hN34 hq_le_N4 (Nat.cast_nonneg _) (by positivity)
        _ = (cyc5Norm z : ℝ) := by rw [← Real.rpow_add hNpos]; norm_num
    exact Real.log_le_log (by positivity) h2q_le_N
  -- Bound each of the 4 terms of N^(3/4) * (Lm / q + 1) * (Hm + q * L)
  have hN34_14 : (cyc5Norm z : ℝ) ^ (3 / 4 : ℝ) * (cyc5Norm z : ℝ) ^ (1 / 4 : ℝ) = (cyc5Norm z : ℝ) := by
    rw [← Real.rpow_add hNpos]; norm_num
  have hT1 : (cyc5Norm z : ℝ) ^ (3 / 4 : ℝ) * (((2 * Bm + 1 : ℕ) : ℝ) / (q : ℝ) * Hm) ≤
      198 * (cyc5Norm z : ℝ) / (Real.log (cyc5Norm z : ℝ)) ^ 6 := by
    have hq_ge : (Real.log (cyc5Norm z : ℝ)) ^ 30 / 2 ≤ (q : ℝ) :=
      hQ1_half.trans (by exact_mod_cast hq_gt.le)
    have hL6_le_L30 : (Real.log (cyc5Norm z : ℝ)) ^ 6 ≤ (Real.log (cyc5Norm z : ℝ)) ^ 30 :=
      pow_le_pow_right₀ (by linarith) (by decide)
    calc (cyc5Norm z : ℝ) ^ (3 / 4 : ℝ) * (((2 * Bm + 1 : ℕ) : ℝ) / (q : ℝ) * Hm)
        = (cyc5Norm z : ℝ) ^ (3 / 4 : ℝ) * (Hm * ((2 * Bm + 1 : ℕ) : ℝ)) / (q : ℝ) := by ring
      _ ≤ (cyc5Norm z : ℝ) ^ (3 / 4 : ℝ) * (99 * (cyc5Norm z : ℝ) ^ (1 / 4 : ℝ)) / (q : ℝ) := by gcongr
      _ = 99 * (cyc5Norm z : ℝ) / (q : ℝ) := by rw [← mul_assoc, mul_comm _ (99 : ℝ), mul_assoc, hN34_14]
      _ ≤ 99 * (cyc5Norm z : ℝ) / ((Real.log (cyc5Norm z : ℝ)) ^ 30 / 2) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hq_ge
      _ = 198 * (cyc5Norm z : ℝ) / (Real.log (cyc5Norm z : ℝ)) ^ 30 := by ring
      _ ≤ 198 * (cyc5Norm z : ℝ) / (Real.log (cyc5Norm z : ℝ)) ^ 6 :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hL6_le_L30
  have hT2 : (cyc5Norm z : ℝ) ^ (3 / 4 : ℝ) * (((2 * Bm + 1 : ℕ) : ℝ) * Real.log (cyc5Norm z : ℝ)) ≤
      11 * (cyc5Norm z : ℝ) / (Real.log (cyc5Norm z : ℝ)) ^ 6 := by
    have hD14 : (D : ℝ) ^ (1 / 4 : ℝ) ≤ (cyc5Norm z : ℝ) ^ (1 / 6 : ℝ) := by
      calc (D : ℝ) ^ (1 / 4 : ℝ) ≤ ((cyc5Norm z : ℝ) ^ (2 / 3 : ℝ)) ^ (1 / 4 : ℝ) :=
            Real.rpow_le_rpow hDpos.le hD_hi (by norm_num)
        _ = (cyc5Norm z : ℝ) ^ (1 / 6 : ℝ) := by rw [← Real.rpow_mul hNpos.le]; norm_num
    have hL7_le : (Real.log (cyc5Norm z : ℝ)) ^ 7 ≤ (cyc5Norm z : ℝ) ^ (1 / 12 : ℝ) := by
      have h1 : (Real.log (cyc5Norm z : ℝ)) ^ 7 ≤ (Real.log (cyc5Norm z : ℝ)) ^ 120 :=
        pow_le_pow_right₀ (by linarith) (by decide)
      have h2 : (cyc5Norm z : ℝ) ^ (1 / 24 : ℝ) ≤ (cyc5Norm z : ℝ) ^ (1 / 12 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ cyc5Norm z)) (by norm_num)
      exact h1.trans (hL.2.trans h2)
    have hN1112 : (cyc5Norm z : ℝ) ^ (3 / 4 : ℝ) * (cyc5Norm z : ℝ) ^ (1 / 6 : ℝ) *
        (cyc5Norm z : ℝ) ^ (1 / 12 : ℝ) = (cyc5Norm z : ℝ) := by
      rw [← Real.rpow_add hNpos, ← Real.rpow_add hNpos]; norm_num
    rw [le_div_iff₀ (by positivity)]
    calc (cyc5Norm z : ℝ) ^ (3 / 4 : ℝ) * (((2 * Bm + 1 : ℕ) : ℝ) * Real.log (cyc5Norm z : ℝ)) *
          (Real.log (cyc5Norm z : ℝ)) ^ 6
        ≤ (cyc5Norm z : ℝ) ^ (3 / 4 : ℝ) * ((11 * (cyc5Norm z : ℝ) ^ (1 / 6 : ℝ)) *
            Real.log (cyc5Norm z : ℝ)) * (Real.log (cyc5Norm z : ℝ)) ^ 6 := by
          have h1 : ((2 * Bm + 1 : ℕ) : ℝ) ≤ 11 * (cyc5Norm z : ℝ) ^ (1 / 6 : ℝ) :=
            hLm_le.trans (by linarith)
          gcongr
      _ = 11 * ((cyc5Norm z : ℝ) ^ (3 / 4 : ℝ) * (cyc5Norm z : ℝ) ^ (1 / 6 : ℝ)) *
            (Real.log (cyc5Norm z : ℝ)) ^ 7 := by ring
      _ ≤ 11 * ((cyc5Norm z : ℝ) ^ (3 / 4 : ℝ) * (cyc5Norm z : ℝ) ^ (1 / 6 : ℝ)) *
            (cyc5Norm z : ℝ) ^ (1 / 12 : ℝ) := by gcongr
      _ = 11 * (cyc5Norm z : ℝ) := by rw [mul_assoc, hN1112]
  have hT3 : (cyc5Norm z : ℝ) ^ (3 / 4 : ℝ) * Hm ≤
      18 * (cyc5Norm z : ℝ) / (Real.log (cyc5Norm z : ℝ)) ^ 6 := by
    have hD14_ge : (Real.log (cyc5Norm z : ℝ)) ^ 6 / 2 ≤ (D : ℝ) ^ (1 / 4 : ℝ) := by
      have h1 : (Real.log (cyc5Norm z : ℝ)) ^ 24 / 2 ≤ (D : ℝ) :=
        hQ0_half.trans (by exact_mod_cast hD_lo)
      have hpow4 : ((Real.log (cyc5Norm z : ℝ)) ^ 6 / 2) ^ 4 ≤ ((D : ℝ) ^ (1 / 4 : ℝ)) ^ 4 := by
        have hD4 : ((D : ℝ) ^ (1 / 4 : ℝ)) ^ 4 = (D : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hDpos.le]; norm_num
        rw [hD4]
        have h16 : (Real.log (cyc5Norm z : ℝ)) ^ 24 / 16 ≤ (Real.log (cyc5Norm z : ℝ)) ^ 24 / 2 := by
          have : 0 ≤ (Real.log (cyc5Norm z : ℝ)) ^ 24 := by positivity
          linarith
        calc ((Real.log (cyc5Norm z : ℝ)) ^ 6 / 2) ^ 4 = (Real.log (cyc5Norm z : ℝ)) ^ 24 / 16 := by ring
          _ ≤ (Real.log (cyc5Norm z : ℝ)) ^ 24 / 2 := h16
          _ ≤ (D : ℝ) := h1
      exact le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) hD4pos.le hpow4
    calc (cyc5Norm z : ℝ) ^ (3 / 4 : ℝ) * Hm
        = (cyc5Norm z : ℝ) ^ (3 / 4 : ℝ) * (9 * (cyc5Norm z : ℝ) ^ (1 / 4 : ℝ) / (D : ℝ) ^ (1 / 4 : ℝ)) := by
          rw [hHm_eq]
      _ = 9 * (cyc5Norm z : ℝ) / (D : ℝ) ^ (1 / 4 : ℝ) := by
          rw [← mul_div_assoc]; congr 1; rw [← mul_assoc, mul_comm _ (9 : ℝ), mul_assoc, hN34_14]
      _ ≤ 9 * (cyc5Norm z : ℝ) / ((Real.log (cyc5Norm z : ℝ)) ^ 6 / 2) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hD14_ge
      _ = 18 * (cyc5Norm z : ℝ) / (Real.log (cyc5Norm z : ℝ)) ^ 6 := by ring
  have hT4 : (cyc5Norm z : ℝ) ^ (3 / 4 : ℝ) * ((q : ℝ) * Real.log (cyc5Norm z : ℝ)) ≤
      2 * (cyc5Norm z : ℝ) / (Real.log (cyc5Norm z : ℝ)) ^ 6 := by
    have hq_bd : (q : ℝ) ≤ (cyc5Norm z : ℝ) ^ (1 / 4 : ℝ) / (min_Q1 z : ℝ) :=
      (by exact_mod_cast hq_le : (q : ℝ) ≤ (min_T z : ℝ)).trans hT_le
    have hL6_le_L29 : (Real.log (cyc5Norm z : ℝ)) ^ 6 ≤ (Real.log (cyc5Norm z : ℝ)) ^ 29 :=
      pow_le_pow_right₀ (by linarith) (by decide)
    calc (cyc5Norm z : ℝ) ^ (3 / 4 : ℝ) * ((q : ℝ) * Real.log (cyc5Norm z : ℝ))
        ≤ (cyc5Norm z : ℝ) ^ (3 / 4 : ℝ) * (((cyc5Norm z : ℝ) ^ (1 / 4 : ℝ) / (min_Q1 z : ℝ)) *
            Real.log (cyc5Norm z : ℝ)) := by gcongr
      _ = (cyc5Norm z : ℝ) * Real.log (cyc5Norm z : ℝ) / (min_Q1 z : ℝ) := by
          have : (cyc5Norm z : ℝ) ^ (3 / 4 : ℝ) * ((cyc5Norm z : ℝ) ^ (1 / 4 : ℝ) / (min_Q1 z : ℝ) *
              Real.log (cyc5Norm z : ℝ)) =
            ((cyc5Norm z : ℝ) ^ (3 / 4 : ℝ) * (cyc5Norm z : ℝ) ^ (1 / 4 : ℝ)) *
              Real.log (cyc5Norm z : ℝ) / (min_Q1 z : ℝ) := by ring
          rw [this, hN34_14]
      _ ≤ (cyc5Norm z : ℝ) * Real.log (cyc5Norm z : ℝ) / ((Real.log (cyc5Norm z : ℝ)) ^ 30 / 2) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hQ1_half
      _ = 2 * (cyc5Norm z : ℝ) / (Real.log (cyc5Norm z : ℝ)) ^ 29 := by
          field_simp [hLpos.ne']
      _ ≤ 2 * (cyc5Norm z : ℝ) / (Real.log (cyc5Norm z : ℝ)) ^ 6 :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hL6_le_L29
  have hcomb : (cyc5Norm z : ℝ) ^ (3 / 4 : ℝ) *
      (((((2 * Bm + 1 : ℕ) : ℝ) / (q : ℝ)) + 1) * (Hm + (q : ℝ) * Real.log (2 * (q : ℝ)))) ≤
      229 * (cyc5Norm z : ℝ) / (Real.log (cyc5Norm z : ℝ)) ^ 6 := by
    have hlog_step : Hm + (q : ℝ) * Real.log (2 * (q : ℝ)) ≤ Hm + (q : ℝ) * Real.log (cyc5Norm z : ℝ) := by
      gcongr
    have hexpand : (cyc5Norm z : ℝ) ^ (3 / 4 : ℝ) *
        (((((2 * Bm + 1 : ℕ) : ℝ) / (q : ℝ)) + 1) * (Hm + (q : ℝ) * Real.log (cyc5Norm z : ℝ))) =
        (cyc5Norm z : ℝ) ^ (3 / 4 : ℝ) * (((2 * Bm + 1 : ℕ) : ℝ) / (q : ℝ) * Hm) +
        (cyc5Norm z : ℝ) ^ (3 / 4 : ℝ) * (((2 * Bm + 1 : ℕ) : ℝ) * Real.log (cyc5Norm z : ℝ)) +
        (cyc5Norm z : ℝ) ^ (3 / 4 : ℝ) * Hm +
        (cyc5Norm z : ℝ) ^ (3 / 4 : ℝ) * ((q : ℝ) * Real.log (cyc5Norm z : ℝ)) := by
      field_simp [hqpos.ne']; ring
    calc (cyc5Norm z : ℝ) ^ (3 / 4 : ℝ) *
          (((((2 * Bm + 1 : ℕ) : ℝ) / (q : ℝ)) + 1) * (Hm + (q : ℝ) * Real.log (2 * (q : ℝ))))
        ≤ (cyc5Norm z : ℝ) ^ (3 / 4 : ℝ) *
          (((((2 * Bm + 1 : ℕ) : ℝ) / (q : ℝ)) + 1) * (Hm + (q : ℝ) * Real.log (cyc5Norm z : ℝ))) := by gcongr
      _ = _ := hexpand
      _ ≤ 198 * (cyc5Norm z : ℝ) / (Real.log (cyc5Norm z : ℝ)) ^ 6 +
          11 * (cyc5Norm z : ℝ) / (Real.log (cyc5Norm z : ℝ)) ^ 6 +
          18 * (cyc5Norm z : ℝ) / (Real.log (cyc5Norm z : ℝ)) ^ 6 +
          2 * (cyc5Norm z : ℝ) / (Real.log (cyc5Norm z : ℝ)) ^ 6 := by linarith
      _ = 229 * (cyc5Norm z : ℝ) / (Real.log (cyc5Norm z : ℝ)) ^ 6 := by ring
  calc ∑ d ∈ (cPrimaryBall (2 * D)).filter (fun d => D < cyc5Norm d), min_typeI_best z t0 t1 t2 t3 d
      ≤ ∑ d ∈ (cPrimaryBall (2 * D)).filter (fun d => D < cyc5Norm d),
          Hm ^ 3 * min_geoBound Hm (min_dot4 t0 t1 t2 t3 d) := Finset.sum_le_sum hpt
    _ = Hm ^ 3 * ∑ d ∈ (cPrimaryBall (2 * D)).filter (fun d => D < cyc5Norm d),
          min_geoBound Hm (min_dot4 t0 t1 t2 t3 d) := (Finset.mul_sum _ _ _).symm
    _ ≤ Hm ^ 3 * ∑ d ∈ min_box4 Bm, min_geoBound Hm (min_dot4 t0 t1 t2 t3 d) :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg hsub_box fun _ _ _ => min_geoBound_nonneg hHm_pos.le _)
          (by positivity)
    _ ≤ Hm ^ 3 * (((2 * Bm + 1 : ℕ) : ℝ) ^ 3 *
          (5 * ((((2 * Bm + 1 : ℕ) : ℝ) / (q : ℝ)) + 1) * (Hm + (q : ℝ) * Real.log (2 * (q : ℝ))))) :=
        mul_le_mul_of_nonneg_left hbox_sum (by positivity)
    _ = 5 * (Hm ^ 3 * ((2 * Bm + 1 : ℕ) : ℝ) ^ 3) *
          (((((2 * Bm + 1 : ℕ) : ℝ) / (q : ℝ)) + 1) * (Hm + (q : ℝ) * Real.log (2 * (q : ℝ)))) := by ring
    _ ≤ 5 * (99 ^ 3 * (cyc5Norm z : ℝ) ^ (3 / 4 : ℝ)) *
          (((((2 * Bm + 1 : ℕ) : ℝ) / (q : ℝ)) + 1) * (Hm + (q : ℝ) * Real.log (2 * (q : ℝ)))) := by
        have hfac_nonneg : 0 ≤ ((((2 * Bm + 1 : ℕ) : ℝ) / (q : ℝ)) + 1) *
            (Hm + (q : ℝ) * Real.log (2 * (q : ℝ))) := by
          have hlog2q_nn : 0 ≤ Real.log (2 * (q : ℝ)) := by
            have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_ge1
            exact Real.log_nonneg (by linarith)
          positivity
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hHm3Lm3 (by norm_num)) hfac_nonneg
    _ = 5 * 99 ^ 3 * ((cyc5Norm z : ℝ) ^ (3 / 4 : ℝ) *
          (((((2 * Bm + 1 : ℕ) : ℝ) / (q : ℝ)) + 1) * (Hm + (q : ℝ) * Real.log (2 * (q : ℝ))))) := by ring
    _ ≤ 5 * 99 ^ 3 * (229 * (cyc5Norm z : ℝ) / (Real.log (cyc5Norm z : ℝ)) ^ 6) :=
        mul_le_mul_of_nonneg_left hcomb (by norm_num)
    _ ≤ 20000000000 * (cyc5Norm z : ℝ) / (Real.log (cyc5Norm z : ℝ)) ^ 6 := by
        have heq : 5 * 99 ^ 3 * (229 * (cyc5Norm z : ℝ) / (Real.log (cyc5Norm z : ℝ)) ^ 6) =
            (5 * 99 ^ 3 * 229) * ((cyc5Norm z : ℝ) / (Real.log (cyc5Norm z : ℝ)) ^ 6) := by ring
        rw [heq, mul_div_assoc]
        exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

/-! ### Section 4: Combined Type Ia and Type Ib Minor-Arc Bounds -/

/-- Complete bound on the unified Type I sum over `cPrimaryBall (U * U)`. -/
theorem min_typeI_total_sum_bound {z : Cyc5} (hL : MinLargeN z)
    {t0 t1 t2 t3 : ℝ} {j : Fin 4} {a q : ℕ}
    (hq_gt : min_Q1 z < q) (hq_le : q ≤ min_T z) (hcop : Nat.gcd a q = 1)
    (happrox : distToInt (min_coord4 j t0 t1 t2 t3 - (a : ℝ) / (q : ℝ)) ≤
      1 / ((q : ℝ) * (min_T z : ℝ))) :
    ∑ d ∈ cPrimaryBall (vaughan_param z * vaughan_param z),
        min_typeI_best z t0 t1 t2 t3 d ≤
      100000000000 * (cyc5Norm z : ℝ) / (Real.log (cyc5Norm z : ℝ)) ^ 5 := by
  classical
  obtain ⟨hQ0_2, _, _, _, _, _, _, _, _, _⟩ := min_largeN_params hL
  have hN := hL.1
  let U := vaughan_param z
  let Q0 := min_Q0 z
  have hL18 : 18 ≤ Real.log (cyc5Norm z : ℝ) := min_log_ge_18 hL.1
  have hLpos : 0 < Real.log (cyc5Norm z : ℝ) := by linarith
  have hNpos : (0 : ℝ) < (cyc5Norm z : ℝ) := by exact_mod_cast (by omega : 0 < cyc5Norm z)
  -- Split cPrimaryBall (U * U) into N(d) ≤ Q0 and Q0 < N(d)
  rw [← Finset.sum_filter_add_sum_filter_not (cPrimaryBall (U * U)) (fun d => cyc5Norm d ≤ Q0)]
  have hsmall_sub : (cPrimaryBall (U * U)).filter (fun d => cyc5Norm d ≤ Q0) ⊆ cPrimaryBall Q0 := by
    intro d hd
    rw [Finset.mem_filter, mem_cPrimaryBall] at hd
    exact mem_cPrimaryBall.mpr ⟨hd.1.1, hd.2⟩
  have hsmall : ∑ d ∈ (cPrimaryBall (U * U)).filter (fun d => cyc5Norm d ≤ Q0),
        min_typeI_best z t0 t1 t2 t3 d ≤
      200000000 * (cyc5Norm z : ℝ) / (Real.log (cyc5Norm z : ℝ)) ^ 6 :=
    (Finset.sum_le_sum_of_subset_of_nonneg hsmall_sub fun d _ _ => min_typeI_best_nonneg z t0 t1 t2 t3 d).trans
      (min_typeI_small_d_bound hL hq_gt hq_le hcop happrox)
  -- Dyadic cover for Q0 < N(d) ≤ U * U
  let K := Nat.log 2 (cyc5Norm z)
  let shell : ℕ → Finset Cyc5 := fun m =>
    (cPrimaryBall (2 * (Q0 * 2 ^ m))).filter (fun d => Q0 * 2 ^ m < cyc5Norm d)
  let M_active := (Finset.range (K + 1)).filter (fun m => Q0 * 2 ^ m < U * U)
  have hU2_le : ((U * U : ℕ) : ℝ) ≤ (cyc5Norm z : ℝ) ^ (2 / 3 : ℝ) := by
    have hU_le : (U : ℝ) ≤ (cyc5Norm z : ℝ) ^ (1 / 3 : ℝ) := Nat.floor_le (by positivity)
    calc ((U * U : ℕ) : ℝ) = (U : ℝ) * (U : ℝ) := by push_cast; rfl
      _ ≤ (cyc5Norm z : ℝ) ^ (1 / 3 : ℝ) * (cyc5Norm z : ℝ) ^ (1 / 3 : ℝ) :=
          mul_le_mul hU_le hU_le (Nat.cast_nonneg _) (by positivity)
      _ = (cyc5Norm z : ℝ) ^ (2 / 3 : ℝ) := by rw [← Real.rpow_add hNpos]; norm_num
  have hcover : (cPrimaryBall (U * U)).filter (fun d => ¬ cyc5Norm d ≤ Q0) ⊆
      M_active.biUnion shell := by
    intro d hd
    rw [Finset.mem_filter, mem_cPrimaryBall] at hd
    have hd_gt : Q0 < cyc5Norm d := by omega
    let r := (cyc5Norm d - 1) / Q0
    have hr1 : 1 ≤ r := Nat.div_pos (by omega) (by omega)
    let m := Nat.log 2 r
    have h2m_le : 2 ^ m ≤ r := Nat.pow_log_le_self 2 (by omega)
    have hr_lt : r < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by decide) r
    have hlo : Q0 * 2 ^ m < cyc5Norm d := by
      have h1 : Q0 * 2 ^ m ≤ Q0 * r := Nat.mul_le_mul_left Q0 h2m_le
      have h2 : Q0 * r ≤ cyc5Norm d - 1 := Nat.mul_div_le (cyc5Norm d - 1) Q0
      omega
    have hhi : cyc5Norm d ≤ 2 * (Q0 * 2 ^ m) := by
      have h1 : cyc5Norm d - 1 < Q0 * (r + 1) := by
        have hmod : Q0 * r + (cyc5Norm d - 1) % Q0 = cyc5Norm d - 1 := Nat.div_add_mod (cyc5Norm d - 1) Q0
        have hlt := Nat.mod_lt (cyc5Norm d - 1) (by omega : 0 < Q0)
        nlinarith
      have h2 : r + 1 ≤ 2 ^ (m + 1) := by omega
      have h3 : Q0 * (r + 1) ≤ Q0 * 2 ^ (m + 1) := Nat.mul_le_mul_left Q0 h2
      have h4 : Q0 * 2 ^ (m + 1) = 2 * (Q0 * 2 ^ m) := by rw [pow_succ]; ring
      omega
    have hm_le_K : m ≤ K := by
      have hr_le_N : r ≤ cyc5Norm z := by
        have hU2_nat : U * U ≤ cyc5Norm z := by
          have h1 : ((U * U : ℕ) : ℝ) ≤ (cyc5Norm z : ℝ) :=
            hU2_le.trans ((Real.rpow_le_rpow_of_exponent_le
              (by exact_mod_cast (by omega : 1 ≤ cyc5Norm z)) (by norm_num)).trans_eq (Real.rpow_one _))
          exact_mod_cast h1
        exact (Nat.div_le_self _ _).trans (by omega)
      exact Nat.log_mono_right hr_le_N
    refine Finset.mem_biUnion.mpr ⟨m, ?_, ?_⟩
    · rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨Nat.lt_succ_of_le hm_le_K, lt_of_lt_of_le hlo hd.1.2⟩
    · rw [Finset.mem_filter, mem_cPrimaryBall]
      exact ⟨⟨hd.1.1, hhi⟩, hlo⟩
  have hdisj : Set.PairwiseDisjoint (↑M_active : Set ℕ) shell := by
    intro m1 _ m2 _ hne
    simp only [Function.onFun, Finset.disjoint_left]
    intro d hd1 hd2
    rw [Finset.mem_filter, mem_cPrimaryBall] at hd1 hd2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hpow : 2 * 2 ^ m1 ≤ 2 ^ m2 := by
        calc 2 * 2 ^ m1 = 2 ^ (m1 + 1) := by rw [pow_succ']
          _ ≤ 2 ^ m2 := Nat.pow_le_pow_right (by decide) hlt
      have : 2 * (Q0 * 2 ^ m1) ≤ Q0 * 2 ^ m2 := by nlinarith
      omega
    · have hpow : 2 * 2 ^ m2 ≤ 2 ^ m1 := by
        calc 2 * 2 ^ m2 = 2 ^ (m2 + 1) := by rw [pow_succ']
          _ ≤ 2 ^ m1 := Nat.pow_le_pow_right (by decide) hgt
      have : 2 * (Q0 * 2 ^ m2) ≤ Q0 * 2 ^ m1 := by nlinarith
      omega
  have hlarge : ∑ d ∈ (cPrimaryBall (U * U)).filter (fun d => ¬ cyc5Norm d ≤ Q0),
        min_typeI_best z t0 t1 t2 t3 d ≤
      ((K + 1 : ℕ) : ℝ) * (20000000000 * (cyc5Norm z : ℝ) / (Real.log (cyc5Norm z : ℝ)) ^ 6) := by
    calc ∑ d ∈ (cPrimaryBall (U * U)).filter (fun d => ¬ cyc5Norm d ≤ Q0), min_typeI_best z t0 t1 t2 t3 d
        ≤ ∑ d ∈ M_active.biUnion shell, min_typeI_best z t0 t1 t2 t3 d :=
          Finset.sum_le_sum_of_subset_of_nonneg hcover fun d _ _ => min_typeI_best_nonneg z t0 t1 t2 t3 d
      _ = ∑ m ∈ M_active, ∑ d ∈ shell m, min_typeI_best z t0 t1 t2 t3 d := Finset.sum_biUnion hdisj
      _ ≤ ∑ _m ∈ M_active, (20000000000 * (cyc5Norm z : ℝ) / (Real.log (cyc5Norm z : ℝ)) ^ 6) := by
          refine Finset.sum_le_sum fun m hm => ?_
          rw [Finset.mem_filter] at hm
          have hD_lo : Q0 ≤ Q0 * 2 ^ m := Nat.le_mul_of_pos_right Q0 (by positivity)
          have hD_hi : ((Q0 * 2 ^ m : ℕ) : ℝ) ≤ (cyc5Norm z : ℝ) ^ (2 / 3 : ℝ) :=
            (by exact_mod_cast hm.2.le : ((Q0 * 2 ^ m : ℕ) : ℝ) ≤ ((U * U : ℕ) : ℝ)).trans hU2_le
          exact min_typeI_shell_bound hL hD_lo hD_hi hq_gt hq_le hcop happrox
      _ = (M_active.card : ℝ) * (20000000000 * (cyc5Norm z : ℝ) / (Real.log (cyc5Norm z : ℝ)) ^ 6) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((K + 1 : ℕ) : ℝ) * (20000000000 * (cyc5Norm z : ℝ) / (Real.log (cyc5Norm z : ℝ)) ^ 6) := by
          have hcard : M_active.card ≤ K + 1 :=
            (Finset.card_filter_le _ _).trans_eq (Finset.card_range (K + 1))
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
  have hK1_le : ((K + 1 : ℕ) : ℝ) ≤ 3 * Real.log (cyc5Norm z : ℝ) := by
    have hpow : (2 : ℝ) ^ K ≤ (cyc5Norm z : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega : cyc5Norm z ≠ 0)
    have hlog_le : (K : ℝ) * Real.log 2 ≤ Real.log (cyc5Norm z : ℝ) := by
      rw [← Real.log_pow]; exact Real.log_le_log (by positivity) hpow
    have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by
      have h1 : Real.exp (1 / 2 : ℝ) < 2 := by
        have hsq : Real.exp 1 < 4 := by linarith [Real.exp_one_lt_d9]
        have h2 : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by rw [sq, ← Real.exp_add]; norm_num
        nlinarith [Real.exp_pos (1 / 2 : ℝ)]
      rw [← Real.log_exp (1 / 2 : ℝ)]; exact Real.log_lt_log (Real.exp_pos _) h1
    push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) K]
  have h1 : 200000000 * (cyc5Norm z : ℝ) / (Real.log (cyc5Norm z : ℝ)) ^ 6 ≤
      200000000 * (cyc5Norm z : ℝ) / (Real.log (cyc5Norm z : ℝ)) ^ 5 := by
    have hL5_le : (Real.log (cyc5Norm z : ℝ)) ^ 5 ≤ (Real.log (cyc5Norm z : ℝ)) ^ 6 :=
      pow_le_pow_right₀ (by linarith) (by decide)
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) hL5_le
  have h2 : ((K + 1 : ℕ) : ℝ) * (20000000000 * (cyc5Norm z : ℝ) / (Real.log (cyc5Norm z : ℝ)) ^ 6) ≤
      60000000000 * (cyc5Norm z : ℝ) / (Real.log (cyc5Norm z : ℝ)) ^ 5 := by
    calc ((K + 1 : ℕ) : ℝ) * (20000000000 * (cyc5Norm z : ℝ) / (Real.log (cyc5Norm z : ℝ)) ^ 6)
        ≤ (3 * Real.log (cyc5Norm z : ℝ)) * (20000000000 * (cyc5Norm z : ℝ) / (Real.log (cyc5Norm z : ℝ)) ^ 6) :=
          mul_le_mul_of_nonneg_right hK1_le (by positivity)
      _ = 60000000000 * (cyc5Norm z : ℝ) / (Real.log (cyc5Norm z : ℝ)) ^ 5 := by
          field_simp [hLpos.ne']; ring
  calc ∑ d ∈ (cPrimaryBall (U * U)).filter (fun d => cyc5Norm d ≤ Q0), min_typeI_best z t0 t1 t2 t3 d +
        ∑ d ∈ (cPrimaryBall (U * U)).filter (fun d => ¬ cyc5Norm d ≤ Q0), min_typeI_best z t0 t1 t2 t3 d
      ≤ 200000000 * (cyc5Norm z : ℝ) / (Real.log (cyc5Norm z : ℝ)) ^ 5 +
        60000000000 * (cyc5Norm z : ℝ) / (Real.log (cyc5Norm z : ℝ)) ^ 5 := by
        exact add_le_add (hsmall.trans h1) (hlarge.trans h2)
    _ ≤ 100000000000 * (cyc5Norm z : ℝ) / (Real.log (cyc5Norm z : ℝ)) ^ 5 := by
        have hsum : 200000000 * (cyc5Norm z : ℝ) / (Real.log (cyc5Norm z : ℝ)) ^ 5 +
            60000000000 * (cyc5Norm z : ℝ) / (Real.log (cyc5Norm z : ℝ)) ^ 5 =
            60200000000 * ((cyc5Norm z : ℝ) / (Real.log (cyc5Norm z : ℝ)) ^ 5) := by ring
        rw [hsum, mul_div_assoc]
        exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

/-- Final combined minor-arc upper bound for Type Ia + Type Ib. -/
theorem min_typeI_upper_bound {z : Cyc5} (hz : IsPrimary z) (hL : MinLargeN z)
    {t0 t1 t2 t3 : ℝ} {j : Fin 4} {a q : ℕ}
    (hq_gt : min_Q1 z < q) (hq_le : q ≤ min_T z) (hcop : Nat.gcd a q = 1)
    (happrox : distToInt (min_coord4 j t0 t1 t2 t3 - (a : ℝ) / (q : ℝ)) ≤
      1 / ((q : ℝ) * (min_T z : ℝ))) :
    ‖vaughan_TypeIa z t0 t1 t2 t3‖ + ‖vaughan_TypeIb z t0 t1 t2 t3‖ ≤
      10100000000000 * (cyc5Norm z : ℝ) / (Real.log (cyc5Norm z : ℝ)) ^ 4 := by
  let U := vaughan_param z
  have hN := hL.1
  have hU1 : 1 ≤ U := vaughan_param_ge_one hN
  have hNpos : (0 : ℝ) < (cyc5Norm z : ℝ) := by exact_mod_cast (by omega : 0 < cyc5Norm z)
  have hLpos : 0 < Real.log (cyc5Norm z : ℝ) := by linarith [min_log_ge_18 hL.1]
  have hU2_le_N : U * U ≤ cyc5Norm z := by
    have hU_le : (U : ℝ) ≤ (cyc5Norm z : ℝ) ^ (1 / 3 : ℝ) := Nat.floor_le (by positivity)
    have h1 : ((U * U : ℕ) : ℝ) ≤ (cyc5Norm z : ℝ) := by
      calc ((U * U : ℕ) : ℝ) = (U : ℝ) * (U : ℝ) := by push_cast; rfl
        _ ≤ (cyc5Norm z : ℝ) ^ (1 / 3 : ℝ) * (cyc5Norm z : ℝ) ^ (1 / 3 : ℝ) :=
            mul_le_mul hU_le hU_le (Nat.cast_nonneg _) (by positivity)
        _ = (cyc5Norm z : ℝ) ^ (2 / 3 : ℝ) := by rw [← Real.rpow_add hNpos]; norm_num
        _ ≤ (cyc5Norm z : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ cyc5Norm z)) (by norm_num)
        _ = (cyc5Norm z : ℝ) := Real.rpow_one _
    exact_mod_cast h1
  have hIa : ‖vaughan_TypeIa z t0 t1 t2 t3‖ ≤
      100 * Real.log (cyc5Norm z : ℝ) *
        ∑ d ∈ cPrimaryBall (U * U), min_typeI_best z t0 t1 t2 t3 d := by
    unfold vaughan_TypeIa
    have hsub : cPrimaryBall U ⊆ cPrimaryBall (U * U) := by
      intro d hd; rw [mem_cPrimaryBall] at hd ⊢
      exact ⟨hd.1, hd.2.trans (Nat.le_mul_self U)⟩
    have hterm : ∀ d ∈ cPrimaryBall U,
        ‖(cMu d : ℂ) * ∑ m ∈ vaughan_multSet z d, ((Real.log (cyc5Norm m : ℝ) : ℝ) : ℂ) * e4 t0 t1 t2 t3 (d * m)‖ ≤
        100 * Real.log (cyc5Norm z : ℝ) * min_typeI_best z t0 t1 t2 t3 d := by
      intro d hd
      rw [mem_cPrimaryBall] at hd
      have hdN : cyc5Norm d ≤ cyc5Norm z := hd.2.trans ((Nat.le_mul_self U).trans hU2_le_N)
      rw [norm_mul, Complex.norm_intCast]
      have hmu : |(cMu d : ℝ)| ≤ 1 := vaughan_abs_cMu_le_one d
      have hinner : ∀ r : Fin 4,
          ‖∑ m ∈ vaughan_multSet z d, ((Real.log (cyc5Norm m : ℝ) : ℝ) : ℂ) * e4 t0 t1 t2 t3 (d * m)‖ ≤
          100 * Real.log (cyc5Norm z : ℝ) * min_typeI_term z t0 t1 t2 t3 d r := fun r => by
        simpa [min_typeI_term, mul_assoc] using min_norm_sum_log_multSet_le hz hL.1 hd.1 hdN r t0 t1 t2 t3
      have hbest : ‖∑ m ∈ vaughan_multSet z d, ((Real.log (cyc5Norm m : ℝ) : ℝ) : ℂ) * e4 t0 t1 t2 t3 (d * m)‖ ≤
          100 * Real.log (cyc5Norm z : ℝ) * min_typeI_best z t0 t1 t2 t3 d := by
        unfold min_typeI_best
        rw [mul_min_of_nonneg _ _ (by positivity), mul_min_of_nonneg _ _ (by positivity),
          mul_min_of_nonneg _ _ (by positivity)]
        exact le_min (le_min (hinner 0) (hinner 1)) (le_min (hinner 2) (hinner 3))
      calc |(cMu d : ℝ)| * ‖∑ m ∈ vaughan_multSet z d, ((Real.log (cyc5Norm m : ℝ) : ℝ) : ℂ) * e4 t0 t1 t2 t3 (d * m)‖
          ≤ 1 * (100 * Real.log (cyc5Norm z : ℝ) * min_typeI_best z t0 t1 t2 t3 d) :=
            mul_le_mul hmu hbest (norm_nonneg _) zero_le_one
        _ = 100 * Real.log (cyc5Norm z : ℝ) * min_typeI_best z t0 t1 t2 t3 d := one_mul _
    calc ‖∑ d ∈ cPrimaryBall U, (cMu d : ℂ) * ∑ m ∈ vaughan_multSet z d,
            ((Real.log (cyc5Norm m : ℝ) : ℝ) : ℂ) * e4 t0 t1 t2 t3 (d * m)‖
        ≤ ∑ d ∈ cPrimaryBall U, ‖(cMu d : ℂ) * ∑ m ∈ vaughan_multSet z d,
            ((Real.log (cyc5Norm m : ℝ) : ℝ) : ℂ) * e4 t0 t1 t2 t3 (d * m)‖ := norm_sum_le _ _
      _ ≤ ∑ d ∈ cPrimaryBall U, (100 * Real.log (cyc5Norm z : ℝ) * min_typeI_best z t0 t1 t2 t3 d) :=
          Finset.sum_le_sum hterm
      _ = 100 * Real.log (cyc5Norm z : ℝ) * ∑ d ∈ cPrimaryBall U, min_typeI_best z t0 t1 t2 t3 d :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ 100 * Real.log (cyc5Norm z : ℝ) * ∑ d ∈ cPrimaryBall (U * U), min_typeI_best z t0 t1 t2 t3 d :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg hsub fun d _ _ => min_typeI_best_nonneg z t0 t1 t2 t3 d)
            (by positivity)
  have hIb : ‖vaughan_TypeIb z t0 t1 t2 t3‖ ≤
      Real.log (cyc5Norm z : ℝ) *
        ∑ d ∈ cPrimaryBall (U * U), min_typeI_best z t0 t1 t2 t3 d := by
    unfold vaughan_TypeIb
    have hterm : ∀ d ∈ cPrimaryBall (U * U),
        ‖((vaughan_a U U d : ℝ) : ℂ) * ∑ m ∈ vaughan_multSet z d, e4 t0 t1 t2 t3 (d * m)‖ ≤
        Real.log (cyc5Norm z : ℝ) * min_typeI_best z t0 t1 t2 t3 d := by
      intro d hd
      rw [mem_cPrimaryBall] at hd
      have hdN : cyc5Norm d ≤ cyc5Norm z := hd.2.trans hU2_le_N
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have ha : |vaughan_a U U d| ≤ Real.log (cyc5Norm z : ℝ) :=
        (vaughan_abs_a_le hd.1.1).trans
          (Real.log_le_log (by exact_mod_cast cyc5Norm_pos hd.1.1) (by exact_mod_cast hdN))
      have hbest : ‖∑ m ∈ vaughan_multSet z d, e4 t0 t1 t2 t3 (d * m)‖ ≤
          min_typeI_best z t0 t1 t2 t3 d := by
        unfold min_typeI_best
        exact le_min
          (le_min (min_norm_sum_multSet_le hz hL.1 hd.1 0 t0 t1 t2 t3)
                  (min_norm_sum_multSet_le hz hL.1 hd.1 1 t0 t1 t2 t3))
          (le_min (min_norm_sum_multSet_le hz hL.1 hd.1 2 t0 t1 t2 t3)
                  (min_norm_sum_multSet_le hz hL.1 hd.1 3 t0 t1 t2 t3))
      exact mul_le_mul ha hbest (norm_nonneg _) hLpos.le
    calc ‖∑ d ∈ cPrimaryBall (U * U), ((vaughan_a U U d : ℝ) : ℂ) *
            ∑ m ∈ vaughan_multSet z d, e4 t0 t1 t2 t3 (d * m)‖
        ≤ ∑ d ∈ cPrimaryBall (U * U), ‖((vaughan_a U U d : ℝ) : ℂ) *
            ∑ m ∈ vaughan_multSet z d, e4 t0 t1 t2 t3 (d * m)‖ := norm_sum_le _ _
      _ ≤ ∑ d ∈ cPrimaryBall (U * U), (Real.log (cyc5Norm z : ℝ) * min_typeI_best z t0 t1 t2 t3 d) :=
          Finset.sum_le_sum hterm
      _ = Real.log (cyc5Norm z : ℝ) * ∑ d ∈ cPrimaryBall (U * U), min_typeI_best z t0 t1 t2 t3 d :=
          (Finset.mul_sum _ _ _).symm
  have htot := min_typeI_total_sum_bound hL hq_gt hq_le hcop happrox
  calc ‖vaughan_TypeIa z t0 t1 t2 t3‖ + ‖vaughan_TypeIb z t0 t1 t2 t3‖
      ≤ 101 * Real.log (cyc5Norm z : ℝ) *
          ∑ d ∈ cPrimaryBall (U * U), min_typeI_best z t0 t1 t2 t3 d := by linarith
    _ ≤ 101 * Real.log (cyc5Norm z : ℝ) *
          (100000000000 * (cyc5Norm z : ℝ) / (Real.log (cyc5Norm z : ℝ)) ^ 5) :=
        mul_le_mul_of_nonneg_left htot (by positivity)
    _ = 10100000000000 * (cyc5Norm z : ℝ) / (Real.log (cyc5Norm z : ℝ)) ^ 4 := by
        field_simp [hLpos.ne']; ring

end Cyc5Mitsui
