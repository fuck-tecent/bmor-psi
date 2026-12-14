import Mathlib
import Conjectures.Goldbach.HeathBrown2001PrimesX3Plus2y3.TypeILargeModuli
import Conjectures.Goldbach.HeathBrown2001PrimesX3Plus2y3.TypeILargeModuliAsymptotic

/-!
# Module 4E: Two-Sided Large-Moduli Coprime Type I Asymptotic

Upgrades the per-lattice two-sided Minkowski asymptotic of Module 4D
(TypeILargeModuliAsymptotic.lean) through Mobius inversion to an averaged
two-sided Type I asymptotic for coprime pairs (a, b) in [1, N]^2 with
d | a^3 + 2*b^3 across squarefree moduli d <= D up to D <= N^(2 - delta):

1. Sub-lattice shortest-vector scaling:
     shortestVecNorm d r <= gcd(k, d) * shortestVecNorm (d / gcd(k, d)) r.
2. Small-k Mobius-truncated lattice error (1 <= k <= K0):
     |sum_{k=1}^{K0} mu(k) * (#(L(d/g, r) cap [1, N/k]^2) - (N/k)^2 / (d/g))|
       <= K0 * (8 * N / shortestVecNorm d r + 1).
3. Density tail bound for k > K0:
     |sum_{k > K0} mu(k) * gcd(k, d) / (k^2 * d)| <= 4 * tau(d) / (K0 * d).
4. Large-k lattice count tail (K0 < k <= N) via divisor swapping:
     sum_{d <= D, sqf} sum_{k = K0 + 1}^N sum_{r} #(L(d/g, r) cap [1, N/k]^2)
       <= C_eta * N^(2 + 3*eta) / K0.
5. Main Theorem (sum_abs_coprimeCubicDivSet_sub_main_power_saving):
   For every 0 < delta < 1, there exist C > 0 and theta > 0 such that for all
   N >= 2 and 1 <= D <= N^(2 - delta),
     sum_{d <= D, sqf} |#(coprimeCubicDivSet N d) - c_cop(1) * typeIDensity d * N^2|
       <= C * N^(2 - theta).
-/

namespace HeathBrown2001

open Finset ArithmeticFunction

/-! ## Section 1: Sub-Lattice Shortest Vector Scaling and Small-k Error -/

/-- Scaling a shortest vector of L(d / gcd(k, d), r) by gcd(k, d) yields a nonzero vector
    of L(d, r), so shortestVecNorm d r <= gcd(k, d) * shortestVecNorm (d / gcd(k, d)) r. -/
lemma shortestVecNorm_le_mul_div_gcd (d k : ℕ) (hd : 0 < d) (hk : 0 < k) (r : ℤ) :
    shortestVecNorm d r ≤ Nat.gcd k d * shortestVecNorm (d / Nat.gcd k d) r := by
  let g := Nat.gcd k d
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left d hk
  have hg_dvd : g ∣ d := Nat.gcd_dvd_right k d
  have hd'_pos : 0 < d / g := Nat.div_pos (Nat.le_of_dvd hd hg_dvd) hg_pos
  obtain ⟨u, v, huv_norm, huv_dvd⟩ := exists_shortestVec hd'_pos r
  have huv_pos : 0 < max u.natAbs v.natAbs := by
    rw [huv_norm]
    exact shortestVecNorm_pos (d / g) r
  have huv_ne : u ≠ 0 ∨ v ≠ 0 := by
    by_contra h
    push Not at h
    rw [h.1, h.2] at huv_pos
    simp at huv_pos
  have hgu_ne : (g : ℤ) * u ≠ 0 ∨ (g : ℤ) * v ≠ 0 := by
    have hgZ : (g : ℤ) ≠ 0 := by exact_mod_cast hg_pos.ne'
    rcases huv_ne with hu | hv
    · exact Or.inl (mul_ne_zero hgZ hu)
    · exact Or.inr (mul_ne_zero hgZ hv)
  have hgdvd : (d : ℤ) ∣ ((g : ℤ) * u - r * ((g : ℤ) * v)) := by
    have hd_eq : (d : ℤ) = (g : ℤ) * ((d / g : ℕ) : ℤ) := by
      exact_mod_cast (Nat.mul_div_cancel' hg_dvd).symm
    have hfactor : (g : ℤ) * u - r * ((g : ℤ) * v) = (g : ℤ) * (u - r * v) := by ring
    rw [hd_eq, hfactor]
    exact mul_dvd_mul_left (g : ℤ) huv_dvd
  have hle := shortestVecNorm_le_of_vec hd hgu_ne hgdvd
  have hmax : max ((g : ℤ) * u).natAbs ((g : ℤ) * v).natAbs = g * max u.natAbs v.natAbs := by
    rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, mul_max_of_nonneg _ _ (Nat.zero_le g)]
  rw [hmax, huv_norm] at hle
  exact hle

/-- The shortest vector norm of L(d, r) is at most d for d >= 1. -/
lemma shortestVecNorm_le_self {d : ℕ} (hd : 0 < d) (r : ℤ) :
    shortestVecNorm d r ≤ d :=
  le_trans (shortestVecNorm_le_sqrt hd r) (Nat.sqrt_le_self d)

/-- Per-k Minkowski + floor-rounding error bound for k >= 1 and d >= 1. -/
lemma abs_latticeBoxSet_div_sub_real_le (N d k : ℕ) (hd : 0 < d) (hk : 0 < k) (r : ℤ) :
    |((latticeBoxSet (N / k) (d / Nat.gcd k d) r).card : ℝ) -
        ((N : ℝ) / (k : ℝ)) ^ 2 / ((d / Nat.gcd k d : ℕ) : ℝ)| ≤
      8 * (N : ℝ) / (shortestVecNorm d r : ℝ) + 1 := by
  let g := Nat.gcd k d
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left d hk
  have hg_dvd_d : g ∣ d := Nat.gcd_dvd_right k d
  have hg_le_k : g ≤ k := Nat.gcd_le_left d hk
  have hdg_pos : 0 < d / g := Nat.div_pos (Nat.le_of_dvd hd hg_dvd_d) hg_pos
  have hk_posR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hd_posR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hg_posR : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg_pos
  have hdg_posR : (0 : ℝ) < ((d / g : ℕ) : ℝ) := by exact_mod_cast hdg_pos
  have hL_posR : (0 : ℝ) < (shortestVecNorm d r : ℝ) := by
    exact_mod_cast shortestVecNorm_pos d r
  have hL'_posR : (0 : ℝ) < (shortestVecNorm (d / g) r : ℝ) := by
    exact_mod_cast shortestVecNorm_pos (d / g) r
  -- Step 1: Minkowski two-sided lattice count bound on (N / k, d / g, r).
  have hmink := abs_latticeBoxSet_card_sub_le_minkowski (N / k) (d / g) hdg_pos r
  -- Bound (N / k) / shortestVecNorm (d / g) r <= N / shortestVecNorm d r.
  have hq_le : ((N / k : ℕ) : ℝ) ≤ (N : ℝ) / (k : ℝ) := by
    rw [le_div_iff₀ hk_posR]
    exact_mod_cast Nat.div_mul_le_self N k
  have hL_scale : (shortestVecNorm d r : ℝ) ≤ (k : ℝ) * (shortestVecNorm (d / g) r : ℝ) := by
    have h1 : shortestVecNorm d r ≤ g * shortestVecNorm (d / g) r :=
      shortestVecNorm_le_mul_div_gcd d k hd hk r
    have h2 : g * shortestVecNorm (d / g) r ≤ k * shortestVecNorm (d / g) r :=
      Nat.mul_le_mul_right _ hg_le_k
    exact_mod_cast le_trans h1 h2
  have hmink_term : 6 * ((N / k : ℕ) : ℝ) / (shortestVecNorm (d / g) r : ℝ) ≤
      6 * (N : ℝ) / (shortestVecNorm d r : ℝ) := by
    calc 6 * ((N / k : ℕ) : ℝ) / (shortestVecNorm (d / g) r : ℝ)
        ≤ 6 * ((N : ℝ) / (k : ℝ)) / (shortestVecNorm (d / g) r : ℝ) := by
          gcongr
      _ = 6 * (N : ℝ) / ((k : ℝ) * (shortestVecNorm (d / g) r : ℝ)) := by
          field_simp [hk_posR.ne', hL'_posR.ne']
      _ ≤ 6 * (N : ℝ) / (shortestVecNorm d r : ℝ) := by
          gcongr
  -- Step 2: Floor-rounding error |(N/k)^2 - (N/k)_R^2| / (d/g) <= 2 * N / d <= 2 * N / shortestVecNorm d r.
  have hq_ge : (N : ℝ) / (k : ℝ) - 1 ≤ ((N / k : ℕ) : ℝ) := by
    have hlt : N < (N / k + 1) * k := by
      have := Nat.div_add_mod N k
      have := Nat.mod_lt N hk
      nlinarith
    have hltR : (N : ℝ) < ((N / k : ℕ) + 1) * (k : ℝ) := by exact_mod_cast hlt
    rw [sub_le_iff_le_add]
    exact (div_le_iff₀ hk_posR).mpr hltR.le
  have hdiff_sq : |((N / k : ℕ) : ℝ) ^ 2 - ((N : ℝ) / (k : ℝ)) ^ 2| ≤
      2 * (N : ℝ) / (k : ℝ) := by
    have hfac : ((N / k : ℕ) : ℝ) ^ 2 - ((N : ℝ) / (k : ℝ)) ^ 2 =
        (((N / k : ℕ) : ℝ) - (N : ℝ) / (k : ℝ)) *
          (((N / k : ℕ) : ℝ) + (N : ℝ) / (k : ℝ)) := by ring
    rw [hfac, abs_mul]
    have h1 : |((N / k : ℕ) : ℝ) - (N : ℝ) / (k : ℝ)| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith
    have h2 : |((N / k : ℕ) : ℝ) + (N : ℝ) / (k : ℝ)| ≤ 2 * (N : ℝ) / (k : ℝ) := by
      rw [abs_of_nonneg (by positivity)]
      linarith [show (N : ℝ) / (k : ℝ) + (N : ℝ) / (k : ℝ) = 2 * (N : ℝ) / (k : ℝ) by ring]
    calc |((N / k : ℕ) : ℝ) - (N : ℝ) / (k : ℝ)| * |((N / k : ℕ) : ℝ) + (N : ℝ) / (k : ℝ)|
        ≤ 1 * (2 * (N : ℝ) / (k : ℝ)) := mul_le_mul h1 h2 (abs_nonneg _) (by norm_num)
      _ = 2 * (N : ℝ) / (k : ℝ) := one_mul _
  have hdg_R : ((d / g : ℕ) : ℝ) = (d : ℝ) / (g : ℝ) := by
    have hmul : (d / g) * g = d := Nat.div_mul_cancel hg_dvd_d
    have hmulR : ((d / g : ℕ) : ℝ) * (g : ℝ) = (d : ℝ) := by exact_mod_cast hmul
    rw [eq_div_iff hg_posR.ne']
    exact hmulR
  have hsq_err : |((N / k : ℕ) : ℝ) ^ 2 / ((d / g : ℕ) : ℝ) -
      ((N : ℝ) / (k : ℝ)) ^ 2 / ((d / g : ℕ) : ℝ)| ≤
      2 * (N : ℝ) / (shortestVecNorm d r : ℝ) := by
    rw [← sub_div, abs_div, abs_of_pos hdg_posR]
    have hg_le_kR : (g : ℝ) ≤ (k : ℝ) := by exact_mod_cast hg_le_k
    have hL_le_d : (shortestVecNorm d r : ℝ) ≤ (d : ℝ) := by
      exact_mod_cast shortestVecNorm_le_self hd r
    calc |((N / k : ℕ) : ℝ) ^ 2 - ((N : ℝ) / (k : ℝ)) ^ 2| / ((d / g : ℕ) : ℝ)
        ≤ (2 * (N : ℝ) / (k : ℝ)) / ((d / g : ℕ) : ℝ) :=
          div_le_div_of_nonneg_right hdiff_sq hdg_posR.le
      _ = (2 * (N : ℝ) / (d : ℝ)) * ((g : ℝ) / (k : ℝ)) := by
          rw [hdg_R]; field_simp [hk_posR.ne', hd_posR.ne', hg_posR.ne']
      _ ≤ (2 * (N : ℝ) / (d : ℝ)) * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact (div_le_one hk_posR).mpr hg_le_kR
      _ = 2 * (N : ℝ) / (d : ℝ) := mul_one _
      _ ≤ 2 * (N : ℝ) / (shortestVecNorm d r : ℝ) := by gcongr
  have htri := abs_sub_le
    ((latticeBoxSet (N / k) (d / g) r).card : ℝ)
    (((N / k : ℕ) : ℝ) ^ 2 / ((d / g : ℕ) : ℝ))
    (((N : ℝ) / (k : ℝ)) ^ 2 / ((d / g : ℕ) : ℝ))
  have h8 : 6 * (N : ℝ) / (shortestVecNorm d r : ℝ) + 2 * (N : ℝ) / (shortestVecNorm d r : ℝ) =
      8 * (N : ℝ) / (shortestVecNorm d r : ℝ) := by ring
  linarith

/-! ## Section 2: Density Tail Bound for k > K0 -/

/-- Upper bound on the full inverse-square sum: sum_{m >= 1} 1 / m^2 <= 3. -/
lemma tsum_inv_sq_pos_le :
    (∑' m : ℕ, if 0 < m then (1 : ℝ) / (m : ℝ) ^ 2 else 0) ≤ 3 := by
  have hbase : Summable (fun m : ℕ => (1 : ℝ) / (m : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)
  have hs0 : Summable (fun m : ℕ => if 0 < m then (1 : ℝ) / (m : ℝ) ^ 2 else 0) :=
    Summable.of_nonneg_of_le (fun m => by split_ifs <;> positivity)
      (fun m => by split_ifs <;> [exact le_rfl; exact by positivity]) hbase
  have htail := tsum_inv_sq_tail_le 1 le_rfl
  have hsplit : (∑' m : ℕ, if 0 < m then (1 : ℝ) / (m : ℝ) ^ 2 else 0) =
      (∑ m ∈ Finset.range 2, if 0 < m then (1 : ℝ) / (m : ℝ) ^ 2 else 0) +
      ∑' m : ℕ, if 0 < m + 2 then (1 : ℝ) / ((m + 2 : ℕ) : ℝ) ^ 2 else 0 :=
    (hs0.sum_add_tsum_nat_add 2).symm
  have hfin : (∑ m ∈ Finset.range 2, if 0 < m then (1 : ℝ) / (m : ℝ) ^ 2 else 0) = 1 := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp
  have htail_eq : (∑' m : ℕ, if 0 < m + 2 then (1 : ℝ) / ((m + 2 : ℕ) : ℝ) ^ 2 else 0) =
      ∑' m : ℕ, if 1 < m then (1 : ℝ) / (m : ℝ) ^ 2 else 0 := by
    have hinj := Function.Injective.tsum_eq
      (f := fun m : ℕ => if 1 < m then (1 : ℝ) / (m : ℝ) ^ 2 else 0)
      (g := fun m : ℕ => m + 2) (add_left_injective 2) (by
        intro m hm
        by_contra hnot
        have hle : m ≤ 1 := by
          by_contra hgt; push Not at hgt
          exact hnot ⟨m - 2, by dsimp only; omega⟩
        exact hm (by dsimp only; rw [ite_eq_right_iff.mpr (fun h => by omega)]))
    rw [← hinj]
    refine tsum_congr (fun m => ?_)
    rw [ite_eq_left_iff.mpr (fun h => by omega), ite_eq_left_iff.mpr (fun h => by omega)]
  rw [hsplit, hfin, htail_eq]
  have h2 : (2 : ℝ) / ((1 : ℕ) : ℝ) = 2 := by norm_num
  linarith

/-- For any positive integers g and K0,
    sum_{m : g * m > K0} 1 / (g * m^2) <= 4 / K0. -/
lemma tsum_inv_sq_mul_gt_le (g K₀ : ℕ) (hg : 0 < g) (hK₀ : 1 ≤ K₀) :
    (∑' m : ℕ, if K₀ < g * m then (1 : ℝ) / ((g : ℝ) * (m : ℝ) ^ 2) else 0) ≤
      4 / (K₀ : ℝ) := by
  have hgR : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg
  have hK₀R : (0 : ℝ) < (K₀ : ℝ) := by exact_mod_cast hK₀
  have hfactor : (∑' m : ℕ, if K₀ < g * m then (1 : ℝ) / ((g : ℝ) * (m : ℝ) ^ 2) else 0) =
      (1 / (g : ℝ)) * ∑' m : ℕ, if K₀ < g * m then (1 : ℝ) / (m : ℝ) ^ 2 else 0 := by
    rw [← tsum_mul_left]
    refine tsum_congr (fun m => ?_)
    split_ifs <;> ring
  rw [hfactor]
  by_cases hgK : g ≤ K₀
  · -- Case 1: g <= K0, so K0 < g * m iff K0 / g < m, with 1 <= K0 / g.
    have hq_pos : 1 ≤ K₀ / g := Nat.div_pos hgK hg
    have hq_posR : (0 : ℝ) < ((K₀ / g : ℕ) : ℝ) := by exact_mod_cast hq_pos
    have hcond : ∀ m : ℕ, (K₀ < g * m) ↔ (K₀ / g < m) := by
      intro m
      rw [Nat.div_lt_iff_lt_mul hg, mul_comm]
    have heq : (∑' m : ℕ, if K₀ < g * m then (1 : ℝ) / (m : ℝ) ^ 2 else 0) =
        ∑' m : ℕ, if K₀ / g < m then (1 : ℝ) / (m : ℝ) ^ 2 else 0 := by
      refine tsum_congr (fun m => ?_)
      simp only [hcond m]
    rw [heq]
    have htail := tsum_inv_sq_tail_le (K₀ / g) hq_pos
    have hK_le : (K₀ : ℝ) ≤ 2 * (g : ℝ) * ((K₀ / g : ℕ) : ℝ) := by
      have h1 : K₀ < (K₀ / g + 1) * g := by
        have := Nat.div_add_mod K₀ g
        have := Nat.mod_lt K₀ hg
        nlinarith
      have h2 : K₀ / g + 1 ≤ 2 * (K₀ / g) := by omega
      have h3 : K₀ ≤ 2 * g * (K₀ / g) := by nlinarith
      exact_mod_cast h3
    calc (1 / (g : ℝ)) * (∑' m : ℕ, if K₀ / g < m then (1 : ℝ) / (m : ℝ) ^ 2 else 0)
        ≤ (1 / (g : ℝ)) * (2 / ((K₀ / g : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left htail (by positivity)
      _ = 2 / ((g : ℝ) * ((K₀ / g : ℕ) : ℝ)) := by ring
      _ ≤ 4 / (K₀ : ℝ) := by
          rw [div_le_div_iff₀ (by positivity) hK₀R]
          linarith
  · -- Case 2: g > K0, so K0 < g * m iff 0 < m, and (1/g) * 3 <= 3 / K0 <= 4 / K0.
    push Not at hgK
    have hcond : ∀ m : ℕ, (K₀ < g * m) ↔ (0 < m) := by
      intro m
      constructor
      · intro h; by_contra hm; push Not at hm; interval_cases m; simp at h
      · intro hm; nlinarith
    have heq : (∑' m : ℕ, if K₀ < g * m then (1 : ℝ) / (m : ℝ) ^ 2 else 0) =
        ∑' m : ℕ, if 0 < m then (1 : ℝ) / (m : ℝ) ^ 2 else 0 := by
      refine tsum_congr (fun m => ?_)
      simp only [hcond m]
    rw [heq]
    have hg_ge : (K₀ : ℝ) ≤ (g : ℝ) := by exact_mod_cast hgK.le
    calc (1 / (g : ℝ)) * (∑' m : ℕ, if 0 < m then (1 : ℝ) / (m : ℝ) ^ 2 else 0)
        ≤ (1 / (g : ℝ)) * 3 := mul_le_mul_of_nonneg_left tsum_inv_sq_pos_le (by positivity)
      _ = 3 / (g : ℝ) := by ring
      _ ≤ 3 / (K₀ : ℝ) := by gcongr
      _ ≤ 4 / (K₀ : ℝ) := by gcongr; norm_num

/-- Tail bound on coprimeLatticeDensity d beyond K0:
    |sum_{k > K0} mu(k) * gcd(k, d) / (k^2 * d)| <= 4 * tau(d) / (K0 * d). -/
lemma abs_coprimeLatticeDensity_tail_le (d K₀ : ℕ) (hd : 0 < d) (hK₀ : 1 ≤ K₀) :
    |∑' k : ℕ,
        (if k + (K₀ + 1) = 0 then (0 : ℝ)
         else ((moebius (k + (K₀ + 1)) : ℤ) : ℝ) * (Nat.gcd (k + (K₀ + 1)) d : ℝ) /
           (((k + (K₀ + 1) : ℕ) : ℝ) ^ 2 * (d : ℝ)))| ≤
      4 * (d.divisors.card : ℝ) / ((K₀ : ℝ) * (d : ℝ)) := by
  let f : ℕ → ℝ := fun k =>
    if k = 0 then 0 else ((moebius k : ℤ) : ℝ) * (Nat.gcd k d : ℝ) / ((k : ℝ) ^ 2 * (d : ℝ))
  have hf_sum : Summable f := summable_coprimeLatticeDensity d
  have hshift : Summable (fun k : ℕ => f (k + (K₀ + 1))) :=
    hf_sum.comp_injective (add_left_injective (K₀ + 1))
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hK₀R : (0 : ℝ) < (K₀ : ℝ) := by exact_mod_cast hK₀
  -- Step 1: Take absolute values inside tsum and bound |mu(k)| <= 1.
  have habs_tsum : |∑' k : ℕ, f (k + (K₀ + 1))| ≤ ∑' k : ℕ, |f (k + (K₀ + 1))| := by
    simpa [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hshift.norm
  let g_term : ℕ → ℝ := fun k =>
    if K₀ < k then (Nat.gcd k d : ℝ) / ((k : ℝ) ^ 2 * (d : ℝ)) else 0
  have hbase : Summable (fun k : ℕ => (1 : ℝ) / (k : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)
  have hg_sum : Summable g_term := by
    refine Summable.of_nonneg_of_le (fun k => by dsimp [g_term]; split_ifs <;> positivity)
      (fun k => ?_) hbase
    dsimp [g_term]
    split_ifs with hk
    · have hgcd_le : (Nat.gcd k d : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.gcd_le_right k hd
      have hk_posR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
      calc (Nat.gcd k d : ℝ) / ((k : ℝ) ^ 2 * (d : ℝ))
          ≤ (d : ℝ) / ((k : ℝ) ^ 2 * (d : ℝ)) :=
            div_le_div_of_nonneg_right hgcd_le (by positivity)
        _ = 1 / (k : ℝ) ^ 2 := by field_simp [hdR.ne', hk_posR.ne']
    · positivity
  have hshift_le : (∑' k : ℕ, |f (k + (K₀ + 1))|) ≤ ∑' k : ℕ, g_term k := by
    have hgt_eq : (∑' k : ℕ, g_term k) = ∑' k : ℕ, g_term (k + (K₀ + 1)) := by
      refine (Function.Injective.tsum_eq (f := g_term) (g := fun k => k + (K₀ + 1))
        (add_left_injective (K₀ + 1)) ?_).symm
      intro k hk
      by_contra hnot
      have hle : k ≤ K₀ := by
        by_contra hgt; push Not at hgt
        exact hnot ⟨k - (K₀ + 1), by dsimp only; omega⟩
      exact hk (by dsimp [g_term]; rw [ite_eq_right_iff.mpr (fun h => by omega)])
    rw [hgt_eq]
    refine Summable.tsum_le_tsum (fun k => ?_) hshift.abs
      (hg_sum.comp_injective (add_left_injective (K₀ + 1)))
    dsimp [f, g_term]
    simp only [show K₀ < k + (K₀ + 1) by omega, ↓reduceIte]
    have hk_posR : (0 : ℝ) < ((k + (K₀ + 1) : ℕ) : ℝ) := by positivity
    have hgcd_abs : |(Nat.gcd (k + (K₀ + 1)) d : ℝ)| = (Nat.gcd (k + (K₀ + 1)) d : ℝ) :=
      abs_of_nonneg (Nat.cast_nonneg _)
    rw [abs_div, abs_mul, hgcd_abs,
        abs_of_pos (show (0 : ℝ) < ((k + (K₀ + 1) : ℕ) : ℝ) ^ 2 * (d : ℝ) by positivity)]
    have hnum : |((moebius (k + (K₀ + 1)) : ℤ) : ℝ)| * (Nat.gcd (k + (K₀ + 1)) d : ℝ) ≤
        1 * (Nat.gcd (k + (K₀ + 1)) d : ℝ) :=
      mul_le_mul_of_nonneg_right (abs_moebius_le_one _) (Nat.cast_nonneg _)
    calc |((moebius (k + (K₀ + 1)) : ℤ) : ℝ)| * (Nat.gcd (k + (K₀ + 1)) d : ℝ) /
            (((k + (K₀ + 1) : ℕ) : ℝ) ^ 2 * (d : ℝ))
        ≤ (1 * (Nat.gcd (k + (K₀ + 1)) d : ℝ)) / (((k + (K₀ + 1) : ℕ) : ℝ) ^ 2 * (d : ℝ)) :=
          div_le_div_of_nonneg_right hnum (by positivity)
      _ = (Nat.gcd (k + (K₀ + 1)) d : ℝ) / (((k + (K₀ + 1) : ℕ) : ℝ) ^ 2 * (d : ℝ)) := by ring
  -- Step 2: Bound g_term k <= (1/d) * sum_{g in d.divisors} (if K0 < k and g | k then g / k^2 else 0).
  let hdiv : ℕ → ℕ → ℝ := fun g k =>
    if K₀ < k ∧ g ∣ k then (g : ℝ) / ((k : ℝ) ^ 2 * (d : ℝ)) else 0
  have hhdiv_sum : ∀ g ∈ d.divisors, Summable (hdiv g) := by
    intro g hg
    have hg_le : (g : ℝ) ≤ (d : ℝ) := by
      exact_mod_cast Nat.le_of_dvd hd (Nat.dvd_of_mem_divisors hg)
    refine Summable.of_nonneg_of_le (fun k => by dsimp [hdiv]; split_ifs <;> positivity)
      (fun k => ?_) hbase
    dsimp [hdiv]
    split_ifs with h
    · have hk_posR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
      calc (g : ℝ) / ((k : ℝ) ^ 2 * (d : ℝ))
          ≤ (d : ℝ) / ((k : ℝ) ^ 2 * (d : ℝ)) := div_le_div_of_nonneg_right hg_le (by positivity)
        _ = 1 / (k : ℝ) ^ 2 := by field_simp [hdR.ne', hk_posR.ne']
    · positivity
  have hpointwise : ∀ k : ℕ, g_term k ≤ ∑ g ∈ d.divisors, hdiv g k := by
    intro k
    dsimp [g_term]
    split_ifs with hk
    · have hgcd_mem : Nat.gcd k d ∈ d.divisors :=
        Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right k d, hd.ne'⟩
      have hterm : hdiv (Nat.gcd k d) k =
          (Nat.gcd k d : ℝ) / ((k : ℝ) ^ 2 * (d : ℝ)) := by
        dsimp [hdiv]
        rw [ite_eq_left_iff.mpr (fun h => absurd ⟨hk, Nat.gcd_dvd_left k d⟩ h)]
      rw [← hterm]
      exact Finset.single_le_sum (f := fun g => hdiv g k)
        (fun g _ => by dsimp [hdiv]; split_ifs <;> positivity) hgcd_mem
    · exact Finset.sum_nonneg (fun g _ => by dsimp [hdiv]; split_ifs <;> positivity)
  have htsum_div : (∑' k : ℕ, g_term k) ≤ ∑ g ∈ d.divisors, ∑' k : ℕ, hdiv g k := by
    calc ∑' k : ℕ, g_term k
        ≤ ∑' k : ℕ, ∑ g ∈ d.divisors, hdiv g k :=
          Summable.tsum_le_tsum hpointwise hg_sum (summable_sum hhdiv_sum)
      _ = ∑ g ∈ d.divisors, ∑' k : ℕ, hdiv g k := Summable.tsum_finsetSum hhdiv_sum
  -- Step 3: For each g in d.divisors, reindex k = g * m and apply tsum_inv_sq_mul_gt_le.
  have heach_g : ∀ g ∈ d.divisors, (∑' k : ℕ, hdiv g k) ≤ 4 / ((K₀ : ℝ) * (d : ℝ)) := by
    intro g hg
    have hg_dvd : g ∣ d := Nat.dvd_of_mem_divisors hg
    have hg_pos : 0 < g := Nat.pos_of_dvd_of_pos hg_dvd hd
    have hgR : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg_pos
    have hreindex : (∑' k : ℕ, hdiv g k) =
        (1 / (d : ℝ)) * ∑' m : ℕ, if K₀ < g * m then (1 : ℝ) / ((g : ℝ) * (m : ℝ) ^ 2) else 0 := by
      have hinj : Function.Injective (fun m : ℕ => g * m) :=
        fun m₁ m₂ h => Nat.eq_of_mul_eq_mul_left hg_pos h
      have hts := Function.Injective.tsum_eq (f := hdiv g) hinj (by
        intro k hk
        by_contra hnot
        apply hk
        dsimp [hdiv]
        split_ifs with hcond
        · exfalso; rcases hcond.2 with ⟨m, rfl⟩; exact hnot ⟨m, rfl⟩
        · rfl)
      rw [← hts, ← tsum_mul_left]
      refine tsum_congr (fun m => ?_)
      dsimp [hdiv]
      by_cases hm : K₀ < g * m
      · simp only [hm, dvd_mul_right, and_self, ↓reduceIte]
        push_cast
        have hm_posR : (0 : ℝ) < (m : ℝ) := by
          have : 0 < m := by
            by_contra hm0; push Not at hm0; interval_cases m; simp at hm
          exact_mod_cast this
        field_simp [hgR.ne', hm_posR.ne', hdR.ne']
      · simp only [hm, false_and, ↓reduceIte, mul_zero]
    rw [hreindex]
    calc (1 / (d : ℝ)) * (∑' m : ℕ, if K₀ < g * m then (1 : ℝ) / ((g : ℝ) * (m : ℝ) ^ 2) else 0)
        ≤ (1 / (d : ℝ)) * (4 / (K₀ : ℝ)) :=
          mul_le_mul_of_nonneg_left (tsum_inv_sq_mul_gt_le g K₀ hg_pos hK₀) (by positivity)
      _ = 4 / ((K₀ : ℝ) * (d : ℝ)) := by ring
  calc |∑' k : ℕ, f (k + (K₀ + 1))|
      ≤ ∑' k : ℕ, |f (k + (K₀ + 1))| := habs_tsum
    _ ≤ ∑' k : ℕ, g_term k := hshift_le
    _ ≤ ∑ g ∈ d.divisors, ∑' k : ℕ, hdiv g k := htsum_div
    _ ≤ ∑ _g ∈ d.divisors, (4 / ((K₀ : ℝ) * (d : ℝ))) := Finset.sum_le_sum heach_g
    _ = (d.divisors.card : ℝ) * (4 / ((K₀ : ℝ) * (d : ℝ))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = 4 * (d.divisors.card : ℝ) / ((K₀ : ℝ) * (d : ℝ)) := by ring

/-- On squarefree d >= 1, d.divisors.card <= 4 ^ d.primeFactors.card. -/
lemma divisors_card_le_four_pow_of_squarefree {d : ℕ} (hd : Squarefree d) :
    d.divisors.card ≤ 4 ^ d.primeFactors.card := by
  have hd0 : d ≠ 0 := hd.ne_zero
  have h2 : d.divisors.card = 2 ^ d.primeFactors.card := by
    induction d using Nat.strongRecOn with
    | ind d ih =>
      by_cases hd1 : d = 1
      · subst hd1; simp
      · obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hd1
        obtain ⟨m, rfl⟩ := hpd
        have hm0 : m ≠ 0 := fun h => hd0 (by simp [h])
        have hpndvd : ¬ p ∣ m := fun hpm =>
          hp.ne_one (Nat.isUnit_iff.mp (hd p (mul_dvd_mul_left p hpm)))
        have hcop : Nat.Coprime p m := hp.coprime_iff_not_dvd.mpr hpndvd
        have hm_sqf : Squarefree m := hd.of_mul_right
        have hm_lt : m < p * m := by have := hp.two_le; nlinarith [Nat.pos_of_ne_zero hm0]
        rw [hcop.divisors_mul, Finset.card_map, Finset.card_attach, Finset.card_product,
            hp.divisors, Finset.card_pair hp.ne_one.symm, ih m hm_lt hm_sqf hm0]
        have hpf : (p * m).primeFactors = insert p m.primeFactors := by
          rw [Nat.primeFactors_mul hp.ne_zero hm0, hp.primeFactors]
          ext q; simp
        have hp_not_mem : p ∉ m.primeFactors := by simp [Nat.mem_primeFactors, hpndvd]
        rw [hpf, Finset.card_insert_of_notMem hp_not_mem, pow_succ']
  rw [h2]
  exact Nat.pow_le_pow_left (by norm_num : 2 ≤ 4) _

/-! ## Section 3: Large-k Count Tail via Divisor Swapping -/

/-- Partial inverse-square sum tail over Icc (K0 + 1) N <= 2 / K0 for K0 >= 1. -/
lemma sum_inv_sq_Icc_tail_le (K₀ N : ℕ) (hK₀ : 1 ≤ K₀) :
    (∑ k ∈ Finset.Icc (K₀ + 1) N, (1 : ℝ) / (k : ℝ) ^ 2) ≤ 2 / (K₀ : ℝ) := by
  have hbase : Summable (fun k : ℕ => (1 : ℝ) / (k : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)
  have hs_tail : Summable (fun k : ℕ => if K₀ < k then (1 : ℝ) / (k : ℝ) ^ 2 else 0) :=
    Summable.of_nonneg_of_le (fun k => by split_ifs <;> positivity)
      (fun k => by split_ifs <;> [exact le_rfl; exact by positivity]) hbase
  have hsum_eq : (∑ k ∈ Finset.Icc (K₀ + 1) N, (1 : ℝ) / (k : ℝ) ^ 2) =
      ∑ k ∈ Finset.Icc (K₀ + 1) N, (if K₀ < k then (1 : ℝ) / (k : ℝ) ^ 2 else 0) := by
    refine Finset.sum_congr rfl (fun k hk => ?_)
    have hk1 : K₀ + 1 ≤ k := (Finset.mem_Icc.mp hk).1
    rw [ite_eq_left_iff.mpr (fun h => by omega)]
  rw [hsum_eq]
  have hle_tsum : (∑ k ∈ Finset.Icc (K₀ + 1) N,
      (if K₀ < k then (1 : ℝ) / (k : ℝ) ^ 2 else 0)) ≤
      ∑' k : ℕ, if K₀ < k then (1 : ℝ) / (k : ℝ) ^ 2 else 0 :=
    hs_tail.sum_le_tsum _ (fun k _ => by split_ifs <;> positivity)
  exact le_trans hle_tsum (tsum_inv_sq_tail_le K₀ hK₀)

/-- Sum of lattice-box counts over congruence roots r in cubicCongRoots d at scale (N / k, d / gcd(k, d)). -/
def largeKLatticeSum (N d k : ℕ) : ℝ :=
  if h : d = 0 then 0
  else
    haveI : NeZero d := ⟨h⟩
    ∑ r ∈ cubicCongRoots d,
      ((latticeBoxSet (N / k) (d / Nat.gcd k d) (r.val : ℤ)).card : ℝ)

/-- Large-k count tail bound: for every eta > 0, there exists C > 0 such that for all
    N >= 1, D >= 1, and 1 <= K0,
      sum_{d <= D, sqf} sum_{k = K0 + 1}^N largeKLatticeSum N d k
        <= C * N^(2 + 3*eta) / K0. -/
theorem sum_large_k_latticeBoxSet_tail_le {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N D K₀ : ℕ), 1 ≤ N → 1 ≤ D → 1 ≤ K₀ →
      (∑ d ∈ (Finset.Icc 1 D).filter Squarefree,
        ∑ k ∈ Finset.Icc (K₀ + 1) N, largeKLatticeSum N d k) ≤
        C * (N : ℝ) ^ (2 + 3 * η) / (K₀ : ℝ) := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := four_pow_primeFactors_card_le_rpow hη
  refine ⟨2 * C₀ * (3 : ℝ) ^ η, by positivity, fun N D K₀ hN hD hK₀ => ?_⟩
  have hN_posR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  -- Swap outer sums: d in (Icc 1 D).filter Squarefree and k in Icc (K0 + 1) N.
  rw [Finset.sum_comm]
  -- For each k in Icc (K0 + 1) N, bound the inner sum over d by C₀ * 3^η * N^(3*η) * (N/k)^2.
  have hper_k : ∀ k ∈ Finset.Icc (K₀ + 1) N,
      (∑ d ∈ (Finset.Icc 1 D).filter Squarefree, largeKLatticeSum N d k) ≤
        C₀ * (3 : ℝ) ^ η * (N : ℝ) ^ (3 * η) * ((N : ℝ) ^ 2 * (1 / (k : ℝ) ^ 2)) := by
    intro k hk
    have hk_pos : 0 < k := by have := (Finset.mem_Icc.mp hk).1; omega
    have hk_leN : k ≤ N := (Finset.mem_Icc.mp hk).2
    have hk_posR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_pos
    let box := (Finset.Icc 1 (N / k)) ×ˢ (Finset.Icc 1 (N / k))
    -- Express each card as sum over p in box of indicator.
    have hcard_box : ∀ d ∈ (Finset.Icc 1 D).filter Squarefree,
        largeKLatticeSum N d k ≤
        ∑ p ∈ box,
          if d ∣ k * (p.1 ^ 3 + 2 * p.2 ^ 3) then (rhoCubic d : ℝ) else 0 := by
      intro d hd
      have hd_sqf : Squarefree d := (Finset.mem_filter.mp hd).2
      have hd0 : d ≠ 0 := hd_sqf.ne_zero
      have hd_pos : 0 < d := Nat.pos_of_ne_zero hd0
      have : NeZero d := ⟨hd0⟩
      unfold largeKLatticeSum
      simp only [hd0, ↓reduceDIte]
      let g := Nat.gcd k d
      have hg_dvd_k : g ∣ k := Nat.gcd_dvd_left k d
      have hg_dvd_d : g ∣ d := Nat.gcd_dvd_right k d
      have hcard_eq : ∀ r ∈ cubicCongRoots d,
          ((latticeBoxSet (N / k) (d / g) (r.val : ℤ)).card : ℝ) =
          ∑ p ∈ box, if ((d / g : ℕ) : ℤ) ∣ (p.1 : ℤ) - (r.val : ℤ) * (p.2 : ℤ) then (1 : ℝ) else 0 := by
        intro r _
        unfold latticeBoxSet
        rw [Finset.sum_boole]
      calc (∑ r ∈ cubicCongRoots d, ((latticeBoxSet (N / k) (d / g) (r.val : ℤ)).card : ℝ))
          = ∑ r ∈ cubicCongRoots d, ∑ p ∈ box,
              if ((d / g : ℕ) : ℤ) ∣ (p.1 : ℤ) - (r.val : ℤ) * (p.2 : ℤ) then (1 : ℝ) else 0 :=
            Finset.sum_congr rfl hcard_eq
        _ = ∑ p ∈ box, ∑ r ∈ cubicCongRoots d,
              if ((d / g : ℕ) : ℤ) ∣ (p.1 : ℤ) - (r.val : ℤ) * (p.2 : ℤ) then (1 : ℝ) else 0 :=
            Finset.sum_comm
        _ ≤ ∑ p ∈ box, if d ∣ k * (p.1 ^ 3 + 2 * p.2 ^ 3) then (rhoCubic d : ℝ) else 0 := by
            refine Finset.sum_le_sum (fun p _ => ?_)
            by_cases hdvd : d ∣ k * (p.1 ^ 3 + 2 * p.2 ^ 3)
            · simp only [hdvd, ↓reduceIte]
              calc (∑ r ∈ cubicCongRoots d,
                    if ((d / g : ℕ) : ℤ) ∣ (p.1 : ℤ) - (r.val : ℤ) * (p.2 : ℤ) then (1 : ℝ) else 0)
                  ≤ ∑ _r ∈ cubicCongRoots d, (1 : ℝ) :=
                    Finset.sum_le_sum (fun _ _ => by split_ifs <;> norm_num)
                _ = (rhoCubic d : ℝ) := by
                    rw [Finset.sum_const, nsmul_eq_mul, mul_one, ← rhoCubic_eq_card]
            · simp only [hdvd, ↓reduceIte]
              have hzero : ∀ r ∈ cubicCongRoots d,
                  ¬ (((d / g : ℕ) : ℤ) ∣ (p.1 : ℤ) - (r.val : ℤ) * (p.2 : ℤ)) := by
                intro r hr hlatt
                have hr_zero : r ^ 3 + 2 = 0 := (Finset.mem_filter.mp hr).2
                have hr_dvd_d : (d : ℤ) ∣ (r.val : ℤ) ^ 3 + 2 := by
                  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ d).mp
                  push_cast; rw [ZMod.natCast_zmod_val]; exact hr_zero
                have hdg_dvd_d : ((d / g : ℕ) : ℤ) ∣ (d : ℤ) := by
                  exact_mod_cast Nat.div_dvd_of_dvd hg_dvd_d
                have hr_dvd_dg : ((d / g : ℕ) : ℤ) ∣ (r.val : ℤ) ^ 3 + 2 :=
                  dvd_trans hdg_dvd_d hr_dvd_d
                have hcubZ : ((d / g : ℕ) : ℤ) ∣ (p.1 : ℤ) ^ 3 + 2 * (p.2 : ℤ) ^ 3 :=
                  dvd_cubic_of_cong hr_dvd_dg hlatt
                have hcub : (d / g) ∣ (p.1 ^ 3 + 2 * p.2 ^ 3) := by exact_mod_cast hcubZ
                have hmul_dvd : g * (d / g) ∣ k * (p.1 ^ 3 + 2 * p.2 ^ 3) :=
                  mul_dvd_mul hg_dvd_k hcub
                rw [Nat.mul_div_cancel' hg_dvd_d] at hmul_dvd
                exact hdvd hmul_dvd
              refine le_of_eq (Finset.sum_eq_zero (fun r hr => ?_))
              simp only [hzero r hr, ↓reduceIte]
    calc (∑ d ∈ (Finset.Icc 1 D).filter Squarefree, largeKLatticeSum N d k)
        ≤ ∑ d ∈ (Finset.Icc 1 D).filter Squarefree,
            ∑ p ∈ box, if d ∣ k * (p.1 ^ 3 + 2 * p.2 ^ 3) then (rhoCubic d : ℝ) else 0 :=
          Finset.sum_le_sum hcard_box
      _ = ∑ p ∈ box, ∑ d ∈ (Finset.Icc 1 D).filter Squarefree,
            if d ∣ k * (p.1 ^ 3 + 2 * p.2 ^ 3) then (rhoCubic d : ℝ) else 0 :=
          Finset.sum_comm
      _ ≤ ∑ _p ∈ box, (C₀ * (3 : ℝ) ^ η * (N : ℝ) ^ (3 * η)) := by
          refine Finset.sum_le_sum (fun p hp => ?_)
          have hp_mem := Finset.mem_product.mp hp
          have hp1 := Finset.mem_Icc.mp hp_mem.1
          have hp2 := Finset.mem_Icc.mp hp_mem.2
          let M := k * (p.1 ^ 3 + 2 * p.2 ^ 3)
          have hM_pos : 0 < M := Nat.mul_pos hk_pos (by
            have h1 : 1 ≤ p.1 ^ 3 := one_le_pow₀ hp1.1
            omega)
          have hsub : ((Finset.Icc 1 D).filter Squarefree).filter (fun d => d ∣ M) ⊆
              M.divisors.filter Squarefree := by
            intro d hd
            simp only [Finset.mem_filter, Nat.mem_divisors] at hd ⊢
            exact ⟨⟨hd.2, hM_pos.ne'⟩, hd.1.2⟩
          have hsum_M : (∑ d ∈ (Finset.Icc 1 D).filter Squarefree,
              if d ∣ M then (rhoCubic d : ℝ) else 0) ≤ (4 ^ M.primeFactors.card : ℝ) := by
            rw [← Finset.sum_filter]
            have h1 : (∑ d ∈ ((Finset.Icc 1 D).filter Squarefree).filter (fun d => d ∣ M),
                (rhoCubic d : ℝ)) ≤
                ∑ d ∈ M.divisors.filter Squarefree, (rhoCubic d : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.cast_nonneg _)
            have h2 : (∑ d ∈ M.divisors.filter Squarefree, (rhoCubic d : ℝ)) ≤
                (4 ^ M.primeFactors.card : ℝ) := by
              exact_mod_cast sum_rhoCubic_squarefree_divisors_le M hM_pos
            exact le_trans h1 h2
          have hM_le : (M : ℝ) ≤ 3 * (N : ℝ) ^ 3 := by
            have hp1_le : p.1 ≤ N := le_trans hp1.2 (Nat.div_le_self N k)
            have hp2_le : p.2 ≤ N := le_trans hp2.2 (Nat.div_le_self N k)
            have hkp1 : k * p.1 ≤ N := le_trans (Nat.mul_le_mul_left k hp1.2) (Nat.mul_div_le N k)
            have hkp2 : k * p.2 ≤ N := le_trans (Nat.mul_le_mul_left k hp2.2) (Nat.mul_div_le N k)
            have hM_nat : M ≤ 3 * N ^ 3 := by
              have h1 : k * p.1 ^ 3 ≤ N ^ 3 := by
                calc k * p.1 ^ 3 = (k * p.1) * p.1 ^ 2 := by ring
                  _ ≤ N * N ^ 2 := Nat.mul_le_mul hkp1 (Nat.pow_le_pow_left hp1_le 2)
                  _ = N ^ 3 := by ring
              have h2 : k * (2 * p.2 ^ 3) ≤ 2 * N ^ 3 := by
                calc k * (2 * p.2 ^ 3) = 2 * ((k * p.2) * p.2 ^ 2) := by ring
                  _ ≤ 2 * (N * N ^ 2) := Nat.mul_le_mul_left 2
                      (Nat.mul_le_mul hkp2 (Nat.pow_le_pow_left hp2_le 2))
                  _ = 2 * N ^ 3 := by ring
              calc M = k * p.1 ^ 3 + k * (2 * p.2 ^ 3) := by dsimp [M]; ring
                _ ≤ N ^ 3 + 2 * N ^ 3 := Nat.add_le_add h1 h2
                _ = 3 * N ^ 3 := by ring
            exact_mod_cast hM_nat
          have h4_le : (4 ^ M.primeFactors.card : ℝ) ≤ C₀ * (3 : ℝ) ^ η * (N : ℝ) ^ (3 * η) := by
            have h1 := hC₀ M hM_pos
            have h2 : (M : ℝ) ^ η ≤ (3 * (N : ℝ) ^ 3) ^ η :=
              Real.rpow_le_rpow (Nat.cast_nonneg M) hM_le hη.le
            have h3 : (3 * (N : ℝ) ^ 3) ^ η = (3 : ℝ) ^ η * (N : ℝ) ^ (3 * η) := by
              rw [Real.mul_rpow (by norm_num) (pow_nonneg (Nat.cast_nonneg N) 3),
                  ← Real.rpow_natCast (N : ℝ) 3, ← Real.rpow_mul (Nat.cast_nonneg N)]
              norm_num
            have hmul := mul_le_mul_of_nonneg_left (h3 ▸ h2) hC₀_pos.le
            linarith [show C₀ * ((3 : ℝ) ^ η * (N : ℝ) ^ (3 * η)) =
                C₀ * (3 : ℝ) ^ η * (N : ℝ) ^ (3 * η) by ring]
          exact le_trans hsum_M h4_le
      _ = (box.card : ℝ) * (C₀ * (3 : ℝ) ^ η * (N : ℝ) ^ (3 * η)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((N : ℝ) ^ 2 * (1 / (k : ℝ) ^ 2)) * (C₀ * (3 : ℝ) ^ η * (N : ℝ) ^ (3 * η)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have hbox_card : (box.card : ℝ) = ((N / k : ℕ) : ℝ) ^ 2 := by
            dsimp [box]
            rw [Finset.card_product, Nat.card_Icc]
            have : N / k + 1 - 1 = N / k := Nat.add_sub_cancel (N / k) 1
            rw [this, Nat.cast_mul, sq]
          rw [hbox_card]
          have hq_le : ((N / k : ℕ) : ℝ) ≤ (N : ℝ) / (k : ℝ) := by
            rw [le_div_iff₀ hk_posR]; exact_mod_cast Nat.div_mul_le_self N k
          have hsq := pow_le_pow_left₀ (Nat.cast_nonneg _) hq_le 2
          linarith [show ((N : ℝ) / (k : ℝ)) ^ 2 = (N : ℝ) ^ 2 * (1 / (k : ℝ) ^ 2) by ring]
      _ = C₀ * (3 : ℝ) ^ η * (N : ℝ) ^ (3 * η) * ((N : ℝ) ^ 2 * (1 / (k : ℝ) ^ 2)) := by ring
  calc (∑ k ∈ Finset.Icc (K₀ + 1) N,
          ∑ d ∈ (Finset.Icc 1 D).filter Squarefree, largeKLatticeSum N d k)
      ≤ ∑ k ∈ Finset.Icc (K₀ + 1) N,
          (C₀ * (3 : ℝ) ^ η * (N : ℝ) ^ (3 * η) * (N : ℝ) ^ 2) * (1 / (k : ℝ) ^ 2) := by
        refine Finset.sum_le_sum (fun k hk => ?_)
        linarith [hper_k k hk]
    _ = (C₀ * (3 : ℝ) ^ η * (N : ℝ) ^ (3 * η) * (N : ℝ) ^ 2) *
          ∑ k ∈ Finset.Icc (K₀ + 1) N, (1 : ℝ) / (k : ℝ) ^ 2 := by
        rw [Finset.mul_sum]
    _ ≤ (C₀ * (3 : ℝ) ^ η * (N : ℝ) ^ (3 * η) * (N : ℝ) ^ 2) * (2 / (K₀ : ℝ)) :=
        mul_le_mul_of_nonneg_left (sum_inv_sq_Icc_tail_le K₀ N hK₀) (by positivity)
    _ = (2 * C₀ * (3 : ℝ) ^ η) * (N : ℝ) ^ (2 + 3 * η) / (K₀ : ℝ) := by
        have hrpow : (N : ℝ) ^ (2 + 3 * η) = (N : ℝ) ^ 2 * (N : ℝ) ^ (3 * η) := by
          rw [Real.rpow_add hN_posR, Real.rpow_two]
        rw [hrpow]; ring

/-! ## Section 4: Averaged Two-Sided Large-Moduli Type I Asymptotic -/

/-- Parameterized averaged two-sided Type I asymptotic over squarefree d <= D,
    splitting the Mobius inversion sum at K0 with 1 <= K0 <= N. -/
theorem sum_abs_coprimeCubicDivSet_sub_main_le_split {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N D K₀ : ℕ), 1 ≤ N → 1 ≤ D → 1 ≤ K₀ → K₀ ≤ N →
      (∑ d ∈ (Finset.Icc 1 D).filter Squarefree,
        |((coprimeCubicDivSet N d).card : ℝ) -
          coprimeLatticeDensity 1 * typeIDensity d * (N : ℝ) ^ 2|) ≤
        C * ((N : ℝ) * (K₀ : ℝ) * (D : ℝ) ^ ((1 : ℝ) / 2 + ε) +
             (K₀ : ℝ) * (D : ℝ) * (Real.log (D : ℝ) + 1) ^ 2 +
             (N : ℝ) ^ 2 / (K₀ : ℝ) * (D : ℝ) ^ (2 * η) * (Real.log (D : ℝ) + 1) +
             (N : ℝ) ^ (2 + 3 * η) / (K₀ : ℝ)) := by
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := sum_invShortestVecSum_le hε
  obtain ⟨C₂, hC₂_pos, hC₂⟩ := four_pow_primeFactors_card_le_rpow hη
  obtain ⟨C₃, hC₃_pos, hC₃⟩ := sum_large_k_latticeBoxSet_tail_le hη
  let C : ℝ := max (max (8 * C₁) 1) (max (4 * C₂ ^ 2) C₃)
  have hC_pos : 0 < C := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1)
    (le_trans (le_max_right _ _) (le_max_left _ _))
  refine ⟨C, hC_pos, fun N D K₀ hN hD hK₀ hK₀N => ?_⟩
  have hK₀_posR : (0 : ℝ) < (K₀ : ℝ) := by exact_mod_cast hK₀
  -- Per-modulus decomposition into small-k error + density tail + large-k count tail.
  have hper_d : ∀ d ∈ (Finset.Icc 1 D).filter Squarefree,
      |((coprimeCubicDivSet N d).card : ℝ) -
        coprimeLatticeDensity 1 * typeIDensity d * (N : ℝ) ^ 2| ≤
      (8 * (N : ℝ) * (K₀ : ℝ) * invShortestVecSum d + (K₀ : ℝ) * (rhoCubic d : ℝ)) +
      (4 * (N : ℝ) ^ 2 / (K₀ : ℝ) *
        ((rhoCubic d : ℝ) * (d.divisors.card : ℝ) / (d : ℝ))) +
      (∑ k ∈ Finset.Icc (K₀ + 1) N, largeKLatticeSum N d k) := by
    intro d hd
    have hd_sqf : Squarefree d := (Finset.mem_filter.mp hd).2
    have hd0 : d ≠ 0 := hd_sqf.ne_zero
    have hd_pos : 0 < d := Nat.pos_of_ne_zero hd0
    have : NeZero d := ⟨hd0⟩
    have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
    rw [coprimeCubicDivSet_card_eq_sum N d, Nat.cast_sum]
    have hmain : coprimeLatticeDensity 1 * typeIDensity d * (N : ℝ) ^ 2 =
        ∑ _r ∈ cubicCongRoots d, coprimeLatticeDensity d * (N : ℝ) ^ 2 := by
      rw [Finset.sum_const, nsmul_eq_mul, ← rhoCubic_eq_card, coprimeLatticeDensity_eq_of_squarefree hd_sqf]
      unfold typeIDensity
      ring
    rw [hmain, ← Finset.sum_sub_distrib]
    let f : ℕ → ℝ := fun k =>
      if k = 0 then 0 else ((moebius k : ℤ) : ℝ) * (Nat.gcd k d : ℝ) / ((k : ℝ) ^ 2 * (d : ℝ))
    have hf_sum : Summable f := summable_coprimeLatticeDensity d
    have hf_split : coprimeLatticeDensity d =
        (∑ k ∈ Finset.Icc 1 K₀, f k) + ∑' k : ℕ, f (k + (K₀ + 1)) := by
      unfold coprimeLatticeDensity
      have h1 := (hf_sum.sum_add_tsum_nat_add (K₀ + 1)).symm
      have hrange : (∑ k ∈ Finset.range (K₀ + 1), f k) = ∑ k ∈ Finset.Icc 1 K₀, f k := by
        have hr : Finset.range (K₀ + 1) = insert 0 (Finset.Icc 1 K₀) := by
          ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
        rw [hr, Finset.sum_insert (by simp)]
        have hf0 : f 0 = 0 := by simp [f]
        rw [hf0, zero_add]
      rw [← hrange]
      exact h1
    have hIcc_split : Finset.Icc 1 N = Finset.Icc 1 K₀ ∪ Finset.Icc (K₀ + 1) N := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hIcc_disj : Disjoint (Finset.Icc 1 K₀) (Finset.Icc (K₀ + 1) N) := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      have := (Finset.mem_Icc.mp hk1).2
      have := (Finset.mem_Icc.mp hk2).1
      omega
    -- Per-root bound.
    have hper_r : ∀ r ∈ cubicCongRoots d,
        |((coprimeLatticeBoxSet N d (r.val : ℤ)).card : ℝ) -
          coprimeLatticeDensity d * (N : ℝ) ^ 2| ≤
        (K₀ : ℝ) * (8 * (N : ℝ) / (shortestVecNorm d (r.val : ℤ) : ℝ) + 1) +
        4 * (N : ℝ) ^ 2 / (K₀ : ℝ) * ((d.divisors.card : ℝ) / (d : ℝ)) +
        ∑ k ∈ Finset.Icc (K₀ + 1) N,
          ((latticeBoxSet (N / k) (d / Nat.gcd k d) (r.val : ℤ)).card : ℝ) := by
      intro r _
      rw [coprimeLatticeBoxSet_card_eq_moebius_sum N d hd_pos (r.val : ℤ),
          hIcc_split, Finset.sum_union hIcc_disj, hf_split, add_mul, Finset.sum_mul]
      set S_small := ∑ k ∈ Finset.Icc 1 K₀,
        ((moebius k : ℤ) : ℝ) * ((latticeBoxSet (N / k) (d / Nat.gcd k d) (r.val : ℤ)).card : ℝ)
      set S_large := ∑ k ∈ Finset.Icc (K₀ + 1) N,
        ((moebius k : ℤ) : ℝ) * ((latticeBoxSet (N / k) (d / Nat.gcd k d) (r.val : ℤ)).card : ℝ)
      set M_small := ∑ k ∈ Finset.Icc 1 K₀, f k * (N : ℝ) ^ 2
      set M_tail := (∑' k : ℕ, f (k + (K₀ + 1))) * (N : ℝ) ^ 2
      have hrearr : (S_small + S_large) - (M_small + M_tail) =
          (S_small - M_small) + (-M_tail) + S_large := by ring
      rw [hrearr]
      have htri1 := abs_add_le ((S_small - M_small) + (-M_tail)) S_large
      have htri2 := abs_add_le (S_small - M_small) (-M_tail)
      rw [abs_neg] at htri2
      -- Bound |S_small - M_small|.
      have hsmall_le : |S_small - M_small| ≤
          (K₀ : ℝ) * (8 * (N : ℝ) / (shortestVecNorm d (r.val : ℤ) : ℝ) + 1) := by
        dsimp [S_small, M_small]
        rw [← Finset.sum_sub_distrib]
        calc |∑ k ∈ Finset.Icc 1 K₀,
                (((moebius k : ℤ) : ℝ) *
                    ((latticeBoxSet (N / k) (d / Nat.gcd k d) (r.val : ℤ)).card : ℝ) -
                  f k * (N : ℝ) ^ 2)|
            ≤ ∑ k ∈ Finset.Icc 1 K₀,
                |((moebius k : ℤ) : ℝ) *
                    ((latticeBoxSet (N / k) (d / Nat.gcd k d) (r.val : ℤ)).card : ℝ) -
                  f k * (N : ℝ) ^ 2| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _k ∈ Finset.Icc 1 K₀,
                (8 * (N : ℝ) / (shortestVecNorm d (r.val : ℤ) : ℝ) + 1) := by
              refine Finset.sum_le_sum (fun k hk => ?_)
              have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
              have hk0 : k ≠ 0 := by omega
              have hk_pos : 0 < k := by omega
              have hk_posR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_pos
              have hg_pos : 0 < Nat.gcd k d := Nat.gcd_pos_of_pos_left d hk_pos
              have hg_dvd_d : Nat.gcd k d ∣ d := Nat.gcd_dvd_right k d
              have hdg_R : ((d / Nat.gcd k d : ℕ) : ℝ) = (d : ℝ) / (Nat.gcd k d : ℝ) := by
                have hmulR : ((d / Nat.gcd k d : ℕ) : ℝ) * (Nat.gcd k d : ℝ) = (d : ℝ) := by
                  exact_mod_cast Nat.div_mul_cancel hg_dvd_d
                rw [eq_div_iff (by exact_mod_cast hg_pos.ne')]
                exact hmulR
              have hfk_eq : f k * (N : ℝ) ^ 2 =
                  ((moebius k : ℤ) : ℝ) *
                    (((N : ℝ) / (k : ℝ)) ^ 2 / ((d / Nat.gcd k d : ℕ) : ℝ)) := by
                dsimp [f]
                rw [ite_eq_right_iff.mpr (fun h => absurd h hk0), hdg_R]
                have hgR_ne : (Nat.gcd k d : ℝ) ≠ 0 := by exact_mod_cast hg_pos.ne'
                field_simp [hk_posR.ne', hdR.ne', hgR_ne]
              rw [hfk_eq, ← mul_sub, abs_mul]
              have h1 := abs_latticeBoxSet_div_sub_real_le N d k hd_pos hk_pos (r.val : ℤ)
              calc |((moebius k : ℤ) : ℝ)| *
                      |((latticeBoxSet (N / k) (d / Nat.gcd k d) (r.val : ℤ)).card : ℝ) -
                        ((N : ℝ) / (k : ℝ)) ^ 2 / ((d / Nat.gcd k d : ℕ) : ℝ)|
                  ≤ 1 * (8 * (N : ℝ) / (shortestVecNorm d (r.val : ℤ) : ℝ) + 1) :=
                    mul_le_mul (abs_moebius_le_one k) h1 (abs_nonneg _) (by norm_num)
                _ = 8 * (N : ℝ) / (shortestVecNorm d (r.val : ℤ) : ℝ) + 1 := one_mul _
          _ = (K₀ : ℝ) * (8 * (N : ℝ) / (shortestVecNorm d (r.val : ℤ) : ℝ) + 1) := by
              rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
              have : K₀ + 1 - 1 = K₀ := by omega
              rw [this]
      -- Bound |M_tail|.
      have htail_le : |M_tail| ≤ 4 * (N : ℝ) ^ 2 / (K₀ : ℝ) * ((d.divisors.card : ℝ) / (d : ℝ)) := by
        dsimp [M_tail]
        rw [abs_mul, abs_of_nonneg (sq_nonneg (N : ℝ))]
        have ht := abs_coprimeLatticeDensity_tail_le d K₀ hd_pos hK₀
        have hmul := mul_le_mul_of_nonneg_right ht (sq_nonneg (N : ℝ))
        linarith [show 4 * (d.divisors.card : ℝ) / ((K₀ : ℝ) * (d : ℝ)) * (N : ℝ) ^ 2 =
            4 * (N : ℝ) ^ 2 / (K₀ : ℝ) * ((d.divisors.card : ℝ) / (d : ℝ)) by ring]
      -- Bound |S_large|.
      have hlarge_le : |S_large| ≤ ∑ k ∈ Finset.Icc (K₀ + 1) N,
          ((latticeBoxSet (N / k) (d / Nat.gcd k d) (r.val : ℤ)).card : ℝ) := by
        dsimp [S_large]
        calc |∑ k ∈ Finset.Icc (K₀ + 1) N,
                ((moebius k : ℤ) : ℝ) *
                  ((latticeBoxSet (N / k) (d / Nat.gcd k d) (r.val : ℤ)).card : ℝ)|
            ≤ ∑ k ∈ Finset.Icc (K₀ + 1) N,
                |((moebius k : ℤ) : ℝ) *
                  ((latticeBoxSet (N / k) (d / Nat.gcd k d) (r.val : ℤ)).card : ℝ)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ k ∈ Finset.Icc (K₀ + 1) N,
                ((latticeBoxSet (N / k) (d / Nat.gcd k d) (r.val : ℤ)).card : ℝ) := by
              refine Finset.sum_le_sum (fun k _ => ?_)
              have hcard_abs : |((latticeBoxSet (N / k) (d / Nat.gcd k d) (r.val : ℤ)).card : ℝ)| =
                  ((latticeBoxSet (N / k) (d / Nat.gcd k d) (r.val : ℤ)).card : ℝ) :=
                abs_of_nonneg (Nat.cast_nonneg _)
              rw [abs_mul, hcard_abs]
              calc |((moebius k : ℤ) : ℝ)| *
                      ((latticeBoxSet (N / k) (d / Nat.gcd k d) (r.val : ℤ)).card : ℝ)
                  ≤ 1 * ((latticeBoxSet (N / k) (d / Nat.gcd k d) (r.val : ℤ)).card : ℝ) :=
                    mul_le_mul_of_nonneg_right (abs_moebius_le_one k) (Nat.cast_nonneg _)
                _ = ((latticeBoxSet (N / k) (d / Nat.gcd k d) (r.val : ℤ)).card : ℝ) := one_mul _
      linarith
    -- Sum hper_r over r in cubicCongRoots d.
    calc |∑ r ∈ cubicCongRoots d,
            (((coprimeLatticeBoxSet N d (r.val : ℤ)).card : ℝ) -
              coprimeLatticeDensity d * (N : ℝ) ^ 2)|
        ≤ ∑ r ∈ cubicCongRoots d,
            |((coprimeLatticeBoxSet N d (r.val : ℤ)).card : ℝ) -
              coprimeLatticeDensity d * (N : ℝ) ^ 2| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ r ∈ cubicCongRoots d,
            ((K₀ : ℝ) * (8 * (N : ℝ) / (shortestVecNorm d (r.val : ℤ) : ℝ) + 1) +
              4 * (N : ℝ) ^ 2 / (K₀ : ℝ) * ((d.divisors.card : ℝ) / (d : ℝ)) +
              ∑ k ∈ Finset.Icc (K₀ + 1) N,
                ((latticeBoxSet (N / k) (d / Nat.gcd k d) (r.val : ℤ)).card : ℝ)) :=
          Finset.sum_le_sum hper_r
      _ = (8 * (N : ℝ) * (K₀ : ℝ) * invShortestVecSum d + (K₀ : ℝ) * (rhoCubic d : ℝ)) +
          (4 * (N : ℝ) ^ 2 / (K₀ : ℝ) *
            ((rhoCubic d : ℝ) * (d.divisors.card : ℝ) / (d : ℝ))) +
          (∑ k ∈ Finset.Icc (K₀ + 1) N, largeKLatticeSum N d k) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_comm]
          have hinv_eq : invShortestVecSum d =
              ∑ r ∈ cubicCongRoots d, (1 : ℝ) / (shortestVecNorm d (r.val : ℤ) : ℝ) := by
            unfold invShortestVecSum; simp [hd0]
          have h1 : (∑ r ∈ cubicCongRoots d,
              (K₀ : ℝ) * (8 * (N : ℝ) / (shortestVecNorm d (r.val : ℤ) : ℝ) + 1)) =
              8 * (N : ℝ) * (K₀ : ℝ) * invShortestVecSum d + (K₀ : ℝ) * (rhoCubic d : ℝ) := by
            have hmid : (∑ r ∈ cubicCongRoots d,
                8 * (N : ℝ) / (shortestVecNorm d (r.val : ℤ) : ℝ)) =
                (8 * (N : ℝ)) * ∑ r ∈ cubicCongRoots d,
                  (1 : ℝ) / (shortestVecNorm d (r.val : ℤ) : ℝ) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl (fun _ _ => by ring)
            rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
                mul_one, ← rhoCubic_eq_card, hinv_eq, hmid]
            ring
          have h2 : (∑ _r ∈ cubicCongRoots d,
              4 * (N : ℝ) ^ 2 / (K₀ : ℝ) * ((d.divisors.card : ℝ) / (d : ℝ))) =
              4 * (N : ℝ) ^ 2 / (K₀ : ℝ) *
                ((rhoCubic d : ℝ) * (d.divisors.card : ℝ) / (d : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul, ← rhoCubic_eq_card]; ring
          have h3 : (∑ k ∈ Finset.Icc (K₀ + 1) N, ∑ r ∈ cubicCongRoots d,
              ((latticeBoxSet (N / k) (d / Nat.gcd k d) (r.val : ℤ)).card : ℝ)) =
              ∑ k ∈ Finset.Icc (K₀ + 1) N, largeKLatticeSum N d k := by
            refine Finset.sum_congr rfl (fun k _ => ?_)
            unfold largeKLatticeSum; simp [hd0]
          rw [h1, h2, h3]
  -- Sum hper_d over d in (Icc 1 D).filter Squarefree.
  have hsum_all := Finset.sum_le_sum hper_d
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum] at hsum_all
  -- Term 1: 8 * N * K0 * sum invShortestVecSum d <= 8 * C1 * N * K0 * D^(1/2 + eps).
  have hT1 : 8 * (N : ℝ) * (K₀ : ℝ) *
      (∑ d ∈ (Finset.Icc 1 D).filter Squarefree, invShortestVecSum d) ≤
      (8 * C₁) * ((N : ℝ) * (K₀ : ℝ) * (D : ℝ) ^ ((1 : ℝ) / 2 + ε)) := by
    have := mul_le_mul_of_nonneg_left (hC₁ D hD) (by positivity : (0 : ℝ) ≤ 8 * (N : ℝ) * (K₀ : ℝ))
    linarith [show 8 * (N : ℝ) * (K₀ : ℝ) * (C₁ * (D : ℝ) ^ ((1 : ℝ) / 2 + ε)) =
        (8 * C₁) * ((N : ℝ) * (K₀ : ℝ) * (D : ℝ) ^ ((1 : ℝ) / 2 + ε)) by ring]
  -- Term 2: K0 * sum rhoCubic d <= K0 * D * (log D + 1)^2.
  have hT2 : (K₀ : ℝ) * (∑ d ∈ (Finset.Icc 1 D).filter Squarefree, (rhoCubic d : ℝ)) ≤
      1 * ((K₀ : ℝ) * (D : ℝ) * (Real.log (D : ℝ) + 1) ^ 2) := by
    have hrho : (∑ d ∈ (Finset.Icc 1 D).filter Squarefree, (rhoCubic d : ℝ)) ≤
        (D : ℝ) * (Real.log (D : ℝ) + 1) ^ 2 := by
      have h1 : (∑ d ∈ (Finset.Icc 1 D).filter Squarefree, (rhoCubic d : ℝ)) ≤
          ∑ d ∈ (Finset.Icc 1 D).filter Squarefree, (tau3 d : ℝ) :=
        Finset.sum_le_sum (fun d hd => by
          exact_mod_cast rhoCubic_le_tau3_of_squarefree (Finset.mem_filter.mp hd).2)
      have h2 : (∑ d ∈ (Finset.Icc 1 D).filter Squarefree, (tau3 d : ℝ)) ≤
          ∑ d ∈ Finset.Icc 1 D, (tau3 d : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun _ _ _ => Nat.cast_nonneg _)
      exact le_trans (le_trans h1 h2) (sum_tau3_Icc_le D hD)
    have := mul_le_mul_of_nonneg_left hrho (Nat.cast_nonneg K₀)
    linarith [show (K₀ : ℝ) * ((D : ℝ) * (Real.log (D : ℝ) + 1) ^ 2) =
        1 * ((K₀ : ℝ) * (D : ℝ) * (Real.log (D : ℝ) + 1) ^ 2) by ring]
  -- Term 3: 4 * N^2 / K0 * sum rhoCubic d * tau(d) / d <= (4 * C2^2) * N^2/K0 * D^(2*eta) * (log D + 1).
  have hT3 : 4 * (N : ℝ) ^ 2 / (K₀ : ℝ) *
      (∑ d ∈ (Finset.Icc 1 D).filter Squarefree,
        (rhoCubic d : ℝ) * (d.divisors.card : ℝ) / (d : ℝ)) ≤
      (4 * C₂ ^ 2) * ((N : ℝ) ^ 2 / (K₀ : ℝ) * (D : ℝ) ^ (2 * η) * (Real.log (D : ℝ) + 1)) := by
    have hD_posR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
    have hsum_d : (∑ d ∈ (Finset.Icc 1 D).filter Squarefree,
        (rhoCubic d : ℝ) * (d.divisors.card : ℝ) / (d : ℝ)) ≤
        C₂ ^ 2 * (D : ℝ) ^ (2 * η) * (Real.log (D : ℝ) + 1) := by
      calc (∑ d ∈ (Finset.Icc 1 D).filter Squarefree,
              (rhoCubic d : ℝ) * (d.divisors.card : ℝ) / (d : ℝ))
          ≤ ∑ d ∈ (Finset.Icc 1 D).filter Squarefree,
              (C₂ ^ 2 * (D : ℝ) ^ (2 * η)) * (1 / (d : ℝ)) := by
            refine Finset.sum_le_sum (fun d hd => ?_)
            have hd_mem := Finset.mem_filter.mp hd
            have hd_pos : 0 < d := by have := (Finset.mem_Icc.mp hd_mem.1).1; omega
            have hd_leD : d ≤ D := (Finset.mem_Icc.mp hd_mem.1).2
            have hd_sqf : Squarefree d := hd_mem.2
            have hrho4 : (rhoCubic d : ℝ) ≤ (4 ^ d.primeFactors.card : ℝ) := by
              have h1 := rhoCubic_le_three_pow_of_squarefree hd_sqf
              have h2 : 3 ^ d.primeFactors.card ≤ 4 ^ d.primeFactors.card :=
                Nat.pow_le_pow_left (by norm_num : 3 ≤ 4) _
              exact_mod_cast le_trans h1 h2
            have htau4 : (d.divisors.card : ℝ) ≤ (4 ^ d.primeFactors.card : ℝ) := by
              exact_mod_cast divisors_card_le_four_pow_of_squarefree hd_sqf
            have h4D : (4 ^ d.primeFactors.card : ℝ) ≤ C₂ * (D : ℝ) ^ η := by
              have h1 := hC₂ d hd_pos
              have h2 : (d : ℝ) ^ η ≤ (D : ℝ) ^ η :=
                Real.rpow_le_rpow (Nat.cast_nonneg d) (by exact_mod_cast hd_leD) hη.le
              exact le_trans h1 (mul_le_mul_of_nonneg_left h2 hC₂_pos.le)
            have hprod : (rhoCubic d : ℝ) * (d.divisors.card : ℝ) ≤ C₂ ^ 2 * (D : ℝ) ^ (2 * η) := by
              have hmul := mul_le_mul (le_trans hrho4 h4D) (le_trans htau4 h4D)
                (Nat.cast_nonneg _) (by positivity)
              have hrpow : (D : ℝ) ^ η * (D : ℝ) ^ η = (D : ℝ) ^ (2 * η) := by
                rw [← Real.rpow_add hD_posR]; congr 1; ring
              have hmul' : (C₂ * (D : ℝ) ^ η) * (C₂ * (D : ℝ) ^ η) = C₂ ^ 2 * (D : ℝ) ^ (2 * η) := by
                rw [← hrpow]; ring
              linarith
            have hdiv := div_le_div_of_nonneg_right hprod (Nat.cast_nonneg d)
            linarith [show C₂ ^ 2 * (D : ℝ) ^ (2 * η) / (d : ℝ) =
                (C₂ ^ 2 * (D : ℝ) ^ (2 * η)) * (1 / (d : ℝ)) by ring]
        _ = (C₂ ^ 2 * (D : ℝ) ^ (2 * η)) *
              ∑ d ∈ (Finset.Icc 1 D).filter Squarefree, (1 : ℝ) / (d : ℝ) := by
            rw [Finset.mul_sum]
        _ ≤ (C₂ ^ 2 * (D : ℝ) ^ (2 * η)) * ∑ d ∈ Finset.Icc 1 D, (1 : ℝ) / (d : ℝ) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun _ _ _ => by positivity)
        _ ≤ (C₂ ^ 2 * (D : ℝ) ^ (2 * η)) * (Real.log (D : ℝ) + 1) :=
            mul_le_mul_of_nonneg_left (sum_inv_Icc_le_log_add_one D hD) (by positivity)
    have hmul := mul_le_mul_of_nonneg_left hsum_d (by positivity : (0 : ℝ) ≤ 4 * (N : ℝ) ^ 2 / (K₀ : ℝ))
    linarith [show 4 * (N : ℝ) ^ 2 / (K₀ : ℝ) * (C₂ ^ 2 * (D : ℝ) ^ (2 * η) * (Real.log (D : ℝ) + 1)) =
        (4 * C₂ ^ 2) * ((N : ℝ) ^ 2 / (K₀ : ℝ) * (D : ℝ) ^ (2 * η) * (Real.log (D : ℝ) + 1)) by ring]
  -- Term 4: large-k count tail <= C3 * N^(2 + 3*eta) / K0.
  have hT4 := hC₃ N D K₀ hN hD hK₀
  -- Combine all 4 terms with C = max (max (8*C1) 1) (max (4*C2^2) C3).
  have h8C1_le : 8 * C₁ ≤ C := le_trans (le_max_left _ _) (le_max_left _ _)
  have h1_le : (1 : ℝ) ≤ C := le_trans (le_max_right _ _) (le_max_left _ _)
  have h4C2_le : 4 * C₂ ^ 2 ≤ C := le_trans (le_max_left _ _) (le_max_right _ _)
  have hC3_le : C₃ ≤ C := le_trans (le_max_right _ _) (le_max_right _ _)
  have hlogD_nn : 0 ≤ Real.log (D : ℝ) := Real.log_nonneg (by exact_mod_cast hD)
  have hA1 : (8 * C₁) * ((N : ℝ) * (K₀ : ℝ) * (D : ℝ) ^ ((1 : ℝ) / 2 + ε)) ≤
      C * ((N : ℝ) * (K₀ : ℝ) * (D : ℝ) ^ ((1 : ℝ) / 2 + ε)) :=
    mul_le_mul_of_nonneg_right h8C1_le (by positivity)
  have hA2 : 1 * ((K₀ : ℝ) * (D : ℝ) * (Real.log (D : ℝ) + 1) ^ 2) ≤
      C * ((K₀ : ℝ) * (D : ℝ) * (Real.log (D : ℝ) + 1) ^ 2) :=
    mul_le_mul_of_nonneg_right h1_le (by positivity)
  have hA3 : (4 * C₂ ^ 2) * ((N : ℝ) ^ 2 / (K₀ : ℝ) * (D : ℝ) ^ (2 * η) * (Real.log (D : ℝ) + 1)) ≤
      C * ((N : ℝ) ^ 2 / (K₀ : ℝ) * (D : ℝ) ^ (2 * η) * (Real.log (D : ℝ) + 1)) :=
    mul_le_mul_of_nonneg_right h4C2_le (by positivity)
  have hA4 : C₃ * (N : ℝ) ^ (2 + 3 * η) / (K₀ : ℝ) ≤
      C * ((N : ℝ) ^ (2 + 3 * η) / (K₀ : ℝ)) := by
    have := mul_le_mul_of_nonneg_right hC3_le (by positivity : (0 : ℝ) ≤ (N : ℝ) ^ (2 + 3 * η) / (K₀ : ℝ))
    linarith [show C₃ * ((N : ℝ) ^ (2 + 3 * η) / (K₀ : ℝ)) =
        C₃ * (N : ℝ) ^ (2 + 3 * η) / (K₀ : ℝ) by ring]
  linarith

/-! ## Section 5: Power-Saving Averaged Type I Asymptotic up to D <= N^(2 - delta) -/

/-- Elementary logarithm-vs-power bound: log x <= x^alpha / alpha for x >= 1 and alpha > 0. -/
lemma log_le_rpow_div {α x : ℝ} (hα : 0 < α) (hx : 1 ≤ x) :
    Real.log x ≤ x ^ α / α := by
  have hx_pos : 0 < x := by linarith
  have hxa_pos : 0 < x ^ α := Real.rpow_pos_of_pos hx_pos α
  have h1 : Real.log (x ^ α) ≤ x ^ α - 1 := Real.log_le_sub_one_of_pos hxa_pos
  rw [Real.log_rpow hx_pos] at h1
  rw [le_div_iff₀ hα]
  linarith

/-- Main Theorem of Module 4E (Two-Sided Large-Moduli Type I Level of Distribution):
    For every 0 < delta < 1, there exist C > 0 and theta > 0 such that for all
    N >= 2 and 1 <= D <= N^(2 - delta),
      sum_{d <= D, sqf} |#(coprimeCubicDivSet N d) - c_cop(1) * typeIDensity d * N^2|
        <= C * N^(2 - theta). -/
theorem sum_abs_coprimeCubicDivSet_sub_main_power_saving {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ (C θ : ℝ), 0 < C ∧ 0 < θ ∧ ∀ (N D : ℕ), 2 ≤ N → 1 ≤ D →
      (D : ℝ) ≤ (N : ℝ) ^ (2 - δ) →
      (∑ d ∈ (Finset.Icc 1 D).filter Squarefree,
        |((coprimeCubicDivSet N d).card : ℝ) -
          coprimeLatticeDensity 1 * typeIDensity d * (N : ℝ) ^ 2|) ≤
        C * (N : ℝ) ^ (2 - θ) := by
  let ε : ℝ := δ / 8
  let η : ℝ := δ / 64
  let θ : ℝ := δ / 32
  have hε : 0 < ε := by positivity
  have hη : 0 < η := by positivity
  have hθ : 0 < θ := by positivity
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := sum_abs_coprimeCubicDivSet_sub_main_le_split hε hη
  let L₁ : ℝ := 2 / (δ / 32) + 1
  have hL₁_pos : 0 < L₁ := by positivity
  refine ⟨C₀ * (1 + L₁ ^ 2 + 2 * L₁ + 2), θ, by positivity, hθ, fun N D hN hD hD_le => ?_⟩
  have hN1 : 1 ≤ N := by omega
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  -- Choose K0 = floor(N^(delta / 8)).
  let K₀ : ℕ := Nat.floor ((N : ℝ) ^ (δ / 8))
  have hNpow_ge1 : (1 : ℝ) ≤ (N : ℝ) ^ (δ / 8) := Real.one_le_rpow hN_ge1 (by positivity)
  have hNpow_leN : (N : ℝ) ^ (δ / 8) ≤ (N : ℝ) := by
    calc (N : ℝ) ^ (δ / 8) ≤ (N : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith)
      _ = (N : ℝ) := Real.rpow_one _
  have hK₀_ge1 : 1 ≤ K₀ := Nat.le_floor (by exact_mod_cast hNpow_ge1)
  have hK₀_leR : (K₀ : ℝ) ≤ (N : ℝ) ^ (δ / 8) := Nat.floor_le (by positivity)
  have hK₀_leN : K₀ ≤ N := by
    have : (K₀ : ℝ) ≤ (N : ℝ) := le_trans hK₀_leR hNpow_leN
    exact_mod_cast this
  have hK₀_ge_half : (N : ℝ) ^ (δ / 8) / 2 ≤ (K₀ : ℝ) := by
    have hlt := Nat.lt_floor_add_one ((N : ℝ) ^ (δ / 8))
    have hK1 : (1 : ℝ) ≤ (K₀ : ℝ) := by exact_mod_cast hK₀_ge1
    change (N : ℝ) ^ (δ / 8) < (K₀ : ℝ) + 1 at hlt
    linarith
  have hK₀_posR : (0 : ℝ) < (K₀ : ℝ) := by exact_mod_cast hK₀_ge1
  -- Log bound: log D + 1 <= L1 * N^(delta / 32).
  have hlogD_le : Real.log (D : ℝ) + 1 ≤ L₁ * (N : ℝ) ^ (δ / 32) := by
    have h1 : Real.log (D : ℝ) ≤ Real.log ((N : ℝ) ^ (2 - δ)) :=
      Real.log_le_log hD_pos hD_le
    rw [Real.log_rpow hN_pos] at h1
    have hlogN_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN_ge1
    have h2 : (2 - δ) * Real.log (N : ℝ) ≤ 2 * Real.log (N : ℝ) := by nlinarith
    have h3 : Real.log (N : ℝ) ≤ (N : ℝ) ^ (δ / 32) / (δ / 32) :=
      log_le_rpow_div (by positivity) hN_ge1
    have h4 : (1 : ℝ) ≤ (N : ℝ) ^ (δ / 32) := Real.one_le_rpow hN_ge1 (by positivity)
    dsimp [L₁]
    linarith [show 2 * ((N : ℝ) ^ (δ / 32) / (δ / 32)) = (2 / (δ / 32)) * (N : ℝ) ^ (δ / 32) by ring]
  have hlogD_nn : 0 ≤ Real.log (D : ℝ) := Real.log_nonneg (by exact_mod_cast hD)
  -- Bound each of the 4 terms in hC₀ by multiples of N^(2 - theta).
  have hB1 : (N : ℝ) * (K₀ : ℝ) * (D : ℝ) ^ ((1 : ℝ) / 2 + ε) ≤ 1 * (N : ℝ) ^ (2 - θ) := by
    have hDpow : (D : ℝ) ^ ((1 : ℝ) / 2 + ε) ≤ ((N : ℝ) ^ (2 - δ)) ^ ((1 : ℝ) / 2 + ε) :=
      Real.rpow_le_rpow hD_pos.le hD_le (by positivity)
    calc (N : ℝ) * (K₀ : ℝ) * (D : ℝ) ^ ((1 : ℝ) / 2 + ε)
        ≤ (N : ℝ) * (N : ℝ) ^ (δ / 8) * ((N : ℝ) ^ (2 - δ)) ^ ((1 : ℝ) / 2 + ε) := by
          gcongr
      _ = (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (δ / 8) * (N : ℝ) ^ ((2 - δ) * ((1 : ℝ) / 2 + ε)) := by
          rw [Real.rpow_one, ← Real.rpow_mul hN_pos.le]
      _ = (N : ℝ) ^ (1 + δ / 8 + (2 - δ) * ((1 : ℝ) / 2 + ε)) := by
          rw [← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]
      _ ≤ (N : ℝ) ^ (2 - θ) := by
          refine Real.rpow_le_rpow_of_exponent_le hN_ge1 ?_
          dsimp [ε, θ]; nlinarith
      _ = 1 * (N : ℝ) ^ (2 - θ) := (one_mul _).symm
  have hB2 : (K₀ : ℝ) * (D : ℝ) * (Real.log (D : ℝ) + 1) ^ 2 ≤ L₁ ^ 2 * (N : ℝ) ^ (2 - θ) := by
    have hsq : (Real.log (D : ℝ) + 1) ^ 2 ≤ (L₁ * (N : ℝ) ^ (δ / 32)) ^ 2 :=
      pow_le_pow_left₀ (by linarith) hlogD_le 2
    calc (K₀ : ℝ) * (D : ℝ) * (Real.log (D : ℝ) + 1) ^ 2
        ≤ (N : ℝ) ^ (δ / 8) * (N : ℝ) ^ (2 - δ) * (L₁ * (N : ℝ) ^ (δ / 32)) ^ 2 := by
          gcongr
      _ = L₁ ^ 2 * ((N : ℝ) ^ (δ / 8) * (N : ℝ) ^ (2 - δ) * ((N : ℝ) ^ (δ / 32)) ^ 2) := by ring
      _ = L₁ ^ 2 * (N : ℝ) ^ (δ / 8 + (2 - δ) + 2 * (δ / 32)) := by
          rw [← Real.rpow_natCast ((N : ℝ) ^ (δ / 32)) 2, ← Real.rpow_mul hN_pos.le,
              ← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]
          congr 2; push_cast; ring
      _ ≤ L₁ ^ 2 * (N : ℝ) ^ (2 - θ) := by
          refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN_ge1 ?_) (by positivity)
          dsimp [θ]; linarith
  have hB3 : (N : ℝ) ^ 2 / (K₀ : ℝ) * (D : ℝ) ^ (2 * η) * (Real.log (D : ℝ) + 1) ≤
      2 * L₁ * (N : ℝ) ^ (2 - θ) := by
    have hinvK : (1 : ℝ) / (K₀ : ℝ) ≤ 2 / (N : ℝ) ^ (δ / 8) := by
      rw [div_le_div_iff₀ hK₀_posR (by positivity)]; linarith
    have hDpow : (D : ℝ) ^ (2 * η) ≤ ((N : ℝ) ^ (2 - δ)) ^ (2 * η) :=
      Real.rpow_le_rpow hD_pos.le hD_le (by positivity)
    have hN2K : (N : ℝ) ^ 2 / (K₀ : ℝ) ≤ 2 * ((N : ℝ) ^ 2 / (N : ℝ) ^ (δ / 8)) := by
      have := mul_le_mul_of_nonneg_left hinvK (sq_nonneg (N : ℝ))
      linarith [show (N : ℝ) ^ 2 * (1 / (K₀ : ℝ)) = (N : ℝ) ^ 2 / (K₀ : ℝ) by ring,
                show (N : ℝ) ^ 2 * (2 / (N : ℝ) ^ (δ / 8)) = 2 * ((N : ℝ) ^ 2 / (N : ℝ) ^ (δ / 8)) by ring]
    calc (N : ℝ) ^ 2 / (K₀ : ℝ) * (D : ℝ) ^ (2 * η) * (Real.log (D : ℝ) + 1)
        ≤ (2 * ((N : ℝ) ^ 2 / (N : ℝ) ^ (δ / 8))) * ((N : ℝ) ^ (2 - δ)) ^ (2 * η) *
            (L₁ * (N : ℝ) ^ (δ / 32)) := by
          gcongr
      _ = 2 * L₁ * (((N : ℝ) ^ (2 : ℝ) / (N : ℝ) ^ (δ / 8)) *
            ((N : ℝ) ^ (2 - δ)) ^ (2 * η) * (N : ℝ) ^ (δ / 32)) := by
          rw [Real.rpow_two]; ring
      _ = 2 * L₁ * (N : ℝ) ^ (2 - δ / 8 + (2 - δ) * (2 * η) + δ / 32) := by
          rw [← Real.rpow_sub hN_pos, ← Real.rpow_mul hN_pos.le,
              ← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]
      _ ≤ 2 * L₁ * (N : ℝ) ^ (2 - θ) := by
          refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN_ge1 ?_) (by positivity)
          dsimp [η, θ]; nlinarith
  have hB4 : (N : ℝ) ^ (2 + 3 * η) / (K₀ : ℝ) ≤ 2 * (N : ℝ) ^ (2 - θ) := by
    have hinvK : (1 : ℝ) / (K₀ : ℝ) ≤ 2 / (N : ℝ) ^ (δ / 8) := by
      rw [div_le_div_iff₀ hK₀_posR (by positivity)]; linarith
    calc (N : ℝ) ^ (2 + 3 * η) / (K₀ : ℝ)
        = (N : ℝ) ^ (2 + 3 * η) * (1 / (K₀ : ℝ)) := by ring
      _ ≤ (N : ℝ) ^ (2 + 3 * η) * (2 / (N : ℝ) ^ (δ / 8)) :=
          mul_le_mul_of_nonneg_left hinvK (by positivity)
      _ = 2 * ((N : ℝ) ^ (2 + 3 * η) / (N : ℝ) ^ (δ / 8)) := by ring
      _ = 2 * (N : ℝ) ^ (2 + 3 * η - δ / 8) := by rw [← Real.rpow_sub hN_pos]
      _ ≤ 2 * (N : ℝ) ^ (2 - θ) := by
          refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN_ge1 ?_) (by positivity)
          dsimp [η, θ]; linarith
  have hmain := hC₀ N D K₀ hN1 hD hK₀_ge1 hK₀_leN
  have hsum_B :
      (N : ℝ) * (K₀ : ℝ) * (D : ℝ) ^ ((1 : ℝ) / 2 + ε) +
      (K₀ : ℝ) * (D : ℝ) * (Real.log (D : ℝ) + 1) ^ 2 +
      (N : ℝ) ^ 2 / (K₀ : ℝ) * (D : ℝ) ^ (2 * η) * (Real.log (D : ℝ) + 1) +
      (N : ℝ) ^ (2 + 3 * η) / (K₀ : ℝ) ≤
      (1 + L₁ ^ 2 + 2 * L₁ + 2) * (N : ℝ) ^ (2 - θ) := by linarith
  have hmul := mul_le_mul_of_nonneg_left hsum_B hC₀_pos.le
  linarith [show C₀ * ((1 + L₁ ^ 2 + 2 * L₁ + 2) * (N : ℝ) ^ (2 - θ)) =
      C₀ * (1 + L₁ ^ 2 + 2 * L₁ + 2) * (N : ℝ) ^ (2 - θ) by ring]

end HeathBrown2001
