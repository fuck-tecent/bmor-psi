import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.QuadLargeSieveFIDyadCore

/-!
# Heath-Brown (1995) Quadratic Large Sieve: The Three Off-Diagonal Slice Bounds

For fixed off-diagonal gcd `g < N₀` and fixed mod-4 residue slices `S₁, S₂ ⊆ oddSqf (2 * N₀ / g)`,
this module proves the three core bilinear error bounds needed by the Heath-Brown (1995) bootstrap:
- `M3Tail_slice_bound`: `M₃` tail (`m₀ > K`), using `wSixHat_jac_C2_bound_cube` (cubic decay).
- `M3Err_slice_bound`: `M₃` remainder (`m₀ ≤ K`), using `wSixHat_jac_sq_err_C2_bound`.
- `M4Err_slice_bound`: `M₄` remainder (`m₀ ≤ K`), using `wSix_odd_sq_err_bound`.
-/

namespace Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4

open scoped BigOperators
open Real Complex Finset

/-! ## Section 1: `M₃` tail slice bound (`m₀ > K`) -/

/-- Helper: `m₀ / d ≤ pairK0 m₀ d` for odd squarefree `d, m₀`. -/
lemma div_le_pairK0 {d m₀ : ℕ} (hd_odd : Odd d) (hd_sqf : Squarefree d)
    (hm_odd : Odd m₀) (hm_sqf : Squarefree m₀) :
    (m₀ : ℝ) / (d : ℝ) ≤ (pairK0 m₀ d : ℝ) := by
  have hd_pos : 0 < d := by rcases hd_odd with ⟨t, rfl⟩; omega
  have hd_r : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
  have hspec := (pairK0_spec hd_odd hd_sqf hm_odd hm_sqf).2.2.1
  have hq_ge1 : 1 ≤ d / d.gcd m₀ :=
    Nat.div_pos (Nat.le_of_dvd hd_pos (Nat.gcd_dvd_left d m₀)) (Nat.gcd_pos_of_pos_left m₀ hd_pos)
  have hnat : m₀ ≤ d * pairK0 m₀ d := by
    calc m₀ = m₀ * 1 ^ 2 := by ring
      _ ≤ m₀ * (d / d.gcd m₀) ^ 2 := Nat.mul_le_mul_left m₀ (Nat.pow_le_pow_left hq_ge1 2)
      _ = d * pairK0 m₀ d := hspec.symm
  rw [div_le_iff₀ hd_r]
  exact_mod_cast (show m₀ ≤ pairK0 m₀ d * d by linarith)

/-- Helper: absolute summability of the `m₀ > K` tail sum in `M3TailTerm` for fixed `u₁, u₂`. -/
private lemma summable_m3Tail_m0 {d M K u₁ u₂ u_ref : ℕ} {c_scale : ℝ}
    (hd_odd : Odd d) (hd_sqf : Squarefree d) (hM : 0 < M)
    (hu1_pos : 0 < u₁) (hu2_pos : 0 < u₂) (hc_pos : 0 < c_scale) :
    Summable (fun m₀ : ℕ =>
      if Odd m₀ ∧ Squarefree m₀ ∧ K < m₀ then
        (jacobiSym (m₀ : ℤ) (u₁ * u₂) : ℂ) *
          ∑ e₁ ∈ u₁.divisors, ∑ e₂ ∈ u₂.divisors,
            (ArithmeticFunction.moebius e₁ : ℂ) * (ArithmeticFunction.moebius e₂ : ℂ) *
              ∑' s : ℕ, (wSixHat_jac u_ref (c_scale * ((pairK0 m₀ d * (e₁ * e₂ * (s + 1)) ^ 2 : ℕ) : ℝ) *
                ((M : ℝ) / (d : ℝ)) / ((u₁ * u₂ : ℕ) : ℝ)) : ℂ)
      else 0) := by
  have hd_pos : 0 < d := by rcases hd_odd with ⟨t, rfl⟩; omega
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hd_r : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
  have hu_r : (0 : ℝ) < ((u₁ * u₂ : ℕ) : ℝ) := by exact_mod_cast mul_pos hu1_pos hu2_pos
  set C₀ : ℝ := (u₁.divisors.card * u₂.divisors.card : ℕ) *
    (4 * (d : ℝ) ^ 4 * ((u₁ * u₂ : ℕ) : ℝ) ^ 2 / (c_scale ^ 2 * (M : ℝ) ^ 2))
  refine Summable.of_norm_bounded ((Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)).mul_left C₀) (fun m₀ => ?_)
  split_ifs with hm₀
  · have hm_pos : 0 < m₀ := by rcases hm₀.1 with ⟨t, rfl⟩; omega
    have hm_r : (0 : ℝ) < (m₀ : ℝ) := by exact_mod_cast hm_pos
    have hpk_ge := div_le_pairK0 hd_odd hd_sqf hm₀.1 hm₀.2.1
    have hjac : ‖(jacobiSym (m₀ : ℤ) (u₁ * u₂) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_intCast]
      have : |jacobiSym (m₀ : ℤ) (u₁ * u₂)| ≤ 1 := by
        rcases jacobiSym.trichotomy (m₀ : ℤ) (u₁ * u₂) with h | h | h <;> simp [h]
      exact_mod_cast this
    rw [norm_mul]
    have hinner : ‖∑ e₁ ∈ u₁.divisors, ∑ e₂ ∈ u₂.divisors,
        (ArithmeticFunction.moebius e₁ : ℂ) * (ArithmeticFunction.moebius e₂ : ℂ) *
          ∑' s : ℕ, (wSixHat_jac u_ref (c_scale * ((pairK0 m₀ d * (e₁ * e₂ * (s + 1)) ^ 2 : ℕ) : ℝ) *
            ((M : ℝ) / (d : ℝ)) / ((u₁ * u₂ : ℕ) : ℝ)) : ℂ)‖ ≤
        C₀ * ((m₀ : ℝ) ^ 2)⁻¹ := by
      refine ((norm_sum_le _ _).trans (Finset.sum_le_sum (fun _ _ => norm_sum_le _ _))).trans ?_
      have hterm_e : ∀ e₁ ∈ u₁.divisors, ∀ e₂ ∈ u₂.divisors,
          ‖(ArithmeticFunction.moebius e₁ : ℂ) * (ArithmeticFunction.moebius e₂ : ℂ) *
            ∑' s : ℕ, (wSixHat_jac u_ref (c_scale * ((pairK0 m₀ d * (e₁ * e₂ * (s + 1)) ^ 2 : ℕ) : ℝ) *
              ((M : ℝ) / (d : ℝ)) / ((u₁ * u₂ : ℕ) : ℝ)) : ℂ)‖ ≤
            (4 * (d : ℝ) ^ 4 * ((u₁ * u₂ : ℕ) : ℝ) ^ 2 / (c_scale ^ 2 * (M : ℝ) ^ 2)) * ((m₀ : ℝ) ^ 2)⁻¹ := by
        intro e₁ he₁ e₂ he₂
        have he1_pos : 1 ≤ e₁ := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors he₁) hu1_pos
        have he2_pos : 1 ≤ e₂ := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors he₂) hu2_pos
        have hmu1 : ‖(ArithmeticFunction.moebius e₁ : ℂ)‖ ≤ 1 := by
          rw [Complex.norm_intCast]
          have : |ArithmeticFunction.moebius e₁| ≤ 1 := by
            by_cases hs : Squarefree e₁
            · rw [ArithmeticFunction.moebius_apply_of_squarefree hs]; simp [abs_pow]
            · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hs]; simp
          exact_mod_cast this
        have hmu2 : ‖(ArithmeticFunction.moebius e₂ : ℂ)‖ ≤ 1 := by
          rw [Complex.norm_intCast]
          have : |ArithmeticFunction.moebius e₂| ≤ 1 := by
            by_cases hs : Squarefree e₂
            · rw [ArithmeticFunction.moebius_apply_of_squarefree hs]; simp [abs_pow]
            · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hs]; simp
          exact_mod_cast this
        rw [norm_mul, norm_mul]
        set B_s : ℝ := 2 * (d : ℝ) ^ 4 * ((u₁ * u₂ : ℕ) : ℝ) ^ 2 / (c_scale ^ 2 * (M : ℝ) ^ 2) * ((m₀ : ℝ) ^ 2)⁻¹
        have hterm : ∀ s : ℕ, ‖(wSixHat_jac u_ref (c_scale * ((pairK0 m₀ d * (e₁ * e₂ * (s + 1)) ^ 2 : ℕ) : ℝ) *
            ((M : ℝ) / (d : ℝ)) / ((u₁ * u₂ : ℕ) : ℝ)) : ℂ)‖ ≤ B_s * (((s + 1 : ℕ) : ℝ) ^ 2)⁻¹ := fun s => by
          rw [Complex.norm_real, Real.norm_eq_abs]
          set y := c_scale * ((pairK0 m₀ d * (e₁ * e₂ * (s + 1)) ^ 2 : ℕ) : ℝ) * ((M : ℝ) / (d : ℝ)) / ((u₁ * u₂ : ℕ) : ℝ)
          have hs_ge1 : (1 : ℝ) ≤ ((s + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos s
          have he12_ge1 : (1 : ℝ) ≤ ((e₁ * e₂ : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos he1_pos he2_pos
          have hy_ge : c_scale * (m₀ : ℝ) * ((s + 1 : ℕ) : ℝ) * (M : ℝ) / ((d : ℝ) ^ 2 * ((u₁ * u₂ : ℕ) : ℝ)) ≤ y := by
            dsimp only [y]
            have hs_le : ((s + 1 : ℕ) : ℝ) ≤ ((e₁ * e₂ * (s + 1) : ℕ) : ℝ) ^ 2 := by
              have h1 : ((s + 1 : ℕ) : ℝ) ≤ ((e₁ * e₂ : ℕ) : ℝ) * ((s + 1 : ℕ) : ℝ) :=
                le_mul_of_one_le_left (by positivity) he12_ge1
              have h2 : ((e₁ * e₂ : ℕ) : ℝ) * ((s + 1 : ℕ) : ℝ) ≤ (((e₁ * e₂ : ℕ) : ℝ) * ((s + 1 : ℕ) : ℝ)) ^ 2 := by
                nlinarith [mul_le_mul he12_ge1 hs_ge1 zero_le_one (by positivity)]
              rw [show ((e₁ * e₂ * (s + 1) : ℕ) : ℝ) = ((e₁ * e₂ : ℕ) : ℝ) * ((s + 1 : ℕ) : ℝ) by push_cast; ring]
              exact h1.trans h2
            have hprod : (m₀ : ℝ) / (d : ℝ) * ((s + 1 : ℕ) : ℝ) ≤ ((pairK0 m₀ d * (e₁ * e₂ * (s + 1)) ^ 2 : ℕ) : ℝ) := by
              rw [Nat.cast_mul, Nat.cast_pow]; exact mul_le_mul hpk_ge hs_le (by positivity) (by positivity)
            have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprod hc_pos.le) (div_nonneg hM_pos.le hd_r.le)
            exact (le_of_eq (by ring)).trans (div_le_div_of_nonneg_right hmul hu_r.le)
          have hy2 : (c_scale * (m₀ : ℝ) * ((s + 1 : ℕ) : ℝ) * (M : ℝ) / ((d : ℝ) ^ 2 * ((u₁ * u₂ : ℕ) : ℝ))) ^ 2 ≤
              (1 + y ^ 2) ^ 3 := by
            have hsq := pow_le_pow_left₀ (by positivity) hy_ge 2
            have hcube : 1 + y ^ 2 ≤ (1 + y ^ 2) ^ 3 := le_self_pow₀ (le_add_of_nonneg_right (sq_nonneg y)) (by norm_num)
            linarith
          calc |wSixHat_jac u_ref y| ≤ 2 / (1 + y ^ 2) ^ 3 := abs_wSixHat_jac_le u_ref y
            _ ≤ 2 / (c_scale * (m₀ : ℝ) * ((s + 1 : ℕ) : ℝ) * (M : ℝ) / ((d : ℝ) ^ 2 * ((u₁ * u₂ : ℕ) : ℝ))) ^ 2 :=
              div_le_div_of_nonneg_left (by norm_num) (by positivity) hy2
            _ = B_s * (((s + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
              dsimp only [B_s]
              field_simp [hc_pos.ne', hm_r.ne', hM_pos.ne', hd_r.ne', hu_r.ne', (by positivity : (0 : ℝ) < ((s + 1 : ℕ) : ℝ)).ne']
        have hdom : Summable (fun s : ℕ => B_s * (((s + 1 : ℕ) : ℝ) ^ 2)⁻¹) :=
          ((Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)).comp_injective Nat.succ_injective).mul_left B_s
        have hsn : Summable (fun s : ℕ => ‖(wSixHat_jac u_ref (c_scale * ((pairK0 m₀ d * (e₁ * e₂ * (s + 1)) ^ 2 : ℕ) : ℝ) *
            ((M : ℝ) / (d : ℝ)) / ((u₁ * u₂ : ℕ) : ℝ)) : ℂ)‖) :=
          Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm hdom
        have htsum_bd : ‖∑' s : ℕ, (wSixHat_jac u_ref (c_scale * ((pairK0 m₀ d * (e₁ * e₂ * (s + 1)) ^ 2 : ℕ) : ℝ) *
            ((M : ℝ) / (d : ℝ)) / ((u₁ * u₂ : ℕ) : ℝ)) : ℂ)‖ ≤
            (4 * (d : ℝ) ^ 4 * ((u₁ * u₂ : ℕ) : ℝ) ^ 2 / (c_scale ^ 2 * (M : ℝ) ^ 2)) * ((m₀ : ℝ) ^ 2)⁻¹ := by
          calc _ ≤ ∑' s : ℕ, ‖(wSixHat_jac u_ref _ : ℂ)‖ := norm_tsum_le_tsum_norm hsn
            _ ≤ ∑' s : ℕ, B_s * (((s + 1 : ℕ) : ℝ) ^ 2)⁻¹ := hsn.tsum_le_tsum hterm hdom
            _ = B_s * ∑' s : ℕ, (((s + 1 : ℕ) : ℝ) ^ 2)⁻¹ := tsum_mul_left
            _ ≤ B_s * 2 := by
                have hrew : (∑' s : ℕ, (((s + 1 : ℕ) : ℝ) ^ 2)⁻¹) = ∑' s : ℕ, (1 : ℝ) / ((s + 1 : ℕ) : ℝ) ^ 2 :=
                  tsum_congr (fun s => by rw [one_div])
                rw [hrew]; exact mul_le_mul_of_nonneg_left tsum_inv_succ_sq_le_two (by positivity)
            _ = (4 * (d : ℝ) ^ 4 * ((u₁ * u₂ : ℕ) : ℝ) ^ 2 / (c_scale ^ 2 * (M : ℝ) ^ 2)) * ((m₀ : ℝ) ^ 2)⁻¹ := by
                dsimp only [B_s]; ring
        calc ‖(ArithmeticFunction.moebius e₁ : ℂ)‖ * ‖(ArithmeticFunction.moebius e₂ : ℂ)‖ * ‖∑' s, _‖
            ≤ (1 * 1) * ((4 * (d : ℝ) ^ 4 * ((u₁ * u₂ : ℕ) : ℝ) ^ 2 / (c_scale ^ 2 * (M : ℝ) ^ 2)) * ((m₀ : ℝ) ^ 2)⁻¹) :=
              mul_le_mul (mul_le_mul hmu1 hmu2 (norm_nonneg _) zero_le_one) htsum_bd (norm_nonneg _) (by norm_num)
          _ = _ := by ring
      refine (Finset.sum_le_sum (fun e₁ he₁ => Finset.sum_le_sum (fun e₂ he₂ => hterm_e e₁ he₁ e₂ he₂))).trans (le_of_eq ?_)
      simp only [Finset.sum_const, nsmul_eq_mul, C₀]; push_cast; ring
    calc ‖(jacobiSym (m₀ : ℤ) (u₁ * u₂) : ℂ)‖ * ‖∑ e₁ ∈ u₁.divisors, _‖
        ≤ 1 * (C₀ * ((m₀ : ℝ) ^ 2)⁻¹) := mul_le_mul hjac hinner (norm_nonneg _) zero_le_one
      _ = C₀ * ((m₀ : ℝ) ^ 2)⁻¹ := one_mul _
  · rw [norm_zero]; positivity

/-- Helper: single `(j, s)` bound inside `M3Tail_slice_bound`. -/
private lemma m3Tail_block_s_bound {C_IH δ ξ c_scale D_max : ℝ}
    {M N₀ g d K u_ref j s : ℕ}
    (hC : 0 < C_IH) (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1 / 2)
    (hξ1 : 1 < ξ) (hξ2 : ξ ≤ 2) (hc_ge : 1 / 2 ≤ c_scale) (hD_nn : 0 ≤ D_max)
    (hM : 1 ≤ M) (hN₀ : 1 ≤ N₀) (hM_ge : (N₀ : ℝ) ^ (2 - 1 / ξ) ≤ (M : ℝ))
    (hK_ge : (N₀ : ℝ) ^ 2 / (M : ℝ) ≤ (K + 1 : ℝ)) (hK_le : K + 1 ≤ M)
    (hg_pos : 0 < g) (hN'_ge1 : 1 ≤ 2 * N₀ / g)
    (hd_odd : Odd d) (hd_sqf : Squarefree d) (hd_dvd : d ∣ g)
    (hIH : ∀ X Y : ℕ, 1 ≤ X → 1 ≤ Y →
      QuadSieveBound X Y (C_IH * ((X * Y : ℝ) ^ δ) * ((X : ℝ) + (Y : ℝ) ^ ξ)))
    (S₁ S₂ : Finset ℕ) (hS1 : S₁ ⊆ oddSqf (2 * N₀ / g)) (hS2 : S₂ ⊆ oddSqf (2 * N₀ / g))
    (hS1_rng : ∀ u ∈ S₁, (N₀ : ℝ) / (g : ℝ) ≤ (u : ℝ) ∧ (u : ℝ) ≤ 2 * ((N₀ : ℝ) / (g : ℝ)))
    (hS2_rng : ∀ u ∈ S₂, (N₀ : ℝ) / (g : ℝ) ≤ (u : ℝ) ∧ (u : ℝ) ≤ 2 * ((N₀ : ℝ) / (g : ℝ)))
    (hD1 : ∀ u ∈ S₁, (u.divisors.card : ℝ) ≤ D_max)
    (hD2 : ∀ u ∈ S₂, (u.divisors.card : ℝ) ≤ D_max)
    (a₁ a₂ : ℕ → ℂ) :
    let Block := (Finset.Ico (2 ^ j * (K + 1)) (2 * (2 ^ j * (K + 1)))).filter (fun m₀ => Odd m₀ ∧ Squarefree m₀)
    let w₁ : ℕ → ℂ := fun u => a₁ u / ((Real.sqrt (u : ℝ) : ℝ) : ℂ)
    let w₂ : ℕ → ℂ := fun u => a₂ u / ((Real.sqrt (u : ℝ) : ℝ) : ℂ)
    ‖(((M : ℝ) / (d : ℝ) : ℝ) : ℂ) *
      ∑ u₁ ∈ S₁, ∑ u₂ ∈ S₂, if Nat.Coprime u₁ u₂ then
        w₁ u₁ * w₂ u₂ * ∑ m₀ ∈ Block, (jacobiSym (m₀ : ℤ) (u₁ * u₂) : ℂ) *
          ∑ e₁ ∈ u₁.divisors, ∑ e₂ ∈ u₂.divisors,
            (ArithmeticFunction.moebius e₁ : ℂ) * (ArithmeticFunction.moebius e₂ : ℂ) *
              (wSixHat_jac u_ref (c_scale * ((pairK0 m₀ d * (e₁ * e₂ * (s + 1)) ^ 2 : ℕ) : ℝ) *
                ((M : ℝ) / (d : ℝ)) / ((u₁ * u₂ : ℕ) : ℝ)) : ℂ)
      else 0‖ ≤
      (10 : ℝ) ^ 11 * C_IH * D_max ^ 2 * ((Nat.log 2 (2 * N₀ / g) + 1 : ℝ) ^ 2) *
        (((M * N₀ : ℕ) : ℝ) ^ δ) * (M : ℝ) *
        Real.sqrt (∑ u₁ ∈ S₁, ‖a₁ u₁‖ ^ 2) * Real.sqrt (∑ u₂ ∈ S₂, ‖a₂ u₂‖ ^ 2) *
        (((2 : ℝ) ^ (-(1 - δ))) ^ j) * (((s + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
  intro Block w₁ w₂
  set N' : ℕ := 2 * N₀ / g
  set N'_r : ℝ := (N₀ : ℝ) / (g : ℝ)
  set M₀ : ℕ := 2 ^ j * (K + 1)
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hN₀_ge1 : (1 : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast hN₀
  have hN₀_pos : (0 : ℝ) < (N₀ : ℝ) := by exact_mod_cast hN₀
  have hg_r : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg_pos
  have hd_pos : 0 < d := by rcases hd_odd with ⟨t, rfl⟩; omega
  have hd_r : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
  have hd_le_g : (d : ℝ) ≤ (g : ℝ) := by exact_mod_cast Nat.le_of_dvd hg_pos hd_dvd
  have hNr_pos : 0 < N'_r := div_pos hN₀_pos hg_r
  have hNr_le_N₀ : N'_r ≤ (N₀ : ℝ) := div_le_self hN₀_pos.le (by exact_mod_cast hg_pos)
  have hdNr_le : (d : ℝ) * N'_r ≤ (N₀ : ℝ) := by
    dsimp only [N'_r]; rw [mul_div_assoc', div_le_iff₀ hg_r]
    exact (mul_le_mul_of_nonneg_right hd_le_g hN₀_pos.le).trans (le_of_eq (mul_comm _ _))
  have hN'_le_2Nr : (N' : ℝ) ≤ 2 * N'_r := by
    dsimp only [N', N'_r]; rw [← mul_div_assoc, le_div_iff₀ hg_r]
    have hnat : (2 * N₀ / g) * g ≤ 2 * N₀ := Nat.div_mul_le_self (2 * N₀) g
    exact_mod_cast hnat
  have hS1_pos : ∀ u ∈ S₁, 0 < u ∧ u ≤ N' := fun u hu => by
    have hm := hS1 hu; simp only [oddSqf, Finset.mem_filter, Finset.mem_Icc] at hm; exact hm.1
  have hS2_pos : ∀ u ∈ S₂, 0 < u ∧ u ≤ N' := fun u hu => by
    have hm := hS2 hu; simp only [oddSqf, Finset.mem_filter, Finset.mem_Icc] at hm; exact hm.1
  have hM₀_ge1 : 1 ≤ M₀ := Nat.mul_pos (Nat.one_le_pow j 2 (by norm_num)) (Nat.succ_pos K)
  have hM₀_pos : (0 : ℝ) < (M₀ : ℝ) := by exact_mod_cast hM₀_ge1
  have hM₀_ge_real : (2 : ℝ) ^ j * ((N₀ : ℝ) ^ 2 / (M : ℝ)) ≤ (M₀ : ℝ) := by
    dsimp only [M₀]; push_cast; exact mul_le_mul_of_nonneg_left hK_ge (by positivity)
  have hBlock_sub : Block ⊆ oddSqf (2 * M₀) := by
    intro m₀ hm₀
    simp only [Block, Finset.mem_filter, Finset.mem_Ico] at hm₀
    simp only [oddSqf, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨le_trans hM₀_ge1 hm₀.1.1, le_of_lt hm₀.1.2⟩, hm₀.2⟩
  have hs_pos : (0 : ℝ) < ((s + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos s
  have hs_ge1 : (1 : ℝ) ≤ ((s + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos s
  have hc_pos : 0 < c_scale := by linarith
  let Φ : ℕ → ℕ → ℕ → ℝ → ℝ := fun e₁ e₂ m₀ t =>
    wSixHat_jac u_ref ((c_scale * ((pairK0 m₀ d * (e₁ * e₂ * (s + 1)) ^ 2 : ℕ) : ℝ) *
      ((M : ℝ) / (d : ℝ)) / (N'_r ^ 2)) * Real.exp (-t))
  let B_dyad : ℕ → ℕ → ℝ := fun j₁ j₂ =>
    960000 * ((d : ℝ) * N'_r) ^ 6 / ((M₀ : ℝ) ^ 3 * (((2 ^ j₁ * 2 ^ j₂ : ℕ) : ℝ) ^ 6) *
      (((s + 1 : ℕ) : ℝ) ^ 6) * (M : ℝ) ^ 3)
  let B₁ : ℕ → ℝ := fun j₁ =>
    4 * C_IH * ((((2 * M₀) * max 1 (N' / 2 ^ j₁) : ℕ) : ℝ) ^ δ) * (((N' / 2 ^ j₁ : ℕ) : ℝ) + ((2 * M₀ : ℕ) : ℝ) ^ ξ)
  let B₂ : ℕ → ℝ := fun j₂ =>
    4 * C_IH * ((((2 * M₀) * max 1 (N' / 2 ^ j₂) : ℕ) : ℝ) ^ δ) * (((N' / 2 ^ j₂ : ℕ) : ℝ) + ((2 * M₀ : ℕ) : ℝ) ^ ξ)
  have harg_eq : ∀ u₁ ∈ S₁, ∀ u₂ ∈ S₂, ∀ e₁ e₂ m₀ : ℕ,
      c_scale * ((pairK0 m₀ d * (e₁ * e₂ * (s + 1)) ^ 2 : ℕ) : ℝ) * ((M : ℝ) / (d : ℝ)) / ((u₁ * u₂ : ℕ) : ℝ) =
      (c_scale * ((pairK0 m₀ d * (e₁ * e₂ * (s + 1)) ^ 2 : ℕ) : ℝ) * ((M : ℝ) / (d : ℝ)) / (N'_r ^ 2)) *
        Real.exp (-(Real.log ((u₁ : ℝ) / N'_r) + Real.log ((u₂ : ℝ) / N'_r))) := by
    intro u₁ hu1 u₂ hu2 e₁ e₂ m₀
    have hu1_p : (0 : ℝ) < (u₁ : ℝ) := by exact_mod_cast (hS1_pos u₁ hu1).1
    have hu2_p : (0 : ℝ) < (u₂ : ℝ) := by exact_mod_cast (hS2_pos u₂ hu2).1
    rw [neg_add, Real.exp_add, Real.exp_neg, Real.exp_neg, Real.exp_log (div_pos hu1_p hNr_pos),
      Real.exp_log (div_pos hu2_p hNr_pos), Nat.cast_mul]
    push_cast; field_simp [hu1_p.ne', hu2_p.ne', hNr_pos.ne']
  have hrew : (∑ u₁ ∈ S₁, ∑ u₂ ∈ S₂, if Nat.Coprime u₁ u₂ then
        w₁ u₁ * w₂ u₂ * ∑ m₀ ∈ Block, (jacobiSym (m₀ : ℤ) (u₁ * u₂) : ℂ) *
          ∑ e₁ ∈ u₁.divisors, ∑ e₂ ∈ u₂.divisors,
            (ArithmeticFunction.moebius e₁ : ℂ) * (ArithmeticFunction.moebius e₂ : ℂ) *
              (wSixHat_jac u_ref (c_scale * ((pairK0 m₀ d * (e₁ * e₂ * (s + 1)) ^ 2 : ℕ) : ℝ) *
                ((M : ℝ) / (d : ℝ)) / ((u₁ * u₂ : ℕ) : ℝ)) : ℂ)
      else 0) =
      ∑ u₁ ∈ S₁, ∑ u₂ ∈ S₂, if Nat.Coprime u₁ u₂ then
        w₁ u₁ * w₂ u₂ * ∑ m₀ ∈ Block, (jacobiSym (m₀ : ℤ) (u₁ * u₂) : ℂ) *
          ∑ e₁ ∈ u₁.divisors, ∑ e₂ ∈ u₂.divisors,
            (ArithmeticFunction.moebius e₁ : ℂ) * (ArithmeticFunction.moebius e₂ : ℂ) *
              (Φ e₁ e₂ m₀ (Real.log ((u₁ : ℝ) / N'_r) + Real.log ((u₂ : ℝ) / N'_r)) : ℂ)
      else 0 := by
    apply Finset.sum_congr rfl; intro u₁ hu1; apply Finset.sum_congr rfl; intro u₂ hu2
    split_ifs
    · refine congrArg (w₁ u₁ * w₂ u₂ * ·) (Finset.sum_congr rfl (fun m₀ _ =>
        congrArg _ (Finset.sum_congr rfl (fun e₁ _ => Finset.sum_congr rfl (fun e₂ _ =>
          congrArg _ (congrArg (fun r : ℝ => (wSixHat_jac u_ref r : ℂ)) (harg_eq u₁ hu1 u₂ hu2 e₁ e₂ m₀)))))))
    · rfl
  rw [hrew, norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg hM_pos.le hd_r.le)]
  have hdiv_bd := divisors_trilinear_C2_dyadic_bound hN'_ge1 hNr_pos hD_nn
    S₁ S₂ hS1 hS2 hS1_rng hS2_rng hD1 hD2 Block hBlock_sub w₁ w₂ Φ
    B_dyad (fun j₁ j₂ => by dsimp only [B_dyad]; positivity)
    B₁ B₂ (fun j₁ => by dsimp only [B₁]; positivity) (fun j₂ => by dsimp only [B₂]; positivity)
    (fun j₁ _ => quadSieveBound_IH_symm hC (by linarith) hIH (by omega : 1 ≤ 2 * M₀))
    (fun j₂ _ => quadSieveBound_IH_symm hC (by linarith) hIH (by omega : 1 ≤ 2 * M₀))
    (fun j₁ _ j₂ _ e₁ he₁ e₂ he₂ m₀ hm₀ => by
      have he1_ge : 2 ^ j₁ ≤ e₁ := (Finset.mem_Ico.mp (Finset.mem_filter.mp he₁).1).1
      have he2_ge : 2 ^ j₂ ≤ e₂ := (Finset.mem_Ico.mp (Finset.mem_filter.mp he₂).1).1
      have hm_ge : M₀ ≤ m₀ := (Finset.mem_Ico.mp (Finset.mem_filter.mp hm₀).1).1
      have hm_os := (Finset.mem_filter.mp hm₀).2
      have hpk_pos : 0 < pairK0 m₀ d := by rcases (pairK0_spec hd_odd hd_sqf hm_os.1 hm_os.2).1 with ⟨t, ht⟩; omega
      have hpk_ge : (M₀ : ℝ) / (d : ℝ) ≤ (pairK0 m₀ d : ℝ) :=
        (div_le_div_of_nonneg_right (by exact_mod_cast hm_ge) hd_r.le).trans (div_le_pairK0 hd_odd hd_sqf hm_os.1 hm_os.2)
      set α : ℝ := c_scale * ((pairK0 m₀ d * (e₁ * e₂ * (s + 1)) ^ 2 : ℕ) : ℝ) * ((M : ℝ) / (d : ℝ)) / (N'_r ^ 2)
      have hα_pos : 0 < α := by
        have he1p : 0 < e₁ := lt_of_lt_of_le (Nat.one_le_pow j₁ 2 (by norm_num)) he1_ge
        have he2p : 0 < e₂ := lt_of_lt_of_le (Nat.one_le_pow j₂ 2 (by norm_num)) he2_ge
        positivity
      obtain ⟨F', F'', h1, h2, h3, h4⟩ := wSixHat_jac_C2_bound_cube u_ref hα_pos
      have hα_ge : (M₀ : ℝ) * (((2 ^ j₁ * 2 ^ j₂ : ℕ) : ℝ) ^ 2) * (((s + 1 : ℕ) : ℝ) ^ 2) * (M : ℝ) /
          (2 * ((d : ℝ) * N'_r) ^ 2) ≤ α := by
        have he12_ge : ((2 ^ j₁ * 2 ^ j₂ : ℕ) : ℝ) ≤ ((e₁ * e₂ : ℕ) : ℝ) := by
          exact_mod_cast Nat.mul_le_mul he1_ge he2_ge
        have hsq : ((2 ^ j₁ * 2 ^ j₂ : ℕ) : ℝ) ^ 2 * ((s + 1 : ℕ) : ℝ) ^ 2 ≤ ((e₁ * e₂ * (s + 1) : ℕ) : ℝ) ^ 2 := by
          rw [show ((e₁ * e₂ * (s + 1) : ℕ) : ℝ) = ((e₁ * e₂ : ℕ) : ℝ) * ((s + 1 : ℕ) : ℝ) by push_cast; ring, mul_pow]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) he12_ge 2) (sq_nonneg _)
        have hprod : (M₀ : ℝ) / (d : ℝ) * (((2 ^ j₁ * 2 ^ j₂ : ℕ) : ℝ) ^ 2 * ((s + 1 : ℕ) : ℝ) ^ 2) ≤
            ((pairK0 m₀ d * (e₁ * e₂ * (s + 1)) ^ 2 : ℕ) : ℝ) := by
          rw [Nat.cast_mul (pairK0 m₀ d), Nat.cast_pow]; exact mul_le_mul hpk_ge hsq (by positivity) (by positivity)
        dsimp only [α]
        have hmul := mul_le_mul hc_ge hprod (by positivity) (by positivity)
        have hmul2 := mul_le_mul_of_nonneg_right hmul (div_nonneg hM_pos.le hd_r.le)
        exact (le_of_eq (by ring)).trans (div_le_div_of_nonneg_right hmul2 (sq_nonneg N'_r))
      have hcube_le : 120000 * min 1 (α ^ 3)⁻¹ ≤ B_dyad j₁ j₂ := by
        calc 120000 * min 1 (α ^ 3)⁻¹ ≤ 120000 * (α ^ 3)⁻¹ :=
              mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)
          _ ≤ 120000 * (((M₀ : ℝ) * (((2 ^ j₁ * 2 ^ j₂ : ℕ) : ℝ) ^ 2) * (((s + 1 : ℕ) : ℝ) ^ 2) * (M : ℝ) /
                (2 * ((d : ℝ) * N'_r) ^ 2)) ^ 3)⁻¹ :=
              mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) hα_ge 3)) (by norm_num)
          _ = B_dyad j₁ j₂ := by
              dsimp only [B_dyad]
              have hA_ne : (((2 ^ j₁ * 2 ^ j₂ : ℕ) : ℝ)) ≠ 0 := by positivity
              field_simp [hM₀_pos.ne', hA_ne, hs_pos.ne', hM_pos.ne', hd_r.ne', hNr_pos.ne']; ring
      refine ⟨F', F'', h1, h2, h3, fun t ht => ?_⟩
      have hb := h4 t ht
      exact ⟨hb.1.trans hcube_le, hb.2.1.trans hcube_le, hb.2.2.trans hcube_le⟩)
  set W₁ : ℝ := Real.sqrt (∑ u₁ ∈ S₁, ‖a₁ u₁‖ ^ 2)
  set W₂ : ℝ := Real.sqrt (∑ u₂ ∈ S₂, ‖a₂ u₂‖ ^ 2)
  have hW_prod : Real.sqrt (∑ u₁ ∈ S₁, ‖w₁ u₁‖ ^ 2) * Real.sqrt (∑ u₂ ∈ S₂, ‖w₂ u₂‖ ^ 2) ≤ W₁ * W₂ / N'_r := by
    have h1 : Real.sqrt (∑ u₁ ∈ S₁, ‖w₁ u₁‖ ^ 2) ≤ W₁ / Real.sqrt N'_r := by
      have hle : (∑ u₁ ∈ S₁, ‖w₁ u₁‖ ^ 2) ≤ (∑ u₁ ∈ S₁, ‖a₁ u₁‖ ^ 2) / N'_r := by
        rw [Finset.sum_div]; refine Finset.sum_le_sum (fun u₁ hu1 => ?_)
        dsimp only [w₁]; rw [norm_div, div_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
          Real.sq_sqrt (Nat.cast_nonneg _)]
        exact div_le_div_of_nonneg_left (sq_nonneg _) hNr_pos (hS1_rng u₁ hu1).1
      exact (Real.sqrt_le_sqrt hle).trans (le_of_eq (Real.sqrt_div (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) _))
    have h2 : Real.sqrt (∑ u₂ ∈ S₂, ‖w₂ u₂‖ ^ 2) ≤ W₂ / Real.sqrt N'_r := by
      have hle : (∑ u₂ ∈ S₂, ‖w₂ u₂‖ ^ 2) ≤ (∑ u₂ ∈ S₂, ‖a₂ u₂‖ ^ 2) / N'_r := by
        rw [Finset.sum_div]; refine Finset.sum_le_sum (fun u₂ hu2 => ?_)
        dsimp only [w₂]; rw [norm_div, div_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
          Real.sq_sqrt (Nat.cast_nonneg _)]
        exact div_le_div_of_nonneg_left (sq_nonneg _) hNr_pos (hS2_rng u₂ hu2).1
      exact (Real.sqrt_le_sqrt hle).trans (le_of_eq (Real.sqrt_div (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) _))
    calc _ ≤ (W₁ / Real.sqrt N'_r) * (W₂ / Real.sqrt N'_r) := mul_le_mul h1 h2 (Real.sqrt_nonneg _) (by positivity)
      _ = W₁ * W₂ / (Real.sqrt N'_r * Real.sqrt N'_r) := by ring
      _ = W₁ * W₂ / N'_r := by rw [Real.mul_self_sqrt hNr_pos.le]
  have hHBj := (heath_brown_rpow_bounds hξ1 hξ2 hN₀_ge1 hM_ge).2.2 j (M₀ : ℝ) hM₀_ge_real
  have hterm_j12 : ∀ j₁ ∈ Finset.range (Nat.log 2 N' + 1), ∀ j₂ ∈ Finset.range (Nat.log 2 N' + 1),
      ((M : ℝ) / (d : ℝ)) * (B_dyad j₁ j₂ * Real.sqrt ((2 ^ j₁ * 2 ^ j₂ : ℕ) : ℝ) * Real.sqrt (B₁ j₁ * B₂ j₂)) / N'_r ≤
        (3 * (10 : ℝ) ^ 8) * C_IH * (((M * N₀ : ℕ) : ℝ) ^ δ) * (M : ℝ) * (((2 : ℝ) ^ (-(1 - δ))) ^ j) * (((s + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
    intro j₁ _ j₂ _
    set A_r : ℝ := ((2 ^ j₁ * 2 ^ j₂ : ℕ) : ℝ)
    have hA_ge1 : (1 : ℝ) ≤ A_r := by
      dsimp only [A_r]
      exact_mod_cast Nat.succ_le_of_lt (Nat.mul_pos (Nat.one_le_pow j₁ 2 (by norm_num)) (Nat.one_le_pow j₂ 2 (by norm_num)))
    have hE1_ge1 : (1 : ℝ) ≤ ((2 ^ j₁ : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow j₁ 2 (by norm_num)
    have hE2_ge1 : (1 : ℝ) ≤ ((2 ^ j₂ : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow j₂ 2 (by norm_num)
    have hdel_le : ∀ k : ℕ, (((2 * M₀ * max 1 (N' / 2 ^ k) : ℕ) : ℝ) ^ δ) ≤
        4 * ((2 : ℝ) ^ δ) ^ j * (((M * N₀ : ℕ) : ℝ) ^ δ) := fun k => by
      have hmax_le : max 1 (N' / 2 ^ k) ≤ 2 * N₀ :=
        max_le (by omega) ((Nat.div_le_self N' (2 ^ k)).trans (Nat.div_le_self (2 * N₀) g))
      have hprod_le : ((2 * M₀ * max 1 (N' / 2 ^ k) : ℕ) : ℝ) ≤ 4 * (2 : ℝ) ^ j * ((M * N₀ : ℕ) : ℝ) := by
        have hnat : 2 * M₀ * max 1 (N' / 2 ^ k) ≤ 2 * (2 ^ j * M) * (2 * N₀) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left (2 ^ j) hK_le)) hmax_le
        exact (by exact_mod_cast hnat : ((2 * M₀ * max 1 (N' / 2 ^ k) : ℕ) : ℝ) ≤ ((2 * (2 ^ j * M) * (2 * N₀) : ℕ) : ℝ)).trans
          (le_of_eq (by push_cast; ring))
      calc (((2 * M₀ * max 1 (N' / 2 ^ k) : ℕ) : ℝ) ^ δ)
          ≤ (4 * (2 : ℝ) ^ j * ((M * N₀ : ℕ) : ℝ)) ^ δ := Real.rpow_le_rpow (by positivity) hprod_le hδ_pos.le
        _ = (4 : ℝ) ^ δ * ((2 : ℝ) ^ j) ^ δ * (((M * N₀ : ℕ) : ℝ) ^ δ) := by
            rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity)]
        _ ≤ 4 * ((2 : ℝ) ^ δ) ^ j * (((M * N₀ : ℕ) : ℝ) ^ δ) := by
            have h4 : (4 : ℝ) ^ δ ≤ 4 :=
              (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith : δ ≤ 1)).trans (le_of_eq (Real.rpow_one 4))
            have h2j : ((2 : ℝ) ^ j) ^ δ = ((2 : ℝ) ^ δ) ^ j := by
              rw [← Real.rpow_natCast 2 j, ← Real.rpow_mul two_pos.le, mul_comm (j : ℝ) δ,
                Real.rpow_mul two_pos.le, Real.rpow_natCast]
            rw [h2j]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h4 (by positivity)) (by positivity)
    have hNk_le : ∀ k : ℕ, ((N' / 2 ^ k : ℕ) : ℝ) ≤ 2 * (N₀ : ℝ) := fun k => by
      have h1 : ((N' / 2 ^ k : ℕ) : ℝ) ≤ (N' : ℝ) := by exact_mod_cast Nat.div_le_self N' (2 ^ k)
      exact h1.trans (hN'_le_2Nr.trans (by linarith))
    have h2M0_xi : ((2 * M₀ : ℕ) : ℝ) ^ ξ ≤ 4 * (M₀ : ℝ) ^ ξ := by
      rw [Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow two_pos.le hM₀_pos.le]
      have h2xi : (2 : ℝ) ^ ξ ≤ 4 :=
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) hξ2).trans (by norm_num)
      exact mul_le_mul_of_nonneg_right h2xi (by positivity)
    set P : ℝ := 16 * C_IH * ((2 : ℝ) ^ δ) ^ j * (((M * N₀ : ℕ) : ℝ) ^ δ)
    have hB1_le : B₁ j₁ ≤ P * (2 * (N₀ : ℝ) + 4 * (M₀ : ℝ) ^ ξ) := by
      dsimp only [B₁, P]
      have hpre : 4 * C_IH * (((2 * M₀ * max 1 (N' / 2 ^ j₁) : ℕ) : ℝ) ^ δ) ≤ P :=
        (mul_le_mul_of_nonneg_left (hdel_le j₁) (by positivity)).trans (le_of_eq (by dsimp only [P]; ring))
      exact mul_le_mul hpre (add_le_add (hNk_le j₁) h2M0_xi) (by positivity) (by positivity)
    have hB2_le : B₂ j₂ ≤ P * (2 * (N₀ : ℝ) + 4 * (M₀ : ℝ) ^ ξ) := by
      dsimp only [B₂, P]
      have hpre : 4 * C_IH * (((2 * M₀ * max 1 (N' / 2 ^ j₂) : ℕ) : ℝ) ^ δ) ≤ P :=
        (mul_le_mul_of_nonneg_left (hdel_le j₂) (by positivity)).trans (le_of_eq (by dsimp only [P]; ring))
      exact mul_le_mul hpre (add_le_add (hNk_le j₂) h2M0_xi) (by positivity) (by positivity)
    have hB12_le : Real.sqrt (B₁ j₁ * B₂ j₂) ≤ P * (2 * (N₀ : ℝ) + 4 * (M₀ : ℝ) ^ ξ) := by
      calc Real.sqrt (B₁ j₁ * B₂ j₂)
          ≤ Real.sqrt ((P * (2 * (N₀ : ℝ) + 4 * (M₀ : ℝ) ^ ξ)) ^ 2) := by
            rw [sq]; exact Real.sqrt_le_sqrt (mul_le_mul hB1_le hB2_le (by dsimp only [B₂]; positivity) (by positivity))
        _ = P * (2 * (N₀ : ℝ) + 4 * (M₀ : ℝ) ^ ξ) := Real.sqrt_sq (by positivity)
    have hA_kill : Real.sqrt A_r / A_r ^ 6 ≤ 1 := by
      rw [div_le_one (by positivity)]
      have h1 : Real.sqrt A_r ≤ A_r :=
        (Real.sqrt_le_sqrt (by nlinarith : A_r ≤ A_r ^ 2)).trans (le_of_eq (Real.sqrt_sq (by positivity)))
      exact h1.trans (le_self_pow₀ hA_ge1 (by norm_num))
    have hs6_le : (((s + 1 : ℕ) : ℝ) ^ 6)⁻¹ ≤ (((s + 1 : ℕ) : ℝ) ^ 2)⁻¹ :=
      inv_anti₀ (by positivity) (pow_le_pow_right₀ hs_ge1 (by norm_num))
    have hpref_simp : ((M : ℝ) / (d : ℝ)) * (B_dyad j₁ j₂ * Real.sqrt A_r) / N'_r ≤
        960000 * ((N₀ : ℝ) ^ 5 / ((M₀ : ℝ) ^ 3 * (M : ℝ) ^ 2)) * (((s + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
      have hrew_p : ((M : ℝ) / (d : ℝ)) * (B_dyad j₁ j₂ * Real.sqrt A_r) / N'_r =
          960000 * (((d : ℝ) * N'_r) ^ 5 / ((M₀ : ℝ) ^ 3 * (M : ℝ) ^ 2)) *
            (Real.sqrt A_r / A_r ^ 6) * (((s + 1 : ℕ) : ℝ) ^ 6)⁻¹ := by
        dsimp only [B_dyad, A_r]
        field_simp [hd_r.ne', hNr_pos.ne', hM₀_pos.ne', hM_pos.ne', hs_pos.ne', (by positivity : (0 : ℝ) < ((2 ^ j₁ * 2 ^ j₂ : ℕ) : ℝ)).ne']
      rw [hrew_p]
      have h1 : 960000 * (((d : ℝ) * N'_r) ^ 5 / ((M₀ : ℝ) ^ 3 * (M : ℝ) ^ 2)) ≤
          960000 * ((N₀ : ℝ) ^ 5 / ((M₀ : ℝ) ^ 3 * (M : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hdNr_le 5) (by positivity)) (by norm_num)
      have h2 := (mul_le_mul h1 hA_kill (by positivity) (by positivity)).trans (le_of_eq (mul_one _))
      exact mul_le_mul h2 hs6_le (by positivity) (by positivity)
    have htwo_sum : ((N₀ : ℝ) ^ 5 / ((M₀ : ℝ) ^ 3 * (M : ℝ) ^ 2)) * (2 * (N₀ : ℝ) + 4 * (M₀ : ℝ) ^ ξ) ≤
        6 * (M : ℝ) * ((2 : ℝ) ^ j)⁻¹ := by
      have heq : ((N₀ : ℝ) ^ 5 / ((M₀ : ℝ) ^ 3 * (M : ℝ) ^ 2)) * (2 * (N₀ : ℝ) + 4 * (M₀ : ℝ) ^ ξ) =
          2 * ((N₀ : ℝ) ^ 6 / ((M₀ : ℝ) ^ 3 * (M : ℝ) ^ 2)) +
          4 * ((N₀ : ℝ) ^ 5 * (M₀ : ℝ) ^ ξ / ((M₀ : ℝ) ^ 3 * (M : ℝ) ^ 2)) := by ring
      rw [heq]; linarith [hHBj.1, hHBj.2.1]
    have h2pow : ((2 : ℝ) ^ δ) ^ j * ((2 : ℝ) ^ j)⁻¹ = ((2 : ℝ) ^ (-(1 - δ))) ^ j := by
      rw [← inv_pow, ← mul_pow]; congr 1
      rw [← Real.rpow_neg_one 2, ← Real.rpow_add two_pos, show δ + -1 = -(1 - δ) by ring]
    calc ((M : ℝ) / (d : ℝ)) * (B_dyad j₁ j₂ * Real.sqrt A_r * Real.sqrt (B₁ j₁ * B₂ j₂)) / N'_r
        = (((M : ℝ) / (d : ℝ)) * (B_dyad j₁ j₂ * Real.sqrt A_r) / N'_r) * Real.sqrt (B₁ j₁ * B₂ j₂) := by ring
      _ ≤ (960000 * ((N₀ : ℝ) ^ 5 / ((M₀ : ℝ) ^ 3 * (M : ℝ) ^ 2)) * (((s + 1 : ℕ) : ℝ) ^ 2)⁻¹) *
            (P * (2 * (N₀ : ℝ) + 4 * (M₀ : ℝ) ^ ξ)) :=
          mul_le_mul hpref_simp hB12_le (Real.sqrt_nonneg _) (by positivity)
      _ = 960000 * P * (((s + 1 : ℕ) : ℝ) ^ 2)⁻¹ *
            (((N₀ : ℝ) ^ 5 / ((M₀ : ℝ) ^ 3 * (M : ℝ) ^ 2)) * (2 * (N₀ : ℝ) + 4 * (M₀ : ℝ) ^ ξ)) := by ring
      _ ≤ 960000 * P * (((s + 1 : ℕ) : ℝ) ^ 2)⁻¹ * (6 * (M : ℝ) * ((2 : ℝ) ^ j)⁻¹) :=
          mul_le_mul_of_nonneg_left htwo_sum (by positivity)
      _ = 92160000 * C_IH * (((M * N₀ : ℕ) : ℝ) ^ δ) * (M : ℝ) *
            (((2 : ℝ) ^ δ) ^ j * ((2 : ℝ) ^ j)⁻¹) * (((s + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by dsimp only [P]; ring
      _ ≤ (3 * (10 : ℝ) ^ 8) * C_IH * (((M * N₀ : ℕ) : ℝ) ^ δ) * (M : ℝ) *
            (((2 : ℝ) ^ (-(1 - δ))) ^ j) * (((s + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
          rw [h2pow]
          have hfac : 0 ≤ C_IH * (((M * N₀ : ℕ) : ℝ) ^ δ) * (M : ℝ) *
              (((2 : ℝ) ^ (-(1 - δ))) ^ j) * (((s + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by positivity
          calc 92160000 * C_IH * (((M * N₀ : ℕ) : ℝ) ^ δ) * (M : ℝ) *
                (((2 : ℝ) ^ (-(1 - δ))) ^ j) * (((s + 1 : ℕ) : ℝ) ^ 2)⁻¹
              = 92160000 * (C_IH * (((M * N₀ : ℕ) : ℝ) ^ δ) * (M : ℝ) *
                  (((2 : ℝ) ^ (-(1 - δ))) ^ j) * (((s + 1 : ℕ) : ℝ) ^ 2)⁻¹) := by ring
            _ ≤ (3 * (10 : ℝ) ^ 8) * (C_IH * (((M * N₀ : ℕ) : ℝ) ^ δ) * (M : ℝ) *
                  (((2 : ℝ) ^ (-(1 - δ))) ^ j) * (((s + 1 : ℕ) : ℝ) ^ 2)⁻¹) :=
                mul_le_mul_of_nonneg_right (by norm_num) hfac
            _ = _ := by ring
  have hsum_j12 : ((M : ℝ) / (d : ℝ)) *
      (∑ j₁ ∈ Finset.range (Nat.log 2 N' + 1), ∑ j₂ ∈ Finset.range (Nat.log 2 N' + 1),
        B_dyad j₁ j₂ * Real.sqrt ((2 ^ j₁ * 2 ^ j₂ : ℕ) : ℝ) * Real.sqrt (B₁ j₁ * B₂ j₂)) / N'_r ≤
      ((Nat.log 2 N' + 1 : ℝ) ^ 2) * ((3 * (10 : ℝ) ^ 8) * C_IH * (((M * N₀ : ℕ) : ℝ) ^ δ) * (M : ℝ) *
        (((2 : ℝ) ^ (-(1 - δ))) ^ j) * (((s + 1 : ℕ) : ℝ) ^ 2)⁻¹) := by
    rw [Finset.mul_sum, Finset.sum_div]
    calc _ = ∑ j₁ ∈ Finset.range (Nat.log 2 N' + 1), ∑ j₂ ∈ Finset.range (Nat.log 2 N' + 1),
          ((M : ℝ) / (d : ℝ)) * (B_dyad j₁ j₂ * Real.sqrt ((2 ^ j₁ * 2 ^ j₂ : ℕ) : ℝ) * Real.sqrt (B₁ j₁ * B₂ j₂)) / N'_r := by
          apply Finset.sum_congr rfl; intro j₁ _; rw [Finset.mul_sum, Finset.sum_div]
      _ ≤ ∑ _j₁ ∈ Finset.range (Nat.log 2 N' + 1), ∑ _j₂ ∈ Finset.range (Nat.log 2 N' + 1),
          ((3 * (10 : ℝ) ^ 8) * C_IH * (((M * N₀ : ℕ) : ℝ) ^ δ) * (M : ℝ) *
            (((2 : ℝ) ^ (-(1 - δ))) ^ j) * (((s + 1 : ℕ) : ℝ) ^ 2)⁻¹) :=
          Finset.sum_le_sum (fun j₁ hj₁ => Finset.sum_le_sum (fun j₂ hj₂ => hterm_j12 j₁ hj₁ j₂ hj₂))
      _ = _ := by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
  calc ((M : ℝ) / (d : ℝ)) * ‖∑ u₁ ∈ S₁, _‖
      ≤ ((M : ℝ) / (d : ℝ)) * (80 * D_max ^ 2 *
          (∑ j₁ ∈ Finset.range (Nat.log 2 N' + 1), ∑ j₂ ∈ Finset.range (Nat.log 2 N' + 1),
            B_dyad j₁ j₂ * Real.sqrt ((2 ^ j₁ * 2 ^ j₂ : ℕ) : ℝ) * Real.sqrt (B₁ j₁ * B₂ j₂)) *
          Real.sqrt (∑ u₁ ∈ S₁, ‖w₁ u₁‖ ^ 2) * Real.sqrt (∑ u₂ ∈ S₂, ‖w₂ u₂‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left hdiv_bd (by positivity)
    _ = 80 * D_max ^ 2 * (((M : ℝ) / (d : ℝ)) *
          (∑ j₁ ∈ Finset.range (Nat.log 2 N' + 1), ∑ j₂ ∈ Finset.range (Nat.log 2 N' + 1),
            B_dyad j₁ j₂ * Real.sqrt ((2 ^ j₁ * 2 ^ j₂ : ℕ) : ℝ) * Real.sqrt (B₁ j₁ * B₂ j₂))) *
          (Real.sqrt (∑ u₁ ∈ S₁, ‖w₁ u₁‖ ^ 2) * Real.sqrt (∑ u₂ ∈ S₂, ‖w₂ u₂‖ ^ 2)) := by ring
    _ ≤ 80 * D_max ^ 2 * (((M : ℝ) / (d : ℝ)) *
          (∑ j₁ ∈ Finset.range (Nat.log 2 N' + 1), ∑ j₂ ∈ Finset.range (Nat.log 2 N' + 1),
            B_dyad j₁ j₂ * Real.sqrt ((2 ^ j₁ * 2 ^ j₂ : ℕ) : ℝ) * Real.sqrt (B₁ j₁ * B₂ j₂))) *
          (W₁ * W₂ / N'_r) := by
        have hnn : 0 ≤ 80 * D_max ^ 2 * (((M : ℝ) / (d : ℝ)) *
            (∑ j₁ ∈ Finset.range (Nat.log 2 N' + 1), ∑ j₂ ∈ Finset.range (Nat.log 2 N' + 1),
              B_dyad j₁ j₂ * Real.sqrt ((2 ^ j₁ * 2 ^ j₂ : ℕ) : ℝ) * Real.sqrt (B₁ j₁ * B₂ j₂))) :=
          mul_nonneg (by positivity) (mul_nonneg (by positivity)
            (Finset.sum_nonneg (fun j₁ _ => Finset.sum_nonneg (fun j₂ _ => by dsimp only [B_dyad]; positivity))))
        exact mul_le_mul_of_nonneg_left hW_prod hnn
    _ = 80 * D_max ^ 2 * (((M : ℝ) / (d : ℝ)) *
          (∑ j₁ ∈ Finset.range (Nat.log 2 N' + 1), ∑ j₂ ∈ Finset.range (Nat.log 2 N' + 1),
            B_dyad j₁ j₂ * Real.sqrt ((2 ^ j₁ * 2 ^ j₂ : ℕ) : ℝ) * Real.sqrt (B₁ j₁ * B₂ j₂)) / N'_r) *
          (W₁ * W₂) := by ring
    _ ≤ 80 * D_max ^ 2 * (((Nat.log 2 N' + 1 : ℝ) ^ 2) * ((3 * (10 : ℝ) ^ 8) * C_IH * (((M * N₀ : ℕ) : ℝ) ^ δ) *
          (M : ℝ) * (((2 : ℝ) ^ (-(1 - δ))) ^ j) * (((s + 1 : ℕ) : ℝ) ^ 2)⁻¹)) * (W₁ * W₂) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum_j12 (by positivity)) (by positivity)
    _ ≤ (10 : ℝ) ^ 11 * C_IH * D_max ^ 2 * ((Nat.log 2 N' + 1 : ℝ) ^ 2) * (((M * N₀ : ℕ) : ℝ) ^ δ) * (M : ℝ) *
          W₁ * W₂ * (((2 : ℝ) ^ (-(1 - δ))) ^ j) * (((s + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
        have hfac : 0 ≤ C_IH * D_max ^ 2 * ((Nat.log 2 N' + 1 : ℝ) ^ 2) * (((M * N₀ : ℕ) : ℝ) ^ δ) * (M : ℝ) *
            W₁ * W₂ * (((2 : ℝ) ^ (-(1 - δ))) ^ j) * (((s + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by positivity
        calc 80 * D_max ^ 2 * (((Nat.log 2 N' + 1 : ℝ) ^ 2) * ((3 * (10 : ℝ) ^ 8) * C_IH * (((M * N₀ : ℕ) : ℝ) ^ δ) *
              (M : ℝ) * (((2 : ℝ) ^ (-(1 - δ))) ^ j) * (((s + 1 : ℕ) : ℝ) ^ 2)⁻¹)) * (W₁ * W₂)
            = (24 * (10 : ℝ) ^ 9) * (C_IH * D_max ^ 2 * ((Nat.log 2 N' + 1 : ℝ) ^ 2) * (((M * N₀ : ℕ) : ℝ) ^ δ) * (M : ℝ) *
                W₁ * W₂ * (((2 : ℝ) ^ (-(1 - δ))) ^ j) * (((s + 1 : ℕ) : ℝ) ^ 2)⁻¹) := by ring
          _ ≤ (10 : ℝ) ^ 11 * (C_IH * D_max ^ 2 * ((Nat.log 2 N' + 1 : ℝ) ^ 2) * (((M * N₀ : ℕ) : ℝ) ^ δ) * (M : ℝ) *
                W₁ * W₂ * (((2 : ℝ) ^ (-(1 - δ))) ^ j) * (((s + 1 : ℕ) : ℝ) ^ 2)⁻¹) :=
              mul_le_mul_of_nonneg_right (by norm_num) hfac
          _ = _ := by ring

/-- **Slice Bound 1 (`M₃` tail, `m₀ > K`)**:
for fixed `g < N₀`, `d ∣ g`, mod-4 slices `S₁, S₂` of `[N₀/g, 2 N₀/g]`, and scale `c_scale ≥ 1/2`. -/
theorem M3Tail_slice_bound {C_IH δ ξ c_scale D_max : ℝ}
    {M N₀ g d K u_ref : ℕ}
    (hC : 0 < C_IH) (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1 / 2)
    (hξ1 : 1 < ξ) (hξ2 : ξ ≤ 2) (hc_ge : 1 / 2 ≤ c_scale) (hD_nn : 0 ≤ D_max)
    (hM : 1 ≤ M) (hN₀ : 1 ≤ N₀) (hM_ge : (N₀ : ℝ) ^ (2 - 1 / ξ) ≤ (M : ℝ))
    (hK_ge : (N₀ : ℝ) ^ 2 / (M : ℝ) ≤ (K + 1 : ℝ)) (hK_le : K + 1 ≤ M)
    (hg_pos : 0 < g) (_hg_lt : g < N₀)
    (hd_odd : Odd d) (hd_sqf : Squarefree d) (hd_dvd : d ∣ g)
    (hIH : ∀ X Y : ℕ, 1 ≤ X → 1 ≤ Y →
      QuadSieveBound X Y (C_IH * ((X * Y : ℝ) ^ δ) * ((X : ℝ) + (Y : ℝ) ^ ξ)))
    (S₁ S₂ : Finset ℕ) (hS1 : S₁ ⊆ oddSqf (2 * N₀ / g)) (hS2 : S₂ ⊆ oddSqf (2 * N₀ / g))
    (hS1_rng : ∀ u ∈ S₁, (N₀ : ℝ) / (g : ℝ) ≤ (u : ℝ) ∧ (u : ℝ) ≤ 2 * ((N₀ : ℝ) / (g : ℝ)))
    (hS2_rng : ∀ u ∈ S₂, (N₀ : ℝ) / (g : ℝ) ≤ (u : ℝ) ∧ (u : ℝ) ≤ 2 * ((N₀ : ℝ) / (g : ℝ)))
    (hD1 : ∀ u ∈ S₁, (u.divisors.card : ℝ) ≤ D_max)
    (hD2 : ∀ u ∈ S₂, (u.divisors.card : ℝ) ≤ D_max)
    (a₁ a₂ : ℕ → ℂ) :
    ‖∑ u₁ ∈ S₁, ∑ u₂ ∈ S₂, if Nat.Coprime u₁ u₂ then
        a₁ u₁ * a₂ u₂ * (((M : ℝ) / (d : ℝ) / Real.sqrt ((u₁ * u₂ : ℕ) : ℝ) : ℝ) : ℂ) *
        ∑' m₀ : ℕ, if Odd m₀ ∧ Squarefree m₀ ∧ K < m₀ then
          (jacobiSym (m₀ : ℤ) (u₁ * u₂) : ℂ) *
            ∑ e₁ ∈ u₁.divisors, ∑ e₂ ∈ u₂.divisors,
              (ArithmeticFunction.moebius e₁ : ℂ) * (ArithmeticFunction.moebius e₂ : ℂ) *
                ∑' s : ℕ, (wSixHat_jac u_ref (c_scale * ((pairK0 m₀ d * (e₁ * e₂ * (s + 1)) ^ 2 : ℕ) : ℝ) *
                  ((M : ℝ) / (d : ℝ)) / ((u₁ * u₂ : ℕ) : ℝ)) : ℂ)
        else 0
      else 0‖ ≤
      (10 : ℝ) ^ 12 * C_IH * D_max ^ 2 * ((Nat.log 2 (max 1 (2 * N₀ / g)) + 1 : ℝ) ^ 2) *
        (((M * N₀ : ℕ) : ℝ) ^ δ) * (M : ℝ) *
        Real.sqrt (∑ u₁ ∈ S₁, ‖a₁ u₁‖ ^ 2) * Real.sqrt (∑ u₂ ∈ S₂, ‖a₂ u₂‖ ^ 2) := by
  set N' : ℕ := 2 * N₀ / g
  have hS1_pos : ∀ u ∈ S₁, 0 < u ∧ u ≤ N' := fun u hu => by
    have hm := hS1 hu; simp only [oddSqf, Finset.mem_filter, Finset.mem_Icc] at hm; exact hm.1
  have hS2_pos : ∀ u ∈ S₂, 0 < u ∧ u ≤ N' := fun u hu => by
    have hm := hS2 hu; simp only [oddSqf, Finset.mem_filter, Finset.mem_Icc] at hm; exact hm.1
  by_cases hN'0 : N' = 0
  · have hS1_emp : S₁ = ∅ := by
      ext u; simp only [Finset.notMem_empty, iff_false]; intro hu; have := hS1_pos u hu; omega
    simp only [hS1_emp, Finset.sum_empty, norm_zero]; positivity
  have hN'_ge1 : 1 ≤ N' := Nat.pos_of_ne_zero hN'0
  rw [max_eq_right hN'_ge1]
  have hc_pos : 0 < c_scale := by linarith
  have hd_pos : 0 < d := by rcases hd_odd with ⟨t, rfl⟩; omega
  have hsum_m0_all : ∀ u₁ ∈ S₁, ∀ u₂ ∈ S₂, Summable (fun m₀ : ℕ =>
      if K < m₀ then
        (if Odd m₀ ∧ Squarefree m₀ then
          (jacobiSym (m₀ : ℤ) (u₁ * u₂) : ℂ) *
            ∑ e₁ ∈ u₁.divisors, ∑ e₂ ∈ u₂.divisors,
              (ArithmeticFunction.moebius e₁ : ℂ) * (ArithmeticFunction.moebius e₂ : ℂ) *
                ∑' s : ℕ, (wSixHat_jac u_ref (c_scale * ((pairK0 m₀ d * (e₁ * e₂ * (s + 1)) ^ 2 : ℕ) : ℝ) *
                  ((M : ℝ) / (d : ℝ)) / ((u₁ * u₂ : ℕ) : ℝ)) : ℂ)
        else 0)
      else 0) := fun u₁ hu1 u₂ hu2 => by
    refine (summable_m3Tail_m0 (K := K) (u_ref := u_ref) hd_odd hd_sqf hM (hS1_pos u₁ hu1).1 (hS2_pos u₂ hu2).1 hc_pos).congr (fun m₀ => ?_)
    by_cases hk : K < m₀ <;> by_cases ho : Odd m₀ ∧ Squarefree m₀ <;> simp [hk, ho]
  let Block (j : ℕ) : Finset ℕ :=
    (Finset.Ico (2 ^ j * (K + 1)) (2 * (2 ^ j * (K + 1)))).filter (fun m₀ => Odd m₀ ∧ Squarefree m₀)
  let TermJ (j : ℕ) : ℂ :=
    ∑ u₁ ∈ S₁, ∑ u₂ ∈ S₂, if Nat.Coprime u₁ u₂ then
      a₁ u₁ * a₂ u₂ * (((M : ℝ) / (d : ℝ) / Real.sqrt ((u₁ * u₂ : ℕ) : ℝ) : ℝ) : ℂ) *
      ∑ m₀ ∈ Block j, (jacobiSym (m₀ : ℤ) (u₁ * u₂) : ℂ) *
        ∑ e₁ ∈ u₁.divisors, ∑ e₂ ∈ u₂.divisors,
          (ArithmeticFunction.moebius e₁ : ℂ) * (ArithmeticFunction.moebius e₂ : ℂ) *
            ∑' s : ℕ, (wSixHat_jac u_ref (c_scale * ((pairK0 m₀ d * (e₁ * e₂ * (s + 1)) ^ 2 : ℕ) : ℝ) *
              ((M : ℝ) / (d : ℝ)) / ((u₁ * u₂ : ℕ) : ℝ)) : ℂ)
    else 0
  have hLHS_eq_tsum : (∑ u₁ ∈ S₁, ∑ u₂ ∈ S₂, if Nat.Coprime u₁ u₂ then
        a₁ u₁ * a₂ u₂ * (((M : ℝ) / (d : ℝ) / Real.sqrt ((u₁ * u₂ : ℕ) : ℝ) : ℝ) : ℂ) *
        ∑' m₀ : ℕ, if Odd m₀ ∧ Squarefree m₀ ∧ K < m₀ then
          (jacobiSym (m₀ : ℤ) (u₁ * u₂) : ℂ) *
            ∑ e₁ ∈ u₁.divisors, ∑ e₂ ∈ u₂.divisors,
              (ArithmeticFunction.moebius e₁ : ℂ) * (ArithmeticFunction.moebius e₂ : ℂ) *
                ∑' s : ℕ, (wSixHat_jac u_ref (c_scale * ((pairK0 m₀ d * (e₁ * e₂ * (s + 1)) ^ 2 : ℕ) : ℝ) *
                  ((M : ℝ) / (d : ℝ)) / ((u₁ * u₂ : ℕ) : ℝ)) : ℂ)
        else 0
      else 0) = ∑' j : ℕ, TermJ j := by
    have hpair : ∀ u₁ ∈ S₁, ∀ u₂ ∈ S₂,
        (if Nat.Coprime u₁ u₂ then
          a₁ u₁ * a₂ u₂ * (((M : ℝ) / (d : ℝ) / Real.sqrt ((u₁ * u₂ : ℕ) : ℝ) : ℝ) : ℂ) *
          ∑' m₀ : ℕ, if Odd m₀ ∧ Squarefree m₀ ∧ K < m₀ then
            (jacobiSym (m₀ : ℤ) (u₁ * u₂) : ℂ) *
              ∑ e₁ ∈ u₁.divisors, ∑ e₂ ∈ u₂.divisors,
                (ArithmeticFunction.moebius e₁ : ℂ) * (ArithmeticFunction.moebius e₂ : ℂ) *
                  ∑' s : ℕ, (wSixHat_jac u_ref (c_scale * ((pairK0 m₀ d * (e₁ * e₂ * (s + 1)) ^ 2 : ℕ) : ℝ) *
                    ((M : ℝ) / (d : ℝ)) / ((u₁ * u₂ : ℕ) : ℝ)) : ℂ)
          else 0
        else 0) =
        ∑' j : ℕ, if Nat.Coprime u₁ u₂ then
          a₁ u₁ * a₂ u₂ * (((M : ℝ) / (d : ℝ) / Real.sqrt ((u₁ * u₂ : ℕ) : ℝ) : ℝ) : ℂ) *
          ∑ m₀ ∈ Block j, (jacobiSym (m₀ : ℤ) (u₁ * u₂) : ℂ) *
            ∑ e₁ ∈ u₁.divisors, ∑ e₂ ∈ u₂.divisors,
              (ArithmeticFunction.moebius e₁ : ℂ) * (ArithmeticFunction.moebius e₂ : ℂ) *
                ∑' s : ℕ, (wSixHat_jac u_ref (c_scale * ((pairK0 m₀ d * (e₁ * e₂ * (s + 1)) ^ 2 : ℕ) : ℝ) *
                  ((M : ℝ) / (d : ℝ)) / ((u₁ * u₂ : ℕ) : ℝ)) : ℂ)
        else 0 := by
      intro u₁ hu1 u₂ hu2
      by_cases hcop : Nat.Coprime u₁ u₂
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hcop)]
        simp_rw [ite_eq_left_of_eq_true _ _ (eq_true hcop)]
        have hrew : (∑' m₀ : ℕ, if Odd m₀ ∧ Squarefree m₀ ∧ K < m₀ then
              (jacobiSym (m₀ : ℤ) (u₁ * u₂) : ℂ) *
                ∑ e₁ ∈ u₁.divisors, ∑ e₂ ∈ u₂.divisors,
                  (ArithmeticFunction.moebius e₁ : ℂ) * (ArithmeticFunction.moebius e₂ : ℂ) *
                    ∑' s : ℕ, (wSixHat_jac u_ref (c_scale * ((pairK0 m₀ d * (e₁ * e₂ * (s + 1)) ^ 2 : ℕ) : ℝ) *
                      ((M : ℝ) / (d : ℝ)) / ((u₁ * u₂ : ℕ) : ℝ)) : ℂ)
            else 0) =
            ∑' m₀ : ℕ, if K < m₀ then
              (if Odd m₀ ∧ Squarefree m₀ then
                (jacobiSym (m₀ : ℤ) (u₁ * u₂) : ℂ) *
                  ∑ e₁ ∈ u₁.divisors, ∑ e₂ ∈ u₂.divisors,
                    (ArithmeticFunction.moebius e₁ : ℂ) * (ArithmeticFunction.moebius e₂ : ℂ) *
                      ∑' s : ℕ, (wSixHat_jac u_ref (c_scale * ((pairK0 m₀ d * (e₁ * e₂ * (s + 1)) ^ 2 : ℕ) : ℝ) *
                        ((M : ℝ) / (d : ℝ)) / ((u₁ * u₂ : ℕ) : ℝ)) : ℂ)
              else 0)
            else 0 := tsum_congr (fun m₀ => by by_cases hk : K < m₀ <;> by_cases ho : Odd m₀ ∧ Squarefree m₀ <;> simp [hk, ho])
        rw [hrew, dyadic_tail_tsum_partition (hsum_m0_all u₁ hu1 u₂ hu2), ← tsum_mul_left]
        refine tsum_congr (fun j => congrArg _ (by dsimp only [Block]; rw [Finset.sum_filter]))
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hcop)]
        simp_rw [ite_eq_right_of_eq_false _ _ (eq_false hcop), tsum_zero]
    have hsum_j_pair : ∀ u₁ ∈ S₁, ∀ u₂ ∈ S₂, Summable (fun j : ℕ =>
        if Nat.Coprime u₁ u₂ then
          a₁ u₁ * a₂ u₂ * (((M : ℝ) / (d : ℝ) / Real.sqrt ((u₁ * u₂ : ℕ) : ℝ) : ℝ) : ℂ) *
          ∑ m₀ ∈ Block j, (jacobiSym (m₀ : ℤ) (u₁ * u₂) : ℂ) *
            ∑ e₁ ∈ u₁.divisors, ∑ e₂ ∈ u₂.divisors,
              (ArithmeticFunction.moebius e₁ : ℂ) * (ArithmeticFunction.moebius e₂ : ℂ) *
                ∑' s : ℕ, (wSixHat_jac u_ref (c_scale * ((pairK0 m₀ d * (e₁ * e₂ * (s + 1)) ^ 2 : ℕ) : ℝ) *
                  ((M : ℝ) / (d : ℝ)) / ((u₁ * u₂ : ℕ) : ℝ)) : ℂ)
        else 0) := by
      intro u₁ hu1 u₂ hu2
      by_cases hcop : Nat.Coprime u₁ u₂
      · simp_rw [ite_eq_left_of_eq_true _ _ (eq_true hcop)]
        have hfib := ((hsum_m0_all u₁ hu1 u₂ hu2).hasSum.tsum_fiberwise (fun m => Nat.log 2 (m / (K + 1)))).summable
        have hcongr : Summable (fun j : ℕ => ∑ m₀ ∈ Block j, (jacobiSym (m₀ : ℤ) (u₁ * u₂) : ℂ) *
            ∑ e₁ ∈ u₁.divisors, ∑ e₂ ∈ u₂.divisors,
              (ArithmeticFunction.moebius e₁ : ℂ) * (ArithmeticFunction.moebius e₂ : ℂ) *
                ∑' s : ℕ, (wSixHat_jac u_ref (c_scale * ((pairK0 m₀ d * (e₁ * e₂ * (s + 1)) ^ 2 : ℕ) : ℝ) *
                  ((M : ℝ) / (d : ℝ)) / ((u₁ * u₂ : ℕ) : ℝ)) : ℂ)) := by
          refine hfib.congr (fun j => ?_)
          set A := 2 ^ j * (K + 1)
          have hmem_iff : ∀ m : ℕ, (K < m ∧ Nat.log 2 (m / (K + 1)) = j) ↔ m ∈ Finset.Ico A (2 * A) := fun m => by
            simp only [Finset.mem_Ico, A]
            constructor
            · rintro ⟨hm, hlog⟩
              have hq_pos : 0 < m / (K + 1) := Nat.div_pos (by omega) (Nat.succ_pos K)
              have h1 : 2 ^ j ≤ m / (K + 1) := by rw [← hlog]; exact Nat.pow_log_le_self 2 hq_pos.ne'
              have h2 : m / (K + 1) < 2 ^ (j + 1) := by rw [← hlog]; exact Nat.lt_pow_succ_log_self (by norm_num) _
              rw [Nat.le_div_iff_mul_le (Nat.succ_pos K)] at h1
              rw [Nat.div_lt_iff_lt_mul (Nat.succ_pos K), pow_succ'] at h2
              exact ⟨h1, by linarith⟩
            · rintro ⟨h1, h2⟩
              have hge1 : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by norm_num)
              have hm_gt : K < m := by nlinarith
              refine ⟨hm_gt, ?_⟩
              have hq1 : 2 ^ j ≤ m / (K + 1) := (Nat.le_div_iff_mul_le (Nat.succ_pos K)).mpr h1
              have hq2 : m / (K + 1) < 2 ^ (j + 1) := by rw [Nat.div_lt_iff_lt_mul (Nat.succ_pos K), pow_succ']; linarith
              exact Nat.log_eq_of_pow_le_of_lt_pow hq1 hq2
          let F : Finset ↑((fun m => Nat.log 2 (m / (K + 1))) ⁻¹' {j}) := (Finset.Ico A (2 * A)).attach.map
            ⟨fun (x : {a // a ∈ Finset.Ico A (2 * A)}) => (⟨x.1, ((hmem_iff x.1).mpr x.2).2⟩ : ↑((fun m => Nat.log 2 (m / (K + 1))) ⁻¹' {j})),
             fun _ _ h => Subtype.ext (congrArg (fun z : ↑((fun m => Nat.log 2 (m / (K + 1))) ⁻¹' {j}) => z.1) h)⟩
          rw [tsum_eq_sum (s := F)]
          · rw [Finset.sum_map]
            let g_m : ℕ → ℂ := fun m₀ =>
              if K < m₀ then
                (if Odd m₀ ∧ Squarefree m₀ then
                  (jacobiSym (m₀ : ℤ) (u₁ * u₂) : ℂ) *
                    ∑ e₁ ∈ u₁.divisors, ∑ e₂ ∈ u₂.divisors,
                      (ArithmeticFunction.moebius e₁ : ℂ) * (ArithmeticFunction.moebius e₂ : ℂ) *
                        ∑' s : ℕ, (wSixHat_jac u_ref (c_scale * ((pairK0 m₀ d * (e₁ * e₂ * (s + 1)) ^ 2 : ℕ) : ℝ) *
                          ((M : ℝ) / (d : ℝ)) / ((u₁ * u₂ : ℕ) : ℝ)) : ℂ)
                else 0)
              else 0
            refine (Finset.sum_attach (Finset.Ico A (2 * A)) g_m).trans ?_
            dsimp only [Block, g_m]; rw [Finset.sum_filter]
            apply Finset.sum_congr rfl; intro m hm
            have hgt : K < m := ((hmem_iff m).mpr hm).1
            simp [hgt]
          · intro x hx
            by_contra hne
            have hgt : K < x.1 := by by_contra h; exact hne (ite_eq_right_of_eq_false _ _ (eq_false h))
            have hmem : x.1 ∈ Finset.Ico A (2 * A) := (hmem_iff x.1).mp ⟨hgt, x.2⟩
            apply hx; simp only [F, Finset.mem_map, Finset.mem_attach, true_and]
            exact ⟨⟨x.1, hmem⟩, Subtype.ext rfl⟩
        exact hcongr.mul_left _
      · simp_rw [ite_eq_right_of_eq_false _ _ (eq_false hcop)]; exact summable_zero
    calc _ = ∑ u₁ ∈ S₁, ∑ u₂ ∈ S₂, ∑' j : ℕ, _ :=
          Finset.sum_congr rfl (fun u₁ hu1 => Finset.sum_congr rfl (fun u₂ hu2 => hpair u₁ hu1 u₂ hu2))
      _ = ∑ u₁ ∈ S₁, ∑' j : ℕ, ∑ u₂ ∈ S₂, _ :=
          Finset.sum_congr rfl (fun u₁ hu1 => (Summable.tsum_finsetSum (fun u₂ hu2 => hsum_j_pair u₁ hu1 u₂ hu2)).symm)
      _ = ∑' j : ℕ, TermJ j :=
          (Summable.tsum_finsetSum (fun u₁ hu1 => summable_sum (fun u₂ hu2 => hsum_j_pair u₁ hu1 u₂ hu2))).symm
  rw [hLHS_eq_tsum]
  set C_J : ℝ := 2 * (10 : ℝ) ^ 11 * C_IH * D_max ^ 2 * ((Nat.log 2 N' + 1 : ℝ) ^ 2) *
    (((M * N₀ : ℕ) : ℝ) ^ δ) * (M : ℝ) *
    Real.sqrt (∑ u₁ ∈ S₁, ‖a₁ u₁‖ ^ 2) * Real.sqrt (∑ u₂ ∈ S₂, ‖a₂ u₂‖ ^ 2)
  have hTermJ_bd : ∀ j : ℕ, ‖TermJ j‖ ≤ C_J * (((2 : ℝ) ^ (-(1 - δ))) ^ j) := by
    intro j
    let w₁ : ℕ → ℂ := fun u => a₁ u / ((Real.sqrt (u : ℝ) : ℝ) : ℂ)
    let w₂ : ℕ → ℂ := fun u => a₂ u / ((Real.sqrt (u : ℝ) : ℝ) : ℂ)
    let TermJS (s : ℕ) : ℂ :=
      (((M : ℝ) / (d : ℝ) : ℝ) : ℂ) *
        ∑ u₁ ∈ S₁, ∑ u₂ ∈ S₂, if Nat.Coprime u₁ u₂ then
          w₁ u₁ * w₂ u₂ * ∑ m₀ ∈ Block j, (jacobiSym (m₀ : ℤ) (u₁ * u₂) : ℂ) *
            ∑ e₁ ∈ u₁.divisors, ∑ e₂ ∈ u₂.divisors,
              (ArithmeticFunction.moebius e₁ : ℂ) * (ArithmeticFunction.moebius e₂ : ℂ) *
                (wSixHat_jac u_ref (c_scale * ((pairK0 m₀ d * (e₁ * e₂ * (s + 1)) ^ 2 : ℕ) : ℝ) *
                  ((M : ℝ) / (d : ℝ)) / ((u₁ * u₂ : ℕ) : ℝ)) : ℂ)
        else 0
    have hTJ_eq_tsum_s : TermJ j = ∑' s : ℕ, TermJS s := by
      have hs_sum : ∀ u₁ ∈ S₁, ∀ u₂ ∈ S₂, ∀ m₀ ∈ Block j, ∀ e₁ ∈ u₁.divisors, ∀ e₂ ∈ u₂.divisors,
          Summable (fun s : ℕ => (wSixHat_jac u_ref (c_scale * ((pairK0 m₀ d * (e₁ * e₂ * (s + 1)) ^ 2 : ℕ) : ℝ) *
            ((M : ℝ) / (d : ℝ)) / ((u₁ * u₂ : ℕ) : ℝ)) : ℂ)) := by
        intro u₁ hu1 u₂ hu2 m₀ hm₀ e₁ he₁ e₂ he₂
        have hm_os := (Finset.mem_filter.mp hm₀).2
        have hpk_pos : 0 < pairK0 m₀ d := by rcases (pairK0_spec hd_odd hd_sqf hm_os.1 hm_os.2).1 with ⟨t, ht⟩; omega
        have he1_pos : 0 < e₁ := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors he₁) (hS1_pos u₁ hu1).1
        have he2_pos : 0 < e₂ := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors he₂) (hS2_pos u₂ hu2).1
        have hβ_pos : 0 < c_scale * ((pairK0 m₀ d * (e₁ * e₂) ^ 2 : ℕ) : ℝ) * ((M : ℝ) / (d : ℝ)) / ((u₁ * u₂ : ℕ) : ℝ) := by
          have : 0 < u₁ * u₂ := mul_pos (hS1_pos u₁ hu1).1 (hS2_pos u₂ hu2).1
          positivity
        refine (Complex.ofRealCLM.summable (summable_wSixHat_jac_sq (u := u_ref) hβ_pos)).congr (fun s => ?_)
        exact congrArg (fun r : ℝ => (wSixHat_jac u_ref r : ℂ)) (by push_cast; ring)
      have hterm_s : ∀ u₁ ∈ S₁, ∀ u₂ ∈ S₂,
          (if Nat.Coprime u₁ u₂ then
            a₁ u₁ * a₂ u₂ * (((M : ℝ) / (d : ℝ) / Real.sqrt ((u₁ * u₂ : ℕ) : ℝ) : ℝ) : ℂ) *
            ∑ m₀ ∈ Block j, (jacobiSym (m₀ : ℤ) (u₁ * u₂) : ℂ) *
              ∑ e₁ ∈ u₁.divisors, ∑ e₂ ∈ u₂.divisors,
                (ArithmeticFunction.moebius e₁ : ℂ) * (ArithmeticFunction.moebius e₂ : ℂ) *
                  ∑' s : ℕ, (wSixHat_jac u_ref (c_scale * ((pairK0 m₀ d * (e₁ * e₂ * (s + 1)) ^ 2 : ℕ) : ℝ) *
                    ((M : ℝ) / (d : ℝ)) / ((u₁ * u₂ : ℕ) : ℝ)) : ℂ)
          else 0) =
          ∑' s : ℕ, (((M : ℝ) / (d : ℝ) : ℝ) : ℂ) *
            (if Nat.Coprime u₁ u₂ then
              w₁ u₁ * w₂ u₂ * ∑ m₀ ∈ Block j, (jacobiSym (m₀ : ℤ) (u₁ * u₂) : ℂ) *
                ∑ e₁ ∈ u₁.divisors, ∑ e₂ ∈ u₂.divisors,
                  (ArithmeticFunction.moebius e₁ : ℂ) * (ArithmeticFunction.moebius e₂ : ℂ) *
                    (wSixHat_jac u_ref (c_scale * ((pairK0 m₀ d * (e₁ * e₂ * (s + 1)) ^ 2 : ℕ) : ℝ) *
                      ((M : ℝ) / (d : ℝ)) / ((u₁ * u₂ : ℕ) : ℝ)) : ℂ)
            else 0) := by
        intro u₁ hu1 u₂ hu2
        by_cases hcop : Nat.Coprime u₁ u₂
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hcop)]
          simp_rw [ite_eq_left_of_eq_true _ _ (eq_true hcop)]
          have hsw_e : ∀ m₀ ∈ Block j,
              (∑ e₁ ∈ u₁.divisors, ∑ e₂ ∈ u₂.divisors,
                (ArithmeticFunction.moebius e₁ : ℂ) * (ArithmeticFunction.moebius e₂ : ℂ) *
                  ∑' s : ℕ, (wSixHat_jac u_ref (c_scale * ((pairK0 m₀ d * (e₁ * e₂ * (s + 1)) ^ 2 : ℕ) : ℝ) *
                    ((M : ℝ) / (d : ℝ)) / ((u₁ * u₂ : ℕ) : ℝ)) : ℂ)) =
              ∑' s : ℕ, ∑ e₁ ∈ u₁.divisors, ∑ e₂ ∈ u₂.divisors,
                (ArithmeticFunction.moebius e₁ : ℂ) * (ArithmeticFunction.moebius e₂ : ℂ) *
                  (wSixHat_jac u_ref (c_scale * ((pairK0 m₀ d * (e₁ * e₂ * (s + 1)) ^ 2 : ℕ) : ℝ) *
                    ((M : ℝ) / (d : ℝ)) / ((u₁ * u₂ : ℕ) : ℝ)) : ℂ) := fun m₀ hm₀ => by
            calc _ = ∑ e₁ ∈ u₁.divisors, ∑ e₂ ∈ u₂.divisors, ∑' s : ℕ, _ :=
                  Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => tsum_mul_left.symm))
              _ = ∑ e₁ ∈ u₁.divisors, ∑' s : ℕ, ∑ e₂ ∈ u₂.divisors, _ :=
                  Finset.sum_congr rfl (fun e₁ he₁ => (Summable.tsum_finsetSum (fun e₂ he₂ => (hs_sum u₁ hu1 u₂ hu2 m₀ hm₀ e₁ he₁ e₂ he₂).mul_left _)).symm)
              _ = _ := (Summable.tsum_finsetSum (fun e₁ he₁ => summable_sum (fun e₂ he₂ => (hs_sum u₁ hu1 u₂ hu2 m₀ hm₀ e₁ he₁ e₂ he₂).mul_left _))).symm
          have hsw_m : (∑ m₀ ∈ Block j, (jacobiSym (m₀ : ℤ) (u₁ * u₂) : ℂ) *
              ∑ e₁ ∈ u₁.divisors, ∑ e₂ ∈ u₂.divisors,
                (ArithmeticFunction.moebius e₁ : ℂ) * (ArithmeticFunction.moebius e₂ : ℂ) *
                  ∑' s : ℕ, (wSixHat_jac u_ref (c_scale * ((pairK0 m₀ d * (e₁ * e₂ * (s + 1)) ^ 2 : ℕ) : ℝ) *
                    ((M : ℝ) / (d : ℝ)) / ((u₁ * u₂ : ℕ) : ℝ)) : ℂ)) =
              ∑' s : ℕ, ∑ m₀ ∈ Block j, (jacobiSym (m₀ : ℤ) (u₁ * u₂) : ℂ) *
                ∑ e₁ ∈ u₁.divisors, ∑ e₂ ∈ u₂.divisors,
                  (ArithmeticFunction.moebius e₁ : ℂ) * (ArithmeticFunction.moebius e₂ : ℂ) *
                    (wSixHat_jac u_ref (c_scale * ((pairK0 m₀ d * (e₁ * e₂ * (s + 1)) ^ 2 : ℕ) : ℝ) *
                      ((M : ℝ) / (d : ℝ)) / ((u₁ * u₂ : ℕ) : ℝ)) : ℂ) := by
            calc _ = ∑ m₀ ∈ Block j, ∑' s : ℕ, _ :=
                  Finset.sum_congr rfl (fun m₀ hm₀ => by rw [hsw_e m₀ hm₀, ← tsum_mul_left])
              _ = _ := (Summable.tsum_finsetSum (fun m₀ hm₀ =>
                  (summable_sum (fun e₁ he₁ => summable_sum (fun e₂ he₂ => (hs_sum u₁ hu1 u₂ hu2 m₀ hm₀ e₁ he₁ e₂ he₂).mul_left _))).mul_left _)).symm
          rw [hsw_m, ← tsum_mul_left]
          refine tsum_congr (fun s => ?_)
          have hsqrt_u : Real.sqrt ((u₁ * u₂ : ℕ) : ℝ) = Real.sqrt (u₁ : ℝ) * Real.sqrt (u₂ : ℝ) := by
            rw [Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _)]
          have hu1_sq_ne : ((Real.sqrt (u₁ : ℝ) : ℝ) : ℂ) ≠ 0 :=
            Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by exact_mod_cast (hS1_pos u₁ hu1).1)).ne'
          have hu2_sq_ne : ((Real.sqrt (u₂ : ℝ) : ℝ) : ℂ) ≠ 0 :=
            Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by exact_mod_cast (hS2_pos u₂ hu2).1)).ne'
          set S_in : ℂ := ∑ m₀ ∈ Block j, (jacobiSym (m₀ : ℤ) (u₁ * u₂) : ℂ) *
            ∑ e₁ ∈ u₁.divisors, ∑ e₂ ∈ u₂.divisors,
              (ArithmeticFunction.moebius e₁ : ℂ) * (ArithmeticFunction.moebius e₂ : ℂ) *
                (wSixHat_jac u_ref (c_scale * ((pairK0 m₀ d * (e₁ * e₂ * (s + 1)) ^ 2 : ℕ) : ℝ) *
                  ((M : ℝ) / (d : ℝ)) / ((u₁ * u₂ : ℕ) : ℝ)) : ℂ)
          dsimp only [w₁, w₂]; rw [hsqrt_u]; push_cast; field_simp [hu1_sq_ne, hu2_sq_ne]
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hcop)]
          simp_rw [ite_eq_right_of_eq_false _ _ (eq_false hcop), mul_zero, tsum_zero]
      have hsum_pair_s : ∀ u₁ ∈ S₁, ∀ u₂ ∈ S₂, Summable (fun s : ℕ => (((M : ℝ) / (d : ℝ) : ℝ) : ℂ) *
          (if Nat.Coprime u₁ u₂ then
            w₁ u₁ * w₂ u₂ * ∑ m₀ ∈ Block j, (jacobiSym (m₀ : ℤ) (u₁ * u₂) : ℂ) *
              ∑ e₁ ∈ u₁.divisors, ∑ e₂ ∈ u₂.divisors,
                (ArithmeticFunction.moebius e₁ : ℂ) * (ArithmeticFunction.moebius e₂ : ℂ) *
                  (wSixHat_jac u_ref (c_scale * ((pairK0 m₀ d * (e₁ * e₂ * (s + 1)) ^ 2 : ℕ) : ℝ) *
                    ((M : ℝ) / (d : ℝ)) / ((u₁ * u₂ : ℕ) : ℝ)) : ℂ)
          else 0)) := fun u₁ hu1 u₂ hu2 => by
        by_cases hcop : Nat.Coprime u₁ u₂
        · simp_rw [ite_eq_left_of_eq_true _ _ (eq_true hcop)]
          exact ((summable_sum (fun m₀ hm₀ => (summable_sum (fun e₁ he₁ => summable_sum (fun e₂ he₂ =>
            (hs_sum u₁ hu1 u₂ hu2 m₀ hm₀ e₁ he₁ e₂ he₂).mul_left _))).mul_left _)).mul_left _).mul_left _
        · simp_rw [ite_eq_right_of_eq_false _ _ (eq_false hcop), mul_zero]; exact summable_zero
      dsimp only [TermJ, TermJS]
      calc _ = ∑ u₁ ∈ S₁, ∑ u₂ ∈ S₂, ∑' s : ℕ, _ :=
            Finset.sum_congr rfl (fun u₁ hu1 => Finset.sum_congr rfl (fun u₂ hu2 => hterm_s u₁ hu1 u₂ hu2))
        _ = ∑ u₁ ∈ S₁, ∑' s : ℕ, ∑ u₂ ∈ S₂, _ :=
            Finset.sum_congr rfl (fun u₁ hu1 => (Summable.tsum_finsetSum (fun u₂ hu2 => hsum_pair_s u₁ hu1 u₂ hu2)).symm)
        _ = ∑' s : ℕ, ∑ u₁ ∈ S₁, ∑ u₂ ∈ S₂, _ :=
            (Summable.tsum_finsetSum (fun u₁ hu1 => summable_sum (fun u₂ hu2 => hsum_pair_s u₁ hu1 u₂ hu2))).symm
        _ = _ := tsum_congr (fun s => by rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro u₁ _; rw [Finset.mul_sum])
    rw [hTJ_eq_tsum_s]
    have hTermJS_bd : ∀ s : ℕ, ‖TermJS s‖ ≤ ((C_J / 2) * (((2 : ℝ) ^ (-(1 - δ))) ^ j)) * (((s + 1 : ℕ) : ℝ) ^ 2)⁻¹ := fun s => by
      have h1 := m3Tail_block_s_bound (u_ref := u_ref) (j := j) (s := s)
        hC hδ_pos hδ_le hξ1 hξ2 hc_ge hD_nn hM hN₀ hM_ge hK_ge hK_le hg_pos hN'_ge1
        hd_odd hd_sqf hd_dvd hIH S₁ S₂ hS1 hS2 hS1_rng hS2_rng hD1 hD2 a₁ a₂
      exact h1.trans (le_of_eq (by dsimp only [C_J, N']; ring))
    have hdom_s : Summable (fun s : ℕ => ((C_J / 2) * (((2 : ℝ) ^ (-(1 - δ))) ^ j)) * (((s + 1 : ℕ) : ℝ) ^ 2)⁻¹) :=
      ((Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)).comp_injective Nat.succ_injective).mul_left _
    have hsn_s : Summable (fun s : ℕ => ‖TermJS s‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hTermJS_bd hdom_s
    calc ‖∑' s : ℕ, TermJS s‖
        ≤ ∑' s : ℕ, ‖TermJS s‖ := norm_tsum_le_tsum_norm hsn_s
      _ ≤ ∑' s : ℕ, ((C_J / 2) * (((2 : ℝ) ^ (-(1 - δ))) ^ j)) * (((s + 1 : ℕ) : ℝ) ^ 2)⁻¹ :=
          hsn_s.tsum_le_tsum hTermJS_bd hdom_s
      _ = ((C_J / 2) * (((2 : ℝ) ^ (-(1 - δ))) ^ j)) * ∑' s : ℕ, (((s + 1 : ℕ) : ℝ) ^ 2)⁻¹ := tsum_mul_left
      _ ≤ ((C_J / 2) * (((2 : ℝ) ^ (-(1 - δ))) ^ j)) * 2 := by
          have hrew : (∑' s : ℕ, (((s + 1 : ℕ) : ℝ) ^ 2)⁻¹) = ∑' s : ℕ, (1 : ℝ) / ((s + 1 : ℕ) : ℝ) ^ 2 :=
            tsum_congr (fun s => by rw [one_div])
          rw [hrew]; exact mul_le_mul_of_nonneg_left tsum_inv_succ_sq_le_two (by dsimp only [C_J]; positivity)
      _ = C_J * (((2 : ℝ) ^ (-(1 - δ))) ^ j) := by ring
  set r : ℝ := (2 : ℝ) ^ (-(1 - δ))
  have hr_nn : 0 ≤ r := by dsimp only [r]; positivity
  have hr_le : r ≤ 3 / 4 := by
    have h1 : r ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have h2 : (2 : ℝ) ^ (-(1 / 2 : ℝ)) = (Real.sqrt 2)⁻¹ := by rw [Real.rpow_neg two_pos.le, Real.sqrt_eq_rpow]
    have hsq2 : (4 / 3 : ℝ) ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
    have h3 : (Real.sqrt 2)⁻¹ ≤ 3 / 4 := (inv_anti₀ (by norm_num) hsq2).trans (by norm_num)
    exact h1.trans (h2.le.trans h3)
  have hr_lt1 : r < 1 := by linarith
  have hdom_j : Summable (fun j : ℕ => C_J * r ^ j) := (summable_geometric_of_lt_one hr_nn hr_lt1).mul_left C_J
  have hsn_j : Summable (fun j : ℕ => ‖TermJ j‖) := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hTermJ_bd hdom_j
  have hgeom_le : (∑' j : ℕ, r ^ j) ≤ 4 := by
    rw [tsum_geometric_of_lt_one hr_nn hr_lt1]
    exact (inv_anti₀ (by norm_num) (by linarith : (1 / 4 : ℝ) ≤ 1 - r)).trans (by norm_num)
  calc ‖∑' j : ℕ, TermJ j‖
      ≤ ∑' j : ℕ, ‖TermJ j‖ := norm_tsum_le_tsum_norm hsn_j
    _ ≤ ∑' j : ℕ, C_J * r ^ j := hsn_j.tsum_le_tsum hTermJ_bd hdom_j
    _ = C_J * ∑' j : ℕ, r ^ j := tsum_mul_left
    _ ≤ C_J * 4 := mul_le_mul_of_nonneg_left hgeom_le (by dsimp only [C_J]; positivity)
    _ ≤ (10 : ℝ) ^ 12 * C_IH * D_max ^ 2 * ((Nat.log 2 N' + 1 : ℝ) ^ 2) * (((M * N₀ : ℕ) : ℝ) ^ δ) * (M : ℝ) *
          Real.sqrt (∑ u₁ ∈ S₁, ‖a₁ u₁‖ ^ 2) * Real.sqrt (∑ u₂ ∈ S₂, ‖a₂ u₂‖ ^ 2) := by
        dsimp only [C_J]
        have hfac : 0 ≤ C_IH * D_max ^ 2 * ((Nat.log 2 N' + 1 : ℝ) ^ 2) * (((M * N₀ : ℕ) : ℝ) ^ δ) * (M : ℝ) *
            Real.sqrt (∑ u₁ ∈ S₁, ‖a₁ u₁‖ ^ 2) * Real.sqrt (∑ u₂ ∈ S₂, ‖a₂ u₂‖ ^ 2) := by positivity
        nlinarith


end Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4
