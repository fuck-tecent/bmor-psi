import Mathlib
import Conjectures.Goldbach.Bfi1986WellFactorable4over7AndShiftedConvolution.ScsTau3Sum

/-!
Part 2 (`τ₃ * d` shifted convolution at `x^(8/9 + ε)`, `1 ≤ h ≤ x^(2/3)`):
Real-argument `∑_{n ≤ Z} τ₃(n)` (valid for ALL `Z > 0`) and exact multiplicative shift
convolution `scsTau3_mul_eq_conv` for `τ₃(k * m)` (`ScsTau3Shift`).
-/

noncomputable section

namespace Bfi47Scs

open Finset Filter BigOperators
open scoped Topology

/-! ### 4. Real-argument `∑_{n ≤ Z} τ₃(n)` (for ALL `Z > 0`) and exact multiplicative shift `τ₃(k * m)` -/

/-- The 3 coefficients `(a₂, a₁, a₀)` of the `∑_{n ≤ Z} τ₃(n)` main term. -/
def scsTau3A2 : ℝ := 1 / 2
def scsTau3A1 : ℝ := 3 * scsGamma0 - 1
def scsTau3A0 : ℝ := 3 * scsGamma0 ^ 2 - 3 * scsGamma0 - 3 * scsGamma1 + 1

/-- Real-argument asymptotic for `∑_{n=1}^{⌊Z⌋} τ₃(n)` valid for ALL `Z > 0` (including `0 < Z < 1`!):
`|∑_{n=1}^{⌊Z⌋} τ₃(n) - Z * (a₂ (log Z)^2 + a₁ log Z + a₀)| ≤ C * Z^(2/3) * (1 + max 0 (log Z))^2`. -/
theorem sum_tau3_asymp_real :
    ∃ C_t3r : ℝ, 0 < C_t3r ∧ ∀ Z : ℝ, 0 < Z →
      |(∑ n ∈ Finset.Icc 1 ⌊Z⌋₊, scsTau3 n) -
        Z * (scsTau3A2 * (Real.log Z) ^ 2 + scsTau3A1 * Real.log Z + scsTau3A0)| ≤
        C_t3r * Z ^ ((2 : ℝ) / 3) * (1 + max 0 (Real.log Z)) ^ 2 := by
  obtain ⟨C_t3, hCt3_pos, hCt3⟩ := sum_tau3_asymp
  have hgamma0_bd : 0 ≤ scsGamma0 ∧ scsGamma0 ≤ 1 := by
    refine ⟨tsum_nonneg fun n => (scsGamma0Term_bounds n).1, ?_⟩
    have htel : HasSum (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2)) 1 := by
      rw [hasSum_iff_tendsto_nat_of_nonneg (fun n => by
        rw [sub_nonneg]; exact one_div_le_one_div_of_le (by positivity) (by linarith))]
      have hp : ∀ K : ℕ, (∑ n ∈ Finset.range K, ((1 : ℝ) / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2))) = 1 - 1 / ((K : ℝ) + 1) := fun K => by
        have := Finset.sum_range_sub' (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) K
        simp only [Nat.cast_zero, zero_add, div_one] at this
        rw [← this]; refine Finset.sum_congr rfl fun n _ => by push_cast; ring_nf
      simp_rw [hp]
      have hl : Tendsto (fun K : ℕ => (1 : ℝ) / ((K : ℝ) + 1)) atTop (𝓝 0) := by
        simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa only [sub_zero] using tendsto_const_nhds.sub hl
    calc scsGamma0 ≤ ∑' n : ℕ, ((1 : ℝ) / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2)) :=
          summable_scsGamma0Term.tsum_le_tsum (fun n => (scsGamma0Term_bounds n).2.trans_eq
            (by field_simp [(by positivity : (0 : ℝ) < (n : ℝ) + 1).ne', (by positivity : (0 : ℝ) < (n : ℝ) + 2).ne']; ring))
            htel.summable
      _ = 1 := htel.tsum_eq
  have hgamma1_bd : |scsGamma1| ≤ 16 := by
    have h1 := harmonic_log_sum_asymp (N := 1) le_rfl
    simp only [Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, Real.log_one, zero_div,
      sq, mul_zero, zero_add, div_one, zero_sub, abs_neg] at h1
    linarith only [h1]
  have ha1_bd : |scsTau3A1| ≤ 3 := by
    unfold scsTau3A1; rw [abs_le]; constructor <;> linarith only [hgamma0_bd.1, hgamma0_bd.2]
  have ha0_bd : |scsTau3A0| ≤ 60 := by
    unfold scsTau3A0
    have h1 : scsGamma0 ^ 2 ≤ 1 := by nlinarith only [hgamma0_bd.1, hgamma0_bd.2]
    have h2 : |3 * scsGamma1| ≤ 48 := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]; linarith only [hgamma1_bd]
    rw [abs_le] at h2 ⊢; constructor <;> nlinarith only [hgamma0_bd.1, hgamma0_bd.2, h1, h2.1, h2.2]
  refine ⟨C_t3 + 2500, by positivity, fun Z hZ => ?_⟩
  by_cases hZ1 : Z < 1
  · -- `0 < Z < 1`: `⌊Z⌋₊ = 0`, and `Z^(1/3) * (1 + |log Z|)^2 ≤ 100`!
    have hfl0 : ⌊Z⌋₊ = 0 := Nat.floor_eq_zero.mpr hZ1
    rw [hfl0, show Finset.Icc 1 0 = ∅ by decide, Finset.sum_empty, zero_sub, abs_neg]
    have hlog_neg : Real.log Z ≤ 0 := Real.log_nonpos hZ.le hZ1.le
    have hmax0 : max (0 : ℝ) (Real.log Z) = 0 := max_eq_left hlog_neg
    rw [hmax0, add_zero, one_pow, mul_one]
    -- Key bound: for `t = -log Z ≥ 0`, `exp(-t/3) * (1 + t)^2 ≤ 10` since `exp(t/6) ≥ 1 + t/6`!
    set t : ℝ := -Real.log Z
    have ht_nn : 0 ≤ t := by dsimp only [t]; linarith only [hlog_neg]
    have hZ_exp : Z ^ ((1 : ℝ) / 3) = Real.exp (-t / 3) := by
      rw [Real.rpow_def_of_pos hZ]; congr 1; dsimp only [t]; ring
    have hexp_ge : 1 + t / 6 ≤ Real.exp (t / 6) := by
      have := Real.add_one_le_exp (t / 6); linarith only [this]
    have hZt2 : Z ^ ((1 : ℝ) / 3) * (1 + t) ^ 2 ≤ 36 := by
      rw [hZ_exp]
      have h1 : (1 + t) / 6 ≤ Real.exp (t / 6) := by linarith only [hexp_ge, ht_nn]
      have h2 : ((1 + t) / 6) ^ 2 ≤ (Real.exp (t / 6)) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
      have h3 : (Real.exp (t / 6)) ^ 2 = Real.exp (t / 3) := by rw [← Real.exp_nat_mul]; congr 1; ring
      have h4 : Real.exp (-t / 3) * Real.exp (t / 3) = 1 := by
        rw [← Real.exp_add, show -t / 3 + t / 3 = 0 by ring, Real.exp_zero]
      have h5 : (1 + t) ^ 2 ≤ 36 * Real.exp (t / 3) := by rw [h3] at h2; nlinarith only [h2]
      calc Real.exp (-t / 3) * (1 + t) ^ 2 ≤ Real.exp (-t / 3) * (36 * Real.exp (t / 3)) :=
            mul_le_mul_of_nonneg_left h5 (Real.exp_pos _).le
        _ = 36 * (Real.exp (-t / 3) * Real.exp (t / 3)) := by ring
        _ = 36 := by rw [h4, mul_one]
    have hpoly : |scsTau3A2 * (Real.log Z) ^ 2 + scsTau3A1 * Real.log Z + scsTau3A0| ≤ 60 * (1 + t) ^ 2 := by
      have htri : ∀ x y z : ℝ, |x + y + z| ≤ |x| + |y| + |z| := fun x y z =>
        (abs_add_le (x + y) z).trans (by linarith only [abs_add_le x y])
      refine (htri _ _ _).trans ?_
      rw [abs_mul, abs_mul, show scsTau3A2 = (1 / 2 : ℝ) from rfl,
        abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_of_nonneg (sq_nonneg _)]
      have hl_abs : |Real.log Z| = t := by dsimp only [t]; rw [abs_of_nonpos hlog_neg]
      have hl_sq : (Real.log Z) ^ 2 = t ^ 2 := by dsimp only [t]; ring
      rw [hl_abs, hl_sq]
      have hmid : |scsTau3A1| * t ≤ 3 * t := mul_le_mul_of_nonneg_right ha1_bd ht_nn
      nlinarith only [hmid, ha0_bd, ht_nn]
    have hZ_split : Z = Z ^ ((2 : ℝ) / 3) * Z ^ ((1 : ℝ) / 3) := by
      rw [← Real.rpow_add hZ]; norm_num
    rw [abs_mul, abs_of_pos hZ]
    calc Z * |scsTau3A2 * (Real.log Z) ^ 2 + scsTau3A1 * Real.log Z + scsTau3A0|
        ≤ (Z ^ ((2 : ℝ) / 3) * Z ^ ((1 : ℝ) / 3)) * (60 * (1 + t) ^ 2) := by
          rw [← hZ_split]; exact mul_le_mul_of_nonneg_left hpoly hZ.le
      _ = 60 * Z ^ ((2 : ℝ) / 3) * (Z ^ ((1 : ℝ) / 3) * (1 + t) ^ 2) := by ring
      _ ≤ 60 * Z ^ ((2 : ℝ) / 3) * 36 := mul_le_mul_of_nonneg_left hZt2 (by positivity)
      _ = 2160 * Z ^ ((2 : ℝ) / 3) := by ring
      _ ≤ (C_t3 + 2500) * Z ^ ((2 : ℝ) / 3) := by
          nlinarith only [hCt3_pos, show (0 : ℝ) < Z ^ ((2 : ℝ) / 3) by positivity]
  · -- `1 ≤ Z`: apply `sum_tau3_asymp` to `N = ⌊Z⌋₊ ≥ 1` and bound `|P(N) - P(Z)|`!
    push Not at hZ1
    set N : ℕ := ⌊Z⌋₊
    have hN1 : 1 ≤ N := Nat.le_floor hZ1
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
    have hN_le : (N : ℝ) ≤ Z := Nat.floor_le hZ.le
    have hZ_le : Z ≤ (N : ℝ) + 1 := (Nat.lt_floor_add_one Z).le
    have hLZ_nn : 0 ≤ Real.log Z := Real.log_nonneg hZ1
    have hLN_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN1)
    have hLN_le : Real.log (N : ℝ) ≤ Real.log Z := Real.log_le_log hNpos hN_le
    have hmax : max (0 : ℝ) (Real.log Z) = Real.log Z := max_eq_right hLZ_nn
    rw [hmax]
    have h1 := hCt3 N hN1
    have hlog_err : |Real.log (N : ℝ) - Real.log Z| ≤ 1 / (N : ℝ) := by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hLN_le), ← Real.log_div hZ.ne' hNpos.ne']
      calc Real.log (Z / (N : ℝ)) ≤ Z / (N : ℝ) - 1 := Real.log_le_sub_one_of_pos (by positivity)
        _ ≤ 1 / (N : ℝ) := by
            have := div_le_div_of_nonneg_right hZ_le hNpos.le
            rw [add_div, div_self hNpos.ne'] at this; linarith only [this]
    have hpoly_diff : |(N : ℝ) * (scsTau3A2 * (Real.log (N : ℝ)) ^ 2 + scsTau3A1 * Real.log (N : ℝ) + scsTau3A0) -
        Z * (scsTau3A2 * (Real.log Z) ^ 2 + scsTau3A1 * Real.log Z + scsTau3A0)| ≤
        100 * (1 + Real.log Z) ^ 2 := by
      have hrew : (N : ℝ) * (scsTau3A2 * (Real.log (N : ℝ)) ^ 2 + scsTau3A1 * Real.log (N : ℝ) + scsTau3A0) -
          Z * (scsTau3A2 * (Real.log Z) ^ 2 + scsTau3A1 * Real.log Z + scsTau3A0) =
          (N : ℝ) * (Real.log (N : ℝ) - Real.log Z) * (scsTau3A2 * (Real.log (N : ℝ) + Real.log Z) + scsTau3A1) +
          ((N : ℝ) - Z) * (scsTau3A2 * (Real.log Z) ^ 2 + scsTau3A1 * Real.log Z + scsTau3A0) := by ring
      rw [hrew]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos hNpos]
      have hNlog : (N : ℝ) * |Real.log (N : ℝ) - Real.log Z| ≤ 1 :=
        (mul_le_mul_of_nonneg_left hlog_err hNpos.le).trans_eq (mul_one_div_cancel hNpos.ne')
      have hNZ : |(N : ℝ) - Z| ≤ 1 := by rw [abs_le]; constructor <;> linarith only [hN_le, hZ_le]
      have hf1 : |scsTau3A2 * (Real.log (N : ℝ) + Real.log Z) + scsTau3A1| ≤ 3 + Real.log Z := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, show scsTau3A2 = (1 / 2 : ℝ) from rfl, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
          abs_of_nonneg (by linarith only [hLN_nn, hLZ_nn])]
        linarith only [hLN_le, ha1_bd]
      have hf2 : |scsTau3A2 * (Real.log Z) ^ 2 + scsTau3A1 * Real.log Z + scsTau3A0| ≤ 65 * (1 + Real.log Z) ^ 2 := by
        have htri : ∀ x y z : ℝ, |x + y + z| ≤ |x| + |y| + |z| := fun x y z =>
          (abs_add_le (x + y) z).trans (by linarith only [abs_add_le x y])
        refine (htri _ _ _).trans ?_
        rw [abs_mul, abs_mul, show scsTau3A2 = (1 / 2 : ℝ) from rfl,
          abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_of_nonneg (sq_nonneg _), abs_of_nonneg hLZ_nn]
        have hm : |scsTau3A1| * Real.log Z ≤ 3 * Real.log Z := mul_le_mul_of_nonneg_right ha1_bd hLZ_nn
        nlinarith only [hm, ha0_bd, hLZ_nn]
      have ht1 : (N : ℝ) * |Real.log (N : ℝ) - Real.log Z| * |scsTau3A2 * (Real.log (N : ℝ) + Real.log Z) + scsTau3A1| ≤
          1 * (3 + Real.log Z) := mul_le_mul hNlog hf1 (abs_nonneg _) (by norm_num)
      have ht2 : |(N : ℝ) - Z| * |scsTau3A2 * (Real.log Z) ^ 2 + scsTau3A1 * Real.log Z + scsTau3A0| ≤
          1 * (65 * (1 + Real.log Z) ^ 2) := mul_le_mul hNZ hf2 (abs_nonneg _) (by norm_num)
      nlinarith only [ht1, ht2, hLZ_nn]
    have htri : |(∑ n ∈ Finset.Icc 1 N, scsTau3 n) -
        Z * (scsTau3A2 * (Real.log Z) ^ 2 + scsTau3A1 * Real.log Z + scsTau3A0)| ≤
        |(∑ n ∈ Finset.Icc 1 N, scsTau3 n) -
          (N : ℝ) * (scsTau3A2 * (Real.log (N : ℝ)) ^ 2 + scsTau3A1 * Real.log (N : ℝ) + scsTau3A0)| +
        |(N : ℝ) * (scsTau3A2 * (Real.log (N : ℝ)) ^ 2 + scsTau3A1 * Real.log (N : ℝ) + scsTau3A0) -
          Z * (scsTau3A2 * (Real.log Z) ^ 2 + scsTau3A1 * Real.log Z + scsTau3A0)| := by
      have heq : (∑ n ∈ Finset.Icc 1 N, scsTau3 n) -
          Z * (scsTau3A2 * (Real.log Z) ^ 2 + scsTau3A1 * Real.log Z + scsTau3A0) =
          ((∑ n ∈ Finset.Icc 1 N, scsTau3 n) -
            (N : ℝ) * (scsTau3A2 * (Real.log (N : ℝ)) ^ 2 + scsTau3A1 * Real.log (N : ℝ) + scsTau3A0)) +
          ((N : ℝ) * (scsTau3A2 * (Real.log (N : ℝ)) ^ 2 + scsTau3A1 * Real.log (N : ℝ) + scsTau3A0) -
            Z * (scsTau3A2 * (Real.log Z) ^ 2 + scsTau3A1 * Real.log Z + scsTau3A0)) := by ring
      rw [heq]; exact abs_add_le _ _
    have hZ23_ge1 : (1 : ℝ) ≤ Z ^ ((2 : ℝ) / 3) := Real.one_le_rpow hZ1 (by norm_num)
    have hN23_le : (N : ℝ) ^ ((2 : ℝ) / 3) ≤ Z ^ ((2 : ℝ) / 3) := Real.rpow_le_rpow hNpos.le hN_le (by norm_num)
    have h1_le_sq : 1 + Real.log (N : ℝ) ≤ (1 + Real.log Z) ^ 2 := by nlinarith only [hLN_nn, hLN_le, hLZ_nn]
    have h1' : C_t3 * (N : ℝ) ^ ((2 : ℝ) / 3) * (1 + Real.log (N : ℝ)) ≤
        C_t3 * Z ^ ((2 : ℝ) / 3) * (1 + Real.log Z) ^ 2 := by gcongr
    have h2' : 100 * (1 + Real.log Z) ^ 2 ≤ 2500 * Z ^ ((2 : ℝ) / 3) * (1 + Real.log Z) ^ 2 := by
      nlinarith only [hZ23_ge1, sq_nonneg (1 + Real.log Z)]
    unfold scsTau3A2 scsTau3A1 scsTau3A0 at htri hpoly_diff ⊢
    linarith only [htri, h1, h1', hpoly_diff, h2']

/-- Local shift factor for `τ₃(p^(e + r))`:
`C(e+2, 2) * τ₃(p^r) - e(e+2) * τ₃(p^(r-1)) + C(e+1, 2) * τ₃(p^(r-2))`. -/
def scsShiftLocal (e : ℕ) : ℕ → ℝ
  | 0 => (((e + 2) * (e + 1) : ℕ) : ℝ) / 2
  | 1 => -(((e * (e + 2) : ℕ) : ℝ))
  | 2 => (((e + 1) * e : ℕ) : ℝ) / 2
  | _ => 0

/-- Exact value of `scsTau3 (p ^ k)` for prime `p`: `((k + 2) * (k + 1)) / 2`. -/
theorem scsTau3_prime_pow {p : ℕ} (hp : p.Prime) (k : ℕ) :
    scsTau3 (p ^ k) = (((k + 2) * (k + 1) : ℕ) : ℝ) / 2 := by
  unfold scsTau3
  rw [Nat.divisors_prime_pow hp, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk]
  have hterm : ∀ i ∈ Finset.range (k + 1), (((p ^ k / p ^ i).divisors.card : ℕ) : ℝ) = ((k - i + 1 : ℕ) : ℝ) := fun i hi => by
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hdiv : p ^ k / p ^ i = p ^ (k - i) := by
      rw [← Nat.pow_sub_mul_pow p hik, Nat.mul_div_cancel _ (pow_pos hp.pos i)]
    rw [hdiv, Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range]
  rw [Finset.sum_congr rfl hterm]
  have hrev : (∑ i ∈ Finset.range (k + 1), ((k - i + 1 : ℕ) : ℝ)) = ∑ j ∈ Finset.range (k + 1), ((j + 1 : ℕ) : ℝ) := by
    refine Finset.sum_bij (fun i _ => k - i) (fun i hi => Finset.mem_range.mpr (by have := Finset.mem_range.mp hi; omega))
      (fun i₁ hi₁ i₂ hi₂ h => by have := Finset.mem_range.mp hi₁; have := Finset.mem_range.mp hi₂; omega)
      (fun j hj => ⟨k - j, Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega), by have := Finset.mem_range.mp hj; omega⟩)
      (fun _ _ => rfl)
  rw [hrev]
  have hind : ∀ m : ℕ, (∑ j ∈ Finset.range (m + 1), ((j + 1 : ℕ) : ℝ)) = (((m + 2) * (m + 1) : ℕ) : ℝ) / 2 := fun m => by
    induction m with
    | zero => norm_num
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]; push_cast; ring
  exact hind k

/-- Exact prime-power shift identity:
`τ₃(p^(e + r)) = ∑_{j ∈ {0, 1, 2}} (if j ≤ r then scsShiftLocal e j * τ₃(p^(r - j)) else 0)`. -/
theorem scsTau3_prime_pow_shift {p : ℕ} (hp : p.Prime) (e r : ℕ) :
    scsTau3 (p ^ (e + r)) =
      ∑ j ∈ Finset.range 3, if p ^ j ∣ p ^ r then scsShiftLocal e j * scsTau3 (p ^ r / p ^ j) else 0 := by
  have hdvd_iff : ∀ j : ℕ, p ^ j ∣ p ^ r ↔ j ≤ r := fun j =>
    (Nat.pow_dvd_pow_iff_le_right hp.one_lt)
  have hdiv : ∀ j : ℕ, j ≤ r → p ^ r / p ^ j = p ^ (r - j) := fun j hj => by
    rw [← Nat.pow_sub_mul_pow p hj, Nat.mul_div_cancel _ (pow_pos hp.pos j)]
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [hdvd_iff, Nat.zero_le, ↓reduceIte, hdiv 0 (Nat.zero_le r), Nat.sub_zero]
  rw [scsTau3_prime_pow hp (e + r), scsTau3_prime_pow hp r]
  rcases r with _ | _ | r'
  · simp only [scsShiftLocal, show ¬ (1 ≤ 0) by omega, show ¬ (2 ≤ 0) by omega, ↓reduceIte, add_zero]
    push_cast; ring
  · simp only [scsShiftLocal, show (1 : ℕ) ≤ 1 by omega, show ¬ (2 ≤ 1) by omega, ↓reduceIte, add_zero,
      hdiv 1 (by omega), Nat.sub_self, scsTau3_prime_pow hp 0]
    push_cast; ring
  · simp only [scsShiftLocal, show (1 : ℕ) ≤ r' + 2 by omega, show (2 : ℕ) ≤ r' + 2 by omega, ↓reduceIte,
      hdiv 1 (by omega), hdiv 2 (by omega), show r' + 2 - 1 = r' + 1 by omega, show r' + 2 - 2 = r' by omega,
      scsTau3_prime_pow hp (r' + 1), scsTau3_prime_pow hp r']
    push_cast; ring

/-- Multiplicativity of `scsTau3` on coprime `a, b`. -/
theorem scsTau3_mul_of_coprime {a b : ℕ} (hcop : a.Coprime b) :
    scsTau3 (a * b) = scsTau3 a * scsTau3 b := by
  unfold scsTau3
  have hbij : (a * b).divisors = (a.divisors ×ˢ b.divisors).image (fun p : ℕ × ℕ => p.1 * p.2) := by
    ext d; simp only [Nat.mem_divisors, Finset.mem_image, Finset.mem_product, Prod.exists]
    constructor
    · rintro ⟨hd, hab⟩
      have ha0 : a ≠ 0 := left_ne_zero_of_mul hab
      have hb0 : b ≠ 0 := right_ne_zero_of_mul hab
      refine ⟨Nat.gcd d a, Nat.gcd d b, ⟨⟨Nat.gcd_dvd_right d a, ha0⟩, ⟨Nat.gcd_dvd_right d b, hb0⟩⟩, ?_⟩
      have hd1 : d.gcd a * d.gcd b ∣ d :=
        ((hcop.coprime_dvd_left (Nat.gcd_dvd_right d a)).coprime_dvd_right (Nat.gcd_dvd_right d b)).mul_dvd_of_dvd_of_dvd
          (Nat.gcd_dvd_left d a) (Nat.gcd_dvd_left d b)
      have hd2 : d ∣ d.gcd a * d.gcd b := by
        have hga_pos : 0 < d.gcd a := Nat.gcd_pos_of_pos_right d (Nat.pos_of_ne_zero ha0)
        have hcop_q : (d / d.gcd a).Coprime (a / d.gcd a) := Nat.coprime_div_gcd_div_gcd hga_pos
        have hd_mul : d / d.gcd a ∣ a / d.gcd a * b := by
          obtain ⟨k, hk⟩ := hd
          refine ⟨k, ?_⟩
          have h1 := Nat.mul_div_cancel' (Nat.gcd_dvd_left d a)
          have h2 := Nat.mul_div_cancel' (Nat.gcd_dvd_right d a)
          apply Nat.eq_of_mul_eq_mul_left hga_pos
          calc d.gcd a * (a / d.gcd a * b) = (d.gcd a * (a / d.gcd a)) * b := by ring
            _ = a * b := by rw [h2]
            _ = d * k := hk
            _ = d.gcd a * (d / d.gcd a) * k := by rw [h1]
            _ = d.gcd a * (d / d.gcd a * k) := by ring
        have hdb : d / d.gcd a ∣ d.gcd b :=
          Nat.dvd_gcd (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left d a)) (hcop_q.dvd_of_dvd_mul_left hd_mul)
        calc d = d.gcd a * (d / d.gcd a) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left d a)).symm
          _ ∣ d.gcd a * d.gcd b := mul_dvd_mul_left _ hdb
      exact Nat.dvd_antisymm hd1 hd2
    · rintro ⟨d₁, d₂, ⟨⟨h1, ha0⟩, ⟨h2, hb0⟩⟩, rfl⟩
      exact ⟨mul_dvd_mul h1 h2, mul_ne_zero ha0 hb0⟩
  have hinj : Set.InjOn (fun p : ℕ × ℕ => p.1 * p.2) ((a.divisors ×ˢ b.divisors : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
    intro p₁ hp₁ p₂ hp₂ heq
    dsimp only at heq
    obtain ⟨h1a, h1b⟩ := Finset.mem_product.mp hp₁
    obtain ⟨h2a, h2b⟩ := Finset.mem_product.mp hp₂
    have hcop12 : p₁.1.Coprime p₂.2 := hcop.coprime_dvd_left (Nat.dvd_of_mem_divisors h1a) |>.coprime_dvd_right (Nat.dvd_of_mem_divisors h2b)
    have hcop21 : p₂.1.Coprime p₁.2 := hcop.coprime_dvd_left (Nat.dvd_of_mem_divisors h2a) |>.coprime_dvd_right (Nat.dvd_of_mem_divisors h1b)
    have hd1 : p₁.1 ∣ p₂.1 := hcop12.dvd_of_dvd_mul_right ⟨p₁.2, by rw [← heq]⟩
    have hd2 : p₂.1 ∣ p₁.1 := hcop21.dvd_of_dvd_mul_right ⟨p₂.2, heq⟩
    have hfst : p₁.1 = p₂.1 := Nat.dvd_antisymm hd1 hd2
    have hp1_pos : 0 < p₁.1 := Nat.pos_of_mem_divisors h1a
    exact Prod.ext hfst (Nat.eq_of_mul_eq_mul_left hp1_pos (hfst ▸ heq))
  rw [hbij, Finset.sum_image (fun x hx y hy h => hinj hx hy h), Finset.sum_product, Finset.sum_mul]
  refine Finset.sum_congr rfl fun d₁ hd₁ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun d₂ hd₂ => ?_
  have hd1_dvd : d₁ ∣ a := Nat.dvd_of_mem_divisors hd₁
  have hd2_dvd : d₂ ∣ b := Nat.dvd_of_mem_divisors hd₂
  have hdiv_eq : a * b / (d₁ * d₂) = (a / d₁) * (b / d₂) := by
    have hd1p : 0 < d₁ := Nat.pos_of_mem_divisors hd₁
    have hd2p : 0 < d₂ := Nat.pos_of_mem_divisors hd₂
    refine (Nat.div_eq_iff_eq_mul_left (Nat.mul_pos hd1p hd2p) (mul_dvd_mul hd1_dvd hd2_dvd)).mpr ?_
    calc a * b = (d₁ * (a / d₁)) * (d₂ * (b / d₂)) := by rw [Nat.mul_div_cancel' hd1_dvd, Nat.mul_div_cancel' hd2_dvd]
      _ = (a / d₁) * (b / d₂) * (d₁ * d₂) := by ring
  have hcop_q : (a / d₁).Coprime (b / d₂) :=
    (hcop.coprime_dvd_left (Nat.div_dvd_of_dvd hd1_dvd)).coprime_dvd_right (Nat.div_dvd_of_dvd hd2_dvd)
  rw [hdiv_eq, hcop_q.card_divisors_mul]; push_cast; rfl

/-- Radical squared of `k`: `∏ p ∈ k.primeFactors, p ^ 2`. -/
def scsRadSq (k : ℕ) : ℕ := ∏ p ∈ k.primeFactors, p ^ 2

/-- Global shift coefficient `scsShiftCoeff k j`: product over `p ∣ k` of `scsShiftLocal (v_p(k)) (v_p(j))`. -/
def scsShiftCoeff (k j : ℕ) : ℝ :=
  if j ∣ scsRadSq k then ∏ p ∈ k.primeFactors, scsShiftLocal (k.factorization p) (j.factorization p) else 0

/-- Exact finite shift convolution for `τ₃(k * m)` for ALL `k ≥ 1`, `m ≥ 1`:
`τ₃(k * m) = ∑ j ∈ (scsRadSq k).divisors, if j ∣ m then scsShiftCoeff k j * τ₃(m / j) else 0`! -/
theorem scsTau3_mul_eq_conv {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) :
    scsTau3 (k * m) =
      ∑ j ∈ (scsRadSq k).divisors, if j ∣ m then scsShiftCoeff k j * scsTau3 (m / j) else 0 := by
  -- Proof by strong induction on `k.primeFactors.card` (peeling one prime power `p^e ‖ k`)!
  suffices h : ∀ (n : ℕ) (k : ℕ), k.primeFactors.card = n → 1 ≤ k → ∀ m : ℕ, 1 ≤ m →
      scsTau3 (k * m) =
        ∑ j ∈ (scsRadSq k).divisors, if j ∣ m then scsShiftCoeff k j * scsTau3 (m / j) else 0 from
    h k.primeFactors.card k rfl hk m hm
  intro n
  induction n with
  | zero =>
    intro k hcard hk1 m hm1
    have hk_eq1 : k = 1 := by
      by_contra hne
      obtain ⟨p, hp, hpk⟩ := Nat.exists_prime_and_dvd hne
      have hmem : p ∈ k.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpk, by omega⟩
      have := Finset.card_pos.mpr ⟨p, hmem⟩; omega
    subst hk_eq1
    simp only [one_mul, scsRadSq, Nat.primeFactors_one, Finset.prod_empty, Nat.divisors_one,
      Finset.sum_singleton, one_dvd, ↓reduceIte, scsShiftCoeff, Nat.div_one, one_mul]
  | succ n ih =>
    intro k hcard hk1 m hm1
    have hne_pf : k.primeFactors.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨p, hp_mem⟩ := hne_pf
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    set e : ℕ := k.factorization p
    have he1 : 1 ≤ e := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization k ▸ hp_mem))
    set k' : ℕ := ordCompl[p] k
    have hk_eq : p ^ e * k' = k := Nat.ordProj_mul_ordCompl_eq_self k p
    have hk'1 : 1 ≤ k' := Nat.pos_of_ne_zero (Nat.ordCompl_pos p (by omega)).ne'
    have hp_not_k' : ¬ p ∣ k' := Nat.not_dvd_ordCompl hp (by omega)
    have hcop_pk' : (p ^ e).Coprime k' := (hp.coprime_iff_not_dvd.mpr hp_not_k').pow_left e
    have hpf_split : k.primeFactors = insert p k'.primeFactors := by
      rw [← hk_eq, Nat.primeFactors_mul (pow_pos hp.pos e).ne' (by omega),
        Nat.primeFactors_pow p (by omega : e ≠ 0), hp.primeFactors]
      ext q; simp
    have hp_notin_k' : p ∉ k'.primeFactors := fun h => hp_not_k' (Nat.dvd_of_mem_primeFactors h)
    have hcard_k' : k'.primeFactors.card = n := by
      rw [hpf_split, Finset.card_insert_of_notMem hp_notin_k'] at hcard; omega
    -- Factor `m = p^r * m'`!
    set r : ℕ := m.factorization p
    set m' : ℕ := ordCompl[p] m
    have hm_eq : p ^ r * m' = m := Nat.ordProj_mul_ordCompl_eq_self m p
    have hm'1 : 1 ≤ m' := Nat.pos_of_ne_zero (Nat.ordCompl_pos p (by omega)).ne'
    have hp_not_m' : ¬ p ∣ m' := Nat.not_dvd_ordCompl hp (by omega)
    have hcop_pm' : ∀ t : ℕ, (p ^ t).Coprime m' := fun t => (hp.coprime_iff_not_dvd.mpr hp_not_m').pow_left t
    -- Split `scsRadSq k = p^2 * scsRadSq k'` and `scsTau3 (k * m) = scsTau3 (p^(e+r)) * scsTau3 (k' * m')`!
    have hrad_eq : scsRadSq k = p ^ 2 * scsRadSq k' := by
      unfold scsRadSq; rw [hpf_split, Finset.prod_insert hp_notin_k']
    have hcop_rad : (p ^ 2).Coprime (scsRadSq k') := by
      refine (hp.coprime_iff_not_dvd.mpr ?_).pow_left 2
      unfold scsRadSq
      have hnot : ∀ (S : Finset ℕ), (∀ q ∈ S, q.Prime ∧ q ≠ p) → ¬ p ∣ ∏ q ∈ S, q ^ 2 := by
        intro S
        induction S using Finset.cons_induction with
        | empty => intro _; simp [hp.not_dvd_one]
        | cons q S hqS ihS =>
          intro hAll hdvd
          rw [Finset.prod_cons] at hdvd
          have ⟨hq, hqne⟩ := hAll q (Finset.mem_cons_self q S)
          rcases hp.dvd_mul.mp hdvd with h1 | h2
          · exact hqne ((Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow h1)).symm
          · exact ihS (fun r hr => hAll r (Finset.mem_cons_of_mem hr)) h2
      exact hnot k'.primeFactors (fun q hq => ⟨Nat.prime_of_mem_primeFactors hq, fun h => hp_notin_k' (h ▸ hq)⟩)
    have hcop_km : (p ^ (e + r)).Coprime (k' * m') :=
      ((hp.coprime_iff_not_dvd.mpr hp_not_k').pow_left (e + r)).mul_right (hcop_pm' (e + r))
    have hLHS : scsTau3 (k * m) = scsTau3 (p ^ (e + r)) * scsTau3 (k' * m') := by
      have hmul : k * m = p ^ (e + r) * (k' * m') := by
        rw [← hk_eq, ← hm_eq, pow_add]; ring
      rw [hmul, scsTau3_mul_of_coprime hcop_km]
    rw [hLHS, scsTau3_prime_pow_shift hp e r, ih k' hcard_k' hk'1 m' hm'1]
    rw [Finset.sum_mul]
    -- Rewrite RHS by splitting `j ∈ (p^2 * scsRadSq k').divisors` into `(p^a, j')` with `a ∈ range 3, j' ∈ (scsRadSq k').divisors`!
    have hdiv_bij : (scsRadSq k).divisors =
        (Finset.range 3 ×ˢ (scsRadSq k').divisors).image (fun x : ℕ × ℕ => p ^ x.1 * x.2) := by
      rw [hrad_eq]
      ext j; simp only [Nat.mem_divisors, Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists]
      have hrad_pos : 0 < scsRadSq k' := Finset.prod_pos fun q hq => pow_pos (Nat.prime_of_mem_primeFactors hq).pos 2
      constructor
      · rintro ⟨hd, _⟩
        have h1 : Nat.gcd j (p ^ 2) ∣ p ^ 2 := Nat.gcd_dvd_right j (p ^ 2)
        have h2 : Nat.gcd j (scsRadSq k') ∣ scsRadSq k' := Nat.gcd_dvd_right j (scsRadSq k')
        obtain ⟨a, ha2, ha_eq⟩ := (Nat.dvd_prime_pow hp).mp h1
        refine ⟨a, Nat.gcd j (scsRadSq k'), ⟨by omega, ⟨h2, hrad_pos.ne'⟩⟩, ?_⟩
        rw [← ha_eq]
        have hd1 : j.gcd (p ^ 2) * j.gcd (scsRadSq k') ∣ j :=
          ((hcop_rad.coprime_dvd_left h1).coprime_dvd_right h2).mul_dvd_of_dvd_of_dvd
            (Nat.gcd_dvd_left j (p ^ 2)) (Nat.gcd_dvd_left j (scsRadSq k'))
        have hd2 : j ∣ j.gcd (p ^ 2) * j.gcd (scsRadSq k') := by
          have hg_pos : 0 < j.gcd (p ^ 2) := Nat.gcd_pos_of_pos_right j (pow_pos hp.pos 2)
          have hcop_q : (j / j.gcd (p ^ 2)).Coprime (p ^ 2 / j.gcd (p ^ 2)) := Nat.coprime_div_gcd_div_gcd hg_pos
          have hj_mul : j / j.gcd (p ^ 2) ∣ p ^ 2 / j.gcd (p ^ 2) * scsRadSq k' := by
            obtain ⟨t, ht⟩ := hd
            refine ⟨t, ?_⟩
            apply Nat.eq_of_mul_eq_mul_left hg_pos
            calc j.gcd (p ^ 2) * (p ^ 2 / j.gcd (p ^ 2) * scsRadSq k')
                = (j.gcd (p ^ 2) * (p ^ 2 / j.gcd (p ^ 2))) * scsRadSq k' := by ring
              _ = p ^ 2 * scsRadSq k' := by rw [Nat.mul_div_cancel' h1]
              _ = j * t := ht
              _ = j.gcd (p ^ 2) * (j / j.gcd (p ^ 2)) * t := by rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left j (p ^ 2))]
              _ = j.gcd (p ^ 2) * (j / j.gcd (p ^ 2) * t) := by ring
          have hjb : j / j.gcd (p ^ 2) ∣ j.gcd (scsRadSq k') :=
            Nat.dvd_gcd (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left j (p ^ 2))) (hcop_q.dvd_of_dvd_mul_left hj_mul)
          calc j = j.gcd (p ^ 2) * (j / j.gcd (p ^ 2)) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left j (p ^ 2))).symm
            _ ∣ j.gcd (p ^ 2) * j.gcd (scsRadSq k') := mul_dvd_mul_left _ hjb
        exact Nat.dvd_antisymm hd1 hd2
      · rintro ⟨a, j', ⟨ha3, ⟨hj', _⟩⟩, rfl⟩
        exact ⟨mul_dvd_mul (Nat.pow_dvd_pow p (by omega)) hj', mul_ne_zero (pow_pos hp.pos 2).ne' hrad_pos.ne'⟩
    have hdiv_inj : Set.InjOn (fun x : ℕ × ℕ => p ^ x.1 * x.2)
        ((Finset.range 3 ×ˢ (scsRadSq k').divisors : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
      intro x₁ hx₁ x₂ hx₂ heq
      dsimp only at heq
      obtain ⟨ha1, hj1⟩ := Finset.mem_product.mp hx₁
      obtain ⟨ha2, hj2⟩ := Finset.mem_product.mp hx₂
      have hcop1 : (p ^ x₁.1).Coprime x₂.2 :=
        (hcop_rad.coprime_dvd_left (Nat.pow_dvd_pow p (by have := Finset.mem_range.mp ha1; omega))).coprime_dvd_right (Nat.dvd_of_mem_divisors hj2)
      have hcop2 : (p ^ x₂.1).Coprime x₁.2 :=
        (hcop_rad.coprime_dvd_left (Nat.pow_dvd_pow p (by have := Finset.mem_range.mp ha2; omega))).coprime_dvd_right (Nat.dvd_of_mem_divisors hj1)
      have hd1 : p ^ x₁.1 ∣ p ^ x₂.1 := hcop1.dvd_of_dvd_mul_right ⟨x₁.2, by rw [← heq]⟩
      have hd2 : p ^ x₂.1 ∣ p ^ x₁.1 := hcop2.dvd_of_dvd_mul_right ⟨x₂.2, heq⟩
      have hpow_eq : p ^ x₁.1 = p ^ x₂.1 := Nat.dvd_antisymm hd1 hd2
      have hfst : x₁.1 = x₂.1 := Nat.pow_right_injective hp.two_le hpow_eq
      exact Prod.ext hfst (Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos x₁.1) (hpow_eq ▸ heq))
    rw [hdiv_bij, Finset.sum_image (fun x hx y hy h => hdiv_inj hx hy h), Finset.sum_product]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j' hj' => ?_
    have hj'_dvd : j' ∣ scsRadSq k' := Nat.dvd_of_mem_divisors hj'
    have hj'_pos : 0 < j' := Nat.pos_of_mem_divisors hj'
    have hcop_pj' : ∀ t : ℕ, (p ^ t).Coprime j' := fun t =>
      (hp.coprime_iff_not_dvd.mpr fun hd => by
        have hd1 : p ∣ 1 := by
          rw [← hcop_rad.gcd_eq_one]
          exact Nat.dvd_gcd (dvd_pow_self p (by decide : 2 ≠ 0)) (hd.trans hj'_dvd)
        exact hp.not_dvd_one hd1).pow_left t
    -- Check `p^a * j' ∣ m ↔ p^a ∣ p^r ∧ j' ∣ m'`!
    have hdvd_split : p ^ a * j' ∣ m ↔ p ^ a ∣ p ^ r ∧ j' ∣ m' := by
      rw [← hm_eq]
      constructor
      · intro h
        exact ⟨(hcop_pm' a).dvd_of_dvd_mul_right (dvd_of_mul_right_dvd h),
          (hcop_pj' r).symm.dvd_of_dvd_mul_left (dvd_of_mul_left_dvd h)⟩
      · rintro ⟨h1, h2⟩; exact mul_dvd_mul h1 h2
    -- Check `scsShiftCoeff k (p^a * j') = scsShiftLocal e a * scsShiftCoeff k' j'`!
    have hcoeff : scsShiftCoeff k (p ^ a * j') = scsShiftLocal e a * scsShiftCoeff k' j' := by
      have hdvd_k : p ^ a * j' ∣ scsRadSq k := by
        rw [hrad_eq]; exact mul_dvd_mul (Nat.pow_dvd_pow p (by have := Finset.mem_range.mp ha; omega)) hj'_dvd
      unfold scsShiftCoeff
      rw [ite_eq_left hdvd_k, ite_eq_left hj'_dvd, hpf_split, Finset.prod_insert hp_notin_k']
      have hvp_j : (p ^ a * j').factorization p = a := by
        rw [Nat.factorization_mul (pow_pos hp.pos a).ne' hj'_pos.ne', Finsupp.coe_add, Pi.add_apply,
          hp.factorization_pow, Finsupp.single_eq_same]
        have h0 : j'.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd fun hd => by
          have hd1 : p ∣ 1 := by
            rw [← hcop_rad.gcd_eq_one]
            exact Nat.dvd_gcd (dvd_pow_self p (by decide : 2 ≠ 0)) (hd.trans hj'_dvd)
          exact hp.not_dvd_one hd1
        rw [h0, add_zero]
      rw [hvp_j]
      congr 1
      refine Finset.prod_congr rfl fun q hq => ?_
      have hqp : q ≠ p := fun h => hp_notin_k' (h ▸ hq)
      have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors hq
      have hvk : k.factorization q = k'.factorization q := by
        rw [← hk_eq, Nat.factorization_mul (pow_pos hp.pos e).ne' (by omega), Finsupp.coe_add, Pi.add_apply,
          hp.factorization_pow, Finsupp.single_eq_of_ne hqp, zero_add]
      have hvj : (p ^ a * j').factorization q = j'.factorization q := by
        rw [Nat.factorization_mul (pow_pos hp.pos a).ne' hj'_pos.ne', Finsupp.coe_add, Pi.add_apply,
          hp.factorization_pow, Finsupp.single_eq_of_ne hqp, zero_add]
      rw [hvk, hvj]
    by_cases hpa : p ^ a ∣ p ^ r
    · by_cases hj'm : j' ∣ m'
      · rw [ite_eq_left hpa, ite_eq_left hj'm, ite_eq_left (hdvd_split.mpr ⟨hpa, hj'm⟩), hcoeff]
        have hdiv_m : m / (p ^ a * j') = (p ^ r / p ^ a) * (m' / j') := by
          refine (Nat.div_eq_iff_eq_mul_left (Nat.mul_pos (pow_pos hp.pos a) hj'_pos) (hdvd_split.mpr ⟨hpa, hj'm⟩)).mpr ?_
          symm
          calc (p ^ r / p ^ a) * (m' / j') * (p ^ a * j') = (p ^ a * (p ^ r / p ^ a)) * (j' * (m' / j')) := by ring
            _ = p ^ r * m' := by rw [Nat.mul_div_cancel' hpa, Nat.mul_div_cancel' hj'm]
            _ = m := hm_eq
        have hcop_q : (p ^ r / p ^ a).Coprime (m' / j') :=
          ((hcop_pm' r).coprime_dvd_left (Nat.div_dvd_of_dvd hpa)).coprime_dvd_right (Nat.div_dvd_of_dvd hj'm)
        rw [hdiv_m, scsTau3_mul_of_coprime hcop_q]; ring
      · rw [ite_eq_left hpa, ite_eq_right hj'm, ite_eq_right (fun h => hj'm (hdvd_split.mp h).2), mul_zero]
    · rw [ite_eq_right hpa, ite_eq_right (fun h => hpa (hdvd_split.mp h).1), zero_mul]

end Bfi47Scs
