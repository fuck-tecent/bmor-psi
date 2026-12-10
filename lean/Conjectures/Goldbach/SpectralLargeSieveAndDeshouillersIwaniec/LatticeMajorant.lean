import Mathlib

/-!
# Lattice majorants for Poincare series of SL2(Z)

The cosets of `Gamma_inf` in `SL2(Z)` correspond to coprime bottom rows `±(c, d)`, and
`Im(gamma z) = y / ((c x + d)^2 + c^2 y^2)`, written here `imT x y c d`.

* `lemma_1_1` (Lemma 1.1 of `soft_route/gap_and_operator.md`):
  for `c ≠ 0`, `imT x y c d ≤ 1 / (c^2 y)`, and `≤ 2 / sqrt 3` on the fundamental domain.
* `sum_d_imT_rpow` : for `c ≥ 1`, `y ≥ sqrt 3 / 2` and `0 < κ ≤ 1`,
  the sum over all `d : ℤ` of `imT^(1+κ)` is at most `12 / (c * c^κ)`.
* `majorant_all` : the sum over `c ≥ 1` and all `d : ℤ` of `imT^(1+κ)` is at most `24 / κ`.
* `majorant_coprime` (S2 majorant of `soft_route/bilinear_norms.md`, step 6):
  `1 + sum_(c ≥ 1) sum_(d, gcd(c,d) = 1) min(1, imT)^(1+κ) ≤ 25 / κ`
  for every `x` and every `y ≥ sqrt 3 / 2` (in particular on the fundamental domain).
* `poincare_majorant` (Lemma 2.4 (b)): for `σ > 1` the coset sum of
  `Im(gamma z)^σ exp(-2 pi m Im(gamma z))` converges, with an explicit uniform bound.

Method: shift `d` by `round(c x)` so that `(c x + d)^2 ≥ k^2 / 4`; sum `1 / (k^2 + B^2)` by
the telescoping inequality `1 / ((k+1)^2 + B^2) ≤ 2 (1 / (k + B) - 1 / (k + 1 + B))`;
sum over `c` by the Bernoulli telescoping `κ / ((c+1) (c+1)^κ) ≤ c^(-κ) - (c+1)^(-κ)`.
-/

open Real

namespace DISoft

noncomputable section

/-- `Im(gamma z)` for a bottom row `(c, d)` and `z = x + i y`. -/
def imT (x y : ℝ) (c d : ℤ) : ℝ := y / (((c : ℝ) * x + d) ^ 2 + (c : ℝ) ^ 2 * y ^ 2)

lemma imT_nonneg {x y : ℝ} (hy : 0 < y) (c d : ℤ) : 0 ≤ imT x y c d := by
  unfold imT
  positivity

lemma imT_pos {x y : ℝ} (hy : 0 < y) {c : ℤ} (hc : c ≠ 0) (d : ℤ) : 0 < imT x y c d := by
  unfold imT
  have : (0 : ℝ) < (c : ℝ) ^ 2 := by
    have : (c : ℝ) ≠ 0 := by exact_mod_cast hc
    positivity
  positivity

/-- Lemma 1.1, first inequality: `Im(gamma z) ≤ 1 / (c^2 y)` for `c ≠ 0`. -/
lemma imT_le {x y : ℝ} (hy : 0 < y) {c : ℤ} (hc : c ≠ 0) (d : ℤ) :
    imT x y c d ≤ 1 / ((c : ℝ) ^ 2 * y) := by
  unfold imT
  have hc2 : (0 : ℝ) < (c : ℝ) ^ 2 := by
    have : (c : ℝ) ≠ 0 := by exact_mod_cast hc
    positivity
  have h1 : y / ((c : ℝ) ^ 2 * y ^ 2) = 1 / ((c : ℝ) ^ 2 * y) := by
    field_simp
  rw [← h1]
  apply div_le_div_of_nonneg_left hy.le (by positivity)
  nlinarith [sq_nonneg ((c : ℝ) * x + d)]

lemma one_le_intCast_sq {c : ℤ} (hc : c ≠ 0) : (1 : ℝ) ≤ (c : ℝ) ^ 2 := by
  have : (1 : ℤ) ≤ c ^ 2 := by
    have := sq_pos_of_ne_zero hc
    omega
  exact_mod_cast this

/-- Lemma 1.1: on the fundamental domain, `Im(gamma z) ≤ 1 / (c^2 y) ≤ 2 / sqrt 3` for `c ≠ 0`. -/
theorem lemma_1_1 {x y : ℝ} (hy : 0 < y) (hx : |x| ≤ 1 / 2) (hz : 1 ≤ x ^ 2 + y ^ 2)
    {c : ℤ} (hc : c ≠ 0) (d : ℤ) :
    imT x y c d ≤ 1 / ((c : ℝ) ^ 2 * y) ∧ 1 / ((c : ℝ) ^ 2 * y) ≤ 2 / Real.sqrt 3 := by
  refine ⟨imT_le hy hc d, ?_⟩
  have hx2 : x ^ 2 ≤ 1 / 4 := by
    have := abs_nonneg x
    nlinarith [sq_abs x]
  have hs3 : Real.sqrt 3 / 2 ≤ y := by
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    nlinarith [Real.sqrt_nonneg 3]
  have hs0 : 0 < Real.sqrt 3 := by positivity
  have hc1 := one_le_intCast_sq hc
  rw [div_le_div_iff₀ (by positivity) hs0]
  nlinarith

/-! ## Sums over `d` -/

/-- Telescoping sum: the sum over `k ≥ 0` of `1 / ((k+1)^2 + B^2)` is at most `2 / B`. -/
lemma sum_nat_inv_sq_add (B : ℝ) (hB : 0 < B) :
    Summable (fun n : ℕ => 1 / (((n : ℝ) + 1) ^ 2 + B ^ 2)) ∧
      ∑' n : ℕ, 1 / (((n : ℝ) + 1) ^ 2 + B ^ 2) ≤ 2 / B := by
  have hterm : ∀ n : ℕ, 1 / (((n : ℝ) + 1) ^ 2 + B ^ 2)
      ≤ 2 * (1 / ((n : ℝ) + B)) - 2 * (1 / (((n + 1 : ℕ) : ℝ) + B)) := by
    intro n
    push_cast
    have hn : (0 : ℝ) ≤ n := n.cast_nonneg
    have e : 2 * (1 / ((n : ℝ) + B)) - 2 * (1 / ((n : ℝ) + 1 + B))
        = 2 / (((n : ℝ) + B) * ((n : ℝ) + 1 + B)) := by
      field_simp
      ring
    rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg ((n : ℝ) + 1 - B), mul_pos hB hB]
  have hpart : ∀ N : ℕ, ∑ i ∈ Finset.range N, 1 / (((i : ℝ) + 1) ^ 2 + B ^ 2) ≤ 2 / B := by
    intro N
    calc ∑ i ∈ Finset.range N, 1 / (((i : ℝ) + 1) ^ 2 + B ^ 2)
        ≤ ∑ i ∈ Finset.range N,
            (2 * (1 / ((i : ℝ) + B)) - 2 * (1 / (((i + 1 : ℕ) : ℝ) + B))) :=
          Finset.sum_le_sum (fun i _ => hterm i)
      _ = 2 * (1 / (((0 : ℕ) : ℝ) + B)) - 2 * (1 / ((N : ℝ) + B)) :=
          Finset.sum_range_sub' (fun i : ℕ => 2 * (1 / ((i : ℝ) + B))) N
      _ ≤ 2 / B := by
          have : 0 ≤ 2 * (1 / ((N : ℝ) + B)) := by positivity
          simp only [Nat.cast_zero, zero_add] at *
          linarith [show 2 * (1 / B) = 2 / B by ring]
  have hnn : ∀ n : ℕ, 0 ≤ 1 / (((n : ℝ) + 1) ^ 2 + B ^ 2) := fun n => by positivity
  exact ⟨summable_of_sum_range_le hnn hpart, Real.tsum_le_of_sum_range_le hnn hpart⟩

/-- The sum over `k ∈ ℤ` of `1 / (k^2 + B^2)` is at most `1 / B^2 + 4 / B`. -/
lemma sum_int_inv_sq_add (B : ℝ) (hB : 0 < B) :
    Summable (fun k : ℤ => 1 / ((k : ℝ) ^ 2 + B ^ 2)) ∧
      ∑' k : ℤ, 1 / ((k : ℝ) ^ 2 + B ^ 2) ≤ 1 / B ^ 2 + 4 / B := by
  obtain ⟨hs, hle⟩ := sum_nat_inv_sq_add B hB
  set f : ℤ → ℝ := fun k => 1 / ((k : ℝ) ^ 2 + B ^ 2) with hf
  have hneg : (fun n : ℕ => f (-(n + 1 : ℤ))) = fun n : ℕ => 1 / (((n : ℝ) + 1) ^ 2 + B ^ 2) := by
    funext n
    simp only [hf]
    push_cast
    ring
  have hsucc : (fun n : ℕ => f ((n + 1 : ℕ) : ℤ)) =
      fun n : ℕ => 1 / (((n : ℝ) + 1) ^ 2 + B ^ 2) := by
    funext n
    simp only [hf]
    push_cast
    ring
  have hpos_s : Summable (fun n : ℕ => f (n : ℤ)) := by
    have : Summable (fun n : ℕ => f ((n + 1 : ℕ) : ℤ)) := by rw [hsucc]; exact hs
    exact (summable_nat_add_iff 1).1 this
  have hneg_s : Summable (fun n : ℕ => f (-(n + 1 : ℤ))) := by
    rw [hneg]; exact hs
  have hsum : Summable f := Summable.of_nat_of_neg_add_one hpos_s hneg_s
  refine ⟨hsum, ?_⟩
  rw [tsum_of_nat_of_neg_add_one hpos_s hneg_s, hneg]
  have h0 : ∑' n : ℕ, f (n : ℤ) = f 0 + ∑' n : ℕ, 1 / (((n : ℝ) + 1) ^ 2 + B ^ 2) := by
    rw [hpos_s.tsum_eq_zero_add, hsucc, Nat.cast_zero]
  rw [h0]
  have hf0 : f 0 = 1 / B ^ 2 := by simp [hf]
  rw [hf0]
  have : 4 / B = 2 / B + 2 / B := by ring
  linarith

/-- Shifted lattice sum: the sum over `d ∈ ℤ` of `1 / ((d + θ)^2 + A^2)` is at most
`1 / A^2 + 8 / A`, for every real `θ`. -/
lemma sum_int_shift (θ A : ℝ) (hA : 0 < A) :
    Summable (fun d : ℤ => 1 / (((d : ℝ) + θ) ^ 2 + A ^ 2)) ∧
      ∑' d : ℤ, 1 / (((d : ℝ) + θ) ^ 2 + A ^ 2) ≤ 1 / A ^ 2 + 8 / A := by
  set r : ℤ := round θ with hr
  have hδ : |θ - r| ≤ 1 / 2 := abs_sub_round θ
  obtain ⟨hs, hle⟩ := sum_int_inv_sq_add (2 * A) (by positivity)
  -- the shifted majorant
  set g : ℤ → ℝ := fun d => 4 * (1 / (((d + r : ℤ) : ℝ) ^ 2 + (2 * A) ^ 2)) with hg
  have hgs : Summable g := by
    have := (Equiv.addRight r).summable_iff.2 hs
    exact this.mul_left 4
  have hgt : ∑' d, g d = 4 * ∑' k : ℤ, 1 / ((k : ℝ) ^ 2 + (2 * A) ^ 2) := by
    rw [hg, tsum_mul_left]
    congr 1
    exact (Equiv.addRight r).tsum_eq (fun k : ℤ => 1 / ((k : ℝ) ^ 2 + (2 * A) ^ 2))
  have hpt : ∀ d : ℤ, 1 / (((d : ℝ) + θ) ^ 2 + A ^ 2) ≤ g d := by
    intro d
    simp only [hg]
    set k : ℤ := d + r with hk
    have hkd : ((d : ℝ) + θ) = (k : ℝ) + (θ - r) := by
      rw [hk]; push_cast; ring
    have hsq : (k : ℝ) ^ 2 / 4 ≤ ((d : ℝ) + θ) ^ 2 := by
      rw [hkd]
      set δ := θ - (r : ℝ)
      have h1 := (abs_le.1 hδ).1
      have h2 := (abs_le.1 hδ).2
      rcases lt_trichotomy k 0 with hk0 | hk0 | hk0
      · have : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
        nlinarith
      · rw [hk0]; simp; positivity
      · have : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
        nlinarith
    rw [show 4 * (1 / ((k : ℝ) ^ 2 + (2 * A) ^ 2)) = 1 / ((k : ℝ) ^ 2 / 4 + A ^ 2) by
      field_simp; ring]
    apply one_div_le_one_div_of_le (by positivity)
    linarith
  have hnn : ∀ d : ℤ, 0 ≤ 1 / (((d : ℝ) + θ) ^ 2 + A ^ 2) := fun d => by positivity
  have hsum := Summable.of_nonneg_of_le hnn hpt hgs
  refine ⟨hsum, ?_⟩
  calc ∑' d : ℤ, 1 / (((d : ℝ) + θ) ^ 2 + A ^ 2) ≤ ∑' d, g d :=
        Summable.tsum_le_tsum hpt hsum hgs
    _ = 4 * ∑' k : ℤ, 1 / ((k : ℝ) ^ 2 + (2 * A) ^ 2) := hgt
    _ ≤ 4 * (1 / (2 * A) ^ 2 + 4 / (2 * A)) := by gcongr
    _ = 1 / A ^ 2 + 8 / A := by field_simp; ring

/-- For `c ≥ 1` the sum over all `d` of `Im(gamma z)` is at most `1 / (c^2 y) + 8 / c`. -/
lemma sum_d_imT {x y : ℝ} (hy : 0 < y) {c : ℤ} (hc : 0 < c) :
    Summable (fun d : ℤ => imT x y c d) ∧
      ∑' d : ℤ, imT x y c d ≤ 1 / ((c : ℝ) ^ 2 * y) + 8 / (c : ℝ) := by
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  obtain ⟨hs, hle⟩ := sum_int_shift ((c : ℝ) * x) ((c : ℝ) * y) (by positivity)
  have heq : (fun d : ℤ => imT x y c d) =
      fun d : ℤ => y * (1 / (((d : ℝ) + (c : ℝ) * x) ^ 2 + ((c : ℝ) * y) ^ 2)) := by
    funext d
    unfold imT
    rw [mul_one_div]
    congr 1
    ring
  rw [heq]
  refine ⟨hs.mul_left y, ?_⟩
  rw [tsum_mul_left]
  calc y * ∑' d : ℤ, 1 / (((d : ℝ) + (c : ℝ) * x) ^ 2 + ((c : ℝ) * y) ^ 2)
      ≤ y * (1 / ((c : ℝ) * y) ^ 2 + 8 / ((c : ℝ) * y)) := by gcongr
    _ = 1 / ((c : ℝ) ^ 2 * y) + 8 / (c : ℝ) := by field_simp

lemma sqrt3_half_ge {y : ℝ} (hy : Real.sqrt 3 / 2 ≤ y) : 4 / 5 ≤ y := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have : 8 / 5 ≤ Real.sqrt 3 := by nlinarith [Real.sqrt_nonneg 3]
  linarith

/-- For `c ≥ 1`, `y ≥ sqrt 3 / 2` and `0 < κ ≤ 1`, the sum over all `d` of
`Im(gamma z)^(1+κ)` is at most `12 / (c * c^κ)`. -/
theorem sum_d_imT_rpow {x y κ : ℝ} (hy : Real.sqrt 3 / 2 ≤ y) (hκ0 : 0 < κ) (hκ1 : κ ≤ 1)
    {c : ℤ} (hc : 0 < c) :
    Summable (fun d : ℤ => imT x y c d ^ (1 + κ)) ∧
      ∑' d : ℤ, imT x y c d ^ (1 + κ) ≤ 12 / ((c : ℝ) * (c : ℝ) ^ κ) := by
  have hy45 := sqrt3_half_ge hy
  have hy0 : 0 < y := by linarith
  have hc' : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have hc0 : (0 : ℝ) < c := by linarith
  have hcne : c ≠ 0 := hc.ne'
  obtain ⟨hs, hle⟩ := sum_d_imT (x := x) hy0 hc
  have hcκ : (0 : ℝ) < (c : ℝ) ^ κ := Real.rpow_pos_of_pos hc0 κ
  have hcκ1 : (1 : ℝ) ≤ (c : ℝ) ^ κ := Real.one_le_rpow hc' hκ0.le
  -- K bounds Im(gamma z)^κ
  set K : ℝ := (5 / 4) / ((c : ℝ) ^ κ) ^ 2 with hK
  have hTk : ∀ d : ℤ, imT x y c d ^ κ ≤ K := by
    intro d
    have hT := imT_pos (x := x) hy0 hcne d
    have h1 : imT x y c d ≤ (5 / 4) * ((c : ℝ) ^ 2)⁻¹ := by
      refine (imT_le hy0 hcne d).trans ?_
      rw [one_div, mul_inv]
      rw [mul_comm]
      gcongr
      rw [inv_le_comm₀ hy0 (by norm_num)]
      linarith
    calc imT x y c d ^ κ ≤ ((5 / 4) * ((c : ℝ) ^ 2)⁻¹) ^ κ :=
          Real.rpow_le_rpow hT.le h1 hκ0.le
      _ = (5 / 4) ^ κ * (((c : ℝ) ^ κ) ^ 2)⁻¹ := by
          rw [Real.mul_rpow (by norm_num) (by positivity), Real.inv_rpow (by positivity),
            Real.rpow_pow_comm hc0.le]
      _ ≤ (5 / 4) * (((c : ℝ) ^ κ) ^ 2)⁻¹ := by
          gcongr
          calc (5 / 4 : ℝ) ^ κ ≤ (5 / 4) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) hκ1
            _ = 5 / 4 := Real.rpow_one _
      _ = K := by rw [hK]; ring
  have hpt : ∀ d : ℤ, imT x y c d ^ (1 + κ) ≤ K * imT x y c d := by
    intro d
    have hT := imT_pos (x := x) hy0 hcne d
    rw [Real.rpow_add hT, Real.rpow_one, mul_comm]
    exact mul_le_mul_of_nonneg_right (hTk d) hT.le
  have hnn : ∀ d : ℤ, 0 ≤ imT x y c d ^ (1 + κ) := fun d =>
    Real.rpow_nonneg (imT_nonneg hy0 c d) _
  have hsK : Summable (fun d : ℤ => K * imT x y c d) := hs.mul_left K
  refine ⟨Summable.of_nonneg_of_le hnn hpt hsK, ?_⟩
  have hK0 : 0 ≤ K := by positivity
  calc ∑' d : ℤ, imT x y c d ^ (1 + κ) ≤ ∑' d : ℤ, K * imT x y c d :=
        Summable.tsum_le_tsum hpt (Summable.of_nonneg_of_le hnn hpt hsK) hsK
    _ = K * ∑' d : ℤ, imT x y c d := tsum_mul_left
    _ ≤ K * (1 / ((c : ℝ) ^ 2 * y) + 8 / (c : ℝ)) := by gcongr
    _ ≤ K * ((5 / 4) / (c : ℝ) + 8 / (c : ℝ)) := by
        have h1 : 1 / ((c : ℝ) ^ 2 * y) ≤ (5 / 4) / (c : ℝ) := by
          rw [div_le_div_iff₀ (by positivity) hc0]
          have : (c : ℝ) ≤ (c : ℝ) ^ 2 := by nlinarith
          nlinarith [mul_le_mul_of_nonneg_left hy45 (sq_nonneg (c : ℝ))]
        exact mul_le_mul_of_nonneg_left (by linarith) hK0
    _ ≤ 12 / ((c : ℝ) * (c : ℝ) ^ κ) := by
        have e : (5 / 4) / ((c : ℝ) ^ κ) ^ 2 * ((5 / 4) / (c : ℝ) + 8 / (c : ℝ))
            = (185 / 16) / ((c : ℝ) * ((c : ℝ) ^ κ) ^ 2) := by field_simp; ring
        rw [hK, e, div_le_div_iff₀ (by positivity) (by positivity)]
        have := mul_nonneg (mul_nonneg hc0.le hcκ.le) (sub_nonneg.2 hcκ1)
        nlinarith

/-! ## Sums over `c` -/

/-- Bernoulli telescoping: for `c ≥ 1` and `0 < κ ≤ 1`,
`1 / ((c+1) (c+1)^κ) ≤ (1/κ) (c^(-κ) - (c+1)^(-κ))`. -/
lemma bernoulli_tele {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ ≤ 1) {c : ℝ} (hc : 1 ≤ c) :
    1 / ((c + 1) * (c + 1) ^ κ) ≤ 1 / κ * (1 / c ^ κ - 1 / (c + 1) ^ κ) := by
  have hc0 : 0 < c := by linarith
  have hs : -1 ≤ -1 / (c + 1) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  have h := rpow_one_add_le_one_add_mul_self hs hκ0.le hκ1
  have h1 : 1 + -1 / (c + 1) = c / (c + 1) := by field_simp; ring
  rw [h1, Real.div_rpow hc0.le (by linarith)] at h
  set A := c ^ κ with hA
  set B := (c + 1) ^ κ with hB
  have hA0 : 0 < A := Real.rpow_pos_of_pos hc0 κ
  have hB0 : 0 < B := Real.rpow_pos_of_pos (by linarith) κ
  have hAB : A ≤ B := Real.rpow_le_rpow hc0.le (by linarith) hκ0.le
  -- from h : A / B ≤ 1 + κ * (-1 / (c + 1))
  have key : κ * B ≤ (c + 1) * (B - A) := by
    have h2 : A / B * ((c + 1) * B) ≤ (1 + κ * (-1 / (c + 1))) * ((c + 1) * B) :=
      mul_le_mul_of_nonneg_right h (by positivity)
    have e1 : A / B * ((c + 1) * B) = A * (c + 1) := by field_simp
    have e2 : (1 + κ * (-1 / (c + 1))) * ((c + 1) * B) = (c + 1) * B - κ * B := by
      field_simp; ring
    rw [e1, e2] at h2
    linarith
  have e3 : 1 / κ * (1 / A - 1 / B) = (B - A) / (κ * A * B) := by
    field_simp
  rw [e3, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left hAB hκ0.le]

/-- `sum_(c ≥ 1) 1 / (c * c^κ) ≤ 1 + 1 / κ` for `0 < κ ≤ 1`. -/
lemma sum_c_bound {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ ≤ 1) :
    Summable (fun n : ℕ => 1 / (((n : ℝ) + 1) * ((n : ℝ) + 1) ^ κ)) ∧
      ∑' n : ℕ, 1 / (((n : ℝ) + 1) * ((n : ℝ) + 1) ^ κ) ≤ 1 + 1 / κ := by
  have hnn : ∀ n : ℕ, 0 ≤ 1 / (((n : ℝ) + 1) * ((n : ℝ) + 1) ^ κ) := fun n => by positivity
  have hpart : ∀ N : ℕ, ∑ i ∈ Finset.range N, 1 / (((i : ℝ) + 1) * ((i : ℝ) + 1) ^ κ)
      ≤ 1 + 1 / κ := by
    intro N
    rcases N with _ | M
    · simp only [Finset.range_zero, Finset.sum_empty]
      positivity
    rw [Finset.sum_range_succ']
    have htel : ∑ i ∈ Finset.range M, 1 / ((((i + 1 : ℕ) : ℝ) + 1) * (((i + 1 : ℕ) : ℝ) + 1) ^ κ)
        ≤ ∑ i ∈ Finset.range M, (1 / κ * (1 / ((i : ℝ) + 1) ^ κ)
            - 1 / κ * (1 / (((i + 1 : ℕ) : ℝ) + 1) ^ κ)) := by
      apply Finset.sum_le_sum
      intro i _
      have := bernoulli_tele hκ0 hκ1 (c := (i : ℝ) + 1) (by linarith [(i.cast_nonneg : (0 : ℝ) ≤ i)])
      push_cast
      rw [← mul_sub]
      exact this
    rw [Finset.sum_range_sub' (fun i : ℕ => 1 / κ * (1 / ((i : ℝ) + 1) ^ κ)) M] at htel
    have hz : 1 / (((0 : ℕ) : ℝ) + 1) * (((0 : ℕ) : ℝ) + 1) ^ κ = 1 := by simp
    have hM : 0 ≤ 1 / κ * (1 / ((M : ℝ) + 1) ^ κ) := by positivity
    simp only [Nat.cast_zero, zero_add, Real.one_rpow, div_one, mul_one] at htel ⊢
    linarith
  exact ⟨summable_of_sum_range_le hnn hpart, Real.tsum_le_of_sum_range_le hnn hpart⟩

/-- The majorant over all `d` and all `c ≥ 1`: at most `24 / κ`. -/
theorem majorant_all {x y κ : ℝ} (hy : Real.sqrt 3 / 2 ≤ y) (hκ0 : 0 < κ) (hκ1 : κ ≤ 1) :
    (∀ n : ℕ, Summable (fun d : ℤ => imT x y ((n : ℤ) + 1) d ^ (1 + κ))) ∧
      Summable (fun n : ℕ => ∑' d : ℤ, imT x y ((n : ℤ) + 1) d ^ (1 + κ)) ∧
      ∑' n : ℕ, ∑' d : ℤ, imT x y ((n : ℤ) + 1) d ^ (1 + κ) ≤ 24 / κ := by
  have hy0 : 0 < y := by linarith [sqrt3_half_ge hy]
  have hin : ∀ n : ℕ, Summable (fun d : ℤ => imT x y ((n : ℤ) + 1) d ^ (1 + κ)) ∧
      ∑' d : ℤ, imT x y ((n : ℤ) + 1) d ^ (1 + κ)
        ≤ 12 * (1 / (((n : ℝ) + 1) * ((n : ℝ) + 1) ^ κ)) := by
    intro n
    have := sum_d_imT_rpow (x := x) hy hκ0 hκ1 (c := (n : ℤ) + 1) (by omega)
    push_cast at this
    refine ⟨this.1, this.2.trans (le_of_eq ?_)⟩
    ring
  obtain ⟨hcs, hcle⟩ := sum_c_bound hκ0 hκ1
  have hnn : ∀ n : ℕ, 0 ≤ ∑' d : ℤ, imT x y ((n : ℤ) + 1) d ^ (1 + κ) := fun n =>
    tsum_nonneg (fun d => Real.rpow_nonneg (imT_nonneg hy0 _ d) _)
  have hout := Summable.of_nonneg_of_le hnn (fun n => (hin n).2) (hcs.mul_left 12)
  refine ⟨fun n => (hin n).1, hout, ?_⟩
  calc ∑' n : ℕ, ∑' d : ℤ, imT x y ((n : ℤ) + 1) d ^ (1 + κ)
      ≤ ∑' n : ℕ, 12 * (1 / (((n : ℝ) + 1) * ((n : ℝ) + 1) ^ κ)) :=
        Summable.tsum_le_tsum (fun n => (hin n).2) hout (hcs.mul_left 12)
    _ = 12 * ∑' n : ℕ, 1 / (((n : ℝ) + 1) * ((n : ℝ) + 1) ^ κ) := tsum_mul_left
    _ ≤ 12 * (1 + 1 / κ) := by gcongr
    _ ≤ 24 / κ := by
        rw [show 24 / κ = 12 * (1 / κ) + 12 * (1 / κ) by ring]
        have : 1 ≤ 1 / κ := by rw [le_div_iff₀ hκ0]; linarith
        linarith

/-- The S2 majorant over cosets: identity coset plus coprime rows `(c, d)` with `c ≥ 1`.
For every real `x`, every `y ≥ sqrt 3 / 2` (in particular every `z` in the fundamental
domain) and `0 < κ ≤ 1`:
`1 + sum_(c ≥ 1) sum_(gcd(c,d) = 1) min(1, Im(gamma z))^(1+κ) ≤ 25 / κ`. -/
theorem majorant_coprime {x y κ : ℝ} (hy : Real.sqrt 3 / 2 ≤ y) (hκ0 : 0 < κ) (hκ1 : κ ≤ 1) :
    (∀ n : ℕ, Summable (fun d : ℤ =>
        if Int.gcd ((n : ℤ) + 1) d = 1 then min 1 (imT x y ((n : ℤ) + 1) d) ^ (1 + κ) else 0)) ∧
      Summable (fun n : ℕ => ∑' d : ℤ,
        if Int.gcd ((n : ℤ) + 1) d = 1 then min 1 (imT x y ((n : ℤ) + 1) d) ^ (1 + κ) else 0) ∧
      1 + ∑' n : ℕ, ∑' d : ℤ,
        (if Int.gcd ((n : ℤ) + 1) d = 1 then min 1 (imT x y ((n : ℤ) + 1) d) ^ (1 + κ) else 0)
        ≤ 25 / κ := by
  have hy0 : 0 < y := by linarith [sqrt3_half_ge hy]
  obtain ⟨h1, h2, h3⟩ := majorant_all (x := x) hy hκ0 hκ1
  set g : ℕ → ℤ → ℝ := fun n d =>
    if Int.gcd ((n : ℤ) + 1) d = 1 then min 1 (imT x y ((n : ℤ) + 1) d) ^ (1 + κ) else 0 with hg
  have hgnn : ∀ n d, 0 ≤ g n d := by
    intro n d
    simp only [hg]
    split_ifs
    · exact Real.rpow_nonneg (le_min zero_le_one (imT_nonneg hy0 _ d)) _
    · exact le_rfl
  have hgle : ∀ n d, g n d ≤ imT x y ((n : ℤ) + 1) d ^ (1 + κ) := by
    intro n d
    simp only [hg]
    split_ifs
    · exact Real.rpow_le_rpow (le_min zero_le_one (imT_nonneg hy0 _ d)) (min_le_right _ _)
        (by linarith)
    · exact Real.rpow_nonneg (imT_nonneg hy0 _ d) _
  have hgs : ∀ n, Summable (g n) := fun n => Summable.of_nonneg_of_le (hgnn n) (hgle n) (h1 n)
  have hgn : ∀ n, ∑' d, g n d ≤ ∑' d : ℤ, imT x y ((n : ℤ) + 1) d ^ (1 + κ) := fun n =>
    Summable.tsum_le_tsum (hgle n) (hgs n) (h1 n)
  have hout : Summable (fun n => ∑' d, g n d) :=
    Summable.of_nonneg_of_le (fun n => tsum_nonneg (hgnn n)) hgn h2
  refine ⟨hgs, hout, ?_⟩
  have := Summable.tsum_le_tsum hgn hout h2
  have : 1 ≤ 1 / κ := by rw [le_div_iff₀ hκ0]; linarith
  rw [show 25 / κ = 1 / κ + 24 / κ by ring]
  linarith

/-- Lemma 2.4 (b), majorant of the Poincare series: for `σ > 1`, `m ≥ 0` and `y ≥ sqrt 3 / 2`,
the coset sum of `Im(gamma z)^σ exp(-2 pi m Im(gamma z))` (identity coset plus coprime rows
with `c ≥ 1`) converges, and is at most `y^σ exp(-2 pi m y) + (5/4)^σ * 24 / min(σ - 1, 1)`. -/
theorem poincare_majorant {x y σ : ℝ} (m : ℕ) (hy : Real.sqrt 3 / 2 ≤ y) (hσ : 1 < σ) :
    (∀ n : ℕ, Summable (fun d : ℤ =>
        if Int.gcd ((n : ℤ) + 1) d = 1 then imT x y ((n : ℤ) + 1) d ^ σ *
          Real.exp (-(2 * π * m * imT x y ((n : ℤ) + 1) d)) else 0)) ∧
      Summable (fun n : ℕ => ∑' d : ℤ,
        if Int.gcd ((n : ℤ) + 1) d = 1 then imT x y ((n : ℤ) + 1) d ^ σ *
          Real.exp (-(2 * π * m * imT x y ((n : ℤ) + 1) d)) else 0) ∧
      y ^ σ * Real.exp (-(2 * π * m * y)) + ∑' n : ℕ, ∑' d : ℤ,
        (if Int.gcd ((n : ℤ) + 1) d = 1 then imT x y ((n : ℤ) + 1) d ^ σ *
          Real.exp (-(2 * π * m * imT x y ((n : ℤ) + 1) d)) else 0)
        ≤ y ^ σ * Real.exp (-(2 * π * m * y)) + (5 / 4) ^ σ * (24 / min (σ - 1) 1) := by
  have hy45 := sqrt3_half_ge hy
  have hy0 : 0 < y := by linarith
  set κ := min (σ - 1) 1 with hκ
  have hκ0 : 0 < κ := lt_min (by linarith) one_pos
  have hκ1 : κ ≤ 1 := min_le_right _ _
  have hκσ : 1 + κ ≤ σ := by have := min_le_left (σ - 1) 1; linarith
  obtain ⟨h1, h2, h3⟩ := majorant_all (x := x) hy hκ0 hκ1
  set L : ℝ := (5 / 4) ^ σ with hL
  have hL1 : 1 ≤ L := Real.one_le_rpow (by norm_num) (by linarith)
  set g : ℕ → ℤ → ℝ := fun n d =>
    if Int.gcd ((n : ℤ) + 1) d = 1 then imT x y ((n : ℤ) + 1) d ^ σ *
      Real.exp (-(2 * π * m * imT x y ((n : ℤ) + 1) d)) else 0 with hg
  have hgnn : ∀ n d, 0 ≤ g n d := by
    intro n d
    simp only [hg]
    split_ifs
    · exact mul_nonneg (Real.rpow_nonneg (imT_nonneg hy0 _ d) _) (Real.exp_pos _).le
    · exact le_rfl
  have hgle : ∀ n d, g n d ≤ L * imT x y ((n : ℤ) + 1) d ^ (1 + κ) := by
    intro n d
    have hcne : ((n : ℤ) + 1) ≠ 0 := by omega
    have hT := imT_pos (x := x) hy0 hcne d
    have hTle : imT x y ((n : ℤ) + 1) d ≤ 5 / 4 := by
      refine (imT_le hy0 hcne d).trans ?_
      have hc1 := one_le_intCast_sq hcne
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    have hpow : imT x y ((n : ℤ) + 1) d ^ σ ≤ L * imT x y ((n : ℤ) + 1) d ^ (1 + κ) := by
      have e : imT x y ((n : ℤ) + 1) d ^ σ =
          imT x y ((n : ℤ) + 1) d ^ (σ - (1 + κ)) * imT x y ((n : ℤ) + 1) d ^ (1 + κ) := by
        rw [← Real.rpow_add hT]; congr 1; ring
      rw [e]
      gcongr
      calc imT x y ((n : ℤ) + 1) d ^ (σ - (1 + κ)) ≤ (5 / 4) ^ (σ - (1 + κ)) :=
            Real.rpow_le_rpow hT.le hTle (by linarith)
        _ ≤ (5 / 4) ^ σ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    simp only [hg]
    split_ifs
    · have he : Real.exp (-(2 * π * m * imT x y ((n : ℤ) + 1) d)) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        have : 0 ≤ 2 * π * m * imT x y ((n : ℤ) + 1) d := by positivity
        linarith
      calc imT x y ((n : ℤ) + 1) d ^ σ * Real.exp (-(2 * π * m * imT x y ((n : ℤ) + 1) d))
          ≤ imT x y ((n : ℤ) + 1) d ^ σ * 1 :=
            mul_le_mul_of_nonneg_left he (Real.rpow_nonneg hT.le _)
        _ ≤ L * imT x y ((n : ℤ) + 1) d ^ (1 + κ) := by rw [mul_one]; exact hpow
    · exact mul_nonneg (by linarith) (Real.rpow_nonneg hT.le _)
  have hgs : ∀ n, Summable (g n) := fun n =>
    Summable.of_nonneg_of_le (hgnn n) (hgle n) ((h1 n).mul_left L)
  have hgn : ∀ n, ∑' d, g n d ≤ L * ∑' d : ℤ, imT x y ((n : ℤ) + 1) d ^ (1 + κ) := by
    intro n
    rw [← tsum_mul_left]
    exact Summable.tsum_le_tsum (hgle n) (hgs n) ((h1 n).mul_left L)
  have hout : Summable (fun n => ∑' d, g n d) :=
    Summable.of_nonneg_of_le (fun n => tsum_nonneg (hgnn n)) hgn (h2.mul_left L)
  refine ⟨hgs, hout, ?_⟩
  have h4 := Summable.tsum_le_tsum hgn hout (h2.mul_left L)
  rw [tsum_mul_left] at h4
  have h5 : L * ∑' n : ℕ, ∑' d : ℤ, imT x y ((n : ℤ) + 1) d ^ (1 + κ) ≤ L * (24 / κ) := by
    gcongr
  linarith

end

end DISoft
