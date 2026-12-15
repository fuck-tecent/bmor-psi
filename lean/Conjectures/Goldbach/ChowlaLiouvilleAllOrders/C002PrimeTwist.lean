import Mathlib
import Conjectures.Goldbach.ChowlaLiouvilleAllOrders.C001ErdosGRH

/- Ordinary Chowla correlations of all orders, by Vlado Vojdanovski and Codex.
Adapted from https://github.com/Vlado-V/ordinary-chowla at
eb022d3b81880c295389e55757edebb56e03eb8d under Apache-2.0, see LICENSE.
This 4.36 port regroups the files, revises names, instances and proofs, and
uses the half-plane theorem from the pinned Dirichlet GRH development. -/

-- Chowla.PrimeTwist.Regular
/-!
# Perron's formula for twisted coefficients

The regular term translates vertically. The conductor parameter grows by
a factor of at most `1 + |u|` under this translation. Integer endpoints allow
exact unsmoothing with a unit forward difference.
-/

noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt Classical

namespace Chowla.PrimeTwist
open ErdosGRH

/-- The archimedean character at a positive integer. -/
def phase (u : ℝ) (n : ℕ) : ℂ := (n : ℂ) ^ ((u : ℂ) * I)

theorem norm_phase (u : ℝ) {n : ℕ} (hn : n ≠ 0) : ‖phase u n‖ = 1 := by
  have hp : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  rw [phase, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hp]
  simp

theorem norm_phase_le (u : ℝ) (n : ℕ) : ‖phase u n‖ ≤ 1 := by
  by_cases hn : n = 0
  · subst n
    by_cases h : (u : ℂ) * I = 0
    · simp [phase, h]
    · simp [phase, Complex.zero_cpow h]
  · exact (norm_phase u hn).le

/-- Twist a sequence by the archimedean character. -/
def twist (a : ℕ → ℂ) (u : ℝ) (n : ℕ) : ℂ := a n * phase u n

theorem coeff_twist {a : ℕ → ℂ} (ha : ∀ n, ‖a n‖ ≤ Λ n) (u : ℝ) (n : ℕ) :
    ‖twist a u n‖ ≤ Λ n := by
  rw [twist, norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (norm_phase_le u n)).trans (ha n)

theorem LSeries_twist (a : ℕ → ℂ) (u : ℝ) (s : ℂ) :
    LSeries (twist a u) s = LSeries a (s - u * I) := by
  refine tsum_congr fun n => ?_
  by_cases hn : n = 0
  · simp [hn]
  · have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn
    rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn,
      twist, phase, Complex.cpow_sub _ _ hnC, div_div_eq_mul_div]

theorem translated_regular {G : ℂ → ℂ} {M : ℝ} (hG : RegularBound G M) (u : ℝ) :
    RegularBound (fun s => G (s - (u : ℂ) * I)) (M * (1 + |u|)) where
  one_le_M := one_le_mul_of_one_le_of_one_le hG.one_le_M (by simp)
  holomorphic {s} hs := by
    have ht : 1 / 2 < (s - u * I).re := by simpa using hs
    exact (hG.holomorphic ht).comp s (show DifferentiableAt ℂ
      (fun z : ℂ => z - (u : ℂ) * I) s by fun_prop)
  bound {δ σ} hδ hδ₂ hσ hσ₂ t := by
    rw [show (σ : ℂ) + t * I - u * I = σ + ((t - u : ℝ) : ℂ) * I by push_cast; ring]
    refine (hG.bound hδ hδ₂ hσ hσ₂ (t - u)).trans ?_
    have hM : 0 < M := zero_lt_one.trans_le hG.one_le_M
    refine mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) ?_) (by positivity)
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hM.le
    nlinarith [abs_sub t u, abs_nonneg u, mul_nonneg (abs_nonneg t) (abs_nonneg u)]

/-- At an integer endpoint there is no rounding loss from a forward difference. -/
theorem psi1_diff_one (a : ℕ → ℂ) (x : ℕ) :
    psi1 a (x + 1) - psi1 a x = ∑ n ∈ Finset.Icc 1 x, a n := by
  unfold psi1
  rw [← Nat.cast_succ, Nat.floor_natCast, Nat.floor_natCast, Finset.sum_Icc_succ_top (by omega)]
  simp only [ofReal_natCast, ofReal_add, ofReal_one, Nat.cast_succ, sub_self, mul_zero, add_zero]
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun n _ => by ring)

end Chowla.PrimeTwist
end

-- Chowla.PrimeTwist.Fejer
/-!
# Finite Fourier grid for multiplicative expansion

The frequency is the difference of two indices divided by 128. Averaging
over the square of indices gives a nonnegative Fejér kernel. This avoids
any truncation of an improper integral. Frequencies in the square stay
within the range of the uniform twisted prime sum estimate.
-/

noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt Classical

namespace Chowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

/-- A character of the additive real line. -/
def osc (t a : ℝ) : ℂ := Complex.exp (I * ((a * t : ℝ) : ℂ))

@[simp] theorem norm_osc (t a : ℝ) : ‖osc t a‖ = 1 :=
  Complex.norm_exp_I_mul_ofReal _

theorem osc_add (t a b : ℝ) : osc t (a + b) = osc t a * osc t b := by
  rw [osc, osc, osc, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem osc_sub (t a b : ℝ) : osc t (a - b) = osc t a * conj (osc t b) := by
  rw [osc, osc, osc, ← Complex.exp_conj, ← Complex.exp_add, map_mul, conj_I,
    conj_ofReal]
  congr 1
  push_cast
  ring

theorem osc_sub_left (s t a : ℝ) : osc (s - t) a = osc s a * conj (osc t a) := by
  rw [osc, osc, osc, ← Complex.exp_conj, ← Complex.exp_add, map_mul, conj_I,
    conj_ofReal]
  congr 1
  push_cast
  ring

theorem osc_log_nat (u : ℝ) {n : ℕ} (hn : n ≠ 0) :
    osc u (Real.log n) = (n : ℂ) ^ ((u : ℂ) * I) := by
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  rw [osc, Complex.cpow_def_of_ne_zero hn', ← Complex.ofReal_natCast,
    ← Complex.ofReal_log (Nat.cast_nonneg n), ofReal_mul]
  congr 1
  ring

/-- Frequency indices in a square. -/
def grid (m : ℕ) : Finset (ℕ × ℕ) := range m ×ˢ range m

/-- The real frequency of a point of the grid. -/
def time (z : ℕ × ℕ) : ℝ := ((z.1 : ℝ) - z.2) / 128

/-- The finite geometric progression before taking the squared norm. -/
def wave (m : ℕ) (a : ℝ) : ℂ := ∑ k ∈ range m, osc ((k : ℝ) / 128) a

/-- The nonnegative finite kernel. -/
def fejer (m : ℕ) (a : ℝ) : ℝ := ‖wave m a‖ ^ 2

theorem fejer_nonneg (m : ℕ) (a : ℝ) : 0 ≤ fejer m a := sq_nonneg _

theorem grid_sum_osc (m : ℕ) (a : ℝ) :
    (∑ z ∈ grid m, osc (time z) a) = (fejer m a : ℂ) := by
  rw [fejer, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, wave, grid, sum_product,
    map_sum, sum_mul]
  refine sum_congr rfl fun k _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun l _ => ?_
  rw [time, sub_div, osc_sub_left]

theorem norm_wave_le (m : ℕ) (a : ℝ) : ‖wave m a‖ ≤ m := by
  unfold wave
  refine (norm_sum_le _ _).trans ?_
  simp

theorem fejer_large {m : ℕ} {a : ℝ} (ha : (m : ℝ) * |a| ≤ 64) :
    (m : ℝ) ^ 2 ≤ 4 * fejer m a := by
  have hterm : ∀ k ∈ range m, (1 : ℝ) / 2 ≤ (osc ((k : ℝ) / 128) a).re := by
    intro k hk
    have hkm : (k : ℝ) ≤ m := by exact_mod_cast (mem_range.mp hk).le
    have hu : ‖osc ((k : ℝ) / 128) a - 1‖ ≤ 1 / 2 := by
      refine (Real.norm_exp_I_mul_ofReal_sub_one_le (x := a * ((k : ℝ) / 128))).trans ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (k : ℝ) / 128)]
      nlinarith [mul_le_mul_of_nonneg_right hkm (abs_nonneg a)]
    have hr := (Complex.abs_re_le_norm _).trans hu
    rw [sub_re, one_re, abs_le] at hr
    linarith [hr.1]
  have hsum := sum_le_sum hterm
  rw [sum_const, card_range, nsmul_eq_mul, ← Complex.re_sum] at hsum
  have hw := hsum.trans (Complex.re_le_norm (wave m a))
  unfold fejer
  nlinarith [sq_le_sq₀ (by positivity : 0 ≤ (m : ℝ) * (1 / 2)) (norm_nonneg (wave m a)) |>.mpr hw]

theorem wave_geom (m : ℕ) (a : ℝ) :
    wave m a = ∑ k ∈ range m, osc (1 / 128) a ^ k := by
  refine sum_congr rfl fun k _ => ?_
  rw [osc, osc, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem lower_osc {a : ℝ} (ha : |a| ≤ 128) :
    |a| / 256 ≤ ‖osc (1 / 128) a - 1‖ := by
  rw [osc, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hs : |a * (1 / 128) / 2| = |a| / 256 := by
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 128),
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    ring
  have hsin := Real.mul_abs_le_abs_sin (x := a * (1 / 128) / 2) (by
    rw [hs]
    linarith [Real.pi_gt_three])
  rw [hs] at hsin
  have hp : 1 / 2 ≤ 2 / Real.pi := by
    rw [le_div_iff₀ Real.pi_pos]
    linarith [Real.pi_lt_four]
  nlinarith [mul_le_mul_of_nonneg_right hp (by positivity : 0 ≤ |a| / 256)]

theorem wave_decay (m : ℕ) {a : ℝ} (ha : |a| ≤ 128) :
    ‖wave m a‖ * |a| ≤ 512 := by
  have hmul : ‖wave m a‖ * ‖osc (1 / 128) a - 1‖ ≤ 2 := by
    rw [← norm_mul, wave_geom, geom_sum_mul]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_pow, norm_osc, one_pow, norm_one]
    norm_num
  nlinarith [mul_le_mul_of_nonneg_left (lower_osc ha) (norm_nonneg (wave m a))]

end Chowla.PrimeTwist.Spectrum
end

-- Chowla.PrimeTwist.LogDistance
/-!
# Comparing logarithmic frequencies with physical distance

A close multiplicative pair contributes a fixed fraction of the maximum
kernel value. Within the ambient scale the kernel decays quadratically in
the ordinary distance.
-/

noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt Classical

namespace Chowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

/-- Quadratically decreasing weight on the line. -/
def tailWeight (r : ℝ) : ℝ := 1 / (1 + |r|) ^ 2

theorem tailWeight_nonneg (r : ℝ) : 0 ≤ tailWeight r := by unfold tailWeight; positivity

theorem log_sub_le {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Real.log x - Real.log y ≤ (x - y) / y := by
  rw [← Real.log_div hx.ne' hy.ne', sub_div, div_self hy.ne']
  exact Real.log_le_sub_one_of_pos (by positivity)

theorem abs_log_sub_le {x y r : ℝ} (hr : 0 < r) (hx : r ≤ x) (hy : r ≤ y) :
    |Real.log x - Real.log y| ≤ |x - y| / r := by
  have hx0 := hr.trans_le hx
  have hy0 := hr.trans_le hy
  rw [abs_le]
  constructor
  · rw [neg_le, neg_sub, abs_sub_comm x]
    exact (log_sub_le hy0 hx0).trans ((div_le_div_of_nonneg_right (le_abs_self _) hx0.le).trans
      (div_le_div_of_nonneg_left (abs_nonneg _) hr hx))
  · exact (log_sub_le hx0 hy0).trans ((div_le_div_of_nonneg_right (le_abs_self _) hy0.le).trans
      (div_le_div_of_nonneg_left (abs_nonneg _) hr hy))

theorem abs_sub_le_log {x y R : ℝ} (hx : 0 < x) (hy : 0 < y) (hxR : x ≤ R) (hyR : y ≤ R) :
    |x - y| ≤ R * |Real.log x - Real.log y| := by
  have h₁ := (le_div_iff₀ hx).mp (log_sub_le hy hx)
  have h₂ := (le_div_iff₀ hy).mp (log_sub_le hx hy)
  have h₃ := mul_le_mul_of_nonneg_right hxR (abs_nonneg (Real.log x - Real.log y))
  have h₄ := mul_le_mul_of_nonneg_right hyR (abs_nonneg (Real.log x - Real.log y))
  rw [abs_le]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left (neg_le_abs (Real.log x - Real.log y)) hy.le]
  · nlinarith [mul_le_mul_of_nonneg_left (le_abs_self (Real.log x - Real.log y)) hx.le]

theorem kernel_large_on_edge {m : ℕ} {x y p q Q Y ε : ℝ} (hQ : 0 < Q) (hY : 0 < Y)
    (hm : (m : ℝ) * ε ≤ 2 * Y) (hx : Y / 10 ≤ x) (hy : Y / 10 ≤ y)
    (hp : Q ≤ p) (hq : Q ≤ q) (hne : |p * x - q * y| ≤ ε * Q) :
    (m : ℝ) ^ 2 ≤ 4 * fejer m (Real.log x + Real.log p - (Real.log y + Real.log q)) := by
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := by linarith
  rw [add_comm (Real.log x), add_comm (Real.log y), ← Real.log_mul (hQ.trans_le hp).ne' hx0.ne',
    ← Real.log_mul (hQ.trans_le hq).ne' hy0.ne']
  apply fejer_large
  have hL := abs_log_sub_le (show 0 < Q * (Y / 10) by positivity)
    (mul_le_mul hp hx (by positivity) (hQ.trans_le hp).le)
    (mul_le_mul hq hy (by positivity) (hQ.trans_le hq).le)
  refine (mul_le_mul_of_nonneg_left (hL.trans (div_le_div_of_nonneg_right hne
    (by positivity))) (Nat.cast_nonneg m)).trans ?_
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right hm hQ.le]

theorem kernel_decay_on_scale {m : ℕ} {x y Y : ℝ} (hY : 0 < Y) (hm : Y ≤ (m : ℝ))
    (hx : Y / 10 ≤ x ∧ x ≤ 10 * Y) (hy : Y / 10 ≤ y ∧ y ≤ 10 * Y) :
    fejer m (Real.log x - Real.log y) ≤ (5121 * (m : ℝ)) ^ 2 * tailWeight (x - y) := by
  have hx0 : 0 < x := by linarith [hx.1]
  have hy0 : 0 < y := by linarith [hy.1]
  have hlog : |Real.log x - Real.log y| ≤ 128 := by
    refine (abs_log_sub_le (by positivity) hx.1 hy.1).trans ?_
    rw [div_le_iff₀ (by positivity), abs_le]
    constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
  have hdec := wave_decay m hlog
  have hxy := abs_sub_le_log hx0 hy0 hx.2 hy.2
  have hterm : ‖wave m (Real.log x - Real.log y)‖ * |x - y| ≤ 5120 * Y := by
    refine (mul_le_mul_of_nonneg_left hxy (norm_nonneg _)).trans ?_
    nlinarith [mul_le_mul_of_nonneg_left hdec hY.le]
  rw [tailWeight, ← mul_div_assoc, mul_one, le_div_iff₀ (by positivity), fejer, ← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (by linarith [norm_wave_le m (Real.log x - Real.log y)]) _

end Chowla.PrimeTwist.Spectrum
end

-- Chowla.PrimeTwist.Density
/-!
# Local density gives a bounded sum against the decaying kernel

The index set may contain distinct indices at the same real position.
We sum over unit shells and telescope a reciprocal difference.
-/

noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt Classical

namespace Chowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

variable {ι : Type*} {S : Finset ι} {x : ι → ℝ} {M : ℝ}

/-- Every closed unit interval contains at most \(M\) indices. -/
def LocalBound (S : Finset ι) (x : ι → ℝ) (M : ℝ) : Prop :=
  ∀ a : ℝ, ((S.filter (fun i => a ≤ x i ∧ x i ≤ a + 1)).card : ℝ) ≤ M

theorem LocalBound.nonneg (h : LocalBound S x M) : 0 ≤ M :=
  (Nat.cast_nonneg _).trans (h 0)

theorem LocalBound.shell (h : LocalBound S x M) (a : ℝ) (n : ℕ) :
    ((S.filter (fun i => ⌊|a - x i|⌋₊ = n)).card : ℝ) ≤ 2 * M := by
  classical
  let U := S.filter (fun i => a + n ≤ x i ∧ x i ≤ a + n + 1)
  let V := S.filter (fun i => a - n - 1 ≤ x i ∧ x i ≤ a - n - 1 + 1)
  have sub : S.filter (fun i => ⌊|a - x i|⌋₊ = n) ⊆ U ∪ V := by
    intro i hi
    obtain ⟨hi, hn⟩ := mem_filter.mp hi
    have hl := Nat.floor_le (abs_nonneg (a - x i))
    have hu := Nat.lt_floor_add_one |a - x i|
    rw [hn] at hl hu
    by_cases hx : a ≤ x i
    · rw [abs_of_nonpos (sub_nonpos.mpr hx)] at hl hu
      exact mem_union.mpr (.inl <| mem_filter.mpr ⟨hi, by constructor <;> linarith⟩)
    · rw [abs_of_pos (sub_pos.mpr (lt_of_not_ge hx))] at hl hu
      exact mem_union.mpr (.inr <| mem_filter.mpr ⟨hi, by constructor <;> linarith⟩)
  have hc : ((S.filter (fun i => ⌊|a - x i|⌋₊ = n)).card : ℝ) ≤ (U.card : ℝ) + V.card :=
    by exact_mod_cast (card_le_card sub).trans (card_union_le U V)
  rw [two_mul]
  exact hc.trans (add_le_add (h (a + n)) (h (a - n - 1)))

theorem tail_sum_le_two (r : ℕ) : ∑ n ∈ range r, 1 / (1 + (n : ℝ)) ^ 2 ≤ 2 := by
  let f := fun n : ℕ => 1 / (1 + (n : ℝ))
  have hterm : ∀ n : ℕ, 1 / (1 + (n : ℝ)) ^ 2 ≤ 2 * (f n - f (n + 1)) := by
    intro n
    dsimp only [f]
    push_cast
    field_simp
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  refine (sum_le_sum (fun n _ => hterm n)).trans ?_
  rw [← mul_sum, sum_range_sub' f r]
  have h₀ : f 0 = 1 := by simp [f]
  have h₁ : 0 ≤ f r := by unfold f; positivity
  linarith

theorem LocalBound.sum_tail (h : LocalBound S x M) (a : ℝ) :
    ∑ i ∈ S, tailWeight (a - x i) ≤ 4 * M := by
  let shell := fun i => ⌊|a - x i|⌋₊
  let r := S.sup shell + 1
  have hM := h.nonneg
  have hmaps : ∀ i ∈ S, shell i ∈ range r := fun i hi =>
    mem_range.mpr (Nat.lt_succ_of_le (le_sup (f := shell) hi))
  rw [← sum_fiberwise_of_maps_to hmaps]
  calc
    _ ≤ ∑ n ∈ range r, 2 * M * (1 / (1 + (n : ℝ)) ^ 2) := by
      refine sum_le_sum fun n _ => ?_
      calc
        _ ≤ ∑ _i ∈ S.filter (fun i => shell i = n), 1 / (1 + (n : ℝ)) ^ 2 := by
          refine sum_le_sum fun i hi => ?_
          have hni : (n : ℝ) ≤ |a - x i| := by
            rw [← (mem_filter.mp hi).2]
            exact Nat.floor_le (abs_nonneg _)
          exact one_div_le_one_div_of_le (by positivity) (by gcongr)
        _ ≤ _ := by
          rw [sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (h.shell a n) (by positivity)
    _ ≤ 4 * M := by
      rw [← mul_sum]
      exact (mul_le_mul_of_nonneg_left (tail_sum_le_two r) (by positivity : 0 ≤ 2 * M)).trans
        (le_of_eq (by ring))

theorem range_localBound (m : ℕ) : LocalBound (range m) (fun i => (i : ℝ)) 2 := by
  intro a
  have hsub : (range m).filter (fun i : ℕ => a ≤ (i : ℝ) ∧ (i : ℝ) ≤ a + 1) ⊆
      (Icc ⌈a⌉₊ (⌈a⌉₊ + 1) : Finset ℕ) := by
    intro i hi
    obtain ⟨_, h₁, h₂⟩ := mem_filter.mp hi
    refine mem_Icc.mpr ⟨Nat.ceil_le.mpr h₁, ?_⟩
    have : (i : ℝ) ≤ (⌈a⌉₊ : ℝ) + 1 := by linarith [Nat.le_ceil a]
    exact_mod_cast this
  have h := card_le_card hsub
  rw [Nat.card_Icc] at h
  exact_mod_cast (show ((range m).filter
    (fun i : ℕ => a ≤ (i : ℝ) ∧ (i : ℝ) ≤ a + 1)).card ≤ 2 by omega)

theorem grid_tail (m : ℕ) : ∑ z ∈ grid m, tailWeight (time z) ≤ 131072 * (m : ℝ) := by
  rw [grid, sum_product]
  calc
    _ ≤ ∑ _k ∈ range m, (131072 : ℝ) := by
      refine sum_le_sum fun k _ => ?_
      calc
        _ ≤ ∑ l ∈ range m, 16384 * tailWeight ((k : ℝ) - l) := by
          refine sum_le_sum fun l _ => ?_
          dsimp only [time, tailWeight]
          rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 128), ← mul_div_assoc, mul_one,
            div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [abs_nonneg ((k : ℝ) - l)]
        _ ≤ 131072 := by
          rw [← mul_sum]
          linarith [(range_localBound m).sum_tail (k : ℝ)]
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul, mul_comm]

end Chowla.PrimeTwist.Spectrum
end

-- Chowla.PrimeTwist.MeanSquare
/-!
# Mean square on the difference grid

The same nonnegative kernel used to detect close pairs gives the mean
square estimate. Positions can repeat subject to the unit interval bound.
-/

noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt Classical

namespace Chowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

variable {ι κ : Type*} {S : Finset ι} {T : Finset κ}

/-- A finite exponential sum with complex coefficients. -/
def series (S : Finset ι) (w : ι → ℂ) (f : ι → ℝ) (t : ℝ) : ℂ :=
  ∑ i ∈ S, w i * osc t (f i)

theorem series_product (S : Finset ι) (T : Finset κ) (w : ι → ℂ) (v : κ → ℂ)
    (f : ι → ℝ) (g : κ → ℝ) (t : ℝ) :
    series S w f t * conj (series T v g t) =
      ∑ i ∈ S, ∑ j ∈ T, w i * conj (v j) * osc t (f i - g j) := by
  rw [series, series, map_sum, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [map_mul, osc_sub]
  ring

theorem grid_series (m : ℕ) (S : Finset ι) (T : Finset κ) (w : ι → ℂ) (v : κ → ℂ)
    (f : ι → ℝ) (g : κ → ℝ) :
    (∑ z ∈ grid m, series S w f (time z) * conj (series T v g (time z))) =
      ∑ i ∈ S, ∑ j ∈ T, w i * conj (v j) * (fejer m (f i - g j) : ℂ) := by
  simp_rw [series_product]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [← mul_sum, grid_sum_osc]

theorem norm_series_le {w : ι → ℂ} (hw : ∀ i ∈ S, ‖w i‖ ≤ 1)
    (f : ι → ℝ) (t : ℝ) : ‖series S w f t‖ ≤ S.card := by
  calc
    _ ≤ ∑ _i ∈ S, (1 : ℝ) := by
      refine norm_sum_le_of_le _ fun i hi => ?_
      rw [norm_mul, norm_osc, mul_one]
      exact hw i hi
    _ = _ := by simp

theorem grid_norm_sq_le (m : ℕ) {w : ι → ℂ} (hw : ∀ i ∈ S, ‖w i‖ ≤ 1) (f : ι → ℝ) :
    ∑ z ∈ grid m, ‖series S w f (time z)‖ ^ 2 ≤
      ∑ i ∈ S, ∑ j ∈ S, fejer m (f i - f j) := by
  have heq : (∑ z ∈ grid m, ‖series S w f (time z)‖ ^ 2) =
      ‖∑ z ∈ grid m, series S w f (time z) * conj (series S w f (time z))‖ := by
    simp_rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [← Complex.ofReal_sum, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [heq, grid_series]
  refine norm_sum_le_of_le _ fun i hi => norm_sum_le_of_le _ fun j hj => ?_
  rw [norm_mul, norm_mul, norm_conj, Complex.norm_real,
    Real.norm_of_nonneg (fejer_nonneg _ _)]
  exact mul_le_of_le_one_left (fejer_nonneg _ _)
    ((mul_le_of_le_one_right (norm_nonneg _) (hw j hj)).trans (hw i hi))

variable {x : ι → ℝ} {y : κ → ℝ} {Y M : ℝ} {m : ℕ}

/-- A configuration with ambient scale and a unit interval count. -/
structure Configuration (S : Finset ι) (x : ι → ℝ) (Y M : ℝ) : Prop where
  scale : ∀ i ∈ S, Y / 10 ≤ x i ∧ x i ≤ 10 * Y
  density : LocalBound S x M

theorem mean_square (hY : 0 < Y) (hm : Y ≤ (m : ℝ)) (hS : Configuration S x Y M)
    {w : ι → ℂ} (hw : ∀ i ∈ S, ‖w i‖ ≤ 1) :
    ∑ z ∈ grid m, ‖series S w (Real.log ∘ x) (time z)‖ ^ 2 ≤
      ((5121 * (m : ℝ)) ^ 2 * (4 * M)) * S.card := by
  refine (grid_norm_sq_le m hw _).trans ?_
  rw [mul_comm _ (S.card : ℝ), ← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun i hi => ?_
  calc
    _ ≤ ∑ j ∈ S, (5121 * (m : ℝ)) ^ 2 * tailWeight (x i - x j) :=
      sum_le_sum fun j hj => kernel_decay_on_scale hY hm (hS.scale i hi) (hS.scale j hj)
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (hS.density.sum_tail (x i)) (by positivity)

theorem mean_product (hY : 0 < Y) (hm : Y ≤ (m : ℝ))
    (hS : Configuration S x Y M) (hT : Configuration T y Y M)
    {w : ι → ℂ} {v : κ → ℂ} (hw : ∀ i ∈ S, ‖w i‖ ≤ 1) (hv : ∀ j ∈ T, ‖v j‖ ≤ 1) :
    ∑ z ∈ grid m, ‖series S w (Real.log ∘ x) (time z)‖ *
      ‖series T v (Real.log ∘ y) (time z)‖ ≤
      ((5121 * (m : ℝ)) ^ 2 * (4 * M)) * Real.sqrt ((S.card : ℝ) * T.card) := by
  have hM := hS.density.nonneg
  set A := (5121 * (m : ℝ)) ^ 2 * (4 * M)
  have hA : 0 ≤ A := by positivity
  refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans ?_
  calc
    _ ≤ Real.sqrt (A * S.card) * Real.sqrt (A * T.card) :=
      mul_le_mul (Real.sqrt_le_sqrt (mean_square hY hm hS hw))
        (Real.sqrt_le_sqrt (mean_square hY hm hT hv)) (by positivity) (by positivity)
    _ = _ := by
      rw [← Real.sqrt_mul (by positivity),
        show A * S.card * (A * T.card) = A ^ 2 * ((S.card : ℝ) * T.card) by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_sq hA]

end Chowla.PrimeTwist.Spectrum
end

-- Chowla.PrimeTwist.Characters
/-!
# Dirichlet characters for the prescribed congruence

Attach to an index-prime pair the weight χ(a) times the inverse of
χ raised to the designated power and evaluated at the prime. The
vanishing on nonunits enforces both coprimality restrictions.
-/

noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt Classical

namespace Chowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

variable {b : ℕ} [NeZero b] {ι κ : Type*}

/-- The congruence and both unit restrictions. -/
def Matches (d : ℕ) (a c p q : ZMod b) : Prop :=
  IsUnit p ∧ IsUnit q ∧ c * p ^ d = a * q ^ d

/-- Character weight of one index-prime pair. -/
def residueWeight (χ : DirichletCharacter ℂ b) (d : ℕ) (a p : ZMod b) : ℂ :=
  χ a * (χ ^ d)⁻¹ p

theorem conj_char (χ : DirichletCharacter ℂ b) (a : ZMod b) :
    conj (χ a) = χ⁻¹ a := by
  by_cases ha : IsUnit a
  · have hn : ‖χ a‖ = 1 := χ.unit_norm_eq_one ha.unit
    have hp : χ a ≠ 0 := (ha.map χ).ne_zero
    rw [MulChar.inv_apply_eq_inv']
    apply mul_left_cancel₀ hp
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hn, mul_inv_cancel₀ hp]
    simp
  · rw [χ.map_nonunit ha, (χ⁻¹).map_nonunit ha, map_zero]

theorem conj_char_unit (χ : DirichletCharacter ℂ b) {a : ZMod b} (ha : IsUnit a) :
    conj (χ a) = χ a⁻¹ := by
  have hp : χ a ≠ 0 := (ha.map χ).ne_zero
  rw [conj_char, MulChar.inv_apply_eq_inv']
  apply mul_left_cancel₀ hp
  rw [mul_inv_cancel₀ hp, ← map_mul, ZMod.mul_inv_of_unit _ ha, map_one]

omit [NeZero b] in
theorem char_pow_unit (χ : DirichletCharacter ℂ b) (d : ℕ) {a : ZMod b} (ha : IsUnit a) :
    (χ ^ d) a = χ (a ^ d) := by
  obtain ⟨a, rfl⟩ := ha
  rw [MulChar.pow_apply_coe, map_pow]

theorem residue_product (χ : DirichletCharacter ℂ b) (d : ℕ) {a c p q : ZMod b}
    (hc : IsUnit c) (hp : IsUnit p) (hq : IsUnit q) :
    residueWeight χ d a p * conj (residueWeight χ d c q) =
      χ (c * p ^ d)⁻¹ * χ (a * q ^ d) := by
  rw [residueWeight, residueWeight, ← conj_char, ← conj_char,
    char_pow_unit χ d hp, char_pow_unit χ d hq, ← conj_char_unit χ (hc.mul (hp.pow d))]
  simp only [map_mul, starRingEnd_self_apply]
  ring

theorem sum_residue_product (d : ℕ) {a c p q : ZMod b} (hc : IsUnit c) :
    ∑ χ : DirichletCharacter ℂ b, residueWeight χ d a p * conj (residueWeight χ d c q) =
      if Matches d a c p q then (b.totient : ℂ) else 0 := by
  by_cases hp : IsUnit p
  · by_cases hq : IsUnit q
    · simp_rw [residue_product _ d hc hp hq]
      rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ (hc.mul (hp.pow d))]
      simp [Matches, hp, hq]
    · simp [residueWeight, MulChar.map_nonunit _ hq, Matches, hq]
  · simp [residueWeight, MulChar.map_nonunit _ hp, Matches, hp]

/-- The location of a pair in logarithmic coordinates. -/
def pairLog (x : ι → ℝ) (r : ι × ℕ) : ℝ := Real.log (x r.1) + Real.log r.2

def pairWeight (χ : DirichletCharacter ℂ b) (d : ℕ) (a : ι → ZMod b) (r : ι × ℕ) : ℂ :=
  residueWeight χ d (a r.1) r.2

def labelSum (S : Finset ι) (x : ι → ℝ) (a : ι → ZMod b)
    (χ : DirichletCharacter ℂ b) (t : ℝ) : ℂ :=
  series S (χ ∘ a) (Real.log ∘ x) t

def primeSum (P : Finset ℕ) (χ : DirichletCharacter ℂ b) (t : ℝ) : ℂ :=
  ∑ p ∈ P, χ p * (p : ℂ) ^ ((t : ℂ) * I)

def pairSum (S : Finset ι) (P : Finset ℕ) (x : ι → ℝ) (a : ι → ZMod b)
    (χ : DirichletCharacter ℂ b) (d : ℕ) (t : ℝ) : ℂ :=
  series (S ×ˢ P) (pairWeight χ d a) (pairLog x) t

omit [NeZero b] in
theorem pairSum_eq (S : Finset ι) {P : Finset ℕ} (hP : ∀ p ∈ P, p ≠ 0)
    (x : ι → ℝ) (a : ι → ZMod b) (χ : DirichletCharacter ℂ b) (d : ℕ) (t : ℝ) :
    pairSum S P x a χ d t = labelSum S x a χ t * primeSum P (χ ^ d)⁻¹ t := by
  rw [pairSum, labelSum, primeSum, series, series, sum_product, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun p hp => ?_
  dsimp only [pairWeight, pairLog, residueWeight, Function.comp_apply]
  rw [osc_add, osc_log_nat t (hP p hp)]
  ring

omit [NeZero b] in
theorem norm_pair_product (S : Finset ι) (T : Finset κ) {P : Finset ℕ} (hP : ∀ p ∈ P, p ≠ 0)
    (x : ι → ℝ) (y : κ → ℝ) (a : ι → ZMod b) (c : κ → ZMod b)
    (χ : DirichletCharacter ℂ b) (d : ℕ) (t : ℝ) :
    ‖pairSum S P x a χ d t * conj (pairSum T P y c χ d t)‖ =
      ‖labelSum S x a χ t‖ * ‖labelSum T y c χ t‖ * ‖primeSum P (χ ^ d)⁻¹ t‖ ^ 2 := by
  rw [norm_mul, norm_conj, pairSum_eq S hP, pairSum_eq T hP, norm_mul, norm_mul]
  ring

end Chowla.PrimeTwist.Spectrum
end

-- Chowla.PrimeTwist.SpectralCount
/-!
# From incidence counts to a finite spectral sum

An edge joins two tagged positions. Both the index and the prime travel
with the endpoint, so the cardinality remembers all multiplicities.
Character orthogonality detects the residue condition exactly.
-/

noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt Classical

namespace Chowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

variable {b : ℕ} [NeZero b] {ι κ : Type*}

/-- The allowed edges between tagged positions. -/
def incidences (S : Finset ι) (T : Finset κ) (P : Finset ℕ)
    (x : ι → ℝ) (y : κ → ℝ) (a : ι → ZMod b) (c : κ → ZMod b)
    (d : ℕ) (Q ε : ℝ) : Finset ((ι × ℕ) × (κ × ℕ)) :=
  ((S ×ˢ P) ×ˢ (T ×ˢ P)).filter (fun e =>
    Matches d (a e.1.1) (c e.2.1) e.1.2 e.2.2 ∧
    |(e.1.2 : ℝ) * x e.1.1 - e.2.2 * y e.2.1| ≤ ε * Q)

/-- Weighted count after Fourier expansion of the location constraint. -/
def score (m d : ℕ) (x : ι → ℝ) (y : κ → ℝ) (a : ι → ZMod b) (c : κ → ZMod b)
    (r : ι × ℕ) (s : κ × ℕ) : ℝ :=
  if Matches d (a r.1) (c s.1) r.2 s.2 then
    b.totient * fejer m (pairLog x r - pairLog y s) else 0

omit [NeZero b] in
theorem score_nonneg (m d : ℕ) (x : ι → ℝ) (y : κ → ℝ) (a : ι → ZMod b) (c : κ → ZMod b)
    (r : ι × ℕ) (s : κ × ℕ) : 0 ≤ score m d x y a c r s := by
  unfold score
  split
  · exact mul_nonneg (Nat.cast_nonneg _) (fejer_nonneg _ _)
  · exact le_rfl

/-- Exact identity before the application of any norm inequalities. -/
theorem spectral_identity (m d : ℕ) (S : Finset ι) (T : Finset κ) (P : Finset ℕ)
    (x : ι → ℝ) (y : κ → ℝ) (a : ι → ZMod b) (c : κ → ZMod b)
    (hc : ∀ j ∈ T, IsUnit (c j)) :
    (∑ χ : DirichletCharacter ℂ b, ∑ z ∈ grid m,
      pairSum S P x a χ d (time z) * conj (pairSum T P y c χ d (time z))) =
      ((∑ r ∈ S ×ˢ P, ∑ s ∈ T ×ˢ P, score m d x y a c r s : ℝ) : ℂ) := by
  simp_rw [pairSum, grid_series, Complex.ofReal_sum]
  rw [sum_comm]
  refine sum_congr rfl fun r _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun s hs => ?_
  simp only [pairWeight]
  rw [← sum_mul, sum_residue_product d (hc s.1 (mem_product.mp hs).1)]
  unfold score
  split_ifs <;> simp

variable {S : Finset ι} {T : Finset κ} {P : Finset ℕ}
  {x : ι → ℝ} {y : κ → ℝ} {a : ι → ZMod b} {c : κ → ZMod b}
  {Y Q ε M : ℝ} {m : ℕ}

omit [NeZero b] in
theorem incidence_le_score (d : ℕ) (a : ι → ZMod b) (c : κ → ZMod b)
    (hQ : 0 < Q) (hY : 0 < Y) (hm : (m : ℝ) * ε ≤ 2 * Y)
    (hS : Configuration S x Y M) (hT : Configuration T y Y M)
    (hP : ∀ p ∈ P, Q ≤ (p : ℝ)) :
    ((incidences S T P x y a c d Q ε).card : ℝ) * (b.totient * (m : ℝ) ^ 2) ≤
      4 * ∑ r ∈ S ×ˢ P, ∑ s ∈ T ×ˢ P, score m d x y a c r s := by
  rw [← nsmul_eq_mul, ← sum_const, incidences, sum_filter, sum_product, mul_sum]
  refine sum_le_sum fun r hr => ?_
  rw [mul_sum]
  refine sum_le_sum fun s hs => ?_
  dsimp only
  split_ifs with h
  · obtain ⟨hi, hp⟩ := mem_product.mp hr
    obtain ⟨hj, hq⟩ := mem_product.mp hs
    rw [score, ite_eq_left h.1]
    have hk := kernel_large_on_edge hQ hY hm (hS.scale _ hi).1 (hT.scale _ hj).1
      (hP _ hp) (hP _ hq) h.2
    unfold pairLog
    rw [mul_left_comm (4 : ℝ)]
    exact mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg _)
  · exact mul_nonneg (by norm_num) (score_nonneg _ _ _ _ _ _ _ _)

/-- The count is controlled by a finite sum over characters and pairs of frequencies. -/
theorem incidence_le_spectrum (d : ℕ) (a : ι → ZMod b)
    (hc : ∀ j ∈ T, IsUnit (c j)) (hQ : 0 < Q) (hY : 0 < Y)
    (hm : (m : ℝ) * ε ≤ 2 * Y) (hS : Configuration S x Y M) (hT : Configuration T y Y M)
    (hP : ∀ p ∈ P, Q ≤ (p : ℝ)) :
    ((incidences S T P x y a c d Q ε).card : ℝ) * (b.totient * (m : ℝ) ^ 2) ≤
      4 * ∑ χ : DirichletCharacter ℂ b, ∑ z ∈ grid m,
        ‖labelSum S x a χ (time z)‖ * ‖labelSum T y c χ (time z)‖ *
          ‖primeSum P (χ ^ d)⁻¹ (time z)‖ ^ 2 := by
  have hp0 : ∀ p ∈ P, p ≠ 0 := fun p hp => by
    have : (0 : ℝ) < p := hQ.trans_le (hP p hp)
    exact_mod_cast this.ne'
  refine (incidence_le_score d a c hQ hY hm hS hT hP).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs, ← Complex.norm_real, ← spectral_identity m d S T P x y a c hc]
  refine norm_sum_le_of_le _ fun χ _ => norm_sum_le_of_le _ fun z _ => ?_
  exact (norm_pair_product S T hp0 x y a c χ d (time z)).le

end Chowla.PrimeTwist.Spectrum
end

-- Chowla.PrimeTwist.SpectralBound
/-!
# Bounding the spectral side of the edge count

The secondary term uses the mean square on the difference grid.
The principal term uses the elementary sum of a quadratic tail.
Its multiplicity is the number of characters killed by the given power.
-/

noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt Classical

namespace Chowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

variable {b : ℕ} [NeZero b] {ι κ : Type*} {S : Finset ι} {T : Finset κ} {P : Finset ℕ}
  {x : ι → ℝ} {y : κ → ℝ} {Y M E : ℝ} {m : ℕ}

/-- Number of Dirichlet characters mod \(b\) whose \(d\)-th power is principal. -/
def rootCount (b d : ℕ) : ℕ :=
  Nat.card {χ : DirichletCharacter ℂ b // χ ^ d = 1}

theorem rootCount_eq_filter (b d : ℕ) [NeZero b] :
    rootCount b d = ((univ : Finset (DirichletCharacter ℂ b)).filter (fun χ => χ ^ d = 1)).card := by
  rw [rootCount, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- Prime polynomial estimate required on a finite grid. -/
def PrimeBound (b m : ℕ) [NeZero b] (P : Finset ℕ) (E : ℝ) : Prop :=
  ∀ (χ : DirichletCharacter ℂ b) (z : ℕ × ℕ), z ∈ grid m →
    ‖primeSum P χ (time z)‖ ≤
      (if χ = 1 then 96 * (P.card : ℝ) / (1 + |time z|) else 0) + E

/-- Coefficient of the quadratic tail. -/
def principalCoeff (P : Finset ℕ) (d : ℕ) (χ : DirichletCharacter ℂ b) : ℝ :=
  if χ ^ d = 1 then 18432 * (P.card : ℝ) ^ 2 else 0

theorem principalCoeff_nonneg (P : Finset ℕ) (d : ℕ) (χ : DirichletCharacter ℂ b) :
    0 ≤ principalCoeff P d χ := by unfold principalCoeff; split <;> positivity

theorem principalCoeff_sum (b : ℕ) [NeZero b] (P : Finset ℕ) (d : ℕ) :
    ∑ χ : DirichletCharacter ℂ b, principalCoeff P d χ =
      (rootCount b d : ℝ) * (18432 * (P.card : ℝ) ^ 2) := by
  simp only [principalCoeff, rootCount_eq_filter, ← sum_filter, sum_const, nsmul_eq_mul]

theorem PrimeBound.squared (h : PrimeBound b m P E) (χ : DirichletCharacter ℂ b)
    (d : ℕ) {z : ℕ × ℕ} (hz : z ∈ grid m) :
    ‖primeSum P (χ ^ d)⁻¹ (time z)‖ ^ 2 ≤
      2 * E ^ 2 + principalCoeff P d χ * tailWeight (time z) := by
  have hbase := h (χ ^ d)⁻¹ z hz
  refine (pow_le_pow_left₀ (norm_nonneg _) hbase 2).trans ?_
  by_cases hχ : χ ^ d = 1
  · simp only [inv_eq_one, hχ, ite_true, principalCoeff, tailWeight]
    calc
      _ ≤ 2 * E ^ 2 + 2 * (96 * (P.card : ℝ) / (1 + |time z|)) ^ 2 := by
        nlinarith [sq_nonneg (E - 96 * (P.card : ℝ) / (1 + |time z|))]
      _ = _ := by rw [div_pow]; ring
  · simp only [inv_eq_one, hχ, ite_false, principalCoeff, zero_add, zero_mul, add_zero]
    nlinarith [sq_nonneg E]

theorem character_bound (hY : 0 < Y) (hm : Y ≤ (m : ℝ))
    (hS : Configuration S x Y M) (hT : Configuration T y Y M)
    (a : ι → ZMod b) (c : κ → ZMod b) (d : ℕ) (h : PrimeBound b m P E)
    (χ : DirichletCharacter ℂ b) :
    ∑ z ∈ grid m, ‖labelSum S x a χ (time z)‖ * ‖labelSum T y c χ (time z)‖ *
      ‖primeSum P (χ ^ d)⁻¹ (time z)‖ ^ 2 ≤
        2 * E ^ 2 * (((5121 * (m : ℝ)) ^ 2 * (4 * M)) * Real.sqrt ((S.card : ℝ) * T.card)) +
        principalCoeff P d χ * ((S.card : ℝ) * T.card * (131072 * (m : ℝ))) := by
  have hc := principalCoeff_nonneg P d χ
  have hw : ∀ i ∈ S, ‖(χ ∘ a) i‖ ≤ 1 := fun _ _ => χ.norm_le_one _
  have hv : ∀ j ∈ T, ‖(χ ∘ c) j‖ ≤ 1 := fun _ _ => χ.norm_le_one _
  let F := fun z => ‖labelSum S x a χ (time z)‖ * ‖labelSum T y c χ (time z)‖
  have hF : ∀ z, F z ≤ (S.card : ℝ) * T.card := fun z =>
    mul_le_mul (norm_series_le hw _ _) (norm_series_le hv _ _) (norm_nonneg _) (Nat.cast_nonneg _)
  calc
    _ ≤ ∑ z ∈ grid m, (2 * E ^ 2 * F z +
        principalCoeff P d χ * (((S.card : ℝ) * T.card) * tailWeight (time z))) := by
      refine sum_le_sum fun z hz => ?_
      refine (mul_le_mul_of_nonneg_left (h.squared χ d hz) (by positivity)).trans ?_
      rw [mul_add, mul_comm _ (2 * E ^ 2), mul_left_comm _ (principalCoeff P d χ)]
      exact add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hF z) (tailWeight_nonneg _)) hc)
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum]
      exact add_le_add (mul_le_mul_of_nonneg_left (mean_product hY hm hS hT hw hv) (by positivity))
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (grid_tail m) (by positivity)) hc)

theorem spectrum_bound (hY : 0 < Y) (hm : Y ≤ (m : ℝ))
    (hS : Configuration S x Y M) (hT : Configuration T y Y M)
    (a : ι → ZMod b) (c : κ → ZMod b) (d : ℕ) (h : PrimeBound b m P E) :
    ∑ χ : DirichletCharacter ℂ b, ∑ z ∈ grid m,
        ‖labelSum S x a χ (time z)‖ * ‖labelSum T y c χ (time z)‖ *
          ‖primeSum P (χ ^ d)⁻¹ (time z)‖ ^ 2 ≤
      b.totient * (2 * E ^ 2 * (((5121 * (m : ℝ)) ^ 2 * (4 * M)) *
          Real.sqrt ((S.card : ℝ) * T.card))) +
      ((rootCount b d : ℝ) * (18432 * (P.card : ℝ) ^ 2)) *
        ((S.card : ℝ) * T.card * (131072 * (m : ℝ))) := by
  refine (sum_le_sum fun χ _ => character_bound hY hm hS hT a c d h χ).trans ?_
  rw [sum_add_distrib, sum_const, card_univ, ErdosGRH.card_dirichletCharacter, nsmul_eq_mul,
    ← sum_mul, principalCoeff_sum]

end Chowla.PrimeTwist.Spectrum
end

-- Chowla.PrimeTwist.PowerRoots
/-!
# Counting characters whose powers are principal

The character group is abstractly isomorphic to the unit group. Coprime
moduli give independent factors. At odd prime powers the group is cyclic.
At powers of two the element five generates a subgroup of index two.
-/

noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt Classical

namespace Chowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

/-- Size of the kernel of the power endomorphism. -/
def powerRoots (G : Type*) [CommGroup G] (d : ℕ) : ℕ := Nat.card {g : G // g ^ d = 1}

theorem powerRoots_eq_filter (G : Type*) [CommGroup G] [Fintype G] [DecidableEq G] (d : ℕ) :
    powerRoots G d = ((univ : Finset G).filter (fun g => g ^ d = 1)).card := by
  rw [powerRoots, Nat.card_eq_fintype_card, Fintype.card_subtype]

theorem powerRoots_equiv {G H : Type*} [CommGroup G] [CommGroup H] (e : G ≃* H) (d : ℕ) :
    powerRoots G d = powerRoots H d := by
  refine Nat.card_congr (Equiv.subtypeEquiv e.toEquiv ?_)
  intro g
  change g ^ d = 1 ↔ (e g) ^ d = 1
  rw [← map_pow]
  simpa only [map_one] using (e.injective.eq_iff : e (g ^ d) = e 1 ↔ g ^ d = 1).symm

theorem powerRoots_prod (G H : Type*) [CommGroup G] [CommGroup H] (d : ℕ) :
    powerRoots (G × H) d = powerRoots G d * powerRoots H d := by
  unfold powerRoots
  rw [← Nat.card_prod]
  refine Nat.card_congr
    { toFun := fun x => (⟨x.1.1, congrArg Prod.fst x.2⟩, ⟨x.1.2, congrArg Prod.snd x.2⟩)
      invFun := fun x => ⟨(x.1.1, x.2.1), Prod.ext x.1.2 x.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

theorem powerRoots_card_order {G : Type*} [CommGroup G] [Finite G] {d : ℕ} (hd : 0 < d) (g : G) :
    powerRoots G d * orderOf g ≤ Nat.card G * d := by
  let f : G →* G := powMonoidHom d
  let y : f.range := ⟨f g, ⟨g, rfl⟩⟩
  have hy : g ^ (d * orderOf y) = 1 := by
    rw [pow_mul]
    exact congrArg (fun a : f.range => (a : G)) (pow_orderOf_eq_one y)
  have ho : orderOf g ≤ d * Nat.card f.range :=
    (orderOf_le_of_pow_eq_one (mul_pos hd (orderOf_pos y)) hy).trans
      (Nat.mul_le_mul_left d (orderOf_le_card (x := y)))
  calc
    _ ≤ powerRoots G d * (d * Nat.card f.range) := Nat.mul_le_mul_left _ ho
    _ = (Nat.card f.ker * Nat.card f.range) * d := by
      change Nat.card f.ker * _ = _
      ring
    _ = _ := by rw [Subgroup.card_ker_mul_card_range]

theorem rootCount_units (b d : ℕ) [NeZero b] :
    rootCount b d = powerRoots (ZMod b)ˣ d := by
  exact powerRoots_equiv (DirichletCharacter.mulEquiv_units ℂ b).some d

theorem rootCount_mul {m n : ℕ} [NeZero m] [NeZero n] (h : Nat.Coprime m n) (d : ℕ) :
    rootCount (m * n) d = rootCount m d * rootCount n d := by
  let e := (Units.mapEquiv (ZMod.chineseRemainder h).toMulEquiv).trans .prodUnits
  rw [rootCount_units, rootCount_units, rootCount_units, powerRoots_equiv e, powerRoots_prod]

theorem rootCount_one (d : ℕ) : rootCount 1 d = 1 := by
  have hu : (univ : Finset (DirichletCharacter ℂ 1)).card = 1 := by
    rw [card_univ, ErdosGRH.card_dirichletCharacter, Nat.totient_one]
  obtain ⟨χ, hχ⟩ := card_eq_one.mp hu
  have hχ₁ : (1 : DirichletCharacter ℂ 1) = χ := by
    have hmem := mem_univ (1 : DirichletCharacter ℂ 1)
    rwa [hχ, mem_singleton] at hmem
  rw [rootCount_eq_filter, hχ, ← hχ₁, filter_singleton]
  simp

theorem rootCount_cyclic (b d : ℕ) [NeZero b] [IsCyclic (ZMod b)ˣ] (hd : 0 < d) :
    rootCount b d ≤ d := by
  rw [rootCount_units, powerRoots_eq_filter]
  exact IsCyclic.card_pow_eq_one_le hd

theorem rootCount_two_pow (k d : ℕ) (hd : 0 < d) : rootCount (2 ^ k) d ≤ 2 * d := by
  rcases k with _ | _ | k
  · simp [rootCount_one]; omega
  · have : IsCyclic (ZMod (2 ^ 1))ˣ := (ZMod.isCyclic_units_two_pow_iff 1).mpr (by decide)
    exact (rootCount_cyclic (2 ^ 1) d hd).trans (by omega)
  let g := ZMod.unitOfCoprime 5 (Nat.Coprime.pow_right (k + 2) (by decide : Nat.Coprime 5 2))
  have hg : orderOf g = 2 ^ k := by
    rw [← orderOf_units]
    unfold g
    rw [ZMod.coe_unitOfCoprime]
    norm_num only [Nat.cast_ofNat]
    exact ZMod.orderOf_five k
  have hcard := powerRoots_card_order hd g
  rw [hg, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
    Nat.totient_prime_pow_succ Nat.prime_two (k + 1), pow_succ, show 2 - 1 = (1 : ℕ) by rfl, mul_one] at hcard
  rw [rootCount_units]
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 2 ^ k by positivity)
  exact hcard.trans (le_of_eq (by ring))

theorem rootCount_prime_pow {p : ℕ} (hp : p.Prime) (k d : ℕ) (hd : 0 < d) :
    rootCount (p ^ k) d ≤ 2 * d := by
  by_cases h : p = 2
  · subst p
    exact rootCount_two_pow k d hd
  have : NeZero p := ⟨hp.ne_zero⟩
  have : IsCyclic (ZMod (p ^ k))ˣ := ZMod.isCyclic_units_of_prime_pow p hp h k
  exact (rootCount_cyclic _ d hd).trans (by omega)

end Chowla.PrimeTwist.Spectrum
end

-- Chowla.PrimeTwist.QuadraticGrid
/-!
# The grid estimate with arbitrary signed coefficients

Taking the real part identifies the square of an exponential sum with
a quadratic form. A symmetric positive majorant and the unit interval
bound give a Schur estimate for all real coefficients.
-/

noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt Classical

namespace Chowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

variable {ι : Type*} {S : Finset ι} {x : ι → ℝ} {m : ℕ} {Y M : ℝ}

/-- Grid synthesis with real weights. -/
def gramKernel (m : ℕ) (x : ι → ℝ) (W : ℕ × ℕ → ℝ) (i j : ι) : ℝ :=
  ∑ z ∈ grid m, W z * (osc (time z) (Real.log (x i) - Real.log (x j))).re

/-- Energy of the Fourier transform at a single frequency. -/
def energy (S : Finset ι) (x f : ι → ℝ) (z : ℕ × ℕ) : ℝ :=
  ‖series S (fun i => (f i : ℂ)) (Real.log ∘ x) (time z)‖ ^ 2

theorem energy_nonneg (S : Finset ι) (x f : ι → ℝ) (z : ℕ × ℕ) :
    0 ≤ energy S x f z := sq_nonneg _

theorem energy_eq (S : Finset ι) (x f : ι → ℝ) (z : ℕ × ℕ) :
    energy S x f z =
      ∑ i ∈ S, ∑ j ∈ S, (osc (time z) (Real.log (x i) - Real.log (x j))).re * (f i * f j) := by
  have h := congrArg Complex.re (series_product S S (fun i => (f i : ℂ))
    (fun i => (f i : ℂ)) (Real.log ∘ x) (Real.log ∘ x) (time z))
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, ofReal_re] at h
  rw [energy, h]
  simp only [Complex.re_sum, conj_ofReal, Function.comp_apply, mul_re, mul_im,
    ofReal_re, ofReal_im, zero_mul, mul_zero, sub_zero, add_zero]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem gram_identity (S : Finset ι) (m : ℕ) (x f : ι → ℝ) (W : ℕ × ℕ → ℝ) :
    (∑ i ∈ S, ∑ j ∈ S, gramKernel m x W i j * (f i * f j)) =
      ∑ z ∈ grid m, W z * energy S x f z := by
  simp_rw [gramKernel, sum_mul, energy_eq, mul_sum]
  rw [sum_comm (s := grid m)]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun z _ => sum_congr rfl fun j _ => mul_assoc _ _ _

theorem sum_energy_eq (S : Finset ι) (m : ℕ) (x f : ι → ℝ) :
    ∑ z ∈ grid m, energy S x f z =
      ∑ i ∈ S, ∑ j ∈ S, fejer m (Real.log (x i) - Real.log (x j)) * (f i * f j) := by
  have h := gram_identity S m x f (fun _ => 1)
  simp only [one_mul, gramKernel, ← Complex.re_sum, grid_sum_osc, ofReal_re] at h
  exact h.symm

theorem schur_form (S : Finset ι) (K H : ι → ι → ℝ) (f : ι → ℝ) {B : ℝ}
    (hK : ∀ i ∈ S, ∀ j ∈ S, 0 ≤ K i j ∧ K i j ≤ H i j)
    (hsym : ∀ i j, H j i = H i j)
    (hrow : ∀ i ∈ S, ∑ j ∈ S, H i j ≤ B) :
    ∑ i ∈ S, ∑ j ∈ S, K i j * (f i * f j) ≤ B * ∑ i ∈ S, f i ^ 2 := by
  have hA : ∑ i ∈ S, ∑ j ∈ S, H i j * f i ^ 2 ≤ B * ∑ i ∈ S, f i ^ 2 := by
    rw [mul_sum]
    refine sum_le_sum fun i hi => ?_
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (hrow i hi) (sq_nonneg _)
  apply le_of_mul_le_mul_left _ (by norm_num : (0 : ℝ) < 2)
  calc
    _ ≤ ∑ i ∈ S, ∑ j ∈ S, (H i j * f i ^ 2 + H j i * f j ^ 2) := by
      rw [mul_sum]
      refine sum_le_sum fun i hi => ?_
      rw [mul_sum]
      refine sum_le_sum fun j hj => ?_
      rw [hsym i j]
      obtain ⟨h₀, h₁⟩ := hK i hi j hj
      nlinarith [mul_nonneg h₀ (sq_nonneg (f i - f j)),
        mul_le_mul_of_nonneg_right h₁ (sq_nonneg (f i)),
        mul_le_mul_of_nonneg_right h₁ (sq_nonneg (f j))]
    _ ≤ _ := by
      simp only [sum_add_distrib]
      rw [two_mul]
      exact add_le_add hA (sum_comm.trans_le hA)

theorem sum_energy_le (hY : 0 < Y) (hm : Y ≤ (m : ℝ)) (hS : Configuration S x Y M)
    (f : ι → ℝ) :
    ∑ z ∈ grid m, energy S x f z ≤
      ((5121 * (m : ℝ)) ^ 2 * (4 * M)) * ∑ i ∈ S, f i ^ 2 := by
  rw [sum_energy_eq]
  refine schur_form S _ (fun i j => (5121 * (m : ℝ)) ^ 2 * tailWeight (x i - x j)) f
    (fun i hi j hj => ⟨fejer_nonneg _ _,
      kernel_decay_on_scale hY hm (hS.scale i hi) (hS.scale j hj)⟩) ?_ ?_
  · intro i j
    dsimp only [tailWeight]
    rw [abs_sub_comm]
  · intro i hi
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (hS.density.sum_tail (x i)) (by positivity)

end Chowla.PrimeTwist.Spectrum
end

-- Chowla.PrimeTwist.RootLoss
/-!
# The root-count loss in the expansion bound

Every prime power contributes at most twice the fixed power to the
root count. Its totient is at least half the modulus. Only primes
below the fixed threshold `(4d)^2` need an extra constant.
-/

noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt Classical

namespace Chowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

/-- Fixed loss for the small prime factors. -/
def rootLoss (d : ℕ) : ℝ := (4 * (d : ℝ)) ^ ((4 * d) ^ 2)

def smallCount (d b : ℕ) : ℕ := (b.primeFactors.filter (fun p => p < (4 * d) ^ 2)).card

theorem smallCount_le (d b : ℕ) : smallCount d b ≤ (4 * d) ^ 2 := by
  have hsub : b.primeFactors.filter (fun p => p < (4 * d) ^ 2) ⊆ range ((4 * d) ^ 2) :=
    fun _ hp => mem_range.mpr (mem_filter.mp hp).2
  simpa only [smallCount, card_range] using card_le_card hsub

theorem smallCount_mul (d : ℕ) {b n : ℕ} (h : Nat.Coprime b n) :
    smallCount d (b * n) = smallCount d b + smallCount d n := by
  unfold smallCount
  rw [h.primeFactors_mul, filter_union,
    card_union_of_disjoint (Disjoint.mono (filter_subset _ _) (filter_subset _ _)
      h.disjoint_primeFactors)]

theorem two_totient_prime_pow {p k : ℕ} (hp : p.Prime) (hk : 0 < k) :
    p ^ k ≤ 2 * (p ^ k).totient := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [Nat.totient_prime_pow_succ hp, pow_succ, mul_left_comm]
  have hp₂ := hp.two_le
  exact Nat.mul_le_mul_left _ (by omega)

theorem rootCount_prime_pow_sqrt {p k d : ℕ} (hp : p.Prime) (hk : 0 < k) (hd : 0 < d) :
    (rootCount (p ^ k) d : ℝ) * Real.sqrt (p ^ k : ℕ) ≤
      (4 * (d : ℝ)) ^ smallCount d (p ^ k) * (p ^ k).totient := by
  have hK : (rootCount (p ^ k) d : ℝ) ≤ 2 * (d : ℝ) :=
    by exact_mod_cast rootCount_prime_pow hp k d hd
  have hφ : ((p ^ k : ℕ) : ℝ) ≤ 2 * ((p ^ k).totient : ℝ) :=
    by exact_mod_cast two_totient_prime_pow hp hk
  have h₁ : 1 ≤ ((p ^ k : ℕ) : ℝ) :=
    by exact_mod_cast (show 1 ≤ p ^ k from Nat.one_le_pow k p hp.pos)
  refine (mul_le_mul_of_nonneg_right hK (Real.sqrt_nonneg _)).trans ?_
  rw [smallCount, Nat.primeFactors_prime_pow hk.ne' hp]
  by_cases h : p < (4 * d) ^ 2
  · simp only [filter_singleton, h, ite_true, card_singleton, pow_one]
    have hs := Real.sqrt_le_self_iff.mpr (Or.inr h₁)
    nlinarith [mul_le_mul_of_nonneg_left (hs.trans hφ) (Nat.cast_nonneg (α := ℝ) d)]
  · simp only [filter_singleton, h, ite_false, card_empty, pow_zero, one_mul]
    have h₀ : (4 * d) ^ 2 ≤ p ^ k := (le_of_not_gt h).trans (Nat.le_self_pow hk.ne' p)
    have hs : 4 * (d : ℝ) ≤ Real.sqrt (p ^ k : ℕ) :=
      Real.le_sqrt_of_sq_le (by exact_mod_cast h₀)
    have hs₂ := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) (p ^ k))
    nlinarith [mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg (p ^ k : ℕ))]

theorem rootCount_sqrt_aux {d : ℕ} (hd : 0 < d) (b : ℕ) :
    (rootCount b d : ℝ) * Real.sqrt b ≤
      (4 * (d : ℝ)) ^ smallCount d b * b.totient := by
  induction b using Nat.recOnPosPrimePosCoprime with
  | zero => simp
  | one => simp [smallCount, rootCount_one]
  | prime_pow p k hp hk => exact rootCount_prime_pow_sqrt hp hk hd
  | coprime b n hb hn h ihb ihn =>
    have : NeZero b := ⟨by omega⟩
    have : NeZero n := ⟨by omega⟩
    rw [rootCount_mul h, smallCount_mul d h, Nat.totient_mul h, Nat.cast_mul, Nat.cast_mul,
      Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _), pow_add]
    rw [mul_mul_mul_comm (rootCount b d : ℝ),
      mul_mul_mul_comm ((4 * (d : ℝ)) ^ smallCount d b)]
    exact mul_le_mul ihb ihn (by positivity) (by positivity)

theorem rootCount_sqrt {d : ℕ} (hd : 0 < d) (b : ℕ) :
    (rootCount b d : ℝ) * Real.sqrt b ≤ rootLoss d * b.totient := by
  have hd₁ : (1 : ℝ) ≤ d := by exact_mod_cast hd
  exact (rootCount_sqrt_aux hd b).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by linarith) (smallCount_le d b)) (by positivity))

/-- A modulus saving uniform in the modulus with an explicit constant depending only on d. -/
theorem rootCount_ratio {d : ℕ} (hd : 0 < d) (b : ℕ) [NeZero b] :
    (rootCount b d : ℝ) / b.totient ≤ rootLoss d / Real.sqrt b := by
  have hφ : 0 < (b.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos b)
  have hb : 0 < (b : ℝ) := by exact_mod_cast NeZero.pos b
  exact (div_le_div_iff₀ hφ (by positivity)).mpr (rootCount_sqrt hd b)

end Chowla.PrimeTwist.Spectrum
end

-- Chowla.PrimeTwist.Primitive
/-!
# The main term from translating the simple pole

A unit difference of the integrated pole primitive is a kernel value minus
a constant. Its norm decays at least as fast as the inverse frequency.
-/

noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt Classical

namespace Chowla.PrimeTwist
open ErdosGRH

/-- The contribution of the pole at `z+1` to the integrated sum. -/
def polePrimitive (y : ℝ) (z : ℂ) : ℂ :=
  ((y : ℂ) ^ (z + 1 + 1) - 1) / ((z + 1) * (z + 1 + 1)) - ((y : ℂ) - 1) / (z + 1)

theorem polePrimitive_eq_integral {y : ℝ} (hy : 1 ≤ y) {z : ℂ} (hz : z.re = 0) :
    (∫ u : ℝ in Set.Ioi 1, ((max (y - u) 0 : ℝ) : ℂ) * (u : ℂ) ^ z) =
      polePrimitive y z := by
  have hcut : ∀ u ∈ Set.Ioi (1 : ℝ) \ Set.Ioc 1 y,
      ((max (y - u) 0 : ℝ) : ℂ) * (u : ℂ) ^ z = 0 := by
    intro u hu
    have hyu : y < u := lt_of_not_ge (fun h => hu.2 ⟨hu.1, h⟩)
    rw [max_eq_right (sub_nonpos.mpr hyu.le), ofReal_zero, zero_mul]
  have heq : ∀ u ∈ Set.Ioc (1 : ℝ) y, ((max (y - u) 0 : ℝ) : ℂ) * (u : ℂ) ^ z =
      (y : ℂ) * (u : ℂ) ^ z - (u : ℂ) ^ (z + 1) := by
    intro u hu
    have hu0 : 0 < u := one_pos.trans hu.1
    rw [max_eq_left (sub_nonneg.mpr hu.2), ofReal_sub,
      cpow_add _ _ (ofReal_ne_zero.mpr hu0.ne'), cpow_one]
    ring
  have hz₁ : -1 < z.re := by simp [hz]
  have hz₂ : -1 < (z + 1).re := by simp [hz]
  have h₁ : z + 1 ≠ 0 := ne_zero_of_re_pos (by simp [hz])
  have h₂ : z + 1 + 1 ≠ 0 := ne_zero_of_re_pos (by simp [hz])
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
        Set.Ioc_subset_Ioi_self hcut, setIntegral_congr_fun measurableSet_Ioc heq,
      ← intervalIntegral.integral_of_le hy, intervalIntegral.integral_sub
        ((intervalIntegral.intervalIntegrable_cpow' hz₁).const_mul _)
        (intervalIntegral.intervalIntegrable_cpow' hz₂),
      intervalIntegral.integral_const_mul, integral_cpow (Or.inl hz₁),
      integral_cpow (Or.inl hz₂), ofReal_one, one_cpow, one_cpow, polePrimitive,
      cpow_add (z + 1) 1 (ofReal_ne_zero.mpr (by linarith : y ≠ 0)), cpow_one]
  field_simp
  ring

theorem polePrimitive_diff {z : ℂ} (hz : z.re = 0) (x h : ℝ) (hh : 0 < h) :
    (1 / (h : ℂ)) * (polePrimitive (x + h) z - polePrimitive x z) =
      kernel x h (z + 1) - 1 / (z + 1) := by
  have h₁ : z + 1 ≠ 0 := ne_zero_of_re_pos (by simp [hz])
  have h₂ : z + 1 + 1 ≠ 0 := ne_zero_of_re_pos (by simp [hz])
  have h₃ : (h : ℂ) ≠ 0 := ofReal_ne_zero.mpr hh.ne'
  unfold polePrimitive kernel
  push_cast
  field_simp
  ring

theorem norm_pole_term {x h : ℝ} (hx : 0 < x) (hh : 0 < h) (u : ℝ) :
    ‖kernel x h ((u : ℂ) * I + 1) - 1 / ((u : ℂ) * I + 1)‖ ≤
      2 * (x + h + 1) / (1 + |u|) := by
  have hre : ((u : ℂ) * I + 1).re = 1 := by simp
  have him : ((u : ℂ) * I + 1).im = u := by simp
  have ha := Complex.abs_re_le_norm ((u : ℂ) * I + 1)
  have hb := Complex.abs_im_le_norm ((u : ℂ) * I + 1)
  rw [hre, abs_one] at ha
  rw [him] at hb
  have hK := norm_kernel_le hx hh (s := (u : ℂ) * I + 1) (by simp)
  rw [hre, Real.rpow_one] at hK
  refine (norm_sub_le _ _).trans ?_
  rw [norm_div, norm_one]
  refine (add_le_add hK le_rfl).trans ?_
  rw [← add_div]
  have hp : 0 < ‖(u : ℂ) * I + 1‖ := zero_lt_one.trans_le ha
  rw [div_le_div_iff₀ hp (by positivity)]
  calc
    _ ≤ (x + h + 1) * (2 * ‖(u : ℂ) * I + 1‖) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = _ := by ring

end Chowla.PrimeTwist
end

-- Chowla.PrimeTwist.Pole
/-
Copyright 2026 Rahil Banthia. Apache License 2.0. See ErdosGRH/NOTICE.
Adapted from anotb/grh-bridge-lean, revision ab0e8163e21bc233c03754a61094256d8d1bb962.
Modified to handle arbitrary real frequencies and the displaced simple pole.
-/

/-!
# The translated pole in Perron's formula

Fubini separates the integral over the positive half-ray from the usual
Perron kernel, as in the untwisted case. The new factor has modulus one.
-/

noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt Classical

namespace Chowla.PrimeTwist
open ErdosGRH

theorem shifted_sub_one_mul_ne_zero {z : ℂ} (hz : z.re = 0) {σ t : ℝ} (hσ : 1 < σ) :
    ((σ : ℂ) + t * I - z - 1) * ((σ : ℂ) + t * I) * ((σ : ℂ) + t * I + 1) ≠ 0 := by
  rw [mul_assoc]
  refine mul_ne_zero ?_ (mul_add_one_ne_zero (by linarith))
  exact ne_zero_of_re_pos (by simp [hz]; linarith)

/-- The pole-term integrand is integrable on `re s = σ > 1`. -/
theorem integrable_shifted_main_term {z : ℂ} (hz : z.re = 0) {y σ : ℝ} (hy : 0 < y) (hσ : 2 ≤ σ) :
    Integrable (fun t : ℝ ↦ (y : ℂ) ^ ((σ : ℂ) + t * I + 1) /
      (((σ : ℂ) + t * I - z - 1) * ((σ : ℂ) + t * I) * ((σ : ℂ) + t * I + 1))) := by
  have hσ0 : 0 < σ := by linarith
  have hy0 : (y : ℂ) ≠ 0 := ofReal_ne_zero.2 hy.ne'
  refine ((integrable_inv_norm_mul hσ0).const_mul (y ^ (σ + 1))).mono' ?_ ?_
  · exact ((by fun_prop : Continuous fun t : ℝ ↦ (σ : ℂ) + t * I + 1).const_cpow
      (Or.inl hy0)).div (by fun_prop) (fun t ↦ shifted_sub_one_mul_ne_zero hz (by linarith))
      |>.aestronglyMeasurable
  · refine Filter.Eventually.of_forall (fun t ↦ ?_)
    rw [norm_div, norm_cpow_line hy, mul_assoc, norm_mul]
    have h1 : 1 ≤ ‖(σ : ℂ) + t * I - z - 1‖ := by
      refine le_trans ?_ (Complex.abs_re_le_norm _)
      simp only [sub_re, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
        sub_self, add_zero, hz, sub_zero, one_re]
      exact (show 1 ≤ σ - 1 by linarith).trans (le_abs_self _)
    have hpos : 0 < ‖((σ : ℂ) + t * I) * ((σ : ℂ) + t * I + 1)‖ :=
      norm_pos_iff.2 (mul_add_one_ne_zero hσ0)
    have hy1 : 0 < y ^ (σ + 1) := by positivity
    calc y ^ (σ + 1) / (‖(σ : ℂ) + t * I - z - 1‖ * ‖((σ : ℂ) + t * I) * ((σ : ℂ) + t * I + 1)‖)
        ≤ y ^ (σ + 1) / (1 * ‖((σ : ℂ) + t * I) * ((σ : ℂ) + t * I + 1)‖) := by
          gcongr
      _ = y ^ (σ + 1) * (1 / ‖((σ : ℂ) + t * I) * ((σ : ℂ) + t * I + 1)‖) := by ring

theorem shifted_main_term_integral_of_one_lt {z : ℂ} (hz : z.re = 0) {y σ : ℝ} (hy : 1 ≤ y) (hσ : 1 < σ) :
    (1 / (2 * Real.pi)) • ∫ t : ℝ, (y : ℂ) ^ ((σ : ℂ) + t * I + 1) /
        (((σ : ℂ) + t * I - z - 1) * ((σ : ℂ) + t * I) * ((σ : ℂ) + t * I + 1)) =
      polePrimitive y z := by
  have hσ0 : 0 < σ := by linarith
  have hy0 : 0 < y := by linarith
  set H : ℝ → ℝ → ℂ := fun t u ↦ (y : ℂ) ^ ((σ : ℂ) + t * I + 1) * (u : ℂ) ^ (-((σ : ℂ) + t * I - z)) /
    (((σ : ℂ) + t * I) * ((σ : ℂ) + t * I + 1)) with hH
  -- step 1: the pole factor as an integral
  have hstep1 : ∀ t : ℝ, (y : ℂ) ^ ((σ : ℂ) + t * I + 1) /
      (((σ : ℂ) + t * I - z - 1) * ((σ : ℂ) + t * I) * ((σ : ℂ) + t * I + 1)) =
      ∫ u : ℝ in Set.Ioi 1, H t u := by
    intro t
    have hre : 1 < ((σ : ℂ) + t * I - z).re := by simpa [hz] using hσ
    have h1 := one_div_sub_one_eq_integral hre
    have hfun : (fun u : ℝ ↦ H t u) = fun u : ℝ ↦ ((y : ℂ) ^ ((σ : ℂ) + t * I + 1) /
        (((σ : ℂ) + t * I) * ((σ : ℂ) + t * I + 1))) * (u : ℂ) ^ (-((σ : ℂ) + t * I - z)) := by
      ext u
      simp only [H]
      ring
    rw [hfun, integral_const_mul, ← h1]
    have hne := shifted_sub_one_mul_ne_zero hz (t := t) hσ
    have hne1 : (σ : ℂ) + t * I - z - 1 ≠ 0 := by
      intro h; apply hne; rw [h]; ring
    have hne2 := mul_add_one_ne_zero (t := t) hσ0
    field_simp
  -- step 2: Fubini
  have hmeas : Measurable (Function.uncurry H) := by
    simp only [H, Function.uncurry_def]
    fun_prop
  have hint : Integrable (Function.uncurry H) (volume.prod (volume.restrict (Set.Ioi 1))) := by
    have hg := (integrable_inv_norm_mul hσ0).const_mul (y ^ (σ + 1))
    have hu : IntegrableOn (fun u : ℝ ↦ u ^ (-σ)) (Set.Ioi 1) :=
      integrableOn_Ioi_rpow_of_lt (by linarith) one_pos
    refine (hg.mul_prod hu).mono' hmeas.aestronglyMeasurable ?_
    rw [Measure.ae_prod_iff_ae_ae]
    · refine Filter.Eventually.of_forall (fun t ↦ ?_)
      refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall (fun u hu ↦ ?_))
      have hu0 : 0 < u := lt_trans one_pos hu
      simp only [Function.uncurry_apply_pair, H]
      rw [norm_div, norm_mul, norm_cpow_line hy0, Complex.norm_cpow_eq_rpow_re_of_pos hu0]
      simp only [neg_re, sub_re, hz, sub_zero, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
        sub_self, add_zero]
      ring_nf
      exact le_rfl
    · exact (measurableSet_le (by fun_prop) (by fun_prop))
  have hswap := integral_integral_swap hint
  -- step 3: the inner integral is the Perron kernel
  have hinner : ∀ u ∈ Set.Ioi (1 : ℝ), ∫ t : ℝ, H t u =
      ((2 * Real.pi : ℝ) : ℂ) * (((max (y - u) 0 : ℝ) : ℂ) * (u : ℂ) ^ z) := by
    intro u hu
    have hu0 : 0 < u := lt_trans one_pos hu
    have hG := perron_kernel_scaled hy0 hu0 hσ0
    rw [← hG, Complex.real_smul, ← mul_assoc, ← mul_assoc, ← ofReal_mul]
    have hpi : 2 * Real.pi * (1 / (2 * Real.pi)) = 1 := by field_simp
    rw [hpi, ofReal_one, one_mul, ← integral_mul_const]
    congr 1
    ext t
    simp only [H]
    rw [show -((σ : ℂ) + t * I - z) = -((σ : ℂ) + t * I) + z by ring,
      cpow_add _ _ (ofReal_ne_zero.mpr hu0.ne')]
    ring
  calc (1 / (2 * Real.pi)) • ∫ t : ℝ, (y : ℂ) ^ ((σ : ℂ) + t * I + 1) /
        (((σ : ℂ) + t * I - z - 1) * ((σ : ℂ) + t * I) * ((σ : ℂ) + t * I + 1))
      = (1 / (2 * Real.pi)) • ∫ t : ℝ, ∫ u : ℝ in Set.Ioi 1, H t u := by
        rw [integral_congr_ae (Filter.Eventually.of_forall hstep1)]
    _ = (1 / (2 * Real.pi)) • ∫ u : ℝ in Set.Ioi 1, ∫ t : ℝ, H t u := by rw [hswap]
    _ = (1 / (2 * Real.pi)) • ∫ u : ℝ in Set.Ioi 1,
          ((2 * Real.pi : ℝ) : ℂ) * (((max (y - u) 0 : ℝ) : ℂ) * (u : ℂ) ^ z) := by
        rw [setIntegral_congr_fun measurableSet_Ioi hinner]
    _ = polePrimitive y z := by
        rw [integral_const_mul, polePrimitive_eq_integral hy hz, Complex.real_smul,
          ← mul_assoc, ← ofReal_mul, one_div, inv_mul_cancel₀ (by positivity), ofReal_one, one_mul]

theorem shifted_main_term_integral {z : ℂ} (hz : z.re = 0) {y : ℝ} (hy : 1 ≤ y) :
    (1 / (2 * Real.pi)) • ∫ t : ℝ, (y : ℂ) ^ ((2 : ℂ) + t * I + 1) /
        (((2 : ℂ) + t * I - z - 1) * ((2 : ℂ) + t * I) * ((2 : ℂ) + t * I + 1)) =
      polePrimitive y z := by
  have h := shifted_main_term_integral_of_one_lt hz hy (σ := 2) one_lt_two
  simpa using h

/-- The translated pole gives the kernel evaluated at the new pole, up to a constant. -/
theorem shifted_main_term_kernel {z : ℂ} (hz : z.re = 0) {x h : ℝ} (hx : 1 ≤ x) (hh : 0 < h) :
    (1 / (2 * Real.pi)) • ∫ t : ℝ, kernel x h (2 + t * I) / ((2 : ℂ) + t * I - z - 1) =
      kernel x h (z + 1) - 1 / (z + 1) := by
  have hint : ∀ {y : ℝ}, 0 < y → Integrable (fun t : ℝ ↦ (y : ℂ) ^ ((2 : ℂ) + t * I + 1) /
      (((2 : ℂ) + t * I - z - 1) * ((2 : ℂ) + t * I) * ((2 : ℂ) + t * I + 1))) := by
    intro y hy
    have h := integrable_shifted_main_term hz hy (σ := 2) le_rfl
    simpa using h
  have hxh : 1 ≤ x + h := by linarith
  have hpt : ∀ t : ℝ, kernel x h (2 + t * I) / ((2 : ℂ) + t * I - z - 1) =
      (1 / (h : ℂ)) * ((((x + h : ℝ) : ℂ) ^ ((2 : ℂ) + t * I + 1) /
        (((2 : ℂ) + t * I - z - 1) * ((2 : ℂ) + t * I) * ((2 : ℂ) + t * I + 1))) -
        ((x : ℂ) ^ ((2 : ℂ) + t * I + 1) /
        (((2 : ℂ) + t * I - z - 1) * ((2 : ℂ) + t * I) * ((2 : ℂ) + t * I + 1)))) := by
    intro t
    have hne : ((2 : ℂ) + t * I - z - 1) * ((2 : ℂ) + t * I) * ((2 : ℂ) + t * I + 1) ≠ 0 := by
      have h := shifted_sub_one_mul_ne_zero hz (σ := 2) (t := t) one_lt_two
      simpa using h
    have hne1 : (2 : ℂ) + t * I - z - 1 ≠ 0 := by
      intro h0; apply hne; rw [h0]; ring
    have hne2 : (2 : ℂ) + t * I ≠ 0 := by
      intro h0; apply hne; rw [h0]; ring
    have hne3 : (2 : ℂ) + t * I + 1 ≠ 0 := by
      intro h0; apply hne; rw [h0]; ring
    have hh0 : (h : ℂ) ≠ 0 := ofReal_ne_zero.2 hh.ne'
    rw [kernel]
    field_simp
  rw [integral_congr_ae (Filter.Eventually.of_forall hpt), integral_const_mul,
    integral_sub (hint (by linarith)) (hint (by linarith)), ← mul_smul_comm, smul_sub,
    shifted_main_term_integral hz hxh, shifted_main_term_integral hz hx]
  exact polePrimitive_diff hz x h hh

end Chowla.PrimeTwist
end

-- Chowla.PrimeTwist.TwistedEngine
/-
Copyright 2026 Rahil Banthia. Apache License 2.0. See ErdosGRH/NOTICE.
Adapted from anotb/grh-bridge-lean, revision ab0e8163e21bc233c03754a61094256d8d1bb962.
Modified to handle arbitrary real frequencies and the displaced simple pole.
-/

/-!
# Effective uniform bounds for twisted truncated sums

Separate the translated pole on the initial line, shift the regular part
and bound the unsmoothed truncated sum by exact unit differencing.
-/

noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt Classical

namespace Chowla.PrimeTwist
open ErdosGRH

variable {a : ℕ → ℂ} {E : ℂ → ℂ} {ρ : ℂ} {M : ℝ}

theorem psi1_twist_diff_eq (hI : BridgeInput a E ρ M) (u : ℝ) {x h : ℝ} (hx : 1 ≤ x) (hh : 0 < h) :
    (psi1 (twist a u) (x + h) - psi1 (twist a u) x) / h =
      ρ * (kernel x h ((u : ℂ) * I + 1) - 1 / ((u : ℂ) * I + 1)) -
        (1 / (2 * Real.pi)) • ∫ t : ℝ, logDeriv E (2 + t * I - u * I) * kernel x h (2 + t * I) := by
  have hx0 : 0 < x := by linarith
  rw [psi1_diff_eq_integral (coeff_twist hI.coeff_le u) hx0 hh]
  have hLS : ∀ t : ℝ, LSeries (twist a u) (2 + t * I) =
      ρ / ((2 : ℂ) + t * I - u * I - 1) - logDeriv E (2 + t * I - u * I) := by
    intro t
    rw [LSeries_twist]
    exact (hI.hasSum (2 + t * I - u * I) (by simp)).LSeries_eq
  have hpt : ∀ t : ℝ, LSeries (twist a u) (2 + t * I) * kernel x h (2 + t * I) =
      ρ * (kernel x h (2 + t * I) / ((2 : ℂ) + t * I - u * I - 1)) -
        logDeriv E (2 + t * I - u * I) * kernel x h (2 + t * I) := by
    intro t
    rw [hLS t]
    ring
  -- integrability of the two pieces
  have hint2 : Integrable (fun t : ℝ ↦ logDeriv E (2 + t * I - u * I) * kernel x h (2 + t * I)) := by
    have h := (translated_regular hI.regular u).integrable_line hx0 hh (σ := 2) (by norm_num) le_rfl
    simpa using h
  have hint1 : Integrable (fun t : ℝ ↦ ρ * (kernel x h (2 + t * I) / ((2 : ℂ) + t * I - u * I - 1))) := by
    refine Integrable.const_mul ?_ ρ
    have hcont : Continuous (fun t : ℝ ↦ kernel x h (2 + t * I) / ((2 : ℂ) + t * I - u * I - 1)) := by
      rw [continuous_iff_continuousAt]
      intro t
      have hc : ContinuousAt (fun t : ℝ ↦ (2 : ℂ) + t * I) t := by fun_prop
      have hk := (differentiableAt_kernel hx0 hh (s := 2 + t * I) (by simp)).continuousAt
      refine (hk.comp_of_eq hc rfl).div (by fun_prop) ?_
      exact ne_zero_of_re_pos (by simp)
    refine ((integrable_inv_one_add_sq).const_mul (2 * (x + h) ^ (3 : ℝ) / h)).mono'
      hcont.aestronglyMeasurable (Filter.Eventually.of_forall (fun t ↦ ?_))
    have hre : ((2 : ℂ) + t * I).re = 2 := by simp
    have hK := norm_kernel_le' hx0 hh (s := 2 + t * I) (by rw [hre]; norm_num)
    rw [hre] at hK
    have hs1 : 1 ≤ ‖(2 : ℂ) + t * I - u * I - 1‖ := by
      refine le_trans ?_ (Complex.abs_re_le_norm _)
      norm_num
    have hnorm : 1 + t ^ 2 ≤ ‖(2 : ℂ) + t * I‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp; nlinarith [sq_nonneg t]
    rw [norm_div]
    have hk0 := norm_nonneg (kernel x h (2 + t * I))
    calc ‖kernel x h (2 + t * I)‖ / ‖(2 : ℂ) + t * I - u * I - 1‖ ≤ ‖kernel x h (2 + t * I)‖ :=
          div_le_self hk0 hs1
      _ ≤ 2 * (x + h) ^ ((2 : ℝ) + 1) / (h * ‖(2 : ℂ) + t * I‖ ^ 2) := hK
      _ ≤ 2 * (x + h) ^ (3 : ℝ) / (h * (1 + t ^ 2)) := by
          rw [show (2 : ℝ) + 1 = 3 by norm_num]
          apply div_le_div_of_nonneg_left (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_left hnorm hh.le
      _ = 2 * (x + h) ^ (3 : ℝ) / h * (1 + t ^ 2)⁻¹ := by
          field_simp
  rw [integral_congr_ae (Filter.Eventually.of_forall hpt), integral_sub hint1 hint2,
    integral_const_mul, smul_sub, ← mul_smul_comm, shifted_main_term_kernel (z := (u : ℂ) * I) (by simp) hx hh]

/-- A uniform twisted estimate, with the pole term evaluated explicitly. -/
theorem twistedEngine (hI : BridgeInput a E ρ M) (u : ℝ) {x h δ : ℝ}
    (hx : 1 ≤ x) (hh : 0 < h) (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2) :
    ‖(psi1 (twist a u) (x + h) - psi1 (twist a u) x) / h -
      ρ * (kernel x h ((u : ℂ) * I + 1) - 1 / ((u : ℂ) * I + 1))‖ ≤
      2880 / δ ^ 2 * (x + h) ^ (1 / 2 + δ) *
        Real.log (M * (1 + |u|) * ((x + h) / h + 5)) * Real.log ((x + h) / h + 5) := by
  have hx0 : 0 < x := by linarith
  have hG := translated_regular hI.regular u
  rw [psi1_twist_diff_eq hI u hx hh, hG.integral_shift hx0 hh (σ := 1 / 2 + δ)
    (by linarith) (by linarith), sub_sub_cancel_left, norm_neg, norm_smul]
  have hpi : ‖(1 / (2 * Real.pi) : ℝ)‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (by positivity), div_le_one (by positivity)]
    linarith [Real.pi_gt_three]
  exact (mul_le_of_le_one_left (norm_nonneg _) hpi).trans
    (hG.norm_integral_line_le hx0 hh hδ hδ2)

/-- Exact unit differencing gives a sharp cutoff for arbitrary twisted coefficients. -/
theorem norm_twisted_sum (hI : BridgeInput a E ρ M) (u : ℝ) {x : ℕ} {δ : ℝ}
    (hx : 1 ≤ x) (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2) :
    ‖∑ n ∈ Finset.Icc 1 x, twist a u n‖ ≤
      ‖ρ‖ * (2 * (x + 1 + 1) / (1 + |u|)) +
      2880 / δ ^ 2 * ((x : ℝ) + 1) ^ (1 / 2 + δ) *
        Real.log (M * (1 + |u|) * ((x : ℝ) + 1 + 5)) * Real.log ((x : ℝ) + 1 + 5) := by
  have hx' : 1 ≤ (x : ℝ) := by exact_mod_cast hx
  have hest := twistedEngine hI u hx' one_pos hδ hδ2
  rw [psi1_diff_one, ofReal_one, div_one, div_one] at hest
  have hpol := norm_pole_term (zero_lt_one.trans_le hx') one_pos u
  rw [add_comm]
  refine (sub_le_iff_le_add.mp (norm_sub_norm_le _ _)).trans (add_le_add hest ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left hpol (norm_nonneg _)

end Chowla.PrimeTwist
end

-- Chowla.PrimeTwist.Uniform
/-!
# Uniform estimates for prefixes inside a dyadic prime sum

Choose the distance from the critical line as the reciprocal of the logarithm
of the enlarged conductor. The last logarithm in the Perron error is kept
separate and absorbed in summation by parts.
-/

noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt Classical

namespace Chowla.PrimeTwist
open Finset

/-- A coefficient dominated by von Mangoldt loses at most the total weight of higher
prime powers when the sum is restricted to primes. -/
theorem norm_prime_sum_le_full {c : ℕ → ℂ} (hc : ∀ n, ‖c n‖ ≤ Λ n)
    {x : ℕ} (hx : 1 ≤ x) :
    ‖∑ n ∈ Icc 1 x with n.Prime, c n‖ ≤
      ‖∑ n ∈ Icc 1 x, c n‖ + 2 * Real.sqrt x * Real.log x := by
  have h := Chebyshev.psi_sub_theta_le (x := (x : ℝ)) (by exact_mod_cast hx)
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast] at h
  have hSplit := sum_filter_add_sum_filter_not (Icc 1 x) Nat.Prime c
  rw [eq_sub_of_add_eq hSplit]
  refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
  exact (norm_sum_le_of_le _ fun n _ => hc n).trans h

/-- The logarithm controlling conductor, archimedean twist and endpoint together. -/
def conductorLog (N : ℕ) (u X : ℝ) : ℝ := Real.log (4 * (N : ℝ) * (1 + |u|) * (X + 6))

theorem conductorLog_base {N : ℕ} [NeZero N] (u : ℝ) {X : ℝ} (hX : 1 ≤ X) :
    16 ≤ 4 * (N : ℝ) * (1 + |u|) * (X + 6) := by
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast NeZero.one_le
  have hNu : 4 ≤ 4 * (N : ℝ) * (1 + |u|) := by nlinarith [abs_nonneg u]
  nlinarith

theorem two_le_conductorLog {N : ℕ} [NeZero N] (u : ℝ) {X : ℝ} (hX : 1 ≤ X) :
    2 ≤ conductorLog N u X := by
  have h16 : Real.log 16 ≤ conductorLog N u X :=
    Real.log_le_log (by norm_num) (conductorLog_base u hX)
  rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow] at h16
  norm_num at h16
  linarith [Real.log_two_gt_d9]

theorem conductorLog_prefix {N : ℕ} [NeZero N] (u : ℝ) {x X : ℝ} (hx : 1 ≤ x) (hxX : x ≤ X) :
    2880 / (conductorLog N u X)⁻¹ ^ 2 * (x + 1) ^ (1 / 2 + (conductorLog N u X)⁻¹) *
        Real.log (4 * (N : ℝ) * (1 + |u|) * (x + 1 + 5)) * Real.log (x + 1 + 5) +
      2 * Real.sqrt x * Real.log x ≤
      9000 * Real.sqrt (X + 1) * (conductorLog N u X) ^ 3 * Real.log (X + 6) := by
  have hx0 : 0 < x := by linarith
  have hX0 : 0 < X := by linarith
  have hN0 : 0 < (N : ℝ) := by exact_mod_cast NeZero.pos N
  set U := 4 * (N : ℝ) * (1 + |u|) * (X + 6)
  set L := conductorLog N u X
  have hL : 2 ≤ L := two_le_conductorLog u (hx.trans hxX)
  have hL0 : 0 < L := by linarith
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast NeZero.one_le
  have hNu : 4 ≤ 4 * (N : ℝ) * (1 + |u|) := by nlinarith [abs_nonneg u]
  have hxU : x + 1 ≤ U := by unfold U; nlinarith
  have hpow : (x + 1) ^ (1 / 2 + L⁻¹) ≤ Real.sqrt (X + 1) * 3 := by
    rw [Real.rpow_add (by linarith), ← Real.sqrt_eq_rpow]
    refine mul_le_mul (Real.sqrt_le_sqrt (by linarith)) ?_ (by positivity) (by positivity)
    exact (Real.rpow_le_rpow (by linarith) hxU (by positivity)).trans
      (Real.rpow_inv_log_le_exp_one.trans Real.exp_one_lt_three.le)
  have hlog : Real.log (4 * (N : ℝ) * (1 + |u|) * (x + 1 + 5)) ≤ L :=
    Real.log_le_log (by positivity)
      (mul_le_mul_of_nonneg_left (by linarith) (by linarith))
  have hlog₀ : 0 ≤ Real.log (4 * (N : ℝ) * (1 + |u|) * (x + 1 + 5)) :=
    Real.log_nonneg (by nlinarith)
  have hlog₁ : 0 ≤ Real.log (x + 1 + 5) := Real.log_nonneg (by linarith)
  have hlog₂ : 0 ≤ Real.log x := Real.log_nonneg hx
  have hlog₃ : 0 ≤ Real.log (X + 6) := Real.log_nonneg (by linarith)
  have hmain : 2880 / L⁻¹ ^ 2 * (x + 1) ^ (1 / 2 + L⁻¹) *
        Real.log (4 * (N : ℝ) * (1 + |u|) * (x + 1 + 5)) * Real.log (x + 1 + 5) ≤
      8640 * Real.sqrt (X + 1) * L ^ 3 * Real.log (X + 6) := by
    calc
      _ ≤ 2880 / L⁻¹ ^ 2 * (Real.sqrt (X + 1) * 3) * L * Real.log (X + 6) := by
        refine mul_le_mul ?_ (Real.log_le_log (by linarith) (by linarith)) hlog₁ (by positivity)
        exact mul_le_mul (mul_le_mul_of_nonneg_left hpow (by positivity)) hlog hlog₀ (by positivity)
      _ = _ := by rw [inv_pow, div_inv_eq_mul]; ring
  have hpowers : 2 * Real.sqrt x * Real.log x ≤
      360 * Real.sqrt (X + 1) * L ^ 3 * Real.log (X + 6) := by
    have hc : 2 ≤ 360 * L ^ 3 := by
      have hL₃ : (2 : ℝ) ^ 3 ≤ L ^ 3 := by gcongr
      linarith
    rw [mul_right_comm (360 : ℝ)]
    exact mul_le_mul (mul_le_mul hc (Real.sqrt_le_sqrt (by linarith)) (by positivity)
      (by positivity)) (Real.log_le_log (by linarith) (by linarith)) hlog₂ (by positivity)
  exact le_trans (add_le_add hmain hpowers) (le_of_eq (by ring))

theorem dyadic_log_le {Q : ℝ} (hQ : 2 ≤ Q) : Real.log (2 * Q + 6) ≤ 4 * Real.log Q := by
  have hQ0 : 0 < Q := by linarith
  have hp : 2 * Q + 6 ≤ Q ^ 4 := by
    have h2 : 4 ≤ Q ^ 2 := by nlinarith
    nlinarith [sq_nonneg (Q ^ 2 - 4)]
  have h := Real.log_le_log (by linarith) hp
  rw [Real.log_pow] at h
  norm_num at h
  exact h

end Chowla.PrimeTwist
end

-- Chowla.PrimeTwist.PartialSummation
/-!
# Partial summation at a sharp cutoff

The total variation of a nonnegative nonincreasing weight telescopes.
This lets us remove the factor `log p` from all dyadic prime sums.
-/

noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt Classical

namespace Chowla.PrimeTwist
open Finset

theorem norm_sum_Icc_antitone (c : ℕ → ℂ) (f : ℕ → ℝ) {a b : ℕ} {B : ℝ}
    (hab : a ≤ b) (hf : 0 ≤ f b) (hmono : ∀ n, a ≤ n → n < b → f (n + 1) ≤ f n)
    (hS : ∀ n, a ≤ n → n ≤ b → ‖∑ k ∈ Icc a n, c k‖ ≤ B) :
    ‖∑ k ∈ Icc a b, (f k : ℂ) * c k‖ ≤ f a * B := by
  have herr : ∀ n, a ≤ n → n ≤ b →
      ‖(∑ k ∈ Icc a n, (f k : ℂ) * c k) - (f n : ℂ) * ∑ k ∈ Icc a n, c k‖ ≤
        (f a - f n) * B := by
    intro n han
    induction n, han using Nat.le_induction with
    | base => simp
    | succ n han ih =>
      intro hnb
      have hdiff : 0 ≤ f n - f (n + 1) := sub_nonneg.mpr (hmono n han hnb)
      rw [sum_Icc_succ_top (by omega), sum_Icc_succ_top (by omega)]
      calc
        _ = ‖((∑ k ∈ Icc a n, (f k : ℂ) * c k) - (f n : ℂ) * ∑ k ∈ Icc a n, c k) +
              ((f n - f (n + 1) : ℝ) : ℂ) * ∑ k ∈ Icc a n, c k‖ := by
              rw [ofReal_sub]
              congr 1
              ring
        _ ≤ (f a - f n) * B + (f n - f (n + 1)) * B := by
              refine (norm_add_le _ _).trans (add_le_add (ih (by omega)) ?_)
              rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hdiff]
              exact mul_le_mul_of_nonneg_left (hS n han (by omega)) hdiff
        _ = _ := by ring
  calc
    _ ≤ (f a - f b) * B + f b * B := by
        refine (norm_le_norm_sub_add _ _).trans (add_le_add (herr b hab le_rfl) ?_)
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hf]
        exact mul_le_mul_of_nonneg_left (hS b hab le_rfl) hf
    _ = _ := by ring

/-- Remove logarithmic weights on any interval with left endpoint at least two. -/
theorem norm_prime_sum_of_log (c : ℕ → ℂ) {a b : ℕ} {B : ℝ} (ha : 2 ≤ a) (hab : a ≤ b)
    (hS : ∀ n, a ≤ n → n ≤ b →
      ‖∑ k ∈ Icc a n with k.Prime, c k * (Real.log k : ℂ)‖ ≤ B) :
    ‖∑ k ∈ Icc a b with k.Prime, c k‖ ≤ B / Real.log a := by
  have hp : ∀ n : ℕ, a ≤ n → 0 < Real.log n := by
    intro n hn
    exact Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  let d := fun k : ℕ => if k.Prime then c k * (Real.log k : ℂ) else 0
  have hmono : ∀ n : ℕ, a ≤ n → n < b → 1 / Real.log (n + 1 : ℕ) ≤ 1 / Real.log n := by
    intro n han _
    exact one_div_le_one_div_of_le (hp n han)
      (Real.log_le_log (by exact_mod_cast (show 0 < n by omega))
        (by exact_mod_cast Nat.le_succ n))
  have h := norm_sum_Icc_antitone d (fun n => 1 / Real.log n) (B := B) hab
    (one_div_nonneg.mpr (hp b hab).le) hmono (fun n hn hn' => by
      simpa only [sum_filter, d] using hS n hn hn')
  rw [sum_filter, div_eq_inv_mul]
  rw [one_div] at h
  refine le_trans (le_of_eq ?_) h
  congr 1
  refine sum_congr rfl (fun k hk => ?_)
  dsimp only [d]
  split_ifs with hpr
  · have hk0 : (Real.log k : ℂ) ≠ 0 := ofReal_ne_zero.mpr (hp k (mem_Icc.mp hk).1).ne'
    rw [ofReal_div, ofReal_one]
    field_simp
  · simp

/-- A uniform initial segment bound gives at most twice as much on every subinterval. -/
theorem norm_prime_sum_interval (f : ℕ → ℂ) {a b : ℕ} {B : ℝ} (ha : 2 ≤ a) (hab : a ≤ b)
    (hS : ∀ n, 1 ≤ n → n ≤ b → ‖∑ k ∈ Icc 1 n with k.Prime, f k‖ ≤ B) :
    ‖∑ k ∈ Icc a b with k.Prime, f k‖ ≤ 2 * B := by
  let g := fun k : ℕ => if k.Prime then f k else 0
  have hSplit : (∑ k ∈ Icc 1 (a - 1), g k) + (∑ k ∈ Icc a b, g k) = ∑ k ∈ Icc 1 b, g k := by
    rw [show Icc 1 (a - 1) = Ioc 0 (a - 1) by rfl,
      show Icc a b = Ioc (a - 1) b by ext; simp; omega,
      show Icc 1 b = Ioc 0 b by rfl]
    exact sum_Ioc_consecutive g (Nat.zero_le _) (by omega)
  simp only [sum_filter] at hS ⊢
  change ‖∑ k ∈ Icc a b, g k‖ ≤ _
  rw [eq_sub_of_add_eq' hSplit, two_mul]
  exact (norm_sub_le _ _).trans
    (add_le_add (hS b (by omega) le_rfl) (hS (a - 1) (by omega) (by omega)))

end Chowla.PrimeTwist
end
