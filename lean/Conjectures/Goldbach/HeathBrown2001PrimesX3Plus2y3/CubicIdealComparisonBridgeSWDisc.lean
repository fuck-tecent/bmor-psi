import Mathlib
import Conjectures.Goldbach.HeathBrown2001PrimesX3Plus2y3.CubicIdealComparisonBridgeDiscrepancy

/-!
# Ideal Comparison Bridge (Part 4): Siegel-Walfisz Short-Sector & Mod-d Prime Ideal Discrepancy

Provides the Fourier-analytic and character-orthogonality engine converting `QuantPITBoundsSW`
into uniform short-sector and residue-class prime ideal counting asymptotics modulo `M <= (log X)^A`:
1. Finite Fejer kernel `fejerKernel M t`, nonnegativity, tail bound `<= 1 / (4 * M * delta^2)`,
   and explicit finite trigonometric majorants/minorants for periodic interval indicators.
2. Finite abelian group structure on `cubicUnitResidues M` and full dual-character orthogonality
   for `RayChar M` via `AddCommGroup.equiv_directSum_zmod_of_finite`.
3. Untangled Minkowski torus coordinates `(u(z), v(z))` matching `rayGrossenchar` identically on
   `fundDomain`, yielding Siegel-Walfisz prime ideal counts in short Minkowski sectors mod `M`.
-/

namespace HeathBrown2001

open Filter Topology Complex BigOperators
open scoped Classical

noncomputable section

/-! ## Section 1: Finite Fejer Kernel and Periodic Interval Majorants/Minorants -/

/-- Unit-circle exponential `e(x) = exp(2 * pi * I * x)`. -/
def eTor (x : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (x : ℂ))

lemma eTor_zero : eTor 0 = 1 := by
  unfold eTor; simp

lemma eTor_add (x y : ℝ) : eTor (x + y) = eTor x * eTor y := by
  unfold eTor
  rw [Complex.ofReal_add, mul_add, Complex.exp_add]

lemma eTor_sub (x y : ℝ) : eTor (x - y) = eTor x * (eTor y)⁻¹ := by
  unfold eTor
  rw [Complex.ofReal_sub, mul_sub, Complex.exp_sub, div_eq_mul_inv]

lemma eTor_int (n : ℤ) : eTor (n : ℝ) = 1 := by
  unfold eTor
  have h : 2 * (Real.pi : ℂ) * Complex.I * ((n : ℝ) : ℂ) = (n : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [h, Complex.exp_int_mul_two_pi_mul_I]

lemma eTor_add_int (x : ℝ) (n : ℤ) : eTor (x + n) = eTor x := by
  rw [eTor_add, eTor_int, mul_one]

lemma norm_eTor (x : ℝ) : ‖eTor x‖ = 1 := by
  unfold eTor
  have h : 2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h]
  exact Complex.norm_exp_ofReal_mul_I _

lemma star_eTor (x : ℝ) : star (eTor x) = eTor (-x) := by
  unfold eTor
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
  push_cast; ring

lemma eTor_mul_nat (k : ℕ) (x : ℝ) : eTor ((k : ℝ) * x) = (eTor x) ^ k := by
  induction k with
  | zero => simp [eTor_zero]
  | succ m ih =>
    rw [Nat.cast_succ, add_mul, one_mul, eTor_add, ih, pow_succ]

lemma eTor_mul_int (n : ℤ) (x : ℝ) : eTor ((n : ℝ) * x) = (eTor x) ^ n := by
  cases n with
  | ofNat k =>
    simpa using eTor_mul_nat k x
  | negSucc k =>
    have h1 : ((Int.negSucc k : ℤ) : ℝ) * x = -(((k + 1 : ℕ) : ℝ) * x) := by
      push_cast; ring
    rw [h1, zpow_negSucc, ← eTor_mul_nat (k + 1) x]
    have hinv : eTor (-(((k + 1 : ℕ) : ℝ) * x)) * eTor (((k + 1 : ℕ) : ℝ) * x) = 1 := by
      rw [← eTor_add, neg_add_cancel, eTor_zero]
    exact eq_inv_of_mul_eq_one_left hinv

/-- Real-valued Fejer kernel `F_M(t) = (1/M) * ||∑_{k=0}^{M-1} e(k*t)||^2`. -/
def fejerKernel (M : ℕ) (t : ℝ) : ℝ :=
  if M = 0 then 0 else
    ‖∑ k ∈ Finset.range M, eTor ((k : ℝ) * t)‖ ^ 2 / (M : ℝ)

lemma fejerKernel_nonneg (M : ℕ) (t : ℝ) : 0 ≤ fejerKernel M t := by
  unfold fejerKernel
  split_ifs <;> positivity

lemma fejerKernel_periodic (M : ℕ) (t : ℝ) (n : ℤ) : fejerKernel M (t + n) = fejerKernel M t := by
  unfold fejerKernel
  by_cases hM : M = 0
  · simp [hM]
  · simp only [hM, ↓reduceIte]
    have hsum : (∑ k ∈ Finset.range M, eTor ((k : ℝ) * (t + n))) =
        ∑ k ∈ Finset.range M, eTor ((k : ℝ) * t) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [mul_add, show (k : ℝ) * (n : ℝ) = (((k : ℤ) * n : ℤ) : ℝ) by push_cast; ring, eTor_add_int]
    rw [hsum]

/-- Lower bound `‖e(t) - 1‖ >= 4 * delta` when `dist(t, Z) >= delta` (`0 <= delta <= 1/2`). -/
lemma norm_eTor_sub_one_ge {t δ : ℝ} (hdist : ∀ m : ℤ, δ ≤ |t - (m : ℝ)|) :
    4 * δ ≤ ‖eTor t - 1‖ := by
  set m : ℤ := round t
  set u : ℝ := t - (m : ℝ)
  have hu_le : |u| ≤ 1 / 2 := abs_sub_round t
  have hu_ge : δ ≤ |u| := hdist m
  have heq : eTor t = eTor u := by
    have htm : t = u + (m : ℝ) := by dsimp only [u]; ring
    rw [htm, eTor_add_int]
  rw [heq]
  -- `e(u) - 1 = e(u/2) * (e(u/2) - e(-u/2)) = e(u/2) * (2 * I * sin(pi * u))`.
  have hsplit : eTor u - 1 = eTor (u / 2) * (2 * Complex.I * (Real.sin (Real.pi * u) : ℂ)) := by
    have hu2 : eTor u = eTor (u / 2) * eTor (u / 2) := by
      rw [← eTor_add]; congr 1; ring
    have hinv : eTor (u / 2) * eTor (-(u / 2)) = 1 := by
      rw [← eTor_add, add_neg_cancel, eTor_zero]
    have hsin : eTor (u / 2) - eTor (-(u / 2)) = 2 * Complex.I * (Real.sin (Real.pi * u) : ℂ) := by
      unfold eTor
      rw [Complex.ofReal_sin, Complex.sin]
      have h1 : 2 * (Real.pi : ℂ) * Complex.I * ((u / 2 : ℝ) : ℂ) = ((Real.pi * u : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      have h2 : 2 * (Real.pi : ℂ) * Complex.I * ((-(u / 2) : ℝ) : ℂ) = -(((Real.pi * u : ℝ) : ℂ) * Complex.I) := by
        push_cast; ring
      rw [h1, h2]
      have hI : (2 : ℂ) * Complex.I ≠ 0 := by norm_num [Complex.I_ne_zero]
      field_simp [hI]
      ring_nf
      rw [Complex.I_sq]
      ring
    calc eTor u - 1 = eTor (u / 2) * eTor (u / 2) - eTor (u / 2) * eTor (-(u / 2)) := by
            rw [hu2, hinv]
      _ = eTor (u / 2) * (eTor (u / 2) - eTor (-(u / 2))) := by ring
      _ = eTor (u / 2) * (2 * Complex.I * (Real.sin (Real.pi * u) : ℂ)) := by rw [hsin]
  rw [hsplit, norm_mul, norm_eTor, one_mul, norm_mul, norm_mul,
    Complex.norm_ofNat, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  -- For `|u| <= 1/2`, `|sin(pi * u)| >= 2 * |u|` (Jordan's inequality).
  have hpi_u : |Real.pi * u| ≤ Real.pi / 2 := by
    rw [abs_mul, abs_of_pos Real.pi_pos]
    nlinarith [Real.pi_pos]
  have hjordan : 2 * |u| ≤ |Real.sin (Real.pi * u)| := by
    have h1 := Real.mul_le_sin (x := |Real.pi * u|) (abs_nonneg _) hpi_u
    have hsin_abs : Real.sin |Real.pi * u| = |Real.sin (Real.pi * u)| := by
      rcases le_total 0 (Real.pi * u) with h | h
      · rw [abs_of_nonneg h, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h
          (by linarith [abs_of_nonneg h ▸ hpi_u, Real.pi_pos]))]
      · have hneg_nn : 0 ≤ -(Real.pi * u) := neg_nonneg.mpr h
        have hneg_le : -(Real.pi * u) ≤ Real.pi := by
          have : -(Real.pi * u) ≤ Real.pi / 2 := by linarith [abs_of_nonpos h ▸ hpi_u]
          linarith [Real.pi_pos]
        have hsin_nn : 0 ≤ Real.sin (-(Real.pi * u)) :=
          Real.sin_nonneg_of_nonneg_of_le_pi hneg_nn hneg_le
        rw [abs_of_nonpos h, Real.sin_neg]
        have hsin_np : Real.sin (Real.pi * u) ≤ 0 := by
          rw [Real.sin_neg] at hsin_nn; linarith
        rw [abs_of_nonpos hsin_np]
    rw [← hsin_abs]
    have h2 : 2 * |u| = (2 / Real.pi) * |Real.pi * u| := by
      rw [abs_mul, abs_of_pos Real.pi_pos]
      field_simp [Real.pi_pos.ne']
    linarith
  linarith

/-- Fejer kernel tail bound: `F_M(t) <= 1 / (4 * M * delta^2)` when `dist(t, Z) >= delta > 0`. -/
lemma fejerKernel_le_of_dist {M : ℕ} (hM : 1 ≤ M) {t δ : ℝ} (hδ : 0 < δ)
    (hdist : ∀ m : ℤ, δ ≤ |t - (m : ℝ)|) :
    fejerKernel M t ≤ 1 / (4 * (M : ℝ) * δ ^ 2) := by
  unfold fejerKernel
  rw [if_neg (by omega)]
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hden : 4 * δ ≤ ‖eTor t - 1‖ := norm_eTor_sub_one_ge hdist
  have hne : eTor t - 1 ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hden
    linarith
  have hgeom : (∑ k ∈ Finset.range M, eTor ((k : ℝ) * t)) * (eTor t - 1) = (eTor t) ^ M - 1 := by
    have h1 : ∀ k ∈ Finset.range M, eTor ((k : ℝ) * t) = (eTor t) ^ k :=
      fun k _ => eTor_mul_nat k t
    rw [Finset.sum_congr rfl h1]
    exact geom_sum_mul (eTor t) M
  have hnum : ‖(eTor t) ^ M - 1‖ ≤ 2 := by
    calc ‖(eTor t) ^ M - 1‖ ≤ ‖(eTor t) ^ M‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = ‖eTor t‖ ^ M + 1 := by simp
      _ = 2 := by rw [norm_eTor, one_pow]; norm_num
  have hsum_le : ‖∑ k ∈ Finset.range M, eTor ((k : ℝ) * t)‖ ≤ 1 / (2 * δ) := by
    have hmul : ‖∑ k ∈ Finset.range M, eTor ((k : ℝ) * t)‖ * ‖eTor t - 1‖ ≤ 2 := by
      rw [← norm_mul, hgeom]; exact hnum
    have h4d : 0 < 4 * δ := by positivity
    have h1 : ‖∑ k ∈ Finset.range M, eTor ((k : ℝ) * t)‖ * (4 * δ) ≤ 2 :=
      le_trans (mul_le_mul_of_nonneg_left hden (norm_nonneg _)) hmul
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hsq : ‖∑ k ∈ Finset.range M, eTor ((k : ℝ) * t)‖ ^ 2 ≤ 1 / (4 * δ ^ 2) := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) hsum_le 2
    have h2 : (1 / (2 * δ)) ^ 2 = 1 / (4 * δ ^ 2) := by ring
    linarith
  calc ‖∑ k ∈ Finset.range M, eTor ((k : ℝ) * t)‖ ^ 2 / (M : ℝ)
      ≤ (1 / (4 * δ ^ 2)) / (M : ℝ) := div_le_div_of_nonneg_right hsq hMpos.le
    _ = 1 / (4 * (M : ℝ) * δ ^ 2) := by ring

/-- Fourier expansion of the Fejer kernel as a finite trigonometric polynomial. -/
lemma fejerKernel_eq_trig_sum {M : ℕ} (hM : 1 ≤ M) (t : ℝ) :
    ((fejerKernel M t : ℝ) : ℂ) =
      ∑ n ∈ Finset.Ioo (-(M : ℤ)) (M : ℤ),
        ((1 - (|n| : ℝ) / (M : ℝ) : ℝ) : ℂ) * eTor ((n : ℝ) * t) := by
  unfold fejerKernel
  rw [if_neg (by omega)]
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  -- Expand `‖S‖^2 = S * conj S = ∑_{j, k < M} e((j - k) * t)` and group by `n = j - k`.
  have hnorm_sq : ((‖∑ k ∈ Finset.range M, eTor ((k : ℝ) * t)‖ ^ 2 : ℝ) : ℂ) =
      ∑ j ∈ Finset.range M, ∑ k ∈ Finset.range M, eTor ((((j : ℤ) - (k : ℤ) : ℤ) : ℝ) * t) := by
    rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Complex.star_def, star_eTor, ← eTor_add]
    congr 1; push_cast; ring
  rw [Complex.ofReal_div, hnorm_sq, div_eq_mul_inv, mul_comm, Finset.mul_sum]
  -- Group `(j, k) ∈ range M ×ˢ range M` by `n = (j : ℤ) - (k : ℤ) ∈ Ioo (-M) M`.
  have hgroup :
      (∑ j ∈ Finset.range M, ∑ k ∈ Finset.range M, eTor ((((j : ℤ) - (k : ℤ) : ℤ) : ℝ) * t)) =
      ∑ n ∈ Finset.Ioo (-(M : ℤ)) (M : ℤ),
        (((M - n.natAbs : ℕ) : ℂ) * eTor ((n : ℝ) * t)) := by
    rw [← Finset.sum_product']
    have hmap : ∀ p ∈ (Finset.range M ×ˢ Finset.range M),
        ((p.1 : ℤ) - (p.2 : ℤ)) ∈ Finset.Ioo (-(M : ℤ)) (M : ℤ) := by
      intro p hp
      simp only [Finset.mem_product, Finset.mem_range] at hp
      simp only [Finset.mem_Ioo]; omega
    rw [← Finset.sum_fiberwise_of_maps_to hmap]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hconst : ∀ p ∈ (Finset.range M ×ˢ Finset.range M).filter (fun p => (p.1 : ℤ) - (p.2 : ℤ) = n),
        eTor ((((p.1 : ℤ) - (p.2 : ℤ) : ℤ) : ℝ) * t) = eTor ((n : ℝ) * t) := by
      intro p hp
      rw [(Finset.mem_filter.mp hp).2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    congr 1
    -- Count pairs `(j, k) ∈ [0, M)^2` with `j - k = n`: exactly `M - |n|`.
    have hcard : ((Finset.range M ×ˢ Finset.range M).filter (fun p => (p.1 : ℤ) - (p.2 : ℤ) = n)).card =
        M - n.natAbs := by
      have hn_mem := Finset.mem_Ioo.mp hn
      cases n with
      | ofNat m =>
        have hof : Int.ofNat m = (m : ℤ) := rfl
        have hmM : m < M := by
          have h2 : (m : ℤ) < (M : ℤ) := hn_mem.2
          exact_mod_cast h2
        have hbij : ((Finset.range M ×ˢ Finset.range M).filter (fun p => (p.1 : ℤ) - (p.2 : ℤ) = (m : ℤ))) =
            (Finset.range (M - m)).image (fun k => (k + m, k)) := by
          ext ⟨j, k⟩
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_image]
          constructor
          · rintro ⟨⟨hj, hk⟩, hdiff⟩
            exact ⟨k, by omega, by ext <;> dsimp <;> omega⟩
          · rintro ⟨k', hk', hpair⟩
            have h1 : j = k' + m := congrArg Prod.fst hpair.symm
            have h2 : k = k' := congrArg Prod.snd hpair.symm
            exact ⟨⟨by omega, by omega⟩, by omega⟩
        rw [hof, hbij, Finset.card_image_of_injective _ (fun a b h => congrArg Prod.snd h), Finset.card_range]
        rfl
      | negSucc m =>
        have hmM : m + 1 < M := by omega
        have hbij : ((Finset.range M ×ˢ Finset.range M).filter (fun p => (p.1 : ℤ) - (p.2 : ℤ) = Int.negSucc m)) =
            (Finset.range (M - (m + 1))).image (fun j => (j, j + (m + 1))) := by
          ext ⟨j, k⟩
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_image]
          constructor
          · rintro ⟨⟨hj, hk⟩, hdiff⟩
            exact ⟨j, by omega, by ext <;> dsimp <;> omega⟩
          · rintro ⟨j', hj', hpair⟩
            have h1 : j = j' := congrArg Prod.fst hpair.symm
            have h2 : k = j' + (m + 1) := congrArg Prod.snd hpair.symm
            exact ⟨⟨by omega, by omega⟩, by omega⟩
        rw [hbij, Finset.card_image_of_injective _ (fun a b h => congrArg Prod.fst h), Finset.card_range]
        rfl
    exact_mod_cast hcard
  rw [← Finset.mul_sum, hgroup, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn_lt : n.natAbs ≤ M := by
    have := Finset.mem_Ioo.mp hn; omega
  have habs_eq : (|n| : ℝ) = (n.natAbs : ℝ) := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs]; rfl
  have hcoeff : (((M : ℝ) : ℂ))⁻¹ * ((M - n.natAbs : ℕ) : ℂ) =
      ((1 - (|n| : ℝ) / (M : ℝ) : ℝ) : ℂ) := by
    rw [habs_eq]
    have hMne : (M : ℂ) ≠ 0 := by exact_mod_cast (show M ≠ 0 by omega)
    rw [Nat.cast_sub hn_lt]
    push_cast
    field_simp [hMne]
  rw [← mul_assoc, hcoeff]

/-- Explicit Fourier coefficient of the Fejer-smoothed interval `[a, b]` on `R/Z`. -/
def fejerIntervalCoeff (M : ℕ) (a b : ℝ) (n : ℤ) : ℂ :=
  if n = 0 then ((b - a : ℝ) : ℂ)
  else
    ((1 - (|n| : ℝ) / (M : ℝ) : ℝ) : ℂ) *
      ((eTor (-(n : ℝ) * a) - eTor (-(n : ℝ) * b)) / (2 * Real.pi * Complex.I * (n : ℂ)))

/-- Norm bound `‖fejerIntervalCoeff M a b n‖ <= 1` for `n != 0` and `|n| < M`. -/
lemma norm_fejerIntervalCoeff_le {M : ℕ} (hM : 1 ≤ M) (a b : ℝ) {n : ℤ}
    (hn0 : n ≠ 0) (hnM : |n| < (M : ℤ)) :
    ‖fejerIntervalCoeff M a b n‖ ≤ 1 := by
  unfold fejerIntervalCoeff
  rw [if_neg hn0, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have habs_le : (|n| : ℝ) ≤ (M : ℝ) := by exact_mod_cast hnM.le
  have h1_nn : 0 ≤ 1 - (|n| : ℝ) / (M : ℝ) := by
    have : (|n| : ℝ) / (M : ℝ) ≤ 1 := (div_le_one hMpos).mpr habs_le
    linarith
  have h1_le : |1 - (|n| : ℝ) / (M : ℝ)| ≤ 1 := by
    rw [abs_of_nonneg h1_nn]
    have : 0 ≤ (|n| : ℝ) / (M : ℝ) := by positivity
    linarith
  have hnum : ‖eTor (-(n : ℝ) * a) - eTor (-(n : ℝ) * b)‖ ≤ 2 := by
    calc ‖eTor (-(n : ℝ) * a) - eTor (-(n : ℝ) * b)‖
        ≤ ‖eTor (-(n : ℝ) * a)‖ + ‖eTor (-(n : ℝ) * b)‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_eTor, norm_eTor]; norm_num
  have hden : ‖2 * (Real.pi : ℂ) * Complex.I * (n : ℂ)‖ ≥ 2 := by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, Complex.norm_intCast]
    have hn1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn0
    have hpi1 : (1 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
    nlinarith
  have hfrac : ‖(eTor (-(n : ℝ) * a) - eTor (-(n : ℝ) * b)) / (2 * Real.pi * Complex.I * (n : ℂ))‖ ≤ 1 := by
    rw [norm_div, div_le_one (by linarith)]
    linarith
  calc |1 - (|n| : ℝ) / (M : ℝ)| *
        ‖(eTor (-(n : ℝ) * a) - eTor (-(n : ℝ) * b)) / (2 * Real.pi * Complex.I * (n : ℂ))‖
      ≤ 1 * 1 := mul_le_mul h1_le hfrac (norm_nonneg _) (by norm_num)
    _ = 1 := one_mul 1

/-- Exact identity: the finite Fejer-smoothed interval trig polynomial equals the integral
    of `fejerKernel M (x - u)` over `u ∈ [a, b]`. -/
lemma fejerInterval_eq_integral {M : ℕ} (hM : 1 ≤ M) (a b x : ℝ) :
    ((∫ u in a..b, fejerKernel M (x - u) : ℝ) : ℂ) =
      ∑ n ∈ Finset.Ioo (-(M : ℤ)) (M : ℤ),
        fejerIntervalCoeff M a b n * eTor ((n : ℝ) * x) := by
  have hcont : ∀ n ∈ Finset.Ioo (-(M : ℤ)) (M : ℤ),
      Continuous (fun u : ℝ => ((1 - (|n| : ℝ) / (M : ℝ) : ℝ) : ℂ) * eTor ((n : ℝ) * (x - u))) := by
    intro n _
    unfold eTor
    fun_prop
  have hlhs : ((∫ u in a..b, fejerKernel M (x - u) : ℝ) : ℂ) =
      ∫ u in a..b, ((fejerKernel M (x - u) : ℝ) : ℂ) :=
    (intervalIntegral.integral_ofReal).symm
  rw [hlhs]
  have hfn : (fun u : ℝ => ((fejerKernel M (x - u) : ℝ) : ℂ)) =
      fun u : ℝ => ∑ n ∈ Finset.Ioo (-(M : ℤ)) (M : ℤ),
        ((1 - (|n| : ℝ) / (M : ℝ) : ℝ) : ℂ) * eTor ((n : ℝ) * (x - u)) := by
    ext u; exact fejerKernel_eq_trig_sum hM (x - u)
  have hsum_int : ∀ S : Finset ℤ,
      (∀ n ∈ S, Continuous (fun u : ℝ => ((1 - (|n| : ℝ) / (M : ℝ) : ℝ) : ℂ) * eTor ((n : ℝ) * (x - u)))) →
      (∫ u in a..b, ∑ n ∈ S, ((1 - (|n| : ℝ) / (M : ℝ) : ℝ) : ℂ) * eTor ((n : ℝ) * (x - u))) =
      ∑ n ∈ S, ∫ u in a..b, ((1 - (|n| : ℝ) / (M : ℝ) : ℝ) : ℂ) * eTor ((n : ℝ) * (x - u)) := by
    intro S hS
    induction S using Finset.induction_on with
    | empty => simp
    | insert n s hn ih =>
      simp_rw [Finset.sum_insert hn]
      have hc1 : Continuous (fun u : ℝ => ((1 - (|n| : ℝ) / (M : ℝ) : ℝ) : ℂ) * eTor ((n : ℝ) * (x - u))) :=
        hS n (Finset.mem_insert_self n s)
      have hc2 : Continuous (fun u : ℝ => ∑ m ∈ s, ((1 - (|m| : ℝ) / (M : ℝ) : ℝ) : ℂ) * eTor ((m : ℝ) * (x - u))) := by
        unfold eTor; fun_prop
      rw [intervalIntegral.integral_add (hc1.intervalIntegrable a b) (hc2.intervalIntegrable a b),
        ih (fun m hm => hS m (Finset.mem_insert_of_mem hm))]
  rw [hfn, hsum_int _ hcont]
  refine Finset.sum_congr rfl fun n _ => ?_
  by_cases hn0 : n = 0
  · subst hn0
    simp [fejerIntervalCoeff, eTor_zero]
  · unfold fejerIntervalCoeff
    rw [if_neg hn0]
    have hsplit : ∀ u : ℝ, eTor ((n : ℝ) * (x - u)) = eTor ((n : ℝ) * x) * eTor (-(n : ℝ) * u) := by
      intro u
      rw [← eTor_add]; congr 1; ring
    simp_rw [hsplit]
    have hpull : (∫ u in a..b,
        ((1 - (|n| : ℝ) / (M : ℝ) : ℝ) : ℂ) * (eTor ((n : ℝ) * x) * eTor (-(n : ℝ) * u))) =
        ((1 - (|n| : ℝ) / (M : ℝ) : ℝ) : ℂ) * eTor ((n : ℝ) * x) *
          (∫ u in a..b, eTor (-(n : ℝ) * u)) := by
      rw [← intervalIntegral.integral_const_mul]
      congr 1; ext u; ring
    rw [hpull]
    -- Compute `∫_a^b exp(-2*pi*I*n*u) du = (e(-n*a) - e(-n*b)) / (2*pi*I*n)` via FTC.
    set c : ℂ := -(2 * (Real.pi : ℂ) * Complex.I * (n : ℂ))
    have hc_ne : c ≠ 0 := by
      dsimp only [c]
      have h1 : (2 : ℂ) * (Real.pi : ℂ) ≠ 0 := by
        exact mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')
      have h2 : (n : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hn0
      exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero h1 Complex.I_ne_zero) h2)
    have hderiv : ∀ u : ℝ,
        HasDerivAt (fun t : ℝ => Complex.exp (c * (t : ℂ)) / c) (eTor (-(n : ℝ) * u)) u := by
      intro u
      have h1 : HasDerivAt (fun t : ℝ => c * (t : ℂ)) c u := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).const_mul c
      have h2 := (h1.cexp).div_const c
      have hval : Complex.exp (c * (u : ℂ)) * c / c = eTor (-(n : ℝ) * u) := by
        rw [mul_div_cancel_right₀ _ hc_ne]
        unfold eTor c
        congr 1; push_cast; ring
      rwa [hval] at h2
    have hint : (∫ u in a..b, eTor (-(n : ℝ) * u)) =
        (eTor (-(n : ℝ) * a) - eTor (-(n : ℝ) * b)) / (2 * Real.pi * Complex.I * (n : ℂ)) := by
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun u _ => hderiv u) ((by unfold eTor; fun_prop : Continuous (fun u : ℝ => eTor (-(n : ℝ) * u))).intervalIntegrable a b)
      rw [hftc]
      have ha_eq : Complex.exp (c * (a : ℂ)) = eTor (-(n : ℝ) * a) := by
        unfold eTor c; congr 1; push_cast; ring
      have hb_eq : Complex.exp (c * (b : ℂ)) = eTor (-(n : ℝ) * b) := by
        unfold eTor c; congr 1; push_cast; ring
      rw [ha_eq, hb_eq]
      dsimp only [c]
      ring
    rw [hint]; ring

/-- Total integral of the Fejer kernel over any unit-length interval `[x - 1, x]` is `1`. -/
lemma integral_fejerKernel_unit {M : ℕ} (hM : 1 ≤ M) (x : ℝ) :
    ∫ u in (x - 1)..x, fejerKernel M (x - u) = 1 := by
  have h1 := fejerInterval_eq_integral hM (x - 1) x x
  have hsum : ∑ n ∈ Finset.Ioo (-(M : ℤ)) (M : ℤ),
      fejerIntervalCoeff M (x - 1) x n * eTor ((n : ℝ) * x) = 1 := by
    have h0 : (0 : ℤ) ∈ Finset.Ioo (-(M : ℤ)) (M : ℤ) := by
      simp only [Finset.mem_Ioo]; omega
    rw [Finset.sum_eq_single 0]
    · simp [fejerIntervalCoeff, eTor_zero]
    · intro n _ hn0
      unfold fejerIntervalCoeff
      rw [if_neg hn0]
      have hper : eTor (-(n : ℝ) * (x - 1)) = eTor (-(n : ℝ) * x) := by
        rw [show -(n : ℝ) * (x - 1) = -(n : ℝ) * x + (n : ℝ) by ring, eTor_add_int]
      rw [hper, sub_self, zero_div, mul_zero, zero_mul]
    · intro h; exact absurd h0 h
  rw [hsum] at h1
  exact Complex.ofReal_injective h1

/-- Pointwise Fejer majorant for the periodic indicator of `[a, b]` (`0 <= b - a <= 1 - 2*delta`):
    for all `x` whose fractional representative lies in `[a, b]`, `1 <= ∫_{a-δ}^{b+δ} F_M(x-u) du + 1/(4*M*δ^2)`. -/
lemma one_le_fejerInterval_majorant {M : ℕ} (hM : 1 ≤ M) {a b δ x : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 4) (hab : a ≤ b) (hba : b - a ≤ 1 - 2 * δ)
    (hx : ∃ m : ℤ, a ≤ x - (m : ℝ) ∧ x - (m : ℝ) ≤ b) :
    1 ≤ (∫ u in (a - δ)..(b + δ), fejerKernel M (x - u)) + 1 / (4 * (M : ℝ) * δ ^ 2) := by
  rcases hx with ⟨m, hxm_lo, hxm_hi⟩
  -- Shift by integer `m`: `fejerKernel M (x - u) = fejerKernel M ((x - m) - u)`.
  set y : ℝ := x - (m : ℝ)
  have hshift : ∫ u in (a - δ)..(b + δ), fejerKernel M (x - u) =
      ∫ u in (a - δ)..(b + δ), fejerKernel M (y - u) := by
    refine intervalIntegral.integral_congr fun u _ => ?_
    have : x - u = (y - u) + (m : ℝ) := by dsimp only [y]; ring
    rw [this, fejerKernel_periodic]
  rw [hshift]
  -- On `[y - 1/2, y + 1/2]`, `∫_{y - 1/2}^{y + 1/2} F_M(y - u) du = 1`.
  have hcont : Continuous (fun u : ℝ => fejerKernel M (y - u)) := by
    have hfn : (fun u : ℝ => fejerKernel M (y - u)) =
        fun u : ℝ => ‖∑ k ∈ Finset.range M, eTor ((k : ℝ) * (y - u))‖ ^ 2 / (M : ℝ) := by
      ext u; unfold fejerKernel; simp [show M ≠ 0 by omega]
    rw [hfn]
    unfold eTor
    fun_prop
  have hunit : ∫ u in (y - 1 / 2)..(y + 1 / 2), fejerKernel M (y - u) = 1 := by
    have h1 := integral_fejerKernel_unit hM (y + 1 / 2)
    have hper : ∀ u : ℝ, fejerKernel M (y + 1 / 2 - u) = fejerKernel M (y - (u - 1 / 2)) := by
      intro u; congr 1; ring
    have h2 : ∫ u in (y - 1 / 2)..(y + 1 / 2), fejerKernel M (y - u) =
        ∫ u in (y - 1)..y, fejerKernel M (y - u) := by
      have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable (μ := MeasureTheory.volume) (y - 1) (y - 1 / 2))
        (hcont.intervalIntegrable (μ := MeasureTheory.volume) (y - 1 / 2) y)
      have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable (μ := MeasureTheory.volume) (y - 1 / 2) y)
        (hcont.intervalIntegrable (μ := MeasureTheory.volume) y (y + 1 / 2))
      have hshift_half : ∫ u in y..(y + 1 / 2), fejerKernel M (y - u) =
          ∫ u in (y - 1)..(y - 1 / 2), fejerKernel M (y - u) := by
        have hcomp := intervalIntegral.integral_comp_sub_right
          (f := fun u : ℝ => fejerKernel M (y - u)) (1 : ℝ) (a := y) (b := y + 1 / 2)
        have hring1 : y + 1 / 2 - 1 = y - 1 / 2 := by ring
        rw [hring1] at hcomp
        rw [← hcomp]
        refine intervalIntegral.integral_congr fun u _ => ?_
        have : y - (u - 1) = (y - u) + ((1 : ℤ) : ℝ) := by push_cast; ring
        rw [this, fejerKernel_periodic]
      linarith
    rw [h2, integral_fejerKernel_unit hM y]
  -- Since `[y - δ, y + δ] ⊆ [a - δ, b + δ]` and `[y - δ, y + δ] ⊆ [y - 1/2, y + 1/2]`:
  have hsub_in : ∫ u in (y - δ)..(y + δ), fejerKernel M (y - u) ≤
      ∫ u in (a - δ)..(b + δ), fejerKernel M (y - u) := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ := MeasureTheory.volume) (a - δ) (y - δ))
      (hcont.intervalIntegrable (μ := MeasureTheory.volume) (y - δ) (y + δ))
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ := MeasureTheory.volume) (a - δ) (y + δ))
      (hcont.intervalIntegrable (μ := MeasureTheory.volume) (y + δ) (b + δ))
    have hnn1 : 0 ≤ ∫ u in (a - δ)..(y - δ), fejerKernel M (y - u) :=
      intervalIntegral.integral_nonneg (by linarith) fun u _ => fejerKernel_nonneg M _
    have hnn2 : 0 ≤ ∫ u in (y + δ)..(b + δ), fejerKernel M (y - u) :=
      intervalIntegral.integral_nonneg (by linarith) fun u _ => fejerKernel_nonneg M _
    linarith
  -- Bound the complement of `[y - δ, y + δ]` inside `[y - 1/2, y + 1/2]` by `1 / (4 * M * δ^2)`.
  have htail_L : ∫ u in (y - 1 / 2)..(y - δ), fejerKernel M (y - u) ≤
      ((1 / 2 - δ) : ℝ) * (1 / (4 * (M : ℝ) * δ ^ 2)) := by
    have hbd : ∀ u ∈ Set.Icc (y - 1 / 2) (y - δ),
        fejerKernel M (y - u) ≤ 1 / (4 * (M : ℝ) * δ ^ 2) := by
      intro u hu
      refine fejerKernel_le_of_dist hM hδ0 fun k => ?_
      have hlo : δ ≤ y - u := by linarith [hu.2]
      have hhi : y - u ≤ 1 / 2 := by linarith [hu.1]
      rcases lt_trichotomy k 0 with hk | rfl | hk
      · have hk1 : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
        rw [abs_of_nonneg (by linarith)]; linarith
      · simp only [Int.cast_zero, sub_zero]
        rw [abs_of_nonneg (by linarith)]; exact hlo
      · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
        have hnp : y - u - (k : ℝ) ≤ 0 := by linarith
        rw [abs_of_nonpos hnp]; linarith
    have hci : IntervalIntegrable (fun _ : ℝ => 1 / (4 * (M : ℝ) * δ ^ 2)) MeasureTheory.volume
        (y - 1 / 2) (y - δ) := intervalIntegrable_const
    have hle := intervalIntegral.integral_mono_on (by linarith)
      (hcont.intervalIntegrable _ _) hci hbd
    rw [intervalIntegral.integral_const, smul_eq_mul] at hle
    calc ∫ u in (y - 1 / 2)..(y - δ), fejerKernel M (y - u)
        ≤ (y - δ - (y - 1 / 2)) * (1 / (4 * (M : ℝ) * δ ^ 2)) := hle
      _ = ((1 / 2 - δ) : ℝ) * (1 / (4 * (M : ℝ) * δ ^ 2)) := by ring
  have htail_R : ∫ u in (y + δ)..(y + 1 / 2), fejerKernel M (y - u) ≤
      ((1 / 2 - δ) : ℝ) * (1 / (4 * (M : ℝ) * δ ^ 2)) := by
    have hbd : ∀ u ∈ Set.Icc (y + δ) (y + 1 / 2),
        fejerKernel M (y - u) ≤ 1 / (4 * (M : ℝ) * δ ^ 2) := by
      intro u hu
      refine fejerKernel_le_of_dist hM hδ0 fun k => ?_
      have hlo : -1 / 2 ≤ y - u := by linarith [hu.2]
      have hhi : y - u ≤ -δ := by linarith [hu.1]
      rcases lt_trichotomy k 0 with hk | rfl | hk
      · have hk1 : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
        have hnn : 0 ≤ y - u - (k : ℝ) := by linarith
        rw [abs_of_nonneg hnn]; linarith
      · simp only [Int.cast_zero, sub_zero]
        rw [abs_of_nonpos (by linarith)]; linarith
      · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
        have hnp : y - u - (k : ℝ) ≤ 0 := by linarith
        rw [abs_of_nonpos hnp]; linarith
    have hci : IntervalIntegrable (fun _ : ℝ => 1 / (4 * (M : ℝ) * δ ^ 2)) MeasureTheory.volume
        (y + δ) (y + 1 / 2) := intervalIntegrable_const
    have hle := intervalIntegral.integral_mono_on (by linarith)
      (hcont.intervalIntegrable _ _) hci hbd
    rw [intervalIntegral.integral_const, smul_eq_mul] at hle
    calc ∫ u in (y + δ)..(y + 1 / 2), fejerKernel M (y - u)
        ≤ (y + 1 / 2 - (y + δ)) * (1 / (4 * (M : ℝ) * δ ^ 2)) := hle
      _ = ((1 / 2 - δ) : ℝ) * (1 / (4 * (M : ℝ) * δ ^ 2)) := by ring
  have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := MeasureTheory.volume) (y - 1 / 2) (y - δ))
    (hcont.intervalIntegrable (μ := MeasureTheory.volume) (y - δ) (y + δ))
  have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := MeasureTheory.volume) (y - 1 / 2) (y + δ))
    (hcont.intervalIntegrable (μ := MeasureTheory.volume) (y + δ) (y + 1 / 2))
  have hsum_tail : (1 / 2 - δ) * (1 / (4 * (M : ℝ) * δ ^ 2)) +
      (1 / 2 - δ) * (1 / (4 * (M : ℝ) * δ ^ 2)) ≤ 1 / (4 * (M : ℝ) * δ ^ 2) := by
    have hnn : 0 ≤ 1 / (4 * (M : ℝ) * δ ^ 2) := by positivity
    nlinarith
  linarith

/-- Pointwise Fejer minorant for the periodic indicator of `[a, b]`:
    for all `x` whose fractional representative lies OUTSIDE `[a, b]`,
    `∫_{a+δ}^{b-δ} F_M(x - u) du <= 1 / (4 * M * δ^2)`. -/
lemma fejerInterval_minorant_le {M : ℕ} (hM : 1 ≤ M) {a b δ x : ℝ}
    (hδ0 : 0 < δ) (hδ1 : 2 * δ ≤ b - a) (hba : b - a ≤ 1)
    (hx_out : ∀ m : ℤ, ¬ (a ≤ x - (m : ℝ) ∧ x - (m : ℝ) ≤ b)) :
    (∫ u in (a + δ)..(b - δ), fejerKernel M (x - u)) ≤ 1 / (4 * (M : ℝ) * δ ^ 2) := by
  have hcont : Continuous (fun u : ℝ => fejerKernel M (x - u)) := by
    have hfn : (fun u : ℝ => fejerKernel M (x - u)) =
        fun u : ℝ => ‖∑ k ∈ Finset.range M, eTor ((k : ℝ) * (x - u))‖ ^ 2 / (M : ℝ) := by
      ext u; unfold fejerKernel; simp [show M ≠ 0 by omega]
    rw [hfn]
    unfold eTor
    fun_prop
  have hbd : ∀ u ∈ Set.Icc (a + δ) (b - δ),
      fejerKernel M (x - u) ≤ 1 / (4 * (M : ℝ) * δ ^ 2) := by
    intro u hu
    refine fejerKernel_le_of_dist hM hδ0 fun m => ?_
    by_contra hlt
    push Not at hlt
    have habs := abs_lt.mp hlt
    exact hx_out m ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hci : IntervalIntegrable (fun _ : ℝ => 1 / (4 * (M : ℝ) * δ ^ 2)) MeasureTheory.volume
      (a + δ) (b - δ) := intervalIntegrable_const
  have hle := intervalIntegral.integral_mono_on (by linarith)
    (hcont.intervalIntegrable _ _) hci hbd
  have hlen : b - δ - (a + δ) ≤ 1 := by linarith
  have hnn : 0 ≤ 1 / (4 * (M : ℝ) * δ ^ 2) := by positivity
  have hmul : (b - δ - (a + δ)) * (1 / (4 * (M : ℝ) * δ ^ 2)) ≤ 1 / (4 * (M : ℝ) * δ ^ 2) := by
    nlinarith
  rw [intervalIntegral.integral_const, smul_eq_mul] at hle
  exact le_trans hle hmul

/-! ## Section 2: Finite Abelian Group Structure & Dual Orthogonality on `cubicUnitResidues M` -/

/-- The finite multiplicative unit residue group `(Z[2^(1/3)] / M Z[2^(1/3)])^x`. -/
abbrev CubicUnitGroup (M : ℕ) := { r : CubicInt // r ∈ cubicUnitResidues M }

lemma one_mod_mem_cubicUnitResidues {M : ℕ} (hM : 1 ≤ M) :
    cubicMod M 1 ∈ cubicUnitResidues M := by
  refine Finset.mem_filter.mpr ⟨cubicMod_mem_cubicResidueFinset hM 1, ?_⟩
  rw [← coprime_norm_of_cubicCongr (cubicCongr_cubicMod 1), CubicInt.norm_one]
  simp

private lemma cubicMod_eq_of_congr {M : ℕ} (hM : 1 ≤ M) {x y : CubicInt}
    (h : cubicCongr M x y) : cubicMod M x = cubicMod M y :=
  cubicMod_eq_of_cubicCongr (cubicMod_mem_cubicResidueFinset hM x)
    (cubicMod_mem_cubicResidueFinset hM y)
    (cubicCongr_trans (cubicCongr_symm (cubicCongr_cubicMod x))
      (cubicCongr_trans h (cubicCongr_cubicMod y)))

/-- Finite `CommMonoid` structure on `CubicUnitGroup M` via `cubicMod M`. -/
def cubicUnitCommMonoid (M : ℕ) (hM : 1 ≤ M) : CommMonoid (CubicUnitGroup M) where
  one := ⟨cubicMod M 1, one_mod_mem_cubicUnitResidues hM⟩
  mul r₁ r₂ := ⟨cubicMod M (r₁.1 * r₂.1), cubicMod_mul_bij hM r₁.2 r₂.1 r₂.2⟩
  mul_assoc r₁ r₂ r₃ := by
    apply Subtype.ext
    change cubicMod M (cubicMod M (r₁.1 * r₂.1) * r₃.1) =
      cubicMod M (r₁.1 * cubicMod M (r₂.1 * r₃.1))
    refine cubicMod_eq_of_congr hM ?_
    have h1 : cubicCongr M (cubicMod M (r₁.1 * r₂.1) * r₃.1) ((r₁.1 * r₂.1) * r₃.1) :=
      cubicCongr_mul (cubicCongr_symm (cubicCongr_cubicMod _)) (cubicCongr_refl M _)
    have h2 : cubicCongr M (r₁.1 * cubicMod M (r₂.1 * r₃.1)) (r₁.1 * (r₂.1 * r₃.1)) :=
      cubicCongr_mul (cubicCongr_refl M _) (cubicCongr_symm (cubicCongr_cubicMod _))
    rw [mul_assoc] at h1
    exact cubicCongr_trans h1 (cubicCongr_symm h2)
  one_mul r := by
    apply Subtype.ext
    change cubicMod M (cubicMod M 1 * r.1) = r.1
    have h1 : cubicCongr M (cubicMod M 1 * r.1) r.1 := by
      have hc := cubicCongr_mul (cubicCongr_symm (cubicCongr_cubicMod (M := M) 1)) (cubicCongr_refl M r.1)
      simpa using hc
    have h2 := cubicMod_eq_of_congr hM h1
    have hr_mod : cubicMod M r.1 = r.1 := by
      have hr_mem := (Finset.mem_filter.mp r.2).1
      rw [mem_cubicResidueFinset_iff] at hr_mem
      exact CubicInt.ext
        (Int.emod_eq_of_lt hr_mem.1.1 hr_mem.1.2)
        (Int.emod_eq_of_lt hr_mem.2.1.1 hr_mem.2.1.2)
        (Int.emod_eq_of_lt hr_mem.2.2.1 hr_mem.2.2.2)
    rw [h2, hr_mod]
  mul_one r := by
    apply Subtype.ext
    change cubicMod M (r.1 * cubicMod M 1) = r.1
    have h1 : cubicCongr M (r.1 * cubicMod M 1) r.1 := by
      have hc := cubicCongr_mul (cubicCongr_refl M r.1) (cubicCongr_symm (cubicCongr_cubicMod (M := M) 1))
      simpa using hc
    have h2 := cubicMod_eq_of_congr hM h1
    have hr_mod : cubicMod M r.1 = r.1 := by
      have hr_mem := (Finset.mem_filter.mp r.2).1
      rw [mem_cubicResidueFinset_iff] at hr_mem
      exact CubicInt.ext
        (Int.emod_eq_of_lt hr_mem.1.1 hr_mem.1.2)
        (Int.emod_eq_of_lt hr_mem.2.1.1 hr_mem.2.1.2)
        (Int.emod_eq_of_lt hr_mem.2.2.1 hr_mem.2.2.2)
    rw [h2, hr_mod]
  mul_comm r₁ r₂ := by
    apply Subtype.ext
    change cubicMod M (r₁.1 * r₂.1) = cubicMod M (r₂.1 * r₁.1)
    rw [mul_comm]

/-- Finite `CommGroup` structure on `CubicUnitGroup M`. -/
def cubicUnitCommGroup (M : ℕ) (hM : 1 ≤ M) : CommGroup (CubicUnitGroup M) :=
  letI : CommMonoid (CubicUnitGroup M) := cubicUnitCommMonoid M hM
  have hex_inv : ∀ a : CubicUnitGroup M, ∃ b : CubicUnitGroup M, b * a = 1 := fun a => by
    have hinj : Function.Injective (fun b : CubicUnitGroup M => a * b) := fun b c h => by
      have hval : cubicMod M (a.1 * b.1) = cubicMod M (a.1 * c.1) := congrArg Subtype.val h
      exact Subtype.ext (cubicMod_mul_inj hM a.2 b.2 c.2 hval)
    have hsurj : Function.Surjective (fun b : CubicUnitGroup M => a * b) :=
      Finite.injective_iff_surjective.mp hinj
    obtain ⟨b, hb⟩ := hsurj 1
    exact ⟨b, by rwa [mul_comm]⟩
  { cubicUnitCommMonoid M hM with
    inv := fun a => Classical.choose (hex_inv a)
    inv_mul_cancel := fun a => Classical.choose_spec (hex_inv a) }

/-- Construct a `RayChar M` from any group homomorphism `φ : CubicUnitGroup M →* ℂ`
    taking values on the unit circle. -/
def rayCharOfHom {M : ℕ} (hM : 1 ≤ M)
    (φ : @MonoidHom (CubicUnitGroup M) ℂ (cubicUnitCommGroup M hM).toMulOneClass.toMulOne _)
    (hnorm : ∀ u : CubicUnitGroup M, ‖φ u‖ = 1) : RayChar M :=
  letI : CommGroup (CubicUnitGroup M) := cubicUnitCommGroup M hM
  { val := fun z =>
      if h : Nat.Coprime z.norm.natAbs M then
        φ ⟨cubicMod M z, Finset.mem_filter.mpr
          ⟨cubicMod_mem_cubicResidueFinset hM z,
            (coprime_norm_of_cubicCongr (cubicCongr_cubicMod z)).mp h⟩⟩
      else 0
    map_one := by
      have h1 : Nat.Coprime (1 : CubicInt).norm.natAbs M := by simp [CubicInt.norm_one]
      rw [dif_pos h1]
      exact φ.map_one
    map_mul := fun x y => by
      by_cases hx : Nat.Coprime x.norm.natAbs M
      · by_cases hy : Nat.Coprime y.norm.natAbs M
        · have hxy : Nat.Coprime (x * y).norm.natAbs M := by
            rw [CubicInt.norm_mul, Int.natAbs_mul]; exact hx.mul_left hy
          rw [dif_pos hxy, dif_pos hx, dif_pos hy]
          rw [← φ.map_mul]
          congr 1
          apply Subtype.ext
          change cubicMod M (x * y) = cubicMod M (cubicMod M x * cubicMod M y)
          exact cubicMod_eq_of_congr hM
            (cubicCongr_mul (cubicCongr_cubicMod x) (cubicCongr_cubicMod y))
        · have hxy : ¬ Nat.Coprime (x * y).norm.natAbs M := by
            rw [CubicInt.norm_mul, Int.natAbs_mul, Nat.coprime_mul_iff_left]
            exact fun h => hy h.2
          rw [dif_neg hxy, dif_neg hy, mul_zero]
      · have hxy : ¬ Nat.Coprime (x * y).norm.natAbs M := by
          rw [CubicInt.norm_mul, Int.natAbs_mul, Nat.coprime_mul_iff_left]
          exact fun h => hx h.1
        rw [dif_neg hxy, dif_neg hx, zero_mul]
    periodic := fun x y hcongr => by
      by_cases hx : Nat.Coprime x.norm.natAbs M
      · have hy : Nat.Coprime y.norm.natAbs M := (coprime_norm_of_cubicCongr hcongr).mp hx
        rw [dif_pos hx, dif_pos hy]
        congr 1
        apply Subtype.ext
        exact cubicMod_eq_of_congr hM hcongr
      · have hy : ¬ Nat.Coprime y.norm.natAbs M := fun h => hx ((coprime_norm_of_cubicCongr hcongr).mpr h)
        rw [dif_neg hx, dif_neg hy]
    eq_zero_of_not_coprime := fun x hx => dif_neg hx
    norm_eq_one_of_coprime := fun x hx => by
      rw [dif_pos hx]
      exact hnorm _ }

/-- Elementary character orthogonality on `ZMod m` (`m >= 1`). -/
lemma sum_zmod_eTor_eq {m : ℕ} (hm : 1 ≤ m) [NeZero m] (x : ZMod m) :
    ∑ a : ZMod m, eTor (((a.val * x.val : ℕ) : ℝ) / (m : ℝ)) =
      if x = 0 then (m : ℂ) else 0 := by
  by_cases hx : x = 0
  · subst hx
    simp [eTor_zero]
  · rw [if_neg hx]
    have hx_pos : 0 < x.val := Nat.pos_of_ne_zero fun h0 => hx ((ZMod.val_eq_zero x).mp h0)
    have hx_lt : x.val < m := x.val_lt
    set ζ : ℂ := eTor ((x.val : ℝ) / (m : ℝ))
    have hζ_ne : ζ ≠ 1 := by
      intro h1
      have hge := norm_eTor_sub_one_ge (t := (x.val : ℝ) / (m : ℝ)) (δ := 1 / (m : ℝ)) fun k => by
        have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
        have hx1 : (1 : ℝ) ≤ (x.val : ℝ) := by exact_mod_cast hx_pos
        have hxm : (x.val : ℝ) ≤ (m : ℝ) - 1 := by exact_mod_cast (show x.val ≤ m - 1 by omega)
        rcases le_or_gt k 0 with hk | hk
        · have hk0 : (k : ℝ) ≤ 0 := by exact_mod_cast hk
          rw [abs_of_nonneg (by nlinarith [div_pos (by linarith : (0 : ℝ) < (x.val : ℝ)) hmpos])]
          have : 1 / (m : ℝ) ≤ (x.val : ℝ) / (m : ℝ) := div_le_div_of_nonneg_right hx1 hmpos.le
          linarith
        · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
          have hlt1 : (x.val : ℝ) / (m : ℝ) ≤ 1 - 1 / (m : ℝ) := by
            rw [le_sub_iff_add_le, ← add_div, div_le_one hmpos]; linarith
          have hnp : (x.val : ℝ) / (m : ℝ) - (k : ℝ) ≤ 0 := by
            have : 1 / (m : ℝ) ≥ 0 := by positivity
            linarith
          rw [abs_of_nonpos hnp]
          linarith
      change 4 * (1 / (m : ℝ)) ≤ ‖ζ - 1‖ at hge
      rw [h1, sub_self, norm_zero] at hge
      have : (0 : ℝ) < 4 * (1 / (m : ℝ)) := by positivity
      linarith
    have hζ_pow : ζ ^ m = 1 := by
      dsimp only [ζ]
      rw [← eTor_mul_nat, mul_div_cancel₀ _ (by exact_mod_cast (show m ≠ 0 by omega)),
        show (x.val : ℝ) = ((x.val : ℤ) : ℝ) by push_cast; rfl, eTor_int]
    have hsum_eq : ∑ a : ZMod m, eTor (((a.val * x.val : ℕ) : ℝ) / (m : ℝ)) =
        ∑ k ∈ Finset.range m, ζ ^ k := by
      refine Finset.sum_bij (fun (a : ZMod m) _ => a.val)
        (fun a _ => Finset.mem_range.mpr a.val_lt)
        (fun a₁ _ a₂ _ h => ZMod.val_injective m h)
        (fun k hk => ⟨(k : ZMod m), Finset.mem_univ _, ZMod.val_natCast_of_lt (Finset.mem_range.mp hk)⟩)
        (fun a _ => ?_)
      dsimp only [ζ]
      rw [← eTor_mul_nat]
      congr 1
      rw [Nat.cast_mul, mul_div_assoc]
    rw [hsum_eq]
    have hgeom := geom_sum_mul ζ m
    rw [hζ_pow, sub_self] at hgeom
    exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hζ_ne)

private lemma sum_pi_zmod_eTor_eq {J : Type*} [Fintype J] [DecidableEq J]
    {m : J → ℕ} (hm : ∀ j, 1 ≤ m j) [∀ j, NeZero (m j)]
    (x : (j : J) → ZMod (m j)) :
    (∑ a : (j : J) → ZMod (m j),
        ∏ j : J, eTor ((((a j).val * (x j).val : ℕ) : ℝ) / (m j : ℝ))) =
      ∏ j : J, if x j = 0 then (m j : ℂ) else 0 := by
  let f : ∀ j : J, ZMod (m j) → ℂ :=
    fun j b => eTor ((((b.val * (x j).val : ℕ) : ℝ) / (m j : ℝ)))
  have hprod : (∑ a : (j : J) → ZMod (m j), ∏ j : J, f j (a j)) =
      ∏ j : J, ∑ b : ZMod (m j), f j b :=
    (Fintype.prod_sum f).symm
  change (∑ a : (j : J) → ZMod (m j), ∏ j : J, f j (a j)) = _
  rw [hprod]
  exact Finset.prod_congr rfl fun j _ => sum_zmod_eTor_eq (hm j) (x j)

set_option maxHeartbeats 400000 in
/-- **Full Ray-Class Character Orthogonality**: for every `M >= 1`, there exists an explicit
    finite index type `ι` and a family `χ : ι → RayChar M` with:
    1. `Fintype.card ι = (cubicUnitResidues M).card`,
    2. a unique trivial character `i₀ : ι` (`¬ (χ i₀).isNontrivial`, and `(χ i).isNontrivial` for `i ≠ i₀`),
    3. exact orthogonality for every `r ∈ cubicUnitResidues M` and `z : CubicInt`:
       `∑ i : ι, star ((χ i).val r) * (χ i).val z =
          if cubicCongr M z r then ((cubicUnitResidues M).card : ℂ) else 0`. -/
theorem exists_rayChar_orthogonality {M : ℕ} (hM : 1 ≤ M) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (χ : ι → RayChar M) (i₀ : ι),
      Fintype.card ι = (cubicUnitResidues M).card ∧
      ¬ (χ i₀).isNontrivial ∧
      (∀ i : ι, i ≠ i₀ → (χ i).isNontrivial) ∧
      (∀ r ∈ cubicUnitResidues M, ∀ z : CubicInt,
        ∑ i : ι, star ((χ i).val r) * (χ i).val z =
          if cubicCongr M z r then ((cubicUnitResidues M).card : ℂ) else 0) := by
  let _ : CommGroup (CubicUnitGroup M) := cubicUnitCommGroup M hM
  obtain ⟨J, hJfin, p, hp, e, ⟨iso⟩⟩ :=
    AddCommGroup.equiv_directSum_zmod_of_finite (Additive (CubicUnitGroup M))
  let _ : Fintype J := hJfin
  let _ : DecidableEq J := Classical.decEq J
  set m : J → ℕ := fun j => p j ^ e j
  have hm_pos : ∀ j : J, 1 ≤ m j := fun j => Nat.one_le_pow _ _ (hp j).pos
  have _ : ∀ j : J, NeZero (m j) := fun j => ⟨by have := hm_pos j; omega⟩
  -- Dual index type `ι := (j : J) → ZMod (m j)`.
  let ι := (j : J) → ZMod (m j)
  -- Character homomorphism for each `a : ι`.
  let homOf : ι → (CubicUnitGroup M →* ℂ) := fun a =>
    { toFun := fun u => ∏ j : J, eTor ((((a j).val * (iso (Additive.ofMul u) j).val : ℕ) : ℝ) / (m j : ℝ))
      map_one' := by
        have h0 : iso (Additive.ofMul (1 : CubicUnitGroup M)) = 0 := map_zero iso
        refine Finset.prod_eq_one fun j _ => ?_
        have hj : iso (Additive.ofMul (1 : CubicUnitGroup M)) j = 0 := by
          simpa using congrArg (fun f => f j) h0
        simp [hj, eTor_zero]
      map_mul' := fun u v => by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [← eTor_add]
        have hadd : iso (Additive.ofMul (u * v)) j =
            iso (Additive.ofMul u) j + iso (Additive.ofMul v) j := by
          have := map_add iso (Additive.ofMul u) (Additive.ofMul v)
          simpa using congrArg (fun f => f j) this
        rw [hadd]
        have hmod : (((iso (Additive.ofMul u) j + iso (Additive.ofMul v) j).val : ℤ)) ≡
            ((iso (Additive.ofMul u) j).val : ℤ) + ((iso (Additive.ofMul v) j).val : ℤ) [ZMOD (m j : ℤ)] := by
          rw [ZMod.val_add]
          exact_mod_cast Nat.mod_modEq _ (m j)
        rcases Int.modEq_iff_dvd.mp hmod with ⟨q, hq⟩
        have hmul_q : (((a j).val * (iso (Additive.ofMul u) j + iso (Additive.ofMul v) j).val : ℕ) : ℝ) / (m j : ℝ) =
            (((a j).val * (iso (Additive.ofMul u) j).val : ℕ) : ℝ) / (m j : ℝ) +
            (((a j).val * (iso (Additive.ofMul v) j).val : ℕ) : ℝ) / (m j : ℝ) +
            (((-(a j).val * q : ℤ) : ℝ)) := by
          have hqR : (((iso (Additive.ofMul u) j + iso (Additive.ofMul v) j).val : ℝ)) =
              ((iso (Additive.ofMul u) j).val : ℝ) + ((iso (Additive.ofMul v) j).val : ℝ) - (m j : ℝ) * (q : ℝ) := by
            have hq' : (((iso (Additive.ofMul u) j + iso (Additive.ofMul v) j).val : ℤ) : ℝ) =
                (((iso (Additive.ofMul u) j).val : ℤ) + ((iso (Additive.ofMul v) j).val : ℤ) - (m j : ℤ) * q : ℤ) := by
              have hq_int : ((iso (Additive.ofMul u) j + iso (Additive.ofMul v) j).val : ℤ) =
                  ((iso (Additive.ofMul u) j).val : ℤ) + ((iso (Additive.ofMul v) j).val : ℤ) - (m j : ℤ) * q := by
                linarith
              exact_mod_cast hq_int
            push_cast at hq' ⊢
            linarith
          have hmne : (m j : ℝ) ≠ 0 := by exact_mod_cast (show m j ≠ 0 by have := hm_pos j; omega)
          push_cast
          rw [hqR]
          field_simp [hmne]
          ring
        rw [hmul_q, eTor_add_int] }
  have hnorm : ∀ a : ι, ∀ u : CubicUnitGroup M, ‖homOf a u‖ = 1 := fun a u => by
    change ‖∏ j : J, eTor _‖ = 1
    rw [norm_prod]
    exact Finset.prod_eq_one fun j _ => norm_eTor _
  let χ : ι → RayChar M := fun a => rayCharOfHom hM (homOf a) (hnorm a)
  -- Helper: evaluate `(χ a).val r` for `r ∈ cubicUnitResidues M`.
  have hval_unit : ∀ (a : ι) (u : CubicUnitGroup M), (χ a).val u.1 = homOf a u := by
    intro a u
    have hcop : Nat.Coprime u.1.norm.natAbs M := (Finset.mem_filter.mp u.2).2
    change (if h : Nat.Coprime u.1.norm.natAbs M then _ else 0) = _
    rw [dif_pos hcop]
    congr 1
    apply Subtype.ext
    have hr_mem := (Finset.mem_filter.mp u.2).1
    rw [mem_cubicResidueFinset_iff] at hr_mem
    exact CubicInt.ext
      (Int.emod_eq_of_lt hr_mem.1.1 hr_mem.1.2)
      (Int.emod_eq_of_lt hr_mem.2.1.1 hr_mem.2.1.2)
      (Int.emod_eq_of_lt hr_mem.2.2.1 hr_mem.2.2.2)
  -- Cardinality `Fintype.card ι = (cubicUnitResidues M).card`.
  have hcard : Fintype.card ι = (cubicUnitResidues M).card := by
    have h1 : Fintype.card (CubicUnitGroup M) = (cubicUnitResidues M).card := Fintype.card_coe _
    let e_pi : CubicUnitGroup M ≃ ι :=
      (Additive.ofMul.trans iso.toEquiv).trans DFinsupp.equivFunOnFintype
    have h2 : Fintype.card (CubicUnitGroup M) = Fintype.card ι := Fintype.card_congr e_pi
    omega
  -- Orthogonality sum over `a : ι` for any `u : CubicUnitGroup M`.
  have horth_u : ∀ u : CubicUnitGroup M,
      ∑ a : ι, homOf a u = if u = 1 then (Fintype.card ι : ℂ) else 0 := by
    intro u
    change ∑ a : (j : J) → ZMod (m j),
      ∏ j : J, eTor ((((a j).val * (iso (Additive.ofMul u) j).val : ℕ) : ℝ) / (m j : ℝ)) = _
    rw [sum_pi_zmod_eTor_eq hm_pos (fun j => iso (Additive.ofMul u) j)]
    by_cases hu : u = 1
    · subst hu
      rw [if_pos rfl]
      have h0 : ∀ j : J, iso (Additive.ofMul (1 : CubicUnitGroup M)) j = 0 := fun j => by
        have := map_zero iso; simpa using congrArg (fun f => f j) this
      simp only [h0, ↓reduceIte]
      have hc : (Fintype.card ι : ℂ) = ∏ j : J, (m j : ℂ) := by
        have hnat : Fintype.card ι = ∏ j : J, m j := by
          rw [Fintype.card_pi]
          exact Finset.prod_congr rfl fun j _ => ZMod.card (m j)
        rw [hnat, Nat.cast_prod]
      exact hc.symm
    · rw [if_neg hu]
      have hne0 : iso (Additive.ofMul u) ≠ 0 := by
        intro h0
        apply hu
        have h1 : Additive.ofMul u = 0 := iso.injective (h0.trans (map_zero iso).symm)
        exact h1
      have hex : ∃ j : J, iso (Additive.ofMul u) j ≠ 0 := by
        by_contra hall
        push Not at hall
        apply hne0
        ext j; exact hall j
      rcases hex with ⟨j₀, hj₀⟩
      exact Finset.prod_eq_zero (Finset.mem_univ j₀) (if_neg hj₀)
  refine ⟨ι, inferInstance, inferInstance, χ, (0 : ι), hcard, ?_, ?_, ?_⟩
  · -- `χ 0` is trivial.
    intro ⟨r, hr, hne⟩
    apply hne
    rw [hval_unit 0 ⟨r, hr⟩]
    change ∏ j : J, eTor _ = 1
    exact Finset.prod_eq_one fun j _ => by
      have h0j : ((0 : ι) j).val = 0 := ZMod.val_zero
      simp [h0j, eTor_zero]
  · -- For `a ≠ 0`, `χ a` is nontrivial.
    intro a ha
    by_contra htriv
    have hall1 : ∀ u : CubicUnitGroup M, homOf a u = 1 := by
      intro u
      have h1 : (χ a).val u.1 = 1 := by
        by_contra hne
        exact htriv ⟨u.1, u.2, hne⟩
      rwa [hval_unit a u] at h1
    have hex : ∃ j : J, a j ≠ 0 := by
      by_contra h0; push Not at h0; exact ha (funext h0)
    rcases hex with ⟨j₀, hj₀⟩
    -- Take `u = iso⁻¹ (single j₀ 1)`.
    let x₀ : DirectSum J fun j => ZMod (m j) := DirectSum.of (fun j => ZMod (m j)) j₀ 1
    let u₀ : CubicUnitGroup M := Additive.toMul (iso.symm x₀)
    have hu₀_val : iso (Additive.ofMul u₀) = x₀ := by simp [u₀]
    have hprod1 := hall1 u₀
    change ∏ j : J, eTor _ = 1 at hprod1
    rw [hu₀_val] at hprod1
    have hsingle : ∏ j : J, eTor ((((a j).val * (x₀ j).val : ℕ) : ℝ) / (m j : ℝ)) =
        eTor ((((a j₀).val * (1 : ZMod (m j₀)).val : ℕ) : ℝ) / (m j₀ : ℝ)) := by
      rw [Finset.prod_eq_single j₀]
      · dsimp only [x₀]
        rw [DirectSum.of_eq_same]
      · intro j _ hj
        have hx0 : x₀ j = 0 := DirectSum.of_eq_of_ne j₀ j 1 hj
        simp [hx0, eTor_zero]
      · intro h; exact absurd (Finset.mem_univ j₀) h
    rw [hsingle] at hprod1
    -- Since `a j₀ ≠ 0`, `m j₀ ≥ 2`, so `(1 : ZMod (m j₀)).val = 1` and `0 < (a j₀).val < m j₀`.
    have hm2 : 2 ≤ m j₀ := by
      by_contra hlt
      have hm1 : m j₀ = 1 := by have := hm_pos j₀; omega
      have : Subsingleton (ZMod (m j₀)) := by rw [hm1]; infer_instance
      exact hj₀ (Subsingleton.elim _ _)
    have h1val : (1 : ZMod (m j₀)).val = 1 := by
      haveI : Fact (1 < m j₀) := ⟨by omega⟩
      exact ZMod.val_one (m j₀)
    rw [h1val, mul_one] at hprod1
    have ha_pos : 0 < (a j₀).val := Nat.pos_of_ne_zero fun h0 => hj₀ ((ZMod.val_eq_zero _).mp h0)
    have ha_lt : (a j₀).val < m j₀ := (a j₀).val_lt
    have hge := norm_eTor_sub_one_ge (t := ((a j₀).val : ℝ) / (m j₀ : ℝ)) (δ := 1 / (m j₀ : ℝ)) fun k => by
      have hmpos : (0 : ℝ) < (m j₀ : ℝ) := by exact_mod_cast hm_pos j₀
      have ha1 : (1 : ℝ) ≤ ((a j₀).val : ℝ) := by exact_mod_cast ha_pos
      have ham : ((a j₀).val : ℝ) ≤ (m j₀ : ℝ) - 1 := by
        have hstep : ((a j₀).val : ℝ) + 1 ≤ (m j₀ : ℝ) := by
          exact_mod_cast (show (a j₀).val + 1 ≤ m j₀ by omega)
        linarith
      rcases le_or_gt k 0 with hk | hk
      · have hk0 : (k : ℝ) ≤ 0 := by exact_mod_cast hk
        rw [abs_of_nonneg (by nlinarith [div_pos (by linarith : (0 : ℝ) < ((a j₀).val : ℝ)) hmpos])]
        have : 1 / (m j₀ : ℝ) ≤ ((a j₀).val : ℝ) / (m j₀ : ℝ) := div_le_div_of_nonneg_right ha1 hmpos.le
        linarith
      · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
        have hlt1 : ((a j₀).val : ℝ) / (m j₀ : ℝ) ≤ 1 - 1 / (m j₀ : ℝ) := by
          rw [le_sub_iff_add_le, ← add_div, div_le_one hmpos]; linarith
        have hnp : ((a j₀).val : ℝ) / (m j₀ : ℝ) - (k : ℝ) ≤ 0 := by
          have : 1 / (m j₀ : ℝ) ≥ 0 := by positivity
          linarith
        rw [abs_of_nonpos hnp]
        linarith
    rw [hprod1, sub_self, norm_zero] at hge
    have : (0 : ℝ) < 4 * (1 / (m j₀ : ℝ)) := by positivity
    linarith
  · -- Orthogonality for `r ∈ cubicUnitResidues M` and arbitrary `z : CubicInt`.
    intro r hr z
    by_cases hz : Nat.Coprime z.norm.natAbs M
    · set ur : CubicUnitGroup M := ⟨r, hr⟩
      set uz : CubicUnitGroup M := ⟨cubicMod M z, Finset.mem_filter.mpr
        ⟨cubicMod_mem_cubicResidueFinset hM z,
          (coprime_norm_of_cubicCongr (cubicCongr_cubicMod z)).mp hz⟩⟩
      have hterm : ∀ a : ι, star ((χ a).val r) * (χ a).val z = homOf a (ur⁻¹ * uz) := by
        intro a
        have h1 : (χ a).val r = homOf a ur := hval_unit a ur
        have h2 : (χ a).val z = homOf a uz := by
          rw [(χ a).periodic z (cubicMod M z) (cubicCongr_cubicMod z)]
          exact hval_unit a uz
        rw [h1, h2, map_mul, map_inv]
        congr 1
        have hnorm1 : ‖homOf a ur‖ = 1 := hnorm a ur
        have hmul1 : star (homOf a ur) * homOf a ur = 1 := by
          rw [Complex.star_def, mul_comm, Complex.mul_conj', hnorm1]; norm_num
        exact eq_inv_of_mul_eq_one_left hmul1
      simp_rw [hterm]
      rw [horth_u (ur⁻¹ * uz), hcard]
      have hiff : ur⁻¹ * uz = 1 ↔ cubicCongr M z r := by
        rw [inv_mul_eq_one]
        constructor
        · intro heq
          have hval : cubicMod M z = r := (congrArg Subtype.val heq).symm
          rw [← hval]
          exact cubicCongr_cubicMod z
        · intro hcongr
          apply Subtype.ext
          change r = cubicMod M z
          have hr_mod : cubicMod M r = r := by
            have hr_mem := (Finset.mem_filter.mp hr).1
            rw [mem_cubicResidueFinset_iff] at hr_mem
            exact CubicInt.ext
              (Int.emod_eq_of_lt hr_mem.1.1 hr_mem.1.2)
              (Int.emod_eq_of_lt hr_mem.2.1.1 hr_mem.2.1.2)
              (Int.emod_eq_of_lt hr_mem.2.2.1 hr_mem.2.2.2)
          rw [← hr_mod]
          exact cubicMod_eq_of_congr hM (cubicCongr_symm hcongr)
      by_cases h1 : ur⁻¹ * uz = 1
      · rw [if_pos h1, if_pos (hiff.mp h1)]
      · rw [if_neg h1, if_neg (fun h2 => h1 (hiff.mpr h2))]
    · have hnot : ¬ cubicCongr M z r := by
        intro hcongr
        have hr_cop := (Finset.mem_filter.mp hr).2
        exact hz ((coprime_norm_of_cubicCongr hcongr).mpr hr_cop)
      rw [if_neg hnot]
      exact Finset.sum_eq_zero fun a _ => by rw [(χ a).eq_zero_of_not_coprime z hz, mul_zero]

/-! ## Section 3: Untangled Torus Coordinates, Phase Fejer Approximation & SW Sector Asymptotic -/

/-- Untangled log-unit coordinate `u(z) = log(sigmaReal(z)^2 / |sigma1(z)|^2) / (3 * log eps0)`.
    On `inFundDomain z`, this satisfies `0 <= torusU z < 1`. -/
def torusU (z : CubicInt) : ℝ :=
  Real.log ((sigmaReal z) ^ 2 / sigma1NormSq z) / (3 * Real.log eps0)

/-- Untangled angular torus coordinate `v(z) = (arg(sigma1(z)) - phi0 * u(z)) / (2 * pi)`. -/
def torusV (z : CubicInt) : ℝ :=
  ((sigma1 z).arg - phi0 * torusU z) / (2 * Real.pi)

/-- Periodic mod-1 interval membership `∃ m : ℤ, a <= x - m <= b`. -/
def inMod1Interval (a b x : ℝ) : Prop :=
  ∃ m : ℤ, a ≤ x - (m : ℝ) ∧ x - (m : ℝ) ≤ b

lemma torusU_mem_Ico_of_inFundDomain {z : CubicInt} (hz : inFundDomain z) :
    0 ≤ torusU z ∧ torusU z < 1 := by
  have hne : z ≠ 0 := ne_zero_of_inFundDomain hz
  have hs1 : 0 < sigma1NormSq z := sigma1NormSq_pos_of_ne_zero hne
  have heps_gt1 : 1 < eps0 := by linarith [eps0_gt]
  have hlog_pos : 0 < 3 * Real.log eps0 := by
    have := Real.log_pos heps_gt1; linarith
  have hratio_ge1 : 1 ≤ (sigmaReal z) ^ 2 / sigma1NormSq z :=
    (one_le_div hs1).mpr hz.2.1
  have hratio_lt : (sigmaReal z) ^ 2 / sigma1NormSq z < eps0 ^ 3 :=
    (div_lt_iff₀ hs1).mpr hz.2.2
  have hlog_ge0 : 0 ≤ Real.log ((sigmaReal z) ^ 2 / sigma1NormSq z) :=
    Real.log_nonneg hratio_ge1
  have hlog_lt : Real.log ((sigmaReal z) ^ 2 / sigma1NormSq z) < 3 * Real.log eps0 := by
    have hpos : 0 < (sigmaReal z) ^ 2 / sigma1NormSq z := lt_of_lt_of_le zero_lt_one hratio_ge1
    calc Real.log ((sigmaReal z) ^ 2 / sigma1NormSq z)
        < Real.log (eps0 ^ 3) := Real.log_lt_log hpos hratio_lt
      _ = 3 * Real.log eps0 := by rw [Real.log_pow]; norm_num
  unfold torusU
  exact ⟨div_nonneg hlog_ge0 hlog_pos.le, (div_lt_one hlog_pos).mpr hlog_lt⟩

lemma inMod1Interval_iff_Icc_of_Ico {a b u : ℝ} (ha : 0 ≤ a) (hb : b < 1)
    (hu0 : 0 ≤ u) (hu1 : u < 1) :
    inMod1Interval a b u ↔ a ≤ u ∧ u ≤ b := by
  constructor
  · rintro ⟨m, hlo, hhi⟩
    have hm0 : m = 0 := by
      rcases lt_trichotomy m 0 with hm | rfl | hm
      · have hm1 : (m : ℝ) ≤ -1 := by exact_mod_cast (show m ≤ -1 by omega)
        linarith
      · rfl
      · have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
        linarith
    subst hm0
    simp only [Int.cast_zero, sub_zero] at hlo hhi
    exact ⟨hlo, hhi⟩
  · intro ⟨hlo, hhi⟩
    exact ⟨0, by simpa using hlo, by simpa using hhi⟩

lemma grossencharReal_eq_eTor (μ : ℝ) (k : ℤ) (δ : Bool) {z : CubicInt}
    (hz : z ≠ 0) (hs0 : 0 < sigmaReal z) :
    grossencharReal μ k δ z = eTor (μ * torusU z + (k : ℝ) * torusV z) := by
  unfold grossencharReal
  rw [if_neg hz]
  have hδ : (if δ = true then (if 0 < sigmaReal z then (1 : ℂ) else -1) else 1) = 1 := by
    cases δ
    · rfl
    · exact if_pos hs0
  rw [hδ, one_mul, if_pos hs0, one_mul]
  have hs1 : sigma1 z ≠ 0 := sigma1_ne_zero_of_ne_zero hz
  have hnorm_pos : (0 : ℝ) < ‖sigma1 z‖ := norm_pos_iff.mpr hs1
  have hpolar : sigma1 z / (‖sigma1 z‖ : ℂ) = Complex.exp (Complex.I * ((sigma1 z).arg : ℂ)) := by
    have h := Complex.norm_mul_exp_arg_mul_I (sigma1 z)
    have hnorm_ne : (‖sigma1 z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnorm_pos.ne'
    rw [div_eq_iff hnorm_ne]
    calc sigma1 z = (‖sigma1 z‖ : ℂ) * Complex.exp (((sigma1 z).arg : ℂ) * Complex.I) := h.symm
      _ = Complex.exp (Complex.I * ((sigma1 z).arg : ℂ)) * (‖sigma1 z‖ : ℂ) := by
          rw [mul_comm, mul_comm Complex.I]
  rw [hpolar, ← Complex.exp_int_mul, ← Complex.exp_add]
  unfold eTor torusV torusU
  congr 1
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by
    exact_mod_cast (show (2 * Real.pi : ℝ) ≠ 0 by positivity)
  have hlog : (3 * Real.log eps0 : ℂ) ≠ 0 := by
    have h1 : 0 < Real.log eps0 := Real.log_pos (by linarith [eps0_gt])
    exact_mod_cast (show (3 * Real.log eps0 : ℝ) ≠ 0 by positivity)
  push_cast
  field_simp [hpi, hlog]
  ring

lemma rayGrossenchar_eq_eTor {M : ℕ} (χ : RayChar M) (j k : ℤ) {z : CubicInt}
    (hz : z ≠ 0) (hs0 : 0 < sigmaReal z) :
    rayGrossenchar χ j k z =
      χ.val z * eTor (thetaOf χ * torusU z) * eTor ((j : ℝ) * torusU z) * eTor ((k : ℝ) * torusV z) := by
  unfold rayGrossenchar
  rw [grossencharReal_eq_eTor _ _ _ hz hs0]
  have harg : ((j : ℝ) + thetaOf χ) * torusU z + (k : ℝ) * torusV z =
      thetaOf χ * torusU z + ((j : ℝ) * torusU z + (k : ℝ) * torusV z) := by ring
  rw [harg, eTor_add, eTor_add]
  ring

lemma thetaOf_mem_Ico {M : ℕ} (χ : RayChar M) : 0 ≤ thetaOf χ ∧ thetaOf χ < 1 := by
  unfold thetaOf
  set a := Complex.arg (χ.val CubicInt.fundUnit)
  have hlo : -Real.pi < a := Complex.neg_pi_lt_arg _
  have hhi : a ≤ Real.pi := Complex.arg_le_pi _
  have hpi : 0 < Real.pi := Real.pi_pos
  dsimp only
  split_ifs with ha
  · constructor
    · exact div_nonneg (by linarith) (by positivity)
    · rw [div_lt_one (by positivity)]; linarith
  · constructor
    · have : a / (2 * Real.pi) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      linarith
    · have : 0 < a / (2 * Real.pi) := div_pos (lt_of_not_ge ha) (by positivity)
      linarith

lemma thetaOf_eq_zero_of_not_isNontrivial {M : ℕ} (hM : 1 ≤ M) {χ : RayChar M}
    (htriv : ¬ χ.isNontrivial) : thetaOf χ = 0 := by
  have hfu_mem : cubicMod M CubicInt.fundUnit ∈ cubicUnitResidues M := by
    refine Finset.mem_filter.mpr ⟨cubicMod_mem_cubicResidueFinset hM _, ?_⟩
    rw [← coprime_norm_of_cubicCongr (cubicCongr_cubicMod _)]
    have hnorm : CubicInt.fundUnit.norm = 1 := CubicInt.norm_fundUnit
    simp [hnorm]
  have hfu1 : χ.val CubicInt.fundUnit = 1 := by
    rw [χ.periodic CubicInt.fundUnit (cubicMod M CubicInt.fundUnit) (cubicCongr_cubicMod _)]
    by_contra hne
    exact htriv ⟨cubicMod M CubicInt.fundUnit, hfu_mem, hne⟩
  unfold thetaOf
  rw [hfu1, Complex.arg_one]
  simp

lemma norm_eTor_sub_le (x y : ℝ) : ‖eTor x - eTor y‖ ≤ 2 * Real.pi * |x - y| := by
  have hdiff : eTor x - eTor y = eTor y * (eTor (x - y) - 1) := by
    rw [mul_sub, mul_one, ← eTor_add]; congr 1; ring
  rw [hdiff, norm_mul, norm_eTor, one_mul]
  have hsin : ‖eTor (x - y) - 1‖ = 2 * |Real.sin (Real.pi * (x - y))| := by
    have h1 : eTor (x - y) - 1 = eTor ((x - y) / 2) * (eTor ((x - y) / 2) - eTor (-((x - y) / 2))) := by
      rw [mul_sub, ← eTor_add, ← eTor_add]
      congr 1
      · congr 1; ring
      · rw [show (x - y) / 2 + -((x - y) / 2) = 0 by ring, eTor_zero]
    rw [h1, norm_mul, norm_eTor, one_mul]
    have h2 : eTor ((x - y) / 2) - eTor (-((x - y) / 2)) =
        2 * Complex.I * (Real.sin (Real.pi * (x - y)) : ℂ) := by
      unfold eTor
      have ha : 2 * Real.pi * Complex.I * (((x - y) / 2 : ℝ) : ℂ) =
          ((Real.pi * (x - y) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      have hb : 2 * Real.pi * Complex.I * ((-((x - y) / 2) : ℝ) : ℂ) =
          -(((Real.pi * (x - y) : ℝ) : ℂ) * Complex.I) := by push_cast; ring
      rw [ha, hb, Complex.exp_mul_I, Complex.exp_neg, Complex.exp_mul_I]
      rw [Complex.ofReal_sin]
      have hsc : Complex.cos ((Real.pi * (x - y) : ℝ) : ℂ) ^ 2 +
          Complex.sin ((Real.pi * (x - y) : ℝ) : ℂ) ^ 2 = 1 := Complex.cos_sq_add_sin_sq _
      have hinv : (Complex.cos ((Real.pi * (x - y) : ℝ) : ℂ) +
            Complex.sin ((Real.pi * (x - y) : ℝ) : ℂ) * Complex.I)⁻¹ =
          Complex.cos ((Real.pi * (x - y) : ℝ) : ℂ) -
            Complex.sin ((Real.pi * (x - y) : ℝ) : ℂ) * Complex.I := by
        apply inv_eq_of_mul_eq_one_right
        linear_combination hsc - (Complex.sin ((Real.pi * (x - y) : ℝ) : ℂ)) ^ 2 * Complex.I_sq
      rw [hinv]
      ring
    rw [h2, norm_mul, norm_mul, norm_ofNat, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  rw [hsin]
  have habs := Real.abs_sin_le_abs (x := Real.pi * (x - y))
  rw [abs_mul, abs_of_pos Real.pi_pos] at habs
  linarith

/-- Fourier coefficient of `e(-theta * t)` on `[0, 1]` convolved with the Fejer kernel `F_M`. -/
def fejerPhaseCoeff (M : ℕ) (θ : ℝ) (k : ℤ) : ℂ :=
  ((1 - (|k| : ℝ) / (M : ℝ) : ℝ) : ℂ) * ∫ t in (0 : ℝ)..1, eTor (-((k : ℝ) + θ) * t)

/-- Finite trigonometric polynomial approximating `e(-theta * u)` on `[delta, 1 - delta]`. -/
def fejerPhaseApprox (M : ℕ) (θ u : ℝ) : ℂ :=
  ∑ k ∈ Finset.Ioo (-(M : ℤ)) (M : ℤ), fejerPhaseCoeff M θ k * eTor ((k : ℝ) * u)

lemma norm_fejerPhaseCoeff_le {M : ℕ} (hM : 1 ≤ M) (θ : ℝ) {k : ℤ}
    (hk : k ∈ Finset.Ioo (-(M : ℤ)) (M : ℤ)) :
    ‖fejerPhaseCoeff M θ k‖ ≤ 1 := by
  unfold fejerPhaseCoeff
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hk_lt : |k| < (M : ℤ) := abs_lt.mpr (Finset.mem_Ioo.mp hk)
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have h1 : 0 ≤ 1 - (|k| : ℝ) / (M : ℝ) := by
    rw [sub_nonneg, div_le_one hMpos]
    exact_mod_cast hk_lt.le
  have h2 : 1 - (|k| : ℝ) / (M : ℝ) ≤ 1 := by
    have : 0 ≤ (|k| : ℝ) / (M : ℝ) := by positivity
    linarith
  rw [abs_of_nonneg h1]
  have hint : ‖∫ t in (0 : ℝ)..1, eTor (-((k : ℝ) + θ) * t)‖ ≤ 1 := by
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (f := fun t => eTor (-((k : ℝ) + θ) * t)) (C := 1) fun t _ => (norm_eTor _).le
    simpa using hbd
  nlinarith

lemma fejerPhaseApprox_eq_integral {M : ℕ} (hM : 1 ≤ M) (θ u : ℝ) :
    fejerPhaseApprox M θ u =
      ∫ t in (0 : ℝ)..1, ((fejerKernel M (u - t) : ℝ) : ℂ) * eTor (-θ * t) := by
  have hker : ∀ t : ℝ, ((fejerKernel M (u - t) : ℝ) : ℂ) * eTor (-θ * t) =
      ∑ k ∈ Finset.Ioo (-(M : ℤ)) (M : ℤ),
        (((1 - (|k| : ℝ) / (M : ℝ) : ℝ) : ℂ) * eTor (-((k : ℝ) + θ) * t)) * eTor ((k : ℝ) * u) := by
    intro t
    rw [fejerKernel_eq_trig_sum hM, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    have harg : (k : ℝ) * (u - t) = (k : ℝ) * u + (-(k : ℝ) * t) := by ring
    rw [harg, eTor_add]
    have harg2 : -((k : ℝ) + θ) * t = -(k : ℝ) * t + (-θ * t) := by ring
    rw [harg2, eTor_add]
    ring
  simp_rw [hker]
  have hsum_int : ∀ S : Finset ℤ,
      (∫ t in (0 : ℝ)..1, ∑ k ∈ S,
          (((1 - (|k| : ℝ) / (M : ℝ) : ℝ) : ℂ) * eTor (-((k : ℝ) + θ) * t)) * eTor ((k : ℝ) * u)) =
      ∑ k ∈ S, ∫ t in (0 : ℝ)..1,
          (((1 - (|k| : ℝ) / (M : ℝ) : ℝ) : ℂ) * eTor (-((k : ℝ) + θ) * t)) * eTor ((k : ℝ) * u) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | insert k s hk ih =>
      simp_rw [Finset.sum_insert hk]
      have hc1 : Continuous (fun t : ℝ =>
          (((1 - (|k| : ℝ) / (M : ℝ) : ℝ) : ℂ) * eTor (-((k : ℝ) + θ) * t)) * eTor ((k : ℝ) * u)) := by
        unfold eTor; fun_prop
      have hc2 : Continuous (fun t : ℝ => ∑ m ∈ s,
          (((1 - (|m| : ℝ) / (M : ℝ) : ℝ) : ℂ) * eTor (-((m : ℝ) + θ) * t)) * eTor ((m : ℝ) * u)) := by
        unfold eTor; fun_prop
      rw [intervalIntegral.integral_add (hc1.intervalIntegrable 0 1) (hc2.intervalIntegrable 0 1), ih]
  rw [hsum_int]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold fejerPhaseCoeff
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul]

/-- Uniform pointwise Fejer approximation of `e(-theta * u)` on `[delta, 1 - delta]`:
    for `0 <= theta <= 1`, `0 < delta <= 1/4`, `u in [delta, 1 - delta]`,
    `‖fejerPhaseApprox M θ u - eTor (-θ * u)‖ <= 2 * pi * delta + 1 / (2 * M * delta^2)`. -/
lemma norm_fejerPhaseApprox_sub_le {M : ℕ} (hM : 1 ≤ M) {θ δ u : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 4)
    (hu0 : δ ≤ u) (hu1 : u ≤ 1 - δ) :
    ‖fejerPhaseApprox M θ u - eTor (-θ * u)‖ ≤
      2 * Real.pi * δ + 1 / (2 * (M : ℝ) * δ ^ 2) := by
  rw [fejerPhaseApprox_eq_integral hM]
  have hunit_R : ∫ t in (0 : ℝ)..1, fejerKernel M (u - t) = 1 := by
    have hcont : Continuous (fun t : ℝ => fejerKernel M (u - t)) := by
      have hfn : (fun t : ℝ => fejerKernel M (u - t)) =
          fun t : ℝ => ‖∑ k ∈ Finset.range M, eTor ((k : ℝ) * (u - t))‖ ^ 2 / (M : ℝ) := by
        ext t; unfold fejerKernel; simp [show M ≠ 0 by omega]
      rw [hfn]; unfold eTor; fun_prop
    have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ := MeasureTheory.volume) (u - 1) 0)
      (hcont.intervalIntegrable (μ := MeasureTheory.volume) 0 u)
    have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ := MeasureTheory.volume) 0 u)
      (hcont.intervalIntegrable (μ := MeasureTheory.volume) u 1)
    have hshift : ∫ t in u..1, fejerKernel M (u - t) = ∫ t in (u - 1)..0, fejerKernel M (u - t) := by
      have hcomp := intervalIntegral.integral_comp_sub_right
        (f := fun t : ℝ => fejerKernel M (u - t)) (1 : ℝ) (a := u) (b := 1)
      have h10 : (1 : ℝ) - 1 = 0 := by ring
      rw [h10] at hcomp
      rw [← hcomp]
      refine intervalIntegral.integral_congr fun t _ => ?_
      have : u - (t - 1) = (u - t) + ((1 : ℤ) : ℝ) := by push_cast; ring
      rw [this, fejerKernel_periodic]
    linarith [integral_fejerKernel_unit hM u]
  have hunit_C : (∫ t in (0 : ℝ)..1, ((fejerKernel M (u - t) : ℝ) : ℂ) * eTor (-θ * u)) =
      eTor (-θ * u) := by
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal, hunit_R]
    simp
  have hcont_ker : Continuous (fun t : ℝ => fejerKernel M (u - t)) := by
    have hfn : (fun t : ℝ => fejerKernel M (u - t)) =
        fun t : ℝ => ‖∑ k ∈ Finset.range M, eTor ((k : ℝ) * (u - t))‖ ^ 2 / (M : ℝ) := by
      ext t; unfold fejerKernel; simp [show M ≠ 0 by omega]
    rw [hfn]; unfold eTor; fun_prop
  have hcont_1 : Continuous (fun t : ℝ => ((fejerKernel M (u - t) : ℝ) : ℂ) * eTor (-θ * t)) := by
    have h1 : Continuous (fun t : ℝ => ((fejerKernel M (u - t) : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp hcont_ker
    have h2 : Continuous (fun t : ℝ => eTor (-θ * t)) := by unfold eTor; fun_prop
    exact h1.mul h2
  have hcont_2 : Continuous (fun t : ℝ => ((fejerKernel M (u - t) : ℝ) : ℂ) * eTor (-θ * u)) :=
    (Complex.continuous_ofReal.comp hcont_ker).mul continuous_const
  have hsub_eq :
      (∫ t in (0 : ℝ)..1, ((fejerKernel M (u - t) : ℝ) : ℂ) * eTor (-θ * t)) - eTor (-θ * u) =
      ∫ t in (0 : ℝ)..1, ((fejerKernel M (u - t) : ℝ) : ℂ) * (eTor (-θ * t) - eTor (-θ * u)) := by
    conv_lhs => rw [← hunit_C]
    rw [← intervalIntegral.integral_sub (hcont_1.intervalIntegrable 0 1) (hcont_2.intervalIntegrable 0 1)]
    refine intervalIntegral.integral_congr fun t _ => by ring
  rw [hsub_eq]
  have hcont_diff : Continuous (fun t : ℝ =>
      ((fejerKernel M (u - t) : ℝ) : ℂ) * (eTor (-θ * t) - eTor (-θ * u))) := by
    have h1 : Continuous (fun t : ℝ => ((fejerKernel M (u - t) : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp hcont_ker
    have h2 : Continuous (fun t : ℝ => eTor (-θ * t) - eTor (-θ * u)) := by
      unfold eTor; fun_prop
    exact h1.mul h2
  -- Split `[0, 1]` into `[0, u - δ]`, `[u - δ, u + δ]`, `[u + δ, 1]`.
  have hsp1 := intervalIntegral.integral_add_adjacent_intervals
    (hcont_diff.intervalIntegrable (μ := MeasureTheory.volume) 0 (u - δ))
    (hcont_diff.intervalIntegrable (μ := MeasureTheory.volume) (u - δ) (u + δ))
  have hsp2 := intervalIntegral.integral_add_adjacent_intervals
    (hcont_diff.intervalIntegrable (μ := MeasureTheory.volume) 0 (u + δ))
    (hcont_diff.intervalIntegrable (μ := MeasureTheory.volume) (u + δ) 1)
  have htotal : (∫ t in (0 : ℝ)..1, ((fejerKernel M (u - t) : ℝ) : ℂ) * (eTor (-θ * t) - eTor (-θ * u))) =
      (∫ t in (0 : ℝ)..(u - δ), ((fejerKernel M (u - t) : ℝ) : ℂ) * (eTor (-θ * t) - eTor (-θ * u))) +
      (∫ t in (u - δ)..(u + δ), ((fejerKernel M (u - t) : ℝ) : ℂ) * (eTor (-θ * t) - eTor (-θ * u))) +
      (∫ t in (u + δ)..1, ((fejerKernel M (u - t) : ℝ) : ℂ) * (eTor (-θ * t) - eTor (-θ * u))) := by
    rw [← hsp2, ← hsp1]
  rw [htotal]
  -- Bound the middle part `[u - δ, u + δ]` by `2 * pi * δ`.
  have hmid : ‖∫ t in (u - δ)..(u + δ), ((fejerKernel M (u - t) : ℝ) : ℂ) * (eTor (-θ * t) - eTor (-θ * u))‖ ≤
      2 * Real.pi * δ := by
    have h1 : ‖∫ t in (u - δ)..(u + δ), ((fejerKernel M (u - t) : ℝ) : ℂ) * (eTor (-θ * t) - eTor (-θ * u))‖ ≤
        ∫ t in (u - δ)..(u + δ), ‖((fejerKernel M (u - t) : ℝ) : ℂ) * (eTor (-θ * t) - eTor (-θ * u))‖ :=
      intervalIntegral.norm_integral_le_integral_norm (by linarith)
    have h2 : ∫ t in (u - δ)..(u + δ), ‖((fejerKernel M (u - t) : ℝ) : ℂ) * (eTor (-θ * t) - eTor (-θ * u))‖ ≤
        ∫ t in (u - δ)..(u + δ), fejerKernel M (u - t) * (2 * Real.pi * δ) := by
      refine intervalIntegral.integral_mono_on (by linarith)
        ((continuous_norm.comp hcont_diff).intervalIntegrable _ _)
        ((hcont_ker.mul continuous_const).intervalIntegrable _ _) fun t ht => ?_
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (fejerKernel_nonneg M _)]
      refine mul_le_mul_of_nonneg_left ?_ (fejerKernel_nonneg M _)
      have hlip := norm_eTor_sub_le (-θ * t) (-θ * u)
      have harg : |-θ * t - -θ * u| ≤ δ := by
        rw [show -θ * t - -θ * u = θ * (u - t) by ring, abs_mul, abs_of_nonneg hθ0]
        have hut : |u - t| ≤ δ := abs_le.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩
        nlinarith
      nlinarith [Real.pi_pos]
    have h3 : ∫ t in (u - δ)..(u + δ), fejerKernel M (u - t) * (2 * Real.pi * δ) ≤
        2 * Real.pi * δ := by
      rw [intervalIntegral.integral_mul_const]
      have hle1 : ∫ t in (u - δ)..(u + δ), fejerKernel M (u - t) ≤ 1 := by
        have hka := intervalIntegral.integral_add_adjacent_intervals
          (hcont_ker.intervalIntegrable (μ := MeasureTheory.volume) 0 (u - δ))
          (hcont_ker.intervalIntegrable (μ := MeasureTheory.volume) (u - δ) (u + δ))
        have hkb := intervalIntegral.integral_add_adjacent_intervals
          (hcont_ker.intervalIntegrable (μ := MeasureTheory.volume) 0 (u + δ))
          (hcont_ker.intervalIntegrable (μ := MeasureTheory.volume) (u + δ) 1)
        have hnn1 : 0 ≤ ∫ t in (0 : ℝ)..(u - δ), fejerKernel M (u - t) :=
          intervalIntegral.integral_nonneg (by linarith) fun t _ => fejerKernel_nonneg M _
        have hnn2 : 0 ≤ ∫ t in (u + δ)..1, fejerKernel M (u - t) :=
          intervalIntegral.integral_nonneg (by linarith) fun t _ => fejerKernel_nonneg M _
        linarith
      have hpos : 0 < 2 * Real.pi * δ := by positivity
      nlinarith
    exact le_trans h1 (le_trans h2 h3)
  -- Helper: on `[0, u - δ]` and `[u + δ, 1]`, `dist(u - t, ℤ) ≥ δ`, so `F_M(u - t) ≤ 1 / (4*M*δ^2)`.
  have hleft : ‖∫ t in (0 : ℝ)..(u - δ), ((fejerKernel M (u - t) : ℝ) : ℂ) * (eTor (-θ * t) - eTor (-θ * u))‖ ≤
      (u - δ) * (2 / (4 * (M : ℝ) * δ ^ 2)) := by
    have hbd : ‖∫ t in (0 : ℝ)..(u - δ), ((fejerKernel M (u - t) : ℝ) : ℂ) * (eTor (-θ * t) - eTor (-θ * u))‖ ≤
        (2 / (4 * (M : ℝ) * δ ^ 2)) * |u - δ - 0| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => ?_
      rw [Set.uIoc_of_le (by linarith)] at ht
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (fejerKernel_nonneg M _)]
      have hdiff2 : ‖eTor (-θ * t) - eTor (-θ * u)‖ ≤ 2 := by
        calc ‖eTor (-θ * t) - eTor (-θ * u)‖
            ≤ ‖eTor (-θ * t)‖ + ‖eTor (-θ * u)‖ := norm_sub_le _ _
          _ = 2 := by rw [norm_eTor, norm_eTor]; norm_num
      have hfk : fejerKernel M (u - t) ≤ 1 / (4 * (M : ℝ) * δ ^ 2) := by
        refine fejerKernel_le_of_dist hM hδ0 fun m => ?_
        have hlo : δ ≤ u - t := by linarith [ht.2]
        have hhi : u - t ≤ 1 - δ := by linarith [ht.1]
        rcases lt_trichotomy m 0 with hm | rfl | hm
        · have hm1 : (m : ℝ) ≤ -1 := by exact_mod_cast (show m ≤ -1 by omega)
          rw [abs_of_nonneg (by linarith)]; linarith
        · simp only [Int.cast_zero, sub_zero]; rw [abs_of_nonneg (by linarith)]; exact hlo
        · have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
          rw [abs_of_nonpos (by linarith)]; linarith
      calc fejerKernel M (u - t) * ‖eTor (-θ * t) - eTor (-θ * u)‖
          ≤ (1 / (4 * (M : ℝ) * δ ^ 2)) * 2 :=
            mul_le_mul hfk hdiff2 (norm_nonneg _) (by positivity)
        _ = 2 / (4 * (M : ℝ) * δ ^ 2) := by ring
    calc ‖∫ t in (0 : ℝ)..(u - δ), ((fejerKernel M (u - t) : ℝ) : ℂ) * (eTor (-θ * t) - eTor (-θ * u))‖
        ≤ (2 / (4 * (M : ℝ) * δ ^ 2)) * |u - δ - 0| := hbd
      _ = (u - δ) * (2 / (4 * (M : ℝ) * δ ^ 2)) := by
          rw [sub_zero, abs_of_nonneg (by linarith), mul_comm]
  have hright : ‖∫ t in (u + δ)..1, ((fejerKernel M (u - t) : ℝ) : ℂ) * (eTor (-θ * t) - eTor (-θ * u))‖ ≤
      (1 - (u + δ)) * (2 / (4 * (M : ℝ) * δ ^ 2)) := by
    have hbd : ‖∫ t in (u + δ)..1, ((fejerKernel M (u - t) : ℝ) : ℂ) * (eTor (-θ * t) - eTor (-θ * u))‖ ≤
        (2 / (4 * (M : ℝ) * δ ^ 2)) * |1 - (u + δ)| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => ?_
      rw [Set.uIoc_of_le (by linarith)] at ht
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (fejerKernel_nonneg M _)]
      have hdiff2 : ‖eTor (-θ * t) - eTor (-θ * u)‖ ≤ 2 := by
        calc ‖eTor (-θ * t) - eTor (-θ * u)‖
            ≤ ‖eTor (-θ * t)‖ + ‖eTor (-θ * u)‖ := norm_sub_le _ _
          _ = 2 := by rw [norm_eTor, norm_eTor]; norm_num
      have hfk : fejerKernel M (u - t) ≤ 1 / (4 * (M : ℝ) * δ ^ 2) := by
        refine fejerKernel_le_of_dist hM hδ0 fun m => ?_
        have hhi : u - t ≤ -δ := by linarith [ht.1]
        have hlo : -(1 - δ) ≤ u - t := by linarith [ht.2]
        rcases lt_trichotomy m 0 with hm | rfl | hm
        · have hm1 : (m : ℝ) ≤ -1 := by exact_mod_cast (show m ≤ -1 by omega)
          rw [abs_of_nonneg (by linarith)]; linarith
        · simp only [Int.cast_zero, sub_zero]; rw [abs_of_nonpos (by linarith)]; linarith
        · have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
          rw [abs_of_nonpos (by linarith)]; linarith
      calc fejerKernel M (u - t) * ‖eTor (-θ * t) - eTor (-θ * u)‖
          ≤ (1 / (4 * (M : ℝ) * δ ^ 2)) * 2 :=
            mul_le_mul hfk hdiff2 (norm_nonneg _) (by positivity)
        _ = 2 / (4 * (M : ℝ) * δ ^ 2) := by ring
    calc ‖∫ t in (u + δ)..1, ((fejerKernel M (u - t) : ℝ) : ℂ) * (eTor (-θ * t) - eTor (-θ * u))‖
        ≤ (2 / (4 * (M : ℝ) * δ ^ 2)) * |1 - (u + δ)| := hbd
      _ = (1 - (u + δ)) * (2 / (4 * (M : ℝ) * δ ^ 2)) := by
          rw [abs_of_nonneg (by linarith), mul_comm]
  have htri : ‖(∫ t in (0 : ℝ)..(u - δ), ((fejerKernel M (u - t) : ℝ) : ℂ) * (eTor (-θ * t) - eTor (-θ * u))) +
      (∫ t in (u - δ)..(u + δ), ((fejerKernel M (u - t) : ℝ) : ℂ) * (eTor (-θ * t) - eTor (-θ * u))) +
      (∫ t in (u + δ)..1, ((fejerKernel M (u - t) : ℝ) : ℂ) * (eTor (-θ * t) - eTor (-θ * u)))‖ ≤
      ‖∫ t in (0 : ℝ)..(u - δ), ((fejerKernel M (u - t) : ℝ) : ℂ) * (eTor (-θ * t) - eTor (-θ * u))‖ +
      ‖∫ t in (u - δ)..(u + δ), ((fejerKernel M (u - t) : ℝ) : ℂ) * (eTor (-θ * t) - eTor (-θ * u))‖ +
      ‖∫ t in (u + δ)..1, ((fejerKernel M (u - t) : ℝ) : ℂ) * (eTor (-θ * t) - eTor (-θ * u))‖ :=
    le_trans (norm_add_le _ _) (add_le_add (norm_add_le _ _) le_rfl)
  have htail_sum : (u - δ) * (2 / (4 * (M : ℝ) * δ ^ 2)) + (1 - (u + δ)) * (2 / (4 * (M : ℝ) * δ ^ 2)) ≤
      1 / (2 * (M : ℝ) * δ ^ 2) := by
    have hnn : 0 ≤ 2 / (4 * (M : ℝ) * δ ^ 2) := by positivity
    have heq : 2 / (4 * (M : ℝ) * δ ^ 2) = 1 / (2 * (M : ℝ) * δ ^ 2) := by ring
    nlinarith
  linarith

/-! ### Subsection 3C: Short-Interval & Sector Prime Ideal Counting via `QuantPITBoundsSW` -/

/-- Canonical prime ideals in `fundDomain` with norm in `(⌊X⌋₊, ⌊X + Δ⌋₊]`. -/
def primeFundDomainIoc (X Δ : ℝ) : Finset CubicInt :=
  (Finset.Ioc ⌊X⌋₊ ⌊X + Δ⌋₊).biUnion primeIdealNormFinset

lemma mem_primeFundDomainIoc_iff {X Δ : ℝ} {π : CubicInt} :
    π ∈ primeFundDomainIoc X Δ ↔
      isCanonPrime π ∧ ⌊X⌋₊ < π.norm.natAbs ∧ π.norm.natAbs ≤ ⌊X + Δ⌋₊ := by
  unfold primeFundDomainIoc
  simp only [Finset.mem_biUnion, Finset.mem_Ioc, mem_primeIdealNormFinset_iff]
  constructor
  · rintro ⟨n, ⟨hlo, hhi⟩, hcp, rfl⟩
    exact ⟨hcp, hlo, hhi⟩
  · rintro ⟨hcp, hlo, hhi⟩
    exact ⟨π.norm.natAbs, ⟨hlo, hhi⟩, hcp, rfl⟩

lemma rayPi_sub_eq_sum_primeFundDomainIoc {M : ℕ} (χ : RayChar M) (j k : ℤ) {X Δ : ℝ}
    (hX : 0 ≤ X) (hΔ : 0 ≤ Δ) :
    rayPi χ j k (X + Δ) - rayPi χ j k X =
      ∑ π ∈ primeFundDomainIoc X Δ, rayGrossenchar χ j k π := by
  unfold rayPi rayPrimeCoeff primeFundDomainIoc
  have hle : ⌊X⌋₊ ≤ ⌊X + Δ⌋₊ := Nat.floor_mono (by linarith)
  have hsplit : Finset.Icc 1 ⌊X + Δ⌋₊ = Finset.Icc 1 ⌊X⌋₊ ∪ Finset.Ioc ⌊X⌋₊ ⌊X + Δ⌋₊ := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]
    omega
  have hdisj : Disjoint (Finset.Icc 1 ⌊X⌋₊) (Finset.Ioc ⌊X⌋₊ ⌊X + Δ⌋₊) := by
    rw [Finset.disjoint_left]
    intro n h1 h2
    simp only [Finset.mem_Icc] at h1
    simp only [Finset.mem_Ioc] at h2
    omega
  rw [hsplit, Finset.sum_union hdisj, add_sub_cancel_left]
  rw [Finset.sum_biUnion]
  intro i _ l _ hil
  change Disjoint _ _
  rw [Finset.disjoint_left]
  intro π h1 h2
  exact hil ((mem_primeIdealNormFinset_iff.mp h1).2.symm.trans
    (mem_primeIdealNormFinset_iff.mp h2).2)

/-- Real-valued Fejer-smoothed periodic interval indicator `∫_a^b F_K(x - u) du`. -/
def fejerIntervalReal (K : ℕ) (a b x : ℝ) : ℝ :=
  ∫ u in a..b, fejerKernel K (x - u)

lemma fejerIntervalReal_nonneg (K : ℕ) {a b : ℝ} (hab : a ≤ b) (x : ℝ) :
    0 ≤ fejerIntervalReal K a b x :=
  intervalIntegral.integral_nonneg hab fun _ _ => fejerKernel_nonneg K _

lemma fejerIntervalReal_le_one {K : ℕ} (hK : 1 ≤ K) {a b : ℝ} (hab : a ≤ b) (hba : b - a ≤ 1) (x : ℝ) :
    fejerIntervalReal K a b x ≤ 1 := by
  unfold fejerIntervalReal
  have hcont : Continuous (fun u : ℝ => fejerKernel K (x - u)) := by
    have hfn : (fun u : ℝ => fejerKernel K (x - u)) =
        fun u : ℝ => ‖∑ k ∈ Finset.range K, eTor ((k : ℝ) * (x - u))‖ ^ 2 / (K : ℝ) := by
      ext u; unfold fejerKernel; simp [show K ≠ 0 by omega]
    rw [hfn]; unfold eTor; fun_prop
  have hunit : ∫ u in (a)..(a + 1), fejerKernel K (x - u) = 1 := by
    have hcomp := intervalIntegral.integral_comp_sub_right
      (f := fun u : ℝ => fejerKernel K (x - u)) (x - a - 1) (a := x - 1) (b := x)
    -- Simpler: shift `[a, a+1]` to `[x-1, x]` using `integral_fejerKernel_unit`.
    have hshift : ∀ y : ℝ, ∫ u in (y - 1)..y, fejerKernel K (x - u) = 1 := by
      intro y
      have hsub := intervalIntegral.integral_comp_sub_right
        (f := fun u : ℝ => fejerKernel K (x - u)) (y - x) (a := y - 1) (b := y)
      have ha1 : y - 1 - (y - x) = x - 1 := by ring
      have hb1 : y - (y - x) = x := by ring
      rw [ha1, hb1] at hsub
      -- Use periodicity of `F_K` via `integral_fejerKernel_unit` on `x - (y - x)`?
      -- Even simpler: `fejerIntervalReal K (y-1) y x = ∫_{y-1}^y F_K(x-u) du = 1` via `fejerInterval_eq_integral`!
      have hC : ((∫ u in (y - 1)..y, fejerKernel K (x - u) : ℝ) : ℂ) = 1 := by
        rw [fejerInterval_eq_integral hK]
        rw [Finset.sum_eq_single (0 : ℤ)]
        · simp [fejerIntervalCoeff, eTor_zero]
        · intro n _ hn0
          unfold fejerIntervalCoeff
          rw [if_neg hn0]
          have hper : eTor (-(n : ℝ) * (y - 1)) = eTor (-(n : ℝ) * y) := by
            have : -(n : ℝ) * (y - 1) = -(n : ℝ) * y + ((n : ℤ) : ℝ) := by ring
            rw [this, eTor_add_int]
          rw [hper, sub_self, zero_div, mul_zero, zero_mul]
        · intro h0
          exfalso; apply h0
          rw [Finset.mem_Ioo]; constructor <;> omega
      exact_mod_cast hC
    have h1 := hshift (a + 1)
    simpa [add_sub_cancel_right] using h1
  have hsp := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := MeasureTheory.volume) a b)
    (hcont.intervalIntegrable (μ := MeasureTheory.volume) b (a + 1))
  have hnn : 0 ≤ ∫ u in b..(a + 1), fejerKernel K (x - u) :=
    intervalIntegral.integral_nonneg (by linarith) fun _ _ => fejerKernel_nonneg K _
  linarith

lemma fejerInterval_eq_ofReal_fejerIntervalReal {K : ℕ} (hK : 1 ≤ K) (a b x : ℝ) :
    (∑ n ∈ Finset.Ioo (-(K : ℤ)) (K : ℤ), fejerIntervalCoeff K a b n * eTor ((n : ℝ) * x)) =
      ((fejerIntervalReal K a b x : ℝ) : ℂ) :=
  (fejerInterval_eq_integral hK a b x).symm

lemma norm_fejerIntervalCoeff_le_one {M : ℕ} (hM : 1 ≤ M) {a b : ℝ} (hab : a ≤ b) (hba : b - a ≤ 1)
    {n : ℤ} (hn : n ∈ Finset.Ioo (-(M : ℤ)) (M : ℤ)) :
    ‖fejerIntervalCoeff M a b n‖ ≤ 1 := by
  by_cases hn0 : n = 0
  · subst hn0
    simp only [fejerIntervalCoeff, ↓reduceIte, Complex.norm_real]
    rwa [Real.norm_of_nonneg (sub_nonneg.mpr hab)]
  · exact norm_fejerIntervalCoeff_le hM a b hn0 (abs_lt.mpr (Finset.mem_Ioo.mp hn))

/-- Exact trigonometric expansion of the 2D Fejer-smoothed prime sum for a trivial character `χ`. -/
lemma sum_fejer_smoothed_trivial {M K : ℕ} (hM : 1 ≤ M) (hK : 1 ≤ K)
    {χ : RayChar M} (htriv : ¬ χ.isNontrivial)
    {X Δ a b c d : ℝ} (hX : 0 ≤ X) (hΔ : 0 ≤ Δ) :
    (∑ π ∈ primeFundDomainIoc X Δ,
      χ.val π * ((fejerIntervalReal K a b (torusU π) : ℝ) : ℂ) *
        ((fejerIntervalReal K c d (torusV π) : ℝ) : ℂ)) =
    (((b - a) * (d - c) : ℝ) : ℂ) * (rayPi χ 0 0 (X + Δ) - rayPi χ 0 0 X) +
    ∑ p ∈ (Finset.Ioo (-(K : ℤ)) (K : ℤ) ×ˢ Finset.Ioo (-(K : ℤ)) (K : ℤ)).filter (fun p => p ≠ (0, 0)),
      fejerIntervalCoeff K a b p.1 * fejerIntervalCoeff K c d p.2 *
        (rayPi χ p.1 p.2 (X + Δ) - rayPi χ p.1 p.2 X) := by
  have hθ0 : thetaOf χ = 0 := thetaOf_eq_zero_of_not_isNontrivial hM htriv
  have hterm : ∀ π ∈ primeFundDomainIoc X Δ,
      χ.val π * ((fejerIntervalReal K a b (torusU π) : ℝ) : ℂ) *
        ((fejerIntervalReal K c d (torusV π) : ℝ) : ℂ) =
      ∑ p ∈ Finset.Ioo (-(K : ℤ)) (K : ℤ) ×ˢ Finset.Ioo (-(K : ℤ)) (K : ℤ),
        fejerIntervalCoeff K a b p.1 * fejerIntervalCoeff K c d p.2 *
          rayGrossenchar χ p.1 p.2 π := by
    intro π hπ
    have hfd : inFundDomain π := (mem_primeFundDomainIoc_iff.mp hπ).1.1
    rw [← fejerInterval_eq_ofReal_fejerIntervalReal hK,
        ← fejerInterval_eq_ofReal_fejerIntervalReal hK]
    rw [Finset.sum_product]
    calc χ.val π * (∑ j ∈ Finset.Ioo (-(K : ℤ)) (K : ℤ), fejerIntervalCoeff K a b j * eTor ((j : ℝ) * torusU π)) *
            (∑ k ∈ Finset.Ioo (-(K : ℤ)) (K : ℤ), fejerIntervalCoeff K c d k * eTor ((k : ℝ) * torusV π))
        = (∑ j ∈ Finset.Ioo (-(K : ℤ)) (K : ℤ), χ.val π * (fejerIntervalCoeff K a b j * eTor ((j : ℝ) * torusU π))) *
            (∑ k ∈ Finset.Ioo (-(K : ℤ)) (K : ℤ), fejerIntervalCoeff K c d k * eTor ((k : ℝ) * torusV π)) := by
          congr 1; exact Finset.mul_sum _ _ _
      _ = ∑ j ∈ Finset.Ioo (-(K : ℤ)) (K : ℤ),
            ∑ k ∈ Finset.Ioo (-(K : ℤ)) (K : ℤ),
              (χ.val π * (fejerIntervalCoeff K a b j * eTor ((j : ℝ) * torusU π))) *
                (fejerIntervalCoeff K c d k * eTor ((k : ℝ) * torusV π)) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => Finset.mul_sum _ _ _
      _ = ∑ j ∈ Finset.Ioo (-(K : ℤ)) (K : ℤ),
            ∑ k ∈ Finset.Ioo (-(K : ℤ)) (K : ℤ),
              fejerIntervalCoeff K a b j * fejerIntervalCoeff K c d k * rayGrossenchar χ j k π := by
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
          rw [rayGrossenchar_eq_eTor χ j k (ne_zero_of_inFundDomain hfd) hfd.1, hθ0, zero_mul, eTor_zero, mul_one]
          ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  have hsum_eq :
      (∑ p ∈ Finset.Ioo (-(K : ℤ)) (K : ℤ) ×ˢ Finset.Ioo (-(K : ℤ)) (K : ℤ),
        ∑ π ∈ primeFundDomainIoc X Δ,
          fejerIntervalCoeff K a b p.1 * fejerIntervalCoeff K c d p.2 *
            rayGrossenchar χ p.1 p.2 π) =
      ∑ p ∈ Finset.Ioo (-(K : ℤ)) (K : ℤ) ×ˢ Finset.Ioo (-(K : ℤ)) (K : ℤ),
        fejerIntervalCoeff K a b p.1 * fejerIntervalCoeff K c d p.2 *
          (rayPi χ p.1 p.2 (X + Δ) - rayPi χ p.1 p.2 X) := by
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.mul_sum, rayPi_sub_eq_sum_primeFundDomainIoc χ p.1 p.2 hX hΔ]
  rw [hsum_eq]
  have hmem0 : ((0 : ℤ), (0 : ℤ)) ∈ Finset.Ioo (-(K : ℤ)) (K : ℤ) ×ˢ Finset.Ioo (-(K : ℤ)) (K : ℤ) := by
    rw [Finset.mem_product]
    exact ⟨Finset.mem_Ioo.mpr ⟨by omega, by omega⟩, Finset.mem_Ioo.mpr ⟨by omega, by omega⟩⟩
  rw [← Finset.add_sum_erase _ _ hmem0]
  have h00 : fejerIntervalCoeff K a b 0 * fejerIntervalCoeff K c d 0 = (((b - a) * (d - c) : ℝ) : ℂ) := by
    simp [fejerIntervalCoeff]
  rw [h00]
  congr 1
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext p; simp [and_comm]

/-- Bound on the 2D Fejer-smoothed prime sum over the interior `torusU π ∈ [δ, 1 - δ]`
    for any nontrivial character `χ`. -/
lemma norm_sum_fejer_smoothed_nontrivial_le {M K : ℕ} (hK : 1 ≤ K)
    {χ : RayChar M} {X Δ δ a b c d Bnt : ℝ}
    (hX : 0 ≤ X) (hΔ : 0 ≤ Δ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 4)
    (hab : a ≤ b) (hba : b - a ≤ 1) (hcd : c ≤ d) (hdc : d - c ≤ 1)
    (hBnt : ∀ j k : ℤ, |j| ≤ 2 * (K : ℤ) → |k| ≤ (K : ℤ) →
      ‖rayPi χ j k (X + Δ) - rayPi χ j k X‖ ≤ Bnt) :
    let Pint := (primeFundDomainIoc X Δ).filter (fun π => δ ≤ torusU π ∧ torusU π ≤ 1 - δ)
    let Pbd := (primeFundDomainIoc X Δ).filter (fun π => ¬ (δ ≤ torusU π ∧ torusU π ≤ 1 - δ))
    ‖∑ π ∈ Pint,
      χ.val π * ((fejerIntervalReal K a b (torusU π) : ℝ) : ℂ) *
        ((fejerIntervalReal K c d (torusV π) : ℝ) : ℂ)‖ ≤
      (2 * Real.pi * δ + 1 / (2 * (K : ℝ) * δ ^ 2)) * ((primeFundDomainIoc X Δ).card : ℝ) +
      ((2 * (K : ℝ)) ^ 3) * (Bnt + (Pbd.card : ℝ)) := by
  intro Pint Pbd
  set θ := thetaOf χ
  have hθ : 0 ≤ θ ∧ θ < 1 := thetaOf_mem_Ico χ
  -- Approximate `1` by `eTor (θ * u) * fejerPhaseApprox K θ u` on `Pint`.
  set S_approx : ℂ := ∑ π ∈ Pint,
      χ.val π * (eTor (θ * torusU π) * fejerPhaseApprox K θ (torusU π)) *
        ((fejerIntervalReal K a b (torusU π) : ℝ) : ℂ) *
        ((fejerIntervalReal K c d (torusV π) : ℝ) : ℂ)
  have hdiff :
      ‖(∑ π ∈ Pint,
        χ.val π * ((fejerIntervalReal K a b (torusU π) : ℝ) : ℂ) *
          ((fejerIntervalReal K c d (torusV π) : ℝ) : ℂ)) - S_approx‖ ≤
      (2 * Real.pi * δ + 1 / (2 * (K : ℝ) * δ ^ 2)) * ((primeFundDomainIoc X Δ).card : ℝ) := by
    dsimp only [S_approx]
    rw [← Finset.sum_sub_distrib]
    refine le_trans (norm_sum_le _ _) ?_
    have hpt : ∀ π ∈ Pint,
        ‖χ.val π * ((fejerIntervalReal K a b (torusU π) : ℝ) : ℂ) *
            ((fejerIntervalReal K c d (torusV π) : ℝ) : ℂ) -
          χ.val π * (eTor (θ * torusU π) * fejerPhaseApprox K θ (torusU π)) *
            ((fejerIntervalReal K a b (torusU π) : ℝ) : ℂ) *
            ((fejerIntervalReal K c d (torusV π) : ℝ) : ℂ)‖ ≤
        2 * Real.pi * δ + 1 / (2 * (K : ℝ) * δ ^ 2) := by
      intro π hπ
      have hu := (Finset.mem_filter.mp hπ).2
      have hfac : χ.val π * ((fejerIntervalReal K a b (torusU π) : ℝ) : ℂ) *
            ((fejerIntervalReal K c d (torusV π) : ℝ) : ℂ) -
          χ.val π * (eTor (θ * torusU π) * fejerPhaseApprox K θ (torusU π)) *
            ((fejerIntervalReal K a b (torusU π) : ℝ) : ℂ) *
            ((fejerIntervalReal K c d (torusV π) : ℝ) : ℂ) =
          χ.val π * ((fejerIntervalReal K a b (torusU π) : ℝ) : ℂ) *
            ((fejerIntervalReal K c d (torusV π) : ℝ) : ℂ) *
            (eTor (θ * torusU π) * (eTor (-θ * torusU π) - fejerPhaseApprox K θ (torusU π))) := by
        have h1 : eTor (θ * torusU π) * eTor (-θ * torusU π) = 1 := by
          rw [← eTor_add, show θ * torusU π + -θ * torusU π = 0 by ring, eTor_zero]
        linear_combination
          -(χ.val π * ((fejerIntervalReal K a b (torusU π) : ℝ) : ℂ) *
            ((fejerIntervalReal K c d (torusV π) : ℝ) : ℂ)) * h1
      rw [hfac, norm_mul, norm_mul, norm_mul, norm_mul, norm_eTor, one_mul, norm_sub_rev]
      have hχ1 : ‖χ.val π‖ ≤ 1 := by
        by_cases hcop : Nat.Coprime π.norm.natAbs M
        · exact (χ.norm_eq_one_of_coprime π hcop).le
        · rw [χ.eq_zero_of_not_coprime π hcop, norm_zero]; norm_num
      have hf1 : ‖((fejerIntervalReal K a b (torusU π) : ℝ) : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_real, Real.norm_of_nonneg (fejerIntervalReal_nonneg K hab _)]
        exact fejerIntervalReal_le_one hK hab hba _
      have hf2 : ‖((fejerIntervalReal K c d (torusV π) : ℝ) : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_real, Real.norm_of_nonneg (fejerIntervalReal_nonneg K hcd _)]
        exact fejerIntervalReal_le_one hK hcd hdc _
      have hph := norm_fejerPhaseApprox_sub_le hK hθ.1 hθ.2.le hδ0 hδ1 hu.1 hu.2
      have hprod1 : ‖χ.val π‖ * ‖((fejerIntervalReal K a b (torusU π) : ℝ) : ℂ)‖ *
          ‖((fejerIntervalReal K c d (torusV π) : ℝ) : ℂ)‖ ≤ 1 := by
        have h12 : ‖χ.val π‖ * ‖((fejerIntervalReal K a b (torusU π) : ℝ) : ℂ)‖ ≤ 1 :=
          mul_le_one₀ hχ1 (norm_nonneg _) hf1
        exact mul_le_one₀ h12 (norm_nonneg _) hf2
      have hnn : 0 ≤ ‖fejerPhaseApprox K θ (torusU π) - eTor (-θ * torusU π)‖ := norm_nonneg _
      have hnn2 : 0 ≤ 2 * Real.pi * δ + 1 / (2 * (K : ℝ) * δ ^ 2) := by positivity
      calc ‖χ.val π‖ * ‖((fejerIntervalReal K a b (torusU π) : ℝ) : ℂ)‖ *
              ‖((fejerIntervalReal K c d (torusV π) : ℝ) : ℂ)‖ *
              ‖fejerPhaseApprox K θ (torusU π) - eTor (-θ * torusU π)‖
          ≤ 1 * (2 * Real.pi * δ + 1 / (2 * (K : ℝ) * δ ^ 2)) :=
            mul_le_mul hprod1 hph hnn (by norm_num)
        _ = 2 * Real.pi * δ + 1 / (2 * (K : ℝ) * δ ^ 2) := one_mul _
    calc ∑ π ∈ Pint, ‖_‖
        ≤ ∑ _π ∈ Pint, (2 * Real.pi * δ + 1 / (2 * (K : ℝ) * δ ^ 2)) := Finset.sum_le_sum hpt
      _ = (Pint.card : ℝ) * (2 * Real.pi * δ + 1 / (2 * (K : ℝ) * δ ^ 2)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((primeFundDomainIoc X Δ).card : ℝ) * (2 * Real.pi * δ + 1 / (2 * (K : ℝ) * δ ^ 2)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact_mod_cast Finset.card_filter_le _ _
      _ = (2 * Real.pi * δ + 1 / (2 * (K : ℝ) * δ ^ 2)) * ((primeFundDomainIoc X Δ).card : ℝ) := mul_comm _ _
  -- Expand `S_approx` over the triple frequency box `(-K, K)^3`.
  set I := Finset.Ioo (-(K : ℤ)) (K : ℤ)
  have hI_card : (I.card : ℝ) ≤ 2 * (K : ℝ) := by
    have hnat : I.card = 2 * K - 1 := by
      dsimp only [I]; rw [Int.card_Ioo]; omega
    have hle : I.card ≤ 2 * K := by omega
    exact_mod_cast hle
  have hS_approx_eq : S_approx =
      ∑ j₁ ∈ I, ∑ j₂ ∈ I, ∑ k ∈ I,
        fejerPhaseCoeff K θ j₁ * fejerIntervalCoeff K a b j₂ * fejerIntervalCoeff K c d k *
          ((rayPi χ (j₁ + j₂) k (X + Δ) - rayPi χ (j₁ + j₂) k X) -
            ∑ π ∈ Pbd, rayGrossenchar χ (j₁ + j₂) k π) := by
    have hexpand : ∀ π ∈ Pint,
        χ.val π * (eTor (θ * torusU π) * fejerPhaseApprox K θ (torusU π)) *
          ((fejerIntervalReal K a b (torusU π) : ℝ) : ℂ) *
          ((fejerIntervalReal K c d (torusV π) : ℝ) : ℂ) =
        ∑ j₁ ∈ I, ∑ j₂ ∈ I, ∑ k ∈ I,
          fejerPhaseCoeff K θ j₁ * fejerIntervalCoeff K a b j₂ * fejerIntervalCoeff K c d k *
            rayGrossenchar χ (j₁ + j₂) k π := by
      intro π hπ
      have hfd : inFundDomain π := (mem_primeFundDomainIoc_iff.mp (Finset.mem_filter.mp hπ).1).1.1
      rw [← fejerInterval_eq_ofReal_fejerIntervalReal hK,
          ← fejerInterval_eq_ofReal_fejerIntervalReal hK]
      unfold fejerPhaseApprox
      calc χ.val π * (eTor (θ * torusU π) * ∑ j₁ ∈ I, fejerPhaseCoeff K θ j₁ * eTor ((j₁ : ℝ) * torusU π)) *
              (∑ j₂ ∈ I, fejerIntervalCoeff K a b j₂ * eTor ((j₂ : ℝ) * torusU π)) *
              (∑ k ∈ I, fejerIntervalCoeff K c d k * eTor ((k : ℝ) * torusV π))
          = (∑ j₁ ∈ I, χ.val π * eTor (θ * torusU π) * (fejerPhaseCoeff K θ j₁ * eTor ((j₁ : ℝ) * torusU π))) *
              (∑ j₂ ∈ I, fejerIntervalCoeff K a b j₂ * eTor ((j₂ : ℝ) * torusU π)) *
              (∑ k ∈ I, fejerIntervalCoeff K c d k * eTor ((k : ℝ) * torusV π)) := by
            congr 2; rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j₁ _ => by ring
        _ = ∑ j₁ ∈ I, ∑ j₂ ∈ I, ∑ k ∈ I,
              (χ.val π * eTor (θ * torusU π) * (fejerPhaseCoeff K θ j₁ * eTor ((j₁ : ℝ) * torusU π))) *
                (fejerIntervalCoeff K a b j₂ * eTor ((j₂ : ℝ) * torusU π)) *
                (fejerIntervalCoeff K c d k * eTor ((k : ℝ) * torusV π)) := by
            rw [Finset.sum_mul, Finset.sum_mul]
            refine Finset.sum_congr rfl fun j₁ _ => ?_
            have h1 : (χ.val π * eTor (θ * torusU π) * (fejerPhaseCoeff K θ j₁ * eTor ((j₁ : ℝ) * torusU π)) *
                ∑ j₂ ∈ I, fejerIntervalCoeff K a b j₂ * eTor ((j₂ : ℝ) * torusU π)) =
                ∑ j₂ ∈ I, χ.val π * eTor (θ * torusU π) * (fejerPhaseCoeff K θ j₁ * eTor ((j₁ : ℝ) * torusU π)) *
                  (fejerIntervalCoeff K a b j₂ * eTor ((j₂ : ℝ) * torusU π)) := Finset.mul_sum _ _ _
            rw [h1, Finset.sum_mul]
            refine Finset.sum_congr rfl fun j₂ _ => Finset.mul_sum _ _ _
        _ = ∑ j₁ ∈ I, ∑ j₂ ∈ I, ∑ k ∈ I,
              fejerPhaseCoeff K θ j₁ * fejerIntervalCoeff K a b j₂ * fejerIntervalCoeff K c d k *
                rayGrossenchar χ (j₁ + j₂) k π := by
            refine Finset.sum_congr rfl fun j₁ _ => Finset.sum_congr rfl fun j₂ _ => Finset.sum_congr rfl fun k _ => ?_
            rw [rayGrossenchar_eq_eTor χ (j₁ + j₂) k (ne_zero_of_inFundDomain hfd) hfd.1]
            have hadd : (((j₁ + j₂ : ℤ) : ℝ) * torusU π) = (j₁ : ℝ) * torusU π + (j₂ : ℝ) * torusU π := by
              push_cast; ring
            rw [hadd, eTor_add]
            dsimp only [θ]
            ring
    dsimp only [S_approx]
    rw [Finset.sum_congr rfl hexpand, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j₂ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.mul_sum, rayPi_sub_eq_sum_primeFundDomainIoc χ (j₁ + j₂) k hX hΔ]
    congr 1
    have hpart := Finset.sum_filter_add_sum_filter_not (primeFundDomainIoc X Δ)
      (fun π => δ ≤ torusU π ∧ torusU π ≤ 1 - δ) (fun π => rayGrossenchar χ (j₁ + j₂) k π)
    linear_combination hpart
  have hS_approx_le : ‖S_approx‖ ≤ ((2 * (K : ℝ)) ^ 3) * (Bnt + (Pbd.card : ℝ)) := by
    rw [hS_approx_eq]
    have hBnt_nn : 0 ≤ Bnt + (Pbd.card : ℝ) := by
      have h0 := hBnt 0 0 (by simp) (by simp)
      linarith [norm_nonneg (rayPi χ 0 0 (X + Δ) - rayPi χ 0 0 X), Nat.cast_nonneg (α := ℝ) Pbd.card]
    have hinner : ∀ j₁ ∈ I, ∀ j₂ ∈ I, ∀ k ∈ I,
        ‖fejerPhaseCoeff K θ j₁ * fejerIntervalCoeff K a b j₂ * fejerIntervalCoeff K c d k *
          ((rayPi χ (j₁ + j₂) k (X + Δ) - rayPi χ (j₁ + j₂) k X) -
            ∑ π ∈ Pbd, rayGrossenchar χ (j₁ + j₂) k π)‖ ≤
        Bnt + (Pbd.card : ℝ) := by
      intro j₁ hj₁ j₂ hj₂ k hk
      rw [norm_mul, norm_mul, norm_mul]
      have hc1 : ‖fejerPhaseCoeff K θ j₁‖ ≤ 1 := norm_fejerPhaseCoeff_le hK θ hj₁
      have hc2 : ‖fejerIntervalCoeff K a b j₂‖ ≤ 1 := norm_fejerIntervalCoeff_le_one hK hab hba hj₂
      have hc3 : ‖fejerIntervalCoeff K c d k‖ ≤ 1 := norm_fejerIntervalCoeff_le_one hK hcd hdc hk
      have hprod1 : ‖fejerPhaseCoeff K θ j₁‖ * ‖fejerIntervalCoeff K a b j₂‖ *
          ‖fejerIntervalCoeff K c d k‖ ≤ 1 :=
        mul_le_one₀ (mul_le_one₀ hc1 (norm_nonneg _) hc2) (norm_nonneg _) hc3
      have hj12 : |j₁ + j₂| ≤ 2 * (K : ℤ) := by
        have h1 := abs_lt.mpr (Finset.mem_Ioo.mp hj₁)
        have h2 := abs_lt.mpr (Finset.mem_Ioo.mp hj₂)
        exact le_trans (abs_add_le j₁ j₂) (by omega)
      have hk_le : |k| ≤ (K : ℤ) := (abs_lt.mpr (Finset.mem_Ioo.mp hk)).le
      have hpi_bd := hBnt (j₁ + j₂) k hj12 hk_le
      have hbd_bd : ‖∑ π ∈ Pbd, rayGrossenchar χ (j₁ + j₂) k π‖ ≤ (Pbd.card : ℝ) := by
        refine le_trans (norm_sum_le _ _) ?_
        calc ∑ π ∈ Pbd, ‖rayGrossenchar χ (j₁ + j₂) k π‖
            ≤ ∑ _π ∈ Pbd, (1 : ℝ) := Finset.sum_le_sum fun π hπ => by
              have hfd : inFundDomain π := (mem_primeFundDomainIoc_iff.mp (Finset.mem_filter.mp hπ).1).1.1
              rw [rayGrossenchar_eq_eTor χ (j₁ + j₂) k (ne_zero_of_inFundDomain hfd) hfd.1,
                norm_mul, norm_mul, norm_mul, norm_eTor, norm_eTor, norm_eTor, mul_one, mul_one, mul_one]
              by_cases hcop : Nat.Coprime π.norm.natAbs M
              · exact (χ.norm_eq_one_of_coprime π hcop).le
              · rw [χ.eq_zero_of_not_coprime π hcop, norm_zero]; norm_num
          _ = (Pbd.card : ℝ) := by simp
      have hsub_bd : ‖(rayPi χ (j₁ + j₂) k (X + Δ) - rayPi χ (j₁ + j₂) k X) -
            ∑ π ∈ Pbd, rayGrossenchar χ (j₁ + j₂) k π‖ ≤ Bnt + (Pbd.card : ℝ) :=
        le_trans (norm_sub_le _ _) (add_le_add hpi_bd hbd_bd)
      calc ‖fejerPhaseCoeff K θ j₁‖ * ‖fejerIntervalCoeff K a b j₂‖ * ‖fejerIntervalCoeff K c d k‖ *
              ‖(rayPi χ (j₁ + j₂) k (X + Δ) - rayPi χ (j₁ + j₂) k X) -
                ∑ π ∈ Pbd, rayGrossenchar χ (j₁ + j₂) k π‖
          ≤ 1 * (Bnt + (Pbd.card : ℝ)) := mul_le_mul hprod1 hsub_bd (norm_nonneg _) (by norm_num)
        _ = Bnt + (Pbd.card : ℝ) := one_mul _
    calc ‖∑ j₁ ∈ I, ∑ j₂ ∈ I, ∑ k ∈ I, _‖
        ≤ ∑ j₁ ∈ I, ‖∑ j₂ ∈ I, ∑ k ∈ I, _‖ := norm_sum_le _ _
      _ ≤ ∑ j₁ ∈ I, ∑ j₂ ∈ I, ‖∑ k ∈ I, _‖ := Finset.sum_le_sum fun j₁ _ => norm_sum_le _ _
      _ ≤ ∑ j₁ ∈ I, ∑ j₂ ∈ I, ∑ k ∈ I, ‖_‖ := Finset.sum_le_sum fun j₁ _ => Finset.sum_le_sum fun j₂ _ => norm_sum_le _ _
      _ ≤ ∑ _j₁ ∈ I, ∑ _j₂ ∈ I, ∑ _k ∈ I, (Bnt + (Pbd.card : ℝ)) :=
          Finset.sum_le_sum fun j₁ hj₁ => Finset.sum_le_sum fun j₂ hj₂ => Finset.sum_le_sum fun k hk => hinner j₁ hj₁ j₂ hj₂ k hk
      _ = (I.card : ℝ) ^ 3 * (Bnt + (Pbd.card : ℝ)) := by
          simp only [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ((2 * (K : ℝ)) ^ 3) * (Bnt + (Pbd.card : ℝ)) := by
          refine mul_le_mul_of_nonneg_right ?_ hBnt_nn
          exact pow_le_pow_left₀ (Nat.cast_nonneg _) hI_card 3
  calc ‖∑ π ∈ Pint,
        χ.val π * ((fejerIntervalReal K a b (torusU π) : ℝ) : ℂ) *
          ((fejerIntervalReal K c d (torusV π) : ℝ) : ℂ)‖
      = ‖((∑ π ∈ Pint,
          χ.val π * ((fejerIntervalReal K a b (torusU π) : ℝ) : ℂ) *
            ((fejerIntervalReal K c d (torusV π) : ℝ) : ℂ)) - S_approx) + S_approx‖ := by
        congr 1; ring
    _ ≤ ‖(∑ π ∈ Pint,
          χ.val π * ((fejerIntervalReal K a b (torusU π) : ℝ) : ℂ) *
            ((fejerIntervalReal K c d (torusV π) : ℝ) : ℂ)) - S_approx‖ + ‖S_approx‖ := norm_add_le _ _
    _ ≤ (2 * Real.pi * δ + 1 / (2 * (K : ℝ) * δ ^ 2)) * ((primeFundDomainIoc X Δ).card : ℝ) +
        ((2 * (K : ℝ)) ^ 3) * (Bnt + (Pbd.card : ℝ)) := add_le_add hdiff hS_approx_le

/-- Boundary-strip count bound: primes in `primeFundDomainIoc X Δ` with `torusU π < δ` or
    `1 - δ < torusU π` are bounded via the `M = 1` trivial-character Fejer majorant of `[-δ, δ]`. -/
lemma card_boundary_strip_primeFundDomainIoc_le {K : ℕ} (hK : 1 ≤ K) {X Δ δ Bnt : ℝ}
    (hX : 0 ≤ X) (hΔ : 0 ≤ Δ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 8)
    (hBnt : ∀ j : ℤ, j ≠ 0 → |j| ≤ (K : ℤ) →
      ‖rayPi (RayChar.trivial 1) j 0 (X + Δ) - rayPi (RayChar.trivial 1) j 0 X‖ ≤ Bnt) :
    let Pbd := (primeFundDomainIoc X Δ).filter (fun π => ¬ (δ ≤ torusU π ∧ torusU π ≤ 1 - δ))
    (Pbd.card : ℝ) ≤
      (4 * δ + 1 / (4 * (K : ℝ) * δ ^ 2)) * ((primeFundDomainIoc X Δ).card : ℝ) +
      2 * (K : ℝ) * Bnt := by
  intro Pbd
  -- For every `π ∈ Pbd`, `torusU π ∈ [0, δ) ∪ (1 - δ, 1)`, so `inMod1Interval (-δ) δ (torusU π)`.
  have hmaj : ∀ π ∈ Pbd,
      1 ≤ fejerIntervalReal K (-2 * δ) (2 * δ) (torusU π) + 1 / (4 * (K : ℝ) * δ ^ 2) := by
    intro π hπ
    have hfd : inFundDomain π := (mem_primeFundDomainIoc_iff.mp (Finset.mem_filter.mp hπ).1).1.1
    have hu := torusU_mem_Ico_of_inFundDomain hfd
    have hnot := (Finset.mem_filter.mp hπ).2
    have hmod : ∃ m : ℤ, -δ ≤ torusU π - (m : ℝ) ∧ torusU π - (m : ℝ) ≤ δ := by
      by_cases h1 : torusU π < δ
      · exact ⟨0, by simp; linarith, by simp; linarith⟩
      · have h2 : 1 - δ < torusU π := by
          by_contra hle; exact hnot ⟨not_lt.mp h1, not_lt.mp hle⟩
        exact ⟨1, by push_cast; linarith, by push_cast; linarith⟩
    have hfe := one_le_fejerInterval_majorant hK hδ0 (by linarith) (a := -δ) (b := δ) (by linarith) (by linarith) hmod
    have ha : -δ - δ = -2 * δ := by ring
    have hb : δ + δ = 2 * δ := by ring
    unfold fejerIntervalReal
    rwa [ha, hb] at hfe
  -- Sum `hmaj` over `Pbd`, then extend the nonnegative `fejerIntervalReal` sum to all of `primeFundDomainIoc X Δ`.
  have hsum_le : (Pbd.card : ℝ) ≤
      (∑ π ∈ primeFundDomainIoc X Δ, fejerIntervalReal K (-2 * δ) (2 * δ) (torusU π)) +
      (1 / (4 * (K : ℝ) * δ ^ 2)) * ((primeFundDomainIoc X Δ).card : ℝ) := by
    have h1 : (Pbd.card : ℝ) ≤
        ∑ π ∈ Pbd, (fejerIntervalReal K (-2 * δ) (2 * δ) (torusU π) + 1 / (4 * (K : ℝ) * δ ^ 2)) := by
      calc (Pbd.card : ℝ) = ∑ _π ∈ Pbd, (1 : ℝ) := by simp
        _ ≤ ∑ π ∈ Pbd, _ := Finset.sum_le_sum hmaj
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at h1
    have h2 : ∑ π ∈ Pbd, fejerIntervalReal K (-2 * δ) (2 * δ) (torusU π) ≤
        ∑ π ∈ primeFundDomainIoc X Δ, fejerIntervalReal K (-2 * δ) (2 * δ) (torusU π) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun π _ _ => fejerIntervalReal_nonneg K (by linarith) _
    have h3 : (Pbd.card : ℝ) * (1 / (4 * (K : ℝ) * δ ^ 2)) ≤
        (1 / (4 * (K : ℝ) * δ ^ 2)) * ((primeFundDomainIoc X Δ).card : ℝ) := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast Finset.card_filter_le _ _) (by positivity)
    linarith
  -- Evaluate the Fejer sum via `RayChar.trivial 1` (since `(RayChar.trivial 1).val π = 1` for all `π`).
  have htriv1 : ¬ (RayChar.trivial 1).isNontrivial := by
    intro ⟨r, hr, hne⟩
    apply hne
    unfold RayChar.trivial
    simp [Nat.coprime_one_right]
  have hval1 : ∀ π : CubicInt, (RayChar.trivial 1).val π = 1 := fun π => by
    unfold RayChar.trivial; simp [Nat.coprime_one_right]
  have hθ1 : thetaOf (RayChar.trivial 1) = 0 := thetaOf_eq_zero_of_not_isNontrivial le_rfl htriv1
  have hC : ((∑ π ∈ primeFundDomainIoc X Δ, fejerIntervalReal K (-2 * δ) (2 * δ) (torusU π) : ℝ) : ℂ) =
      ((4 * δ : ℝ) : ℂ) * ((primeFundDomainIoc X Δ).card : ℂ) +
      ∑ j ∈ (Finset.Ioo (-(K : ℤ)) (K : ℤ)).filter (fun j => j ≠ 0),
        fejerIntervalCoeff K (-2 * δ) (2 * δ) j *
          (rayPi (RayChar.trivial 1) j 0 (X + Δ) - rayPi (RayChar.trivial 1) j 0 X) := by
    push_cast
    have hterm : ∀ π ∈ primeFundDomainIoc X Δ,
        ((fejerIntervalReal K (-2 * δ) (2 * δ) (torusU π) : ℝ) : ℂ) =
        ∑ j ∈ Finset.Ioo (-(K : ℤ)) (K : ℤ),
          fejerIntervalCoeff K (-2 * δ) (2 * δ) j * rayGrossenchar (RayChar.trivial 1) j 0 π := by
      intro π hπ
      have hfd : inFundDomain π := (mem_primeFundDomainIoc_iff.mp hπ).1.1
      rw [← fejerInterval_eq_ofReal_fejerIntervalReal hK]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [rayGrossenchar_eq_eTor (RayChar.trivial 1) j 0 (ne_zero_of_inFundDomain hfd) hfd.1,
        hval1, hθ1, zero_mul, eTor_zero, Int.cast_zero, zero_mul, eTor_zero, mul_one, mul_one, one_mul]
    rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
    have hpull : (∑ j ∈ Finset.Ioo (-(K : ℤ)) (K : ℤ),
        ∑ π ∈ primeFundDomainIoc X Δ,
          fejerIntervalCoeff K (-2 * δ) (2 * δ) j * rayGrossenchar (RayChar.trivial 1) j 0 π) =
        ∑ j ∈ Finset.Ioo (-(K : ℤ)) (K : ℤ),
          fejerIntervalCoeff K (-2 * δ) (2 * δ) j *
            (rayPi (RayChar.trivial 1) j 0 (X + Δ) - rayPi (RayChar.trivial 1) j 0 X) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.mul_sum, rayPi_sub_eq_sum_primeFundDomainIoc _ j 0 hX hΔ]
    rw [hpull]
    have hmem0 : (0 : ℤ) ∈ Finset.Ioo (-(K : ℤ)) (K : ℤ) := by rw [Finset.mem_Ioo]; omega
    rw [← Finset.add_sum_erase _ _ hmem0]
    have h0 : fejerIntervalCoeff K (-2 * δ) (2 * δ) 0 *
        (rayPi (RayChar.trivial 1) 0 0 (X + Δ) - rayPi (RayChar.trivial 1) 0 0 X) =
        ((4 * δ : ℝ) : ℂ) * ((primeFundDomainIoc X Δ).card : ℂ) := by
      rw [rayPi_sub_eq_sum_primeFundDomainIoc _ 0 0 hX hΔ]
      have hconst : ∑ π ∈ primeFundDomainIoc X Δ, rayGrossenchar (RayChar.trivial 1) 0 0 π =
          ((primeFundDomainIoc X Δ).card : ℂ) := by
        have h1 : ∀ π ∈ primeFundDomainIoc X Δ, rayGrossenchar (RayChar.trivial 1) 0 0 π = 1 := fun π hπ => by
          have hfd : inFundDomain π := (mem_primeFundDomainIoc_iff.mp hπ).1.1
          rw [rayGrossenchar_eq_eTor _ 0 0 (ne_zero_of_inFundDomain hfd) hfd.1]
          simp [hval1, hθ1, eTor_zero]
        rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [hconst]
      simp only [fejerIntervalCoeff, ↓reduceIte]
      congr 1; push_cast; ring
    rw [h0]
    congr 1
    · push_cast; ring
    · refine Finset.sum_congr ?_ fun _ _ => rfl
      ext j; simp [and_comm]
  have hfejer_le : (∑ π ∈ primeFundDomainIoc X Δ, fejerIntervalReal K (-2 * δ) (2 * δ) (torusU π)) ≤
      4 * δ * ((primeFundDomainIoc X Δ).card : ℝ) + 2 * (K : ℝ) * Bnt := by
    have hnn : 0 ≤ ∑ π ∈ primeFundDomainIoc X Δ, fejerIntervalReal K (-2 * δ) (2 * δ) (torusU π) :=
      Finset.sum_nonneg fun _ _ => fejerIntervalReal_nonneg K (by linarith) _
    have hnorm : (∑ π ∈ primeFundDomainIoc X Δ, fejerIntervalReal K (-2 * δ) (2 * δ) (torusU π)) =
        ‖((∑ π ∈ primeFundDomainIoc X Δ, fejerIntervalReal K (-2 * δ) (2 * δ) (torusU π) : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_of_nonneg hnn]
    rw [hnorm, hC]
    refine le_trans (norm_add_le _ _) ?_
    have hmain : ‖((4 * δ : ℝ) : ℂ) * ((primeFundDomainIoc X Δ).card : ℂ)‖ =
        4 * δ * ((primeFundDomainIoc X Δ).card : ℝ) := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), Complex.norm_natCast]
    have herr : ‖∑ j ∈ (Finset.Ioo (-(K : ℤ)) (K : ℤ)).filter (fun j => j ≠ 0),
          fejerIntervalCoeff K (-2 * δ) (2 * δ) j *
            (rayPi (RayChar.trivial 1) j 0 (X + Δ) - rayPi (RayChar.trivial 1) j 0 X)‖ ≤
        2 * (K : ℝ) * Bnt := by
      refine le_trans (norm_sum_le _ _) ?_
      have hterm_le : ∀ j ∈ (Finset.Ioo (-(K : ℤ)) (K : ℤ)).filter (fun j => j ≠ 0),
          ‖fejerIntervalCoeff K (-2 * δ) (2 * δ) j *
            (rayPi (RayChar.trivial 1) j 0 (X + Δ) - rayPi (RayChar.trivial 1) j 0 X)‖ ≤ Bnt := by
        intro j hj
        have hjI := (Finset.mem_filter.mp hj).1
        have hj0 := (Finset.mem_filter.mp hj).2
        rw [norm_mul]
        have hc := norm_fejerIntervalCoeff_le_one hK (a := -2 * δ) (b := 2 * δ) (by linarith) (by linarith) hjI
        have hb := hBnt j hj0 (abs_lt.mpr (Finset.mem_Ioo.mp hjI)).le
        calc ‖fejerIntervalCoeff K (-2 * δ) (2 * δ) j‖ *
                ‖rayPi (RayChar.trivial 1) j 0 (X + Δ) - rayPi (RayChar.trivial 1) j 0 X‖
            ≤ 1 * Bnt := mul_le_mul hc hb (norm_nonneg _) (by norm_num)
          _ = Bnt := one_mul _
      have hcard : (((Finset.Ioo (-(K : ℤ)) (K : ℤ)).filter (fun j => j ≠ 0)).card : ℝ) ≤ 2 * (K : ℝ) := by
        have h1 : ((Finset.Ioo (-(K : ℤ)) (K : ℤ)).filter (fun j => j ≠ 0)).card ≤
            (Finset.Ioo (-(K : ℤ)) (K : ℤ)).card := Finset.card_filter_le _ _
        have h2 : (Finset.Ioo (-(K : ℤ)) (K : ℤ)).card = 2 * K - 1 := by rw [Int.card_Ioo]; omega
        exact_mod_cast (show ((Finset.Ioo (-(K : ℤ)) (K : ℤ)).filter (fun j => j ≠ 0)).card ≤ 2 * K by omega)
      have hBnt_nn : 0 ≤ Bnt := by
        have h1 := hBnt 1 (by omega) (by simp; omega)
        exact le_trans (norm_nonneg _) h1
      calc ∑ j ∈ _, ‖_‖ ≤ ∑ _j ∈ _, Bnt := Finset.sum_le_sum hterm_le
        _ = (((Finset.Ioo (-(K : ℤ)) (K : ℤ)).filter (fun j => j ≠ 0)).card : ℝ) * Bnt := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 2 * (K : ℝ) * Bnt := mul_le_mul_of_nonneg_right hcard hBnt_nn
    linarith
  linarith

end

end HeathBrown2001
