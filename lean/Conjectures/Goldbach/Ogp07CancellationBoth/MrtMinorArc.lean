import Mathlib
import Conjectures.Goldbach.Ogp07CancellationBoth.MrtSieve

namespace Conjectures.Goldbach.Ogp07.Mrt

open Finset Real Complex
open scoped Classical BigOperators
open AnalyticNumberTheory.PrimeDistribution
open Conjectures.Goldbach.AnalyticLargeSieve_aux

noncomputable section

/-!
# MrtMinorArc: Montgomery–Vaughan Minor-Arc Bound for 1-Bounded Multiplicative Functions

Proves the self-contained minor-arc bound (`mv_minor_arc_bound`):
For every 1-bounded multiplicative `f : ℕ → ℂ` (`f 1 = 1`), `M ≥ M₀`, `1 ≤ R ≤ q ≤ M / R`,
`Nat.Coprime a.natAbs q`, `|α - a / q| ≤ 1 / q^2`:
  `‖∑ n ∈ Finset.Icc 1 M, f n * Ex (α * n)‖ ≤ C * M * (R^(-1/40) + (log M)^(-1/40))`.

Pipeline (zero deep inputs beyond `MrtSieve`):
1. `distInt` & `geomCap`: `‖∑_{m=1}^M Ex (θ m)‖ ≤ geomCap M θ`.
2. `sum_geomCap_block_le` & `sum_geomCap_le`: Vaughan's Dirichlet-approximation harmonic-cap sum
   retaining `q * (1 + log(X / q)) ≤ (X / R)(1 + log R)` (NO `log X` loss!).
3. `totient_ge_sqrt_half` & `sum_weighted_geomCap_le`: `(h / φ(h))`-weighted Vaughan sum via
   `h / φ(h) = ∑_{d ∣ h, sqf} 1 / φ(d)` split at `d ≤ R'/4` vs `d > R'/4`.
4. `dyadic_prime_bilinear_bound` & `mv_minor_arc_bound`: insert `(log n)/(log M)`, split `p ≤ P₁`,
   `m ≤ P₁` (`P₁ = M^{1/(40 R')}`), and dyadic `(P, 2 P]` via Cauchy–Schwarz + `shifted_prime_pairs_le`.
-/

/-! ## Section 1: Distance to Nearest Integer and Geometric Sum Cap -/

def distInt (x : ℝ) : ℝ := |x - (round x : ℝ)|

lemma distInt_nonneg (x : ℝ) : 0 ≤ distInt x := abs_nonneg _

lemma distInt_le_half (x : ℝ) : distInt x ≤ 1 / 2 := abs_sub_round x

lemma distInt_le (x : ℝ) (k : ℤ) : distInt x ≤ |x - (k : ℝ)| := round_le x k

lemma distInt_add_int (x : ℝ) (k : ℤ) : distInt (x + (k : ℝ)) = distInt x := by
  unfold distInt
  rw [round_add_intCast]; push_cast; ring_nf

lemma distInt_neg (x : ℝ) : distInt (-x) = distInt x := by
  apply le_antisymm
  · calc
      distInt (-x) ≤ |-x - ((-round x : ℤ) : ℝ)| := distInt_le (-x) (-round x)
      _ = |-(x - (round x : ℝ))| := by push_cast; ring_nf
      _ = distInt x := abs_neg _
  · calc
      distInt x ≤ |x - ((-round (-x) : ℤ) : ℝ)| := distInt_le x (-round (-x))
      _ = |-((-x) - (round (-x) : ℝ))| := by push_cast; ring_nf
      _ = distInt (-x) := abs_neg _

lemma distInt_sub_abs_le (x y : ℝ) : distInt x - |y| ≤ distInt (x + y) := by
  have h1 : distInt x ≤ |(x + y) - (round (x + y) : ℝ) - y| := by
    have := distInt_le x (round (x + y))
    simpa [sub_sub, add_sub_cancel_right] using this
  have h2 : |(x + y) - (round (x + y) : ℝ) - y| ≤ distInt (x + y) + |y| := by
    unfold distInt; exact abs_sub _ _
  linarith

def geomCap (M : ℝ) (θ : ℝ) : ℝ :=
  if distInt θ = 0 then M else min M (1 / (2 * distInt θ))

lemma geomCap_nonneg {M : ℝ} (hM : 0 ≤ M) (θ : ℝ) : 0 ≤ geomCap M θ := by
  unfold geomCap; split_ifs with h
  · exact hM
  · exact le_min hM (by positivity [distInt_nonneg θ])

lemma geomCap_le_left {M : ℝ} (θ : ℝ) : geomCap M θ ≤ M := by
  unfold geomCap; split_ifs
  · exact le_rfl
  · exact min_le_left _ _

lemma geomCap_le_inv {M : ℝ} {θ : ℝ} (hθ : 0 < distInt θ) :
    geomCap M θ ≤ 1 / (2 * distInt θ) := by
  unfold geomCap; simp only [hθ.ne', ↓reduceIte]; exact min_le_right _ _

lemma geomCap_mono_M {M₁ M₂ : ℝ} (h : M₁ ≤ M₂) (θ : ℝ) :
    geomCap M₁ θ ≤ geomCap M₂ θ := by
  unfold geomCap; split_ifs
  · exact h
  · exact min_le_min_right _ h

lemma geomCap_neg (M θ : ℝ) : geomCap M (-θ) = geomCap M θ := by
  unfold geomCap; rw [distInt_neg]

lemma norm_Ex (x : ℝ) : ‖Ex x‖ = 1 := by
  unfold Ex
  rw [Complex.norm_exp]
  simp [Complex.mul_re]

lemma Ex_int (k : ℤ) : Ex (k : ℝ) = 1 := by
  unfold Ex
  simpa [mul_comm, mul_left_comm, mul_assoc] using Complex.exp_int_mul_two_pi_mul_I k

lemma Ex_add_int (x : ℝ) (k : ℤ) : Ex (x + (k : ℝ)) = Ex x := by
  rw [Ex_add, Ex_int, mul_one]

/-- Exact geometric-sum upper bound `‖∑_{m=1}^M Ex (θ m)‖ ≤ geomCap M θ`. -/
lemma norm_sum_Ex_Icc_le (M : ℕ) (θ : ℝ) :
    ‖∑ m ∈ Finset.Icc 1 M, Ex (θ * (m : ℝ))‖ ≤ geomCap (M : ℝ) θ := by
  have htriv : ‖∑ m ∈ Finset.Icc 1 M, Ex (θ * (m : ℝ))‖ ≤ (M : ℝ) := by
    calc
      ‖∑ m ∈ Finset.Icc 1 M, Ex (θ * (m : ℝ))‖
        ≤ ∑ m ∈ Finset.Icc 1 M, ‖Ex (θ * (m : ℝ))‖ := norm_sum_le _ _
      _ = ∑ _m ∈ Finset.Icc 1 M, (1 : ℝ) := Finset.sum_congr rfl fun _ _ => norm_Ex _
      _ = (M : ℝ) := by rw [Finset.sum_const, Nat.card_Icc]; simp
  unfold geomCap
  split_ifs with h0
  · exact htriv
  · refine le_min htriv ?_
    have hpos : 0 < distInt θ := lt_of_le_of_ne (distInt_nonneg θ) (Ne.symm h0)
    have hle_half : distInt θ ≤ 1 / 2 := distInt_le_half θ
    set u : ℝ := θ - (round θ : ℝ)
    have hu_abs : |u| = distInt θ := rfl
    have hEx_u : Ex θ = Ex u := by
      have : θ = u + (round θ : ℝ) := by dsimp only [u]; ring
      rw [this, Ex_add_int]
    -- Compute ‖Ex u - 1‖ = 2 * sin (π * |u|) ≥ 4 * |u|
    have hnorm_sub : 4 * distInt θ ≤ ‖Ex θ - 1‖ := by
      rw [hEx_u]
      have hfactor : Ex u - 1 =
          Complex.exp (((Real.pi * u : ℝ) : ℂ) * Complex.I) *
            (Complex.exp (((Real.pi * u : ℝ) : ℂ) * Complex.I) -
              Complex.exp (-(((Real.pi * u : ℝ) : ℂ) * Complex.I))) := by
        rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
        unfold Ex; congr 2; push_cast; ring
      have hsin_eq : Complex.exp (((Real.pi * u : ℝ) : ℂ) * Complex.I) -
          Complex.exp (-(((Real.pi * u : ℝ) : ℂ) * Complex.I)) =
          2 * Complex.I * ((Real.sin (Real.pi * u) : ℝ) : ℂ) := by
        rw [show -(((Real.pi * u : ℝ) : ℂ) * Complex.I) = (-((Real.pi * u : ℝ) : ℂ)) * Complex.I by ring,
          Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_sin]
        ring
      rw [hfactor, norm_mul, hsin_eq]
      have hunit : ‖Complex.exp (((Real.pi * u : ℝ) : ℂ) * Complex.I)‖ = 1 := by
        rw [Complex.norm_exp]; simp [Complex.mul_re]
      rw [hunit, one_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one,
        Complex.norm_real, Real.norm_eq_abs]
      have habs_sin : |Real.sin (Real.pi * u)| = Real.sin (Real.pi * |u|) := by
        rcases le_total 0 u with hu0 | hu0
        · rw [abs_of_nonneg hu0, abs_of_nonneg]
          exact Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le hu0) (by
            have : u ≤ 1 / 2 := by rw [← abs_of_nonneg hu0]; exact hu_abs.le.trans hle_half
            nlinarith [Real.pi_pos])
        · rw [abs_of_nonpos hu0, mul_neg, Real.sin_neg]
          have hsin_nn : 0 ≤ Real.sin (Real.pi * (-u)) :=
            Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le (neg_nonneg.mpr hu0)) (by
              have : -u ≤ 1 / 2 := by rw [← abs_of_nonpos hu0]; exact hu_abs.le.trans hle_half
              nlinarith [Real.pi_pos])
          rw [mul_neg, Real.sin_neg] at hsin_nn
          exact abs_of_nonpos (by linarith)
      rw [habs_sin, hu_abs]
      have hconv : (2 / Real.pi) * (Real.pi * distInt θ) ≤ Real.sin (Real.pi * distInt θ) :=
        Real.mul_le_sin (mul_nonneg Real.pi_pos.le (distInt_nonneg θ)) (by nlinarith [Real.pi_pos])
      have hsimp : (2 / Real.pi) * (Real.pi * distInt θ) = 2 * distInt θ := by
        field_simp [Real.pi_ne_zero]
      linarith
    have hEx_ne1 : Ex θ ≠ 1 := by
      intro h1; rw [h1, sub_self, norm_zero] at hnorm_sub; linarith
    have hsum_geom : (∑ m ∈ Finset.Icc 1 M, Ex (θ * (m : ℝ))) =
        Ex θ * ((Ex θ ^ M - 1) / (Ex θ - 1)) := by
      have h1 : (∑ m ∈ Finset.Icc 1 M, Ex (θ * (m : ℝ))) =
          Ex θ * ∑ k ∈ Finset.range M, Ex θ ^ k := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun m _ => m - 1) ?_ ?_ ?_ ?_
        · intro m hm; obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hm; exact Finset.mem_range.mpr (by omega)
        · intro m₁ h1 m₂ h2 heq
          have := (Finset.mem_Icc.mp h1).1; have := (Finset.mem_Icc.mp h2).1; omega
        · intro k hk; refine ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hk; omega⟩, by omega⟩
        · intro m hm
          have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
          have hpow : Ex θ ^ (m - 1) = Ex (θ * ((m - 1 : ℕ) : ℝ)) := by
            unfold Ex; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
          rw [hpow, ← Ex_add]
          congr 1; rw [Nat.cast_sub hm1, Nat.cast_one]; ring
      rw [h1, geom_sum_eq hEx_ne1]
    rw [hsum_geom, norm_mul, norm_Ex, one_mul, norm_div]
    have hnum : ‖Ex θ ^ M - 1‖ ≤ 2 := by
      calc
        ‖Ex θ ^ M - 1‖ ≤ ‖Ex θ ^ M‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = ‖Ex θ‖ ^ M + 1 := by rw [norm_pow, norm_one]
        _ = 2 := by rw [norm_Ex, one_pow]; norm_num
    have hden_pos : 0 < ‖Ex θ - 1‖ := lt_of_lt_of_le (by linarith) hnorm_sub
    calc
      ‖Ex θ ^ M - 1‖ / ‖Ex θ - 1‖ ≤ 2 / (4 * distInt θ) :=
        div_le_div₀ (by norm_num) hnum (by positivity) hnorm_sub
      _ = 1 / (2 * distInt θ) := by ring

lemma norm_sum_Ex_Icc_le_of_le {M₁ M : ℕ} (h : M₁ ≤ M) (θ : ℝ) :
    ‖∑ m ∈ Finset.Icc 1 M₁, Ex (θ * (m : ℝ))‖ ≤ geomCap (M : ℝ) θ :=
  (norm_sum_Ex_Icc_le M₁ θ).trans (geomCap_mono_M (by exact_mod_cast h) θ)

/-! ## Section 2: Vaughan's Harmonic-Cap Bound & `(h / φ(h))`-Weighted Sum -/

/-- Elementary monotonicity of `t ↦ t * (1 + log (Y / t))` on `(0, Y]` (zero calculus). -/
lemma mul_one_add_log_div_mono {t U Y : ℝ} (ht : 0 < t) (htU : t ≤ U) (hUY : U ≤ Y) :
    t * (1 + Real.log (Y / t)) ≤ U * (1 + Real.log (Y / U)) := by
  have hU : 0 < U := lt_of_lt_of_le ht htU
  have hY : 0 < Y := lt_of_lt_of_le hU hUY
  have hlog_split : Real.log (Y / t) = Real.log (Y / U) + Real.log (U / t) := by
    rw [← Real.log_mul (div_pos hY hU).ne' (div_pos hU ht).ne']
    congr 1; field_simp [hU.ne', ht.ne']
  have hlog_Ut : Real.log (U / t) ≤ U / t - 1 := Real.log_le_sub_one_of_pos (div_pos hU ht)
  have h1 : t * Real.log (U / t) ≤ U - t := by
    calc
      t * Real.log (U / t) ≤ t * (U / t - 1) := mul_le_mul_of_nonneg_left hlog_Ut ht.le
      _ = U - t := by field_simp [ht.ne']
  have hlog_YU_nn : 0 ≤ Real.log (Y / U) := Real.log_nonneg ((one_le_div hU).mpr hUY)
  rw [hlog_split]
  nlinarith

/-- Truncated harmonic-cap sum `∑_{r=1}^L min M_cap (qR / r) ≤ qR * (2 + log (max 1 (L * M_cap / qR)))`. -/
lemma sum_min_div_le (L : ℕ) {M_cap qR : ℝ} (hM : 0 < M_cap) (hq : 0 < qR) :
    (∑ r ∈ Finset.Icc 1 L, min M_cap (qR / (r : ℝ))) ≤
      qR * (2 + Real.log (max 1 ((L : ℝ) * M_cap / qR))) := by
  let r₀ : ℕ := ⌊qR / M_cap⌋₊
  have hr0_le : (r₀ : ℝ) ≤ qR / M_cap := Nat.floor_le (div_nonneg hq.le hM.le)
  have hlog_nn : 0 ≤ Real.log (max 1 ((L : ℝ) * M_cap / qR)) := Real.log_nonneg (le_max_left _ _)
  by_cases hL : L ≤ r₀
  · calc
      (∑ r ∈ Finset.Icc 1 L, min M_cap (qR / (r : ℝ)))
        ≤ ∑ _r ∈ Finset.Icc 1 L, M_cap := Finset.sum_le_sum fun _ _ => min_le_left _ _
      _ = (L : ℝ) * M_cap := by rw [Finset.sum_const, Nat.card_Icc]; simp
      _ ≤ (r₀ : ℝ) * M_cap := mul_le_mul_of_nonneg_right (by exact_mod_cast hL) hM.le
      _ ≤ (qR / M_cap) * M_cap := mul_le_mul_of_nonneg_right hr0_le hM.le
      _ = qR := div_mul_cancel₀ qR hM.ne'
      _ ≤ qR * (2 + Real.log (max 1 ((L : ℝ) * M_cap / qR))) := by nlinarith
  · push Not at hL
    have hsplit : Finset.Icc 1 L = Finset.Icc 1 r₀ ∪ Finset.Icc (r₀ + 1) L := by
      ext r; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc 1 r₀) (Finset.Icc (r₀ + 1) L) := by
      rw [Finset.disjoint_left]; intro r h1 h2
      have := (Finset.mem_Icc.mp h1).2; have := (Finset.mem_Icc.mp h2).1; omega
    rw [hsplit, Finset.sum_union hdisj]
    have hpart1 : (∑ r ∈ Finset.Icc 1 r₀, min M_cap (qR / (r : ℝ))) ≤ (r₀ : ℝ) * M_cap := by
      calc
        _ ≤ ∑ _r ∈ Finset.Icc 1 r₀, M_cap := Finset.sum_le_sum fun _ _ => min_le_left _ _
        _ = (r₀ : ℝ) * M_cap := by rw [Finset.sum_const, Nat.card_Icc]; simp
    have hpart2 : (∑ r ∈ Finset.Icc (r₀ + 1) L, min M_cap (qR / (r : ℝ))) ≤
        qR * ∑ r ∈ Finset.Icc (r₀ + 1) L, (1 : ℝ) / (r : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun r _ => (min_le_right _ _).trans_eq (by ring)
    by_cases hr0_eq0 : r₀ = 0
    · have hq_lt_M : qR < M_cap := by
        have := Nat.lt_floor_add_one (qR / M_cap)
        change qR / M_cap < (r₀ : ℝ) + 1 at this
        rw [hr0_eq0, Nat.cast_zero, zero_add] at this
        exact (div_lt_one hM).mp this
      have h1_le_L : 1 ≤ L := by omega
      have hsum_L := sum_inv_Icc_le h1_le_L
      have hL_le : (L : ℝ) ≤ (L : ℝ) * M_cap / qR := by
        rw [le_div_iff₀ hq]; nlinarith [show (0 : ℝ) ≤ (L : ℝ) by positivity]
      have hlogL : Real.log (L : ℝ) ≤ Real.log (max 1 ((L : ℝ) * M_cap / qR)) :=
        Real.log_le_log (by exact_mod_cast h1_le_L) (hL_le.trans (le_max_right _ _))
      rw [hr0_eq0, Nat.cast_zero, zero_mul] at hpart1
      rw [hr0_eq0, zero_add] at hpart2
      rw [hr0_eq0, zero_add]
      calc
        (∑ r ∈ Finset.Icc (1 : ℕ) 0, min M_cap (qR / (r : ℝ))) +
            (∑ r ∈ Finset.Icc 1 L, min M_cap (qR / (r : ℝ)))
          ≤ 0 + qR * (1 + Real.log (L : ℝ)) := add_le_add hpart1 (hpart2.trans (mul_le_mul_of_nonneg_left hsum_L hq.le))
        _ ≤ qR * (2 + Real.log (max 1 ((L : ℝ) * M_cap / qR))) := by nlinarith
    · have hr0_pos : 1 ≤ r₀ := Nat.one_le_iff_ne_zero.mpr hr0_eq0
      have hr0_R : (0 : ℝ) < (r₀ : ℝ) := by exact_mod_cast hr0_pos
      have htail : (∑ r ∈ Finset.Icc (r₀ + 1) L, (1 : ℝ) / (r : ℝ)) ≤ Real.log ((L : ℝ) / (r₀ : ℝ)) := by
        have ht : ∀ n : ℕ, r₀ ≤ n → (∑ r ∈ Finset.Icc (r₀ + 1) n, (1 : ℝ) / (r : ℝ)) ≤ Real.log ((n : ℝ) / (r₀ : ℝ)) := by
          intro n hn
          induction n, hn using Nat.le_induction with
          | base =>
            have hemp : Finset.Icc (r₀ + 1) r₀ = ∅ := by ext x; simp
            rw [hemp, Finset.sum_empty, div_self hr0_R.ne', Real.log_one]
          | succ k hk ih =>
            have hsp : Finset.Icc (r₀ + 1) (k + 1) = insert (k + 1) (Finset.Icc (r₀ + 1) k) := by
              ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            rw [hsp, Finset.sum_insert (by simp)]
            have hk_pos : (0 : ℝ) < (k : ℝ) := lt_of_lt_of_le hr0_R (by exact_mod_cast hk)
            have hstep : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ Real.log (((k + 1 : ℕ) : ℝ) / (r₀ : ℝ)) - Real.log ((k : ℝ) / (r₀ : ℝ)) := by
              rw [← Real.log_div (by positivity) (by positivity)]
              have harg : (((k + 1 : ℕ) : ℝ) / (r₀ : ℝ)) / ((k : ℝ) / (r₀ : ℝ)) = ((k + 1 : ℕ) : ℝ) / (k : ℝ) := by
                field_simp [hr0_R.ne', hk_pos.ne']
              rw [harg]
              have hinv := Real.log_le_sub_one_of_pos (show 0 < (k : ℝ) / ((k + 1 : ℕ) : ℝ) by positivity)
              rw [Real.log_div hk_pos.ne' (by positivity)] at hinv
              rw [Real.log_div (by positivity) hk_pos.ne']
              have hsub : 1 - (k : ℝ) / ((k + 1 : ℕ) : ℝ) = 1 / ((k + 1 : ℕ) : ℝ) := by push_cast; field_simp; ring
              linarith
            linarith
        exact ht L hL.le
      have hr0_ge : qR / (2 * M_cap) ≤ (r₀ : ℝ) := by
        have hlt := Nat.lt_floor_add_one (qR / M_cap)
        change qR / M_cap < (r₀ : ℝ) + 1 at hlt
        have hr0_1 : (1 : ℝ) ≤ (r₀ : ℝ) := by exact_mod_cast hr0_pos
        have hhalf : qR / (2 * M_cap) = (qR / M_cap) / 2 := by ring
        linarith
      have hratio : (L : ℝ) / (r₀ : ℝ) ≤ 2 * ((L : ℝ) * M_cap / qR) := by
        calc
          (L : ℝ) / (r₀ : ℝ) ≤ (L : ℝ) / (qR / (2 * M_cap)) :=
            div_le_div_of_nonneg_left (Nat.cast_nonneg L) (by positivity) hr0_ge
          _ = 2 * ((L : ℝ) * M_cap / qR) := by field_simp [hq.ne', hM.ne']
      have hlog_rat : Real.log ((L : ℝ) / (r₀ : ℝ)) ≤ 1 + Real.log (max 1 ((L : ℝ) * M_cap / qR)) := by
        have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
        have h1 : Real.log ((L : ℝ) / (r₀ : ℝ)) ≤ Real.log (2 * max 1 ((L : ℝ) * M_cap / qR)) :=
          Real.log_le_log (div_pos hL_pos hr0_R) (hratio.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)))
        rw [Real.log_mul (by norm_num) (by positivity)] at h1
        have hlog2 : Real.log 2 ≤ 1 := by
          have : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
          exact (Real.log_le_log (by norm_num) this).trans_eq (Real.log_exp 1)
        linarith
      have hp1 : (r₀ : ℝ) * M_cap ≤ qR :=
        (mul_le_mul_of_nonneg_right hr0_le hM.le).trans_eq (div_mul_cancel₀ qR hM.ne')
      calc
        (∑ r ∈ Finset.Icc 1 r₀, min M_cap (qR / (r : ℝ))) +
            (∑ r ∈ Finset.Icc (r₀ + 1) L, min M_cap (qR / (r : ℝ)))
          ≤ qR + qR * (1 + Real.log (max 1 ((L : ℝ) * M_cap / qR))) := by
            exact add_le_add (hpart1.trans hp1) (hpart2.trans (mul_le_mul_of_nonneg_left (htail.trans hlog_rat) hq.le))
        _ = qR * (2 + Real.log (max 1 ((L : ℝ) * M_cap / qR))) := by ring

/-- Antitone rearrangement on `Finset.Icc 1 q_d`: any subset `S` of cardinality `≤ L` has smaller
sum than `Finset.Icc 1 L` for an antitone nonneg function `g`. -/
private lemma sum_antitone_subset_le {g : ℕ → ℝ} (hg_anti : ∀ a b, 1 ≤ a → a ≤ b → g b ≤ g a)
    (hg_nn : ∀ a, 0 ≤ g a) {S : Finset ℕ} (hS_pos : ∀ r ∈ S, 1 ≤ r) {L : ℕ} (hcard : S.card ≤ L) :
    (∑ r ∈ S, g r) ≤ ∑ r ∈ Finset.Icc 1 L, g r := by
  let S_lo := S.filter (fun r => r ≤ L)
  let S_hi := S.filter (fun r => ¬ r ≤ L)
  let I_miss := (Finset.Icc 1 L) \ S_lo
  have hS_split : S = S_lo ∪ S_hi := by
    ext r; simp only [S_lo, S_hi, Finset.mem_union, Finset.mem_filter]
    by_cases h : r ≤ L <;> simp [h]
  have hS_disj : Disjoint S_lo S_hi := by
    rw [Finset.disjoint_left]; intro r h1 h2
    exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  have hSlo_sub : S_lo ⊆ Finset.Icc 1 L := fun r hr =>
    Finset.mem_Icc.mpr ⟨hS_pos r (Finset.mem_filter.mp hr).1, (Finset.mem_filter.mp hr).2⟩
  have hI_split : Finset.Icc 1 L = S_lo ∪ I_miss := (Finset.union_sdiff_of_subset hSlo_sub).symm
  have hI_disj : Disjoint S_lo I_miss := Finset.disjoint_sdiff
  have hcard_hi : S_hi.card ≤ I_miss.card := by
    have h1 : S_lo.card + S_hi.card = S.card := by
      rw [← Finset.card_union_of_disjoint hS_disj, ← hS_split]
    have h2 : S_lo.card + I_miss.card = L := by
      rw [← Finset.card_union_of_disjoint hI_disj, ← hI_split, Nat.card_Icc]; omega
    omega
  rw [hS_split, Finset.sum_union hS_disj, hI_split, Finset.sum_union hI_disj]
  have hhi_le : (∑ r ∈ S_hi, g r) ≤ (S_hi.card : ℝ) * g L := by
    calc
      (∑ r ∈ S_hi, g r) ≤ ∑ _r ∈ S_hi, g L := Finset.sum_le_sum fun r hr => by
        have hgt : L < r := Nat.lt_of_not_ge (Finset.mem_filter.mp hr).2
        by_cases hL0 : L = 0
        · exfalso; have hpos_c : 0 < S.card := Finset.card_pos.mpr ⟨r, (Finset.mem_filter.mp hr).1⟩; omega
        · exact hg_anti L r (by omega) hgt.le
      _ = (S_hi.card : ℝ) * g L := by rw [Finset.sum_const, nsmul_eq_mul]
  have hmiss_ge : (I_miss.card : ℝ) * g L ≤ ∑ r ∈ I_miss, g r := by
    calc
      (I_miss.card : ℝ) * g L = ∑ _r ∈ I_miss, g L := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ r ∈ I_miss, g r := Finset.sum_le_sum fun r hr => by
        have hI := Finset.mem_Icc.mp (Finset.mem_sdiff.mp hr).1
        exact hg_anti r L hI.1 hI.2
  exact add_le_add le_rfl (hhi_le.trans ((mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_hi) (hg_nn L)).trans hmiss_ge))

/-- Single-block Vaughan harmonic-cap bound on `k ∈ Icc (k₀ + 1) (k₀ + L)` of length `L ≤ q_d / 2`. -/
lemma sum_geomCap_block_le (k₀ : ℕ) {L q_d : ℕ} {a_d : ℤ} {M_cap θ δ : ℝ}
    (hL : 1 ≤ L) (hM : 0 < M_cap) (hq : 4 ≤ q_d) (hcop : Nat.Coprime a_d.natAbs q_d)
    (hLq : L ≤ q_d / 2) (happrox : |θ - (a_d : ℝ) / (q_d : ℝ)| ≤ δ)
    (hLδ : (L : ℝ) * δ ≤ 1 / (4 * (q_d : ℝ))) :
    (∑ k ∈ Finset.Icc (k₀ + 1) (k₀ + L), geomCap M_cap (θ * (k : ℝ))) ≤
      3 * M_cap + 2 * (q_d : ℝ) * (2 + Real.log (max 1 ((L : ℝ) * M_cap / (q_d : ℝ)))) := by
  have : NeZero q_d := ⟨by omega⟩
  have hqR : (0 : ℝ) < (q_d : ℝ) := by exact_mod_cast (by omega : 0 < q_d)
  let β : ℝ := θ - (a_d : ℝ) / (q_d : ℝ)
  have hβ : |β| ≤ δ := happrox
  let c₀ : ℤ := round ((q_d : ℝ) * (β * (k₀ : ℝ)))
  have hc₀ : |(q_d : ℝ) * (β * (k₀ : ℝ)) - (c₀ : ℝ)| ≤ 1 / 2 := abs_sub_round _
  -- Reindex k = k₀ + j for j ∈ Icc 1 L
  have hrew : (∑ k ∈ Finset.Icc (k₀ + 1) (k₀ + L), geomCap M_cap (θ * (k : ℝ))) =
      ∑ j ∈ Finset.Icc 1 L, geomCap M_cap (θ * ((k₀ + j : ℕ) : ℝ)) := by
    refine Finset.sum_bij (fun k _ => k - k₀) ?_ ?_ ?_ ?_
    · intro k hk; obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hk; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro k₁ h1 k₂ h2 heq
      have := (Finset.mem_Icc.mp h1).1; have := (Finset.mem_Icc.mp h2).1; omega
    · intro j hj; refine ⟨k₀ + j, Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hj).1; omega,
        by have := (Finset.mem_Icc.mp hj).2; omega⟩, by omega⟩
    · intro k hk
      congr 2
      exact_mod_cast (show k = k₀ + (k - k₀) by have := (Finset.mem_Icc.mp hk).1; omega)
  rw [hrew]
  -- Balanced residue r(j) ∈ (-q_d/2, q_d/2] of (a_d * (k₀ + j) + c₀) mod q_d
  let zres : ℕ → ZMod q_d := fun j => ((a_d * ((k₀ + j : ℕ) : ℤ) + c₀ : ℤ) : ZMod q_d)
  let rbal : ℕ → ℤ := fun j =>
    let v : ℕ := (zres j).val
    if 2 * v ≤ q_d then (v : ℤ) else (v : ℤ) - (q_d : ℤ)
  have hzres_inj : Set.InjOn zres (↑(Finset.Icc 1 L) : Set ℕ) := by
    intro j₁ h1 j₂ h2 heq
    have hu : IsUnit ((a_d : ℤ) : ZMod q_d) := by
      have ha_cop : IsCoprime (a_d : ℤ) (q_d : ℤ) := by
        simpa [Int.isCoprime_iff_gcd_eq_one, Int.gcd] using hcop
      exact (ZMod.isUnit_iff_coprime a_d.natAbs q_d).mpr hcop |> fun hu' => by
        rcases Int.natAbs_eq a_d with h | h
        · rwa [h, Int.cast_natCast]
        · rw [h, Int.cast_neg, Int.cast_natCast]; exact hu'.neg
    have hdiff0 : ((a_d : ℤ) : ZMod q_d) * (((j₁ : ℤ) - (j₂ : ℤ) : ℤ) : ZMod q_d) = 0 := by
      have hsub := sub_eq_zero.mpr heq
      dsimp only [zres] at hsub
      push_cast at hsub ⊢
      linear_combination hsub
    have hj_eq : (j₁ : ZMod q_d) = (j₂ : ZMod q_d) := by
      have := hu.mul_right_eq_zero.mp hdiff0
      push_cast at this; exact sub_eq_zero.mp this
    have hj1_lt : j₁ < q_d := by have := (Finset.mem_Icc.mp h1).2; omega
    have hj2_lt : j₂ < q_d := by have := (Finset.mem_Icc.mp h2).2; omega
    have hmod := (ZMod.natCast_eq_natCast_iff j₁ j₂ q_d).mp hj_eq
    change j₁ % q_d = j₂ % q_d at hmod
    rwa [Nat.mod_eq_of_lt hj1_lt, Nat.mod_eq_of_lt hj2_lt] at hmod
  have hrbal_inj : Set.InjOn rbal (↑(Finset.Icc 1 L) : Set ℕ) := by
    intro j₁ h1 j₂ h2 heq
    apply hzres_inj h1 h2
    have hcast : ∀ j, ((rbal j : ℤ) : ZMod q_d) = zres j := fun j => by
      dsimp only [rbal]; split_ifs
      · simp
      · push_cast; simp
    rw [← hcast j₁, ← hcast j₂, heq]
  have hrbal_dist : ∀ j ∈ Finset.Icc 1 L, 2 ≤ (rbal j).natAbs →
      ((rbal j).natAbs : ℝ) / (2 * (q_d : ℝ)) ≤ distInt (θ * ((k₀ + j : ℕ) : ℝ)) := by
    intro j hj hge2
    have hj_le : (j : ℝ) ≤ (L : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hj).2
    have herr : |((q_d : ℝ) * (β * (k₀ : ℝ)) - (c₀ : ℝ)) + (q_d : ℝ) * (β * (j : ℝ))| ≤ 3 / 4 := by
      have h2 : |(q_d : ℝ) * (β * (j : ℝ))| ≤ 1 / 4 := by
        rw [abs_mul, abs_mul, abs_of_pos hqR, abs_of_nonneg (Nat.cast_nonneg j : (0 : ℝ) ≤ (j : ℝ))]
        calc
          (q_d : ℝ) * (|β| * (j : ℝ)) ≤ (q_d : ℝ) * (δ * (L : ℝ)) := by
            have hδ_nn : 0 ≤ δ := (abs_nonneg β).trans hβ
            gcongr
          _ = (q_d : ℝ) * ((L : ℝ) * δ) := by ring
          _ ≤ (q_d : ℝ) * (1 / (4 * (q_d : ℝ))) := mul_le_mul_of_nonneg_left hLδ hqR.le
          _ = 1 / 4 := by field_simp [hqR.ne']
      exact (abs_add_le _ _).trans (by linarith)
    -- Express θ * (k₀ + j) = rbal j / q_d + int + err / q_d
    have hcong : ((a_d * ((k₀ + j : ℕ) : ℤ) + c₀ - rbal j : ℤ) : ZMod q_d) = 0 := by
      push_cast
      have hcast : ((rbal j : ℤ) : ZMod q_d) = zres j := by
        dsimp only [rbal]; split_ifs
        · simp
        · push_cast; simp
      rw [hcast]; dsimp only [zres]; push_cast; ring
    obtain ⟨m_int, hm_int⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q_d).mp hcong
    have hdecomp : θ * ((k₀ + j : ℕ) : ℝ) =
        ((rbal j : ℝ) / (q_d : ℝ) +
          (((q_d : ℝ) * (β * (k₀ : ℝ)) - (c₀ : ℝ)) + (q_d : ℝ) * (β * (j : ℝ))) / (q_d : ℝ)) +
          (m_int : ℝ) := by
      have hmR : ((a_d : ℝ) * ((k₀ : ℝ) + (j : ℝ)) + (c₀ : ℝ) - (rbal j : ℝ)) = (q_d : ℝ) * (m_int : ℝ) := by
        have := congrArg (Int.cast (R := ℝ)) hm_int
        push_cast at this; linarith
      dsimp only [β]
      push_cast
      field_simp [hqR.ne']
      linarith
    rw [hdecomp, distInt_add_int]
    have hdist_r : distInt ((rbal j : ℝ) / (q_d : ℝ)) = ((rbal j).natAbs : ℝ) / (q_d : ℝ) := by
      have hle_half : |(rbal j : ℝ) / (q_d : ℝ)| ≤ 1 / 2 := by
        rw [abs_div, abs_of_pos hqR, div_le_iff₀ hqR]
        dsimp only [rbal]
        have hv_lt : (zres j).val < q_d := ZMod.val_lt _
        split_ifs with h2v
        · push_cast
          rw [abs_of_nonneg (Nat.cast_nonneg _)]
          have : (2 : ℝ) * ((zres j).val : ℝ) ≤ (q_d : ℝ) := by exact_mod_cast h2v
          linarith
        · push_cast
          have hneg : ((zres j).val : ℝ) - (q_d : ℝ) ≤ 0 := by
            have : ((zres j).val : ℝ) < (q_d : ℝ) := by exact_mod_cast hv_lt
            linarith
          rw [abs_of_nonpos hneg]
          have : q_d < 2 * (zres j).val := by omega
          have : (q_d : ℝ) < 2 * ((zres j).val : ℝ) := by exact_mod_cast this
          linarith
      -- Since |x| ≤ 1/2, round x = 0 or |x| = 1/2, in either case distInt x = |x|!
      have h1 : distInt ((rbal j : ℝ) / (q_d : ℝ)) ≤ |(rbal j : ℝ) / (q_d : ℝ)| := by
        simpa using distInt_le ((rbal j : ℝ) / (q_d : ℝ)) 0
      have h2 : |(rbal j : ℝ) / (q_d : ℝ)| ≤ distInt ((rbal j : ℝ) / (q_d : ℝ)) := by
        unfold distInt
        set x := (rbal j : ℝ) / (q_d : ℝ)
        set k := round x
        by_cases hk0 : k = 0
        · simp [hk0]
        · have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by
            have hnat : (1 : ℝ) ≤ (k.natAbs : ℝ) := by exact_mod_cast (show 1 ≤ k.natAbs by omega)
            rwa [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
          have htri : |(k : ℝ)| - |x| ≤ |x - (k : ℝ)| := by
            have := abs_sub_abs_le_abs_sub (k : ℝ) x
            rwa [abs_sub_comm] at this
          linarith
      have heq := le_antisymm h1 h2
      rw [heq, abs_div, abs_of_pos hqR, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    have htri := distInt_sub_abs_le ((rbal j : ℝ) / (q_d : ℝ))
      ((((q_d : ℝ) * (β * (k₀ : ℝ)) - (c₀ : ℝ)) + (q_d : ℝ) * (β * (j : ℝ))) / (q_d : ℝ))
    rw [hdist_r, abs_div, abs_of_pos hqR] at htri
    have hge2R : (2 : ℝ) ≤ ((rbal j).natAbs : ℝ) := by exact_mod_cast hge2
    have hdiv_le : |((q_d : ℝ) * (β * (k₀ : ℝ)) - (c₀ : ℝ)) + (q_d : ℝ) * (β * (j : ℝ))| / (q_d : ℝ) ≤
        (3 / 4 : ℝ) / (q_d : ℝ) := div_le_div_of_nonneg_right herr hqR.le
    calc
      ((rbal j).natAbs : ℝ) / (2 * (q_d : ℝ))
        ≤ ((rbal j).natAbs : ℝ) / (q_d : ℝ) - (3 / 4 : ℝ) / (q_d : ℝ) := by
          rw [show ((rbal j).natAbs : ℝ) / (2 * (q_d : ℝ)) = (((rbal j).natAbs : ℝ) / 2) / (q_d : ℝ) by ring,
            ← sub_div]
          exact div_le_div_of_nonneg_right (by linarith) hqR.le
      _ ≤ _ := by linarith
  -- Partition j ∈ Icc 1 L into J₀ (|rbal j| ≤ 1), J_+ (rbal j ≥ 2), J_- (rbal j ≤ -2)
  let J₀ := (Finset.Icc 1 L).filter (fun j => (rbal j).natAbs ≤ 1)
  let Jp := (Finset.Icc 1 L).filter (fun j => 2 ≤ rbal j)
  let Jm := (Finset.Icc 1 L).filter (fun j => rbal j ≤ -2)
  have hpart : (∑ j ∈ Finset.Icc 1 L, geomCap M_cap (θ * ((k₀ + j : ℕ) : ℝ))) =
      (∑ j ∈ J₀, geomCap M_cap (θ * ((k₀ + j : ℕ) : ℝ))) +
      (∑ j ∈ Jp, geomCap M_cap (θ * ((k₀ + j : ℕ) : ℝ))) +
      (∑ j ∈ Jm, geomCap M_cap (θ * ((k₀ + j : ℕ) : ℝ))) := by
    have hu : Finset.Icc 1 L = J₀ ∪ Jp ∪ Jm := by
      ext j; simp only [J₀, Jp, Jm, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hj
        rcases le_or_gt (rbal j).natAbs 1 with h | h
        · left; left; exact ⟨hj, h⟩
        · rcases le_or_gt 0 (rbal j) with hp | hm
          · left; right; exact ⟨hj, by omega⟩
          · right; exact ⟨hj, by omega⟩
      · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
    have hd1 : Disjoint J₀ Jp := by
      rw [Finset.disjoint_left]; intro j h1 h2
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
    have hd2 : Disjoint (J₀ ∪ Jp) Jm := by
      rw [Finset.disjoint_left]; intro j h1 h2
      have h2' := (Finset.mem_filter.mp h2).2
      rcases Finset.mem_union.mp h1 with h1a | h1b
      · have := (Finset.mem_filter.mp h1a).2; omega
      · have := (Finset.mem_filter.mp h1b).2; omega
    conv_lhs => rw [hu]
    rw [Finset.sum_union hd2, Finset.sum_union hd1]
  rw [hpart]
  have hJ0_card : J₀.card ≤ 3 := by
    have hsub : J₀.image rbal ⊆ ({-1, 0, 1} : Finset ℤ) := by
      intro x hx
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
      have := (Finset.mem_filter.mp hj).2
      simp only [Finset.mem_insert, Finset.mem_singleton]; omega
    have hinj0 : Set.InjOn rbal (↑J₀ : Set ℕ) := hrbal_inj.mono (by intro j hj; exact (Finset.mem_filter.mp hj).1)
    calc
      J₀.card = (J₀.image rbal).card := (Finset.card_image_of_injOn hinj0).symm
      _ ≤ ({-1, 0, 1} : Finset ℤ).card := Finset.card_le_card hsub
      _ ≤ 3 := by decide
  have hsum_J0 : (∑ j ∈ J₀, geomCap M_cap (θ * ((k₀ + j : ℕ) : ℝ))) ≤ 3 * M_cap := by
    calc
      _ ≤ ∑ _j ∈ J₀, M_cap := Finset.sum_le_sum fun _ _ => geomCap_le_left _
      _ = (J₀.card : ℝ) * M_cap := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 3 * M_cap := mul_le_mul_of_nonneg_right (by exact_mod_cast hJ0_card) hM.le
  have hsum_half : ∀ J_s : Finset ℕ, J_s ⊆ Finset.Icc 1 L →
      (∀ j ∈ J_s, 2 ≤ (rbal j).natAbs) →
      Set.InjOn (fun j => (rbal j).natAbs) (↑J_s : Set ℕ) →
      (∑ j ∈ J_s, geomCap M_cap (θ * ((k₀ + j : ℕ) : ℝ))) ≤
        (q_d : ℝ) * (2 + Real.log (max 1 ((L : ℝ) * M_cap / (q_d : ℝ)))) := by
    intro J_s hsub hge2 hinj_abs
    have h1 : (∑ j ∈ J_s, geomCap M_cap (θ * ((k₀ + j : ℕ) : ℝ))) ≤
        ∑ j ∈ J_s, min M_cap ((q_d : ℝ) / ((rbal j).natAbs : ℝ)) := by
      refine Finset.sum_le_sum fun j hj => ?_
      have hd := hrbal_dist j (hsub hj) (hge2 j hj)
      have hd_pos : 0 < distInt (θ * ((k₀ + j : ℕ) : ℝ)) :=
        lt_of_lt_of_le (by
          have : (0 : ℝ) < ((rbal j).natAbs : ℝ) := by exact_mod_cast (by have := hge2 j hj; omega : 0 < (rbal j).natAbs)
          positivity) hd
      refine le_min (geomCap_le_left _) ((geomCap_le_inv hd_pos).trans ?_)
      have hden : ((rbal j).natAbs : ℝ) / (q_d : ℝ) ≤ 2 * distInt (θ * ((k₀ + j : ℕ) : ℝ)) := by
        have := mul_le_mul_of_nonneg_left hd (by norm_num : (0 : ℝ) ≤ 2)
        have hEq : 2 * (((rbal j).natAbs : ℝ) / (2 * (q_d : ℝ))) = ((rbal j).natAbs : ℝ) / (q_d : ℝ) := by ring
        linarith
      calc
        1 / (2 * distInt (θ * ((k₀ + j : ℕ) : ℝ)))
          ≤ 1 / (((rbal j).natAbs : ℝ) / (q_d : ℝ)) :=
            div_le_div_of_nonneg_left zero_le_one (by
              have : (0 : ℝ) < ((rbal j).natAbs : ℝ) := by exact_mod_cast (by have := hge2 j hj; omega : 0 < (rbal j).natAbs)
              positivity) hden
        _ = (q_d : ℝ) / ((rbal j).natAbs : ℝ) := by rw [one_div_div]
    refine h1.trans ?_
    rw [← Finset.sum_image (f := fun (r : ℕ) => min M_cap ((q_d : ℝ) / (r : ℝ))) hinj_abs]
    have hcard_img : (J_s.image (fun j => (rbal j).natAbs)).card ≤ L := by
      calc
        (J_s.image (fun j => (rbal j).natAbs)).card ≤ J_s.card := Finset.card_image_le
        _ ≤ (Finset.Icc 1 L).card := Finset.card_le_card hsub
        _ = L := by rw [Nat.card_Icc]; omega
    have hpos_img : ∀ r ∈ J_s.image (fun j => (rbal j).natAbs), 1 ≤ r := by
      intro r hr; obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hr; have := hge2 j hj; omega
    have hanti := sum_antitone_subset_le (g := fun (r : ℕ) => min M_cap ((q_d : ℝ) / (r : ℝ)))
      (fun a b ha hab => min_le_min_left M_cap (div_le_div_of_nonneg_left hqR.le (by exact_mod_cast ha) (by exact_mod_cast hab)))
      (fun a => le_min hM.le (by positivity)) hpos_img hcard_img
    exact hanti.trans (sum_min_div_le L hM hqR)
  have hsum_Jp := hsum_half Jp (Finset.filter_subset _ _)
    (fun j hj => by have := (Finset.mem_filter.mp hj).2; omega)
    (fun j₁ h1 j₂ h2 heq => by
      dsimp only at heq
      apply hrbal_inj (Finset.mem_filter.mp h1).1 (Finset.mem_filter.mp h2).1
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega)
  have hsum_Jm := hsum_half Jm (Finset.filter_subset _ _)
    (fun j hj => by have := (Finset.mem_filter.mp hj).2; omega)
    (fun j₁ h1 j₂ h2 heq => by
      dsimp only at heq
      apply hrbal_inj (Finset.mem_filter.mp h1).1 (Finset.mem_filter.mp h2).1
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega)
  linarith

/-- Full-range Vaughan harmonic-cap bound on `k ∈ Icc 1 H` by tiling blocks of length `L_blk`. -/
lemma sum_geomCap_le (H : ℕ) {q_d L_blk : ℕ} {a_d : ℤ} {M_cap θ δ : ℝ}
    (hL : 1 ≤ L_blk) (hM : 0 < M_cap) (hq : 4 ≤ q_d) (hcop : Nat.Coprime a_d.natAbs q_d)
    (hLq : L_blk ≤ q_d / 2) (happrox : |θ - (a_d : ℝ) / (q_d : ℝ)| ≤ δ)
    (hLδ : (L_blk : ℝ) * δ ≤ 1 / (4 * (q_d : ℝ))) :
    (∑ k ∈ Finset.Icc 1 H, geomCap M_cap (θ * (k : ℝ))) ≤
      ((H : ℝ) / (L_blk : ℝ)) * (3 * M_cap + 2 * (q_d : ℝ) * (2 + Real.log (max 1 ((L_blk : ℝ) * M_cap / (q_d : ℝ))))) +
      (3 * M_cap + 2 * (q_d : ℝ) * (2 + Real.log (max 1 ((min H L_blk : ℝ) * M_cap / (q_d : ℝ))))) := by
  let B : ℕ := H / L_blk
  let rem : ℕ := H % L_blk
  have hH_eq : B * L_blk + rem = H := by
    have := Nat.div_add_mod H L_blk; rw [mul_comm] at this; exact this
  have hsplit : Finset.Icc 1 H =
      (Finset.range B).biUnion (fun b => Finset.Icc (b * L_blk + 1) (b * L_blk + L_blk)) ∪
      Finset.Icc (B * L_blk + 1) (B * L_blk + rem) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_biUnion, Finset.mem_range]
    constructor
    · intro ⟨hk1, hkH⟩
      by_cases hle : k ≤ B * L_blk
      · left
        refine ⟨(k - 1) / L_blk, ?_, ?_, ?_⟩
        · have : k - 1 < B * L_blk := by omega
          exact (Nat.div_lt_iff_lt_mul (by omega)).mpr this
        · have := Nat.div_mul_le_self (k - 1) L_blk; omega
        · have := Nat.lt_div_mul_add (a := k - 1) (b := L_blk) (by omega); omega
      · right; omega
    · rintro (⟨b, hb, h1, h2⟩ | ⟨h1, h2⟩)
      · have : (b + 1) * L_blk ≤ B * L_blk := Nat.mul_le_mul_right L_blk (by omega)
        have : b * L_blk + L_blk = (b + 1) * L_blk := by ring
        omega
      · omega
  have hdisj_bi : Set.PairwiseDisjoint (↑(Finset.range B) : Set ℕ)
      (fun b => Finset.Icc (b * L_blk + 1) (b * L_blk + L_blk)) := by
    intro b₁ _ b₂ _ hne
    change Disjoint _ _; rw [Finset.disjoint_left]; intro k h1 h2
    obtain ⟨h1a, h1b⟩ := Finset.mem_Icc.mp h1; obtain ⟨h2a, h2b⟩ := Finset.mem_Icc.mp h2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (b₁ + 1) * L_blk ≤ b₂ * L_blk := Nat.mul_le_mul_right L_blk (by omega)
      have : b₁ * L_blk + L_blk = (b₁ + 1) * L_blk := by ring
      omega
    · have : (b₂ + 1) * L_blk ≤ b₁ * L_blk := Nat.mul_le_mul_right L_blk (by omega)
      have : b₂ * L_blk + L_blk = (b₂ + 1) * L_blk := by ring
      omega
  have hdisj_rem : Disjoint ((Finset.range B).biUnion (fun b => Finset.Icc (b * L_blk + 1) (b * L_blk + L_blk)))
      (Finset.Icc (B * L_blk + 1) (B * L_blk + rem)) := by
    rw [Finset.disjoint_left]; intro k h1 h2
    obtain ⟨b, hb, hkb⟩ := Finset.mem_biUnion.mp h1
    have hb_lt := Finset.mem_range.mp hb
    have h1b := (Finset.mem_Icc.mp hkb).2
    have h2a := (Finset.mem_Icc.mp h2).1
    have : (b + 1) * L_blk ≤ B * L_blk := Nat.mul_le_mul_right L_blk (by omega)
    have : b * L_blk + L_blk = (b + 1) * L_blk := by ring
    omega
  rw [hsplit, Finset.sum_union hdisj_rem, Finset.sum_biUnion hdisj_bi]
  have hmain : (∑ b ∈ Finset.range B, ∑ k ∈ Finset.Icc (b * L_blk + 1) (b * L_blk + L_blk),
      geomCap M_cap (θ * (k : ℝ))) ≤
      ((H : ℝ) / (L_blk : ℝ)) * (3 * M_cap + 2 * (q_d : ℝ) * (2 + Real.log (max 1 ((L_blk : ℝ) * M_cap / (q_d : ℝ))))) := by
    have hB_le : (B : ℝ) ≤ (H : ℝ) / (L_blk : ℝ) := by
      have : (B : ℝ) * (L_blk : ℝ) ≤ (H : ℝ) := by exact_mod_cast (by omega : B * L_blk ≤ H)
      exact (le_div_iff₀ (by exact_mod_cast (by omega : 0 < L_blk))).mpr this
    have hterm_nn : 0 ≤ 3 * M_cap + 2 * (q_d : ℝ) * (2 + Real.log (max 1 ((L_blk : ℝ) * M_cap / (q_d : ℝ)))) := by
      have : 0 ≤ Real.log (max 1 ((L_blk : ℝ) * M_cap / (q_d : ℝ))) := Real.log_nonneg (le_max_left _ _)
      positivity
    calc
      _ ≤ ∑ _b ∈ Finset.range B,
            (3 * M_cap + 2 * (q_d : ℝ) * (2 + Real.log (max 1 ((L_blk : ℝ) * M_cap / (q_d : ℝ))))) :=
          Finset.sum_le_sum fun b _ => sum_geomCap_block_le (b * L_blk) hL hM hq hcop hLq happrox hLδ
      _ = (B : ℝ) * _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hB_le hterm_nn
  have hrem_bd : (∑ k ∈ Finset.Icc (B * L_blk + 1) (B * L_blk + rem), geomCap M_cap (θ * (k : ℝ))) ≤
      3 * M_cap + 2 * (q_d : ℝ) * (2 + Real.log (max 1 ((min H L_blk : ℝ) * M_cap / (q_d : ℝ)))) := by
    by_cases hrem0 : rem = 0
    · have hemp : Finset.Icc (B * L_blk + 1) (B * L_blk + rem) = ∅ := by ext x; simp [hrem0]
      rw [hemp, Finset.sum_empty]
      have : 0 ≤ Real.log (max 1 ((min H L_blk : ℝ) * M_cap / (q_d : ℝ))) := Real.log_nonneg (le_max_left _ _)
      positivity
    · have hrem1 : 1 ≤ rem := Nat.one_le_iff_ne_zero.mpr hrem0
      have hrem_le : rem ≤ min H L_blk := le_min (by omega) (Nat.mod_lt H (by omega)).le
      have hrem_Lq : rem ≤ q_d / 2 := (Nat.mod_lt H (by omega)).le.trans hLq
      have hrem_Lδ : (rem : ℝ) * δ ≤ 1 / (4 * (q_d : ℝ)) := by
        have hδ_nn : 0 ≤ δ := (abs_nonneg _).trans happrox
        exact (mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.mod_lt H (by omega)).le) hδ_nn).trans hLδ
      refine (sum_geomCap_block_le (B * L_blk) hrem1 hM hq hcop hrem_Lq happrox hrem_Lδ).trans ?_
      have hle_R : (rem : ℝ) ≤ (min H L_blk : ℝ) := by exact_mod_cast hrem_le
      have hmax : max 1 ((rem : ℝ) * M_cap / (q_d : ℝ)) ≤ max 1 ((min H L_blk : ℝ) * M_cap / (q_d : ℝ)) :=
        max_le_max_left 1 (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hle_R hM.le) (Nat.cast_nonneg _))
      have hlog := Real.log_le_log (by positivity) hmax
      nlinarith [Nat.cast_nonneg (α := ℝ) q_d]
  exact add_le_add hmain hrem_bd

/-- Elementary universal lower bound `√(d / 2) ≤ φ(d)` for every `d ≥ 1`. -/
lemma sqrt_div_two_le_totient {d : ℕ} (hd : 1 ≤ d) :
    Real.sqrt ((d : ℝ) / 2) ≤ (Nat.totient d : ℝ) := by
  have hsq : (d : ℝ) ≤ 2 * (Nat.totient d : ℝ) ^ 2 := by
    suffices hnat : d ≤ 2 * (Nat.totient d) ^ 2 by exact_mod_cast hnat
    -- Prove by strong induction peeling off prime powers!
    induction d using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn1 : n = 1
      · subst hn1; norm_num
      · have hgt1 : 1 < n := by omega
        obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hn1
        let k := n.factorization p
        have hk1 : 1 ≤ k := (Nat.Prime.dvd_iff_one_le_factorization hp (by omega)).mp hpd
        let m := n / p ^ k
        have hpow_dvd : p ^ k ∣ n := Nat.ordProj_dvd n p
        have hmul : p ^ k * m = n := Nat.mul_div_cancel' hpow_dvd
        have hm_pos : 1 ≤ m := by
          rcases Nat.eq_zero_or_pos m with h0 | hpos
          · rw [h0, mul_zero] at hmul; omega
          · exact hpos
        have hm_lt : m < n := by
          have hpk : 1 < p ^ k := one_lt_pow₀ hp.one_lt (by omega)
          nlinarith
        have hcop : Nat.Coprime (p ^ k) m := by
          refine (hp.coprime_iff_not_dvd.mpr ?_).pow_left k
          exact Nat.not_dvd_ordCompl hp (by omega)
        have hphi_mul : Nat.totient n = Nat.totient (p ^ k) * Nat.totient m := by
          rw [← hmul, Nat.totient_mul hcop]
        have hphi_pk : Nat.totient (p ^ k) = p ^ (k - 1) * (p - 1) := Nat.totient_prime_pow hp (by omega)
        rw [hphi_mul, hphi_pk]
        by_cases hp2 : p = 2
        · -- Even case: m is odd, so strengthen to m ≤ (φ m)^2 for odd m!
          have hodd_bound : ∀ u : ℕ, 1 ≤ u → Odd u → u ≤ (Nat.totient u) ^ 2 := by
            intro u
            induction u using Nat.strong_induction_on with
            | _ v ihv =>
              intro hv1 hvodd
              by_cases hv_eq1 : v = 1
              · subst hv_eq1; norm_num
              · obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd hv_eq1
                have hq3 : 3 ≤ q := by
                  have hq2 := hq.two_le
                  have hne2 : q ≠ 2 := fun h2 => by
                    rw [h2] at hqd; exact (Nat.not_even_iff_odd.mpr hvodd) (even_iff_two_dvd.mpr hqd)
                  omega
                let e := v.factorization q
                have he1 : 1 ≤ e := (Nat.Prime.dvd_iff_one_le_factorization hq (by omega)).mp hqd
                let w := v / q ^ e
                have hw_mul : q ^ e * w = v := Nat.mul_div_cancel' (Nat.ordProj_dvd v q)
                have hw_pos : 1 ≤ w := by
                  rcases Nat.eq_zero_or_pos w with h0 | hpos
                  · rw [h0, mul_zero] at hw_mul; omega
                  · exact hpos
                have hw_lt : w < v := by
                  have : 1 < q ^ e := one_lt_pow₀ hq.one_lt (by omega)
                  nlinarith
                have hw_odd : Odd w := by
                  by_contra hne
                  have hev : Even w := Nat.not_odd_iff_even.mp hne
                  have : Even v := hw_mul ▸ hev.mul_left _
                  exact (Nat.not_even_iff_odd.mpr hvodd) this
                have hcop_q : Nat.Coprime (q ^ e) w :=
                  (hq.coprime_iff_not_dvd.mpr (Nat.not_dvd_ordCompl hq (by omega))).pow_left e
                have hw_bd := ihv w hw_lt hw_pos hw_odd
                have hq_bd : q ^ e ≤ (q ^ (e - 1) * (q - 1)) ^ 2 := by
                  have h1 : q ≤ (q - 1) ^ 2 := by zify [show 1 ≤ q by omega]; nlinarith
                  have h2 : q ^ (e - 1) ≤ (q ^ (e - 1)) ^ 2 := Nat.le_self_pow (by decide) _
                  have h3 : q ^ e = q ^ (e - 1) * q := by
                    conv_lhs => rw [show e = (e - 1) + 1 by omega, pow_succ]
                  rw [h3, mul_pow]
                  exact Nat.mul_le_mul h2 h1
                rw [← hw_mul, Nat.totient_mul hcop_q, Nat.totient_prime_pow hq (by omega), mul_pow]
                exact Nat.mul_le_mul hq_bd hw_bd
          have hm_odd : Odd m := by
            rw [Nat.odd_iff]
            have hnot2 : ¬ 2 ∣ m := hp2 ▸ Nat.not_dvd_ordCompl hp (by omega)
            omega
          have hm_bd := hodd_bound m hm_pos hm_odd
          have h2k_bd : 2 ^ k ≤ 2 * (2 ^ (k - 1) * (2 - 1)) ^ 2 := by
            have hk_eq : 2 ^ k = 2 * 2 ^ (k - 1) := by
              conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
            rw [hk_eq, show 2 - 1 = 1 by decide, mul_one]
            exact Nat.mul_le_mul_left 2 (Nat.le_self_pow (by decide) _)
          rw [← hmul, hp2, mul_pow, ← mul_assoc]
          exact Nat.mul_le_mul h2k_bd hm_bd
        · have hp3 : 3 ≤ p := by have := hp.two_le; omega
          have hpk_bd : p ^ k ≤ (p ^ (k - 1) * (p - 1)) ^ 2 := by
            have h1 : p ≤ (p - 1) ^ 2 := by zify [show 1 ≤ p by omega]; nlinarith
            have h2 : p ^ (k - 1) ≤ (p ^ (k - 1)) ^ 2 := Nat.le_self_pow (by decide) _
            have h3 : p ^ k = p ^ (k - 1) * p := by
              conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
            rw [h3, mul_pow]
            exact Nat.mul_le_mul h2 h1
          have hm_bd := ih m hm_lt hm_pos
          rw [← hmul, mul_pow]
          calc
            p ^ k * m ≤ (p ^ (k - 1) * (p - 1)) ^ 2 * (2 * (Nat.totient m) ^ 2) :=
              Nat.mul_le_mul hpk_bd hm_bd
            _ = 2 * ((p ^ (k - 1) * (p - 1)) ^ 2 * (Nat.totient m) ^ 2) := by ring
  rw [Real.sqrt_le_iff]
  refine ⟨Nat.cast_nonneg _, ?_⟩
  linarith

/-- Tail bound `∑_{d ∈ Ioc D P} 1 / (d * φ(d)) ≤ 6 / √D` for `1 ≤ D`. -/
lemma sum_inv_mul_totient_tail_le {D P : ℕ} (hD : 1 ≤ D) :
    (∑ d ∈ Finset.Ioc D P, (1 : ℝ) / ((d : ℝ) * (Nat.totient d : ℝ))) ≤
      6 / Real.sqrt (D : ℝ) := by
  have hstep : ∀ d : ℕ, 2 ≤ d →
      (1 : ℝ) / ((d : ℝ) * (Nat.totient d : ℝ)) ≤
        3 * (1 / Real.sqrt ((d - 1 : ℕ) : ℝ) - 1 / Real.sqrt (d : ℝ)) := by
    intro d hd2
    have hd : 1 ≤ d := by omega
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
    have hdm1_pos : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < d - 1)
    have hphi := sqrt_div_two_le_totient hd
    have h1 : (1 : ℝ) / ((d : ℝ) * (Nat.totient d : ℝ)) ≤ Real.sqrt 2 / ((d : ℝ) * Real.sqrt (d : ℝ)) := by
      have hsqrt2 : Real.sqrt ((d : ℝ) / 2) = Real.sqrt (d : ℝ) / Real.sqrt 2 := Real.sqrt_div hd_pos.le 2
      rw [hsqrt2] at hphi
      calc
        (1 : ℝ) / ((d : ℝ) * (Nat.totient d : ℝ))
          ≤ 1 / ((d : ℝ) * (Real.sqrt (d : ℝ) / Real.sqrt 2)) :=
            div_le_div_of_nonneg_left zero_le_one (by positivity) (mul_le_mul_of_nonneg_left hphi hd_pos.le)
        _ = Real.sqrt 2 / ((d : ℝ) * Real.sqrt (d : ℝ)) := by field_simp
    have hdiff : 1 / (2 * (d : ℝ) * Real.sqrt (d : ℝ)) ≤
        1 / Real.sqrt ((d - 1 : ℕ) : ℝ) - 1 / Real.sqrt (d : ℝ) := by
      have hsq_d : Real.sqrt (d : ℝ) ^ 2 = (d : ℝ) := Real.sq_sqrt hd_pos.le
      have hsq_dm1 : Real.sqrt ((d - 1 : ℕ) : ℝ) ^ 2 = (d : ℝ) - 1 := by
        rw [Real.sq_sqrt hdm1_pos.le, Nat.cast_sub hd, Nat.cast_one]
      have hrat : 1 / Real.sqrt ((d - 1 : ℕ) : ℝ) - 1 / Real.sqrt (d : ℝ) =
          1 / (Real.sqrt ((d - 1 : ℕ) : ℝ) * Real.sqrt (d : ℝ) *
            (Real.sqrt (d : ℝ) + Real.sqrt ((d - 1 : ℕ) : ℝ))) := by
        have hprod : (Real.sqrt (d : ℝ) - Real.sqrt ((d - 1 : ℕ) : ℝ)) *
            (Real.sqrt (d : ℝ) + Real.sqrt ((d - 1 : ℕ) : ℝ)) = 1 := by
          linarith [hsq_d, hsq_dm1]
        have hsum_pos : 0 < Real.sqrt (d : ℝ) + Real.sqrt ((d - 1 : ℕ) : ℝ) := by positivity
        field_simp [hsum_pos.ne']
        linarith
      rw [hrat]
      apply div_le_div_of_nonneg_left zero_le_one (by positivity)
      have hle : Real.sqrt ((d - 1 : ℕ) : ℝ) ≤ Real.sqrt (d : ℝ) :=
        Real.sqrt_le_sqrt (by exact_mod_cast Nat.sub_le d 1)
      calc
        Real.sqrt ((d - 1 : ℕ) : ℝ) * Real.sqrt (d : ℝ) * (Real.sqrt (d : ℝ) + Real.sqrt ((d - 1 : ℕ) : ℝ))
          ≤ Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ) * (Real.sqrt (d : ℝ) + Real.sqrt (d : ℝ)) := by gcongr
        _ = 2 * (Real.sqrt (d : ℝ) ^ 2) * Real.sqrt (d : ℝ) := by ring
        _ = 2 * (d : ℝ) * Real.sqrt (d : ℝ) := by rw [hsq_d]
    have hrt2 : Real.sqrt 2 ≤ 3 / 2 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    calc
      (1 : ℝ) / ((d : ℝ) * (Nat.totient d : ℝ))
        ≤ Real.sqrt 2 / ((d : ℝ) * Real.sqrt (d : ℝ)) := h1
      _ ≤ (3 / 2) / ((d : ℝ) * Real.sqrt (d : ℝ)) := div_le_div_of_nonneg_right hrt2 (by positivity)
      _ = 3 * (1 / (2 * (d : ℝ) * Real.sqrt (d : ℝ))) := by ring
      _ ≤ 3 * (1 / Real.sqrt ((d - 1 : ℕ) : ℝ) - 1 / Real.sqrt (d : ℝ)) :=
          mul_le_mul_of_nonneg_left hdiff (by norm_num)
  have htele : ∀ n : ℕ, D ≤ n →
      (∑ d ∈ Finset.Ioc D n, (1 : ℝ) / ((d : ℝ) * (Nat.totient d : ℝ))) ≤
        3 * (1 / Real.sqrt (D : ℝ) - 1 / Real.sqrt (n : ℝ)) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      have hsp : Finset.Ioc D (k + 1) = insert (k + 1) (Finset.Ioc D k) := by
        ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
      rw [hsp, Finset.sum_insert (by simp)]
      have hs := hstep (k + 1) (by omega)
      simp only [Nat.add_sub_cancel] at hs
      linarith
  by_cases hDP : D ≤ P
  · refine (htele P hDP).trans ?_
    have : 0 ≤ 1 / Real.sqrt (P : ℝ) := by positivity
    have : 0 ≤ 1 / Real.sqrt (D : ℝ) := by positivity
    have h6 : 6 / Real.sqrt (D : ℝ) = 6 * (1 / Real.sqrt (D : ℝ)) := by ring
    linarith
  · have hemp : Finset.Ioc D P = ∅ := by ext x; simp; omega
    rw [hemp, Finset.sum_empty]; positivity

/-- Arithmetic combination helper for `sum_geomCap_div_small_le` (keeps heartbeat budget tiny). -/
private lemma sum_geomCap_combine_le {M P q d q_d L_blk : ℕ} {R' : ℝ}
    (hM : 16 ≤ M) (hP : 16 ≤ P) (hR' : 16 ≤ R')
    (hq_lo : R' ≤ (q : ℝ)) (hq_hi : (q : ℝ) ≤ (M : ℝ) / R')
    (hd_pos : 0 < d) (hqd_pos_nat : 0 < q_d) (hqd_le_q_nat : q_d ≤ q)
    (hLq : L_blk ≤ q_d / 2)
    (hL_ge : (q : ℝ) / (8 * (d : ℝ)) ≤ (L_blk : ℝ)) :
    (((P / d : ℕ) : ℝ) / (L_blk : ℝ)) *
      (3 * ((M : ℝ) / (P : ℝ)) + 2 * (q_d : ℝ) * (2 + Real.log (max 1 ((L_blk : ℝ) * ((M : ℝ) / (P : ℝ)) / (q_d : ℝ))))) +
    (3 * ((M : ℝ) / (P : ℝ)) +
      2 * (q_d : ℝ) * (2 + Real.log (max 1 ((min ((P / d : ℕ) : ℝ) (L_blk : ℝ)) * ((M : ℝ) / (P : ℝ)) / (q_d : ℝ))))) ≤
      70 * (M : ℝ) * (1 + Real.log R') / R' +
      6 * (M : ℝ) / (P : ℝ) +
      40 * (P : ℝ) * (1 + Real.log (M : ℝ)) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (by omega : 0 < P)
  have hq_pos : (0 : ℝ) < (q : ℝ) := lt_of_lt_of_le (by linarith) hq_lo
  have hqd_pos : (0 : ℝ) < (q_d : ℝ) := by exact_mod_cast hqd_pos_nat
  have hMcap_pos : 0 < (M : ℝ) / (P : ℝ) := div_pos hM_pos hP_pos
  have hlogR'_nn : 0 ≤ Real.log R' := Real.log_nonneg (by linarith)
  have hlogM_nn : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ M))
  have hqd_le_q : (q_d : ℝ) ≤ (q : ℝ) := by exact_mod_cast hqd_le_q_nat
  have hblocks : ((P / d : ℕ) : ℝ) / (L_blk : ℝ) ≤ 8 * (P : ℝ) / (q : ℝ) := by
    have hPd : ((P / d : ℕ) : ℝ) ≤ (P : ℝ) / (d : ℝ) := Nat.cast_div_le
    calc
      ((P / d : ℕ) : ℝ) / (L_blk : ℝ)
        ≤ ((P : ℝ) / (d : ℝ)) / ((q : ℝ) / (8 * (d : ℝ))) :=
          div_le_div₀ (by positivity) hPd (by positivity) hL_ge
      _ = 8 * (P : ℝ) / (q : ℝ) := by
          field_simp [hq_pos.ne', (show (d : ℝ) ≠ 0 by exact_mod_cast hd_pos.ne')]
  have hlog_bd1 : 2 + Real.log (max 1 ((L_blk : ℝ) * ((M : ℝ) / (P : ℝ)) / (q_d : ℝ))) ≤ 2 + Real.log (M : ℝ) := by
    have hmax_le : max 1 ((L_blk : ℝ) * ((M : ℝ) / (P : ℝ)) / (q_d : ℝ)) ≤ (M : ℝ) := by
      refine max_le (by exact_mod_cast (by omega : 1 ≤ M)) ?_
      have hLqR : (L_blk : ℝ) ≤ (q_d : ℝ) := by exact_mod_cast (hLq.trans (Nat.div_le_self q_d 2))
      have hP1 : (1 : ℝ) ≤ (P : ℝ) := by exact_mod_cast (by omega : 1 ≤ P)
      calc
        (L_blk : ℝ) * ((M : ℝ) / (P : ℝ)) / (q_d : ℝ)
          = ((L_blk : ℝ) / (q_d : ℝ)) * ((M : ℝ) / (P : ℝ)) := by ring
        _ ≤ 1 * (M : ℝ) := mul_le_mul ((div_le_one hqd_pos).mpr hLqR)
            (div_le_self hM_pos.le hP1) (by positivity) zero_le_one
        _ = (M : ℝ) := one_mul _
    linarith [Real.log_le_log (by positivity) hmax_le]
  have hterm1 : ((P / d : ℕ) : ℝ) / (L_blk : ℝ) *
      (3 * ((M : ℝ) / (P : ℝ)) + 2 * (q_d : ℝ) * (2 + Real.log (max 1 ((L_blk : ℝ) * ((M : ℝ) / (P : ℝ)) / (q_d : ℝ))))) ≤
      24 * (M : ℝ) / R' + 32 * (P : ℝ) * (1 + Real.log (M : ℝ)) := by
    have h1 : 3 * ((M : ℝ) / (P : ℝ)) + 2 * (q_d : ℝ) * (2 + Real.log (max 1 ((L_blk : ℝ) * ((M : ℝ) / (P : ℝ)) / (q_d : ℝ)))) ≤
        3 * ((M : ℝ) / (P : ℝ)) + 4 * (q : ℝ) * (1 + Real.log (M : ℝ)) := by
      have h2 : 2 + Real.log (M : ℝ) ≤ 2 * (1 + Real.log (M : ℝ)) := by linarith
      nlinarith [hlog_bd1, hqd_le_q, hlogM_nn]
    have hnn1 : 0 ≤ 3 * ((M : ℝ) / (P : ℝ)) + 2 * (q_d : ℝ) * (2 + Real.log (max 1 ((L_blk : ℝ) * ((M : ℝ) / (P : ℝ)) / (q_d : ℝ)))) := by
      have : 0 ≤ Real.log (max 1 ((L_blk : ℝ) * ((M : ℝ) / (P : ℝ)) / (q_d : ℝ))) := Real.log_nonneg (le_max_left _ _)
      positivity
    calc
      _ ≤ (8 * (P : ℝ) / (q : ℝ)) * (3 * ((M : ℝ) / (P : ℝ)) + 4 * (q : ℝ) * (1 + Real.log (M : ℝ))) :=
          mul_le_mul hblocks h1 hnn1 (by positivity)
      _ = 24 * (M : ℝ) / (q : ℝ) + 32 * (P : ℝ) * (1 + Real.log (M : ℝ)) := by
          have h1a : (8 * (P : ℝ) / (q : ℝ)) * (3 * ((M : ℝ) / (P : ℝ))) = 24 * (M : ℝ) / (q : ℝ) := by
            rw [show (8 * (P : ℝ) / (q : ℝ)) * (3 * ((M : ℝ) / (P : ℝ))) =
              24 * (M : ℝ) / (q : ℝ) * ((P : ℝ) / (P : ℝ)) by ring, div_self hP_pos.ne', mul_one]
          have h1b : (8 * (P : ℝ) / (q : ℝ)) * (4 * (q : ℝ) * (1 + Real.log (M : ℝ))) =
              32 * (P : ℝ) * (1 + Real.log (M : ℝ)) := by
            rw [show (8 * (P : ℝ) / (q : ℝ)) * (4 * (q : ℝ) * (1 + Real.log (M : ℝ))) =
              32 * (P : ℝ) * (1 + Real.log (M : ℝ)) * ((q : ℝ) / (q : ℝ)) by ring, div_self hq_pos.ne', mul_one]
          rw [mul_add, h1a, h1b]
      _ ≤ 24 * (M : ℝ) / R' + 32 * (P : ℝ) * (1 + Real.log (M : ℝ)) := by
          exact add_le_add (div_le_div_of_nonneg_left (by positivity) (by linarith) hq_lo) le_rfl
  have hterm2 : 3 * ((M : ℝ) / (P : ℝ)) +
      2 * (q_d : ℝ) * (2 + Real.log (max 1 ((min ((P / d : ℕ) : ℝ) (L_blk : ℝ)) * ((M : ℝ) / (P : ℝ)) / (q_d : ℝ)))) ≤
      3 * (M : ℝ) / (P : ℝ) + 4 * (M : ℝ) * (1 + Real.log R') / R' := by
    have hqd_le_MR : (q_d : ℝ) ≤ (M : ℝ) / R' := hqd_le_q.trans hq_hi
    have hMR_le_M : (M : ℝ) / R' ≤ (M : ℝ) := div_le_self hM_pos.le (by linarith)
    have harg_le : max 1 ((min ((P / d : ℕ) : ℝ) (L_blk : ℝ)) * ((M : ℝ) / (P : ℝ)) / (q_d : ℝ)) ≤ (M : ℝ) / (q_d : ℝ) := by
      refine max_le ((one_le_div hqd_pos).mpr (hqd_le_MR.trans hMR_le_M)) ?_
      apply div_le_div_of_nonneg_right _ hqd_pos.le
      have hmin_le : min ((P / d : ℕ) : ℝ) (L_blk : ℝ) ≤ (P : ℝ) :=
        (min_le_left _ _).trans
          ((Nat.cast_div_le (m := P) (n := d) (α := ℝ)).trans (div_le_self hP_pos.le (by exact_mod_cast hd_pos)))
      calc
        min ((P / d : ℕ) : ℝ) (L_blk : ℝ) * ((M : ℝ) / (P : ℝ)) ≤ (P : ℝ) * ((M : ℝ) / (P : ℝ)) :=
          mul_le_mul_of_nonneg_right hmin_le hMcap_pos.le
        _ = (M : ℝ) := mul_div_cancel₀ (M : ℝ) hP_pos.ne'
    have hmono := mul_one_add_log_div_mono hqd_pos hqd_le_MR hMR_le_M
    have hdiv_MR : (M : ℝ) / ((M : ℝ) / R') = R' := by
      rw [div_div_eq_mul_div, mul_div_cancel_left₀ R' hM_pos.ne']
    rw [hdiv_MR] at hmono
    have hlog_le := Real.log_le_log (by positivity) harg_le
    have hqd_2 : (q_d : ℝ) * (2 + Real.log ((M : ℝ) / (q_d : ℝ))) ≤ 2 * ((q_d : ℝ) * (1 + Real.log ((M : ℝ) / (q_d : ℝ)))) := by
      have hlog_nn : 0 ≤ Real.log ((M : ℝ) / (q_d : ℝ)) :=
        Real.log_nonneg ((one_le_div hqd_pos).mpr (hqd_le_MR.trans hMR_le_M))
      nlinarith
    have hcomb : 2 * (q_d : ℝ) * (2 + Real.log (max 1 ((min ((P / d : ℕ) : ℝ) (L_blk : ℝ)) * ((M : ℝ) / (P : ℝ)) / (q_d : ℝ)))) ≤
        4 * ((M : ℝ) / R' * (1 + Real.log R')) := by
      calc
        2 * (q_d : ℝ) * (2 + Real.log (max 1 ((min ((P / d : ℕ) : ℝ) (L_blk : ℝ)) * ((M : ℝ) / (P : ℝ)) / (q_d : ℝ))))
          ≤ 2 * (q_d : ℝ) * (2 + Real.log ((M : ℝ) / (q_d : ℝ))) :=
            mul_le_mul_of_nonneg_left (add_le_add le_rfl hlog_le) (by positivity)
        _ = 2 * ((q_d : ℝ) * (2 + Real.log ((M : ℝ) / (q_d : ℝ)))) := by ring
        _ ≤ 4 * ((q_d : ℝ) * (1 + Real.log ((M : ℝ) / (q_d : ℝ)))) := by linarith [hqd_2]
        _ ≤ 4 * ((M : ℝ) / R' * (1 + Real.log R')) := mul_le_mul_of_nonneg_left hmono (by norm_num)
    have hrhs_eq : 4 * ((M : ℝ) / R' * (1 + Real.log R')) = 4 * (M : ℝ) * (1 + Real.log R') / R' := by ring
    have h3eq : 3 * ((M : ℝ) / (P : ℝ)) = 3 * (M : ℝ) / (P : ℝ) := by ring
    linarith [hcomb, hrhs_eq, h3eq]
  have h1 : 24 * (M : ℝ) / R' ≤ 24 * (M : ℝ) * (1 + Real.log R') / R' := by
    have : (1 : ℝ) ≤ 1 + Real.log R' := by linarith
    calc
      24 * (M : ℝ) / R' = 24 * (M : ℝ) * 1 / R' := by ring
      _ ≤ 24 * (M : ℝ) * (1 + Real.log R') / R' := by gcongr
  have h2 : 3 * (M : ℝ) / (P : ℝ) ≤ 6 * (M : ℝ) / (P : ℝ) := by
    have hnn : 0 ≤ (M : ℝ) / (P : ℝ) := by positivity
    have hA : 3 * (M : ℝ) / (P : ℝ) = 3 * ((M : ℝ) / (P : ℝ)) := by ring
    have hB : 6 * (M : ℝ) / (P : ℝ) = 6 * ((M : ℝ) / (P : ℝ)) := by ring
    linarith
  have h3 : 32 * (P : ℝ) * (1 + Real.log (M : ℝ)) ≤ 40 * (P : ℝ) * (1 + Real.log (M : ℝ)) := by
    have : 0 ≤ (P : ℝ) * (1 + Real.log (M : ℝ)) := by positivity
    linarith
  have hR_nn : 0 ≤ (M : ℝ) * (1 + Real.log R') / R' := by positivity
  have h28 : 24 * (M : ℝ) * (1 + Real.log R') / R' + 4 * (M : ℝ) * (1 + Real.log R') / R' ≤
      70 * (M : ℝ) * (1 + Real.log R') / R' := by
    have hA : 24 * (M : ℝ) * (1 + Real.log R') / R' + 4 * (M : ℝ) * (1 + Real.log R') / R' =
        28 * ((M : ℝ) * (1 + Real.log R') / R') := by ring
    have hB : 70 * (M : ℝ) * (1 + Real.log R') / R' = 70 * ((M : ℝ) * (1 + Real.log R') / R') := by ring
    linarith
  linarith [hterm1, hterm2, h1, h2, h3, h28]

/-- Helper for `sum_weighted_geomCap_le`: single-divisor Vaughan bound for `1 ≤ d ≤ ⌊R'/4⌋₊`. -/
private lemma sum_geomCap_div_small_le {M P q d : ℕ} {a : ℤ} {α R' : ℝ}
    (hM : 16 ≤ M) (hP : 16 ≤ P) (hR' : 16 ≤ R')
    (hq_lo : R' ≤ (q : ℝ)) (hq_hi : (q : ℝ) ≤ (M : ℝ) / R')
    (hcop : Nat.Coprime a.natAbs q) (happrox : |α - (a : ℝ) / (q : ℝ)| ≤ 1 / ((q : ℝ) ^ 2))
    (hd_pos : 0 < d) (hdD : d ≤ ⌊R' / 4⌋₊) :
    (∑ k ∈ Finset.Icc 1 (P / d), geomCap ((M : ℝ) / (P : ℝ)) ((α * (d : ℝ)) * (k : ℝ))) ≤
      70 * (M : ℝ) * (1 + Real.log R') / R' +
      6 * (M : ℝ) / (P : ℝ) +
      40 * (P : ℝ) * (1 + Real.log (M : ℝ)) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (by omega : 0 < P)
  have hq_pos : (0 : ℝ) < (q : ℝ) := lt_of_lt_of_le (by linarith) hq_lo
  have hMcap_pos : 0 < (M : ℝ) / (P : ℝ) := div_pos hM_pos hP_pos
  have hD_le : (⌊R' / 4⌋₊ : ℝ) ≤ R' / 4 := Nat.floor_le (by linarith)
  let g := Nat.gcd d q
  let d' := d / g
  let q_d := q / g
  let a_d : ℤ := (d' : ℤ) * a
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left q hd_pos
  have hgd : g * d' = d := Nat.mul_div_cancel' (Nat.gcd_dvd_left d q)
  have hgq : g * q_d = q := Nat.mul_div_cancel' (Nat.gcd_dvd_right d q)
  have hg_le_d : g ≤ d := Nat.le_of_dvd hd_pos (Nat.gcd_dvd_left d q)
  have h4d_le_q : 4 * d ≤ q := by
    have : (4 * d : ℝ) ≤ R' := by
      have : (d : ℝ) ≤ (⌊R' / 4⌋₊ : ℝ) := by exact_mod_cast hdD
      linarith
    exact_mod_cast (this.trans hq_lo)
  have hqd4 : 4 ≤ q_d := by
    have : 4 * g ≤ q := by nlinarith
    exact (Nat.le_div_iff_mul_le hg_pos).mpr (by linarith)
  have hcop_d : Nat.Coprime a_d.natAbs q_d := by
    have hcd : Nat.Coprime d' q_d := Nat.coprime_div_gcd_div_gcd hg_pos
    have hca : Nat.Coprime a.natAbs q_d := hcop.coprime_dvd_right (⟨g, by rw [mul_comm, hgq]⟩)
    dsimp only [a_d]
    rw [Int.natAbs_mul, Int.natAbs_natCast]
    exact hcd.mul_left hca
  have happrox_d : |α * (d : ℝ) - (a_d : ℝ) / (q_d : ℝ)| ≤ (d : ℝ) / ((q : ℝ) ^ 2) := by
    have hfrac : (a_d : ℝ) / (q_d : ℝ) = ((a : ℝ) / (q : ℝ)) * (d : ℝ) := by
      dsimp only [a_d]; push_cast
      have hgR : (g : ℝ) ≠ 0 := by exact_mod_cast hg_pos.ne'
      have hqdR : (q_d : ℝ) ≠ 0 := by exact_mod_cast (by omega : q_d ≠ 0)
      have h1 : (g : ℝ) * (d' : ℝ) = (d : ℝ) := by exact_mod_cast hgd
      have h2 : (g : ℝ) * (q_d : ℝ) = (q : ℝ) := by exact_mod_cast hgq
      rw [← h1, ← h2]; field_simp [hgR, hqdR]
    rw [hfrac, ← sub_mul, abs_mul, abs_of_pos (by exact_mod_cast hd_pos : (0 : ℝ) < (d : ℝ))]
    calc
      |α - (a : ℝ) / (q : ℝ)| * (d : ℝ) ≤ (1 / ((q : ℝ) ^ 2)) * (d : ℝ) :=
        mul_le_mul_of_nonneg_right happrox (Nat.cast_nonneg d)
      _ = (d : ℝ) / ((q : ℝ) ^ 2) := by ring
  let L_blk : ℕ := min (q_d / 2) (q / (4 * d))
  have hL1 : 1 ≤ L_blk := le_min (by omega) (Nat.div_pos h4d_le_q (by omega))
  have hLq : L_blk ≤ q_d / 2 := min_le_left _ _
  have hLδ : (L_blk : ℝ) * ((d : ℝ) / ((q : ℝ) ^ 2)) ≤ 1 / (4 * (q_d : ℝ)) := by
    have hL_le : (L_blk : ℝ) ≤ (q : ℝ) / (4 * (d : ℝ)) := by
      have h1 : L_blk ≤ q / (4 * d) := min_le_right _ _
      exact (by exact_mod_cast h1 : (L_blk : ℝ) ≤ ((q / (4 * d) : ℕ) : ℝ)).trans (by
        simpa [Nat.cast_mul] using (Nat.cast_div_le (m := q) (n := 4 * d) (α := ℝ)))
    have hqd_le_q : (q_d : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.div_le_self q g
    calc
      (L_blk : ℝ) * ((d : ℝ) / ((q : ℝ) ^ 2))
        ≤ ((q : ℝ) / (4 * (d : ℝ))) * ((d : ℝ) / ((q : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_right hL_le (by positivity)
      _ = 1 / (4 * (q : ℝ)) := by field_simp [hq_pos.ne', (show (d : ℝ) ≠ 0 by exact_mod_cast hd_pos.ne')]
      _ ≤ 1 / (4 * (q_d : ℝ)) := div_le_div_of_nonneg_left zero_le_one (by exact_mod_cast (by omega : 0 < 4 * q_d)) (by linarith)
  have hV := sum_geomCap_le (P / d) hL1 hMcap_pos hqd4 hcop_d hLq happrox_d hLδ
  have hL_ge : (q : ℝ) / (8 * (d : ℝ)) ≤ (L_blk : ℝ) := by
    have h1 : (q : ℝ) / (8 * (d : ℝ)) ≤ ((q_d / 2 : ℕ) : ℝ) := by
      have hnat : q ≤ 8 * d * (q_d / 2) := by
        have : 3 * (q_d / 2) ≥ q_d := by omega
        nlinarith [hgq, hg_le_d]
      have : (q : ℝ) ≤ (8 * (d : ℝ)) * ((q_d / 2 : ℕ) : ℝ) := by exact_mod_cast hnat
      exact (div_le_iff₀ (by exact_mod_cast (by omega : 0 < 8 * d))).mpr (by linarith)
    have h2 : (q : ℝ) / (8 * (d : ℝ)) ≤ ((q / (4 * d) : ℕ) : ℝ) := by
      have hnat : q ≤ 8 * d * (q / (4 * d)) := by
        have hqdiv := Nat.div_add_mod q (4 * d)
        have h1' : 1 ≤ q / (4 * d) := Nat.div_pos h4d_le_q (by omega)
        have hmod : q % (4 * d) < 4 * d := Nat.mod_lt q (by omega)
        nlinarith
      have : (q : ℝ) ≤ (8 * (d : ℝ)) * ((q / (4 * d) : ℕ) : ℝ) := by exact_mod_cast hnat
      exact (div_le_iff₀ (by exact_mod_cast (by omega : 0 < 8 * d))).mpr (by linarith)
    dsimp only [L_blk]
    rw [Nat.cast_min]; exact le_min h1 h2
  exact hV.trans (sum_geomCap_combine_le hM hP hR' hq_lo hq_hi hd_pos (by omega) (Nat.div_le_self q g) hLq hL_ge)

/-- Helper for `sum_weighted_geomCap_le`: `∑_{d=1}^D 1 / φ(d) ≤ 7 * (1 + log D)` for `1 ≤ D`. -/
private lemma sum_inv_totient_Icc_le {D : ℕ} (hD : 1 ≤ D) :
    (∑ d ∈ Finset.Icc 1 D, (1 : ℝ) / (Nat.totient d : ℝ)) ≤ 7 * (1 + Real.log (D : ℝ)) := by
  have h2 : (∑ d ∈ Finset.Icc 1 D, (1 : ℝ) / (Nat.totient d : ℝ)) =
      ∑ e ∈ (Finset.Icc 1 D).filter Squarefree,
        ((1 : ℝ) / ((e : ℝ) * (Nat.totient e : ℝ))) * ∑ k ∈ Finset.Icc 1 (D / e), (1 : ℝ) / (k : ℝ) := by
    have hexp : ∀ d ∈ Finset.Icc 1 D, (1 : ℝ) / (Nat.totient d : ℝ) =
        ∑ e ∈ (Finset.Icc 1 D).filter Squarefree,
          if e ∣ d then (1 : ℝ) / ((d : ℝ) * (Nat.totient e : ℝ)) else 0 := by
      intro d hd
      have hd_pos : 0 < d := (Finset.mem_Icc.mp hd).1
      have hd_le : d ≤ D := (Finset.mem_Icc.mp hd).2
      have hd_ne : (d : ℝ) ≠ 0 := by exact_mod_cast hd_pos.ne'
      have heq : (1 : ℝ) / (Nat.totient d : ℝ) = ((1 : ℝ) / (d : ℝ)) * ((d : ℝ) / (Nat.totient d : ℝ)) := by
        field_simp [hd_ne]
      rw [heq, div_totient_eq_sum_squarefree_divisors hd_pos, Finset.mul_sum, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun e _ => by ring
      ext e; simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨hed, _⟩, hesq⟩
        exact ⟨⟨⟨Nat.pos_of_ne_zero hesq.ne_zero, (Nat.le_of_dvd hd_pos hed).trans hd_le⟩, hesq⟩, hed⟩
      · rintro ⟨⟨_, hesq⟩, hed⟩
        exact ⟨⟨hed, hd_pos.ne'⟩, hesq⟩
    rw [Finset.sum_congr rfl hexp, Finset.sum_comm]
    refine Finset.sum_congr rfl fun e he => ?_
    have he_pos : 0 < e := (Finset.mem_Icc.mp (Finset.mem_filter.mp he).1).1
    rw [← Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_bij (fun d _ => d / e) ?_ ?_ ?_ ?_
    · intro d hd
      obtain ⟨hdI, hed⟩ := Finset.mem_filter.mp hd
      obtain ⟨hd1, hdD⟩ := Finset.mem_Icc.mp hdI
      exact Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hd1 hed) he_pos, Nat.div_le_div_right hdD⟩
    · intro d₁ h1 d₂ h2 heq
      have he1 := (Finset.mem_filter.mp h1).2; have he2 := (Finset.mem_filter.mp h2).2
      calc d₁ = e * (d₁ / e) := (Nat.mul_div_cancel' he1).symm
        _ = e * (d₂ / e) := by rw [heq]
        _ = d₂ := Nat.mul_div_cancel' he2
    · intro k hk
      obtain ⟨hk1, hkD⟩ := Finset.mem_Icc.mp hk
      refine ⟨e * k, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by nlinarith,
        (Nat.mul_le_mul_left e hkD).trans (Nat.mul_div_le D e)⟩, dvd_mul_right e k⟩,
        Nat.mul_div_cancel_left k he_pos⟩
    · intro d hd
      have hed := (Finset.mem_filter.mp hd).2
      have hmul : (e : ℝ) * ((d / e : ℕ) : ℝ) = (d : ℝ) := by exact_mod_cast Nat.mul_div_cancel' hed
      rw [← hmul]; ring
  rw [h2]
  have hlogD_nn : 0 ≤ Real.log (D : ℝ) := Real.log_nonneg (by exact_mod_cast hD)
  have h3 : (∑ e ∈ (Finset.Icc 1 D).filter Squarefree,
        ((1 : ℝ) / ((e : ℝ) * (Nat.totient e : ℝ))) * ∑ k ∈ Finset.Icc 1 (D / e), (1 : ℝ) / (k : ℝ)) ≤
      (1 + Real.log (D : ℝ)) * ∑ e ∈ Finset.Icc 1 D, (1 : ℝ) / ((e : ℝ) * (Nat.totient e : ℝ)) := by
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun e he => ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity)
    have heI := Finset.mem_Icc.mp (Finset.mem_filter.mp he).1
    have hDe1 : 1 ≤ D / e := Nat.div_pos heI.2 heI.1
    have hk_bd : (∑ k ∈ Finset.Icc 1 (D / e), (1 : ℝ) / (k : ℝ)) ≤ 1 + Real.log (D : ℝ) := by
      refine (sum_inv_Icc_le hDe1).trans ?_
      have : Real.log ((D / e : ℕ) : ℝ) ≤ Real.log (D : ℝ) :=
        Real.log_le_log (by exact_mod_cast hDe1) (by exact_mod_cast Nat.div_le_self D e)
      linarith
    calc
      ((1 : ℝ) / ((e : ℝ) * (Nat.totient e : ℝ))) * _
        ≤ ((1 : ℝ) / ((e : ℝ) * (Nat.totient e : ℝ))) * (1 + Real.log (D : ℝ)) :=
          mul_le_mul_of_nonneg_left hk_bd (by positivity)
      _ = _ := by ring
  refine h3.trans ?_
  have hconv : (∑ e ∈ Finset.Icc 1 D, (1 : ℝ) / ((e : ℝ) * (Nat.totient e : ℝ))) ≤ 7 := by
    have hsp1 : Finset.Icc 1 D = insert 1 (Finset.Ioc 1 D) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc]; omega
    rw [hsp1, Finset.sum_insert (by simp)]
    have ht := sum_inv_mul_totient_tail_le (D := 1) (P := D) le_rfl
    simp only [Nat.cast_one, Real.sqrt_one, div_one, Nat.totient_one, mul_one] at ht ⊢
    linarith
  linarith [mul_le_mul_of_nonneg_left hconv (by linarith : 0 ≤ 1 + Real.log (D : ℝ))]

/-- Weighted `(h / φ(h))`-Vaughan bound over `h ∈ Icc 1 P` for `P ∈ [P₁, M / P₁]` and `R' ≤ q ≤ M / R'`. -/
lemma sum_weighted_geomCap_le {M P q : ℕ} {a : ℤ} {α R' : ℝ}
    (hM : 16 ≤ M) (hP : 16 ≤ P) (_hPM : P ≤ M) (hR' : 16 ≤ R')
    (hq_lo : R' ≤ (q : ℝ)) (hq_hi : (q : ℝ) ≤ (M : ℝ) / R')
    (hcop : Nat.Coprime a.natAbs q) (happrox : |α - (a : ℝ) / (q : ℝ)| ≤ 1 / ((q : ℝ) ^ 2)) :
    (∑ h ∈ Finset.Icc 1 P, ((h : ℝ) / (Nat.totient h : ℝ)) * geomCap ((M : ℝ) / (P : ℝ)) (α * (h : ℝ))) ≤
      600 * (M : ℝ) * (1 + Real.log R') ^ 2 / Real.sqrt R' +
      100 * (M : ℝ) * (1 + Real.log R') / (P : ℝ) +
      400 * (P : ℝ) * (1 + Real.log R') * (1 + Real.log (M : ℝ)) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (by omega : 0 < P)
  have hMcap_pos : 0 < (M : ℝ) / (P : ℝ) := div_pos hM_pos hP_pos
  have hrew : (∑ h ∈ Finset.Icc 1 P, ((h : ℝ) / (Nat.totient h : ℝ)) * geomCap ((M : ℝ) / (P : ℝ)) (α * (h : ℝ))) =
      ∑ d ∈ (Finset.Icc 1 P).filter Squarefree,
        ((1 : ℝ) / (Nat.totient d : ℝ)) *
          ∑ k ∈ Finset.Icc 1 (P / d), geomCap ((M : ℝ) / (P : ℝ)) ((α * (d : ℝ)) * (k : ℝ)) := by
    have h1 : ∀ h ∈ Finset.Icc 1 P,
        ((h : ℝ) / (Nat.totient h : ℝ)) * geomCap ((M : ℝ) / (P : ℝ)) (α * (h : ℝ)) =
        ∑ d ∈ (Finset.Icc 1 P).filter Squarefree,
          if d ∣ h then ((1 : ℝ) / (Nat.totient d : ℝ)) * geomCap ((M : ℝ) / (P : ℝ)) (α * (h : ℝ)) else 0 := by
      intro h hh
      have hh_pos : 0 < h := (Finset.mem_Icc.mp hh).1
      have hh_le : h ≤ P := (Finset.mem_Icc.mp hh).2
      rw [div_totient_eq_sum_squarefree_divisors hh_pos, Finset.sum_mul, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext d; simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨hdh, _⟩, hdsq⟩
        exact ⟨⟨⟨Nat.pos_of_ne_zero hdsq.ne_zero, (Nat.le_of_dvd hh_pos hdh).trans hh_le⟩, hdsq⟩, hdh⟩
      · rintro ⟨⟨_, hdsq⟩, hdh⟩
        exact ⟨⟨hdh, hh_pos.ne'⟩, hdsq⟩
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd_pos : 0 < d := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
    rw [← Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_bij (fun h _ => h / d) ?_ ?_ ?_ ?_
    · intro h hh
      obtain ⟨hhI, hdh⟩ := Finset.mem_filter.mp hh
      obtain ⟨hh1, hhP⟩ := Finset.mem_Icc.mp hhI
      exact Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hh1 hdh) hd_pos, Nat.div_le_div_right hhP⟩
    · intro h₁ h1 h₂ h2 heq
      have hd1 := (Finset.mem_filter.mp h1).2; have hd2 := (Finset.mem_filter.mp h2).2
      calc
        h₁ = d * (h₁ / d) := (Nat.mul_div_cancel' hd1).symm
        _ = d * (h₂ / d) := by rw [heq]
        _ = h₂ := Nat.mul_div_cancel' hd2
    · intro k hk
      obtain ⟨hk1, hkP⟩ := Finset.mem_Icc.mp hk
      refine ⟨d * k, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by nlinarith, ?_⟩, dvd_mul_right d k⟩,
        Nat.mul_div_cancel_left k hd_pos⟩
      calc d * k ≤ d * (P / d) := Nat.mul_le_mul_left d hkP
        _ ≤ P := Nat.mul_div_le P d
    · intro h hh
      have hdh := (Finset.mem_filter.mp hh).2
      have hmul : (d : ℝ) * ((h / d : ℕ) : ℝ) = (h : ℝ) := by exact_mod_cast Nat.mul_div_cancel' hdh
      congr 2; rw [← hmul]; ring
  rw [hrew]
  let D : ℕ := ⌊R' / 4⌋₊
  have hD4 : 4 ≤ D := Nat.le_floor (by linarith)
  have hD_le : (D : ℝ) ≤ R' / 4 := Nat.floor_le (by linarith)
  have hD_ge : R' / 8 ≤ (D : ℝ) := by
    have hlt := Nat.lt_floor_add_one (R' / 4)
    change R' / 4 < (D : ℝ) + 1 at hlt
    have hD1 : (4 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD4
    linarith
  let S_small := ((Finset.Icc 1 P).filter Squarefree).filter (fun d => d ≤ D)
  let S_large := ((Finset.Icc 1 P).filter Squarefree).filter (fun d => ¬ d ≤ D)
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun d => d ≤ D)]
  have hlarge : (∑ d ∈ S_large, ((1 : ℝ) / (Nat.totient d : ℝ)) *
      ∑ k ∈ Finset.Icc 1 (P / d), geomCap ((M : ℝ) / (P : ℝ)) ((α * (d : ℝ)) * (k : ℝ))) ≤
      18 * (M : ℝ) / Real.sqrt R' := by
    have h1 : (∑ d ∈ S_large, ((1 : ℝ) / (Nat.totient d : ℝ)) *
        ∑ k ∈ Finset.Icc 1 (P / d), geomCap ((M : ℝ) / (P : ℝ)) ((α * (d : ℝ)) * (k : ℝ))) ≤
        (M : ℝ) * ∑ d ∈ Finset.Ioc D P, (1 : ℝ) / ((d : ℝ) * (Nat.totient d : ℝ)) := by
      rw [Finset.mul_sum]
      have hsub : S_large ⊆ Finset.Ioc D P := by
        intro d hd
        obtain ⟨hd1, hnot⟩ := Finset.mem_filter.mp hd
        have hdI := Finset.mem_Icc.mp (Finset.mem_filter.mp hd1).1
        exact Finset.mem_Ioc.mpr ⟨by omega, hdI.2⟩
      refine (Finset.sum_le_sum fun d hd => ?_).trans
        (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity)
      have hsum_k : (∑ k ∈ Finset.Icc 1 (P / d), geomCap ((M : ℝ) / (P : ℝ)) ((α * (d : ℝ)) * (k : ℝ))) ≤
          (M : ℝ) / (d : ℝ) := by
        calc
          _ ≤ ∑ _k ∈ Finset.Icc 1 (P / d), ((M : ℝ) / (P : ℝ)) := Finset.sum_le_sum fun _ _ => geomCap_le_left _
          _ = ((P / d : ℕ) : ℝ) * ((M : ℝ) / (P : ℝ)) := by rw [Finset.sum_const, Nat.card_Icc]; simp
          _ ≤ ((P : ℝ) / (d : ℝ)) * ((M : ℝ) / (P : ℝ)) :=
              mul_le_mul_of_nonneg_right (Nat.cast_div_le) hMcap_pos.le
          _ = (M : ℝ) / (d : ℝ) := by field_simp [hP_pos.ne']
      calc
        ((1 : ℝ) / (Nat.totient d : ℝ)) * _
          ≤ ((1 : ℝ) / (Nat.totient d : ℝ)) * ((M : ℝ) / (d : ℝ)) :=
            mul_le_mul_of_nonneg_left hsum_k (by positivity)
        _ = (M : ℝ) * (1 / ((d : ℝ) * (Nat.totient d : ℝ))) := by ring
    refine h1.trans ((mul_le_mul_of_nonneg_left (sum_inv_mul_totient_tail_le (by omega)) hM_pos.le).trans ?_)
    have hrt : Real.sqrt R' / 3 ≤ Real.sqrt (D : ℝ) := by
      have h1 : R' / 9 ≤ (D : ℝ) := by linarith
      calc
        Real.sqrt R' / 3 = Real.sqrt (R' / 9) := by rw [Real.sqrt_div (by linarith), show Real.sqrt 9 = 3 by
          rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]; norm_num]
        _ ≤ Real.sqrt (D : ℝ) := Real.sqrt_le_sqrt h1
    calc
      (M : ℝ) * (6 / Real.sqrt (D : ℝ))
        ≤ (M : ℝ) * (6 / (Real.sqrt R' / 3)) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by norm_num) (by positivity) hrt) hM_pos.le
      _ = 18 * (M : ℝ) / Real.sqrt R' := by ring
  have hlogR'_nn : 0 ≤ Real.log R' := Real.log_nonneg (by linarith)
  have hlogM_nn : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ M))
  have hsum_inv_phi : (∑ d ∈ S_small, (1 : ℝ) / (Nat.totient d : ℝ)) ≤ 7 * (1 + Real.log R') := by
    have hsubD : S_small ⊆ Finset.Icc 1 D := fun d hd =>
      Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hd).1).1).1,
        (Finset.mem_filter.mp hd).2⟩
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsubD fun _ _ _ => by positivity).trans ?_
    refine (sum_inv_totient_Icc_le (by omega : 1 ≤ D)).trans ?_
    have hlogD : Real.log (D : ℝ) ≤ Real.log R' := Real.log_le_log (by exact_mod_cast (by omega : 0 < D)) (by linarith)
    linarith
  have hsmall_total : (∑ d ∈ S_small, ((1 : ℝ) / (Nat.totient d : ℝ)) *
      ∑ k ∈ Finset.Icc 1 (P / d), geomCap ((M : ℝ) / (P : ℝ)) ((α * (d : ℝ)) * (k : ℝ))) ≤
      490 * (M : ℝ) * (1 + Real.log R') ^ 2 / R' +
      42 * (M : ℝ) * (1 + Real.log R') / (P : ℝ) +
      280 * (P : ℝ) * (1 + Real.log R') * (1 + Real.log (M : ℝ)) := by
    have h1 : (∑ d ∈ S_small, ((1 : ℝ) / (Nat.totient d : ℝ)) *
        ∑ k ∈ Finset.Icc 1 (P / d), geomCap ((M : ℝ) / (P : ℝ)) ((α * (d : ℝ)) * (k : ℝ))) ≤
        (∑ d ∈ S_small, (1 : ℝ) / (Nat.totient d : ℝ)) *
          (70 * (M : ℝ) * (1 + Real.log R') / R' +
           6 * (M : ℝ) / (P : ℝ) +
           40 * (P : ℝ) * (1 + Real.log (M : ℝ))) := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun d hd => mul_le_mul_of_nonneg_left
        (sum_geomCap_div_small_le hM hP hR' hq_lo hq_hi hcop happrox
          (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hd).1).1).1
          (Finset.mem_filter.mp hd).2) (by positivity)
    refine h1.trans ?_
    have h2 := mul_le_mul_of_nonneg_right hsum_inv_phi (by positivity :
      0 ≤ 70 * (M : ℝ) * (1 + Real.log R') / R' + 6 * (M : ℝ) / (P : ℝ) + 40 * (P : ℝ) * (1 + Real.log (M : ℝ)))
    exact h2.trans_eq (by ring)
  have hR_ge_sqrt : Real.sqrt R' ≤ R' := by
    have h1 : (1 : ℝ) ≤ Real.sqrt R' := Real.one_le_sqrt.mpr (by linarith)
    nlinarith [Real.sq_sqrt (by linarith : (0 : ℝ) ≤ R')]
  have hterm_R : 490 * (M : ℝ) * (1 + Real.log R') ^ 2 / R' + 18 * (M : ℝ) / Real.sqrt R' ≤
      600 * (M : ℝ) * (1 + Real.log R') ^ 2 / Real.sqrt R' := by
    have hA : 490 * (M : ℝ) * (1 + Real.log R') ^ 2 / R' ≤
        490 * (M : ℝ) * (1 + Real.log R') ^ 2 / Real.sqrt R' :=
      div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr (by linarith)) hR_ge_sqrt
    have hB : 18 * (M : ℝ) / Real.sqrt R' ≤ 18 * (M : ℝ) * (1 + Real.log R') ^ 2 / Real.sqrt R' := by
      have hsq1 : (1 : ℝ) ≤ (1 + Real.log R') ^ 2 := one_le_pow₀ (by linarith)
      calc
        18 * (M : ℝ) / Real.sqrt R' = 18 * (M : ℝ) * 1 / Real.sqrt R' := by ring
        _ ≤ 18 * (M : ℝ) * (1 + Real.log R') ^ 2 / Real.sqrt R' := by gcongr
    have hnn : 0 ≤ (M : ℝ) * (1 + Real.log R') ^ 2 / Real.sqrt R' := by positivity
    have hsum : 490 * (M : ℝ) * (1 + Real.log R') ^ 2 / Real.sqrt R' +
        18 * (M : ℝ) * (1 + Real.log R') ^ 2 / Real.sqrt R' =
        508 * ((M : ℝ) * (1 + Real.log R') ^ 2 / Real.sqrt R') := by ring
    have h600 : 600 * (M : ℝ) * (1 + Real.log R') ^ 2 / Real.sqrt R' =
        600 * ((M : ℝ) * (1 + Real.log R') ^ 2 / Real.sqrt R') := by ring
    linarith [hA, hB, hsum, h600, hnn]
  have hP_nn : 0 ≤ (M : ℝ) * (1 + Real.log R') / (P : ℝ) := by positivity
  have hPM_nn : 0 ≤ (P : ℝ) * (1 + Real.log R') * (1 + Real.log (M : ℝ)) := by positivity
  have hP_le : 42 * (M : ℝ) * (1 + Real.log R') / (P : ℝ) ≤ 100 * (M : ℝ) * (1 + Real.log R') / (P : ℝ) := by
    have h1 : 42 * (M : ℝ) * (1 + Real.log R') / (P : ℝ) = 42 * ((M : ℝ) * (1 + Real.log R') / (P : ℝ)) := by ring
    have h2 : 100 * (M : ℝ) * (1 + Real.log R') / (P : ℝ) = 100 * ((M : ℝ) * (1 + Real.log R') / (P : ℝ)) := by ring
    linarith
  have hPM_le : 280 * (P : ℝ) * (1 + Real.log R') * (1 + Real.log (M : ℝ)) ≤
      400 * (P : ℝ) * (1 + Real.log R') * (1 + Real.log (M : ℝ)) := by
    have h1 : 280 * (P : ℝ) * (1 + Real.log R') * (1 + Real.log (M : ℝ)) =
        280 * ((P : ℝ) * (1 + Real.log R') * (1 + Real.log (M : ℝ))) := by ring
    have h2 : 400 * (P : ℝ) * (1 + Real.log R') * (1 + Real.log (M : ℝ)) =
        400 * ((P : ℝ) * (1 + Real.log R') * (1 + Real.log (M : ℝ))) := by ring
    linarith
  change (∑ d ∈ S_small, _) + (∑ d ∈ S_large, _) ≤ _
  linarith [hsmall_total, hlarge, hterm_R, hP_le, hPM_le]

end
end Conjectures.Goldbach.Ogp07.Mrt
