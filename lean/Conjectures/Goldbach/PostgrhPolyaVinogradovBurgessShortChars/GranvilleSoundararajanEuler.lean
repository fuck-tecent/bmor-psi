import Mathlib
import Conjectures.Goldbach.PostgrhPolyaVinogradovBurgessShortChars.BurgessAux
import Conjectures.Goldbach.PostgrhPolyaVinogradovBurgessShortChars.MellinInversion

/-!
# Granville–Soundararajan Major-Arc Bound for Cubic Characters

Proves the major-arc bound `major_arc_sin_sum_bound`: for any prime `q`, cubic Dirichlet
character `χ` (`χ ^ 3 = 1`), integer `a`, modulus `r ≥ 1` with `gcd(|a|, r) = 1`, and
`x ≥ exp 2`,
```
‖∑ h ∈ Icc 1 ⌊x⌋₊, star (χ h) * sin (2π h a / r) / h‖
  ≤ exp 27 * (log x) ^ (8 / 9) * (log (log x) + 2) * r ^ (11 / 18) * (log r + 1).
```

Key ingredients:
1. Elementary zeta bound `zeta_real_le` and Abel summation `abel_summation_dirichlet_L_le`
   for nonprincipal Dirichlet characters.
2. Single-prime cubic inequality `1 - Re(z^3) ≤ 9 (1 - Re z)` lifted through finite Euler
   products (`EulerProduct.eulerProduct_completely_multiplicative`) to `euler_product_cube_L_bound`.
3. Mellin inversion bound `mellin_cubic_twist_sum_bound` for `∑_{m ≤ x} (star (χ m) * ψ m) / m`
   when `ψ` is odd (`ψ (-1) = -1`, forcing `ψ ^ 3 ≠ 1`).
4. Parseval Gauss-sum bound `parseval_gauss_sum_le_sqrt` and odd-character Fourier expansion
   of `sin (2π m a / r')`.
-/

namespace Conjectures.Goldbach.PostgrhPolyaVinogradovBurgessShortChars

noncomputable section

open Complex Real MeasureTheory Set Filter Topology BigOperators
open scoped Classical

section ElementarySeriesBounds

lemma sum_inv_sq_le_two (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, ((n : ℝ) ^ 2)⁻¹ ≤ 2 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · have haux : ∀ k : ℕ, 1 ≤ k →
        ∑ n ∈ Finset.Icc 1 k, ((n : ℝ) ^ 2)⁻¹ ≤ 2 - 1 / (k : ℝ) := by
      intro k hk
      induction k with
      | zero => omega
      | succ m ih =>
        rcases Nat.eq_zero_or_pos m with rfl | hm
        · norm_num
        · rw [Finset.sum_Icc_succ_top (by omega)]
          have hm_ih := ih hm
          have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
          have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by linarith
          have hstep : (((m + 1 : ℕ) : ℝ) ^ 2)⁻¹ ≤ 1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ) := by
            push_cast
            have hdiff : 1 / (m : ℝ) - 1 / ((m : ℝ) + 1) = 1 / ((m : ℝ) * ((m : ℝ) + 1)) := by
              field_simp; ring
            rw [hdiff, one_div]
            exact inv_anti₀ (by positivity) (by nlinarith)
          linarith
    have h1 := haux N hN
    have hpos : (0 : ℝ) < 1 / (N : ℝ) := by positivity
    linarith

lemma sum_inv_Icc_le_log_add_one (N : ℕ) (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ) ≤ Real.log (N : ℝ) + 1 := by
  induction N with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · norm_num
    · rw [Finset.sum_Icc_succ_top (by omega)]
      have hm_ih := ih hm
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
      have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hlog : (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) := by
        have h1 := Real.log_le_sub_one_of_pos (x := (m : ℝ) / ((m + 1 : ℕ) : ℝ)) (by positivity)
        rw [Real.log_div hm_pos.ne' hm1_pos.ne'] at h1
        have hsub : (m : ℝ) / ((m + 1 : ℕ) : ℝ) - 1 = -(1 : ℝ) / ((m + 1 : ℕ) : ℝ) := by
          push_cast; field_simp; ring
        rw [neg_div] at hsub
        linarith
      linarith

lemma zeta_real_le {c : ℝ} (hc : 0 < c) :
    ∑' n : ℕ, ((n : ℝ) ^ (1 + c))⁻¹ ≤ 1 + 1 / c := by
  have hsum : Summable (fun n : ℕ => ((n : ℝ) ^ (1 + c))⁻¹) :=
    Real.summable_nat_rpow_inv.mpr (by linarith)
  have hfin : ∀ N : ℕ, 1 ≤ N →
      ∑ n ∈ Finset.Icc 1 N, ((n : ℝ) ^ (1 + c))⁻¹ ≤ 1 + (1 / c) * (1 - (N : ℝ) ^ (-c)) := by
    intro N hN
    induction N with
    | zero => omega
    | succ m ih =>
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · norm_num
      · rw [Finset.sum_Icc_succ_top (by omega)]
        have hm_ih := ih hm
        have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
        have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        have hstep : (((m + 1 : ℕ) : ℝ) ^ (1 + c))⁻¹ ≤
            (1 / c) * ((m : ℝ) ^ (-c) - ((m + 1 : ℕ) : ℝ) ^ (-c)) := by
          let u : ℝ := (m : ℝ) / ((m + 1 : ℕ) : ℝ)
          have hu_pos : 0 < u := by positivity
          have hlog_u : Real.log u ≤ -(1 : ℝ) / ((m + 1 : ℕ) : ℝ) := by
            have h1 := Real.log_le_sub_one_of_pos hu_pos
            have h2 : u - 1 = -(1 : ℝ) / ((m + 1 : ℕ) : ℝ) := by
              dsimp [u]; push_cast; field_simp; ring
            linarith
          have hexp_ge : 1 + c / ((m + 1 : ℕ) : ℝ) ≤ Real.exp (-c * Real.log u) := by
            have h1 := Real.add_one_le_exp (-c * Real.log u)
            have hlog_neg : (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ -Real.log u := by
              rw [neg_div] at hlog_u; linarith
            have h2 : c / ((m + 1 : ℕ) : ℝ) ≤ -c * Real.log u := by
              have hm_le := mul_le_mul_of_nonneg_left hlog_neg hc.le
              have he1 : c * ((1 : ℝ) / ((m + 1 : ℕ) : ℝ)) = c / ((m + 1 : ℕ) : ℝ) := by ring
              have he2 : c * (-Real.log u) = -c * Real.log u := by ring
              linarith
            linarith
          have hurpow : Real.exp (-c * Real.log u) =
              (m : ℝ) ^ (-c) / ((m + 1 : ℕ) : ℝ) ^ (-c) := by
            rw [mul_comm, ← Real.rpow_def_of_pos hu_pos, Real.div_rpow hm_pos.le hm1_pos.le]
          rw [hurpow] at hexp_ge
          have hpow_pos : 0 < ((m + 1 : ℕ) : ℝ) ^ (-c) := Real.rpow_pos_of_pos hm1_pos (-c)
          have hmul : (1 + c / ((m + 1 : ℕ) : ℝ)) * ((m + 1 : ℕ) : ℝ) ^ (-c) ≤ (m : ℝ) ^ (-c) :=
            (le_div_iff₀ hpow_pos).mp hexp_ge
          have hcomb : (((m + 1 : ℕ) : ℝ) ^ (1 + c))⁻¹ =
              ((m + 1 : ℕ) : ℝ) ^ (-c) / ((m + 1 : ℕ) : ℝ) := by
            rw [← Real.rpow_neg hm1_pos.le, show -(1 + c) = (-c) - 1 by ring,
              Real.rpow_sub hm1_pos, Real.rpow_one]
          rw [hcomb]
          have hmul' : c * (((m + 1 : ℕ) : ℝ) ^ (-c) / ((m + 1 : ℕ) : ℝ)) ≤
              (m : ℝ) ^ (-c) - ((m + 1 : ℕ) : ℝ) ^ (-c) := by
            have : (1 + c / ((m + 1 : ℕ) : ℝ)) * ((m + 1 : ℕ) : ℝ) ^ (-c) =
                ((m + 1 : ℕ) : ℝ) ^ (-c) +
                  c * (((m + 1 : ℕ) : ℝ) ^ (-c) / ((m + 1 : ℕ) : ℝ)) := by ring
            linarith
          rw [one_div, inv_mul_eq_div, le_div_iff₀' hc]
          linarith
        linarith
  have hrange : ∀ N : ℕ, ∑ n ∈ Finset.range N, ((n : ℝ) ^ (1 + c))⁻¹ ≤ 1 + 1 / c := by
    intro N
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp; positivity
    · have hU : Finset.range N = insert 0 (Finset.Icc 1 (N - 1)) := by
        ext n; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hU, Finset.sum_insert (by simp)]
      have h0 : ((0 : ℕ) : ℝ) ^ (1 + c) = 0 := by
        rw [Nat.cast_zero, Real.zero_rpow (by linarith)]
      rw [h0, inv_zero, zero_add]
      rcases Nat.eq_zero_or_pos (N - 1) with h0' | hpos'
      · rw [h0']; simp; positivity
      · have h1 := hfin (N - 1) hpos'
        have hnn : 0 ≤ ((N - 1 : ℕ) : ℝ) ^ (-c) := Real.rpow_nonneg (Nat.cast_nonneg _) (-c)
        have hdiv_pos : 0 ≤ 1 / c := by positivity
        nlinarith
  exact le_of_tendsto hsum.hasSum.tendsto_sum_nat (Eventually.of_forall hrange)

lemma norm_exp_sub_one_le_of_re_nonpos {w : ℂ} (hw : w.re ≤ 0) :
    ‖Complex.exp w - 1‖ ≤ ‖w‖ := by
  have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ => Complex.exp ((x : ℂ) * w))
        (w * Complex.exp ((u : ℂ) * w)) u := by
    intro u _
    have h1 : HasDerivAt (fun x : ℝ => (x : ℂ) * w) w u := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).mul_const w
    have h2 := h1.cexp
    exact h2.congr_deriv (by ring)
  have hint : IntervalIntegrable (fun u : ℝ => w * Complex.exp ((u : ℂ) * w)) volume 0 1 := by
    have hcont : Continuous (fun u : ℝ => w * Complex.exp ((u : ℂ) * w)) :=
      continuous_const.mul (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const))
    exact hcont.intervalIntegrable 0 1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  simp only [Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul, Complex.exp_zero] at hftc
  rw [← hftc]
  have hbound : ∀ u ∈ Set.Ioc (0 : ℝ) 1, ‖w * Complex.exp ((u : ℂ) * w)‖ ≤ ‖w‖ := by
    intro u hu
    rw [norm_mul, Complex.norm_exp]
    have hre : ((u : ℂ) * w).re = u * w.re := by simp
    rw [hre]
    have hexp : Real.exp (u * w.re) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hu.1.le hw)
    calc
      ‖w‖ * Real.exp (u * w.re) ≤ ‖w‖ * 1 := mul_le_mul_of_nonneg_left hexp (norm_nonneg w)
      _ = ‖w‖ := mul_one _
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (C := ‖w‖) fun u hu => hbound u (by rwa [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hu)
  simpa using hle

lemma norm_dirichlet_L_le_zeta {a : ℕ → ℂ} (ha0 : a 0 = 0) (ha_le : ∀ n, ‖a n‖ ≤ 1)
    {c : ℝ} (hc : 0 < c) (t : ℝ) :
    ‖∑' n : ℕ, a n * ((n : ℂ) ^ (-((1 + c : ℂ) + (t : ℂ) * I)))‖ ≤ 1 + 1 / c := by
  have hsum_nat : Summable (fun n : ℕ => ((n : ℝ) ^ (1 + c))⁻¹) :=
    Real.summable_nat_rpow_inv.mpr (by linarith)
  have hterm : ∀ n : ℕ,
      ‖a n * ((n : ℂ) ^ (-((1 + c : ℂ) + (t : ℂ) * I)))‖ ≤ ((n : ℝ) ^ (1 + c))⁻¹ := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [ha0]; positivity
    · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
      rw [norm_mul, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos]
      have hre : (-((1 + c : ℂ) + (t : ℂ) * I)).re = -(1 + c) := by simp
      rw [hre, Real.rpow_neg hn_pos.le]
      calc
        ‖a n‖ * ((n : ℝ) ^ (1 + c))⁻¹ ≤ 1 * ((n : ℝ) ^ (1 + c))⁻¹ := by gcongr; exact ha_le n
        _ = ((n : ℝ) ^ (1 + c))⁻¹ := one_mul _
  have hsum_norm : Summable (fun n : ℕ => ‖a n * ((n : ℂ) ^ (-((1 + c : ℂ) + (t : ℂ) * I)))‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm hsum_nat
  exact (norm_tsum_le_tsum_norm hsum_norm).trans
    ((hsum_norm.tsum_le_tsum hterm hsum_nat).trans (zeta_real_le hc))

lemma abel_summation_dirichlet_L_le {r' : ℕ} [NeZero r'] {ψ : DirichletCharacter ℂ r'}
    (hψ : ψ ≠ 1) {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (t : ℝ) :
    ‖∑' n : ℕ, ψ (n : ZMod r') * ((n : ℂ) ^ (-((1 + c : ℂ) + (t : ℂ) * I)))‖ ≤
      4 * (1 + |t|) * (r' : ℝ) := by
  let s : ℂ := (1 + c : ℂ) + (t : ℂ) * I
  let u : ℕ → ℂ := fun n => (n : ℂ) ^ (-s)
  let S : ℕ → ℂ := fun N => ∑ n ∈ Finset.Icc 1 N, ψ (n : ZMod r')
  have hS_le : ∀ N : ℕ, ‖S N‖ ≤ (r' : ℝ) := by
    intro N
    dsimp [S]
    have hmod := charSum_Icc_mod hψ 0 N
    simp only [zero_add] at hmod
    rw [hmod]
    calc
      ‖∑ n ∈ Finset.Icc 1 (N % r'), ψ (n : ZMod r')‖
        ≤ ∑ n ∈ Finset.Icc 1 (N % r'), ‖ψ (n : ZMod r')‖ := norm_sum_le _ _
      _ ≤ ∑ _n ∈ Finset.Icc 1 (N % r'), (1 : ℝ) :=
            Finset.sum_le_sum fun n _ => DirichletCharacter.norm_le_one ψ _
      _ = ((N % r' : ℕ) : ℝ) := by simp [Nat.card_Icc]
      _ ≤ (r' : ℝ) := by exact_mod_cast (Nat.mod_lt N (NeZero.pos r')).le
  have hs_norm : ‖s‖ ≤ 2 * (1 + |t|) := by
    dsimp [s]
    calc
      ‖(1 + c : ℂ) + (t : ℂ) * I‖ ≤ ‖(1 + c : ℂ)‖ + ‖(t : ℂ) * I‖ := norm_add_le _ _
      _ = (1 + c) + |t| := by
            rw [show (1 + c : ℂ) = ((1 + c : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
              Real.norm_of_nonneg (by linarith), norm_mul, Complex.norm_I, mul_one,
              Complex.norm_real, Real.norm_eq_abs]
      _ ≤ 2 * (1 + |t|) := by linarith [abs_nonneg t]
  have hdiff_u : ∀ n : ℕ, 1 ≤ n → ‖u n - u (n + 1)‖ ≤ ‖s‖ * ((n : ℝ) ^ 2)⁻¹ := by
    intro n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    let L : ℝ := Real.log (((n + 1 : ℕ) : ℝ) / (n : ℝ))
    have hL_nn : 0 ≤ L := Real.log_nonneg (by
      rw [one_le_div hn_pos]; exact_mod_cast (by omega : n ≤ n + 1))
    have hL_le : L ≤ 1 / (n : ℝ) := by
      have h1 := Real.log_le_sub_one_of_pos (x := ((n + 1 : ℕ) : ℝ) / (n : ℝ)) (by positivity)
      have h2 : ((n + 1 : ℕ) : ℝ) / (n : ℝ) - 1 = 1 / (n : ℝ) := by
        push_cast; field_simp; ring
      linarith
    have hfac : u n - u (n + 1) = u n * (1 - Complex.exp (-s * (L : ℂ))) := by
      dsimp [u]
      have hratio : ((n + 1 : ℕ) : ℂ) ^ (-s) = (n : ℂ) ^ (-s) * Complex.exp (-s * (L : ℂ)) := by
        rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr (by omega)),
          Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr (by omega)),
          ← Complex.exp_add]
        congr 1
        rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast,
          ← Complex.ofReal_log hn1_pos.le, ← Complex.ofReal_log hn_pos.le]
        dsimp [L]
        rw [Real.log_div hn1_pos.ne' hn_pos.ne']
        push_cast; ring
      rw [hratio]; ring
    rw [hfac, norm_mul, norm_sub_rev]
    have hu_norm : ‖u n‖ ≤ ((n : ℝ))⁻¹ := by
      dsimp [u]
      rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos]
      have hre : (-s).re = -(1 + c) := by dsimp [s]; simp
      rw [hre, Real.rpow_neg hn_pos.le]
      have h1 : (n : ℝ) ≤ (n : ℝ) ^ (1 + c) := by
        conv_lhs => rw [← Real.rpow_one (n : ℝ)]
        exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by linarith)
      exact inv_anti₀ hn_pos h1
    have hre_nonpos : (-s * (L : ℂ)).re ≤ 0 := by
      have hre : (-s * (L : ℂ)).re = -(1 + c) * L := by dsimp [s]; simp
      rw [hre]
      nlinarith
    have hexp_le : ‖Complex.exp (-s * (L : ℂ)) - 1‖ ≤ ‖s‖ * (1 / (n : ℝ)) := by
      calc
        ‖Complex.exp (-s * (L : ℂ)) - 1‖ ≤ ‖-s * (L : ℂ)‖ :=
          norm_exp_sub_one_le_of_re_nonpos hre_nonpos
        _ = ‖s‖ * L := by
            rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hL_nn]
        _ ≤ ‖s‖ * (1 / (n : ℝ)) := mul_le_mul_of_nonneg_left hL_le (norm_nonneg s)
    calc
      ‖u n‖ * ‖Complex.exp (-s * (L : ℂ)) - 1‖
        ≤ ((n : ℝ))⁻¹ * (‖s‖ * (1 / (n : ℝ))) :=
          mul_le_mul hu_norm hexp_le (norm_nonneg _) (by positivity)
      _ = ‖s‖ * ((n : ℝ) ^ 2)⁻¹ := by field_simp
  have hsbp : ∀ N : ℕ, 1 ≤ N →
      ∑ n ∈ Finset.Icc 1 N, ψ (n : ZMod r') * u n =
        S N * u N + ∑ n ∈ Finset.Icc 1 (N - 1), S n * (u n - u (n + 1)) := by
    intro N hN
    induction N with
    | zero => omega
    | succ m ih =>
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · simp [S]
      · rw [Finset.sum_Icc_succ_top (by omega), ih hm]
        have hsub : m + 1 - 1 = m := by omega
        rw [hsub]
        have hsplit_sum : ∑ n ∈ Finset.Icc 1 m, S n * (u n - u (n + 1)) =
            (∑ n ∈ Finset.Icc 1 (m - 1), S n * (u n - u (n + 1))) + S m * (u m - u (m + 1)) := by
          have hm_eq : m = (m - 1) + 1 := by omega
          conv_lhs => rw [hm_eq]
          rw [Finset.sum_Icc_succ_top (by omega), ← hm_eq]
        rw [hsplit_sum]
        have hS_step : S (m + 1) = S m + ψ ((m + 1 : ℕ) : ZMod r') := by
          dsimp [S]; rw [Finset.sum_Icc_succ_top (by omega)]
        rw [hS_step]
        ring
  have h0_val : ψ ((0 : ℕ) : ZMod r') = 0 := by
    have hr2 : 2 ≤ r' := by
      by_contra hlt
      have hr1 : r' = 1 := by have := NeZero.pos r'; omega
      subst hr1
      apply hψ
      ext x
      have hx1 : (x : ZMod 1) = 1 := Subsingleton.elim _ _
      simp [hx1]
    have : Nontrivial (ZMod r') := ZMod.nontrivial_iff.mpr (by omega)
    rw [Nat.cast_zero]
    exact MulChar.map_nonunit _ not_isUnit_zero
  have hsum_L : Summable (fun n : ℕ => ψ (n : ZMod r') * u n) := by
    have hdom : Summable (fun n : ℕ => ((n : ℝ) ^ (1 + c))⁻¹) :=
      Real.summable_nat_rpow_inv.mpr (by linarith)
    refine Summable.of_norm_bounded hdom fun n => ?_
    rcases eq_or_ne n 0 with rfl | hn0
    · rw [h0_val, zero_mul, norm_zero]; positivity
    · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
      dsimp [u]
      rw [norm_mul, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos]
      have hre : (-s).re = -(1 + c) := by dsimp [s]; simp
      rw [hre, Real.rpow_neg hn_pos.le]
      calc
        ‖ψ (n : ZMod r')‖ * ((n : ℝ) ^ (1 + c))⁻¹ ≤ 1 * ((n : ℝ) ^ (1 + c))⁻¹ := by
          gcongr; exact DirichletCharacter.norm_le_one ψ _
        _ = ((n : ℝ) ^ (1 + c))⁻¹ := one_mul _
  have hpart_le : ∀ N : ℕ, 1 ≤ N →
      ‖∑ n ∈ Finset.range (N + 1), ψ (n : ZMod r') * u n‖ ≤
        4 * (1 + |t|) * (r' : ℝ) + (r' : ℝ) * ((N : ℝ))⁻¹ := by
    intro N hN
    have hU : Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) := by
      ext n; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hU, Finset.sum_insert (by simp), h0_val, zero_mul, zero_add, hsbp N hN]
    have h1 : ‖S N * u N‖ ≤ (r' : ℝ) * ((N : ℝ))⁻¹ := by
      rw [norm_mul]
      have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
      have huN : ‖u N‖ ≤ ((N : ℝ))⁻¹ := by
        dsimp [u]
        rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hN_pos]
        have hre : (-s).re = -(1 + c) := by dsimp [s]; simp
        rw [hre, Real.rpow_neg hN_pos.le]
        have : (N : ℝ) ≤ (N : ℝ) ^ (1 + c) := by
          conv_lhs => rw [← Real.rpow_one (N : ℝ)]
          exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) (by linarith)
        exact inv_anti₀ hN_pos this
      exact mul_le_mul (hS_le N) huN (norm_nonneg _) (by positivity)
    have h2 : ‖∑ n ∈ Finset.Icc 1 (N - 1), S n * (u n - u (n + 1))‖ ≤
        4 * (1 + |t|) * (r' : ℝ) := by
      calc
        ‖∑ n ∈ Finset.Icc 1 (N - 1), S n * (u n - u (n + 1))‖
          ≤ ∑ n ∈ Finset.Icc 1 (N - 1), ‖S n * (u n - u (n + 1))‖ := norm_sum_le _ _
        _ ≤ ∑ n ∈ Finset.Icc 1 (N - 1), (r' : ℝ) * (‖s‖ * ((n : ℝ) ^ 2)⁻¹) := by
              refine Finset.sum_le_sum fun n hn => ?_
              rw [norm_mul]
              exact mul_le_mul (hS_le n) (hdiff_u n (Finset.mem_Icc.mp hn).1) (norm_nonneg _)
                (by positivity)
        _ = (r' : ℝ) * ‖s‖ * ∑ n ∈ Finset.Icc 1 (N - 1), ((n : ℝ) ^ 2)⁻¹ := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun n _ => by ring
        _ ≤ (r' : ℝ) * ‖s‖ * 2 := by
              gcongr; exact sum_inv_sq_le_two (N - 1)
        _ ≤ (r' : ℝ) * (2 * (1 + |t|)) * 2 := by gcongr
        _ = 4 * (1 + |t|) * (r' : ℝ) := by ring
    exact (norm_add_le _ _).trans (by linarith)
  have htend_lhs : Tendsto (fun N : ℕ => ‖∑ n ∈ Finset.range (N + 1), ψ (n : ZMod r') * u n‖)
      atTop (𝓝 ‖∑' n : ℕ, ψ (n : ZMod r') * u n‖) :=
    ((hsum_L.hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)).norm
  have htend_rhs : Tendsto (fun N : ℕ => 4 * (1 + |t|) * (r' : ℝ) + (r' : ℝ) * ((N : ℝ))⁻¹)
      atTop (𝓝 (4 * (1 + |t|) * (r' : ℝ))) := by
    have h1 := (tendsto_const_nhds (x := 4 * (1 + |t|) * (r' : ℝ))).add
      ((tendsto_const_nhds (x := (r' : ℝ))).mul (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop))
    simpa only [Function.comp_apply, mul_zero, add_zero] using h1
  exact le_of_tendsto_of_tendsto' htend_lhs htend_rhs fun N => by
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · rw [zero_add, Finset.range_one, Finset.sum_singleton, h0_val, zero_mul, norm_zero,
        Nat.cast_zero, inv_zero, mul_zero, add_zero]
      exact mul_nonneg (mul_nonneg (by norm_num) (by linarith [abs_nonneg t])) (Nat.cast_nonneg r')
    · exact hpart_le N hN

end ElementarySeriesBounds

section EulerProductCubicBound

lemma one_sub_re_cube_le_nine (z : ℂ) (hz : ‖z‖ ≤ 1) :
    9 * z.re - (z ^ 3).re ≤ 8 := by
  have hsq : z.re ^ 2 + z.im ^ 2 ≤ 1 := by
    have h1 : Complex.normSq z = ‖z‖ ^ 2 := Complex.normSq_eq_norm_sq z
    rw [Complex.normSq_apply] at h1
    nlinarith [norm_nonneg z]
  have hre3 : (z ^ 3).re = z.re ^ 3 - 3 * z.re * z.im ^ 2 := by
    have hcube : z ^ 3 = z * z * z := by ring
    rw [hcube]
    simp only [Complex.mul_re, Complex.mul_im]
    ring
  rw [hre3]
  have ha1 : z.re ≤ 1 := by nlinarith [sq_nonneg z.im]
  have ham1 : -1 ≤ z.re := by nlinarith [sq_nonneg z.im]
  by_cases ha0 : 0 ≤ z.re
  · have h1 : 3 * z.re * z.im ^ 2 ≤ 3 * (1 - z.re ^ 2) := by
      have : z.re * z.im ^ 2 ≤ 1 * (1 - z.re ^ 2) :=
        mul_le_mul ha1 (by linarith) (sq_nonneg z.im) (by norm_num)
      linarith
    have h2 : (1 - z.re) * (z.re + 2) ^ 2 ≤ 9 * (1 - z.re) := by
      have : (z.re + 2) ^ 2 ≤ 9 := by nlinarith
      nlinarith
    nlinarith
  · push Not at ha0
    have h1 : 3 * z.re * z.im ^ 2 ≤ 0 := by nlinarith [sq_nonneg z.im]
    have h2 : (1 - z.re) * (1 + z.re + z.re ^ 2) ≤ 9 * (1 - z.re) := by
      have : 1 + z.re + z.re ^ 2 ≤ 9 := by nlinarith
      nlinarith
    nlinarith

lemma single_prime_cube_ineq {r : ℝ} {z : ℂ} (hr0 : 0 ≤ r) (hr12 : r ≤ 1 / 2) (hz : ‖z‖ ≤ 1) :
    (‖(1 : ℂ) - (r : ℂ) * z‖⁻¹) ^ 9 ≤
      Real.exp (91 * r ^ 2) * ((1 - r)⁻¹) ^ 8 * ‖(1 : ℂ) - (r : ℂ) * z ^ 3‖⁻¹ := by
  have h1r_pos : 0 < 1 - r := by linarith
  have h1rz_ge : 1 - r ≤ ‖(1 : ℂ) - (r : ℂ) * z‖ := by
    have htri := norm_sub_norm_le (1 : ℂ) ((r : ℂ) * z)
    rw [norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0] at htri
    nlinarith
  have h1rz3_ge : 1 - r ≤ ‖(1 : ℂ) - (r : ℂ) * z ^ 3‖ := by
    have htri := norm_sub_norm_le (1 : ℂ) ((r : ℂ) * z ^ 3)
    rw [norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0, norm_pow] at htri
    have hz3 : ‖z‖ ^ 3 ≤ 1 := by nlinarith [norm_nonneg z, sq_nonneg ‖z‖]
    nlinarith
  have h1rz_pos : 0 < ‖(1 : ℂ) - (r : ℂ) * z‖ := by linarith
  have h1rz3_pos : 0 < ‖(1 : ℂ) - (r : ℂ) * z ^ 3‖ := by linarith
  have hsq_z : ‖(1 : ℂ) - (r : ℂ) * z‖ ^ 2 = 1 - 2 * r * z.re + r ^ 2 * ‖z‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, Complex.sub_im, Complex.one_im, Complex.mul_im,
      zero_sub, add_zero]
    ring
  have hsq_z3 : ‖(1 : ℂ) - (r : ℂ) * z ^ 3‖ ^ 2 =
      1 - 2 * r * (z ^ 3).re + r ^ 2 * ‖z ^ 3‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, Complex.sub_im, Complex.one_im, Complex.mul_im,
      zero_sub, add_zero]
    ring
  have hlog1 : 8 * Real.log (1 - r) ≤ -8 * r := by
    have := Real.log_le_sub_one_of_pos h1r_pos
    linarith
  have hlog2 : Real.log ‖(1 : ℂ) - (r : ℂ) * z ^ 3‖ ≤ -r * (z ^ 3).re + r ^ 2 / 2 := by
    have h1 : Real.log (‖(1 : ℂ) - (r : ℂ) * z ^ 3‖ ^ 2) ≤
        ‖(1 : ℂ) - (r : ℂ) * z ^ 3‖ ^ 2 - 1 :=
      Real.log_le_sub_one_of_pos (sq_pos_of_pos h1rz3_pos)
    rw [Real.log_pow, Nat.cast_ofNat, hsq_z3] at h1
    have hz3_sq : ‖z ^ 3‖ ^ 2 ≤ 1 := by
      rw [norm_pow]
      have : ‖z‖ ^ 3 ≤ 1 := by nlinarith [norm_nonneg z, sq_nonneg ‖z‖]
      nlinarith [pow_nonneg (norm_nonneg z) 3]
    nlinarith [sq_nonneg r]
  have hlog3 : -Real.log ‖(1 : ℂ) - (r : ℂ) * z‖ ≤ r * z.re + 10 * r ^ 2 := by
    let D : ℝ := ‖(1 : ℂ) - (r : ℂ) * z‖ ^ 2
    have hD_ge : (1 / 4 : ℝ) ≤ D := by
      dsimp [D]
      nlinarith
    have hD_pos : 0 < D := by linarith
    have h1 : Real.log D⁻¹ ≤ D⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hD_pos)
    rw [Real.log_inv] at h1
    have hlogD : Real.log D = 2 * Real.log ‖(1 : ℂ) - (r : ℂ) * z‖ := by
      dsimp [D]; rw [Real.log_pow, Nat.cast_ofNat]
    have hdiff : D⁻¹ - 1 ≤ 2 * r * z.re + 20 * r ^ 2 := by
      rw [show D⁻¹ - 1 = (1 - D) / D by field_simp, div_le_iff₀ hD_pos]
      have hnum : 1 - D - 2 * r * z.re * D ≤ 5 * r ^ 2 := by
        have hD_eq : D = 1 - 2 * r * z.re + r ^ 2 * ‖z‖ ^ 2 := hsq_z
        rw [hD_eq]
        have hre_sq : z.re ^ 2 ≤ 1 := by
          have := Complex.abs_re_le_norm z
          have h1' : |z.re| ≤ 1 := this.trans hz
          nlinarith [sq_abs z.re, abs_nonneg z.re]
        have hz_sq : ‖z‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg z]
        have hre_ge : -1 ≤ z.re := by
          have := (abs_le.mp ((Complex.abs_re_le_norm z).trans hz)).1
          exact this
        have hterm1 : 4 * r ^ 2 * z.re ^ 2 ≤ 4 * r ^ 2 := by nlinarith [sq_nonneg r]
        have hterm2 : -2 * r ^ 3 * z.re * ‖z‖ ^ 2 ≤ r ^ 2 := by
          have hrz : -z.re * ‖z‖ ^ 2 ≤ 1 := by nlinarith [sq_nonneg ‖z‖]
          have hr3 : 2 * r ^ 3 ≤ r ^ 2 := by nlinarith [sq_nonneg r]
          nlinarith [pow_nonneg hr0 3]
        nlinarith [sq_nonneg r, sq_nonneg ‖z‖]
      nlinarith [sq_nonneg r]
    linarith
  have hsum_log : 8 * Real.log (1 - r) + Real.log ‖(1 : ℂ) - (r : ℂ) * z ^ 3‖ -
      9 * Real.log ‖(1 : ℂ) - (r : ℂ) * z‖ ≤ 91 * r ^ 2 := by
    have hcube := one_sub_re_cube_le_nine z hz
    have hr_cube : r * (9 * z.re - (z ^ 3).re - 8) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hr0 (by linarith)
    nlinarith [sq_nonneg r]
  have hlog_lhs : Real.log ((1 - r) ^ 8 * ‖(1 : ℂ) - (r : ℂ) * z ^ 3‖ /
      ‖(1 : ℂ) - (r : ℂ) * z‖ ^ 9) =
      8 * Real.log (1 - r) + Real.log ‖(1 : ℂ) - (r : ℂ) * z ^ 3‖ -
        9 * Real.log ‖(1 : ℂ) - (r : ℂ) * z‖ := by
    rw [Real.log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) h1rz3_pos.ne',
      Real.log_pow, Real.log_pow]
    push_cast; ring
  have hexp_bound : (1 - r) ^ 8 * ‖(1 : ℂ) - (r : ℂ) * z ^ 3‖ /
      ‖(1 : ℂ) - (r : ℂ) * z‖ ^ 9 ≤ Real.exp (91 * r ^ 2) := by
    rw [← Real.exp_log (by positivity : (0 : ℝ) < (1 - r) ^ 8 * ‖(1 : ℂ) - (r : ℂ) * z ^ 3‖ /
      ‖(1 : ℂ) - (r : ℂ) * z‖ ^ 9)]
    exact Real.exp_le_exp.mpr (by linarith)
  rw [div_le_iff₀ (pow_pos h1rz_pos 9)] at hexp_bound
  have hpos_prod : 0 < (1 - r) ^ 8 * ‖(1 : ℂ) - (r : ℂ) * z ^ 3‖ := by positivity
  rw [inv_pow, inv_pow]
  have hfinal : (‖(1 : ℂ) - (r : ℂ) * z‖ ^ 9)⁻¹ ≤
      Real.exp (91 * r ^ 2) * ((1 - r) ^ 8)⁻¹ * ‖(1 : ℂ) - (r : ℂ) * z ^ 3‖⁻¹ := by
    have hmul := mul_le_mul_of_nonneg_right hexp_bound
      (by positivity : 0 ≤ (‖(1 : ℂ) - (r : ℂ) * z‖ ^ 9)⁻¹ * ((1 - r) ^ 8)⁻¹ *
        ‖(1 : ℂ) - (r : ℂ) * z ^ 3‖⁻¹)
    have hlhs : ((1 - r) ^ 8 * ‖(1 : ℂ) - (r : ℂ) * z ^ 3‖) *
        ((‖(1 : ℂ) - (r : ℂ) * z‖ ^ 9)⁻¹ * ((1 - r) ^ 8)⁻¹ *
          ‖(1 : ℂ) - (r : ℂ) * z ^ 3‖⁻¹) = (‖(1 : ℂ) - (r : ℂ) * z‖ ^ 9)⁻¹ := by
      field_simp [h1r_pos.ne', h1rz3_pos.ne', h1rz_pos.ne']
    have hrhs : (Real.exp (91 * r ^ 2) * ‖(1 : ℂ) - (r : ℂ) * z‖ ^ 9) *
        ((‖(1 : ℂ) - (r : ℂ) * z‖ ^ 9)⁻¹ * ((1 - r) ^ 8)⁻¹ *
          ‖(1 : ℂ) - (r : ℂ) * z ^ 3‖⁻¹) =
        Real.exp (91 * r ^ 2) * ((1 - r) ^ 8)⁻¹ * ‖(1 : ℂ) - (r : ℂ) * z ^ 3‖⁻¹ := by
      field_simp [h1r_pos.ne', h1rz3_pos.ne', h1rz_pos.ne']
    linarith
  exact hfinal

lemma sum_primesBelow_inv_sq_le_two (N : ℕ) :
    ∑ p ∈ Nat.primesBelow N, ((p : ℝ) ^ 2)⁻¹ ≤ 2 := by
  have hsub : Nat.primesBelow N ⊆ Finset.Icc 1 N := by
    intro p hp
    rcases Nat.mem_primesBelow.mp hp with ⟨hlt, hprime⟩
    exact Finset.mem_Icc.mpr ⟨hprime.one_le, hlt.le⟩
  exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans
    (sum_inv_sq_le_two N)

private def dirichletTermHom (f : ℕ →*₀ ℂ) (s : ℂ) : ℕ →*₀ ℂ where
  toFun n := f n * (n : ℂ) ^ (-s)
  map_zero' := by simp
  map_one' := by simp
  map_mul' m n := by
    rcases eq_or_ne m 0 with rfl | hm
    · simp
    · rcases eq_or_ne n 0 with rfl | hn
      · simp
      · rw [map_mul, Nat.cast_mul, ← Complex.ofReal_natCast, ← Complex.ofReal_natCast,
          Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg m) (Nat.cast_nonneg n)]
        ring

private def zetaTermHom (σ : ℝ) : ℕ →*₀ ℂ where
  toFun n := if n = 0 then 0 else (((n : ℝ) ^ (-σ) : ℝ) : ℂ)
  map_zero' := by simp
  map_one' := by simp
  map_mul' m n := by
    rcases eq_or_ne m 0 with rfl | hm
    · simp
    · rcases eq_or_ne n 0 with rfl | hn
      · simp
      · have hmn : m * n ≠ 0 := mul_ne_zero hm hn
        simp only [hm, hn, hmn, ite_false]
        push_cast
        rw [Real.mul_rpow (Nat.cast_nonneg m) (Nat.cast_nonneg n)]
        push_cast; rfl

private lemma euler_prime_term_cube_ineq {p : ℕ} (hprime : Nat.Prime p) {w : ℂ} (hw : ‖w‖ ≤ 1)
    {c : ℝ} (hc : 0 < c) (t : ℝ) :
    (‖((1 : ℂ) - w * (p : ℂ) ^ (-((1 + c : ℂ) + (t : ℂ) * I)))⁻¹‖) ^ 9 ≤
      Real.exp (91 * ((p : ℝ) ^ 2)⁻¹) *
        (‖((1 : ℂ) - (((p : ℝ) ^ (-(1 + c)) : ℝ) : ℂ))⁻¹‖) ^ 8 *
        ‖((1 : ℂ) - w ^ 3 * (p : ℂ) ^ (-((1 + c : ℂ) + (3 * t : ℂ) * I)))⁻¹‖ := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hprime.two_le
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hp0 : p ≠ 0 := hprime.ne_zero
  have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp0
  let r : ℝ := (p : ℝ) ^ (-(1 + c))
  let z : ℂ := w * (p : ℂ) ^ (-(t : ℂ) * I)
  have hr0 : 0 ≤ r := Real.rpow_nonneg hp_pos.le _
  have hr12 : r ≤ 1 / 2 := by
    dsimp [r]
    rw [Real.rpow_neg hp_pos.le, one_div]
    have h1 : (2 : ℝ) ≤ (p : ℝ) ^ (1 + c) := by
      calc
        (2 : ℝ) ≤ (p : ℝ) := hp2
        _ = (p : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (p : ℝ) ^ (1 + c) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    exact inv_anti₀ (by norm_num) h1
  have hz1 : ‖z‖ ≤ 1 := by
    dsimp [z]
    rw [norm_mul, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hp_pos]
    have hre : (-(t : ℂ) * I).re = 0 := by simp
    rw [hre, Real.rpow_zero, mul_one]
    exact hw
  have hreal_pow : (p : ℂ) ^ (-(1 + c) : ℂ) = (r : ℂ) := by
    dsimp [r]
    rw [← Complex.ofReal_natCast, Complex.ofReal_cpow hp_pos.le]
    push_cast; rfl
  have h1_eq : w * (p : ℂ) ^ (-((1 + c : ℂ) + (t : ℂ) * I)) = (r : ℂ) * z := by
    dsimp [z]
    rw [show -((1 + c : ℂ) + (t : ℂ) * I) = (-(1 + c) : ℂ) + (-(t : ℂ) * I) by ring,
      Complex.cpow_add _ _ hpC, hreal_pow]
    ring
  have h0_eq : ‖((1 : ℂ) - (r : ℂ))⁻¹‖ = (1 - r)⁻¹ := by
    rw [norm_inv, show (1 : ℂ) - (r : ℂ) = ((1 - r : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have h3_eq : w ^ 3 * (p : ℂ) ^ (-((1 + c : ℂ) + (3 * t : ℂ) * I)) = (r : ℂ) * z ^ 3 := by
    dsimp [z]
    have hpow3 : ((p : ℂ) ^ (-(t : ℂ) * I)) ^ 3 = (p : ℂ) ^ (-(3 * t : ℂ) * I) := by
      rw [pow_succ, pow_succ, pow_one, ← Complex.cpow_add _ _ hpC, ← Complex.cpow_add _ _ hpC]
      congr 1; ring
    rw [mul_pow, hpow3,
      show -((1 + c : ℂ) + (3 * t : ℂ) * I) = (-(1 + c) : ℂ) + (-(3 * t : ℂ) * I) by ring,
      Complex.cpow_add _ _ hpC, hreal_pow]
    ring
  have hr2_le : r ^ 2 ≤ ((p : ℝ) ^ 2)⁻¹ := by
    dsimp [r]
    rw [Real.rpow_neg hp_pos.le, inv_pow, ← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le]
    have h1 : (p : ℝ) ^ (2 : ℝ) ≤ (p : ℝ) ^ ((1 + c) * 2) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    rw [Real.rpow_ofNat] at h1
    exact inv_anti₀ (by positivity) h1
  have hsingle := single_prime_cube_ineq hr0 hr12 hz1
  rw [h1_eq, h3_eq, show (((p : ℝ) ^ (-(1 + c)) : ℝ) : ℂ) = (r : ℂ) from rfl, h0_eq,
    norm_inv, norm_inv]
  have hexp_le : Real.exp (91 * r ^ 2) ≤ Real.exp (91 * ((p : ℝ) ^ 2)⁻¹) :=
    Real.exp_le_exp.mpr (by linarith)
  exact hsingle.trans (by gcongr)

lemma euler_product_cube_L_bound (f : ℕ →*₀ ℂ) (hf_le : ∀ n, ‖f n‖ ≤ 1)
    {c : ℝ} (hc : 0 < c) (t : ℝ) :
    ‖∑' n : ℕ, f n * ((n : ℂ) ^ (-((1 + c : ℂ) + (t : ℂ) * I)))‖ ≤
      Real.exp 21 * (1 + 1 / c) ^ ((8 : ℝ) / 9) *
        ‖∑' n : ℕ, (f n) ^ 3 * ((n : ℂ) ^ (-((1 + c : ℂ) + (3 * t : ℂ) * I)))‖ ^ ((1 : ℝ) / 9) := by
  let s₁ : ℂ := (1 + c : ℂ) + (t : ℂ) * I
  let s₃ : ℂ := (1 + c : ℂ) + (3 * t : ℂ) * I
  let f₃ : ℕ →*₀ ℂ :=
    { toFun := fun n => (f n) ^ 3
      map_zero' := by simp
      map_one' := by simp
      map_mul' := fun m n => by rw [map_mul, mul_pow] }
  let g₁ : ℕ →*₀ ℂ := dirichletTermHom f s₁
  let g₀ : ℕ →*₀ ℂ := zetaTermHom (1 + c)
  let g₃ : ℕ →*₀ ℂ := dirichletTermHom f₃ s₃
  have hsum_nat : Summable (fun n : ℕ => ((n : ℝ) ^ (1 + c))⁻¹) :=
    Real.summable_nat_rpow_inv.mpr (by linarith)
  have hsum_g₁ : Summable (fun n : ℕ => ‖g₁ n‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hsum_nat
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [g₁, dirichletTermHom]; positivity
    · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
      dsimp [g₁, dirichletTermHom]
      rw [norm_mul, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos]
      have hre : (-s₁).re = -(1 + c) := by dsimp [s₁]; simp
      rw [hre, Real.rpow_neg hn_pos.le]
      calc
        ‖f n‖ * ((n : ℝ) ^ (1 + c))⁻¹ ≤ 1 * ((n : ℝ) ^ (1 + c))⁻¹ := by gcongr; exact hf_le n
        _ = ((n : ℝ) ^ (1 + c))⁻¹ := one_mul _
  have hsum_g₀ : Summable (fun n : ℕ => ‖g₀ n‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hsum_nat
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [g₀, zetaTermHom]; positivity
    · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
      dsimp [g₀, zetaTermHom]
      simp only [hn0, ite_false, Complex.norm_real]
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hn_pos.le _), Real.rpow_neg hn_pos.le]
  have hsum_g₃ : Summable (fun n : ℕ => ‖g₃ n‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hsum_nat
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [g₃, dirichletTermHom, f₃]; positivity
    · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
      dsimp [g₃, dirichletTermHom, f₃]
      rw [norm_mul, norm_pow, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos]
      have hre : (-s₃).re = -(1 + c) := by dsimp [s₃]; simp
      rw [hre, Real.rpow_neg hn_pos.le]
      have hf3 : ‖f n‖ ^ 3 ≤ 1 := by
        have := hf_le n
        nlinarith [norm_nonneg (f n), sq_nonneg ‖f n‖]
      calc
        ‖f n‖ ^ 3 * ((n : ℝ) ^ (1 + c))⁻¹ ≤ 1 * ((n : ℝ) ^ (1 + c))⁻¹ := by gcongr
        _ = ((n : ℝ) ^ (1 + c))⁻¹ := one_mul _
  have heul₁ := EulerProduct.eulerProduct_completely_multiplicative hsum_g₁
  have heul₀ := EulerProduct.eulerProduct_completely_multiplicative hsum_g₀
  have heul₃ := EulerProduct.eulerProduct_completely_multiplicative hsum_g₃
  have hfin_bound : ∀ N : ℕ,
      ‖∏ p ∈ Nat.primesBelow N, (1 - g₁ p)⁻¹‖ ^ 9 ≤
        Real.exp 182 * ‖∏ p ∈ Nat.primesBelow N, (1 - g₀ p)⁻¹‖ ^ 8 *
          ‖∏ p ∈ Nat.primesBelow N, (1 - g₃ p)⁻¹‖ := by
    intro N
    rw [norm_prod, norm_prod, norm_prod, ← Finset.prod_pow, ← Finset.prod_pow]
    have hterm : ∀ p ∈ Nat.primesBelow N,
        (‖(1 - g₁ p)⁻¹‖) ^ 9 ≤
          Real.exp (91 * ((p : ℝ) ^ 2)⁻¹) * (‖(1 - g₀ p)⁻¹‖) ^ 8 * ‖(1 - g₃ p)⁻¹‖ := by
      intro p hp
      have hprime : Nat.Prime p := (Nat.mem_primesBelow.mp hp).2
      have hp0 : p ≠ 0 := hprime.ne_zero
      have hstep := euler_prime_term_cube_ineq hprime (hf_le p) hc t
      simpa only [g₁, g₀, g₃, dirichletTermHom, zetaTermHom, f₃, s₁, s₃, MonoidWithZeroHom.coe_mk,
        ZeroHom.coe_mk, hp0, ite_false] using hstep
    have hprod_le : ∏ p ∈ Nat.primesBelow N, (‖(1 - g₁ p)⁻¹‖) ^ 9 ≤
        ∏ p ∈ Nat.primesBelow N,
          (Real.exp (91 * ((p : ℝ) ^ 2)⁻¹) * (‖(1 - g₀ p)⁻¹‖) ^ 8 * ‖(1 - g₃ p)⁻¹‖) :=
      Finset.prod_le_prod₀ (fun _ _ => by positivity) hterm
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, ← Real.exp_sum] at hprod_le
    have hexp_sum : Real.exp (∑ p ∈ Nat.primesBelow N, 91 * ((p : ℝ) ^ 2)⁻¹) ≤ Real.exp 182 := by
      apply Real.exp_le_exp.mpr
      rw [← Finset.mul_sum]
      linarith [sum_primesBelow_inv_sq_le_two N]
    exact hprod_le.trans (by gcongr)
  have htend_lhs : Tendsto (fun N : ℕ => ‖∏ p ∈ Nat.primesBelow N, (1 - g₁ p)⁻¹‖ ^ 9)
      atTop (𝓝 (‖∑' n, g₁ n‖ ^ 9)) :=
    (heul₁.norm).pow 9
  have htend_rhs : Tendsto (fun N : ℕ =>
      Real.exp 182 * ‖∏ p ∈ Nat.primesBelow N, (1 - g₀ p)⁻¹‖ ^ 8 *
        ‖∏ p ∈ Nat.primesBelow N, (1 - g₃ p)⁻¹‖)
      atTop (𝓝 (Real.exp 182 * ‖∑' n, g₀ n‖ ^ 8 * ‖∑' n, g₃ n‖)) :=
    ((tendsto_const_nhds.mul ((heul₀.norm).pow 8)).mul heul₃.norm)
  have hpow9 : ‖∑' n, g₁ n‖ ^ 9 ≤ Real.exp 182 * ‖∑' n, g₀ n‖ ^ 8 * ‖∑' n, g₃ n‖ :=
    le_of_tendsto_of_tendsto' htend_lhs htend_rhs hfin_bound
  have hg₀_le : ‖∑' n, g₀ n‖ ≤ 1 + 1 / c := by
    have htsum_eq : ∑' n, g₀ n = ((∑' n : ℕ, ((n : ℝ) ^ (1 + c))⁻¹ : ℝ) : ℂ) := by
      rw [Complex.ofReal_tsum]
      refine tsum_congr fun n => ?_
      rcases eq_or_ne n 0 with rfl | hn0
      · have h0 : ((0 : ℝ) ^ (1 + c))⁻¹ = 0 := by rw [Real.zero_rpow (by linarith), inv_zero]
        change (0 : ℂ) = (((((0 : ℕ) : ℝ) ^ (1 + c))⁻¹ : ℝ) : ℂ)
        rw [Nat.cast_zero, h0, Complex.ofReal_zero]
      · dsimp [g₀, zetaTermHom]
        simp only [hn0, ite_false]
        rw [Real.rpow_neg (Nat.cast_nonneg n)]
    rw [htsum_eq, Complex.norm_real, Real.norm_of_nonneg (tsum_nonneg fun _ => by positivity)]
    exact zeta_real_le hc
  have hpow9' : ‖∑' n, g₁ n‖ ^ 9 ≤ Real.exp 182 * (1 + 1 / c) ^ 8 * ‖∑' n, g₃ n‖ :=
    hpow9.trans (by gcongr)
  have hrpow := Real.rpow_le_rpow (pow_nonneg (norm_nonneg _) 9) hpow9' (by norm_num : (0 : ℝ) ≤ 1 / 9)
  have hlhs_simp : (‖∑' n, g₁ n‖ ^ 9) ^ ((1 : ℝ) / 9) = ‖∑' n, g₁ n‖ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
    norm_num
  rw [hlhs_simp, Real.mul_rpow (by positivity) (norm_nonneg _),
    Real.mul_rpow (Real.exp_pos _).le (by positivity),
    ← Real.exp_mul, ← Real.rpow_natCast (1 + 1 / c) 8, ← Real.rpow_mul (by positivity)] at hrpow
  have hexp21 : Real.exp (182 * ((1 : ℝ) / 9)) ≤ Real.exp 21 :=
    Real.exp_le_exp.mpr (by norm_num)
  have h89 : ((8 : ℕ) : ℝ) * ((1 : ℝ) / 9) = (8 : ℝ) / 9 := by norm_num
  rw [h89] at hrpow
  exact hrpow.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hexp21 (by positivity)) (by positivity))

end EulerProductCubicBound

section MellinCubicTwist

lemma dirichlet_L_cubic_remove_prime {q : ℕ} [NeZero q] (hq : Nat.Prime q)
    {χ : DirichletCharacter ℂ q} (hχ3 : χ ^ 3 = 1)
    {r' : ℕ} [NeZero r'] (ψ : DirichletCharacter ℂ r')
    {c : ℝ} (hc : 0 < c) (t : ℝ) :
    let s : ℂ := (1 + c : ℂ) + (t : ℂ) * I
    (∑' n : ℕ, (star (χ (n : ZMod q)) * ψ (n : ZMod r')) ^ 3 * (n : ℂ) ^ (-s)) =
      (1 - (ψ ^ 3) (q : ZMod r') * (q : ℂ) ^ (-s)) *
        ∑' n : ℕ, (ψ ^ 3) (n : ZMod r') * (n : ℂ) ^ (-s) := by
  intro s
  have hq_pos : 0 < q := hq.pos
  have hsum_nat : Summable (fun n : ℕ => ((n : ℝ) ^ (1 + c))⁻¹) :=
    Real.summable_nat_rpow_inv.mpr (by linarith)
  have hsum_psi3 : Summable (fun n : ℕ => (ψ ^ 3) (n : ZMod r') * (n : ℂ) ^ (-s)) := by
    refine Summable.of_norm_bounded hsum_nat fun n => ?_
    rcases eq_or_ne n 0 with rfl | hn0
    · have h0 : ((0 : ℂ) ^ (-s)) = 0 := Complex.zero_cpow (fun h => by
        have := congrArg Complex.re h; dsimp [s] at this; simp at this; linarith)
      simp only [Nat.cast_zero, h0, mul_zero, norm_zero]
      positivity
    · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
      rw [norm_mul, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos]
      have hre : (-s).re = -(1 + c) := by dsimp [s]; simp
      rw [hre, Real.rpow_neg hn_pos.le]
      calc
        ‖(ψ ^ 3) (n : ZMod r')‖ * ((n : ℝ) ^ (1 + c))⁻¹ ≤ 1 * ((n : ℝ) ^ (1 + c))⁻¹ := by
          gcongr; exact DirichletCharacter.norm_le_one (ψ ^ 3) _
        _ = ((n : ℝ) ^ (1 + c))⁻¹ := one_mul _
  have hterm_eq : ∀ n : ℕ,
      (star (χ (n : ZMod q)) * ψ (n : ZMod r')) ^ 3 * (n : ℂ) ^ (-s) =
        (ψ ^ 3) (n : ZMod r') * (n : ℂ) ^ (-s) -
          (if q ∣ n then (ψ ^ 3) (n : ZMod r') * (n : ℂ) ^ (-s) else 0) := by
    intro n
    rw [mul_pow, ← star_pow]
    have hχ3_val : (χ (n : ZMod q)) ^ 3 = (1 : DirichletCharacter ℂ q) (n : ZMod q) := by
      have : (χ ^ 3) (n : ZMod q) = (χ (n : ZMod q)) ^ 3 := by
        rw [pow_succ, pow_succ, pow_one, pow_succ, pow_succ, pow_one]
        rfl
      rw [← this, hχ3]
    have hψ3_val : (ψ (n : ZMod r')) ^ 3 = (ψ ^ 3) (n : ZMod r') := by
      rw [pow_succ, pow_succ, pow_one, pow_succ, pow_succ, pow_one]
      rfl
    rw [hχ3_val, hψ3_val]
    by_cases hdvd : q ∣ n
    · have h0 : (n : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff n q).mpr hdvd
      have : Nontrivial (ZMod q) := ZMod.nontrivial_iff.mpr hq.ne_one
      have h1 : (1 : DirichletCharacter ℂ q) (n : ZMod q) = 0 := by
        rw [h0]; exact MulChar.map_nonunit _ not_isUnit_zero
      simp [hdvd, h1]
    · have hcop : Nat.Coprime n q := (hq.coprime_iff_not_dvd.mpr hdvd).symm
      have hunit : IsUnit (n : ZMod q) := (ZMod.isUnit_iff_coprime n q).mpr hcop
      have h1 : (1 : DirichletCharacter ℂ q) (n : ZMod q) = 1 := MulChar.one_apply hunit
      simp [hdvd, h1]
  simp_rw [hterm_eq]
  have hsum_dvd : Summable (fun n : ℕ =>
      if q ∣ n then (ψ ^ 3) (n : ZMod r') * (n : ℂ) ^ (-s) else 0) := by
    refine hsum_psi3.norm.of_norm_bounded fun n => ?_
    split_ifs
    · exact le_rfl
    · simp only [norm_zero]; exact norm_nonneg _
  rw [hsum_psi3.tsum_sub hsum_dvd]
  have htsum_dvd : (∑' n : ℕ, if q ∣ n then (ψ ^ 3) (n : ZMod r') * (n : ℂ) ^ (-s) else 0) =
      (ψ ^ 3) (q : ZMod r') * (q : ℂ) ^ (-s) *
        ∑' m : ℕ, (ψ ^ 3) (m : ZMod r') * (m : ℂ) ^ (-s) := by
    have hinj : Function.Injective (fun m : ℕ => q * m) := mul_right_injective₀ hq.ne_zero
    have hcomp : (∑' n : ℕ, if q ∣ n then (ψ ^ 3) (n : ZMod r') * (n : ℂ) ^ (-s) else 0) =
        ∑' m : ℕ, (ψ ^ 3) ((q * m : ℕ) : ZMod r') * ((q * m : ℕ) : ℂ) ^ (-s) := by
      rw [← Function.Injective.tsum_eq hinj]
      · refine tsum_congr fun m => ?_
        simp
      · intro n hn
        by_contra hnot
        have hndvd : ¬ q ∣ n := fun ⟨k, hk⟩ => hnot ⟨k, hk.symm⟩
        simp [hndvd] at hn
    rw [hcomp, ← tsum_mul_left]
    refine tsum_congr fun m => ?_
    rcases eq_or_ne m 0 with rfl | hm0
    · have h0 : ((0 : ℂ) ^ (-s)) = 0 := Complex.zero_cpow (fun h => by
        have := congrArg Complex.re h; dsimp [s] at this; simp at this; linarith)
      simp [h0]
    · rw [Nat.cast_mul, map_mul, Nat.cast_mul, ← Complex.ofReal_natCast,
        ← Complex.ofReal_natCast,
        Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg q) (Nat.cast_nonneg m)]
      ring
  rw [htsum_dvd]
  ring

lemma integral_majorant_le {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) :
    ∫ t : ℝ, (if |t| ≤ 1 then 8 / (c + |t|) else 14 / t ^ 2) ≤
      16 * Real.log (2 / c) + 28 := by
  let M : ℝ → ℝ := fun t => if |t| ≤ 1 then 8 / (c + |t|) else 14 / t ^ 2
  have hM_nn : ∀ t : ℝ, 0 ≤ M t := by
    intro t; dsimp [M]; split_ifs <;> positivity
  have hIcc_int : IntegrableOn (fun t : ℝ => 8 / (c + |t|)) (Set.Icc (-1) 1) := by
    have hcont : ContinuousOn (fun t : ℝ => 8 / (c + |t|)) (Set.Icc (-1) 1) := by
      refine ContinuousOn.div continuousOn_const
        (continuousOn_const.add continuous_abs.continuousOn) fun t _ =>
        (add_pos_of_pos_of_nonneg hc (abs_nonneg t)).ne'
    exact hcont.integrableOn_Icc
  have hpre_neg_Ioi : (Neg.neg : ℝ → ℝ) ⁻¹' Set.Ioi (1 : ℝ) = Set.Iio (-1) := by
    ext t; simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_Iio]; constructor <;> intro h <;> linarith
  have hcompl_int : IntegrableOn (fun t : ℝ => 14 / t ^ 2) (Set.Icc (-1) 1)ᶜ := by
    have h1 : IntegrableOn (fun t : ℝ => (14 : ℝ) * (t ^ 2)⁻¹) (Set.Ioi 1) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) (by norm_num : (0 : ℝ) < 1)).congr_fun
        (fun t ht => by
          have ht0 : 0 < t := lt_trans zero_lt_one ht
          rw [Real.rpow_neg ht0.le, Real.rpow_ofNat]) measurableSet_Ioi |>.const_mul 14
    have h2 : IntegrableOn (fun t : ℝ => (14 : ℝ) * (t ^ 2)⁻¹) (Set.Iio (-1)) := by
      have hneg : IntegrableOn ((fun t : ℝ => (14 : ℝ) * (t ^ 2)⁻¹) ∘ Neg.neg) (Set.Iio (-1)) := by
        have hcomp := (Measure.measurePreserving_neg volume).integrableOn_comp_preimage
          (MeasurableEquiv.neg ℝ).measurableEmbedding (s := Set.Ioi 1)
          (f := fun t : ℝ => (14 : ℝ) * (t ^ 2)⁻¹) |>.mpr h1
        rwa [hpre_neg_Ioi] at hcomp
      refine hneg.congr_fun (fun t _ => by simp) measurableSet_Iio
    have hU : (Set.Icc (-1 : ℝ) 1)ᶜ = Set.Iio (-1) ∪ Set.Ioi 1 := by
      ext t; simp only [Set.mem_compl_iff, Set.mem_Icc, Set.mem_union, Set.mem_Iio, Set.mem_Ioi]
      push Not; constructor
      · intro h; by_cases h1' : -1 ≤ t
        · right; exact h h1'
        · left; linarith
      · rintro (h | h) <;> intro h1' <;> linarith
    rw [hU]
    exact (h2.union h1).congr_fun (fun t _ => by ring) (measurableSet_Iio.union measurableSet_Ioi)
  have hM_int : Integrable M := by
    rw [← integrableOn_univ, ← Set.union_compl_self (Set.Icc (-1 : ℝ) 1)]
    refine IntegrableOn.union ?_ ?_
    · refine hIcc_int.congr_fun (fun t ht => ?_) measurableSet_Icc
      have habs : |t| ≤ 1 := abs_le.mpr ht
      simp only [M, habs, ↓reduceIte]
    · refine hcompl_int.congr_fun (fun t ht => ?_) measurableSet_Icc.compl
      have hnot : ¬ |t| ≤ 1 := fun h => ht (abs_le.mp h)
      simp only [M, hnot, ↓reduceIte]
  have hsplit : ∫ t : ℝ, M t =
      (∫ t in Set.Icc (-1 : ℝ) 1, 8 / (c + |t|)) +
      (∫ t in (Set.Icc (-1 : ℝ) 1)ᶜ, 14 / t ^ 2) := by
    rw [← setIntegral_univ, ← Set.union_compl_self (Set.Icc (-1 : ℝ) 1),
      setIntegral_union disjoint_compl_right measurableSet_Icc.compl
        (hM_int.integrableOn) (hM_int.integrableOn)]
    congr 1
    · refine setIntegral_congr_fun measurableSet_Icc fun t ht => ?_
      have habs : |t| ≤ 1 := abs_le.mpr ht
      simp only [M, habs, ↓reduceIte]
    · refine setIntegral_congr_fun measurableSet_Icc.compl fun t ht => ?_
      have hnot : ¬ |t| ≤ 1 := fun h => ht (abs_le.mp h)
      simp only [M, hnot, ↓reduceIte]
  have hpart1 : ∫ t in Set.Icc (-1 : ℝ) 1, 8 / (c + |t|) ≤ 16 * Real.log (2 / c) := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]
    have hcont_all : Continuous (fun t : ℝ => 8 / (c + |t|)) :=
      continuous_const.div (continuous_const.add continuous_abs) fun t =>
        (add_pos_of_pos_of_nonneg hc (abs_nonneg t)).ne'
    have hsplit0 : ∫ t in (-1 : ℝ)..1, 8 / (c + |t|) =
        (∫ t in (-1 : ℝ)..0, 8 / (c + |t|)) + ∫ t in (0 : ℝ)..1, 8 / (c + |t|) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hcont_all.intervalIntegrable (-1) 0)
        (hcont_all.intervalIntegrable 0 1)).symm
    have hsymm : ∫ t in (-1 : ℝ)..0, 8 / (c + |t|) = ∫ t in (0 : ℝ)..1, 8 / (c + |t|) := by
      have := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := 1) (f := fun t => 8 / (c + |t|))
      simpa [abs_neg] using this.symm
    have h01 : ∫ t in (0 : ℝ)..1, 8 / (c + |t|) = 8 * (Real.log (c + 1) - Real.log c) := by
      have hcongr : ∫ t in (0 : ℝ)..1, 8 / (c + |t|) = ∫ t in (0 : ℝ)..1, 8 / (c + t) := by
        refine intervalIntegral.integral_congr fun t ht => ?_
        rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
        rw [abs_of_nonneg ht.1]
      rw [hcongr]
      have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun x : ℝ => 8 * Real.log (c + x)) (8 / (c + t)) t := by
        intro t ht
        rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
        have hpos : c + t ≠ 0 := ne_of_gt (by linarith [ht.1])
        have h1 : HasDerivAt (fun x : ℝ => c + x) 1 t := (hasDerivAt_id t).const_add c
        have h2 := h1.log hpos
        simpa [div_eq_mul_inv] using h2.const_mul (8 : ℝ)
      have hint : IntervalIntegrable (fun t : ℝ => 8 / (c + t)) volume 0 1 := by
        refine ContinuousOn.intervalIntegrable ?_
        rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
        exact ContinuousOn.div continuousOn_const (continuousOn_const.add continuousOn_id)
          fun t ht => (add_pos_of_pos_of_nonneg hc ht.1).ne'
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
      rw [hftc, add_zero]; ring
    rw [hsplit0, hsymm, h01]
    have hlog_le : Real.log (c + 1) - Real.log c ≤ Real.log (2 / c) := by
      rw [← Real.log_div (by linarith) hc.ne']
      exact Real.log_le_log (by positivity) (div_le_div_of_nonneg_right (by linarith) hc.le)
    linarith
  have hpart2 : ∫ t in (Set.Icc (-1 : ℝ) 1)ᶜ, 14 / t ^ 2 = 28 := by
    have hU : (Set.Icc (-1 : ℝ) 1)ᶜ = Set.Iio (-1) ∪ Set.Ioi 1 := by
      ext t; simp only [Set.mem_compl_iff, Set.mem_Icc, Set.mem_union, Set.mem_Iio, Set.mem_Ioi]
      push Not; constructor
      · intro h; by_cases h1' : -1 ≤ t
        · right; exact h h1'
        · left; linarith
      · rintro (h | h) <;> intro h1' <;> linarith
    have hdisj : Disjoint (Set.Iio (-1 : ℝ)) (Set.Ioi 1) :=
      Set.disjoint_left.mpr fun t h1 h2 => by linarith [Set.mem_Iio.mp h1, Set.mem_Ioi.mp h2]
    rw [hU, setIntegral_union hdisj measurableSet_Ioi
      (hcompl_int.mono_set (by rw [hU]; exact Set.subset_union_left))
      (hcompl_int.mono_set (by rw [hU]; exact Set.subset_union_right))]
    have hIoi : ∫ t in Set.Ioi (1 : ℝ), 14 / t ^ 2 = 14 := by
      have hcongr : ∫ t in Set.Ioi (1 : ℝ), 14 / t ^ 2 =
          (14 : ℝ) * ∫ t in Set.Ioi (1 : ℝ), t ^ (-2 : ℝ) := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
        have ht0 : 0 < t := lt_trans zero_lt_one ht
        rw [Real.rpow_neg ht0.le, Real.rpow_ofNat, div_eq_mul_inv]
      rw [hcongr, integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) (by norm_num : (0 : ℝ) < 1)]
      norm_num
    have hIio : ∫ t in Set.Iio (-1 : ℝ), 14 / t ^ 2 = 14 := by
      have hneg := (Measure.measurePreserving_neg volume).setIntegral_preimage_emb
        (MeasurableEquiv.neg ℝ).measurableEmbedding (fun t : ℝ => 14 / t ^ 2) (Set.Ioi (1 : ℝ))
      rw [hpre_neg_Ioi] at hneg
      have hneg' : ∫ t in Set.Iio (-1 : ℝ), 14 / t ^ 2 = ∫ y in Set.Ioi (1 : ℝ), 14 / y ^ 2 := by
        simpa [neg_sq] using hneg
      rw [hneg', hIoi]
    linarith
  linarith

end MellinCubicTwist

end

end Conjectures.Goldbach.PostgrhPolyaVinogradovBurgessShortChars
