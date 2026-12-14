import Conjectures.Goldbach.Huxley2003GaussCircleAndDirichletDivisor131over416.Core

/-!
Unconditional elimination of all lower and middle blocks via second- and third-derivative
van der Corput estimates, and sharp reduction of the verbatim frozen Huxley (2003)
Gauss circle and Dirichlet divisor target to the narrow top-band bilinear exponential-sum
hypotheses (`HuxleyCircleTopBandBilinear` and `HuxleyHyperbolaTopBandBilinear`).

Unconditional regimes proved here (complete proofs):
1. Circle arc blocks with `a ≤ N ^ (601 / 1248)` satisfy the `O (N ^ (131 / 416))` bound.
2. Circle arc low-frequency modes `n ≤ a ^ (-2) * N ^ (235 / 208)` satisfy `O (N ^ (131 / 416))`.
3. Hyperbola blocks with `a ≤ N ^ (167 / 416)` satisfy `O (N ^ (131 / 416))` via
   Weyl-differenced third-derivative estimates.
4. Hyperbola low-frequency modes `n ≤ a * N ^ (-77 / 208)` satisfy `O (N ^ (131 / 416))`.
-/

noncomputable section

open Finset
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems
open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

namespace Huxley2003GaussCircleAndDirichletDivisor131over416

section Helpers

private lemma norm_e (α : ℝ) : ‖e α‖ = 1 := by
  have h : 2 * (Real.pi : ℂ) * (α : ℂ) * Complex.I = ((2 * Real.pi * α : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  unfold e
  rw [h, Complex.norm_exp_ofReal_mul_I]

private lemma star_e (α : ℝ) : star (e α) = e (-α) := by
  unfold e
  change starRingEnd ℂ (Complex.exp (2 * Real.pi * (α : ℂ) * Complex.I)) =
    Complex.exp (2 * Real.pi * ((-α : ℝ) : ℂ) * Complex.I)
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]
  ring

private lemma sqrt_add_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.sqrt (x + y) ≤ Real.sqrt x + Real.sqrt y := by
  rw [Real.sqrt_le_left (add_nonneg (Real.sqrt_nonneg x) (Real.sqrt_nonneg y))]
  have hsq : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx
  have hsq' : Real.sqrt y ^ 2 = y := Real.sq_sqrt hy
  nlinarith [Real.sqrt_nonneg x, Real.sqrt_nonneg y]

private lemma floor_ge_half {x : ℝ} (hx : 1 ≤ x) : x / 2 ≤ (⌊x⌋₊ : ℝ) := by
  by_cases hx2 : x < 2
  · have h1 : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx)
    have h1r : (1 : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast h1
    linarith
  · have h2 : 2 ≤ x := not_lt.mp hx2
    have hlt := Nat.lt_floor_add_one x
    linarith

private lemma ceil_add_one_le_three_mul {x : ℝ} (hx : 1 ≤ x) :
    ((⌈x⌉₊ + 1 : ℕ) : ℝ) ≤ 3 * x := by
  have hlt := Nat.ceil_lt_add_one (by linarith : 0 ≤ x)
  push_cast
  linarith

private lemma rpow_131_mul_log_le_huxleyBound {Λ : ℝ} (hΛ : 0 ≤ Λ) {N : ℕ} (hN : 2 ≤ N) :
    (N : ℝ) ^ ((131 : ℝ) / 416) * Real.log (N : ℝ) ≤
      (Real.log 2) ^ (-Λ) * huxleyBound (Λ + 1) N := by
  have hlogN : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  rw [huxleyBound_add_one Λ N hN]
  calc (N : ℝ) ^ ((131 : ℝ) / 416) * Real.log (N : ℝ)
      ≤ ((Real.log 2) ^ (-Λ) * huxleyBound Λ N) * Real.log (N : ℝ) :=
        mul_le_mul_of_nonneg_right (rpow_131_le_huxleyBound hΛ hN) hlogN
    _ = (Real.log 2) ^ (-Λ) * (huxleyBound Λ N * Real.log (N : ℝ)) := by ring

private lemma natLog_K_sq_add_one_le {N a : ℕ} (hN : 2 ≤ N) (haN : a ≤ N)
    (hbig : (N : ℝ) ^ ((131 : ℝ) / 416) < (a : ℝ)) :
    (Nat.log 2 ((⌈(a : ℝ) / (N : ℝ) ^ ((131 : ℝ) / 416)⌉₊ + 1) ^ 2) : ℝ) + 1 ≤
      (7 / Real.log 2) * Real.log (N : ℝ) := by
  let K : ℕ := ⌈(a : ℝ) / (N : ℝ) ^ ((131 : ℝ) / 416)⌉₊ + 1
  have hBpos : 0 < (N : ℝ) ^ ((131 : ℝ) / 416) := Real.rpow_pos_of_pos (by positivity) _
  have hB1 : 1 ≤ (N : ℝ) ^ ((131 : ℝ) / 416) :=
    Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ N)) (by norm_num)
  have hdiv1 : 1 ≤ (a : ℝ) / (N : ℝ) ^ ((131 : ℝ) / 416) := (one_le_div hBpos).mpr hbig.le
  have hK3a : (K : ℝ) ≤ 3 * (a : ℝ) / (N : ℝ) ^ ((131 : ℝ) / 416) := by
    have h := ceil_add_one_le_three_mul hdiv1
    dsimp [K]
    linarith [show 3 * ((a : ℝ) / (N : ℝ) ^ ((131 : ℝ) / 416)) =
      3 * (a : ℝ) / (N : ℝ) ^ ((131 : ℝ) / 416) by ring]
  have hK3N : (K : ℝ) ≤ 3 * (N : ℝ) := by
    have h1 : 3 * (a : ℝ) / (N : ℝ) ^ ((131 : ℝ) / 416) ≤ 3 * (a : ℝ) :=
      div_le_self (by positivity) hB1
    have h2 : (a : ℝ) ≤ N := by exact_mod_cast haN
    linarith
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hK2_N6 : K ^ 2 ≤ N ^ 6 := by
    have h1 : ((K ^ 2 : ℕ) : ℝ) ≤ (3 * (N : ℝ)) ^ 2 := by
      push_cast
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) hK3N 2
    have h3 : (9 : ℝ) ≤ (N : ℝ) ^ 4 := by
      have h16 : (16 : ℝ) ≤ (N : ℝ) ^ 4 := by
        calc (16 : ℝ) = 2 ^ 4 := by norm_num
          _ ≤ (N : ℝ) ^ 4 := pow_le_pow_left₀ (by norm_num) hN2 4
      linarith
    have h4 : (3 * (N : ℝ)) ^ 2 ≤ (N : ℝ) ^ 6 := by nlinarith
    exact_mod_cast (h1.trans h4)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogN1 : 1 ≤ Real.log (N : ℝ) / Real.log 2 := by
    rw [le_div_iff₀ hlog2, one_mul]
    exact Real.log_le_log (by norm_num) hN2
  have hnat : (Nat.log 2 (K ^ 2) : ℝ) ≤ (Nat.log 2 (N ^ 6) : ℝ) := by
    exact_mod_cast Nat.log_mono_right hK2_N6
  have hlogb := Real.natLog_le_logb (N ^ 6) 2
  rw [Real.logb] at hlogb
  have hlog6 : Real.log ((N ^ 6 : ℕ) : ℝ) = 6 * Real.log (N : ℝ) := by
    push_cast
    rw [Real.log_pow]
    norm_num
  rw [hlog6] at hlogb
  have h7 : (Nat.log 2 (K ^ 2) : ℝ) + 1 ≤
      6 * Real.log (N : ℝ) / Real.log 2 + Real.log (N : ℝ) / Real.log 2 := by
    linarith [hnat, hlogb, hlogN1]
  refine h7.trans_eq ?_
  field_simp [hlog2.ne']
  ring

end Helpers

section CircleSecondDeriv

/-- Second-derivative van der Corput bound on a dyadic block of the circle arc. -/
theorem norm_circle_expSum_vdc2 {N a b n : ℕ} (hN : 2 ≤ N) (ha : 1 ≤ a) (hab : a ≤ b)
    (hb2a : b ≤ 2 * a) (hb : b ≤ circleCut N) (hn : 1 ≤ n) :
    ‖∑ m ∈ Finset.Icc a b, e ((n : ℝ) * circlePhase N m)‖ ≤
      360 * ((a : ℝ) * Real.sqrt (n : ℝ) * (N : ℝ) ^ (-(1 : ℝ) / 4) +
        (N : ℝ) ^ ((1 : ℝ) / 4) / Real.sqrt (n : ℝ)) := by
  have hx : (0 : ℝ) < N := by positivity
  have hn0 : (0 : ℝ) < n := by positivity
  have hNx : (b : ℝ) ≤ Real.sqrt ((N : ℝ) / 2) := by
    exact (by exact_mod_cast hb : (b : ℝ) ≤ circleCut N).trans (Nat.floor_le (Real.sqrt_nonneg _))
  let r : ℝ := Real.sqrt (N : ℝ)
  let f : ℝ → ℝ := fun t => (n : ℝ) * circleArc (N : ℝ) t
  let d : ℝ → ℝ := fun t => (n : ℝ) * (-t / circleArc (N : ℝ) t)
  let j : ℝ → ℝ := fun t => (n : ℝ) * (-(N : ℝ) / (circleArc (N : ℝ) t) ^ 3)
  have hr : 0 < r := Real.sqrt_pos.mpr hx
  have hr2 : r ^ 2 = (N : ℝ) := Real.sq_sqrt hx.le
  have ht2 (t : ℝ) (ht : t ∈ Set.Icc (((a - 1 : ℕ) : ℝ)) (b : ℝ)) : t ^ 2 ≤ (N : ℝ) / 2 :=
    (pow_le_pow_left₀ (le_trans (Nat.cast_nonneg _) ht.1) (ht.2.trans hNx) 2).trans_eq
      (Real.sq_sqrt (by positivity))
  have harg (t : ℝ) (ht : t ∈ Set.Icc (((a - 1 : ℕ) : ℝ)) (b : ℝ)) : 0 < (N : ℝ) - t ^ 2 := by
    linarith [ht2 t ht]
  have hf : ∀ t ∈ Set.Icc (((a - 1 : ℕ) : ℝ)) (b : ℝ), HasDerivAt f (d t) t := fun t ht =>
    (circleArc_hasDerivAt (sub_pos.mp (harg t ht))).const_mul (n : ℝ)
  have hd : ∀ t ∈ Set.Icc (((a - 1 : ℕ) : ℝ)) (b : ℝ), HasDerivAt d (j t) t := fun t ht =>
    (circleArc_deriv_hasDerivAt (sub_pos.mp (harg t ht))).const_mul (n : ℝ)
  have hj : ContinuousOn j (Set.Icc (((a - 1 : ℕ) : ℝ)) (b : ℝ)) := by
    refine ContinuousOn.mul continuousOn_const ?_
    refine continuousOn_const.div ?_ (fun t ht => pow_ne_zero 3 (Real.sqrt_pos.mpr (harg t ht)).ne')
    exact (Real.continuous_sqrt.comp (continuous_const.sub (continuous_id.pow 2))).continuousOn.pow 3
  have bounds : ∀ t ∈ Set.Icc (((a - 1 : ℕ) : ℝ)) (b : ℝ),
      (n : ℝ) / r ≤ |j t| ∧ |j t| ≤ 8 * ((n : ℝ) / r) := fun t ht => by
    let s : ℝ := circleArc (N : ℝ) t
    have hs : 0 < s := Real.sqrt_pos.mpr (harg t ht)
    have hs2 : s ^ 2 = (N : ℝ) - t ^ 2 := Real.sq_sqrt (harg t ht).le
    have hsr : s ≤ r := Real.sqrt_le_sqrt (by linarith [sq_nonneg t])
    have hrs : r ≤ 2 * s := by nlinarith [ht2 t ht, hr2, hs2, sq_nonneg (r - 2 * s)]
    have h1 : s ^ 3 ≤ (N : ℝ) * r := (pow_le_pow_left₀ hs.le hsr 3).trans_eq (by rw [← hr2]; ring)
    have h2 : (N : ℝ) * r ≤ 8 * s ^ 3 := by
      calc (N : ℝ) * r = r ^ 3 := by rw [← hr2]; ring
        _ ≤ (2 * s) ^ 3 := pow_le_pow_left₀ hr.le hrs 3
        _ = 8 * s ^ 3 := by ring
    have hj_neg : j t = -((n : ℝ) * (N : ℝ) / s ^ 3) := by dsimp [j, s]; ring
    rw [hj_neg, abs_neg, abs_of_pos (by positivity)]
    constructor
    · rw [div_le_div_iff₀ hr (pow_pos hs 3)]
      nlinarith [hn0]
    · rw [← mul_div_assoc, div_le_div_iff₀ (pow_pos hs 3) hr]
      nlinarith [hn0]
  have hab' : (a - 1) + 1 ≤ b := by omega
  have H := vanDerCorput_second_deriv (a := a - 1) (b := b) hab' (div_pos hn0 hr)
    (by norm_num : (1 : ℝ) ≤ 8) hf hd hj bounds
  have hIoc : Finset.Ioc (a - 1) b = Finset.Icc a b := by
    rw [← Finset.Icc_add_one_left_eq_Ioc, Nat.sub_add_cancel ha]
  have he_eq : ∑ m ∈ Finset.Ioc (a - 1) b, Complex.exp (2 * Real.pi * (f (m : ℝ) : ℂ) * Complex.I) =
      ∑ m ∈ Finset.Icc a b, e ((n : ℝ) * circlePhase N m) := by
    rw [hIoc]
    rfl
  rw [← he_eq]
  have hba : (b : ℝ) - ((a - 1 : ℕ) : ℝ) ≤ 2 * (a : ℝ) := by
    rw [Nat.cast_sub ha]
    push_cast
    have hba' : (b : ℝ) ≤ 2 * (a : ℝ) := by exact_mod_cast hb2a
    have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast ha
    linarith
  have hlam1 : ((n : ℝ) / r) ^ (1 / 2 : ℝ) = Real.sqrt (n : ℝ) * (N : ℝ) ^ (-(1 : ℝ) / 4) := by
    rw [Real.sqrt_eq_rpow]
    dsimp [r]
    rw [Real.sqrt_eq_rpow, div_eq_mul_inv, Real.mul_rpow hn0.le (by positivity),
      ← Real.rpow_neg hx.le, ← Real.rpow_mul hx.le]
    norm_num
  have hlam2 : ((n : ℝ) / r) ^ (-(1 / 2 : ℝ)) = (N : ℝ) ^ ((1 : ℝ) / 4) / Real.sqrt (n : ℝ) := by
    rw [Real.rpow_neg (div_pos hn0 hr).le, hlam1, mul_inv, ← Real.rpow_neg hx.le,
      show -(-(1 : ℝ) / 4) = (1 : ℝ) / 4 by norm_num, mul_comm, ← div_eq_mul_inv]
  refine H.trans ?_
  rw [show (20 : ℝ) * 8 + 20 = 180 by norm_num]
  have hsub1 : 180 * (((b : ℝ) - ((a - 1 : ℕ) : ℝ)) * ((n : ℝ) / r) ^ (1 / 2 : ℝ) +
      ((n : ℝ) / r) ^ (-(1 / 2 : ℝ))) ≤
      180 * (2 * (a : ℝ) * ((n : ℝ) / r) ^ (1 / 2 : ℝ) + ((n : ℝ) / r) ^ (-(1 / 2 : ℝ))) := by
    gcongr
  refine hsub1.trans ?_
  rw [hlam1, hlam2]
  have hnn1 : 0 ≤ (a : ℝ) * Real.sqrt (n : ℝ) * (N : ℝ) ^ (-(1 : ℝ) / 4) := by positivity
  have hnn2 : 0 ≤ (N : ℝ) ^ ((1 : ℝ) / 4) / Real.sqrt (n : ℝ) := by positivity
  linarith

private lemma abs_circle_sawSum_block_le_vdc2 {N a b : ℕ} (hN : 2 ≤ N) (ha : 1 ≤ a) (hab : a ≤ b)
    (hb2a : b ≤ 2 * a) (hb : b ≤ circleCut N) :
    |∑ m ∈ Finset.Icc a b, saw (circlePhase N m)| ≤
      (2 * (1 / Real.pi ^ 2 + 1 / 2) + (360 / Real.pi) * 11) *
        ((a : ℝ) * (N : ℝ) ^ (-(1 : ℝ) / 6) + (N : ℝ) ^ ((1 : ℝ) / 4)) := by
  have hx : (0 : ℝ) < N := by positivity
  have hx1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  let v : ℝ := (N : ℝ) ^ ((1 : ℝ) / 6)
  have hv1 : 1 ≤ v := Real.one_le_rpow hx1 (by norm_num)
  let K : ℕ := ⌈v⌉₊ + 1
  have hK2 : 2 ≤ K := by
    have h := Nat.one_le_ceil_iff.mpr (by linarith : 0 < v)
    dsimp [K]
    omega
  have hKpos : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hvK : v ≤ (K : ℝ) := by
    dsimp [K]
    push_cast
    linarith [Nat.le_ceil v]
  have hKv : (K : ℝ) ≤ 3 * v := ceil_add_one_le_three_mul hv1
  have hsK : Real.sqrt (K : ℝ) ≤ 2 * (N : ℝ) ^ ((1 : ℝ) / 12) := by
    have hsq : Real.sqrt (K : ℝ) ^ 2 ≤ (2 * (N : ℝ) ^ ((1 : ℝ) / 12)) ^ 2 := by
      rw [Real.sq_sqrt hKpos.le, mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ ((1 : ℝ) / 12)) 2,
        ← Real.rpow_mul hx.le]
      norm_num
      change (K : ℝ) ≤ 4 * v
      linarith
    have h1 : 0 ≤ Real.sqrt (K : ℝ) := Real.sqrt_nonneg _
    have h2 : 0 ≤ 2 * (N : ℝ) ^ ((1 : ℝ) / 12) := by positivity
    nlinarith
  have hcard : ((Finset.Icc a b).card : ℝ) ≤ 2 * (a : ℝ) := by
    have hc : (Finset.Icc a b).card ≤ 2 * a := by
      simp only [Nat.card_Icc]
      omega
    exact_mod_cast hc
  have hK_inv : 1 / (K : ℝ) ≤ (N : ℝ) ^ (-(1 : ℝ) / 6) := by
    have hrw : -(1 : ℝ) / 6 = -((1 : ℝ) / 6) := by ring
    rw [hrw, Real.rpow_neg hx.le, one_div]
    exact inv_anti₀ (by linarith) hvK
  have hfirst : ((Finset.Icc a b).card : ℝ) / (K : ℝ) * (1 / Real.pi ^ 2 + 1 / 2) ≤
      2 * (1 / Real.pi ^ 2 + 1 / 2) * ((a : ℝ) * (N : ℝ) ^ (-(1 : ℝ) / 6)) := by
    calc ((Finset.Icc a b).card : ℝ) / (K : ℝ) * (1 / Real.pi ^ 2 + 1 / 2)
        = ((Finset.Icc a b).card : ℝ) * (1 / (K : ℝ)) * (1 / Real.pi ^ 2 + 1 / 2) := by ring
      _ ≤ (2 * (a : ℝ)) * (N : ℝ) ^ (-(1 : ℝ) / 6) * (1 / Real.pi ^ 2 + 1 / 2) := by
          gcongr
      _ = 2 * (1 / Real.pi ^ 2 + 1 / 2) * ((a : ℝ) * (N : ℝ) ^ (-(1 : ℝ) / 6)) := by ring
  let w : ℕ → ℝ := fun n => min (1 / (n : ℝ)) ((K : ℝ) / (n : ℝ) ^ 2)
  have hw0 (n : ℕ) : 0 ≤ w n := le_min (by positivity) (by positivity)
  have hsum_step : ∑ n ∈ Finset.Icc 1 (K ^ 2),
      w n * ‖∑ m ∈ Finset.Icc a b, e ((n : ℝ) * circlePhase N m)‖ ≤
      360 * ((a : ℝ) * (N : ℝ) ^ (-(1 : ℝ) / 4) * (4 * Real.sqrt (K : ℝ)) +
        (N : ℝ) ^ ((1 : ℝ) / 4) * 3) := by
    calc ∑ n ∈ Finset.Icc 1 (K ^ 2), w n * ‖∑ m ∈ Finset.Icc a b, e ((n : ℝ) * circlePhase N m)‖
        ≤ ∑ n ∈ Finset.Icc 1 (K ^ 2),
            w n * (360 * ((a : ℝ) * Real.sqrt (n : ℝ) * (N : ℝ) ^ (-(1 : ℝ) / 4) +
              (N : ℝ) ^ ((1 : ℝ) / 4) / Real.sqrt (n : ℝ))) := by
          refine Finset.sum_le_sum fun n hn => ?_
          exact mul_le_mul_of_nonneg_left
            (norm_circle_expSum_vdc2 hN ha hab hb2a hb (Finset.mem_Icc.mp hn).1) (hw0 n)
      _ = ∑ n ∈ Finset.Icc 1 (K ^ 2),
            (360 * (a : ℝ) * (N : ℝ) ^ (-(1 : ℝ) / 4) * (w n * Real.sqrt (n : ℝ)) +
              360 * (N : ℝ) ^ ((1 : ℝ) / 4) * (w n * (1 / Real.sqrt (n : ℝ)))) := by
          refine Finset.sum_congr rfl fun n _ => by ring
      _ = 360 * ((a : ℝ) * (N : ℝ) ^ (-(1 : ℝ) / 4) *
            ∑ n ∈ Finset.Icc 1 (K ^ 2), w n * Real.sqrt (n : ℝ) +
          (N : ℝ) ^ ((1 : ℝ) / 4) *
            ∑ n ∈ Finset.Icc 1 (K ^ 2), w n * (1 / Real.sqrt (n : ℝ))) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          ring
      _ ≤ 360 * ((a : ℝ) * (N : ℝ) ^ (-(1 : ℝ) / 4) * (4 * Real.sqrt (K : ℝ)) +
            (N : ℝ) ^ ((1 : ℝ) / 4) * 3) := by
          gcongr
          · exact sum_weight_mul_sqrt_le K (by omega)
          · exact sum_weight_div_sqrt_le K (by omega)
  have hprod : (N : ℝ) ^ (-(1 : ℝ) / 4) * Real.sqrt (K : ℝ) ≤ 2 * (N : ℝ) ^ (-(1 : ℝ) / 6) := by
    calc (N : ℝ) ^ (-(1 : ℝ) / 4) * Real.sqrt (K : ℝ)
        ≤ (N : ℝ) ^ (-(1 : ℝ) / 4) * (2 * (N : ℝ) ^ ((1 : ℝ) / 12)) := by gcongr
      _ = 2 * ((N : ℝ) ^ (-(1 : ℝ) / 4) * (N : ℝ) ^ ((1 : ℝ) / 12)) := by ring
      _ = 2 * (N : ℝ) ^ (-(1 : ℝ) / 6) := by
          rw [← Real.rpow_add hx]
          congr 2
          norm_num
  have hsecond : (1 / Real.pi) * ∑ n ∈ Finset.Icc 1 (K ^ 2),
      w n * ‖∑ m ∈ Finset.Icc a b, e ((n : ℝ) * circlePhase N m)‖ ≤
      (360 / Real.pi) * 11 * ((a : ℝ) * (N : ℝ) ^ (-(1 : ℝ) / 6) + (N : ℝ) ^ ((1 : ℝ) / 4)) := by
    have hpi : 0 ≤ (1 / Real.pi : ℝ) := by positivity
    have h8 : (a : ℝ) * (N : ℝ) ^ (-(1 : ℝ) / 4) * (4 * Real.sqrt (K : ℝ)) ≤
        8 * ((a : ℝ) * (N : ℝ) ^ (-(1 : ℝ) / 6)) := by
      calc (a : ℝ) * (N : ℝ) ^ (-(1 : ℝ) / 4) * (4 * Real.sqrt (K : ℝ))
          = 4 * (a : ℝ) * ((N : ℝ) ^ (-(1 : ℝ) / 4) * Real.sqrt (K : ℝ)) := by ring
        _ ≤ 4 * (a : ℝ) * (2 * (N : ℝ) ^ (-(1 : ℝ) / 6)) := by gcongr
        _ = 8 * ((a : ℝ) * (N : ℝ) ^ (-(1 : ℝ) / 6)) := by ring
    have h11 : 360 * ((a : ℝ) * (N : ℝ) ^ (-(1 : ℝ) / 4) * (4 * Real.sqrt (K : ℝ)) +
        (N : ℝ) ^ ((1 : ℝ) / 4) * 3) ≤
        360 * (11 * ((a : ℝ) * (N : ℝ) ^ (-(1 : ℝ) / 6) + (N : ℝ) ^ ((1 : ℝ) / 4))) := by
      have ha_nn : 0 ≤ (a : ℝ) * (N : ℝ) ^ (-(1 : ℝ) / 6) := by positivity
      have hN_nn : 0 ≤ (N : ℝ) ^ ((1 : ℝ) / 4) := by positivity
      linarith
    calc (1 / Real.pi) * ∑ n ∈ Finset.Icc 1 (K ^ 2),
          w n * ‖∑ m ∈ Finset.Icc a b, e ((n : ℝ) * circlePhase N m)‖
        ≤ (1 / Real.pi) * (360 * (11 * ((a : ℝ) * (N : ℝ) ^ (-(1 : ℝ) / 6) + (N : ℝ) ^ ((1 : ℝ) / 4)))) :=
          mul_le_mul_of_nonneg_left (hsum_step.trans h11) hpi
      _ = (360 / Real.pi) * 11 * ((a : ℝ) * (N : ℝ) ^ (-(1 : ℝ) / 6) + (N : ℝ) ^ ((1 : ℝ) / 4)) := by
          ring
  have hsaw := abs_sum_saw_Icc_le_of_K (circlePhase N) a b K hK2
  have hp_pos : 0 ≤ 2 * (1 / Real.pi ^ 2 + 1 / 2) := by positivity
  have hN4 : 0 ≤ (N : ℝ) ^ ((1 : ℝ) / 4) := by positivity
  calc |∑ m ∈ Finset.Icc a b, saw (circlePhase N m)|
      ≤ ((Finset.Icc a b).card : ℝ) / (K : ℝ) * (1 / Real.pi ^ 2 + 1 / 2) +
          (1 / Real.pi) * ∑ n ∈ Finset.Icc 1 (K ^ 2),
            w n * ‖∑ m ∈ Finset.Icc a b, e ((n : ℝ) * circlePhase N m)‖ := hsaw
    _ ≤ 2 * (1 / Real.pi ^ 2 + 1 / 2) * ((a : ℝ) * (N : ℝ) ^ (-(1 : ℝ) / 6)) +
          (360 / Real.pi) * 11 * ((a : ℝ) * (N : ℝ) ^ (-(1 : ℝ) / 6) + (N : ℝ) ^ ((1 : ℝ) / 4)) := add_le_add hfirst hsecond
    _ ≤ (2 * (1 / Real.pi ^ 2 + 1 / 2) + (360 / Real.pi) * 11) *
          ((a : ℝ) * (N : ℝ) ^ (-(1 : ℝ) / 6) + (N : ℝ) ^ ((1 : ℝ) / 4)) := by
        nlinarith

/-- Unconditional elimination of all circle-arc dyadic blocks with `a ≤ N ^ (601 / 1248)`. -/
theorem abs_circle_sawSum_block_le_of_le_601over1248 :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N → ∀ a b : ℕ, 1 ≤ a → a ≤ b → b ≤ 2 * a →
      b ≤ circleCut N → (a : ℝ) ≤ (N : ℝ) ^ ((601 : ℝ) / 1248) →
      |∑ m ∈ Finset.Icc a b, saw (circlePhase N m)| ≤ C * (N : ℝ) ^ ((131 : ℝ) / 416) := by
  let C₀ : ℝ := 2 * (1 / Real.pi ^ 2 + 1 / 2) + (360 / Real.pi) * 11
  refine ⟨2 * C₀, by dsimp [C₀]; positivity, fun N hN a b ha hab hb2a hb ha_le => ?_⟩
  have hx : (0 : ℝ) < N := by positivity
  have hx1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have h1 : (a : ℝ) * (N : ℝ) ^ (-(1 : ℝ) / 6) ≤ (N : ℝ) ^ ((131 : ℝ) / 416) := by
    calc (a : ℝ) * (N : ℝ) ^ (-(1 : ℝ) / 6)
        ≤ (N : ℝ) ^ ((601 : ℝ) / 1248) * (N : ℝ) ^ (-(1 : ℝ) / 6) := by gcongr
      _ = (N : ℝ) ^ ((131 : ℝ) / 416) := by
          rw [← Real.rpow_add hx]
          congr 1
          norm_num
  have h2 : (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (N : ℝ) ^ ((131 : ℝ) / 416) :=
    Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
  have hC₀ : 0 ≤ C₀ := by dsimp [C₀]; positivity
  calc |∑ m ∈ Finset.Icc a b, saw (circlePhase N m)|
      ≤ C₀ * ((a : ℝ) * (N : ℝ) ^ (-(1 : ℝ) / 6) + (N : ℝ) ^ ((1 : ℝ) / 4)) :=
        abs_circle_sawSum_block_le_vdc2 hN ha hab hb2a hb
    _ ≤ C₀ * ((N : ℝ) ^ ((131 : ℝ) / 416) + (N : ℝ) ^ ((131 : ℝ) / 416)) := by
        exact mul_le_mul_of_nonneg_left (add_le_add h1 h2) hC₀
    _ = (2 * C₀) * (N : ℝ) ^ ((131 : ℝ) / 416) := by ring

/-- Low-frequency circle-arc exponential sums satisfy `O (N ^ (131 / 416))` directly from
van der Corput's second-derivative test. -/
theorem norm_circle_expSum_le_of_lowFreq {N a b n : ℕ} (hN : 2 ≤ N) (ha : 1 ≤ a) (hab : a ≤ b)
    (hb2a : b ≤ 2 * a) (hb : b ≤ circleCut N) (hn : 1 ≤ n)
    (hn_low : (n : ℝ) ≤ (a : ℝ) ^ (-2 : ℝ) * (N : ℝ) ^ ((235 : ℝ) / 208)) :
    ‖∑ m ∈ Finset.Icc a b, e ((n : ℝ) * circlePhase N m)‖ ≤
      720 * (N : ℝ) ^ ((131 : ℝ) / 416) := by
  have hx : (0 : ℝ) < N := by positivity
  have hx1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have ha0 : (0 : ℝ) < a := by positivity
  have hsqrt_n : Real.sqrt (n : ℝ) ≤ (a : ℝ) ^ (-1 : ℝ) * (N : ℝ) ^ ((235 : ℝ) / 416) := by
    rw [Real.sqrt_eq_rpow]
    calc (n : ℝ) ^ ((1 : ℝ) / 2)
        ≤ ((a : ℝ) ^ (-2 : ℝ) * (N : ℝ) ^ ((235 : ℝ) / 208)) ^ ((1 : ℝ) / 2) :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) hn_low (by norm_num)
      _ = ((a : ℝ) ^ (-2 : ℝ)) ^ ((1 : ℝ) / 2) * ((N : ℝ) ^ ((235 : ℝ) / 208)) ^ ((1 : ℝ) / 2) :=
          Real.mul_rpow (by positivity) (by positivity)
      _ = (a : ℝ) ^ (-1 : ℝ) * (N : ℝ) ^ ((235 : ℝ) / 416) := by
          rw [← Real.rpow_mul ha0.le, ← Real.rpow_mul hx.le]
          norm_num
  have h1 : (a : ℝ) * Real.sqrt (n : ℝ) * (N : ℝ) ^ (-(1 : ℝ) / 4) ≤ (N : ℝ) ^ ((131 : ℝ) / 416) := by
    calc (a : ℝ) * Real.sqrt (n : ℝ) * (N : ℝ) ^ (-(1 : ℝ) / 4)
        ≤ (a : ℝ) * ((a : ℝ) ^ (-1 : ℝ) * (N : ℝ) ^ ((235 : ℝ) / 416)) * (N : ℝ) ^ (-(1 : ℝ) / 4) := by
          gcongr
      _ = ((a : ℝ) * (a : ℝ) ^ (-1 : ℝ)) * ((N : ℝ) ^ ((235 : ℝ) / 416) * (N : ℝ) ^ (-(1 : ℝ) / 4)) := by
          ring
      _ = (N : ℝ) ^ ((131 : ℝ) / 416) := by
          rw [Real.rpow_neg_one, mul_inv_cancel₀ ha0.ne', one_mul, ← Real.rpow_add hx]
          congr 1
          norm_num
  have hsqrt1 : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
    rw [Real.one_le_sqrt]
    exact_mod_cast hn
  have h2 : (N : ℝ) ^ ((1 : ℝ) / 4) / Real.sqrt (n : ℝ) ≤ (N : ℝ) ^ ((131 : ℝ) / 416) := by
    calc (N : ℝ) ^ ((1 : ℝ) / 4) / Real.sqrt (n : ℝ)
        ≤ (N : ℝ) ^ ((1 : ℝ) / 4) / 1 := div_le_div_of_nonneg_left (by positivity) zero_lt_one hsqrt1
      _ = (N : ℝ) ^ ((1 : ℝ) / 4) := div_one _
      _ ≤ (N : ℝ) ^ ((131 : ℝ) / 416) := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
  calc ‖∑ m ∈ Finset.Icc a b, e ((n : ℝ) * circlePhase N m)‖
      ≤ 360 * ((a : ℝ) * Real.sqrt (n : ℝ) * (N : ℝ) ^ (-(1 : ℝ) / 4) +
          (N : ℝ) ^ ((1 : ℝ) / 4) / Real.sqrt (n : ℝ)) :=
        norm_circle_expSum_vdc2 hN ha hab hb2a hb hn
    _ ≤ 360 * ((N : ℝ) ^ ((131 : ℝ) / 416) + (N : ℝ) ^ ((131 : ℝ) / 416)) := by gcongr
    _ = 720 * (N : ℝ) ^ ((131 : ℝ) / 416) := by ring

end CircleSecondDeriv

section HyperbolaSecondAndThirdDeriv

private lemma hasDerivAt_inv_sq {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (fun x : ℝ => -1 / x ^ 2) (2 / t ^ 3) t := by
  have h1 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * t) t := by
    have h := (hasDerivAt_id t).mul (hasDerivAt_id t)
    refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_) |>.congr_deriv ?_
    · simp [sq]
    · simp [id]; ring
  have h2 : HasDerivAt (fun x : ℝ => (x ^ 2)⁻¹) (-(2 * t) / (t ^ 2) ^ 2) t :=
    h1.inv (pow_ne_zero 2 ht)
  have h3 := h2.neg
  refine h3.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_) |>.congr_deriv ?_
  · simp [neg_div]
  · field_simp [ht]

/-- Second-derivative van der Corput bound on a dyadic block of the hyperbola. -/
theorem norm_hyperbola_expSum_vdc2 {N a b n : ℕ} (hN : 2 ≤ N) (ha : 2 ≤ a) (hab : a ≤ b)
    (hb2a : b ≤ 2 * a) (hn : 1 ≤ n) :
    ‖∑ m ∈ Finset.Icc a b, e ((n : ℝ) * hyperbolaPhase N m)‖ ≤
      2600 * (Real.sqrt ((n : ℝ) * (N : ℝ) / (a : ℝ)) +
        (a : ℝ) ^ ((3 : ℝ) / 2) / Real.sqrt ((n : ℝ) * (N : ℝ))) := by
  have hx : (0 : ℝ) < N := by positivity
  have hn0 : (0 : ℝ) < n := by positivity
  have ha0 : (0 : ℝ) < a := by positivity
  let f : ℝ → ℝ := fun t => (n : ℝ) * (N : ℝ) / t
  let d : ℝ → ℝ := fun t => (n : ℝ) * (N : ℝ) * (-1 / t ^ 2)
  let j : ℝ → ℝ := fun t => (n : ℝ) * (N : ℝ) * (2 / t ^ 3)
  have ht_bounds (t : ℝ) (ht : t ∈ Set.Icc (((a - 1 : ℕ) : ℝ)) (b : ℝ)) :
      (a : ℝ) / 2 ≤ t ∧ t ≤ 2 * (a : ℝ) := by
    have ha2 : (2 : ℝ) ≤ a := by exact_mod_cast ha
    have hlo : (a : ℝ) / 2 ≤ ((a - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ a)]
      push_cast
      linarith
    have hhi : (b : ℝ) ≤ 2 * (a : ℝ) := by exact_mod_cast hb2a
    exact ⟨hlo.trans ht.1, ht.2.trans hhi⟩
  have ht_pos (t : ℝ) (ht : t ∈ Set.Icc (((a - 1 : ℕ) : ℝ)) (b : ℝ)) : 0 < t := by
    linarith [(ht_bounds t ht).1]
  have hf : ∀ t ∈ Set.Icc (((a - 1 : ℕ) : ℝ)) (b : ℝ), HasDerivAt f (d t) t := fun t ht => by
    have h := ((hasDerivAt_id t).inv (ht_pos t ht).ne').const_mul ((n : ℝ) * (N : ℝ))
    exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => by simp [f, div_eq_mul_inv])
  have hd : ∀ t ∈ Set.Icc (((a - 1 : ℕ) : ℝ)) (b : ℝ), HasDerivAt d (j t) t := fun t ht =>
    (hasDerivAt_inv_sq (ht_pos t ht).ne').const_mul ((n : ℝ) * (N : ℝ))
  have hj : ContinuousOn j (Set.Icc (((a - 1 : ℕ) : ℝ)) (b : ℝ)) := by
    refine ContinuousOn.mul continuousOn_const ?_
    refine continuousOn_const.div (continuous_id.pow 3).continuousOn ?_
    intro t ht
    exact pow_ne_zero 3 (ht_pos t ht).ne'
  let lam₂ : ℝ := (1 / 4 : ℝ) * (n : ℝ) * (N : ℝ) / (a : ℝ) ^ 3
  have hlam : 0 < lam₂ := by dsimp [lam₂]; positivity
  have bounds : ∀ t ∈ Set.Icc (((a - 1 : ℕ) : ℝ)) (b : ℝ),
      lam₂ ≤ |j t| ∧ |j t| ≤ 64 * lam₂ := fun t ht => by
    obtain ⟨ht1, ht2⟩ := ht_bounds t ht
    have htp := ht_pos t ht
    have ht3_lo : (a : ℝ) ^ 3 / 8 ≤ t ^ 3 := by
      have h := pow_le_pow_left₀ (by positivity) ht1 3
      linarith [show ((a : ℝ) / 2) ^ 3 = (a : ℝ) ^ 3 / 8 by ring]
    have ht3_hi : t ^ 3 ≤ 8 * (a : ℝ) ^ 3 := by
      have h := pow_le_pow_left₀ htp.le ht2 3
      linarith [show (2 * (a : ℝ)) ^ 3 = 8 * (a : ℝ) ^ 3 by ring]
    have hj_pos : 0 < j t := by dsimp [j]; positivity
    rw [abs_of_pos hj_pos]
    have hj_eq : j t = 2 * (n : ℝ) * (N : ℝ) / t ^ 3 := by dsimp [j]; ring
    rw [hj_eq]
    constructor
    · dsimp [lam₂]
      rw [div_le_div_iff₀ (pow_pos ha0 3) (pow_pos htp 3)]
      nlinarith [mul_pos hn0 hx]
    · have hrw : 64 * lam₂ = 16 * (n : ℝ) * (N : ℝ) / (a : ℝ) ^ 3 := by dsimp [lam₂]; ring
      rw [hrw, div_le_div_iff₀ (pow_pos htp 3) (pow_pos ha0 3)]
      nlinarith [mul_pos hn0 hx]
  have hab' : (a - 1) + 1 ≤ b := by omega
  have H := vanDerCorput_second_deriv (a := a - 1) (b := b) hab' hlam
    (by norm_num : (1 : ℝ) ≤ 64) hf hd hj bounds
  have hIoc : Finset.Ioc (a - 1) b = Finset.Icc a b := by
    rw [← Finset.Icc_add_one_left_eq_Ioc, Nat.sub_add_cancel (by omega : 1 ≤ a)]
  have he_eq : ∑ m ∈ Finset.Ioc (a - 1) b, Complex.exp (2 * Real.pi * (f (m : ℝ) : ℂ) * Complex.I) =
      ∑ m ∈ Finset.Icc a b, e ((n : ℝ) * hyperbolaPhase N m) := by
    rw [hIoc]
    refine Finset.sum_congr rfl fun m _ => ?_
    unfold e hyperbolaPhase
    dsimp [f]
    ring_nf
  rw [← he_eq]
  refine H.trans ?_
  rw [show (20 : ℝ) * 64 + 20 = 1300 by norm_num]
  have hba : (b : ℝ) - ((a - 1 : ℕ) : ℝ) ≤ 2 * (a : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ a)]
    push_cast
    have hba' : (b : ℝ) ≤ 2 * (a : ℝ) := by exact_mod_cast hb2a
    have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast (by omega : 1 ≤ a)
    linarith
  have hlam1 : lam₂ ^ (1 / 2 : ℝ) =
      (1 / 2 : ℝ) * Real.sqrt ((n : ℝ) * (N : ℝ)) / ((a : ℝ) * Real.sqrt (a : ℝ)) := by
    rw [← Real.sqrt_eq_rpow]
    dsimp [lam₂]
    have hrw : (1 / 4 : ℝ) * (n : ℝ) * (N : ℝ) / (a : ℝ) ^ 3 =
        ((n : ℝ) * (N : ℝ)) / (4 * (a : ℝ) ^ 3) := by ring
    rw [hrw, Real.sqrt_div (by positivity)]
    have hden : Real.sqrt (4 * (a : ℝ) ^ 3) = 2 * ((a : ℝ) * Real.sqrt (a : ℝ)) := by
      have h4 : (4 : ℝ) * (a : ℝ) ^ 3 = (2 * (a : ℝ)) ^ 2 * (a : ℝ) := by ring
      rw [h4, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
      ring
    rw [hden]
    ring
  have hlam2 : lam₂ ^ (-(1 / 2 : ℝ)) =
      2 * ((a : ℝ) * Real.sqrt (a : ℝ)) / Real.sqrt ((n : ℝ) * (N : ℝ)) := by
    rw [Real.rpow_neg hlam.le, hlam1, one_div, inv_div]
    ring
  have hterm1 : ((b : ℝ) - ((a - 1 : ℕ) : ℝ)) * lam₂ ^ (1 / 2 : ℝ) ≤
      Real.sqrt ((n : ℝ) * (N : ℝ) / (a : ℝ)) := by
    calc ((b : ℝ) - ((a - 1 : ℕ) : ℝ)) * lam₂ ^ (1 / 2 : ℝ)
        ≤ (2 * (a : ℝ)) * lam₂ ^ (1 / 2 : ℝ) := by gcongr
      _ = Real.sqrt ((n : ℝ) * (N : ℝ)) / Real.sqrt (a : ℝ) := by
          rw [hlam1]
          field_simp [ha0.ne']
      _ = Real.sqrt ((n : ℝ) * (N : ℝ) / (a : ℝ)) := (Real.sqrt_div (by positivity) (a : ℝ)).symm
  have hterm2 : lam₂ ^ (-(1 / 2 : ℝ)) =
      2 * ((a : ℝ) ^ ((3 : ℝ) / 2) / Real.sqrt ((n : ℝ) * (N : ℝ))) := by
    rw [hlam2]
    have ha32 : (a : ℝ) ^ ((3 : ℝ) / 2) = (a : ℝ) * Real.sqrt (a : ℝ) := by
      calc (a : ℝ) ^ ((3 : ℝ) / 2) = (a : ℝ) ^ ((1 : ℝ) + (1 : ℝ) / 2) := by norm_num
        _ = (a : ℝ) ^ (1 : ℝ) * (a : ℝ) ^ ((1 : ℝ) / 2) := Real.rpow_add ha0 _ _
        _ = (a : ℝ) * Real.sqrt (a : ℝ) := by rw [Real.rpow_one, Real.sqrt_eq_rpow]
    rw [ha32]
    ring
  have hnn1 : 0 ≤ Real.sqrt ((n : ℝ) * (N : ℝ) / (a : ℝ)) := Real.sqrt_nonneg _
  have hnn2 : 0 ≤ (a : ℝ) ^ ((3 : ℝ) / 2) / Real.sqrt ((n : ℝ) * (N : ℝ)) := by positivity
  linarith

/-- Low-frequency hyperbola exponential sums satisfy `O (N ^ (131 / 416))` directly from
van der Corput's second-derivative test. -/
theorem norm_hyperbola_expSum_le_of_lowFreq {N a b n : ℕ} (hN : 2 ≤ N) (ha : 2 ≤ a) (hab : a ≤ b)
    (hb2a : b ≤ 2 * a) (hb : b ≤ Nat.sqrt N) (hn : 1 ≤ n)
    (hn_low : (n : ℝ) ≤ (a : ℝ) * (N : ℝ) ^ (-(77 : ℝ) / 208)) :
    ‖∑ m ∈ Finset.Icc a b, e ((n : ℝ) * hyperbolaPhase N m)‖ ≤
      5200 * (N : ℝ) ^ ((131 : ℝ) / 416) := by
  have hx : (0 : ℝ) < N := by positivity
  have hx1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have ha0 : (0 : ℝ) < a := by positivity
  have h1 : Real.sqrt ((n : ℝ) * (N : ℝ) / (a : ℝ)) ≤ (N : ℝ) ^ ((131 : ℝ) / 416) := by
    have hrad : (n : ℝ) * (N : ℝ) / (a : ℝ) ≤ (N : ℝ) ^ ((131 : ℝ) / 208) := by
      calc (n : ℝ) * (N : ℝ) / (a : ℝ)
          ≤ ((a : ℝ) * (N : ℝ) ^ (-(77 : ℝ) / 208)) * (N : ℝ) / (a : ℝ) := by gcongr
        _ = (N : ℝ) ^ (-(77 : ℝ) / 208) * (N : ℝ) ^ (1 : ℝ) := by
            rw [Real.rpow_one]
            field_simp [ha0.ne']
        _ = (N : ℝ) ^ ((131 : ℝ) / 208) := by
            rw [← Real.rpow_add hx]
            congr 1
            norm_num
    calc Real.sqrt ((n : ℝ) * (N : ℝ) / (a : ℝ))
        ≤ Real.sqrt ((N : ℝ) ^ ((131 : ℝ) / 208)) := Real.sqrt_le_sqrt hrad
      _ = (N : ℝ) ^ ((131 : ℝ) / 416) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hx.le]
          norm_num
  have ha_le_sqrt : (a : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 2) := by
    have ha2_le : a ^ 2 ≤ N := by
      calc a ^ 2 ≤ b ^ 2 := Nat.pow_le_pow_left hab 2
        _ ≤ (Nat.sqrt N) ^ 2 := Nat.pow_le_pow_left hb 2
        _ ≤ N := by simpa [sq] using Nat.sqrt_le N
    have h2 : (a : ℝ) ^ 2 ≤ (N : ℝ) := by exact_mod_cast ha2_le
    rw [← Real.sqrt_eq_rpow]
    exact Real.le_sqrt_of_sq_le h2
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h2 : (a : ℝ) ^ ((3 : ℝ) / 2) / Real.sqrt ((n : ℝ) * (N : ℝ)) ≤ (N : ℝ) ^ ((131 : ℝ) / 416) := by
    have hnum : (a : ℝ) ^ ((3 : ℝ) / 2) ≤ (N : ℝ) ^ ((3 : ℝ) / 4) := by
      calc (a : ℝ) ^ ((3 : ℝ) / 2) ≤ ((N : ℝ) ^ ((1 : ℝ) / 2)) ^ ((3 : ℝ) / 2) :=
            Real.rpow_le_rpow ha0.le ha_le_sqrt (by norm_num)
        _ = (N : ℝ) ^ ((3 : ℝ) / 4) := by rw [← Real.rpow_mul hx.le]; norm_num
    have hden : (N : ℝ) ^ ((1 : ℝ) / 2) ≤ Real.sqrt ((n : ℝ) * (N : ℝ)) := by
      rw [← Real.sqrt_eq_rpow]
      exact Real.sqrt_le_sqrt (by nlinarith)
    calc (a : ℝ) ^ ((3 : ℝ) / 2) / Real.sqrt ((n : ℝ) * (N : ℝ))
        ≤ (N : ℝ) ^ ((3 : ℝ) / 4) / (N : ℝ) ^ ((1 : ℝ) / 2) :=
          div_le_div₀ (by positivity) hnum (by positivity) hden
      _ = (N : ℝ) ^ ((1 : ℝ) / 4) := by
          rw [← Real.rpow_sub hx]
          norm_num
      _ ≤ (N : ℝ) ^ ((131 : ℝ) / 416) := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
  calc ‖∑ m ∈ Finset.Icc a b, e ((n : ℝ) * hyperbolaPhase N m)‖
      ≤ 2600 * (Real.sqrt ((n : ℝ) * (N : ℝ) / (a : ℝ)) +
          (a : ℝ) ^ ((3 : ℝ) / 2) / Real.sqrt ((n : ℝ) * (N : ℝ))) :=
        norm_hyperbola_expSum_vdc2 hN ha hab hb2a hn
    _ ≤ 2600 * ((N : ℝ) ^ ((131 : ℝ) / 416) + (N : ℝ) ^ ((131 : ℝ) / 416)) := by gcongr
    _ = 5200 * (N : ℝ) ^ ((131 : ℝ) / 416) := by ring

/-- Second-derivative van der Corput bound on the shift-differenced hyperbola exponential sum. -/
theorem norm_hyperbola_diff_expSum_vdc2 {N a b d n : ℕ} (hN : 2 ≤ N) (ha : 2 ≤ a) (_hab : a ≤ b)
    (hb2a : b ≤ 2 * a) (hd1 : 1 ≤ d) (hda : d ≤ a) (hn : 1 ≤ n) :
    ‖∑ m ∈ (Finset.Icc a b).filter (fun m => m + d ≤ b),
        e ((n : ℝ) * hyperbolaPhase N (m + d)) * star (e ((n : ℝ) * hyperbolaPhase N m))‖ ≤
      (12 * (20 * 350208 + 20)) *
        (Real.sqrt ((d : ℝ) * (n : ℝ) * (N : ℝ)) / (a : ℝ) +
          (a : ℝ) ^ 2 / Real.sqrt ((d : ℝ) * (n : ℝ) * (N : ℝ))) := by
  by_cases hbad : b < a + d
  · have hEmp : (Finset.Icc a b).filter (fun m => m + d ≤ b) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro m hm
      rw [Finset.mem_Icc] at hm
      omega
    rw [hEmp, Finset.sum_empty, norm_zero]
    positivity
  · have hadb : a + d ≤ b := not_lt.mp hbad
    have hfilt : (Finset.Icc a b).filter (fun m => m + d ≤ b) = Finset.Ioc (a - 1) (b - d) := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
      omega
    rw [hfilt]
    have hx : (0 : ℝ) < N := by positivity
    have hn0 : (0 : ℝ) < n := by positivity
    have hd0 : (0 : ℝ) < d := by positivity
    have ha0 : (0 : ℝ) < a := by positivity
    let f : ℝ → ℝ := fun t => (n : ℝ) * (N : ℝ) * ((t + (d : ℝ))⁻¹ - t⁻¹)
    let f' : ℝ → ℝ := fun t => (n : ℝ) * (N : ℝ) * (-1 / (t + (d : ℝ)) ^ 2 + 1 / t ^ 2)
    let f'' : ℝ → ℝ := fun t => 2 * (n : ℝ) * (N : ℝ) * ((t + (d : ℝ))⁻¹ ^ 3 - t⁻¹ ^ 3)
    have ht_bounds (t : ℝ) (ht : t ∈ Set.Icc (((a - 1 : ℕ) : ℝ)) ((b - d : ℕ) : ℝ)) :
        (a : ℝ) / 2 ≤ t ∧ t ≤ 2 * (a : ℝ) ∧ (a : ℝ) / 2 ≤ t + (d : ℝ) ∧ t + (d : ℝ) ≤ 3 * (a : ℝ) := by
      have ha2 : (2 : ℝ) ≤ a := by exact_mod_cast ha
      have hlo : (a : ℝ) / 2 ≤ ((a - 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega : 1 ≤ a)]
        push_cast
        linarith
      have hhi : ((b - d : ℕ) : ℝ) ≤ 2 * (a : ℝ) := by
        have h1 : b - d ≤ 2 * a := by omega
        exact_mod_cast h1
      have hda' : (d : ℝ) ≤ a := by exact_mod_cast hda
      have ht1 : (a : ℝ) / 2 ≤ t := hlo.trans ht.1
      have ht2 : t ≤ 2 * (a : ℝ) := ht.2.trans hhi
      exact ⟨ht1, ht2, by linarith, by linarith⟩
    have ht_pos (t : ℝ) (ht : t ∈ Set.Icc (((a - 1 : ℕ) : ℝ)) ((b - d : ℕ) : ℝ)) :
        0 < t ∧ 0 < t + (d : ℝ) := by
      have hb := ht_bounds t ht
      exact ⟨by linarith, by linarith⟩
    have hf : ∀ t ∈ Set.Icc (((a - 1 : ℕ) : ℝ)) ((b - d : ℕ) : ℝ), HasDerivAt f (f' t) t :=
      fun t ht => by
        obtain ⟨htp, htdp⟩ := ht_pos t ht
        have h1 : HasDerivAt (fun x : ℝ => (x + (d : ℝ))⁻¹) (-1 / (t + (d : ℝ)) ^ 2) t :=
          ((hasDerivAt_id t).add_const (d : ℝ)).inv htdp.ne'
        have h2 : HasDerivAt (fun x : ℝ => x⁻¹) (-1 / t ^ 2) t :=
          (hasDerivAt_id t).inv htp.ne'
        have h12 := (h1.sub h2).const_mul ((n : ℝ) * (N : ℝ))
        refine h12.congr_deriv ?_
        dsimp [f']
        ring
    have hd_deriv : ∀ t ∈ Set.Icc (((a - 1 : ℕ) : ℝ)) ((b - d : ℕ) : ℝ), HasDerivAt f' (f'' t) t :=
      fun t ht => by
        obtain ⟨htp, htdp⟩ := ht_pos t ht
        have h1 : HasDerivAt (fun x : ℝ => -1 / (x + (d : ℝ)) ^ 2) (2 * (t + (d : ℝ))⁻¹ ^ 3) t := by
          have h := (hasDerivAt_inv_sq htdp.ne').comp t ((hasDerivAt_id t).add_const (d : ℝ))
          refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_) |>.congr_deriv ?_
          · simp
          · field_simp [htdp.ne']
        have h2 : HasDerivAt (fun x : ℝ => 1 / x ^ 2) (-2 * t⁻¹ ^ 3) t := by
          have h := (hasDerivAt_inv_sq htp.ne').neg
          refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_) |>.congr_deriv ?_
          · simp [neg_div]
          · field_simp [htp.ne']
        have h12 := (h1.add h2).const_mul ((n : ℝ) * (N : ℝ))
        refine h12.congr_deriv ?_
        dsimp [f'']
        ring
    have hj : ContinuousOn f'' (Set.Icc (((a - 1 : ℕ) : ℝ)) ((b - d : ℕ) : ℝ)) := by
      refine ContinuousOn.mul continuousOn_const ?_
      refine ContinuousOn.sub ?_ ?_
      · exact ((continuousOn_id.add continuousOn_const).inv₀
          (fun t ht => (ht_pos t ht).2.ne')).pow 3
      · exact (continuousOn_id.inv₀ (fun t ht => (ht_pos t ht).1.ne')).pow 3
    let lam₂ : ℝ := (1 / 144 : ℝ) * (d : ℝ) * (n : ℝ) * (N : ℝ) / (a : ℝ) ^ 4
    have hlam : 0 < lam₂ := by dsimp [lam₂]; positivity
    have bounds : ∀ t ∈ Set.Icc (((a - 1 : ℕ) : ℝ)) ((b - d : ℕ) : ℝ),
        lam₂ ≤ |f'' t| ∧ |f'' t| ≤ 350208 * lam₂ := fun t ht => by
      obtain ⟨ht1, ht2, htd1, htd2⟩ := ht_bounds t ht
      obtain ⟨htp, htdp⟩ := ht_pos t ht
      have hdiff_eq : (t + (d : ℝ))⁻¹ ^ 3 - t⁻¹ ^ 3 =
          -((d : ℝ) * (3 * t ^ 2 + 3 * t * (d : ℝ) + (d : ℝ) ^ 2)) / (t ^ 3 * (t + (d : ℝ)) ^ 3) := by
        field_simp [htp.ne', htdp.ne']
        ring
      have hnum_lo : (3 / 4 : ℝ) * (a : ℝ) ^ 2 ≤ 3 * t ^ 2 + 3 * t * (d : ℝ) + (d : ℝ) ^ 2 := by
        have hsq : (a : ℝ) ^ 2 / 4 ≤ t ^ 2 := by
          have h := pow_le_pow_left₀ (by positivity) ht1 2
          linarith [show ((a : ℝ) / 2) ^ 2 = (a : ℝ) ^ 2 / 4 by ring]
        nlinarith [mul_nonneg htp.le hd0.le, sq_nonneg (d : ℝ)]
      have hnum_hi : 3 * t ^ 2 + 3 * t * (d : ℝ) + (d : ℝ) ^ 2 ≤ 19 * (a : ℝ) ^ 2 := by
        have hda' : (d : ℝ) ≤ a := by exact_mod_cast hda
        nlinarith [sq_nonneg t, sq_nonneg (d : ℝ)]
      have hden_lo : (a : ℝ) ^ 6 / 64 ≤ t ^ 3 * (t + (d : ℝ)) ^ 3 := by
        have h1 : (a : ℝ) ^ 3 / 8 ≤ t ^ 3 := by
          have h := pow_le_pow_left₀ (by positivity) ht1 3
          linarith [show ((a : ℝ) / 2) ^ 3 = (a : ℝ) ^ 3 / 8 by ring]
        have h2 : (a : ℝ) ^ 3 / 8 ≤ (t + (d : ℝ)) ^ 3 := by
          have h := pow_le_pow_left₀ (by positivity) htd1 3
          linarith [show ((a : ℝ) / 2) ^ 3 = (a : ℝ) ^ 3 / 8 by ring]
        calc (a : ℝ) ^ 6 / 64 = ((a : ℝ) ^ 3 / 8) * ((a : ℝ) ^ 3 / 8) := by ring
          _ ≤ t ^ 3 * (t + (d : ℝ)) ^ 3 := mul_le_mul h1 h2 (by positivity) (by positivity)
      have hden_hi : t ^ 3 * (t + (d : ℝ)) ^ 3 ≤ 216 * (a : ℝ) ^ 6 := by
        have h1 : t ^ 3 ≤ 8 * (a : ℝ) ^ 3 := by
          have h := pow_le_pow_left₀ htp.le ht2 3
          linarith [show (2 * (a : ℝ)) ^ 3 = 8 * (a : ℝ) ^ 3 by ring]
        have h2 : (t + (d : ℝ)) ^ 3 ≤ 27 * (a : ℝ) ^ 3 := by
          have h := pow_le_pow_left₀ htdp.le htd2 3
          linarith [show (3 * (a : ℝ)) ^ 3 = 27 * (a : ℝ) ^ 3 by ring]
        calc t ^ 3 * (t + (d : ℝ)) ^ 3 ≤ (8 * (a : ℝ) ^ 3) * (27 * (a : ℝ) ^ 3) :=
              mul_le_mul h1 h2 (by positivity) (by positivity)
          _ = 216 * (a : ℝ) ^ 6 := by ring
      have habs : |f'' t| = 2 * (n : ℝ) * (N : ℝ) * (d : ℝ) *
          (3 * t ^ 2 + 3 * t * (d : ℝ) + (d : ℝ) ^ 2) / (t ^ 3 * (t + (d : ℝ)) ^ 3) := by
        have hf''_eq : f'' t = -(2 * (n : ℝ) * (N : ℝ) * (d : ℝ) *
            (3 * t ^ 2 + 3 * t * (d : ℝ) + (d : ℝ) ^ 2) / (t ^ 3 * (t + (d : ℝ)) ^ 3)) := by
          dsimp [f'']
          rw [hdiff_eq]
          ring
        rw [hf''_eq, abs_neg, abs_of_pos (by
          have hpos_num : 0 < 3 * t ^ 2 + 3 * t * (d : ℝ) + (d : ℝ) ^ 2 := by positivity
          positivity)]
      rw [habs]
      constructor
      · dsimp [lam₂]
        rw [div_le_div_iff₀ (pow_pos ha0 4) (mul_pos (pow_pos htp 3) (pow_pos htdp 3))]
        have h1 : 2 * (n : ℝ) * (N : ℝ) * (d : ℝ) * ((3 / 4 : ℝ) * (a : ℝ) ^ 2) * (a : ℝ) ^ 4 ≤
            2 * (n : ℝ) * (N : ℝ) * (d : ℝ) * (3 * t ^ 2 + 3 * t * (d : ℝ) + (d : ℝ) ^ 2) * (a : ℝ) ^ 4 := by
          gcongr
        have h2 : (1 / 144 : ℝ) * (d : ℝ) * (n : ℝ) * (N : ℝ) * (t ^ 3 * (t + (d : ℝ)) ^ 3) ≤
            (1 / 144 : ℝ) * (d : ℝ) * (n : ℝ) * (N : ℝ) * (216 * (a : ℝ) ^ 6) := by
          gcongr
        linarith
      · have hrw : 350208 * lam₂ = 2432 * (d : ℝ) * (n : ℝ) * (N : ℝ) / (a : ℝ) ^ 4 := by
          dsimp [lam₂]
          ring
        rw [hrw, div_le_div_iff₀ (mul_pos (pow_pos htp 3) (pow_pos htdp 3)) (pow_pos ha0 4)]
        have h1 : 2 * (n : ℝ) * (N : ℝ) * (d : ℝ) * (3 * t ^ 2 + 3 * t * (d : ℝ) + (d : ℝ) ^ 2) * (a : ℝ) ^ 4 ≤
            2 * (n : ℝ) * (N : ℝ) * (d : ℝ) * (19 * (a : ℝ) ^ 2) * (a : ℝ) ^ 4 := by
          gcongr
        have h2 : 2432 * (d : ℝ) * (n : ℝ) * (N : ℝ) * ((a : ℝ) ^ 6 / 64) ≤
            2432 * (d : ℝ) * (n : ℝ) * (N : ℝ) * (t ^ 3 * (t + (d : ℝ)) ^ 3) := by
          gcongr
        linarith
    have hab' : (a - 1) + 1 ≤ b - d := by omega
    have H := vanDerCorput_second_deriv (a := a - 1) (b := b - d) hab' hlam
      (by norm_num : (1 : ℝ) ≤ 350208) hf hd_deriv hj bounds
    have he_eq : ∑ m ∈ Finset.Ioc (a - 1) (b - d),
        Complex.exp (2 * Real.pi * (f (m : ℝ) : ℂ) * Complex.I) =
        ∑ m ∈ Finset.Ioc (a - 1) (b - d),
          e ((n : ℝ) * hyperbolaPhase N (m + d)) * star (e ((n : ℝ) * hyperbolaPhase N m)) := by
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [star_e, ← e_add]
      unfold e hyperbolaPhase
      dsimp [f]
      push_cast
      ring_nf
    rw [← he_eq]
    refine H.trans ?_
    have hba : ((b - d : ℕ) : ℝ) - ((a - 1 : ℕ) : ℝ) ≤ 2 * (a : ℝ) := by
      have hbd_le : b - d ≤ 2 * a := by omega
      have h1 : ((b - d : ℕ) : ℝ) ≤ 2 * (a : ℝ) := by exact_mod_cast hbd_le
      have h2 : (0 : ℝ) ≤ ((a - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith
    have hlam1 : lam₂ ^ (1 / 2 : ℝ) =
        (1 / 12 : ℝ) * Real.sqrt ((d : ℝ) * (n : ℝ) * (N : ℝ)) / (a : ℝ) ^ 2 := by
      rw [← Real.sqrt_eq_rpow]
      dsimp [lam₂]
      have hrw : (1 / 144 : ℝ) * (d : ℝ) * (n : ℝ) * (N : ℝ) / (a : ℝ) ^ 4 =
          ((d : ℝ) * (n : ℝ) * (N : ℝ)) / (144 * (a : ℝ) ^ 4) := by ring
      rw [hrw, Real.sqrt_div (by positivity)]
      have hden : Real.sqrt (144 * (a : ℝ) ^ 4) = 12 * (a : ℝ) ^ 2 := by
        have h144 : 144 * (a : ℝ) ^ 4 = (12 * (a : ℝ) ^ 2) ^ 2 := by ring
        rw [h144, Real.sqrt_sq (by positivity)]
      rw [hden]
      ring
    have hlam2 : lam₂ ^ (-(1 / 2 : ℝ)) =
        12 * (a : ℝ) ^ 2 / Real.sqrt ((d : ℝ) * (n : ℝ) * (N : ℝ)) := by
      rw [Real.rpow_neg hlam.le, hlam1, one_div, inv_div]
      ring
    have hterm1 : (((b - d : ℕ) : ℝ) - ((a - 1 : ℕ) : ℝ)) * lam₂ ^ (1 / 2 : ℝ) ≤
        12 * (Real.sqrt ((d : ℝ) * (n : ℝ) * (N : ℝ)) / (a : ℝ)) := by
      calc (((b - d : ℕ) : ℝ) - ((a - 1 : ℕ) : ℝ)) * lam₂ ^ (1 / 2 : ℝ)
          ≤ (2 * (a : ℝ)) * lam₂ ^ (1 / 2 : ℝ) := by gcongr
        _ = (1 / 6 : ℝ) * (Real.sqrt ((d : ℝ) * (n : ℝ) * (N : ℝ)) / (a : ℝ)) := by
            rw [hlam1]
            field_simp [ha0.ne']
            ring
        _ ≤ 12 * (Real.sqrt ((d : ℝ) * (n : ℝ) * (N : ℝ)) / (a : ℝ)) := by
            have hnn : 0 ≤ Real.sqrt ((d : ℝ) * (n : ℝ) * (N : ℝ)) / (a : ℝ) := by positivity
            linarith
    have hH2 : (20 * 350208 + 20) * (((b - d : ℕ) : ℝ) - ((a - 1 : ℕ) : ℝ)) * lam₂ ^ (1 / 2 : ℝ) ≤
        (20 * 350208 + 20) * (12 * (Real.sqrt ((d : ℝ) * (n : ℝ) * (N : ℝ)) / (a : ℝ))) := by
      rw [mul_assoc (20 * 350208 + 20 : ℝ)]
      exact mul_le_mul_of_nonneg_left hterm1 (by norm_num)
    have hH3 : (20 * 350208 + 20) * lam₂ ^ (-(1 / 2 : ℝ)) =
        (20 * 350208 + 20) * (12 * ((a : ℝ) ^ 2 / Real.sqrt ((d : ℝ) * (n : ℝ) * (N : ℝ)))) := by
      rw [hlam2]
      ring
    linarith [H, hH2, hH3]

/-- Third-derivative Weyl-van der Corput bound on a dyadic block of the hyperbola for
`n * N ≤ a ^ 4`. -/
theorem norm_hyperbola_expSum_vdc3 {N a b n : ℕ} (hN : 2 ≤ N) (ha : 2 ≤ a) (hab : a ≤ b)
    (hb2a : b ≤ 2 * a) (hb : b ≤ Nat.sqrt N) (hn : 1 ≤ n)
    (hnN_le : (n : ℝ) * (N : ℝ) ≤ (a : ℝ) ^ 4) :
    ‖∑ m ∈ Finset.Icc a b, e ((n : ℝ) * hyperbolaPhase N m)‖ ≤
      (40 * Real.sqrt (12 * (20 * 350208 + 20)) + 4) *
        ((a : ℝ) ^ ((1 : ℝ) / 3) * ((n : ℝ) * (N : ℝ)) ^ ((1 : ℝ) / 6) +
          (a : ℝ) ^ ((7 : ℝ) / 6) * ((n : ℝ) * (N : ℝ)) ^ (-(1 : ℝ) / 6)) := by
  have hx : (0 : ℝ) < N := by positivity
  have hn0 : (0 : ℝ) < n := by positivity
  have ha0 : (0 : ℝ) < a := by positivity
  have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast (by omega : 1 ≤ a)
  have hMpos : 0 < (n : ℝ) * (N : ℝ) := mul_pos hn0 hx
  have ha2_le_M : (a : ℝ) ^ 2 ≤ (n : ℝ) * (N : ℝ) := by
    have ha2_le_N : a ^ 2 ≤ N := by
      calc a ^ 2 ≤ b ^ 2 := Nat.pow_le_pow_left hab 2
        _ ≤ (Nat.sqrt N) ^ 2 := Nat.pow_le_pow_left hb 2
        _ ≤ N := by simpa [sq] using Nat.sqrt_le N
    have h1 : (a : ℝ) ^ 2 ≤ (N : ℝ) := by exact_mod_cast ha2_le_N
    nlinarith [show (1 : ℝ) ≤ n by exact_mod_cast hn]
  let R₀ : ℝ := (a : ℝ) ^ ((4 : ℝ) / 3) * ((n : ℝ) * (N : ℝ)) ^ (-(1 : ℝ) / 3)
  have hR₀_pos : 0 < R₀ := by dsimp [R₀]; positivity
  have hR₀_ge1 : 1 ≤ R₀ := by
    have h1 : ((n : ℝ) * (N : ℝ)) ^ ((1 : ℝ) / 3) ≤ ((a : ℝ) ^ 4) ^ ((1 : ℝ) / 3) :=
      Real.rpow_le_rpow hMpos.le hnN_le (by norm_num)
    have h2 : ((a : ℝ) ^ 4) ^ ((1 : ℝ) / 3) = (a : ℝ) ^ ((4 : ℝ) / 3) := by
      rw [← Real.rpow_natCast (a : ℝ) 4, ← Real.rpow_mul ha0.le]
      norm_num
    rw [h2] at h1
    dsimp [R₀]
    rw [show (-(1 : ℝ) / 3) = -((1 : ℝ) / 3) by ring, Real.rpow_neg hMpos.le,
      ← div_eq_mul_inv, one_le_div (Real.rpow_pos_of_pos hMpos _)]
    exact h1
  let R : ℕ := ⌊R₀⌋₊
  have hR1 : 1 ≤ R := Nat.le_floor (by exact_mod_cast hR₀_ge1)
  have hR_le_R₀ : (R : ℝ) ≤ R₀ := Nat.floor_le hR₀_pos.le
  have hR_ge_half : R₀ / 2 ≤ (R : ℝ) := floor_ge_half hR₀_ge1
  have hRa : R ≤ a := by
    have h1 : R₀ ≤ (a : ℝ) ^ ((2 : ℝ) / 3) := by
      have hM : ((a : ℝ) ^ 2) ^ (-(1 : ℝ) / 3) ≥ ((n : ℝ) * (N : ℝ)) ^ (-(1 : ℝ) / 3) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) ha2_le_M (by norm_num)
      calc R₀ = (a : ℝ) ^ ((4 : ℝ) / 3) * ((n : ℝ) * (N : ℝ)) ^ (-(1 : ℝ) / 3) := rfl
        _ ≤ (a : ℝ) ^ ((4 : ℝ) / 3) * ((a : ℝ) ^ 2) ^ (-(1 : ℝ) / 3) := by gcongr
        _ = (a : ℝ) ^ ((2 : ℝ) / 3) := by
            rw [← Real.rpow_natCast (a : ℝ) 2, ← Real.rpow_mul ha0.le, ← Real.rpow_add ha0]
            norm_num
    have h2 : (a : ℝ) ^ ((2 : ℝ) / 3) ≤ (a : ℝ) := by
      conv_rhs => rw [← Real.rpow_one (a : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le ha1 (by norm_num)
    exact_mod_cast hR_le_R₀.trans (h1.trans h2)
  have hRpos : (0 : ℝ) < R := by exact_mod_cast hR1
  let z : ℕ → ℂ := fun m => e ((n : ℝ) * hyperbolaPhase N m)
  have hz : ∀ m, ‖z m‖ ≤ 1 := fun m => by rw [norm_e]
  have hweyl := weyl_differencing_Icc z hz hab hR1
  let C_d : ℝ := 12 * (20 * 350208 + 20)
  have hCd : 0 < C_d := by dsimp [C_d]; norm_num
  have hsum_d : ∑ d ∈ Finset.Icc 1 (R - 1),
      ‖∑ m ∈ (Finset.Icc a b).filter (fun m => m + d ≤ b), z (m + d) * star (z m)‖ ≤
      C_d * ((R : ℝ) * Real.sqrt (R : ℝ) * Real.sqrt ((n : ℝ) * (N : ℝ)) / (a : ℝ) +
        (a : ℝ) ^ 2 / Real.sqrt ((n : ℝ) * (N : ℝ)) * (2 * Real.sqrt (R : ℝ))) := by
    calc ∑ d ∈ Finset.Icc 1 (R - 1),
          ‖∑ m ∈ (Finset.Icc a b).filter (fun m => m + d ≤ b), z (m + d) * star (z m)‖
        ≤ ∑ d ∈ Finset.Icc 1 (R - 1),
            C_d * (Real.sqrt ((d : ℝ) * (n : ℝ) * (N : ℝ)) / (a : ℝ) +
              (a : ℝ) ^ 2 / Real.sqrt ((d : ℝ) * (n : ℝ) * (N : ℝ))) := by
          refine Finset.sum_le_sum fun d hd => ?_
          have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
          have hdR : d ≤ R - 1 := (Finset.mem_Icc.mp hd).2
          exact norm_hyperbola_diff_expSum_vdc2 hN ha hab hb2a hd1
            ((hdR.trans (Nat.sub_le R 1)).trans hRa) hn
      _ = ∑ d ∈ Finset.Icc 1 (R - 1),
            (C_d * (Real.sqrt ((d : ℝ) * (n : ℝ) * (N : ℝ)) / (a : ℝ)) +
              C_d * ((a : ℝ) ^ 2 / Real.sqrt ((n : ℝ) * (N : ℝ))) * (1 / Real.sqrt (d : ℝ))) := by
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [mul_assoc (d : ℝ) (n : ℝ) (N : ℝ), Real.sqrt_mul (Nat.cast_nonneg d)]
          ring
      _ = C_d * (∑ d ∈ Finset.Icc 1 (R - 1), Real.sqrt ((d : ℝ) * (n : ℝ) * (N : ℝ)) / (a : ℝ) +
            ((a : ℝ) ^ 2 / Real.sqrt ((n : ℝ) * (N : ℝ))) *
              ∑ d ∈ Finset.Icc 1 (R - 1), 1 / Real.sqrt (d : ℝ)) := by
          rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun d _ => by ring
      _ ≤ C_d * ((R : ℝ) * Real.sqrt (R : ℝ) * Real.sqrt ((n : ℝ) * (N : ℝ)) / (a : ℝ) +
            ((a : ℝ) ^ 2 / Real.sqrt ((n : ℝ) * (N : ℝ))) * (2 * Real.sqrt (R : ℝ))) := by
          gcongr
          · calc ∑ d ∈ Finset.Icc 1 (R - 1), Real.sqrt ((d : ℝ) * (n : ℝ) * (N : ℝ)) / (a : ℝ)
                ≤ ∑ _d ∈ Finset.Icc 1 (R - 1),
                    Real.sqrt ((R : ℝ) * (n : ℝ) * (N : ℝ)) / (a : ℝ) := by
                  refine Finset.sum_le_sum fun d hd => ?_
                  have hdR : (d : ℝ) ≤ R := by
                    exact_mod_cast ((Finset.mem_Icc.mp hd).2.trans (Nat.sub_le R 1))
                  gcongr
              _ = ((Finset.Icc 1 (R - 1)).card : ℝ) * (Real.sqrt ((R : ℝ) * (n : ℝ) * (N : ℝ)) / (a : ℝ)) := by
                  rw [Finset.sum_const, nsmul_eq_mul]
              _ ≤ (R : ℝ) * (Real.sqrt ((R : ℝ) * (n : ℝ) * (N : ℝ)) / (a : ℝ)) := by
                  have hcard : (Finset.Icc 1 (R - 1)).card ≤ R := by
                    simp only [Nat.card_Icc]
                    omega
                  gcongr
              _ = (R : ℝ) * Real.sqrt (R : ℝ) * Real.sqrt ((n : ℝ) * (N : ℝ)) / (a : ℝ) := by
                  rw [mul_assoc (R : ℝ), Real.sqrt_mul hRpos.le]
                  ring
          · calc ∑ d ∈ Finset.Icc 1 (R - 1), 1 / Real.sqrt (d : ℝ)
                ≤ 2 * Real.sqrt ((R - 1 : ℕ) : ℝ) := sum_Icc_inv_sqrt_le (R - 1)
              _ ≤ 2 * Real.sqrt (R : ℝ) := by gcongr; exact_mod_cast Nat.sub_le R 1
  have hpre : (((b - a + R : ℕ) : ℝ) / (R : ℝ)) ≤ 2 * (a : ℝ) / (R : ℝ) := by
    have hle : b - a + R ≤ 2 * a := by omega
    exact div_le_div_of_nonneg_right (by exact_mod_cast hle) hRpos.le
  have hba1 : ((b - a + 1 : ℕ) : ℝ) ≤ 2 * (a : ℝ) := by
    have hle : b - a + 1 ≤ 2 * a := by omega
    exact_mod_cast hle
  have hsq_step : ‖∑ m ∈ Finset.Icc a b, z m‖ ^ 2 ≤
      4 * (a : ℝ) ^ 2 / (R : ℝ) +
      4 * C_d * Real.sqrt (R : ℝ) * Real.sqrt ((n : ℝ) * (N : ℝ)) +
      8 * C_d * (a : ℝ) ^ 3 / (Real.sqrt (R : ℝ) * Real.sqrt ((n : ℝ) * (N : ℝ))) := by
    have h1 := hweyl.trans (mul_le_mul hpre (add_le_add hba1
      (mul_le_mul_of_nonneg_left hsum_d (by norm_num))) (by positivity) (by positivity))
    refine h1.trans_eq ?_
    have hsqR : Real.sqrt (R : ℝ) ^ 2 = (R : ℝ) := Real.sq_sqrt hRpos.le
    field_simp [ha0.ne', hRpos.ne', (Real.sqrt_pos.mpr hRpos).ne',
      (Real.sqrt_pos.mpr hMpos).ne']
    nlinarith [hsqR]
  have hinvR : 1 / (R : ℝ) ≤ 2 * (a : ℝ) ^ (-(4 : ℝ) / 3) * ((n : ℝ) * (N : ℝ)) ^ ((1 : ℝ) / 3) := by
    have hR0_inv : 1 / (R : ℝ) ≤ 2 / R₀ := by
      rw [div_le_div_iff₀ hRpos hR₀_pos]
      linarith
    refine hR0_inv.trans_eq ?_
    dsimp [R₀]
    rw [show (-(4 : ℝ) / 3) = -((4 : ℝ) / 3) by ring,
      show (-(1 : ℝ) / 3) = -((1 : ℝ) / 3) by ring,
      Real.rpow_neg ha0.le, Real.rpow_neg hMpos.le]
    field_simp
  have htermA : 4 * (a : ℝ) ^ 2 / (R : ℝ) ≤
      8 * ((a : ℝ) ^ ((2 : ℝ) / 3) * ((n : ℝ) * (N : ℝ)) ^ ((1 : ℝ) / 3)) := by
    calc 4 * (a : ℝ) ^ 2 / (R : ℝ)
        = 4 * (a : ℝ) ^ 2 * (1 / (R : ℝ)) := by ring
      _ ≤ 4 * (a : ℝ) ^ 2 * (2 * (a : ℝ) ^ (-(4 : ℝ) / 3) * ((n : ℝ) * (N : ℝ)) ^ ((1 : ℝ) / 3)) := by
          gcongr
      _ = 8 * (((a : ℝ) ^ (2 : ℝ) * (a : ℝ) ^ (-(4 : ℝ) / 3)) * ((n : ℝ) * (N : ℝ)) ^ ((1 : ℝ) / 3)) := by
          rw [Real.rpow_two]
          ring
      _ = 8 * ((a : ℝ) ^ ((2 : ℝ) / 3) * ((n : ℝ) * (N : ℝ)) ^ ((1 : ℝ) / 3)) := by
          rw [← Real.rpow_add ha0]
          norm_num
  have hsR_hi : Real.sqrt (R : ℝ) ≤ (a : ℝ) ^ ((2 : ℝ) / 3) * ((n : ℝ) * (N : ℝ)) ^ (-(1 : ℝ) / 6) := by
    calc Real.sqrt (R : ℝ) ≤ Real.sqrt R₀ := Real.sqrt_le_sqrt hR_le_R₀
      _ = ((a : ℝ) ^ ((4 : ℝ) / 3) * ((n : ℝ) * (N : ℝ)) ^ (-(1 : ℝ) / 3)) ^ ((1 : ℝ) / 2) :=
          Real.sqrt_eq_rpow _
      _ = ((a : ℝ) ^ ((4 : ℝ) / 3)) ^ ((1 : ℝ) / 2) *
            (((n : ℝ) * (N : ℝ)) ^ (-(1 : ℝ) / 3)) ^ ((1 : ℝ) / 2) :=
          Real.mul_rpow (by positivity) (by positivity)
      _ = (a : ℝ) ^ ((2 : ℝ) / 3) * ((n : ℝ) * (N : ℝ)) ^ (-(1 : ℝ) / 6) := by
          rw [← Real.rpow_mul ha0.le, ← Real.rpow_mul hMpos.le]
          norm_num
  have htermB : 4 * C_d * Real.sqrt (R : ℝ) * Real.sqrt ((n : ℝ) * (N : ℝ)) ≤
      4 * C_d * ((a : ℝ) ^ ((2 : ℝ) / 3) * ((n : ℝ) * (N : ℝ)) ^ ((1 : ℝ) / 3)) := by
    calc 4 * C_d * Real.sqrt (R : ℝ) * Real.sqrt ((n : ℝ) * (N : ℝ))
        ≤ 4 * C_d * ((a : ℝ) ^ ((2 : ℝ) / 3) * ((n : ℝ) * (N : ℝ)) ^ (-(1 : ℝ) / 6)) *
            ((n : ℝ) * (N : ℝ)) ^ ((1 : ℝ) / 2) := by
          rw [Real.sqrt_eq_rpow ((n : ℝ) * (N : ℝ))]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hsR_hi (by positivity)) (by positivity)
      _ = 4 * C_d * ((a : ℝ) ^ ((2 : ℝ) / 3) *
            (((n : ℝ) * (N : ℝ)) ^ (-(1 : ℝ) / 6) * ((n : ℝ) * (N : ℝ)) ^ ((1 : ℝ) / 2))) := by
          ring
      _ = 4 * C_d * ((a : ℝ) ^ ((2 : ℝ) / 3) * ((n : ℝ) * (N : ℝ)) ^ ((1 : ℝ) / 3)) := by
          rw [← Real.rpow_add hMpos]
          norm_num
  have hsR_lo : Real.sqrt (1 / 2 : ℝ) * ((a : ℝ) ^ ((2 : ℝ) / 3) * ((n : ℝ) * (N : ℝ)) ^ (-(1 : ℝ) / 6)) ≤
      Real.sqrt (R : ℝ) := by
    have hR0_sqrt : Real.sqrt R₀ = (a : ℝ) ^ ((2 : ℝ) / 3) * ((n : ℝ) * (N : ℝ)) ^ (-(1 : ℝ) / 6) := by
      rw [Real.sqrt_eq_rpow]
      dsimp [R₀]
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul ha0.le,
        ← Real.rpow_mul hMpos.le]
      norm_num
    calc Real.sqrt (1 / 2 : ℝ) * ((a : ℝ) ^ ((2 : ℝ) / 3) * ((n : ℝ) * (N : ℝ)) ^ (-(1 : ℝ) / 6))
        = Real.sqrt (1 / 2 : ℝ) * Real.sqrt R₀ := by rw [hR0_sqrt]
      _ = Real.sqrt (R₀ / 2) := by
          rw [← Real.sqrt_mul (by norm_num)]
          ring_nf
      _ ≤ Real.sqrt (R : ℝ) := Real.sqrt_le_sqrt hR_ge_half
  have htermC : 8 * C_d * (a : ℝ) ^ 3 / (Real.sqrt (R : ℝ) * Real.sqrt ((n : ℝ) * (N : ℝ))) ≤
      16 * C_d * ((a : ℝ) ^ ((7 : ℝ) / 3) * ((n : ℝ) * (N : ℝ)) ^ (-(1 : ℝ) / 3)) := by
    have hden_lo : Real.sqrt (1 / 2 : ℝ) *
        ((a : ℝ) ^ ((2 : ℝ) / 3) * ((n : ℝ) * (N : ℝ)) ^ ((1 : ℝ) / 3)) ≤
        Real.sqrt (R : ℝ) * Real.sqrt ((n : ℝ) * (N : ℝ)) := by
      have hM_exp : ((n : ℝ) * (N : ℝ)) ^ ((1 : ℝ) / 3) =
          ((n : ℝ) * (N : ℝ)) ^ (-(1 : ℝ) / 6) * ((n : ℝ) * (N : ℝ)) ^ ((1 : ℝ) / 2) := by
        rw [← Real.rpow_add hMpos]
        norm_num
      calc Real.sqrt (1 / 2 : ℝ) * ((a : ℝ) ^ ((2 : ℝ) / 3) * ((n : ℝ) * (N : ℝ)) ^ ((1 : ℝ) / 3))
          = (Real.sqrt (1 / 2 : ℝ) * ((a : ℝ) ^ ((2 : ℝ) / 3) * ((n : ℝ) * (N : ℝ)) ^ (-(1 : ℝ) / 6))) *
              ((n : ℝ) * (N : ℝ)) ^ ((1 : ℝ) / 2) := by
            rw [hM_exp]
            ring
        _ ≤ Real.sqrt (R : ℝ) * ((n : ℝ) * (N : ℝ)) ^ ((1 : ℝ) / 2) :=
            mul_le_mul_of_nonneg_right hsR_lo (by positivity)
        _ = Real.sqrt (R : ℝ) * Real.sqrt ((n : ℝ) * (N : ℝ)) := by
            rw [Real.sqrt_eq_rpow ((n : ℝ) * (N : ℝ))]
    have hs2 : 1 / Real.sqrt (1 / 2 : ℝ) ≤ 2 := by
      have h : Real.sqrt (1 / 2 : ℝ) ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
      have hpos : 0 < Real.sqrt (1 / 2 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
      rw [div_le_iff₀ hpos]
      nlinarith
    calc 8 * C_d * (a : ℝ) ^ 3 / (Real.sqrt (R : ℝ) * Real.sqrt ((n : ℝ) * (N : ℝ)))
        ≤ 8 * C_d * (a : ℝ) ^ 3 /
            (Real.sqrt (1 / 2 : ℝ) * ((a : ℝ) ^ ((2 : ℝ) / 3) * ((n : ℝ) * (N : ℝ)) ^ ((1 : ℝ) / 3))) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hden_lo
      _ = (8 * (1 / Real.sqrt (1 / 2 : ℝ)) * C_d) *
            (((a : ℝ) ^ (3 : ℝ) / (a : ℝ) ^ ((2 : ℝ) / 3)) *
              ((n : ℝ) * (N : ℝ)) ^ (-(1 : ℝ) / 3)) := by
          rw [show (a : ℝ) ^ (3 : ℕ) = (a : ℝ) ^ (3 : ℝ) from (Real.rpow_natCast (a : ℝ) 3).symm,
            show (-(1 : ℝ) / 3) = -((1 : ℝ) / 3) by ring, Real.rpow_neg hMpos.le]
          ring
      _ ≤ (8 * 2 * C_d) * ((a : ℝ) ^ ((7 : ℝ) / 3) * ((n : ℝ) * (N : ℝ)) ^ (-(1 : ℝ) / 3)) := by
          rw [← Real.rpow_sub ha0, show (3 : ℝ) - (2 : ℝ) / 3 = (7 : ℝ) / 3 by norm_num]
          gcongr
      _ = 16 * C_d * ((a : ℝ) ^ ((7 : ℝ) / 3) * ((n : ℝ) * (N : ℝ)) ^ (-(1 : ℝ) / 3)) := by ring
  have hcomb : ‖∑ m ∈ Finset.Icc a b, z m‖ ^ 2 ≤
      (16 * C_d + 8) *
        ((a : ℝ) ^ ((2 : ℝ) / 3) * ((n : ℝ) * (N : ℝ)) ^ ((1 : ℝ) / 3) +
          (a : ℝ) ^ ((7 : ℝ) / 3) * ((n : ℝ) * (N : ℝ)) ^ (-(1 : ℝ) / 3)) := by
    have h1 := hsq_step.trans (add_le_add (add_le_add htermA htermB) htermC)
    have hnnA : 0 ≤ (a : ℝ) ^ ((2 : ℝ) / 3) * ((n : ℝ) * (N : ℝ)) ^ ((1 : ℝ) / 3) := by positivity
    have hnnB : 0 ≤ (a : ℝ) ^ ((7 : ℝ) / 3) * ((n : ℝ) * (N : ℝ)) ^ (-(1 : ℝ) / 3) := by positivity
    linarith
  have hsqrt := Real.sqrt_le_sqrt hcomb
  rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (show 0 ≤ 16 * C_d + 8 by positivity)] at hsqrt
  have hsqrt_c : Real.sqrt (16 * C_d + 8) ≤ 40 * Real.sqrt C_d + 4 := by
    have h1 := sqrt_add_le (show 0 ≤ 16 * C_d by positivity) (show (0 : ℝ) ≤ 8 by norm_num)
    have h2 : Real.sqrt (16 * C_d) = 4 * Real.sqrt C_d := by
      rw [show 16 * C_d = 4 ^ 2 * C_d by ring, Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (by norm_num)]
    have h3 : Real.sqrt 8 ≤ 4 := by
      rw [Real.sqrt_le_left (by norm_num)]
      norm_num
    linarith [Real.sqrt_nonneg C_d]
  have hsqrt_terms : Real.sqrt ((a : ℝ) ^ ((2 : ℝ) / 3) * ((n : ℝ) * (N : ℝ)) ^ ((1 : ℝ) / 3) +
      (a : ℝ) ^ ((7 : ℝ) / 3) * ((n : ℝ) * (N : ℝ)) ^ (-(1 : ℝ) / 3)) ≤
      (a : ℝ) ^ ((1 : ℝ) / 3) * ((n : ℝ) * (N : ℝ)) ^ ((1 : ℝ) / 6) +
        (a : ℝ) ^ ((7 : ℝ) / 6) * ((n : ℝ) * (N : ℝ)) ^ (-(1 : ℝ) / 6) := by
    have h1 := sqrt_add_le
      (show 0 ≤ (a : ℝ) ^ ((2 : ℝ) / 3) * ((n : ℝ) * (N : ℝ)) ^ ((1 : ℝ) / 3) by positivity)
      (show 0 ≤ (a : ℝ) ^ ((7 : ℝ) / 3) * ((n : ℝ) * (N : ℝ)) ^ (-(1 : ℝ) / 3) by positivity)
    have ha_t1 : Real.sqrt ((a : ℝ) ^ ((2 : ℝ) / 3) * ((n : ℝ) * (N : ℝ)) ^ ((1 : ℝ) / 3)) =
        (a : ℝ) ^ ((1 : ℝ) / 3) * ((n : ℝ) * (N : ℝ)) ^ ((1 : ℝ) / 6) := by
      rw [Real.sqrt_eq_rpow, Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul ha0.le, ← Real.rpow_mul hMpos.le]
      norm_num
    have ha_t2 : Real.sqrt ((a : ℝ) ^ ((7 : ℝ) / 3) * ((n : ℝ) * (N : ℝ)) ^ (-(1 : ℝ) / 3)) =
        (a : ℝ) ^ ((7 : ℝ) / 6) * ((n : ℝ) * (N : ℝ)) ^ (-(1 : ℝ) / 6) := by
      rw [Real.sqrt_eq_rpow, Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul ha0.le, ← Real.rpow_mul hMpos.le]
      norm_num
    rw [ha_t1, ha_t2] at h1
    exact h1
  calc ‖∑ m ∈ Finset.Icc a b, z m‖
      ≤ Real.sqrt (16 * C_d + 8) *
          Real.sqrt ((a : ℝ) ^ ((2 : ℝ) / 3) * ((n : ℝ) * (N : ℝ)) ^ ((1 : ℝ) / 3) +
            (a : ℝ) ^ ((7 : ℝ) / 3) * ((n : ℝ) * (N : ℝ)) ^ (-(1 : ℝ) / 3)) := hsqrt
    _ ≤ (40 * Real.sqrt C_d + 4) *
          ((a : ℝ) ^ ((1 : ℝ) / 3) * ((n : ℝ) * (N : ℝ)) ^ ((1 : ℝ) / 6) +
            (a : ℝ) ^ ((7 : ℝ) / 6) * ((n : ℝ) * (N : ℝ)) ^ (-(1 : ℝ) / 6)) :=
        mul_le_mul hsqrt_c hsqrt_terms (Real.sqrt_nonneg _) (by positivity)

/-- Unconditional elimination of all hyperbola dyadic blocks with `a ≤ N ^ (167 / 416)`. -/
theorem abs_hyperbola_sawSum_block_le_of_le_167over416 :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N → ∀ a b : ℕ, 1 ≤ a → a ≤ b → b ≤ 2 * a →
      b ≤ Nat.sqrt N → (a : ℝ) ≤ (N : ℝ) ^ ((167 : ℝ) / 416) →
      |∑ m ∈ Finset.Icc a b, saw (hyperbolaPhase N m)| ≤ C * (N : ℝ) ^ ((131 : ℝ) / 416) := by
  let C₃ : ℝ := 40 * Real.sqrt (12 * (20 * 350208 + 20)) + 4
  let C_big : ℝ := 2 * (1 / Real.pi ^ 2 + 1 / 2) + (C₃ / Real.pi) * (8 * 3 ^ ((1 : ℝ) / 6) + 7) + 81
  refine ⟨C_big, by dsimp [C_big, C₃]; positivity, fun N hN a b ha hab hb2a hb ha_le => ?_⟩
  have hx : (0 : ℝ) < N := by positivity
  have hx1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hB1 : 1 ≤ (N : ℝ) ^ ((131 : ℝ) / 416) := Real.one_le_rpow hx1 (by norm_num)
  by_cases hsmall : (a : ℝ) ≤ (N : ℝ) ^ ((131 : ℝ) / 416)
  · have hs := (abs_sum_saw_Icc_le_of_small (hyperbolaPhase N) ha hb2a).trans hsmall
    have hC1 : 1 ≤ C_big := by
      dsimp [C_big, C₃]
      have hnn : 0 ≤ 2 * (1 / Real.pi ^ 2 + 1 / 2) +
          (40 * Real.sqrt (12 * (20 * 350208 + 20)) + 4) / Real.pi * (8 * 3 ^ ((1 : ℝ) / 6) + 7) := by
        positivity
      linarith
    calc |∑ m ∈ Finset.Icc a b, saw (hyperbolaPhase N m)|
        ≤ (N : ℝ) ^ ((131 : ℝ) / 416) := hs
      _ ≤ C_big * (N : ℝ) ^ ((131 : ℝ) / 416) := le_mul_of_one_le_left (by positivity) hC1
  · have hbig : (N : ℝ) ^ ((131 : ℝ) / 416) < (a : ℝ) := lt_of_not_ge hsmall
    by_cases hN6561 : N < 6561
    · have ha_lt : a ≤ 81 := by
        calc a ≤ b := hab
          _ ≤ Nat.sqrt N := hb
          _ ≤ Nat.sqrt 6561 := Nat.sqrt_le_sqrt hN6561.le
          _ = 81 := by norm_num
      have hs := abs_sum_saw_Icc_le_of_small (hyperbolaPhase N) ha hb2a
      have hC81 : (81 : ℝ) ≤ C_big := by
        dsimp [C_big, C₃]
        have hnn : 0 ≤ 2 * (1 / Real.pi ^ 2 + 1 / 2) +
            (40 * Real.sqrt (12 * (20 * 350208 + 20)) + 4) / Real.pi * (8 * 3 ^ ((1 : ℝ) / 6) + 7) := by
          positivity
        linarith
      calc |∑ m ∈ Finset.Icc a b, saw (hyperbolaPhase N m)|
          ≤ (a : ℝ) := hs
        _ ≤ 81 := by exact_mod_cast ha_lt
        _ ≤ C_big := hC81
        _ ≤ C_big * (N : ℝ) ^ ((131 : ℝ) / 416) := le_mul_of_one_le_right (by linarith) hB1
    · have hN_ge : 6561 ≤ N := not_lt.mp hN6561
      have hN_real : (6561 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_ge
      have ha2 : 2 ≤ a := by
        have h1 : (1 : ℝ) < (a : ℝ) := lt_of_le_of_lt hB1 hbig
        exact Nat.succ_le_of_lt (by exact_mod_cast h1)
      have ha0 : (0 : ℝ) < a := by positivity
      let K : ℕ := ⌈(a : ℝ) / (N : ℝ) ^ ((131 : ℝ) / 416)⌉₊ + 1
      have hdiv1 : 1 ≤ (a : ℝ) / (N : ℝ) ^ ((131 : ℝ) / 416) :=
        (one_le_div (by positivity)).mpr hbig.le
      have hK_ge : (a : ℝ) / (N : ℝ) ^ ((131 : ℝ) / 416) ≤ (K : ℝ) := by
        dsimp [K]
        push_cast
        linarith [Nat.le_ceil ((a : ℝ) / (N : ℝ) ^ ((131 : ℝ) / 416))]
      have hK_le : (K : ℝ) ≤ 3 * (a : ℝ) / (N : ℝ) ^ ((131 : ℝ) / 416) := by
        have h := ceil_add_one_le_three_mul hdiv1
        dsimp [K]
        linarith [show 3 * ((a : ℝ) / (N : ℝ) ^ ((131 : ℝ) / 416)) =
          3 * (a : ℝ) / (N : ℝ) ^ ((131 : ℝ) / 416) by ring]
      have hK2 : 2 ≤ K := by
        have h := Nat.one_le_ceil_iff.mpr (by linarith : 0 < (a : ℝ) / (N : ℝ) ^ ((131 : ℝ) / 416))
        exact Nat.succ_le_succ h
      have hKpos : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
      have hnN_le {n : ℕ} (hn_le : n ≤ K ^ 2) : (n : ℝ) * (N : ℝ) ≤ (a : ℝ) ^ 4 := by
        have h9 : (9 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 4) := by
          have h94 : (9 : ℝ) ^ 4 ≤ (N : ℝ) := by linarith
          calc (9 : ℝ) = ((9 : ℝ) ^ 4) ^ ((1 : ℝ) / 4) := by
                rw [← Real.rpow_natCast (9 : ℝ) 4, ← Real.rpow_mul (by norm_num)]
                norm_num
            _ ≤ (N : ℝ) ^ ((1 : ℝ) / 4) := Real.rpow_le_rpow (by positivity) h94 (by norm_num)
        have hK2_le : (n : ℝ) ≤ 9 * (a : ℝ) ^ 2 * (N : ℝ) ^ (-(131 : ℝ) / 208) := by
          have hnK : (n : ℝ) ≤ (K : ℝ) ^ 2 := by exact_mod_cast hn_le
          have hK2_r : (K : ℝ) ^ 2 ≤ (3 * (a : ℝ) / (N : ℝ) ^ ((131 : ℝ) / 416)) ^ 2 :=
            pow_le_pow_left₀ hKpos.le hK_le 2
          refine hnK.trans (hK2_r.trans_eq ?_)
          rw [div_pow, mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ ((131 : ℝ) / 416)) 2,
            ← Real.rpow_mul hx.le,
            show -(131 : ℝ) / 208 = -((131 : ℝ) / 416 * 2) by ring,
            Real.rpow_neg hx.le, div_eq_mul_inv]
          ring
        have hN_pow : (N : ℝ) ^ ((77 : ℝ) / 208) * (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (a : ℝ) ^ 2 := by
          have ha2_lb : (N : ℝ) ^ ((131 : ℝ) / 208) ≤ (a : ℝ) ^ 2 := by
            have h1 := pow_le_pow_left₀ (by positivity) hbig.le 2
            rw [← Real.rpow_natCast ((N : ℝ) ^ ((131 : ℝ) / 416)) 2, ← Real.rpow_mul hx.le] at h1
            norm_num at h1
            exact h1
          have hexp : (N : ℝ) ^ ((77 : ℝ) / 208) * (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (N : ℝ) ^ ((131 : ℝ) / 208) := by
            rw [← Real.rpow_add hx]
            exact Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
          exact hexp.trans ha2_lb
        calc (n : ℝ) * (N : ℝ)
            ≤ (9 * (a : ℝ) ^ 2 * (N : ℝ) ^ (-(131 : ℝ) / 208)) * (N : ℝ) := by gcongr
          _ = 9 * (a : ℝ) ^ 2 * ((N : ℝ) ^ (-(131 : ℝ) / 208) * (N : ℝ) ^ (1 : ℝ)) := by
              rw [Real.rpow_one]
              ring
          _ = 9 * (a : ℝ) ^ 2 * (N : ℝ) ^ ((77 : ℝ) / 208) := by
              rw [← Real.rpow_add hx]
              congr 2
              norm_num
          _ ≤ (N : ℝ) ^ ((1 : ℝ) / 4) * (a : ℝ) ^ 2 * (N : ℝ) ^ ((77 : ℝ) / 208) := by gcongr
          _ = (a : ℝ) ^ 2 * ((N : ℝ) ^ ((77 : ℝ) / 208) * (N : ℝ) ^ ((1 : ℝ) / 4)) := by ring
          _ ≤ (a : ℝ) ^ 2 * (a : ℝ) ^ 2 := by gcongr
          _ = (a : ℝ) ^ 4 := by ring
      have hcard : ((Finset.Icc a b).card : ℝ) ≤ 2 * (a : ℝ) := by
        have hc : (Finset.Icc a b).card ≤ 2 * a := by
          simp only [Nat.card_Icc]
          omega
        exact_mod_cast hc
      have hfirst : ((Finset.Icc a b).card : ℝ) / (K : ℝ) * (1 / Real.pi ^ 2 + 1 / 2) ≤
          2 * (1 / Real.pi ^ 2 + 1 / 2) * (N : ℝ) ^ ((131 : ℝ) / 416) := by
        have haK : (a : ℝ) / (K : ℝ) ≤ (N : ℝ) ^ ((131 : ℝ) / 416) := by
          rw [div_le_iff₀ hKpos]
          have h1 : (a : ℝ) ≤ (K : ℝ) * (N : ℝ) ^ ((131 : ℝ) / 416) :=
            (div_le_iff₀ (by positivity)).mp hK_ge
          linarith
        calc ((Finset.Icc a b).card : ℝ) / (K : ℝ) * (1 / Real.pi ^ 2 + 1 / 2)
            ≤ (2 * (a : ℝ)) / (K : ℝ) * (1 / Real.pi ^ 2 + 1 / 2) := by gcongr
          _ = 2 * (1 / Real.pi ^ 2 + 1 / 2) * ((a : ℝ) / (K : ℝ)) := by ring
          _ ≤ 2 * (1 / Real.pi ^ 2 + 1 / 2) * (N : ℝ) ^ ((131 : ℝ) / 416) := by gcongr
      let w : ℕ → ℝ := fun n => min (1 / (n : ℝ)) ((K : ℝ) / (n : ℝ) ^ 2)
      have hw0 (n : ℕ) : 0 ≤ w n := le_min (by positivity) (by positivity)
      have hsum_step : ∑ n ∈ Finset.Icc 1 (K ^ 2),
          w n * ‖∑ m ∈ Finset.Icc a b, e ((n : ℝ) * hyperbolaPhase N m)‖ ≤
          C₃ * ((a : ℝ) ^ ((1 : ℝ) / 3) * (N : ℝ) ^ ((1 : ℝ) / 6) * (8 * (K : ℝ) ^ ((1 : ℝ) / 6)) +
            (a : ℝ) ^ ((7 : ℝ) / 6) * (N : ℝ) ^ (-(1 : ℝ) / 6) * 7) := by
        calc ∑ n ∈ Finset.Icc 1 (K ^ 2),
              w n * ‖∑ m ∈ Finset.Icc a b, e ((n : ℝ) * hyperbolaPhase N m)‖
            ≤ ∑ n ∈ Finset.Icc 1 (K ^ 2),
                w n * (C₃ * ((a : ℝ) ^ ((1 : ℝ) / 3) * ((n : ℝ) * (N : ℝ)) ^ ((1 : ℝ) / 6) +
                  (a : ℝ) ^ ((7 : ℝ) / 6) * ((n : ℝ) * (N : ℝ)) ^ (-(1 : ℝ) / 6))) := by
              refine Finset.sum_le_sum fun n hn => ?_
              have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
              have hnK : n ≤ K ^ 2 := (Finset.mem_Icc.mp hn).2
              exact mul_le_mul_of_nonneg_left
                (norm_hyperbola_expSum_vdc3 hN ha2 hab hb2a hb hn1 (hnN_le hnK)) (hw0 n)
          _ = ∑ n ∈ Finset.Icc 1 (K ^ 2),
                (C₃ * ((a : ℝ) ^ ((1 : ℝ) / 3) * (N : ℝ) ^ ((1 : ℝ) / 6)) *
                    (w n * (n : ℝ) ^ ((1 : ℝ) / 6)) +
                  C₃ * ((a : ℝ) ^ ((7 : ℝ) / 6) * (N : ℝ) ^ (-(1 : ℝ) / 6)) *
                    (w n * (n : ℝ) ^ (-(1 : ℝ) / 6))) := by
              refine Finset.sum_congr rfl fun n _ => ?_
              have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
              rw [Real.mul_rpow hn0 hx.le, Real.mul_rpow hn0 hx.le]
              ring
          _ = C₃ * ((a : ℝ) ^ ((1 : ℝ) / 3) * (N : ℝ) ^ ((1 : ℝ) / 6) *
                  ∑ n ∈ Finset.Icc 1 (K ^ 2), w n * (n : ℝ) ^ ((1 : ℝ) / 6) +
                (a : ℝ) ^ ((7 : ℝ) / 6) * (N : ℝ) ^ (-(1 : ℝ) / 6) *
                  ∑ n ∈ Finset.Icc 1 (K ^ 2), w n * (n : ℝ) ^ (-(1 : ℝ) / 6)) := by
              rw [mul_add, Finset.sum_add_distrib]
              congr 1
              · rw [Finset.mul_sum, Finset.mul_sum]
                refine Finset.sum_congr rfl fun n _ => by ring
              · rw [Finset.mul_sum, Finset.mul_sum]
                refine Finset.sum_congr rfl fun n _ => by ring
          _ ≤ C₃ * ((a : ℝ) ^ ((1 : ℝ) / 3) * (N : ℝ) ^ ((1 : ℝ) / 6) * (8 * (K : ℝ) ^ ((1 : ℝ) / 6)) +
                (a : ℝ) ^ ((7 : ℝ) / 6) * (N : ℝ) ^ (-(1 : ℝ) / 6) * 7) := by
              gcongr
              · exact sum_weight_mul_rpow_sixth_le K (by omega)
              · exact sum_weight_mul_rpow_neg_sixth_le K (by omega)
      have hT1 : (a : ℝ) ^ ((1 : ℝ) / 3) * (N : ℝ) ^ ((1 : ℝ) / 6) * (8 * (K : ℝ) ^ ((1 : ℝ) / 6)) ≤
          8 * (3 : ℝ) ^ ((1 : ℝ) / 6) * (N : ℝ) ^ ((131 : ℝ) / 416) := by
        have hK6 : (K : ℝ) ^ ((1 : ℝ) / 6) ≤
            (3 : ℝ) ^ ((1 : ℝ) / 6) * (a : ℝ) ^ ((1 : ℝ) / 6) * (N : ℝ) ^ (-(131 : ℝ) / 2496) := by
          have h1 : (K : ℝ) ^ ((1 : ℝ) / 6) ≤ (3 * (a : ℝ) * (N : ℝ) ^ (-(131 : ℝ) / 416)) ^ ((1 : ℝ) / 6) := by
            refine Real.rpow_le_rpow hKpos.le ?_ (by norm_num)
            refine hK_le.trans_eq ?_
            rw [show -(131 : ℝ) / 416 = -((131 : ℝ) / 416) by ring, Real.rpow_neg hx.le,
              ← div_eq_mul_inv]
          refine h1.trans_eq ?_
          rw [Real.mul_rpow (by positivity) (by positivity),
            Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hx.le]
          ring_nf
        have ha12 : (a : ℝ) ^ ((1 : ℝ) / 2) ≤ (N : ℝ) ^ ((501 : ℝ) / 2496) := by
          calc (a : ℝ) ^ ((1 : ℝ) / 2) ≤ ((N : ℝ) ^ ((167 : ℝ) / 416)) ^ ((1 : ℝ) / 2) :=
                Real.rpow_le_rpow ha0.le ha_le (by norm_num)
            _ = (N : ℝ) ^ ((501 : ℝ) / 2496) := by
                rw [← Real.rpow_mul hx.le]
                norm_num
        calc (a : ℝ) ^ ((1 : ℝ) / 3) * (N : ℝ) ^ ((1 : ℝ) / 6) * (8 * (K : ℝ) ^ ((1 : ℝ) / 6))
            ≤ (a : ℝ) ^ ((1 : ℝ) / 3) * (N : ℝ) ^ ((1 : ℝ) / 6) *
                (8 * ((3 : ℝ) ^ ((1 : ℝ) / 6) * (a : ℝ) ^ ((1 : ℝ) / 6) * (N : ℝ) ^ (-(131 : ℝ) / 2496))) := by
              gcongr
          _ = 8 * (3 : ℝ) ^ ((1 : ℝ) / 6) *
                (((a : ℝ) ^ ((1 : ℝ) / 3) * (a : ℝ) ^ ((1 : ℝ) / 6)) *
                  ((N : ℝ) ^ ((1 : ℝ) / 6) * (N : ℝ) ^ (-(131 : ℝ) / 2496))) := by ring
          _ = 8 * (3 : ℝ) ^ ((1 : ℝ) / 6) * ((a : ℝ) ^ ((1 : ℝ) / 2) * (N : ℝ) ^ ((285 : ℝ) / 2496)) := by
              rw [← Real.rpow_add ha0, ← Real.rpow_add hx]
              norm_num
          _ ≤ 8 * (3 : ℝ) ^ ((1 : ℝ) / 6) * ((N : ℝ) ^ ((501 : ℝ) / 2496) * (N : ℝ) ^ ((285 : ℝ) / 2496)) := by
              gcongr
          _ = 8 * (3 : ℝ) ^ ((1 : ℝ) / 6) * (N : ℝ) ^ ((131 : ℝ) / 416) := by
              rw [← Real.rpow_add hx]
              congr 2
              norm_num
      have hT2 : (a : ℝ) ^ ((7 : ℝ) / 6) * (N : ℝ) ^ (-(1 : ℝ) / 6) * 7 ≤
          7 * (N : ℝ) ^ ((131 : ℝ) / 416) := by
        have ha76 : (a : ℝ) ^ ((7 : ℝ) / 6) ≤ (N : ℝ) ^ ((1169 : ℝ) / 2496) := by
          calc (a : ℝ) ^ ((7 : ℝ) / 6) ≤ ((N : ℝ) ^ ((167 : ℝ) / 416)) ^ ((7 : ℝ) / 6) :=
                Real.rpow_le_rpow ha0.le ha_le (by norm_num)
            _ = (N : ℝ) ^ ((1169 : ℝ) / 2496) := by
                rw [← Real.rpow_mul hx.le]
                norm_num
        calc (a : ℝ) ^ ((7 : ℝ) / 6) * (N : ℝ) ^ (-(1 : ℝ) / 6) * 7
            ≤ (N : ℝ) ^ ((1169 : ℝ) / 2496) * (N : ℝ) ^ (-(1 : ℝ) / 6) * 7 := by gcongr
          _ = 7 * ((N : ℝ) ^ ((1169 : ℝ) / 2496) * (N : ℝ) ^ (-(1 : ℝ) / 6)) := by ring
          _ = 7 * (N : ℝ) ^ ((753 : ℝ) / 2496) := by
              rw [← Real.rpow_add hx]
              norm_num
          _ ≤ 7 * (N : ℝ) ^ ((131 : ℝ) / 416) :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)) (by norm_num)
      have hsecond : (1 / Real.pi) * ∑ n ∈ Finset.Icc 1 (K ^ 2),
          w n * ‖∑ m ∈ Finset.Icc a b, e ((n : ℝ) * hyperbolaPhase N m)‖ ≤
          (C₃ / Real.pi) * (8 * 3 ^ ((1 : ℝ) / 6) + 7) * (N : ℝ) ^ ((131 : ℝ) / 416) := by
        have hpi : 0 ≤ (1 / Real.pi : ℝ) := by positivity
        calc (1 / Real.pi) * ∑ n ∈ Finset.Icc 1 (K ^ 2),
              w n * ‖∑ m ∈ Finset.Icc a b, e ((n : ℝ) * hyperbolaPhase N m)‖
            ≤ (1 / Real.pi) * (C₃ * (8 * (3 : ℝ) ^ ((1 : ℝ) / 6) * (N : ℝ) ^ ((131 : ℝ) / 416) +
                7 * (N : ℝ) ^ ((131 : ℝ) / 416))) := by
              refine mul_le_mul_of_nonneg_left (hsum_step.trans ?_) hpi
              exact mul_le_mul_of_nonneg_left (add_le_add hT1 hT2) (by dsimp [C₃]; positivity)
          _ = (C₃ / Real.pi) * (8 * 3 ^ ((1 : ℝ) / 6) + 7) * (N : ℝ) ^ ((131 : ℝ) / 416) := by ring
      have hsaw := abs_sum_saw_Icc_le_of_K (hyperbolaPhase N) a b K hK2
      calc |∑ m ∈ Finset.Icc a b, saw (hyperbolaPhase N m)|
          ≤ ((Finset.Icc a b).card : ℝ) / (K : ℝ) * (1 / Real.pi ^ 2 + 1 / 2) +
              (1 / Real.pi) * ∑ n ∈ Finset.Icc 1 (K ^ 2),
                w n * ‖∑ m ∈ Finset.Icc a b, e ((n : ℝ) * hyperbolaPhase N m)‖ := hsaw
        _ ≤ 2 * (1 / Real.pi ^ 2 + 1 / 2) * (N : ℝ) ^ ((131 : ℝ) / 416) +
              (C₃ / Real.pi) * (8 * 3 ^ ((1 : ℝ) / 6) + 7) * (N : ℝ) ^ ((131 : ℝ) / 416) := add_le_add hfirst hsecond
        _ ≤ C_big * (N : ℝ) ^ ((131 : ℝ) / 416) := by
            dsimp [C_big]
            nlinarith [show (0 : ℝ) ≤ (N : ℝ) ^ ((131 : ℝ) / 416) by positivity]

end HyperbolaSecondAndThirdDeriv

section TopBandReduction

/-- Sharp top-band bilinear exponential-sum hypothesis for the circle arc:
only blocks with `N ^ (601 / 1248) < a ≤ circleCut N` and frequencies
`a ^ (-2) * N ^ (235 / 208) < H ≤ K ^ 2` remain. -/
def HuxleyCircleTopBandBilinear (Λ : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N → ∀ a b : ℕ, 1 ≤ a → a ≤ b → b ≤ 2 * a →
    b ≤ circleCut N → (N : ℝ) ^ ((601 : ℝ) / 1248) < (a : ℝ) →
    let K : ℕ := ⌈(a : ℝ) / (N : ℝ) ^ ((131 : ℝ) / 416)⌉₊ + 1
    ∀ H H' : ℕ, 1 ≤ H → H ≤ H' → H' ≤ 2 * H → H' ≤ K ^ 2 →
      (a : ℝ) ^ (-2 : ℝ) * (N : ℝ) ^ ((235 : ℝ) / 208) < (H : ℝ) →
      ∀ η : ℕ → ℂ, (∀ n, ‖η n‖ ≤ 1) →
        min (1 / (H : ℝ)) ((K : ℝ) / (H : ℝ) ^ 2) *
          ‖∑ n ∈ Finset.Icc H H', η n * ∑ m ∈ Finset.Icc a b, e ((n : ℝ) * circlePhase N m)‖ ≤
          C * huxleyBound Λ N

/-- Sharp top-band bilinear exponential-sum hypothesis for the hyperbola:
only blocks with `N ^ (167 / 416) < a ≤ sqrt N` and frequencies
`a * N ^ (-77 / 208) < H ≤ K ^ 2` remain. -/
def HuxleyHyperbolaTopBandBilinear (Λ : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N → ∀ a b : ℕ, 2 ≤ a → a ≤ b → b ≤ 2 * a →
    b ≤ Nat.sqrt N → (N : ℝ) ^ ((167 : ℝ) / 416) < (a : ℝ) →
    let K : ℕ := ⌈(a : ℝ) / (N : ℝ) ^ ((131 : ℝ) / 416)⌉₊ + 1
    ∀ H H' : ℕ, 1 ≤ H → H ≤ H' → H' ≤ 2 * H → H' ≤ K ^ 2 →
      (a : ℝ) * (N : ℝ) ^ (-(77 : ℝ) / 208) < (H : ℝ) →
      ∀ η : ℕ → ℂ, (∀ n, ‖η n‖ ≤ 1) →
        min (1 / (H : ℝ)) ((K : ℝ) / (H : ℝ) ^ 2) *
          ‖∑ n ∈ Finset.Icc H H', η n * ∑ m ∈ Finset.Icc a b, e ((n : ℝ) * hyperbolaPhase N m)‖ ≤
          C * huxleyBound Λ N

/-- Circle-arc dyadic bound follows from the sharp top-band bilinear hypothesis. -/
theorem huxleyCircleDyadic_of_topBandBilinear {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (h : HuxleyCircleTopBandBilinear Λ) : HuxleyCircleDyadic (Λ + 1) := by
  obtain ⟨C_small, hC_small, h_small⟩ := abs_circle_sawSum_block_le_of_le_601over1248
  obtain ⟨C_tb, hC_tb, h_tb⟩ := h
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let C_tot : ℝ :=
    C_small * (Real.log 2) ^ (-(Λ + 1)) +
    (2 * (1 / Real.pi ^ 2 + 1 / 2)) * (Real.log 2) ^ (-(Λ + 1)) +
    (720 / Real.pi) * (7 / Real.log 2) * (Real.log 2) ^ (-Λ) +
    (C_tb / Real.pi) * (7 / Real.log 2)
  refine ⟨C_tot, by dsimp [C_tot]; positivity, fun N hN a b ha hab hb2a hb => ?_⟩
  have hx : (0 : ℝ) < N := by positivity
  have hx1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have ha0 : (0 : ℝ) < a := by exact_mod_cast ha
  have hHux_nn : 0 ≤ huxleyBound (Λ + 1) N := huxleyBound_nonneg (Λ + 1) N
  by_cases ha_le : (a : ℝ) ≤ (N : ℝ) ^ ((601 : ℝ) / 1248)
  · have h1 := h_small N hN a b ha hab hb2a hb ha_le
    have h2 := rpow_131_le_huxleyBound (by linarith : 0 ≤ Λ + 1) hN
    have h3 : C_small * (N : ℝ) ^ ((131 : ℝ) / 416) ≤
        C_small * (Real.log 2) ^ (-(Λ + 1)) * huxleyBound (Λ + 1) N := by
      calc C_small * (N : ℝ) ^ ((131 : ℝ) / 416)
          ≤ C_small * ((Real.log 2) ^ (-(Λ + 1)) * huxleyBound (Λ + 1) N) :=
            mul_le_mul_of_nonneg_left h2 hC_small.le
        _ = C_small * (Real.log 2) ^ (-(Λ + 1)) * huxleyBound (Λ + 1) N := by ring
    refine h1.trans (h3.trans ?_)
    have hrem : 0 ≤ ((2 * (1 / Real.pi ^ 2 + 1 / 2)) * (Real.log 2) ^ (-(Λ + 1)) +
        (720 / Real.pi) * (7 / Real.log 2) * (Real.log 2) ^ (-Λ) +
        (C_tb / Real.pi) * (7 / Real.log 2)) * huxleyBound (Λ + 1) N := by
      apply mul_nonneg _ hHux_nn
      positivity
    dsimp [C_tot]
    linarith
  · have ha_big : (N : ℝ) ^ ((601 : ℝ) / 1248) < (a : ℝ) := lt_of_not_ge ha_le
    have ha_131 : (N : ℝ) ^ ((131 : ℝ) / 416) < (a : ℝ) := by
      have hle : (N : ℝ) ^ ((131 : ℝ) / 416) ≤ (N : ℝ) ^ ((601 : ℝ) / 1248) :=
        Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
      exact lt_of_le_of_lt hle ha_big
    let K : ℕ := ⌈(a : ℝ) / (N : ℝ) ^ ((131 : ℝ) / 416)⌉₊ + 1
    have hK2 : 2 ≤ K := by
      have h1 := Nat.one_le_ceil_iff.mpr (div_pos ha0 (Real.rpow_pos_of_pos hx ((131 : ℝ) / 416)))
      exact Nat.succ_le_succ h1
    have hKpos : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
    have haK : (a : ℝ) / (N : ℝ) ^ ((131 : ℝ) / 416) ≤ (K : ℝ) := by
      dsimp [K]
      push_cast
      linarith [Nat.le_ceil ((a : ℝ) / (N : ℝ) ^ ((131 : ℝ) / 416))]
    have hcard : ((Finset.Icc a b).card : ℝ) ≤ 2 * (a : ℝ) := by
      have hc : (Finset.Icc a b).card ≤ 2 * a := by
        simp only [Nat.card_Icc]
        omega
      exact_mod_cast hc
    have hfirst : ((Finset.Icc a b).card : ℝ) / (K : ℝ) * (1 / Real.pi ^ 2 + 1 / 2) ≤
        (2 * (1 / Real.pi ^ 2 + 1 / 2)) * (Real.log 2) ^ (-(Λ + 1)) * huxleyBound (Λ + 1) N := by
      have ha_over_K : (a : ℝ) / (K : ℝ) ≤ (N : ℝ) ^ ((131 : ℝ) / 416) := by
        rw [div_le_iff₀ hKpos]
        have h1 : (a : ℝ) ≤ (K : ℝ) * (N : ℝ) ^ ((131 : ℝ) / 416) :=
          (div_le_iff₀ (Real.rpow_pos_of_pos hx _)).mp haK
        linarith
      have h2 := rpow_131_le_huxleyBound (by linarith : 0 ≤ Λ + 1) hN
      calc ((Finset.Icc a b).card : ℝ) / (K : ℝ) * (1 / Real.pi ^ 2 + 1 / 2)
          ≤ (2 * (a : ℝ)) / (K : ℝ) * (1 / Real.pi ^ 2 + 1 / 2) := by gcongr
        _ = 2 * (1 / Real.pi ^ 2 + 1 / 2) * ((a : ℝ) / (K : ℝ)) := by ring
        _ ≤ 2 * (1 / Real.pi ^ 2 + 1 / 2) * (N : ℝ) ^ ((131 : ℝ) / 416) := by gcongr
        _ ≤ 2 * (1 / Real.pi ^ 2 + 1 / 2) * ((Real.log 2) ^ (-(Λ + 1)) * huxleyBound (Λ + 1) N) := by
            gcongr
        _ = (2 * (1 / Real.pi ^ 2 + 1 / 2)) * (Real.log 2) ^ (-(Λ + 1)) * huxleyBound (Λ + 1) N := by
            ring
    let w : ℕ → ℝ := fun n => min (1 / (n : ℝ)) ((K : ℝ) / (n : ℝ) ^ 2)
    let S : ℕ → ℂ := fun n => ∑ m ∈ Finset.Icc a b, e ((n : ℝ) * circlePhase N m)
    let L : ℕ := ⌊(a : ℝ) ^ (-2 : ℝ) * (N : ℝ) ^ ((235 : ℝ) / 208)⌋₊
    let L' : ℕ := min L (K ^ 2)
    have hsplit_sum :
        ∑ n ∈ Finset.Icc 1 (K ^ 2), w n * ‖S n‖ =
        ∑ n ∈ Finset.Icc 1 L', w n * ‖S n‖ + ∑ n ∈ Finset.Icc (L' + 1) (K ^ 2), w n * ‖S n‖ := by
      have hU : Finset.Icc 1 (K ^ 2) = Finset.Icc 1 L' ∪ Finset.Icc (L' + 1) (K ^ 2) := by
        ext n
        simp only [Finset.mem_union, Finset.mem_Icc]
        have hL' : L' ≤ K ^ 2 := min_le_right _ _
        omega
      have hD : Disjoint (Finset.Icc 1 L') (Finset.Icc (L' + 1) (K ^ 2)) := by
        rw [Finset.disjoint_left]
        intro n h1 h2
        simp only [Finset.mem_Icc] at h1 h2
        omega
      rw [hU, Finset.sum_union hD]
    have haN : a ≤ N := (hab.trans hb).trans (circleCut_le N hN)
    have hlog_K2 := natLog_K_sq_add_one_le hN haN ha_131
    have hK2_pos : 1 ≤ K ^ 2 := by nlinarith
    have hK_le_N6 : K ^ 2 ≤ N ^ 6 := by
      have hB1 : 1 ≤ (N : ℝ) ^ ((131 : ℝ) / 416) := Real.one_le_rpow hx1 (by norm_num)
      have hdiv1 : 1 ≤ (a : ℝ) / (N : ℝ) ^ ((131 : ℝ) / 416) := (one_le_div (by positivity)).mpr ha_131.le
      have hK3a : (K : ℝ) ≤ 3 * (a : ℝ) / (N : ℝ) ^ ((131 : ℝ) / 416) := by
        have h := ceil_add_one_le_three_mul hdiv1
        dsimp [K]
        linarith [show 3 * ((a : ℝ) / (N : ℝ) ^ ((131 : ℝ) / 416)) =
          3 * (a : ℝ) / (N : ℝ) ^ ((131 : ℝ) / 416) by ring]
      have hK3N : (K : ℝ) ≤ 3 * (N : ℝ) := by
        have h1 : 3 * (a : ℝ) / (N : ℝ) ^ ((131 : ℝ) / 416) ≤ 3 * (a : ℝ) :=
          div_le_self (by positivity) hB1
        have h2 : (a : ℝ) ≤ N := by exact_mod_cast haN
        linarith
      have h1 : ((K ^ 2 : ℕ) : ℝ) ≤ (3 * (N : ℝ)) ^ 2 := by
        push_cast
        exact pow_le_pow_left₀ hKpos.le hK3N 2
      have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
      have h3 : (9 : ℝ) ≤ (N : ℝ) ^ 4 := by
        have h16 : (16 : ℝ) ≤ (N : ℝ) ^ 4 := by
          calc (16 : ℝ) = 2 ^ 4 := by norm_num
            _ ≤ (N : ℝ) ^ 4 := pow_le_pow_left₀ (by norm_num) hN2 4
        linarith
      have h9N : (3 * (N : ℝ)) ^ 2 ≤ (N : ℝ) ^ 6 := by nlinarith
      exact_mod_cast (h1.trans h9N)
    have hlow_sum : ∑ n ∈ Finset.Icc 1 L', w n * ‖S n‖ ≤
        720 * (7 / Real.log 2) * (Real.log 2) ^ (-Λ) * huxleyBound (Λ + 1) N := by
      have hL'_le : L' ≤ K ^ 2 := min_le_right _ _
      have hterm : ∑ n ∈ Finset.Icc 1 L', w n * ‖S n‖ ≤
          ∑ n ∈ Finset.Icc 1 L', (1 / (n : ℝ)) * (720 * (N : ℝ) ^ ((131 : ℝ) / 416)) := by
        refine Finset.sum_le_sum fun n hn => ?_
        have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
        have hnL' : n ≤ L' := (Finset.mem_Icc.mp hn).2
        have hnL : (n : ℝ) ≤ (a : ℝ) ^ (-2 : ℝ) * (N : ℝ) ^ ((235 : ℝ) / 208) := by
          have h1 : (n : ℝ) ≤ (L : ℝ) := by exact_mod_cast (hnL'.trans (min_le_left _ _))
          exact h1.trans (Nat.floor_le (by positivity))
        have hw_le : w n ≤ 1 / (n : ℝ) := min_le_left _ _
        have hS_le : ‖S n‖ ≤ 720 * (N : ℝ) ^ ((131 : ℝ) / 416) :=
          norm_circle_expSum_le_of_lowFreq hN ha hab hb2a hb hn1 hnL
        exact mul_le_mul hw_le hS_le (norm_nonneg _) (by positivity)
      have hinv : ∑ n ∈ Finset.Icc 1 L', (1 / (n : ℝ)) ≤ 1 + 6 * Real.log (N : ℝ) := by
        by_cases hL0 : L' = 0
        · rw [hL0]
          simp only [Finset.Icc_eq_empty_of_lt (by norm_num : 1 > 0), Finset.sum_empty]
          have hlog0 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hx1
          linarith
        · have hL1 : 1 ≤ L' := Nat.one_le_iff_ne_zero.mpr hL0
          have h1 := sum_Icc_inv_le L' hL1
          have hLN6 : (L' : ℝ) ≤ (N : ℝ) ^ 6 := by
            exact_mod_cast hL'_le.trans hK_le_N6
          have hlog_le : Real.log (L' : ℝ) ≤ 6 * Real.log (N : ℝ) := by
            have h := Real.log_le_log (by exact_mod_cast hL1) hLN6
            rwa [Real.log_pow, Nat.cast_ofNat] at h
          linarith
      have h16log : 1 + 6 * Real.log (N : ℝ) ≤ (7 / Real.log 2) * Real.log (N : ℝ) := by
        have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
        have hlogN_ge : Real.log 2 ≤ Real.log (N : ℝ) := Real.log_le_log (by norm_num) hN2
        have h1 : (1 : ℝ) ≤ Real.log (N : ℝ) / Real.log 2 := (one_le_div hlog2).mpr hlogN_ge
        have h6 : 6 * Real.log (N : ℝ) ≤ 6 * (Real.log (N : ℝ) / Real.log 2) := by
          have hlog2_le1 : Real.log 2 ≤ 1 := by
            have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
            linarith
          have hinv1 : 1 ≤ 1 / Real.log 2 := (one_le_div hlog2).mpr hlog2_le1
          have hlogN0 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hx1
          rw [div_eq_mul_one_div]
          nlinarith
        have hsum := add_le_add h1 h6
        refine hsum.trans_eq ?_
        field_simp [hlog2.ne']
        ring
      have hHux := rpow_131_mul_log_le_huxleyBound hΛ hN
      calc ∑ n ∈ Finset.Icc 1 L', w n * ‖S n‖
          ≤ ∑ n ∈ Finset.Icc 1 L', (1 / (n : ℝ)) * (720 * (N : ℝ) ^ ((131 : ℝ) / 416)) := hterm
        _ = 720 * (N : ℝ) ^ ((131 : ℝ) / 416) * ∑ n ∈ Finset.Icc 1 L', (1 / (n : ℝ)) := by
            rw [← Finset.sum_mul]
            ring
        _ ≤ 720 * (N : ℝ) ^ ((131 : ℝ) / 416) * ((7 / Real.log 2) * Real.log (N : ℝ)) := by
            gcongr
            exact hinv.trans h16log
        _ = 720 * (7 / Real.log 2) * ((N : ℝ) ^ ((131 : ℝ) / 416) * Real.log (N : ℝ)) := by ring
        _ ≤ 720 * (7 / Real.log 2) * ((Real.log 2) ^ (-Λ) * huxleyBound (Λ + 1) N) := by
            gcongr
        _ = 720 * (7 / Real.log 2) * (Real.log 2) ^ (-Λ) * huxleyBound (Λ + 1) N := by ring
    have htb_sum : ∑ n ∈ Finset.Icc (L' + 1) (K ^ 2), w n * ‖S n‖ ≤
        C_tb * (7 / Real.log 2) * huxleyBound (Λ + 1) N := by
      have hdy := sum_nonneg_Icc_le_of_dyadic (fun n => w n * ‖S n‖)
        (fun n => mul_nonneg (le_min (by positivity) (by positivity)) (norm_nonneg _))
        (L' + 1) (by omega) (C_tb * huxleyBound Λ N)
        (mul_nonneg hC_tb.le (huxleyBound_nonneg Λ N)) (K ^ 2) (fun H H' hLH hHH' h2H hHK => ?_)
      · calc ∑ n ∈ Finset.Icc (L' + 1) (K ^ 2), w n * ‖S n‖
            ≤ C_tb * huxleyBound Λ N * ((Nat.log 2 (K ^ 2) : ℝ) + 1) := hdy
          _ ≤ C_tb * huxleyBound Λ N * ((7 / Real.log 2) * Real.log (N : ℝ)) := by
              gcongr
              exact mul_nonneg hC_tb.le (huxleyBound_nonneg Λ N)
          _ = C_tb * (7 / Real.log 2) * (huxleyBound Λ N * Real.log (N : ℝ)) := by ring
          _ = C_tb * (7 / Real.log 2) * huxleyBound (Λ + 1) N := by
              rw [huxleyBound_add_one Λ N hN]
      · have hH1 : 1 ≤ H := by omega
        have hHpos : (0 : ℝ) < H := by exact_mod_cast hH1
        have hH_gt : (a : ℝ) ^ (-2 : ℝ) * (N : ℝ) ^ ((235 : ℝ) / 208) < (H : ℝ) := by
          have hL_eq : L' = L := min_eq_left (by omega : L ≤ K ^ 2)
          rw [hL_eq] at hLH
          have hH_ge : (L : ℝ) + 1 ≤ (H : ℝ) := by exact_mod_cast hLH
          exact lt_of_lt_of_le (Nat.lt_floor_add_one _) hH_ge
        obtain ⟨η, hη_unit, hη_eq⟩ := sum_norm_eq_norm_sum_mul_unit (Finset.Icc H H') S
        have htb_bd := h_tb N hN a b ha hab hb2a hb ha_big H H' hH1 hHH' h2H hHK hH_gt
          η (fun n => (hη_unit n).le)
        have hw_le {n : ℕ} (hn : n ∈ Finset.Icc H H') :
            w n ≤ min (1 / (H : ℝ)) ((K : ℝ) / (H : ℝ) ^ 2) := by
          have hnH : (H : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
          exact min_le_min (one_div_le_one_div_of_le hHpos hnH)
            (div_le_div_of_nonneg_left hKpos.le (sq_pos_of_pos hHpos) (pow_le_pow_left₀ hHpos.le hnH 2))
        calc ∑ n ∈ Finset.Icc H H', w n * ‖S n‖
            ≤ ∑ n ∈ Finset.Icc H H', min (1 / (H : ℝ)) ((K : ℝ) / (H : ℝ) ^ 2) * ‖S n‖ := by
              refine Finset.sum_le_sum fun n hn => ?_
              exact mul_le_mul_of_nonneg_right (hw_le hn) (norm_nonneg _)
          _ = min (1 / (H : ℝ)) ((K : ℝ) / (H : ℝ) ^ 2) * ∑ n ∈ Finset.Icc H H', ‖S n‖ := by
              rw [Finset.mul_sum]
          _ = min (1 / (H : ℝ)) ((K : ℝ) / (H : ℝ) ^ 2) * ‖∑ n ∈ Finset.Icc H H', η n * S n‖ := by
              rw [hη_eq]
          _ ≤ C_tb * huxleyBound Λ N := htb_bd
    have hsaw := abs_sum_saw_Icc_le_of_K (circlePhase N) a b K hK2
    change |∑ m ∈ Finset.Icc a b, saw (circlePhase N m)| ≤
        ((Finset.Icc a b).card : ℝ) / (K : ℝ) * (1 / Real.pi ^ 2 + 1 / 2) +
          (1 / Real.pi) * ∑ n ∈ Finset.Icc 1 (K ^ 2), w n * ‖S n‖ at hsaw
    rw [hsplit_sum] at hsaw
    have hC_eq :
        (2 * (1 / Real.pi ^ 2 + 1 / 2)) * (Real.log 2) ^ (-(Λ + 1)) * huxleyBound (Λ + 1) N +
          (1 / Real.pi) * (720 * (7 / Real.log 2) * (Real.log 2) ^ (-Λ) * huxleyBound (Λ + 1) N +
            C_tb * (7 / Real.log 2) * huxleyBound (Λ + 1) N) =
        ((2 * (1 / Real.pi ^ 2 + 1 / 2)) * (Real.log 2) ^ (-(Λ + 1)) +
          (720 / Real.pi) * (7 / Real.log 2) * (Real.log 2) ^ (-Λ) +
          (C_tb / Real.pi) * (7 / Real.log 2)) * huxleyBound (Λ + 1) N := by ring
    calc |∑ m ∈ Finset.Icc a b, saw (circlePhase N m)|
        ≤ (2 * (1 / Real.pi ^ 2 + 1 / 2)) * (Real.log 2) ^ (-(Λ + 1)) * huxleyBound (Λ + 1) N +
            (1 / Real.pi) * (720 * (7 / Real.log 2) * (Real.log 2) ^ (-Λ) * huxleyBound (Λ + 1) N +
              C_tb * (7 / Real.log 2) * huxleyBound (Λ + 1) N) := by
          refine hsaw.trans (add_le_add hfirst ?_)
          exact mul_le_mul_of_nonneg_left (add_le_add hlow_sum htb_sum) (by positivity)
      _ = ((2 * (1 / Real.pi ^ 2 + 1 / 2)) * (Real.log 2) ^ (-(Λ + 1)) +
            (720 / Real.pi) * (7 / Real.log 2) * (Real.log 2) ^ (-Λ) +
            (C_tb / Real.pi) * (7 / Real.log 2)) * huxleyBound (Λ + 1) N := hC_eq
      _ ≤ C_tot * huxleyBound (Λ + 1) N := by
          have hnn : 0 ≤ C_small * (Real.log 2) ^ (-(Λ + 1)) * huxleyBound (Λ + 1) N := by
            exact mul_nonneg (mul_nonneg hC_small.le (by positivity)) hHux_nn
          dsimp [C_tot]
          linarith

/-- Hyperbola dyadic bound follows from the sharp top-band bilinear hypothesis. -/
theorem huxleyHyperbolaDyadic_of_topBandBilinear {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (h : HuxleyHyperbolaTopBandBilinear Λ) : HuxleyHyperbolaDyadic (Λ + 1) := by
  obtain ⟨C_small, hC_small, h_small⟩ := abs_hyperbola_sawSum_block_le_of_le_167over416
  obtain ⟨C_tb, hC_tb, h_tb⟩ := h
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let C_tot : ℝ :=
    C_small * (Real.log 2) ^ (-(Λ + 1)) +
    (2 * (1 / Real.pi ^ 2 + 1 / 2)) * (Real.log 2) ^ (-(Λ + 1)) +
    (5200 / Real.pi) * (7 / Real.log 2) * (Real.log 2) ^ (-Λ) +
    (C_tb / Real.pi) * (7 / Real.log 2)
  refine ⟨C_tot, by dsimp [C_tot]; positivity, fun N hN a b ha hab hb2a hb => ?_⟩
  have hx : (0 : ℝ) < N := by positivity
  have hx1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hHux_nn : 0 ≤ huxleyBound (Λ + 1) N := huxleyBound_nonneg (Λ + 1) N
  by_cases ha_le : (a : ℝ) ≤ (N : ℝ) ^ ((167 : ℝ) / 416)
  · have h1 := h_small N hN a b ha hab hb2a hb ha_le
    have h2 := rpow_131_le_huxleyBound (by linarith : 0 ≤ Λ + 1) hN
    have h3 : C_small * (N : ℝ) ^ ((131 : ℝ) / 416) ≤
        C_small * (Real.log 2) ^ (-(Λ + 1)) * huxleyBound (Λ + 1) N := by
      calc C_small * (N : ℝ) ^ ((131 : ℝ) / 416)
          ≤ C_small * ((Real.log 2) ^ (-(Λ + 1)) * huxleyBound (Λ + 1) N) :=
            mul_le_mul_of_nonneg_left h2 hC_small.le
        _ = C_small * (Real.log 2) ^ (-(Λ + 1)) * huxleyBound (Λ + 1) N := by ring
    refine h1.trans (h3.trans ?_)
    have hrem : 0 ≤ ((2 * (1 / Real.pi ^ 2 + 1 / 2)) * (Real.log 2) ^ (-(Λ + 1)) +
        (5200 / Real.pi) * (7 / Real.log 2) * (Real.log 2) ^ (-Λ) +
        (C_tb / Real.pi) * (7 / Real.log 2)) * huxleyBound (Λ + 1) N := by
      apply mul_nonneg _ hHux_nn
      positivity
    dsimp [C_tot]
    linarith
  · have ha_big : (N : ℝ) ^ ((167 : ℝ) / 416) < (a : ℝ) := lt_of_not_ge ha_le
    have hB1 : 1 ≤ (N : ℝ) ^ ((167 : ℝ) / 416) := Real.one_le_rpow hx1 (by norm_num)
    have ha2 : 2 ≤ a := by
      have h1 : (1 : ℝ) < (a : ℝ) := lt_of_le_of_lt hB1 ha_big
      exact Nat.succ_le_of_lt (by exact_mod_cast h1)
    have ha0 : (0 : ℝ) < a := by exact_mod_cast ha
    have ha_131 : (N : ℝ) ^ ((131 : ℝ) / 416) < (a : ℝ) := by
      have hle : (N : ℝ) ^ ((131 : ℝ) / 416) ≤ (N : ℝ) ^ ((167 : ℝ) / 416) :=
        Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
      exact lt_of_le_of_lt hle ha_big
    let K : ℕ := ⌈(a : ℝ) / (N : ℝ) ^ ((131 : ℝ) / 416)⌉₊ + 1
    have hK2 : 2 ≤ K := by
      have h1 := Nat.one_le_ceil_iff.mpr (div_pos ha0 (Real.rpow_pos_of_pos hx ((131 : ℝ) / 416)))
      exact Nat.succ_le_succ h1
    have hKpos : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
    have haK : (a : ℝ) / (N : ℝ) ^ ((131 : ℝ) / 416) ≤ (K : ℝ) := by
      dsimp [K]
      push_cast
      linarith [Nat.le_ceil ((a : ℝ) / (N : ℝ) ^ ((131 : ℝ) / 416))]
    have hcard : ((Finset.Icc a b).card : ℝ) ≤ 2 * (a : ℝ) := by
      have hc : (Finset.Icc a b).card ≤ 2 * a := by
        simp only [Nat.card_Icc]
        omega
      exact_mod_cast hc
    have hfirst : ((Finset.Icc a b).card : ℝ) / (K : ℝ) * (1 / Real.pi ^ 2 + 1 / 2) ≤
        (2 * (1 / Real.pi ^ 2 + 1 / 2)) * (Real.log 2) ^ (-(Λ + 1)) * huxleyBound (Λ + 1) N := by
      have ha_over_K : (a : ℝ) / (K : ℝ) ≤ (N : ℝ) ^ ((131 : ℝ) / 416) := by
        rw [div_le_iff₀ hKpos]
        have h1 : (a : ℝ) ≤ (K : ℝ) * (N : ℝ) ^ ((131 : ℝ) / 416) :=
          (div_le_iff₀ (Real.rpow_pos_of_pos hx _)).mp haK
        linarith
      have h2 := rpow_131_le_huxleyBound (by linarith : 0 ≤ Λ + 1) hN
      calc ((Finset.Icc a b).card : ℝ) / (K : ℝ) * (1 / Real.pi ^ 2 + 1 / 2)
          ≤ (2 * (a : ℝ)) / (K : ℝ) * (1 / Real.pi ^ 2 + 1 / 2) := by gcongr
        _ = 2 * (1 / Real.pi ^ 2 + 1 / 2) * ((a : ℝ) / (K : ℝ)) := by ring
        _ ≤ 2 * (1 / Real.pi ^ 2 + 1 / 2) * (N : ℝ) ^ ((131 : ℝ) / 416) := by gcongr
        _ ≤ 2 * (1 / Real.pi ^ 2 + 1 / 2) * ((Real.log 2) ^ (-(Λ + 1)) * huxleyBound (Λ + 1) N) := by
            gcongr
        _ = (2 * (1 / Real.pi ^ 2 + 1 / 2)) * (Real.log 2) ^ (-(Λ + 1)) * huxleyBound (Λ + 1) N := by
            ring
    let w : ℕ → ℝ := fun n => min (1 / (n : ℝ)) ((K : ℝ) / (n : ℝ) ^ 2)
    let S : ℕ → ℂ := fun n => ∑ m ∈ Finset.Icc a b, e ((n : ℝ) * hyperbolaPhase N m)
    let L : ℕ := ⌊(a : ℝ) * (N : ℝ) ^ (-(77 : ℝ) / 208)⌋₊
    let L' : ℕ := min L (K ^ 2)
    have hsplit_sum :
        ∑ n ∈ Finset.Icc 1 (K ^ 2), w n * ‖S n‖ =
        ∑ n ∈ Finset.Icc 1 L', w n * ‖S n‖ + ∑ n ∈ Finset.Icc (L' + 1) (K ^ 2), w n * ‖S n‖ := by
      have hU : Finset.Icc 1 (K ^ 2) = Finset.Icc 1 L' ∪ Finset.Icc (L' + 1) (K ^ 2) := by
        ext n
        simp only [Finset.mem_union, Finset.mem_Icc]
        have hL' : L' ≤ K ^ 2 := min_le_right _ _
        omega
      have hD : Disjoint (Finset.Icc 1 L') (Finset.Icc (L' + 1) (K ^ 2)) := by
        rw [Finset.disjoint_left]
        intro n h1 h2
        simp only [Finset.mem_Icc] at h1 h2
        omega
      rw [hU, Finset.sum_union hD]
    have haN : a ≤ N := (hab.trans hb).trans (Nat.sqrt_le_self N)
    have hlog_K2 := natLog_K_sq_add_one_le hN haN ha_131
    have hK_le_N6 : K ^ 2 ≤ N ^ 6 := by
      have hB131 : 1 ≤ (N : ℝ) ^ ((131 : ℝ) / 416) := Real.one_le_rpow hx1 (by norm_num)
      have hdiv1 : 1 ≤ (a : ℝ) / (N : ℝ) ^ ((131 : ℝ) / 416) := (one_le_div (by positivity)).mpr ha_131.le
      have hK3a : (K : ℝ) ≤ 3 * (a : ℝ) / (N : ℝ) ^ ((131 : ℝ) / 416) := by
        have h := ceil_add_one_le_three_mul hdiv1
        dsimp [K]
        linarith [show 3 * ((a : ℝ) / (N : ℝ) ^ ((131 : ℝ) / 416)) =
          3 * (a : ℝ) / (N : ℝ) ^ ((131 : ℝ) / 416) by ring]
      have hK3N : (K : ℝ) ≤ 3 * (N : ℝ) := by
        have h1 : 3 * (a : ℝ) / (N : ℝ) ^ ((131 : ℝ) / 416) ≤ 3 * (a : ℝ) :=
          div_le_self (by positivity) hB131
        have h2 : (a : ℝ) ≤ N := by exact_mod_cast haN
        linarith
      have h1 : ((K ^ 2 : ℕ) : ℝ) ≤ (3 * (N : ℝ)) ^ 2 := by
        push_cast
        exact pow_le_pow_left₀ hKpos.le hK3N 2
      have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
      have h3 : (9 : ℝ) ≤ (N : ℝ) ^ 4 := by
        have h16 : (16 : ℝ) ≤ (N : ℝ) ^ 4 := by
          calc (16 : ℝ) = 2 ^ 4 := by norm_num
            _ ≤ (N : ℝ) ^ 4 := pow_le_pow_left₀ (by norm_num) hN2 4
        linarith
      have h9N : (3 * (N : ℝ)) ^ 2 ≤ (N : ℝ) ^ 6 := by nlinarith
      exact_mod_cast (h1.trans h9N)
    have hlow_sum : ∑ n ∈ Finset.Icc 1 L', w n * ‖S n‖ ≤
        5200 * (7 / Real.log 2) * (Real.log 2) ^ (-Λ) * huxleyBound (Λ + 1) N := by
      have hL'_le : L' ≤ K ^ 2 := min_le_right _ _
      have hterm : ∑ n ∈ Finset.Icc 1 L', w n * ‖S n‖ ≤
          ∑ n ∈ Finset.Icc 1 L', (1 / (n : ℝ)) * (5200 * (N : ℝ) ^ ((131 : ℝ) / 416)) := by
        refine Finset.sum_le_sum fun n hn => ?_
        have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
        have hnL' : n ≤ L' := (Finset.mem_Icc.mp hn).2
        have hnL : (n : ℝ) ≤ (a : ℝ) * (N : ℝ) ^ (-(77 : ℝ) / 208) := by
          have h1 : (n : ℝ) ≤ (L : ℝ) := by exact_mod_cast (hnL'.trans (min_le_left _ _))
          exact h1.trans (Nat.floor_le (by positivity))
        have hw_le : w n ≤ 1 / (n : ℝ) := min_le_left _ _
        have hS_le : ‖S n‖ ≤ 5200 * (N : ℝ) ^ ((131 : ℝ) / 416) :=
          norm_hyperbola_expSum_le_of_lowFreq hN ha2 hab hb2a hb hn1 hnL
        exact mul_le_mul hw_le hS_le (norm_nonneg _) (by positivity)
      have hinv : ∑ n ∈ Finset.Icc 1 L', (1 / (n : ℝ)) ≤ 1 + 6 * Real.log (N : ℝ) := by
        by_cases hL0 : L' = 0
        · rw [hL0]
          simp only [Finset.Icc_eq_empty_of_lt (by norm_num : 1 > 0), Finset.sum_empty]
          have hlog0 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hx1
          linarith
        · have hL1 : 1 ≤ L' := Nat.one_le_iff_ne_zero.mpr hL0
          have h1 := sum_Icc_inv_le L' hL1
          have hLN6 : (L' : ℝ) ≤ (N : ℝ) ^ 6 := by
            exact_mod_cast hL'_le.trans hK_le_N6
          have hlog_le : Real.log (L' : ℝ) ≤ 6 * Real.log (N : ℝ) := by
            have h := Real.log_le_log (by exact_mod_cast hL1) hLN6
            rwa [Real.log_pow, Nat.cast_ofNat] at h
          linarith
      have h16log : 1 + 6 * Real.log (N : ℝ) ≤ (7 / Real.log 2) * Real.log (N : ℝ) := by
        have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
        have hlogN_ge : Real.log 2 ≤ Real.log (N : ℝ) := Real.log_le_log (by norm_num) hN2
        have h1 : (1 : ℝ) ≤ Real.log (N : ℝ) / Real.log 2 := (one_le_div hlog2).mpr hlogN_ge
        have h6 : 6 * Real.log (N : ℝ) ≤ 6 * (Real.log (N : ℝ) / Real.log 2) := by
          have hlog2_le1 : Real.log 2 ≤ 1 := by
            have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
            linarith
          have hinv1 : 1 ≤ 1 / Real.log 2 := (one_le_div hlog2).mpr hlog2_le1
          have hlogN0 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hx1
          rw [div_eq_mul_one_div]
          nlinarith
        have hsum := add_le_add h1 h6
        refine hsum.trans_eq ?_
        field_simp [hlog2.ne']
        ring
      have hHux := rpow_131_mul_log_le_huxleyBound hΛ hN
      calc ∑ n ∈ Finset.Icc 1 L', w n * ‖S n‖
          ≤ ∑ n ∈ Finset.Icc 1 L', (1 / (n : ℝ)) * (5200 * (N : ℝ) ^ ((131 : ℝ) / 416)) := hterm
        _ = 5200 * (N : ℝ) ^ ((131 : ℝ) / 416) * ∑ n ∈ Finset.Icc 1 L', (1 / (n : ℝ)) := by
            rw [← Finset.sum_mul]
            ring
        _ ≤ 5200 * (N : ℝ) ^ ((131 : ℝ) / 416) * ((7 / Real.log 2) * Real.log (N : ℝ)) := by
            gcongr
            exact hinv.trans h16log
        _ = 5200 * (7 / Real.log 2) * ((N : ℝ) ^ ((131 : ℝ) / 416) * Real.log (N : ℝ)) := by ring
        _ ≤ 5200 * (7 / Real.log 2) * ((Real.log 2) ^ (-Λ) * huxleyBound (Λ + 1) N) := by
            gcongr
        _ = 5200 * (7 / Real.log 2) * (Real.log 2) ^ (-Λ) * huxleyBound (Λ + 1) N := by ring
    have htb_sum : ∑ n ∈ Finset.Icc (L' + 1) (K ^ 2), w n * ‖S n‖ ≤
        C_tb * (7 / Real.log 2) * huxleyBound (Λ + 1) N := by
      have hdy := sum_nonneg_Icc_le_of_dyadic (fun n => w n * ‖S n‖)
        (fun n => mul_nonneg (le_min (by positivity) (by positivity)) (norm_nonneg _))
        (L' + 1) (by omega) (C_tb * huxleyBound Λ N)
        (mul_nonneg hC_tb.le (huxleyBound_nonneg Λ N)) (K ^ 2) (fun H H' hLH hHH' h2H hHK => ?_)
      · calc ∑ n ∈ Finset.Icc (L' + 1) (K ^ 2), w n * ‖S n‖
            ≤ C_tb * huxleyBound Λ N * ((Nat.log 2 (K ^ 2) : ℝ) + 1) := hdy
          _ ≤ C_tb * huxleyBound Λ N * ((7 / Real.log 2) * Real.log (N : ℝ)) := by
              gcongr
              exact mul_nonneg hC_tb.le (huxleyBound_nonneg Λ N)
          _ = C_tb * (7 / Real.log 2) * (huxleyBound Λ N * Real.log (N : ℝ)) := by ring
          _ = C_tb * (7 / Real.log 2) * huxleyBound (Λ + 1) N := by
              rw [huxleyBound_add_one Λ N hN]
      · have hH1 : 1 ≤ H := by omega
        have hHpos : (0 : ℝ) < H := by exact_mod_cast hH1
        have hH_gt : (a : ℝ) * (N : ℝ) ^ (-(77 : ℝ) / 208) < (H : ℝ) := by
          have hL_eq : L' = L := min_eq_left (by omega : L ≤ K ^ 2)
          rw [hL_eq] at hLH
          have hH_ge : (L : ℝ) + 1 ≤ (H : ℝ) := by exact_mod_cast hLH
          exact lt_of_lt_of_le (Nat.lt_floor_add_one _) hH_ge
        obtain ⟨η, hη_unit, hη_eq⟩ := sum_norm_eq_norm_sum_mul_unit (Finset.Icc H H') S
        have htb_bd := h_tb N hN a b ha2 hab hb2a hb ha_big H H' hH1 hHH' h2H hHK hH_gt
          η (fun n => (hη_unit n).le)
        have hw_le {n : ℕ} (hn : n ∈ Finset.Icc H H') :
            w n ≤ min (1 / (H : ℝ)) ((K : ℝ) / (H : ℝ) ^ 2) := by
          have hnH : (H : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
          exact min_le_min (one_div_le_one_div_of_le hHpos hnH)
            (div_le_div_of_nonneg_left hKpos.le (sq_pos_of_pos hHpos) (pow_le_pow_left₀ hHpos.le hnH 2))
        calc ∑ n ∈ Finset.Icc H H', w n * ‖S n‖
            ≤ ∑ n ∈ Finset.Icc H H', min (1 / (H : ℝ)) ((K : ℝ) / (H : ℝ) ^ 2) * ‖S n‖ := by
              refine Finset.sum_le_sum fun n hn => ?_
              exact mul_le_mul_of_nonneg_right (hw_le hn) (norm_nonneg _)
          _ = min (1 / (H : ℝ)) ((K : ℝ) / (H : ℝ) ^ 2) * ∑ n ∈ Finset.Icc H H', ‖S n‖ := by
              rw [Finset.mul_sum]
          _ = min (1 / (H : ℝ)) ((K : ℝ) / (H : ℝ) ^ 2) * ‖∑ n ∈ Finset.Icc H H', η n * S n‖ := by
              rw [hη_eq]
          _ ≤ C_tb * huxleyBound Λ N := htb_bd
    have hsaw := abs_sum_saw_Icc_le_of_K (hyperbolaPhase N) a b K hK2
    change |∑ m ∈ Finset.Icc a b, saw (hyperbolaPhase N m)| ≤
        ((Finset.Icc a b).card : ℝ) / (K : ℝ) * (1 / Real.pi ^ 2 + 1 / 2) +
          (1 / Real.pi) * ∑ n ∈ Finset.Icc 1 (K ^ 2), w n * ‖S n‖ at hsaw
    rw [hsplit_sum] at hsaw
    have hC_eq :
        (2 * (1 / Real.pi ^ 2 + 1 / 2)) * (Real.log 2) ^ (-(Λ + 1)) * huxleyBound (Λ + 1) N +
          (1 / Real.pi) * (5200 * (7 / Real.log 2) * (Real.log 2) ^ (-Λ) * huxleyBound (Λ + 1) N +
            C_tb * (7 / Real.log 2) * huxleyBound (Λ + 1) N) =
        ((2 * (1 / Real.pi ^ 2 + 1 / 2)) * (Real.log 2) ^ (-(Λ + 1)) +
          (5200 / Real.pi) * (7 / Real.log 2) * (Real.log 2) ^ (-Λ) +
          (C_tb / Real.pi) * (7 / Real.log 2)) * huxleyBound (Λ + 1) N := by ring
    calc |∑ m ∈ Finset.Icc a b, saw (hyperbolaPhase N m)|
        ≤ (2 * (1 / Real.pi ^ 2 + 1 / 2)) * (Real.log 2) ^ (-(Λ + 1)) * huxleyBound (Λ + 1) N +
            (1 / Real.pi) * (5200 * (7 / Real.log 2) * (Real.log 2) ^ (-Λ) * huxleyBound (Λ + 1) N +
              C_tb * (7 / Real.log 2) * huxleyBound (Λ + 1) N) := by
          refine hsaw.trans (add_le_add hfirst ?_)
          exact mul_le_mul_of_nonneg_left (add_le_add hlow_sum htb_sum) (by positivity)
      _ = ((2 * (1 / Real.pi ^ 2 + 1 / 2)) * (Real.log 2) ^ (-(Λ + 1)) +
            (5200 / Real.pi) * (7 / Real.log 2) * (Real.log 2) ^ (-Λ) +
            (C_tb / Real.pi) * (7 / Real.log 2)) * huxleyBound (Λ + 1) N := hC_eq
      _ ≤ C_tot * huxleyBound (Λ + 1) N := by
          have hnn : 0 ≤ C_small * (Real.log 2) ^ (-(Λ + 1)) * huxleyBound (Λ + 1) N := by
            exact mul_nonneg (mul_nonneg hC_small.le (by positivity)) hHux_nn
          dsimp [C_tot]
          linarith

/-- Sharp reduction of the verbatim frozen Huxley (2003) target statement to the two
top-band bilinear exponential-sum bounds. -/
theorem frozen_of_topBandBilinear {Λ₁ Λ₂ : ℝ} (hΛ₁ : 0 ≤ Λ₁) (hΛ₂ : 0 ≤ Λ₂)
    (h₁ : HuxleyCircleTopBandBilinear Λ₁) (h₂ : HuxleyHyperbolaTopBandBilinear Λ₂) :
    (letI := Classical.propDecidable;
∃ γ : ℝ,
  Filter.Tendsto
    (fun M : ℕ => (Finset.sum (Finset.Icc 1 M) (fun k : ℕ => (1 : ℝ) / (k : ℝ))) - Real.log (M : ℝ))
    Filter.atTop (nhds γ) ∧
  ∀ ε : ℝ, 0 < ε →
    ∃ C : ℝ, 0 < C ∧
      ∀ N : ℕ, 2 ≤ N →
        |(Nat.card {p : ℤ × ℤ // p.1 ^ 2 + p.2 ^ 2 ≤ (N : ℤ)} : ℝ) -
          Real.pi * (N : ℝ)| ≤
          C * (N : ℝ) ^ (((131 : ℝ) / 416) + ε) ∧
        |(Finset.sum (Finset.Icc 1 N) (fun n : ℕ => ((Nat.divisors n).card : ℝ))) -
          ((N : ℝ) * Real.log (N : ℝ) + (2 * γ - 1) * (N : ℝ))| ≤
          C * (N : ℝ) ^ (((131 : ℝ) / 416) + ε)) :=
  frozen_of_dyadic (huxleyCircleDyadic_of_topBandBilinear hΛ₁ h₁)
    (huxleyHyperbolaDyadic_of_topBandBilinear hΛ₂ h₂)

end TopBandReduction

end Huxley2003GaussCircleAndDirichletDivisor131over416
