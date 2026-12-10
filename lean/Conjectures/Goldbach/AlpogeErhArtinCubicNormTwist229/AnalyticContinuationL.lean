import Mathlib
import Conjectures.Goldbach.AlpogeErhArtinCubicNormTwist229.CubicField229
import Conjectures.Goldbach.AlpogeErhArtinCubicNormTwist229.LatticeCountK

namespace AlpogeCubic229

open scoped BigOperators Classical

noncomputable section

/-! ### Elementary MVT bounds for `(n + 1 : ℂ) ^ (-s)` and `gTerm` -/

theorem summable_rpow_neg_succ {p : ℝ} (hp : 1 < p) :
    Summable (fun n : ℕ => ((n + 1 : ℝ) ^ (-p))) := by
  have h1 : Summable (fun n : ℕ => ((n : ℝ) ^ p)⁻¹) := Real.summable_nat_rpow_inv.mpr hp
  have h2 := h1.comp_injective Nat.succ_injective
  refine h2.congr fun n => ?_
  simp only [Function.comp_apply, Nat.cast_succ, Real.rpow_neg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)]

theorem hasDerivAt_ofReal_cpow {x : ℝ} (hx : 0 < x) (w : ℂ) :
    HasDerivAt (fun t : ℝ => (t : ℂ) ^ w) (w * (x : ℂ) ^ (w - 1)) x := by
  have hslit : (x : ℂ) ∈ Complex.slitPlane := Or.inl (by simpa using hx)
  have h := (hasDerivAt_id (x : ℂ)).cpow_const (c := w) hslit
  simpa using h.comp_ofReal

theorem norm_ofReal_cpow_of_pos {x : ℝ} (hx : 0 < x) (w : ℂ) :
    ‖(x : ℂ) ^ w‖ = x ^ w.re :=
  Complex.norm_cpow_eq_rpow_re_of_pos hx w

theorem norm_cpow_neg_sub_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) {s : ℂ} (hs : 0 < s.re) :
    ‖(a : ℂ) ^ (-s) - (b : ℂ) ^ (-s)‖ ≤ ‖s‖ * a ^ (-s.re - 1) * (b - a) := by
  rw [norm_sub_rev]
  have hconv : Convex ℝ (Set.Icc a b) := convex_Icc a b
  have hderiv : ∀ t ∈ Set.Icc a b,
      HasDerivWithinAt (fun x : ℝ => (x : ℂ) ^ (-s)) ((-s) * (t : ℂ) ^ (-s - 1)) (Set.Icc a b) t :=
    fun t ht => (hasDerivAt_ofReal_cpow (lt_of_lt_of_le ha ht.1) (-s)).hasDerivWithinAt
  have hbd : ∀ t ∈ Set.Icc a b, ‖(-s) * (t : ℂ) ^ (-s - 1)‖ ≤ ‖s‖ * a ^ (-s.re - 1) := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le ha ht.1
    rw [norm_mul, norm_neg, norm_ofReal_cpow_of_pos ht_pos]
    have hre : (-s - 1).re = -s.re - 1 := by simp
    rw [hre]
    have hexp : -s.re - 1 ≤ 0 := by linarith
    have hmono : t ^ (-s.re - 1) ≤ a ^ (-s.re - 1) :=
      Real.rpow_le_rpow_of_nonpos ha ht.1 hexp
    exact mul_le_mul_of_nonneg_left hmono (norm_nonneg s)
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbd hconv
    (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab)
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab)] at h
  exact h

theorem norm_nat_cpow_neg_sub_le (n : ℕ) {s : ℂ} (hs : 0 < s.re) :
    ‖((n + 1 : ℕ) : ℂ) ^ (-s) - ((n + 2 : ℕ) : ℂ) ^ (-s)‖ ≤ ‖s‖ * (n + 1 : ℝ) ^ (-s.re - 1) := by
  have ha : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  have hab : (n + 1 : ℝ) ≤ (n + 2 : ℝ) := by linarith
  have h := norm_cpow_neg_sub_le ha hab hs
  have hsub : (n + 2 : ℝ) - (n + 1 : ℝ) = 1 := by ring
  rw [hsub, mul_one] at h
  simpa only [Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_one, Complex.ofReal_ofNat,
    Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] using h

/-! ### Singularity-free continuation `zetaStar s = (s - 1) * LSeries 1 s` on `Re s > 0` -/

/-- The `n`-th term of the singularity-free Euler-Maclaurin expansion of `(s - 1) ζ(s)`. -/
def gTerm (n : ℕ) (s : ℂ) : ℂ :=
  (s - 1) * ((n + 1 : ℕ) : ℂ) ^ (-s) +
    (((n + 2 : ℕ) : ℂ) ^ (1 - s) - ((n + 1 : ℕ) : ℂ) ^ (1 - s))

theorem differentiable_gTerm (n : ℕ) : Differentiable ℂ (gTerm n) := by
  have h1 : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  have h2 : ((n + 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  unfold gTerm
  have hd1 : Differentiable ℂ (fun s : ℂ => ((n + 1 : ℕ) : ℂ) ^ (-s)) :=
    (differentiable_id.neg).const_cpow (Or.inl h1)
  have hd2 : Differentiable ℂ (fun s : ℂ => ((n + 2 : ℕ) : ℂ) ^ (1 - s)) :=
    ((differentiable_const 1).sub differentiable_id).const_cpow (Or.inl h2)
  have hd3 : Differentiable ℂ (fun s : ℂ => ((n + 1 : ℕ) : ℂ) ^ (1 - s)) :=
    ((differentiable_const 1).sub differentiable_id).const_cpow (Or.inl h1)
  exact ((differentiable_id.sub (differentiable_const 1)).mul hd1).add (hd2.sub hd3)

theorem norm_gTerm_le (n : ℕ) {s : ℂ} (hs : 0 < s.re) :
    ‖gTerm n s‖ ≤ ‖s - 1‖ * ‖s‖ * (n + 1 : ℝ) ^ (-s.re - 1) := by
  let a : ℝ := (n + 1 : ℝ)
  let b : ℝ := (n + 2 : ℝ)
  have ha : 0 < a := by positivity
  have hab : a ≤ b := by dsimp [a, b]; linarith
  let F : ℝ → ℂ := fun x => (s - 1) * (x : ℂ) * (a : ℂ) ^ (-s) + (x : ℂ) ^ (1 - s)
  have hF_diff : F b - F a = gTerm n s := by
    dsimp [F, gTerm, a, b]
    push_cast
    ring
  rw [← hF_diff]
  have hderiv : ∀ t ∈ Set.Icc a b,
      HasDerivWithinAt F ((s - 1) * ((a : ℂ) ^ (-s) - (t : ℂ) ^ (-s))) (Set.Icc a b) t := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le ha ht.1
    have hd1 : HasDerivAt (fun x : ℝ => (s - 1) * (x : ℂ) * (a : ℂ) ^ (-s))
        ((s - 1) * (a : ℂ) ^ (-s)) t := by
      have hof : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
      have hm := (hof.const_mul (s - 1)).mul_const ((a : ℂ) ^ (-s))
      simpa [mul_one] using hm
    have hd2 : HasDerivAt (fun x : ℝ => (x : ℂ) ^ (1 - s)) ((1 - s) * (t : ℂ) ^ (-s)) t := by
      have h := hasDerivAt_ofReal_cpow ht_pos (1 - s)
      have hexp : (1 - s) - 1 = -s := by ring
      rwa [hexp] at h
    have hsum := (hd1.add hd2).hasDerivWithinAt (s := Set.Icc a b)
    convert hsum using 1
    ring
  have hbd : ∀ t ∈ Set.Icc a b,
      ‖(s - 1) * ((a : ℂ) ^ (-s) - (t : ℂ) ^ (-s))‖ ≤ ‖s - 1‖ * ‖s‖ * a ^ (-s.re - 1) := by
    intro t ht
    rw [norm_mul]
    have hsub := norm_cpow_neg_sub_le ha ht.1 hs
    have hta : t - a ≤ 1 := by dsimp [a, b] at ht ⊢; linarith [ht.2]
    have hmul : ‖s‖ * a ^ (-s.re - 1) * (t - a) ≤ ‖s‖ * a ^ (-s.re - 1) := by
      have hnn : 0 ≤ ‖s‖ * a ^ (-s.re - 1) := by positivity
      nlinarith
    calc ‖s - 1‖ * ‖(a : ℂ) ^ (-s) - (t : ℂ) ^ (-s)‖
        ≤ ‖s - 1‖ * (‖s‖ * a ^ (-s.re - 1)) := mul_le_mul_of_nonneg_left (hsub.trans hmul) (norm_nonneg _)
      _ = ‖s - 1‖ * ‖s‖ * a ^ (-s.re - 1) := by ring
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbd (convex_Icc a b)
    (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab)
  have hba : ‖b - a‖ = 1 := by
    rw [Real.norm_eq_abs]; dsimp [a, b]; norm_num
  rw [hba, mul_one] at h
  exact h

/-- Analytic continuation of `(s - 1) ζ(s)` to `{s : ℂ | 0 < s.re}`. -/
def zetaStar (s : ℂ) : ℂ :=
  1 + ∑' n : ℕ, gTerm n s

theorem summable_gTerm {s : ℂ} (hs : 0 < s.re) : Summable (fun n : ℕ => gTerm n s) := by
  refine Summable.of_norm_bounded (g := fun n : ℕ => (‖s - 1‖ * ‖s‖) * (n + 1 : ℝ) ^ (-s.re - 1))
    ?_ (fun n => by simpa [mul_assoc] using norm_gTerm_le n hs)
  have h := (summable_rpow_neg_succ (p := s.re + 1) (by linarith)).mul_left (‖s - 1‖ * ‖s‖)
  refine h.congr fun n => ?_
  have : -(s.re + 1) = -s.re - 1 := by ring
  rw [this]

theorem differentiableOn_zetaStar : DifferentiableOn ℂ zetaStar {s : ℂ | 0 < s.re} := by
  intro s hs
  have hs_pos : 0 < s.re := hs
  let r : ℝ := s.re / 2
  have hr_pos : 0 < r := half_pos hs_pos
  let U : Set ℂ := Metric.ball s r
  have hU_open : IsOpen U := Metric.isOpen_ball
  have hsU : s ∈ U := Metric.mem_ball_self hr_pos
  let M : ℝ := (‖s‖ + r + 1) * (‖s‖ + r)
  have hM_nn : 0 ≤ M := by positivity
  have hbd : ∀ (n : ℕ) (w : ℂ), w ∈ U → ‖gTerm n w‖ ≤ M * (n + 1 : ℝ) ^ (-(1 + r)) := by
    intro n w hw
    have hdist : ‖w - s‖ < r := by simpa [U, Metric.mem_ball, dist_eq_norm] using hw
    have hw_re : r < w.re := by
      have habs : |w.re - s.re| ≤ ‖w - s‖ := by
        simpa [Complex.sub_re] using Complex.abs_re_le_norm (w - s)
      have := (abs_le.mp habs).1
      dsimp [r] at *; linarith
    have hw_pos : 0 < w.re := lt_trans hr_pos hw_re
    have hw_norm : ‖w‖ ≤ ‖s‖ + r := by
      have := norm_sub_le w s
      calc ‖w‖ = ‖(w - s) + s‖ := by ring_nf
        _ ≤ ‖w - s‖ + ‖s‖ := norm_add_le _ _
        _ ≤ r + ‖s‖ := by linarith
        _ = ‖s‖ + r := by ring
    have hw1_norm : ‖w - 1‖ ≤ ‖s‖ + r + 1 := by
      calc ‖w - 1‖ ≤ ‖w‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = ‖w‖ + 1 := by simp
        _ ≤ ‖s‖ + r + 1 := by linarith
    have hpow : (n + 1 : ℝ) ^ (-w.re - 1) ≤ (n + 1 : ℝ) ^ (-(1 + r)) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ (n : ℝ) + 1) (by linarith)
    calc ‖gTerm n w‖ ≤ ‖w - 1‖ * ‖w‖ * (n + 1 : ℝ) ^ (-w.re - 1) := norm_gTerm_le n hw_pos
      _ ≤ M * (n + 1 : ℝ) ^ (-w.re - 1) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (by positivity) _)
          exact mul_le_mul hw1_norm hw_norm (norm_nonneg _) (by positivity)
      _ ≤ M * (n + 1 : ℝ) ^ (-(1 + r)) := mul_le_mul_of_nonneg_left hpow hM_nn
  have hu : Summable (fun n : ℕ => M * (n + 1 : ℝ) ^ (-(1 + r))) :=
    (summable_rpow_neg_succ (p := 1 + r) (by linarith)).mul_left M
  have hdiff_sum : DifferentiableOn ℂ (fun w : ℂ => ∑' n : ℕ, gTerm n w) U :=
    Complex.differentiableOn_tsum_of_summable_norm hu (fun n => (differentiable_gTerm n).differentiableOn)
      hU_open hbd
  have hdiff_at : DifferentiableAt ℂ zetaStar s := by
    unfold zetaStar
    exact (differentiableAt_const (1 : ℂ)).add (hdiff_sum.differentiableAt (hU_open.mem_nhds hsU))
  exact hdiff_at.differentiableWithinAt

theorem zetaStar_eq_mul_LSeries {s : ℂ} (hs : 1 < s.re) :
    zetaStar s = (s - 1) * LSeries 1 s := by
  have hs_pos : 0 < s.re := by linarith
  have hpart : ∀ N : ℕ,
      1 + ∑ n ∈ Finset.range N, gTerm n s =
        (s - 1) * (∑ n ∈ Finset.range (N + 1), LSeries.term 1 s n) +
          ((N + 1 : ℕ) : ℂ) ^ (1 - s) := by
    intro N
    induction N with
    | zero =>
      simp [LSeries.term]
    | succ k ih =>
      rw [Finset.sum_range_succ, ← add_assoc, ih, Finset.sum_range_succ (n := k + 1)]
      have hterm : LSeries.term 1 s (k + 1) = ((k + 1 : ℕ) : ℂ) ^ (-s) := by
        simp [LSeries.term, Complex.cpow_neg, div_eq_mul_inv]
      rw [hterm]
      dsimp [gTerm]
      ring
  have hL : Filter.Tendsto (fun N : ℕ => 1 + ∑ n ∈ Finset.range N, gTerm n s)
      Filter.atTop (nhds (zetaStar s)) :=
    tendsto_const_nhds.add (summable_gTerm hs_pos).hasSum.tendsto_sum_nat
  have hsum1 : LSeriesSummable 1 s := LSeriesSummable_one_iff.mpr hs
  have hR1 : Filter.Tendsto (fun N : ℕ => (s - 1) * ∑ n ∈ Finset.range (N + 1), LSeries.term 1 s n)
      Filter.atTop (nhds ((s - 1) * LSeries 1 s)) := by
    have h1 := hsum1.hasSum.tendsto_sum_nat.comp (Filter.tendsto_add_atTop_nat 1)
    exact tendsto_const_nhds.mul h1
  have hR2 : Filter.Tendsto (fun N : ℕ => ((N + 1 : ℕ) : ℂ) ^ (1 - s)) Filter.atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hnorm : (fun N : ℕ => ‖((N + 1 : ℕ) : ℂ) ^ (1 - s)‖) =
        fun N : ℕ => ((N + 1 : ℝ) ^ (1 - s.re)) := by
      ext N
      have hpos : (0 : ℝ) < (N + 1 : ℝ) := by positivity
      have := norm_ofReal_cpow_of_pos hpos (1 - s)
      simpa using this
    rw [hnorm]
    have hneg : 1 - s.re < 0 := by linarith
    have ht := tendsto_rpow_neg_atTop (by linarith : 0 < s.re - 1)
    have hcomp := ht.comp (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
    refine hcomp.congr fun N => ?_
    simp [show -(s.re - 1) = 1 - s.re by ring]
  have hR : Filter.Tendsto
      (fun N : ℕ => (s - 1) * (∑ n ∈ Finset.range (N + 1), LSeries.term 1 s n) +
        ((N + 1 : ℕ) : ℂ) ^ (1 - s))
      Filter.atTop (nhds ((s - 1) * LSeries 1 s)) := by
    simpa using hR1.add hR2
  have heq : (fun N : ℕ => 1 + ∑ n ∈ Finset.range N, gTerm n s) =
      fun N : ℕ => (s - 1) * (∑ n ∈ Finset.range (N + 1), LSeries.term 1 s n) +
        ((N + 1 : ℕ) : ℂ) ^ (1 - s) := funext hpart
  rw [heq] at hL
  exact tendsto_nhds_unique hL hR

theorem norm_zetaStar_le :
    ∃ Cz : ℝ, 0 < Cz ∧ ∀ s : ℂ, (1 / 2 : ℝ) ≤ s.re → s.re ≤ 4 →
      ‖zetaStar s‖ ≤ Cz * (|s.im| + 2) ^ 2 := by
  let S32 : ℝ := ∑' n : ℕ, (n + 1 : ℝ) ^ (-(3 / 2 : ℝ))
  have hS32_sum : Summable (fun n : ℕ => (n + 1 : ℝ) ^ (-(3 / 2 : ℝ))) :=
    summable_rpow_neg_succ (p := 3 / 2) (by norm_num)
  have hS32_nn : 0 ≤ S32 := tsum_nonneg fun n => Real.rpow_nonneg (by positivity) _
  refine ⟨1 + 16 * S32, by positivity, ?_⟩
  intro s hs1 hs2
  have hs_pos : 0 < s.re := by linarith
  have hnorm_s : ‖s‖ ≤ 4 * (|s.im| + 2) := by
    have h1 := Complex.norm_le_abs_re_add_abs_im s
    have hre : |s.re| ≤ 4 := by rw [abs_le]; constructor <;> linarith
    linarith [abs_nonneg s.im]
  have hnorm_s1 : ‖s - 1‖ ≤ 4 * (|s.im| + 2) := by
    have h1 := Complex.norm_le_abs_re_add_abs_im (s - 1)
    have hre : |(s - 1).re| ≤ 4 := by rw [Complex.sub_re, Complex.one_re, abs_le]; constructor <;> linarith
    have him : |(s - 1).im| = |s.im| := by simp
    rw [him] at h1
    linarith [abs_nonneg s.im]
  have hsum_le : ‖∑' n : ℕ, gTerm n s‖ ≤ (16 * (|s.im| + 2) ^ 2) * S32 := by
    have h1 : ‖∑' n : ℕ, gTerm n s‖ ≤ ∑' n : ℕ, ‖gTerm n s‖ := norm_tsum_le_tsum_norm (summable_gTerm hs_pos).norm
    have h2 : ∑' n : ℕ, ‖gTerm n s‖ ≤ ∑' n : ℕ, (16 * (|s.im| + 2) ^ 2) * (n + 1 : ℝ) ^ (-(3 / 2 : ℝ)) := by
      refine Summable.tsum_le_tsum (fun n => ?_) (summable_gTerm hs_pos).norm (hS32_sum.mul_left _)
      have hpow : (n + 1 : ℝ) ^ (-s.re - 1) ≤ (n + 1 : ℝ) ^ (-(3 / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ (n : ℝ) + 1) (by linarith)
      have hmul : ‖s - 1‖ * ‖s‖ ≤ 16 * (|s.im| + 2) ^ 2 := by
        calc ‖s - 1‖ * ‖s‖ ≤ (4 * (|s.im| + 2)) * (4 * (|s.im| + 2)) :=
              mul_le_mul hnorm_s1 hnorm_s (norm_nonneg _) (by positivity)
          _ = 16 * (|s.im| + 2) ^ 2 := by ring
      calc ‖gTerm n s‖ ≤ ‖s - 1‖ * ‖s‖ * (n + 1 : ℝ) ^ (-s.re - 1) := norm_gTerm_le n hs_pos
        _ ≤ (16 * (|s.im| + 2) ^ 2) * (n + 1 : ℝ) ^ (-s.re - 1) :=
            mul_le_mul_of_nonneg_right hmul (Real.rpow_nonneg (by positivity) _)
        _ ≤ (16 * (|s.im| + 2) ^ 2) * (n + 1 : ℝ) ^ (-(3 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_left hpow (by positivity)
    rw [tsum_mul_left] at h2
    exact h1.trans h2
  have him2 : (1 : ℝ) ≤ (|s.im| + 2) ^ 2 := by nlinarith [abs_nonneg s.im]
  calc ‖zetaStar s‖ = ‖(1 : ℂ) + ∑' n : ℕ, gTerm n s‖ := rfl
    _ ≤ ‖(1 : ℂ)‖ + ‖∑' n : ℕ, gTerm n s‖ := norm_add_le _ _
    _ ≤ 1 + (16 * (|s.im| + 2) ^ 2) * S32 := by rw [norm_one]; linarith
    _ ≤ (1 + 16 * S32) * (|s.im| + 2) ^ 2 := by nlinarith

/-! ### General Abel-summation continuation on `Re s > 2/3` -/

def partialSum (a : ℕ → ℂ) (M : ℕ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 M, a n

def errSum (a : ℕ → ℂ) (cMain : ℝ) (M : ℕ) : ℂ :=
  partialSum a M - (cMain : ℂ) * (M : ℂ)

def abelTerm (a : ℕ → ℂ) (cMain : ℝ) (n : ℕ) (s : ℂ) : ℂ :=
  errSum a cMain (n + 1) * (((n + 1 : ℕ) : ℂ) ^ (-s) - ((n + 2 : ℕ) : ℂ) ^ (-s))

def abelSeries (a : ℕ → ℂ) (cMain : ℝ) (s : ℂ) : ℂ :=
  ∑' n : ℕ, abelTerm a cMain n s

def LStar (a : ℕ → ℂ) (cMain : ℝ) (s : ℂ) : ℂ :=
  (cMain : ℂ) * zetaStar s + (s - 1) * abelSeries a cMain s

theorem differentiable_abelTerm (a : ℕ → ℂ) (cMain : ℝ) (n : ℕ) :
    Differentiable ℂ (abelTerm a cMain n) := by
  have h1 : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  have h2 : ((n + 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  unfold abelTerm
  have hd1 : Differentiable ℂ (fun s : ℂ => ((n + 1 : ℕ) : ℂ) ^ (-s)) :=
    (differentiable_id.neg).const_cpow (Or.inl h1)
  have hd2 : Differentiable ℂ (fun s : ℂ => ((n + 2 : ℕ) : ℂ) ^ (-s)) :=
    (differentiable_id.neg).const_cpow (Or.inl h2)
  exact (differentiable_const _).mul (hd1.sub hd2)

theorem norm_abelTerm_le {a : ℕ → ℂ} {cMain A B : ℝ}
    (herr : ∀ M : ℕ, ‖errSum a cMain M‖ ≤ A * (M : ℝ) ^ (2 / 3 : ℝ) + B)
    (n : ℕ) {s : ℂ} (hs : 0 < s.re) :
    ‖abelTerm a cMain n s‖ ≤
      ‖s‖ * (A * (n + 1 : ℝ) ^ (-(s.re + 1 / 3)) + B * (n + 1 : ℝ) ^ (-(s.re + 1))) := by
  unfold abelTerm
  rw [norm_mul]
  have h1 := herr (n + 1)
  have h2 := norm_nat_cpow_neg_sub_le n hs
  have hnn : 0 ≤ ‖s‖ * (n + 1 : ℝ) ^ (-s.re - 1) := by positivity
  have hpos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  have hmul : ((n + 1 : ℝ) ^ (2 / 3 : ℝ)) * ((n + 1 : ℝ) ^ (-s.re - 1)) =
      (n + 1 : ℝ) ^ (-(s.re + 1 / 3)) := by
    rw [← Real.rpow_add hpos]; congr 1; ring
  have hmul2 : (n + 1 : ℝ) ^ (-s.re - 1) = (n + 1 : ℝ) ^ (-(s.re + 1)) := by
    congr 1; ring
  calc ‖errSum a cMain (n + 1)‖ * ‖((n + 1 : ℕ) : ℂ) ^ (-s) - ((n + 2 : ℕ) : ℂ) ^ (-s)‖
      ≤ (A * ((n + 1 : ℕ) : ℝ) ^ (2 / 3 : ℝ) + B) * (‖s‖ * (n + 1 : ℝ) ^ (-s.re - 1)) :=
        mul_le_mul h1 h2 (norm_nonneg _) (le_trans (norm_nonneg _) h1)
    _ = ‖s‖ * (A * (((n + 1 : ℝ) ^ (2 / 3 : ℝ)) * ((n + 1 : ℝ) ^ (-s.re - 1))) +
          B * ((n + 1 : ℝ) ^ (-s.re - 1))) := by push_cast; ring
    _ = ‖s‖ * (A * (n + 1 : ℝ) ^ (-(s.re + 1 / 3)) + B * (n + 1 : ℝ) ^ (-(s.re + 1))) := by
        rw [hmul, hmul2]

theorem summable_abelTerm {a : ℕ → ℂ} {cMain A B : ℝ}
    (herr : ∀ M : ℕ, ‖errSum a cMain M‖ ≤ A * (M : ℝ) ^ (2 / 3 : ℝ) + B)
    {s : ℂ} (hs : (2 / 3 : ℝ) < s.re) :
    Summable (fun n : ℕ => abelTerm a cMain n s) := by
  have hsum1 := (summable_rpow_neg_succ (p := s.re + 1 / 3) (by linarith)).mul_left A
  have hsum2 := (summable_rpow_neg_succ (p := s.re + 1) (by linarith)).mul_left B
  exact Summable.of_norm_bounded ((hsum1.add hsum2).mul_left ‖s‖)
    (fun n => norm_abelTerm_le herr n (by linarith))

theorem differentiableOn_abelSeries {a : ℕ → ℂ} {cMain A B : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (herr : ∀ M : ℕ, ‖errSum a cMain M‖ ≤ A * (M : ℝ) ^ (2 / 3 : ℝ) + B) :
    DifferentiableOn ℂ (abelSeries a cMain) {s : ℂ | (2 / 3 : ℝ) < s.re} := by
  intro s hs
  have hs_gt : (2 / 3 : ℝ) < s.re := hs
  let δ : ℝ := (s.re - 2 / 3) / 2
  have hδ_pos : 0 < δ := half_pos (by linarith)
  let σ0 : ℝ := 2 / 3 + δ
  let U : Set ℂ := Metric.ball s δ
  have hU_open : IsOpen U := Metric.isOpen_ball
  have hsU : s ∈ U := Metric.mem_ball_self hδ_pos
  let M : ℝ := ‖s‖ + δ
  have hM_nn : 0 ≤ M := by positivity
  have hbd : ∀ (n : ℕ) (w : ℂ), w ∈ U →
      ‖abelTerm a cMain n w‖ ≤ M * (A * (n + 1 : ℝ) ^ (-(σ0 + 1 / 3)) + B * (n + 1 : ℝ) ^ (-(σ0 + 1))) := by
    intro n w hw
    have hdist : ‖w - s‖ < δ := by simpa [U, Metric.mem_ball, dist_eq_norm] using hw
    have hw_re : σ0 < w.re := by
      have habs : |w.re - s.re| ≤ ‖w - s‖ := by
        simpa [Complex.sub_re] using Complex.abs_re_le_norm (w - s)
      have := (abs_le.mp habs).1
      dsimp [σ0, δ] at *; linarith
    have hw_pos : 0 < w.re := by dsimp [σ0] at hw_re; linarith
    have hw_norm : ‖w‖ ≤ M := by
      calc ‖w‖ = ‖(w - s) + s‖ := by ring_nf
        _ ≤ ‖w - s‖ + ‖s‖ := norm_add_le _ _
        _ ≤ δ + ‖s‖ := by linarith
        _ = M := by dsimp [M]; ring
    have h1 : (n + 1 : ℝ) ^ (-(w.re + 1 / 3)) ≤ (n + 1 : ℝ) ^ (-(σ0 + 1 / 3)) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ (n : ℝ) + 1) (by linarith)
    have h2 : (n + 1 : ℝ) ^ (-(w.re + 1)) ≤ (n + 1 : ℝ) ^ (-(σ0 + 1)) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ (n : ℝ) + 1) (by linarith)
    have hsum_le : A * (n + 1 : ℝ) ^ (-(w.re + 1 / 3)) + B * (n + 1 : ℝ) ^ (-(w.re + 1)) ≤
        A * (n + 1 : ℝ) ^ (-(σ0 + 1 / 3)) + B * (n + 1 : ℝ) ^ (-(σ0 + 1)) := by
      exact add_le_add (mul_le_mul_of_nonneg_left h1 hA) (mul_le_mul_of_nonneg_left h2 hB)
    calc ‖abelTerm a cMain n w‖
        ≤ ‖w‖ * (A * (n + 1 : ℝ) ^ (-(w.re + 1 / 3)) + B * (n + 1 : ℝ) ^ (-(w.re + 1))) :=
          norm_abelTerm_le herr n hw_pos
      _ ≤ M * (A * (n + 1 : ℝ) ^ (-(σ0 + 1 / 3)) + B * (n + 1 : ℝ) ^ (-(σ0 + 1))) :=
          mul_le_mul hw_norm hsum_le (by positivity) hM_nn
  have hu : Summable (fun n : ℕ => M * (A * (n + 1 : ℝ) ^ (-(σ0 + 1 / 3)) + B * (n + 1 : ℝ) ^ (-(σ0 + 1)))) :=
    (((summable_rpow_neg_succ (p := σ0 + 1 / 3) (by dsimp [σ0]; linarith)).mul_left A).add
      ((summable_rpow_neg_succ (p := σ0 + 1) (by dsimp [σ0]; linarith)).mul_left B)).mul_left M
  have hdiff := Complex.differentiableOn_tsum_of_summable_norm hu
    (fun n => (differentiable_abelTerm a cMain n).differentiableOn) hU_open hbd
  exact (hdiff.differentiableAt (hU_open.mem_nhds hsU)).differentiableWithinAt

theorem differentiableOn_LStar {a : ℕ → ℂ} {cMain A B : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (herr : ∀ M : ℕ, ‖errSum a cMain M‖ ≤ A * (M : ℝ) ^ (2 / 3 : ℝ) + B) :
    DifferentiableOn ℂ (LStar a cMain) {s : ℂ | (2 / 3 : ℝ) < s.re} := by
  unfold LStar
  have hz : DifferentiableOn ℂ zetaStar {s : ℂ | (2 / 3 : ℝ) < s.re} :=
    differentiableOn_zetaStar.mono (fun s hs => by change (0 : ℝ) < s.re; change (2 / 3 : ℝ) < s.re at hs; linarith)
  exact ((differentiableOn_const _).mul hz).add
    ((differentiableOn_id.sub (differentiableOn_const 1)).mul (differentiableOn_abelSeries hA hB herr))

/-- Summation by parts for finite Dirichlet sums. -/
theorem abel_partial_sum_identity (a : ℕ → ℂ) (cMain : ℝ) (s : ℂ) (N : ℕ) :
    (∑ n ∈ Finset.range (N + 1), LSeries.term a s n) -
      (cMain : ℂ) * (∑ n ∈ Finset.range (N + 1), LSeries.term 1 s n) =
      errSum a cMain N * ((N + 1 : ℕ) : ℂ) ^ (-s) +
        ∑ n ∈ Finset.range N, abelTerm a cMain n s := by
  induction N with
  | zero =>
    simp [LSeries.term, errSum, partialSum]
  | succ k ih =>
    rw [Finset.sum_range_succ (f := fun n => LSeries.term a s n) (k + 1),
      Finset.sum_range_succ (f := fun n => LSeries.term 1 s n) (k + 1),
      Finset.sum_range_succ (f := fun n => abelTerm a cMain n s) k]
    have ht1 : LSeries.term a s (k + 1) = a (k + 1) * ((k + 1 : ℕ) : ℂ) ^ (-s) := by
      simp [LSeries.term, Complex.cpow_neg, div_eq_mul_inv]
    have ht2 : LSeries.term 1 s (k + 1) = ((k + 1 : ℕ) : ℂ) ^ (-s) := by
      simp [LSeries.term, Complex.cpow_neg, div_eq_mul_inv]
    have herr_step : errSum a cMain (k + 1) - errSum a cMain k = a (k + 1) - (cMain : ℂ) := by
      unfold errSum partialSum
      have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : k + 1 ∉ Finset.Icc 1 k := by simp
      rw [hIcc, Finset.sum_insert hnot]
      push_cast; ring
    rw [ht1, ht2]
    dsimp [abelTerm] at ih ⊢
    linear_combination ih - herr_step * ((k + 1 : ℕ) : ℂ) ^ (-s)

theorem abelSeries_eq_sub_LSeries {a : ℕ → ℂ} {cMain A B : ℝ}
    (herr : ∀ M : ℕ, ‖errSum a cMain M‖ ≤ A * (M : ℝ) ^ (2 / 3 : ℝ) + B)
    {s : ℂ} (hs : 1 < s.re) (hsum : LSeriesSummable a s) :
    abelSeries a cMain s = LSeries a s - (cMain : ℂ) * LSeries 1 s := by
  have hsum1 : LSeriesSummable 1 s := LSeriesSummable_one_iff.mpr hs
  have hL : Filter.Tendsto
      (fun N : ℕ => (∑ n ∈ Finset.range (N + 1), LSeries.term a s n) -
        (cMain : ℂ) * (∑ n ∈ Finset.range (N + 1), LSeries.term 1 s n))
      Filter.atTop (nhds (LSeries a s - (cMain : ℂ) * LSeries 1 s)) := by
    have h1 := hsum.hasSum.tendsto_sum_nat.comp (Filter.tendsto_add_atTop_nat 1)
    have h2 := hsum1.hasSum.tendsto_sum_nat.comp (Filter.tendsto_add_atTop_nat 1)
    exact h1.sub (tendsto_const_nhds.mul h2)
  have hrem : Filter.Tendsto (fun N : ℕ => errSum a cMain N * ((N + 1 : ℕ) : ℂ) ^ (-s))
      Filter.atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hdom : ∀ N : ℕ,
        ‖errSum a cMain N * ((N + 1 : ℕ) : ℂ) ^ (-s)‖ ≤
          |A| * ((N + 1 : ℝ) ^ (-(s.re - 2 / 3))) + |B| * ((N + 1 : ℝ) ^ (-s.re)) := by
      intro N
      rw [norm_mul]
      have hpos : (0 : ℝ) < (N + 1 : ℝ) := by positivity
      have hcp : ‖((N + 1 : ℕ) : ℂ) ^ (-s)‖ = (N + 1 : ℝ) ^ (-s.re) := by
        simpa using norm_ofReal_cpow_of_pos hpos (-s)
      rw [hcp]
      have h1 := herr N
      have hN_le : (N : ℝ) ^ (2 / 3 : ℝ) ≤ (N + 1 : ℝ) ^ (2 / 3 : ℝ) :=
        Real.rpow_le_rpow (Nat.cast_nonneg N) (by linarith) (by norm_num)
      have herr' : ‖errSum a cMain N‖ ≤ |A| * (N + 1 : ℝ) ^ (2 / 3 : ℝ) + |B| := by
        calc ‖errSum a cMain N‖ ≤ A * (N : ℝ) ^ (2 / 3 : ℝ) + B := h1
          _ ≤ |A| * (N : ℝ) ^ (2 / 3 : ℝ) + |B| := by
              exact add_le_add (mul_le_mul_of_nonneg_right (le_abs_self A) (Real.rpow_nonneg (Nat.cast_nonneg N) _))
                (le_abs_self B)
          _ ≤ |A| * (N + 1 : ℝ) ^ (2 / 3 : ℝ) + |B| := by
              exact add_le_add (mul_le_mul_of_nonneg_left hN_le (abs_nonneg A)) le_rfl
      have hprod : ((N + 1 : ℝ) ^ (2 / 3 : ℝ)) * ((N + 1 : ℝ) ^ (-s.re)) =
          (N + 1 : ℝ) ^ (-(s.re - 2 / 3)) := by
        rw [← Real.rpow_add hpos]; congr 1; ring
      calc ‖errSum a cMain N‖ * (N + 1 : ℝ) ^ (-s.re)
          ≤ (|A| * (N + 1 : ℝ) ^ (2 / 3 : ℝ) + |B|) * (N + 1 : ℝ) ^ (-s.re) :=
            mul_le_mul_of_nonneg_right herr' (Real.rpow_nonneg hpos.le _)
        _ = |A| * (((N + 1 : ℝ) ^ (2 / 3 : ℝ)) * (N + 1 : ℝ) ^ (-s.re)) + |B| * (N + 1 : ℝ) ^ (-s.re) := by ring
        _ = |A| * (N + 1 : ℝ) ^ (-(s.re - 2 / 3)) + |B| * (N + 1 : ℝ) ^ (-s.re) := by rw [hprod]
    have ht1 : Filter.Tendsto (fun N : ℕ => (N + 1 : ℝ) ^ (-(s.re - 2 / 3))) Filter.atTop (nhds 0) :=
      (tendsto_rpow_neg_atTop (by linarith : 0 < s.re - 2 / 3)).comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have ht2 : Filter.Tendsto (fun N : ℕ => (N + 1 : ℝ) ^ (-s.re)) Filter.atTop (nhds 0) :=
      (tendsto_rpow_neg_atTop (by linarith : 0 < s.re)).comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have ht_dom : Filter.Tendsto
        (fun N : ℕ => |A| * ((N + 1 : ℝ) ^ (-(s.re - 2 / 3))) + |B| * ((N + 1 : ℝ) ^ (-s.re)))
        Filter.atTop (nhds 0) := by
      simpa using (ht1.const_mul |A|).add (ht2.const_mul |B|)
    exact squeeze_zero (fun N => norm_nonneg _) hdom ht_dom
  have hR : Filter.Tendsto
      (fun N : ℕ => errSum a cMain N * ((N + 1 : ℕ) : ℂ) ^ (-s) +
        ∑ n ∈ Finset.range N, abelTerm a cMain n s)
      Filter.atTop (nhds (abelSeries a cMain s)) := by
    simpa [abelSeries] using hrem.add (summable_abelTerm herr (by linarith)).hasSum.tendsto_sum_nat
  have heq : (fun N : ℕ => (∑ n ∈ Finset.range (N + 1), LSeries.term a s n) -
      (cMain : ℂ) * (∑ n ∈ Finset.range (N + 1), LSeries.term 1 s n)) =
      fun N : ℕ => errSum a cMain N * ((N + 1 : ℕ) : ℂ) ^ (-s) +
        ∑ n ∈ Finset.range N, abelTerm a cMain n s := funext (abel_partial_sum_identity a cMain s)
  rw [heq] at hL
  exact (tendsto_nhds_unique hL hR).symm

theorem LStar_eq_mul_LSeries {a : ℕ → ℂ} {cMain A B : ℝ}
    (herr : ∀ M : ℕ, ‖errSum a cMain M‖ ≤ A * (M : ℝ) ^ (2 / 3 : ℝ) + B)
    {s : ℂ} (hs : 1 < s.re) (hsum : LSeriesSummable a s) :
    LStar a cMain s = (s - 1) * LSeries a s := by
  unfold LStar
  rw [zetaStar_eq_mul_LSeries hs, abelSeries_eq_sub_LSeries herr hs hsum]
  ring

theorem norm_abelSeries_bound :
    ∃ Ca : ℝ, 0 < Ca ∧
      ∀ (a : ℕ → ℂ) (cMain A B : ℝ), 0 ≤ A → 0 ≤ B →
        (∀ M : ℕ, ‖errSum a cMain M‖ ≤ A * (M : ℝ) ^ (2 / 3 : ℝ) + B) →
        ∀ s : ℂ, (68 / 100 : ℝ) ≤ s.re → s.re ≤ 4 →
          ‖abelSeries a cMain s‖ ≤ Ca * (A + B) * (|s.im| + 2) := by
  let S1 : ℝ := ∑' n : ℕ, (n + 1 : ℝ) ^ (-(68 / 100 + 1 / 3 : ℝ))
  let S2 : ℝ := ∑' n : ℕ, (n + 1 : ℝ) ^ (-(68 / 100 + 1 : ℝ))
  have hS1 : Summable (fun n : ℕ => (n + 1 : ℝ) ^ (-(68 / 100 + 1 / 3 : ℝ))) :=
    summable_rpow_neg_succ (p := 68 / 100 + 1 / 3) (by norm_num)
  have hS2 : Summable (fun n : ℕ => (n + 1 : ℝ) ^ (-(68 / 100 + 1 : ℝ))) :=
    summable_rpow_neg_succ (p := 68 / 100 + 1) (by norm_num)
  have hS1_nn : 0 ≤ S1 := tsum_nonneg fun n => Real.rpow_nonneg (by positivity) _
  have hS2_nn : 0 ≤ S2 := tsum_nonneg fun n => Real.rpow_nonneg (by positivity) _
  refine ⟨4 * (S1 + S2) + 1, by positivity, ?_⟩
  intro a cMain A B hA hB herr s hs1 hs2
  have hs_gt : (2 / 3 : ℝ) < s.re := by linarith
  have hs_pos : 0 < s.re := by linarith
  have hnorm_s : ‖s‖ ≤ 4 * (|s.im| + 2) := by
    have h1 := Complex.norm_le_abs_re_add_abs_im s
    have hre : |s.re| ≤ 4 := by rw [abs_le]; constructor <;> linarith
    linarith [abs_nonneg s.im]
  have h1 : ‖abelSeries a cMain s‖ ≤ ∑' n : ℕ, ‖abelTerm a cMain n s‖ :=
    norm_tsum_le_tsum_norm (summable_abelTerm herr hs_gt).norm
  have hdom_sum : Summable (fun n : ℕ =>
      ‖s‖ * (A * (n + 1 : ℝ) ^ (-(68 / 100 + 1 / 3 : ℝ)) + B * (n + 1 : ℝ) ^ (-(68 / 100 + 1 : ℝ)))) :=
    ((hS1.mul_left A).add (hS2.mul_left B)).mul_left ‖s‖
  have h2 : ∑' n : ℕ, ‖abelTerm a cMain n s‖ ≤
      ∑' n : ℕ, ‖s‖ * (A * (n + 1 : ℝ) ^ (-(68 / 100 + 1 / 3 : ℝ)) + B * (n + 1 : ℝ) ^ (-(68 / 100 + 1 : ℝ))) := by
    refine Summable.tsum_le_tsum (fun n => ?_) (summable_abelTerm herr hs_gt).norm hdom_sum
    have hlt := norm_abelTerm_le herr n hs_pos
    have hp1 : (n + 1 : ℝ) ^ (-(s.re + 1 / 3)) ≤ (n + 1 : ℝ) ^ (-(68 / 100 + 1 / 3 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ (n : ℝ) + 1) (by linarith)
    have hp2 : (n + 1 : ℝ) ^ (-(s.re + 1)) ≤ (n + 1 : ℝ) ^ (-(68 / 100 + 1 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ (n : ℝ) + 1) (by linarith)
    exact hlt.trans (mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left hp1 hA) (mul_le_mul_of_nonneg_left hp2 hB)) (norm_nonneg s))
  have h3 : ∑' n : ℕ, ‖s‖ * (A * (n + 1 : ℝ) ^ (-(68 / 100 + 1 / 3 : ℝ)) + B * (n + 1 : ℝ) ^ (-(68 / 100 + 1 : ℝ))) =
      ‖s‖ * (A * S1 + B * S2) := by
    rw [tsum_mul_left, Summable.tsum_add (hS1.mul_left A) (hS2.mul_left B), tsum_mul_left, tsum_mul_left]
  have h4 : A * S1 + B * S2 ≤ (S1 + S2) * (A + B) := by nlinarith
  have h5 : ‖s‖ * (A * S1 + B * S2) ≤ (4 * (|s.im| + 2)) * ((S1 + S2) * (A + B)) :=
    mul_le_mul hnorm_s h4 (by positivity) (by positivity)
  have h6 : (4 * (|s.im| + 2)) * ((S1 + S2) * (A + B)) ≤ (4 * (S1 + S2) + 1) * (A + B) * (|s.im| + 2) := by
    have : 0 ≤ (A + B) * (|s.im| + 2) := by positivity
    nlinarith
  exact h1.trans (h2.trans (h3.le.trans (h5.trans h6)))

/-! ### Instantiation for `K229` (`LK_ext`, `LK_star`) and `ℚ` (`Lrat_ext`, `Lrat_star`) -/

def aK_chi (q : ℕ) (chi : DirichletCharacter ℂ q) (n : ℕ) : ℂ :=
  (aK n : ℂ) * chi n

def aRat_chi (q : ℕ) (chi : DirichletCharacter ℂ q) (n : ℕ) : ℂ :=
  chi n

/-- Main real density of `∑_{n ≤ M} aK n * χ(n)` (0 if `χ ≠ 1`, positive if `χ = 1`). -/
def cMainK (q : ℕ) [NeZero q] (chi : DirichletCharacter ℂ q) : ℝ :=
  (exists_aK_chi_partial_sum_bound.choose_spec.2.choose_spec.2 q chi).choose

def c0K : ℝ := exists_aK_chi_partial_sum_bound.choose
def CK_err : ℝ := exists_aK_chi_partial_sum_bound.choose_spec.2.choose

theorem c0K_pos : 0 < c0K := exists_aK_chi_partial_sum_bound.choose_spec.1
theorem CK_err_pos : 0 < CK_err := exists_aK_chi_partial_sum_bound.choose_spec.2.choose_spec.1

theorem cMainK_eq_zero_of_ne_one {q : ℕ} [NeZero q] {chi : DirichletCharacter ℂ q} (hchi : chi ≠ 1) :
    cMainK q chi = 0 :=
  (exists_aK_chi_partial_sum_bound.choose_spec.2.choose_spec.2 q chi).choose_spec.1 hchi

theorem cMainK_bounds_of_eq_one {q : ℕ} [NeZero q] {chi : DirichletCharacter ℂ q} (hchi : chi = 1) :
    c0K / ((mUnit : ℝ) * (q : ℝ) ^ 3) ≤ cMainK q chi ∧ cMainK q chi ≤ c0K / (mUnit : ℝ) :=
  (exists_aK_chi_partial_sum_bound.choose_spec.2.choose_spec.2 q chi).choose_spec.2.1 hchi

theorem norm_errSum_aK_chi_le (q : ℕ) [NeZero q] (chi : DirichletCharacter ℂ q) (M : ℕ) :
    ‖errSum (aK_chi q chi) (cMainK q chi) M‖ ≤
      (CK_err * (q : ℝ)) * (M : ℝ) ^ (2 / 3 : ℝ) + (CK_err * (q : ℝ) ^ 3) := by
  have h := (exists_aK_chi_partial_sum_bound.choose_spec.2.choose_spec.2 q chi).choose_spec.2.2 M
  dsimp only [errSum, partialSum, aK_chi, cMainK, CK_err]
  simpa [mul_add, mul_assoc] using h

theorem abs_cMainK_le (q : ℕ) [NeZero q] (chi : DirichletCharacter ℂ q) :
    |cMainK q chi| ≤ c0K / (mUnit : ℝ) := by
  by_cases h1 : chi = 1
  · have hb := cMainK_bounds_of_eq_one h1
    have hpos : 0 ≤ cMainK q chi := le_trans (by have := c0K_pos; have := mUnit_pos; positivity) hb.1
    rw [abs_of_nonneg hpos]; exact hb.2
  · rw [cMainK_eq_zero_of_ne_one h1, abs_zero]
    have := c0K_pos; have := mUnit_pos; positivity

/-- Summability of `LSeries (aK_chi q chi) s` on `Re s > 1`. -/
theorem LSeriesSummable_aK_chi (q : ℕ) [NeZero q] (chi : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (aK_chi q chi) s := by
  -- Compare with nonneg real series ∑ aK n * n^{-s.re}, bounded via finite sums ∑_{n ≤ N} aK n ≤ C * N!
  have h1 : ∀ M : ℕ, (∑ n ∈ Finset.Icc 1 M, (aK n : ℝ)) ≤
      (c0K / (mUnit : ℝ) + 2 * CK_err) * (M : ℝ) + 2 * CK_err := by
    intro M
    have htriv := norm_errSum_aK_chi_le 1 (1 : DirichletCharacter ℂ 1) M
    have hsum_eq : partialSum (aK_chi 1 (1 : DirichletCharacter ℂ 1)) M =
        ((∑ n ∈ Finset.Icc 1 M, (aK n : ℝ) : ℝ) : ℂ) := by
      unfold partialSum aK_chi
      push_cast
      refine Finset.sum_congr rfl fun n _ => ?_
      have hu : IsUnit (n : ZMod 1) := by
        rw [Subsingleton.elim (n : ZMod 1) 1]; exact isUnit_one
      rw [MulChar.one_apply hu, mul_one]
    have hre : ‖errSum (aK_chi 1 (1 : DirichletCharacter ℂ 1)) (cMainK 1 1) M‖ =
        |(∑ n ∈ Finset.Icc 1 M, (aK n : ℝ)) - cMainK 1 1 * (M : ℝ)| := by
      unfold errSum; rw [hsum_eq]
      have : (((∑ n ∈ Finset.Icc 1 M, (aK n : ℝ) : ℝ) : ℂ) - (cMainK 1 1 : ℂ) * (M : ℂ)) =
          (((∑ n ∈ Finset.Icc 1 M, (aK n : ℝ)) - cMainK 1 1 * (M : ℝ) : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.norm_real, Real.norm_eq_abs]
    rw [hre] at htriv
    have hbd := (abs_le.mp htriv).2
    have hcm := (cMainK_bounds_of_eq_one (q := 1) (chi := 1) rfl).2
    have hM23 : (M : ℝ) ^ (2 / 3 : ℝ) ≤ (M : ℝ) + 1 := by
      rcases Nat.eq_zero_or_pos M with rfl | hMp
      · simp
      · have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hMp
        have := Real.rpow_le_rpow_of_exponent_le hM1 (by norm_num : (2 / 3 : ℝ) ≤ 1)
        rw [Real.rpow_one] at this; linarith
    have hCK := CK_err_pos
    simp only [Nat.cast_one, mul_one, one_pow] at hbd
    nlinarith
  let C0 : ℝ := c0K / (mUnit : ℝ) + 4 * CK_err
  have hC0_nn : 0 ≤ C0 := by have := c0K_pos; have := mUnit_pos; have := CK_err_pos; positivity
  -- Show ∑_{n < N} ‖LSeries.term (aK_chi q chi) s n‖ is uniformly bounded!
  have hsum_real : Summable (fun n : ℕ => ‖LSeries.term (aK_chi q chi) s n‖) := by
    have hts : Summable (fun n : ℕ => (n + 1 : ℝ) ^ (-s.re)) := by
      have h := summable_rpow_neg_succ (p := s.re) hs
      exact h
    let Btot : ℝ := C0 * (1 + s.re * (∑' n : ℕ, (n + 1 : ℝ) ^ (-s.re)))
    refine summable_of_sum_range_le (c := Btot) (fun _ => norm_nonneg _) ?_
    intro N
    cases N with
    | zero =>
      simp only [Finset.sum_range_zero]
      have : 0 ≤ ∑' n : ℕ, (n + 1 : ℝ) ^ (-s.re) := tsum_nonneg fun n => Real.rpow_nonneg (by positivity) _
      dsimp [Btot]; positivity
    | succ M =>
      -- Sum by parts on Finset.range (M + 1)
      have hle_aK : ∀ n : ℕ, ‖LSeries.term (aK_chi q chi) s n‖ ≤
          if n = 0 then 0 else (aK n : ℝ) * (n : ℝ) ^ (-s.re) := by
        intro n
        cases n with
        | zero => simp [LSeries.term]
        | succ k =>
          simp only [Nat.succ_ne_zero, ↓reduceIte, LSeries.term, aK_chi, norm_div, norm_mul,
            Complex.norm_natCast]
          have hpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
          have hcp : ‖((k + 1 : ℕ) : ℂ) ^ s‖ = ((k + 1 : ℕ) : ℝ) ^ s.re := by
            simpa using norm_ofReal_cpow_of_pos hpos s
          rw [hcp, div_eq_mul_inv, ← Real.rpow_neg hpos.le]
          have hchi := norm_dirichletChar_le_one chi (k + 1 : ZMod q)
          have h1' : (aK (k + 1) : ℝ) * ‖chi ((k + 1 : ℕ) : ZMod q)‖ ≤ (aK (k + 1) : ℝ) * 1 :=
            mul_le_mul_of_nonneg_left (by simpa using hchi) (Nat.cast_nonneg _)
          rw [mul_one] at h1'
          exact mul_le_mul_of_nonneg_right h1' (Real.rpow_nonneg hpos.le _)
      have hsum_step : ∑ n ∈ Finset.range (M + 1), (if n = 0 then (0 : ℝ) else (aK n : ℝ) * (n : ℝ) ^ (-s.re)) =
          (∑ n ∈ Finset.Icc 1 M, (aK n : ℝ)) * ((M + 1 : ℝ) ^ (-s.re)) +
            ∑ k ∈ Finset.range M, (∑ n ∈ Finset.Icc 1 (k + 1), (aK n : ℝ)) *
              (((k + 1 : ℝ) ^ (-s.re)) - ((k + 2 : ℝ) ^ (-s.re))) := by
        clear hle_aK
        induction M with
        | zero => simp
        | succ m ihm =>
          rw [Finset.sum_range_succ, ihm, Finset.sum_range_succ]
          have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          have hnot : m + 1 ∉ Finset.Icc 1 m := by simp
          rw [hIcc, Finset.sum_insert hnot]
          simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.cast_add, Nat.cast_one]
          ring
      have hdiff_le : ∀ k : ℕ, ((k + 1 : ℝ) ^ (-s.re)) - ((k + 2 : ℝ) ^ (-s.re)) ≤
          s.re * ((k + 1 : ℝ) ^ (-s.re - 1)) := by
        intro k
        have h := norm_nat_cpow_neg_sub_le k (s := (s.re : ℂ)) (by simpa using (by linarith : 0 < s.re))
        have hpos1 : (0 : ℝ) < (k + 1 : ℝ) := by positivity
        have hpos2 : (0 : ℝ) < (k + 2 : ℝ) := by positivity
        have hc1 : (((k + 1 : ℕ) : ℂ) ^ (-(s.re : ℂ))) = (((k + 1 : ℝ) ^ (-s.re) : ℝ) : ℂ) := by
          rw [← Complex.ofReal_natCast, ← Complex.ofReal_neg, Complex.ofReal_cpow hpos1.le]; push_cast; rfl
        have hc2 : (((k + 2 : ℕ) : ℂ) ^ (-(s.re : ℂ))) = (((k + 2 : ℝ) ^ (-s.re) : ℝ) : ℂ) := by
          rw [← Complex.ofReal_natCast, ← Complex.ofReal_neg, Complex.ofReal_cpow hpos2.le]; push_cast; rfl
        have hsabs : |s.re| = s.re := abs_of_pos (by linarith)
        rw [hc1, hc2, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
          Complex.norm_real, Real.norm_eq_abs, hsabs] at h
        exact (le_abs_self _).trans (by simpa using h)
      have hS_le : ∀ k : ℕ, 1 ≤ k → (∑ n ∈ Finset.Icc 1 k, (aK n : ℝ)) ≤ C0 * (k : ℝ) := by
        intro k hk
        have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        have h' := h1 k
        dsimp [C0]; nlinarith [CK_err_pos]
      have hterm1 : (∑ n ∈ Finset.Icc 1 M, (aK n : ℝ)) * ((M + 1 : ℝ) ^ (-s.re)) ≤ C0 := by
        rcases Nat.eq_zero_or_pos M with rfl | hMp
        · simp [hC0_nn]
        · have hS := hS_le M hMp
          have hpow_le : (M : ℝ) * ((M + 1 : ℝ) ^ (-s.re)) ≤ 1 := by
            have h1' : (M + 1 : ℝ) ^ (-s.re) ≤ (M + 1 : ℝ) ^ (-1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ (M : ℝ) + 1) (by linarith)
            rw [Real.rpow_neg_one] at h1'
            calc (M : ℝ) * ((M + 1 : ℝ) ^ (-s.re)) ≤ (M : ℝ) * (M + 1 : ℝ)⁻¹ :=
                  mul_le_mul_of_nonneg_left h1' (Nat.cast_nonneg M)
              _ ≤ (M + 1 : ℝ) * (M + 1 : ℝ)⁻¹ :=
                  mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.mpr (by positivity))
              _ = 1 := mul_inv_cancel₀ (by positivity)
          calc (∑ n ∈ Finset.Icc 1 M, (aK n : ℝ)) * ((M + 1 : ℝ) ^ (-s.re))
              ≤ (C0 * (M : ℝ)) * ((M + 1 : ℝ) ^ (-s.re)) :=
                mul_le_mul_of_nonneg_right hS (Real.rpow_nonneg (by positivity) _)
            _ = C0 * ((M : ℝ) * ((M + 1 : ℝ) ^ (-s.re))) := by ring
            _ ≤ C0 * 1 := mul_le_mul_of_nonneg_left hpow_le hC0_nn
            _ = C0 := mul_one _
      have hterm2 : ∑ k ∈ Finset.range M, (∑ n ∈ Finset.Icc 1 (k + 1), (aK n : ℝ)) *
            (((k + 1 : ℝ) ^ (-s.re)) - ((k + 2 : ℝ) ^ (-s.re))) ≤
          C0 * s.re * ∑' n : ℕ, (n + 1 : ℝ) ^ (-s.re) := by
        have hsub_le : ∑ k ∈ Finset.range M, (∑ n ∈ Finset.Icc 1 (k + 1), (aK n : ℝ)) *
              (((k + 1 : ℝ) ^ (-s.re)) - ((k + 2 : ℝ) ^ (-s.re))) ≤
            ∑ k ∈ Finset.range M, (C0 * s.re) * ((k + 1 : ℝ) ^ (-s.re)) := by
          refine Finset.sum_le_sum fun k _ => ?_
          have hSk := hS_le (k + 1) (by omega)
          have hdk := hdiff_le k
          have hdk_nn : 0 ≤ ((k + 1 : ℝ) ^ (-s.re)) - ((k + 2 : ℝ) ^ (-s.re)) := by
            have := Real.rpow_le_rpow_of_nonpos (by positivity : (0 : ℝ) < (k + 1 : ℝ))
              (by linarith : (k + 1 : ℝ) ≤ (k + 2 : ℝ)) (by linarith : -s.re ≤ 0)
            linarith
          have hpow_mul : (k + 1 : ℝ) * (k + 1 : ℝ) ^ (-s.re - 1) = (k + 1 : ℝ) ^ (-s.re) := by
            calc (k + 1 : ℝ) * (k + 1 : ℝ) ^ (-s.re - 1)
                = (k + 1 : ℝ) ^ (1 : ℝ) * (k + 1 : ℝ) ^ (-s.re - 1) := by rw [Real.rpow_one]
              _ = (k + 1 : ℝ) ^ (1 + (-s.re - 1)) := (Real.rpow_add (by positivity : (0 : ℝ) < (k + 1 : ℝ)) _ _).symm
              _ = (k + 1 : ℝ) ^ (-s.re) := by congr 1; ring
          calc (∑ n ∈ Finset.Icc 1 (k + 1), (aK n : ℝ)) *
                (((k + 1 : ℝ) ^ (-s.re)) - ((k + 2 : ℝ) ^ (-s.re)))
              ≤ (C0 * ((k + 1 : ℕ) : ℝ)) * (s.re * ((k + 1 : ℝ) ^ (-s.re - 1))) :=
                mul_le_mul hSk hdk hdk_nn (by positivity)
            _ = (C0 * s.re) * ((k + 1 : ℝ) * (k + 1 : ℝ) ^ (-s.re - 1)) := by push_cast; ring
            _ = (C0 * s.re) * ((k + 1 : ℝ) ^ (-s.re)) := by rw [hpow_mul]
        calc _ ≤ ∑ k ∈ Finset.range M, (C0 * s.re) * ((k + 1 : ℝ) ^ (-s.re)) := hsub_le
          _ = (C0 * s.re) * ∑ k ∈ Finset.range M, (k + 1 : ℝ) ^ (-s.re) := by rw [Finset.mul_sum]
          _ ≤ (C0 * s.re) * ∑' n : ℕ, (n + 1 : ℝ) ^ (-s.re) :=
              mul_le_mul_of_nonneg_left (hts.sum_le_tsum _ (fun _ _ => Real.rpow_nonneg (by positivity) _))
                (by positivity)
      calc ∑ n ∈ Finset.range (M + 1), ‖LSeries.term (aK_chi q chi) s n‖
          ≤ ∑ n ∈ Finset.range (M + 1), if n = 0 then (0 : ℝ) else (aK n : ℝ) * (n : ℝ) ^ (-s.re) :=
            Finset.sum_le_sum fun n _ => hle_aK n
        _ ≤ C0 + C0 * s.re * ∑' n : ℕ, (n + 1 : ℝ) ^ (-s.re) := by rw [hsum_step]; linarith
        _ = Btot := by dsimp [Btot]; ring
  exact Summable.of_norm hsum_real

/-- Analytic continuation of `L_K(s, χ)` to `Re s > 2/3` (used for `χ ≠ 1`). -/
def LK_ext (q : ℕ) [NeZero q] (chi : DirichletCharacter ℂ q) (s : ℂ) : ℂ :=
  abelSeries (aK_chi q chi) 0 s

/-- Singularity-free continuation of `(s - 1) L_K(s, χ)` to `Re s > 2/3`. -/
def LK_star (q : ℕ) [NeZero q] (chi : DirichletCharacter ℂ q) (s : ℂ) : ℂ :=
  LStar (aK_chi q chi) (cMainK q chi) s

theorem differentiableOn_LK_ext (q : ℕ) [NeZero q] (chi : DirichletCharacter ℂ q) (hchi : chi ≠ 1) :
    DifferentiableOn ℂ (LK_ext q chi) {s : ℂ | (2 / 3 : ℝ) < s.re} := by
  have hc := cMainK_eq_zero_of_ne_one hchi
  have herr := norm_errSum_aK_chi_le q chi
  rw [hc] at herr
  exact differentiableOn_abelSeries (by have := CK_err_pos; positivity) (by have := CK_err_pos; positivity) herr

theorem differentiableOn_LK_star (q : ℕ) [NeZero q] (chi : DirichletCharacter ℂ q) :
    DifferentiableOn ℂ (LK_star q chi) {s : ℂ | (2 / 3 : ℝ) < s.re} :=
  differentiableOn_LStar (by have := CK_err_pos; positivity) (by have := CK_err_pos; positivity)
    (norm_errSum_aK_chi_le q chi)

theorem LK_ext_eq_LSeries {q : ℕ} [NeZero q] {chi : DirichletCharacter ℂ q} (hchi : chi ≠ 1)
    {s : ℂ} (hs : 1 < s.re) :
    LK_ext q chi s = LSeries (aK_chi q chi) s := by
  have hc := cMainK_eq_zero_of_ne_one hchi
  have herr := norm_errSum_aK_chi_le q chi
  rw [hc] at herr
  have h := abelSeries_eq_sub_LSeries herr hs (LSeriesSummable_aK_chi q chi hs)
  simpa [LK_ext] using h

theorem LK_star_eq_mul_LSeries (q : ℕ) [NeZero q] (chi : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1 < s.re) :
    LK_star q chi s = (s - 1) * LSeries (aK_chi q chi) s :=
  LStar_eq_mul_LSeries (norm_errSum_aK_chi_le q chi) hs (LSeriesSummable_aK_chi q chi hs)

theorem norm_LK_ext_bound :
    ∃ CL : ℝ, 0 < CL ∧ ∀ (q : ℕ) [NeZero q] (chi : DirichletCharacter ℂ q), chi ≠ 1 →
      ∀ s : ℂ, (68 / 100 : ℝ) ≤ s.re → s.re ≤ 4 →
        ‖LK_ext q chi s‖ ≤ CL * (q : ℝ) ^ 3 * (|s.im| + 2) := by
  obtain ⟨Ca, hCa_pos, hCa⟩ := norm_abelSeries_bound
  refine ⟨2 * Ca * CK_err, by have := CK_err_pos; positivity, ?_⟩
  intro q hq chi hchi s hs1 hs2
  have hc := cMainK_eq_zero_of_ne_one hchi
  have herr := norm_errSum_aK_chi_le q chi
  rw [hc] at herr
  have h := hCa (aK_chi q chi) 0 (CK_err * (q : ℝ)) (CK_err * (q : ℝ) ^ 3)
    (by have := CK_err_pos; positivity) (by have := CK_err_pos; positivity) herr s hs1 hs2
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast NeZero.pos q
  have hqle : (q : ℝ) ≤ (q : ℝ) ^ 3 := by
    have : (1 : ℝ) ≤ (q : ℝ) ^ 2 := one_le_pow₀ hq1
    nlinarith
  have hsum : CK_err * (q : ℝ) + CK_err * (q : ℝ) ^ 3 ≤ 2 * CK_err * (q : ℝ) ^ 3 := by
    have := CK_err_pos; nlinarith
  calc ‖LK_ext q chi s‖ ≤ Ca * (CK_err * (q : ℝ) + CK_err * (q : ℝ) ^ 3) * (|s.im| + 2) := h
    _ ≤ Ca * (2 * CK_err * (q : ℝ) ^ 3) * (|s.im| + 2) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum hCa_pos.le) (by positivity)
    _ = 2 * Ca * CK_err * (q : ℝ) ^ 3 * (|s.im| + 2) := by ring

theorem norm_LK_star_bound :
    ∃ CL : ℝ, 0 < CL ∧ ∀ (q : ℕ) [NeZero q] (chi : DirichletCharacter ℂ q),
      ∀ s : ℂ, (68 / 100 : ℝ) ≤ s.re → s.re ≤ 4 →
        ‖LK_star q chi s‖ ≤ CL * (q : ℝ) ^ 3 * (|s.im| + 2) ^ 2 := by
  obtain ⟨Cz, hCz_pos, hCz⟩ := norm_zetaStar_le
  obtain ⟨Ca, hCa_pos, hCa⟩ := norm_abelSeries_bound
  let CL : ℝ := (c0K / (mUnit : ℝ)) * Cz + 8 * Ca * CK_err
  refine ⟨CL, by have := c0K_pos; have := mUnit_pos; have := CK_err_pos; positivity, ?_⟩
  intro q hq chi s hs1 hs2
  have h1 := hCz s (by linarith) hs2
  have h2 := hCa (aK_chi q chi) (cMainK q chi) (CK_err * (q : ℝ)) (CK_err * (q : ℝ) ^ 3)
    (by have := CK_err_pos; positivity) (by have := CK_err_pos; positivity)
    (norm_errSum_aK_chi_le q chi) s hs1 hs2
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast NeZero.pos q
  have hq3_ge : (1 : ℝ) ≤ (q : ℝ) ^ 3 := one_le_pow₀ hq1
  have hqle : (q : ℝ) ≤ (q : ℝ) ^ 3 := by
    have : (1 : ℝ) ≤ (q : ℝ) ^ 2 := one_le_pow₀ hq1
    nlinarith
  have hnorm_s1 : ‖s - 1‖ ≤ 4 * (|s.im| + 2) := by
    have h := Complex.norm_le_abs_re_add_abs_im (s - 1)
    have hre : |(s - 1).re| ≤ 4 := by rw [Complex.sub_re, Complex.one_re, abs_le]; constructor <;> linarith
    have him : |(s - 1).im| = |s.im| := by simp
    rw [him] at h; linarith [abs_nonneg s.im]
  have hcm := abs_cMainK_le q chi
  have ha_le : ‖abelSeries (aK_chi q chi) (cMainK q chi) s‖ ≤
      2 * Ca * CK_err * (q : ℝ) ^ 3 * (|s.im| + 2) := by
    have hsum : CK_err * (q : ℝ) + CK_err * (q : ℝ) ^ 3 ≤ 2 * CK_err * (q : ℝ) ^ 3 := by
      have := CK_err_pos; nlinarith
    calc ‖abelSeries (aK_chi q chi) (cMainK q chi) s‖
        ≤ Ca * (CK_err * (q : ℝ) + CK_err * (q : ℝ) ^ 3) * (|s.im| + 2) := h2
      _ ≤ Ca * (2 * CK_err * (q : ℝ) ^ 3) * (|s.im| + 2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum hCa_pos.le) (by positivity)
      _ = 2 * Ca * CK_err * (q : ℝ) ^ 3 * (|s.im| + 2) := by ring
  unfold LK_star LStar
  calc ‖(cMainK q chi : ℂ) * zetaStar s + (s - 1) * abelSeries (aK_chi q chi) (cMainK q chi) s‖
      ≤ ‖(cMainK q chi : ℂ) * zetaStar s‖ + ‖(s - 1) * abelSeries (aK_chi q chi) (cMainK q chi) s‖ :=
        norm_add_le _ _
    _ = |cMainK q chi| * ‖zetaStar s‖ + ‖s - 1‖ * ‖abelSeries (aK_chi q chi) (cMainK q chi) s‖ := by
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ (c0K / (mUnit : ℝ)) * (Cz * (|s.im| + 2) ^ 2) +
          (4 * (|s.im| + 2)) * (2 * Ca * CK_err * (q : ℝ) ^ 3 * (|s.im| + 2)) := by
        exact add_le_add (mul_le_mul hcm h1 (norm_nonneg _) (by have := c0K_pos; have := mUnit_pos; positivity))
          (mul_le_mul hnorm_s1 ha_le (norm_nonneg _) (by positivity))
    _ ≤ (c0K / (mUnit : ℝ)) * Cz * (q : ℝ) ^ 3 * (|s.im| + 2) ^ 2 +
          8 * Ca * CK_err * (q : ℝ) ^ 3 * (|s.im| + 2) ^ 2 := by
        have hnn : 0 ≤ (c0K / (mUnit : ℝ)) * Cz * (|s.im| + 2) ^ 2 := by
          have := c0K_pos; have := mUnit_pos; positivity
        have : (c0K / (mUnit : ℝ)) * (Cz * (|s.im| + 2) ^ 2) ≤
            (c0K / (mUnit : ℝ)) * Cz * (q : ℝ) ^ 3 * (|s.im| + 2) ^ 2 := by nlinarith
        linarith
    _ = CL * (q : ℝ) ^ 3 * (|s.im| + 2) ^ 2 := by dsimp [CL]; ring

/-! ### Rational Dirichlet `L`-functions `Lrat_ext`, `Lrat_star` -/

def cMainRat (q : ℕ) (chi : DirichletCharacter ℂ q) : ℝ :=
  if chi = 1 then (Nat.totient q : ℝ) / (q : ℝ) else 0

theorem sum_dirichletChar_univ {q : ℕ} [NeZero q] (chi : DirichletCharacter ℂ q) :
    ∑ x : ZMod q, chi x = if chi = 1 then (Nat.totient q : ℂ) else 0 := by
  by_cases h1 : chi = 1
  · subst h1
    simp only [↓reduceIte]
    have hsum : ∑ x : ZMod q, (1 : DirichletCharacter ℂ q) x =
        ((Finset.univ.filter (fun x : ZMod q => IsUnit x)).card : ℂ) := by
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hu : IsUnit x
      · simp only [hu, ↓reduceIte, Nat.cast_one, MulChar.one_apply hu]
      · simp only [hu, ↓reduceIte, Nat.cast_zero, MulChar.map_nonunit _ hu]
    rw [hsum]
    congr 1
    have hcard : (Finset.univ.filter (fun x : ZMod q => IsUnit x)).card = Fintype.card (ZMod q)ˣ := by
      let e : {x : ZMod q // x ∈ Finset.univ.filter (fun x : ZMod q => IsUnit x)} ≃ (ZMod q)ˣ :=
        { toFun := fun x => (Finset.mem_filter.mp x.2).2.unit
          invFun := fun u => ⟨(u : ZMod q), Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.isUnit⟩⟩
          left_inv := fun x => Subtype.ext (IsUnit.unit_spec (Finset.mem_filter.mp x.2).2)
          right_inv := fun u => Units.ext (IsUnit.unit_spec u.isUnit) }
      rw [← Fintype.card_coe]
      exact Fintype.card_congr e
    rw [hcard, ZMod.card_units_eq_totient]
  · simp only [h1, ↓reduceIte]
    have hex : ∃ a : (ZMod q)ˣ, chi (a : ZMod q) ≠ 1 := by
      by_contra hall; push Not at hall; apply h1; ext u; simpa [MulChar.one_apply_coe] using hall u
    obtain ⟨a, ha⟩ := hex
    let S : ℂ := ∑ x : ZMod q, chi x
    have hmul : chi (a : ZMod q) * S = S := by
      dsimp [S]
      rw [Finset.mul_sum]
      let e : ZMod q ≃ ZMod q :=
        { toFun := fun x => (a : ZMod q) * x
          invFun := fun x => ((a⁻¹ : (ZMod q)ˣ) : ZMod q) * x
          left_inv := fun x => by dsimp only; rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
          right_inv := fun x => by dsimp only; rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul] }
      have := Equiv.sum_comp e (fun x => chi x)
      calc ∑ x : ZMod q, chi (a : ZMod q) * chi x
          = ∑ x : ZMod q, chi ((a : ZMod q) * x) := Finset.sum_congr rfl fun x _ => (map_mul chi _ _).symm
        _ = ∑ x : ZMod q, chi x := by simpa [e] using this
    exact (mul_eq_zero.mp (show (chi (a : ZMod q) - 1) * S = 0 by linear_combination hmul)).resolve_left
      (sub_ne_zero.mpr ha)

theorem norm_errSum_aRat_chi_le (q : ℕ) [NeZero q] (chi : DirichletCharacter ℂ q) (M : ℕ) :
    ‖errSum (aRat_chi q chi) (cMainRat q chi) M‖ ≤ 0 * (M : ℝ) ^ (2 / 3 : ℝ) + (2 * (q : ℝ)) := by
  rw [zero_mul, zero_add]
  have hq_pos : 0 < q := NeZero.pos q
  have hq_rpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_pos
  -- Write M = k * q + r with r < q
  let k : ℕ := M / q
  let r : ℕ := M % q
  have hM_eq : M = k * q + r := (Nat.div_add_mod' M q).symm
  have hr_lt : r < q := Nat.mod_lt M hq_pos
  have hblock : ∀ j : ℕ, ∑ t ∈ Finset.range q, chi (((j * q + t + 1 : ℕ) : ZMod q)) =
      ∑ x : ZMod q, chi x := by
    intro j
    let f : Fin q ≃ ZMod q :=
      { toFun := fun t => ((j * q + (t : ℕ) + 1 : ℕ) : ZMod q)
        invFun := fun x => ⟨(x - 1).val, ZMod.val_lt _⟩
        left_inv := fun t => by
          apply Fin.ext
          dsimp only
          have h1 : (((j * q + (t : ℕ) + 1 : ℕ) : ZMod q) - 1) = ((t : ℕ) : ZMod q) := by
            push_cast; simp
          rw [h1, ZMod.val_natCast_of_lt t.2]
        right_inv := fun x => by
          dsimp only
          push_cast
          simp }
    calc ∑ t ∈ Finset.range q, chi (((j * q + t + 1 : ℕ) : ZMod q))
        = ∑ t : Fin q, chi (f t) := by rw [← Fin.sum_univ_eq_sum_range]; rfl
      _ = ∑ x : ZMod q, chi x := Equiv.sum_comp f (fun x => chi x)
  have hsum_full : ∀ m : ℕ, ∑ n ∈ Finset.Icc 1 (m * q), chi (n : ZMod q) =
      (m : ℂ) * ∑ x : ZMod q, chi x := by
    intro m
    induction m with
    | zero => simp
    | succ m' ih =>
      have hsplit : Finset.Icc 1 ((m' + 1) * q) =
          Finset.Icc 1 (m' * q) ∪ Finset.Icc (m' * q + 1) (m' * q + q) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_union]
        have : (m' + 1) * q = m' * q + q := by ring
        rw [this]; omega
      have hdisj : Disjoint (Finset.Icc 1 (m' * q)) (Finset.Icc (m' * q + 1) (m' * q + q)) := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        simp only [Finset.mem_Icc] at hx1 hx2; omega
      rw [hsplit, Finset.sum_union hdisj, ih]
      have htail : ∑ n ∈ Finset.Icc (m' * q + 1) (m' * q + q), chi (n : ZMod q) =
          ∑ t ∈ Finset.range q, chi (((m' * q + t + 1 : ℕ) : ZMod q)) := by
        refine Finset.sum_bij (fun n _ => n - (m' * q + 1)) ?_ ?_ ?_ ?_
        · intro n hn; simp only [Finset.mem_Icc] at hn; simp only [Finset.mem_range]; omega
        · intro a ha b hb hab; simp only [Finset.mem_Icc] at ha hb; omega
        · intro t ht; simp only [Finset.mem_range] at ht
          refine ⟨m' * q + t + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro n hn; simp only [Finset.mem_Icc] at hn
          congr 2; omega
      rw [htail, hblock m']
      push_cast; ring
  have hpart_split : partialSum (aRat_chi q chi) M =
      (k : ℂ) * (∑ x : ZMod q, chi x) + ∑ t ∈ Finset.range r, chi (((k * q + t + 1 : ℕ) : ZMod q)) := by
    unfold partialSum aRat_chi
    rw [hM_eq]
    have hsplit : Finset.Icc 1 (k * q + r) =
        Finset.Icc 1 (k * q) ∪ Finset.Icc (k * q + 1) (k * q + r) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc 1 (k * q)) (Finset.Icc (k * q + 1) (k * q + r)) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [Finset.mem_Icc] at hx1 hx2; omega
    rw [hsplit, Finset.sum_union hdisj, hsum_full k]
    congr 1
    refine Finset.sum_bij (fun n _ => n - (k * q + 1)) ?_ ?_ ?_ ?_
    · intro n hn; simp only [Finset.mem_Icc] at hn; simp only [Finset.mem_range]; omega
    · intro a ha b hb hab; simp only [Finset.mem_Icc] at ha hb; omega
    · intro t ht; simp only [Finset.mem_range] at ht
      refine ⟨k * q + t + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro n hn; simp only [Finset.mem_Icc] at hn; congr 2; omega
  have hmain_eq : (cMainRat q chi : ℂ) * (M : ℂ) =
      (k : ℂ) * (∑ x : ZMod q, chi x) + (cMainRat q chi : ℂ) * (r : ℂ) := by
    rw [hM_eq, sum_dirichletChar_univ chi]
    by_cases h1 : chi = 1
    · dsimp [cMainRat]; simp only [h1, ↓reduceIte]
      push_cast
      have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq_pos.ne'
      field_simp
    · dsimp [cMainRat]; simp only [h1, ↓reduceIte]; simp
  unfold errSum
  rw [hpart_split, hmain_eq]
  have hsub : (k : ℂ) * (∑ x : ZMod q, chi x) + (∑ t ∈ Finset.range r, chi (((k * q + t + 1 : ℕ) : ZMod q))) -
      ((k : ℂ) * (∑ x : ZMod q, chi x) + (cMainRat q chi : ℂ) * (r : ℂ)) =
      (∑ t ∈ Finset.range r, chi (((k * q + t + 1 : ℕ) : ZMod q))) - (cMainRat q chi : ℂ) * (r : ℂ) := by ring
  rw [hsub]
  have h1 : ‖∑ t ∈ Finset.range r, chi (((k * q + t + 1 : ℕ) : ZMod q))‖ ≤ (r : ℝ) := by
    calc ‖∑ t ∈ Finset.range r, chi (((k * q + t + 1 : ℕ) : ZMod q))‖
        ≤ ∑ t ∈ Finset.range r, ‖chi (((k * q + t + 1 : ℕ) : ZMod q))‖ := norm_sum_le _ _
      _ ≤ ∑ _t ∈ Finset.range r, (1 : ℝ) := Finset.sum_le_sum fun t _ => norm_dirichletChar_le_one chi _
      _ = (r : ℝ) := by simp
  have hc_le : |cMainRat q chi| ≤ 1 := by
    dsimp [cMainRat]
    split_ifs
    · rw [abs_of_nonneg (by positivity), div_le_one hq_rpos]
      exact_mod_cast Nat.totient_le q
    · norm_num
  have h2 : ‖(cMainRat q chi : ℂ) * (r : ℂ)‖ ≤ (r : ℝ) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast]
    nlinarith [Nat.cast_nonneg (α := ℝ) r]
  have hr_le : (r : ℝ) ≤ (q : ℝ) := by exact_mod_cast hr_lt.le
  calc ‖(∑ t ∈ Finset.range r, chi (((k * q + t + 1 : ℕ) : ZMod q))) - (cMainRat q chi : ℂ) * (r : ℂ)‖
      ≤ ‖∑ t ∈ Finset.range r, chi (((k * q + t + 1 : ℕ) : ZMod q))‖ + ‖(cMainRat q chi : ℂ) * (r : ℂ)‖ :=
        norm_sub_le _ _
    _ ≤ (r : ℝ) + (r : ℝ) := add_le_add h1 h2
    _ ≤ 2 * (q : ℝ) := by linarith

theorem LSeriesSummable_aRat_chi (q : ℕ) [NeZero q] (chi : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (aRat_chi q chi) s := by
  have h1 : LSeriesSummable 1 s := LSeriesSummable_one_iff.mpr hs
  refine Summable.of_norm_bounded h1.norm fun n => ?_
  cases n with
  | zero => simp [LSeries.term]
  | succ k =>
    simp only [LSeries.term, Nat.succ_ne_zero, ↓reduceIte, aRat_chi, norm_div, Pi.one_apply, norm_one]
    exact div_le_div_of_nonneg_right (norm_dirichletChar_le_one chi _) (norm_nonneg _)

def Lrat_ext (q : ℕ) [NeZero q] (chi : DirichletCharacter ℂ q) (s : ℂ) : ℂ :=
  abelSeries (aRat_chi q chi) 0 s

def Lrat_star (q : ℕ) [NeZero q] (chi : DirichletCharacter ℂ q) (s : ℂ) : ℂ :=
  LStar (aRat_chi q chi) (cMainRat q chi) s

theorem differentiableOn_Lrat_ext (q : ℕ) [NeZero q] (chi : DirichletCharacter ℂ q) (hchi : chi ≠ 1) :
    DifferentiableOn ℂ (Lrat_ext q chi) {s : ℂ | (2 / 3 : ℝ) < s.re} := by
  have hc : cMainRat q chi = 0 := by dsimp [cMainRat]; simp [hchi]
  have herr := norm_errSum_aRat_chi_le q chi
  rw [hc] at herr
  exact differentiableOn_abelSeries le_rfl (by positivity) herr

theorem differentiableOn_Lrat_star (q : ℕ) [NeZero q] (chi : DirichletCharacter ℂ q) :
    DifferentiableOn ℂ (Lrat_star q chi) {s : ℂ | (2 / 3 : ℝ) < s.re} :=
  differentiableOn_LStar le_rfl (by positivity) (norm_errSum_aRat_chi_le q chi)

theorem Lrat_ext_eq_LSeries {q : ℕ} [NeZero q] {chi : DirichletCharacter ℂ q} (hchi : chi ≠ 1)
    {s : ℂ} (hs : 1 < s.re) :
    Lrat_ext q chi s = LSeries (aRat_chi q chi) s := by
  have hc : cMainRat q chi = 0 := by dsimp [cMainRat]; simp [hchi]
  have herr := norm_errSum_aRat_chi_le q chi
  rw [hc] at herr
  simpa [Lrat_ext] using abelSeries_eq_sub_LSeries herr hs (LSeriesSummable_aRat_chi q chi hs)

theorem Lrat_star_eq_mul_LSeries (q : ℕ) [NeZero q] (chi : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1 < s.re) :
    Lrat_star q chi s = (s - 1) * LSeries (aRat_chi q chi) s :=
  LStar_eq_mul_LSeries (norm_errSum_aRat_chi_le q chi) hs (LSeriesSummable_aRat_chi q chi hs)

theorem norm_Lrat_ext_bound :
    ∃ CL : ℝ, 0 < CL ∧ ∀ (q : ℕ) [NeZero q] (chi : DirichletCharacter ℂ q), chi ≠ 1 →
      ∀ s : ℂ, (68 / 100 : ℝ) ≤ s.re → s.re ≤ 4 →
        ‖Lrat_ext q chi s‖ ≤ CL * (q : ℝ) * (|s.im| + 2) := by
  obtain ⟨Ca, hCa_pos, hCa⟩ := norm_abelSeries_bound
  refine ⟨2 * Ca, by positivity, ?_⟩
  intro q hq chi hchi s hs1 hs2
  have hc : cMainRat q chi = 0 := by dsimp [cMainRat]; simp [hchi]
  have herr := norm_errSum_aRat_chi_le q chi
  rw [hc] at herr
  have h := hCa (aRat_chi q chi) 0 0 (2 * (q : ℝ)) le_rfl (by positivity) herr s hs1 hs2
  simpa [Lrat_ext, mul_assoc, mul_left_comm] using h

theorem norm_Lrat_star_bound :
    ∃ CL : ℝ, 0 < CL ∧ ∀ (q : ℕ) [NeZero q] (chi : DirichletCharacter ℂ q),
      ∀ s : ℂ, (68 / 100 : ℝ) ≤ s.re → s.re ≤ 4 →
        ‖Lrat_star q chi s‖ ≤ CL * (q : ℝ) * (|s.im| + 2) ^ 2 := by
  obtain ⟨Cz, hCz_pos, hCz⟩ := norm_zetaStar_le
  obtain ⟨Ca, hCa_pos, hCa⟩ := norm_abelSeries_bound
  refine ⟨Cz + 8 * Ca, by positivity, ?_⟩
  intro q hq chi s hs1 hs2
  have h1 := hCz s (by linarith) hs2
  have h2 := hCa (aRat_chi q chi) (cMainRat q chi) 0 (2 * (q : ℝ)) le_rfl (by positivity)
    (norm_errSum_aRat_chi_le q chi) s hs1 hs2
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast NeZero.pos q
  have hnorm_s1 : ‖s - 1‖ ≤ 4 * (|s.im| + 2) := by
    have h := Complex.norm_le_abs_re_add_abs_im (s - 1)
    have hre : |(s - 1).re| ≤ 4 := by rw [Complex.sub_re, Complex.one_re, abs_le]; constructor <;> linarith
    have him : |(s - 1).im| = |s.im| := by simp
    rw [him] at h; linarith [abs_nonneg s.im]
  have hc_le : |cMainRat q chi| ≤ 1 := by
    dsimp [cMainRat]
    split_ifs
    · rw [abs_of_nonneg (by positivity), div_le_one (Nat.cast_pos.mpr (NeZero.pos q))]
      exact_mod_cast Nat.totient_le q
    · norm_num
  unfold Lrat_star LStar
  calc ‖(cMainRat q chi : ℂ) * zetaStar s + (s - 1) * abelSeries (aRat_chi q chi) (cMainRat q chi) s‖
      ≤ |cMainRat q chi| * ‖zetaStar s‖ + ‖s - 1‖ * ‖abelSeries (aRat_chi q chi) (cMainRat q chi) s‖ := by
        calc _ ≤ ‖(cMainRat q chi : ℂ) * zetaStar s‖ +
              ‖(s - 1) * abelSeries (aRat_chi q chi) (cMainRat q chi) s‖ := norm_add_le _ _
          _ = _ := by rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ 1 * (Cz * (|s.im| + 2) ^ 2) + (4 * (|s.im| + 2)) * (Ca * (0 + 2 * (q : ℝ)) * (|s.im| + 2)) := by
        exact add_le_add (mul_le_mul hc_le h1 (norm_nonneg _) zero_le_one)
          (mul_le_mul hnorm_s1 h2 (norm_nonneg _) (by positivity))
    _ ≤ (Cz + 8 * Ca) * (q : ℝ) * (|s.im| + 2) ^ 2 := by
        have hnn : 0 ≤ Cz * (|s.im| + 2) ^ 2 := by positivity
        nlinarith

end

end AlpogeCubic229
