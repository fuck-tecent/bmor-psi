import Mathlib
import Conjectures.Goldbach.GouRatiosQuadraticPrimes.ZetaTools
import Conjectures.Goldbach.GouRatiosQuadraticPrimes.BetaTools
import Conjectures.Goldbach.GouRatiosQuadraticPrimes.GaussianArith
import Conjectures.Goldbach.GouRatiosQuadraticPrimes.GaussianConv
import Conjectures.Goldbach.GouRatiosQuadraticPrimes.LogDerivBound
import Conjectures.Goldbach.GouRatiosQuadraticPrimes.AngularWindow
import Conjectures.Goldbach.GouRatiosQuadraticPrimes.FourierMellin

/-!
Differentiated angular Hecke ratios conjecture and weighted logarithmic derivative average.
Matches the frozen definitions `A₃`, `A₁`, `Z`, `G`, `M`, `RC` verbatim.
-/

open Complex Real Set Filter Topology MeasureTheory
open scoped BigOperators Classical SchwartzMap

namespace GouQuadPrimes

noncomputable section

/-- Exact `A₃` Euler product factor from the frozen statement. -/
def A3Fun (a c : ℂ) : ℂ :=
  ∏' p : ℕ, if Nat.Prime p ∧ p % 4 = 3 then
    (1 - (p : ℂ) ^ (-2 - 4 * c)) / (1 - (p : ℂ) ^ (-2 - 2 * a - 2 * c)) else 1

/-- Exact `A₁` Euler product factor from the frozen statement. -/
def A1Fun (a c : ℂ) : ℂ :=
  ∏' p : ℕ, if Nat.Prime p ∧ p % 4 = 1 then
    (1 - 2 * (p : ℂ) ^ (-1 - a - c) + (p : ℂ) ^ (-1 - 2 * c)) *
    (1 - (p : ℂ) ^ (-1 - 2 * c)) / (1 - (p : ℂ) ^ (-1 - a - c)) ^ 2 else 1

/-- Exact `G` factor from the frozen statement. -/
def GFun (B : ℂ → ℂ) (a c : ℂ) : ℂ :=
  riemannZeta (1 + 2 * a) * B (1 + 2 * c) * Zfun (1 + a + c) / B (1 + a + c) * A1Fun a c * A3Fun a c

/-- Exact `M` ratios model from the frozen statement. -/
def MFun (B : ℂ → ℂ) (Q : ℝ) (a c : ℂ) : ℂ :=
  GFun B a c + ((Real.pi / (2 * Q) : ℝ) : ℂ) ^ (2 * a) / (1 - 2 * a) * GFun B (-a) c

/-- Exact `RC` ratios hypothesis from the frozen statement. -/
def RatiosCond (L : ℕ → ℂ → ℂ) (B : ℂ → ℂ) (ω : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C Q₀ : ℝ, 0 < C ∧ 2 ≤ Q₀ ∧
    ∀ Q : ℝ, Q₀ ≤ Q → ∀ a c : ℂ, 2 / Real.log Q ≤ c.re → c.re ≤ 1 / 16 →
      |c.im| ≤ Q ^ (3 / 4 : ℝ) → ‖a - c‖ ≤ 1 / 100 → ∃ v : ℂ,
      (if a = 0 then Filter.Tendsto (fun z => MFun B Q z c) (nhdsWithin 0 {(0 : ℂ)}ᶜ) (nhds v)
        else v = MFun B Q a c) ∧
      ‖(∑ k ∈ Finset.Icc 1 ⌊Q⌋₊, L k (1 / 2 + a) / L k (1 / 2 + c)) / (Q : ℂ) - v‖ ≤ C * Q ^ (-ω + ε)

/-- First differentiated ratios coefficient `B(r) = -∂_a G(a, r)|_{a=r}`. -/
def BFun (B : ℂ → ℂ) (r : ℂ) : ℂ :=
  -deriv (fun a : ℂ => GFun B a r) r

/-- Second differentiated ratios coefficient `C(r)`. -/
def CFun (B : ℂ → ℂ) (r : ℂ) : ℂ :=
  riemannZeta (1 - 2 * r) * B (1 + 2 * r) / B 1 * A1Fun (-r) r * A3Fun (-r) r

/-! ### Complex logarithm bound and holomorphic infinite products -/

lemma norm_complex_log_one_add_le {w : ℂ} (hw : ‖w‖ ≤ 1 / 2) :
    ‖Complex.log (1 + w)‖ ≤ 2 * ‖w‖ := by
  let φ : ℝ → ℂ := fun t => Complex.log (1 + (t : ℂ) * w)
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt φ (w / (1 + (t : ℂ) * w)) t := by
    intro t ht
    have hre : 0 < (1 + (t : ℂ) * w).re := by
      have h1 : ‖(t : ℂ) * w‖ ≤ 1 / 2 := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
        nlinarith [ht.2, norm_nonneg w]
      have h2 := (abs_le.mp ((Complex.abs_re_le_norm ((t : ℂ) * w)).trans h1)).1
      simp only [Complex.add_re, Complex.one_re]; linarith
    have hC : HasDerivAt (fun z : ℂ => Complex.log (1 + z * w)) (w / (1 + (t : ℂ) * w)) (t : ℂ) := by
      have hlinC : HasDerivAt (fun z : ℂ => 1 + z * w) w (t : ℂ) := by
        simpa using ((hasDerivAt_id (t : ℂ)).mul_const w).const_add (1 : ℂ)
      exact hlinC.clog (Or.inl hre)
    exact hC.comp_ofReal
  have hbd : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖deriv φ t‖ ≤ 2 * ‖w‖ := by
    intro t ht
    rw [(hderiv t ht).deriv, norm_div]
    have htw : ‖(t : ℂ) * w‖ ≤ 1 / 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
      nlinarith [ht.2, norm_nonneg w]
    have hden : (1 / 2 : ℝ) ≤ ‖1 + (t : ℂ) * w‖ := by
      have htri := norm_sub_norm_le (1 : ℂ) (-((t : ℂ) * w))
      simp only [sub_neg_eq_add, norm_neg, norm_one] at htri; linarith
    calc
      ‖w‖ / ‖1 + (t : ℂ) * w‖ ≤ ‖w‖ / (1 / 2) :=
        div_le_div_of_nonneg_left (norm_nonneg w) (by norm_num) hden
      _ = 2 * ‖w‖ := by ring
  have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (s := Set.Icc (0 : ℝ) 1)
    (fun t ht => (hderiv t ht).differentiableAt) hbd (convex_Icc 0 1)
    ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
  simpa [φ, Real.norm_eq_abs] using hmvt

/-- Generic theorem: a uniformly convergent infinite product `∏' p, f p z` of holomorphic functions
with `‖f p z - 1‖ ≤ u p ≤ 1/2` and `Summable u` equals `exp (∑' p, log (f p z))`, is holomorphic
on `U`, and satisfies the uniform bound `‖∏' p, f p z‖ ≤ exp (2 * ∑' p, u p)`. -/
theorem tprod_differentiableOn_and_norm_le {f : ℕ → ℂ → ℂ} {U : Set ℂ} {u : ℕ → ℝ}
    (hU : IsOpen U) (hu_sum : Summable u) (hu_half : ∀ p, u p ≤ 1 / 2)
    (hf_diff : ∀ p, DifferentiableOn ℂ (f p) U)
    (hf_bd : ∀ p z, z ∈ U → ‖f p z - 1‖ ≤ u p) :
    (∀ z ∈ U, HasProd (fun p => f p z) (Complex.exp (∑' p : ℕ, Complex.log (f p z)))) ∧
    (∀ z ∈ U, (∏' p : ℕ, f p z) = Complex.exp (∑' p : ℕ, Complex.log (f p z))) ∧
    DifferentiableOn ℂ (fun z => ∏' p : ℕ, f p z) U ∧
    (∀ z ∈ U, ‖∏' p : ℕ, f p z‖ ≤ Real.exp (2 * ∑' p : ℕ, u p)) := by
  have hlog_bd : ∀ p z, z ∈ U → ‖Complex.log (f p z)‖ ≤ 2 * u p := by
    intro p z hz
    have h1 : f p z = 1 + (f p z - 1) := by ring
    rw [h1]
    exact (norm_complex_log_one_add_le ((hf_bd p z hz).trans (hu_half p))).trans
      (mul_le_mul_of_nonneg_left (hf_bd p z hz) (by norm_num))
  have hslit : ∀ p z, z ∈ U → f p z ∈ Complex.slitPlane := by
    intro p z hz
    left
    have h1 : ‖f p z - 1‖ ≤ 1 / 2 := (hf_bd p z hz).trans (hu_half p)
    have h2 := (abs_le.mp ((Complex.abs_re_le_norm (f p z - 1)).trans h1)).1
    simp only [Complex.sub_re, Complex.one_re] at h2
    linarith
  have hne0 : ∀ p z, z ∈ U → f p z ≠ 0 := fun p z hz => Complex.slitPlane_ne_zero (hslit p z hz)
  have hhasProd : ∀ z ∈ U, HasProd (fun p => f p z) (Complex.exp (∑' p : ℕ, Complex.log (f p z))) := by
    intro z hz
    have hsum : Summable (fun p : ℕ => Complex.log (f p z)) :=
      Summable.of_norm_bounded (hu_sum.mul_left 2) (fun p => hlog_bd p z hz)
    have hlim : Tendsto (fun s : Finset ℕ => Complex.exp (∑ p ∈ s, Complex.log (f p z)))
        atTop (𝓝 (Complex.exp (∑' p : ℕ, Complex.log (f p z)))) :=
      (Complex.continuous_exp.tendsto _).comp hsum.hasSum
    refine hlim.congr fun s => ?_
    rw [Complex.exp_sum]
    exact Finset.prod_congr rfl fun p _ => Complex.exp_log (hne0 p z hz)
  have htprod_eq : ∀ z ∈ U, (∏' p : ℕ, f p z) = Complex.exp (∑' p : ℕ, Complex.log (f p z)) :=
    fun z hz => (hhasProd z hz).tprod_eq
  have hlog_diff : ∀ p, DifferentiableOn ℂ (fun z => Complex.log (f p z)) U := by
    intro p z hz
    exact ((hf_diff p z hz).clog (hslit p z hz))
  have htsum_diff : DifferentiableOn ℂ (fun z => ∑' p : ℕ, Complex.log (f p z)) U :=
    Complex.differentiableOn_tsum_of_summable_norm (hu_sum.mul_left 2) hlog_diff hU hlog_bd
  have hexp_diff : DifferentiableOn ℂ (fun z => Complex.exp (∑' p : ℕ, Complex.log (f p z))) U :=
    fun z hz => (htsum_diff z hz).cexp
  have hprod_diff : DifferentiableOn ℂ (fun z => ∏' p : ℕ, f p z) U :=
    hexp_diff.congr htprod_eq
  have hnorm_le : ∀ z ∈ U, ‖∏' p : ℕ, f p z‖ ≤ Real.exp (2 * ∑' p : ℕ, u p) := by
    intro z hz
    rw [htprod_eq z hz, Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    have hre_le : (∑' p : ℕ, Complex.log (f p z)).re ≤ ‖∑' p : ℕ, Complex.log (f p z)‖ :=
      Complex.re_le_norm _
    have hsum_n : Summable (fun p : ℕ => ‖Complex.log (f p z)‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun p => hlog_bd p z hz) (hu_sum.mul_left 2)
    have htsum_le : ‖∑' p : ℕ, Complex.log (f p z)‖ ≤ ∑' p : ℕ, (2 * u p) :=
      (norm_tsum_le_tsum_norm hsum_n).trans (hsum_n.tsum_le_tsum (fun p => hlog_bd p z hz) (hu_sum.mul_left 2))
    rw [tsum_mul_left] at htsum_le
    exact hre_le.trans htsum_le
  exact ⟨hhasProd, htprod_eq, hprod_diff, hnorm_le⟩

/-! ### Uniform bounds on `riemannZeta` and `riemannZeta⁻¹` on `Re s > 1` -/

lemma norm_riemannZeta_le_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    ‖riemannZeta s‖ ≤ 1 + 1 / (s.re - 1) := by
  rw [← LSeries_one_eq_riemannZeta hs]
  have hbd : ∀ n : ℕ, ‖LSeries.term 1 s n‖ ≤ if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-s.re) := by
    intro n
    by_cases hn : n = 0
    · simp [hn, LSeries.term]
    · simp only [hn, ↓reduceIte, LSeries.term, Pi.one_apply, norm_div, norm_one]
      have hpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hpos,
        Real.rpow_neg hpos.le, one_div]
  have hsum_r := summable_nat_rpow_neg hs
  have hsum_n : Summable (fun n : ℕ => ‖LSeries.term 1 s n‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hbd hsum_r
  exact ((norm_tsum_le_tsum_norm hsum_n).trans (hsum_n.tsum_le_tsum hbd hsum_r)).trans
    (tsum_nat_rpow_neg_le hs)

lemma norm_inv_riemannZeta_le_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    ‖(riemannZeta s)⁻¹‖ ≤ 1 + 1 / (s.re - 1) := by
  have hmu : LSeries (fun n : ℕ => ((ArithmeticFunction.moebius n : ℤ) : ℂ)) s * riemannZeta s = 1 := by
    have hsum_mu : LSeriesSummable (fun n : ℕ => ((ArithmeticFunction.moebius n : ℤ) : ℂ)) s :=
      ArithmeticFunction.LSeriesSummable_moebius_iff.mpr hs
    have hsum_one : LSeriesSummable 1 s := LSeriesSummable_one_iff.mpr hs
    rw [← LSeries_one_eq_riemannZeta hs, ← LSeries_convolution' hsum_mu hsum_one]
    have hconv : LSeries.convolution (fun n : ℕ => ((ArithmeticFunction.moebius n : ℤ) : ℂ)) 1 =
        LSeries.delta := by
      ext n
      by_cases hn : n = 0
      · simp [hn, LSeries.convolution, LSeries.delta]
      · simp only [LSeries.convolution_def, LSeries.delta, Pi.one_apply, mul_one]
        have hsum_div : ∑ x ∈ n.divisorsAntidiagonal, ((ArithmeticFunction.moebius x.1 : ℤ) : ℂ) =
            ∑ d ∈ n.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℂ) :=
          Nat.sum_divisorsAntidiagonal (f := fun a _ => ((ArithmeticFunction.moebius a : ℤ) : ℂ))
        rw [hsum_div]
        have hmoeb : (∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℤ)) = if n = 1 then 1 else 0 := by
          have h := congrArg (fun h : ArithmeticFunction ℤ => h n) ArithmeticFunction.moebius_mul_coe_zeta
          rw [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply] at h
          have hsum : ∑ x ∈ n.divisorsAntidiagonal,
              ArithmeticFunction.moebius x.1 * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) x.2 =
              ∑ d ∈ n.divisors, ArithmeticFunction.moebius d := by
            rw [← Nat.sum_divisorsAntidiagonal (f := fun a _ => ArithmeticFunction.moebius a)]
            refine Finset.sum_congr rfl fun x hx => ?_
            have hx2 : x.2 ≠ 0 := (Nat.mem_divisorsAntidiagonal.mp hx).2 |> fun hn0 =>
              right_ne_zero_of_mul (by rwa [(Nat.mem_divisorsAntidiagonal.mp hx).1])
            simp [ArithmeticFunction.zeta_apply, hx2]
          rwa [hsum] at h
        have hcast : (∑ d ∈ n.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℂ)) =
            ((∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℤ) : ℤ) : ℂ) := by
          push_cast; rfl
        rw [hcast, hmoeb]; split_ifs <;> simp
    rw [hconv, LSeries_delta]; rfl
  have hinv_eq : (riemannZeta s)⁻¹ = LSeries (fun n : ℕ => ((ArithmeticFunction.moebius n : ℤ) : ℂ)) s :=
    inv_eq_of_mul_eq_one_left hmu
  rw [hinv_eq]
  have hbd : ∀ n : ℕ, ‖LSeries.term (fun k : ℕ => ((ArithmeticFunction.moebius k : ℤ) : ℂ)) s n‖ ≤
      if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-s.re) := by
    intro n
    by_cases hn : n = 0
    · simp [hn, LSeries.term]
    · simp only [hn, ↓reduceIte, LSeries.term, norm_div]
      have hpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      have hμ : ‖((ArithmeticFunction.moebius n : ℤ) : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_intCast]
        exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := n))
      rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hpos,
        Real.rpow_neg hpos.le, ← one_div]
      exact div_le_div_of_nonneg_right hμ (Real.rpow_nonneg hpos.le s.re)
  have hsum_r := summable_nat_rpow_neg hs
  have hsum_n : Summable (fun n : ℕ =>
      ‖LSeries.term (fun k : ℕ => ((ArithmeticFunction.moebius k : ℤ) : ℂ)) s n‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hbd hsum_r
  exact ((norm_tsum_le_tsum_norm hsum_n).trans (hsum_n.tsum_le_tsum hbd hsum_r)).trans
    (tsum_nat_rpow_neg_le hs)

/-! ### Holomorphy and explicit uniform bounds for `A1Fun` and `A3Fun` -/

/-- Explicit universal upper bound for `A1Fun` in the ratios strip. -/
def A1Bound : ℝ :=
  Real.exp (2 * ∑' p : ℕ, if Nat.Prime p ∧ p % 4 = 1 then (64 / 9 : ℝ) * (p : ℝ) ^ (-(9 / 5 : ℝ)) else 0)

/-- Explicit universal upper bound for `A3Fun` in the ratios strip. -/
def A3Bound : ℝ :=
  Real.exp (2 * ∑' p : ℕ, if Nat.Prime p ∧ p % 4 = 3 then (5 / 2 : ℝ) * (p : ℝ) ^ (-(3 / 2 : ℝ)) else 0)

lemma A1Bound_pos : 0 < A1Bound := Real.exp_pos _
lemma A3Bound_pos : 0 < A3Bound := Real.exp_pos _

private lemma five_rpow_neg_nine_tenths_lt : (5 : ℝ) ^ (-(9 / 10 : ℝ)) < 1 / 4 := by
  have h1 : (4 : ℝ) ^ (10 : ℝ) < (5 : ℝ) ^ (9 : ℝ) := by norm_num
  have h2 : (4 : ℝ) < (5 : ℝ) ^ (9 / 10 : ℝ) := by
    have hpow := Real.rpow_lt_rpow (by positivity) h1 (by norm_num : (0 : ℝ) < 1 / 10)
    rw [← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num)] at hpow
    norm_num at hpow
    exact hpow
  rw [Real.rpow_neg (by norm_num)]
  have hpos : (0 : ℝ) < (5 : ℝ) ^ (9 / 10 : ℝ) := by positivity
  rw [inv_eq_one_div, one_div_lt_one_div hpos (by norm_num)]
  exact h2

private lemma three_rpow_neg_three_halves_lt : (3 : ℝ) ^ (-(3 / 2 : ℝ)) < 1 / 5 := by
  have h1 : (5 : ℝ) ^ (2 : ℝ) < (3 : ℝ) ^ (3 : ℝ) := by norm_num
  have h2 : (5 : ℝ) < (3 : ℝ) ^ (3 / 2 : ℝ) := by
    have hpow := Real.rpow_lt_rpow (by positivity) h1 (by norm_num : (0 : ℝ) < 1 / 2)
    rw [← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num)] at hpow
    norm_num at hpow
    exact hpow
  rw [Real.rpow_neg (by norm_num)]
  have hpos : (0 : ℝ) < (3 : ℝ) ^ (3 / 2 : ℝ) := by positivity
  rw [inv_eq_one_div, one_div_lt_one_div hpos (by norm_num)]
  exact h2

private lemma A1_factor_sub_one {x y : ℂ} (hx : 1 - x ≠ 0) :
    (1 - 2 * x + y) * (1 - y) / (1 - x) ^ 2 - 1 = -((x - y) / (1 - x)) ^ 2 := by
  field_simp [hx]
  ring

private lemma A3_factor_sub_one {x y : ℂ} (hx : 1 - x ≠ 0) :
    (1 - y) / (1 - x) - 1 = (x - y) / (1 - x) := by
  field_simp [hx]
  ring

private lemma prime_mod4_eq1_ge_five {p : ℕ} (hp : Nat.Prime p) (h1 : p % 4 = 1) : 5 ≤ p := by
  have h2 := hp.two_le
  have hne1 : p ≠ 1 := hp.ne_one
  omega

private lemma prime_mod4_eq3_ge_three {p : ℕ} (hp : Nat.Prime p) (h3 : p % 4 = 3) : 3 ≤ p := by
  omega

/-- Generic holomorphy and explicit uniform constant bound `A1Bound` for `a ↦ A1Fun (sgn * a) c`. -/
lemma A1Fun_differentiableOn_and_norm_le {U : Set ℂ} (hU : IsOpen U) (c : ℂ) (hc : 0 ≤ c.re)
    (sgn : ℂ) (hU_re : ∀ a ∈ U, -(1 / 10 : ℝ) ≤ (sgn * a + c).re) :
    DifferentiableOn ℂ (fun a : ℂ => A1Fun (sgn * a) c) U ∧
    (∀ a ∈ U, ‖A1Fun (sgn * a) c‖ ≤ A1Bound) := by
  let f : ℕ → ℂ → ℂ := fun p a =>
    if Nat.Prime p ∧ p % 4 = 1 then
      (1 - 2 * (p : ℂ) ^ (-1 - sgn * a - c) + (p : ℂ) ^ (-1 - 2 * c)) *
      (1 - (p : ℂ) ^ (-1 - 2 * c)) / (1 - (p : ℂ) ^ (-1 - sgn * a - c)) ^ 2
    else 1
  let u : ℕ → ℝ := fun p =>
    if Nat.Prime p ∧ p % 4 = 1 then (64 / 9 : ℝ) * (p : ℝ) ^ (-(9 / 5 : ℝ)) else 0
  have hu_sum : Summable u := by
    have hnat := (summable_nat_rpow_neg (σ := 9 / 5) (by norm_num)).mul_left (64 / 9 : ℝ)
    refine Summable.of_nonneg_of_le (fun p => by dsimp [u]; split_ifs <;> positivity) (fun p => ?_) hnat
    dsimp [u]
    split_ifs with h1 h2
    · exfalso; exact h1.1.ne_zero h2
    · exact le_rfl
    · positivity
    · positivity
  have hu_half : ∀ p : ℕ, u p ≤ 1 / 2 := by
    intro p
    dsimp [u]
    split_ifs with hp
    · have hp5 : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast prime_mod4_eq1_ge_five hp.1 hp.2
      have h95 : (p : ℝ) ^ (-(9 / 5 : ℝ)) ≤ (5 : ℝ) ^ (-(9 / 5 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (by norm_num) hp5 (by norm_num)
      have hsq : (5 : ℝ) ^ (-(9 / 5 : ℝ)) = ((5 : ℝ) ^ (-(9 / 10 : ℝ))) ^ 2 := by
        rw [sq, ← Real.rpow_add (by norm_num)]; norm_num
      have hlt : ((5 : ℝ) ^ (-(9 / 10 : ℝ))) ^ 2 < (1 / 4 : ℝ) ^ 2 :=
        pow_lt_pow_left₀ five_rpow_neg_nine_tenths_lt (by positivity) (by norm_num)
      nlinarith
    · norm_num
  have hcpow_bd : ∀ p : ℕ, Nat.Prime p ∧ p % 4 = 1 → ∀ a ∈ U,
      ‖(p : ℂ) ^ (-1 - sgn * a - c)‖ ≤ (p : ℝ) ^ (-(9 / 10 : ℝ)) ∧
      ‖(p : ℂ) ^ (-1 - 2 * c)‖ ≤ (p : ℝ) ^ (-(9 / 10 : ℝ)) := by
    intro p hp a ha
    have hp5 : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast prime_mod4_eq1_ge_five hp.1 hp.2
    have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by linarith
    have hre1 : (-1 - sgn * a - c).re ≤ -(9 / 10 : ℝ) := by
      have h := hU_re a ha
      have : (-1 - sgn * a - c).re = -1 - (sgn * a + c).re := by
        simp [Complex.sub_re, Complex.add_re]; ring
      linarith
    have hre2 : (-1 - 2 * c).re ≤ -(9 / 10 : ℝ) := by
      simp [Complex.sub_re, Complex.mul_re]; linarith
    constructor
    · rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hp_pos]
      exact Real.rpow_le_rpow_of_exponent_le hp1 hre1
    · rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hp_pos]
      exact Real.rpow_le_rpow_of_exponent_le hp1 hre2
  have hden_ge : ∀ p : ℕ, Nat.Prime p ∧ p % 4 = 1 → ∀ a ∈ U,
      (3 / 4 : ℝ) ≤ ‖1 - (p : ℂ) ^ (-1 - sgn * a - c)‖ := by
    intro p hp a ha
    have hp5 : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast prime_mod4_eq1_ge_five hp.1 hp.2
    have hx := (hcpow_bd p hp a ha).1
    have hxlt : (p : ℝ) ^ (-(9 / 10 : ℝ)) < 1 / 4 :=
      (Real.rpow_le_rpow_of_nonpos (by norm_num) hp5 (by norm_num)).trans_lt five_rpow_neg_nine_tenths_lt
    have htri : ‖(1 : ℂ)‖ - ‖(p : ℂ) ^ (-1 - sgn * a - c)‖ ≤ ‖(1 : ℂ) - (p : ℂ) ^ (-1 - sgn * a - c)‖ :=
      norm_sub_norm_le _ _
    simp only [norm_one] at htri
    linarith
  have hf_diff : ∀ p : ℕ, DifferentiableOn ℂ (f p) U := by
    intro p
    dsimp [f]
    split_ifs with hp
    · have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.1.ne_zero
      intro a ha
      have hpow : DifferentiableAt ℂ (fun z : ℂ => (p : ℂ) ^ (-1 - sgn * z - c)) a := by
        have hlin : DifferentiableAt ℂ (fun z : ℂ => -1 - sgn * z - c) a :=
          ((differentiableAt_const (-1 : ℂ)).sub ((differentiableAt_const sgn).mul differentiableAt_id)).sub
            (differentiableAt_const c)
        exact hlin.const_cpow (Or.inl hp_ne)
      have hnum : DifferentiableAt ℂ
          (fun z : ℂ => (1 - 2 * (p : ℂ) ^ (-1 - sgn * z - c) + (p : ℂ) ^ (-1 - 2 * c)) *
            (1 - (p : ℂ) ^ (-1 - 2 * c))) a :=
        (((differentiableAt_const (1 : ℂ)).sub ((differentiableAt_const (2 : ℂ)).mul hpow)).add
          (differentiableAt_const _)).mul (differentiableAt_const _)
      have hden : DifferentiableAt ℂ (fun z : ℂ => (1 - (p : ℂ) ^ (-1 - sgn * z - c)) ^ 2) a :=
        ((differentiableAt_const (1 : ℂ)).sub hpow).pow 2
      have hden_ne : (1 - (p : ℂ) ^ (-1 - sgn * a - c)) ^ 2 ≠ 0 := by
        have h1 : 1 - (p : ℂ) ^ (-1 - sgn * a - c) ≠ 0 := by
          intro h0; have := hden_ge p hp a ha; rw [h0, norm_zero] at this; linarith
        exact pow_ne_zero 2 h1
      exact (hnum.div hden hden_ne).differentiableWithinAt
    · exact differentiableOn_const 1
  have hf_bd : ∀ p z, z ∈ U → ‖f p z - 1‖ ≤ u p := by
    intro p a ha
    dsimp [f, u]
    split_ifs with hp
    · have hd := hden_ge p hp a ha
      have hd_ne : 1 - (p : ℂ) ^ (-1 - sgn * a - c) ≠ 0 := by
        intro h0; rw [h0, norm_zero] at hd; linarith
      rw [A1_factor_sub_one hd_ne, norm_neg, norm_pow, norm_div]
      obtain ⟨hx, hy⟩ := hcpow_bd p hp a ha
      have hdiff : ‖(p : ℂ) ^ (-1 - sgn * a - c) - (p : ℂ) ^ (-1 - 2 * c)‖ ≤
          2 * (p : ℝ) ^ (-(9 / 10 : ℝ)) :=
        (norm_sub_le _ _).trans (by linarith)
      have hquot : ‖(p : ℂ) ^ (-1 - sgn * a - c) - (p : ℂ) ^ (-1 - 2 * c)‖ /
          ‖1 - (p : ℂ) ^ (-1 - sgn * a - c)‖ ≤ (8 / 3 : ℝ) * (p : ℝ) ^ (-(9 / 10 : ℝ)) := by
        calc
          ‖(p : ℂ) ^ (-1 - sgn * a - c) - (p : ℂ) ^ (-1 - 2 * c)‖ /
              ‖1 - (p : ℂ) ^ (-1 - sgn * a - c)‖
            ≤ (2 * (p : ℝ) ^ (-(9 / 10 : ℝ))) / (3 / 4) :=
              div_le_div₀ (by positivity) hdiff (by norm_num) hd
          _ = (8 / 3 : ℝ) * (p : ℝ) ^ (-(9 / 10 : ℝ)) := by ring
      have hsq := pow_le_pow_left₀ (by positivity) hquot 2
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.1.pos
      have hrp : ((p : ℝ) ^ (-(9 / 10 : ℝ))) ^ 2 = (p : ℝ) ^ (-(9 / 5 : ℝ)) := by
        rw [sq, ← Real.rpow_add hp_pos]; congr 1; norm_num
      calc
        (‖(p : ℂ) ^ (-1 - sgn * a - c) - (p : ℂ) ^ (-1 - 2 * c)‖ /
            ‖1 - (p : ℂ) ^ (-1 - sgn * a - c)‖) ^ 2
          ≤ ((8 / 3 : ℝ) * (p : ℝ) ^ (-(9 / 10 : ℝ))) ^ 2 := hsq
        _ = (64 / 9 : ℝ) * ((p : ℝ) ^ (-(9 / 10 : ℝ))) ^ 2 := by ring
        _ = (64 / 9 : ℝ) * (p : ℝ) ^ (-(9 / 5 : ℝ)) := by rw [hrp]
    · simp
  obtain ⟨_, _, hdiff, hbd⟩ := tprod_differentiableOn_and_norm_le hU hu_sum hu_half hf_diff hf_bd
  exact ⟨hdiff, hbd⟩

/-- Generic holomorphy and explicit uniform constant bound `A3Bound` for `a ↦ A3Fun (sgn * a) c`. -/
lemma A3Fun_differentiableOn_and_norm_le {U : Set ℂ} (hU : IsOpen U) (c : ℂ) (hc : 0 ≤ c.re)
    (sgn : ℂ) (hU_re : ∀ a ∈ U, -(1 / 4 : ℝ) ≤ (sgn * a + c).re) :
    DifferentiableOn ℂ (fun a : ℂ => A3Fun (sgn * a) c) U ∧
    (∀ a ∈ U, ‖A3Fun (sgn * a) c‖ ≤ A3Bound) := by
  let f : ℕ → ℂ → ℂ := fun p a =>
    if Nat.Prime p ∧ p % 4 = 3 then
      (1 - (p : ℂ) ^ (-2 - 4 * c)) / (1 - (p : ℂ) ^ (-2 - 2 * (sgn * a) - 2 * c))
    else 1
  let u : ℕ → ℝ := fun p =>
    if Nat.Prime p ∧ p % 4 = 3 then (5 / 2 : ℝ) * (p : ℝ) ^ (-(3 / 2 : ℝ)) else 0
  have hu_sum : Summable u := by
    have hnat := (summable_nat_rpow_neg (σ := 3 / 2) (by norm_num)).mul_left (5 / 2 : ℝ)
    refine Summable.of_nonneg_of_le (fun p => by dsimp [u]; split_ifs <;> positivity) (fun p => ?_) hnat
    dsimp [u]
    split_ifs with h1 h2
    · exfalso; exact h1.1.ne_zero h2
    · exact le_rfl
    · positivity
    · positivity
  have hu_half : ∀ p : ℕ, u p ≤ 1 / 2 := by
    intro p
    dsimp [u]
    split_ifs with hp
    · have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast prime_mod4_eq3_ge_three hp.1 hp.2
      have hlt : (p : ℝ) ^ (-(3 / 2 : ℝ)) < 1 / 5 :=
        (Real.rpow_le_rpow_of_nonpos (by norm_num) hp3 (by norm_num)).trans_lt three_rpow_neg_three_halves_lt
      linarith
    · norm_num
  have hcpow_bd : ∀ p : ℕ, Nat.Prime p ∧ p % 4 = 3 → ∀ a ∈ U,
      ‖(p : ℂ) ^ (-2 - 2 * (sgn * a) - 2 * c)‖ ≤ (p : ℝ) ^ (-(3 / 2 : ℝ)) ∧
      ‖(p : ℂ) ^ (-2 - 4 * c)‖ ≤ (p : ℝ) ^ (-(3 / 2 : ℝ)) := by
    intro p hp a ha
    have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast prime_mod4_eq3_ge_three hp.1 hp.2
    have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by linarith
    have hre1 : (-2 - 2 * (sgn * a) - 2 * c).re ≤ -(3 / 2 : ℝ) := by
      have h := hU_re a ha
      have : (-2 - 2 * (sgn * a) - 2 * c).re = -2 - 2 * (sgn * a + c).re := by
        simp [Complex.sub_re, Complex.add_re, Complex.mul_re]; ring
      linarith
    have hre2 : (-2 - 4 * c).re ≤ -(3 / 2 : ℝ) := by
      simp [Complex.sub_re, Complex.mul_re]; linarith
    constructor
    · rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hp_pos]
      exact Real.rpow_le_rpow_of_exponent_le hp1 hre1
    · rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hp_pos]
      exact Real.rpow_le_rpow_of_exponent_le hp1 hre2
  have hden_ge : ∀ p : ℕ, Nat.Prime p ∧ p % 4 = 3 → ∀ a ∈ U,
      (4 / 5 : ℝ) ≤ ‖1 - (p : ℂ) ^ (-2 - 2 * (sgn * a) - 2 * c)‖ := by
    intro p hp a ha
    have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast prime_mod4_eq3_ge_three hp.1 hp.2
    have hx := (hcpow_bd p hp a ha).1
    have hxlt : (p : ℝ) ^ (-(3 / 2 : ℝ)) < 1 / 5 :=
      (Real.rpow_le_rpow_of_nonpos (by norm_num) hp3 (by norm_num)).trans_lt three_rpow_neg_three_halves_lt
    have htri : ‖(1 : ℂ)‖ - ‖(p : ℂ) ^ (-2 - 2 * (sgn * a) - 2 * c)‖ ≤
        ‖(1 : ℂ) - (p : ℂ) ^ (-2 - 2 * (sgn * a) - 2 * c)‖ :=
      norm_sub_norm_le _ _
    simp only [norm_one] at htri
    linarith
  have hf_diff : ∀ p : ℕ, DifferentiableOn ℂ (f p) U := by
    intro p
    dsimp [f]
    split_ifs with hp
    · have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.1.ne_zero
      intro a ha
      have hpow : DifferentiableAt ℂ (fun z : ℂ => (p : ℂ) ^ (-2 - 2 * (sgn * z) - 2 * c)) a := by
        have hlin : DifferentiableAt ℂ (fun z : ℂ => -2 - 2 * (sgn * z) - 2 * c) a :=
          ((differentiableAt_const (-2 : ℂ)).sub
            ((differentiableAt_const (2 : ℂ)).mul ((differentiableAt_const sgn).mul differentiableAt_id))).sub
            (differentiableAt_const _)
        exact hlin.const_cpow (Or.inl hp_ne)
      have hden_ne : 1 - (p : ℂ) ^ (-2 - 2 * (sgn * a) - 2 * c) ≠ 0 := by
        intro h0; have := hden_ge p hp a ha; rw [h0, norm_zero] at this; linarith
      exact ((differentiableAt_const _).div ((differentiableAt_const (1 : ℂ)).sub hpow) hden_ne).differentiableWithinAt
    · exact differentiableOn_const 1
  have hf_bd : ∀ p z, z ∈ U → ‖f p z - 1‖ ≤ u p := by
    intro p a ha
    dsimp [f, u]
    split_ifs with hp
    · have hd := hden_ge p hp a ha
      have hd_ne : 1 - (p : ℂ) ^ (-2 - 2 * (sgn * a) - 2 * c) ≠ 0 := by
        intro h0; rw [h0, norm_zero] at hd; linarith
      rw [A3_factor_sub_one hd_ne, norm_div]
      obtain ⟨hx, hy⟩ := hcpow_bd p hp a ha
      have hdiff : ‖(p : ℂ) ^ (-2 - 2 * (sgn * a) - 2 * c) - (p : ℂ) ^ (-2 - 4 * c)‖ ≤
          2 * (p : ℝ) ^ (-(3 / 2 : ℝ)) :=
        (norm_sub_le _ _).trans (by linarith)
      calc
        ‖(p : ℂ) ^ (-2 - 2 * (sgn * a) - 2 * c) - (p : ℂ) ^ (-2 - 4 * c)‖ /
            ‖1 - (p : ℂ) ^ (-2 - 2 * (sgn * a) - 2 * c)‖
          ≤ (2 * (p : ℝ) ^ (-(3 / 2 : ℝ))) / (4 / 5) :=
            div_le_div₀ (by positivity) hdiff (by norm_num) hd
        _ = (5 / 2 : ℝ) * (p : ℝ) ^ (-(3 / 2 : ℝ)) := by ring
    · simp
  obtain ⟨_, _, hdiff, hbd⟩ := tprod_differentiableOn_and_norm_le hU hu_sum hu_half hf_diff hf_bd
  exact ⟨hdiff, hbd⟩

/-! ### Local holomorphy of `GFun`, `MFun`, derivative formula, and uniform bounds for `BFun`, `CFun` -/

private lemma MFun_diff_and_deriv {B : ℂ → ℂ} (hB : BetaCond B) {η ρ ρ_Z ρ_B Q : ℝ}
    (hη : 0 < η) (hη_le : η ≤ 1 / 16) (hρ_pos : 0 < ρ) (hρ_η : ρ ≤ η / 4) (hρ_400 : ρ ≤ 1 / 400)
    (hρ_Z_le : 2 * ρ ≤ ρ_Z) (hρ_B_le : 2 * ρ ≤ ρ_B) (hQ : 0 < Q)
    (hZ_diff : DifferentiableOn ℂ Zfun (Metric.ball (1 : ℂ) ρ_Z))
    (hB_lo : ∀ w ∈ Metric.ball (1 : ℂ) ρ_B, Real.pi / 8 ≤ ‖B w‖)
    {r : ℂ} (hr : r.re = η)
    (hG_diff : DifferentiableOn ℂ (fun a : ℂ => GFun B a r) (Metric.ball r (2 * ρ))) :
    DifferentiableOn ℂ (fun a : ℂ => MFun B Q a r) (Metric.ball r (2 * ρ)) ∧
    -deriv (fun a : ℂ => MFun B Q a r) r =
      BFun B r + ((Real.pi / (2 * Q) : ℝ) : ℂ) ^ (2 * r) / (1 - 2 * r) * CFun B r := by
  have hre_neg : ∀ a ∈ Metric.ball r (2 * ρ), -(1 / 10 : ℝ) ≤ ((-1 : ℂ) * a + r).re := by
    intro a ha
    rw [Metric.mem_ball, dist_eq_norm] at ha
    have hre_diff : |a.re - r.re| < 2 * ρ :=
      lt_of_le_of_lt (by simpa [Complex.sub_re] using Complex.abs_re_le_norm (a - r)) ha
    simp only [neg_one_mul, Complex.add_re, Complex.neg_re]
    linarith [(abs_lt.mp hre_diff).2]
  have hA1m := A1Fun_differentiableOn_and_norm_le (U := Metric.ball r (2 * ρ)) Metric.isOpen_ball
    r (by linarith) (-1) hre_neg
  have hA3m := A3Fun_differentiableOn_and_norm_le (U := Metric.ball r (2 * ρ)) Metric.isOpen_ball
    r (by linarith) (-1) (fun a ha => by linarith [hre_neg a ha])
  have hA1m_diff : DifferentiableOn ℂ (fun a : ℂ => A1Fun (-a) r) (Metric.ball r (2 * ρ)) := by
    simpa using hA1m.1
  have hA3m_diff : DifferentiableOn ℂ (fun a : ℂ => A3Fun (-a) r) (Metric.ball r (2 * ρ)) := by
    simpa using hA3m.1
  let H_Q : ℂ → ℂ := fun a =>
    ((Real.pi / (2 * Q) : ℝ) : ℂ) ^ (2 * a) / (1 - 2 * a) *
      (riemannZeta (1 - 2 * a) * B (1 + 2 * r) / B (1 - a + r) * A1Fun (-a) r * A3Fun (-a) r)
  have hHQ_diff : DifferentiableOn ℂ H_Q (Metric.ball r (2 * ρ)) := by
    intro a ha
    have ha_dist : ‖a - r‖ < 2 * ρ := by simpa [Metric.mem_ball, dist_eq_norm] using ha
    have hre_diff : |a.re - r.re| < 2 * ρ :=
      lt_of_le_of_lt (by simpa [Complex.sub_re] using Complex.abs_re_le_norm (a - r)) ha_dist
    have ha_lo : η / 2 < a.re := by linarith [(abs_lt.mp hre_diff).1]
    have ha_hi : a.re < 3 * η / 2 := by linarith [(abs_lt.mp hre_diff).2]
    have h1ar_B : 1 - a + r ∈ Metric.ball (1 : ℂ) ρ_B := by
      rw [Metric.mem_ball, dist_eq_norm]
      have : 1 - a + r - 1 = -(a - r) := by ring
      rw [this, norm_neg]; exact lt_of_lt_of_le ha_dist hρ_B_le
    have hpiQ_ne : ((Real.pi / (2 * Q) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (by positivity)
    have hd_pow : DifferentiableAt ℂ (fun z : ℂ => ((Real.pi / (2 * Q) : ℝ) : ℂ) ^ (2 * z)) a :=
      ((differentiableAt_const (2 : ℂ)).mul differentiableAt_id).const_cpow (Or.inl hpiQ_ne)
    have h12a_ne0 : 1 - 2 * a ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith
    have h12a_ne1 : 1 - 2 * a ≠ 1 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith
    have hd_12a : DifferentiableAt ℂ (fun z : ℂ => 1 - 2 * z) a :=
      (differentiableAt_const (1 : ℂ)).sub ((differentiableAt_const (2 : ℂ)).mul differentiableAt_id)
    have hd_zeta : DifferentiableAt ℂ (fun z : ℂ => riemannZeta (1 - 2 * z)) a :=
      DifferentiableAt.comp a (differentiableAt_riemannZeta h12a_ne1) hd_12a
    have hd_B1 : DifferentiableAt ℂ (fun z : ℂ => B (1 - z + r)) a :=
      DifferentiableAt.comp a (hB.1 (1 - a + r))
        (((differentiableAt_const (1 : ℂ)).sub differentiableAt_id).add (differentiableAt_const r))
    have hB1_ne : B (1 - a + r) ≠ 0 := by
      intro h0; have := hB_lo (1 - a + r) h1ar_B; rw [h0, norm_zero] at this; linarith [Real.pi_pos]
    have hd_pre : DifferentiableAt ℂ
        (fun z : ℂ => ((Real.pi / (2 * Q) : ℝ) : ℂ) ^ (2 * z) / (1 - 2 * z)) a :=
      hd_pow.div hd_12a h12a_ne0
    have hd_mid : DifferentiableAt ℂ
        (fun z : ℂ => riemannZeta (1 - 2 * z) * B (1 + 2 * r) / B (1 - z + r)) a :=
      (hd_zeta.mul (differentiableAt_const _)).div hd_B1 hB1_ne
    exact hd_pre.differentiableWithinAt.mul
      ((hd_mid.differentiableWithinAt.mul (hA1m_diff a ha)).mul (hA3m_diff a ha))
  have hZ_comp_diff : DifferentiableOn ℂ (fun a : ℂ => Zfun (1 - a + r)) (Metric.ball r (2 * ρ)) := by
    intro a ha
    have ha_dist : ‖a - r‖ < 2 * ρ := by simpa [Metric.mem_ball, dist_eq_norm] using ha
    have hmem : 1 - a + r ∈ Metric.ball (1 : ℂ) ρ_Z := by
      rw [Metric.mem_ball, dist_eq_norm]
      have : 1 - a + r - 1 = -(a - r) := by ring
      rw [this, norm_neg]; exact lt_of_lt_of_le ha_dist hρ_Z_le
    have hd_Z : DifferentiableAt ℂ Zfun (1 - a + r) :=
      (hZ_diff (1 - a + r) hmem).differentiableAt (Metric.isOpen_ball.mem_nhds hmem)
    exact (DifferentiableAt.comp a hd_Z
      (((differentiableAt_const (1 : ℂ)).sub differentiableAt_id).add (differentiableAt_const r))).differentiableWithinAt
  have hM_eq : ∀ a : ℂ, MFun B Q a r = GFun B a r + H_Q a * Zfun (1 - a + r) := by
    intro a
    dsimp only [MFun, GFun, H_Q]
    have h1 : 1 + 2 * -a = 1 - 2 * a := by ring
    have h2 : 1 + -a + r = 1 - a + r := by ring
    rw [h1, h2]
    ring
  have hM_diff : DifferentiableOn ℂ (fun a : ℂ => MFun B Q a r) (Metric.ball r (2 * ρ)) :=
    (hG_diff.add (hHQ_diff.mul hZ_comp_diff)).congr fun a _ => hM_eq a
  have hderiv_M : -deriv (fun a : ℂ => MFun B Q a r) r =
      BFun B r + ((Real.pi / (2 * Q) : ℝ) : ℂ) ^ (2 * r) / (1 - 2 * r) * CFun B r := by
    have hr_mem : r ∈ Metric.ball r (2 * ρ) := Metric.mem_ball_self (by positivity)
    have hd_G : HasDerivAt (fun a : ℂ => GFun B a r) (deriv (fun a : ℂ => GFun B a r) r) r :=
      ((hG_diff r hr_mem).differentiableAt (Metric.isOpen_ball.mem_nhds hr_mem)).hasDerivAt
    have hd_HQ : HasDerivAt H_Q (deriv H_Q r) r :=
      ((hHQ_diff r hr_mem).differentiableAt (Metric.isOpen_ball.mem_nhds hr_mem)).hasDerivAt
    have hd_Z1 : HasDerivAt (fun a : ℂ => Zfun (1 - a + r)) (-1) r := by
      have hlin : HasDerivAt (fun a : ℂ => 1 - a + r) (-1) r := by
        simpa using ((hasDerivAt_const r (1 : ℂ)).sub (hasDerivAt_id r)).add_const r
      have h1rr : 1 - r + r = (1 : ℂ) := by ring
      have hZ_at : HasDerivAt Zfun 1 (1 - r + r) := by rw [h1rr]; exact hasDerivAt_Zfun_one
      have hc := HasDerivAt.comp (h := fun a : ℂ => 1 - a + r) r hZ_at hlin
      simpa [Function.comp_def] using hc
    have hZ0 : Zfun (1 - r + r) = 0 := by
      have : 1 - r + r = (1 : ℂ) := by ring
      rw [this]; simp [Zfun]
    have hd_prod : HasDerivAt (fun a : ℂ => H_Q a * Zfun (1 - a + r)) (-H_Q r) r := by
      have hm := hd_HQ.fun_mul hd_Z1
      rw [hZ0] at hm
      simpa using hm
    have hd_sum : HasDerivAt (fun a : ℂ => MFun B Q a r) (deriv (fun a : ℂ => GFun B a r) r + (-H_Q r)) r := by
      have hfun : (fun a : ℂ => MFun B Q a r) = fun a : ℂ => GFun B a r + H_Q a * Zfun (1 - a + r) :=
        funext hM_eq
      rw [hfun]
      exact hd_G.add hd_prod
    rw [hd_sum.deriv]
    have hHQr : H_Q r = ((Real.pi / (2 * Q) : ℝ) : ℂ) ^ (2 * r) / (1 - 2 * r) * CFun B r := by
      dsimp only [H_Q, CFun]
      have : 1 - r + r = (1 : ℂ) := by ring
      rw [this]
    rw [hHQr]; dsimp only [BFun]; ring
  exact ⟨hM_diff, hderiv_M⟩

/-- Radius `ρ > 0` depending only on `B` and `η` on which `MFun B Q · r` is holomorphic and `BFun`, `CFun` are bounded. -/
lemma exists_cauchy_radius_MFun {B : ℂ → ℂ} (hB : BetaCond B) {η : ℝ} (hη : 0 < η) (hη_le : η ≤ 1 / 16) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ η / 4 ∧ ρ ≤ 1 / 400 ∧
      (∀ (Q : ℝ), 0 < Q → ∀ r : ℂ, r.re = η →
        DifferentiableOn ℂ (fun a : ℂ => GFun B a r) (Metric.ball r (2 * ρ)) ∧
        DifferentiableOn ℂ (fun a : ℂ => MFun B Q a r) (Metric.ball r (2 * ρ)) ∧
        -deriv (fun a : ℂ => MFun B Q a r) r =
          BFun B r + ((Real.pi / (2 * Q) : ℝ) : ℂ) ^ (2 * r) / (1 - 2 * r) * CFun B r) ∧
      (∃ C_B C_C : ℝ, 0 < C_B ∧ 0 < C_C ∧ ∀ r : ℂ, r.re = η →
        ‖BFun B r‖ ≤ C_B ∧ ‖CFun B r‖ ≤ C_C * (1 + |r.im|)) := by
  obtain ⟨ρ_Z, hρ_Z, hZ_diff⟩ := exists_ball_differentiableOn_Zfun_one
  have hB1 : B 1 = ((Real.pi / 4 : ℝ) : ℂ) := beta_one_eq_pi_div_four hB
  have hB1_norm : ‖B 1‖ = Real.pi / 4 := by
    rw [hB1, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hB_near1 : ∃ ρ_B : ℝ, 0 < ρ_B ∧ ∀ w ∈ Metric.ball (1 : ℂ) ρ_B, Real.pi / 8 ≤ ‖B w‖ := by
    have hcont : ContinuousAt (fun w : ℂ => ‖B w‖) 1 := (hB.1.continuous.norm).continuousAt
    have hev : ∀ᶠ w in 𝓝 (1 : ℂ), Real.pi / 8 < ‖B w‖ :=
      hcont.eventually (Ioi_mem_nhds (by dsimp; rw [hB1_norm]; linarith [Real.pi_pos]))
    rw [Metric.eventually_nhds_iff] at hev
    obtain ⟨ρ_B, hρ_B, hgt⟩ := hev
    exact ⟨ρ_B, hρ_B, fun w hw => (hgt hw).le⟩
  obtain ⟨ρ_B, hρ_B, hB_lo⟩ := hB_near1
  let ρ : ℝ := min (min (η / 4) (1 / 400)) (min (ρ_Z / 4) (ρ_B / 4))
  have hρ_pos : 0 < ρ := by dsimp [ρ]; positivity
  have hρ_η : ρ ≤ η / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have hρ_400 : ρ ≤ 1 / 400 := (min_le_left _ _).trans (min_le_right _ _)
  have hρ_Z_le : 2 * ρ ≤ ρ_Z := by
    have : ρ ≤ ρ_Z / 4 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hρ_B_le : 2 * ρ ≤ ρ_B := by
    have : ρ ≤ ρ_B / 4 := (min_le_right _ _).trans (min_le_right _ _)
    linarith
  obtain ⟨c_B, hc_B_pos, hc_B_ge⟩ := norm_beta_ge_of_one_lt_re hB (δ := η) hη
  have hball_props : ∀ (r : ℂ), r.re = η → ∀ a ∈ Metric.ball r (2 * ρ),
      η / 2 < a.re ∧ a.re < 3 * η / 2 ∧
      1 + η < (1 + 2 * a).re ∧ 1 + η < (1 + a + r).re ∧
      -(1 / 10 : ℝ) ≤ (1 * a + r).re ∧ -(1 / 10 : ℝ) ≤ ((-1) * a + r).re := by
    intro r hr a ha
    rw [Metric.mem_ball, dist_eq_norm] at ha
    have hre_diff : |a.re - r.re| < 2 * ρ :=
      lt_of_le_of_lt (by simpa [Complex.sub_re] using Complex.abs_re_le_norm (a - r)) ha
    have ha_lo : η / 2 < a.re := by linarith [(abs_lt.mp hre_diff).1]
    have ha_hi : a.re < 3 * η / 2 := by linarith [(abs_lt.mp hre_diff).2]
    refine ⟨ha_lo, ha_hi, ?_, ?_, ?_, ?_⟩
    · simp [Complex.add_re, Complex.mul_re]; linarith
    · simp [Complex.add_re]; linarith
    · simp [Complex.add_re]; linarith
    · simp [Complex.add_re]; linarith
  let M_G : ℝ := (1 + 1 / η) * (1 + 1 / (2 * η)) * (1 + 1 / η) / c_B * A1Bound * A3Bound
  have hMG_pos : 0 < M_G := by
    dsimp [M_G]; have hA1 := A1Bound_pos; have hA3 := A3Bound_pos; positivity
  have hG_main : ∀ r : ℂ, r.re = η →
      DifferentiableOn ℂ (fun a : ℂ => GFun B a r) (Metric.ball r (2 * ρ)) ∧
      ∀ a ∈ Metric.ball r (2 * ρ), ‖GFun B a r‖ ≤ M_G := by
    intro r hr
    have hA1 := A1Fun_differentiableOn_and_norm_le (U := Metric.ball r (2 * ρ)) Metric.isOpen_ball
      r (by linarith) 1 (fun a ha => (hball_props r hr a ha).2.2.2.2.1)
    have hA3 := A3Fun_differentiableOn_and_norm_le (U := Metric.ball r (2 * ρ)) Metric.isOpen_ball
      r (by linarith) 1 (fun a ha => by linarith [(hball_props r hr a ha).2.2.2.2.1])
    have hA1_diff : DifferentiableOn ℂ (fun a : ℂ => A1Fun a r) (Metric.ball r (2 * ρ)) := by
      simpa using hA1.1
    have hA3_diff : DifferentiableOn ℂ (fun a : ℂ => A3Fun a r) (Metric.ball r (2 * ρ)) := by
      simpa using hA3.1
    constructor
    · intro a ha
      obtain ⟨_, _, h12a, h1ar, _, _⟩ := hball_props r hr a ha
      have h12a_ne : 1 + 2 * a ≠ 1 := by intro h; have := congrArg Complex.re h; simp at this; linarith
      have h1ar_ne : 1 + a + r ≠ 1 := by intro h; have := congrArg Complex.re h; simp at this; linarith
      have hd_z1 : DifferentiableAt ℂ (fun z : ℂ => riemannZeta (1 + 2 * z)) a :=
        (differentiableAt_riemannZeta h12a_ne).comp a
          ((differentiableAt_const (1 : ℂ)).add ((differentiableAt_const (2 : ℂ)).mul differentiableAt_id))
      have hd_Z : DifferentiableAt ℂ (fun z : ℂ => Zfun (1 + z + r)) a := by
        have hloc : (fun z : ℂ => Zfun (1 + z + r)) =ᶠ[𝓝 a] fun z : ℂ => (riemannZeta (1 + z + r))⁻¹ := by
          have hopen : IsOpen {z : ℂ | 1 < (1 + z + r).re} :=
            isOpen_lt continuous_const (Complex.continuous_re.comp ((continuous_const.add continuous_id).add continuous_const))
          filter_upwards [hopen.mem_nhds (by linarith : 1 < (1 + a + r).re)] with z hz
          have hne : 1 + z + r ≠ 1 := by
            intro h; have h1 := congrArg Complex.re h; rw [Complex.one_re] at h1; linarith [Set.mem_setOf_eq.mp hz]
          simp [Zfun, hne]
        have hd_inv : DifferentiableAt ℂ (fun z : ℂ => (riemannZeta (1 + z + r))⁻¹) a :=
          ((differentiableAt_riemannZeta h1ar_ne).comp a
            (((differentiableAt_const (1 : ℂ)).add differentiableAt_id).add (differentiableAt_const r))).inv
            (riemannZeta_ne_zero_of_one_le_re (by dsimp; linarith))
        exact hd_inv.congr_of_eventuallyEq hloc
      have hd_B : DifferentiableAt ℂ (fun z : ℂ => B (1 + z + r)) a :=
        (hB.1 (1 + a + r)).comp a
          (((differentiableAt_const (1 : ℂ)).add differentiableAt_id).add (differentiableAt_const r))
      have hB_ne : B (1 + a + r) ≠ 0 := beta_ne_zero_of_one_le_re hB (by linarith)
      have hd_pre : DifferentiableAt ℂ
          (fun z : ℂ => riemannZeta (1 + 2 * z) * B (1 + 2 * r) * Zfun (1 + z + r) / B (1 + z + r)) a :=
        ((hd_z1.mul (differentiableAt_const _)).mul hd_Z).div hd_B hB_ne
      exact ((hd_pre.differentiableWithinAt.mul (hA1_diff a ha)).mul (hA3_diff a ha))
    · intro a ha
      obtain ⟨_, _, h12a, h1ar, _, _⟩ := hball_props r hr a ha
      have h1ar_ne : 1 + a + r ≠ 1 := by intro h; have := congrArg Complex.re h; simp at this; linarith
      have hz1_bd : ‖riemannZeta (1 + 2 * a)‖ ≤ 1 + 1 / η :=
        (norm_riemannZeta_le_of_one_lt_re (by linarith)).trans (by
          have : 1 / ((1 + 2 * a).re - 1) ≤ 1 / η := one_div_le_one_div_of_le hη (by linarith)
          linarith)
      have hB2r_bd : ‖B (1 + 2 * r)‖ ≤ 1 + 1 / (2 * η) := by
        have hre : (1 + 2 * r).re = 1 + 2 * η := by simp [Complex.add_re, Complex.mul_re, hr]
        have h1 := norm_beta_le_of_one_lt_re hB (s := 1 + 2 * r) (by linarith)
        rw [hre] at h1; simpa using h1
      have hZ_bd : ‖Zfun (1 + a + r)‖ ≤ 1 + 1 / η := by
        simp only [Zfun, h1ar_ne, ↓reduceIte]
        exact (norm_inv_riemannZeta_le_of_one_lt_re (by linarith)).trans (by
          have : 1 / ((1 + a + r).re - 1) ≤ 1 / η := one_div_le_one_div_of_le hη (by linarith)
          linarith)
      have hB_ge : c_B ≤ ‖B (1 + a + r)‖ := hc_B_ge (1 + a + r) (by linarith)
      have hA1_bd : ‖A1Fun a r‖ ≤ A1Bound := by simpa using hA1.2 a ha
      have hA3_bd : ‖A3Fun a r‖ ≤ A3Bound := by simpa using hA3.2 a ha
      have hA1p : 0 < A1Bound := A1Bound_pos
      dsimp only [GFun]
      rw [norm_mul, norm_mul, norm_div, norm_mul, norm_mul]
      have hdiv_bd : ‖riemannZeta (1 + 2 * a)‖ * ‖B (1 + 2 * r)‖ * ‖Zfun (1 + a + r)‖ / ‖B (1 + a + r)‖ ≤
          (1 + 1 / η) * (1 + 1 / (2 * η)) * (1 + 1 / η) / c_B := by
        refine div_le_div₀ (by positivity) ?_ hc_B_pos hB_ge
        gcongr
      calc
        ‖riemannZeta (1 + 2 * a)‖ * ‖B (1 + 2 * r)‖ * ‖Zfun (1 + a + r)‖ / ‖B (1 + a + r)‖ *
            ‖A1Fun a r‖ * ‖A3Fun a r‖
          ≤ ((1 + 1 / η) * (1 + 1 / (2 * η)) * (1 + 1 / η) / c_B) * A1Bound * A3Bound := by
            gcongr
        _ = M_G := rfl
  have hM_main : ∀ (Q : ℝ), 0 < Q → ∀ r : ℂ, r.re = η →
      DifferentiableOn ℂ (fun a : ℂ => GFun B a r) (Metric.ball r (2 * ρ)) ∧
      DifferentiableOn ℂ (fun a : ℂ => MFun B Q a r) (Metric.ball r (2 * ρ)) ∧
      -deriv (fun a : ℂ => MFun B Q a r) r =
        BFun B r + ((Real.pi / (2 * Q) : ℝ) : ℂ) ^ (2 * r) / (1 - 2 * r) * CFun B r := by
    intro Q hQ r hr
    have hG_diff := (hG_main r hr).1
    have hM := MFun_diff_and_deriv hB hη hη_le hρ_pos hρ_η hρ_400 hρ_Z_le hρ_B_le hQ hZ_diff hB_lo hr hG_diff
    exact ⟨hG_diff, hM.1, hM.2⟩
  -- Uniform bounds on `BFun` and `CFun`
  let C_B : ℝ := M_G / ρ
  let C_C : ℝ := (2 / η) * (1 + 1 / (2 * η)) * (4 / Real.pi) * A1Bound * A3Bound
  have hCB_pos : 0 < C_B := div_pos hMG_pos hρ_pos
  have hCC_pos : 0 < C_C := by
    dsimp [C_C]
    have hA1 := A1Bound_pos
    have hA3 := A3Bound_pos
    have hpi := Real.pi_pos
    positivity
  refine ⟨ρ, hρ_pos, hρ_η, hρ_400, hM_main, C_B, C_C, hCB_pos, hCC_pos, fun r hr => ?_⟩
  constructor
  · dsimp only [BFun]
    rw [norm_neg]
    have hsub : Metric.closedBall r ρ ⊆ Metric.ball r (2 * ρ) :=
      Metric.closedBall_subset_ball (by linarith)
    rw [← Complex.cderiv_eq_deriv Metric.isOpen_ball (hG_main r hr).1 hρ_pos hsub]
    refine Complex.norm_cderiv_le hρ_pos fun w hw => ?_
    exact (hG_main r hr).2 w (hsub (Metric.sphere_subset_closedBall hw))
  · dsimp only [CFun]
    rw [norm_mul, norm_mul, norm_div, norm_mul]
    have hz_bd : ‖riemannZeta (1 - 2 * r)‖ ≤ (2 / η) * (1 + |r.im|) := by
      have hre : 2 * η ≤ (1 - 2 * r).re := by simp [Complex.sub_re, Complex.mul_re, hr]; linarith
      have h1 : 2 * η ≤ ‖(1 - 2 * r) - 1‖ := by
        have hsub : (1 - 2 * r) - 1 = -(2 * r) := by ring
        rw [hsub, norm_neg, norm_mul, Complex.norm_ofNat]
        have hre_le : η ≤ ‖r‖ := by rw [← hr]; exact Complex.re_le_norm r
        linarith
      have hzeta := norm_riemannZeta_le_of_re_pos (δ := 2 * η) (by positivity) hre h1
      have hnorm_12r : ‖1 - 2 * r‖ ≤ 2 * (1 + |r.im|) := by
        have h1r := Complex.norm_le_abs_re_add_abs_im (1 - 2 * r)
        have hre_val : (1 - 2 * r).re = 1 - 2 * η := by simp [Complex.sub_re, Complex.mul_re, hr]
        have him_val : (1 - 2 * r).im = -2 * r.im := by simp [Complex.sub_im, Complex.mul_im]
        rw [hre_val, him_val, abs_of_nonneg (by linarith), abs_mul, abs_neg, abs_of_nonneg (by norm_num)] at h1r
        linarith
      calc
        ‖riemannZeta (1 - 2 * r)‖ ≤ (2 / (2 * η)) * ‖1 - 2 * r‖ := hzeta
        _ ≤ (2 / (2 * η)) * (2 * (1 + |r.im|)) := mul_le_mul_of_nonneg_left hnorm_12r (by positivity)
        _ = (2 / η) * (1 + |r.im|) := by field_simp [hη.ne']
    have hB2r_bd : ‖B (1 + 2 * r)‖ ≤ 1 + 1 / (2 * η) := by
      have hre : (1 + 2 * r).re = 1 + 2 * η := by simp [Complex.add_re, Complex.mul_re, hr]
      have h1 := norm_beta_le_of_one_lt_re hB (s := 1 + 2 * r) (by linarith)
      rw [hre] at h1; simpa using h1
    have hA1m := A1Fun_differentiableOn_and_norm_le (U := Metric.ball r (2 * ρ)) Metric.isOpen_ball
      r (by linarith) (-1) (fun a ha => (hball_props r hr a ha).2.2.2.2.2)
    have hA3m := A3Fun_differentiableOn_and_norm_le (U := Metric.ball r (2 * ρ)) Metric.isOpen_ball
      r (by linarith) (-1) (fun a ha => by linarith [(hball_props r hr a ha).2.2.2.2.2])
    have hr_mem : r ∈ Metric.ball r (2 * ρ) := Metric.mem_ball_self (by positivity)
    have hA1_bd : ‖A1Fun (-r) r‖ ≤ A1Bound := by simpa using hA1m.2 r hr_mem
    have hA3_bd : ‖A3Fun (-r) r‖ ≤ A3Bound := by simpa using hA3m.2 r hr_mem
    have hA1p : 0 < A1Bound := A1Bound_pos
    rw [hB1_norm]
    calc
      ‖riemannZeta (1 - 2 * r)‖ * ‖B (1 + 2 * r)‖ / (Real.pi / 4) * ‖A1Fun (-r) r‖ * ‖A3Fun (-r) r‖
        ≤ ((2 / η) * (1 + |r.im|)) * (1 + 1 / (2 * η)) / (Real.pi / 4) * A1Bound * A3Bound := by
          gcongr
      _ = C_C * (1 + |r.im|) := by dsimp [C_C]; ring

/-! ### Differentiated ratios formula (`eqc:differentiated`) -/

/-- Differentiated ratios average on `r.re = η`, `|r.im| ≤ Y^(3/4)`, `Y ≥ max Q₀ (exp (2 / η))`. -/
theorem differentiated_ratios {L : ℕ → ℂ → ℂ} {B : ℂ → ℂ} {ω : ℝ}
    (hL : AngleCond L) (hB : BetaCond B) (hRC : RatiosCond L B ω)
    (hGRH : ∀ k : ℕ, 0 < k → ∀ s : ℂ, 0 < s.re → s.re < 1 → L k s = 0 → s.re = 1 / 2)
    {η : ℝ} (hη : 0 < η) (hη_le : η ≤ 1 / 16)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C Q₀ : ℝ, 0 < C ∧ 2 ≤ Q₀ ∧
      ∀ Y : ℝ, max Q₀ (Real.exp (2 / η)) ≤ Y →
        ∀ r : ℂ, r.re = η → |r.im| ≤ Y ^ (3 / 4 : ℝ) →
          ‖(∑ k ∈ Finset.Icc 1 ⌊Y⌋₊, -(deriv (L k) (1 / 2 + r) / L k (1 / 2 + r))) -
            ((Y : ℂ) * BFun B r +
              ((Real.pi / 2 : ℝ) : ℂ) ^ (2 * r) * (Y : ℂ) ^ (1 - 2 * r) / (1 - 2 * r) * CFun B r)‖
            ≤ C * Y ^ (1 - ω + ε) := by
  obtain ⟨ρ, hρ_pos, hρ_η, hρ_400, hM_main, _⟩ := exists_cauchy_radius_MFun hB hη hη_le
  obtain ⟨C_rc, Q₀, hC_rc, hQ₀, hRC_bd⟩ := hRC ε hε
  refine ⟨C_rc / ρ, Q₀, div_pos hC_rc hρ_pos, hQ₀, fun Y hY r hr hrim => ?_⟩
  have hYQ₀ : Q₀ ≤ Y := le_trans (le_max_left _ _) hY
  have hYexp : Real.exp (2 / η) ≤ Y := le_trans (le_max_right _ _) hY
  have hY2 : (2 : ℝ) ≤ Y := le_trans hQ₀ hYQ₀
  have hYpos : (0 : ℝ) < Y := by linarith
  have hlogY_ge : 2 / η ≤ Real.log Y := by
    have := Real.log_le_log (Real.exp_pos _) hYexp
    rwa [Real.log_exp] at this
  have h2_div_log : 2 / Real.log Y ≤ r.re := by
    rw [hr]
    have hlog_pos : 0 < Real.log Y := lt_of_lt_of_le (by positivity) hlogY_ge
    rw [div_le_iff₀ hlog_pos]
    have h1 := (div_le_iff₀ hη).mp hlogY_ge
    linarith
  have hL_ne : ∀ k ∈ Finset.Icc 1 ⌊Y⌋₊, L k (1 / 2 + r) ≠ 0 := by
    intro k hk h0
    have hk_pos : 0 < k := (Finset.mem_Icc.mp hk).1
    have hre_val : (1 / 2 + r).re = 1 / 2 + η := by simp [Complex.add_re, hr]
    have hhalf := hGRH k hk_pos (1 / 2 + r) (by linarith) (by linarith) h0
    linarith
  let E : ℂ → ℂ := fun a =>
    (∑ k ∈ Finset.Icc 1 ⌊Y⌋₊, L k (1 / 2 + a) / L k (1 / 2 + r)) / (Y : ℂ) - MFun B Y a r
  have hE_diff : DifferentiableOn ℂ E (Metric.ball r (2 * ρ)) := by
    have hsum_diff : Differentiable ℂ
        (fun a : ℂ => (∑ k ∈ Finset.Icc 1 ⌊Y⌋₊, L k (1 / 2 + a) / L k (1 / 2 + r)) / (Y : ℂ)) := by
      refine (Differentiable.fun_sum fun k hk => ?_).div_const (Y : ℂ)
      have hk_pos : 0 < k := (Finset.mem_Icc.mp hk).1
      exact ((hL.1 k hk_pos).comp ((differentiable_const (1 / 2 : ℂ)).add differentiable_id)).div_const _
    exact hsum_diff.differentiableOn.sub (hM_main Y hYpos r hr).2.1
  have hE_sphere : ∀ a ∈ Metric.sphere r ρ, ‖E a‖ ≤ C_rc * Y ^ (-ω + ε) := by
    intro a ha
    rw [Metric.mem_sphere, dist_eq_norm] at ha
    have ha_ne0 : a ≠ 0 := by
      intro h0
      have hre_diff := (abs_le.mp ((Complex.abs_re_le_norm (a - r)).trans ha.le)).1
      rw [h0, zero_sub, Complex.neg_re, hr] at hre_diff
      linarith
    obtain ⟨v, hv_eq, hv_bd⟩ := hRC_bd Y hYQ₀ a r h2_div_log (by linarith) hrim (by linarith)
    simp only [ha_ne0, ↓reduceIte] at hv_eq
    rw [hv_eq] at hv_bd
    exact hv_bd
  have hsub : Metric.closedBall r ρ ⊆ Metric.ball r (2 * ρ) :=
    Metric.closedBall_subset_ball (by linarith)
  have hderivE_bd : ‖deriv E r‖ ≤ (C_rc * Y ^ (-ω + ε)) / ρ := by
    rw [← Complex.cderiv_eq_deriv Metric.isOpen_ball hE_diff hρ_pos hsub]
    exact Complex.norm_cderiv_le hρ_pos hE_sphere
  have hderivE_val : deriv E r =
      (∑ k ∈ Finset.Icc 1 ⌊Y⌋₊, deriv (L k) (1 / 2 + r) / L k (1 / 2 + r)) / (Y : ℂ) -
        deriv (fun a : ℂ => MFun B Y a r) r := by
    have hr_mem : r ∈ Metric.ball r (2 * ρ) := Metric.mem_ball_self (by positivity)
    have hd_sum : HasDerivAt
        (fun a : ℂ => (∑ k ∈ Finset.Icc 1 ⌊Y⌋₊, L k (1 / 2 + a) / L k (1 / 2 + r)) / (Y : ℂ))
        ((∑ k ∈ Finset.Icc 1 ⌊Y⌋₊, deriv (L k) (1 / 2 + r) / L k (1 / 2 + r)) / (Y : ℂ)) r := by
      refine (HasDerivAt.fun_sum fun k hk => ?_).div_const (Y : ℂ)
      have hk_pos : 0 < k := (Finset.mem_Icc.mp hk).1
      have h1 : HasDerivAt (fun a : ℂ => 1 / 2 + a) 1 r := by
        simpa using (hasDerivAt_id r).const_add (1 / 2 : ℂ)
      have h2 := ((hL.1 k hk_pos (1 / 2 + r)).hasDerivAt.comp r h1).div_const (L k (1 / 2 + r))
      simpa using h2
    have hd_M : HasDerivAt (fun a : ℂ => MFun B Y a r) (deriv (fun a : ℂ => MFun B Y a r) r) r :=
      (((hM_main Y hYpos r hr).2.1 r hr_mem).differentiableAt (Metric.isOpen_ball.mem_nhds hr_mem)).hasDerivAt
    exact (hd_sum.sub hd_M).deriv
  have hY_ne : (Y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hYpos.ne'
  have hpow_rw : (Y : ℂ) * ((Real.pi / (2 * Y) : ℝ) : ℂ) ^ (2 * r) =
      ((Real.pi / 2 : ℝ) : ℂ) ^ (2 * r) * (Y : ℂ) ^ (1 - 2 * r) := by
    have hsplit : Real.pi / (2 * Y) = (Real.pi / 2) * Y⁻¹ := by ring
    rw [hsplit, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (by positivity) (by positivity)]
    have hYinv : ((Y⁻¹ : ℝ) : ℂ) ^ (2 * r) = (Y : ℂ) ^ (-(2 * r)) := by
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (inv_ne_zero hYpos.ne')),
        Complex.cpow_def_of_ne_zero hY_ne, ← Complex.ofReal_log (inv_nonneg.mpr hYpos.le),
        ← Complex.ofReal_log hYpos.le, Real.log_inv, Complex.ofReal_neg]
      congr 1; ring
    rw [hYinv]
    have hY1 : (Y : ℂ) * (Y : ℂ) ^ (-(2 * r)) = (Y : ℂ) ^ (1 - 2 * r) := by
      calc
        (Y : ℂ) * (Y : ℂ) ^ (-(2 * r)) = (Y : ℂ) ^ (1 : ℂ) * (Y : ℂ) ^ (-(2 * r)) := by
          rw [Complex.cpow_one]
        _ = (Y : ℂ) ^ ((1 : ℂ) + -(2 * r)) := (Complex.cpow_add _ _ hY_ne).symm
        _ = (Y : ℂ) ^ (1 - 2 * r) := by rw [sub_eq_add_neg]
    calc
      (Y : ℂ) * (((Real.pi / 2 : ℝ) : ℂ) ^ (2 * r) * (Y : ℂ) ^ (-(2 * r)))
        = ((Real.pi / 2 : ℝ) : ℂ) ^ (2 * r) * ((Y : ℂ) * (Y : ℂ) ^ (-(2 * r))) := by ring
      _ = ((Real.pi / 2 : ℝ) : ℂ) ^ (2 * r) * (Y : ℂ) ^ (1 - 2 * r) := by rw [hY1]
  have hident : -(Y : ℂ) * deriv E r =
      (∑ k ∈ Finset.Icc 1 ⌊Y⌋₊, -(deriv (L k) (1 / 2 + r) / L k (1 / 2 + r))) -
        ((Y : ℂ) * BFun B r +
          ((Real.pi / 2 : ℝ) : ℂ) ^ (2 * r) * (Y : ℂ) ^ (1 - 2 * r) / (1 - 2 * r) * CFun B r) := by
    rw [hderivE_val, mul_sub, neg_mul, mul_div_cancel₀ _ hY_ne, ← Finset.sum_neg_distrib,
      neg_mul, sub_neg_eq_add]
    have hM_val : (Y : ℂ) * deriv (fun a : ℂ => MFun B Y a r) r =
        -((Y : ℂ) * (BFun B r + ((Real.pi / (2 * Y) : ℝ) : ℂ) ^ (2 * r) / (1 - 2 * r) * CFun B r)) := by
      have h1 := (hM_main Y hYpos r hr).2.2
      rw [← h1]; ring
    rw [hM_val]
    have hterm : (Y : ℂ) * (BFun B r + ((Real.pi / (2 * Y) : ℝ) : ℂ) ^ (2 * r) / (1 - 2 * r) * CFun B r) =
        (Y : ℂ) * BFun B r + ((Real.pi / 2 : ℝ) : ℂ) ^ (2 * r) * (Y : ℂ) ^ (1 - 2 * r) / (1 - 2 * r) * CFun B r := by
      rw [mul_add, ← mul_assoc, mul_div_assoc', hpow_rw]
    rw [hterm]
    ring
  rw [← hident, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hYpos.le]
  calc
    Y * ‖deriv E r‖ ≤ Y * ((C_rc * Y ^ (-ω + ε)) / ρ) :=
      mul_le_mul_of_nonneg_left hderivE_bd hYpos.le
    _ = (C_rc / ρ) * (Y * Y ^ (-ω + ε)) := by ring
    _ = (C_rc / ρ) * Y ^ (1 - ω + ε) := by
      congr 1
      calc
        Y * Y ^ (-ω + ε) = Y ^ (1 : ℝ) * Y ^ (-ω + ε) := by rw [Real.rpow_one]
        _ = Y ^ (1 + (-ω + ε)) := (Real.rpow_add hYpos _ _).symm
        _ = Y ^ (1 - ω + ε) := by congr 1; ring

/-! ### Schwartz rapid decay, Abel summation, and IBP on `(0, ∞)` -/

lemma norm_deriv_eq_norm_iteratedFDeriv_one {f : ℝ → ℂ} (u : ℝ) :
    ‖deriv f u‖ = ‖iteratedFDeriv ℝ 1 f u‖ := by
  rw [norm_iteratedFDeriv_one]
  apply le_antisymm
  · have h1 : deriv f u = fderiv ℝ f u 1 := rfl
    rw [h1]
    simpa using (fderiv ℝ f u).le_opNorm 1
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
    have hx : fderiv ℝ f u x = x • deriv f u := by
      have : x = x • (1 : ℝ) := by simp
      conv_lhs => rw [this, map_smul]
      rfl
    rw [hx, norm_smul, Real.norm_eq_abs]
    rw [mul_comm]

lemma schwartz_rapid_decay (g : 𝓢(ℝ, ℂ)) (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : ℝ, (1 + |u|) ^ N * ‖g u‖ ≤ C := by
  let B0 : ℝ := (SchwartzMap.seminorm ℂ 0 0) g
  let BN : ℝ := (SchwartzMap.seminorm ℂ N 0) g
  refine ⟨2 ^ N * (B0 + BN + 1), by positivity, fun u => ?_⟩
  have h0 : ‖g u‖ ≤ B0 := by simpa [B0] using SchwartzMap.le_seminorm ℂ 0 0 g u
  have hN : |u| ^ N * ‖g u‖ ≤ BN := by simpa [BN, Real.norm_eq_abs] using SchwartzMap.le_seminorm ℂ N 0 g u
  have hpow : (1 + |u|) ^ N ≤ 2 ^ N * (1 + |u| ^ N) := by
    by_cases hu : |u| ≤ 1
    · have h1 : (1 + |u|) ^ N ≤ 2 ^ N := pow_le_pow_left₀ (by positivity) (by linarith) N
      have h2 : (1 : ℝ) ≤ 1 + |u| ^ N := by linarith [pow_nonneg (abs_nonneg u) N]
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) N]
    · push Not at hu
      have h1 : (1 + |u|) ^ N ≤ (2 * |u|) ^ N := pow_le_pow_left₀ (by positivity) (by linarith) N
      rw [mul_pow] at h1
      have h2 : |u| ^ N ≤ 1 + |u| ^ N := by linarith
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) N]
  calc
    (1 + |u|) ^ N * ‖g u‖ ≤ (2 ^ N * (1 + |u| ^ N)) * ‖g u‖ :=
      mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
    _ = 2 ^ N * (‖g u‖ + |u| ^ N * ‖g u‖) := by ring
    _ ≤ 2 ^ N * (B0 + BN + 1) := by
      have h2pos : (0 : ℝ) ≤ 2 ^ N := by positivity
      nlinarith

lemma schwartz_deriv_rapid_decay (g : 𝓢(ℝ, ℂ)) (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : ℝ, (1 + |u|) ^ N * ‖deriv (fun x : ℝ => g x) u‖ ≤ C := by
  let B0 : ℝ := (SchwartzMap.seminorm ℂ 0 1) g
  let BN : ℝ := (SchwartzMap.seminorm ℂ N 1) g
  refine ⟨2 ^ N * (B0 + BN + 1), by positivity, fun u => ?_⟩
  have h0 : ‖deriv (fun x : ℝ => g x) u‖ ≤ B0 := by
    rw [norm_deriv_eq_norm_iteratedFDeriv_one]
    simpa [B0] using SchwartzMap.le_seminorm ℂ 0 1 g u
  have hN : |u| ^ N * ‖deriv (fun x : ℝ => g x) u‖ ≤ BN := by
    rw [norm_deriv_eq_norm_iteratedFDeriv_one]
    simpa [BN, Real.norm_eq_abs] using SchwartzMap.le_seminorm ℂ N 1 g u
  have hpow : (1 + |u|) ^ N ≤ 2 ^ N * (1 + |u| ^ N) := by
    by_cases hu : |u| ≤ 1
    · have h1 : (1 + |u|) ^ N ≤ 2 ^ N := pow_le_pow_left₀ (by positivity) (by linarith) N
      have h2 : (1 : ℝ) ≤ 1 + |u| ^ N := by linarith [pow_nonneg (abs_nonneg u) N]
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) N]
    · push Not at hu
      have h1 : (1 + |u|) ^ N ≤ (2 * |u|) ^ N := pow_le_pow_left₀ (by positivity) (by linarith) N
      rw [mul_pow] at h1
      have h2 : |u| ^ N ≤ 1 + |u| ^ N := by linarith
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) N]
  calc
    (1 + |u|) ^ N * ‖deriv (fun x : ℝ => g x) u‖
      ≤ (2 ^ N * (1 + |u| ^ N)) * ‖deriv (fun x : ℝ => g x) u‖ :=
        mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
    _ = 2 ^ N * (‖deriv (fun x : ℝ => g x) u‖ + |u| ^ N * ‖deriv (fun x : ℝ => g x) u‖) := by ring
    _ ≤ 2 ^ N * (B0 + BN + 1) := by
      have h2pos : (0 : ℝ) ≤ 2 ^ N := by positivity
      nlinarith

lemma integrableOn_Ioi_rpow_mul_schwartz_deriv (g : 𝓢(ℝ, ℂ)) {α : ℝ} (hα : -1 < α) :
    IntegrableOn (fun u : ℝ => u ^ α * ‖deriv (fun x : ℝ => g x) u‖) (Set.Ioi (0 : ℝ)) volume := by
  have hsplit : Set.Ioi (0 : ℝ) = Set.Ioc (0 : ℝ) 1 ∪ Set.Ioi (1 : ℝ) := by
    ext u; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
    constructor
    · intro hu; by_cases h1 : u ≤ 1; exact Or.inl ⟨hu, h1⟩; exact Or.inr (lt_of_not_ge h1)
    · rintro (⟨hu, _⟩ | hu); exact hu; linarith
  rw [hsplit]
  have hcont_d : Continuous (deriv (fun x : ℝ => g x)) :=
    ((g.smooth ⊤).of_le (by simp)).continuous_deriv le_rfl
  refine IntegrableOn.union ?_ ?_
  · obtain ⟨C0, _, hC0⟩ := schwartz_deriv_rapid_decay g 0
    have hIoc : IntegrableOn (fun u : ℝ => u ^ α * C0) (Set.Ioc (0 : ℝ) 1) volume :=
      (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) (r := α) hα).1.mul_const C0
    refine hIoc.mono' ((measurable_id.pow_const α).mul hcont_d.norm.measurable).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hu.1.le _) (norm_nonneg _))]
    have hd : ‖deriv (fun x : ℝ => g x) u‖ ≤ C0 := by simpa using hC0 u
    exact mul_le_mul_of_nonneg_left hd (Real.rpow_nonneg hu.1.le _)
  · set N : ℕ := ⌈max α 0⌉₊ + 2
    obtain ⟨CN, _, hCN⟩ := schwartz_deriv_rapid_decay g N
    have hint : IntegrableOn (fun u : ℝ => CN * u ^ (-(2 : ℝ))) (Set.Ioi (1 : ℝ)) volume :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num : -(2 : ℝ) < -1) zero_lt_one).const_mul CN
    refine hint.mono' ((measurable_id.pow_const α).mul hcont_d.norm.measurable).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 1 < u)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (by linarith) _) (norm_nonneg _))]
    have hN_ge : α + 2 ≤ (N : ℝ) := by
      have h1 : max α 0 ≤ (⌈max α 0⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : α ≤ max α 0 := le_max_left _ _
      have h3 : (N : ℝ) = (⌈max α 0⌉₊ : ℝ) + 2 := by dsimp [N]; push_cast; ring
      linarith
    have hu_pos : 0 < u := by linarith
    have hpow_le : u ^ (α + 2) ≤ (1 + |u|) ^ N := by
      have h1 : u ^ (α + 2) ≤ u ^ (N : ℝ) := Real.rpow_le_rpow_of_exponent_le hu.le hN_ge
      rw [Real.rpow_natCast] at h1
      have h2 : u ^ N ≤ (1 + |u|) ^ N := pow_le_pow_left₀ hu_pos.le (by rw [abs_of_pos hu_pos]; linarith) N
      exact h1.trans h2
    have hbd1 : u ^ (α + 2) * ‖deriv (fun x : ℝ => g x) u‖ ≤ CN :=
      (mul_le_mul_of_nonneg_right hpow_le (norm_nonneg _)).trans (hCN u)
    have hrw : u ^ α = u ^ (α + 2) * u ^ (-(2 : ℝ)) := by
      rw [← Real.rpow_add hu_pos]; congr 1; ring
    rw [hrw]
    calc
      u ^ (α + 2) * u ^ (-(2 : ℝ)) * ‖deriv (fun x : ℝ => g x) u‖
        = (u ^ (α + 2) * ‖deriv (fun x : ℝ => g x) u‖) * u ^ (-(2 : ℝ)) := by ring
      _ ≤ CN * u ^ (-(2 : ℝ)) := mul_le_mul_of_nonneg_right hbd1 (Real.rpow_nonneg hu_pos.le _)

lemma schwartz_eq_neg_integral_Ioi_deriv (g : 𝓢(ℝ, ℂ)) (x : ℝ) :
    g x = -∫ u in Set.Ioi x, deriv (fun t : ℝ => g t) u := by
  have hcont_d : Continuous (deriv (fun t : ℝ => g t)) :=
    ((g.smooth ⊤).of_le (by simp)).continuous_deriv le_rfl
  have hint_all : Integrable (deriv (fun t : ℝ => g t)) volume := by
    obtain ⟨C, _, hC⟩ := schwartz_deriv_rapid_decay g 2
    have hdom : Integrable (fun u : ℝ => C * (1 + |u|) ^ (-(2 : ℝ))) volume := by
      have h1 : Integrable (fun u : ℝ => (1 + u ^ 2)⁻¹) volume := integrable_inv_one_add_sq
      refine (h1.const_mul (2 * C)).mono'
        ((measurable_const.mul ((measurable_const.add continuous_abs.measurable).pow_const (-(2 : ℝ)))).aestronglyMeasurable) ?_
      filter_upwards with u
      rw [Real.norm_of_nonneg (by positivity)]
      have hsq : 1 + u ^ 2 ≤ (1 + |u|) ^ 2 := by nlinarith [abs_nonneg u, sq_abs u]
      have hpos : 0 < 1 + u ^ 2 := by positivity
      have hle : (1 + |u|) ^ (-(2 : ℝ)) ≤ (1 + u ^ 2)⁻¹ := by
        rw [Real.rpow_neg (by positivity), Real.rpow_two]
        exact inv_anti₀ hpos hsq
      have hC_nn : 0 ≤ C := by linarith [hC 0, norm_nonneg (deriv (fun t : ℝ => g t) 0)]
      have hinv_nn : 0 ≤ (1 + u ^ 2)⁻¹ := by positivity
      nlinarith
    refine hdom.mono' hcont_d.aestronglyMeasurable ?_
    filter_upwards with u
    have hpos : 0 < (1 + |u|) ^ 2 := by positivity
    have h1 := hC u
    rw [Real.rpow_neg (by positivity), Real.rpow_two, ← div_eq_mul_inv]
    exact (le_div_iff₀ hpos).mpr (by linarith)
  have hlim_int : Tendsto (fun M : ℝ => ∫ u in x..M, deriv (fun t : ℝ => g t) u)
      atTop (𝓝 (∫ u in Set.Ioi x, deriv (fun t : ℝ => g t) u)) :=
    MeasureTheory.intervalIntegral_tendsto_integral_Ioi x hint_all.integrableOn tendsto_id
  have hftc : ∀ M : ℝ, ∫ u in x..M, deriv (fun t : ℝ => g t) u = g M - g x := fun M =>
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => ((g.smooth ⊤).differentiable (by simp) t).hasDerivAt)
      (hcont_d.intervalIntegrable x M)
  have hg_zero : Tendsto (fun M : ℝ => g M) atTop (𝓝 0) := by
    obtain ⟨C, hC, hbd⟩ := schwartz_rapid_decay g 1
    rw [Metric.tendsto_atTop]
    intro ε hε
    refine ⟨C / ε + 1, fun M hM => ?_⟩
    rw [dist_zero_right]
    have hMpos : 0 < M := by have : 0 < C / ε := div_pos hC hε; linarith
    have h1 : (1 + |M|) * ‖g M‖ ≤ C := by simpa using hbd M
    rw [abs_of_pos hMpos] at h1
    have hden : C / ε < 1 + M := by linarith
    have hlt : C / (1 + M) < ε := (div_lt_iff₀ (by linarith)).mpr (by
      have := (div_lt_iff₀ hε).mp hden; linarith)
    have hle : ‖g M‖ ≤ C / (1 + M) := (le_div_iff₀ (by linarith)).mpr (by linarith)
    exact lt_of_le_of_lt hle hlt
  have hlim_sub : Tendsto (fun M : ℝ => ∫ u in x..M, deriv (fun t : ℝ => g t) u) atTop (𝓝 (0 - g x)) := by
    simp_rw [hftc]
    exact hg_zero.sub tendsto_const_nhds
  have heq := tendsto_nhds_unique hlim_int hlim_sub
  linear_combination heq

private lemma integrableOn_Ioi_comp_div_pos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {a K : ℝ} (hK : 0 < K) (hf : IntegrableOn f (Set.Ioi (a / K)) volume) :
    IntegrableOn (fun y : ℝ => f (y / K)) (Set.Ioi a) volume := by
  have h1 := (integrableOn_Ioi_comp_mul_left_iff (f := f) a (inv_pos.mpr hK)).mpr
    (by simpa [div_eq_mul_inv, mul_comm] using hf)
  refine h1.congr_fun (fun y _ => by simp [div_eq_mul_inv, mul_comm]) measurableSet_Ioi

private lemma integral_Ioi_comp_div_pos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {a K : ℝ} (hK : 0 < K) :
    (∫ y in Set.Ioi a, f (y / K)) = K • ∫ u in Set.Ioi (a / K), f u := by
  have h1 := integral_comp_mul_left_Ioi f a (inv_pos.mpr hK)
  have h2 : (fun y : ℝ => f (y / K)) = fun y : ℝ => f (K⁻¹ * y) := by
    ext y; rw [div_eq_mul_inv, mul_comm]
  rw [h2, h1, inv_inv]
  congr 2; rw [div_eq_mul_inv, mul_comm]

/-- Abel summation for a Schwartz weight `g(k/K)` against a polynomially bounded sequence `a : ℕ → ℂ`. -/
lemma abel_summation_schwartz (g : 𝓢(ℝ, ℂ)) {K A : ℝ} (hK : 0 < K) (hA : 0 ≤ A)
    (a : ℕ → ℂ) (ha_bd : ∀ k : ℕ, ‖a k‖ ≤ A * (1 + (k : ℝ))) :
    (∑' k : ℕ, if k = 0 then (0 : ℂ) else g ((k : ℝ) / K) * a k) =
      -(1 / (K : ℂ)) * ∫ Y in Set.Ioi (0 : ℝ),
        deriv (fun x : ℝ => g x) (Y / K) * (∑ k ∈ Finset.Icc 1 ⌊Y⌋₊, a k) := by
  have hcont_d : Continuous (deriv (fun x : ℝ => g x)) :=
    ((g.smooth ⊤).of_le (by simp)).continuous_deriv le_rfl
  let F : ℕ → ℝ → ℂ := fun k Y =>
    if k = 0 then 0 else Set.indicator (Set.Ioi (k : ℝ)) (fun y => deriv (fun x : ℝ => g x) (y / K) * a k) Y
  have hterm_eq : ∀ k : ℕ,
      (if k = 0 then (0 : ℂ) else g ((k : ℝ) / K) * a k) =
      -(1 / (K : ℂ)) * ∫ Y in Set.Ioi (0 : ℝ), F k Y := by
    intro k
    by_cases hk0 : k = 0
    · simp [hk0, F]
    · simp only [hk0, ↓reduceIte, F]
      have hsub : Set.Ioi (k : ℝ) ⊆ Set.Ioi (0 : ℝ) :=
        Set.Ioi_subset_Ioi (Nat.cast_nonneg k)
      have hint_ind : ∫ Y in Set.Ioi (0 : ℝ),
            Set.indicator (Set.Ioi (k : ℝ)) (fun y => deriv (fun x : ℝ => g x) (y / K) * a k) Y =
          ∫ Y in Set.Ioi (k : ℝ), deriv (fun x : ℝ => g x) (Y / K) * a k := by
        rw [MeasureTheory.setIntegral_indicator measurableSet_Ioi, Set.inter_eq_right.mpr hsub]
      rw [hint_ind, integral_mul_const]
      have hscale : ∫ Y in Set.Ioi (k : ℝ), deriv (fun x : ℝ => g x) (Y / K) =
          (K : ℂ) * ∫ u in Set.Ioi ((k : ℝ) / K), deriv (fun x : ℝ => g x) u := by
        have h1 := integral_Ioi_comp_div_pos (f := fun u => deriv (fun x : ℝ => g x) u) (a := (k : ℝ)) hK
        simpa [Complex.real_smul] using h1
      rw [hscale, schwartz_eq_neg_integral_Ioi_deriv g ((k : ℝ) / K)]
      have hK_ne : (K : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hK.ne'
      field_simp [hK_ne]
  have hsum_int_norm : Summable (fun k : ℕ => ∫ Y in Set.Ioi (0 : ℝ), ‖F k Y‖) := by
    obtain ⟨C, hC, hCbd⟩ := schwartz_deriv_rapid_decay g 4
    have hstep : ∀ k : ℕ, ∫ Y in Set.Ioi (0 : ℝ), ‖F k Y‖ ≤
        if k = 0 then 0 else C * K ^ 4 * A * (1 + (k : ℝ)) * ((k : ℝ) ^ (-(3 : ℝ)) / 3) := by
      intro k
      by_cases hk0 : k = 0
      · simp [hk0, F]
      · simp only [hk0, ↓reduceIte, F]
        have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk0)
        have hsub : Set.Ioi (k : ℝ) ⊆ Set.Ioi (0 : ℝ) := Set.Ioi_subset_Ioi hk_pos.le
        have hrw_norm : ∀ Y : ℝ,
            ‖Set.indicator (Set.Ioi (k : ℝ)) (fun y => deriv (fun x : ℝ => g x) (y / K) * a k) Y‖ =
            Set.indicator (Set.Ioi (k : ℝ)) (fun y => ‖deriv (fun x : ℝ => g x) (y / K)‖ * ‖a k‖) Y := by
          intro Y; by_cases hY : Y ∈ Set.Ioi (k : ℝ) <;> simp [hY, norm_mul]
        simp_rw [hrw_norm]
        rw [MeasureTheory.setIntegral_indicator measurableSet_Ioi, Set.inter_eq_right.mpr hsub]
        have hdom_int : IntegrableOn (fun y : ℝ => C * K ^ 4 * (A * (1 + (k : ℝ))) * y ^ (-(4 : ℝ)))
            (Set.Ioi (k : ℝ)) volume :=
          (integrableOn_Ioi_rpow_of_lt (by norm_num : -(4 : ℝ) < -1) hk_pos).const_mul _
        have hmeas_F : AEStronglyMeasurable
            (fun y : ℝ => ‖deriv (fun x : ℝ => g x) (y / K)‖ * ‖a k‖)
            (volume.restrict (Set.Ioi (k : ℝ))) :=
          ((hcont_d.comp (continuous_id.div_const K)).norm.mul continuous_const).aestronglyMeasurable
        have hpt : ∀ y ∈ Set.Ioi (k : ℝ),
            ‖deriv (fun x : ℝ => g x) (y / K)‖ * ‖a k‖ ≤
              C * K ^ 4 * (A * (1 + (k : ℝ))) * y ^ (-(4 : ℝ)) := by
          intro y (hy : (k : ℝ) < y)
          have hy_pos : 0 < y := lt_trans hk_pos hy
          have hd1 := hCbd (y / K)
          have hpow4 : (y / K) ^ 4 ≤ (1 + |y / K|) ^ 4 :=
            pow_le_pow_left₀ (by positivity) (by rw [abs_of_pos (div_pos hy_pos hK)]; linarith) 4
          have hd2 : (y / K) ^ 4 * ‖deriv (fun x : ℝ => g x) (y / K)‖ ≤ C :=
            (mul_le_mul_of_nonneg_right hpow4 (norm_nonneg _)).trans hd1
          have hd3 : ‖deriv (fun x : ℝ => g x) (y / K)‖ ≤ C * K ^ 4 * y ^ (-(4 : ℝ)) := by
            have hy4 : 0 < y ^ 4 := by positivity
            have hK4 : 0 < K ^ 4 := by positivity
            have h4 : ‖deriv (fun x : ℝ => g x) (y / K)‖ ≤ C * K ^ 4 / y ^ 4 := by
              rw [le_div_iff₀ hy4]
              have hmul := mul_le_mul_of_nonneg_right hd2 hK4.le
              have hsimp : (y / K) ^ 4 * ‖deriv (fun x : ℝ => g x) (y / K)‖ * K ^ 4 =
                  ‖deriv (fun x : ℝ => g x) (y / K)‖ * y ^ 4 := by
                field_simp [hK.ne']
              linarith
            have hy4_eq : C * K ^ 4 / y ^ 4 = C * K ^ 4 * y ^ (-(4 : ℝ)) := by
              rw [div_eq_mul_inv, ← Real.rpow_natCast y 4, ← Real.rpow_neg hy_pos.le]; norm_num
            exact h4.trans_eq hy4_eq
          calc
            ‖deriv (fun x : ℝ => g x) (y / K)‖ * ‖a k‖
              ≤ (C * K ^ 4 * y ^ (-(4 : ℝ))) * (A * (1 + (k : ℝ))) :=
                mul_le_mul hd3 (ha_bd k) (norm_nonneg _) (by positivity)
            _ = C * K ^ 4 * (A * (1 + (k : ℝ))) * y ^ (-(4 : ℝ)) := by ring
        have hint_lhs : IntegrableOn (fun y : ℝ => ‖deriv (fun x : ℝ => g x) (y / K)‖ * ‖a k‖)
            (Set.Ioi (k : ℝ)) volume :=
          hdom_int.mono' hmeas_F (by
            filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
            rw [Real.norm_of_nonneg (by positivity)]
            exact hpt y hy)
        refine (MeasureTheory.setIntegral_mono_on hint_lhs hdom_int measurableSet_Ioi hpt).trans (le_of_eq ?_)
        rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num : -(4 : ℝ) < -1) hk_pos]
        have h1 : -(4 : ℝ) + 1 = -(3 : ℝ) := by norm_num
        rw [h1]
        ring
    have hdom_sum : Summable (fun k : ℕ =>
        if k = 0 then (0 : ℝ) else C * K ^ 4 * A * (1 + (k : ℝ)) * ((k : ℝ) ^ (-(3 : ℝ)) / 3)) := by
      refine Summable.of_nonneg_of_le (fun k => by split_ifs <;> positivity) (fun k => ?_)
        ((summable_nat_rpow_neg (σ := 2) (by norm_num)).mul_left (2 * C * K ^ 4 * A / 3))
      by_cases hk0 : k = 0
      · simp [hk0]
      · simp only [hk0, ↓reduceIte]
        have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk0
        have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
        have h1k : (1 + (k : ℝ)) * (k : ℝ) ^ (-(3 : ℝ)) ≤ 2 * (k : ℝ) ^ (-(2 : ℝ)) := by
          have hrw : (k : ℝ) * (k : ℝ) ^ (-(3 : ℝ)) = (k : ℝ) ^ (-(2 : ℝ)) := by
            calc
              (k : ℝ) * (k : ℝ) ^ (-(3 : ℝ)) = (k : ℝ) ^ (1 : ℝ) * (k : ℝ) ^ (-(3 : ℝ)) := by rw [Real.rpow_one]
              _ = (k : ℝ) ^ (1 + -(3 : ℝ)) := (Real.rpow_add hk_pos _ _).symm
              _ = (k : ℝ) ^ (-(2 : ℝ)) := by norm_num
          have hle : (k : ℝ) ^ (-(3 : ℝ)) ≤ (k : ℝ) ^ (-(2 : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le hk1 (by norm_num)
          nlinarith
        have hc_nn : 0 ≤ C * K ^ 4 * A / 3 := by positivity
        calc
          C * K ^ 4 * A * (1 + (k : ℝ)) * ((k : ℝ) ^ (-(3 : ℝ)) / 3)
            = (C * K ^ 4 * A / 3) * ((1 + (k : ℝ)) * (k : ℝ) ^ (-(3 : ℝ))) := by ring
          _ ≤ (C * K ^ 4 * A / 3) * (2 * (k : ℝ) ^ (-(2 : ℝ))) :=
              mul_le_mul_of_nonneg_left h1k hc_nn
          _ = (2 * C * K ^ 4 * A / 3) * (k : ℝ) ^ (-(2 : ℝ)) := by ring
    refine Summable.of_nonneg_of_le (fun k => integral_nonneg fun _ => norm_nonneg _) hstep hdom_sum
  have hF_int : ∀ k : ℕ, IntegrableOn (F k) (Set.Ioi (0 : ℝ)) volume := by
    intro k
    by_cases hk0 : k = 0
    · simp [hk0, F]
    · have h1 := hsum_int_norm.hasSum
      have hmeas : AEStronglyMeasurable (F k) (volume.restrict (Set.Ioi (0 : ℝ))) := by
        dsimp [F]
        simp only [hk0, ↓reduceIte]
        exact ((hcont_d.comp (continuous_id.div_const K)).mul continuous_const).aestronglyMeasurable.indicator measurableSet_Ioi
      have hfin : ∫⁻ Y in Set.Ioi (0 : ℝ), ‖F k Y‖ₑ < ⊤ := by
        obtain ⟨C, _, hCbd⟩ := schwartz_deriv_rapid_decay g 2
        have hint : IntegrableOn (fun Y : ℝ => C * (K ^ 2) * (1 + Y ^ 2)⁻¹ * ‖a k‖) (Set.Ioi (0 : ℝ)) volume :=
          ((integrable_inv_one_add_sq.const_mul (C * K ^ 2)).mul_const ‖a k‖).integrableOn
        have hdom_F : IntegrableOn (F k) (Set.Ioi (0 : ℝ)) volume := by
          have hint_d : IntegrableOn (fun Y : ℝ => deriv (fun x : ℝ => g x) (Y / K) * a k)
              (Set.Ioi (0 : ℝ)) volume := by
            have h0 := integrableOn_Ioi_rpow_mul_schwartz_deriv g (α := 0) (by norm_num)
            have h0' : IntegrableOn (fun u : ℝ => ‖deriv (fun x : ℝ => g x) u‖) (Set.Ioi (0 : ℝ)) volume := by
              refine h0.congr_fun (fun u hu => by simp [Real.rpow_zero]) measurableSet_Ioi
            have hsc : IntegrableOn (fun Y : ℝ => ‖deriv (fun x : ℝ => g x) (Y / K)‖) (Set.Ioi (0 : ℝ)) volume := by
              exact integrableOn_Ioi_comp_div_pos (f := fun u => ‖deriv (fun x : ℝ => g x) u‖)
                (a := (0 : ℝ)) hK (by simpa [zero_div] using h0')
            exact (hsc.mul_const ‖a k‖).mono'
              ((hcont_d.comp (continuous_id.div_const K)).mul continuous_const).aestronglyMeasurable
              (Filter.Eventually.of_forall fun Y => by simp [norm_mul])
          dsimp [F]; simp only [hk0, ↓reduceIte]
          exact hint_d.indicator measurableSet_Ioi
        exact hdom_F.2
      exact ⟨hmeas, hfin⟩
  have hswap := MeasureTheory.integral_tsum (μ := volume.restrict (Set.Ioi (0 : ℝ)))
    (fun k => (hF_int k).1) (by
      have hne : ∑' k : ℕ, ∫⁻ Y in Set.Ioi (0 : ℝ), ‖F k Y‖ₑ =
          ENNReal.ofReal (∑' k : ℕ, ∫ Y in Set.Ioi (0 : ℝ), ‖F k Y‖) := by
        rw [ENNReal.ofReal_tsum_of_nonneg (fun k => integral_nonneg fun _ => norm_nonneg _) hsum_int_norm]
        refine tsum_congr fun k => ?_
        rw [← MeasureTheory.ofReal_integral_norm_eq_lintegral_enorm (hF_int k)]
      rw [hne]
      exact ENNReal.ofReal_lt_top.ne)
  simp_rw [hterm_eq]
  rw [tsum_mul_left, ← hswap]
  congr 1
  refine MeasureTheory.setIntegral_congr_ae measurableSet_Ioi ?_
  have hae_not_nat : ∀ᵐ Y : ℝ ∂volume, ∀ k : ℕ, Y ≠ (k : ℝ) := by
    rw [ae_all_iff]
    intro k
    rw [ae_iff]
    simp
  filter_upwards [hae_not_nat] with Y hY_nat hY_pos
  have hfin_supp : ∀ k : ℕ, k ∉ Finset.Icc 1 ⌊Y⌋₊ → F k Y = 0 := by
    intro k hk
    by_cases hk0 : k = 0
    · simp [hk0, F]
    · simp only [hk0, ↓reduceIte, F]
      have hkgt : ¬ (k : ℝ) < Y := by
        intro hlt
        apply hk
        rw [Finset.mem_Icc]
        exact ⟨Nat.pos_of_ne_zero hk0, Nat.le_floor hlt.le⟩
      exact Set.indicator_of_notMem hkgt _
  rw [tsum_eq_sum hfin_supp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  have hkle : k ≤ ⌊Y⌋₊ := (Finset.mem_Icc.mp hk).2
  have hk0 : k ≠ 0 := by omega
  have hkle_r : (k : ℝ) ≤ Y := (Nat.le_floor_iff (le_of_lt hY_pos)).mp hkle
  have hklt_r : (k : ℝ) < Y := lt_of_le_of_ne hkle_r (Ne.symm (hY_nat k))
  simp [F, hk0, Set.indicator_of_mem (Set.mem_Ioi.mpr hklt_r)]

/-- Integration by parts on `(0, ∞)` for a Schwartz function `g` against `u ^ s` (`Re s > 0`). -/
lemma integral_Ioi_rpow_mul_deriv_schwartz (g : 𝓢(ℝ, ℂ)) {s : ℂ} (hs : 0 < s.re) :
    ∫ u in Set.Ioi (0 : ℝ), (u : ℂ) ^ s * deriv (fun x : ℝ => g x) u =
      -s * ∫ u in Set.Ioi (0 : ℝ), (u : ℂ) ^ (s - 1) * g u := by
  have hcont_d : Continuous (deriv (fun x : ℝ => g x)) :=
    ((g.smooth ⊤).of_le (by simp)).continuous_deriv le_rfl
  have hint_lhs : IntegrableOn (fun u : ℝ => (u : ℂ) ^ s * deriv (fun x : ℝ => g x) u)
      (Set.Ioi (0 : ℝ)) volume := by
    have hdom := integrableOn_Ioi_rpow_mul_schwartz_deriv g (α := s.re) (by linarith)
    refine hdom.mono' ?_ ?_
    · exact ((Complex.continuous_ofReal.measurable.pow_const s).mul hcont_d.measurable).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hu]
  have hint_rhs : IntegrableOn (fun u : ℝ => (u : ℂ) ^ (s - 1) * g u) (Set.Ioi (0 : ℝ)) volume := by
    have hsplit : Set.Ioi (0 : ℝ) = Set.Ioc (0 : ℝ) 1 ∪ Set.Ioi (1 : ℝ) := by
      ext u; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
      constructor
      · intro hu; by_cases h1 : u ≤ 1; exact Or.inl ⟨hu, h1⟩; exact Or.inr (lt_of_not_ge h1)
      · rintro (⟨hu, _⟩ | hu); exact hu; linarith
    rw [hsplit]
    refine IntegrableOn.union ?_ ?_
    · obtain ⟨C0, _, hC0⟩ := schwartz_rapid_decay g 0
      have hIoc : IntegrableOn (fun u : ℝ => u ^ (s.re - 1) * C0) (Set.Ioc (0 : ℝ) 1) volume :=
        (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) (r := s.re - 1) (by linarith)).1.mul_const C0
      refine hIoc.mono' ((Complex.continuous_ofReal.measurable.pow_const (s - 1)).mul g.continuous.measurable).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hu.1]
      have hre : (s - 1).re = s.re - 1 := by simp
      rw [hre]
      exact mul_le_mul_of_nonneg_left (by simpa using hC0 u) (Real.rpow_nonneg hu.1.le _)
    · set N : ℕ := ⌈max (s.re - 1) 0⌉₊ + 2
      obtain ⟨CN, _, hCN⟩ := schwartz_rapid_decay g N
      have hint : IntegrableOn (fun u : ℝ => CN * u ^ (-(2 : ℝ))) (Set.Ioi (1 : ℝ)) volume :=
        (integrableOn_Ioi_rpow_of_lt (by norm_num : -(2 : ℝ) < -1) zero_lt_one).const_mul CN
      refine hint.mono' ((Complex.continuous_ofReal.measurable.pow_const (s - 1)).mul g.continuous.measurable).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 1 < u)
      have hu_pos : 0 < u := by linarith
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hu_pos]
      have hre : (s - 1).re = s.re - 1 := by simp
      rw [hre]
      have hN_ge : (s.re - 1) + 2 ≤ (N : ℝ) := by
        have h1 : max (s.re - 1) 0 ≤ (⌈max (s.re - 1) 0⌉₊ : ℝ) := Nat.le_ceil _
        have h2 : s.re - 1 ≤ max (s.re - 1) 0 := le_max_left _ _
        have h3 : (N : ℝ) = (⌈max (s.re - 1) 0⌉₊ : ℝ) + 2 := by dsimp [N]; push_cast; ring
        linarith
      have hpow_le : u ^ ((s.re - 1) + 2) ≤ (1 + |u|) ^ N := by
        have h1 : u ^ ((s.re - 1) + 2) ≤ u ^ (N : ℝ) := Real.rpow_le_rpow_of_exponent_le hu.le hN_ge
        rw [Real.rpow_natCast] at h1
        exact h1.trans (pow_le_pow_left₀ hu_pos.le (by rw [abs_of_pos hu_pos]; linarith) N)
      have hbd1 : u ^ ((s.re - 1) + 2) * ‖g u‖ ≤ CN :=
        (mul_le_mul_of_nonneg_right hpow_le (norm_nonneg _)).trans (hCN u)
      have hrw : u ^ (s.re - 1) = u ^ ((s.re - 1) + 2) * u ^ (-(2 : ℝ)) := by
        rw [← Real.rpow_add hu_pos]; congr 1; ring
      rw [hrw]
      calc
        u ^ ((s.re - 1) + 2) * u ^ (-(2 : ℝ)) * ‖g u‖
          = (u ^ ((s.re - 1) + 2) * ‖g u‖) * u ^ (-(2 : ℝ)) := by ring
        _ ≤ CN * u ^ (-(2 : ℝ)) := mul_le_mul_of_nonneg_right hbd1 (Real.rpow_nonneg hu_pos.le _)
  have hsum_int : IntegrableOn (fun u : ℝ => s * ((u : ℂ) ^ (s - 1) * g u) + (u : ℂ) ^ s * deriv (fun x : ℝ => g x) u)
      (Set.Ioi (0 : ℝ)) volume :=
    (hint_rhs.const_mul s).add hint_lhs
  have hftc_ab : ∀ a b : ℝ, 0 < a → a ≤ b →
      ∫ u in a..b, (s * ((u : ℂ) ^ (s - 1) * g u) + (u : ℂ) ^ s * deriv (fun x : ℝ => g x) u) =
        (b : ℂ) ^ s * g b - (a : ℂ) ^ s * g a := by
    intro a b ha hab
    have hd : ∀ u ∈ Set.uIcc a b,
        HasDerivAt (fun x : ℝ => (x : ℂ) ^ s * g x)
          (s * ((u : ℂ) ^ (s - 1) * g u) + (u : ℂ) ^ s * deriv (fun x : ℝ => g x) u) u := by
      intro u hu
      rw [Set.uIcc_of_le hab] at hu
      have hu_pos : 0 < u := lt_of_lt_of_le ha hu.1
      have hslit : (u : ℂ) ∈ Complex.slitPlane := Or.inl (by simp [hu_pos])
      have hpow : HasDerivAt (fun x : ℝ => (x : ℂ) ^ s) (s * (u : ℂ) ^ (s - 1)) u := by
        simpa using ((hasDerivAt_id (u : ℂ)).cpow_const hslit (c := s)).comp_ofReal
      have hg_d : HasDerivAt (fun x : ℝ => g x) (deriv (fun x : ℝ => g x) u) u :=
        ((g.smooth ⊤).differentiable (by simp) u).hasDerivAt
      convert hpow.mul hg_d using 1; ring
    have hcont : ContinuousOn
        (fun u : ℝ => s * ((u : ℂ) ^ (s - 1) * g u) + (u : ℂ) ^ s * deriv (fun x : ℝ => g x) u)
        (Set.uIcc a b) := by
      rw [Set.uIcc_of_le hab]
      have hcp1 : ContinuousOn (fun u : ℝ => (u : ℂ) ^ (s - 1)) (Set.Icc a b) := fun u hu =>
        (ContinuousAt.cpow Complex.continuous_ofReal.continuousAt continuousAt_const
          (Or.inl (by simp [lt_of_lt_of_le ha hu.1]))).continuousWithinAt
      have hcp2 : ContinuousOn (fun u : ℝ => (u : ℂ) ^ s) (Set.Icc a b) := fun u hu =>
        (ContinuousAt.cpow Complex.continuous_ofReal.continuousAt continuousAt_const
          (Or.inl (by simp [lt_of_lt_of_le ha hu.1]))).continuousWithinAt
      exact (continuousOn_const.mul (hcp1.mul g.continuous.continuousOn)).add
        (hcp2.mul hcont_d.continuousOn)
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable
  have hIoi_a : ∀ a : ℝ, 0 < a →
      ∫ u in Set.Ioi a, (s * ((u : ℂ) ^ (s - 1) * g u) + (u : ℂ) ^ s * deriv (fun x : ℝ => g x) u) =
        -((a : ℂ) ^ s * g a) := by
    intro a ha
    have hint_a := hsum_int.mono_set (Set.Ioi_subset_Ioi ha.le)
    have hlim1 := MeasureTheory.intervalIntegral_tendsto_integral_Ioi a hint_a tendsto_id
    have htop : Tendsto (fun b : ℝ => (b : ℂ) ^ s * g b) atTop (𝓝 0) := by
      set N : ℕ := ⌈max s.re 0⌉₊ + 1
      obtain ⟨CN, hCN, hbd⟩ := schwartz_rapid_decay g N
      rw [Metric.tendsto_atTop]
      intro ε hε
      refine ⟨max 1 (CN / ε + 1), fun b hb => ?_⟩
      have hb1 : 1 ≤ b := le_trans (le_max_left _ _) hb
      have hb_pos : 0 < b := by linarith
      rw [dist_zero_right, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hb_pos]
      have hN_ge : s.re + 1 ≤ (N : ℝ) := by
        have h1 : max s.re 0 ≤ (⌈max s.re 0⌉₊ : ℝ) := Nat.le_ceil _
        have h2 : s.re ≤ max s.re 0 := le_max_left _ _
        have h3 : (N : ℝ) = (⌈max s.re 0⌉₊ : ℝ) + 1 := by dsimp [N]; push_cast; ring
        linarith
      have hpow : b ^ (s.re + 1) ≤ (1 + |b|) ^ N := by
        have h1 : b ^ (s.re + 1) ≤ b ^ (N : ℝ) := Real.rpow_le_rpow_of_exponent_le hb1 hN_ge
        rw [Real.rpow_natCast] at h1
        exact h1.trans (pow_le_pow_left₀ hb_pos.le (by rw [abs_of_pos hb_pos]; linarith) N)
      have h1 : b ^ (s.re + 1) * ‖g b‖ ≤ CN :=
        (mul_le_mul_of_nonneg_right hpow (norm_nonneg _)).trans (hbd b)
      rw [Real.rpow_add hb_pos, Real.rpow_one] at h1
      have h2 : b ^ s.re * ‖g b‖ ≤ CN / b := (le_div_iff₀ hb_pos).mpr (by linarith)
      have hb_gt : CN / ε < b := lt_of_lt_of_le (by linarith) (le_trans (le_max_right _ _) hb)
      have hlt : CN / b < ε := (div_lt_iff₀ hb_pos).mpr (by have := (div_lt_iff₀ hε).mp hb_gt; linarith)
      exact lt_of_le_of_lt h2 hlt
    have hlim2 : Tendsto (fun b : ℝ => ∫ u in a..b,
          (s * ((u : ℂ) ^ (s - 1) * g u) + (u : ℂ) ^ s * deriv (fun x : ℝ => g x) u))
        atTop (𝓝 (0 - (a : ℂ) ^ s * g a)) := by
      refine (htop.sub tendsto_const_nhds).congr' ?_
      filter_upwards [Filter.eventually_ge_atTop a] with b hb
      exact (hftc_ab a b ha hb).symm
    simpa using tendsto_nhds_unique hlim1 hlim2
  have hlim_zero1 : Tendsto (fun a : ℝ => ∫ u in Set.Ioi a,
        (s * ((u : ℂ) ^ (s - 1) * g u) + (u : ℂ) ^ s * deriv (fun x : ℝ => g x) u))
      (𝓝[>] (0 : ℝ))
      (𝓝 (∫ u in Set.Ioi (0 : ℝ),
        (s * ((u : ℂ) ^ (s - 1) * g u) + (u : ℂ) ^ s * deriv (fun x : ℝ => g x) u))) := by
    have hind : ∀ a : ℝ, 0 < a →
        ∫ u in Set.Ioi a, (s * ((u : ℂ) ^ (s - 1) * g u) + (u : ℂ) ^ s * deriv (fun x : ℝ => g x) u) =
        ∫ u in Set.Ioi (0 : ℝ), Set.indicator (Set.Ioi a)
          (fun u => s * ((u : ℂ) ^ (s - 1) * g u) + (u : ℂ) ^ s * deriv (fun x : ℝ => g x) u) u := by
      intro a ha
      rw [MeasureTheory.setIntegral_indicator measurableSet_Ioi,
        Set.inter_eq_right.mpr (Set.Ioi_subset_Ioi ha.le)]
    refine (tendsto_integral_filter_of_dominated_convergence
      (F := fun (a : ℝ) (u : ℝ) => Set.indicator (Set.Ioi a)
        (fun u : ℝ => s * ((u : ℂ) ^ (s - 1) * g u) + (u : ℂ) ^ s * deriv (fun x : ℝ => g x) u) u)
      (f := fun u : ℝ => s * ((u : ℂ) ^ (s - 1) * g u) + (u : ℂ) ^ s * deriv (fun x : ℝ => g x) u)
      (fun u : ℝ => ‖s * ((u : ℂ) ^ (s - 1) * g u) + (u : ℂ) ^ s * deriv (fun x : ℝ => g x) u‖)
      (Filter.Eventually.of_forall fun a : ℝ => hsum_int.1.indicator measurableSet_Ioi)
      (Filter.Eventually.of_forall fun a : ℝ => Filter.Eventually.of_forall fun u : ℝ => by
        by_cases hu : u ∈ Set.Ioi a <;> simp [hu])
      hsum_int.norm
      ?_).congr' (by filter_upwards [self_mem_nhdsWithin] with a ha; exact (hind a ha).symm)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hu] with a ha
    exact (Set.indicator_of_mem (Set.mem_Ioi.mpr ha.2)
      (fun u : ℝ => s * ((u : ℂ) ^ (s - 1) * g u) + (u : ℂ) ^ s * deriv (fun x : ℝ => g x) u)).symm
  have hlim_zero2 : Tendsto (fun a : ℝ => ∫ u in Set.Ioi a,
        (s * ((u : ℂ) ^ (s - 1) * g u) + (u : ℂ) ^ s * deriv (fun x : ℝ => g x) u))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h0 : Tendsto (fun a : ℝ => -((a : ℂ) ^ s * g a)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      obtain ⟨C0, hC0, hbd⟩ := schwartz_rapid_decay g 0
      rw [Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      refine ⟨(ε / C0) ^ (1 / s.re), by positivity, fun a (ha : 0 < a) hdist => ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_pos ha] at hdist
      rw [dist_zero_right, norm_neg, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ha]
      have hpow : a ^ s.re < ε / C0 := by
        have hlt := Real.rpow_lt_rpow ha.le hdist hs
        rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hs.ne', Real.rpow_one] at hlt
      have hg_bd : ‖g a‖ ≤ C0 := by simpa using hbd a
      have h1 : a ^ s.re * ‖g a‖ ≤ a ^ s.re * C0 := mul_le_mul_of_nonneg_left hg_bd (Real.rpow_nonneg ha.le _)
      have h2 : a ^ s.re * C0 < ε := (lt_div_iff₀ hC0).mp hpow
      exact lt_of_le_of_lt h1 h2
    exact h0.congr' (by filter_upwards [self_mem_nhdsWithin] with a ha; exact (hIoi_a a ha).symm)
  have hzero : ∫ u in Set.Ioi (0 : ℝ),
      (s * ((u : ℂ) ^ (s - 1) * g u) + (u : ℂ) ^ s * deriv (fun x : ℝ => g x) u) = 0 :=
    tendsto_nhds_unique hlim_zero1 hlim_zero2
  rw [MeasureTheory.integral_add (hint_rhs.const_mul s) hint_lhs, integral_const_mul] at hzero
  linear_combination hzero

/-! ### Main Theorem of this file: Weighted derivative average (`leqc:weighted-derivative`) -/

private lemma weighted_derivative_model_eval {B : ℂ → ℂ} {J : ℕ} {δ η K : ℝ}
    (w : AngularWindowData J δ) (hKpos : 0 < K) (hη : 0 < η) (hη_le : η ≤ 1 / 16)
    {r : ℂ} (hr_re : r.re = η) :
    -(1 / (K : ℂ)) * ∫ Y in Set.Ioi (0 : ℝ),
        deriv (fun x : ℝ => w.g x) (Y / K) *
          ((Y : ℂ) * BFun B r +
            ((Real.pi / 2 : ℝ) : ℂ) ^ (2 * r) * (Y : ℂ) ^ (1 - 2 * r) / (1 - 2 * r) * CFun B r) =
      (K : ℂ) * ((Real.pi / (2 * K) : ℝ) : ℂ) ^ (2 * r) * CFun B r *
        mellin (fun u : ℝ => w.g u) (1 - 2 * r) := by
  have hcont_d : Continuous (deriv (fun x : ℝ => w.g x)) :=
    ((w.g.smooth ⊤).of_le (by simp)).continuous_deriv le_rfl
  have hK_ne : (K : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hKpos.ne'
  have h12r_ne : 1 - 2 * r ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp [hr_re] at this; linarith
  have hM1_int : IntegrableOn (fun Y : ℝ => deriv (fun x : ℝ => w.g x) (Y / K) * ((Y : ℂ) * BFun B r))
      (Set.Ioi (0 : ℝ)) volume := by
    have h1 := integrableOn_Ioi_rpow_mul_schwartz_deriv w.g (α := 1) (by norm_num)
    have h1' : IntegrableOn (fun u : ℝ => u * ‖deriv (fun x : ℝ => w.g x) u‖) (Set.Ioi (0 : ℝ)) volume :=
      h1.congr_fun (fun u _ => by simp [Real.rpow_one]) measurableSet_Ioi
    have hsc : IntegrableOn (fun Y : ℝ => (Y / K) * ‖deriv (fun x : ℝ => w.g x) (Y / K)‖) (Set.Ioi (0 : ℝ)) volume :=
      integrableOn_Ioi_comp_div_pos (f := fun u => u * ‖deriv (fun x : ℝ => w.g x) u‖)
        (a := (0 : ℝ)) hKpos (by simpa [zero_div] using h1')
    refine ((hsc.mul_const (K * ‖BFun B r‖))).mono'
      (((hcont_d.comp (continuous_id.div_const K)).mul (Complex.continuous_ofReal.mul continuous_const))).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with Y (hY : 0 < Y)
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hY.le]
    have : (Y / K) * ‖deriv (fun x : ℝ => w.g x) (Y / K)‖ * (K * ‖BFun B r‖) =
        ‖deriv (fun x : ℝ => w.g x) (Y / K)‖ * (Y * ‖BFun B r‖) := by field_simp [hKpos.ne']
    linarith
  have hM2_int : IntegrableOn (fun Y : ℝ => deriv (fun x : ℝ => w.g x) (Y / K) *
        (((Real.pi / 2 : ℝ) : ℂ) ^ (2 * r) * (Y : ℂ) ^ (1 - 2 * r) / (1 - 2 * r) * CFun B r))
      (Set.Ioi (0 : ℝ)) volume := by
    have h1 := integrableOn_Ioi_rpow_mul_schwartz_deriv w.g (α := 1 - 2 * η) (by linarith)
    have hsc : IntegrableOn (fun Y : ℝ => (Y / K) ^ (1 - 2 * η) * ‖deriv (fun x : ℝ => w.g x) (Y / K)‖)
        (Set.Ioi (0 : ℝ)) volume :=
      integrableOn_Ioi_comp_div_pos (f := fun u => u ^ (1 - 2 * η) * ‖deriv (fun x : ℝ => w.g x) u‖)
        (a := (0 : ℝ)) hKpos (by simpa [zero_div] using h1)
    let c2 : ℝ := K ^ (1 - 2 * η) * ‖((Real.pi / 2 : ℝ) : ℂ) ^ (2 * r) / (1 - 2 * r) * CFun B r‖
    refine (hsc.mul_const c2).mono' ?_ ?_
    · exact ((hcont_d.comp (continuous_id.div_const K)).measurable.mul
        ((((measurable_const.mul (Complex.continuous_ofReal.measurable.pow_const (1 - 2 * r))).div_const _).mul measurable_const))).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with Y (hY : 0 < Y)
      have hre : (1 - 2 * r).re = 1 - 2 * η := by simp [Complex.sub_re, Complex.mul_re, hr_re]
      have hrw : ((Real.pi / 2 : ℝ) : ℂ) ^ (2 * r) * (Y : ℂ) ^ (1 - 2 * r) / (1 - 2 * r) * CFun B r =
          (Y : ℂ) ^ (1 - 2 * r) * (((Real.pi / 2 : ℝ) : ℂ) ^ (2 * r) / (1 - 2 * r) * CFun B r) := by ring
      rw [hrw, norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hY, hre]
      have hpow : (Y / K) ^ (1 - 2 * η) * K ^ (1 - 2 * η) = Y ^ (1 - 2 * η) := by
        rw [← Real.mul_rpow (div_nonneg hY.le hKpos.le) hKpos.le, div_mul_cancel₀ _ hKpos.ne']
      dsimp only [c2]
      have : (Y / K) ^ (1 - 2 * η) * ‖deriv (fun x : ℝ => w.g x) (Y / K)‖ *
            (K ^ (1 - 2 * η) * ‖((Real.pi / 2 : ℝ) : ℂ) ^ (2 * r) / (1 - 2 * r) * CFun B r‖) =
          ‖deriv (fun x : ℝ => w.g x) (Y / K)‖ *
            (Y ^ (1 - 2 * η) * ‖((Real.pi / 2 : ℝ) : ℂ) ^ (2 * r) / (1 - 2 * r) * CFun B r‖) := by
        rw [← hpow]; ring
      linarith
  have hsplit_M : (fun Y : ℝ => deriv (fun x : ℝ => w.g x) (Y / K) *
        ((Y : ℂ) * BFun B r +
          ((Real.pi / 2 : ℝ) : ℂ) ^ (2 * r) * (Y : ℂ) ^ (1 - 2 * r) / (1 - 2 * r) * CFun B r)) =
      fun Y : ℝ => deriv (fun x : ℝ => w.g x) (Y / K) * ((Y : ℂ) * BFun B r) +
        deriv (fun x : ℝ => w.g x) (Y / K) *
          (((Real.pi / 2 : ℝ) : ℂ) ^ (2 * r) * (Y : ℂ) ^ (1 - 2 * r) / (1 - 2 * r) * CFun B r) := by
    ext Y; ring
  rw [hsplit_M, MeasureTheory.integral_add hM1_int hM2_int]
  have hpart1 : ∫ Y in Set.Ioi (0 : ℝ), deriv (fun x : ℝ => w.g x) (Y / K) * ((Y : ℂ) * BFun B r) = 0 := by
    have hrw1 : ∀ Y : ℝ, deriv (fun x : ℝ => w.g x) (Y / K) * ((Y : ℂ) * BFun B r) =
        ((K : ℂ) * BFun B r) * (((Y / K : ℝ) : ℂ) * deriv (fun x : ℝ => w.g x) (Y / K)) := by
      intro Y; push_cast; field_simp [hK_ne]
    simp_rw [hrw1]
    rw [integral_const_mul]
    have hsc := integral_Ioi_comp_div_pos
      (f := fun u : ℝ => (u : ℂ) * deriv (fun x : ℝ => w.g x) u) (a := (0 : ℝ)) hKpos
    rw [zero_div] at hsc
    rw [hsc, Complex.real_smul]
    have hibp := integral_Ioi_rpow_mul_deriv_schwartz w.g (s := 1) (by simp)
    simp only [Complex.cpow_one, sub_self, Complex.cpow_zero, one_mul] at hibp
    rw [hibp, w.g_int_pos, mul_zero, mul_zero, mul_zero]
  rw [hpart1, zero_add]
  have hrw2 : ∀ Y ∈ Set.Ioi (0 : ℝ),
      deriv (fun x : ℝ => w.g x) (Y / K) *
        (((Real.pi / 2 : ℝ) : ℂ) ^ (2 * r) * (Y : ℂ) ^ (1 - 2 * r) / (1 - 2 * r) * CFun B r) =
      (((Real.pi / 2 : ℝ) : ℂ) ^ (2 * r) * (K : ℂ) ^ (1 - 2 * r) / (1 - 2 * r) * CFun B r) *
        (((Y / K : ℝ) : ℂ) ^ (1 - 2 * r) * deriv (fun x : ℝ => w.g x) (Y / K)) := by
    intro Y (hY : 0 < Y)
    have hpow : (Y : ℂ) ^ (1 - 2 * r) = (K : ℂ) ^ (1 - 2 * r) * ((Y / K : ℝ) : ℂ) ^ (1 - 2 * r) := by
      have hYeq : (Y : ℝ) = K * (Y / K) := (mul_div_cancel₀ Y hKpos.ne').symm
      conv_lhs => rw [hYeq, Complex.ofReal_mul]
      exact Complex.mul_cpow_ofReal_nonneg hKpos.le (div_nonneg hY.le hKpos.le) (1 - 2 * r)
    rw [hpow]; ring
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hrw2, integral_const_mul]
  have hsc := integral_Ioi_comp_div_pos
    (f := fun u : ℝ => (u : ℂ) ^ (1 - 2 * r) * deriv (fun x : ℝ => w.g x) u) (a := (0 : ℝ)) hKpos
  rw [zero_div] at hsc
  rw [hsc, Complex.real_smul]
  have hibp := integral_Ioi_rpow_mul_deriv_schwartz w.g (s := 1 - 2 * r)
    (by simp [Complex.sub_re, Complex.mul_re, hr_re]; linarith)
  rw [hibp]
  have hmell : (∫ u in Set.Ioi (0 : ℝ), (u : ℂ) ^ (1 - 2 * r - 1) * w.g u) =
      mellin (fun u : ℝ => w.g u) (1 - 2 * r) := by
    simp only [mellin, smul_eq_mul]
  rw [hmell]
  have hKpow : ((Real.pi / 2 : ℝ) : ℂ) ^ (2 * r) * (K : ℂ) ^ (1 - 2 * r) =
      (K : ℂ) * ((Real.pi / (2 * K) : ℝ) : ℂ) ^ (2 * r) := by
    have hsplit : Real.pi / (2 * K) = (Real.pi / 2) * K⁻¹ := by ring
    rw [hsplit, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (by positivity) (by positivity)]
    have hKinv : ((K⁻¹ : ℝ) : ℂ) ^ (2 * r) = (K : ℂ) ^ (-(2 * r)) := by
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (inv_ne_zero hKpos.ne')),
        Complex.cpow_def_of_ne_zero hK_ne, ← Complex.ofReal_log (inv_nonneg.mpr hKpos.le),
        ← Complex.ofReal_log hKpos.le, Real.log_inv, Complex.ofReal_neg]
      congr 1; ring
    rw [hKinv]
    have h1 : (K : ℂ) * (K : ℂ) ^ (-(2 * r)) = (K : ℂ) ^ (1 - 2 * r) := by
      calc
        (K : ℂ) * (K : ℂ) ^ (-(2 * r)) = (K : ℂ) ^ (1 : ℂ) * (K : ℂ) ^ (-(2 * r)) := by
          rw [Complex.cpow_one]
        _ = (K : ℂ) ^ ((1 : ℂ) + -(2 * r)) := (Complex.cpow_add _ _ hK_ne).symm
        _ = (K : ℂ) ^ (1 - 2 * r) := by rw [sub_eq_add_neg]
    calc
      ((Real.pi / 2 : ℝ) : ℂ) ^ (2 * r) * (K : ℂ) ^ (1 - 2 * r)
        = ((Real.pi / 2 : ℝ) : ℂ) ^ (2 * r) * ((K : ℂ) * (K : ℂ) ^ (-(2 * r))) := by rw [h1]
      _ = (K : ℂ) * (((Real.pi / 2 : ℝ) : ℂ) ^ (2 * r) * (K : ℂ) ^ (-(2 * r))) := by ring
  calc
    -(1 / (K : ℂ)) * (((Real.pi / 2 : ℝ) : ℂ) ^ (2 * r) * (K : ℂ) ^ (1 - 2 * r) / (1 - 2 * r) * CFun B r *
        ((K : ℂ) * (-(1 - 2 * r) * mellin (fun u : ℝ => w.g u) (1 - 2 * r))))
      = ((Real.pi / 2 : ℝ) : ℂ) ^ (2 * r) * (K : ℂ) ^ (1 - 2 * r) * CFun B r *
          mellin (fun u : ℝ => w.g u) (1 - 2 * r) := by field_simp [hK_ne, h12r_ne]
    _ = (K : ℂ) * ((Real.pi / (2 * K) : ℝ) : ℂ) ^ (2 * r) * CFun B r *
          mellin (fun u : ℝ => w.g u) (1 - 2 * r) := by rw [hKpow]

private lemma weighted_derivative_small_bound {B : ℂ → ℂ} {J : ℕ}
    {δ ω η τ ε K C_L C_B C_C C_g' t : ℝ}
    (w : AngularWindowData J δ)
    (hω_le : ω ≤ 1 / 2) (hη : 0 < η) (hη_le : η ≤ 1 / 16) (hε : 0 < ε)
    (hJ : 4 * τ ≤ (J : ℝ) * (1 - 4 * τ / 3))
    (hK1 : 1 ≤ K) (hKpos : 0 < K)
    (hC_L : 0 < C_L) (hC_B : 0 < C_B) (hC_C : 0 < C_C) (hC_g' : 0 < C_g')
    (hg'_bd : ∀ x : ℝ, ‖deriv (fun u : ℝ => w.g u) x‖ ≤ C_g' * |x| ^ J)
    {r : ℂ} (hr_re : r.re = η)
    (hBC : ‖BFun B r‖ ≤ C_B ∧ ‖CFun B r‖ ≤ C_C * (1 + |t|))
    {S : ℝ → ℂ} (hS_bd : ∀ Y : ℝ, 0 < Y → ‖S Y‖ ≤ C_L * Y * (1 + Y + |t|))
    (hY₀_ge2 : 2 ≤ K ^ (4 * τ / 3)) (ht_le_Y₀ : |t| ≤ K ^ (4 * τ / 3))
    (hdiff_int : IntegrableOn (fun Y : ℝ =>
      deriv (fun x : ℝ => w.g x) (Y / K) * S Y -
      deriv (fun x : ℝ => w.g x) (Y / K) *
        ((Y : ℂ) * BFun B r +
          ((Real.pi / 2 : ℝ) : ℂ) ^ (2 * r) * (Y : ℂ) ^ (1 - 2 * r) / (1 - 2 * r) * CFun B r))
      (Set.Ioi (0 : ℝ)) volume) :
    K⁻¹ * ‖∫ Y in Set.Ioc (0 : ℝ) (K ^ (4 * τ / 3)),
        (deriv (fun x : ℝ => w.g x) (Y / K) * S Y -
          deriv (fun x : ℝ => w.g x) (Y / K) *
            ((Y : ℂ) * BFun B r +
              ((Real.pi / 2 : ℝ) : ℂ) ^ (2 * r) * (Y : ℂ) ^ (1 - 2 * r) / (1 - 2 * r) * CFun B r))‖ ≤
      (C_g' * (3 * C_L + C_B + 4 * (Real.pi / 2) ^ (2 * η) * C_C)) * K ^ (1 - ω + ε) := by
  set Y₀ : ℝ := K ^ (4 * τ / 3)
  set M : ℝ → ℂ := fun Y =>
    (Y : ℂ) * BFun B r +
      ((Real.pi / 2 : ℝ) : ℂ) ^ (2 * r) * (Y : ℂ) ^ (1 - 2 * r) / (1 - 2 * r) * CFun B r
  set M_small : ℝ := C_g' * (3 * C_L + C_B + 4 * (Real.pi / 2) ^ (2 * η) * C_C)
  have hY₀_pos : 0 < Y₀ := by linarith
  have hY₀_ge1 : 1 ≤ Y₀ := by linarith
  have hpt : ∀ Y ∈ Set.Ioc (0 : ℝ) Y₀,
      ‖deriv (fun x : ℝ => w.g x) (Y / K) * S Y - deriv (fun x : ℝ => w.g x) (Y / K) * M Y‖ ≤
        M_small * (Y₀ / K) ^ J * Y₀ ^ 2 := by
    intro Y hY
    rw [← mul_sub, norm_mul]
    have hd_bd : ‖deriv (fun x : ℝ => w.g x) (Y / K)‖ ≤ C_g' * (Y₀ / K) ^ J := by
      have h1 := hg'_bd (Y / K)
      rw [abs_of_pos (div_pos hY.1 hKpos)] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (div_nonneg hY.1.le hKpos.le) (div_le_div_of_nonneg_right hY.2 hKpos.le) J) hC_g'.le)
    have hS_le : ‖S Y‖ ≤ 3 * C_L * Y₀ ^ 2 := by
      have h1 := hS_bd Y hY.1
      have hY_le : Y ≤ Y₀ := hY.2
      have h2 : 1 + Y + |t| ≤ 3 * Y₀ := by linarith
      have h3 : C_L * Y * (1 + Y + |t|) ≤ C_L * Y₀ * (3 * Y₀) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hY_le hC_L.le) h2 (by linarith [hY.1, abs_nonneg t]) (by positivity)
      linarith
    have hM_le : ‖M Y‖ ≤ (C_B + 4 * (Real.pi / 2) ^ (2 * η) * C_C) * Y₀ ^ 2 := by
      dsimp only [M]
      refine (norm_add_le _ _).trans ?_
      have h1 : ‖(Y : ℂ) * BFun B r‖ ≤ C_B * Y₀ ^ 2 := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hY.1.le]
        have hY_sq : Y ≤ Y₀ ^ 2 := by nlinarith [hY.2]
        exact (mul_le_mul_of_nonneg_left hBC.1 hY.1.le).trans (by nlinarith)
      have h2 : ‖((Real.pi / 2 : ℝ) : ℂ) ^ (2 * r) * (Y : ℂ) ^ (1 - 2 * r) / (1 - 2 * r) * CFun B r‖ ≤
          4 * (Real.pi / 2) ^ (2 * η) * C_C * Y₀ ^ 2 := by
        rw [norm_mul, norm_div, norm_mul,
          Complex.norm_cpow_eq_rpow_re_of_pos (by positivity),
          Complex.norm_cpow_eq_rpow_re_of_pos hY.1]
        have hre1 : (2 * r).re = 2 * η := by simp [Complex.mul_re, hr_re]
        have hre2 : (1 - 2 * r).re = 1 - 2 * η := by simp [Complex.sub_re, Complex.mul_re, hr_re]
        rw [hre1, hre2]
        have hYpow : Y ^ (1 - 2 * η) ≤ Y₀ := by
          calc
            Y ^ (1 - 2 * η) ≤ Y₀ ^ (1 - 2 * η) := Real.rpow_le_rpow hY.1.le hY.2 (by linarith)
            _ ≤ Y₀ ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hY₀_ge1 (by linarith)
            _ = Y₀ := Real.rpow_one Y₀
        have hden : (1 / 2 : ℝ) ≤ ‖1 - 2 * r‖ := by
          have h := Complex.re_le_norm (1 - 2 * r)
          have : (1 - 2 * r).re = 1 - 2 * η := by simp [Complex.sub_re, Complex.mul_re, hr_re]
          linarith
        have h1t : 1 + |t| ≤ 2 * Y₀ := by linarith
        have hC_le : ‖CFun B r‖ ≤ 2 * C_C * Y₀ := hBC.2.trans (by nlinarith)
        have hquot : (Real.pi / 2) ^ (2 * η) * Y ^ (1 - 2 * η) / ‖1 - 2 * r‖ ≤
            2 * (Real.pi / 2) ^ (2 * η) * Y₀ := by
          calc
            (Real.pi / 2) ^ (2 * η) * Y ^ (1 - 2 * η) / ‖1 - 2 * r‖
              ≤ ((Real.pi / 2) ^ (2 * η) * Y₀) / (1 / 2) :=
                div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hYpow (by positivity)) (by norm_num) hden
            _ = 2 * (Real.pi / 2) ^ (2 * η) * Y₀ := by ring
        calc
          (Real.pi / 2) ^ (2 * η) * Y ^ (1 - 2 * η) / ‖1 - 2 * r‖ * ‖CFun B r‖
            ≤ (2 * (Real.pi / 2) ^ (2 * η) * Y₀) * (2 * C_C * Y₀) :=
              mul_le_mul hquot hC_le (norm_nonneg _) (by positivity)
          _ = 4 * (Real.pi / 2) ^ (2 * η) * C_C * Y₀ ^ 2 := by ring
      linarith
    have hsub_le : ‖S Y - M Y‖ ≤ (3 * C_L + C_B + 4 * (Real.pi / 2) ^ (2 * η) * C_C) * Y₀ ^ 2 :=
      (norm_sub_le _ _).trans (by linarith)
    calc
      ‖deriv (fun x : ℝ => w.g x) (Y / K)‖ * ‖S Y - M Y‖
        ≤ (C_g' * (Y₀ / K) ^ J) * ((3 * C_L + C_B + 4 * (Real.pi / 2) ^ (2 * η) * C_C) * Y₀ ^ 2) :=
          mul_le_mul hd_bd hsub_le (norm_nonneg _) (by positivity)
      _ = M_small * (Y₀ / K) ^ J * Y₀ ^ 2 := by dsimp [M_small]; ring
  have hint_le : ‖∫ Y in Set.Ioc (0 : ℝ) Y₀,
        (deriv (fun x : ℝ => w.g x) (Y / K) * S Y - deriv (fun x : ℝ => w.g x) (Y / K) * M Y)‖ ≤
      (M_small * (Y₀ / K) ^ J * Y₀ ^ 2) * Y₀ := by
    refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
    have hmono := MeasureTheory.setIntegral_mono_on
      ((hdiff_int.mono_set Set.Ioc_subset_Ioi_self).norm)
      (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc hpt
    refine hmono.trans (le_of_eq ?_)
    rw [MeasureTheory.setIntegral_const, Measure.real_def, Real.volume_Ioc, sub_zero,
      ENNReal.toReal_ofReal hY₀_pos.le, smul_eq_mul, mul_comm]
  have hpow_le : K⁻¹ * ((Y₀ / K) ^ J * Y₀ ^ 2 * Y₀) ≤ K ^ (1 - ω + ε) := by
    have h1 : K⁻¹ * ((Y₀ / K) ^ J * Y₀ ^ 2 * Y₀) = K ^ (-(1 : ℝ) - (J : ℝ) + (4 * τ / 3) * ((J : ℝ) + 3)) := by
      rw [div_pow]
      have hK_pow : K⁻¹ * ((Y₀ ^ J / K ^ J) * Y₀ ^ 2 * Y₀) = K ^ (-(1 : ℝ) - (J : ℝ)) * Y₀ ^ ((J : ℝ) + 3) := by
        rw [← Real.rpow_natCast Y₀ J, ← Real.rpow_natCast K J]
        have hY3 : Y₀ ^ (J : ℝ) * Y₀ ^ 2 * Y₀ = Y₀ ^ ((J : ℝ) + 3) := by
          calc
            Y₀ ^ (J : ℝ) * Y₀ ^ 2 * Y₀ = Y₀ ^ (J : ℝ) * Y₀ ^ (2 : ℝ) * Y₀ ^ (1 : ℝ) := by
              rw [Real.rpow_two, Real.rpow_one]
            _ = Y₀ ^ ((J : ℝ) + 2) * Y₀ ^ (1 : ℝ) := by rw [← Real.rpow_add hY₀_pos]
            _ = Y₀ ^ ((J : ℝ) + 2 + 1) := (Real.rpow_add hY₀_pos _ _).symm
            _ = Y₀ ^ ((J : ℝ) + 3) := by congr 1; ring
        have hKm : K⁻¹ / K ^ (J : ℝ) = K ^ (-(1 : ℝ) - (J : ℝ)) := by
          rw [← Real.rpow_neg_one K, div_eq_mul_inv, ← Real.rpow_neg hKpos.le, ← Real.rpow_add hKpos,
            sub_eq_add_neg]
        calc
          K⁻¹ * ((Y₀ ^ (J : ℝ) / K ^ (J : ℝ)) * Y₀ ^ 2 * Y₀)
            = (K⁻¹ / K ^ (J : ℝ)) * (Y₀ ^ (J : ℝ) * Y₀ ^ 2 * Y₀) := by ring
          _ = K ^ (-(1 : ℝ) - (J : ℝ)) * Y₀ ^ ((J : ℝ) + 3) := by rw [hKm, hY3]
      rw [hK_pow]
      dsimp only [Y₀]
      rw [← Real.rpow_mul hKpos.le, ← Real.rpow_add hKpos]
    rw [h1]
    refine Real.rpow_le_rpow_of_exponent_le hK1 ?_
    have hexp : -(1 : ℝ) - (J : ℝ) + (4 * τ / 3) * ((J : ℝ) + 3) =
        -1 + (4 * τ - (J : ℝ) * (1 - 4 * τ / 3)) := by ring
    linarith
  calc
    K⁻¹ * ‖∫ Y in Set.Ioc (0 : ℝ) Y₀,
        (deriv (fun x : ℝ => w.g x) (Y / K) * S Y - deriv (fun x : ℝ => w.g x) (Y / K) * M Y)‖
      ≤ K⁻¹ * ((M_small * (Y₀ / K) ^ J * Y₀ ^ 2) * Y₀) :=
        mul_le_mul_of_nonneg_left hint_le (by positivity)
    _ = M_small * (K⁻¹ * ((Y₀ / K) ^ J * Y₀ ^ 2 * Y₀)) := by ring
    _ ≤ M_small * K ^ (1 - ω + ε) := mul_le_mul_of_nonneg_left hpow_le (by dsimp [M_small]; positivity)

/-- Weighted logarithmic derivative average (`leqc:weighted-derivative`). -/
theorem weighted_derivative {L : ℕ → ℂ → ℂ} {B : ℂ → ℂ} {ω : ℝ}
    (hω0 : 0 < ω) (hω_le : ω ≤ 1 / 2)
    (hL : AngleCond L) (hB : BetaCond B) (hRC : RatiosCond L B ω)
    (hGRH : ∀ k : ℕ, 0 < k → ∀ s : ℂ, 0 < s.re → s.re < 1 → L k s = 0 → s.re = 1 / 2)
    {η : ℝ} (hη : 0 < η) (hη_le : η ≤ 1 / 16) (hη_ω : η ≤ ω / 2)
    {τ : ℝ} (hτ0 : 0 < τ) (hτ_lt : τ < 3 / 4)
    {J : ℕ} (hJ : 4 * τ ≤ (J : ℝ) * (1 - 4 * τ / 3))
    {δ : ℝ} (w : AngularWindowData J δ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C K₀ : ℝ, 0 < C ∧ 2 ≤ K₀ ∧
      ∀ K : ℝ, K₀ ≤ K → ∀ t : ℝ, |t| ≤ K ^ τ →
        let r : ℂ := (η : ℂ) + (t : ℂ) * Complex.I
        ‖(∑' k : ℕ, if k = 0 then (0 : ℂ) else
            w.g ((k : ℝ) / K) * (-(deriv (L k) (1 / 2 + r) / L k (1 / 2 + r)))) -
          (K : ℂ) * ((Real.pi / (2 * K) : ℝ) : ℂ) ^ (2 * r) * CFun B r *
            mellin (fun u : ℝ => w.g u) (1 - 2 * r)‖ ≤ C * K ^ (1 - ω + ε) := by
  obtain ⟨C_diff, Q₀, hC_diff, hQ₀, hdiff⟩ := differentiated_ratios hL hB hRC hGRH hη hη_le hε
  obtain ⟨C_L, hC_L, hL_bd⟩ := norm_logDeriv_L_le_of_grh hL hB hGRH hη (by linarith)
  obtain ⟨_, _, _, _, _, C_B, C_C, hC_B, hC_C, hBC_bd⟩ := exists_cauchy_radius_MFun hB hη hη_le
  obtain ⟨C_g', hC_g', hg'_bd⟩ := w.g'_bound_near_zero
  let R₀ : ℝ := max Q₀ (Real.exp (2 / η))
  have hR₀_ge2 : 2 ≤ R₀ := le_trans hQ₀ (le_max_left _ _)
  let K₀ : ℝ := max 2 (R₀ ^ (3 / (4 * τ)))
  have hK₀_ge2 : 2 ≤ K₀ := le_max_left _ _
  have hInt_tail_int : IntegrableOn (fun u : ℝ => u ^ (1 - ω + ε) * ‖deriv (fun x : ℝ => w.g x) u‖)
      (Set.Ioi (0 : ℝ)) volume :=
    integrableOn_Ioi_rpow_mul_schwartz_deriv w.g (α := 1 - ω + ε) (by linarith)
  let I_tail : ℝ := ∫ u in Set.Ioi (0 : ℝ), u ^ (1 - ω + ε) * ‖deriv (fun x : ℝ => w.g x) u‖
  have hItail_nn : 0 ≤ I_tail :=
    MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun u hu =>
      mul_nonneg (Real.rpow_nonneg hu.le _) (norm_nonneg _)
  let M_small : ℝ := C_g' * (3 * C_L + C_B + 4 * (Real.pi / 2) ^ (2 * η) * C_C)
  let C_tot : ℝ := C_diff * I_tail + M_small + 1
  refine ⟨C_tot, K₀, by dsimp [C_tot, M_small]; positivity, hK₀_ge2, fun K hK t ht => ?_⟩
  intro r
  have hr_re : r.re = η := by simp [r]
  have hr_im : r.im = t := by simp [r]
  have hK2 : 2 ≤ K := le_trans hK₀_ge2 hK
  have hKpos : 0 < K := by linarith
  have hK1 : 1 ≤ K := by linarith
  have hR₀_le : R₀ ≤ K ^ (4 * τ / 3) := by
    have hK_pow : R₀ ^ (3 / (4 * τ)) ≤ K := le_trans (le_max_right _ _) hK
    have h := Real.rpow_le_rpow (by positivity) hK_pow (by positivity : (0 : ℝ) ≤ 4 * τ / 3)
    rw [← Real.rpow_mul (by positivity)] at h
    have hexp : (3 / (4 * τ)) * (4 * τ / 3) = 1 := by field_simp [hτ0.ne']
    rw [hexp, Real.rpow_one] at h
    exact h
  let Y₀ : ℝ := K ^ (4 * τ / 3)
  have hY₀_ge2 : 2 ≤ Y₀ := le_trans hR₀_ge2 hR₀_le
  have hY₀_pos : 0 < Y₀ := by linarith
  have ht_le_Y₀ : |t| ≤ Y₀ := ht.trans (Real.rpow_le_rpow_of_exponent_le hK1 (by linarith))
  have hcont_d : Continuous (deriv (fun x : ℝ => w.g x)) :=
    ((w.g.smooth ⊤).of_le (by simp)).continuous_deriv le_rfl
  let a : ℕ → ℂ := fun k => if k = 0 then 0 else -(deriv (L k) (1 / 2 + r) / L k (1 / 2 + r))
  have ha_bd : ∀ k : ℕ, ‖a k‖ ≤ (C_L * (1 + |t|)) * (1 + (k : ℝ)) := by
    intro k
    by_cases hk0 : k = 0
    · simp only [a, hk0, ↓reduceIte, norm_zero]; positivity
    · simp only [a, hk0, ↓reduceIte, norm_neg]
      have hk_pos : 0 < k := Nat.pos_of_ne_zero hk0
      have hre : 1 / 2 + η ≤ (1 / 2 + r).re := by simp [Complex.add_re, hr_re]
      have him : |(1 / 2 + r).im| = |t| := by simp [Complex.add_im, hr_im]
      have h1 := hL_bd k hk_pos (1 / 2 + r) hre
      rw [him] at h1
      have h2 : 1 + (k : ℝ) + |t| ≤ (1 + |t|) * (1 + (k : ℝ)) := by
        nlinarith [Nat.cast_nonneg (α := ℝ) k, abs_nonneg t]
      exact h1.trans (by nlinarith)
  have habel := abel_summation_schwartz w.g hKpos (by positivity) a ha_bd
  have hsum_eq : (∑' k : ℕ, if k = 0 then (0 : ℂ) else
        w.g ((k : ℝ) / K) * (-(deriv (L k) (1 / 2 + r) / L k (1 / 2 + r)))) =
      -(1 / (K : ℂ)) * ∫ Y in Set.Ioi (0 : ℝ),
        deriv (fun x : ℝ => w.g x) (Y / K) * (∑ k ∈ Finset.Icc 1 ⌊Y⌋₊, a k) := by
    rw [← habel]
    refine tsum_congr fun k => ?_
    by_cases hk0 : k = 0 <;> simp [a, hk0]
  let S : ℝ → ℂ := fun Y => ∑ k ∈ Finset.Icc 1 ⌊Y⌋₊, a k
  let M : ℝ → ℂ := fun Y =>
    (Y : ℂ) * BFun B r +
      ((Real.pi / 2 : ℝ) : ℂ) ^ (2 * r) * (Y : ℂ) ^ (1 - 2 * r) / (1 - 2 * r) * CFun B r
  have hS_bd : ∀ Y : ℝ, 0 < Y → ‖S Y‖ ≤ C_L * Y * (1 + Y + |t|) := by
    intro Y hY
    dsimp only [S]
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ k ∈ Finset.Icc 1 ⌊Y⌋₊, ‖a k‖ ≤ C_L * (1 + Y + |t|) := by
      intro k hk
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hkle : (k : ℝ) ≤ Y := (Nat.le_floor_iff hY.le).mp (Finset.mem_Icc.mp hk).2
      have hk0 : k ≠ 0 := by omega
      simp only [a, hk0, ↓reduceIte, norm_neg]
      have h1 := hL_bd k (by omega) (1 / 2 + r) (by simp [Complex.add_re, hr_re])
      have him : |(1 / 2 + r).im| = |t| := by simp [Complex.add_im, hr_im]
      rw [him] at h1
      exact h1.trans (by nlinarith)
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
    have hcard : (((⌊Y⌋₊ + 1 - 1 : ℕ) : ℝ)) ≤ Y := by
      simp only [Nat.add_sub_cancel]; exact Nat.floor_le hY.le
    have hnn : 0 ≤ C_L * (1 + Y + |t|) := by positivity
    nlinarith
  have hM_int_eval : -(1 / (K : ℂ)) * ∫ Y in Set.Ioi (0 : ℝ), deriv (fun x : ℝ => w.g x) (Y / K) * M Y =
      (K : ℂ) * ((Real.pi / (2 * K) : ℝ) : ℂ) ^ (2 * r) * CFun B r *
        mellin (fun u : ℝ => w.g u) (1 - 2 * r) :=
    weighted_derivative_model_eval w hKpos hη hη_le hr_re
  have hS_int : IntegrableOn (fun Y : ℝ => deriv (fun x : ℝ => w.g x) (Y / K) * S Y)
      (Set.Ioi (0 : ℝ)) volume := by
    have h1 := integrableOn_Ioi_rpow_mul_schwartz_deriv w.g (α := 1) (by norm_num)
    have h2 := integrableOn_Ioi_rpow_mul_schwartz_deriv w.g (α := 2) (by norm_num)
    have hsc1 : IntegrableOn (fun Y : ℝ => (Y / K) ^ (1 : ℝ) * ‖deriv (fun x : ℝ => w.g x) (Y / K)‖)
        (Set.Ioi (0 : ℝ)) volume :=
      integrableOn_Ioi_comp_div_pos (f := fun u => u ^ (1 : ℝ) * ‖deriv (fun x : ℝ => w.g x) u‖)
        (a := (0 : ℝ)) hKpos (by simpa [zero_div] using h1)
    have hsc2 : IntegrableOn (fun Y : ℝ => (Y / K) ^ (2 : ℝ) * ‖deriv (fun x : ℝ => w.g x) (Y / K)‖)
        (Set.Ioi (0 : ℝ)) volume :=
      integrableOn_Ioi_comp_div_pos (f := fun u => u ^ (2 : ℝ) * ‖deriv (fun x : ℝ => w.g x) u‖)
        (a := (0 : ℝ)) hKpos (by simpa [zero_div] using h2)
    have hdom := (hsc1.mul_const (C_L * (1 + |t|) * K)).add (hsc2.mul_const (C_L * K ^ 2))
    have hmeas_S : Measurable S :=
      (measurable_from_top (f := fun N : ℕ => ∑ k ∈ Finset.Icc 1 N, a k)).comp Nat.measurable_floor
    refine hdom.mono' ((hcont_d.comp (continuous_id.div_const K)).measurable.mul hmeas_S).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with Y (hY : 0 < Y)
    rw [norm_mul]
    have h1 := hS_bd Y hY
    have hr1 : (Y / K) ^ (1 : ℝ) * ‖deriv (fun x : ℝ => w.g x) (Y / K)‖ * (C_L * (1 + |t|) * K) =
        ‖deriv (fun x : ℝ => w.g x) (Y / K)‖ * (C_L * Y * (1 + |t|)) := by
      rw [Real.rpow_one]; field_simp [hKpos.ne']
    have hr2 : (Y / K) ^ (2 : ℝ) * ‖deriv (fun x : ℝ => w.g x) (Y / K)‖ * (C_L * K ^ 2) =
        ‖deriv (fun x : ℝ => w.g x) (Y / K)‖ * (C_L * Y ^ 2) := by
      rw [Real.rpow_two]; field_simp [hKpos.ne']
    calc
      ‖deriv (fun x : ℝ => w.g x) (Y / K)‖ * ‖S Y‖
        ≤ ‖deriv (fun x : ℝ => w.g x) (Y / K)‖ * (C_L * Y * (1 + Y + |t|)) :=
          mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
      _ = ‖deriv (fun x : ℝ => w.g x) (Y / K)‖ * (C_L * Y * (1 + |t|)) +
          ‖deriv (fun x : ℝ => w.g x) (Y / K)‖ * (C_L * Y ^ 2) := by ring
      _ = _ := by dsimp only [Pi.add_apply]; rw [hr1, hr2]
  have hM_int : IntegrableOn (fun Y : ℝ => deriv (fun x : ℝ => w.g x) (Y / K) * M Y)
      (Set.Ioi (0 : ℝ)) volume := by
    have h1 := integrableOn_Ioi_rpow_mul_schwartz_deriv w.g (α := 1) (by norm_num)
    have h2 := integrableOn_Ioi_rpow_mul_schwartz_deriv w.g (α := 1 - 2 * η) (by linarith)
    have hsc1 : IntegrableOn (fun Y : ℝ => (Y / K) ^ (1 : ℝ) * ‖deriv (fun x : ℝ => w.g x) (Y / K)‖)
        (Set.Ioi (0 : ℝ)) volume :=
      integrableOn_Ioi_comp_div_pos (f := fun u => u ^ (1 : ℝ) * ‖deriv (fun x : ℝ => w.g x) u‖)
        (a := (0 : ℝ)) hKpos (by simpa [zero_div] using h1)
    have hsc2 : IntegrableOn (fun Y : ℝ => (Y / K) ^ (1 - 2 * η) * ‖deriv (fun x : ℝ => w.g x) (Y / K)‖)
        (Set.Ioi (0 : ℝ)) volume :=
      integrableOn_Ioi_comp_div_pos (f := fun u => u ^ (1 - 2 * η) * ‖deriv (fun x : ℝ => w.g x) u‖)
        (a := (0 : ℝ)) hKpos (by simpa [zero_div] using h2)
    let c2 : ℝ := K ^ (1 - 2 * η) * ‖((Real.pi / 2 : ℝ) : ℂ) ^ (2 * r) / (1 - 2 * r) * CFun B r‖
    have hdom := (hsc1.mul_const (K * ‖BFun B r‖)).add (hsc2.mul_const c2)
    have hmeas_M : Measurable M :=
      (Complex.continuous_ofReal.measurable.mul measurable_const).add
        (((measurable_const.mul (Complex.continuous_ofReal.measurable.pow_const (1 - 2 * r))).div_const _).mul measurable_const)
    refine hdom.mono' ((hcont_d.comp (continuous_id.div_const K)).measurable.mul hmeas_M).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with Y (hY : 0 < Y)
    rw [norm_mul]
    have hM_tri : ‖M Y‖ ≤ Y * ‖BFun B r‖ +
        Y ^ (1 - 2 * η) * ‖((Real.pi / 2 : ℝ) : ℂ) ^ (2 * r) / (1 - 2 * r) * CFun B r‖ := by
      dsimp only [M]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hY.le]
      · have hrw : ((Real.pi / 2 : ℝ) : ℂ) ^ (2 * r) * (Y : ℂ) ^ (1 - 2 * r) / (1 - 2 * r) * CFun B r =
            (Y : ℂ) ^ (1 - 2 * r) * (((Real.pi / 2 : ℝ) : ℂ) ^ (2 * r) / (1 - 2 * r) * CFun B r) := by ring
        have hre : (1 - 2 * r).re = 1 - 2 * η := by simp [Complex.sub_re, Complex.mul_re, hr_re]
        rw [hrw, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hY, hre]
    have hr1 : (Y / K) ^ (1 : ℝ) * ‖deriv (fun x : ℝ => w.g x) (Y / K)‖ * (K * ‖BFun B r‖) =
        ‖deriv (fun x : ℝ => w.g x) (Y / K)‖ * (Y * ‖BFun B r‖) := by
      rw [Real.rpow_one]; field_simp [hKpos.ne']
    have hr2 : (Y / K) ^ (1 - 2 * η) * ‖deriv (fun x : ℝ => w.g x) (Y / K)‖ * c2 =
        ‖deriv (fun x : ℝ => w.g x) (Y / K)‖ *
          (Y ^ (1 - 2 * η) * ‖((Real.pi / 2 : ℝ) : ℂ) ^ (2 * r) / (1 - 2 * r) * CFun B r‖) := by
      dsimp only [c2]
      have hpow : (Y / K) ^ (1 - 2 * η) * K ^ (1 - 2 * η) = Y ^ (1 - 2 * η) := by
        rw [← Real.mul_rpow (div_nonneg hY.le hKpos.le) hKpos.le, div_mul_cancel₀ _ hKpos.ne']
      rw [← hpow]; ring
    calc
      ‖deriv (fun x : ℝ => w.g x) (Y / K)‖ * ‖M Y‖
        ≤ ‖deriv (fun x : ℝ => w.g x) (Y / K)‖ *
            (Y * ‖BFun B r‖ + Y ^ (1 - 2 * η) * ‖((Real.pi / 2 : ℝ) : ℂ) ^ (2 * r) / (1 - 2 * r) * CFun B r‖) :=
          mul_le_mul_of_nonneg_left hM_tri (norm_nonneg _)
      _ = _ := by dsimp only [Pi.add_apply]; rw [hr1, hr2]; ring
  rw [hsum_eq, ← hM_int_eval, ← mul_sub, ← MeasureTheory.integral_sub hS_int hM_int]
  have hdiff_int : IntegrableOn (fun Y : ℝ =>
      deriv (fun x : ℝ => w.g x) (Y / K) * S Y - deriv (fun x : ℝ => w.g x) (Y / K) * M Y)
      (Set.Ioi (0 : ℝ)) volume := hS_int.sub hM_int
  have hsplit_set : Set.Ioi (0 : ℝ) = Set.Ioc (0 : ℝ) Y₀ ∪ Set.Ioi Y₀ := by
    ext Y; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
    constructor
    · intro hY; by_cases h : Y ≤ Y₀; exact Or.inl ⟨hY, h⟩; exact Or.inr (lt_of_not_ge h)
    · rintro (⟨hY, _⟩ | hY); exact hY; linarith
  have hdisj : Disjoint (Set.Ioc (0 : ℝ) Y₀) (Set.Ioi Y₀) := Set.Ioc_disjoint_Ioi_same
  have hint_split : ∫ Y in Set.Ioi (0 : ℝ),
        (deriv (fun x : ℝ => w.g x) (Y / K) * S Y - deriv (fun x : ℝ => w.g x) (Y / K) * M Y) =
      (∫ Y in Set.Ioc (0 : ℝ) Y₀,
        (deriv (fun x : ℝ => w.g x) (Y / K) * S Y - deriv (fun x : ℝ => w.g x) (Y / K) * M Y)) +
      (∫ Y in Set.Ioi Y₀,
        (deriv (fun x : ℝ => w.g x) (Y / K) * S Y - deriv (fun x : ℝ => w.g x) (Y / K) * M Y)) := by
    rw [hsplit_set, MeasureTheory.setIntegral_union hdisj measurableSet_Ioi
      (hdiff_int.mono_set Set.Ioc_subset_Ioi_self) (hdiff_int.mono_set (Set.Ioi_subset_Ioi hY₀_pos.le))]
  rw [hint_split, norm_mul, norm_neg, one_div, norm_inv, Complex.norm_real, Real.norm_of_nonneg hKpos.le]
  have hBC := hBC_bd r hr_re
  rw [hr_im] at hBC
  have hsmall_bd : K⁻¹ * ‖∫ Y in Set.Ioc (0 : ℝ) Y₀,
        (deriv (fun x : ℝ => w.g x) (Y / K) * S Y - deriv (fun x : ℝ => w.g x) (Y / K) * M Y)‖ ≤
      M_small * K ^ (1 - ω + ε) :=
    weighted_derivative_small_bound w hω_le hη hη_le hε hJ hK1 hKpos hC_L hC_B hC_C hC_g'
      hg'_bd hr_re hBC hS_bd hY₀_ge2 ht_le_Y₀ hdiff_int
  have hlarge_bd : K⁻¹ * ‖∫ Y in Set.Ioi Y₀,
        (deriv (fun x : ℝ => w.g x) (Y / K) * S Y - deriv (fun x : ℝ => w.g x) (Y / K) * M Y)‖ ≤
      C_diff * I_tail * K ^ (1 - ω + ε) := by
    have hsc_tail : IntegrableOn (fun Y : ℝ => (Y / K) ^ (1 - ω + ε) * ‖deriv (fun x : ℝ => w.g x) (Y / K)‖)
        (Set.Ioi (0 : ℝ)) volume :=
      integrableOn_Ioi_comp_div_pos (f := fun u => u ^ (1 - ω + ε) * ‖deriv (fun x : ℝ => w.g x) u‖)
        (a := (0 : ℝ)) hKpos (by simpa [zero_div] using hInt_tail_int)
    have hpt : ∀ Y ∈ Set.Ioi Y₀,
        ‖deriv (fun x : ℝ => w.g x) (Y / K) * S Y - deriv (fun x : ℝ => w.g x) (Y / K) * M Y‖ ≤
          (C_diff * K ^ (1 - ω + ε)) * ((Y / K) ^ (1 - ω + ε) * ‖deriv (fun x : ℝ => w.g x) (Y / K)‖) := by
      intro Y (hY : Y₀ < Y)
      rw [← mul_sub, norm_mul]
      have hY_ge_R₀ : R₀ ≤ Y := le_trans hR₀_le hY.le
      have hrim : |r.im| ≤ Y ^ (3 / 4 : ℝ) := by
        rw [hr_im]
        have hY₀34 : K ^ τ = Y₀ ^ (3 / 4 : ℝ) := by
          dsimp only [Y₀]
          rw [← Real.rpow_mul hKpos.le]
          congr 1; ring
        exact ht.trans (hY₀34.le.trans (Real.rpow_le_rpow hY₀_pos.le hY.le (by norm_num)))
      have hdiff_Y : ‖S Y - M Y‖ ≤ C_diff * Y ^ (1 - ω + ε) := by
        have h1 := hdiff Y hY_ge_R₀ r hr_re hrim
        have hSeq : S Y = ∑ k ∈ Finset.Icc 1 ⌊Y⌋₊, -(deriv (L k) (1 / 2 + r) / L k (1 / 2 + r)) := by
          dsimp only [S]
          refine Finset.sum_congr rfl fun k hk => ?_
          have hk0 : k ≠ 0 := by have := (Finset.mem_Icc.mp hk).1; omega
          simp [a, hk0]
        rw [hSeq]; exact h1
      have hYpos : 0 < Y := lt_trans hY₀_pos hY
      have hpow_eq : K ^ (1 - ω + ε) * (Y / K) ^ (1 - ω + ε) = Y ^ (1 - ω + ε) := by
        rw [← Real.mul_rpow hKpos.le (div_nonneg hYpos.le hKpos.le), mul_div_cancel₀ _ hKpos.ne']
      calc
        ‖deriv (fun x : ℝ => w.g x) (Y / K)‖ * ‖S Y - M Y‖
          ≤ ‖deriv (fun x : ℝ => w.g x) (Y / K)‖ * (C_diff * Y ^ (1 - ω + ε)) :=
            mul_le_mul_of_nonneg_left hdiff_Y (norm_nonneg _)
        _ = (C_diff * K ^ (1 - ω + ε)) * ((Y / K) ^ (1 - ω + ε) * ‖deriv (fun x : ℝ => w.g x) (Y / K)‖) := by
            rw [← hpow_eq]; ring
    have hint_le : ‖∫ Y in Set.Ioi Y₀,
          (deriv (fun x : ℝ => w.g x) (Y / K) * S Y - deriv (fun x : ℝ => w.g x) (Y / K) * M Y)‖ ≤
        (C_diff * K ^ (1 - ω + ε)) *
          ∫ Y in Set.Ioi (0 : ℝ), (Y / K) ^ (1 - ω + ε) * ‖deriv (fun x : ℝ => w.g x) (Y / K)‖ := by
      refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
      have hmono1 := MeasureTheory.setIntegral_mono_on
        ((hdiff_int.mono_set (Set.Ioi_subset_Ioi hY₀_pos.le)).norm)
        ((hsc_tail.mono_set (Set.Ioi_subset_Ioi hY₀_pos.le)).const_mul (C_diff * K ^ (1 - ω + ε)))
        measurableSet_Ioi hpt
      rw [integral_const_mul] at hmono1
      refine hmono1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      exact MeasureTheory.setIntegral_mono_set hsc_tail
        ((ae_restrict_mem measurableSet_Ioi).mono fun Y (hY : 0 < Y) =>
          mul_nonneg (Real.rpow_nonneg (div_nonneg hY.le hKpos.le) _) (norm_nonneg _))
        (Filter.Eventually.of_forall (Set.Ioi_subset_Ioi hY₀_pos.le))
    have hsc_val : ∫ Y in Set.Ioi (0 : ℝ), (Y / K) ^ (1 - ω + ε) * ‖deriv (fun x : ℝ => w.g x) (Y / K)‖ =
        K * I_tail := by
      have := integral_Ioi_comp_div_pos
        (f := fun u : ℝ => u ^ (1 - ω + ε) * ‖deriv (fun x : ℝ => w.g x) u‖) (a := (0 : ℝ)) hKpos
      simpa [zero_div, smul_eq_mul, I_tail] using this
    rw [hsc_val] at hint_le
    calc
      K⁻¹ * ‖∫ Y in Set.Ioi Y₀,
          (deriv (fun x : ℝ => w.g x) (Y / K) * S Y - deriv (fun x : ℝ => w.g x) (Y / K) * M Y)‖
        ≤ K⁻¹ * ((C_diff * K ^ (1 - ω + ε)) * (K * I_tail)) :=
          mul_le_mul_of_nonneg_left hint_le (by positivity)
      _ = C_diff * I_tail * K ^ (1 - ω + ε) := by field_simp [hKpos.ne']
  calc
    K⁻¹ * ‖(∫ Y in Set.Ioc (0 : ℝ) Y₀,
          (deriv (fun x : ℝ => w.g x) (Y / K) * S Y - deriv (fun x : ℝ => w.g x) (Y / K) * M Y)) +
        (∫ Y in Set.Ioi Y₀,
          (deriv (fun x : ℝ => w.g x) (Y / K) * S Y - deriv (fun x : ℝ => w.g x) (Y / K) * M Y))‖
      ≤ K⁻¹ * ‖∫ Y in Set.Ioc (0 : ℝ) Y₀,
          (deriv (fun x : ℝ => w.g x) (Y / K) * S Y - deriv (fun x : ℝ => w.g x) (Y / K) * M Y)‖ +
        K⁻¹ * ‖∫ Y in Set.Ioi Y₀,
          (deriv (fun x : ℝ => w.g x) (Y / K) * S Y - deriv (fun x : ℝ => w.g x) (Y / K) * M Y)‖ := by
        rw [← mul_add]; exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
    _ ≤ M_small * K ^ (1 - ω + ε) + C_diff * I_tail * K ^ (1 - ω + ε) := add_le_add hsmall_bd hlarge_bd
    _ = (C_diff * I_tail + M_small) * K ^ (1 - ω + ε) := by ring
    _ ≤ C_tot * K ^ (1 - ω + ε) := by
        dsimp [C_tot]; nlinarith [Real.rpow_nonneg hKpos.le (1 - ω + ε)]

end

end GouQuadPrimes
