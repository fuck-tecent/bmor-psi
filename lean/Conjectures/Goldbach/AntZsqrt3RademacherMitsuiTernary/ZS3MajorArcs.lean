import Mathlib
import Conjectures.Goldbach.AntZsqrt3RademacherMitsuiTernary.ZS3Arithmetic
import Conjectures.Goldbach.AntZsqrt3RademacherMitsuiTernary.ZS3Totient
import Conjectures.Goldbach.AntZsqrt3RademacherMitsuiTernary.ZS3Torus
import Conjectures.Goldbach.AntZsqrt3RademacherMitsuiTernary.ZS3Shared
import Conjectures.Goldbach.AntZsqrt3RademacherMitsuiTernary.ZS3SingularLocal
import Conjectures.Goldbach.AntZsqrt3RademacherMitsuiTernary.ZS3SingularSeries
import Conjectures.Goldbach.AntZsqrt3RademacherMitsuiTernary.ZS3SingularIntegral
import Conjectures.Goldbach.AntQgold5RademacherMitsuiObstructionFreeTernary.QGold5Torus
import Conjectures.Goldbach.AntQgold5RademacherMitsuiObstructionFreeTernary.QGold5Shared
import Conjectures.Goldbach.AntQgold5RademacherMitsuiObstructionFreeTernary.QGold5SingularIntegral

/-!
# ZS3MajorArcs: major-arc lower bound for Z[sqrt 3] (port of QGold5MajorArcs)

Namespace `ZS3Mitsui`. Every public declaration of the template QGold5MajorArcs has an analogue
here under the same name. The template module QGold5MajorArcs itself is NOT a dependency of this
file: its sections 1-2 (major-arc geometry) and `abel_summation_1D` are field free (checked line by
line) and were COPIED verbatim into `ZS3Mitsui`, so that the module closure does not grow by
QGold5MajorArcs and QGold5SingularSeries. Consumers use the short names below inside
`namespace ZS3Mitsui` (a `ZS3Mitsui` name takes precedence over an opened template name).

## Template objects used (namespace `QGold5Mitsui`, opened selectively, not redeclared)
`e1`, `e1_zero`, `e1_add`, `e1_neg`, `norm_e1`, `e1_int`, `intervalIntegrable_finset_sum_01`,
`integral_finset_sum_01` (QGold5Torus); `distToInt`, `distToInt_nonneg`, `distToInt_le_half`,
`majorArc`, `majorCenters`, `majorUnion` (QGold5Shared); `norm_e1_sub_one_le`
(QGold5SingularIntegral). `e1_add_int`, `e1_div_eq_of_dvd_sub` are the `ZS3Mitsui` copies of
ZS3SingularLocal. In the statements below `distToInt`, `majorArc`, `majorCenters`, `majorUnion`,
`e1` are these template objects.

## Public declarations

Section 1, verbatim copies of the template (field free):
* `distToInt_le_abs_sub_int (x : ℝ) (n : ℤ) : distToInt x ≤ |x - (n : ℝ)|`
* `distToInt_add_int (x : ℝ) (n : ℤ) : distToInt (x + (n : ℝ)) = distToInt x`
* `distToInt_neg (x : ℝ) : distToInt (-x) = distToInt x`
* `distToInt_sub_le (x y : ℝ) : distToInt (x - y) ≤ distToInt x + distToInt y`
* `distToInt_le_abs (x : ℝ) : distToInt x ≤ |x|`
* `distToInt_eq_abs_of_abs_lt_half {x : ℝ} (hx : |x| < 1 / 2) : distToInt x = |x|`
* `continuous_distToInt : Continuous distToInt`
* `isClosed_majorArc (q a1 a2 : ℕ) (δ : ℝ) : IsClosed (majorArc q a1 a2 δ)`
* `measurableSet_majorArc (q a1 a2 : ℕ) (δ : ℝ) : MeasurableSet (majorArc q a1 a2 δ)`
* `measurableSet_majorUnion (Q : ℕ) (δ : ℝ) : MeasurableSet (majorUnion Q δ)`
* `majorArc_pairwiseDisjoint {Q : ℕ} {δ : ℝ} (hsep : 2 * δ * (Q : ℝ) ^ 2 < 1) :
    ∀ c1 ∈ majorCenters Q, ∀ c2 ∈ majorCenters Q, c1 ≠ c2 →
      Disjoint (majorArc c1.1 c1.2.1 c1.2.2 δ) (majorArc c2.1 c2.2.1 c2.2.2 δ)`

Section 2, verbatim copies of the template (field free):
* `integral_01_indicator_distToInt (h : ℝ → ℂ) (hcont : Continuous h)
    (hper : Function.Periodic h 1) (α : ℝ) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    ∫ t in (0 : ℝ)..1, (if distToInt (t - α) ≤ δ then h t else 0) = ∫ β in (-δ)..δ, h (α + β)`
* `integral_majorUnion_eq_sum (F : ℝ → ℝ → ℂ) (hcont : Continuous (fun p : ℝ × ℝ => F p.1 p.2))
    (hper1 : ∀ t1 t2, F (t1 + 1) t2 = F t1 t2) (hper2 : ∀ t1 t2, F t1 (t2 + 1) = F t1 t2)
    (Q : ℕ) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) (hsep : 2 * δ * (Q : ℝ) ^ 2 < 1) :
    ∫ t1 in (0 : ℝ)..1, ∫ t2 in (0 : ℝ)..1, (if (t1, t2) ∈ majorUnion Q δ then F t1 t2 else 0) =
    ∑ c ∈ majorCenters Q, ∫ β1 in (-δ)..δ, ∫ β2 in (-δ)..δ,
        F ((c.2.1 : ℝ) / (c.1 : ℝ) + β1) ((c.2.2 : ℝ) / (c.1 : ℝ) + β2)`

Section 3:
* `abel_summation_1D (a b : ℤ) (hab : a ≤ b) (f g : ℤ → ℂ) :
    ∑ k ∈ Finset.Icc a b, f k * g k = (∑ j ∈ Finset.Icc a b, f j) * g b +
      ∑ k ∈ Finset.Ico a b, (∑ j ∈ Finset.Icc a k, f j) * (g k - g (k + 1))`
  (verbatim copy, field free).
* `abel_summation_2D_bound (u0 u1 v0 v1 : ℤ) (hu : u0 ≤ u1) (hv : v0 ≤ v1)
    (F : ℤ → ℤ → ℝ) (β1 β2 E : ℝ) (hE : 0 ≤ E)
    (hS : ∀ u ∈ Finset.Icc u0 u1, ∀ v ∈ Finset.Icc v0 v1,
      |∑ u' ∈ Finset.Icc u0 u, ∑ v' ∈ Finset.Icc v0 v, F u' v'| ≤ E) :
    ‖∑ x ∈ rectBox u0 u1 v0 v1, ((F x.re x.im : ℝ) : ℂ) * e2 β1 β2 x‖ ≤
      E * (1 + ((u1 - u0 : ℤ) : ℝ) * (2 * Real.pi * |β1|)) *
          (1 + ((v1 - v0 : ℤ) : ℝ) * (2 * Real.pi * |β2|))`
  (template statement; `rectBox`, `e2` are the ZS3 ones).
* `noncoprime_lambda_sum_bound {z : ZS3} (hz : IsPrimary z) (hN : 10000 ≤ qnorm z)
    {q : ℕ} (hq : 1 ≤ q) :
    (∑ x ∈ (primeBox z).filter (fun x => ¬ IsCoprime x (q : ZS3)), qLambda x) ≤
      3 * ((8 * (q + 1) + 1 : ℕ) : ℝ) ^ 2 * ((Nat.log 2 (qnorm z) + 1 : ℕ) : ℝ) *
        Real.log (qnorm z : ℝ)`
  (template statement over `ZS3`; the PROOF differs: prime powers are parametrised by
  `qRepBall (q ^ 2)` and `toRep`, primes of either norm sign, and only `two_le_qnorm_of_prime`
  is used).

Section 4:
* `densityConst : ℝ := Real.sqrt 3 / Real.log (2 + Real.sqrt 3)`
  (CHANGED: template `Real.sqrt 5 / (2 * Real.log phi)`).
* `densityConst_pos : 0 < densityConst`
* `majorMainTerm (z : ZS3) (q a1 a2 : ℕ) (β1 β2 : ℝ) : ℂ :=
    ((densityConst : ℝ) : ℂ) * (localGaussSum q a1 a2 / (qTotientNat q : ℂ)) * boxKernel z β1 β2`
* `norm_localGaussSum_le (q a1 a2 : ℕ) : ‖localGaussSum q a1 a2‖ ≤ (qTotientNat q : ℝ)`
* `norm_majorMainTerm_le {z : ZS3} {q a1 a2 : ℕ} (hq : 1 ≤ q) (β1 β2 : ℝ) :
    ‖majorMainTerm z q a1 a2 β1 β2‖ ≤ densityConst * ((primeBox z).card : ℝ)`
* `major_arc_approx_pointwise {C_sw : ℝ} (hC_pos : 0 < C_sw) (hSW : ...)
    {z : ZS3} (hz : IsPrimary z) (hN : 10000 ≤ qnorm z)
    {q a1 a2 : ℕ} (hq1 : 1 ≤ q) (hqQ : q ≤ circleQ z)
    {β1 β2 : ℝ} (hβ1 : |β1| ≤ circleDelta z) (hβ2 : |β2| ≤ circleDelta z) :
    ‖primeExpSum z ((a1 : ℝ) / (q : ℝ) + β1) ((a2 : ℝ) / (q : ℝ) + β2) -
      majorMainTerm z q a1 a2 β1 β2‖ ≤
      3 * ((8 * (q + 1) + 1 : ℕ) : ℝ) ^ 2 * ((Nat.log 2 (qnorm z) + 1 : ℕ) : ℝ) *
        Real.log (qnorm z : ℝ) +
      (q : ℝ) ^ 2 * (C_sw * (qnorm z : ℝ) / (Real.log (qnorm z : ℝ)) ^ (200 : ℝ)) *
        (1 + (circleQ z : ℝ)) ^ 2`
  where `hSW` is the body of `BoxSiegelWalfiszProp` (ZS3Shared) instantiated at `A = 20`,
  `B = 200`, `C = C_sw`. CHANGED with respect to the template only through that hypothesis: its
  density literal is `Real.sqrt 3 / (Real.log (2 + Real.sqrt 3) * (qTotientNat q : ℝ))` and
  `boxHalfWidth` is the ZS3Torus one (`sqrt (qnorm z) / 100`).

Section 5:
* `major_arcs_lower_bound (hSW : BoxSiegelWalfiszProp) :
    ∃ c_maj : ℝ, 0 < c_maj ∧ ∃ N_maj : ℕ, 10000 ≤ N_maj ∧
      ∀ z : ZS3, IsPrimary z → (z.re + z.im) % 2 ≠ 0 → N_maj ≤ qnorm z →
        c_maj * (qnorm z : ℝ) ^ 2 ≤
          (∫ t1 in (0 : ℝ)..1, ∫ t2 in (0 : ℝ)..1,
            if (t1, t2) ∈ majorUnion (circleQ z) (circleDelta z) then
              (primeExpSum z t1 t2) ^ 3 * e2 (-t1) (-t2) z
            else 0).re`
  CHANGED: the parity hypothesis `(z.re + z.im) % 2 ≠ 0` is inserted before the size hypothesis
  (the singular series vanishes in the limit for even `z.re + z.im`). Internal constants:
  `c_maj = densityConst ^ 3 * (1 / 5) * (1 / (64 * 200 ^ 4)) / 2`
  (template `densityConst ^ 3 * (1 / 10) * (1 / (64 * 80 ^ 4)) / 2`), `N_maj ≥ 160000`
  (template 40000), `circleQ z ≥ 1600` (template 400).

Non-public helpers (same names as in the template): `distToInt_rat_diff_ge`,
`intervalIntegrable_indicator_distToInt`, `eventually_log_pow_le_mul_sqrt`,
`eventually_const_le_log_pow`, `card_majorCenters_le`, `norm_primeExpSum_le`,
`norm_sub_integral2D_le`, `major_arc_cubing_error` (the last with `hN160k : 160000 ≤ qnorm z` in
place of the template's `40000 ≤ qnorm z`).
-/

namespace ZS3Mitsui

open scoped BigOperators Classical
open Complex Real MeasureTheory
open QGold5Mitsui (e1 e1_zero e1_add e1_neg norm_e1 e1_int intervalIntegrable_finset_sum_01
  integral_finset_sum_01 distToInt distToInt_nonneg distToInt_le_half majorArc majorCenters
  majorUnion norm_e1_sub_one_le)

/-! ### Section 1: Geometry, measurability, and pairwise disjointness of major arcs -/

lemma distToInt_le_abs_sub_int (x : ℝ) (n : ℤ) : distToInt x ≤ |x - (n : ℝ)| := by
  unfold distToInt
  by_cases h : n = round x
  · rw [h]
  · have hdiff : (1 : ℝ) ≤ |(n : ℝ) - (round x : ℝ)| := by
      have h1 : (1 : ℤ) ≤ |n - round x| := by
        have := abs_pos.mpr (sub_ne_zero.mpr h); omega
      exact_mod_cast h1
    have htri : |(n : ℝ) - (round x : ℝ)| ≤ |x - (n : ℝ)| + |x - (round x : ℝ)| := by
      calc |(n : ℝ) - (round x : ℝ)|
          = |(x - (round x : ℝ)) - (x - (n : ℝ))| := by ring_nf
        _ ≤ |x - (round x : ℝ)| + |x - (n : ℝ)| := abs_sub _ _
        _ = |x - (n : ℝ)| + |x - (round x : ℝ)| := add_comm _ _
    have hhalf := abs_sub_round x
    linarith

lemma distToInt_add_int (x : ℝ) (n : ℤ) : distToInt (x + (n : ℝ)) = distToInt x := by
  apply le_antisymm
  · calc distToInt (x + (n : ℝ)) ≤ |x + (n : ℝ) - ((round x + n : ℤ) : ℝ)| :=
          distToInt_le_abs_sub_int _ _
      _ = |x - (round x : ℝ)| := by push_cast; ring_nf
      _ = distToInt x := rfl
  · calc distToInt x ≤ |x - ((round (x + (n : ℝ)) - n : ℤ) : ℝ)| :=
          distToInt_le_abs_sub_int _ _
      _ = |(x + (n : ℝ)) - (round (x + (n : ℝ)) : ℝ)| := by push_cast; ring_nf
      _ = distToInt (x + (n : ℝ)) := rfl

lemma distToInt_neg (x : ℝ) : distToInt (-x) = distToInt x := by
  apply le_antisymm
  · calc distToInt (-x) ≤ |-x - ((-round x : ℤ) : ℝ)| := distToInt_le_abs_sub_int _ _
      _ = |-(x - (round x : ℝ))| := by push_cast; ring_nf
      _ = |x - (round x : ℝ)| := abs_neg _
      _ = distToInt x := rfl
  · calc distToInt x ≤ |x - ((-round (-x) : ℤ) : ℝ)| := distToInt_le_abs_sub_int _ _
      _ = |-((-x) - (round (-x) : ℝ))| := by push_cast; ring_nf
      _ = |(-x) - (round (-x) : ℝ)| := abs_neg _
      _ = distToInt (-x) := rfl

lemma distToInt_sub_le (x y : ℝ) : distToInt (x - y) ≤ distToInt x + distToInt y := by
  calc distToInt (x - y) ≤ |(x - y) - ((round x - round y : ℤ) : ℝ)| :=
        distToInt_le_abs_sub_int _ _
    _ = |(x - (round x : ℝ)) - (y - (round y : ℝ))| := by push_cast; ring_nf
    _ ≤ |x - (round x : ℝ)| + |y - (round y : ℝ)| := abs_sub _ _
    _ = distToInt x + distToInt y := rfl

lemma distToInt_le_abs (x : ℝ) : distToInt x ≤ |x| := by
  simpa using distToInt_le_abs_sub_int x 0

lemma distToInt_eq_abs_of_abs_lt_half {x : ℝ} (hx : |x| < 1 / 2) : distToInt x = |x| := by
  apply le_antisymm (distToInt_le_abs x)
  unfold distToInt
  by_cases h0 : round x = 0
  · simp [h0]
  · exfalso
    have hge1 : (1 : ℝ) ≤ |(round x : ℝ)| := by
      have : (1 : ℤ) ≤ |round x| := by
        have := abs_pos.mpr h0; omega
      exact_mod_cast this
    have htri : |(round x : ℝ)| ≤ |x| + |x - (round x : ℝ)| := by
      calc |(round x : ℝ)| = |x - (x - (round x : ℝ))| := by ring_nf
        _ ≤ |x| + |x - (round x : ℝ)| := abs_sub _ _
    linarith [abs_sub_round x]

lemma continuous_distToInt : Continuous distToInt := by
  refine LipschitzWith.continuous (K := 1) fun x y => ?_
  rw [ENNReal.coe_one, one_mul, edist_dist, edist_dist]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [Real.dist_eq, Real.dist_eq, abs_le]
  have h1 : distToInt x ≤ distToInt y + distToInt (x - y) := by
    have := distToInt_sub_le (y + (x - y)) y
    have hadd : y + (x - y) - y = x - y := by ring
    have h2 := distToInt_sub_le x (- (y - x))
    have h3 : distToInt (x - (x - y)) = distToInt y := by ring_nf
    have h4 := distToInt_sub_le x y
    -- Direct triangle inequality: x = y - (y - x)
    have h5 := distToInt_sub_le y (y - x)
    rw [show y - (y - x) = x by ring, show distToInt (y - x) = distToInt (x - y) by
      rw [← distToInt_neg (x - y)]; congr 1; ring] at h5
    exact h5
  have h2 : distToInt y ≤ distToInt x + distToInt (x - y) := by
    have h5 := distToInt_sub_le x (x - y)
    rwa [show x - (x - y) = y by ring] at h5
  have hle := distToInt_le_abs (x - y)
  constructor <;> linarith

lemma isClosed_majorArc (q a1 a2 : ℕ) (δ : ℝ) : IsClosed (majorArc q a1 a2 δ) := by
  have heq : majorArc q a1 a2 δ =
      { p : ℝ × ℝ | 0 ≤ p.1 } ∩ { p : ℝ × ℝ | p.1 ≤ 1 } ∩
      { p : ℝ × ℝ | 0 ≤ p.2 } ∩ { p : ℝ × ℝ | p.2 ≤ 1 } ∩
      { p : ℝ × ℝ | distToInt (p.1 - (a1 : ℝ) / (q : ℝ)) ≤ δ } ∩
      { p : ℝ × ℝ | distToInt (p.2 - (a2 : ℝ) / (q : ℝ)) ≤ δ } := by
    ext p; simp only [majorArc, Set.mem_setOf_eq, Set.mem_inter_iff]; tauto
  rw [heq]
  refine (((((isClosed_le continuous_const continuous_fst).inter
    (isClosed_le continuous_fst continuous_const)).inter
    (isClosed_le continuous_const continuous_snd)).inter
    (isClosed_le continuous_snd continuous_const)).inter
    (isClosed_le (continuous_distToInt.comp (continuous_fst.sub continuous_const)) continuous_const)).inter
    (isClosed_le (continuous_distToInt.comp (continuous_snd.sub continuous_const)) continuous_const)

lemma measurableSet_majorArc (q a1 a2 : ℕ) (δ : ℝ) : MeasurableSet (majorArc q a1 a2 δ) :=
  (isClosed_majorArc q a1 a2 δ).measurableSet

lemma measurableSet_majorUnion (Q : ℕ) (δ : ℝ) : MeasurableSet (majorUnion Q δ) :=
  Finset.measurableSet_biUnion _ fun c _ => measurableSet_majorArc c.1 c.2.1 c.2.2 δ

private lemma distToInt_rat_diff_ge {q1 q2 a1 a2 : ℕ} (hq1 : 1 ≤ q1) (hq2 : 1 ≤ q2)
    (ha1 : a1 < q1) (ha2 : a2 < q2) (hne : a1 * q2 ≠ a2 * q1) :
    1 / ((q1 : ℝ) * (q2 : ℝ)) ≤ distToInt ((a1 : ℝ) / (q1 : ℝ) - (a2 : ℝ) / (q2 : ℝ)) := by
  unfold distToInt
  set m : ℤ := round ((a1 : ℝ) / (q1 : ℝ) - (a2 : ℝ) / (q2 : ℝ))
  set num : ℤ := (a1 : ℤ) * (q2 : ℤ) - (a2 : ℤ) * (q1 : ℤ) - m * ((q1 : ℤ) * (q2 : ℤ))
  have hnum_ne : num ≠ 0 := by
    intro h0
    have hlt1 : (a1 : ℤ) * (q2 : ℤ) < (q1 : ℤ) * (q2 : ℤ) := by nlinarith
    have hlt2 : (a2 : ℤ) * (q1 : ℤ) < (q1 : ℤ) * (q2 : ℤ) := by nlinarith
    have hbd1 : -((q1 : ℤ) * (q2 : ℤ)) < (a1 : ℤ) * (q2 : ℤ) - (a2 : ℤ) * (q1 : ℤ) := by nlinarith
    have hbd2 : (a1 : ℤ) * (q2 : ℤ) - (a2 : ℤ) * (q1 : ℤ) < (q1 : ℤ) * (q2 : ℤ) := by nlinarith
    have hmq : (a1 : ℤ) * (q2 : ℤ) - (a2 : ℤ) * (q1 : ℤ) = m * ((q1 : ℤ) * (q2 : ℤ)) := by
      dsimp [num] at h0; linarith
    have hm0 : m = 0 := by
      have hqp : (0 : ℤ) < (q1 : ℤ) * (q2 : ℤ) := by positivity
      by_contra hmn
      rcases lt_or_gt_of_ne hmn with hlt | hgt
      · have : m ≤ -1 := by omega
        nlinarith
      · have : 1 ≤ m := by omega
        nlinarith
    rw [hm0, zero_mul] at hmq
    have heqZ : (a1 : ℤ) * (q2 : ℤ) = (a2 : ℤ) * (q1 : ℤ) := by linarith
    have heqN : a1 * q2 = a2 * q1 := by exact_mod_cast heqZ
    exact hne heqN
  have hnum_ge : (1 : ℝ) ≤ |(num : ℝ)| := by
    have : (1 : ℤ) ≤ |num| := by
      have := abs_pos.mpr hnum_ne; omega
    exact_mod_cast this
  have hq1R : (q1 : ℝ) ≠ 0 := by positivity
  have hq2R : (q2 : ℝ) ≠ 0 := by positivity
  have hrew : (a1 : ℝ) / (q1 : ℝ) - (a2 : ℝ) / (q2 : ℝ) - (m : ℝ) =
      (num : ℝ) / ((q1 : ℝ) * (q2 : ℝ)) := by
    dsimp [num]; push_cast; field_simp [hq1R, hq2R]
  rw [hrew, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (q1 : ℝ) * (q2 : ℝ))]
  exact div_le_div_of_nonneg_right hnum_ge (by positivity)

lemma majorArc_pairwiseDisjoint {Q : ℕ} {δ : ℝ} (hsep : 2 * δ * (Q : ℝ) ^ 2 < 1) :
    ∀ c1 ∈ majorCenters Q, ∀ c2 ∈ majorCenters Q, c1 ≠ c2 →
      Disjoint (majorArc c1.1 c1.2.1 c1.2.2 δ) (majorArc c2.1 c2.2.1 c2.2.2 δ) := by
  intro c1 hc1 c2 hc2 hne
  rw [Set.disjoint_left]
  intro p hp1 hp2
  simp only [majorCenters, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
    Finset.mem_range] at hc1 hc2
  rcases hc1 with ⟨⟨⟨hq1_1, hq1_Q⟩, _⟩, ha1_lt, hb1_lt, hg1⟩
  rcases hc2 with ⟨⟨⟨hq2_1, hq2_Q⟩, _⟩, ha2_lt, hb2_lt, hg2⟩
  rcases hp1 with ⟨_, _, _, _, hd1a, hd1b⟩
  rcases hp2 with ⟨_, _, _, _, hd2a, hd2b⟩
  have hdiff_ne : c1.2.1 * c2.1 ≠ c2.2.1 * c1.1 ∨ c1.2.2 * c2.1 ≠ c2.2.2 * c1.1 := by
    by_contra hall
    push Not at hall
    rcases hall with ⟨heq1, heq2⟩
    have hdvd_q1 : c1.1 ∣ c2.1 := by
      have h1 : c1.1 ∣ c1.2.1 * c2.1 := ⟨c2.2.1, by linarith⟩
      have h2 : c1.1 ∣ c1.2.2 * c2.1 := ⟨c2.2.2, by linarith⟩
      have h3 : c1.1 ∣ Nat.gcd (c1.2.1 * c2.1) (c1.2.2 * c2.1) := Nat.dvd_gcd h1 h2
      rw [Nat.gcd_mul_right] at h3
      have hcop : Nat.Coprime c1.1 (Nat.gcd c1.2.1 c1.2.2) := by
        rw [Nat.Coprime, Nat.gcd_comm]; exact hg1
      exact hcop.dvd_of_dvd_mul_left h3
    have hdvd_q2 : c2.1 ∣ c1.1 := by
      have h1 : c2.1 ∣ c2.2.1 * c1.1 := ⟨c1.2.1, by linarith⟩
      have h2 : c2.1 ∣ c2.2.2 * c1.1 := ⟨c1.2.2, by linarith⟩
      have h3 : c2.1 ∣ Nat.gcd (c2.2.1 * c1.1) (c2.2.2 * c1.1) := Nat.dvd_gcd h1 h2
      rw [Nat.gcd_mul_right] at h3
      have hcop : Nat.Coprime c2.1 (Nat.gcd c2.2.1 c2.2.2) := by
        rw [Nat.Coprime, Nat.gcd_comm]; exact hg2
      exact hcop.dvd_of_dvd_mul_left h3
    have hq_eq : c1.1 = c2.1 := Nat.dvd_antisymm hdvd_q1 hdvd_q2
    rw [hq_eq] at heq1 heq2
    have ha_eq : c1.2.1 = c2.2.1 := Nat.eq_of_mul_eq_mul_right (by omega) heq1
    have hb_eq : c1.2.2 = c2.2.2 := Nat.eq_of_mul_eq_mul_right (by omega) heq2
    apply hne
    cases c1 with | mk q1 r1 =>
    cases r1 with | mk a1 b1 =>
    cases c2 with | mk q2 r2 =>
    cases r2 with | mk a2 b2 =>
    dsimp at hq_eq ha_eq hb_eq
    subst hq_eq; subst ha_eq; subst hb_eq; rfl
  have hq_prod_le : (c1.1 : ℝ) * (c2.1 : ℝ) ≤ (Q : ℝ) ^ 2 := by
    have h1 : (c1.1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hq1_Q
    have h2 : (c2.1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hq2_Q
    rw [sq]; exact mul_le_mul h1 h2 (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
  have h1_lt : 2 * δ < 1 / ((c1.1 : ℝ) * (c2.1 : ℝ)) := by
    have hstep1 : 2 * δ < 1 / (Q : ℝ) ^ 2 := by
      rw [lt_div_iff₀ (pow_pos hQ_pos 2)]; exact hsep
    have hstep2 : 1 / (Q : ℝ) ^ 2 ≤ 1 / ((c1.1 : ℝ) * (c2.1 : ℝ)) :=
      one_div_le_one_div_of_le (by positivity) hq_prod_le
    linarith
  rcases hdiff_ne with h1 | h2
  · have hlow := distToInt_rat_diff_ge hq1_1 hq2_1 ha1_lt ha2_lt h1
    have hup : distToInt ((c1.2.1 : ℝ) / (c1.1 : ℝ) - (c2.2.1 : ℝ) / (c2.1 : ℝ)) ≤ 2 * δ := by
      have htri := distToInt_sub_le (p.1 - (c2.2.1 : ℝ) / (c2.1 : ℝ)) (p.1 - (c1.2.1 : ℝ) / (c1.1 : ℝ))
      have heq : (p.1 - (c2.2.1 : ℝ) / (c2.1 : ℝ)) - (p.1 - (c1.2.1 : ℝ) / (c1.1 : ℝ)) =
          (c1.2.1 : ℝ) / (c1.1 : ℝ) - (c2.2.1 : ℝ) / (c2.1 : ℝ) := by ring
      rw [heq] at htri; linarith
    linarith
  · have hlow := distToInt_rat_diff_ge hq1_1 hq2_1 hb1_lt hb2_lt h2
    have hup : distToInt ((c1.2.2 : ℝ) / (c1.1 : ℝ) - (c2.2.2 : ℝ) / (c2.1 : ℝ)) ≤ 2 * δ := by
      have htri := distToInt_sub_le (p.2 - (c2.2.2 : ℝ) / (c2.1 : ℝ)) (p.2 - (c1.2.2 : ℝ) / (c1.1 : ℝ))
      have heq : (p.2 - (c2.2.2 : ℝ) / (c2.1 : ℝ)) - (p.2 - (c1.2.2 : ℝ) / (c1.1 : ℝ)) =
          (c1.2.2 : ℝ) / (c1.1 : ℝ) - (c2.2.2 : ℝ) / (c2.1 : ℝ) := by ring
      rw [heq] at htri; linarith
    linarith

/-! ### Section 2: Major-arc integral change of variables to `[-δ, δ]^2` -/

private lemma intervalIntegrable_indicator_distToInt (h : ℝ → ℂ) (hcont : Continuous h)
    (α δ a b : ℝ) :
    IntervalIntegrable (fun t => if distToInt (t - α) ≤ δ then h t else 0) volume a b := by
  have heq : (fun t => if distToInt (t - α) ≤ δ then h t else 0) =
      Set.indicator {t : ℝ | distToInt (t - α) ≤ δ} h := by
    ext t; simp [Set.indicator]
  rw [heq]
  have hmeas : MeasurableSet {t : ℝ | distToInt (t - α) ≤ δ} :=
    (isClosed_le (continuous_distToInt.comp (continuous_id.sub continuous_const))
      continuous_const).measurableSet
  have hint := (hcont.intervalIntegrable (μ := volume) a b)
  exact ⟨hint.1.indicator hmeas, hint.2.indicator hmeas⟩

lemma integral_01_indicator_distToInt (h : ℝ → ℂ) (hcont : Continuous h)
    (hper : Function.Periodic h 1) (α : ℝ) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    ∫ t in (0 : ℝ)..1, (if distToInt (t - α) ≤ δ then h t else 0) =
      ∫ β in (-δ)..δ, h (α + β) := by
  let g : ℝ → ℂ := fun t => if distToInt (t - α) ≤ δ then h t else 0
  have hg_per : Function.Periodic g 1 := by
    intro t
    dsimp [g]
    have h1 : distToInt (t + 1 - α) = distToInt (t - α) := by
      have : t + 1 - α = (t - α) + ((1 : ℤ) : ℝ) := by push_cast; ring
      rw [this, distToInt_add_int]
    rw [h1, hper t]
  have hshift : ∫ t in (0 : ℝ)..1, g t = ∫ t in (α - 1 / 2)..(α + 1 / 2), g t := by
    have h1 := hg_per.intervalIntegral_add_eq 0 (α - 1 / 2)
    have h2 : (0 : ℝ) + 1 = 1 := by norm_num
    have h3 : α - 1 / 2 + 1 = α + 1 / 2 := by ring
    rw [h2, h3] at h1
    exact h1
  have hcomp : ∫ t in (α - 1 / 2)..(α + 1 / 2), g t = ∫ β in (-(1 / 2 : ℝ))..(1 / 2), g (α + β) := by
    have h1 := intervalIntegral.integral_comp_add_left g α (a := -(1 / 2 : ℝ)) (b := 1 / 2)
    have ha : α + -(1 / 2 : ℝ) = α - 1 / 2 := by ring
    rw [ha] at h1
    exact h1.symm
  rw [hshift, hcomp]
  have hgi : ∀ a b : ℝ, IntervalIntegrable (fun β => g (α + β)) volume a b := by
    intro a b
    have hrew : (fun β => g (α + β)) = fun β => if distToInt (β - 0) ≤ δ then h (α + β) else 0 := by
      ext β; dsimp [g]; simp [add_sub_cancel_left]
    rw [hrew]
    exact intervalIntegrable_indicator_distToInt (fun β => h (α + β))
      (hcont.comp (continuous_const.add continuous_id)) 0 δ a b
  have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
    (hgi (-(1 / 2)) (-δ)) (hgi (-δ) δ)
  have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
    (hgi (-(1 / 2)) δ) (hgi δ (1 / 2))
  have hleft : ∫ β in (-(1 / 2 : ℝ))..(-δ), g (α + β) = 0 := by
    have hle : -(1 / 2 : ℝ) ≤ -δ := by linarith
    trans ∫ _β in (-(1 / 2 : ℝ))..(-δ), (0 : ℂ)
    · refine intervalIntegral.integral_congr_ae ?_
      have hne : ∀ᵐ β : ℝ ∂volume, β ≠ -δ := by
        rw [ae_iff]; simp
      filter_upwards [hne] with β hβ_ne hβ_mem
      rw [Set.uIoc_of_le hle] at hβ_mem
      have hlt : |β| < 1 / 2 := by rw [abs_lt]; constructor <;> linarith [hβ_mem.1, hβ_mem.2]
      have hgt : δ < |β| := by
        have hlt_neg : β < -δ := lt_of_le_of_ne hβ_mem.2 hβ_ne
        rw [abs_of_neg (by linarith)]; linarith
      dsimp [g]
      rw [add_sub_cancel_left, distToInt_eq_abs_of_abs_lt_half hlt, ite_eq_right_iff]
      intro hle'; linarith
    · simp
  have hright : ∫ β in δ..(1 / 2 : ℝ), g (α + β) = 0 := by
    have hle : δ ≤ 1 / 2 := hδ1.le
    trans ∫ _β in δ..(1 / 2 : ℝ), (0 : ℂ)
    · refine intervalIntegral.integral_congr_ae ?_
      have hne : ∀ᵐ β : ℝ ∂volume, β ≠ 1 / 2 := by
        rw [ae_iff]; simp
      filter_upwards [hne] with β hβ_ne hβ_mem
      rw [Set.uIoc_of_le hle] at hβ_mem
      have hlt : |β| < 1 / 2 := by
        have h1 : β < 1 / 2 := lt_of_le_of_ne hβ_mem.2 hβ_ne
        rw [abs_lt]; constructor <;> linarith [hβ_mem.1]
      have hgt : δ < |β| := by
        rw [abs_of_pos (lt_trans hδ0 hβ_mem.1)]; exact hβ_mem.1
      dsimp [g]
      rw [add_sub_cancel_left, distToInt_eq_abs_of_abs_lt_half hlt, ite_eq_right_iff]
      intro hle'; linarith
    · simp
  have hmid : ∫ β in (-δ)..δ, g (α + β) = ∫ β in (-δ)..δ, h (α + β) := by
    refine intervalIntegral.integral_congr fun β hβ => ?_
    rw [Set.uIcc_of_le (by linarith)] at hβ
    have habs : |β| ≤ δ := abs_le.mpr hβ
    have hlt : |β| < 1 / 2 := lt_of_le_of_lt habs hδ1
    dsimp [g]
    rw [add_sub_cancel_left, distToInt_eq_abs_of_abs_lt_half hlt, if_pos habs]
  rw [← hsplit2, ← hsplit1, hleft, hright, hmid]
  ring

lemma integral_majorUnion_eq_sum (F : ℝ → ℝ → ℂ)
    (hcont : Continuous (fun p : ℝ × ℝ => F p.1 p.2))
    (hper1 : ∀ t1 t2, F (t1 + 1) t2 = F t1 t2)
    (hper2 : ∀ t1 t2, F t1 (t2 + 1) = F t1 t2)
    (Q : ℕ) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) (hsep : 2 * δ * (Q : ℝ) ^ 2 < 1) :
    ∫ t1 in (0 : ℝ)..1, ∫ t2 in (0 : ℝ)..1,
      (if (t1, t2) ∈ majorUnion Q δ then F t1 t2 else 0) =
    ∑ c ∈ majorCenters Q,
      ∫ β1 in (-δ)..δ, ∫ β2 in (-δ)..δ,
        F ((c.2.1 : ℝ) / (c.1 : ℝ) + β1) ((c.2.2 : ℝ) / (c.1 : ℝ) + β2) := by
  have hdisj := majorArc_pairwiseDisjoint hsep
  -- Rewrite indicator of majorUnion as sum of indicators of majorArc
  have hpoint : ∀ t1 t2 : ℝ,
      (if (t1, t2) ∈ majorUnion Q δ then F t1 t2 else 0) =
      ∑ c ∈ majorCenters Q, if (t1, t2) ∈ majorArc c.1 c.2.1 c.2.2 δ then F t1 t2 else 0 := by
    intro t1 t2
    by_cases hmem : (t1, t2) ∈ majorUnion Q δ
    · rw [if_pos hmem]
      rcases Set.mem_iUnion₂.mp hmem with ⟨c0, hc0, hp0⟩
      rw [Finset.sum_eq_single c0]
      · exact (if_pos hp0).symm
      · intro c hc hne
        have hnot : (t1, t2) ∉ majorArc c.1 c.2.1 c.2.2 δ :=
          fun hp => Set.disjoint_left.mp (hdisj c0 hc0 c hc hne.symm) hp0 hp
        exact if_neg hnot
      · intro hnot; exact absurd hc0 hnot
    · rw [if_neg hmem]
      symm
      refine Finset.sum_eq_zero fun c hc => ?_
      have hnot : (t1, t2) ∉ majorArc c.1 c.2.1 c.2.2 δ :=
        fun hp => hmem (Set.mem_iUnion₂.mpr ⟨c, hc, hp⟩)
      exact if_neg hnot
  -- Helper: on [0,1]^2, membership in majorArc separates into 1D distToInt conditions
  have harc_int2 : ∀ c : ℕ × ℕ × ℕ, ∀ t1 ∈ Set.Icc (0 : ℝ) 1,
      IntervalIntegrable (fun t2 => if (t1, t2) ∈ majorArc c.1 c.2.1 c.2.2 δ then F t1 t2 else 0)
        volume 0 1 ∧
      (∫ t2 in (0 : ℝ)..1, if (t1, t2) ∈ majorArc c.1 c.2.1 c.2.2 δ then F t1 t2 else 0) =
        if distToInt (t1 - (c.2.1 : ℝ) / (c.1 : ℝ)) ≤ δ then
          ∫ β2 in (-δ)..δ, F t1 ((c.2.2 : ℝ) / (c.1 : ℝ) + β2)
        else 0 := by
    intro c t1 ht1
    have hcont2 : Continuous (fun t2 : ℝ => F t1 t2) :=
      hcont.comp (continuous_const.prodMk continuous_id)
    have hcongr : ∀ t2 ∈ Set.uIcc (0 : ℝ) 1,
        (if (t1, t2) ∈ majorArc c.1 c.2.1 c.2.2 δ then F t1 t2 else 0) =
        (if distToInt (t1 - (c.2.1 : ℝ) / (c.1 : ℝ)) ≤ δ then
          if distToInt (t2 - (c.2.2 : ℝ) / (c.1 : ℝ)) ≤ δ then F t1 t2 else 0
        else 0) := by
      intro t2 ht2
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht2
      simp only [majorArc, Set.mem_setOf_eq, ht1.1, ht1.2, ht2.1, ht2.2, true_and]
      by_cases h1 : distToInt (t1 - (c.2.1 : ℝ) / (c.1 : ℝ)) ≤ δ <;> simp [h1]
    have hint_rhs : IntervalIntegrable (fun t2 =>
        if distToInt (t1 - (c.2.1 : ℝ) / (c.1 : ℝ)) ≤ δ then
          if distToInt (t2 - (c.2.2 : ℝ) / (c.1 : ℝ)) ≤ δ then F t1 t2 else 0
        else 0) volume 0 1 := by
      by_cases h1 : distToInt (t1 - (c.2.1 : ℝ) / (c.1 : ℝ)) ≤ δ
      · simp only [h1, ↓reduceIte]
        exact intervalIntegrable_indicator_distToInt (fun t2 => F t1 t2) hcont2 _ δ 0 1
      · simp only [h1, ↓reduceIte]; exact intervalIntegrable_const
    constructor
    · refine hint_rhs.congr ?_
      intro t2 ht2
      exact (hcongr t2 (Set.uIoc_subset_uIcc ht2)).symm
    · rw [intervalIntegral.integral_congr hcongr]
      by_cases h1 : distToInt (t1 - (c.2.1 : ℝ) / (c.1 : ℝ)) ≤ δ
      · simp only [h1, ↓reduceIte]
        exact integral_01_indicator_distToInt (fun t2 => F t1 t2) hcont2 (fun t2 => hper2 t1 t2) _ hδ0 hδ1
      · simp [h1]
  have hcont_inner : ∀ c : ℕ × ℕ × ℕ,
      Continuous (fun t1 : ℝ => ∫ β2 in (-δ)..δ, F t1 ((c.2.2 : ℝ) / (c.1 : ℝ) + β2)) := by
    intro c
    have hcomp : Continuous (fun p : ℝ × ℝ => F p.1 ((c.2.2 : ℝ) / (c.1 : ℝ) + p.2)) :=
      hcont.comp (continuous_fst.prodMk (continuous_const.add continuous_snd))
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcomp (-δ) δ
  -- Swap sums and integrals
  simp_rw [hpoint]
  have hinner_eq : ∀ t1 ∈ Set.uIcc (0 : ℝ) 1,
      (∫ t2 in (0 : ℝ)..1, ∑ c ∈ majorCenters Q,
        if (t1, t2) ∈ majorArc c.1 c.2.1 c.2.2 δ then F t1 t2 else 0) =
      ∑ c ∈ majorCenters Q,
        if distToInt (t1 - (c.2.1 : ℝ) / (c.1 : ℝ)) ≤ δ then
          ∫ β2 in (-δ)..δ, F t1 ((c.2.2 : ℝ) / (c.1 : ℝ) + β2)
        else 0 := by
    intro t1 ht1
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht1
    rw [integral_finset_sum_01 _ _ fun c _ => (harc_int2 c t1 ht1).1]
    exact Finset.sum_congr rfl fun c _ => (harc_int2 c t1 ht1).2
  rw [intervalIntegral.integral_congr hinner_eq]
  rw [integral_finset_sum_01]
  · refine Finset.sum_congr rfl fun c _ => ?_
    refine integral_01_indicator_distToInt _ (hcont_inner c) ?_ _ hδ0 hδ1
    intro t1
    refine intervalIntegral.integral_congr fun β2 _ => hper1 t1 _
  · intro c _
    exact intervalIntegrable_indicator_distToInt _ (hcont_inner c) _ δ 0 1

/-! ### Section 3: 1D and 2D Abel summation & non-coprime error bound -/

lemma abel_summation_1D (a b : ℤ) (hab : a ≤ b) (f g : ℤ → ℂ) :
    ∑ k ∈ Finset.Icc a b, f k * g k =
      (∑ j ∈ Finset.Icc a b, f j) * g b +
      ∑ k ∈ Finset.Ico a b, (∑ j ∈ Finset.Icc a k, f j) * (g k - g (k + 1)) := by
  have hgen : ∀ n : ℕ,
      ∑ k ∈ Finset.Icc a (a + (n : ℤ)), f k * g k =
        (∑ j ∈ Finset.Icc a (a + (n : ℤ)), f j) * g (a + (n : ℤ)) +
        ∑ k ∈ Finset.Ico a (a + (n : ℤ)), (∑ j ∈ Finset.Icc a k, f j) * (g k - g (k + 1)) := by
    intro n
    induction n with
    | zero => simp
    | succ m ih =>
      have hIcc1 : Finset.Icc a (a + ((m + 1 : ℕ) : ℤ)) =
          insert (a + ((m + 1 : ℕ) : ℤ)) (Finset.Icc a (a + (m : ℤ))) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hIco1 : Finset.Ico a (a + ((m + 1 : ℕ) : ℤ)) =
          insert (a + (m : ℤ)) (Finset.Ico a (a + (m : ℤ))) := by
        ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      have hnot1 : a + ((m + 1 : ℕ) : ℤ) ∉ Finset.Icc a (a + (m : ℤ)) := by simp
      have hnot2 : a + (m : ℤ) ∉ Finset.Ico a (a + (m : ℤ)) := by simp
      rw [hIcc1, Finset.sum_insert hnot1, Finset.sum_insert hnot1, hIco1, Finset.sum_insert hnot2, ih]
      have hsucc : a + (m : ℤ) + 1 = a + ((m + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [hsucc]
      ring
  have hb : a + ((b - a).toNat : ℤ) = b := by omega
  have h := hgen (b - a).toNat
  rwa [hb] at h

lemma abel_summation_2D_bound (u0 u1 v0 v1 : ℤ) (hu : u0 ≤ u1) (hv : v0 ≤ v1)
    (F : ℤ → ℤ → ℝ) (β1 β2 E : ℝ) (hE : 0 ≤ E)
    (hS : ∀ u ∈ Finset.Icc u0 u1, ∀ v ∈ Finset.Icc v0 v1,
      |∑ u' ∈ Finset.Icc u0 u, ∑ v' ∈ Finset.Icc v0 v, F u' v'| ≤ E) :
    ‖∑ x ∈ rectBox u0 u1 v0 v1, ((F x.re x.im : ℝ) : ℂ) * e2 β1 β2 x‖ ≤
      E * (1 + ((u1 - u0 : ℤ) : ℝ) * (2 * Real.pi * |β1|)) *
          (1 + ((v1 - v0 : ℤ) : ℝ) * (2 * Real.pi * |β2|)) := by
  have hsum_rect :
      ∑ x ∈ rectBox u0 u1 v0 v1, ((F x.re x.im : ℝ) : ℂ) * e2 β1 β2 x =
      ∑ u ∈ Finset.Icc u0 u1,
        (∑ v ∈ Finset.Icc v0 v1, ((F u v : ℝ) : ℂ) * e1 (β2 * (v : ℝ))) * e1 (β1 * (u : ℝ)) := by
    unfold rectBox
    rw [Finset.sum_image]
    · rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun v _ => ?_
      unfold e2; rw [e1_add]; ring
    · intro p1 _ p2 _ h
      exact Prod.ext (congrArg Zsqrtd.re h) (congrArg Zsqrtd.im h)
  rw [hsum_rect]
  let R : ℤ → ℂ := fun u => ∑ v ∈ Finset.Icc v0 v1, ((F u v : ℝ) : ℂ) * e1 (β2 * (v : ℝ))
  have hR_partial : ∀ u ∈ Finset.Icc u0 u1,
      ‖∑ u' ∈ Finset.Icc u0 u, R u'‖ ≤
        E * (1 + ((v1 - v0 : ℤ) : ℝ) * (2 * Real.pi * |β2|)) := by
    intro u hu_mem
    have hswap : ∑ u' ∈ Finset.Icc u0 u, R u' =
        ∑ v ∈ Finset.Icc v0 v1,
          (∑ u' ∈ Finset.Icc u0 u, ((F u' v : ℝ) : ℂ)) * e1 (β2 * (v : ℝ)) := by
      dsimp [R]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => (Finset.sum_mul _ _ _).symm
    rw [hswap, abel_summation_1D v0 v1 hv]
    have hnorm_S : ∀ v ∈ Finset.Icc v0 v1,
        ‖∑ j ∈ Finset.Icc v0 v, ∑ u' ∈ Finset.Icc u0 u, ((F u' j : ℝ) : ℂ)‖ ≤ E := by
      intro v hv_mem
      rw [Finset.sum_comm]
      have hcast : (∑ u' ∈ Finset.Icc u0 u, ∑ j ∈ Finset.Icc v0 v, ((F u' j : ℝ) : ℂ)) =
          ((∑ u' ∈ Finset.Icc u0 u, ∑ j ∈ Finset.Icc v0 v, F u' j : ℝ) : ℂ) := by
        push_cast; rfl
      rw [hcast, Complex.norm_real, Real.norm_eq_abs]
      exact hS u hu_mem v hv_mem
    have hdiff_e1 : ∀ k : ℤ, ‖e1 (β2 * (k : ℝ)) - e1 (β2 * ((k + 1 : ℤ) : ℝ))‖ ≤ 2 * Real.pi * |β2| := by
      intro k
      have hfac : e1 (β2 * (k : ℝ)) - e1 (β2 * ((k + 1 : ℤ) : ℝ)) =
          -(e1 (β2 * (k : ℝ)) * (e1 β2 - 1)) := by
        have h1 : β2 * ((k + 1 : ℤ) : ℝ) = β2 * (k : ℝ) + β2 := by push_cast; ring
        rw [h1, e1_add]; ring
      rw [hfac, norm_neg, norm_mul, norm_e1, one_mul]
      exact norm_e1_sub_one_le β2
    have hcard_v : ((Finset.Ico v0 v1).card : ℝ) = ((v1 - v0 : ℤ) : ℝ) := by
      rw [Int.card_Ico]; exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ v1 - v0)
    calc ‖(∑ j ∈ Finset.Icc v0 v1, ∑ u' ∈ Finset.Icc u0 u, ((F u' j : ℝ) : ℂ)) * e1 (β2 * (v1 : ℝ)) +
          ∑ k ∈ Finset.Ico v0 v1, (∑ j ∈ Finset.Icc v0 k, ∑ u' ∈ Finset.Icc u0 u, ((F u' j : ℝ) : ℂ)) *
            (e1 (β2 * (k : ℝ)) - e1 (β2 * ((k + 1 : ℤ) : ℝ)))‖
        ≤ ‖(∑ j ∈ Finset.Icc v0 v1, ∑ u' ∈ Finset.Icc u0 u, ((F u' j : ℝ) : ℂ)) * e1 (β2 * (v1 : ℝ))‖ +
          ‖∑ k ∈ Finset.Ico v0 v1, (∑ j ∈ Finset.Icc v0 k, ∑ u' ∈ Finset.Icc u0 u, ((F u' j : ℝ) : ℂ)) *
            (e1 (β2 * (k : ℝ)) - e1 (β2 * ((k + 1 : ℤ) : ℝ)))‖ := norm_add_le _ _
      _ ≤ E * 1 + ∑ k ∈ Finset.Ico v0 v1, E * (2 * Real.pi * |β2|) := by
          refine add_le_add ?_ ?_
          · rw [norm_mul, norm_e1]
            exact mul_le_mul_of_nonneg_right (hnorm_S v1 (Finset.mem_Icc.mpr ⟨hv, le_rfl⟩)) zero_le_one
          · calc ‖∑ k ∈ Finset.Ico v0 v1, _‖
                ≤ ∑ k ∈ Finset.Ico v0 v1, ‖(∑ j ∈ Finset.Icc v0 k, ∑ u' ∈ Finset.Icc u0 u, ((F u' j : ℝ) : ℂ)) *
                    (e1 (β2 * (k : ℝ)) - e1 (β2 * ((k + 1 : ℤ) : ℝ)))‖ := norm_sum_le _ _
              _ ≤ ∑ k ∈ Finset.Ico v0 v1, E * (2 * Real.pi * |β2|) := by
                  refine Finset.sum_le_sum fun k hk => ?_
                  rw [norm_mul]
                  have hk_mem : k ∈ Finset.Icc v0 v1 := by
                    rcases Finset.mem_Ico.mp hk with ⟨h1, h2⟩
                    exact Finset.mem_Icc.mpr ⟨h1, h2.le⟩
                  exact mul_le_mul (hnorm_S k hk_mem) (hdiff_e1 k) (norm_nonneg _) hE
      _ = E * (1 + ((v1 - v0 : ℤ) : ℝ) * (2 * Real.pi * |β2|)) := by
          rw [Finset.sum_const, nsmul_eq_mul, hcard_v]; ring
  -- Now apply 1D Abel summation in u
  change ‖∑ u ∈ Finset.Icc u0 u1, R u * e1 (β1 * (u : ℝ))‖ ≤ _
  rw [abel_summation_1D u0 u1 hu R (fun u => e1 (β1 * (u : ℝ)))]
  set B2 : ℝ := E * (1 + ((v1 - v0 : ℤ) : ℝ) * (2 * Real.pi * |β2|))
  have hB2_nn : 0 ≤ B2 := by
    have hv_nn : (0 : ℝ) ≤ ((v1 - v0 : ℤ) : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) ≤ v1 - v0)
    dsimp [B2]; positivity
  have hdiff_e1 : ∀ k : ℤ, ‖e1 (β1 * (k : ℝ)) - e1 (β1 * ((k + 1 : ℤ) : ℝ))‖ ≤ 2 * Real.pi * |β1| := by
    intro k
    have hfac : e1 (β1 * (k : ℝ)) - e1 (β1 * ((k + 1 : ℤ) : ℝ)) =
        -(e1 (β1 * (k : ℝ)) * (e1 β1 - 1)) := by
      have h1 : β1 * ((k + 1 : ℤ) : ℝ) = β1 * (k : ℝ) + β1 := by push_cast; ring
      rw [h1, e1_add]; ring
    rw [hfac, norm_neg, norm_mul, norm_e1, one_mul]
    exact norm_e1_sub_one_le β1
  have hcard_u : ((Finset.Ico u0 u1).card : ℝ) = ((u1 - u0 : ℤ) : ℝ) := by
    rw [Int.card_Ico]; exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ u1 - u0)
  calc ‖(∑ j ∈ Finset.Icc u0 u1, R j) * e1 (β1 * (u1 : ℝ)) +
        ∑ k ∈ Finset.Ico u0 u1, (∑ j ∈ Finset.Icc u0 k, R j) *
          (e1 (β1 * (k : ℝ)) - e1 (β1 * ((k + 1 : ℤ) : ℝ)))‖
      ≤ ‖(∑ j ∈ Finset.Icc u0 u1, R j) * e1 (β1 * (u1 : ℝ))‖ +
        ‖∑ k ∈ Finset.Ico u0 u1, (∑ j ∈ Finset.Icc u0 k, R j) *
          (e1 (β1 * (k : ℝ)) - e1 (β1 * ((k + 1 : ℤ) : ℝ)))‖ := norm_add_le _ _
    _ ≤ B2 * 1 + ∑ k ∈ Finset.Ico u0 u1, B2 * (2 * Real.pi * |β1|) := by
        refine add_le_add ?_ ?_
        · rw [norm_mul, norm_e1]
          exact mul_le_mul_of_nonneg_right (hR_partial u1 (Finset.mem_Icc.mpr ⟨hu, le_rfl⟩)) zero_le_one
        · calc ‖∑ k ∈ Finset.Ico u0 u1, _‖
              ≤ ∑ k ∈ Finset.Ico u0 u1, ‖(∑ j ∈ Finset.Icc u0 k, R j) *
                  (e1 (β1 * (k : ℝ)) - e1 (β1 * ((k + 1 : ℤ) : ℝ)))‖ := norm_sum_le _ _
            _ ≤ ∑ k ∈ Finset.Ico u0 u1, B2 * (2 * Real.pi * |β1|) := by
                refine Finset.sum_le_sum fun k hk => ?_
                rw [norm_mul]
                have hk_mem : k ∈ Finset.Icc u0 u1 := by
                  rcases Finset.mem_Ico.mp hk with ⟨h1, h2⟩
                  exact Finset.mem_Icc.mpr ⟨h1, h2.le⟩
                exact mul_le_mul (hR_partial k hk_mem) (hdiff_e1 k) (norm_nonneg _) hB2_nn
    _ = E * (1 + ((u1 - u0 : ℤ) : ℝ) * (2 * Real.pi * |β1|)) *
          (1 + ((v1 - v0 : ℤ) : ℝ) * (2 * Real.pi * |β2|)) := by
        rw [Finset.sum_const, nsmul_eq_mul, hcard_u]; dsimp [B2]; ring

lemma noncoprime_lambda_sum_bound {z : ZS3} (hz : IsPrimary z) (hN : 10000 ≤ qnorm z)
    {q : ℕ} (hq : 1 ≤ q) :
    (∑ x ∈ (primeBox z).filter (fun x => ¬ IsCoprime x (q : ZS3)), qLambda x) ≤
      3 * ((8 * (q + 1) + 1 : ℕ) : ℝ) ^ 2 * ((Nat.log 2 (qnorm z) + 1 : ℕ) : ℝ) *
        Real.log (qnorm z : ℝ) := by
  set S := (primeBox z).filter (fun x => ¬ IsCoprime x (q : ZS3) ∧ qLambda x ≠ 0)
  have hsum_eq :
      ∑ x ∈ (primeBox z).filter (fun x => ¬ IsCoprime x (q : ZS3)), qLambda x =
      ∑ x ∈ S, qLambda x := by
    rw [Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases h1 : ¬ IsCoprime x (q : ZS3)
    · by_cases h2 : qLambda x = 0 <;> simp [h1, h2]
    · simp [h1]
  rw [hsum_eq]
  set Kmax := Nat.log 2 (qnorm z) + 1
  let T : Finset (ℤ × ZS3 × ℕ) :=
    (Finset.Icc (-1 : ℤ) 1) ×ˢ ((qRepBall (q ^ 2)) ×ˢ (Finset.Icc 1 Kmax))
  let f : ℤ × ZS3 × ℕ → ZS3 := fun t => etaZpow (-t.1) * toRep (t.2.1 ^ t.2.2)
  have hsub : S ⊆ T.image f := by
    intro x hx
    rcases Finset.mem_filter.mp hx with ⟨hxB, hnc, hlam⟩
    have hx_le : qnorm x ≤ qnorm z := qnorm_le_of_mem_primeBox hz hN hxB
    rcases unit_shift_of_mem_primeBox hz hN hxB with ⟨ku, ⟨hku1, hku2⟩, hku_prim⟩
    have hex : ∃ (p : ZS3) (k : ℕ), IsRep p ∧ Prime p ∧ 1 ≤ k ∧ Associated (p ^ k) x := by
      by_contra hno
      unfold qLambda at hlam
      rw [dite_cond_eq_false (eq_false hno)] at hlam
      exact hlam rfl
    rcases hex with ⟨p, k, hp_prim, hp, hk1, hass⟩
    have hp_dvd_q : p ∣ (q : ZS3) := by
      by_contra hndvd
      have hcop_p : IsCoprime p (q : ZS3) := hp.irreducible.coprime_iff_not_dvd.mpr hndvd
      have hcop_pk : IsCoprime (p ^ k) (q : ZS3) := hcop_p.pow_left
      rcases hass with ⟨u, hu⟩
      have hcop_x : IsCoprime x (q : ZS3) := by
        rw [← hu]
        exact hcop_pk.mul_left ⟨(u⁻¹ : ZS3ˣ), 0, by simp⟩
      exact hnc hcop_x
    have hp_norm_le : qnorm p ≤ q ^ 2 := by
      have hqn : qnorm (q : ZS3) = q ^ 2 := by
        have h1 : ((q : ZS3)).norm = (q : ℤ) ^ 2 := by
          rw [Zsqrtd.norm_natCast, sq]
        unfold qnorm
        rw [h1, ← Int.natCast_pow, Int.natAbs_natCast]
      have hdvd_n : qnorm p ∣ q ^ 2 := hqn ▸ qnorm_dvd_of_dvd hp_dvd_q
      exact Nat.le_of_dvd (pow_pos (by omega) 2) hdvd_n
    have hk_le : k ≤ Kmax := by
      have hp2 : 2 ≤ qnorm p := two_le_qnorm_of_prime hp
      have h2k : 2 ^ k ≤ qnorm z := by
        calc 2 ^ k ≤ qnorm p ^ k := Nat.pow_le_pow_left (by omega) k
          _ = qnorm (p ^ k) := (qnorm_pow p k).symm
          _ = qnorm x := qnorm_eq_of_associated hass
          _ ≤ qnorm z := hx_le
      have hlog := Nat.le_log_of_pow_le (by decide : 1 < 2) h2k
      dsimp [Kmax]; omega
    have hprim_eq : toRep (p ^ k) = etaZpow ku * x := by
      have hass2 : Associated (p ^ k) (etaZpow ku * x) :=
        hass.trans ⟨(isUnit_etaZpow ku).unit, by rw [mul_comm]; rfl⟩
      rw [← toRep_eq_of_isPrimary hku_prim, toRep_eq_iff_associated]
      exact hass2
    have hfx : f (ku, p, k) = x := by
      dsimp [f]
      rw [hprim_eq, ← mul_assoc, ← etaZpow_add, neg_add_cancel, etaZpow_zero, one_mul]
    rw [Finset.mem_image]
    refine ⟨(ku, p, k), ?_, hfx⟩
    simp only [T, Finset.mem_product, Finset.mem_Icc, mem_qRepBall]
    exact ⟨⟨hku1, hku2⟩, ⟨hp_prim, hp_norm_le⟩, ⟨hk1, hk_le⟩⟩
  have hcard_S : S.card ≤ T.card := (Finset.card_le_card hsub).trans Finset.card_image_le
  have hcard_T : T.card = 3 * (qRepBall (q ^ 2)).card * Kmax := by
    simp only [T, Finset.card_product, Int.card_Icc, Nat.card_Icc]
    have h1 : (1 + 1 - (-1 : ℤ)).toNat = 3 := by decide
    have h2 : Kmax + 1 - 1 = Kmax := by omega
    rw [h1, h2]; ring
  have hball : (qRepBall (q ^ 2)).card ≤ (8 * (q + 1) + 1) ^ 2 := by
    have := card_qRepBall_le (q ^ 2)
    rwa [Nat.sqrt_eq' q] at this
  have hcard_le : (S.card : ℝ) ≤ 3 * ((8 * (q + 1) + 1 : ℕ) : ℝ) ^ 2 * (Kmax : ℝ) := by
    have hN1 : S.card ≤ 3 * (8 * (q + 1) + 1) ^ 2 * Kmax := by
      calc S.card ≤ 3 * (qRepBall (q ^ 2)).card * Kmax := hcard_T ▸ hcard_S
        _ ≤ 3 * (8 * (q + 1) + 1) ^ 2 * Kmax :=
            Nat.mul_le_mul_right Kmax (Nat.mul_le_mul_left 3 hball)
    exact_mod_cast hN1
  have hlam_le : ∀ x ∈ S, qLambda x ≤ Real.log (qnorm z : ℝ) := by
    intro x hx
    have hxB := (Finset.mem_filter.mp hx).1
    have htp := isTP_of_mem_primeBox hz hN hxB
    have hle := qnorm_le_of_mem_primeBox hz hN hxB
    calc qLambda x ≤ Real.log (qnorm x : ℝ) := qLambda_le_log_qnorm htp.ne_zero
      _ ≤ Real.log (qnorm z : ℝ) := Real.log_le_log
          (by exact_mod_cast (qnorm_pos_iff x).mpr htp.ne_zero) (by exact_mod_cast hle)
  have hlog_nn : 0 ≤ Real.log (qnorm z : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ qnorm z))
  calc ∑ x ∈ S, qLambda x
      ≤ ∑ _x ∈ S, Real.log (qnorm z : ℝ) := Finset.sum_le_sum hlam_le
    _ = (S.card : ℝ) * Real.log (qnorm z : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (3 * ((8 * (q + 1) + 1 : ℕ) : ℝ) ^ 2 * (Kmax : ℝ)) * Real.log (qnorm z : ℝ) :=
        mul_le_mul_of_nonneg_right hcard_le hlog_nn

/-! ### Section 4: Major-arc approximation of `primeExpSum` -/

/-- The constant `sqrt 3 / log (2 + sqrt 3)` in the main term of `primeExpSum`. -/
noncomputable def densityConst : ℝ := Real.sqrt 3 / Real.log (2 + Real.sqrt 3)

lemma densityConst_pos : 0 < densityConst := by
  unfold densityConst
  have hs : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  exact div_pos hs (Real.log_pos (by linarith))

/-- Main-term approximation on a major arc around `(a1/q, a2/q)`. -/
noncomputable def majorMainTerm (z : ZS3) (q a1 a2 : ℕ) (β1 β2 : ℝ) : ℂ :=
  ((densityConst : ℝ) : ℂ) * (localGaussSum q a1 a2 / (qTotientNat q : ℂ)) * boxKernel z β1 β2

lemma norm_localGaussSum_le (q a1 a2 : ℕ) : ‖localGaussSum q a1 a2‖ ≤ (qTotientNat q : ℝ) := by
  unfold localGaussSum qTotientNat
  calc ‖∑ p ∈ ((Finset.range q) ×ˢ (Finset.range q)).filter
        (fun p => IsCoprime (⟨(p.1 : ℤ), (p.2 : ℤ)⟩ : ZS3) (q : ZS3)),
        e1 (((a1 * p.1 + a2 * p.2 : ℕ) : ℝ) / (q : ℝ))‖
      ≤ ∑ p ∈ ((Finset.range q) ×ˢ (Finset.range q)).filter
        (fun p => IsCoprime (⟨(p.1 : ℤ), (p.2 : ℤ)⟩ : ZS3) (q : ZS3)),
        ‖e1 (((a1 * p.1 + a2 * p.2 : ℕ) : ℝ) / (q : ℝ))‖ := norm_sum_le _ _
    _ = ∑ _p ∈ ((Finset.range q) ×ˢ (Finset.range q)).filter
        (fun p => IsCoprime (⟨(p.1 : ℤ), (p.2 : ℤ)⟩ : ZS3) (q : ZS3)), (1 : ℝ) :=
        Finset.sum_congr rfl fun _ _ => norm_e1 _
    _ = _ := by simp

lemma norm_majorMainTerm_le {z : ZS3} {q a1 a2 : ℕ} (hq : 1 ≤ q) (β1 β2 : ℝ) :
    ‖majorMainTerm z q a1 a2 β1 β2‖ ≤ densityConst * ((primeBox z).card : ℝ) := by
  unfold majorMainTerm
  rw [norm_mul, norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos densityConst_pos, Complex.norm_natCast]
  have hqpos : (0 : ℝ) < (qTotientNat q : ℝ) := by exact_mod_cast qTotientNat_pos q hq
  have hdiv : ‖localGaussSum q a1 a2‖ / (qTotientNat q : ℝ) ≤ 1 := by
    rw [div_le_one hqpos]; exact norm_localGaussSum_le q a1 a2
  have hbk := norm_boxKernel_le z β1 β2
  have h1 : densityConst * (‖localGaussSum q a1 a2‖ / (qTotientNat q : ℝ)) ≤ densityConst := by
    nlinarith [densityConst_pos]
  exact mul_le_mul h1 hbk (norm_nonneg _) densityConst_pos.le

lemma major_arc_approx_pointwise {C_sw : ℝ} (hC_pos : 0 < C_sw)
    (hSW : ∀ (z : ZS3), IsPrimary z → 10000 ≤ qnorm z →
      ∀ (q : ℕ), 1 ≤ q → (q : ℝ) ≤ (Real.log (qnorm z : ℝ)) ^ (20 : ℝ) →
      ∀ (u1 u2 v1 v2 : ℤ),
        z.re / 3 - (boxHalfWidth z : ℤ) ≤ u1 → u1 ≤ u2 → u2 ≤ z.re / 3 + (boxHalfWidth z : ℤ) →
        z.im / 3 - (boxHalfWidth z : ℤ) ≤ v1 → v1 ≤ v2 → v2 ≤ z.im / 3 + (boxHalfWidth z : ℤ) →
      ∀ (b : ZS3), IsCoprime b (q : ZS3) →
        |(∑ x ∈ (rectBox u1 u2 v1 v2).filter (fun x => (q : ZS3) ∣ x - b), qLambda x) -
          (Real.sqrt 3 / (Real.log (2 + Real.sqrt 3) * (qTotientNat q : ℝ))) *
            (((u2 - u1 + 1 : ℤ) : ℝ) * ((v2 - v1 + 1 : ℤ) : ℝ))| ≤
          C_sw * (qnorm z : ℝ) / (Real.log (qnorm z : ℝ)) ^ (200 : ℝ))
    {z : ZS3} (hz : IsPrimary z) (hN : 10000 ≤ qnorm z)
    {q a1 a2 : ℕ} (hq1 : 1 ≤ q) (hqQ : q ≤ circleQ z)
    {β1 β2 : ℝ} (hβ1 : |β1| ≤ circleDelta z) (hβ2 : |β2| ≤ circleDelta z) :
    ‖primeExpSum z ((a1 : ℝ) / (q : ℝ) + β1) ((a2 : ℝ) / (q : ℝ) + β2) -
      majorMainTerm z q a1 a2 β1 β2‖ ≤
      3 * ((8 * (q + 1) + 1 : ℕ) : ℝ) ^ 2 * ((Nat.log 2 (qnorm z) + 1 : ℕ) : ℝ) *
        Real.log (qnorm z : ℝ) +
      (q : ℝ) ^ 2 * (C_sw * (qnorm z : ℝ) / (Real.log (qnorm z : ℝ)) ^ (200 : ℝ)) *
        (1 + (circleQ z : ℝ)) ^ 2 := by
  have hq0 : q ≠ 0 := by omega
  have hq_le_log : (q : ℝ) ≤ (Real.log (qnorm z : ℝ)) ^ (20 : ℝ) := by
    have h1 : (q : ℝ) ≤ (circleQ z : ℝ) := by exact_mod_cast hqQ
    have h2 : (circleQ z : ℝ) ≤ (Real.log (qnorm z : ℝ)) ^ (20 : ℕ) := by
      unfold circleQ
      exact Nat.floor_le (pow_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ qnorm z))) 20)
    have h3 : (Real.log (qnorm z : ℝ)) ^ (20 : ℕ) = (Real.log (qnorm z : ℝ)) ^ (20 : ℝ) := by
      rw [show (20 : ℝ) = ((20 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [← h3]
    linarith
  -- Partition primeBox z by residue classes r ∈ range q ×ˢ range q
  set Rall := (Finset.range q) ×ˢ (Finset.range q)
  set Rcop := Rall.filter (fun p => IsCoprime (⟨(p.1 : ℤ), (p.2 : ℤ)⟩ : ZS3) (q : ZS3))
  set Rnc := Rall.filter (fun p => ¬ IsCoprime (⟨(p.1 : ℤ), (p.2 : ℤ)⟩ : ZS3) (q : ZS3))
  have hpart :
      primeExpSum z ((a1 : ℝ) / (q : ℝ) + β1) ((a2 : ℝ) / (q : ℝ) + β2) =
      ∑ r ∈ Rall, e1 (((a1 * r.1 + a2 * r.2 : ℕ) : ℝ) / (q : ℝ)) *
        ∑ x ∈ (primeBox z).filter (fun x => (q : ZS3) ∣ x - ⟨(r.1 : ℤ), (r.2 : ℤ)⟩),
          (qLambda x : ℂ) * e2 β1 β2 x := by
    unfold primeExpSum
    -- Fiber over r(x) = ((x.re % q).toNat, (x.im % q).toNat)
    let res : ZS3 → ℕ × ℕ := fun x => ((x.re % (q : ℤ)).toNat, (x.im % (q : ℤ)).toNat)
    have hres_mem : ∀ x : ZS3, res x ∈ Rall := by
      intro x
      simp only [res, Rall, Finset.mem_product, Finset.mem_range]
      have h1 := Int.emod_lt_of_pos x.re (by omega : (0 : ℤ) < q)
      have h2 := Int.emod_lt_of_pos x.im (by omega : (0 : ℤ) < q)
      have h3 := Int.emod_nonneg x.re (by omega : (q : ℤ) ≠ 0)
      have h4 := Int.emod_nonneg x.im (by omega : (q : ℤ) ≠ 0)
      exact ⟨by omega, by omega⟩
    have hres_iff : ∀ (x : ZS3) (r : ℕ × ℕ), r ∈ Rall →
        ((q : ZS3) ∣ x - ⟨(r.1 : ℤ), (r.2 : ℤ)⟩ ↔ res x = r) := by
      intro x r hr
      simp only [Rall, Finset.mem_product, Finset.mem_range] at hr
      rw [zs3_natCast_dvd_iff]
      simp only [Zsqrtd.re_sub, Zsqrtd.im_sub, res, Prod.mk.injEq]
      have h1 := Int.emod_nonneg x.re (by omega : (q : ℤ) ≠ 0)
      have h2 := Int.emod_nonneg x.im (by omega : (q : ℤ) ≠ 0)
      have h3 := Int.emod_lt_of_pos x.re (by omega : (0 : ℤ) < q)
      have h4 := Int.emod_lt_of_pos x.im (by omega : (0 : ℤ) < q)
      have hiff_z : ∀ (m : ℤ) (c : ℕ), c < q →
          ((q : ℤ) ∣ m - (c : ℤ) ↔ (m % (q : ℤ)).toNat = c) := by
        intro m c hc
        have hm0 := Int.emod_nonneg m (by omega : (q : ℤ) ≠ 0)
        have hmq := Int.emod_lt_of_pos m (by omega : (0 : ℤ) < q)
        have hdiv := Int.mul_ediv_add_emod m (q : ℤ)
        constructor
        · rintro ⟨k, hk⟩
          have heq : (m % (q : ℤ)) - (c : ℤ) = (q : ℤ) * (k - m / (q : ℤ)) := by linarith
          have h0 : k - m / (q : ℤ) = 0 := by
            by_contra hne
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · have : k - m / (q : ℤ) ≤ -1 := by omega
              nlinarith
            · have : 1 ≤ k - m / (q : ℤ) := by omega
              nlinarith
          have hmc : m % (q : ℤ) = (c : ℤ) := by rw [h0, mul_zero] at heq; linarith
          omega
        · intro heq
          have hmc : m % (q : ℤ) = (c : ℤ) := by omega
          exact ⟨m / (q : ℤ), by linarith⟩
      rw [Prod.ext_iff]
      exact and_congr (hiff_z x.re r.1 hr.1) (hiff_z x.im r.2 hr.2)
    have hfiber :
        ∑ x ∈ primeBox z, (qLambda x : ℂ) * e2 ((a1 : ℝ) / (q : ℝ) + β1) ((a2 : ℝ) / (q : ℝ) + β2) x =
        ∑ r ∈ Rall, ∑ x ∈ (primeBox z).filter (fun x => res x = r),
          (qLambda x : ℂ) * e2 ((a1 : ℝ) / (q : ℝ) + β1) ((a2 : ℝ) / (q : ℝ) + β2) x :=
      (Finset.sum_fiberwise_of_maps_to (fun x _ => hres_mem x) _).symm
    rw [hfiber]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hfilt : (primeBox z).filter (fun x => res x = r) =
        (primeBox z).filter (fun x => (q : ZS3) ∣ x - ⟨(r.1 : ℤ), (r.2 : ℤ)⟩) := by
      ext x; simp only [Finset.mem_filter]; exact and_congr_right fun _ => (hres_iff x r hr).symm
    rw [hfilt, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hdvd := (Finset.mem_filter.mp hx).2
    have hre_im := (zs3_natCast_dvd_iff q _).mp hdvd
    have he2_split : e2 ((a1 : ℝ) / (q : ℝ) + β1) ((a2 : ℝ) / (q : ℝ) + β2) x =
        e1 (((a1 * r.1 + a2 * r.2 : ℕ) : ℝ) / (q : ℝ)) * e2 β1 β2 x := by
      unfold e2
      have harg : ((a1 : ℝ) / (q : ℝ) + β1) * (x.re : ℝ) + ((a2 : ℝ) / (q : ℝ) + β2) * (x.im : ℝ) =
          ((((a1 : ℤ) * x.re + (a2 : ℤ) * x.im : ℤ) : ℝ) / (q : ℝ)) +
          (β1 * (x.re : ℝ) + β2 * (x.im : ℝ)) := by push_cast; ring
      rw [harg, e1_add]
      congr 1
      have hlhs : (((a1 * r.1 + a2 * r.2 : ℕ) : ℝ) / (q : ℝ)) =
          ((((a1 : ℤ) * (r.1 : ℤ) + (a2 : ℤ) * (r.2 : ℤ) : ℤ) : ℝ) / (q : ℝ)) := by push_cast; rfl
      rw [hlhs]
      apply e1_div_eq_of_dvd_sub hq0
      have hsub : ((a1 : ℤ) * x.re + (a2 : ℤ) * x.im) - ((a1 : ℤ) * (r.1 : ℤ) + (a2 : ℤ) * (r.2 : ℤ)) =
          (a1 : ℤ) * (x.re - (r.1 : ℤ)) + (a2 : ℤ) * (x.im - (r.2 : ℤ)) := by ring
      rw [hsub]
      exact dvd_add (dvd_mul_of_dvd_right hre_im.1 _) (dvd_mul_of_dvd_right hre_im.2 _)
    rw [he2_split]; ring
  -- Rewrite majorMainTerm as sum over Rcop
  have hmain_rew : majorMainTerm z q a1 a2 β1 β2 =
      ∑ r ∈ Rcop, e1 (((a1 * r.1 + a2 * r.2 : ℕ) : ℝ) / (q : ℝ)) *
        (((densityConst / (qTotientNat q : ℝ) : ℝ) : ℂ) * boxKernel z β1 β2) := by
    unfold majorMainTerm localGaussSum
    change ((densityConst : ℝ) : ℂ) *
      ((∑ r ∈ Rcop, e1 (((a1 * r.1 + a2 * r.2 : ℕ) : ℝ) / (q : ℝ))) / (qTotientNat q : ℂ)) *
      boxKernel z β1 β2 = _
    rw [Finset.sum_div, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    push_cast; ring
  -- Split Rall into Rcop + Rnc
  have hsplit_all :
      (∑ r ∈ Rall, e1 (((a1 * r.1 + a2 * r.2 : ℕ) : ℝ) / (q : ℝ)) *
        ∑ x ∈ (primeBox z).filter (fun x => (q : ZS3) ∣ x - ⟨(r.1 : ℤ), (r.2 : ℤ)⟩),
          (qLambda x : ℂ) * e2 β1 β2 x) =
      (∑ r ∈ Rcop, e1 (((a1 * r.1 + a2 * r.2 : ℕ) : ℝ) / (q : ℝ)) *
        ∑ x ∈ (primeBox z).filter (fun x => (q : ZS3) ∣ x - ⟨(r.1 : ℤ), (r.2 : ℤ)⟩),
          (qLambda x : ℂ) * e2 β1 β2 x) +
      (∑ r ∈ Rnc, e1 (((a1 * r.1 + a2 * r.2 : ℕ) : ℝ) / (q : ℝ)) *
        ∑ x ∈ (primeBox z).filter (fun x => (q : ZS3) ∣ x - ⟨(r.1 : ℤ), (r.2 : ℤ)⟩),
          (qLambda x : ℂ) * e2 β1 β2 x) :=
    (Finset.sum_filter_add_sum_filter_not Rall _ _).symm
  rw [hpart, hsplit_all, hmain_rew]
  have hdiff_rew :
      ((∑ r ∈ Rcop, e1 (((a1 * r.1 + a2 * r.2 : ℕ) : ℝ) / (q : ℝ)) *
          ∑ x ∈ (primeBox z).filter (fun x => (q : ZS3) ∣ x - ⟨(r.1 : ℤ), (r.2 : ℤ)⟩),
            (qLambda x : ℂ) * e2 β1 β2 x) +
        (∑ r ∈ Rnc, e1 (((a1 * r.1 + a2 * r.2 : ℕ) : ℝ) / (q : ℝ)) *
          ∑ x ∈ (primeBox z).filter (fun x => (q : ZS3) ∣ x - ⟨(r.1 : ℤ), (r.2 : ℤ)⟩),
            (qLambda x : ℂ) * e2 β1 β2 x)) -
      (∑ r ∈ Rcop, e1 (((a1 * r.1 + a2 * r.2 : ℕ) : ℝ) / (q : ℝ)) *
          (((densityConst / (qTotientNat q : ℝ) : ℝ) : ℂ) * boxKernel z β1 β2)) =
      (∑ r ∈ Rnc, e1 (((a1 * r.1 + a2 * r.2 : ℕ) : ℝ) / (q : ℝ)) *
          ∑ x ∈ (primeBox z).filter (fun x => (q : ZS3) ∣ x - ⟨(r.1 : ℤ), (r.2 : ℤ)⟩),
            (qLambda x : ℂ) * e2 β1 β2 x) +
      (∑ r ∈ Rcop, e1 (((a1 * r.1 + a2 * r.2 : ℕ) : ℝ) / (q : ℝ)) *
          ((∑ x ∈ (primeBox z).filter (fun x => (q : ZS3) ∣ x - ⟨(r.1 : ℤ), (r.2 : ℤ)⟩),
              (qLambda x : ℂ) * e2 β1 β2 x) -
           ((densityConst / (qTotientNat q : ℝ) : ℝ) : ℂ) * boxKernel z β1 β2)) := by
    rw [add_sub_right_comm, ← Finset.sum_sub_distrib, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun r _ => ?_
    ring
  rw [hdiff_rew]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · -- Part A: non-coprime sum bound
    calc ‖∑ r ∈ Rnc, e1 (((a1 * r.1 + a2 * r.2 : ℕ) : ℝ) / (q : ℝ)) *
            ∑ x ∈ (primeBox z).filter (fun x => (q : ZS3) ∣ x - ⟨(r.1 : ℤ), (r.2 : ℤ)⟩),
              (qLambda x : ℂ) * e2 β1 β2 x‖
        ≤ ∑ r ∈ Rnc, ‖e1 (((a1 * r.1 + a2 * r.2 : ℕ) : ℝ) / (q : ℝ)) *
            ∑ x ∈ (primeBox z).filter (fun x => (q : ZS3) ∣ x - ⟨(r.1 : ℤ), (r.2 : ℤ)⟩),
              (qLambda x : ℂ) * e2 β1 β2 x‖ := norm_sum_le _ _
      _ ≤ ∑ r ∈ Rnc, ∑ x ∈ (primeBox z).filter (fun x => (q : ZS3) ∣ x - ⟨(r.1 : ℤ), (r.2 : ℤ)⟩),
            qLambda x := by
          refine Finset.sum_le_sum fun r _ => ?_
          rw [norm_mul, norm_e1, one_mul]
          calc ‖∑ x ∈ (primeBox z).filter _, (qLambda x : ℂ) * e2 β1 β2 x‖
              ≤ ∑ x ∈ (primeBox z).filter _, ‖(qLambda x : ℂ) * e2 β1 β2 x‖ := norm_sum_le _ _
            _ = ∑ x ∈ (primeBox z).filter _, qLambda x := by
                refine Finset.sum_congr rfl fun x _ => ?_
                rw [norm_mul, norm_e2, mul_one, Complex.norm_real, Real.norm_eq_abs,
                  abs_of_nonneg (qLambda_nonneg x)]
      _ = ∑ x ∈ (primeBox z).filter (fun x => ¬ IsCoprime x (q : ZS3)), qLambda x := by
          let res : ZS3 → ℕ × ℕ := fun x => ((x.re % (q : ℤ)).toNat, (x.im % (q : ℤ)).toNat)
          have hres_mem : ∀ x ∈ (primeBox z).filter (fun x => ¬ IsCoprime x (q : ZS3)), res x ∈ Rnc := by
            intro x hx
            have hnc_x := (Finset.mem_filter.mp hx).2
            simp only [Rnc, Rall, res, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
            have h1 := Int.emod_lt_of_pos x.re (by omega : (0 : ℤ) < q)
            have h2 := Int.emod_lt_of_pos x.im (by omega : (0 : ℤ) < q)
            have h3 := Int.emod_nonneg x.re (by omega : (q : ℤ) ≠ 0)
            have h4 := Int.emod_nonneg x.im (by omega : (q : ℤ) ≠ 0)
            refine ⟨⟨by omega, by omega⟩, fun hcop => hnc_x ?_⟩
            refine (isCoprime_iff_of_sub_dvd ?_).mpr hcop
            rw [zs3_natCast_dvd_iff]
            have hd1 := Int.mul_ediv_add_emod x.re (q : ℤ)
            have hd2 := Int.mul_ediv_add_emod x.im (q : ℤ)
            exact ⟨⟨x.re / (q : ℤ), by simp; omega⟩, ⟨x.im / (q : ℤ), by simp; omega⟩⟩
          rw [← Finset.sum_fiberwise_of_maps_to hres_mem]
          refine Finset.sum_congr rfl fun r hr => ?_
          refine Finset.sum_congr ?_ fun _ _ => rfl
          have hr_all := (Finset.mem_filter.mp hr).1
          have hr_nc := (Finset.mem_filter.mp hr).2
          simp only [Rall, Finset.mem_product, Finset.mem_range] at hr_all
          ext x
          simp only [Finset.mem_filter]
          constructor
          · rintro ⟨hxB, hdvd⟩
            have hnc_x : ¬ IsCoprime x (q : ZS3) := fun hc => hr_nc ((isCoprime_iff_of_sub_dvd hdvd).mp hc)
            refine ⟨⟨hxB, hnc_x⟩, ?_⟩
            have hre_im := (zs3_natCast_dvd_iff q _).mp hdvd
            simp only [Zsqrtd.re_sub, Zsqrtd.im_sub] at hre_im
            have hiff_z : ∀ (m : ℤ) (c : ℕ), c < q → (q : ℤ) ∣ m - (c : ℤ) → (m % (q : ℤ)).toNat = c := by
              intro m c hc ⟨k, hk⟩
              have hm0 := Int.emod_nonneg m (by omega : (q : ℤ) ≠ 0)
              have hmq := Int.emod_lt_of_pos m (by omega : (0 : ℤ) < q)
              have hdiv := Int.mul_ediv_add_emod m (q : ℤ)
              have heq : (m % (q : ℤ)) - (c : ℤ) = (q : ℤ) * (k - m / (q : ℤ)) := by linarith
              have h0 : k - m / (q : ℤ) = 0 := by
                by_contra hne
                rcases lt_or_gt_of_ne hne with hlt | hgt
                · have : k - m / (q : ℤ) ≤ -1 := by omega
                  nlinarith
                · have : 1 ≤ k - m / (q : ℤ) := by omega
                  nlinarith
              rw [h0, mul_zero] at heq; omega
            exact Prod.ext (hiff_z x.re r.1 hr_all.1 hre_im.1) (hiff_z x.im r.2 hr_all.2 hre_im.2)
          · rintro ⟨⟨hxB, _⟩, hres_eq⟩
            refine ⟨hxB, ?_⟩
            rw [zs3_natCast_dvd_iff]
            have h1 := congrArg Prod.fst hres_eq
            have h2 := congrArg Prod.snd hres_eq
            dsimp [res] at h1 h2
            have hm1 := Int.emod_nonneg x.re (by omega : (q : ℤ) ≠ 0)
            have hm2 := Int.emod_nonneg x.im (by omega : (q : ℤ) ≠ 0)
            have hd1 := Int.mul_ediv_add_emod x.re (q : ℤ)
            have hd2 := Int.mul_ediv_add_emod x.im (q : ℤ)
            exact ⟨⟨x.re / (q : ℤ), by simp; omega⟩, ⟨x.im / (q : ℤ), by simp; omega⟩⟩
      _ ≤ 3 * ((8 * (q + 1) + 1 : ℕ) : ℝ) ^ 2 * ((Nat.log 2 (qnorm z) + 1 : ℕ) : ℝ) *
            Real.log (qnorm z : ℝ) := noncoprime_lambda_sum_bound hz hN hq1
  · -- Part B: coprime classes via 2D Abel summation + BoxSiegelWalfiszProp
    set L : ℤ := (boxHalfWidth z : ℤ)
    set u0 : ℤ := z.re / 3 - L
    set u1 : ℤ := z.re / 3 + L
    set v0 : ℤ := z.im / 3 - L
    set v1 : ℤ := z.im / 3 + L
    set E : ℝ := C_sw * (qnorm z : ℝ) / (Real.log (qnorm z : ℝ)) ^ (200 : ℝ)
    have hE_nn : 0 ≤ E := by
      have hlog_pos : 0 < Real.log (qnorm z : ℝ) :=
        Real.log_pos (by exact_mod_cast (by omega : 1 < qnorm z))
      dsimp [E]; positivity
    have h4piL : ∀ β : ℝ, |β| ≤ circleDelta z →
        ((u1 - u0 : ℤ) : ℝ) * (2 * Real.pi * |β|) ≤ (circleQ z : ℝ) := by
      intro β hβ
      have hu_diff : ((u1 - u0 : ℤ) : ℝ) = 2 * (boxHalfWidth z : ℝ) := by
        dsimp [u0, u1, L]; push_cast; ring
      have hL_le : (boxHalfWidth z : ℝ) ≤ Real.sqrt (qnorm z : ℝ) / 100 :=
        Nat.floor_le (by positivity)
      have hpi_le : Real.pi ≤ 4 := by linarith [Real.pi_lt_four]
      have hMpos : 0 < Real.sqrt (qnorm z : ℝ) :=
        Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < qnorm z))
      rw [hu_diff]
      have h1 : 2 * (boxHalfWidth z : ℝ) * (2 * Real.pi * |β|) ≤
          2 * (Real.sqrt (qnorm z : ℝ) / 100) * (2 * 4 * ((circleQ z : ℝ) / Real.sqrt (qnorm z : ℝ))) := by
        have ha : 2 * (boxHalfWidth z : ℝ) ≤ 2 * (Real.sqrt (qnorm z : ℝ) / 100) := by linarith
        have hb : 2 * Real.pi * |β| ≤ 2 * 4 * ((circleQ z : ℝ) / Real.sqrt (qnorm z : ℝ)) := by
          have : |β| ≤ (circleQ z : ℝ) / Real.sqrt (qnorm z : ℝ) := hβ
          nlinarith [abs_nonneg β, Real.pi_pos]
        exact mul_le_mul ha hb (by positivity) (by positivity)
      have h2 : 2 * (Real.sqrt (qnorm z : ℝ) / 100) *
          (2 * 4 * ((circleQ z : ℝ) / Real.sqrt (qnorm z : ℝ))) = (4 / 25 : ℝ) * (circleQ z : ℝ) := by
        field_simp [hMpos.ne']; ring
      linarith [Nat.cast_nonneg (α := ℝ) (circleQ z)]
    have h4piL_v : ∀ β : ℝ, |β| ≤ circleDelta z →
        ((v1 - v0 : ℤ) : ℝ) * (2 * Real.pi * |β|) ≤ (circleQ z : ℝ) := by
      intro β hβ
      have heq : v1 - v0 = u1 - u0 := by dsimp [u0, u1, v0, v1]; ring
      rw [heq]; exact h4piL β hβ
    have hper_r : ∀ r ∈ Rcop,
        ‖(∑ x ∈ (primeBox z).filter (fun x => (q : ZS3) ∣ x - ⟨(r.1 : ℤ), (r.2 : ℤ)⟩),
            (qLambda x : ℂ) * e2 β1 β2 x) -
          ((densityConst / (qTotientNat q : ℝ) : ℝ) : ℂ) * boxKernel z β1 β2‖ ≤
        E * (1 + (circleQ z : ℝ)) ^ 2 := by
      intro r hr
      set b : ZS3 := ⟨(r.1 : ℤ), (r.2 : ℤ)⟩
      have hb_cop : IsCoprime b (q : ZS3) := (Finset.mem_filter.mp hr).2
      let F : ℤ → ℤ → ℝ := fun u v =>
        (if (q : ZS3) ∣ (⟨u, v⟩ : ZS3) - b then qLambda ⟨u, v⟩ else 0) -
        densityConst / (qTotientNat q : ℝ)
      have hrew_diff :
          (∑ x ∈ (primeBox z).filter (fun x => (q : ZS3) ∣ x - b), (qLambda x : ℂ) * e2 β1 β2 x) -
            ((densityConst / (qTotientNat q : ℝ) : ℝ) : ℂ) * boxKernel z β1 β2 =
          ∑ x ∈ rectBox u0 u1 v0 v1, ((F x.re x.im : ℝ) : ℂ) * e2 β1 β2 x := by
        rw [← primeBox_eq_rectBox z]
        unfold boxKernel
        rw [Finset.sum_filter, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        have hx : (⟨x.re, x.im⟩ : ZS3) = x := by ext <;> rfl
        simp only [F, hx]
        split_ifs <;> push_cast <;> ring
      rw [hrew_diff]
      have hS_bound : ∀ u ∈ Finset.Icc u0 u1, ∀ v ∈ Finset.Icc v0 v1,
          |∑ u' ∈ Finset.Icc u0 u, ∑ v' ∈ Finset.Icc v0 v, F u' v'| ≤ E := by
        intro u hu v hv
        rcases Finset.mem_Icc.mp hu with ⟨hu0, hu1⟩
        rcases Finset.mem_Icc.mp hv with ⟨hv0, hv1⟩
        have hsum_F :
            ∑ u' ∈ Finset.Icc u0 u, ∑ v' ∈ Finset.Icc v0 v, F u' v' =
            (∑ x ∈ (rectBox u0 u v0 v).filter (fun x => (q : ZS3) ∣ x - b), qLambda x) -
              (Real.sqrt 3 / (Real.log (2 + Real.sqrt 3) * (qTotientNat q : ℝ))) *
                (((u - u0 + 1 : ℤ) : ℝ) * ((v - v0 + 1 : ℤ) : ℝ)) := by
          have h1 : ∑ u' ∈ Finset.Icc u0 u, ∑ v' ∈ Finset.Icc v0 v, F u' v' =
              ∑ x ∈ rectBox u0 u v0 v, F x.re x.im := by
            unfold rectBox
            rw [Finset.sum_image]
            · rw [Finset.sum_product]
            · intro p1 _ p2 _ h
              exact Prod.ext (congrArg Zsqrtd.re h) (congrArg Zsqrtd.im h)
          rw [h1]
          have h2 : ∑ x ∈ rectBox u0 u v0 v, F x.re x.im =
              (∑ x ∈ rectBox u0 u v0 v, if (q : ZS3) ∣ x - b then qLambda x else 0) -
              (∑ _x ∈ rectBox u0 u v0 v, densityConst / (qTotientNat q : ℝ)) := by
            rw [← Finset.sum_sub_distrib]
          rw [h2, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          have hcard : ((rectBox u0 u v0 v).card : ℝ) =
              ((u - u0 + 1 : ℤ) : ℝ) * ((v - v0 + 1 : ℤ) : ℝ) := by
            unfold rectBox
            rw [Finset.card_image_of_injective, Finset.card_product, Int.card_Icc, Int.card_Icc]
            · have hcu : (((u + 1 - u0).toNat : ℕ) : ℤ) = u - u0 + 1 := by omega
              have hcv : (((v + 1 - v0).toNat : ℕ) : ℤ) = v - v0 + 1 := by omega
              rw [Nat.cast_mul]
              have hcuR : (((u + 1 - u0).toNat : ℕ) : ℝ) = ((u - u0 + 1 : ℤ) : ℝ) := by exact_mod_cast hcu
              have hcvR : (((v + 1 - v0).toNat : ℕ) : ℝ) = ((v - v0 + 1 : ℤ) : ℝ) := by exact_mod_cast hcv
              rw [hcuR, hcvR]
            · intro p1 p2 h
              exact Prod.ext (congrArg Zsqrtd.re h) (congrArg Zsqrtd.im h)
          rw [hcard]
          unfold densityConst
          ring
        rw [hsum_F]
        exact hSW z hz hN q hq1 hq_le_log u0 u v0 v le_rfl hu0 hu1 le_rfl hv0 hv1 b hb_cop
      have habel := abel_summation_2D_bound u0 u1 v0 v1 (by dsimp [u0, u1, L]; omega)
        (by dsimp [v0, v1, L]; omega) F β1 β2 E hE_nn hS_bound
      have hb1 := h4piL β1 hβ1
      have hb2 := h4piL_v β2 hβ2
      have h1 : 1 + ((u1 - u0 : ℤ) : ℝ) * (2 * Real.pi * |β1|) ≤ 1 + (circleQ z : ℝ) := by linarith
      have h2 : 1 + ((v1 - v0 : ℤ) : ℝ) * (2 * Real.pi * |β2|) ≤ 1 + (circleQ z : ℝ) := by linarith
      have hnn1 : 0 ≤ 1 + ((u1 - u0 : ℤ) : ℝ) * (2 * Real.pi * |β1|) := by
        have : (0 : ℝ) ≤ ((u1 - u0 : ℤ) : ℝ) := by
          have : (0 : ℤ) ≤ u1 - u0 := by dsimp [u0, u1, L]; omega
          exact_mod_cast this
        positivity
      have hnn2 : 0 ≤ 1 + ((v1 - v0 : ℤ) : ℝ) * (2 * Real.pi * |β2|) := by
        have : (0 : ℝ) ≤ ((v1 - v0 : ℤ) : ℝ) := by
          have : (0 : ℤ) ≤ v1 - v0 := by dsimp [v0, v1, L]; omega
          exact_mod_cast this
        positivity
      have hprod := mul_le_mul h1 h2 hnn2 (by positivity)
      calc ‖∑ x ∈ rectBox u0 u1 v0 v1, ((F x.re x.im : ℝ) : ℂ) * e2 β1 β2 x‖
          ≤ E * (1 + ((u1 - u0 : ℤ) : ℝ) * (2 * Real.pi * |β1|)) *
              (1 + ((v1 - v0 : ℤ) : ℝ) * (2 * Real.pi * |β2|)) := habel
        _ = E * ((1 + ((u1 - u0 : ℤ) : ℝ) * (2 * Real.pi * |β1|)) *
              (1 + ((v1 - v0 : ℤ) : ℝ) * (2 * Real.pi * |β2|))) := by ring
        _ ≤ E * ((1 + (circleQ z : ℝ)) * (1 + (circleQ z : ℝ))) :=
            mul_le_mul_of_nonneg_left hprod hE_nn
        _ = E * (1 + (circleQ z : ℝ)) ^ 2 := by ring
    have hcard_Rcop : (Rcop.card : ℝ) ≤ (q : ℝ) ^ 2 := by
      have h1 : Rcop.card ≤ Rall.card := Finset.card_filter_le _ _
      have h2 : Rall.card = q ^ 2 := by simp [Rall, sq]
      rw [h2] at h1
      exact_mod_cast h1
    calc ‖∑ r ∈ Rcop, e1 (((a1 * r.1 + a2 * r.2 : ℕ) : ℝ) / (q : ℝ)) * _‖
        ≤ ∑ r ∈ Rcop, ‖e1 (((a1 * r.1 + a2 * r.2 : ℕ) : ℝ) / (q : ℝ)) * _‖ := norm_sum_le _ _
      _ ≤ ∑ _r ∈ Rcop, (E * (1 + (circleQ z : ℝ)) ^ 2) := by
          refine Finset.sum_le_sum fun r hr => ?_
          rw [norm_mul, norm_e1, one_mul]
          exact hper_r r hr
      _ = (Rcop.card : ℝ) * (E * (1 + (circleQ z : ℝ)) ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (q : ℝ) ^ 2 * (E * (1 + (circleQ z : ℝ)) ^ 2) :=
          mul_le_mul_of_nonneg_right hcard_Rcop (by positivity)
      _ = (q : ℝ) ^ 2 * E * (1 + (circleQ z : ℝ)) ^ 2 := by ring

/-! ### Section 5: Asymptotic thresholds and final major-arc lower bound -/

private lemma eventually_log_pow_le_mul_sqrt (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → (Real.log (N : ℝ)) ^ k ≤ ε * Real.sqrt (N : ℝ) := by
  have hlo := isLittleO_log_rpow_rpow_atTop (k : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)
  have hev := hlo.bound hε
  rw [Filter.eventually_atTop] at hev
  rcases hev with ⟨X0, hX0⟩
  refine ⟨max 2 ⌈max X0 0⌉₊, fun N hN => ?_⟩
  have hN_ge2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (le_trans (le_max_left _ _) hN)
  have hN_geX0 : X0 ≤ (N : ℝ) := by
    have h1 : (⌈max X0 0⌉₊ : ℝ) ≤ (N : ℝ) := by exact_mod_cast (le_trans (le_max_right _ _) hN)
    have h2 : max X0 0 ≤ (⌈max X0 0⌉₊ : ℝ) := Nat.le_ceil _
    linarith [le_max_left X0 0]
  have hb := hX0 (N : ℝ) hN_geX0
  have hlog_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by linarith)
  have hN_nn : (0 : ℝ) ≤ (N : ℝ) := by linarith
  have h1 : ‖(Real.log (N : ℝ)) ^ (k : ℝ)‖ = (Real.log (N : ℝ)) ^ k := by
    rw [Real.rpow_natCast, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hlog_nn k)]
  have h2 : ‖(N : ℝ) ^ (1 / 2 : ℝ)‖ = Real.sqrt (N : ℝ) := by
    rw [← Real.sqrt_eq_rpow, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  rw [h1, h2] at hb
  exact hb

private lemma eventually_const_le_log_pow (k : ℕ) (hk : 1 ≤ k) (M : ℝ) :
    ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → M ≤ (Real.log (N : ℝ)) ^ k := by
  refine ⟨⌈Real.exp (max M 1)⌉₊ + 2, fun N hN => ?_⟩
  have h1 : Real.exp (max M 1) ≤ (N : ℝ) := by
    have ha : Real.exp (max M 1) ≤ (⌈Real.exp (max M 1)⌉₊ : ℝ) := Nat.le_ceil _
    have hb : (⌈Real.exp (max M 1)⌉₊ : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : ⌈Real.exp (max M 1)⌉₊ ≤ N)
    linarith
  have hlog : max M 1 ≤ Real.log (N : ℝ) := by
    have := Real.log_le_log (Real.exp_pos _) h1
    rwa [Real.log_exp] at this
  have hge1 : 1 ≤ Real.log (N : ℝ) := le_trans (le_max_right M 1) hlog
  have hpow : Real.log (N : ℝ) ≤ (Real.log (N : ℝ)) ^ k :=
    le_self_pow₀ hge1 (by omega)
  linarith [le_max_left M 1]

private lemma card_majorCenters_le (Q : ℕ) : (majorCenters Q).card ≤ Q ^ 3 := by
  unfold majorCenters
  calc (((Finset.Icc 1 Q) ×ˢ ((Finset.range Q) ×ˢ (Finset.range Q))).filter _).card
      ≤ ((Finset.Icc 1 Q) ×ˢ ((Finset.range Q) ×ˢ (Finset.range Q))).card :=
        Finset.card_filter_le _ _
    _ = Q ^ 3 := by
        simp only [Finset.card_product, Nat.card_Icc, Finset.card_range]
        have : Q + 1 - 1 = Q := by omega
        rw [this]; ring

private lemma norm_primeExpSum_le {z : ZS3} (hz : IsPrimary z) (hN : 10000 ≤ qnorm z)
    (t1 t2 : ℝ) :
    ‖primeExpSum z t1 t2‖ ≤ (qnorm z : ℝ) * Real.log (qnorm z : ℝ) := by
  unfold primeExpSum
  have hlog_nn : 0 ≤ Real.log (qnorm z : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ qnorm z))
  have hcard : ((primeBox z).card : ℝ) ≤ (qnorm z : ℝ) := by
    rw [card_primeBox]
    have hL : (boxHalfWidth z : ℝ) ≤ Real.sqrt (qnorm z : ℝ) / 100 := Nat.floor_le (by positivity)
    have hM100 : (100 : ℝ) ≤ Real.sqrt (qnorm z : ℝ) := by
      have := Real.sqrt_le_sqrt (show (10000 : ℝ) ≤ (qnorm z : ℝ) by exact_mod_cast hN)
      rwa [show (10000 : ℝ) = 100 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at this
    have h1 : (2 * (boxHalfWidth z : ℝ) + 1) ≤ Real.sqrt (qnorm z : ℝ) := by linarith
    have hsq : ((2 * boxHalfWidth z + 1 : ℕ) : ℝ) ^ 2 ≤ (Real.sqrt (qnorm z : ℝ)) ^ 2 := by
      push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) (boxHalfWidth z)]
    rw [Real.sq_sqrt (Nat.cast_nonneg _)] at hsq
    simpa [Nat.cast_pow] using hsq
  calc ‖∑ x ∈ primeBox z, (qLambda x : ℂ) * e2 t1 t2 x‖
      ≤ ∑ x ∈ primeBox z, ‖(qLambda x : ℂ) * e2 t1 t2 x‖ := norm_sum_le _ _
    _ ≤ ∑ _x ∈ primeBox z, Real.log (qnorm z : ℝ) := by
        refine Finset.sum_le_sum fun x hx => ?_
        rw [norm_mul, norm_e2, mul_one, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (qLambda_nonneg x)]
        have htp := isTP_of_mem_primeBox hz hN hx
        have hle := qnorm_le_of_mem_primeBox hz hN hx
        calc qLambda x ≤ Real.log (qnorm x : ℝ) := qLambda_le_log_qnorm htp.ne_zero
          _ ≤ Real.log (qnorm z : ℝ) := Real.log_le_log
              (by exact_mod_cast (qnorm_pos_iff x).mpr htp.ne_zero) (by exact_mod_cast hle)
    _ = ((primeBox z).card : ℝ) * Real.log (qnorm z : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (qnorm z : ℝ) * Real.log (qnorm z : ℝ) := mul_le_mul_of_nonneg_right hcard hlog_nn

private lemma norm_sub_integral2D_le (G1 G2 : ℝ → ℝ → ℂ)
    (hG1 : Continuous (fun p : ℝ × ℝ => G1 p.1 p.2))
    (hG2 : Continuous (fun p : ℝ × ℝ => G2 p.1 p.2))
    {δ E : ℝ} (hδ : 0 < δ)
    (hbound : ∀ β1 ∈ Set.Icc (-δ) δ, ∀ β2 ∈ Set.Icc (-δ) δ, ‖G1 β1 β2 - G2 β1 β2‖ ≤ E) :
    ‖(∫ β1 in (-δ)..δ, ∫ β2 in (-δ)..δ, G1 β1 β2) -
      (∫ β1 in (-δ)..δ, ∫ β2 in (-δ)..δ, G2 β1 β2)‖ ≤ (2 * δ) ^ 2 * E := by
  have h1 : IntervalIntegrable (fun β1 => ∫ β2 in (-δ)..δ, G1 β1 β2) volume (-δ) δ :=
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hG1 (-δ) δ).intervalIntegrable _ _
  have h2 : IntervalIntegrable (fun β1 => ∫ β2 in (-δ)..δ, G2 β1 β2) volume (-δ) δ :=
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hG2 (-δ) δ).intervalIntegrable _ _
  have hsub_int :
      (∫ β1 in (-δ)..δ, ∫ β2 in (-δ)..δ, G1 β1 β2) -
        (∫ β1 in (-δ)..δ, ∫ β2 in (-δ)..δ, G2 β1 β2) =
      ∫ β1 in (-δ)..δ, ∫ β2 in (-δ)..δ, (G1 β1 β2 - G2 β1 β2) := by
    rw [← intervalIntegral.integral_sub h1 h2]
    refine intervalIntegral.integral_congr fun β1 _ => ?_
    exact (intervalIntegral.integral_sub
      ((hG1.comp (continuous_const.prodMk continuous_id)).intervalIntegrable (-δ) δ)
      ((hG2.comp (continuous_const.prodMk continuous_id)).intervalIntegrable (-δ) δ)).symm
  rw [hsub_int]
  have houter : ∀ β1 ∈ Set.uIoc (-δ) δ,
      ‖∫ β2 in (-δ)..δ, (G1 β1 β2 - G2 β1 β2)‖ ≤ (2 * δ) * E := by
    intro β1 hβ1
    rw [Set.uIoc_of_le (by linarith)] at hβ1
    have hinner := intervalIntegral.norm_integral_le_of_norm_le_const (a := -δ) (b := δ) (C := E)
      (f := fun β2 => G1 β1 β2 - G2 β1 β2) fun β2 hβ2 => by
        rw [Set.uIoc_of_le (by linarith)] at hβ2
        exact hbound β1 ⟨hβ1.1.le, hβ1.2⟩ β2 ⟨hβ2.1.le, hβ2.2⟩
    have hlen : |δ - -δ| = 2 * δ := by rw [abs_of_pos (by linarith)]; ring
    rw [hlen, mul_comm] at hinner
    exact hinner
  have hfinal := intervalIntegral.norm_integral_le_of_norm_le_const (a := -δ) (b := δ)
    (C := (2 * δ) * E) houter
  have hlen : |δ - -δ| = 2 * δ := by rw [abs_of_pos (by linarith)]; ring
  rw [hlen] at hfinal
  linarith

private lemma major_arc_cubing_error {C_sw : ℝ} (hC_pos : 0 < C_sw)
    (hSW_bound : ∀ (z : ZS3), IsPrimary z → 10000 ≤ qnorm z →
      ∀ (q : ℕ), 1 ≤ q → (q : ℝ) ≤ (Real.log (qnorm z : ℝ)) ^ (20 : ℝ) →
      ∀ (u1 u2 v1 v2 : ℤ),
        z.re / 3 - (boxHalfWidth z : ℤ) ≤ u1 → u1 ≤ u2 → u2 ≤ z.re / 3 + (boxHalfWidth z : ℤ) →
        z.im / 3 - (boxHalfWidth z : ℤ) ≤ v1 → v1 ≤ v2 → v2 ≤ z.im / 3 + (boxHalfWidth z : ℤ) →
      ∀ (b : ZS3), IsCoprime b (q : ZS3) →
        |(∑ x ∈ (rectBox u1 u2 v1 v2).filter (fun x => (q : ZS3) ∣ x - b), qLambda x) -
          (Real.sqrt 3 / (Real.log (2 + Real.sqrt 3) * (qTotientNat q : ℝ))) *
            (((u2 - u1 + 1 : ℤ) : ℝ) * ((v2 - v1 + 1 : ℤ) : ℝ))| ≤
          C_sw * (qnorm z : ℝ) / (Real.log (qnorm z : ℝ)) ^ (200 : ℝ))
    {z : ZS3} (hz : IsPrimary z) (hN160k : 160000 ≤ qnorm z)
    (hQ_ge1 : 1 ≤ circleQ z)
    (hlog162 : (Real.log (qnorm z : ℝ)) ^ 162 ≤ (1 / 10000 : ℝ) * Real.sqrt (qnorm z : ℝ))
    {q a1 a2 : ℕ} (hq1 : 1 ≤ q) (hqQ : q ≤ circleQ z)
    {β1 β2 : ℝ} (hβ1 : |β1| ≤ circleDelta z) (hβ2 : |β2| ≤ circleDelta z) :
    ‖(primeExpSum z ((a1 : ℝ) / (q : ℝ) + β1) ((a2 : ℝ) / (q : ℝ) + β2)) ^ 3 *
        e2 (-((a1 : ℝ) / (q : ℝ) + β1)) (-((a2 : ℝ) / (q : ℝ) + β2)) z -
      (majorMainTerm z q a1 a2 β1 β2) ^ 3 *
        e2 (-((a1 : ℝ) / (q : ℝ) + β1)) (-((a2 : ℝ) / (q : ℝ) + β2)) z‖ ≤
      3 * (max 1 densityConst) ^ 2 * (1 + 4 * C_sw) * (qnorm z : ℝ) ^ 3 /
        (Real.log (qnorm z : ℝ)) ^ 118 := by
  have hN10k : 10000 ≤ qnorm z := by omega
  set N : ℝ := (qnorm z : ℝ)
  set Llog : ℝ := Real.log N
  set Q : ℕ := circleQ z
  set K0 : ℝ := max 1 densityConst
  have hK0_ge1 : 1 ≤ K0 := le_max_left _ _
  have hK0_geD : densityConst ≤ K0 := le_max_right _ _
  have hN_pos : 0 < N := by dsimp [N]; exact_mod_cast (by omega : 0 < qnorm z)
  have hM400 : (400 : ℝ) ≤ Real.sqrt N := by
    have := Real.sqrt_le_sqrt (show (160000 : ℝ) ≤ N by dsimp [N]; exact_mod_cast hN160k)
    rwa [show (160000 : ℝ) = 400 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at this
  have hlog_ge1 : 1 ≤ Llog := by
    have h1 : Real.exp 1 ≤ N := by
      have : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
      have : (160000 : ℝ) ≤ N := by dsimp [N]; exact_mod_cast hN160k
      linarith
    have := Real.log_le_log (Real.exp_pos 1) h1
    rwa [Real.log_exp] at this
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
  have hQ_le_log20 : (Q : ℝ) ≤ Llog ^ 20 := Nat.floor_le (pow_nonneg (by linarith) 20)
  set Sval : ℂ := primeExpSum z ((a1 : ℝ) / (q : ℝ) + β1) ((a2 : ℝ) / (q : ℝ) + β2)
  set Mval : ℂ := majorMainTerm z q a1 a2 β1 β2
  have hpt := major_arc_approx_pointwise (a1 := a1) (a2 := a2)
    hC_pos hSW_bound hz hN10k hq1 hqQ hβ1 hβ2
  have hpartA : 3 * ((8 * (q + 1) + 1 : ℕ) : ℝ) ^ 2 * ((Nat.log 2 (qnorm z) + 1 : ℕ) : ℝ) *
      Llog ≤ N / Llog ^ 120 := by
    have hq_le : (q : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hqQ
    have hQ1 : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ_ge1
    have h8q : ((8 * (q + 1) + 1 : ℕ) : ℝ) ≤ 17 * (Q : ℝ) := by push_cast; linarith
    have h8q2 : ((8 * (q + 1) + 1 : ℕ) : ℝ) ^ 2 ≤ 289 * Llog ^ 40 := by
      have h1 : ((8 * (q + 1) + 1 : ℕ) : ℝ) ^ 2 ≤ (17 * (Q : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) h8q 2
      have h2 : (Q : ℝ) ^ 2 ≤ (Llog ^ 20) ^ 2 := pow_le_pow_left₀ hQ_pos.le hQ_le_log20 2
      have h3 : (17 * (Q : ℝ)) ^ 2 = 289 * (Q : ℝ) ^ 2 := by ring
      have h4 : (Llog ^ 20) ^ 2 = Llog ^ 40 := by ring
      linarith
    have hlog2_le : ((Nat.log 2 (qnorm z) + 1 : ℕ) : ℝ) ≤ 3 * Llog := by
      have h2pow : (2 : ℝ) ^ (Nat.log 2 (qnorm z)) ≤ N := by
        dsimp [N]; exact_mod_cast Nat.pow_log_le_self 2 (by omega : qnorm z ≠ 0)
      have hl := Real.log_le_log (pow_pos (by norm_num : (0 : ℝ) < 2) _) h2pow
      rw [Real.log_pow] at hl
      have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by
        have h1 : Real.exp (1 / 2 : ℝ) < 2 := by
          have hb := Real.exp_bound (x := (1 / 2 : ℝ)) (n := 4) (by norm_num) (by norm_num)
          simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hb
          have hup := (abs_le.mp hb).2
          norm_num at hup; linarith
        have := Real.log_lt_log (Real.exp_pos _) h1
        rwa [Real.log_exp] at this
      push_cast
      nlinarith only [hl, hlog2, hlog_ge1, Nat.cast_nonneg (α := ℝ) (Nat.log 2 (qnorm z))]
    have hmul1 : 3 * ((8 * (q + 1) + 1 : ℕ) : ℝ) ^ 2 * ((Nat.log 2 (qnorm z) + 1 : ℕ) : ℝ) *
        Llog ≤ 10000 * Llog ^ 42 := by
      have ha : 3 * ((8 * (q + 1) + 1 : ℕ) : ℝ) ^ 2 ≤ 3 * (289 * Llog ^ 40) := by linarith
      have hb : ((Nat.log 2 (qnorm z) + 1 : ℕ) : ℝ) * Llog ≤ (3 * Llog) * Llog :=
        mul_le_mul_of_nonneg_right hlog2_le (by linarith)
      have hprod := mul_le_mul ha hb (by positivity) (by positivity)
      have hpow_nn : 0 ≤ Llog ^ 42 := by positivity
      linarith
    have hsqrt_le : Real.sqrt N ≤ N := by
      have hsq := Real.mul_self_sqrt hN_pos.le
      nlinarith only [hsq, hM400]
    rw [le_div_iff₀ (by positivity)]
    have hpow162 : (10000 * Llog ^ 42) * Llog ^ 120 = 10000 * Llog ^ 162 := by ring
    have h1 : 3 * ((8 * (q + 1) + 1 : ℕ) : ℝ) ^ 2 * ((Nat.log 2 (qnorm z) + 1 : ℕ) : ℝ) *
        Llog * Llog ^ 120 ≤ (10000 * Llog ^ 42) * Llog ^ 120 :=
      mul_le_mul_of_nonneg_right hmul1 (by positivity)
    linarith
  have hpartB : (q : ℝ) ^ 2 * (C_sw * N / Llog ^ (200 : ℝ)) * (1 + (Q : ℝ)) ^ 2 ≤
      4 * C_sw * N / Llog ^ 120 := by
    have hq_le : (q : ℝ) ≤ Llog ^ 20 := le_trans (by exact_mod_cast hqQ) hQ_le_log20
    have h1Q : 1 + (Q : ℝ) ≤ 2 * Llog ^ 20 := by
      have hL20 : 1 ≤ Llog ^ 20 := one_le_pow₀ hlog_ge1
      linarith
    have hq2 : (q : ℝ) ^ 2 ≤ Llog ^ 40 := by
      have := pow_le_pow_left₀ (Nat.cast_nonneg _) hq_le 2
      calc (q : ℝ) ^ 2 ≤ (Llog ^ 20) ^ 2 := this
        _ = Llog ^ 40 := by ring
    have h1Q2 : (1 + (Q : ℝ)) ^ 2 ≤ 4 * Llog ^ 40 := by
      have := pow_le_pow_left₀ (by positivity) h1Q 2
      calc (1 + (Q : ℝ)) ^ 2 ≤ (2 * Llog ^ 20) ^ 2 := this
        _ = 4 * Llog ^ 40 := by ring
    have hprod : (q : ℝ) ^ 2 * (1 + (Q : ℝ)) ^ 2 ≤ 4 * Llog ^ 80 := by
      have := mul_le_mul hq2 h1Q2 (by positivity) (by positivity)
      calc (q : ℝ) ^ 2 * (1 + (Q : ℝ)) ^ 2 ≤ Llog ^ 40 * (4 * Llog ^ 40) := this
        _ = 4 * Llog ^ 80 := by ring
    have hrp : Llog ^ (200 : ℝ) = Llog ^ (200 : ℕ) := by
      rw [show (200 : ℝ) = ((200 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [hrp]
    have hfac : (q : ℝ) ^ 2 * (C_sw * N / Llog ^ 200) * (1 + (Q : ℝ)) ^ 2 =
        ((q : ℝ) ^ 2 * (1 + (Q : ℝ)) ^ 2) * (C_sw * N / Llog ^ 200) := by ring
    rw [hfac]
    have h1 := mul_le_mul_of_nonneg_right hprod (show 0 ≤ C_sw * N / Llog ^ 200 by positivity)
    have h2 : 4 * Llog ^ 80 * (C_sw * N / Llog ^ 200) = 4 * C_sw * N / Llog ^ 120 := by
      have hne : Llog ≠ 0 := by linarith
      field_simp [hne]
    linarith
  have hdiff_SM : ‖Sval - Mval‖ ≤ (1 + 4 * C_sw) * N / Llog ^ 120 := by
    have : N / Llog ^ 120 + 4 * C_sw * N / Llog ^ 120 = (1 + 4 * C_sw) * N / Llog ^ 120 := by ring
    linarith
  have hS_norm : ‖Sval‖ ≤ K0 * N * Llog := by
    have h1 := norm_primeExpSum_le hz hN10k ((a1 : ℝ) / (q : ℝ) + β1) ((a2 : ℝ) / (q : ℝ) + β2)
    have h2 : (1 : ℝ) * (N * Llog) ≤ K0 * (N * Llog) :=
      mul_le_mul_of_nonneg_right hK0_ge1 (mul_nonneg hN_pos.le (by linarith))
    linarith
  have hM_norm : ‖Mval‖ ≤ K0 * N * Llog := by
    have h1 := norm_majorMainTerm_le (z := z) (a1 := a1) (a2 := a2) hq1 β1 β2
    have hcard : ((primeBox z).card : ℝ) ≤ N := by
      rw [card_primeBox]
      have hL : (boxHalfWidth z : ℝ) ≤ Real.sqrt N / 100 := Nat.floor_le (by positivity)
      have h2 : (2 * (boxHalfWidth z : ℝ) + 1) ≤ Real.sqrt N := by linarith
      have hsq : ((2 * boxHalfWidth z + 1 : ℕ) : ℝ) ^ 2 ≤ (Real.sqrt N) ^ 2 := by
        have hcast : ((2 * boxHalfWidth z + 1 : ℕ) : ℝ) = 2 * (boxHalfWidth z : ℝ) + 1 := by
          push_cast; ring
        rw [hcast]
        exact pow_le_pow_left₀ (by positivity) h2 2
      rw [Real.sq_sqrt hN_pos.le] at hsq
      simpa [Nat.cast_pow] using hsq
    have h2 : densityConst * ((primeBox z).card : ℝ) ≤ K0 * N :=
      mul_le_mul hK0_geD hcard (Nat.cast_nonneg _) (by positivity)
    have h3 : (K0 * N) * 1 ≤ (K0 * N) * Llog :=
      mul_le_mul_of_nonneg_left hlog_ge1 (by positivity)
    linarith
  have hcube_id :
      Sval ^ 3 * e2 (-((a1 : ℝ) / (q : ℝ) + β1)) (-((a2 : ℝ) / (q : ℝ) + β2)) z -
        Mval ^ 3 * e2 (-((a1 : ℝ) / (q : ℝ) + β1)) (-((a2 : ℝ) / (q : ℝ) + β2)) z =
      (Sval - Mval) * (Sval ^ 2 + Sval * Mval + Mval ^ 2) *
        e2 (-((a1 : ℝ) / (q : ℝ) + β1)) (-((a2 : ℝ) / (q : ℝ) + β2)) z := by ring
  change ‖Sval ^ 3 * e2 (-((a1 : ℝ) / (q : ℝ) + β1)) (-((a2 : ℝ) / (q : ℝ) + β2)) z -
    Mval ^ 3 * e2 (-((a1 : ℝ) / (q : ℝ) + β1)) (-((a2 : ℝ) / (q : ℝ) + β2)) z‖ ≤ _
  rw [hcube_id, norm_mul, norm_mul, norm_e2, mul_one]
  have hquad : ‖Sval ^ 2 + Sval * Mval + Mval ^ 2‖ ≤ 3 * (K0 * N * Llog) ^ 2 := by
    have h1 : ‖Sval ^ 2‖ ≤ (K0 * N * Llog) ^ 2 := by
      rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hS_norm 2
    have h2 : ‖Sval * Mval‖ ≤ (K0 * N * Llog) ^ 2 := by
      rw [norm_mul, sq]; exact mul_le_mul hS_norm hM_norm (norm_nonneg _) (by positivity)
    have h3 : ‖Mval ^ 2‖ ≤ (K0 * N * Llog) ^ 2 := by
      rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hM_norm 2
    calc ‖Sval ^ 2 + Sval * Mval + Mval ^ 2‖
        ≤ ‖Sval ^ 2 + Sval * Mval‖ + ‖Mval ^ 2‖ := norm_add_le _ _
      _ ≤ ‖Sval ^ 2‖ + ‖Sval * Mval‖ + ‖Mval ^ 2‖ := by linarith [norm_add_le (Sval ^ 2) (Sval * Mval)]
      _ ≤ 3 * (K0 * N * Llog) ^ 2 := by linarith
  have hmul := mul_le_mul hdiff_SM hquad (norm_nonneg _) (by positivity)
  have hsimp : ((1 + 4 * C_sw) * N / Llog ^ 120) * (3 * (K0 * N * Llog) ^ 2) =
      3 * K0 ^ 2 * (1 + 4 * C_sw) * N ^ 3 / Llog ^ 118 := by
    have hne : Llog ≠ 0 := by linarith
    field_simp [hne]
  linarith

theorem major_arcs_lower_bound (hSW : BoxSiegelWalfiszProp) :
    ∃ c_maj : ℝ, 0 < c_maj ∧ ∃ N_maj : ℕ, 10000 ≤ N_maj ∧
      ∀ z : ZS3, IsPrimary z → (z.re + z.im) % 2 ≠ 0 → N_maj ≤ qnorm z →
        c_maj * (qnorm z : ℝ) ^ 2 ≤
          (∫ t1 in (0 : ℝ)..1, ∫ t2 in (0 : ℝ)..1,
            if (t1, t2) ∈ majorUnion (circleQ z) (circleDelta z) then
              (primeExpSum z t1 t2) ^ 3 * e2 (-t1) (-t2) z
            else 0).re := by
  rcases hSW 20 200 (by norm_num) (by norm_num) with ⟨C_sw, hC_pos, hSW_bound⟩
  set c_main : ℝ := densityConst ^ 3 * (1 / 5) * (1 / (64 * (200 : ℝ) ^ 4))
  have hc_main_pos : 0 < c_main := by
    dsimp [c_main]; have := densityConst_pos; positivity
  set K0 : ℝ := max 1 densityConst
  have hK0_ge1 : 1 ≤ K0 := le_max_left _ _
  have hK0_geD : densityConst ≤ K0 := le_max_right _ _
  set C_err : ℝ := 12 * K0 ^ 2 * (1 + 4 * C_sw)
  have hC_err_pos : 0 < C_err := by dsimp [C_err]; positivity
  -- Choose asymptotic thresholds
  rcases eventually_const_le_log_pow 20 (by omega) 1601 with ⟨N1, hN1⟩
  rcases eventually_log_pow_le_mul_sqrt 60 (by norm_num : (0 : ℝ) < 1 / 4) with ⟨N2, hN2⟩
  rcases eventually_log_pow_le_mul_sqrt 162 (by norm_num : (0 : ℝ) < 1 / 10000) with ⟨N3, hN3⟩
  rcases eventually_const_le_log_pow 18 (by omega) (2 * C_err / c_main) with ⟨N4, hN4⟩
  set N_maj : ℕ := max (max 160000 N1) (max N2 (max N3 N4))
  refine ⟨c_main / 2, by positivity, N_maj, by omega, fun z hz hpar hNz => ?_⟩
  have hN160k : 160000 ≤ qnorm z := le_trans (le_trans (le_max_left 160000 N1) (le_max_left _ _)) hNz
  have hN10k : 10000 ≤ qnorm z := by omega
  have hNz1 : N1 ≤ qnorm z := le_trans (le_trans (le_max_right 160000 N1) (le_max_left _ _)) hNz
  have hNz2 : N2 ≤ qnorm z := le_trans (le_trans (le_max_left N2 _) (le_max_right _ _)) hNz
  have hNz3 : N3 ≤ qnorm z :=
    le_trans (le_trans (le_max_left N3 N4) (le_trans (le_max_right N2 _) (le_max_right _ _))) hNz
  have hNz4 : N4 ≤ qnorm z :=
    le_trans (le_trans (le_max_right N3 N4) (le_trans (le_max_right N2 _) (le_max_right _ _))) hNz
  set N : ℝ := (qnorm z : ℝ)
  set Llog : ℝ := Real.log N
  set Q : ℕ := circleQ z
  set δ : ℝ := circleDelta z
  have hN_pos : 0 < N := by dsimp [N]; exact_mod_cast (by omega : 0 < qnorm z)
  have hM_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN_pos
  have hM400 : (400 : ℝ) ≤ Real.sqrt N := by
    have := Real.sqrt_le_sqrt (show (160000 : ℝ) ≤ N by dsimp [N]; exact_mod_cast hN160k)
    rwa [show (160000 : ℝ) = 400 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at this
  have hlog_ge1 : 1 ≤ Llog := by
    have h1 : Real.exp 1 ≤ N := by
      have : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
      have : (160000 : ℝ) ≤ N := by dsimp [N]; exact_mod_cast hN160k
      linarith
    have := Real.log_le_log (Real.exp_pos 1) h1
    rwa [Real.log_exp] at this
  have hQ_le_log20 : (Q : ℝ) ≤ Llog ^ 20 := Nat.floor_le (pow_nonneg (by linarith) 20)
  have hQ_ge1600 : 1600 ≤ Q := by
    have h1601 := hN1 (qnorm z) hNz1
    have hlt := Nat.lt_floor_add_one (Llog ^ 20)
    have h1 : (1600 : ℝ) < (Q : ℝ) := by dsimp [Q, circleQ]; linarith
    exact_mod_cast h1.le
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
  have hδ_pos : 0 < δ := div_pos hQ_pos hM_pos
  have hQ3_le : (Q : ℝ) ^ 3 ≤ (1 / 4 : ℝ) * Real.sqrt N := by
    have h1 : (Q : ℝ) ^ 3 ≤ (Llog ^ 20) ^ 3 := pow_le_pow_left₀ hQ_pos.le hQ_le_log20 3
    have h2 : (Llog ^ 20) ^ 3 = Llog ^ 60 := by ring
    have h3 := hN2 (qnorm z) hNz2
    linarith
  have hsep : 2 * δ * (Q : ℝ) ^ 2 < 1 := by
    have hrew : 2 * δ * (Q : ℝ) ^ 2 = 2 * (Q : ℝ) ^ 3 / Real.sqrt N := by
      dsimp [δ, circleDelta]; ring
    rw [hrew, div_lt_one hM_pos]
    linarith
  have hδ_lt_half : δ < 1 / 2 := by
    have hQ1 : (1 : ℝ) ≤ (Q : ℝ) ^ 2 := by
      have : (1600 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ_ge1600
      nlinarith
    nlinarith [hδ_pos]
  have hδ_large : 1 / (8 * δ ^ 2) ≤ (boxHalfWidth z : ℝ) ^ 2 / 8 := by
    have hL_ge : Real.sqrt N / 200 ≤ (boxHalfWidth z : ℝ) :=
      sqrt_qnorm_div_two_hundred_le_boxHalfWidth hN160k
    have hL2 : N / (200 : ℝ) ^ 2 ≤ (boxHalfWidth z : ℝ) ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) hL_ge 2
      rwa [div_pow, Real.sq_sqrt hN_pos.le] at this
    have hQ200 : (200 : ℝ) ≤ (Q : ℝ) := by
      have : (1600 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ_ge1600
      linarith
    have hδ_eq : 1 / (8 * δ ^ 2) = N / (8 * (Q : ℝ) ^ 2) := by
      have hδ_def : δ = (Q : ℝ) / Real.sqrt N := rfl
      rw [hδ_def, div_pow, Real.sq_sqrt hN_pos.le]
      field_simp [hQ_pos.ne', hN_pos.ne']
    rw [hδ_eq]
    have h1 : N / (8 * (Q : ℝ) ^ 2) ≤ N / (8 * (200 : ℝ) ^ 2) :=
      div_le_div_of_nonneg_left hN_pos.le (by positivity) (by nlinarith)
    linarith
  -- Step 1: rewrite majorUnion integral as sum over majorCenters Q of 2D integrals over [-δ, δ]^2
  let F : ℝ → ℝ → ℂ := fun t1 t2 => (primeExpSum z t1 t2) ^ 3 * e2 (-t1) (-t2) z
  have hF_cont : Continuous (fun p : ℝ × ℝ => F p.1 p.2) := by
    dsimp [F]
    refine ((continuous_primeExpSum z).pow 3).mul ?_
    unfold e2 e1; fun_prop
  have hF_per1 : ∀ t1 t2, F (t1 + 1) t2 = F t1 t2 := by
    intro t1 t2; dsimp [F]
    have hp1 : primeExpSum z (t1 + 1) t2 = primeExpSum z t1 t2 := by
      unfold primeExpSum
      refine Finset.sum_congr rfl fun x _ => ?_
      congr 1; unfold e2
      have : (t1 + 1) * (x.re : ℝ) + t2 * (x.im : ℝ) =
          (t1 * (x.re : ℝ) + t2 * (x.im : ℝ)) + (x.re : ℝ) := by ring
      rw [this, e1_add_int]
    have he1 : e2 (-(t1 + 1)) (-t2) z = e2 (-t1) (-t2) z := by
      unfold e2
      have : -(t1 + 1) * (z.re : ℝ) + -t2 * (z.im : ℝ) =
          (-t1 * (z.re : ℝ) + -t2 * (z.im : ℝ)) + ((-z.re : ℤ) : ℝ) := by push_cast; ring
      rw [this, e1_add_int]
    rw [hp1, he1]
  have hF_per2 : ∀ t1 t2, F t1 (t2 + 1) = F t1 t2 := by
    intro t1 t2; dsimp [F]
    have hp2 : primeExpSum z t1 (t2 + 1) = primeExpSum z t1 t2 := by
      unfold primeExpSum
      refine Finset.sum_congr rfl fun x _ => ?_
      congr 1; unfold e2
      have : t1 * (x.re : ℝ) + (t2 + 1) * (x.im : ℝ) =
          (t1 * (x.re : ℝ) + t2 * (x.im : ℝ)) + (x.im : ℝ) := by ring
      rw [this, e1_add_int]
    have he2 : e2 (-t1) (-(t2 + 1)) z = e2 (-t1) (-t2) z := by
      unfold e2
      have : -t1 * (z.re : ℝ) + -(t2 + 1) * (z.im : ℝ) =
          (-t1 * (z.re : ℝ) + -t2 * (z.im : ℝ)) + ((-z.im : ℤ) : ℝ) := by push_cast; ring
      rw [this, e1_add_int]
    rw [hp2, he2]
  have hsum_eq := integral_majorUnion_eq_sum F hF_cont hF_per1 hF_per2 Q hδ_pos hδ_lt_half hsep
  change c_main / 2 * N ^ 2 ≤
    (∫ t1 in (0 : ℝ)..1, ∫ t2 in (0 : ℝ)..1,
      if (t1, t2) ∈ majorUnion Q δ then F t1 t2 else 0).re
  rw [hsum_eq]
  -- Step 2: compute exact main term sum
  let mainSum : ℂ := ((densityConst : ℝ) : ℂ) ^ 3 * singularSeries Q z * singularIntegral2D z δ
  have hmain_eq :
      mainSum = ∑ c ∈ majorCenters Q,
        ∫ β1 in (-δ)..δ, ∫ β2 in (-δ)..δ,
          (majorMainTerm z c.1 c.2.1 c.2.2 β1 β2) ^ 3 *
            e2 (-((c.2.1 : ℝ) / (c.1 : ℝ) + β1)) (-((c.2.2 : ℝ) / (c.1 : ℝ) + β2)) z := by
    dsimp [mainSum]
    unfold singularSeries singularIntegral2D
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ => ?_
    set coeff : ℂ := ((densityConst : ℝ) : ℂ) ^ 3 *
      (localGaussSum c.1 c.2.1 c.2.2 / (qTotientNat c.1 : ℂ)) ^ 3 *
      e1 (-(((c.2.1 : ℤ) * z.re + (c.2.2 : ℤ) * z.im : ℤ) : ℝ) / (c.1 : ℝ))
    have hpull : coeff * (∫ β1 in (-δ)..δ, ∫ β2 in (-δ)..δ,
        (boxKernel z β1 β2) ^ 3 * e2 (-β1) (-β2) z) =
        ∫ β1 in (-δ)..δ, ∫ β2 in (-δ)..δ,
          coeff * ((boxKernel z β1 β2) ^ 3 * e2 (-β1) (-β2) z) := by
      simp_rw [← intervalIntegral.integral_const_mul]
    have hcoeff_eq : ((densityConst : ℝ) : ℂ) ^ 3 *
        ((localGaussSum c.1 c.2.1 c.2.2 / (qTotientNat c.1 : ℂ)) ^ 3 *
          e1 (-(((c.2.1 : ℤ) * z.re + (c.2.2 : ℤ) * z.im : ℤ) : ℝ) / (c.1 : ℝ))) = coeff := by
      dsimp [coeff]; ring
    rw [hcoeff_eq, hpull]
    refine intervalIntegral.integral_congr fun β1 _ => intervalIntegral.integral_congr fun β2 _ => ?_
    unfold majorMainTerm
    have he2_fac :
        e2 (-((c.2.1 : ℝ) / (c.1 : ℝ) + β1)) (-((c.2.2 : ℝ) / (c.1 : ℝ) + β2)) z =
        e1 (-(((c.2.1 : ℤ) * z.re + (c.2.2 : ℤ) * z.im : ℤ) : ℝ) / (c.1 : ℝ)) * e2 (-β1) (-β2) z := by
      unfold e2; rw [← e1_add]; congr 1; push_cast; ring
    rw [he2_fac]; dsimp [coeff]; ring
  -- Step 3: lower bound mainSum.re ≥ c_main * N^2
  have hmain_low : c_main * N ^ 2 ≤ mainSum.re := by
    have hSS := singularSeries_lower_bound Q hQ_ge1600 z hpar
    have hSI := singularIntegral2D_lower_bound hN160k hδ_pos hδ_lt_half.le hδ_large
    have hre : mainSum.re = densityConst ^ 3 * (singularSeries Q z).re * (singularIntegral2D z δ).re := by
      dsimp [mainSum]
      have hd : (((densityConst : ℝ) : ℂ) ^ 3) = ((densityConst ^ 3 : ℝ) : ℂ) := by push_cast; rfl
      rw [hd, Complex.mul_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        hSS.2, hSI.2]
      ring
    rw [hre]
    have h1 : densityConst ^ 3 * (1 / 5 : ℝ) ≤ densityConst ^ 3 * (singularSeries Q z).re :=
      mul_le_mul_of_nonneg_left hSS.1 (pow_nonneg densityConst_pos.le 3)
    have h2 := mul_le_mul h1 hSI.1 (by positivity) (by linarith [show 0 < densityConst ^ 3 * (1 / 5 : ℝ) by have := densityConst_pos; positivity])
    dsimp [c_main]
    linarith
  -- Step 4: pointwise cubing error bound on each major arc
  have herr_point : ∀ c ∈ majorCenters Q, ∀ β1 ∈ Set.Icc (-δ) δ, ∀ β2 ∈ Set.Icc (-δ) δ,
      ‖F ((c.2.1 : ℝ) / (c.1 : ℝ) + β1) ((c.2.2 : ℝ) / (c.1 : ℝ) + β2) -
        (majorMainTerm z c.1 c.2.1 c.2.2 β1 β2) ^ 3 *
          e2 (-((c.2.1 : ℝ) / (c.1 : ℝ) + β1)) (-((c.2.2 : ℝ) / (c.1 : ℝ) + β2)) z‖ ≤
      3 * K0 ^ 2 * (1 + 4 * C_sw) * N ^ 3 / Llog ^ 118 := by
    intro c hc β1 hβ1 β2 hβ2
    simp only [majorCenters, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
      Finset.mem_range] at hc
    exact major_arc_cubing_error hC_pos hSW_bound hz hN160k (by omega) (hN3 (qnorm z) hNz3)
      hc.1.1.1 hc.1.1.2 (abs_le.mpr hβ1) (abs_le.mpr hβ2)
  -- Step 5: integrate the error over all major arcs
  set E_pt : ℝ := 3 * K0 ^ 2 * (1 + 4 * C_sw) * N ^ 3 / Llog ^ 118
  have hE_pt_nn : 0 ≤ E_pt := by dsimp [E_pt]; positivity
  have hdiff_total :
      ‖(∑ c ∈ majorCenters Q, ∫ β1 in (-δ)..δ, ∫ β2 in (-δ)..δ,
          F ((c.2.1 : ℝ) / (c.1 : ℝ) + β1) ((c.2.2 : ℝ) / (c.1 : ℝ) + β2)) - mainSum‖ ≤
      C_err * N ^ 2 / Llog ^ 18 := by
    rw [hmain_eq, ← Finset.sum_sub_distrib]
    have harc_err : ∀ c ∈ majorCenters Q,
        ‖(∫ β1 in (-δ)..δ, ∫ β2 in (-δ)..δ,
            F ((c.2.1 : ℝ) / (c.1 : ℝ) + β1) ((c.2.2 : ℝ) / (c.1 : ℝ) + β2)) -
          (∫ β1 in (-δ)..δ, ∫ β2 in (-δ)..δ,
            (majorMainTerm z c.1 c.2.1 c.2.2 β1 β2) ^ 3 *
              e2 (-((c.2.1 : ℝ) / (c.1 : ℝ) + β1)) (-((c.2.2 : ℝ) / (c.1 : ℝ) + β2)) z)‖ ≤
        (2 * δ) ^ 2 * E_pt := by
      intro c hc
      let G1 : ℝ → ℝ → ℂ := fun β1 β2 =>
        F ((c.2.1 : ℝ) / (c.1 : ℝ) + β1) ((c.2.2 : ℝ) / (c.1 : ℝ) + β2)
      let G2 : ℝ → ℝ → ℂ := fun β1 β2 =>
        (majorMainTerm z c.1 c.2.1 c.2.2 β1 β2) ^ 3 *
          e2 (-((c.2.1 : ℝ) / (c.1 : ℝ) + β1)) (-((c.2.2 : ℝ) / (c.1 : ℝ) + β2)) z
      have hG1_cont : Continuous (fun p : ℝ × ℝ => G1 p.1 p.2) := by
        change Continuous ((fun p : ℝ × ℝ => F p.1 p.2) ∘
          fun p : ℝ × ℝ => ((c.2.1 : ℝ) / (c.1 : ℝ) + p.1, (c.2.2 : ℝ) / (c.1 : ℝ) + p.2))
        exact hF_cont.comp (by fun_prop)
      have hG2_cont : Continuous (fun p : ℝ × ℝ => G2 p.1 p.2) := by
        dsimp [G2]; unfold majorMainTerm
        refine (((continuous_const.mul (continuous_boxKernel z)).pow 3).mul ?_)
        unfold e2 e1; fun_prop
      exact norm_sub_integral2D_le G1 G2 hG1_cont hG2_cont hδ_pos (herr_point c hc)
    calc ‖∑ c ∈ majorCenters Q, _‖
        ≤ ∑ c ∈ majorCenters Q, ‖_‖ := norm_sum_le _ _
      _ ≤ ∑ _c ∈ majorCenters Q, ((2 * δ) ^ 2 * E_pt) := Finset.sum_le_sum harc_err
      _ = ((majorCenters Q).card : ℝ) * ((2 * δ) ^ 2 * E_pt) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Q : ℝ) ^ 3 * ((2 * δ) ^ 2 * E_pt) := by
          have hcard : ((majorCenters Q).card : ℝ) ≤ (Q : ℝ) ^ 3 := by
            exact_mod_cast card_majorCenters_le Q
          exact mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = (Q : ℝ) ^ 5 * (4 / N) * E_pt := by
          dsimp [δ, circleDelta]
          rw [mul_pow, div_pow, Real.sq_sqrt hN_pos.le]
          ring
      _ ≤ (Llog ^ 20) ^ 5 * (4 / N) * E_pt := by
          have hQ5 : (Q : ℝ) ^ 5 ≤ (Llog ^ 20) ^ 5 := pow_le_pow_left₀ hQ_pos.le hQ_le_log20 5
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hQ5 (by positivity)) hE_pt_nn
      _ = C_err * N ^ 2 / Llog ^ 18 := by
          dsimp [E_pt, C_err]
          have hne : Llog ≠ 0 := by linarith
          field_simp [hne, hN_pos.ne']; ring
  -- Step 6: compare error with (c_main / 2) * N^2
  have herr_small : C_err * N ^ 2 / Llog ^ 18 ≤ (c_main / 2) * N ^ 2 := by
    have hlog18 := hN4 (qnorm z) hNz4
    have h1 : C_err / Llog ^ 18 ≤ c_main / 2 := by
      rw [div_le_iff₀ (by positivity)]
      have := (div_le_iff₀ hc_main_pos).mp hlog18
      linarith
    have h2 := mul_le_mul_of_nonneg_right h1 (pow_nonneg hN_pos.le 2)
    simpa [div_mul_eq_mul_div] using h2
  have hre_diff :
      |((∑ c ∈ majorCenters Q, ∫ β1 in (-δ)..δ, ∫ β2 in (-δ)..δ,
          F ((c.2.1 : ℝ) / (c.1 : ℝ) + β1) ((c.2.2 : ℝ) / (c.1 : ℝ) + β2)).re) - mainSum.re| ≤
      C_err * N ^ 2 / Llog ^ 18 := by
    set totSum : ℂ := ∑ c ∈ majorCenters Q, ∫ β1 in (-δ)..δ, ∫ β2 in (-δ)..δ,
      F ((c.2.1 : ℝ) / (c.1 : ℝ) + β1) ((c.2.2 : ℝ) / (c.1 : ℝ) + β2)
    have h1 : |totSum.re - mainSum.re| = |(totSum - mainSum).re| := by rw [Complex.sub_re]
    rw [h1]
    exact (Complex.abs_re_le_norm (totSum - mainSum)).trans hdiff_total
  have hlo := (abs_le.mp (hre_diff.trans herr_small)).1
  linarith only [hmain_low, hlo]

end ZS3Mitsui
