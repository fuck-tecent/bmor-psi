import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Slope
import Mathlib.Tactic
import Conjectures.ArxivProblems.KrzyzCoefficients.Part10

/-
Mira and contributors, Krzyz coefficient conjecture.
https://github.com/Mira-Cult/math/tree/7f4b795ce07c9d5318fa052b767281559d46b321/notes/analysis/krzyz/lean

MIT License

Copyright (c) 2026 Mira and the respective contributors

Permission is hereby granted, free of charge, to any person obtaining a copy of this software and
associated documentation files (the 'Software'), to deal in the Software without restriction, including
without limitation the rights to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is furnished to do so, subject to the
following conditions:

The above copyright notice and this permission notice shall be included in all copies or substantial
portions of the Software.

THE SOFTWARE IS PROVIDED 'AS IS', WITHOUT WARRANTY OF ANY KIND, EXPRESS OR IMPLIED, INCLUDING BUT NOT
LIMITED TO THE WARRANTIES OF MERCHANTABILITY, FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO
EVENT SHALL THE AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER LIABILITY, WHETHER
IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM, OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE
USE OR OTHER DEALINGS IN THE SOFTWARE.
-/

/- Original module Krzyz.JetExtremal. -/
section SourceJetExtremal

/-!
# Attainment from finite jets

After rotating the output to make the constant coefficient positive, the
degree-n jet supplies a configuration with at most dimension n atoms.
The mass cutoff excludes every configuration above the cutoff from the
range of interest, which starts at the value 2/e achieved by the model.
Thus a finite union of compact coefficient images contains every competing
value in that range. The maximum has a positive mass and so is admissible.
-/

open Set Krzyz.Trace

section
noncomputable section
namespace Krzyz.Jet

variable {n : ℕ} {L : ℝ} {f : ℂ → ℂ}

private def gains (n : ℕ) (L : ℝ) : Set ℝ :=
  ⋃ k ∈ Iic (dimension n), gain n '' domain k L

private theorem compact_gains (n : ℕ) (L : ℝ) : IsCompact (gains n L) :=
  (finite_Iic (dimension n)).isCompact_biUnion fun k _ =>
    (compact_domain k L).image (continuous_gain n k)

/-- The phase adjustment preserves the coefficient norm. Only the zeroth
coefficient needs to be normalized for the finite jet hypothesis. -/
private theorem normalize_output (n : ℕ) (hf : Admissible f) :
    ∃ g, Admissible g ∧ g 0 = (‖g 0‖ : ℂ) ∧ ‖coeff n g‖ = ‖coeff n f‖ := by
  have h₀ := (hf.2 0 (Metric.mem_ball_self zero_lt_one)).1
  let ζ : ℂ := (‖f 0‖ : ℂ) / f 0
  have hζ : ‖ζ‖ = 1 := by
    rw [show ζ = (‖f 0‖ : ℂ) / f 0 from rfl, norm_div,
      Complex.norm_of_nonneg (norm_nonneg _), div_self h₀.ne']
  refine ⟨fun z => ζ * f z, ?_, ?_, ?_⟩
  · simpa only [one_mul] using admissible_rotate hf hζ (norm_one (α := ℂ))
  · rw [norm_mul, hζ, one_mul]
    exact div_mul_cancel₀ _ (norm_pos_iff.mp h₀)
  · rw [coeff_const_mul, norm_mul, hζ, one_mul]

private theorem mem_gains (cut : Cutoff n L) (h : AtomicJets) (hf : Admissible f)
    (hbig : 2 / Real.exp 1 ≤ ‖coeff n f‖) : ‖coeff n f‖ ∈ gains n L := by
  obtain ⟨g, hg, h₀, hc⟩ := normalize_output n hf
  obtain ⟨k, hk, v, m, hv, hm, hjet⟩ := h n g hg h₀
  have he : gain n (v, m) = ‖coeff n f‖ := by
    change ‖coeff n (atomFn 1 v m)‖ = _
    rw [← hjet n le_rfl, hc]
  have hm' : ∀ j, 0 ≤ m j := fun j => (hm j).le
  have hL : ∑ j, m j < L := by
    apply lt_of_not_ge
    intro hmass
    exact (cut k v m hv hm' hmass).not_ge (hbig.trans_eq he.symm)
  exact mem_iUnion₂.mpr ⟨k, hk, (v, m), ⟨hv, hm', hL.le⟩, he⟩

/-- Attainment for the strict admissible class. This argument requires
neither the representation of every maximizer nor the sharp upper bound. -/
theorem exists_extremal (hn : 1 ≤ n) (h : AtomicJets) : ∃ f, IsExtremal n f := by
  obtain ⟨L, cut⟩ := exists_cutoff n
  have hbase : 2 / Real.exp 1 ∈ gains n L := by
    have hr : IsRotation n (model n 1 1) :=
      ⟨1, 1, norm_one, norm_one, fun _ _ => rfl⟩
    rw [← norm_coeff_of_rotation hn hr]
    exact mem_gains cut h (model_admissible hn norm_one norm_one)
      (norm_coeff_of_rotation hn hr).ge
  obtain ⟨M, hM, hmax⟩ := (compact_gains n L).exists_isGreatest ⟨_, hbase⟩
  obtain ⟨k, -, p, hp, rfl⟩ := mem_iUnion₂.mp hM
  have hlower : 2 / Real.exp 1 ≤ gain n p := hmax hbase
  have hm : ∃ j, 0 < p.2 j := by
    by_contra! hz
    have he : p.2 = 0 := funext fun j => le_antisymm (hz j) (hp.2.1 j)
    have hzero : gain n p = 0 := by
      change gain n (p.1, p.2) = 0
      rw [he, gain_zero hn]
    exact (show 0 < 2 / Real.exp 1 by positivity).not_ge (hlower.trans_eq hzero)
  refine ⟨atomFn 1 p.1 p.2, atomFn_admissible 1 p.1 p.2 norm_one hp.1 hp.2.1 hm, ?_⟩
  intro g hg
  rcases le_total ‖coeff n g‖ (2 / Real.exp 1) with hsmall | hbig
  · exact hsmall.trans hlower
  · exact hmax (mem_gains cut h hg hbig)

/-- Attainment in the non-strict convention as well. A function attaining
unit norm in the disk has zero coefficient at every positive degree. -/
theorem attainment (hn : 1 ≤ n) (h : AtomicJets) : Published.Attainment n := by
  obtain ⟨f, hf, hmax⟩ := exists_extremal hn h
  refine ⟨f, Published.of_admissible hf, ?_⟩
  intro g hg
  rcases Published.strict_or_zero hn hg with ha | hz
  · exact hmax g ha
  · rw [hz, norm_zero]
    exact norm_nonneg _

end Krzyz.Jet
end
end

end SourceJetExtremal

/- Original module Krzyz.JetRepresentation. -/
section SourceJetRepresentation

/-!
# Recovering the extremizer from its finite jets

The same first variation bounds the number of atoms in every sufficiently
long jet. Compactness then gives one set of parameters realizing all the
coefficients. Taylor's formula identifies the original function on the
whole disk, including in the equality case.
-/

open Set Krzyz.Trace
section
namespace Krzyz.Jet

theorem disk_eq_of_coeff {f g : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hg : DifferentiableOn ℂ g (Metric.ball 0 1))
    (he : ∀ j, coeff j f = coeff j g) :
    EqOn f g (Metric.ball 0 1) := by
  intro z hz
  rw [← Complex.taylorSeries_eq_on_ball hf hz, ← Complex.taylorSeries_eq_on_ball hg hz]
  refine tsum_congr fun j => ?_
  have hh : iteratedDeriv j f 0 = iteratedDeriv j g 0 :=
    (div_left_inj' (by exact_mod_cast (Nat.factorial_ne_zero j) : (j.factorial : ℂ) ≠ 0)).mp (he j)
  rw [hh]

theorem represents_maxima {n : ℕ} (hn : 1 ≤ n) (hj : AtomicJets) :
    RepresentsMaxima n := by
  intro f hf hnorm
  obtain ⟨L, cut⟩ := exists_cutoff n
  obtain ⟨k, hk, p, hp, he⟩ := match_all (small_jets hn hj hf hnorm cut)
  have eq := disk_eq_of_coeff hf.1.1
    (atomFn_analyticOn (ξ := 1) p.1 p.2 hp.1).differentiableOn he
  obtain ⟨j, hjk, -, ⟨a⟩⟩ := compress hp.1 hp.2.1
  let b : Atoms j f :=
    ⟨a.node, a.distinct, a.unit, a.mass, a.positive, fun z hz =>
      (eq hz).trans (a.repr z hz)⟩
  have hjpos : 1 ≤ j := by
    by_contra! hh
    obtain rfl : j = 0 := by omega
    have he₀ := b.repr 0 (Metric.mem_ball_self zero_lt_one)
    simp only [Finset.univ_eq_empty, Finset.sum_empty, neg_zero, Complex.exp_zero] at he₀
    have hl := (hf.1.2 0 (Metric.mem_ball_self zero_lt_one)).2
    simp [he₀] at hl
  exact ⟨j, hjpos, hjk.trans hk, ⟨b⟩⟩

end Krzyz.Jet
end

end SourceJetRepresentation

/- Original module Krzyz.ClassicalInputs. -/
section SourceClassicalInputs

/-!
# The published normalization

Finite Taylor data give both classical extremal results in precisely
the non-strict convention of the Introduction to MSUV15. The proof of
the coefficient bound uses the strict formulations directly.
-/

section
noncomputable section
namespace Krzyz.Jet

theorem representation {n : ℕ} (hn : 1 ≤ n) (hj : AtomicJets) :
    Published.Representation n := by
  intro f hf h0 hmax
  obtain ⟨g, hg⟩ := exists_extremal hn hj
  have hp : 0 < ‖coeff n g‖ :=
    lt_of_lt_of_le (by positivity) (lower_of_extremal hn hg)
  obtain ⟨ζ, u, -, -, hG, hnorm⟩ := exists_normalization hn hg hp
  let G := fun z => ζ * g (u * z)
  obtain ⟨c, hc, hpow⟩ := unit_nth_root (w := -1) hn (by simp)
  have rotate (v : ℂ → ℂ) (hv : Admissible v) : Admissible (fun z => v (c * z)) := by
    simpa only [one_mul] using admissible_rotate hv (norm_one (α := ℂ)) hc
  have hle : ‖coeff n G‖ ≤ (coeff n f).re := by
    have hm := hmax _ (Published.of_admissible (rotate G hG.1))
      (by simpa only [G, mul_zero] using hnorm.1)
    rw [coeff_scale hG.1.1 hc.le, hpow, hnorm.2] at hm
    simpa only [neg_one_mul, neg_neg, Complex.ofReal_re] using hm
  have ha : Admissible f := by
    rcases Published.strict_or_zero hn hf with h|h
    · exact h
    · rw [h, Complex.zero_re] at hle
      exact False.elim ((hp.trans_le (hG.2 g hg.1)).not_ge hle)
  let v := fun z => f (c * z)
  have hv : coeff n v = -coeff n f := by
    rw [show v = (fun z => f (c * z)) from rfl, coeff_scale ha.1 hc.le, hpow, neg_one_mul]
  have hnv : ‖coeff n v‖ = ‖coeff n f‖ := by rw [hv, norm_neg]
  have hev : IsExtremal n v := by
    refine ⟨rotate f ha, fun w hw => ?_⟩
    rw [hnv]
    exact (hG.2 w hw).trans (hle.trans (Complex.re_le_norm _))
  have hreal : (coeff n f).re = ‖coeff n f‖ :=
    (Complex.re_le_norm _).antisymm ((hG.2 f ha).trans hle)
  have hnormv : Normalized n v := by
    refine ⟨by simpa only [v, mul_zero] using h0, ?_⟩
    have him : (coeff n f).im = 0 := Complex.abs_re_eq_norm.mp (by rw [hreal, abs_norm])
    rw [hnv, hv]
    congr 1
    apply Complex.ext <;> simp [him, hreal]
  obtain ⟨k, hk, hkn, ⟨a⟩⟩ := represents_maxima hn hj _ hev hnormv
  refine ⟨k, hk, hkn, fun i => a.node i * c⁻¹, a.mass,
    fun i => by simp [a.unit i, hc], a.positive, ?_⟩
  intro z hz
  have hi : ‖c⁻¹‖ = 1 := by simp [hc]
  have hval := a.repr (c⁻¹ * z) (mul_mem_disk hi.le hz)
  have hcn : c ≠ 0 := norm_pos_iff.mp (by rw [hc]; exact zero_lt_one)
  unfold v at hval
  rw [mul_inv_cancel_left₀ hcn] at hval
  rw [hval, ← Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_assoc, add_comm _ (1 : ℂ), ← neg_sub (1 : ℂ), div_neg, mul_neg]

end Krzyz.Jet
end
end

end SourceClassicalInputs

/- Original module Krzyz.Curvature. -/
section SourceCurvature

/-!
# Curvature at regular angles

We work with the slope `A` from §1 of the inverse phase argument, in the
rescaled variable of §2. For a single node write `C = I * term`. On the
real axis this is real, and away from the pole the node contributes
`U = (1 + C²) / 2`. The identities `C' = U / n` and `U' = C U / n` make
the strict positivity of the second derivative transparent.
-/

section
noncomputable section
namespace Krzyz.Phase

open Complex Filter Topology
open scoped ComplexConjugate

variable {n N : ℕ} {f : ℂ → ℂ}

/-- The rescaled boundary value of `A = h' - n`, so `Q' = -A/n`. -/
def realSlope (a : Atoms N f) (n : ℕ) (x : ℝ) : ℝ :=
  (slope a n (lift n x)).re

lemma RegularAt.eventually {a : Atoms N f} {z : ℂ} (hz : RegularAt a n z) :
    ∀ᶠ w in 𝓝 z, RegularAt a n w :=
  eventually_all.mpr fun j =>
    ((lift_deriv n z).const_mul (a.node j)).continuousAt.eventually_ne (hz j)

private def cotTerm (n : ℕ) (v z : ℂ) : ℂ := I * term n v z

private def unitTerm (n : ℕ) (v z : ℂ) : ℂ := (1 + cotTerm n v z ^ 2) / 2

private lemma conj_cotTerm {v : ℂ} (hv : ‖v‖ = 1) (n : ℕ) (x : ℝ) :
    conj (cotTerm n v x) = cotTerm n v x := by
  simp only [cotTerm, map_mul, Complex.conj_I, conj_term hv, conj_ofReal, neg_mul_neg]

private lemma unitTerm_eq {v z : ℂ} (h : v * lift n z ≠ 1) :
    unitTerm n v z = -2 * (v * lift n z) / (1 - v * lift n z) ^ 2 := by
  have he := sub_ne_zero.mpr h.symm
  unfold unitTerm cotTerm term herglotz
  rw [mul_pow, I_sq]
  field_simp
  ring

private lemma cotTerm_deriv {v z : ℂ} (h : v * lift n z ≠ 1) :
    HasDerivAt (cotTerm n v) (unitTerm n v z / n) z := by
  rw [unitTerm_eq h]
  convert (term_deriv h).const_mul I using 1
  · rfl
  calc
    _ = (I * I) * (2 * (v * lift n z)) / (1 - v * lift n z) ^ 2 / n := by
      rw [I_mul_I]
      ring
    _ = _ := by ring

private lemma unitTerm_deriv {v z : ℂ} (h : v * lift n z ≠ 1) :
    HasDerivAt (unitTerm n v) (cotTerm n v z * unitTerm n v z / n) z := by
  convert (((cotTerm_deriv h).fun_pow 2).const_add 1).div_const 2 using 1
  · rfl
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
  ring

private lemma unitTerm_deriv2 {v z : ℂ} (h : v * lift n z ≠ 1) :
    HasDerivAt (fun w => cotTerm n v w * unitTerm n v w / n)
      (unitTerm n v z * (unitTerm n v z + cotTerm n v z ^ 2) / (n : ℂ) ^ 2) z := by
  convert ((cotTerm_deriv h).fun_mul (unitTerm_deriv h)).div_const (n : ℂ) using 1
  ring

variable (a : Atoms N f)

private def firstSum (a : Atoms N f) (n : ℕ) (z : ℂ) : ℂ :=
  ∑ j, (a.mass j : ℂ) * (cotTerm n (a.node j) z * unitTerm n (a.node j) z / n)

private def secondSum (a : Atoms N f) (n : ℕ) (z : ℂ) : ℂ :=
  ∑ j, (a.mass j : ℂ) * (unitTerm n (a.node j) z *
    (unitTerm n (a.node j) z + cotTerm n (a.node j) z ^ 2) / (n : ℂ) ^ 2)

private lemma slope_eq_sum {z : ℂ} (hz : RegularAt a n z) :
    slope a n (lift n z) =
      (∑ j, (a.mass j : ℂ) * unitTerm n (a.node j) z) - n := by
  unfold slope
  simp only [unitTerm_eq (hz _)]

private lemma slope_deriv {z : ℂ} (hz : RegularAt a n z) :
    HasDerivAt (fun w => slope a n (lift n w)) (firstSum a n z) z := by
  have hd := HasDerivAt.fun_sum (u := Finset.univ)
    (fun j _ => (unitTerm_deriv (hz j)).const_mul (a.mass j : ℂ))
  exact (hd.sub_const (n : ℂ)).congr_of_eventuallyEq (hz.eventually.mono fun _ hw =>
    slope_eq_sum a hw)

private lemma firstSum_deriv {z : ℂ} (hz : RegularAt a n z) :
    HasDerivAt (firstSum a n) (secondSum a n z) z :=
  HasDerivAt.fun_sum (u := Finset.univ)
    (fun j _ => (unitTerm_deriv2 (hz j)).const_mul (a.mass j : ℂ))

private lemma secondSum_re_pos (hn : 1 ≤ n) (hN : 1 ≤ N) (x : ℝ) :
    0 < (secondSum a n x).re := by
  unfold secondSum
  rw [Complex.re_sum]
  refine Finset.sum_pos ?_ ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  intro j _
  have hc := Complex.conj_eq_iff_re.mp (conj_cotTerm (a.unit j) n x)
  let c := (cotTerm n (a.node j) x).re
  let u := (1 + c ^ 2) / 2
  have hu : (u : ℂ) = unitTerm n (a.node j) x := by
    dsimp [u, c, unitTerm]
    push_cast
    rw [hc]
  have he : (a.mass j : ℂ) * (unitTerm n (a.node j) x *
      (unitTerm n (a.node j) x + cotTerm n (a.node j) x ^ 2) / (n : ℂ) ^ 2) =
      ((a.mass j * (u * (u + c ^ 2) / (n : ℝ) ^ 2) : ℝ) : ℂ) := by
    push_cast
    rw [hu, show (c : ℂ) = cotTerm n (a.node j) x from hc]
  rw [he, Complex.ofReal_re]
  have hm := a.positive j
  have hu' : 0 < u := by dsimp [u]; positivity
  positivity


theorem analytic_slope_lift {z : ℂ} (hz : RegularAt a n z) :
    AnalyticAt ℂ (fun w => slope a n (lift n w)) z :=
  Complex.analyticAt_iff_eventually_differentiableAt.mpr <|
    hz.eventually.mono fun _ hw => (slope_deriv a hw).differentiableAt

private lemma slope_deriv2 {x : ℂ} (hx : RegularAt a n x) :
    iteratedDeriv 2 (fun z : ℂ => slope a n (lift n z)) x = secondSum a n x := by
  have he : deriv (fun z : ℂ => slope a n (lift n z)) =ᶠ[𝓝 x] firstSum a n :=
    hx.eventually.mono fun _ hz => (slope_deriv a hz).deriv
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ', iteratedDeriv_one,
    he.deriv_eq, (firstSum_deriv a hx).deriv]

section RealAxis

variable {x : ℝ}

/-- The slope evaluated at a regular real angle is real. -/
theorem ofReal_realSlope (hx : RegularAt a n x) :
    (realSlope a n x : ℂ) = slope a n (lift n x) := by
  unfold realSlope
  apply Complex.conj_eq_iff_re.mp
  rw [slope_eq_sum a hx]
  simp only [unitTerm, map_sub, map_sum, map_mul, map_div₀, map_add, map_one, map_pow,
    map_ofNat, map_natCast, Complex.conj_ofReal, conj_cotTerm (a.unit _)]

theorem hasDerivAt_realSlope (hx : RegularAt a n x) :
    HasDerivAt (realSlope a n) (deriv (fun z : ℂ => slope a n (lift n z)) x).re x :=
  (slope_deriv a hx).differentiableAt.hasDerivAt.real_of_complex

lemma deriv_realSlope_eq_re (hx : RegularAt a n x) :
    deriv (realSlope a n) x = (deriv (fun z : ℂ => slope a n (lift n z)) x).re :=
  (hasDerivAt_realSlope a hx).deriv

/-- The complex derivative along the lift agrees with the real derivative. -/
theorem ofReal_deriv_realSlope (hx : RegularAt a n x) :
    Complex.ofReal (deriv (realSlope a n) x) = deriv (fun z : ℂ => slope a n (lift n z)) x := by
  rw [deriv_realSlope_eq_re a hx, (slope_deriv a hx).deriv]
  apply Complex.conj_eq_iff_re.mp
  simp only [firstSum, unitTerm, map_sum, map_mul, map_div₀, map_add, map_one, map_pow,
    map_ofNat, map_natCast, Complex.conj_ofReal, conj_cotTerm (a.unit _)]

theorem hasDerivAt_deriv_realSlope (hx : RegularAt a n x) :
    HasDerivAt (deriv (realSlope a n))
      (iteratedDeriv 2 (fun z : ℂ => slope a n (lift n z)) x).re x := by
  rw [slope_deriv2 a hx]
  apply (firstSum_deriv a hx).real_of_complex.congr_of_eventuallyEq
  have hr : ∀ᶠ y : ℝ in 𝓝 x, RegularAt a n y :=
    Complex.continuous_ofReal.continuousAt.eventually hx.eventually
  filter_upwards [hr] with y hy
  rw [deriv_realSlope_eq_re a hy, (slope_deriv a hy).deriv]

theorem ofReal_deriv2_realSlope (hx : RegularAt a n x) :
    Complex.ofReal (deriv (deriv (realSlope a n)) x) =
      iteratedDeriv 2 (fun z : ℂ => slope a n (lift n z)) x := by
  rw [(hasDerivAt_deriv_realSlope a hx).deriv, slope_deriv2 a hx]
  apply Complex.conj_eq_iff_re.mp
  simp only [secondSum, unitTerm, map_sum, map_mul, map_div₀, map_add, map_one, map_pow,
    map_ofNat, map_natCast, Complex.conj_ofReal, conj_cotTerm (a.unit _)]

theorem realSlope_deriv2_pos (hn : 1 ≤ n) (hN : 1 ≤ N) (hx : RegularAt a n x) :
    0 < deriv (deriv (realSlope a n)) x := by
  rw [(hasDerivAt_deriv_realSlope a hx).deriv, slope_deriv2 a hx]
  exact secondSum_re_pos a hn hN x

theorem iteratedDeriv_two_realSlope_pos (hn : 1 ≤ n) (hN : 1 ≤ N)
    (hx : RegularAt a n x) : 0 < iteratedDeriv 2 (realSlope a n) x := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ', iteratedDeriv_one]
  exact realSlope_deriv2_pos a hn hN hx

/-- This applies on any interval that avoids the lifted poles. -/
theorem strictConvexOn_realSlope (hn : 1 ≤ n) (hN : 1 ≤ N)
    {D : Set ℝ} (hD : Convex ℝ D) (hreg : ∀ y ∈ D, RegularAt a n y) :
    StrictConvexOn ℝ D (realSlope a n) := by
  apply strictConvexOn_of_deriv2_pos' hD
  · exact fun y hy => (hasDerivAt_realSlope a (hreg y hy)).continuousAt.continuousWithinAt
  · intro y hy
    exact realSlope_deriv2_pos a hn hN (hreg y hy)

end RealAxis

section Contact

private lemma iteratedDeriv_Q_succ {z : ℂ} (hn : 1 ≤ n) (hz : RegularAt a n z) (k : ℕ) :
    iteratedDeriv (k + 1) (Q a n) z =
      -iteratedDeriv k (fun w : ℂ => slope a n (lift n w)) z / n := by
  have he : deriv (Q a n) =ᶠ[𝓝 z] fun w => -slope a n (lift n w) / n :=
    hz.eventually.mono fun _ hw => (hasDerivAt_Q a hn hw).deriv
  rw [iteratedDeriv_succ', he.iteratedDeriv_eq k, iteratedDeriv_div_const, iteratedDeriv_fun_neg]

variable {x : ℝ}

theorem deriv_Q_eq_realSlope (hn : 1 ≤ n) (hx : RegularAt a n x) :
    deriv (Q a n) x = -(realSlope a n x : ℂ) / n := by
  rw [ofReal_realSlope a hx]
  exact (hasDerivAt_Q a hn hx).deriv

theorem iteratedDeriv_two_Q_eq (hn : 1 ≤ n) (hx : RegularAt a n x) :
    iteratedDeriv 2 (Q a n) x = -(Complex.ofReal (deriv (realSlope a n) x)) / n := by
  rw [iteratedDeriv_Q_succ a hn hx 1, iteratedDeriv_one, ofReal_deriv_realSlope a hx]

theorem iteratedDeriv_three_Q_eq (hn : 1 ≤ n) (hx : RegularAt a n x) :
    iteratedDeriv 3 (Q a n) x = -(Complex.ofReal (deriv (deriv (realSlope a n)) x)) / n := by
  rw [iteratedDeriv_Q_succ a hn hx 2, ofReal_deriv2_realSlope a hx]

/-- In particular a real regular critical point has contact order at most three. -/
theorem iteratedDeriv_three_Q_ne_zero (hn : 1 ≤ n) (hN : 1 ≤ N)
    (hx : RegularAt a n x) : iteratedDeriv 3 (Q a n) x ≠ 0 := by
  rw [iteratedDeriv_three_Q_eq a hn hx]
  exact div_ne_zero (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr
    (realSlope_deriv2_pos a hn hN hx).ne')) (by exact_mod_cast Nat.ne_of_gt hn)

/-- A zero of the angular slope is double exactly at a tangency. -/
theorem analyticOrderAt_slope_lift_at_real (hn : 1 ≤ n) (hN : 1 ≤ N)
    (hx : RegularAt a n x) (hzero : realSlope a n x = 0) :
    analyticOrderAt (fun z : ℂ => slope a n (lift n z)) x =
      if deriv (realSlope a n) x = 0 then 2 else 1 := by
  have ha := analytic_slope_lift a hx
  have hz : slope a n (lift n x) = 0 := by rw [← ofReal_realSlope a hx, hzero, ofReal_zero]
  split_ifs with hd
  · have he : deriv (fun z : ℂ => slope a n (lift n z)) x = 0 := by
      rw [← ofReal_deriv_realSlope a hx, hd, ofReal_zero]
    have he' : deriv (deriv (fun z : ℂ => slope a n (lift n z))) x ≠ 0 := by
      rw [← iteratedDeriv_one, ← iteratedDeriv_succ', ← ofReal_deriv2_realSlope a hx]
      exact Complex.ofReal_ne_zero.mpr (realSlope_deriv2_pos a hn hN hx).ne'
    have ho := ha.deriv.analyticOrderAt_eq_one_of_zero_deriv_ne_zero he he'
    simpa [hz, ho, one_add_one_eq_two] using ha.analyticOrderAt_deriv_add_one.symm
  · exact ha.analyticOrderAt_eq_one_of_zero_deriv_ne_zero hz
      (by rw [← ofReal_deriv_realSlope a hx]; exact Complex.ofReal_ne_zero.mpr hd)

lemma analyticOrderAt_slope_lift_le_two (hn : 1 ≤ n) (hN : 1 ≤ N)
    (hx : RegularAt a n x) (hzero : realSlope a n x = 0) :
    analyticOrderAt (fun z : ℂ => slope a n (lift n z)) x ≤ 2 := by
  rw [analyticOrderAt_slope_lift_at_real a hn hN hx hzero]
  split <;> norm_num

lemma two_le_analyticOrderAt_slope_lift_iff (hn : 1 ≤ n) (hN : 1 ≤ N)
    (hx : RegularAt a n x) (hzero : realSlope a n x = 0) :
    2 ≤ analyticOrderAt (fun z : ℂ => slope a n (lift n z)) x ↔
      deriv (realSlope a n) x = 0 := by
  rw [analyticOrderAt_slope_lift_at_real a hn hN hx hzero]
  split_ifs with hd <;> norm_num [hd]


/-- The exponential lift preserves the zero multiplicity of the rational slope. -/
theorem analyticOrderAt_slope_at_real (hn : 1 ≤ n) (hN : 1 ≤ N)
    (hx : RegularAt a n x) (hzero : realSlope a n x = 0) :
    analyticOrderAt (slope a n) (lift n x) =
      if deriv (realSlope a n) x = 0 then 2 else 1 := by
  have hd : deriv (lift n) x ≠ 0 := by
    rw [(lift_deriv n x).deriv]
    exact mul_ne_zero (Complex.exp_ne_zero _)
      (div_ne_zero Complex.I_ne_zero (by exact_mod_cast Nat.ne_of_gt hn))
  rw [← analyticOrderAt_comp_of_deriv_ne_zero (analytic_lift n x) hd]
  exact analyticOrderAt_slope_lift_at_real a hn hN hx hzero

/-- The inverse phase has quadratic contact at a crossing and cubic contact at a tangency. -/
theorem analyticOrderAt_Q_sub_at_real (hn : 1 ≤ n) (hN : 1 ≤ N)
    (hx : RegularAt a n x) (hzero : realSlope a n x = 0) :
    analyticOrderAt (fun z => Q a n z - Q a n x) x =
      if deriv (realSlope a n) x = 0 then 3 else 2 := by
  have he : deriv (Q a n) =ᶠ[𝓝 (x : ℂ)]
      (fun _ => (-1 : ℂ) / n) * (fun z => slope a n (lift n z)) := by
    filter_upwards [hx.eventually] with z hz
    rw [(hasDerivAt_Q a hn hz).deriv, Pi.mul_apply]
    ring
  have hc : AnalyticAt ℂ (fun _ : ℂ => (-1 : ℂ) / n) x := analyticAt_const
  have hne : (-1 : ℂ) / n ≠ 0 :=
    div_ne_zero (neg_ne_zero.mpr one_ne_zero) (by exact_mod_cast Nat.ne_of_gt hn)
  rw [← (analytic_Q a hx).analyticOrderAt_deriv_add_one, analyticOrderAt_congr he,
    analyticOrderAt_mul hc (analytic_slope_lift a hx), hc.analyticOrderAt_eq_zero.mpr hne,
    zero_add, analyticOrderAt_slope_lift_at_real a hn hN hx hzero]
  split <;> norm_num

end Contact
end Krzyz.Phase
end
end

end SourceCurvature

/- Original module Krzyz.ConvexZeros. -/
section SourceConvexZeros

section

namespace Krzyz.Phase

open Set

private lemma strictConvex_ordered_zeros {a b : ℝ} {f : ℝ → ℝ}
    (hf : StrictConvexOn ℝ (Ioo a b) f) {x y z : ℝ}
    (hx : x ∈ Ioo a b) (hz : z ∈ Ioo a b) (hxy : x < y) (hyz : y < z)
    (hfx : f x = 0) (hfy : f y = 0) (hfz : f z = 0) : False := by
  have hs := hf.slope_strict_mono_adjacent hx hz hxy hyz
  have hs' : (f y - f x) / (y - x) < (f z - f y) / (z - y) := by
    simpa [slope_def_field] using hs
  rw [hfx, hfy, hfz] at hs'
  norm_num at hs'

/-- A strictly convex real function has at most two zeros in an interval. -/
theorem strictConvex_zeros {a b : ℝ} {f : ℝ → ℝ}
    (hf : StrictConvexOn ℝ (Ioo a b) f) {x y z : ℝ}
    (hx : x ∈ Ioo a b) (hy : y ∈ Ioo a b) (hz : z ∈ Ioo a b)
    (hfx : f x = 0) (hfy : f y = 0) (hfz : f z = 0) :
    x = y ∨ x = z ∨ y = z := by
  by_contra h
  have hxyne : x ≠ y := by
    intro heq
    exact h (Or.inl heq)
  have hxzne : x ≠ z := by
    intro heq
    exact h (Or.inr (Or.inl heq))
  have hyzne : y ≠ z := by
    intro heq
    exact h (Or.inr (Or.inr heq))
  rcases lt_or_gt_of_ne hxyne with hxy | hyx
  · rcases lt_or_gt_of_ne hyzne with hyz | hzy
    · exact strictConvex_ordered_zeros hf hx hz hxy hyz hfx hfy hfz
    · rcases lt_or_gt_of_ne hxzne with hxz | hzx
      · exact strictConvex_ordered_zeros hf hx hy hxz hzy hfx hfz hfy
      · exact strictConvex_ordered_zeros hf hz hy hzx hxy hfz hfx hfy
  · rcases lt_or_gt_of_ne hxzne with hxz | hzx
    · exact strictConvex_ordered_zeros hf hy hz hyx hxz hfy hfx hfz
    · rcases lt_or_gt_of_ne hyzne with hyz | hzy
      · exact strictConvex_ordered_zeros hf hy hx hyz hzx hfy hfz hfx
      · exact strictConvex_ordered_zeros hf hz hx hzy hyx hfz hfy hfx

/-- If a zero of a strictly convex function is stationary, it is its only zero
in the interval. -/
theorem strictConvex_stationary_zero {a b : ℝ} {f : ℝ → ℝ}
    (hf : StrictConvexOn ℝ (Ioo a b) f) {x y : ℝ}
    (hx : x ∈ Ioo a b) (hy : y ∈ Ioo a b)
    (hfx : f x = 0) (hfy : f y = 0) (hstationary : HasDerivAt f 0 x) :
    x = y := by
  rcases lt_trichotomy x y with hxy | hxy | hyx
  · have hs := hf.lt_slope_of_hasDerivAt hx hy hxy hstationary
    simp [slope_def_field, hfx, hfy] at hs
  · exact hxy
  · have hs := hf.slope_lt_of_hasDerivAt hy hx hyx hstationary
    simp [slope_def_field, hfx, hfy] at hs

/-- On a zero to zero chord of a strictly convex function, the derivative is
negative at the left zero and positive at the right zero. -/
theorem strictConvex_deriv_boundary {a b : ℝ} {f : ℝ → ℝ}
    (hf : StrictConvexOn ℝ (Ioo a b) f) {x y : ℝ}
    (hx : x ∈ Ioo a b) (hy : y ∈ Ioo a b) (hxy : x < y)
    (hfx : f x = 0) (hfy : f y = 0)
    (hdx : DifferentiableAt ℝ f x) (hdy : DifferentiableAt ℝ f y) :
    deriv f x < 0 ∧ 0 < deriv f y := by
  have hleft := hf.deriv_lt_slope hx hy hxy hdx
  have hright := hf.slope_lt_deriv hx hy hxy hdy
  constructor
  · simpa [slope_def_field, hfx, hfy] using hleft
  · simpa [slope_def_field, hfx, hfy] using hright

end Krzyz.Phase

end

end SourceConvexZeros
