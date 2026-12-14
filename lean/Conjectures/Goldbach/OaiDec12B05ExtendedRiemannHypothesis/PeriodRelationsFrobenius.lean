import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.ArithPrime

/-
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Adapted from OpenAI/math at 0a7d702ba75db81ba09de7600adeefcd637588c1.
Changes: grouped the sources listed below, ported to 4.36.0, and used
explicit proof terms and ordinary mathematical definitions.
-/

/- OAI/NumberTheory/Transcendence/PeriodRelations/Frobenius/CharacterSums.lean -/
section

-- Use private lemmas in extending PIT.Analytic.

/- # Character sums at primes

Extends `OAI.NumberTheory.Transcendence.Arith.Prime.PIT.Analytic` from trivial to
all finite order Hecke characters. We show `Boundary` (of `PIT.Tauberian`)
for any prime coefficient function built, outside a finite set, as a linear
combination of character sums with total trivial-character coefficient 1.
The key of course is that nontrivial characters have nonvanishing L on
the 1-line. We adapt `Analytic`'s proof code throughout. -/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Frobenius.CharacterSums

open Arith Filter
open Arith.Prime.PIT
open Arith.Prime.PIT.Analytic (normReal norm_eq norm_two norm_pos R R_sum card_bound
  fiberSum expansion)
open scoped Classical Topology

universe u

variable {K : Type u} [Field K] [NumberField K]

def weight (χ : CFT.Hecke K) (p : Nat.Primes) : ℂ :=
  ∑ v ∈ ones K p, (χ.euler v : ℂ)

def summand (w : Nat.Primes → ℂ) (p : Nat.Primes) (s : ℂ) :=
  w p * Real.log p.val * Complex.exp (-s * Real.log p.val)

def BoundaryAt (w : Nat.Primes → ℂ) (a : ℂ) : Prop :=
  ∃ f, ContinuousOn f {s : ℂ | 1 ≤ s.re} ∧ ∀ s : ℂ, 1 < s.re →
    HasSum (fun p => summand w p s) (f s + a / (s-1))

variable (χ : CFT.Hecke K)

def L := χ.L ∅

def x (v : FinPlace K) (s : ℂ) :=
  (χ.euler v : ℂ) * Complex.exp (-s * Real.log (normReal v))

def d (v : FinPlace K) (s : ℂ) := 1 + -x χ v s

theorem d_eq (v : FinPlace K) (s : ℂ) :
    d χ v s = χ.eulerDen v s := by
  rw [CFT.Hecke.eulerDen, ← Complex.ofReal_natCast]
  change _ = 1 - _ * (normReal v : ℂ) ^ (-s)
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (norm_pos v).ne'),
    ← Complex.ofReal_log (norm_pos v).le, mul_comm _ (-s)]
  simp [d, x, sub_eq_add_neg]

theorem x_bound (v : FinPlace K) {s : ℂ} {r : ℝ} (h : r ≤ s.re) :
    ‖x χ v s‖ ≤ normReal v ^ (-r) := by
  rw [x, norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_euler_le v)).trans
    (Analytic.x_bound v h)

theorem x_small (v : FinPlace K) {s : ℂ} (hs : 1 ≤ s.re) :
    ‖x χ v s‖ ≤ (normReal v)⁻¹ := by
  simpa [Real.rpow_neg (norm_pos v).le] using x_bound χ v hs

theorem d_bound (v : FinPlace K) {s : ℂ} (hs : 1 ≤ s.re) :
    1/2 ≤ ‖d χ v s‖ := by
  have hx := (x_small χ v hs).trans (inv_anti₀ (by norm_num) (norm_two v))
  have h := norm_add_le (d χ v s) (x χ v s)
  rw [show d χ v s + x χ v s = 1 by simp [d], norm_one] at h
  linarith

theorem d_ne (v : FinPlace K) {s : ℂ} (hs : 1 ≤ s.re) :
    d χ v s ≠ 0 :=
  norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) (d_bound χ v hs))

theorem logDerivative [Thesis.LTheory.{u}] {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun v : FinPlace K => logDeriv (d χ v) s) (logDeriv (L χ)⁻¹ s) := by
  obtain ⟨r, hr, hrs⟩ := exists_between hs
  let U := {z : ℂ | r < z.re}
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hm : MultipliableLocallyUniformlyOn (d χ) U :=
    Summable.multipliableLocallyUniformlyOn_one_add hU (FinPlace.summable_absNorm K hr)
      (Eventually.of_forall fun v z hz => by simpa [normReal] using x_bound χ v (le_of_lt hz))
      (fun _ => by unfold x; fun_prop)
  have hn (z : ℂ) (hz : z ∈ U) : L χ z ≠ 0 :=
    CFT.Hecke.L_ne_zero _ _ (hr.trans hz)
  have h : HasProdLocallyUniformlyOn (d χ) (L χ)⁻¹ U := by
    apply TendstoLocallyUniformlyOn.congr_right hm.hasProdLocallyUniformlyOn
    intro z hz
    apply HasProd.tprod_eq
    have h' : HasProd (fun v : FinPlace K => (d χ v z)⁻¹) (L χ z) := by
      simp_rw [d_eq]
      exact CFT.Hecke.L_empty_hasProd _ (hr.trans hz)
    refine (Tendsto.inv₀ h' (hn z hz)).congr fun t => ?_
    simp
  refine (Complex.logDeriv_tendsto hU hrs h
    (Eventually.of_forall fun t => by unfold d x; fun_prop)
    (inv_ne_zero (hn s hrs))).congr fun t => ?_
  exact logDeriv_fun_prod (f := d χ) (fun v _ => d_ne χ v hs.le)
    (fun _ _ => by unfold d x; fun_prop)

/- ### Higher powers -/

def main (v : FinPlace K) (s : ℂ) : ℂ :=
  if v.f = 1 then Real.log (normReal v) * x χ v s else 0

def error (v : FinPlace K) (s : ℂ) : ℂ :=
  Real.log (normReal v) * (x χ v s) ^ (if v.f = 1 then 2 else 1 : ℕ) / d χ v s

theorem diff (v : FinPlace K) {s : ℂ} (hs : 1 ≤ s.re) :
    logDeriv (d χ v) s - error χ v s = main χ v s := by
  have hd : HasDerivAt (d χ v) (x χ v s * Real.log (normReal v)) s := by
    unfold d x
    simpa [mul_assoc] using
      ((((((hasDerivAt_id' s).neg.mul_const (Real.log (normReal v) : ℂ)).cexp).const_mul
        (χ.euler v : ℂ)).neg).const_add 1)
  rw [logDeriv, Pi.div_apply, hd.deriv, error, main]
  split
  · field_simp [d_ne χ v hs]; unfold d; ring
  · ring

set_option maxHeartbeats 1600000 in
theorem error_cts (v : FinPlace K) :
    ContinuousOn (error χ v) {s | 1 ≤ s.re} := by
  have hc : Continuous (x χ v) :=
    continuous_const.mul (Complex.continuous_exp.comp (continuous_id.neg.mul continuous_const))
  have hd : Continuous (d χ v) := continuous_const.add hc.neg
  have hn : Continuous (fun s => (Real.log (normReal v) : ℂ) *
      (x χ v s) ^ (if v.f = 1 then 2 else 1 : ℕ)) :=
    continuous_const.mul (hc.pow _)
  exact hn.continuousOn.div hd.continuousOn fun s hs => d_ne χ v hs

theorem error_bound (v : FinPlace K) {s : ℂ} (hs : 1 ≤ s.re) :
    ‖error χ v s‖ ≤ R v.resPrime := by
  let j : ℕ := if v.f = 1 then 2 else 1
  have nh := norm_pos v
  have ph : 1 < (v.resPrime.val : ℝ) := by exact_mod_cast v.resPrime.property.one_lt
  rw [error, norm_div, norm_mul, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg (Real.log_nonneg (by linarith [norm_two v]))]
  calc
    _ ≤ normReal v ^ (1/4 : ℝ) / (1/4) * ((normReal v) ^ (-1 : ℝ)) ^ j / (1/2) := by
      gcongr
      · exact Real.log_le_rpow_div nh.le (by norm_num)
      · exact x_bound χ v hs
      · exact d_bound χ v hs
    _ = 8 * normReal v ^ (1/4 + -1 * (j : ℝ)) := by
      rw [Real.rpow_add nh, Real.rpow_mul_natCast nh.le]; ring
    _ ≤ R v.resPrime := by
      rw [norm_eq, ← Real.rpow_natCast_mul (by positivity), R]
      refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ph.le ?_) (by norm_num)
      unfold j
      split
      · next h => rw [h]; norm_num
      · have : 2 ≤ (v.f : ℝ) := by exact_mod_cast (show 2 ≤ v.f by have := v.f_pos; omega)
        push_cast
        linarith

def term (p : Nat.Primes) (s : ℂ) := ∑ v ∈ pPlaces K p.val, error χ v s

theorem term_bound (p : Nat.Primes) (s : ℂ) (hs : 1 ≤ s.re) :
    ‖term χ p s‖ ≤ Module.finrank ℚ K * R p := by
  refine (norm_sum_le_of_le _ (n := fun _ => R p) (fun v hv => ?_)).trans ?_
  · have he : v.resPrime = p := Subtype.ext (mem_pPlaces.mp hv)
    exact he ▸ error_bound χ v hs
  rw [Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (card_bound K p) (by unfold R; positivity)

def E (s : ℂ) := ∑' p, term χ p s

theorem E_cts : ContinuousOn (E χ) {s | 1 ≤ s.re} :=
  continuousOn_tsum (fun _ => continuousOn_finsetSum _ (fun _ _ => error_cts χ _))
    (R_sum.mul_left _) (term_bound χ)

def F (s : ℂ) := logDeriv (L χ)⁻¹ s - E χ s

variable [Thesis.LTheory.{u}]

theorem F_sum {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun p => summand (weight χ) p s) (F χ s) := by
  have he : Summable (fun p => term χ p s) :=
    (R_sum.mul_left _).of_norm_bounded (fun p => term_bound χ p s hs.le)
  refine ((fiberSum (logDerivative χ hs)).sub he.hasSum).congr_fun ?_
  intro p
  simp only [term, ← Finset.sum_sub_distrib, diff χ _ hs.le, main,
    ← Finset.sum_filter]
  rw [summand, weight, ones, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun v hv => ?_
  obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hv
  rw [x, norm_eq, mem_pPlaces.mp h1, h2, pow_one]
  ring

/- ### Residues -/

theorem order_one : meromorphicOrderAt (L χ) 1 =
    if χ = 1 then ((-1 : ℤ) : WithTop ℤ) else 0 := by
  simpa [L] using χ.L_order_one ∅

def res (s : ℂ) : ℤ := -(meromorphicOrderAt (L χ) s).untop₀

theorem res_one : res χ 1 = if χ = 1 then 1 else 0 := by
  simp only [res, order_one]; split <;> simp

theorem order_eq (s : ℂ) :
    meromorphicOrderAt (L χ) s = ((-res χ s : ℤ) : WithTop ℤ) := by
  rw [res, neg_neg, WithTop.coe_untop₀_of_ne_top]
  have hm : MeromorphicOn (L χ) Set.univ := CFT.Hecke.L_meromorphicOn _ _
  exact hm.meromorphicOrderAt_ne_top_of_isPreconnected
    isPreconnected_univ (Set.mem_univ 1) (Set.mem_univ s) (by rw [order_one]; split <;> simp)

theorem res_nonpos {s} (h : s ≠ 1) : res χ s ≤ 0 := by
  have ha : AnalyticAt ℂ (L χ) s := CFT.Hecke.L_analyticAt _ _ (fun _ => h)
  have hp := ha.meromorphicOrderAt_nonneg
  rw [order_eq, ← WithTop.coe_zero, WithTop.coe_le_coe, neg_nonneg] at hp
  exact hp

theorem pole (s : ℂ) :
    ∃ g : ℂ → ℂ, ContinuousAt g s ∧
      ∀ᶠ z in 𝓝[≠] s, logDeriv (L χ)⁻¹ z = res χ s / (z-s) + g z := by
  have hm : MeromorphicAt (L χ) s := CFT.Hecke.L_meromorphicAt _ _ _
  refine expansion hm.inv ?_
  rw [meromorphicOrderAt_inv, order_eq]
  simp

theorem limit {s : ℂ} (hs : 1 ≤ s.re) :
    Tendsto (fun r : ℝ => r * (F χ (s+r)).re) (𝓝[>] 0) (𝓝 (res χ s)) := by
  obtain ⟨g, hg, he⟩ := pole χ s
  have ht : Tendsto (fun r : ℝ => (r : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (Complex.continuous_ofReal.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have hz := ht.const_add s
  rw [add_zero] at hz
  have hw := tendsto_nhdsWithin_iff.mpr ⟨hz, show ∀ᶠ r : ℝ in 𝓝[>] 0, s + r ∈ ({s} : Set ℂ)ᶜ from by
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    simpa using hr.ne'⟩
  have hE := (E_cts χ s hs).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hz, by
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    exact show 1 ≤ (s + r).re by simp; linarith⟩)
  have hl := (Complex.continuous_re.tendsto _).comp
    ((ht.mul ((hg.tendsto.comp hz).sub hE)).const_add (res χ s : ℂ))
  rw [zero_mul, add_zero, Complex.intCast_re] at hl
  apply hl.congr'
  filter_upwards [hw.eventually he, self_mem_nhdsWithin] with r hr (hp : 0 < r)
  simp only [Function.comp_apply, F, hr, add_sub_cancel_left]
  rw [← Complex.re_ofReal_mul]
  congr 1
  have : (r : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  field_simp
  ring

/- ### Nonvanishing -/

omit [Thesis.LTheory.{u}] in
theorem local_nonneg (v : FinPlace K) {z : ℂ} (hz : ‖z‖ = 1) :
    0 ≤ 3 + 4 * ((χ.euler v : ℂ) * z).re + (((χ ^ 2).euler v : ℂ) * z ^ 2).re := by
  by_cases h : χ.euler v = 0
  · rw [h]
    have t := (abs_le.mp (Complex.abs_re_le_norm (((χ ^ 2).euler v : ℂ) * z ^ 2))).1
    rw [norm_mul, norm_pow, hz, one_pow, mul_one] at t
    have u : ‖((χ ^ 2).euler v : ℂ)‖ ≤ 1 := (χ ^ 2).norm_euler_le v
    rw [show ((0 : qbar) : ℂ) = 0 from rfl, zero_mul, Complex.zero_re]
    linarith
  have hu : χ.Unramified v := CFT.Hecke.euler_ne_zero.mp h
  rw [hu.euler_pow, IntermediateField.coe_pow, ← mul_pow]
  have hw : ‖(χ.euler v : ℂ) * z‖ ≤ 1 := by
    rw [norm_mul, hz, mul_one]
    exact χ.norm_euler_le v
  generalize (χ.euler v : ℂ) * z = w at *
  have h2 := pow_le_pow_left₀ (norm_nonneg _) hw 2
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at h2
  rw [sq, Complex.mul_re]
  linarith [sq_nonneg (1 + w.re)]

omit [Thesis.LTheory.{u}] in
theorem summand_re (p : Nat.Primes) (t : ℂ) (r : ℝ) :
    (summand (weight χ) p (t+r)).re =
      Real.log p.val * Real.exp (-(1+r)*Real.log p.val) *
      ∑ v ∈ ones K p, ((χ.euler v : ℂ) * Complex.exp ((1-t)*Real.log p.val)).re := by
  rw [summand, show -(t + r)*↑(Real.log p.val) =
    ((-(1+r)*Real.log p.val : ℝ) : ℂ) + (1-t)*Real.log p.val by push_cast; ring,
    Complex.exp_add, ← Complex.ofReal_exp, ← Complex.re_sum,
    ← Complex.re_ofReal_mul, ← Finset.sum_mul]
  congr 1
  rw [Complex.ofReal_mul, weight]
  ring

theorem combo {s : ℂ} (hs : s.re = 1) {r : ℝ} (hr : 0 < r) :
    0 ≤ 3 * (F (1 : CFT.Hecke K) (1+r)).re + 4 * (F χ (s+r)).re +
      (F (χ ^ 2) ((2*s-1)+r)).re := by
  let h (χ : CFT.Hecke K) (t : ℂ) (ht : t.re = 1) := Complex.hasSum_re (F_sum χ
    (show 1 < (t+r).re by simpa [ht] using hr))
  refine HasSum.nonneg ?_ (((h 1 1 rfl).mul_left 3).add ((h _ s hs).mul_left 4) |>.add
    (h _ (2*s-1) (by simp [hs]; norm_num)))
  intro p
  rw [summand_re, summand_re, summand_re, show (1-(2*s-1)) * Real.log p.val =
    ((2 : ℕ) : ℂ) * ((1-s) * Real.log p.val) by push_cast; ring, Complex.exp_nat_mul]
  rw [mul_left_comm 3, mul_left_comm 4, ← mul_add, ← mul_add]
  have hp : 0 ≤ Real.log p.val := Real.log_nonneg (by exact_mod_cast p.property.one_lt.le)
  apply mul_nonneg (by positivity)
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_nonneg
  intro v _
  rw [CFT.Hecke.euler_one, sub_self, zero_mul, Complex.exp_zero, mul_one,
    IntermediateField.coe_one, Complex.one_re, mul_one]
  generalize Real.log (p.val : ℝ) = x
  exact local_nonneg χ v (by simp [Complex.norm_exp, hs])

theorem edge {s : ℂ} (hs : s.re = 1) (hn : s ≠ 1) :
    res χ s = 0 := by
  have ht : 1 ≤ (2*s-1).re := by norm_num [hs]
  have hp : (0 : ℝ) ≤ 3 * res (1 : CFT.Hecke K) 1 + 4 * res χ s + res (χ ^ 2) (2*s-1) := by
    refine ge_of_tendsto (((limit (1 : CFT.Hecke K) le_rfl).const_mul 3).add
      ((limit χ hs.ge).const_mul 4) |>.add (limit (χ ^ 2) ht)) ?_
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    refine (mul_nonneg hr.le (combo χ hs hr)).trans_eq ?_
    ring
  rw [res_one, ite_eq_left rfl] at hp
  norm_cast at hp
  have ht' : 2*s-1 ≠ 1 := fun he => hn (by linear_combination he / 2)
  have := res_nonpos χ hn
  have := res_nonpos (χ ^ 2) ht'
  omega

theorem nonvanishing {s : ℂ} (hs : 1 ≤ s.re) (hn : s ≠ 1) :
    L χ s ≠ 0 := by
  rcases hs.lt_or_eq with hs|hs
  · exact CFT.Hecke.L_ne_zero _ _ hs
  have hm : MeromorphicNFAt (L χ) s := CFT.Hecke.L_meromorphicNFAt _ _ _
  apply hm.meromorphicOrderAt_eq_zero_iff.mp
  simp [order_eq, edge χ hs.symm hn]

set_option maxHeartbeats 1600000 in
theorem boundary : BoundaryAt (weight χ) (res χ 1) := by
  obtain ⟨g, hg, he⟩ := pole χ 1
  let f (s : ℂ) := logDeriv (L χ)⁻¹ s - res χ 1 / (s-1)
  let G (s : ℂ) := if s = 1 then g s else f s
  have hc (s : ℂ) (hs : 1 ≤ s.re) : ContinuousAt G s := by
    by_cases hn : s = 1
    · subst s
      apply hg.congr
      rw [eventually_nhdsWithin_iff] at he
      filter_upwards [he] with z hz
      unfold G
      split
      · rfl
      · next h => simp [f, hz h]
    have ha : AnalyticAt ℂ (L χ) s := CFT.Hecke.L_analyticAt _ _ (fun _ => hn)
    have h := nonvanishing χ hs hn
    have hi := ha.inv h
    have hf : ContinuousAt f s :=
      ((hi.deriv.div hi (inv_ne_zero h)).continuousAt).sub
        (continuousAt_const.div (continuousAt_id.sub continuousAt_const) (sub_ne_zero.mpr hn))
    apply hf.congr
    filter_upwards [eventually_ne_nhds hn] with z hz
    simp [G, hz]
  refine ⟨fun s => G s - E χ s, ContinuousOn.sub
    (fun _ hs => (hc _ hs).continuousWithinAt) (E_cts χ), ?_⟩
  intro s hs
  have hn : s ≠ 1 := by rintro rfl; simp at hs
  rw [show G s - E χ s + res χ 1 / (s-1) = F χ s by
    simp only [F, G, ite_eq_right hn, f]; ring]
  exact F_sum χ hs

omit [Thesis.LTheory.{u}] in
lemma BoundaryAt.congr {w w' : Nat.Primes → ℂ} {a}
    (h : BoundaryAt w a) (e : w =ᶠ[cofinite] w') :
    BoundaryAt w' a := by
  obtain ⟨f, hc, hs⟩ := h
  have ht : {p | ¬w p = w' p}.Finite := e
  refine ⟨fun s => f s + ∑ p ∈ ht.toFinset, (summand w' p s - summand w p s),
    hc.add (continuousOn_finsetSum _ fun p _ => by unfold summand; fun_prop), ?_⟩
  intro s hs'
  rw [add_right_comm]
  refine ((hs s hs').add (hasSum_sum_of_ne_finset_zero
    (f := fun p => summand w' p s - summand w p s) (fun p hp => ?_))).congr_fun fun _ => ?_
  · simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_not] at hp
    rw [summand, summand, hp, sub_self]
  · rw [add_sub_cancel]

omit [Thesis.LTheory.{u}] in
lemma BoundaryAt.linear {I : Type*} [Fintype I] {w : I → Nat.Primes → ℂ} {a : I → ℂ}
    (h : ∀ i, BoundaryAt (w i) (a i)) (c : I → ℂ) :
    BoundaryAt (fun p => ∑ i, c i * w i p) (∑ i, c i * a i) := by
  choose f hc hs using h
  refine ⟨_, continuousOn_finsetSum Finset.univ (fun i _ => (hc i).const_mul (c i)), ?_⟩
  intro s he
  simpa only [mul_add, mul_assoc, mul_div_assoc, summand, Finset.sum_add_distrib,
    Finset.sum_div, Finset.sum_mul] using
    hasSum_sum (s := Finset.univ) (fun i _ => (hs i s he).mul_left (c i))

/- Analytic input for natural Chebotarev. -/
theorem weight_boundary {I : Type*} [Fintype I] (ψ : I → CFT.Hecke K) (c : I → ℂ)
    (hc : (∑ i, if ψ i = 1 then c i else 0) = 1)
    (w : Nat.Primes → ℝ)
    (he : ∀ᶠ p in cofinite, (∑ i, c i * weight (ψ i) p) = w p) :
    Boundary w := by
  have h := BoundaryAt.linear (fun i => boundary (ψ i)) c
  have : (∑ i, c i * (res (ψ i) 1 : ℂ)) = 1 := by simpa [res_one] using hc
  rw [this] at h
  obtain ⟨f, hf, hf'⟩ := h.congr (w' := fun p => w p) he
  exact ⟨f, hf, fun s hs => by simpa only [Complex.ofReal_mul, summand] using hf' s hs⟩

end OAI.NumberTheory.Transcendence.PeriodRelations.Frobenius.CharacterSums

end

end

/- OAI/NumberTheory/Transcendence/PeriodRelations/Frobenius/Density.lean -/
section

/- # Natural density on places

`HasDensity`, `full`: relative asymptotic density on a set with
a height, and filter of density-one sets. Here we specialize to
finite places of a number field (`PlaceDensity`, `fullPlaces`)
and rational primes (`PrimeDensity`, `fullPrimes`), with height
just the norm, resp. the rational prime. -/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Frobenius

open Filter Topology Arith

structure Scale (α : Type*) where
  height : α → ℕ
  finite (n : ℕ) : {x | height x ≤ n}.Finite
  infinite : Infinite α

variable {α : Type*} (w : Scale α)

/- Relative frequency. -/
def Scale.ratio (S : Set α) (n : ℕ) : ℝ :=
  ({x | w.height x ≤ n} ∩ S).ncard / ({x | w.height x ≤ n}.ncard : ℝ)

/- Relative asymptotic density. -/
def HasDensity (S : Set α) (d : ℝ) : Prop :=
  Tendsto (w.ratio S) atTop (𝓝 d)

namespace Scale

lemma total_atTop : Tendsto (fun n => ({x | w.height x ≤ n}.ncard : ℝ)) atTop atTop := by
  have := w.infinite
  refine tendsto_natCast_atTop_atTop.comp (tendsto_atTop.2 fun k => ?_)
  obtain ⟨s, -, hs, rfl⟩ := (Set.infinite_univ (α := α)).exists_subset_ncard_eq k
  obtain ⟨N, hN⟩ := (hs.image w.height).bddAbove
  filter_upwards [eventually_ge_atTop N] with n hn
  exact Set.ncard_le_ncard (fun x hx => (hN (Set.mem_image_of_mem _ hx)).trans hn) (w.finite n)

lemma ratio_nonneg (S : Set α) (n) : 0 ≤ w.ratio S n := by
  unfold ratio
  positivity

lemma ratio_mono {S T : Set α} (h : S ⊆ T) (n) :
    w.ratio S n ≤ w.ratio T n :=
  div_le_div_of_nonneg_right (Nat.cast_le.mpr (Set.ncard_le_ncard
    (Set.inter_subset_inter_right _ h) ((w.finite n).inter_of_left _))) (by positivity)

lemma ratio_union_le (S T : Set α) (n) :
    w.ratio (S ∪ T) n ≤ w.ratio S n + w.ratio T n := by
  unfold ratio
  rw [← add_div, ← Nat.cast_add]
  refine div_le_div_of_nonneg_right (Nat.cast_le.mpr ?_) (by positivity)
  exact (congrArg Set.ncard (Set.inter_union_distrib_left _ S T)).le.trans
    (Set.ncard_union_le ..)

lemma ratio_union {S T : Set α} (h : Disjoint S T) (n) :
    w.ratio (S ∪ T) n = w.ratio S n + w.ratio T n := by
  unfold ratio
  rw [← add_div, ← Nat.cast_add]
  refine congrArg (fun k : ℕ => (k : ℝ) / _) ?_
  exact (congrArg Set.ncard (Set.inter_union_distrib_left _ S T)).trans
    (Set.ncard_union_eq (h.mono Set.inter_subset_right Set.inter_subset_right)
      ((w.finite n).inter_of_left _) ((w.finite n).inter_of_left _))

lemma hasDensity_finite {S : Set α} (hs : S.Finite) : HasDensity w S 0 := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_const_nhds.div_atTop w.total_atTop (a := S.ncard)) (w.ratio_nonneg S) ?_
  intro n
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Set.ncard_le_ncard
    Set.inter_subset_right hs)) (by positivity)

lemma hasDensity_univ : HasDensity w Set.univ 1 := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [w.total_atTop.eventually (eventually_gt_atTop 0)] with n hn
  simp [ratio, div_self hn.ne']

end Scale

namespace HasDensity

variable {w} {S T : Set α} {a b : ℝ}

lemma unique (hs : HasDensity w S a) (ht : HasDensity w S b) : a = b :=
  tendsto_nhds_unique hs ht

lemma le (hs : HasDensity w S a) (ht : HasDensity w T b) (h : S ⊆ T) :
    a ≤ b :=
  le_of_tendsto_of_tendsto' hs ht (w.ratio_mono h)

lemma infinite (hs : HasDensity w S a) (ha : a ≠ 0) : S.Infinite :=
  fun h => ha (hs.unique (w.hasDensity_finite h))

lemma squeeze {U : Set α} (hs : HasDensity w S a) (ht : HasDensity w T a)
    (hl : S ⊆ U) (hr : U ⊆ T) : HasDensity w U a :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le hs ht (w.ratio_mono hl) (w.ratio_mono hr)

lemma superset_one (hs : HasDensity w S 1) (h : S ⊆ T) : HasDensity w T 1 :=
  hs.squeeze w.hasDensity_univ h (Set.subset_univ _)

lemma subset_zero (hs : HasDensity w S 0) (h : T ⊆ S) : HasDensity w T 0 :=
  (w.hasDensity_finite Set.finite_empty).squeeze hs (Set.empty_subset _) h

lemma union (hs : HasDensity w S a) (ht : HasDensity w T b)
    (h : Disjoint S T) : HasDensity w (S ∪ T) (a + b) :=
  (Tendsto.add hs ht).congr (fun n => (w.ratio_union h n).symm)

lemma sdiff (hs : HasDensity w S a) (ht : HasDensity w T b)
    (h : T ⊆ S) : HasDensity w (S \ T) (a - b) := by
  refine (Tendsto.sub hs ht).congr ?_
  intro n
  rw [sub_eq_iff_eq_add, ← w.ratio_union Set.disjoint_sdiff_left, Set.sdiff_union_of_subset h]

lemma compl (hs : HasDensity w S a) : HasDensity w Sᶜ (1 - a) := by
  simpa [Set.sdiff_eq] using w.hasDensity_univ.sdiff hs (Set.subset_univ _)

lemma union_zero (hs : HasDensity w S a) (ht : HasDensity w T 0) :
    HasDensity w (S ∪ T) a := by
  simpa only [Set.union_sdiff_self, add_zero] using
    hs.union (ht.subset_zero (Set.sdiff_subset (t := S))) Set.disjoint_sdiff_right

lemma sdiff_zero (hs : HasDensity w S a) (ht : HasDensity w T 0) :
    HasDensity w (S \ T) a := by
  simpa [Set.sdiff_eq] using (hs.compl.union_zero ht).compl

lemma inter_one (hs : HasDensity w S a) (ht : HasDensity w T 1) :
    HasDensity w (S ∩ T) a := by
  simpa [Set.sdiff_eq] using hs.sdiff_zero (by simpa using ht.compl : HasDensity w Tᶜ 0)

end HasDensity

namespace Scale

/- Filter of sets of asymptotic density one. -/
def full : Filter α where
  sets := {S | HasDensity w S 1}
  univ_sets := w.hasDensity_univ
  sets_of_superset := fun h => HasDensity.superset_one h
  inter_sets := HasDensity.inter_one

lemma mem_full {S : Set α} : S ∈ w.full ↔ HasDensity w S 1 := Iff.rfl

lemma frequently_full {P : α → Prop} :
    (∃ᶠ x in w.full, P x) ↔ ¬ HasDensity w {x | P x} 0 := by
  apply not_congr
  change HasDensity w {x | P x}ᶜ 1 ↔ _
  constructor <;> intro h <;> simpa using h.compl

lemma full_le_cofinite : w.full ≤ cofinite := by
  intro S h
  rw [mem_full]
  change Sᶜ.Finite at h
  simpa using (w.hasDensity_finite h).compl

instance : w.full.NeBot :=
  neBot_iff.mpr (mt empty_mem_iff_bot.mpr (fun h =>
    one_ne_zero (((w.mem_full).mp h).unique (w.hasDensity_finite Set.finite_empty))))

end Scale

variable {w}

lemma HasDensity.frequently {S : Set α} {a : ℝ} (hs : HasDensity w S a) (ha : a ≠ 0) :
    ∃ᶠ x in w.full, x ∈ S :=
  w.frequently_full.mpr fun h => ha (hs.unique h)

lemma HasDensity.congr {S T : Set α} {a : ℝ} (hs : HasDensity w S a)
    (h : ∀ᶠ x in w.full, x ∈ S ↔ x ∈ T) : HasDensity w T a := by
  rw [Filter.eventually_iff, w.mem_full] at h
  have hn : HasDensity w {x | x ∈ S ↔ x ∈ T}ᶜ 0 := by simpa using h.compl
  refine (hs.inter_one h).squeeze (hs.union_zero hn) (fun x hx => hx.2.mp hx.1) ?_
  intro x hx
  exact or_iff_not_imp_left.mpr fun hr e => hr (e.mpr hx)

lemma density_preimage_bijective {β : Type*} {v : Scale β} (f : α → β)
    (hf : Function.Bijective f) (he : w.height = v.height ∘ f) (S : Set β) (a) :
    HasDensity w (f ⁻¹' S) a ↔ HasDensity v S a := by
  have E (T : Set β) : (f ⁻¹' T).ncard = T.ncard := by
    rw [← Set.ncard_image_of_injective _ hf.injective,
      Set.image_preimage_eq _ hf.surjective]
  have : w.ratio (f ⁻¹' S) = v.ratio S := by
    funext n
    simp only [Scale.ratio, he]
    conv => rhs; arg 1; rw [← E]
    conv => rhs; arg 2; rw [← E]
    rfl
  rw [HasDensity, this, HasDensity]

/- ## Places -/

variable (K : Type*) [Field K] [NumberField K]

lemma infinite_places : Infinite (FinPlace K) :=
  Infinite.of_surjective _ FinPlace.resPrime_surjective

def placeScale : Scale (FinPlace K) where
  height v := Ideal.absNorm v.asIdeal
  finite n := (Ideal.finite_setOfPred_absNorm_le n).preimage
    (f := IsDedekindDomain.HeightOneSpectrum.asIdeal)
    (fun _ _ _ _ => IsDedekindDomain.HeightOneSpectrum.ext)
  infinite := infinite_places K

def primeScale : Scale Nat.Primes where
  height p := p.val
  finite n := (Set.finite_Iic n).preimage (f := fun p : Nat.Primes => p.val)
    (fun _ _ _ _ => Subtype.ext)
  infinite := inferInstance

variable {K}

/- Natural density on finite places, by norm. -/
abbrev PlaceDensity (S : Set (FinPlace K)) (d : ℝ) : Prop :=
  HasDensity (placeScale K) S d

/- Natural density on primes. -/
abbrev PrimeDensity (S : Set Nat.Primes) (d : ℝ) : Prop :=
  HasDensity primeScale S d

variable (K) in
/- Filter of places of density one. -/
abbrev fullPlaces : Filter (FinPlace K) := (placeScale K).full

/- Filter of primes of density one. -/
abbrev fullPrimes : Filter Nat.Primes := primeScale.full

lemma placeDensity_iff {S : Set (FinPlace K)} {d : ℝ} :
    PlaceDensity S d ↔
      Tendsto (fun n =>
        {v : FinPlace K | Ideal.absNorm v.asIdeal ≤ n ∧ v ∈ S}.ncard /
        ({v : FinPlace K | Ideal.absNorm v.asIdeal ≤ n}.ncard : ℝ))
        atTop (𝓝 d) :=
  Iff.rfl

lemma primeDensity_iff {S : Set Nat.Primes} {d : ℝ} :
    PrimeDensity S d ↔
      Tendsto (fun n =>
        {p : Nat.Primes | p.val ≤ n ∧ p ∈ S}.ncard /
        ({p : Nat.Primes | p.val ≤ n}.ncard : ℝ)) atTop (𝓝 d) :=
  Iff.rfl

lemma placeDensity_rank_one (h : Module.finrank ℚ K = 1)
    {S : Set Nat.Primes} {d : ℝ} :
    PlaceDensity {v : FinPlace K | v.resPrime ∈ S} d ↔ PrimeDensity S d :=
  density_preimage_bijective FinPlace.resPrime
    ⟨FinPlace.resPrime_injective h, FinPlace.resPrime_surjective⟩
    (funext fun v => v.absNorm_of_rank_one h) S d

end OAI.NumberTheory.Transcendence.PeriodRelations.Frobenius

end

end

/- OAI/NumberTheory/Transcendence/PeriodRelations/Frobenius/Chebotarev.lean -/
section

/- # Natural Chebotarev: interface -/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Frobenius

open Arith Arith.Local Filter

variable {K : IntermediateField ℚ ℂ} [NumberField K]

def Frobs (v : FinPlace K) : Set (GK K) :=
  {σ | ∃ p : Nat.Primes, ∃ ι : qbar →+* Qpbar p, finPlace K ι = v ∧ IsGeoFrobK K ι σ}

lemma frobs_nonempty (v : FinPlace K) : (Frobs v).Nonempty :=
  let ⟨σ, hσ⟩ := exists_geoFrobK K (pointAt v)
  ⟨σ, v.resPrime, pointAt v, finPlace_pointAt _, hσ⟩

/- Conjugacy-invariance. -/
def ClassSet {G : Type*} [Group G] (s : Set G) :=
  ∀ (a : G) ⦃x⦄, x ∈ s → a * x * a⁻¹ ∈ s

section
variable {G : Type*} [Group G] {s : Set G}

lemma ClassSet.iff (h : ClassSet s) (a x) :
    a * x * a⁻¹ ∈ s ↔ x ∈ s := by
  constructor
  · intro hx; simpa [← mul_assoc] using h a⁻¹ hx
  · exact fun hx => h _ hx

lemma ClassSet.compl (h : ClassSet s) : ClassSet sᶜ :=
  fun a x hx => mt (h.iff a x).mp hx
end

lemma classSet_frobs (v : FinPlace K) : ClassSet (Frobs v) := by
  rintro a σ ⟨p, ι, he, hσ⟩
  refine ⟨p, ι.comp (a⁻¹).val.toRingHom,
    ((finPlace_eq_iff ..).mpr (samePlace_pre ι a⁻¹).symm).trans he, ?_⟩
  rw [isGeoFrobK_pre K ι a⁻¹]
  simpa [← mul_assoc] using hσ

/- Natural density for finite quotients, conjugacy-invariant tests. -/
class Chebot : Prop where
  exists_density {K : IntermediateField ℚ ℂ} [NumberField K]
      {G : Type} [Group G] [Finite G]
      (q : GK K →* G) (surj : Function.Surjective q)
      (ho : IsOpen (q.ker : Set (GK K))) {s : Set G} (hs : ClassSet s) :
    PlaceDensity {v | ∃ σ ∈ Frobs v, q σ ∈ s} (s.ncard / (Nat.card G : ℝ))
  degree (K : IntermediateField ℚ ℂ) [NumberField K] :
    ∀ᶠ v in fullPlaces K, v.f = 1
  tendsto_resPrime (K : IntermediateField ℚ ℂ) [NumberField K] :
    Tendsto FinPlace.resPrime (fullPlaces K) fullPrimes

lemma one_sub_compl {G : Type*} [Nonempty G] [Finite G] (s : Set G) :
    (1 : ℝ) - sᶜ.ncard / Nat.card G = s.ncard / Nat.card G := by
  have hp : (Nat.card G : ℝ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  rw [sub_eq_iff_eq_add, ← add_div, ← Nat.cast_add, Set.ncard_add_ncard_compl, div_self hp]

namespace Chebot

variable [Chebot] {G : Type} [Group G] [Finite G]
variable (q : GK K →* G) (surj : Function.Surjective q)
  (ho : IsOpen (q.ker : Set (GK K))) {s : Set G}

include surj ho

lemma forall_density (hs : ClassSet s) :
    PlaceDensity {v | ∀ σ ∈ Frobs v, q σ ∈ s} (s.ncard / (Nat.card G : ℝ)) := by
  simpa [one_sub_compl, Set.compl_ofPred] using (exists_density q surj ho hs.compl).compl

lemma frequently_lift (g : G) :
    ∃ᶠ v in fullPlaces K, ∃ σ ∈ Frobs v, q σ = g := by
  let s := {x | ∃ a, a * x * a⁻¹ = g}
  have hs : ClassSet s := by
    rintro a x ⟨b, hb⟩
    exact ⟨b * a⁻¹, by simpa [← mul_assoc] using hb⟩
  have hn : 0 < s.ncard := (Set.ncard_pos s.toFinite).mpr ⟨g, 1, by simp⟩
  have : 0 < Nat.card G := Nat.card_pos
  refine ((exists_density q surj ho hs).frequently (by positivity)).mono ?_
  rintro v ⟨σ, hσ, a, ha⟩
  obtain ⟨τ, rfl⟩ := surj a
  exact ⟨_, classSet_frobs v τ hσ, by rwa [map_mul, map_mul, map_inv]⟩

end Chebot

end OAI.NumberTheory.Transcendence.PeriodRelations.Frobenius

end

end

/- OAI/NumberTheory/Transcendence/PeriodRelations/Frobenius/Chebotarev/CyclicPreimages.lean -/
section

-- Use private lemmas about HasMean

/- # Chebotarev via cyclic preimages

For finite G and g ∈ G, rational prime p, count pairs (v,x):
v of degree one over p and x ∈ G conjugating a Frobenius representative
into g. We bound this count (cofinitely) by a weight with natural
mean one. This already implies Chebotarev, since summing the bounds
over all g gives no room left over.

Use the fixed field L of the preimage of H = zpowers g:
lift each pair (v,x) to a place w of L over v with g as a
Frobenius; as at most |H| pairs map to a given w, we need only count
primes of L giving g in its cyclic extension. Here use characters
and `PIT`. -/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Frobenius.Chebotarev

open Arith Arith.Local Arith.CFT Arith.Prime.PIT Filter
open scoped Classical

variable {K : IntermediateField ℚ ℂ} [NumberField K]
variable {G : Type} [Group G]

lemma mem_ones (p : Nat.Primes) (v : FinPlace K) :
    v ∈ ones K p ↔ v.resPrime = p ∧ v.f = 1 := by
  erw [ones, Finset.mem_filter, mem_pPlaces, ← Subtype.ext_iff]
  rfl

namespace Abelian

variable (q : GK K →* G) (sur : Function.Surjective q)
    (ho : IsOpen (q.ker : Set (GK K)))

def hits (g : G) (p : Nat.Primes) :=
  (ones K p).filter fun v => ∃ σ ∈ Frobs v, q σ = g

def eval (χ : G →* (↥qbar)ˣ) : G →* ℂ :=
  (qbar.val.toMonoidHom.comp (Units.coeHom _)).comp χ

def gal (χ : G →* (↥qbar)ˣ) : GalChar K :=
  ⟨(Units.coeHom _).comp (χ.comp q), Subgroup.isOpen_mono
    (fun x hx => by
      change ((χ (q x)) : qbar) = 1
      rw [MonoidHom.mem_ker.mp hx, map_one, Units.val_one]) ho⟩

open scoped IsMulCommutative in
lemma orthog [IsMulCommutative G] [Finite G] [Fintype (G →* (↥qbar)ˣ)] (g : G) :
    ∑ χ, eval χ g = if g = 1 then (Nat.card G : ℂ) else 0 := by
  split_ifs with h
  · rw [h, ← CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity G qbar]
    simp [Nat.card_eq_fintype_card]
  obtain ⟨χ, hχ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity G qbar h
  have ne : eval χ g ≠ 1 :=
    fun he => hχ (Units.ext (Subtype.ext he))
  by_contra hn
  apply ne
  apply mul_right_cancel₀ hn
  rw [Finset.mul_sum, one_mul]
  exact Fintype.sum_equiv (Equiv.mulLeft χ) _ _ fun _ => rfl

variable [Reciprocity]

def ψ (χ : G →* (↥qbar)ˣ) : Hecke K := (gal q ho χ).hecke

include sur in
lemma ψ_eq_one (χ : G →* (↥qbar)ˣ) :
    ψ q ho χ = 1 ↔ χ = 1 := by
  rw [ψ, ← GalChar.hecke_one, GalChar.injective_hecke.eq_iff]
  constructor
  · intro he
    refine MonoidHom.ext fun g => ?_
    obtain ⟨σ, rfl⟩ := sur g
    exact Units.ext (show gal q ho χ σ = 1 from he ▸ rfl)
  · rintro rfl; exact CFT.Char.ext fun _ => rfl

variable [Finite G] [IsMulCommutative G]

lemma local_sum [Fintype (G →* (↥qbar)ˣ)] (g : G) (v : FinPlace K)
    (hu : ∀ χ, (ψ q ho χ).Unramified v) (σ : GK K) (hσ : σ ∈ Frobs v) :
    ∑ χ, eval χ g * ((ψ q ho χ).euler v : ℂ) =
      if q σ = g then (Nat.card G : ℂ) else 0 := by
  obtain ⟨p, ι, rfl, hσ⟩ := hσ
  refine (Finset.sum_congr rfl (fun χ _ => show _ = eval χ (g * (q σ)⁻¹) by
    rw [ψ, (gal q ho χ).match_hecke.euler ι (hu χ)
      (g := σ⁻¹) (by rwa [inv_inv]), map_mul, ← map_inv q]
    rfl)).trans ?_
  rw [orthog, mul_inv_eq_one, eq_comm (a := g)]

lemma expansion [Fintype (G →* (↥qbar)ˣ)] (g : G) :
    ∀ᶠ p in cofinite, ∑ χ, eval χ g * CharacterSums.weight (ψ q ho χ) p =
      (↑(Nat.card G) * ↑(hits q g p).card : ℂ) := by
  have hu := eventually_all.mpr (fun χ => (ψ q ho χ).eventually_unramified)
  filter_upwards [((eventually_cofinite.mp hu).image FinPlace.resPrime).compl_mem_cofinite]
    with p hp
  simp_rw [CharacterSums.weight, Finset.mul_sum]
  rw [Finset.sum_comm, mul_comm, ← nsmul_eq_mul, ← Finset.sum_const, hits, Finset.sum_filter]
  refine Finset.sum_congr rfl fun v hv => ?_
  have huv : ∀ χ, (ψ q ho χ).Unramified v :=
    by_contra fun hn => hp ⟨v, hn, ((mem_ones ..).mp hv).1⟩
  split_ifs with h
  · obtain ⟨σ, hσ, he⟩ := h
    rw [local_sum q ho g v huv σ hσ, ite_eq_left he]
  · obtain ⟨σ, hσ⟩ := frobs_nonempty v
    rw [local_sum q ho g v huv σ hσ, ite_eq_right fun he => h ⟨σ, hσ, he⟩]

include sur ho

open scoped IsMulCommutative in
lemma hasMean [Thesis.LTheory.{0}] (g : G) :
    HasMean (fun p => (Nat.card G : ℝ) * (hits q g p).card) 1 := by
  have : Finite (G →* (↥qbar)ˣ) := (Nat.card_pos_iff.mp
    (by rw [CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity]; exact Nat.card_pos)).2
  let := Fintype.ofFinite (G →* (↥qbar)ˣ)
  apply Boundary.hasMean (C := (Nat.card G : ℝ) * Module.finrank ℚ K)
  · refine CharacterSums.weight_boundary (ψ q ho) (fun χ => eval χ g) ?_ _ ?_
    · simp [ψ_eq_one q sur ho, eval]
    · simpa only [Complex.ofReal_mul, Complex.ofReal_natCast] using expansion q ho g
  · intro; positivity
  · intro p
    refine mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ?_) (by positivity)
    exact (Finset.card_filter_le ..).trans ((Finset.card_filter_le ..).trans
      (card_pPlaces_le K p.val))

end Abelian

lemma fiber_agree (p : Nat.Primes) (ι : qbar →+* Qpbar p)
    (σ τ : GQ) (hu : inertia p.val ≤ localGal K (ι.comp σ.toRingHom))
    (hf : (finPlace K (ι.comp σ.toRingHom)).f = 1)
    (he : finPlace K (ι.comp σ.toRingHom) = finPlace K (ι.comp τ.toRingHom)) :
    σ⁻¹ * τ ∈ GK K := by
  have htop : localGal K (ι.comp σ.toRingHom) = ⊤ := by
    rw [← localField_eq_bot, localField_eq_bot_iff, FinPlace.deg,
      (inertia_le_localGal_iff ..).mp hu, one_mul, hf]
  obtain ⟨g, hg⟩ := ((finPlace_eq_iff ..).mp he).exists_post_eq
  have hg' : g ∈ localGal K (ι.comp σ.toRingHom) := htop ▸ trivial
  rw [mem_GK]
  intro x hx
  have e := hg x hx
  rw [← resQ_apply, (mem_GK K).mp ((mem_localGal ..).mp hg') x hx] at e
  change σ.symm (τ x) = x
  rw [← show σ x = τ x from ι.injective e, σ.symm_apply_apply]

section
variable [Fintype G] (q : GK K →* G) (fr : FinPlace K → GK K)

/- Pairs (v,x) taking the chosen Frobenius to the prescribed element. -/
def pairs (g : G) (p : Nat.Primes) :=
  ((ones K p) ×ˢ Finset.univ).filter fun (v, x) => x⁻¹ * q (fr v) * x = g

lemma mem_pairs (g : G) (p : Nat.Primes) (v : FinPlace K) (x : G) :
    (v, x) ∈ pairs q fr g p ↔ v ∈ ones K p ∧ x⁻¹ * q (fr v) * x = g := by
  simp [pairs]

variable {q fr} (sur : Function.Surjective q)
    (hfr : ∀ v, fr v ∈ Frobs v)

include sur hfr

lemma pair_bound {g : G} (H : Subgroup G) (hg : g ∈ H)
    {L : IntermediateField ℚ ℂ} [NumberField L] (h : K ≤ L)
    (he : GKrel K L = H.comap q)
    (q' : GK L →* H) (hq' : ∀ σ, (q' σ).val = q (Subgroup.inclusion (GK_antitone h) σ))
    (p : Nat.Primes) (hu : ∀ ι : qbar →+* Qpbar p, inertia p.val ≤ localGal L ι) :
    (pairs q fr g p).card ≤ Nat.card H * (Abelian.hits q' ⟨g, hg⟩ p).card := by
  have ex : ∀ v ∈ ones K p, ∃ ι : qbar →+* Qpbar p,
      finPlace K ι = v ∧ IsGeoFrobK K ι (fr v) := by
    intro v hv
    obtain ⟨r, ι, rfl, hι⟩ := hfr v
    have rp : r = p := (Subtype.ext (by simp) : (finPlace K ι).resPrime = r).symm.trans
      ((mem_ones ..).mp hv).1
    subst r
    exact ⟨ι, rfl, hι⟩
  choose! i hi hf using ex
  choose τ hτ using sur
  let j v x := (i v).comp (τ x).val.toRingHom
  have mem σ : (σ : GK K).val ∈ GK L ↔ q σ ∈ H := by
    rw [← mem_GKrel, he, Subgroup.mem_comap]
  have hj v (hv : v ∈ ones K p) x : finPlace K (j v x) = v := by
    exact ((finPlace_eq_iff ..).mpr (samePlace_pre (i v) (τ x)).symm).trans (hi v hv)
  refine Finset.card_le_mul_card_image_of_maps_to (f := fun a => finPlace L (j a.1 a.2))
    ?_ _ ?_
  · rintro ⟨v, x⟩ hx
    obtain ⟨hv, hx⟩ := (mem_pairs ..).mp hx
    let σ := (τ x)⁻¹ * fr v * τ x
    have qs : q σ = g := by simpa [σ, hτ] using hx
    have sl : σ.val ∈ GK L := (mem _).mpr (by rwa [qs])
    have sf : IsGeoFrobK K (j v x) σ := by
      rw [isGeoFrobK_pre K _ (τ x)]
      simpa [σ, ← mul_assoc] using hf v hv
    have hd := sf.resDeg_eq h sl
    rw [resDeg_eq_f, resDeg_eq_f, hj v hv, ((mem_ones ..).mp hv).2] at hd
    exact Finset.mem_filter.mpr ⟨(mem_ones ..).mpr ⟨Subtype.ext (by simp), hd⟩, ⟨_, sl⟩,
      ⟨p, _, rfl, sf.baseChange h sl⟩,
      Subtype.ext ((hq' _).trans qs)⟩
  · intro w hw
    let t := {a ∈ pairs q fr g p | finPlace L (j a.1 a.2) = w}
    change t.card ≤ _
    rcases t.eq_empty_or_nonempty with he | ⟨⟨v, x⟩, hx⟩
    · rw [he, Finset.card_empty]; exact Nat.zero_le _
    obtain ⟨hx0, hx⟩ := Finset.mem_filter.mp hx
    have hv := ((mem_pairs ..).mp hx0).1
    have hd : (finPlace L (j v x)).f = 1 :=
      hx ▸ ((mem_ones ..).mp (Finset.mem_filter.mp hw).1).2
    have rel {u y} (hy : (u, y) ∈ t) : v = u ∧ x⁻¹ * y ∈ H := by
      obtain ⟨hy0, hy⟩ := Finset.mem_filter.mp hy
      have e := hx.trans hy.symm
      have e' := ((finPlace_eq_iff ..).mp e).of_le h
      have : v = u := by
        simpa only [hj v hv, hj u ((mem_pairs ..).mp hy0).1] using (finPlace_eq_iff ..).mpr e'
      subst u
      have hm := fiber_agree p (i v) (τ x) (τ y) (hu _) hd e
      exact ⟨rfl, by simpa only [map_mul, map_inv, hτ] using (mem ((τ x)⁻¹ * τ y)).mp hm⟩
    rw [← Set.ncard_coe_finset t, ← Nat.card_coe_set_eq]
    exact Nat.card_le_card_of_injective (fun a => ⟨x⁻¹ * a.val.2, (rel a.prop).2⟩)
      (fun a b hab => Subtype.ext (Prod.ext
        ((rel a.prop).1.symm.trans (rel b.prop).1)
        (mul_left_cancel (congrArg Subtype.val hab))))

variable [Reciprocity] [Thesis.LTheory.{0}]

lemma majorant (ho : IsOpen (q.ker : Set (GK K))) (g : G) :
    ∃ w, HasMean w 1 ∧ ∀ᶠ p in cofinite, ((pairs q fr g p).card : ℝ) ≤ w p := by
  let H := Subgroup.zpowers g
  obtain ⟨L, _, h, he⟩ := exists_GKrel_eq (H.comap q) (Subgroup.isOpen_mono
    (fun σ hσ => Subgroup.mem_comap.mpr (by rw [MonoidHom.mem_ker.mp hσ]; exact H.one_mem))
    ho)
  let i := Subgroup.inclusion (GK_antitone h)
  let q' : GK L →* H := (q.comp i).codRestrict _ (fun σ =>
    Subgroup.mem_comap.mp (he ▸ mem_GKrel.mpr σ.prop : i σ ∈ H.comap q))
  have sur' : Function.Surjective q' := by
    rintro ⟨x, hx⟩
    obtain ⟨σ, rfl⟩ := sur x
    have : σ.val ∈ GK L := mem_GKrel.mp (he.symm ▸ Subgroup.mem_comap.mpr hx)
    exact ⟨⟨σ, this⟩, Subtype.ext rfl⟩
  have ho' : IsOpen (q'.ker : Set (GK L)) := by
    rw [show (q'.ker : Set (GK L)) = i ⁻¹' (q.ker : Set (GK K)) from
      Set.ext fun σ => MonoidHom.mem_ker.trans Subtype.ext_iff]
    exact ho.preimage (continuous_subtype_val.subtype_mk _)
  refine ⟨_, Abelian.hasMean q' sur' ho' ⟨g, Subgroup.mem_zpowers _⟩, ?_⟩
  filter_upwards [eventually_inertia_le L] with p hp
  exact_mod_cast pair_bound sur hfr H (Subgroup.mem_zpowers g) h he q' (fun _ => rfl) p hp

end

/- ## Squeezing -/

lemma log_nn (n : ℕ) : 0 ≤ Real.log n / n := by
  rcases n with _|n
  · simp
  · exact div_nonneg (Real.log_nonneg (by exact_mod_cast Nat.succ_pos n)) (by positivity)

lemma hasMean_zero : HasMean (fun _ => 0) 0 := by
  simp [HasMean]

lemma sub {f g : Nat.Primes → ℝ} {x y} (hf : HasMean f x) (hg : HasMean g y) :
    HasMean (fun p => f p - g p) (x - y) :=
  (Tendsto.sub hf hg).congr fun n => by rw [Finset.sum_sub_distrib, mul_sub]

lemma squeeze {f g h : Nat.Primes → ℝ} {x} (hf : HasMean f x) (hh : HasMean h x)
    (l : ∀ p, f p ≤ g p) (r : ∀ p, g p ≤ h p) : HasMean g x :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le hf hh
    (fun n => mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ => l p) (log_nn n))
    (fun n => mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ => r p) (log_nn n))

lemma squeeze_of_sum {I : Type} [Fintype I] (f : I → Nat.Primes → ℝ) (a : I → ℝ)
    (hs : HasMean (fun p => ∑ i, f i p) (∑ i, a i))
    (hm : ∀ i, ∃ w, HasMean w (a i) ∧ ∀ᶠ p in cofinite, f i p ≤ w p)
    (i : I) : HasMean (f i) (a i) := by
  choose v hv hm using hm
  let w i p := max (v i p) (f i p)
  have hw i : HasMean (w i) (a i) :=
    (hv i).congr ((hm i).mono fun p hp => (max_eq_left hp).symm)
  have sum0 : HasMean (fun p => ∑ i, (w i p - f i p)) 0 := by
    simpa [Finset.sum_sub_distrib] using sub (HasMean.sum hw) hs
  have term_nn i p : 0 ≤ w i p - f i p := sub_nonneg.mpr (le_max_right ..)
  have term0 : HasMean (fun p => w i p - f i p) 0 :=
    squeeze hasMean_zero sum0 (term_nn i)
      (fun p => Finset.single_le_sum (fun j _ => term_nn j p) (Finset.mem_univ i))
  simpa using sub (hw i) term0

section

variable [Fintype G]
variable (q : GK K →* G) (sur : Function.Surjective q)
  (ho : IsOpen (q.ker : Set (GK K)))
  (fr : FinPlace K → GK K) (hfr : ∀ v, fr v ∈ Frobs v)

lemma sum_pairs {s : Finset G} (hs : ClassSet (s : Set G)) (p : Nat.Primes) :
    ∑ g ∈ s, ((pairs q fr g p).card : ℝ) =
      Fintype.card G * ((ones K p).filter fun v => q (fr v) ∈ s).card := by
  rw [← Nat.cast_sum, ← Nat.cast_mul, mul_comm, ← Finset.card_univ, ← Finset.card_product]
  let F (a : FinPlace K × G) := a.2⁻¹ * q (fr a.1) * a.2
  congr 1
  refine (Finset.sum_card_fiberwise_eq_card_filter ((ones K p) ×ˢ Finset.univ) s F).trans ?_
  congr 1
  ext ⟨v, x⟩
  have : F (v,x) ∈ s ↔ q (fr v) ∈ s := by simpa [F] using hs.iff x⁻¹ (q (fr v))
  simp [this]

variable [Reciprocity] [Thesis.LTheory.{0}]
include sur ho hfr

lemma hasMean_pairs (g : G) : HasMean (fun p => ((pairs q fr g p).card : ℝ)) 1 := by
  refine squeeze_of_sum _ (fun _ => 1) ?_ (majorant sur hfr ho) g
  have hs : ClassSet ((Finset.univ : Finset G) : Set G) := by
    intro _ _ _; simp
  simp_rw [sum_pairs q fr hs]
  simpa using (hasMean_ones K).const_mul (Fintype.card G)

lemma hasMean_classSet {s : Finset G} (hs : ClassSet (s : Set G)) :
    HasMean (fun p => (((ones K p).filter fun v => q (fr v) ∈ s).card : ℝ))
      (s.card / (Fintype.card G : ℝ)) := by
  have h : HasMean (fun p => ∑ g ∈ s, ((pairs q fr g p).card : ℝ)) s.card := by
    simp_rw [← Finset.sum_attach s]
    simpa using HasMean.sum (fun g : s => hasMean_pairs q sur ho fr hfr g)
  simp_rw [sum_pairs q fr hs] at h
  simpa [div_eq_inv_mul, ← mul_assoc] using h.const_mul (Fintype.card G : ℝ)⁻¹

end

/- ## Prime counting to density -/

open Topology

def count (S : Set (FinPlace K)) (n : ℕ) :=
  (((placeScale K).finite n).toFinset).filter fun v => v ∈ S

lemma mem_count {S : Set (FinPlace K)} {v : FinPlace K} {n} :
    v ∈ count S n ↔ Ideal.absNorm v.asIdeal ≤ n ∧ v ∈ S := by
  rw [count, Finset.mem_filter, Set.Finite.mem_toFinset]
  rfl

lemma resPrime_le (v : FinPlace K) : v.resPrime.val ≤ v.asIdeal.absNorm := by
  rw [v.absNorm_eq]
  exact le_self_pow₀ v.resPrime.property.one_lt.le v.f_pos.ne'

lemma card_le (s : Finset (FinPlace K)) (t : Finset Nat.Primes)
    (h : ∀ v ∈ s, v.resPrime ∈ t) :
    s.card ≤ Module.finrank ℚ K * t.card :=
  Finset.card_le_mul_card_image_of_maps_to h _ fun p _ =>
    (Finset.card_le_card (fun _ hv =>
      mem_pPlaces.mpr (congrArg (fun a : Nat.Primes => a.val) (Finset.mem_filter.mp hv).2))).trans
      (card_pPlaces_le K p.val)

def high (S : Set (FinPlace K)) (n : ℕ) := (count S n).filter fun v => ¬ v.f = 1

lemma card_primes_le (n : ℕ) : (primes n).card ≤ n := by
  conv => rhs; rw [← Nat.card_Ioc 0 n |>.trans (Nat.sub_zero _)]
  exact Finset.card_le_card_of_injOn Subtype.val
    (fun p hp => Finset.mem_Ioc.mpr ⟨p.property.pos, mem_primes.mp hp⟩)
    Subtype.val_injective.injOn

lemma high_le (S : Set (FinPlace K)) (n : ℕ) :
    (high S n).card ≤ Module.finrank ℚ K * n.sqrt := by
  refine (card_le _ (primes n.sqrt) ?_).trans (Nat.mul_le_mul_left _ (card_primes_le _))
  intro v hv
  obtain ⟨hv, hf⟩ := Finset.mem_filter.mp hv
  rw [mem_primes, Nat.le_sqrt, ← sq]
  refine le_trans ?_ (mem_count.mp hv).1
  rw [v.absNorm_eq]
  exact pow_le_pow_right₀ v.resPrime.property.one_lt.le (by have := v.f_pos; omega)

def onesIn (S : Set (FinPlace K)) (p : Nat.Primes) :=
  (ones K p).filter fun v => v ∈ S

lemma count_eq (S : Set (FinPlace K)) (n : ℕ) :
    (count S n).card = ∑ p ∈ primes n, (onesIn S p).card + (high S n).card := by
  rw [← Finset.card_filter_add_card_filter_not (p := fun v => v.f = 1)]
  congr 1
  rw [Finset.card_eq_sum_card_fiberwise (t := primes n) (f := FinPlace.resPrime)]
  · refine Finset.sum_congr rfl fun p hp => congrArg Finset.card ?_
    ext v
    simp only [onesIn, Finset.mem_filter, mem_count, mem_ones]
    exact ⟨fun ⟨⟨⟨_, hv⟩, hf⟩, he⟩ => ⟨⟨he, hf⟩, hv⟩,
      fun ⟨⟨he,hf⟩,hv⟩ => ⟨⟨⟨by simpa [v.absNorm_eq,hf,he] using mem_primes.mp hp,hv⟩,hf⟩,he⟩⟩
  · exact fun v hv => mem_primes.mpr
      ((resPrime_le v).trans (mem_count.mp (Finset.mem_filter.mp hv).1).1)

lemma tendsto_high (S : Set (FinPlace K)) :
    Tendsto (fun n : ℕ => Real.log n / n * (high S n).card) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => Real.log n / Real.sqrt n) atTop (𝓝 0) := by
    simp_rw [Real.sqrt_eq_rpow]
    exact (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).tendsto_div_nhds_zero.comp
      tendsto_natCast_atTop_atTop
  have hm := h.const_mul (Module.finrank ℚ K : ℝ)
  rw [mul_zero] at hm
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hm
    (Eventually.of_forall fun n => mul_nonneg (log_nn n) (Nat.cast_nonneg _)) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hle : (n.sqrt : ℝ) ≤ Real.sqrt n :=
    Real.le_sqrt_of_sq_le (by rw [sq]; exact_mod_cast Nat.sqrt_le n)
  calc
    _ ≤ Real.log n / n * (Module.finrank ℚ K * Real.sqrt n) :=
      mul_le_mul_of_nonneg_left (le_trans (by exact_mod_cast high_le S n)
        (mul_le_mul_of_nonneg_left hle (by positivity))) (log_nn n)
    _ = _ := by field_simp; rw [Real.sq_sqrt (by positivity)]; ring

lemma tendsto_count {S : Set (FinPlace K)} {a}
    (h : HasMean (fun p => ((onesIn S p).card : ℝ)) a) :
    Tendsto (fun n : ℕ => Real.log n / n * (count S n).card) atTop (𝓝 a) := by
  simpa only [count_eq, Nat.cast_add, Nat.cast_sum, mul_add, add_zero] using
    Tendsto.add h (tendsto_high S)

variable [Thesis.LTheory.{0}]

lemma density {S : Set (FinPlace K)} {a}
    (h : HasMean (fun p => ((onesIn S p).card : ℝ)) a) :
    PlaceDensity S a := by
  have hu : HasMean (fun p => ((onesIn (Set.univ : Set (FinPlace K)) p).card : ℝ)) 1 := by
    simpa [onesIn] using hasMean_ones K
  have ht := (tendsto_count h).div (tendsto_count hu) one_ne_zero
  rw [div_one] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with n hn
  have hn' : (1 : ℝ) < n := by exact_mod_cast hn
  have hl : Real.log n / n ≠ 0 := div_ne_zero (Real.log_pos hn').ne' (lt_trans zero_lt_one hn').ne'
  rw [Pi.div_apply, Scale.ratio, mul_div_mul_left _ _ hl]
  have e (T : Set (FinPlace K)) :
      (count T n : Set _) = {v | (placeScale K).height v ≤ n} ∩ T :=
    Set.ext fun _ => mem_count
  simp_rw [← Set.ncard_coe_finset, e]
  simp

lemma prime_mean : HasMean (fun _ => 1) 1 := by
  simpa using Cyclic.total (1 : GQ →* Unit) (fun _ => ⟨1, rfl⟩) (.const _)

lemma prime_mean_ind {s : Set Nat.Primes} {a : ℝ} (hs : PrimeDensity s a) :
    HasMean (fun p => if p ∈ s then 1 else 0) a := by
  have h := Tendsto.mul prime_mean hs
  rw [one_mul] at h
  refine h.congr' ?_
  filter_upwards [primeScale.total_atTop.eventually (eventually_gt_atTop 0)] with n hn
  have e : {p | primeScale.height p ≤ n} = primes n := Set.ext fun _ => mem_primes.symm
  rw [e, Set.ncard_coe_finset] at hn
  rw [Scale.ratio, e, show (primes n : Set Nat.Primes) ∩ s =
    (primes n).filter (· ∈ s) by ext; simp [mem_primes, primeScale],
    Set.ncard_coe_finset, Set.ncard_coe_finset, ← Finset.sum_filter]
  simp [mul_assoc, mul_div_cancel₀ _ hn.ne']

variable (K) in
lemma density_pull {s : Set Nat.Primes} (hs : PrimeDensity s 0) :
    PlaceDensity {v : FinPlace K | v.resPrime ∈ s} 0 := by
  have h := (prime_mean_ind hs).const_mul (Module.finrank ℚ K)
  rw [mul_zero] at h
  refine density (squeeze hasMean_zero h (fun _ => Nat.cast_nonneg _) fun p => ?_)
  split_ifs with hp
  · rw [mul_one, Nat.cast_le]
    exact (Finset.card_filter_le ..).trans
      ((Finset.card_filter_le ..).trans (card_pPlaces_le K p.val))
  · rw [mul_zero, Nat.cast_nonpos, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro v hv
    obtain ⟨hv, (hv' : v.resPrime ∈ s)⟩ := Finset.mem_filter.mp hv
    exact hp (((mem_ones ..).mp hv).1 ▸ hv')

end OAI.NumberTheory.Transcendence.PeriodRelations.Frobenius.Chebotarev

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Frobenius

open Arith Chebotarev

theorem Chebot.of_hypotheses [CFT.Reciprocity] [Thesis.LTheory.{0}] : Chebot where
  degree K _ := by
    refine density ?_
    have e p : onesIn {v : FinPlace K | v.f = 1} p = Prime.PIT.ones K p := by
      ext v
      simp [onesIn, mem_ones]
    simp_rw [e]
    exact Prime.PIT.hasMean_ones K
  tendsto_resPrime K _ := by
    intro s (hs : PrimeDensity s 1)
    change PlaceDensity (FinPlace.resPrime ⁻¹' s) 1
    have hc : PrimeDensity sᶜ 0 := by simpa using hs.compl
    simpa [Set.preimage, Set.compl_ofPred] using (density_pull K hc).compl
  exists_density {K} _ {G} _ _ q sur ho {s} hs := by
    classical
    let := Fintype.ofFinite G
    have sel (v) : ∃ σ ∈ Frobs v, (q σ ∈ s ↔ ∃ τ ∈ Frobs v, q τ ∈ s) := by
      by_cases h : ∃ τ ∈ Frobs v, q τ ∈ s
      · obtain ⟨τ, hτ, ht⟩ := h
        exact ⟨τ, hτ, (iff_of_true ht ⟨τ,hτ,ht⟩)⟩
      · obtain ⟨τ, hτ⟩ := frobs_nonempty v
        exact ⟨τ, hτ, iff_of_false (fun ht => h ⟨τ,hτ,ht⟩) h⟩
    choose fr hfr he using sel
    refine density ?_
    rw [Set.ncard_eq_toFinset_card', Nat.card_eq_fintype_card]
    simpa only [onesIn, Set.mem_ofPred_eq, Set.mem_toFinset, he] using
      hasMean_classSet q sur ho fr hfr (s := s.toFinset) (by simpa)

end OAI.NumberTheory.Transcendence.PeriodRelations.Frobenius

end

end
