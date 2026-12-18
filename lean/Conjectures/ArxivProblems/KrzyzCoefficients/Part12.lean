import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Vector.Mem
import Conjectures.ArxivProblems.KrzyzCoefficients.Part11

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

/- Original module Krzyz.Numerator. -/
section SourceNumerator

/-!
# The zeros counted in §1

We clear the denominators of the slope in the exponential variable.
At a pole precisely one summand survives. Its nonvanishing uses both the
positivity of the mass and the distinctness of the nodes.
-/

section
noncomputable section
namespace Krzyz.Phase

open Polynomial
open scoped Topology

variable {n N : ℕ} {f : ℂ → ℂ} (a : Atoms N f)

/-- The squared pole factors belonging to a subset of atoms. -/
def denominator (s : Finset (Fin N)) : Polynomial ℂ :=
  ∏ j ∈ s, (1 - C (a.node j) * X) ^ 2

/-- Numerator of the phase slope after clearing all squared pole factors. -/
def numerator (n : ℕ) : Polynomial ℂ :=
  (∑ j, C ((a.mass j : ℂ) * (-2 * a.node j)) * X *
    denominator a (Finset.univ.erase j)) - C (n : ℂ) * denominator a Finset.univ

lemma denominator_eval (s : Finset (Fin N)) (w : ℂ) :
    (denominator a s).eval w = ∏ j ∈ s, (1 - a.node j * w) ^ 2 := by
  simp [denominator, eval_prod]

lemma denominator_natDegree (s : Finset (Fin N)) :
    (denominator a s).natDegree = 2 * s.card := by
  have h (j : Fin N) : (1 - C (a.node j) * X).natDegree = 1 := by
    have hj : a.node j ≠ 0 := norm_pos_iff.mp (by rw [a.unit j]; exact zero_lt_one)
    have hX := natDegree_C_mul_X _ hj
    rw [natDegree_sub_eq_right_of_natDegree_lt (by rw [natDegree_one, hX]; decide), hX]
  unfold denominator
  rw [natDegree_prod]
  · simp only [natDegree_pow, h, mul_one, Finset.sum_const, smul_eq_mul]
    exact Nat.mul_comm _ _
  · intro j _
    exact pow_ne_zero _ (ne_zero_of_natDegree_gt (n := 0) (by rw [h]; decide))

set_option maxHeartbeats 1000000 in
lemma numerator_eval (n : ℕ) {w : ℂ} (hw : ∀ j, a.node j * w ≠ 1) :
    (numerator a n).eval w = slope a n w * ∏ j, (1 - a.node j * w) ^ 2 := by
  simp only [numerator, eval_sub, eval_finsetSum, eval_mul, eval_C, eval_X,
    denominator_eval, slope, sub_mul, Finset.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.mul_prod_erase _ (fun i => (1 - a.node i * w) ^ 2) (Finset.mem_univ j)]
  have hij := sub_ne_zero.mpr (hw j).symm
  field_simp

lemma numerator_eval_zero (n : ℕ) :
    (numerator a n).eval 0 = -(n : ℂ) := by
  rw [numerator_eval a n (by simp)]
  simp [slope]

theorem numerator_ne_zero (hn : 1 ≤ n) : numerator a n ≠ 0 := by
  intro he
  have h := numerator_eval_zero a n
  simp [he] at h
  omega

theorem numerator_natDegree (hn : 1 ≤ n) :
    (numerator a n).natDegree = 2 * N := by
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
  by_cases hN : N = 0
  · subst N
    simp [numerator, denominator]
  have hd : (C (n : ℂ) * denominator a Finset.univ).natDegree = 2 * N := by
    rw [natDegree_C_mul hn', denominator_natDegree, Finset.card_univ, Fintype.card_fin]
  unfold numerator
  rw [natDegree_sub_eq_right_of_natDegree_lt, hd]
  rw [hd]
  apply lt_of_le_of_lt (b := 2 * N - 1) _ (by omega)
  apply natDegree_sum_le_of_forall_le
  intro i hi
  refine natDegree_mul_le.trans ?_
  rw [denominator_natDegree, Finset.card_erase_of_mem hi, Finset.card_univ,
    Fintype.card_fin]
  refine (Nat.add_le_add_right natDegree_mul_le _).trans ?_
  rw [natDegree_C, natDegree_X]
  omega

theorem numerator_card_roots (hn : 1 ≤ n) : (numerator a n).roots.card = 2 * N := by
  rw [IsAlgClosed.card_roots_eq_natDegree, numerator_natDegree a hn]

theorem numerator_eval_ne_zero_of_pole (n : ℕ) {w : ℂ} {i : Fin N} (hi : a.node i * w = 1) :
    (numerator a n).eval w ≠ 0 := by
  have hw : w ≠ 0 := right_ne_zero_of_mul_eq_one hi
  have hv (s : Finset (Fin N)) (his : i ∈ s) : (denominator a s).eval w = 0 := by
    rw [denominator_eval]
    exact Finset.prod_eq_zero his (by simp [hi])
  have he : (denominator a (Finset.univ.erase i)).eval w ≠ 0 := by
    rw [denominator_eval, Finset.prod_ne_zero_iff]
    intro j hj
    apply pow_ne_zero
    exact sub_ne_zero.mpr fun h => (Finset.mem_erase.mp hj).1
      (a.distinct (mul_right_cancel₀ hw (h.symm.trans hi.symm)))
  simp only [numerator, eval_sub, eval_finsetSum, eval_mul, eval_C, eval_X,
    hv _ (Finset.mem_univ i), mul_zero, sub_zero]
  rw [Finset.sum_eq_single i]
  · have hm : (a.mass i : ℂ) ≠ 0 := by exact_mod_cast (a.positive i).ne'
    rw [mul_assoc _ _ w, mul_assoc _ _ w, hi]
    exact mul_ne_zero (mul_ne_zero hm (by norm_num)) he
  · intro j _ hji
    rw [hv _ (Finset.mem_erase.mpr ⟨hji.symm, Finset.mem_univ i⟩), mul_zero]
  · simp

theorem numerator_root_regular {w : ℂ} (hw : w ∈ (numerator a n).roots) :
    ∀ j, a.node j * w ≠ 1 := by
  have hz : (numerator a n).eval w = 0 := isRoot_of_mem_roots hw
  exact fun _ h => numerator_eval_ne_zero_of_pole a n h hz


theorem mem_numerator_roots_iff (hn : 1 ≤ n) {w : ℂ} :
    w ∈ (numerator a n).roots ↔ (∀ j, a.node j * w ≠ 1) ∧ slope a n w = 0 := by
  constructor
  · intro h
    have hw := numerator_root_regular a h
    have he : (numerator a n).eval w = 0 := isRoot_of_mem_roots h
    rw [numerator_eval a n hw] at he
    exact ⟨hw, (mul_eq_zero.mp he).resolve_right (Finset.prod_ne_zero_iff.mpr
      (fun i _ => pow_ne_zero _ (sub_ne_zero.mpr (hw i).symm)))⟩
  · rintro ⟨hw, hs⟩
    rw [mem_roots (numerator_ne_zero a hn), IsRoot.def, numerator_eval a n hw, hs, zero_mul]

private lemma polynomial_order (p : Polynomial ℂ) (hp : p ≠ 0) (w : ℂ) :
    analyticOrderAt (fun v => p.eval v) w = ↑(p.rootMultiplicity w) := by
  obtain ⟨q, hq, hnd⟩ := p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hp w
  apply (p.differentiable.analyticAt w).analyticOrderAt_eq_natCast.mpr
  refine ⟨fun v => q.eval v, q.differentiable.analyticAt w,
    fun he => hnd (dvd_iff_isRoot.mpr he), .of_forall ?_⟩
  intro v
  calc
    _ = ((X - C w) ^ p.rootMultiplicity w * q).eval v := congrArg (eval v) hq
    _ = _ := by simp [smul_eq_mul]

lemma analytic_slope (n : ℕ) {w : ℂ} (hw : ∀ j, a.node j * w ≠ 1) :
    AnalyticAt ℂ (slope a n) w := by
  unfold slope
  refine (Finset.analyticAt_fun_sum _ ?_).sub analyticAt_const
  intro j _
  have h : AnalyticAt ℂ (fun v => a.node j * v) w := analyticAt_const.mul analyticAt_id
  exact analyticAt_const.mul ((analyticAt_const.mul h).div ((analyticAt_const.sub h).pow 2)
    (pow_ne_zero _ (sub_ne_zero.mpr (hw j).symm)))

/-- Multiplicities in the polynomial count agree with analytic orders of
the slope at every ordinary point. -/
theorem analyticOrderAt_slope (hn : 1 ≤ n) {w : ℂ} (hw : ∀ j, a.node j * w ≠ 1) :
    analyticOrderAt (slope a n) w = ↑((numerator a n).rootMultiplicity w) := by
  have hd := (denominator a Finset.univ).differentiable.analyticAt w
  have hne : (denominator a Finset.univ).eval w ≠ 0 := by
    rw [denominator_eval, Finset.prod_ne_zero_iff]
    exact fun i _ => pow_ne_zero _ (sub_ne_zero.mpr (hw i).symm)
  have he : (fun v => (numerator a n).eval v) =ᶠ[𝓝 w]
      slope a n * (fun v => (denominator a Finset.univ).eval v) := by
    have hreg : ∀ᶠ v in 𝓝 w, ∀ j, a.node j * v ≠ 1 :=
      Filter.eventually_all.mpr fun j =>
        (continuousAt_const.mul continuousAt_id).eventually_ne (hw j)
    filter_upwards [hreg] with v hv
    rw [Pi.mul_apply, numerator_eval a n hv, denominator_eval]
  rw [← polynomial_order _ (numerator_ne_zero a hn), analyticOrderAt_congr he,
    analyticOrderAt_mul (analytic_slope a n hw) hd,
    hd.analyticOrderAt_eq_zero.mpr hne, add_zero]

/-- The exponential lift does not change the order, since it has
nonzero derivative for every positive index. -/
theorem analyticOrderAt_slope_lift (hn : 1 ≤ n) {z : ℂ} (hz : RegularAt a n z) :
    analyticOrderAt (fun v => slope a n (lift n v)) z =
      ↑((numerator a n).rootMultiplicity (lift n z)) := by
  have hd : deriv (lift n) z ≠ 0 := by
    rw [(lift_deriv n z).deriv]
    exact mul_ne_zero (Complex.exp_ne_zero _)
      (div_ne_zero Complex.I_ne_zero (by exact_mod_cast Nat.ne_of_gt hn))
  exact (analyticOrderAt_comp_of_deriv_ne_zero (f := slope a n)
    (analytic_lift n z) hd).trans (analyticOrderAt_slope a hn hz)

/-- Critical points of the phase have exactly the multiplicity of
the corresponding polynomial root. -/
theorem analyticOrderAt_deriv_Q (hn : 1 ≤ n) {z : ℂ} (hz : RegularAt a n z) :
    analyticOrderAt (deriv (Q a n)) z =
      ↑((numerator a n).rootMultiplicity (lift n z)) := by
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
  have he : deriv (Q a n) =ᶠ[𝓝 z]
      (slope a n ∘ lift n) * (fun _ => -(n : ℂ)⁻¹) := by
    have hreg : ∀ᶠ v in 𝓝 z, RegularAt a n v :=
      Filter.eventually_all.mpr fun j =>
        (continuousAt_const.mul (analytic_lift n z).continuousAt).eventually_ne (hz j)
    filter_upwards [hreg] with v hv
    rw [(hasDerivAt_Q a hn hv).deriv, Pi.mul_apply, Function.comp_apply, div_eq_mul_inv,
      neg_mul, mul_neg]
  have hc : AnalyticAt ℂ (fun _ : ℂ => -(n : ℂ)⁻¹) z := analyticAt_const
  rw [analyticOrderAt_congr he,
    analyticOrderAt_mul ((analytic_slope a n hz).comp (analytic_lift n z)) hc,
    hc.analyticOrderAt_eq_zero.mpr (neg_ne_zero.mpr (inv_ne_zero hn')), add_zero]
  exact analyticOrderAt_slope_lift a hn hz

theorem analyticOrderAt_Q_sub (hn : 1 ≤ n) {z : ℂ} (hz : RegularAt a n z) :
    analyticOrderAt (fun v => Q a n v - Q a n z) z =
      ↑((numerator a n).rootMultiplicity (lift n z) + 1 : ℕ) := by
  rw [← (analytic_Q a hz).analyticOrderAt_deriv_add_one, analyticOrderAt_deriv_Q a hn hz,
    Nat.cast_add, Nat.cast_one]

theorem sum_numerator_multiplicities (hn : 1 ≤ n) :
    ∑ w ∈ (numerator a n).roots.toFinset, (numerator a n).rootMultiplicity w = 2 * N := by
  simp_rw [← count_roots]
  rw [Multiset.toFinset_sum_count_eq, numerator_card_roots a hn]

end Krzyz.Phase
end
end

end SourceNumerator

/- Original module Krzyz.EnumRoots. -/
section SourceEnumRoots

/-!
# Counting slope roots in a gap

We index the roots with repetition. A bound of two on the distinct
roots and on their individual multiplicities gives a bound of two on
the indices if any double root is the only root in the gap.
-/

section
noncomputable section
namespace Krzyz.Phase

open Polynomial

variable {k n N : ℕ} {f : ℂ → ℂ}

/-- An enumeration of the multiset of roots, with one index for each
occurrence. No choice of an order on the complex plane is needed. -/
theorem exists_root_enumeration (p : Polynomial ℂ) (h : p.roots.card = k) :
    ∃ r : Fin k → ℂ, (∀ i, r i ∈ p.roots) ∧
      ∀ w, (Finset.univ.filter (fun i => r i = w)).card = p.rootMultiplicity w := by
  let v : List.Vector ℂ k := ⟨p.roots.toList, p.roots.length_toList.trans h⟩
  refine ⟨v.get, fun i => Multiset.mem_toList.mp (v.get_mem i), fun w => ?_⟩
  rw [← List.Vector.count_toList]
  change p.roots.toList.count w = _
  rw [← Multiset.coe_count, Multiset.coe_toList, count_roots]

theorem exists_numerator_roots (a : Atoms N f) (hn : 1 ≤ n) :
    ∃ r : Fin (2 * N) → ℂ, (∀ i, r i ∈ (numerator a n).roots) ∧
      ∀ w, (Finset.univ.filter (fun i => r i = w)).card =
        (numerator a n).rootMultiplicity w :=
  exists_root_enumeration _ (numerator_card_roots a hn)

/-- Apply to the predicate of having an angular representative in a gap.
This formulation bounds any finite set of qualifying indices. -/
theorem card_root_indices_le_two {p : Polynomial ℂ} {r : Fin k → ℂ}
    (hr : ∀ i, r i ∈ p.roots)
    (hf : ∀ w, (Finset.univ.filter (fun i => r i = w)).card = p.rootMultiplicity w)
    (P : ℂ → Prop)
    (htwo : ∀ x, x ∈ p.roots → P x → p.rootMultiplicity x ≤ 2)
    (heq : ∀ x y, x ∈ p.roots → y ∈ p.roots → P x → P y → 2 ≤ p.rootMultiplicity x → x = y)
    (htrip : ∀ x y z, x ∈ p.roots → y ∈ p.roots → z ∈ p.roots →
      P x → P y → P z → x = y ∨ x = z ∨ y = z)
    (s : Finset (Fin k)) (hs : ∀ i ∈ s, P (r i)) : s.card ≤ 2 := by
  have repeated (i j : Fin k) (hi : i ∈ s) (hij : i ≠ j) (h : r i = r j) : s.card ≤ 2 := by
    have hm : 2 ≤ p.rootMultiplicity (r i) := by
      rw [← hf]
      exact Finset.one_lt_card_iff.mpr ⟨i, j, by simp, by simp [h], hij⟩
    have hsub : s ⊆ Finset.univ.filter (fun l => r l = r i) := by
      intro l hl
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ l,
        (heq _ _ (hr i) (hr l) (hs i hi) (hs l hl) hm).symm⟩
    exact (Finset.card_le_card hsub).trans ((hf _).le.trans (htwo _ (hr i) (hs i hi)))
  by_contra! hc
  obtain ⟨i, j, l, hi, hj, hl, hij, hil, hjl⟩ := Finset.two_lt_card_iff.mp hc
  rcases htrip _ _ _ (hr i) (hr j) (hr l) (hs i hi) (hs j hj) (hs l hl) with h | h | h
  · exact hc.not_ge (repeated i j hi hij h)
  · exact hc.not_ge (repeated i l hi hil h)
  · exact hc.not_ge (repeated j l hj hjl h)

end Krzyz.Phase
end
end

end SourceEnumRoots

/- Original module Krzyz.GapCount. -/
section SourceGapCount

/-!
# Allocation of root occurrences to real pole gaps

For §1, count the roots by their indices, so that multiplicities are retained.
Gaps beginning at different representatives of the same pole have the same
image under the lift. Consequently the upper bound of two occurrences per
gap is sharp in every gap if there are twice as many occurrences as poles.
-/

section
noncomputable section
namespace Krzyz.Phase

open Set Complex

variable {n N : ℕ} {f : ℂ → ℂ} {a : Atoms N f} {u v x y : ℝ}

/-- Two consecutive real poles, in increasing order. -/
def Gap (a : Atoms N f) (n : ℕ) (u v : ℝ) : Prop :=
  u < v ∧ ¬RegularAt a n u ∧ ¬RegularAt a n v ∧
    ∀ x ∈ Ioo u v, RegularAt a n x

/-- A root value has an angular representative strictly between the poles. -/
def InGap (n : ℕ) (u v : ℝ) (w : ℂ) : Prop :=
  ∃ x ∈ Ioo u v, lift n x = w

lemma period_pos (hn : 1 ≤ n) : 0 < period n := by
  unfold period
  positivity

lemma real_lift_periodic (hn : 1 ≤ n) :
    Function.Periodic (fun x : ℝ => lift n x) (period n) := by
  intro x
  simpa only [Complex.ofReal_add] using lift_periodic hn (x : ℂ)

lemma exists_real_lift (hn : 1 ≤ n) {w : ℂ} (hw : ‖w‖ = 1) :
    ∃ x : ℝ, lift n x = w := by
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
  refine ⟨w.arg * n, ?_⟩
  have h : I * ((↑(w.arg * n : ℝ)) : ℂ) / n = ↑w.arg * I := by
    push_cast
    field_simp
  rw [lift, h]
  simpa only [hw, Complex.ofReal_one, one_mul] using norm_mul_exp_arg_mul_I w

lemma exists_lift_Ico (hn : 1 ≤ n) (u : ℝ) {w : ℂ} (hw : ‖w‖ = 1) :
    ∃ x ∈ Ico u (u + period n), lift n x = w := by
  obtain ⟨y, hy⟩ := exists_real_lift hn hw
  obtain ⟨k, hk, -⟩ := existsUnique_sub_zsmul_mem_Ico (period_pos hn) y u
  exact ⟨_, hk, (((real_lift_periodic hn).zsmul k).sub_eq y).trans hy⟩

lemma lift_injOn_Ico (hn : 1 ≤ n) (u : ℝ) :
    InjOn (fun x : ℝ => lift n x) (Ico u (u + period n)) := by
  have hn0 : 0 < (n : ℝ) := by positivity
  have hlen : (u + period n) / n - u / n ≤ 2 * Real.pi := by
    rw [← sub_div, add_sub_cancel_left, period, mul_div_cancel_right₀ _ hn0.ne']
  have hmem : ∀ z ∈ Ico u (u + period n), z / n ∈ Ico (u / n) ((u + period n) / n) :=
    fun z hz => ⟨div_le_div_of_nonneg_right hz.1 hn0.le, div_lt_div_of_pos_right hz.2 hn0⟩
  have hcoe (z : ℝ) : (Circle.exp (z / n) : ℂ) = lift n z := by
    rw [Circle.coe_exp, lift, ofReal_div, ofReal_natCast, div_mul_eq_mul_div, mul_comm (z : ℂ)]
  intro x hx y hy hxy
  apply (div_left_inj' hn0.ne').mp
  apply Circle.exp_injOn_Ico hlen (hmem _ hx) (hmem _ hy)
  exact Subtype.ext ((hcoe x).trans (hxy.trans (hcoe y).symm))

lemma Gap.length_le_period (hg : Gap a n u v) (hn : 1 ≤ n) :
    v - u ≤ period n := by
  by_contra! h
  have hu : u + period n ∈ Ioo u v := ⟨lt_add_of_pos_right _ (period_pos hn), by linarith⟩
  have hr := hg.2.2.2 _ hu
  rw [RegularAt, ofReal_add, lift_periodic hn] at hr
  exact hg.2.1 hr

lemma Gap.lift_injOn (hg : Gap a n u v) (hn : 1 ≤ n) :
    InjOn (fun x : ℝ => lift n x) (Ioo u v) := by
  apply (lift_injOn_Ico hn u).mono
  intro z hz
  exact ⟨hz.1.le, hz.2.trans_le (by linarith [hg.length_le_period hn])⟩

lemma not_regularAt_iff {z : ℂ} :
    ¬RegularAt a n z ↔ ∃ j, a.node j * lift n z = 1 := by
  simp only [RegularAt, not_forall, ne_eq, not_not]

/-- For each regular cut x choose the representatives pⱼ of the poles in
[x,x+T). The last one shifted back by T and the first one surround x. -/
theorem exists_gap (a : Atoms N f) (hn : 1 ≤ n) (hN : 1 ≤ N) {x : ℝ}
    (hx : RegularAt a n x) : ∃ u v : ℝ, Gap a n u v ∧ x ∈ Ioo u v := by
  have hrep (j : Fin N) : ∃ p ∈ Ico x (x + period n), a.node j * lift n p = 1 := by
    have hunit : ‖(a.node j)⁻¹‖ = 1 := by rw [norm_inv, a.unit, inv_one]
    obtain ⟨p, hp, he⟩ := exists_lift_Ico hn x hunit
    have hne : a.node j ≠ 0 := norm_ne_zero_iff.mp (by rw [a.unit]; exact one_ne_zero)
    exact ⟨p, hp, by rw [he, mul_inv_cancel₀ hne]⟩
  choose p hp he using hrep
  have hall (z : ℝ) (hz : z ∈ Ico x (x + period n))
      (hs : ¬RegularAt a n z) : ∃ j, z = p j := by
    obtain ⟨j, hj⟩ := not_regularAt_iff.mp hs
    exact ⟨j, lift_injOn_Ico hn x hz (hp j)
      ((inv_eq_of_mul_eq_one_right hj).symm.trans (inv_eq_of_mul_eq_one_right (he j)))⟩
  have hne : (Finset.univ : Finset (Fin N)).Nonempty :=
    ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  obtain ⟨l, -, hmax⟩ := Finset.univ.exists_max_image p hne
  obtain ⟨r, -, hmin⟩ := Finset.univ.exists_min_image p hne
  have hleft : p l - period n < x := sub_lt_iff_lt_add.mpr (hp l).2
  have hright : x < p r := lt_of_le_of_ne (hp r).1 (fun e => hx r (e.symm ▸ he r))
  refine ⟨p l - period n, p r, ⟨hleft.trans hright, ?_, ?_, ?_⟩, hleft, hright⟩
  · apply not_regularAt_iff.mpr
    refine ⟨l, ?_⟩
    have ht : lift n ↑(p l - period n) = lift n ↑(p l) := (real_lift_periodic hn).sub_eq (p l)
    rw [ht, he]
  · exact fun hr => hr r (he r)
  · rintro z ⟨hzl, hzr⟩
    by_contra hs
    rcases lt_or_ge z x with hz | hz
    · have hm : z + period n ∈ Ico x (x + period n) :=
        ⟨(hp l).1.trans (sub_lt_iff_lt_add.mp hzl).le, add_lt_add_left hz _⟩
      have hs' : ¬RegularAt a n ↑(z + period n) := by
        rwa [RegularAt, ofReal_add, lift_periodic hn]
      obtain ⟨j, hj⟩ := hall _ hm hs'
      exact (sub_lt_iff_lt_add.mp hzl).not_ge (hj ▸ hmax j (Finset.mem_univ j))
    · obtain ⟨j, hj⟩ := hall z ⟨hz, hzr.trans (hp r).2⟩ hs
      exact hzr.not_ge (hj ▸ hmin j (Finset.mem_univ j))

private lemma lift_translate {u' : ℝ} (he : lift n u = lift n u') (d : ℝ) :
    lift n ↑(u + d) = lift n ↑(u' + d) := by
  unfold lift at *
  simp only [ofReal_add, mul_add, add_div, Complex.exp_add, he]

/-- A different angular representative of the same left pole gives a gap
of equal length. Only the additive law of the exponential is needed. -/
lemma Gap.length_eq_of_lift_eq {u' v' : ℝ} (hg : Gap a n u v) (hg' : Gap a n u' v')
    (he : lift n u = lift n u') : v - u = v' - u' := by
  rcases lt_trichotomy (v - u) (v' - u') with h | h | h
  · have hs := hg'.2.2.2 (u' + (v - u)) ⟨by linarith [hg.1], by linarith⟩
    rw [RegularAt, ← lift_translate he, add_sub_cancel] at hs
    exact False.elim (hg.2.2.1 hs)
  · exact h
  · have hs := hg.2.2.2 (u + (v' - u')) ⟨by linarith [hg'.1], by linarith⟩
    rw [RegularAt, lift_translate he, add_sub_cancel] at hs
    exact False.elim (hg'.2.2.1 hs)

lemma Gap.inGap_of_lift_eq {u' v' : ℝ} {w : ℂ} (hg : Gap a n u v) (hg' : Gap a n u' v')
    (he : lift n u = lift n u') (hw : InGap n u v w) : InGap n u' v' w := by
  obtain ⟨x, ⟨hxl, hxr⟩, rfl⟩ := hw
  have hlength := hg.length_eq_of_lift_eq hg' he
  refine ⟨u' + (x - u), ⟨by linarith, by linarith⟩, ?_⟩
  rw [← lift_translate he, add_sub_cancel]

/-- Equality in the union bound forces every one of N bins to contain two
indices. No disjointness assumption on the bins is needed. -/
private lemma cover_card_eq (s : Fin N → Finset (Fin (2 * N)))
    (hcover : ∀ i, ∃ j, i ∈ s j) (hbound : ∀ j, (s j).card ≤ 2) (j : Fin N) :
    (s j).card = 2 := by
  have hsub : Finset.univ ⊆ Finset.univ.biUnion s := by
    intro i _
    obtain ⟨k, hk⟩ := hcover i
    exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, hk⟩
  have hle (k : Fin N) (_ : k ∈ Finset.univ) : (s k).card ≤ 2 := hbound k
  have heq : ∑ k, (s k).card = ∑ _k : Fin N, (2 : ℕ) := by
    apply le_antisymm (Finset.sum_le_sum hle)
    calc
      _ = (Finset.univ : Finset (Fin (2 * N))).card := by simp [Nat.mul_comm]
      _ ≤ (Finset.univ.biUnion s).card := Finset.card_le_card hsub
      _ ≤ _ := Finset.card_biUnion_le
  exact (Finset.sum_eq_sum_iff_of_le hle).mp heq j (Finset.mem_univ _)

/-- Every gap contains two distinct root indices. The values at these
indices can coincide. -/
theorem Gap.exists_pair (hg : Gap a n u v) (hn : 1 ≤ n) (hN : 1 ≤ N)
    (r : Fin (2 * N) → ℂ) (hunit : ∀ i, ‖r i‖ = 1)
    (havoid : ∀ i j, a.node j * r i ≠ 1)
    (hbound : ∀ u v, Gap a n u v → ∀ s : Finset (Fin (2 * N)),
      (∀ i ∈ s, InGap n u v (r i)) → s.card ≤ 2) :
    ∃ i k, i ≠ k ∧ InGap n u v (r i) ∧ InGap n u v (r k) := by
  classical
  let s (j : Fin N) := Finset.univ.filter (fun i =>
    ∃ l b : ℝ, Gap a n l b ∧ a.node j * lift n l = 1 ∧ InGap n l b (r i))
  have hcover (i : Fin (2 * N)) : ∃ j, i ∈ s j := by
    obtain ⟨x, hx⟩ := exists_real_lift hn (hunit i)
    have hr : RegularAt a n x := by rw [RegularAt, hx]; exact havoid i
    obtain ⟨l, b, hgap, hm⟩ := exists_gap a hn hN hr
    obtain ⟨j, hj⟩ := not_regularAt_iff.mp hgap.2.1
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, l, b, hgap, hj, x, hm, hx⟩⟩
  have hall (j : Fin N) (l b : ℝ) (hgap : Gap a n l b) (hj : a.node j * lift n l = 1) :
      ∀ i ∈ s j, InGap n l b (r i) := by
    intro i hi
    obtain ⟨l', b', hgap', hj', hi'⟩ := (Finset.mem_filter.mp hi).2
    exact hgap'.inGap_of_lift_eq hgap
      ((inv_eq_of_mul_eq_one_right hj').symm.trans (inv_eq_of_mul_eq_one_right hj)) hi'
  have hle (j : Fin N) : (s j).card ≤ 2 := by
    by_cases h : s j = ∅
    · simp [h]
    obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr h
    obtain ⟨l, b, hgap, hj, -⟩ := (Finset.mem_filter.mp hi).2
    exact hbound l b hgap (s j) (hall j l b hgap hj)
  obtain ⟨j, hj⟩ := not_regularAt_iff.mp hg.2.1
  obtain ⟨i, k, hik, hs⟩ := Finset.card_eq_two.mp (cover_card_eq s hcover hle j)
  exact ⟨i, k, hik, hall j u v hg hj i (by simp [hs]), hall j u v hg hj k (by simp [hs])⟩

theorem Gap.exists_root (hg : Gap a n u v) (hn : 1 ≤ n) (hN : 1 ≤ N)
    (r : Fin (2 * N) → ℂ) (hunit : ∀ i, ‖r i‖ = 1)
    (havoid : ∀ i j, a.node j * r i ≠ 1)
    (hbound : ∀ u v, Gap a n u v → ∀ s : Finset (Fin (2 * N)),
      (∀ i ∈ s, InGap n u v (r i)) → s.card ≤ 2) :
    ∃ i, InGap n u v (r i) := by
  obtain ⟨i, -, -, hi, -⟩ := hg.exists_pair hn hN r hunit havoid hbound
  exact ⟨i, hi⟩

end Krzyz.Phase
end
end

end SourceGapCount

/- Original module Krzyz.GapRoots. -/
section SourceGapRoots

/-!
# Every gap contains a zero of the slope

Strict convexity bounds the number of *distinct* zeros. To count with
multiplicity we also use the local analytic order at each real zero.
A double zero is stationary, hence the only zero in its gap.
-/

open Set Complex
section
noncomputable section
namespace Krzyz.Phase

variable {n N : ℕ} {f : ℂ → ℂ} {a : Atoms N f} {u v : ℝ}

lemma realSlope_of_root (hn : 1 ≤ n) {x : ℝ}
    (hz : lift n x ∈ (numerator a n).roots) : realSlope a n x = 0 := by
  rw [realSlope, ((mem_numerator_roots_iff a hn).mp hz).2, zero_re]

theorem Gap.card_le_two (hg : Gap a n u v) (hn : 1 ≤ n) (hN : 1 ≤ N)
    {r : Fin (2 * N) → ℂ} (hr : ∀ i, r i ∈ (numerator a n).roots)
    (hf : ∀ w, (Finset.univ.filter (fun i => r i = w)).card =
      (numerator a n).rootMultiplicity w) :
    ∀ s : Finset (Fin (2 * N)), (∀ i ∈ s, InGap n u v (r i)) → s.card ≤ 2 := by
  have hreg := hg.2.2.2
  have hc := strictConvexOn_realSlope a hn hN (convex_Ioo u v) hreg
  apply card_root_indices_le_two hr hf (InGap n u v)
  · rintro _ h ⟨x, hx, rfl⟩
    have hle := analyticOrderAt_slope_lift_le_two a hn hN (hreg x hx) (realSlope_of_root hn h)
    rw [analyticOrderAt_slope_lift a hn (hreg x hx)] at hle
    exact_mod_cast hle
  · rintro _ _ hx' hy' ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ hm
    have hzx := realSlope_of_root hn hx'
    have hd : deriv (realSlope a n) x = 0 := by
      rw [← two_le_analyticOrderAt_slope_lift_iff a hn hN (hreg x hx) hzx,
        analyticOrderAt_slope_lift a hn (hreg x hx)]
      exact_mod_cast hm
    have hd' := (hasDerivAt_realSlope a (hreg x hx)).differentiableAt.hasDerivAt
    rw [hd] at hd'
    rw [strictConvex_stationary_zero hc hx hy hzx (realSlope_of_root hn hy') hd']
  · rintro _ _ _ hx' hy' hz' ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ ⟨z, hz, rfl⟩
    rcases strictConvex_zeros hc hx hy hz (realSlope_of_root hn hx')
      (realSlope_of_root hn hy') (realSlope_of_root hn hz') with h|h|h <;> simp [h]

/-- The end of §1. In the rescaled coordinates, s(x) = 1 at this point.
This includes tangencies, where the two indices of the gap coincide
as complex numbers. -/
theorem Gap.exists_slope_zero (hg : Gap a n u v) (hn : 1 ≤ n) (hN : 1 ≤ N)
    (hcircle : ∀ z, slope a n z = 0 → ‖z‖ = 1) :
    ∃ x ∈ Ioo u v, realSlope a n x = 0 := by
  obtain ⟨r, hr, hf⟩ := exists_numerator_roots a hn
  have hu (i) : ‖r i‖ = 1 := hcircle _ ((mem_numerator_roots_iff a hn).mp (hr i)).2
  obtain ⟨i, x, hx, he⟩ := hg.exists_root hn hN r hu (fun i => numerator_root_regular a (hr i))
    (fun _ _ h => h.card_le_two hn hN hr hf)
  exact ⟨x, hx, realSlope_of_root hn (he.symm ▸ hr i)⟩

end Krzyz.Phase
end
end

end SourceGapRoots

/- Original module Krzyz.Arcs. -/
section SourceArcs

/-!
# Intervals of positive height around individual poles

The zero set in each pole gap is a nonempty interval. A positive component
therefore contains exactly one pole, and adjacent components may share a
zero endpoint.
-/

section
noncomputable section
namespace Krzyz.Phase

open Set

variable {n N : ℕ} {f : ℂ → ℂ}

/-- An interval of positive height with zero endpoints and exactly one pole. -/
structure Arc (a : Atoms N f) (n : ℕ) (w : ℝ → ℝ) (l u r : ℝ) : Prop where
  left : l < u
  right : u < r
  pole : ¬RegularAt a n u
  zeroLeft : w l = 0
  zeroRight : w r = 0
  positive : ∀ x ∈ Ioo l r, 0 < w x
  only : ∀ x ∈ Icc l r, ¬RegularAt a n x → x = u

variable {a : Atoms N f} {w : ℝ → ℝ} {l u r x l' u' r' : ℝ}

/-- Overlapping positive intervals with zero endpoints coincide. The
unique pole then identifies their middle label. -/
theorem Arc.unique (h : Arc a n w l u r) (h' : Arc a n w l' u' r')
    (hx : x ∈ Ioo l r) (hx' : x ∈ Ioo l' r') : l = l' ∧ u = u' ∧ r = r' := by
  have hl : l = l' := by
    rcases lt_trichotomy l l' with hlt | he | hgt
    · exact ((h.positive _ ⟨hlt, hx'.1.trans hx.2⟩).ne' h'.zeroLeft).elim
    · exact he
    · exact ((h'.positive _ ⟨hgt, hx.1.trans hx'.2⟩).ne' h.zeroLeft).elim
  have hr : r = r' := by
    rcases lt_trichotomy r r' with hlt | he | hgt
    · exact ((h'.positive _ ⟨hx'.1.trans hx.2, hlt⟩).ne' h.zeroRight).elim
    · exact he
    · exact ((h.positive _ ⟨hx.1.trans hx'.2, hgt⟩).ne' h'.zeroRight).elim
  exact ⟨hl, h'.only _ (by rw [← hl, ← hr]; exact ⟨h.left.le, h.right.le⟩) h.pole, hr⟩

theorem Arc.unique_pole (h : Arc a n w l u r) (h' : Arc a n w l' u r') :
    l = l' ∧ r = r' := by
  obtain ⟨hl, -, hr⟩ := h.unique h' ⟨h.left, h.right⟩ ⟨h'.left, h'.right⟩
  exact ⟨hl, hr⟩

/-- Every integer translate by the real period preserves arcs. -/
theorem Arc.translate (h : Arc a n w l u r) (hn : 1 ≤ n)
    (hwper : Function.Periodic w (period n)) (k : ℤ) :
    Arc a n w (l + k • period n) (u + k • period n) (r + k • period n) := by
  let d := k • period n
  have hp : Function.Periodic (fun z : ℝ => lift n z) d := (real_lift_periodic hn).zsmul k
  have hw : Function.Periodic w d := hwper.zsmul k
  refine ⟨(add_lt_add_iff_right d).mpr h.left, (add_lt_add_iff_right d).mpr h.right,
    ?_, (hw l).trans h.zeroLeft, (hw r).trans h.zeroRight, ?_, ?_⟩
  · have heq : lift n ↑(u + k • period n) = lift n u := hp u
    rw [RegularAt, heq]
    exact h.pole
  · rintro z ⟨h1, h2⟩
    rw [← hw.sub_eq z]
    exact h.positive _ ⟨lt_sub_iff_add_lt.mpr h1, sub_lt_iff_lt_add.mpr h2⟩
  · rintro z ⟨h1, h2⟩ hz
    apply sub_eq_iff_eq_add.mp
    apply h.only _ ⟨le_sub_iff_add_le.mpr h1, sub_le_iff_le_add.mpr h2⟩
    have heq : lift n ↑(z - k • period n) = lift n z := hp.sub_eq z
    rw [RegularAt, heq]
    exact hz

/-- A pole has an immediately preceding pole. We take representatives in
[u,u+T) and translate the largest one back by T. -/
theorem exists_gap_ending_at (a : Atoms N f) (hn : 1 ≤ n) (hu : ¬RegularAt a n u) :
    ∃ l, Gap a n l u := by
  obtain ⟨j₀, -⟩ := not_regularAt_iff.mp hu
  have hrep (j : Fin N) : ∃ p ∈ Ico u (u + period n), a.node j * lift n p = 1 := by
    have hunit : ‖(a.node j)⁻¹‖ = 1 := by rw [norm_inv, a.unit, inv_one]
    obtain ⟨p, hp, he⟩ := exists_lift_Ico hn u hunit
    have hne : a.node j ≠ 0 := norm_ne_zero_iff.mp (by rw [a.unit]; exact one_ne_zero)
    exact ⟨p, hp, by rw [he, mul_inv_cancel₀ hne]⟩
  choose p hp he using hrep
  obtain ⟨j, -, hmax⟩ := Finset.univ.exists_max_image p ⟨j₀, Finset.mem_univ _⟩
  refine ⟨p j - period n, sub_lt_iff_lt_add.mpr (hp j).2, ?_, hu, ?_⟩
  · apply not_regularAt_iff.mpr
    have heq : lift n ↑(p j - period n) = lift n ↑(p j) := (real_lift_periodic hn).sub_eq (p j)
    exact ⟨j, by rw [heq, he]⟩
  · rintro y ⟨hy, hy'⟩ i hi
    have hlt := sub_lt_iff_lt_add.mp hy
    have hm : y + period n ∈ Ico u (u + period n) :=
      ⟨(hp j).1.trans hlt.le, add_lt_add_left hy' _⟩
    have heq : lift n ↑(y + period n) = lift n y := real_lift_periodic hn y
    have hpi := lift_injOn_Ico hn u hm (hp i) (heq.trans
      ((inv_eq_of_mul_eq_one_right hi).symm.trans (inv_eq_of_mul_eq_one_right (he i))))
    exact hlt.not_ge (hpi ▸ hmax i (Finset.mem_univ i))

/-- There is a zero strictly between any two distinct ordered poles. -/
lemma exists_zero_between_poles (a : Atoms N f) (hn : 1 ≤ n)
    (hzero : ∀ u v, Gap a n u v → ∃ x ∈ Ioo u v, w x = 0)
    (hu : ¬RegularAt a n u) (hr : ¬RegularAt a n r) (hur : u < r) :
    ∃ x ∈ Ioo u r, w x = 0 := by
  obtain ⟨l, hg⟩ := exists_gap_ending_at a hn hr
  have hul : u ≤ l := le_of_not_gt fun h => hu (hg.2.2.2 _ ⟨h, hur⟩)
  obtain ⟨z, hz, he⟩ := hzero _ _ hg
  exact ⟨z, ⟨hul.trans_lt hz.1, hz.2⟩, he⟩

/-- Take the last zero to the left and the first to the right. A periodic
zero supplies finite closed search intervals, including for a singleton
zero set modulo the period. -/
private lemma positive_component (hn : 1 ≤ n) (hw : Continuous w)
    (hwper : Function.Periodic w (period n)) (hnn : ∀ t, 0 ≤ w t)
    (hz : ∃ t, w t = 0) (hx : 0 < w x) :
    ∃ l r, x ∈ Ioo l r ∧ w l = 0 ∧ w r = 0 ∧ ∀ z ∈ Ioo l r, 0 < w z := by
  obtain ⟨t, ht⟩ := hz
  obtain ⟨k, hk, -⟩ := existsUnique_sub_zsmul_mem_Ico (period_pos hn) t x
  let b := t - k • period n
  have hb : w b = 0 := ((hwper.zsmul k).sub_eq t).trans ht
  have ha : w (b - period n) = 0 := (hwper.sub_eq b).trans hb
  have hc : IsClosed {z | w z = 0} := isClosed_eq hw continuous_const
  obtain ⟨l, ⟨⟨hal, hlx⟩, hl⟩, hlast⟩ :=
    (isCompact_Icc.inter_right hc).exists_isGreatest
      ⟨b - period n, ⟨le_rfl, (sub_lt_iff_lt_add.mpr hk.2).le⟩, ha⟩
  obtain ⟨r, ⟨⟨hxr, hrb⟩, hr⟩, hfirst⟩ :=
    (isCompact_Icc.inter_right hc).exists_isLeast ⟨b, ⟨hk.1, le_rfl⟩, hb⟩
  change w l = 0 at hl
  change w r = 0 at hr
  have hleft : l < x := lt_of_le_of_ne hlx fun e => hx.ne' (e ▸ hl)
  have hright : x < r := lt_of_le_of_ne hxr fun e => hx.ne' (e.symm ▸ hr)
  refine ⟨l, r, ⟨hleft, hright⟩, hl, hr, ?_⟩
  rintro z ⟨hlz, hzr⟩
  apply lt_of_le_of_ne (hnn z)
  intro he
  rcases le_total z x with hzx | hxz
  · exact hlz.not_ge (hlast ⟨⟨hal.trans hlz.le, hzx⟩, he.symm⟩)
  · exact hzr.not_ge (hfirst ⟨⟨hxz, hzr.le.trans hrb⟩, he.symm⟩)

/-- Every positive component contains a pole. Otherwise its endpoints
are two zeros of the same gap, forcing the entire component to vanish. -/
private lemma component_pole (a : Atoms N f) (hn : 1 ≤ n) (hN : 1 ≤ N)
    (hpole : ∀ u : ℝ, ¬RegularAt a n u → 0 < w u)
    (hconv : ∀ u v, Gap a n u v → Convex ℝ {z ∈ Ioo u v | w z = 0})
    (hx : 0 < w x) (hxlr : x ∈ Ioo l r) (hl : w l = 0) (hr : w r = 0) :
    ∃ u ∈ Ioo l r, ¬RegularAt a n u := by
  by_contra! h
  obtain ⟨p, q, hg, hpx, hxq⟩ := exists_gap a hn hN (h x hxlr)
  have hlreg : RegularAt a n l := by
    by_contra hs
    exact (hpole l hs).ne' hl
  have hrreg : RegularAt a n r := by
    by_contra hs
    exact (hpole r hs).ne' hr
  have hpl : p < l := by
    rcases lt_trichotomy p l with hp | hp | hp
    · exact hp
    · exact (hg.2.1 (hp.symm ▸ hlreg)).elim
    · exact (hg.2.1 (h p ⟨hp, hpx.trans hxlr.2⟩)).elim
  have hrq : r < q := by
    rcases lt_trichotomy r q with hq | hq | hq
    · exact hq
    · exact (hg.2.2.1 (hq ▸ hrreg)).elim
    · exact (hg.2.2.1 (h q ⟨hxlr.1.trans hxq, hq⟩)).elim
  have hle : l ∈ {z ∈ Ioo p q | w z = 0} := ⟨⟨hpl, hxlr.1.trans hxq⟩, hl⟩
  have hre : r ∈ {z ∈ Ioo p q | w z = 0} := ⟨⟨hpx.trans hxlr.2, hrq⟩, hr⟩
  exact hx.ne' ((hconv p q hg).ordConnected.out hle hre ⟨hxlr.1.le, hxlr.2.le⟩).2

/-- Every point of positive height is in an arc. Uniqueness of all three
parameters follows from `Arc.unique`. -/
theorem exists_arc (a : Atoms N f) (hn : 1 ≤ n) (hN : 1 ≤ N) {w : ℝ → ℝ}
    (hw : Continuous w) (hwper : Function.Periodic w (period n)) (hnn : ∀ x, 0 ≤ w x)
    (hpole : ∀ u : ℝ, ¬RegularAt a n u → 0 < w u)
    (hzero : ∀ u v, Gap a n u v → ∃ x ∈ Ioo u v, w x = 0)
    (hconv : ∀ u v, Gap a n u v → Convex ℝ {x ∈ Ioo u v | w x = 0})
    {x : ℝ} (hx : 0 < w x) :
    ∃ l u r, Arc a n w l u r ∧ x ∈ Ioo l r := by
  have hz : ∃ t, w t = 0 := by
    by_cases hs : RegularAt a n x
    · obtain ⟨p, q, hg, -⟩ := exists_gap a hn hN hs
      obtain ⟨t, -, ht⟩ := hzero _ _ hg
      exact ⟨t, ht⟩
    · obtain ⟨p, hg⟩ := exists_gap_ending_at a hn hs
      obtain ⟨t, -, ht⟩ := hzero _ _ hg
      exact ⟨t, ht⟩
  obtain ⟨l, r, hxlr, hl, hr, hpos⟩ := positive_component hn hw hwper hnn hz hx
  obtain ⟨u, hu, hp⟩ := component_pole a hn hN hpole hconv hx hxlr hl hr
  refine ⟨l, u, r, ⟨hu.1, hu.2, hp, hl, hr, hpos, ?_⟩, hxlr⟩
  rintro v ⟨hlv, hvr⟩ hv
  rcases lt_trichotomy v u with h | h | h
  · obtain ⟨z, hz', he⟩ := exists_zero_between_poles a hn hzero hv hp h
    exact ((hpos z ⟨hlv.trans_lt hz'.1, hz'.2.trans hu.2⟩).ne' he).elim
  · exact h
  · obtain ⟨z, hz', he⟩ := exists_zero_between_poles a hn hzero hp hv h
    exact ((hpos z ⟨hu.1.trans hz'.1, hz'.2.trans_le hvr⟩).ne' he).elim

/-- Applied to a pole itself, the covering theorem identifies the pole
of the resulting arc. The two endpoints are unique by Arc.unique_pole. -/
theorem exists_arc_at_pole (a : Atoms N f) (hn : 1 ≤ n) (hN : 1 ≤ N) {w : ℝ → ℝ}
    (hw : Continuous w) (hwper : Function.Periodic w (period n)) (hnn : ∀ x, 0 ≤ w x)
    (hpole : ∀ u : ℝ, ¬RegularAt a n u → 0 < w u)
    (hzero : ∀ u v, Gap a n u v → ∃ x ∈ Ioo u v, w x = 0)
    (hconv : ∀ u v, Gap a n u v → Convex ℝ {x ∈ Ioo u v | w x = 0})
    (hu : ¬RegularAt a n u) : ∃ l r, Arc a n w l u r := by
  obtain ⟨l, v, r, h, hmem⟩ := exists_arc a hn hN hw hwper hnn hpole hzero hconv (hpole u hu)
  have heq := h.only u ⟨hmem.1.le, hmem.2.le⟩ hu
  exact ⟨l, r, heq.symm ▸ h⟩

lemma Arc.length_le_period (h : Arc a n w l u r) (hn : 1 ≤ n)
    (hwper : Function.Periodic w (period n)) : r - l ≤ period n := by
  by_contra! hlt
  have hm : l + period n ∈ Ioo l r := ⟨lt_add_of_pos_right _ (period_pos hn), by linarith⟩
  exact (h.positive _ hm).ne' ((hwper l).trans h.zeroLeft)

end Krzyz.Phase
end
end

end SourceArcs
