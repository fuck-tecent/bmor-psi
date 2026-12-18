import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Basic.Complex.Basic
import Conjectures.ArxivProblems.KrzyzCoefficients.Part01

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

/- Original module Krzyz.Zeros. -/
section SourceZeros

section
noncomputable section
namespace Krzyz

def trig (n : ℕ) (M : ℝ) (a : ℕ → ℂ) (z : ℂ) : ℝ :=
  M - 2 * (∑ k ∈ Finset.range n, a k * z ^ (k + 1)).re

def trigPolynomial (n : ℕ) (M : ℝ) (a : ℕ → ℂ) : Polynomial ℂ :=
  Polynomial.C (M : ℂ) * Polynomial.X ^ n -
    ∑ k ∈ Finset.range n,
      (Polynomial.C (a k) * Polynomial.X ^ (n + k + 1) +
        Polynomial.C (star (a k)) * Polynomial.X ^ (n - (k + 1)))

/-- The polynomial model agrees with the trigonometric polynomial after multiplying by `z^n`. -/
lemma trigPolynomial_eval {n : ℕ} {M : ℝ} {a : ℕ → ℂ}
    {z : ℂ} (hz : ‖z‖ = 1) :
    (trigPolynomial n M a).eval z = z ^ n * (trig n M a z : ℂ) := by
  have hz0 : z ≠ 0 := by
    intro h
    simp [h] at hz
  have hpow {k : ℕ} (hk : k ∈ Finset.range n) : k + 1 ≤ n := by
    have := Finset.mem_range.mp hk
    omega
  have hterm {k : ℕ} (hk : k ∈ Finset.range n) :
      z ^ n * (star (a k) * star (z ^ (k + 1))) =
        star (a k) * z ^ (n - (k + 1)) := by
    have hzstar : star z = z⁻¹ := (Complex.inv_eq_conj hz).symm
    calc
      z ^ n * (star (a k) * star (z ^ (k + 1))) =
          star (a k) * (z ^ n * (z ^ (k + 1))⁻¹) := by
        rw [star_pow, hzstar]
        simp [mul_assoc, mul_comm, inv_pow]
      _ = star (a k) * z ^ (n - (k + 1)) := by
        rw [← pow_sub₀ z hz0 (hpow hk)]
  have hsum₁ :
      (∑ k ∈ Finset.range n, a k * z ^ (n + k + 1)) =
        z ^ n * (∑ k ∈ Finset.range n, a k * z ^ (k + 1)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    rw [show n + k + 1 = n + (k + 1) by omega, pow_add]
    ring
  let B : ℂ := ∑ k ∈ Finset.range n, a k * z ^ (k + 1)
  have hsum₂ :
      (∑ k ∈ Finset.range n, star (a k) * z ^ (n - (k + 1))) =
        z ^ n * star B := by
    rw [show B = (∑ k ∈ Finset.range n, a k * z ^ (k + 1)) by rfl, star_sum,
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    simpa [mul_comm, mul_left_comm, mul_assoc] using (hterm hk).symm
  have hre : B + star B = (2 * B.re : ℂ) := by
    simpa [Complex.ofReal_mul] using Complex.add_conj B
  unfold trigPolynomial trig
  rw [Polynomial.eval_sub, Polynomial.eval_C_mul, Polynomial.eval_X_pow,
    Polynomial.eval_finsetSum]
  simp only [Polynomial.eval_add, Polynomial.eval_C_mul, Polynomial.eval_X_pow]
  rw [Finset.sum_add_distrib, hsum₁, hsum₂]
  have hB : (∑ k ∈ Finset.range n, a k * z ^ (k + 1)) = B := rfl
  rw [hB]
  push_cast
  rw [← hre]
  ring

/-- The Laurent-to-polynomial numerator has degree at most `2n`. -/
theorem trigPolynomial_natDegree_le {n : ℕ} (hn : 1 ≤ n) (M : ℝ) (a : ℕ → ℂ) :
    (trigPolynomial n M a).natDegree ≤ 2 * n := by
  have hterm : ∀ k ∈ Finset.range n,
      (Polynomial.C (a k) * Polynomial.X ^ (n + k + 1) +
        Polynomial.C (star (a k)) * Polynomial.X ^ (n - (k + 1))).natDegree ≤ 2 * n := by
    intro k hk
    have hk' := Finset.mem_range.mp hk
    calc
      _ ≤ max (Polynomial.C (a k) * Polynomial.X ^ (n + k + 1)).natDegree
          (Polynomial.C (star (a k)) * Polynomial.X ^ (n - (k + 1))).natDegree :=
        Polynomial.natDegree_add_le _ _
      _ ≤ 2 * n := max_le
        ((Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega))
        ((Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega))
  unfold trigPolynomial
  calc
    _ ≤ max (Polynomial.C (M : ℂ) * Polynomial.X ^ n).natDegree
        (∑ k ∈ Finset.range n,
          (Polynomial.C (a k) * Polynomial.X ^ (n + k + 1) +
            Polynomial.C (star (a k)) * Polynomial.X ^ (n - (k + 1)))).natDegree :=
      Polynomial.natDegree_sub_le _ _
    _ ≤ 2 * n := max_le
      ((Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega))
      (Polynomial.natDegree_sum_le_of_forall_le (Finset.range n)
        (fun k => Polynomial.C (a k) * Polynomial.X ^ (n + k + 1) +
          Polynomial.C (star (a k)) * Polynomial.X ^ (n - (k + 1))) hterm)

private lemma conjugate_tail_sum_at_zero {n : ℕ} (hn : 1 ≤ n) (a : ℕ → ℂ) :
    (∑ k ∈ Finset.range n, star (a k) * (0 : ℂ) ^ (n - (k + 1))) =
      star (a (n - 1)) := by
  have hmem : n - 1 ∈ Finset.range n := by simp; omega
  rw [Finset.sum_eq_single (n - 1)]
  · simp [Nat.sub_add_cancel hn]
  · intro k hk hkn
    have hklt : k < n := Finset.mem_range.mp hk
    have hpos : 0 < n - (k + 1) := by omega
    simp [Nat.ne_of_gt hpos]
  · intro hnot
    exact (hnot hmem).elim

/-- The constant coefficient is nonzero when the top input coefficient is nonzero. -/
theorem trigPolynomial_eval_zero {n : ℕ} (hn : 1 ≤ n) (M : ℝ) (a : ℕ → ℂ) :
    (trigPolynomial n M a).eval 0 = -star (a (n - 1)) := by
  have hhead :
      (∑ k ∈ Finset.range n, a k * (0 : ℂ) ^ (n + k + 1)) = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    simp
  unfold trigPolynomial
  rw [Polynomial.eval_sub, Polynomial.eval_C_mul, Polynomial.eval_X_pow,
    Polynomial.eval_finsetSum]
  simp only [Polynomial.eval_add, Polynomial.eval_C_mul, Polynomial.eval_X_pow]
  rw [Finset.sum_add_distrib]
  rw [hhead, conjugate_tail_sum_at_zero hn]
  simp [Nat.ne_of_gt (by omega : 0 < n)]

theorem trigPolynomial_ne_zero {n : ℕ} (hn : 1 ≤ n) (M : ℝ) (a : ℕ → ℂ)
    (ha : a (n - 1) ≠ 0) : trigPolynomial n M a ≠ 0 := by
  intro h
  have heval := congrArg (fun p : Polynomial ℂ => p.eval 0) h
  rw [trigPolynomial_eval_zero hn M a] at heval
  simp [ha] at heval

/-- Distinct common roots of a polynomial and its derivative consume two degrees each. -/
theorem card_le_of_double_roots {n : ℕ} (p : Polynomial ℂ)
    (hpdeg : p.natDegree ≤ 2 * n) (hp0 : p ≠ 0) (S : Finset ℂ)
    (hS : ∀ z ∈ S, p.IsRoot z ∧ p.derivative.IsRoot z) : S.card ≤ n := by
  have hsub : S.val + S.val ≤ p.roots := by
    rw [Multiset.le_iff_count]
    intro z
    by_cases hz : z ∈ S
    · have hm : 1 < p.rootMultiplicity z :=
        (Polynomial.one_lt_rootMultiplicity_iff_isRoot hp0).2 (hS z hz)
      have hzv : z ∈ S.val := by simpa using hz
      have hcount : S.val.count z = 1 :=
        Multiset.count_eq_one_of_mem S.nodup hzv
      have hdouble : (S.val + S.val).count z = 2 := by
        rw [Multiset.count_add, hcount]
      rw [hdouble, Polynomial.count_roots]
      omega
    · have hzv : z ∉ S.val := by simpa using hz
      simp [hzv]
  have hc := Multiset.card_le_card hsub
  simp only [Multiset.card_add, Finset.card_val] at hc
  have hc' := Polynomial.card_roots' p
  have htwice : 2 * S.card ≤ p.roots.card := by
    calc
      2 * S.card = S.card + S.card := by omega
      _ ≤ p.roots.card := hc
  omega


/-- A nonnegative trigonometric polynomial of degree exactly n has at
most n distinct zeros on the circle. -/
theorem unit_zero_count {n : ℕ} (hn : 1 ≤ n) (M : ℝ) (a : ℕ → ℂ)
    (ha : a (n - 1) ≠ 0) (h : ∀ z : ℂ, ‖z‖ = 1 → 0 ≤ trig n M a z)
    (S : Finset ℂ) (hs : ∀ z ∈ S, ‖z‖ = 1 ∧ trig n M a z = 0) : S.card ≤ n := by
  apply card_le_of_double_roots (trigPolynomial n M a) (trigPolynomial_natDegree_le hn M a)
    (trigPolynomial_ne_zero hn M a ha) S
  intro z hz
  obtain ⟨hu, he⟩ := hs z hz
  have h0 : (trigPolynomial n M a).eval z = 0 := by
    rw [trigPolynomial_eval hu, he, Complex.ofReal_zero, mul_zero]
  exact ⟨h0, double_zero n _ hu h0 (fun w hw => ⟨trig n M a w, h w hw,
    trigPolynomial_eval hw⟩)⟩

end Krzyz
end
end

end SourceZeros

/- Original module Krzyz.Atoms. -/
section SourceAtoms

/-!
# Equality for a normalized maximizer

In the coordinates of §§1 and 7, the nodes are exp(-i uⱼ). The last
part of the proof needs the first-variation sign, the fact that the nodes
are zeros, and at most n zeros of τ on the circle.
-/

section
noncomputable section
namespace Krzyz

/-- An atomic representation after normalization. -/
structure Atoms (N : ℕ) (f : ℂ → ℂ) where
  node : Fin N → ℂ
  distinct : Function.Injective node
  unit : ∀ j, ‖node j‖ = 1
  mass : Fin N → ℝ
  positive : ∀ j, 0 < mass j
  repr : ∀ z ∈ Metric.ball (0 : ℂ) 1, f z = Complex.exp
    (-(∑ j, (mass j : ℂ) * ((1 + node j * z) / (1 - node j * z))))

variable {n N : ℕ} {f : ℂ → ℂ}

def tau (n : ℕ) (f : ℂ → ℂ) : ℂ → ℝ :=
  trig n ‖coeff n f‖ (fun k => coeff (n - (k + 1)) f)

@[simp] lemma coeff_zero (f : ℂ → ℂ) : coeff 0 f = f 0 := by simp [coeff]

lemma mean_tau (hn : 1 ≤ n) (f : ℂ → ℂ) :
    ∑ j, tau n f (root n j) = (n : ℝ) * (‖coeff n f‖ - 2 * (f 0).re) := by
  have hsum :
      (∑ j : Fin n, ∑ k ∈ Finset.range n, coeff (n - (k + 1)) f * root n j ^ (k + 1)) =
      (n : ℂ) * f 0 := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    obtain _ | m := n
    · omega
    rw [Finset.sum_range_succ]
    have hl (k) (hk : k ∈ Finset.range m) :
        coeff (m + 1 - (k + 1)) f * (∑ j, root (m + 1) j ^ (k + 1)) = 0 := by
      rw [sum_root_pow hn (Nat.succ_pos k) (Nat.succ_lt_succ (Finset.mem_range.mp hk)), mul_zero]
    rw [Finset.sum_eq_zero hl, zero_add]
    simp [root_pow hn, mul_comm]
  unfold tau trig
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Complex.re_sum, hsum]
  simp [nsmul_eq_mul]
  ring

namespace Atoms

def objective (a : Atoms N f) (n : ℕ) : ℝ := ∑ j, (a.mass j - 1 / (n : ℝ)) ^ 2

lemma equal_masses (a : Atoms N f) (h : a.objective n ≤ 0) :
    ∀ j, a.mass j = 1 / (n : ℝ) := by
  have hnonneg (j : Fin N) (_ : j ∈ Finset.univ) := sq_nonneg (a.mass j - 1 / (n : ℝ))
  have he := le_antisymm h (Finset.sum_nonneg hnonneg)
  intro j
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp
    he j (Finset.mem_univ j)))

lemma eval_zero (a : Atoms n f) (hn : 1 ≤ n) (hm : ∀ i, a.mass i = 1 / (n : ℝ)) :
    f 0 = (Real.exp (-1) : ℂ) := by
  have hne : (n : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  rw [a.repr 0 (Metric.mem_ball_self zero_lt_one), Complex.ofReal_exp]
  simp [hm, nsmul_eq_mul, hne]

/-- Averaging τ over the roots of unity annihilates the terms of orders
1 through n-1. The first-variation sign makes each sampled value zero. -/
lemma roots_vanish (a : Atoms n f) (hn : 1 ≤ n)
    (hm : ∀ i, a.mass i = 1 / (n : ℝ)) (he : ‖coeff n f‖ = 2 / Real.exp 1)
    (ht : ∀ z, ‖z‖ = 1 → 0 ≤ tau n f z) : ∀ j, tau n f (root n j) = 0 := by
  have hsum : ∑ j, tau n f (root n j) = 0 := by
    rw [mean_tau hn, a.eval_zero hn hm, he, Complex.ofReal_re, Real.exp_neg, div_eq_mul_inv,
      sub_self, mul_zero]
  exact fun j => (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => ht _ (norm_root hn i))).mp
    hsum j (Finset.mem_univ _)

lemma nodes_eq_roots (a : Atoms n f) (hn : 1 ≤ n)
    (hs : ∀ i, tau n f (a.node i) = 0)
    (hr : ∀ j, tau n f (root n j) = 0)
    (hz : ∀ S : Finset ℂ, (∀ z ∈ S, ‖z‖ = 1 ∧ tau n f z = 0) → S.card ≤ n) :
    Finset.univ.image a.node = Finset.univ.image (root n) := by
  let A := Finset.univ.image a.node
  let R := Finset.univ.image (root n)
  have hA : A.card = n := by simp [A, Finset.card_image_of_injective _ a.distinct]
  have hR : R.card = n := by simp [R, Finset.card_image_of_injective _ (root_injective hn)]
  have hU : (A ∪ R).card ≤ n := by
    apply hz
    intro z h
    rcases Finset.mem_union.mp h with h|h
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h
      exact ⟨a.unit i, hs i⟩
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp h
      exact ⟨norm_root hn j, hr j⟩
  exact (Finset.eq_of_subset_of_card_le Finset.subset_union_left (hU.trans_eq hA.symm)).trans
    (Finset.eq_of_subset_of_card_le Finset.subset_union_right (hU.trans_eq hR.symm)).symm

/-- Identify the function from its masses and the *set* of nodes, without
imposing a particular ordering on the atomic representation. -/
lemma eq_example_of_nodes (a : Atoms n f) (hn : 1 ≤ n)
    (hm : ∀ i, a.mass i = 1 / (n : ℝ))
    (he : Finset.univ.image a.node = Finset.univ.image (root n)) :
    Set.EqOn f (exampleFn n) (Metric.ball 0 1) := by
  intro z hz
  let H (w : ℂ) := ((1 / (n : ℝ) : ℝ) : ℂ) * ((1 + w * z) / (1 - w * z))
  have hav : (∑ j, H (a.node j)) = (1 + z ^ n) / (1 - z ^ n) := by
    rw [← Finset.sum_image (f := H) a.distinct.injOn, he,
      Finset.sum_image (f := H) (root_injective hn).injOn]
    exact average_kernel hn hz
  rw [a.repr z hz]
  simp_rw [hm]
  exact congrArg (fun w : ℂ => Complex.exp (-w)) hav

end Atoms
end Krzyz
end
end

end SourceAtoms

/- Original module Krzyz.Kernel. -/
section SourceKernel

section
noncomputable section
open Filter
open scoped Topology
namespace Krzyz

def herglotz (u z : ℂ) : ℂ := (1 + u * z) / (1 - u * z)

lemma coeff_add {n : ℕ} {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (hg : AnalyticAt ℂ g 0) :
    coeff n (fun z => f z + g z) = coeff n f + coeff n g := by
  have hi := iteratedDeriv_add (n := n) hf.contDiffAt hg.contDiffAt
  change iteratedDeriv n (f + g) 0 / (n.factorial : ℂ) = _
  rw [hi]
  simp only [coeff]
  ring

lemma coeff_const_mul (n : ℕ) (u : ℂ) (f : ℂ → ℂ) :
    coeff n (fun z => u * f z) = u * coeff n f := by
  have hi := iteratedDeriv_const_mul_field (n := n) (x := (0 : ℂ)) u f
  dsimp [coeff]
  rw [hi]
  ring

lemma coeff_id_mul_shift (n : ℕ) {g : ℂ → ℂ} (hg : AnalyticAt ℂ g 0) :
    coeff (n + 1) (fun z => z * g z) = coeff n g := by
  unfold coeff
  have hpow : ContDiffAt ℂ (n + 1) (fun z : ℂ => z ^ 1) 0 := by fun_prop
  rw [show (fun z : ℂ => z * g z) = (fun z => z ^ 1) * g by
    funext z; simp]
  rw [iteratedDeriv_mul hpow hg.contDiffAt]
  simp only [iteratedDeriv_fun_pow_zero]
  simp [Nat.factorial_succ]
  field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)]

lemma herglotz_analyticAt (u : ℂ) : AnalyticAt ℂ (herglotz u) 0 := by
  have hnum : AnalyticAt ℂ (fun z : ℂ => 1 + u * z) 0 := by fun_prop
  have hden : AnalyticAt ℂ (fun z : ℂ => 1 - u * z) 0 := by fun_prop
  have hden0 : (fun z : ℂ => 1 - u * z) 0 ≠ 0 := by simp
  change AnalyticAt ℂ ((fun z : ℂ => 1 + u * z) / (fun z => 1 - u * z)) 0
  exact hnum.div hden hden0

lemma herglotz_mul_identity_eventually {u : ℂ} {f : ℂ → ℂ} :
    (fun z => herglotz u z * f z) =ᶠ[𝓝 (0 : ℂ)]
      (fun z => f z + u * z * (f z + herglotz u z * f z)) := by
  have hc : ContinuousAt (fun z : ℂ => 1 - u * z) 0 := by fun_prop
  have hn : ∀ᶠ z : ℂ in 𝓝 0, 1 - u * z ≠ 0 := hc.eventually_ne (by simp)
  filter_upwards [hn] with z hz
  simp only [herglotz]
  field_simp [hz]
  ring

lemma coeff_recurrence (n : ℕ) {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (u : ℂ) :
    coeff (n + 1) (fun z => herglotz u z * f z) =
      coeff (n + 1) f + u * (coeff n f + coeff n (fun z => herglotz u z * f z)) := by
  let H : ℂ → ℂ := fun z => herglotz u z * f z
  have hH : AnalyticAt ℂ H 0 := by
    dsimp [H]
    exact (herglotz_analyticAt u).mul hf
  have hsum : AnalyticAt ℂ (fun z => f z + H z) 0 := hf.add hH
  have hscale : AnalyticAt ℂ (fun z => u * z * (f z + H z)) 0 := by
    have hu : AnalyticAt ℂ (fun z : ℂ => u * z) 0 := analyticAt_const.mul analyticAt_id
    exact hu.mul hsum
  have hmain :
      coeff (n + 1) H = coeff (n + 1) f + coeff (n + 1) (fun z => u * z * (f z + H z)) := by
    have hi := herglotz_mul_identity_eventually (u := u) (f := f)
    have hiter := hi.iteratedDeriv_eq (n + 1)
    have hiter' : iteratedDeriv (n + 1) H 0 =
        iteratedDeriv (n + 1) (fun z => f z + u * z * (f z + H z)) 0 := by
      simpa [H] using hiter
    unfold coeff
    rw [hiter', iteratedDeriv_fun_add hf.contDiffAt hscale.contDiffAt, add_div]
  have hzshift :
      coeff (n + 1) (fun z => u * z * (f z + H z)) =
        u * coeff n (fun z => f z + H z) := by
    have hfn : (fun z : ℂ => u * z * (f z + H z)) =
        (fun z => u * (z * (f z + H z))) := by funext z; ring
    rw [hfn, coeff_const_mul]
    exact congrArg (fun c : ℂ => u * c) (coeff_id_mul_shift n hsum)
  rw [hzshift, coeff_add hf hH] at hmain
  simpa [H] using hmain

/-- The coefficient recursion for multiplication by the Herglotz kernel. -/
theorem coeff_herglotz_mul (n : ℕ) {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (u : ℂ) :
    coeff n (fun z => herglotz u z * f z) =
      coeff n f + 2 * ∑ k ∈ Finset.range n,
        coeff (n - (k + 1)) f * u ^ (k + 1) := by
  induction n with
  | zero =>
      simp [coeff, herglotz]
  | succ n ih =>
      rw [coeff_recurrence n hf u, ih]
      have hsum :
          (∑ k ∈ Finset.range (n + 1),
            coeff ((n + 1) - (k + 1)) f * u ^ (k + 1)) =
          coeff n f * u + ∑ k ∈ Finset.range n,
            coeff (n - (k + 1)) f * u ^ (k + 2) := by
        rw [Finset.sum_range_succ']
        simp [Nat.succ_sub_succ_eq_sub, Nat.add_comm, Nat.add_left_comm]
        ring
      rw [hsum]
      simp_rw [show ∀ k : ℕ, coeff (n - (k + 1)) f * u ^ (k + 2) =
          (coeff (n - (k + 1)) f * u ^ (k + 1)) * u from
        fun k => by rw [pow_succ u (k + 1), mul_assoc]]
      rw [← Finset.sum_mul]
      ring

end Krzyz
end
end

end SourceKernel

/- Original module Krzyz.Phase. -/
section SourcePhase

/-!
# The phase of an actual atomic representative

Nodes are the conjugates of the unit-circle locations, so node j times
the exponential lift is exp(i (z − uⱼ)/n) after rescaling the angles.
The Cayley quotient is the exponential form of the cotangent in §2.
-/

section
noncomputable section
namespace Krzyz.Phase

open Complex
open scoped ComplexConjugate

variable {n N : ℕ} {f : ℂ → ℂ}

def lift (n : ℕ) (z : ℂ) : ℂ := exp (I * z / (n : ℂ))

def period (n : ℕ) : ℝ := 2 * Real.pi * n

lemma lift_deriv (n : ℕ) (z : ℂ) :
    HasDerivAt (lift n) (lift n z * (I / n)) z := by
  simpa only [mul_one] using! ((((hasDerivAt_id' z).const_mul I).div_const (n : ℂ)).cexp)

lemma lift_norm (n : ℕ) (z : ℂ) : ‖lift n z‖ = Real.exp (-z.im / n) := by
  rw [lift, norm_exp, ← Complex.ofReal_natCast, div_ofReal_re, I_mul_re]

lemma lift_periodic (hn : 1 ≤ n) (z : ℂ) : lift n (z + period n) = lift n z := by
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
  unfold lift
  have he : I * (z + (period n : ℂ)) / n = I * z / n + 2 * (Real.pi : ℂ) * I := by
    unfold period
    push_cast
    field_simp
  rw [he, Complex.exp_add, exp_two_pi_mul_I, mul_one]

lemma lift_disk (hn : 1 ≤ n) {z : ℂ} (hz : 0 < z.im) :
    lift n z ∈ Metric.ball (0 : ℂ) 1 := by
  rw [Metric.mem_ball, dist_zero_right, lift_norm, Real.exp_lt_one_iff]
  exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hz) (by positivity)

lemma lift_norm_ne_one (hn : 1 ≤ n) {z : ℂ} (hz : z.im ≠ 0) : ‖lift n z‖ ≠ 1 := by
  rw [lift_norm, Ne, Real.exp_eq_one_iff]
  exact div_ne_zero (neg_ne_zero.mpr hz) (by positivity)

def term (n : ℕ) (v z : ℂ) : ℂ := herglotz v (lift n z)

lemma term_deriv {v z : ℂ} (h : v * lift n z ≠ 1) :
    HasDerivAt (term n v)
      (2 * (v * lift n z) * (I / n) / (1 - v * lift n z) ^ 2) z := by
  have hd := (lift_deriv n z).const_mul v
  have he := (hd.const_add 1).fun_div (hd.const_sub 1) (sub_ne_zero.mpr h.symm)
  convert he using 1
  · rfl
  ring

def Y (a : Atoms N f) (n : ℕ) (z : ℂ) : ℂ :=
  I * ∑ j, (a.mass j : ℂ) * term n (a.node j) z

def Q (a : Atoms N f) (n : ℕ) (z : ℂ) : ℂ := z - Y a n z

/-- The rational function A from §1, in the exponential variable. -/
def slope (a : Atoms N f) (n : ℕ) (w : ℂ) : ℂ :=
  (∑ j, (a.mass j : ℂ) * (-2 * (a.node j * w) / (1 - a.node j * w) ^ 2)) - n

def RegularAt (a : Atoms N f) (n : ℕ) (z : ℂ) : Prop :=
  ∀ j, a.node j * lift n z ≠ 1

variable (a : Atoms N f)

theorem phase_eq (hn : 1 ≤ n) {z : ℂ} (hz : 0 < z.im) :
    exp (I * Y a n z) = f (lift n z) := by
  rw [a.repr _ (lift_disk hn hz), Y, ← mul_assoc, I_mul_I, neg_one_mul]
  rfl

theorem periodic (hn : 1 ≤ n) (z : ℂ) : Q a n (z + period n) = Q a n z + period n := by
  simp only [Q, Y, term, lift_periodic hn]
  ring

set_option maxHeartbeats 1000000 in
theorem hasDerivAt_Q {z : ℂ} (hn : 1 ≤ n) (hz : RegularAt a n z) :
    HasDerivAt (Q a n) (-(slope a n (lift n z)) / n) z := by
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
  have hd := HasDerivAt.fun_sum (u := Finset.univ)
    (fun j _ => (term_deriv (hz j)).const_mul (a.mass j : ℂ))
  have he := (hasDerivAt_id' z).fun_sub (hd.const_mul I)
  convert he using 1
  · rfl
  unfold slope
  rw [neg_sub, sub_div, div_self hn0, Finset.sum_div, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  calc
    _ = (I * I) * ((a.mass j : ℂ) * (2 * (a.node j * lift n z) /
          (1 - a.node j * lift n z) ^ 2)) / n := by rw [I_mul_I]; ring
    _ = _ := by ring

lemma regular_nonreal {z : ℂ} (hn : 1 ≤ n) (hz : z.im ≠ 0) : RegularAt a n z := by
  intro j he
  have h := congrArg norm he
  rw [norm_mul, a.unit j, one_mul, norm_one] at h
  exact lift_norm_ne_one hn hz h

/-- Under the conclusion of §1 about the roots of A, there are no
nonreal critical points. This is one part of Slit.Geometry.regular. -/
theorem nonreal_deriv_ne_zero (hn : 1 ≤ n)
    (hroots : ∀ w, slope a n w = 0 → ‖w‖ = 1)
    {z : ℂ} (hz : z.im ≠ 0) : deriv (Q a n) z ≠ 0 := by
  rw [(hasDerivAt_Q a hn (regular_nonreal a hn hz)).deriv]
  exact div_ne_zero (neg_ne_zero.mpr (fun h => lift_norm_ne_one hn hz (hroots _ h)))
    (by exact_mod_cast Nat.ne_of_gt hn)

lemma analytic_lift (n : ℕ) (z : ℂ) : AnalyticAt ℂ (lift n) z := by
  unfold lift
  have hI : AnalyticAt ℂ (fun z : ℂ => I * z) z := analyticAt_const.mul analyticAt_id
  simpa only [div_eq_mul_inv] using
    (hI.fun_mul (analyticAt_const (v := (n : ℂ)⁻¹))).cexp'

lemma analytic_term {z v : ℂ} (hv : v * lift n z ≠ 1) : AnalyticAt ℂ (term n v) z := by
  have hm : AnalyticAt ℂ (fun z => v * lift n z) z := analyticAt_const.mul (analytic_lift n z)
  exact (analyticAt_const.add hm).div (analyticAt_const.sub hm) (sub_ne_zero.mpr hv.symm)

lemma analytic_Q {z : ℂ} (hz : RegularAt a n z) : AnalyticAt ℂ (Q a n) z := by
  have hs : AnalyticAt ℂ (fun z => ∑ j, (a.mass j : ℂ) * term n (a.node j) z) z :=
    Finset.analyticAt_fun_sum _ (fun j _ => analyticAt_const.mul (analytic_term (hz j)))
  exact analyticAt_id.sub (analyticAt_const.mul hs)

lemma conj_lift (n : ℕ) (z : ℂ) : conj (lift n z) = (lift n (conj z))⁻¹ := by
  simp [lift, ← exp_conj, ← exp_neg, neg_div]

lemma conj_term {v : ℂ} (hv : ‖v‖ = 1) (n : ℕ) (z : ℂ) :
    conj (term n v z) = -term n v (conj z) := by
  have hv0 := norm_pos_iff.mp (show 0 < ‖v‖ from hv.symm ▸ zero_lt_one)
  have hnz : v * lift n (conj z) ≠ 0 := mul_ne_zero hv0 (exp_ne_zero _)
  simp only [term, herglotz, map_div₀, map_add, map_one, map_mul, map_sub, conj_lift,
    ← inv_eq_conj hv, ← mul_inv]
  rw [← mul_div_mul_right _ _ hnz, add_mul, sub_mul, one_mul, inv_mul_cancel₀ hnz, add_comm _ (1 : ℂ), ← neg_sub, div_neg]

theorem conj_Q (n : ℕ) (z : ℂ) : Q a n (conj z) = conj (Q a n z) := by
  simp only [Q, Y, map_sub, map_mul, map_sum, Complex.conj_I, Complex.conj_ofReal,
    conj_term (a.unit _), mul_neg, Finset.sum_neg_distrib, neg_mul, neg_neg]

end Krzyz.Phase
end
end

end SourcePhase

/- Original module Krzyz.Variation. -/
section SourceVariation

/-!
# First variation of a Taylor coefficient

For analytic germs K, f at zero, differentiate a coefficient of exp(−tK) f
with respect to t. The induction differentiates first in z. It does not
interchange the derivative with an infinite sum or an improper integral.
-/

open Filter Topology
section
noncomputable section
namespace Krzyz

def vary (K f : ℂ → ℂ) (t z : ℂ) : ℂ := Complex.exp (-t * K z) * f z

variable {K f : ℂ → ℂ}

@[simp] lemma vary_zero (K f : ℂ → ℂ) : vary K f 0 = f := by
  ext z
  simp [vary]

lemma analytic_vary (hK : AnalyticAt ℂ K 0) (hf : AnalyticAt ℂ f 0) (t : ℂ) :
    AnalyticAt ℂ (vary K f t) 0 :=
  ((analyticAt_const.mul hK).cexp').mul hf

lemma derive_vary (n : ℕ) (hK : AnalyticAt ℂ K 0) (hf : AnalyticAt ℂ f 0) (t : ℂ) :
    iteratedDeriv (n+1) (vary K f t) 0 =
      iteratedDeriv n (vary K (deriv f) t) 0 -
        t * iteratedDeriv n (vary K (fun z => deriv K z * f z) t) 0 := by
  have hd : deriv (vary K f t) =ᶠ[𝓝 0] fun z =>
      vary K (deriv f) t z - t * vary K (fun w => deriv K w * f w) t z := by
    filter_upwards [hK.eventually_analyticAt, hf.eventually_analyticAt] with z hz hfz
    have h := ((hz.differentiableAt.hasDerivAt.const_mul (-t)).cexp).fun_mul
      hfz.differentiableAt.hasDerivAt
    unfold vary
    rw [h.deriv]
    ring
  have h1 := analytic_vary hK hf.deriv t
  have h2 := analytic_vary hK (hK.deriv.fun_mul hf) t
  rw [iteratedDeriv_succ', hd.iteratedDeriv_eq n, iteratedDeriv_fun_sub h1.contDiffAt
    ((analyticAt_const (v := t)).fun_mul h2).contDiffAt, iteratedDeriv_const_mul_field]

lemma vary_derivative (n : ℕ) (hK : AnalyticAt ℂ K 0) (hf : AnalyticAt ℂ f 0) :
    HasDerivAt (fun t => iteratedDeriv n (vary K f t) 0)
      (-iteratedDeriv n (fun z => K z * f z) 0) (0 : ℂ) := by
  induction n generalizing f with
  | zero =>
    simp only [iteratedDeriv_zero]
    have h := (((hasDerivAt_id' (0 : ℂ)).neg.mul_const (K 0)).cexp).mul_const (f 0)
    simpa [vary] using h
  | succ n ih =>
    have hd : deriv (fun z => K z * f z) =ᶠ[𝓝 0] fun z =>
        deriv K z * f z + K z * deriv f z := by
      filter_upwards [hK.eventually_analyticAt, hf.eventually_analyticAt] with z hz hfz
      exact (hz.differentiableAt.hasDerivAt.fun_mul hfz.differentiableAt.hasDerivAt).deriv
    have h := (ih hf.deriv).fun_sub
      ((hasDerivAt_id' (0 : ℂ)).fun_mul (ih (hK.deriv.fun_mul hf)))
    simp only [one_mul, zero_mul, add_zero, vary_zero] at h
    simp_rw [derive_vary n hK hf]
    rw [iteratedDeriv_succ', hd.iteratedDeriv_eq n,
      iteratedDeriv_fun_add (hK.deriv.fun_mul hf).contDiffAt (hK.fun_mul hf.deriv).contDiffAt]
    convert h using 1
    ring

theorem coeff_vary_derivative (n : ℕ) (hK : AnalyticAt ℂ K 0) (hf : AnalyticAt ℂ f 0) :
    HasDerivAt (fun t => coeff n (vary K f t))
      (-coeff n (fun z => K z * f z)) (0 : ℂ) := by
  simpa only [coeff, neg_div] using (vary_derivative n hK hf).div_const (n.factorial : ℂ)

end Krzyz
end
end

end SourceVariation
