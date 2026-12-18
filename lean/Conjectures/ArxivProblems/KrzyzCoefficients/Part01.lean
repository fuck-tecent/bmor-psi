import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic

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

/- Original module Krzyz.Statement. -/
section SourceStatement

/-!
# The coefficient problem on the open disk

Here is the sharp coefficient conjecture. Equality of the functions
is required only on the disk. Their values outside it are arbitrary.
-/

section
noncomputable section
namespace Krzyz

def Admissible (f : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ f (Metric.ball 0 1) ∧
    ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < ‖f z‖ ∧ ‖f z‖ < 1

def coeff (n : ℕ) (f : ℂ → ℂ) : ℂ := iteratedDeriv n f 0 / (n.factorial : ℂ)

def model (n : ℕ) (ζ ε z : ℂ) : ℂ :=
  ζ * Complex.exp (-((1 - (ε * z) ^ n) / (1 + (ε * z) ^ n)))

def IsRotation (n : ℕ) (f : ℂ → ℂ) : Prop :=
  ∃ ζ ε : ℂ, ‖ζ‖ = 1 ∧ ‖ε‖ = 1 ∧ Set.EqOn f (model n ζ ε) (Metric.ball 0 1)

def IsExtremal (n : ℕ) (f : ℂ → ℂ) : Prop :=
  Admissible f ∧ ∀ g, Admissible g → ‖coeff n g‖ ≤ ‖coeff n f‖

/-- The full statement, including necessity and sufficiency for equality. -/
def Conjecture : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ f, Admissible f →
    ‖coeff n f‖ ≤ 2 / Real.exp 1 ∧
      (‖coeff n f‖ = 2 / Real.exp 1 ↔ IsRotation n f)

end Krzyz
end
end

end SourceStatement

/- Original module Krzyz.Rotation. -/
section SourceRotation

/-!
# Changes of argument on the open disk
-/

section
noncomputable section
namespace Krzyz

lemma mul_mem_disk {c z : ℂ} (hc : ‖c‖ ≤ 1) (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    c * z ∈ Metric.ball (0 : ℂ) 1 := by
  simp only [Metric.mem_ball, dist_zero_right, norm_mul] at hz ⊢
  exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) hc) hz

/-- No regularity of f outside the open disk is needed. -/
lemma coeff_scale {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    {c : ℂ} (hc : ‖c‖ ≤ 1) (n : ℕ) :
    coeff n (fun z => f (c * z)) = c ^ n * coeff n f := by
  have hmap : Set.MapsTo (c * ·) (Metric.ball (0 : ℂ) 1) (Metric.ball 0 1) :=
    fun _ hz => mul_mem_disk hc hz
  have hzero : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := Metric.mem_ball_self zero_lt_one
  have hu : UniqueDiffOn ℂ (Metric.ball (0 : ℂ) 1) := Metric.isOpen_ball.uniqueDiffOn
  have he := iteratedDerivWithin_comp_const_smul (n := n) hzero hu
    (hf.contDiffOn Metric.isOpen_ball) c hmap
  have hd : DifferentiableOn ℂ (fun z => f (c * z)) (Metric.ball 0 1) :=
    hf.comp (by fun_prop) hmap
  rw [mul_zero, iteratedDerivWithin_eq_iteratedDeriv hu
    (hd.analyticOnNhd Metric.isOpen_ball 0 hzero).contDiffAt hzero,
    iteratedDerivWithin_eq_iteratedDeriv hu
    (hf.analyticOnNhd Metric.isOpen_ball 0 hzero).contDiffAt hzero, smul_eq_mul] at he
  unfold coeff
  rw [he, mul_div_assoc]

lemma coeff_rotate {f : ℂ → ℂ} (hf : Admissible f) (ζ : ℂ)
    {c : ℂ} (hc : ‖c‖ = 1) (n : ℕ) :
    coeff n (fun z => ζ * f (c * z)) = ζ * (c ^ n * coeff n f) := by
  rw [← coeff_scale hf.1 hc.le]
  unfold coeff
  rw [iteratedDeriv_const_mul_field, mul_div_assoc]

lemma admissible_rotate {f : ℂ → ℂ} (hf : Admissible f)
    {ζ c : ℂ} (hζ : ‖ζ‖ = 1) (hc : ‖c‖ = 1) :
    Admissible (fun z => ζ * f (c * z)) := by
  have hm : Set.MapsTo (c * ·) (Metric.ball (0 : ℂ) 1) (Metric.ball 0 1) :=
    fun _ hz => mul_mem_disk hc.le hz
  refine ⟨(differentiableOn_const ζ).mul (hf.1.comp (by fun_prop) hm), fun z hz => ?_⟩
  rw [norm_mul, hζ, one_mul]
  exact hf.2 _ (hm hz)

end Krzyz
end
end

end SourceRotation

/- Original module Krzyz.Normalize. -/
section SourceNormalize

/-!
# Normalization used by the inverse phase manuscript

The coefficient of the example in §1 is negative. The target rotation
family uses a positive coefficient before rotation. Both phases are
handled here, including recovery on the disk without extending f.
-/

section
noncomputable section
namespace Krzyz

def Normalized (n : ℕ) (f : ℂ → ℂ) : Prop :=
  f 0 = (‖f 0‖ : ℂ) ∧ coeff n f = -(‖coeff n f‖ : ℂ)

def exampleFn (n : ℕ) (z : ℂ) : ℂ := Complex.exp (-((1 + z ^ n) / (1 - z ^ n)))

lemma unit_nth_root {n : ℕ} (hn : 1 ≤ n) {w : ℂ} (hw : ‖w‖ = 1) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ c ^ n = w := by
  obtain ⟨c, he⟩ := IsAlgClosed.exists_pow_nat_eq w hn
  refine ⟨c, ?_, he⟩
  apply (pow_left_inj₀ (norm_nonneg _) zero_le_one (Nat.ne_of_gt hn)).mp
  rw [← norm_pow, he, hw, one_pow]

theorem exists_normalization {n : ℕ} (hn : 1 ≤ n) {f : ℂ → ℂ}
    (hf : IsExtremal n f) (hp : 0 < ‖coeff n f‖) :
    ∃ ζ c : ℂ, ‖ζ‖ = 1 ∧ ‖c‖ = 1 ∧
      IsExtremal n (fun z => ζ * f (c * z)) ∧ Normalized n (fun z => ζ * f (c * z)) := by
  have h0 := (hf.1.2 0 (Metric.mem_ball_self zero_lt_one)).1
  let ζ : ℂ := (‖f 0‖ : ℂ) / f 0
  have hζ : ‖ζ‖ = 1 := by
    unfold ζ
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      div_self h0.ne']
  have hζ0 : ζ * f 0 = (‖f 0‖ : ℂ) := div_mul_cancel₀ _ (norm_pos_iff.mp h0)
  let w : ℂ := -(‖coeff n f‖ : ℂ) / (ζ * coeff n f)
  have hw : ‖w‖ = 1 := by
    unfold w
    rw [norm_div, norm_neg, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), norm_mul,
      hζ, one_mul, div_self hp.ne']
  obtain ⟨c, hc, hc'⟩ := unit_nth_root hn hw
  have hcf : coeff n (fun z => ζ * f (c * z)) = -(‖coeff n f‖ : ℂ) := by
    rw [coeff_rotate hf.1 ζ hc, hc', mul_left_comm]
    exact div_mul_cancel₀ _ (mul_ne_zero (norm_ne_zero_iff.mp (by rw [hζ]; exact one_ne_zero))
        (norm_pos_iff.mp hp))
  have he : ‖coeff n (fun z => ζ * f (c * z))‖ = ‖coeff n f‖ := by
    rw [hcf, norm_neg, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
  refine ⟨ζ, c, hζ, hc, ⟨admissible_rotate hf.1 hζ hc,
    fun g hg => (hf.2 g hg).trans_eq he.symm⟩, ?_, ?_⟩
  · simp only [mul_zero, hζ0, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
  · rw [he, hcf]

theorem rotation_of_example {n : ℕ} (hn : 1 ≤ n) {f : ℂ → ℂ} {ζ c : ℂ}
    (hζ : ‖ζ‖ = 1) (hc : ‖c‖ = 1)
    (h : Set.EqOn (fun z => ζ * f (c * z)) (exampleFn n) (Metric.ball 0 1)) :
    IsRotation n f := by
  obtain ⟨d, hd, hd'⟩ := unit_nth_root (w := -1) hn (by simp)
  have hi : ‖c⁻¹‖ = 1 := by simp [hc]
  refine ⟨ζ⁻¹, d * c⁻¹, by simp [hζ], by simp [hd, hi], fun z hz => ?_⟩
  have he := h (mul_mem_disk hi.le hz)
  have hcn := norm_pos_iff.mp (show 0 < ‖c‖ from hc.symm ▸ zero_lt_one)
  have hζn := norm_pos_iff.mp (show 0 < ‖ζ‖ from hζ.symm ▸ zero_lt_one)
  dsimp only at he
  rw [mul_inv_cancel_left₀ hcn] at he
  rw [← inv_mul_cancel_left₀ hζn (f z), he, model, mul_assoc d c⁻¹ z, mul_pow d, hd']
  simp [exampleFn, sub_eq_add_neg]

end Krzyz
end
end

end SourceNormalize

/- Original module Krzyz.Roots. -/
section SourceRoots

/-! Elementary identities for the `n`th roots of unity used in the equality argument. -/
section
noncomputable section
namespace Krzyz

/-- The standard primitive `n`th root of unity, raised to the `j`th power. -/
def root (n : ℕ) (j : Fin n) : ℂ :=
  (Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (n : ℂ))) ^ j.val

private def rootBase (n : ℕ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (n : ℂ))

private lemma rootBase_primitive {n : ℕ} (hn : 1 ≤ n) :
    IsPrimitiveRoot (rootBase n) n := by
  apply Complex.isPrimitiveRoot_exp
  omega

lemma norm_root {n : ℕ} (hn : 1 ≤ n) (j : Fin n) : ‖root n j‖ = 1 := by
  have hn0 : n ≠ 0 := by omega
  change ‖rootBase n ^ j.val‖ = 1
  rw [norm_pow, (rootBase_primitive hn).norm'_eq_one hn0, one_pow]

lemma root_injective {n : ℕ} (hn : 1 ≤ n) : Function.Injective (root n) := by
  intro i j hij
  apply Fin.ext
  exact (rootBase_primitive hn).pow_inj i.isLt j.isLt (by simpa [root, rootBase] using hij)

lemma root_pow {n : ℕ} (hn : 1 ≤ n) (j : Fin n) : root n j ^ n = 1 := by
  have hζ := rootBase_primitive hn
  calc
    root n j ^ n = (rootBase n ^ n) ^ j.val := by
      change (rootBase n ^ j.val) ^ n = (rootBase n ^ n) ^ j.val
      rw [← pow_mul, Nat.mul_comm, pow_mul]
    _ = 1 := by simp [hζ.pow_eq_one]

lemma sum_root_pow {n : ℕ} (hn : 1 ≤ n) {k : ℕ} (hk : 0 < k) (hk' : k < n) :
    ∑ j : Fin n, (root n j) ^ k = 0 := by
  let ζ := rootBase n
  have hζ := rootBase_primitive hn
  have hω : ζ ^ k ≠ 1 := hζ.pow_ne_one_of_pos_of_lt (by omega) hk'
  have hωpow : (ζ ^ k) ^ n = 1 := by
    rw [← pow_mul, Nat.mul_comm k n, pow_mul, hζ.pow_eq_one, one_pow]
  calc
    ∑ j : Fin n, (root n j) ^ k = ∑ j : Fin n, (ζ ^ k) ^ j.val := by
      apply Finset.sum_congr rfl
      intro j hj
      change (ζ ^ j.val) ^ k = (ζ ^ k) ^ j.val
      rw [← pow_mul, ← pow_mul, Nat.mul_comm]
    _ = ∑ i ∈ Finset.range n, (ζ ^ k) ^ i := Fin.sum_univ_eq_sum_range _ _
    _ = ((ζ ^ k) ^ n - 1) / (ζ ^ k - 1) := geom_sum_eq hω n
    _ = 0 := by simp [hωpow]

private lemma root_mul_z_ne_one {n : ℕ} (hn : 1 ≤ n) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) (j : Fin n) : root n j * z ≠ 1 := by
  have hznorm : ‖z‖ < 1 := by simpa [Metric.mem_ball] using hz
  have hnorm : ‖root n j * z‖ = ‖z‖ := by rw [norm_mul, norm_root hn j, one_mul]
  intro h
  have h' := congrArg norm h
  rw [hnorm, norm_one] at h'
  linarith

private lemma zpow_ne_one {n : ℕ} (hn : 1 ≤ n) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : z ^ n ≠ 1 := by
  have hznorm : ‖z‖ < 1 := by simpa [Metric.mem_ball] using hz
  have hpow : ‖z‖ ^ n < 1 := pow_lt_one₀ (norm_nonneg z) hznorm (by omega)
  intro h
  have h' : ‖z‖ ^ n = 1 := by rw [← norm_pow, h, norm_one]
  linarith

private lemma finite_geom_root {n : ℕ} (hn : 1 ≤ n) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) (j : Fin n) :
    (1 - root n j * z) * (∑ k : Fin n, (root n j * z) ^ k.val) = 1 - z ^ n := by
  have htz : root n j * z ≠ 1 := root_mul_z_ne_one hn hz j
  have hpow : (root n j * z) ^ n = z ^ n := by rw [mul_pow, root_pow hn, one_mul]
  rw [Fin.sum_univ_eq_sum_range, geom_sum_eq htz]
  rw [hpow]
  field_simp [htz]
  ring

private lemma sum_root_geometric {n : ℕ} (hn : 1 ≤ n) {z : ℂ} :
    ∑ j : Fin n, (∑ k : Fin n, (root n j * z) ^ k.val) = (n : ℂ) := by
  have hmoment (k : Fin n) :
      ∑ j : Fin n, (root n j * z) ^ k.val = if k.val = 0 then (n : ℂ) else 0 := by
    calc
      ∑ j : Fin n, (root n j * z) ^ k.val =
          ∑ j : Fin n, root n j ^ k.val * z ^ k.val := by
        apply Finset.sum_congr rfl
        intro j hj
        simp only [mul_pow]
      _ = (∑ j : Fin n, root n j ^ k.val) * z ^ k.val := by rw [← Finset.sum_mul]
      _ = if k.val = 0 then (n : ℂ) else 0 := by
        by_cases hk : k.val = 0
        · simp [hk]
        · simp [hk, sum_root_pow hn (Nat.pos_of_ne_zero hk) k.isLt]
  calc
    ∑ j : Fin n, (∑ k : Fin n, (root n j * z) ^ k.val) =
        ∑ k : Fin n, ∑ j : Fin n, (root n j * z) ^ k.val := Finset.sum_comm
    _ = ∑ k : Fin n, if k.val = 0 then (n : ℂ) else 0 := by
      apply Finset.sum_congr rfl
      intro k hk
      exact hmoment k
    _ = n := by
      let k₀ : Fin n := ⟨0, by omega⟩
      rw [Finset.sum_eq_single k₀]
      · simp [k₀]
      · intro k hk hne
        have hk0 : k.val ≠ 0 := by
          intro heq
          exact hne (Fin.ext heq)
        simp [hk0]
      · simp [k₀]

private lemma sum_root_reciprocal {n : ℕ} (hn : 1 ≤ n) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ∑ j : Fin n, (1 - root n j * z)⁻¹ = (n : ℂ) / (1 - z ^ n) := by
  have hzn : z ^ n ≠ 1 := zpow_ne_one hn hz
  have hden : 1 - z ^ n ≠ 0 := sub_ne_zero.mpr hzn.symm
  calc
    ∑ j : Fin n, (1 - root n j * z)⁻¹ =
        ∑ j : Fin n, (∑ k : Fin n, (root n j * z) ^ k.val) / (1 - z ^ n) := by
      apply Finset.sum_congr rfl
      intro j hj
      have hgeom := finite_geom_root hn hz j
      have hrootden : 1 - root n j * z ≠ 0 := sub_ne_zero.mpr (root_mul_z_ne_one hn hz j).symm
      field_simp [hden, hrootden]
      exact hgeom.symm
    _ = (∑ j : Fin n, ∑ k : Fin n, (root n j * z) ^ k.val) / (1 - z ^ n) := by
      rw [Finset.sum_div]
    _ = (n : ℂ) / (1 - z ^ n) := by rw [sum_root_geometric hn]

lemma average_kernel {n : ℕ} (hn : 1 ≤ n) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (∑ j : Fin n, ((1 / (n : ℝ) : ℝ) : ℂ) *
      ((1 + root n j * z) / (1 - root n j * z))) = (1 + z ^ n) / (1 - z ^ n) := by
  have hzn : z ^ n ≠ 1 := zpow_ne_one hn hz
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hcoef : ((1 / (n : ℝ) : ℝ) : ℂ) = (n : ℂ)⁻¹ := by
    push_cast
    simp only [one_div]
  have hkernel :
      ∑ j : Fin n, ((1 + root n j * z) / (1 - root n j * z)) =
        2 * ((n : ℂ) / (1 - z ^ n)) - n := by
    calc
      ∑ j : Fin n, ((1 + root n j * z) / (1 - root n j * z)) =
          ∑ j : Fin n, (2 * (1 - root n j * z)⁻¹ - 1) := by
        apply Finset.sum_congr rfl
        intro j hj
        have hden : 1 - root n j * z ≠ 0 :=
          sub_ne_zero.mpr (root_mul_z_ne_one hn hz j).symm
        field_simp [hden]
        ring
      _ = 2 * ((n : ℂ) / (1 - z ^ n)) - n := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_root_reciprocal hn hz]
        simp
  rw [← Finset.mul_sum, hcoef, hkernel]
  field_simp [hnC, hzn]
  ring

end Krzyz
end
end

end SourceRoots

/- Original module Krzyz.Circle. -/
section SourceCircle

/-!
# Double zeros on the unit circle

If the boundary values P(z)/zⁿ are real and nonnegative then the
polynomial P and its derivative vanish at every boundary zero.
-/

section
noncomputable section
namespace Krzyz

open Filter Topology Complex

lemma derivative_on_real_axis {g : ℂ → ℂ} {d : ℂ} (hd : HasDerivAt g d 0)
    (h0 : g 0 = 0) (h : ∀ t : ℝ, 0 ≤ (g t).re ∧ (g t).im = 0) :
    d = 0 := by
  have hr : IsLocalMin (fun t : ℝ => (g t).re) 0 := by
    filter_upwards with t
    simpa only [ofReal_zero, h0, zero_re] using (h t).1
  have hi : IsLocalMin (fun t : ℝ => (I * g t).re) 0 := by
    filter_upwards with t
    simp only [ofReal_zero, h0, mul_zero, zero_re, I_mul_re, (h t).2, neg_zero, le_refl]
  have hc : HasDerivAt g d ((0 : ℝ) : ℂ) := by simpa using hd
  apply Complex.ext
  · exact hr.hasDerivAt_eq_zero hc.real_of_complex
  · simpa using hi.hasDerivAt_eq_zero (hc.const_mul I).real_of_complex

theorem double_zero (n : ℕ) (P : Polynomial ℂ) {z : ℂ} (hz : ‖z‖ = 1)
    (h0 : P.eval z = 0)
    (h : ∀ w : ℂ, ‖w‖ = 1 → ∃ r : ℝ, 0 ≤ r ∧ P.eval w = w ^ n * r) :
    P.derivative.eval z = 0 := by
  have zn : z ≠ 0 := norm_pos_iff.mp (by rw [hz]; exact zero_lt_one)
  let u (t : ℂ) := z * Complex.exp (t * I)
  have hu : u 0 = z := by simp [u]
  have hunit (t : ℝ) : ‖u t‖ = 1 := by simp [u, hz, norm_exp_ofReal_mul_I]
  have hdu : HasDerivAt u (z * I) 0 := by
    simpa [u] using (((hasDerivAt_id' (0 : ℂ)).mul_const I).cexp.const_mul z)
  have hden : u 0 ^ n ≠ 0 := by rw [hu]; exact pow_ne_zero n zn
  have hd := ((P.hasDerivAt _).comp 0 hdu).fun_div (hdu.fun_pow n) hden
  have he := derivative_on_real_axis hd (by simp [hu, h0]) (by
    intro t
    obtain ⟨r, hr, hr'⟩ := h _ (hunit t)
    have hnz : u t ≠ 0 := norm_pos_iff.mp (by rw [hunit]; exact zero_lt_one)
    simp [hr', mul_div_cancel_left₀ _ (pow_ne_zero n hnz), hr])
  simpa [hu, h0, zn, pow_ne_zero n zn, Complex.I_ne_zero] using he

end Krzyz
end
end

end SourceCircle
