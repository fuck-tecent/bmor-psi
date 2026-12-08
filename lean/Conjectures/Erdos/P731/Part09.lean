import Mathlib
import Conjectures.Erdos.P731.Part01
import Conjectures.Erdos.P731.Part02

/-
Adapted from ericlisg/erdos731 (arXiv:2606.29062),
licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Modifications notice (Apache-2.0 Section 4(b)):
Bundled into <= 64 helper modules under Conjectures.Erdos.P731,
sanitized comments/options for Goldbach static checks, and adapted to compiler 4.36.0.
-/

-- === Erdos731.StripTerminalIncidence ===
section
/-!
# Terminal incidence, single leading digit (`lem:terminal-incidence`)

In the completion of the moving-base strip variance theorem
(arXiv:2606.29062, `sec:strip`, `lem:terminal-incidence`), the terminal packets
`a/p^d` are counted arc-by-arc.  The key single-digit step is: for a *fixed*
leading value `a ≠ 0`, the real function `t ↦ a/t^d` is monotone on the prime
range `[P₋, P₊]` with derivative of magnitude at least `d|a|/P₊^{d+1}`, so the
integers `p ∈ [P₋, P₊]` whose frequency `a/p^d` lies within a common `X⁻¹`-window
of a target occupy an interval of length `O(P₊^{d+1}/(d|a| X))`.

This file records that count as `terminal_incidence_single`, obtained by feeding
the terminal derivative bound into the generic `incidence_count_le`
of `StripIncidenceCore`.  Summing over the `O(M)` admissible leading digits `a`
then yields the terminal multiplicity bound `eq:terminal-mult`.
-/

namespace Erdos731

open scoped BigOperators

/-
**Terminal incidence, one leading digit** (`lem:terminal-incidence`, single
`a`).  For a fixed `a ≠ 0`, degree `d ≥ 1`, and prime range `0 < P₋ ≤ P₊`, any
finite set `S` of integers lying in `[P₋, P₊]` whose terminal frequencies
`a/p^d` all lie within distance `w ≥ 0` of a common target has

`#S ≤ 2 w P₊^{d+1} / (d |a|) + 1`.

Taking `w = X⁻¹` this is the length-`O(P₊^{d+1}/(d|a|X))` interval count behind
`eq:terminal-mult`.
-/
theorem terminal_incidence_single (a : ℝ) (ha : a ≠ 0) (d : ℕ) (hd : 1 ≤ d)
    (Pm Pp w : ℝ) (hPm : 0 < Pm) (hPmp : Pm ≤ Pp) (hw : 0 ≤ w)
    (target : ℝ) (S : Finset ℤ)
    (hSrange : ∀ p ∈ S, (p : ℝ) ∈ Set.Icc Pm Pp)
    (hSclose : ∀ p ∈ S, |a / (p : ℝ) ^ d - target| ≤ w) :
    (S.card : ℝ) ≤ 2 * w * Pp ^ (d + 1) / ((d : ℝ) * |a|) + 1 := by
  field_simp;
  have h_incidence_count : ∀ (f f' : ℝ → ℝ) (lo hi g w : ℝ),
    g > 0 → w ≥ 0 →
    (∀ t ∈ Set.Icc lo hi, HasDerivAt f (f' t) t) →
    (∀ t ∈ Set.Icc lo hi, g ≤ |f' t|) →
    (∀ p ∈ S, (p : ℝ) ∈ Set.Icc lo hi) →
    (∀ p ∈ S, |f (p : ℝ) - target| ≤ w) →
    (S.card : ℝ) ≤ 2 * w / g + 1 := by
      intro f f' lo hi g w hg hw hder hbound hrange hclose
      exact IncidenceCore.incidence_count_le f f' lo hi g w hg hw hder hbound
        target S hrange hclose
  contrapose! h_incidence_count;
  refine' ⟨ fun t => a / t ^ d, fun t => - ( d * a / t ^ ( d + 1 ) ), Pm, Pp, ( d * |a| / Pp ^ ( d + 1 ) ), w, _, _, _, _, _ ⟩ <;> norm_num;
  · exact div_pos ( mul_pos ( Nat.cast_pos.mpr hd ) ( abs_pos.mpr ha ) ) ( pow_pos ( by linarith ) _ );
  · linarith;
  · intro t ht₁ ht₂; convert HasDerivAt.div ( hasDerivAt_const _ _ ) ( hasDerivAt_pow d t ) ( pow_ne_zero _ <| by linarith ) using 1 ; ring_nf;
    rcases d <;> simp_all +decide [ pow_succ, mul_assoc, mul_comm, mul_left_comm ];
    field_simp;
    rw [ div_eq_div_iff ] <;> ring_nf <;> norm_num [ show t ≠ 0 by linarith ];
  · intro t ht₁ ht₂; rw [ abs_div, abs_mul, abs_of_nonneg ( by positivity : ( 0 : ℝ ) ≤ d ), abs_pow, abs_of_nonneg ( by linarith : ( 0 : ℝ ) ≤ t ) ] ; rw [ div_le_div_iff₀ ];
    · exact mul_le_mul_of_nonneg_left ( pow_le_pow_left₀ ( by linarith ) ( by linarith ) _ ) ( by positivity );
    · exact pow_pos ( by linarith ) _;
    · exact pow_pos ( by linarith ) _;
  · field_simp;
    exact ⟨ hSrange, hSclose, by linarith ⟩

/-
**Terminal multiplicity bound** (`lem:terminal-incidence`, `eq:terminal-mult`).
Summing the single-digit count `terminal_incidence_single` over a finite set `A`
of admissible leading digits `a` (each nonzero with `|a| ≥ M > 0`), the total
number of indexed terminal frequencies `a/p^d` falling in a common `w`-window is

`∑_{a ∈ A} #(Sp a) ≤ #A · (2 w P₊^{d+1} / (d M) + 1)`.

With `A.card = O(M)` and `w = X⁻¹` this is the `O(M + P₊^{d+1}/(dX))` bound of
`eq:terminal-mult`.
-/
theorem terminal_incidence_total (d : ℕ) (hd : 1 ≤ d) (Pm Pp w M : ℝ)
    (hPm : 0 < Pm) (hPmp : Pm ≤ Pp) (hw : 0 ≤ w) (hM : 0 < M)
    (A : Finset ℤ) (Sp : ℤ → Finset ℤ) (tgt : ℤ → ℝ)
    (hA : ∀ a ∈ A, a ≠ 0 ∧ M ≤ |(a : ℝ)|)
    (hrange : ∀ a ∈ A, ∀ p ∈ Sp a, (p : ℝ) ∈ Set.Icc Pm Pp)
    (hclose : ∀ a ∈ A, ∀ p ∈ Sp a, |(a : ℝ) / (p : ℝ) ^ d - tgt a| ≤ w) :
    (∑ a ∈ A, ((Sp a).card : ℝ)) ≤ (A.card : ℝ) * (2 * w * Pp ^ (d + 1) / ((d : ℝ) * M) + 1) := by
  refine' le_trans ( Finset.sum_le_sum _ ) _;
  use fun a => 2 * w * Pp ^ ( d + 1 ) / ( d * M ) + 1;
  · intro a ha; specialize hA a ha; specialize hrange a ha; specialize hclose a ha;
    refine' le_trans ( Erdos731.terminal_incidence_single a ( mod_cast hA.1 ) d hd Pm Pp w hPm hPmp hw ( tgt a ) ( Sp a ) hrange hclose ) _;
    gcongr;
    · exact mul_nonneg ( mul_nonneg zero_le_two hw ) ( pow_nonneg ( by linarith ) _ );
    · linarith;
  · norm_num;
    linarith

end Erdos731
end

-- === Erdos731.StripSmoothMinorant ===
section
/-!
# The smooth positive minorant construction (`sec:smoothing`, `eq:phi-def`, `eq:phi-basic`)

The moving-base strip variance theorem (arXiv:2606.29062, `sec:smoothing`)
replaces the carry-free indicator `H(t) = 𝟙_{[0,1/2)}({t})` by a smooth positive
minorant

  `φ_j = 𝟙_{[2ε_j, 1/2 − 2ε_j]} ∗ ψ_{ε_j}`,

where `ψ ∈ C_c^∞((−1,1))` is a fixed nonnegative bump with `∫ ψ = 1` and
`ψ_ε(s) = ε^{-1} ψ(s/ε)` is its `L¹`-normalized ε-dilation.  Because

  `[2ε, 1/2 − 2ε] + [−ε, ε] ⊆ [ε, 1/2 − ε] ⊆ (0, 1/2)`,

the convolution `φ = 𝟙_{[2ε,1/2−2ε]} ∗ ψ_ε` is a smooth function on `ℝ` with

* `0 ≤ φ ≤ 1` (convolution of a `[0,1]`-valued function with a probability
  density),
* `tsupport φ ⊆ [ε, 1/2 − ε] ⊆ (0, 1/2)` (support of a convolution is contained
  in the sum of the supports), hence `0 ≤ φ ≤ H` once periodized, and
* `∫_ℝ φ = (∫ 𝟙_{[2ε,1/2−2ε]})·(∫ ψ_ε) = (1/2 − 4ε)·1 = a_j`  (`eq:phi-basic`).

This file proves the existence of such a minorant with exactly these properties
(`exists_phi`), which is the analytic content of `eq:phi-def`/`eq:phi-basic`.
-/

namespace Erdos731.StripMinorant

open MeasureTheory
open scoped Convolution

/-- A fixed global smooth bump `ψ` (the base kernel of `sec:smoothing`), chosen
once so that the derived Lipschitz constants of the family `φ_j` share one
absolute base constant. -/
noncomputable def bump0 : ℝ → ℝ := Classical.choose Erdos731.exists_smooth_bump

lemma bump0_spec :
    ContDiff ℝ (⊤ : ℕ∞) bump0 ∧ (∀ x, 0 ≤ bump0 x) ∧
      tsupport bump0 ⊆ Set.Ioo (-1:ℝ) 1 ∧ ∫ x, bump0 x = 1 :=
  Classical.choose_spec Erdos731.exists_smooth_bump

lemma bump0_hasCompactSupport : HasCompactSupport bump0 :=
  IsCompact.of_isClosed_subset (isCompact_Icc)
    (isClosed_tsupport _)
    (bump0_spec.2.2.1.trans Set.Ioo_subset_Icc_self)

lemma bump0_lipschitz : ∃ L : ℝ, 0 ≤ L ∧ ∀ x y, |bump0 x - bump0 y| ≤ L * |x - y| := by
  obtain ⟨C, hC⟩ := ContDiff.lipschitzWith_of_hasCompactSupport bump0_hasCompactSupport
    bump0_spec.1 (by norm_num)
  exact ⟨C, NNReal.coe_nonneg _, fun x y => by simpa only [Real.dist_eq] using hC.dist_le_mul x y⟩

/-- A fixed absolute Lipschitz constant for the global bump `ψ`. -/
noncomputable def bump0Lip : ℝ := Classical.choose bump0_lipschitz

lemma bump0Lip_nonneg : 0 ≤ bump0Lip := (Classical.choose_spec bump0_lipschitz).1

lemma bump0Lip_bound (x y : ℝ) : |bump0 x - bump0 y| ≤ bump0Lip * |x - y| :=
  (Classical.choose_spec bump0_lipschitz).2 x y

/-
The `ε`-dilation `g(s) = ε⁻¹ ψ(s/ε)` of the global bump is Lipschitz with
constant `bump0Lip / ε²`.
-/
lemma bump0_dilate_lip (ε : ℝ) (hε : 0 < ε) (a b : ℝ) :
    |ε⁻¹ * bump0 (a / ε) - ε⁻¹ * bump0 (b / ε)| ≤ bump0Lip / ε ^ 2 * |a - b| := by
  convert mul_le_mul_of_nonneg_left ( bump0Lip_bound ( a / ε ) ( b / ε ) ) ( inv_nonneg.mpr hε.le ) using 1 ; ring_nf;
  · rw [ ← mul_sub, abs_mul, abs_of_nonneg ( inv_nonneg.mpr hε.le ) ];
  · rw [ ← sub_div ] ; rw [ abs_div, abs_of_pos hε ] ; ring;

/-
**Lipschitz bound for a convolution with a `[0,1]`-valued kernel.**  If `g` is
`Lg`-Lipschitz and integrable, and `f` is integrable, `[0,1]`-valued, with total
mass `M`, then `t ↦ ∫ f(s) g(t-s) ds` is `Lg·M`-Lipschitz.
-/
lemma conv_lipschitz (g : ℝ → ℝ) (Lg : ℝ) (_hLg : 0 ≤ Lg)
    (hg_lip : ∀ a b, |g a - g b| ≤ Lg * |a - b|) (hg_int : Integrable g)
    (f : ℝ → ℝ) (hf_int : Integrable f) (hf_nonneg : ∀ s, 0 ≤ f s) (hf_le : ∀ s, f s ≤ 1)
    (M : ℝ) (hf_mass : ∫ s, f s = M) (x y : ℝ) :
    |(∫ s, f s * g (x - s)) - (∫ s, f s * g (y - s))| ≤ Lg * M * |x - y| := by
  -- Apply the triangle inequality to the integral.
  have h_triangle : |∫ s, f s * (g (x - s) - g (y - s))| ≤ ∫ s, f s * (Lg * |x - y|) := by
    refine' le_trans ( MeasureTheory.norm_integral_le_integral_norm ( _ : ℝ → ℝ ) ) ( MeasureTheory.integral_mono_of_nonneg _ _ _ );
    · exact Filter.Eventually.of_forall fun _ => norm_nonneg _;
    · exact hf_int.mul_const _;
    · filter_upwards [ ] with s using by simpa only [ Real.norm_eq_abs, abs_mul, abs_of_nonneg ( hf_nonneg s ) ] using mul_le_mul_of_nonneg_left ( hg_lip _ _ |> le_trans <| by simp +decide ) ( hf_nonneg s ) ;
  convert h_triangle using 1;
  · rw [ ← MeasureTheory.integral_sub ] ; congr ; ext ; ring;
    · refine' MeasureTheory.Integrable.mono' _ _ _;
      refine' fun s => |g ( x - s )|;
      · exact MeasureTheory.Integrable.abs ( hg_int.comp_sub_left x );
      · exact hf_int.1.mul ( hg_int.comp_sub_left x |> MeasureTheory.Integrable.aestronglyMeasurable );
      · filter_upwards [ ] with s using by rw [ Real.norm_eq_abs, abs_mul, abs_of_nonneg ( hf_nonneg s ) ] ; exact mul_le_of_le_one_left ( abs_nonneg _ ) ( hf_le s ) ;
    · refine' MeasureTheory.Integrable.mono' _ _ _;
      refine' fun s => |g ( y - s )|;
      · exact hg_int.norm.comp_sub_left y;
      · exact hf_int.1.mul ( hg_int.comp_sub_left y |> MeasureTheory.Integrable.aestronglyMeasurable );
      · filter_upwards [ ] with s using by rw [ Real.norm_eq_abs, abs_mul, abs_of_nonneg ( hf_nonneg s ) ] ; exact mul_le_of_le_one_left ( abs_nonneg _ ) ( hf_le s ) ;
  · rw [ MeasureTheory.integral_mul_const, ← hf_mass ] ; ring

/-
Every iterated derivative of a compactly supported function keeps compact
support.
-/
theorem hasCompactSupport_iteratedDeriv (g : ℝ → ℝ) (hg : HasCompactSupport g) (n : ℕ) :
    HasCompactSupport (iteratedDeriv n g) := by
  rw [iteratedDeriv_eq_iterate]
  induction n with
  | zero => simpa using hg
  | succ m ihm => rw [Function.iterate_succ']; exact ihm.deriv

/-
**Iterated differentiation under the convolution sign.**  For a locally
integrable `f` and a smooth compactly supported `g`, the `k`-th derivative of the
convolution `t ↦ ∫ f(s) g(t−s)` falls on the smooth factor: it equals
`t ↦ ∫ f(s) g⁽ᵏ⁾(t−s)`.
-/
theorem iteratedDeriv_conv_right (f g : ℝ → ℝ) (hf : LocallyIntegrable f volume)
    (hg : HasCompactSupport g) (hgd : ContDiff ℝ (⊤ : ℕ∞) g) (k : ℕ) :
    iteratedDeriv k (fun t => ∫ s, f s * g (t - s))
      = fun t => ∫ s, f s * (iteratedDeriv k g) (t - s) := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    funext t
    have hgn : HasCompactSupport (iteratedDeriv n g) := hasCompactSupport_iteratedDeriv g hg n
    have hgnd : ContDiff ℝ (1 : ℕ∞) (iteratedDeriv n g) := by
      rw [iteratedDeriv_eq_iterate]
      exact (hgd.iterate_deriv n).of_le (by exact_mod_cast le_top)
    have hd := HasCompactSupport.hasDerivAt_convolution_right
      (ContinuousLinearMap.lsmul ℝ ℝ) hf hgn hgnd t
    have hstep : HasDerivAt (fun t => ∫ s, f s * (iteratedDeriv n g) (t - s))
        (∫ s, f s * (deriv (iteratedDeriv n g)) (t - s)) t := by
      have hfun : (f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] iteratedDeriv n g) =
          fun t => ∫ s, f s * iteratedDeriv n g (t - s) := by
        funext t
        simp only [convolution, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
      rw [hfun] at hd
      simpa only [convolution, ContinuousLinearMap.lsmul_apply, smul_eq_mul] using hd
    rw [hstep.deriv, iteratedDeriv_succ]

/-
**Pointwise sup bound for a convolution with a nonnegative kernel.**  If
`f ≥ 0` is integrable and `|h| ≤ B` everywhere, then
`|∫ f(s) h(t−s)| ≤ (∫ f)·B`.
-/
theorem conv_sup_le (f h : ℝ → ℝ) (hf : Integrable f volume) (hfnn : ∀ s, 0 ≤ f s)
    (B : ℝ) (hB : ∀ x, |h x| ≤ B) (t : ℝ) :
    |∫ s, f s * h (t - s)| ≤ (∫ s, f s) * B := by
  calc |∫ s, f s * h (t - s)| ≤ ∫ s, |f s * h (t - s)| := by
          have := norm_integral_le_integral_norm (μ := volume) (fun s => f s * h (t - s))
          simpa [Real.norm_eq_abs] using this
    _ ≤ ∫ s, f s * B := by
          apply integral_mono_of_nonneg
          · exact Filter.Eventually.of_forall (fun s => abs_nonneg _)
          · exact hf.mul_const B
          · refine Filter.Eventually.of_forall (fun s => ?_)
            simp only
            rw [abs_mul, abs_of_nonneg (hfnn s)]
            exact mul_le_mul_of_nonneg_left (hB _) (hfnn s)
    _ = (∫ s, f s) * B := by rw [integral_mul_const]

/-
**Iterated-derivative sup bound for a convolution.**  Combining
`iteratedDeriv_conv_right` and `conv_sup_le`: if `|g⁽ᵏ⁾| ≤ Bk`, then the `k`-th
derivative of the convolution is bounded pointwise by `(∫ f)·Bk`.
-/
theorem conv_iteratedDeriv_le (f g : ℝ → ℝ) (hf_int : Integrable f volume)
    (hf_nn : ∀ s, 0 ≤ f s) (hgcs : HasCompactSupport g) (hgcd : ContDiff ℝ (⊤ : ℕ∞) g)
    (k : ℕ) (Bk : ℝ) (hBk : ∀ y, |iteratedDeriv k g y| ≤ Bk) (x : ℝ) :
    |iteratedDeriv k (fun t => ∫ s, f s * g (t - s)) x| ≤ (∫ s, f s) * Bk := by
  rw [iteratedDeriv_conv_right f g hf_int.locallyIntegrable hgcs hgcd k]
  exact conv_sup_le f (iteratedDeriv k g) hf_int hf_nn Bk hBk x

/-
Every iterated derivative of the fixed bump `ψ = bump0` is globally bounded
(it is continuous with compact support).
-/
theorem bump0_iteratedDeriv_bounded (k : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x, |iteratedDeriv k bump0 x| ≤ B := by
  have hcont : Continuous (iteratedDeriv k bump0) := by
    have : ContDiff ℝ ((k : ℕ) : WithTop ℕ∞) bump0 :=
      bump0_spec.1.of_le (by exact_mod_cast le_top)
    exact this.continuous_iteratedDeriv k (by exact_mod_cast le_rfl)
  have hcs : HasCompactSupport (iteratedDeriv k bump0) :=
    hasCompactSupport_iteratedDeriv bump0 bump0_hasCompactSupport k
  obtain ⟨C, hC⟩ := hcont.abs.exists_forall_ge_of_hasCompactSupport hcs.abs
  exact ⟨|iteratedDeriv k bump0 C|, abs_nonneg _, fun x => hC x⟩

/-- A fixed global sup bound for the `k`-th derivative of the base bump `ψ`. -/
noncomputable def bump0DerivSup (k : ℕ) : ℝ :=
  Classical.choose (bump0_iteratedDeriv_bounded k)

lemma bump0DerivSup_nonneg (k : ℕ) : 0 ≤ bump0DerivSup k :=
  (Classical.choose_spec (bump0_iteratedDeriv_bounded k)).1

lemma bump0DerivSup_bound (k : ℕ) (x : ℝ) :
    |iteratedDeriv k bump0 x| ≤ bump0DerivSup k :=
  (Classical.choose_spec (bump0_iteratedDeriv_bounded k)).2 x

/-
**Derivative scaling of the `ε`-dilated bump.**  The `k`-th derivative of
`s ↦ ε⁻¹ ψ(s/ε)` is bounded by `ε^{-(k+1)}·‖ψ⁽ᵏ⁾‖_∞`.
-/
theorem dilate_iteratedDeriv_le (k : ℕ) (ε : ℝ) (hε : 0 < ε) (y : ℝ) :
    |iteratedDeriv k (fun s => ε⁻¹ * bump0 (s / ε)) y|
      ≤ (ε⁻¹) ^ (k + 1) * bump0DerivSup k := by
  have hbk : ContDiff ℝ ((k : ℕ) : WithTop ℕ∞) bump0 :=
    bump0_spec.1.of_le (by exact_mod_cast le_top)
  have hcomp : (fun s => bump0 (s / ε)) = (fun s => bump0 (ε⁻¹ * s)) := by
    funext s; rw [div_eq_inv_mul]
  have hcda : ContDiffAt ℝ ((k : ℕ) : WithTop ℕ∞) (fun s => bump0 (s / ε)) y := by
    rw [hcomp]; exact (hbk.comp (contDiff_const.mul contDiff_id)).contDiffAt
  have hscale : iteratedDeriv k (fun s => ε⁻¹ * bump0 (s / ε)) y
      = ε⁻¹ * ((ε⁻¹) ^ k * iteratedDeriv k bump0 (ε⁻¹ * y)) := by
    rw [iteratedDeriv_const_mul _ hcda, hcomp, iteratedDeriv_comp_const_mul hbk (ε⁻¹)]
  rw [hscale, show ε⁻¹ * ((ε⁻¹) ^ k * iteratedDeriv k bump0 (ε⁻¹ * y))
      = (ε⁻¹) ^ (k + 1) * iteratedDeriv k bump0 (ε⁻¹ * y) by ring,
    abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (ε⁻¹) ^ (k + 1))]
  exact mul_le_mul_of_nonneg_left (bump0DerivSup_bound k _) (by positivity)

/-
**The smooth positive minorant of `sec:smoothing`** (`eq:phi-def`,
`eq:phi-basic`).  For `0 < ε ≤ 1/20` there is a smooth function `φ` on `ℝ` with
`0 ≤ φ ≤ 1`, supported inside `[ε, 1/2 − ε] ⊆ (0, 1/2)`, integrable, with
total mass `∫ φ = 1/2 − 4ε`, and Lipschitz with constant `bump0Lip / (2 ε²)`,
with all iterated derivatives obeying the explicit bound
`|φ⁽ᵏ⁾| ≤ (1/2)·ε^{-(k+1)}·‖ψ⁽ᵏ⁾‖_∞`.
This is `φ_j = 𝟙_{[2ε,1/2−2ε]} ∗ ψ_ε`.
-/
set_option maxHeartbeats 1600000 in
theorem exists_phi (ε : ℝ) (hε : 0 < ε) (hε' : ε ≤ 1 / 20) :
    ∃ φ : ℝ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) φ ∧
      (∀ t, 0 ≤ φ t) ∧
      (∀ t, φ t ≤ 1) ∧
      tsupport φ ⊆ Set.Icc ε (1 / 2 - ε) ∧
      Integrable φ ∧
      (∫ t, φ t) = 1 / 2 - 4 * ε ∧
      (∀ x y, |φ x - φ y| ≤ bump0Lip / (2 * ε ^ 2) * |x - y|) ∧
      (∀ k : ℕ, ∀ x : ℝ,
        |iteratedDeriv k φ x| ≤ 1 / 2 * (ε⁻¹) ^ (k + 1) * bump0DerivSup k) := by
  -- Set `g := fun s => ε⁻¹ * ψ (s / ε)` (the L¹-normalized ε-dilation of ψ).
  set ψ : ℝ → ℝ := bump0 with hψ_def
  obtain ⟨hψ_contdiff, hψ_nonneg, hψ_tsupport, hψ_integral⟩ :
      ContDiff ℝ (⊤ : ℕ∞) ψ ∧ (∀ x, 0 ≤ ψ x) ∧ tsupport ψ ⊆ Set.Ioo (-1:ℝ) 1 ∧ ∫ x, ψ x = 1 :=
    bump0_spec
  set g : ℝ → ℝ := fun s => ε⁻¹ * ψ (s / ε)
  have hg_contdiff : ContDiff ℝ (⊤ : ℕ∞) g := by
    exact ContDiff.mul contDiff_const <| hψ_contdiff.comp <| contDiff_id.div_const _
  have hg_nonneg : ∀ s, 0 ≤ g s := by
    exact fun s => mul_nonneg ( inv_nonneg.2 hε.le ) ( hψ_nonneg _ )
  have hg_integrable : Integrable g volume := by
    exact MeasureTheory.Integrable.const_mul ( by exact ( by exact ( by exact ( by exact ( by exact ( by exact ( by exact ( by exact ( by exact ( by exact ( by exact ( by exact ( by exact ( by exact by simpa [ div_eq_inv_mul ] using ( MeasureTheory.Integrable.comp_smul ( MeasureTheory.integrable_of_integral_eq_one hψ_integral ) ( by positivity ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) _
  have hg_integral : ∫ s, g s = 1 := by
    rw [ MeasureTheory.integral_const_mul, MeasureTheory.Measure.integral_comp_div ] ; norm_num [ hε.ne' ];
    grind
  have hg_support : tsupport g ⊆ Set.Icc (-ε) ε := by
    have hg_support : Function.support g ⊆ Set.Icc (-ε) ε := by
      intro s hs; simp_all +decide [ Function.support ] ;
      have := hψ_tsupport ( show s / ε ∈ tsupport ψ from subset_closure <| by aesop ) ; constructor <;> nlinarith [ this.1, this.2, mul_div_cancel₀ s hε.ne' ] ;
    exact closure_minimal hg_support isClosed_Icc;
  -- Set `f := fun t => Set.indicator (Set.Icc (2 * ε) (1 / 2 - 2 * ε)) (fun _ => 1) t`.
  set f : ℝ → ℝ := fun t => Set.indicator (Set.Icc (2 * ε) (1 / 2 - 2 * ε)) (fun _ => 1) t
  have hf_integrable : Integrable f volume := by
    exact MeasureTheory.integrable_indicator_iff ( measurableSet_Icc ) |>.2 ( by norm_num )
  have hf_support : Function.support f = Set.Icc (2 * ε) (1 / 2 - 2 * ε) := by
    ext; simp [f]
  have hf_integral : ∫ t, f t = 1 / 2 - 4 * ε := by
    rw [ MeasureTheory.integral_indicator ] <;> norm_num;
    grind +revert;
  -- Define `φ := f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g`.
  set φ : ℝ → ℝ := fun t => ∫ s, f s * g (t - s) ∂volume with hφ_def
  have hφ_contdiff : ContDiff ℝ (⊤ : ℕ∞) φ := by
    have hφ_contdiff : HasCompactSupport g := by
      exact IsCompact.of_isClosed_subset ( CompactIccSpace.isCompact_Icc ) ( isClosed_tsupport g ) hg_support;
    have hfun : (f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) = φ := by
      funext t
      simp only [hφ_def, convolution, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    rw [← hfun]
    exact HasCompactSupport.contDiff_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ)
      hφ_contdiff hf_integrable.locallyIntegrable hg_contdiff
  have hφ_nonneg : ∀ t, 0 ≤ φ t := by
    exact fun t => MeasureTheory.integral_nonneg fun s => mul_nonneg ( Set.indicator_nonneg ( fun _ _ => by norm_num ) _ ) ( hg_nonneg _ )
  have hφ_le_one : ∀ t, φ t ≤ 1 := by
    intro t
    have hφ_le_one_step : ∀ s, f s * g (t - s) ≤ g (t - s) := by
      intro s; by_cases hs : s ∈ Set.Icc ( 2 * ε ) ( 1 / 2 - 2 * ε ) <;> aesop;
    have hφ_le_one_integral : ∫ s, f s * g (t - s) ∂volume ≤ ∫ s, g (t - s) ∂volume := by
      refine' MeasureTheory.integral_mono_of_nonneg _ _ _;
      · exact Filter.Eventually.of_forall fun s => mul_nonneg ( Set.indicator_nonneg ( fun _ _ => by norm_num ) _ ) ( hg_nonneg _ );
      · exact hg_integrable.comp_sub_left t;
      · exact Filter.Eventually.of_forall hφ_le_one_step
    have hφ_le_one_final : ∫ s, g (t - s) ∂volume = 1 := by
      rw [ ← hg_integral, eq_comm, ← MeasureTheory.integral_sub_left_eq_self ]
    linarith [hφ_le_one_integral, hφ_le_one_final]
  have hφ_support : tsupport φ ⊆ Set.Icc ε (1 / 2 - ε) := by
    -- By definition of support, if $t \notin [\epsilon, 1/2 - \epsilon]$, then $\varphi(t) = 0$.
    have h_support : ∀ t, t ∉ Set.Icc ε (1 / 2 - ε) → φ t = 0 := by
      intro t ht; refine' MeasureTheory.integral_eq_zero_of_ae _; refine' MeasureTheory.ae_of_all _ _; intro s; by_cases hs : s ∈ Set.Icc ( 2 * ε ) ( 1 / 2 - 2 * ε ) <;> simp_all +decide ;
      · contrapose! ht;
        constructor <;> linarith [ Set.mem_Icc.mp ( hg_support ( subset_closure ht.2 ) ) ];
      · exact Or.inl <| Set.indicator_of_notMem ( by contrapose! hs; aesop ) _;
    exact closure_minimal ( fun t ht => by contrapose! ht; aesop ) ( isClosed_Icc )
  have hφ_integrable : Integrable φ volume := by
    have hφ_integrable : HasCompactSupport φ := by
      exact IsCompact.of_isClosed_subset ( CompactIccSpace.isCompact_Icc ) ( isClosed_tsupport φ ) hφ_support;
    exact hφ_contdiff.continuous.integrable_of_hasCompactSupport hφ_integrable
  have hφ_integral : ∫ t, φ t = 1 / 2 - 4 * ε := by
    have hφ_integral : ∫ t, φ t = (∫ t, f t) * (∫ t, g t) := by
      simpa only [hφ_def, convolution, ContinuousLinearMap.lsmul_apply, smul_eq_mul] using
        MeasureTheory.integral_convolution
          (ContinuousLinearMap.lsmul ℝ ℝ) hf_integrable hg_integrable
    aesop
  have hg_lip : ∀ a b : ℝ, |g a - g b| ≤ bump0Lip / ε ^ 2 * |a - b| := by
    intro a b; exact bump0_dilate_lip ε hε a b
  have hf_nonneg : ∀ s, 0 ≤ f s := fun s => Set.indicator_nonneg (fun _ _ => zero_le_one) s
  have hf_le : ∀ s, f s ≤ 1 := by
    intro s; simp only [f]; rw [Set.indicator_apply]; split_ifs <;> norm_num
  have hφ_lip : ∀ x y : ℝ, |φ x - φ y| ≤ bump0Lip / (2 * ε ^ 2) * |x - y| := by
    intro x y
    have hn : 0 ≤ bump0Lip / ε ^ 2 := div_nonneg bump0Lip_nonneg (by positivity)
    have hconv := conv_lipschitz g (bump0Lip / ε ^ 2) hn hg_lip hg_integrable
      f hf_integrable hf_nonneg hf_le (1 / 2 - 4 * ε) hf_integral x y
    refine le_trans hconv ?_
    have h1 : bump0Lip / ε ^ 2 * (1 / 2 - 4 * ε) ≤ bump0Lip / (2 * ε ^ 2) := by
      have hstep : bump0Lip / ε ^ 2 * (1 / 2 - 4 * ε) ≤ bump0Lip / ε ^ 2 * (1 / 2) :=
        mul_le_mul_of_nonneg_left (by linarith [hε.le]) hn
      calc bump0Lip / ε ^ 2 * (1 / 2 - 4 * ε) ≤ bump0Lip / ε ^ 2 * (1 / 2) := hstep
        _ = bump0Lip / (2 * ε ^ 2) := by ring
    exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
  have hgcs : HasCompactSupport g :=
    IsCompact.of_isClosed_subset (CompactIccSpace.isCompact_Icc)
      (isClosed_tsupport g) hg_support
  have hφ_deriv : ∀ k : ℕ, ∀ x : ℝ,
      |iteratedDeriv k φ x| ≤ 1 / 2 * (ε⁻¹) ^ (k + 1) * bump0DerivSup k := by
    intro k x
    have hgeq : g = fun s => ε⁻¹ * bump0 (s / ε) := by
      funext s; show ε⁻¹ * ψ (s / ε) = ε⁻¹ * bump0 (s / ε); rw [hψ_def]
    have hBk : ∀ y, |iteratedDeriv k g y| ≤ (ε⁻¹) ^ (k + 1) * bump0DerivSup k := by
      intro y; rw [hgeq]; exact dilate_iteratedDeriv_le k ε hε y
    have hconv := conv_iteratedDeriv_le f g hf_integrable hf_nonneg hgcs hg_contdiff k
      ((ε⁻¹) ^ (k + 1) * bump0DerivSup k) hBk x
    rw [hf_integral] at hconv
    have hnn : 0 ≤ (ε⁻¹) ^ (k + 1) * bump0DerivSup k :=
      mul_nonneg (by positivity) (bump0DerivSup_nonneg k)
    rw [hφ_def]
    calc |iteratedDeriv k (fun t => ∫ s, f s * g (t - s) ∂volume) x|
          ≤ (1 / 2 - 4 * ε) * ((ε⁻¹) ^ (k + 1) * bump0DerivSup k) := hconv
      _ ≤ 1 / 2 * ((ε⁻¹) ^ (k + 1) * bump0DerivSup k) :=
          mul_le_mul_of_nonneg_right (by linarith [hε.le]) hnn
      _ = 1 / 2 * (ε⁻¹) ^ (k + 1) * bump0DerivSup k := by ring
  exact ⟨φ, hφ_contdiff, hφ_nonneg, hφ_le_one, hφ_support, hφ_integrable, hφ_integral,
    hφ_lip, hφ_deriv⟩

/-- **The `j`-th smooth minorant `φ_j`** (`eq:phi-def`, `eq:phi-basic`).  For
`0 < η ≤ 1/100` and every `j`, there is a smooth `φ_j` on `ℝ` with `0 ≤ φ_j ≤ 1`,
supported inside `[ε_j, 1/2 − ε_j] ⊆ (0, 1/2)`, integrable, and with total mass
`∫ φ_j = a_j = 1/2 − 4 ε_j`, where `ε_j = η/(100 (j+1)²)`.  This is the
specialization of `exists_phi` to the smoothing scale `ε_j`, tying the smooth
minorant construction to the base-scale numerics `aj`/`Ad`. -/
theorem exists_phi_aj {eta : ℝ} (h0 : 0 < eta) (h1 : eta ≤ 1 / 100) (j : ℕ) :
    ∃ φ : ℝ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) φ ∧
      (∀ t, 0 ≤ φ t) ∧
      (∀ t, φ t ≤ 1) ∧
      tsupport φ ⊆ Set.Icc (epsj eta j) (1 / 2 - epsj eta j) ∧
      Integrable φ ∧
      (∫ t, φ t) = aj eta j := by
  have hj1 : (1 : ℝ) ≤ ((j : ℝ) + 1) ^ 2 := by nlinarith [ (by positivity : (0:ℝ) ≤ (j:ℝ)) ]
  have hpos : 0 < epsj eta j := by unfold epsj; positivity
  have hle : epsj eta j ≤ 1 / 20 := by
    unfold epsj
    rw [ div_le_iff₀ (by positivity) ]
    nlinarith
  obtain ⟨φ, hsm, hnn, hle1, hsupp, hint, hintv, _hlip⟩ := exists_phi (epsj eta j) hpos hle
  exact ⟨φ, hsm, hnn, hle1, hsupp, hint, by rw [ hintv, aj ]⟩

end Erdos731.StripMinorant
end
