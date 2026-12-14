import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part035Reindex
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part063Samples
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Data.Finset.Sort
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part019Siegel

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.Shared.Grid.Remez
section

/-!
# Discrete Remez estimates

Normalized unit scale; a regularly spaced subfamily of density ≥ 1/R controls
a degree ≤ d polynomial with loss C(d) R^d. We need > d samples. Coefficients
and small-argument behavior controlled too.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Grid

open Finset Polynomial

/-- Real function given by a univariate polynomial of degree ≤ d. -/
def UniDeg (d : ℕ) (f : ℝ → ℝ) : Prop :=
  ∃ p : ℝ[X], p.natDegree ≤ d ∧ f = fun t => p.eval t

variable {ι : Type*} {f g : ℝ → ℝ} {d e : ℕ}

theorem UniDeg.mono (hf : UniDeg d f) (h : d ≤ e) : UniDeg e f := by
  obtain ⟨p, hp, rfl⟩ := hf
  exact ⟨p, hp.trans h, rfl⟩

theorem UniDeg.const (c : ℝ) : UniDeg d (fun _ => c) :=
  ⟨C c, by simp, by simp⟩

theorem UniDeg.var : UniDeg 1 (fun t => t) :=
  ⟨X, by simp, by simp⟩

theorem UniDeg.add (hf : UniDeg d f) (hg : UniDeg d g) :
    UniDeg d (fun t => f t + g t) := by
  obtain ⟨p, hp, rfl⟩ := hf
  obtain ⟨q, hq, rfl⟩ := hg
  exact ⟨p + q, natDegree_add_le_of_degree_le hp hq, by simp⟩

theorem UniDeg.neg (hf : UniDeg d f) : UniDeg d (fun t => -f t) := by
  obtain ⟨p, hp, rfl⟩ := hf
  exact ⟨-p, by simpa using hp, by simp⟩

theorem UniDeg.sub (hf : UniDeg d f) (hg : UniDeg d g) :
    UniDeg d (fun t => f t - g t) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem UniDeg.mul (hf : UniDeg d f) (hg : UniDeg e g) :
    UniDeg (d + e) (fun t => f t * g t) := by
  obtain ⟨p, hp, rfl⟩ := hf
  obtain ⟨q, hq, rfl⟩ := hg
  exact ⟨p * q, natDegree_mul_le.trans (Nat.add_le_add hp hq), by simp⟩

theorem UniDeg.mul_const (hf : UniDeg d f) (c : ℝ) :
    UniDeg d (fun t => f t * c) :=
  hf.mul (e := 0) (.const c)

theorem UniDeg.const_mul (hf : UniDeg d f) (c : ℝ) :
    UniDeg d (fun t => c * f t) :=
  ((UniDeg.const (d := 0) c).mul hf).mono (Nat.zero_add _).le

theorem UniDeg.sum {F : ℝ → ι → ℝ} {s : Finset ι}
    (h : ∀ i ∈ s, UniDeg d (fun t => F t i)) :
    UniDeg d (fun t => ∑ i ∈ s, F t i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact .const _
  | insert _ _ hi ih =>
    simp only [sum_insert hi]
    simp only [forall_mem_insert] at h
    exact h.1.add (ih h.2)

theorem UniDeg.prod {F : ℝ → ι → ℝ} {s : Finset ι}
    (h : ∀ i ∈ s, UniDeg d (fun t => F t i)) :
    UniDeg (d * #s) (fun t => ∏ i ∈ s, F t i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [prod_empty]; exact .const _
  | insert _ _ hi ih =>
    simp only [prod_insert hi, card_insert_of_notMem hi]
    simp only [forall_mem_insert] at h
    exact (h.1.mul (ih h.2)).mono (by rw [Nat.mul_succ, Nat.add_comm])

theorem UniDeg.pow (hf : UniDeg d f) (m : ℕ) :
    UniDeg (d * m) (fun t => f t ^ m) := by
  induction m with
  | zero => simp only [pow_zero]; exact .const _
  | succ m ih => simp only [pow_succ, Nat.mul_succ]; exact ih.mul hf

theorem UniDeg.comp (hf : UniDeg d f) (hg : UniDeg e g) :
    UniDeg (d * e) (fun t => f (g t)) := by
  obtain ⟨p, hp, rfl⟩ := hf
  obtain ⟨q, hq, rfl⟩ := hg
  exact ⟨p.comp q, natDegree_comp_le.trans (Nat.mul_le_mul hp hq), by simp⟩

theorem UniDeg.comp_affine (hf : UniDeg d f) (hg : UniDeg 1 g) :
    UniDeg d (fun t => f (g t)) :=
  (hf.comp hg).mono (Nat.mul_one _).le

/-- A set of more than d samples with effective density ≥ 1/R. -/
structure Samples (d : ℕ) (R : ℝ) (A : Finset ι) (z : ι → ℝ) : Prop where
  one_le : 1 ≤ R
  card : d < #A
  unit : ∀ i ∈ A, |z i| ≤ 1
  sep : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → 1 ≤ |z i - z j| * (R * #A)

variable {A : Finset ι} {z : ι → ℝ} {R S : ℝ}

theorem Samples.nonempty (h : Samples d R A z) : A.Nonempty :=
  card_pos.mp ((Nat.zero_le d).trans_lt h.card)

theorem Samples.nonneg (h : Samples d R A z) (hf : ∀ i ∈ A, |f (z i)| ≤ S) : 0 ≤ S := by
  obtain ⟨i, hi⟩ := h.nonempty
  exact (abs_nonneg _).trans (hf i hi)

private theorem accumulated {n : ℕ} {w : Fin n → ℝ} {L : ℝ}
    (h : ∀ i j, i < j → 1 ≤ (w j - w i) * L) :
    ∀ i j, i ≤ j → (j.val : ℝ) - i.val ≤ (w j - w i) * L := by
  cases n with
  | zero => exact fun i => Fin.elim0 i
  | succ n =>
    have hm : Monotone fun i => w i * L - i.val := by
      apply Fin.monotone_iff_le_succ.mpr
      intro i
      simp only [Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one]
      linarith only [h i.castSucc i.succ Fin.castSucc_lt_succ]
    exact fun i j hij => by linarith only [hm hij]

private theorem spaced {n : ℕ} {w : Fin n → ℝ} (hd : d < n)
    (h : ∀ i j, i < j → 1 ≤ (w j - w i) * (R * n)) :
    ∃ σ : Fin (d+1) → Fin n, ∀ i j, i < j →
      1 ≤ (w (σ j) - w (σ i)) * (R * (d+1) * 2) := by
  let k := n / (d+1)
  have hk : 0 < k := Nat.div_pos hd (Nat.succ_pos _)
  let σ (i : Fin (d+1)) : Fin n := ⟨k * i, by
    exact (Nat.mul_lt_mul_of_pos_left i.isLt hk).trans_le (Nat.div_mul_le_self ..)⟩
  have hn : n ≤ k * ((d+1) * 2) := calc
    n ≤ k * (d+1) + (d+1) := (Nat.lt_div_mul_add (Nat.succ_pos _)).le
    _ ≤ k * (d+1) + k * (d+1) := by gcongr; exact Nat.le_mul_of_pos_left _ hk
    _ = _ := by rw [← mul_two, Nat.mul_assoc]
  refine ⟨σ, fun i j hij => ?_⟩
  have hkj : (σ i).val + k ≤ (σ j).val := by
    change k * i + k ≤ k * j
    rw [← Nat.mul_succ]
    exact Nat.mul_le_mul_left _ hij
  have hn0 : 0 < n := (Nat.zero_le d).trans_lt hd
  apply le_of_mul_le_mul_right _ (show (0 : ℝ) < n by positivity)
  calc
    _ ≤ (k : ℝ) * ((d+1)*2) := by rw [one_mul]; exact_mod_cast hn
    _ ≤ ((w (σ j) - w (σ i)) * (R*n)) * ((d+1)*2) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      refine le_trans ?_ (accumulated h (σ i) (σ j) (by omega))
      rw [le_sub_iff_add_le']
      exact_mod_cast hkj
    _ = _ := by ring

/-- Extract d+1 well-spaced samples at resolution comparable to 1/(d R). -/
theorem Samples.spaced_nodes (h : Samples d R A z) :
    ∃ i : Fin (d+1) → ι, (∀ a, i a ∈ A) ∧
      ∀ a b, a ≠ b → 1 ≤ |z (i a) - z (i b)| * (R * (d+1) * 2) := by
  have hc : #(A.image z) = #A := by
    apply card_image_of_injOn
    intro i hi j hj he
    by_contra hij
    exact not_le.mpr zero_lt_one (by simpa [he] using h.sep i hi j hj hij : (1 : ℝ) ≤ 0)
  let w := (A.image z).orderEmbOfFin hc
  have hw (a) : ∃ i ∈ A, z i = w a := mem_image.mp (orderEmbOfFin_mem _ hc a)
  choose i hi hii using hw
  have hs (a b) (hab : a < b) : 1 ≤ (w b - w a) * (R * #A) := by
    have hlt : z (i a) < z (i b) := by rw [hii, hii]; exact w.strictMono hab
    rw [← hii, ← hii, ← abs_of_pos (sub_pos.mpr hlt)]
    exact h.sep _ (hi b) _ (hi a) (fun he => hlt.ne' (congrArg z he))
  obtain ⟨σ, hσ⟩ := spaced h.card hs
  have hR := h.one_le
  refine ⟨fun a => i (σ a), fun a => hi _, fun a b hab => ?_⟩
  rw [hii, hii]
  rcases hab.lt_or_gt with hab | hba
  · rw [abs_sub_comm]
    exact (hσ a b hab).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
  · exact (hσ b a hba).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))

/-- Degree-only factor in our discrete Remez estimates. -/
def remezCost (d : ℕ) : ℝ :=
  (d+1) * ((d+1) * (4 * (d+1)) ^ d)

theorem one_le_remezCost (d : ℕ) : 1 ≤ remezCost d := by
  have hd : (1 : ℝ) ≤ d+1 := le_add_of_nonneg_left (Nat.cast_nonneg d)
  exact one_le_mul_of_one_le_of_one_le hd
    (one_le_mul_of_one_le_of_one_le hd (one_le_pow₀ (by linarith)))

theorem Samples.coeff_le (h : Samples d R A z) {p : ℝ[X]} (hp : p.natDegree ≤ d)
    (hS : ∀ i ∈ A, |p.eval (z i)| ≤ S) (k : ℕ) :
    |p.coeff k| ≤ (d+1) * (4 * (d+1)) ^ d * R ^ d * S := by
  obtain ⟨i, hi, hsep⟩ := h.spaced_nodes
  let w := fun a => z (i a)
  have hw : Function.Injective w := by
    intro a b he
    by_contra hab
    change z (i a) = z (i b) at he
    have := hsep a b hab
    norm_num [he] at this
  have hp' : p.degree < Fintype.card (Fin (d+1)) := by
    rw [Fintype.card_fin]
    exact p.degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_of_le hp)
  let j := Fin.last k
  have he := congrFun (lagrange_mulVec_eval hw hp') j
  change ∑ a, lagrange _ w j a * p.eval (w a) = p.coeff k at he
  rw [← he]
  have hsub (x y : ℝ) : |x - y| ≤ 2 * max |x| |y| := by
    rw [two_mul]
    exact (abs_sub x y).trans (add_le_add (le_max_left ..) (le_max_right ..))
  have hR := h.one_le
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_card_nsmul _ _
    ((4 * (d+1) * R) ^ d * S) ?_).trans ?_)
  · intro a _
    rw [abs_mul]
    refine mul_le_mul ?_ (hS _ (hi a)) (abs_nonneg _) (by positivity)
    have hlag := abv_lagrange (v := AbsoluteValue.abs) hsub w j a
    simp only [AbsoluteValue.abs_apply] at hlag
    have heq : (4 * (d+1) * R) ^ d = ∏ _b ∈ univ.erase a, 4 * (d+1) * R := by
      simp [card_erase_of_mem]
    rw [heq]
    refine hlag.trans (prod_le_prod₀ (by intros; positivity) (fun b hb => ?_))
    have hab := (mem_erase.mp hb).1.symm
    rw [max_eq_left (show |w b| ≤ 1 from h.unit _ (hi b)), mul_one]
    have hpos : 0 < |w a - w b| := abs_pos.mpr (sub_ne_zero.mpr (hw.ne hab))
    have hinv : |w a - w b|⁻¹ ≤ R * (d+1) * 2 := by
      rw [inv_le_iff_one_le_mul₀ hpos, mul_comm]
      exact hsep a b hab
    exact (mul_le_mul_of_nonneg_right hinv (by norm_num)).trans_eq (by ring)
  · rw [card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one, mul_pow]
    exact le_of_eq (by simp only [mul_assoc])

private theorem Samples.linear_le (h : Samples d R A z) {p : ℝ[X]} (hp : p.natDegree ≤ d)
    (hS : ∀ i ∈ A, |p.eval (z i)| ≤ S)
    (w : ℕ → ℝ) (B : ℝ) (hw : ∀ j ≤ d, |w j| ≤ B) :
    |∑ j ∈ range (d+1), p.coeff j * w j| ≤ remezCost d * R ^ d * S * B := by
  have hR := h.one_le
  have hS0 := h.nonneg (f := fun t => p.eval t) hS
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_card_nsmul _ _
    ((d+1) * (4 * (d+1)) ^ d * R ^ d * S * B) ?_).trans ?_)
  · intro j hj
    rw [abs_mul]
    exact mul_le_mul (h.coeff_le hp hS j) (hw j (Nat.le_of_lt_succ (mem_range.mp hj)))
      (abs_nonneg _) (by positivity)
  · exact le_of_eq (by simp only [card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one,
      remezCost, mul_assoc])

/-- Discrete Remez, with possible extrapolation to any t. -/
theorem Samples.eval_le (h : Samples d R A z) (hf : UniDeg d f)
    (hS : ∀ i ∈ A, |f (z i)| ≤ S) (t : ℝ) :
    |f t| ≤ remezCost d * R ^ d * S * max 1 |t| ^ d := by
  obtain ⟨p, hp, rfl⟩ := hf
  dsimp only
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hp)]
  apply h.linear_le hp hS (fun j => t ^ j)
  intro j hj
  rw [abs_pow]
  exact (pow_le_pow_left₀ (abs_nonneg _) (le_max_right 1 _) j).trans
    (pow_le_pow_right₀ (le_max_left ..) hj)

theorem Samples.eval_unit_le (h : Samples d R A z) (hf : UniDeg d f)
    (hS : ∀ i ∈ A, |f (z i)| ≤ S) {t : ℝ} (ht : |t| ≤ 1) :
    |f t| ≤ remezCost d * R ^ d * S := by
  simpa only [max_eq_left ht, one_pow, mul_one] using h.eval_le hf hS t

theorem Samples.sub_zero_le (h : Samples d R A z) (hf : UniDeg d f)
    (hS : ∀ i ∈ A, |f (z i)| ≤ S) {t : ℝ} (ht : |t| ≤ 1) :
    |f t - f 0| ≤ remezCost d * R ^ d * S * |t| := by
  obtain ⟨p, hp, rfl⟩ := hf
  dsimp only
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hp), eval_eq_sum_range' (Nat.lt_succ_of_le hp),
    ← sum_sub_distrib]
  simp_rw [← mul_sub]
  apply h.linear_le hp hS (fun j => t ^ j - 0 ^ j)
  intro j _
  cases j with
  | zero => simp
  | succ j =>
    rw [zero_pow (Nat.succ_ne_zero _), sub_zero, abs_pow, pow_succ]
    exact mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) ht)

theorem Samples.deriv_zero_le (h : Samples d R A z) (hf : UniDeg d f)
    (hS : ∀ i ∈ A, |f (z i)| ≤ S) :
    |deriv f 0| ≤ remezCost d * R ^ d * S := by
  have hR := h.one_le
  have hS0 := h.nonneg hS
  obtain ⟨p, hp, rfl⟩ := hf
  rw [Polynomial.deriv, ← coeff_zero_eq_eval_zero, coeff_derivative, Nat.cast_zero, zero_add,
    zero_add, mul_one]
  refine (h.coeff_le hp hS 1).trans ?_
  unfold remezCost
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_left (by positivity) (by simp)) (by positivity)) hS0

theorem shifted_grid_unit {n a i : ℕ} (hi : i ∈ Ico a (a+n)) :
    |((i : ℝ) - a) / n| ≤ 1 := by
  obtain ⟨hil, hir⟩ := mem_Ico.mp hi
  have hil' : (a : ℝ) ≤ i := by exact_mod_cast hil
  have hir' : (i : ℝ) < a + n := by exact_mod_cast hir
  have hn : (0 : ℝ) < n := by linarith
  rw [abs_of_nonneg (div_nonneg (sub_nonneg.mpr hil') hn.le), div_le_one hn]
  linarith

theorem Samples.shifted_grid {n a : ℕ} {A : Finset ℕ}
    (hA : A ⊆ Ico a (a+n)) (hd : d < #A) (hR : 1 ≤ R) (hr : n ≤ R * #A) :
    Samples d R A (fun i => ((i : ℝ) - a) / n) := by
  refine ⟨hR, hd, fun i hi => shifted_grid_unit (hA hi), fun i hi j _ hij => ?_⟩
  have hn : 0 < n := by have := mem_Ico.mp (hA hi); omega
  have hn' : (0 : ℝ) < n := by positivity
  rw [← sub_div, sub_sub_sub_cancel_right, abs_div, abs_of_pos hn']
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hr (by positivity))
  rw [div_mul_cancel₀ _ hn'.ne']
  rcases hij.lt_or_gt with hij | hji
  · rw [abs_sub_comm]
    exact (le_abs_self _).trans' (by rw [le_sub_iff_add_le']; exact_mod_cast hij)
  · exact (le_abs_self _).trans' (by rw [le_sub_iff_add_le']; exact_mod_cast hji)

theorem Samples.grid {n : ℕ} {A : Finset ℕ}
    (hA : A ⊆ range n) (hd : d < #A) (hR : 1 ≤ R) (hr : n ≤ R * #A) :
    Samples d R A (fun i => (i : ℝ) / n) := by
  have h : A ⊆ Ico 0 (0+n) := by simpa only [zero_add, range_eq_Ico] using hA
  simpa only [Nat.cast_zero, sub_zero] using shifted_grid h hd hR hr

theorem Samples.range {n : ℕ} (hn : d < n) :
    Samples d 1 (range n) (fun i => (i : ℝ) / n) :=
  grid Subset.rfl (by simpa using hn) le_rfl (by simp)

end OAI.NumberTheory.Transcendence.Grid

end
end
end

-- OAI.NumberTheory.Transcendence.Shared.Matrix.Exp
section

/-!
# Calculus of matrix exponentials

Includes analyticity with the elementwise matrix norm, derivative at zero
and along lines, and characterization of a one-parameter subgroup by its
derivative at zero.
-/

section

namespace OAI.NumberTheory.Transcendence.MExp

open Matrix NormedSpace

variable {ι 𝕜 K : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕜] [RCLike K]
  [NormedAlgebra 𝕜 K]

theorem strict_zero (𝕜 : Type*) [RCLike 𝕜] [NormedAlgebra 𝕜 K] :
    HasStrictFDerivAt exp (ContinuousLinearMap.id 𝕜 (Matrix ι ι K)) 0 :=
  open scoped Matrix.Norms.Operator in hasStrictFDerivAt_exp_zero

theorem deriv_right (A : Matrix ι ι K) (t : 𝕜) :
    HasDerivAt (fun s : 𝕜 => exp (s • A)) (exp (t • A) * A) t :=
  open scoped Matrix.Norms.Operator in hasDerivAt_exp_smul_const A t

theorem deriv_left (A : Matrix ι ι K) (t : 𝕜) :
    HasDerivAt (fun s : 𝕜 => exp (s • A)) (A * exp (t • A)) t :=
  open scoped Matrix.Norms.Operator in hasDerivAt_exp_smul_const' A t

open scoped Matrix.Norms.Operator in
private theorem analytic_aux {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (i : E →L[𝕜] Matrix ι ι K) (j : Matrix ι ι K →L[𝕜] E) (x : E) :
    AnalyticAt 𝕜 (fun y => j (exp (i y))) x :=
  (j.analyticAt _).comp ((exp_analytic _).comp (i.analyticAt x))

open scoped Matrix.Norms.Elementwise in
theorem analytic (𝕜 : Type*) [RCLike 𝕜] [NormedAlgebra 𝕜 K] (A : Matrix ι ι K) :
    AnalyticAt 𝕜 exp A :=
  analytic_aux (ContinuousLinearMap.id 𝕜 (Matrix ι ι K))
    (ContinuousLinearMap.id 𝕜 (Matrix ι ι K)) A

theorem deriv_zero (𝕜 : Type*) [RCLike 𝕜] [NormedAlgebra 𝕜 K] (A : Matrix ι ι K) :
    HasDerivAt (fun s : 𝕜 => exp (s • A)) A 0 := by
  simpa using deriv_right A (0 : 𝕜)

theorem mul_exp_neg (A : Matrix ι ι K) : exp A * exp (-A) = 1 := by
  rw [← Matrix.exp_add_of_commute A (-A) (Commute.refl A).neg_right]
  simp

open scoped Matrix.Norms.Operator in
theorem one_param {f : 𝕜 → Matrix ι ι K} {A : Matrix ι ι K}
    (hz : f 0 = 1) (ha : ∀ s t, f (s+t) = f s * f t)
    (hd : HasDerivAt f A 0) (t : 𝕜) :
    f t = exp (t • A) := by
  have h1 (u : 𝕜) : HasDerivAt f (f u * A) u := by
    have hu : HasDerivAt f A (u-u) := by simpa using hd
    have h : HasDerivAt (fun s => f (s-u)) A u := by
      simpa [Function.comp_def] using! hu.scomp (h := fun x => x-u) u ((hasDerivAt_id' u).sub_const u)
    simpa [← ha] using! h.const_mul (f u)
  have h2 (u : 𝕜) : HasDerivAt (fun s => f s * exp (s • -A)) 0 u := by
    simpa [mul_assoc] using! (h1 u).mul (deriv_left (-A) u)
  have h : f t * exp (-(t • A)) = 1 := by
    simpa [hz] using is_const_of_deriv_eq_zero (fun u => (h2 u).differentiableAt)
      (fun u => (h2 u).deriv) t 0
  have k : exp (-(t • A)) * exp (t • A) = 1 := by simpa using mul_exp_neg (-(t • A))
  exact left_inv_eq_right_inv h k

theorem map_exp_of_mul {κ : Type*} [Fintype κ] [DecidableEq κ]
    {F : Matrix ι ι K → Matrix κ κ K} {L : Matrix ι ι K →L[K] Matrix κ κ K}
    (h1 : F 1 = 1) (hm : ∀ A B, F (A * B) = F A * F B)
    (hd : HasFDerivAt F L 1) (A : Matrix ι ι K) :
    F (exp A) = exp (L A) := by
  open scoped Matrix.Norms.Elementwise in
  simpa using one_param (f := fun t : K => F (exp (t • A))) (A := L A) (by simpa)
    (fun s t => by
      rw [add_smul, Matrix.exp_add_of_commute, hm]
      exact ((Commute.refl A).smul_left s).smul_right t)
    (HasFDerivAt.comp_hasDerivAt _ (by simpa) (deriv_zero K A))
    (1 : K)

theorem hasSum (A : Matrix ι ι K) :
    HasSum (fun n => (n.factorial : K)⁻¹ • A ^ n) (exp A) := by
  open scoped Matrix.Norms.Operator in
  simpa only [expSeries_apply_eq] using! expSeries_hasSum_exp (𝕂 := K) A

theorem exp_of_square_zero {A : Matrix ι ι K} (h : A * A = 0) : exp A = 1 + A := by
  rw [← (hasSum A).tsum_eq, tsum_eq_sum (s := {0,1})]
  · simp
  intro n hn
  simp at hn
  obtain ⟨m,rfl⟩ : ∃ m, n = 2 + m := ⟨n-2, by omega⟩
  simp [pow_add, pow_two, h]

omit [DecidableEq ι] in
theorem hasDerivAt_mulVec {f : 𝕜 → Matrix ι ι K} {A : Matrix ι ι K} {t : 𝕜}
    (h : HasDerivAt f A t) (v : ι → K) :
    HasDerivAt (fun s => f s *ᵥ v) (A *ᵥ v) t := by
  let L : Matrix ι ι K →L[𝕜] (ι → K) := {
    toFun := fun M => M *ᵥ v
    map_add' := fun _ _ => add_mulVec _ _ _
    map_smul' := fun _ _ => smul_mulVec _ _ _
    cont := continuous_id.matrix_mulVec continuous_const
  }
  open scoped Matrix.Norms.Elementwise in
  exact L.hasFDerivAt.comp_hasDerivAt _ h

theorem exp_mulVec_sub_mem {V : Submodule K (ι → K)} {A : Matrix ι ι K}
    (h : ∀ x ∈ V, A *ᵥ x ∈ V) {x} (hx : A *ᵥ x ∈ V) :
    exp A *ᵥ x - x ∈ V := by
  have hp (k : ℕ) : A ^ (k+1) *ᵥ x ∈ V := by
    induction k with
    | zero => simpa
    | succ k ih =>
      rw [pow_succ', ← mulVec_mulVec]
      exact h _ ih
  have hc : Continuous (fun M : Matrix ι ι K => M *ᵥ x - x) := by fun_prop
  apply V.closed_of_finiteDimensional.mem_of_tendsto
    ((hc.tendsto _).comp (hasSum A).tendsto_sum_nat)
  filter_upwards [Filter.eventually_gt_atTop 0] with n hn
  cases n with
  | zero => simp at hn
  | succ n =>
    rw [Function.comp_apply, Finset.sum_range_succ', add_mulVec, pow_zero, Nat.factorial_zero, Nat.cast_one,
      inv_one, one_smul, one_mulVec, add_sub_cancel_right, sum_mulVec]
    exact V.sum_mem (fun k _ => by rw [smul_mulVec]; exact V.smul_mem _ (hp k))

theorem exp_mulVec_mem {V : Submodule K (ι → K)} {A : Matrix ι ι K}
    (h : ∀ x ∈ V, A *ᵥ x ∈ V) {x} (hx : x ∈ V) :
    exp A *ᵥ x ∈ V := by
  simpa using V.add_mem (exp_mulVec_sub_mem h (h _ hx)) hx

theorem exp_mulVec_eq {A : Matrix ι ι K} {x} (hx : A *ᵥ x = 0) :
    exp A *ᵥ x = x := by
  exact sub_eq_zero.mp (show _ ∈ (⊥ : Submodule K (ι → K)) from
    exp_mulVec_sub_mem (by simp) hx)

theorem of_exp_mulVec_sub_mem {V : Submodule K (ι → K)} {A : Matrix ι ι K} {x}
    (h : ∀ t : 𝕜, exp (t • A) *ᵥ x - x ∈ V) :
    A *ᵥ x ∈ V := by
  apply V.closed_of_finiteDimensional.mem_of_tendsto
    (hasDerivAt_mulVec (deriv_zero 𝕜 A) x).tendsto_slope
  filter_upwards with t
  rw [slope_def_module, zero_smul, exp_zero, one_mulVec]
  exact (V.restrictScalars 𝕜).smul_mem _ (h t)

theorem exp_mulVec_eq_iff (𝕜 : Type*) [RCLike 𝕜] [NormedAlgebra 𝕜 K]
    (A : Matrix ι ι K) (x : ι → K) :
    (∀ t : 𝕜, exp (t • A) *ᵥ x = x) ↔ A *ᵥ x = 0 :=
  ⟨fun h => of_exp_mulVec_sub_mem (V := ⊥) (𝕜 := 𝕜) (fun t => sub_eq_zero.mpr (h t)),
    fun h t => exp_mulVec_eq (by rw [smul_mulVec,h,smul_zero])⟩

end OAI.NumberTheory.Transcendence.MExp

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Interpolation.Unitary
section

/-!
# Local unitary completion

A unitary matrix near the identity can realize small entries prescribed strictly below the block
diagonal. Exponentiating a skew-Hermitian perturbation gives a spectral decomposition.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Interpolation

open Matrix Metric Filter Topology
open scoped Matrix.Norms.Frobenius

variable {α : Type*} [Fintype α] [DecidableEq α]

def Phase (S : (Matrix α α ℂ)) : Prop :=
  ∃ (P : unitary (Matrix α α ℂ)) (u : α → Circle),
    S = P.val * diagonal (fun j => (u j : ℂ)) * star P.val

private theorem phase_exp_H {H : (Matrix α α ℂ)} (h : H.IsHermitian) :
    Phase (NormedSpace.exp (Complex.I • H)) := by
  obtain ⟨P,d,e⟩ : ∃ (P : unitary (Matrix α α ℂ)) (d : α → ℝ),
      H = P.val * diagonal (fun j => (d j : ℂ)) * star P.val :=
    ⟨h.eigenvectorUnitary, h.eigenvalues, h.spectral_theorem⟩
  refine ⟨P, fun j => Circle.exp (d j), ?_⟩
  rw [e, ← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.diagonal_smul]
  refine (NormedSpace.exp_units_conj (Unitary.toUnits P) _).trans ?_
  have he : NormedSpace.exp (Complex.I • (fun j => (d j : ℂ))) =
      fun j => (Circle.exp (d j) : ℂ) := by
    funext j
    simp [Pi.coe_exp, Complex.exp_eq_exp_ℂ, mul_comm]
  exact congrArg (fun w => P.val * w * star P.val)
    ((Matrix.exp_diagonal _).trans (congrArg _ he))

variable {D : Type*} [LinearOrder D] (deg : α → D)

private def low (A : (Matrix α α ℂ)) : (Matrix α α ℂ) :=
  Matrix.of fun i j => if deg j < deg i then A i j else 0

private def skew : (Matrix α α ℂ) →L[ℝ] (Matrix α α ℂ) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun A => low deg A - (low deg A)ᴴ
    map_add' := by
      intro A B
      have e : low deg (A+B) = low deg A + low deg B := by
        ext; simp only [low, of_apply, Matrix.add_apply]; split <;> simp
      rw [e, conjTranspose_add]; abel
    map_smul' := by
      intro t A
      have e : low deg (t • A) = t • low deg A := by
        ext; simp only [low, of_apply, Matrix.smul_apply]; split <;> simp
      simp [e, smul_sub]
  }

private theorem phase_skew (A : (Matrix α α ℂ)) : Phase (NormedSpace.exp (skew deg A)) := by
  have h : (-Complex.I • skew deg A).IsHermitian := by
    change IsHermitian (-Complex.I • (low deg A - (low deg A)ᴴ))
    simp [IsHermitian, smul_sub, add_comm]
  simpa only [smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul] using phase_exp_H h

/-- Local unitary completion strictly below a block diagonal. -/
theorem completion :
    ∀ᶠ A : (Matrix α α ℂ) in 𝓝 0, ∃ S : (Matrix α α ℂ),
      ‖S - 1‖ ≤ 1 ∧ Phase S ∧ ∀ i j, deg j < deg i → S i j = A i j := by
  let e (X : (Matrix α α ℂ)) := NormedSpace.exp (skew deg X)
  let f (X : (Matrix α α ℂ)) := e X - 1 - skew deg X + X
  have he : HasStrictFDerivAt e (skew deg) 0 := by
    have h : HasStrictFDerivAt NormedSpace.exp (1 : (Matrix α α ℂ) →L[ℝ] (Matrix α α ℂ)) (skew deg 0) := by
      rw [map_zero]
      exact hasStrictFDerivAt_exp_zero
    exact h.comp 0 (skew deg).hasStrictFDerivAt
  have hf : HasStrictFDerivAt f (ContinuousLinearMap.id ℝ _) 0 := by
    have h := ((he.sub_const 1).sub (skew deg).hasStrictFDerivAt).add (hasStrictFDerivAt_id _)
    erw [sub_self, zero_add] at h
    exact h
  have e0 : e 0 = 1 := by simp [e]
  have f0 : f 0 = 0 := by simp [f,e0]
  have hmap : Filter.map f (𝓝 0) = 𝓝 0 := by
    exact (hf.map_nhds_eq_of_surj (by simp)).trans (congrArg _ f0)
  have hb : ∀ᶠ X in 𝓝 0, ‖e X - 1‖ ≤ 1 :=
    (he.continuousAt.sub continuousAt_const).norm.tendsto.eventually
      (ge_mem_nhds (by simp [e0]))
  rw [← hmap, eventually_map]
  filter_upwards [hb] with X hX
  refine ⟨e X, hX, phase_skew deg X, fun i j h => ?_⟩
  have v : skew deg X i j = X i j := by
    change (low deg X - (low deg X)ᴴ) i j = _
    simp [low, h, h.not_gt]
  simp [f, v, ne_of_apply_ne deg h.ne']

end OAI.NumberTheory.Transcendence.Schanuel.Interpolation
end
end
end

-- OAI.NumberTheory.Transcendence.Shared.Grid.Matrix
section

/-!
# Polynomial curves of matrices
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Grid

open Finset Matrix

variable {ι κ ν : Type*}

def MatDeg (d : ℕ) (F : ℝ → Matrix ι κ ℝ) : Prop :=
  ∀ i j, UniDeg d (fun t => F t i j)

variable {d e : ℕ} {f : ℝ → ℝ} {F G : ℝ → Matrix ι κ ℝ}

theorem UniDeg.continuous (hf : UniDeg d f) : Continuous f := by
  obtain ⟨p, _, rfl⟩ := hf
  exact p.differentiable.continuous

theorem MatDeg.continuous (hF : MatDeg d F) : Continuous F :=
  continuous_matrix fun i j => (hF i j).continuous

theorem MatDeg.mono (hF : MatDeg d F) (h : d ≤ e) : MatDeg e F :=
  fun i j => (hF i j).mono h

theorem MatDeg.const (A : Matrix ι κ ℝ) : MatDeg d (fun _ => A) :=
  fun _ _ => .const _

theorem MatDeg.comp (hF : MatDeg d F) (hf : UniDeg e f) :
    MatDeg (d * e) (fun t => F (f t)) := fun i j => (hF i j).comp hf

theorem MatDeg.comp_affine (hF : MatDeg d F) (hf : UniDeg 1 f) :
    MatDeg d (fun t => F (f t)) := fun i j => (hF i j).comp_affine hf

theorem MatDeg.add (hF : MatDeg d F) (hG : MatDeg d G) :
    MatDeg d (fun t => F t + G t) := fun i j => (hF i j).add (hG i j)

theorem MatDeg.const_smul (hF : MatDeg d F) (c : ℝ) :
    MatDeg d (fun t => c • F t) := fun i j => (hF i j).const_mul c

section
variable [Fintype κ]

theorem MatDeg.mul (hF : MatDeg d F) {A : ℝ → Matrix κ ν ℝ} (hA : MatDeg e A) :
    MatDeg (d + e) (fun t => F t * A t) := by
  intro i j
  simp only [Matrix.mul_apply]
  exact UniDeg.sum fun k _ => (hF i k).mul (hA k j)

theorem MatDeg.mul_const (hF : MatDeg d F) (A : Matrix κ ν ℝ) :
    MatDeg d (fun t => F t * A) :=
  hF.mul (e := 0) (.const A)

theorem MatDeg.const_mul {A : ℝ → Matrix κ ν ℝ} (hA : MatDeg d A) (M : Matrix ι κ ℝ) :
    MatDeg d (fun t => M * A t) :=
  ((MatDeg.const (d := 0) M).mul hA).mono (Nat.zero_add _).le

theorem MatDeg.mulVec (hF : MatDeg d F) (v : κ → ℝ) (i : ι) :
    UniDeg d (fun t => (F t *ᵥ v) i) := by
  simp only [Matrix.mulVec, dotProduct]
  exact UniDeg.sum fun k _ => (hF i k).mul_const _

end

theorem exp_of_pow_zero (K : Type*) {A : Type*} [Field K] [CharZero K] [Ring A] [Algebra K A]
    [TopologicalSpace A] [IsTopologicalRing A] {x : A} (h : x ^ d = 0) :
    NormedSpace.exp x = ∑ n ∈ range d, (n.factorial : K)⁻¹ • x ^ n := by
  rw [NormedSpace.exp_eq_tsum K]
  apply tsum_eq_sum
  intro n hn
  rw [pow_eq_zero_of_le (le_of_not_gt (mt mem_range.mpr hn)) h, smul_zero]

/-- Nilpotent exponential has bounded degree. For a uniform d from nilpotence,
use `OAI.NumberTheory.Transcendence.Groups.isNilpotent_iff_pow_card` in `Groups.Structure.NilExp`. -/
theorem MatDeg.exp [Fintype ι] [DecidableEq ι] {X : Matrix ι ι ℝ} (hX : X ^ d = 0) :
    MatDeg d (fun t => NormedSpace.exp (t • X)) := by
  have h (t : ℝ) : (t • X) ^ d = 0 := by rw [smul_pow, hX, smul_zero]
  intro i j
  simp only [exp_of_pow_zero ℝ (h _), smul_pow, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  apply UniDeg.sum
  intro k hk
  exact (((UniDeg.var.pow k).mul_const _).const_mul _).mono (by
    rw [one_mul]
    exact (mem_range.mp hk).le)

end OAI.NumberTheory.Transcendence.Grid

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Interpolation.SecondMoment
section

/-!
# Averaging the square norm on analytic disks
-/

section
noncomputable section

open OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.Interpolation

open Matrix Metric Filter Topology
open scoped Matrix.Norms.Frobenius
open MeasureTheory

section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Variance decomposition. -/
theorem second {F : ℂ → H} (hf : DifferentiableOn ℂ F (closedBall 0 1)) :
    (∫ z : Circle, ‖F z‖^2 ∂circleMeasure)
      = ‖F 0‖^2 + ∫ z : Circle, ‖F z - F 0‖^2 ∂circleMeasure := by
  have hc : Continuous (fun z : Circle => F z) :=
    hf.continuousOn.comp_continuous (by fun_prop) (fun z => by simp)
  set f : Circle → H := fun z => F z with hf'
  let := NormedSpace.restrictScalars ℝ ℂ H
  have hav : (∫ z : Circle, F z ∂circleMeasure) = F 0 := by
    erw [← avg_eq_integral_one]
    exact DiffContOnCl.circleAverage (hf.diffContOnCl_ball (by simp))
  change (∫ z, f z ∂circleMeasure) = _ at hav
  change Continuous f at hc
  change (∫ z, ‖f z‖^2 ∂circleMeasure) = ‖F 0‖^2 + ∫ z, ‖f z - F 0‖^2 ∂circleMeasure
  simp_rw [norm_sub_rev _ (F 0), norm_sub_sq (𝕜 := ℂ)]
  rw [integral_add, integral_sub, integral_const_mul, integral_re,
    integral_inner, hav, inner_self_eq_norm_sq]
  · rw [integral_const, probReal_univ, one_smul]
    ring
  all_goals apply Continuous.integrable_of_hasCompactSupport _ (.of_compactSpace _); fun_prop

end

theorem matrix_second {α : Type*} [Fintype α] {F : ℂ → Matrix α α ℂ}
    (hf : DifferentiableOn ℂ F (closedBall 0 1)) :
    (∫ z : Circle, ‖F z‖^2 ∂circleMeasure)
      = ‖F 0‖^2 + ∫ z : Circle, ‖F z - F 0‖^2 ∂circleMeasure := by
  let L : Matrix α α ℂ →ₗᵢ[ℂ] PiLp 2 (fun _ : α => EuclideanSpace ℂ α) := {
    toFun := fun A => .toLp 2 (fun i => .toLp 2 (A i))
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
    norm_map' := fun _ => rfl }
  exact second (F := L ∘ F) (L.toContinuousLinearMap.differentiable.comp_differentiableOn hf)

theorem matrix_growth {α : Type*} [Fintype α] {F : ℂ → Matrix α α ℂ}
    (hf : DifferentiableOn ℂ F (closedBall 0 1)) :
    ‖F 0‖^2 + ‖deriv F 0‖^2 ≤ ∫ z : Circle, ‖F z‖^2 ∂circleMeasure := by
  rw [matrix_second hf]
  gcongr
  have idn (z : Circle) : ‖F z - F 0‖ = ‖dslope F 0 z‖ := by
    rw [← sub_smul_dslope, norm_smul]
    simp
  simp_rw [idn]
  rw [matrix_second ((Complex.differentiableOn_dslope
    (closedBall_mem_nhds 0 one_pos)).mpr hf), dslope_same]
  exact le_add_of_nonneg_right (integral_nonneg fun _ => sq_nonneg _)

theorem matrix_risk {α : Type*} [Fintype α] {F : ℂ → Matrix α α ℂ} {c : ℝ}
    (hf : DifferentiableOn ℂ F (closedBall 0 1)) (hb : ∀ z : Circle, ‖F z - F 0‖ ≤ c) :
    (∫ z : Circle, ‖F z‖^2 ∂circleMeasure) ≤ ‖F 0‖^2 + c^2 := by
  rw [matrix_second hf]
  gcongr
  have hc : Continuous (fun z : Circle => F z) :=
    hf.continuousOn.comp_continuous (by fun_prop) (fun z => by simp)
  have i := CAT.loop_integrable (((hc.sub (continuous_const (y := F 0))).norm).pow 2)
  simpa using integral_mono i (integrable_const (c^2))
    (fun z => pow_le_pow_left₀ (norm_nonneg _) (hb z) 2)

/-- Disk second moment. -/
theorem orbit_second (z c : ℂ) :
    (∫ w : Circle, ‖z + c * (w : ℂ)‖ ^ 2 ∂circleMeasure) = ‖z‖^2 + ‖c‖^2 := by
  rw [second (F := fun w => z + c * w) (by fun_prop)]
  simp

/-- Locally uniform step bound for bounded analytic disks. -/
theorem small_steps (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (b : ℝ) {r η : ℝ} (hr : 0 < r) (hη : 0 < η) :
    ∀ᶠ δ : ℝ in 𝓝 0, ∀ f : ℂ → E, DifferentiableOn ℂ f (ball 0 r) →
      (∀ z ∈ ball 0 r, ‖f z‖ ≤ b) →
      ∀ z : ℂ, ‖z‖ = δ → ‖f z - f 0‖ ≤ (‖deriv f 0‖ + η) * δ := by
  have double {f : ℂ → E} {c : ℝ} (h : ∀ z ∈ ball 0 r, ‖f z‖ ≤ c) :
      Set.MapsTo f (ball 0 r) (closedBall (f 0) (c+c)) :=
    fun _ hx => mem_closedBall.mpr <| (dist_le_norm_add_norm ..).trans
      (add_le_add (h _ hx) (h _ (mem_ball_self hr)))
  let d := (b+b) / r
  have e : ∀ᶠ δ : ℝ in 𝓝 0, (d + d) / r * δ ≤ η :=
    (show ContinuousAt (fun δ => (d+d)/r*δ) 0 by fun_prop).eventually
      (ge_mem_nhds (by simpa using hη))
  filter_upwards [gt_mem_nhds hr, e] with δ hδ hδ'
  intro f hd hb z hz
  have h₁ : ∀ z ∈ ball 0 r, ‖dslope f 0 z‖ ≤ d := fun _ =>
    Complex.norm_dslope_le_div_of_mapsTo_ball hd (double hb)
  have h₂ := Complex.dist_le_div_mul_dist_of_mapsTo_ball
    ((Complex.differentiableOn_dslope (ball_mem_nhds 0 hr)).mpr hd)
    (double h₁)
    (show z ∈ ball 0 r from mem_ball_zero_iff.mpr (hz.trans_lt hδ))
  rw [dslope_same, dist_zero_right, hz] at h₂
  rw [← sub_smul_dslope, norm_smul, sub_zero, ← hz, mul_comm]
  gcongr
  rw [dist_eq_norm] at h₂
  linarith [norm_sub_norm_le (dslope f 0 z) (deriv f 0)]

end OAI.NumberTheory.Transcendence.Schanuel.Interpolation

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Interpolation.Veronese
section

/-!
# Horizontal frames and Veronese disks

Matrices act on column vectors. For an adapted holomorphic frame g, the form g⁻¹g′ raises degree
by one. The exponential of the shift gives a Veronese disk of flags.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Interpolation

open Metric Matrix Filter Topology
open scoped Matrix.Norms.Operator

variable {ι α : Type*} [Fintype α] [DecidableEq α]

/-- Horizontal-disk condition. Invertibility will be ensured separately. -/
structure Horizontal (deg : α → ℤ) (g : ℂ → Matrix α α ℂ) : Prop where
  hol : AnalyticOnNhd ℂ g (closedBall 0 1)
  step : ∀ z ∈ closedBall (0 : ℂ) 1,
    ShiftHomog deg deg 1 ((g z)⁻¹ * deriv g z)

/-- A family of horizontal disks converging uniformly to 1.
This uses `Matrix.Norms.Operator`. -/
structure ShrinkingDisk (l : Filter ι) (deg : α → ℤ) (g : ι → ℂ → Matrix α α ℂ) : Prop where
  horiz : ∀ᶠ i in l, Horizontal deg (g i)
  small : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, ∀ z ∈ closedBall (0 : ℂ) 1, ‖g i z - 1‖ ≤ ε

variable {l : Filter ι} {deg : α → ℤ} {g : ι → ℂ → Matrix α α ℂ}

theorem ShrinkingDisk.uniform (h : ShrinkingDisk l deg g) {p : Matrix α α ℂ → Prop}
    (hp : ∀ᶠ x in 𝓝 1, p x) :
    ∀ᶠ i in l, ∀ z ∈ closedBall (0 : ℂ) 1, p (g i z) := by
  obtain ⟨ε, hε, he⟩ := nhds_basis_closedBall.mem_iff.mp hp
  filter_upwards [h.small ε hε] with i hi
  intro z hz
  exact he (mem_closedBall.mpr (by rw [dist_eq_norm]; exact hi z hz))

theorem ShrinkingDisk.tendsto (h : ShrinkingDisk l deg g) (z : ι → closedBall (0 : ℂ) 1) :
    Tendsto (fun i => g i (z i)) l (𝓝 1) :=
  tendsto_def.mpr fun _ hp => (h.uniform hp).mono fun i hi => hi _ (z i).property

theorem ShrinkingDisk.tendsto_inv (h : ShrinkingDisk l deg g) (z : ι → closedBall (0 : ℂ) 1) :
    Tendsto (fun i => (g i (z i))⁻¹) l (𝓝 1) := by
  have hc := continuousAt_matrix_inv (1 : Matrix α α ℂ) (by
    rw [Ring.inverse_eq_inv', Matrix.det_one]
    exact continuousAt_inv₀ one_ne_zero)
  simpa only [Function.comp_def, inv_one] using hc.tendsto.comp (h.tendsto z)

theorem ShrinkingDisk.isUnit (h : ShrinkingDisk l deg g) :
    ∀ᶠ i in l, ∀ z ∈ closedBall (0 : ℂ) 1, IsUnit (g i z) :=
  h.uniform (Units.isOpen.mem_nhds isUnit_one)

/-- String exponential for a single flag, one wire in each consecutive grade. -/
def vine (d : ℕ) (t : ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun i j =>
    if j ≤ i then t ^ (i.val - j.val) / (i.val - j.val).factorial else 0

variable {d : ℕ}

theorem vine_apply (t : ℂ) (i j : Fin d) : vine d t i j =
    if j ≤ i then t ^ (i.val - j.val) / (i.val - j.val).factorial else 0 :=
  rfl

def stem (d : ℕ) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun i j => if i.val = j.val + 1 then 1 else 0

theorem stem_apply (i j : Fin d) :
    stem d i j = if i.val = j.val + 1 then 1 else 0 := rfl

theorem stem_pow_apply (n : ℕ) (i j : Fin d) :
    (stem d ^ n) i j = if i.val = j.val + n then 1 else 0 := by
  induction n generalizing i with
  | zero =>
    simp [Matrix.one_apply, Fin.ext_iff]
  | succ n ih =>
    rw [pow_succ', Matrix.mul_apply]
    simp only [stem_apply, ih, ite_mul, one_mul, zero_mul]
    split
    · rename_i he
      let k : Fin d := ⟨j.val + n, by omega⟩
      rw [Finset.sum_eq_single k]
      · simp [he, k, Nat.add_assoc]
      · intro k' _ h
        rw [ite_eq_right (by simp [k, Fin.ext_iff] at h; omega)]
      · simp
    · exact Finset.sum_eq_zero fun _ _ => by split_ifs <;> first | rfl | omega

theorem stem_nil (d : ℕ) : stem d ^ d = 0 := by
  ext i j
  rw [stem_pow_apply, ite_eq_right (by omega), Matrix.zero_apply]

theorem vine_exp (d : ℕ) (t : ℂ) :
    vine d t = NormedSpace.exp (t • stem d) := by
  rw [Grid.exp_of_pow_zero ℂ (d := d) (by rw [smul_pow, stem_nil, smul_zero])]
  ext i j
  rw [vine_apply, Matrix.sum_apply]
  simp only [smul_pow, Matrix.smul_apply, stem_pow_apply]
  split
  · rw [Finset.sum_eq_single (i.val - j.val)]
    · rw [ite_eq_left (by omega)]
      simp [div_eq_inv_mul]
    · intro n _ hn
      rw [ite_eq_right (by omega), smul_zero, smul_zero]
    · simp; omega
  · symm
    apply Finset.sum_eq_zero
    intro n _
    rw [ite_eq_right (by omega), smul_zero, smul_zero]

@[simp] theorem vine_zero (d : ℕ) : vine d 0 = 1 := by
  simp [vine_exp]

theorem vine_add (d : ℕ) (t u : ℂ) : vine d (t + u) = vine d t * vine d u := by
  simp only [vine_exp, add_smul]
  exact NormedSpace.exp_add_of_commute (((Commute.refl _).smul_left _).smul_right _)

theorem vine_neg (d : ℕ) (t : ℂ) : vine d (-t) = (vine d t)⁻¹ := by
  rw [vine_exp, vine_exp, neg_smul, Matrix.exp_neg]

theorem vine_isUnit (d : ℕ) (t : ℂ) : IsUnit (vine d t) :=
  vine_exp d t ▸ Matrix.isUnit_exp _

theorem vine_continuous (d : ℕ) : Continuous (vine d) := by
  simp_rw [funext (vine_exp d)]
  fun_prop

end OAI.NumberTheory.Transcendence.Schanuel.Interpolation

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Interpolation.Isometries
section

/-!
# Iterated averages of an isometric orbit

Suppose an interpolated disk approximates the orbit up to radius r. If nδ² ≤ r²/16, the
displacement after n updates at radius δ is at most three times the approximation error.
-/

section
noncomputable section

open OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.Interpolation

open Metric MeasureTheory CAT

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y] [WSpace X] [WSpace Y]

/-- Unbundled interpolation predicate for a loop and its center. -/
structure OrbitDisk (f : Circle → X) (x : X) : Prop where
  continuous : Continuous f
  eqn : wCenter (⟨f,continuous⟩ : C(Circle, X)) = x

namespace OrbitDisk

variable {x y : X} {f g : Circle → X}

theorem congr (h : OrbitDisk f x) (he : ∀ z, f z = g z) : OrbitDisk g x :=
  funext he ▸ h

theorem unique (h : OrbitDisk f x) (h' : OrbitDisk f y) : x = y :=
  h.eqn.symm.trans h'.eqn

theorem map (h : OrbitDisk f x) {φ : X → Y} (hm : WMap φ) :
    OrbitDisk (fun z => φ (f z)) (φ x) :=
  ⟨hm.continuous.comp h.continuous, (hm.map _ _ (fun _ => rfl)).symm.trans (congrArg _ h.eqn)⟩

theorem dist_le (h : OrbitDisk f x) (h' : OrbitDisk g y) :
    dist x y ≤ ∫ z, dist (f z) (g z) ∂circleMeasure := by
  rw [← h.eqn, ← h'.eqn]
  exact dist_wCenter_le _ _

theorem affine {G : ℂ → X} (h : WHolo G (closedBall (0 : ℂ) 1)) {z t : ℂ}
    (hm : Set.MapsTo (fun w => z + t*w) (closedBall (0 : ℂ) 1) (closedBall (0 : ℂ) 1)) :
    OrbitDisk (fun v => G (z + t*v)) (G z) := by
  refine ⟨h.continuousOn.comp_continuous (by fun_prop) (fun v => hm (by simp)), ?_⟩
  exact (h.center _ ⟨by fun_prop, by fun_prop⟩ hm _ (fun _ => rfl)).trans (by simp)

theorem rotate [DiskSpace X] (h : OrbitDisk f x) (u : Circle) :
    OrbitDisk (fun v => f (v*u)) x := by
  obtain ⟨G,hG,bd⟩ := DiskSpace.extend (⟨f,h.continuous⟩ : C(Circle,X))
  have root := hG.center id ⟨continuousOn_id, differentiableOn_id⟩ (fun _ h => h)
    ⟨f,h.continuous⟩ (fun z => (bd z).symm)
  rw [h.eqn] at root
  rw [root]
  have map : Set.MapsTo (fun w => 0 + (u : ℂ)*w) (closedBall (0 : ℂ) 1) (closedBall (0 : ℂ) 1) := fun w hw => by simpa using hw
  apply (affine hG map).congr
  intro z
  simp only [zero_add]
  rw [mul_comm]
  exact bd (z*u)

end OrbitDisk

/-- A one-parameter group compatible with W and distance. -/
structure IsometricOrbit (X : Type*) [MetricSpace X] [WSpace X] where
  act : ℂ → X → X
  cont (x : X) : Continuous (fun z => act z x)
  iso (z : ℂ) : Isometry (act z)
  walk (z : ℂ) : WMap (act z)
  rule (z w : ℂ) (x : X) : act z (act w x) = act (z+w) x
  base (x : X) : act 0 x = x

namespace IsometricOrbit

variable (R : IsometricOrbit X)

def loop (δ : ℝ) (x : X) : C(Circle, X) :=
  ⟨fun v => R.act ((δ : ℂ) * v) x, (R.cont x).comp (by fun_prop)⟩

def frame (x : X) (δ : ℝ) : ℕ → X
  | 0 => x
  | n+1 => wCenter (R.loop δ (frame x δ n))

theorem update (x : X) (δ : ℝ) (n : ℕ) :
    OrbitDisk (fun v => R.act ((δ : ℂ)*v) (R.frame x δ n)) (R.frame x δ (n+1)) :=
  ⟨(R.loop δ (R.frame x δ n)).continuous, by rw [frame]; rfl⟩

def Almost (x : X) (r η : ℝ) : Prop :=
  ∃ G : ℂ → X, WHolo G (Metric.closedBall (0 : ℂ) 1) ∧ ∀ z ∈ (Metric.closedBall (0 : ℂ) 1), dist (R.act (r*z) x) (G z) ≤ η

variable {R} {x : X} {r η δ : ℝ}

theorem Almost.slow (h : R.Almost x r η) (hr : 0 < r) {n : ℕ}
    (hn : n * δ^2 ≤ r^2 / 16) :
    dist (R.frame x δ n) x ≤ 3*η := by
  obtain ⟨G,hG,near⟩ := h
  have near0 : dist x (G 0) ≤ η := by simpa [R.base] using near 0 (by simp)
  have he : 0 ≤ η := dist_nonneg.trans near0
  let t : ℂ := δ / (r : ℂ)
  have time : n * ‖t‖^2 ≤ 1/16 := by
    rw [show ‖t‖^2 = δ^2 / r^2 by simp [t,div_pow], ← mul_div_assoc,
      div_le_iff₀ (by positivity)]
    linarith
  let move (m : ℕ) (z : ℂ) := R.act (r*z) (R.frame x δ m)
  let score (m : ℕ) (z : ℂ) := η + 12*η * (‖z‖^2 + m * ‖t‖^2)
  suffices ind : ∀ m : ℕ, m * ‖t‖^2 ≤ 1/16 →
      dist (R.frame x δ m) x ≤ 3*η ∧ ∀ z ∈ (Metric.closedBall (0 : ℂ) 1), dist (move m z) (G z) ≤ score m z
      from (ind n time).1
  intro m hm
  induction m with
  | zero =>
    refine ⟨by simpa [frame] using (by positivity : 0 ≤ 3*η),
      fun z hz => ?_⟩
    unfold move score
    rw [frame]
    exact (near z hz).trans (le_add_of_nonneg_right (by positivity))
  | succ m ih =>
    have sm : m * ‖t‖^2 ≤ 1/16 := le_trans (by gcongr; omega) hm
    have st : ‖t‖ ≤ 1/2 := by
      push_cast at hm
      exact le_of_sq_le_sq (by linarith [show 0 ≤ m*‖t‖^2 by positivity]) (by norm_num)
    have inner (z : ℂ) (hz : ‖z‖ ≤ 1/2) :
        dist (move (m+1) z) (G z) ≤ score (m+1) z := by
      have map : Set.MapsTo (fun w => z + t*w) (Metric.closedBall (0 : ℂ) 1) (Metric.closedBall (0 : ℂ) 1) := by
        intro w hw
        have : ‖t*w‖ ≤ ‖t‖ := by
          rw [norm_mul]
          exact mul_le_of_le_one_right (norm_nonneg _) (by simpa using hw)
        exact mem_closedBall_zero_iff.mpr (by linarith [norm_add_le z (t*w)])
      have h₁ := OrbitDisk.affine hG map
      have h₂ : OrbitDisk (fun v => move m (z + t*v)) (move (m+1) z) := by
        apply ((R.update x δ m).map (R.walk _)).congr
        intro v
        unfold move
        rw [R.rule, mul_add, ← mul_assoc, show (r : ℂ) * t = δ by
          exact mul_div_cancel₀ _ (by exact_mod_cast hr.ne')]
      refine (h₂.dist_le h₁).trans ?_
      calc
        _ ≤ ∫ v : Circle, score m (z + t*v) ∂circleMeasure :=
          integral_mono (loop_integrable (h₂.continuous.dist h₁.continuous))
            (loop_integrable (by unfold score; fun_prop))
            (fun _ => (ih sm).2 _ (map (by simp)))
        _ = score (m+1) z := by
          unfold score
          rw [integral_add, integral_const_mul, integral_add, orbit_second]
          · simp only [integral_const, probReal_univ, one_smul, Nat.cast_add, Nat.cast_one]
            ring
          all_goals exact loop_integrable (by fun_prop)
    have base : dist (R.frame x δ (m+1)) x ≤ 3*η := by
      refine (dist_triangle _ (G 0) _).trans ?_
      rw [dist_comm _ x]
      have at0 := inner 0 (by norm_num)
      simp only [score, move, mul_zero, R.base, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, zero_add] at at0
      linarith [mul_le_mul_of_nonneg_left hm he]
    refine ⟨base, fun z hz => ?_⟩
    rcases le_total ‖z‖ (1/2) with hz'|hz'
    · exact inner z hz'
    refine (dist_triangle _ (R.act (r*z) x) _).trans ?_
    unfold move score
    rw [(R.iso _).dist_eq]
    refine (add_le_add base (near z hz)).trans ?_
    have sq : (1/2)^2 ≤ ‖z‖^2 + ((m+1 : ℕ) : ℝ) * ‖t‖^2 :=
      le_add_of_le_of_nonneg (by gcongr) (by positivity)
    linarith [mul_le_mul_of_nonneg_left sq he]

end IsometricOrbit

end OAI.NumberTheory.Transcendence.Schanuel.Interpolation

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Interpolation.Dilation
section

/-!
# Dilation of a graded operator

A small degree-raising matrix is induced on a graded subquotient by a tensor product of a
unitary matrix and a shift. The intertwining relation passes to the exponential.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Interpolation

open Matrix Metric Filter Topology
open scoped Matrix.Norms.Frobenius
open scoped Kronecker

section

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

/-- Intertwining analytic exponentials. -/
theorem through_exp {X : Matrix α α ℂ} {Y : Matrix β β ℂ}
    {J : Matrix α β ℂ} (h : X * J = J * Y) :
    NormedSpace.exp X * J = J * NormedSpace.exp Y := by
  have pow (n : ℕ) : X^n * J = J * Y^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, pow_succ, Matrix.mul_assoc, h,
        ← Matrix.mul_assoc, ih, Matrix.mul_assoc]
  have cX : Continuous (fun A : Matrix α α ℂ => A * J) := by fun_prop
  have cY : Continuous (fun B : Matrix β β ℂ => J * B) := by fun_prop
  refine tendsto_nhds_unique ((cX.tendsto _).comp (MExp.hasSum X).tendsto_sum_nat)
    (((cY.tendsto _).comp (MExp.hasSum Y).tendsto_sum_nat).congr (fun n => ?_))
  simp only [Function.comp_apply, Matrix.mul_sum, Matrix.sum_mul,
    Matrix.smul_mul, Matrix.mul_smul, pow]

private theorem shrink {f : α → β} (hf : Function.Injective f)
    (U : Matrix β β ℂ) :
    ‖U.submatrix f f - 1‖ ≤ ‖U - 1‖ := by
  rw [Matrix.frobenius_norm_def, Matrix.frobenius_norm_def]
  apply Real.rpow_le_rpow (by positivity) _ (by positivity)
  have aux (w : β → ℝ) (hw : ∀ i, 0 ≤ w i) : (∑ i, w (f i)) ≤ ∑ i, w i := by
    rw [← Finset.sum_image hf.injOn]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => hw i)
  refine le_trans ?_ (aux _ (fun _ => by positivity))
  refine Finset.sum_le_sum fun i _ => le_trans ?_ (aux _ (fun _ => by positivity))
  simp only [Matrix.sub_apply, submatrix_apply, Matrix.one_apply, hf.eq_iff, le_refl]

end

variable {α : Type} {d : ℕ}

section

variable (g : α → Fin d)

/-- The middle slots: the tails of the α many strings. -/
abbrev Web := {p : (α × Fin d) // g p.1 ≤ p.2}

/-- Designated slot of letter i. -/
def spot (i : α) : Web g := ⟨(i, g i), le_rfl⟩

theorem spot_inj : Function.Injective (spot g) :=
  (show Function.LeftInverse (fun p => p.val.1) (spot g) from fun _ => rfl).injective

variable [Fintype α] [DecidableEq α]

/-- Coordinate inclusion Web → all. -/
def joined : Matrix (α × Fin d) (Web g) ℂ :=
  (1 : (Matrix (α × Fin d) (α × Fin d) ℂ)).submatrix id (↑)

/-- Coordinate projection Web → α. -/
def viewed : Matrix α (Web g) ℂ :=
  (1 : (Matrix (Web g) (Web g) ℂ)).submatrix (spot g) id

/-- The two intertwinings. -/
structure Laced (U : (Matrix (α × Fin d) (α × Fin d) ℂ)) (V : (Matrix (Web g) (Web g) ℂ)) (H : (Matrix α α ℂ)) : Prop where
  join : U * joined g = joined g * V
  view : H * viewed g = viewed g * V

/-- Restrict to Web, then project. -/
def Linked (U : (Matrix (α × Fin d) (α × Fin d) ℂ)) (H : (Matrix α α ℂ)) : Prop :=
  ∃ V, Laced g U V H

end

variable [Fintype α] [DecidableEq α] {g : α → Fin d}

theorem Linked.one : Linked g 1 1 := ⟨1, by constructor <;> simp⟩

variable {U U' : (Matrix (α × Fin d) (α × Fin d) ℂ)} {V : (Matrix (Web g) (Web g) ℂ)} {H H' : (Matrix α α ℂ)}

theorem Linked.mul (h : Linked g U H) (h' : Linked g U' H') :
    Linked g (U * U') (H * H') :=
  let ⟨V,h⟩ := h
  let ⟨V',h'⟩ := h'
  ⟨V * V', by rw [Matrix.mul_assoc,h'.join, ← Matrix.mul_assoc,h.join, Matrix.mul_assoc],
    by rw [Matrix.mul_assoc,h'.view, ← Matrix.mul_assoc,h.view, Matrix.mul_assoc]⟩

theorem Linked.smul (h : Linked g U H) (s : ℂ) : Linked g (s • U) (s • H) :=
  let ⟨V,h⟩ := h
  ⟨s • V, by rw [Matrix.smul_mul, h.join, Matrix.mul_smul],
    by rw [Matrix.smul_mul, h.view, Matrix.mul_smul]⟩

theorem Linked.exp (h : Linked g U H) :
    Linked g (NormedSpace.exp U) (NormedSpace.exp H) :=
  let ⟨_,h⟩ := h
  ⟨_, through_exp h.join, through_exp h.view⟩

theorem Laced.threads (h : Laced g U V H) :
    V = U.submatrix (↑) (↑) := by
  ext i j
  have z := congrFun (congrFun h.join i.val) j
  simpa [Matrix.mul_apply, joined, Matrix.one_apply, (Subtype.val_injective).eq_iff] using z.symm

theorem Laced.core (h : Laced g U V H) :
    H = V.submatrix (spot g) (spot g) := by
  ext i j
  have z := congrFun (congrFun h.view i) (spot g j)
  simpa [Matrix.mul_apply, viewed, Matrix.one_apply, (spot_inj g).eq_iff] using z

theorem Laced.smaller (h : Laced g U V H) : ‖V - 1‖ ≤ ‖U - 1‖ := by
  rw [h.threads]; exact shrink Subtype.val_injective _

theorem Linked.smaller (h : Linked g U H) : ‖H - 1‖ ≤ ‖U - 1‖ := by
  obtain ⟨V,h⟩ := h
  rw [h.core]
  exact (shrink (spot_inj g) V).trans h.smaller

private theorem links {S A : (Matrix α α ℂ)}
    (h : ShiftHomog (fun j => ((g j).val : ℤ)) (fun j => ((g j).val : ℤ)) 1 A)
    (e : ∀ i j, g j < g i → S i j = A i j) :
    Linked g (S ⊗ₖ stem d) A := by
  let U := S ⊗ₖ stem d
  have zero (r s : α × Fin d)
      (hrs : ((g s.1).val : ℤ) - s.2.val < ((g r.1).val : ℤ) - r.2.val) : U r s = 0 := by
    change S r.1 s.1 * stem d r.2 s.2 = _
    rw [stem_apply]
    split
    · rw [e _ _ (by omega), @h r.1 s.1 (by beta_reduce; omega), zero_mul]
    · exact mul_zero _
  let V : (Matrix (Web g) (Web g) ℂ) := U.submatrix (fun i : Web g => i.val) (↑)
  change Linked g U A
  refine ⟨V, ?_, ?_⟩
  · ext r j
    by_cases hr : g r.1 ≤ r.2
    · lift r to Web g using hr
      simp [joined, V, Matrix.mul_apply, Matrix.one_apply, Subtype.val_injective.eq_iff]
    · have ne (i : Web g) : r ≠ i.val := by rintro rfl; exact hr i.property
      have zu : U r j = 0 := zero _ _ (by have := j.property; omega)
      simp [joined, Matrix.mul_apply, Matrix.one_apply, ne, zu]
  · ext i j
    by_cases hj : j.val.2 = g j.val.1
    · obtain ⟨k,rfl⟩ : ∃ k, spot g k = j :=
        ⟨_, Subtype.ext (Prod.ext rfl hj.symm)⟩
      simp [viewed, V, Matrix.mul_apply, Matrix.one_apply, (spot_inj g).eq_iff]
      change A i k = S i k * stem d (g i) (g k)
      rw [stem_apply]
      split
      · rw [mul_one,e _ _ (by omega)]
      · rw [@h i k (by beta_reduce; omega), mul_zero]
    · have ne (k) : spot g k ≠ j := by rintro rfl; exact hj rfl
      have zu : U (spot g i) j = 0 := zero _ _ (by
        have := j.property
        dsimp [spot]
        omega)
      simp [viewed, V, Matrix.mul_apply, Matrix.one_apply, ne, zu]

def shiftOne (g : α → Fin d) (A : (Matrix α α ℂ)) : Prop :=
  ShiftHomog (fun j => ((g j).val : ℤ)) (fun j => ((g j).val : ℤ)) 1 A

/-- Dilation for shifts of sufficiently small norm. -/
theorem dilation (g : α → Fin d) :
    ∃ r : ℝ, 0 < r ∧ ∀ A : (Matrix α α ℂ), shiftOne g A → ‖A‖ ≤ r →
      ∃ S : (Matrix α α ℂ), ‖S - 1‖ ≤ 1 ∧ Phase S ∧ Linked g (S ⊗ₖ stem d) A := by
  obtain ⟨r,hr,h⟩ := nhds_basis_closedBall.mem_iff.mp (completion g)
  refine ⟨r,hr, fun A sh hA => ?_⟩
  obtain ⟨S,b,p,e⟩ := h (show A ∈ closedBall 0 r by simpa using hA)
  exact ⟨S,b,p,links sh e⟩

end OAI.NumberTheory.Transcendence.Schanuel.Interpolation
end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Interpolation.Paths
section

/-!
# Analytic steps along a horizontal disk

Mean-value identities control the change of frame, its discrepancy from the given frame on the
graded subquotient, and the remaining energy up to the boundary.
-/

section
noncomputable section

open OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.Interpolation

open Matrix Metric Filter Topology
open scoped Matrix.Norms.Frobenius
open scoped Kronecker
open MeasureTheory

variable {α : Type} [Fintype α] [DecidableEq α] {d : ℕ}

/-- Costed circle step. -/

def Bill (f : Circle → ℝ) (a : ℝ) : Prop :=
  Integrable f circleMeasure ∧ (∫ z, f z ∂circleMeasure) ≤ a

theorem Bill.const (a : ℝ) : Bill (fun _ => a) a := ⟨integrable_const _, by simp⟩

variable {f g : Circle → ℝ} {a b : ℝ}

theorem Bill.add (h : Bill f a) (h' : Bill g b) :
    Bill (fun z => f z + g z) (a+b) :=
  ⟨h.1.add h'.1, by rw [integral_add h.1 h'.1]; exact add_le_add h.2 h'.2⟩

theorem Bill.mul (h : Bill f a) (hb : 0 ≤ b) :
    Bill (fun z => b * f z) (b * a) :=
  ⟨h.1.const_mul _, by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left h.2 hb⟩

theorem Bill.weaken (h : Bill f a) (hab : a ≤ b) : Bill f b := ⟨h.1,h.2.trans hab⟩

private theorem risky {F : ℂ → (Matrix α α ℂ)} {B : ℝ}
    (h : DifferentiableOn ℂ F (closedBall (0 : ℂ) 1)) (hb : ∀ z : Circle, ‖F z - F 0‖ ≤ B) :
    Bill (fun z => ‖F z‖^2) (‖F 0‖^2 + B^2) := by
  have hc : Continuous (fun z : Circle => F z) :=
    h.continuousOn.comp_continuous (by fun_prop) (fun z => by simp)
  exact ⟨CAT.loop_integrable (hc.norm.pow 2), matrix_risk h hb⟩

theorem halfUnit {X : (Matrix α α ℂ)} (h : ‖X - 1‖ ≤ 1/2) : IsUnit X := by
  have h' : ‖1 - X‖ < 1 := by rw [norm_sub_rev]; exact h.trans_lt (by norm_num)
  rw [← sub_sub_cancel 1 X]
  exact (Units.oneSub _ h').isUnit

def up (X R : (Matrix α α ℂ)) (w : ℂ) : (Matrix α α ℂ) :=
  X * NormedSpace.exp (w • R)

@[simp] theorem up_zero (X R : (Matrix α α ℂ)) : up X R 0 = X := by simp [up]

private theorem up_diff (X R : (Matrix α α ℂ)) : Differentiable ℂ (up X R) := by
  unfold up
  fun_prop

private theorem up_der (X R : (Matrix α α ℂ)) : HasDerivAt (up X R) (X * R) 0 := by
  simpa using! (hasDerivAt_exp_smul_const R (0 : ℂ)).const_mul X

private theorem excursion (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ U : (Matrix (α × Fin d) (α × Fin d) ℂ), ‖U - 1‖ ≤ 1/4 →
      ∀ S : (Matrix α α ℂ), ‖S - 1‖ ≤ 1 →
      ∀ w : ℂ, ‖w‖ < 1 →
        ‖up U (S ⊗ₖ stem d) w - U‖ ≤ C * ‖w‖ := by
  have k : Continuous (fun S : (Matrix α α ℂ) => S ⊗ₖ stem d) := by
    apply continuous_matrix
    rintro ⟨i,j⟩ ⟨l,r⟩
    exact (continuous_id.matrix_elem i l).mul continuous_const
  let F (p : ((Matrix (α × Fin d) (α × Fin d) ℂ)) × ((Matrix α α ℂ)) × ℂ) :=
    up p.1 (p.2.1 ⊗ₖ stem d) p.2.2 - p.1
  have cf : Continuous F := by
    have kr := k.comp (continuous_fst.comp continuous_snd :
      Continuous (fun p : ((Matrix (α × Fin d) (α × Fin d) ℂ)) × ((Matrix α α ℂ)) × ℂ => p.2.1))
    exact (continuous_fst.mul
      (NormedSpace.exp_continuous.comp ((continuous_snd.comp continuous_snd).smul kr))).sub
      continuous_fst
  obtain ⟨B,hB⟩ := ((isCompact_closedBall 1 (1/4)).prod
    ((isCompact_closedBall 1 1).prod (isCompact_closedBall 0 1)))
    |>.exists_bound_of_continuousOn cf.continuousOn
  refine ⟨max 1 B, by positivity, fun U hU S hS w hw => ?_⟩
  let f := up U (S ⊗ₖ stem d)
  have maps : Set.MapsTo f (ball 0 1) (closedBall (f 0) (max 1 B)) := by
    intro w hw
    rw [mem_closedBall, dist_eq_norm, show f 0 = U by simp [f]]
    exact le_max_of_le_right (hB (U,S,w) ⟨by simpa [dist_eq_norm] using hU,
      by simpa [dist_eq_norm] using hS, ball_subset_closedBall hw⟩)
  simpa [dist_eq_norm, f] using!
    Complex.dist_le_div_mul_dist_of_mapsTo_ball (up_diff _ _).differentiableOn
      maps (show w ∈ ball 0 1 by simpa)

structure Route (p : α → Fin d) (ε : ℝ) (g : ℂ → (Matrix α α ℂ)) : Prop where
  pos : 0 < ε
  lim : ε ≤ 1/2
  near (z : ℂ) (hz : z ∈ (closedBall (0 : ℂ) 1)) : ‖g z - 1‖ ≤ ε
  horiz : Horizontal (fun i => ((p i).val : ℤ)) g

section

variable {p : α → Fin d} {ε : ℝ} {g : ℂ → (Matrix α α ℂ)}

open scoped Matrix.Norms.Operator in
private theorem Route.der_aux (h : Route p ε g) {z : ℂ} (hz : z ∈ (closedBall (0 : ℂ) 1)) :
    DifferentiableAt ℂ g z :=
  (h.horiz.hol z hz).differentiableAt

private theorem Route.der (h : Route p ε g) {z : ℂ} (hz : z ∈ (closedBall (0 : ℂ) 1)) :
    HasDerivAt g (deriv g z) z :=
  (h.der_aux hz).hasDerivAt

private theorem Route.diff (h : Route p ε g) : DifferentiableOn ℂ g (closedBall (0 : ℂ) 1) :=
  fun _ hz => (h.der hz).differentiableAt.differentiableWithinAt

end

private theorem tangent (p : α → Fin d) :
    ∃ c : ℝ, 0 < c ∧ ∀ {ε : ℝ} {g : ℂ → (Matrix α α ℂ)}, Route p ε g → ∀ z ∈ (Metric.closedBall (0 : ℂ) 1),
      ∃ (t : ℂ) (S A : (Matrix α α ℂ)),
        ‖t‖ ≤ ε⁻¹ ∧
        (‖t‖ * ‖deriv g z‖)^2 + ε^2 * ‖t‖^2 = c ∧
        g z * A = t • deriv g z ∧
        Phase S ∧ ‖S - 1‖ ≤ 1 ∧ ‖A‖ ≤ 1 ∧ Linked p (S ⊗ₖ stem d) A := by
  obtain ⟨r,hr,dilate⟩ := dilation p
  let k := min r 1 / 2
  have hk : 0 < k := by unfold k; positivity
  have hk' : k ≤ 1 := by unfold k; linarith [min_le_right r 1]
  refine ⟨k^2, by positivity, ?_⟩
  intro ε g h z hz
  have he := h.pos
  let v := deriv g z
  let m := Real.sqrt (‖v‖^2 + ε^2)
  have hm : 0 < m := by unfold m; positivity
  have hm2 : m^2 = ‖v‖^2 + ε^2 := Real.sq_sqrt (by positivity)
  have hmε : ε ≤ m := le_of_sq_le_sq (by rw [hm2]; linarith [sq_nonneg ‖v‖]) hm.le
  let t : ℂ := (k/m : ℝ)
  have ht : ‖t‖ = k/m := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  let G := g z
  have hG : ‖G - 1‖ ≤ 1/2 := (h.near z hz).trans h.lim
  let A := t • (G⁻¹ * v)
  have tan : G * A = t • v := by
    unfold A
    rw [Matrix.mul_smul, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (halfUnit hG)), one_mul]
  have small : ‖A‖ ≤ min r 1 := by
    have gA : ‖G * A‖ ≤ k := by
      rw [tan,norm_smul,ht]
      have hv : ‖v‖ ≤ m := le_of_sq_le_sq (by rw [hm2]; linarith [sq_nonneg ε]) hm.le
      calc
        _ ≤ k/m * m := by gcongr
        _ = k := div_mul_cancel₀ _ hm.ne'
    have gap : ‖G * A - A‖ ≤ (1/2) * ‖A‖ := by
      simpa [sub_mul] using (norm_mul_le (G - 1) A).trans
        (mul_le_mul_of_nonneg_right hG (norm_nonneg _))
    rw [norm_sub_rev] at gap
    unfold k at gA
    linarith [norm_sub_norm_le A (G*A)]
  obtain ⟨S,hS,phase,l⟩ := dilate A ((h.horiz.step z hz).smul t) (le_min_iff.mp small).1
  refine ⟨t,S,A,?_,?_,tan,phase,hS,(le_min_iff.mp small).2,l⟩
  · rw [ht, ← one_div]
    gcongr
  · change (_ * ‖v‖)^2 + _ = _
    calc
      _ = ‖t‖^2 * m^2 := by rw [hm2]; ring
      _ = _ := by rw [← mul_pow, ht, div_mul_cancel₀ _ hm.ne']

def reserve (ε : ℝ) (g : ℂ → (Matrix α α ℂ)) (z : ℂ) : ℝ :=
  (ε^2 - ‖g z - 1‖^2) + ε^2 * (1 - ‖z‖^2)

section

variable {p : α → Fin d} {ε : ℝ} {g : ℂ → (Matrix α α ℂ)}

theorem Route.reserve_nonneg (h : Route p ε g) {z : ℂ} (hz : z ∈ (Metric.closedBall (0 : ℂ) 1)) :
    0 ≤ reserve ε g z := by
  refine add_nonneg (sub_nonneg.mpr (by gcongr; exact h.near z hz))
    (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr ?_))
  exact pow_le_one₀ (norm_nonneg z) (by simpa using hz)

theorem reserve_le (z : ℂ) : reserve ε g z ≤ 2 * ε^2 := by
  unfold reserve
  linarith [sq_nonneg ‖g z - 1‖, mul_nonneg (sq_nonneg ε) (sq_nonneg ‖z‖)]

private theorem Route.der_step (h : Route p ε g) {z : ℂ} (hz : z ∈ (Metric.closedBall (0 : ℂ) 1)) (t : ℂ) :
    HasDerivAt (fun w => g (z + t * w)) (t • deriv g z) 0 := by
  exact (h.der hz).scomp_of_eq 0
    (by simpa using ((hasDerivAt_id' 0).const_mul t).const_add z)
    (by simp)

private theorem gain (h : Route p ε g) {z w : ℂ} (hz : z ∈ (Metric.closedBall (0 : ℂ) 1))
    (hm : Set.MapsTo (fun v => z + w * v) (Metric.closedBall (0 : ℂ) 1) (Metric.closedBall (0 : ℂ) 1)) :
    Bill (fun v => reserve ε g (z + w * v))
      (reserve ε g z - ((‖w‖ * ‖deriv g z‖)^2 + ε^2 * ‖w‖^2)) := by
  let F := fun v => g (z + w * v) - 1
  have dF : DifferentiableOn ℂ F (Metric.closedBall (0 : ℂ) 1) :=
    (h.diff.comp (by fun_prop) hm).sub_const _
  have iF : Integrable (fun v : Circle => ‖F v‖^2) circleMeasure :=
    CAT.loop_integrable
      ((dF.continuousOn.comp_continuous (by fun_prop) (fun v => by simp)).norm.pow 2)
  have iW : Integrable (fun v : Circle => ‖z + w * (v : ℂ)‖^2) circleMeasure :=
    CAT.loop_integrable (by fun_prop)
  have step := matrix_growth dF
  have der : deriv F 0 = w • deriv g z := ((h.der_step hz w).sub_const 1).deriv
  rw [der, norm_smul, show F 0 = g z - 1 by simp [F]] at step
  have i₁ := (integrable_const (ε^2)).sub' iF
  have i₂ := ((integrable_const 1).sub' iW).const_mul (ε^2)
  refine ⟨i₁.add i₂, ?_⟩
  unfold reserve
  erw [integral_add i₁ i₂, integral_const_mul, integral_sub (integrable_const _) iF,
    integral_sub (integrable_const _) iW, orbit_second]
  simp only [integral_const, probReal_univ, one_smul]
  linarith

end

/-- Feasible walk state. -/
structure Safe (p : α → Fin d) (z : ℂ) (U : (Matrix (α × Fin d) (α × Fin d) ℂ)) (H : (Matrix α α ℂ)) : Prop where
  param : z ∈ (Metric.closedBall (0 : ℂ) 1)
  half : ‖U - 1‖ ≤ 1/2
  link : Linked p U H

theorem Safe.root {p : α → Fin d} {z : ℂ} (hz : z ∈ (Metric.closedBall (0 : ℂ) 1)) : Safe p z 1 1 :=
  ⟨hz, by simp, Linked.one⟩

/-- The walk can make progress from any interior safe state, at mesh δ. -/

def Turns (p : α → Fin d) (g : ℂ → (Matrix α α ℂ)) (C c ε s δ : ℝ) : Prop :=
  ∀ z U H, Safe p z U H →
    ‖U - 1‖ ≤ 1/4 →
    ‖H - g z‖ ≤ s →
    ‖z‖ ≤ 1 - s →
    ∃ (q : ℂ) (S : (Matrix α α ℂ)) (h : Circle → (Matrix α α ℂ)),
      let u := fun v : Circle => up U (S ⊗ₖ stem d) ((δ : ℂ) * v)
      let y := fun v : Circle => z + q * v
      Phase S ∧ Set.MapsTo (fun v => z + q * v) (Metric.closedBall (0 : ℂ) 1) (Metric.closedBall (0 : ℂ) 1) ∧
      (∀ v, Safe p (y v) (u v) (h v)) ∧
      Bill (fun v => ‖u v - 1‖^2) (‖U - 1‖^2 + (C * δ)^2) ∧
      Bill (fun v => ‖h v - g (y v)‖^2) (‖H - g z‖^2 + (2*s*δ)^2) ∧
      Bill (fun v => reserve ε g (y v)) (reserve ε g z - c*δ^2)

private theorem diffUp (U R : (Matrix α α ℂ)) (δ : ℝ) :
    DifferentiableOn ℂ (fun v => up U R ((δ : ℂ)*v)) (Metric.closedBall (0 : ℂ) 1) := by
  have dv : DifferentiableOn ℂ (fun v => (δ : ℂ)*v) (Metric.closedBall (0 : ℂ) 1) := by fun_prop
  have hu := (up_diff U R).comp_differentiableOn dv
  exact hu

theorem walk (p : α → Fin d) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ {ε s g}, Route p ε g → 0 < s →
        ∀ᶠ δ in 𝓝[>] (0 : ℝ), Turns p g C c ε s δ := by
  obtain ⟨C,hC,e⟩ := excursion (α := α) d
  obtain ⟨c,hc,tan⟩ := tangent p
  refine ⟨C,c,hC,hc, ?_⟩
  intro ε s g hg hs
  have he := hg.pos
  obtain ⟨r,hr,r1,rC,rε⟩ :
      ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ C * r ≤ 1/4 ∧ ε⁻¹ * r ≤ s := by
    refine ⟨min 1 (min ((1/4) / C) (ε*s)), by positivity, min_le_left .., ?_, ?_⟩
    · rw [mul_comm, ← le_div_iff₀ hC]
      exact min_le_of_right_le (min_le_left ..)
    · rw [inv_mul_le_iff₀ he]
      exact min_le_of_right_le (min_le_right ..)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hr),
    (small_steps ((Matrix α α ℂ)) 1 hr hs).filter_mono nhdsWithin_le_nhds] with δ hδ hδ' sm
  change 0 < δ at hδ
  change δ < r at hδ'
  intro z U H safe hU hgap hz
  obtain ⟨t,S,A,ht,t2,tg,phase,hS,hA,l⟩ := tan hg z safe.param
  let u := up U (S ⊗ₖ stem d)
  let h := up H A
  have step (w : ℂ) (hw : ‖w‖ < r) :
      ‖u w - U‖ ≤ C * ‖w‖ :=
    e U hU S hS w (hw.trans_le r1)
  have safe' (w : ℂ) (hw : ‖w‖ < r) :
      Safe p (z + t*w) (u w) (h w) := by
    refine ⟨?_, ?_, safe.link.mul (l.smul w).exp⟩
    · rw [mem_closedBall_zero_iff]
      have : ‖t*w‖ ≤ s := by
        rw [norm_mul]
        exact le_trans (by gcongr) rε
      linarith [norm_add_le z (t*w)]
    · have : ‖u w - U‖ ≤ 1/4 :=
        (step w hw).trans ((mul_le_mul_of_nonneg_left hw.le hC.le).trans rC)
      exact (norm_sub_le_norm_sub_add_norm_sub _ U _).trans (by linarith)
  have hw (v : Circle) : ‖(δ : ℂ) * v‖ = δ := by simp [abs_of_pos hδ]
  let q := t * (δ : ℂ)
  have map : Set.MapsTo (fun v => z + q * v) (Metric.closedBall (0 : ℂ) 1) (Metric.closedBall (0 : ℂ) 1) := by
    intro v hv
    dsimp [q]
    rw [mul_assoc]
    refine (safe' _ ?_).param
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hδ.le]
    exact (mul_le_of_le_one_right hδ.le (by simpa using hv)).trans_lt hδ'
  refine ⟨q, S, fun v => h ((δ : ℂ)*v), phase, map, fun v => ?_, ?_, ?_, ?_⟩
  · simpa only [q,mul_assoc] using safe' _ ((hw v).trans_lt hδ')
  · let X := fun v : ℂ => u ((δ : ℂ)*v) - 1
    have dX : DifferentiableOn ℂ X (Metric.closedBall (0 : ℂ) 1) :=
      (diffUp U (S ⊗ₖ stem d) δ).sub_const _
    rw [← show X 0 = U - 1 by simp [X,u]]
    refine risky (F := X) dX (fun v => ?_)
    simpa [X,u, abs_of_pos hδ] using! step _ ((hw v).trans_lt hδ')
  · let X := fun v : ℂ => h ((δ : ℂ)*v) - g (z + q*v)
    have dX : DifferentiableOn ℂ X (Metric.closedBall (0 : ℂ) 1) :=
      (diffUp H A δ).sub (hg.diff.comp (by fun_prop) map)
    rw [← show X 0 = H - g z by simp [X,h]]
    refine risky (F := X) dX (fun v => ?_)
    let W := fun w : ℂ => h w - g (z + t*w)
    have dW : DifferentiableOn ℂ W (ball 0 r) :=
      (up_diff _ _).differentiableOn.sub (hg.diff.comp (by fun_prop)
        (fun _ hr => (safe' _ (by simpa using hr)).param))
    have d0 : deriv W 0 = (H - g z) * A := by
      rw [sub_mul, tg]
      exact ((up_der H A).sub (hg.der_step safe.param t)).deriv
    have dn : ‖deriv W 0‖ ≤ s := by
      rw [d0]
      exact (norm_mul_le ..).trans ((mul_le_of_le_one_right (norm_nonneg _) hA).trans hgap)
    have bound (w : ℂ) (hr : w ∈ ball 0 r) : ‖W w‖ ≤ 1 := by
      have sf := safe' w (by simpa using hr)
      have a := sf.link.smaller.trans sf.half
      have b := (hg.near _ sf.param).trans hg.lim
      rw [norm_sub_rev] at b
      exact (norm_sub_le_norm_sub_add_norm_sub _ 1 _).trans (by linarith)
    have st := sm W dW bound _ (hw v)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (show ‖deriv W 0‖ + s ≤ 2*s by linarith) hδ.le)
    simpa [X, W, q, mul_assoc] using! st
  · rw [← t2]
    apply (gain hg safe.param map).weaken
    simp only [q,norm_mul,Complex.norm_real,Real.norm_of_nonneg hδ.le]
    exact le_of_eq (by ring)

end OAI.NumberTheory.Transcendence.Schanuel.Interpolation

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Interpolation.Barrier
section

/-!
# A barrier estimate for moving frames

A submean inequality along simultaneous analytic steps transfers a boundary estimate to the
center of the disk when the frame stays sufficiently close to the identity.
-/

section
noncomputable section

open OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.Interpolation

open Matrix Metric Filter Topology
open scoped Matrix.Norms.Frobenius
open scoped Kronecker
open MeasureTheory

variable {α : Type} [Fintype α] [DecidableEq α] {d : ℕ}

/-- Abstract inputs for the Interpolation estimate. -/
structure Toll (p : α → Fin d) (g : ℂ → (Matrix α α ℂ)) (s B η : ℝ)
    (N : ℕ) (δ : ℝ) (e : ℕ → ℂ → (Matrix (α × Fin d) (α × Fin d) ℂ) → ℝ) : Prop where
  crude {n z U H} : n ≤ N → Safe p z U H → e n z U ≤ η + B
  edge {n z U H} : n ≤ N → Safe p z U H →
    1 - s ≤ ‖z‖ → ‖H - g z‖ ≤ s → e n z U ≤ η
  step {z U H} (safe : Safe p z U H)
    {q : ℂ} (map : Set.MapsTo (fun v => z + q * v) (closedBall (0 : ℂ) 1) (closedBall (0 : ℂ) 1))
    {S : (Matrix α α ℂ)} (phase : Phase S) (n : ℕ) :
    let fee := fun v : Circle =>
      e n (z + q * v) (up U (S ⊗ₖ stem d) ((δ : ℂ) * v))
    Integrable fee circleMeasure ∧
    e (n+1) z U ≤ ∫ v, fee v ∂circleMeasure

variable {p : α → Fin d} {g : ℂ → (Matrix α α ℂ)}
  {s B η C c ε : ℝ} {N : ℕ} {δ : ℝ}
  {e : ℕ → ℂ → (Matrix (α × Fin d) (α × Fin d) ℂ) → ℝ}

private theorem barrier_aux (h : Turns p g C c ε s δ)
    (hg : Route p ε g) (hc : 0 < c) (hs : 0 < s) (hB : 0 ≤ B)
    (budget : N * δ^2 = ε) (toll : Toll p g s B η N δ e)
    {z : ℂ} (hz : z ∈ (closedBall (0 : ℂ) 1)) (center : g z = 1) :
    e N z 1 ≤ η + B * (2 * ((16*C^2+5) / c) * ε) := by
  let L := (16*C^2+5) / c
  have hL : 0 < L := by unfold L; positivity
  have he := hg.pos
  let time := fun n : ℕ => 1 - n * δ^2 / ε
  let score := fun n z (U : (Matrix (α × Fin d) (α × Fin d) ℂ)) H =>
    time n + 16 * ‖U - 1‖^2 + (s^2)⁻¹ * ‖H - g z‖^2 + (L / ε) * reserve ε g z
  have bound (n : ℕ) (hn : n ≤ N) (z : ℂ) (U H) (safe : Safe p z U H) :
      e n z U ≤ η + B * score n z U H := by
    induction n generalizing z U H with
    | zero =>
      refine (toll.crude hn safe).trans (add_le_add le_rfl ?_)
      apply le_mul_of_one_le_right hB
      have hres := hg.reserve_nonneg safe.param
      simp [score,time, add_assoc]
      positivity
    | succ n ih =>
      by_cases hi : 1 ≤ score (n+1) z U H
      · exact (toll.crude hn safe).trans
          (add_le_add le_rfl (le_mul_of_one_le_right hB hi))
      have a0 : 0 ≤ time (n+1) := by
        refine sub_nonneg.mpr ((div_le_one he).mpr (le_trans ?_ budget.le))
        gcongr
      have a1 : 0 ≤ 16 * ‖U - 1‖^2 := by positivity
      have a2 : 0 ≤ (s^2)⁻¹ * ‖H - g z‖^2 := by positivity
      have a3 := mul_nonneg (div_nonneg hL.le he.le) (hg.reserve_nonneg safe.param)
      unfold score at hi
      have qtr : ‖U - 1‖ ≤ 1/4 :=
        le_of_sq_le_sq (by linarith) (by norm_num)
      have close : ‖H - g z‖ ≤ s := by
        apply le_of_sq_le_sq _ hs.le
        rw [← mul_one (s^2), ← inv_mul_le_iff₀ (sq_pos_of_pos hs)]
        linarith
      rcases le_total (1 - s) ‖z‖ with edge|room
      · exact (toll.edge hn safe edge close).trans
          (le_add_of_nonneg_right (mul_nonneg hB (by unfold score; linarith)))
      obtain ⟨q,S,m,phase,map,safe',risk,matchCost,progress⟩ :=
        h z U H safe qtr close room
      let u := fun v : Circle => up U (S ⊗ₖ stem d) ((δ : ℂ)*v)
      let y := fun v : Circle => z + q * v
      have step : Bill (fun v => score n (y v) (u v) (m v)) (score (n+1) z U H) := by
        have loss : δ^2/ε + 16 * (C*δ)^2 + 4*δ^2 ≤ (L/ε) * (c*δ^2) := by
          calc
            _ = ((16*C^2+4) * ε + 1) / ε * δ^2 := by field_simp; ring
            _ ≤ ((16*C^2+4) * 1 + 1) / ε * δ^2 := by
              gcongr
              exact hg.lim.trans (by norm_num)
            _ = _ := by unfold L; field_simp; ring
        refine (((Bill.const _).add (risk.mul (by norm_num : (0:ℝ) ≤ 16))).add
          (matchCost.mul (by positivity : 0 ≤ (s^2)⁻¹)) |>.add
          (progress.mul (by positivity : 0 ≤ L/ε))).weaken ?_
        have mcost : (s^2)⁻¹ * (2*s*δ)^2 = 4*δ^2 := by field_simp; ring
        unfold score time
        push_cast
        simp only [div_eq_mul_inv] at loss ⊢
        linarith only [loss, mcost]
      obtain ⟨i,sub⟩ := toll.step safe map phase n
      have r := (Bill.const η).add (step.mul hB)
      exact le_trans sub ((integral_mono i r.1 (fun v =>
        ih (by omega) _ _ _ (safe' v))).trans r.2)
  refine (bound N le_rfl z 1 1 (Safe.root hz)).trans ?_
  have fin : time N = 0 := by simp [time,budget,he.ne']
  gcongr
  simp [score, fin, center]
  refine (mul_le_mul_of_nonneg_left (reserve_le _) (show 0 ≤ L/ε by positivity)).trans ?_
  change _ ≤ 2 * L * ε
  exact le_of_eq (by field_simp)

/-- DiskExit estimate. Take N kinetic turns, total energy budget ε.
Start at any z with g(z)=1. The initial toll is small. -/
theorem barrier (p : α → Fin d) :
    ∃ K : ℝ, 0 < K ∧
      ∀ {ε s g}, Route p ε g → 0 < s →
      ∃ (N : ℕ) (δ : ℝ), 0 < δ ∧ N * δ^2 = ε ∧
        ∀ {B η e}, 0 ≤ B → Toll p g s B η N δ e →
          ∀ z ∈ (closedBall (0 : ℂ) 1), g z = 1 →
            e N z 1 ≤ η + B * (K * ε) := by
  obtain ⟨C,c,_,hc,w⟩ := walk p
  refine ⟨2 * ((16*C^2+5) / c), by positivity, ?_⟩
  intro ε s g hg hs
  have he := hg.pos
  let mesh := fun n : ℕ => Real.sqrt (ε / n)
  have pos : ∀ᶠ n in atTop, 0 < mesh n := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    unfold mesh
    positivity
  have small : Tendsto mesh atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, pos⟩
    simpa only [Real.sqrt_zero] using
      (tendsto_const_nhds.div_atTop (a := ε) tendsto_natCast_atTop_atTop).sqrt
  obtain ⟨n,hn,tw⟩ := ((eventually_gt_atTop 0).and
    (small.eventually (w hg hs))).exists
  have eqn : n * mesh n ^ 2 = ε := by
    unfold mesh
    rw [Real.sq_sqrt (by positivity)]
    field_simp
  refine ⟨n,mesh n,by unfold mesh; positivity,eqn, ?_⟩
  intro B η e hB t z hz hz'
  exact barrier_aux tw hg hc hs hB eqn t hz hz'

end OAI.NumberTheory.Transcendence.Schanuel.Interpolation

end
end
end
