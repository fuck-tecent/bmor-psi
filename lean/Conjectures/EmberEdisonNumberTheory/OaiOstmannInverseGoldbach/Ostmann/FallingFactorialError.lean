import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.CyclicSumsetCover
import Mathlib.Data.Nat.ModEq
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.DiagonalTransfer
import Mathlib.Tactic
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SparseCoverageContradiction
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.HermitianEigenvector
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Algebra.Order.Field.GeomSum
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.WeightedQuadraticCorrelation
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Finset.Interval
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Int.Cast.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Conjectures.EmberEdisonNumberTheory.OaiOstmannFiniteSummands.Ostmann.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.FiniteLaplaceDensity
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Preliminaries/IntegerSumsetCover.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators


theorem integer_interval_sum_cover (A : Finset ℕ) (s r n : ℕ)
    (hs : 0 < s) (h0 : 0 ∈ A) (hend : s ∈ A)
    (hbound : ∀ a ∈ A, a ≤ s) (hrn : r ≤ n)
    (hcover : ∀ x : ZMod s, ∃ f : Fin r → ℕ,
      (∀ i, f i ∈ A) ∧ ∑ i, (f i : ZMod s) = x)
    (t : ℕ) (hlo : r * s ≤ t) (hhi : t ≤ (n - r) * s) :
    ∃ w : List ℕ, w.length = n ∧ (∀ a ∈ w, a ∈ A) ∧ w.sum = t := by
  obtain ⟨f, hf, hft⟩ := hcover (t : ZMod s)
  let b := ∑ i, f i
  have hb : b ≤ r * s := by
    calc
      b ≤ ∑ _i : Fin r, s := Finset.sum_le_sum (fun i _ => hbound _ (hf i))
      _ = r * s := by simp
  have hbt : b ≤ t := hb.trans hlo
  have hcast : ((t - b : ℕ) : ZMod s) = 0 := by
    rw [Nat.cast_sub hbt]
    have hbcast : (b : ZMod s) = (t : ZMod s) := by
      simpa only [b, Nat.cast_sum] using hft
    rw [hbcast, sub_self]
  obtain ⟨k, hk⟩ := (ZMod.natCast_eq_zero_iff (t - b) s).mp hcast
  have heq : b + k * s = t := by
    rw [Nat.mul_comm s k] at hk
    omega
  have hkbound : k ≤ n - r := by nlinarith
  let w := List.ofFn f ++ List.replicate k s ++ List.replicate (n - r - k) 0
  refine ⟨w, ?_, ?_, ?_⟩
  · simp only [w, List.length_append, List.length_ofFn, List.length_replicate]
    omega
  · intro a ha
    simp only [w, List.mem_append, List.mem_ofFn, List.mem_replicate] at ha
    rcases ha with (⟨i, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩
    · exact hf i
    · exact hend
    · exact h0
  · simpa [w, List.sum_append, List.sum_replicate, List.sum_ofFn, b] using heq


theorem lift_cyclic_sum_cover (A : Finset ℕ) (s r : ℕ)
    (hcover : ∀ x : ZMod s, ∃ f : Fin r → ZMod s,
      (∀ i, f i ∈ A.image (fun a : ℕ => (a : ZMod s))) ∧ ∑ i, f i = x) :
    ∀ x : ZMod s, ∃ f : Fin r → ℕ,
      (∀ i, f i ∈ A) ∧ ∑ i, (f i : ZMod s) = x := by
  classical
  intro x
  obtain ⟨f, hf, hsum⟩ := hcover x
  have hex : ∀ i, ∃ a ∈ A, (a : ZMod s) = f i := fun i => Finset.mem_image.mp (hf i)
  choose a ha he using hex
  exact ⟨a, ha, by simpa only [he] using hsum⟩

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Preliminaries/DivisibleResidueCount.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

theorem divisible_residue_class_count (lo hi L r a : ℕ)
    (hlo : lo ≤ hi) (hL : 0 < L) (hr : 0 < r) (hcop : L.Coprime r) :
    (((Finset.Ioc lo hi).filter (fun n => Nat.ModEq L n a ∧ r ∣ n)).card : ℝ) ≤
      ((hi : ℝ) - lo) / (L * r) + 1 := by
  classical
  let T := (Finset.Ioc lo hi).filter (fun n => Nat.ModEq L n a ∧ r ∣ n)
  change (T.card : ℝ) ≤ _
  by_cases hT : T.Nonempty
  · obtain ⟨x, hx⟩ := hT
    have hx' := (Finset.mem_filter.mp hx).2
    have hsub : T ⊆ (Finset.Ioc lo hi).filter (fun n => Nat.ModEq (L * r) n x) := by
      intro n hn
      obtain ⟨hnI, hnL, hnr⟩ := Finset.mem_filter.mp hn
      refine Finset.mem_filter.mpr ⟨hnI, ?_⟩
      apply (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp
      exact ⟨hnL.trans hx'.1.symm,
        (Nat.modEq_zero_iff_dvd.mpr hnr).trans (Nat.modEq_zero_iff_dvd.mpr hx'.2).symm⟩
    have hcard : (T.card : ℝ) ≤
        (((Finset.Ioc lo hi).filter (fun n => Nat.ModEq (L * r) n x)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    have hh := (abs_le.mp (integer_interval_residue_error lo hi (L * r) x hlo (Nat.mul_pos hL hr))).2
    push_cast at hh
    linarith
  · have he : T = ∅ := Finset.not_nonempty_iff_eq_empty.mp hT
    rw [he, Finset.card_empty, Nat.cast_zero]
    have hwidth : (0 : ℝ) ≤ (hi : ℝ) - lo := sub_nonneg.mpr (Nat.cast_le.mpr hlo)
    positivity

theorem dyadic_divisible_residue_class_count (N L r a : ℕ)
    (hL : 0 < L) (hr : 0 < r) (hcop : L.Coprime r) (hsize : L * r ≤ N) :
    (((Finset.Ioc N (2 * N)).filter (fun n => Nat.ModEq L n a ∧ r ∣ n)).card : ℝ) ≤
      2 * (N : ℝ) / (L * r) := by
  have hb := divisible_residue_class_count N (2 * N) L r a (by omega) hL hr hcop
  have hden : (0 : ℝ) < L * r := by positivity
  have hs : (L : ℝ) * r ≤ N := by exact_mod_cast hsize
  have hone : (1 : ℝ) ≤ (N : ℝ) / (L * r) := (one_le_div hden).mpr hs
  push_cast at hb
  ring_nf at hb hone ⊢
  linarith


theorem half_kernel_modulus_le (L N r : ℕ) (hN : 2 * L ^ 2 ≤ N) (hr : r ^ 2 ≤ 2 * N) :
    L * r ≤ N := by
  have hs : (L * r) ^ 2 ≤ N ^ 2 := by
    calc
      _ = L ^ 2 * r ^ 2 := mul_pow _ _ _
      _ ≤ L ^ 2 * (2 * N) := Nat.mul_le_mul_left _ hr
      _ = (2 * L ^ 2) * N := by ring
      _ ≤ N * N := Nat.mul_le_mul_right _ hN
      _ = _ := (pow_two N).symm
  exact le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (Nat.zero_le N) hs

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Preliminaries/SymmetricBlockEnergy.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann


theorem symmetric_block_energy (s d r x y : ℝ) (hs : 0 ≤ s) (hd : 0 ≤ d)
    (hgap : d + 1 / 20 ≤ s) :
    (s * x + r * y) ^ 2 + (r * x + d * y) ^ 2 ≤
      (s + 20 * r ^ 2) ^ 2 * (x ^ 2 + y ^ 2) := by
  let M := s + 20 * r ^ 2
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hrow1 : (s * x + r * y) ^ 2 ≤ M * (s * x ^ 2 + y ^ 2 / 20) := by
    have he : M * (s * x ^ 2 + y ^ 2 / 20) - (s * x + r * y) ^ 2 =
        s / 20 * (20 * r * x - y) ^ 2 := by dsimp [M]; ring
    have hn : 0 ≤ s / 20 * (20 * r * x - y) ^ 2 := mul_nonneg (by positivity) (sq_nonneg _)
    linarith
  have hrow2 : (r * x + d * y) ^ 2 ≤
      (d + 1 / 20) * (20 * r ^ 2 * x ^ 2 + d * y ^ 2) := by
    have he : (d + 1 / 20) * (20 * r ^ 2 * x ^ 2 + d * y ^ 2) -
        (r * x + d * y) ^ 2 = d / 20 * (20 * r * x - y) ^ 2 := by ring
    have hn : 0 ≤ d / 20 * (20 * r * x - y) ^ 2 := mul_nonneg (by positivity) (sq_nonneg _)
    linarith
  have hrow2' : (r * x + d * y) ^ 2 ≤ M * (20 * r ^ 2 * x ^ 2 + d * y ^ 2) :=
    hrow2.trans (mul_le_mul_of_nonneg_right (by change d + 1 / 20 ≤ s + 20 * r ^ 2; nlinarith [sq_nonneg r])
      (by positivity))
  have hfinal : M * (s * x ^ 2 + y ^ 2 / 20) +
      M * (20 * r ^ 2 * x ^ 2 + d * y ^ 2) ≤ M ^ 2 * (x ^ 2 + y ^ 2) := by
    have hy := mul_le_mul_of_nonneg_right (hgap.trans (by change s ≤ s + 20 * r ^ 2; nlinarith [sq_nonneg r]))
      (sq_nonneg y)
    have hh := mul_le_mul_of_nonneg_left hy hM
    dsimp [M] at *
    nlinarith only [hh]
  exact (add_le_add hrow1 hrow2').trans hfinal

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Preliminaries/CosecantMatrix.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Matrix
open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def imaginaryKernelMatrix (h : ι → ι → ℝ) : Matrix ι ι ℂ :=
  Matrix.of (fun s t => Complex.I * (h s t : ℂ))

omit [Fintype ι] [DecidableEq ι] in
 theorem imaginaryKernelMatrix_hermitian (h : ι → ι → ℝ)
    (hskew : ∀ s t, h s t = -h t s) : (imaginaryKernelMatrix h).IsHermitian := by
  ext s t
  simp only [imaginaryKernelMatrix, conjTranspose_apply, Matrix.of_apply, map_mul, Complex.star_def,
    Complex.conj_I, Complex.conj_ofReal]
  rw [hskew t s]
  push_cast
  ring

 theorem imaginaryKernelMatrix_square_entry (h k : ι → ι → ℝ)
    (hdiag : ∀ i, h i i = 0) (kdiag : ∀ i, k i i = 0)
    (hskew : ∀ i j, h i j = -h j i) (kskew : ∀ i j, k i j = -k j i)
    (htriple : ∀ r s t, r ≠ s → r ≠ t → s ≠ t →
      h r s * h r t = h s t * (k r s - k r t)) (s t : ι) :
    (imaginaryKernelMatrix h * imaginaryKernelMatrix h) s t =
      (if s = t then ((∑ r, h r s ^ 2 : ℝ) : ℂ) else 0) +
        (h s t : ℂ) * ((∑ r, k r s : ℝ) - ∑ r, k r t) +
          2 * (h s t : ℂ) * (k s t : ℂ) := by
  have he (r : ι) : imaginaryKernelMatrix h s r * imaginaryKernelMatrix h r t =
      ((h r s * h r t : ℝ) : ℂ) := by
    dsimp [imaginaryKernelMatrix]
    rw [hskew s r]
    push_cast
    calc
      _ = -(Complex.I * Complex.I) * ((h r s : ℂ) * (h r t : ℂ)) := by ring
      _ = _ := by rw [Complex.I_mul_I]; ring
  rw [Matrix.mul_apply]
  simp_rw [he]
  rw [← Complex.ofReal_sum, skew_kernel_square_entry h k hdiag kdiag kskew htriple]
  push_cast
  by_cases hst : s = t <;> simp [hst]

 theorem imaginaryKernelMatrix_square (h k : ι → ι → ℝ)
    (hdiag : ∀ i, h i i = 0) (kdiag : ∀ i, k i i = 0)
    (hskew : ∀ i j, h i j = -h j i) (kskew : ∀ i j, k i j = -k j i)
    (htriple : ∀ r s t, r ≠ s → r ≠ t → s ≠ t →
      h r s * h r t = h s t * (k r s - k r t)) :
    let A : Matrix ι ι ℂ := imaginaryKernelMatrix h
    let D : Matrix ι ι ℂ := Matrix.diagonal (fun s => ((∑ r, k r s : ℝ) : ℂ))
    A * A = Matrix.diagonal (fun s => ((∑ r, h r s ^ 2 : ℝ) : ℂ)) -
      (Complex.I • (D * A - A * D) : Matrix ι ι ℂ) +
        (2 : ℂ) • Matrix.of (fun s t => ((h s t * k s t : ℝ) : ℂ)) := by
  dsimp only
  ext s t
  rw [imaginaryKernelMatrix_square_entry h k hdiag kdiag hskew kskew htriple]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.diagonal_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
    imaginaryKernelMatrix, Matrix.of_apply]
  simp only [Complex.ofReal_sum, Complex.ofReal_pow, Complex.ofReal_mul,
    ]
  ring_nf
  simp only [Complex.I_sq]
  ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Preliminaries/FiniteRelativeProductError.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped BigOperators

theorem finite_relative_product_error {ι : Type*} (S : Finset ι)
    (f g : ι → ℂ) (B K : ι → ℝ)
    (hB : ∀ i ∈ S, 0 ≤ B i) (hK : ∀ i ∈ S, 0 ≤ K i)
    (hf : ∀ i ∈ S, ‖f i‖ ≤ B i) (hg : ∀ i ∈ S, ‖g i‖ ≤ B i)
    (hdiff : ∀ i ∈ S, ‖f i - g i‖ ≤ K i * B i) :
    ‖(∏ i ∈ S, f i) - ∏ i ∈ S, g i‖ ≤
      (∑ i ∈ S, K i) * ∏ i ∈ S, B i := by
  classical
  revert hB hK hf hg hdiff
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    intro hB hK hf hg hdiff
    have hs (j : ι) (hj : j ∈ S) : j ∈ insert i S := Finset.mem_insert_of_mem hj
    have herr := ih (fun j hj => hB j (hs j hj)) (fun j hj => hK j (hs j hj))
      (fun j hj => hf j (hs j hj)) (fun j hj => hg j (hs j hj))
      (fun j hj => hdiff j (hs j hj))
    have hprod : ‖∏ j ∈ S, g j‖ ≤ ∏ j ∈ S, B j := by
      rw [norm_prod]
      exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun j hj => hg j (hs j hj))
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.sum_insert hi,
      Finset.prod_insert hi]
    rw [show f i * (∏ j ∈ S, f j) - g i * (∏ j ∈ S, g j) =
      f i * ((∏ j ∈ S, f j) - ∏ j ∈ S, g j) +
        (f i - g i) * ∏ j ∈ S, g j by ring]
    calc
      _ ≤ ‖f i * ((∏ j ∈ S, f j) - ∏ j ∈ S, g j)‖ +
          ‖(f i - g i) * ∏ j ∈ S, g j‖ := norm_add_le _ _
      _ ≤ B i * ((∑ j ∈ S, K j) * ∏ j ∈ S, B j) +
          (K i * B i) * ∏ j ∈ S, B j := by
        rw [norm_mul, norm_mul]
        apply add_le_add
        · exact mul_le_mul (hf i (Finset.mem_insert_self _ _)) herr
            (norm_nonneg _) (hB i (Finset.mem_insert_self _ _))
        · exact mul_le_mul (hdiff i (Finset.mem_insert_self _ _)) hprod
            (norm_nonneg _) (mul_nonneg (hK i (Finset.mem_insert_self _ _))
              (hB i (Finset.mem_insert_self _ _)))
      _ = _ := by ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Preliminaries/SymmetricQuadraticBound.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Matrix
open scoped BigOperators

variable {ι : Type*} [Fintype ι]

theorem real_symmetric_quadratic_upper (v : ι → ι → ℝ)
    (hv : ∀ s t, v s t = v t s) (u : ι → ℂ) :
    ‖star u ⬝ᵥ ((fun s t => (v s t : ℂ)) *ᵥ u)‖ ≤
      ∑ s, ‖u s‖ ^ 2 * ∑ t, |v s t| := by
  have he : star u ⬝ᵥ ((fun s t => (v s t : ℂ)) *ᵥ u) =
      ∑ s, ∑ t, star (u s) * (v s t : ℂ) * u t := by
    simp only [dotProduct, mulVec, Pi.star_apply, Finset.mul_sum, mul_assoc]
  have hswap : (∑ s, ∑ t, |v s t| * ‖u t‖ ^ 2) =
      ∑ s, ∑ t, |v s t| * ‖u s‖ ^ 2 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro s _
    apply Finset.sum_congr rfl
    intro t _
    rw [hv t s]
  have hfactor : (∑ s, ∑ t, |v s t| * ‖u s‖ ^ 2) =
      ∑ s, ‖u s‖ ^ 2 * ∑ t, |v s t| := by
    apply Finset.sum_congr rfl
    intro s _
    rw [← Finset.sum_mul, mul_comm]
  have havg : (∑ s, ∑ t, |v s t| * (‖u s‖ ^ 2 + ‖u t‖ ^ 2) / 2) =
      ∑ s, ‖u s‖ ^ 2 * ∑ t, |v s t| := by
    simp_rw [mul_add, add_div, Finset.sum_add_distrib, ← Finset.sum_div]
    rw [hswap]
    rw [hfactor]
    ring
  rw [he]
  calc
    _ ≤ ∑ s, ‖∑ t, star (u s) * (v s t : ℂ) * u t‖ := norm_sum_le _ _
    _ ≤ ∑ s, ∑ t, ‖star (u s) * (v s t : ℂ) * u t‖ :=
      Finset.sum_le_sum (fun s _ => norm_sum_le _ _)
    _ = ∑ s, ∑ t, |v s t| * ‖u s‖ * ‖u t‖ := by
      simp only [norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs]
      apply Finset.sum_congr rfl
      intro s _
      apply Finset.sum_congr rfl
      intro t _
      ring
    _ ≤ ∑ s, ∑ t, |v s t| * (‖u s‖ ^ 2 + ‖u t‖ ^ 2) / 2 := by
      apply Finset.sum_le_sum
      intro s _
      apply Finset.sum_le_sum
      intro t _
      have hh := mul_le_mul_of_nonneg_left (sq_nonneg (‖u s‖ - ‖u t‖)) (abs_nonneg (v s t))
      nlinarith
    _ = _ := havg

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Preliminaries/FiniteCauchyEstimate.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

noncomputable def cyclicPolynomial {N : ℕ} [NeZero N]
    {E : Type*} [AddCommGroup E] [Module ℂ E]
    (c : ZMod N → E) (r : ℝ) (z : ZMod N) : E :=
  ∑ j, ZMod.stdAddChar (j * z) • ((r ^ j.val : ℝ) : ℂ) • c j

theorem cyclicPolynomial_eq_invDFT {N : ℕ} [NeZero N]
    {E : Type*} [AddCommGroup E] [Module ℂ E] (c : ZMod N → E) (r : ℝ) :
    cyclicPolynomial c r = (N : ℂ) •
      ZMod.dft.symm (fun j => ((r ^ j.val : ℝ) : ℂ) • c j) := by
  funext z
  simp only [Pi.smul_apply, ZMod.invDFT_apply, smul_smul, mul_inv_cancel₀ (NeZero.ne (N : ℂ)),
    one_smul, cyclicPolynomial]

theorem cyclicPolynomial_coefficient {N : ℕ} [NeZero N]
    {E : Type*} [AddCommGroup E] [Module ℂ E] (c : ZMod N → E) (r : ℝ) (j : ZMod N) :
    (N : ℂ)⁻¹ • ZMod.dft (cyclicPolynomial c r) j = ((r ^ j.val : ℝ) : ℂ) • c j := by
  rw [cyclicPolynomial_eq_invDFT, map_smul]
  simp only [LinearEquiv.apply_symm_apply, Pi.smul_apply, smul_smul,
    ← mul_assoc, inv_mul_cancel₀ (NeZero.ne (N : ℂ)), one_mul]

theorem normalized_dft_norm_le {N : ℕ} [NeZero N]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : ZMod N → E) (M : ℝ) (hM : ∀ z, ‖f z‖ ≤ M) (j : ZMod N) :
    ‖(N : ℂ)⁻¹ • ZMod.dft f j‖ ≤ M := by
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have hd : ‖ZMod.dft f j‖ ≤ N * M := by
    rw [ZMod.dft_apply]
    calc
      _ ≤ ∑ z, ‖ZMod.stdAddChar (-(z * j)) • f z‖ := norm_sum_le _ _
      _ = ∑ z, ‖f z‖ := by simp only [norm_smul, ZMod.stdAddChar_apply, Circle.norm_coe, one_mul]
      _ ≤ ∑ _z : ZMod N, M := Finset.sum_le_sum (fun z _ => hM z)
      _ = _ := by simp
  rw [norm_smul, norm_inv, Complex.norm_natCast]
  calc
    _ ≤ (N : ℝ)⁻¹ * (N * M) := mul_le_mul_of_nonneg_left hd (by positivity)
    _ = M := by rw [← mul_assoc, inv_mul_cancel₀ hN, one_mul]

theorem cyclicPolynomial_coefficient_norm_le {N : ℕ} [NeZero N]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (c : ZMod N → E) (r M : ℝ) (hr : 0 < r)
    (hM : ∀ z, ‖cyclicPolynomial c r z‖ ≤ M) (j : ZMod N) :
    ‖c j‖ ≤ M / r ^ j.val := by
  have hh := normalized_dft_norm_le (cyclicPolynomial c r) M hM j
  rw [cyclicPolynomial_coefficient, norm_smul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (pow_pos hr _)] at hh
  exact (le_div_iff₀ (pow_pos hr _)).mpr (by simpa only [mul_comm] using hh)

theorem cyclicPolynomial_two_coefficient_norm_le {N : ℕ} [NeZero N]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (c : ZMod N → ZMod N → E) (r M : ℝ) (hr : 0 < r)
    (hM : ∀ z w, ‖cyclicPolynomial (fun i => cyclicPolynomial (c i) r w) r z‖ ≤ M)
    (i j : ZMod N) : ‖c i j‖ ≤ M / r ^ i.val / r ^ j.val := by
  apply cyclicPolynomial_coefficient_norm_le (c i) r (M / r ^ i.val) hr
  intro w
  exact cyclicPolynomial_coefficient_norm_le
    (fun i => cyclicPolynomial (c i) r w) r M hr (fun z => hM z w) i

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Preliminaries/FinitePolynomialTail.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

theorem finite_geometric_tail_le (q : ℝ) (hq : 0 ≤ q) (hq1 : q < 1) (N K : ℕ) :
    (∑ i ∈ Finset.range N, if K < i then q ^ i else 0) ≤ q ^ (K + 1) / (1 - q) := by
  rw [← Finset.sum_filter]
  have he : {i ∈ Finset.range N | K < i} = Finset.Ico (K + 1) N := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    omega
  rw [he]
  exact geom_sum_Ico_le_of_lt_one hq hq1

theorem finite_geometric_sum_le (q : ℝ) (hq : 0 ≤ q) (hq1 : q < 1) (N : ℕ) :
    (∑ i ∈ Finset.range N, q ^ i) ≤ 1 / (1 - q) := by
  simpa only [Nat.Ico_zero_eq_range, pow_zero] using
    (geom_sum_Ico_le_of_lt_one (m := 0) (n := N) hq hq1)

noncomputable def rectangularPolynomialSum {E : Type*} [AddCommMonoid E]
    (c : ℕ → ℕ → E) (N K : ℕ) : E :=
  ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
    if i ≤ K ∧ j ≤ K then c i j else 0

theorem rectangularPolynomialSum_error {E : Type*} [NormedAddCommGroup E]
    (c : ℕ → ℕ → E) (N K : ℕ) (M q : ℝ) (hM : 0 ≤ M)
    (hq : 0 ≤ q) (hq1 : q < 1)
    (hc : ∀ i < N, ∀ j < N, ‖c i j‖ ≤ M * q ^ i * q ^ j) :
    ‖(∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, c i j) -
      rectangularPolynomialSum c N K‖ ≤
        2 * M * q ^ (K + 1) / (1 - q) ^ 2 := by
  have he : (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, c i j) -
      rectangularPolynomialSum c N K =
      ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
        if i ≤ K ∧ j ≤ K then 0 else c i j := by
    unfold rectangularPolynomialSum
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    split_ifs <;> simp
  rw [he]
  let Q := ∑ i ∈ Finset.range N, q ^ i
  let T := ∑ i ∈ Finset.range N, if K < i then q ^ i else 0
  have hQ : Q ≤ 1 / (1 - q) := finite_geometric_sum_le q hq hq1 N
  have hT : T ≤ q ^ (K + 1) / (1 - q) := finite_geometric_tail_le q hq hq1 N K
  have hQ0 : 0 ≤ Q := Finset.sum_nonneg (fun i _ => pow_nonneg hq i)
  calc
    _ ≤ ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
        ‖if i ≤ K ∧ j ≤ K then (0 : E) else c i j‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => norm_sum_le _ _)
    _ ≤ ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
        (M * (if K < i then q ^ i else 0) * q ^ j +
          M * q ^ i * (if K < j then q ^ j else 0)) := by
      apply Finset.sum_le_sum
      intro i hi
      apply Finset.sum_le_sum
      intro j hj
      have hh := hc i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj)
      by_cases hiK : i ≤ K <;> by_cases hjK : j ≤ K
      · simp [hiK, hjK, Nat.not_lt.mpr hiK, Nat.not_lt.mpr hjK]
      · simpa [hiK, hjK, Nat.not_lt.mpr hiK, Nat.lt_of_not_ge hjK] using hh
      · simpa [hiK, hjK, Nat.lt_of_not_ge hiK, Nat.not_lt.mpr hjK] using hh
      · simp only [hiK, hjK, false_and, ite_false, Nat.lt_of_not_ge hiK,
          Nat.lt_of_not_ge hjK, ite_true]
        exact hh.trans (le_add_of_nonneg_right (by positivity))
    _ = 2 * M * T * Q := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, Q, T]
      ring
    _ ≤ 2 * M * (q ^ (K + 1) / (1 - q)) * (1 / (1 - q)) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left hT (by positivity)) hQ hQ0 (by positivity)
    _ = _ := by field_simp

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Preliminaries/WeightedNormTriangle.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators ComplexConjugate

theorem weighted_correlation_le_sqrt_energy {ι : Type*} (S : Finset ι)
    (μ : ι → ℝ) (f g : ι → ℂ) (hμ : ∀ s ∈ S, 0 ≤ μ s) :
    ‖∑ s ∈ S, (μ s : ℂ) * (f s * conj (g s))‖ ≤
      Real.sqrt (∑ s ∈ S, μ s * ‖f s‖ ^ 2) *
      Real.sqrt (∑ s ∈ S, μ s * ‖g s‖ ^ 2) := by
  have he (a : ι → ℂ) : (∑ s ∈ S, (Real.sqrt (μ s) * ‖a s‖) ^ 2) =
      ∑ s ∈ S, μ s * ‖a s‖ ^ 2 := by
    apply Finset.sum_congr rfl
    intro s hs
    rw [mul_pow, Real.sq_sqrt (hμ s hs)]
  calc
    _ ≤ ∑ s ∈ S, μ s * (‖f s‖ * ‖g s‖) := by
      apply (norm_sum_le _ _).trans_eq
      apply Finset.sum_congr rfl
      intro s hs
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (hμ s hs), Complex.norm_conj]
    _ = ∑ s ∈ S, (Real.sqrt (μ s) * ‖f s‖) * (Real.sqrt (μ s) * ‖g s‖) := by
      apply Finset.sum_congr rfl
      intro s hs
      rw [mul_mul_mul_comm, ← pow_two, Real.sq_sqrt (hμ s hs)]
    _ ≤ _ := by
      simpa only [he] using Real.sum_mul_le_sqrt_mul_sqrt S
        (fun s => Real.sqrt (μ s) * ‖f s‖) (fun s => Real.sqrt (μ s) * ‖g s‖)

theorem sqrt_weighted_sum_energy_le {ι κ : Type*}
    (S : Finset ι) (D : Finset κ) (μ : ι → ℝ) (c : κ → ℂ)
    (G : κ → ι → ℂ) (B : ℝ) (hμ : ∀ s ∈ S, 0 ≤ μ s) (hB : 0 ≤ B)
    (hG : ∀ d ∈ D, Real.sqrt (∑ s ∈ S, μ s * ‖G d s‖ ^ 2) ≤ B) :
    Real.sqrt (∑ s ∈ S, μ s * ‖∑ d ∈ D, c d * G d s‖ ^ 2) ≤
      B * ∑ d ∈ D, ‖c d‖ := by
  have hp (d : κ) (hd : d ∈ D) (e : κ) (he : e ∈ D) :
      ‖∑ s ∈ S, (μ s : ℂ) * (G d s * conj (G e s))‖ ≤ B ^ 2 := by
    apply (weighted_correlation_le_sqrt_energy S μ (G d) (G e) hμ).trans
    simpa only [pow_two] using mul_le_mul (hG d hd) (hG e he) (Real.sqrt_nonneg _) hB
  have hb : (∑ s ∈ S, μ s * ‖∑ d ∈ D, c d * G d s‖ ^ 2) ≤
      (B * ∑ d ∈ D, ‖c d‖) ^ 2 := by
    apply (weighted_sum_energy_le_correlations S D μ c G).trans
    calc
      _ ≤ ∑ d ∈ D, ∑ e ∈ D, (‖c d‖ * ‖c e‖) * B ^ 2 := by
        apply Finset.sum_le_sum
        intro d hd
        apply Finset.sum_le_sum
        intro e he
        exact mul_le_mul_of_nonneg_left (hp d hd e he) (by positivity)
      _ = _ := by
        simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
        rw [← Finset.sum_mul]
        ring
  exact (Real.sqrt_le_sqrt hb).trans_eq (Real.sqrt_sq (by positivity))

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Preliminaries/PublishedAdditiveSieve.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

noncomputable def sieveAdditivePhase (q h : ℕ) (n : ℤ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((n : ℂ) * h / q))

def reducedNumerators (q : ℕ) : Finset ℕ :=
  (Finset.range q).filter (fun h => h.Coprime q)

noncomputable def additiveSieveSum {M : ℕ} (c : Fin M → ℂ) (J : ℤ) (q h : ℕ) : ℂ :=
  ∑ n, c n * sieveAdditivePhase q h (J + (n.val : ℤ))


def PublishedAdditiveLargeSieve : Prop :=
  ∀ M Q : ℕ, 1 ≤ M → 1 ≤ Q → ∀ J : ℤ, ∀ c : Fin M → ℂ,
    (∑ q ∈ Finset.Icc 1 Q, ∑ h ∈ reducedNumerators q, ‖additiveSieveSum c J q h‖ ^ 2) ≤
      ((M : ℝ) + (Q : ℝ) ^ 2) * ∑ n, ‖c n‖ ^ 2

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Preliminaries/SummandTails.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical

noncomputable def summandPrefix (A : Set ℕ) (N : ℕ) : Finset ℕ :=
  (Finset.range (N + 1)).filter fun n => n ∈ A

noncomputable def summandTail (A : Set ℕ) (lo hi : ℕ) : Finset ℕ :=
  (Finset.Ioc lo hi).filter fun n => n ∈ A

noncomputable def positiveSummandTail (A : Set ℕ) (lo hi : ℕ) : Finset ℤ :=
  (summandTail A lo hi).image fun n : ℕ => (n : ℤ)

noncomputable def negativeSummandTail (B : Set ℕ) (lo hi : ℕ) : Finset ℤ :=
  (summandTail B lo hi).image fun n : ℕ => -(n : ℤ)

@[simp] theorem mem_summandPrefix (A : Set ℕ) (N n : ℕ) :
    n ∈ summandPrefix A N ↔ n ∈ A ∧ n ≤ N := by
  simp only [summandPrefix, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]
  tauto

@[simp] theorem mem_summandTail (A : Set ℕ) (lo hi n : ℕ) :
    n ∈ summandTail A lo hi ↔ n ∈ A ∧ lo < n ∧ n ≤ hi := by
  simp only [summandTail, Finset.mem_filter, Finset.mem_Ioc]
  tauto

theorem summandPrefix_card_split (A : Set ℕ) (lo hi : ℕ) (hle : lo ≤ hi) :
    (summandPrefix A hi).card = (summandPrefix A lo).card + (summandTail A lo hi).card := by
  have hlo : (summandPrefix A hi).filter (fun n => n ≤ lo) = summandPrefix A lo := by
    ext n
    simp only [Finset.mem_filter, mem_summandPrefix]
    constructor
    · rintro ⟨⟨ha, _⟩, hn⟩; exact ⟨ha, hn⟩
    · rintro ⟨ha, hn⟩; exact ⟨⟨ha, hn.trans hle⟩, hn⟩
  have hhi : (summandPrefix A hi).filter (fun n => ¬ n ≤ lo) = summandTail A lo hi := by
    ext n
    simp only [Finset.mem_filter, mem_summandPrefix, mem_summandTail]
    constructor
    · rintro ⟨⟨ha, hh⟩, hn⟩; exact ⟨ha, Nat.lt_of_not_ge hn, hh⟩
    · rintro ⟨ha, hn, hh⟩; exact ⟨⟨ha, hh⟩, Nat.not_le_of_lt hn⟩
  have hh := Finset.card_filter_add_card_filter_not (s := summandPrefix A hi) (fun n => n ≤ lo)
  rw [hlo, hhi] at hh
  exact hh.symm

@[simp] theorem positiveSummandTail_card (A : Set ℕ) (lo hi : ℕ) :
    (positiveSummandTail A lo hi).card = (summandTail A lo hi).card := by
  apply Finset.card_image_of_injective
  intro a b hab
  change (a : ℤ) = (b : ℤ) at hab
  exact_mod_cast hab

@[simp] theorem negativeSummandTail_card (B : Set ℕ) (lo hi : ℕ) :
    (negativeSummandTail B lo hi).card = (summandTail B lo hi).card := by
  apply Finset.card_image_of_injective
  intro a b hab
  exact_mod_cast neg_injective hab

theorem positiveSummandTail_bounds (A : Set ℕ) (lo hi : ℕ) {x : ℤ}
    (hx : x ∈ positiveSummandTail A lo hi) : (lo : ℤ) < x ∧ x ≤ hi := by
  obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨_, hnlo, hnhi⟩ := (mem_summandTail A lo hi n).mp hn
  exact ⟨by exact_mod_cast hnlo, by exact_mod_cast hnhi⟩

theorem negativeSummandTail_bounds (B : Set ℕ) (lo hi : ℕ) {x : ℤ}
    (hx : x ∈ negativeSummandTail B lo hi) : -(hi : ℤ) ≤ x ∧ x < -(lo : ℤ) := by
  obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨_, hnlo, hnhi⟩ := (mem_summandTail B lo hi n).mp hn
  constructor <;> omega

theorem EventuallyPrimeSumset.tail_prime_differences {A B : Set ℕ}
    (h : EventuallyPrimeSumset A B) :
    ∃ N : ℕ, ∀ lo hi : ℕ, N ≤ lo →
      ∀ x ∈ positiveSummandTail A lo hi, ∀ y ∈ negativeSummandTail B lo hi,
        (x - y).natAbs.Prime ∧ (lo : ℤ) < x - y := by
  obtain ⟨N, hN⟩ := h.prime_add
  refine ⟨N, ?_⟩
  intro lo hi hNlo x hx y hy
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨haA, halo, _⟩ := (mem_summandTail A lo hi a).mp ha
  obtain ⟨hbB, _, _⟩ := (mem_summandTail B lo hi b).mp hb
  have hab : (a : ℤ) - -(b : ℤ) = ((a + b : ℕ) : ℤ) := by push_cast; ring
  rw [hab, Int.natAbs_natCast]
  exact ⟨hN a haA b hbB (by omega), by exact_mod_cast (by omega : lo < a + b)⟩

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Preliminaries/PublishedSummandBounds.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

def PublishedSummandSizeBound : Prop :=
  ∀ A B : Set ℕ, A.Infinite → B.Infinite → EventuallyPrimeSumset A B →
    ∃ a C : ℝ, 0 < a ∧ 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      a * Real.sqrt (N : ℝ) / Real.log (N : ℝ) ^ 3 ≤ (summandPrefix A N).card ∧
      (summandPrefix A N).card ≤ C * Real.sqrt (N : ℝ) * Real.log (N : ℝ) ^ 2 ∧
      a * Real.sqrt (N : ℝ) / Real.log (N : ℝ) ^ 3 ≤ (summandPrefix B N).card ∧
      (summandPrefix B N).card ≤ C * Real.sqrt (N : ℝ) * Real.log (N : ℝ) ^ 2

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Preliminaries/TailCountingBudget.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Filter

theorem eventual_tail_counting_budget (a C : ℝ) (ha : 0 < a) (hC : 0 ≤ C) :
    ∀ᶠ L : ℝ in atTop, ∀ (A : Set ℕ) (lo hi : ℕ), lo ≤ hi → 1 ≤ lo →
      (lo : ℝ) ≤ Real.exp (9 * L / 10) →
      a * Real.exp (L / 2) / L ^ 3 ≤ (summandPrefix A hi).card →
      (summandPrefix A lo).card ≤ C * Real.sqrt (lo : ℝ) * Real.log (lo : ℝ) ^ 2 →
      (a / 2) * Real.exp (L / 2) / L ^ 3 ≤ (summandTail A lo hi).card := by
  have hp := ((isLittleO_pow_exp_pos_mul_atTop 5 (show (0 : ℝ) < 1 / 20 by norm_num)).const_mul_left
    (2 * C / a)).bound (show (0 : ℝ) < 1 by norm_num)
  filter_upwards [hp, eventually_ge_atTop (1 : ℝ)] with L hpoly hL A lo hi hlo h1 hupper hsize hsmall
  have hLp : 0 < L := by linarith
  have hloR : (1 : ℝ) ≤ lo := by exact_mod_cast h1
  have hloPos : (0 : ℝ) < lo := by linarith
  have hlog0 : 0 ≤ Real.log (lo : ℝ) := Real.log_nonneg hloR
  have hlog : Real.log (lo : ℝ) ≤ L := by
    have hh := Real.log_le_log hloPos hupper
    rw [Real.log_exp] at hh
    linarith
  have hsqrt : Real.sqrt (lo : ℝ) ≤ Real.exp (9 * L / 20) := by
    have hh := Real.sqrt_le_sqrt hupper
    have he : Real.exp (9 * L / 10) = (Real.exp (9 * L / 20)) ^ 2 := by
      rw [← Real.exp_nat_mul]; congr 1; norm_num; ring
    rwa [he, Real.sqrt_sq (Real.exp_nonneg _)] at hh
  have hsmall' : (summandPrefix A lo).card ≤ C * Real.exp (9 * L / 20) * L ^ 2 := by
    apply hsmall.trans
    exact mul_le_mul (mul_le_mul_of_nonneg_left hsqrt hC)
      (pow_le_pow_left₀ hlog0 hlog 2) (sq_nonneg _) (by positivity)
  have hpoly' : (2 * C / a) * L ^ 5 ≤ Real.exp (L / 20) := by
    have he : Real.exp ((1 / 20 : ℝ) * L) = Real.exp (L / 20) := by congr 1; ring
    rw [he] at hpoly
    simpa only [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (2 * C / a) * L ^ 5),
      abs_of_pos (Real.exp_pos _), one_mul] using hpoly
  have hdiscard : C * Real.exp (9 * L / 20) * L ^ 2 ≤ (a / 2) * Real.exp (L / 2) / L ^ 3 := by
    apply (le_div_iff₀ (pow_pos hLp 3)).mpr
    have hh : C * L ^ 5 ≤ (a / 2) * Real.exp (L / 20) := by
      have hm := mul_le_mul_of_nonneg_right hpoly' (show 0 ≤ a / 2 by positivity)
      have hcancel : (2 * C / a) * L ^ 5 * (a / 2) = C * L ^ 5 := by
        calc
          _ = (C * L ^ 5) * (a * a⁻¹) := by ring
          _ = _ := by rw [mul_inv_cancel₀ ha.ne', mul_one]
      rw [hcancel] at hm
      linarith only [hm]
    have hm := mul_le_mul_of_nonneg_left hh (Real.exp_nonneg (9 * L / 20))
    have he : Real.exp (9 * L / 20) * Real.exp (L / 20) = Real.exp (L / 2) := by
      rw [← Real.exp_add]; congr 1; ring
    calc
      _ = Real.exp (9 * L / 20) * (C * L ^ 5) := by ring
      _ ≤ Real.exp (9 * L / 20) * ((a / 2) * Real.exp (L / 20)) := hm
      _ = _ := by rw [mul_left_comm, he]
  have hsplit : (summandPrefix A hi).card =
      (summandPrefix A lo).card + (summandTail A lo hi).card := summandPrefix_card_split A lo hi hlo
  have hsplitR : ((summandPrefix A hi).card : ℝ) =
      (summandPrefix A lo).card + (summandTail A lo hi).card := by exact_mod_cast hsplit
  have hh := hsmall'.trans hdiscard
  ring_nf at hh hsize ⊢
  linarith only [hh, hsize, hsplitR]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Preliminaries/LargeSummandTails.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Filter
open scoped Classical

noncomputable def summandTailCutoff (L : ℝ) : ℕ := ⌊Real.exp (9 * L / 10)⌋₊

theorem exists_large_summand_tails (hsize : PublishedSummandSizeBound)
    {A B : Set ℕ} (hA : A.Infinite) (hB : B.Infinite) (h : EventuallyPrimeSumset A B) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ L : ℝ in atTop, ∀ N : ℕ, (N : ℝ) = Real.exp L →
      a * Real.exp (L / 2) / L ^ 3 ≤ (positiveSummandTail A (summandTailCutoff L) N).card ∧
      a * Real.exp (L / 2) / L ^ 3 ≤ (negativeSummandTail B (summandTailCutoff L) N).card ∧
      (∀ x ∈ positiveSummandTail A (summandTailCutoff L) N,
        0 ≤ (x : ℝ) ∧ (x : ℝ) ≤ N) ∧
      (∀ y ∈ negativeSummandTail B (summandTailCutoff L) N,
        -(N : ℝ) ≤ (y : ℝ) ∧ (y : ℝ) ≤ 0) ∧
      (∀ x ∈ positiveSummandTail A (summandTailCutoff L) N,
        ∀ y ∈ negativeSummandTail B (summandTailCutoff L) N,
        (x - y).natAbs.Prime ∧ Real.exp (9 * L / 10) < ((x - y).natAbs : ℝ)) := by
  obtain ⟨a, C, ha, hC, N₀, hcounts⟩ := hsize A B hA hB h
  obtain ⟨N₁, hprime⟩ := h.tail_prime_differences
  let K := max N₀ (max N₁ 2)
  refine ⟨a / 2, by positivity, ?_⟩
  filter_upwards [eventual_tail_counting_budget a C ha hC.le,
    eventually_ge_atTop (2 * ((K : ℝ) + 2))] with L hbudget hL N hN
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
  have hLpos : 0 < L := by linarith
  have hL0 : 0 ≤ L := hLpos.le
  have hKexp : (K : ℝ) ≤ Real.exp (9 * L / 10) := by
    have he := Real.add_one_le_exp (9 * L / 10)
    have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
    linarith
  have hKcut : K ≤ summandTailCutoff L := Nat.le_floor hKexp
  have hcutupper : (summandTailCutoff L : ℝ) ≤ Real.exp (9 * L / 10) :=
    Nat.floor_le (Real.exp_nonneg _)
  have hcutN : summandTailCutoff L ≤ N := by
    have he : Real.exp (9 * L / 10) ≤ Real.exp L := Real.exp_le_exp.mpr (by linarith)
    have hh := hcutupper.trans he
    rw [← hN] at hh
    exact_mod_cast hh
  have hN₀cut : N₀ ≤ summandTailCutoff L := (le_max_left _ _).trans hKcut
  have hN₁cut : N₁ ≤ summandTailCutoff L :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hKcut)
  have h2cut : 2 ≤ summandTailCutoff L :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hKcut)
  have hcntN := hcounts N (hN₀cut.trans hcutN) (h2cut.trans hcutN)
  have hcntCut := hcounts (summandTailCutoff L) hN₀cut h2cut
  have hsqrt : Real.sqrt (N : ℝ) = Real.exp (L / 2) := by
    rw [hN]
    have he : Real.exp L = (Real.exp (L / 2)) ^ 2 := by
      rw [← Real.exp_nat_mul]; congr 1; norm_num; ring
    rw [he, Real.sqrt_sq (Real.exp_nonneg _)]
  have hlog : Real.log (N : ℝ) = L := by rw [hN, Real.log_exp]
  have hsa : a * Real.exp (L / 2) / L ^ 3 ≤ (summandPrefix A N).card := by
    simpa only [hsqrt, hlog] using hcntN.1
  have hsb : a * Real.exp (L / 2) / L ^ 3 ≤ (summandPrefix B N).card := by
    simpa only [hsqrt, hlog] using hcntN.2.2.1
  have htailA := hbudget A (summandTailCutoff L) N hcutN (by omega) hcutupper hsa hcntCut.2.1
  have htailB := hbudget B (summandTailCutoff L) N hcutN (by omega) hcutupper hsb hcntCut.2.2.2
  refine ⟨by simpa only [positiveSummandTail_card] using htailA,
    by simpa only [negativeSummandTail_card] using htailB, ?_, ?_, ?_⟩
  · intro x hx
    have hb := positiveSummandTail_bounds A _ _ hx
    have hx0 : (0 : ℤ) ≤ x := by omega
    exact ⟨by exact_mod_cast hx0, by exact_mod_cast hb.2⟩
  · intro y hy
    have hb := negativeSummandTail_bounds B _ _ hy
    have hy0 : y ≤ (0 : ℤ) := by omega
    exact ⟨by exact_mod_cast hb.1, by exact_mod_cast hy0⟩
  · intro x hx y hy
    have hp := hprime (summandTailCutoff L) N hN₁cut x hx y hy
    refine ⟨hp.1, ?_⟩
    have hd : 0 ≤ x - y := by omega
    have he : ((x - y).natAbs : ℤ) = x - y := by rw [Int.natCast_natAbs, abs_of_nonneg hd]
    have hn : summandTailCutoff L < (x - y).natAbs := by omega
    exact (Nat.floor_lt (Real.exp_nonneg _)).mp hn

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Preliminaries/TailCollisionCutoff.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Filter
open scoped BigOperators Classical

noncomputable def tailCollisionCutoff (L : ℝ) : ℕ :=
  ⌊Real.exp (L / 2) / L ^ 5⌋₊

theorem tailCollisionCutoff_bounds (L : ℝ) (hL : 1 ≤ L)
    (hr : 2 ≤ Real.exp (L / 2) / L ^ 5) :
    1 ≤ tailCollisionCutoff L ∧
    (tailCollisionCutoff L : ℝ) ≤ Real.exp (L / 2) / L ^ 5 ∧
    L / 2 - 5 * Real.log L - Real.log 2 ≤ Real.log (tailCollisionCutoff L : ℝ) := by
  have hLp : 0 < L := by linarith
  have hrp : 0 < Real.exp (L / 2) / L ^ 5 := by positivity
  have hQ : 1 ≤ tailCollisionCutoff L := (Nat.one_le_floor_iff _).mpr (show (1 : ℝ) ≤ _ by linarith)
  have hhalf : (Real.exp (L / 2) / L ^ 5) / 2 ≤ (tailCollisionCutoff L : ℝ) := by
    have hh := Nat.sub_one_lt_floor (Real.exp (L / 2) / L ^ 5)
    change Real.exp (L / 2) / L ^ 5 - 1 < (tailCollisionCutoff L : ℝ) at hh
    linarith
  refine ⟨hQ, Nat.floor_le hrp.le, ?_⟩
  have hh := Real.log_le_log (show 0 < (Real.exp (L / 2) / L ^ 5) / 2 by positivity) hhalf
  rw [Real.log_div (ne_of_gt hrp) (by norm_num),
    Real.log_div (Real.exp_ne_zero _) (pow_ne_zero 5 hLp.ne'),
    Real.log_exp, Real.log_pow] at hh
  exact hh

theorem eventual_tailCollisionCutoff (N : ℕ) :
    ∀ᶠ L : ℝ in atTop, 1 ≤ L ∧ 2 ≤ Real.exp (L / 2) / L ^ 5 ∧
      N + tailCollisionCutoff L ≤ summandTailCutoff L := by
  have hb := ((isLittleO_pow_exp_pos_mul_atTop 5 (show (0 : ℝ) < 1 / 2 by norm_num)).const_mul_left 2).bound
    (show (0 : ℝ) < 1 by norm_num)
  filter_upwards [hb, eventually_ge_atTop (3 * ((N : ℝ) + 3))] with L hb hL
  have hL1 : 1 ≤ L := by have := Nat.cast_nonneg (α := ℝ) N; linarith
  have hLp : 0 < L := by linarith
  have hpoly : 2 * L ^ 5 ≤ Real.exp (L / 2) := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (2 : ℝ) * L ^ 5),
      abs_of_pos (Real.exp_pos _), one_mul, one_div_mul_eq_div] using hb
  have hr : 2 ≤ Real.exp (L / 2) / L ^ 5 := (le_div_iff₀ (pow_pos hLp 5)).mpr hpoly
  have hQ := (tailCollisionCutoff_bounds L hL1 hr).2.1
  have hQ' : (tailCollisionCutoff L : ℝ) ≤ Real.exp (L / 2) := hQ.trans
    (div_le_self (Real.exp_nonneg _) (one_le_pow₀ hL1))
  have he : (1 : ℝ) ≤ Real.exp (L / 2) := Real.one_le_exp (by positivity)
  have hN : (N : ℝ) + 3 ≤ Real.exp (2 * L / 5) := by
    have := Real.add_one_le_exp (2 * L / 5)
    linarith
  have hmul := mul_le_mul_of_nonneg_left hN (Real.exp_nonneg (L / 2))
  have hexp : Real.exp (L / 2) * Real.exp (2 * L / 5) = Real.exp (9 * L / 10) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hexp] at hmul
  have hN0 : 0 ≤ (N : ℝ) + 2 := by positivity
  have hprod := mul_nonneg (sub_nonneg.mpr he) hN0
  have hfloor := Nat.sub_one_lt_floor (Real.exp (9 * L / 10))
  change Real.exp (9 * L / 10) - 1 < (summandTailCutoff L : ℝ) at hfloor
  have hfinal : (N : ℝ) + tailCollisionCutoff L ≤ (summandTailCutoff L : ℝ) := by
    nlinarith only [hmul, hprod, hfloor, hQ']
  exact ⟨hL1, hr, by exact_mod_cast hfinal⟩

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Preliminaries/FallingFactorialError.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

theorem pow_le_descFactorial_add (J : ℕ) (hJ : 1 ≤ J) (k : ℕ) :
    J ^ k ≤ J.descFactorial k + k ^ 2 * J ^ (k - 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    by_cases hk : k = 0
    · subst k
      simp
    have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
    by_cases hkJ : k ≤ J
    · have hmul := Nat.mul_le_mul_left J ih
      have hprev : J * J ^ (k - 1) = J ^ k := by
        rw [← pow_succ', Nat.sub_add_cancel hk1]
      have hdesc : J * J.descFactorial k =
          J.descFactorial (k + 1) + k * J.descFactorial k := by
        rw [Nat.descFactorial_succ, ← Nat.add_mul, Nat.sub_add_cancel hkJ]
      have hsmall := Nat.mul_le_mul_left k (Nat.descFactorial_le_pow J k)
      have herr : J * (k ^ 2 * J ^ (k - 1)) = k ^ 2 * J ^ k := by
        calc
          _ = k ^ 2 * (J * J ^ (k - 1)) := by ring
          _ = _ := by rw [hprev]
      rw [Nat.mul_add, hdesc, herr, ← pow_succ' J k] at hmul
      have hpoly : k ^ 2 + k ≤ (k + 1) ^ 2 := by nlinarith
      have hfinal := Nat.mul_le_mul_right (J ^ k) hpoly
      simp only [Nat.add_sub_cancel]
      nlinarith
    · have hJK : J ≤ (k + 1) ^ 2 := by
        have : J ≤ k := by omega
        nlinarith
      have h := Nat.mul_le_mul_right (J ^ k) hJK
      rw [pow_succ' J k]
      simpa only [Nat.add_sub_cancel] using h.trans (Nat.le_add_left _ _)

end Ostmann

end OAI

end
