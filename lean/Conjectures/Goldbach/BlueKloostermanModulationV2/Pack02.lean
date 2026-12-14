import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Complex.UpperHalfPlane.FixedPoints
import Mathlib.Analysis.Complex.UpperHalfPlane.Measure
import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
import Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction
import Mathlib.Analysis.Complex.UpperHalfPlane.Topology
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Finset.Max
import Mathlib.Data.Int.Order.Units
import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.GroupTheory.Coset.Basic
import Mathlib.GroupTheory.Index
import Mathlib.Logic.Encodable.Pi
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Group.FundamentalDomain
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.NumberTheory.Modular
import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Tactic
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Compactness.LocallyFinite
import Mathlib.Topology.LocallyFinite

/-
Machine-merged proof bundle for task L-goldbach-blue-kloosterman-modulation-v2 (file 2 of 64).
Contains source files adapted from the repository github.com/Galuisss/erdos-287-lean at commit 5c8d4de04cfcc78f4fe458a526186930c3f3a6ef,
licensed under the Apache License, Version 2.0. Modified: merged into one file, comments removed,
unused declarations removed, proofs repaired for toolchain v4.36.0, module-system markers removed.
The licence text is the file LICENSE at the root of this repository.
-/

-- Source: Erdos287/CuspMultiplicity/Packing.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.CuspMultiplicity

theorem card_mul_le_of_separated {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f : ι → ℝ) {δ A B : ℝ} (hδ : 0 < δ) (hAB : A ≤ B)
    (hf : ∀ i ∈ s, A ≤ f i ∧ f i ≤ B)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → δ ≤ |f i - f j|) :
    (s.card : ℝ) * δ ≤ B - A + δ := by
  induction s using Finset.induction_on_min_value f generalizing A B with
  | empty => simpa using (by linarith : (0 : ℝ) ≤ B - A + δ)
  | insert i s his hmin ih =>
    have hi := hf i (by simp)
    have hs : ∀ j ∈ s, f i + δ ≤ f j ∧ f j ≤ B := by
      intro j hj
      have hji : i ≠ j := by intro h; subst j; exact his hj
      have h := hsep i (by simp) j (by simp [hj]) hji
      rw [abs_of_nonpos (sub_nonpos.mpr (hmin j hj))] at h
      exact ⟨by linarith, (hf j (by simp [hj])).2⟩
    rcases s.eq_empty_or_nonempty with rfl | hne
    · simp only [Finset.card_insert_of_notMem his, Finset.card_empty,
        Nat.cast_one, zero_add, one_mul]
      linarith
    · obtain ⟨j, hj⟩ := hne
      have hAB' : f i + δ ≤ B := (hs j hj).1.trans (hs j hj).2
      have hsep' : ∀ j ∈ s, ∀ k ∈ s, j ≠ k → δ ≤ |f j - f k| := by
        intro j hj k hk
        exact hsep j (by simp [hj]) k (by simp [hk])
      have h := ih hAB' hs hsep'
      rw [Finset.card_insert_of_notMem his, Nat.cast_add, Nat.cast_one]
      nlinarith

theorem abs_det_le_norm_mul_abs_arg_sub (z w : ℂ) :
    |z.re * w.im - z.im * w.re| ≤ ‖z‖ * ‖w‖ * |w.arg - z.arg| := by
  have heq : z.re * w.im - z.im * w.re =
      ‖z‖ * ‖w‖ * Real.sin (w.arg - z.arg) := by
    rw [Real.sin_sub]
    calc
      z.re * w.im - z.im * w.re =
          (‖z‖ * Real.cos z.arg) * (‖w‖ * Real.sin w.arg) -
          (‖z‖ * Real.sin z.arg) * (‖w‖ * Real.cos w.arg) := by
            rw [Complex.norm_mul_cos_arg, Complex.norm_mul_sin_arg,
              Complex.norm_mul_sin_arg, Complex.norm_mul_cos_arg]
      _ = _ := by ring
  rw [heq, abs_mul, abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
  exact mul_le_mul_of_nonneg_left Real.abs_sin_le_abs
    (mul_nonneg (norm_nonneg _) (norm_nonneg _))

theorem card_le_of_det_separated {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (v : ι → ℂ) {l b : ℝ} (hl : 0 < l) (hb : 0 < b)
    (him : ∀ i ∈ s, 0 ≤ (v i).im)
    (hnorm : ∀ i ∈ s, ‖v i‖ ^ 2 ≤ 1 / b)
    (hdet : ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
      l ≤ |(v i).re * (v j).im - (v i).im * (v j).re|) :
    (s.card : ℝ) ≤ 1 + Real.pi / (l * b) := by
  have hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → l * b ≤ |(v i).arg - (v j).arg| := by
    intro i hi j hj hij
    have hiN := hnorm i hi
    have hjN := hnorm j hj
    have hn : ‖v i‖ * ‖v j‖ ≤ 1 / b := by
      have hprod : (‖v i‖ - ‖v j‖) ^ 2 ≥ 0 := sq_nonneg _
      nlinarith
    have hd := (hdet i hi j hj hij).trans (abs_det_le_norm_mul_abs_arg_sub _ _)
    have h := mul_le_mul_of_nonneg_right hn (abs_nonneg ((v j).arg - (v i).arg))
    rw [abs_sub_comm] at hd h
    have h' : l ≤ (1 / b) * |(v i).arg - (v j).arg| := hd.trans h
    have := (le_div_iff₀ hb).mp (show l ≤ |(v i).arg - (v j).arg| / b by
      simpa only [one_div, div_eq_mul_inv, mul_comm, mul_one] using h')
    exact this
  have hc := card_mul_le_of_separated s (fun i => (v i).arg) (mul_pos hl hb)
    Real.pi_pos.le
    (fun i hi => ⟨Complex.arg_nonneg_iff.mpr (him i hi), Complex.arg_le_pi _⟩) hsep
  calc
    (s.card : ℝ) ≤ (Real.pi + l * b) / (l * b) :=
      (le_div_iff₀ (mul_pos hl hb)).mpr (by simpa using hc)
    _ = 1 + Real.pi / (l * b) := by field_simp; ring

end Erdos287.CuspMultiplicity
end
end

-- Source: Erdos287/CuspMultiplicity/Primitive.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.CuspMultiplicity

def PositiveRow (r : ℤ × ℤ) : Prop := 0 < r.1 ∨ r.1 = 0 ∧ 0 < r.2

theorem PositiveRow.first_nonneg {r : ℤ × ℤ} (h : PositiveRow r) : 0 ≤ r.1 := by
  rcases h with h | ⟨h, _⟩ <;> omega

theorem eq_of_primitive_det_eq_zero {p q : ℤ × ℤ}
    (hp : IsCoprime p.1 p.2) (hq : IsCoprime q.1 q.2)
    (hp0 : PositiveRow p) (hq0 : PositiveRow q)
    (hdet : p.1 * q.2 - p.2 * q.1 = 0) : p = q := by
  obtain ⟨a, b, hab⟩ := hp
  let k := a * q.1 + b * q.2
  have hc : q.1 = k * p.1 := by
    dsimp [k]
    linear_combination -q.1 * hab - b * hdet
  have hd : q.2 = k * p.2 := by
    dsimp [k]
    linear_combination -q.2 * hab + a * hdet
  obtain ⟨a', b', hab'⟩ := hq
  have hk : k * (a' * p.1 + b' * p.2) = 1 := by
    rw [hc, hd] at hab'
    nlinarith [hab']
  have hkabs : |k| = 1 := Int.isUnit_iff_abs_eq.mp (IsUnit.of_mul_eq_one _ hk)
  have hkcases : k = 1 ∨ k = -1 := (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).mp hkabs
  rcases hkcases with hk | hk
  · apply Prod.ext <;> simp_all
  · rcases hp0 with hp0 | ⟨hpc, hpd⟩
    · have := hq0.first_nonneg
      rw [hk] at hc
      omega
    · rcases hq0 with hqc | ⟨hqc, hqd⟩ <;> simp_all; omega

theorem le_abs_of_dvd {l n : ℤ} (hl : 0 < l) (hn : n ≠ 0) (hdiv : l ∣ n) :
    l ≤ |n| := by
  obtain ⟨k, rfl⟩ := hdiv
  have hk : k ≠ 0 := by intro h; simp [h] at hn
  rw [abs_mul, abs_of_pos hl]
  have : 1 ≤ |k| := by have := abs_pos.mpr hk; omega
  nlinarith

end Erdos287.CuspMultiplicity
end
end

-- Source: Erdos287/CuspMultiplicity.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.CuspMultiplicity

noncomputable section

def bottomVector (x y : ℝ) (r : ℤ × ℤ) : ℂ :=
  ⟨((r.1 : ℝ) * x + r.2) / Real.sqrt y, (r.1 : ℝ) * Real.sqrt y⟩

def imageHeight (x y : ℝ) (r : ℤ × ℤ) : ℝ :=
  y / (((r.1 : ℝ) * x + r.2) ^ 2 + ((r.1 : ℝ) * y) ^ 2)

theorem bottomVector_det (x : ℝ) {y : ℝ} (hy : 0 < y) (p q : ℤ × ℤ) :
    (bottomVector x y p).re * (bottomVector x y q).im -
      (bottomVector x y p).im * (bottomVector x y q).re =
      ((p.2 * q.1 - p.1 * q.2 : ℤ) : ℝ) := by
  have hs : Real.sqrt y ≠ 0 := (Real.sqrt_pos.mpr hy).ne'
  simp only [bottomVector, Int.cast_sub, Int.cast_mul]
  field_simp
  ring

theorem bottomVector_norm_sq (x : ℝ) {y : ℝ} (hy : 0 < y) (r : ℤ × ℤ) :
    ‖bottomVector x y r‖ ^ 2 =
      (((r.1 : ℝ) * x + r.2) ^ 2 + ((r.1 : ℝ) * y) ^ 2) / y := by
  rw [← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply, bottomVector]
  have hs : Real.sqrt y ^ 2 = y := Real.sq_sqrt hy.le
  have hs0 : Real.sqrt y ≠ 0 := (Real.sqrt_pos.mpr hy).ne'
  have hs4 : Real.sqrt y ^ 4 = y ^ 2 := by
    calc
      Real.sqrt y ^ 4 = (Real.sqrt y ^ 2) ^ 2 := by ring
      _ = y ^ 2 := by rw [hs]
  field_simp
  rw [hs, hs4]
  ring

theorem imageHeight_pos (x : ℝ) {y : ℝ} (hy : 0 < y) {r : ℤ × ℤ}
    (hr : PositiveRow r) : 0 < imageHeight x y r := by
  have hd : 0 < ((r.1 : ℝ) * x + r.2) ^ 2 + ((r.1 : ℝ) * y) ^ 2 := by
    rcases hr with hc | ⟨hc, hd⟩
    · have hc' : (0 : ℝ) < r.1 := by exact_mod_cast hc
      have := sq_pos_of_pos (mul_pos hc' hy)
      positivity
    · have hd' : (0 : ℝ) < r.2 := by exact_mod_cast hd
      simp only [hc, Int.cast_zero, zero_mul, zero_add, zero_pow (by norm_num : 2 ≠ 0), add_zero]
      positivity
  exact div_pos hy hd

theorem le_imageHeight_iff_norm_sq_le (x : ℝ) {y b : ℝ}
    (hy : 0 < y) (hb : 0 < b) {r : ℤ × ℤ} (hr : PositiveRow r) :
    b ≤ imageHeight x y r ↔ ‖bottomVector x y r‖ ^ 2 ≤ 1 / b := by
  have hheight := imageHeight_pos x hy hr
  rw [imageHeight] at hheight ⊢
  have hd : 0 < ((r.1 : ℝ) * x + r.2) ^ 2 + ((r.1 : ℝ) * y) ^ 2 :=
    (div_pos_iff.mp hheight).resolve_right (by intro h; linarith [h.1]) |>.2
  rw [bottomVector_norm_sq x hy, le_div_iff₀ hd, div_le_iff₀ hy,
    one_div_mul_eq_div, le_div_iff₀ hb]
  constructor <;> intro h <;> nlinarith

theorem isCoprime_bottomRow_of_det_one {a b c d : ℤ} (h : a * d - b * c = 1) :
    IsCoprime c d := ⟨-b, a, by nlinarith⟩

theorem card_primitive_bottomRows_norm_sq_le (s : Finset (ℤ × ℤ))
    (x : ℝ) {y b : ℝ} {l : ℕ} (hy : 0 < y) (hb : 0 < b) (hl : 0 < l)
    (hrows : ∀ r ∈ s, IsCoprime r.1 r.2 ∧ PositiveRow r ∧ (l : ℤ) ∣ r.1)
    (hnorm : ∀ r ∈ s, ‖bottomVector x y r‖ ^ 2 ≤ 1 / b) :
    (s.card : ℝ) ≤ 1 + Real.pi / ((l : ℝ) * b) := by
  apply card_le_of_det_separated s (bottomVector x y)
    (by exact_mod_cast hl) hb
  · intro r hr
    have hc : (0 : ℝ) ≤ r.1 := by exact_mod_cast (hrows r hr).2.1.first_nonneg
    exact mul_nonneg hc (Real.sqrt_nonneg _)
  · exact hnorm
  · intro p hp q hq hpq
    rw [bottomVector_det x hy]
    have hp' := hrows p hp
    have hq' := hrows q hq
    have hn : p.2 * q.1 - p.1 * q.2 ≠ 0 := by
      intro h
      apply hpq
      apply eq_of_primitive_det_eq_zero hp'.1 hq'.1 hp'.2.1 hq'.2.1
      linarith
    have hdiv : (l : ℤ) ∣ p.2 * q.1 - p.1 * q.2 :=
      dvd_sub (dvd_mul_of_dvd_right hq'.2.2 _) (dvd_mul_of_dvd_left hp'.2.2 _)
    have h := le_abs_of_dvd (by exact_mod_cast hl) hn hdiv
    exact_mod_cast h

theorem card_primitive_bottomRows_height_ge (s : Finset (ℤ × ℤ))
    (x : ℝ) {y b : ℝ} {l : ℕ} (hy : 0 < y) (hb : 0 < b) (hl : 0 < l)
    (hrows : ∀ r ∈ s, IsCoprime r.1 r.2 ∧ PositiveRow r ∧ (l : ℤ) ∣ r.1)
    (hheight : ∀ r ∈ s, b ≤ imageHeight x y r) :
    (s.card : ℝ) ≤ 1 + Real.pi / ((l : ℝ) * b) := by
  apply card_primitive_bottomRows_norm_sq_le s x hy hb hl hrows
  intro r hr
  exact (le_imageHeight_iff_norm_sq_le x hy hb (hrows r hr).2.1).mp (hheight r hr)

def primitiveBottomRows (x y b : ℝ) (l : ℕ) : Set (ℤ × ℤ) :=
  {r | IsCoprime r.1 r.2 ∧ PositiveRow r ∧ (l : ℤ) ∣ r.1 ∧ b ≤ imageHeight x y r}

theorem finite_primitiveBottomRows (x : ℝ) {y b : ℝ} {l : ℕ}
    (hy : 0 < y) (hb : 0 < b) (hl : 0 < l) :
    (primitiveBottomRows x y b l).Finite := by
  by_contra h
  obtain ⟨n, hn⟩ := exists_nat_gt (1 + Real.pi / ((l : ℝ) * b))
  obtain ⟨s, hs, hcard⟩ := Set.Infinite.exists_subset_card_eq h n
  have hc := card_primitive_bottomRows_height_ge s x hy hb hl
    (fun r hr => ⟨(hs hr).1, (hs hr).2.1, (hs hr).2.2.1⟩)
    (fun r hr => (hs hr).2.2.2)
  rw [hcard] at hc
  exact (not_lt_of_ge hc) hn

theorem ncard_primitiveBottomRows_le (x : ℝ) {y b : ℝ} {l : ℕ}
    (hy : 0 < y) (hb : 0 < b) (hl : 0 < l) :
    ((primitiveBottomRows x y b l).ncard : ℝ) ≤ 1 + Real.pi / ((l : ℝ) * b) := by
  classical
  let hs := finite_primitiveBottomRows x hy hb hl
  have hc := card_primitive_bottomRows_height_ge hs.toFinset x hy hb hl
    (fun r hr => ⟨(hs.mem_toFinset.mp hr).1, (hs.mem_toFinset.mp hr).2.1,
      (hs.mem_toFinset.mp hr).2.2.1⟩)
    (fun r hr => (hs.mem_toFinset.mp hr).2.2.2)
  simpa only [Set.ncard_eq_toFinset_card _ hs] using hc

end

end Erdos287.CuspMultiplicity
end
end

-- Source: Erdos287/CuspMultiplicity/Modular.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.CuspMultiplicity

open scoped MatrixGroups

def modularBottomRow (g : SL(2, ℤ)) : ℤ × ℤ := (g 1 0, g 1 1)

theorem isCoprime_modularBottomRow (g : SL(2, ℤ)) :
    IsCoprime (modularBottomRow g).1 (modularBottomRow g).2 := by
  apply isCoprime_bottomRow_of_det_one (a := g 0 0) (b := g 0 1)
  simpa only [Matrix.det_fin_two, modularBottomRow] using g.property

theorem imageHeight_modularBottomRow (g : SL(2, ℤ)) (z : UpperHalfPlane) :
    imageHeight z.re z.im (modularBottomRow g) = (g • z).im := by
  rw [ModularGroup.im_smul_eq_div_normSq, ModularGroup.denom_apply]
  simp [imageHeight, modularBottomRow, Complex.normSq_apply, pow_two]

end Erdos287.CuspMultiplicity
end
end

-- Source: Erdos287/MaassPoincare/Cosets.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.MaassPoincare

open scoped MatrixGroups
open CuspMultiplicity Matrix Matrix.SpecialLinearGroup

noncomputable section

def positiveRepresentative (r : ℤ × ℤ) : ℤ × ℤ := by
  classical
  exact if PositiveRow r then r else (-r.1, -r.2)

lemma positive_positiveRepresentative {r : ℤ × ℤ} (hr : IsCoprime r.1 r.2) :
    PositiveRow (positiveRepresentative r) := by
  have hn : r.1 ≠ 0 ∨ r.2 ≠ 0 := by
    by_contra h
    push Not at h
    obtain ⟨a, b, hab⟩ := hr
    simp [h.1, h.2] at hab
  dsimp [positiveRepresentative]
  split_ifs with hp
  · exact hp
  · simp only [PositiveRow] at hp ⊢
    omega

lemma coprime_positiveRepresentative {r : ℤ × ℤ} (hr : IsCoprime r.1 r.2) :
    IsCoprime (positiveRepresentative r).1 (positiveRepresentative r).2 := by
  dsimp [positiveRepresentative]
  split_ifs
  · exact hr
  · exact hr.neg_neg

def cosetRow (g : SL(2, ℤ)) : ℤ × ℤ := positiveRepresentative (modularBottomRow g)

lemma cosetRow_positive (g : SL(2, ℤ)) : PositiveRow (cosetRow g) :=
  positive_positiveRepresentative (isCoprime_modularBottomRow g)

lemma cosetRow_coprime (g : SL(2, ℤ)) : IsCoprime (cosetRow g).1 (cosetRow g).2 :=
  coprime_positiveRepresentative (isCoprime_modularBottomRow g)

lemma cosetRow_eq_iff (g h : SL(2, ℤ)) :
    cosetRow g = cosetRow h ↔ g 1 0 * h 1 1 - g 1 1 * h 1 0 = 0 := by
  classical
  constructor
  · intro he
    by_cases hg : PositiveRow (modularBottomRow g) <;>
      by_cases hh : PositiveRow (modularBottomRow h) <;>
      simp only [modularBottomRow] at hg hh <;>
      simp only [cosetRow, positiveRepresentative, hg, hh, ↓reduceIte,
        modularBottomRow, Prod.mk.injEq] at he <;> rcases he with ⟨hc, hd⟩ <;>
      nlinarith [congrArg (fun t : ℤ => t * h 1 1) hc,
        congrArg (fun t : ℤ => t * h 1 0) hd]
  · intro he
    apply eq_of_primitive_det_eq_zero (cosetRow_coprime g) (cosetRow_coprime h)
      (cosetRow_positive g) (cosetRow_positive h)
    by_cases hg : PositiveRow (modularBottomRow g) <;>
      by_cases hh : PositiveRow (modularBottomRow h) <;>
      simp only [modularBottomRow] at hg hh <;>
      simp only [cosetRow, positiveRepresentative, hg, hh, ↓reduceIte, modularBottomRow] <;>
      nlinarith

lemma cosetRow_mul_eq {g h : SL(2, ℤ)} (he : cosetRow g = cosetRow h)
    (a : SL(2, ℤ)) : cosetRow (g * a) = cosetRow (h * a) := by
  refine (cosetRow_eq_iff (g * a) (h * a)).2 ?_
  have he' := (cosetRow_eq_iff g h).1 he
  have ha := a.property
  simp only [Matrix.det_fin_two] at ha
  have hm : ∀ (x : SL(2, ℤ)) (i j : Fin 2), (x * a) i j = x i 0 * a 0 j + x i 1 * a 1 j := by
    intro x i j
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  rw [hm g, hm g, hm h, hm h]
  nlinarith

def cuspSetoid (N : ℕ) : Setoid (CongruenceSubgroup.Gamma0 N) :=
  ⟨fun g h => cosetRow g.val = cosetRow h.val,
    ⟨fun _ => rfl, fun h => h.symm, fun h k => h.trans k⟩⟩

abbrev CuspCoset (N : ℕ) := Quotient (cuspSetoid N)

def mkCoset {N : ℕ} (g : CongruenceSubgroup.Gamma0 N) : CuspCoset N :=
  Quotient.mk _ g

def row {N : ℕ} : CuspCoset N → ℤ × ℤ :=
  Quotient.lift (fun g => cosetRow g.val) (fun _ _ h => h)

@[simp] lemma row_mk {N : ℕ} (g : CongruenceSubgroup.Gamma0 N) :
    row (mkCoset g) = cosetRow g.val := rfl

lemma row_injective {N : ℕ} : Function.Injective (row (N := N)) := by
  intro q r
  induction q using Quotient.inductionOn with | h g =>
    induction r using Quotient.inductionOn with | h h =>
      exact fun he => Quotient.sound he

instance {N : ℕ} : Countable (CuspCoset N) :=
  row_injective.countable

def rightEquiv {N : ℕ} (a : CongruenceSubgroup.Gamma0 N) : CuspCoset N ≃ CuspCoset N where
  toFun := Quotient.map (fun g => g * a) (fun _ _ he => cosetRow_mul_eq he a.val)
  invFun := Quotient.map (fun g => g * a⁻¹) (fun _ _ he => cosetRow_mul_eq he a.val⁻¹)
  left_inv q := by
    induction q using Quotient.inductionOn with | h g =>
      change mkCoset ((g * a) * a⁻¹) = mkCoset g
      rw [mul_inv_cancel_right]
  right_inv q := by
    induction q using Quotient.inductionOn with | h g =>
      change mkCoset ((g * a⁻¹) * a) = mkCoset g
      rw [inv_mul_cancel_right]

@[simp] lemma rightEquiv_mk {N : ℕ} (a g : CongruenceSubgroup.Gamma0 N) :
    rightEquiv a (mkCoset g) = mkCoset (g * a) := rfl

lemma exists_translation_of_cosetRow_eq {g h : SL(2, ℤ)}
    (he : cosetRow g = cosetRow h) :
    ∃ n : ℤ, ∀ z : UpperHalfPlane, g • z = (n : ℝ) +ᵥ (h • z) := by
  have hc : (g * h⁻¹) 1 0 = 0 := by
    have he' := (cosetRow_eq_iff g h).1 he
    rw [coe_mul]
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    simpa [SL2_inv_expl, sub_eq_add_neg] using he'
  obtain ⟨n, hn⟩ := ModularGroup.exists_eq_T_zpow_of_c_eq_zero hc
  refine ⟨n, fun z => ?_⟩
  rw [← UpperHalfPlane.modular_T_zpow_smul, ← hn, mul_smul, inv_smul_smul]

end

end Erdos287.MaassPoincare
end
end

-- Source: Erdos287/MaassPoincare/Series.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.MaassPoincare

open scoped MatrixGroups
open CuspMultiplicity Matrix Matrix.SpecialLinearGroup

noncomputable section

def seed (n : ℤ) (φ : ℝ → ℂ) (z : UpperHalfPlane) : ℂ :=
  φ z.im * Complex.exp ((n : ℂ) * (2 * Real.pi * Complex.I) * (z.re : ℂ))

lemma norm_seed (n : ℤ) (φ : ℝ → ℂ) (z : UpperHalfPlane) :
    ‖seed n φ z‖ = ‖φ z.im‖ := by
  have hr : ((n : ℂ) * (2 * Real.pi * Complex.I) * (z.re : ℂ)).re = 0 := by
    simp [Complex.mul_re, Complex.mul_im]
  simp only [seed, norm_mul, Complex.norm_exp, hr, Real.exp_zero, mul_one]

lemma seed_translate (n k : ℤ) (φ : ℝ → ℂ) (z : UpperHalfPlane) :
    seed n φ ((k : ℝ) +ᵥ z) = seed n φ z := by
  unfold seed
  rw [UpperHalfPlane.vadd_im, UpperHalfPlane.vadd_re]
  have he : (n : ℂ) * (2 * Real.pi * Complex.I) * (((k : ℝ) + z.re : ℝ) : ℂ) =
      (n : ℂ) * (2 * Real.pi * Complex.I) * (z.re : ℂ) +
      ((n * k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
  rw [he, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

lemma seed_eq_of_cosetRow_eq (n : ℤ) (φ : ℝ → ℂ) {g h : SL(2, ℤ)}
    (he : cosetRow g = cosetRow h) (z : UpperHalfPlane) :
    seed n φ (g • z) = seed n φ (h • z) := by
  obtain ⟨k, hk⟩ := exists_translation_of_cosetRow_eq he
  rw [hk, seed_translate]

def term {N : ℕ} (n : ℤ) (φ : ℝ → ℂ) (q : CuspCoset N) (z : UpperHalfPlane) : ℂ :=
  Quotient.lift (fun g : CongruenceSubgroup.Gamma0 N => seed n φ (g.val • z))
    (fun _ _ he => seed_eq_of_cosetRow_eq n φ he z) q

@[simp] lemma term_mk {N : ℕ} (n : ℤ) (φ : ℝ → ℂ)
    (g : CongruenceSubgroup.Gamma0 N) (z : UpperHalfPlane) :
    term n φ (mkCoset g) z = seed n φ (g.val • z) := rfl

lemma term_smul {N : ℕ} (n : ℤ) (φ : ℝ → ℂ)
    (a : CongruenceSubgroup.Gamma0 N) (q : CuspCoset N) (z : UpperHalfPlane) :
    term n φ q (a.val • z) = term n φ (rightEquiv a q) z := by
  induction q using Quotient.inductionOn with | h g =>
    change seed n φ (g.val • (a.val • z)) = seed n φ ((g * a).val • z)
    rw [Subgroup.coe_mul, mul_smul]

def series (N : ℕ) (n : ℤ) (φ : ℝ → ℂ) (z : UpperHalfPlane) : ℂ :=
  ∑' q : CuspCoset N, term n φ q z

lemma series_invariant {N : ℕ} (n : ℤ) (φ : ℝ → ℂ)
    (a : CongruenceSubgroup.Gamma0 N) (z : UpperHalfPlane) :
    series N n φ (a.val • z) = series N n φ z := by
  unfold series
  simp_rw [term_smul n φ a]
  exact (rightEquiv a).tsum_eq _

def height {N : ℕ} (q : CuspCoset N) (z : UpperHalfPlane) : ℝ :=
  imageHeight z.re z.im (row q)

lemma imageHeight_cosetRow (g : SL(2, ℤ)) (z : UpperHalfPlane) :
    imageHeight z.re z.im (cosetRow g) = (g • z).im := by
  rw [← imageHeight_modularBottomRow]
  classical
  unfold cosetRow positiveRepresentative
  split_ifs
  · rfl
  · dsimp [imageHeight, modularBottomRow]
    push_cast
    congr 1
    ring

@[simp] lemma height_mk {N : ℕ} (g : CongruenceSubgroup.Gamma0 N) (z : UpperHalfPlane) :
    height (mkCoset g) z = (g.val • z).im := imageHeight_cosetRow g.val z

lemma row_properties {N : ℕ} (q : CuspCoset N) :
    IsCoprime (row q).1 (row q).2 ∧ PositiveRow (row q) ∧ (N : ℤ) ∣ (row q).1 := by
  induction q using Quotient.inductionOn with | h g =>
    refine ⟨cosetRow_coprime g.val, cosetRow_positive g.val, ?_⟩
    have hg : (N : ℤ) ∣ g.val 1 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 g.property
    change (N : ℤ) ∣ (positiveRepresentative (modularBottomRow g.val)).1
    unfold positiveRepresentative
    split_ifs <;> simpa [modularBottomRow] using hg

lemma finite_height_ge {N : ℕ} (hN : 0 < N) (z : UpperHalfPlane)
    {b : ℝ} (hb : 0 < b) : {q : CuspCoset N | b ≤ height q z}.Finite := by
  apply Set.Finite.of_injOn (f := row) (t := primitiveBottomRows z.re z.im b N)
    (fun q hq => ⟨(row_properties q).1, (row_properties q).2.1,
      (row_properties q).2.2, hq⟩) row_injective.injOn
  exact finite_primitiveBottomRows z.re z.im_pos hb hN

lemma term_hasFiniteSupport {N : ℕ} (hN : 0 < N) (n : ℤ) (φ : ℝ → ℂ)
    {b : ℝ} (hb : 0 < b) (hφ : ∀ y, φ y ≠ 0 → b ≤ y) (z : UpperHalfPlane) :
    (Function.support (fun q : CuspCoset N => term n φ q z)).Finite := by
  apply (finite_height_ge hN z hb).subset
  intro q hq
  induction q using Quotient.inductionOn with | h g =>
    change b ≤ height (mkCoset g) z
    rw [height_mk]
    apply hφ
    intro hzero
    apply hq
    change seed n φ (g.val • z) = 0
    simp only [seed, hzero, zero_mul]

lemma summable_norm_term {N : ℕ} (hN : 0 < N) (n : ℤ) (φ : ℝ → ℂ)
    {b : ℝ} (hb : 0 < b) (hφ : ∀ y, φ y ≠ 0 → b ≤ y) (z : UpperHalfPlane) :
    Summable (fun q : CuspCoset N => ‖term n φ q z‖) := by
  apply summable_of_hasFiniteSupport
  change (Function.support (fun q : CuspCoset N => ‖term n φ q z‖)).Finite
  apply (term_hasFiniteSupport hN n φ hb hφ z).subset
  intro q hq hzero
  change term n φ q z = 0 at hzero
  change ‖term n φ q z‖ ≠ 0 at hq
  exact hq (by rw [hzero, norm_zero])

lemma summable_term {N : ℕ} (hN : 0 < N) (n : ℤ) (φ : ℝ → ℂ)
    {b : ℝ} (hb : 0 < b) (hφ : ∀ y, φ y ≠ 0 → b ≤ y) (z : UpperHalfPlane) :
    Summable (fun q : CuspCoset N => term n φ q z) :=
  summable_of_hasFiniteSupport (term_hasFiniteSupport hN n φ hb hφ z)

end

end Erdos287.MaassPoincare
end
end

-- Source: Erdos287/MaassPoincare/LocalFiniteness.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.MaassPoincare

open CuspMultiplicity Topology

def heightNeighborhood (z : UpperHalfPlane) : Set UpperHalfPlane :=
  {w | |w.re - z.re| < z.im / 2 ∧ z.im / 2 < w.im ∧ w.im < 2 * z.im}

lemma heightNeighborhood_mem_nhds (z : UpperHalfPlane) : heightNeighborhood z ∈ 𝓝 z := by
  apply IsOpen.mem_nhds
  · unfold heightNeighborhood
    refine IsOpen.inter (s := {w : UpperHalfPlane | |w.re - z.re| < z.im / 2})
      (t := {w : UpperHalfPlane | z.im / 2 < w.im ∧ w.im < 2 * z.im}) ?_ ?_
    · exact isOpen_lt ((UpperHalfPlane.continuous_re.sub continuous_const).abs) continuous_const
    · exact (isOpen_lt continuous_const UpperHalfPlane.continuous_im).inter
        (isOpen_lt UpperHalfPlane.continuous_im continuous_const)
  · change |z.re - z.re| < z.im / 2 ∧ z.im / 2 < z.im ∧ z.im < 2 * z.im
    simpa using (show (0 : ℝ) < z.im / 2 ∧ z.im / 2 < z.im ∧ z.im < 2 * z.im by
      have := z.im_pos
      constructor <;> [linarith; constructor <;> linarith])

lemma imageHeight_compare {z w : UpperHalfPlane} (hw : w ∈ heightNeighborhood z)
    {r : ℤ × ℤ} (hr : PositiveRow r) :
    imageHeight w.re w.im r / 12 ≤ imageHeight z.re z.im r := by
  let c : ℝ := r.1
  let d : ℝ := r.2
  let Dz := (c * z.re + d) ^ 2 + (c * z.im) ^ 2
  let Dw := (c * w.re + d) ^ 2 + (c * w.im) ^ 2
  have hDz : 0 < Dz := by
    have hh := imageHeight_pos z.re z.im_pos hr
    change 0 < z.im / Dz at hh
    exact (div_pos_iff.mp hh).resolve_right (by intro h; linarith [h.1, z.im_pos]) |>.2
  have hDw : 0 < Dw := by
    have hh := imageHeight_pos w.re w.im_pos hr
    change 0 < w.im / Dw at hh
    exact (div_pos_iff.mp hh).resolve_right (by intro h; linarith [h.1, w.im_pos]) |>.2
  rcases hw with ⟨hx, hy, hy'⟩
  have hx' : (z.re - w.re) ^ 2 ≤ w.im ^ 2 := by
    rcases abs_lt.mp hx with ⟨hx1, hx2⟩
    nlinarith [mul_nonneg (show 0 ≤ w.im - (z.re - w.re) by linarith)
      (show 0 ≤ w.im + (z.re - w.re) by linarith)]
  have hy2 : z.im ^ 2 ≤ 4 * w.im ^ 2 := by
    nlinarith [mul_nonneg (show 0 ≤ 2 * w.im - z.im by linarith)
      (show 0 ≤ 2 * w.im + z.im by linarith [z.im_pos])]
  have hcx := mul_le_mul_of_nonneg_left hx' (sq_nonneg c)
  have hcy := mul_le_mul_of_nonneg_left hy2 (sq_nonneg c)
  have hA : (c * z.re + d) ^ 2 ≤
      2 * (c * w.re + d) ^ 2 + 2 * c ^ 2 * (z.re - w.re) ^ 2 := by
    nlinarith [sq_nonneg ((c * w.re + d) - c * (z.re - w.re))]
  have hD : Dz ≤ 6 * Dw := by dsimp [Dz, Dw]; nlinarith
  change (w.im / Dw) / 12 ≤ z.im / Dz
  rw [div_le_div_iff₀ (by positivity : 0 < (12 : ℝ)) hDz]
  rw [div_mul_eq_mul_div, div_le_iff₀ hDw]
  nlinarith [mul_le_mul_of_nonneg_left hD w.im_pos.le]

lemma locallyFinite_height_ge {N : ℕ} (hN : 0 < N) {b : ℝ} (hb : 0 < b) :
    LocallyFinite (fun q : CuspCoset N => {z : UpperHalfPlane | b ≤ height q z}) := by
  intro z
  refine ⟨heightNeighborhood z, heightNeighborhood_mem_nhds z, ?_⟩
  apply (finite_height_ge hN z (show 0 < b / 12 by positivity)).subset
  intro q hq
  obtain ⟨w, hw, hwz⟩ := hq
  change b / 12 ≤ height q z
  have hh := imageHeight_compare hwz (row_properties q).2.1
  change height q w / 12 ≤ height q z at hh
  exact le_trans (div_le_div_of_nonneg_right hw (by norm_num)) hh

lemma locallyFinite_term_support {N : ℕ} (hN : 0 < N) (n : ℤ) (φ : ℝ → ℂ)
    {b : ℝ} (hb : 0 < b) (hφ : ∀ y, φ y ≠ 0 → b ≤ y) :
    LocallyFinite (fun q : CuspCoset N => Function.support (term n φ q)) := by
  apply (locallyFinite_height_ge hN hb).subset
  intro q z hz
  induction q using Quotient.inductionOn with | h g =>
    change b ≤ height (mkCoset g) z
    rw [height_mk]
    apply hφ
    intro hzero
    apply hz
    change seed n φ (g.val • z) = 0
    simp only [seed, hzero, zero_mul]

end Erdos287.MaassPoincare
end
end

-- Source: Erdos287/MaassPoincare/Continuity.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.MaassPoincare

open scoped MatrixGroups

lemma seed_continuous (n : ℤ) {φ : ℝ → ℂ} (hφ : Continuous φ) : Continuous (seed n φ) := by
  unfold seed
  fun_prop

lemma term_continuous {N : ℕ} (n : ℤ) {φ : ℝ → ℂ} (hφ : Continuous φ)
    (q : CuspCoset N) : Continuous (term n φ q) := by
  induction q using Quotient.inductionOn with | h g =>
    change Continuous (fun z => seed n φ ((g.val : GL (Fin 2) ℝ) • z))
    exact (seed_continuous n hφ).comp (continuous_const_smul _)

lemma series_continuous {N : ℕ} (hN : 0 < N) (n : ℤ) {φ : ℝ → ℂ}
    (hφ : Continuous φ) {b : ℝ} (hb : 0 < b) (hcut : ∀ y, φ y ≠ 0 → b ≤ y) :
    Continuous (series N n φ) := by
  have he : series N n φ = fun z => ∑ᶠ q : CuspCoset N, term n φ q z := by
    funext z
    exact tsum_eq_finsum (term_hasFiniteSupport hN n φ hb hcut z)
  rw [he]
  exact continuous_finsum (term_continuous n hφ) (locallyFinite_term_support hN n φ hb hcut)

lemma finite_terms_on_compact {N : ℕ} (hN : 0 < N) (n : ℤ) (φ : ℝ → ℂ)
    {b : ℝ} (hb : 0 < b) (hφ : ∀ y, φ y ≠ 0 → b ≤ y)
    {K : Set UpperHalfPlane} (hK : IsCompact K) :
    {q : CuspCoset N | (Function.support (term n φ q) ∩ K).Nonempty}.Finite :=
  (locallyFinite_term_support hN n φ hb hφ).finite_nonempty_inter_compact hK

end Erdos287.MaassPoincare
end
end

-- Source: Erdos287/MaassPoincare/CuspInfinity.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.MaassPoincare

open scoped MatrixGroups
open CuspMultiplicity

def identityCoset (N : ℕ) : CuspCoset N := mkCoset 1

@[simp] lemma row_identityCoset (N : ℕ) : row (identityCoset N) = (0, 1) := by
  simp only [identityCoset, row_mk, cosetRow, positiveRepresentative]
  norm_num [modularBottomRow, PositiveRow]

lemma eq_identityCoset_iff {N : ℕ} (q : CuspCoset N) :
    q = identityCoset N ↔ (row q).1 = 0 := by
  constructor
  · intro he
    rw [he, row_identityCoset]
  · intro hc
    apply row_injective
    rw [row_identityCoset]
    apply Prod.ext hc
    have hp := (row_properties q).1
    have hpos := (row_properties q).2.1
    rw [hc] at hp
    obtain ⟨a, d, hd⟩ := hp
    have hu : IsUnit (row q).2 := IsUnit.of_mul_eq_one d (by simpa [mul_comm] using hd)
    have habs := Int.isUnit_iff_abs_eq.mp hu
    have hdpos : 0 < (row q).2 := by
      rcases hpos with hpos | ⟨_, hpos⟩
      · omega
      · exact hpos
    simpa [abs_of_pos hdpos] using habs

end Erdos287.MaassPoincare
end
end

-- Source: Erdos287/MaassPoincare/CompactSeed.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.MaassPoincare

open scoped MatrixGroups ContDiff

noncomputable section

def heightBump : ContDiffBump (2 : ℝ) where
  rIn := 1 / 4
  rOut := 1 / 2
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

def compactSeed (y : ℝ) : ℂ := heightBump y

lemma compactSeed_support {y : ℝ} (hy : compactSeed y ≠ 0) : 3 / 2 ≤ y ∧ y ≤ 5 / 2 := by
  have hy' : heightBump y ≠ 0 := by simpa only [compactSeed, ne_eq, Complex.ofReal_eq_zero] using hy
  have hm : y ∈ Function.support heightBump := hy'
  rw [ContDiffBump.support_eq] at hm
  have hh : |y - 2| < 1 / 2 := by simpa only [heightBump, Metric.mem_ball, Real.dist_eq] using hm
  rcases abs_lt.mp hh with ⟨hlo, hhi⟩
  constructor <;> linarith

end

end Erdos287.MaassPoincare
end
end

-- Source: Erdos287/MaassPoincare/Unfolding.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.MaassPoincare

open scoped MatrixGroups Pointwise
open MeasureTheory

noncomputable section

def representative {N : ℕ} (q : CuspCoset N) : CongruenceSubgroup.Gamma0 N := q.out

lemma term_representative {N : ℕ} (n : ℤ) (φ : ℝ → ℂ)
    (q : CuspCoset N) (z : UpperHalfPlane) :
    term n φ q z = seed n φ ((representative q).val • z) := by
  have he : mkCoset (representative q) = q := Quotient.out_eq q
  calc
    term n φ q z = term n φ (mkCoset (representative q)) z := congrArg (fun r => term n φ r z) he.symm
    _ = seed n φ ((representative q).val • z) := rfl

lemma modular_measurePreserving (g : SL(2, ℤ)) :
    MeasurePreserving (g • · : UpperHalfPlane → UpperHalfPlane) volume volume := by
  change MeasurePreserving
    (Matrix.SpecialLinearGroup.mapGL ℝ g • · : UpperHalfPlane → UpperHalfPlane) volume volume
  exact measurePreserving_smul _ _

lemma modular_measurableEmbedding (g : SL(2, ℤ)) :
    MeasurableEmbedding (g • · : UpperHalfPlane → UpperHalfPlane) := by
  change MeasurableEmbedding
    (Matrix.SpecialLinearGroup.mapGL ℝ g • · : UpperHalfPlane → UpperHalfPlane)
  exact measurableEmbedding_const_smul _

lemma integral_term_mul {N : ℕ} (n : ℤ) (φ : ℝ → ℂ) (q : CuspCoset N)
    (F : UpperHalfPlane → ℂ)
    (hF : ∀ (g : CongruenceSubgroup.Gamma0 N) z, F (g.val • z) = F z)
    (K : Set UpperHalfPlane) :
    (∫ z in K, term n φ q z * F z) =
      ∫ z in (representative q).val • K, seed n φ z * F z := by
  have hchange := (modular_measurePreserving (representative q).val).setIntegral_image_emb
    (modular_measurableEmbedding (representative q).val) (fun z => seed n φ z * F z) K
  rw [Set.image_smul] at hchange
  rw [hchange]
  congr 1
  funext z
  rw [term_representative, hF]

end

end Erdos287.MaassPoincare
end
end

-- Source: Erdos287/MaassPoincare/GlobalUnfolding.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.MaassPoincare

open scoped MatrixGroups Pointwise
open MeasureTheory

lemma integral_series_mul {N : ℕ} (n : ℤ) (φ : ℝ → ℂ) (F : UpperHalfPlane → ℂ)
    (hF : ∀ (g : CongruenceSubgroup.Gamma0 N) z, F (g.val • z) = F z)
    (D : Set UpperHalfPlane)
    (hint : ∀ q : CuspCoset N, IntegrableOn (fun z => term n φ q z * F z) D)
    (habs : Summable (fun q : CuspCoset N => ∫ z in D, ‖term n φ q z * F z‖)) :
    (∫ z in D, series N n φ z * F z) =
      ∑' q : CuspCoset N, ∫ z in (representative q).val • D, seed n φ z * F z := by
  have hsum := integral_tsum_of_summable_integral_norm hint habs
  calc
    (∫ z in D, series N n φ z * F z) =
        ∫ z in D, ∑' q : CuspCoset N, term n φ q z * F z := by
      congr 1
      funext z
      exact (tsum_mul_right : (∑' q : CuspCoset N, term n φ q z * F z) =
        (∑' q : CuspCoset N, term n φ q z) * F z).symm
    _ = ∑' q : CuspCoset N, ∫ z in D, term n φ q z * F z := hsum.symm
    _ = ∑' q : CuspCoset N, ∫ z in (representative q).val • D, seed n φ z * F z := by
      apply tsum_congr
      intro q
      exact integral_term_mul n φ q F hF D

end Erdos287.MaassPoincare
end
end

-- Source: Erdos287/MaassPoincare/EffectiveGroup.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.MaassPoincare

open scoped MatrixGroups
open Matrix Matrix.SpecialLinearGroup MeasureTheory

def modularProjective : SL(2, ℤ) →* PGL(2, ℝ) :=
  ProjGenLinGroup.mk.comp (Matrix.SpecialLinearGroup.mapGL ℝ)

lemma modularProjective_smul (g : SL(2, ℤ)) (z : UpperHalfPlane) :
    modularProjective g • z = g • z := by
  change ProjGenLinGroup.mk (Matrix.SpecialLinearGroup.mapGL ℝ g) • z = g • z
  rw [UpperHalfPlane.pglMk_smul]
  rfl

lemma modularProjective_neg (g : SL(2, ℤ)) : modularProjective (-g) = modularProjective g := by
  apply FaithfulSMul.eq_of_smul_eq_smul (α := UpperHalfPlane)
  intro z
  rw [modularProjective_smul, modularProjective_smul, ModularGroup.SL_neg_smul]

lemma modularProjective_eq_one_iff (g : SL(2, ℤ)) :
    modularProjective g = 1 ↔ g = 1 ∨ g = -1 := by
  constructor
  · intro hg
    let z : UpperHalfPlane := ⟨⟨0, 2⟩, by norm_num⟩
    have hz : z ∈ ModularGroup.fdo := by norm_num [ModularGroup.fdo, z, Complex.normSq_apply]
    have hact : g • z = z := by rw [← modularProjective_smul, hg, one_smul]
    exact ModularGroup.eq_one_or_neg_one_of_mem_fdo_mem_fdo hz (by rw [hact]; exact hz)
  · rintro (rfl | rfl)
    · exact map_one _
    · rw [modularProjective_neg, map_one]

def effectiveModular : Subgroup PGL(2, ℝ) := modularProjective.range

def effectiveProjection : SL(2, ℤ) →* effectiveModular := modularProjective.rangeRestrict

lemma effectiveProjection_surjective : Function.Surjective effectiveProjection :=
  MonoidHom.rangeRestrict_surjective _

@[simp] lemma effectiveProjection_smul (g : SL(2, ℤ)) (z : UpperHalfPlane) :
    effectiveProjection g • z = g • z := modularProjective_smul g z

def effectiveGamma0 (N : ℕ) : Subgroup effectiveModular :=
  (CongruenceSubgroup.Gamma0 N).map effectiveProjection

noncomputable def effectiveRepresentative (g : effectiveModular) : SL(2, ℤ) :=
  (effectiveProjection_surjective g).choose

lemma effectiveRepresentative_spec (g : effectiveModular) :
    effectiveProjection (effectiveRepresentative g) = g :=
  (effectiveProjection_surjective g).choose_spec

lemma effectiveRepresentative_smul (g : effectiveModular) (z : UpperHalfPlane) :
    effectiveRepresentative g • z = g • z := by
  rw [← effectiveProjection_smul, effectiveRepresentative_spec]

instance : Countable effectiveModular := by
  have : Countable (Matrix (Fin 2) (Fin 2) ℤ) :=
    inferInstanceAs (Countable (Fin 2 → Fin 2 → ℤ))
  have : Countable SL(2, ℤ) := Subtype.val_injective.countable
  exact effectiveProjection_surjective.countable

instance : ContinuousConstSMul effectiveModular UpperHalfPlane where
  continuous_const_smul g := by
    have he : (fun z : UpperHalfPlane => g • z) = fun z => effectiveRepresentative g • z :=
      funext (fun z => (effectiveRepresentative_smul g z).symm)
    rw [he]
    change Continuous (fun z : UpperHalfPlane =>
      Matrix.SpecialLinearGroup.mapGL ℝ (effectiveRepresentative g) • z)
    exact continuous_const_smul _

lemma effective_measurePreserving (g : effectiveModular) :
    MeasurePreserving (g • · : UpperHalfPlane → UpperHalfPlane) volume volume := by
  have he : (fun z : UpperHalfPlane => g • z) = fun z => effectiveRepresentative g • z :=
    funext (fun z => (effectiveRepresentative_smul g z).symm)
  rw [he]
  exact modular_measurePreserving _

instance : SMulInvariantMeasure effectiveModular UpperHalfPlane volume where
  measure_preimage_smul g _ hs := (effective_measurePreserving g).measure_preimage hs.nullMeasurableSet

instance (N : ℕ) [NeZero N] : (effectiveGamma0 N).FiniteIndex :=
  Subgroup.FiniteIndex.map_of_surjective (CongruenceSubgroup.Gamma0 N) effectiveProjection_surjective

end Erdos287.MaassPoincare
end
end

-- Source: Erdos287/MaassPoincare/ModularBoundary.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.MaassPoincare

open MeasureTheory Set
open scoped MatrixGroups

lemma hyperbolic_null_preimage {s : Set ℂ} (hs : volume s = 0) :
    volume (((↑) : UpperHalfPlane → ℂ) ⁻¹' s) = 0 := by
  have hbase : (volume.comap ((↑) : UpperHalfPlane → ℂ)) (((↑) : UpperHalfPlane → ℂ) ⁻¹' s) = 0 := by
    rw [UpperHalfPlane.measurableEmbedding_coe.comap_apply]
    exact measure_mono_null (image_preimage_subset _ _) hs
  rw [UpperHalfPlane.volume_def]
  exact (withDensity_absolutelyContinuous _ _) hbase

lemma complex_re_fiber_null (a : ℝ) : volume {z : ℂ | z.re = a} = 0 := by
  have he : {z : ℂ | z.re = a} =
      Complex.measurableEquivRealProd ⁻¹' ({a} ×ˢ (univ : Set ℝ)) := by ext z; simp
  have hp : MeasurableSet (({a} : Set ℝ) ×ˢ (univ : Set ℝ)) :=
    (measurableSet_singleton a).prod MeasurableSet.univ
  rw [he, Complex.volume_preserving_equiv_real_prod.measure_preimage hp.nullMeasurableSet]
  simp [Measure.volume_eq_prod, Measure.prod_prod]

lemma modular_boundary_null : volume (ModularGroup.fd \ ModularGroup.fdo) = 0 := by
  let C : Set UpperHalfPlane := ((↑) : UpperHalfPlane → ℂ) ⁻¹' Metric.sphere (0 : ℂ) 1
  let L (a : ℝ) : Set UpperHalfPlane := ((↑) : UpperHalfPlane → ℂ) ⁻¹' {z : ℂ | z.re = a}
  have hC : volume C = 0 := hyperbolic_null_preimage (Measure.addHaar_sphere volume (0 : ℂ) 1)
  have hL (a : ℝ) : volume (L a) = 0 := hyperbolic_null_preimage (complex_re_fiber_null a)
  apply measure_mono_null (t := (C ∪ L (1 / 2)) ∪ L (-1 / 2))
  · intro z hz
    rcases hz with ⟨hfd, hfdo⟩
    rcases hfd with ⟨hnorm, hre⟩
    by_cases hn : Complex.normSq (z : ℂ) = 1
    · apply Or.inl; apply Or.inl
      change (z : ℂ) ∈ Metric.sphere (0 : ℂ) 1
      simp only [Metric.mem_sphere, dist_zero_right]
      rw [Complex.normSq_eq_norm_sq] at hn
      nlinarith [norm_nonneg (z : ℂ)]
    · have ha : |z.re| = 1 / 2 := by
        by_contra hne
        exact hfdo ⟨lt_of_le_of_ne hnorm (Ne.symm hn), lt_of_le_of_ne hre hne⟩
      rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 2)).mp ha with he | he
      · exact Or.inl (Or.inr he)
      · exact Or.inr (by change z.re = -1 / 2; linarith)
  · exact measure_union_null (measure_union_null hC (hL _)) (hL _)

lemma effectiveModular_ae_covers :
    ∀ᵐ z : UpperHalfPlane ∂volume, ∃ g : effectiveModular, g • z ∈ ModularGroup.fdo := by
  have : Countable (Matrix (Fin 2) (Fin 2) ℤ) :=
    inferInstanceAs (Countable (Fin 2 → Fin 2 → ℤ))
  have : Countable SL(2, ℤ) := Subtype.val_injective.countable
  let B : Set UpperHalfPlane :=
    ⋃ g : SL(2, ℤ), (fun z : UpperHalfPlane => g • z) ⁻¹' (ModularGroup.fd \ ModularGroup.fdo)
  have hB : volume B = 0 := by
    apply measure_iUnion_null
    intro g
    rw [(modular_measurePreserving g).measure_preimage
      (ModularGroup.isClosed_fd.measurableSet.diff ModularGroup.isOpen_fdo.measurableSet).nullMeasurableSet]
    exact modular_boundary_null
  have hae : ∀ᵐ z : UpperHalfPlane ∂volume, z ∉ B := by
    simpa only [ae_iff, not_not, Set.ofPred_mem_eq] using hB
  filter_upwards [hae] with z hz
  obtain ⟨g, hg⟩ := ModularGroup.exists_smul_mem_fd z
  refine ⟨effectiveProjection g, ?_⟩
  rw [effectiveProjection_smul]
  by_contra h
  exact hz (mem_iUnion.mpr ⟨g, ⟨hg, h⟩⟩)

end Erdos287.MaassPoincare
end
end

-- Source: Erdos287/MaassPoincare/ModularDomain.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.MaassPoincare

open MeasureTheory Set
open scoped Pointwise

lemma effective_fdo_unique (g : effectiveModular) (z : UpperHalfPlane)
    (hz : z ∈ ModularGroup.fdo) (hg : g • z ∈ ModularGroup.fdo) : g = 1 := by
  have hh : effectiveRepresentative g • z ∈ ModularGroup.fdo := by
    rw [effectiveRepresentative_smul]
    exact hg
  have hsign := ModularGroup.eq_one_or_neg_one_of_mem_fdo_mem_fdo hz hh
  have hp := (modularProjective_eq_one_iff (effectiveRepresentative g)).2 hsign
  have he : effectiveProjection (effectiveRepresentative g) = 1 := Subtype.ext hp
  rwa [effectiveRepresentative_spec] at he

end Erdos287.MaassPoincare
end
end

-- Source: Erdos287/MaassPoincare/CongruenceDomain.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.MaassPoincare

open MeasureTheory Set
open scoped Pointwise

noncomputable section

abbrev CongruenceCoset (N : ℕ) := Quotient (QuotientGroup.rightRel (effectiveGamma0 N))

def congruenceClass {N : ℕ} (g : effectiveModular) : CongruenceCoset N := Quotient.mk _ g

instance (N : ℕ) : Countable (CongruenceCoset N) :=
  Quotient.mk_surjective.countable

instance (N : ℕ) [NeZero N] : Finite (CongruenceCoset N) :=
  (QuotientGroup.quotientRightRelEquivQuotientLeftRel (effectiveGamma0 N)).finite_iff.mpr inferInstance

def congruenceDomain (N : ℕ) : Set UpperHalfPlane :=
  ⋃ q : CongruenceCoset N, q.out • ModularGroup.fdo

lemma isOpen_congruenceDomain (N : ℕ) : IsOpen (congruenceDomain N) :=
  isOpen_iUnion (fun q => ModularGroup.isOpen_fdo.smul q.out)

lemma congruenceDomain_unique {N : ℕ} (h : effectiveGamma0 N) (z : UpperHalfPlane)
    (hz : z ∈ congruenceDomain N) (hhz : h • z ∈ congruenceDomain N) : h = 1 := by
  obtain ⟨p, hp⟩ := mem_iUnion.mp hz
  obtain ⟨w, hw, rfl⟩ := hp
  obtain ⟨q, hq⟩ := mem_iUnion.mp hhz
  obtain ⟨v, hv, he⟩ := hq
  change q.out • v = (h : effectiveModular) • (p.out • w) at he
  have hact : (q.out⁻¹ * (h : effectiveModular) * p.out) • w = v := by
    simp only [mul_smul]
    rw [← he, inv_smul_smul]
  have heff := effective_fdo_unique (q.out⁻¹ * (h : effectiveModular) * p.out) w hw
    (by rw [hact]; exact hv)
  have hrep : (h : effectiveModular) * p.out = q.out := by
    have ht := congrArg (fun a : effectiveModular => q.out * a) heff
    simpa only [mul_assoc, mul_inv_cancel_left, mul_one] using ht
  have hpq : p = q := by
    calc
      p = congruenceClass p.out := (Quotient.out_eq p).symm
      _ = congruenceClass q.out := by
        apply Quotient.sound
        apply QuotientGroup.rightRel_apply.mpr
        rw [← hrep, mul_inv_cancel_right]
        exact h.property
      _ = q := Quotient.out_eq q
  cases hpq
  have hh : (h : effectiveModular) = 1 := by
    exact mul_right_cancel (show (h : effectiveModular) * p.out = 1 * p.out by simpa using hrep)
  exact Subtype.ext hh

lemma congruenceDomain_ae_covers (N : ℕ) :
    ∀ᵐ z : UpperHalfPlane ∂volume, ∃ h : effectiveGamma0 N, h • z ∈ congruenceDomain N := by
  filter_upwards [effectiveModular_ae_covers] with z hz
  obtain ⟨g, hg⟩ := hz
  let q : CongruenceCoset N := congruenceClass g⁻¹
  have he : congruenceClass (N := N) g⁻¹ = congruenceClass q.out := (Quotient.out_eq q).symm
  have hmem : q.out * g ∈ effectiveGamma0 N := by
    have hr := QuotientGroup.rightRel_apply.mp (Quotient.exact he)
    simpa only [inv_inv] using hr
  let h : effectiveGamma0 N := ⟨q.out * g, hmem⟩
  refine ⟨h, mem_iUnion.mpr ⟨q, ?_⟩⟩
  exact ⟨g • z, hg, by simp only [h, Subgroup.mk_smul, mul_smul]⟩

lemma isFundamentalDomain_congruenceDomain (N : ℕ) :
    IsFundamentalDomain (effectiveGamma0 N) (congruenceDomain N) volume := by
  apply IsFundamentalDomain.mk'' (isOpen_congruenceDomain N).measurableSet.nullMeasurableSet
    (congruenceDomain_ae_covers N)
  · intro h hh
    apply Disjoint.aedisjoint
    apply Set.disjoint_left.mpr
    intro z hz hz'
    obtain ⟨w, hw, rfl⟩ := hz
    exact hh (congruenceDomain_unique h w hw hz')
  · intro h
    exact (measurePreserving_smul h volume).quasiMeasurePreserving

end

end Erdos287.MaassPoincare
end
end

-- Source: Erdos287/MaassPoincare/Parabolic.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.MaassPoincare

open scoped MatrixGroups
open Matrix Matrix.SpecialLinearGroup

def infinitySubgroup (N : ℕ) : Subgroup (CongruenceSubgroup.Gamma0 N) where
  carrier := {g | g.val 1 0 = 0}
  one_mem' := by norm_num
  mul_mem' {g h} hg hh := by
    change g.val 1 0 = 0 at hg
    change h.val 1 0 = 0 at hh
    change (g.val * h.val) 1 0 = 0
    rw [coe_mul]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, hg, hh, mul_zero, zero_mul, zero_add]
  inv_mem' {g} hg := by
    change g.val⁻¹ 1 0 = 0
    simp only [SL2_inv_expl, Matrix.SpecialLinearGroup.coe_mk, Matrix.of_apply, cons_val_one, cons_val_zero, neg_eq_zero]
    exact hg

lemma cuspSetoid_iff_parabolic {N : ℕ} (g h : CongruenceSubgroup.Gamma0 N) :
    cuspSetoid N g h ↔ h * g⁻¹ ∈ infinitySubgroup N := by
  change cosetRow g.val = cosetRow h.val ↔ (h.val * g.val⁻¹) 1 0 = 0
  rw [cosetRow_eq_iff]
  have hm := (Matrix.two_mul_expl h.val.val (g.val⁻¹).val).2.2.1
  change _ ↔ (h.val.val * (g.val⁻¹).val) 1 0 = 0
  rw [hm]
  simp only [SL2_inv_expl, Matrix.SpecialLinearGroup.coe_mk, Matrix.of_apply, cons_val_zero, cons_val_one, mul_neg]
  constructor <;> intro he <;> nlinarith

end Erdos287.MaassPoincare
end
end

-- Source: Erdos287/MaassPoincare/BottomRows.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.MaassPoincare

open scoped MatrixGroups
open CuspMultiplicity Matrix Matrix.SpecialLinearGroup

noncomputable section

def PrimitiveRow (N : ℕ) :=
  {r : ℤ × ℤ // IsCoprime r.1 r.2 ∧ PositiveRow r ∧ (N : ℤ) ∣ r.1}

lemma exists_matrix_of_primitive_row {N : ℕ} (r : PrimitiveRow N) :
    ∃ g : CongruenceSubgroup.Gamma0 N, modularBottomRow g.val = r.val := by
  obtain ⟨a, b, hab⟩ := r.property.1
  let A : Matrix (Fin 2) (Fin 2) ℤ := !![b, -a; r.val.1, r.val.2]
  have hdet : A.det = 1 := by
    simp only [A, Matrix.det_fin_two_of]
    nlinarith
  let g : SL(2, ℤ) := ⟨A, hdet⟩
  have hlevel : g ∈ CongruenceSubgroup.Gamma0 N := by
    change (r.val.1 : ZMod N) = 0
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 r.property.2.2
  exact ⟨⟨g, hlevel⟩, rfl⟩

def matrixOfRow {N : ℕ} (r : PrimitiveRow N) : CongruenceSubgroup.Gamma0 N :=
  (exists_matrix_of_primitive_row r).choose

@[simp] lemma matrixOfRow_bottomRow {N : ℕ} (r : PrimitiveRow N) :
    modularBottomRow (matrixOfRow r).val = r.val :=
  (exists_matrix_of_primitive_row r).choose_spec

lemma matrixOfRow_cosetRow {N : ℕ} (r : PrimitiveRow N) :
    cosetRow (matrixOfRow r).val = r.val := by
  unfold cosetRow
  rw [matrixOfRow_bottomRow]
  simp only [positiveRepresentative, r.property.2.1, ↓reduceIte]

def primitiveRowEquiv (N : ℕ) : CuspCoset N ≃ PrimitiveRow N where
  toFun q := ⟨row q, row_properties q⟩
  invFun r := mkCoset (matrixOfRow r)
  left_inv q := by
    apply row_injective
    exact matrixOfRow_cosetRow _
  right_inv r := by
    apply Subtype.ext
    exact matrixOfRow_cosetRow r

end

end Erdos287.MaassPoincare
end
end

-- Source: Erdos287/MaassPoincare/Translation.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.MaassPoincare

open scoped MatrixGroups
open CuspMultiplicity Matrix Matrix.SpecialLinearGroup

def translation (N : ℕ) (k : ℤ) : CongruenceSubgroup.Gamma0 N :=
  ⟨ModularGroup.T ^ k, by simp [CongruenceSubgroup.Gamma0_mem, ModularGroup.coe_T_zpow]⟩

def shiftRow {N : ℕ} (r : PrimitiveRow N) (k : ℤ) : PrimitiveRow N :=
  ⟨(r.val.1, r.val.2 + r.val.1 * k), by
    refine ⟨?_, ?_, r.property.2.2⟩
    · obtain ⟨a, b, hab⟩ := r.property.1
      refine ⟨a - b * k, b, ?_⟩
      nlinarith
    · rcases r.property.2.1 with hc | ⟨hc, hd⟩
      · exact Or.inl hc
      · exact Or.inr ⟨hc, by simpa [hc] using hd⟩⟩

lemma modularBottomRow_mul_translation (g : SL(2, ℤ)) (k : ℤ) :
    modularBottomRow (g * ModularGroup.T ^ k) =
      (g 1 0, g 1 1 + g 1 0 * k) := by
  simp [modularBottomRow, coe_mul, ModularGroup.coe_T_zpow, Matrix.mul_apply, Fin.sum_univ_two,
    (add_comm)]

lemma seed_matrixOfRow_shift {N : ℕ} (n : ℤ) (φ : ℝ → ℂ) (r : PrimitiveRow N) (k : ℤ)
    (z : UpperHalfPlane) :
    seed n φ ((matrixOfRow (shiftRow r k)).val • z) =
      seed n φ ((matrixOfRow r).val • ((k : ℝ) +ᵥ z)) := by
  have hb : modularBottomRow ((matrixOfRow r).val * ModularGroup.T ^ k) = (shiftRow r k).val := by
    rw [modularBottomRow_mul_translation]
    have hh := matrixOfRow_bottomRow r
    have hc := congrArg Prod.fst hh
    have hd := congrArg Prod.snd hh
    change (matrixOfRow r).val 1 0 = r.val.1 at hc
    change (matrixOfRow r).val 1 1 = r.val.2 at hd
    simp only [hc, hd, shiftRow]
  have he : cosetRow (matrixOfRow (shiftRow r k)).val =
      cosetRow ((matrixOfRow r).val * ModularGroup.T ^ k) := by
    simp only [cosetRow, matrixOfRow_bottomRow, hb]
  have hh := seed_eq_of_cosetRow_eq n φ he z
  rwa [mul_smul, UpperHalfPlane.modular_T_zpow_smul] at hh

end Erdos287.MaassPoincare
end
end

-- Source: Erdos287/MaassPoincare/EffectiveCusp.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.MaassPoincare

open scoped MatrixGroups
open Matrix MeasureTheory

def gammaEffectiveProjection (N : ℕ) : CongruenceSubgroup.Gamma0 N →* effectiveGamma0 N where
  toFun g := ⟨effectiveProjection g.val, ⟨g.val, g.property, rfl⟩⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' _g _h := Subtype.ext (map_mul _ _ _)

lemma gammaEffectiveProjection_surjective (N : ℕ) : Function.Surjective (gammaEffectiveProjection N) := by
  rintro ⟨h, ⟨g, hg, he⟩⟩
  exact ⟨⟨g, hg⟩, Subtype.ext he⟩

@[simp] lemma gammaEffectiveProjection_smul {N : ℕ} (g : CongruenceSubgroup.Gamma0 N) (z : UpperHalfPlane) :
    gammaEffectiveProjection N g • z = g.val • z := effectiveProjection_smul g.val z

lemma gammaEffectiveProjection_ker_le (N : ℕ) :
    (gammaEffectiveProjection N).ker ≤ infinitySubgroup N := by
  intro g hg
  have he : gammaEffectiveProjection N g = 1 := hg
  have hp := congrArg (fun h : effectiveGamma0 N => h.val.val) he
  have hsign := (modularProjective_eq_one_iff g.val).1 hp
  change g.val 1 0 = 0
  rcases hsign with hsign | hsign <;> rw [hsign] <;> simp

instance (N : ℕ) : ContinuousConstSMul (effectiveGamma0 N) UpperHalfPlane where
  continuous_const_smul g := by
    change Continuous (fun z : UpperHalfPlane => (g : effectiveModular) • z)
    exact continuous_const_smul _

def effectiveInfinity (N : ℕ) : Subgroup (effectiveGamma0 N) :=
  (infinitySubgroup N).map (gammaEffectiveProjection N)

instance (N : ℕ) : ContinuousConstSMul (effectiveInfinity N) UpperHalfPlane where
  continuous_const_smul g := by
    change Continuous (fun z : UpperHalfPlane => (g : effectiveGamma0 N) • z)
    exact continuous_const_smul _

lemma effectiveInfinity_comap (N : ℕ) :
    (effectiveInfinity N).comap (gammaEffectiveProjection N) = infinitySubgroup N :=
  Subgroup.comap_map_eq_self (gammaEffectiveProjection_ker_le N)

lemma effectiveInfinity_exists_translation {N : ℕ} (h : effectiveInfinity N) :
    ∃ k : ℤ, ∀ z : UpperHalfPlane, h • z = (k : ℝ) +ᵥ z := by
  obtain ⟨g, hg, he⟩ := h.property
  have hc : g.val 1 0 = 0 := hg
  obtain ⟨k, hk⟩ := ModularGroup.exists_eq_T_zpow_of_c_eq_zero hc
  refine ⟨k, fun z => ?_⟩
  change h.val • z = _
  rw [← he, gammaEffectiveProjection_smul, hk, UpperHalfPlane.modular_T_zpow_smul]

def infinityTranslation (N : ℕ) (k : ℤ) : effectiveInfinity N :=
  ⟨gammaEffectiveProjection N (translation N k),
    ⟨translation N k, by simp [infinitySubgroup, translation, ModularGroup.coe_T_zpow], rfl⟩⟩

@[simp] lemma infinityTranslation_smul (N : ℕ) (k : ℤ) (z : UpperHalfPlane) :
    infinityTranslation N k • z = (k : ℝ) +ᵥ z := by
  change gammaEffectiveProjection N (translation N k) • z = _
  rw [gammaEffectiveProjection_smul]
  exact UpperHalfPlane.modular_T_zpow_smul z k

abbrev EffectiveCuspCoset (N : ℕ) := Quotient (QuotientGroup.rightRel (effectiveInfinity N))

def effectiveCuspMap {N : ℕ} : CuspCoset N → EffectiveCuspCoset N :=
  Quotient.map (gammaEffectiveProjection N) (fun g h he => by
    apply QuotientGroup.rightRel_apply.mpr
    change gammaEffectiveProjection N h * (gammaEffectiveProjection N g)⁻¹ ∈ effectiveInfinity N
    rw [← map_inv, ← map_mul]
    exact ⟨h * g⁻¹, (cuspSetoid_iff_parabolic g h).1 he, rfl⟩)

lemma effectiveCuspMap_injective {N : ℕ} : Function.Injective (effectiveCuspMap (N := N)) := by
  intro q r
  induction q using Quotient.inductionOn with | h g =>
    induction r using Quotient.inductionOn with | h h =>
      intro he
      have hr := QuotientGroup.rightRel_apply.mp (Quotient.exact he)
      change gammaEffectiveProjection N h * (gammaEffectiveProjection N g)⁻¹ ∈ effectiveInfinity N at hr
      rw [← map_inv, ← map_mul] at hr
      have hh : h * g⁻¹ ∈ infinitySubgroup N := by
        change h * g⁻¹ ∈ (effectiveInfinity N).comap (gammaEffectiveProjection N) at hr
        rwa [effectiveInfinity_comap] at hr
      exact Quotient.sound ((cuspSetoid_iff_parabolic g h).2 hh)

lemma effectiveCuspMap_surjective {N : ℕ} : Function.Surjective (effectiveCuspMap (N := N)) := by
  intro q
  induction q using Quotient.inductionOn with | h h =>
    obtain ⟨g, hg⟩ := gammaEffectiveProjection_surjective N h
    refine ⟨mkCoset g, ?_⟩
    change Quotient.mk _ (gammaEffectiveProjection N g) = Quotient.mk _ h
    rw [hg]

noncomputable def effectiveCuspEquiv (N : ℕ) : CuspCoset N ≃ EffectiveCuspCoset N :=
  Equiv.ofBijective effectiveCuspMap ⟨effectiveCuspMap_injective, effectiveCuspMap_surjective⟩

instance (N : ℕ) : Countable (EffectiveCuspCoset N) := effectiveCuspMap_surjective.countable

end Erdos287.MaassPoincare
end
end

-- Source: Erdos287/MaassPoincare/StandardStrip.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.MaassPoincare

open MeasureTheory Set
open scoped Pointwise

def standardStrip : Set UpperHalfPlane := {z | 0 ≤ z.re ∧ z.re < 1}

lemma measurableSet_standardStrip : MeasurableSet standardStrip :=
  (isClosed_le continuous_const UpperHalfPlane.continuous_re).measurableSet.inter
    (isOpen_lt UpperHalfPlane.continuous_re continuous_const).measurableSet

lemma standardStrip_covers (N : ℕ) (z : UpperHalfPlane) :
    ∃ h : effectiveInfinity N, h • z ∈ standardStrip := by
  refine ⟨infinityTranslation N (-⌊z.re⌋), ?_⟩
  change 0 ≤ (infinityTranslation N (-⌊z.re⌋) • z).re ∧
    (infinityTranslation N (-⌊z.re⌋) • z).re < 1
  rw [infinityTranslation_smul, UpperHalfPlane.vadd_re]
  push_cast
  constructor <;> linarith [Int.floor_le z.re, Int.lt_floor_add_one z.re]

lemma standardStrip_unique {N : ℕ} (h : effectiveInfinity N) (z : UpperHalfPlane)
    (hz : z ∈ standardStrip) (hh : h • z ∈ standardStrip) : h = 1 := by
  obtain ⟨k, hk⟩ := effectiveInfinity_exists_translation h
  change 0 ≤ (h • z).re ∧ (h • z).re < 1 at hh
  rw [hk, UpperHalfPlane.vadd_re] at hh
  rcases hz with ⟨hz0, hz1⟩
  have hlo : (-1 : ℝ) < k := by linarith [hh.1]
  have hhi : (k : ℝ) < 1 := by linarith [hh.2]
  have hk0 : k = 0 := by
    have hl : (-1 : ℤ) < k := by exact_mod_cast hlo
    have hu : k < (1 : ℤ) := by exact_mod_cast hhi
    omega
  apply FaithfulSMul.eq_of_smul_eq_smul (α := UpperHalfPlane)
  intro w
  rw [hk, hk0, Int.cast_zero, zero_vadd, one_smul]

lemma isFundamentalDomain_standardStrip (N : ℕ) :
    IsFundamentalDomain (effectiveInfinity N) standardStrip volume := by
  apply IsFundamentalDomain.mk'' measurableSet_standardStrip.nullMeasurableSet
    (Filter.Eventually.of_forall (standardStrip_covers N))
  · intro h hh
    apply Disjoint.aedisjoint
    apply Set.disjoint_left.mpr
    intro z hz hz'
    obtain ⟨w, hw, rfl⟩ := hz
    exact hh (standardStrip_unique h w hw hz')
  · intro h
    exact (measurePreserving_smul h volume).quasiMeasurePreserving

end Erdos287.MaassPoincare
end
end

-- Source: Erdos287/MaassPoincare/SeedIntegrability.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.MaassPoincare

open MeasureTheory Set

def heightBox (b B : ℝ) : Set UpperHalfPlane :=
  {z | z.re ∈ Icc 0 1 ∧ z.im ∈ Icc b B}

lemma isCompact_heightBox {b : ℝ} (hb : 0 < b) (B : ℝ) : IsCompact (heightBox b B) := by
  have he : ((↑) : UpperHalfPlane → ℂ) '' heightBox b B = (Icc (0 : ℝ) 1) ×ℂ (Icc b B) := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact hw
    · intro hz
      change z.re ∈ Icc 0 1 ∧ z.im ∈ Icc b B at hz
      exact ⟨⟨z, hb.trans_le hz.2.1⟩, hz, rfl⟩
  apply UpperHalfPlane.isEmbedding_coe.isCompact_iff.mpr
  rw [he]
  exact isCompact_Icc.reProdIm isCompact_Icc

lemma integrableOn_seed_mul_standardStrip (n : ℤ) {φ : ℝ → ℂ} (hφ : Continuous φ)
    {b B : ℝ} (hb : 0 < b) (hcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B)
    {F : UpperHalfPlane → ℂ} (hF : Continuous F) :
    IntegrableOn (fun z => seed n φ z * F z) standardStrip := by
  have hbox : IntegrableOn (fun z => seed n φ z * F z) (heightBox b B) :=
    ((seed_continuous n hφ).mul hF).continuousOn.integrableOn_compact
    (isCompact_heightBox hb B)
  apply hbox.of_forall_sdiff_eq_zero measurableSet_standardStrip
  intro z hz
  have hzero : φ z.im = 0 := by
    by_contra hne
    have hh := hcut z.im hne
    exact hz.2 ⟨⟨hz.1.1, hz.1.2.le⟩, hh⟩
  simp only [seed, hzero, zero_mul]

lemma invariant_effective_of_gamma {N : ℕ} {F : UpperHalfPlane → ℂ}
    (hF : ∀ (g : CongruenceSubgroup.Gamma0 N) z, F (g.val • z) = F z) :
    ∀ (h : effectiveGamma0 N) z, F (h • z) = F z := by
  intro h z
  obtain ⟨g, rfl⟩ := gammaEffectiveProjection_surjective N h
  rw [gammaEffectiveProjection_smul]
  exact hF g z

lemma invariant_gamma_of_effective {N : ℕ} {F : UpperHalfPlane → ℂ}
    (hF : ∀ (h : effectiveGamma0 N) z, F (h • z) = F z) :
    ∀ (g : CongruenceSubgroup.Gamma0 N) z, F (g.val • z) = F z := by
  intro g z
  simpa only [gammaEffectiveProjection_smul] using hF (gammaEffectiveProjection N g) z

lemma seed_mul_invariant_infinity {N : ℕ} (n : ℤ) (φ : ℝ → ℂ) (F : UpperHalfPlane → ℂ)
    (hF : ∀ (h : effectiveGamma0 N) z, F (h • z) = F z) :
    ∀ (h : effectiveInfinity N) z, seed n φ (h • z) * F (h • z) = seed n φ z * F z := by
  intro h z
  obtain ⟨k, hk⟩ := effectiveInfinity_exists_translation h
  have hs : seed n φ (h • z) = seed n φ z := by rw [hk, seed_translate]
  rw [hs]
  exact congrArg (fun a : ℂ => seed n φ z * a) (hF h.val z)

end Erdos287.MaassPoincare
end
end

-- Source: Erdos287/MaassPoincare/UnfoldedDomain.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.MaassPoincare

open MeasureTheory Set
open scoped Pointwise

noncomputable section

def cuspRepresentative {N : ℕ} (q : CuspCoset N) : effectiveGamma0 N :=
  gammaEffectiveProjection N (representative q)

lemma cuspRepresentative_class {N : ℕ} (q : CuspCoset N) :
    (Quotient.mk _ (cuspRepresentative q) : EffectiveCuspCoset N) = effectiveCuspMap q := by
  exact congrArg effectiveCuspMap (Quotient.out_eq q)

@[simp] lemma cuspRepresentative_smul {N : ℕ} (q : CuspCoset N) (z : UpperHalfPlane) :
    cuspRepresentative q • z = (representative q).val • z := gammaEffectiveProjection_smul _ z

def unfoldedDomain (N : ℕ) : Set UpperHalfPlane :=
  ⋃ q : CuspCoset N, cuspRepresentative q • congruenceDomain N

lemma isOpen_unfoldedDomain (N : ℕ) : IsOpen (unfoldedDomain N) :=
  isOpen_iUnion (fun q => (isOpen_congruenceDomain N).smul (cuspRepresentative q))

lemma cusp_cell_intertwining {N : ℕ} (h : effectiveInfinity N) (p q : CuspCoset N)
    (w v : UpperHalfPlane) (hw : w ∈ congruenceDomain N) (hv : v ∈ congruenceDomain N)
    (he : ((h : effectiveGamma0 N) * cuspRepresentative p) • w = cuspRepresentative q • v) :
    h = 1 ∧ p = q := by
  have hact : ((cuspRepresentative q)⁻¹ * (h : effectiveGamma0 N) * cuspRepresentative p) • w = v := by
    have he' : (h : effectiveGamma0 N) • (cuspRepresentative p • w) = cuspRepresentative q • v := by
      simpa only [mul_smul] using he
    simp only [mul_smul]
    rw [he', inv_smul_smul]
  have hcell := congruenceDomain_unique
    ((cuspRepresentative q)⁻¹ * (h : effectiveGamma0 N) * cuspRepresentative p) w hw
    (by rw [hact]; exact hv)
  have hrep : (h : effectiveGamma0 N) * cuspRepresentative p = cuspRepresentative q := by
    have hh := congrArg (fun g : effectiveGamma0 N => cuspRepresentative q * g) hcell
    simpa only [mul_assoc, mul_inv_cancel_left, mul_one] using hh
  have hpq : p = q := by
    apply effectiveCuspMap_injective
    rw [← cuspRepresentative_class, ← cuspRepresentative_class]
    apply Quotient.sound
    apply QuotientGroup.rightRel_apply.mpr
    rw [← hrep, mul_inv_cancel_right]
    exact h.property
  refine ⟨?_, hpq⟩
  cases hpq
  have hh : (h : effectiveGamma0 N) = 1 :=
    mul_right_cancel (show (h : effectiveGamma0 N) * cuspRepresentative p =
      1 * cuspRepresentative p by simpa only [one_mul] using hrep)
  exact Subtype.ext hh

lemma unfoldedDomain_pieces_disjoint (N : ℕ) :
    Pairwise (fun p q : CuspCoset N => Disjoint
      (cuspRepresentative p • congruenceDomain N) (cuspRepresentative q • congruenceDomain N)) := by
  intro p q hpq
  apply Set.disjoint_left.mpr
  intro z hp hq
  obtain ⟨w, hw, rfl⟩ := hp
  obtain ⟨v, hv, he⟩ := hq
  have hh : (((1 : effectiveInfinity N) : effectiveGamma0 N) * cuspRepresentative p) • w =
      cuspRepresentative q • v := by
    change ((1 : effectiveGamma0 N) * cuspRepresentative p) • w = cuspRepresentative q • v
    simpa only [one_mul] using he.symm
  exact hpq (cusp_cell_intertwining 1 p q w v hw hv hh).2

lemma unfoldedDomain_unique {N : ℕ} (h : effectiveInfinity N) (z : UpperHalfPlane)
    (hz : z ∈ unfoldedDomain N) (hhz : h • z ∈ unfoldedDomain N) : h = 1 := by
  obtain ⟨p, hp⟩ := mem_iUnion.mp hz
  obtain ⟨w, hw, rfl⟩ := hp
  obtain ⟨q, hq⟩ := mem_iUnion.mp hhz
  obtain ⟨v, hv, he⟩ := hq
  have hh : ((h : effectiveGamma0 N) * cuspRepresentative p) • w = cuspRepresentative q • v := by
    rw [mul_smul]
    change cuspRepresentative q • v = (h : effectiveGamma0 N) • (cuspRepresentative p • w) at he
    exact he.symm
  exact (cusp_cell_intertwining h p q w v hw hv hh).1

lemma unfoldedDomain_ae_covers (N : ℕ) :
    ∀ᵐ z : UpperHalfPlane ∂volume, ∃ h : effectiveInfinity N, h • z ∈ unfoldedDomain N := by
  filter_upwards [congruenceDomain_ae_covers N] with z hz
  obtain ⟨g, hg⟩ := hz
  let qe : EffectiveCuspCoset N := Quotient.mk _ g⁻¹
  let q := (effectiveCuspEquiv N).symm qe
  have hq : effectiveCuspMap q = qe := (effectiveCuspEquiv N).apply_symm_apply qe
  have he : (Quotient.mk _ g⁻¹ : EffectiveCuspCoset N) = Quotient.mk _ (cuspRepresentative q) := by
    rw [cuspRepresentative_class]
    exact hq.symm
  have hmem : cuspRepresentative q * g ∈ effectiveInfinity N := by
    have hh := QuotientGroup.rightRel_apply.mp (Quotient.exact he)
    simpa only [inv_inv] using hh
  let h : effectiveInfinity N := ⟨cuspRepresentative q * g, hmem⟩
  refine ⟨h, mem_iUnion.mpr ⟨q, ?_⟩⟩
  exact ⟨g • z, hg, by simp only [h, Subgroup.mk_smul, mul_smul]⟩

lemma isFundamentalDomain_unfoldedDomain (N : ℕ) :
    IsFundamentalDomain (effectiveInfinity N) (unfoldedDomain N) volume := by
  apply IsFundamentalDomain.mk'' (isOpen_unfoldedDomain N).measurableSet.nullMeasurableSet
    (unfoldedDomain_ae_covers N)
  · intro h hh
    apply Disjoint.aedisjoint
    apply Set.disjoint_left.mpr
    intro z hz hz'
    obtain ⟨w, hw, rfl⟩ := hz
    exact hh (unfoldedDomain_unique h w hw hz')
  · intro h
    exact (measurePreserving_smul h volume).quasiMeasurePreserving

end

end Erdos287.MaassPoincare
end
end

-- Source: Erdos287/MaassPoincare/FundamentalUnfolding.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.MaassPoincare

open MeasureTheory Set ENNReal
open scoped Pointwise NNReal ENNReal

lemma cuspRepresentative_smul_set {N : ℕ} (q : CuspCoset N) (D : Set UpperHalfPlane) :
    cuspRepresentative q • D = (representative q).val • D := by
  rw [← image_smul, ← image_smul]
  congr 1

lemma term_mul_cuspRepresentative {N : ℕ} (n : ℤ) (φ : ℝ → ℂ) (F : UpperHalfPlane → ℂ)
    (hF : ∀ (g : CongruenceSubgroup.Gamma0 N) z, F (g.val • z) = F z)
    (q : CuspCoset N) (z : UpperHalfPlane) :
    term n φ q z * F z = seed n φ (cuspRepresentative q • z) * F (cuspRepresentative q • z) := by
  rw [cuspRepresentative_smul, term_representative, hF]

lemma integrable_series_mul_of_absolute {N : ℕ} (n : ℤ) (φ : ℝ → ℂ) (F : UpperHalfPlane → ℂ)
    (μ : Measure UpperHalfPlane)
    (hmeas : AEStronglyMeasurable (fun z => series N n φ z * F z) μ)
    (hint : ∀ q : CuspCoset N, Integrable (fun z => term n φ q z * F z) μ)
    (hsum : Summable (fun q : CuspCoset N => ∫ z, ‖term n φ q z * F z‖ ∂μ)) :
    Integrable (fun z => series N n φ z * F z) μ := by
  have hn (q : CuspCoset N) :
      ∫⁻ z, ‖term n φ q z * F z‖ₑ ∂μ = ‖∫ z, ‖term n φ q z * F z‖ ∂μ‖ₑ := by
    simp only [eNorm_eq_nnNorm]
    rw [lintegral_coe_eq_integral _ (hint q).norm, coe_nnreal_eq, coe_nnnorm,
      Real.norm_of_nonneg (integral_nonneg (fun z => norm_nonneg (term n φ q z * F z)))]
    simp only [coe_nnnorm]
  have hfinite : (∑' q : CuspCoset N, ∫⁻ z, ‖term n φ q z * F z‖ₑ ∂μ) ≠ ∞ := by
    simp_rw [hn]
    exact ENNReal.tsum_coe_ne_top_iff_summable.2 (NNReal.summable_coe.1 hsum.abs)
  refine ⟨hmeas, ?_⟩
  change (∫⁻ z, ‖series N n φ z * F z‖ₑ ∂μ) < ∞
  calc
    (∫⁻ z, ‖series N n φ z * F z‖ₑ ∂μ) ≤
        ∫⁻ z, ∑' q : CuspCoset N, ‖term n φ q z * F z‖ₑ ∂μ := by
      apply lintegral_mono
      intro z
      change ‖series N n φ z * F z‖ₑ ≤ ∑' q : CuspCoset N, ‖term n φ q z * F z‖ₑ
      unfold series
      rw [← tsum_mul_right]
      exact enorm_tsum_le_tsum_enorm
    _ = ∑' q : CuspCoset N, ∫⁻ z, ‖term n φ q z * F z‖ₑ ∂μ :=
      lintegral_tsum (fun q => (hint q).aestronglyMeasurable.enorm)
    _ < ∞ := hfinite.lt_top

lemma integrable_and_unfold_series_mul {N : ℕ} (hN : 0 < N) (n : ℤ)
    {φ : ℝ → ℂ} (hφ : Continuous φ) {b B : ℝ} (hb : 0 < b)
    (hcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B) {F : UpperHalfPlane → ℂ} (hFc : Continuous F)
    (hF : ∀ (g : CongruenceSubgroup.Gamma0 N) z, F (g.val • z) = F z) :
    IntegrableOn (fun z => series N n φ z * F z) (congruenceDomain N) ∧
      (∫ z in congruenceDomain N, series N n φ z * F z) =
        ∫ z in standardStrip, seed n φ z * F z := by
  let f : UpperHalfPlane → ℂ := fun z => seed n φ z * F z
  have hperiodic := seed_mul_invariant_infinity n φ F (invariant_effective_of_gamma hF)
  have hstrip : IntegrableOn f standardStrip := integrableOn_seed_mul_standardStrip n hφ hb hcut hFc
  have hwhole : IntegrableOn f (unfoldedDomain N) :=
    ((isFundamentalDomain_unfoldedDomain N).integrableOn_iff
      (isFundamentalDomain_standardStrip N) hperiodic).mpr hstrip
  have hpieces (q : CuspCoset N) : MeasurableSet (cuspRepresentative q • congruenceDomain N) :=
    ((isOpen_congruenceDomain N).smul _).measurableSet
  have hterm (q : CuspCoset N) :
      IntegrableOn (fun z => term n φ q z * F z) (congruenceDomain N) := by
    have hp : IntegrableOn f (cuspRepresentative q • congruenceDomain N) :=
      hwhole.mono_set (subset_iUnion (fun r => cuspRepresentative r • congruenceDomain N) q)
    have hmp := (measurePreserving_smul (cuspRepresentative q) volume).restrict_image_emb
      (measurableEmbedding_const_smul _) (congruenceDomain N)
    rw [image_smul] at hmp
    have hh := (hmp.integrable_comp_emb (measurableEmbedding_const_smul _)).mpr hp
    have he : (fun z => term n φ q z * F z) = f ∘ (cuspRepresentative q • ·) :=
      funext (term_mul_cuspRepresentative n φ F hF q)
    rw [he]
    exact hh
  have hsumPieces := (hasSum_integral_iUnion hpieces (unfoldedDomain_pieces_disjoint N) hwhole.norm).summable
  have hnorm (q : CuspCoset N) :
      (∫ z in congruenceDomain N, ‖term n φ q z * F z‖) =
        ∫ z in cuspRepresentative q • congruenceDomain N, ‖f z‖ := by
    simp_rw [term_mul_cuspRepresentative n φ F hF q]
    have hh := (measurePreserving_smul (cuspRepresentative q) volume).setIntegral_image_emb
      (measurableEmbedding_const_smul _) (fun z => ‖f z‖) (congruenceDomain N)
    rw [image_smul] at hh
    exact hh.symm
  have hsum : Summable (fun q : CuspCoset N => ∫ z in congruenceDomain N, ‖term n φ q z * F z‖) := by
    simp_rw [hnorm]
    exact hsumPieces
  refine ⟨?_, ?_⟩
  · apply integrable_series_mul_of_absolute n φ F _ _ hterm hsum
    exact ((series_continuous hN n hφ hb (fun y hy => (hcut y hy).1)).mul hFc).aestronglyMeasurable
  · rw [integral_series_mul n φ F hF _ hterm hsum]
    simp_rw [← cuspRepresentative_smul_set]
    calc
      (∑' q : CuspCoset N, ∫ z in cuspRepresentative q • congruenceDomain N, f z) =
          ∫ z in unfoldedDomain N, f z :=
        (integral_iUnion hpieces (unfoldedDomain_pieces_disjoint N) hwhole).symm
      _ = ∫ z in standardStrip, f z :=
        (isFundamentalDomain_unfoldedDomain N).setIntegral_eq (isFundamentalDomain_standardStrip N) hperiodic

end Erdos287.MaassPoincare
end
end

-- Source: Erdos287/MaassPoincare/SurfaceL2.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.MaassPoincare

open MeasureTheory
open scoped ENNReal ComplexConjugate

noncomputable section

abbrev CongruenceSurface (N : ℕ) := Quotient (MulAction.orbitRel (effectiveGamma0 N) UpperHalfPlane)

def surfaceProjection (N : ℕ) : UpperHalfPlane → CongruenceSurface N := Quotient.mk _

def quotientArea (N : ℕ) : Measure (CongruenceSurface N) :=
  (volume.restrict (congruenceDomain N)).map (surfaceProjection N)

instance (N : ℕ) : QuotientMeasureEqMeasurePreimage (volume : Measure UpperHalfPlane) (quotientArea N) :=
  (isFundamentalDomain_congruenceDomain N).quotientMeasureEqMeasurePreimage_quotientMeasure

def seriesOnSurface (N : ℕ) (n : ℤ) (φ : ℝ → ℂ) : CongruenceSurface N → ℂ :=
  Quotient.lift (series N n φ) (fun x y hxy => by
    obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp hxy
    rw [← hg]
    exact invariant_effective_of_gamma (series_invariant n φ) g y)

@[simp] lemma seriesOnSurface_projection (N : ℕ) (n : ℤ) (φ : ℝ → ℂ) (z : UpperHalfPlane) :
    seriesOnSurface N n φ (surfaceProjection N z) = series N n φ z := rfl

lemma measurable_seriesOnSurface {N : ℕ} (hN : 0 < N) (n : ℤ) {φ : ℝ → ℂ}
    (hφ : Continuous φ) {b : ℝ} (hb : 0 < b) (hcut : ∀ y, φ y ≠ 0 → b ≤ y) :
    Measurable (seriesOnSurface N n φ) := by
  apply measurable_from_quotient.mpr
  exact (series_continuous hN n hφ hb hcut).measurable

lemma integrableOn_norm_series_sq {N : ℕ} (hN : 0 < N) (n : ℤ)
    {φ : ℝ → ℂ} (hφ : Continuous φ) {b B : ℝ} (hb : 0 < b)
    (hcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B) :
    IntegrableOn (fun z => ‖series N n φ z‖ ^ 2) (congruenceDomain N) := by
  have hP := series_continuous hN n hφ hb (fun y hy => (hcut y hy).1)
  have hconj : Continuous (fun z => conj (series N n φ z)) := Complex.continuous_conj.comp hP
  have hinv : ∀ (g : CongruenceSubgroup.Gamma0 N) z,
      conj (series N n φ (g.val • z)) = conj (series N n φ z) :=
    fun g z => congrArg conj (series_invariant n φ g z)
  have hh := (integrable_and_unfold_series_mul hN n hφ hb hcut hconj hinv).1.norm
  change Integrable (fun z => ‖series N n φ z‖ ^ 2) (volume.restrict (congruenceDomain N))
  simpa only [norm_mul, Complex.norm_conj, ← pow_two] using hh

lemma memLp_series_fundamentalDomain {N : ℕ} (hN : 0 < N) (n : ℤ)
    {φ : ℝ → ℂ} (hφ : Continuous φ) {b B : ℝ} (hb : 0 < b)
    (hcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B) :
    MemLp (series N n φ) 2 (volume.restrict (congruenceDomain N)) := by
  apply (memLp_two_iff_integrable_sq_norm
    (series_continuous hN n hφ hb (fun y hy => (hcut y hy).1)).aestronglyMeasurable).mpr
  exact integrableOn_norm_series_sq hN n hφ hb hcut

lemma memLp_seriesOnSurface {N : ℕ} (hN : 0 < N) (n : ℤ)
    {φ : ℝ → ℂ} (hφ : Continuous φ) {b B : ℝ} (hb : 0 < b)
    (hcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B) :
    MemLp (seriesOnSurface N n φ) 2 (quotientArea N) := by
  have hm := measurable_seriesOnSurface hN n hφ hb (fun y hy => (hcut y hy).1)
  apply (memLp_map_measure_iff hm.aestronglyMeasurable measurable_quotient_mk''.aemeasurable).mpr
  exact memLp_series_fundamentalDomain hN n hφ hb hcut

def poincareL2 {N : ℕ} (hN : 0 < N) (n : ℤ) {φ : ℝ → ℂ} (hφ : Continuous φ)
    {b B : ℝ} (hb : 0 < b) (hcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B) :
    Lp ℂ 2 (quotientArea N) :=
  (memLp_seriesOnSurface hN n hφ hb hcut).toLp (seriesOnSurface N n φ)

end

end Erdos287.MaassPoincare
end
end

-- Source: Erdos287/MaassPoincare/SurfaceInnerProduct.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.MaassPoincare

open MeasureTheory
open scoped ComplexConjugate InnerProductSpace

lemma surface_pairing_unfold {N : ℕ} (hN : 0 < N) (n m : ℤ)
    {φ ψ : ℝ → ℂ} (hφ : Continuous φ) (hψ : Continuous ψ)
    {b B c C : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hφcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B)
    (hψcut : ∀ y, ψ y ≠ 0 → c ≤ y ∧ y ≤ C) :
    (∫ u : CongruenceSurface N, seriesOnSurface N n φ u * conj (seriesOnSurface N m ψ u)
      ∂quotientArea N) =
      ∫ z in standardStrip, seed n φ z * conj (series N m ψ z) := by
  have hP := measurable_seriesOnSurface hN n hφ hb (fun y hy => (hφcut y hy).1)
  have hQ := measurable_seriesOnSurface hN m hψ hc (fun y hy => (hψcut y hy).1)
  have hm : Measurable (fun u : CongruenceSurface N =>
      seriesOnSurface N n φ u * conj (seriesOnSurface N m ψ u)) :=
    hP.mul (Complex.continuous_conj.measurable.comp hQ)
  have hπ : Measurable (surfaceProjection N) := measurable_quotient_mk''
  calc
    (∫ u : CongruenceSurface N, seriesOnSurface N n φ u * conj (seriesOnSurface N m ψ u)
        ∂quotientArea N) =
        ∫ z in congruenceDomain N, series N n φ z * conj (series N m ψ z) := by
      rw [quotientArea, integral_map hπ.aemeasurable hm.aestronglyMeasurable]
      rfl
    _ = ∫ z in standardStrip, seed n φ z * conj (series N m ψ z) := by
      have hcont : Continuous (fun z => conj (series N m ψ z)) :=
        Complex.continuous_conj.comp (series_continuous hN m hψ hc (fun y hy => (hψcut y hy).1))
      have hinv : ∀ (g : CongruenceSubgroup.Gamma0 N) z,
          conj (series N m ψ (g.val • z)) = conj (series N m ψ z) :=
        fun g z => congrArg conj (series_invariant m ψ g z)
      exact (integrable_and_unfold_series_mul hN n hφ hb hφcut hcont hinv).2

lemma poincareL2_inner_unfold {N : ℕ} (hN : 0 < N) (n m : ℤ)
    {φ ψ : ℝ → ℂ} (hφ : Continuous φ) (hψ : Continuous ψ)
    {b B c C : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hφcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B)
    (hψcut : ∀ y, ψ y ≠ 0 → c ≤ y ∧ y ≤ C) :
    inner ℂ (poincareL2 hN m hψ hc hψcut) (poincareL2 hN n hφ hb hφcut) =
      ∫ z in standardStrip, seed n φ z * conj (series N m ψ z) := by
  rw [L2.inner_def]
  apply Eq.trans _ (surface_pairing_unfold hN n m hφ hψ hb hc hφcut hψcut)
  apply integral_congr_ae
  have hP := (memLp_seriesOnSurface hN n hφ hb hφcut).coeFn_toLp
  have hQ := (memLp_seriesOnSurface hN m hψ hc hψcut).coeFn_toLp
  filter_upwards [hP, hQ] with u hu hv
  change inner ℂ ((poincareL2 hN m hψ hc hψcut) u) ((poincareL2 hN n hφ hb hφcut) u) = _
  change (poincareL2 hN n hφ hb hφcut) u = seriesOnSurface N n φ u at hu
  change (poincareL2 hN m hψ hc hψcut) u = seriesOnSurface N m ψ u at hv
  rw [RCLike.inner_apply, hu, hv]

end Erdos287.MaassPoincare
end
end

-- Source: Erdos287/MaassPoincare/CoordinateIntegration.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.MaassPoincare

open MeasureTheory Set
open scoped NNReal ENNReal

noncomputable section

def hyperbolicDensity (z : UpperHalfPlane) : ℝ≥0 := (1 / NNReal.mk z.im z.im_pos.le) ^ 2

lemma measurable_hyperbolicDensity : Measurable hyperbolicDensity := by
  unfold hyperbolicDensity
  fun_prop

def complexAreaIntegrand (f : UpperHalfPlane → ℂ) (w : ℂ) : ℂ :=
  (1 / w.im ^ 2 : ℝ) • f (UpperHalfPlane.ofComplex w)

lemma hyperbolicDensity_coe (z : UpperHalfPlane) :
    (hyperbolicDensity z : ℝ) = 1 / z.im ^ 2 := by
  simp only [hyperbolicDensity, NNReal.coe_pow, NNReal.coe_inv, NNReal.coe_mk, one_div, inv_pow]

lemma complexAreaIntegrand_coe (f : UpperHalfPlane → ℂ) (z : UpperHalfPlane) :
    complexAreaIntegrand f z = hyperbolicDensity z • f z := by
  rw [complexAreaIntegrand, UpperHalfPlane.ofComplex_apply, NNReal.smul_def, hyperbolicDensity_coe, UpperHalfPlane.coe_im]

lemma coe_base_measurePreserving :
    MeasurePreserving ((↑) : UpperHalfPlane → ℂ) (volume.comap UpperHalfPlane.coe)
      (volume.restrict (range UpperHalfPlane.coe)) :=
  ⟨UpperHalfPlane.measurable_coe, UpperHalfPlane.measurableEmbedding_coe.map_comap _⟩

lemma coe_restrict_base_measurePreserving (D : Set UpperHalfPlane) :
    MeasurePreserving ((↑) : UpperHalfPlane → ℂ)
      ((volume.comap UpperHalfPlane.coe).restrict D)
      (volume.restrict (((↑) : UpperHalfPlane → ℂ) '' D)) := by
  have hh := coe_base_measurePreserving.restrict_image_emb UpperHalfPlane.measurableEmbedding_coe D
  rw [Measure.restrict_restrict' UpperHalfPlane.measurableEmbedding_coe.measurableSet_range,
    inter_eq_self_of_subset_left (image_subset_range _ _)] at hh
  exact hh

lemma integral_hyperbolic_eq_complex (f : UpperHalfPlane → ℂ) (D : Set UpperHalfPlane)
    (hD : MeasurableSet D) :
    (∫ z in D, f z) =
      ∫ w in ((↑) : UpperHalfPlane → ℂ) '' D, complexAreaIntegrand f w := by
  rw [UpperHalfPlane.volume_def]
  change (∫ z in D, f z ∂(volume.comap UpperHalfPlane.coe).withDensity
    (fun z => (hyperbolicDensity z : ℝ≥0∞))) = _
  rw [setIntegral_withDensity_eq_setIntegral_smul measurable_hyperbolicDensity f hD]
  have he : (fun z : UpperHalfPlane => hyperbolicDensity z • f z) =
      complexAreaIntegrand f ∘ ((↑) : UpperHalfPlane → ℂ) := by
    funext z
    exact (complexAreaIntegrand_coe f z).symm
  rw [he]
  exact (coe_restrict_base_measurePreserving D).integral_comp UpperHalfPlane.measurableEmbedding_coe _

lemma integrableOn_hyperbolic_iff_complex (f : UpperHalfPlane → ℂ) (D : Set UpperHalfPlane)
    (hD : MeasurableSet D) :
    IntegrableOn f D ↔ IntegrableOn (complexAreaIntegrand f) (((↑) : UpperHalfPlane → ℂ) '' D) := by
  change Integrable f (volume.restrict D) ↔
    Integrable (complexAreaIntegrand f) (volume.restrict (UpperHalfPlane.coe '' D))
  rw [UpperHalfPlane.volume_def]
  change Integrable f (((volume.comap UpperHalfPlane.coe).withDensity
    (fun z => (hyperbolicDensity z : ℝ≥0∞))).restrict D) ↔ _
  rw [restrict_withDensity hD, integrable_withDensity_iff_integrable_smul measurable_hyperbolicDensity]
  have he : (fun z : UpperHalfPlane => hyperbolicDensity z • f z) =
      complexAreaIntegrand f ∘ ((↑) : UpperHalfPlane → ℂ) := by
    funext z
    exact (complexAreaIntegrand_coe f z).symm
  rw [he]
  exact (coe_restrict_base_measurePreserving D).integrable_comp_emb UpperHalfPlane.measurableEmbedding_coe

lemma coe_standardStrip : ((↑) : UpperHalfPlane → ℂ) '' standardStrip =
    Complex.measurableEquivRealProd ⁻¹' (Ico (0 : ℝ) 1 ×ˢ Ioi (0 : ℝ)) := by
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨hz, z.im_pos⟩
  · intro hw
    change (0 ≤ w.re ∧ w.re < 1) ∧ 0 < w.im at hw
    exact ⟨⟨w, hw.2⟩, hw.1, rfl⟩

def coordinateAreaIntegrand (f : UpperHalfPlane → ℂ) (p : ℝ × ℝ) : ℂ :=
  complexAreaIntegrand f (Complex.measurableEquivRealProd.symm p)

lemma integrable_coordinateAreaIntegrand {f : UpperHalfPlane → ℂ}
    (hf : IntegrableOn f standardStrip) :
    Integrable (coordinateAreaIntegrand f)
      ((volume.restrict (Ico (0 : ℝ) 1)).prod (volume.restrict (Ioi (0 : ℝ)))) := by
  have hc := (integrableOn_hyperbolic_iff_complex f standardStrip measurableSet_standardStrip).mp hf
  rw [coe_standardStrip] at hc
  have he : (coordinateAreaIntegrand f ∘ Complex.measurableEquivRealProd) = complexAreaIntegrand f := by
    funext w
    simp only [coordinateAreaIntegrand, Function.comp_apply, MeasurableEquiv.symm_apply_apply]
  rw [← he] at hc
  have hh := (Complex.volume_preserving_equiv_real_prod.integrableOn_comp_preimage
    Complex.measurableEquivRealProd.measurableEmbedding).mp hc
  change Integrable (coordinateAreaIntegrand f)
    (volume.restrict (Ico (0 : ℝ) 1 ×ˢ Ioi (0 : ℝ))) at hh
  simpa only [Measure.volume_eq_prod, Measure.prod_restrict] using hh

lemma integral_standardStrip_eq_iterated {f : UpperHalfPlane → ℂ}
    (hf : IntegrableOn f standardStrip) :
    (∫ z in standardStrip, f z) =
      ∫ y in Ioi (0 : ℝ), ∫ x in Ico (0 : ℝ) 1,
        (1 / y ^ 2 : ℝ) • f (UpperHalfPlane.ofComplex ⟨x, y⟩) := by
  rw [integral_hyperbolic_eq_complex f standardStrip measurableSet_standardStrip, coe_standardStrip]
  have he : (coordinateAreaIntegrand f ∘ Complex.measurableEquivRealProd) = complexAreaIntegrand f := by
    funext w
    simp only [coordinateAreaIntegrand, Function.comp_apply, MeasurableEquiv.symm_apply_apply]
  rw [← he]
  simp only [Function.comp_apply]
  rw [Complex.volume_preserving_equiv_real_prod.setIntegral_preimage_emb
    Complex.measurableEquivRealProd.measurableEmbedding]
  change (∫ p : ℝ × ℝ, coordinateAreaIntegrand f p
      ∂volume.restrict (Ico (0 : ℝ) 1 ×ˢ Ioi (0 : ℝ))) = _
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict,
    integral_prod_symm _ (integrable_coordinateAreaIntegrand hf)]
  rfl

end

end Erdos287.MaassPoincare
end
end

-- Source: Erdos287/MaassPoincare/OpenSmoothDensity.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.MaassPoincare

open MeasureTheory Set Function
open scoped ContDiff ENNReal NNReal

lemma exists_smooth_compact_inside_open {U : Set ℂ} (hU : IsOpen U)
    (ν : Measure U) [ν.Regular]
    {f : U → ℂ} (hf : MemLp f 2 ν) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : ℂ → ℂ, HasCompactSupport g ∧ ContDiff ℝ ∞ g ∧ tsupport g ⊆ U ∧
      MemLp (fun x : U => g x.val) 2 ν ∧
      eLpNorm (f - fun x : U => g x.val) 2 ν ≤ ENNReal.ofReal ε := by
  let : LocallyCompactSpace U := hU.locallyCompactSpace
  have hε2 : 0 < ε / 2 := by positivity
  obtain ⟨g, hgc, hge, hgcont, hgm⟩ := hf.exists_hasCompactSupport_eLpNorm_sub_le
    (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) (ENNReal.ofReal_pos.mpr hε2).ne'
  by_cases hgzero : g =ᵐ[ν] 0
  · refine ⟨0, HasCompactSupport.zero, contDiff_const, by simp, MemLp.zero, ?_⟩
    calc
      eLpNorm (f - fun x : U => (0 : ℂ → ℂ) x.val) 2 ν = eLpNorm (f - g) 2 ν := by
        apply eLpNorm_congr_ae
        filter_upwards [hgzero] with x hx
        simp [hx]
      _ ≤ ENNReal.ofReal (ε / 2) := hge
      _ ≤ ENNReal.ofReal ε := ENNReal.ofReal_le_ofReal (by linarith)
  have hK : ν (tsupport g) ≠ ⊤ := hgc.measure_lt_top.ne
  have hKpos : 0 < (ν (tsupport g)).toReal := by
    rw [← Measure.measure_support_eq_zero_iff _] at hgzero
    exact ENNReal.toReal_pos (pos_mono (subset_tsupport g) (pos_of_ne_zero hgzero)).ne' hK
  let δ : ℝ := ε / 2 * (ν (tsupport g)).toReal ^ (-(1 / 2 : ℝ))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδbound : ENNReal.ofReal δ * ν (tsupport g) ^ (1 / (2 : ℝ≥0∞).toReal) ≤
      ENNReal.ofReal (ε / 2) := by
    norm_num only [ENNReal.toReal_ofNat]
    rw [← ENNReal.ofReal_toReal hK, ENNReal.ofReal_rpow_of_pos hKpos,
      ← ENNReal.ofReal_mul hδ.le, ENNReal.ofReal_le_ofReal_iff hε2.le]
    dsimp [δ]
    rw [mul_assoc, ← Real.rpow_add hKpos, neg_add_cancel, Real.rpow_zero, mul_one]
  let g₀ : ℂ → ℂ := Subtype.val.extend g 0
  have hg₀cont : Continuous g₀ := HasCompactSupport.continuous_extend_zero hU hgcont hgc
  have hg₀c : HasCompactSupport g₀ := hgc.extend_zero continuous_subtype_val
  have hg₀supp : tsupport g₀ ⊆ U :=
    (hgc.tsupport_extend_zero_subset continuous_subtype_val).trans (Subtype.coe_image_subset _ _)
  have hg₀val (x : U) : g₀ x.val = g x := Subtype.val_injective.extend_apply g 0 x
  obtain ⟨G, hGdiff, hGdist, hGsupport⟩ := hg₀cont.exists_contDiff_approx ⊤
    (ε := fun _ => δ) continuous_const (fun _ => hδ)
  have hGsupp : tsupport G ⊆ U := (closure_mono hGsupport).trans hg₀supp
  have hGc : HasCompactSupport G := hg₀c.mono hGsupport
  have hsupport : support (fun x : U => G x.val) ⊆ support g := by
    intro x hx
    have hh := hGsupport hx
    change g₀ x.val ≠ 0 at hh
    change g x ≠ 0
    rwa [hg₀val] at hh
  have hrestrc : HasCompactSupport (fun x : U => G x.val) := hgc.mono hsupport
  have hrestrcont : Continuous (fun x : U => G x.val) := hGdiff.continuous.comp continuous_subtype_val
  have hrestrm : MemLp (fun x : U => G x.val) 2 ν := hrestrcont.memLp_of_hasCompactSupport hrestrc
  have herror : eLpNorm (g - fun x : U => G x.val) 2 ν ≤ ENNReal.ofReal (ε / 2) := by
    refine (eLpNorm_sub_le_of_dist_bdd ν (by norm_num) hgc.measurableSet.nullMeasurableSet hδ.le
      (hgcont.sub hrestrcont).aestronglyMeasurable ?_ (subset_tsupport g)
      (hsupport.trans (subset_tsupport g))).trans hδbound
    intro x
    rw [dist_comm]
    simpa only [hg₀val] using (hGdist x.val).le
  refine ⟨G, hGc, hGdiff, hGsupp, hrestrm, ?_⟩
  have he : f - (fun x : U => G x.val) = (f - g) - ((fun x : U => G x.val) - g) := by abel
  rw [he]
  calc
    eLpNorm ((f - g) - ((fun x : U => G x.val) - g)) 2 ν ≤
        eLpNorm (f - g) 2 ν + eLpNorm ((fun x : U => G x.val) - g) 2 ν :=
      eLpNorm_sub_le (by norm_num)
    _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := by
      rw [eLpNorm_sub_comm (f := fun x : U => G x.val) (g := g)]
      exact add_le_add hge herror
    _ = ENNReal.ofReal ε := by rw [← ENNReal.ofReal_add hε2.le hε2.le, add_halves]

end Erdos287.MaassPoincare
end
end

-- Source: Erdos287/MaassPoincare/FundamentalDomainDensity.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.MaassPoincare

open MeasureTheory Set Topology
open scoped ContDiff ENNReal

noncomputable section

def complexCongruenceDomain (N : ℕ) : Set ℂ := UpperHalfPlane.coe '' congruenceDomain N

lemma isOpen_complexCongruenceDomain (N : ℕ) : IsOpen (complexCongruenceDomain N) :=
  UpperHalfPlane.isOpenEmbedding_coe.isOpenMap _ (isOpen_congruenceDomain N)

def fdCoordinateInclusion (N : ℕ) (w : complexCongruenceDomain N) : UpperHalfPlane :=
  ⟨w.val, by
    obtain ⟨z, _, hz⟩ := w.property
    rw [← hz]
    exact z.im_pos⟩

lemma isOpenEmbedding_fdCoordinateInclusion (N : ℕ) : IsOpenEmbedding (fdCoordinateInclusion N) := by
  apply Topology.IsOpenEmbedding.of_comp (fdCoordinateInclusion N) UpperHalfPlane.isOpenEmbedding_coe
  exact (isOpen_complexCongruenceDomain N).isOpenEmbedding_subtypeVal

lemma range_fdCoordinateInclusion (N : ℕ) : range (fdCoordinateInclusion N) = congruenceDomain N := by
  ext z
  constructor
  · rintro ⟨w, rfl⟩
    obtain ⟨u, hu, he⟩ := w.property
    have hz : fdCoordinateInclusion N w = u := UpperHalfPlane.ext he.symm
    rwa [hz]
  · intro hz
    exact ⟨⟨(z : ℂ), z, hz, rfl⟩, rfl⟩

def coordinateDomainArea (N : ℕ) : Measure (complexCongruenceDomain N) :=
  (volume : Measure UpperHalfPlane).comap (fdCoordinateInclusion N)

instance (N : ℕ) : (coordinateDomainArea N).Regular :=
  Measure.Regular.comap' (volume : Measure UpperHalfPlane) (isOpenEmbedding_fdCoordinateInclusion N)

lemma fdCoordinateInclusion_measurePreserving (N : ℕ) :
    MeasurePreserving (fdCoordinateInclusion N) (coordinateDomainArea N)
      (volume.restrict (congruenceDomain N)) := by
  refine ⟨(isOpenEmbedding_fdCoordinateInclusion N).measurableEmbedding.measurable, ?_⟩
  rw [coordinateDomainArea, (isOpenEmbedding_fdCoordinateInclusion N).measurableEmbedding.map_comap,
    range_fdCoordinateInclusion]

lemma surfaceProjection_measurePreserving (N : ℕ) :
    MeasurePreserving (surfaceProjection N) (volume.restrict (congruenceDomain N)) (quotientArea N) :=
  ⟨measurable_quotient_mk'', rfl⟩

lemma exists_smooth_compact_fundamentalDomain {N : ℕ} (f : Lp ℂ 2 (quotientArea N))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g : ℂ → ℂ, HasCompactSupport g ∧ ContDiff ℝ ∞ g ∧
      tsupport g ⊆ complexCongruenceDomain N ∧
      MemLp (fun w : complexCongruenceDomain N => g w.val) 2 (coordinateDomainArea N) ∧
      eLpNorm ((fun w : complexCongruenceDomain N =>
        f (surfaceProjection N (fdCoordinateInclusion N w))) - fun w => g w.val)
        2 (coordinateDomainArea N) ≤ ENNReal.ofReal ε := by
  have hp : MemLp (fun z => f (surfaceProjection N z)) 2 (volume.restrict (congruenceDomain N)) :=
    (Lp.memLp f).comp_measurePreserving (surfaceProjection_measurePreserving N)
  have hc : MemLp (fun w : complexCongruenceDomain N =>
      f (surfaceProjection N (fdCoordinateInclusion N w))) 2 (coordinateDomainArea N) :=
    hp.comp_measurePreserving (fdCoordinateInclusion_measurePreserving N)
  exact exists_smooth_compact_inside_open (isOpen_complexCongruenceDomain N) (coordinateDomainArea N) hc hε

end

end Erdos287.MaassPoincare
end
end

-- Source: Erdos287/CuspNormalizer/Matrix.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.CuspNormalizer

open scoped MatrixGroups

structure Data (u v : ℕ) where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  bezout : (u : ℤ) * a * d - (v : ℤ) * b * c = 1

namespace Data

variable {u v : ℕ}

def integralMatrix (w : Data u v) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![(u : ℤ) * w.a, w.b; (u : ℤ) * v * w.c, (u : ℤ) * w.d]

theorem det_integralMatrix (w : Data u v) : w.integralMatrix.det = u := by
  simp only [integralMatrix, Matrix.det_fin_two_of]
  linear_combination (u : ℤ) * w.bezout

noncomputable def matrix (w : Data u v) : Matrix (Fin 2) (Fin 2) ℝ :=
  (Real.sqrt (u : ℝ))⁻¹ • w.integralMatrix.map (Int.castRingHom ℝ)

theorem det_matrix (w : Data u v) (hu : 0 < u) : w.matrix.det = 1 := by
  have huR : (u : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hu)
  have hd : (w.integralMatrix.map (Int.castRingHom ℝ)).det = (u : ℝ) := by
    change (w.integralMatrix.map fun x : ℤ => (x : ℝ)).det = (u : ℝ)
    rw [← Int.cast_det, w.det_integralMatrix]
    norm_cast
  rw [matrix, Matrix.det_smul, Fintype.card_fin, hd]
  rw [inv_pow, Real.sq_sqrt (Nat.cast_nonneg u)]
  exact inv_mul_cancel₀ huR

noncomputable def element (w : Data u v) (hu : 0 < u) : SL(2, ℝ) :=
  ⟨w.matrix, w.det_matrix hu⟩

def inverse (w : Data u v) : Data u v where
  a := w.d
  b := -w.b
  c := -w.c
  d := w.a
  bezout := by simpa [mul_comm, mul_left_comm, mul_assoc] using w.bezout

@[simp] 
theorem element_inverse (w : Data u v) (hu : 0 < u) :
    w.inverse.element hu = (w.element hu)⁻¹ := by
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [element, matrix, integralMatrix, inverse]

end Data

end Erdos287.CuspNormalizer
end
end

-- Source: Erdos287/CuspNormalizer/Conjugation.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.CuspNormalizer

open scoped MatrixGroups

def realEmbedding : SL(2, ℤ) →* SL(2, ℝ) :=
  Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ)

def realGamma0 (N : ℕ) : Subgroup SL(2, ℝ) :=
  (CongruenceSubgroup.Gamma0 N).map realEmbedding

namespace Data

variable {u v : ℕ}

def conjugateMatrix (w : Data u v) (x y k t : ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![(u : ℤ) * w.a * w.d * x + (u : ℤ) * v * w.b * w.d * k -
        (u : ℤ) * v * w.a * w.c * y - (v : ℤ) * w.b * w.c * t,
      -w.a * w.b * x - (v : ℤ) * w.b ^ 2 * k +
        (u : ℤ) * w.a ^ 2 * y + w.a * w.b * t;
      (u : ℤ) * v * (w.c * w.d * x + (u : ℤ) * w.d ^ 2 * k -
        (v : ℤ) * w.c ^ 2 * y - w.c * w.d * t),
      -(v : ℤ) * w.b * w.c * x - (u : ℤ) * v * w.b * w.d * k +
        (u : ℤ) * v * w.a * w.c * y + (u : ℤ) * w.a * w.d * t]

theorem det_conjugateMatrix (w : Data u v) (x y k t : ℤ)
    (hdet : x * t - y * ((u : ℤ) * v * k) = 1) :
    (w.conjugateMatrix x y k t).det = 1 := by
  calc
    _ = ((u : ℤ) * w.a * w.d - (v : ℤ) * w.b * w.c) ^ 2 *
        (x * t - y * ((u : ℤ) * v * k)) := by
      simp only [conjugateMatrix, Matrix.det_fin_two_of]
      ring
    _ = 1 := by rw [w.bezout, hdet]; norm_num

theorem integralMatrix_mul (w : Data u v) (x y k t : ℤ) :
    w.integralMatrix * !![x, y; (u : ℤ) * v * k, t] =
      w.conjugateMatrix x y k t * w.integralMatrix := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [integralMatrix, conjugateMatrix, Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination -((u : ℤ) * w.a * x + w.b * ((u : ℤ) * v * k)) * w.bezout
  · linear_combination -((u : ℤ) * w.a * y + w.b * t) * w.bezout
  · linear_combination -((u : ℤ) * v * w.c * x + (u : ℤ) * w.d * ((u : ℤ) * v * k)) * w.bezout
  · linear_combination -((u : ℤ) * v * w.c * y + (u : ℤ) * w.d * t) * w.bezout

theorem conjugate_exists (w : Data u v) (hu : 0 < u) (g : SL(2, ℤ))
    (hg : g ∈ CongruenceSubgroup.Gamma0 (u * v)) :
    ∃ δ : SL(2, ℤ), δ ∈ CongruenceSubgroup.Gamma0 (u * v) ∧
      w.element hu * realEmbedding g * (w.element hu)⁻¹ = realEmbedding δ := by
  have hdiv : ((u * v : ℕ) : ℤ) ∣ g 1 0 := by
    simpa only [CongruenceSubgroup.Gamma0_mem,
      ZMod.intCast_zmod_eq_zero_iff_dvd] using hg
  obtain ⟨k, hk⟩ := hdiv
  have hk' : g 1 0 = (u : ℤ) * v * k := by simpa only [Nat.cast_mul] using hk
  have hdet : g 0 0 * g 1 1 - g 0 1 * ((u : ℤ) * v * k) = 1 := by
    simpa only [Matrix.det_fin_two, hk'] using g.property
  let δ : SL(2, ℤ) := ⟨w.conjugateMatrix (g 0 0) (g 0 1) k (g 1 1),
    w.det_conjugateMatrix _ _ _ _ hdet⟩
  refine ⟨δ, ?_, ?_⟩
  · rw [CongruenceSubgroup.Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd]
    refine ⟨w.c * w.d * g 0 0 + (u : ℤ) * w.d ^ 2 * k -
      (v : ℤ) * w.c ^ 2 * g 0 1 - w.c * w.d * g 1 1, ?_⟩
    simp [δ, conjugateMatrix, Nat.cast_mul]
  · have hgm : (g : Matrix (Fin 2) (Fin 2) ℤ) =
        !![g 0 0, g 0 1; (u : ℤ) * v * k, g 1 1] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [hk']
    have hi : w.integralMatrix * (g : Matrix (Fin 2) (Fin 2) ℤ) =
        (δ : Matrix (Fin 2) (Fin 2) ℤ) * w.integralMatrix := by
      calc
        _ = w.integralMatrix * !![g 0 0, g 0 1; (u : ℤ) * v * k, g 1 1] :=
          congrArg (w.integralMatrix * ·) hgm
        _ = _ := w.integralMatrix_mul (g 0 0) (g 0 1) k (g 1 1)
    have hiR : w.integralMatrix.map (Int.castRingHom ℝ) *
        (g : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ) =
        (δ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ) *
        w.integralMatrix.map (Int.castRingHom ℝ) := by
      simpa only [map_mul, RingHom.mapMatrix_apply] using
        congrArg ((Int.castRingHom ℝ).mapMatrix) hi
    have hs : w.element hu * realEmbedding g = realEmbedding δ * w.element hu := by
      apply Subtype.ext
      change w.matrix * (g : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ) =
        (δ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ) * w.matrix
      rw [matrix, Matrix.smul_mul, Matrix.mul_smul, hiR]
    rw [hs, mul_assoc, mul_inv_cancel, mul_one]

end Data

end Erdos287.CuspNormalizer
end
end

-- Source: Erdos287/CuspNormalizer/Geometry.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.CuspNormalizer

open scoped MatrixGroups
open MeasureTheory

theorem realEmbedding_smul (g : SL(2, ℤ)) (z : UpperHalfPlane) :
    realEmbedding g • z = g • z := by
  apply UpperHalfPlane.ext
  rw [UpperHalfPlane.coe_specialLinearGroup_apply,
    UpperHalfPlane.coe_specialLinearGroup_apply]
  change (((((g 0 0 : ℤ) : ℝ) : ℂ) * z + (((g 0 1 : ℤ) : ℝ) : ℂ)) /
    (((((g 1 0 : ℤ) : ℝ) : ℂ)) * z + (((g 1 1 : ℤ) : ℝ) : ℂ))) =
      (((g 0 0 : ℤ) : ℂ) * z + ((g 0 1 : ℤ) : ℂ)) /
        (((g 1 0 : ℤ) : ℂ) * z + ((g 1 1 : ℤ) : ℂ))
  push_cast
  rfl

namespace Data

variable {u v : ℕ}

theorem isometry (w : Data u v) (hu : 0 < u) :
    Isometry (w.element hu • · : UpperHalfPlane → UpperHalfPlane) :=
  isometry_smul _ _

theorem measurePreserving (w : Data u v) (hu : 0 < u) :
    MeasurePreserving (w.element hu • · : UpperHalfPlane → UpperHalfPlane) volume volume := by
  change MeasurePreserving
    (Matrix.SpecialLinearGroup.mapGL ℝ (w.element hu) • · : UpperHalfPlane → UpperHalfPlane)
    volume volume
  exact measurePreserving_smul _ _

end Data

end Erdos287.CuspNormalizer
end
end

-- Source: Erdos287/MaassPoincare/Fourier.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.MaassPoincare

noncomputable section

def horocyclePoint (x y : ℝ) (hy : 0 < y) : UpperHalfPlane := ⟨⟨x, y⟩, hy⟩

@[simp] lemma horocyclePoint_im (x y : ℝ) (hy : 0 < y) :
    (horocyclePoint x y hy).im = y := rfl

@[simp] lemma horocyclePoint_re (x y : ℝ) (hy : 0 < y) :
    (horocyclePoint x y hy).re = x := rfl

def phase (n : ℤ) (x : ℝ) : ℂ :=
  Complex.exp ((n : ℂ) * (2 * Real.pi * Complex.I) * (x : ℂ))

lemma phase_mul (n m : ℤ) (x : ℝ) : phase n x * phase m x = phase (n + m) x := by
  unfold phase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma phase_add_int (n k : ℤ) (x : ℝ) : phase n (x + k) = phase n x := by
  unfold phase
  have he : (n : ℂ) * (2 * Real.pi * Complex.I) * ((x + k : ℝ) : ℂ) =
      (n : ℂ) * (2 * Real.pi * Complex.I) * (x : ℂ) +
        ((n * k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
  rw [he, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

lemma horocyclePoint_add_int (k : ℤ) (x y : ℝ) (hy : 0 < y) :
    horocyclePoint (x + k) y hy = (k : ℝ) +ᵥ horocyclePoint x y hy := by
  apply UpperHalfPlane.ext
  apply Complex.ext <;> simp [horocyclePoint, UpperHalfPlane.coe_vadd, add_comm]

lemma integral_phase (n : ℤ) :
    (∫ x in (0 : ℝ)..1, phase n x) = if n = 0 then 1 else 0 := by
  by_cases hn : n = 0
  · subst n
    simp [phase]
  · simp only [hn, ↓reduceIte]
    have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
    have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have hc : (n : ℂ) * (2 * Real.pi * Complex.I) ≠ 0 := by
      exact mul_ne_zero hn' (mul_ne_zero (mul_ne_zero (by norm_num) hpi) Complex.I_ne_zero)
    unfold phase
    rw [integral_exp_mul_complex hc]
    simp only [Complex.ofReal_one, mul_one, Complex.exp_int_mul_two_pi_mul_I,
      Complex.ofReal_zero, mul_zero, Complex.exp_zero, sub_self, zero_div]

lemma integral_seed_phase (n m : ℤ) (φ : ℝ → ℂ) {y : ℝ} (hy : 0 < y) :
    (∫ x in (0 : ℝ)..1, seed n φ (horocyclePoint x y hy) * phase (-m) x) =
      if m = n then φ y else 0 := by
  have he : (fun x => seed n φ (horocyclePoint x y hy) * phase (-m) x) =
      fun x => φ y * phase (n + -m) x := by
    funext x
    change φ y * phase n x * phase (-m) x = φ y * phase (n + -m) x
    rw [mul_assoc, phase_mul]
  rw [he, intervalIntegral.integral_const_mul, integral_phase]
  by_cases hmn : m = n
  · subst m
    simp
  · have hne : n + -m ≠ 0 := by omega
    simp [hmn, hne]

end

end Erdos287.MaassPoincare
end
end

-- Source: Erdos287/MaassPoincare/FourierExpansion.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.MaassPoincare

open MeasureTheory

noncomputable section

lemma horocyclePoint_continuous {y : ℝ} (hy : 0 < y) :
    Continuous (fun x => horocyclePoint x y hy) := by
  apply UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr
  change Continuous (fun x : ℝ => (⟨x, y⟩ : ℂ))
  have he : (fun x : ℝ => (⟨x, y⟩ : ℂ)) =
      fun x : ℝ => (x : ℂ) + (y : ℂ) * Complex.I := by
    funext x
    apply Complex.ext <;> simp
  rw [he]
  fun_prop

lemma phase_continuous (n : ℤ) : Continuous (phase n) := by unfold phase; fun_prop

def fourierCoefficient (F : UpperHalfPlane → ℂ) (m : ℤ) {y : ℝ} (hy : 0 < y) : ℂ :=
  ∫ x in (0 : ℝ)..1, F (horocyclePoint x y hy) * phase (-m) x

lemma fourierCoefficient_term_hasFiniteSupport {N : ℕ} (hN : 0 < N) (n m : ℤ)
    (φ : ℝ → ℂ) {b : ℝ} (hb : 0 < b) (hcut : ∀ y, φ y ≠ 0 → b ≤ y)
    {y : ℝ} (hy : 0 < y) :
    (Function.support (fun q : CuspCoset N => fourierCoefficient (term n φ q) m hy)).Finite := by
  let p := fun x => horocyclePoint x y hy
  have hK : IsCompact (p '' Set.Icc (0 : ℝ) 1) := isCompact_Icc.image (horocyclePoint_continuous hy)
  apply (finite_terms_on_compact hN n φ hb hcut hK).subset
  intro q hq
  by_contra hn
  apply hq
  change fourierCoefficient (term n φ q) m hy = 0
  unfold fourierCoefficient
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro x hx
  have hzero : term n φ q (p x) = 0 := by
    by_contra he
    exact hn ⟨p x, he, ⟨x, Set.Ioc_subset_Icc_self hx, rfl⟩⟩
  change term n φ q (p x) * phase (-m) x = 0
  rw [hzero, zero_mul]

lemma fourierCoefficient_rows_hasFiniteSupport {N : ℕ} (hN : 0 < N) (n m : ℤ)
    (φ : ℝ → ℂ) {b : ℝ} (hb : 0 < b) (hcut : ∀ y, φ y ≠ 0 → b ≤ y)
    {y : ℝ} (hy : 0 < y) :
    (Function.support (fun r : PrimitiveRow N =>
      fourierCoefficient (fun z => seed n φ ((matrixOfRow r).val • z)) m hy)).Finite := by
  apply Set.Finite.of_injOn (f := (primitiveRowEquiv N).symm)
    (t := Function.support (fun q : CuspCoset N => fourierCoefficient (term n φ q) m hy))
  · intro r hr
    exact hr
  · exact (primitiveRowEquiv N).symm.injective.injOn
  · exact fourierCoefficient_term_hasFiniteSupport hN n m φ hb hcut hy

lemma fourierCoefficient_series {N : ℕ} (hN : 0 < N) (n m : ℤ)
    {φ : ℝ → ℂ} (hφ : Continuous φ) {b : ℝ} (hb : 0 < b)
    (hcut : ∀ y, φ y ≠ 0 → b ≤ y) {y : ℝ} (hy : 0 < y) :
    fourierCoefficient (series N n φ) m hy =
      ∑' q : CuspCoset N, fourierCoefficient (term n φ q) m hy := by
  let p := fun x => horocyclePoint x y hy
  have hp : Continuous p := horocyclePoint_continuous hy
  have hK : IsCompact (p '' Set.Icc (0 : ℝ) 1) := isCompact_Icc.image hp
  let hf := finite_terms_on_compact hN n φ hb hcut hK
  have hint : ∀ q : CuspCoset N,
      IntegrableOn (fun x => term n φ q (p x) * phase (-m) x) (Set.Ioc (0 : ℝ) 1) := by
    intro q
    have hc : Continuous (fun x => term n φ q (p x) * phase (-m) x) :=
      ((term_continuous n hφ q).comp hp).mul (phase_continuous _)
    exact (hc.continuousOn.integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
  have habs : Summable (fun q : CuspCoset N =>
      ∫ x in Set.Ioc (0 : ℝ) 1, ‖term n φ q (p x) * phase (-m) x‖) := by
    apply summable_of_hasFiniteSupport
    change (Function.support (fun q : CuspCoset N =>
      ∫ x in Set.Ioc (0 : ℝ) 1, ‖term n φ q (p x) * phase (-m) x‖)).Finite
    apply hf.subset
    intro q hq
    by_contra hn
    apply hq
    change (∫ x in Set.Ioc (0 : ℝ) 1, ‖term n φ q (p x) * phase (-m) x‖) = 0
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro x hx
    have hzero : term n φ q (p x) = 0 := by
      by_contra he
      exact hn ⟨p x, he, ⟨x, Set.Ioc_subset_Icc_self hx, rfl⟩⟩
    simp only [hzero, zero_mul, norm_zero]
  simp only [fourierCoefficient, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  calc
    (∫ x in Set.Ioc (0 : ℝ) 1, series N n φ (p x) * phase (-m) x) =
        ∫ x in Set.Ioc (0 : ℝ) 1, ∑' q : CuspCoset N, term n φ q (p x) * phase (-m) x := by
      congr 1
      funext x
      exact (tsum_mul_right : (∑' q : CuspCoset N, term n φ q (p x) * phase (-m) x) =
        (∑' q : CuspCoset N, term n φ q (p x)) * phase (-m) x).symm
    _ = ∑' q : CuspCoset N, ∫ x in Set.Ioc (0 : ℝ) 1, term n φ q (p x) * phase (-m) x :=
      (integral_tsum_of_summable_integral_norm hint habs).symm

lemma fourierCoefficient_series_bottomRows {N : ℕ} (hN : 0 < N) (n m : ℤ)
    {φ : ℝ → ℂ} (hφ : Continuous φ) {b : ℝ} (hb : 0 < b)
    (hcut : ∀ y, φ y ≠ 0 → b ≤ y) {y : ℝ} (hy : 0 < y) :
    fourierCoefficient (series N n φ) m hy =
      ∑' r : PrimitiveRow N,
        fourierCoefficient (fun z => seed n φ ((matrixOfRow r).val • z)) m hy := by
  rw [fourierCoefficient_series hN n m hφ hb hcut hy]
  exact ((primitiveRowEquiv N).symm.tsum_eq
    (fun q => fourierCoefficient (term n φ q) m hy)).symm

end

end Erdos287.MaassPoincare
end
end

-- Source: Erdos287/MaassPoincare/ReducedRows.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.MaassPoincare

open CuspMultiplicity

end Erdos287.MaassPoincare
end
end

-- Source: Erdos287/MaassPoincare/RowUnfolding.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.MaassPoincare

open CuspMultiplicity MeasureTheory

noncomputable section

def rowFourierKernel {N : ℕ} (n m : ℤ) (φ : ℝ → ℂ) (r : PrimitiveRow N)
    {y : ℝ} (hy : 0 < y) (x : ℝ) : ℂ :=
  seed n φ ((matrixOfRow r).val • horocyclePoint x y hy) * phase (-m) x

lemma rowFourierKernel_continuous {N : ℕ} (n m : ℤ) {φ : ℝ → ℂ}
    (hφ : Continuous φ) (r : PrimitiveRow N) {y : ℝ} (hy : 0 < y) :
    Continuous (rowFourierKernel n m φ r hy) := by
  change Continuous (fun x => term n φ (mkCoset (matrixOfRow r)) (horocyclePoint x y hy) * phase (-m) x)
  exact ((term_continuous n hφ _).comp (horocyclePoint_continuous hy)).mul (phase_continuous _)

lemma matrixOfRow_im {N : ℕ} (r : PrimitiveRow N) {y : ℝ} (hy : 0 < y) (x : ℝ) :
    ((matrixOfRow r).val • horocyclePoint x y hy).im = imageHeight x y r.val := by
  rw [← imageHeight_modularBottomRow, matrixOfRow_bottomRow, horocyclePoint_re, horocyclePoint_im]

lemma rowFourierKernel_support_bound {N : ℕ} (n m : ℤ) (φ : ℝ → ℂ)
    {b : ℝ} (hb : 0 < b) (hcut : ∀ y, φ y ≠ 0 → b ≤ y)
    (r : PrimitiveRow N) (hc : 0 < r.val.1) {y : ℝ} (hy : 0 < y) {x : ℝ}
    (hx : rowFourierKernel n m φ r hy x ≠ 0) :
    |x| ≤ y / b + 1 + |(r.val.2 : ℝ)| := by
  let c : ℝ := r.val.1
  let d : ℝ := r.val.2
  have hc1 : 1 ≤ c := by dsimp [c]; exact_mod_cast hc
  have hcpos : 0 < c := by linarith
  have hφ : φ (imageHeight x y r.val) ≠ 0 := by
    intro hzero
    apply hx
    unfold rowFourierKernel seed
    rw [matrixOfRow_im, hzero, zero_mul, zero_mul]
  have hh := hcut _ hφ
  have hD : 0 < (c * x + d) ^ 2 + (c * y) ^ 2 := by
    have := sq_pos_of_pos (mul_pos hcpos hy)
    positivity
  change b ≤ y / ((c * x + d) ^ 2 + (c * y) ^ 2) at hh
  have hden := (le_div_iff₀ hD).1 hh
  have hsq : (c * x + d) ^ 2 ≤ y / b := by
    apply (le_div_iff₀ hb).2
    nlinarith [sq_nonneg (c * y)]
  have habs : |c * x + d| ≤ y / b + 1 := by
    nlinarith [sq_abs (c * x + d), sq_nonneg (|c * x + d| - 1), div_nonneg hy.le hb.le]
  have htri : |c * x| ≤ |c * x + d| + |d| := by
    calc
      |c * x| = |(c * x + d) - d| := by congr 1; ring
      _ ≤ |c * x + d| + |d| := abs_sub _ _
  rw [abs_mul, abs_of_pos hcpos] at htri
  have hcx : |x| ≤ c * |x| := by nlinarith [abs_nonneg x]
  exact le_trans hcx (htri.trans (by linarith))

lemma rowFourierKernel_hasCompactSupport {N : ℕ} (n m : ℤ) (φ : ℝ → ℂ)
    {b : ℝ} (hb : 0 < b) (hcut : ∀ y, φ y ≠ 0 → b ≤ y)
    (r : PrimitiveRow N) (hc : 0 < r.val.1) {y : ℝ} (hy : 0 < y) :
    HasCompactSupport (rowFourierKernel n m φ r hy) := by
  apply HasCompactSupport.intro
    (K := Set.Icc (-(y / b + 1 + |(r.val.2 : ℝ)|)) (y / b + 1 + |(r.val.2 : ℝ)|)) isCompact_Icc
  intro x hx
  by_contra hne
  exact hx (abs_le.mp (rowFourierKernel_support_bound n m φ hb hcut r hc hy hne))

lemma rowFourierKernel_integrable {N : ℕ} (n m : ℤ) {φ : ℝ → ℂ} (hφ : Continuous φ)
    {b : ℝ} (hb : 0 < b) (hcut : ∀ y, φ y ≠ 0 → b ≤ y)
    (r : PrimitiveRow N) (hc : 0 < r.val.1) {y : ℝ} (hy : 0 < y) :
    Integrable (rowFourierKernel n m φ r hy) :=
  (rowFourierKernel_continuous n m hφ r hy).integrable_of_hasCompactSupport
    (rowFourierKernel_hasCompactSupport n m φ hb hcut r hc hy)

lemma rowFourierKernel_shift {N : ℕ} (n m : ℤ) (φ : ℝ → ℂ) (r : PrimitiveRow N)
    (k : ℤ) {y : ℝ} (hy : 0 < y) (x : ℝ) :
    rowFourierKernel n m φ (shiftRow r k) hy x = rowFourierKernel n m φ r hy (x + k) := by
  unfold rowFourierKernel
  rw [seed_matrixOfRow_shift, horocyclePoint_add_int, phase_add_int]

lemma hasSum_shifted_fourierCoefficient {N : ℕ} (n m : ℤ) {φ : ℝ → ℂ}
    (hφ : Continuous φ) {b : ℝ} (hb : 0 < b) (hcut : ∀ y, φ y ≠ 0 → b ≤ y)
    (r : PrimitiveRow N) (hc : 0 < r.val.1) {y : ℝ} (hy : 0 < y) :
    HasSum
      (fun k : ℤ => fourierCoefficient
        (fun z => seed n φ ((matrixOfRow (shiftRow r k)).val • z)) m hy)
      (∫ x : ℝ, rowFourierKernel n m φ r hy x) := by
  have hh := (rowFourierKernel_integrable n m hφ hb hcut r hc hy).hasSum_intervalIntegral_comp_add_int
  have he : (fun k : ℤ => ∫ x in (0 : ℝ)..1, rowFourierKernel n m φ r hy (x + k)) =
      fun k : ℤ => fourierCoefficient
        (fun z => seed n φ ((matrixOfRow (shiftRow r k)).val • z)) m hy := by
    funext k
    unfold fourierCoefficient
    congr 1
    funext x
    exact (rowFourierKernel_shift n m φ r k hy x).symm
  rwa [he] at hh

end

end Erdos287.MaassPoincare
end
end

-- Source: Erdos287/MaassPoincare/GeometricFactorization.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.MaassPoincare

open scoped MatrixGroups
open Matrix Matrix.SpecialLinearGroup MeasureTheory

noncomputable section

def realTranslation (t : ℝ) : SL(2, ℝ) :=
  ⟨!![1, t; 0, 1], by simp⟩

def scaledInversion (c : ℝ) (hc : c ≠ 0) : SL(2, ℝ) :=
  ⟨!![0, -c⁻¹; c, 0], by simp [Matrix.det_fin_two_of, hc]⟩

lemma realTranslation_smul (t : ℝ) (z : UpperHalfPlane) :
    realTranslation t • z = t +ᵥ z := by
  apply UpperHalfPlane.ext
  rw [UpperHalfPlane.coe_specialLinearGroup_apply, UpperHalfPlane.coe_vadd]
  simp [realTranslation, add_comm]

lemma realEmbedding_factorization (g : SL(2, ℤ)) (hc : g 1 0 ≠ 0) :
    CuspNormalizer.realEmbedding g =
      realTranslation ((g 0 0 : ℝ) / (g 1 0 : ℝ)) *
        scaledInversion (g 1 0 : ℝ) (by exact_mod_cast hc) *
          realTranslation ((g 1 1 : ℝ) / (g 1 0 : ℝ)) := by
  have hc' : (g 1 0 : ℝ) ≠ 0 := by exact_mod_cast hc
  have hdetZ : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    simpa only [Matrix.det_fin_two] using g.property
  have hdet : (g 0 0 : ℝ) * (g 1 1 : ℝ) - (g 0 1 : ℝ) * (g 1 0 : ℝ) = 1 := by
    exact_mod_cast hdetZ
  apply Subtype.ext
  change g.val.map (Int.castRingHom ℝ) =
    ((!![1, (g 0 0 : ℝ) / (g 1 0 : ℝ); 0, 1] : Matrix (Fin 2) (Fin 2) ℝ) *
      !![0, -((g 1 0 : ℝ))⁻¹; (g 1 0 : ℝ), 0]) *
      !![1, (g 1 1 : ℝ) / (g 1 0 : ℝ); 0, 1]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hc']
  all_goals field_simp [hc']
  all_goals linear_combination -hdet

lemma horocyclePoint_add (s x y : ℝ) (hy : 0 < y) :
    horocyclePoint (x + s) y hy = s +ᵥ horocyclePoint x y hy := by
  apply UpperHalfPlane.ext
  apply Complex.ext <;> simp [horocyclePoint, UpperHalfPlane.coe_vadd, add_comm]

lemma phase_add (n : ℤ) (x s : ℝ) : phase n (x + s) = phase n x * phase n s := by
  unfold phase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma phase_neg_mul (n : ℤ) (x : ℝ) : phase (-n) x * phase n x = 1 := by
  rw [phase_mul]
  simp [phase]

lemma seed_realTranslate (n : ℤ) (φ : ℝ → ℂ) (s : ℝ) (z : UpperHalfPlane) :
    seed n φ (s +ᵥ z) = phase n s * seed n φ z := by
  unfold seed
  rw [UpperHalfPlane.vadd_im, UpperHalfPlane.vadd_re]
  change φ z.im * phase n (s + z.re) = phase n s * (φ z.im * phase n z.re)
  rw [phase_add]
  ring

def geometricFourierKernel (n m : ℤ) (φ : ℝ → ℂ) (c : ℝ) (hc : c ≠ 0)
    {y : ℝ} (hy : 0 < y) (t : ℝ) : ℂ :=
  seed n φ (scaledInversion c hc • horocyclePoint t y hy) * phase (-m) t

lemma rowFourierKernel_eq_geometric {N : ℕ} (n m : ℤ) (φ : ℝ → ℂ)
    (r : PrimitiveRow N) (hc : 0 < r.val.1) {y : ℝ} (hy : 0 < y) (x : ℝ) :
    rowFourierKernel n m φ r hy x =
      (phase n (((matrixOfRow r).val 0 0 : ℝ) / (r.val.1 : ℝ)) *
        phase m ((r.val.2 : ℝ) / (r.val.1 : ℝ))) *
        geometricFourierKernel n m φ (r.val.1 : ℝ) (by exact_mod_cast hc.ne') hy
          (x + (r.val.2 : ℝ) / (r.val.1 : ℝ)) := by
  let g := (matrixOfRow r).val
  have hrow := matrixOfRow_bottomRow r
  have hgc : g 1 0 = r.val.1 := congrArg Prod.fst hrow
  have hgd : g 1 1 = r.val.2 := congrArg Prod.snd hrow
  have hc' : g 1 0 ≠ 0 := by rw [hgc]; exact hc.ne'
  unfold rowFourierKernel geometricFourierKernel
  rw [← CuspNormalizer.realEmbedding_smul, realEmbedding_factorization g hc', mul_smul,
    mul_smul, realTranslation_smul, realTranslation_smul, seed_realTranslate]
  simp only [hgc, hgd]
  rw [← horocyclePoint_add, phase_add]
  have hh := phase_neg_mul m ((r.val.2 : ℝ) / (r.val.1 : ℝ))
  linear_combination -(phase n ((g 0 0 : ℝ) / (r.val.1 : ℝ)) *
    seed n φ (scaledInversion (r.val.1 : ℝ) (by exact_mod_cast hc.ne') •
      horocyclePoint (x + (r.val.2 : ℝ) / (r.val.1 : ℝ)) y hy) * phase (-m) x) * hh

lemma integral_rowFourierKernel_eq_geometric {N : ℕ} (n m : ℤ) (φ : ℝ → ℂ)
    (r : PrimitiveRow N) (hc : 0 < r.val.1) {y : ℝ} (hy : 0 < y) :
    (∫ x : ℝ, rowFourierKernel n m φ r hy x) =
      (phase n (((matrixOfRow r).val 0 0 : ℝ) / (r.val.1 : ℝ)) *
        phase m ((r.val.2 : ℝ) / (r.val.1 : ℝ))) *
          ∫ t : ℝ, geometricFourierKernel n m φ (r.val.1 : ℝ)
            (by exact_mod_cast hc.ne') hy t := by
  simp_rw [rowFourierKernel_eq_geometric n m φ r hc hy]
  rw [integral_const_mul, integral_add_right_eq_self]

end

end Erdos287.MaassPoincare
end
end

