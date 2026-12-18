import Mathlib
import Conjectures.Cuts.Refute3704bd73b4eb10f6f041c1ac.Part2

/-!
Adapted from the Apache-2.0 formalization by Ruonan Li and Chuandong Xu,
Counterexamples to the KNRS Conjecture from Subdivisions of K_4
(arXiv:2612.01621v1, github.com/Yazum/knrs-counterexamples).
-/

-- Module 43: Support.Kernels.FiniteSymmetries
section KNRSMod43
/-!
# Finite transitive kernel tests

This proves the row-normalization part of the coordinate-type argument.
Transitivity is expressed by actual permutations preserving the kernel.
-/

open scoped BigOperators Classical

namespace KNRSKernels

namespace FiniteProbability

variable {Ω : Type*} [Fintype Ω]

/-- Uniform probability on a finite nonempty set. -/
noncomputable def uniform [Nonempty Ω] : FiniteProbability Ω where
  weight _ := (Fintype.card Ω : ℝ)⁻¹
  nonneg _ := inv_nonneg.mpr (Nat.cast_nonneg _)
  total := by simp [Fintype.card_ne_zero]

@[simp] theorem uniform_weight [Nonempty Ω] (x : Ω) :
    (uniform : FiniteProbability Ω).weight x = (Fintype.card Ω : ℝ)⁻¹ := rfl

/-- One row integral with respect to a finite probability measure. -/
def row (μ : FiniteProbability Ω) (K : SymmetricKernel Ω) (x : Ω) : ℝ :=
  ∑ y, μ.weight y * K x y

theorem mean_eq_sum_weight_mul_row (μ : FiniteProbability Ω) (K : SymmetricKernel Ω) :
    μ.mean K = ∑ x, μ.weight x * μ.row K x := by
  simp only [mean, row, Finset.mul_sum, mul_assoc]

theorem row_scale (μ : FiniteProbability Ω) (K : SymmetricKernel Ω) (c : ℝ) (x : Ω) :
    μ.row (K.scale c) x = c * μ.row K x := by
  simp only [row, SymmetricKernel.scale_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  ring

end FiniteProbability

namespace SymmetricKernel

variable {Ω : Type*} [Fintype Ω]

/-- The full kernel automorphism group acts transitively on the states. -/
def IsTransitive (K : SymmetricKernel Ω) : Prop :=
  ∀ x y, ∃ e : Ω ≃ Ω, e x = y ∧ ∀ a b, K (e a) (e b) = K a b

theorem IsTransitive.uniform_rows_eq [Nonempty Ω] {K : SymmetricKernel Ω}
    (hK : K.IsTransitive) (x y : Ω) :
    FiniteProbability.uniform.row K x = FiniteProbability.uniform.row K y := by
  obtain ⟨e, he, hpres⟩ := hK x y
  calc
    FiniteProbability.uniform.row K x =
        ∑ z, (Fintype.card Ω : ℝ)⁻¹ * K x z := rfl
    _ = ∑ z, (Fintype.card Ω : ℝ)⁻¹ * K y (e z) := by
      apply Finset.sum_congr rfl
      intro z _
      rw [← he, hpres]
    _ = FiniteProbability.uniform.row K y :=
      Equiv.sum_comp e (fun z => (Fintype.card Ω : ℝ)⁻¹ * K y z)

theorem IsTransitive.uniform_mean_eq_row [Nonempty Ω] {K : SymmetricKernel Ω}
    (hK : K.IsTransitive) (x : Ω) :
    FiniteProbability.uniform.mean K = FiniteProbability.uniform.row K x := by
  rw [FiniteProbability.mean_eq_sum_weight_mul_row]
  calc
    (∑ y, FiniteProbability.uniform.weight y * FiniteProbability.uniform.row K y) =
        ∑ y, FiniteProbability.uniform.weight y * FiniteProbability.uniform.row K x := by
      apply Finset.sum_congr rfl
      intro y _
      rw [hK.uniform_rows_eq y x]
    _ = FiniteProbability.uniform.row K x := by
      rw [← Finset.sum_mul, FiniteProbability.total, one_mul]

theorem IsTransitive.normalize_isMarkov [Nonempty Ω] {K : SymmetricKernel Ω}
    (hK : K.IsTransitive) (hm : FiniteProbability.uniform.mean K ≠ 0) :
    FiniteProbability.uniform.IsMarkov
      (K.scale (FiniteProbability.uniform.mean K)⁻¹) := by
  intro x _
  change FiniteProbability.uniform.row
    (K.scale (FiniteProbability.uniform.mean K)⁻¹) x = 1
  rw [FiniteProbability.row_scale, ← hK.uniform_mean_eq_row x, inv_mul_cancel₀ hm]

omit [Fintype Ω] in
theorem IsTransitive.scale {K : SymmetricKernel Ω} (hK : K.IsTransitive) (c : ℝ) :
    (K.scale c).IsTransitive := by
  intro x y
  obtain ⟨e, he, hpres⟩ := hK x y
  exact ⟨e, he, fun a b => congrArg (c * ·) (hpres a b)⟩

end SymmetricKernel

end KNRSKernels
end KNRSMod43

-- Module 44: Support.Kernels.TypeClassTests
section KNRSMod44
/-!
# Uniform transitive kernels on coordinate types

The conditional product probability is uniform on a positive-mass type.
Coordinate permutations are actual automorphisms of the restricted tensor
kernel; normalization by its positive mean then gives a Markov test.
-/

open scoped BigOperators Classical

namespace KNRSKernels

namespace FiniteProbability

variable {Ω : Type*} [Fintype Ω]

theorem ext_weights {μ ν : FiniteProbability Ω} (h : ∀ x, μ.weight x = ν.weight x) :
    μ = ν := by
  cases μ
  cases ν
  congr
  exact funext h

theorem eq_uniform_of_weights_eq [Nonempty Ω] (μ : FiniteProbability Ω)
    (h : ∀ x y, μ.weight x = μ.weight y) : μ = uniform := by
  apply ext_weights
  intro x
  have hc : (Fintype.card Ω : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have ht : (Fintype.card Ω : ℝ) * μ.weight x = 1 := by
    calc
      (Fintype.card Ω : ℝ) * μ.weight x = ∑ _y : Ω, μ.weight x := by simp
      _ = ∑ y, μ.weight y := Finset.sum_congr rfl (fun y _ => h x y)
      _ = 1 := μ.total
  change μ.weight x = (Fintype.card Ω : ℝ)⁻¹
  rw [← one_div]
  exact (eq_div_iff hc).2 (by simpa only [mul_comm] using ht)

theorem nonempty_of_mass_pos (μ : FiniteProbability Ω) (s : Finset Ω)
    (hs : 0 < μ.mass s) : Nonempty s := by
  have hne : s.Nonempty := by
    by_contra h
    have hz : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
    simp [mass, hz] at hs
  obtain ⟨x, hx⟩ := hne
  exact ⟨⟨x, hx⟩⟩

theorem isPSD_scale (μ : FiniteProbability Ω) (K : SymmetricKernel Ω)
    (hK : μ.IsPSD K) (c : ℝ) (hc : 0 ≤ c) : μ.IsPSD (K.scale c) := by
  have heq : μ.weightedMatrix (K.scale c) = c • μ.weightedMatrix K := by
    ext x y
    simp only [weightedMatrix, SymmetricKernel.scale_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  change (μ.weightedMatrix (K.scale c)).PosSemidef
  rw [heq]
  exact hK.smul hc

end FiniteProbability

namespace CoordinateTypes

variable {I Ω : Type*} [Fintype I] [Fintype Ω]

/-- All words realizing one specified profile; unrealized profiles give the empty set. -/
noncomputable def typeClass (c : Ω → Fin (Fintype.card I + 1)) : Finset (I → Ω) :=
  Finset.univ.filter (fun x => profile x = c)

@[simp] theorem mem_typeClass (c : Ω → Fin (Fintype.card I + 1)) (x : I → Ω) :
    x ∈ typeClass c ↔ profile x = c := by simp [typeClass]

/-- Precomposition by a coordinate permutation on the full word space. -/
def permuteWords (e : Equiv.Perm I) : (I → Ω) ≃ (I → Ω) where
  toFun x := x ∘ e
  invFun x := x ∘ e.symm
  left_inv x := by funext i; simp
  right_inv x := by funext i; simp

omit [Fintype I] [Fintype Ω] in
@[simp] theorem permuteWords_apply (e : Equiv.Perm I) (x : I → Ω) (i : I) :
    permuteWords e x i = x (e i) := rfl

/-- The same permutation restricted to a type class. -/
noncomputable def permuteClass (c : Ω → Fin (Fintype.card I + 1)) (e : Equiv.Perm I) :
    typeClass c ≃ typeClass c :=
  (permuteWords e).subtypeEquiv (fun x => by simp [permuteWords, profile_comp_perm])

theorem typeClass_isTransitive (K : SymmetricKernel Ω)
    (c : Ω → Fin (Fintype.card I + 1)) :
    ((K.power I).restrict (typeClass c)).IsTransitive := by
  intro x y
  have hxy : profile x.val = profile y.val :=
    (mem_typeClass c x.val).1 x.property |>.trans ((mem_typeClass c y.val).1 y.property).symm
  obtain ⟨e, he⟩ := exists_perm_of_profile_eq hxy
  refine ⟨permuteClass c e, ?_, ?_⟩
  · apply Subtype.ext
    exact funext he
  · intro a b
    change (∏ i, K (a.val (e i)) (b.val (e i))) = ∏ i, K (a.val i) (b.val i)
    exact Equiv.prod_comp e (fun i => K (a.val i) (b.val i))

theorem condition_typeClass_eq_uniform (μ : FiniteProbability Ω)
    (c : Ω → Fin (Fintype.card I + 1))
    (hc : 0 < (μ.power I).mass (typeClass c)) :
    letI : Nonempty (typeClass c) := (μ.power I).nonempty_of_mass_pos _ hc
    (μ.power I).condition (typeClass c) hc = FiniteProbability.uniform := by
  letI : Nonempty (typeClass c) := (μ.power I).nonempty_of_mass_pos _ hc
  apply FiniteProbability.eq_uniform_of_weights_eq
  intro x y
  apply congrArg (fun a => a / (μ.power I).mass (typeClass c))
  change (∏ i, μ.weight (x.val i)) = ∏ i, μ.weight (y.val i)
  exact prod_eq_of_profile_eq μ.weight
    (((mem_typeClass c x.val).1 x.property).trans ((mem_typeClass c y.val).1 y.property).symm)

end CoordinateTypes
end KNRSKernels
end KNRSMod44

-- Module 45: Support.Kernels.TypeLimit
section KNRSMod45
/-!
# Removing the polynomial loss from type-class testing

The type-class argument compares every positive
tensor power up to a polynomial factor. The lemmas below remove that factor.
They allow zero bases and, in the first form, any fixed nonnegative prefactor.
-/

namespace KNRSKernels

open Filter
open scoped Topology

/-- The mass of a type class does not cost anything after isolated vertices
are removed: its vertex exponent is at most twice its edge exponent. -/
theorem type_mass_power_bound {u c d : ℝ} {n m : ℕ}
    (hu : 0 ≤ u) (hu₁ : u ≤ 1) (hc : 0 ≤ c) (hnm : n ≤ 2 * m)
    (hcd : c ^ m ≤ d) : (u ^ 2 * c) ^ m ≤ u ^ n * d := by
  rw [mul_pow, ← pow_mul]
  calc
    u ^ (2 * m) * c ^ m ≤ u ^ n * c ^ m :=
      mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hu hu₁ hnm) (pow_nonneg hc m)
    _ ≤ u ^ n * d := mul_le_mul_of_nonneg_left hcd (pow_nonneg hu n)

/-- A fixed polynomial loss cannot reverse the order of exponential bases.
The estimate need only hold eventually. No positivity of `a` is required. -/
theorem le_of_eventually_pow_le_polynomial_mul_pow
    {a b C : ℝ} (hb : 0 ≤ b) (hC : 0 ≤ C) (d : ℕ)
    (h : ∀ᶠ n : ℕ in atTop, a ^ n ≤ C * ((n : ℝ) + 1) ^ d * b ^ n) :
    a ≤ b := by
  by_contra hab
  have hba : b < a := lt_of_not_ge hab
  have ha : 0 < a := lt_of_le_of_lt hb hba
  have hratio₀ : 0 ≤ b / a := div_nonneg hb ha.le
  have hratio₁ : b / a < 1 := (div_lt_one ha).2 hba
  have hlim : Tendsto
      (fun n : ℕ => C * 2 ^ d * ((n : ℝ) ^ d * (b / a) ^ n)) atTop (𝓝 0) := by
    simpa using
      (tendsto_pow_const_mul_const_pow_of_lt_one d hratio₀ hratio₁).const_mul (C * 2 ^ d)
  have hbound : ∀ᶠ n : ℕ in atTop,
      1 ≤ C * 2 ^ d * ((n : ℝ) ^ d * (b / a) ^ n) := by
    filter_upwards [h, eventually_ge_atTop 1] with n hn hn₁
    have hn₁' : (1 : ℝ) ≤ n := by exact_mod_cast hn₁
    have hshift : (n : ℝ) + 1 ≤ 2 * (n : ℝ) := by linarith
    have hnormalized : 1 ≤ C * ((n : ℝ) + 1) ^ d * (b / a) ^ n := by
      rw [div_pow, ← mul_div_assoc]
      apply (le_div_iff₀ (pow_pos ha n)).2
      simpa only [one_mul] using hn
    calc
      1 ≤ C * ((n : ℝ) + 1) ^ d * (b / a) ^ n := hnormalized
      _ ≤ C * (2 * (n : ℝ)) ^ d * (b / a) ^ n :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by positivity) hshift d) hC)
          (pow_nonneg hratio₀ n)
      _ = C * 2 ^ d * ((n : ℝ) ^ d * (b / a) ^ n) := by
        rw [mul_pow]
        ring
  have hbad : (1 : ℝ) ≤ 0 := ge_of_tendsto hlim hbound
  norm_num at hbad

/-- The all-positive-integer version used after taking coordinate type classes. -/
theorem le_of_pow_le_polynomial_mul_pow
    {a b : ℝ} (hb : 0 ≤ b) (d : ℕ)
    (h : ∀ n : ℕ, 0 < n → a ^ n ≤ ((n : ℝ) + 1) ^ d * b ^ n) :
    a ≤ b := by
  apply le_of_eventually_pow_le_polynomial_mul_pow hb (show (0 : ℝ) ≤ 1 by norm_num) d
  filter_upwards [eventually_ge_atTop 1] with n hn
  simpa only [one_mul] using h n (lt_of_lt_of_le Nat.zero_lt_one hn)

/-- The denominator form occurring in the source's type-class estimate. -/
theorem le_of_pow_div_polynomial_le_pow
    {a b : ℝ} (hb : 0 ≤ b) (d : ℕ)
    (h : ∀ n : ℕ, 0 < n → a ^ n / ((n : ℝ) + 1) ^ d ≤ b ^ n) :
    a ≤ b := by
  apply le_of_pow_le_polynomial_mul_pow hb d
  intro n hn
  have hdenom : 0 < ((n : ℝ) + 1) ^ d := pow_pos (by positivity) d
  simpa only [mul_comm] using (div_le_iff₀ hdenom).1 (h n hn)

end KNRSKernels
end KNRSMod45

-- Module 46: Support.Kernels.FiniteTesting
section KNRSMod46
/-!
# Finite kernel testing predicates

These are explicitly finite-space statements. They do not define the
source's regular-KNRS property, which is a property of graphons on `[0,1]`.
-/

open scoped BigOperators Classical

namespace KNRSKernels

universe u v

variable {V : Type v} [Fintype V]

/-- The finite uniform vertex-transitive Markov tests for finite kernels. -/
def FiniteTransitiveTesting (H : SimpleGraph V) : Prop :=
  ∀ (Ω : Type u) [Fintype Ω] [Nonempty Ω] (K : SymmetricKernel Ω),
    (∀ x y, 0 ≤ K x y) → FiniteProbability.uniform.IsPSD K →
    FiniteProbability.uniform.IsMarkov K → K.IsTransitive →
    1 ≤ finiteDensity H FiniteProbability.uniform K

/-- All finite weighted nonnegative PSD kernels, without Markov normalization. -/
def FinitePSDTesting (H : SimpleGraph V) : Prop :=
  ∀ (Ω : Type u) [Fintype Ω] (μ : FiniteProbability Ω) (K : SymmetricKernel Ω),
    (∀ x y, 0 ≤ K x y) → μ.IsPSD K →
    μ.mean K ^ H.edgeSet.ncard ≤ finiteDensity H μ K

/-- All finite weighted nonnegative PSD Markov kernels. -/
def FiniteMarkovTesting (H : SimpleGraph V) : Prop :=
  ∀ (Ω : Type u) [Fintype Ω] (μ : FiniteProbability Ω) (K : SymmetricKernel Ω),
    (∀ x y, 0 ≤ K x y) → μ.IsPSD K → μ.IsMarkov K →
    1 ≤ finiteDensity H μ K

theorem FinitePSDTesting.markov {H : SimpleGraph V} (hH : FinitePSDTesting.{u} H) :
    FiniteMarkovTesting.{u} H := by
  intro Ω _ μ K hnonneg hpsd hmarkov
  simpa only [μ.mean_eq_one K hmarkov, one_pow] using hH Ω μ K hnonneg hpsd

theorem FiniteMarkovTesting.transitive {H : SimpleGraph V} (hH : FiniteMarkovTesting.{u} H) :
    FiniteTransitiveTesting.{u} H := by
  intro Ω _ _ K hnonneg hpsd hmarkov _
  exact hH Ω FiniteProbability.uniform K hnonneg hpsd hmarkov

/-- A transitive Markov test yields the mean-power bound on the corresponding
unnormalized transitive kernel. Zero mean is handled without division. -/
theorem FiniteTransitiveTesting.mean_lower_bound {H : SimpleGraph V}
    (hH : FiniteTransitiveTesting.{u} H) {Ω : Type u} [Fintype Ω] [Nonempty Ω]
    (K : SymmetricKernel Ω) (hnonneg : ∀ x y, 0 ≤ K x y)
    (hpsd : FiniteProbability.uniform.IsPSD K) (htrans : K.IsTransitive) :
    FiniteProbability.uniform.mean K ^ H.edgeSet.ncard ≤
      finiteDensity H FiniteProbability.uniform K := by
  let μ : FiniteProbability Ω := FiniteProbability.uniform
  change μ.mean K ^ H.edgeSet.ncard ≤ finiteDensity H μ K
  have hm : 0 ≤ μ.mean K := μ.mean_nonneg K hnonneg
  by_cases hz : μ.mean K = 0
  · by_cases he : H.edgeSet.ncard = 0
    · have hbot : H = ⊥ := SimpleGraph.edgeSet_eq_empty.mp
        ((Set.ncard_eq_zero (Set.toFinite _)).mp he)
      simp [hbot]
    · simpa only [hz, zero_pow he] using finiteDensity_nonneg H μ K hnonneg
  · have hp : 0 < μ.mean K := lt_of_le_of_ne hm (Ne.symm hz)
    have hscaled : ∀ x y, 0 ≤ K.scale (μ.mean K)⁻¹ x y :=
      fun x y => mul_nonneg (inv_nonneg.mpr hm) (hnonneg x y)
    have ht := hH Ω (K.scale (μ.mean K)⁻¹) hscaled
      (μ.isPSD_scale K hpsd _ (inv_nonneg.mpr hm))
      (htrans.normalize_isMarkov hz) (htrans.scale _)
    rw [finiteDensity_scale] at ht
    change μ.mean K ^ H.edgeSet.ncard ≤ finiteDensity H μ K
    calc
      μ.mean K ^ H.edgeSet.ncard = μ.mean K ^ H.edgeSet.ncard * 1 := (mul_one _).symm
      _ ≤ μ.mean K ^ H.edgeSet.ncard *
          ((μ.mean K)⁻¹ ^ H.edgeSet.ncard * finiteDensity H μ K) :=
        mul_le_mul_of_nonneg_left ht (pow_nonneg hm _)
      _ = finiteDensity H μ K := by
        rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ (ne_of_gt hp), one_pow, one_mul]

end KNRSKernels
end KNRSMod46

-- Module 47: Support.Kernels.FiniteMass
section KNRSMod47
/-!
# Diagonal mass retained by a finite PSD compression

The coordinate-type argument only needs the following elementary matrix
estimate. We obtain it from positivity on differences of two coordinate
vectors, avoiding any choice of square roots.
-/

open scoped BigOperators Classical

namespace KNRSKernels

variable {ι : Type*} [Fintype ι]

omit [Fintype ι] in
theorem twice_entry_le_diagonal_sum {A : Matrix ι ι ℝ} (hA : A.PosSemidef)
    (i j : ι) : 2 * A i j ≤ A i i + A j j := by
  have h := (hA.submatrix ![i, j]).dotProduct_mulVec_nonneg ![1, -1]
  have hs : A j i = A i j := by simpa using hA.isHermitian.apply i j
  simp [dotProduct, Matrix.mulVec, Matrix.submatrix, Fin.sum_univ_two, hs] at h
  linarith

/-- Some diagonal entry retains at least the square-of-cardinality fraction
of the total matrix mass. This does not require entrywise nonnegativity. -/
theorem exists_diagonal_mass [Nonempty ι] {A : Matrix ι ι ℝ} (hA : A.PosSemidef) :
    ∃ i, (∑ j, ∑ k, A j k) ≤ (Fintype.card ι : ℝ) ^ 2 * A i i := by
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun j => A j j)
    Finset.univ_nonempty
  refine ⟨i, ?_⟩
  calc
    (∑ j, ∑ k, A j k) ≤ ∑ _j : ι, ∑ _k : ι, A i i := by
      apply Finset.sum_le_sum
      intro j _
      apply Finset.sum_le_sum
      intro k _
      have hj := hi j (Finset.mem_univ j)
      have hk := hi k (Finset.mem_univ k)
      have hjk := twice_entry_le_diagonal_sum hA j k
      linarith
    _ = (Fintype.card ι : ℝ) ^ 2 * A i i := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring

/-- The selected type has strictly positive internal mass whenever the
total mass is positive, including in the presence of empty/null classes. -/
theorem exists_positive_diagonal_mass {A : Matrix ι ι ℝ} (hA : A.PosSemidef)
    (hpos : 0 < ∑ j, ∑ k, A j k) :
    ∃ i, 0 < A i i ∧
      (∑ j, ∑ k, A j k) / (Fintype.card ι : ℝ) ^ 2 ≤ A i i := by
  haveI : Nonempty ι := by
    by_contra h
    haveI : IsEmpty ι := not_nonempty_iff.mp h
    simp at hpos
  obtain ⟨i, hi⟩ := exists_diagonal_mass hA
  have hc : 0 < (Fintype.card ι : ℝ) ^ 2 := by positivity
  refine ⟨i, ?_, (div_le_iff₀ hc).2 ?_⟩
  · exact (mul_pos_iff_of_pos_left hc).1 (lt_of_lt_of_le hpos hi)
  · simpa only [mul_comm] using hi

end KNRSKernels
end KNRSMod47

-- Module 48: Support.Kernels.FiniteCompression
section KNRSMod48
/-!
# Finite partition compression

The block matrix records unnormalized edge mass. Empty cells and cells of
zero probability are allowed throughout.
-/

open scoped BigOperators Classical
open Matrix

namespace KNRSKernels
namespace FiniteProbability

variable {Ω T : Type*} [Fintype Ω]

/-- Indicator matrix of the cells of a finite partition map. -/
noncomputable def indicatorMatrix (c : Ω → T) : Matrix T Ω ℝ :=
  fun i x => if c x = i then 1 else 0

/-- Total kernel mass between two cells of a finite partition. -/
noncomputable def blockMass (μ : FiniteProbability Ω) (K : SymmetricKernel Ω)
    (c : Ω → T) : Matrix T T ℝ :=
  fun i j => ∑ x, ∑ y,
    if c x = i ∧ c y = j then μ.weight x * K x y * μ.weight y else 0

theorem blockMass_eq_compression (μ : FiniteProbability Ω) (K : SymmetricKernel Ω)
    (c : Ω → T) :
    μ.blockMass K c = indicatorMatrix c * μ.weightedMatrix K * (indicatorMatrix c)ᴴ := by
  rw [Matrix.mul_assoc]
  ext i j
  simp only [blockMass, Matrix.mul_apply, Matrix.conjTranspose_apply,
    indicatorMatrix, weightedMatrix, star_trivial, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  by_cases hx : c x = i
  · by_cases hy : c y = j <;> simp [hx, hy]
  · simp [hx]

/-- Compression by a partition preserves operator PSD. -/
theorem blockMass_posSemidef [Fintype T] (μ : FiniteProbability Ω)
    (K : SymmetricKernel Ω) (c : Ω → T) (hK : μ.IsPSD K) :
    (μ.blockMass K c).PosSemidef := by
  rw [μ.blockMass_eq_compression K c]
  exact (show (μ.weightedMatrix K).PosSemidef from hK).mul_mul_conjTranspose_same
    (indicatorMatrix c)

theorem blockMass_nonneg (μ : FiniteProbability Ω) (K : SymmetricKernel Ω)
    (c : Ω → T) (hK : ∀ x y, 0 ≤ K x y) (i j : T) :
    0 ≤ μ.blockMass K c i j := by
  apply Finset.sum_nonneg
  intro x _
  apply Finset.sum_nonneg
  intro y _
  by_cases hxy : c x = i ∧ c y = j
  · simp only [if_pos hxy]
    exact mul_nonneg (mul_nonneg (μ.nonneg x) (hK x y)) (μ.nonneg y)
  · simp only [if_neg hxy, le_refl]

/-- The compression retains all edge mass, including mass in cross-cell entries. -/
theorem sum_blockMass [Fintype T] (μ : FiniteProbability Ω) (K : SymmetricKernel Ω)
    (c : Ω → T) : ∑ i, ∑ j, μ.blockMass K c i j = μ.mean K := by
  unfold blockMass mean
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset T))
    (t := (Finset.univ : Finset Ω))]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  simp [ite_and, mul_assoc, mul_left_comm, mul_comm]

theorem blockMass_eq_sum_filter (μ : FiniteProbability Ω) (K : SymmetricKernel Ω)
    (c : Ω → T) (i j : T) :
    μ.blockMass K c i j =
      ∑ x ∈ Finset.univ.filter (fun x => c x = i),
        ∑ y ∈ Finset.univ.filter (fun y => c y = j),
          μ.weight x * μ.weight y * K x y := by
  simp only [blockMass, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : c x = i
  · simp only [hx, true_and, if_true]
    apply Finset.sum_congr rfl
    intro y _
    by_cases hy : c y = j
    · simp only [hy, if_true]
      ring
    · simp only [hy, if_false]
  · simp [hx]

theorem blockMass_diagonal (μ : FiniteProbability Ω) (K : SymmetricKernel Ω)
    (c : Ω → T) (i : T) :
    μ.blockMass K c i i =
      ∑ x ∈ Finset.univ.filter (fun x => c x = i),
        ∑ y ∈ Finset.univ.filter (fun y => c y = i),
          μ.weight x * μ.weight y * K x y :=
  μ.blockMass_eq_sum_filter K c i i

/-- Positive internal kernel mass implies positive probability mass of the cell.
No sign condition on the kernel is needed. -/
theorem mass_pos_of_blockMass_pos (μ : FiniteProbability Ω) (K : SymmetricKernel Ω)
    (c : Ω → T) (i : T) (hpos : 0 < μ.blockMass K c i i) :
    0 < μ.mass (Finset.univ.filter (fun x => c x = i)) := by
  by_contra h
  have hzero : μ.mass (Finset.univ.filter (fun x => c x = i)) = 0 :=
    le_antisymm (le_of_not_gt h) (μ.mass_nonneg _)
  have hweights : ∀ x ∈ Finset.univ.filter (fun x => c x = i), μ.weight x = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => μ.nonneg x)).1 hzero
  have hblock : μ.blockMass K c i i = 0 := by
    rw [μ.blockMass_diagonal K c i]
    apply Finset.sum_eq_zero
    intro x hx
    simp only [hweights x hx, zero_mul, Finset.sum_const_zero]
  exact (ne_of_gt hpos) hblock

/-- The conditional mean equals internal mass divided by the square of cell mass. -/
theorem condition_mean_eq_blockMass (μ : FiniteProbability Ω) (K : SymmetricKernel Ω)
    (c : Ω → T) (i : T)
    (hs : 0 < μ.mass (Finset.univ.filter (fun x => c x = i))) :
    μ.mass (Finset.univ.filter (fun x => c x = i)) ^ 2 *
        (μ.condition (Finset.univ.filter (fun x => c x = i)) hs).mean
          (K.restrict (Finset.univ.filter (fun x => c x = i))) =
      μ.blockMass K c i i := by
  let s := Finset.univ.filter (fun x => c x = i)
  change μ.mass s ^ 2 * (μ.condition s hs).mean (K.restrict s) = μ.blockMass K c i i
  calc
    μ.mass s ^ 2 * (μ.condition s hs).mean (K.restrict s) =
        ∑ x : s, ∑ y : s, μ.weight x.val * μ.weight y.val * K x.val y.val := by
      simp only [mean, condition_weight, SymmetricKernel.restrict_apply, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      calc
        μ.mass s ^ 2 * (μ.weight x.val / μ.mass s * (μ.weight y.val / μ.mass s) *
            K x.val y.val) =
            (μ.mass s / μ.mass s) ^ 2 *
              (μ.weight x.val * μ.weight y.val * K x.val y.val) := by ring
        _ = μ.weight x.val * μ.weight y.val * K x.val y.val := by
          rw [div_self (ne_of_gt hs)]
          ring
    _ = ∑ x ∈ s, ∑ y ∈ s, μ.weight x * μ.weight y * K x y := by
      rw [Finset.sum_coe_sort s
        (fun x : Ω => ∑ y : s, μ.weight x * μ.weight y.val * K x y.val)]
      apply Finset.sum_congr rfl
      intro x _
      exact Finset.sum_coe_sort s (fun y : Ω => μ.weight x * μ.weight y * K x y)
    _ = μ.blockMass K c i i := (μ.blockMass_diagonal K c i).symm

/-- A positive total edge mass yields a positive internal cell retaining at
least the square-of-cell-count fraction. No cell-mass positivity is assumed. -/
theorem exists_positive_block [Fintype T] (μ : FiniteProbability Ω)
    (K : SymmetricKernel Ω) (c : Ω → T) (hK : μ.IsPSD K) (hq : 0 < μ.mean K) :
    ∃ i, 0 < μ.blockMass K c i i ∧
      μ.mean K / (Fintype.card T : ℝ) ^ 2 ≤ μ.blockMass K c i i := by
  have htotal : 0 < ∑ i, ∑ j, μ.blockMass K c i j := by
    rwa [μ.sum_blockMass K c]
  simpa only [μ.sum_blockMass K c] using
    exists_positive_diagonal_mass (μ.blockMass_posSemidef K c hK) htotal

end FiniteProbability


end KNRSKernels
end KNRSMod48

-- Module 49: Support.Kernels.IsolatedVertices
section KNRSMod49
/-!
# Removing isolated vertices

Restricting to any vertex set containing the graph support preserves the
finite weighted kernel density. All probability weights, including zero,
and all finite simple graphs, including the empty graph, are allowed.
-/

open scoped BigOperators Classical

namespace KNRSKernels

variable {V Ω : Type*}

namespace FiniteProbability

variable [Fintype V] [Fintype Ω]

/-- Product mass splits over a vertex subset and its complement. -/
theorem assignmentMass_subtype_mul_compl (μ : FiniteProbability Ω)
    (s : Set V) (x : V → Ω) :
    μ.assignmentMass (fun v : s => x v.val) *
      μ.assignmentMass (fun v : (sᶜ : Set V) => x v.val) = μ.assignmentMass x :=
  Fintype.prod_subtype_mul_prod_subtype (· ∈ s) (fun v => μ.weight (x v))

/-- Summing coordinates outside a specified vertex subset contributes mass one. -/
theorem sum_assignmentMass_restrict (μ : FiniteProbability Ω)
    (s : Set V) (f : (s → Ω) → ℝ) :
    (∑ x : V → Ω, μ.assignmentMass x * f (fun v : s => x v.val)) =
      ∑ y : s → Ω, μ.assignmentMass y * f y := by
  classical
  calc
    (∑ x : V → Ω, μ.assignmentMass x * f (fun v : s => x v.val)) =
        ∑ p : (s → Ω) × ((sᶜ : Set V) → Ω),
          (μ.assignmentMass p.1 * f p.1) * μ.assignmentMass p.2 := by
      apply Fintype.sum_equiv (Equiv.piEquivPiSubtypeProd (· ∈ s) (fun _ => Ω))
      intro x
      change μ.assignmentMass x * f (fun v : s => x v.val) =
        (μ.assignmentMass (fun v : s => x v.val) * f (fun v : s => x v.val)) *
          μ.assignmentMass (fun v : (sᶜ : Set V) => x v.val)
      rw [← μ.assignmentMass_subtype_mul_compl s x]
      ring
    _ = _ := by
      rw [Fintype.sum_prod_type]
      have hsum : (∑ y : (sᶜ : Set V) → Ω, μ.assignmentMass y) = 1 := by
        convert! (μ.sum_assignmentMass (V := (sᶜ : Set V))) using 1
        apply Finset.sum_congr (by ext y; simp)
        intro y _
        rfl
      simp only [← Finset.mul_sum, hsum, mul_one]

end FiniteProbability

/-- The edge product is unchanged by restricting assignments to a set containing the support. -/
theorem edgeProduct_induce_of_support_subset [Fintype V]
    (H : SimpleGraph V) {s : Set V} (hs : H.support ⊆ s)
    (K : SymmetricKernel Ω) (x : V → Ω) :
    (∏ e ∈ (H.induce s).edgeFinset, K.edgeValue (fun v : s => x v.val) e) =
      ∏ e ∈ H.edgeFinset, K.edgeValue x e := by
  classical
  rw [← SimpleGraph.map_edgeFinset_induce_of_support_subset hs, Finset.prod_map]
  apply Finset.prod_congr rfl
  intro e _
  induction e using Sym2.inductionOn with
  | hf u v => rfl

/-- Removing any isolated vertices leaves the finite kernel density unchanged. -/
theorem finiteDensity_induce_of_support_subset [Fintype V] [Fintype Ω]
    (H : SimpleGraph V) {s : Set V} (hs : H.support ⊆ s)
    (μ : FiniteProbability Ω) (K : SymmetricKernel Ω) :
    finiteDensity (H.induce s) μ K = finiteDensity H μ K := by
  classical
  calc
    finiteDensity (H.induce s) μ K =
        ∑ x : V → Ω, μ.assignmentMass x *
          ∏ e ∈ (H.induce s).edgeFinset, K.edgeValue (fun v : s => x v.val) e := by
      unfold finiteDensity
      calc
        _ = ∑ y : s → Ω, μ.assignmentMass y *
            ∏ e ∈ (H.induce s).edgeFinset, K.edgeValue y e := by
          apply Finset.sum_congr (by ext y; simp)
          intro y _
          rfl
        _ = _ :=
          (μ.sum_assignmentMass_restrict s
            (fun y => ∏ e ∈ (H.induce s).edgeFinset, K.edgeValue y e)).symm
    _ = finiteDensity H μ K := by
      unfold finiteDensity
      apply Finset.sum_congr rfl
      intro x _
      rw [edgeProduct_induce_of_support_subset H hs K x]

/-- Deleting all isolated vertices preserves finite kernel density, including for an empty graph. -/
theorem finiteDensity_induce_support [Fintype V] [Fintype Ω]
    (H : SimpleGraph V) (μ : FiniteProbability Ω) (K : SymmetricKernel Ω) :
    finiteDensity (H.induce H.support) μ K = finiteDensity H μ K := by
  refine Eq.trans ?_ (finiteDensity_induce_of_support_subset H Set.Subset.rfl μ K)
  exact congrArg (fun i : Fintype H.support =>
    @finiteDensity Ω H.support _ i (H.induce H.support) μ K) (Subsingleton.elim _ _)

/-- Restricting to a vertex set containing the support preserves the number of edges. -/
theorem ncard_edges_induce_of_support_subset [Finite V]
    (H : SimpleGraph V) {s : Set V} (hs : H.support ⊆ s) :
    (H.induce s).edgeSet.ncard = H.edgeSet.ncard := by
  classical
  letI := Fintype.ofFinite V
  simpa only [SimpleGraph.edgeFinset, Set.ncard_eq_toFinset_card'] using
    (SimpleGraph.card_edgeFinset_induce_of_support_subset hs)

/-- Deleting all isolated vertices preserves the number of edges. -/
theorem ncard_edges_induce_support [Finite V] (H : SimpleGraph V) :
    (H.induce H.support).edgeSet.ncard = H.edgeSet.ncard :=
  ncard_edges_induce_of_support_subset H Set.Subset.rfl

/-- Each vertex in the graph support accounts for at least one in the degree sum. -/
theorem ncard_support_le_twice_ncard_edges [Finite V] (H : SimpleGraph V) :
    H.support.ncard ≤ 2 * H.edgeSet.ncard := by
  classical
  letI := Fintype.ofFinite V
  calc
    H.support.ncard = ∑ _v ∈ H.support.toFinset, 1 := by
      simp only [Finset.sum_const, smul_eq_mul, mul_one, Set.ncard_eq_toFinset_card']
    _ ≤ ∑ v ∈ H.support.toFinset, H.degree v := by
      apply Finset.sum_le_sum
      intro v hv
      exact (H.degree_pos_iff_mem_support v).mpr (Set.mem_toFinset.mp hv)
    _ = 2 * H.edgeFinset.card := H.sum_degrees_support_eq_twice_card_edges
    _ = 2 * H.edgeSet.ncard := by
      rw [Set.ncard_eq_toFinset_card']
      rfl

/-- The induced graph on the support has at most twice as many vertices as the original has edges. -/
theorem card_vertices_induce_support_le [Fintype V] (H : SimpleGraph V) :
    Fintype.card H.support ≤ 2 * H.edgeSet.ncard := by
  rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  exact ncard_support_le_twice_ncard_edges H

end KNRSKernels
end KNRSMod49

-- Module 50: Support.Kernels.FiniteTestingEquivalence
section KNRSMod50
/-!
# The finite-space testing equivalence

Uniform transitive
Markov tests imply every finite weighted PSD test. Passing to arbitrary
probability spaces and identifying graphon regular-KNRS remain separate.
-/

open scoped BigOperators Classical

namespace KNRSKernels

universe u v

variable {V : Type v} [Fintype V]

theorem FiniteTransitiveTesting.psd_of_card_le_twice_edges {H : SimpleGraph V}
    (hH : FiniteTransitiveTesting.{u} H)
    (hvertices : Fintype.card V ≤ 2 * H.edgeSet.ncard) :
    FinitePSDTesting.{u} H := by
  classical
  intro Ω _ μ K hnonneg hpsd
  have hq : 0 ≤ μ.mean K := μ.mean_nonneg K hnonneg
  by_cases hm : H.edgeSet.ncard = 0
  · have hbot : H = ⊥ := SimpleGraph.edgeSet_eq_empty.mp
      ((Set.ncard_eq_zero (Set.toFinite _)).mp hm)
    simp [hbot]
  by_cases hzero : μ.mean K = 0
  · simpa only [hzero, zero_pow hm] using finiteDensity_nonneg H μ K hnonneg
  have hqpos : 0 < μ.mean K := lt_of_le_of_ne hq (Ne.symm hzero)
  apply le_of_pow_le_polynomial_mul_pow (finiteDensity_nonneg H μ K hnonneg)
    (2 * Fintype.card Ω * H.edgeSet.ncard)
  intro r _hr
  letI : DecidableEq (Fin r) := fun a b => Classical.propDecidable (a = b)
  let μr := μ.power (Fin r)
  let L := K.power (Fin r)
  let T := Ω → Fin (Fintype.card (Fin r) + 1)
  letI : DecidableEq T := fun a b => Classical.propDecidable (a = b)
  let c : (Fin r → Ω) → T := CoordinateTypes.profile
  have hL : μr.IsPSD L := μ.isPSD_power K (Fin r) hpsd
  have hLnonneg : ∀ x y, 0 ≤ L x y := K.power_nonneg (Fin r) hnonneg
  have hLmean : μr.mean L = μ.mean K ^ r := by
    simp only [μr, L, FiniteProbability.mean_power, Fintype.card_fin]
  obtain ⟨i, hEi, hmass⟩ := μr.exists_positive_block L c hL
    (hLmean.symm ▸ pow_pos hqpos r)
  let s := CoordinateTypes.typeClass i
  have hcell : s = Finset.univ.filter (fun x => c x = i) := by
    ext x
    simp [s, CoordinateTypes.typeClass, c]
  have hs' := μr.mass_pos_of_blockMass_pos L c i hEi
  have hs : 0 < μr.mass s := by simpa only [← hcell] using hs'
  letI : Nonempty s := μr.nonempty_of_mass_pos s hs
  let ν := μr.condition s hs
  let R := L.restrict s
  have huniform : ν = FiniteProbability.uniform :=
    CoordinateTypes.condition_typeClass_eq_uniform μ i hs
  have hRpsd : ν.IsPSD R := μr.isPSD_condition L hL s hs
  have hRnonneg : ∀ x y, 0 ≤ R x y := L.restrict_nonneg s hLnonneg
  have hRtest : ν.mean R ^ H.edgeSet.ncard ≤ finiteDensity H ν R := by
    rw [huniform] at hRpsd ⊢
    exact hH.mean_lower_bound R hRnonneg hRpsd (CoordinateTypes.typeClass_isTransitive K i)
  have hdiag : μr.mass s ^ 2 * ν.mean R = μr.blockMass L c i i := by
    change μr.mass s ^ 2 * (μr.condition s hs).mean (L.restrict s) = _
    rw [μr.condition_mean L s hs, hcell]
    exact (μr.blockMass_diagonal L c i).symm
  have hretained : μr.blockMass L c i i ^ H.edgeSet.ncard ≤ finiteDensity H μr L := by
    rw [← hdiag]
    exact (type_mass_power_bound (μr.mass_nonneg s) (μr.mass_le_one s)
      (ν.mean_nonneg R hRnonneg) hvertices hRtest).trans
        (finiteDensity_condition_le H μr L hLnonneg s hs)
  have hT : Fintype.card T = (r + 1) ^ Fintype.card Ω := by
    simp [T]
  have hTpos : 0 < (Fintype.card T : ℝ) ^ 2 := by
    rw [hT]
    positivity
  have hmass' : μ.mean K ^ r ≤
      (Fintype.card T : ℝ) ^ 2 * μr.blockMass L c i i := by
    rw [hLmean] at hmass
    simpa only [mul_comm] using (div_le_iff₀ hTpos).1 hmass
  calc
    (μ.mean K ^ H.edgeSet.ncard) ^ r = (μ.mean K ^ r) ^ H.edgeSet.ncard := by
      rw [← pow_mul, ← pow_mul, Nat.mul_comm]
    _ ≤ ((Fintype.card T : ℝ) ^ 2 * μr.blockMass L c i i) ^ H.edgeSet.ncard :=
      pow_le_pow_left₀ (pow_nonneg hq r) hmass' _
    _ = (Fintype.card T : ℝ) ^ (2 * H.edgeSet.ncard) *
        μr.blockMass L c i i ^ H.edgeSet.ncard := by rw [mul_pow, ← pow_mul]
    _ ≤ (Fintype.card T : ℝ) ^ (2 * H.edgeSet.ncard) * finiteDensity H μr L :=
      mul_le_mul_of_nonneg_left hretained (by positivity)
    _ = ((r : ℝ) + 1) ^ (2 * Fintype.card Ω * H.edgeSet.ncard) *
        finiteDensity H μ K ^ r := by
      simp only [hT, Nat.cast_pow, Nat.cast_add, Nat.cast_one, μr, L,
        finiteDensity_power, Fintype.card_fin, ← pow_mul]
      congr 2
      ring

/-- Finite uniform transitive Markov kernels suffice for all finite weighted
PSD kernels. Isolated vertices are removed only within this proof and restored
by exact density and edge-count identities. -/
theorem FiniteTransitiveTesting.psd {H : SimpleGraph V}
    (hH : FiniteTransitiveTesting.{u} H) : FinitePSDTesting.{u} H := by
  classical
  have hs : FiniteTransitiveTesting.{u} (H.induce H.support) := by
    intro Ω _ _ K hnonneg hpsd hmarkov htrans
    rw [finiteDensity_induce_support]
    exact hH Ω K hnonneg hpsd hmarkov htrans
  have hcard : Fintype.card H.support ≤ 2 * (H.induce H.support).edgeSet.ncard := by
    rw [ncard_edges_induce_support]
    exact card_vertices_induce_support_le H
  intro Ω _ μ K hnonneg hpsd
  have h := hs.psd_of_card_le_twice_edges hcard Ω μ K hnonneg hpsd
  simpa only [ncard_edges_induce_support, finiteDensity_induce_support] using h

end KNRSKernels
end KNRSMod50

-- Module 51: Projects.HG.KNRS.KernelWitness
section KNRSMod51
/-! # From a strict finite Markov deficit to a regular locally dense graphon

The finite testing lemma lets us pass to uniform
weights. We keep a factor of two of spare range for the finite transfer.
-/

namespace HG.KNRS
open KNRSKernels MeasureTheory
open scoped Classical ENNReal Topology
noncomputable section

variable {V Ω : Type} [Fintype V] [Fintype Ω] {H : SimpleGraph V}

structure Deficit (H : SimpleGraph V) (μ : FiniteProbability Ω) (K : SymmetricKernel Ω) :
    Prop where
  nonneg : ∀ x y, 0 ≤ K x y
  psd : μ.IsPSD K
  markov : μ.IsMarkov K
  strict : finiteDensity H μ K < 1

def StrictKernel (H : SimpleGraph V) : Prop :=
  ∃ (Ω : Type) (_ : Fintype Ω) (μ : FiniteProbability Ω) (K : SymmetricKernel Ω),
    Deficit H μ K

theorem StrictKernel.uniform (h : StrictKernel H) :
    ∃ (Ω : Type) (_ : Fintype Ω) (_ : Nonempty Ω) (K : SymmetricKernel Ω),
      Deficit H FiniteProbability.uniform K := by
  obtain ⟨Ω,fi,μ,K,hK⟩ := h
  by_contra hf
  have ht : FiniteTransitiveTesting.{0} H := by
    intro T ft nt L hn hs hm _
    exact le_of_not_gt fun hl => hf ⟨T,ft,nt,L,hn,hs,hm,hl⟩
  exact hK.strict.not_ge (ht.psd.markov Ω μ K hK.nonneg hK.psd hK.markov)

def GraphonDeficit (H : SimpleGraph V) (p : ℝ) : Prop :=
  ∃ W : SymmetricKernel unitInterval, IsGraphon W ∧ KernelRegular volume W p ∧
    LocallyDense volume W p ∧ kernelDensity H volume W < p ^ H.edgeSet.ncard

def Spare (K : SymmetricKernel Ω) (p : ℝ) : Prop :=
  p ∈ Set.Ioo (0:ℝ) 1 ∧ ∀ x y, 2 * p * K x y ≤ 1

variable {μ : FiniteProbability Ω} {K : SymmetricKernel Ω} {p : ℝ}

theorem Deficit.spare (h : Deficit H μ K) : ∃ p, Spare K p := by
  let t := ∑ x, ∑ y, K x y
  have ht : 0 ≤ t := Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => h.nonneg x y
  have hd : 0 < 2 * (1+t) := by linarith
  refine ⟨1 / (2 * (1+t)), ⟨one_div_pos.mpr hd,(div_lt_iff₀ hd).mpr (by linarith)⟩,?_⟩
  intro x y
  have hx : K x y ≤ t :=
    (Finset.single_le_sum (fun i _ => h.nonneg x i) (Finset.mem_univ y)).trans
      (Finset.single_le_sum (fun j _ => Finset.sum_nonneg (fun i _ => h.nonneg j i))
        (Finset.mem_univ x))
  rw [← mul_div_assoc, div_mul_eq_mul_div, div_le_iff₀ hd]
  linarith

theorem Deficit.graphon (h : Deficit H μ K) (hp : Spare K p) : GraphonDeficit H p := by
  letI : MeasurableSpace Ω := ⊤
  obtain ⟨f, hf⟩ := exists_measurePreserving_from_unitInterval μ
  let L := K.pullback f
  have hL : AdmissibleKernel volume L :=
    admissibleKernel_pullback_finite volume μ hf K h.nonneg h.psd
  have hM : KernelMarkov volume L := kernelMarkov_pullback_finite volume μ hf K h.markov
  let W := L.scale p
  have hW : IsGraphon W := by
    refine ⟨(memLp_kernel_scale volume L ∞ hL.bounded p).aestronglyMeasurable, ?_⟩
    filter_upwards with z
    change p * K (f z.1) (f z.2) ∈ Set.Icc (0:ℝ) 1
    exact ⟨mul_nonneg hp.1.1.le (h.nonneg _ _), by linarith [hp.2 (f z.1) (f z.2)]⟩
  refine ⟨W,hW,?_,?_,?_⟩
  · simpa only [mul_one] using (show KernelRegular volume L 1 from hM).scale p
  · apply LocallyDense_of_kernelPSD_subConst volume W p hW.bounded
    have heq : W.subConst p = L.centered.scale p := by
      dsimp only [W]
      cases L
      unfold SymmetricKernel.scale SymmetricKernel.subConst SymmetricKernel.centered
      congr 1
      funext x y
      ring
    rw [heq]
    exact kernelPSD_scale volume L.centered
      (kernelPSD_centered volume L hL.bounded hL.psd hM) p hp.1.1.le
  · have hd : kernelDensity H volume L = finiteDensity H μ K :=
      kernelDensity_pullback_finite H volume μ hf K
    rw [show W = L.scale p from rfl, kernelDensity_scale, hd]
    exact mul_lt_of_lt_one_right (pow_pos hp.1.1 _) h.strict

/-- The density target and deficit are fixed first. The small increase in
the sampling probability may then depend on the requested regularity. -/
theorem Deficit.slack (h : Deficit H μ K) (hp : Spare K p) :
    ∃ ε ∈ Set.Ioo (0:ℝ) 1, ∀ δ : ℝ, 0 < δ → ∃ q : ℝ,
      p < q ∧ q ≤ p + δ/2 ∧ q ≤ 2*p ∧ finiteDensity H μ (K.scale q) < p^H.edgeSet.ncard - ε := by
  let m := H.edgeSet.ncard
  let a := finiteDensity H μ K
  have ha : 0 ≤ a := finiteDensity_nonneg H μ K h.nonneg
  have hlt : p^m * a < p^m := mul_lt_of_lt_one_right (pow_pos hp.1.1 _) h.strict
  have hu : p^m ≤ 1 := pow_le_one₀ hp.1.1.le hp.1.2.le
  let ε := (p^m - p^m*a)/2
  have hε : ε ∈ Set.Ioo (0:ℝ) 1 := by
    dsimp [ε]
    constructor <;> linarith [mul_nonneg (pow_pos hp.1.1 m).le ha]
  refine ⟨ε,hε,?_⟩
  intro δ hδ
  have hc : Continuous (fun q : ℝ => q^m*a) := by fun_prop
  have he : ∀ᶠ q in 𝓝[>] p, q^m*a < p^m - ε :=
    (hc.continuousWithinAt (s := Set.Ioi p) (x := p)).eventually
      (gt_mem_nhds (show p^m*a < p^m - ε by dsimp [ε]; linarith))
  have h₁ : ∀ᶠ q in 𝓝[>] p, p < q := self_mem_nhdsWithin
  have h₂ : ∀ᶠ q in 𝓝[>] p, q < p+δ/2 :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by linarith))
  have h₃ : ∀ᶠ q in 𝓝[>] p, q < 2*p :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by linarith [hp.1.1]))
  obtain ⟨q,hq,hq₁,hq₂,hq₃⟩ := (he.and (h₁.and (h₂.and h₃))).exists
  refine ⟨q,hq₁,hq₂.le,hq₃.le,?_⟩
  rw [finiteDensity_scale]
  exact hq

end
end HG.KNRS
end KNRSMod51

-- Module 52: Projects.HG.KNRS.CompletelyPositive
section KNRSMod52
/-! # The two probability spaces for the completely positive factorization

The two sides may have different sizes and different probability weights.
All rows and columns are normalized, even at states with zero weight.
-/

namespace HG.KNRS
open Finset KNRSKernels
noncomputable section

variable {X Y I J V : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J] [Fintype V]

structure BiMarkov (μ : FiniteProbability X) (ν : FiniteProbability Y)
    (B : X → Y → ℝ) : Prop where
  nonneg : ∀ x y, 0 ≤ B x y
  row : ∀ x, ∑ y, ν.weight y * B x y = 1
  col : ∀ y, ∑ x, μ.weight x * B x y = 1

def gram (ν : FiniteProbability Y) (B : X → Y → ℝ) : SymmetricKernel X where
  val x y := ∑ z, ν.weight z * (B x z * B y z)
  symm x y := sum_congr rfl fun z _ => by rw [mul_comm (B x z)]

variable {μ : FiniteProbability X} {ν : FiniteProbability Y} {B : X → Y → ℝ}

theorem BiMarkov.nonneg_gram (h : BiMarkov μ ν B) (x y : X) : 0 ≤ gram ν B x y :=
  sum_nonneg fun z _ => mul_nonneg (ν.nonneg z) (mul_nonneg (h.nonneg x z) (h.nonneg y z))

theorem BiMarkov.markov_gram (h : BiMarkov μ ν B) : μ.IsMarkov (gram ν B) := by
  intro x _
  simp only [gram, mul_sum]
  rw [sum_comm]
  refine Eq.trans ?_ (h.row x)
  apply sum_congr rfl
  intro z _
  calc
    _ = ν.weight z * B x z * ∑ y, μ.weight y * B y z := by
      rw [mul_sum]
      exact sum_congr rfl fun y _ => by ring
    _ = _ := by rw [h.col, mul_one]

theorem gram_energy (μ : FiniteProbability X) (ν : FiniteProbability Y)
    (B : X → Y → ℝ) (f : X → ℝ) :
    μ.bilinear (gram ν B) f f = ∑ z, ν.weight z * (∑ x, μ.weight x * f x * B x z)^2 := by
  simp only [FiniteProbability.bilinear, gram, sq, sum_mul, mul_sum]
  rw [sum_comm]
  conv_lhs =>
    enter [2,y]
    rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro z _
  apply sum_congr rfl
  intro y _
  apply sum_congr rfl
  intro x _
  ring

theorem gram_psd (μ : FiniteProbability X) (ν : FiniteProbability Y) (B : X → Y → ℝ) :
    μ.IsPSD (gram ν B) := by
  apply (μ.isPSD_iff_bilinear_nonneg _).mpr
  intro f
  rw [gram_energy]
  exact sum_nonneg fun z _ => mul_nonneg (ν.nonneg z) (sq_nonneg _)

theorem BiMarkov.strict {H : SimpleGraph V} (h : BiMarkov μ ν B)
    (hl : finiteDensity H μ (gram ν B) < 1) : StrictKernel H :=
  ⟨X,inferInstance,μ,gram ν B,h.nonneg_gram,gram_psd _ _ _,h.markov_gram,hl⟩

def dilute (r : ℝ) (B : X → Y → ℝ) (x : X) (y : Y) := 1 + r*(B x y - 1)

theorem BiMarkov.dilution {r : ℝ} (h : BiMarkov μ ν B) (hr : r ∈ Set.Icc (0:ℝ) 1) :
    BiMarkov μ ν (dilute r B) := by
  constructor
  · intro x y
    unfold HG.KNRS.dilute
    linarith [hr.2,mul_nonneg hr.1 (h.nonneg x y)]
  · intro x
    have he (y : Y) : ν.weight y * HG.KNRS.dilute r B x y =
        ν.weight y + r*(ν.weight y * B x y - ν.weight y) := by
      unfold HG.KNRS.dilute
      ring
    simp only [he,sum_add_distrib,← mul_sum,sum_sub_distrib,ν.total,h.row]
    ring
  · intro y
    have he (x : X) : μ.weight x * HG.KNRS.dilute r B x y =
        μ.weight x + r*(μ.weight x * B x y - μ.weight x) := by
      unfold HG.KNRS.dilute
      ring
    simp only [he,sum_add_distrib,← mul_sum,sum_sub_distrib,μ.total,h.col]
    ring

def block (B : I → J → X → Y → ℝ) (u : I × X) (v : J × Y) :=
  B u.1 v.1 u.2 v.2

theorem BiMarkov.blocks (π : FiniteProbability I) (ρ : FiniteProbability J)
    {B : I → J → X → Y → ℝ} (h : ∀ i j, BiMarkov μ ν (B i j)) :
    BiMarkov (π.prod μ) (ρ.prod ν) (block B) := by
  constructor
  · exact fun u v => (h _ _).nonneg u.2 v.2
  · intro u
    rw [Fintype.sum_prod_type]
    simp only [block,FiniteProbability.prod_weight,mul_assoc,← mul_sum]
    simpa only [fun j => (h u.1 j).row u.2,mul_one] using
      (show ∑ j, ρ.weight j * 1 = 1 by simp [ρ.total])
  · intro v
    rw [Fintype.sum_prod_type]
    simp only [block,FiniteProbability.prod_weight,mul_assoc,← mul_sum]
    simpa only [fun i => (h i v.1).col v.2,mul_one] using
      (show ∑ i, π.weight i * 1 = 1 by simp [π.total])

def overlap (ν : FiniteProbability Y) (B C : X → Y → ℝ) (x y : X) :=
  ∑ z, ν.weight z * (B x z * C y z)

theorem BiMarkov.overlap_dilute {C : X → Y → ℝ} (h : BiMarkov μ ν B)
    (k : BiMarkov μ ν C) (r s : ℝ) (x y : X) :
    overlap ν (dilute r B) (dilute s C) x y =
      1 + r*s*(overlap ν B C x y - 1) := by
  have he (z : Y) : ν.weight z * (HG.KNRS.dilute r B x z * HG.KNRS.dilute s C y z) =
      ν.weight z + r * (ν.weight z * B x z - ν.weight z) +
      s * (ν.weight z * C y z - ν.weight z) + r*s*(ν.weight z*(B x z*C y z) -
        ν.weight z*B x z - ν.weight z*C y z + ν.weight z) := by
    unfold HG.KNRS.dilute
    ring
  simp only [overlap, he, sum_add_distrib, ← mul_sum, sum_sub_distrib,ν.total,h.row,k.row]
  ring

omit [Fintype X] [Fintype I] in
theorem gram_block (ρ : FiniteProbability J) (ν : FiniteProbability Y)
    (B : I → J → X → Y → ℝ) (u v : I × X) :
    gram (ρ.prod ν) (block B) u v =
      ∑ j, ρ.weight j * overlap ν (B u.1 j) (B v.1 j) u.2 v.2 := by
  simp only [gram, Fintype.sum_prod_type, block, FiniteProbability.prod_weight, overlap,
    mul_sum,mul_assoc]

end
end HG.KNRS
end KNRSMod52

-- Module 53: Projects.HG.KNRS.HalfKernels
section KNRSMod53
/-! # Independent matrix coordinates and mixtures of half-kernels -/

namespace HG.KNRS.Tetra
open Finset
open KNRSKernels
open scoped Classical
noncomputable section

variable {X I : Type} [Fintype X] [Fintype I]

structure Half (X : Type) [Fintype X] where
  μ : FiniteProbability X
  k : Setting → X → X → ℝ
  off : ∀ x y, k none x y = 1
  normalized : ∀ σ, BiMarkov μ μ (k σ)

def mix (w : I → ℝ) (K : I → X → X → ℝ) (x y : X) := ∑ i, w i * K i x y

theorem mix_normalized {μ : FiniteProbability X} {K : I → X → X → ℝ}
    {w : I → ℝ} (h0 : ∀ i, 0 ≤ w i) (h1 : ∑ i, w i = 1)
    (hk : ∀ i, BiMarkov μ μ (K i)) : BiMarkov μ μ (mix w K) := by
  constructor
  · exact fun x y => sum_nonneg fun i _ => mul_nonneg (h0 i) ((hk i).nonneg x y)
  · intro x
    simp only [mix,mul_sum]
    rw [sum_comm]
    refine Eq.trans ?_ h1
    apply sum_congr rfl
    intro i _
    simp_rw [mul_left_comm (μ.weight _) (w i),← mul_sum,(hk i).row,mul_one]
  · intro y
    simp only [mix,mul_sum]
    rw [sum_comm]
    refine Eq.trans ?_ h1
    apply sum_congr rfl
    intro i _
    simp_rw [mul_left_comm (μ.weight _) (w i),← mul_sum,(hk i).col,mul_one]

theorem mix_overlap (μ : FiniteProbability X) (K L : I → X → X → ℝ)
    (w v : I → ℝ) (x y : X) :
    overlap μ (mix w K) (mix v L) x y =
      ∑ i, ∑ j, w i * v j * overlap μ (K i) (L j) x y := by
  conv_rhs => rw [sum_comm]
  simp only [overlap,mix,sum_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro z _
  ring

variable (L : Half X)

def Half.coords : FiniteProbability (Link → X) where
  weight x := ∏ γ, L.μ.weight (x γ)
  nonneg _ := prod_nonneg fun _ _ => L.μ.nonneg _
  total := by
    rw [← Fintype.prod_sum]
    simp only [L.μ.total,prod_const_one]

@[simp] theorem Half.coords_weight (x : Link → X) :
    L.coords.weight x = ∏ γ, L.μ.weight (x γ) := rfl

def tensorHalf (e : Link) (d : Switch) (x y : Link → X) :=
  ∏ γ, L.k (channel e d γ) (x γ) (y γ)

theorem tensor_normalized (e : Link) (d : Switch) :
    BiMarkov L.coords L.coords (tensorHalf L e d) := by
  constructor
  · exact fun _ _ => prod_nonneg fun _ _ => (L.normalized _).nonneg _ _
  · intro x
    simp only [Half.coords_weight,tensorHalf,← prod_mul_distrib]
    rw [← Fintype.prod_sum (fun γ z => L.μ.weight z * L.k (channel e d γ) (x γ) z)]
    exact prod_eq_one fun γ _ => (L.normalized _).row (x γ)
  · intro y
    simp only [Half.coords_weight,tensorHalf,← prod_mul_distrib]
    rw [← Fintype.prod_sum (fun γ z => L.μ.weight z * L.k (channel e d γ) z (y γ))]
    exact prod_eq_one fun γ _ => (L.normalized _).col (y γ)

def Half.joint (α : Setting × Setting) := overlap L.μ (L.k α.1) (L.k α.2)

theorem tensor_overlap (e : Link) (d d' : Switch) (x y : Link → X) :
    overlap L.coords (tensorHalf L e d) (tensorHalf L e d') x y =
      ∏ γ, L.joint (channel e d γ,channel e d' γ) (x γ) (y γ) := by
  simp only [overlap,Half.coords_weight,tensorHalf,← prod_mul_distrib,Half.joint]
  rw [Fintype.prod_sum]

variable {F : Type} [Field F] [Fintype F] (P : Score) (ρ : ℝ)

def sideKernel (a : Atom F) (t : Tag F) := mix (halfWeight P ρ a t) (tensorHalf L (owner t))

omit [Fintype F] in
theorem side_normalized (hρ : 0 ≤ ρ) (a : Atom F) (t : Tag F) :
    BiMarkov L.coords L.coords (sideKernel L P ρ a t) :=
  mix_normalized (gate_nonneg _ _ (rate_range P hρ a t)) (gate_total ..) (tensor_normalized L _)

local instance tagNonempty : Nonempty (Tag F) := ⟨.inl ((0,0,0),0)⟩

def auxLaw (F : Type) [Field F] [Fintype F] := (FiniteProbability.uniform (Ω := Tag F)).prod
  L.coords

def mainLaw : FiniteProbability (Atom F × (Link → X)) :=
  (typeLaw P ρ).prod L.coords

def assembled (F : Type) [Field F] [Fintype F] :=
  gram (auxLaw L F) (block (sideKernel L P ρ))

theorem assembled_normalized (hρ : 0 ≤ ρ) :
    BiMarkov (mainLaw L P ρ (F := F)) (auxLaw L F) (block (sideKernel L P ρ)) :=
  BiMarkov.blocks _ _ (side_normalized L P ρ hρ)

theorem assembled_apply (a b : Atom F) (x y : Link → X) :
    assembled L P ρ F (a,x) (b,y) =
      ∑ u : ChoicePair F, edgeWeight P ρ a b u * ∏ γ, L.joint (word u γ) (x γ) (y γ) := by
  rw [assembled,auxLaw,gram_block]
  simp only [sideKernel,mix_overlap,tensor_overlap,FiniteProbability.uniform_weight,
    Fintype.sum_prod_type,edgeWeight,word,mul_sum,mul_assoc]

end
end HG.KNRS.Tetra
end KNRSMod53

-- Module 54: Projects.HG.KNRS.FourierTransition
section KNRSMod54
/-! # The random increment construction on the character group

Working on the dual of the frequency group avoids any choice of a basis
for a symmetric form. The Fourier transform here is the expectation of
evaluation at a frequency, with the positive sign in the exponent.
-/

namespace HG.KNRS.Tetra
open Finset
open KNRSKernels
open scoped Classical
noncomputable section
open FiniteProbability
variable {M : Type} [AddCommGroup M] [Fintype M]

abbrev Spatial (M : Type) [AddCommGroup M] := AddChar M ℂ
abbrev Law (M : Type) [AddCommGroup M] [Fintype M] := FiniteProbability (Spatial M)

def coef (μ : Law M) (m : M) := ∑ x, (μ.weight x : ℂ) * x m

theorem coef_uniform (m : M) : coef uniform m = if m = 0 then 1 else 0 := by
  simp only [coef,uniform_weight,AddChar.card_eq, ← mul_sum, AddChar.sum_apply_eq_ite,
    Complex.ofReal_inv,Complex.ofReal_natCast]
  split
  · exact inv_mul_cancel₀ (by exact_mod_cast Fintype.card_ne_zero)
  · exact mul_zero _

def transition (μ : Law M) (x y : Spatial M) := Fintype.card M * μ.weight (y-x)

theorem weighted_transition (μ : Law M) (x y : Spatial M) :
    uniform.weight y * transition μ x y = μ.weight (y-x) := by
  rw [transition,uniform_weight,AddChar.card_eq,← mul_assoc,
    inv_mul_cancel₀ (by exact_mod_cast Fintype.card_ne_zero : (Fintype.card M : ℝ) ≠ 0),one_mul]

theorem uniform_transition (x y : Spatial M) : transition uniform x y = 1 := by
  rw [transition,uniform_weight,AddChar.card_eq]
  exact mul_inv_cancel₀ (by exact_mod_cast Fintype.card_ne_zero)

theorem transition_normalized (μ : Law M) : BiMarkov uniform uniform (transition μ) := by
  constructor
  · exact fun x y => mul_nonneg (Nat.cast_nonneg _) (μ.nonneg _)
  · intro x
    simp_rw [weighted_transition]
    exact ((Equiv.subRight x).sum_comp μ.weight).trans μ.total
  · intro y
    have he (x : Spatial M) : uniform.weight x * transition μ x y = μ.weight (y-x) :=
      weighted_transition μ x y
    simp_rw [he]
    exact ((Equiv.subLeft y).sum_comp μ.weight).trans μ.total

theorem transition_eigen (μ : Law M) (y : Spatial M) (m : M) :
    ∑ z, (uniform.weight z : ℂ) * (transition μ y z : ℂ) * z m = coef μ m * y m := by
  simp only [← Complex.ofReal_mul,weighted_transition]
  rw [← Equiv.sum_comp (Equiv.addRight y) (fun z => (μ.weight (z-y) : ℂ) * z m)]
  simp only [Equiv.coe_addRight,add_sub_cancel_right,AddChar.add_apply,coef,sum_mul,mul_assoc]

theorem transition_fourier (μ : Law M) (x z : Spatial M) :
    (transition μ x z : ℂ) = ∑ m, coef μ m * (x m * z (-m)) := by
  simp only [coef,sum_mul]
  rw [sum_comm]
  have he (y : Spatial M) : (∑ m, (μ.weight y : ℂ) * y m * (x m * z (-m))) =
      (μ.weight y : ℂ) * (if y = z-x then (Fintype.card M : ℂ) else 0) := by
    have hi : (y+x-z = 0) ↔ y = z-x := by rw [sub_eq_zero,eq_sub_iff_add_eq]
    calc
      _ = (μ.weight y : ℂ) * ∑ m, (y+x-z) m := by
        simp only [mul_sum,AddChar.sub_apply,AddChar.add_apply,mul_assoc]
      _ = _ := by simp only [AddChar.sum_eq_ite,hi]
  simp_rw [he]
  simp [transition,mul_comm]

theorem overlap_fourier (μ ν : Law M) (x y : Spatial M) :
    (overlap uniform (transition μ) (transition ν) x y : ℂ) =
      ∑ m, coef μ m * coef ν (-m) * (x m * y (-m)) := by
  simp only [overlap,Complex.ofReal_sum,Complex.ofReal_mul]
  simp_rw [transition_fourier μ x, sum_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro m _
  calc
    _ = (coef μ m * x m) *
        ∑ z, (uniform.weight z : ℂ) * (transition ν y z : ℂ) * z (-m) := by
      rw [mul_sum]
      exact sum_congr rfl fun z _ => by ring
    _ = _ := by rw [transition_eigen]; ring

def walkLaw (μ : Bool → Law M) : Setting → Law M
  | none => uniform
  | some σ => μ σ

def walkHalf (μ : Bool → Law M) : Half (Spatial M) where
  μ := uniform
  k σ := transition (walkLaw μ σ)
  off := uniform_transition
  normalized _ := transition_normalized _

end
end HG.KNRS.Tetra
end KNRSMod54

-- Module 55: Projects.HG.KNRS.SymmetricSpace
section KNRSMod55
/-! # The frequency space of symmetric bilinear forms -/

namespace HG.KNRS.Tetra
open Finset
open KNRSKernels
open scoped Classical
noncomputable section
open Module LinearMap
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

def symmetricSpace (K V : Type) [Field K] [AddCommGroup V] [Module K V] :
    AddSubgroup (LinearMap.BilinForm K V) where
  carrier := {B | LinearMap.IsSymm B}
  zero_mem' := LinearMap.isSymm_zero; add_mem' := fun h g => LinearMap.IsSymm.add h g
  neg_mem' := by
    intro B h
    change LinearMap.IsSymm B at h
    refine ⟨fun x y => ?_⟩
    change - (B x y) = - (B y x)
    exact congrArg Neg.neg (show B x y = B y x from h.eq x y)

abbrev Sym (K V : Type) [Field K] [AddCommGroup V] [Module K V] :=
  ↥(symmetricSpace K V)

theorem symmetric (B : Sym K V) : LinearMap.IsSymm B.val := B.property

instance instSymFintype [Fintype V] [Fintype K] : Fintype (Sym K V) :=
  Fintype.ofInjective (fun B : Sym K V => fun x y => B.val x y) (by
    intro A B he
    exact Subtype.ext (LinearMap.ext fun x => LinearMap.ext fun y =>
      congrFun (congrFun he x) y))

def rk (B : Sym K V) := finrank K (LinearMap.range B.val)

@[simp] theorem rk_neg (B : Sym K V) : rk (-B) = rk B := by
  change finrank K (LinearMap.range (-B.val)) = _
  rw [LinearMap.range_neg]
  rfl

theorem rk_nullity [FiniteDimensional K V] (B : Sym K V) :
    rk B + finrank K (LinearMap.ker B.val) = finrank K V :=
  B.val.finrank_range_add_finrank_ker

@[simp] theorem rk_zero_iff [FiniteDimensional K V] (B : Sym K V) :
    rk B = 0 ↔ B = 0 := by
  rw [rk, Submodule.finrank_eq_zero, LinearMap.range_eq_bot]
  exact ⟨fun h => Subtype.ext h, fun h => by rw [h]; rfl⟩

variable {ι : Type} [Fintype ι] {b : Basis ι K V} {B : Sym K V}

theorem diagonal_coord (hb : B.val.IsOrthoᵢ b) (x : V) (i : ι) :
    B.val x (b i) = b.equivFun x i * B.val (b i) (b i) := by
  conv => lhs; rw [← b.sum_equivFun x]
  rw [map_sum, LinearMap.sum_apply, sum_eq_single i]
  · rw [LinearMap.map_smul₂, smul_eq_mul]
  · intro j _ hj
    rw [LinearMap.map_smul₂, show B.val (b j) (b i) = 0 from hb hj, smul_zero]
  · simp

theorem diagonal_form (hb : B.val.IsOrthoᵢ b) (x : V) :
    B.val x x = ∑ i, B.val (b i) (b i) * (b.equivFun x i)^2 := by
  calc
    _ = B.val x (∑ i, b.equivFun x i • b i) := by rw [b.sum_equivFun]
    _ = _ := by
      rw [map_sum]
      apply sum_congr rfl
      intro i _
      rw [map_smul, diagonal_coord hb, smul_eq_mul]
      ring

theorem diagonal_ker (hb : B.val.IsOrthoᵢ b) (x : V) :
    x ∈ LinearMap.ker B.val ↔ ∀ i, b.equivFun x i * B.val (b i) (b i) = 0 := by
  simp_rw [← diagonal_coord hb, LinearMap.mem_ker]
  exact ⟨fun h i => by rw [h]; rfl, fun h => b.ext h⟩

end
end HG.KNRS.Tetra
end KNRSMod55

-- Module 56: Projects.HG.KNRS.SymmetricCoordinates
section KNRSMod56
/-! # Independent coefficients of a symmetric form -/

namespace HG.KNRS.Tetra
open Finset
open KNRSKernels
open scoped Classical
noncomputable section
open Module LinearMap
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

def tri (n : ℕ) := (n+1).choose 2

theorem twice_tri (n : ℕ) : 2 * tri n = n * (n+1) := by
  rw [tri,Nat.choose_two_right,Nat.add_sub_cancel,mul_comm (n+1)]
  have he := Nat.even_mul_succ_self n
  exact Nat.mul_div_cancel' he.two_dvd

theorem sym_ext {A B : Sym K V} (h : ∀ x y, A.val x y = B.val x y) : A = B :=
  Subtype.ext (LinearMap.ext fun x => LinearMap.ext (h x))

variable {ι : Type} [Fintype ι] (b : Basis ι K V)

def formCoordinates (A : Sym K V) : Sym2 ι → K :=
  Sym2.lift ⟨fun i j => A.val (b i) (b j), fun i j => (symmetric A).eq (b i) (b j)⟩

omit [Fintype ι] in
theorem coordinates_value (A : Sym K V) (i j : ι) :
    formCoordinates b A s(i,j) = A.val (b i) (b j) := rfl

def unpack (f : Sym2 ι → K) : LinearMap.BilinForm K V :=
  Matrix.toBilin b (Matrix.of fun i j => f s(i,j))

theorem unpack_apply (f : Sym2 ι → K) (i j : ι) :
    unpack b f (b i) (b j) = f s(i,j) := by
  rw [unpack,← LinearMap.BilinForm.toMatrix_apply,LinearMap.BilinForm.toMatrix_toBilin]
  rfl

theorem unpack_symm (f : Sym2 ι → K) : (unpack b f).IsSymm := by
  have he : unpack b f = (unpack b f).flip := by
    apply b.ext
    intro i
    apply b.ext
    intro j
    change unpack b f (b i) (b j) = unpack b f (b j) (b i)
    rw [unpack_apply,unpack_apply,Sym2.eq_swap]
  exact ⟨fun x y => DFunLike.congr_fun (DFunLike.congr_fun he x) y⟩

def asSym (B : LinearMap.BilinForm K V) (h : B.IsSymm) : Sym K V :=
  ⟨B,⟨fun x y => h.eq x y⟩⟩

def symEquiv : Sym K V ≃ (Sym2 ι → K) where
  toFun := formCoordinates b
  invFun f := asSym (unpack b f) (unpack_symm b f)
  left_inv A := by
    refine Subtype.ext (b.ext fun i => b.ext fun j => ?_)
    exact unpack_apply b (formCoordinates b A) i j
  right_inv f := by
    funext e
    induction e using Sym2.ind with
    | _ i j => exact unpack_apply b f i j

theorem card_sym [Finite V] [Fintype K] :
    Nat.card (Sym K V) = (Fintype.card K)^tri (finrank K V) := by
  rw [Nat.card_congr (symEquiv (Module.finBasis K V)),Nat.card_fun,
    Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,Sym2.card,Fintype.card_fin,tri]

end
end HG.KNRS.Tetra
end KNRSMod56

-- Module 57: Projects.HG.KNRS.Pullback
section KNRSMod57
/-! # Symmetric forms on quotients and subspaces -/

namespace HG.KNRS.Tetra
open Finset
open KNRSKernels
open scoped Classical
noncomputable section
open Module LinearMap
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

variable {W : Type} [AddCommGroup W] [Module K W]

def pull (f : V →ₗ[K] W) : Sym K W →+ Sym K V where
  toFun B := asSym (B.val.compl₁₂ f f) ⟨fun x y => (symmetric B).eq (f x) (f y)⟩
  map_zero' := by apply sym_ext; intros; rfl
  map_add' := by intros; apply sym_ext; intros; rfl

@[simp] theorem pull_eval (f : V →ₗ[K] W) (B : Sym K W) (x y : V) :
    (pull f B).val x y = B.val (f x) (f y) := rfl

theorem swap (B : Sym K V) (x y : V) : B.val x y = B.val y x :=
  (symmetric B).eq x y

theorem pull_cancel {f : V →ₗ[K] W} {g : W →ₗ[K] V} (h : f.comp g = LinearMap.id)
    (B : Sym K W) : pull g (pull f B) = B := by
  have he (x : W) : f (g x) = x := DFunLike.congr_fun h x
  apply sym_ext
  intro x y
  simp only [pull_eval,he]

theorem pull_onto {f : V →ₗ[K] W} (hf : Function.Injective f) :
    Function.Surjective (pull f) := by
  obtain ⟨g,hg⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf)
  exact fun B => ⟨pull g B,pull_cancel hg B⟩

theorem pull_ker (f : V →ₗ[K] W) (B : Sym K W) :
    LinearMap.ker f ≤ LinearMap.ker (pull f B).val := by
  intro x hx
  rw [LinearMap.mem_ker] at hx ⊢
  ext y
  simp [hx]

theorem pull_recover {f : V →ₗ[K] W} {g : W →ₗ[K] V} (h : f.comp g = LinearMap.id)
    {B : Sym K V} (hb : LinearMap.ker f ≤ LinearMap.ker B.val) :
    pull f (pull g B) = B := by
  have he (x : V) : B.val (g (f x)) = B.val x := by
    have hh : g (f x) - x ∈ LinearMap.ker f := by
      rw [LinearMap.mem_ker,map_sub,sub_eq_zero]
      exact DFunLike.congr_fun h (f x)
    have hz := hb hh
    rwa [LinearMap.mem_ker,map_sub,sub_eq_zero] at hz
  apply sym_ext
  intro x y
  rw [pull_eval,pull_eval,he,swap B x,he,swap]

def supportedEquiv (A : Submodule K V) :
    Sym K (V ⧸ A) ≃ {B : Sym K V // A ≤ LinearMap.ker B.val} := by
  let h := A.mkQ.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr A.mkQ_surjective)
  let g := h.choose
  have hg : A.mkQ.comp g = LinearMap.id := h.choose_spec
  exact {
    toFun := fun B => ⟨pull A.mkQ B,by simpa only [Submodule.ker_mkQ] using pull_ker A.mkQ B⟩
    invFun := fun B => pull g B.val
    left_inv := pull_cancel hg
    right_inv := fun B => Subtype.ext (pull_recover hg (by rw [Submodule.ker_mkQ]; exact B.property)) }

theorem supported_count [Finite V] [Fintype K] (A : Submodule K V) :
    Nat.card {B : Sym K V // A ≤ LinearMap.ker B.val} =
      (Fintype.card K) ^ tri (finrank K V - finrank K A) := by
  letI : Finite (V ⧸ A) := Finite.of_surjective A.mkQ A.mkQ_surjective
  have he : finrank K (V ⧸ A) = finrank K V - finrank K A := by
    have := A.finrank_quotient_add_finrank
    omega
  rw [← Nat.card_congr (supportedEquiv A),card_sym,he]

end
end HG.KNRS.Tetra
end KNRSMod57

-- Module 58: Projects.HG.KNRS.Frames
section KNRSMod58
/-! # Packing ordered independent frames in a subspace interval -/

namespace HG.KNRS.Tetra
open Finset
open KNRSKernels
open scoped Classical
noncomputable section
open Module LinearMap
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

variable [Finite V] [Fintype K]

omit [Fintype K] in
theorem quotient_dim {A S : Submodule K V} (h : A ≤ S) :
    finrank K (S.map A.mkQ) + finrank K A = finrank K S := by
  have he := (A.mkQ.comp S.subtype).finrank_range_add_finrank_ker
  rw [LinearMap.range_comp,Submodule.range_subtype,LinearMap.ker_comp,Submodule.ker_mkQ,
    (Submodule.comapSubtypeEquivOfLe h).finrank_eq] at he
  exact he

abbrev Frame (K V : Type) [Field K] [AddCommGroup V] [Module K V] (k : ℕ) :=
  {s : Fin k → V // LinearIndependent K s}

omit [Fintype K] in
theorem frame_span {k : ℕ} {S : Submodule K V} (hs : finrank K S = k)
    (f : Frame K S k) :
    Submodule.span K (Set.range (S.subtype ∘ f.val)) = S := by
  rw [Set.range_comp,← Submodule.map_span,
    f.property.span_eq_top_of_card_eq_finrank' ((Fintype.card_fin k).trans hs.symm),
    Submodule.map_subtype_top]

def frameNumber (q k : ℕ) := ∏ i : Fin k, (q^k - q^i.val)

theorem frame_pack {ι : Type} [Finite ι] {S : ι → Submodule K V} {B : Submodule K V}
    (hs : Function.Injective S) (h : ∀ i, S i ≤ B) {k : ℕ} (hk : ∀ i, finrank K (S i) = k) :
    Nat.card ι * frameNumber (Fintype.card K) k ≤
      (Fintype.card K)^(finrank K B*k) := by
  letI := Fintype.ofFinite ι
  let T := Σ i, Frame K (S i) k
  let send (x : T) : Fin k → B := fun j => Submodule.inclusion (h x.1) (x.2.val j)
  have recS (x : T) : Submodule.span K (Set.range (B.subtype ∘ send x)) = S x.1 :=
    frame_span (hk x.1) x.2
  have hinj : Function.Injective send := by
    rintro ⟨i,f⟩ ⟨j,g⟩ he
    have hS : S i = S j := (recS ⟨i,f⟩).symm.trans
      ((congrArg (fun s => Submodule.span K (Set.range (B.subtype ∘ s))) he).trans
        (recS ⟨j,g⟩))
    obtain rfl := hs hS
    have e : f = g := Subtype.ext (funext fun l =>
      Submodule.inclusion_injective (h i) (congrFun he l))
    rw [e]
  have hf (i : ι) : Nat.card (Frame K (S i) k) = frameNumber (Fintype.card K) k := by
    rw [Frame,card_linearIndependent (hk i).ge, hk i,frameNumber]
  have hcard : Nat.card T = Nat.card ι * frameNumber (Fintype.card K) k := by
    rw [show T = (Σ i, Frame K (S i) k) from rfl,Nat.card_sigma]
    simp only [hf,sum_const,card_univ,Nat.card_eq_fintype_card,nsmul_eq_mul,Nat.cast_id]
  have hu := Nat.card_le_card_of_injective send hinj
  rw [hcard,Nat.card_fun,Module.natCard_eq_pow_finrank (K := K) (V := B),
    Nat.card_fin,Nat.card_eq_fintype_card (α := K),← pow_mul] at hu
  exact hu

theorem interval_pack {ι : Type} [Finite ι] {S : ι → Submodule K V}
    {A B : Submodule K V} (hs : Function.Injective S) (ha : ∀ i, A ≤ S i)
    (hb : ∀ i, S i ≤ B) (hab : A ≤ B) {k : ℕ}
    (hk : ∀ i, finrank K (S i) = finrank K A + k) :
    Nat.card ι * frameNumber (Fintype.card K) k ≤
      (Fintype.card K)^((finrank K B - finrank K A)*k) := by
  let U (i : ι) := (S i).map A.mkQ
  have hi : Function.Injective U := by
    intro i j he
    have he' := congrArg (Submodule.comap A.mkQ) he
    simp only [U,Submodule.comap_map_mkQ,sup_eq_right.mpr (ha i),
      sup_eq_right.mpr (ha j)] at he'
    exact hs he'
  have hu (i : ι) : finrank K (U i) = k := by
    unfold U
    have hl := quotient_dim (ha i)
    rw [hk i] at hl
    omega
  have hd : finrank K B - finrank K A = finrank K (B.map A.mkQ) := by
    have := quotient_dim hab
    omega
  rw [hd]
  letI : Finite (V ⧸ A) := Finite.of_surjective A.mkQ A.mkQ_surjective
  exact frame_pack hi (fun i => Submodule.map_mono (hb i)) hu

end
end HG.KNRS.Tetra
end KNRSMod58

-- Module 59: Projects.HG.KNRS.Grassmann
section KNRSMod59
/-! # Grassmann interval bound with leading constant one -/

namespace HG.KNRS.Tetra
open Finset
open KNRSKernels
open scoped Classical
noncomputable section
open Module LinearMap
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]


def margin (q : ℕ) : ℝ := 1 - (q : ℝ)⁻¹

theorem margin_pos {q : ℕ} (hq : 1 < q) : 0 < margin q := by
  exact sub_pos.mpr (inv_lt_one_of_one_lt₀ (by exact_mod_cast hq))

theorem margin_le (q : ℕ) : margin q ≤ 1 :=
  sub_le_self _ (by positivity)

theorem frame_lower {q k n : ℕ} (hq : 1 < q) (hk : k ≤ n) :
    (q : ℝ)^(n*k) * margin q ^ k ≤ (↑(∏ i : Fin k, (q^n - q^i.val) : ℕ) : ℝ) := by
  have hq0 : 0 < (q:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hq
  have hi (i : Fin k) : q ^ (i.val + 1) ≤ q ^ n :=
    Nat.pow_le_pow_right (Nat.zero_lt_of_lt hq) (i.isLt.trans_le hk)
  have hj (i : Fin k) : q ^ i.val ≤ q ^ n :=
    Nat.pow_le_pow_right (Nat.zero_lt_of_lt hq) (i.isLt.trans_le hk).le
  rw [Nat.cast_prod, pow_mul,← mul_pow]
  have h : ((q:ℝ)^n * margin q)^k = ∏ _i : Fin k, ((q:ℝ)^n * margin q) := by simp
  rw [h]
  refine prod_le_prod₀ (fun _ _ => mul_nonneg (by positivity) (margin_pos hq).le) ?_
  intro i _
  rw [Nat.cast_sub (hj i),Nat.cast_pow,Nat.cast_pow,margin,mul_sub,mul_one]
  apply sub_le_sub_left
  rw [← div_eq_mul_inv,le_div_iff₀ hq0,← pow_succ]
  exact_mod_cast hi i

theorem frame_count_lower [Finite V] [Fintype K] {k : ℕ} (hk : k ≤ finrank K V) :
    (Fintype.card K : ℝ) ^ (finrank K V*k) * margin (Fintype.card K)^k ≤
      (Nat.card (Frame K V k) : ℝ) := by
  unfold Frame
  rw [card_linearIndependent hk]
  exact frame_lower Fintype.one_lt_card hk

theorem interval_count [Finite V] [Fintype K] {ι : Type} [Finite ι]
    {S : ι → Submodule K V} {A B : Submodule K V} (hs : Function.Injective S)
    (ha : ∀ i, A ≤ S i) (hb : ∀ i, S i ≤ B) {s : ℕ} (hk : ∀ i, finrank K (S i) = s) :
    (Nat.card ι : ℝ) * margin (Fintype.card K)^(s - finrank K A) ≤
      (Fintype.card K : ℝ)^((s-finrank K A)*(finrank K B-s)) := by
  cases isEmpty_or_nonempty ι with
  | inl _ => simp
  | inr h =>
    obtain ⟨j⟩ := h
    have h1 : finrank K A ≤ s := (Submodule.finrank_mono (ha j)).trans_eq (hk j)
    have h2 : s ≤ finrank K B := (hk j).symm.trans_le (Submodule.finrank_mono (hb j))
    let k := s - finrank K A
    have hu := interval_pack hs ha hb ((ha j).trans (hb j)) (k := k)
      (fun i => (hk i).trans (Nat.add_sub_of_le h1).symm)
    have he : (finrank K B - finrank K A)*k = k*(finrank K B-s) + k*k := by
      rw [show finrank K B - finrank K A = (finrank K B-s)+k by unfold k; omega, add_mul, mul_comm (finrank K B-s)]
    rw [he,pow_add] at hu
    apply le_of_mul_le_mul_right _ (by positivity : 0 < (Fintype.card K : ℝ)^(k*k))
    calc
      _ = (Nat.card ι : ℝ) * ((Fintype.card K : ℝ)^(k*k) * margin (Fintype.card K)^k) := by
        rw [mul_assoc, mul_comm (margin _ ^ _)]
      _ ≤ (Nat.card ι : ℝ) * (frameNumber (Fintype.card K) k : ℝ) :=
        mul_le_mul_of_nonneg_left (frame_lower Fintype.one_lt_card le_rfl) (by positivity)
      _ ≤ _ := by exact_mod_cast hu

end
end HG.KNRS.Tetra
end KNRSMod59

-- Module 60: Projects.HG.KNRS.Planes
section KNRSMod60
/-! # Sharp counts for subspaces, including the zero and full spaces -/

namespace HG.KNRS.Tetra
open Finset
open KNRSKernels
open scoped Classical
noncomputable section
open Module LinearMap
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

theorem fibre_card_le {α β : Type} [Finite α] [Finite β] (f : α → β) {R : ℝ}
    (h : ∀ b, (Nat.card {x // f x = b} : ℝ) ≤ R) :
    (Nat.card α : ℝ) ≤ Nat.card β * R := by
  letI := Fintype.ofFinite β
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv f),Nat.card_sigma,Nat.cast_sum]
  simpa only [nsmul_eq_mul,card_univ,Nat.card_eq_fintype_card (α := β)] using
    sum_le_card_nsmul univ (fun b => (Nat.card {x // f x = b} : ℝ)) R (fun b _ => h b)

theorem fibre_card_eq {α β : Type} [Finite α] [Finite β] (f : α → β) {R : ℕ}
    (h : ∀ b, Nat.card {x // f x = b} = R) :
    Nat.card α = Nat.card β * R := by
  letI := Fintype.ofFinite β
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv f),Nat.card_sigma]
  simp only [h,sum_const,card_univ,Nat.card_eq_fintype_card (α := β), smul_eq_mul]

abbrev Planes (K V : Type) [Field K] [AddCommGroup V] [Module K V] (s : ℕ) :=
  {A : Submodule K V // finrank K A = s}

variable [Finite V] [Fintype K]

instance instFinitePlanes (s : ℕ) : Finite (Planes K V s) :=
  Finite.of_injective (fun A : Planes K V s => (A.val : Set V))
    (fun _ _ h => Subtype.ext (SetLike.coe_injective h))

theorem planes_upper (s : ℕ) :
    (Nat.card (Planes K V s) : ℝ) * margin (Fintype.card K)^s ≤
      (Fintype.card K : ℝ)^(s*(finrank K V-s)) := by
  have h := interval_count (K := K) (V := V) (A := ⊥) (B := ⊤) (s := s)
    (S := fun S : Planes K V s => S.val) Subtype.val_injective
    (fun _ => bot_le) (fun _ => le_top) (fun S => S.property)
  simpa using h

omit [Fintype K] [Finite V] in
def framePlane {s : ℕ} (f : Frame K V s) : Planes K V s :=
  ⟨Submodule.span K (Set.range f.val), by rw [finrank_span_eq_card f.property,Fintype.card_fin]⟩

omit [Fintype K] [Finite V] in
theorem frame_mem {s : ℕ} (S : Planes K V s) (f : Frame K V s)
    (he : framePlane f = S) (i : Fin s) : f.val i ∈ S.val := by
  rw [← he]
  exact Submodule.subset_span ⟨i,rfl⟩

theorem planes_lower {s : ℕ} (hs : s ≤ finrank K V) :
    (Fintype.card K : ℝ)^(s*(finrank K V-s)) * margin (Fintype.card K)^s ≤
      Nat.card (Planes K V s) := by
  have hc (S : Planes K V s) : (Nat.card {f : Frame K V s // framePlane f = S} : ℝ) ≤
      (Fintype.card K : ℝ)^(s*s) := by
    let g (f : {f : Frame K V s // framePlane f = S}) (i : Fin s) : S.val :=
      ⟨f.val.val i,frame_mem S f.val f.property i⟩
    have h : Function.Injective g := by
      intro f f' he
      exact Subtype.ext (Subtype.ext (funext fun i => congrArg Subtype.val (congrFun he i)))
    have hu := Nat.card_le_card_of_injective g h
    rw [Nat.card_fun,Module.natCard_eq_pow_finrank (K := K) (V := S.val),Nat.card_fin,
      Nat.card_eq_fintype_card (α := K),S.property,← pow_mul] at hu
    exact_mod_cast hu
  have h := (frame_count_lower hs).trans (fibre_card_le framePlane hc)
  rw [show finrank K V * s = s*(finrank K V-s) + s*s by
    rw [← mul_add,Nat.sub_add_cancel hs,mul_comm],pow_add,mul_right_comm] at h
  exact le_of_mul_le_mul_right h (by positivity)

end
end HG.KNRS.Tetra
end KNRSMod60

-- Module 61: Projects.HG.KNRS.FormFibres
section KNRSMod61
/-! # Uniform fibres of restriction of symmetric forms -/

namespace HG.KNRS.Tetra
open Finset
open KNRSKernels
open scoped Classical
noncomputable section
open Module LinearMap
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y]

def shiftFibre (f : X →+ Y) (hf : Function.Surjective f) (y z : Y) :
    {x // f x = y} ≃ {x // f x = z} :=
  let a := (hf (z-y)).choose
  have ha : f a = z-y := (hf (z-y)).choose_spec
  { toFun x := ⟨x.val + a, by rw [map_add,x.property,ha]; abel⟩
    invFun x := ⟨x.val - a, by rw [map_sub,x.property,ha]; abel⟩
    left_inv x := Subtype.ext (add_sub_cancel_right _ _)
    right_inv x := Subtype.ext (sub_add_cancel _ _) }

theorem onto_card [Finite X] [Finite Y] (f : X →+ Y) (hf : Function.Surjective f) (y : Y) :
    Nat.card Y * Nat.card {x // f x = y} = Nat.card X :=
  (fibre_card_eq f (fun z => Nat.card_congr (shiftFibre f hf z y))).symm

variable {W : Type} [AddCommGroup W] [Module K W] [Fintype K] [Fintype V] [Fintype W]

theorem restriction_count {f : W →ₗ[K] V} (hf : Function.Injective f)
    (C : Sym K W) :
    (Fintype.card K)^tri (finrank K W) *
      Nat.card {B : Sym K V // pull f B = C} = (Fintype.card K)^tri (finrank K V) := by
  rw [← card_sym,← card_sym,onto_card _ (pull_onto hf)]

theorem affine_count {f : W →ₗ[K] V} (hf : Function.Injective f) (A C : Sym K W) :
    (Fintype.card K)^tri (finrank K W) *
      Nat.card {B : Sym K V // pull f B - A = C} = (Fintype.card K)^tri (finrank K V) := by
  simp only [sub_eq_iff_eq_add]
  exact restriction_count hf _

end
end HG.KNRS.Tetra
end KNRSMod61

-- Module 62: Projects.HG.KNRS.RadicalBound
section KNRSMod62
/-! # The radical cost, with the leading constant retained -/

namespace HG.KNRS.Tetra
open Finset
open KNRSKernels
open scoped Classical
noncomputable section
open Module LinearMap
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

theorem small_plane {s : ℕ} (A : Submodule K V) (hs : s ≤ finrank K A) :
    ∃ S : Planes K V s, S.val ≤ A := by
  obtain ⟨f,hf⟩ := exists_linearIndependent_of_le_finrank hs
  have hg := hf.map' A.subtype (LinearMap.ker_eq_bot.mpr A.subtype_injective)
  refine ⟨framePlane ⟨_,hg⟩,Submodule.span_le.mpr (Set.range_subset_iff.mpr ?_)⟩
  intro i
  exact (f i).property

def nullity (B : Sym K V) := finrank K (LinearMap.ker B.val)

theorem tri_split {s n : ℕ} (hs : s ≤ n) :
    s*(n-s) + tri (n-s) + tri s = tri n := by
  have he := twice_tri n
  have hf := twice_tri (n-s)
  have hg := twice_tri s
  have hu : n*(n+1) = (n-s)*(n-s+1) + s*(s+1) + 2*(s*(n-s)) := by
    conv => lhs; rw [← Nat.sub_add_cancel hs]
    ring
  omega

variable [Fintype K] [Fintype V]

theorem nullity_plane_bound (s : ℕ) :
    (Nat.card {B : Sym K V // s ≤ nullity B} : ℝ) ≤
      Nat.card (Planes K V s) * (Fintype.card K : ℝ) ^ tri (finrank K V-s) := by
  let S (B : {B : Sym K V // s ≤ nullity B}) :=
    (small_plane (LinearMap.ker B.val.val) B.property).choose
  apply fibre_card_le S
  intro T
  let F (B : {B // S B = T}) : {B : Sym K V // T.val ≤ LinearMap.ker B.val} :=
    ⟨B.val.val, by
      refine le_trans (le_of_eq (congrArg Subtype.val B.property.symm)) ?_
      exact (small_plane (LinearMap.ker B.val.val.val) B.val.property).choose_spec⟩
  have hF : Function.Injective F := by
    intro a b he
    have hu := congrArg Subtype.val he
    exact Subtype.ext (Subtype.ext hu)
  have h := Nat.card_le_card_of_injective F hF
  rw [supported_count T.val,T.property] at h
  exact_mod_cast h

theorem nullity_bound {s : ℕ} (hs : s ≤ finrank K V) :
    (Nat.card {B : Sym K V // s ≤ nullity B} : ℝ) *
      margin (Fintype.card K)^s * (Fintype.card K : ℝ)^tri s ≤
      (Fintype.card K : ℝ)^tri (finrank K V) := by
  have hm := pow_nonneg (margin_pos (Fintype.one_lt_card (α := K))).le s
  have h := mul_le_mul_of_nonneg_right (nullity_plane_bound (K := K) (V := V) s) hm
  rw [mul_right_comm (Nat.card (Planes K V s) : ℝ)] at h
  have h' := h.trans (mul_le_mul_of_nonneg_right (planes_upper s) (by positivity))
  refine (mul_le_mul_of_nonneg_right h' (by positivity : 0 ≤ (Fintype.card K : ℝ)^tri s)).trans ?_
  rw [← pow_add,← pow_add,tri_split hs]

end
end HG.KNRS.Tetra
end KNRSMod62

-- Module 63: Projects.HG.KNRS.RadicalCount
section KNRSMod63
/-! # Nonsingular forms and a prescribed radical -/

namespace HG.KNRS.Tetra
open Finset
open KNRSKernels
open scoped Classical
noncomputable section
open Module LinearMap
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

def nonsingMargin (q : ℕ) : ℝ := 1 - ((q:ℝ)-1)⁻¹

theorem nonsingMargin_nonneg {q : ℕ} (h : 1 < q) : 0 ≤ nonsingMargin q := by
  have ht : (2:ℝ) ≤ (q:ℝ) := by exact_mod_cast (show 2 ≤ q from h)
  exact sub_nonneg.mpr (inv_le_one_of_one_le₀ (by linarith))

variable [Fintype K] [Fintype V]

omit [Fintype K] in
theorem nullity_eq_zero (B : Sym K V) : nullity B = 0 ↔ LinearMap.ker B.val = ⊥ :=
  Submodule.finrank_eq_zero

theorem singular_bound :
    (Nat.card {B : Sym K V // 1 ≤ nullity B} : ℝ) * ((Fintype.card K : ℝ)-1) ≤
      (Fintype.card K : ℝ)^tri (finrank K V) := by
  by_cases h : 1 ≤ finrank K V
  · have he := nullity_bound h
    have hq : (Fintype.card K : ℝ) ≠ 0 := by positivity
    rw [show tri 1 = 1 by decide, pow_one,pow_one,mul_assoc,margin,sub_mul,one_mul,
      inv_mul_cancel₀ hq] at he
    exact he
  · haveI : IsEmpty {B : Sym K V // 1 ≤ nullity B} := by
      constructor
      intro B
      exact h (B.property.trans (LinearMap.ker B.val.val).finrank_le)
    simp

theorem nonsing_lower :
    (Fintype.card K : ℝ)^tri (finrank K V) * nonsingMargin (Fintype.card K) ≤
      Nat.card {B : Sym K V // ¬ 1 ≤ nullity B} := by
  let bad (B : Sym K V) := 1 ≤ nullity B
  have hcard : Nat.card {B : Sym K V // ¬bad B} + Nat.card {B : Sym K V // bad B} =
      Nat.card (Sym K V) := by
    simp only [Nat.card_eq_fintype_card,Fintype.card_subtype_compl]
    exact Nat.sub_add_cancel (Fintype.card_subtype_le _)
  have he := congrArg (Nat.cast (R := ℝ)) hcard
  rw [Nat.cast_add,card_sym,Nat.cast_pow] at he
  have hq : (1:ℝ) < Fintype.card K := by exact_mod_cast Fintype.one_lt_card
  have hb := (le_div_iff₀ (sub_pos.mpr hq)).mpr (singular_bound (K := K) (V := V))
  rw [nonsingMargin,mul_sub,mul_one,← div_eq_mul_inv]
  unfold bad at he
  linarith

omit [Fintype V] [Fintype K] in
theorem quotient_radical (A : Submodule K V) (B : Sym K (V ⧸ A))
    (h : LinearMap.ker B.val = ⊥) :
    LinearMap.ker (pull A.mkQ B).val = A := by
  refine le_antisymm ?_ (by simpa only [Submodule.ker_mkQ] using pull_ker A.mkQ B)
  intro x hx
  have he : A.mkQ x ∈ LinearMap.ker B.val := by
    rw [LinearMap.mem_ker]
    apply LinearMap.ext
    intro y
    obtain ⟨z,rfl⟩ := A.mkQ_surjective y
    exact DFunLike.congr_fun (LinearMap.mem_ker.mp hx) z
  rw [h,Submodule.mem_bot] at he
  exact (Submodule.Quotient.mk_eq_zero A).mp he

theorem fixed_radical_lower (A : Submodule K V) :
    (Fintype.card K : ℝ)^tri (finrank K V-finrank K A) * nonsingMargin (Fintype.card K) ≤
      Nat.card {B : Sym K V // LinearMap.ker B.val = A} := by
  letI : Finite (V ⧸ A) := Finite.of_surjective A.mkQ A.mkQ_surjective
  letI : Fintype (V ⧸ A) := Fintype.ofFinite _
  have he : finrank K (V ⧸ A) = finrank K V - finrank K A := by
    have := A.finrank_quotient_add_finrank
    omega
  rw [← he]
  refine nonsing_lower.trans ?_
  let f (B : {B : Sym K (V ⧸ A) // ¬ 1 ≤ nullity B}) :
      {B : Sym K V // LinearMap.ker B.val = A} :=
    ⟨pull A.mkQ B.val,quotient_radical A B.val ((nullity_eq_zero B.val).mp
      (Nat.eq_zero_of_not_pos B.property))⟩
  apply Nat.cast_le.mpr
  refine Nat.card_le_card_of_injective f ?_
  intro B C h
  have hu := congrArg Subtype.val h
  exact Subtype.ext ((supportedEquiv A).injective (Subtype.ext hu))

end
end HG.KNRS.Tetra
end KNRSMod63

-- Module 64: Projects.HG.KNRS.RadicalDistribution
section KNRSMod64
/-! # Dimension of the radical of a uniform symmetric form, Lemma 5.1(i) -/

namespace HG.KNRS.Tetra
open Finset
open KNRSKernels
open scoped Classical
noncomputable section
open Module LinearMap
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

theorem fibre_card_ge {α β : Type} [Finite α] [Finite β] (f : α → β) {R : ℝ}
    (h : ∀ b, R ≤ (Nat.card {x // f x = b} : ℝ)) :
    Nat.card β * R ≤ (Nat.card α : ℝ) := by
  letI := Fintype.ofFinite β
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv f),Nat.card_sigma,Nat.cast_sum]
  simpa only [nsmul_eq_mul,sum_const,card_univ,Nat.card_eq_fintype_card (α := β)] using
    (sum_le_sum (s := univ) (f := fun _ => R) (g := fun b => (Nat.card {x // f x = b} : ℝ))
      (fun b _ => h b))

variable [Fintype K] [Fintype V]

theorem nullity_exact_lower {s : ℕ} (hs : s ≤ finrank K V) :
    (Fintype.card K : ℝ)^tri (finrank K V) * margin (Fintype.card K)^s *
      nonsingMargin (Fintype.card K) ≤
      Nat.card {B : Sym K V // nullity B = s} * (Fintype.card K : ℝ)^tri s := by
  let rad (B : {B : Sym K V // nullity B = s}) : Planes K V s :=
    ⟨LinearMap.ker B.val.val,B.property⟩
  have hf (A : Planes K V s) : (Fintype.card K : ℝ)^tri (finrank K V-s) *
      nonsingMargin (Fintype.card K) ≤ Nat.card {B // rad B = A} := by
    have hl := fixed_radical_lower A.val
    rw [A.property] at hl
    refine hl.trans (Nat.cast_le.mpr ?_)
    let f (B : {B : Sym K V // LinearMap.ker B.val = A.val}) : {B // rad B = A} :=
      ⟨⟨B.val,by rw [nullity,B.property,A.property]⟩,Subtype.ext B.property⟩
    refine Nat.card_le_card_of_injective f ?_
    intro a b h
    have he := congrArg (fun B : {B // rad B = A} => B.val.val) h
    exact Subtype.ext he
  have hu := fibre_card_ge rad hf
  have hw := (mul_le_mul_of_nonneg_right (planes_lower hs) (mul_nonneg
    (by positivity : (0:ℝ) ≤ (Fintype.card K : ℝ)^tri (finrank K V-s))
    (nonsingMargin_nonneg Fintype.one_lt_card))).trans hu
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hw (by positivity))
  rw [← tri_split hs,pow_add,pow_add]
  ring

theorem nullity_exact_upper {s : ℕ} (hs : s ≤ finrank K V) :
    (Nat.card {B : Sym K V // nullity B = s} : ℝ) *
      margin (Fintype.card K)^s * (Fintype.card K : ℝ)^tri s ≤
      (Fintype.card K : ℝ)^tri (finrank K V) := by
  refine le_trans ?_ (nullity_bound hs)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg (margin_pos Fintype.one_lt_card).le _)
  exact Nat.cast_le.mpr (Nat.card_le_card_of_injective
    (fun B => ⟨B.val,B.property.ge⟩) (fun _ _ h => by have he := congrArg Subtype.val h; exact Subtype.ext he))

theorem rank_count {k : ℕ} (hk : k ≤ finrank K V) :
    (Nat.card {B : Sym K V // rk B = k} : ℝ) * margin (Fintype.card K)^(finrank K V-k) ≤
      (Fintype.card K : ℝ)^(finrank K V*k) := by
  let s := finrank K V - k
  have he : (fun B : Sym K V => rk B = k) = (fun B => nullity B = s) := by
    funext B
    have h := rk_nullity B
    unfold nullity s
    exact propext (by omega)
  have hs : s ≤ finrank K V := Nat.sub_le _ _
  have h := nullity_exact_upper hs
  rw [← tri_split hs,pow_add] at h
  change (Nat.card (Subtype (fun B : Sym K V => rk B = k)) : ℝ) * _ ≤ _
  rw [he]
  refine (le_of_mul_le_mul_right h (by positivity)).trans ?_
  apply pow_le_pow_right₀ (by exact_mod_cast Fintype.one_lt_card.le)
  have h1 : finrank K V-s = k := by unfold s; omega
  have h2 : finrank K V = s+k := by omega
  have h3 := twice_tri k
  rw [h1,h2,add_mul]
  have h4 : k ≤ k*k := Nat.le_mul_self _
  rw [mul_add,mul_one] at h3
  omega

end
end HG.KNRS.Tetra
end KNRSMod64

-- Module 65: Projects.HG.KNRS.InverseForm
section KNRSMod65
/-! # A symmetric form encoded by its radical and its inverse form

The ambient matrix chart suffices. For fixed radical R the inverse is an
ordinary symmetric form on the annihilator of R. Keeping the space fixed
makes it possible to count joint restrictions without transport of bases.
-/

namespace HG.KNRS.Tetra
open Finset
open KNRSKernels
open scoped Classical
noncomputable section
open Module LinearMap
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

abbrev AtRad (R : Submodule K V) := {B : Sym K V // LinearMap.ker B.val = R}

theorem range_eq_annihilator [FiniteDimensional K V] (B : Sym K V) :
    LinearMap.range B.val = (LinearMap.ker B.val).dualAnnihilator := by
  apply Submodule.eq_of_le_of_finrank_eq
  · rintro _ ⟨x,rfl⟩
    apply (Submodule.mem_dualAnnihilator _).mpr
    intro y hy
    rw [swap,LinearMap.mem_ker.mp hy]
    rfl
  · have h1 := rk_nullity B
    have h2 := Subspace.finrank_add_finrank_dualAnnihilator_eq (LinearMap.ker B.val)
    unfold rk at h1
    exact Nat.add_right_cancel ((h1.trans h2.symm).trans (Nat.add_comm _ _))

namespace AtRad

variable {R : Submodule K V} [FiniteDimensional K V]

theorem full_range (B : AtRad R) :
    LinearMap.range B.val.val = R.dualAnnihilator := by
  rw [range_eq_annihilator,B.property]

def onto (B : AtRad R) : V →ₗ[K] R.dualAnnihilator :=
  B.val.val.codRestrict _ fun x => by
    rw [← full_range B]
    exact ⟨x,rfl⟩

theorem onto_surjective (B : AtRad R) : Function.Surjective (onto B) := by
  intro f
  have hf : f.val ∈ LinearMap.range B.val.val := (full_range B).symm.le f.property
  obtain ⟨x,hx⟩ := hf
  exact ⟨x,Subtype.ext hx⟩

omit [FiniteDimensional K V] in
theorem exists_section {W : Type} [AddCommGroup W] [Module K W]
    (f : V →ₗ[K] W) (hf : Function.Surjective f) : ∃ g : W →ₗ[K] V, f.comp g = LinearMap.id :=
  f.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hf)

def sectionMap (B : AtRad R) : R.dualAnnihilator →ₗ[K] V :=
  (exists_section (K := K) (V := V) (W := ↥R.dualAnnihilator) (onto B) (onto_surjective B)).choose

theorem section_spec (B : AtRad R) (f : R.dualAnnihilator) :
    B.val.val (sectionMap B f) = f.val := by
  have he : (onto B).comp (sectionMap B) = LinearMap.id :=
    (exists_section (K := K) (V := V) (W := ↥R.dualAnnihilator) (onto B) (onto_surjective B)).choose_spec
  have h : onto B (sectionMap B f) = f := DFunLike.congr_fun he f
  exact congrArg Subtype.val h

def inverseForm (B : AtRad R) : Sym K R.dualAnnihilator := pull (sectionMap B) B.val

theorem inverse_apply (B : AtRad R) (f g : R.dualAnnihilator) :
    (inverseForm B).val f g = f.val (sectionMap B g) := by
  rw [inverseForm,pull_eval,section_spec]

theorem inverse_image (B : AtRad R) (x : V) (f : R.dualAnnihilator) :
    (inverseForm B).val (onto B x) f = f.val x := by
  rw [inverse_apply]
  change B.val.val x (sectionMap B f) = _
  rw [swap,section_spec]

theorem image_of_inverse {B : AtRad R} {x : V} {g : R.dualAnnihilator}
    (h : ∀ f : R.dualAnnihilator, (inverseForm B).val g f = f.val x) :
    g = onto B x := by
  apply Subtype.ext
  apply LinearMap.ext
  intro y
  have he := h (onto B y)
  rw [swap,inverse_image] at he
  exact he.trans (swap B.val y x)

theorem inverse_injective : Function.Injective (inverseForm (R := R)) := by
  intro B C he
  apply Subtype.ext
  apply sym_ext
  intro x y
  have h : onto B x = onto C x := by
    apply image_of_inverse
    intro f
    rw [← he,inverse_image]
  exact DFunLike.congr_fun (congrArg Subtype.val h) y

end AtRad
end
end HG.KNRS.Tetra
end KNRSMod65

-- Module 66: Projects.HG.KNRS.Agreement
section KNRSMod66
/-! # How a small rank of a difference restricts the two inverse forms -/

namespace HG.KNRS.Tetra
open Finset
open KNRSKernels
open scoped Classical
noncomputable section
open Module LinearMap
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

namespace AtRad
variable {R S : Submodule K V} [FiniteDimensional K V]

abbrev Common (R S : Submodule K V) := (R ⊔ S).dualAnnihilator

def fstIn (R S : Submodule K V) : Common R S →ₗ[K] R.dualAnnihilator :=
  Submodule.inclusion (Submodule.dualAnnihilator_anti le_sup_left)

def sndIn (R S : Submodule K V) : Common R S →ₗ[K] S.dualAnnihilator :=
  Submodule.inclusion (Submodule.dualAnnihilator_anti le_sup_right)

def sharedDiff (B : AtRad R) (C : AtRad S) : Sym K (Common R S) :=
  pull (fstIn R S) B.inverseForm - pull (sndIn R S) C.inverseForm

abbrev agreement (B : AtRad R) (C : AtRad S) := LinearMap.ker (B.val - C.val).val

omit [FiniteDimensional K V] in
theorem agree_iff (B : AtRad R) (C : AtRad S) (x : V) :
    x ∈ agreement B C ↔ B.val.val x = C.val.val x := by
  change B.val.val x - C.val.val x = 0 ↔ _
  exact sub_eq_zero

omit [FiniteDimensional K V] in
theorem shared_radical (B : AtRad R) (C : AtRad S) : R ⊓ S ≤ agreement B C := by
  intro x hx
  rw [agree_iff]
  have hb : x ∈ LinearMap.ker B.val.val := B.property.symm.le hx.1
  have hc : x ∈ LinearMap.ker C.val.val := C.property.symm.le hx.2
  exact (LinearMap.mem_ker.mp hb).trans (LinearMap.mem_ker.mp hc).symm

def sharedImage (B : AtRad R) (C : AtRad S) : agreement B C →ₗ[K] Common R S :=
  LinearMap.codRestrict _ (LinearMap.comp B.val.val (agreement B C).subtype) fun x => by
    rw [Common,Submodule.dualAnnihilator_sup_eq]
    change B.val.val x.val ∈ R.dualAnnihilator ⊓ S.dualAnnihilator
    refine ⟨(B.onto x).property,?_⟩
    rw [(agree_iff B C _).mp x.property]
    exact (C.onto x).property

theorem sharedImage_ker (B : AtRad R) (C : AtRad S) :
    LinearMap.ker (B.sharedImage C) = (R ⊓ S).comap (agreement B C).subtype := by
  rw [sharedImage,LinearMap.ker_codRestrict,LinearMap.ker_comp]
  ext x
  rw [Submodule.mem_comap,Submodule.mem_comap,Submodule.mem_inf]
  have hb (v : V) : v ∈ R ↔ B.val.val v = 0 := by rw [← LinearMap.mem_ker,B.property]
  have hc (v : V) : v ∈ S ↔ C.val.val v = 0 := by rw [← LinearMap.mem_ker,C.property]
  rw [hb,hc]
  change B.val.val x.val = 0 ↔ B.val.val x.val = 0 ∧ C.val.val x.val = 0
  rw [(agree_iff B C _).mp x.property,and_self]

theorem sharedImage_range (B : AtRad R) (C : AtRad S) :
    LinearMap.range (B.sharedImage C) ≤ LinearMap.ker (B.sharedDiff C).val := by
  rintro _ ⟨x,rfl⟩
  rw [LinearMap.mem_ker]
  apply LinearMap.ext
  intro f
  let z := B.sharedImage C x
  have hb : fstIn R S z = B.onto x := Subtype.ext rfl
  have hc : sndIn R S z = C.onto x := Subtype.ext ((agree_iff B C _).mp x.property)
  change B.inverseForm.val (fstIn R S z) (fstIn R S f) -
    C.inverseForm.val (sndIn R S z) (sndIn R S f) = 0
  rw [hb,hc,inverse_image,inverse_image,sub_eq_zero]
  rfl

theorem difference_dim (B : AtRad R) (C : AtRad S) :
    nullity (B.val-C.val) = finrank K (LinearMap.range (B.sharedImage C)) + finrank K ↥(R ⊓ S) := by
  have he := LinearMap.finrank_range_add_finrank_ker (K := K) (V := ↥(B.agreement C)) (V₂ := ↥(Common R S)) (B.sharedImage C)
  rw [sharedImage_ker,(Submodule.comapSubtypeEquivOfLe (B.shared_radical C)).finrank_eq] at he
  exact he.symm

theorem difference_cost (B : AtRad R) (C : AtRad S) :
    nullity (B.val-C.val) - finrank K ↥(R ⊓ S) ≤ nullity (B.sharedDiff C) := by
  rw [difference_dim,Nat.add_sub_cancel]
  exact Submodule.finrank_mono (B.sharedImage_range C)

end AtRad
end
end HG.KNRS.Tetra
end KNRSMod66

-- Module 67: Projects.HG.KNRS.DimensionLimits
section KNRSMod67
/-! # Leading coefficients in the subspace and radical counts -/

namespace HG.KNRS.Tetra
open Finset
open KNRSKernels
open scoped Classical
noncomputable section
open Module LinearMap
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

open Filter Topology
variable {ι : Type} {l : Filter ι} {q : ι → ℕ}

theorem margin_limit (h : Tendsto (fun i => (q i : ℝ)) l atTop) :
    Tendsto (fun i => margin (q i)) l (𝓝 1) := by
  simpa only [Function.comp_def, sub_zero,margin] using
    (tendsto_inv_atTop_zero.comp h).const_sub 1

theorem nonsingMargin_limit (h : Tendsto (fun i => (q i : ℝ)) l atTop) :
    Tendsto (fun i => nonsingMargin (q i)) l (𝓝 1) := by
  have h' : Tendsto (fun i => (q i : ℝ)-1) l atTop := by
    refine tendsto_atTop.2 (fun r => ?_)
    filter_upwards [h.eventually (eventually_ge_atTop (r+1))] with i hi
    linarith
  simpa only [Function.comp_def, sub_zero,nonsingMargin] using
    (tendsto_inv_atTop_zero.comp h').const_sub 1

theorem asymptotic_one {a b m : ι → ℝ} (hb : ∀ i, 0 < b i) (hm : ∀ i, 0 < m i)
    (ht : Tendsto m l (𝓝 1)) {c : ι → ℝ} (hc : Tendsto c l (𝓝 1))
    (lo : ∀ i, b i * c i ≤ a i) (hi : ∀ i, a i * m i ≤ b i) :
    Tendsto (fun i => a i / b i) l (𝓝 1) := by
  have ht' : Tendsto (fun i => (m i)⁻¹) l (𝓝 1) := by
    simpa only [inv_one] using ht.inv₀ one_ne_zero
  refine hc.squeeze ht' (fun i => (le_div_iff₀ (hb i)).mpr ?_) (fun i => ?_)
  · rw [mul_comm]
    exact lo i
  · rw [← one_div,div_le_div_iff₀ (hb i) (hm i),one_mul]
    exact hi i

variable (F : ι → Type) [∀ i, Field (F i)] [∀ i, Fintype (F i)]
  (W : ι → Type) [∀ i, AddCommGroup (W i)] [∀ i, Module (F i) (W i)] [∀ i, Fintype (W i)]

theorem planes_limit {s : ℕ} (h : Tendsto (fun i => (Fintype.card (F i) : ℝ)) l atTop)
    (hs : ∀ i, s ≤ finrank (F i) (W i)) :
    Tendsto (fun i => (Nat.card (Planes (F i) (W i) s) : ℝ) /
      (Fintype.card (F i) : ℝ)^(s*(finrank (F i) (W i)-s))) l (𝓝 1) := by
  have hm : Tendsto (fun i => margin (Fintype.card (F i))^s) l (𝓝 1) := by
    simpa only [one_pow] using (margin_limit h).pow s
  exact asymptotic_one (fun i => by positivity)
    (fun i => pow_pos (margin_pos Fintype.one_lt_card) s) hm hm
    (fun i => planes_lower (hs i)) (fun i => planes_upper s)

theorem radical_limit {s : ℕ} (h : Tendsto (fun i => (Fintype.card (F i) : ℝ)) l atTop)
    (hs : ∀ i, s ≤ finrank (F i) (W i)) :
    Tendsto (fun i => (Nat.card {B : Sym (F i) (W i) // nullity B = s} : ℝ) *
      (Fintype.card (F i) : ℝ)^tri s / (Nat.card (Sym (F i) (W i)) : ℝ)) l (𝓝 1) := by
  simp only [card_sym,Nat.cast_pow]
  have hm : Tendsto (fun i => margin (Fintype.card (F i))^s) l (𝓝 1) := by
    simpa only [one_pow] using (margin_limit h).pow s
  have hc := hm.mul (nonsingMargin_limit h)
  rw [one_mul] at hc
  refine asymptotic_one (fun i => by positivity)
    (fun i => pow_pos (margin_pos Fintype.one_lt_card) s) hm hc ?_ ?_
  · intro i
    rw [← mul_assoc]
    exact nullity_exact_lower (hs i)
  · intro i
    rw [mul_right_comm]
    exact nullity_exact_upper (hs i)

end
end HG.KNRS.Tetra
end KNRSMod67
