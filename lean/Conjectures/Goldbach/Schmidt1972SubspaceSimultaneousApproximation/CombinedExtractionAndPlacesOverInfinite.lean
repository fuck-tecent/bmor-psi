import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Analysis.Normed.Algebra.GelfandMazur
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Authors: Ralf Stephan
Released under the Apache License, Version 2.0. The complete license is included
at lean/Migrated/abc/.lean-packages/mathlib/LICENSE in this repository.
Modified for the Goldbach 4.36 toolchain from the following source revision.
https://github.com/rwst/Subspace-Theorems/tree/d12aa25a9725e8d28c1bfc018c664b7ceb8d35c5
-/

-- Adapted from ArithmeticHeights.Extraction
section

open Module Submodule

section Selection

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem exists_linearIndependent_comp_of_lt_finrank_span
    {n : ℕ} (u : Fin n → V) {k : ℕ} (m : Fin k → ℕ)
    (hm : ∀ j : Fin k, j.val < finrank K (span K (u '' {i : Fin n | i.val ≤ m j}))) :
    ∃ s : Fin k → Fin n, LinearIndependent K (u ∘ s) ∧ ∀ j : Fin k, (s j).val ≤ m j := by
  induction k with
  | zero => exact ⟨Fin.elim0, linearIndependent_empty_type, fun j ↦ j.elim0⟩
  | succ k ih =>
    obtain ⟨s', hs'ind, hs'le⟩ := ih (m ∘ Fin.castSucc) fun j ↦ hm j.castSucc

    have hex : ∃ i : Fin n, i.val ≤ m (Fin.last k) ∧ u i ∉ span K (Set.range (u ∘ s')) := by
      by_contra hcon
      push Not at hcon
      have hsub : span K (u '' {i : Fin n | i.val ≤ m (Fin.last k)}) ≤
          span K (Set.range (u ∘ s')) := by
        rw [span_le]
        rintro _ ⟨i, hi, rfl⟩
        exact hcon i hi
      have hfin : Module.Finite K (span K (Set.range (u ∘ s'))) :=
        FiniteDimensional.span_of_finite K (Set.finite_range _)
      have h1 : finrank K (span K (u '' {i : Fin n | i.val ≤ m (Fin.last k)})) ≤
          finrank K (span K (Set.range (u ∘ s'))) :=
        Submodule.finrank_mono hsub
      have h2 : finrank K (span K (Set.range (u ∘ s'))) ≤ k := by
        classical
        calc finrank K (span K (Set.range (u ∘ s')))
            ≤ (Set.range (u ∘ s')).toFinset.card := finrank_span_le_card _
          _ ≤ Fintype.card (Fin k) := by
              rw [Set.toFinset_range]; exact Finset.card_image_le.trans (by simp)
          _ = k := by simp
      have h3 := hm (Fin.last k)
      rw [Fin.val_last] at h3
      omega
    obtain ⟨i, hile, hinot⟩ := hex
    refine ⟨Fin.snoc s' i, ?_, ?_⟩
    · have hcomp : u ∘ Fin.snoc s' i = Fin.snoc (u ∘ s') (u i) := Fin.comp_snoc u s' i
      rw [hcomp]
      exact linearIndependent_finSnoc.mpr ⟨hs'ind, hinot⟩
    · intro j
      induction j using Fin.lastCases with
      | last => simpa using hile
      | cast j' => simpa using hs'le j'

end Selection

section RestrictScalars

variable {F K E V W : Type*}
variable [Field F] [Field K] [Field E]
variable [Algebra F K] [Algebra F E] [FiniteDimensional F K]
variable [AddCommGroup V] [Module F V] [Module K V] [IsScalarTower F K V]
variable [AddCommGroup W] [Module F W] [Module E W] [IsScalarTower F E W]

theorem LinearIndependent.fintype_card_le_finrank_mul_finrank_span
    (f : V →ₗ[F] W) {ι : Type*} [Fintype ι] {u : ι → V}
    (h : LinearIndependent E (f ∘ u)) :
    Fintype.card ι ≤ finrank F K * finrank K (span K (Set.range u)) := by
  classical
  set S : Submodule K V := span K (Set.range u) with hS
  have : Module.Finite K S := FiniteDimensional.span_of_finite K (Set.finite_range u)
  have : Module.Finite F S := Module.Finite.trans K S

  let g : S →ₗ[F] W := f.comp ((S.subtype).restrictScalars F)
  let b := Module.finBasis F S

  have hg : ∀ s : S, g s ∈ span E (Set.range (g ∘ b)) := by
    intro s
    have hsum : g s = ∑ j, b.repr s j • g (b j) := by
      conv_lhs => rw [← b.sum_repr s, map_sum]
      simp only [map_smul]
    rw [hsum]
    refine Submodule.sum_mem _ fun j _ ↦ ?_
    rw [← algebraMap_smul E (b.repr s j) (g (b j))]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have hmem : ∀ i, (f ∘ u) i ∈ span E (Set.range (g ∘ b)) := by
    intro i
    have hui : u i ∈ S := subset_span (Set.mem_range_self i)
    simpa [g] using hg ⟨u i, hui⟩
  have h1 : Fintype.card ι = finrank E (span E (Set.range (f ∘ u))) :=
    (finrank_span_eq_card h).symm
  have h2 : span E (Set.range (f ∘ u)) ≤ span E (Set.range (g ∘ b)) := by
    rw [span_le]
    rintro _ ⟨i, rfl⟩
    exact hmem i
  have : Module.Finite E (span E (Set.range (g ∘ b))) :=
    FiniteDimensional.span_of_finite E (Set.finite_range _)
  have h3 : finrank E (span E (Set.range (f ∘ u))) ≤ finrank E (span E (Set.range (g ∘ b))) :=
    Submodule.finrank_mono h2
  have h4 : finrank E (span E (Set.range (g ∘ b))) ≤ finrank F S := by
    calc finrank E (span E (Set.range (g ∘ b)))
        ≤ (Set.range (g ∘ b)).toFinset.card := finrank_span_le_card _
      _ ≤ Fintype.card (Fin (finrank F S)) := by
          rw [Set.toFinset_range]; exact Finset.card_image_le.trans (by simp)
      _ = finrank F S := by simp
  have h5 : finrank F K * finrank K S = finrank F S := Module.finrank_mul_finrank F K S
  omega

theorem LinearIndependent.exists_linearIndependent_comp_finrank_mul
    (f : V →ₗ[F] W) {k : ℕ} {u : Fin (finrank F K * k) → V}
    (h : LinearIndependent E (f ∘ u)) :
    ∃ s : Fin k → Fin (finrank F K * k), LinearIndependent K (u ∘ s) ∧
      ∀ j : Fin k, (s j).val ≤ finrank F K * j.val := by
  have hd1 : 1 ≤ finrank F K := Module.finrank_pos
  refine exists_linearIndependent_comp_of_lt_finrank_span u (fun j ↦ finrank F K * j.val) ?_
  intro j
  have hjk : j.val + 1 ≤ k := j.isLt
  have hjn : finrank F K * j.val + 1 ≤ finrank F K * k := by
    calc finrank F K * j.val + 1 ≤ finrank F K * j.val + finrank F K := by omega
      _ = finrank F K * (j.val + 1) := by rw [Nat.mul_succ]
      _ ≤ finrank F K * k := Nat.mul_le_mul_left _ hjk

  let e : Fin (finrank F K * j.val + 1) → Fin (finrank F K * k) :=
    fun i ↦ ⟨i.val, lt_of_lt_of_le i.isLt hjn⟩
  have he : Function.Injective e := fun a b hab ↦ by simpa [e, Fin.ext_iff] using hab
  have hcount := LinearIndependent.fintype_card_le_finrank_mul_finrank_span (K := K) f
    (h.comp e he)
  have hrange : (Set.range fun i ↦ u (e i)) =
      u '' {i : Fin (finrank F K * k) | i.val ≤ finrank F K * j.val} := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨e i, Nat.lt_succ_iff.mp i.isLt, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      refine ⟨⟨i.val, Nat.lt_succ_of_le hi⟩, ?_⟩
      have hei : e ⟨i.val, Nat.lt_succ_of_le hi⟩ = i := Fin.ext rfl
      simpa using congrArg u hei
  rw [hrange, Fintype.card_fin] at hcount
  by_contra hcon
  push Not at hcon
  have hmul : finrank F K * finrank K (span K
      (u '' {i : Fin (finrank F K * k) | i.val ≤ finrank F K * j.val})) ≤
      finrank F K * j.val :=
    Nat.mul_le_mul_left _ hcon
  omega

end RestrictScalars

end

-- Adapted from DiophantineApproximation.PlacesOverInfinite
section

open Filter NumberField

theorem AbsoluteValue.eq_norm_of_apply_ofReal {N : AbsoluteValue ℂ ℝ}
    (h : ∀ r : ℝ, N (r : ℂ) = |r|) (z : ℂ) : N z = ‖z‖ := by
  have hI : N Complex.I = 1 := by
    have h2 : N Complex.I ^ 2 = 1 := by
      rw [← map_pow, Complex.I_sq, show ((-1 : ℂ)) = ((-1 : ℝ) : ℂ) by norm_num, h]
      norm_num
    nlinarith [N.nonneg Complex.I]
  have hupper : ∀ y : ℂ, N y ≤ 2 * ‖y‖ := by
    intro y
    have hy : y = (y.re : ℂ) + (y.im : ℂ) * Complex.I := (Complex.re_add_im y).symm
    calc N y ≤ N ((y.re : ℂ)) + N ((y.im : ℂ) * Complex.I) := by
          conv_lhs => rw [hy]
          exact N.add_le _ _
      _ = |y.re| + |y.im| := by rw [map_mul, hI, mul_one, h, h]
      _ ≤ 2 * ‖y‖ := by
          have h1 := Complex.abs_re_le_norm y
          have h2 := Complex.abs_im_le_norm y
          linarith
  have hle : ∀ y : ℂ, N y ≤ ‖y‖ := by
    intro y
    by_contra hcon
    push Not at hcon
    have hNy : 0 < N y := lt_of_le_of_lt (norm_nonneg y) hcon
    set q := ‖y‖ / N y with hq
    have hq0 : 0 ≤ q := div_nonneg (norm_nonneg y) hNy.le
    have hq1 : q < 1 := (div_lt_one hNy).mpr hcon
    have hone : ∀ n : ℕ, (1 : ℝ) ≤ 2 * q ^ n := by
      intro n
      have hn := hupper (y ^ n)
      rw [map_pow, norm_pow] at hn
      rw [hq, div_pow, ← mul_div_assoc, le_div_iff₀ (pow_pos hNy n), one_mul]
      exact hn
    have hlim : Tendsto (fun n : ℕ => 2 * q ^ n) atTop (nhds 0) := by
      simpa using
        (tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by rwa [abs_of_nonneg hq0])).const_mul 2
    linarith [ge_of_tendsto' hlim hone]
  rcases eq_or_ne z 0 with rfl | hz0
  · simp
  · refine le_antisymm (hle z) ?_
    have h1 := hle z⁻¹
    rw [map_inv₀, norm_inv] at h1
    have hNz : 0 < N z := N.pos hz0
    have hnz : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    exact (inv_le_inv₀ hNz hnz).mp h1

theorem AbsoluteValue.isInfinitePlace_of_realRingHom {F : Type*} [Field F]
    {w : AbsoluteValue F ℝ} (ι : ℝ →+* w.Completion) (hι : ∀ r : ℝ, ‖ι r‖ = ‖r‖) :
    IsInfinitePlace w := by
  let _ : Algebra ℝ w.Completion := ι.toAlgebra
  have hmap : ∀ r : ℝ, algebraMap ℝ w.Completion r = ι r := fun _ => rfl
  let _ : NormedAlgebra ℝ w.Completion :=
    { norm_smul_le := fun r x => by
        rw [Algebra.smul_def, hmap, norm_mul, hι] }
  obtain ⟨ψ, hψ⟩ : ∃ ψ : w.Completion →+* ℂ, ∀ x, ‖ψ x‖ = ‖x‖ := by
    rcases NormedAlgebra.Real.nonempty_algEquiv_or w.Completion with hr | hr
    · obtain ⟨e⟩ := hr
      have hs : ∀ r : ℝ, ‖e.symm r‖ = ‖r‖ := fun r => by
        rw [show e.symm r = algebraMap ℝ w.Completion r by simpa using e.symm.commutes r, hmap, hι]
      refine ⟨Complex.ofRealHom.comp e.toRingHom, fun x => ?_⟩
      rw [RingHom.comp_apply]
      rw [show (Complex.ofRealHom (e.toRingHom x)) = ((e x : ℝ) : ℂ) from rfl,
        Complex.norm_real, ← hs (e x), AlgEquiv.symm_apply_apply]
    · obtain ⟨e⟩ := hr
      have hs : ∀ r : ℝ, ‖e.symm (r : ℂ)‖ = ‖r‖ := fun r => by
        rw [show e.symm (r : ℂ) = algebraMap ℝ w.Completion r by
          simpa using e.symm.commutes r, hmap, hι]
      let N : AbsoluteValue ℂ ℝ :=
        { toFun := fun z => ‖e.symm z‖,
          map_mul' := fun x y => by rw [map_mul, norm_mul],
          nonneg' := fun _ => norm_nonneg _,
          eq_zero' := fun z => by rw [norm_eq_zero, EmbeddingLike.map_eq_zero_iff], add_le' := fun x y => by rw [map_add]; exact norm_add_le _ _ }
      have hNr : ∀ r : ℝ, N (r : ℂ) = |r| := fun r => by
        change ‖e.symm (r : ℂ)‖ = |r|
        rw [hs r, Real.norm_eq_abs]
      have hN : ∀ z : ℂ, ‖e.symm z‖ = ‖z‖ := AbsoluteValue.eq_norm_of_apply_ofReal hNr
      refine ⟨e.toRingHom, fun x => ?_⟩
      change ‖e x‖ = ‖x‖
      rw [← hN (e x), AlgEquiv.symm_apply_apply]
  refine ⟨ψ.comp (algebraMap F w.Completion), ?_⟩
  refine AbsoluteValue.ext fun x => ?_
  rw [place_apply, RingHom.comp_apply, hψ]
  rw [AbsoluteValue.Completion.algebraMap_def, AbsoluteValue.Completion.norm_coe]
  rfl

open NumberField.InfinitePlace in

theorem NumberField.exists_realRingHom_completion_of_liesOver
    {K F : Type*} [Field K] [Field F] [Algebra K F]
    (v : NumberField.InfinitePlace K) (w : AbsoluteValue F ℝ) [w.LiesOver v.1] :
    ∃ ι : ℝ →+* w.Completion, ∀ r : ℝ, ‖ι r‖ = ‖r‖ := by
  let g : (v.1).Completion →+* w.Completion :=
    AbsoluteValue.Completion.map v.1 w
  have hg : ∀ y : (v.1).Completion, ‖g y‖ = ‖y‖ :=
    (AddMonoidHomClass.isometry_iff_norm g).mp
      (AbsoluteValue.Completion.isometry_map v.1 w)
  have hq : ∀ y : NumberField.InfinitePlace.Completion v,
      ‖(NumberField.InfinitePlace.Completion.equiv v) y‖ = ‖y‖ := fun y =>
    NumberField.InfinitePlace.Completion.norm_toCompletion v y
  rcases v.isReal_or_isComplex with hv | hv
  · refine ⟨g.comp ((NumberField.InfinitePlace.Completion.equiv v).toRingHom.comp
      (NumberField.InfinitePlace.Completion.ringEquivRealOfIsReal hv).symm.toRingHom),
      fun r => ?_⟩
    have hemb : ∀ y : NumberField.InfinitePlace.Completion v,
        ‖NumberField.InfinitePlace.Completion.extensionEmbeddingOfIsReal hv y‖ = ‖y‖ :=
      (AddMonoidHomClass.isometry_iff_norm _).mp
        (NumberField.InfinitePlace.Completion.isometry_extensionEmbeddingOfIsReal hv)
    have hr : ‖(NumberField.InfinitePlace.Completion.ringEquivRealOfIsReal hv).symm r‖ = ‖r‖ := by
      rw [← hemb ((NumberField.InfinitePlace.Completion.ringEquivRealOfIsReal hv).symm r),
        ← NumberField.InfinitePlace.Completion.ringEquivRealOfIsReal_apply hv,
        RingEquiv.apply_symm_apply]
    change ‖g ((NumberField.InfinitePlace.Completion.equiv v)
      ((NumberField.InfinitePlace.Completion.ringEquivRealOfIsReal hv).symm r))‖ = ‖r‖
    rw [hg, hq, hr]
  · refine ⟨g.comp ((NumberField.InfinitePlace.Completion.equiv v).toRingHom.comp
      ((NumberField.InfinitePlace.Completion.ringEquivComplexOfIsComplex hv).symm.toRingHom.comp
        Complex.ofRealHom)), fun r => ?_⟩
    have hemb : ∀ y : NumberField.InfinitePlace.Completion v,
        ‖NumberField.InfinitePlace.Completion.extensionEmbedding v y‖ = ‖y‖ :=
      (AddMonoidHomClass.isometry_iff_norm _).mp
        (NumberField.InfinitePlace.Completion.isometry_extensionEmbedding v)
    have hr : ‖(NumberField.InfinitePlace.Completion.ringEquivComplexOfIsComplex hv).symm
        (r : ℂ)‖ = ‖r‖ := by
      rw [← hemb ((NumberField.InfinitePlace.Completion.ringEquivComplexOfIsComplex hv).symm
          (r : ℂ)),
        ← NumberField.InfinitePlace.Completion.ringEquivComplexOfIsComplex_apply hv,
        RingEquiv.apply_symm_apply, Complex.norm_real]
    change ‖g ((NumberField.InfinitePlace.Completion.equiv v)
      ((NumberField.InfinitePlace.Completion.ringEquivComplexOfIsComplex hv).symm
        (Complex.ofRealHom r)))‖ = ‖r‖
    rw [hg, hq]
    exact hr

namespace NumberField

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

theorem isInfinitePlace_of_liesOver (v : InfinitePlace K) (w : AbsoluteValue F ℝ)
    [w.LiesOver v.1] : IsInfinitePlace w :=
  let ⟨ι, hι⟩ := exists_realRingHom_completion_of_liesOver v w
  AbsoluteValue.isInfinitePlace_of_realRingHom ι hι

theorem exists_infinitePlace_eq_of_liesOver (v : InfinitePlace K) (w : AbsoluteValue F ℝ)
    [w.LiesOver v.1] : ∃ w' : InfinitePlace F, w'.1 = w :=
  (isInfinitePlace_iff w).mp (isInfinitePlace_of_liesOver v w)

theorem exists_liesOver_infinitePlace [Algebra.IsAlgebraic K F] (v : InfinitePlace K) :
    ∃ w : InfinitePlace F, (w.1).LiesOver v.1 := by
  let _ : Algebra K ℂ := v.embedding.toAlgebra
  let ψ : F →ₐ[K] ℂ := IsAlgClosed.lift
  refine ⟨InfinitePlace.mk ψ.toRingHom, ⟨AbsoluteValue.ext fun u => ?_⟩⟩
  change ‖ψ (algebraMap K F u)‖ = v.1 u
  rw [ψ.commutes u, RingHom.algebraMap_toAlgebra]
  conv_rhs => rw [← v.mk_embedding]
  rfl

end NumberField

section Examples

example {K F : Type*} [Field K] [Field F] [Algebra K F] (v : NumberField.InfinitePlace K)
    (w : AbsoluteValue F ℝ) [w.LiesOver v.1] : NumberField.IsInfinitePlace w :=
  NumberField.isInfinitePlace_of_liesOver v w

example {K F : Type*} [Field K] [Field F] [Algebra K F] (v : NumberField.InfinitePlace K)
    (w : AbsoluteValue F ℝ) [w.LiesOver v.1] :
    ∃ w' : NumberField.InfinitePlace F, ∀ y : F, w y = w' y := by
  obtain ⟨w', hw'⟩ := NumberField.exists_infinitePlace_eq_of_liesOver v w
  exact ⟨w', fun y => by rw [← hw']; rfl⟩

example (f : ℂ ≃ₐ[ℝ] ℂ) (z : ℂ) : ‖f z‖ = ‖z‖ := by
  refine AbsoluteValue.eq_norm_of_apply_ofReal (N :=
    { toFun := fun u => ‖f u‖,
      map_mul' := fun x y => by rw [map_mul, norm_mul],
      nonneg' := fun _ => norm_nonneg _,
      eq_zero' := fun u => by rw [norm_eq_zero, EmbeddingLike.map_eq_zero_iff], add_le' := fun x y => by rw [map_add]; exact norm_add_le _ _ }) ?_ z
  intro r
  change ‖f ((r : ℝ) : ℂ)‖ = |r|
  rw [show ((r : ℝ) : ℂ) = algebraMap ℝ ℂ r from rfl, f.commutes r]
  simp

end Examples
