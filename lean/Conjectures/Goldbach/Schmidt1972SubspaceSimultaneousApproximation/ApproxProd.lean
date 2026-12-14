import Conjectures.Goldbach.Schmidt1972SubspaceSimultaneousApproximation.ProjectiveTarget
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Pi

/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Authors: Ralf Stephan
Released under the Apache License, Version 2.0. The complete license is included
at lean/Migrated/abc/.lean-packages/mathlib/LICENSE in this repository.
Modified for the Goldbach 4.36 toolchain from the following source revision.
https://github.com/rwst/Subspace-Theorems/tree/d12aa25a9725e8d28c1bfc018c664b7ceb8d35c5
-/

-- Adapted from DiophantineApproximation.ApproxProd
section

open Height Module

namespace Height

variable {K : Type*} [Field K] [AdmissibleAbsValues K]

theorem iSup_eq_max_of_forall_eq_or {ι : Type*} [Finite ι] {i₀ i₁ : ι}
    (hall : ∀ i, i = i₀ ∨ i = i₁) (f : ι → ℝ) : ⨆ i, f i = max (f i₀) (f i₁) := by
  have : Nonempty ι := ⟨i₀⟩
  have hbdd : BddAbove (Set.range f) := (Set.finite_range f).bddAbove
  refine le_antisymm (ciSup_le fun i ↦ ?_) (max_le (le_ciSup hbdd i₀) (le_ciSup hbdd i₁))
  rcases hall i with rfl | rfl
  · exact le_max_left _ _
  · exact le_max_right _ _

theorem mulHeight_eq_mulHeight_pair {ι : Type*} [Finite ι] {i₀ i₁ : ι}
    (hall : ∀ i, i = i₀ ∨ i = i₁) (x : ι → K) :
    mulHeight x = mulHeight ![x i₀, x i₁] := by
  have hsup : ∀ v : AbsoluteValue K ℝ,
      (⨆ i, v (x i)) = ⨆ j : Fin 2, v (![x i₀, x i₁] j) := by
    intro v
    rw [iSup_eq_max_of_forall_eq_or hall fun i ↦ v (x i),
      iSup_eq_max_of_forall_eq_or (i₀ := (0 : Fin 2)) (i₁ := 1) (fun j ↦ by omega)
        fun j ↦ v (![x i₀, x i₁] j)]
    simp
  rcases eq_or_ne x 0 with rfl | hx
  · have : ![(0 : K), 0] = 0 := by
      funext j
      fin_cases j <;> rfl
    simp [this]
  · have hx' : ![x i₀, x i₁] ≠ 0 := by
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
      rcases hall i with rfl | rfl
      · exact fun h ↦ hi (by simpa using congrFun h 0)
      · exact fun h ↦ hi (by simpa using congrFun h 1)
    rw [mulHeight_eq hx, mulHeight_eq hx']
    simp only [hsup]

theorem mulHeight_eq_mulHeight₁_div {ι : Type*} [Finite ι] {i₀ i₁ : ι}
    (hall : ∀ i, i = i₀ ∨ i = i₁) (x : ι → K) :
    mulHeight x = mulHeight₁ (x i₁ / x i₀) := by
  rw [mulHeight₁_div_eq_mulHeight, mulHeight_eq_mulHeight_pair hall x, mulHeight_swap]

end Height

theorem Finset.univ_eq_pair_of_forall_eq_or {ι : Type*} [Fintype ι] [DecidableEq ι] {i₀ i₁ : ι}
    (hall : ∀ i, i = i₀ ∨ i = i₁) : (Finset.univ : Finset ι) = {i₀, i₁} :=
  (Finset.eq_univ_of_forall fun i ↦ by
    rcases hall i with rfl | rfl
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)).symm

namespace NumberField

variable {K F : Type*} [Field K] [NumberField K] [Field F] [NumberField F] [Algebra K F]
variable {ι : Type*} [Fintype ι]

noncomputable def approxProd (Sinf : Finset (InfinitePlace K)) (Sfin : Finset (FinitePlace K))
    (w : AbsoluteValue K ℝ → AbsoluteValue F ℝ)
    (L : AbsoluteValue K ℝ → ι → Dual F (ι → F)) (x : ι → K) : ℝ :=
  (∏ v ∈ Sinf, (∏ i, w v.1 (L v.1 i fun j ↦ algebraMap K F (x j)) / ⨆ j, v (x j)) ^ v.mult) *
    ∏ v ∈ Sfin, ∏ i, w v.1 (L v.1 i fun j ↦ algebraMap K F (x j)) / ⨆ j, v (x j)

omit [NumberField F] in

theorem approxProd_nonneg (Sinf : Finset (InfinitePlace K)) (Sfin : Finset (FinitePlace K))
    (w : AbsoluteValue K ℝ → AbsoluteValue F ℝ)
    (L : AbsoluteValue K ℝ → ι → Dual F (ι → F)) (x : ι → K) :
    0 ≤ approxProd Sinf Sfin w L x := by
  have hfac : ∀ (v : AbsoluteValue K ℝ) (W : AbsoluteValue F ℝ),
      (0 : ℝ) ≤ ∏ i, W (L v i fun j ↦ algebraMap K F (x j)) / ⨆ j, v (x j) := by
    intro v W
    exact Finset.prod_nonneg fun i _ ↦
      div_nonneg (W.nonneg _) (Real.iSup_nonneg fun j ↦ v.nonneg _)
  exact mul_nonneg (Finset.prod_nonneg fun v _ ↦ pow_nonneg (hfac v.1 (w v.1)) _)
    (Finset.prod_nonneg fun v _ ↦ hfac v.1 (w v.1))

theorem approxProd_smul (Sinf : Finset (InfinitePlace K)) (Sfin : Finset (FinitePlace K))
    (w : AbsoluteValue K ℝ → AbsoluteValue F ℝ)
    (hwInf : ∀ v ∈ Sinf, (w v.1).LiesOver v.1) (hwFin : ∀ v ∈ Sfin, (w v.1).LiesOver v.1)
    (L : AbsoluteValue K ℝ → ι → Dual F (ι → F)) (x : ι → K) {c : K} (hc : c ≠ 0) :
    approxProd Sinf Sfin w L (c • x) = approxProd Sinf Sfin w L x := by
  have hfac : ∀ (v : AbsoluteValue K ℝ) (W : AbsoluteValue F ℝ), W.LiesOver v →
      (∏ i, W (L v i fun j ↦ algebraMap K F ((c • x) j)) / ⨆ j, v ((c • x) j))
        = ∏ i, W (L v i fun j ↦ algebraMap K F (x j)) / ⨆ j, v (x j) := by
    intro v W hW
    have : W.LiesOver v := hW
    have hcv : 0 < v c := v.pos hc
    have hnum : ∀ i, W (L v i fun j ↦ algebraMap K F ((c • x) j))
        = v c * W (L v i fun j ↦ algebraMap K F (x j)) := by
      intro i
      have harg : (fun j ↦ algebraMap K F ((c • x) j))
          = algebraMap K F c • fun j ↦ algebraMap K F (x j) := by
        funext j
        simp
      rw [harg, map_smul, smul_eq_mul, map_mul,
        AbsoluteValue.apply_algebraMap_of_liesOver (v := v) W c]
    have hden : (⨆ j, v ((c • x) j)) = v c * ⨆ j, v (x j) := by
      have : ∀ j, v ((c • x) j) = v c * v (x j) := fun j ↦ by
        simp [smul_eq_mul, map_mul]
      simp only [this]
      exact Real.mul_iSup_of_nonneg (v.nonneg c) _ |>.symm
    simp only [hnum, hden]
    exact Finset.prod_congr rfl fun i _ ↦ by
      rw [mul_div_mul_left _ _ hcv.ne']
  rw [approxProd, approxProd]
  congr 1
  · exact Finset.prod_congr rfl fun v hv ↦
      congrArg (fun t : ℝ ↦ t ^ v.mult) (hfac v.1 (w v.1) (hwInf v hv))
  · exact Finset.prod_congr rfl fun v hv ↦ hfac v.1 (w v.1) (hwFin v hv)

omit [NumberField F] [Fintype ι] in

theorem det_ne_zero_of_linearIndependent [Finite ι] {i₀ i₁ : ι} (hne : i₀ ≠ i₁)
    (hall : ∀ i, i = i₀ ∨ i = i₁) {L : ι → Dual F (ι → F)} (hL : LinearIndependent F L)
    {a b : ι → F} (hab : ∀ i, ∀ y : ι → F, L i y = a i * y i₀ + b i * y i₁) :
    a i₀ * b i₁ - a i₁ * b i₀ ≠ 0 := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  intro hd
  have key : ∀ c₀ c₁ : F, (∀ y : ι → F, c₀ * L i₀ y + c₁ * L i₁ y = 0) → c₀ = 0 ∧ c₁ = 0 := by
    intro c₀ c₁ hrel
    set g : ι → F := fun i ↦ if i = i₀ then c₀ else c₁ with hg
    have hg₀ : g i₀ = c₀ := by rw [hg]; exact ite_eq_left rfl
    have hg₁ : g i₁ = c₁ := by rw [hg]; exact ite_eq_right (Ne.symm hne)
    have hsum : ∑ i, g i • L i = 0 := by
      refine LinearMap.ext fun y ↦ ?_
      rw [LinearMap.sum_apply, LinearMap.zero_apply,
        Finset.univ_eq_pair_of_forall_eq_or hall, Finset.sum_pair hne]
      simp only [LinearMap.smul_apply, smul_eq_mul, hg₀, hg₁]
      exact hrel y
    have hzero := Fintype.linearIndependent_iff.mp hL g hsum
    exact ⟨hg₀ ▸ hzero i₀, hg₁ ▸ hzero i₁⟩
  by_cases hb : b i₀ = 0 ∧ b i₁ = 0
  · obtain ⟨ha₁, ha₀⟩ := key (a i₁) (-a i₀) fun y ↦ by
      rw [hab i₀ y, hab i₁ y, hb.1, hb.2]
      ring
    have ha₀' : a i₀ = 0 := by
      have := neg_eq_zero.mp ha₀
      exact this
    refine hL.ne_zero i₀ (LinearMap.ext fun y ↦ ?_)
    rw [hab i₀ y, ha₀', hb.1, LinearMap.zero_apply]
    ring
  · obtain ⟨hb₁, hb₀⟩ := key (b i₁) (-b i₀) fun y ↦ by
      rw [hab i₀ y, hab i₁ y]
      have : b i₁ * (a i₀ * y i₀ + b i₀ * y i₁) + -b i₀ * (a i₁ * y i₀ + b i₁ * y i₁)
          = (a i₀ * b i₁ - a i₁ * b i₀) * y i₀ := by ring
      rw [this, hd, zero_mul]
    exact hb ⟨neg_eq_zero.mp hb₀, hb₁⟩

theorem onePointApprox_min_le_localFactor {u : AbsoluteValue K ℝ} (W : AbsoluteValue F ℝ)
    [W.LiesOver u] {i₀ i₁ : ι} (hne : i₀ ≠ i₁) (hall : ∀ i, i = i₀ ∨ i = i₁)
    {L : ι → Dual F (ι → F)} {a b : ι → F}
    (hab : ∀ i, ∀ y : ι → F, L i y = a i * y i₀ + b i * y i₁)
    (hd : a i₀ * b i₁ - a i₁ * b i₀ ≠ 0) {x : ι → K} (hx : x i₀ ≠ 0) :
    min (W.onePointApprox (OnePoint.formRoot (a i₀) (b i₀)) (algebraMap K F (x i₁ / x i₀)))
        (W.onePointApprox (OnePoint.formRoot (a i₁) (b i₁)) (algebraMap K F (x i₁ / x i₀)))
      ≤ (W.formConst (a i₀) (b i₀) + W.formConst (a i₁) (b i₁))
          * ((W (a i₀) + W (a i₁) + W (b i₀) + W (b i₁)) / W (a i₀ * b i₁ - a i₁ * b i₀))
        * ∏ i, W (L i fun j ↦ algebraMap K F (x j)) / ⨆ j, u (x j) := by
  classical
  set β : F := algebraMap K F (x i₁ / x i₀) with hβ
  have hux : 0 < u (x i₀) := u.pos hx
  have hx' : algebraMap K F (x i₀) ≠ 0 := fun h ↦
    hx ((algebraMap K F).injective (by rw [h, map_zero]))
  have hmap : algebraMap K F (x i₁) = algebraMap K F (x i₀) * β := by
    rw [hβ, map_div₀]
    field_simp
  have hWβ : W β = u (x i₁) / u (x i₀) := by
    rw [hβ, AbsoluteValue.apply_algebraMap_of_liesOver (v := u) W, map_div₀]
  have hden : (⨆ j, u (x j)) = u (x i₀) * max 1 (W β) := by
    rw [Height.iSup_eq_max_of_forall_eq_or hall fun j ↦ u (x j), hWβ,
      mul_max_of_nonneg _ _ hux.le, mul_one, mul_div_cancel₀ _ hux.ne']
  have hfac : ∀ i, W (L i fun j ↦ algebraMap K F (x j)) / ⨆ j, u (x j)
      = W (a i + b i * β) / max 1 (W β) := by
    intro i
    have hval : (L i fun j ↦ algebraMap K F (x j))
        = algebraMap K F (x i₀) * (a i + b i * β) := by
      rw [hab i, hmap]
      ring
    rw [hval, map_mul, AbsoluteValue.apply_algebraMap_of_liesOver (v := u) W, hden,
      mul_div_mul_left _ _ hux.ne']
  rw [Finset.univ_eq_pair_of_forall_eq_or hall, Finset.prod_pair hne, hfac i₀, hfac i₁]
  exact W.onePointApprox_min_le hd β

end NumberField

example {K F : Type*} [Field K] [NumberField K] [Field F] [NumberField F] [Algebra K F]
    {ι : Type*} [Fintype ι] (Sinf : Finset (NumberField.InfinitePlace K))
    (Sfin : Finset (NumberField.FinitePlace K)) (w : AbsoluteValue K ℝ → AbsoluteValue F ℝ)
    (hwInf : ∀ v ∈ Sinf, (w v.1).LiesOver v.1) (hwFin : ∀ v ∈ Sfin, (w v.1).LiesOver v.1)
    (L : AbsoluteValue K ℝ → ι → Dual F (ι → F)) (x : ι → K) {c : K} (hc : c ≠ 0) :
    NumberField.approxProd Sinf Sfin w L (c • x) = NumberField.approxProd Sinf Sfin w L x :=
  NumberField.approxProd_smul Sinf Sfin w hwInf hwFin L x hc

example {K : Type*} [Field K] [AdmissibleAbsValues K] (β : K) :
    mulHeight (![1, β] : Fin 2 → K) = mulHeight₁ β := by
  rw [Height.mulHeight_eq_mulHeight₁_div (i₀ := 0) (i₁ := 1)
    (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1)]
  simp

example {K : Type*} [Field K] [AdmissibleAbsValues K] (y : K) :
    mulHeight (![0, y] : Fin 2 → K) = 1 := by
  rw [Height.mulHeight_eq_mulHeight₁_div (i₀ := 0) (i₁ := 1)
    (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1)]
  simp
