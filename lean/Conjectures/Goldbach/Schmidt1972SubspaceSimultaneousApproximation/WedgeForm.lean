import Conjectures.Goldbach.Schmidt1972SubspaceSimultaneousApproximation.HeightPlucker
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Dual.Defs
import Conjectures.Goldbach.Schmidt1972SubspaceSimultaneousApproximation.HeightCauchyBinet
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Authors: Ralf Stephan
Released under the Apache License, Version 2.0. The complete license is included
at lean/Migrated/abc/.lean-packages/mathlib/LICENSE in this repository.
Modified for the Goldbach 4.36 toolchain from the following source revision.
https://github.com/rwst/Subspace-Theorems/tree/d12aa25a9725e8d28c1bfc018c664b7ceb8d35c5
-/

-- Adapted from DiophantineApproximation.WedgeForm
section

open Module

namespace AbsoluteValue

variable {K : Type*} [Field K]

private theorem apply_sign_smul (v : AbsoluteValue K ℝ) {p : ℕ} (σ : Equiv.Perm (Fin p)) (a : K) :
    v (Equiv.Perm.sign σ • a) = v a := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

theorem apply_det_le (v : AbsoluteValue K ℝ) {p : ℕ} (M : Matrix (Fin p) (Fin p) K) {b : ℝ}
    (h : ∀ σ : Equiv.Perm (Fin p), ∏ i, v (M (σ i) i) ≤ b) : v M.det ≤ p.factorial * b := by
  rw [Matrix.det_apply]
  calc v (∑ σ : Equiv.Perm (Fin p), Equiv.Perm.sign σ • ∏ i, M (σ i) i)
      ≤ ∑ σ : Equiv.Perm (Fin p), v (Equiv.Perm.sign σ • ∏ i, M (σ i) i) := v.sum_le _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin p), b := Finset.sum_le_sum fun σ _ ↦ by
        rw [apply_sign_smul, map_prod]; exact h σ
    _ = p.factorial * b := by simp [Fintype.card_perm]

theorem apply_det_le_of_isNonarchimedean {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean v)
    {p : ℕ} (M : Matrix (Fin p) (Fin p) K) {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ σ : Equiv.Perm (Fin p), ∏ i, v (M (σ i) i) ≤ b) : v M.det ≤ b := by
  rw [Matrix.det_apply]
  refine Finset.sum_induction _ (fun y ↦ v y ≤ b) (fun a c ha hc ↦ (hv a c).trans (max_le ha hc))
    (by simpa using hb) fun σ _ ↦ ?_
  rw [apply_sign_smul, map_prod]
  exact h σ

end AbsoluteValue

namespace Set.powersetCard

theorem prod_comp_ofFinEmbEquiv_symm {ι : Type*} [LinearOrder ι] {M : Type*} [CommMonoid M]
    {p : ℕ} (T : Set.powersetCard ι p) (g : ι → M) :
    ∏ a, g (Set.powersetCard.ofFinEmbEquiv.symm T a) = ∏ t ∈ (T : Finset ι), g t := by
  refine (Fintype.prod_equiv ((T : Finset ι).orderIsoOfFin T.prop).toEquiv _
    (fun t : (T : Finset ι) ↦ g t) fun a ↦ ?_).trans (Finset.prod_coe_sort _ _)
  exact congrArg g (Finset.coe_orderIsoOfFin_apply _ _ a).symm

theorem sum_comp_ofFinEmbEquiv_symm {ι : Type*} [LinearOrder ι] {M : Type*} [AddCommMonoid M]
    {p : ℕ} (T : Set.powersetCard ι p) (g : ι → M) :
    ∑ a, g (Set.powersetCard.ofFinEmbEquiv.symm T a) = ∑ t ∈ (T : Finset ι), g t := by
  refine (Fintype.sum_equiv ((T : Finset ι).orderIsoOfFin T.prop).toEquiv _
    (fun t : (T : Finset ι) ↦ g t) fun a ↦ ?_).trans (Finset.sum_coe_sort _ _)
  exact congrArg g (Finset.coe_orderIsoOfFin_apply _ _ a).symm

variable {ι : Type*} [Fintype ι]

theorem prod_prod_mem {M : Type*} [CommMonoid M] (g : ι → M) {p : ℕ} (hp : 0 < p) :
    ∏ T : Set.powersetCard ι p, ∏ t ∈ (T : Finset ι), g t =
      (∏ t, g t) ^ (Fintype.card ι - 1).choose (p - 1) := by
  classical
  rw [← Finset.prod_subtype (Finset.powersetCard p Finset.univ)
    (p := (· ∈ Set.powersetCard ι p)) (fun s ↦ by simp [Set.powersetCard.mem_iff])
    (f := fun s ↦ ∏ t ∈ s, g t)]
  rw [Finset.prod_comm' (t' := Finset.univ)
    (s' := fun t ↦ (Finset.powersetCard p Finset.univ).filter ({t} ⊆ ·))
    (fun s t ↦ by simp)]
  rw [← Finset.prod_pow]
  refine Finset.prod_congr rfl fun t _ ↦ ?_
  rw [Finset.prod_const, Finset.card_filter_powersetCard_subset _ _ _ (by simp)
    (by rw [Finset.card_singleton]; exact hp)]
  simp

theorem sum_sum_mem {M : Type*} [AddCommMonoid M] (g : ι → M) {p : ℕ} (hp : 0 < p) :
    ∑ T : Set.powersetCard ι p, ∑ t ∈ (T : Finset ι), g t =
      (Fintype.card ι - 1).choose (p - 1) • (∑ t, g t) := by
  classical
  rw [← Finset.sum_subtype (Finset.powersetCard p Finset.univ)
    (p := (· ∈ Set.powersetCard ι p)) (fun s ↦ by simp [Set.powersetCard.mem_iff])
    (f := fun s ↦ ∑ t ∈ s, g t)]
  rw [Finset.sum_comm' (t' := Finset.univ)
    (s' := fun t ↦ (Finset.powersetCard p Finset.univ).filter ({t} ⊆ ·))
    (fun s t ↦ by simp)]
  rw [← Finset.sum_nsmul]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [Finset.sum_const, Finset.card_filter_powersetCard_subset _ _ _ (by simp)
    (by rw [Finset.card_singleton]; exact hp)]
  simp

end Set.powersetCard

namespace exteriorPower

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [LinearOrder ι]

noncomputable def wedgeForm (p : ℕ) (l : Fin p → Dual K (ι → K)) :
    Dual K (Set.powersetCard ι p → K) :=
  ∑ s, plucker p (fun a j ↦ l a (Pi.basisFun K ι j)) s • LinearMap.proj s

theorem wedgeForm_apply (p : ℕ) (l : Fin p → Dual K (ι → K)) (z : Set.powersetCard ι p → K) :
    wedgeForm p l z = ∑ s, plucker p (fun a j ↦ l a (Pi.basisFun K ι j)) s * z s := by
  simp [wedgeForm]

theorem wedgeForm_plucker (p : ℕ) (l : Fin p → Dual K (ι → K)) (y : Fin p → ι → K) :
    wedgeForm p l (plucker p y) = (Matrix.of fun a b ↦ l a (y b)).det := by
  rw [wedgeForm_apply, sum_plucker_mul_plucker]
  congr 1
  ext a b
  simp only [Matrix.of_apply, dotProduct]
  conv_rhs => rw [← (Pi.basisFun K ι).sum_repr (y b)]
  simp [map_sum, mul_comm]

noncomputable def wedgeForms {κ : Type*} [LinearOrder κ] (l : κ → Dual K (ι → K)) (p : ℕ) :
    Set.powersetCard κ p → Dual K (Set.powersetCard ι p → K) :=
  fun T ↦ wedgeForm p (l ∘ Set.powersetCard.ofFinEmbEquiv.symm T)

theorem wedgeForms_plucker {κ : Type*} [LinearOrder κ] (l : κ → Dual K (ι → K)) (p : ℕ)
    (T : Set.powersetCard κ p) (y : Fin p → ι → K) :
    wedgeForms l p T (plucker p y) =
      (Matrix.of fun a b ↦ l (Set.powersetCard.ofFinEmbEquiv.symm T a) (y b)).det :=
  wedgeForm_plucker p _ y

theorem wedgeForms_plucker_eq_ite {κ : Type*} [LinearOrder κ] {l : κ → Dual K (ι → K)}
    {y : κ → ι → K} (h : ∀ i j, l i (y j) = if i = j then 1 else 0) (p : ℕ)
    (T T' : Set.powersetCard κ p) :
    wedgeForms l p T (plucker p (y ∘ Set.powersetCard.ofFinEmbEquiv.symm T')) =
      if T = T' then 1 else 0 := by
  rw [wedgeForms_plucker]
  split_ifs with hT
  · subst hT
    convert Matrix.det_one (R := K) (n := Fin p)
    ext a b
    simp only [Matrix.of_apply, Function.comp_apply, h, Matrix.one_apply,
      (Set.powersetCard.ofFinEmbEquiv.symm T).injective.eq_iff]
  · obtain ⟨t, htT, htT'⟩ := (Set.powersetCard.exists_mem_notMem_iff_ne T T').1 hT
    obtain ⟨a, ha⟩ := (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem T t).2 htT
    refine Matrix.det_eq_zero_of_row_eq_zero a fun b ↦ ?_
    simp only [Matrix.of_apply, Function.comp_apply, h, ha]
    rw [ite_eq_right_iff]
    rintro rfl
    exact (htT' ((Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem T' _).1 ⟨b, rfl⟩)).elim

private theorem linearIndependent_of_apply_eq_ite {V κ : Type*} [AddCommGroup V] [Module K V]
    [Finite κ] [DecidableEq κ] {l : κ → Dual K V} {y : κ → V}
    (h : ∀ i j, l i (y j) = if i = j then 1 else 0) : LinearIndependent K l := by
  have := Fintype.ofFinite κ
  refine Fintype.linearIndependent_iff.2 fun g hg i ↦ ?_
  have := congrArg (fun φ : Dual K V ↦ φ (y i)) hg
  simpa [Finset.sum_apply, h] using this

private theorem linearIndependent_of_apply_eq_ite' {V κ : Type*} [AddCommGroup V] [Module K V]
    [Finite κ] [DecidableEq κ] {l : κ → Dual K V} {y : κ → V}
    (h : ∀ i j, l i (y j) = if i = j then 1 else 0) : LinearIndependent K y := by
  have := Fintype.ofFinite κ
  refine Fintype.linearIndependent_iff.2 fun g hg j ↦ ?_
  have := congrArg (l j) hg
  simpa [map_sum, h, eq_comm] using this

private theorem exists_apply_eq_ite_of_linearIndependent {ι : Type*} [Finite ι] [DecidableEq ι]
    {l : ι → Dual K (ι → K)} (hl : LinearIndependent K l) :
    ∃ y : ι → ι → K, ∀ i j, l i (y j) = if i = j then 1 else 0 := by
  have := Fintype.ofFinite ι
  let b : Basis ι K (Dual K (ι → K)) :=
    Basis.mk hl (hl.span_eq_top_of_card_eq_finrank' (by simp)).ge
  refine ⟨fun j ↦ (Module.evalEquiv K (ι → K)).symm (b.dualBasis j), fun i j ↦ ?_⟩
  have hb : l i = b i := by simp [b]
  rw [hb, Module.apply_evalEquiv_symm_apply, Basis.dualBasis_apply_self]

omit [LinearOrder ι] in

private theorem exists_apply_eq_ite_of_linearIndependent' {x : Fin (Fintype.card ι) → ι → K}
    (hx : LinearIndependent K x) :
    ∃ f : Fin (Fintype.card ι) → Dual K (ι → K), ∀ i j, f i (x j) = if i = j then 1 else 0 := by
  let b : Basis (Fin (Fintype.card ι)) K (ι → K) :=
    Basis.mk hx (hx.span_eq_top_of_card_eq_finrank' (by simp)).ge
  refine ⟨b.coord, fun i j ↦ ?_⟩
  have hb : x j = b j := by simp [b]
  rw [hb, Basis.coord_apply, Basis.repr_self, Finsupp.single_apply]
  exact if_congr eq_comm rfl rfl

theorem linearIndependent_wedgeForms {l : ι → Dual K (ι → K)} (hl : LinearIndependent K l)
    (p : ℕ) : LinearIndependent K (wedgeForms l p) := by
  classical
  obtain ⟨y, hy⟩ := exists_apply_eq_ite_of_linearIndependent hl
  exact linearIndependent_of_apply_eq_ite (wedgeForms_plucker_eq_ite hy p)

theorem linearIndependent_plucker_comp {x : Fin (Fintype.card ι) → ι → K}
    (hx : LinearIndependent K x) (p : ℕ) :
    LinearIndependent K fun J : Set.powersetCard (Fin (Fintype.card ι)) p ↦
      plucker p (x ∘ Set.powersetCard.ofFinEmbEquiv.symm J) := by
  classical
  obtain ⟨f, hf⟩ := exists_apply_eq_ite_of_linearIndependent' hx
  exact linearIndependent_of_apply_eq_ite' (wedgeForms_plucker_eq_ite hf p)

theorem apply_plucker_le_one {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean v) {p : ℕ}
    {y : Fin p → ι → K} (hy : ∀ b i, v (y b i) ≤ 1) (s : Set.powersetCard ι p) :
    v (plucker p y s) ≤ 1 := by
  rw [plucker_apply]
  exact AbsoluteValue.apply_det_le_of_isNonarchimedean hv _ zero_le_one fun σ ↦
    Finset.prod_le_one₀ (fun _ _ ↦ v.nonneg _) fun _ _ ↦ hy _ _

section Subspace

variable {N : ℕ}

noncomputable def wedgeSpan (k p : ℕ) (x : Fin N → ι → K) :
    Submodule K (Set.powersetCard ι p → K) :=
  Submodule.span K ((fun J ↦ plucker p (x ∘ Set.powersetCard.ofFinEmbEquiv.symm J)) ''
    {J : Set.powersetCard (Fin N) p | ∃ j ∈ J, (j : ℕ) < k})

omit [Fintype ι] [LinearOrder ι] in

def topBlockEmb {k p : ℕ} (h : k + p = N) : Fin p ↪o Fin N :=
  OrderEmbedding.ofStrictMono (fun a ↦ ⟨k + a, by omega⟩) fun _ _ hab ↦
    Fin.mk_lt_mk.2 (Nat.add_lt_add_left (Fin.lt_def.1 hab) k)

omit [Fintype ι] [LinearOrder ι] in

theorem topBlockEmb_apply {k p : ℕ} (h : k + p = N) (a : Fin p) :
    (topBlockEmb h a : ℕ) = k + a := rfl

omit [Fintype ι] [LinearOrder ι] in

def topBlock {k p : ℕ} (h : k + p = N) : Set.powersetCard (Fin N) p :=
  Set.powersetCard.ofFinEmbEquiv (topBlockEmb h)

omit [Fintype ι] [LinearOrder ι] in
private theorem ofFinEmbEquiv_symm_top {k p : ℕ} (h : k + p = N) :
    Set.powersetCard.ofFinEmbEquiv.symm (topBlock h) = topBlockEmb h :=
  Equiv.symm_apply_apply _ _

omit [Fintype ι] [LinearOrder ι] in

theorem mem_topBlock {k p : ℕ} (h : k + p = N) {j : Fin N} : j ∈ topBlock h ↔ k ≤ (j : ℕ) := by
  rw [topBlock, Set.powersetCard.mem_ofFinEmbEquiv_iff_mem_range]
  refine ⟨?_, fun hj ↦ ⟨⟨j - k, by omega⟩, Fin.ext (by simp [topBlockEmb_apply]; omega)⟩⟩
  rintro ⟨a, rfl⟩
  simp [topBlockEmb_apply]

omit [Fintype ι] [LinearOrder ι] in

theorem exists_lt_of_ne_topBlock {k p : ℕ} (h : k + p = N) {J : Set.powersetCard (Fin N) p}
    (hJ : J ≠ topBlock h) : ∃ j ∈ J, (j : ℕ) < k := by
  by_contra! hc
  exact hJ (Set.powersetCard.eq_iff_subset.2 fun j hj ↦ (mem_topBlock h).2 (hc j hj))

omit [LinearOrder ι] in
private theorem card_powersetCard_fin (p : ℕ) :
    Fintype.card (Set.powersetCard (Fin (Fintype.card ι)) p) =
      Fintype.card (Set.powersetCard ι p) := by
  rw [Fintype.card_eq_nat_card (α := Set.powersetCard (Fin _) p),
    Fintype.card_eq_nat_card (α := Set.powersetCard ι p), Set.powersetCard.card,
    Set.powersetCard.card, Nat.card_fin, Nat.card_eq_fintype_card]

variable {x : Fin (Fintype.card ι) → ι → K} {f : Fin (Fintype.card ι) → Dual K (ι → K)}

private theorem mem_span_iff_forall_wedgeForms_eq_zero (hx : LinearIndependent K x)
    (hf : ∀ i j, f i (x j) = if i = j then 1 else 0) {k p : ℕ} (h : k + p = Fintype.card ι)
    (u : ι → K) :
    u ∈ Submodule.span K (x '' {j | (j : ℕ) < k}) ↔
      ∀ (ω : Fin p → ι → K) (b : Fin p), ω b = u →
        wedgeForms f p (topBlock h) (plucker p ω) = 0 := by
  have hform : ∀ ω : Fin p → ι → K, wedgeForms f p (topBlock h) (plucker p ω) =
      (Matrix.of fun a b ↦ f (topBlockEmb h a) (ω b)).det := fun ω ↦ by
    rw [wedgeForms_plucker, ofFinEmbEquiv_symm_top]

  have hvan : ∀ a : Fin p, Submodule.span K (x '' {j | (j : ℕ) < k}) ≤ LinearMap.ker
      (f (topBlockEmb h a)) := fun a ↦ by
    rw [Submodule.span_le]
    rintro _ ⟨j, hj, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, hf, ite_eq_right_iff]
    intro hja
    have := topBlockEmb_apply h a
    rw [hja] at this
    simp only [Set.mem_ofPred_eq] at hj
    omega
  refine ⟨fun hu ω b hb ↦ ?_, fun H ↦ ?_⟩
  · rw [hform]
    refine Matrix.det_eq_zero_of_column_eq_zero b fun a ↦ ?_
    rw [Matrix.of_apply, hb]
    exact hvan a hu
  · by_contra hu

    have hsum : u = ∑ j, f j u • x j := by
      have hsp := hx.span_eq_top_of_card_eq_finrank' (by simp)
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).1
        (hsp ▸ Submodule.mem_top : u ∈ Submodule.span K (Set.range x))
      have hcf : ∀ i, f i u = c i := fun i ↦ by
        rw [← hc, map_sum]
        simp [hf]
      simp_rw [hcf]
      exact hc.symm
    obtain ⟨j₀, hj₀k, hj₀⟩ : ∃ j₀ : Fin (Fintype.card ι), k ≤ (j₀ : ℕ) ∧ f j₀ u ≠ 0 := by
      by_contra! hc
      refine hu ?_
      rw [hsum]
      refine Submodule.sum_mem _ fun j _ ↦ ?_
      by_cases hj : (j : ℕ) < k
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, hj, rfl⟩)
      · rw [hc j (by omega), zero_smul]
        exact Submodule.zero_mem _
    set a₀ : Fin p := ⟨j₀ - k, by omega⟩ with ha₀
    have htop : topBlockEmb h a₀ = j₀ := Fin.ext (by simp [topBlockEmb_apply, ha₀]; omega)
    have H₀ := H (Function.update (x ∘ topBlockEmb h) a₀ u) a₀ (Function.update_self _ _ _)
    rw [hform] at H₀
    have hmat : (Matrix.of fun a b ↦
          f (topBlockEmb h a) (Function.update (x ∘ topBlockEmb h) a₀ u b)) =
        (1 : Matrix (Fin p) (Fin p) K).updateCol a₀ fun a ↦ f (topBlockEmb h a) u := by
      ext a b
      by_cases hb : b = a₀
      · subst hb
        simp
      · simp [Function.update_of_ne hb, Matrix.updateCol_ne hb, hf, Matrix.one_apply,
          (topBlockEmb h).injective.eq_iff]
    rw [hmat, ← Matrix.cramer_apply, Matrix.cramer_one] at H₀
    exact hj₀ (htop ▸ H₀)

theorem wedgeSpan_eq_ker (hx : LinearIndependent K x)
    (hf : ∀ i j, f i (x j) = if i = j then 1 else 0) {k p : ℕ} (h : k + p = Fintype.card ι) :
    wedgeSpan k p x = LinearMap.ker (wedgeForms f p (topBlock h)) := by
  classical
  refine le_antisymm (Submodule.span_le.2 ?_) fun z hz ↦ ?_
  · rintro _ ⟨J, ⟨j, hjJ, hjk⟩, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, wedgeForms_plucker_eq_ite hf, ite_eq_right_iff]
    rintro rfl
    exact absurd ((mem_topBlock h).1 hjJ) (by omega)
  · have hind := linearIndependent_plucker_comp hx p
    have hsp := hind.span_eq_top_of_card_eq_finrank'
      (by rw [card_powersetCard_fin, Module.finrank_fintype_fun_eq_card])
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).1
      (hsp ▸ Submodule.mem_top : z ∈ Submodule.span K (Set.range _))
    have hc₀ : c (topBlock h) = 0 := by
      rw [LinearMap.mem_ker, ← hc, map_sum] at hz
      simpa [wedgeForms_plucker_eq_ite hf] using hz
    rw [← hc]
    refine Submodule.sum_mem _ fun J _ ↦ ?_
    by_cases hJ : J = topBlock h
    · rw [hJ, hc₀, zero_smul]
      exact Submodule.zero_mem _
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨J, exists_lt_of_ne_topBlock h hJ, rfl⟩)

theorem mem_span_iff_forall_plucker_mem_wedgeSpan (hx : LinearIndependent K x) {k p : ℕ}
    (h : k + p = Fintype.card ι) (u : ι → K) :
    u ∈ Submodule.span K (x '' {j | (j : ℕ) < k}) ↔
      ∀ (ω : Fin p → ι → K) (b : Fin p), ω b = u → plucker p ω ∈ wedgeSpan k p x := by
  obtain ⟨f, hf⟩ := exists_apply_eq_ite_of_linearIndependent' hx
  rw [wedgeSpan_eq_ker hx hf h]
  exact mem_span_iff_forall_wedgeForms_eq_zero hx hf h u

theorem wedgeSpan_eq_wedgeSpan_iff {x' : Fin (Fintype.card ι) → ι → K}
    (hx : LinearIndependent K x) (hx' : LinearIndependent K x') {k p : ℕ}
    (h : k + p = Fintype.card ι) :
    wedgeSpan k p x = wedgeSpan k p x' ↔
      Submodule.span K (x '' {j | (j : ℕ) < k}) = Submodule.span K (x' '' {j | (j : ℕ) < k}) := by
  refine ⟨fun hW ↦ ?_, fun hW ↦ ?_⟩
  · ext u
    rw [mem_span_iff_forall_plucker_mem_wedgeSpan hx h, hW,
      mem_span_iff_forall_plucker_mem_wedgeSpan hx' h]
  ·
    have key : ∀ {y y' : Fin (Fintype.card ι) → ι → K}, LinearIndependent K y' →
        Submodule.span K (y '' {j | (j : ℕ) < k}) = Submodule.span K (y' '' {j | (j : ℕ) < k}) →
        wedgeSpan k p y ≤ wedgeSpan k p y' := fun {y y'} hy' hyy' ↦ by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨J, ⟨j, hjJ, hjk⟩, rfl⟩
      obtain ⟨b, hb⟩ := (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem J j).2 hjJ
      refine (mem_span_iff_forall_plucker_mem_wedgeSpan hy' h (y j)).1 ?_ _ b
        (by rw [Function.comp_apply, hb])
      rw [← hyy']
      exact Submodule.subset_span ⟨j, hjk, rfl⟩
    exact le_antisymm (key hx' hW) (key hx hW.symm)

theorem plucker_topBlock_notMem_wedgeSpan (hx : LinearIndependent K x) {k p : ℕ}
    (h : k + p = Fintype.card ι) :
    plucker p (x ∘ Set.powersetCard.ofFinEmbEquiv.symm (topBlock h)) ∉ wedgeSpan k p x := by
  classical
  obtain ⟨f, hf⟩ := exists_apply_eq_ite_of_linearIndependent' hx
  rw [wedgeSpan_eq_ker hx hf h, LinearMap.mem_ker, wedgeForms_plucker_eq_ite hf]
  simp

theorem finrank_wedgeSpan_add_one (hx : LinearIndependent K x) {k p : ℕ}
    (h : k + p = Fintype.card ι) :
    Module.finrank K (wedgeSpan k p x) + 1 = Fintype.card (Set.powersetCard ι p) := by
  classical
  obtain ⟨f, hf⟩ := exists_apply_eq_ite_of_linearIndependent' hx
  rw [wedgeSpan_eq_ker hx hf h]
  have hrange : LinearMap.range (wedgeForms f p (topBlock h)) = ⊤ := by
    refine LinearMap.range_eq_top.2 fun a ↦ ⟨a • plucker p (x ∘ Set.powersetCard.ofFinEmbEquiv.symm
      (topBlock h)), ?_⟩
    simp [wedgeForms_plucker_eq_ite hf]
  have := LinearMap.finrank_range_add_finrank_ker (wedgeForms f p (topBlock h))
  rw [hrange, finrank_top, Module.finrank_self, Module.finrank_fintype_fun_eq_card] at this
  omega

end Subspace

end exteriorPower

open exteriorPower

section Tests

example {K ι : Type*} [Field K] [Fintype ι] [LinearOrder ι] (l : Fin 2 → Dual K (ι → K))
    (y : Fin 2 → ι → K) :
    wedgeForm 2 l (plucker 2 y) = l 0 (y 0) * l 1 (y 1) - l 0 (y 1) * l 1 (y 0) := by
  rw [wedgeForm_plucker, Matrix.det_fin_two]
  rfl

private noncomputable def basis3 (j : Fin (Fintype.card (Fin 3))) : Fin 3 → ℚ :=
  Pi.basisFun ℚ (Fin 3) (Fin.cast (Fintype.card_fin 3) j)

private theorem linearIndependent_basis3 : LinearIndependent ℚ basis3 :=
  (Pi.basisFun ℚ (Fin 3)).linearIndependent.comp _ (Fin.cast_injective _)

example : plucker 2 ![basis3 0, basis3 1 + basis3 2] ∈ wedgeSpan 1 2 basis3 ∧
    plucker 2 ![basis3 1, basis3 2] ∉ wedgeSpan 1 2 basis3 := by
  have h : 1 + 2 = Fintype.card (Fin 3) := by simp
  refine ⟨(mem_span_iff_forall_plucker_mem_wedgeSpan linearIndependent_basis3 h (basis3 0)).1
    (Submodule.subset_span ⟨0, by simp, rfl⟩) _ 0 rfl, ?_⟩
  have htop :
      basis3 ∘ Set.powersetCard.ofFinEmbEquiv.symm (topBlock h) = ![basis3 1, basis3 2] := by
    rw [topBlock, Equiv.symm_apply_apply]
    funext a
    fin_cases a <;> rfl
  rw [← htop]
  exact plucker_topBlock_notMem_wedgeSpan linearIndependent_basis3 h

end Tests
