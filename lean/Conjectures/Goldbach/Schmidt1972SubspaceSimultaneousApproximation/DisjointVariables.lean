import Conjectures.Goldbach.Schmidt1972SubspaceSimultaneousApproximation.HeightPolynomial
import Mathlib.Algebra.MvPolynomial.Rename

/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Authors: Ralf Stephan
Released under the Apache License, Version 2.0. The complete license is included
at lean/Migrated/abc/.lean-packages/mathlib/LICENSE in this repository.
Modified for the Goldbach 4.36 toolchain from the following source revision.
https://github.com/rwst/Subspace-Theorems/tree/d12aa25a9725e8d28c1bfc018c664b7ceb8d35c5
-/

-- Adapted from DiophantineApproximation.DisjointVariables
section

noncomputable section

namespace Finsupp

open Height

variable {K : Type*} [Field K] {α β γ : Type*}

theorem restrict_ne_zero {x : α →₀ K} (hx : x ≠ 0) : (fun i : x.support ↦ x i.val) ≠ 0 := by
  obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hx
  exact Function.ne_iff.mpr ⟨⟨i, hi⟩, Finsupp.mem_support_iff.mp hi⟩

theorem iSup_apply_eq_iSup_mul_iSup {x : α →₀ K} {y : β →₀ K} {z : γ →₀ K} {e : α × β → γ}
    (hmul : ∀ p : α × β, z (e p) = x p.1 * y p.2) (hzero : ∀ c, c ∉ Set.range e → z c = 0)
    (v : AbsoluteValue K ℝ) :
    (⨆ c : γ, v (z c)) = (⨆ a : α, v (x a)) * ⨆ b : β, v (y b) := by
  have hx0 : (0 : ℝ) ≤ ⨆ a : α, v (x a) := Real.iSup_nonneg fun _ ↦ v.nonneg _
  have hy0 : (0 : ℝ) ≤ ⨆ b : β, v (y b) := Real.iSup_nonneg fun _ ↦ v.nonneg _
  refine le_antisymm (Real.iSup_le (fun c ↦ ?_) (by positivity)) ?_
  · rcases em (c ∈ Set.range e) with ⟨p, rfl⟩ | hc
    · rw [hmul p, map_mul]
      exact mul_le_mul (le_ciSup (bddAbove_range_apply x v) p.1)
        (le_ciSup (bddAbove_range_apply y v) p.2) (v.nonneg _) hx0
    · rw [hzero c hc, map_zero]
      positivity
  · rw [iSup_apply_eq_iSup_support x v, iSup_apply_eq_iSup_support y v,
      ← Real.iSup_fun_mul_eq_iSup_mul_iSup_of_nonneg v (fun i : x.support ↦ x i.val)
        (fun i : y.support ↦ y i.val)]
    refine Real.iSup_le (fun p ↦ ?_) (Real.iSup_nonneg fun _ ↦ v.nonneg _)
    rw [← hmul (p.1.val, p.2.val)]
    exact le_ciSup (bddAbove_range_apply z v) _

variable [AdmissibleAbsValues K]

theorem mulHeight_eq_mulHeight_mul_mulHeight {x : α →₀ K} {y : β →₀ K} {z : γ →₀ K}
    {e : α × β → γ} (he : Function.Injective e) (hmul : ∀ p : α × β, z (e p) = x p.1 * y p.2)
    (hzero : ∀ c, c ∉ Set.range e → z c = 0) (hx : x ≠ 0) (hy : y ≠ 0) :
    z.mulHeight = x.mulHeight * y.mulHeight := by
  have hinj : Function.Injective fun p : x.support × y.support ↦ e (p.1.val, p.2.val) := by
    intro p q h
    have h' := he h
    exact Prod.ext (Subtype.ext (congrArg Prod.fst h')) (Subtype.ext (congrArg Prod.snd h'))
  have hcov : ∀ c ∈ z.support,
      c ∈ Set.range fun p : x.support × y.support ↦ e (p.1.val, p.2.val) := by
    intro c hc
    have hc' : z c ≠ 0 := Finsupp.mem_support_iff.mp hc
    obtain ⟨p, rfl⟩ : c ∈ Set.range e := by
      by_contra h
      exact hc' (hzero c h)
    rw [hmul p] at hc'
    exact ⟨⟨⟨p.1, mem_support_iff.mpr (left_ne_zero_of_mul hc')⟩,
      ⟨p.2, mem_support_iff.mpr (right_ne_zero_of_mul hc')⟩⟩, rfl⟩
  have h1 : z.mulHeight
      = Height.mulHeight fun p : x.support × y.support ↦ z (e (p.1.val, p.2.val)) :=
    mulHeight_eq_mulHeight_comp z _ hinj hcov
  have h2 : (fun p : x.support × y.support ↦ z (e (p.1.val, p.2.val)))
      = fun p : x.support × y.support ↦ x p.1.val * y p.2.val :=
    funext fun p ↦ hmul _
  have h3 : Height.mulHeight (fun p : x.support × y.support ↦ x p.1.val * y p.2.val)
      = Height.mulHeight (fun i : x.support ↦ x i.val)
        * Height.mulHeight (fun i : y.support ↦ y i.val) :=
    Height.mulHeight_fun_mul_eq (restrict_ne_zero hx) (restrict_ne_zero hy)
  rw [h1, h2, h3, ← mulHeight_eq_mulHeight_subtype x (Finset.Subset.refl _),
    ← mulHeight_eq_mulHeight_subtype y (Finset.Subset.refl _)]

theorem logHeight_eq_logHeight_add_logHeight {x : α →₀ K} {y : β →₀ K} {z : γ →₀ K}
    {e : α × β → γ} (he : Function.Injective e) (hmul : ∀ p : α × β, z (e p) = x p.1 * y p.2)
    (hzero : ∀ c, c ∉ Set.range e → z c = 0) (hx : x ≠ 0) (hy : y ≠ 0) :
    z.logHeight = x.logHeight + y.logHeight := by
  rw [logHeight_eq, logHeight_eq, logHeight_eq,
    mulHeight_eq_mulHeight_mul_mulHeight he hmul hzero hx hy,
    Real.log_mul (mulHeight_ne_zero x) (mulHeight_ne_zero y)]

end Finsupp

namespace Finsupp

variable {M : Type*} [AddCommMonoid M] {α β : Type*}

theorem mapDomain_inl_apply_inr (m : α →₀ M) (b : β) :
    Finsupp.mapDomain (Sum.inl : α → α ⊕ β) m (Sum.inr b) = 0 :=
  Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨a, ha⟩; simp at ha)

theorem mapDomain_inr_apply_inl (n : β →₀ M) (a : α) :
    Finsupp.mapDomain (Sum.inr : β → α ⊕ β) n (Sum.inl a) = 0 :=
  Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨b, hb⟩; simp at hb)

theorem sumElim_eq_mapDomain_add (m : α →₀ M) (n : β →₀ M) :
    Finsupp.sumElim m n
      = Finsupp.mapDomain (Sum.inl : α → α ⊕ β) m + Finsupp.mapDomain (Sum.inr : β → α ⊕ β) n := by
  ext c
  cases c with
  | inl a =>
      rw [Finsupp.add_apply, Finsupp.mapDomain_apply_of_injective Sum.inl_injective,
        mapDomain_inr_apply_inl, add_zero]
      rfl
  | inr b =>
      rw [Finsupp.add_apply, Finsupp.mapDomain_apply_of_injective Sum.inr_injective,
        mapDomain_inl_apply_inr, zero_add]
      rfl

theorem sumElim_inj {m m' : α →₀ M} {n n' : β →₀ M}
    (h : Finsupp.sumElim m n = Finsupp.sumElim m' n') : m = m' ∧ n = n' :=
  ⟨by ext a; exact congrArg (fun t : α ⊕ β →₀ M ↦ t (Sum.inl a)) h,
    by ext b; exact congrArg (fun t : α ⊕ β →₀ M ↦ t (Sum.inr b)) h⟩

theorem sumElim_injective :
    Function.Injective fun p : (α →₀ M) × (β →₀ M) ↦ Finsupp.sumElim p.1 p.2 :=
  fun _ _ h ↦ Prod.ext (sumElim_inj h).1 (sumElim_inj h).2

theorem sumElim_surjective :
    Function.Surjective fun p : (α →₀ M) × (β →₀ M) ↦ Finsupp.sumElim p.1 p.2 := by
  intro k
  refine ⟨⟨k.comapDomain Sum.inl Sum.inl_injective.injOn,
    k.comapDomain Sum.inr Sum.inr_injective.injOn⟩, ?_⟩
  ext c
  cases c <;> simp

end Finsupp

namespace MvPolynomial

open Height

variable {σ τ υ : Type*}

section Coeff

variable {R : Type*} [CommSemiring R]

theorem coeff_sumElim_rename_mul_rename (f : MvPolynomial σ R) (g : MvPolynomial τ R)
    (m : σ →₀ ℕ) (n : τ →₀ ℕ) :
    (rename Sum.inl f * rename Sum.inr g).coeff (Finsupp.sumElim m n) = f.coeff m * g.coeff n := by
  classical
  have hsum : Finsupp.mapDomain (Sum.inl : σ → σ ⊕ τ) m
      + Finsupp.mapDomain (Sum.inr : τ → σ ⊕ τ) n = Finsupp.sumElim m n :=
    (Finsupp.sumElim_eq_mapDomain_add m n).symm
  have key : ∀ p ∈ Finset.antidiagonal (Finsupp.sumElim m n),
      p ≠ (Finsupp.mapDomain (Sum.inl : σ → σ ⊕ τ) m,
        Finsupp.mapDomain (Sum.inr : τ → σ ⊕ τ) n) →
      (rename Sum.inl f).coeff p.1 * (rename Sum.inr g).coeff p.2 = 0 := by
    intro p hp hne
    rw [Finset.mem_antidiagonal] at hp
    by_contra hc
    obtain ⟨u, hu, -⟩ := coeff_rename_ne_zero (Sum.inl : σ → σ ⊕ τ) f p.1 (left_ne_zero_of_mul hc)
    obtain ⟨w, hw, -⟩ := coeff_rename_ne_zero (Sum.inr : τ → σ ⊕ τ) g p.2 (right_ne_zero_of_mul hc)
    rw [← hu, ← hw, ← Finsupp.sumElim_eq_mapDomain_add] at hp
    obtain ⟨rfl, rfl⟩ := Finsupp.sumElim_inj hp
    exact hne (Prod.ext hu.symm hw.symm)
  rw [coeff_mul, Finset.sum_eq_single_of_mem
      (f := fun p : (σ ⊕ τ →₀ ℕ) × (σ ⊕ τ →₀ ℕ) ↦
        (rename Sum.inl f).coeff p.1 * (rename Sum.inr g).coeff p.2)
      _ (Finset.mem_antidiagonal.mpr hsum) key,
    coeff_rename_mapDomain _ Sum.inl_injective, coeff_rename_mapDomain _ Sum.inr_injective]

theorem coeff_ne_zero_of_ne_zero {p : MvPolynomial σ R} (hp : p ≠ 0) : p.coeff ≠ 0 :=
  fun h ↦ hp (MvPolynomial.ext _ _ fun m ↦ by rw [h]; simp)

theorem rename_mul_rename_eq_rename_sumElim {u : σ → υ} {w : τ → υ} (f : MvPolynomial σ R)
    (g : MvPolynomial τ R) :
    rename u f * rename w g = rename (Sum.elim u w) (rename Sum.inl f * rename Sum.inr g) := by
  rw [map_mul, rename_rename, rename_rename, Sum.elim_comp_inl, Sum.elim_comp_inr]

theorem sumElim_injective_of_disjoint {u : σ → υ} {w : τ → υ} (hu : Function.Injective u)
    (hw : Function.Injective w) (hd : Disjoint (Set.range u) (Set.range w)) :
    Function.Injective (Sum.elim u w) :=
  Sum.elim_injective.mpr ⟨hu, hw, fun a b h ↦ Set.disjoint_left.mp hd ⟨a, rfl⟩ ⟨b, h.symm⟩⟩

end Coeff

section LocalFactor

variable {K : Type*} [Field K]

theorem iSup_coeff_rename_inl_mul_rename_inr (f : MvPolynomial σ K) (g : MvPolynomial τ K)
    (v : AbsoluteValue K ℝ) :
    (⨆ k : σ ⊕ τ →₀ ℕ, v ((rename Sum.inl f * rename Sum.inr g).coeff k))
      = (⨆ m : σ →₀ ℕ, v (f.coeff m)) * ⨆ n : τ →₀ ℕ, v (g.coeff n) :=
  Finsupp.iSup_apply_eq_iSup_mul_iSup (x := f.coeff) (y := g.coeff)
    (z := (rename Sum.inl f * rename Sum.inr g).coeff)
    (e := fun p : (σ →₀ ℕ) × (τ →₀ ℕ) ↦ Finsupp.sumElim p.1 p.2)
    (fun p ↦ coeff_sumElim_rename_mul_rename f g p.1 p.2)
    (fun c hc ↦ absurd (Finsupp.sumElim_surjective c) (by simpa using hc)) v

theorem iSup_coeff_rename_of_injective {e : σ → τ} (he : Function.Injective e)
    (v : AbsoluteValue K ℝ) (P : MvPolynomial σ K) :
    (⨆ d : τ →₀ ℕ, v ((rename e P).coeff d)) = ⨆ m : σ →₀ ℕ, v (P.coeff m) := by
  refine le_antisymm (Real.iSup_le (fun d ↦ ?_) (Real.iSup_nonneg fun _ ↦ v.nonneg _))
    (Real.iSup_le (fun m ↦ ?_) (Real.iSup_nonneg fun _ ↦ v.nonneg _))
  · rcases eq_or_ne ((rename e P).coeff d) 0 with h | h
    · rw [h, map_zero]
      exact Real.iSup_nonneg fun _ ↦ v.nonneg _
    · obtain ⟨u, rfl, -⟩ := coeff_rename_ne_zero e P d h
      rw [coeff_rename_mapDomain e he P u]
      exact le_ciSup (Finsupp.bddAbove_range_apply P.coeff v) u
  · rw [← coeff_rename_mapDomain e he P m]
    exact le_ciSup (Finsupp.bddAbove_range_apply (rename e P).coeff v) _

theorem iSup_coeff_rename_mul_rename_of_disjoint {u : σ → υ} {w : τ → υ}
    (hu : Function.Injective u) (hw : Function.Injective w)
    (hd : Disjoint (Set.range u) (Set.range w)) (f : MvPolynomial σ K) (g : MvPolynomial τ K)
    (v : AbsoluteValue K ℝ) :
    (⨆ k : υ →₀ ℕ, v ((rename u f * rename w g).coeff k))
      = (⨆ m : σ →₀ ℕ, v (f.coeff m)) * ⨆ n : τ →₀ ℕ, v (g.coeff n) := by
  rw [rename_mul_rename_eq_rename_sumElim,
    iSup_coeff_rename_of_injective (sumElim_injective_of_disjoint hu hw hd),
    iSup_coeff_rename_inl_mul_rename_inr]

end LocalFactor

section Height

variable {K : Type*} [Field K] [AdmissibleAbsValues K]

theorem mulHeight_rename_inl_mul_rename_inr {f : MvPolynomial σ K} {g : MvPolynomial τ K}
    (hf : f ≠ 0) (hg : g ≠ 0) :
    (rename Sum.inl f * rename Sum.inr g).mulHeight = f.mulHeight * g.mulHeight := by
  change Finsupp.mulHeight (rename Sum.inl f * rename Sum.inr g).coeff
    = Finsupp.mulHeight f.coeff * Finsupp.mulHeight g.coeff
  exact Finsupp.mulHeight_eq_mulHeight_mul_mulHeight
    (e := fun p : (σ →₀ ℕ) × (τ →₀ ℕ) ↦ Finsupp.sumElim p.1 p.2) Finsupp.sumElim_injective
    (fun p ↦ coeff_sumElim_rename_mul_rename f g p.1 p.2)
    (fun c hc ↦ absurd (Finsupp.sumElim_surjective c) (by simpa using hc))
    (coeff_ne_zero_of_ne_zero hf) (coeff_ne_zero_of_ne_zero hg)

theorem logHeight_rename_inl_mul_rename_inr {f : MvPolynomial σ K} {g : MvPolynomial τ K}
    (hf : f ≠ 0) (hg : g ≠ 0) :
    (rename Sum.inl f * rename Sum.inr g).logHeight = f.logHeight + g.logHeight := by
  rw [logHeight_eq_log_mulHeight, logHeight_eq_log_mulHeight, logHeight_eq_log_mulHeight,
    mulHeight_rename_inl_mul_rename_inr hf hg,
    Real.log_mul (mulHeight_ne_zero f) (mulHeight_ne_zero g)]

theorem mulHeight_rename_of_injective {e : σ → τ} (he : Function.Injective e)
    (P : MvPolynomial σ K) : (rename e P).mulHeight = P.mulHeight := by
  have hinj : Function.Injective fun m : P.coeff.support ↦ Finsupp.mapDomain e m.val :=
    fun m n h ↦ Subtype.ext (Finsupp.mapDomain_injective he h)
  have hcov : ∀ d ∈ (rename e P).coeff.support,
      d ∈ Set.range fun m : P.coeff.support ↦ Finsupp.mapDomain e m.val := by
    intro d hd
    obtain ⟨u, hu, hu0⟩ := coeff_rename_ne_zero e P d (Finsupp.mem_support_iff.mp hd)
    exact ⟨⟨u, Finsupp.mem_support_iff.mpr hu0⟩, hu⟩
  have hfun : (fun m : P.coeff.support ↦ (rename e P).coeff (Finsupp.mapDomain e m.val))
      = fun m : P.coeff.support ↦ P.coeff m.val :=
    funext fun m ↦ coeff_rename_mapDomain e he P m.val
  change Finsupp.mulHeight (rename e P).coeff = Finsupp.mulHeight P.coeff
  rw [Finsupp.mulHeight_eq_mulHeight_comp _ _ hinj hcov, hfun,
    Finsupp.mulHeight_eq_mulHeight_subtype P.coeff (Finset.Subset.refl _)]

theorem logHeight_rename_of_injective {e : σ → τ} (he : Function.Injective e)
    (P : MvPolynomial σ K) : (rename e P).logHeight = P.logHeight :=
  congrArg Real.log (mulHeight_rename_of_injective he P)

theorem mulHeight_rename_mul_rename_of_disjoint {u : σ → υ} {w : τ → υ}
    (hu : Function.Injective u) (hw : Function.Injective w)
    (hd : Disjoint (Set.range u) (Set.range w)) {f : MvPolynomial σ K} {g : MvPolynomial τ K}
    (hf : f ≠ 0) (hg : g ≠ 0) :
    (rename u f * rename w g).mulHeight = f.mulHeight * g.mulHeight := by
  rw [rename_mul_rename_eq_rename_sumElim,
    mulHeight_rename_of_injective (sumElim_injective_of_disjoint hu hw hd),
    mulHeight_rename_inl_mul_rename_inr hf hg]

theorem logHeight_rename_mul_rename_of_disjoint {u : σ → υ} {w : τ → υ}
    (hu : Function.Injective u) (hw : Function.Injective w)
    (hd : Disjoint (Set.range u) (Set.range w)) {f : MvPolynomial σ K} {g : MvPolynomial τ K}
    (hf : f ≠ 0) (hg : g ≠ 0) :
    (rename u f * rename w g).logHeight = f.logHeight + g.logHeight := by
  rw [logHeight_eq_log_mulHeight, logHeight_eq_log_mulHeight, logHeight_eq_log_mulHeight,
    mulHeight_rename_mul_rename_of_disjoint hu hw hd hf hg,
    Real.log_mul (mulHeight_ne_zero f) (mulHeight_ne_zero g)]

end Height

end MvPolynomial

section Examples

open Height MvPolynomial

private theorem zero_ne_single_one : (0 : Unit →₀ ℕ) ≠ Finsupp.single () 1 :=
  fun h ↦ by simpa using h.symm

private theorem mulHeight_X_add_C_unit (a : ℚ) :
    (X () + C a : MvPolynomial Unit ℚ).mulHeight = Height.mulHeight₁ a := by
  have h01 := zero_ne_single_one
  have hinj : Function.Injective (![0, Finsupp.single () 1] : Fin 2 → (Unit →₀ ℕ)) := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all
  have hcov : ∀ k ∈ (X () + C a : MvPolynomial Unit ℚ).coeff.support,
      k ∈ Set.range (![0, Finsupp.single () 1] : Fin 2 → (Unit →₀ ℕ)) := by
    intro k hk
    by_cases h0 : (0 : Unit →₀ ℕ) = k
    · exact ⟨0, by simp [h0]⟩
    by_cases h1 : (Finsupp.single () 1 : Unit →₀ ℕ) = k
    · exact ⟨1, by simp [h1]⟩
    · exact absurd (by simp [coeff_X, coeff_C, h0, h1]) (Finsupp.mem_support_iff.mp hk)
  have hfun : (fun i : Fin 2 ↦ (X () + C a : MvPolynomial Unit ℚ).coeff
      (![0, Finsupp.single () 1] i)) = ![a, 1] := by
    funext i
    fin_cases i <;> simp [coeff_X, coeff_C, h01, Ne.symm h01]
  change Finsupp.mulHeight (X () + C a : MvPolynomial Unit ℚ).coeff = Height.mulHeight₁ a
  rw [Finsupp.mulHeight_eq_mulHeight_comp _ _ hinj hcov, hfun,
    ← Height.mulHeight₁_eq_mulHeight]

example {σ τ R : Type*} [CommSemiring R] (f : MvPolynomial σ R) (g : MvPolynomial τ R)
    (m : σ →₀ ℕ) (n : τ →₀ ℕ) :
    (rename Sum.inl f * rename Sum.inr g).coeff (Finsupp.sumElim m n) = f.coeff m * g.coeff n :=
  coeff_sumElim_rename_mul_rename f g m n

example {σ τ K : Type*} [Field K] (f : MvPolynomial σ K) (g : MvPolynomial τ K)
    (v : AbsoluteValue K ℝ) :
    (⨆ k : σ ⊕ τ →₀ ℕ, v ((rename Sum.inl f * rename Sum.inr g).coeff k))
      = (⨆ m : σ →₀ ℕ, v (f.coeff m)) * ⨆ n : τ →₀ ℕ, v (g.coeff n) :=
  iSup_coeff_rename_inl_mul_rename_inr f g v

example {σ τ K : Type*} [Field K] [AdmissibleAbsValues K] {f : MvPolynomial σ K}
    {g : MvPolynomial τ K} (hf : f ≠ 0) (hg : g ≠ 0) :
    (rename Sum.inl f * rename Sum.inr g).mulHeight = f.mulHeight * g.mulHeight :=
  mulHeight_rename_inl_mul_rename_inr hf hg

example : ((rename Sum.inl (X () + C 2 : MvPolynomial Unit ℚ)) *
    rename Sum.inr (X () + C 3 : MvPolynomial Unit ℚ)).mulHeight = 6 := by
  have h2 : (X () + C 2 : MvPolynomial Unit ℚ).mulHeight = 2 := by
    rw [mulHeight_X_add_C_unit]
    simpa using Rat.mulHeight₁_natCast 2
  have h3 : (X () + C 3 : MvPolynomial Unit ℚ).mulHeight = 3 := by
    rw [mulHeight_X_add_C_unit]
    simpa using Rat.mulHeight₁_natCast 3
  have hne2 : (X () + C 2 : MvPolynomial Unit ℚ) ≠ 0 := by
    intro h
    rw [h, MvPolynomial.mulHeight_zero] at h2
    norm_num at h2
  have hne3 : (X () + C 3 : MvPolynomial Unit ℚ) ≠ 0 := by
    intro h
    rw [h, MvPolynomial.mulHeight_zero] at h3
    norm_num at h3
  rw [mulHeight_rename_inl_mul_rename_inr hne2 hne3, h2, h3]
  norm_num

example : ((rename Sum.inl (0 : MvPolynomial Unit ℚ)) *
      rename Sum.inr (X () + C 2 : MvPolynomial Unit ℚ)).mulHeight = 1 ∧
    (0 : MvPolynomial Unit ℚ).mulHeight * (X () + C 2 : MvPolynomial Unit ℚ).mulHeight = 2 := by
  refine ⟨by rw [map_zero, zero_mul, MvPolynomial.mulHeight_zero], ?_⟩
  rw [MvPolynomial.mulHeight_zero, one_mul, mulHeight_X_add_C_unit]
  simpa using Rat.mulHeight₁_natCast 2

example : ((X () + 1 : MvPolynomial Unit ℚ) * (X () + 1)).coeff (Finsupp.single () 1) = 2 ∧
    (X () + 1 : MvPolynomial Unit ℚ).coeff (Finsupp.single () 1) *
      (X () + 1 : MvPolynomial Unit ℚ).coeff (Finsupp.single () 1) = 1 := by
  have h01 := zero_ne_single_one
  have h21 : (Finsupp.single () 2 : Unit →₀ ℕ) ≠ Finsupp.single () 1 := by
    intro h
    have h' := congrArg (fun t : Unit →₀ ℕ ↦ t ()) h
    simp at h'
  refine ⟨?_, by simp [coeff_X, coeff_one, h01]⟩
  have h : (X () + 1 : MvPolynomial Unit ℚ) * (X () + 1)
      = monomial (Finsupp.single () 2) 1 + (X () + X ()) + 1 := by
    rw [← X_pow_eq_monomial]
    ring
  rw [h]
  simp [coeff_monomial, coeff_X, coeff_one, h01, h21]
  norm_num

end Examples

end
