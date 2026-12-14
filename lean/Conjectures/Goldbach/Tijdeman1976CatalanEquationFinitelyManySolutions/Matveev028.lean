import Conjectures.Goldbach.Tijdeman1976CatalanEquationFinitelyManySolutions.Matveev004
import Conjectures.Goldbach.Tijdeman1976CatalanEquationFinitelyManySolutions.Matveev014
import Conjectures.Goldbach.Tijdeman1976CatalanEquationFinitelyManySolutions.Matveev026
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.LinearAlgebra.FreeModule.PID

/- Adapted from Javier Cobos del Álamo and the lean-matveev-theorem contributors.
Apache-2.0, https://www.apache.org/licenses/LICENSE-2.0
E. M. Matveev, An explicit lower bound for a homogeneous rational linear form
in the logarithms of algebraic numbers II (2000). Proof modules regrouped.
https://github.com/jcobosmeta/lean-matveev-theorem/tree/4ecdc9f1dc6bac40a7f61ca41f620b176704e550
-/

/- Matveev.SmallRelations -/
section
open Finset Height Module

namespace Matveev.SmallRelations

section Numerics

lemma numeric {r n : ℕ} (hr : 1 ≤ r) (hn : r + 1 ≤ n) :
    ((r : ℝ) + 2) ^ 2 / 4 * (5 / 6 * (1 + 2 / r)) ^ r ≤ 16 * n := by
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hr0 : (0 : ℝ) < r := by linarith
  have hnr : (r : ℝ) + 1 ≤ n := by exact_mod_cast hn
  
  have h1 : (1 + 2 / (r : ℝ)) ^ r ≤ 7.4 := by
    have h2 : (1 : ℝ) + 2 / r ≤ Real.exp (2 / r) := by
      have := Real.add_one_le_exp (2 / (r : ℝ))
      linarith
    have h3 : Real.exp (2 / (r : ℝ)) ^ r = Real.exp 1 ^ 2 := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
      congr 1
      field_simp
      norm_num
    have h4 := pow_le_pow_left₀ (by positivity) h2 r
    rw [h3] at h4
    have h5 := Real.exp_one_lt_d9
    have h6 := Real.exp_pos (1 : ℝ)
    nlinarith
  
  have h2 : 1 + (r : ℝ) * 0.2 ≤ 1.2 ^ r := by
    have := one_add_mul_le_pow (a := (0.2 : ℝ)) (by norm_num) r
    norm_num at this ⊢
    linarith
  have e : (5 / 6 * (1 + 2 / (r : ℝ))) ^ r * 1.2 ^ r = (1 + 2 / (r : ℝ)) ^ r := by
    rw [← mul_pow]
    congr 1
    ring
  set x := (5 / 6 * (1 + 2 / (r : ℝ))) ^ r with hx
  have hx0 : 0 ≤ x := by positivity
  have h3 : x * (1 + (r : ℝ) * 0.2) ≤ 7.4 :=
    (mul_le_mul_of_nonneg_left h2 hx0).trans (e.le.trans h1)
  have h4 : ((r : ℝ) + 2) ^ 2 / 4 * 7.4 ≤ 16 * (r + 1) * (1 + r * 0.2) := by nlinarith
  have h5 : 0 < 1 + (r : ℝ) * 0.2 := by positivity
  refine le_trans ?_ (by linarith : 16 * ((r : ℝ) + 1) ≤ 16 * n)
  refine le_of_mul_le_mul_right ?_ h5
  calc ((r : ℝ) + 2) ^ 2 / 4 * x * (1 + r * 0.2) = ((r : ℝ) + 2) ^ 2 / 4 * (x * (1 + r * 0.2)) := by
        ring
    _ ≤ ((r : ℝ) + 2) ^ 2 / 4 * 7.4 := mul_le_mul_of_nonneg_left h3 (by positivity)
    _ ≤ _ := h4

end Numerics

section Rank

lemma finrank_int_span {ι : Type*} [Finite ι] (v : ι → ℂ) :
    finrank ℤ (Submodule.span ℤ (Set.range v)) = finrank ℚ (Submodule.span ℚ (Set.range v)) := by
  have hfgZ : Module.Finite ℤ (Submodule.span ℤ (Set.range v)) :=
    Module.Finite.span_of_finite ℤ (Set.finite_range v)
  have hfgQ : Module.Finite ℚ (Submodule.span ℚ (Set.range v)) :=
    Module.Finite.span_of_finite ℚ (Set.finite_range v)
  apply le_antisymm
  · set b := Module.finBasis ℤ (Submodule.span ℤ (Set.range v)) with hb
    have h1 : LinearIndependent ℤ fun i ↦ (b i : ℂ) :=
      b.linearIndependent.map' (Submodule.subtype _) (Submodule.ker_subtype _)
    have h2 : LinearIndependent ℚ fun i ↦ (b i : ℂ) :=
      (LinearIndependent.iff_fractionRing ℤ ℚ).mp h1
    have hmem : ∀ i, (b i : ℂ) ∈ Submodule.span ℚ (Set.range v) := fun i ↦ by
      have : Submodule.span ℤ (Set.range v) ≤
          (Submodule.span ℚ (Set.range v)).restrictScalars ℤ :=
        Submodule.span_le.mpr Submodule.subset_span
      exact this (b i).2
    have h3 : LinearIndependent ℚ fun i ↦ (⟨b i, hmem i⟩ : Submodule.span ℚ (Set.range v)) :=
      LinearIndependent.of_comp (Submodule.subtype _) h2
    have := h3.fintype_card_le_finrank
    rwa [Fintype.card_fin] at this
  · obtain ⟨f, hf, -, hind⟩ := Submodule.exists_fun_fin_finrank_span_eq ℚ (Set.range v)
    have h1 : LinearIndependent ℤ f := (LinearIndependent.iff_fractionRing ℤ ℚ).mpr hind
    have h2 : LinearIndependent ℤ fun i ↦
        (⟨f i, Submodule.subset_span (hf i)⟩ : Submodule.span ℤ (Set.range v)) :=
      LinearIndependent.of_comp (Submodule.subtype _) h1
    have := h2.fintype_card_le_finrank
    rwa [Fintype.card_fin] at this

variable {ι : Type*} [Fintype ι]

def relGroup (ℓ : ι → ℂ) : AddSubgroup (ι → ℝ) :=
  { add_mem' := by
      rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
      refine ⟨add_mem ha hb, ?_⟩
      simp only [Pi.add_apply, Complex.ofReal_add, add_mul, sum_add_distrib, ha', hb', add_zero]
    carrier := {x | x ∈ intLattice ι ∧ ∑ j, (x j : ℂ) * ℓ j = 0}
    zero_mem' := ⟨zero_mem _, by simp⟩
    neg_mem' := by
      rintro a ⟨ha, ha'⟩
      refine ⟨neg_mem ha, ?_⟩
      simp only [Pi.neg_apply, Complex.ofReal_neg, neg_mul, sum_neg_distrib, ha', neg_zero] }

def castMap (ι : Type*) : (ι → ℤ) →ₗ[ℤ] (ι → ℝ) where
  toFun x j := x j
  map_add' x y := by ext j; simp
  map_smul' c x := by ext j; simp

omit [Fintype ι] in
lemma castMap_injective : Function.Injective (castMap ι) := by
  intro x y h
  funext j
  have := congrFun h j
  exact Int.cast_injective this

lemma finrank_relGroup (ℓ : ι → ℂ) :
    finrank ℝ (Submodule.span ℝ (relGroup ℓ : Set (ι → ℝ))) =
      Fintype.card ι - finrank ℚ (Submodule.span ℚ (Set.range ℓ)) := by
  classical
  
  set φ : (ι → ℤ) →ₗ[ℤ] ℂ := Fintype.linearCombination ℤ ℓ with hφ
  have hφa : ∀ x, φ x = ∑ j, (x j : ℂ) * ℓ j := fun x ↦ by
    rw [hφ, Fintype.linearCombination_apply]
    exact sum_congr rfl fun j _ ↦ zsmul_eq_mul _ _
  set M : Submodule ℤ (ι → ℝ) := (LinearMap.ker φ).map (castMap ι) with hM
  have hcar : (M : Set (ι → ℝ)) = relGroup ℓ := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      refine ⟨fun j ↦ ⟨y j, rfl⟩, ?_⟩
      have := LinearMap.mem_ker.mp hy
      rw [hφa] at this
      rw [← this]
      exact sum_congr rfl fun j _ ↦ by simp [castMap]
    · rintro ⟨hx, hx'⟩
      choose y hy using hx
      refine ⟨y, LinearMap.mem_ker.mpr ?_, ?_⟩
      · rw [hφa, ← hx']
        refine sum_congr rfl fun j _ ↦ ?_
        rw [hy j, Complex.ofReal_intCast]
      · funext j
        exact (hy j).symm
  have hspan : Submodule.span ℤ (relGroup ℓ : Set (ι → ℝ)) = M := by
    rw [← hcar, Submodule.span_eq]
  
  have hdisc : DiscreteTopology (Submodule.span ℤ (relGroup ℓ : Set (ι → ℝ))) := by
    have hle : Submodule.span ℤ (relGroup ℓ : Set (ι → ℝ)) ≤
        Submodule.span ℤ (Set.range (Pi.basisFun ℝ ι)) := by
      refine Submodule.span_le.mpr fun x hx ↦ ?_
      obtain ⟨hx, -⟩ := hx
      rw [SetLike.mem_coe, (Pi.basisFun ℝ ι).mem_span_iff_repr_mem ℤ]
      intro j
      obtain ⟨k, hk⟩ := hx j
      exact ⟨k, by simp [hk]⟩
    have h0 : DiscreteTopology (Submodule.span ℤ (Set.range (Pi.basisFun ℝ ι))) := inferInstance
    exact DiscreteTopology.of_subset h0 hle
  have h1 := Real.finrank_eq_int_finrank_of_discrete hdisc
  rw [Set.finrank, Set.finrank, hspan] at h1
  rw [h1, hM,
    ← (Submodule.equivMapOfInjective (castMap ι) castMap_injective (LinearMap.ker φ)).finrank_eq]
  have h2 := LinearMap.finrank_range_add_finrank_ker φ
  have h3 : LinearMap.range φ = Submodule.span ℤ (Set.range ℓ) :=
    Fintype.range_linearCombination ℤ ℓ
  rw [Module.finrank_fintype_fun_eq_card, h3, finrank_int_span] at h2
  omega

end Rank

variable {K : Type*} [Field K] [NumberField K]

theorem small_relations (σ : K →+* ℂ) {ι : Type*} [Fintype ι] (α : ι → K) (ℓ : ι → ℂ)
    (hℓ : ∀ j, Complex.exp (ℓ j) = σ (α j)) (hℓ0 : ∀ j, ℓ j ≠ 0)
    (A : ι → ℝ) (hA : ∀ j, logHeight₁ (α j) ≤ A j ∧ ‖ℓ j‖ ≤ A j)
    (r : ℕ) (hr : finrank ℚ (Submodule.span ℚ (Set.range ℓ)) = r)
    (hrn : r < Fintype.card ι) :
    ∃ (m : Fin (Fintype.card ι - r) → ι → ℤ) (X : Fin (Fintype.card ι - r) → ℝ),
      LinearIndependent ℤ m ∧ (∀ i, ∑ j, (m i j : ℂ) * ℓ j = 0) ∧
      (∀ i, 0 ≤ X i) ∧ (∀ i j, (|m i j| : ℝ) * A j ≤ X i) ∧
      ∏ i, X i ≤ Crel (Fintype.card ι) r (finrank ℚ K) * ∏ j, A j := by
  classical
  set n := Fintype.card ι with hn
  set D : ℝ := ((finrank ℚ K : ℕ) : ℝ) with hD
  have hD1 : 1 ≤ D := Nat.one_le_cast.mpr (finrank_pos (R := ℚ) (M := K))
  have hL : 0 ≤ Real.log D := Real.log_nonneg hD1
  set R := D ^ 3 * (1 + Real.log D) ^ 2 with hR
  have hR0 : 0 < R := by positivity
  have hA0 : ∀ j, 0 < A j := fun j ↦ (norm_pos_iff.mpr (hℓ0 j)).trans_le (hA j).2
  have hα := FracLattice.ne_zero_of_exp σ α ℓ hℓ
  have hn0 : 0 < n := by omega
  have hr1 : 1 ≤ r := by
    obtain ⟨j⟩ : Nonempty ι := Fintype.card_pos_iff.mp hn0
    by_contra hcon
    have h0 : finrank ℚ (Submodule.span ℚ (Set.range ℓ)) = 0 := by omega
    have hfg : Module.Finite ℚ (Submodule.span ℚ (Set.range ℓ)) :=
      Module.Finite.span_of_finite ℚ (Set.finite_range ℓ)
    have hbot := Submodule.finrank_eq_zero.mp h0
    have : ℓ j ∈ Submodule.span ℚ (Set.range ℓ) := Submodule.subset_span ⟨j, rfl⟩
    rw [hbot, Submodule.mem_bot] at this
    exact hℓ0 j this
  
  have hTfin : (⋃ j, Function.support fun v : AdmissibleAbsValues.nonarchAbsVal (K := K) ↦
      Real.log (v.val (α j))).Finite :=
    Set.finite_iUnion fun j ↦ FinNA.comp (hα j) (φ := Real.log) Real.log_one
  set T := hTfin.toFinset with hTdef
  have hT : ∀ v : AdmissibleAbsValues.nonarchAbsVal (K := K), v ∉ T → ∀ j, v.val (α j) = 1 := by
    intro v hv j
    by_contra hne
    refine hv (hTfin.mem_toFinset.mpr (Set.mem_iUnion.mpr ⟨j, ?_⟩))
    rw [Function.mem_support]
    exact Real.log_ne_zero_of_pos_of_ne_one (v.val.pos (hα j)) hne
  set u : ι → EuclideanSpace ℝ (NumberField.InfinitePlace K ⊕ (T ⊕ Unit)) :=
    fun j ↦ LogSpace.vec T (α j) (ℓ j).im with hu
  have hub : ∀ j, ‖u j‖ ^ 2 ≤ 9 / 4 * A j ^ 2 := fun j ↦
    LogSpace.norm_vec_sq_le T (hα j) (fun v hv ↦ hT v hv j) (ℓ j) (hA j).1 (hA j).2
  
  have hcomb : ∀ x : ι → ℤ, SmallKernel.comb u (fun j ↦ (x j : ℝ)) =
      LogSpace.vec T (∏ j, α j ^ x j) (∑ j, (x j : ℂ) * ℓ j).im := by
    intro x
    have hlog : ∀ v : AbsoluteValue K ℝ, Real.log (v (∏ j, α j ^ x j)) =
        ∑ j, (x j : ℝ) * Real.log (v (α j)) := by
      intro v
      rw [map_prod, Real.log_prod (fun j _ ↦ by
        rw [map_zpow₀]; exact zpow_ne_zero _ (v.pos (hα j)).ne')]
      refine sum_congr rfl fun j _ ↦ ?_
      rw [map_zpow₀, Real.log_zpow]
    ext c
    rw [SmallKernel.comb_apply, WithLp.ofLp_sum, Finset.sum_apply]
    rcases c with v | v | v
    · simp only [hu, LogSpace.vec, WithLp.ofLp_smul, Pi.smul_apply, Sum.elim_inl, smul_eq_mul, hlog,
        mul_sum]
      exact sum_congr rfl fun j _ ↦ by ring
    · simp only [hu, LogSpace.vec, WithLp.ofLp_smul, Pi.smul_apply, Sum.elim_inl, Sum.elim_inr,
        smul_eq_mul, hlog]
    · simp only [hu, LogSpace.vec, WithLp.ofLp_smul, Pi.smul_apply, Sum.elim_inr, smul_eq_mul,
        Complex.im_sum, sum_div]
      refine sum_congr rfl fun j _ ↦ ?_
      have : ((x j : ℂ) * ℓ j).im = (x j : ℝ) * (ℓ j).im := by
        rw [← Complex.ofReal_intCast, Complex.im_ofReal_mul]
      rw [this]
      ring
  have hexp : ∀ x : ι → ℤ, Complex.exp (∑ j, (x j : ℂ) * ℓ j) = σ (∏ j, α j ^ x j) := by
    intro x
    rw [Complex.exp_sum, map_prod]
    refine prod_congr rfl fun j _ ↦ ?_
    rw [Complex.exp_int_mul, hℓ j, map_zpow₀]
  have hprodT : ∀ x : ι → ℤ, ∀ v : AdmissibleAbsValues.nonarchAbsVal (K := K), v ∉ T →
      v.val (∏ j, α j ^ x j) = 1 := by
    intro x v hv
    rw [map_prod]
    refine prod_eq_one fun j _ ↦ ?_
    rw [map_zpow₀, hT v hv j, one_zpow]
  
  set Γ := relGroup ℓ with hΓdef
  have hΓ : Γ ≤ intLattice ι := fun x hx ↦ hx.1
  have hΓ0 : ∀ γ ∈ Γ, SmallKernel.comb u γ = 0 := by
    rintro γ ⟨hγ, hγ0⟩
    choose x hx using hγ
    obtain rfl : γ = fun j ↦ (x j : ℝ) := funext hx
    simp only [Complex.ofReal_intCast] at hγ0
    have h1 : ∏ j, α j ^ x j = 1 := by
      refine σ.injective ?_
      rw [← hexp, hγ0, Complex.exp_zero, map_one]
    rw [hcomb, hγ0, h1, ← norm_eq_zero, ← sq_eq_zero_iff, LogSpace.norm_vec_sq]
    simp
  set δ := √(0.9 / R) with hδdef
  have hδ : 0 < δ := Real.sqrt_pos.mpr (by positivity)
  have hδ2 : δ ^ 2 = 0.9 / R := Real.sq_sqrt (by positivity)
  have hsep : ∀ x ∈ intLattice ι, x ∉ Γ → δ ≤ ‖SmallKernel.comb u x‖ := by
    intro y hy hyΓ
    have hy' := hy
    choose x hx using hy
    obtain rfl : y = fun j ↦ (x j : ℝ) := funext hx
    have hne : ∑ j, (x j : ℂ) * ℓ j ≠ 0 := fun h0 ↦ hyΓ ⟨hy', by
      simp only [Complex.ofReal_intCast]; exact h0⟩
    rw [hcomb]
    refine Real.sqrt_le_iff.mpr ⟨norm_nonneg _, ?_⟩
    exact LogSpace.le_norm_vec_sq T σ (hprodT x) _ (hexp x) hne
  
  have hrank : finrank ℝ (Submodule.span ℝ (Γ : Set (ι → ℝ))) = n - r := by
    rw [hΓdef, finrank_relGroup, hr]
  have hrR : (1 : ℝ) ≤ r := by exact_mod_cast hr1
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  set ε := √(3 * n / 16 * ((r + 2) / r)) with hεdef
  have hε : 0 < ε := Real.sqrt_pos.mpr (by positivity)
  have hε2 : ε ^ 2 = 3 * n / 16 * ((r + 2) / r) := Real.sq_sqrt (by positivity)
  obtain ⟨m, hm, hmΓ, hP⟩ := SmallKernel.small_kernel A hA0 u hub hδ Γ hΓ hΓ0 hsep hrank hε
  rw [← hn, show n - (n - r) = r by omega] at hP
  have hmint : ∀ i j, ∃ k : ℤ, m i j = k := fun i ↦ (hmΓ i).1
  choose m' hm' using hmint
  refine ⟨m', fun i ↦ ‖fun j ↦ m i j * A j‖, ?_, fun i ↦ ?_, fun i ↦ norm_nonneg _, fun i j ↦ ?_, ?_⟩
  · have h1 : LinearIndependent ℤ m := hm.restrict_scalars (by
      intro a b hab
      simpa using hab)
    have h2 : m = fun i ↦ castMap ι (m' i) := by
      funext i j
      exact hm' i j
    rw [h2] at h1
    exact LinearIndependent.of_comp (castMap ι) h1
  · have h1 := (hmΓ i).2
    simp only [hm', Complex.ofReal_intCast] at h1
    exact h1
  · have h1 := norm_le_pi_norm (fun j ↦ m i j * A j) j
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hA0 j), hm'] at h1
    exact h1
  · set P := ∏ i, ‖fun j ↦ m i j * A j‖ with hPdef
    set Ω := ∏ j, A j with hΩdef
    have hΩ : 0 < Ω := prod_pos fun j _ ↦ hA0 j
    have e1 : 1 - 9 / 4 * (n : ℝ) / (12 * ε ^ 2) = 2 / (r + 2) := by
      rw [hε2]
      have : (r : ℝ) ≠ 0 := by positivity
      field_simp
      ring
    rw [e1] at hP
    have hP' : P ≤ (r + 2) / 2 * (2 * ε / δ) ^ r * Ω := by
      have h2 : (0 : ℝ) < 2 / (r + 2) := by positivity
      refine le_of_mul_le_mul_left ?_ h2
      refine hP.trans (le_of_eq ?_)
      field_simp
    refine hP'.trans (mul_le_mul_of_nonneg_right ?_ hΩ.le)
    have hlogD : Real.log (Real.exp 1 * D) = 1 + Real.log D := by
      rw [Real.log_mul (Real.exp_pos 1).ne' (by linarith), Real.log_exp]
    have e2 : (2 * ε / δ) ^ 2 = 5 / 6 * (1 + 2 / r) * (n * R) := by
      rw [div_pow, mul_pow, hδ2, hε2]
      field_simp
      ring
    have hCrel : Crel n r D = 4 * √n * √((n * R) ^ r) := by
      rw [Crel, hlogD]
    rw [hCrel]
    refine le_of_sq_le_sq ?_ (by positivity)
    have e3 : ((r + 2) / 2 * (2 * ε / δ) ^ r : ℝ) ^ 2 =
        ((r : ℝ) + 2) ^ 2 / 4 * (5 / 6 * (1 + 2 / r)) ^ r * (n * R) ^ r := by
      rw [mul_pow, ← pow_mul, mul_comm r 2, pow_mul, e2, mul_pow]
      ring
    have e4 : (4 * √(n : ℝ) * √((n * R) ^ r)) ^ 2 = 16 * n * (n * R) ^ r := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hnR.le, Real.sq_sqrt (by positivity)]
      norm_num
    rw [e3, e4]
    exact mul_le_mul_of_nonneg_right (numeric hr1 hrn) (by positivity)

end Matveev.SmallRelations
end

/- Matveev.ZeroLower -/
section
open MvPolynomial Finset Module

namespace Matveev.Zero

def expo (κ : Type*) [Fintype κ] [DecidableEq κ] (M : ℕ) : Finset (κ →₀ ℕ) :=
  (range (M + 1)).biUnion fun d ↦ finsuppAntidiag univ d

lemma mem_expo {κ : Type*} [Fintype κ] [DecidableEq κ] {M : ℕ} {m : κ →₀ ℕ} :
    m ∈ expo κ M ↔ m.degree ≤ M := by
  rw [expo, mem_biUnion]
  constructor
  · rintro ⟨d, hd, hm⟩
    rw [mem_finsuppAntidiag] at hm
    rw [Finsupp.degree_eq_sum, hm.1]
    exact Nat.lt_succ_iff.mp (mem_range.mp hd)
  · intro h
    refine ⟨m.degree, mem_range.mpr (Nat.lt_succ_of_le h), ?_⟩
    rw [mem_finsuppAntidiag]
    exact ⟨(Finsupp.degree_eq_sum m).symm, subset_univ _⟩

lemma card_expo (κ : Type*) [Fintype κ] [DecidableEq κ] (M : ℕ) :
    (expo κ M).card = (M + Fintype.card κ).choose (Fintype.card κ) := by
  have hdis : ∀ d ∈ range (M + 1), ∀ d' ∈ range (M + 1), d ≠ d' →
      Disjoint (finsuppAntidiag (univ : Finset κ) d) (finsuppAntidiag univ d') := by
    intro d _ d' _ hne
    rw [Finset.disjoint_left]
    intro m hm hm'
    rw [mem_finsuppAntidiag] at hm hm'
    exact hne (hm.1.symm.trans hm'.1)
  have hsum : ∀ M, ∑ d ∈ range (M + 1), (Fintype.card κ).multichoose d =
      (Fintype.card κ + 1).multichoose M := by
    intro M
    induction M with
    | zero => simp
    | succ M ih => rw [sum_range_succ, ih, Nat.multichoose_succ_succ, add_comm]
  rw [expo, card_biUnion hdis]
  simp only [card_finsuppAntidiag_nat_eq_multichoose, card_univ]
  rw [hsum, Nat.multichoose_eq]
  have e : Fintype.card κ + 1 + M - 1 = M + Fintype.card κ := by omega
  rw [e, Nat.choose_symm_add]

variable {ι : Type*} [Fintype ι]

lemma coeff_eq_zero_of_mem_sym {κ : Type*} [Fintype κ] [DecidableEq κ] (y : κ → R ι) {b : ι → ℤ}
    {p : Ideal (R ι)} (hp : p.IsPrime) (hy : ∀ j, y j ∈ p) (w : κ → ℂ × (ι → ℂ)) (hw : ∀ i, w i ∈ dirs b)
    (hne : ∀ i j, i ≠ j → der (w i) (y j) ∈ p) (heq : ∀ i, der (w i) (y i) ∉ p) {M : ℕ}
    (a : (κ →₀ ℕ) → R ι) (ha : ∀ m, a m ∈ p → a m = 0)
    (h : ∑ m ∈ expo κ M, a m * eval y (monomial m 1) ∈ sym b p M) : ∀ m ∈ expo κ M, a m = 0 := by
  have key : ∀ d ≤ M + 1, ∀ m, m.degree < d → a m = 0 := by
    intro d
    induction d with
    | zero => intro _ m hm; omega
    | succ d ih =>
      intro hd m hm
      have ih' := ih (by omega)
      rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | hmd
      · exact ih' m hlt
      
      set A : MvPolynomial κ (R ι) := ∑ m ∈ (expo κ M).filter (fun m ↦ m.degree = d), monomial m (a m) with hA
      have hAh : A.IsHomogeneous d := by
        refine IsHomogeneous.sum _ _ _ fun m hm ↦ ?_
        exact isHomogeneous_monomial _ (mem_filter.mp hm).2
      have hev : ∀ m (c : R ι), eval y (monomial m c) = c * eval y (monomial m 1) := fun m c ↦ by
        rw [eval_monomial, eval_monomial, one_mul]
      have hAe : eval y A = ∑ m ∈ (expo κ M).filter (fun m ↦ m.degree = d), a m * eval y (monomial m 1) := by
        rw [hA, map_sum]
        exact sum_congr rfl fun m _ ↦ hev m (a m)
      have hrest : ∑ m ∈ (expo κ M).filter (fun m ↦ ¬ m.degree = d), a m * eval y (monomial m 1) ∈ sym b p d := by
        refine sum_mem fun m hm ↦ ?_
        have hm2 := (mem_filter.mp hm).2
        rcases Nat.lt_or_ge m.degree d with hlt | hge
        · rw [ih' m hlt, zero_mul]; exact zero_mem _
        · refine pow_le_sym b p d (Ideal.mul_mem_left _ _ ?_)
          have h1 : eval y (monomial m 1) ∈ p ^ m.degree :=
            eval_mem_pow y hy (isHomogeneous_monomial _ rfl)
          exact Ideal.pow_le_pow_right (by omega) h1
      have hAmem : eval y A ∈ sym b p d := by
        have h1 := sym_anti b p (by omega : d ≤ M) h
        rw [← sum_filter_add_sum_filter_not (expo κ M) (fun m ↦ m.degree = d), ← hAe] at h1
        have h2 := sub_mem h1 hrest
        rwa [add_sub_cancel_right] at h2
      have h1 := coeff_mem y hp hy w hw hne heq d A hAh hAmem m
      have h2 : A.coeff m = a m := by
        rw [hA, coeff_sum, sum_eq_single m]
        · rw [coeff_monomial, ite_eq_left rfl]
        · intro m' _ hne'
          rw [coeff_monomial, ite_eq_right hne']
        · intro hnot
          exact absurd (mem_filter.mpr ⟨mem_expo.mpr (by omega), hmd⟩) hnot
      rw [h2] at h1
      exact ha m h1
  intro m hm
  exact key (M + 1) le_rfl m (Nat.lt_succ_of_le (mem_expo.mp hm))

theorem hd_lower {α : Type*} [Fintype α] {κ : Type*} [Fintype κ] (b : ι → ℤ) (p : α → Ideal (R ι))
    (hp : ∀ x, (p x).IsPrime) (hinc : ∀ x x', x ≠ x' → ¬ p x' ≤ p x) (y : α → κ → R ι)
    (hy : ∀ x j, y x j ∈ p x) (w : κ → ℂ × (ι → ℂ)) (hw : ∀ i, w i ∈ dirs b)
    (hne : ∀ x i j, i ≠ j → der (w i) (y x j) ∈ p x) (heq : ∀ x i, der (w i) (y x i) ∉ p x) (M : ℕ)
    (J : Ideal (R ι)) (hJ : ∀ x, J ≤ sym b (p x) M) :
    ∃ c : Option ι → ℕ, ∀ (T : Option ι → ℕ) (U : Submodule ℂ (R ι)), U ≤ box T →
      (∀ x, ∀ f ∈ U, f ∈ p x → f = 0) →
      Fintype.card α * (M + Fintype.card κ).choose (Fintype.card κ) * finrank ℂ U ≤ hd J (box (T + c)) := by
  classical
  
  have hsep : ∀ x, ∃ u : R ι, u ∉ p x ∧ ∀ x', x' ≠ x → u ∈ sym b (p x') M := by
    intro x
    have h1 : ∀ x', ∃ v : R ι, v ∉ p x ∧ (x' ≠ x → v ∈ p x') := by
      intro x'
      by_cases h : x' = x
      · exact ⟨1, fun hm ↦ (hp x).ne_top ((Ideal.eq_top_iff_one _).mpr hm), fun hn ↦ absurd h hn⟩
      · obtain ⟨v, hv, hvn⟩ := Set.not_subset.mp (hinc x x' (Ne.symm h))
        exact ⟨v, hvn, fun _ ↦ hv⟩
    choose v hv hv' using h1
    refine ⟨∏ x', v x' ^ (M + 1), fun hm ↦ ?_, fun x' hx' ↦ ?_⟩
    · obtain ⟨x', -, hx'⟩ := (Ideal.IsPrime.prod_mem_iff (hp := hp x)).mp hm
      exact hv x' ((hp x).mem_of_pow_mem _ hx')
    · rw [← mul_prod_erase univ _ (mem_univ x')]
      exact Ideal.mul_mem_right _ _ (pow_le_sym b (p x') M (Ideal.pow_mem_pow (hv' x' hx') _))
  choose u hu hu' using hsep
  
  set q : α × expo κ M → R ι := fun i ↦ u i.1 * eval (y i.1) (monomial i.2.1 1) with hq
  obtain ⟨c, hc⟩ := exists_mem_box_of_finset (univ : Finset (α × expo κ M)) q
  refine ⟨c, fun T U hU hUp ↦ ?_⟩
  have : FiniteDimensional ℂ U := Submodule.finiteDimensional_of_le hU
  set Ψ₀ : (α × expo κ M → U) →ₗ[ℂ] R ι :=
    { toFun := fun a ↦ ∑ i, (a i : R ι) * q i
      map_add' := fun a a' ↦ by
        simp only [Pi.add_apply, Submodule.coe_add, add_mul, sum_add_distrib]
      map_smul' := fun r a ↦ by
        simp only [Pi.smul_apply, Submodule.coe_smul, smul_mul_assoc, smul_sum, RingHom.id_apply] } with hΨ₀
  have hΨbox : ∀ a, Ψ₀ a ∈ box (T + c) := fun a ↦
    Submodule.sum_mem _ fun i _ ↦ mul_mem_box (hU (a i).2) (hc i (mem_univ i))
  set Ψ : (α × expo κ M → U) →ₗ[ℂ] ((box (T + c)).map (red J) : Submodule ℂ (R ι ⧸ J)) :=
    ((red J).comp Ψ₀).codRestrict _ (fun a ↦ ⟨Ψ₀ a, hΨbox a, rfl⟩) with hΨ
  have hinj : Function.Injective Ψ := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    have h1 : Ψ₀ a ∈ J := by
      rw [← red_eq_zero]
      exact congrArg Subtype.val ha
    
    have hx : ∀ x, ∀ m : expo κ M, a (x, m) = 0 := by
      intro x
      set a' : (κ →₀ ℕ) → R ι := fun m ↦ if h : m ∈ expo κ M then (a (x, ⟨m, h⟩) : R ι) else 0 with ha'
      have h2 := hJ x h1
      have h3 : Ψ₀ a = ∑ x', u x' * ∑ m : expo κ M, (a (x', m) : R ι) * eval (y x') (monomial m.1 1) := by
        show ∑ i, (a i : R ι) * q i = _
        rw [Fintype.sum_prod_type]
        refine sum_congr rfl fun x' _ ↦ ?_
        rw [mul_sum]
        exact sum_congr rfl fun m _ ↦ by rw [hq]; ring
      rw [h3, ← add_sum_erase univ _ (mem_univ x)] at h2
      have h4 : ∑ x' ∈ univ.erase x, u x' * ∑ m : expo κ M, (a (x', m) : R ι) * eval (y x') (monomial m.1 1) ∈
          sym b (p x) M :=
        sum_mem fun x' hx' ↦ Ideal.mul_mem_right _ _ (hu' x' x (ne_of_mem_erase hx').symm)
      have h5 := sub_mem h2 h4
      rw [add_sub_cancel_right] at h5
      have h6 := sym_saturated (hp x) (hu x) M _ h5
      have h7 : ∑ m : expo κ M, (a (x, m) : R ι) * eval (y x) (monomial m.1 1) =
          ∑ m ∈ expo κ M, a' m * eval (y x) (monomial m 1) := by
        rw [← sum_coe_sort (expo κ M)]
        refine sum_congr rfl fun m _ ↦ ?_
        rw [ha']
        simp only
        rw [dite_eq_left m.2]
      rw [h7] at h6
      have h8 := coeff_eq_zero_of_mem_sym (y x) (hp x) (hy x) w hw (hne x) (heq x) a' (fun m hm ↦ by
        by_cases h : m ∈ expo κ M
        · rw [ha'] at hm ⊢
          simp only [dite_eq_left h] at hm ⊢
          exact hUp x _ (a (x, ⟨m, h⟩)).2 hm
        · rw [ha']
          simp only [dite_eq_right h]) h6
      intro m
      have h9 := h8 m.1 m.2
      rw [ha'] at h9
      simp only [dite_eq_left m.2] at h9
      exact Subtype.ext h9
    funext i
    exact hx i.1 i.2
  have h1 := LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_pi_fintype] at h1
  simp only [sum_const, card_univ, Fintype.card_prod, Fintype.card_coe, smul_eq_mul, card_expo] at h1
  exact h1

end Matveev.Zero
end
