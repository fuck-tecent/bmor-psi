import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.RingTheory.DedekindDomain.Different

/-! Trace pairing for a fractional ideal in raw (unscaled) mixed coordinates.
The complex coordinates of the real dual have weight two and are conjugated. -/
noncomputable section
open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding Algebra Module
open scoped nonZeroDivisors Classical ComplexConjugate
namespace Fermat519.Mixed

variable {K : Type*} [Field K] [NumberField K]

def trArch (x : mixedSpace K) : ℝ :=
  (∑ w, x.1 w) + ∑ w, 2 * (x.2 w).re

theorem trArch_eq (x : K) : trArch (mixedEmbedding K x) = (trace ℚ K x : ℝ) := by
  have h : ((trace ℚ K x : ℚ) : ℝ) = ∑ σ : K →+* ℂ, (σ x).re := by
    have h' := congrArg Complex.re (trace_eq_sum_embeddings (K := ℚ) ℂ (x := x))
    rw [Complex.re_sum] at h'
    rw [← Fintype.sum_equiv (RingHom.equivRatAlgHom K ℂ) (fun f => (f x).re)
      (fun φ => (φ x).re) (fun _ => rfl)] at h'
    simpa using h'
  rw [h, ← Finset.univ.sum_fiberwise (fun σ : K →+* ℂ => InfinitePlace.mk σ)]
  have hf (w : InfinitePlace K) : ∑ σ ∈ Finset.univ.filter (fun σ : K →+* ℂ =>
      InfinitePlace.mk σ = w), (σ x).re = (w.mult : ℝ) * (w.embedding x).re := by
    have he (σ : K →+* ℂ) (hσ : σ ∈ Finset.univ.filter (fun σ : K →+* ℂ =>
        InfinitePlace.mk σ = w)) : (σ x).re = (w.embedding x).re := by
      rw [← (Finset.mem_filter.mp hσ).2]
      rcases embedding_mk_eq σ with h | h
      · rw [h]
      · rw [h, ComplexEmbedding.conjugate_coe_eq, Complex.conj_re]
    rw [Finset.sum_congr rfl he, Finset.sum_const, card_filter_mk_eq, nsmul_eq_mul]
  simp_rw [hf]
  rw [sum_eq_sum_add_sum]
  unfold trArch
  congr 1
  · refine Finset.sum_congr rfl fun w _ => ?_
    rw [mixedEmbedding_apply_isReal, mult_isReal, Nat.cast_one, one_mul,
      ← embedding_of_isReal_apply w.prop, Complex.ofReal_re]
  · refine Finset.sum_congr rfl fun w _ => ?_
    rw [mixedEmbedding_apply_isComplex, mult_isComplex, Nat.cast_ofNat]

def dot (x y : mixedSpace K) : ℝ :=
  (∑ w, x.1 w * y.1 w) + ∑ w, (x.2 w * conj (y.2 w)).re

def dualCoord (y : mixedSpace K) : mixedSpace K :=
  (y.1, fun w => 2 * conj (y.2 w))

theorem dot_dualCoord (x y : mixedSpace K) : dot x (dualCoord y) = trArch (x*y) := by
  unfold dot trArch dualCoord
  dsimp
  congr 1
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [map_mul, map_ofNat, starRingEnd_self_apply, mul_left_comm, two_mul, Complex.add_re, two_mul]

theorem dot_trace (x y : K) :
    dot (mixedEmbedding K x) (dualCoord (mixedEmbedding K y)) = (trace ℚ K (x*y) : ℝ) := by
  rw [dot_dualCoord, ← map_mul, trArch_eq]

theorem pairing (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (i j : Free.ChooseBasisIndex ℤ (I : Submodule (𝓞 K) K)) :
    dot (fractionalIdealLatticeBasis K I i)
      (dualCoord (mixedEmbedding K ((basisOfFractionalIdeal K I).traceDual j))) =
      if i = j then 1 else 0 := by
  rw [fractionalIdealLatticeBasis_apply, dot_trace, Basis.trace_mul_traceDual]
  split <;> simp

theorem traceDual_span (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    ((FractionalIdeal.dual ℤ ℚ I.val : FractionalIdeal (𝓞 K)⁰ K) :
      Submodule (𝓞 K) K).restrictScalars ℤ =
      Submodule.span ℤ (Set.range (basisOfFractionalIdeal K I).traceDual) := by
  rw [FractionalIdeal.coeToSubmodule_dual ℤ ℚ I.ne_zero]
  apply Submodule.traceDual_span_of_basis
  ext x
  exact (mem_span_basisOfFractionalIdeal K (I := I) (x := x)).symm


abbrev Idx (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :=
  Free.ChooseBasisIndex ℤ (I : Submodule (𝓞 K) K)

def dualI (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : (FractionalIdeal (𝓞 K)⁰ K)ˣ :=
  Units.mk0 _ (FractionalIdeal.dual_ne_zero ℤ ℚ I.ne_zero)

theorem dualI_formula (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    (dualI I).val = (differentIdeal ℤ (𝓞 K) : FractionalIdeal (𝓞 K)⁰ K)⁻¹ * I.val⁻¹ := by
  rw [coeIdeal_differentIdeal ℤ ℚ K, inv_inv]
  exact FractionalIdeal.dual_eq_mul_inv ℤ ℚ I.val

def dualElem (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (m : Idx I → ℤ) : K :=
  (basisOfFractionalIdeal K I).traceDual.equivFun.symm (fun i => (m i : ℚ))

@[simp] theorem dual_repr (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (m : Idx I → ℤ) (i : Idx I) :
    (basisOfFractionalIdeal K I).traceDual.repr (dualElem I m) i = m i := by
  rw [← Module.Basis.equivFun_apply, dualElem, LinearEquiv.apply_symm_apply]

theorem dualElem_mem (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (m : Idx I → ℤ) :
    dualElem I m ∈ (dualI I : Set K) := by
  change dualElem I m ∈ ((FractionalIdeal.dual ℤ ℚ I.val :
    FractionalIdeal (𝓞 K)⁰ K) : Submodule (𝓞 K) K).restrictScalars ℤ
  rw [traceDual_span, Module.Basis.mem_span_iff_repr_mem]
  intro i
  exact ⟨m i, by rw [dual_repr];simp⟩

def dualEquiv (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    (Idx I → ℤ) ≃ (dualI I : Submodule (𝓞 K) K) :=
  Equiv.ofBijective (fun m => ⟨dualElem I m, dualElem_mem I m⟩) (by
    constructor
    · intro x y h
      have h' : dualElem I x = dualElem I y := congrArg Subtype.val h
      ext i
      have : (x i : ℚ) = y i := by rw [← dual_repr I x i, h', dual_repr]
      exact_mod_cast this
    · intro v
      have hv : v.val ∈ ((FractionalIdeal.dual ℤ ℚ I.val :
          FractionalIdeal (𝓞 K)⁰ K) : Submodule (𝓞 K) K).restrictScalars ℤ := v.property
      rw [traceDual_span, Module.Basis.mem_span_iff_repr_mem] at hv
      choose n hn using hv
      refine ⟨n, Subtype.ext ?_⟩
      change dualElem I n = v.val
      apply (basisOfFractionalIdeal K I).traceDual.equivFun.injective
      funext i
      rw [Module.Basis.equivFun_apply,dual_repr]
      simpa using hn i)

theorem dual_dot (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (m : Idx I → ℤ) (i : Idx I) :
    dot (fractionalIdealLatticeBasis K I i)
      (dualCoord (mixedEmbedding K (dualElem I m))) = m i := by
  rw [fractionalIdealLatticeBasis_apply, dot_trace, mul_comm]
  have h := dual_repr I m i
  rw [Module.Basis.traceDual_repr_apply, traceForm_apply] at h
  rw [h, Rat.cast_intCast]

theorem dot_smul_left (r : ℝ) (x y : mixedSpace K) : dot (r • x) y = r * dot x y := by
  simp only [dot, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
    Complex.real_smul, mul_assoc, Complex.re_ofReal_mul, Finset.mul_sum, mul_add]

theorem dot_sum_left {ι : Type*} [Fintype ι] (x : ι → mixedSpace K) (y : mixedSpace K) :
    dot (∑ i, x i) y = ∑ i, dot (x i) y := by
  simp only [dot, Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Finset.sum_mul,
    Complex.re_sum, Finset.sum_add_distrib]
  rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ (α := {w : InfinitePlace K // IsComplex w}))]

theorem phase_dot (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (m : Idx I → ℤ) (x : Idx I → ℝ) :
    dot ((fractionalIdealLatticeBasis K I).equivFun.symm x)
      (dualCoord (mixedEmbedding K (dualElem I m))) = ∑ i, (m i : ℝ) * x i := by
  rw [Module.Basis.equivFun_symm_apply, dot_sum_left]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [dot_smul_left, dual_dot, mul_comm]

end Fermat519.Mixed
