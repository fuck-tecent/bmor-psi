import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Algebra.Star.BigOperators
import Mathlib.Topology.Order.IntermediateValue
import Conjectures.Goldbach.Ogp00ElliottAll.Part01
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Analysis.Normed.Operator.Banach

-- Adapted and regrouped from OurGoldbachProofs/anon-manuscript, project 00, aeb26a667.
-- Apache-2.0. Local abbreviations expanded and dependencies renamed.

-- AllScalesEPSElliott.DirectedSpectral.NoncommutingTransfer
namespace AllScalesEPSElliott.DirectedSpectral

open scoped BigOperators NNReal ENNReal

section Path

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

private noncomputable def floorRQ (T : E →L[ℂ] E) :=
  ⨅ x : {x : E // x ≠ 0}, T.rayleighQuotient x

private theorem floorRQ_le (T : E →L[ℂ] E) (x : {x : E // x ≠ 0}) :
    floorRQ T ≤ T.rayleighQuotient x := by
  refine ciInf_le ⟨-‖T‖, ?_⟩ x
  rintro _ ⟨y, rfl⟩
  exact neg_le_of_abs_le (T.rayleighQuotient_le_norm _)

variable [Nontrivial E]

private theorem floorRQ_continuous : Continuous (floorRQ (E := E)) := by
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : E)
  have : Nonempty {x : E // x ≠ 0} := ⟨⟨x₀, hx₀⟩⟩
  have upper (A B : E →L[ℂ] E) : floorRQ A - floorRQ B ≤ ‖A - B‖ := by
    suffices h : floorRQ A - ‖A - B‖ ≤ floorRQ B by linarith
    apply le_ciInf
    intro x
    have hd := le_of_abs_le ((A - B).rayleighQuotient_le_norm x)
    have hsum := ContinuousLinearMap.rayleighQuotient_add (A - B) B (x := (x : E))
    rw [sub_add_cancel] at hsum
    linarith only [floorRQ_le A x, hd, hsum]
  apply (LipschitzWith.of_dist_le_mul (K := 1) ?_).continuous
  intro A B
  simpa [dist_eq_norm, Real.norm_eq_abs, abs_le, norm_sub_rev B A] using
    And.intro (by linarith only [upper B A, norm_sub_rev B A] : -‖A-B‖ ≤ floorRQ A - floorRQ B)
      (upper A B)

private theorem floorRQ_one : floorRQ (1 : E →L[ℂ] E) = 1 := by
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : E)
  have : Nonempty {x : E // x ≠ 0} := ⟨⟨x₀, hx₀⟩⟩
  have h (x : {x : E // x ≠ 0}) : (1 : E →L[ℂ] E).rayleighQuotient x = 1 := by
    have hn := pow_ne_zero 2 (norm_ne_zero_iff.mpr x.property)
    simp [ContinuousLinearMap.rayleighQuotient, ContinuousLinearMap.reApplyInnerSelf_apply, inner_self_eq_norm_sq_to_K,
      ← Complex.ofReal_pow, hn]
  simp [floorRQ, h]

theorem pencil_path_nonneg [FiniteDimensional ℂ E] (F : ℝ → E →L[ℂ] E)
    (hc : ContinuousOn F (Set.Icc 0 1)) (hzero : F 0 = 1)
    (hs : ∀ t ∈ Set.Icc (0 : ℝ) 1, (F t).IsSymmetric)
    (hi : ∀ t ∈ Set.Icc (0 : ℝ) 1, Function.Injective (F t)) (v : E) :
    0 ≤ (inner ℂ (F 1 v) v).re := by
  by_cases hv : v = 0
  · simp [hv]
  have hfirst : floorRQ (F 0) = 1 := hzero ▸ floorRQ_one
  have hlast : 0 ≤ floorRQ (F 1) := by
    by_contra! hneg
    obtain ⟨t, ht, heq⟩ := intermediate_value_Icc' zero_le_one
      (floorRQ_continuous.comp_continuousOn hc)
      (show (0 : ℝ) ∈ Set.Icc (floorRQ (F 1)) (floorRQ (F 0)) from
        ⟨hneg.le, hfirst ▸ zero_le_one⟩)
    have he := (hs t ht).hasEigenvalue_iInf_of_finiteDimensional
    change Module.End.HasEigenvalue (F t : E →ₗ[ℂ] E) ((floorRQ (F t) : ℝ) : ℂ) at he
    change floorRQ (F t) = 0 at heq
    obtain ⟨x, hx, hx0⟩ := he.exists_hasEigenvector
    rw [Module.End.mem_eigenspace_iff, heq, Complex.ofReal_zero, zero_smul] at hx
    exact hx0 ((hi t ht) (hx.trans (map_zero _).symm))
  have hq := hlast.trans (floorRQ_le (F 1) ⟨v, hv⟩)
  simpa [ContinuousLinearMap.reApplyInnerSelf_apply] using (le_div_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hv))).mp hq

end Path

section Resolvent

variable {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

noncomputable def nonbacktrackingOp (B : ι → E →L[ℂ] E) : (ι → E) →L[ℂ] (ι → E) :=
  LinearMap.toContinuousLinearMap
    (LinearMap.pi fun i => ∑ j ∈ Finset.univ.erase i,
      (B j).toLinearMap.comp (LinearMap.proj j : (ι → E) →ₗ[ℂ] E))

private theorem nb_apply (B : ι → E →L[ℂ] E) (v : ι → E) (i : ι) :
    nonbacktrackingOp B v i = ∑ j ∈ Finset.univ.erase i, B j (v j) := by
  simp [nonbacktrackingOp, LinearMap.sum_apply]

noncomputable def localInverse (T : E →L[ℂ] E) (u : ℝ) := Ring.inverse (1 + u • T)

noncomputable def pencil (B : ι → E →L[ℂ] E) (u : ℝ) :
    E →L[ℂ] E := 1 + ∑ i, (localInverse (B i) u - 1)

theorem pencil_injective (B : ι → E →L[ℂ] E) (u : ℝ) (hB : ∀ i, IsUnit (1 + u • B i))
    (hH : IsUnit (1 - (u : ℂ) • nonbacktrackingOp B)) : Function.Injective (pencil B u) := by
  apply (injective_iff_map_eq_zero _).2
  intro v hv
  let z (i : ι) := localInverse (B i) u v
  have hr (i : ι) : z i + u • B i (z i) = v := by
    simpa [z, localInverse] using
      congrArg (fun T : E →L[ℂ] E => T v) (Ring.mul_inverse_cancel _ (hB i))
  have hd (i : ι) : z i - v = -(u • B i (z i)) := by rw [← hr i]; abel
  have ht : ∑ i, u • B i (z i) = v := by
    change (1 + ∑ i, (localInverse (B i) u - 1) : E →L[ℂ] E) v = 0 at hv
    simp only [add_apply, one_apply_eq_self, sum_apply, sub_apply] at hv
    change v + ∑ i, (z i - v) = 0 at hv
    symm
    simpa only [hd, Finset.sum_neg_distrib, ← sub_eq_add_neg, sub_eq_zero] using hv
  obtain ⟨unit, hu⟩ := hH
  have Hz : (1 - (u : ℂ) • nonbacktrackingOp B) z = 0 := by
    funext i
    change z i - u • nonbacktrackingOp B z i = 0
    rw [nb_apply, Finset.smul_sum, sub_eq_zero]
    have hs := Finset.sum_erase_add Finset.univ (fun j => u • B j (z j)) (Finset.mem_univ i)
    rw [ht, ← hr i] at hs
    exact (add_right_cancel hs).symm
  have hzz : z = 0 := (ContinuousLinearEquiv.ofUnit unit).injective (by
    change (unit : (ι → E) →L[ℂ] (ι → E)) z = (unit : (ι → E) →L[ℂ] (ι → E)) 0
    rw [hu, map_zero]; exact Hz)
  simpa [hzz] using ht.symm

theorem pencil_nonneg [Nontrivial E] (B : ι → E →L[ℂ] E) (hB : ∀ i, IsSelfAdjoint (B i))
    (u : ℝ) (hunit : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i, IsUnit (1 + (t*u) • B i))
    (hnb : ∀ t ∈ Set.Icc (0 : ℝ) 1, IsUnit (1 - ((t*u : ℝ) : ℂ) • nonbacktrackingOp B))
    (v : E) : 0 ≤ (inner ℂ (pencil B u v) v).re := by
  have hc (i : ι) : ContinuousOn (fun t : ℝ => localInverse (B i) (t*u)) (Set.Icc 0 1) := by
    intro t ht
    obtain ⟨q, hq⟩ := hunit t ht i
    have inv := NormedRing.inverse_continuousAt q
    rw [hq] at inv
    exact ContinuousAt.comp_continuousWithinAt (f := fun s : ℝ => 1 + (s*u) • B i)
      (g := Ring.inverse) inv (show ContinuousWithinAt
      (fun s : ℝ => 1 + (s*u) • B i) (Set.Icc 0 1) t by fun_prop)
  have hcF : ContinuousOn (fun t : ℝ => pencil B (t*u)) (Set.Icc 0 1) :=
    continuousOn_const.add (continuousOn_finsetSum _ fun i _ => (hc i).sub continuousOn_const)
  have hF (t : ℝ) (_ht : t ∈ Set.Icc (0 : ℝ) 1) : (pencil B (t*u)).IsSymmetric := by
    apply IsSelfAdjoint.isSymmetric
    refine (IsSelfAdjoint.one (E →L[ℂ] E)).add (isSelfAdjoint_sum _ fun i _ => ?_)
    apply IsSelfAdjoint.sub _ (IsSelfAdjoint.one _)
    exact ((IsSelfAdjoint.one _).add ((show IsSelfAdjoint (t*u) from rfl).smul (hB i))).ringInverse
  have hz : pencil B (0 * u) = 1 := by simp [pencil, localInverse]
  simpa only [one_mul] using pencil_path_nonneg (fun t => pencil B (t*u)) hcF hz hF
    (fun t ht => pencil_injective B (t*u) (hunit t ht) (hnb t ht)) v

end Resolvent

end AllScalesEPSElliott.DirectedSpectral

namespace AllScalesEPSElliott.DirectedSpectral

open scoped BigOperators NNReal ENNReal

variable {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]

private noncomputable def test (v : E) : E →L[ℝ] ℝ :=
  Complex.reCLM.comp ((innerSL ℂ v).restrictScalars ℝ)

private theorem test_apply (v x : E) : test v x = (inner ℂ v x).re := rfl

variable [FiniteDimensional ℂ E]

private theorem one_edge_remainder (T : E →L[ℂ] E) (hT : IsSelfAdjoint T)
    (u : ℝ) (hu : ‖u • T‖ ≤ 1 / 2) (huT : IsUnit (1 + u • T)) (v : E) :
    test v (localInverse T u v - v) + u * test v (T v) ≤ 2 * u ^ 2 * ‖T v‖ ^ 2 := by
  let y := localInverse T u (T v)
  have hy : y + u • T y = T v := by
    simpa [y, localInverse] using
      congrArg (fun A : E →L[ℂ] E => A (T v)) (Ring.mul_inverse_cancel _ huT)
  have hz : localInverse T u v + u • y = v := by
    simpa [localInverse, y] using
      congrArg (fun A : E →L[ℂ] E => A v) (Ring.inverse_mul_cancel _ huT)
  have hybound : ‖y‖ ≤ 2 * ‖T v‖ := by
    have h := norm_sub_le (T v) (u • T y)
    rw [← eq_sub_of_add_eq hy] at h
    have h' := ((u • T).le_opNorm y).trans (mul_le_mul_of_nonneg_right hu (norm_nonneg y))
    change ‖u • T y‖ ≤ (1 / 2 : ℝ) * ‖y‖ at h'
    linarith
  have htv : test v (T y) ≤ ‖T v‖ * ‖y‖ := by
    exact (congrArg Complex.re (hT.isSymmetric v y)).symm.le.trans (re_inner_le_norm (𝕜 := ℂ) (T v) y)
  have ht := mul_le_mul_of_nonneg_left
    (htv.trans (mul_le_mul_of_nonneg_left hybound (norm_nonneg _))) (sq_nonneg u)
  have hys := congrArg (test v) hy
  have hzs := congrArg (test v) hz
  simp only [map_add, map_smul, smul_eq_mul] at hys hzs
  rw [map_sub, ← hys]
  linarith only [hzs, ht]

private theorem pencil_estimate [Nontrivial E] (B : ι → E →L[ℂ] E)
    (hs : ∀ i, IsSelfAdjoint (B i)) (u : ℝ)
    (hu : ∀ i, ‖u • B i‖ ≤ 1 / 2) (hunit : ∀ i, IsUnit (1 + u • B i))
    (v : E) (hpos : 0 ≤ (inner ℂ (pencil B u v) v).re) :
    u * test v ((∑ i, B i) v) ≤ ‖v‖ ^ 2 + 2 * u ^ 2 * ∑ i, ‖B i v‖ ^ 2 := by
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    one_edge_remainder (B i) (hs i) u (hu i) (hunit i) v
  have h0 : 0 ≤ test v (pencil B u v) := by
    exact hpos.trans_eq (inner_re_symm (𝕜 := ℂ) _ _)
  have hself : test v v = ‖v‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
  simp only [pencil, add_apply, one_apply_eq_self, sum_apply, sub_apply, map_add, map_sum,
    hself] at h0
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  simp only [sum_apply, map_sum]
  linarith only [hsum, h0]

variable [DecidableEq ι]

theorem noncommuting_transfer_bound (B : ι → E →L[ℂ] E) (hs : ∀ i, IsSelfAdjoint (B i))
    (P : E →L[ℂ] E) (hP : IsStarProjection P) (m : ℝ≥0)
    (hn : ∀ i, ‖B i‖ ≤ (m : ℝ))
    (hq : ∀ x, P x = x → ∑ i, ‖B i x‖ ^ 2 ≤ (m : ℝ) ^ 2 * ‖x‖ ^ 2)
    (hr : spectralRadius ℂ (nonbacktrackingOp B) ≤ (m : ℝ≥0∞)) :
    ‖P * (∑ i, B i) * P‖ ≤ 3 * (m : ℝ) := by
  nontriviality E
  rcases eq_zero_or_pos m with h | hm
  · have hz i := norm_eq_zero.mp (le_antisymm ((hn i).trans_eq (by simp [h])) (norm_nonneg _))
    simp [hz, h]
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  let t := (2 * (m : ℝ))⁻¹
  have ht : 0 < t := by dsimp [t]; positivity
  have htm : t * (m : ℝ) = 1 / 2 := by dsimp [t]; field_simp
  have ht' : t < (m : ℝ)⁻¹ := by
    apply (inv_lt_inv₀ (by positivity) hm').mpr
    linarith
  have hsmall (u : ℝ) (hu : |u| ≤ t) (i : ι) : ‖u • B i‖ ≤ 1 / 2 := by
    rw [norm_smul, Real.norm_eq_abs, ← htm]
    exact mul_le_mul hu (hn i) (norm_nonneg _) ht.le
  have hedge (u : ℝ) (hu : |u| ≤ t) (i : ι) : IsUnit (1 + u • B i) := by
    have he : ‖-(u • B i)‖ < 1 := by simpa using (hsmall u hu i).trans_lt (by norm_num)
    simpa using isUnit_one_sub_of_norm_lt_one he
  have hnbi (u : ℝ) (hu : |u| ≤ t) : IsUnit (1 - (u : ℂ) • nonbacktrackingOp B) := by
    apply spectrum.isUnit_one_sub_smul_of_lt_inv_radius (𝕜 := ℂ) (a := nonbacktrackingOp B) (z := (u : ℂ))
    apply lt_of_lt_of_le _ (ENNReal.inv_le_inv.mpr hr)
    rw [← ENNReal.coe_inv hm.ne']
    apply ENNReal.coe_lt_coe.mpr
    change ‖(u : ℂ)‖₊ < m⁻¹
    exact_mod_cast (show ‖(u : ℂ)‖ < ((m⁻¹ : ℝ≥0) : ℝ) by simpa using hu.trans_lt ht')
  have hform (v : E) (hv : P v = v) :
      |test v ((∑ i, B i) v)| ≤ 3 * (m : ℝ) * ‖v‖ ^ 2 := by
    have huform (u : ℝ) (hu : |u| ≤ t) :
        u * test v ((∑ i, B i) v) ≤ ‖v‖ ^ 2 + 2 * u ^ 2 * ((m : ℝ)^2 * ‖v‖^2) := by
      have hh (s : ℝ) (hs' : s ∈ Set.Icc (0 : ℝ) 1) : |s * u| ≤ t := by
        rw [abs_mul, abs_of_nonneg hs'.1]
        exact (mul_le_of_le_one_left (abs_nonneg u) hs'.2).trans hu
      have hpos := pencil_nonneg B hs u (fun s hs' => hedge _ (hh s hs'))
        (fun s hs' => hnbi _ (hh s hs')) v
      exact (pencil_estimate B hs u (hsmall u hu) (hedge u hu) v hpos).trans
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hq v hv) (show 0 ≤ 2 * u ^ 2 by positivity)))
    have h₁ := huform t (abs_of_pos ht).le
    have h₂ := huform (-t) (by rw [abs_neg, abs_of_pos ht])
    have hbudget : ‖v‖ ^ 2 + 2 * t ^ 2 * ((m : ℝ)^2 * ‖v‖^2) =
        t * (3 * (m : ℝ) * ‖v‖ ^ 2) := by dsimp [t]; field_simp; ring
    rw [hbudget] at h₁
    rw [neg_sq, hbudget, neg_mul] at h₂
    exact abs_le.mpr ⟨by
      apply le_of_mul_le_mul_left (a := t) _ ht
      linarith only [h₂, mul_neg t (3 * (m : ℝ) * ‖v‖ ^ 2)], (mul_le_mul_iff_right₀ ht).mp h₁⟩
  let S := ∑ i, B i
  have hS : IsSelfAdjoint S := isSelfAdjoint_sum _ (fun i _ => hs i)
  have hcomp : IsSelfAdjoint (P*S*P) := by
    change star (P*S*P) = P*S*P
    simp [star_mul, hP.isSelfAdjoint.star_eq, hS.star_eq, mul_assoc]
  rw [ContinuousLinearMap.norm_eq_iSup_rayleighQuotient _ hcomp.isSymmetric]
  apply ciSup_le
  intro x
  by_cases hx : x = 0
  · simp [hx]
  have hfx : P (P x) = P x := congrArg (fun T : E →L[ℂ] E => T x) hP.isIdempotentElem.eq
  have hpx : ‖P x‖ ≤ ‖x‖ := (P.le_opNorm _).trans
    (mul_le_of_le_one_left (norm_nonneg _) (IsStarProjection.norm_le P hP))
  have he : (inner ℂ ((P*S*P) x) x).re = test (P x) (S (P x)) :=
    (congrArg Complex.re (hP.isSelfAdjoint.isSymmetric (S (P x)) x)).trans
      (inner_re_symm (𝕜 := ℂ) _ _)
  have := hform (P x) hfx
  change |(inner ℂ ((P*S*P) x) x).re / ‖x‖^2| ≤ _
  rw [abs_div, abs_sq, div_le_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hx)), he]
  exact this.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hpx 2)
    (by positivity))

theorem noncommuting_transfer (B : ι → E →L[ℂ] E) (hs : ∀ i, IsSelfAdjoint (B i))
    (P : E →L[ℂ] E) (hP : IsStarProjection P) (a b : ℝ≥0)
    (hn : ∀ i, ‖B i‖ ≤ (a : ℝ))
    (hq : ∀ x, P x = x → ∑ i, ‖B i x‖ ^ 2 ≤ (b : ℝ) ^ 2 * ‖x‖ ^ 2) :
    ‖P * (∑ i, B i) * P‖ ≤
      3 * ((max a (max b (spectralRadius ℂ (nonbacktrackingOp B)).toNNReal) : ℝ≥0) : ℝ) := by
  let ρ := spectralRadius ℂ (nonbacktrackingOp B)
  let m := max a (max b ρ.toNNReal)
  have ha : a ≤ m := le_max_left _ _
  have hb : b ≤ m := (le_max_left _ _).trans (le_max_right _ _)
  have hρ : ρ ≠ ⊤ := ((spectralRadius_le_nnNorm (𝕜 := ℂ) (nonbacktrackingOp B)).trans_lt ENNReal.coe_lt_top).ne
  apply noncommuting_transfer_bound B hs P hP m (fun i => (hn i).trans (by exact_mod_cast ha))
  · intro x hx
    exact (hq x hx).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ b.coe_nonneg (by exact_mod_cast hb) 2) (sq_nonneg _))
  · change ρ ≤ (m : ℝ≥0∞)
    calc
      ρ = (ρ.toNNReal : ℝ≥0∞) := (ENNReal.coe_toNNReal hρ).symm
      _ ≤ _ := ENNReal.coe_le_coe.mpr ((le_max_right b ρ.toNNReal).trans (le_max_right a _))

end AllScalesEPSElliott.DirectedSpectral

-- AllScalesEPSElliott.Stage2Elliott.MatrixTransfer
namespace AllScalesEPSElliott.DirectedSpectral

open Finset WithLp
open scoped NNReal ENNReal
noncomputable section

variable {I D : Type*}

private def flatten (v : D → EuclideanSpace ℂ I) (p : D × I) : ℂ := v p.1 p.2

private theorem flatten_injective : Function.Injective (flatten (I := I) (D := D)) := by
  intro v w h
  funext i
  apply WithLp.ofLp_injective
  funext j
  exact congrFun h (i,j)

variable [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]

private theorem flatten_nb (H : Matrix (D × I) (D × I) ℂ) (B : D → Matrix I I ℂ)
    (hH : ∀ p q, H p q = if p.1 = q.1 then 0 else B q.1 p.2 q.2)
    (v : D → EuclideanSpace ℂ I) :
    flatten (nonbacktrackingOp (fun i => Matrix.toEuclideanCLM (𝕜 := ℂ) (n := I) (B i)) v) =
      H.mulVec (flatten v) := by
  funext ⟨i,j⟩
  have h : nonbacktrackingOp (fun d => Matrix.toEuclideanCLM (𝕜 := ℂ) (n := I) (B d)) v i =
      ∑ d ∈ univ.erase i, Matrix.toEuclideanCLM (𝕜 := ℂ) (n := I) (B d) (v d) := by
    simp [nonbacktrackingOp, LinearMap.sum_apply]
  change (ofLp (nonbacktrackingOp _ v i)) j = _
  rw [h]
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, hH, ite_mul, zero_mul,
    flatten, WithLp.ofLp_sum, Finset.sum_apply, Matrix.ofLp_toEuclideanCLM]
  have hh : univ.erase i = univ.filter (fun d : D => i ≠ d) := by ext d; simp [ne_comm]
  rw [hh, sum_filter]
  apply sum_congr rfl
  intro d _
  by_cases he : i = d <;> simp [he]

theorem matrix_nb_radius_le (H : Matrix (D × I) (D × I) ℂ) (B : D → Matrix I I ℂ)
    (hH : ∀ p q, H p q = if p.1 = q.1 then 0 else B q.1 p.2 q.2)
    (T : ℝ≥0) (hgood : ∀ z : ℂ, ∀ v : D × I → ℂ, v ≠ 0 →
      H.mulVec v = z • v → ‖z‖ ≤ (T : ℝ)) :
    spectralRadius ℂ (nonbacktrackingOp fun d => Matrix.toEuclideanCLM (𝕜 := ℂ) (n := I) (B d)) ≤ (T : ℝ≥0∞) := by
  rw [spectralRadius_eq_of_unital, ContinuousLinearMap.spectrum_eq]
  refine iSup₂_le fun z hz => ENNReal.coe_le_coe.mpr ?_
  obtain ⟨v,hv⟩ := (Module.End.hasEigenvalue_iff_mem_spectrum.mpr hz).exists_hasEigenvector
  apply (show ‖z‖ ≤ (T : ℝ) → ‖z‖₊ ≤ T from fun h => h)
  apply hgood z (flatten v)
  · exact fun h => hv.2 (flatten_injective (h.trans (show (0 : D × I → ℂ) = flatten 0 from rfl)))
  · rw [← flatten_nb H B hH v]
    exact congrArg flatten hv.apply_eq_smul

theorem matrix_schur_opNorm_le (A : Matrix I I ℂ) (w b : I → ℝ) {a : ℝ}
    (ha : 0 ≤ a) (hw : ∀ i, 0 < w i) (hb : ∀ i, 0 ≤ b i) (hc : ∀ i, b i ≤ a)
    (hsym : ∀ i j, ‖A i j‖ = ‖A j i‖)
    (hlevel : ∀ i j, A i j ≠ 0 → b i = b j)
    (hrow : ∀ i, ∑ j, ‖A i j‖ * w j ≤ b i * w i) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := I) A‖ ≤ a := by
  apply ContinuousLinearMap.opNorm_le_bound _ ha
  intro x
  have h := weighted_schur_sq univ A w b (ofLp x) (fun i _ => hw i)
    (fun i _ => hb i) (fun i _ j _ => hsym i j) (fun i _ j _ => hlevel i j) (fun i _ => hrow i)
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg ha (norm_nonneg _))).mp
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  change (∑ i, ‖A.mulVec (ofLp x) i‖ ^ 2) ≤ _
  exact h.trans (sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (hb i) (hc i) 2) (sq_nonneg _)))

def cutoffOp (s : Finset I) : EuclideanSpace ℂ I →L[ℂ] EuclideanSpace ℂ I :=
  Matrix.toEuclideanCLM (𝕜 := ℂ) (n := I) (Matrix.diagonal fun i => if i ∈ s then 1 else 0)

theorem cutoffOp_apply (s : Finset I) (v : EuclideanSpace ℂ I) (i : I) :
    cutoffOp s v i = if i ∈ s then v i else 0 := by
  change ((Matrix.diagonal _).mulVec (ofLp v)) i = _
  rw [Matrix.mulVec_diagonal]
  split <;> simp_all

theorem cutoffOp_projection (s : Finset I) : IsStarProjection (cutoffOp s) := by
  apply IsStarProjection.map
  constructor
  · rw [IsIdempotentElem, Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    split <;> simp_all
  · change (Matrix.diagonal _).conjTranspose = _
    rw [Matrix.diagonal_conjTranspose]
    congr 1
    funext i
    split <;> simp_all

theorem matrix_compression_of_rows (A : D → Matrix I I ℂ) (s : Finset I)
    (H : Matrix (D × I) (D × I) ℂ) (m : ℝ≥0)
    (hH : ∀ p q, H p q = if p.1 = q.1 then 0 else A q.1 p.2 q.2)
    (he : ∀ z : ℂ, ∀ v : D × I → ℂ, v ≠ 0 → H.mulVec v = z • v → ‖z‖ ≤ (m : ℝ))
    (hself : ∀ d, (A d).IsHermitian) (w : I → ℝ) (b : D → I → ℝ)
    (hw : ∀ i, 0 < w i) (hb : ∀ d i, 0 ≤ b d i) (hm : ∀ d i, b d i ≤ m)
    (hlevel : ∀ d i j, A d i j ≠ 0 → b d i = b d j)
    (hrow : ∀ d i, ∑ j, ‖A d i j‖ * w j ≤ b d i * w i)
    (hdeg : ∀ i ∈ s, ∑ d, (b d i)^2 ≤ (m : ℝ)^2) :
    ‖cutoffOp s * (∑ d, Matrix.toEuclideanCLM (𝕜 := ℂ) (n := I) (A d)) * cutoffOp s‖ ≤
      3 * (m : ℝ) := by
  have hsym d i j : ‖A d i j‖ = ‖A d j i‖ := by
    conv_lhs => rw [← (hself d).eq]
    simp
  apply noncommuting_transfer_bound _ (fun d => (hself d).isSelfAdjoint.map _) _
    (cutoffOp_projection s) m (fun d => matrix_schur_opNorm_le _ _ _ m.coe_nonneg hw
      (hb d) (hm d) (hsym d) (hlevel d) (hrow d)) _ (matrix_nb_radius_le H A hH m he)
  intro x hx
  have hs := sum_weighted_schur_sq univ univ A w b (ofLp x)
    (fun i _ => hw i) (fun d _ i _ => hb d i)
    (fun d _ i _ j _ => hsym d i j) (fun d _ i _ j _ => hlevel d i j)
    (fun d _ i _ => hrow d i) (B := (m : ℝ)^2) (fun i _ hi => hdeg i (by
      by_contra hn
      apply hi
      calc
        x i = (cutoffOp s x) i := congrArg (fun v : EuclideanSpace ℂ I => v i) hx.symm
        _ = 0 := by rw [cutoffOp_apply, ite_eq_right hn]))
  simp only [EuclideanSpace.norm_sq_eq, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct]
  exact hs

end
end AllScalesEPSElliott.DirectedSpectral

-- AllScalesEPSElliott.Stage2Elliott.GraphCompression
namespace AllScalesEPSElliott.Stage2Graph.Data

open Finset Real DirectedSpectral
open scoped Classical NNReal
noncomputable section

variable (G : Stage2Graph.Data)

def projectedSites (t : ℕ) := (univ : Finset (Fin G.M)).filter fun i =>
  (degree G.P (blockSite t i.val) : ℝ) ≤ 6 * G.W * G.J

def labelOp (j t : ℕ) (minus : Bool) (a : G.binPairs j → ℂ) (d : G.D) :=
  Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin G.M) (G.labelMatrix j t minus a d)

def compressedOp (j t : ℕ) (minus : Bool) (a : G.binPairs j → ℂ) :=
  cutoffOp (G.projectedSites t) * (∑ d, G.labelOp j t minus a d) * cutoffOp (G.projectedSites t)

theorem phasedNB_blocks (j t : ℕ) (minus : Bool) (a : G.binPairs j → ℂ) (p q) :
    G.phasedNB j t minus a p q =
      if p.1 = q.1 then 0 else G.labelMatrix j t minus a q.1 p.2 q.2 := by
  rw [phasedNB, oriented_nb_entries]
  split
  · rfl
  · simp only [labelMatrix,Matrix.sum_apply]
    apply sum_congr rfl
    intro e _
    by_cases he : G.label j e = q.1
    · cases minus <;> simp [he]
    · cases minus <;> simp [he,Ne.symm he]

private theorem label_hermitian (j t : ℕ) (minus : Bool) (a : G.binPairs j → ℂ) (d : G.D) :
    (G.labelMatrix j t minus a d).IsHermitian := by
  apply isSelfAdjoint_sum
  intro e _
  by_cases he : G.label j e = d
  · cases minus
    · simpa only [he, ↓reduceIte, Bool.false_eq_true] using
        (plusPart_isHermitian (a e • G.forwardEdge j t e)).isSelfAdjoint
    · simpa only [he, ↓reduceIte] using
        (minusPart_isHermitian (a e • G.forwardEdge j t e)).isSelfAdjoint
  · simp [he]

def exceptional (j t : ℕ) (minus : Bool) (a : G.binPairs j → ℂ) (T : ℝ) : Prop :=
  ∃ z : ℂ, T ≤ ‖z‖ ∧ ∃ v, v ≠ 0 ∧ (G.phasedNB j t minus a).mulVec v = z • v

theorem compressedOp_le (j t : ℕ) (minus : Bool) (a : G.binPairs j → ℂ)
    (m : ℝ≥0) (hreg : ¬G.exceptional j t minus a m)
    (w : Fin G.M → ℝ) (b : G.D → Fin G.M → ℝ)
    (hw : ∀ i, 0 < w i) (hb : ∀ d i, 0 ≤ b d i) (hm : ∀ d i, b d i ≤ m)
    (hlevel : ∀ d i i', G.labelMatrix j t minus a d i i' ≠ 0 → b d i = b d i')
    (hrow : ∀ d i, ∑ i', ‖G.labelMatrix j t minus a d i i'‖ * w i' ≤ b d i * w i)
    (hdeg : ∀ i ∈ G.projectedSites t, ∑ d, (b d i)^2 ≤ (m : ℝ)^2) :
    ‖G.compressedOp j t minus a‖ ≤ 3 * (m : ℝ) := by
  apply matrix_compression_of_rows _ _ (G.phasedNB j t minus a) m
    (G.phasedNB_blocks j t minus a) _ (G.label_hermitian j t minus a) w b hw hb hm hlevel hrow hdeg
  intro z v hv he
  exact le_of_lt (lt_of_not_ge fun hz => hreg ⟨z,hz,v,hv,he⟩)

theorem exceptional_fraction (j : ℕ) (minus : Bool) (a : G.binPairs j → ℂ)
    (ha : ∀ e, ‖a e‖ ≤ 1) {R : ℝ} (hR : 0 < R) (hm : G.wordMoment j ≤ R^(2*⌊G.L⌋₊)) :
    (∑ _t ∈ (range ⌊G.T j⌋₊).filter (fun t => G.exceptional j t minus a (exp 1 * R)),
      (⌊G.T j⌋₊ : ℝ)⁻¹) ≤ exp (-(2*⌊G.L⌋₊ : ℕ) : ℝ) := by
  have h := G.exceptional_block_mass j minus a ha (T := exp 1 * R) (by positivity) hm
  have he : R/(exp 1 * R) = exp (-1) := by rw [exp_neg]; field_simp
  rw [he, ← exp_nat_mul] at h
  simp only [mul_neg, mul_one] at h
  convert h using 1
  congr 1

end
end AllScalesEPSElliott.Stage2Graph.Data

-- AllScalesEPSElliott.Stage2Elliott.GraphTesting
namespace AllScalesEPSElliott.Stage2Graph.Data

open Finset Real DirectedSpectral WithLp
open scoped Classical
noncomputable section
variable (G : Stage2Graph.Data)

def testVector (t : ℕ) (f : ℕ → ℂ) : EuclideanSpace ℂ (Fin G.M) := toLp 2 fun i =>
  let n := blockSite t i.val
  if i ∈ G.projectedSites t ∧ (degree G.Q n : ℝ) ≤ 400 * log G.L then
    (sqrt (G.siteWeight n) : ℂ) * f n else 0

private theorem test_fixed (t : ℕ) (f : ℕ → ℂ) :
    cutoffOp (G.projectedSites t) (G.testVector t f) = G.testVector t f := by
  apply ofLp_injective
  funext i
  change (cutoffOp _ _ i) = _
  rw [cutoffOp_apply]
  by_cases h : i ∈ G.projectedSites t <;> simp [h,testVector]

theorem test_squared_sum (j : ℕ) (f : ℕ → ℂ) (hf : ∀ n, 0 < n → ‖f n‖ ≤ 1)
    (hweight : ∀ i : Fin G.M, let N := ⌊G.T j⌋₊
      (∑ t ∈ range N, let n : ℤ := blockSite t i.val
        if (degree G.Q n : ℝ) ≤ 400 * log G.L then G.siteWeight n else 0) ≤
          2 * (N : ℝ) * G.S) :
    ∑ t ∈ range ⌊G.T j⌋₊, ‖G.testVector t f‖^2 ≤ G.M * (2 * (⌊G.T j⌋₊ : ℝ) * G.S) := by
  simp only [EuclideanSpace.norm_sq_eq]
  rw [sum_comm]
  calc
    _ ≤ ∑ _i : Fin G.M, 2 * (⌊G.T j⌋₊ : ℝ) * G.S := by
      apply sum_le_sum
      intro i _
      apply le_trans _ (hweight i)
      apply sum_le_sum
      intro t _
      let n := blockSite t i.val
      have hn : 0 < n := Nat.succ_pos _
      have hw : 0 ≤ G.siteWeight n := by unfold siteWeight; positivity
      by_cases hq : (degree G.Q n : ℝ) ≤ 400 * log G.L
      · by_cases hP : i ∈ G.projectedSites t
        · have hf' := pow_le_pow_left₀ (norm_nonneg _) (hf n hn) 2
          simpa [testVector,hP,← show n = blockSite t i.val from rfl,hq,
            norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sqrt_nonneg _),
            mul_pow,sq_sqrt hw] using mul_le_mul_of_nonneg_left hf' hw
        · simpa [testVector,hP,← show n = blockSite t i.val from rfl,hq] using hw
      · simp [testVector,← show n = blockSite t i.val from rfl,hq]
    _ = _ := by simp

def forwardSum (j t : ℕ) (a : G.binPairs j → ℂ) :=
  ∑ e, a e • G.forwardEdge j t e

def forwardOp (j t : ℕ) (a : G.binPairs j → ℂ) :=
  Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin G.M) (G.forwardSum j t a)

private theorem label_sum (j t : ℕ) (a : G.binPairs j → ℂ) (minus : Bool) :
    (∑ d, G.labelMatrix j t minus a d) =
      if minus then minusPart (G.forwardSum j t a) else plusPart (G.forwardSum j t a) := by
  unfold labelMatrix
  rw [sum_comm]
  simp only [sum_ite_eq, mem_univ, ↓reduceIte]
  cases minus <;> simp [forwardSum, plusPart, minusPart, Matrix.conjTranspose_sum,
    sum_add_distrib]
  rw [← Finset.smul_sum, sum_sub_distrib]

private theorem split_forward (j t : ℕ) (a : G.binPairs j → ℂ) :
    G.forwardOp j t a = (1/2 : ℂ) • ((∑ d, G.labelOp j t false a d) -
      Complex.I • ∑ d, G.labelOp j t true a d) := by
  let Φ := Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin G.M)
  have h := congrArg Φ (reconstruct_directed (G.forwardSum j t a))
  simp only [labelOp,← map_sum,G.label_sum, Bool.false_eq_true, ↓reduceIte]
  simp only [map_smul, map_sub] at h
  convert h using 1
  rfl

private theorem test_compress (j t : ℕ) (minus : Bool) (a : G.binPairs j → ℂ) (f g : ℕ → ℂ) :
    inner ℂ (G.testVector t f) (G.compressedOp j t minus a (G.testVector t g)) =
    inner ℂ (G.testVector t f) ((∑ d, G.labelOp j t minus a d) (G.testVector t g)) := by
  simp only [compressedOp, mul_apply_eq_comp, G.test_fixed]
  have he := (cutoffOp_projection (G.projectedSites t)).isSelfAdjoint.isSymmetric
    (G.testVector t f) ((∑ d, G.labelOp j t minus a d) (G.testVector t g))
  exact he.symm.trans (congrArg (fun x => inner ℂ x _) (G.test_fixed t f))

theorem good_forward_test (j : ℕ) (a : G.binPairs j → ℂ) (f g : ℕ → ℂ)
    (s : Finset ℕ) {B : ℝ} (hB : 0 ≤ B)
    (hok : ∀ t ∈ s, ∀ minus, ‖G.compressedOp j t minus a‖ ≤ B) :
    ‖∑ t ∈ s, inner ℂ (G.testVector t f) (G.forwardOp j t a (G.testVector t g))‖ ≤
      B * (sqrt (∑ t ∈ s, ‖G.testVector t f‖ ^ 2) * sqrt (∑ t ∈ s, ‖G.testVector t g‖^2)) := by
  let F (minus : Bool) := ∑ t ∈ s, inner ℂ (G.testVector t f)
    (G.compressedOp j t minus a (G.testVector t g))
  have bound minus := two_vector_block_test s (fun t => G.compressedOp j t minus a)
    (fun t => G.testVector t f) (fun t => G.testVector t g) hB (fun t ht => hok t ht minus)
  have heq : (∑ t ∈ s, inner ℂ (G.testVector t f) (G.forwardOp j t a (G.testVector t g))) =
      (1/2 : ℂ) * (F false - Complex.I * F true) := by
    simp only [F, G.test_compress, mul_sub, mul_sum, ← sum_sub_distrib, G.split_forward,
      smul_apply, sub_apply, inner_smul_right, inner_sub_right]
  rw [heq,norm_mul]
  have hs := norm_sub_le (F false) (Complex.I * F true)
  rw [norm_mul,Complex.norm_I,one_mul] at hs
  have hhalf : ‖(1/2 : ℂ)‖ = (1/2 : ℝ) := by norm_num
  rw [hhalf]
  linarith only [hs,show ‖F false‖ ≤ _ from bound false,show ‖F true‖ ≤ _ from bound true]

end
end AllScalesEPSElliott.Stage2Graph.Data

-- AllScalesEPSElliott.Stage2Elliott.BlockCorrelation
namespace AllScalesEPSElliott.Stage2Graph.Data

open Finset Real WithLp DirectedSpectral
open scoped Classical
noncomputable section
variable (G : Stage2Graph.Data)

def retainedTerm (j : ℕ) (a : ℕ → ℕ → ℂ) (f g : ℕ → ℂ) (n : ℕ) (e : ℕ × ℕ) : ℂ :=
  if G.keepPair j n e.1 e.2 then G.summand a f g n e.1 e.2 else 0

private theorem weighted_edge_test (j t : ℕ) (e : G.binPairs j) (i k : Fin G.M)
    (a : ℕ → ℕ → ℂ) (f g : ℕ → ℂ) :
    a e.val.1 e.val.2 * G.forwardEdge j t e i k * G.testVector t g k *
        star (G.testVector t (fun n => star (f n)) i) =
      if blockSite t k = G.arrival (blockSite t i) e.val.1 e.val.2 then
        (G.L : ℂ) * G.retainedTerm j a f g (blockSite t i) e.val else 0 := by
  let n := blockSite t i
  let n' := blockSite t k
  let d := e.val.1
  let q := e.val.2
  by_cases hend : n' = G.arrival n d q
  · have he : i ∈ G.projectedSites t ↔ (degree G.P n : ℝ) ≤ 6*G.W*G.J := by simp [projectedSites,n]
    have he' : k ∈ G.projectedSites t ↔ (degree G.P n' : ℝ) ≤ 6*G.W*G.J := by simp [projectedSites,n']
    have hk : G.keepPair j n d q ↔
        G.traceKeep j d n ∧ G.traceKeep j d n' ∧ i ∈ G.projectedSites t ∧ k ∈ G.projectedSites t := by
      simp only [keepPair,keep,← hend,he,he']
      tauto
    change a d q * (if n' = G.arrival n d q ∧ q ∣ n ∧ G.congruent n d q ∧
      G.traceKeep j d n ∧ G.traceKeep j d n' then
      ((G.L*u q*centered d n/sqrt (G.siteWeight n * G.siteWeight n') : ℝ) : ℂ) else 0) *
      (if k ∈ G.projectedSites t ∧ (degree G.Q n' : ℝ) ≤ 400*log G.L then
        (sqrt (G.siteWeight n') : ℂ)*g n' else 0) *
      star (if i ∈ G.projectedSites t ∧ (degree G.Q n : ℝ) ≤ 400*log G.L then
        (sqrt (G.siteWeight n) : ℂ)*star (f n) else 0) =
      if n' = G.arrival n d q then (G.L : ℂ) * (if G.keepPair j n d q then
        (if q ∣ n ∧ G.congruent n d q then ((u q*centered d n : ℝ):ℂ) * a d q * f n *
          g (G.arrival n d q) else 0) else 0) else 0
    simp only [hend, true_and, ↓reduceIte, hk] at *
    by_cases hd : q ∣ n
    · by_cases hcon : G.congruent n d q
      · by_cases h0 : G.traceKeep j d n
        · by_cases h1 : G.traceKeep j d (G.arrival n d q)
          · by_cases hP : i ∈ G.projectedSites t
            · by_cases hP' : k ∈ G.projectedSites t
              · have wpos (x : ℤ) : 0 < G.siteWeight x := by unfold siteWeight; positivity
                simp only [hd,hcon,h0,h1,hP,hP',h0.1,h1.1,and_self,↓reduceIte,
                  sqrt_mul (wpos _).le,Complex.ofReal_div,Complex.ofReal_mul,map_mul,
                  Complex.star_def,Complex.conj_ofReal,Complex.conj_conj]
                have nz (x : ℤ) : (sqrt (G.siteWeight x) : ℂ) ≠ 0 := by
                  exact_mod_cast (sqrt_pos.mpr (wpos x)).ne'
                field_simp [nz]
              · simp [hP']
            · simp [hP]
          · simp [h1]
        · simp [h0]
      · simp [hcon]
    · simp [hd]
  · change a d q * (if n' = G.arrival n d q ∧ _ then _ else _) * _ * _ =
      if n' = G.arrival n d q then _ else _
    simp [hend]

def blockForm (j t : ℕ) (a : ℕ → ℕ → ℂ) (f g : ℕ → ℂ) :=
  inner ℂ (G.testVector t fun n => star (f n)) (G.forwardOp j t
    (fun e => a e.val.1 e.val.2) (G.testVector t g))

theorem blockForm_edges (j t : ℕ) (a : ℕ → ℕ → ℂ) (f g : ℕ → ℂ) :
    G.blockForm j t a f g =
      (G.L : ℂ) * ∑ i : Fin G.M, ∑ e ∈ G.binPairs j,
        if G.arrival (blockSite t i) e.1 e.2 ∈ stridedBlock t G.M 1 then
          G.retainedTerm j a f g (blockSite t i) e else 0 := by
  unfold blockForm forwardOp
  rw [EuclideanSpace.inner_eq_star_dotProduct,Matrix.ofLp_toEuclideanCLM]
  simp only [dotProduct,Matrix.mulVec,forwardSum,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,
    dotProduct,Finset.sum_mul,Pi.star_apply,Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  conv_rhs => rw [← sum_coe_sort (G.binPairs j)]
  apply sum_congr rfl
  intro e _
  change (∑ k, a _ _ * G.forwardEdge j t e i k * _ * _) = _
  simp_rw [G.weighted_edge_test j t e i _ a f g]
  let v := G.arrival (blockSite t i.val) e.val.1 e.val.2
  have hv : v ∈ stridedBlock t G.M 1 ↔ ∃ k : Fin G.M, blockSite t k.val = v := by
    simp only [stridedBlock,mem_image,mem_Icc,mul_one]
    constructor
    · rintro ⟨k,⟨h1,h2⟩,hk⟩
      refine ⟨⟨k-1,by omega⟩,?_⟩
      dsimp [blockSite]
      omega
    · rintro ⟨k,hk⟩
      exact ⟨k+1,⟨by omega,by omega⟩,by simpa [blockSite,Nat.add_assoc] using hk⟩
  by_cases hmem : v ∈ stridedBlock t G.M 1
  · obtain ⟨k,hk⟩ := hv.mp hmem
    rw [ite_eq_left hmem, sum_eq_single k]
    · rw [ite_eq_left hk]
    · intro i' _ hi
      apply ite_eq_right
      intro he
      have heq : blockSite t i'.val = blockSite t k.val := he.trans hk.symm
      exact hi (Fin.ext (by dsimp [blockSite] at heq; omega))
    · simp
  · rw [ite_eq_right hmem,mul_zero]
    exact sum_eq_zero fun k _ => ite_eq_right fun hk => hmem (hv.mpr ⟨k,hk⟩)

end
end AllScalesEPSElliott.Stage2Graph.Data

-- AllScalesEPSElliott.Stage2Elliott.BlockOverlap
namespace AllScalesEPSElliott.Stage2Graph.Data
open Finset DirectedSpectral
open scoped Classical
noncomputable section

private theorem block_sites (t M : ℕ) :
    stridedBlock t M 1 = (univ : Finset (Fin M)).image (fun i => blockSite t i.val) := by
  ext n
  simp only [stridedBlock, mem_image, mem_Icc, mul_one,mem_univ,true_and,blockSite]
  constructor
  · rintro ⟨v,⟨hv,hM⟩,rfl⟩
    exact ⟨⟨v-1,by omega⟩,by dsimp; omega⟩
  · rintro ⟨i,rfl⟩
    exact ⟨i+1,⟨by omega,by omega⟩,by omega⟩

private theorem block_sum {E : Type*} [AddCommMonoid E] (M N t : ℕ) (ht : t < N)
    (F : ℕ → E) :
    (∑ i : Fin M, F (blockSite t i.val)) =
      ∑ n ∈ Icc 1 (N+M), if n ∈ stridedBlock t M 1 then F n else 0 := by
  rw [← sum_filter]
  have hh : ((Icc 1 (N+M)).filter fun n => n ∈ stridedBlock t M 1) = stridedBlock t M 1 := by
    ext n
    refine mem_filter.trans ⟨And.right,fun hn => ⟨?_,hn⟩⟩
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hn
    obtain ⟨_,hk'⟩ := mem_Icc.mp hk
    simp only [mul_one,mem_Icc]
    omega
  rw [hh, block_sites, sum_image]
  intro i _ k _ he
  exact Fin.ext (by dsimp [blockSite] at he; omega)

private theorem sum_positive_range {E : Type*} [AddCommMonoid E] (N : ℕ) (F : ℕ → E) :
    (∑ n ∈ Icc 1 N, F n) = ∑ k ∈ range N, F (k+1) := by
  rw [← Ico_succ_right_eq_Icc,sum_Ico_eq_sum_range]
  simp [Nat.add_comm]

variable (G : Stage2Graph.Data)

theorem blockForm_sum (j N : ℕ) (a : ℕ → ℕ → ℂ) (f g : ℕ → ℂ) :
    (∑ t ∈ range N, G.blockForm j t a f g) =
      (G.L : ℂ) * ∑ k ∈ range (N + G.M), ∑ e ∈ G.binPairs j,
        (edgeMultiplicity N G.M 1 (k+1) (G.h*e.2*e.1) : ℝ) • G.retainedTerm j a f g (k+1) e := by
  simp_rw [G.blockForm_edges]
  rw [← mul_sum]
  congr 1
  have h (t : ℕ) (ht : t ∈ range N) :=
    block_sum G.M N t (mem_range.mp ht) (fun n =>
      ∑ e ∈ G.binPairs j, if G.arrival n e.1 e.2 ∈ stridedBlock t G.M 1 then
        G.retainedTerm j a f g n e else 0)
  rw [sum_congr rfl h]
  have heq (t n : ℕ) :
      (if n ∈ stridedBlock t G.M 1 then ∑ e ∈ G.binPairs j,
        if G.arrival n e.1 e.2 ∈ stridedBlock t G.M 1 then G.retainedTerm j a f g n e else 0 else 0) =
      ∑ e ∈ G.binPairs j, if n ∈ stridedBlock t G.M 1 ∧
        n + (G.h*e.2*e.1)*1 ∈ stridedBlock t G.M 1 then G.retainedTerm j a f g n e else 0 := by
    by_cases hn : n ∈ stridedBlock t G.M 1
    · simp only [hn,true_and,↓reduceIte,Nat.mul_one]
      rfl
    · simp [hn]
  simp_rw [heq]
  rw [sum_overlapping_blocks, sum_positive_range]
  simp [Nat.cast_smul_eq_nsmul]

theorem block_prefix_error (j : ℕ) (a : ℕ → ℕ → ℂ) (f g : ℕ → ℂ) {R : ℕ} {D : ℝ}
    (hL : 0 < G.L) (hM : 0 < G.M) (hN : G.M ≤ ⌊G.T j⌋₊)
    (hR : ∀ e ∈ G.binPairs j, G.h*e.2*e.1 ≤ R) (hD : 0 ≤ D)
    (hrow : ∀ n, 0 < n → ∑ e ∈ G.binPairs j, ‖G.retainedTerm j a f g n e‖ ≤ D)
    (hT : 0 < G.T j) :
    let N := ⌊G.T j⌋₊
    ‖(((G.L * G.M * N : ℝ) : ℂ))⁻¹ * (∑ t ∈ range N, G.blockForm j t a f g) -
      G.binCorrelation j a f g true‖ ≤ D * (R/G.M + 2*(G.M : ℝ)/N + 1/G.T j) := by
  intro N
  let c (n : ℕ) (e : ℕ × ℕ) := if n = 0 then (0:ℂ) else G.retainedTerm j a f g n e
  have hc (n : ℕ) : ∑ e ∈ G.binPairs j, ‖c n e‖ ≤ D := by
    by_cases hn : n = 0
    · simpa [hn,c] using hD
    · simpa [hn,c] using hrow n (Nat.pos_of_ne_zero hn)
  have hp := prefix_comparison_norm (G.binPairs j) (fun e => G.h*e.2*e.1) c
    (N := N) (M := G.M) (h := 1) (by decide) hM (hM.trans_le hN)
    (by simpa using hN) hR hD hc (Nat.floor_le hT.le) (Nat.lt_floor_add_one _).le
  simp only [Nat.mul_one,c,Nat.succ_ne_zero, ↓reduceIte] at hp
  rw [G.blockForm_sum]
  have hL' : (G.L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  have he : G.binCorrelation j a f g true = (G.T j)⁻¹ •
      ∑ k ∈ range N, ∑ e ∈ G.binPairs j, G.retainedTerm j a f g (k+1) e := by
    unfold binCorrelation
    rw [sum_positive_range]
    simp only [retainedTerm,true_and,ite_not,Complex.real_smul,Complex.ofReal_inv]
    rfl
  rw [he]
  convert hp using 3
  simp only [Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_mul,← mul_assoc]
  congr 1
  field_simp

end
end AllScalesEPSElliott.Stage2Graph.Data

-- AllScalesEPSElliott.Stage2Elliott.BlockAverage
namespace AllScalesEPSElliott.Stage2Graph.Data

open Finset Real
open scoped Classical
noncomputable section
variable (G : Stage2Graph.Data)

private theorem blockForm_norm (j t : ℕ) (a : ℕ → ℕ → ℂ) (f g : ℕ → ℂ)
    {D : ℝ} (hL : 0 ≤ G.L)
    (hrow : ∀ n, 0 < n → ∑ e ∈ G.binPairs j, ‖G.retainedTerm j a f g n e‖ ≤ D) :
    ‖G.blockForm j t a f g‖ ≤ G.L * (G.M * D) := by
  rw [G.blockForm_edges,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hL]
  apply mul_le_mul_of_nonneg_left _ hL
  apply (norm_sum_le ..).trans
  calc
    _ ≤ ∑ _i : Fin G.M, D := by
      apply sum_le_sum
      intro i _
      refine (norm_sum_le ..).trans ((sum_le_sum (fun e _ => ?_)).trans (hrow (blockSite t i.val) (Nat.succ_pos _)))
      split <;> simp
    _ = _ := by simp

theorem averaged_correlation (j : ℕ) (a : ℕ → ℕ → ℂ) (f g : ℕ → ℂ)
    {R : ℕ} {B D T δ : ℝ} (hL : 0 < G.L) (hM : 0 < G.M) (hN : G.M ≤ ⌊G.T j⌋₊)
    (hR : ∀ e ∈ G.binPairs j, G.h*e.2*e.1 ≤ R) (hD : 0 ≤ D) (hB : 0 ≤ B)
    (hrow : ∀ n, 0 < n → ∑ e ∈ G.binPairs j, ‖G.retainedTerm j a f g n e‖ ≤ D)
    (hTf : 0 < G.T j) (hf : ∀ n, 0 < n → ‖f n‖ ≤ 1) (hg : ∀ n, 0 < n → ‖g n‖ ≤ 1)
    (hweight : ∀ i : Fin G.M, let N := ⌊G.T j⌋₊
      (∑ t ∈ range N, let n : ℤ := blockSite t i.val
        if (degree G.Q n : ℝ) ≤ 400 * log G.L then G.siteWeight n else 0) ≤
          2 * (N : ℝ) * G.S)
    (hbad : ∀ s : Bool, let N := ⌊G.T j⌋₊
      (∑ _t ∈ (range N).filter (fun t =>
        G.exceptional j t s (fun e => a e.val.1 e.val.2) T), (N : ℝ)⁻¹) ≤ δ)
    (hok : ∀ t ∈ range ⌊G.T j⌋₊, ∀ s : Bool,
      ¬G.exceptional j t s (fun e => a e.val.1 e.val.2) T →
      ‖G.compressedOp j t s (fun e => a e.val.1 e.val.2)‖ ≤ B) :
    ‖G.binCorrelation j a f g true‖ ≤ 2 * G.S * B/G.L +
      D * (R/G.M + 2*(G.M : ℝ)/⌊G.T j⌋₊ + 1/G.T j + 2*δ) := by
  let N := ⌊G.T j⌋₊
  let A : G.binPairs j → ℂ := fun e => a e.val.1 e.val.2
  let bad (s : Bool) := (range N).filter fun t => G.exceptional j t s A T
  let ex := bad false ∪ bad true
  let good := range N \ ex
  have hn : 0 < (N : ℝ) := by exact_mod_cast hM.trans_le hN
  have hm : 0 < (G.M : ℝ) := by exact_mod_cast hM
  have hsize (s : Bool) : ((bad s).card : ℝ) ≤ δ*N := by
    have h := hbad s
    change (∑ _t ∈ bad s, (N:ℝ)⁻¹) ≤ δ at h
    simpa only [sum_const,nsmul_eq_mul,← div_eq_mul_inv,div_le_iff₀ hn] using h
  have hcard : (ex.card : ℝ) ≤ 2*δ*N := by
    have h := card_union_le (bad false) (bad true)
    have hh : (ex.card : ℝ) ≤ (bad false).card + ((bad true).card : ℝ) := by exact_mod_cast h
    linarith only [hh,hsize false,hsize true]
  have hsub : ex ⊆ range N := union_subset (filter_subset ..) (filter_subset ..)
  have hgc : ∀ t ∈ good, ∀ s : Bool, ‖G.compressedOp j t s A‖ ≤ B := by
    intro t ht s
    obtain ⟨ht',hh⟩ := mem_sdiff.mp ht
    apply hok t ht' s
    intro he
    apply hh
    cases s
    · exact mem_union_left _ (mem_filter.mpr ⟨ht',he⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨ht',he⟩)
  have hweight' (F : ℕ → ℂ) (hF : ∀ n, 0 < n → ‖F n‖ ≤ 1) :
      ∑ t ∈ good, ‖G.testVector t F‖ ^ 2 ≤ G.M * (2*N*G.S) :=
    (sum_le_sum_of_subset_of_nonneg (sdiff_subset) (by intros; positivity)).trans
      (G.test_squared_sum j F hF hweight)
  have hs : 0 ≤ G.S := prod_nonneg fun _ _ => by positivity
  have hu := hweight' (fun n => star (f n)) (by simpa using hf)
  have hv := hweight' g hg
  have good_bound : ‖∑ t ∈ good, G.blockForm j t a f g‖ ≤ B * (G.M * (2*N*G.S)) := by
    refine (G.good_forward_test j A _ _ good hB hgc).trans (mul_le_mul_of_nonneg_left ?_ hB)
    exact (mul_le_mul (sqrt_le_sqrt hu) (sqrt_le_sqrt hv) (sqrt_nonneg _) (sqrt_nonneg _)).trans_eq
      (Real.mul_self_sqrt (by positivity))
  have bad_bound : ‖∑ t ∈ ex, G.blockForm j t a f g‖ ≤ (2*δ*N)*(G.L*(G.M*D)) := by
    apply (norm_sum_le ..).trans
    calc
      _ ≤ ∑ _t ∈ ex, G.L*(G.M*D) := sum_le_sum fun t _ => G.blockForm_norm j t a f g hL.le hrow
      _ ≤ _ := by simpa only [sum_const,nsmul_eq_mul] using mul_le_mul_of_nonneg_right hcard (by positivity)
  have total := norm_add_le (∑ t ∈ good, G.blockForm j t a f g) (∑ t ∈ ex, G.blockForm j t a f g)
  rw [sum_sdiff hsub] at total
  have htotal := total.trans (add_le_add good_bound bad_bound)
  have hp := G.block_prefix_error j a f g hL hM hN hR hD hrow hTf
  let Z := (((G.L * G.M * N : ℝ) : ℂ))⁻¹ * (∑ t ∈ range N, G.blockForm j t a f g)
  have hnorm : ‖Z‖ ≤ 2*G.S*B/G.L + D*(2*δ) := by
    dsimp only [Z]
    rw [norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
    rw [inv_mul_eq_div, div_le_iff₀ (by positivity)]
    exact htotal.trans_eq (by field_simp)
  apply (norm_le_insert' (G.binCorrelation j a f g true) Z).trans
  change ‖Z - G.binCorrelation j a f g true‖ ≤ D * (R/G.M + 2*(G.M : ℝ)/N + 1/G.T j) at hp
  rw [norm_sub_rev] at hp
  rw [mul_add]
  exact (add_le_add hnorm hp).trans_eq (by ring)

end
end AllScalesEPSElliott.Stage2Graph.Data

-- AllScalesEPSElliott.Stage2Elliott.GraphRowsPrefix
namespace AllScalesEPSElliott.Stage2Graph.Data

open Finset Real
open scoped Classical
noncomputable section

theorem cut_prefix_row (G : Stage2Graph.Data) {A : ℝ} (hA : G.Admissible A)
    (hW : 0 < G.W) (j n : ℕ) (hn : 0 < n) (a : ℕ → ℕ → ℂ)
    (f g : ℕ → ℂ) (ha : ∀ d q, ‖a d q‖ ≤ 1)
    (hf : ∀ n, 0 < n → ‖f n‖ ≤ 1) (hg : ∀ n, 0 < n → ‖g n‖ ≤ 1) :
    ∑ e ∈ G.binPairs j, ‖if G.keepPair j n e.1 e.2 then G.summand a f g n e.1 e.2 else 0‖ ≤
      (G.K/G.L) * (5:ℝ)^(400*log G.L) * (8*G.W)^G.J := by
  have hL := zero_lt_one.trans_le hA.1
  have hK := exp_nonneg (4*G.J)
  let C (e : ℕ × ℕ) := ‖if G.keepPair j n e.1 e.2 then G.summand a f g n e.1 e.2 else 0‖
  have hc (d : ℕ) (e : ℕ × ℕ) :
      (if e.1 = d then C e else 0) ≤
        G.rowPadding j d n e * |centered d n| * (G.siteWeight n / G.L) := by
    have hb := G.rowPadding_nonneg hA j d n e
    have hw := G.siteWeight_pos n
    have H := mul_nonneg (mul_nonneg hb (abs_nonneg (centered d n))) (div_nonneg hw.le hL.le)
    by_cases he : e.1 = d
    · subst d
      by_cases hk : G.keepPair j n e.1 e.2
      · by_cases h : e.2 ∣ n ∧ G.congruent n e.1 e.2
        · have hd := hk.1.1
          have hu : 0 ≤ u e.2 := pow_nonneg (by norm_num) _
          simp only [C,hk,summand,h,hd,rowPadding,and_self,↓reduceIte,
            norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hu]
          calc
            _ ≤ (u e.2 * |centered e.1 n|)*1*1*1 := by
              gcongr
              · exact ha _ _
              · exact hf n hn
              · exact hg _ (Nat.add_pos_left hn _)
            _ = _ := by field_simp
        · simpa [C,hk,summand,h] using H
      · simpa [C,hk] using H
    · simpa [he] using H
  by_cases hdeg : (degree G.P n:ℝ) ≤ 6*G.W*G.J ∧ (degree G.Q n:ℝ) ≤ 400*log G.L
  · have hw := G.siteWeight_pos n
    have hwB : G.siteWeight n ≤ (5:ℝ)^(400*log G.L) := by
      rw [siteWeight,← rpow_natCast]
      exact rpow_le_rpow_of_exponent_le (by norm_num) hdeg.2
    have hD : ∑ e ∈ G.binPairs j, C e = ∑ d ∈ G.D, ∑ e ∈ G.binPairs j,
        if e.1 = d then C e else 0 := by
      rw [sum_comm]
      apply sum_congr rfl
      intro e he
      simp [(mem_product.mp (mem_filter.mp he).1).1]
    change ∑ e ∈ G.binPairs j, C e ≤ _
    rw [hD]
    calc
      _ ≤ ∑ d ∈ G.D, (G.K*|centered d n|)*(G.siteWeight n/G.L) := by
        apply sum_le_sum
        intro d _
        refine (sum_le_sum fun e _ => hc d e).trans ?_
        rw [← sum_mul,← sum_mul]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (G.rowPadding_sum hA j d n)
          (abs_nonneg _)) (div_nonneg hw.le hL.le)
      _ = (G.K/G.L)*G.siteWeight n * ∑ d ∈ G.D, |centered d n| := by
        rw [← sum_mul,← mul_sum]; ring
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hwB (div_nonneg hK hL.le))
        (G.centered_abs_degree hA hW n hdeg.1) (sum_nonneg fun _ _ => abs_nonneg _) (mul_nonneg (div_nonneg hK hL.le) (rpow_nonneg (by norm_num) _))
  · have hz (e : ℕ × ℕ) : ¬ G.keepPair j n e.1 e.2 :=
      fun h => hdeg ⟨h.1.2,h.1.1.1⟩
    simp only [hz,↓reduceIte,norm_zero,sum_const_zero]
    exact mul_nonneg (mul_nonneg (div_nonneg hK hL.le) (rpow_nonneg (by norm_num) _))
      (pow_nonneg (by positivity) _)

end
end AllScalesEPSElliott.Stage2Graph.Data
