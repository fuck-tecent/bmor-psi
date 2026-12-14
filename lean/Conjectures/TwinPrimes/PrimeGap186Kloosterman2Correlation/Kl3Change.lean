import Conjectures.Goldbach.Deligne1977HyperKloostermanKl3PrimeBound

/- Adapted for PrimeGap186 from Conjectures.Goldbach.FriedlanderIwaniec1985Tau3Ap58over115.Kl3Change.
Source revision f4c721348ad9eaa771f94ca31ca511989fca50c4. Apache-2.0.
Local paths, restricted dependency set and the improved prime threshold. -/
/- The normalization in scale_proj_bound follows Google DeepMind formal-papers,
   Apache-2.0. The other estimates are obtained from the public Koszul API.
   https://github.com/google-deepmind/formal-papers/blob/7308d778fb017668cbed66cd6ebb2cd693f6d181/PaperLib/NumberTheory/LanglandsTrace/DeligneBound/DworkKoszul.lean
   https://github.com/google-deepmind/formal-papers/blob/7308d778fb017668cbed66cd6ebb2cd693f6d181/LICENSE
-/

/-!
# A change of basis for the rank-three Dwork module

The columns are the old cyclic coordinates of the monomials 1, γ X₀ and γ² X₀ X₁
multiplied by a common analytic unit. The estimates use the leading monomial
projection in the Dwork complex. We check invertibility by estimating the
determinant, allowing different weights on the three basis vectors.
-/

noncomputable section
namespace Dwork.Birch.Kl3
open scoped Matrix

section WeightedDet

variable {R : Type*} [NormedCommRing R] [IsUltrametricDist R] [NormOneClass R]

private lemma norm_prod_diff {ι : Type*} (s : Finset ι) (f g : ι → R) (w : ι → ℝ)
    (hf : ∀ i, ‖f i - g i‖ < w i) (hg : ∀ i, ‖g i‖ ≤ w i) :
    ‖∏ i ∈ s, f i - ∏ i ∈ s, g i‖ < ∏ i ∈ s, w i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hwi := (norm_nonneg _).trans_lt (hf i)
    have hws := (norm_nonneg _).trans_lt ih
    have hu : ‖f i‖ ≤ w i := by
      calc
        _ = ‖f i - g i + g i‖ := by rw [sub_add_cancel]
        _ ≤ _ := (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hf i).le (hg i))
    have hv : ‖∏ j ∈ s, g j‖ ≤ ∏ j ∈ s, w j := by
      refine (Finset.norm_prod_le _ _).trans ?_
      exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun j _ => hg j)
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.prod_insert hi,
      show f i * (∏ j ∈ s, f j) - g i * ∏ j ∈ s, g j =
        f i * ((∏ j ∈ s, f j) - ∏ j ∈ s, g j) + (f i - g i) * ∏ j ∈ s, g j by ring]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ?_)
    · exact (norm_mul_le _ _).trans_lt ((mul_le_mul_of_nonneg_right hu
        (norm_nonneg _)).trans_lt (mul_lt_mul_of_pos_left ih hwi))
    · exact (norm_mul_le _ _).trans_lt ((mul_le_mul_of_nonneg_left hv
        (norm_nonneg _)).trans_lt (mul_lt_mul_of_pos_right (hf i) hws))

private lemma matrix_unit [CompleteSpace R] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι R) (w : ι → ℝ) (hw : ∀ i, 0 < w i)
    (hu : ∀ i j, ‖U i j - (1 : Matrix ι ι R) i j‖ * w i < w j) :
    IsUnit U := by
  have h : ‖U.det - (1 : Matrix ι ι R).det‖ < 1 := by
    rw [Matrix.det_apply', Matrix.det_apply', ← Finset.sum_sub_distrib]
    apply lt_of_le_of_lt (Finset.univ_nonempty.norm_sum_le_sup'_norm _)
    apply (Finset.sup'_lt_iff _).mpr
    intro σ _
    rw [← mul_sub]
    refine (norm_mul_le _ _).trans_lt ((mul_le_of_le_one_left (norm_nonneg _)
      (IsUltrametricDist.norm_intCast_le_one R _)).trans_lt ?_)
    have ht := norm_prod_diff Finset.univ (fun i => U (σ i) i)
      (fun i => (1 : Matrix ι ι R) (σ i) i) (fun i => w i / w (σ i))
      (fun i => (lt_div_iff₀ (hw _)).mpr (hu _ _)) (fun i => by
        by_cases he : σ i = i
        · simp [Matrix.one_apply, he, (hw i).ne']
        · rw [Matrix.one_apply, ite_eq_right he, norm_zero]
          exact div_nonneg (hw _).le (hw _).le)
    rw [Finset.prod_div_distrib, Equiv.prod_comp σ w,
      div_self (Finset.prod_pos (fun i _ => hw i)).ne'] at ht
    exact ht
  rw [Matrix.det_one, norm_sub_rev] at h
  rw [Matrix.isUnit_iff_isUnit_det]
  simpa only [sub_sub_cancel] using isUnit_one_sub_of_norm_lt_one h

end WeightedDet

abbrev Space (p : ℕ) [Fact p.Prime] := DworkSpace p 3 (dworkB p)

abbrev rad (p : ℕ) [Fact p.Prime] := dworkRadius p 3 (dworkB p)

abbrev Mat (p : ℕ) [Fact p.Prime] (r : PosReal) :=
  Matrix (Fin 3) (Fin 3) (TateDisk p r)

variable {p : ℕ} [Fact p.Prime]

def expVec (j : Fin 3) (i : Fin 3) : ℕ := if i.val < j.val then 1 else 0

def vec (p : ℕ) [Fact p.Prime] (j : Fin 3) : Space p :=
  (dworkGamma p) ^ j.val • DworkSpace.monomial (expVec j) 1

def H (h : Space p) : Mat p (rad p) :=
  fun i j => cyclicCoord le_rfl dworkB_le_p_mul_dworkC 1 i (h * vec p j)

private def weight (p : ℕ) (j : Fin 3) : ℝ :=
  (p : ℝ) ^ ((dworkB p - 1 / ((p : ℝ) - 1)) * (j.val : ℝ))

private lemma weight_pos (p : ℕ) [Fact p.Prime] (j : Fin 3) : 0 < weight p j :=
  Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Fact.out : p.Prime).pos) _

private lemma norm_vec (j : Fin 3) : ‖vec p j‖ = weight p j := by
  have hp : 0 < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have he : (∑ i : Fin 3, (expVec j i : ℝ)) = j.val := by
    rw [Fin.sum_univ_three]
    fin_cases j <;> norm_num [expVec]
  rw [vec, norm_smul, norm_pow, norm_dworkGamma, DworkSpace.norm_monomial,
    norm_one, one_mul, dworkWeight_val, he, ← Real.rpow_natCast,
    ← Real.rpow_mul hp.le, ← Real.rpow_add hp, weight]
  congr 1
  ring

private lemma scale_proj_bound (i : Fin 3) (f : Space p) :
    ‖(dworkGammaSigned p 1)⁻¹ ^ i.val • projCoord i f‖ * weight p i ≤ ‖f‖ := by
  have hp : 0 < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hcancel : ‖(dworkGammaSigned p 1)⁻¹ ^ i.val‖ * weight p i =
      (p : ℝ) ^ (dworkB p * (i.val : ℝ)) := by
    rw [weight, norm_pow, norm_inv, norm_dworkGammaSigned, ← Real.rpow_neg hp.le,
      ← Real.rpow_natCast, ← Real.rpow_mul hp.le, ← Real.rpow_add hp]
    congr 1
    ring
  rw [norm_smul, mul_right_comm, hcancel, mul_comm]
  exact norm_projCoord_mul_le_norm i f

private lemma scale_proj_vec (i j : Fin 3) :
    (dworkGammaSigned p 1)⁻¹ ^ i.val • projCoord i (vec p j) =
      (1 : Mat p (rad p)) i j := by
  have hc : (projCoord i (monoBasis j : Space p)) =
      (1 : Mat p (rad p)) i j := by
    simpa only [map_one, one_mul, Matrix.one_apply] using
      (projCoord_ofTateDisk_mul_monoBasis (1 : TateDisk p (rad p)) i j)
  have hγ : dworkGamma p ≠ 0 := by
    simpa [dworkGammaSigned] using (dworkGammaSigned_ne_zero (p := p) 1)
  have hproj : leadingProj (DworkSpace.monomial (expVec j) 1 : Space p) = monoBasis j :=
    leadingProj_monomial_indicator j
  rw [vec, map_smul, ← projCoord_leadingProj, hproj, hc,
    smul_smul, Matrix.one_apply]
  by_cases he : i = j
  · subst j
    simp only [dworkGammaSigned, Units.val_one, Int.cast_one, one_mul,
      ← mul_pow, inv_mul_cancel₀ hγ, one_pow, one_smul]
  · simp [he]

/-- The transition from the gauge-twisted monomials to the old cyclic basis is
invertible on the full disk of radius p^(3b). -/
theorem H_unit (h : Space p) (hh : ‖h - 1‖ < 1) : IsUnit (H h) := by
  refine matrix_unit _ (weight p) (weight_pos p) fun i j => ?_
  have hw := weight_pos p i
  have hw' := weight_pos p j
  have hnorm : ‖h * vec p j‖ ≤ weight p j := by
    have hle : ‖h‖ ≤ 1 := by
      simpa only [sub_add_cancel, norm_one] using
        (DworkSpace.norm_add_le_max (h - 1) 1).trans (max_le hh.le (by simp : ‖(1 : Space p)‖ ≤ 1))
    exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hle).trans_eq
      (norm_vec j))
  let f := h * vec p j
  let x := (dworkGammaSigned p 1)⁻¹ ^ i.val • projCoord i f
  have h₁ : ‖H h i j - x‖ * weight p i < weight p j := by
    have he : (p : ℝ) ^ (-(1 : ℝ) / 4) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast (Fact.out : p.Prime).one_lt)
        (by norm_num)
    refine (norm_cyclicCoord_sub_scaled_projCoord_le le_rfl dworkB_le_p_mul_dworkC 1 i f).trans_lt ?_
    exact (mul_le_mul_of_nonneg_left hnorm (by positivity)).trans_lt
      (mul_lt_of_lt_one_left hw' he)
  have h₂ : ‖x - (1 : Mat p (rad p)) i j‖ * weight p i < weight p j := by
    dsimp only [x, f]
    rw [← scale_proj_vec, ← smul_sub, ← map_sub]
    refine (scale_proj_bound _ _).trans_lt ?_
    rw [← sub_one_mul]
    exact (norm_mul_le _ _).trans_lt (by
      rw [norm_vec]
      exact mul_lt_of_lt_one_left hw' hh)
  rw [← sub_add_sub_cancel _ x _]
  refine (mul_le_mul_of_nonneg_right (TateDisk.norm_add_le_max _ _) hw.le).trans_lt ?_
  rw [max_mul_of_nonneg _ _ hw.le]
  exact max_lt h₁ h₂

end Dwork.Birch.Kl3
