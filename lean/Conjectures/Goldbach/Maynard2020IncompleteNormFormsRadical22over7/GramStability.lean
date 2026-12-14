import Conjectures.Goldbach.Maynard2020IncompleteNormFormsAsymptotic4k.ReducedBasis
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsRadical22over7.ArchDirectionSum
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsRadical22over7.KernelSeparation
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsAsymptotic4k.BoundaryBoxes

/- Adapted for the range 3*k < n from Conjectures.Goldbach.Maynard2020IncompleteNormFormsAsymptotic4k.GramStability (goldbach-proofs, commit 2089407, Apache-2.0). -/

namespace MaynardKernelPerturbation

open Module MeasureTheory Finset

noncomputable section

section Transport

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (U V : E →ₗ[ℝ] F) (R : F →L[ℝ] E)

def transport (hR : Function.RightInverse R V) : U.ker →ₗ[ℝ] V.ker :=
  ((LinearMap.id - R.toLinearMap.comp V).comp U.ker.subtype).codRestrict V.ker (by
    intro x
    change V (x.val - R (V x.val)) = 0
    rw [map_sub,hR _,sub_self])

theorem transport_apply (hR : Function.RightInverse R V) (x : U.ker) :
    (transport U V R hR x).val = x.val - R (V x.val) := rfl

variable [FiniteDimensional ℝ E] {δ : ℝ}

omit R in
theorem kernel_finrank_eq (hU : Function.Surjective U) (hV : Function.Surjective V) :
    finrank ℝ U.ker = finrank ℝ V.ker := by
  have hu := U.finrank_range_add_finrank_ker
  have hv := V.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hU] at hu
  rw [LinearMap.range_eq_top.mpr hV] at hv
  exact Nat.add_left_cancel (hu.trans hv.symm)

theorem transport_close (hR : Function.RightInverse R V)
    (hsmall : ‖R‖ * ‖(U-V).toContinuousLinearMap‖ ≤ δ) (x : U.ker) :
    ‖(transport U V R hR x).val - x.val‖ ≤ δ * ‖x‖ := by
  have hx : U x.val = 0 := x.property
  have hV : ‖V x.val‖ ≤ ‖(U-V).toContinuousLinearMap‖ * ‖x‖ := by
    have h := (U-V).toContinuousLinearMap.le_opNorm x.val
    change ‖U x.val - V x.val‖ ≤ _ at h
    rwa [hx,zero_sub,norm_neg] at h
  rw [transport_apply,sub_right_comm,sub_self,zero_sub,norm_neg]
  calc
    _ ≤ ‖R‖ * ‖V x.val‖ := R.le_opNorm _
    _ ≤ ‖R‖ * (‖(U-V).toContinuousLinearMap‖ * ‖x‖) :=
      mul_le_mul_of_nonneg_left hV (norm_nonneg _)
    _ ≤ _ := by rw [←mul_assoc]; exact mul_le_mul_of_nonneg_right hsmall (norm_nonneg _)

theorem transport_bounds (hR : Function.RightInverse R V)
    (hsmall : ‖R‖ * ‖(U-V).toContinuousLinearMap‖ ≤ δ) (x : U.ker) :
    (1-δ)*‖x‖ ≤ ‖transport U V R hR x‖ ∧ ‖transport U V R hR x‖ ≤ (1+δ)*‖x‖ := by
  have h := (abs_norm_sub_norm_le (transport U V R hR x).val x.val).trans
    (transport_close U V R hR hsmall x)
  rw [Submodule.norm_coe,Submodule.norm_coe,abs_le] at h
  constructor <;> linarith only [h]

theorem transport_injective (hR : Function.RightInverse R V)
    (hsmall : ‖R‖ * ‖(U-V).toContinuousLinearMap‖ ≤ δ) (hδ : δ<1) :
    Function.Injective (transport U V R hR) := by
  rw [←LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro x hx
  have h := (transport_bounds U V R hR hsmall x).1
  rw [hx,norm_zero] at h
  exact norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right h (sub_pos.mpr hδ))

def equiv (hU : Function.Surjective U) (hR : Function.RightInverse R V)
    (hsmall : ‖R‖ * ‖(U-V).toContinuousLinearMap‖ ≤ δ) (hδ : δ<1) :
    U.ker ≃ₗ[ℝ] V.ker :=
  LinearEquiv.ofInjectiveOfFinrankEq (transport U V R hR) (transport_injective U V R hR hsmall hδ)
    (kernel_finrank_eq U V hU hR.surjective)

theorem equiv_apply (hU : Function.Surjective U) (hR : Function.RightInverse R V)
    (hsmall : ‖R‖ * ‖(U-V).toContinuousLinearMap‖ ≤ δ) (hδ : δ<1) (x : U.ker) :
    (equiv U V R hU hR hsmall hδ x).val = x.val - R (V x.val) := rfl

theorem equiv_close (hU : Function.Surjective U) (hR : Function.RightInverse R V)
    (hsmall : ‖R‖ * ‖(U-V).toContinuousLinearMap‖ ≤ δ) (hδ : δ<1) (x : U.ker) :
    ‖(equiv U V R hU hR hsmall hδ x).val - x.val‖ ≤ δ * ‖x‖ :=
  transport_close U V R hR hsmall x

theorem equiv_symm_close (hU : Function.Surjective U) (hR : Function.RightInverse R V)
    (hsmall : ‖R‖ * ‖(U-V).toContinuousLinearMap‖ ≤ δ) (hδ : δ<1) (y : V.ker) :
    ‖((equiv U V R hU hR hsmall hδ).symm y).val - y.val‖ ≤ δ / (1-δ) * ‖y‖ := by
  let T := equiv U V R hU hR hsmall hδ
  have h := equiv_close U V R hU hR hsmall hδ (T.symm y)
  have h' : (1-δ)*‖T.symm y‖ ≤ ‖T (T.symm y)‖ := (transport_bounds U V R hR hsmall _).1
  change ‖(T (T.symm y)).val - (T.symm y).val‖ ≤ _ at h
  rw [T.apply_symm_apply] at h h'
  have hδ₀ : 0 ≤ δ := (mul_nonneg (norm_nonneg _) (norm_nonneg _)).trans hsmall
  rw [norm_sub_rev,div_mul_eq_mul_div]
  apply h.trans
  rw [le_div_iff₀ (sub_pos.mpr hδ),mul_assoc,mul_comm _ (1-δ)]
  exact mul_le_mul_of_nonneg_left h' hδ₀

end Transport

section NormDet

variable {A B : Type*} [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    [NormedAddCommGroup B] [InnerProductSpace ℝ B] [FiniteDimensional ℝ A]

theorem normDet_upper (T : A →ₗ[ℝ] B) {u : ℝ} (hu : ∀ x, ‖T x‖ ≤ u * ‖x‖) :
    T.normDet ≤ u ^ finrank ℝ A := by
  let b := stdOrthonormalBasis ℝ A
  have hgram : T.normDet^2 = (Matrix.gram ℝ (fun i => T (b i))).det := by
    simpa only [RCLike.ofReal_real_eq_id,id_eq] using T.normDet_sq_eq_det_gram b
  calc
    _ = Real.sqrt (Matrix.gram ℝ (fun i => T (b i))).det := by rw [←hgram,Real.sqrt_sq T.normDet_nonneg]
    _ ≤ ∏ i, ‖T (b i)‖ := MaynardGramCoordinates.gram_hadamard _
    _ ≤ ∏ _ : Fin (finrank ℝ A), u := by
      apply prod_le_prod₀ (fun _ _ => norm_nonneg _)
      intro i _
      simpa only [b.norm_eq_one,mul_one] using hu (b i)
    _ = _ := by rw [prod_const,card_univ,Fintype.card_fin]

variable [FiniteDimensional ℝ B]

theorem normDet_bounds (T : A ≃ₗ[ℝ] B) {l u : ℝ} (hl : 0<l)
    (h : ∀ x, l*‖x‖ ≤ ‖T x‖ ∧ ‖T x‖ ≤ u*‖x‖) :
    l ^ finrank ℝ A ≤ T.toLinearMap.normDet ∧ T.toLinearMap.normDet ≤ u ^ finrank ℝ A := by
  refine ⟨?_,normDet_upper T.toLinearMap (fun x => (h x).2)⟩
  have hi (y : B) : ‖T.symm y‖ ≤ l⁻¹ * ‖y‖ := by
    apply (le_inv_mul_iff₀ hl).mpr
    simpa only [T.apply_symm_apply] using (h (T.symm y)).1
  have hb := normDet_upper T.symm.toLinearMap hi
  rw [←T.finrank_eq,inv_pow] at hb
  have he := LinearMap.normDet_comp_of_finrank_eq T.toLinearMap T.symm.toLinearMap T.finrank_eq
  rw [T.symm_comp,LinearMap.normDet_id] at he
  have hv := he.le.trans (mul_le_mul_of_nonneg_right hb T.toLinearMap.normDet_nonneg)
  simpa only [mul_one] using (le_inv_mul_iff₀ (pow_pos hl _)).mp hv

variable [MeasurableSpace A] [BorelSpace A] [MeasurableSpace B] [BorelSpace B]

theorem image_volume (T : A ≃ₗ[ℝ] B) (S : Set A) :
    volume.real (T '' S) = T.toLinearMap.normDet * volume.real S := by
  have he := T.toLinearMap.euclideanHausdorffMeasure_image_eq_normDet_mul_volume S
  rw [T.finrank_eq,InnerProductSpace.euclideanHausdorffMeasure_eq_volume] at he
  change volume (T '' S) = _ at he
  rw [Measure.real,he,ENNReal.toReal_mul,ENNReal.toReal_ofReal T.toLinearMap.normDet_nonneg]
  rfl

theorem image_volume_bounds (T : A ≃ₗ[ℝ] B) {l u : ℝ} (hl : 0<l)
    (h : ∀ x, l*‖x‖ ≤ ‖T x‖ ∧ ‖T x‖ ≤ u*‖x‖) (S : Set A) :
    l ^ finrank ℝ A * volume.real S ≤ volume.real (T '' S) ∧
      volume.real (T '' S) ≤ u ^ finrank ℝ A * volume.real S := by
  rw [image_volume]
  obtain ⟨h₁,h₂⟩ := normDet_bounds T hl h
  exact ⟨mul_le_mul_of_nonneg_right h₁ measureReal_nonneg,
    mul_le_mul_of_nonneg_right h₂ measureReal_nonneg⟩

end NormDet

section KernelVolume

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (U V : E →ₗ[ℝ] F) (R : F →L[ℝ] E)
    (hU : Function.Surjective U) (hR : Function.RightInverse R V)
    {δ : ℝ} (hsmall : ‖R‖ * ‖(U-V).toContinuousLinearMap‖ ≤ δ) (hδ : δ<1)

theorem equiv_normDet :
    (1-δ)^finrank ℝ U.ker ≤ (equiv U V R hU hR hsmall hδ).toLinearMap.normDet ∧
      (equiv U V R hU hR hsmall hδ).toLinearMap.normDet ≤ (1+δ)^finrank ℝ U.ker :=
  normDet_bounds (equiv U V R hU hR hsmall hδ) (sub_pos.mpr hδ)
    (transport_bounds U V R hR hsmall)

private theorem pow_dist_one (d : ℕ) {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 2) :
    |x^d-1| ≤ |x-1| * d * 2^(d-1) := by
  have h := abs_pow_sub_pow_le x 1 d
  rw [one_pow,abs_of_nonneg hx,abs_one] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (le_max_of_le_left hx) (max_le hx' one_le_two) _) (by positivity))

theorem equiv_normDet_error :
    |(equiv U V R hU hR hsmall hδ).toLinearMap.normDet - 1| ≤
      δ * (finrank ℝ U.ker:ℝ) * 2^(finrank ℝ U.ker-1) := by
  have hδ₀ : 0 ≤ δ := (mul_nonneg (norm_nonneg _) (norm_nonneg _)).trans hsmall
  have hp := pow_dist_one (finrank ℝ U.ker) (show 0 ≤ 1+δ by linarith) (by linarith)
  have hm := pow_dist_one (finrank ℝ U.ker) (sub_nonneg.mpr hδ.le) (by linarith)
  rw [add_sub_cancel_left,abs_of_nonneg hδ₀,abs_sub_le_iff] at hp
  rw [sub_right_comm,sub_self,zero_sub,abs_neg,abs_of_nonneg hδ₀,abs_sub_le_iff] at hm
  obtain ⟨hl,hu⟩ := equiv_normDet U V R hU hR hsmall hδ
  exact abs_sub_le_iff.mpr ⟨(sub_le_sub hu le_rfl).trans hp.1,
    (sub_le_sub_left hl 1).trans hm.2⟩

theorem equiv_volume [MeasurableSpace E] [BorelSpace E] (S : Set U.ker) :
    (1-δ)^finrank ℝ U.ker * volume.real S ≤ volume.real (equiv U V R hU hR hsmall hδ '' S) ∧
    volume.real (equiv U V R hU hR hsmall hδ '' S) ≤ (1+δ)^finrank ℝ U.ker * volume.real S :=
  image_volume_bounds (equiv U V R hU hR hsmall hδ) (sub_pos.mpr hδ)
    (transport_bounds U V R hR hsmall) S

theorem equiv_volume_error [MeasurableSpace E] [BorelSpace E] (S : Set U.ker) :
    |volume.real (equiv U V R hU hR hsmall hδ '' S) - volume.real S| ≤
      δ * (finrank ℝ U.ker:ℝ) * 2^(finrank ℝ U.ker-1) * volume.real S := by
  rw [image_volume,←sub_one_mul,abs_mul,abs_of_nonneg (measureReal_nonneg (μ:=volume) (s:=S))]
  exact mul_le_mul_of_nonneg_right (equiv_normDet_error U V R hU hR hsmall hδ) measureReal_nonneg

end KernelVolume

end
end MaynardKernelPerturbation

namespace MaynardMinorRight

open Finset MaynardReducedKernel MaynardArchDirection MaynardDoubleKernel
open MaynardLattice MaynardSplitRows MaynardMinorModel
open scoped Classical

noncomputable section

variable {κ ι : Type*} [Fintype κ] [DecidableEq κ] {n k : ℕ}

private theorem det_bound {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    {M : ℝ} (hA : ∀ i j, |A i j| ≤ M) :
    |A.det| ≤ (m.factorial : ℝ) * M^m := by
  rw [Matrix.det_apply']
  apply (abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ _ : Equiv.Perm (Fin m), M^m := by
      apply sum_le_sum
      intro σ _
      rw [abs_mul,abs_unit_intCast,one_mul,Finset.abs_prod]
      calc
        _ ≤ ∏ _ : Fin m, M := prod_le_prod₀ (fun i _ => abs_nonneg _) (fun i _ => hA (σ i) i)
        _ = _ := by simp
    _ = _ := by simp [Fintype.card_perm]

theorem adjugate_entry (A : Matrix κ κ ℝ) (hd : 0 < Fintype.card κ) {M : ℝ}
    (hA : ∀ i j, |A i j| ≤ M) (i j : κ) :
    |A.adjugate i j| ≤ ((Fintype.card κ-1).factorial:ℝ) * M^(Fintype.card κ-1) := by
  let m := Fintype.card κ - 1
  let e : Fin (m+1) ≃ κ :=
    (Fintype.equivFinOfCardEq (show Fintype.card κ = m+1 by unfold m; omega)).symm
  obtain ⟨u,rfl⟩ := e.surjective i
  obtain ⟨v,rfl⟩ := e.surjective j
  change |(A.adjugate.submatrix e e) u v| ≤ _
  rw [← Matrix.adjugate_submatrix_equiv_self,Matrix.adjugate_fin_succ_eq_det_submatrix,
    abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  exact det_bound _ (fun i j => hA (e (v.succAbove i)) (e (u.succAbove j)))

def columns (J : κ ↪ Fin n) : Matrix (Fin n) κ ℝ :=
  Matrix.of fun i j => if i = J j then 1 else 0

omit [Fintype κ] [DecidableEq κ] in
theorem mul_columns (A : Matrix κ (Fin n) ℝ) (J : κ ↪ Fin n) :
    A * columns J = A.submatrix id J := by
  ext i j
  simp [Matrix.mul_apply,columns]

private theorem columns_entry (J : κ ↪ Fin n) (A : Matrix κ κ ℝ)
    {M : ℝ} (hM : 0 ≤ M) (hA : ∀ i j, |A i j| ≤ M) (i : Fin n) (j : κ) :
    |(columns J * A) i j| ≤ M := by
  rw [Matrix.mul_apply]
  by_cases h : ∃ r, i=J r
  · obtain ⟨r,rfl⟩ := h
    simpa [columns] using hA r j
  · push Not at h
    simpa [columns,h] using hM

def rightMatrix (A : Matrix κ (Fin n) ℝ) (J : κ ↪ Fin n) : Matrix (Fin n) κ ℝ :=
  (A.submatrix id J).det⁻¹ • (columns J * (A.submatrix id J).adjugate)

theorem mul_rightMatrix (A : Matrix κ (Fin n) ℝ) (J : κ ↪ Fin n)
    (hdet : (A.submatrix id J).det ≠ 0) : A * rightMatrix A J = 1 := by
  rw [rightMatrix,Matrix.mul_smul,←Matrix.mul_assoc,mul_columns,Matrix.mul_adjugate,
    smul_smul,inv_mul_cancel₀ hdet,one_smul]

theorem rightMatrix_entry (A : Matrix κ (Fin n) ℝ) (J : κ ↪ Fin n)
    (hd : 0 < Fintype.card κ) {M H : ℝ} (hM : 0 ≤ M) (hH : 0 < H)
    (hA : ∀ i j, |A i j| ≤ M) (hdet : H ≤ |(A.submatrix id J).det|) (i : Fin n) (j : κ) :
    |rightMatrix A J i j| ≤ ((Fintype.card κ-1).factorial:ℝ) * M^(Fintype.card κ-1) / H := by
  rw [rightMatrix,Matrix.smul_apply,smul_eq_mul,abs_mul,abs_inv,← div_eq_inv_mul]
  apply div_le_div₀ (by positivity) _ hH hdet
  exact columns_entry J _ (by positivity)
    (adjugate_entry (A.submatrix id J) hd (fun r t => hA r (J t))) i j

theorem euclidean_norm_le [Fintype ι] (A : Matrix ι κ ℝ)
    {W : ℝ} (hW : 0 ≤ W) (hA : ∀ i j, |A i j| ≤ W) :
    ‖A.toEuclideanLin.toContinuousLinearMap‖ ≤
      Real.sqrt (Fintype.card ι) * (Fintype.card κ:ℝ) * W := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  let B := (Fintype.card κ:ℝ) * W * ‖x‖
  have hB : 0 ≤ B := by unfold B; positivity
  have hc (i : ι) : ‖A.toEuclideanLin x i‖ ≤ B := by
    change ‖∑ j, A i j * x j‖ ≤ B
    calc
      _ ≤ ∑ j, ‖A i j * x j‖ := norm_sum_le ..
      _ ≤ ∑ _j : κ, W * ‖x‖ := by
        apply sum_le_sum
        intro j _
        rw [norm_mul,Real.norm_eq_abs (A i j)]
        exact mul_le_mul (hA i j) (PiLp.norm_apply_le x j) (norm_nonneg _) hW
      _ = B := by rw [sum_const,card_univ,nsmul_eq_mul,← mul_assoc]
  change ‖A.toEuclideanLin x‖ ≤ _
  rw [EuclideanSpace.norm_eq]
  calc
    _ ≤ Real.sqrt (∑ _ : ι, B^2) :=
      Real.sqrt_le_sqrt (sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hc i) 2)
    _ = _ := by
      rw [sum_const,card_univ,nsmul_eq_mul,Real.sqrt_mul (Nat.cast_nonneg _),Real.sqrt_sq hB]
      unfold B
      ring

theorem matrix_right_inverse (A : Matrix κ (Fin n) ℝ) (J : κ ↪ Fin n)
    (hd : 0 < Fintype.card κ) {M H : ℝ} (hM : 0 ≤ M) (hH : 0 < H)
    (hA : ∀ i j, |A i j| ≤ M) (hdet : H ≤ |(A.submatrix id J).det|) :
    ∃ R : EuclideanSpace ℝ κ →L[ℝ] EuclideanSpace ℝ (Fin n),
      Function.RightInverse R A.toEuclideanLin ∧
      ‖R‖ ≤ Real.sqrt n * (Fintype.card κ:ℝ) *
        (((Fintype.card κ-1).factorial:ℝ) * M^(Fintype.card κ-1) / H) := by
  have hn : (A.submatrix id J).det ≠ 0 := abs_pos.mp (hH.trans_le hdet)
  refine ⟨(rightMatrix A J).toEuclideanLin.toContinuousLinearMap,?_,?_⟩
  · intro y
    change ((Matrix.toLpLin 2 2 A).comp (Matrix.toLpLin 2 2 (rightMatrix A J))) y = y
    rw [← Matrix.toLpLin_mul,mul_rightMatrix A J hn,Matrix.toLpLin_one]
    rfl
  · simpa only [Fintype.card_fin] using euclidean_norm_le (rightMatrix A J)
      (by positivity) (rightMatrix_entry A J hd hM hH hA hdet)

def rightConstant (n k θ : ℕ) :=
  Real.sqrt n * ((2*k:ℕ):ℝ) * ((2*k-1).factorial:ℝ) * (max 1 (θ:ℝ))^(2*k-1)

theorem rightConstant_pos (hn : 0 < n) (hk : 0 < k) (θ : ℕ) : 0 < rightConstant n k θ := by
  unfold rightConstant
  positivity

theorem raw_entry (θ : ℕ) (b : Fin n → ℤ) {B : ℝ} (hb : ‖euclidean b‖ ≤ B) (i j : Fin n) :
    |((rawMatrix n (θ:ℤ) (coefficients b) i j : ℤ) : ℝ)| ≤ max 1 (θ:ℝ)*B := by
  have hB := (norm_nonneg _).trans hb
  have hcoef (t : ℕ) : |((coefficients b t : ℤ):ℝ)| ≤ B := by
    unfold coefficients
    split
    · exact (coeff_le b _).trans hb
    · simpa using hB
  rw [rawMatrix,Matrix.of_apply]
  split
  · exact (hcoef _).trans (le_mul_of_one_le_left hB (le_max_left ..))
  · rw [Int.cast_mul,Int.cast_natCast,abs_mul,abs_of_nonneg (Nat.cast_nonneg θ)]
    exact mul_le_mul (le_max_right ..) (hcoef _) (abs_nonneg _) (by positivity)

theorem raw_difference (θ : ℕ) (b b' : Fin n → ℤ) {D : ℝ}
    (hb : ‖euclidean b - euclidean b'‖ ≤ D) (i j : Fin n) :
    |((rawMatrix n (θ:ℤ) (coefficients b) i j : ℤ):ℝ) -
      ((rawMatrix n (θ:ℤ) (coefficients b') i j : ℤ):ℝ)| ≤ max 1 (θ:ℝ)*D := by
  rw [← map_sub] at hb
  refine le_trans (le_of_eq ?_) (raw_entry θ (b-b') hb i j)
  simp only [rawMatrix,Matrix.of_apply,coefficients,Pi.sub_apply]
  split_ifs <;> simp [mul_sub]

theorem double_entry (hkn : k ≤ n) (θ : ℕ) (b c : Fin n → ℤ) {B : ℝ}
    (hb : ‖euclidean b‖ ≤ B) (hc : ‖euclidean c‖ ≤ B) (i : Fin k ⊕ Fin k) (j : Fin n) :
    |((U hkn θ b c).map (Int.castRingHom ℝ)) i j| ≤ max 1 (θ:ℝ)*B := by
  cases i with
  | inl i => exact raw_entry θ b hb (i.castLE hkn).rev j
  | inr i => exact raw_entry θ c hc (i.castLE hkn).rev j

theorem double_right_inverse (hk : 0 < k) (hkn : k ≤ n) (θ : ℕ) (b c : Fin n → ℤ) {B δ : ℝ}
    (hB : 0 < B) (hδ : 0 < δ) (hb : ‖euclidean b‖ ≤ B) (hc : ‖euclidean c‖ ≤ B)
    (hminor : δ*B^(2*k) ≤ (maxMinor hkn θ b c:ℝ)) :
    ∃ R : EuclideanSpace ℝ (Fin k ⊕ Fin k) →L[ℝ] EuclideanSpace ℝ (Fin n),
      Function.RightInverse R ((U hkn θ b c).map (Int.castRingHom ℝ)).toEuclideanLin ∧
      ‖R‖ ≤ rightConstant n k θ / (δ*B) := by
  have hH : 0 < δ*B^(2*k) := by positivity
  have hpos : 0 < maxMinor hkn θ b c := Nat.cast_pos.mp (hH.trans_le hminor)
  obtain ⟨j,_,_⟩ := Finset.lt_sup_iff.mp hpos
  obtain ⟨J,hJ⟩ := maxMinor_attained hkn θ b c j
  let A := (U hkn θ b c).map (Int.castRingHom ℝ)
  have hdet : δ*B^(2*k) ≤ |(A.submatrix id J).det| := by
    rw [Int.cast_det] at hJ
    unfold A
    rw [Matrix.submatrix_map]
    exact hminor.trans_eq hJ
  have hcard : Fintype.card (Fin k ⊕ Fin k) = 2*k := by simp [two_mul]
  obtain ⟨R,hR,hbound⟩ := matrix_right_inverse A J (by rw [hcard];omega)
    (by positivity : 0 ≤ max 1 (θ:ℝ)*B) hH (double_entry hkn θ b c hb hc) hdet
  refine ⟨R,hR,hbound.trans_eq ?_⟩
  have hpow : B^(2*k) = B^(2*k-1)*B := by rw [← pow_succ,Nat.sub_add_cancel (by omega)]
  rw [hcard,rightConstant,mul_pow,hpow]
  field_simp

abbrev linearRows (hkn : k ≤ n) (θ : ℕ) (b c : Fin n → ℤ) :=
  ((U hkn θ b c).map (Int.castRingHom ℝ)).toEuclideanLin

def differenceConstant (n k θ : ℕ) :=
  Real.sqrt ((2*k:ℕ):ℝ) * (n:ℝ) * max 1 (θ:ℝ)

theorem differenceConstant_pos (hn : 0 < n) (hk : 0 < k) (θ : ℕ) :
    0 < differenceConstant n k θ := by
  unfold differenceConstant
  positivity

theorem double_sub (hkn : k ≤ n) (θ : ℕ) (b c b' c' : Fin n → ℤ) :
    (U hkn θ b c).map (Int.castRingHom ℝ) - (U hkn θ b' c').map (Int.castRingHom ℝ) =
      (U hkn θ (b-b') (c-c')).map (Int.castRingHom ℝ) := by
  ext i j
  cases i <;> simp only [U,pairRows,rawTail,rawMatrix,Matrix.sub_apply,Matrix.map_apply,Matrix.of_apply,
    Sum.elim_inl,Sum.elim_inr,coefficients,Pi.sub_apply] <;>
    split_ifs <;> simp [mul_sub]

theorem double_difference (hkn : k ≤ n) (θ : ℕ) (b c b' c' : Fin n → ℤ) {D : ℝ}
    (hb : ‖euclidean b - euclidean b'‖ ≤ D) (hc : ‖euclidean c - euclidean c'‖ ≤ D) :
    ‖(linearRows hkn θ b c - linearRows hkn θ b' c').toContinuousLinearMap‖ ≤
      differenceConstant n k θ * D := by
  have hD := (norm_nonneg _).trans hb
  rw [← map_sub] at hb hc
  rw [linearRows,linearRows,← map_sub,double_sub]
  have h := euclidean_norm_le _ (by positivity : 0 ≤ max 1 (θ:ℝ)*D)
    (double_entry hkn θ (b-b') (c-c') hb hc)
  rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,←two_mul,←mul_assoc] at h
  exact h

theorem double_surjective (hkn : k ≤ n) (θ : ℕ) (b c : Fin n → ℤ)
    (hminor : MaynardMinorIndex.minorGcd (U hkn θ b c) ≠ 0) :
    Function.Surjective (linearRows hkn θ b c) := by
  obtain ⟨J,hJ⟩ := (minor_ne_zero_iff hkn θ b c).mp hminor
  let A := (U hkn θ b c).map (Int.castRingHom ℝ)
  have hdet : (A.submatrix id J).det ≠ 0 := by
    have h : ((((U hkn θ b c).submatrix id J).det:ℤ):ℝ) ≠ 0 := by exact_mod_cast hJ
    rw [Int.cast_det] at h
    exact h
  intro y
  refine ⟨(rightMatrix A J).toEuclideanLin y,?_⟩
  change ((Matrix.toLpLin 2 2 A).comp (Matrix.toLpLin 2 2 (rightMatrix A J))) y = y
  rw [← Matrix.toLpLin_mul,mul_rightMatrix A J hdet,Matrix.toLpLin_one]
  rfl

theorem double_transport_bound (hk : 0 < k) (hkn : k ≤ n) (θ : ℕ) (b c b' c' : Fin n → ℤ)
    {B δ η : ℝ} (hB : 0 < B) (hδ : 0 < δ) (hb' : ‖euclidean b'‖ ≤ B) (hc' : ‖euclidean c'‖ ≤ B)
    (hminor : δ*B^(2*k) ≤ (maxMinor hkn θ b' c':ℝ))
    (hb : ‖euclidean b - euclidean b'‖ ≤ η*B) (hc : ‖euclidean c - euclidean c'‖ ≤ η*B) :
    ∃ R : EuclideanSpace ℝ (Fin k ⊕ Fin k) →L[ℝ] EuclideanSpace ℝ (Fin n),
      Function.RightInverse R (linearRows hkn θ b' c') ∧
      ‖R‖ * ‖(linearRows hkn θ b c - linearRows hkn θ b' c').toContinuousLinearMap‖ ≤
        rightConstant n k θ * differenceConstant n k θ * η / δ := by
  obtain ⟨R,hr,hn⟩ := double_right_inverse hk hkn θ b' c' hB hδ hb' hc' hminor
  have hpos := rightConstant_pos (hk.trans_le hkn) hk θ
  refine ⟨R,hr,?_⟩
  refine (mul_le_mul hn (double_difference hkn θ b c b' c' hb hc)
    (norm_nonneg _) (by positivity)).trans_eq ?_
  field_simp

end
end MaynardMinorRight

namespace MaynardGramStability

open Finset MaynardMinorIndex MaynardMinorRight MaynardArchDirection MaynardDoubleKernel
open MaynardReducedKernel MaynardMinorModel MaynardBilinear MaynardLattice MaynardSplitRows
open scoped Classical

noncomputable section

section Matrix

variable {κ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι]

omit [Fintype ι] in
private theorem column_permutation (A : Matrix κ ι ℝ) (f : κ → ι) (σ : Equiv.Perm κ) :
    (A.submatrix id (f ∘ σ)).det = ((σ.sign:ℤ):ℝ) * (A.submatrix id f).det :=
  Matrix.det_permute' σ (A.submatrix id f)

private theorem reindex_term (A : Matrix κ ι ℝ) (σ : Equiv.Perm κ) :
    ∑ f : κ → ι, ((σ.sign:ℤ):ℝ) * (∏ i : κ, A (σ i) (f i)) * (A.submatrix id f).det =
      (A * A.transpose).det := by
  symm
  rw [det_rect_mul]
  apply Fintype.sum_equiv (Equiv.arrowCongr σ.symm (Equiv.refl ι))
  intro f
  change (∏ i, A i (f i)) * _ =
    ((σ.sign:ℤ):ℝ) * (∏ i, A (σ i) (f (σ i))) * (A.submatrix id (f ∘ σ)).det
  rw [column_permutation, ← Equiv.prod_comp σ (fun i => A i (f i))]
  rcases Int.units_eq_one_or σ.sign with h | h <;> simp [h]

theorem gram_sum_squares (A : Matrix κ ι ℝ) :
    (∑ f : κ → ι, (A.submatrix id f).det ^ 2) =
      ((Fintype.card κ).factorial:ℝ) * (A * A.transpose).det := by
  calc
    _ = ∑ f : κ → ι, ∑ σ : Equiv.Perm κ,
          ((σ.sign:ℤ):ℝ) * (∏ i : κ, A (σ i) (f i)) * (A.submatrix id f).det := by
      apply sum_congr rfl
      intro f _
      rw [sq,←sum_mul]
      exact congrArg (· * (A.submatrix id f).det) (Matrix.det_apply' _)
    _ = _ := by
      rw [sum_comm]
      simp_rw [reindex_term]
      rw [sum_const,card_univ,Fintype.card_perm,nsmul_eq_mul]

theorem minor_le_gram (A : Matrix κ ι ℝ) (J : κ ↪ ι) :
    |(A.submatrix id J).det| ≤ Real.sqrt (A * A.transpose).det := by
  let f (σ : Equiv.Perm κ) := J ∘ σ
  have hi : Function.Injective f := fun _ _ he => Equiv.ext (fun i => J.injective (congrFun he i))
  have hf : (0:ℝ) < (Fintype.card κ).factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have h : (A.submatrix id J).det ^ 2 ≤ (A * A.transpose).det := by
    apply (mul_le_mul_iff_right₀ hf).mp
    rw [← gram_sum_squares]
    calc
      _ = ∑ σ : Equiv.Perm κ, (A.submatrix id (f σ)).det ^ 2 := by
        simp only [f,column_permutation,mul_pow]
        have hh (σ : Equiv.Perm κ) : (((σ.sign:ℤ):ℝ))^2 = 1 := by
          rcases Int.units_eq_one_or σ.sign with hs | hs <;> simp [hs]
        simp only [hh,one_mul,sum_const,card_univ,Fintype.card_perm,nsmul_eq_mul]
      _ ≤ _ := sum_le_sum_of_injOn f hi.injOn (subset_univ _)
        (fun _ _ => le_rfl) (fun _ _ _ => sq_nonneg _)
  simpa only [Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt h

def minors (A : Matrix κ ι ℝ) : EuclideanSpace ℝ (κ → ι) :=
  WithLp.toLp 2 (fun f => (A.submatrix id f).det)

theorem norm_minors (A : Matrix κ ι ℝ) :
    ‖minors A‖ = Real.sqrt ((Fintype.card κ).factorial:ℝ) * Real.sqrt (A * A.transpose).det := by
  rw [EuclideanSpace.norm_eq]
  simp only [minors,WithLp.ofLp_toLp,Real.norm_eq_abs,sq_abs]
  rw [gram_sum_squares,Real.sqrt_mul (Nat.cast_nonneg _)]

theorem gram_difference_of_minors (A B : Matrix κ ι ℝ) {D : ℝ} (hD : 0 ≤ D)
    (h : ∀ f : κ → ι, |(A.submatrix id f).det - (B.submatrix id f).det| ≤ D) :
    |Real.sqrt (A*A.transpose).det - Real.sqrt (B*B.transpose).det| ≤
      Real.sqrt ((Fintype.card ι:ℝ)^Fintype.card κ) * D := by
  have hf := Real.one_le_sqrt (x:=((Fintype.card κ).factorial:ℝ)) |>.mpr
    (by exact_mod_cast Nat.factorial_pos (Fintype.card κ))
  calc
    _ ≤ Real.sqrt ((Fintype.card κ).factorial:ℝ) *
        |Real.sqrt (A*A.transpose).det - Real.sqrt (B*B.transpose).det| :=
      le_mul_of_one_le_left (abs_nonneg _) hf
    _ = |‖minors A‖ - ‖minors B‖| := by
      rw [norm_minors,norm_minors,←mul_sub,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
    _ ≤ ‖minors A - minors B‖ := abs_norm_sub_norm_le _ _
    _ ≤ _ := by
      rw [EuclideanSpace.norm_eq]
      calc
        _ ≤ Real.sqrt (∑ _f : κ → ι, D^2) := by
          apply Real.sqrt_le_sqrt
          apply sum_le_sum
          intro f _
          apply pow_le_pow_left₀ (norm_nonneg _)
          rw [Real.norm_eq_abs]
          exact h f
        _ = _ := by
          rw [sum_const,card_univ,Fintype.card_fun,nsmul_eq_mul,Nat.cast_pow,
            Real.sqrt_mul (by positivity),Real.sqrt_sq hD]

theorem gram_difference (A B : Matrix κ ι ℝ) {T D : ℝ} (hT : 0 ≤ T) (hD : 0 ≤ D)
    (ha : ∀ i j, |A i j| ≤ T) (hb : ∀ i j, |B i j| ≤ T)
    (hd : ∀ i j, |A i j - B i j| ≤ D) :
    |Real.sqrt (A*A.transpose).det - Real.sqrt (B*B.transpose).det| ≤
      Real.sqrt ((Fintype.card ι:ℝ)^Fintype.card κ) *
        (((Fintype.card κ).factorial:ℝ) * (Fintype.card κ:ℝ) * D * T^(Fintype.card κ - 1)) := by
  let e := (Fintype.equivFin κ).symm
  apply gram_difference_of_minors A B (by positivity)
  intro f
  rw [← Matrix.det_submatrix_equiv_self e (A.submatrix id f),
    ← Matrix.det_submatrix_equiv_self e (B.submatrix id f)]
  exact MaynardBoundary.det_difference _ _ _ T D hT hD
    (fun i j => ha (e i) (f (e j))) (fun i j => hb (e i) (f (e j)))
    (fun i j => hd (e i) (f (e j)))

end Matrix

variable {n k : ℕ}

abbrev denominator (hkn : k ≤ n) (θ : ℕ) (b c : Fin n → ℤ) :=
  gramDenominator hkn θ (fun i => (b i:ℝ)) (fun i => (c i:ℝ))

def stabilityConstant (n k θ : ℕ) :=
  Real.sqrt ((n:ℝ)^(2*k)) * ((2*k).factorial:ℝ) * ((2*k:ℕ):ℝ) * (max 1 (θ:ℝ))^(2*k)

theorem stabilityConstant_pos (hn : 0 < n) (hk : 0 < k) (θ : ℕ) :
    0 < stabilityConstant n k θ := by unfold stabilityConstant; positivity

theorem maxMinor_le_denominator (hkn : k ≤ n) (θ : ℕ) (b c : Fin n → ℤ) :
    (maxMinor hkn θ b c:ℝ) ≤ denominator hkn θ b c := by
  unfold denominator gramDenominator
  rw [realRows_cast]
  rcases Nat.eq_zero_or_pos (maxMinor hkn θ b c) with h | h
  · rw [h,Nat.cast_zero]
    exact Real.sqrt_nonneg _
  obtain ⟨j,_,_⟩ := Finset.lt_sup_iff.mp h
  obtain ⟨J,hJ⟩ := maxMinor_attained hkn θ b c j
  rw [hJ,Int.cast_det]
  exact minor_le_gram ((U hkn θ b c).map (Int.castRingHom ℝ)) J

theorem denominator_difference (hk : 0 < k) (hkn : k ≤ n) (θ : ℕ)
    (b c b' c' : Fin n → ℤ) {B η : ℝ} (hB : 0 ≤ B) (hη : 0 ≤ η)
    (hb : ‖euclidean b‖ ≤ B) (hc : ‖euclidean c‖ ≤ B)
    (hb' : ‖euclidean b'‖ ≤ B) (hc' : ‖euclidean c'‖ ≤ B)
    (hbd : ‖euclidean b - euclidean b'‖ ≤ η*B) (hcd : ‖euclidean c - euclidean c'‖ ≤ η*B) :
    |denominator hkn θ b c - denominator hkn θ b' c'| ≤ stabilityConstant n k θ * η * B^(2*k) := by
  let M := max 1 (θ:ℝ)
  have hm : 0 ≤ M := zero_le_one.trans (le_max_left ..)
  let A := (U hkn θ b c).map (Int.castRingHom ℝ)
  let A' := (U hkn θ b' c').map (Int.castRingHom ℝ)
  have hd (i j) : |A i j - A' i j| ≤ M*(η*B) := by
    rw [←Matrix.sub_apply,show A - A' = _ from double_sub hkn θ b c b' c']
    rw [←map_sub] at hbd hcd
    exact double_entry hkn θ (b-b') (c-c') hbd hcd i j
  have h := gram_difference A A' (by positivity : 0 ≤ M*B) (by positivity : 0 ≤ M*(η*B))
    (double_entry hkn θ b c hb hc) (double_entry hkn θ b' c' hb' hc') hd
  have hcard : Fintype.card (Fin k ⊕ Fin k) = 2*k := by simp [two_mul]
  have he : M*(η*B)*(M*B)^(2*k-1) = M^(2*k)*η*B^(2*k) := by
    calc
      _ = (M*B)^(2*k-1)*(M*B)*η := by ring
      _ = _ := by rw [←pow_succ,Nat.sub_add_cancel (by omega),mul_pow];ring
  unfold denominator gramDenominator
  rw [realRows_cast,realRows_cast]
  refine h.trans_eq ?_
  rw [Fintype.card_fin,hcard,mul_assoc _ (M*(η*B)),he]
  unfold stabilityConstant M
  ring

private theorem reciprocal_bound {x y D E r : ℝ} (hr : 0 < r) (hD : 0 < D)
    (hx : D*r ≤ x) (hy : D*r ≤ y) (hdiff : |x-y| ≤ E*r) :
    |x⁻¹ - y⁻¹| ≤ E/(D^2*r) := by
  have hx0 := (mul_pos hD hr).trans_le hx
  have hy0 := (mul_pos hD hr).trans_le hy
  have hE := (abs_nonneg _).trans hdiff
  calc
    _ = |x-y| / (x*y) := by
      rw [show x⁻¹-y⁻¹=(y-x)/(x*y) by field_simp,abs_div,abs_sub_comm,abs_of_pos (mul_pos hx0 hy0)]
    _ ≤ E*r / (D*r*(D*r)) :=
      div_le_div₀ hE hdiff (by positivity) (mul_le_mul hx hy (mul_pos hD hr).le hx0.le)
    _ = _ := by field_simp

theorem reciprocal_difference (hk : 0 < k) (hkn : k ≤ n) (θ : ℕ)
    (b c b' c' : Fin n → ℤ) {B η δ : ℝ} (hB : 0 < B) (hη : 0 ≤ η) (hδ : 0 < δ)
    (hb : ‖euclidean b‖ ≤ B) (hc : ‖euclidean c‖ ≤ B)
    (hb' : ‖euclidean b'‖ ≤ B) (hc' : ‖euclidean c'‖ ≤ B)
    (hbd : ‖euclidean b - euclidean b'‖ ≤ η*B) (hcd : ‖euclidean c - euclidean c'‖ ≤ η*B)
    (hm : δ*B^(2*k) ≤ (maxMinor hkn θ b c:ℝ))
    (hm' : δ*B^(2*k) ≤ (maxMinor hkn θ b' c':ℝ)) :
    |(denominator hkn θ b c)⁻¹ - (denominator hkn θ b' c')⁻¹| ≤
      stabilityConstant n k θ * η / (δ^2*B^(2*k)) :=
  reciprocal_bound (pow_pos hB _) hδ (hm.trans (maxMinor_le_denominator ..))
    (hm'.trans (maxMinor_le_denominator ..))
    (denominator_difference hk hkn θ b c b' c' hB.le hη hb hc hb' hc' hbd hcd)

theorem reciprocal_difference_of_one_minor (hk : 0 < k) (hkn : k ≤ n) (θ : ℕ)
    (b c b' c' : Fin n → ℤ) {B η δ : ℝ} (hB : 0 < B) (hη : 0 ≤ η) (hδ : 0 < δ)
    (hb : ‖euclidean b‖ ≤ B) (hc : ‖euclidean c‖ ≤ B)
    (hb' : ‖euclidean b'‖ ≤ B) (hc' : ‖euclidean c'‖ ≤ B)
    (hbd : ‖euclidean b - euclidean b'‖ ≤ η*B) (hcd : ‖euclidean c - euclidean c'‖ ≤ η*B)
    (hm : δ*B^(2*k) ≤ (maxMinor hkn θ b c:ℝ)) (hsmall : stabilityConstant n k θ * η ≤ δ/2) :
    δ/2*B^(2*k) ≤ denominator hkn θ b' c' ∧
    |(denominator hkn θ b c)⁻¹ - (denominator hkn θ b' c')⁻¹| ≤
      4 * stabilityConstant n k θ * η / (δ^2*B^(2*k)) := by
  have hu := denominator_difference hk hkn θ b c b' c' hB.le hη hb hc hb' hc' hbd hcd
  have hl := hm.trans (maxMinor_le_denominator hkn θ b c)
  have hpow := (pow_pos hB (2*k)).le
  have hh : δ/2*B^(2*k) ≤ denominator hkn θ b' c' := by
    linarith only [hl,(abs_le.mp hu).2,mul_le_mul_of_nonneg_right hsmall hpow]
  have hh' := (mul_le_mul_of_nonneg_right (half_le_self hδ.le) hpow).trans hl
  refine ⟨hh,(reciprocal_bound (pow_pos hB _) (half_pos hδ) hh' hh hu).trans_eq ?_⟩
  field_simp
  ring

end
end MaynardGramStability
