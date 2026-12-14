import Conjectures.Goldbach.Maynard2020IncompleteNormFormsRadical22over7.OrderedDispersion
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsRadical22over7.KernelBoundary

/- Adapted for the range 3*k < n from Conjectures.Goldbach.Maynard2020IncompleteNormFormsAsymptotic4k.KernelSeparation (goldbach-proofs, commit 2089407, Apache-2.0). -/

namespace MaynardBilinear

open Finset NumberField Module MeasureTheory MaynardIdealLift MaynardCell MaynardMaximal
open MaynardIntegralCoordinates MaynardLattice MaynardMacroPartition MaynardReducedKernel
open MaynardCoefficientMinima MaynardKernelReduction MaynardLatticeTile IncompleteNormTypeI
open scoped nonZeroDivisors Classical

noncomputable section

variable {K : Type} [Field K] [NumberField K] {n k m θ M : ℕ}

def productFunctional (θ : ℕ) (v : Fin n → ℝ) (i : Fin n) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap ((LinearMap.proj i).comp
    ((mulMatrix (θ:ℝ) v).mulVecLin.comp (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).toLinearMap))

theorem productFunctional_apply (θ : ℕ) (v : Fin n → ℝ) (i : Fin n)
    (x : EuclideanSpace ℝ (Fin n)) :
    productFunctional θ v i x = (mulMatrix (θ:ℝ) v).mulVec (fun j => x j) i := rfl

theorem productFunctional_cast (θ : ℕ) (v w : Fin n → ℤ) (i : Fin n) :
    productFunctional θ (fun j => (v j:ℝ)) i (euclidean w) =
      (((mulMatrix (θ:ℤ) v).mulVec w i:ℤ):ℝ) := by
  have h : (mulMatrix (θ:ℤ) v).map (Int.castRingHom ℝ) = mulMatrix (θ:ℝ) (fun j => (v j:ℝ)) := by
    ext r s
    simp only [Matrix.map_apply,mulMatrix,coefficients,Matrix.of_apply]
    split_ifs <;> simp
  have he := (Int.castRingHom ℝ).map_mulVec (mulMatrix (θ:ℤ) v) w i
  rw [h] at he
  exact he.symm

def headRegion (θ : ℕ) (b : Fin (n-k) → Fin M) (H q : ℕ) (v : Fin n → ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i : Fin (n-k), productFunctional θ v (i.castLE (Nat.sub_le n k)) x ∈
    Set.Ico ((q:ℝ) * ((blockOffset H b i:ℝ) + 1)) ((q:ℝ) * ((blockOffset H b i:ℝ) + 1 + H))}

def ambientRegion (θ : ℕ) (b : Fin (n-k) → Fin M) (H q : ℕ) (A C : ℝ)
    (v w : Fin n → ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i, |x i| ≤ C*A} ∩ headRegion (n:=n) (k:=k) θ b H q v ∩ headRegion (k:=k) θ b H q w

theorem headRegion_measurable (θ : ℕ) (b : Fin (n-k) → Fin M) (H q : ℕ) (v : Fin n → ℝ) :
    MeasurableSet (headRegion (k:=k) θ b H q v) := by
  rw [headRegion,Set.ofPred_forall]
  refine MeasurableSet.iInter fun i => ?_
  exact measurableSet_Ico.preimage (productFunctional θ v (i.castLE (Nat.sub_le n k))).continuous.measurable

theorem ambientRegion_measurable (θ : ℕ) (b : Fin (n-k) → Fin M) (H q : ℕ) (A C : ℝ)
    (v w : Fin n → ℝ) :
    MeasurableSet (ambientRegion (k:=k) θ b H q A C v w) := by
  have h : MeasurableSet {x : EuclideanSpace ℝ (Fin n) | ∀ i, |x i| ≤ C*A} := by
    rw [Set.ofPred_forall]
    refine MeasurableSet.iInter fun i => ?_
    exact (isClosed_le (PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) i).abs continuous_const).measurableSet
  exact (h.inter (headRegion_measurable θ b H q v)).inter (headRegion_measurable θ b H q w)

theorem ambientRegion_norm (hn : 0 < n) (θ : ℕ) (b : Fin (n-k) → Fin M) (H q : ℕ) (A C : ℝ)
    (v w : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n))
    (hx : x ∈ ambientRegion (k:=k) θ b H q A C v w) : ‖x‖ ≤ (n:ℝ)*C*A := by
  have hcoord : ∀ i, |x i| ≤ C*A := hx.1.1
  have hB := (abs_nonneg _).trans (hcoord ⟨0,hn⟩)
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  rw [mul_assoc,EuclideanSpace.norm_eq,Real.sqrt_le_iff]
  refine ⟨mul_nonneg (Nat.cast_nonneg _) hB,?_⟩
  calc
    _ ≤ ∑ _ : Fin n, (C*A)^2 := sum_le_sum fun i _ => by
      rw [Real.norm_eq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hcoord i) _
    _ = (n:ℝ)*(C*A)^2 := by simp
    _ ≤ _ := by
      rw [mul_pow (n:ℝ)]
      exact mul_le_mul_of_nonneg_right (le_self_pow₀ hn' (by decide : 2 ≠ 0)) (sq_nonneg _)

theorem productWindow_iff (θ : ℕ) (b : Fin (n-k) → Fin M) (H q : ℕ) (w v : Fin n → ℤ) :
    productWindow (k:=k) θ b H q w v ↔
      (mulMatrix (θ:ZMod q) (castVector q v)).mulVec (castVector q w) = 0 ∧
      euclidean w ∈ headRegion (k:=k) θ b H q (fun i => (v i:ℝ)) := by
  unfold productWindow headRegion
  apply and_congr_right
  intro _
  simp only [Set.mem_ofPred_eq,Set.mem_Ico,productFunctional_cast]
  apply forall_congr'
  intro i
  norm_cast

variable (hn : 0 < n) (E : RationalOrder n θ ≃ₐ[ℚ] K) (hkn : k ≤ n)
    (b : Fin (n-k) → Fin M) (H : ℕ) (I : (Ideal (𝓞 K))⁰) (A C : ℝ) (y z : ↥I.val)

def kernelModulus := denominator hn E ^ 2 * I.val.absNorm

theorem kernelModulus_pos : 0 < kernelModulus hn E I :=
  Nat.mul_pos (pow_pos (denominator_pos hn E) _) (Ideal.absNorm_pos_of_nonZeroDivisors I)

def region := ambientRegion (k:=k) θ b H (kernelModulus hn E I) A C
  (fun i => (coordinates hn E y.val i:ℝ)) (fun i => (coordinates hn E z.val i:ℝ))

theorem region_measurable : MeasurableSet (region hn E b H I A C y z) :=
  ambientRegion_measurable _ _ _ _ _ _ _ _

theorem region_norm (x) (hx : x ∈ region hn E b H I A C y z) : ‖x‖ ≤ (n:ℝ)*C*A :=
  ambientRegion_norm hn _ _ _ _ _ _ _ _ x hx

def pairedScale : Ideal (𝓞 K) :=
  Ideal.span {(denominator hn E : 𝓞 K)} * (paired I).val

theorem pairedResidue_iff (w : Fin n → ℤ) :
    pairedResidue hn E I w ↔ coeffMap hn le_rfl E w ∈ pairedScale hn E I := by
  rw [pairedResidue,← mem_ideal_image_iff_residue,pairedScale,Ideal.mem_span_singleton_mul]
  apply exists_congr
  intro a
  apply and_congr_right
  intro _
  rw [← (coeffMap_injective hn le_rfl E).eq_iff,coeffMap_coordinates,nsmul_eq_mul]

theorem kernelModulus_mem : (kernelModulus hn E I : 𝓞 K) ∈ pairedScale hn E I := by
  have hI : (I.val.absNorm:𝓞 K) ∈ (paired I).val := by
    apply (Ideal.span_singleton_le_iff_mem _).mp
    rw [←show CMGold.spanI (I.val.absNorm:𝓞 K) =
      Ideal.span {(I.val.absNorm:𝓞 K)} from rfl,←mul_paired]
    exact Ideal.mul_le_right
  rw [pairedScale,Ideal.mem_span_singleton_mul]
  refine ⟨(denominator hn E:𝓞 K)*I.val.absNorm,(paired I).val.mul_mem_left _ hI,?_⟩
  rw [kernelModulus,Nat.cast_mul,Nat.cast_pow,sq,mul_assoc]

theorem pairedResidue_congr {v w : Fin n → ℤ}
    (h : castVector (kernelModulus hn E I) v = castVector (kernelModulus hn E I) w) :
    pairedResidue hn E I v ↔ pairedResidue hn E I w := by
  obtain ⟨x,hx⟩ := (coeffResidues_eq_iff _ v w).mp h
  have hdiff : coeffMap hn le_rfl E v - coeffMap hn le_rfl E w ∈ pairedScale hn E I := by
    rw [← map_sub,hx,map_nsmul,nsmul_eq_mul]
    exact (pairedScale hn E I).mul_mem_right _ (kernelModulus_mem hn E I)
  rw [pairedResidue_iff,pairedResidue_iff,←Ideal.Quotient.eq_zero_iff_mem,
    ←Ideal.Quotient.eq_zero_iff_mem,Ideal.Quotient.eq.mpr hdiff]

def representative {q : ℕ} (r : Fin n → ZMod q) : Fin n → ℤ := fun i => ((r i).val:ℤ)

theorem cast_representative {q : ℕ} (hq : 0 < q) (r : Fin n → ZMod q) :
    castVector q (representative r) = r := by
  let : NeZero q := ⟨hq.ne'⟩
  funext i
  simp [castVector,representative]

def validLabel (r : Fin n → ZMod (kernelModulus hn E I)) : Prop :=
  coeffMap hn le_rfl E (representative r) ∈ pairedScale hn E I ∧
  (mulMatrix (θ:ZMod (kernelModulus hn E I))
    (castVector (kernelModulus hn E I) (coordinates hn E y.val))).mulVec r = 0 ∧
  (mulMatrix (θ:ZMod (kernelModulus hn E I))
    (castVector (kernelModulus hn E I) (coordinates hn E z.val))).mulVec r = 0

theorem window_iff_region (w : Fin n → ℤ) :
    kernelWindow hn E b H I A C y z w ↔
      euclidean w ∈ region hn E b H I A C y z ∧
        validLabel hn E I y z (castVector (kernelModulus hn E I) w) := by
  have he := pairedResidue_congr hn E I
    (cast_representative (kernelModulus_pos hn E I) (castVector (kernelModulus hn E I) w))
  rw [pairedResidue_iff] at he
  rw [kernelWindow,productWindow_iff,productWindow_iff,validLabel,he,region,ambientRegion]
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, euclidean_apply, kernelModulus]
  tauto

def jointLabels : Finset (Fin n → ZMod (kernelModulus hn E I)) :=
  let : NeZero (kernelModulus hn E I) := ⟨(kernelModulus_pos hn E I).ne'⟩
  univ.filter fun r =>
    r ∈ Set.range (fun w : (jointRows hn E hkn I y z).mulVecLin.ker =>
      castVector (kernelModulus hn E I) w.val) ∧ validLabel hn E I y z r

theorem mem_jointLabels (r : Fin n → ZMod (kernelModulus hn E I)) :
    r ∈ jointLabels hn E hkn I y z ↔
      (∃ w : (jointRows hn E hkn I y z).mulVecLin.ker, castVector (kernelModulus hn E I) w.val = r) ∧
      validLabel hn E I y z r := by
  let : NeZero (kernelModulus hn E I) := ⟨(kernelModulus_pos hn E I).ne'⟩
  simp only [jointLabels,mem_filter,mem_univ,true_and,Set.mem_range]

variable (β : Basis (Fin m) ℤ (jointRows hn E hkn I y z).mulVecLin.ker)

theorem mem_jointLabels_iff_reduced (r : Fin n → ZMod (kernelModulus hn E I)) :
    r ∈ jointLabels hn E hkn I y z ↔
      (∃ t : Fin m → ZMod (kernelModulus hn E I),
        (reducedColumns (kernelModulus hn E I) (jointRows hn E hkn I y z) β).mulVec t = r) ∧
      validLabel hn E I y z r := by
  rw [mem_jointLabels,← Set.mem_range,← Set.mem_range,exact_reduction_range _ _ β]

include β in
theorem jointLabels_card_le :
    (jointLabels hn E hkn I y z).card ≤ (kernelModulus hn E I)^m := by
  let : NeZero (kernelModulus hn E I) := ⟨(kernelModulus_pos hn E I).ne'⟩
  have hs : (↑(jointLabels hn E hkn I y z) : Set _) ⊆
      Set.range (fun w : (jointRows hn E hkn I y z).mulVecLin.ker =>
        castVector (kernelModulus hn E I) w.val) :=
    fun _ h => ((mem_jointLabels hn E hkn I y z _).mp h).1
  rw [← Set.ncard_coe_finset]
  exact (Set.ncard_le_ncard hs).trans_eq
    ((kernel_reduction_card (kernelModulus hn E I) _ β).trans (by rw [Fintype.card_fin]))

theorem zero_mem_jointLabels : (0 : Fin n → ZMod (kernelModulus hn E I)) ∈ jointLabels hn E hkn I y z := by
  rw [mem_jointLabels,validLabel]
  have hr : representative (0 : Fin n → ZMod (kernelModulus hn E I)) = 0 := by
    funext i
    simp [representative]
  refine ⟨⟨0,?_⟩,?_,Matrix.mulVec_zero _,Matrix.mulVec_zero _⟩
  · change castVector (kernelModulus hn E I) (0 : Fin n → ℤ) = 0
    funext i
    simp [castVector]
  · rw [hr,map_zero]
    exact Ideal.zero_mem _

def regionClass (r : Fin n → ZMod (kernelModulus hn E I)) : Finset (Fin n → ℤ) :=
  (points (jointRows hn E hkn I y z) ((n:ℝ)*C*A)).filter fun w =>
    castVector (kernelModulus hn E I) w = r ∧ euclidean w ∈ region hn E b H I A C y z

def sectionRegion : Set (space β) :=
  Subtype.val ⁻¹' region hn E b H I A C y z

theorem sectionRegion_measurable :
    MeasurableSet (sectionRegion hn E hkn b H I A C y z β) :=
  (region_measurable hn E b H I A C y z).preimage continuous_subtype_val.measurable

theorem sectionRegion_norm (x) (hx : x ∈ sectionRegion hn E hkn b H I A C y z β) :
    ‖x‖ ≤ (n:ℝ)*C*A := region_norm hn E b H I A C y z x.val hx

theorem regionClass_card {r : Fin n → ZMod (kernelModulus hn E I)}
    (x₀ : (jointRows hn E hkn I y z).mulVecLin.ker)
    (hx₀ : castVector (kernelModulus hn E I) x₀.val = r) :
    (regionClass hn E hkn b H I A C y z r).card =
      (counted β (kernelModulus hn E I) x₀ ((n:ℝ)*C*A)
        (sectionRegion hn E hkn b H I A C y z β)).card := by
  subst r
  exact ambient_count β (kernelModulus hn E I) x₀ ((n:ℝ)*C*A) (region hn E b H I A C y z)

theorem regionClass_sandwich {r : Fin n → ZMod (kernelModulus hn E I)}
    (hr : r ∈ jointLabels hn E hkn I y z) :
    let q := kernelModulus hn E I
    let R := sectionRegion hn E hkn b H I A C y z β
    let N := ((regionClass hn E hkn b H I A C y z r).card:ℝ)
    let V := (q:ℝ)^m * kernelCovolume (jointRows hn E hkn I y z) β
    volume.real (Metric.cthickening (width β q) Rᶜ)ᶜ ≤ N*V ∧
      N*V ≤ volume.real (Metric.cthickening (width β q) R) := by
  obtain ⟨⟨x₀,hx₀⟩,_⟩ := (mem_jointLabels hn E hkn I y z r).mp hr
  dsimp only
  rw [regionClass_card hn E hkn b H I A C y z β x₀ hx₀]
  exact count_sandwich β (kernelModulus_pos hn E I) x₀ ((n:ℝ)*C*A) _
    (sectionRegion_norm hn E hkn b H I A C y z β)

variable {a c : ℝ} (ha : 0 < a) (hband : MaynardCell.inBand (n:=n) (k:=k) θ b a c)
    (hH : 0 < H)

include ha hband hH

theorem jointPoints_eq_filter :
    jointPoints hn E hkn b H I A C y z =
      ((points (jointRows hn E hkn I y z) ((n:ℝ)*C*A)).filter
        (fun w => euclidean w ∈ region hn E b H I A C y z)).filter
          (fun w => castVector (kernelModulus hn E I) w ∈ jointLabels hn E hkn I y z) := by
  ext w
  simp only [jointPoints,mem_filter,mem_erase,mem_jointLabels]
  constructor
  · rintro ⟨⟨_,hp⟩,hw⟩
    obtain ⟨hR,hv⟩ := (window_iff_region hn E b H I A C y z w).mp hw
    exact ⟨⟨hp,hR⟩,⟨⟨w,(mem_points.mp hp).1⟩,rfl⟩,hv⟩
  · rintro ⟨⟨hp,hR⟩,_,hv⟩
    have hw := (window_iff_region hn E b H I A C y z w).mpr ⟨hR,hv⟩
    refine ⟨⟨?_,hp⟩,hw⟩
    rintro rfl
    have hmeet : meets hn E b H I 0 y := by
      rw [meets_window_iff hn E hkn b H I y 0,map_zero]
      exact ⟨Submodule.zero_mem _,hw.2.2.1⟩
    exact (meets_nonzero hn E b H I y ha hband hH hmeet).1 rfl

theorem intersectionCount_eq_region_sum :
    intersectionCount hn E b H I A C y z =
      ∑ r ∈ jointLabels hn E hkn I y z, ((regionClass hn E hkn b H I A C y z r).card:ℝ) := by
  rw [intersectionCount_eq_kernel hn E hkn b H I A C y z ha hband hH,
    jointPoints_eq_filter hn E hkn b H I A C y z ha hband hH,
    ← Nat.cast_sum, ← sum_card_fiberwise_eq_card_filter]
  apply congrArg Nat.cast
  refine sum_congr rfl fun r _ => ?_
  rw [filter_filter,regionClass]
  exact congrArg Finset.card (filter_congr fun _ _ => and_comm)

theorem intersectionCount_volume_sandwich :
    let q := kernelModulus hn E I
    let R := sectionRegion hn E hkn b H I A C y z β
    let N := intersectionCount hn E b H I A C y z
    let V := (q:ℝ)^m * kernelCovolume (jointRows hn E hkn I y z) β
    let L := ((jointLabels hn E hkn I y z).card:ℝ)
    L * volume.real (Metric.cthickening (width β q) Rᶜ)ᶜ ≤ N*V ∧
      N*V ≤ L * volume.real (Metric.cthickening (width β q) R) := by
  let S := jointLabels hn E hkn I y z
  let h := fun r (hr : r ∈ S) => regionClass_sandwich hn E hkn b H I A C y z β hr
  dsimp only
  rw [intersectionCount_eq_region_sum hn E hkn b H I A C y z ha hband hH,sum_mul]
  constructor
  · simpa only [sum_const,nsmul_eq_mul] using sum_le_sum (s:=S) (fun r hr => (h r hr).1)
  · simpa only [sum_const,nsmul_eq_mul] using sum_le_sum (s:=S) (fun r hr => (h r hr).2)

end
end MaynardBilinear

namespace MaynardBilinear

open Finset NumberField Module MeasureTheory MaynardIdealLift MaynardCell MaynardMaximal
open MaynardIntegralCoordinates MaynardLattice MaynardMacroPartition MaynardReducedKernel
open MaynardKernelReduction MaynardLatticeTile MaynardKernelBoundary
open scoped nonZeroDivisors Classical

noncomputable section

variable {K : Type} [Field K] [NumberField K] {n k m θ M : ℕ}

abbrev Facet (n k : ℕ) := Fin n ⊕ Fin (n-k) ⊕ Fin (n-k)

def facetFunction (k θ : ℕ) (v w : Fin n → ℝ) : Facet n k → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ
  | .inl i => PiLp.proj 2 (fun _ : Fin n => ℝ) i
  | .inr (.inl i) => productFunctional θ v (i.castLE (Nat.sub_le n k))
  | .inr (.inr i) => productFunctional θ w (i.castLE (Nat.sub_le n k))

def facetLeft (b : Fin (n-k) → Fin M) (H q : ℕ) (A C : ℝ) : Facet n k → ℝ
  | .inl _ => -(C*A)
  | .inr (.inl i) | .inr (.inr i) => (q:ℝ)*((blockOffset H b i:ℝ)+1)

def facetRight (b : Fin (n-k) → Fin M) (H q : ℕ) (A C : ℝ) : Facet n k → ℝ
  | .inl _ => C*A
  | .inr (.inl i) | .inr (.inr i) => (q:ℝ)*((blockOffset H b i:ℝ)+1+H)

def facetInterval (b : Fin (n-k) → Fin M) (H q : ℕ) (A C : ℝ) (j : Facet n k) : Set ℝ :=
  let l := facetLeft (n:=n) (k:=k) b H q A C j
  let u := facetRight (n:=n) (k:=k) b H q A C j
  match j with
  | .inl _ => Set.Icc l u
  | .inr _ => Set.Ico l u

theorem mem_ambientRegion (θ : ℕ) (b : Fin (n-k) → Fin M) (H q : ℕ) (A C : ℝ)
    (v w : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ ambientRegion (k:=k) θ b H q A C v w ↔
      ∀ i : Facet n k, facetFunction k θ v w i x ∈ facetInterval b H q A C i := by
  constructor
  · rintro ⟨⟨h₀,h₁⟩,h₂⟩ (i|i|i)
    · exact abs_le.mp (h₀ i)
    · exact h₁ i
    · exact h₂ i
  · intro h
    exact ⟨⟨fun i => abs_le.mpr (h (.inl i)),fun i => h (.inr (.inl i))⟩,
      fun i => h (.inr (.inr i))⟩

def regionError (n k m : ℕ) (B r : ℝ) : ℝ :=
  2 * ((n + (n-k) + (n-k) : ℕ):ℝ) * slabConstant m * r * (B+r)^(m-1)

theorem regionError_nonneg {B r : ℝ} (hB : 0 ≤ B) (hr : 0 ≤ r) :
    0 ≤ regionError n k m B r := by
  have := slabConstant_nonneg m
  unfold regionError
  positivity

variable (hn : 0 < n) (E : RationalOrder n θ ≃ₐ[ℚ] K) (hkn : k ≤ n)
    (b : Fin (n-k) → Fin M) (H : ℕ) (I : (Ideal (𝓞 K))⁰) (A C : ℝ) (y z : ↥I.val)
    (β : Basis (Fin m) ℤ (jointRows hn E hkn I y z).mulVecLin.ker)

theorem regionClass_error (hB : 0 ≤ (n:ℝ)*C*A) {r : Fin n → ZMod (kernelModulus hn E I)}
    (hr : r ∈ jointLabels hn E hkn I y z) :
    let Q := kernelModulus hn E I
    let R := sectionRegion hn E hkn b H I A C y z β
    let N := ((regionClass hn E hkn b H I A C y z r).card:ℝ)
    let V := (Q:ℝ)^m * kernelCovolume (jointRows hn E hkn I y z) β
    |N*V - volume.real R| ≤ regionError n k m ((n:ℝ)*C*A) (width β Q) := by
  obtain ⟨⟨x₀,hx₀⟩,_⟩ := (mem_jointLabels hn E hkn I y z r).mp hr
  intro Q R N V
  let v := fun i => (coordinates hn E y.val i : ℝ)
  let w := fun i => (coordinates hn E z.val i : ℝ)
  let f := fun i : Facet n k => (facetFunction k θ v w i).comp (space β).subtypeL
  let l := facetLeft (k:=k) (n:=n) b H Q A C
  let u := facetRight (k:=k) (n:=n) b H Q A C
  let J := facetInterval (k:=k) (n:=n) b H Q A C
  have ht : ∀ j ∈ (univ : Finset (Facet n k)), J j = Set.Icc (l j) (u j) ∨
      J j = Set.Ico (l j) (u j) ∨ J j = Set.Ioc (l j) (u j) ∨ J j = Set.Ioo (l j) (u j) := by
    rintro (i|i) _
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  have hs (x : space β) : x ∈ R ↔ ∀ i ∈ (univ : Finset (Facet n k)), f i x ∈ J i := by
    simp only [mem_univ,forall_true_left]
    exact mem_ambientRegion θ b H Q A C v w x.val
  have hcard : (univ : Finset (Facet n k)).card = n + (n-k) + (n-k) := by
    simp [Facet,add_assoc]
  have he := count_interval_error β (kernelModulus_pos hn E I) x₀ _ hB R univ f l u J ht hs
    (sectionRegion_norm hn E hkn b H I A C y z β)
  rw [hcard,←regionClass_card hn E hkn b H I A C y z β x₀ hx₀] at he
  exact he

variable {a c : ℝ} (ha : 0 < a) (hband : MaynardCell.inBand (n:=n) (k:=k) θ b a c)
    (hH : 0 < H)

include ha hband hH

theorem intersectionCount_scaled_error (hB : 0 ≤ (n:ℝ)*C*A) :
    let Q := kernelModulus hn E I
    let R := sectionRegion hn E hkn b H I A C y z β
    let N := intersectionCount hn E b H I A C y z
    let V := (Q:ℝ)^m * kernelCovolume (jointRows hn E hkn I y z) β
    let L := ((jointLabels hn E hkn I y z).card:ℝ)
    |N*V - L*volume.real R| ≤ L * regionError n k m ((n:ℝ)*C*A) (width β Q) := by
  intro Q R N V L
  let S := jointLabels hn E hkn I y z
  let g := fun r => ((regionClass hn E hkn b H I A C y z r).card:ℝ)
  have hs : N = ∑ r ∈ S, g r :=
    intersectionCount_eq_region_sum hn E hkn b H I A C y z ha hband hH
  have hsum (t : ℝ) : L*t = ∑ _r ∈ S, t := by rw [sum_const,nsmul_eq_mul]
  rw [hs,sum_mul,hsum,←sum_sub_distrib,hsum]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun r hr =>
    regionClass_error hn E hkn b H I A C y z β hB hr)

theorem intersectionCount_volume_error (hB : 0 ≤ (n:ℝ)*C*A) :
    let Q := kernelModulus hn E I
    let R := sectionRegion hn E hkn b H I A C y z β
    let N := intersectionCount hn E b H I A C y z
    let L := ((jointLabels hn E hkn I y z).card:ℝ)
    let d := kernelCovolume (jointRows hn E hkn I y z) β
    |N - L/(Q:ℝ)^m * volume.real R/d| ≤ regionError n k m ((n:ℝ)*C*A) (width β Q) / d := by
  intro Q R N L d
  have hQ : 0 < (Q:ℝ) := Nat.cast_pos.mpr (kernelModulus_pos hn E I)
  have hd : 0 < d := MaynardLatticeTile.covolume_pos β
  have hL : L ≤ (Q:ℝ)^m := by
    dsimp only [L,Q]
    exact_mod_cast jointLabels_card_le hn E hkn I y z β
  have h := intersectionCount_scaled_error hn E hkn b H I A C y z β ha hband hH hB
  let err := regionError n k m ((n:ℝ)*C*A) (width β Q)
  have hE : 0 ≤ err := regionError_nonneg hB (width_nonneg β Q)
  have he : N - L/(Q:ℝ)^m * volume.real R/d =
      (N*((Q:ℝ)^m*d) - L*volume.real R) / ((Q:ℝ)^m*d) := by field_simp
  rw [he,abs_div,abs_of_pos (by positivity : 0 < (Q:ℝ)^m*d)]
  apply (div_le_iff₀ (by positivity)).mpr
  refine (h.trans (mul_le_mul_of_nonneg_right hL hE)).trans_eq ?_
  change (Q:ℝ)^m * err = err/d*((Q:ℝ)^m*d)
  field_simp

end
end MaynardBilinear

namespace MaynardBilinear

open NumberField Module Matrix MaynardIntegralCoordinates MaynardLattice MaynardReducedKernel
open MaynardKernelReduction MaynardMinorIndex MaynardDoubleKernel MaynardSplitRows
open MaynardMaximal MaynardCoefficientMinima IncompleteNormTypeI
open scoped nonZeroDivisors Classical

section Kernel

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem minor_smul_range (A : Matrix κ ι ℤ) (hA : finrank ℤ A.mulVecLin.range = Fintype.card κ)
    (v : κ → ℤ) : minorGcd A • v ∈ A.mulVecLin.range := by
  let B := (finBasisOfFinrankEq ℤ A.mulVecLin.range hA).reindex (Fintype.equivFin κ).symm
  let V := imageColumns A B
  obtain ⟨_,C,_,hC⟩ := image_factorizations A B
  have hmem : V.det • v ∈ A.mulVecLin.range := by
    refine ⟨C.mulVec (V.adjugate.mulVec v),?_⟩
    rw [Matrix.mulVecLin_apply,Matrix.mulVec_mulVec,hC]
    change V.mulVec (V.adjugate.mulVec v) = _
    rw [Matrix.mulVec_mulVec,Matrix.mul_adjugate,Matrix.smul_mulVec,Matrix.one_mulVec]
  rw [minorGcd_eq_image_det A B, ← Nat.cast_smul_eq_nsmul ℤ, Int.natCast_natAbs]
  rcases le_total 0 V.det with h|h
  · rw [abs_of_nonneg h]
    exact hmem
  · rw [abs_of_nonpos h,neg_smul]
    exact A.mulVecLin.range.neg_mem hmem

omit [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
private theorem cast_mulVec (A : Matrix κ ι ℤ) (q : ℕ) (x : ι → ℤ) :
    (A.map (Int.castRingHom (ZMod q))).mulVec (castVector q x) = castVector q (A.mulVecLin x) :=
  funext fun i => ((Int.castRingHom (ZMod q)).map_mulVec A x i).symm

theorem lift_mod_minor (A : Matrix κ ι ℤ) (hA : finrank ℤ A.mulVecLin.range = Fintype.card κ)
    {g : ℕ} (hg : minorGcd A ∣ g) (q : ℕ) (x : ι → ℤ)
    (hx : (A.map (Int.castRingHom (ZMod (q*g)))).mulVec (castVector (q*g) x) = 0) :
    ∃ w : A.mulVecLin.ker, castVector q w.val = castVector q x := by
  rw [cast_mulVec] at hx
  have hdiv (i : κ) : ((q*g:ℕ):ℤ) ∣ A.mulVecLin x i :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (congrFun hx i)
  choose y hy using hdiv
  have hxy : A.mulVecLin x = (q*g) • y := funext fun i => by
    rw [Pi.smul_apply,nsmul_eq_mul]
    exact hy i
  have hgmem : g • y ∈ A.mulVecLin.range := by
    obtain ⟨d,hd⟩ := hg
    rw [hd,mul_smul]
    exact minor_smul_range A hA _
  obtain ⟨z,hz⟩ := hgmem
  have hker : x-q • z ∈ A.mulVecLin.ker := by
    rw [LinearMap.mem_ker,map_sub,map_nsmul,hz,hxy,mul_smul,sub_self]
  refine ⟨⟨_,hker⟩,?_⟩
  funext i
  change (((x - q • z) i:ℤ):ZMod q) = (x i:ZMod q)
  simp [nsmul_eq_mul]

theorem liftable_iff_mod_minor (A : Matrix κ ι ℤ) (hA : finrank ℤ A.mulVecLin.range = Fintype.card κ)
    {g : ℕ} (hg : minorGcd A ∣ g) (q : ℕ) (r : ι → ZMod q) :
    (∃ w : A.mulVecLin.ker, castVector q w.val = r) ↔
      ∃ u : ι → ZMod (q*g), (A.map (Int.castRingHom (ZMod (q*g)))).mulVec u = 0 ∧
        (fun i => ZMod.castHom (dvd_mul_right q g) (ZMod q) (u i)) = r := by
  constructor
  · rintro ⟨x,rfl⟩
    refine ⟨castVector (q*g) x.val,?_,?_⟩
    · rw [cast_mulVec,LinearMap.mem_ker.mp x.property]
      ext i
      simp [castVector]
    · funext i
      simp only [castVector,map_intCast]
  · rintro ⟨u,hu,rfl⟩
    choose w hw using fun i => ZMod.intCast_surjective (u i)
    have he : castVector (q*g) w = u := funext hw
    obtain ⟨x,hx⟩ := lift_mod_minor A hA hg q w (by rwa [he])
    refine ⟨x,hx.trans ?_⟩
    funext i
    rw [←hw i,map_intCast]
    rfl

end Kernel

variable {K : Type} [Field K] [NumberField K] {n k θ : ℕ}
    (hn : 0 < n) (E : RationalOrder n θ ≃ₐ[ℚ] K) (hkn : k ≤ n)
    (I : (Ideal (𝓞 K))⁰) (y z : ↥I.val)

theorem map_jointRows (q : ℕ) :
    (jointRows hn E hkn I y z).map (Int.castRingHom (ZMod q)) =
      rawTail hkn (θ:ZMod q) (coefficients (castVector q (coordinates hn E y.val)))
        (coefficients (castVector q (coordinates hn E z.val))) := by
  ext i j
  cases i <;>
    simp only [jointRows,U,pairRows,Matrix.map_apply,rawTail,rawMatrix,Matrix.of_apply,
      Sum.elim_inl,Sum.elim_inr,coefficients] <;>
    split_ifs <;> simp [castVector]

def reduceLabel (q g : ℕ) (u : Fin n → ZMod (q*g)) : Fin n → ZMod q :=
  fun i => ZMod.castHom (dvd_mul_right q g) (ZMod q) (u i)

theorem reduceLabel_cast (q g : ℕ) (v : Fin n → ℤ) :
    reduceLabel q g (castVector (q*g) v) = castVector q v := by
  funext i
  simp only [reduceLabel,castVector,map_intCast]

noncomputable def residueLabels (g : ℕ)
    (Y Z : Fin n → ZMod (kernelModulus hn E I * g)) :
    Finset (Fin n → ZMod (kernelModulus hn E I)) :=
  let Q := kernelModulus hn E I
  let : NeZero Q := ⟨(kernelModulus_pos hn E I).ne'⟩
  Finset.univ.filter fun r =>
    (∃ u : Fin n → ZMod (Q*g),
      (rawTail hkn (θ:ZMod (Q*g)) (coefficients Y) (coefficients Z)).mulVec u = 0 ∧
      reduceLabel Q g u = r) ∧
    coeffMap hn le_rfl E (representative r) ∈ pairedScale hn E I ∧
    (mulMatrix (θ:ZMod Q) (reduceLabel Q g Y)).mulVec r = 0 ∧
    (mulMatrix (θ:ZMod Q) (reduceLabel Q g Z)).mulVec r = 0

theorem jointLabels_eq_residueLabels {g : ℕ} (hg : 0 < g)
    (hd : minorGcd (jointRows hn E hkn I y z) ∣ g) :
    jointLabels hn E hkn I y z = residueLabels hn E hkn I g
      (castVector (kernelModulus hn E I * g) (coordinates hn E y.val))
      (castVector (kernelModulus hn E I * g) (coordinates hn E z.val)) := by
  have hr : finrank ℤ (jointRows hn E hkn I y z).mulVecLin.range =
      Fintype.card (Fin k ⊕ Fin k) :=
    full_rank hkn θ _ _ (Nat.pos_of_dvd_of_pos hd hg).ne'
  ext r
  rw [mem_jointLabels,liftable_iff_mod_minor _ hr hd,map_jointRows]
  simp only [residueLabels,Finset.mem_filter,Finset.mem_univ,true_and,reduceLabel_cast]
  rfl

theorem jointLabels_congr {y' z' : ↥I.val} {g : ℕ}
    (hg : 0 < g)
    (h1 : minorGcd (jointRows hn E hkn I y z) ∣ g)
    (h2 : minorGcd (jointRows hn E hkn I y' z') ∣ g)
    (hy : coeffResidues n (kernelModulus hn E I * g) (coordinates hn E y.val) =
      coeffResidues n (kernelModulus hn E I * g) (coordinates hn E y'.val))
    (hz : coeffResidues n (kernelModulus hn E I * g) (coordinates hn E z.val) =
      coeffResidues n (kernelModulus hn E I * g) (coordinates hn E z'.val)) :
    jointLabels hn E hkn I y z = jointLabels hn E hkn I y' z' := by
  rw [jointLabels_eq_residueLabels hn E hkn I y z hg h1,
    jointLabels_eq_residueLabels hn E hkn I y' z' hg h2]
  exact congrArg₂ (residueLabels hn E hkn I g) hy hz

end MaynardBilinear

namespace MaynardBilinear

open Finset NumberField MeasureTheory Module MaynardMinorIndex MaynardLattice MaynardIntegralCoordinates
open MaynardLatticeTile MaynardKernelReduction MaynardMaximal MaynardDoubleKernel MaynardReducedKernel
open MaynardSplitRows
open scoped nonZeroDivisors Classical

noncomputable section

variable {K : Type} [Field K] [NumberField K] {n k m θ M : ℕ}

def realRows (hkn : k ≤ n) (θ : ℕ) (v w : Fin n → ℝ) : Matrix (Fin k ⊕ Fin k) (Fin n) ℝ :=
  rawTail hkn (θ:ℝ) (coefficients v) (coefficients w)

def realSection (hkn : k ≤ n) (θ : ℕ) (v w : Fin n → ℝ) :
    Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
  (realRows hkn θ v w).toEuclideanLin.ker

def sectionVolume (hkn : k ≤ n) (θ : ℕ) (b : Fin (n-k) → Fin M) (H Q : ℕ)
    (A C : ℝ) (v w : Fin n → ℝ) : ℝ :=
  volume.real (Set.preimage (fun x : realSection hkn θ v w => x.val)
    (ambientRegion (k:=k) θ b H Q A C v w))

def gramDenominator (hkn : k ≤ n) (θ : ℕ) (v w : Fin n → ℝ) : ℝ :=
  let V := realRows hkn θ v w
  Real.sqrt (V * V.transpose).det

def archFactor (hkn : k ≤ n) (θ : ℕ) (b : Fin (n-k) → Fin M) (H Q : ℕ)
    (A C : ℝ) (v w : Fin n → ℝ) : ℝ :=
  sectionVolume hkn θ b H Q A C v w / gramDenominator hkn θ v w

theorem realRows_cast (hkn : k ≤ n) (θ : ℕ) (v w : Fin n → ℤ) :
    realRows hkn θ (fun i => (v i:ℝ)) (fun i => (w i:ℝ)) = (U hkn θ v w).map (Int.castRingHom ℝ) := by
  ext i j
  cases i <;>
    simp only [realRows,U,pairRows,Matrix.map_apply,rawTail,rawMatrix,Matrix.of_apply,
      Sum.elim_inl,Sum.elim_inr,coefficients] <;>
    split_ifs <;> simp

theorem realSection_eq (hkn : k ≤ n) (θ : ℕ) (v w : Fin n → ℤ)
    (β : Basis (Fin m) ℤ (U hkn θ v w).mulVecLin.ker) :
    realSection hkn θ (fun i => (v i:ℝ)) (fun i => (w i:ℝ)) = space β := by
  rw [space_eq_ker,realSection,realRows_cast]
  ext x
  rw [LinearMap.mem_ker,LinearMap.mem_ker]
  constructor
  · intro h
    funext i
    exact congrArg (fun z : EuclideanSpace ℝ (Fin k ⊕ Fin k) => z i) h
  · intro h
    ext i
    exact congrFun h i

theorem gramDenominator_eq (hkn : k ≤ n) (θ : ℕ) (v w : Fin n → ℤ)
    (h : minorGcd (U hkn θ v w) ≠ 0) (β : Basis (Fin (n-2*k)) ℤ (U hkn θ v w).mulVecLin.ker) :
    gramDenominator hkn θ (fun i => (v i:ℝ)) (fun i => (w i:ℝ)) =
      kernelCovolume (U hkn θ v w) β * (minorGcd (U hkn θ v w):ℝ) := by
  rw [covolume_exact hkn θ v w h β]
  unfold gramDenominator
  dsimp only
  rw [realRows_cast,← Matrix.transpose_map,← Matrix.map_mul,Int.cast_det]
  rfl

theorem gramDenominator_pos (hkn : k ≤ n) (θ : ℕ) (v w : Fin n → ℤ)
    (h : minorGcd (U hkn θ v w) ≠ 0) :
    0 < gramDenominator hkn θ (fun i => (v i:ℝ)) (fun i => (w i:ℝ)) := by
  obtain ⟨β,_⟩ := MaynardDoubleKernel.exists_reduced hkn θ v w h
  rw [gramDenominator_eq hkn θ v w h β]
  exact mul_pos (MaynardLatticeTile.covolume_pos β) (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h))

variable (hn : 0 < n) (E : RationalOrder n θ ≃ₐ[ℚ] K) (hkn : k ≤ n)
    (b : Fin (n-k) → Fin M) (H : ℕ) (I : (Ideal (𝓞 K))⁰) (A C : ℝ) (y z : ↥I.val)

def arithmeticFactor (g : ℕ) (Y Z : Fin n → ZMod (kernelModulus hn E I * g)) : ℝ :=
  (g:ℝ) * (residueLabels hn E hkn I g Y Z).card / (kernelModulus hn E I:ℝ)^(n-2*k)

theorem arithmeticFactor_bound {g : ℕ} (hg : 0 < g)
    (hd : minorGcd (jointRows hn E hkn I y z) ∣ g) :
    let Q := kernelModulus hn E I
    let f := arithmeticFactor hn E hkn I g
      (castVector (Q*g) (coordinates hn E y.val)) (castVector (Q*g) (coordinates hn E z.val))
    0 < f ∧ f ≤ g := by
  obtain ⟨β,_⟩ := MaynardDoubleKernel.exists_reduced hkn θ
    (coordinates hn E y.val) (coordinates hn E z.val) (Nat.pos_of_dvd_of_pos hd hg).ne'
  have hQ := kernelModulus_pos hn E I
  have hp := card_pos.mpr (show (jointLabels hn E hkn I y z).Nonempty from
    ⟨_,zero_mem_jointLabels hn E hkn I y z⟩)
  have hle := jointLabels_card_le hn E hkn I y z β
  dsimp only [arithmeticFactor]
  rw [←jointLabels_eq_residueLabels hn E hkn I y z hg hd]
  refine ⟨by positivity,?_⟩
  exact (div_le_iff₀ (by positivity)).mpr (mul_le_mul_of_nonneg_left
    (by exact_mod_cast hle) (Nat.cast_nonneg _))

variable (β : Basis (Fin (n-2*k)) ℤ (jointRows hn E hkn I y z).mulVecLin.ker)

theorem sectionVolume_eq :
    sectionVolume hkn θ b H (kernelModulus hn E I) A C
        (fun i => (coordinates hn E y.val i:ℝ)) (fun i => (coordinates hn E z.val i:ℝ)) =
      volume.real (sectionRegion hn E hkn b H I A C y z β) := by
  let f := fun S : Submodule ℝ (EuclideanSpace ℝ (Fin n)) =>
    volume.real (Set.preimage (fun x : S => x.val) (region hn E b H I A C y z))
  exact congrArg f (realSection_eq hkn θ _ _ β)

theorem intersectionCount_separated {a c : ℝ} (ha : 0 < a)
    (hband : MaynardCell.inBand (n:=n) (k:=k) θ b a c) (hH : 0 < H) (hB : 0 ≤ (n:ℝ)*C*A)
    (hg : minorGcd (jointRows hn E hkn I y z) ≠ 0) :
    let Q := kernelModulus hn E I
    let g := minorGcd (jointRows hn E hkn I y z)
    let Y := coordinates hn E y.val
    let Z := coordinates hn E z.val
    let v := fun i => (Y i:ℝ)
    let w := fun i => (Z i:ℝ)
    |intersectionCount hn E b H I A C y z -
        arithmeticFactor hn E hkn I g (castVector (Q*g) Y) (castVector (Q*g) Z) *
          archFactor hkn θ b H Q A C v w| ≤
      (g:ℝ) * regionError n k (n-2*k) ((n:ℝ)*C*A) (width β Q) / gramDenominator hkn θ v w := by
  have h := intersectionCount_volume_error hn E hkn b H I A C y z β ha hband hH hB
  dsimp only [arithmeticFactor,archFactor]
  rw [← jointLabels_eq_residueLabels hn E hkn I y z (Nat.pos_of_ne_zero hg) (dvd_refl _),
    sectionVolume_eq hn E hkn b H I A C y z β,gramDenominator_eq hkn θ _ _ hg β]
  have hg' : (minorGcd (jointRows hn E hkn I y z):ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hg
  have hQ := kernelModulus_pos hn E I
  have hd := MaynardLatticeTile.covolume_pos β
  dsimp only at h
  convert h using 1
  · congr 2
    unfold jointRows at *
    field_simp
  · unfold jointRows at *
    field_simp

theorem realSection_dim (hkn : k ≤ n) (θ : ℕ) (v w : Fin n → ℤ)
    (h : minorGcd (U hkn θ v w) ≠ 0) :
    finrank ℝ (realSection hkn θ (fun i => (v i:ℝ)) (fun i => (w i:ℝ))) = n-2*k := by
  obtain ⟨B,_⟩ := MaynardDoubleKernel.exists_reduced hkn θ v w h
  have hdim := congrArg (fun S : Submodule ℝ (EuclideanSpace ℝ (Fin n)) => finrank ℝ S)
    (realSection_eq hkn θ v w B)
  exact hdim.trans (dim_space B)

theorem sectionVolume_le (hn : 0 < n) (hkn : k ≤ n) (θ : ℕ)
    (b : Fin (n-k) → Fin M) (H Q : ℕ) (A C : ℝ) (v w : Fin n → ℝ)
    (hB : 0 ≤ (n:ℝ)*C*A) (hm : 0 < m) (hdim : finrank ℝ (realSection hkn θ v w) = m) :
    sectionVolume hkn θ b H Q A C v w ≤
      MaynardKernelBoundary.slabConstant m * ((n:ℝ)*C*A)^m := by
  let S := realSection hkn θ v w
  let B := (n:ℝ)*C*A
  let : Nontrivial S := Module.nontrivial_of_finrank_pos (show 0 < finrank ℝ S from hdim.symm ▸ hm)
  have hsub : Set.preimage (fun x : S => x.val) (ambientRegion (k:=k) θ b H Q A C v w) ⊆
      Metric.closedBall (0:S) (6*B) := by
    intro x hx
    rw [Metric.mem_closedBall,dist_zero_right]
    exact (ambientRegion_norm hn θ b H Q A C v w x.val hx).trans
      (le_mul_of_one_le_left hB (by norm_num))
  apply (measureReal_mono hsub Metric.isBounded_closedBall.measure_lt_top.ne).trans_eq
  have hd : finrank ℝ S = m := hdim
  unfold B
  rw [Measure.real,InnerProductSpace.volume_closedBall,hd,ENNReal.toReal_mul,ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (by positivity),mul_pow,MaynardKernelBoundary.slabConstant]
  ring

theorem archFactor_bound (hn : 0 < n) (hkn : k ≤ n) (hkn' : 2*k < n) (θ : ℕ)
    (b : Fin (n-k) → Fin M) (H Q : ℕ) (A C : ℝ) (v w : Fin n → ℤ)
    (hB : 0 ≤ (n:ℝ)*C*A) (hg : minorGcd (U hkn θ v w) ≠ 0)
    {L : ℝ} (hL : 0 < L)
    (hden : L ≤ gramDenominator hkn θ (fun i => (v i:ℝ)) (fun i => (w i:ℝ))) :
    let F := archFactor hkn θ b H Q A C (fun i => (v i:ℝ)) (fun i => (w i:ℝ))
    0 ≤ F ∧ F ≤ MaynardKernelBoundary.slabConstant (n-2*k) * ((n:ℝ)*C*A)^(n-2*k) / L := by
  have hp : 0 ≤ sectionVolume hkn θ b H Q A C (fun i => (v i:ℝ)) (fun i => (w i:ℝ)) :=
    measureReal_nonneg
  have hv := sectionVolume_le hn hkn θ b H Q A C _ _ hB (by omega : 0 < n-2*k)
    (realSection_dim hkn θ v w hg)
  exact ⟨div_nonneg hp (hL.le.trans hden), div_le_div₀ (hp.trans hv) hv hL hden⟩

end
end MaynardBilinear
