import Conjectures.Goldbach.Maynard2020IncompleteNormFormsRadical22over7.KernelSeparation
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsRadical22over7.GramStability

/- Adapted for the range 3*k < n from Conjectures.Goldbach.Maynard2020IncompleteNormFormsAsymptotic4k.SectionVolumePerturbation (goldbach-proofs, commit 2089407, Apache-2.0). -/

namespace MaynardBilinear

open Finset MaynardMinorRight MaynardReducedKernel MaynardSplitRows MaynardLattice

variable {n : ℕ}

theorem productFunctional_sum (θ : ℕ) (v : Fin n → ℤ) (i : Fin n)
    (x : EuclideanSpace ℝ (Fin n)) :
    productFunctional θ (fun j => (v j:ℝ)) i x =
      ∑ j, ((rawMatrix n (θ:ℤ) (coefficients v) i j:ℤ):ℝ) * x j := by
  rw [productFunctional_apply,Matrix.mulVec_apply_eq_sum]
  apply sum_congr rfl
  intro j _
  simp only [mulMatrix,rawMatrix,Matrix.of_apply,coefficients]
  split_ifs <;> simp

theorem productFunctional_bound (θ : ℕ) (v : Fin n → ℤ) (i : Fin n)
    (x : EuclideanSpace ℝ (Fin n)) {B G : ℝ} (hv : ‖euclidean v‖ ≤ B) (hx : ‖x‖ ≤ G) :
    |productFunctional θ (fun j => (v j:ℝ)) i x| ≤ (n:ℝ)*max 1 (θ:ℝ)*B*G := by
  have hB := (norm_nonneg _).trans hv
  rw [productFunctional_sum]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin n, max 1 (θ:ℝ)*B*G := by
      apply sum_le_sum
      intro j _
      rw [abs_mul,←Real.norm_eq_abs (x j)]
      exact mul_le_mul (raw_entry θ v hv i j) ((PiLp.norm_apply_le x j).trans hx)
        (norm_nonneg _) (by positivity)
    _ = _ := by simp [mul_assoc]

theorem productFunctional_perturb (θ : ℕ) (v v' : Fin n → ℤ) (i : Fin n)
    (x x' : EuclideanSpace ℝ (Fin n)) {B G η δ : ℝ}
    (hv' : ‖euclidean v'‖ ≤ B) (hdv : ‖euclidean v-euclidean v'‖ ≤ η*B)
    (hx : ‖x‖ ≤ G) (hdx : ‖x-x'‖ ≤ δ*G) :
    |productFunctional θ (fun j => (v j:ℝ)) i x -
      productFunctional θ (fun j => (v' j:ℝ)) i x'| ≤
        (n:ℝ)*max 1 (θ:ℝ)*B*(η+δ)*G := by
  have hB := (norm_nonneg _).trans hdv
  let f := fun u : Fin n → ℤ => productFunctional θ (fun j => (u j:ℝ)) i
  have hdiff : |f v x-f v' x| ≤ (n:ℝ)*(max 1 (θ:ℝ)*(η*B)*G) := by
    unfold f
    rw [productFunctional_sum,productFunctional_sum,←sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _ : Fin n, max 1 (θ:ℝ)*(η*B)*G := by
        apply sum_le_sum
        intro j _
        rw [←sub_mul,abs_mul,←Real.norm_eq_abs (x j)]
        exact mul_le_mul (raw_difference θ v v' hdv i j) ((PiLp.norm_apply_le x j).trans hx)
          (norm_nonneg _) (mul_nonneg (zero_le_one.trans (le_max_left ..)) hB)
      _ = _ := by simp
  have hsmall : |f v' x-f v' x'| ≤ (n:ℝ)*max 1 (θ:ℝ)*B*(δ*G) := by
    rw [←map_sub]
    exact productFunctional_bound θ v' i _ hv' hdx
  exact (abs_sub_le (f v x) (f v' x) (f v' x')).trans
    ((add_le_add hdiff hsmall).trans_eq (by ring))

end MaynardBilinear

namespace MaynardBilinear

open NumberField Module MeasureTheory Finset Metric MaynardKernelPerturbation MaynardKernelBoundary
open MaynardDoubleKernel MaynardMinorRight MaynardArchDirection MaynardReducedKernel
open MaynardMacroPartition
open scoped Classical

noncomputable section

section SectionTransfer

variable {E F ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem relative_slab (f : E →L[ℝ] ℝ) {x : E} {G ρ t : ℝ}
    (hx : ‖x‖ ≤ G) (ht : t ≠ 0) (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1/2)
    (h : |f x-t| ≤ ρ*|t|) :
    f ≠ 0 ∧ x ∈ slab f t G (2*ρ*G) := by
  have hgap := mul_le_mul_of_nonneg_right hρ' (abs_nonneg t)
  have ht' : |t| ≤ 2*|f x| := by
    have ht₀ := abs_sub (f x) (f x-t)
    rw [sub_sub_cancel] at ht₀
    linarith only [ht₀,h,hgap]
  have hf : f ≠ 0 := by
    intro he
    rw [he,zero_apply,abs_zero,mul_zero] at ht'
    exact (abs_pos.mpr ht).not_ge ht'
  have hm : |f x| ≤ ‖f‖*G := by
    rw [←Real.norm_eq_abs]
    exact (f.le_opNorm x).trans (mul_le_mul_of_nonneg_left hx (norm_nonneg _))
  refine ⟨hf,hx,?_⟩
  calc
    _ ≤ ρ * |t| := h
    _ ≤ ρ * (2*(‖f‖*G)) :=
      mul_le_mul_of_nonneg_left (ht'.trans (mul_le_mul_of_nonneg_left hm zero_le_two)) hρ
    _ = _ := by ring

private theorem region_volume_le {S : Set E} {G : ℝ} (hG : 0 ≤ G)
    (hS : ∀ x ∈ S, ‖x‖ ≤ G) (hm : 0 < finrank ℝ E) :
    volume.real S ≤ slabConstant (finrank ℝ E) * G ^ finrank ℝ E := by
  let _ : Nontrivial E := Module.nontrivial_of_finrank_pos hm
  have hsub : S ⊆ closedBall (0:E) (6*G) := by
    intro x hx
    rw [mem_closedBall,dist_zero_right]
    exact (hS x hx).trans (le_mul_of_one_le_left hG (by norm_num))
  apply (measureReal_mono hsub Metric.isBounded_closedBall.measure_lt_top.ne).trans_eq
  rw [Measure.real,InnerProductSpace.volume_closedBall,ENNReal.toReal_mul,ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (by positivity),mul_pow,slabConstant]
  ring

theorem section_transfer (U V : E →ₗ[ℝ] F) (R : F →L[ℝ] E)
    (hU : Function.Surjective U) (hR : Function.RightInverse R V) {δ ρ G : ℝ}
    (hsmall : ‖R‖ * ‖(U-V).toContinuousLinearMap‖ ≤ δ) (hδ : δ<1)
    (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1/2) (hG : 0 ≤ G) (hm : 0 < finrank ℝ U.ker)
    (S : Set U.ker) (T : Set V.ker) (hS : ∀ x ∈ S, ‖x‖ ≤ G) (hT : ∀ y ∈ T, ‖y‖ ≤ G)
    (I : Finset ι) (f : ι → U.ker →L[ℝ] ℝ) (t : ι → ℝ)
    (hc : ∀ x ∈ S, equiv U V R hU hR hsmall hδ x ∉ T →
      ∃ i ∈ I, t i ≠ 0 ∧ |f i x-t i| ≤ ρ*|t i|) :
    let m := finrank ℝ U.ker
    volume.real S - volume.real T ≤
      (δ * m * 2^(m-1) + 2 * I.card * ρ) * slabConstant m * G^m := by
  intro m
  let e := equiv U V R hU hR hsmall hδ
  let good := S ∩ (e ⁻¹' T)
  let bad := slabs I f t G (2*ρ*G)
  have hgood (x : U.ker) (hx : x ∈ good) : ‖x‖ ≤ G := hS x hx.1
  have hg : Bornology.IsBounded good :=
    (isBounded_closedBall (x:=(0:U.ker)) (r:=G)).subset fun x hx =>
      mem_closedBall.mpr ((dist_zero_right x).trans_le (hgood x hx))
  have ht : Bornology.IsBounded T :=
    (isBounded_closedBall (x:=(0:V.ker)) (r:=G)).subset fun x hx =>
      mem_closedBall.mpr ((dist_zero_right x).trans_le (hT x hx))
  have hcov : S ⊆ good ∪ bad := by
    intro x hx
    by_cases he : e x ∈ T
    · exact Or.inl ⟨hx,he⟩
    · obtain ⟨i,hi,hne,hi'⟩ := hc x hx he
      obtain ⟨hf,hmem⟩ := relative_slab (f i) (hS x hx) hne hρ hρ' hi'
      exact Or.inr (Set.mem_iUnion₂.mpr ⟨i,mem_filter.mpr ⟨hi,hf⟩,hmem⟩)
  have hbad : volume.real bad ≤ 2 * (I.card:ℝ) * ρ * slabConstant m * G^m := by
    apply (slabs_bound I f t hG (by positivity : 0≤2*ρ*G)).trans_eq
    have hp : G^m = G*G^(m-1) := by rw [←pow_succ',Nat.sub_add_cancel hm]
    rw [hp]
    unfold m
    ring
  have heT : e '' good ⊆ T := by
    rintro _ ⟨x,hx,rfl⟩
    exact hx.2
  have hδ₀ : 0 ≤ δ := (mul_nonneg (norm_nonneg _) (norm_nonneg _)).trans hsmall
  have hgood' : volume.real good - volume.real T ≤
      δ * m * 2^(m-1) * (slabConstant m * G^m) := by
    apply (sub_le_sub_left (measureReal_mono heT ht.measure_lt_top.ne) _).trans
    apply (abs_sub_le_iff.mp (equiv_volume_error U V R hU hR hsmall hδ good)).2.trans
    exact mul_le_mul_of_nonneg_left (region_volume_le hG hgood hm) (by positivity)
  have hcover : volume.real S ≤ volume.real good + volume.real bad := (measureReal_mono hcov
    (hg.union (slabs_bounded I f t G (2*ρ*G))).measure_lt_top.ne).trans (measureReal_union_le ..)
  linarith only [hcover,hgood',hbad]

end SectionTransfer

variable {n k M H Q θ : ℕ} {A B C η δ ρ κ : ℝ}

def facetControl (θ : ℕ) (b : Fin (n-k) → Fin M) (H Q : ℕ) (A B C η δ ρ : ℝ) : Prop :=
  (n:ℝ)*δ ≤ ρ ∧ ∀ i : Fin (n-k),
    (n:ℝ)*max 1 (θ:ℝ)*B*(η+δ)*((n:ℝ)*C*A) ≤ ρ*((Q:ℝ)*((blockOffset H b i:ℝ)+1))

theorem facetControl_of_positive (θ : ℕ) (b : Fin (n-k) → Fin M) (H Q : ℕ)
    (hb : ∀ i, 1 ≤ (b i).val) (hρ : 0 ≤ ρ) (hcoord : (n:ℝ)*δ ≤ ρ)
    (hprod : (n:ℝ)*max 1 (θ:ℝ)*B*(η+δ)*((n:ℝ)*C*A) ≤ ρ*((Q:ℝ)*H)) :
    facetControl (n:=n) (k:=k) θ b H Q A B C η δ ρ := by
  refine ⟨hcoord,fun i => hprod.trans ?_⟩
  have hle : (H:ℝ) ≤ (blockOffset H b i:ℝ) := by
    simp only [blockOffset,Int.cast_mul,Int.cast_natCast]
    exact le_mul_of_one_le_left (Nat.cast_nonneg _) (by exact_mod_cast hb i)
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (hle.trans (le_add_of_nonneg_right zero_le_one)) (Nat.cast_nonneg _)) hρ

private def threshold (b : Fin (n-k) → Fin M) (H Q : ℕ) (A C : ℝ) (j : Facet n k × Bool) : ℝ :=
  if j.2 then facetRight b H Q A C j.1 else facetLeft b H Q A C j.1

private theorem close_of_crosses {t x y : ℝ} (h : crosses t x y) : |x-t| ≤ |x-y| := by
  rcases h with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · rw [abs_of_nonpos (sub_nonpos.mpr h₁),abs_of_nonpos (sub_nonpos.mpr (h₁.trans h₂))]
    exact neg_le_neg (sub_le_sub_left h₂ x)
  · rw [abs_of_nonneg (sub_nonneg.mpr h₂),abs_of_nonneg (sub_nonneg.mpr (h₁.trans h₂))]
    exact sub_le_sub_left h₁ x

private theorem facet_failure (hn : 0 < n) (θ : ℕ) (b : Fin (n-k) → Fin M) (H Q : ℕ)
    (v w v' w' : Fin n → ℤ) (x x' : EuclideanSpace ℝ (Fin n))
    (hQ : 0<Q) (hCA : 0<C*A) (hρ : 0 ≤ ρ)
    (hctrl : facetControl (n:=n) (k:=k) θ b H Q A B C η δ ρ)
    (hv' : ‖euclidean v'‖ ≤ B) (hw' : ‖euclidean w'‖ ≤ B)
    (hdv : ‖euclidean v-euclidean v'‖ ≤ η*B) (hdw : ‖euclidean w-euclidean w'‖ ≤ η*B)
    (hx : x ∈ ambientRegion (k:=k) θ b H Q A C (fun i => (v i:ℝ)) (fun i => (w i:ℝ)))
    (hbad : x' ∉ ambientRegion (k:=k) θ b H Q A C (fun i => (v' i:ℝ)) (fun i => (w' i:ℝ)))
    (hdx : ‖x-x'‖ ≤ δ*((n:ℝ)*C*A)) :
    ∃ j : Facet n k × Bool, threshold b H Q A C j ≠ 0 ∧
      |facetFunction k θ (fun i => (v i:ℝ)) (fun i => (w i:ℝ)) j.1 x - threshold b H Q A C j| ≤
        ρ * |threshold b H Q A C j| := by
  let f := facetFunction k θ (fun i => (v i:ℝ)) (fun i => (w i:ℝ))
  let g := facetFunction k θ (fun i => (v' i:ℝ)) (fun i => (w' i:ℝ))
  let L := facetLeft (n:=n) (k:=k) b H Q A C
  let U := facetRight (n:=n) (k:=k) b H Q A C
  have hnorm := ambientRegion_norm hn θ b H Q A C _ _ x hx
  have hprod (i : Fin (n-k)) (a a' : Fin n → ℤ) (ha : ‖euclidean a'‖ ≤ B)
      (hd : ‖euclidean a-euclidean a'‖ ≤ η*B) :
      let l := (Q:ℝ)*((blockOffset H b i:ℝ)+1)
      let u := (Q:ℝ)*((blockOffset H b i:ℝ)+1+H)
      0 < |l| ∧ |l| ≤ |u| ∧
      |productFunctional θ (fun j => (a j:ℝ)) (i.castLE (Nat.sub_le n k)) x -
        productFunctional θ (fun j => (a' j:ℝ)) (i.castLE (Nat.sub_le n k)) x'| ≤ ρ*|l| := by
    intro l u
    have hl : 0 < l := by unfold l blockOffset; positivity
    have hu : l ≤ u := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Nat.cast_nonneg H))
      (Nat.cast_nonneg Q)
    rw [abs_of_pos hl,abs_of_pos (hl.trans_le hu)]
    exact ⟨hl,hu,(productFunctional_perturb θ a a' _ x x' ha hd hnorm hdx).trans (hctrl.2 i)⟩
  have hd (i : Facet n k) : 0 < |L i| ∧ |L i| ≤ |U i| ∧ |f i x-g i x'| ≤ ρ*|L i| := by
    rcases i with i | i | i
    · change 0 < |-(C*A)| ∧ |-(C*A)| ≤ |C*A| ∧ |x i-x' i| ≤ ρ*|-(C*A)|
      rw [abs_neg,abs_of_pos hCA]
      refine ⟨hCA,le_rfl,?_⟩
      have h := (PiLp.norm_apply_le (x-x') i).trans hdx
      rw [Real.norm_eq_abs,PiLp.sub_apply] at h
      exact h.trans ((show δ*((n:ℝ)*C*A) = ((n:ℝ)*δ)*(C*A) by ring).trans_le
        (mul_le_mul_of_nonneg_right hctrl.1 hCA.le))
    · exact hprod i v v' hv' hdv
    · exact hprod i w w' hw' hdw
  rw [mem_ambientRegion] at hx hbad
  push Not at hbad
  obtain ⟨i,hi⟩ := hbad
  have hJ : facetInterval b H Q A C i = Set.Icc (L i) (U i) ∨
      facetInterval b H Q A C i = Set.Ico (L i) (U i) ∨
      facetInterval b H Q A C i = Set.Ioc (L i) (U i) ∨
      facetInterval b H Q A C i = Set.Ioo (L i) (U i) := by
    cases i
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  obtain ⟨hl,hu,hclose⟩ := hd i
  rcases interval_cross hJ (hx i) hi with h | h
  · exact ⟨(i,false),abs_pos.mp hl,(close_of_crosses h).trans hclose⟩
  · exact ⟨(i,true),abs_pos.mp (hl.trans_le hu),
      (close_of_crosses h).trans (hclose.trans (mul_le_mul_of_nonneg_left hu hρ))⟩

def sectionVolumeError (n k : ℕ) (A C δ ρ : ℝ) : ℝ :=
  (δ * ((n-2*k:ℕ):ℝ) * 2^(n-2*k-1) + 4 * ((n+(n-k)+(n-k):ℕ):ℝ) * ρ) *
    slabConstant (n-2*k) * ((n:ℝ)*C*A)^(n-2*k)

def sectionSet (hkn : k ≤ n) (θ : ℕ) (b : Fin (n-k) → Fin M) (H Q : ℕ)
    (A C : ℝ) (v w : Fin n → ℤ) : Set (linearRows hkn θ v w).ker :=
  {x | x.val ∈ ambientRegion (k:=k) θ b H Q A C (fun i => (v i:ℝ)) (fun i => (w i:ℝ))}

theorem sectionVolume_linearRows (hkn : k ≤ n) (θ : ℕ) (b : Fin (n-k) → Fin M) (H Q : ℕ)
    (A C : ℝ) (v w : Fin n → ℤ) :
    sectionVolume hkn θ b H Q A C (fun i => (v i:ℝ)) (fun i => (w i:ℝ)) =
      volume.real (sectionSet hkn θ b H Q A C v w) := by
  let region := ambientRegion (k:=k) θ b H Q A C (fun i => (v i:ℝ)) (fun i => (w i:ℝ))
  let vol := fun L : Submodule ℝ (EuclideanSpace ℝ (Fin n)) =>
    volume.real ((fun x : L => x.val) ⁻¹' region)
  have h : realSection hkn θ (fun i => (v i:ℝ)) (fun i => (w i:ℝ)) = (linearRows hkn θ v w).ker := by
    rw [realSection,realRows_cast]
  exact congrArg vol h

theorem sectionVolume_one_sided (hk : 0 < k) (hkn : k ≤ n) (h2 : 2*k < n) (θ : ℕ)
    (b : Fin (n-k) → Fin M) (H Q : ℕ) (v w v' w' : Fin n → ℤ)
    (hQ : 0<Q) (hCA : 0<C*A) (hB : 0<B) (hκ : 0<κ)
    (hv : ‖euclidean v‖ ≤ B) (hw : ‖euclidean w‖ ≤ B)
    (hv' : ‖euclidean v'‖ ≤ B) (hw' : ‖euclidean w'‖ ≤ B)
    (hm : κ*B^(2*k) ≤ (maxMinor hkn θ v w:ℝ))
    (hm' : κ*B^(2*k) ≤ (maxMinor hkn θ v' w':ℝ))
    (hdv : ‖euclidean v-euclidean v'‖ ≤ η*B) (hdw : ‖euclidean w-euclidean w'‖ ≤ η*B)
    (hδ₀ : rightConstant n k θ * differenceConstant n k θ * η / κ ≤ δ) (hδ : δ<1)
    (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1/2)
    (hctrl : facetControl (n:=n) (k:=k) θ b H Q A B C η δ ρ) :
    sectionVolume hkn θ b H Q A C (fun i => (v i:ℝ)) (fun i => (w i:ℝ)) -
      sectionVolume hkn θ b H Q A C (fun i => (v' i:ℝ)) (fun i => (w' i:ℝ)) ≤
        sectionVolumeError n k A C δ ρ := by
  let U := linearRows hkn θ v w
  let V := linearRows hkn θ v' w'
  let G := (n:ℝ)*C*A
  let S := sectionSet hkn θ b H Q A C v w
  let T := sectionSet hkn θ b H Q A C v' w'
  let I := (univ : Finset (Facet n k × Bool))
  let f := fun j : Facet n k × Bool =>
    (facetFunction k θ (fun i => (v i:ℝ)) (fun i => (w i:ℝ)) j.1).comp U.ker.subtypeL
  let t := threshold (n:=n) (k:=k) b H Q A C
  obtain ⟨R₀,hR₀,_⟩ := double_right_inverse hk hkn θ v w hB hκ hv hw hm
  have hU : Function.Surjective U := hR₀.surjective
  obtain ⟨R,hR,hsmall⟩ := double_transport_bound hk hkn θ v w v' w' hB hκ hv' hw' hm' hdv hdw
  have hsmall' : ‖R‖ * ‖(U-V).toContinuousLinearMap‖ ≤ δ := hsmall.trans hδ₀
  have hδpos := (mul_nonneg (norm_nonneg _) (norm_nonneg _)).trans hsmall'
  let e := equiv U V R hU hR hsmall' hδ
  have hdim : finrank ℝ U.ker = n-2*k := by
    have h := U.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hU,finrank_top,finrank_euclideanSpace,
      finrank_euclideanSpace,Fintype.card_sum,Fintype.card_fin,Fintype.card_fin] at h
    omega
  have hG : 0 ≤ G := by unfold G; rw [mul_assoc]; exact mul_nonneg (Nat.cast_nonneg _) hCA.le
  have hn := hk.trans_le hkn
  have hS (x : U.ker) (hx : x ∈ S) : ‖x‖ ≤ G := ambientRegion_norm hn θ b H Q A C _ _ x.val hx
  have hT (y : V.ker) (hy : y ∈ T) : ‖y‖ ≤ G := ambientRegion_norm hn θ b H Q A C _ _ y.val hy
  have hcross (x : U.ker) (hx : x ∈ S) (hy : e x ∉ T) :
      ∃ j ∈ I, t j ≠ 0 ∧ |f j x - t j| ≤ ρ * |t j| := by
    have hdx : ‖x.val - (e x).val‖ ≤ δ*G := by
      rw [norm_sub_rev]
      exact (equiv_close U V R hU hR hsmall' hδ x).trans
        (mul_le_mul_of_nonneg_left (hS x hx) hδpos)
    obtain ⟨j,hj⟩ := facet_failure hn θ b H Q v w v' w' x.val (e x).val hQ hCA hρ hctrl
      hv' hw' hdv hdw hx hy hdx
    exact ⟨j,mem_univ _,hj⟩
  have h := section_transfer U V R hU hR hsmall' hδ hρ hρ' hG (by omega) S T hS hT I f t hcross
  dsimp only at h
  have hcard : (I.card:ℝ) = ((n+(n-k)+(n-k):ℕ):ℝ)*2 := by
    simp [I,Facet,add_assoc]
  rw [hdim,hcard] at h
  rw [sectionVolume_linearRows,sectionVolume_linearRows]
  exact h.trans_eq (by unfold sectionVolumeError G; ring)

theorem sectionVolume_perturb (hk : 0 < k) (hkn : k ≤ n) (h2 : 2*k < n) (θ : ℕ)
    (b : Fin (n-k) → Fin M) (H Q : ℕ) (v w v' w' : Fin n → ℤ)
    (hQ : 0<Q) (hCA : 0<C*A) (hB : 0<B) (hκ : 0<κ)
    (hv : ‖euclidean v‖ ≤ B) (hw : ‖euclidean w‖ ≤ B)
    (hv' : ‖euclidean v'‖ ≤ B) (hw' : ‖euclidean w'‖ ≤ B)
    (hm : κ*B^(2*k) ≤ (maxMinor hkn θ v w:ℝ))
    (hm' : κ*B^(2*k) ≤ (maxMinor hkn θ v' w':ℝ))
    (hdv : ‖euclidean v-euclidean v'‖ ≤ η*B) (hdw : ‖euclidean w-euclidean w'‖ ≤ η*B)
    (hδ₀ : rightConstant n k θ * differenceConstant n k θ * η / κ ≤ δ) (hδ : δ<1)
    (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1/2)
    (hctrl : facetControl (n:=n) (k:=k) θ b H Q A B C η δ ρ) :
    |sectionVolume hkn θ b H Q A C (fun i => (v i:ℝ)) (fun i => (w i:ℝ)) -
      sectionVolume hkn θ b H Q A C (fun i => (v' i:ℝ)) (fun i => (w' i:ℝ))| ≤
        sectionVolumeError n k A C δ ρ := by
  apply abs_sub_le_iff.mpr
  exact ⟨sectionVolume_one_sided hk hkn h2 θ b H Q v w v' w' hQ hCA hB hκ
      hv hw hv' hw' hm hm' hdv hdw hδ₀ hδ hρ hρ' hctrl,
    sectionVolume_one_sided hk hkn h2 θ b H Q v' w' v w hQ hCA hB hκ
      hv' hw' hv hw hm' hm ((norm_sub_rev ..).trans_le hdv) ((norm_sub_rev ..).trans_le hdw)
      hδ₀ hδ hρ hρ' hctrl⟩

theorem minorGcd_ne_of_maxMinor (hkn : k ≤ n) (θ : ℕ) (v w : Fin n → ℤ)
    (h : 0 < maxMinor hkn θ v w) :
    MaynardMinorIndex.minorGcd (U hkn θ v w) ≠ 0 := by
  obtain ⟨j,_,hj⟩ := Finset.lt_sup_iff.mp h
  exact (minor_ne_zero_iff hkn θ v w).mpr ⟨j,Int.natAbs_pos.mp hj⟩

def archFactorError (n k θ : ℕ) (A B C κ η δ ρ : ℝ) : ℝ :=
  sectionVolumeError n k A C δ ρ / (κ*B^(2*k)) +
    (slabConstant (n-2*k) * ((n:ℝ)*C*A)^(n-2*k)) *
      (MaynardGramStability.stabilityConstant n k θ * η / (κ^2*B^(2*k)))

theorem archFactor_perturb (hk : 0 < k) (hkn : k ≤ n) (h2 : 2*k < n) (θ : ℕ)
    (b : Fin (n-k) → Fin M) (H Q : ℕ) (v w v' w' : Fin n → ℤ)
    (hQ : 0<Q) (hCA : 0<C*A) (hB : 0<B) (hκ : 0<κ)
    (hv : ‖euclidean v‖ ≤ B) (hw : ‖euclidean w‖ ≤ B)
    (hv' : ‖euclidean v'‖ ≤ B) (hw' : ‖euclidean w'‖ ≤ B)
    (hm : κ*B^(2*k) ≤ (maxMinor hkn θ v w:ℝ))
    (hm' : κ*B^(2*k) ≤ (maxMinor hkn θ v' w':ℝ))
    (hdv : ‖euclidean v-euclidean v'‖ ≤ η*B) (hdw : ‖euclidean w-euclidean w'‖ ≤ η*B)
    (hδ₀ : rightConstant n k θ * differenceConstant n k θ * η / κ ≤ δ) (hδ : δ<1)
    (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1/2)
    (hctrl : facetControl (n:=n) (k:=k) θ b H Q A B C η δ ρ) :
    |archFactor hkn θ b H Q A C (fun i => (v i:ℝ)) (fun i => (w i:ℝ)) -
      archFactor hkn θ b H Q A C (fun i => (v' i:ℝ)) (fun i => (w' i:ℝ))| ≤
        archFactorError n k θ A B C κ η δ ρ := by
  let V := sectionVolume hkn θ b H Q A C (fun i => (v i:ℝ)) (fun i => (w i:ℝ))
  let V' := sectionVolume hkn θ b H Q A C (fun i => (v' i:ℝ)) (fun i => (w' i:ℝ))
  let D := MaynardGramStability.denominator hkn θ v w
  let D' := MaynardGramStability.denominator hkn θ v' w'
  have hη : 0 ≤ η := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans hdv) hB
  have hpos : 0 < κ*B^(2*k) := by positivity
  have hD : κ*B^(2*k) ≤ D := hm.trans (MaynardGramStability.maxMinor_le_denominator ..)
  have hvol : |V-V'| ≤ sectionVolumeError n k A C δ ρ :=
    sectionVolume_perturb hk hkn h2 θ b H Q v w v' w' hQ hCA hB hκ
      hv hw hv' hw' hm hm' hdv hdw hδ₀ hδ hρ hρ' hctrl
  have hinv : |D⁻¹-D'⁻¹| ≤ MaynardGramStability.stabilityConstant n k θ * η / (κ^2*B^(2*k)) :=
    MaynardGramStability.reciprocal_difference hk hkn θ v w v' w' hB hη hκ
      hv hw hv' hw' hdv hdw hm hm'
  have hminor' := minorGcd_ne_of_maxMinor hkn θ v' w' (Nat.cast_pos.mp (hpos.trans_le hm'))
  have hV' : 0 ≤ V' := measureReal_nonneg
  have hG : 0 ≤ (n:ℝ)*C*A := by rw [mul_assoc]; exact mul_nonneg (Nat.cast_nonneg _) hCA.le
  have hVmax : V' ≤ slabConstant (n-2*k) * ((n:ℝ)*C*A)^(n-2*k) :=
    sectionVolume_le (hk.trans_le hkn) hkn θ b H Q A C _ _ hG (by omega : 0 < n-2*k)
      (realSection_dim hkn θ v' w' hminor')
  change |V/D - V'/D'| ≤ _
  rw [show V/D - V'/D' = (V-V')/D + V'*(D⁻¹-D'⁻¹) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_div,abs_of_pos (hpos.trans_le hD),abs_mul,abs_of_nonneg hV']
  exact add_le_add (div_le_div₀ ((abs_nonneg _).trans hvol) hvol hpos hD)
    (mul_le_mul hVmax hinv (abs_nonneg _) (hV'.trans hVmax))

end
end MaynardBilinear
