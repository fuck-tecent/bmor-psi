import Conjectures.Goldbach.Maynard2020IncompleteNormFormsAsymptotic4k.PureDiscriminant
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsAsymptotic4k.IdealTypeIDensity
import Conjectures.Goldbach.AntCycloOddPrimePidMitsuiTernary.Geometry
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsAsymptotic4k.SieveReduction
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsAsymptotic4k.IdealDesmooth
import Conjectures.Goldbach.AntCycloOddPrimePidMitsuiTernary.ArchLattice
import Conjectures.Goldbach.AntCycloOddPrimePidMitsuiTernary.Units
import Mathlib

namespace MaynardIntegralCoordinates

open NumberField Algebra Finset CMGold IncompleteNormTypeI MaynardConductor MaynardCoefficientMinima
open MaynardFullLocalIdeals MaynardMaximal MaynardPureNorm MaynardIdealTypeI MaynardAverageAlgebra

noncomputable section

variable {K : Type} [Field K] [NumberField K] {n m θ : ℕ}
    (hn : 0 < n) (E : RationalOrder n θ ≃ₐ[ℚ] K)

def denominator : ℕ := NumberField.RingOfIntegers.exponent (rootInteger hn E)

theorem denominator_pos : 0 < denominator hn E := root_exponent_pos hn E

theorem denominator_dvd : denominator hn E ∣ n^n * θ^(n-1) := root_exponent_dvd_explicit hn E

theorem denominator_mem : (denominator hn E : 𝓞 K) ∈ conductor ℤ (rootInteger hn E) := by
  let I := conductor ℤ (rootInteger hn E)
  have h := (Ideal.mem_under ℤ I).mp (Ideal.absNorm_mem (Ideal.under ℤ I))
  rw [map_natCast] at h
  exact h

theorem pad_self (x : Fin n → ℤ) : padHom n n x = x := by
  ext i
  simp [padHom]

theorem coeffMap_full (x : Fin n → ℤ) :
    coeffMap hn le_rfl E x = embedVector hn E x := by
  rw [coeffMap_eq_embedVector,pad_self]

theorem coeffMap_pad (hm : m ≤ n) (x : Fin m → ℤ) :
    coeffMap hn le_rfl E (padHom m n x) = coeffMap hn hm E x := by
  rw [coeffMap_full,coeffMap_eq_embedVector hn hm]

theorem exists_preimage (a : 𝓞 K) :
    ∃ v : Fin n → ℤ, coeffMap hn le_rfl E v = denominator hn E • a := by
  let ι := (orderToIntegers hn E).toIntAlgHom
  have hsub : Algebra.adjoin ℤ {rootInteger hn E} ≤ ι.range := by
    apply Algebra.adjoin_le
    exact Set.singleton_subset_iff.mpr ((AlgHom.mem_range ι).mpr
      ⟨AdjoinRoot.root (purePolynomial n (θ:ℤ)),rfl⟩)
  obtain ⟨x,hx⟩ := (AlgHom.mem_range ι).mp (hsub (mem_conductor_iff.mp (denominator_mem hn E) a))
  refine ⟨(basis hn (θ:ℤ)).equivFun x,?_⟩
  rw [coeffMap_full,embedVector,LinearEquiv.symm_apply_apply,nsmul_eq_mul]
  exact hx

def coordinates : 𝓞 K →ₗ[ℤ] (Fin n → ℤ) where
  toFun a := (exists_preimage hn E a).choose
  map_add' a b := by
    apply coeffMap_injective hn le_rfl E
    rw [map_add,(exists_preimage hn E a).choose_spec,(exists_preimage hn E b).choose_spec,
      (exists_preimage hn E (a+b)).choose_spec,smul_add]
  map_smul' c a := by
    apply coeffMap_injective hn le_rfl E
    rw [RingHom.id_apply,map_zsmul,(exists_preimage hn E a).choose_spec,
      (exists_preimage hn E (c • a)).choose_spec,smul_comm]

theorem coeffMap_coordinates (a : 𝓞 K) :
    coeffMap hn le_rfl E (coordinates hn E a) = denominator hn E • a :=
  (exists_preimage hn E a).choose_spec

theorem coordinates_injective : Function.Injective (coordinates hn E) := by
  intro a b h
  have he := congrArg (coeffMap hn le_rfl E) h
  rw [coeffMap_coordinates,coeffMap_coordinates,nsmul_eq_mul,nsmul_eq_mul] at he
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (denominator_pos hn E).ne') he

theorem coordinates_coeffMap (hm : m ≤ n) (x : Fin m → ℤ) :
    coordinates hn E (coeffMap hn hm E x) = denominator hn E • padHom m n x := by
  apply coeffMap_injective hn le_rfl E
  rw [coeffMap_coordinates,map_nsmul,coeffMap_pad hn E hm]

theorem coordinates_evalCoeffs (hm : m ≤ n) (x : Fin m → ℤ) :
    coordinates hn E (evalCoeffs m (rootInteger hn E) x) = denominator hn E • padHom m n x := by
  rw [← coeffMap_eq_evalCoeffs hn hm E, coordinates_coeffMap]

theorem coordinates_embedVector (x : Fin n → ℤ) :
    coordinates hn E (embedVector hn E x) = denominator hn E • x := by
  rw [← coeffMap_full, coordinates_coeffMap, pad_self]

theorem linear_coordinates_bound (R : 𝓞 K →ₗ[ℤ] (Fin n → ℤ)) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (a : 𝓞 K) (i : Fin n), |(R a i : ℝ)| ≤ C * ‖emb a‖ := by
  let B := NumberField.RingOfIntegers.basis K
  let H := fun i => ∑ j, |(R (B j) i:ℝ)|
  let A := max 1 (∑ i, H i)
  have hA : 1 ≤ A := le_max_left _ _
  refine ⟨A*geoConst K, one_le_mul_of_one_le_of_one_le hA (one_le_geoConst K), ?_⟩
  intro a i
  have hR : R a = ∑ j, coord a j • R (B j) := by
    conv_lhs => rw [← sum_coord_basis a]
    rw [map_sum]
    exact sum_congr rfl fun j _ => R.map_smul _ _
  have hH (j : Fin n) : 0 ≤ H j := sum_nonneg fun _ _ => abs_nonneg _
  have hsum : H i ≤ A := (single_le_sum (s:=univ) (fun j _ => hH j) (mem_univ i)).trans
    (le_max_right _ _)
  rw [hR,Finset.sum_apply,Int.cast_sum]
  calc
    _ ≤ ∑ j, |((coord a j • R (B j) i : ℤ):ℝ)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, |(R (B j) i:ℝ)| * ht a := by
      apply sum_le_sum
      intro j _
      rw [smul_eq_mul, Int.cast_mul,abs_mul,mul_comm]
      exact mul_le_mul_of_nonneg_left (abs_coord_le_ht a j) (abs_nonneg _)
    _ = H i * ht a := (sum_mul _ _ _).symm
    _ ≤ A * (geoConst K * ‖emb a‖) :=
      mul_le_mul hsum (ht_le_norm_emb a) (ht_nonneg _) (zero_le_one.trans hA)
    _ = _ := (mul_assoc ..).symm

theorem coordinates_bound :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (a : 𝓞 K) (i : Fin n), |(coordinates hn E a i:ℝ)| ≤ C * ‖emb a‖ :=
  linear_coordinates_bound (coordinates hn E)

theorem integral_coordinates :
    ∃ (q : ℕ) (R : 𝓞 K →ₗ[ℤ] (Fin n → ℤ)) (C : ℝ), 0 < q ∧ q ∣ n^n * θ^(n-1) ∧
      1 ≤ C ∧ Function.Injective R ∧
      (∀ a, coeffMap hn le_rfl E (R a) = q • a) ∧
      (∀ a i, |(R a i:ℝ)| ≤ C * ‖emb a‖) ∧
      ∀ (m : ℕ), m ≤ n → ∀ x : Fin m → ℤ,
        R (evalCoeffs m (rootInteger hn E) x) = q • padHom m n x := by
  obtain ⟨C,hC,h⟩ := coordinates_bound hn E
  exact ⟨_,_,C,denominator_pos hn E,denominator_dvd hn E,hC,coordinates_injective hn E,
    coeffMap_coordinates hn E,h,fun _ hm => coordinates_evalCoeffs hn E hm⟩

end
end MaynardIntegralCoordinates

namespace MaynardIntegralCoordinates

open NumberField IncompleteNormTypeI MaynardMaximal MaynardAverageAlgebra MaynardLattice

variable {n : ℕ}

theorem coeffResidues_zero_iff (D : ℕ) (x : Fin n → ℤ) :
    coeffResidues n D x = 0 ↔ ∀ i, (D:ℤ) ∣ x i := by
  rw [funext_iff]
  exact forall_congr' fun i => ZMod.intCast_zmod_eq_zero_iff_dvd (x i) D

theorem coeffResidues_eq_iff (D : ℕ) (x y : Fin n → ℤ) :
    coeffResidues n D x = coeffResidues n D y ↔ ∃ z : Fin n → ℤ, x-y = D • z := by
  rw [← sub_eq_zero,← map_sub,coeffResidues_zero_iff]
  constructor
  · intro h
    choose z hz using h
    refine ⟨z,?_⟩
    funext i
    rw [Pi.smul_apply,nsmul_eq_mul]
    exact hz i
  · rintro ⟨z,hz⟩ i
    rw [hz,Pi.smul_apply,nsmul_eq_mul]
    exact dvd_mul_right _ _

theorem coeffResidues_of_dvd {D M : ℕ} (hd : D ∣ M) {x y : Fin n → ℤ}
    (h : coeffResidues n M x = coeffResidues n M y) :
    coeffResidues n D x = coeffResidues n D y := by
  obtain ⟨z,hz⟩ := (coeffResidues_eq_iff M x y).mp h
  obtain ⟨k,rfl⟩ := hd
  exact (coeffResidues_eq_iff D x y).mpr ⟨k • z, hz.trans (mul_smul _ _ _)⟩

section Coordinates

variable {K : Type} [Field K] [NumberField K] {θ : ℕ} (hn : 0 < n)
    (E : RationalOrder n θ ≃ₐ[ℚ] K)

theorem denominator_smul_mem_range (z : Fin n → ℤ) :
    denominator hn E • z ∈ LinearMap.range (coordinates hn E) :=
  LinearMap.mem_range.mpr ⟨_,coordinates_embedVector hn E z⟩

theorem coordinates_range_index :
    (LinearMap.range (coordinates hn E)).toAddSubgroup.index ∣ (denominator hn E)^n := by
  let q := denominator hn E
  let : NeZero q := ⟨(denominator_pos hn E).ne'⟩
  rw [← coeffResidues_index n q]
  apply AddSubgroup.index_dvd_of_le
  intro z hz
  have he : coeffResidues n q z = coeffResidues n q 0 :=
    (AddMonoidHom.mem_ker.mp hz).trans (map_zero _).symm
  obtain ⟨u,hu⟩ := (coeffResidues_eq_iff q z 0).mp he
  rw [sub_zero] at hu
  exact LinearMap.mem_range.mpr ⟨_,(coordinates_embedVector hn E u).trans hu.symm⟩

theorem coordinates_congr_iff (D : ℕ) (a b : 𝓞 K) :
    coeffResidues n (denominator hn E * D) (coordinates hn E a) =
      coeffResidues n (denominator hn E * D) (coordinates hn E b) ↔
      ∃ z : Fin n → ℤ, a-b = (D:𝓞 K) * embedVector hn E z := by
  rw [coeffResidues_eq_iff,←map_sub]
  constructor
  · rintro ⟨z,hz⟩
    refine ⟨z,coordinates_injective hn E ?_⟩
    rw [hz, ←nsmul_eq_mul,map_nsmul,coordinates_embedVector,←mul_smul,mul_comm D]
  · rintro ⟨z,hz⟩
    refine ⟨z,?_⟩
    rw [hz,←nsmul_eq_mul,map_nsmul,coordinates_embedVector,←mul_smul,mul_comm D]

theorem coordinates_sub_dvd (D : ℕ) {a b : 𝓞 K}
    (h : coeffResidues n (denominator hn E * D) (coordinates hn E a) =
      coeffResidues n (denominator hn E * D) (coordinates hn E b)) :
    (D:𝓞 K) ∣ a-b := by
  obtain ⟨z,hz⟩ := (coordinates_congr_iff hn E D a b).mp h
  exact ⟨embedVector hn E z,hz⟩

theorem quotient_eq_of_coordinates_congr (I : Ideal (𝓞 K)) {a b : 𝓞 K}
    (h : coeffResidues n (denominator hn E * I.absNorm) (coordinates hn E a) =
      coeffResidues n (denominator hn E * I.absNorm) (coordinates hn E b)) :
    Ideal.Quotient.mk I a = Ideal.Quotient.mk I b := by
  obtain ⟨z,hz⟩ := coordinates_sub_dvd hn E I.absNorm h
  apply Ideal.Quotient.eq.mpr
  rw [hz]
  exact I.mul_mem_right _ (Ideal.absNorm_mem I)

theorem ideal_mem_iff_of_coordinates_congr (I : Ideal (𝓞 K)) {a b : 𝓞 K}
    (h : coeffResidues n (denominator hn E * I.absNorm) (coordinates hn E a) =
      coeffResidues n (denominator hn E * I.absNorm) (coordinates hn E b)) :
    a ∈ I ↔ b ∈ I := by
  rw [←Ideal.Quotient.eq_zero_iff_mem,←Ideal.Quotient.eq_zero_iff_mem,
    quotient_eq_of_coordinates_congr hn E I h]

theorem lift_coordinates (D : ℕ) (a : 𝓞 K) (x : Fin n → ℤ)
    (h : coeffResidues n (denominator hn E * D) (coordinates hn E a) =
      coeffResidues n (denominator hn E * D) x) :
    ∃ b : 𝓞 K, coordinates hn E b = x ∧ (D:𝓞 K) ∣ a-b := by
  obtain ⟨z,hz⟩ := (coeffResidues_eq_iff _ _ _).mp h
  refine ⟨a - D • embedVector hn E z, ?_, ?_⟩
  · rw [map_sub,map_nsmul,coordinates_embedVector,←mul_smul,mul_comm D,←hz,sub_sub_cancel]
  · rw [sub_sub_cancel,nsmul_eq_mul]
    exact dvd_mul_right _ _

theorem mem_range_iff_residue (x : Fin n → ℤ) :
    x ∈ LinearMap.range (coordinates hn E) ↔
      ∃ a : 𝓞 K, coeffResidues n (denominator hn E) (coordinates hn E a) =
        coeffResidues n (denominator hn E) x := by
  constructor
  · rintro ⟨a,rfl⟩
    exact ⟨a,rfl⟩
  · rintro ⟨a,ha⟩
    obtain ⟨b,hb,_⟩ := lift_coordinates hn E 1 a x
      (coeffResidues_of_dvd (by rw [mul_one]) ha)
    exact ⟨b,hb⟩

theorem mem_ideal_image_iff_residue (I : Ideal (𝓞 K)) (x : Fin n → ℤ) :
    (∃ a ∈ I, coordinates hn E a = x) ↔
      ∃ a ∈ I, coeffResidues n (denominator hn E * I.absNorm) (coordinates hn E a) =
        coeffResidues n (denominator hn E * I.absNorm) x := by
  constructor
  · rintro ⟨a,ha,rfl⟩
    exact ⟨a,ha,rfl⟩
  · rintro ⟨a,ha,h⟩
    obtain ⟨b,hb,_⟩ := lift_coordinates hn E I.absNorm a x h
    exact ⟨b,(ideal_mem_iff_of_coordinates_congr hn E I (a:=a) (b:=b) (by rwa [hb])).mp ha,hb⟩

end Coordinates

theorem mulMatrix_residues (θ D : ℕ) (A : Fin n → ℤ) :
    (mulMatrix (θ:ℤ) A).map (Int.castRingHom (ZMod D)) =
      mulMatrix (θ:ZMod D) (coeffResidues n D A) := by
  ext i j
  simp only [Matrix.map_apply,mulMatrix,Matrix.of_apply,coefficients]
  split_ifs <;> simp [coeffResidues]

theorem mulVec_residues (θ D : ℕ) (A B : Fin n → ℤ) :
    coeffResidues n D ((mulMatrix (θ:ℤ) A).mulVec B) =
      (mulMatrix (θ:ZMod D) (coeffResidues n D A)).mulVec (coeffResidues n D B) := by
  funext i
  have h := (Int.castRingHom (ZMod D)).map_mulVec (mulMatrix (θ:ℤ) A) B i
  rw [mulMatrix_residues] at h
  exact h

theorem mulVec_congr (θ D : ℕ) {A A' B B' : Fin n → ℤ}
    (hA : coeffResidues n D A = coeffResidues n D A')
    (hB : coeffResidues n D B = coeffResidues n D B') :
    coeffResidues n D ((mulMatrix (θ:ℤ) A).mulVec B) =
      coeffResidues n D ((mulMatrix (θ:ℤ) A').mulVec B') := by
  rw [mulVec_residues,mulVec_residues,hA,hB]

theorem mulVec_dvd_iff (θ D : ℕ) (A B : Fin n → ℤ) :
    (∀ i, (D:ℤ) ∣ (mulMatrix (θ:ℤ) A).mulVec B i) ↔
      (mulMatrix (θ:ZMod D) (coeffResidues n D A)).mulVec (coeffResidues n D B) = 0 := by
  rw [←mulVec_residues,coeffResidues_zero_iff]

theorem coordinates_product_congr {K : Type} [Field K] [NumberField K] {θ : ℕ}
    (hn : 0 < n) (E : RationalOrder n θ ≃ₐ[ℚ] K) (δ : ℕ) {a b c d : 𝓞 K}
    (ha : coeffResidues n (denominator hn E ^ 2 * δ) (coordinates hn E a) =
      coeffResidues n (denominator hn E ^ 2 * δ) (coordinates hn E c))
    (hb : coeffResidues n (denominator hn E ^ 2 * δ) (coordinates hn E b) =
      coeffResidues n (denominator hn E ^ 2 * δ) (coordinates hn E d)) :
    let M := denominator hn E ^ 2 * δ
    coeffResidues n M ((mulMatrix (θ:ℤ) (coordinates hn E a)).mulVec (coordinates hn E b)) =
      coeffResidues n M ((mulMatrix (θ:ℤ) (coordinates hn E c)).mulVec (coordinates hn E d)) :=
  mulVec_congr θ _ ha hb

end MaynardIntegralCoordinates

namespace MaynardCoefficientProduct

open NumberField Finset MaynardMaximal MaynardCoefficientMinima MaynardAverageAlgebra
open MaynardLattice MaynardIdealTypeI IncompleteNormTypeI MaynardFullLocalIdeals
open MaynardCell MaynardMacroPartition MaynardIntegralCoordinates
open scoped Classical

variable {K : Type*} [Field K] [NumberField K] {n θ k m M H : ℕ}

theorem coeffMap_mulMatrix (hn : 0<n) (E : RationalOrder n θ ≃ₐ[ℚ] K) (a b : Fin n → ℤ) :
    coeffMap hn le_rfl E ((mulMatrix (θ:ℤ) a).mulVec b) =
      coeffMap hn le_rfl E a * coeffMap hn le_rfl E b := by
  simp only [coeffMap_eq_embedVector,pad_self,embedVector_mulMatrix]

theorem mulMatrix_comm (hn : 0<n) (E : RationalOrder n θ ≃ₐ[ℚ] K) (a b : Fin n → ℤ) :
    (mulMatrix (θ:ℤ) a).mulVec b = (mulMatrix (θ:ℤ) b).mulVec a := by
  apply coeffMap_injective hn le_rfl E
  rw [coeffMap_mulMatrix,coeffMap_mulMatrix,mul_comm]

theorem full_pad_eq_evalCoeffs (hn : 0<n) (E : RationalOrder n θ ≃ₐ[ℚ] K) (hm : m ≤ n)
    (x : Fin m → ℤ) : coeffMap hn le_rfl E (padHom m n x) = evalCoeffs m (rootInteger hn E) x := by
  rw [coeffMap_eq_embedVector,pad_self,←coeffMap_eq_embedVector hn hm E,coeffMap_eq_evalCoeffs]

theorem tail_pad (hkn : k ≤ n) (x : Fin (n-k) → ℤ) (j : Fin k) :
    padHom (n-k) n x (tailIndex hkn j) = 0 := by
  simp [padHom,tailIndex]

theorem scaled_tail_pad (hkn : k ≤ n) (d : ℕ) (x : Fin (n-k) → ℤ) (j : Fin k) :
    (d • padHom (n-k) n x) (tailIndex hkn j) = 0 := by
  rw [Pi.smul_apply,tail_pad,smul_zero]

theorem kernel_iff_padded (hkn : k ≤ n) (A : Matrix (Fin n) (Fin n) ℤ) (a : Fin n → ℤ) :
    a ∈ (tailMap hkn A).ker ↔ ∃ x : Fin (n-k) → ℤ, A.mulVec a = padHom (n-k) n x := by
  rw [mem_kernel_iff]
  constructor
  · intro h
    refine ⟨fun i => A.mulVec a (i.castLE (Nat.sub_le n k)),?_⟩
    funext i
    by_cases hi : i.val < n-k
    · simp [padHom,hi]
    · let j : Fin k := ⟨i.val-(n-k),by omega⟩
      have he : tailIndex hkn j = i := by
        apply Fin.ext
        change n-k+(i.val-(n-k)) = i.val
        omega
      rw [←he,tail_pad,h]
  · rintro ⟨x,hx⟩ j
    rw [hx,tail_pad]

theorem scaled_vector_iff (hkn : k ≤ n) (A : Matrix (Fin n) (Fin n) ℤ) (a : Fin n → ℤ)
    (d : ℕ) (x : Fin (n-k) → ℤ) :
    A.mulVec a = d • padHom (n-k) n x ↔
      a ∈ (tailMap hkn A).ker ∧
      ∀ i : Fin (n-k), A.mulVec a (i.castLE (Nat.sub_le n k)) = (d:ℤ) * x i := by
  constructor
  · intro h
    rw [mem_kernel_iff,h]
    refine ⟨scaled_tail_pad hkn d x,?_⟩
    intro i
    simp [Pi.smul_apply,padHom]
  · rintro ⟨hker,hhead⟩
    obtain ⟨u,hu⟩ := (kernel_iff_padded hkn A a).mp hker
    have he : u = d • x := by
      funext i
      have h := hhead i
      rw [hu] at h
      simpa [padHom] using h
    rw [hu,he,map_nsmul]

theorem scaled_product_iff (hn : 0<n) (E : RationalOrder n θ ≃ₐ[ℚ] K)
    {q : ℕ} (hq : 0 < q) (R : 𝓞 K → Fin n → ℤ)
    (hR : ∀ a, coeffMap hn le_rfl E (R a) = q • a)
    (a b : 𝓞 K) (δ : ℕ) (x : Fin (n-k) → ℤ) :
    a*b = (δ : 𝓞 K) * evalCoeffs (n-k) (rootInteger hn E) x ↔
      (mulMatrix (θ:ℤ) (R a)).mulVec (R b) = (q^2 * δ) • padHom (n-k) n x := by
  have hq0 : (q:𝓞 K)^2 ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hq.ne')
  rw [← (coeffMap_injective hn le_rfl E).eq_iff,coeffMap_mulMatrix,hR,hR,map_nsmul,
    full_pad_eq_evalCoeffs hn E (Nat.sub_le n k),nsmul_eq_mul,nsmul_eq_mul,nsmul_eq_mul,
    Nat.cast_mul,Nat.cast_pow]
  rw [show (q:𝓞 K)*a*((q:𝓞 K)*b)=(q:𝓞 K)^2*(a*b) by ring, mul_assoc ((q:𝓞 K)^2)]
  exact (mul_right_injective₀ hq0).eq_iff.symm

theorem scaled_kernel_pair (hn : 0<n) (E : RationalOrder n θ ≃ₐ[ℚ] K) (hkn : k ≤ n)
    {a b : Fin n → ℤ} {d : ℕ} {x : Fin (n-k) → ℤ}
    (h : (mulMatrix (θ:ℤ) a).mulVec b = d • padHom (n-k) n x) :
    a ∈ (tailMap hkn (mulMatrix (θ:ℤ) b)).ker ∧ b ∈ (tailMap hkn (mulMatrix (θ:ℤ) a)).ker := by
  rw [mem_kernel_iff,mem_kernel_iff,mulMatrix_comm hn E b a,h]
  exact ⟨scaled_tail_pad hkn d x,scaled_tail_pad hkn d x⟩

section Integral

variable {L : Type} [Field L] [NumberField L]

theorem coordinates_product_iff (hn : 0<n) (E : RationalOrder n θ ≃ₐ[ℚ] L)
    (a b : 𝓞 L) (δ : ℕ) (x : Fin (n-k) → ℤ) :
    a*b = (δ : 𝓞 L) * evalCoeffs (n-k) (rootInteger hn E) x ↔
      (mulMatrix (θ:ℤ) (coordinates hn E a)).mulVec (coordinates hn E b) =
        (denominator hn E ^ 2 * δ) • padHom (n-k) n x :=
  scaled_product_iff hn E (denominator_pos hn E) (coordinates hn E) (coeffMap_coordinates hn E)
    a b δ x

theorem coordinates_kernel_iff (hn : 0<n) (E : RationalOrder n θ ≃ₐ[ℚ] L)
    (hkn : k ≤ n) (a b : 𝓞 L) (δ : ℕ) (x : Fin (n-k) → ℤ) :
    a*b = (δ : 𝓞 L) * evalCoeffs (n-k) (rootInteger hn E) x ↔
      coordinates hn E a ∈ (tailMap hkn (mulMatrix (θ:ℤ) (coordinates hn E b))).ker ∧
      ∀ i : Fin (n-k),
        (mulMatrix (θ:ℤ) (coordinates hn E b)).mulVec (coordinates hn E a) (i.castLE (Nat.sub_le n k)) =
          ((denominator hn E ^ 2 * δ : ℕ):ℤ) * x i := by
  rw [mul_comm a b,coordinates_product_iff hn E b a δ x]
  exact scaled_vector_iff hkn _ _ _ _

theorem cell_product_iff (hn : 0<n) (E : RationalOrder n θ ≃ₐ[ℚ] L)
    (a b : 𝓞 L) (δ : ℕ) (c : Fin (n-k) → Fin M) (u : Fin (n-k) → Fin H) :
    a*b = (δ : 𝓞 L) * integralGenerator hn E (joinBlocks (n-k) M H (c,u)) ↔
      (mulMatrix (θ:ℤ) (coordinates hn E a)).mulVec (coordinates hn E b) =
        (denominator hn E ^ 2 * δ) • padHom (n-k) n (cellCoordinates c u) := by
  rw [←cell_eval_eq_generator hn E c u, coordinates_product_iff hn E a b δ (cellCoordinates c u)]

theorem cell_product_mem_kernel (hn : 0<n) (E : RationalOrder n θ ≃ₐ[ℚ] L) (hkn : k ≤ n)
    {a b : 𝓞 L} {δ : ℕ} {c : Fin (n-k) → Fin M} {u : Fin (n-k) → Fin H}
    (h : a*b = (δ : 𝓞 L) * integralGenerator hn E (joinBlocks (n-k) M H (c,u))) :
    coordinates hn E a ∈ (tailMap hkn (mulMatrix (θ:ℤ) (coordinates hn E b))).ker ∧
    coordinates hn E b ∈ (tailMap hkn (mulMatrix (θ:ℤ) (coordinates hn E a))).ker :=
  scaled_kernel_pair hn E hkn ((cell_product_iff hn E a b δ c u).mp h)

theorem cell_product_box_iff (hn : 0<n) (E : RationalOrder n θ ≃ₐ[ℚ] L)
    (a b : 𝓞 L) (δ : ℕ) (c : Fin (n-k) → Fin M) (H : ℕ) :
    (∃ u : Fin (n-k) → Fin H,
        a*b = (δ : 𝓞 L) * integralGenerator hn E (joinBlocks (n-k) M H (c,u))) ↔
      ∃ x ∈ coeffBox (fun i => blockOffset H c i + 1) H,
        (mulMatrix (θ:ℤ) (coordinates hn E a)).mulVec (coordinates hn E b) =
          (denominator hn E ^ 2 * δ) • padHom (n-k) n x := by
  constructor
  · rintro ⟨u,hu⟩
    exact ⟨cellCoordinates c u,cellCoordinates_mem c u,(cell_product_iff hn E a b δ c u).mp hu⟩
  · rintro ⟨x,hx,he⟩
    rw [← cellCoordinates_image c H] at hx
    obtain ⟨u,_,rfl⟩ := mem_image.mp hx
    exact ⟨u,(cell_product_iff hn E a b δ c u).mpr he⟩

end Integral

end MaynardCoefficientProduct

namespace MaynardIdealLift

open NumberField CMGold MaynardClassOrbit
open scoped nonZeroDivisors

noncomputable section

variable {K : Type} [Field K] [NumberField K]

theorem norm_cast_ne_zero (I : (Ideal (𝓞 K))⁰) : (I.val.absNorm : 𝓞 K) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Ideal.absNorm_pos_of_nonZeroDivisors I).ne'

def paired (I : (Ideal (𝓞 K))⁰) : (Ideal (𝓞 K))⁰ := by
  let δ : ↥I.val := ⟨(I.val.absNorm:𝓞 K), Ideal.absNorm_mem _⟩
  refine ⟨quotientIdeal I δ,mem_nonZeroDivisors_of_ne_zero ?_⟩
  intro h
  apply norm_cast_ne_zero I
  apply spanI_eq_zero.mp
  change spanI δ.val = 0
  rw [←quotientIdeal_mul I δ,h,zero_mul]

theorem mul_paired (I : (Ideal (𝓞 K))⁰) :
    I.val * (paired I).val = spanI (I.val.absNorm : 𝓞 K) := by
  rw [mul_comm]
  exact quotientIdeal_mul I ⟨_,Ideal.absNorm_mem I.val⟩

theorem paired_unique (I : (Ideal (𝓞 K))⁰) (D : Ideal (𝓞 K)) :
    I.val * D = spanI (I.val.absNorm : 𝓞 K) ↔ D = (paired I).val := by
  rw [←mul_paired I]
  exact ⟨mul_left_cancel₀ (nonZeroDivisors.coe_ne_zero I),congrArg (I.val * ·)⟩

theorem mk_paired (I : (Ideal (𝓞 K))⁰) :
    ClassGroup.mk0 (paired I) = (ClassGroup.mk0 I)⁻¹ :=
  ClassGroup.mk0_eq_mk0_inv_iff.mpr
    ⟨_,norm_cast_ne_zero I,(mul_comm _ _).trans (mul_paired I)⟩

theorem paired_norm (I : (Ideal (𝓞 K))⁰) :
    I.val.absNorm * (paired I).val.absNorm = I.val.absNorm ^ deg K := by
  rw [←map_mul,mul_paired,absNorm_spanI,nrm_natCast]

theorem class_generator (I : (Ideal (𝓞 K))⁰) {J : Ideal (𝓞 K)} (hJ : J ≠ 0)
    (hc : idealClass J = ClassGroup.mk0 I) :
    ∃ a : 𝓞 K, a ≠ 0 ∧ spanI a = J * (paired I).val := by
  rw [idealClass_eq hJ,←inv_inv (ClassGroup.mk0 I),←mk_paired I] at hc
  obtain ⟨a,ha,he⟩ := ClassGroup.mk0_eq_mk0_inv_iff.mp hc
  exact ⟨a,ha,he.symm⟩

theorem class_product_principal (I : (Ideal (𝓞 K))⁰) {J : Ideal (𝓞 K)} (hJ : J ≠ 0)
    (hc : idealClass J = ClassGroup.mk0 I) :
    Submodule.IsPrincipal (J * (paired I).val) := by
  obtain ⟨a,_,ha⟩ := class_generator I hJ hc
  exact (Submodule.isPrincipal_iff _).mpr ⟨a,ha.symm⟩

theorem representative_generator {J : Ideal (𝓞 K)} (hJ : J ≠ 0) :
    ∃ a : 𝓞 K, a ≠ 0 ∧ spanI a = J * (paired (representative K (idealClass J))).val :=
  class_generator _ hJ (mk_representative (idealClass J)).symm

private theorem gen_ne_zero (I : (Ideal (𝓞 K))⁰) {J : Ideal (𝓞 K)} {a : 𝓞 K}
    (hJ : J ≠ 0) (ha : spanI a = J * (paired I).val) : a ≠ 0 := by
  apply spanI_eq_zero.not.mp
  rw [ha]
  exact mul_ne_zero hJ (nonZeroDivisors.coe_ne_zero _)

private theorem rearrange (I : (Ideal (𝓞 K))⁰) {J : Ideal (𝓞 K)} {a : 𝓞 K}
    (ha : spanI a = J * (paired I).val) (D : Ideal (𝓞 K)) :
    spanI a * (D * I.val) = spanI (I.val.absNorm:𝓞 K) * (D * J) := by
  rw [ha,←mul_paired I]
  ac_rfl

theorem factor_iff_of_equation (I : (Ideal (𝓞 K))⁰) {J D : Ideal (𝓞 K)} {a b x : 𝓞 K}
    (hJ : J ≠ 0) (ha : spanI a = J * (paired I).val)
    (he : a * b = (I.val.absNorm:𝓞 K)*x) :
    spanI x = D*J ↔ spanI b = D*I.val := by
  have hm := congrArg spanI he
  rw [spanI_mul,spanI_mul] at hm
  constructor
  · intro hx
    apply mul_left_cancel₀ (mt spanI_eq_zero.mp (gen_ne_zero I hJ ha))
    exact hm.trans (by rw [hx, rearrange I ha D])
  · intro hb
    apply mul_left_cancel₀ (mt spanI_eq_zero.mp (norm_cast_ne_zero I))
    exact hm.symm.trans (by rw [hb, rearrange I ha D])

theorem product_lift_iff (I : (Ideal (𝓞 K))⁰) {J D : Ideal (𝓞 K)} {a x : 𝓞 K}
    (hJ : J ≠ 0) (ha : spanI a = J * (paired I).val) (_hD : D ≠ 0) (_hx : x ≠ 0) :
    spanI x = D*J ↔ ∃! b : 𝓞 K, spanI b = D*I.val ∧ a*b = (I.val.absNorm:𝓞 K)*x := by
  constructor
  · intro hx
    have he : spanI ((I.val.absNorm:𝓞 K)*x) = spanI a * (D * I.val) := by
      rw [spanI_mul,hx,rearrange I ha D]
    have hdvd : a ∣ (I.val.absNorm:𝓞 K)*x :=
      Ideal.span_singleton_le_span_singleton.mp (he.le.trans Ideal.mul_le_left)
    obtain ⟨b,hb⟩ := hdvd
    refine ⟨b,⟨(factor_iff_of_equation I hJ ha hb.symm).mp hx,hb.symm⟩,?_⟩
    intro c hc
    exact mul_left_cancel₀ (gen_ne_zero I hJ ha) (hc.2.trans hb)
  · rintro ⟨b,⟨hb,he⟩,_⟩
    exact (factor_iff_of_equation I hJ ha he).mpr hb

theorem product_lift_quotient_iff (I : (Ideal (𝓞 K))⁰) {J D : Ideal (𝓞 K)} {a x : 𝓞 K}
    (hJ : J ≠ 0) (ha : spanI a = J * (paired I).val) (hD : D ≠ 0) (hx : x ≠ 0) :
    spanI x = D*J ↔ ∃! b : ↥I.val, quotientIdeal I b = D ∧ a*b.val = (I.val.absNorm:𝓞 K)*x := by
  constructor
  · intro h
    obtain ⟨b,⟨hb,he⟩,hu⟩ := (product_lift_iff I hJ ha hD hx).mp h
    have hmem : b ∈ I.val :=
      (Ideal.span_singleton_le_iff_mem I.val).mp (hb.le.trans Ideal.mul_le_right)
    refine ⟨⟨b,hmem⟩,⟨(quotientIdeal_eq_iff ..).mpr hb.symm,he⟩,?_⟩
    intro c hc
    exact Subtype.ext (hu c.val ⟨((quotientIdeal_eq_iff ..).mp hc.1).symm,hc.2⟩)
  · rintro ⟨b,⟨hb,he⟩,_⟩
    exact (factor_iff_of_equation I hJ ha he).mpr ((quotientIdeal_eq_iff ..).mp hb).symm

private theorem exists_product (I J : (Ideal (𝓞 K))⁰) {a : 𝓞 K}
    (ha : spanI a = J.val * (paired I).val) (b : ↥I.val) :
    ∃ x : ↥J.val, a*b.val = (I.val.absNorm:𝓞 K)*x.val := by
  have hspan : spanI (a*b.val) =
      spanI (I.val.absNorm:𝓞 K) * (quotientIdeal I b * J.val) := by
    rw [spanI_mul,←quotientIdeal_mul I b,rearrange I ha]
  obtain ⟨x,he⟩ : (I.val.absNorm:𝓞 K) ∣ a*b.val :=
    Ideal.span_singleton_le_span_singleton.mp (hspan.le.trans Ideal.mul_le_left)
  have hx := (factor_iff_of_equation I (nonZeroDivisors.coe_ne_zero J) ha he).mpr
    (quotientIdeal_mul I b).symm
  exact ⟨⟨x,(Ideal.span_singleton_le_iff_mem J.val).mp (hx.le.trans Ideal.mul_le_right)⟩,he⟩

private def generatorMap (I J : (Ideal (𝓞 K))⁰) {a : 𝓞 K}
    (ha : spanI a = J.val * (paired I).val) : ↥I.val →ₗ[𝓞 K] ↥J.val where
  toFun b := (exists_product I J ha b).choose
  map_add' b c := by
    apply Subtype.ext
    apply mul_left_cancel₀ (norm_cast_ne_zero I)
    change _ = (I.val.absNorm:𝓞 K) *
      ((exists_product I J ha b).choose.val + (exists_product I J ha c).choose.val)
    rw [mul_add,←(exists_product I J ha b).choose_spec,
      ←(exists_product I J ha c).choose_spec,←(exists_product I J ha (b+c)).choose_spec]
    exact mul_add a b.val c.val
  map_smul' r b := by
    apply Subtype.ext
    apply mul_left_cancel₀ (norm_cast_ne_zero I)
    change _ = (I.val.absNorm:𝓞 K) * (r*(exists_product I J ha b).choose.val)
    rw [mul_left_comm (I.val.absNorm:𝓞 K) r,←(exists_product I J ha b).choose_spec,
      ←(exists_product I J ha (r • b)).choose_spec]
    exact mul_left_comm a r b.val

private theorem generatorMap_eq (I J : (Ideal (𝓞 K))⁰) {a : 𝓞 K}
    (ha : spanI a = J.val * (paired I).val) (b : ↥I.val) :
    a*b.val = (I.val.absNorm:𝓞 K)*(generatorMap I J ha b).val :=
  (exists_product I J ha b).choose_spec

def generatorEquiv (I J : (Ideal (𝓞 K))⁰) {a : 𝓞 K}
    (ha : spanI a = J.val * (paired I).val) : ↥I.val ≃ₗ[𝓞 K] ↥J.val := by
  have hj := nonZeroDivisors.coe_ne_zero J
  apply LinearEquiv.ofBijective (generatorMap I J ha)
  constructor
  · intro b c he
    apply Subtype.ext
    apply mul_left_cancel₀ (gen_ne_zero I hj ha)
    rw [generatorMap_eq I J ha b, generatorMap_eq I J ha c,he]
  · intro x
    by_cases hx : x.val = 0
    · exact ⟨0,(map_zero _).trans (Subtype.ext hx.symm)⟩
    have hD : quotientIdeal J x ≠ 0 := by
      intro h
      apply hx
      apply spanI_eq_zero.mp
      rw [← quotientIdeal_mul J x,h,zero_mul]
    obtain ⟨b,⟨_,hb⟩,_⟩ :=
      (product_lift_quotient_iff I hj ha hD hx).mp (quotientIdeal_mul J x).symm
    exact ⟨b,Subtype.ext (mul_left_cancel₀ (norm_cast_ne_zero I)
      ((generatorMap_eq I J ha b).symm.trans hb))⟩

theorem generatorEquiv_mul (I J : (Ideal (𝓞 K))⁰) {a : 𝓞 K}
    (ha : spanI a = J.val * (paired I).val) (b : ↥I.val) :
    a * b.val = (I.val.absNorm : 𝓞 K) * (generatorEquiv I J ha b).val :=
  generatorMap_eq I J ha b

theorem generatorEquiv_quotient (I J : (Ideal (𝓞 K))⁰) {a : 𝓞 K}
    (ha : spanI a = J.val * (paired I).val) (b : ↥I.val) :
    quotientIdeal J (generatorEquiv I J ha b) = quotientIdeal I b := by
  rw [quotientIdeal_eq_iff,eq_comm,
    factor_iff_of_equation I (nonZeroDivisors.coe_ne_zero J) ha (generatorEquiv_mul I J ha b)]
  exact (quotientIdeal_mul I b).symm

def pairEquiv (I J : (Ideal (𝓞 K))⁰) {a : 𝓞 K}
    (ha : spanI a = J.val * (paired I).val) :
    ↥I.val ≃ {z : Ideal (𝓞 K) × 𝓞 K // spanI z.2 = z.1 * J.val} where
  toFun b := ⟨(quotientIdeal I b,(generatorEquiv I J ha b).val),by
    rw [←generatorEquiv_quotient I J ha b]
    exact (quotientIdeal_mul J _).symm⟩
  invFun z := (generatorEquiv I J ha).symm
    ⟨z.val.2,(Ideal.span_singleton_le_iff_mem J.val).mp (z.property.le.trans Ideal.mul_le_right)⟩
  left_inv b := (generatorEquiv I J ha).symm_apply_apply b
  right_inv z := by
    let x : ↥J.val := ⟨z.val.2,(Ideal.span_singleton_le_iff_mem J.val).mp
      (z.property.le.trans Ideal.mul_le_right)⟩
    let e := generatorEquiv I J ha
    apply Subtype.ext
    change (quotientIdeal I (e.symm x),(e (e.symm x)).val) = z.val
    apply Prod.ext
    · change quotientIdeal I (e.symm x) = z.val.1
      rw [←generatorEquiv_quotient I J ha]
      change quotientIdeal J (e (e.symm x)) = z.val.1
      rw [e.apply_symm_apply,quotientIdeal_eq_iff]
      exact z.property.symm
    · exact congrArg Subtype.val (e.apply_symm_apply x)

theorem sum_pairs {M : Type*} [AddCommMonoid M] (I J : (Ideal (𝓞 K))⁰) {a : 𝓞 K}
    (ha : spanI a = J.val * (paired I).val)
    (S : Finset {z : Ideal (𝓞 K) × 𝓞 K // spanI z.2 = z.1 * J.val})
    (f : Ideal (𝓞 K) → 𝓞 K → M) :
    (∑ z ∈ S, f z.val.1 z.val.2) =
      ∑ b ∈ S.map (pairEquiv I J ha).symm.toEmbedding, f (quotientIdeal I b)
        (generatorEquiv I J ha b).val := by
  rw [Finset.sum_map]
  apply Finset.sum_congr rfl
  intro z _
  exact congrArg (fun w => f w.val.1 w.val.2) ((pairEquiv I J ha).apply_symm_apply z).symm

end
end MaynardIdealLift

namespace MaynardBalanced

open NumberField CMGold Finset
open scoped Classical nonZeroDivisors

variable {K : Type} [Field K] [NumberField K]

theorem bounds_of_comparable {a : 𝓞 K} {C : ℝ} (hC : 1 ≤ C)
    (h : ∀ v w, ‖emb a v‖ ≤ C * ‖emb a w‖) (v : InfinitePlace K) :
    (nrm a : ℝ)^(1/(deg K:ℝ))/C ≤ ‖emb a v‖ ∧
    ‖emb a v‖ ≤ C * (nrm a : ℝ)^(1/(deg K:ℝ)) := by
  have hC0 := zero_lt_one.trans_le hC
  have hpow : ((nrm a : ℝ)^(1/(deg K:ℝ))) ^ deg K = nrm a := by
    rw [one_div,Real.rpow_inv_natCast_pow (Nat.cast_nonneg _) (deg_pos K).ne']
  constructor
  · rw [div_le_iff₀ hC0,mul_comm]
    apply le_of_pow_le_pow_left₀ (deg_pos K).ne' (by positivity)
    rw [hpow]
    exact nrm_upper_of_emb_le (by positivity) (fun w => h w v)
  · rw [mul_comm C, ← div_le_iff₀ hC0]
    apply le_of_pow_le_pow_left₀ (deg_pos K).ne' (by positivity)
    rw [hpow]
    exact nrm_lower_of_le_emb (by positivity) (fun w => by rw [div_le_iff₀ hC0,mul_comm]; exact h v w)

theorem balanced_generator (K : Type) [Field K] [NumberField K] :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ I : Ideal (𝓞 K), I ≠ 0 → I.IsPrincipal →
      ∃ a : 𝓞 K, spanI a = I ∧ ∀ v : InfinitePlace K,
        (I.absNorm : ℝ)^(1/(deg K:ℝ))/C ≤ ‖emb a v‖ ∧
        ‖emb a v‖ ≤ C * (I.absNorm : ℝ)^(1/(deg K:ℝ)) := by
  obtain ⟨C,hC,hbal⟩ := balance_arch K
  refine ⟨C,hC,?_⟩
  intro I hI hpr
  obtain ⟨x,hx⟩ := (Submodule.isPrincipal_iff I).mp hpr
  have hspan : spanI x = I := hx.symm
  have hx0 : x ≠ 0 := fun hz => hI (hspan.symm.trans (spanI_eq_zero.mpr hz))
  obtain ⟨u,hu⟩ := hbal (emb x) (emb_ne_zero hx0)
  let a := (u:𝓞 K)*x
  have ha : spanI a = I := by
    rw [show a = (u:𝓞 K)*x from rfl,spanI_mul]
    have hunit : spanI (u:𝓞 K) = 1 := by
      rw [spanI,Ideal.span_singleton_eq_top.mpr u.isUnit,Ideal.one_eq_top]
    rw [hunit,one_mul,hspan]
  have hcmp (v w : InfinitePlace K) : ‖emb a v‖ ≤ C * ‖emb a w‖ := by
    rw [show a = (u:𝓞 K)*x from rfl,emb_mul]
    exact hu v w
  refine ⟨a,ha,fun v => ?_⟩
  rw [← ha,absNorm_spanI]
  exact bounds_of_comparable hC hcmp v

theorem lower_of_norm {x : 𝓞 K} {M : ℝ} (hM : 0 < M) (hx : ∀ w, ‖emb x w‖ ≤ M)
    (v : InfinitePlace K) :
    (nrm x : ℝ) / M^(deg K - 1) ≤ ‖emb x v‖ := by
  classical
  let S := (univ : Finset (InfinitePlace K)).erase v
  have hm : 0 < v.mult := Nat.pos_of_ne_zero InfinitePlace.mult_ne_zero
  have he : v.mult - 1 + ∑ w ∈ S, w.mult = deg K - 1 := by
    have hsum := univ.add_sum_erase InfinitePlace.mult (mem_univ v)
    rw [InfinitePlace.sum_mult_eq,← deg_eq] at hsum
    unfold S
    omega
  rw [div_le_iff₀ (pow_pos hM _),← prod_norm_emb,← mul_prod_erase _ _ (mem_univ v)]
  calc
    _ = ‖emb x v‖ * (‖emb x v‖^(v.mult-1) * ∏ w ∈ S, ‖emb x w‖^w.mult) := by
      rw [← mul_assoc,← pow_succ',Nat.sub_add_cancel hm]
    _ ≤ ‖emb x v‖ * (M^(v.mult-1) * ∏ w ∈ S, M^w.mult) := by
      refine mul_le_mul_of_nonneg_left (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hx v) _)
        ?_ (by positivity) (by positivity)) (norm_nonneg _)
      exact prod_le_prod₀ (fun _ _ => by positivity) (fun w _ => pow_le_pow_left₀ (norm_nonneg _) (hx w) _)
    _ = _ := by rw [prod_pow_eq_pow_sum, ←pow_add,he]

variable {a b x : 𝓞 K} {A C m M : ℝ} {N : ℕ}

theorem product_emb (hprod : a*b=(N:𝓞 K)*x) (v : InfinitePlace K) :
    ‖emb a v‖ * ‖emb b v‖ = (N:ℝ) * ‖emb x v‖ := by
  have hv : ‖emb (N:𝓞 K) v‖ = (N:ℝ) := by simp [emb]
  rw [← norm_mul,← Pi.mul_apply,← emb_mul,hprod,emb_mul,Pi.mul_apply,norm_mul,hv]

theorem partner_upper (hC : 1 ≤ C) (hA : 0 < A) (hprod : a*b=(N:𝓞 K)*x)
    (ha : ∀ v, A/C ≤ ‖emb a v‖) (hx : ∀ v, ‖emb x v‖ ≤ M) (v : InfinitePlace K) :
    ‖emb b v‖ ≤ C * (N:ℝ) * M / A := by
  have hC0 := zero_lt_one.trans_le hC
  rw [le_div_iff₀ hA]
  calc
    _ ≤ ‖emb b v‖ * (‖emb a v‖*C) :=
      mul_le_mul_of_nonneg_left ((div_le_iff₀ hC0).mp (ha v)) (norm_nonneg _)
    _ = C*(‖emb a v‖ * ‖emb b v‖) := by ring
    _ = C * (N:ℝ) * ‖emb x v‖ := by rw [product_emb hprod v,mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left (hx v) (by positivity)

theorem partner_lower (hC : 1 ≤ C) (hA : 0 < A) (hprod : a*b=(N:𝓞 K)*x)
    (ha : ∀ v, ‖emb a v‖ ≤ C*A) (hx : ∀ v, m ≤ ‖emb x v‖) (v : InfinitePlace K) :
    (N:ℝ) * m / (C*A) ≤ ‖emb b v‖ := by
  have hC0 := zero_lt_one.trans_le hC
  rw [div_le_iff₀ (mul_pos hC0 hA)]
  calc
    _ ≤ (N:ℝ) * ‖emb x v‖ := mul_le_mul_of_nonneg_left (hx v) (Nat.cast_nonneg _)
    _ = ‖emb b v‖ * ‖emb a v‖ := by rw [← product_emb hprod v,mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left (ha v) (norm_nonneg _)

theorem balanced_product_generator (K : Type) [Field K] [NumberField K] :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (J : Ideal (𝓞 K)) (I' : (Ideal (𝓞 K))⁰), J ≠ 0 →
      (J*I'.val).IsPrincipal →
      let A := ((J*I'.val).absNorm : ℝ)^(1/(deg K:ℝ))
      ∃ a : 𝓞 K, spanI a = J*I'.val ∧
        (∀ v : InfinitePlace K, A/C ≤ ‖emb a v‖ ∧ ‖emb a v‖ ≤ C*A) ∧
        ∀ (I : (Ideal (𝓞 K))⁰) (b x : 𝓞 K) (M : ℝ), a*b = (I.val.absNorm:𝓞 K)*x →
          0 < M → (∀ v, ‖emb x v‖ ≤ M) → ∀ v,
          (I.val.absNorm:ℝ) * (nrm x : ℝ) / (C*A*M^(deg K-1)) ≤ ‖emb b v‖ ∧
          ‖emb b v‖ ≤ C * (I.val.absNorm:ℝ) * M / A := by
  obtain ⟨C,hC,hgen⟩ := balanced_generator K
  refine ⟨C,hC,?_⟩
  intro J I' hJ hpr A
  have hn := mul_ne_zero hJ (nonZeroDivisors.coe_ne_zero I')
  obtain ⟨a,ha,hv⟩ := hgen (J*I'.val) hn hpr
  have hA : 0 < A := Real.rpow_pos_of_pos
    (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hn))) _
  refine ⟨a,ha,hv,?_⟩
  intro I b x M hprod hM hx v
  refine ⟨?_,partner_upper hC hA hprod (fun w => (hv w).1) hx v⟩
  refine le_of_eq_of_le ?_ (partner_lower hC hA hprod (fun w => (hv w).2) (lower_of_norm hM hx) v)
  ring

end MaynardBalanced

namespace MaynardCell

open NumberField CMGold MaynardMaximal MaynardPureNorm MaynardMacroPartition
open IncompleteNormTypeI MaynardIntegralCoordinates MaynardBalanced MaynardFullLocalIdeals
open Finset
open scoped Classical nonZeroDivisors

variable {K : Type} [Field K] [NumberField K] {n k θ M H : ℕ}

private theorem finite_coordinates (hn : 0 < n) (E : RationalOrder n θ ≃ₐ[ℚ] K)
    (I : (Ideal (𝓞 K))⁰) (B : ℝ) :
    Set.Finite {z : ↥I.val | ∀ i, |(coordinates hn E z.val i : ℝ)| ≤ B} := by
  let S := Fintype.piFinset fun _ : Fin n => Icc (-⌈B⌉) ⌈B⌉
  let R := fun z : ↥I.val => coordinates hn E z.val
  have hi : Function.Injective R := fun _ _ h => Subtype.ext (coordinates_injective hn E h)
  refine (S.finite_toSet.preimage hi.injOn).subset ?_
  intro z hz
  apply Fintype.mem_piFinset.mpr
  intro i
  have h : |R z i| ≤ ⌈B⌉ := by
    have h' := (hz i).trans (Int.le_ceil B)
    exact_mod_cast h'
  exact mem_Icc.mpr (abs_le.mp h)

noncomputable def coordinateBall (hn : 0 < n) (E : RationalOrder n θ ≃ₐ[ℚ] K)
    (I : (Ideal (𝓞 K))⁰) (B : ℝ) : Finset ↥I.val :=
  (finite_coordinates hn E I B).toFinset

theorem mem_coordinateBall (hn : 0 < n) (E : RationalOrder n θ ≃ₐ[ℚ] K)
    (I : (Ideal (𝓞 K))⁰) (B : ℝ) (z : ↥I.val) :
    z ∈ coordinateBall hn E I B ↔ ∀ i, |(coordinates hn E z.val i : ℝ)| ≤ B :=
  Set.Finite.mem_toFinset _

theorem coordinateBall_mono (hn : 0 < n) (E : RationalOrder n θ ≃ₐ[ℚ] K)
    (I : (Ideal (𝓞 K))⁰) {B B' : ℝ} (h : B ≤ B') :
    coordinateBall hn E I B ⊆ coordinateBall hn E I B' := by
  intro z hz
  exact (mem_coordinateBall hn E I B' z).mpr fun i =>
    ((mem_coordinateBall hn E I B z).mp hz i).trans h

private theorem cell_coord_upper {m : ℕ} (b : Fin m → Fin M) (u : Fin m → Fin H) (i : Fin m) :
    ‖(cellCoordinates b u i : ℂ)‖ ≤ (M:ℝ) * H := by
  have hj : cellCoordinates b u i = (((joinBlocks m M H (b,u) i).val + 1 : ℕ) : ℤ) :=
    (joinBlocks_coeff b u i).symm
  rw [hj,Int.cast_natCast,Complex.norm_natCast]
  exact_mod_cast (show (joinBlocks m M H (b,u) i).val + 1 ≤ M*H from
    (joinBlocks m M H (b,u) i).isLt)

theorem cell_embedding_upper (hn : 0 < n) (E : RationalOrder n θ ≃ₐ[ℚ] K) (M : ℕ) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ {k H : ℕ} (b : Fin (n-k) → Fin M)
      (u : Fin (n-k) → Fin H) (v : InfinitePlace K),
      ‖emb (integralGenerator hn E (joinBlocks (n-k) M H (b,u))) v‖ ≤ D * H := by
  let ω := rootInteger hn E
  let R := max 1 ‖emb ω‖
  have hR : 1 ≤ R := le_max_left _ _
  have hR0 := zero_le_one.trans hR
  refine ⟨max 1 ((n:ℝ)*M*R^n),le_max_left _ _,?_⟩
  intro k H b u v
  rw [← cell_eval_eq_generator hn E b u]
  have he : emb (evalCoeffs (n-k) ω (cellCoordinates b u)) v =
      ∑ i, (cellCoordinates b u i : ℂ) * (emb ω v)^i.val := by
    simp [emb,evalCoeffs]
  rw [he]
  calc
    _ ≤ ∑ i, ‖(cellCoordinates b u i : ℂ) * (emb ω v)^i.val‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin (n-k), ((M:ℝ)*H)*R^n := by
      apply sum_le_sum
      intro i _
      rw [norm_mul,norm_pow]
      have hv : ‖emb ω v‖ ≤ R := (norm_le_pi_norm _ _).trans (le_max_right _ _)
      exact mul_le_mul (cell_coord_upper b u i) ((pow_le_pow_left₀ (norm_nonneg _) hv _).trans
        (pow_le_pow_right₀ hR (i.isLt.le.trans (Nat.sub_le n k)))) (by positivity) (by positivity)
    _ = ((n-k : ℕ) : ℝ) * (((M:ℝ)*H)*R^n) := by simp
    _ ≤ (n:ℝ) * (((M:ℝ)*H)*R^n) :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le n k)) (by positivity)
    _ = ((n:ℝ)*M*R^n)*H := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg _)

theorem cell_embedding_lower (hn : 0 < n) (E : RationalOrder n θ ≃ₐ[ℚ] K)
    {b : Fin (n-k) → Fin M} {a c : ℝ} (ha : 0 < a) (hband : inBand (n:=n) (k:=k) θ b a c) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ H : ℕ, 0 < H → ∀ (u : Fin (n-k) → Fin H) (v : InfinitePlace K),
      δ * H ≤ ‖emb (integralGenerator hn E (joinBlocks (n-k) M H (b,u))) v‖ := by
  obtain ⟨D,hD,hup⟩ := cell_embedding_upper hn E M
  have hD0 := zero_lt_one.trans_le hD
  have hd : deg K = n := (deg_eq K).trans
    (E.toLinearEquiv.finrank_eq.symm.trans (radical_finrank hn θ))
  refine ⟨a / D^(n-1),by positivity,?_⟩
  intro H hH u v
  let x := integralGenerator hn E (joinBlocks (n-k) M H (b,u))
  have hH0 : 0 < (H : ℝ) := Nat.cast_pos.mpr hH
  have hnorm : a*(H:ℝ)^n ≤ nrm x := by
    rw [show x = _ from rfl,nrm,cell_generator_norm,Nat.cast_natAbs,Int.cast_abs]
    exact (hband H hH u).1.le.trans (le_abs_self _)
  have hl := lower_of_norm (mul_pos hD0 hH0) (hup b u) v
  rw [hd] at hl
  apply le_trans _ hl
  apply (le_div_iff₀ (pow_pos (mul_pos hD0 hH0) _)).mpr
  refine le_trans (le_of_eq ?_) hnorm
  rw [mul_pow,show (H:ℝ)^n = H*(H:ℝ)^(n-1) by rw [←pow_succ',Nat.sub_add_cancel hn]]
  field_simp

theorem cell_partner_support (hn : 0 < n) (E : RationalOrder n θ ≃ₐ[ℚ] K) (M : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (I : (Ideal (𝓞 K))⁰) {A L : ℝ}, 0 < A → 1 ≤ L → ∀ (a : 𝓞 K),
      (∀ v, A / L ≤ ‖emb a v‖) → ∀ {k H : ℕ} (b : Fin (n-k) → Fin M)
      (u : Fin (n-k) → Fin H) (z : ↥I.val),
      a*z.val = (I.val.absNorm:𝓞 K) * integralGenerator hn E (joinBlocks (n-k) M H (b,u)) →
      z ∈ coordinateBall hn E I (C*L*(I.val.absNorm:ℝ)*H/A) := by
  obtain ⟨D,hD,hup⟩ := cell_embedding_upper hn E M
  obtain ⟨C,hC,hcoord⟩ := coordinates_bound hn E
  refine ⟨C*D,one_le_mul_of_one_le_of_one_le hC hD,?_⟩
  intro I A L hA hL a ha k H b u z hprod
  have hD0 := zero_lt_one.trans_le hD
  have hL0 := zero_lt_one.trans_le hL
  have hz : ‖emb z.val‖ ≤ L*(I.val.absNorm:ℝ)*(D*H)/A :=
    (pi_norm_le_iff_of_nonneg (by positivity)).mpr (partner_upper hL hA hprod ha (hup b u))
  apply (mem_coordinateBall hn E I _ z).mpr
  intro i
  refine (hcoord z.val i).trans ((mul_le_mul_of_nonneg_left hz (zero_le_one.trans hC)).trans_eq ?_)
  ring

theorem balanced_cell_support (hn : 0 < n) (E : RationalOrder n θ ≃ₐ[ℚ] K) (M : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (J : Ideal (𝓞 K)) (I' : (Ideal (𝓞 K))⁰),
      J ≠ 0 → (J*I'.val).IsPrincipal →
      let A := ((J*I'.val).absNorm : ℝ)^(1/(n:ℝ))
      1 ≤ A ∧ ∃ a : 𝓞 K, spanI a = J*I'.val ∧
        (∀ v, A/C ≤ ‖emb a v‖ ∧ ‖emb a v‖ ≤ C*A) ∧
        ∀ (I : (Ideal (𝓞 K))⁰) {k H : ℕ} (b : Fin (n-k) → Fin M)
          (u : Fin (n-k) → Fin H) (z : ↥I.val),
          a*z.val = (I.val.absNorm:𝓞 K) * integralGenerator hn E (joinBlocks (n-k) M H (b,u)) →
          z ∈ coordinateBall hn E I (C*(I.val.absNorm:ℝ)*H/A) := by
  obtain ⟨D,hD,hs⟩ := cell_partner_support hn E M
  obtain ⟨L,hL,hgen⟩ := balanced_generator K
  have hL0 := zero_lt_one.trans_le hL
  have hLC : L ≤ D*L := le_mul_of_one_le_left hL0.le hD
  have hd : deg K = n := (deg_eq K).trans
    (E.toLinearEquiv.finrank_eq.symm.trans (radical_finrank hn θ))
  refine ⟨D*L,hL.trans hLC,?_⟩
  intro J I' hJ hpr A
  have hnz := mul_ne_zero hJ (nonZeroDivisors.coe_ne_zero I')
  have hnorm : 1 ≤ (J*I'.val).absNorm := Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hnz)
  have hA : 1 ≤ A := Real.one_le_rpow (by exact_mod_cast hnorm) (by positivity)
  have hA0 := zero_lt_one.trans_le hA
  obtain ⟨a,ha,hv⟩ := hgen _ hnz hpr
  rw [hd] at hv
  refine ⟨hA,a,ha,fun v => ⟨?_,?_⟩,?_⟩
  · exact (div_le_div_of_nonneg_left hA0.le hL0 hLC).trans (hv v).1
  · exact (hv v).2.trans (mul_le_mul_of_nonneg_right hLC hA0.le)
  intro I k H b u z hprod
  exact hs I hA0 hL a (fun v => (hv v).1) b u z hprod

end MaynardCell

namespace MaynardBilinear

open Finset NumberField CMGold MaynardClassOrbit MaynardIdealLift MaynardCell
open MaynardMaximal MaynardGenerator MaynardMacroPartition MaynardLattice
open MaynardIntegralCoordinates MaynardCoefficientProduct MaynardCoefficientMinima
open IncompleteNormTypeI
open scoped nonZeroDivisors Classical

variable {K : Type} [Field K] [NumberField K] {n k θ M H : ℕ}

noncomputable def element (hn : 0<n) (E : RationalOrder n θ ≃ₐ[ℚ] K)
    (b : Fin (n-k) → Fin M) (u : Fin (n-k) → Fin H) : 𝓞 K :=
  integralGenerator hn E (joinBlocks (n-k) M H (b,u))

theorem element_injective (hn : 0<n) (E : RationalOrder n θ ≃ₐ[ℚ] K)
    (b : Fin (n-k) → Fin M) (H : ℕ) : Function.Injective (element hn E (H:=H) b) := by
  intro u v heq
  have h := (boxGenerator_injective hn k (M*H) (θ:ℤ)) ((orderToIntegers_injective hn E) heq)
  exact congrArg Prod.snd ((joinBlocks (n-k) M H).injective h)

def meets (hn : 0<n) (E : RationalOrder n θ ≃ₐ[ℚ] K) (b : Fin (n-k) → Fin M)
    (H : ℕ) (I : (Ideal (𝓞 K))⁰) (a : 𝓞 K) (y : ↥I.val) : Prop :=
  ∃ u : Fin (n-k) → Fin H, a*y.val = (I.val.absNorm:𝓞 K)*element hn E b u

def coordinateCondition (θ : ℕ) (b : Fin (n-k) → Fin M) (H r : ℕ)
    (x y : Fin n → ℤ) : Prop :=
  ∃ z ∈ coeffBox (fun i => blockOffset H b i + 1) H,
    (mulMatrix (θ:ℤ) x).mulVec y = r • padHom (n-k) n z

theorem meets_iff (hn : 0<n) (E : RationalOrder n θ ≃ₐ[ℚ] K) (b : Fin (n-k) → Fin M)
    (H : ℕ) (I : (Ideal (𝓞 K))⁰) (a : 𝓞 K) (y : ↥I.val) :
    meets hn E b H I a y ↔ coordinateCondition θ b H (denominator hn E ^ 2 * I.val.absNorm)
      (coordinates hn E a) (coordinates hn E y.val) :=
  cell_product_box_iff hn E a y.val I.val.absNorm b H

theorem meets_kernel (hn : 0<n) (E : RationalOrder n θ ≃ₐ[ℚ] K) (hkn : k ≤ n)
    {b : Fin (n-k) → Fin M} {I : (Ideal (𝓞 K))⁰} {a : 𝓞 K} {y : ↥I.val}
    (h : meets hn E b H I a y) :
    coordinates hn E a ∈ (tailRows hkn (θ:ℤ) (coordinates hn E y.val)).mulVecLin.ker ∧
    coordinates hn E y.val ∈ (tailRows hkn (θ:ℤ) (coordinates hn E a)).mulVecLin.ker := by
  obtain ⟨u,hu⟩ := h
  rw [tailRows_linear,tailRows_linear]
  exact cell_product_mem_kernel hn E hkn (u:=u) (c:=b) (δ:=I.val.absNorm) hu

theorem multiplicity_lift (hn : 0<n) (E : RationalOrder n θ ≃ₐ[ℚ] K)
    (b : Fin (n-k) → Fin M) (H : ℕ) (I : (Ideal (𝓞 K))⁰)
    {J D : Ideal (𝓞 K)} (hJ : J ≠ 0) (hD : D ≠ 0)
    {a : 𝓞 K} (ha : spanI a = J * (paired I).val)
    (T : Finset ↥I.val) (ht : ∀ y, meets hn E b H I a y → y ∈ T) :
    multiplicity hn E b H (D*J) =
      ((T.filter fun y => quotientIdeal I y = D ∧ meets hn E b H I a y).card:ℝ) := by
  classical
  let A := univ.filter fun u : Fin (n-k) → Fin H => cellIdeal hn E b u = D*J
  let F := fun u (y : ↥I.val) =>
    quotientIdeal I y = D ∧ a*y.val = (I.val.absNorm:𝓞 K)*element hn E b (H:=H) u
  have lift (u) (hu : u ∈ A) : ∃! y, F u y := by
    have hx : spanI (element hn E b u) = D*J := (mem_filter.mp hu).2
    have hne : element hn E b u ≠ 0 := mt spanI_eq_zero.mpr (hx.symm ▸ mul_ne_zero hD hJ)
    exact (product_lift_quotient_iff I hJ ha hD hne).mp hx
  let g := fun u hu => (lift u hu).exists.choose
  have hg (u) (hu : u ∈ A) : F u (g u hu) := (lift u hu).exists.choose_spec
  apply congrArg Nat.cast
  apply card_bij g
  · intro u hu
    have hm : meets hn E b H I a (g u hu) := ⟨u,(hg u hu).2⟩
    exact mem_filter.mpr ⟨ht _ hm,(hg u hu).1,hm⟩
  · intro u hu v hv he
    have hh := (hg u hu).2
    rw [he] at hh
    exact element_injective hn E b H (mul_left_cancel₀ (norm_cast_ne_zero I)
      (hh.symm.trans (hg v hv).2))
  · intro y hy
    obtain ⟨_,hyD,u,huy⟩ := mem_filter.mp hy
    have hu : u ∈ A := mem_filter.mpr ⟨mem_univ _,
      (factor_iff_of_equation I hJ ha huy).mpr ((quotientIdeal_eq_iff ..).mp hyD).symm⟩
    exact ⟨u,hu,(lift u hu).unique (hg u hu) ⟨hyD,huy⟩⟩

theorem multiplicity_sum_lift (hn : 0<n) (E : RationalOrder n θ ≃ₐ[ℚ] K)
    (b : Fin (n-k) → Fin M) (H : ℕ) (I : (Ideal (𝓞 K))⁰)
    {J : Ideal (𝓞 K)} (hJ : J ≠ 0) {a : 𝓞 K} (ha : spanI a = J * (paired I).val)
    (T : Finset ↥I.val) (ht : ∀ y, meets hn E b H I a y → y ∈ T)
    (A : Finset (Ideal (𝓞 K))) (hA : ∀ D ∈ A, D ≠ 0) (g : Ideal (𝓞 K) → ℝ) :
    (∑ D ∈ A, g D * multiplicity hn E b H (D*J)) =
      ∑ y ∈ T with quotientIdeal I y ∈ A ∧ meets hn E b H I a y, g (quotientIdeal I y) := by
  classical
  let U := T.filter fun y => quotientIdeal I y ∈ A ∧ meets hn E b H I a y
  have hs : ∀ y ∈ U, quotientIdeal I y ∈ A := fun _ h => (mem_filter.mp h).2.1
  rw [← sum_fiberwise_of_maps_to hs]
  apply sum_congr rfl
  intro D hD
  rw [multiplicity_lift hn E b H I hJ (hA D hD) ha T ht]
  have hide : U.filter (fun y => quotientIdeal I y = D) =
      T.filter (fun y => quotientIdeal I y = D ∧ meets hn E b H I a y) := by
    ext y
    simp only [U,mem_filter]
    by_cases hy : quotientIdeal I y = D <;> simp [hy,hD]
  rw [hide,mul_comm,← nsmul_eq_mul,← sum_const]
  exact sum_congr rfl fun y hy => congrArg g (mem_filter.mp hy).2.1.symm

end MaynardBilinear

namespace MaynardDispersion

open Finset
open scoped Classical

variable {α β ι : Type*}

theorem second_moment (A : Finset α) (B : Finset β) (p : α → β → Prop)
    [∀ a b, Decidable (p a b)] (g : β → ℝ) :
    (∑ a ∈ A, (∑ b ∈ B with p a b, g b)^2) =
      ∑ b ∈ B, ∑ c ∈ B, g b*g c*((A.filter fun a => p a b ∧ p a c).card:ℝ) := by
  simp only [sq, sum_filter, sum_mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  rw [sum_comm]
  apply sum_congr rfl
  intro c _
  rw [natCast_card_filter,mul_sum]
  apply sum_congr rfl
  intro a _
  by_cases hb : p a b <;> by_cases hc : p a c <;> simp [hb,hc]

theorem cauchy_second_moment (A A' : Finset α) (B : Finset β) (p : α → β → Prop)
    [∀ a b, Decidable (p a b)] (f : α → ℝ) (g : β → ℝ)
    (hA : A' ⊆ A) (hf : ∀ a ∈ A', |f a| ≤ 1) :
    |∑ a ∈ A', f a * (∑ b ∈ B with p a b, g b)|^2 ≤
      (A'.card:ℝ) * ∑ a ∈ A, (∑ b ∈ B with p a b, g b)^2 := by
  let G (a : α) := ∑ b ∈ B with p a b, g b
  have hmass : ∑ a ∈ A', f a ^ 2 ≤ (A'.card:ℝ) := by
    calc
      _ ≤ ∑ _a ∈ A', (1:ℝ) := sum_le_sum fun a ha => (sq_le_one_iff_abs_le_one _).mpr (hf a ha)
      _ = (A'.card:ℝ) := by simp
  have hsum : ∑ a ∈ A', G a ^ 2 ≤ ∑ a ∈ A, G a ^ 2 :=
    sum_le_sum_of_subset_of_nonneg hA (fun _ _ _ => sq_nonneg _)
  rw [sq_abs]
  exact (sum_mul_sq_le_sq_mul_sq A' f G).trans
    (mul_le_mul hmass hsum (sum_nonneg (fun _ _ => sq_nonneg _)) (Nat.cast_nonneg _))

theorem cauchy_subset (A A' : Finset α) (B : Finset β) (p : α → β → Prop)
    [∀ a b, Decidable (p a b)] (f : α → ℝ) (g : β → ℝ)
    (hA : A' ⊆ A) (hf : ∀ a ∈ A', |f a| ≤ 1) :
    |∑ a ∈ A', f a * (∑ b ∈ B with p a b, g b)|^2 ≤
      (A'.card:ℝ) * ∑ b ∈ B, ∑ c ∈ B, g b*g c*((A.filter fun a => p a b ∧ p a c).card:ℝ) := by
  rw [←second_moment A B p g]
  exact cauchy_second_moment A A' B p f g hA hf

variable [DecidableEq ι]

theorem block_identity (B : Finset β) (g : β → ℝ) (L : Finset ι) (label : β → ι)
    (hl : ∀ b ∈ B, label b ∈ L) (κ : ι → ι → ℝ) :
    (∑ b ∈ B, ∑ c ∈ B, g b*g c*κ (label b) (label c)) =
      ∑ i ∈ L, ∑ j ∈ L, κ i j * (∑ b ∈ B with label b = i, g b) *
        (∑ c ∈ B with label c = j, g c) := by
  rw [←sum_fiberwise_of_maps_to hl]
  apply sum_congr rfl
  intro i _
  have hinner (b : β) (hb : b ∈ B.filter fun x => label x = i) :
      (∑ c ∈ B, g b*g c*κ (label b) (label c)) =
        ∑ j ∈ L, κ i j * g b * (∑ c ∈ B with label c = j, g c) := by
    rw [←sum_fiberwise_of_maps_to hl]
    apply sum_congr rfl
    intro j _
    rw [mul_sum]
    apply sum_congr rfl
    intro c hc
    rw [(mem_filter.mp hb).2,(mem_filter.mp hc).2]
    ring
  rw [sum_congr rfl hinner,sum_comm]
  apply sum_congr rfl
  intro j _
  rw [←sum_mul,←mul_sum]

theorem kernel_block_bound (B : Finset β) (g : β → ℝ) (K : β → β → ℝ)
    (L : Finset ι) (label : β → ι) (hl : ∀ b ∈ B, label b ∈ L) (κ : ι → ι → ℝ) :
    (∑ b ∈ B, ∑ c ∈ B, g b*g c*K b c) ≤
      (∑ i ∈ L, ∑ j ∈ L, |κ i j| * |∑ b ∈ B with label b = i, g b| *
        |∑ c ∈ B with label c = j, g c|) +
      ∑ b ∈ B, ∑ c ∈ B, |g b| * |g c| * |K b c - κ (label b) (label c)| := by
  have hsplit : (∑ b ∈ B, ∑ c ∈ B, g b*g c*K b c) =
      (∑ b ∈ B, ∑ c ∈ B, g b*g c*κ (label b) (label c)) +
      ∑ b ∈ B, ∑ c ∈ B, g b*g c*(K b c-κ (label b) (label c)) := by
    rw [←sum_add_distrib]
    apply sum_congr rfl
    intro b _
    rw [←sum_add_distrib]
    exact sum_congr rfl fun c _ => by ring
  rw [hsplit,block_identity B g L label hl κ]
  apply add_le_add
  · apply sum_le_sum
    intro i _
    apply sum_le_sum
    intro j _
    exact (le_abs_self _).trans_eq (by rw [abs_mul,abs_mul])
  · apply sum_le_sum
    intro b _
    apply sum_le_sum
    intro c _
    exact (le_abs_self _).trans_eq (by rw [abs_mul,abs_mul])

theorem block_bound (A : Finset α) (B : Finset β) (p : α → β → Prop)
    [∀ a b, Decidable (p a b)] (g : β → ℝ)
    (L : Finset ι) (label : β → ι) (hl : ∀ b ∈ B, label b ∈ L) (κ : ι → ι → ℝ) :
    (∑ a ∈ A, (∑ b ∈ B with p a b, g b)^2) ≤
      (∑ i ∈ L, ∑ j ∈ L, |κ i j| * |∑ b ∈ B with label b = i, g b| *
        |∑ c ∈ B with label c = j, g c|) +
      ∑ b ∈ B, ∑ c ∈ B, |g b| * |g c| *
        |((A.filter fun a => p a b ∧ p a c).card:ℝ) - κ (label b) (label c)| := by
  rw [second_moment A B p g]
  exact kernel_block_bound B g (fun b c => ((A.filter fun a => p a b ∧ p a c).card:ℝ)) L label hl κ

theorem cauchy_block_bound (A A' : Finset α) (B : Finset β) (p : α → β → Prop)
    [∀ a b, Decidable (p a b)] (f : α → ℝ) (g : β → ℝ)
    (hA : A' ⊆ A) (hf : ∀ a ∈ A', |f a| ≤ 1)
    (L : Finset ι) (label : β → ι) (hl : ∀ b ∈ B, label b ∈ L) (κ : ι → ι → ℝ) :
    |∑ a ∈ A', f a * (∑ b ∈ B with p a b, g b)|^2 ≤
      (A'.card:ℝ) * ((∑ i ∈ L, ∑ j ∈ L, |κ i j| * |∑ b ∈ B with label b = i, g b| *
        |∑ c ∈ B with label c = j, g c|) +
      ∑ b ∈ B, ∑ c ∈ B, |g b| * |g c| *
        |((A.filter fun a => p a b ∧ p a c).card:ℝ) - κ (label b) (label c)|) :=
  (cauchy_second_moment A A' B p f g hA hf).trans
    (mul_le_mul_of_nonneg_left (block_bound A B p g L label hl κ) (Nat.cast_nonneg _))

end MaynardDispersion

namespace MaynardBilinear

open Finset NumberField CMGold MaynardClassOrbit MaynardIdealLift MaynardCell
open MaynardMaximal MaynardIntegralCoordinates MaynardBalanced MaynardDispersion
open scoped nonZeroDivisors Classical

noncomputable section

variable {K : Type} [Field K] [NumberField K] {n k θ M : ℕ}

def rowSize (I : (Ideal (𝓞 K))⁰) (J : Ideal (𝓞 K)) : ℝ :=
  ((J * (paired I).val).absNorm:ℝ) ^ (1/(deg K:ℝ))

def outsideBall (hn : 0 < n) (E : RationalOrder n θ ≃ₐ[ℚ] K)
    (I : (Ideal (𝓞 K))⁰) (A C : ℝ) : Finset ↥(paired I).val :=
  coordinateBall hn E (paired I) (C*A)

def insideBall (hn : 0 < n) (E : RationalOrder n θ ≃ₐ[ℚ] K)
    (I : (Ideal (𝓞 K))⁰) (A C : ℝ) (H : ℕ) : Finset ↥I.val :=
  coordinateBall hn E I (C * (I.val.absNorm:ℝ)*H / A)

def intersectionCount (hn : 0 < n) (E : RationalOrder n θ ≃ₐ[ℚ] K)
    (b : Fin (n-k) → Fin M) (H : ℕ) (I : (Ideal (𝓞 K))⁰) (A C : ℝ) (y z : ↥I.val) : ℝ :=
  (((outsideBall hn E I A C).filter fun x =>
    meets hn E b H I x.val y ∧ meets hn E b H I x.val z).card:ℝ)

def weight (I : (Ideal (𝓞 K))⁰) (T : Finset (Ideal (𝓞 K))) (g : Ideal (𝓞 K) → ℝ)
    (y : ↥I.val) : ℝ :=
  if quotientIdeal I y ∈ T then g (quotientIdeal I y) else 0

theorem balanced_rows (hn : 0<n) (E : RationalOrder n θ ≃ₐ[ℚ] K) (M : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ I : (Ideal (𝓞 K))⁰, ∀ A : ℝ, 0 < A →
      ∀ J : Ideal (𝓞 K), J ≠ 0 → idealClass J = ClassGroup.mk0 I →
        A ≤ rowSize I J → rowSize I J ≤ 2*A →
        ∃ x ∈ outsideBall hn E I A C, spanI x.val = J*(paired I).val ∧
          ∀ k H : ℕ, ∀ b : Fin (n-k) → Fin M, ∀ y, meets hn E b H I x.val y →
            y ∈ insideBall hn E I A C H := by
  obtain ⟨L,hL,hgen⟩ := balanced_generator K
  obtain ⟨D,hD,hcoord⟩ := coordinates_bound hn E
  obtain ⟨U,hU,hpartner⟩ := cell_partner_support hn E M
  let C := max (D*L*2) (U*L)
  have hC : 1 ≤ C := (one_le_mul_of_one_le_of_one_le hU hL).trans (le_max_right ..)
  refine ⟨C,hC,fun I A hA J hJ hc ha hu => ?_⟩
  obtain ⟨x,hx,hbound⟩ := hgen (J*(paired I).val) (mul_ne_zero hJ (nonZeroDivisors.coe_ne_zero _))
    (class_product_principal I hJ hc)
  have hmem : x ∈ (paired I).val := (Ideal.span_singleton_le_iff_mem _).mp (hx.le.trans Ideal.mul_le_right)
  let x' : ↥(paired I).val := ⟨x,hmem⟩
  have hl0 := zero_lt_one.trans_le hL
  have hd0 := zero_lt_one.trans_le hD
  have hnorm : ‖emb x‖ ≤ L*(2*A) :=
    (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun v =>
      (hbound v).2.trans (mul_le_mul_of_nonneg_left hu hl0.le)
  have hlow (v : InfinitePlace K) : A/L ≤ ‖emb x v‖ :=
    (div_le_div_of_nonneg_right ha hl0.le).trans (hbound v).1
  refine ⟨x', (mem_coordinateBall hn E _ _ _).mpr ?_, hx, ?_⟩
  · intro i
    refine ((hcoord x i).trans (mul_le_mul_of_nonneg_left hnorm hd0.le)).trans ?_
    rw [← mul_assoc,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_left ..) hA.le
  intro k H b y hy
  obtain ⟨u,hprod⟩ := hy
  apply coordinateBall_mono hn E I _ (hpartner I hA hL x hlow b u y hprod)
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_right ..) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) hA.le

theorem dispersion (hn : 0 < n) (E : RationalOrder n θ ≃ₐ[ℚ] K) (M : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (I : (Ideal (𝓞 K))⁰) (A : ℝ), 0 < A →
      ∀ k H : ℕ, ∀ (b : Fin (n-k) → Fin M) (S T : Finset (Ideal (𝓞 K)))
        (f g : Ideal (𝓞 K) → ℝ),
        (∀ J ∈ S, J ≠ 0 ∧ idealClass J = ClassGroup.mk0 I ∧ A ≤ rowSize I J ∧
          rowSize I J ≤ 2*A ∧ |f J| ≤ 1) →
        (∀ D ∈ T, D ≠ 0) →
        |∑ J ∈ S, f J * ∑ D ∈ T, g D * multiplicity hn E b H (D*J)|^2 ≤
          (S.card:ℝ) *
          ∑ y ∈ insideBall hn E I A C H, ∑ z ∈ insideBall hn E I A C H,
            weight I T g y * weight I T g z * intersectionCount hn E b H I A C y z := by
  classical
  obtain ⟨C,hC,hrow⟩ := balanced_rows hn E M
  refine ⟨C,hC,?_⟩
  intro I A hA k H b S T f g hS hT
  have hchoose (J) (hJ : J ∈ S) := hrow I A hA J (hS J hJ).1
    (hS J hJ).2.1 (hS J hJ).2.2.1 (hS J hJ).2.2.2.1
  choose! r hr he hs using hchoose
  have hq (J) (hJ : J ∈ S) : quotientIdeal (paired I) (r J) = J :=
    (quotientIdeal_eq_iff ..).mpr (he J hJ).symm
  have hi : Set.InjOn r (↑S : Set (Ideal (𝓞 K))) := by
    intro J hJ L hL h
    exact (hq J hJ).symm.trans ((congrArg (quotientIdeal (paired I)) h).trans (hq L hL))
  let v := fun x => f (quotientIdeal (paired I) x)
  let p := fun (x : ↥(paired I).val) (y : ↥I.val) => meets hn E b H I x.val y
  let Y := insideBall hn E I A C H
  have hm : S.image r ⊆ outsideBall hn E I A C := by
    intro x hx
    obtain ⟨J,hJ,rfl⟩ := mem_image.mp hx
    exact hr J hJ
  have hv : ∀ x ∈ S.image r, |v x| ≤ 1 := by
    intro x hx
    obtain ⟨J,hJ,rfl⟩ := mem_image.mp hx
    rw [show v (r J) = f J by rw [show v (r J) = f (quotientIdeal (paired I) (r J)) from rfl,hq J hJ]]
    exact (hS J hJ).2.2.2.2
  have h := cauchy_subset (outsideBall hn E I A C) (S.image r) Y p v (weight I T g) hm hv
  rw [card_image_of_injOn hi] at h
  refine le_trans (le_of_eq ?_) h
  apply congrArg (fun x : ℝ => |x|^2)
  rw [sum_image hi]
  refine sum_congr rfl fun J hJ => ?_
  have hJ' := (hS J hJ).1
  rw [multiplicity_sum_lift hn E b H I hJ' (he J hJ) Y (hs J hJ k H b) T hT g]
  unfold v
  rw [hq J hJ]
  apply congrArg (f J * ·)
  rw [sum_filter,sum_filter]
  refine sum_congr rfl fun y _ => ?_
  unfold p weight
  split_ifs <;> tauto

end
end MaynardBilinear
