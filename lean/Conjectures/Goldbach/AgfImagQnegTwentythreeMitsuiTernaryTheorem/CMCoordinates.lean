import Conjectures.Goldbach.AgfImagQnegTwentythreeMitsuiTernaryTheorem.CMBoxes

-- Apache-2.0. Adapted for the ternary theorem in discriminant -23.
-- Based on gfhdhytghd, goldbach-proofs, AntCycloOddPrimePidMitsuiTernary,
-- revision 6e2fb3b128feca4ab03224dd2d7a03832891534b.

open NumberField
open scoped Classical
noncomputable section
namespace CMGold

variable {K : Type} [Field K] [NumberField K]

lemma coord_add (x y : 𝓞 K) (i : Idx K) : coord (x+y) i = coord x i + coord y i := by
  simp [coord]

lemma coord_sub (x y : 𝓞 K) (i : Idx K) : coord (x-y) i = coord x i - coord y i := by
  simp [coord]

@[simp] lemma coord_zero (i : Idx K) : coord 0 i = 0 := by simp [coord]

lemma coord_neg (x : 𝓞 K) (i : Idx K) : coord (-x) i = -coord x i := by
  simp [coord]

lemma coord_zsmul (n : ℤ) (x : 𝓞 K) (i : Idx K) : coord (n • x) i = n * coord x i := by
  exact ((RingOfIntegers.basis K).coord i).map_smul n x

lemma coord_basis (i j : Idx K) : coord (RingOfIntegers.basis K i) j = if i = j then 1 else 0 :=
  (RingOfIntegers.basis K).repr_self_apply _ _

lemma sum_coord_basis (x : 𝓞 K) : ∑ i, coord x i • RingOfIntegers.basis K i = x :=
  (RingOfIntegers.basis K).sum_repr x

lemma coord_ext {x y : 𝓞 K} (h : ∀ i, coord x i = coord y i) : x = y :=
  (RingOfIntegers.basis K).repr.injective (Finsupp.ext h)

lemma ht_nonneg (x : 𝓞 K) : 0 ≤ ht x := norm_nonneg _

@[simp] lemma ht_zero : ht (0 : 𝓞 K) = 0 := by simp [ht]

lemma ht_neg (x : 𝓞 K) : ht (-x) = ht x := by
  have he : (fun i => (coord (-x) i : ℝ)) = -(fun i => (coord x i : ℝ)) := by
    ext i
    simp [coord_neg]
  rw [ht,he,norm_neg]
  rfl

lemma ht_add_le (x y : 𝓞 K) : ht (x+y) ≤ ht x + ht y := by
  have he : (fun i => (coord (x+y) i : ℝ)) =
      (fun i => (coord x i : ℝ)) + fun i => (coord y i : ℝ) := by
    ext i
    simp [coord_add]
  unfold ht
  rw [he]
  exact norm_add_le _ _

lemma ht_sub_le (x y : 𝓞 K) : ht (x-y) ≤ ht x + ht y := by
  simpa only [sub_eq_add_neg,ht_neg] using ht_add_le x (-y)

lemma ht_zsmul (n : ℤ) (x : 𝓞 K) : ht (n • x) = |(n:ℝ)| * ht x := by
  have he : (fun i => (coord (n • x) i : ℝ)) = (n:ℝ) • (fun i => (coord x i : ℝ)) := by
    ext i
    simp only [coord_zsmul,Int.cast_mul, Pi.smul_apply, smul_eq_mul]
  unfold ht
  rw [he,norm_smul,Real.norm_eq_abs]

lemma abs_coord_le_ht (x : 𝓞 K) (i : Idx K) : |(coord x i : ℝ)| ≤ ht x := by
  rw [←Real.norm_eq_abs]
  exact norm_le_pi_norm (fun j => (coord x j : ℝ)) i

lemma ht_le_iff {x : 𝓞 K} {r : ℝ} (hr : 0 ≤ r) :
    ht x ≤ r ↔ ∀ i, |(coord x i : ℝ)| ≤ r := by
  simp only [ht,pi_norm_le_iff_of_nonneg hr,Real.norm_eq_abs]

lemma ht_basis (i : Idx K) : ht (RingOfIntegers.basis K i) = 1 := by
  apply le_antisymm
  · rw [ht_le_iff (by norm_num)]
    intro j
    rw [coord_basis]
    split <;> norm_num
  · simpa [coord_basis] using abs_coord_le_ht (RingOfIntegers.basis K i) i

lemma abs_ht_sub_le (x y : 𝓞 K) : |ht x - ht y| ≤ ht (x-y) := by
  have he : (fun i => (coord (x-y) i : ℝ)) =
      (fun i => (coord x i : ℝ)) - fun i => (coord y i : ℝ) := by
    ext i
    simp [coord_sub]
  unfold ht
  rw [he]
  exact abs_norm_sub_norm_le _ _

lemma ht_eq_zero {x : 𝓞 K} : ht x = 0 ↔ x = 0 := by
  constructor
  · intro h
    apply coord_ext
    intro i
    have hi := abs_coord_le_ht x i
    rw [h,abs_nonpos_iff] at hi
    rw [coord_zero]
    exact_mod_cast hi
  · rintro rfl
    exact ht_zero

lemma one_le_ht {x : 𝓞 K} (hx : x ≠ 0) : 1 ≤ ht x := by
  obtain ⟨i,hi⟩ : ∃ i, coord x i ≠ 0 := by
    by_contra! h
    exact hx (coord_ext (by intro i; rw [h i,coord_zero]))
  have h : (1:ℤ) ≤ |coord x i| := by have := abs_pos.mpr hi; omega
  exact le_trans (by exact_mod_cast h) (abs_coord_le_ht x i)

lemma mem_cube {x : 𝓞 K} {X : ℕ} : x ∈ cube K X ↔ ht x ≤ X := by
  let e := (RingOfIntegers.basis K).equivFun
  have he : x ∈ cube K X ↔ ∀ i, coord x i ∈ Finset.Icc (-(X:ℤ)) X := by
    rw [cube,Finset.mem_image]
    constructor
    · rintro ⟨f,hf,rfl⟩
      change ∀ i, e (e.symm f) i ∈ _
      rw [e.apply_symm_apply]
      exact Fintype.mem_piFinset.mp hf
    · intro h
      exact ⟨e x,Fintype.mem_piFinset.mpr h,e.symm_apply_apply x⟩
  rw [he,ht_le_iff (by positivity)]
  apply forall_congr'
  intro i
  rw [Finset.mem_Icc,←abs_le]
  norm_cast

lemma mem_box {x : 𝓞 K} {c : ℤ} {X : ℕ} :
    x ∈ box K c X ↔ ht (x - center K c X) ≤ X := by
  rw [box,Finset.mem_image,←mem_cube]
  constructor
  · rintro ⟨y,hy,rfl⟩
    simpa using hy
  · intro h
    exact ⟨_,h,add_sub_cancel _ _⟩

lemma card_cube (K : Type) [Field K] [NumberField K] (X : ℕ) :
    (cube K X).card = (2*X+1)^deg K := by
  rw [cube,Finset.card_image_of_injective _ (RingOfIntegers.basis K).equivFun.symm.injective,
    Fintype.card_piFinset,Finset.prod_const,Finset.card_univ,Int.card_Icc]
  have h : ((X:ℤ) + 1 - -(X:ℤ)).toNat = 2*X+1 := by omega
  rw [h]

lemma card_box (K : Type) [Field K] [NumberField K] (c : ℤ) (X : ℕ) :
    (box K c X).card = (2*X+1)^deg K := by
  rw [box,Finset.card_image_of_injective _ (fun _ _ h => add_left_cancel h),card_cube]

lemma ht_center (K : Type) [Field K] [NumberField K] (c : ℤ) (X : ℕ) :
    ht (center K c X) = |(c:ℝ)| * X * ht (1:𝓞 K) := by
  have h : center K c X = (c * (X:ℤ)) • (1:𝓞 K) := by simp [center,zsmul_eq_mul]
  rw [h,ht_zsmul,Int.cast_mul,Int.cast_natCast,abs_mul,abs_of_nonneg (Nat.cast_nonneg X : (0:ℝ) ≤ X)]

lemma ht_le_of_mem_box {x : 𝓞 K} {c : ℤ} {X : ℕ} (hx : x ∈ box K c X) :
    ht x ≤ (1 + |(c:ℝ)| * ht (1:𝓞 K)) * X := by
  have h := ht_add_le (x - center K c X) (center K c X)
  rw [sub_add_cancel,ht_center] at h
  linarith only [h,mem_box.mp hx]

lemma bump_nonneg (c : ℤ) (X : ℕ) (x : 𝓞 K) : 0 ≤ bump c X x := le_max_left _ _

lemma bump_le_one (c : ℤ) (X : ℕ) (x : 𝓞 K) : bump c X x ≤ 1 := by
  unfold bump
  exact max_le zero_le_one (sub_le_self _ (div_nonneg (ht_nonneg _) (Nat.cast_nonneg _)))

lemma bump_lipschitz (c : ℤ) (X : ℕ) (x y : 𝓞 K) :
    |bump c X x - bump c X y| ≤ ht (x-y) / X := by
  unfold bump
  rw [max_comm 0,max_comm 0]
  apply (abs_max_sub_max_le_abs _ _ 0).trans
  rw [sub_sub_sub_cancel_left,abs_sub_comm,←sub_div,abs_div,
    abs_of_nonneg (Nat.cast_nonneg X : (0:ℝ) ≤ X)]
  have h := abs_ht_sub_le (x-center K c X) (y-center K c X)
  rw [sub_sub_sub_cancel_right] at h
  exact div_le_div_of_nonneg_right h (Nat.cast_nonneg _)

lemma bump_eq_zero_of_notMem_box {x : 𝓞 K} {c : ℤ} {X : ℕ}
    (hX : 0 < X) (hx : x ∉ box K c X) : bump c X x = 0 := by
  rw [mem_box] at hx
  exact max_eq_left (sub_nonpos.mpr ((one_le_div (Nat.cast_pos.mpr hX)).mpr (not_le.mp hx).le))

end CMGold
end
