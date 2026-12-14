import Conjectures.Goldbach.Maynard2020IncompleteNormFormsRadical22over7.NiceKernelBasis
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsAsymptotic4k.LargePrimeSlice
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsRadical22over7.ArchDoubleCount

/- Adapted for the range 3*k < n from Conjectures.Goldbach.Maynard2020IncompleteNormFormsAsymptotic4k.ArchDirectionSum (goldbach-proofs, commit 2089407, Apache-2.0). -/

namespace MaynardManyDirections

open Module Finset MaynardReducedKernel MaynardReducedBasis MaynardNiceKernel MaynardMinorModel
open MaynardLattice MaynardSplitRows MaynardTypeIIPencil MaynardArchParameters
open MaynardGridZeros MvPolynomial
open scoped Classical

noncomputable section

variable {n k m θ : ℕ} {U : Matrix (Fin k) (Fin n) ℤ}

private def block (hkn : k ≤ n) (θ : ℕ) (j : Cols k n) : (Fin n → ℤ) →ₗ[ℤ] RowBlock k ℤ where
  toFun x := Matrix.of fun i s => rawMatrix n (θ:ℤ) (coefficients x) (i.castLE hkn).rev (j s)
  map_add' x y := by
    ext i s
    simp only [rawMatrix,coefficients,Matrix.of_apply,Matrix.add_apply]
    split_ifs <;> simp [mul_add]
  map_smul' t x := by
    ext i s
    simp only [rawMatrix,coefficients,Matrix.of_apply,Matrix.smul_apply]
    split_ifs <;> simp [mul_left_comm]

private def affineMatrix (A B : RowBlock k ℤ) (V : Fin k → RowBlock k ℤ) :
    Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) (MvPolynomial (Fin k) ℤ) :=
  stack (fun i j => C (A i j)) (fun i j => C (B i j) + ∑ u, X u * C (V u i j))

private theorem affine_degree (A B : RowBlock k ℤ) (V : Fin k → RowBlock k ℤ) :
    (affineMatrix A B V).det.totalDegree ≤ k := by
  let M := affineMatrix A B V
  have htop (i : Fin k) (j) : (M (.inl i) j).totalDegree = 0 := totalDegree_C _
  have hbot (i : Fin k) (j) : (M (.inr i) j).totalDegree ≤ 1 := by
    change (C (B i j) + ∑ u, X u * C (V u i j)).totalDegree ≤ 1
    apply (totalDegree_add ..).trans
    refine max_le (by rw [totalDegree_C]; exact Nat.zero_le _) (totalDegree_finsetSum_le (fun u _ => ?_))
    exact (totalDegree_mul ..).trans (by rw [totalDegree_X,totalDegree_C,Nat.add_zero])
  rw [← Matrix.det_transpose,Matrix.det_apply]
  apply totalDegree_finsetSum_le
  intro π _
  rw [Units.smul_def]
  apply (totalDegree_smul_le ..).trans
  apply (totalDegree_finsetProd ..).trans
  rw [Fintype.sum_sum_type]
  change (∑ i : Fin k, (M (.inl i) (π (.inl i))).totalDegree) +
    (∑ i : Fin k, (M (.inr i) (π (.inr i))).totalDegree) ≤ _
  simp only [htop,sum_const_zero,zero_add]
  exact (sum_le_sum (fun i _ => hbot i (π (.inr i)))).trans_eq (by simp)

private theorem affine_eval (A B : RowBlock k ℤ) (V : Fin k → RowBlock k ℤ) (t : Fin k → ℤ) :
    eval t (affineMatrix A B V).det = (stack A (B + ∑ i, t i • V i)).det := by
  rw [RingHom.map_det]
  apply congrArg Matrix.det
  ext r j
  cases r <;>
    simp [affineMatrix,stack,Matrix.sum_apply]

def shift (hm : k < m) (b : Basis (Fin m) ℤ U.mulVecLin.ker) (t : Fin k → ℤ) :
    U.mulVecLin.ker := ∑ i : Fin k, t i • b (i.castLE hm.le)

def candidate (hm : k < m) (b : Basis (Fin m) ℤ U.mulVecLin.ker) (t : Fin k → ℤ) :
    Fin n → ℤ := (b ⟨k,hm⟩ + shift hm b t).val

private def digitMinor (hk : 1 ≤ k) (hkn : k ≤ n) (θ : ℕ) (hm : k < m)
    (b : Basis (Fin m) ℤ U.mulVecLin.ker) (j : Cols k n) : MvPolynomial (Fin k) ℤ :=
  let F := block hkn θ j
  (affineMatrix (F (b ⟨0,by omega⟩).val) (F (b ⟨k,hm⟩).val)
    (fun i => F (b (i.castLE hm.le)).val)).det

private theorem digitMinor_eval (hk : 1 ≤ k) (hkn : k ≤ n) (θ : ℕ) (hm : k < m)
    (b : Basis (Fin m) ℤ U.mulVecLin.ker) (j : Cols k n) (t : Fin k → ℤ) :
    eval t (digitMinor hk hkn θ hm b j) =
      ((pairRows hkn θ ((b ⟨0,by omega⟩).val,candidate hm b t)).submatrix id j).det := by
  have hstack (x y : Fin n → ℤ) : (pairRows hkn θ (x,y)).submatrix id j =
      stack (block hkn θ j x) (block hkn θ j y) := by
    ext r l
    cases r <;> rfl
  rw [digitMinor,affine_eval,hstack]
  simp only [candidate,shift,Submodule.coe_add,Submodule.coe_sum,Submodule.coe_smul_of_tower,
    map_add,map_sum,map_zsmul]

private theorem digitMinor_nonzero (hk : 1 ≤ k) (hn : 3*k ≤ n)
    (hθ : ∃ p : ℕ, p.Prime ∧ p ∣ θ ∧ ¬p^2 ∣ θ) (hm : k < m)
    (b : Basis (Fin m) ℤ U.mulVecLin.ker) :
    ∃ j : Cols k n, digitMinor hk (by omega : k ≤ n) θ hm b j ≠ 0 := by
  let v := (kernelColumns U b).col ∘ Fin.castLE (show k+1 ≤ m by omega)
  have hv : LinearIndependent ℤ v :=
    (independent_kernelColumns U b).comp _ (Fin.castLE_injective _)
  have hx : (b ⟨0,by omega⟩).val ≠ 0 := fun h => b.ne_zero _ (Subtype.ext h)
  obtain ⟨t,j,_,ht⟩ := nondegenerate_direction hk hn hθ _ hx v hv
  refine ⟨j,fun h => ht ?_⟩
  have he := digitMinor_eval hk (by omega : k ≤ n) θ hm b j t
  rw [h,map_zero] at he
  simp only [candidate,shift,Submodule.coe_add,Submodule.coe_sum,Submodule.coe_smul_of_tower] at he
  exact he.symm


def coefficientsAt (k : ℕ) (r : ℝ) : Finset ℤ :=
  Icc 0 (((2*k+2)*⌊r⌋₊:ℕ):ℤ)

theorem coefficientsAt_card (k : ℕ) (r : ℝ) :
    (coefficientsAt k r).card = (2*k+2)*⌊r⌋₊+1 := by
  rw [coefficientsAt,Int.card_Icc]
  omega

private theorem coeff_size (hk : 1 ≤ k) {r : ℝ} (hr : 1 ≤ r) :
    2*k ≤ (coefficientsAt k r).card ∧ 2*r ≤ ((coefficientsAt k r).card:ℝ) := by
  have hpos := Nat.floor_pos.mpr hr
  rw [coefficientsAt_card]
  constructor
  · have h := Nat.le_mul_of_pos_right (2*k+2) hpos
    omega
  · have hfour : 4*⌊r⌋₊ ≤ (2*k+2)*⌊r⌋₊ := Nat.mul_le_mul_right _ (by omega)
    have hnat : 2*(⌊r⌋₊+1) ≤ (2*k+2)*⌊r⌋₊+1 := by omega
    apply le_trans _ (Nat.cast_le (α:=ℝ) |>.mpr hnat)
    push_cast
    exact mul_le_mul_of_nonneg_left (Nat.lt_floor_add_one r).le (by norm_num)

private theorem coeff_bound (k : ℕ) {r : ℝ} (hr : 1 ≤ r)
    {t : ℤ} (ht : t ∈ coefficientsAt k r) : |(t:ℝ)| ≤ (2*(k:ℝ)+2)*r := by
  obtain ⟨h0,hU⟩ := mem_Icc.mp ht
  have hu : |t| ≤ (((2*k+2)*⌊r⌋₊:ℕ):ℤ) := (abs_of_nonneg h0).le.trans hU
  have hu' : |(t:ℝ)| ≤ (2*(k:ℝ)+2)*(⌊r⌋₊:ℝ) := by exact_mod_cast hu
  exact hu'.trans (mul_le_mul_of_nonneg_left (Nat.floor_le (zero_le_one.trans hr)) (by positivity))

def grid (hm : k < m) (b : Basis (Fin m) ℤ U.mulVecLin.ker) (i : Fin k) : Finset ℤ :=
  coefficientsAt k (basisLength b ⟨k,hm⟩ / basisLength b (i.castLE hm.le))

private theorem grid_ratio (hm : k < m) {b : Basis (Fin m) ℤ U.mulVecLin.ker}
    (hb : IsReduced b) (i : Fin k) :
    1 ≤ basisLength b ⟨k,hm⟩ / basisLength b (i.castLE hm.le) :=
  (one_le_div (basisLength_pos ..)).mpr (hb.sorted i.isLt.le)

private theorem prefix_prod (hm : k < m) (z : Fin m → ℝ) :
    (∏ i : Fin k, z (i.castLE hm.le)) = ∏ i ∈ Iio (⟨k,hm⟩:Fin m), z i := by
  apply prod_bij (fun i _ => i.castLE hm.le)
  · intro i _
    exact mem_Iio.mpr i.isLt
  · exact fun _ _ _ _ h => Fin.castLE_injective _ h
  · intro j hj
    have h : j.val < k := Fin.lt_def.mp (mem_Iio.mp hj)
    exact ⟨⟨j.val,h⟩,mem_univ _,rfl⟩
  · intro i _
    rfl

private theorem grid_good_half (hk : 1 ≤ k) (D : Fin k → Finset ℤ)
    (hmin : ∀ i, 2*k ≤ (D i).card) (F : MvPolynomial (Fin k) ℤ)
    (hF : F ≠ 0) (hd : F.totalDegree ≤ k) :
    (Fintype.piFinset D).card ≤ 2*((Fintype.piFinset D).filter fun t => eval t F ≠ 0).card := by
  let G := Fintype.piFinset D
  let Z := G.filter (fun t => eval t F = 0)
  let A := G.filter (fun t => eval t F ≠ 0)
  have hzer := grid_zero_count F hF D (L:=2*k) (by omega) hmin
  rw [←Fintype.card_piFinset] at hzer
  have hz : 2*Z.card ≤ G.card := by
    apply Nat.le_of_mul_le_mul_left _ hk
    rw [show k*(2*Z.card)= Z.card*(2*k) by ring]
    have hh := hzer.trans (Nat.mul_le_mul_right _ hd)
    convert! hh using 1
    · congr 2
      ext t
      simp only [Z,G,mem_filter,Fintype.mem_piFinset]
  have he : Z.card + A.card = G.card :=
    card_filter_add_card_filter_not (s:=G) (fun t => eval t F = 0)
  change G.card ≤ 2*A.card
  omega

theorem grid_good_lower (hk : 1 ≤ k) (hm : k < m) {b : Basis (Fin m) ℤ U.mulVecLin.ker}
    (hb : IsReduced b) (F : MvPolynomial (Fin k) ℤ) (hF : F ≠ 0) (hd : F.totalDegree ≤ k) :
    basisLength b ⟨k,hm⟩ ^ k / (∏ i ∈ Iio (⟨k,hm⟩:Fin m), basisLength b i) ≤
      (((Fintype.piFinset (grid hm b)).filter fun t => eval t F ≠ 0).card:ℝ) := by
  let G := Fintype.piFinset (grid hm b)
  let A := G.filter (fun t => eval t F ≠ 0)
  let Y := basisLength b ⟨k,hm⟩
  have hg : G.card ≤ 2*A.card := grid_good_half hk (grid hm b)
    (fun i => (coeff_size hk (grid_ratio hm hb i)).1) F hF hd
  have hp : 0 < Y := basisLength_pos b _
  have hratio : 2 * (Y^k / ∏ i ∈ Iio (⟨k,hm⟩:Fin m), basisLength b i) ≤ (G.card:ℝ) := by
    rw [←prefix_prod hm, show G = _ from rfl,Fintype.card_piFinset,Nat.cast_prod]
    calc
      _ ≤ (2:ℝ)^k * (Y^k / ∏ i : Fin k, basisLength b (i.castLE hm.le)) :=
        mul_le_mul_of_nonneg_right (le_self_pow₀ (by norm_num) (Nat.ne_of_gt hk))
          (div_nonneg (pow_nonneg hp.le _) (prod_nonneg fun _ _ => (basisLength_pos ..).le))
      _ = ∏ i : Fin k, 2*(Y / basisLength b (i.castLE hm.le)) := by
        rw [prod_mul_distrib,prod_div_distrib,prod_const,prod_const,card_univ,Fintype.card_fin]
      _ ≤ _ := prod_le_prod₀ (fun i _ => mul_nonneg (by norm_num)
        (div_nonneg hp.le (basisLength_pos ..).le)) (fun i _ => (coeff_size hk (grid_ratio hm hb i)).2)
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ)<2)
  exact hratio.trans (by exact_mod_cast hg : (G.card:ℝ) ≤ 2*(A.card:ℝ))


private theorem shift_coord (hm : k < m) (b : Basis (Fin m) ℤ U.mulVecLin.ker) (t : Fin k → ℤ)
    (i : Fin k) :
    b.coord (i.castLE hm.le) (shift hm b t) = t i := by
  rw [shift,map_sum,sum_eq_single i]
  · rw [map_zsmul,Basis.coord_apply,Basis.repr_self,Finsupp.single_eq_same,smul_eq_mul,mul_one]
  · intro j _ hj
    have hne := (Fin.castLE_injective hm.le).ne hj
    rw [map_zsmul,Basis.coord_apply,Basis.repr_self,Finsupp.single_apply,ite_eq_right hne,smul_zero]
  · exact fun h => (h (mem_univ _)).elim

private theorem shift_last (hm : k < m) (b : Basis (Fin m) ℤ U.mulVecLin.ker) (t : Fin k → ℤ) :
    b.coord ⟨k,hm⟩ (shift hm b t) = 0 := by
  rw [shift,map_sum]
  apply sum_eq_zero
  intro i _
  have hne : i.castLE hm.le ≠ ⟨k,hm⟩ := fun h => i.isLt.ne (congrArg Fin.val h)
  rw [map_zsmul,Basis.coord_apply,Basis.repr_self,Finsupp.single_apply,ite_eq_right hne,smul_zero]

theorem candidate_injective (hm : k < m) (b : Basis (Fin m) ℤ U.mulVecLin.ker) :
    Function.Injective (candidate hm b) := by
  intro s t he
  have he' : shift hm b s = shift hm b t := by
    exact add_left_cancel (show b ⟨k,hm⟩ + shift hm b s = b ⟨k,hm⟩ + shift hm b t from Subtype.ext he)
  funext i
  rw [←shift_coord hm b s i,he',shift_coord]

def shiftConstant (k : ℕ) : ℝ := (k:ℝ)*(2*k+2)

def lengthConstant (k : ℕ) : ℝ := 1 + shiftConstant k

def directionConstant (m k : ℕ) : ℝ :=
  reductionConstant m * (1 + shiftConstant k * reductionConstant m)

theorem directionConstant_ge_one (m k : ℕ) : 1 ≤ directionConstant m k := by
  have h := reductionConstant_ge_one m
  exact one_le_mul_of_one_le_of_one_le h (le_add_of_nonneg_right (by unfold shiftConstant; positivity))

theorem lengthConstant_ge_one (k : ℕ) : 1 ≤ lengthConstant k :=
  le_add_of_nonneg_right (by unfold shiftConstant; positivity)

private theorem shift_size (hm : k < m) {b : Basis (Fin m) ℤ U.mulVecLin.ker} (hb : IsReduced b)
    (t : Fin k → ℤ) (ht : t ∈ Fintype.piFinset (grid hm b)) :
    ‖euclidean (shift hm b t).val‖ ≤ shiftConstant k * basisLength b ⟨k,hm⟩ := by
  simp only [shift,Submodule.coe_sum,Submodule.coe_smul_of_tower,map_sum,map_zsmul]
  apply (norm_sum_le ..).trans
  calc
    _ ≤ ∑ _i : Fin k, (2*(k:ℝ)+2) * basisLength b ⟨k,hm⟩ := by
      apply sum_le_sum
      intro i _
      rw [norm_zsmul ℝ,Real.norm_eq_abs]
      have hi := coeff_bound k (grid_ratio hm hb i) (Fintype.mem_piFinset.mp ht i)
      apply (mul_le_mul_of_nonneg_right hi (basisLength_pos b (i.castLE hm.le)).le).trans_eq
      rw [mul_assoc,div_mul_cancel₀ _ (basisLength_pos b (i.castLE hm.le)).ne']
    _ = _ := by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,shiftConstant,mul_assoc]

theorem candidate_bounds (hm : k < m) {b : Basis (Fin m) ℤ U.mulVecLin.ker} (hb : IsReduced b)
    (t : Fin k → ℤ) (ht : t ∈ Fintype.piFinset (grid hm b)) :
    candidate hm b t ∈ points U (lengthConstant k * basisLength b ⟨k,hm⟩) ∧
      basisLength b ⟨k,hm⟩ ≤ reductionConstant m * ‖euclidean (candidate hm b t)‖ := by
  let r : Fin m := ⟨k,hm⟩
  let y := b r + shift hm b t
  have hsize : ‖euclidean y.val‖ ≤ lengthConstant k * basisLength b r := by
    rw [show y = b r + shift hm b t from rfl,Submodule.coe_add,map_add,lengthConstant,add_mul,one_mul]
    exact (norm_add_le ..).trans (add_le_add le_rfl (shift_size hm hb t ht))
  have hlast : b.repr y r = 1 := by
    rw [← Basis.coord_apply,show y = b r + shift hm b t from rfl,map_add,
      show b.coord r (shift hm b t) = 0 from shift_last hm b t,add_zero,
      Basis.coord_apply,Basis.repr_self,Finsupp.single_eq_same]
  refine ⟨mem_points.mpr ⟨y.property,hsize⟩,?_⟩
  have h := hb.coordinate y r
  rw [hlast,Int.cast_one,abs_one,one_mul] at h
  exact h

private theorem coordinates_change (hm : k < m) {b : Basis (Fin m) ℤ U.mulVecLin.ker}
    (hb : IsReduced b) (t : Fin k → ℤ) (ht : t ∈ Fintype.piFinset (grid hm b)) :
    ∃ c : Basis (Fin m) ℤ U.mulVecLin.ker, (∀ i : Fin m, i.val ≠ k → c i = b i) ∧
      (c ⟨k,hm⟩).val = candidate hm b t ∧ ∀ x : U.mulVecLin.ker, ∀ i,
        |((c.repr x i:ℤ):ℝ)| * basisLength b i ≤ directionConstant m k * ‖euclidean x.val‖ := by
  let r : Fin m := ⟨k,hm⟩
  let w := shift hm b t
  have hw : b.coord r w = 0 := shift_last hm b t
  have hw' : ‖euclidean w.val‖ ≤ shiftConstant k * basisLength b r := shift_size hm hb t ht
  let e := LinearEquiv.transvection hw
  let c := b.map e
  have he (i : Fin m) : c i = b i + b.coord r (b i) • w :=
    (Basis.map_apply b e i).trans (LinearEquiv.transvection.apply hw (b i))
  refine ⟨c,fun i hi => ?_,?_,fun x i => ?_⟩
  · have hne : i ≠ r := fun h => hi (congrArg Fin.val h)
    rw [he,Basis.coord_apply,Basis.repr_self,Finsupp.single_apply,ite_eq_right hne,zero_smul,add_zero]
  · change (c r).val = (b r+w).val
    rw [he,Basis.coord_apply,Basis.repr_self,Finsupp.single_eq_same,one_smul]
  · have hD := zero_le_one.trans (reductionConstant_ge_one m)
    have hscale : 0 ≤ shiftConstant k := by unfold shiftConstant; positivity
    have hnorm : ‖euclidean (e.symm x).val‖ ≤
        (1 + shiftConstant k * reductionConstant m) * ‖euclidean x.val‖ := by
      have hpre : e.symm x = x + b.coord r x • (-w) := rfl
      rw [hpre,Submodule.coe_add,Submodule.coe_smul_of_tower,Submodule.coe_neg,map_add,map_zsmul,map_neg]
      apply (norm_add_le ..).trans
      rw [norm_zsmul ℝ,Real.norm_eq_abs,norm_neg,Basis.coord_apply,add_mul,one_mul]
      apply add_le_add le_rfl
      apply (mul_le_mul_of_nonneg_left hw' (abs_nonneg _)).trans
      rw [mul_left_comm,mul_assoc]
      exact mul_le_mul_of_nonneg_left (hb.coordinate x r) hscale
    change |((b.repr (e.symm x) i:ℤ):ℝ)| * basisLength b i ≤ _
    rw [directionConstant,mul_assoc]
    exact (hb.coordinate (e.symm x) i).trans (mul_le_mul_of_nonneg_left hnorm hD)


structure DirectionAt (hk : 1 ≤ k) (hkn : k ≤ n) (θ : ℕ) (hm : k < m)
    (b : Basis (Fin m) ℤ U.mulVecLin.ker) (j : Cols k n) (y : Fin n → ℤ) : Prop where
  realization : ∃ t ∈ Fintype.piFinset (grid hm b), candidate hm b t = y
  point : y ∈ points U (lengthConstant k * basisLength b ⟨k,hm⟩)
  lower : basisLength b ⟨k,hm⟩ ≤ reductionConstant m * ‖euclidean y‖
  nonzero : y ≠ 0
  minor : ((pairRows hkn θ ((b ⟨0,by omega⟩).val,y)).submatrix id j).det ≠ 0
  basis : ∃ c : Basis (Fin m) ℤ U.mulVecLin.ker,
    c ⟨0,by omega⟩ = b ⟨0,by omega⟩ ∧ (c ⟨k,hm⟩).val = y ∧
    directionMinor hkn θ (kernelColumns U c).col ⟨0,by omega⟩ ⟨k,hm⟩ j =
      ((pairRows hkn θ ((b ⟨0,by omega⟩).val,y)).submatrix id j).det ∧
    ∀ x : U.mulVecLin.ker, ∀ i, |((c.repr x i:ℤ):ℝ)| * basisLength b i ≤
      directionConstant m k * ‖euclidean x.val‖

theorem many_directions (hk : 1 ≤ k) (hn : 3*k ≤ n)
    (hθ : ∃ p : ℕ, p.Prime ∧ p ∣ θ ∧ ¬p^2 ∣ θ) (hm : k < m)
    {b : Basis (Fin m) ℤ U.mulVecLin.ker} (hb : IsReduced b) :
    ∃ (j : Cols k n) (Y : Finset (Fin n → ℤ)),
      basisLength b ⟨k,hm⟩ ^ k / (∏ i ∈ Iio (⟨k,hm⟩:Fin m), basisLength b i) ≤ (Y.card:ℝ) ∧
      ∀ y ∈ Y, DirectionAt hk (by omega : k ≤ n) θ hm b j y := by
  let hkn : k ≤ n := by omega
  obtain ⟨j,hj⟩ := digitMinor_nonzero hk hn hθ hm b
  let F := digitMinor hk hkn θ hm b j
  let G := (Fintype.piFinset (grid hm b)).filter (fun t => eval t F ≠ 0)
  let Y := G.image (candidate hm b)
  have hd : F.totalDegree ≤ k := affine_degree _ _ _
  refine ⟨j,Y,?_,?_⟩
  · rw [show Y = G.image (candidate hm b) from rfl,card_image_of_injective _ (candidate_injective hm b)]
    exact grid_good_lower hk hm hb F hj hd
  · intro y hy
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hy
    obtain ⟨hg,hne⟩ := mem_filter.mp ht
    have hbounds := candidate_bounds hm hb t hg
    have h0 : candidate hm b t ≠ 0 := by
      intro hz
      have h := hbounds.2
      rw [hz,map_zero,norm_zero,mul_zero] at h
      exact (basisLength_pos b _).not_ge h
    have hminor : ((pairRows hkn θ ((b ⟨0,by omega⟩).val,candidate hm b t)).submatrix id j).det ≠ 0 := by
      rw [←digitMinor_eval hk hkn θ hm b j t]
      exact hne
    refine ⟨⟨t,hg,rfl⟩,hbounds.1,hbounds.2,h0,hminor,?_⟩
    obtain ⟨c,hfix,hnew,hcoord⟩ := coordinates_change hm hb t hg
    let i : Fin m := ⟨0,by omega⟩
    have hi : c i = b i := hfix i (show 0 ≠ k by omega)
    refine ⟨c,hi,hnew,?_,hcoord⟩
    change ((pairRows hkn θ ((c i).val,(c ⟨k,hm⟩).val)).submatrix id j).det = _
    rw [hi,hnew]

end
end MaynardManyDirections

namespace MaynardArchScales

open Module Finset Filter MaynardReducedKernel MaynardReducedBasis MaynardLattice
open MaynardArchDoubleCount MaynardDoubleKernel MaynardManyDirections
open scoped Classical

noncomputable section

variable {n k m θ : ℕ} {B C : ℝ}

def scaleDelta (n k : ℕ) : ℝ :=
  ((n-3*k:ℕ):ℝ) / (2*((n-2*k:ℕ):ℝ))

theorem scaleDelta_bounds (hk : 1 ≤ k) (hn : 3*k < n) :
    0 < scaleDelta n k ∧ scaleDelta n k < 1/2 := by
  unfold scaleDelta
  have hp : (0:ℝ) < ((n-3*k:ℕ):ℝ) := by exact_mod_cast (show 0 < n-3*k by omega)
  have hlt : ((n-3*k:ℕ):ℝ) < ((n-2*k:ℕ):ℝ) := by
    exact_mod_cast (show n-3*k < n-2*k by omega)
  have hq := hp.trans hlt
  refine ⟨by positivity, (div_lt_iff₀ (by positivity)).mpr ?_⟩
  linarith

theorem scale_exponent (hk : 1 ≤ k) (hn : 3*k < n) :
    (k:ℝ)/((n-2*k:ℕ):ℝ) = 1 - 2*scaleDelta n k := by
  have hq : (0:ℝ) < ((n-2*k:ℕ):ℝ) := by exact_mod_cast (show 0 < n-2*k by omega)
  have h : (k:ℝ)+((n-3*k:ℕ):ℝ) = ((n-2*k:ℕ):ℝ) :=
    by exact_mod_cast (show k+(n-3*k) = n-2*k by omega)
  unfold scaleDelta
  field_simp
  linarith

def latticeConstant (n k θ : ℕ) : ℝ :=
  reductionConstant (n-k) * ((n:ℝ)*max 1 |(θ:ℝ)|)^k

def scaleConstant (n k θ : ℕ) : ℝ :=
  max 1 (2 * latticeConstant n k θ * (shortestFactor n θ)^(((n-2*k:ℕ):ℝ)⁻¹))

def dyadicConstant (n k θ : ℕ) : ℝ :=
  4 * lengthConstant k * scaleConstant n k θ

theorem latticeConstant_ge_one (hn : 0 < n) (k θ : ℕ) : 1 ≤ latticeConstant n k θ := by
  apply one_le_mul_of_one_le_of_one_le (reductionConstant_ge_one _)
  apply one_le_pow₀
  exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast hn) (le_max_left ..)

theorem scaleConstant_ge_one (n k θ : ℕ) : 1 ≤ scaleConstant n k θ := le_max_left ..

theorem dyadicConstant_ge_one (n k θ : ℕ) : 1 ≤ dyadicConstant n k θ :=
  one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num) (lengthConstant_ge_one k)) (scaleConstant_ge_one ..)

theorem scaleConstant_le_dyadic (n k θ : ℕ) : scaleConstant n k θ ≤ dyadicConstant n k θ :=
  le_mul_of_one_le_left (zero_le_one.trans (scaleConstant_ge_one ..))
    (one_le_mul_of_one_le_of_one_le (by norm_num) (lengthConstant_ge_one k))

theorem kernel_covolume_eq (A : Matrix (Fin k) (Fin n) ℤ) (hkn : k ≤ n)
    (b c : Basis (Fin (n-k)) ℤ A.mulVecLin.ker) :
    kernelCovolume A b = kernelCovolume A c := by
  let e : Fin (n-k) ⊕ Fin k ≃ Fin n := finSumFinEquiv.trans (finCongr (Nat.sub_add_cancel hkn))
  have hker := finrank_eq_card_basis b
  rw [Fintype.card_fin] at hker
  have hr := A.mulVecLin.finrank_range_add_finrank_ker
  rw [hker,Module.finrank_pi,Fintype.card_fin] at hr
  let d := finBasisOfFinrankEq ℤ A.mulVecLin.range (by omega : finrank ℤ A.mulVecLin.range = k)
  let D : Matrix (Fin k) (Fin k) ℤ := fun i j => (d j).val i
  have hD : D.det ≠ 0 := (kernel_gram_exact e A b d).1
  have hD' : |(D.det:ℝ)| ≠ 0 := abs_ne_zero.mpr (by exact_mod_cast hD)
  exact mul_right_cancel₀ hD' ((kernelCovolume_factor e A b d).symm.trans
    (kernelCovolume_factor e A c d))

private theorem monotone_product (z : Fin m → ℝ) (hz : ∀ i, 0 < z i) (h : Monotone z)
    (i j : Fin m) (hi : i.val=0) :
    z i ^ j.val * z j ^ (m-j.val) ≤ ∏ l, z l := by
  let S := Iio j
  have hs : S.card = j.val := Fin.card_Iio j
  have hc : Sᶜ.card = m-j.val := by rw [card_compl,hs,Fintype.card_fin]
  have hl : z i ^ j.val ≤ ∏ l ∈ S, z l := by
    rw [←hs,←prod_const]
    exact prod_le_prod₀ (fun _ _ => (hz i).le) (fun l _ => h (Fin.le_def.mpr (by omega)))
  have hu : z j ^ (m-j.val) ≤ ∏ l ∈ Sᶜ, z l := by
    rw [←hc,←prod_const]
    apply prod_le_prod₀ (fun _ _ => (hz j).le)
    intro l hL
    exact h (le_of_not_gt (fun hlt => mem_compl.mp hL (mem_Iio.mpr hlt)))
  rw [←prod_mul_prod_compl S z]
  exact mul_le_mul hl hu (pow_nonneg (hz j).le _) (prod_nonneg fun _ _ => (hz _).le)

variable {v : Vec n}

theorem lengths_product (hk : 1 ≤ k) (hn : 3*k < n)
    (hθ : ∃ p : ℕ, p.Prime ∧ p ∣ θ ∧ ¬p^2 ∣ θ) (hv : v ≠ 0)
    {b : Basis (Fin (n-k)) ℤ (tailRows (by omega : k ≤ n) (θ:ℤ) v).mulVecLin.ker}
    (hb : IsReduced b) :
    basisLength b ⟨0,by omega⟩ ^ k * basisLength b ⟨k,by omega⟩ ^ (n-2*k) ≤
      latticeConstant n k θ * ‖euclidean v‖^k := by
  let hn0 : 0 < n := by omega
  let hkn : k ≤ n := by omega
  let A := tailRows hkn (θ:ℤ) v
  have hcov : kernelCovolume A b ≤ (((n:ℝ)*max 1 |(θ:ℝ)|)*‖euclidean v‖)^k := by
    rw [kernel_covolume_eq A hkn b (kernelBasisForRows hn0 hkn hθ hv)]
    exact maynard_kernel_covolume_euclidean hn0 hkn hθ hv
  let i : Fin (n-k) := ⟨0,by omega⟩
  let j : Fin (n-k) := ⟨k,by omega⟩
  have h := monotone_product (basisLength b) (basisLength_pos b) hb.sorted i j rfl
  rw [show n-k-j.val = n-2*k by unfold j; simp; omega] at h
  apply (h.trans hb.product_le).trans
  rw [latticeConstant,mul_assoc,←mul_pow]
  exact mul_le_mul_of_nonneg_left hcov (zero_le_one.trans (reductionConstant_ge_one _))

theorem lengths_linear (hk : 1 ≤ k) (hn : 3*k < n)
    (hθ : ∃ p : ℕ, p.Prime ∧ p ∣ θ ∧ ¬p^2 ∣ θ) (hv : v ≠ 0)
    {b : Basis (Fin (n-k)) ℤ (tailRows (by omega : k ≤ n) (θ:ℤ) v).mulVecLin.ker}
    (hb : IsReduced b) :
    basisLength b ⟨0,by omega⟩ * basisLength b ⟨k,by omega⟩ ≤
      latticeConstant n k θ * ‖euclidean v‖ := by
  have hL := latticeConstant_ge_one (by omega : 0<n) k θ
  have hL0 := zero_le_one.trans hL
  apply le_of_pow_le_pow_left₀ (Nat.ne_of_gt hk) (by positivity)
  rw [mul_pow,mul_pow]
  have h := lengths_product hk hn hθ hv hb
  apply le_trans _ (h.trans (mul_le_mul_of_nonneg_right
    (le_self_pow₀ hL (Nat.ne_of_gt hk)) (pow_nonneg (norm_nonneg _) _)))
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (basisLength_ge_one b _) (by omega))
    (pow_nonneg (basisLength_pos b _).le _)


theorem vmax_eq (hk : 1 ≤ k) (hn : 3*k < n) (θ : ℕ) (hB : 0 ≤ B) (hC : 0 ≤ C) :
    vmax n k θ B C = (shortestFactor n θ)^(((n-2*k:ℕ):ℝ)⁻¹) *
      (B*C)^(1-2*scaleDelta n k) := by
  rw [vmax, Real.mul_rpow (shortestFactor_pos (by omega : 0<n) θ).le
    (pow_nonneg (mul_nonneg hB hC) k),←Real.rpow_natCast_mul (mul_nonneg hB hC),
    ←div_eq_mul_inv,scale_exponent hk hn]

theorem scale_bound (hk : 1 ≤ k) (hn : 3*k < n)
    (hθ : ∃ p : ℕ, p.Prime ∧ p ∣ θ ∧ ¬p^2 ∣ θ) (hv : v ≠ 0)
    {b : Basis (Fin (n-k)) ℤ (tailRows (by omega : k ≤ n) (θ:ℤ) v).mulVecLin.ker}
    (hb : IsReduced b) (hB : 0 ≤ B) (hC : 0 ≤ C) (hvB : ‖euclidean v‖ ≤ 2 * vmax n k θ B C) :
    let Z := basisLength b ⟨0,by omega⟩
    let Y := basisLength b ⟨k,by omega⟩
    Z ≤ Y ∧ Z^2 ≤ Z*Y ∧ Z*Y ≤ scaleConstant n k θ * (B*C)^(1-2*scaleDelta n k) := by
  intro Z Y
  have hZY : Z ≤ Y := hb.sorted (Fin.le_def.mpr (Nat.zero_le _))
  have hZ : 0 < Z := basisLength_pos b _
  refine ⟨hZY,by rw [sq]; exact mul_le_mul_of_nonneg_left hZY hZ.le,?_⟩
  have hL := zero_le_one.trans (latticeConstant_ge_one (by omega : 0<n) k θ)
  have h := (lengths_linear hk hn hθ hv hb).trans (mul_le_mul_of_nonneg_left hvB hL)
  rw [vmax_eq hk hn θ hB hC] at h
  apply h.trans
  rw [←mul_assoc 2,←mul_assoc,mul_comm (latticeConstant n k θ) _,mul_assoc 2,
    mul_comm _ (latticeConstant n k θ),←mul_assoc 2]
  exact mul_le_mul_of_nonneg_right (le_max_right ..) (Real.rpow_nonneg (mul_nonneg hB hC) _)

theorem dyadic_scale {Z Y Z' Y' : ℝ} (hZ : 0 ≤ Z)
    (hZY : Z*Y ≤ scaleConstant n k θ * (B*C)^(1-2*scaleDelta n k))
    (hZ' : Z' ≤ 2*Z) (hY' : Y' ≤ 2*lengthConstant k*Y) (hY'₀ : 0 ≤ Y') :
    Z'*Y' ≤ dyadicConstant n k θ * (B*C)^(1-2*scaleDelta n k) := by
  have hL := zero_le_one.trans (lengthConstant_ge_one k)
  calc
    _ ≤ (2*Z)*(2*lengthConstant k*Y) := mul_le_mul hZ' hY' hY'₀ (by positivity)
    _ = 4*lengthConstant k*(Z*Y) := by ring
    _ ≤ _ := by
      rw [dyadicConstant,mul_assoc (4*lengthConstant k)]
      exact mul_le_mul_of_nonneg_left hZY (by positivity)

theorem scale_eventually_lt (hk : 1 ≤ k) (hn : 3*k < n) (D : ℝ) :
    ∀ᶠ L : ℝ in atTop, D*L^(1-2*scaleDelta n k) < L := by
  have hδ := (scaleDelta_bounds hk hn).1
  filter_upwards [eventually_gt_atTop (0:ℝ),
    (tendsto_rpow_atTop (show 0 < 2*scaleDelta n k by positivity)).eventually
      (eventually_gt_atTop D)] with L hL hD
  calc
    _ < L^(2*scaleDelta n k) * L^(1-2*scaleDelta n k) :=
      mul_lt_mul_of_pos_right hD (Real.rpow_pos_of_pos hL _)
    _ = _ := by rw [←Real.rpow_add hL,add_sub_cancel,Real.rpow_one]

theorem scale_eventually (hk : 1 ≤ k) (hn : 3*k < n) (θ : ℕ) :
    ∀ᶠ L : ℝ in atTop,
      scaleConstant n k θ*L^(1-2*scaleDelta n k) < L ∧
      dyadicConstant n k θ*L^(1-2*scaleDelta n k) < L :=
  (scale_eventually_lt hk hn _).and (scale_eventually_lt hk hn _)

theorem single_count (k : ℕ) {D : ℝ} (hD : 1 ≤ D) :
    ∃ A : ℝ, 0 < A ∧ ∀ L : ℝ, 1 ≤ L →
      ((Nat.log 2 ⌊D*L^k⌋₊ + 1:ℕ):ℝ) ≤ A*(1+Real.log L) := by
  have hlogD := Real.log_nonneg hD
  have hd := zero_lt_one.trans_le hD
  have hlog₂ := Real.log_pos (by norm_num : (1:ℝ) < 2)
  refine ⟨1 + (Real.log D + k)/Real.log 2,by positivity,?_⟩
  intro L hL
  have hl := zero_lt_one.trans_le hL
  have hlogL := Real.log_nonneg hL
  have hY : 1 ≤ D*L^k := one_le_mul_of_one_le_of_one_le hD (one_le_pow₀ hL)
  have hfloor := Nat.cast_pos (α:=ℝ) |>.mpr (Nat.floor_pos.mpr hY)
  have hu := Real.log_le_log hfloor (Nat.floor_le (zero_le_one.trans hY))
  rw [Real.log_mul hd.ne' (pow_pos hl k).ne',Real.log_pow] at hu
  have h₁ := Real.natLog_le_logb ⌊D*L^k⌋₊ 2
  rw [Real.logb,Nat.cast_ofNat] at h₁
  rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul,div_mul_eq_mul_div,add_comm (1 + _)]
  exact add_le_add (h₁.trans (div_le_div_of_nonneg_right
    (by linarith only [hu,Nat.cast_nonneg (α:=ℝ) k,mul_nonneg hlogD hlogL]) hlog₂.le))
    (le_add_of_nonneg_right hlogL)

theorem layer_count (k : ℕ) {D : ℝ} (hD : 1 ≤ D) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 1 ≤ L →
      ((Nat.log 2 ⌊L⌋₊ + 1:ℕ):ℝ)^2 * ((Nat.log 2 ⌊D*L^k⌋₊ + 1:ℕ):ℝ) ≤
        C*(1+Real.log L)^3 := by
  obtain ⟨C,hC,h⟩ := single_count k hD
  obtain ⟨A,hA,g⟩ := single_count 1 (le_refl (1:ℝ))
  refine ⟨A^2*C,by positivity,fun L hL => ?_⟩
  have hg := g L hL
  rw [pow_one,one_mul] at hg
  exact (mul_le_mul (pow_le_pow_left₀ (by positivity) hg 2) (h L hL) (by positivity)
    (sq_nonneg _)).trans_eq (by ring)

theorem archConstant_bound (m k : ℕ) (A : ℝ) (hA : 1 ≤ A) :
    ∃ L : ℝ, 0<L ∧ ∀ B C : ℝ, 1 ≤ B → B ≤ C →
      MaynardKernelArch.archConstant m k A B C ≤ L*(1+Real.log (B*C)) := by
  let D := 1+2*A
  let F := 52*(k:ℝ)^2 * (D^m)^2
  have hD : 1 ≤ D := by unfold D; linarith
  have hlogD := Real.log_nonneg hD
  have hlog₂ := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hF : 0 ≤ F := by unfold F; positivity
  refine ⟨(F+1)*(1+(Real.log D+1)/Real.log 2),by positivity,?_⟩
  intro B C hB hC
  have hBC := one_le_mul_of_one_le_of_one_le hB (hB.trans hC)
  have hlogBC := Real.log_nonneg hBC
  have h₀ := zero_lt_one.trans_le hD
  have h₁ := zero_lt_one.trans_le hBC
  change F*(1+Real.log (D*B*C)/Real.log 2) ≤ _
  rw [mul_assoc D,Real.log_mul h₀.ne' h₁.ne',mul_assoc (F+1)]
  apply mul_le_mul (le_add_of_nonneg_right zero_le_one) _ (by positivity) (by positivity)
  rw [add_mul,one_mul,div_mul_eq_mul_div]
  apply add_le_add (le_add_of_nonneg_right hlogBC)
  apply div_le_div_of_nonneg_right _ hlog₂.le
  linarith only [mul_nonneg hlogD hlogBC]

end
end MaynardArchScales

namespace MaynardArchDirection

open Module Finset MaynardReducedKernel MaynardReducedBasis MaynardLattice
  MaynardArchParameters MaynardMinorModel MaynardManyDirections MaynardKernelArch
  MaynardSplitRows MaynardMinorIndex
open scoped Classical

noncomputable section

variable {n k m θ : ℕ} {U : Matrix (Fin k) (Fin n) ℤ}
  {b : Basis (Fin m) ℤ U.mulVecLin.ker} {Z Y B C κ δ : ℝ}

def maxMinor (hkn : k ≤ n) (θ : ℕ) (x y : Fin n → ℤ) : ℕ :=
  univ.sup fun j : Cols k n => ((pairRows hkn θ (x,y)).submatrix id j).det.natAbs

def directionScale (hkn : k ≤ n) (θ : ℕ) (x y : Fin n → ℤ) (Z Y : ℝ) : ℝ :=
  (maxMinor hkn θ x y : ℝ) / (Z*Y)^k

def scaleUpper (k θ : ℕ) : ℝ :=
  ((2*k).factorial:ℝ) * (max 1 (θ:ℝ))^(2*k) * (lengthConstant k)^k

theorem scaleUpper_ge_one (k θ : ℕ) : 1 ≤ scaleUpper k θ :=
  one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.factorial_pos (2*k))
      (one_le_pow₀ (le_max_left ..))) (one_le_pow₀ (lengthConstant_ge_one k))

theorem minor_le_max (hkn : k ≤ n) (θ : ℕ) (x y : Fin n → ℤ) (j : Cols k n) :
    |(((pairRows hkn θ (x,y)).submatrix id j).det : ℝ)| ≤ (maxMinor hkn θ x y:ℝ) := by
  rw [←Int.cast_abs,←Nat.cast_natAbs]
  exact Nat.cast_le.mpr (Finset.le_sup (f:=fun t : Cols k n =>
    ((pairRows hkn θ (x,y)).submatrix id t).det.natAbs) (mem_univ j))

theorem maxMinor_attained (hkn : k ≤ n) (θ : ℕ) (x y : Fin n → ℤ) (j : Cols k n) :
    ∃ t : Cols k n, (maxMinor hkn θ x y:ℝ) =
      |(((pairRows hkn θ (x,y)).submatrix id t).det:ℝ)| := by
  obtain ⟨t,_,ht⟩ := univ.exists_mem_eq_sup ⟨j,mem_univ j⟩
    (fun t : Cols k n => ((pairRows hkn θ (x,y)).submatrix id t).det.natAbs)
  exact ⟨t,by rw [maxMinor,ht,Nat.cast_natAbs,Int.cast_abs]⟩

theorem all_minors_le (hkn : k ≤ n) (θ : ℕ) (x y : Fin n → ℤ)
    (hZ : 0 < Z) (hY : 0 < Y) (j : Cols k n) :
    |(((pairRows hkn θ (x,y)).submatrix id j).det:ℝ)| ≤
      directionScale hkn θ x y Z Y * (Z*Y)^k := by
  rw [directionScale,div_mul_cancel₀ _ (pow_ne_zero _ (mul_pos hZ hY).ne')]
  exact minor_le_max hkn θ x y j

theorem directionScale_lower (hkn : k ≤ n) (θ : ℕ) (x y : Fin n → ℤ)
    (hZ : 0 < Z) (hY : 0 < Y) (j : Cols k n)
    (hj : ((pairRows hkn θ (x,y)).submatrix id j).det ≠ 0) :
    (Z*Y)^(-(k:ℝ)) ≤ directionScale hkn θ x y Z Y := by
  have h₁ : (1:ℝ) ≤ |(((pairRows hkn θ (x,y)).submatrix id j).det:ℝ)| := by
    exact_mod_cast Int.one_le_abs hj
  rw [directionScale,Real.rpow_neg (mul_pos hZ hY).le,Real.rpow_natCast,←one_div]
  exact div_le_div_of_nonneg_right (h₁.trans (minor_le_max hkn θ x y j)) (by positivity)

private theorem det_rows {ι : Type*} [DecidableEq ι] [Fintype ι]
    (A : Matrix ι ι ℤ) (f : ι → ℝ) (h : ∀ i j, |(A i j:ℝ)| ≤ f i) :
    |(A.det:ℝ)| ≤ ((Fintype.card ι).factorial:ℝ) * ∏ i, f i := by
  rw [Int.cast_det, Matrix.det_apply']
  apply (abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ _σ : Equiv.Perm ι, ∏ i, f i := by
      refine sum_le_sum fun σ _ => ?_
      rw [abs_mul,abs_unit_intCast,one_mul,Finset.abs_prod,← Equiv.prod_comp σ f]
      exact prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i _ => h (σ i) i)
    _ = _ := by rw [sum_const,card_univ,Fintype.card_perm,nsmul_eq_mul]

private theorem entry_bound (θ : ℕ) (x : Fin n → ℤ) (i j : Fin n) (hx : ‖euclidean x‖ ≤ B) :
    |((rawMatrix n (θ:ℤ) (coefficients x) i j:ℤ):ℝ)| ≤ max 1 (θ:ℝ) * B := by
  have hB := (norm_nonneg _).trans hx
  have h (t : ℕ) : |((coefficients x t:ℤ):ℝ)| ≤ B := by
    unfold coefficients
    split
    · exact (coeff_le x _).trans hx
    · simpa using hB
  rw [rawMatrix,Matrix.of_apply]
  split
  · exact (h _).trans (le_mul_of_one_le_left hB (le_max_left ..))
  · rw [Int.cast_mul,Int.cast_natCast,abs_mul,abs_of_nonneg (Nat.cast_nonneg θ)]
    exact mul_le_mul (le_max_right ..) (h _) (abs_nonneg _) (by positivity)

theorem determinant_bound (hkn : k ≤ n) (θ : ℕ) (x y : Fin n → ℤ)
    (hx : ‖euclidean x‖ ≤ B) (hy : ‖euclidean y‖ ≤ C) (j : Cols k n) :
    |(((pairRows hkn θ (x,y)).submatrix id j).det:ℝ)| ≤
      ((2*k).factorial:ℝ) * (max 1 (θ:ℝ))^(2*k) * (B*C)^k := by
  let L := max 1 (θ:ℝ)
  let f : Fin k ⊕ Fin k → ℝ := Sum.elim (fun _ => L*B) (fun _ => L*C)
  refine (det_rows _ f ?_).trans_eq ?_
  · intro i t
    cases i with
    | inl i => exact entry_bound θ x (i.castLE hkn).rev (j t) hx
    | inr i => exact entry_bound θ y (i.castLE hkn).rev (j t) hy
  · rw [Fintype.prod_sum_type, Fintype.card_sum, Fintype.card_fin, ← two_mul]
    simp only [f,Sum.elim_inl,Sum.elim_inr,prod_const,card_univ,Fintype.card_fin]
    rw [two_mul,pow_add,mul_pow,mul_pow,mul_pow]
    unfold L
    ring

theorem directionScale_upper (hkn : k ≤ n) (θ : ℕ) (x y : Fin n → ℤ) (j : Cols k n)
    (hZ : 0 < Z) (hY : 0 < Y) (hx : ‖euclidean x‖ ≤ Z)
    (hy : ‖euclidean y‖ ≤ lengthConstant k * Y) :
    directionScale hkn θ x y Z Y ≤ scaleUpper k θ := by
  obtain ⟨t,ht⟩ := maxMinor_attained hkn θ x y j
  rw [directionScale,ht,div_le_iff₀ (pow_pos (mul_pos hZ hY) _)]
  apply (determinant_bound hkn θ x y hx hy t).trans_eq
  rw [scaleUpper,mul_assoc (((2*k).factorial:ℝ) * _),←mul_pow,mul_left_comm]

section Single

variable {hk : 1 ≤ k} {hkn : k ≤ n} {hm : k < m} {j : Cols k n} {y : Fin n → ℤ}

theorem direction_properties (h : DirectionAt hk hkn θ hm b j y) :
    let x := (b ⟨0,by omega⟩).val
    let Z := basisLength b ⟨0,by omega⟩
    let Y := basisLength b ⟨k,hm⟩
    let K := directionScale hkn θ x y Z Y
    minorGcd (pairRows hkn θ (x,y)) ≠ 0 ∧
      (Z*Y)^(-(k:ℝ)) ≤ K ∧ K ≤ scaleUpper k θ ∧
      ∀ t : Cols k n, |(((pairRows hkn θ (x,y)).submatrix id t).det:ℝ)| ≤ K*(Z*Y)^k := by
  intro x Z Y K
  have hZ : 0 < Z := basisLength_pos b _
  have hY : 0 < Y := basisLength_pos b _
  exact ⟨(MaynardDoubleKernel.minor_ne_zero_iff hkn θ x y).mpr ⟨j,h.minor⟩,
    directionScale_lower hkn θ x y hZ hY j h.minor,
    directionScale_upper hkn θ x y j hZ hY le_rfl (mem_points.mp h.point).2,
    all_minors_le hkn θ x y hZ hY⟩

theorem single_direction (hb : IsReduced b) (h : DirectionAt hk hkn θ hm b j y)
    (hB : basisLength b ⟨0,by omega⟩ ≤ B) (hC : B ≤ C)
    (hD : basisLength b ⟨0,by omega⟩ * basisLength b ⟨k,hm⟩ ≤ B*C)
    (hκ : 0 ≤ κ) (hδ : 0 < δ) (hδ₁ : δ ≤ 1) :
    let x := (b ⟨0,by omega⟩).val
    let Z := basisLength b ⟨0,by omega⟩
    let Y := basisLength b ⟨k,hm⟩
    let K := directionScale hkn θ x y Z Y
    ((smallPairs U hkn θ B C (κ*(B*C)^k)).card:ℝ) ≤
      archConstant m k (directionConstant m k) B C * normalizedLoss k δ κ K Z Y B C *
        (Y^k / ∏ t ∈ Iio (⟨k,hm⟩ : Fin m), basisLength b t) * (B*C/(Z*Y))^m := by
  intro x Z Y K
  let i : Fin m := ⟨0,by omega⟩
  let u : Fin m := ⟨k,hm⟩
  have hz : 0 < Z := basisLength_pos b i
  have hy : 0 < Y := basisLength_pos b u
  have hK : 0 < K := (Real.rpow_pos_of_pos (mul_pos hz hy) _).trans_le
    (direction_properties h).2.1
  obtain ⟨t,ht⟩ := maxMinor_attained hkn θ x y j
  obtain ⟨c,hfix,hnew,_,hcoord⟩ := h.basis
  have he : directionMinor hkn θ (kernelColumns U c).col i u t =
      ((pairRows hkn θ (x,y)).submatrix id t).det := by
    change ((pairRows hkn θ ((c i).val,(c u).val)).submatrix id t).det = _
    rw [show c i = b i from hfix,show (c u).val = y from hnew]
  have heK : K = |(directionMinor hkn θ (kernelColumns U c).col i u t:ℝ)| /
      (basisLength b i * basisLength b u)^k := by
    unfold K directionScale
    rw [he,ht]
  have hc : directionMinor hkn θ (kernelColumns U c).col i u t ≠ 0 := by
    intro hzero
    rw [heK,hzero,Int.cast_zero,abs_zero,zero_div] at hK
    exact (lt_irrefl _ hK)
  exact normalized_bound hb (directionConstant_ge_one m k) hcoord hk hkn θ i u rfl t hc
    hB hC hD hK heK.le hκ hδ hδ₁

end Single

private theorem sum_cancel {ι : Type*} (T : Finset ι) (f : ι → ℝ) {q s c d : ℝ}
    (hq : 0 < q) (hs : 0 ≤ s) (hcard : q ≤ T.card)
    (h : ∀ y ∈ T, s ≤ c * f y * q * d) :
    s ≤ c * d * ∑ y ∈ T, f y := by
  apply (mul_le_mul_iff_right₀ hq).mp
  calc
    _ ≤ (T.card:ℝ) * s := mul_le_mul_of_nonneg_right hcard hs
    _ = ∑ _y ∈ T, s := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ y ∈ T, c*f y*q*d := sum_le_sum h
    _ = _ := by rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum]; ring

theorem average_directions (hk : 1 ≤ k) (hn : 3*k ≤ n)
    (hθ : ∃ p : ℕ, p.Prime ∧ p ∣ θ ∧ ¬p^2 ∣ θ)
    (hm : k < m) (hb : IsReduced b) :
    let hkn := (by omega : k ≤ n)
    let x := (b ⟨0,by omega⟩).val
    let Z := basisLength b ⟨0,by omega⟩
    let Y := basisLength b ⟨k,hm⟩
    ∃ j : Cols k n, ∃ T : Finset (Fin n → ℤ),
      Y^k / (∏ t ∈ Iio (⟨k,hm⟩:Fin m), basisLength b t) ≤ (T.card:ℝ) ∧
      (∀ y ∈ T, DirectionAt hk hkn θ hm b j y) ∧
      ∀ B C κ δ : ℝ, Z ≤ B → B ≤ C → Z*Y ≤ B*C → 0 ≤ κ → 0 < δ → δ ≤ 1 →
        ((smallPairs U hkn θ B C (κ*(B*C)^k)).card:ℝ) ≤
          archConstant m k (directionConstant m k) B C * (B*C/(Z*Y))^m *
          ∑ y ∈ T, normalizedLoss k δ κ (directionScale hkn θ x y Z Y) Z Y B C := by
  intro hkn x Z Y
  obtain ⟨t,T,ht,hT⟩ := many_directions hk hn hθ hm hb
  refine ⟨t,T,ht,hT,fun B C κ δ hB hC hD hκ hδ hδ₁ => ?_⟩
  have hY : 0 < Y := basisLength_pos b _
  have hp : 0 < Y^k / (∏ i ∈ Iio (⟨k,hm⟩:Fin m), basisLength b i) :=
    div_pos (pow_pos hY k) (prod_pos fun i _ => basisLength_pos b i)
  exact sum_cancel T _ hp (Nat.cast_nonneg _) ht (fun y hy =>
    single_direction hb (hT y hy) hB hC hD hκ hδ hδ₁)

theorem tail_direction_sum (hk : 1 ≤ k) (hn : 3*k < n)
    (hθ : ∃ p : ℕ, p.Prime ∧ p ∣ θ ∧ ¬p^2 ∣ θ) {v : Fin n → ℤ} (hv : v ≠ 0) :
    let hkn := (by omega : k ≤ n)
    let U := tailRows hkn (θ:ℤ) v
    let i := (⟨0,by omega⟩ : Fin (n-k))
    let u := (⟨k,by omega⟩ : Fin (n-k))
    ∃ b : Basis (Fin (n-k)) ℤ U.mulVecLin.ker, IsReduced b ∧
      let x := (b i).val
      let Z := basisLength b i
      let Y := basisLength b u
      ∃ j : Cols k n, ∃ T : Finset (Fin n → ℤ),
        Y^k / (∏ t ∈ Iio u, basisLength b t) ≤ (T.card:ℝ) ∧
        (∀ y ∈ T, DirectionAt hk hkn θ (by omega : k < n-k) b j y) ∧
        ∀ B C κ δ : ℝ, Z ≤ B → B ≤ C → Z*Y ≤ B*C → 0 ≤ κ → 0 < δ → δ ≤ 1 →
          ((smallPairs U hkn θ B C (κ*(B*C)^k)).card:ℝ) ≤
            archConstant (n-k) k (directionConstant (n-k) k) B C * (B*C/(Z*Y))^(n-k) *
            ∑ y ∈ T, normalizedLoss k δ κ (directionScale hkn θ x y Z Y) Z Y B C := by
  intro hkn U i u
  obtain ⟨b,hb⟩ := exists_tail_basis hkn (by omega) hθ hv
  exact ⟨b,hb,average_directions hk (by omega) hθ (by omega) hb⟩

section Recursion

open MaynardArchDoubleCount

variable {hk : 1 ≤ k} {hkn : k ≤ n} {hm : k < m} {j : Cols k n}
  {v : Fin n → ℤ} {β : Basis (Fin m) ℤ (tailRows hkn (θ:ℤ) v).mulVecLin.ker} {H : ℝ}

theorem direction_mem_fiber {y : Fin n → ℤ} (h : DirectionAt hk hkn θ hm β j y)
    (hB : basisLength β ⟨0,by omega⟩ ≤ B)
    (hC : lengthConstant k * basisLength β ⟨k,hm⟩ ≤ C)
    (hH : (maxMinor hkn θ (β ⟨0,by omega⟩).val y:ℝ) ≤ H) :
    ((β ⟨0,by omega⟩).val,y) ∈ fiber hkn θ B C (smallMinor hkn θ H) v := by
  let i : Fin m := ⟨0,by omega⟩
  have hx : (β i).val ≠ 0 := fun he => β.ne_zero i (Subtype.ext he)
  have hy := mem_points.mp h.point
  apply (mem_fiber ..).mpr
  refine ⟨(mem_eligiblePairs ..).mpr ⟨hx,hB,h.nonzero,hy.2.trans hC,
    (direction_properties h).1,?_⟩,(β i).property,hy.1⟩
  exact fun t => (minor_le_max hkn θ (β i).val y t).trans hH

theorem direction_fiber_count (T : Finset (Fin n → ℤ))
    (hT : ∀ y ∈ T, DirectionAt hk hkn θ hm β j y)
    (hB : basisLength β ⟨0,by omega⟩ ≤ B)
    (hC : lengthConstant k * basisLength β ⟨k,hm⟩ ≤ C)
    (hH : ∀ y ∈ T, (maxMinor hkn θ (β ⟨0,by omega⟩).val y:ℝ) ≤ H) :
    T.card ≤ (fiber hkn θ B C (smallMinor hkn θ H) v).card := by
  apply card_le_card_of_injOn (fun y => ((β ⟨0,by omega⟩).val,y))
  · exact fun y hy => direction_mem_fiber (hT y hy) hB hC (hH y hy)
  · exact fun _ _ _ _ he => congrArg Prod.snd he

theorem direction_mem_triples {y : Fin n → ℤ} (h : DirectionAt hk hkn θ hm β j y)
    {V : ℝ} (hv : v ∈ vectors n V) (hB : basisLength β ⟨0,by omega⟩ ≤ B)
    (hC : lengthConstant k * basisLength β ⟨k,hm⟩ ≤ C)
    (hH : (maxMinor hkn θ (β ⟨0,by omega⟩).val y:ℝ) ≤ H) :
    (v,(β ⟨0,by omega⟩).val,y) ∈ triples hkn θ V B C (smallMinor hkn θ H) := by
  obtain ⟨hw,hv'⟩ := mem_filter.mp (direction_mem_fiber h hB hC hH)
  exact mem_filter.mpr ⟨mem_product.mpr ⟨hv,hw⟩,hv'⟩

end Recursion

end
end MaynardArchDirection
