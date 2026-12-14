import Conjectures.Goldbach.Maynard2020IncompleteNormFormsRadical22over7.ReducedKernelTail

/- Adapted for the range 3*k < n from Conjectures.Goldbach.Maynard2020IncompleteNormFormsAsymptotic4k.DoubleKernel (goldbach-proofs, commit 2089407, Apache-2.0). -/

namespace MaynardDoubleKernel

open Finset Module MaynardLattice MaynardReducedKernel MaynardReducedBasis
open MaynardMinorIndex MaynardEuclideanLattice MaynardPureNorm
open scoped Classical

noncomputable section

variable {n k : ℕ}

abbrev U (hkn : k ≤ n) (θ : ℕ) (b c : Fin n → ℤ) : Matrix (Fin k ⊕ Fin k) (Fin n) ℤ :=
  pairRows hkn θ (b,c)

private theorem commutative_product (θ : ℕ) (a b : Fin n → ℤ) :
    (mulMatrix (θ:ℤ) a).mulVec b = (mulMatrix (θ:ℤ) b).mulVec a := by
  by_cases hn : 0 < n
  · let B := basis hn (θ:ℤ)
    have hmat (x : Fin n → ℤ) : Algebra.leftMulMatrix B (B.equivFun.symm x) = mulMatrix (θ:ℤ) x := by
      have he : B.equivFun.symm x = element n (θ:ℤ) (coefficients x) := by
        rw [Basis.equivFun_symm_apply]
        simp only [B,element,basis_apply,coefficients,Fin.is_lt,↓reduceDIte,Fin.eta]
      rw [he]
      exact leftMulMatrix_eq hn _ _
    have hprod (x y : Fin n → ℤ) :
        (mulMatrix (θ:ℤ) x).mulVec y = B.equivFun (B.equivFun.symm x * B.equivFun.symm y) := by
      have he := Algebra.leftMulMatrix_mulVec_repr B (B.equivFun.symm x) (B.equivFun.symm y)
      have hy : (B.repr (B.equivFun.symm y):Fin n → ℤ) = y := B.equivFun.apply_symm_apply _
      rw [hmat,hy] at he
      exact he
    rw [hprod,hprod,mul_comm]
  · funext i
    exact False.elim (hn ((Nat.zero_le _).trans_lt i.isLt))

private theorem rev_tail_index (hkn : k ≤ n) (i : Fin k) :
    (i.castLE hkn).rev = tailIndex hkn i.rev := by
  apply Fin.ext
  simp only [Fin.val_rev,Fin.val_castLE,tailIndex]
  omega

theorem mem_direct (hkn : k ≤ n) (θ : ℕ) (a b c : Fin n → ℤ) :
    a ∈ (U hkn θ b c).mulVecLin.ker ↔
      a ∈ (tailRows hkn (θ:ℤ) b).mulVecLin.ker ∧
      a ∈ (tailRows hkn (θ:ℤ) c).mulVecLin.ker := by
  rw [LinearMap.mem_ker,funext_iff,tailRows_linear,tailRows_linear,mem_kernel_iff,mem_kernel_iff]
  have h₁ (i : Fin k) :
      (U hkn θ b c).mulVecLin a (.inl i) = (mulMatrix (θ:ℤ) b).mulVec a (tailIndex hkn i.rev) := by
    rw [←rev_tail_index]
    rfl
  have h₂ (i : Fin k) :
      (U hkn θ b c).mulVecLin a (.inr i) = (mulMatrix (θ:ℤ) c).mulVec a (tailIndex hkn i.rev) := by
    rw [←rev_tail_index]
    rfl
  constructor
  · intro h
    constructor
    · intro i
      simpa only [h₁,Fin.rev_rev,Pi.zero_apply] using h (.inl i.rev)
    · intro i
      simpa only [h₂,Fin.rev_rev,Pi.zero_apply] using h (.inr i.rev)
  · rintro ⟨hb,hc⟩ (i|i)
    · exact (h₁ i).trans (hb i.rev)
    · exact (h₂ i).trans (hc i.rev)

theorem mem_iff (hkn : k ≤ n) (θ : ℕ) (a b c : Fin n → ℤ) :
    a ∈ (U hkn θ b c).mulVecLin.ker ↔
      b ∈ (tailRows hkn (θ:ℤ) a).mulVecLin.ker ∧
      c ∈ (tailRows hkn (θ:ℤ) a).mulVecLin.ker := by
  rw [mem_direct]
  simp only [tailRows_linear,mem_kernel_iff,commutative_product θ b a,commutative_product θ c a]

theorem minor_ne_zero_iff (hkn : k ≤ n) (θ : ℕ) (b c : Fin n → ℤ) :
    minorGcd (U hkn θ b c) ≠ 0 ↔
      ∃ j : (Fin k ⊕ Fin k) ↪ Fin n, ((U hkn θ b c).submatrix id j).det ≠ 0 := by
  simp [minorGcd,gcd_ne_zero_iff]

theorem full_rank (hkn : k ≤ n) (θ : ℕ) (b c : Fin n → ℤ)
    (hminor : minorGcd (U hkn θ b c) ≠ 0) :
    (U hkn θ b c).rank = Fintype.card (Fin k ⊕ Fin k) := by
  obtain ⟨j,hj⟩ := (minor_ne_zero_iff hkn θ b c).mp hminor
  exact le_antisymm (Matrix.rank_le_card_height _)
    ((Matrix.rank_of_det_ne_zero hj).symm.trans_le (Matrix.rank_submatrix_le _ _ _))

theorem kernel_rank (hkn : k ≤ n) (θ : ℕ) (b c : Fin n → ℤ)
    (hminor : minorGcd (U hkn θ b c) ≠ 0) :
    finrank ℤ (U hkn θ b c).mulVecLin.ker = n-2*k := by
  let L := (U hkn θ b c).mulVecLin
  have hr : finrank ℤ L.range = 2*k := (full_rank hkn θ b c hminor).trans (by simp [two_mul])
  have h := L.finrank_range_add_finrank_ker
  rw [hr,finrank_pi,Fintype.card_fin] at h
  change finrank ℤ L.ker = _
  omega

theorem exists_reduced (hkn : k ≤ n) (θ : ℕ) (b c : Fin n → ℤ)
    (hminor : minorGcd (U hkn θ b c) ≠ 0) :
    ∃ β : Basis (Fin (n-2*k)) ℤ (U hkn θ b c).mulVecLin.ker, IsReduced β :=
  exists_reduced_kernel _ (kernel_rank hkn θ b c hminor)

private theorem gram_bound (A : Matrix (Fin k ⊕ Fin k) (Fin n) ℤ) :
    Real.sqrt (((A * A.transpose).det : ℤ):ℝ) ≤ ∏ i, ‖euclidean (A i)‖ := by
  let e := (Fintype.equivFin (Fin k ⊕ Fin k)).symm
  let w := intColumn A.transpose
  have he : Matrix.gram ℝ (w ∘ e) = (Matrix.gram ℝ w).submatrix e e := rfl
  have h := MaynardGramCoordinates.gram_hadamard (w ∘ e)
  rw [he,Matrix.det_submatrix_equiv_self,show w = intColumn A.transpose from rfl,
    intColumn_gram,Matrix.transpose_transpose,←Int.cast_det] at h
  exact h.trans_eq (e.prod_comp (fun i => ‖euclidean (A i)‖))

private theorem row_norm_bound (hn : 0 < n) (θ : ℕ) (b : Fin n → ℤ)
    (i : Fin n) {B : ℝ} (hb : ‖euclidean b‖ ≤ B) :
    ‖euclidean (mulMatrix (θ:ℤ) b i)‖ ≤ ((n:ℝ)*max 1 (θ:ℝ))*B := by
  have hB := (norm_nonneg _).trans hb
  let L := max 1 (θ:ℝ) * B
  have hL : 0 ≤ L := by unfold L; positivity
  have hc (t : ℕ) : |((coefficients b t:ℤ):ℝ)| ≤ B := by
    unfold coefficients
    split
    · exact (coeff_le b _).trans hb
    · simpa using hB
  have hentry (j : Fin n) : ‖euclidean (mulMatrix (θ:ℤ) b i) j‖ ≤ L := by
    rw [euclidean_apply,Real.norm_eq_abs]
    simp only [mulMatrix,Matrix.of_apply]
    split
    · exact (hc _).trans (le_mul_of_one_le_left hB (le_max_left ..))
    · rw [Int.cast_mul,Int.cast_natCast,abs_mul,abs_of_nonneg (Nat.cast_nonneg θ)]
      exact mul_le_mul (le_max_right ..) (hc _) (abs_nonneg _) (zero_le_one.trans (le_max_left ..))
  rw [mul_assoc,EuclideanSpace.norm_eq]
  apply (Real.sqrt_le_left (mul_nonneg (Nat.cast_nonneg _) hL)).mpr
  calc
    _ ≤ ∑ _ : Fin n, L^2 := sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) (hentry j) _
    _ = (n:ℝ) * L^2 := by simp
    _ ≤ ((n:ℝ)*L)^2 := by
      rw [mul_pow (n:ℝ) L 2]
      have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n from hn)
      exact mul_le_mul_of_nonneg_right (le_self_pow₀ hn' (by decide : 2 ≠ 0)) (sq_nonneg L)

theorem rows_fit (hkn : k ≤ n) (θ : ℕ) (b c : Fin n → ℤ)
    (hminor : minorGcd (U hkn θ b c) ≠ 0) : 2*k ≤ n := by
  have h := (full_rank hkn θ b c hminor).symm.trans_le (Matrix.rank_le_card_width _)
  simpa [two_mul] using h

theorem covolume_exact (hkn : k ≤ n) (θ : ℕ) (b c : Fin n → ℤ)
    (hminor : minorGcd (U hkn θ b c) ≠ 0)
    (β : Basis (Fin (n-2*k)) ℤ (U hkn θ b c).mulVecLin.ker) :
    kernelCovolume (U hkn θ b c) β * (minorGcd (U hkn θ b c):ℝ) =
      Real.sqrt ((((U hkn θ b c) * (U hkn θ b c).transpose).det : ℤ):ℝ) := by
  have hkn' := rows_fit hkn θ b c hminor
  let e : Fin (n-2*k) ⊕ (Fin k ⊕ Fin k) ≃ Fin n :=
    Fintype.equivFinOfCardEq (by simp only [Fintype.card_sum,Fintype.card_fin]; omega)
  let A := U hkn θ b c
  have hr : finrank ℤ A.mulVecLin.range = Fintype.card (Fin k ⊕ Fin k) := full_rank hkn θ b c hminor
  let B := (finBasisOfFinrankEq ℤ A.mulVecLin.range hr).reindex (Fintype.equivFin (Fin k ⊕ Fin k)).symm
  exact kernelCovolume_mul_minorGcd e A β B

def covolumeFactor (n θ : ℕ) : ℝ := ((n:ℝ) * max 1 (θ:ℝ))^n

def shortestFactor (n θ : ℕ) : ℝ := reductionConstant n * covolumeFactor n θ

theorem covolumeFactor_pos (hn : 0 < n) (θ : ℕ) : 0 < covolumeFactor n θ := by
  unfold covolumeFactor
  positivity

theorem shortestFactor_pos (hn : 0 < n) (θ : ℕ) : 0 < shortestFactor n θ :=
  mul_pos (zero_lt_one.trans_le (reductionConstant_ge_one n)) (covolumeFactor_pos hn θ)

theorem wedge_bound (hn : 0 < n) (hkn : k ≤ n) (hkn' : 2*k ≤ n)
    (θ : ℕ) (b c : Fin n → ℤ) {B C : ℝ} (hb : ‖euclidean b‖ ≤ B) (hc : ‖euclidean c‖ ≤ C) :
    Real.sqrt ((((U hkn θ b c) * (U hkn θ b c).transpose).det : ℤ):ℝ) ≤
      covolumeFactor n θ * (B*C)^k := by
  have hB := (norm_nonneg _).trans hb
  have hC := (norm_nonneg _).trans hc
  let L := (n:ℝ) * max 1 (θ:ℝ)
  have hL : 1 ≤ L := one_le_mul_of_one_le_of_one_le (by exact_mod_cast hn) (le_max_left ..)
  let u : Fin k ⊕ Fin k → ℝ := Sum.elim (fun _ => L*B) (fun _ => L*C)
  have hu (i : Fin k ⊕ Fin k) : ‖euclidean (U hkn θ b c i)‖ ≤ u i := by
    cases i with
    | inl i => exact row_norm_bound hn θ b (i.castLE hkn).rev hb
    | inr i => exact row_norm_bound hn θ c (i.castLE hkn).rev hc
  apply (gram_bound _).trans
  calc
    _ ≤ ∏ i, u i := prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => hu i)
    _ = (L*B)^k * (L*C)^k := by rw [Fintype.prod_sum_type]; simp [u]
    _ = L^(2*k)*(B*C)^k := by rw [two_mul,pow_add,mul_pow,mul_pow,mul_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL hkn') (by positivity)

theorem covolume_bound (hn : 0<n) (hkn : k ≤ n) (θ : ℕ) (b c : Fin n → ℤ)
    (hminor : minorGcd (U hkn θ b c) ≠ 0)
    (β : Basis (Fin (n-2*k)) ℤ (U hkn θ b c).mulVecLin.ker)
    {B C : ℝ} (hb : ‖euclidean b‖ ≤ B) (hc : ‖euclidean c‖ ≤ C) :
    kernelCovolume (U hkn θ b c) β ≤ covolumeFactor n θ * (B*C)^k := by
  have hpos : 0 ≤ kernelCovolume (U hkn θ b c) β := by
    rw [kernelCovolume_eq_sqrt_gram]
    exact Real.sqrt_nonneg _
  have hg : (1:ℝ) ≤ minorGcd (U hkn θ b c) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hminor
  apply (le_mul_of_one_le_right hpos hg).trans
  rw [covolume_exact hkn θ b c hminor]
  exact wedge_bound hn hkn (rows_fit hkn θ b c hminor) θ b c hb hc

theorem shortest_length_bound (hkn : k ≤ n) (hkn' : 2*k < n) (θ : ℕ) (b c : Fin n → ℤ)
    (hminor : minorGcd (U hkn θ b c) ≠ 0)
    {β : Basis (Fin (n-2*k)) ℤ (U hkn θ b c).mulVecLin.ker} (hβ : IsReduced β)
    {B C : ℝ} (hb : ‖euclidean b‖ ≤ B) (hc : ‖euclidean c‖ ≤ C) :
    basisLength β ⟨0,by omega⟩ ^ (n-2*k) ≤ shortestFactor n θ * (B*C)^k := by
  let i₀ : Fin (n-2*k) := ⟨0,by omega⟩
  have hmin (i) : basisLength β i₀ ≤ basisLength β i := hβ.sorted (Nat.zero_le _ : i₀.val ≤ i.val)
  have hconst : reductionConstant (n-2*k) ≤ reductionConstant n :=
    pow_le_pow_right₀ (by norm_num) (Nat.choose_le_choose 2 (Nat.sub_le ..))
  have hcov : 0 ≤ kernelCovolume (U hkn θ b c) β := by
    rw [kernelCovolume_eq_sqrt_gram]
    exact Real.sqrt_nonneg _
  calc
    _ = ∏ _ : Fin (n-2*k), basisLength β i₀ := by simp [i₀]
    _ ≤ ∏ i, basisLength β i :=
      prod_le_prod₀ (fun _ _ => (basisLength_pos β _).le) (fun i _ => hmin i)
    _ ≤ _ := hβ.product_le
    _ ≤ reductionConstant n * (covolumeFactor n θ * (B*C)^k) :=
      mul_le_mul hconst (covolume_bound (by omega) hkn θ b c hminor β hb hc) hcov
        (zero_le_one.trans (reductionConstant_ge_one n))
    _ = _ := (mul_assoc ..).symm

theorem nonzero_point_count {ι ρ : Type*} [Fintype ι] {m : ℕ} {A : Matrix ρ ι ℤ}
    {β : Basis (Fin m) ℤ A.mulVecLin.ker} (hβ : IsReduced β) (hm : 0 < m)
    {T : ℝ} (hT : 0 ≤ T) :
    (((points A T).erase 0).card:ℝ) ≤ (sideConstant m * T / basisLength β ⟨0,hm⟩)^m := by
  let i₀ : Fin m := ⟨0,hm⟩
  have hp := basisLength_pos β i₀
  have hc := sideConstant_pos m
  by_cases h : basisLength β i₀ ≤ T
  · have hs : (1:ℝ) ≤ T / basisLength β i₀ := (one_le_div hp).mpr h
    have hmul : 0 ≤ 2 * reductionConstant m := mul_nonneg (by norm_num)
      (zero_le_one.trans (reductionConstant_ge_one m))
    apply (Nat.cast_le.mpr (card_le_card (erase_subset 0 (points A T)))).trans
    apply (points_card_shortest hβ hm hT).trans
    apply pow_le_pow_left₀ (add_nonneg zero_le_one (div_nonneg (mul_nonneg hmul hT) hp.le))
    rw [sideConstant,add_mul,one_mul,add_div]
    exact add_le_add hs le_rfl
  · have he : (points A T).erase 0 = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨hx0,hxmem⟩ := mem_erase.mp hx
      obtain ⟨hxker,hxt⟩ := mem_points.mp hxmem
      have hne : (⟨x,hxker⟩ : A.mulVecLin.ker) ≠ 0 := fun h0 => hx0 (congrArg Subtype.val h0)
      exact h ((hβ.shortest i₀ rfl _ hne).trans hxt)
    rw [he,card_empty,Nat.cast_zero]
    exact pow_nonneg (div_nonneg (mul_nonneg hc.le hT) hp.le) _

theorem shortest_witness (hkn : k ≤ n) (hkn' : 2*k < n) (θ : ℕ) (b c : Fin n → ℤ)
    (hminor : minorGcd (U hkn θ b c) ≠ 0)
    {B C : ℝ} (hb : ‖euclidean b‖ ≤ B) (hc : ‖euclidean c‖ ≤ C) :
    ∃ v : Fin n → ℤ, v ≠ 0 ∧ v ∈ (U hkn θ b c).mulVecLin.ker ∧
      b ∈ (tailRows hkn (θ:ℤ) v).mulVecLin.ker ∧ c ∈ (tailRows hkn (θ:ℤ) v).mulVecLin.ker ∧
      1 ≤ ‖euclidean v‖ ∧
      (∀ a ∈ (U hkn θ b c).mulVecLin.ker, a ≠ 0 → ‖euclidean v‖ ≤ ‖euclidean a‖) ∧
      ‖euclidean v‖^(n-2*k) ≤ shortestFactor n θ * (B*C)^k ∧
      ∀ T : ℝ, 0 ≤ T →
        (((points (U hkn θ b c) T).erase 0).card:ℝ) ≤
          (sideConstant (n-2*k) * T / ‖euclidean v‖)^(n-2*k) := by
  obtain ⟨β,hβ⟩ := exists_reduced hkn θ b c hminor
  have hm : 0 < n-2*k := by omega
  let i₀ : Fin (n-2*k) := ⟨0,hm⟩
  let v := (β i₀).val
  have h₀ : v ≠ 0 := fun h => β.ne_zero i₀ (Subtype.ext h)
  have hv : v ∈ (U hkn θ b c).mulVecLin.ker := (β i₀).property
  obtain ⟨hvb,hvc⟩ := (mem_iff hkn θ v b c).mp hv
  refine ⟨v,h₀,hv,hvb,hvc,euclidean_ge_one h₀,?_,
    shortest_length_bound hkn hkn' θ b c hminor hβ hb hc,
    fun _ ht => nonzero_point_count hβ hm ht⟩
  intro a ha ha₀
  exact hβ.shortest i₀ rfl ⟨a,ha⟩ (fun h => ha₀ (congrArg Subtype.val h))

theorem dyadic_shell_count (hkn : k ≤ n) (hkn' : 2*k < n) (θ : ℕ) (b c : Fin n → ℤ)
    (hminor : minorGcd (U hkn θ b c) ≠ 0)
    {B C : ℝ} (hb : ‖euclidean b‖ ≤ B) (hc : ‖euclidean c‖ ≤ C) :
    ∃ v : Fin n → ℤ, 1 ≤ ‖euclidean v‖ ∧
      b ∈ (tailRows hkn (θ:ℤ) v).mulVecLin.ker ∧ c ∈ (tailRows hkn (θ:ℤ) v).mulVecLin.ker ∧
      ‖euclidean v‖^(n-2*k) ≤ shortestFactor n θ * (B*C)^k ∧
      ∀ A : ℝ, 0 < A →
        (((points (U hkn θ b c) (2*A)).filter fun x => A ≤ ‖euclidean x‖).card:ℝ) ≤
          (2*sideConstant (n-2*k))^(n-2*k) * A^(n-2*k) / ‖euclidean v‖^(n-2*k) := by
  obtain ⟨v,_,_,hvb,hvc,hv,_,hp,hcount⟩ := shortest_witness hkn hkn' θ b c hminor hb hc
  refine ⟨v,hv,hvb,hvc,hp,fun A hA => ?_⟩
  have hsub : ((points (U hkn θ b c) (2*A)).filter fun x => A ≤ ‖euclidean x‖) ⊆
      (points (U hkn θ b c) (2*A)).erase 0 := by
    intro x hx
    obtain ⟨hx,hl⟩ := mem_filter.mp hx
    refine mem_erase.mpr ⟨?_,hx⟩
    rintro rfl
    rw [map_zero,norm_zero] at hl
    exact hA.not_ge hl
  apply (Nat.cast_le.mpr (card_le_card hsub)).trans
  apply (hcount _ (by positivity)).trans_eq
  rw [div_pow,←mul_pow]
  ring

end
end MaynardDoubleKernel
